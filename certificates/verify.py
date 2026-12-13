"""Exact certificates for finite plans with stationary punishments.

One live state. Its only pure action profile of zero absorption probability
is all zeros. All rewards lie in [0,1]. Players and stages in this module
are indexed from zero. The notes in README.md give the proof of the bounds.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import ceil, prod
from typing import Callable, Hashable

Action = tuple[int, ...]
Vector = tuple[F, ...]
Profile = tuple[Vector, ...]
Memory = Hashable


def probability(x):
    if not isinstance(x, (int, F)) or not 0 <= x <= 1:
        raise ValueError("use integers or fractions in [0,1]")
    return F(x)


@dataclass(frozen=True)
class Game:
    sizes: tuple[int, ...]
    live_at_continue: Vector
    # For each pure profile give p and the conditional mean permanent reward.
    # A dummy vector is required also at p = 0.
    outcomes: dict[Action, tuple[F, Vector]]


@dataclass(frozen=True)
class Plan:
    stages: int
    start: Memory
    play: Callable[[int, Memory], Profile]
    # Invoked only on survival. All functions must be deterministic.
    update: Callable[[int, Memory, Action], Memory]
    # On survival through all stages punish this player.
    assign: Callable[[Memory], int]
    # Profile after the assigned failure, including the assigned player's
    # prescribed play. Only the other players matter to the punishment cap.
    fallback: tuple[Profile, ...]


@dataclass(frozen=True)
class Certificate:
    stages: int
    target: Vector
    failure: F
    deviation_credit: Vector
    punishment_cap: Vector
    punishment_overhead: Vector

    def bounds(self, horizon: int):
        """Return error bounds relative to target, for honesty and deviations."""
        if type(horizon) is not int or horizon < self.stages:
            raise ValueError("horizon must be an integer at least the plan length")
        honest_error = self.failure + F(self.stages, horizon)
        deviations = tuple(
            v - w + (self.stages + c) / horizon
            for v, w, c in zip(
                self.deviation_credit, self.target, self.punishment_overhead
            )
        )
        return honest_error, deviations

    def cutoff(self, tolerance: F):
        """Return a sufficient horizon, or None if these bounds do not certify."""
        if not isinstance(tolerance, (int, F)) or tolerance <= 0:
            raise ValueError("give a positive rational tolerance")
        eps = F(tolerance)
        if eps <= self.failure:
            return None
        k = max(self.stages, ceil(self.stages / (eps - self.failure)))
        for v, w, overhead in zip(
            self.deviation_credit, self.target, self.punishment_overhead
        ):
            room = eps + w - v
            if room <= 0:
                return None
            k = max(k, ceil((self.stages + overhead) / room))
        return k


def _profile(sizes, x):
    if len(x) != len(sizes):
        raise ValueError("one action distribution per player required")
    rows = tuple(tuple(map(probability, row)) for row in x)
    for m, row in zip(sizes, rows):
        if len(row) != m or sum(row) != 1:
            raise ValueError("invalid action distribution")
    return rows


def _rival_weights(x, a):
    return tuple(
        prod((row[b] for j, (row, b) in enumerate(zip(x, a)) if j != i), start=F(1))
        for i in range(len(x))
    )


def verify(game: Game, plan: Plan) -> Certificate:
    """Backward induction conditional on public memory, with exact rationals.

    Invalid data raise ValueError. Finite memory may encode the whole history.
    On a given stage the script enumerates plays reachable with at most one
    unsupported move, including all possibilities under unilateral deviation.
    """
    sizes = tuple(game.sizes)
    n = len(sizes)
    if not n or not all(type(m) is int and m > 0 for m in sizes) or max(sizes) < 2:
        raise ValueError("the game must have at least one nontrivial action set")
    if type(plan.stages) is not int or plan.stages <= 0:
        raise ValueError("expected a positive integer plan length")
    if len(plan.fallback) != n or len(game.live_at_continue) != n:
        raise ValueError("missing punishment profile or reward")
    live = tuple(map(probability, game.live_at_continue))
    zero = (0,) * n
    table = {}
    for a in product(*(range(m) for m in sizes)):
        if a not in game.outcomes:
            raise ValueError("missing action profile")
        p, r = game.outcomes[a]
        p = probability(p)
        if (p == 0) != (a == zero) or len(r) != n:
            raise ValueError("check the single safe profile and reward dimensions")
        table[a] = (p, tuple(map(probability, r)))
    if len(table) != len(game.outcomes):
        raise ValueError("extraneous action profile")
    kappa = min(p for p, _ in table.values() if p > 0)
    caps, overheads = [], []
    for i, x in enumerate(plan.fallback):
        x = _profile(sizes, x)
        if all(row[0] == 1 for j, row in enumerate(x) if j != i):
            solo = [
                r[i] for a, (_, r) in table.items()
                if a[i] and sum(b != 0 for b in a) == 1
            ]
            caps.append(max([live[i]] + solo))
            overheads.append(1 / kappa)
        else:
            rates = [F(0)] * sizes[i]
            rewards = [F(0)] * sizes[i]
            for a, (p, r) in table.items():
                mass = p * _rival_weights(x, a)[i]
                rates[a[i]] += mass
                rewards[a[i]] += mass * r[i]
            if min(rates) <= 0:
                raise ValueError("a positive rival departure must imply positive rates")
            caps.append(max(g / p for g, p in zip(rewards, rates)))
            overheads.append(1 / min(rates))

    # Enumerate possible public memories. The union may include paths that
    # would require different deviators at different dates, which is harmless.
    memories = {plan.start}
    stages = []
    for t in range(plan.stages):
        step = {}
        following = set()
        for m in memories:
            x = _profile(sizes, plan.play(t, m))
            row = []
            for a, (p, r) in table.items():
                if sum(x[i][a[i]] == 0 for i in range(n)) > 1:
                    continue
                child = None
                if p < 1:
                    child = plan.update(t, m, a)
                    following.add(child)
                weights = _rival_weights(x, a)
                honest = weights[0] * x[0][a[0]]
                row.append((a, p, r, child, honest, weights))
            step[m] = row
        stages.append(step)
        memories = following

    zeros = (F(0),) * n
    values = {}
    for m in memories:
        suspect = plan.assign(m)
        if type(suspect) is not int or not 0 <= suspect < n:
            raise ValueError("invalid player assigned on failure")
        bound = tuple(caps[i] if i == suspect else F(1) for i in range(n))
        values[m] = (zeros, F(1), bound)

    for step in reversed(stages):
        earlier = {}
        for m, row in step.items():
            mean = [F(0)] * n
            fail = F(0)
            by_action = [[F(0)] * size for size in sizes]
            for a, p, r, child, honest, weights in row:
                w, d, v = values[child] if p < 1 else (zeros, F(0), zeros)
                fail += honest * (1 - p) * d
                for i, b in enumerate(a):
                    mean[i] += honest * (p * r[i] + (1 - p) * w[i])
                    by_action[i][b] += weights[i] * (p * r[i] + (1 - p) * v[i])
            earlier[m] = (tuple(mean), fail, tuple(map(max, by_action)))
        values = earlier

    w, d, v = values[plan.start]
    return Certificate(plan.stages, w, d, v, tuple(caps), tuple(overheads))

