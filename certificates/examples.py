"""Two exact finite-plan certificates, with display decimals for readability."""
from fractions import Fraction as F
from itertools import product

from verify import Game, Plan, verify


def rotating_game(n, absorption, permanent, chance, length):
    """All rewarded transitions start paying in the next period.

    If a player other than the designated one tries and survives, continue
    forever. If the prescribed deadline is reached unflagged, assign player 0.
    A memory of -1 means no one has been flagged yet.
    """
    never = (F(1), F(0))
    play_all_continue = (never,) * n

    def play(t, m):
        return tuple((1 - chance, chance) if i == t % n and m == -1 else never
                     for i in range(n))

    def update(t, m, a):
        if m != -1:
            return m
        return next((i for i, b in enumerate(a) if b and i != t % n), -1)

    game = Game(
        (2,) * n,
        (F(0),) * n,
        {a: (absorption if any(a) else F(0), permanent(a))
         for a in product(range(2), repeat=n)}
    )
    plan = Plan(length, -1, play, update, lambda m: max(m, 0),
                (play_all_continue,) * n)
    return game, plan


def cyclic_three(length=24):
    # Flesch, Thuijsman and Vrieze (1997). Divide all payoffs by three.
    def permanent(a):
        out = []
        for i in range(3):
            before, after = a[i - 1], a[(i + 1) % 3]
            out.append(F(1 - before if a[i] else before * (3 - 2 * after), 3))
        return tuple(out)
    return rotating_game(3, F(1), permanent, F(1, 2), length)


def cyclic_five(length=60):
    def permanent(a):
        return tuple(F(2 + (1 - a[i]) * (2 * a[i - 1] - a[(i + 1) % 5]), 4)
                     for i in range(5))
    return rotating_game(5, F(1, 2), permanent, F(4126, 10000), length)


def report(name, example, eps):
    game, plan = example()
    c = verify(game, plan)
    k = c.cutoff(eps)
    if k is None:
        raise ArithmeticError("certificate failed")
    h, gains = c.bounds(k)
    if max(h, max(gains)) > eps:
        raise ArithmeticError("incorrect horizon")
    print(name)
    print("Exact tolerance", eps)
    print("Plan length", c.stages)
    print("Sufficient horizon", k)
    print("Target, rounded", tuple(round(float(w), 9) for w in c.target))
    print("Honest survival, rounded", float(c.failure))
    print("Honest error bound at cutoff, rounded", float(h))
    print("Largest deviation bound above target at cutoff, rounded", float(max(gains)))
    print("Player attaining that bound (one-based)", 1 + gains.index(max(gains)))
    print()


if __name__ == "__main__":
    report("Cyclic three, rewards divided by 3", cyclic_three, F(1, 1000))
    report("Cyclic five, rewards in [0,1]", cyclic_five, F(1, 1000))

