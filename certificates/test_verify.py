"""Unit checks and a separate brute-force check on a two-stage plan."""
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
import unittest

from examples import cyclic_five, cyclic_three
from verify import Game, Plan, verify


class ExactTests(unittest.TestCase):
    def test_three(self):
        c = verify(*cyclic_three())
        self.assertEqual(c.failure, F(1, 2**24))
        self.assertEqual(c.target, tuple((1 - c.failure) * F(j, 3) for j in (1, 2, 1)))
        self.assertEqual(c.punishment_cap, (F(1, 3),) * 3)
        self.check_cutoff(c, 25258)

    def test_five(self):
        c = verify(*cyclic_five())
        stop = F(4126, 20000)
        u = 1 - stop
        self.assertEqual(c.failure, u**60)
        expected = tuple(
            (1 - u**60) * (F(1, 2) + stop * (2 * u**((i-1) % 5) -
                                            u**((i+1) % 5)) / (4 * (1-u**5)))
            for i in range(5)
        )
        self.assertEqual(c.target, expected)
        self.assertEqual(c.punishment_cap, (F(1, 2),) * 5)
        self.check_cutoff(c, 62506)

    def check_cutoff(self, c, k):
        eps = F(1, 1000)
        self.assertEqual(c.cutoff(eps), k)
        for h in (k, k+1, 10**8):
            honest, dev = c.bounds(h)
            self.assertLessEqual(max(honest, max(dev)), eps)
        honest, dev = c.bounds(k-1)
        self.assertGreater(max(honest, max(dev)), eps)

    def test_large_failure_rejected(self):
        c = verify(*cyclic_three(1))
        self.assertIsNone(c.cutoff(F(1, 1000)))

    def test_unilateral_deviation_detected(self):
        # Always let player 1 (zero-based) quit. Player 0 can gain 1/3 by
        # quitting simultaneously, even though no honest failure is possible.
        game, plan = cyclic_three(3)
        bad = replace(plan, play=lambda t, m: ((1, 0), (0, 1), (1, 0)))
        c = verify(game, bad)
        self.assertEqual(c.failure, 0)
        self.assertEqual(c.deviation_credit[0] - c.target[0], F(1, 3))
        self.assertIsNone(c.cutoff(F(1, 4)))

    def test_input_checks(self):
        game, plan = cyclic_three(3)
        with self.assertRaises(ValueError):
            verify(game, replace(plan, play=lambda t, m: ((0.5, 0.5),)*3))
        outcomes = dict(game.outcomes)
        outcomes[(1, 0, 1)] = (0, (0, 0, 0))
        with self.assertRaises(ValueError):
            verify(replace(game, outcomes=outcomes), plan)
        with self.assertRaises(ValueError):
            verify(game, replace(plan, assign=lambda m: 3))

    def test_against_explicit_history_plans(self):
        # Three players, two stages. The second prescription depends on
        # the first action. Brute-force all on-path responses by any one
        # player, without using the verifier's backwards maximum.
        n = 3
        actions = tuple(product(range(2), repeat=n))
        rates = {a: F(sum(a), 4) for a in actions}
        rewards = {a: tuple(F(1+a[i]+2*a[i-1], 5) for i in range(n))
                   for a in actions}
        game = Game((2,)*n, (0,)*n, {a: (rates[a], rewards[a]) for a in actions})
        first = ((F(1, 3), F(2, 3)), (F(1, 4), F(3, 4)), (F(3, 5), F(2, 5)))

        def play(t, last):
            if t == 0:
                return first
            return tuple(first[(i+sum(last)) % n] for i in range(n))

        plan = Plan(2, (), play, lambda t, m, a: a, lambda m: sum(m) % n, (first,)*3)
        c = verify(game, plan)
        for i in range(n):
            def pr(x, a):
                return prod(x[j][b] for j, b in enumerate(a) if j != i)

            # Direct stationary punishment calculation against the two
            # pure stationary responses.
            caps = []
            for b in (0, 1):
                rates_b = [(rates[a] * pr(first, a), rewards[a][i])
                           for a in actions if a[i] == b]
                den = sum(mass for mass, _ in rates_b)
                caps.append(sum(mass * r for mass, r in rates_b) / den)
            self.assertEqual(c.punishment_cap[i], max(caps))
            values = []
            for b in (0, 1):
                on_path = [a for a in actions if a[i] == b]
                for replies in product((0, 1), repeat=len(on_path)):
                    ev = F(0)
                    for a, reply in zip(on_path, replies):
                        p = rates[a]
                        ev += pr(first, a) * p * rewards[a][i]
                        x = play(1, a)
                        for y in actions:
                            if y[i] == reply:
                                tail = max(caps) if sum(y) % n == i else F(1)
                                ev += pr(first, a) * (1-p) * pr(x, y) * (
                                    rates[y]*rewards[y][i] + (1-rates[y])*tail
                                )
                    values.append(ev)
            self.assertEqual(len(values), 32)
            self.assertEqual(max(values), c.deviation_credit[i])


if __name__ == "__main__":
    unittest.main()

