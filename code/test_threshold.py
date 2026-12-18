"""Boundary, proof and corruption tests for the protected-cut separator."""

from copy import deepcopy
from fractions import Fraction as Q
import json
import unittest

from threshold import (CUT, MAPS, build, check_equivalent, compact, parameters,
                       protected_cuts, verify)


def decision(dfa, word):
    state = dfa["start"]
    for letter in word:
        state = dfa["next"][state]["AB".index(letter)]
    return dfa["accept"][state]


class ThresholdTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.machine = json.loads(json.dumps(build()))
        cls.dfa = compact(cls.machine)

    def test_default(self):
        verify(self.machine)
        check_equivalent(self.machine, self.dfa)
        self.assertLess(len(self.dfa["next"]), len(self.machine["next"]))
        self.assertFalse(decision(self.dfa, "A" * 1000))
        self.assertTrue(decision(self.dfa, "B" * 1000))

    def test_exact_endpoints(self):
        gap = Q(1, 8)
        for word, p in (("", Q(1, 2)), ("A", Q(35, 76)), ("B", Q(791, 1536))):
            for x, expected in ((p, False), (p - gap, True)):
                args = x, gap, Q(1, 2)
                machine = build(*args)
                verify(machine, *args)
                self.assertIs(decision(machine, word), expected)

    def test_extreme_thresholds_and_starts(self):
        for args, flag in (((-1, 1, 0), True), ((1, 2, 1), False)):
            machine = build(*args)
            verify(machine, *args)
            self.assertEqual(compact(machine)["accept"], [flag])

    def test_protection(self):
        tau, _, cuts = parameters(CUT, Q(1, 32), 0)
        self.assertIn(tau, cuts)
        for r, t in MAPS:
            self.assertIn((tau - t) / r, cuts)
        self.assertEqual(protected_cuts(tau, Q(1)), [])
        # Rounding down by less than delta can still cross the decision cut.
        args = Q(7, 16), Q(1, 8), Q(1, 2)
        machine = build(*args)
        machine["scores"][machine["start"]] = str(Q(1, 2) - Q(1, 10000))
        with self.assertRaisesRegex(ValueError, "protected cut"):
            verify(machine, *args)

    def test_corrupt_machine(self):
        for key, value in (("start", -1), ("x", "0"), ("gap", "1")):
            with self.assertRaises(ValueError):
                verify({**self.machine, key: value})
        bad = deepcopy(self.machine)
        bad["next"][0][0] = -1
        with self.assertRaises(ValueError):
            verify(bad)
        bad = deepcopy(self.machine)
        bad["accept"][0] = not bad["accept"][0]
        with self.assertRaises(ValueError):
            verify(bad)

    def test_corrupt_dfa(self):
        bad = deepcopy(self.dfa)
        bad["accept"][-1] = not bad["accept"][-1]
        with self.assertRaises(ValueError):
            check_equivalent(self.machine, bad)

    def test_invalid_inputs(self):
        for args in ((CUT, 0, 0), (CUT, -1, 1), (CUT, 1, 2)):
            with self.assertRaises(ValueError):
                build(*args)


if __name__ == "__main__":
    unittest.main()
