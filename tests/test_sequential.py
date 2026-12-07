import unittest
from src.model import evaluate_circuit


class SequentialCircuitTests(unittest.TestCase):
    def test_feedback_and_cancellation(self):
        # x*y, then (xy+x)*z. Cancel xyz from the high-degree wire.
        gates = [(2, 4), (16 ^ 2, 8), (16, 8)]
        out, = evaluate_circuit(3, gates, [32 ^ 64])
        self.assertEqual(out, sum(((x & 5) == 5) << x for x in range(8)))

    def test_constant_and_complements(self):
        actual = evaluate_circuit(2, [(1 ^ 2, 1 ^ 4)], [8, 1, 0])
        self.assertEqual(actual, (1, 15, 0))

    def test_reject_forward_reference(self):
        with self.assertRaises(ValueError):
            evaluate_circuit(1, [(2, 4)], [4])
