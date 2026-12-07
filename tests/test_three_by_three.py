"""Semantic checks and deliberate corruption tests for the option-B artifacts."""
import contextlib
import copy
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT/'experiments'/f'{name}.py')
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


cert = load('three_by_three_certificate')
upper = load('three_by_three_upper')


class ThreeByThreeTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((ROOT/'certificates/three-by-three-lower-compact.json').read_text())

    def check(self, data):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'certificate.json'
            path.write_text(json.dumps(data))
            with contextlib.redirect_stdout(io.StringIO()):
                cert.verify(path)

    def test_valid_lower_certificate(self):
        self.check(self.data)

    def test_inflated_bound_rejected(self):
        self.data['records'][self.data['root']]['bound'] = 18
        with self.assertRaises(AssertionError):
            self.check(self.data)

    def test_missing_cut_branch_rejected(self):
        node = next(r for r in self.data['records'] if r['rule'] == 'cut')
        node['branches'].pop()
        with self.assertRaises(AssertionError):
            self.check(self.data)

    def test_false_transport_rejected(self):
        edge = next(e for r in self.data['records'] for e in r['branches']
                    if tuple(self.data['records'][e['child']]['basis']) != tuple(e['basis']))
        edge['word'] = []
        with self.assertRaises(AssertionError):
            self.check(self.data)

    def test_polar_rank_matches_coefficient_rank(self):
        for mask in range(512):
            rank = len(cert.canonical([(mask >> (3*i)) & 7 for i in range(3)]))
            self.assertEqual(len(cert.canonical(cert.polar(mask))), 6*rank)

    def test_upper_all_inputs_and_corruption(self):
        c = upper.circuit()
        self.assertTrue(upper.verify(c)['verified'])
        bad = copy.deepcopy(c)
        bad['outputs'][0] ^= 1
        with self.assertRaises(AssertionError):
            upper.verify(bad)


if __name__ == '__main__':
    unittest.main()
