"""Independent finite checks of the arithmetic, restriction classes, and SAT log."""
import hashlib
import json
import sys
import tempfile
import unittest
from collections import Counter
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "experiments"))
from model import actions, anf, basis, mm, strassen, target
from synthesis_cegis import encode, evaluate


class BooleanModel(unittest.TestCase):
    def test_strassen_all_inputs(self):
        for x in range(256):
            a, b, c, d, e, f, g, h = [(x >> i) & 1 for i in range(8)]
            expected = (a*e ^ b*g, a*f ^ b*h, c*e ^ d*g, c*f ^ d*h)
            actual = tuple((target(x) >> i) & 1 for i in range(4))
            self.assertEqual(actual, expected)
            self.assertEqual(strassen(x), target(x))

    def test_squarefree_anf(self):
        coordinate_monomials = [
            ((0, 4), (1, 6)), ((0, 5), (1, 7)),
            ((2, 4), (3, 6)), ((2, 5), (3, 7)),
        ]
        for monomials in coordinate_monomials:
            table = 0
            for x in range(256):
                value = sum(((x >> i) & 1) * ((x >> j) & 1) for i, j in monomials) % 2
                table |= value << x
            normal_form = sum(1 << ((1 << i) | (1 << j)) for i, j in monomials)
            self.assertEqual(anf(table, 8), normal_form)
            self.assertEqual(anf(normal_form, 8), table)
        # (ab+c)(a+d) has an ab term because a*a = a.
        table = 0
        for x in range(16):
            a, b, c, d = [(x >> i) & 1 for i in range(4)]
            table |= ((a*b ^ c) * (a ^ d)) << x
        self.assertEqual(anf(table, 4), sum(1 << v for v in [3, 5, 11, 12]))

    def test_polar_rank(self):
        ranks = []
        for mask in range(1, 16):
            def f(x):
                return (target(x) & mask).bit_count() % 2

            coordinates = [1 << i for i in range(8)]
            rows = [
                sum((f(x ^ y) ^ f(x) ^ f(y) ^ f(0)) << j for j, y in enumerate(coordinates))
                for x in coordinates
            ]
            self.assertEqual(basis(rows), basis(reversed(rows)))
            ranks.append(len(basis(rows)))
        self.assertEqual(Counter(ranks), Counter({4: 9, 8: 6}))

    def test_final_gate_removal_masks(self):
        # Free row/column operations must erase the last gate in both the
        # upper-right channel and the trace. A 2x2 identity is mask 9.
        gl = [p for p in range(16) if any(mm(p, q) == 9 for q in range(16))]
        self.assertEqual(len(gl), 6)
        for last_mask in range(16):
            transformed = (mm(mm(p, last_mask), q) for p, q in product(gl, repeat=2))
            self.assertTrue(any(mask & 2 == 0 and (mask & 9).bit_count() % 2 == 0
                                for mask in transformed))


class RecordedModels(unittest.TestCase):
    def test_cegis_encodings_and_models(self):
        transcript = json.loads((ROOT / "certificates/synthesis-cegis.json").read_text())
        history = transcript["history"]
        self.assertEqual([len(entry["rows"]) for entry in history], list(range(8, 32)))
        with tempfile.TemporaryDirectory() as tmp:
            cnf = Path(tmp) / "instance.cnf"
            failures = None
            previous_rows = set()
            for entry in history:
                rows = entry["rows"]
                if previous_rows:
                    new_rows = set(rows) - previous_rows
                    self.assertEqual(len(new_rows), 1)
                    self.assertTrue(new_rows <= failures)
                formula, _ = encode(rows, 6)
                formula.emit(cnf)
                self.assertEqual(hashlib.sha256(cnf.read_bytes()).hexdigest(), entry["sha256"])
                self.assertEqual(entry["returncode"], 10)
                failures = {v for v in range(256) if evaluate(entry["masks"], v) != target(v)}
                self.assertTrue(failures.isdisjoint(rows))
                self.assertEqual(len(failures), entry["errors"])
                previous_rows = set(rows)


class Symmetry(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.group = list(actions())
        cls.saved = json.loads((ROOT / "certificates/orbits.json").read_text())

    def test_actions_on_target(self):
        self.assertEqual(len(set(self.group)), 432)
        targets = [target(x) for x in range(256)]
        for action in self.group:
            # Recover the action on points from its stored action on covectors.
            coordinates = [action[1 << i] for i in range(8)]
            output = {}
            for x in range(256):
                y = sum(((x & c).bit_count() % 2) << i for i, c in enumerate(coordinates))
                self.assertEqual(output.setdefault(targets[x], targets[y]), targets[y])
            self.assertEqual(set(output.values()), set(range(16)))
            self.assertTrue(all(output[a ^ b] == output[a] ^ output[b]
                                for a, b in product(range(16), repeat=2)))

    def test_hyperplane_and_first_gate_orbits(self):
        normals = set()
        self.assertEqual(len(self.saved["hyperplanes"]), 6)
        for representative, count in self.saved["hyperplanes"].items():
            orbit = {action[int(representative)] for action in self.group}
            self.assertEqual(len(orbit), count)
            self.assertTrue(orbit.isdisjoint(normals))
            normals.update(orbit)
        self.assertEqual(normals, set(range(1, 256)))
        planes = set()
        self.assertEqual(len(self.saved["planes"]), 72)
        for a, b, count, _ in self.saved["planes"]:
            orbit = {tuple(sorted((action[a], action[b], action[a ^ b]))) for action in self.group}
            self.assertEqual(len(orbit), count)
            self.assertTrue(orbit.isdisjoint(planes))
            planes.update(orbit)
        self.assertEqual(len(planes), 255 * 254 // 6)


if __name__ == "__main__":
    unittest.main()
