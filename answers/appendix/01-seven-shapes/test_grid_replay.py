"""Differential tests for the exact row-mask optimization and C++ replay."""
from itertools import product
from random import Random
import unittest

import numpy as np

from grid_replay import GridReplay, pack
from verify_full_20d import _ac_grid, _cells_to_rows, _expand_rows


SIDE = 74


def bands_for(generator, limit):
    distances = generator.integers(1, limit, (3, 3, 2*SIDE+1), dtype=np.int16)
    # Reversing the pieces negates the interval. Individual intervals
    # can be asymmetric about zero, or empty.
    distances = np.maximum(distances, distances.transpose(1, 0, 2)[:, :, ::-1])
    centers = generator.integers(0, limit, distances.shape, dtype=np.int16)
    centers = centers - centers.transpose(1, 0, 2)[:, :, ::-1]
    empty = distances % 11 == 0
    return np.stack((np.where(empty, 1, centers - distances),
                     np.where(empty, -1, centers + distances)), axis=-1)


def compatible(bands, a, b):
    low, high = bands[a[0], b[0], b[1] - a[1] + SIDE]
    return not low <= b[2] - a[2] <= high


class GridReplayTest(unittest.TestCase):
    def test_arc_consistency(self):
        bands = bands_for(np.random.default_rng(481), 80)
        rng = Random(528)
        for _ in range(80):
            cells = [{(rng.randrange(3), rng.randrange(4), rng.randrange(SIDE))
                      for _ in range(rng.randrange(30))} for _ in range(2)]
            target, source = cells
            result = _ac_grid(_cells_to_rows(target), _cells_to_rows(source), bands)
            expected = {a for a in target if any(compatible(bands, b, a) for b in source)}
            self.assertEqual(set(_expand_rows(result)), expected)

    def test_native_against_exhaustive_search(self):
        native = GridReplay(project_rows=False)
        projection = GridReplay(project_rows=True)
        rng = Random(419)
        generator = np.random.default_rng(785)
        outcomes = set()
        for case in range(500):
            bands = bands_for(generator, 10 if case % 3 else 80)
            cells = [sorted({(rng.randrange(3), rng.randrange(5), rng.randrange(SIDE))
                             for _ in range(rng.randrange(1, 5))}) for _ in range(7)]
            allowed = [{p for p in domain if rng.randrange(2)} for domain in cells]
            if case % 4 != 0:
                cells[5], allowed[5] = cells[4], allowed[4]
            fixed = ({0, 1}, {0}, set(), set())[case % 4]
            piece = 2 if fixed == {0, 1} else 1 if case % 4 != 3 else rng.randrange(7)
            if fixed or piece == 1:
                # Group heights with gaps, including a pair crossing a
                # 60-height mask boundary and one wider than a single mask.
                cells[piece] = sorted(set(cells[piece] + [(0, 4, y) for y in (3, 59, 61, 73)]))
            tasks = np.array([(piece, *p) for p in cells[piece]], dtype=np.int64)
            domains = pack([_cells_to_rows(d) for d in cells])
            allowed_rows = pack([_cells_to_rows(d) for d in allowed])
            active = [k for k in range(7) if k not in fixed]

            def brute(pose, outside):
                for combo in product(*([pose] if k == piece else cells[k] for k in active)):
                    selected = dict(zip(active, combo))
                    if outside and all(selected[k] in allowed[k] for k in (4, 5, 6)):
                        continue
                    if all(compatible(bands, a, b) for i, a in enumerate(combo) for b in combo[i+1:]):
                        return True
                return False

            for outside in (False, True) if fixed == {0, 1} else (False,):
                expected = [brute(pose, outside) for pose in cells[piece]]
                got = native.check(domains, bands, tasks, sum(1 << k for k in fixed),
                                   allowed_rows if outside else None)
                self.assertEqual(got.tolist(), expected)
                projected = projection.check(domains, bands, tasks, sum(1 << k for k in fixed),
                                             allowed_rows if outside else None)
                self.assertEqual(projected.tolist(), expected)
                outcomes.update((outside, v) for v in expected)
        self.assertEqual(outcomes, set(product((False, True), repeat=2)))


if __name__ == "__main__":
    unittest.main()
