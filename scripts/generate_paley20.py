# SPDX-License-Identifier: Apache-2.0
"""Reproduce the original order-20 sign table used by ReflectionTraps.lean.

This implements the classical Paley19 arithmetic directly; no external code is
used. The Lean theorem independently verifies the entire integer Gram matrix.
"""
import json


def main():
    residues = {a * a % 19 for a in range(1, 19)}
    rows = [[1 if i == 0 or j == 0 else
             (-1 if i == j else (1 if (i-j) % 19 in residues else -1))
             for j in range(20)] for i in range(20)]
    for i in range(20):
        for j in range(20):
            assert sum(rows[i][k] * rows[j][k] for k in range(20)) == (20 if i == j else 0)
    masks = [sum(1 << j for j, entry in enumerate(row) if entry == -1) for row in rows]
    print(json.dumps({"construction": "Paley19", "order": 20,
                     "negativeEntryRowMasks": masks,
                     "integerGramChecked": True}, indent=2))


if __name__ == "__main__":
    main()
