#!/usr/bin/env python3
"""Standalone exact checker: direct kernel determinants, no producer imports.

Usage: python3 -B checker.py TABLE.json [--receipt RECEIPT.json]
All geometry is integer or rational. Checks all 64 words and all 4096
convex-word facet subsets. Failure exits 1 with a local diagnostic.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys


class Rejected(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Rejected(message)


def determinant(a):
    n = len(a)
    total = 0
    for p in permutations(range(n)):
        value = (-1) ** sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        for i in range(n):
            value *= a[i][p[i]]
        total += value
    return total


def sign(x):
    return (x > 0) - (x < 0)


def name(t):
    return ''.join(str(i) for i in t)


def geometry(word):
    s = [1 if c == '+' else -1 for c in word]
    b = [(s[i], i * s[i]) for i in range(6)]
    # Solve the first two coordinates of B a = 0 for each free coordinate.
    # These four independent rows span ker B; no complementary-minor formula.
    a = []
    for j in range(2, 6):
        row = [s[j] * (j - 1) * s[0], -s[j] * j * s[1], 0, 0, 0, 0]
        row[j] = 1
        require(all(sum(row[i] * b[i][k] for i in range(6)) == 0 for k in range(2)),
                word + ': kernel construction')
        a.append(row)
    minors = {t: determinant([[r[i] for i in t] for r in a])
              for t in combinations(range(6), 4)}
    require(all(minors.values()), word + ': zero four-minor')
    normalized = [sign(d * next(iter(minors.values()))) for d in minors.values()]

    # Every positive three-column dependence is obtained by its 2x2 minors.
    # Their sum either supplies a strictly positive row in ker B or is zero.
    h = [0] * 6
    for i, j, k in combinations(range(6), 3):
        cross = lambda u, v: b[u][0] * b[v][1] - b[u][1] * b[v][0]
        weights = [cross(j, k), cross(k, i), cross(i, j)]
        if min(weights) > 0 or max(weights) < 0:
            for index, weight in zip((i, j, k), weights):
                h[index] += abs(weight)
    affine = all(x > 0 for x in h)
    if affine:
        require(all(sum(h[i] * b[i][k] for i in range(6)) == 0 for k in range(2)),
                word + ': positive normalization not in kernel')
        # Replacing the first row of A by h is invertible: its coefficient h[2]>0.
        points = [[Fraction(a[k][i], h[i]) for k in (1, 2, 3)] for i in range(6)]
        for t, d in minors.items():
            affine_d = determinant([[1] * 4] + [[points[i][k] for i in t] for k in range(3)])
            require(affine_d == h[2] * Fraction(d, h[t[0]] * h[t[1]] * h[t[2]] * h[t[3]]),
                    word + ': affine determinant identity')
        realization = {'positive_kernel_vector': h,
                       'points': [[str(x) for x in p] for p in points]}
    else:
        # An explicit strict linear separator proves no positive dependence exists.
        separator = next(([u, v] for u in range(-20, 21) for v in range(-20, 21)
                          if all(u * x + v * y > 0 for x, y in b)), None)
        require(separator is not None, word + ': no affine or separating certificate')
        realization = {'strict_separator': separator,
                       'evaluations': [separator[0] * x + separator[1] * y for x, y in b]}

    # Direct determinant of ordered columns determines the side of a triple.
    sides = {}
    for t in combinations(range(6), 3):
        sides[name(t)] = [0 if i in t else sign(determinant([[r[j] for j in t + (i,)] for r in a]))
                         for i in range(6)]
    facets = sorted(t for t, vals in sides.items() if not (min(vals) < 0 < max(vals)))
    vertices = sorted({int(x) for f in facets for x in f})
    require(bool(facets) == affine, word + ': affine/facet crosscheck')
    return normalized, affine, facets, vertices, sides, realization


def validate(data):
    require(data.get('schema') == 'gale-six-v1', 'wrong schema')
    require(data.get('labels') == list(range(6)), 'wrong labels')
    require(data.get('word_order') == 'minus before plus', 'wrong word order convention')
    rows = data.get('rows', [])
    words = [''.join(x) for x in product('-+', repeat=6)]
    require([r.get('word') for r in rows] == words, 'word coverage/order: expected all 64 words')
    totals = Counter()
    realizations = {}
    all_decisions = 0
    frozen_total = 0
    smaller_certificates = 0
    minimum_families_total = 0
    for row in rows:
        w = row['word']
        minors, affine, fs, vertices, sides, realization = geometry(w)
        realizations[w] = realization

        def equal(key, expected):
            require(row.get(key) == expected, w + ': ' + key + ' mismatch')

        equal('normalized_minor_signs', minors)
        equal('affine', affine)
        equal('facets', fs)
        equal('hull_vertices', vertices)
        convex = len(vertices) == 6
        equal('convex', convex)
        if not convex:
            category = 'nonconvex_' + str(len(vertices)) if affine else 'nonaffine'
            equal('classification', category)
            totals[category] += 1
            continue
        raw = sorted(set(sides) - set(fs))
        equal('splits', raw)
        blockers = {t: [f for f in fs if min(sides[t][int(x)] for x in f) < 0
                       < max(sides[t][int(x)] for x in f)] for t in raw}
        equal('blockers', blockers)
        permanent = [t for t in raw if not blockers[t]]
        equal('survivors_all_facets', permanent)

        # First validate claimed blocking families directly, before comparing lists.
        for family in row.get('minimum_families', []):
            require(len(set(family)) == len(family) and set(family) <= set(fs),
                    w + ': invalid facet family')
            survivor = next((t for t in raw if not set(family).intersection(blockers[t])), None)
            require(survivor is None, w + ': non-blocking family ' + ','.join(family)
                    + '; surviving split ' + str(survivor))

        decisions = []
        frozen = []
        families = []
        for mask in range(2 ** len(fs)):
            fam = [f for j, f in enumerate(fs) if (mask // (2 ** j)) % 2]
            survivors = [t for t in raw if all(not (min(sides[t][int(x)] for x in f) < 0
                                                    < max(sides[t][int(x)] for x in f)) for f in fam)]
            decisions.append(min(survivors) if survivors else None)
            families.append(fam)
            if not survivors:
                frozen.append(mask)
            all_decisions += 1
        equal('family_survivor', decisions)
        minimum = min((len(families[m]) for m in frozen), default=None)
        minimum_families = [families[m] for m in frozen if len(families[m]) == minimum]
        equal('minimum_blocker_size', minimum)
        witness = row.get('disjoint_blocker_witness')
        if frozen:
            require(isinstance(witness, list) and len(witness) == minimum
                    and len(set(witness)) == minimum and set(witness) <= set(raw),
                    w + ': invalid disjoint-blocker lower bound')
            blocked_sets = [set(blockers[t]) for t in witness]
            require(all(blocked_sets) and sum(map(len, blocked_sets)) == len(set.union(*blocked_sets)),
                    w + ': lower-bound blocker sets not disjoint')
        else:
            require(witness is None, w + ': unexpected lower-bound witness')
        equal('minimum_families', minimum_families)
        minimal_families = []
        for m in frozen:
            fam = set(families[m])
            if not any(set(families[n]) < fam for n in frozen):
                minimal_families.append(families[m])
        equal('inclusion_minimal_families', sorted(minimal_families))
        equal('blocking_histogram', [sum(len(families[m]) == k for m in frozen) for k in range(9)])
        category = 'freezable' if frozen else 'splittable'
        equal('classification', category)
        totals[category] += 1
        frozen_total += len(frozen)
        minimum_families_total += len(minimum_families)
        if frozen:
            # Octahedral hull: exactly three missing edges forming a perfect matching.
            edges = {e for f in fs for e in combinations(map(int, f), 2)}
            nonedges = sorted(set(combinations(range(6), 2)) - edges)
            require(len(nonedges) == 3 and sorted(x for e in nonedges for x in e) == list(range(6)),
                    w + ': hull not octahedral')
            for fam in minimum_families:
                covered = Counter(e for f in fam for e in combinations(map(int, f), 2))
                require(set(covered) == edges and set(covered.values()) == {1},
                        w + ': minimum family does not cover each hull edge once')
            require(Counter(map(len, minimal_families)) == {4: 2, 5: 6, 6: 1},
                    w + ': inclusion-minimal family census')
            smaller_certificates += sum(len(fam) < minimum for fam in families)
    expected = {'nonaffine': 12, 'nonconvex_4': 12, 'nonconvex_5': 24, 'splittable': 12, 'freezable': 4}
    require(dict(totals) == expected, 'count reconciliation discrepancy: ' + str(dict(totals)))
    return {'status': 'PASS', 'arithmetic': 'exact integers and rationals',
            'words': len(rows), 'counts': dict(totals), 'convex_words': totals['splittable'] + totals['freezable'],
            'family_decisions': all_decisions, 'frozen_family_decisions': frozen_total,
            'nonblocking_family_decisions': all_decisions - frozen_total,
            'minimum_families_total': minimum_families_total,
            'octahedral_families_below_minimum': smaller_certificates,
            'affine_realizations_and_nonaffine_separators': realizations}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('table', type=Path)
    parser.add_argument('--receipt', type=Path)
    args = parser.parse_args()
    try:
        result = validate(json.loads(args.table.read_text()))
    except (Rejected, ValueError, TypeError, KeyError) as exc:
        print('REJECT: ' + str(exc))
        return 1
    if args.receipt:
        args.receipt.write_text(json.dumps(result, sort_keys=True, indent=2) + '\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'affine_realizations_and_nonaffine_separators'}, sort_keys=True))
    return 0


if __name__ == '__main__':
    sys.exit(main())
