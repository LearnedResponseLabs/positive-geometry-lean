# Certificates

Release material for the appendix on six points with a rank-two Gale dual (frozen cells of six points in convex
position).

- `classification.json`: the full table of the 64 sign words of six points with a rank-two Gale dual. For each
  word it gives the normalized signs of the complementary minors, whether the word is affine and convex, the hull
  vertices and facets, and the classification used in the appendix (nonaffine, nonconvex, splittable or freezable).
- `checker.py`: a standalone exact checker. It uses only the Python standard library, and all its arithmetic is in
  integers and rationals. It rebuilds every row from the kernel rows printed in the appendix, without using the
  table's own values, and checks all 4096 choices of inherited facets on the 16 convex words. These include the
  minimum blocking families of Table 4, the blockers of Table 5 and the histogram of blocking families.

Run from the paper directory:

    python3 -B certificates/checker.py certificates/classification.json

It prints a JSON summary containing `"status": "PASS"` and exits 0. The supplied controls for a dropped row, a flipped affine flag and exchanged data in the first two rows all exit 1 with diagnostic messages. The checker tests mathematical values without enforcing strict JSON types.
`--receipt FILE` also writes the summary to `FILE`.
