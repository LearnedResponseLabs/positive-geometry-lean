# Luce permutations: Lean statements and proofs

This library accompanies the cycles paper and the total-variation and excedances note. The papers present proof candidates pending external mathematical review.

The two papers contain 70 numbered results: 58 in the cycles paper and twelve in the note (theorems, lemmas, propositions, corollaries, the hypothesis and the conjecture; remarks are not counted). There are 62 Lean statement definitions. Eight results of the note have written proofs but no Lean statement or proof here: Proposition 3.5 and the seven results of its Subsection 3.1, Lemma 3.7 to Proposition 3.13. The note's other four results (Theorems 2.1 and 3.1, Propositions 3.2 and 4.1) are statement coverage only: each is a Lean definition of the statement, as a proposition, with no proof or derivation in this library, and no comparison group selects it.

The Lean source contains proof terms for eighteen full numbered cycles statements, eight outright and ten from stated premises. It also derives Proposition 9.2(b) from Lemma 8.2. The derivation of Lemma 10.6 assumes the Lean statements of Lemmas 10.1 and 10.5. The latter packages the clock estimates together with singleton supply. Both premises remain unproved in this library. The main theorems are not fully machine-checked. The 36 supporting TwoPaths targets are internal proof structure, not 36 additional paper results.

Formalization qualification for Theorem 2.10: the Lean prefactor C and onset n0 may depend on the slope sequence and arrangement. The paper uses C_kappa; sequence-uniform prefactor dependence is not established by this formal statement. The explicit exponent in Lean does not remove that quantifier difference.

The formal source has passed a fresh local build, axiom checks, default-kernel and nanoda checks for all ten comparison groups, and five refusal controls. Retained proof exports were also compared with the reference development. These checks validate the formal statements and their explicit premises; they do not discharge unproved premises or replace external mathematical review. See [VERIFYING.md](VERIFYING.md) for the portable offline verifier and its limits, and checks/validation.json for the recorded results.

Ten comparison groups select 61 theorem roots, including the composed proof of Proposition 9.3. These verification roots are not a count of numbered paper results.

Lean v4.33.0-rc1 and the dependency revisions in lean/lake-manifest.json are required. Challenge modules contain deliberate comparison placeholders; proof modules must not rely on them. Read checks/result_mapping.json for exact premises and proof terms. The historical propositions seedIrregularEnvelope and seed_lem_bins in Restatements are retained only for comparison and are not asserted as current paper claims. Their transfer implications do not prove those premises or the frequency estimate.

| Paper | Result | Lean status |
|---|---|---|
| Cycles | Theorem 2.1 | derived from stated premises |
| Cycles | Theorem 2.2 | stated only |
| Cycles | Theorem 2.3 | derived from stated premises |
| Cycles | Theorem 2.4 | derived from stated premises |
| Cycles | Theorem 2.5 | stated only |
| Cycles | Corollary 2.6 | derived from stated premises |
| Cycles | Corollary 2.7 | derived from stated premises |
| Cycles | Theorem 2.8 | stated only |
| Cycles | Corollary 2.9 | derived from stated premises |
| Cycles | Theorem 2.10 | derived from stated premises |
| Cycles | Theorem 2.11 | derived from stated premises |
| Cycles | Theorem 2.12 | derived from stated premises |
| Cycles | Lemma 3.1 | stated only |
| Cycles | Lemma 3.3 | proved outright |
| Cycles | Lemma 3.4 | proved outright |
| Cycles | Proposition 3.5 | stated only |
| Cycles | Lemma 4.1 | stated only |
| Cycles | Lemma 4.2 | proved outright |
| Cycles | Lemma 4.3 | proved outright |
| Cycles | Lemma 4.4 | proved outright |
| Cycles | Lemma 4.5 | stated only |
| Cycles | Lemma 5.1 | stated only |
| Cycles | Lemma 5.2 | stated only |
| Cycles | Proposition 5.3 | stated only |
| Cycles | Lemma 6.1 | stated only |
| Cycles | Lemma 6.2 | stated only |
| Cycles | Lemma 6.3 | stated only |
| Cycles | Lemma 6.4 | stated only |
| Cycles | Lemma 7.1 | stated only |
| Cycles | Lemma 7.2 | stated only |
| Cycles | Lemma 8.1 | stated only |
| Cycles | Lemma 8.2 | stated only |
| Cycles | Lemma 9.1 | stated only |
| Cycles | Proposition 9.2 | partially proved |
| Cycles | Proposition 9.3 | proved outright |
| Cycles | Lemma 10.1 | stated only |
| Cycles | Lemma 10.2 | proved outright |
| Cycles | Lemma 10.3 | proved outright |
| Cycles | Lemma 10.4 | stated only |
| Cycles | Lemma 10.5 | stated only |
| Cycles | Lemma 10.6 | derived from stated premises |
| Cycles | Proposition 10.7 | stated only |
| Cycles | Lemma 10.8 | stated only |
| Cycles | Lemma 10.9 | stated only |
| Cycles | Lemma 10.10 | stated only |
| Cycles | Lemma 10.11 | stated only |
| Cycles | Lemma 10.12 | stated only |
| Cycles | Lemma 10.13 | stated only |
| Cycles | Lemma 11.1 | stated only |
| Cycles | Lemma 11.2 | stated only |
| Cycles | Lemma 11.3 | stated only |
| Cycles | Proposition 11.4 | stated only |
| Cycles | Lemma 11.5 | stated only |
| Cycles | Lemma 11.6 | stated only |
| Cycles | Lemma 11.7 | stated only |
| Cycles | Hypothesis 11.8 | stated only |
| Cycles | Proposition 11.9 | stated only |
| Cycles | Conjecture 11.10 | stated only |
| TV note | Theorem 2.1 | stated only |
| TV note | Theorem 3.1 | stated only |
| TV note | Proposition 3.2 | stated only |
| TV note | Proposition 3.5 | not formalized |
| TV note | Lemma 3.7 | not formalized |
| TV note | Theorem 3.8 | not formalized |
| TV note | Theorem 3.9 | not formalized |
| TV note | Corollary 3.10 | not formalized |
| TV note | Proposition 3.11 | not formalized |
| TV note | Proposition 3.12 | not formalized |
| TV note | Proposition 3.13 | not formalized |
| TV note | Proposition 4.1 | stated only |
