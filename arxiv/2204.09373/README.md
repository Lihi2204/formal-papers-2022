# On Lipschitz Functions on Groups Equipped with Conjugation-Invariant Norms

Lean 4 formalization of Jarek Kędra, *On Lipschitz functions on groups equipped with
conjugation-invariant norms* (`arXiv:2204.09373`, source `2023-08-03-lqm-lipschitz.tex`). All
formalized theorems, disproofs, and supporting results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). In particular, the homogeneity claim of
Proposition 11 for `f_ω(g) = lim_ω f(g^n)/n` is formally refuted, while Theorem 1 Part 2 and all
remaining compiled theorems are proved in full (via a logarithmic Cesàro ultralimit
homogenization; see `## Refuted Key Results` and `## Formalization Notes`).

## Formalization Notes

All items below refer to the compiled LaTeX source
`2023-08-03-lqm-lipschitz.tex` of Jarek Kędra,
*On Lipschitz functions on groups equipped with conjugation-invariant norms* (`arXiv:2204.09373`).
Every counterexample and disproof cited below is proved under standard Lean axioms.

### 1. Proposition 11 (`2023-08-03-lqm-lipschitz.tex:256-267, 678-685`) — Homogeneity of `f_ω`

- **Compiled statement**: For a Lipschitz function `f : G → ℝ` on a bi-invariant metric group and
  a linear non-principal ultrafilter `ω` on `ℕ` (containing `kℕ` for every `k > 0`), the ultralimit
  `f_ω(g) = lim_ω f(g^n)/n` is claimed to be a homogeneous partial quasimorphism.
- **Note**: The partial-quasimorphism and antisymmetry properties hold for every
  non-principal ultrafilter `ω` (proved in
  `Papers.arxiv_2204_09373.ultraHomogenisation_isPartialQuasimorphism` and
  `Papers.arxiv_2204_09373.ultraHomogenisation_isAntisymmetric`). However, the homogeneity step
  at `2023-08-03-lqm-lipschitz.tex:682-685` asserts
  `lim_ω f(g^(k n)) / (k n) = lim_ω f(g^n) / n` from `ω(kℕ) = 1`. Membership `kℕ ∈ ω` does not
  imply invariance of `ω` under the multiplication map `n ↦ k * n`; in fact, partitioning
  `ℕ \ {0}` by the parity of the 2-adic valuation shows no non-principal ultrafilter on `ℕ` is
  invariant under `n ↦ 2 * n`
  (`Papers.arxiv_2204_09373.not_exists_mul_two_invariant_free_ultrafilter`).
- **Formal disproof & non-vacuity**: On `Multiplicative ℤ` with its standard bi-invariant word
  metric (`Papers.arxiv_2204_09373.isBiInvariantWordMetric_multiplicative_int`), the explicit
  function `oscLipschitz(n) = n * sin(π * log_2 |n|)` (`oscLipschitz(0) = 0`) is antisymmetric,
  Lipschitz, and a partial quasimorphism, yet `f_ω` fails homogeneity for *every* non-principal
  ultrafilter `ω` (in particular, every linear ultrafilter):
  - `Papers.arxiv_2204_09373.refutation_proposition_homo_pqm_homogeneity`
  - `Papers.arxiv_2204_09373.refutation_proposition_homo_pqm_linear`
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2204_09373.exists_isLinearUltrafilter`.
- **Downstream resolution**: Theorem 1 Part 2 remains true as stated. Replacing
  `f_ω` by the logarithmic Cesàro ultralimit
  `logCesaroHomogenisation ω f g = lim_ω ((∑_{m=1}^N f(g^m)/m^2) / (∑_{m=1}^N 1/m))`
  produces a genuinely homogeneous, antisymmetric partial quasimorphism
  (`Papers.arxiv_2204_09373.logCesaroHomogenisation_isSemiHomogeneous`,
  `Papers.arxiv_2204_09373.logCesaroHomogenisation_isPartialQuasimorphism`,
  `Papers.arxiv_2204_09373.logCesaroHomogenisation_isAntisymmetric`), completing the proof of
  `Papers.arxiv_2204_09373.theorem_main_part2_iff`.

### 2. Theorem 1 Part 1 (`2023-08-03-lqm-lipschitz.tex:135-138, 558-573`) — Normalization `f(1) = 0`

- **Compiled statement**: A function `f : G → ℝ` on a group with a bi-invariant word metric is
  Lipschitz if and only if it is a partial quasimorphism relative to `‖·‖` and bounded on the
  generating set.
- **Note**: Evaluating the partial-quasimorphism inequality at `g = h = 1` forces
  `|f(1)| ≤ D * min {‖1‖, ‖1‖} = 0`, so every partial quasimorphism satisfies `f(1) = 0`. In the
  proof at `2023-08-03-lqm-lipschitz.tex:568-570`, the inequality
  `2C‖h‖ + |f(1)| ≤ (2C + |f(1)|)‖h‖` requires `‖h‖ ≥ 1` (`h ≠ 1`), leaving out `h = 1`.
- **Formal counterexample & adjusted formulation**:
  - Counterexample: `Papers.arxiv_2204_09373.refutation_theorem_main_part1_without_map_one`
    shows that the constant function `f ≡ 1` on `Multiplicative ℤ` with generating set `{±1}` is
    Lipschitz yet not a partial quasimorphism.
  - Adjusted formulation: `Papers.arxiv_2204_09373.theorem_main_part1_iff` proves
    `(IsLipschitzOnGroup f ∧ f 1 = 0) ↔ (Group.IsPartialQuasimorphism biInvariantNorm f ∧ BddOn S)`,
    and `Papers.arxiv_2204_09373.theorem_main_part1_sub_one_iff` states the equivalent
    formulation for `g ↦ f g - f 1`.
  - The same normalization `f(1) = 0` is noted in Section 1, Example 6
    (`2023-08-03-lqm-lipschitz.tex:179-185`; see
    `Papers.arxiv_2204_09373.isQuasimorphism_isPartialQuasimorphism_of_wordMetric`).

### 3. Proposition 13 (`2023-08-03-lqm-lipschitz.tex:288-307`) — Well-Definedness of `F_ω` on `Cone_ω(G)`

- **Compiled statement**: Before Proposition 13, `F_ω([g_n]) = lim_ω f(g_n)/n` is
  defined on the quotient `Cone_ω(G)` assuming only `|f(g)| ≤ C ‖g‖`.
- **Note**: The norm-Lipschitz bound `|f(g)| ≤ C ‖g‖` alone does not imply that
  `lim_ω f(g_n)/n` is independent of the choice of representative `(g_n)` in `Cone_ω(G)`.
- **Formal counterexample & repair**:
  - Counterexample: `Papers.arxiv_2204_09373.refutation_coneMap_wellDefined_of_normLipschitz_only`
    shows that `evenLinearMap` (`2k ↦ 2k`, `2k + 1 ↦ 0`) on `Multiplicative ℤ` satisfies
    `|f(g)| ≤ ‖g‖`, while `(2n)` and `(2n + 1)` represent the same element of `Cone_ω(ℤ)` with
    ultralimits `2 ≠ 0`.
  - Repair: `F_ω` *is* well-defined on `Cone_ω(G)` under the exact hypotheses of Item 1
    (`Papers.arxiv_2204_09373.conePreMap_eq_of_coneMk_eq_of_isPartialQuasimorphism`) and Item 2
    (`Papers.arxiv_2204_09373.conePreMap_eq_of_coneMk_eq_of_sublinear`), yielding all three items
    of Proposition 13.

### 4. Minor Typographical Note in Lemma 7 (`2023-08-03-lqm-lipschitz.tex:532`)

- In `2023-08-03-lqm-lipschitz.tex:532`, the norm bound writes `‖c_1 ⋯ c_n‖` where the
  factorization in Equation (2.1) (line 526) has `n - 1` factors `c_1 ⋯ c_{n-1}`. The
  formalization (`Papers.arxiv_2204_09373.commutator_trick_norm_le`) establishes the bound
  `2 * (n - 1 : ℕ) * min (ν g) (ν h)` for the product of those `n - 1` factors.

## Source & Attribution

- **Title**: *On Lipschitz functions on groups equipped with conjugation-invariant norms*
- **Author(s)**: Jarek Kędra
- **Copyright**: Copyright © 2022 Jarek Kędra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09373 (`arXiv:2204.09373v2`, `2023-08-03-lqm-lipschitz.tex`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled theorem, proposition, lemma, and corollary of `2023-08-03-lqm-lipschitz.tex`
(`arXiv:2204.09373`) is formally addressed under standard Lean axioms:

- **Proved in full (including de Bruijn–Erdős Theorem 23 from first principles)**:
  - **Theorem 1**: Part 1 with the sharp normalization `f 1 = 0` (together
    with a formal counterexample for `f ≡ 1` when `f 1 = 0` is omitted; see `## Formalization Notes`), and
    Part 2 in full without modification.
  - **Proposition 8**: convergence of the homogenisation
    `lim_{n → ∞} f(g^n)/n` under a monotone defect bound `φ` with `∫_1^∞ φ(t)/t^2 dt < ∞`, proved
    from a direct formalization of de Bruijn–Erdős (1952, Theorem 23).
  - **Proposition 13**: induced maps `F_ω` on the asymptotic cone
    `Cone_ω(G)` (Items 1, 2, and 3, together with a formal counterexample showing that
    `|f(g)| ≤ C ‖g‖` alone does not suffice for well-definedness on the quotient; see `## Formalization Notes`).
  - **Proposition 14**: pullbacks `F ∘ η` of Lipschitz functions on
    `Cone_ω(G)` with `F 1 = 0` are partial quasimorphisms.
  - **Lemma 5 & Corollary 6**: quasi-isometry
    between a bi-invariant length metric and its unit-ball word metric, and its specialization to
    `Cone_ω(G)`.
  - **Lemma 7**: commutator-conjugate factorization of
    `((g * h)^n)⁻¹ * (g^n * h^n)` and the `2(n - 1) min {‖g‖, ‖h‖}` norm estimate.
  - Supporting remarks and examples: bi-invariance of word metrics iff normality of the symmetric
    generating set, equivalence of antisymmetry + homogeneity with integer-power homogeneity,
    quasimorphisms (Section 1, Example 6), standard walks with infinitely many subsequential limit
    slopes (Section 1, Example 9), translation length (Section 1, Example 10), word norms,
    commutator length, maximal word norms (Section 2, Examples 1–3), Calegari–Zhuang
    commutator-length cone homomorphisms (Section 1, Example 16), and asymptotic cone examples
    (Section 2, Example 4, Items 1 [1D] and 5).
- **Refuted sub-claim (with valid replacement for downstream use)**:
  - In **Proposition 11**: the partial-quasimorphism and antisymmetry
    conclusions for `f_ω(g) = lim_ω f(g^n)/n` hold for every non-principal ultrafilter `ω` and are
    proved in full; however, the claim that `f_ω` is homogeneous whenever `ω` is a linear
    ultrafilter is formally refuted (see `## Refuted Key Results` below and `## Formalization Notes`). Because
    the main detection theorem (Theorem 1, Part 2) only requires *some* homogeneous
    antisymmetric partial quasimorphism extending `f'`, we also formalize a valid logarithmic
    Cesàro ultralimit homogenization (`logCesaroHomogenisation`) and complete the proof of Theorem 1
    Part 2 under standard Lean axioms.

## Refuted Key Results

- **Proposition 11 (`2023-08-03-lqm-lipschitz.tex:256-267`, `arXiv:2204.09373`) — homogeneity claim for `f_ω`**: Disproved under standard Lean axioms by `Papers.arxiv_2204_09373.refutation_proposition_homo_pqm_homogeneity` and `Papers.arxiv_2204_09373.refutation_proposition_homo_pqm_linear` (with 2-adic obstruction `Papers.arxiv_2204_09373.not_exists_mul_two_invariant_free_ultrafilter` and standing-hypothesis non-vacuity witness `Papers.arxiv_2204_09373.exists_isLinearUltrafilter`); see `## Formalization Notes`. Downstream results not formalized (depend on refuted Proposition 11 homogeneity): None (Theorem 1 Part 2 is true as stated and is proved unconditionally under standard Lean axioms via `Papers.arxiv_2204_09373.logCesaroHomogenisation`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2204_09373/Defs.lean` | Bi-invariant metrics and conjugation-invariant norms, normal generating sets and bi-invariant word metrics, antisymmetry, undistorted elements, linear ultrafilters (`exists_isLinearUltrafilter`), Section 1 Example 6, Section 2 Examples 1–3, and Lemma 7. |
| `Papers/arxiv_2204_09373/Homogenisation.lean` | de Bruijn–Erdős (1952) Theorem 23, Proposition 8, Section 1 Examples 9–10, Proposition 11 (sound parts + formal refutation of homogeneity), and `logCesaroHomogenisation`. |
| `Papers/arxiv_2204_09373/MainTheorem.lean` | Theorem 1 Part 1 (counterexample without `f 1 = 0` + sharp repaired equivalence) and Part 2 (McShane–Whitney extension, antisymmetrization, logarithmic Cesàro homogenization, and non-vacuity witness). |
| `Papers/arxiv_2204_09373/AsymptoticCone.lean` | Asymptotic cone `AsymptoticCone` (`Group`, `MetricSpace`, `CompleteSpace`, `IsBiInvariantMetric`, `coneEta`), Lemma 5, geodesic structure of `AsymptoticCone`, and Corollary 6. |
| `Papers/arxiv_2204_09373/ConeQuasimorphisms.lean` | Proposition 13 (well-definedness counterexample + Items 1–3), Proposition 14, Section 1 Example 16, and Section 2 Example 4 (Items 1 and 5). |
| `Papers/arxiv_2204_09373.lean` | Top-level export module importing all five submodules. |

## Notes on Literature Examples

Section 1, Example 7 (infinite braid group citing Kotschick, Brandenbursky–Kędra, and
Kimura) and Section 2, Example 4, Items 2–4 (asymptotic cones of nilpotent groups, `S_∞` citing
Karlhofer `arXiv:2203.10889`, and `F_2`) are expository illustrations and external citations in the
introduction and Section 2 rather than numbered theorems proved in the paper.
