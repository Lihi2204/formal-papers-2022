# A $q$-Analog of the Markoff Injectivity Conjecture Holds (`arXiv:2212.09852v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A $q$-analog of the Markoff injectivity conjecture holds*
- **Author(s)**: Sébastien Labbé, Mélodie Lapointe, Wolfgang Steiner
- **Copyright**: Copyright © 2022 Sébastien Labbé, Mélodie Lapointe, Wolfgang Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2212.09852 (`arXiv:2212.09852v4`); DOI: https://doi.org/10.5802/alco.322; Algebraic Combinatorics 6 (2023) 1677-1685
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source version note*: Staged from `arXiv:2212.09852v4` (`qmarkoff.tex`, updated `2024-05-21`), matching *Algebraic Combinatorics* **6** (2023), 1677–1685 with the authors' `v4` revision of $\tau$ and Theorem 3.2 (using $\widehat{v}$ and Footnote 1 noting the $\overline{v}$ wording in the published journal text).

## Scope

This formalization covers under standard Lean axioms all definitions, propositions, lemmas, theorems, worked examples, Remark 2.4 (all root-of-unity cases $k = 1, 2, 3, 4, 5, 6$ and $k \ge 7$), Figure 2 (the $31$ values of $\mu_{\zeta_5}(w)_{12}$ arranged into four regular pentagons, a regular decagon, and the origin), and the open conjectures/questions from `qmarkoff.tex`.

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2212_09852` and exported via `Papers/arxiv_2212_09852.lean`.
- **Footnote 1 verification**: Theorem 3.2 in `arXiv:2212.09852v4` uses $\widehat{v}$ (`hatWord4`) and holds unconditionally (`laurentWordMatrix12_identity2`, `laurentMu12_identity2`, `polyWordMatrix_identity2`, `polyMu12_identity2`); `WordIdentities.lean` also includes compiling counterexamples (`not_laurentWordMatrix12_identity2_barWord4`, `not_laurentMu12_identity2_barWord4`) verifying Footnote 1 regarding the *Algebraic Combinatorics* wording with $\overline{v}$ (`barWord4`).

## Formalization Notes

None.

## Mathematical Overview & Module Map

Binary words over $\{\mathtt{0}, \mathtt{1}\}$ are represented on `List Bool` (`false` = $\mathtt{0}$, `true` = $\mathtt{1}$) and `FreeMonoid Bool`, Christoffel words are bridged directly to `List.lowerChristoffel` (`PaperLib.Combinatorics.Words.Christoffel`), and Markoff triples, Markoff numbers, and Frobenius's Markoff Uniqueness Conjecture use `TauCeti.positiveMarkoffTriples`, `TauCeti.IsMarkoffNumber`, and `TauCeti.MarkoffUniquenessConjecture` (`PaperLib.NumberTheory.Markoff.Coprime`). Matrix morphisms land in `Matrix (Fin 2) (Fin 2) _` and `Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ)` / `ℤ`, and the finite group isomorphisms target `Multiplicative (ZMod 3)`, `QuaternionGroup 2`, `Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)`, and `Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`.

| Paper Section / Result | Module | Key Declarations |
| :--- | :--- | :--- |
| §1 & §3: $L_q, R_q, Q_q, M_q, \mu_q, \sigma$ over commutative rings | `QMarkoffMatrices.lean` | `qMatrixL`, `qMatrixR`, `qMatrixQ`, `qWordMatrix`, `qMu`, `sigmaWord`, `qMu_eq_qWordMatrix_sigmaWord` |
| §1 & §3: $\mathrm{GL}_2(\mathbb{Z}[q^{\pm 1}])$ morphisms, $\mathbb{Z}[X]$ lifts, coefficient nonnegativity, worked examples | `QMarkoffPolynomials.lean` | `laurentWordMatrixGL`, `laurentMuGL`, `laurentMu12`, `polyMu12`, `coeff_polyMu12_nonneg`, `polyMu12_false_false_true_false_true`, `not_injective_laurentMu12` |
| §1: Recursive Christoffel words & mechanical characterization | `ChristoffelWords.lean` | `countZero`, `countOne`, `IsChristoffelWord`, `isChristoffelWord_iff_exists_lowerChristoffel`, `exists_standard_split` |
| §1–§2: Proper Christoffel words, Stern–Brocot slope bijection, recursive Markoff triples, classical $\mu$ | `MarkoffHomomorphism.lean` | `IsProperChristoffelWord`, `properChristoffel_slope_bijective`, `palindrome_of_isChristoffelWord_false_append_true`, `IsRecursiveMarkoffTriple`, `isRecursiveMarkoffTriple_iff`, `mu`, `muGL`, `trace_mu_of_isChristoffelWord` |
| §1: Christoffel–Markoff tree bijection, surjectivity onto Markoff numbers, Conjecture 1.1 | `ChristoffelTree.lean` | `christoffelToOrderedTriple_bijective`, `isMarkoffNumber_iff_exists_christoffelWord`, `MarkoffInjectivityConjecture`, `markoffInjectivityConjecture_iff_markoffUniquenessConjecture` |
| §1–§2: $q = 1$ bridge; §2: Lemma 2.1, Lemma 2.2, Proposition 2.3; §1: **Theorem 1.2** | `MainInjectivity.lean` | `qMu_one_eq_mu`, `bijOn_mu_12_iff_markoffInjectivityConjecture`, `zeta`, `qMu_zeta_six`, `qMu_zeta_six_12`, `sixCone`, `qMu_zeta_six_12_mem_sixCone`, `eq_nil_iff_qMu_zeta_six_12_eq_zero`, `counts_eq_of_qMu_zeta_six_12_eq`, `injOn_qMu_zeta_six_12_christoffel`, `injOn_laurentMu12_christoffel`, `injOn_polyMu12_christoffel` |
| §2, Remark 2.4: Monoids for $k = 1, 2, 6, \ge 7$, $C_3$, $(\mathbb{N}^2, +)$, mod $2$ congruences | `ModularMonoids.lean` | `qMuMonoid`, `qMuNormalizedMonoid`, `IsFiniteGroupSubmonoid`, `qMuNormalizedMonoid_two_equiv`, `mu_mod_two_eq_zero_iff_qMu_zeta_two`, `mu_mod_two_eq_one_iff_qMu_zeta_two`, `qMuMonoid_six_equiv`, `charpoly_qMuGen_false_normalized`, `infinite_qMuMonoid_of_ge_seven`, `infinite_closure_qMuGen_false_of_ge_seven` |
| §2, Remark 2.4: Case $k = 3$ ($Q_8$ and mod $3$ congruences) | `ModularCubic.lean` | `qMuNormalizedMonoid_three_equiv`, `isFiniteGroupSubmonoid_qMuMonoid_three`, `mu_mod_three_eq_zero_iff_qMu_zeta_three`, `mu_mod_three_eq_one_iff_qMu_zeta_three`, `mu_mod_three_eq_two_iff_qMu_zeta_three` |
| §2, Remark 2.4: Case $k = 4$ ($\mathrm{SL}_2(\mathbb{F}_3)$ and mod $4$ congruences) | `ModularSpecialLinear.lean` | `qMuNormalizedMonoid_four_equiv`, `isFiniteGroupSubmonoid_qMuMonoid_four`, `mu_mod_four_eq_zero_iff_qMu_zeta_four`, `mu_mod_four_odd_iff_qMu_zeta_four`, `mu_mod_four_eq_two_iff_qMu_zeta_four` |
| §2, Remark 2.4: Case $k = 5$ ($\mathbb{Z}[\zeta_5]$ and $\mathrm{SL}_2(\mathbb{F}_5)$) | `ZetaFiveGroup.lean` | `ZetaFiveRing`, `zetaFiveToComplex`, `zetaFiveToComplex_injective`, `qMuNormalizedMonoid_five_equiv`, `isFiniteGroupSubmonoid_qMuMonoid_five` |
| §2, Remark 2.4 & Figure 2: $31$ values of $\mu_{\zeta_5}(w)_{12}$, pentagon/decagon geometry, mod $5$ deduction, full finite-group dichotomy | `ZetaFiveGeometry.lean` | `zetaFiveAllValues`, `zetaFiveValSet`, `regularPolygonVertices`, `ncard_zetaFiveAllValues`, `pairwise_disjoint_zetaFiveValSet`, `mu_mod_five_iff_mem_zetaFiveValSet`, `zetaFiveValSet_one_eq_pentagon`, `zetaFiveValSet_two_eq_pentagon`, `zetaFiveValSet_three_eq_pentagon`, `zetaFiveValSet_four_eq_pentagon`, `zetaFiveValSet_zero_eq_decagon`, `isFiniteGroupSubmonoid_qMuMonoid_iff`, `isFiniteGroupSubmonoid_qMuNormalizedMonoid_iff` |
| §3.1: Binary involutions, transpose conjugation, **Theorem 3.1** | `WordInvolutions.lean` | `barWord`, `laurentMatrixQ_mul_laurentWordMatrix_mul_inv`, `qWordMatrix_identity1`, `qMu_identity1`, `laurentWordMatrix12_identity1`, `laurentMu12_identity1`, `false_append_reverse_true_eq_of_isChristoffelWord` |
| §3.2: Four-letter involutions, substitutions $\varphi_w, \psi_w, \eta_w, \eta'_w, \tau$, alternating words | `FourLetterMorphisms.lean` | `barWord4`, `hatWord4`, `phiWord`, `psiWord`, `etaWord`, `etaPrimeWord`, `tauWord`, `IsAlternating0123`, `phiWord_eq_etaWord_tauWord`, `phiWord_hatWord4_append_eq` |
| §3.2: Difference functional $\Delta_w(v)$, **Lemma 3.3**, **Lemma 3.4** | `DeltaVanishing.lean` | `matrixS`, `deltaGen`, `deltaLaurent`, `deltaGen_sub_of_isAlternating0123`, `deltaGen_eq_of_isAlternating0123`, `deltaGen_eq_zero_of_isAlternating0123`, `deltaLaurent_eq_zero_of_isAlternating0123` |
| §3.2: **Theorem 3.2**, Footnote 1 `barWord4` counterexamples, unexplained $M_q$ collision, **Question 3.5** | `WordIdentities.lean` | `qWordMatrix_identity2`, `qMu_identity2`, `laurentWordMatrix12_identity2`, `laurentMu12_identity2`, `not_laurentWordMatrix12_identity2_barWord4`, `not_laurentMu12_identity2_barWord4`, `identity2_witness_nontrivial`, `laurentWordMatrix12_collision_not_identity1_or_identity2`, `IsMuQ12StepPair`, `two_step_muQ12_collision_witness`, `MuQ12CollisionCompletenessQuestion` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2212_09852
```
