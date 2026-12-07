# Template-based Program Synthesis using Stellensätze (`arXiv:2209.03602`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Template-based Program Synthesis using Stellensätze* by Amir Kafshdar
Goharshady, S. Hitarth, Fatemeh Mohammadi, and Harshit Jitendra Motwani (`arXiv:2209.03602v1`).

## Source & Attribution

- **Title**: *Template-based Program Synthesis using Stellensätze*
- **Author(s)**: Amir Kafshdar Goharshady, S. Hitarth, Fatemeh Mohammadi, Harshit Jitendra Motwani
- **Copyright**: Copyright © 2022 Amir Kafshdar Goharshady, S. Hitarth, Fatemeh Mohammadi, Harshit Jitendra Motwani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.03602 (`arXiv:2209.03602v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical foundations, synthesis algorithm, soundness and
semi-completeness analysis, decidability via Tarski–Seidenberg quantifier elimination, and strong
NP-hardness of the Template-Based Synthesis Problem (TBSP) for polynomial transition systems
presented in Sections 2–4 of `arXiv:2209.03602`.

All declarations live inside `namespace Papers.arxiv_2209_03602`, are exported through
`Papers/arxiv_2209_03602.lean`, and are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

Where upstream libraries already provide canonical machinery, the formalization builds directly on:

- **`PaperLib.LinearAlgebra.Matrix.SemidefLDLT`**: symmetric $L D L^\top$ factorization used to
  prove the Cholesky equivalence (Theorem 7).
- **`TauCeti.Analysis.StarAlgebra.GNS.Bounded`**: bounded GNS representations of commutative
  $*$-algebras used to establish Putinar's Positivstellensatz (Theorem 3).
- **`TauCeti.Geometry.RealAlgebraic.CAD.Existence`**: Tarski–Seidenberg quantifier elimination over
  `ℝ` used for Section 4.1 (`SPTS.isSemialgebraic_solvableSet`, `tbsp_firstOrder_qe`).
- **`Cslib.Complexity.ThreeSAT`** & **`CslibFrontier.Computability.*`**: `ThreeSAT`,
  `NPHard`, `PolyTimeReducible`, `ComputableInPolyTime`, and unary Turing-machine encodings used
  for Section 4.2 (`linearTBSP_npHard`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2209_03602.lean` | Umbrella module re-exporting all 14 submodules. |
| `Papers/arxiv_2209_03602/Farkas.lean` | Polynomial/affine inequality systems, Theorem 1 (Farkas' Lemma), Corollary 1 (strict Farkas). |
| `Papers/arxiv_2209_03602/Handelman.lean` | Multiplicative monoid of affine polynomials, Pólya's Theorem, Theorem 2 (Handelman's Theorem), Corollary 2 (strict Handelman). |
| `Papers/arxiv_2209_03602/HormanderClosure.lean` | Symbolic univariate polynomial arithmetic, pseudo-remainders, and Hörmander closed systems. |
| `Papers/arxiv_2209_03602/HormanderInterval.lean` | Cauchy bounds, root ordering, monotonic interval analysis, and sentinel points. |
| `Papers/arxiv_2209_03602/HormanderSignTable.lean` | 1D Hörmander sign-table algorithm and completeness proof (`isSignTableFor_computeSignTable`). |
| `Papers/arxiv_2209_03602/TarskiTransfer.lean` | Tarski transfer principle for real closed fields (`tarski_transfer_sign`) and computable prenex sign decider (`decideSignPrenex`). |
| `Papers/arxiv_2209_03602/SumOfSquaresMatrix.lean` | Theorem 7 (Cholesky decomposition ↔ PSD) and Theorem 6 (SOS ↔ PSD / Cholesky Gram matrix). |
| `Papers/arxiv_2209_03602/RealNullstellensatz.lean` | Theorem 4 (Real Nullstellensatz) and Krivine–Stengle Positivstellensatz. |
| `Papers/arxiv_2209_03602/PutinarGNS.lean` | M. Riesz order-unit separation and GNS–Gelfand positivity theorem on quadratic modules. |
| `Papers/arxiv_2209_03602/Putinar.lean` | Theorem 3 (Putinar's Positivstellensatz), Schmüdgen compactness lemma, and counterexamples + sharp repairs for Corollary 3 and Theorem 5. |
| `Papers/arxiv_2209_03602/TransitionSystem.lean` | Section 2 PTSs, cutsets, basic paths, inductive validity implies validity, SPTSs, and Section 3.1 Step 2 path-condition equivalence. |
| `Papers/arxiv_2209_03602/SynthesisAlgorithm.lean` | Section 3.3 Step 3.(i)–(iii) reductions, Theorem 8 (Soundness), counterexamples + sharp repairs for Step 3.(i) and Theorem 9 (Semi-completeness), and Figure 1–2 witness. |
| `Papers/arxiv_2209_03602/Decidability.lean` | Section 4.1 first-order definability, Tarski–Seidenberg quantifier elimination, and computable rational TBSP decision procedure (`decideRationalTBSP`). |
| `Papers/arxiv_2209_03602/Complexity.lean` | Section 4.2 unary-encoded linear/affine TBSP (`LinearTBSP`), polynomial-time reduction from `ThreeSAT`, and strong NP-hardness (`linearTBSP_npHard`). |

## Main Results

All declaration names below are in `namespace Papers.arxiv_2209_03602`.

| Paper Reference (`arXiv:2209.03602`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2 (`main.tex:367–499`): PTS, cutset, basic path, validity, inductive validity, SPTS, TBSP | `PTS`, `PTS.IsCutset`, `PTS.IsBasicPath`, `PTS.IsValid`, `PTS.IsInductivelyValid`, `PTS.IsInductivelyValid.isValid`, `SPTS`, `SPTS.IsSolvable` | `TransitionSystem` |
| Section 3.1 (`main.tex:504–644`): Step 2 symbolic path conditions & Eq. (1)–(4) | `StandardConstraint`, `cubeImpliesDNFToStd`, `dnfImpliesToStd`, `basicPathConstraints`, `step2_equiv_inductivelyValid`, `step2_equiv_inductivelyValid_nonempty` | `TransitionSystem` |
| Theorem 1 (`thm:Farkas'`, `main.tex:689`): Farkas' Lemma | `farkas_entails_iff`, `farkas_unsat_iff` | `Farkas` |
| Corollary 1 (`thm:farkas_2`, `main.tex:713`): Strict Farkas' Lemma | `farkas_strict_entails_iff`, `farkas_strict_unsat_iff` | `Farkas` |
| Theorem 2 (`thm:handel`, `main.tex:746`): Handelman's Theorem (+ Pólya's Theorem) | `polya_theorem`, `handelman_theorem` | `Handelman` |
| Corollary 2 (`thm:handel_2`, `main.tex:764`): Strict Handelman's Theorem | `handelman_strict_iff` | `Handelman` |
| Theorem 3 (`theorem_put_pos`, `main.tex:782`): Putinar's Positivstellensatz | `putinar_positivstellensatz`, `putinar_unsat_iff`, `putinar_of_isArchimedean` | `Putinar` |
| Corollary 3 (`thm_pos_put_2`, `main.tex:797`): Strict Putinar (see Formalization Notes) | `compact_ge_not_iff_bounded_gt`, `putinar_strict_counterexample`, `putinar_strict_sound`, `putinar_strict_repaired` | `Putinar` |
| Theorem 4 (`theorem_real`, `main.tex:811`): Real Nullstellensatz | `real_nullstellensatz_iff`, `real_nullstellensatz`, `stengle_unsat_iff`, `stengle_pos_of_forall_pos` | `RealNullstellensatz` |
| Theorem 5 (`technical_tool_1`, `main.tex:821`): Unsatisfiability Criterion (see Formalization Notes) | `unsat_criterion_sound`, `unsat_criterion_counterexample`, `unsat_criterion_repaired` | `Putinar` |
| Theorem 6 (`thm:sos_semi`, `main.tex:902`): SOS ↔ PSD Gram Matrix | `isSOS_iff_exists_posSemidef_gram`, `isSOS_iff_exists_cholesky_gram` | `SumOfSquaresMatrix` |
| Theorem 7 (`thm:chole`, `main.tex:908`): Cholesky Decomposition ↔ PSD | `cholesky_iff_posSemidef` | `SumOfSquaresMatrix` |
| Section 3.3 (`main.tex:919–979`): Step 3.(i)–(iii) reductions & Cholesky encoding | `Step3FarkasLiteral`, `Step3FarkasRepaired`, `Step3Handelman`, `Step3PutinarLiteral`, `Step3PutinarRepaired`, `Step3Literal`, `Step3Repaired`, `isSumSqDeg_iff_exists_cholesky_gram`, `step3_farkas_strict_counterexample` | `SynthesisAlgorithm` |
| Theorem 8 (`main.tex:985`): Soundness | `algorithm_soundness_literal`, `algorithm_soundness_repaired` | `SynthesisAlgorithm` |
| Theorem 9 (`thm:complete`, `main.tex:992`): Semi-completeness (see Formalization Notes) | `semicompleteness_counterexample`, `semicompleteness_repaired`, `semicompleteness_nonstrict_lhs`, `runningExamplePTS_isInductivelyValid` | `SynthesisAlgorithm` |
| Section 4.1 (`main.tex:1007–1015`): Decidability of TBSP & Eq. (12) | `SPTS.isSemialgebraic_solvableSet`, `tbsp_firstOrder_qe`, `RationalSPTS`, `decideRationalTBSP`, `decideRationalTBSP_eq_true_iff` | `Decidability` |
| Section 4.2 (`main.tex:1017–1036`): Strong NP-hardness of Linear/Affine TBSP | `LinearSPTSData`, `LinearSPTSData.isLinear`, `LinearTBSP`, `threeSATToLinearSPTS`, `mem_ThreeSAT_iff_linearTBSP`, `computableInPolyTime_threeSATToLinearSPTS`, `polyTimeReducible_ThreeSAT_LinearTBSP`, `linearTBSP_npHard` | `Complexity` |

## Formalization Notes

During formalization of `arXiv:2209.03602`, four statements in Section 3 turned out to require mild
refinements relative to their literal wording in `main.tex`. In each case, we commit an explicit
counterexample theorem proving that the literal statement does not hold unconditionally under all
standing hypotheses, together with a sharp repaired statement and full proof:

1. **Corollary 3 (`main.tex:797–807`)**:
   - The parenthetical remark asserting that `SAT(g₁ ≥ 0)` is compact if and only if
     `SAT(g₁ > 0)` is bounded fails even when `SAT(g₁ > 0)` is nonempty: for
     `g₁(x, y) = (1 - x² - y²)(x - y)²` in `ℝ²`, the strict set `{g₁ > 0}` is nonempty and
     bounded (inside the open unit disk), whereas `{g₁ ≥ 0}` contains the unbounded diagonal
     `{(t, t) | t ∈ ℝ}` and is therefore non-compact
     (`Papers.arxiv_2209_03602.compact_ge_not_iff_bounded_gt`).
   - Even when `Φ` contains a compact non-strict constraint, `Φ.sat` is nonempty and bounded, and
     `g` is strongly positive on `Φ.sat` (`StrongPos Φ.sat g`), the literal forward implication
     fails when `Φ.closureSystem.sat` strictly contains `closure Φ.sat`: on
     `Φ = {4 - x² ≥ 0, x²(x - 1) > 0}` and `g(x) = x - 1/2` in `ℝ¹`, `Φ.sat = (1, 2]` with
     `g ≥ 1/2 > 0` on `Φ.sat`, yet `x = 0 ∈ Φ.closureSystem.sat` has `g(0) = -1/2 < 0`, ruling
     out any Putinar representation `g = y₀ + h₀ + ∑ h_i g_i` with `y₀ > 0` and sums of squares
     `h₀, h_i` (`Papers.arxiv_2209_03602.putinar_strict_counterexample`).
   - Unconditional soundness (`Papers.arxiv_2209_03602.putinar_strict_sound`) holds as stated,
     and the full equivalence holds under the regular-closure hypothesis
     `closure Φ.sat = Φ.closureSystem.sat`
     (`Papers.arxiv_2209_03602.putinar_strict_repaired`).

2. **Theorem 5 (`main.tex:821–862`)**:
   - The second disjunct of the unsatisfiability criterion uses a single strict constraint's slack
     monomial `w_j^(4α)` on the left-hand side (`w_j^(4α) = ∑ h_i (g_i - w_i²) - h₀`), rather than
     the product over all strict constraints. Even when `Φ` includes a compact non-strict
     constraint, unsatisfiability can hold while neither Branch 1 (`-1 = y₀ + h₀ + ∑ h_i g_i`) nor
     Branch 2 (for any single strict `j`, even allowing `h₀ ∈ Σ(ℝ[x, w])`) holds: on
     `Φ = {9 - x² ≥ 0, x²(x - 1) > 0, (x - 2)²(1/2 - x) > 0}` in `ℝ¹`, `Φ.sat = ∅`, yet the
     non-strict closure contains `x = 0` and `x = 2`, obstructing Branch 1 and each single-variable
     Branch 2 (`Papers.arxiv_2209_03602.unsat_criterion_counterexample`).
   - Soundness holds unconditionally (`Papers.arxiv_2209_03602.unsat_criterion_sound`), and
     replacing the single `w_j^(4α)` by the product `(∏_{i : ⋈_i = (>)} w_i)^(2α)` together with
     `h₀ ∈ Σ(ℝ[x, w])` yields an exact iff characterization via the Real Nullstellensatz
     (`Papers.arxiv_2209_03602.unsat_criterion_repaired`).

3. **Step 3.(i) strictness condition (`main.tex:935`)**:
   - In the Farkas translation for a strict RHS `g > 0`, the literal side condition
     `∑_{⋈_i = (>)} y_i > 0` omits the constant multiplier `y₀`. On the satisfiable bounded affine
     constraint `{x ≥ 0, x + 2 ≥ 0, 2 - x ≥ 0} ⇒ x + 1 > 0`, all LHS inequalities are non-strict,
     so `∑_{⋈_i = (>)} y_i = 0` cannot be positive even though `y₀ = 1 > 0` certifies strong
     positivity (`Papers.arxiv_2209_03602.step3_farkas_strict_counterexample`).
   - Including `y₀` in the strictness condition (`y₀ + ∑_{⋈_i = (>)} y_i > 0`, matching Corollary 1
     at `main.tex:713`) gives the repaired linear translation `Step3FarkasRepaired`.

4. **Theorem 9 (`main.tex:992–999`)**:
   - Because Step 3.(iii) applies Corollary 3 to bounded polynomial constraints, the same
     strict-closure phenomenon prevents semi-completeness from holding literally when a higher-degree
     guard has isolated points where the relaxed non-strict closure holds while the target fails
     (for example, initial invariant `5 - x² ≥ 0`, transition guard `x²(x - 1) > 0 ∧ x' = x`, and
     postcondition `x - 1/2 > 0`, where `x = 0` belongs to the non-strict closure `{x²(x - 1) ≥ 0}`
     yet violates `x - 1/2 > 0`, formalized in
     `Papers.arxiv_2209_03602.semicompleteness_counterexample`).
   - Adding the regular-closure condition `closure Φ_M.sat = Φ_M.closureSystem.sat` on satisfiable
     higher-degree bounded LHS systems yields full semi-completeness
     (`Papers.arxiv_2209_03602.semicompleteness_repaired`), and when all LHS inequalities are
     non-strict (`≥ 0`), semi-completeness holds unconditionally without any extra assumption
     (`Papers.arxiv_2209_03602.semicompleteness_nonstrict_lhs`).
