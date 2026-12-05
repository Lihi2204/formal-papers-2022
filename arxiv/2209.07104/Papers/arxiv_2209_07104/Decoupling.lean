module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Kong, Salah Sukkarieh, Travis J.
   Arnold, Tianshi Chen, Biqiang Mu, and Wei Xing Zheng, "Identifiability Analysis of Noise
   Covariances for LTI Stochastic Systems with Unknown Inputs", arXiv:2209.07104,
   https://arxiv.org/abs/2209.07104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.StrongDetectability.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2209_07104.Defs

import PaperLib.LinearAlgebra.KalmanObservability.RankSupport
import PaperLib.LinearAlgebra.Matrix.BlockCompletion.RankNormal
import PaperLib.Optimization.Control.Controllability.StrongDetectability.Hautus
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Unknown-Input Decoupling and Strong Detectability (`arXiv:2209.07104`)

This module formalizes Lemma 1, the exact unknown-input decoupling criterion, Proposition 2, and
Theorem 3 from Sections II–III.A of He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen,
Biqiang Mu, and Wei Xing Zheng, *Identifiability Analysis of Noise Covariances for LTI Stochastic
Systems with Unknown Inputs* (`arXiv:2209.07104`), including counterexamples and repaired
statements for Proposition 2 and Theorem 3(a). All results are proved under the standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Lemma 1**:
  `lemma1_hasStrongEstimator_iff`, `lemma1_isStronglyDetectable_iff`,
  `lemma1_hasStrongEstimator_iff_rankMatching_and_minPhase`.
- **Exact decoupling criterion (equation (8))**:
  `exists_ne_zero_mul_decouplingMat_eq_zero_iff`.
- **Proposition 2 (equation (11))**:
  `rank_decouplingMat_eq_two_mul_card_necessary`,
  `exists_ne_zero_mul_decouplingMat_eq_zero_of_rank_eq`, `decouplingMat_rank_of_isCaseB`,
  `decoupling_caseB_iff`, `exists_ne_zero_mul_decouplingMat_eq_zero_of_isCaseB`,
  `decoupling_caseC`, `decoupling_caseC_iff`,
  `exists_ne_zero_mul_decouplingMat_eq_zero_of_isCaseC`, plus the six counterexamples
  `exists_caseA_nonzero_K_and_rank_H_lt_two_mul_q` through
  `exists_caseC_rank_D_eq_q_and_no_nonzero_K`.
- **Theorem 3**:
  `theorem1_caseB`, `theorem1_caseC`, `theorem1_isRankMatching_of_rank_D`,
  `theorem1_caseA_of_rank_decouplingMat`, the two counterexamples
  `exists_caseA_decoupled_not_stronglyDetectable` and
  `exists_caseA_decoupled_rankD_not_minimumPhase`, and the positive witness
  `exists_caseA_decoupled_stronglyDetectable_witness`.

## Source correspondence

All references are to `NCI_TAC_V3.tex`:
- Section II (Lemma 1, equations (2)–(3), lines 289–322):
  `lemma1_hasStrongEstimator_iff`, `lemma1_isStronglyDetectable_iff`,
  `lemma1_hasStrongEstimator_iff_rankMatching_and_minPhase`.
- Section III.A (equation (8), lines 390–407):
  `exists_ne_zero_mul_decouplingMat_eq_zero_iff`.
- Section III.A (Proposition 2, equation (11), lines 451–478): Proposition 2 results and
  six separation witnesses.
- Section III.A (Theorem 3, lines 487–572): Theorem 3 results, two Case (a)
  counterexamples, and positive Case (a) witness.

See `README.md` (`## Formalization Notes`) for detailed notes on Proposition 2 and Theorem 3(a).
-/

public section

namespace Papers.arxiv_2209_07104

open Matrix

/-! ### 1. Hautus strong detectability equivalence -/

section LemmaOne

/-- Hautus's strong estimator equivalence: the LTI plant admits a causal
strong estimator if and only if it is strongly detectable. Neither `(A, C)` detectability nor
full-rank `G` is required. -/
theorem lemma1_hasStrongEstimator_iff {n q p : Type*} [Fintype n] [Fintype q] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    Matrix.HasStrongEstimator A B C D ↔ Matrix.IsStronglyDetectable A B C D :=
  Matrix.hasStrongEstimator_iff_isStronglyDetectable

/-- Hautus's strong detectability criterion: the LTI plant is strongly detectable if and only if
it satisfies Hautus's
rank-matching and minimum-phase conditions. Neither `(A, C)` detectability nor full-rank `G` is
required. -/
theorem lemma1_isStronglyDetectable_iff {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q]
    [Finite p] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    Matrix.IsStronglyDetectable A B C D ↔
      Matrix.IsRankMatching B C D ∧ Matrix.IsMinimumPhase A B C D :=
  Matrix.isStronglyDetectable_iff_isRankMatching_and_isMinimumPhase

/-- Hautus's combined rank-matching and minimum-phase equivalence: existence
of a strong estimator is equivalent to the rank-matching and minimum-phase conditions. Neither
`(A, C)` detectability nor full-rank `G` is required. -/
theorem lemma1_hasStrongEstimator_iff_rankMatching_and_minPhase {n q p : Type*} [Fintype n]
    [DecidableEq n] [Fintype q] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    Matrix.HasStrongEstimator A B C D ↔
      Matrix.IsRankMatching B C D ∧ Matrix.IsMinimumPhase A B C D :=
  Matrix.hasStrongEstimator_iff_isRankMatching_and_isMinimumPhase

end LemmaOne

/-! ### 2. Exact unknown-input decoupling criterion -/

section DecouplingCriterion

/-- Exact decoupling criterion: for any nonempty row index type `r`,
there exists a nonzero decoupling matrix `K : Matrix r p ℝ` with `K * H = 0` if and only if
`H.rank < Fintype.card p`, where `H = decouplingMat A B C D`. -/
theorem exists_ne_zero_mul_decouplingMat_eq_zero_iff {n p q r : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q] [Nonempty r] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) :
    (∃ K : Matrix r p ℝ, K ≠ 0 ∧ K * decouplingMat A B C D = 0) ↔
      (decouplingMat A B C D).rank < Fintype.card p := by
  set H := decouplingMat A B C D
  have hnull := Matrix.rank_add_finrank_ker_vecMulLinear H
  constructor
  · rintro ⟨K, hK0, hKH⟩
    have hex : ∃ i₀ : r, K i₀ ≠ 0 := by
      by_contra! hzero
      exact hK0 (Matrix.ext fun i j ↦ congrFun (hzero i) j)
    obtain ⟨i₀, hi₀⟩ := hex
    have hmem : K i₀ ∈ LinearMap.ker H.vecMulLinear := by
      rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply]
      ext c
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congrFun (congrFun hKH i₀) c
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker H.vecMulLinear) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨K i₀, hmem⟩, fun h ↦ hi₀ (congrArg Subtype.val h)⟩
    omega
  · intro hlt
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker H.vecMulLinear) := by omega
    obtain ⟨⟨w, hw⟩, hw0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    have hw_ne : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
    rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply] at hw
    let r₀ : r := Classical.arbitrary r
    refine ⟨Matrix.of fun _ j ↦ w j, ?_, ?_⟩
    · intro hK0
      exact hw_ne (funext fun j ↦ congrFun (congrFun hK0 r₀) j)
    · ext i c
      simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congrFun hw c

end DecouplingCriterion

/-! ### 3. Repaired decoupling rank conditions across Cases (a), (b), and (c) -/

section PropositionOne

/-- Necessary rank bounds in Case (a): when `C` has full
column rank and `decouplingMat A B C D` has full column rank `2 * Fintype.card q`, necessarily
`(B - A * leftPseudoInv C * D).rank = Fintype.card q`, `Fintype.card q ≤ Fintype.card n`,
`D.rank = Fintype.card q`, and `2 * Fintype.card q ≤ Fintype.card p`. -/
theorem rank_decouplingMat_eq_two_mul_card_necessary {n p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [Fintype q] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} (hC : C.rank = Fintype.card n)
    (hH : (decouplingMat A B C D).rank = 2 * Fintype.card q) :
    (B - A * leftPseudoInv C * D).rank = Fintype.card q ∧
      Fintype.card q ≤ Fintype.card n ∧ D.rank = Fintype.card q ∧
      2 * Fintype.card q ≤ Fintype.card p := by
  let X := B - A * leftPseudoInv C * D
  have hsum_rk : (decouplingMat A B C D).rank ≤ (C * X).rank + D.rank := by
    have hsplit : decouplingMat A B C D =
        Matrix.fromCols (C * X) (0 : Matrix p q ℝ) + Matrix.fromCols (0 : Matrix p q ℝ) D := by
      rw [decouplingMat_def]
      ext i (j | j) <;> simp [X]
    rw [hsplit]
    exact (Matrix.rank_add_le _ _).trans_eq
      (by rw [Matrix.rank_fromCols_zero_right, Matrix.rank_fromCols_zero_left])
  have hCX_le : (C * X).rank ≤ Fintype.card q := (C * X).rank_le_card_width
  have hD_le : D.rank ≤ Fintype.card q := D.rank_le_card_width
  have hCX_eq : (C * X).rank = Fintype.card q := by omega
  have hD_eq : D.rank = Fintype.card q := by omega
  have hX_eq : X.rank = Fintype.card q := by
    rw [← Matrix.rank_mul_eq_right_of_rank_eq_card C X hC]
    exact hCX_eq
  have hqn : Fintype.card q ≤ Fintype.card n := by
    calc Fintype.card q = X.rank := hX_eq.symm
      _ ≤ Fintype.card n := X.rank_le_card_height
  have hqp : 2 * Fintype.card q ≤ Fintype.card p := by
    calc 2 * Fintype.card q = (decouplingMat A B C D).rank := hH.symm
      _ ≤ Fintype.card p := (decouplingMat A B C D).rank_le_card_height
  exact ⟨hX_eq, hqn, hD_eq, hqp⟩

/-- Repaired decoupling existence in Case (a): if
`(decouplingMat A B C D).rank = 2 * Fintype.card q` and `2 * Fintype.card q < Fintype.card p`,
then there exists a nonzero `K : Matrix r p ℝ` satisfying `K * decouplingMat A B C D = 0`. -/
theorem exists_ne_zero_mul_decouplingMat_eq_zero_of_rank_eq {n p q r : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] [Fintype q] [Nonempty r] {A : Matrix n n ℝ} {B : Matrix n q ℝ}
    {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hH : (decouplingMat A B C D).rank = 2 * Fintype.card q)
    (hp : 2 * Fintype.card q < Fintype.card p) :
    ∃ K : Matrix r p ℝ, K ≠ 0 ∧ K * decouplingMat A B C D = 0 :=
  (exists_ne_zero_mul_decouplingMat_eq_zero_iff A B C D).mpr (hH ▸ hp)

/-- Decoupling rank identity in Case (b): when `C` has full column rank and
`IsCaseB A B C D` holds, `(decouplingMat A B C D).rank = B.rank`. -/
theorem decouplingMat_rank_of_isCaseB {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    [Fintype q] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hC : C.rank = Fintype.card n) (hB : IsCaseB A B C D) :
    (decouplingMat A B C D).rank = B.rank := by
  obtain ⟨_, hD0⟩ := isCaseB_iff.mp hB
  rw [decouplingMat_def, hD0, Matrix.mul_zero, sub_zero, Matrix.rank_fromCols_zero_right]
  exact Matrix.rank_mul_eq_right_of_rank_eq_card C B hC

/-- Exact decoupling criterion in Case (b): when `C` has full column rank
and `IsCaseB A B C D` holds, there exists a nonzero `K` with `K * decouplingMat A B C D = 0` if
and only if `B.rank < Fintype.card p`. -/
theorem decoupling_caseB_iff {n p q r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    [Nonempty r] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hC : C.rank = Fintype.card n) (hB : IsCaseB A B C D) :
    (∃ K : Matrix r p ℝ, K ≠ 0 ∧ K * decouplingMat A B C D = 0) ↔ B.rank < Fintype.card p := by
  rw [exists_ne_zero_mul_decouplingMat_eq_zero_iff, decouplingMat_rank_of_isCaseB hC hB]

/-- Repaired decoupling sufficiency in Case (b): under `IsCaseB`, full
column rank `C`, `B.rank = Fintype.card q`, and `Fintype.card q < Fintype.card p`, there exists a
nonzero `K : Matrix r p ℝ` with `K * decouplingMat A B C D = 0`. -/
theorem exists_ne_zero_mul_decouplingMat_eq_zero_of_isCaseB {n p q r : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] [Fintype q] [Nonempty r] {A : Matrix n n ℝ} {B : Matrix n q ℝ}
    {C : Matrix p n ℝ} {D : Matrix p q ℝ} (hC : C.rank = Fintype.card n) (hB : IsCaseB A B C D)
    (hBrk : B.rank = Fintype.card q) (hp : Fintype.card q < Fintype.card p) :
    ∃ K : Matrix r p ℝ, K ≠ 0 ∧ K * decouplingMat A B C D = 0 :=
  (decoupling_caseB_iff hC hB).mpr (hBrk.trans_lt hp)

/-- Algebraic collapse and rank identity in Case (c): when `C` has full
column rank and `IsCaseC A B C D` holds, necessarily `B - A * leftPseudoInv C * D = 0` and
`(decouplingMat A B C D).rank = D.rank`. -/
theorem decoupling_caseC {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hC : C.rank = Fintype.card n) (hCaseC : IsCaseC A B C D) :
    B - A * leftPseudoInv C * D = 0 ∧ (decouplingMat A B C D).rank = D.rank := by
  obtain ⟨h0, _⟩ := isCaseC_iff.mp hCaseC
  have hX : B - A * leftPseudoInv C * D = 0 := by
    calc B - A * leftPseudoInv C * D
        = (leftPseudoInv C * C) * (B - A * leftPseudoInv C * D) := by
          rw [leftPseudoInv_mul_self hC, Matrix.one_mul]
      _ = leftPseudoInv C * (C * (B - A * leftPseudoInv C * D)) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h0, Matrix.mul_zero]
  refine ⟨hX, ?_⟩
  rw [decouplingMat_def, hX, Matrix.mul_zero, Matrix.rank_fromCols_zero_left]

/-- Exact decoupling criterion in Case (c): when `C` has full column rank
and `IsCaseC A B C D` holds, there exists a nonzero `K` with `K * decouplingMat A B C D = 0` if
and only if `D.rank < Fintype.card p`. -/
theorem decoupling_caseC_iff {n p q r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    [Nonempty r] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hC : C.rank = Fintype.card n) (hCaseC : IsCaseC A B C D) :
    (∃ K : Matrix r p ℝ, K ≠ 0 ∧ K * decouplingMat A B C D = 0) ↔ D.rank < Fintype.card p := by
  rw [exists_ne_zero_mul_decouplingMat_eq_zero_iff, (decoupling_caseC hC hCaseC).2]

/-- Repaired decoupling sufficiency in Case (c): under `IsCaseC`, full
column rank `C`, `D.rank = Fintype.card q`, and `Fintype.card q < Fintype.card p`, there exists a
nonzero `K : Matrix r p ℝ` with `K * decouplingMat A B C D = 0`. -/
theorem exists_ne_zero_mul_decouplingMat_eq_zero_of_isCaseC {n p q r : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] [Fintype q] [Nonempty r] {A : Matrix n n ℝ} {B : Matrix n q ℝ}
    {C : Matrix p n ℝ} {D : Matrix p q ℝ} (hC : C.rank = Fintype.card n)
    (hCaseC : IsCaseC A B C D) (hDrk : D.rank = Fintype.card q)
    (hp : Fintype.card q < Fintype.card p) :
    ∃ K : Matrix r p ℝ, K ≠ 0 ∧ K * decouplingMat A B C D = 0 :=
  (decoupling_caseC_iff hC hCaseC).mpr (hDrk.trans_lt hp)

end PropositionOne

/-! ### 4. Counterexamples refuting unguarded rank equivalences -/

section PropositionOneErrata

private lemma ne_zero_of_entry {m n : Type*} {M : Matrix m n ℝ} {i : m} {j : n}
    (h : M i j ≠ 0) : M ≠ 0 :=
  fun h0 ↦ h (by rw [h0]; rfl)

private lemma ne_zero_of_entry_fun {n : Type*} {v : n → ℝ} {i : n} (h : v i ≠ 0) : v ≠ 0 :=
  fun h0 ↦ h (by rw [h0]; rfl)

private lemma leftPseudoInv_eq_transpose_of_transpose_mul_self_eq_one {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] {C : Matrix p n ℝ} (h : Cᵀ * C = 1) :
    leftPseudoInv C = Cᵀ := by
  rw [leftPseudoInv_def, h, inv_one, Matrix.one_mul]

private def e0Col2 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]

private def e00Mat2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]

private def e1Row2 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]

private lemma leftPseudoInv_e0Col2 : leftPseudoInv e0Col2 = e0Col2ᵀ := by
  refine leftPseudoInv_eq_transpose_of_transpose_mul_self_eq_one ?_
  ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [e0Col2]

private lemma leftPseudoInv_e0_fin3 :
    leftPseudoInv (Matrix.of ![![(1 : ℝ)], ![0], ![0]]) =
      (Matrix.of ![![(1 : ℝ)], ![0], ![0]])ᵀ := by
  refine leftPseudoInv_eq_transpose_of_transpose_mul_self_eq_one ?_
  ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp

private lemma e1Row2_mul_e00Mat2 : e1Row2 * e00Mat2 = 0 := by
  ext i j; fin_cases i; fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [e1Row2, e00Mat2])

private lemma rank_fin_one_col_eq_one {k : ℕ} {C : Matrix (Fin (k + 1)) (Fin 1) ℝ}
    (hC0 : C 0 0 = 1) : C.rank = Fintype.card (Fin 1) := by
  rw [Matrix.rank_eq_card_iff_mulVec_injective]
  intro u₁ u₂ hu
  ext i
  fin_cases i
  have h0 := congrFun hu 0
  simpa [Matrix.mulVec, dotProduct, hC0] using h0

private lemma e0Col2_rank : e0Col2.rank = Fintype.card (Fin 1) :=
  rank_fin_one_col_eq_one (by simp [e0Col2])

private lemma e00Mat2_ne_zero : e00Mat2 ≠ 0 :=
  ne_zero_of_entry (i := 0) (j := 0) (by simp [e00Mat2])

private lemma e1Row2_ne_zero : e1Row2 ≠ 0 :=
  ne_zero_of_entry (i := 0) (j := 1) (by simp [e1Row2])

private lemma isAdmissiblePlant_unit_G {p : Type*} [Fintype p] (A : Matrix (Fin 1) (Fin 1) ℝ)
    {C : Matrix p (Fin 1) ℝ} (hC : C.rank = Fintype.card (Fin 1)) :
    IsAdmissiblePlant A (1 : Matrix (Fin 1) (Fin 1) ℝ) C :=
  isAdmissiblePlant_iff.mpr ⟨isDetectable_of_rank_eq_card A hC, le_rfl, Matrix.rank_one⟩

/-- Separation witness for Case (a) (`n = 1, p = 2, q = 2, g = 1, r = 1`): an admissible plant
with full column rank `C` admitting a nonzero `K` with `K * decouplingMat A B C D = 0` even
though `(decouplingMat A B C D).rank < 2 * Fintype.card q`. -/
theorem exists_caseA_nonzero_K_and_rank_H_lt_two_mul_q :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 2) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧ IsCaseA A B C D ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧
        (decouplingMat A B C D).rank < 2 * Fintype.card (Fin 2) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hCBAMD : e0Col2 * (B - A * leftPseudoInv e0Col2 * e00Mat2) = e00Mat2 := by
    simp only [A, Matrix.zero_mul, sub_zero]
    ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [B, e0Col2, e00Mat2])
  have hCaseA : IsCaseA A B e0Col2 e00Mat2 := by
    rw [isCaseA_iff, hCBAMD]
    exact ⟨e00Mat2_ne_zero, e00Mat2_ne_zero⟩
  have hKH : e1Row2 * decouplingMat A B e0Col2 e00Mat2 = 0 := by
    rw [mul_decouplingMat_eq_zero_iff, hCBAMD]
    exact ⟨e1Row2_mul_e00Mat2, e1Row2_mul_e00Mat2⟩
  have hH_lt : (decouplingMat A B e0Col2 e00Mat2).rank < 2 * Fintype.card (Fin 2) :=
    (decouplingMat A B e0Col2 e00Mat2).rank_le_card_height.trans_lt (by simp)
  exact ⟨A, B, 1, e0Col2, e00Mat2, e1Row2, isAdmissiblePlant_unit_G A e0Col2_rank,
    e0Col2_rank, hCaseA, e1Row2_ne_zero, hKH, hH_lt⟩

/-- Separation witness for Case (a) (`n = 1, p = 2, q = 1, g = 1, r = 1`): an admissible plant
with full column rank `C` where `(decouplingMat A B C D).rank = 2 * Fintype.card q` yet only
`K = 0` satisfies `K * decouplingMat A B C D = 0` (since `p = 2 * q`). -/
theorem exists_caseA_rank_H_eq_two_mul_q_and_no_nonzero_K :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 1) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧ IsCaseA A B C D ∧
        (decouplingMat A B C D).rank = 2 * Fintype.card (Fin 1) ∧
        ∀ K : Matrix (Fin 1) (Fin 2) ℝ, K * decouplingMat A B C D = 0 → K = 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let D : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  have hC : C.rank = Fintype.card (Fin 1) := rank_fin_one_col_eq_one (by simp [C])
  have hCaseA : IsCaseA A B C D := by
    rw [isCaseA_iff]
    simp only [A, Matrix.zero_mul, sub_zero, B, Matrix.mul_one]
    exact ⟨ne_zero_of_entry (i := 0) (j := 0) (by simp [C]),
      ne_zero_of_entry (i := 1) (j := 0) (by simp [D])⟩
  have hvecMul : ∀ w : Fin 2 → ℝ, w ᵥ* decouplingMat A B C D = 0 → w = 0 := by
    intro w hw
    have hw0 := congrFun hw (Sum.inl 0)
    have hw1 := congrFun hw (Sum.inr 0)
    simp only [Matrix.vecMul, dotProduct, decouplingMat_apply_inl, decouplingMat_apply_inr,
      Fin.sum_univ_two, Pi.zero_apply] at hw0 hw1
    simp only [A, Matrix.zero_mul, sub_zero, B, Matrix.mul_one, C, D, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at hw0 hw1
    ext i
    fin_cases i <;> simp [hw0, hw1]
  have hH_rk : (decouplingMat A B C D).rank = 2 * Fintype.card (Fin 1) := by
    have hinj : Function.Injective (decouplingMat A B C D).vecMul := fun w₁ w₂ h ↦ by
      rw [← sub_eq_zero]
      exact hvecMul (w₁ - w₂) (by rw [Matrix.sub_vecMul]; exact sub_eq_zero.mpr h)
    simpa using (Matrix.rank_eq_card_iff_vecMul_injective (decouplingMat A B C D)).mpr hinj
  refine ⟨A, B, G, C, D, isAdmissiblePlant_unit_G A hC, hC, hCaseA, hH_rk, fun K hKH ↦ ?_⟩
  ext i j
  have hrow : K i ᵥ* decouplingMat A B C D = 0 := by
    ext c
    simpa [Matrix.vecMul, dotProduct, Matrix.mul_apply] using congrFun (congrFun hKH i) c
  exact congrFun (hvecMul (K i) hrow) j

/-- Separation witness for Case (b) (`n = 1, p = 2, q = 2, g = 1, r = 1`): an admissible plant
with full column rank `C` admitting a nonzero `K` with `K * decouplingMat A B C D = 0` even
though `B.rank < Fintype.card q`. -/
theorem exists_caseB_nonzero_K_and_rank_B_lt_q :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 2) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧ IsCaseB A B C D ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧ B.rank < Fintype.card (Fin 2) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hCB : e0Col2 * B = e00Mat2 := by
    ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [B, e0Col2, e00Mat2])
  have hCaseB : IsCaseB A B e0Col2 D := by
    rw [isCaseB_iff, hCB]
    exact ⟨e00Mat2_ne_zero, rfl⟩
  have hKH : e1Row2 * decouplingMat A B e0Col2 D = 0 := by
    rw [mul_decouplingMat_eq_zero_iff]
    simp only [D, Matrix.mul_zero, sub_zero]
    rw [hCB]
    exact ⟨e1Row2_mul_e00Mat2, by simp⟩
  have hB_lt : B.rank < Fintype.card (Fin 2) := B.rank_le_card_height.trans_lt (by simp)
  exact ⟨A, B, 1, e0Col2, D, e1Row2, isAdmissiblePlant_unit_G A e0Col2_rank, e0Col2_rank,
    hCaseB, e1Row2_ne_zero, hKH, hB_lt⟩

/-- Separation witness for Case (b) (`n = 1, p = 1, q = 1, g = 1, r = 1`): an admissible plant
with full column rank `C` where `B.rank = Fintype.card q` yet only `K = 0` satisfies
`K * decouplingMat A B C D = 0` (since `p = q`). -/
theorem exists_caseB_rank_B_eq_q_and_no_nonzero_K :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ)
      (D : Matrix (Fin 1) (Fin 1) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧ IsCaseB A B C D ∧
        B.rank = Fintype.card (Fin 1) ∧
        ∀ K : Matrix (Fin 1) (Fin 1) ℝ, K * decouplingMat A B C D = 0 → K = 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hC : C.rank = Fintype.card (Fin 1) := Matrix.rank_one
  have hCaseB : IsCaseB A B C D := by rw [isCaseB_iff]; exact ⟨by simp [C, B], rfl⟩
  refine ⟨A, B, G, C, D, isAdmissiblePlant_unit_G A hC, hC, hCaseB, Matrix.rank_one, ?_⟩
  intro K hKH
  simpa [A, B, C, D] using (mul_decouplingMat_eq_zero_iff.mp hKH).1

/-- Separation witness for Case (c) (`n = 1, p = 2, q = 2, g = 1, r = 1`): an admissible plant
with full column rank `C` admitting a nonzero `K` with `K * decouplingMat A B C D = 0` even
though `D.rank < Fintype.card q`. -/
theorem exists_caseC_nonzero_K_and_rank_D_lt_q :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 2) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧ IsCaseC A B C D ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧ D.rank < Fintype.card (Fin 2) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
  have hB_eq : B - A * leftPseudoInv e0Col2 * e00Mat2 = 0 := by
    rw [leftPseudoInv_e0Col2]
    ext i j; fin_cases i; fin_cases j <;>
      (simp only [A, Matrix.one_mul, Matrix.sub_apply, Matrix.zero_apply];
        rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [B, e0Col2, e00Mat2])
  have hCaseC : IsCaseC A B e0Col2 e00Mat2 := by
    rw [isCaseC_iff]
    exact ⟨by rw [hB_eq, Matrix.mul_zero], e00Mat2_ne_zero⟩
  have hKH : e1Row2 * decouplingMat A B e0Col2 e00Mat2 = 0 := by
    rw [mul_decouplingMat_eq_zero_iff]
    exact ⟨by rw [hB_eq, Matrix.mul_zero, Matrix.mul_zero], e1Row2_mul_e00Mat2⟩
  have hD_lt : e00Mat2.rank < Fintype.card (Fin 2) := by
    have hD_fac : e00Mat2 = e0Col2 * B := by
      ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [e0Col2, B, e00Mat2])
    calc e00Mat2.rank = (e0Col2 * B).rank := by rw [hD_fac]
      _ ≤ e0Col2.rank := Matrix.rank_mul_le_left e0Col2 B
      _ < Fintype.card (Fin 2) := by simp [e0Col2_rank]
  exact ⟨A, B, 1, e0Col2, e00Mat2, e1Row2, isAdmissiblePlant_unit_G A e0Col2_rank,
    e0Col2_rank, hCaseC, e1Row2_ne_zero, hKH, hD_lt⟩

/-- Separation witness for Case (c) (`n = 1, p = 1, q = 1, g = 1, r = 1`): an admissible plant
with full column rank `C` where `B - A * leftPseudoInv C * D = 0` and `D.rank = Fintype.card q`
yet only `K = 0` satisfies `K * decouplingMat A B C D = 0` (since `p = q`). -/
theorem exists_caseC_rank_D_eq_q_and_no_nonzero_K :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin 1) ℝ)
      (D : Matrix (Fin 1) (Fin 1) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧ IsCaseC A B C D ∧
        D.rank = Fintype.card (Fin 1) ∧
        ∀ K : Matrix (Fin 1) (Fin 1) ℝ, K * decouplingMat A B C D = 0 → K = 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 1) (Fin 1) ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hC : C.rank = Fintype.card (Fin 1) := Matrix.rank_one
  have hCaseC : IsCaseC A B C D := by
    rw [isCaseC_iff]; exact ⟨by simp [A, B, C], one_ne_zero⟩
  refine ⟨A, B, G, C, D, isAdmissiblePlant_unit_G A hC, hC, hCaseC, Matrix.rank_one, ?_⟩
  intro K hKH
  simpa [D] using (mul_decouplingMat_eq_zero_iff.mp hKH).2

end PropositionOneErrata

/-! ### 5. Theorem 1: strong detectability from decoupling and counterexamples -/

section TheoremOne

private lemma map_ofRealHom_mul {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂]
    (X : Matrix ι₁ ι₂ ℝ) (Y : Matrix ι₂ ι₃ ℝ) :
    (X * Y).map Complex.ofRealHom = X.map Complex.ofRealHom * Y.map Complex.ofRealHom := by
  ext i j
  simp [Matrix.mul_apply]

private lemma map_ofRealHom_sub {ι₁ ι₂ : Type*} (X Y : Matrix ι₁ ι₂ ℝ) :
    (X - Y).map Complex.ofRealHom = X.map Complex.ofRealHom - Y.map Complex.ofRealHom := by
  ext i j
  simp

private lemma map_ofRealHom_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofRealHom = 1 := by
  ext i j
  simp [Matrix.one_apply, apply_ite]

private lemma map_ofRealHom_fromCols {ι₁ ι₂ ι₃ : Type*}
    (X : Matrix ι₁ ι₂ ℝ) (Y : Matrix ι₁ ι₃ ℝ) :
    (Matrix.fromCols X Y).map Complex.ofRealHom =
      Matrix.fromCols (X.map Complex.ofRealHom) (Y.map Complex.ofRealHom) := by
  ext i (j | j) <;> simp

/-- Sufficient conditions for strong detectability in Case (b):
full column rank of `C` and `IsCaseB A B C D` unconditionally imply rank matching, minimum
phase, strong detectability, and existence of a strong estimator. -/
theorem theorem1_caseB {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hC : C.rank = Fintype.card n) (hCaseB : IsCaseB A B C D) :
    Matrix.IsRankMatching B C D ∧ Matrix.IsMinimumPhase A B C D ∧
      Matrix.IsStronglyDetectable A B C D ∧ Matrix.HasStrongEstimator A B C D := by
  obtain ⟨_, hD0⟩ := isCaseB_iff.mp hCaseB
  have hrm : Matrix.IsRankMatching B C D := by
    rw [Matrix.isRankMatching_iff_ker_le]
    intro d₀ _ _ hCBD
    rw [hD0, Matrix.zero_mulVec, add_zero, ← Matrix.mulVec_mulVec] at hCBD
    exact (Matrix.rank_eq_card_iff_mulVec_injective C).mp hC (by simpa using hCBD)
  have hmp : Matrix.IsMinimumPhase A B C D := by
    rw [Matrix.isMinimumPhase_iff_forall_ker_fst_eq_zero]
    intro _ _ u v _ hbot
    have hDℂ : D.map Complex.ofRealHom = 0 := by ext i j; simp [hD0]
    rw [hDℂ, Matrix.zero_mulVec, add_zero] at hbot
    have hCℂ_rk : (C.map Complex.ofRealHom).rank = Fintype.card n :=
      (Matrix.rank_map C Complex.ofRealHom).trans hC
    exact (Matrix.rank_eq_card_iff_mulVec_injective (C.map Complex.ofRealHom)).mp hCℂ_rk
      (by simpa using hbot)
  have hsd : Matrix.IsStronglyDetectable A B C D :=
    (lemma1_isStronglyDetectable_iff A B C D).mpr ⟨hrm, hmp⟩
  exact ⟨hrm, hmp, hsd, (lemma1_hasStrongEstimator_iff A B C D).mpr hsd⟩

/-- Sufficient conditions for strong detectability in Case (c):
full column rank of `C` and `IsCaseC A B C D` unconditionally imply rank matching, minimum
phase, strong detectability, and existence of a strong estimator. -/
theorem theorem1_caseC {n q p : Type*} [Fintype n] [DecidableEq n] [Fintype q] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ} {D : Matrix p q ℝ}
    (hC : C.rank = Fintype.card n) (hCaseC : IsCaseC A B C D) :
    Matrix.IsRankMatching B C D ∧ Matrix.IsMinimumPhase A B C D ∧
      Matrix.IsStronglyDetectable A B C D ∧ Matrix.HasStrongEstimator A B C D := by
  have hX0 : B - A * leftPseudoInv C * D = 0 := (decoupling_caseC hC hCaseC).1
  have hB_eq : B = A * leftPseudoInv C * D := sub_eq_zero.mp hX0
  have hrm : Matrix.IsRankMatching B C D := by
    rw [Matrix.isRankMatching_iff_ker_le]
    intro d₀ _ hD0 _
    rw [hB_eq, ← Matrix.mulVec_mulVec, hD0, Matrix.mulVec_zero]
  have hmp : Matrix.IsMinimumPhase A B C D := by
    rw [Matrix.isMinimumPhase_iff_forall_ker_fst_eq_zero]
    intro z hz u v htop hbot
    let Aℂ := A.map Complex.ofRealHom
    let Bℂ := B.map Complex.ofRealHom
    let Cℂ := C.map Complex.ofRealHom
    let Dℂ := D.map Complex.ofRealHom
    let Mℂ := (leftPseudoInv C).map Complex.ofRealHom
    have hMCℂ : Mℂ * Cℂ = 1 := by
      rw [← map_ofRealHom_mul, leftPseudoInv_mul_self hC, map_ofRealHom_one]
    have hBℂ : Bℂ = Aℂ * Mℂ * Dℂ := by
      simpa only [Bℂ, Aℂ, Mℂ, Dℂ, map_ofRealHom_mul] using
        congrArg (·.map Complex.ofRealHom) hB_eq
    have hAM_mul : (Aℂ * Mℂ) *ᵥ (Cℂ *ᵥ u + Dℂ *ᵥ v) = Aℂ *ᵥ u + Bℂ *ᵥ v := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc Aℂ Mℂ Cℂ, hMCℂ,
        Matrix.mul_one, Matrix.mulVec_mulVec, ← hBℂ]
    have hAB_zero : Aℂ *ᵥ u + Bℂ *ᵥ v = 0 := by
      rw [← hAM_mul, hbot, Matrix.mulVec_zero]
    have hzu : z • u = 0 := by
      change (z • (1 : Matrix n n ℂ) - Aℂ) *ᵥ u - Bℂ *ᵥ v = 0 at htop
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at htop
      ext i
      have hi1 := congrFun htop i
      have hi2 := congrFun hAB_zero i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi1 hi2 ⊢
      linear_combination hi1 + hi2
    have hz_ne : z ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hz
      norm_num at hz
    exact (smul_eq_zero.mp hzu).resolve_left hz_ne
  have hsd : Matrix.IsStronglyDetectable A B C D :=
    (lemma1_isStronglyDetectable_iff A B C D).mpr ⟨hrm, hmp⟩
  exact ⟨hrm, hmp, hsd, (lemma1_hasStrongEstimator_iff A B C D).mpr hsd⟩

/-- Rank matching from full column rank `D`: whenever `D.rank = Fintype.card q`, the
rank-matching condition `Matrix.IsRankMatching B C D` holds. -/
theorem theorem1_isRankMatching_of_rank_D {n q p : Type*} [Fintype n] [Fintype q]
    (B : Matrix n q ℝ) (C : Matrix p n ℝ) {D : Matrix p q ℝ} (hD : D.rank = Fintype.card q) :
    Matrix.IsRankMatching B C D := by
  rw [Matrix.isRankMatching_iff_ker_le]
  intro d₀ _ hD0 _
  have hd₀ : d₀ = 0 := (Matrix.rank_eq_card_iff_mulVec_injective D).mp hD (by simpa using hD0)
  rw [hd₀, Matrix.mulVec_zero]

/-- Repaired sufficiency for Case (a): when `C` has full column
rank and `decouplingMat A B C D` has full column rank `2 * Fintype.card q`, the system
satisfies rank matching, minimum phase, strong detectability, and admits a strong estimator. -/
theorem theorem1_caseA_of_rank_decouplingMat {n q p : Type*} [Fintype n] [DecidableEq n]
    [Fintype q] [Fintype p] {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : Matrix p n ℝ}
    {D : Matrix p q ℝ} (hC : C.rank = Fintype.card n)
    (hH : (decouplingMat A B C D).rank = 2 * Fintype.card q) :
    Matrix.IsRankMatching B C D ∧ Matrix.IsMinimumPhase A B C D ∧
      Matrix.IsStronglyDetectable A B C D ∧ Matrix.HasStrongEstimator A B C D := by
  have hD_rk : D.rank = Fintype.card q :=
    (rank_decouplingMat_eq_two_mul_card_necessary hC hH).2.2.1
  have hrm : Matrix.IsRankMatching B C D := theorem1_isRankMatching_of_rank_D B C hD_rk
  have hmp : Matrix.IsMinimumPhase A B C D := by
    rw [Matrix.isMinimumPhase_iff_forall_ker_fst_eq_zero]
    intro z _ u v htop hbot
    let Aℂ := A.map Complex.ofRealHom
    let Bℂ := B.map Complex.ofRealHom
    let Cℂ := C.map Complex.ofRealHom
    let Dℂ := D.map Complex.ofRealHom
    let Mℂ := (leftPseudoInv C).map Complex.ofRealHom
    let Hℂ := (decouplingMat A B C D).map Complex.ofRealHom
    have hMCℂ : Mℂ * Cℂ = 1 := by
      rw [← map_ofRealHom_mul, leftPseudoInv_mul_self hC, map_ofRealHom_one]
    have hAM_eq : Aℂ *ᵥ u + (Aℂ * Mℂ * Dℂ) *ᵥ v = 0 := by
      calc Aℂ *ᵥ u + (Aℂ * Mℂ * Dℂ) *ᵥ v
          = (Aℂ * Mℂ) *ᵥ (Cℂ *ᵥ u + Dℂ *ᵥ v) := by
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc Aℂ Mℂ Cℂ,
              hMCℂ, Matrix.mul_one, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hbot, Matrix.mulVec_zero]
    have hzu_eq : z • u = (Bℂ - Aℂ * Mℂ * Dℂ) *ᵥ v := by
      change (z • (1 : Matrix n n ℂ) - Aℂ) *ᵥ u - Bℂ *ᵥ v = 0 at htop
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at htop
      rw [Matrix.sub_mulVec]
      ext i
      have hi1 := congrFun htop i
      have hi2 := congrFun hAM_eq i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hi1 hi2 ⊢
      linear_combination hi1 + hi2
    have hCu : Cℂ *ᵥ u = -(Dℂ *ᵥ v) := eq_neg_of_add_eq_zero_left hbot
    have hH_mul : Hℂ *ᵥ Sum.elim v (z • v) = 0 := by
      have hHℂ : Hℂ = Matrix.fromCols (Cℂ * (Bℂ - Aℂ * Mℂ * Dℂ)) Dℂ := by
        dsimp only [Hℂ]
        rw [decouplingMat_def, map_ofRealHom_fromCols, map_ofRealHom_mul, map_ofRealHom_sub,
          map_ofRealHom_mul, map_ofRealHom_mul]
      rw [hHℂ, Matrix.fromCols_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        ← Matrix.mulVec_mulVec, ← hzu_eq, Matrix.mulVec_smul, hCu, Matrix.mulVec_smul]
      simp
    have hHℂ_rk : Hℂ.rank = Fintype.card (q ⊕ q) := by
      rw [Matrix.rank_map (decouplingMat A B C D) Complex.ofRealHom, hH, Fintype.card_sum,
        two_mul]
    have hv : v = 0 := by
      have helim : Sum.elim v (z • v) = 0 :=
        (Matrix.rank_eq_card_iff_mulVec_injective Hℂ).mp hHℂ_rk (by simpa using hH_mul)
      exact funext fun j ↦ congrFun helim (Sum.inl j)
    rw [hv, Matrix.mulVec_zero, add_zero] at hbot
    have hCℂ_rk : Cℂ.rank = Fintype.card n :=
      (Matrix.rank_map C Complex.ofRealHom).trans hC
    exact (Matrix.rank_eq_card_iff_mulVec_injective Cℂ).mp hCℂ_rk (by simpa using hbot)
  have hsd : Matrix.IsStronglyDetectable A B C D :=
    (lemma1_isStronglyDetectable_iff A B C D).mpr ⟨hrm, hmp⟩
  exact ⟨hrm, hmp, hsd, (lemma1_hasStrongEstimator_iff A B C D).mpr hsd⟩

end TheoremOne

/-! ### 6. Counterexamples and positive witness for Case (a) strong detectability -/

section TheoremOneWitnesses

/-- Counterexample without `rank(H) = 2q` (`n = 1, p = 2, q = 2, g = 1, r = 1`): an admissible
plant with full column rank `C` in Case (a) admitting a nonzero decoupling matrix `K` with
`K * decouplingMat A B C D = 0`, yet failing `IsRankMatching`, `IsMinimumPhase`,
`IsStronglyDetectable`, and `HasStrongEstimator`. -/
theorem exists_caseA_decoupled_not_stronglyDetectable :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 2) (Fin 1) ℝ)
      (D : Matrix (Fin 2) (Fin 2) ℝ) (K : Matrix (Fin 1) (Fin 2) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧ IsCaseA A B C D ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧
        ¬ Matrix.IsRankMatching B C D ∧ ¬ Matrix.IsMinimumPhase A B C D ∧
        ¬ Matrix.IsStronglyDetectable A B C D ∧ ¬ Matrix.HasStrongEstimator A B C D := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  have hCBAMD : e0Col2 * (B - A * leftPseudoInv e0Col2 * e00Mat2) =
      Matrix.of ![![-2, 1], ![0, 0]] := by
    rw [leftPseudoInv_e0Col2]
    ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_one];
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
          A, B, e0Col2, e00Mat2, Matrix.of_apply, Matrix.transpose_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one];
        norm_num)
  have hCaseA : IsCaseA A B e0Col2 e00Mat2 := by
    rw [isCaseA_iff, hCBAMD]
    exact ⟨ne_zero_of_entry (i := 0) (j := 1) (by simp), e00Mat2_ne_zero⟩
  have hKH : e1Row2 * decouplingMat A B e0Col2 e00Mat2 = 0 := by
    rw [mul_decouplingMat_eq_zero_iff, hCBAMD]
    refine ⟨?_, e1Row2_mul_e00Mat2⟩
    ext i j; fin_cases i; fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [e1Row2])
  have hnrm : ¬ Matrix.IsRankMatching B e0Col2 e00Mat2 := by
    rw [Matrix.isRankMatching_iff_ker_le]
    push Not
    refine ⟨![0, 1], ![-1, 0], ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [e00Mat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext i
      fin_cases i <;>
        (rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
          Fin.sum_univ_two, Fin.sum_univ_two];
          simp [e0Col2, B, e00Mat2, Matrix.mul_apply])
    · exact ne_zero_of_entry_fun (i := 0)
        (by simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hnmp : ¬ Matrix.IsMinimumPhase A B e0Col2 e00Mat2 := by
    rw [Matrix.isMinimumPhase_iff_forall_ker_fst_eq_zero]
    push Not
    refine ⟨2, by norm_num, ![1], ![-1, 0], ?_, ?_, fun h ↦ by simpa using congrFun h 0⟩
    · ext i; fin_cases i; norm_num [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i <;>
        norm_num [e0Col2, e00Mat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hnsd : ¬ Matrix.IsStronglyDetectable A B e0Col2 e00Mat2 := fun h ↦
    hnrm ((lemma1_isStronglyDetectable_iff A B e0Col2 e00Mat2).mp h).1
  exact ⟨A, B, 1, e0Col2, e00Mat2, e1Row2, isAdmissiblePlant_unit_G A e0Col2_rank, e0Col2_rank,
    hCaseA, e1Row2_ne_zero, hKH, hnrm, hnmp, hnsd,
    fun h ↦ hnsd ((lemma1_hasStrongEstimator_iff A B e0Col2 e00Mat2).mp h)⟩

/-- Counterexample with `D.rank = Fintype.card q` (`n = 1, p = 3, q = 1, g = 1, r = 1`): an
admissible plant with full column rank `C` in Case (a) where `D` also has full column rank `q`
and a nonzero `K` satisfies `K * decouplingMat A B C D = 0`, so rank matching holds, yet
`I_n - z⁻¹ X C` is singular at `z = 2` and minimum phase, strong detectability, and estimator
existence all fail. -/
theorem exists_caseA_decoupled_rankD_not_minimumPhase :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 3) (Fin 1) ℝ)
      (D : Matrix (Fin 3) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 3) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧
        D.rank = Fintype.card (Fin 1) ∧ IsCaseA A B C D ∧
        K ≠ 0 ∧ K * decouplingMat A B C D = 0 ∧ Matrix.IsRankMatching B C D ∧
        ¬ Matrix.IsMinimumPhase A B C D ∧ ¬ Matrix.IsStronglyDetectable A B C D ∧
        ¬ Matrix.HasStrongEstimator A B C D := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let D : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let K : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 1, 0]]
  have hC : C.rank = Fintype.card (Fin 1) := rank_fin_one_col_eq_one (by simp [C])
  have hD : D.rank = Fintype.card (Fin 1) := rank_fin_one_col_eq_one (by simp [D])
  have hMD : leftPseudoInv C * D = 1 := by simpa [D, C] using leftPseudoInv_mul_self hC
  have hCBAMD : C * (B - A * leftPseudoInv C * D) = -(C * A) := by
    rw [Matrix.mul_assoc A, hMD, Matrix.mul_one]
    simp only [B, zero_sub, Matrix.mul_neg]
  have hCaseA : IsCaseA A B C D := by
    rw [isCaseA_iff, hCBAMD]
    refine ⟨fun h ↦ ?_, ne_zero_of_entry (i := 0) (j := 0) (by simp [D])⟩
    have h00 := congrFun (congrFun h 0) 0
    rw [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one] at h00
    simp [A, C] at h00
  have hKH : K * decouplingMat A B C D = 0 := by
    rw [mul_decouplingMat_eq_zero_iff, hCBAMD, Matrix.mul_neg, neg_eq_zero]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [A, C, K, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [D, K]
  have hrm : Matrix.IsRankMatching B C D := theorem1_isRankMatching_of_rank_D B C hD
  have hnmp : ¬ Matrix.IsMinimumPhase A B C D := by
    rw [Matrix.isMinimumPhase_iff_forall_ker_fst_eq_zero]
    push Not
    refine ⟨2, by norm_num, ![1], ![-1], ?_, ?_, fun h ↦ by simpa using congrFun h 0⟩
    · ext i; fin_cases i; norm_num [A, B, Matrix.mulVec, dotProduct]
    · ext i; fin_cases i <;> norm_num [C, D, Matrix.mulVec, dotProduct]
  have hnsd : ¬ Matrix.IsStronglyDetectable A B C D := fun h ↦
    hnmp ((lemma1_isStronglyDetectable_iff A B C D).mp h).2
  exact ⟨A, B, G, C, D, K, isAdmissiblePlant_unit_G A hC, hC, hD, hCaseA,
    ne_zero_of_entry (i := 0) (j := 1) (by simp [K]), hKH, hrm, hnmp, hnsd,
    fun h ↦ hnsd ((lemma1_hasStrongEstimator_iff A B C D).mp h)⟩

/-- Positive non-vacuity witness (`n = 1, p = 3, q = 1, g = 1, r = 1`): an admissible plant with
full column rank `C` in Case (a) where `(decouplingMat A B C D).rank = 2 * Fintype.card q` and a
nonzero `K` satisfies `K * decouplingMat A B C D = 0`, satisfying rank matching, minimum phase,
strong detectability, and strong estimator existence. -/
theorem exists_caseA_decoupled_stronglyDetectable_witness :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ)
      (G : Matrix (Fin 1) (Fin 1) ℝ) (C : Matrix (Fin 3) (Fin 1) ℝ)
      (D : Matrix (Fin 3) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 3) ℝ),
      IsAdmissiblePlant A G C ∧ C.rank = Fintype.card (Fin 1) ∧ IsCaseA A B C D ∧
        (decouplingMat A B C D).rank = 2 * Fintype.card (Fin 1) ∧ K ≠ 0 ∧
        K * decouplingMat A B C D = 0 ∧ Matrix.IsRankMatching B C D ∧
        Matrix.IsMinimumPhase A B C D ∧ Matrix.IsStronglyDetectable A B C D ∧
        Matrix.HasStrongEstimator A B C D := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let B : Matrix (Fin 1) (Fin 1) ℝ := 1
  let G : Matrix (Fin 1) (Fin 1) ℝ := 1
  let C : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
  let D : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![0], ![1], ![0]]
  let K : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![0, 0, 1]]
  have hC : C.rank = Fintype.card (Fin 1) := rank_fin_one_col_eq_one (by simp [C])
  have hMD0 : leftPseudoInv C * D = 0 := by
    rw [show leftPseudoInv C = Cᵀ from leftPseudoInv_e0_fin3]
    ext i j; fin_cases i; fin_cases j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [C, D]
  have hCaseA : IsCaseA A B C D := by
    rw [isCaseA_iff, Matrix.mul_assoc A, hMD0, Matrix.mul_zero, sub_zero]
    simp only [B, Matrix.mul_one]
    exact ⟨ne_zero_of_entry (i := 0) (j := 0) (by simp [C]),
      ne_zero_of_entry (i := 1) (j := 0) (by simp [D])⟩
  have hH_rk : (decouplingMat A B C D).rank = 2 * Fintype.card (Fin 1) := by
    have hinj : Function.Injective (decouplingMat A B C D).mulVec := fun w₁ w₂ hw ↦ by
      have h0 := congrFun hw 0
      have h1 := congrFun hw 1
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
        decouplingMat_apply_inl, decouplingMat_apply_inr, Matrix.mul_assoc A, hMD0,
        Matrix.mul_zero, sub_zero, B, Matrix.mul_one, C, D, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
      ext (j | j) <;> fin_cases j <;> simp [h0, h1]
    simpa using (Matrix.rank_eq_card_iff_mulVec_injective (decouplingMat A B C D)).mpr hinj
  have hKH : K * decouplingMat A B C D = 0 := by
    rw [mul_decouplingMat_eq_zero_iff, Matrix.mul_assoc A, hMD0, Matrix.mul_zero, sub_zero]
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j
    · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [B, C, K]
    · rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [D, K]
  obtain ⟨hrm, hmp, hsd, hest⟩ := theorem1_caseA_of_rank_decouplingMat hC hH_rk
  exact ⟨A, B, G, C, D, K, isAdmissiblePlant_unit_G A hC, hC, hCaseA, hH_rk,
    ne_zero_of_entry (i := 0) (j := 2) (by simp [K]), hKH, hrm, hmp, hsd, hest⟩

end TheoremOneWitnesses

end Papers.arxiv_2209_07104
