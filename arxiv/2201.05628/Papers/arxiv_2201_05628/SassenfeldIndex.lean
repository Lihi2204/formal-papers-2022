module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas P. Wihler, "A note on the Sassenfeld
   criterion and its relation to H-matrices", arXiv:2201.05628,
   https://arxiv.org/abs/2201.05628. Original paper copyright (c) 2022 Thomas P. Wihler, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Sassenfeld Index and Iterative Estimation

Formalization of Section 3 of Thomas P. Wihler, *A note on the Sassenfeld
criterion and its relation to H-matrices* (`arXiv:2201.05628`):

1. **Sassenfeld vector & index**: `sassenfeldVec` (`\eqref{eq:s}`) and `sassenfeldIndex`
   ($\mu(\mat A, \mat P) := \|\mat s(\mat A, \mat P)\|_\infty$), together with nonnegativity,
   comparison-system identities, and monotonicity
   (`sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge`, Corollary ).
2. **Iteration-matrix bound & invertibility**: `linfty_opNorm_one_sub_inv_mul_le`
   (Proposition :
   $\|\mat I_m - \mat P^{-1} \mat A\|_\infty \le \mu(\mat A, \mat P)$) and
   `isUnit_add_smul_of_sassenfeldIndex_lt` (Corollary : invertibility of
   $\mat A + \tau \mat P$ for $|\tau + 1| > \mu(\mat A, \mat P)$).
3. **Iterative estimation of the Sassenfeld index**: `sassenfeldIterStep` (`\eqref{eq:sk}`) and
   Proposition  (`exists_comparisonMatrix_mulVec_ge`,
   `sassenfeldIterStep_antitone_of_le`, `sassenfeldVec_le_iterate_sassenfeldIterStep`,
   `sassenfeldIndex_le_norm_iterate_sassenfeldIterStep`, `tendsto_iterate_sassenfeldIterStep`, and
   `tendsto_norm_iterate_sassenfeldIterStep`).

## Main declarations

- `Papers.arxiv_2201_05628.sassenfeldVec`, `Papers.arxiv_2201_05628.sassenfeldIndex`,
  `Papers.arxiv_2201_05628.sassenfeldIterStep`.
- `Papers.arxiv_2201_05628.linfty_opNorm_one_sub_inv_mul_le`,
  `Papers.arxiv_2201_05628.isUnit_add_smul_of_sassenfeldIndex_lt`.
- `Papers.arxiv_2201_05628.sassenfeldIndex_le_norm_iterate_sassenfeldIterStep`,
  `Papers.arxiv_2201_05628.tendsto_norm_iterate_sassenfeldIterStep`,
  `Papers.arxiv_2201_05628.sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge`.

## Source correspondence

Corresponds to `paper1.tex`, Section :
* : `sassenfeldVec`.
* Definition (Sassenfeld index): `sassenfeldIndex`.
* Proposition : `linfty_opNorm_one_sub_inv_mul_le`
  (proved without requiring `IsUnit A`).
* Corollary : `isUnit_add_smul_of_sassenfeldIndex_lt`.
* : `sassenfeldIterStep`.
* Proposition : `exists_comparisonMatrix_mulVec_ge`,
  `sassenfeldIterStep_antitone_of_le`, `sassenfeldVec_le_iterate_sassenfeldIterStep`,
  `sassenfeldIndex_le_norm_iterate_sassenfeldIterStep`, `tendsto_iterate_sassenfeldIterStep`,
  `tendsto_norm_iterate_sassenfeldIterStep`.
* Corollary : `sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge`.
-/

public section

open Filter Matrix
open scoped Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2201_05628

section SassenfeldDefinitions

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- The Sassenfeld vector `s(A, P) = ⟨P⟩⁻¹ *ᵥ (|A - P| *ᵥ 1)` (`\eqref{eq:s}`) of a matrix `A` with
respect to a preconditioner `P`. -/
noncomputable def sassenfeldVec (A P : Matrix n n K) : n → ℝ :=
  P.comparisonMatrix⁻¹ *ᵥ ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ))

/-- Definitional expansion of `sassenfeldVec`. -/
theorem sassenfeldVec_def (A P : Matrix n n K) :
    sassenfeldVec A P = P.comparisonMatrix⁻¹ *ᵥ ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) := by
  rfl

/-- The Sassenfeld index `μ(A, P) = ‖s(A, P)‖_∞` of a matrix `A` with respect to a preconditioner
`P`. -/
noncomputable def sassenfeldIndex (A P : Matrix n n K) : ℝ :=
  ‖sassenfeldVec A P‖

/-- Definitional expansion of `sassenfeldIndex`. -/
theorem sassenfeldIndex_def (A P : Matrix n n K) :
    sassenfeldIndex A P = ‖sassenfeldVec A P‖ := by rfl

/-- The Sassenfeld index is always nonnegative. -/
theorem sassenfeldIndex_nonneg (A P : Matrix n n K) : 0 ≤ sassenfeldIndex A P :=
  norm_nonneg _

/-- When `P` is an H-matrix, `s(A, P)` solves the comparison system
`⟨P⟩ *ᵥ s(A, P) = |A - P| *ᵥ 1`. -/
theorem comparisonMatrix_mulVec_sassenfeldVec (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) :
    P.comparisonMatrix *ᵥ sassenfeldVec A P = (A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ) := by
  obtain ⟨hu, _⟩ := ((Matrix.isHMatrix_tfae P).out 1 4).mp hP
  have hdet : IsUnit P.comparisonMatrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [sassenfeldVec_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Componentwise comparison equation satisfied by `s(A, P)` when `P` is an H-matrix:
`‖P i i‖ * s_i - ∑_{j ≠ i} ‖P i j‖ * s_j = ∑_j ‖A i j - P i j‖`. -/
theorem comparisonMatrix_mulVec_sassenfeldVec_apply (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) (i : n) :
    ‖P i i‖ * sassenfeldVec A P i - ∑ j ∈ Finset.univ.erase i, ‖P i j‖ * sassenfeldVec A P j =
      ∑ j : n, ‖A i j - P i j‖ := by
  have hrow := congrFun (comparisonMatrix_mulVec_sassenfeldVec A hP) i
  have hlhs : (P.comparisonMatrix *ᵥ sassenfeldVec A P) i =
      ‖P i i‖ * sassenfeldVec A P i -
        ∑ j ∈ Finset.univ.erase i, ‖P i j‖ * sassenfeldVec A P j := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ P.comparisonMatrix i j * sassenfeldVec A P j) (Finset.mem_univ i),
      comparisonMatrix_apply_self, sub_eq_add_neg]
    congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [comparisonMatrix_apply_ne P (Finset.mem_erase.mp hj).1.symm, neg_mul]
  have hrhs : ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i = ∑ j : n, ‖A i j - P i j‖ := by
    simp [mulVec, dotProduct, entrywiseAbs_apply]
  rw [hlhs, hrhs] at hrow
  exact hrow

/-- When `P` is an H-matrix, every component of `s(A, P)` is nonnegative. -/
theorem sassenfeldVec_nonneg (A : Matrix n n K) {P : Matrix n n K} (hP : P.IsHMatrix) (i : n) :
    0 ≤ sassenfeldVec A P i := by
  obtain ⟨_, hinv⟩ := ((Matrix.isHMatrix_tfae P).out 1 4).mp hP
  rw [sassenfeldVec_def, mulVec, dotProduct]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (hinv.apply i j) ?_
  simp only [mulVec, dotProduct, entrywiseAbs_apply, mul_one]
  exact Finset.sum_nonneg fun k _ ↦ norm_nonneg _

/-- The Sassenfeld vector of a matrix with respect to itself vanishes identically. -/
@[simp]
theorem sassenfeldVec_self (A : Matrix n n K) : sassenfeldVec A A = 0 := by
  simp [sassenfeldVec_def]

/-- The Sassenfeld index of a matrix with respect to itself is zero. -/
@[simp]
theorem sassenfeldIndex_self (A : Matrix n n K) : sassenfeldIndex A A = 0 := by
  simp [sassenfeldIndex_def]

/-- Each entry of `s(A, P)` is bounded above by the Sassenfeld index `μ(A, P)`. -/
theorem sassenfeldVec_apply_le_sassenfeldIndex (A P : Matrix n n K) (i : n) :
    sassenfeldVec A P i ≤ sassenfeldIndex A P := by
  rw [sassenfeldIndex_def]
  exact (le_abs_self _).trans (norm_le_pi_norm (sassenfeldVec A P) i)

/-- Characterization of `sassenfeldIndex A P ≤ c` for `0 ≤ c` and `P.IsHMatrix`. -/
theorem sassenfeldIndex_le_iff (A : Matrix n n K) {P : Matrix n n K} (hP : P.IsHMatrix) {c : ℝ}
    (hc : 0 ≤ c) :
    sassenfeldIndex A P ≤ c ↔ ∀ i : n, sassenfeldVec A P i ≤ c := by
  rw [sassenfeldIndex_def, pi_norm_le_iff_of_nonneg hc]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_of_nonneg (sassenfeldVec_nonneg A hP i)]

/-- Entrywise comparison monotonicity (`\eqref{eq:delta}` at the vector level): if `P` is an
H-matrix and `|A - P| *ᵥ 1 ≤ ⟨P⟩ *ᵥ v`, then `s(A, P) ≤ v` componentwise. -/
theorem sassenfeldVec_le_of_comparisonMatrix_mulVec_ge (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) {v : n → ℝ}
    (hv : ∀ i : n, ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i ≤ (P.comparisonMatrix *ᵥ v) i)
    (i : n) :
    sassenfeldVec A P i ≤ v i := by
  obtain ⟨hu, hinv⟩ := ((Matrix.isHMatrix_tfae P).out 1 4).mp hP
  have hdet : IsUnit P.comparisonMatrix.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have h1 : (P.comparisonMatrix⁻¹ *ᵥ ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ))) i ≤
      (P.comparisonMatrix⁻¹ *ᵥ (P.comparisonMatrix *ᵥ v)) i := by
    simp only [mulVec, dotProduct]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (hinv.apply i j)
  rwa [← sassenfeldVec_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
    Matrix.one_mulVec] at h1

/-- **Corollary**: if `P` is an H-matrix and `v : n → ℝ` satisfies
`|A - P| *ᵥ 1 ≤ ⟨P⟩ *ᵥ v`, then `μ(A, P) ≤ ‖v‖_∞`. -/
theorem sassenfeldIndex_le_of_comparisonMatrix_mulVec_ge (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) {v : n → ℝ}
    (hv : ∀ i : n, ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i ≤ (P.comparisonMatrix *ᵥ v) i) :
    sassenfeldIndex A P ≤ ‖v‖ := by
  rw [sassenfeldIndex_le_iff A hP (norm_nonneg v)]
  intro i
  exact (sassenfeldVec_le_of_comparisonMatrix_mulVec_ge A hP hv i).trans
    ((le_abs_self _).trans (norm_le_pi_norm v i))

end SassenfeldDefinitions

section NormBoundAndInvertibility

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Proposition**: for any matrix `A` and any H-matrix preconditioner `P`,
the `ℓ_∞` operator norm of the iteration matrix `1 - P⁻¹ * A` is bounded above by the Sassenfeld
index: `‖1 - P⁻¹ * A‖ ≤ μ(A, P)`. -/
theorem linfty_opNorm_one_sub_inv_mul_le (A : Matrix n n K) {P : Matrix n n K} (hP : P.IsHMatrix) :
    ‖(1 : Matrix n n K) - P⁻¹ * A‖ ≤ sassenfeldIndex A P := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hfac : (1 : Matrix n n K) - P⁻¹ * A = P⁻¹ * (P - A) := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul P hdetP]
  rw [hfac, linfty_opNorm_def]
  have hrow : ∀ i : n, (∑ k : n, ‖(P⁻¹ * (P - A)) i k‖₊ : ℝ) ≤ sassenfeldIndex A P := fun i ↦ by
    have hsum : (∑ k : n, ‖(P⁻¹ * (P - A)) i k‖₊ : ℝ) ≤ sassenfeldVec A P i := by
      calc (∑ k : n, ‖(P⁻¹ * (P - A)) i k‖₊ : ℝ)
          = ∑ k : n, ‖∑ j : n, P⁻¹ i j * (P - A) j k‖ := by
            simp [Matrix.mul_apply]
        _ ≤ ∑ k : n, ∑ j : n, ‖P⁻¹ i j‖ * ‖(P - A) j k‖ :=
            Finset.sum_le_sum fun k _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
        _ ≤ ∑ k : n, ∑ j : n, P.comparisonMatrix⁻¹ i j * (A - P).entrywiseAbs j k := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            have habs : ‖(P - A) j k‖ = (A - P).entrywiseAbs j k := by
              rw [entrywiseAbs_apply, ← neg_sub A P, Matrix.neg_apply, norm_neg]
            rw [habs]
            exact mul_le_mul_of_nonneg_right (hP.norm_inv_apply_le i j) (norm_nonneg _)
        _ = ∑ j : n, P.comparisonMatrix⁻¹ i j * ∑ k : n, (A - P).entrywiseAbs j k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = sassenfeldVec A P i := by
            simp [sassenfeldVec_def, mulVec, dotProduct]
    exact hsum.trans (sassenfeldVec_apply_le_sassenfeldIndex A P i)
  calc ((Finset.univ.sup fun i : n ↦ ∑ k : n, ‖(P⁻¹ * (P - A)) i k‖₊ : ℝ≥0) : ℝ)
      ≤ ((Real.toNNReal (sassenfeldIndex A P) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦
          (Real.le_toNNReal_iff_coe_le (sassenfeldIndex_nonneg A P)).mpr
            (by simpa [NNReal.coe_sum] using hrow i))
    _ = sassenfeldIndex A P := Real.coe_toNNReal _ (sassenfeldIndex_nonneg A P)

/-- **Corollary**: given a matrix `A` and a preconditioner `P ∈ ℋ_m`, the
shifted matrix `A + τ • P` is nonsingular (`IsUnit`) whenever `μ(A, P) < ‖τ + 1‖`. -/
theorem isUnit_add_smul_of_sassenfeldIndex_lt (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) {τ : K} (hτ : sassenfeldIndex A P < ‖τ + 1‖) :
    IsUnit (A + τ • P) := by
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  rw [← mulVec_injective_iff_isUnit]
  intro u v huv
  rw [← sub_eq_zero]
  set w : n → K := u - v
  have hw0 : (A + τ • P) *ᵥ w = 0 := by rw [mulVec_sub, huv, sub_self]
  have heig : ((1 : Matrix n n K) - P⁻¹ * A) *ᵥ w = (τ + 1) • w := by
    have hPA : (P - A) *ᵥ w = (τ + 1) • (P *ᵥ w) := by
      ext i
      have hi := congrFun hw0 i
      simp only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hi
      simp only [sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -hi
    have hmulP := congrArg (P⁻¹ *ᵥ ·) hPA
    rw [mulVec_mulVec, show P⁻¹ * (P - A) = (1 : Matrix n n K) - P⁻¹ * A by
      rw [Matrix.mul_sub, Matrix.nonsing_inv_mul P hdetP],
      mulVec_smul, mulVec_mulVec, Matrix.nonsing_inv_mul P hdetP, one_mulVec] at hmulP
    exact hmulP
  have hnorm_eq : ‖τ + 1‖ * ‖w‖ ≤ sassenfeldIndex A P * ‖w‖ := by
    calc ‖τ + 1‖ * ‖w‖
        = ‖(τ + 1) • w‖ := (norm_smul (τ + 1) w).symm
      _ = ‖((1 : Matrix n n K) - P⁻¹ * A) *ᵥ w‖ := by rw [heig]
      _ ≤ ‖(1 : Matrix n n K) - P⁻¹ * A‖ * ‖w‖ := linfty_opNorm_mulVec _ w
      _ ≤ sassenfeldIndex A P * ‖w‖ :=
          mul_le_mul_of_nonneg_right (linfty_opNorm_one_sub_inv_mul_le A hP) (norm_nonneg w)
  have hw_norm : ‖w‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    nlinarith
  exact norm_eq_zero.mp hw_norm

end NormBoundAndInvertibility

section IterativeEstimation

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- One step of the iterative scheme `\eqref{eq:sk}` for approximating `s(A, P)`:
`|diag(P)| s^{(k+1)} = |off(P)| s^{(k)} + |A - P| e`, written explicitly as
`s^{(k+1)} = |P.jacobiIter| *ᵥ s^{(k)} + diag(‖P i i‖⁻¹) *ᵥ (|A - P| *ᵥ 1)`. -/
noncomputable def sassenfeldIterStep (A P : Matrix n n K) (s : n → ℝ) : n → ℝ :=
  P.jacobiIter.entrywiseAbs *ᵥ s +
    (diagonal fun i : n ↦ ‖P i i‖⁻¹) *ᵥ ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ))

/-- Definitional formula for `sassenfeldIterStep`. -/
theorem sassenfeldIterStep_def (A P : Matrix n n K) (s : n → ℝ) :
    sassenfeldIterStep A P s = P.jacobiIter.entrywiseAbs *ᵥ s +
      (diagonal fun i : n ↦ ‖P i i‖⁻¹) *ᵥ ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) := by rfl

/-- When `P` is an H-matrix, `|diag(P)| *ᵥ sassenfeldIterStep A P s = |off(P)| *ᵥ s + |A - P| *ᵥ 1`,
matching equation `\eqref{eq:sk}`. -/
theorem diagonal_norm_mulVec_sassenfeldIterStep (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) (s : n → ℝ) :
    (diagonal fun i : n ↦ ‖P i i‖) *ᵥ sassenfeldIterStep A P s =
      P.jacobiOffDiag.entrywiseAbs *ᵥ s + ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) := by
  have hd : ∀ i : n, P i i ≠ 0 := hP.diag_ne_zero
  have hdiag_mul_inv : (diagonal fun i : n ↦ ‖P i i‖) * (diagonal fun i : n ↦ ‖P i i‖⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hd i))]
    · simp [hij]
  have hdiag_jacobi : (diagonal fun i : n ↦ ‖P i i‖) * P.jacobiIter.entrywiseAbs =
      P.jacobiOffDiag.entrywiseAbs := by
    ext i j
    rw [diagonal_mul]
    by_cases hij : i = j
    · subst hij
      rw [entrywiseAbs_jacobiIter_apply_self, mul_zero, entrywiseAbs_apply,
        jacobiOffDiag_apply_self, norm_zero]
    · rw [entrywiseAbs_jacobiIter_apply_ne P hij, entrywiseAbs_apply, jacobiOffDiag_apply_ne P hij,
        norm_neg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (hd i))]
  rw [sassenfeldIterStep_def, mulVec_add, mulVec_mulVec, hdiag_jacobi, mulVec_mulVec,
    hdiag_mul_inv, one_mulVec]

/-- Relation to the comparison matrix: when `P` is an H-matrix,
`⟨P⟩ *ᵥ s = |diag(P)| *ᵥ (s - sassenfeldIterStep A P s) + |A - P| *ᵥ 1`. -/
theorem comparisonMatrix_mulVec_eq_diagonal_norm_mulVec_sub (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) (s : n → ℝ) :
    P.comparisonMatrix *ᵥ s =
      (diagonal fun i : n ↦ ‖P i i‖) *ᵥ (s - sassenfeldIterStep A P s) +
        ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) := by
  have hcomp : P.comparisonMatrix =
      (diagonal fun i : n ↦ ‖P i i‖) - P.jacobiOffDiag.entrywiseAbs := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, comparisonMatrix_apply_ne, jacobiOffDiag_apply_ne]
  rw [mulVec_sub, diagonal_norm_mulVec_sassenfeldIterStep A hP s, hcomp, sub_mulVec]
  abel

/-- The Sassenfeld vector `s(A, P)` is a fixed point of `sassenfeldIterStep A P`. -/
theorem sassenfeldIterStep_sassenfeldVec (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) :
    sassenfeldIterStep A P (sassenfeldVec A P) = sassenfeldVec A P := by
  have hd : ∀ i : n, P i i ≠ 0 := hP.diag_ne_zero
  have hunit : IsUnit (diagonal fun i : n ↦ ‖P i i‖) := by
    rw [isUnit_iff_isUnit_det, det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ norm_ne_zero_iff.mpr (hd i)).isUnit
  have hmul : (diagonal fun i : n ↦ ‖P i i‖) *ᵥ sassenfeldIterStep A P (sassenfeldVec A P) =
      (diagonal fun i : n ↦ ‖P i i‖) *ᵥ sassenfeldVec A P := by
    ext i
    have h1 := congrFun (comparisonMatrix_mulVec_eq_diagonal_norm_mulVec_sub A hP
      (sassenfeldVec A P)) i
    rw [comparisonMatrix_mulVec_sassenfeldVec A hP, mulVec_sub] at h1
    simp only [Pi.add_apply, Pi.sub_apply] at h1
    linarith
  exact (mulVec_injective_iff_isUnit.mpr hunit) hmul

/-- **Proposition (, existence part)**: for any matrix `A` and any H-matrix `P`,
there exists a vector `s₀ : n → ℝ` satisfying `|A - P| *ᵥ 1 ≤ ⟨P⟩ *ᵥ s₀` (`\eqref{eq:20210326}`).
-/
theorem exists_comparisonMatrix_mulVec_ge (A : Matrix n n K) {P : Matrix n n K} (hP : P.IsHMatrix) :
    ∃ s₀ : n → ℝ, ∀ i : n,
      ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i ≤ (P.comparisonMatrix *ᵥ s₀) i :=
  ⟨sassenfeldVec A P, fun i ↦ by rw [comparisonMatrix_mulVec_sassenfeldVec A hP]⟩

/-- Monotonicity of the iterates `(sassenfeldIterStep A P)^[k] s₀` when the initial vector `s₀`
satisfies `\eqref{eq:20210326}`: `s^{(k+1)} ≤ s^{(k)}` componentwise for all `k`. -/
theorem sassenfeldIterStep_antitone_of_le (A : Matrix n n K) {P : Matrix n n K} (hP : P.IsHMatrix)
    {s₀ : n → ℝ}
    (hs₀ : ∀ i : n, ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i ≤ (P.comparisonMatrix *ᵥ s₀) i)
    (k : ℕ) (i : n) :
    (sassenfeldIterStep A P)^[k + 1] s₀ i ≤ (sassenfeldIterStep A P)^[k] s₀ i := by
  have hbase : ∀ j : n, sassenfeldIterStep A P s₀ j ≤ s₀ j := fun j ↦ by
    have hcomp := congrFun (comparisonMatrix_mulVec_eq_diagonal_norm_mulVec_sub A hP s₀) j
    have hge := hs₀ j
    rw [hcomp] at hge
    simp only [Pi.add_apply] at hge
    have hdiff : 0 ≤ ((diagonal fun r : n ↦ ‖P r r‖) *ᵥ (s₀ - sassenfeldIterStep A P s₀)) j := by
      linarith
    rw [mulVec_diagonal] at hdiff
    have hsub : 0 ≤ s₀ j - sassenfeldIterStep A P s₀ j :=
      nonneg_of_mul_nonneg_right hdiff (hP.norm_diag_pos j)
    linarith
  induction k generalizing i with
  | zero => exact hbase i
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    nth_rw 1 [sassenfeldIterStep_def]
    nth_rw 2 [sassenfeldIterStep_def]
    simp only [Pi.add_apply, add_le_add_iff_right, mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
      (P.jacobiIter.entrywiseAbs_isEntrywiseNonneg i j)
    simpa only [Function.iterate_succ_apply'] using ih j

/-- Error recurrence for `sassenfeldIterStep`:
`s^{(k)} - s(A, P) = |P.jacobiIter| ^ k *ᵥ (s₀ - s(A, P))`. -/
theorem iterate_sassenfeldIterStep_sub_sassenfeldVec (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) (s₀ : n → ℝ) (k : ℕ) :
    (sassenfeldIterStep A P)^[k] s₀ - sassenfeldVec A P =
      (P.jacobiIter.entrywiseAbs ^ k) *ᵥ (s₀ - sassenfeldVec A P) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec, ← ih]
    conv_lhs => rw [← sassenfeldIterStep_sassenfeldVec A hP]
    simp only [sassenfeldIterStep_def, add_sub_add_right_eq_sub, ← mulVec_sub]

/-- **Proposition (, vector lower bound)**: if `s₀` satisfies
`\eqref{eq:20210326}`, then `s(A, P) ≤ s^{(k)}` componentwise for every `k ≥ 0`. -/
theorem sassenfeldVec_le_iterate_sassenfeldIterStep (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) {s₀ : n → ℝ}
    (hs₀ : ∀ i : n, ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i ≤ (P.comparisonMatrix *ᵥ s₀) i)
    (k : ℕ) (i : n) :
    sassenfeldVec A P i ≤ (sassenfeldIterStep A P)^[k] s₀ i := by
  have hdiff := congrFun (iterate_sassenfeldIterStep_sub_sassenfeldVec A hP s₀ k) i
  have hbase_le : ∀ j : n, sassenfeldVec A P j ≤ s₀ j :=
    sassenfeldVec_le_of_comparisonMatrix_mulVec_ge A hP hs₀
  have hpow_nn : ∀ m : ℕ, ∀ r c : n, 0 ≤ (P.jacobiIter.entrywiseAbs ^ m) r c := fun m ↦ by
    induction m with
    | zero =>
      intro r c; by_cases hrc : r = c <;> simp [hrc]
    | succ m ihm =>
      intro r c; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦
        mul_nonneg (ihm r l) (P.jacobiIter.entrywiseAbs_isEntrywiseNonneg l c)
  have hrem_nn : 0 ≤ ((P.jacobiIter.entrywiseAbs ^ k) *ᵥ (s₀ - sassenfeldVec A P)) i := by
    simp only [mulVec, dotProduct, Pi.sub_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hpow_nn k i j) (sub_nonneg.mpr (hbase_le j))
  simp only [Pi.sub_apply] at hdiff
  linarith

/-- **Proposition (, norm upper bound)**: if `s₀` satisfies `\eqref{eq:20210326}`,
then `μ(A, P) ≤ ‖s^{(k)}‖_∞` for every `k ≥ 0`. -/
theorem sassenfeldIndex_le_norm_iterate_sassenfeldIterStep (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) {s₀ : n → ℝ}
    (hs₀ : ∀ i : n, ((A - P).entrywiseAbs *ᵥ fun _ ↦ (1 : ℝ)) i ≤ (P.comparisonMatrix *ᵥ s₀) i)
    (k : ℕ) :
    sassenfeldIndex A P ≤ ‖(sassenfeldIterStep A P)^[k] s₀‖ := by
  rw [sassenfeldIndex_le_iff A hP (norm_nonneg _)]
  intro i
  exact (sassenfeldVec_le_iterate_sassenfeldIterStep A hP hs₀ k i).trans
    ((le_abs_self _).trans (norm_le_pi_norm ((sassenfeldIterStep A P)^[k] s₀) i))

/-- **Proposition (, vector convergence)**: for any H-matrix `P` and any initial
vector `s₀ : n → ℝ`, the iterates `(sassenfeldIterStep A P)^[k] s₀` converge to `s(A, P)` as
`k → ∞`. -/
theorem tendsto_iterate_sassenfeldIterStep (A : Matrix n n K) {P : Matrix n n K} (hP : P.IsHMatrix)
    (s₀ : n → ℝ) :
    Tendsto (fun k : ℕ ↦ (sassenfeldIterStep A P)^[k] s₀) atTop (nhds (sassenfeldVec A P)) := by
  have hpow0 : Tendsto (fun k : ℕ ↦ P.jacobiIter.entrywiseAbs ^ k) atTop (nhds 0) :=
    hP.hasSum_pow_entrywiseAbs_jacobiIter.summable.tendsto_atTop_zero
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ (s₀ - sassenfeldVec A P)) := by
    refine continuous_pi fun i ↦ ?_
    simp only [mulVec, dotProduct]
    fun_prop
  have hdiff0 : Tendsto (fun k : ℕ ↦ (sassenfeldIterStep A P)^[k] s₀ - sassenfeldVec A P)
      atTop (nhds 0) := by
    simp_rw [iterate_sassenfeldIterStep_sub_sassenfeldVec A hP s₀]
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hpow0
  exact tendsto_sub_nhds_zero_iff.mp hdiff0

/-- **Proposition (, index convergence)**: for any H-matrix `P` and any initial
vector `s₀ : n → ℝ`, `‖s^{(k)}‖_∞ → μ(A, P)` as `k → ∞`. -/
theorem tendsto_norm_iterate_sassenfeldIterStep (A : Matrix n n K) {P : Matrix n n K}
    (hP : P.IsHMatrix) (s₀ : n → ℝ) :
    Tendsto (fun k : ℕ ↦ ‖(sassenfeldIterStep A P)^[k] s₀‖) atTop (nhds (sassenfeldIndex A P)) := by
  rw [sassenfeldIndex_def]
  exact (tendsto_iterate_sassenfeldIterStep A hP s₀).norm

end IterativeEstimation

end Papers.arxiv_2201_05628
