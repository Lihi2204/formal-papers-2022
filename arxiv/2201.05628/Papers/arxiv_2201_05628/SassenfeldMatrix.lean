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

public import Papers.arxiv_2201_05628.SassenfeldIndex
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

/-!
# Sassenfeld Matrices, Equivalence with H-Matrices, and Iterative Solvers

Formalization of Section 4 of Thomas P. Wihler, *A note on the Sassenfeld
criterion and its relation to H-matrices* (`arXiv:2201.05628`), proved under standard Lean
axioms:

1. **Sassenfeld matrices**: `IsSassenfeldMatrix`, nonsingularity
   (`IsSassenfeldMatrix.isUnit`, Remark after ), and the preconditioned
   $\ell_\infty$-condition-number bound `linftyCondNumber_inv_mul_le` (Proposition, Condition number
   bound: $\kappa_\infty(\mat P^{-1} \mat A) \le (1 + \mu(\mat A, \mat P)) /
   (1 - \mu(\mat A, \mat P))$).
2. **Characterization $\mathcal{S}_m = \mathcal{H}_m$**:
   `IsHMatrix.isSassenfeldMatrix`, `IsSassenfeldMatrix.isHMatrix`,
   `isHMatrix_iff_isSassenfeldMatrix`, and `setOf_isHMatrix_eq_setOf_isSassenfeldMatrix`.
3. **Application to stationary splitting solvers**: *a priori* geometric error decay
   `norm_inv_mulVec_sub_iterate_splittingStep_le` and convergence
   `tendsto_iterate_splittingStep_of_sassenfeldIndex_lt_one` (Proposition, Iterative solvers).
4. **Intended-domain non-vacuity witnesses**: `exists_isSassenfeldMatrix_not_diagDominant_fin_two`
   and `exists_not_isSassenfeldMatrix_fin_two`.

## Main declarations

- `Papers.arxiv_2201_05628.IsSassenfeldMatrix`,
  `Papers.arxiv_2201_05628.IsSassenfeldMatrix.isUnit`,
  `Papers.arxiv_2201_05628.linftyCondNumber_inv_mul_le`.
- `Papers.arxiv_2201_05628.IsHMatrix.isSassenfeldMatrix`,
  `Papers.arxiv_2201_05628.IsSassenfeldMatrix.isHMatrix`,
  `Papers.arxiv_2201_05628.isHMatrix_iff_isSassenfeldMatrix`,
  `Papers.arxiv_2201_05628.setOf_isHMatrix_eq_setOf_isSassenfeldMatrix`.
- `Papers.arxiv_2201_05628.norm_inv_mulVec_sub_iterate_splittingStep_le`,
  `Papers.arxiv_2201_05628.tendsto_iterate_splittingStep_of_sassenfeldIndex_lt_one`.
- `Papers.arxiv_2201_05628.exists_isSassenfeldMatrix_not_diagDominant_fin_two`,
  `Papers.arxiv_2201_05628.exists_not_isSassenfeldMatrix_fin_two`.

## Source correspondence

Corresponds to `paper1.tex`, Section :
* Definition : `IsSassenfeldMatrix`, `isSassenfeldMatrix_def`,
  `isSassenfeldMatrix_iff`.
* Remark (nonsingularity for `\tau = 0`): `IsSassenfeldMatrix.isUnit`.
* Proposition (Condition number bound): `linftyCondNumber_inv_mul_le`.
* Theorem : `IsHMatrix.isSassenfeldMatrix`, `IsSassenfeldMatrix.isHMatrix`,
  `isHMatrix_iff_isSassenfeldMatrix`, `setOf_isHMatrix_eq_setOf_isSassenfeldMatrix`.
* Proposition (Iterative solvers): `norm_inv_mulVec_sub_iterate_splittingStep_le`,
  `tendsto_iterate_splittingStep_of_sassenfeldIndex_lt_one`.
-/

public section

open Filter Matrix
open scoped Matrix.Norms.Operator NNReal Topology

namespace Papers.arxiv_2201_05628

section SassenfeldMatrices

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Definition**: a square matrix `A : Matrix n n K` is a *Sassenfeld matrix*
if there exists an H-matrix preconditioner `P : Matrix n n K` such that `sassenfeldIndex A P < 1`.
-/
def IsSassenfeldMatrix (A : Matrix n n K) : Prop :=
  ∃ P : Matrix n n K, P.IsHMatrix ∧ sassenfeldIndex A P < 1

/-- Definitional expansion of `IsSassenfeldMatrix`. -/
theorem isSassenfeldMatrix_def (A : Matrix n n K) :
    IsSassenfeldMatrix A ↔ ∃ P : Matrix n n K, P.IsHMatrix ∧ sassenfeldIndex A P < 1 := by
  rfl

/-- Simplification characterization of `IsSassenfeldMatrix`. -/
@[simp]
theorem isSassenfeldMatrix_iff {A : Matrix n n K} :
    IsSassenfeldMatrix A ↔ ∃ P : Matrix n n K, P.IsHMatrix ∧ sassenfeldIndex A P < 1 := by
  rfl

/-- **Remark (nonsingularity of Sassenfeld matrices)**: every Sassenfeld matrix is nonsingular
(`IsUnit A`), obtained from `isUnit_add_smul_of_sassenfeldIndex_lt` with `τ = 0`. -/
theorem IsSassenfeldMatrix.isUnit {A : Matrix n n K} (hA : IsSassenfeldMatrix A) : IsUnit A := by
  obtain ⟨P, hP, hμ⟩ := isSassenfeldMatrix_iff.mp hA
  have h0 : sassenfeldIndex A P < ‖(0 : K) + 1‖ := by simpa using hμ
  simpa using isUnit_add_smul_of_sassenfeldIndex_lt A hP h0

/-- **Proposition (Condition number bound)**: for an H-matrix preconditioner `P` with
`sassenfeldIndex A P < 1` over a complete normed field, the `ℓ_∞` condition number of `P⁻¹ * A`
satisfies `(P⁻¹ * A).linftyCondNumber ≤ (1 + sassenfeldIndex A P) / (1 - sassenfeldIndex A P)`. -/
theorem linftyCondNumber_inv_mul_le {A P : Matrix n n K} [CompleteSpace K]
    (hP : P.IsHMatrix) (hμ : sassenfeldIndex A P < 1) :
    (P⁻¹ * A).linftyCondNumber ≤ (1 + sassenfeldIndex A P) / (1 - sassenfeldIndex A P) := by
  rcases isEmpty_or_nonempty n with hEmpty | hNonempty
  · have hC0 : P⁻¹ * A = 0 := Subsingleton.elim _ _
    rw [hC0, Matrix.linftyCondNumber_zero]
    exact div_nonneg (by linarith [sassenfeldIndex_nonneg A P]) (sub_pos.mpr hμ).le
  · set C : Matrix n n K := P⁻¹ * A
    set E : Matrix n n K := -((1 : Matrix n n K) - C)
    have hCE : (1 : Matrix n n K) + E = C := by simp [E]
    have hE_le : ‖E‖ ≤ sassenfeldIndex A P := by
      rw [norm_neg]
      exact linfty_opNorm_one_sub_inv_mul_le A hP
    have hC_le : ‖C‖ ≤ 1 + sassenfeldIndex A P := by
      calc ‖C‖ = ‖(1 : Matrix n n K) + E‖ := by rw [hCE]
        _ ≤ ‖(1 : Matrix n n K)‖ + ‖E‖ := norm_add_le _ _
        _ ≤ 1 + sassenfeldIndex A P := by rw [norm_one]; linarith
    have h1inv_norm : ‖(1 : Matrix n n K)⁻¹‖ = 1 := by rw [inv_one, norm_one]
    have hAE : ‖(1 : Matrix n n K)⁻¹‖ * ‖E‖ < 1 := by
      rw [h1inv_norm, one_mul]
      exact hE_le.trans_lt hμ
    have hCinv_le : ‖C⁻¹‖ ≤ 1 / (1 - sassenfeldIndex A P) := by
      have hpert := (Matrix.isUnit_add_and_linfty_opNorm_inv_le
        (isUnit_one : IsUnit (1 : Matrix n n K)) hAE).2
      rw [hCE, h1inv_norm, one_mul] at hpert
      exact hpert.trans (one_div_le_one_div_of_le (sub_pos.mpr hμ) (by linarith))
    rw [Matrix.linftyCondNumber_def]
    calc ‖C‖ * ‖C⁻¹‖
        ≤ (1 + sassenfeldIndex A P) * (1 / (1 - sassenfeldIndex A P)) :=
          mul_le_mul hC_le hCinv_le (norm_nonneg _) (by linarith [sassenfeldIndex_nonneg A P])
      _ = (1 + sassenfeldIndex A P) / (1 - sassenfeldIndex A P) := by ring

end SassenfeldMatrices

section HMatrixEquivalence

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Theorem (, forward direction)**: every H-matrix is a Sassenfeld matrix
(taking `P = A`, for which `sassenfeldIndex A A = 0 < 1`). -/
theorem IsHMatrix.isSassenfeldMatrix {A : Matrix n n K} (hA : A.IsHMatrix) :
    IsSassenfeldMatrix A :=
  isSassenfeldMatrix_iff.mpr ⟨A, hA, by simp [sassenfeldIndex_self]⟩

/-- **Theorem (, converse direction)**: every Sassenfeld matrix is an H-matrix,
following Wihler's generalized diagonal-dominance perturbation argument. -/
theorem IsSassenfeldMatrix.isHMatrix {A : Matrix n n K} (hA : IsSassenfeldMatrix A) :
    A.IsHMatrix := by
  obtain ⟨P, hP, hμ⟩ := isSassenfeldMatrix_iff.mp hA
  set s : n → ℝ := sassenfeldVec A P
  have hs_nn : ∀ i : n, 0 ≤ s i := sassenfeldVec_nonneg A hP
  have hs_lt : ∀ i : n, s i < 1 := fun i ↦
    (sassenfeldVec_apply_le_sassenfeldIndex A P i).trans_lt hμ
  have h1s_pos : ∀ i : n, 0 < 1 - s i := fun i ↦ sub_pos.mpr (hs_lt i)
  let δtilde : n → ℝ := fun i ↦ ∑ j : n, (1 - s j) * ‖A i j - P i j‖
  have hδ_nn : ∀ i : n, 0 ≤ δtilde i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (h1s_pos j).le (norm_nonneg _)
  have h_auxs : ∀ i : n, ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * s j ≤ ‖A i i‖ * s i - δtilde i := by
    intro i
    have hcomp := comparisonMatrix_mulVec_sassenfeldVec_apply A hP i
    have hsplit_rhs : ∑ j : n, ‖A i j - P i j‖ =
        ‖A i i - P i i‖ + ∑ j ∈ Finset.univ.erase i, ‖A i j - P i j‖ :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ ‖A i j - P i j‖) (Finset.mem_univ i)).symm
    have hsplit_δ : δtilde i =
        (1 - s i) * ‖A i i - P i i‖ + ∑ j ∈ Finset.univ.erase i, (1 - s j) * ‖A i j - P i j‖ :=
      (Finset.add_sum_erase Finset.univ
        (fun j ↦ (1 - s j) * ‖A i j - P i j‖) (Finset.mem_univ i)).symm
    have hid : δtilde i + ∑ j ∈ Finset.univ.erase i, (‖P i j‖ + ‖A i j - P i j‖) * s j =
        (‖P i i‖ - ‖A i i - P i i‖) * s i := by
      have hsum_combine :
          (∑ j ∈ Finset.univ.erase i, (1 - s j) * ‖A i j - P i j‖) +
            ∑ j ∈ Finset.univ.erase i, (‖P i j‖ + ‖A i j - P i j‖) * s j =
          (∑ j ∈ Finset.univ.erase i, ‖A i j - P i j‖) +
            ∑ j ∈ Finset.univ.erase i, ‖P i j‖ * s j := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [hcomp, hsplit_rhs, hsplit_δ, hsum_combine]
    have htri_lhs : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * s j ≤
        ∑ j ∈ Finset.univ.erase i, (‖P i j‖ + ‖A i j - P i j‖) * s j := by
      refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hs_nn j)
      simpa [add_sub_cancel] using norm_add_le (P i j) (A i j - P i j)
    have htri_rhs : (‖P i i‖ - ‖A i i - P i i‖) * s i ≤ ‖A i i‖ * s i := by
      refine mul_le_mul_of_nonneg_right ?_ (hs_nn i)
      have hPii : ‖P i i‖ ≤ ‖A i i‖ + ‖A i i - P i i‖ := by
        simpa [sub_sub_self] using norm_sub_le (A i i) (A i i - P i i)
      linarith
    linarith
  obtain ⟨u, hu_pos, hu_dom⟩ := (Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom P).mp hP
  let r : n → ℝ := fun i ↦
    u i * (‖P i i‖ - ‖A i i‖) + ∑ j ∈ Finset.univ.erase i, (‖A i j‖ - ‖P i j‖) * u j
  let I : Finset n := Finset.univ.filter fun i ↦ 0 < δtilde i
  let α : ℝ := if hI : I.Nonempty then I.sup' hI fun i ↦ max 0 (r i / δtilde i) else 0
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    split_ifs with hI
    · obtain ⟨i₀, hi₀⟩ := hI
      exact (le_max_left 0 (r i₀ / δtilde i₀)).trans
        (Finset.le_sup' (fun i ↦ max 0 (r i / δtilde i)) hi₀)
    · exact le_rfl
  have hα_bound : ∀ i : n, 0 < δtilde i → r i ≤ α * δtilde i := by
    intro i hδi
    have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hδi⟩
    have hI : I.Nonempty := ⟨i, hiI⟩
    have hdiv : r i / δtilde i ≤ α := by
      dsimp only [α]
      split_ifs
      exact (le_max_right 0 (r i / δtilde i)).trans
        (Finset.le_sup' (fun j ↦ max 0 (r j / δtilde j)) hiI)
    exact (div_le_iff₀ hδi).mp hdiv
  let ϑ : n → ℝ := fun i ↦ α * s i + u i
  have hϑ_pos : ∀ i : n, 0 < ϑ i := fun i ↦
    add_pos_of_nonneg_of_pos (mul_nonneg hα_nn (hs_nn i)) (hu_pos i)
  refine (Matrix.isHMatrix_iff_exists_pos_generalizedRowDiagDom A).mpr ⟨ϑ, hϑ_pos, fun i ↦ ?_⟩
  have hexp : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ϑ j =
      α * (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * s j) +
        (∑ j ∈ Finset.univ.erase i, ‖P i j‖ * u j) +
        ∑ j ∈ Finset.univ.erase i, (‖A i j‖ - ‖P i j‖) * u j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [ϑ]; ring
  have hstrict_sz : ∑ j ∈ Finset.univ.erase i, ‖A i j‖ * ϑ j <
      ‖A i i‖ * ϑ i - α * δtilde i + r i := by
    have h1 : α * (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * s j) ≤
        α * (‖A i i‖ * s i - δtilde i) :=
      mul_le_mul_of_nonneg_left (h_auxs i) hα_nn
    have h2 : ∑ j ∈ Finset.univ.erase i, ‖P i j‖ * u j < ‖P i i‖ * u i := hu_dom i
    dsimp only [ϑ, r]
    linarith
  rcases eq_or_lt_of_le (hδ_nn i) with hδ0 | hδ_pos
  · have hterms : ∀ j ∈ (Finset.univ : Finset n), (1 - s j) * ‖A i j - P i j‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (h1s_pos j).le (norm_nonneg _)).mp hδ0.symm
    have hrow_eq : ∀ j : n, A i j = P i j := fun j ↦ by
      have hj0 := hterms j (Finset.mem_univ j)
      have hnorm0 : ‖A i j - P i j‖ = 0 :=
        (mul_eq_zero.mp hj0).resolve_left (h1s_pos j).ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hr0 : r i = 0 := by
      dsimp only [r]
      simp [hrow_eq]
    rw [← hδ0, mul_zero, sub_zero, hr0, add_zero] at hstrict_sz
    exact hstrict_sz
  · have hαi := hα_bound i hδ_pos
    linarith

/-- **Theorem (, equivalence form)**: a square matrix over a normed field is an
H-matrix if and only if it is a Sassenfeld matrix. -/
theorem isHMatrix_iff_isSassenfeldMatrix (A : Matrix n n K) :
    A.IsHMatrix ↔ IsSassenfeldMatrix A :=
  ⟨IsHMatrix.isSassenfeldMatrix, IsSassenfeldMatrix.isHMatrix⟩

/-- **Theorem (, set-equality form $\mathcal{H}_m = \mathcal{S}_m$)**: for
every `m : ℕ`, the set of `m × m` H-matrices equals the set of `m × m` Sassenfeld matrices. -/
theorem setOf_isHMatrix_eq_setOf_isSassenfeldMatrix (m : ℕ) :
    {A : Matrix (Fin m) (Fin m) K | A.IsHMatrix} =
      {A : Matrix (Fin m) (Fin m) K | IsSassenfeldMatrix A} :=
  Set.ext fun A ↦ isHMatrix_iff_isSassenfeldMatrix A

end HMatrixEquivalence

section IterativeSolvers

variable {n K : Type*} [Fintype n] [DecidableEq n] [NormedField K]

/-- **Proposition (Iterative solvers, *a priori* error bound)**: if `P` is an H-matrix with
`sassenfeldIndex A P < 1`, then for any right-hand side `b`, initial vector `x₀`, and `k : ℕ`,
the stationary splitting iterates satisfy
`‖A⁻¹ *ᵥ b - (Matrix.splittingStep P (P - A) b)^[k] x₀‖ ≤ sassenfeldIndex A P ^ k *
‖A⁻¹ *ᵥ b - x₀‖`. -/
theorem norm_inv_mulVec_sub_iterate_splittingStep_le {A P : Matrix n n K}
    (hP : P.IsHMatrix) (hμ : sassenfeldIndex A P < 1) (b x₀ : n → K) (k : ℕ) :
    ‖A⁻¹ *ᵥ b - (Matrix.splittingStep P (P - A) b)^[k] x₀‖ ≤
      sassenfeldIndex A P ^ k * ‖A⁻¹ *ᵥ b - x₀‖ := by
  have hsplit : A.IsMatrixSplitting P (P - A) :=
    Matrix.isMatrixSplitting_iff.mpr ⟨hP.isUnit, (sub_sub_cancel P A).symm⟩
  have hSA : IsSassenfeldMatrix A := isSassenfeldMatrix_iff.mpr ⟨P, hP, hμ⟩
  have hA_unit : IsUnit A := hSA.isUnit
  have herr : A⁻¹ *ᵥ b - (Matrix.splittingStep P (P - A) b)^[k] x₀ =
      (Matrix.splittingIterMatrix P (P - A)) ^ k *ᵥ (A⁻¹ *ᵥ b - x₀) := by
    have hrec := Matrix.splittingStep_iterate_sub_inv_mulVec hsplit hA_unit b x₀ k
    have hneg := congrArg Neg.neg hrec
    simpa [neg_sub, ← mulVec_neg] using hneg
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hT_eq : Matrix.splittingIterMatrix P (P - A) = (1 : Matrix n n K) - P⁻¹ * A := by
    rw [Matrix.splittingIterMatrix_def, Matrix.mul_sub, Matrix.nonsing_inv_mul P hdetP]
  have hT_norm : ‖Matrix.splittingIterMatrix P (P - A)‖ ≤ sassenfeldIndex A P := by
    rw [hT_eq]
    exact linfty_opNorm_one_sub_inv_mul_le A hP
  rw [herr]
  clear herr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
    calc ‖Matrix.splittingIterMatrix P (P - A) *ᵥ
            ((Matrix.splittingIterMatrix P (P - A)) ^ k *ᵥ (A⁻¹ *ᵥ b - x₀))‖
        ≤ ‖Matrix.splittingIterMatrix P (P - A)‖ *
            ‖(Matrix.splittingIterMatrix P (P - A)) ^ k *ᵥ (A⁻¹ *ᵥ b - x₀)‖ :=
          linfty_opNorm_mulVec _ _
      _ ≤ sassenfeldIndex A P * (sassenfeldIndex A P ^ k * ‖A⁻¹ *ᵥ b - x₀‖) :=
          mul_le_mul hT_norm ih (norm_nonneg _) (sassenfeldIndex_nonneg A P)

/-- **Proposition (Iterative solvers, convergence)**: if `P` is an H-matrix with
`sassenfeldIndex A P < 1`, then for any `b` and `x₀`, the stationary splitting iterates
`(Matrix.splittingStep P (P - A) b)^[k] x₀` converge to the unique solution `A⁻¹ *ᵥ b`. -/
theorem tendsto_iterate_splittingStep_of_sassenfeldIndex_lt_one {A P : Matrix n n K}
    (hP : P.IsHMatrix) (hμ : sassenfeldIndex A P < 1) (b x₀ : n → K) :
    Tendsto (fun k : ℕ ↦ (Matrix.splittingStep P (P - A) b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero_rhs : Tendsto (fun k : ℕ ↦ sassenfeldIndex A P ^ k * ‖A⁻¹ *ᵥ b - x₀‖)
      atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sassenfeldIndex_nonneg A P) hμ).mul_const
      ‖A⁻¹ *ᵥ b - x₀‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_rhs
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [norm_sub_rev]
  exact norm_inv_mulVec_sub_iterate_splittingStep_le hP hμ b x₀ k

end IterativeSolvers

section NonVacuityWitnesses

/-- **Intended-domain positive witness on `Fin 2`**: `A = ![![2, 3], ![-1, 2]]` over `ℂ` is a
Sassenfeld matrix that is neither row nor column diagonally dominant. -/
theorem exists_isSassenfeldMatrix_not_diagDominant_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      IsSassenfeldMatrix A ∧ ¬ A.IsRowDiagDominant ∧ ¬ A.IsColDiagDominant := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), 3], ![-1, 2]]
  have hH : A.IsHMatrix := by
    rw [Matrix.isHMatrix_finTwo_iff]
    norm_num [A]
  have hnotRow : ¬ A.IsRowDiagDominant := fun h ↦ by
    have h0 := h 0
    rw [Matrix.offDiagRowSum_def,
      show (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} by decide,
      Finset.sum_singleton] at h0
    norm_num [A] at h0
  have hnotCol : ¬ A.IsColDiagDominant := fun h ↦ by
    have h1 := h 1
    rw [Matrix.offDiagColSum_def,
      show (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} by decide,
      Finset.sum_singleton] at h1
    norm_num [A] at h1
  exact ⟨A, IsHMatrix.isSassenfeldMatrix hH, hnotRow, hnotCol⟩

/-- **Intended-domain negative witness on `Fin 2`**: `A = ![![1, 2], ![2, 1]]` over `ℂ` is
nonsingular (`IsUnit A`) yet is not a Sassenfeld matrix. -/
theorem exists_not_isSassenfeldMatrix_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A ∧ ¬ IsSassenfeldMatrix A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(1 : ℂ), 2], ![2, 1]]
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  have hnotH : ¬ A.IsHMatrix := by
    rw [Matrix.isHMatrix_finTwo_iff]
    norm_num [A]
  exact ⟨A, A.isUnit_iff_isUnit_det.mpr hdet.isUnit,
    fun hS ↦ hnotH (IsSassenfeldMatrix.isHMatrix hS)⟩

end NonVacuityWitnesses

end Papers.arxiv_2201_05628
