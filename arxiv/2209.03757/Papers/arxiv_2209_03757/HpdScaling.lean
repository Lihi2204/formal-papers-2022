/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Frommer, Daniel B. Szyld, "On the
   Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
   Systems of Equations", arXiv:2209.03757, https://arxiv.org/abs/2209.03757, DOI:
   https://doi.org/10.1007/s11075-022-01431-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03757.HpdRelaxation

/-!
# Uniform Rate Comparison and Symmetric Diagonal Scaling for HPD Relaxation

Formalization of the Section 2 remarks (, lines 507–539) of Frommer and Szyld,
*On the Convergence of Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear
Systems of Equations* (`arXiv:2209.03757`):

1. **Uniform vs. optimal convergence rates**: exact expressions for uniform randomized
   Gauss–Seidel (`Papers.arxiv_2209_03757.hpdRGSAlpha_uniform`) and unweighted
   Gauss–Southwell (`Papers.arxiv_2209_03757.hpdGSWAlpha_one`), characterization of equality with
   `hpdOptAlpha` iff all diagonal entries are equal
   (`Papers.arxiv_2209_03757.hpdRGSAlpha_uniform_eq_hpdOptAlpha_iff`), strict gap when diagonal
   entries vary, and standard unweighted greedy convergence
   (`Papers.arxiv_2209_03757.energyNorm_sq_standardGreedy_le_hpd`).
2. **Symmetric diagonal scaling**: properties of $G = D^{-1/2} A D^{-1/2}$, system equivalence
   under $x = D^{-1/2} y$, energy-norm invariance, residual and relaxation-step intertwining,
   optimal-rate convergence of unweighted greedy on the scaled system
   (`Papers.arxiv_2209_03757.diagScaled_greedy_energyNorm_sq_le`), counterexample witness
   for the change-of-variables typo
   (`Papers.arxiv_2209_03757.exists_diagScaled_change_of_variables_typo_counterexample`), and a
   non-diagonal `Fin 2` HPD witness
   (`Papers.arxiv_2209_03757.exists_hpdRelaxation_nonDiag_fin_two_witness`).

## Main declarations

* `Papers.arxiv_2209_03757.hpdRGSAlpha_uniform`,
  `Papers.arxiv_2209_03757.hpdGSWAlpha_one_eq_hpdRGSAlpha_uniform`,
  `Papers.arxiv_2209_03757.hpdGSWAlpha_one`,
  `Papers.arxiv_2209_03757.hpdRGSAlpha_uniform_le_hpdOptAlpha`,
  `Papers.arxiv_2209_03757.hpdGSWAlpha_one_le_hpdOptAlpha`,
  `Papers.arxiv_2209_03757.hpdRGSAlpha_uniform_eq_hpdOptAlpha_iff`,
  `Papers.arxiv_2209_03757.hpdRGSAlpha_uniform_lt_hpdOptAlpha`,
  `Papers.arxiv_2209_03757.hpdGSWAlpha_one_lt_hpdOptAlpha`,
  `Papers.arxiv_2209_03757.energyNorm_sq_standardGreedy_le_hpd`.
* `Papers.arxiv_2209_03757.isHermitian_diagSqrt`,
  `Papers.arxiv_2209_03757.isHermitian_diagInvSqrt`,
  `Papers.arxiv_2209_03757.diagSqrt_mul_diagInvSqrt`,
  `Papers.arxiv_2209_03757.diagInvSqrt_mul_diagSqrt`,
  `Papers.arxiv_2209_03757.isUnit_diagInvSqrt`, `Papers.arxiv_2209_03757.isUnit_diagSqrt`,
  `Papers.arxiv_2209_03757.diagInvSqrt_inv`, `Papers.arxiv_2209_03757.diagSqrt_inv`,
  `Papers.arxiv_2209_03757.posDef_diagScaled`,
  `Papers.arxiv_2209_03757.diagScaled_apply_self`,
  `Papers.arxiv_2209_03757.diagPart_diagScaled`,
  `Papers.arxiv_2209_03757.diagScaled_mulVec_eq_iff`,
  `Papers.arxiv_2209_03757.diagScaled_mulVec_diagSqrt_eq_iff`,
  `Papers.arxiv_2209_03757.diagScaled_energyNorm_eq`,
  `Papers.arxiv_2209_03757.diagScaled_energyNorm_sub_eq`,
  `Papers.arxiv_2209_03757.diagScaled_energyNorm_diagSqrt_eq`,
  `Papers.arxiv_2209_03757.vecResidual_diagScaled`,
  `Papers.arxiv_2209_03757.isStandardResidualGreedy_diagScaled_iff`,
  `Papers.arxiv_2209_03757.diagInvSqrt_mulVec_relaxStep_diagScaled`,
  `Papers.arxiv_2209_03757.isRelaxSeq_diagScaled_iff`,
  `Papers.arxiv_2209_03757.diagScaled_greedy_energyNorm_sq_le`,
  `Papers.arxiv_2209_03757.exists_diagScaled_change_of_variables_typo_counterexample`,
  `Papers.arxiv_2209_03757.exists_hpdRelaxation_nonDiag_fin_two_witness`.

## Formalization notes

* For the symmetric diagonal scaling $G = D^{-1/2} A D^{-1/2}$ with scaled right-hand side
  $D^{-1/2} b$, `randomized_greedy_rev.tex` (`lines 531–538`, `arXiv:2209.03757`) writes the
  change of variables as $x = D^{1/2} y$ and $\|y^k - y^*\|_G = \|D^{1/2} y^k - D^{1/2} y^*\|_A
  = \|x^k - x^*\|_A$ rather than $x = D^{-1/2} y$ (equivalently $y = D^{1/2} x$) and
  $\|y^k - y^*\|_G = \|D^{-1/2} y^k - D^{-1/2} y^*\|_A = \|x^k - x^*\|_A$. Verified by
  `Papers.arxiv_2209_03757.exists_diagScaled_change_of_variables_typo_counterexample` and
  repaired by `Papers.arxiv_2209_03757.diagScaled_mulVec_eq_iff`,
  `Papers.arxiv_2209_03757.diagScaled_energyNorm_eq`,
  `Papers.arxiv_2209_03757.diagScaled_energyNorm_sub_eq`, and
  `Papers.arxiv_2209_03757.isRelaxSeq_diagScaled_iff`.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Uniform vs. optimal rates for HPD relaxation -/

section UniformComparison

variable {ι 𝕜 : Type*} [Fintype ι] [Nonempty ι] [RCLike 𝕜]

private lemma inf_div_diag_const_eq (A : Matrix ι ι 𝕜) (hA : A.PosDef) (c : ℝ) (hc : 0 < c) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ c / RCLike.re (A i i)) =
      c / Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i)) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ RCLike.re (A i i))
  refine le_antisymm ?_ ?_
  · rw [hi₀]
    exact Finset.inf'_le _ (Finset.mem_univ i₀)
  · exact Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      div_le_div_of_nonneg_left hc.le (posDef_re_diag_pos hA j)
        (Finset.le_sup' (fun i ↦ RCLike.re (A i i)) (Finset.mem_univ j))

variable [DecidableEq ι]

/-- **Uniform randomized Gauss–Seidel rate**: for `p i = (Fintype.card ι : ℝ)⁻¹`,
`α^rGS = ω * (2 - ω) * λ_min(A) / (n * max_i RCLike.re (A i i))`. -/
theorem hpdRGSAlpha_uniform {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ) :
    hpdRGSAlpha A hA ω (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) =
      ω * (2 - ω) * hA.isHermitian.minEigenvalue /
        ((Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ RCLike.re (A i i))) := by
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hpdRGSAlpha_def, inf_div_diag_const_eq A hA _ (inv_pos.mpr hn), inv_eq_one_div, div_div]
  ring

/-- **Equality of uniform randomized and unweighted Gauss–Southwell rates**:
`hpdGSWAlpha A hA ω (fun _ ↦ 1) = hpdRGSAlpha A hA ω (fun _ ↦ (Fintype.card ι : ℝ)⁻¹)`. -/
theorem hpdGSWAlpha_one_eq_hpdRGSAlpha_uniform {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ) :
    hpdGSWAlpha A hA ω (fun _ ↦ 1) = hpdRGSAlpha A hA ω (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  have hprob : hpdGSWProb (ι := ι) (fun _ ↦ 1) = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := by
    ext i
    simp
  rw [hpdGSWAlpha_eq_hpdRGSAlpha, hprob]

/-- **Unweighted Gauss–Southwell rate**: for `β i = 1`,
`α^GSW = ω * (2 - ω) * λ_min(A) / (n * max_i RCLike.re (A i i))`. -/
theorem hpdGSWAlpha_one {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ) :
    hpdGSWAlpha A hA ω (fun _ ↦ 1) =
      ω * (2 - ω) * hA.isHermitian.minEigenvalue /
        ((Fintype.card ι : ℝ) * Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ RCLike.re (A i i))) := by
  rw [hpdGSWAlpha_one_eq_hpdRGSAlpha_uniform, hpdRGSAlpha_uniform]

/-- For `ω ∈ [0, 2]`, the uniform randomized Gauss–Seidel rate is at most `hpdOptAlpha`. -/
theorem hpdRGSAlpha_uniform_le_hpdOptAlpha {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) :
    hpdRGSAlpha A hA ω (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) ≤ hpdOptAlpha A hA ω := by
  refine hpdRGSAlpha_le_hpdOptAlpha hA hω ?_
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hn]

/-- For `ω ∈ [0, 2]`, the unweighted Gauss–Southwell rate is at most `hpdOptAlpha`. -/
theorem hpdGSWAlpha_one_le_hpdOptAlpha {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) :
    hpdGSWAlpha A hA ω (fun _ ↦ 1) ≤ hpdOptAlpha A hA ω := by
  rw [hpdGSWAlpha_one_eq_hpdRGSAlpha_uniform]
  exact hpdRGSAlpha_uniform_le_hpdOptAlpha hA hω

/-- **Characterization of equality between uniform and optimal rates**: for `ω ∈ (0, 2)`,
`hpdRGSAlpha A hA ω (fun _ ↦ n⁻¹) = hpdOptAlpha A hA ω` if and only if all diagonal entries of
`A` are equal. -/
theorem hpdRGSAlpha_uniform_eq_hpdOptAlpha_iff {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) :
    hpdRGSAlpha A hA ω (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) = hpdOptAlpha A hA ω ↔
      ∀ i j : ι, A i i = A j j := by
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ RCLike.re (A i i))
  have hS_pos : 0 < S := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (posDef_re_diag_pos hA i₀).trans_le (Finset.le_sup' (fun i ↦ RCLike.re (A i i))
      (Finset.mem_univ i₀))
  have hn_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc_pos : 0 < ω * (2 - ω) * hA.isHermitian.minEigenvalue :=
    mul_pos (mul_pos hω.1 (sub_pos.mpr hω.2)) hA.minEigenvalue_pos
  rw [hpdRGSAlpha_uniform, hpdOptAlpha_def]
  have hdiv_eq :
      ω * (2 - ω) * hA.isHermitian.minEigenvalue / ((Fintype.card ι : ℝ) * S) =
        ω * (2 - ω) * hA.isHermitian.minEigenvalue / RCLike.re A.trace ↔
      (Fintype.card ι : ℝ) * S = RCLike.re A.trace := by
    constructor
    · intro h
      have hmul := congr_arg (· * ((Fintype.card ι : ℝ) * S) * RCLike.re A.trace) h
      have hnS : (Fintype.card ι : ℝ) * S ≠ 0 := (mul_pos hn_pos hS_pos).ne'
      have htr : RCLike.re A.trace ≠ 0 := (posDef_re_trace_pos hA).ne'
      field_simp [hnS, htr] at hmul
      have hmul' : (ω * (2 - ω) * hA.isHermitian.minEigenvalue) * RCLike.re A.trace =
          (ω * (2 - ω) * hA.isHermitian.minEigenvalue) * ((Fintype.card ι : ℝ) * S) := by
        linarith
      exact mul_left_cancel₀ hc_pos.ne' hmul'.symm
    · intro h; rw [h]
  rw [hdiv_eq]
  have hsum_diff : (Fintype.card ι : ℝ) * S - RCLike.re A.trace =
      ∑ i : ι, (S - RCLike.re (A i i)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, trace, map_sum]
    simp only [diag_apply]
  have hdiff_nonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ S - RCLike.re (A i i) :=
    fun i _ ↦ sub_nonneg.mpr (Finset.le_sup' (fun j ↦ RCLike.re (A j j)) (Finset.mem_univ i))
  constructor
  · intro h i j
    have hz : ∑ k : ι, (S - RCLike.re (A k k)) = 0 := by rw [← hsum_diff, h, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg).mp hz
    have hi : RCLike.re (A i i) = S := sub_eq_zero.mp (hall i (Finset.mem_univ i)) |>.symm
    have hj : RCLike.re (A j j) = S := sub_eq_zero.mp (hall j (Finset.mem_univ j)) |>.symm
    rw [← hA.isHermitian.coe_re_apply_self i, ← hA.isHermitian.coe_re_apply_self j, hi, hj]
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hconst : ∀ i, RCLike.re (A i i) = RCLike.re (A i₀ i₀) :=
      fun i ↦ congr_arg RCLike.re (hall i i₀)
    have hS_eq : S = RCLike.re (A i₀ i₀) := by
      refine le_antisymm ?_ ?_
      · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ (hconst i).le
      · exact Finset.le_sup' (fun i ↦ RCLike.re (A i i)) (Finset.mem_univ i₀)
    have htr_eq : RCLike.re A.trace = (Fintype.card ι : ℝ) * RCLike.re (A i₀ i₀) := by
      rw [trace, map_sum]
      simp [hconst]
    rw [hS_eq, htr_eq]

/-- **Strict gap when diagonal entries vary**: for `ω ∈ (0, 2)`, if `∃ i j, A i i ≠ A j j`,
then the uniform randomized Gauss–Seidel rate is strictly smaller than `hpdOptAlpha`. -/
theorem hpdRGSAlpha_uniform_lt_hpdOptAlpha {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (hdiag : ∃ i j : ι, A i i ≠ A j j) :
    hpdRGSAlpha A hA ω (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) < hpdOptAlpha A hA ω := by
  refine lt_of_le_of_ne
    (hpdRGSAlpha_uniform_le_hpdOptAlpha hA ⟨hω.1.le, hω.2.le⟩) ?_
  intro hEq
  rcases hdiag with ⟨i, j, hij⟩
  exact hij ((hpdRGSAlpha_uniform_eq_hpdOptAlpha_iff hA hω).mp hEq i j)

/-- **Strict gap for unweighted Gauss–Southwell**: for `ω ∈ (0, 2)`, if `∃ i j, A i i ≠ A j j`,
then the unweighted Gauss–Southwell rate is strictly smaller than `hpdOptAlpha`. -/
theorem hpdGSWAlpha_one_lt_hpdOptAlpha {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) (hdiag : ∃ i j : ι, A i i ≠ A j j) :
    hpdGSWAlpha A hA ω (fun _ ↦ 1) < hpdOptAlpha A hA ω := by
  rw [hpdGSWAlpha_one_eq_hpdRGSAlpha_uniform]
  exact hpdRGSAlpha_uniform_lt_hpdOptAlpha hA hω hdiag

/-- **Standard unweighted Gauss–Southwell convergence bound**: specialization of
`energyNorm_sq_greedy_le_hpd` to `IsStandardResidualGreedy A b idx x`. -/
theorem energyNorm_sq_standardGreedy_le_hpd
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) {idx : ℕ → ι} {x : ℕ → ι → 𝕜}
    (hseq : IsRelaxSeq (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) idx x)
    (hgreedy : IsStandardResidualGreedy A b idx x) (k : ℕ) :
    A.energyNorm (WithLp.toLp 2 (x k - xStar)) ^ 2 ≤
      (1 - hpdGSWAlpha A hA ω (fun _ ↦ 1)) ^ k * A.energyNorm (WithLp.toLp 2 (x 0 - xStar)) ^ 2 :=
  energyNorm_sq_greedy_le_hpd hA hω (fun _ ↦ zero_lt_one) hsol hseq
    (fun m j ↦ by simpa using (isStandardResidualGreedy_def A b idx x).mp hgreedy m j) k

end UniformComparison

/-! ### 2. Symmetric diagonal scaling `G = D^{-1/2} A D^{-1/2}` -/

section DiagonalScaling

section DiagHermitian

variable {ι 𝕜 : Type*} [DecidableEq ι] [RCLike 𝕜]

/-- `diagSqrt A` is Hermitian. -/
theorem isHermitian_diagSqrt (A : Matrix ι ι 𝕜) : (diagSqrt A).IsHermitian := by
  rw [diagSqrt_def, isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

/-- `diagInvSqrt A` is Hermitian. -/
theorem isHermitian_diagInvSqrt (A : Matrix ι ι 𝕜) : (diagInvSqrt A).IsHermitian := by
  rw [diagInvSqrt_def, isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

end DiagHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

private lemma inner_toLp_toEuclideanLin (A : Matrix ι ι 𝕜) (u v : ι → 𝕜) :
    ⟪WithLp.toLp 2 u, A.toEuclideanLin (WithLp.toLp 2 v)⟫_𝕜 = star u ⬝ᵥ (A *ᵥ v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- For `A.PosDef`, `diagSqrt A * diagInvSqrt A = 1`. -/
theorem diagSqrt_mul_diagInvSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    diagSqrt A * diagInvSqrt A = 1 := by
  rw [diagSqrt_def, diagInvSqrt_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i
  have hpos : Real.sqrt (RCLike.re (A i i)) ≠ 0 :=
    (Real.sqrt_pos.mpr (posDef_re_diag_pos hA i)).ne'
  exact_mod_cast mul_inv_cancel₀ hpos

/-- For `A.PosDef`, `diagInvSqrt A * diagSqrt A = 1`. -/
theorem diagInvSqrt_mul_diagSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    diagInvSqrt A * diagSqrt A = 1 := by
  rw [diagSqrt_def, diagInvSqrt_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i
  have hpos : Real.sqrt (RCLike.re (A i i)) ≠ 0 :=
    (Real.sqrt_pos.mpr (posDef_re_diag_pos hA i)).ne'
  exact_mod_cast inv_mul_cancel₀ hpos

/-- For `A.PosDef`, `diagInvSqrt A` is invertible. -/
theorem isUnit_diagInvSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) : IsUnit (diagInvSqrt A) :=
  isUnit_iff_exists_inv.mpr ⟨diagSqrt A, diagInvSqrt_mul_diagSqrt hA⟩

/-- For `A.PosDef`, `diagSqrt A` is invertible. -/
theorem isUnit_diagSqrt {A : Matrix ι ι 𝕜} (hA : A.PosDef) : IsUnit (diagSqrt A) :=
  isUnit_iff_exists_inv.mpr ⟨diagInvSqrt A, diagSqrt_mul_diagInvSqrt hA⟩

/-- `(diagInvSqrt A)⁻¹ = diagSqrt A` for positive definite `A`. -/
theorem diagInvSqrt_inv {A : Matrix ι ι 𝕜} (hA : A.PosDef) : (diagInvSqrt A)⁻¹ = diagSqrt A :=
  Matrix.inv_eq_right_inv (diagInvSqrt_mul_diagSqrt hA)

/-- `(diagSqrt A)⁻¹ = diagInvSqrt A` for positive definite `A`. -/
theorem diagSqrt_inv {A : Matrix ι ι 𝕜} (hA : A.PosDef) : (diagSqrt A)⁻¹ = diagInvSqrt A :=
  Matrix.inv_eq_right_inv (diagSqrt_mul_diagInvSqrt hA)

/-- **Positive definiteness of the symmetrically diagonally scaled matrix**:
`G = D^{-1/2} * A * D^{-1/2}` is positive definite. -/
theorem posDef_diagScaled {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    (diagInvSqrt A * A * diagInvSqrt A).PosDef := by
  have hmul : diagInvSqrt A * A * diagInvSqrt A =
      diagInvSqrt A * A * (diagInvSqrt A)ᴴ := by
    rw [(isHermitian_diagInvSqrt A).eq]
  rw [hmul]
  exact hA.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit (isUnit_diagInvSqrt hA))

/-- Every diagonal entry of `G = D^{-1/2} * A * D^{-1/2}` equals `1`. -/
theorem diagScaled_apply_self {A : Matrix ι ι 𝕜} (hA : A.PosDef) (i : ι) :
    (diagInvSqrt A * A * diagInvSqrt A) i i = 1 := by
  rw [diagInvSqrt_def, Matrix.mul_assoc, diagonal_mul, mul_diagonal]
  have hAii : A i i = (RCLike.re (A i i) : 𝕜) := (hA.isHermitian.coe_re_apply_self i).symm
  set a : ℝ := RCLike.re (A i i)
  have ha : 0 < a := posDef_re_diag_pos hA i
  set s : ℝ := Real.sqrt a
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hcalc : (s⁻¹ : ℝ) * (a * s⁻¹) = 1 := by
    have hsq : s * s = a := Real.mul_self_sqrt ha.le
    rw [← hsq]
    field_simp [hs]
  rw [hAii]
  calc (s : 𝕜)⁻¹ * ((a : 𝕜) * (s : 𝕜)⁻¹)
      = (((s⁻¹ : ℝ) * (a * s⁻¹) : ℝ) : 𝕜) := by push_cast; rfl
    _ = ((1 : ℝ) : 𝕜) := by rw [hcalc]
    _ = 1 := by simp

/-- The diagonal part of `G = D^{-1/2} * A * D^{-1/2}` is the identity matrix `1`. -/
theorem diagPart_diagScaled {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    (diagInvSqrt A * A * diagInvSqrt A).diagPart = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [diagScaled_apply_self hA]
  · simp [hij]

/-- **Scaled linear system equivalence** (with `x = D^{-1/2} *ᵥ y`):
`(D^{-1/2} * A * D^{-1/2}) *ᵥ y = D^{-1/2} *ᵥ b ↔ A *ᵥ (D^{-1/2} *ᵥ y) = b`. -/
theorem diagScaled_mulVec_eq_iff {A : Matrix ι ι 𝕜} (hA : A.PosDef) (b y : ι → 𝕜) :
    (diagInvSqrt A * A * diagInvSqrt A) *ᵥ y = diagInvSqrt A *ᵥ b ↔
      A *ᵥ (diagInvSqrt A *ᵥ y) = b := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  constructor
  · intro h
    have hmul := congr_arg (diagSqrt A *ᵥ ·) h
    rwa [mulVec_mulVec _ (diagSqrt A) (diagInvSqrt A),
      mulVec_mulVec _ (diagSqrt A) (diagInvSqrt A), diagSqrt_mul_diagInvSqrt hA, one_mulVec,
      one_mulVec] at hmul
  · intro h; rw [h]

/-- **Scaled linear system equivalence** (in terms of `y = D^{1/2} *ᵥ x`):
`(D^{-1/2} * A * D^{-1/2}) *ᵥ (D^{1/2} *ᵥ x) = D^{-1/2} *ᵥ b ↔ A *ᵥ x = b`. -/
theorem diagScaled_mulVec_diagSqrt_eq_iff {A : Matrix ι ι 𝕜} (hA : A.PosDef) (b x : ι → 𝕜) :
    (diagInvSqrt A * A * diagInvSqrt A) *ᵥ (diagSqrt A *ᵥ x) = diagInvSqrt A *ᵥ b ↔
      A *ᵥ x = b := by
  rw [diagScaled_mulVec_eq_iff hA, mulVec_mulVec x (diagInvSqrt A) (diagSqrt A),
    diagInvSqrt_mul_diagSqrt hA, one_mulVec]

/-- **Energy norm invariance under symmetric diagonal scaling**:
`‖v‖_{D^{-1/2} A D^{-1/2}} = ‖D^{-1/2} v‖_A` for every `v : ι → 𝕜`. -/
theorem diagScaled_energyNorm_eq (A : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    (diagInvSqrt A * A * diagInvSqrt A).energyNorm (WithLp.toLp 2 v) =
      A.energyNorm (WithLp.toLp 2 (diagInvSqrt A *ᵥ v)) := by
  rw [energyNorm_def, energyNorm_def, inner_toLp_toEuclideanLin, inner_toLp_toEuclideanLin]
  congr 2
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (star v) (diagInvSqrt A),
    show star v ᵥ* diagInvSqrt A = star (diagInvSqrt A *ᵥ v) by
      rw [star_mulVec, (isHermitian_diagInvSqrt A).eq]]

/-- **Error energy norm identity under `x = D^{-1/2} y`**:
`‖y - yStar‖_G = ‖x - xStar‖_A` whenever `x = D^{-1/2} *ᵥ y` and `xStar = D^{-1/2} *ᵥ yStar`. -/
theorem diagScaled_energyNorm_sub_eq (A : Matrix ι ι 𝕜) {x xStar y yStar : ι → 𝕜}
    (hx : x = diagInvSqrt A *ᵥ y) (hxStar : xStar = diagInvSqrt A *ᵥ yStar) :
    (diagInvSqrt A * A * diagInvSqrt A).energyNorm (WithLp.toLp 2 (y - yStar)) =
      A.energyNorm (WithLp.toLp 2 (x - xStar)) := by
  rw [diagScaled_energyNorm_eq A, hx, hxStar, mulVec_sub]

/-- **Energy norm invariance under `y = D^{1/2} v`**:
`‖D^{1/2} v‖_{D^{-1/2} A D^{-1/2}} = ‖v‖_A` for positive definite `A`. -/
theorem diagScaled_energyNorm_diagSqrt_eq {A : Matrix ι ι 𝕜} (hA : A.PosDef) (v : ι → 𝕜) :
    (diagInvSqrt A * A * diagInvSqrt A).energyNorm (WithLp.toLp 2 (diagSqrt A *ᵥ v)) =
      A.energyNorm (WithLp.toLp 2 v) := by
  rw [diagScaled_energyNorm_eq A, mulVec_mulVec v (diagInvSqrt A) (diagSqrt A),
    diagInvSqrt_mul_diagSqrt hA, one_mulVec]

/-- **Scaled residual identity**: for `G = D^{-1/2} A D^{-1/2}`,
`vecResidual G (D^{-1/2} *ᵥ b) y = D^{-1/2} *ᵥ vecResidual A b (D^{-1/2} *ᵥ y)`. -/
theorem vecResidual_diagScaled (A : Matrix ι ι 𝕜) (b y : ι → 𝕜) :
    vecResidual (diagInvSqrt A * A * diagInvSqrt A) (diagInvSqrt A *ᵥ b) y =
      diagInvSqrt A *ᵥ vecResidual A b (diagInvSqrt A *ᵥ y) := by
  rw [vecResidual_def, vecResidual_def, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec]

/-- **Greedy pick equivalence under symmetric diagonal scaling**:
when `∀ k, x k = D^{-1/2} *ᵥ y k`, the standard unweighted Gauss–Southwell rule for
`(G, D^{-1/2} *ᵥ b)` on `y` is equivalent to the optimal weighted Gauss–Southwell rule
`β_opt i = (√(Re(A_{ii})))⁻¹` for `(A, b)` on `x`. -/
theorem isStandardResidualGreedy_diagScaled_iff {A : Matrix ι ι 𝕜}
    (b : ι → 𝕜) (idx : ℕ → ι) {x y : ℕ → ι → 𝕜}
    (hx : ∀ k, x k = diagInvSqrt A *ᵥ y k) :
    IsStandardResidualGreedy (diagInvSqrt A * A * diagInvSqrt A) (diagInvSqrt A *ᵥ b) idx y ↔
      IsWeightedResidualGreedy A b (fun i ↦ (Real.sqrt (RCLike.re (A i i)))⁻¹) idx x := by
  rw [isStandardResidualGreedy_def, isWeightedResidualGreedy_def]
  refine forall_congr' fun k ↦ forall_congr' fun j ↦ ?_
  have hres : ∀ l : ι,
      ‖vecResidual (diagInvSqrt A * A * diagInvSqrt A) (diagInvSqrt A *ᵥ b) (y k) l‖ =
        (Real.sqrt (RCLike.re (A l l)))⁻¹ * ‖vecResidual A b (x k) l‖ := fun l ↦ by
    rw [vecResidual_diagScaled, ← hx k, diagInvSqrt_def, mulVec_diagonal, norm_mul,
      show ‖((Real.sqrt (RCLike.re (A l l)))⁻¹ : 𝕜)‖ = |(Real.sqrt (RCLike.re (A l l)))⁻¹| by
        simp,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [hres j, hres (idx k)]

private lemma diagScaled_diag_ne_zero {A : Matrix ι ι 𝕜} (hA : A.PosDef) (j : ι) :
    (diagInvSqrt A * A * diagInvSqrt A) j j ≠ 0 := by
  rw [diagScaled_apply_self hA j]
  exact one_ne_zero

omit [Fintype ι] [DecidableEq ι] in
private lemma diag_ne_zero_of_posDef {A : Matrix ι ι 𝕜} (hA : A.PosDef) (j : ι) : A j j ≠ 0 := by
  intro h0
  have h := posDef_re_diag_pos hA j
  rw [h0, map_zero] at h
  exact lt_irrefl 0 h

/-- **One-step intertwining under symmetric diagonal scaling**:
`D^{-1/2} *ᵥ relaxStep H_G c_G i y = relaxStep H_A c_A i (D^{-1/2} *ᵥ y)`. -/
theorem diagInvSqrt_mulVec_relaxStep_diagScaled {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ)
    (b y : ι → 𝕜) (i : ι) :
    let G := diagInvSqrt A * A * diagInvSqrt A
    diagInvSqrt A *ᵥ
        relaxStep (relaxedJacobiIter G (ω : 𝕜)) ((ω : 𝕜) • (G.diagPart⁻¹ *ᵥ (diagInvSqrt A *ᵥ b)))
          i y =
      relaxStep (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) i
        (diagInvSqrt A *ᵥ y) := by
  intro G
  rw [relaxStep_relaxedJacobi (fun j ↦ diagScaled_diag_ne_zero hA j),
    relaxStep_relaxedJacobi (fun j ↦ diag_ne_zero_of_posDef hA j),
    mulVec_add, mulVec_smul, diagScaled_apply_self hA i, div_one, vecResidual_diagScaled,
    diagInvSqrt_def]
  congr 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Pi.single_apply]
  by_cases hli : l = i
  · subst hli
    have hA_eq : A l l = (Real.sqrt (RCLike.re (A l l)) : 𝕜) *
        (Real.sqrt (RCLike.re (A l l)) : 𝕜) := by
      rw [← hA.isHermitian.coe_re_apply_self l]
      exact_mod_cast (Real.mul_self_sqrt (posDef_re_diag_pos hA l).le).symm
    have hne : (Real.sqrt (RCLike.re (A l l)) : 𝕜) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (posDef_re_diag_pos hA l)).ne'
    simp only [↓reduceIte, mul_one]
    conv_rhs => rw [hA_eq]
    field_simp [hne]
  · simp [hli]

/-- **Relaxation-sequence equivalence under symmetric diagonal scaling**:
when `∀ k, x k = D^{-1/2} *ᵥ y k`, `y` is a relaxed Jacobi relaxation sequence for
`(G, D^{-1/2} *ᵥ b)` if and only if `x` is a relaxed Jacobi relaxation sequence for `(A, b)`. -/
theorem isRelaxSeq_diagScaled_iff {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ) (b : ι → 𝕜)
    (idx : ℕ → ι) {x y : ℕ → ι → 𝕜} (hx : ∀ k, x k = diagInvSqrt A *ᵥ y k) :
    let G := diagInvSqrt A * A * diagInvSqrt A
    IsRelaxSeq (relaxedJacobiIter G (ω : 𝕜)) ((ω : 𝕜) • (G.diagPart⁻¹ *ᵥ (diagInvSqrt A *ᵥ b)))
        idx y ↔
      IsRelaxSeq (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) idx x := by
  intro G
  rw [isRelaxSeq_def, isRelaxSeq_def]
  refine forall_congr' fun k ↦ ?_
  have hinj : Function.Injective (diagInvSqrt A).mulVec :=
    mulVec_injective_of_isUnit (isUnit_diagInvSqrt hA)
  rw [← hinj.eq_iff, ← hx (k + 1), diagInvSqrt_mulVec_relaxStep_diagScaled hA ω b (y k) (idx k),
    ← hx k]

/-- **Optimal-rate convergence of standard greedy relaxation on the scaled system**:
if `x k = diagInvSqrt A *ᵥ y k` and `(idx, y)` is a standard unweighted Gauss–Southwell
relaxed Jacobi sequence for `(G, diagInvSqrt A *ᵥ b)` with `G = diagInvSqrt A * A * diagInvSqrt A`,
then `‖x k - xStar‖_A ^ 2 = ‖y k - yStar‖_G ^ 2 ≤ (1 - hpdOptAlpha G hG ω) ^ k *
‖x 0 - xStar‖_A ^ 2`. -/
theorem diagScaled_greedy_energyNorm_sq_le [Nonempty ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) {idx : ℕ → ι} {x y : ℕ → ι → 𝕜}
    (hx : ∀ k, x k = diagInvSqrt A *ᵥ y k)
    (hseq :
      let G := diagInvSqrt A * A * diagInvSqrt A
      IsRelaxSeq (relaxedJacobiIter G (ω : 𝕜))
        ((ω : 𝕜) • (G.diagPart⁻¹ *ᵥ (diagInvSqrt A *ᵥ b))) idx y)
    (hgreedy :
      IsStandardResidualGreedy (diagInvSqrt A * A * diagInvSqrt A) (diagInvSqrt A *ᵥ b) idx y)
    (k : ℕ) :
    let G := diagInvSqrt A * A * diagInvSqrt A
    A.energyNorm (WithLp.toLp 2 (x k - xStar)) ^ 2 ≤
      (1 - hpdOptAlpha G (posDef_diagScaled hA) ω) ^ k *
        A.energyNorm (WithLp.toLp 2 (x 0 - xStar)) ^ 2 := by
  intro G
  have hG : G.PosDef := posDef_diagScaled hA
  let yStar : ι → 𝕜 := diagSqrt A *ᵥ xStar
  have hxStar : xStar = diagInvSqrt A *ᵥ yStar := by
    dsimp only [yStar]
    rw [mulVec_mulVec, diagInvSqrt_mul_diagSqrt hA, one_mulVec]
  have hsolG : G *ᵥ yStar = diagInvSqrt A *ᵥ b :=
    (diagScaled_mulVec_diagSqrt_eq_iff hA b xStar).mpr hsol
  have halpha_eq : hpdGSWAlpha G hG ω (fun _ ↦ 1) = hpdOptAlpha G hG ω := by
    rw [hpdGSWAlpha_one hG ω, hpdOptAlpha_def]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ RCLike.re (G i i)) = 1 := by
      have h1 : (fun i : ι ↦ RCLike.re (G i i)) = fun _ ↦ (1 : ℝ) := by
        ext i; simp [G, diagScaled_apply_self hA i]
      rw [h1, Finset.sup'_const]
    have htr : RCLike.re G.trace = (Fintype.card ι : ℝ) := by
      rw [trace, map_sum]; simp [G, diagScaled_apply_self hA]
    rw [hsup, mul_one, htr]
  have hbound := energyNorm_sq_standardGreedy_le_hpd hG hω hsolG hseq hgreedy k
  rw [halpha_eq, diagScaled_energyNorm_sub_eq A (hx k) hxStar,
    diagScaled_energyNorm_sub_eq A (hx 0) hxStar] at hbound
  exact hbound

/-- **Counterexample witness for the diagonal-scaling change of variables**
(`randomized_greedy_rev.tex`, lines 531–538): for `A = diagonal ![4, 1]` (genuine HPD with `A ≠ 1`),
`b = ![4, 1]`, `G = diagInvSqrt A * A * diagInvSqrt A = 1`, and `yStar = ![2, 1]` solving
`G *ᵥ yStar = diagInvSqrt A *ᵥ b`, the substitution `x = diagSqrt A *ᵥ yStar` fails both
`A *ᵥ x = b` and `‖yStar‖_G = ‖x‖_A`. -/
theorem exists_diagScaled_change_of_variables_typo_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
    let b : Fin 2 → ℝ := ![4, 1]
    let G : Matrix (Fin 2) (Fin 2) ℝ := diagInvSqrt A * A * diagInvSqrt A
    let yStar : Fin 2 → ℝ := ![2, 1]
    A.PosDef ∧ A ≠ 1 ∧ G = 1 ∧ G *ᵥ yStar = diagInvSqrt A *ᵥ b ∧
      A *ᵥ (diagSqrt A *ᵥ yStar) ≠ b ∧
      G.energyNorm (WithLp.toLp 2 yStar) ≠ A.energyNorm (WithLp.toLp 2 (diagSqrt A *ᵥ yStar)) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 1]
  let b : Fin 2 → ℝ := ![4, 1]
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagInvSqrt A * A * diagInvSqrt A
  let yStar : Fin 2 → ℝ := ![2, 1]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hAne : A ≠ 1 := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0
    simp [A] at h0
  have hD_sqrt : diagSqrt A = diagonal ![2, 1] := by
    rw [diagSqrt_def]; congr 1; ext i
    fin_cases i <;> simp [A, show (4 : ℝ) = 2 ^ 2 by norm_num]
  have hD_inv : diagInvSqrt A = diagonal ![1 / 2, 1] := by
    rw [diagInvSqrt_def]; congr 1; ext i
    fin_cases i <;> simp [A, show (4 : ℝ) = 2 ^ 2 by norm_num, one_div]
  have hG : G = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, hD_inv, A]; norm_num
  have hsolG : G *ᵥ yStar = diagInvSqrt A *ᵥ b := by
    ext i
    fin_cases i <;> simp [hG, hD_inv, yStar, b, mulVec_diagonal]; norm_num
  have hnot_sol : A *ᵥ (diagSqrt A *ᵥ yStar) ≠ b := by
    intro h
    have h0 := congr_fun h 0
    simp [A, hD_sqrt, yStar, b, mulVec_diagonal] at h0
    norm_num at h0
  have hnot_enorm :
      G.energyNorm (WithLp.toLp 2 yStar) ≠ A.energyNorm (WithLp.toLp 2 (diagSqrt A *ᵥ yStar)) := by
    intro h
    have hsq := congr_arg (· ^ 2) h
    rw [energyNorm_sq_eq_re_dotProduct (posDef_diagScaled hA).posSemidef,
      energyNorm_sq_eq_re_dotProduct hA.posSemidef,
      show diagInvSqrt A * A * diagInvSqrt A = (1 : Matrix (Fin 2) (Fin 2) ℝ) from hG] at hsq
    simp only [hD_sqrt, A, yStar, RCLike.re_to_real, star_trivial, one_mulVec, mulVec_diagonal,
      dotProduct, Fin.sum_univ_two] at hsq
    norm_num at hsq
  exact ⟨hA, hAne, hG, hsolG, hnot_sol, hnot_enorm⟩

end DiagonalScaling

/-! ### 3. Non-degenerate non-diagonal intended-domain witness -/

section NonDiagWitness

/-- Concrete non-diagonal `Fin 2` HPD witness (`A = ![![4, 1], ![1, 2]]`, `ω = 3 / 2`):
verifies `A.PosDef`, `A ≠ 1`, `A 0 0 ≠ A 1 1`, strict separation
`0 < hpdRGSAlpha_unif = hpdGSWAlpha_one < hpdOptAlpha < 1`, and unit diagonal for the scaled
matrix `G = diagInvSqrt A * A * diagInvSqrt A`. -/
theorem exists_hpdRelaxation_nonDiag_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 2]]
    let ω : ℝ := 3 / 2
    ∃ hA : A.PosDef, A ≠ 1 ∧ A 0 0 ≠ A 1 1 ∧
      0 < hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) ∧
      hpdGSWAlpha A hA ω (fun _ ↦ 1) = hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) ∧
      hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) < hpdOptAlpha A hA ω ∧
      hpdOptAlpha A hA ω < 1 ∧
      (diagInvSqrt A * A * diagInvSqrt A).PosDef ∧
      ∀ i : Fin 2, (diagInvSqrt A * A * diagInvSqrt A) i i = 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 2]]
  let ω : ℝ := 3 / 2
  have hsymm : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hsymm
  have htr : A.trace = 6 := by simp [A, trace_fin_two]; norm_num
  have hdet : A.det = 7 := by simp [A, det_fin_two]; norm_num
  have hA : A.PosDef :=
    hH.posDef_fin_two_iff_trace_pos_and_det_pos.mpr (by rw [htr, hdet]; norm_num)
  have hAne : A ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A] at h01
  have hdiag_ne : A 0 0 ≠ A 1 1 := by simp [A]
  have hω : ω ∈ Set.Ioo (0 : ℝ) 2 := by norm_num [ω]
  have hunif_pos : 0 < hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) :=
    hpdRGSAlpha_pos hA hω (fun _ ↦ by norm_num)
  have hlt : hpdRGSAlpha A hA ω (fun _ ↦ (2 : ℝ)⁻¹) < hpdOptAlpha A hA ω := by
    simpa [Fintype.card_fin] using
      hpdRGSAlpha_uniform_lt_hpdOptAlpha hA hω ⟨0, 1, hdiag_ne⟩
  have hopt_lt : hpdOptAlpha A hA ω < 1 := by
    rw [hpdOptAlpha_def, RCLike.re_to_real, htr]
    have hω_lt : ω * (2 - ω) < 1 := by norm_num [ω]
    have hmin_le : hA.isHermitian.minEigenvalue ≤ 6 := by
      simpa only [RCLike.re_to_real, htr] using posDef_minEigenvalue_le_re_trace hA
    nlinarith [hA.minEigenvalue_pos]
  exact ⟨hA, hAne, hdiag_ne, hunif_pos,
    by simpa [Fintype.card_fin] using hpdGSWAlpha_one_eq_hpdRGSAlpha_uniform hA ω,
    hlt, hopt_lt, posDef_diagScaled hA, fun i ↦ diagScaled_apply_self hA i⟩

end NonDiagWitness

end Papers.arxiv_2209_03757
