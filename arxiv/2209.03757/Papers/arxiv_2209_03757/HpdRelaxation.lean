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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Papers.arxiv_2209_03757.JacobiAndMeans

/-!
# Hermitian Positive Definite Randomized and Greedy Relaxation

Formalization of Section 2 of Frommer and Szyld, *On the Convergence of
Randomized and Greedy Relaxation Schemes for Solving Nonsingular Linear Systems of Equations*
(`arXiv:2209.03757`), covering:

1. **Energy norm and spectral lower bound**: `posDef_re_diag_pos`, `posDef_im_diag_eq_zero`,
   `posDef_re_trace_pos`, `energyNorm_sq_eq_re_dotProduct`, `isHermitian_minEigenvalue_le_re_diag`,
   `posDef_minEigenvalue_le_re_trace`, `posDef_mulVec_inv`, and
   `posDef_minEigenvalue_mul_energyNorm_sq_le_sum_norm_sq_vecResidual`.
2. **One-step HPD energy identity**: `energyNorm_sq_relaxStep_relaxedJacobi`.
3. **Theorem 2(i) — Randomized relaxed Gauss–Seidel**: `hpdRGSAlpha`, `hpdOptAlpha`,
   optimality of $p_i = a_{ii} / \mathrm{tr}(A)$ (`hpdRGSAlpha_le_hpdOptAlpha`,
   `hpdRGSAlpha_opt_eq`, `hpdRGSAlpha_opt_prob_spec`), conditional contraction
   `condExp_randRelaxIter_energyNorm_sq_le_hpd`, and expectation bounds
   `integral_randRelaxIter_energyNorm_sq_le_hpd`,
   `integral_randRelaxIter_randChoiceMeasure_energyNorm_sq_le_hpd`, and
   `integral_randRelaxIter_opt_energyNorm_sq_le_hpd`.
4. **Theorem 2(ii) — Relaxed Gauss–Southwell**: `hpdGSWAlpha`, optimality of
   $\beta_i = 1 / \sqrt{a_{ii}}$ (`hpdGSWAlpha_le_hpdOptAlpha`, `hpdGSWAlpha_opt_eq`), greedy pick
   equivalence (`weightedResidualGreedy_opt_pick_iff`, `isWeightedResidualGreedy_opt_iff`), and
   convergence bounds `energyNorm_sq_greedy_le_hpd`, `energyNorm_sq_greedyResidualSeq_le_hpd`,
   `energyNorm_sq_greedy_opt_le_hpd`, and `energyNorm_sq_greedyResidualSeq_opt_le_hpd`.
-/

public section

namespace Papers.arxiv_2209_03757

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### 1. Energy inner-product helpers, diagonal bounds, and spectral inequality -/

section EnergyHelpers

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Every diagonal entry of a positive definite matrix over `RCLike 𝕜` has positive real part. -/
theorem posDef_re_diag_pos {A : Matrix ι ι 𝕜} (hA : A.PosDef) (i : ι) :
    0 < RCLike.re (A i i) :=
  (RCLike.pos_iff.mp (hA.diag_pos (i := i))).1

/-- Every diagonal entry of a positive definite matrix over `RCLike 𝕜` has zero imaginary part. -/
theorem posDef_im_diag_eq_zero {A : Matrix ι ι 𝕜} (hA : A.PosDef) (i : ι) :
    RCLike.im (A i i) = 0 :=
  (RCLike.pos_iff.mp (hA.diag_pos (i := i))).2

private lemma posDef_diag_ne_zero {A : Matrix ι ι 𝕜} (hA : A.PosDef) (i : ι) : A i i ≠ 0 := by
  intro h0
  have h := posDef_re_diag_pos hA i
  rw [h0, map_zero] at h
  exact lt_irrefl 0 h

/-- The trace of a positive definite matrix on a nonempty index type has positive real part. -/
theorem posDef_re_trace_pos [Fintype ι] [Nonempty ι] {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    0 < RCLike.re A.trace := by
  rw [trace, map_sum]
  exact Finset.sum_pos (fun i _ ↦ posDef_re_diag_pos hA i) Finset.univ_nonempty

private lemma inner_toLp_toEuclideanLin [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜)
    (u v : ι → 𝕜) :
    ⟪WithLp.toLp 2 u, A.toEuclideanLin (WithLp.toLp 2 v)⟫_𝕜 = star u ⬝ᵥ (A *ᵥ v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- For positive semidefinite `A`, `A.energyNorm (WithLp.toLp 2 v) ^ 2` equals
`RCLike.re (star v ⬝ᵥ (A *ᵥ v))`. -/
theorem energyNorm_sq_eq_re_dotProduct [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (v : ι → 𝕜) :
    A.energyNorm (WithLp.toLp 2 v) ^ 2 = RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
  rw [energyNorm_def, inner_toLp_toEuclideanLin, Real.sq_sqrt (hA.re_dotProduct_nonneg v)]

/-- For a positive definite matrix `A`, `A⁻¹ *ᵥ (A *ᵥ v) = v`. -/
theorem posDef_mulVec_inv [Fintype ι] [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (v : ι → 𝕜) : A⁻¹ *ᵥ (A *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul A ((A.isUnit_iff_isUnit_det).mp hA.isUnit), one_mulVec]

/-- The smallest eigenvalue of a Hermitian matrix is at most `RCLike.re (A i i)`. -/
theorem isHermitian_minEigenvalue_le_re_diag [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (i : ι) :
    hA.minEigenvalue ≤ RCLike.re (A i i) := by
  have hquad := hA.minEigenvalue_mul_norm_sq_le_re_inner (EuclideanSpace.single i (1 : 𝕜))
  have hinner :
      ⟪EuclideanSpace.single i (1 : 𝕜),
          A.toEuclideanLin (EuclideanSpace.single i (1 : 𝕜))⟫_𝕜 = A i i := by
    change ⟪WithLp.toLp 2 (Pi.single i (1 : 𝕜)),
      A.toEuclideanLin (WithLp.toLp 2 (Pi.single i (1 : 𝕜)))⟫_𝕜 = A i i
    rw [inner_toLp_toEuclideanLin]
    simp [mulVec_single]
  simpa [hinner] using hquad

/-- For positive definite `A` on a nonempty index type, `λ_min(A) ≤ RCLike.re A.trace`. -/
theorem posDef_minEigenvalue_le_re_trace [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    hA.isHermitian.minEigenvalue ≤ RCLike.re A.trace := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine (isHermitian_minEigenvalue_le_re_diag hA.isHermitian i₀).trans ?_
  rw [trace, map_sum]
  exact Finset.single_le_sum (fun i _ ↦ (posDef_re_diag_pos hA i).le) (Finset.mem_univ i₀)

/-- **Spectral lower bound on the residual norm**: for `A.PosDef` and `A *ᵥ xStar = b`,
`λ_min(A) * ‖x - xStar‖_A ^ 2 ≤ ∑ i, ‖vecResidual A b x i‖ ^ 2`. -/
theorem posDef_minEigenvalue_mul_energyNorm_sq_le_sum_norm_sq_vecResidual
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) (x : ι → 𝕜) :
    hA.isHermitian.minEigenvalue * A.energyNorm (WithLp.toLp 2 (x - xStar)) ^ 2 ≤
      ∑ i : ι, ‖vecResidual A b x i‖ ^ 2 := by
  let r : ι → 𝕜 := vecResidual A b x
  have hr : r = A *ᵥ (xStar - x) := vecResidual_eq_mulVec_sub hsol x
  have hinv_r : A⁻¹ *ᵥ r = xStar - x := by rw [hr, posDef_mulVec_inv hA]
  have henergy :
      A.energyNorm (WithLp.toLp 2 (x - xStar)) ^ 2 =
        RCLike.re ⟪WithLp.toLp 2 r, A⁻¹.toEuclideanLin (WithLp.toLp 2 r)⟫_𝕜 := by
    have hneg : WithLp.toLp 2 (x - xStar) = -WithLp.toLp 2 (xStar - x) := by
      ext i; simp [sub_eq_add_neg, add_comm]
    rw [hneg, energyNorm_neg, energyNorm_sq_eq_re_dotProduct hA.posSemidef, ← hr, ← hinv_r,
      inner_toLp_toEuclideanLin, ← RCLike.conj_re, ← RCLike.star_def, star_dotProduct,
      star_star, dotProduct_comm]
  have hinv_bd := (hA.inv_quadratic_bounds (WithLp.toLp 2 r)).2
  rw [EuclideanSpace.norm_sq_eq] at hinv_bd
  have hmin_pos : 0 < hA.isHermitian.minEigenvalue := hA.minEigenvalue_pos
  rw [henergy]
  calc hA.isHermitian.minEigenvalue *
        RCLike.re ⟪WithLp.toLp 2 r, A⁻¹.toEuclideanLin (WithLp.toLp 2 r)⟫_𝕜
      ≤ hA.isHermitian.minEigenvalue * (hA.isHermitian.minEigenvalue⁻¹ * ∑ i : ι, ‖r i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_bd hmin_pos.le
    _ = ∑ i : ι, ‖r i‖ ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hmin_pos.ne', one_mul]

end EnergyHelpers

/-! ### 2. One-step HPD energy identity -/

section OneStepEnergy

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- **One-step HPD energy identity**: under one relaxed Jacobi / Gauss–Seidel coordinate step at
`i` with real relaxation parameter `ω`, the squared `A`-energy error changes by
`-(ω * (2 - ω) / RCLike.re (A i i)) * ‖vecResidual A b x i‖ ^ 2`. -/
theorem energyNorm_sq_relaxStep_relaxedJacobi {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) (i : ι) (x : ι → 𝕜) :
    A.energyNorm (WithLp.toLp 2
        (relaxStep (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) i x - xStar)) ^
        2 =
      A.energyNorm (WithLp.toLp 2 (x - xStar)) ^ 2 -
        (ω * (2 - ω) / RCLike.re (A i i)) * ‖vecResidual A b x i‖ ^ 2 := by
  let r : ι → 𝕜 := vecResidual A b x
  let a : ℝ := RCLike.re (A i i)
  have ha_pos : 0 < a := posDef_re_diag_pos hA i
  have ha_coe : (a : 𝕜) = A i i := hA.isHermitian.coe_re_apply_self i
  let c : 𝕜 := (ω : 𝕜) * r i / (a : 𝕜)
  let u : ι → 𝕜 := c • Pi.single i (1 : 𝕜)
  let e : ι → 𝕜 := x - xStar
  have hstep :
      relaxStep (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) i x - xStar =
        e + u := by
    rw [relaxStep_relaxedJacobi (fun j ↦ posDef_diag_ne_zero hA j)]
    simp only [e, u, c, r, ha_coe]; abel
  rw [hstep, energyNorm_sq_eq_re_dotProduct hA.posSemidef (e + u),
    energyNorm_sq_eq_re_dotProduct hA.posSemidef e]
  have hAe : A *ᵥ e = -r := by
    rw [show e = -(xStar - x) by simp [e], mulVec_neg, ← vecResidual_eq_mulVec_sub hsol x]
  have hexp : star (e + u) ⬝ᵥ (A *ᵥ (e + u)) =
      star e ⬝ᵥ (A *ᵥ e) + star e ⬝ᵥ (A *ᵥ u) + star u ⬝ᵥ (A *ᵥ e) + star u ⬝ᵥ (A *ᵥ u) := by
    simp only [star_add, mulVec_add, add_dotProduct, dotProduct_add]; ring
  have hcross_symm : RCLike.re (star e ⬝ᵥ (A *ᵥ u)) = RCLike.re (star u ⬝ᵥ (A *ᵥ e)) := by
    rw [← RCLike.conj_re, ← RCLike.star_def, hA.isHermitian.star_dotProduct_mulVec_comm]
  have hu_star : star u = star c • Pi.single i (1 : 𝕜) := by
    ext j; by_cases hj : j = i <;> simp [u, hj]
  have hstar_mul : ∀ z : 𝕜, RCLike.re (star z * z) = ‖z‖ ^ 2 := fun z ↦ by
    have hinner : star z * z = ⟪z, z⟫_𝕜 := by rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
    rw [hinner, inner_self_eq_norm_sq]
  have hcross_val : RCLike.re (star u ⬝ᵥ (A *ᵥ e)) = -(ω / a) * ‖r i‖ ^ 2 := by
    have hc_star : star c = ((ω : 𝕜) * star (r i)) / (a : 𝕜) := by
      simp only [c, star_div₀, star_mul, RCLike.star_def, RCLike.conj_ofReal]; rw [mul_comm]
    rw [hAe, hu_star, dotProduct_neg, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul,
      hc_star, show (ω : 𝕜) * star (r i) / (a : 𝕜) * r i =
          algebraMap ℝ 𝕜 (ω / a) * (star (r i) * r i) by push_cast; ring,
      map_neg, ← Algebra.smul_def, RCLike.smul_re, hstar_mul]; ring
  have huAu_val : RCLike.re (star u ⬝ᵥ (A *ᵥ u)) = (ω ^ 2 / a) * ‖r i‖ ^ 2 := by
    have hAu : A *ᵥ u = c • (A *ᵥ Pi.single i (1 : 𝕜)) := mulVec_smul A c _
    have hAii : (A *ᵥ Pi.single i (1 : 𝕜)) i = A i i := by simp [mulVec_single]
    rw [hu_star, hAu, smul_dotProduct, dotProduct_smul, single_dotProduct, one_mul, smul_eq_mul,
      smul_eq_mul, hAii, ← ha_coe,
      show star c * (c * (a : 𝕜)) = algebraMap ℝ 𝕜 a * (star c * c) by ring,
      ← Algebra.smul_def, RCLike.smul_re, hstar_mul]
    have hc_norm : ‖c‖ ^ 2 = (ω ^ 2 / a ^ 2) * ‖r i‖ ^ 2 := by
      simp only [c, norm_div, norm_mul, RCLike.norm_ofReal, div_pow, mul_pow, sq_abs]; ring
    rw [hc_norm]; field_simp [ha_pos.ne']
  rw [hexp, map_add, map_add, map_add, hcross_symm, hcross_val, huAu_val]; ring

end OneStepEnergy

/-! ### 3. Theorem 2(i): Randomized relaxed Gauss–Seidel -/

section RandomizedHPD

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike 𝕜]

/-- Convergence rate factor `α^rGS` for randomized relaxed Gauss–Seidel on an HPD matrix `A`. -/
@[expose] noncomputable def hpdRGSAlpha (A : Matrix ι ι 𝕜) (hA : A.PosDef) (ω : ℝ) (p : ι → ℝ) :
    ℝ :=
  ω * (2 - ω) * hA.isHermitian.minEigenvalue *
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p i / RCLike.re (A i i))

/-- Definitional expansion of `hpdRGSAlpha`. -/
theorem hpdRGSAlpha_def (A : Matrix ι ι 𝕜) (hA : A.PosDef) (ω : ℝ) (p : ι → ℝ) :
    hpdRGSAlpha A hA ω p =
      ω * (2 - ω) * hA.isHermitian.minEigenvalue *
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p i / RCLike.re (A i i)) := rfl

/-- Optimal HPD convergence rate factor `α_opt = ω * (2 - ω) * λ_min(A) / RCLike.re A.trace`. -/
@[expose] noncomputable def hpdOptAlpha (A : Matrix ι ι 𝕜) (hA : A.PosDef) (ω : ℝ) : ℝ :=
  ω * (2 - ω) * hA.isHermitian.minEigenvalue / RCLike.re A.trace

/-- Definitional expansion of `hpdOptAlpha`. -/
theorem hpdOptAlpha_def (A : Matrix ι ι 𝕜) (hA : A.PosDef) (ω : ℝ) :
    hpdOptAlpha A hA ω = ω * (2 - ω) * hA.isHermitian.minEigenvalue / RCLike.re A.trace := rfl

private lemma omega_factor_nonneg {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2) : 0 ≤ ω * (2 - ω) :=
  mul_nonneg hω.1 (sub_nonneg.mpr hω.2)

private lemma omega_factor_pos {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 2) : 0 < ω * (2 - ω) :=
  mul_pos hω.1 (sub_pos.mpr hω.2)

/-- For `ω ∈ [0, 2]`, `0 ≤ hpdOptAlpha A hA ω`. -/
theorem hpdOptAlpha_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) : 0 ≤ hpdOptAlpha A hA ω :=
  div_nonneg (mul_nonneg (omega_factor_nonneg hω) hA.minEigenvalue_pos.le)
    (posDef_re_trace_pos hA).le

/-- For `ω ∈ (0, 2)`, `0 < hpdOptAlpha A hA ω`. -/
theorem hpdOptAlpha_pos {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) : 0 < hpdOptAlpha A hA ω :=
  div_pos (mul_pos (omega_factor_pos hω) hA.minEigenvalue_pos) (posDef_re_trace_pos hA)

/-- `hpdOptAlpha A hA ω ≤ 1` for every `ω : ℝ`. -/
theorem hpdOptAlpha_le_one {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ) :
    hpdOptAlpha A hA ω ≤ 1 := by
  rw [hpdOptAlpha_def, div_le_one (posDef_re_trace_pos hA)]
  have hω1 : ω * (2 - ω) ≤ 1 := by nlinarith [sq_nonneg (ω - 1)]
  calc ω * (2 - ω) * hA.isHermitian.minEigenvalue
      ≤ 1 * hA.isHermitian.minEigenvalue :=
        mul_le_mul_of_nonneg_right hω1 hA.minEigenvalue_pos.le
    _ ≤ RCLike.re A.trace := by simpa using posDef_minEigenvalue_le_re_trace hA

/-- For `ω ∈ [0, 2]` and nonnegative weights `p`, `0 ≤ hpdRGSAlpha A hA ω p`. -/
theorem hpdRGSAlpha_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) :
    0 ≤ hpdRGSAlpha A hA ω p :=
  mul_nonneg (mul_nonneg (omega_factor_nonneg hω) hA.minEigenvalue_pos.le)
    (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ div_nonneg (hp0 i)
      (posDef_re_diag_pos hA i).le)

/-- For `ω ∈ (0, 2)` and strictly positive probabilities `p`, `0 < hpdRGSAlpha A hA ω p`. -/
theorem hpdRGSAlpha_pos {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    0 < hpdRGSAlpha A hA ω p :=
  mul_pos (mul_pos (omega_factor_pos hω) hA.minEigenvalue_pos)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ div_pos (hp i)
      (posDef_re_diag_pos hA i))

/-- **Optimality upper bound for randomized relaxed Gauss–Seidel**:
`hpdRGSAlpha A hA ω p ≤ hpdOptAlpha A hA ω` whenever `ω ∈ [0, 2]` and `∑ i, p i = 1`. -/
theorem hpdRGSAlpha_le_hpdOptAlpha {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) {p : ι → ℝ} (hp1 : ∑ i, p i = 1) :
    hpdRGSAlpha A hA ω p ≤ hpdOptAlpha A hA ω := by
  have hinf := inf_mul_le_sum_div_sum_inv (a := fun i ↦ (RCLike.re (A i i))⁻¹)
    (γ := p) fun i ↦ inv_pos.mpr (posDef_re_diag_pos hA i)
  have hsum_inv : ∑ j : ι, ((RCLike.re (A j j))⁻¹)⁻¹ = RCLike.re A.trace := by
    simp only [inv_inv, trace, diag_apply, map_sum]
  rw [hsum_inv, hp1, one_div] at hinf
  rw [hpdRGSAlpha_def, hpdOptAlpha_def, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by simpa only [div_eq_mul_inv] using hinf)
    (mul_nonneg (omega_factor_nonneg hω) hA.minEigenvalue_pos.le)

/-- For `ω ∈ [0, 2]` and `∑ i, p i = 1`, `1 - hpdOptAlpha A hA ω ≤ 1 - hpdRGSAlpha A hA ω p`. -/
theorem one_sub_hpdOptAlpha_le_one_sub_hpdRGSAlpha {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) {p : ι → ℝ} (hp1 : ∑ i, p i = 1) :
    1 - hpdOptAlpha A hA ω ≤ 1 - hpdRGSAlpha A hA ω p :=
  sub_le_sub_left (hpdRGSAlpha_le_hpdOptAlpha hA hω hp1) 1

/-- For `ω ∈ [0, 2]` and `∑ i, p i = 1`, `0 ≤ 1 - hpdRGSAlpha A hA ω p`. -/
theorem one_sub_hpdRGSAlpha_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) {p : ι → ℝ} (hp1 : ∑ i, p i = 1) :
    0 ≤ 1 - hpdRGSAlpha A hA ω p :=
  sub_nonneg.mpr ((hpdRGSAlpha_le_hpdOptAlpha hA hω hp1).trans (hpdOptAlpha_le_one hA ω))

/-- **Exact attainment of `hpdOptAlpha`**: taking `p i = RCLike.re (A i i) / RCLike.re A.trace`
gives `hpdRGSAlpha A hA ω p = hpdOptAlpha A hA ω`. -/
theorem hpdRGSAlpha_opt_eq {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ) :
    hpdRGSAlpha A hA ω (fun i ↦ RCLike.re (A i i) / RCLike.re A.trace) = hpdOptAlpha A hA ω := by
  have hconst : (fun i : ι ↦ (RCLike.re (A i i) / RCLike.re A.trace) / RCLike.re (A i i)) =
      fun _ ↦ (RCLike.re A.trace)⁻¹ := by
    ext i; field_simp [(posDef_re_diag_pos hA i).ne']
  rw [hpdRGSAlpha_def, hconst, Finset.inf'_const, hpdOptAlpha_def, div_eq_mul_inv]

/-- **Optimal probability distribution properties** for
`p_opt i = RCLike.re (A i i) / RCLike.re A.trace`. -/
theorem hpdRGSAlpha_opt_prob_spec {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ) :
    let p_opt : ι → ℝ := fun i ↦ RCLike.re (A i i) / RCLike.re A.trace
    (∀ i, 0 < p_opt i) ∧ ∑ i, p_opt i = 1 ∧ hpdRGSAlpha A hA ω p_opt = hpdOptAlpha A hA ω := by
  refine ⟨fun i ↦ div_pos (posDef_re_diag_pos hA i) (posDef_re_trace_pos hA), ?_,
    hpdRGSAlpha_opt_eq hA ω⟩
  rw [← Finset.sum_div]
  have htr : ∑ i : ι, RCLike.re (A i i) = RCLike.re A.trace := by
    simp only [trace, diag_apply, map_sum]
  rw [htr, div_self (posDef_re_trace_pos hA).ne']

/-- **One-step weighted energy contraction for relaxed Jacobi / Gauss–Seidel**. -/
theorem sum_prob_mul_energyNorm_sq_relaxStep_relaxedJacobi_le
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {b xStar : ι → 𝕜}
    (hsol : A *ᵥ xStar = b) (x : ι → 𝕜) :
    ∑ i : ι, p i * A.energyNorm (WithLp.toLp 2
        (relaxStep (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) i x -
          xStar)) ^ 2 ≤
      (1 - hpdRGSAlpha A hA ω p) * A.energyNorm (WithLp.toLp 2 (x - xStar)) ^ 2 := by
  let E : ℝ := A.energyNorm (WithLp.toLp 2 (x - xStar)) ^ 2
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ p i / RCLike.re (A i i))
  have hm0 : 0 ≤ m :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ div_nonneg (hp0 i) (posDef_re_diag_pos hA i).le
  rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [energyNorm_sq_relaxStep_relaxedJacobi hA ω hsol i x, mul_sub],
    Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, one_mul, one_sub_mul]
  refine sub_le_sub_left ?_ _
  have hm_le : ω * (2 - ω) * m * ∑ i : ι, ‖vecResidual A b x i‖ ^ 2 ≤
      ∑ i : ι, p i * ((ω * (2 - ω) / RCLike.re (A i i)) * ‖vecResidual A b x i‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmi : m ≤ p i / RCLike.re (A i i) := Finset.inf'_le _ (Finset.mem_univ i)
    calc ω * (2 - ω) * m * ‖vecResidual A b x i‖ ^ 2
        ≤ ω * (2 - ω) * (p i / RCLike.re (A i i)) * ‖vecResidual A b x i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmi (omega_factor_nonneg hω)) (sq_nonneg _)
      _ = p i * ((ω * (2 - ω) / RCLike.re (A i i)) * ‖vecResidual A b x i‖ ^ 2) := by ring
  calc hpdRGSAlpha A hA ω p * E
      = ω * (2 - ω) * m * (hA.isHermitian.minEigenvalue * E) := by rw [hpdRGSAlpha_def]; ring
    _ ≤ ω * (2 - ω) * m * ∑ i : ι, ‖vecResidual A b x i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (posDef_minEigenvalue_mul_energyNorm_sq_le_sum_norm_sq_vecResidual hA hsol x)
          (mul_nonneg (omega_factor_nonneg hω) hm0)
    _ ≤ ∑ i : ι, p i * ((ω * (2 - ω) / RCLike.re (A i i)) * ‖vecResidual A b x i‖ ^ 2) := hm_le

/-- **Conditional expectation contraction for randomized relaxed Gauss–Seidel**:
`P[‖X_{k+1} - x^*‖_A^2 | ℱ_k] ≤ᵐ[P] (1 - α^rGS) * ‖X_k - x^*‖_A^2`. -/
theorem condExp_randRelaxIter_energyNorm_sq_le_hpd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) (x₀ : ι → 𝕜) (k : ℕ) :
    let H := relaxedJacobiIter A (ω : 𝕜)
    let c := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
    P[fun s ↦ A.energyNorm (WithLp.toLp 2 (randRelaxIter H c ξ x₀ (k + 1) s - xStar)) ^ 2 |
        relaxPrefixFiltration ξ k] ≤ᵐ[P]
      fun s ↦ (1 - hpdRGSAlpha A hA ω p) *
        A.energyNorm (WithLp.toLp 2 (randRelaxIter H c ξ x₀ k s - xStar)) ^ 2 :=
  (condExp_randRelaxIter_eq hp0 hp1 hξ hIndep hLaw (relaxedJacobiIter A (ω : 𝕜))
    ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) x₀ k
    (fun y ↦ A.energyNorm (WithLp.toLp 2 (y - xStar)) ^ 2)).le.trans
    (Eventually.of_forall fun _ ↦
      sum_prob_mul_energyNorm_sq_relaxStep_relaxedJacobi_le hA hω hp0 hp1 hsol _)

/-- **Expectation convergence bound for randomized relaxed Gauss–Seidel**:
`𝔼[‖X_k - x^*‖_A^2] ≤ (1 - α^rGS)^k * ‖x₀ - x^*‖_A^2`. -/
theorem integral_randRelaxIter_energyNorm_sq_le_hpd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {ξ : ℕ → Ω → ι} (hξ : ∀ n, Measurable (ξ n)) (hIndep : iIndepFun ξ P)
    (hLaw : ∀ n, P.map (ξ n) = (probVecPMF p hp0 hp1).toMeasure)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) (x₀ : ι → 𝕜) (k : ℕ) :
    let H := relaxedJacobiIter A (ω : 𝕜)
    let c := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
    ∫ s, A.energyNorm (WithLp.toLp 2 (randRelaxIter H c ξ x₀ k s - xStar)) ^ 2 ∂P ≤
      (1 - hpdRGSAlpha A hA ω p) ^ k * A.energyNorm (WithLp.toLp 2 (x₀ - xStar)) ^ 2 :=
  integral_randRelaxIter_le_pow hp0 hp1 hξ hIndep hLaw (relaxedJacobiIter A (ω : 𝕜))
    ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) x₀
    (fun y ↦ A.energyNorm (WithLp.toLp 2 (y - xStar)) ^ 2)
    (one_sub_hpdRGSAlpha_nonneg hA hω hp1)
    (sum_prob_mul_energyNorm_sq_relaxStep_relaxedJacobi_le hA hω hp0 hp1 hsol) k

/-- **Canonical product-measure specialization of randomized relaxed Gauss–Seidel**. -/
theorem integral_randRelaxIter_randChoiceMeasure_energyNorm_sq_le_hpd
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) (x₀ : ι → 𝕜) (k : ℕ) :
    let H := relaxedJacobiIter A (ω : 𝕜)
    let c := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
    ∫ s, A.energyNorm (WithLp.toLp 2
        (randRelaxIter H c (fun n (s : ℕ → ι) ↦ s n) x₀ k s - xStar)) ^ 2
        ∂randChoiceMeasure p hp0 hp1 ≤
      (1 - hpdRGSAlpha A hA ω p) ^ k * A.energyNorm (WithLp.toLp 2 (x₀ - xStar)) ^ 2 :=
  integral_randRelaxIter_energyNorm_sq_le_hpd hA hω hp0 hp1
    (fun n ↦ measurable_pi_apply n)
    (iIndepFun_randChoiceMeasure p hp0 hp1)
    (map_eval_randChoiceMeasure p hp0 hp1) hsol x₀ k

/-- **Optimal-probability randomized relaxed Gauss–Seidel bound** with
`p_opt i = RCLike.re (A i i) / RCLike.re A.trace`. -/
theorem integral_randRelaxIter_opt_energyNorm_sq_le_hpd
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) (x₀ : ι → 𝕜) (k : ℕ) :
    let p_opt : ι → ℝ := fun i ↦ RCLike.re (A i i) / RCLike.re A.trace
    let hp0 : ∀ i, 0 ≤ p_opt i := fun i ↦ ((hpdRGSAlpha_opt_prob_spec hA ω).1 i).le
    let hp1 : ∑ i, p_opt i = 1 := (hpdRGSAlpha_opt_prob_spec hA ω).2.1
    let H := relaxedJacobiIter A (ω : 𝕜)
    let c := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
    ∫ s, A.energyNorm (WithLp.toLp 2
        (randRelaxIter H c (fun n (s : ℕ → ι) ↦ s n) x₀ k s - xStar)) ^ 2
        ∂randChoiceMeasure p_opt hp0 hp1 ≤
      (1 - hpdOptAlpha A hA ω) ^ k * A.energyNorm (WithLp.toLp 2 (x₀ - xStar)) ^ 2 := by
  simpa only [hpdRGSAlpha_opt_eq] using
    integral_randRelaxIter_randChoiceMeasure_energyNorm_sq_le_hpd hA hω
      (fun i ↦ ((hpdRGSAlpha_opt_prob_spec hA ω).1 i).le)
      (hpdRGSAlpha_opt_prob_spec hA ω).2.1 hsol x₀ k

end RandomizedHPD

/-! ### 4. Theorem 2(ii): Relaxed Gauss–Southwell -/

section GreedyHPD

/-- The induced Gauss–Southwell probability weights `hpdGSWProb β` are always nonnegative. -/
theorem hpdGSWProb_nonneg {ι : Type*} [Fintype ι] (β : ι → ℝ) (i : ι) : 0 ≤ hpdGSWProb β i := by
  rw [hpdGSWProb_def]; positivity

/-- When all weights `β i` are strictly positive on a nonempty index type, `0 < hpdGSWProb β i`. -/
theorem hpdGSWProb_pos {ι : Type*} [Fintype ι] [Nonempty ι] {β : ι → ℝ} (hβ : ∀ i, 0 < β i)
    (i : ι) : 0 < hpdGSWProb β i := by
  rw [hpdGSWProb_def]
  exact div_pos (inv_pos.mpr (sq_pos_of_pos (hβ i)))
    (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (sq_pos_of_pos (hβ j))) Finset.univ_nonempty)

/-- When all weights `β i` are nonzero on a nonempty index type, `∑ i, hpdGSWProb β i = 1`. -/
theorem sum_hpdGSWProb_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {β : ι → ℝ}
    (hβ : ∀ i, β i ≠ 0) : ∑ i : ι, hpdGSWProb β i = 1 := by
  simp only [hpdGSWProb_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (sq_pos_of_ne_zero (hβ j)))
    Finset.univ_nonempty).ne'

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [RCLike 𝕜]

/-- Convergence rate factor `α^GSW` for weighted relaxed Gauss–Southwell on an HPD matrix `A`. -/
@[expose] noncomputable def hpdGSWAlpha (A : Matrix ι ι 𝕜) (hA : A.PosDef) (ω : ℝ) (β : ι → ℝ) :
    ℝ :=
  ω * (2 - ω) * hA.isHermitian.minEigenvalue *
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ hpdGSWProb β i / RCLike.re (A i i))

/-- Definitional expansion of `hpdGSWAlpha`. -/
theorem hpdGSWAlpha_def (A : Matrix ι ι 𝕜) (hA : A.PosDef) (ω : ℝ) (β : ι → ℝ) :
    hpdGSWAlpha A hA ω β =
      ω * (2 - ω) * hA.isHermitian.minEigenvalue *
        Finset.univ.inf' Finset.univ_nonempty (fun i ↦ hpdGSWProb β i / RCLike.re (A i i)) := rfl

/-- `hpdGSWAlpha A hA ω β` equals `hpdRGSAlpha A hA ω (hpdGSWProb β)`. -/
theorem hpdGSWAlpha_eq_hpdRGSAlpha (A : Matrix ι ι 𝕜) (hA : A.PosDef) (ω : ℝ) (β : ι → ℝ) :
    hpdGSWAlpha A hA ω β = hpdRGSAlpha A hA ω (hpdGSWProb β) := rfl

/-- For `ω ∈ [0, 2]`, `0 ≤ hpdGSWAlpha A hA ω β`. -/
theorem hpdGSWAlpha_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) (β : ι → ℝ) : 0 ≤ hpdGSWAlpha A hA ω β :=
  hpdRGSAlpha_nonneg hA hω (hpdGSWProb_nonneg β)

/-- For `ω ∈ (0, 2)` and strictly positive weights `β`, `0 < hpdGSWAlpha A hA ω β`. -/
theorem hpdGSWAlpha_pos {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Ioo (0 : ℝ) 2) {β : ι → ℝ} (hβ : ∀ i, 0 < β i) :
    0 < hpdGSWAlpha A hA ω β :=
  hpdRGSAlpha_pos hA hω (hpdGSWProb_pos hβ)

/-- **Optimality upper bound for relaxed Gauss–Southwell**:
`hpdGSWAlpha A hA ω β ≤ hpdOptAlpha A hA ω` whenever `ω ∈ [0, 2]` and `∀ i, β i ≠ 0`. -/
theorem hpdGSWAlpha_le_hpdOptAlpha {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) {β : ι → ℝ} (hβ : ∀ i, β i ≠ 0) :
    hpdGSWAlpha A hA ω β ≤ hpdOptAlpha A hA ω :=
  hpdRGSAlpha_le_hpdOptAlpha hA hω (sum_hpdGSWProb_eq_one hβ)

/-- For `ω ∈ [0, 2]` and nonzero weights `β`,
`1 - hpdOptAlpha A hA ω ≤ 1 - hpdGSWAlpha A hA ω β`. -/
theorem one_sub_hpdOptAlpha_le_one_sub_hpdGSWAlpha {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) {β : ι → ℝ} (hβ : ∀ i, β i ≠ 0) :
    1 - hpdOptAlpha A hA ω ≤ 1 - hpdGSWAlpha A hA ω β :=
  sub_le_sub_left (hpdGSWAlpha_le_hpdOptAlpha hA hω hβ) 1

/-- For `ω ∈ [0, 2]` and nonzero weights `β`, `0 ≤ 1 - hpdGSWAlpha A hA ω β`. -/
theorem one_sub_hpdGSWAlpha_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ}
    (hω : ω ∈ Set.Icc (0 : ℝ) 2) {β : ι → ℝ} (hβ : ∀ i, β i ≠ 0) :
    0 ≤ 1 - hpdGSWAlpha A hA ω β :=
  one_sub_hpdRGSAlpha_nonneg hA hω (sum_hpdGSWProb_eq_one hβ)

/-- **Exact optimality for inverse-sqrt-diagonal weights**: taking
`β_opt i = (Real.sqrt (RCLike.re (A i i)))⁻¹` gives `hpdGSWAlpha A hA ω β_opt = hpdOptAlpha A hA ω`.
-/
theorem hpdGSWAlpha_opt_eq {A : Matrix ι ι 𝕜} (hA : A.PosDef) (ω : ℝ) :
    hpdGSWAlpha A hA ω (fun i ↦ (Real.sqrt (RCLike.re (A i i)))⁻¹) = hpdOptAlpha A hA ω := by
  have hprob :
      hpdGSWProb (fun i ↦ (Real.sqrt (RCLike.re (A i i)))⁻¹) =
        fun i ↦ RCLike.re (A i i) / RCLike.re A.trace := by
    ext i
    have hsq : ∀ j : ι, (((Real.sqrt (RCLike.re (A j j)))⁻¹) ^ 2)⁻¹ = RCLike.re (A j j) :=
      fun j ↦ by rw [inv_pow, inv_inv, Real.sq_sqrt (posDef_re_diag_pos hA j).le]
    have htr : ∑ j : ι, RCLike.re (A j j) = RCLike.re A.trace := by
      simp only [trace, diag_apply, map_sum]
    simp only [hpdGSWProb_def, hsq, htr]
  rw [hpdGSWAlpha_eq_hpdRGSAlpha, hprob, hpdRGSAlpha_opt_eq]

/-- **One-step HPD energy contraction for weighted Gauss–Southwell**. -/
theorem energyNorm_sq_relaxStep_relaxedJacobi_greedy_le
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b)
    (x : ι → 𝕜) {i : ι}
    (hgreedy : ∀ j, β j * ‖vecResidual A b x j‖ ≤ β i * ‖vecResidual A b x i‖) :
    A.energyNorm (WithLp.toLp 2
        (relaxStep (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) i x -
          xStar)) ^ 2 ≤
      (1 - hpdGSWAlpha A hA ω β) * A.energyNorm (WithLp.toLp 2 (x - xStar)) ^ 2 := by
  let r : ι → 𝕜 := vecResidual A b x
  let E : ℝ := A.energyNorm (WithLp.toLp 2 (x - xStar)) ^ 2
  let S_inv : ℝ := ∑ l : ι, (β l ^ 2)⁻¹
  have hS_pos : 0 < S_inv :=
    Finset.sum_pos (fun l _ ↦ inv_pos.mpr (sq_pos_of_pos (hβ l))) Finset.univ_nonempty
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖r j‖ ^ 2 * β j ^ 2) ≤
      ‖r i‖ ^ 2 * β i ^ 2 := by
    refine Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ ?_
    have hsq := (sq_le_sq₀ (mul_nonneg (hβ j).le (norm_nonneg (r j)))
      (mul_nonneg (hβ i).le (norm_nonneg (r i)))).mpr (hgreedy j)
    rwa [mul_pow, mul_pow, mul_comm (β j ^ 2) _, mul_comm (β i ^ 2) _] at hsq
  have hpi_le : (hpdGSWProb β i / RCLike.re (A i i)) * ∑ j : ι, ‖r j‖ ^ 2 ≤
      ‖r i‖ ^ 2 / RCLike.re (A i i) := by
    have hβi2 : 0 < β i ^ 2 := sq_pos_of_pos (hβ i)
    have hdiv_β : (∑ j : ι, ‖r j‖ ^ 2) / S_inv / β i ^ 2 ≤ ‖r i‖ ^ 2 :=
      (div_le_iff₀ hβi2).mpr ((sum_div_sum_inv_le_sup (a := fun j ↦ β j ^ 2)
        (γ := fun j ↦ ‖r j‖ ^ 2) (fun j ↦ sq_pos_of_pos (hβ j))).trans hsup_le)
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hdiv_β (posDef_re_diag_pos hA i).le)
    rw [hpdGSWProb_def]; dsimp only [S_inv]
    field_simp [hS_pos.ne', hβi2.ne', (posDef_re_diag_pos hA i).ne']
  have hinf_le :
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ hpdGSWProb β j / RCLike.re (A j j)) *
          ∑ j : ι, ‖r j‖ ^ 2 ≤ ‖r i‖ ^ 2 / RCLike.re (A i i) :=
    (mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i))
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).trans hpi_le
  have hinf0 : 0 ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun j ↦ hpdGSWProb β j / RCLike.re (A j j)) :=
    Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦
      div_nonneg (hpdGSWProb_nonneg β j) (posDef_re_diag_pos hA j).le
  have hdrop : hpdGSWAlpha A hA ω β * E ≤ (ω * (2 - ω) / RCLike.re (A i i)) * ‖r i‖ ^ 2 := by
    calc hpdGSWAlpha A hA ω β * E
        = ω * (2 - ω) * Finset.univ.inf' Finset.univ_nonempty
            (fun j ↦ hpdGSWProb β j / RCLike.re (A j j)) *
            (hA.isHermitian.minEigenvalue * E) := by rw [hpdGSWAlpha_def]; ring
      _ ≤ ω * (2 - ω) * Finset.univ.inf' Finset.univ_nonempty
            (fun j ↦ hpdGSWProb β j / RCLike.re (A j j)) * ∑ j : ι, ‖r j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (posDef_minEigenvalue_mul_energyNorm_sq_le_sum_norm_sq_vecResidual hA hsol x)
            (mul_nonneg (omega_factor_nonneg hω) hinf0)
      _ ≤ ω * (2 - ω) * (‖r i‖ ^ 2 / RCLike.re (A i i)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hinf_le (omega_factor_nonneg hω)
      _ = (ω * (2 - ω) / RCLike.re (A i i)) * ‖r i‖ ^ 2 := by ring
  rw [energyNorm_sq_relaxStep_relaxedJacobi hA ω hsol i x]; linarith

/-- **Convergence bound for relaxed Gauss–Southwell** (arbitrary greedy sequence). -/
theorem energyNorm_sq_greedy_le_hpd
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b)
    {idx : ℕ → ι} {x : ℕ → ι → 𝕜}
    (hseq : IsRelaxSeq (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) idx x)
    (hgreedy : IsWeightedResidualGreedy A b β idx x) (k : ℕ) :
    A.energyNorm (WithLp.toLp 2 (x k - xStar)) ^ 2 ≤
      (1 - hpdGSWAlpha A hA ω β) ^ k * A.energyNorm (WithLp.toLp 2 (x 0 - xStar)) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := energyNorm_sq_relaxStep_relaxedJacobi_greedy_le hA hω hβ hsol (x k)
      ((isWeightedResidualGreedy_def A b β idx x).mp hgreedy k)
    rw [← (isRelaxSeq_def _ _ idx x).mp hseq k] at h1
    calc A.energyNorm (WithLp.toLp 2 (x (k + 1) - xStar)) ^ 2
        ≤ (1 - hpdGSWAlpha A hA ω β) * A.energyNorm (WithLp.toLp 2 (x k - xStar)) ^ 2 := h1
      _ ≤ (1 - hpdGSWAlpha A hA ω β) *
            ((1 - hpdGSWAlpha A hA ω β) ^ k * A.energyNorm (WithLp.toLp 2 (x 0 - xStar)) ^ 2) :=
          mul_le_mul_of_nonneg_left ih (one_sub_hpdGSWAlpha_nonneg hA hω fun i ↦ (hβ i).ne')
      _ = (1 - hpdGSWAlpha A hA ω β) ^ (k + 1) *
            A.energyNorm (WithLp.toLp 2 (x 0 - xStar)) ^ 2 := by rw [← mul_assoc, ← pow_succ']

/-- **Canonical greedy-sequence instantiation** of relaxed Gauss–Southwell convergence on
`greedyResidualSeq`. -/
theorem energyNorm_sq_greedyResidualSeq_le_hpd
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {β : ι → ℝ} (hβ : ∀ i, 0 < β i) {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b)
    (x₀ : ι → 𝕜) (k : ℕ) :
    let H := relaxedJacobiIter A (ω : 𝕜)
    let c := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
    A.energyNorm (WithLp.toLp 2 (greedyResidualSeq A H b c β x₀ k - xStar)) ^ 2 ≤
      (1 - hpdGSWAlpha A hA ω β) ^ k * A.energyNorm (WithLp.toLp 2 (x₀ - xStar)) ^ 2 := by
  have ⟨hseq, hgreedy⟩ := isWeightedResidualGreedy_greedyResidualSeq A
    (relaxedJacobiIter A (ω : 𝕜)) b ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) β x₀
  simpa only [greedyResidualSeq_zero] using
    energyNorm_sq_greedy_le_hpd hA hω hβ hsol hseq hgreedy k

omit [DecidableEq ι] [Nonempty ι] in
/-- **Pointwise optimal greedy pick equivalence** for
`β_opt i = (Real.sqrt (RCLike.re (A i i)))⁻¹`. -/
theorem weightedResidualGreedy_opt_pick_iff {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (b x : ι → 𝕜) (i : ι) :
    (∀ j : ι, (Real.sqrt (RCLike.re (A j j)))⁻¹ * ‖vecResidual A b x j‖ ≤
        (Real.sqrt (RCLike.re (A i i)))⁻¹ * ‖vecResidual A b x i‖) ↔
      ∀ j : ι, ‖vecResidual A b x j‖ ^ 2 / RCLike.re (A j j) ≤
        ‖vecResidual A b x i‖ ^ 2 / RCLike.re (A i i) := by
  refine forall_congr' fun j ↦ ?_
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, inv_pow, inv_pow,
    Real.sq_sqrt (posDef_re_diag_pos hA j).le, Real.sq_sqrt (posDef_re_diag_pos hA i).le,
    inv_mul_eq_div, inv_mul_eq_div]

omit [DecidableEq ι] [Nonempty ι] in
/-- **Sequence-level optimal greedy pick equivalence** for
`β_opt i = (Real.sqrt (RCLike.re (A i i)))⁻¹`. -/
theorem isWeightedResidualGreedy_opt_iff {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (b : ι → 𝕜) (idx : ℕ → ι) (x : ℕ → ι → 𝕜) :
    IsWeightedResidualGreedy A b (fun i ↦ (Real.sqrt (RCLike.re (A i i)))⁻¹) idx x ↔
      ∀ (k : ℕ) (j : ι), ‖vecResidual A b (x k) j‖ ^ 2 / RCLike.re (A j j) ≤
        ‖vecResidual A b (x k) (idx k)‖ ^ 2 / RCLike.re (A (idx k) (idx k)) := by
  rw [isWeightedResidualGreedy_def]
  exact forall_congr' fun k ↦ weightedResidualGreedy_opt_pick_iff hA b (x k) (idx k)

/-- **Optimal-weight relaxed Gauss–Southwell convergence bound** under the optimal greedy pick
`‖r^k j‖ ^ 2 / a_{jj} ≤ ‖r^k (idx k)‖ ^ 2 / a_{idx k, idx k}`. -/
theorem energyNorm_sq_greedy_opt_le_hpd
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) {idx : ℕ → ι} {x : ℕ → ι → 𝕜}
    (hseq : IsRelaxSeq (relaxedJacobiIter A (ω : 𝕜)) ((ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)) idx x)
    (hgreedy : ∀ (k : ℕ) (j : ι), ‖vecResidual A b (x k) j‖ ^ 2 / RCLike.re (A j j) ≤
      ‖vecResidual A b (x k) (idx k)‖ ^ 2 / RCLike.re (A (idx k) (idx k))) (k : ℕ) :
    A.energyNorm (WithLp.toLp 2 (x k - xStar)) ^ 2 ≤
      (1 - hpdOptAlpha A hA ω) ^ k * A.energyNorm (WithLp.toLp 2 (x 0 - xStar)) ^ 2 := by
  simpa only [hpdGSWAlpha_opt_eq] using energyNorm_sq_greedy_le_hpd hA hω
    (fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (posDef_re_diag_pos hA i))) hsol hseq
    ((isWeightedResidualGreedy_opt_iff hA b idx x).mpr hgreedy) k

/-- **Canonical optimal-weight greedy-sequence instantiation** on `greedyResidualSeq`. -/
theorem energyNorm_sq_greedyResidualSeq_opt_le_hpd
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 2)
    {b xStar : ι → 𝕜} (hsol : A *ᵥ xStar = b) (x₀ : ι → 𝕜) (k : ℕ) :
    let H := relaxedJacobiIter A (ω : 𝕜)
    let c := (ω : 𝕜) • (A.diagPart⁻¹ *ᵥ b)
    let β_opt : ι → ℝ := fun i ↦ (Real.sqrt (RCLike.re (A i i)))⁻¹
    A.energyNorm (WithLp.toLp 2 (greedyResidualSeq A H b c β_opt x₀ k - xStar)) ^ 2 ≤
      (1 - hpdOptAlpha A hA ω) ^ k * A.energyNorm (WithLp.toLp 2 (x₀ - xStar)) ^ 2 := by
  simpa only [hpdGSWAlpha_opt_eq] using energyNorm_sq_greedyResidualSeq_le_hpd hA hω
    (fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (posDef_re_diag_pos hA i))) hsol x₀ k

end GreedyHPD

end Papers.arxiv_2209_03757
