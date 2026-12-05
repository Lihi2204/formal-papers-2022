module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lukang Sun, Peter Richtárik, "A Note on the Convergence of Mirrored Stein Variational Gradient
Descent under (L_0,L_1)-Smoothness Condition", arXiv:2206.09709 (v1),
https://arxiv.org/abs/2206.09709v1. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.MetricSpace.Antilipschitz
public import Papers.arxiv_2206_09709.L0L1Smoothness
public import Papers.arxiv_2206_09709.SteinDynamics
public import Papers.arxiv_2206_09709.Witnesses

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.Instances.Matrix

/-!
# Contraction Perturbations, Jacobi Log-Determinant Expansion, and MSVGD Descent Lemma

One-step KL descent analysis for Mirrored Stein Variational Gradient Descent (MSVGD) under
`(L₀, L₁)`-smoothness, following Lukang Sun and Peter Richtárik (`arXiv:2206.09709v1`, Section 4
and Appendix A).

## Main declarations

* Contraction perturbations & Neumann bounds: `lipschitzWith_perturbation`,
  `antilipschitz_perturbation`, `bijective_id_sub_of_opNorm_fderiv_le`, `homeomorphIdSub`,
  `det_one_sub_pos_of_opNorm_lt_one`, `isUnit_det_one_sub_of_opNorm_lt_one`,
  `opNorm_inv_one_sub_le`, `opNorm_inv_one_sub_le_of_le_div`.
* Jacobi log-determinant derivatives & errata counterexamples:
  `hasDerivAt_neg_log_det_one_sub_smul`, `hasDerivAt_trace_inv_one_sub_smul_mul`,
  `trace_sq_mul_inv_one_sub_smul_le`, `exists_matrix_trace_sq_ne_hilbertSchmidtNorm_sq`,
  `not_trace_sq_eq_hilbertSchmidtNorm_sq_evalMirrored`.
* KL divergence difference along dual pushforwards:
  `klDiv_msvgdPushforward_ne_top_of_integrable`, `toReal_klDiv_msvgdPushforward_sub`.
* Path smoothness constant & RKHS descent bounds:
  `pathSmoothnessConst`, `klDiv_msvgdPushforward_evalMirrored_ne_top`,
  `klDiv_msvgdPushforward_sub_le`, `klDiv_msvgdStep_ne_top`, `klDiv_msvgdStep_sub_le`,
  `klDiv_msvgdStep_sub_le_of_le_min`, `klDiv_msvgdIter_succ_sub_le`.

## Source correspondence

* `\label{subsec:1}`, `\label{eq:ineq-op-HS}` (`arxiv.tex`):
  `bijective_id_sub_of_opNorm_fderiv_le`, `homeomorphIdSub`, `det_one_sub_pos_of_opNorm_lt_one`,
  `opNorm_inv_one_sub_le_of_le_div`, `hasDerivAt_neg_log_det_one_sub_smul`,
  `hasDerivAt_trace_inv_one_sub_smul_mul`, `trace_sq_mul_inv_one_sub_smul_le`,
  `toReal_klDiv_msvgdPushforward_sub`, `klDiv_msvgdPushforward_sub_le`.
* `\label{propl-descent-lemma}`, `\label{eq:descent-lemma}`
  (`arxiv.tex`, lines 517–528): `pathSmoothnessConst`,
  `klDiv_msvgdStep_ne_top`, `klDiv_msvgdStep_sub_le`, `klDiv_msvgdStep_sub_le_of_le_min`,
  `klDiv_msvgdIter_succ_sub_le`.

## Formalization Notes

* Line 741 of `arxiv.tex` writes `\mathrm{tr}(A²) = ‖A‖_HS²` for
  `A = J g(x) (J φ_t(x))⁻¹`. This equality fails for non-symmetric real matrices
  (`exists_matrix_trace_sq_ne_hilbertSchmidtNorm_sq`) and for genuine RKHS vector fields
  `evalMirrored ΨStar g` satisfying `IsMirrorMap`, `IsKernelBounded`, `IsL0L1Smooth`, and valid
  contraction step-size bounds (`not_trace_sq_eq_hilbertSchmidtNorm_sq_evalMirrored`); the valid
  inequality `\mathrm{tr}(A²) ≤ ‖A‖_HS²` (`trace_sq_le_hilbertSchmidtNorm_sq`) suffices for
  `trace_sq_mul_inv_one_sub_smul_le` and `\label{propl-descent-lemma}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09709

open MeasureTheory Set Filter Topology InnerProductSpace InformationTheory
open scoped Matrix Gradient ENNReal BigOperators

/-! ## Section 1: Contraction Perturbations and Matrix Neumann Bounds -/

section ContractionPerturbation

variable {d : ℕ}

private lemma norm_sub_le_of_opNorm_fderiv_le
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ v) {c : ℝ}
    (hbound : ∀ x, ‖fderiv ℝ v x‖ ≤ c) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖v x - v y‖ ≤ c * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ ↦ hv.differentiableAt) (fun z _ ↦ hbound z) (mem_univ y) (mem_univ x)

private lemma one_sub_mul_norm_le_id_sub
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ v) {c : ℝ}
    (hbound : ∀ x, ‖fderiv ℝ v x‖ ≤ c) (x y : EuclideanSpace ℝ (Fin d)) :
    (1 - c) * ‖x - y‖ ≤ ‖(x - v x) - (y - v y)‖ := by
  rw [show (x - v x) - (y - v y) = (x - y) - (v x - v y) by abel]
  linarith [norm_sub_le_of_opNorm_fderiv_le hv hbound x y, norm_sub_norm_le (x - y) (v x - v y)]

/-- A differentiable map `v : ℝ^d → ℝ^d` with `‖fderiv ℝ v x‖ ≤ c` everywhere is `c`-Lipschitz. -/
theorem lipschitzWith_perturbation
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ v) {c : ℝ}
    (hc0 : 0 ≤ c) (hbound : ∀ x, ‖fderiv ℝ v x‖ ≤ c) :
    LipschitzWith ⟨c, hc0⟩ v :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (v x) (v y) ≤ c * dist x y
    rw [dist_eq_norm, dist_eq_norm]; exact norm_sub_le_of_opNorm_fderiv_le hv hbound x y

/-- If `v : ℝ^d → ℝ^d` is differentiable with `‖fderiv ℝ v x‖ ≤ c < 1`, then `x ↦ x - v x` is
`(1 - c)⁻¹`-antilipschitz. -/
theorem antilipschitz_perturbation
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ v) {c : ℝ}
    (hc1 : c < 1) (hbound : ∀ x, ‖fderiv ℝ v x‖ ≤ c) :
    AntilipschitzWith ⟨(1 - c)⁻¹, inv_nonneg.mpr (sub_pos.mpr hc1).le⟩ (fun x ↦ x - v x) := by
  have hpos : 0 < 1 - c := sub_pos.mpr hc1
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  change ‖x - y‖ ≤ (1 - c)⁻¹ * ‖(x - v x) - (y - v y)‖
  calc ‖x - y‖ = (1 - c)⁻¹ * ((1 - c) * ‖x - y‖) := by field_simp [hpos.ne']
    _ ≤ (1 - c)⁻¹ * ‖(x - v x) - (y - v y)‖ :=
      mul_le_mul_of_nonneg_left (one_sub_mul_norm_le_id_sub hv hbound x y) (inv_nonneg.mpr hpos.le)

/-- Banach fixed-point bijectivity for contraction perturbations: if `v : ℝ^d → ℝ^d` is
differentiable with `‖fderiv ℝ v x‖ ≤ c` where `0 ≤ c < 1`, then `x ↦ x - v x` is bijective on
`ℝ^d`. -/
theorem bijective_id_sub_of_opNorm_fderiv_le
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ v) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hbound : ∀ x, ‖fderiv ℝ v x‖ ≤ c) :
    Function.Bijective (fun x ↦ x - v x) := by
  refine ⟨(antilipschitz_perturbation hv hc1 hbound).injective, fun y ↦ ?_⟩
  have hT : ContractingWith ⟨c, hc0⟩ (fun x ↦ y + v x) :=
    ⟨hc1, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      change dist (y + v x₁) (y + v x₂) ≤ c * dist x₁ x₂
      simp only [dist_eq_norm, add_sub_add_left_eq_sub]
      exact norm_sub_le_of_opNorm_fderiv_le hv hbound x₁ x₂⟩
  refine ⟨ContractingWith.fixedPoint _ hT, ?_⟩
  have hfp : y + v (ContractingWith.fixedPoint _ hT) = ContractingWith.fixedPoint _ hT :=
    hT.fixedPoint_isFixedPt
  exact (congrArg (· - v (ContractingWith.fixedPoint _ hT)) hfp.symm).trans
    (add_sub_cancel_right _ _)

/-- Global homeomorphism `x ↦ x - v x` on `ℝ^d` induced by a differentiable perturbation `v` with
`‖fderiv ℝ v x‖ ≤ c < 1`. -/
def homeomorphIdSub
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ v) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hbound : ∀ x, ‖fderiv ℝ v x‖ ≤ c) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  let e := Equiv.ofBijective (fun x ↦ x - v x)
    (bijective_id_sub_of_opNorm_fderiv_le hv hc0 hc1 hbound)
  { toEquiv := e
    continuous_toFun := continuous_id.sub hv.continuous
    continuous_invFun := by
      refine (LipschitzWith.of_dist_le_mul (K := ⟨(1 - c)⁻¹, inv_nonneg.mpr (sub_pos.mpr hc1).le⟩)
        fun y₁ y₂ ↦ ?_).continuous
      have h := (antilipschitz_perturbation hv hc1 hbound).le_mul_dist (e.symm y₁) (e.symm y₂)
      change dist (e.symm y₁) (e.symm y₂) ≤ (1 - c)⁻¹ * dist _ _ at h
      change dist (e.symm y₁) (e.symm y₂) ≤ (1 - c)⁻¹ * dist y₁ y₂
      rwa [show e.symm y₁ - v (e.symm y₁) = y₁ from e.apply_symm_apply y₁,
        show e.symm y₂ - v (e.symm y₂) = y₂ from e.apply_symm_apply y₂] at h }

@[simp, grind =]
theorem homeomorphIdSub_apply
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ v) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hbound : ∀ x, ‖fderiv ℝ v x‖ ≤ c)
    (x : EuclideanSpace ℝ (Fin d)) :
    homeomorphIdSub hv hc0 hc1 hbound x = x - v x := by rfl

private lemma one_sub_mul_norm_le_one_sub_toEuclideanCLM {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ≤ c) (u : EuclideanSpace ℝ (Fin d)) :
    (1 - c) * ‖u‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M) u‖ := by
  have hop := ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg u))
  rw [map_sub, map_one, sub_apply, one_apply_eq_self]
  linarith [norm_sub_norm_le u (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M u)]

private lemma det_one_sub_ne_zero_of_opNorm_lt_one {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ < 1) : (1 - M).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hu_ne : u ≠ 0 := fun hu0 ↦ hv_ne (funext fun i ↦
    by simpa [u] using congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i) hu0)
  have hlow := one_sub_mul_norm_le_one_sub_toEuclideanCLM
    (le_refl ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖) u
  rw [Matrix.toEuclideanCLM_toLp, hv_zero, WithLp.toLp_zero, norm_zero] at hlow
  linarith [mul_pos (sub_pos.mpr hM) (norm_pos_iff.mpr hu_ne)]

/-- If `M` is a real `d × d` matrix with Euclidean operator norm strictly less than `1`, then
`1 - M` has strictly positive determinant. -/
theorem det_one_sub_pos_of_opNorm_lt_one {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ < 1) : 0 < (1 - M).det := by
  let g : ℝ → ℝ := fun s ↦ (1 - s • M).det
  have hg_cont : Continuous g := by
    open scoped Matrix.Norms.Operator in
    exact (Matrix.contDiff_det (r := 1)).continuous.comp
      (continuous_const.sub (continuous_id.smul continuous_const))
  have hg_ne : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0 := fun s hs ↦
    det_one_sub_ne_zero_of_opNorm_lt_one <| by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans_lt (by simpa using hM)
  by_contra hnot
  have hg1_lt : g 1 < 0 := lt_of_le_of_ne (by simpa [g] using le_of_not_gt hnot)
    (hg_ne 1 (right_mem_Icc.mpr zero_le_one))
  obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' zero_le_one hg_cont.continuousOn
    ⟨hg1_lt.le, by simp [g]⟩
  exact hg_ne s hs hgs

/-- If `‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ < 1`, then `(1 - M).det` is a unit. -/
theorem isUnit_det_one_sub_of_opNorm_lt_one {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ < 1) : IsUnit (1 - M).det :=
  isUnit_iff_ne_zero.mpr (det_one_sub_pos_of_opNorm_lt_one hM).ne'

private lemma opNorm_inv_one_sub_le_of_le {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc1 : c < 1) (hM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ≤ c) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M)⁻¹‖ ≤ (1 - c)⁻¹ := by
  have hpos : 0 < 1 - c := sub_pos.mpr hc1
  have hunit : IsUnit (1 - M).det := isUnit_det_one_sub_of_opNorm_lt_one (lt_of_le_of_lt hM hc1)
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hpos.le) fun u ↦ ?_
  set w := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M)⁻¹ u
  have hw_eq : Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M) w = u := by
    change (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M) *
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M)⁻¹) u = u
    rw [← map_mul, Matrix.mul_nonsing_inv (1 - M) hunit, map_one, one_apply_eq_self]
  have hlow := hw_eq ▸ one_sub_mul_norm_le_one_sub_toEuclideanCLM hM w
  calc ‖w‖ = (1 - c)⁻¹ * ((1 - c) * ‖w‖) := by field_simp [hpos.ne']
    _ ≤ (1 - c)⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hpos.le)

/-- Neumann operator-norm bound: if `‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ < 1`, then
`‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M)⁻¹‖ ≤
  (1 - ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖)⁻¹`. -/
theorem opNorm_inv_one_sub_le {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ < 1) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M)⁻¹‖ ≤
      (1 - ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖)⁻¹ :=
  opNorm_inv_one_sub_le_of_le hM le_rfl

/-- Specialization of `opNorm_inv_one_sub_le` to `(α - 1) / α` for `1 < α`
(`\label{subsec:1}`, line 767): if `‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ≤ (α - 1) / α`,
then `‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M)⁻¹‖ ≤ α`. -/
theorem opNorm_inv_one_sub_le_of_le_div {M : Matrix (Fin d) (Fin d) ℝ} {α : ℝ}
    (hα : 1 < α) (hM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ≤ (α - 1) / α) :
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - M)⁻¹‖ ≤ α := by
  have hα_pos : 0 < α := by linarith
  have hinv : (1 - (α - 1) / α)⁻¹ = α := by field_simp [hα_pos.ne']; ring
  exact hinv ▸ opNorm_inv_one_sub_le_of_le ((div_lt_one hα_pos).mpr (by linarith)) hM

end ContractionPerturbation

/-! ## Section 2: Jacobi Log-Determinant Derivatives and Errata Counterexample -/

section JacobiLogDet

variable {d : ℕ}

/-- First derivative of `s ↦ -log det(1 - s • A)` via Jacobi's formula: whenever
`‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (t • A)‖ < 1`, the derivative at `t` equals
`((1 - t • A)⁻¹ * A).trace`. -/
theorem hasDerivAt_neg_log_det_one_sub_smul {A : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (ht : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (t • A)‖ < 1) :
    HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s • A).det) ((1 - t • A)⁻¹ * A).trace t := by
  have hdet_pos : 0 < (1 - t • A).det := det_one_sub_pos_of_opNorm_lt_one ht
  have hunit : IsUnit (1 - t • A).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  open scoped Matrix.Norms.Operator in
  have hdet_deriv : HasDerivAt (fun s : ℝ ↦ (1 - s • A).det)
      (-(1 - t • A).det * ((1 - t • A)⁻¹ * A).trace) t := by
    have hlin := ((hasDerivAt_id t).smul_const A).const_sub (1 : Matrix (Fin d) (Fin d) ℝ)
    rw [one_smul] at hlin
    have hcomp := (Matrix.differentiable_det (1 - t • A)).hasFDerivAt.comp_hasDerivAt t hlin
    have hval : fderiv ℝ Matrix.det (1 - t • A) (-A) =
        -(1 - t • A).det * ((1 - t • A)⁻¹ * A).trace := by
      rw [Matrix.fderiv_det_apply hunit (-A), Matrix.mul_neg, Matrix.trace_neg]; ring
    exact hval ▸ hcomp
  have hlog := (hdet_deriv.log hdet_pos.ne').neg
  rwa [show -((-(1 - t • A).det * ((1 - t • A)⁻¹ * A).trace) / (1 - t • A).det) =
    ((1 - t • A)⁻¹ * A).trace by field_simp [hdet_pos.ne']] at hlog

private lemma matrix_comm_inv_one_sub_smul (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (hunit : IsUnit (1 - t • A).det) : (1 - t • A)⁻¹ * A = A * (1 - t • A)⁻¹ := by
  have hcomm : (1 - t • A) * A = A * (1 - t • A) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm]
  calc (1 - t • A)⁻¹ * A
      = ((1 - t • A)⁻¹ * (A * (1 - t • A))) * (1 - t • A)⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
    _ = ((1 - t • A)⁻¹ * ((1 - t • A) * A)) * (1 - t • A)⁻¹ := by rw [hcomm]
    _ = A * (1 - t • A)⁻¹ := by
        rw [← Matrix.mul_assoc (1 - t • A)⁻¹, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]

private lemma continuous_one_sub_smul_matrix (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (fun s : ℝ ↦ (1 - s • A : Matrix (Fin d) (Fin d) ℝ)) :=
  continuous_matrix fun i j ↦ by simp only [Matrix.sub_apply, Matrix.smul_apply]; fun_prop

/-- Second derivative of `s ↦ -log det(1 - s • A)`: whenever
`‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (t • A)‖ < 1`, differentiating
`s ↦ ((1 - s • A)⁻¹ * A).trace` at `t` gives
`((A * (1 - t • A)⁻¹) * (A * (1 - t • A)⁻¹)).trace`. -/
theorem hasDerivAt_trace_inv_one_sub_smul_mul {A : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (ht : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (t • A)‖ < 1) :
    HasDerivAt (fun s : ℝ ↦ ((1 - s • A)⁻¹ * A).trace)
      (((A * (1 - t • A)⁻¹) * (A * (1 - t • A)⁻¹)).trace) t := by
  have hdet_t : (1 - t • A).det ≠ 0 := (det_one_sub_pos_of_opNorm_lt_one ht).ne'
  have hunit_t : IsUnit (1 - t • A).det := isUnit_iff_ne_zero.mpr hdet_t
  rw [hasDerivAt_iff_tendsto_slope]
  have hev : ∀ᶠ s : ℝ in 𝓝[≠] t, slope (fun u : ℝ ↦ ((1 - u • A)⁻¹ * A).trace) t s =
      (((1 - s • A)⁻¹ * A) * ((1 - t • A)⁻¹ * A)).trace := by
    have hopen : IsOpen {s : ℝ | ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (s • A)‖ < 1} :=
      isOpen_lt (by simp_rw [map_smul]; fun_prop) continuous_const
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ht), self_mem_nhdsWithin] with s hs hst
    have hunit_s : IsUnit (1 - s • A).det := isUnit_det_one_sub_of_opNorm_lt_one hs
    have hres : (1 - s • A)⁻¹ - (1 - t • A)⁻¹ =
        (s - t) • ((1 - s • A)⁻¹ * A * (1 - t • A)⁻¹) := by
      calc (1 - s • A)⁻¹ - (1 - t • A)⁻¹
          = (1 - s • A)⁻¹ * ((1 - t • A) - (1 - s • A)) * (1 - t • A)⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (1 - s • A)⁻¹ (1 - t • A),
              Matrix.mul_nonsing_inv _ hunit_t, Matrix.mul_one,
              Matrix.nonsing_inv_mul _ hunit_s, Matrix.one_mul]
        _ = (s - t) • ((1 - s • A)⁻¹ * A * (1 - t • A)⁻¹) := by
            rw [show (1 - t • A) - (1 - s • A) = (s - t) • A by ext; simp; ring,
              mul_smul_comm, smul_mul_assoc]
    rw [slope_def_field, ← Matrix.trace_sub, ← Matrix.sub_mul, hres, smul_mul_assoc,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr hst)]
  rw [tendsto_congr' hev, ← matrix_comm_inv_one_sub_smul A t hunit_t]
  have hinv_cont : ContinuousAt (fun s : ℝ ↦ (1 - s • A)⁻¹) t :=
    ContinuousAt.matrix_inv (continuous_one_sub_smul_matrix A).continuousAt hdet_t
  exact (continuous_id.matrix_trace.continuousAt.comp
    ((hinv_cont.mul continuousAt_const).mul continuousAt_const)).mono_left nhdsWithin_le_nhds

/-- Upper bound on the second derivative of `-log det(1 - t • A)` on `[0, γ]`
(`\label{subsec:1}`, lines 751–770): if `1 < α`, `t ∈ Icc 0 γ`, and
`γ * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ≤ (α - 1) / α`, then
`((A * (1 - t • A)⁻¹) * (A * (1 - t • A)⁻¹)).trace ≤ hilbertSchmidtNorm A ^ 2 * α ^ 2`. -/
theorem trace_sq_mul_inv_one_sub_smul_le {A : Matrix (Fin d) (Fin d) ℝ} {α γ t : ℝ}
    (hα : 1 < α) (ht : t ∈ Icc 0 γ)
    (hγ : γ * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖ ≤ (α - 1) / α) :
    ((A * (1 - t • A)⁻¹) * (A * (1 - t • A)⁻¹)).trace ≤ hilbertSchmidtNorm A ^ 2 * α ^ 2 := by
  have htA : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (t • A)‖ ≤ (α - 1) / α := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans hγ
  have hhs : hilbertSchmidtNorm (A * (1 - t • A)⁻¹) ≤ hilbertSchmidtNorm A * α :=
    (hilbertSchmidtNorm_mul_le A (1 - t • A)⁻¹).trans (mul_le_mul_of_nonneg_left
      (opNorm_inv_one_sub_le_of_le_div hα htA) (hilbertSchmidtNorm_nonneg A))
  exact (trace_sq_le_hilbertSchmidtNorm_sq _).trans
    ((pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hhs 2).trans_eq (mul_pow _ _ 2))

/-- Source-errata counterexample (`\label{subsec:1}`, line 741): for `A = ![![0, 1], ![-1, 0]]`,
`(A * A).trace = -2` whereas `hilbertSchmidtNorm A ^ 2 = 2`. -/
theorem exists_matrix_trace_sq_ne_hilbertSchmidtNorm_sq :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, (A * A).trace ≠ hilbertSchmidtNorm A ^ 2 := by
  refine ⟨Matrix.of ![![0, 1], ![-1, 0]], ?_⟩
  rw [hilbertSchmidtNorm_sq_eq_sum]
  simp [Matrix.trace, Fin.sum_univ_two]; norm_num

end JacobiLogDet

/-! ## Section 3: KL Divergence Difference Along Dual Contraction Pushforwards -/

section KLDifference

variable {d : ℕ}

private lemma klDiv_map_measurableEquiv_eq
    {μ π : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure π]
    (e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d)) :
    klDiv (μ.map e) π = klDiv μ (π.map e.symm) := by
  have : IsFiniteMeasure (μ.map e) := Measure.isFiniteMeasure_map μ e
  have : IsFiniteMeasure (π.map e.symm) := Measure.isFiniteMeasure_map π e.symm
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [show π = (π.map e.symm).map e by
      rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]]
    exact klDiv_map_le μ (π.map e.symm) e.measurable
  · conv_lhs => rw [show μ = (μ.map e).map e.symm by
      rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]]
    exact klDiv_map_le (μ.map e) π e.symm.measurable

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma abs_trace_le_card_mul_opNorm (B : Matrix (Fin d) (Fin d) ℝ) :
    |B.trace| ≤ (d : ℝ) * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖ := by
  rw [Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (g := fun _ ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B‖) fun i _ ↦ ?_).trans_eq (by simp))
  let ei := EuclideanSpace.basisFun (Fin d) ℝ i
  have hei : ‖ei‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i
  have hdiag : B.diag i = ⟪ei, Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B ei⟫_ℝ := by
    rw [Matrix.diag_apply, PiLp.inner_apply]; simp [ei, EuclideanSpace.basisFun_apply]
  have hop := (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B).le_opNorm ei
  rw [hei, mul_one] at hop
  exact (hdiag ▸ abs_real_inner_le_norm _ _).trans (by rw [hei, one_mul]; exact hop)

private lemma abs_neg_log_det_one_sub_le {M : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc1 : c < 1) (hM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M‖ ≤ c) :
    |-Real.log (1 - M).det| ≤ (d : ℝ) * (1 - c)⁻¹ * c := by
  have hpos : 0 < 1 - c := sub_pos.mpr hc1
  let u : ℝ → ℝ := fun s ↦ -Real.log (1 - s • M).det
  have hu_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt u (((1 - s • M)⁻¹ * M).trace) s := fun s hs ↦
    hasDerivAt_neg_log_det_one_sub_smul <| by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_mul hs.2 hM (norm_nonneg _) zero_le_one).trans_lt (by linarith)
  have hu'_bound : ∀ s ∈ Icc (0 : ℝ) 1,
      |((1 - s • M)⁻¹ * M).trace| ≤ (d : ℝ) * (1 - c)⁻¹ * c := fun s hs ↦ by
    have hsM : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (s • M)‖ ≤ c := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hs.1]
      simpa using mul_le_mul hs.2 hM (norm_nonneg _) zero_le_one
    have hmul : ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) ((1 - s • M)⁻¹ * M)‖ ≤
        (1 - c)⁻¹ * c := by
      rw [map_mul]
      exact (norm_mul_le _ _).trans
        (mul_le_mul (opNorm_inv_one_sub_le_of_le hc1 hsM) hM (norm_nonneg _)
          (inv_nonneg.mpr hpos.le))
    exact (abs_trace_le_card_mul_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg d)).trans_eq (by ring))
  simpa [u] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hu_deriv s hs).hasDerivWithinAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hu'_bound s hs)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

private lemma det_fderiv_id_sub_eq
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hv : Differentiable ℝ v)
    (x : EuclideanSpace ℝ (Fin d)) :
    (fderiv ℝ (fun y ↦ y - v y) x).det = (1 - jacobianMatrix v x).det := by
  have hfd : fderiv ℝ (fun y ↦ y - v y) x =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - jacobianMatrix v x) := by
    rw [map_sub, map_one, toEuclideanCLM_jacobianMatrix]
    exact ((hasFDerivAt_id x).sub (hv x).hasFDerivAt).fderiv
  rw [hfd, Matrix.det_toEuclideanCLM]

private lemma llr_gibbsMeasure_pushforward_sub
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_cont : Continuous V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hkl : klDiv μBar (gibbsMeasure V) ≠ ⊤)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : ContDiff ℝ 1 w)
    {γ c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hbound : ∀ x, ‖fderiv ℝ (fun y ↦ γ • w y) x‖ ≤ c) :
    let hdiff : Differentiable ℝ (fun y ↦ γ • w y) := (hw.differentiable one_ne_zero).const_smul γ
    let e := (homeomorphIdSub hdiff hc0 hc1 hbound).toMeasurableEquiv
    μBar ≪ (gibbsMeasure V).map e.symm ∧
      Integrable (fun x ↦ -Real.log (fderiv ℝ (fun y ↦ y - γ • w y) x).det) μBar ∧
      (llr μBar ((gibbsMeasure V).map e.symm) =ᵐ[μBar] fun x ↦
        llr μBar (gibbsMeasure V) x +
          (-Real.log (fderiv ℝ (fun y ↦ y - γ • w y) x).det + (V (x - γ • w x) - V x))) := by
  intro hdiff e
  let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ y - γ • w y
  set Z := ∫ y, Real.exp (-V y)
  let g₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(V x + Real.log Z)
  let g₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Real.log (fderiv ℝ φ x).det - V (φ x) - Real.log Z
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_id.sub (hw.const_smul γ)
  have hdet_pos : ∀ x, 0 < (fderiv ℝ φ x).det := fun x ↦ by
    rw [det_fderiv_id_sub_eq hdiff x]
    exact det_one_sub_pos_of_opNorm_lt_one
      (by rw [toEuclideanCLM_jacobianMatrix]; exact lt_of_le_of_lt (hbound x) hc1)
  have hπ₁_eq : gibbsMeasure V =
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g₁ x))) := by
    rw [gibbsMeasure_eq_unnormGibbsMeasure_add_log hZ, unnormGibbsMeasure_def]
  have hπ₂_eq : (gibbsMeasure V).map e.symm =
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (g₂ x))) := by
    ext s hs
    have he_pre : e.symm ⁻¹' s = φ '' s := by
      ext y; refine ⟨fun hy ↦ ⟨e.symm y, hy, (homeomorphIdSub hdiff hc0 hc1 hbound).apply_symm_apply
        y⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩
      change (homeomorphIdSub hdiff hc0 hc1 hbound).symm
        (homeomorphIdSub hdiff hc0 hc1 hbound x) ∈ s
      rwa [(homeomorphIdSub hdiff hc0 hc1 hbound).symm_apply_apply]
    rw [hπ₁_eq, Measure.map_apply e.symm.measurable hs, he_pre,
      withDensity_apply _ (he_pre ▸ hs.preimage e.symm.measurable), withDensity_apply _ hs,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
        (fun x _ ↦ (hφ_cd.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        e.injective.injOn]
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [g₁, g₂, φ]
    rw [abs_of_pos (hdet_pos x), ← Real.exp_log (hdet_pos x),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; rw [Real.log_exp]; ring
  have hlog_cont : Continuous (fun x ↦ Real.log (fderiv ℝ φ x).det) :=
    ContinuousOn.comp_continuous Real.continuousOn_log
      ((ContinuousLinearMap.contDiff_det (r := 1)).continuous.comp
        (hφ_cd.continuous_fderiv one_ne_zero)) fun x ↦ (hdet_pos x).ne'
  have hg₁_cont : Continuous g₁ := (hV_cont.add continuous_const).neg
  have hg₂_cont : Continuous g₂ :=
    (hlog_cont.sub (hV_cont.comp hφ_cd.continuous)).sub continuous_const
  have hμ_ac_π₁ : μBar ≪ gibbsMeasure V := (klDiv_ne_top_iff.mp hkl).1
  have hμ_ac_vol : μBar ≪ volume :=
    hμ_ac_π₁.trans (hπ₁_eq ▸ withDensity_absolutelyContinuous _ _)
  have hμ_ac_π₂ : μBar ≪ (gibbsMeasure V).map e.symm := hμ_ac_vol.trans
    (hπ₂_eq ▸ absolutelyContinuous_withDensity_ofReal (by fun_prop)
      (ae_of_all _ fun x ↦ Real.exp_pos (g₂ x)))
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure ((gibbsMeasure V).map e.symm) :=
    isProbabilityMeasure_map_of_measurable (gibbsMeasure V) e.symm.measurable
  have hlog_int : Integrable (fun x ↦ -Real.log (fderiv ℝ φ x).det) μBar :=
    (integrable_const ((d : ℝ) * (1 - c)⁻¹ * c)).mono' hlog_cont.neg.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, det_fderiv_id_sub_eq hdiff x]
        exact abs_neg_log_det_one_sub_le hc1
          (by rw [toEuclideanCLM_jacobianMatrix]; exact hbound x))
  refine ⟨hμ_ac_π₂, hlog_int, ?_⟩
  filter_upwards [TauCeti.llr_add_llr hμ_ac_π₁ hμ_ac_vol, TauCeti.llr_add_llr hμ_ac_π₂ hμ_ac_vol,
    hμ_ac_vol.ae_le (hπ₁_eq ▸ TauCeti.llr_withDensity_exp hg₁_cont.measurable.aemeasurable),
    hμ_ac_vol.ae_le (hπ₂_eq ▸ TauCeti.llr_withDensity_exp hg₂_cont.measurable.aemeasurable)]
    with x hx₁ hx₂ hl₁ hl₂
  simp only [Pi.add_apply] at hx₁ hx₂; dsimp only [g₁, g₂, φ] at hl₁ hl₂ ⊢; linarith

/-- Finiteness of the KL divergence after a dual contraction pushforward `msvgdPushforward w γ`:
if `klDiv μBar (gibbsMeasure V) ≠ ⊤`, `w` is `C¹` with `‖fderiv ℝ (fun y ↦ γ • w y) x‖ ≤ c < 1`,
and `x ↦ V (x - γ • w x) - V x` is `μBar`-integrable, then
`klDiv (msvgdPushforward w γ μBar) (gibbsMeasure V) ≠ ⊤`. -/
theorem klDiv_msvgdPushforward_ne_top_of_integrable
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_cont : Continuous V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hkl : klDiv μBar (gibbsMeasure V) ≠ ⊤)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : ContDiff ℝ 1 w)
    {γ c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hbound : ∀ x, ‖fderiv ℝ (fun y ↦ γ • w y) x‖ ≤ c)
    (hV_diff : Integrable (fun x ↦ V (x - γ • w x) - V x) μBar) :
    klDiv (msvgdPushforward w γ μBar) (gibbsMeasure V) ≠ ⊤ := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  let hdiff : Differentiable ℝ (fun y ↦ γ • w y) := (hw.differentiable one_ne_zero).const_smul γ
  let e := (homeomorphIdSub hdiff hc0 hc1 hbound).toMeasurableEquiv
  rw [show msvgdPushforward w γ μBar = μBar.map e by rw [msvgdPushforward_def]; rfl,
    klDiv_map_measurableEquiv_eq]
  obtain ⟨hac, hlog_int, hllr⟩ :=
    llr_gibbsMeasure_pushforward_sub hV_cont hZ hkl hw hc0 hc1 hbound
  exact klDiv_ne_top hac
    ((integrable_congr hllr).mpr ((klDiv_ne_top_iff.mp hkl).2.add (hlog_int.add hV_diff)))

/-- Exact KL divergence difference formula along a dual contraction pushforward
(`\label{subsec:1}`, lines 704–712):
`(klDiv (msvgdPushforward w γ μBar) (gibbsMeasure V)).toReal - (klDiv μBar (gibbsMeasure V)).toReal`
equals `∫ x, (-Real.log (fderiv ℝ (fun y ↦ y - γ • w y) x).det + (V (x - γ • w x) - V x)) ∂μBar`. -/
theorem toReal_klDiv_msvgdPushforward_sub
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV_cont : Continuous V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume) (hkl : klDiv μBar (gibbsMeasure V) ≠ ⊤)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : ContDiff ℝ 1 w)
    {γ c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hbound : ∀ x, ‖fderiv ℝ (fun y ↦ γ • w y) x‖ ≤ c)
    (hV_diff : Integrable (fun x ↦ V (x - γ • w x) - V x) μBar) :
    (klDiv (msvgdPushforward w γ μBar) (gibbsMeasure V)).toReal -
      (klDiv μBar (gibbsMeasure V)).toReal =
      ∫ x, (-Real.log (fderiv ℝ (fun y ↦ y - γ • w y) x).det +
        (V (x - γ • w x) - V x)) ∂μBar := by
  have : IsProbabilityMeasure (gibbsMeasure V) := isProbabilityMeasure_gibbsMeasure hZ
  let hdiff : Differentiable ℝ (fun y ↦ γ • w y) := (hw.differentiable one_ne_zero).const_smul γ
  let e := (homeomorphIdSub hdiff hc0 hc1 hbound).toMeasurableEquiv
  have : IsProbabilityMeasure ((gibbsMeasure V).map e.symm) :=
    isProbabilityMeasure_map_of_measurable (gibbsMeasure V) e.symm.measurable
  obtain ⟨hac₂, hlog_int, hllr⟩ :=
    llr_gibbsMeasure_pushforward_sub hV_cont hZ hkl hw hc0 hc1 hbound
  obtain ⟨hac₁, hllr₁_int⟩ := klDiv_ne_top_iff.mp hkl
  have hsum_int : Integrable
      (fun x ↦ -Real.log (fderiv ℝ (fun y ↦ y - γ • w y) x).det + (V (x - γ • w x) - V x))
      μBar := hlog_int.add hV_diff
  rw [show msvgdPushforward w γ μBar = μBar.map e by rw [msvgdPushforward_def]; rfl,
    klDiv_map_measurableEquiv_eq, toReal_klDiv_of_measure_eq hac₂ (by simp),
    toReal_klDiv_of_measure_eq hac₁ (by simp), integral_congr_ae hllr,
    integral_add hllr₁_int hsum_int]
  ring

end KLDifference

/-! ## Section 4: Path Smoothness Constant and One-Step RKHS Descent Bounds -/

section DescentLemma

variable {d : ℕ}

/-- Path-dependent smoothness constant `A_n = L₀ + L₁ * ∫ x, ‖∇V(x)‖ ∂μBar` from
`\label{propl-descent-lemma}` (`arxiv.tex`, line 521). -/
def pathSmoothnessConst (L₀ L₁ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  L₀ + L₁ * ∫ x, ‖gradient V x‖ ∂μBar

theorem pathSmoothnessConst_def (L₀ L₁ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    pathSmoothnessConst L₀ L₁ V = fun μBar ↦ L₀ + L₁ * ∫ x, ‖gradient V x‖ ∂μBar := by rfl

@[simp, grind =]
theorem pathSmoothnessConst_apply (L₀ L₁ : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (μBar : Measure (EuclideanSpace ℝ (Fin d))) :
    pathSmoothnessConst L₀ L₁ V μBar = L₀ + L₁ * ∫ x, ‖gradient V x‖ ∂μBar := by rfl

/-- Under `IsL0L1Smooth L₀ L₁ V`, `pathSmoothnessConst L₀ L₁ V μBar` is nonnegative. -/
theorem pathSmoothnessConst_nonneg {L₀ L₁ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : IsL0L1Smooth L₀ L₁ V) (μBar : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ pathSmoothnessConst L₀ L₁ V μBar :=
  add_nonneg hV.nonneg_L0 (mul_nonneg hV.nonneg_L1 (integral_nonneg fun _ ↦ norm_nonneg _))

private lemma scalar_taylor_two_integral_remainder {f f' f'' : ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hf : ∀ t ∈ Icc 0 γ, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc 0 γ, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc 0 γ)) :
    f γ - f 0 = γ * f' 0 + ∫ t in (0 : ℝ)..γ, (γ - t) * f'' t := by
  let G : ℝ → ℝ := fun t ↦ f t + (γ - t) * f' t
  have hG : ∀ t ∈ uIcc 0 γ, HasDerivAt G ((γ - t) * f'' t) t := by
    rw [uIcc_of_le hγ]; intro t ht
    have h2 : HasDerivAt G (f' t + ((-1) * f' t + (γ - t) * f'' t)) t :=
      (hf t ht).add (((hasDerivAt_id t).const_sub γ).mul (hf' t ht))
    rwa [show f' t + ((-1) * f' t + (γ - t) * f'' t) = (γ - t) * f'' t by ring] at h2
  have hint : IntervalIntegrable (fun t ↦ (γ - t) * f'' t) volume 0 γ :=
    ((continuousOn_const.sub continuousOn_id).mul hf''_cont).intervalIntegrable_of_Icc hγ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint
  dsimp only [G] at hftc; linarith

private lemma integrable_sub_potential_of_isL0L1Smooth {L₀ L₁ : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : IsL0L1Smooth L₀ L₁ V)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μBar]
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖) μBar)
    {w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hw : Continuous w)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hw_bound : ∀ x, ‖w x‖ ≤ M) (γ : ℝ) :
    Integrable (fun x ↦ V (x - γ • w x) - V x) μBar := by
  set Δ := |γ| * M
  have hC2 : ContDiff ℝ 2 V := hV.contDiff
  have hC1_grad : ContDiff ℝ 1 (gradient V) := hC2.gradient_right (m := 1) (by norm_num)
  have hdom : Integrable
      (fun x ↦ (‖gradient V x‖ + (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁) * Δ) * Δ) μBar :=
    ((hV_int.add ((((integrable_const L₀).add (hV_int.const_mul L₁)).mul_const _).mul_const Δ))
      |>.mul_const Δ)
  refine hdom.mono' ((hC2.continuous.comp (continuous_id.sub (hw.const_smul γ))).sub
    hC2.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  set S := Metric.closedBall x Δ
  have hxS : x ∈ S := Metric.mem_closedBall_self (mul_nonneg (abs_nonneg γ) hM_nonneg)
  have hyS : x - γ • w x ∈ S := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hw_bound x) (abs_nonneg γ)
  have hgrad_S : ∀ z ∈ S, ‖gradient V z‖ ≤
      ‖gradient V x‖ + (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁) * Δ := fun z hz ↦ by
    have hmvt_g := (convex_closedBall x Δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun y _ ↦ (hC1_grad.differentiable one_ne_zero y).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ hV.norm_fderiv_gradient_le_mul_exp (Metric.mem_closedBall.mp hy)) hxS hz
    have hzx : ‖z - x‖ ≤ Δ := Metric.mem_closedBall.mp hz
    have hK_nonneg : 0 ≤ (L₀ + L₁ * ‖gradient V x‖) * Real.exp (Δ * L₁) :=
      mul_nonneg (add_nonneg hV.nonneg_L0 (mul_nonneg hV.nonneg_L1 (norm_nonneg _)))
        (Real.exp_pos _).le
    linarith [norm_sub_norm_le (gradient V z) (gradient V x),
      mul_le_mul_of_nonneg_left hzx hK_nonneg]
  have hmvt_V := (convex_closedBall x Δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hC2.differentiable (by norm_num) z).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ by rw [LinearIsometryEquiv.norm_map]; exact hgrad_S z hz) hxS hyS
  rw [Real.norm_eq_abs] at hmvt_V
  have hyx : ‖(x - γ • w x) - x‖ ≤ Δ := Metric.mem_closedBall.mp hyS
  exact hmvt_V.trans (mul_le_mul_of_nonneg_left hyx
    (by linarith [norm_nonneg (gradient V x), hgrad_S x hxS]))

section RKHSDescent

variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
  {Ω : Set (EuclideanSpace ℝ (Fin d))} {Ψ ΨStar V : EuclideanSpace ℝ (Fin d) → ℝ}
  {K B₁ B₂ L₀ L₁ : ℝ}

private lemma opNorm_smul_jacobian_evalMirrored_le
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂)
    (g : PiLp 2 (fun _ : Fin d ↦ H₀)) {α γ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ)
    (hγ₁ : γ * (α * B₂ * d * ‖g‖) ≤ (α - 1) * K) (x : EuclideanSpace ℝ (Fin d)) :
    γ * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (jacobianMatrix (evalMirrored ΨStar g) x)‖ ≤
      (α - 1) / α ∧
    ‖fderiv ℝ (fun y ↦ γ • evalMirrored ΨStar g y) x‖ ≤ (α - 1) / α := by
  have hα_pos : 0 < α := by linarith
  have hK_pos : 0 < K := hΨ.pos_K
  have h1 : γ * ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
      (jacobianMatrix (evalMirrored ΨStar g) x)‖ ≤ (α - 1) / α := by
    rw [toEuclideanCLM_jacobianMatrix]
    refine (mul_le_mul_of_nonneg_left (hk.opNorm_fderiv_evalMirrored_le hΨ g x) hγ).trans ?_
    rw [le_div_iff₀ hα_pos]
    have hmul : γ * ((B₂ * d / K) * ‖g‖) * α * K = γ * (α * B₂ * d * ‖g‖) := by
      field_simp [hK_pos.ne']
    exact le_of_mul_le_mul_right (by linarith) hK_pos
  refine ⟨h1, ?_⟩
  have hd : HasFDerivAt (fun y ↦ γ • evalMirrored ΨStar g y)
      (γ • fderiv ℝ (evalMirrored ΨStar g) x) x :=
    (((hk.contDiff_evalMirrored hΨ g).differentiable one_ne_zero x).hasFDerivAt).const_smul γ
  rw [hd.fderiv, norm_smul, Real.norm_of_nonneg hγ, ← toEuclideanCLM_jacobianMatrix]
  exact h1

/-- Finiteness of `klDiv` after a dual pushforward along `evalMirrored ΨStar g`: under
`IsMirrorMap`, `IsKernelBounded`, `IsL0L1Smooth`, and `γ * (α * B₂ * d * ‖g‖) ≤ (α - 1) * K`
with `1 < α` and `0 ≤ γ`, `klDiv (msvgdPushforward (evalMirrored ΨStar g) γ μBar) (gibbsMeasure V)`
is finite. -/
theorem klDiv_msvgdPushforward_evalMirrored_ne_top
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    (hkl : klDiv μBar (gibbsMeasure V) ≠ ⊤) (hV_int : Integrable (fun x ↦ ‖gradient V x‖) μBar)
    (g : PiLp 2 (fun _ : Fin d ↦ H₀)) {α γ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ)
    (hγ₁ : γ * (α * B₂ * d * ‖g‖) ≤ (α - 1) * K) :
    klDiv (msvgdPushforward (evalMirrored ΨStar g) γ μBar) (gibbsMeasure V) ≠ ⊤ := by
  have hα_pos : 0 < α := by linarith
  have hw_cd : ContDiff ℝ 1 (evalMirrored ΨStar g) := hk.contDiff_evalMirrored hΨ g
  exact klDiv_msvgdPushforward_ne_top_of_integrable hV.contDiff.continuous hZ hkl hw_cd
    (div_nonneg (by linarith) hα_pos.le) ((div_lt_one hα_pos).mpr (by linarith))
    (fun x ↦ (opNorm_smul_jacobian_evalMirrored_le hΨ hk g hα hγ hγ₁ x).2)
    (integrable_sub_potential_of_isL0L1Smooth hV hV_int hw_cd.continuous
      (mul_nonneg hk.pos_B₁.le (norm_nonneg g)) (hk.norm_evalMirrored_le hΨ g) γ)

/-- General RKHS perturbation KL descent bound (`arxiv.tex`,
Remark following `\label{propl-descent-lemma}`, lines 861–868): for any `g ∈ H₀^d`, `1 < α`, and
`0 ≤ γ` satisfying `γ * (α * B₂ * d * ‖g‖) ≤ (α - 1) * K` and `γ * (B₁ * ‖g‖ * L₁) ≤ 1`,
the one-step dual KL change along `evalMirrored ΨStar g` is bounded above by
`-γ * ⟪mirroredSteinDir H₀ ΨStar V μBar, g⟫_ℝ` plus the quadratic smoothness remainder. -/
theorem klDiv_msvgdPushforward_sub_le
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {μBar : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μBar]
    (hkl : klDiv μBar (gibbsMeasure V) ≠ ⊤) (hV_int : Integrable (fun x ↦ ‖gradient V x‖) μBar)
    (g : PiLp 2 (fun _ : Fin d ↦ H₀)) {α γ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ)
    (hγ₁ : γ * (α * B₂ * d * ‖g‖) ≤ (α - 1) * K) (hγ₂ : γ * (B₁ * ‖g‖ * L₁) ≤ 1) :
    (klDiv (msvgdPushforward (evalMirrored ΨStar g) γ μBar) (gibbsMeasure V)).toReal -
      (klDiv μBar (gibbsMeasure V)).toReal ≤
      -γ * ⟪mirroredSteinDir H₀ ΨStar V μBar, g⟫_ℝ +
        γ ^ 2 / 2 * ‖g‖ ^ 2 *
          (α ^ 2 * B₂ ^ 2 * d ^ 2 / K ^ 2 +
            (Real.exp 1 - 1) * B₁ ^ 2 * pathSmoothnessConst L₀ L₁ V μBar) := by
  have hα_pos : 0 < α := by linarith
  have hK_pos : 0 < K := hΨ.pos_K
  have hc0 : 0 ≤ (α - 1) / α := div_nonneg (by linarith) hα_pos.le
  have hc1 : (α - 1) / α < 1 := (div_lt_one hα_pos).mpr (by linarith)
  have hw_cd : ContDiff ℝ 1 (evalMirrored ΨStar g) := hk.contDiff_evalMirrored hΨ g
  have hγA_le := fun x ↦ (opNorm_smul_jacobian_evalMirrored_le hΨ hk g hα hγ hγ₁ x).1
  have hbound := fun x ↦ (opNorm_smul_jacobian_evalMirrored_le hΨ hk g hα hγ hγ₁ x).2
  have hV_diff := integrable_sub_potential_of_isL0L1Smooth hV hV_int hw_cd.continuous
    (mul_nonneg hk.pos_B₁.le (norm_nonneg g)) (hk.norm_evalMirrored_le hΨ g) γ
  rw [toReal_klDiv_msvgdPushforward_sub hV.contDiff.continuous hZ hkl hw_cd hc0 hc1 hbound hV_diff]
  have hC1_grad : ContDiff ℝ 1 (gradient V) := hV.contDiff.gradient_right (m := 1) (by norm_num)
  let q_const := γ ^ 2 / 2 * ‖g‖ ^ 2
  let c_const := α ^ 2 * B₂ ^ 2 * d ^ 2 / K ^ 2
  let b_const := (Real.exp 1 - 1) * B₁ ^ 2
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      -Real.log (fderiv ℝ (fun y ↦ y - γ • evalMirrored ΨStar g y) x).det +
          (V (x - γ • evalMirrored ΨStar g x) - V x) ≤
        -γ * (⟪gradient V x, evalMirrored ΨStar g x⟫_ℝ -
            (jacobianMatrix (evalMirrored ΨStar g) x).trace) +
          (q_const * (c_const + b_const * L₀) +
            (q_const * b_const * L₁) * ‖gradient V x‖) := fun x ↦ by
    let A := jacobianMatrix (evalMirrored ΨStar g) x
    let u := evalMirrored ΨStar g x
    let f : ℝ → ℝ := fun t ↦ -Real.log (1 - t • A).det + (V (x - t • u) - V x)
    let f' : ℝ → ℝ := fun t ↦ ((1 - t • A)⁻¹ * A).trace - ⟪gradient V (x - t • u), u⟫_ℝ
    let f'' : ℝ → ℝ := fun t ↦
      ((A * (1 - t • A)⁻¹) * (A * (1 - t • A)⁻¹)).trace +
        ⟪fderiv ℝ (gradient V) (x - t • u) u, u⟫_ℝ
    have ht_lt : ∀ t ∈ Icc 0 γ, ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (t • A)‖ < 1 :=
      fun t ht ↦ by
        rw [map_smul, norm_smul, Real.norm_of_nonneg ht.1]
        exact ((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (hγA_le x)).trans_lt hc1
    have hseg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x - s • u) (-u) t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const u).const_sub x
    have hf_d1 : ∀ t ∈ Icc 0 γ, HasDerivAt f (f' t) t := fun t ht ↦ by
      have hc : HasDerivAt (fun s : ℝ ↦ V (x - s • u) - V x)
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
            (gradient V (x - t • u))) (-u)) t :=
        (((hV.contDiff.differentiable (by norm_num) (x - t • u)).hasGradientAt.hasFDerivAt)
          |>.comp_hasDerivAt t (hseg t)).sub_const (V x)
      rw [InnerProductSpace.toDual_apply_apply, inner_neg_right] at hc
      have hsum : HasDerivAt f (((1 - t • A)⁻¹ * A).trace + -⟪gradient V (x - t • u), u⟫_ℝ) t :=
        (hasDerivAt_neg_log_det_one_sub_smul (ht_lt t ht)).add hc
      rwa [← sub_eq_add_neg] at hsum
    have hf_d2 : ∀ t ∈ Icc 0 γ, HasDerivAt f' (f'' t) t := fun t ht ↦ by
      have hd2 := (((hC1_grad.differentiable one_ne_zero
        (x - t • u)).hasFDerivAt).comp_hasDerivAt t (hseg t)).inner ℝ (hasDerivAt_const t u)
      rw [map_neg, inner_neg_left, inner_zero_right, zero_add] at hd2
      have hdiff : HasDerivAt f' (((A * (1 - t • A)⁻¹) * (A * (1 - t • A)⁻¹)).trace -
          -⟪fderiv ℝ (gradient V) (x - t • u) u, u⟫_ℝ) t :=
        (hasDerivAt_trace_inv_one_sub_smul_mul (ht_lt t ht)).sub hd2
      rwa [sub_neg_eq_add] at hdiff
    have hf''_cont : ContinuousOn f'' (Icc 0 γ) := by
      have hinv_cont : ContinuousOn (fun t : ℝ ↦ (1 - t • A)⁻¹) (Icc 0 γ) := fun t ht ↦
        (ContinuousAt.matrix_inv (continuous_one_sub_smul_matrix A).continuousAt
          (det_one_sub_pos_of_opNorm_lt_one (ht_lt t ht)).ne').continuousWithinAt
      exact (continuous_id.matrix_trace.continuousOn.comp
        ((continuousOn_const.mul hinv_cont).mul (continuousOn_const.mul hinv_cont))
        (mapsTo_univ _ _)).add
        ((((hC1_grad.continuous_fderiv one_ne_zero).comp
          (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
          continuous_const).inner continuous_const).continuousOn
    have htaylor := scalar_taylor_two_integral_remainder hγ hf_d1 hf_d2 hf''_cont
    have hdet_γ : (fderiv ℝ (fun y ↦ y - γ • evalMirrored ΨStar g y) x).det =
        (1 - γ • A).det := by
      have hfd : fderiv ℝ (fun y ↦ y - γ • evalMirrored ΨStar g y) x =
          Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (1 - γ • A) := by
        have hd : HasFDerivAt (fun y ↦ y - γ • evalMirrored ΨStar g y)
            (ContinuousLinearMap.id ℝ _ - γ • fderiv ℝ (evalMirrored ΨStar g) x) x :=
          (hasFDerivAt_id x).sub (((hw_cd.differentiable one_ne_zero x).hasFDerivAt).const_smul γ)
        rw [hd.fderiv, map_sub, map_one, map_smul, toEuclideanCLM_jacobianMatrix]; rfl
      rw [hfd, Matrix.det_toEuclideanCLM]
    let C₁ : ℝ := ‖g‖ ^ 2 * c_const
    let C₂ : ℝ := ‖g‖ ^ 2 * B₁ ^ 2 * (L₀ + L₁ * ‖gradient V x‖)
    let c_exp : ℝ := B₁ * ‖g‖ * L₁
    have hf''_le : ∀ t ∈ Icc 0 γ, f'' t ≤ C₁ + C₂ * Real.exp (t * c_exp) := fun t ht ↦ by
      have h1 : ((A * (1 - t • A)⁻¹) * (A * (1 - t • A)⁻¹)).trace ≤ C₁ := by
        refine (trace_sq_mul_inv_one_sub_smul_le hα ht (hγA_le x)).trans ?_
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg A)
          (hk.hilbertSchmidtNorm_jacobianMatrix_evalMirrored_le hΨ g x) 2) (sq_nonneg α)).trans_eq
          ?_
        dsimp [C₁, c_const]; field_simp [hK_pos.ne']
      have h2 : ⟪fderiv ℝ (gradient V) (x - t • u) u, u⟫_ℝ ≤ C₂ * Real.exp (t * c_exp) := by
        have hu_le : ‖u‖ ≤ B₁ * ‖g‖ := hk.norm_evalMirrored_le hΨ g x
        have hu_sq : ‖u‖ ^ 2 ≤ B₁ ^ 2 * ‖g‖ ^ 2 := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg u) hu_le 2
        have hdist : ‖(x - t • u) - x‖ ≤ t * (B₁ * ‖g‖) := by
          rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_mul_of_nonneg_left hu_le ht.1
        have hhess := hV.norm_fderiv_gradient_le_mul_exp hdist
        have hhess_nonneg : 0 ≤ (L₀ + L₁ * ‖gradient V x‖) * Real.exp (t * (B₁ * ‖g‖) * L₁) :=
          mul_nonneg (add_nonneg hV.nonneg_L0 (mul_nonneg hV.nonneg_L1 (norm_nonneg _)))
            (Real.exp_pos _).le
        calc ⟪fderiv ℝ (gradient V) (x - t • u) u, u⟫_ℝ
            ≤ (‖fderiv ℝ (gradient V) (x - t • u)‖ * ‖u‖) * ‖u‖ :=
              (real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u))
          _ ≤ ((L₀ + L₁ * ‖gradient V x‖) * Real.exp (t * (B₁ * ‖g‖) * L₁)) *
                (B₁ ^ 2 * ‖g‖ ^ 2) := by
              rw [mul_assoc, ← sq]; exact mul_le_mul hhess hu_sq (sq_nonneg _) hhess_nonneg
          _ = C₂ * Real.exp (t * c_exp) := by
              dsimp [C₂, c_exp]; rw [show t * (B₁ * ‖g‖) * L₁ = t * (B₁ * ‖g‖ * L₁) by ring]; ring
      exact add_le_add h1 h2
    have hint_rhs1 : IntervalIntegrable (fun t ↦ (γ - t) * C₁) volume 0 γ :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 γ
    have hint_rhs2 : IntervalIntegrable (fun t ↦ C₂ * ((γ - t) * Real.exp (t * c_exp)))
        volume 0 γ :=
      (continuous_const.mul ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.mul continuous_const)))).intervalIntegrable 0 γ
    have hint_mono : ∫ t in (0 : ℝ)..γ, (γ - t) * f'' t ≤
        ∫ t in (0 : ℝ)..γ, ((γ - t) * C₁ + C₂ * ((γ - t) * Real.exp (t * c_exp))) :=
      intervalIntegral.integral_mono_on hγ
        (((continuousOn_const.sub continuousOn_id).mul hf''_cont).intervalIntegrable_of_Icc hγ)
        (hint_rhs1.add hint_rhs2) fun t ht ↦
        (mul_le_mul_of_nonneg_left (hf''_le t ht) (sub_nonneg.mpr ht.2)).trans_eq (by ring)
    have hint_c1 : ∫ t in (0 : ℝ)..γ, (γ - t) * C₁ = γ ^ 2 / 2 * C₁ := by
      have hprim : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (γ * s - s ^ 2 / 2) * C₁) ((γ - t) * C₁) t :=
        fun t ↦ by
          have ha : HasDerivAt (fun s : ℝ ↦ γ * s) γ t := by
            simpa using (hasDerivAt_id t).const_mul γ
          have hb : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
            convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
          simpa using (ha.sub hb).mul_const C₁
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t) hint_rhs1]; ring
    have hint_c2 : ∫ t in (0 : ℝ)..γ, C₂ * ((γ - t) * Real.exp (t * c_exp)) ≤
        C₂ * ((Real.exp 1 - 1) / 2 * γ ^ 2) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_sub_mul_exp_le hγ
          (mul_nonneg (mul_nonneg hk.pos_B₁.le (norm_nonneg g)) hV.nonneg_L1) hγ₂)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          (add_nonneg hV.nonneg_L0 (mul_nonneg hV.nonneg_L1 (norm_nonneg _))))
    rw [intervalIntegral.integral_add hint_rhs1 hint_rhs2, hint_c1] at hint_mono
    have hfγ_eq : -Real.log (fderiv ℝ (fun y ↦ y - γ • evalMirrored ΨStar g y) x).det +
        (V (x - γ • evalMirrored ΨStar g x) - V x) =
        γ * (A.trace - ⟪gradient V x, u⟫_ℝ) + ∫ t in (0 : ℝ)..γ, (γ - t) * f'' t := by
      simpa [f, f', u, hdet_γ] using htaylor
    rw [hfγ_eq]; dsimp only [C₁, C₂, q_const, b_const] at hint_mono hint_c2 ⊢; linarith
  obtain ⟨_, hlog_int, _⟩ :=
    llr_gibbsMeasure_pushforward_sub hV.contDiff.continuous hZ hkl hw_cd hc0 hc1 hbound
  have hstein_int : Integrable (fun x ↦ ⟪gradient V x, evalMirrored ΨStar g x⟫_ℝ -
      (jacobianMatrix (evalMirrored ΨStar g) x).trace) μBar := by
    refine ((innerSL ℝ g).integrable_comp
      (integrable_mirroredSteinIntegrand (H₀ := H₀) hΨ hk hV_int)).congr (ae_of_all _ fun x ↦ ?_)
    change ⟪g, mirroredSteinIntegrand H₀ ΨStar V x⟫_ℝ =
      ⟪gradient V x, evalMirrored ΨStar g x⟫_ℝ - (jacobianMatrix (evalMirrored ΨStar g) x).trace
    rw [PiLp.inner_apply, PiLp.inner_apply (𝕜 := ℝ), Matrix.trace]
    simp only [mirroredSteinIntegrand_apply, inner_sub_right, real_inner_smul_right,
      Finset.sum_sub_distrib, Matrix.diag_apply]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by
        rw [evalMirrored_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [hk.jacobianMatrix_evalMirrored_apply hΨ g x i i]
  let a₀ := q_const * (c_const + b_const * L₀)
  let a₁ := q_const * b_const * L₁
  have hquad_int : Integrable (fun x ↦ a₀ + a₁ * ‖gradient V x‖) μBar :=
    (integrable_const a₀).add (hV_int.const_mul a₁)
  have hmono : ∫ x, (-Real.log (fderiv ℝ (fun y ↦ y - γ • evalMirrored ΨStar g y) x).det +
        (V (x - γ • evalMirrored ΨStar g x) - V x)) ∂μBar ≤
      ∫ x, (-γ * (⟪gradient V x, evalMirrored ΨStar g x⟫_ℝ -
          (jacobianMatrix (evalMirrored ΨStar g) x).trace) +
        (a₀ + a₁ * ‖gradient V x‖)) ∂μBar :=
    integral_mono (hlog_int.add hV_diff) ((hstein_int.const_mul (-γ)).add hquad_int) hpt
  refine hmono.trans_eq ?_
  rw [integral_add (hstein_int.const_mul (-γ)) hquad_int, integral_const_mul,
    ← inner_mirroredSteinDir_eq_integral hΨ hk hV_int g,
    integral_add (integrable_const a₀) (hV_int.const_mul a₁),
    integral_const, probReal_univ, one_smul, integral_const_mul, pathSmoothnessConst_apply]
  dsimp only [a₀, a₁, q_const, c_const, b_const]; ring

private lemma klDiv_msvgdStep_eq_dual (hΨ : IsMirrorMap Ω Ψ ΨStar K)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ (interior Ω)ᶜ = 0) (γ : ℝ) :
    klDiv μ (primalGibbsMeasure ΨStar V) = klDiv (μ.map (gradient Ψ)) (gibbsMeasure V) ∧
    klDiv (msvgdStep H₀ Ψ ΨStar V γ μ) (primalGibbsMeasure ΨStar V) =
      klDiv (msvgdPushforward
        (evalMirrored ΨStar (mirroredSteinDir H₀ ΨStar V (μ.map (gradient Ψ)))) γ
        (μ.map (gradient Ψ))) (gibbsMeasure V) := by
  have : IsProbabilityMeasure (primalGibbsMeasure ΨStar V) :=
    isProbabilityMeasure_primalGibbsMeasure ΨStar hZ
  have : IsProbabilityMeasure (msvgdStep H₀ Ψ ΨStar V γ μ) :=
    isProbabilityMeasure_msvgdStep Ψ ΨStar V γ μ
  have hπ_compl := primalGibbsMeasure_compl_interior_eq_zero hΨ V
  refine ⟨?_, ?_⟩
  · rw [← map_gradient_primalGibbsMeasure hΨ V, hΨ.klDiv_map_eq hμ hπ_compl]
  · rw [← hΨ.klDiv_map_eq (msvgdStep_compl_interior_eq_zero (H₀ := H₀) hΨ V γ μ) hπ_compl,
      map_gradient_msvgdStep hΨ V γ μ, map_gradient_primalGibbsMeasure hΨ V, msvgdDualStep_def]

/-- Finiteness of the primal KL divergence after one MSVGD step `msvgdStep` under the contraction
step-size bound `γ * (α * B₂ * d * √I_MStein(μ | π)) ≤ (α - 1) * K`. -/
theorem klDiv_msvgdStep_ne_top
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ (interior Ω)ᶜ = 0)
    (hkl : klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖) (μ.map (gradient Ψ)))
    {α γ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ)
    (hγ₁ : γ * (α * B₂ * d * Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V μ)) ≤ (α - 1) * K) :
    klDiv (msvgdStep H₀ Ψ ΨStar V γ μ) (primalGibbsMeasure ΨStar V) ≠ ⊤ := by
  have : IsProbabilityMeasure (μ.map (gradient Ψ)) :=
    isProbabilityMeasure_map_of_measurable μ (TauCeti.measurable_gradient Ψ)
  obtain ⟨hkl_eq, hstep_eq⟩ := klDiv_msvgdStep_eq_dual (H₀ := H₀) hΨ hZ hμ γ
  rw [hstep_eq]; rw [sqrt_mirroredSteinInfo_eq_norm] at hγ₁
  exact klDiv_msvgdPushforward_evalMirrored_ne_top hΨ hk hV hZ (hkl_eq ▸ hkl) hV_int _ hα hγ hγ₁

/-- Path-dependent MSVGD descent lemma (`\label{propl-descent-lemma}`, lines 517–528 of
`arxiv.tex`) in
division-free step-size form (covering `L₁ = 0` and vanishing Stein discrepancy with positive step
size): one primal MSVGD step decreases the KL divergence to `primalGibbsMeasure ΨStar V` by at
least `(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V μ`. -/
theorem klDiv_msvgdStep_sub_le
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ (interior Ω)ᶜ = 0)
    (hkl : klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖) (μ.map (gradient Ψ)))
    {α γ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ)
    (hγ₁ : γ * (α * B₂ * d * Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V μ)) ≤ (α - 1) * K)
    (hγ₂ : γ * (B₁ * Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V μ) * L₁) ≤ 1)
    (hγ₃ : γ * (α ^ 2 * B₂ ^ 2 * d ^ 2 +
      K ^ 2 * (Real.exp 1 - 1) * B₁ ^ 2 *
        pathSmoothnessConst L₀ L₁ V (μ.map (gradient Ψ))) ≤ K ^ 2) :
    (klDiv (msvgdStep H₀ Ψ ΨStar V γ μ) (primalGibbsMeasure ΨStar V)).toReal -
      (klDiv μ (primalGibbsMeasure ΨStar V)).toReal ≤
      -(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V μ := by
  have : IsProbabilityMeasure (μ.map (gradient Ψ)) :=
    isProbabilityMeasure_map_of_measurable μ (TauCeti.measurable_gradient Ψ)
  have hK_pos : 0 < K := hΨ.pos_K
  obtain ⟨hkl_eq, hstep_eq⟩ := klDiv_msvgdStep_eq_dual (H₀ := H₀) hΨ hZ hμ γ
  rw [hstep_eq, hkl_eq]; rw [sqrt_mirroredSteinInfo_eq_norm] at hγ₁ hγ₂
  let g := mirroredSteinDir H₀ ΨStar V (μ.map (gradient Ψ))
  have hrem := klDiv_msvgdPushforward_sub_le hΨ hk hV hZ (hkl_eq ▸ hkl) hV_int g hα hγ hγ₁ hγ₂
  have hinner : ⟪mirroredSteinDir H₀ ΨStar V (μ.map (gradient Ψ)), g⟫_ℝ =
      mirroredSteinInfo H₀ Ψ ΨStar V μ := by
    rw [real_inner_self_eq_norm_sq, ← mirroredSteinInfo_def]
  rw [hinner, (mirroredSteinInfo_def (H₀ := H₀) Ψ ΨStar V μ).symm] at hrem
  let D := α ^ 2 * B₂ ^ 2 * d ^ 2 / K ^ 2 +
    (Real.exp 1 - 1) * B₁ ^ 2 * pathSmoothnessConst L₀ L₁ V (μ.map (gradient Ψ))
  have hγD : γ * D ≤ 1 := by
    have hKD : K ^ 2 * (γ * D) = γ * (α ^ 2 * B₂ ^ 2 * d ^ 2 +
        K ^ 2 * (Real.exp 1 - 1) * B₁ ^ 2 *
          pathSmoothnessConst L₀ L₁ V (μ.map (gradient Ψ))) := by
      dsimp only [D]; field_simp [hK_pos.ne']
    exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hK_pos)
  have hI_nonneg : 0 ≤ mirroredSteinInfo H₀ Ψ ΨStar V μ := mirroredSteinInfo_nonneg Ψ ΨStar V μ
  have hquad : γ ^ 2 / 2 * mirroredSteinInfo H₀ Ψ ΨStar V μ * D ≤
      (γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V μ := by
    rw [show γ ^ 2 / 2 * mirroredSteinInfo H₀ Ψ ΨStar V μ * D =
      (γ / 2 * mirroredSteinInfo H₀ Ψ ΨStar V μ) * (γ * D) by ring]
    exact (mul_le_mul_of_nonneg_left hγD (by positivity)).trans_eq (mul_one _)
  linarith

private lemma mul_le_of_nonneg_of_le_div {γ N D : ℝ} (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hle : γ ≤ N / D) : γ * D ≤ N := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · simpa using hN
  · exact (le_div_iff₀ hD_pos).mp hle

/-- Literal `min`-of-fractions formulation of `\label{propl-descent-lemma}` matching
`\label{eq:gamma-cond}` (`arxiv.tex`, line 519). When `0 < d`,
`0 < L₁`, and `0 < mirroredSteinInfo H₀ Ψ ΨStar V μ`, all three denominators in the minimum are
strictly positive; see `klDiv_msvgdStep_sub_le` for the division-free step-size conditions allowing
`γ > 0` when `L₁ = 0` or `mirroredSteinInfo H₀ Ψ ΨStar V μ = 0`. -/
theorem klDiv_msvgdStep_sub_le_of_le_min
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ (interior Ω)ᶜ = 0)
    (hkl : klDiv μ (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖) (μ.map (gradient Ψ)))
    {α γ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ)
    (hγ_min : γ ≤ min
      ((α - 1) * K / (α * B₂ * d * Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V μ)))
      (min (1 / (B₁ * Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V μ) * L₁))
        (K ^ 2 / (α ^ 2 * B₂ ^ 2 * d ^ 2 +
          K ^ 2 * (Real.exp 1 - 1) * B₁ ^ 2 *
            pathSmoothnessConst L₀ L₁ V (μ.map (gradient Ψ)))))) :
    (klDiv (msvgdStep H₀ Ψ ΨStar V γ μ) (primalGibbsMeasure ΨStar V)).toReal -
      (klDiv μ (primalGibbsMeasure ΨStar V)).toReal ≤
      -(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V μ := by
  have hα_pos : 0 < α := by linarith
  have hK_pos : 0 < K := hΨ.pos_K
  have hB₁_pos : 0 < B₁ := hk.pos_B₁
  have hB₂_pos : 0 < B₂ := hk.pos_B₂
  have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hA_nonneg : 0 ≤ pathSmoothnessConst L₀ L₁ V (μ.map (gradient Ψ)) :=
    pathSmoothnessConst_nonneg hV _
  have hle23 := hγ_min.trans (min_le_right _ _)
  refine klDiv_msvgdStep_sub_le hΨ hk hV hZ hμ hkl hV_int hα hγ ?_ ?_ ?_
  · exact mul_le_of_nonneg_of_le_div (mul_nonneg (by linarith) hK_pos.le) (by positivity)
      (hγ_min.trans (min_le_left _ _))
  · exact mul_le_of_nonneg_of_le_div zero_le_one
      (mul_nonneg (mul_nonneg hB₁_pos.le (Real.sqrt_nonneg _)) hV.nonneg_L1)
      (hle23.trans (min_le_left _ _))
  · exact mul_le_of_nonneg_of_le_div (sq_nonneg K) (by positivity) (hle23.trans (min_le_right _ _))

/-- Trajectory specialization of `\label{propl-descent-lemma}` along `msvgdIter`:
`(klDiv (μ_{n+1}) π).toReal - (klDiv (μ_n) π).toReal ≤ -(γ / 2) * I_MStein(μ_n | π)`. -/
theorem klDiv_msvgdIter_succ_sub_le
    (hΨ : IsMirrorMap Ω Ψ ΨStar K) (hk : IsKernelBounded H₀ Ω B₁ B₂) (hV : IsL0L1Smooth L₀ L₁ V)
    (hZ : Integrable (fun x ↦ Real.exp (-V x)) volume)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hμ₀ : μ₀ (interior Ω)ᶜ = 0) {α γ : ℝ} (n : ℕ)
    (hkl : klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V) ≠ ⊤)
    (hV_int : Integrable (fun x ↦ ‖gradient V x‖)
      ((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ)))
    (hα : 1 < α) (hγ : 0 ≤ γ)
    (hγ₁ : γ * (α * B₂ * d *
        Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n))) ≤
      (α - 1) * K)
    (hγ₂ : γ * (B₁ *
        Real.sqrt (mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n)) * L₁) ≤ 1)
    (hγ₃ : γ * (α ^ 2 * B₂ ^ 2 * d ^ 2 +
      K ^ 2 * (Real.exp 1 - 1) * B₁ ^ 2 *
        pathSmoothnessConst L₀ L₁ V
          ((msvgdIter H₀ Ψ ΨStar V γ μ₀ n).map (gradient Ψ))) ≤ K ^ 2) :
    (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ (n + 1)) (primalGibbsMeasure ΨStar V)).toReal -
      (klDiv (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) (primalGibbsMeasure ΨStar V)).toReal ≤
      -(γ / 2) * mirroredSteinInfo H₀ Ψ ΨStar V (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) := by
  have : IsProbabilityMeasure (msvgdIter H₀ Ψ ΨStar V γ μ₀ n) :=
    isProbabilityMeasure_msvgdIter Ψ ΨStar V γ μ₀ n
  rw [msvgdIter_succ]
  exact klDiv_msvgdStep_sub_le hΨ hk hV hZ
    (msvgdIter_compl_interior_eq_zero hΨ V γ hμ₀ n) hkl hV_int hα hγ hγ₁ hγ₂ hγ₃

end RKHSDescent

/-- Genuine RKHS-carrier counterexample to line 741 of `arxiv.tex`:
for the Euclidean mirror map `Ψ(θ) = ‖θ‖² / 2` (`K = 1`) on `ℝ²`, the bounded rational outer RKHS
`H₀` (`B₁ = 1, B₂ = 2`), the `(1, 0)`-smooth potential `V(x) = ‖x‖² / 2`, the RKHS vector field
`g = ![kerFeature H₀ 0, 0]`, step size `γ = 1 / 16` satisfying all contraction bounds with `α = 2`,
and `x = ![0, 1]`, the matrix `A(t) = J g(x) (1 - t • J g(x))⁻¹` satisfies `(A(t) * A(t)).trace = 0`
while `hilbertSchmidtNorm (A(t)) ^ 2 = 1 / 4 > 0` for every `t : ℝ`. -/
theorem not_trace_sq_eq_hilbertSchmidtNorm_sq_evalMirrored :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 + ‖y‖ ^ 2)⁻¹
    let H₀ := RKHS.OfKernel (RKHS.outerKernel ℝ φ)
    let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ‖θ‖ ^ 2 / 2
    let g : PiLp 2 (fun _ : Fin 2 ↦ H₀) := WithLp.toLp 2 ![kerFeature H₀ 0, 0]
    let γ : ℝ := 1 / 16
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := jacobianMatrix (evalMirrored Ψ g) x
    IsMirrorMap (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) Ψ Ψ 1 ∧
    IsKernelBounded H₀ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 1 2 ∧
    IsL0L1Smooth 1 0 Ψ ∧
    0 < γ ∧ γ * (2 * 2 * (2 : ℝ) * ‖g‖) ≤ (2 - 1) * 1 ∧ γ * (1 * ‖g‖ * 0) ≤ 1 ∧
    ∀ t : ℝ,
      ((J * (1 - t • J)⁻¹) * (J * (1 - t • J)⁻¹)).trace = 0 ∧
      hilbertSchmidtNorm (J * (1 - t • J)⁻¹) ^ 2 = 1 / 4 ∧
      ((J * (1 - t • J)⁻¹) * (J * (1 - t • J)⁻¹)).trace ≠
        hilbertSchmidtNorm (J * (1 - t • J)⁻¹) ^ 2 := by
  intro φ H₀ Ψ g γ x J
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let Kmat := RKHS.outerKernel ℝ φ
  have hscalar : ∀ u v : EuclideanSpace ℝ (Fin 2), scalarKernel H₀ u v = φ u * φ v := fun u v ↦ by
    have hk : RKHS.kernel (RKHS.OfKernel Kmat) = Kmat := RKHS.OfKernel.kernel_ofKernel
    have h1 : scalarKernel H₀ u v = RKHS.kernel H₀ u v 1 := by
      rw [scalarKernel_def, kerFeature_def, RKHS.kerFun_apply]
    rw [h1, hk]; simp [Kmat, RKHS.outerKernel_apply, mul_comm]
  have hgradΨ : gradient Ψ = id := by
    ext y
    have h := TauCeti.hasGradientAt_mul_norm_sq_add 1 0 y
    have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ 1 / 2 * ‖z‖ ^ 2 + 0) = Ψ := by
      ext z; dsimp [Ψ]; ring
    rw [hfun, one_smul] at h; rw [h.gradient]; rfl
  have heval : evalMirrored Ψ g = fun y ↦ φ y • e 0 := by
    ext y i
    rw [evalMirrored_apply, mirroredKerFeature_def, hgradΨ, id_eq]
    fin_cases i
    · change ⟪kerFeature H₀ 0, kerFeature H₀ y⟫_ℝ = _
      rw [← scalarKernel_eq_inner, hscalar]
      simp [φ, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    · change ⟪(0 : H₀), kerFeature H₀ y⟫_ℝ = _
      simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hg_norm : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; dsimp [g]
      rw [← real_inner_self_eq_norm_sq, ← scalarKernel_eq_inner, hscalar]; simp [φ]
    nlinarith [norm_nonneg g]
  have hpos_x : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hd_sq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_nsmul, two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (1 : ℝ)
  have hd_φ : HasFDerivAt φ ((ContinuousLinearMap.toSpanSingleton ℝ
      (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹)).comp ((2 : ℝ) • innerSL ℝ x)) x :=
    (hasFDerivAt_inv hpos_x.ne').comp x hd_sq
  have hd_u : HasFDerivAt (evalMirrored Ψ g)
      (((ContinuousLinearMap.toSpanSingleton ℝ (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹)).comp
        ((2 : ℝ) • innerSL ℝ x)).smulRight (e 0)) x := by
    rw [heval]; exact hd_φ.smul_const (e 0)
  have hx_norm : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; dsimp [x]; norm_num
  have hJ_eq : J = Matrix.of ![![0, -1 / 2], ![0, 0]] := by
    ext i j
    rw [show J i j = fderiv ℝ (evalMirrored Ψ g) x (e j) i from jacobianMatrix_apply _ _ i j,
      hd_u.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, hx_norm]
    fin_cases i <;> fin_cases j <;>
      simp [x, e, EuclideanSpace.basisFun_apply, EuclideanSpace.single]; norm_num
  refine ⟨isMirrorMap_halfNormSq 2, isKernelBounded_rationalOuter 2 Set.univ,
    isL0L1Smooth_half_norm_sq, by dsimp [γ]; norm_num, by rw [hg_norm]; dsimp [γ]; norm_num,
    by rw [hg_norm]; norm_num, fun t ↦ ?_⟩
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -t / 2], ![0, 1]]
  have hPQ : (1 - t • J) * Q = 1 := by
    rw [hJ_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hinv : (1 - t • J)⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hJQ : J * Q = J := by
    rw [hJ_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv, hJQ, hJ_eq]
  have htr : ((Matrix.of ![![(0 : ℝ), -1 / 2], ![0, 0]] *
      Matrix.of ![![0, -1 / 2], ![0, 0]]).trace) = 0 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have hhs : hilbertSchmidtNorm (Matrix.of ![![(0 : ℝ), -1 / 2], ![0, 0]]) ^ 2 = 1 / 4 := by
    rw [hilbertSchmidtNorm_sq_eq_sum]; simp [Fin.sum_univ_two]; norm_num
  exact ⟨htr, hhs, by rw [htr, hhs]; norm_num⟩

end DescentLemma

end Papers.arxiv_2206_09709

end
