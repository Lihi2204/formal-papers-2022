module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Alexander Gasnikov,
   and Martin Takáč, "Effects of momentum scaling for SGD", arXiv:2210.11869 (v1),
   https://arxiv.org/abs/2210.11869. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2210_11869.Inexactness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# One-Step Descent Majorants and Local Hessian Cubic Bounds

Formalization of preconditioned segment-smoothness majorants, cubic Hessian-Lipschitz majorants,
local Hessian-norm cubic bounds, and the one-step descent lemma (Section 2, Appendix B.5) of
Dmitry A. Pasechnyuk, Alexander Gasnikov, and Martin Takáč, *"Effects of momentum scaling for
SGD"* (`arXiv:2210.11869v1`).

## Main declarations

* `le_add_inner_gradient_of_segment_precondSmooth`,
  `scaledSgdStep_le_of_segment_precondSmooth`,
  `scaledSgdStep_cubic_le_of_hasLipschitzIteratedDeriv`,
  `scaledSgdStep_cubic_dualNorm_le_of_hasLipschitzIteratedDeriv`,
  `scaledSgdStep_cubic_le_of_isScaledHessianBounded`: quadratic and cubic step
  majorants in preconditioned norms.
* `IsLocalHessianCubicBounded`, `scaledSgdStep_le_sharp_descent`,
  `scaledSgdStep_le_descent_lemma`,
  `integral_scaledSgdStep_le_descent_lemma`,
  `precondDualNorm_gradient_scaledSgdStep_sub_sq_le`,
  `precondDualNorm_gradient_sub_le_of_hessian_loewnerLE`,
  `precondDualNorm_gradient_scaledSgdStep_sub_sq_le_of_hessian_loewnerLE`,
  `precondDualNorm_gradient_scaledSgdStep_sub_sq_le_of_hessian_posSemidef`:
  local Hessian-norm cubic bound, deterministic/expectation one-step descent inequalities,
  and second-order Hessian-Loewner gradient-variation bounds.

## Source correspondence

* `short_sections/onestep.tex` (lines 11–43) & `short_sections/omitted_proofs.tex` (lines 71–73):
  segment-smoothness and cubic step majorants.
* `short_sections/onestep.tex` (`\label{descent_lemma}`, lines 83–91) &
  `short_sections/omitted_proofs.tex` (lines 69–76): `IsLocalHessianCubicBounded`, sharp and
  printed one-step descent bounds, expectation descent lemma, and second-order Hessian-Loewner
  gradient-variation bounds.

## Formalization notes

None.
-/

@[expose] public section

open InnerProductSpace MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2210_11869

open Optimization

section SegmentAndCubicMajorants
variable {n : ℕ}
/-- **Preconditioned segment-smoothness majorant**: if `f` is differentiable and its gradient is
`L_t`-Lipschitz from `x` along the segment `[x, y]` with respect to `precondDualNorm P` and
`precondNorm P` (`P.PosDef`), then
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L_t / 2) * precondNorm P (y - x) ^ 2`. -/
theorem le_add_inner_gradient_of_segment_precondSmooth
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {x y : EuclideanSpace ℝ (Fin n)} {L_t : ℝ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      precondDualNorm P (gradient f (x + s • (y - x)) - gradient f x) ≤
        L_t * precondNorm P ((x + s • (y - x)) - x)) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L_t / 2) * precondNorm P (y - x) ^ 2 := by
  let C : ℝ := L_t * precondNorm P (y - x) ^ 2
  let φ : ℝ → ℝ := fun s ↦
    f (x + s • (y - x)) - f x - s * ⟪gradient f x, y - x⟫_ℝ - (C / 2) * s ^ 2
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (⟪gradient f (x + s • (y - x)) - gradient f x, y - x⟫_ℝ - C * s) s := fun s ↦ by
    have hid : HasDerivAt (fun u : ℝ ↦ u) 1 s := hasDerivAt_id s
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • (y - x)) (y - x) s := by
      simpa only [one_smul, zero_add] using (hid.smul_const (y - x)).const_add x
    have hf_s : HasFDerivAt f (toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient f (x + s • (y - x)))) (x + s • (y - x)) := by
      rw [toDual_gradient]; exact (hf (x + s • (y - x))).hasFDerivAt
    have hcomp : HasDerivAt (fun u : ℝ ↦ f (x + u • (y - x)))
        ⟪gradient f (x + s • (y - x)), y - x⟫_ℝ s := by
      simpa only [Function.comp_def, toDual_apply_apply] using hf_s.comp_hasDerivAt s hline
    have hlin : HasDerivAt (fun u : ℝ ↦ u * ⟪gradient f x, y - x⟫_ℝ)
        ⟪gradient f x, y - x⟫_ℝ s := by
      simpa only [one_mul] using hid.mul_const ⟪gradient f x, y - x⟫_ℝ
    have hquad : HasDerivAt (fun u : ℝ ↦ (C / 2) * u ^ 2) (C * s) s := by
      convert (hid.mul hid).const_mul (C / 2) using 1
      · ext u; simp [sq]
      · ring
    convert ((hcomp.sub_const (f x)).sub hlin).sub hquad using 1; rw [inner_sub_left]
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
    rw [(hderiv s).deriv, sub_nonpos]
    have hcs : ⟪gradient f (x + s • (y - x)) - gradient f x, y - x⟫_ℝ ≤
        precondDualNorm P (gradient f (x + s • (y - x)) - gradient f x) * precondNorm P (y - x) :=
      (le_abs_self _).trans (abs_inner_le_precondDualNorm_mul_precondNorm hP _ _)
    have hlip := hseg s hs_icc
    rw [add_sub_cancel_left, precondNorm_smul, abs_of_nonneg hs_icc.1] at hlip
    calc ⟪gradient f (x + s • (y - x)) - gradient f x, y - x⟫_ℝ
        ≤ (L_t * (s * precondNorm P (y - x))) * precondNorm P (y - x) :=
          hcs.trans (mul_le_mul_of_nonneg_right hlip (precondNorm_nonneg P (y - x)))
      _ = C * s := by dsimp only [C]; ring
  have h10 : φ 1 ≤ φ 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = f y - f x - ⟪gradient f x, y - x⟫_ℝ - (L_t / 2) * precondNorm P (y - x) ^ 2 := by
    simp only [φ, C, one_smul, add_sub_cancel, one_mul, one_pow]; ring
  linarith

/-- **Euclidean segment-smoothness majorant**: if `f` is differentiable and its gradient is
`L_t`-Lipschitz from `x` along `[x, y]` in Euclidean norm, then
`f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L_t / 2) * ‖y - x‖ ^ 2`. -/
theorem le_add_inner_gradient_of_segment_smooth
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    {x y : EuclideanSpace ℝ (Fin n)} {L_t : ℝ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient f (x + s • (y - x)) - gradient f x‖ ≤ L_t * ‖(x + s • (y - x)) - x‖) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + (L_t / 2) * ‖y - x‖ ^ 2 := by
  have h := le_add_inner_gradient_of_segment_precondSmooth hf
    (Matrix.PosDef.one (n := Fin n) (R := ℝ)) (x := x) (y := y) (L_t := L_t) fun s hs ↦ by
      simpa only [precondDualNorm_one, precondNorm_one] using hseg s hs
  simpa only [precondNorm_one] using h

/-- **Preconditioned segment-smoothness bound for `scaledSgdStep`**: along
`y = scaledSgdStep x η P g` (`P.PosDef`), segmentwise `L_t`-smoothness in `P`-norm implies
`f (scaledSgdStep x η P g) ≤ f x - η * ⟪gradient f x, P⁻¹ g⟫ + (L_t * η ^ 2 / 2) * ‖g‖_P^{*2}`. -/
theorem scaledSgdStep_le_of_segment_precondSmooth
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {x g : EuclideanSpace ℝ (Fin n)} {η L_t : ℝ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      precondDualNorm P (gradient f (x + s • (scaledSgdStep x η P g - x)) - gradient f x) ≤
        L_t * precondNorm P ((x + s • (scaledSgdStep x η P g - x)) - x)) :
    f (scaledSgdStep x η P g) ≤ f x - η * ⟪gradient f x, WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)⟫_ℝ +
        (L_t * η ^ 2 / 2) * precondDualNorm P g ^ 2 := by
  have hmaj := le_add_inner_gradient_of_segment_precondSmooth hf hP hseg
  rw [sq_precondNorm_scaledSgdStep_sub hP, scaledSgdStep_sub_eq, inner_neg_right,
    real_inner_smul_right] at hmaj; linarith

/-- **Euclidean segment-smoothness bound for `scaledSgdStep`** (`P = 1`): along
`y = scaledSgdStep x η 1 g`, segmentwise Euclidean `L_t`-smoothness implies
`f (scaledSgdStep x η 1 g) ≤ f x - η * ⟪gradient f x, g⟫_ℝ + (L_t * η ^ 2 / 2) * ‖g‖ ^ 2`. -/
theorem scaledSgdStep_le_of_segment_smooth
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Differentiable ℝ f)
    {x g : EuclideanSpace ℝ (Fin n)} {η L_t : ℝ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖gradient f (x + s • (scaledSgdStep x η 1 g - x)) - gradient f x‖ ≤
        L_t * ‖(x + s • (scaledSgdStep x η 1 g - x)) - x‖) :
    f (scaledSgdStep x η 1 g) ≤ f x - η * ⟪gradient f x, g⟫_ℝ + (L_t * η ^ 2 / 2) * ‖g‖ ^ 2 := by
  have h := scaledSgdStep_le_of_segment_precondSmooth hf
    (Matrix.PosDef.one (n := Fin n) (R := ℝ)) fun s hs ↦ by
      simpa only [precondDualNorm_one, precondNorm_one] using hseg s hs
  simpa only [inv_one, Matrix.one_mulVec, WithLp.toLp_ofLp, precondDualNorm_one] using h

/-- **Cubic Taylor upper bound for `scaledSgdStep`** under $M$-Lipschitz second
directional derivatives (`ContDiff ℝ 2 f`, `HasLipschitzIteratedDeriv f 2 M`, `0 ≤ η`). -/
theorem scaledSgdStep_cubic_le_of_hasLipschitzIteratedDeriv
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M : ℝ}
    (hlip : HasLipschitzIteratedDeriv f 2 M) (x : EuclideanSpace ℝ (Fin n))
    {η : ℝ} (hη : 0 ≤ η) (P : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    f (scaledSgdStep x η P g) ≤ f x - η * ⟪gradient f x, WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)⟫_ℝ +
        (η ^ 2 / 2) * precondQuad (hessianMatrix f x) (WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)) +
        (M * η ^ 3 / 6) * ‖WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)‖ ^ 3 := by
  have htay := hlip.le_highOrderTaylorPoly_add (by omega : 1 ≤ 2) hcd x (scaledSgdStep x η P g)
  have hfact : (((2 + 1 : ℕ).factorial : ℝ)) = 6 := by norm_num [Nat.factorial]
  rw [highOrderTaylorPoly_two_eq, hfact, scaledSgdStep_sub_eq, inner_neg_right,
    real_inner_smul_right, precondQuad_neg, precondQuad_smul, norm_neg, norm_smul,
    Real.norm_of_nonneg hη, mul_pow] at htay; linarith

/-- Positive definiteness of the congruent matrix `P * H⁻¹ * Pᵀ` when `P` and `H` are positive
definite. -/
theorem posDef_mul_inv_mul_transpose {P H : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hH : H.PosDef) :
    (P * H⁻¹ * Pᵀ).PosDef := by
  have hP_symm : P.IsSymm := hP.isHermitian.isSymm
  have hHinv_symm : H⁻¹.IsSymm := hH.inv.isHermitian.isSymm
  have hsymm : (P * H⁻¹ * Pᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hHinv_symm.eq, Matrix.mul_assoc]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsymm, fun v hv ↦ ?_⟩
  rw [star_trivial]
  have hPv_ne : P *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
    have h1 : P⁻¹ *ᵥ (P *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P (IsUnit.mk0 _ hP.det_pos.ne'),
        Matrix.one_mulVec]
    rw [← h1, h0, Matrix.mulVec_zero]
  have hquad : dotProduct v ((P * H⁻¹ * Pᵀ) *ᵥ v) = dotProduct (P *ᵥ v) (H⁻¹ *ᵥ (P *ᵥ v)) := by
    rw [hP_symm.eq, ← Matrix.mulVec_mulVec v (P * H⁻¹) P, ← Matrix.mulVec_mulVec (P *ᵥ v) P H⁻¹,
      ← hP_symm.dotProduct_mulVec_comm, dotProduct_comm]
  rw [hquad]; simpa only [star_trivial] using hH.inv.dotProduct_mulVec_pos hPv_ne

/-- Transformed dual-norm identity: for positive-definite `P` and `H`,
`precondDualNorm (P * H⁻¹ * Pᵀ) g ^ 2 = precondQuad H (WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp))`. -/
theorem precondDualNorm_mul_inv_mul_transpose_sq {P H : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hH : H.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    precondDualNorm (P * H⁻¹ * Pᵀ) g ^ 2 = precondQuad H (WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)) := by
  have hP_symm : P.IsSymm := hP.isHermitian.isSymm
  have hPinv_symm : P⁻¹.IsSymm := hP.inv.isHermitian.isSymm
  have hP_unit : IsUnit P.det := IsUnit.mk0 _ hP.det_pos.ne'
  have hH_unit : IsUnit H.det := IsUnit.mk0 _ hH.det_pos.ne'
  have hinv : (P * H⁻¹ * Pᵀ)⁻¹ = P⁻¹ * H * P⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    have hmul : (P * H⁻¹ * Pᵀ) * (P⁻¹ * H * P⁻¹) = P * (H⁻¹ * ((P * P⁻¹) * (H * P⁻¹))) := by
      rw [hP_symm.eq]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul, ← Matrix.mul_assoc H⁻¹ H P⁻¹,
      Matrix.nonsing_inv_mul H hH_unit, Matrix.one_mul, Matrix.mul_nonsing_inv P hP_unit]
  rw [sq_precondDualNorm (posDef_mul_inv_mul_transpose hP hH), hinv, precondQuad_def,
    precondQuad_def, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec g.ofLp (P⁻¹ * H) P⁻¹,
    ← Matrix.mulVec_mulVec (P⁻¹ *ᵥ g.ofLp) P⁻¹ H, ← hPinv_symm.dotProduct_mulVec_comm,
    dotProduct_comm]

/-- **Dual-norm form of the cubic Taylor bound** when `P` and `hessianMatrix f x` are positive
definite (`ContDiff ℝ 2 f`, `HasLipschitzIteratedDeriv f 2 M`, `0 ≤ η`). -/
theorem scaledSgdStep_cubic_dualNorm_le_of_hasLipschitzIteratedDeriv
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M : ℝ}
    (hlip : HasLipschitzIteratedDeriv f 2 M) {x : EuclideanSpace ℝ (Fin n)}
    (hH : (hessianMatrix f x).PosDef) {η : ℝ} (hη : 0 ≤ η)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (g : EuclideanSpace ℝ (Fin n)) :
    f (scaledSgdStep x η P g) ≤ f x - η * ⟪gradient f x, WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)⟫_ℝ +
        (η ^ 2 / 2) * precondDualNorm (P * (hessianMatrix f x)⁻¹ * Pᵀ) g ^ 2 +
        (M * η ^ 3 / 6) * ‖WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)‖ ^ 3 := by
  rw [precondDualNorm_mul_inv_mul_transpose_sq hP hH]
  exact scaledSgdStep_cubic_le_of_hasLipschitzIteratedDeriv hcd hlip x hη P g

/-- **Spectral-inexactness cubic upper bound for `scaledSgdStep`**: under
`IsScaledHessianBounded (hessianMatrix f x) P Δ_t` with `P.PosDef`, `ContDiff ℝ 2 f`,
`HasLipschitzIteratedDeriv f 2 M`, and `0 ≤ η`,
`f (scaledSgdStep x η P g) ≤ f x - η * ⟪gradient f x, P⁻¹ g⟫ + ((1 + Δ_t) * η ^ 2 / 2) *
  precondDualNorm P g ^ 2 + (M * η ^ 3 / 6) * ‖P⁻¹ g‖ ^ 3`. -/
theorem scaledSgdStep_cubic_le_of_isScaledHessianBounded
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M : ℝ}
    (hlip : HasLipschitzIteratedDeriv f 2 M) {x : EuclideanSpace ℝ (Fin n)}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {Δ_t : ℝ}
    (hΔ : IsScaledHessianBounded (hessianMatrix f x) P Δ_t) {η : ℝ} (hη : 0 ≤ η)
    (g : EuclideanSpace ℝ (Fin n)) :
    f (scaledSgdStep x η P g) ≤ f x - η * ⟪gradient f x, WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)⟫_ℝ +
        ((1 + Δ_t) * η ^ 2 / 2) * precondDualNorm P g ^ 2 +
        (M * η ^ 3 / 6) * ‖WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)‖ ^ 3 := by
  have hcub := scaledSgdStep_cubic_le_of_hasLipschitzIteratedDeriv hcd hlip x hη P g
  rw [isScaledHessianBounded_iff] at hΔ
  have hquad := precondQuad_le_of_loewnerLE (isSymm_hessianMatrix hcd.contDiffAt)
    (hP.isHermitian.isSymm.smul (1 + Δ_t)) hΔ (WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp))
  rw [precondQuad_smul_left, precondQuad_toLp_inv_mulVec hP] at hquad
  have hscaled := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ η ^ 2 / 2); linarith

end SegmentAndCubicMajorants

/-! ### Local Hessian-Norm Cubic Upper Bound and One-Step Descent Lemma -/

section LocalHessianCubicAndDescent

variable {n : ℕ}

/-- **Local Hessian-norm cubic upper bound**: `IsLocalHessianCubicBounded f M'` states that `f` is
globally majorized at every base point `x` and displacement `h` by its second-order Taylor
expansion plus `(M' / 6) * precondNorm (hessianMatrix f x) h ^ 3` (self-concordant-type cubic
majorization in the local Hessian seminorm $\|h\|_{\nabla^2 f(x)}$). -/
def IsLocalHessianCubicBounded (f : EuclideanSpace ℝ (Fin n) → ℝ) (M' : ℝ) : Prop :=
  ∀ x h : EuclideanSpace ℝ (Fin n),
    f (x + h) ≤ f x + ⟪gradient f x, h⟫_ℝ + (1 / 2) * precondQuad (hessianMatrix f x) h +
        (M' / 6) * precondNorm (hessianMatrix f x) h ^ 3

theorem isLocalHessianCubicBounded_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (M' : ℝ) :
    IsLocalHessianCubicBounded f M' =
      ∀ x h : EuclideanSpace ℝ (Fin n), f (x + h) ≤ f x + ⟪gradient f x, h⟫_ℝ +
          (1 / 2) * precondQuad (hessianMatrix f x) h +
          (M' / 6) * precondNorm (hessianMatrix f x) h ^ 3 := rfl

@[simp, grind =]
theorem isLocalHessianCubicBounded_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {M' : ℝ} :
    IsLocalHessianCubicBounded f M' ↔
      ∀ x h : EuclideanSpace ℝ (Fin n), f (x + h) ≤ f x + ⟪gradient f x, h⟫_ℝ +
          (1 / 2) * precondQuad (hessianMatrix f x) h +
          (M' / 6) * precondNorm (hessianMatrix f x) h ^ 3 := Iff.rfl

/-- Monotonicity of `IsLocalHessianCubicBounded` in the cubic parameter `M'`. -/
theorem IsLocalHessianCubicBounded.mono {f : EuclideanSpace ℝ (Fin n) → ℝ} {M₁' M₂' : ℝ}
    (hf : IsLocalHessianCubicBounded f M₁') (hle : M₁' ≤ M₂') :
    IsLocalHessianCubicBounded f M₂' := fun x h ↦ by
  have h1 := hf x h
  have hpow : 0 ≤ precondNorm (hessianMatrix f x) h ^ 3 :=
    pow_nonneg (precondNorm_nonneg (hessianMatrix f x) h) 3
  have hmul : (M₁' / 6) * precondNorm (hessianMatrix f x) h ^ 3 ≤
      (M₂' / 6) * precondNorm (hessianMatrix f x) h ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hpow
  linarith

/-- **Smooth strongly convex constructor for `IsLocalHessianCubicBounded`**: if `f` is
$C^2$ with $M$-Lipschitz second directional derivatives and Hessian bounded below in Loewner order
by `μ • 1` (`0 < μ`), then `IsLocalHessianCubicBounded f (M / μ ^ (3 / 2 : ℝ))`. -/
theorem isLocalHessianCubicBounded_of_hasLipschitzIteratedDeriv
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M μ : ℝ}
    (hlip : HasLipschitzIteratedDeriv f 2 M) (hμ : 0 < μ)
    (hlo : ∀ x, LoewnerLE (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) (hessianMatrix f x)) :
    IsLocalHessianCubicBounded f (M / μ ^ (3 / 2 : ℝ)) := by
  rw [isLocalHessianCubicBounded_iff]
  intro x h
  have htay := hlip.le_highOrderTaylorPoly_add (by omega : 1 ≤ 2) hcd x (x + h)
  have hfact : (((2 + 1 : ℕ).factorial : ℝ)) = 6 := by norm_num [Nat.factorial]
  rw [highOrderTaylorPoly_two_eq, add_sub_cancel_left, hfact] at htay
  have hnorm_le : √μ * ‖h‖ ≤ precondNorm (hessianMatrix f x) h := by
    have hmono := precondNorm_le_of_loewnerLE (Matrix.isSymm_one.smul μ)
      (isSymm_hessianMatrix hcd.contDiffAt) (hlo x) h
    have hsmul : precondNorm (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) h = √μ * ‖h‖ := by
      rw [precondNorm_def, precondQuad_smul_left, precondQuad_one_eq_norm_sq,
        Real.sqrt_mul hμ.le, Real.sqrt_sq (norm_nonneg h)]
    exact hsmul ▸ hmono
  have hsqrt_cub : √μ ^ 3 = μ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (μ ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hμ.le]
    norm_num
  have hcub_le : μ ^ (3 / 2 : ℝ) * ‖h‖ ^ 3 ≤ precondNorm (hessianMatrix f x) h ^ 3 := by
    calc μ ^ (3 / 2 : ℝ) * ‖h‖ ^ 3 = (√μ * ‖h‖) ^ 3 := by rw [mul_pow, hsqrt_cub]
      _ ≤ precondNorm (hessianMatrix f x) h ^ 3 :=
          pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg μ) (norm_nonneg h)) hnorm_le 3
  have hrpow_pos : 0 < μ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hμ (3 / 2 : ℝ)
  have hrem : (M / 6) * ‖h‖ ^ 3 ≤
      (M / μ ^ (3 / 2 : ℝ) / 6) * precondNorm (hessianMatrix f x) h ^ 3 := by
    have hscaled := mul_le_mul_of_nonneg_left hcub_le
      (div_nonneg (div_nonneg hlip.nonneg hrpow_pos.le) (by norm_num : (0 : ℝ) ≤ 6))
    have hlhs : (M / μ ^ (3 / 2 : ℝ) / 6) * (μ ^ (3 / 2 : ℝ) * ‖h‖ ^ 3) = (M / 6) * ‖h‖ ^ 3 := by
      field_simp [hrpow_pos.ne']
    linarith
  linarith

private noncomputable def euclidCoord (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma euclidCoord_apply (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclidCoord i x = x.ofLp i := by simp [euclidCoord, EuclideanSpace.inner_single_left]

/-- **Quadratic constructor for `IsLocalHessianCubicBounded`**: for any
positive-semidefinite matrix `Q : Matrix (Fin n) (Fin n) ℝ`, linear term `b`, and scalar `c`, the
quadratic objective `f x = (1 / 2) * precondQuad Q x + ⟪b, x⟫_ℝ + c` satisfies
`IsLocalHessianCubicBounded f 0` (and hence `IsLocalHessianCubicBounded f M'` for all `0 ≤ M'`). -/
theorem isLocalHessianCubicBounded_quadratic {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    IsLocalHessianCubicBounded (fun x ↦ (1 / 2) * precondQuad Q x + ⟪b, x⟫_ℝ + c) 0 := by
  have hQ_symm : Q.IsSymm := hQ.isHermitian.isSymm
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2) * precondQuad Q x + ⟪b, x⟫_ℝ + c
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ∑ i : Fin n, ∑ j : Fin n, Q i j • (euclidCoord j).smulRight (EuclideanSpace.single i (1 : ℝ))
  have hL_apply : ∀ x : EuclideanSpace ℝ (Fin n), L x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := fun x ↦ by
    ext k
    simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, euclidCoord_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Pi.smul_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    have houter : ∀ i : Fin n,
        (∑ j : Fin n, Q i j * (x.ofLp j * if k = i then (1 : ℝ) else 0)) =
          if k = i then ∑ j : Fin n, Q i j * x.ofLp j else 0 := fun i ↦ by
      by_cases hki : k = i <;> simp [hki, Finset.sum_const_zero]
    simp_rw [houter, Finset.sum_ite_eq, Finset.mem_univ]; simp
  have hf_expand : ∀ x h : EuclideanSpace ℝ (Fin n),
      f (x + h) - f x - ⟪L x + b, h⟫_ℝ = (1 / 2) * precondQuad Q h := fun x h ↦ by
    have hpol := precondQuad_sub_eq hQ_symm x (-h)
    rw [sub_neg_eq_add, WithLp.ofLp_neg, Matrix.mulVec_neg, WithLp.toLp_neg, inner_neg_right,
      precondQuad_neg] at hpol
    have hinner_symm : ⟪x, WithLp.toLp 2 (Q *ᵥ h.ofLp)⟫_ℝ = ⟪L x, h⟫_ℝ := by
      rw [hL_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [dotProduct_comm, ← hQ_symm.dotProduct_mulVec_comm]
    dsimp only [f]; rw [inner_add_right, inner_add_left]; linarith
  have hfd1 : ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt f (toDual ℝ (EuclideanSpace ℝ (Fin n)) (L x + b)) x := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hL1_pos : 0 < ‖L‖ + 1 := by linarith [norm_nonneg L]
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) (div_pos hε hL1_pos)]
      with h hh
    rw [mem_ball_zero_iff] at hh
    have hsub : f (x + h) - f x - (toDual ℝ (EuclideanSpace ℝ (Fin n)) (L x + b)) h =
        (1 / 2) * precondQuad Q h := by rw [toDual_apply_apply]; exact hf_expand x h
    rw [hsub, Real.norm_eq_abs, precondQuad_eq_inner, ← hL_apply h, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hcs : |⟪h, L h⟫_ℝ| ≤ ‖h‖ * (‖L‖ * ‖h‖) :=
      (abs_real_inner_le_norm h (L h)).trans
        (mul_le_mul_of_nonneg_left (L.le_opNorm h) (norm_nonneg h))
    have hh_le : (‖L‖ + 1) * ‖h‖ ≤ ε := by have := (lt_div_iff₀ hL1_pos).mp hh; linarith
    nlinarith [norm_nonneg h, norm_nonneg L]
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin n), gradient f x = L x + b := fun x ↦
    (toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by rw [toDual_gradient, (hfd1 x).fderiv])
  have hhess : ∀ x : EuclideanSpace ℝ (Fin n), hessianMatrix f x = Q := fun x ↦ by
    let D := (toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
    have hfderiv_eq : fderiv ℝ f = fun y ↦ (D.comp L) y + D b := by
      ext y v; rw [(hfd1 y).fderiv]; simp [D]
    have hfd2 : HasFDerivAt (fderiv ℝ f) (D.comp L) x := by
      rw [hfderiv_eq]
      convert (D.comp L).hasFDerivAt.add (hasFDerivAt_const (D b) x) using 1
      ext y v; simp
    ext p q
    rw [hessianMatrix_apply, iteratedFDeriv_two_apply, hfd2.fderiv]
    change (toDual ℝ (EuclideanSpace ℝ (Fin n)) (L (EuclideanSpace.single p 1)))
      (EuclideanSpace.single q 1) = Q p q
    rw [toDual_apply_apply, hL_apply, EuclideanSpace.inner_single_right, one_mul,
      starRingEnd_apply, star_trivial, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single p (fun j _ hjp ↦ by simp [EuclideanSpace.single, hjp])
        (fun hp ↦ False.elim (hp (Finset.mem_univ p)))]
    simp [EuclideanSpace.single, hQ_symm.apply q p]
  rw [isLocalHessianCubicBounded_iff]
  intro x h
  have h1 := hf_expand x h
  rw [hgrad x, hhess x, zero_div, zero_mul, add_zero]
  change f (x + h) ≤ f x + ⟪L x + b, h⟫_ℝ + (1 / 2) * precondQuad Q h
  linarith

/-- Nonnegative-parameter corollary of `isLocalHessianCubicBounded_quadratic`. -/
theorem isLocalHessianCubicBounded_quadratic_of_nonneg {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) {M' : ℝ} (hM' : 0 ≤ M') :
    IsLocalHessianCubicBounded (fun x ↦ (1 / 2) * precondQuad Q x + ⟪b, x⟫_ℝ + c) M' :=
  (isLocalHessianCubicBounded_quadratic hQ b c).mono hM'

section DescentLemma

variable [NeZero n]

/-- **Sharp one-step descent bound** under `IsLocalHessianCubicBounded` and diagonal
momentum preconditioning `P_t = momentumPrecondStep β_t (Matrix.diagonal p_prev) (Matrix.diagonal
d_diag)`. -/
theorem scaledSgdStep_le_sharp_descent
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 ≤ M')
    {p_prev d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i)
    {β_t σ η_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1) (hσ : 0 ≤ 1 + σ) (hη : 0 ≤ η_t)
    {x_t : EuclideanSpace ℝ (Fin n)} (g_t : EuclideanSpace ℝ (Fin n))
    (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • Matrix.diagonal d_diag)) :
    let P_prev := Matrix.diagonal p_prev
    let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t
    let χ_t := precondChi P_prev d_t
    f (scaledSgdStep x_t η_t P_t g_t) ≤
      f x_t - (η_t / 2) * precondDualNorm P_t (gradient f x_t) ^ 2 +
        (η_t / 2) * (η_t * (1 + σ) / (1 - β_t * χ_t) - 1) * precondDualNorm P_t g_t ^ 2 +
        (η_t / 2) * precondDualNorm P_t (g_t - gradient f x_t) ^ 2 +
        (M' * η_t ^ 3 / 6) * ((1 + σ) / (1 - β_t * χ_t)) ^ (3 / 2 : ℝ) *
          precondDualNorm P_t g_t ^ 3 := by
  dsimp only
  let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
  let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
  let c : ℝ := (1 + σ) / (1 - β_t * χ_t)
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (P_t⁻¹ *ᵥ g_t.ofLp)
  have hP_prev_pd : P_prev.PosDef := Matrix.posDef_diagonal_iff.mpr hp
  have hd_pd : d_t.PosDef := Matrix.posDef_diagonal_iff.mpr hd
  have hPt_pd : P_t.PosDef := posDef_momentumPrecondStep hβ0 hβ1 hP_prev_pd hd_pd
  have hchi_lt : χ_t < 1 := precondChi_lt_one
    (fun i ↦ by simpa [P_prev] using hp i) (fun i ↦ by simpa [d_t] using hd i)
  have hβchi_le_β : β_t * χ_t ≤ β_t :=
    (mul_le_mul_of_nonneg_left hchi_lt.le hβ0).trans_eq (mul_one β_t)
  have hβchi_lt : β_t * χ_t < 1 := by
    rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
    · simp
    · exact (mul_lt_mul_of_pos_left hchi_lt hβ_pos).trans_le (by linarith)
  have hdenom_pos : 0 < 1 - β_t * χ_t := sub_pos.mpr hβchi_lt
  have hc_nonneg : 0 ≤ c := div_nonneg hσ hdenom_pos.le
  have hrel := isPrecondRelBounded_momentumPrecondStep_diagonal hp hd hβ0
  have hmin_eq : min (β_t * χ_t) β_t = β_t * χ_t := min_eq_left hβchi_le_β
  have hmin_lt : min (β_t * χ_t) β_t < 1 := hmin_eq.symm ▸ hβchi_lt
  have hscaled_H := isScaledHessianBounded_hessianMatrix_momentumPrecondStep
    hβ0 hmin_lt hP_prev_pd.posSemidef hd_pd hrel.1 hσ hH_d
  rw [hmin_eq, isScaledHessianBounded_iff,
    show 1 + ((1 + σ) / (1 - β_t * χ_t) - 1) = c by dsimp only [c]; ring] at hscaled_H
  have hH_symm : (hessianMatrix f x_t).IsSymm := isSymm_hessianMatrix hcd.contDiffAt
  have hcPt_symm : (c • P_t).IsSymm := hPt_pd.isHermitian.isSymm.smul c
  have hquad_le : precondQuad (hessianMatrix f x_t) v ≤ c * precondDualNorm P_t g_t ^ 2 := by
    have hq := precondQuad_le_of_loewnerLE hH_symm hcPt_symm hscaled_H v
    rwa [precondQuad_smul_left, precondQuad_toLp_inv_mulVec hPt_pd] at hq
  have hnorm_le : precondNorm (hessianMatrix f x_t) v ≤ √c * precondDualNorm P_t g_t := by
    have hn := precondNorm_le_of_loewnerLE hH_symm hcPt_symm hscaled_H v
    have hsmul : precondNorm (c • P_t) v = √c * precondDualNorm P_t g_t := by
      rw [precondNorm_def, precondQuad_smul_left, Real.sqrt_mul hc_nonneg, ← precondNorm_def,
        precondNorm_toLp_inv_mulVec hPt_pd]
    exact hn.trans_eq hsmul
  have hsqrt_cub : √c ^ 3 = c ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (c ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hc_nonneg]
    norm_num
  have hcub_norm_le : precondNorm (hessianMatrix f x_t) v ^ 3 ≤
      c ^ (3 / 2 : ℝ) * precondDualNorm P_t g_t ^ 3 := by
    calc precondNorm (hessianMatrix f x_t) v ^ 3
        ≤ (√c * precondDualNorm P_t g_t) ^ 3 := pow_le_pow_left₀ (precondNorm_nonneg _ v) hnorm_le 3
      _ = c ^ (3 / 2 : ℝ) * precondDualNorm P_t g_t ^ 3 := by rw [mul_pow, hsqrt_cub]
  have hstep := hcub x_t (scaledSgdStep x_t η_t P_t g_t - x_t)
  rw [add_sub_cancel, scaledSgdStep_sub_eq, inner_neg_right, real_inner_smul_right,
    precondQuad_neg, precondQuad_smul, precondNorm_neg, precondNorm_smul, abs_of_nonneg hη,
    mul_pow] at hstep
  have hpol := neg_mul_inner_toLp_inv_mulVec hPt_pd (gradient f x_t) g_t η_t
  have hq_scaled := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ (1 / 2 : ℝ) * η_t ^ 2)
  have hc_scaled := mul_le_mul_of_nonneg_left hcub_norm_le (by positivity : 0 ≤ (M' / 6) * η_t ^ 3)
  have hrhs_eq : (η_t / 2) * (η_t * (1 + σ) / (1 - β_t * χ_t) - 1) * precondDualNorm P_t g_t ^ 2 =
      -(η_t / 2) * precondDualNorm P_t g_t ^ 2 +
        (1 / 2) * η_t ^ 2 * (c * precondDualNorm P_t g_t ^ 2) := by dsimp only [c]; ring
  linarith

/-- **One-step Descent Lemma (pointwise form)**: under `IsLocalHessianCubicBounded`
and diagonal momentum preconditioning `P_t = momentumPrecondStep β_t (Matrix.diagonal p_prev)
(Matrix.diagonal d_diag)`, every stochastic gradient realization `g_t` and next momentum parameter
`β_next ∈ [0, 1]` satisfies the full variance- and smoothness-penalized one-step bound. -/
theorem scaledSgdStep_le_descent_lemma
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 ≤ M')
    {p_prev d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i)
    {β_t β_next σ η_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1)
    (hβ_next0 : 0 ≤ β_next) (hβ_next1 : β_next ≤ 1) (hσ : 0 ≤ 1 + σ) (hη : 0 ≤ η_t)
    {x_t : EuclideanSpace ℝ (Fin n)} (g_t : EuclideanSpace ℝ (Fin n))
    (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • Matrix.diagonal d_diag)) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t; let κ_t := precondKappa P_prev d_t
    let χ_t := precondChi P_prev d_t
    f (scaledSgdStep x_t η_t P_t g_t) ≤
      f x_t - (η_t / 2) * precondDualNorm P_t (gradient f x_t) ^ 2 +
        (η_t / 2) * ((η_t * (1 + σ) / (1 - β_t * χ_t)) ^ 2 +
          η_t * (1 + σ) / (1 - β_t * χ_t) - 1) * precondDualNorm P_t g_t ^ 2 +
        (η_t / 2) * (1 + (1 - β_next) * β_t / (1 / κ_t + β_t * β_next)) *
          precondDualNorm P_t (g_t - gradient f x_t) ^ 2 +
        (M' * η_t ^ 3 / 6) * ((1 + σ) / (1 - β_t * χ_t)) ^ (3 / 2 : ℝ) *
          precondDualNorm P_t g_t ^ 3 := by
  dsimp only
  let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
  let P_t := momentumPrecondStep β_t P_prev d_t; let κ_t := precondKappa P_prev d_t
  let χ_t := precondChi P_prev d_t
  have hsharp := scaledSgdStep_le_sharp_descent hcd hcub hM' hp hd hβ0 hβ1 hσ hη g_t hH_d
  dsimp only at hsharp
  have hextra_g : 0 ≤ (η_t / 2) * (η_t * (1 + σ) / (1 - β_t * χ_t)) ^ 2 *
      precondDualNorm P_t g_t ^ 2 := by positivity
  have hpen_nonneg : 0 ≤ (1 - β_next) * β_t / (1 / κ_t + β_t * β_next) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hβ_next1) hβ0)
      (add_nonneg (one_div_nonneg.mpr (precondKappa_nonneg P_prev d_t))
        (mul_nonneg hβ0 hβ_next0))
  have hextra_var : 0 ≤ (η_t / 2) * ((1 - β_next) * β_t / (1 / κ_t + β_t * β_next)) *
      precondDualNorm P_t (g_t - gradient f x_t) ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) hpen_nonneg) (sq_nonneg _)
  linarith

/-- **One-step Descent Lemma (expectation form)**: on any probability space `(Ω, μ)`
(`[IsProbabilityMeasure μ]`), taking expectations over a random stochastic gradient `g_t : Ω →
EuclideanSpace ℝ (Fin n)` preserves the one-step descent inequality. -/
theorem integral_scaledSgdStep_le_descent_lemma
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 ≤ M')
    {p_prev d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i)
    {β_t β_next σ η_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1)
    (hβ_next0 : 0 ≤ β_next) (hβ_next1 : β_next ≤ 1) (hσ : 0 ≤ 1 + σ) (hη : 0 ≤ η_t)
    {x_t : EuclideanSpace ℝ (Fin n)} (g_t : Ω → EuclideanSpace ℝ (Fin n))
    (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • Matrix.diagonal d_diag))
    (hint_f : Integrable (fun ω ↦ f (scaledSgdStep x_t η_t
      (momentumPrecondStep β_t (Matrix.diagonal p_prev) (Matrix.diagonal d_diag)) (g_t ω))) μ)
    (hint_g2 : Integrable (fun ω ↦ precondDualNorm
      (momentumPrecondStep β_t (Matrix.diagonal p_prev) (Matrix.diagonal d_diag))
      (g_t ω) ^ 2) μ)
    (hint_var : Integrable (fun ω ↦ precondDualNorm
      (momentumPrecondStep β_t (Matrix.diagonal p_prev) (Matrix.diagonal d_diag))
      (g_t ω - gradient f x_t) ^ 2) μ)
    (hint_g3 : Integrable (fun ω ↦ precondDualNorm
      (momentumPrecondStep β_t (Matrix.diagonal p_prev) (Matrix.diagonal d_diag))
      (g_t ω) ^ 3) μ) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t; let κ_t := precondKappa P_prev d_t
    let χ_t := precondChi P_prev d_t
    ∫ ω, f (scaledSgdStep x_t η_t P_t (g_t ω)) ∂μ ≤
      f x_t - (η_t / 2) * precondDualNorm P_t (gradient f x_t) ^ 2 +
        (η_t / 2) * ((η_t * (1 + σ) / (1 - β_t * χ_t)) ^ 2 +
          η_t * (1 + σ) / (1 - β_t * χ_t) - 1) * (∫ ω, precondDualNorm P_t (g_t ω) ^ 2 ∂μ) +
        (η_t / 2) * (1 + (1 - β_next) * β_t / (1 / κ_t + β_t * β_next)) *
          (∫ ω, precondDualNorm P_t (g_t ω - gradient f x_t) ^ 2 ∂μ) +
        (M' * η_t ^ 3 / 6) * ((1 + σ) / (1 - β_t * χ_t)) ^ (3 / 2 : ℝ) *
          (∫ ω, precondDualNorm P_t (g_t ω) ^ 3 ∂μ) := by
  dsimp only
  set P_prev := Matrix.diagonal p_prev; set d_t := Matrix.diagonal d_diag
  set P_t := momentumPrecondStep β_t P_prev d_t
  let c₀ : ℝ := f x_t - (η_t / 2) * precondDualNorm P_t (gradient f x_t) ^ 2
  let c₁ : ℝ := (η_t / 2) * ((η_t * (1 + σ) / (1 - β_t * precondChi P_prev d_t)) ^ 2 +
    η_t * (1 + σ) / (1 - β_t * precondChi P_prev d_t) - 1)
  let c₂ : ℝ := (η_t / 2) *
    (1 + (1 - β_next) * β_t / (1 / precondKappa P_prev d_t + β_t * β_next))
  let c₃ : ℝ := (M' * η_t ^ 3 / 6) *
    ((1 + σ) / (1 - β_t * precondChi P_prev d_t)) ^ (3 / 2 : ℝ)
  have hint_01 : Integrable (fun ω ↦ c₀ + c₁ * precondDualNorm P_t (g_t ω) ^ 2) μ :=
    (integrable_const c₀).add (hint_g2.const_mul c₁)
  have hint_012 : Integrable (fun ω ↦ (c₀ + c₁ * precondDualNorm P_t (g_t ω) ^ 2) +
      c₂ * precondDualNorm P_t (g_t ω - gradient f x_t) ^ 2) μ :=
    hint_01.add (hint_var.const_mul c₂)
  have hint_rhs : Integrable (fun ω ↦ ((c₀ + c₁ * precondDualNorm P_t (g_t ω) ^ 2) +
      c₂ * precondDualNorm P_t (g_t ω - gradient f x_t) ^ 2) +
      c₃ * precondDualNorm P_t (g_t ω) ^ 3) μ := hint_012.add (hint_g3.const_mul c₃)
  have hmono := integral_mono hint_f hint_rhs fun ω ↦
    scaledSgdStep_le_descent_lemma hcd hcub hM' hp hd hβ0 hβ1 hβ_next0 hβ_next1 hσ hη (g_t ω) hH_d
  rw [integral_add hint_012 (hint_g3.const_mul c₃), integral_add hint_01 (hint_var.const_mul c₂),
    integral_add (integrable_const c₀) (hint_g2.const_mul c₁), integral_const, probReal_univ,
    one_smul, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  exact hmono

/-- **Preconditioned gradient-variation step bound**: if the gradient change across
`scaledSgdStep x_t η_t P_t g_t` is `((1 + σ) / (1 - β_t * χ_t))`-Lipschitz in `P_t`-norm, then
`precondDualNorm P_t (gradient f x_{t+1} - gradient f x_t) ^ 2 ≤ η_t ^ 2 * ((1 + σ) / (1 - β_t *
  χ_t)) ^ 2 * precondDualNorm P_t g_t ^ 2`. -/
theorem precondDualNorm_gradient_scaledSgdStep_sub_sq_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p_prev d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i)
    {β_t σ η_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1) {x_t g_t : EuclideanSpace ℝ (Fin n)}
    (hlip_step :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
      precondDualNorm P_t (gradient f (scaledSgdStep x_t η_t P_t g_t) - gradient f x_t) ≤
        ((1 + σ) / (1 - β_t * χ_t)) * precondNorm P_t (scaledSgdStep x_t η_t P_t g_t - x_t)) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
    precondDualNorm P_t (gradient f (scaledSgdStep x_t η_t P_t g_t) - gradient f x_t) ^ 2 ≤
      η_t ^ 2 * ((1 + σ) / (1 - β_t * χ_t)) ^ 2 * precondDualNorm P_t g_t ^ 2 := by
  dsimp only at hlip_step ⊢
  let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
  let P_t := momentumPrecondStep β_t P_prev d_t
  have hPt_pd : P_t.PosDef := posDef_momentumPrecondStep hβ0 hβ1
    (Matrix.posDef_diagonal_iff.mpr hp) (Matrix.posDef_diagonal_iff.mpr hd)
  rw [precondNorm_scaledSgdStep_sub hPt_pd] at hlip_step
  have hsq := pow_le_pow_left₀ (precondDualNorm_nonneg P_t _) hlip_step 2
  have hrhs : (((1 + σ) / (1 - β_t * precondChi P_prev d_t)) *
      (|η_t| * precondDualNorm P_t g_t)) ^ 2 =
      η_t ^ 2 * ((1 + σ) / (1 - β_t * precondChi P_prev d_t)) ^ 2 *
        precondDualNorm P_t g_t ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
  exact hsq.trans_eq hrhs

end DescentLemma

private lemma dotProduct_mulVec_le_of_loewnerLE {H P : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (hP : P.PosDef) {L_P : ℝ} (hL : 0 ≤ L_P)
    (hlo : LoewnerLE (-(L_P • P)) H) (hhi : LoewnerLE H (L_P • P))
    (v h : EuclideanSpace ℝ (Fin n)) :
    dotProduct v.ofLp (H *ᵥ h.ofLp) ≤ L_P * precondNorm P h * precondNorm P v := by
  by_cases hh : h = 0; · simp [hh]
  by_cases hv : v = 0; · simp [hv]
  have hP_symm : P.IsSymm := hP.isHermitian.isSymm
  have ha : 0 < precondNorm P h :=
    lt_of_le_of_ne (precondNorm_nonneg P h) (Ne.symm ((precondNorm_eq_zero_iff hP).not.mpr hh))
  have hb : 0 < precondNorm P v :=
    lt_of_le_of_ne (precondNorm_nonneg P v) (Ne.symm ((precondNorm_eq_zero_iff hP).not.mpr hv))
  let u := precondNorm P h • v; let w := precondNorm P v • h
  have hHsub := precondQuad_sub_eq hH u w; have hHadd := precondQuad_sub_eq hH u (-w)
  have hPsub := precondQuad_sub_eq hP_symm u w; have hPadd := precondQuad_sub_eq hP_symm u (-w)
  rw [sub_neg_eq_add, WithLp.ofLp_neg, Matrix.mulVec_neg, WithLp.toLp_neg, inner_neg_right,
    precondQuad_neg] at hHadd hPadd
  have hinnerH : ⟪u, WithLp.toLp 2 (H *ᵥ w.ofLp)⟫_ℝ = dotProduct u.ofLp (H *ᵥ w.ofLp) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
  have hup := precondQuad_le_of_loewnerLE hH (hP_symm.smul L_P) hhi (u + w)
  have hdn := precondQuad_le_of_loewnerLE
    (by rw [Matrix.IsSymm, Matrix.transpose_neg, (hP_symm.smul L_P).eq]) hH hlo (u - w)
  rw [precondQuad_smul_left] at hup
  rw [show precondQuad (-(L_P • P)) (u - w) = -(L_P * precondQuad P (u - w)) by
    simp [precondQuad_def, Matrix.neg_mulVec, Matrix.smul_mulVec]] at hdn
  have h2 : 2 * dotProduct u.ofLp (H *ᵥ w.ofLp) ≤ L_P * (precondQuad P u + precondQuad P w) := by
    nlinarith
  rw [show u = precondNorm P h • v from rfl, show w = precondNorm P v • h from rfl,
    WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul, smul_eq_mul, precondQuad_smul, precondQuad_smul, ← sq_precondNorm hP.posSemidef v,
    ← sq_precondNorm hP.posSemidef h] at h2; nlinarith [mul_pos ha hb]

private lemma fderiv_fderiv_eq_dotProduct_hessianMatrix
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) (z h v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ f) z h v = dotProduct v.ofLp (hessianMatrix f z *ᵥ h.ofLp) := by
  have hdecomp : ∀ u : EuclideanSpace ℝ (Fin n),
      u = ∑ i : Fin n, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := fun u ↦ by
    ext k; simp [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  have hsymm := isSymm_hessianMatrix (f := f) (x := z) hcd.contDiffAt
  conv_lhs => rw [hdecomp h, hdecomp v]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) = hessianMatrix f z i j by
    rw [← hsymm.apply i j, hessianMatrix_apply, iteratedFDeriv_two_apply]; rfl]; ring

/-- **Preconditioned gradient-Lipschitz bound from segmentwise Hessian Loewner bounds**: if `f`
is $C^2$, `P.PosDef`, `0 ≤ L_P`, and `-(L_P • P) ≼ ∇² f(z) ≼ L_P • P` on `[x, y]`, then
`precondDualNorm P (gradient f y - gradient f x) ≤ L_P * precondNorm P (y - x)`. -/
theorem precondDualNorm_gradient_sub_le_of_hessian_loewnerLE
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x y : EuclideanSpace ℝ (Fin n)} {L_P : ℝ} (hL : 0 ≤ L_P)
    (hlo : ∀ s ∈ Set.Icc (0 : ℝ) 1, LoewnerLE (-(L_P • P)) (hessianMatrix f (x + s • (y - x))))
    (hhi : ∀ s ∈ Set.Icc (0 : ℝ) 1, LoewnerLE (hessianMatrix f (x + s • (y - x))) (L_P • P)) :
    precondDualNorm P (gradient f y - gradient f x) ≤ L_P * precondNorm P (y - x) := by
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  rw [← sSup_inner_eq_precondDualNorm hP]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ ?_
  rintro r ⟨v, hv, rfl⟩
  let C : ℝ := L_P * precondNorm P (y - x)
  let φ : ℝ → ℝ := fun s ↦ ⟪gradient f (x + s • (y - x)), v⟫_ℝ - C * s
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (dotProduct v.ofLp (hessianMatrix f (x + s • (y - x)) *ᵥ (y - x).ofLp) - C) s := fun s ↦ by
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • (y - x)) (y - x) s := by
      simpa only [one_smul, zero_add] using ((hasDerivAt_id' s).smul_const (y - x)).const_add x
    have hcomp : HasDerivAt (fun u : ℝ ↦ ⟪gradient f (x + u • (y - x)), v⟫_ℝ)
        (dotProduct v.ofLp (hessianMatrix f (x + s • (y - x)) *ᵥ (y - x).ofLp)) s := by
      rw [show (fun u : ℝ ↦ ⟪gradient f (x + u • (y - x)), v⟫_ℝ) =
          (fun z ↦ fderiv ℝ f z v) ∘ (fun u : ℝ ↦ x + u • (y - x)) by
        ext u; simp only [Function.comp_def]
        rw [← toDual_gradient (𝕜 := ℝ) (f := f), toDual_apply_apply]]
      convert ((hfderiv_diff _).hasFDerivAt.clm_apply (hasFDerivAt_const v _)).comp_hasDerivAt
        s hline using 1
      simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply, map_zero,
        ContinuousLinearMap.flip_apply, zero_add, fderiv_fderiv_eq_dotProduct_hessianMatrix hcd]
    exact hcomp.sub (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul C)
  have h10 : φ 1 ≤ φ 0 := (antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hderiv s).deriv, sub_nonpos]
      exact (dotProduct_mulVec_le_of_loewnerLE (isSymm_hessianMatrix hcd.contDiffAt) hP hL
        (hlo s (interior_subset hs)) (hhi s (interior_subset hs)) v (y - x)).trans
        ((mul_le_mul_of_nonneg_left hv (mul_nonneg hL (precondNorm_nonneg P (y - x)))).trans_eq
          (mul_one C))) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [φ, one_smul, add_sub_cancel, mul_one, zero_smul, add_zero, mul_zero, sub_zero] at h10
  rw [inner_sub_left]; linarith

private lemma beta_mul_precondChi_lt_one [NeZero n] {p_prev d_diag : Fin n → ℝ}
    (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i) {β_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1) :
    β_t * precondChi (Matrix.diagonal p_prev) (Matrix.diagonal d_diag) < 1 := by
  have hchi := precondChi_lt_one (Pprev := Matrix.diagonal p_prev) (d := Matrix.diagonal d_diag)
    (fun i ↦ by simpa using hp i) (fun i ↦ by simpa using hd i)
  rcases eq_or_lt_of_le hβ0 with rfl | hpos <;> nlinarith

/-- **Second-order preconditioned gradient-variation step bound**: if `f` is $C^2$ and on
`[x_t, x_{t+1}]` we have `-(((1 + σ) / (1 - β_t * χ_t)) • P_t) ≼ ∇² f(z)` and
`∇² f(z) ≼ (1 + σ) • d_t`, then `‖∇f(x_{t+1}) - ∇f(x_t)‖_{P_t}^{*2} ≤ η_t^2 ((1+σ)/(1-β_t χ_t))^2
‖g_t‖_{P_t}^{*2}`. -/
theorem precondDualNorm_gradient_scaledSgdStep_sub_sq_le_of_hessian_loewnerLE [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {p_prev d_diag : Fin n → ℝ}
    (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i) {β_t σ η_t : ℝ} (hβ0 : 0 ≤ β_t)
    (hβ1 : β_t ≤ 1) (hσ : 0 ≤ 1 + σ) {x_t g_t : EuclideanSpace ℝ (Fin n)}
    (hH_lo : let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
      ∀ s ∈ Set.Icc (0 : ℝ) 1, LoewnerLE (-(((1 + σ) / (1 - β_t * χ_t)) • P_t))
        (hessianMatrix f (x_t + s • (scaledSgdStep x_t η_t P_t g_t - x_t))))
    (hH_d : let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t (Matrix.diagonal p_prev) d_t
      ∀ s ∈ Set.Icc (0 : ℝ) 1, LoewnerLE
        (hessianMatrix f (x_t + s • (scaledSgdStep x_t η_t P_t g_t - x_t))) ((1 + σ) • d_t)) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
    precondDualNorm P_t (gradient f (scaledSgdStep x_t η_t P_t g_t) - gradient f x_t) ^ 2 ≤
      η_t ^ 2 * ((1 + σ) / (1 - β_t * χ_t)) ^ 2 * precondDualNorm P_t g_t ^ 2 := by
  dsimp only at hH_lo hH_d ⊢
  let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
  let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
  have hP_prev_pd := Matrix.posDef_diagonal_iff.mpr hp
  have hd_pd := Matrix.posDef_diagonal_iff.mpr hd
  have hβchi_lt := beta_mul_precondChi_lt_one hp hd hβ0 hβ1
  have hmin_eq : min (β_t * χ_t) β_t = β_t * χ_t := min_eq_left
    ((mul_le_mul_of_nonneg_left (precondChi_lt_one (fun i ↦ by simpa [P_prev] using hp i)
      (fun i ↦ by simpa [d_t] using hd i)).le hβ0).trans_eq (mul_one β_t))
  refine precondDualNorm_gradient_scaledSgdStep_sub_sq_le hp hd hβ0 hβ1
    (precondDualNorm_gradient_sub_le_of_hessian_loewnerLE hcd
      (posDef_momentumPrecondStep hβ0 hβ1 hP_prev_pd hd_pd)
      (div_nonneg hσ (sub_pos.mpr hβchi_lt).le) hH_lo fun s hs ↦ ?_)
  have hsc := isScaledHessianBounded_hessianMatrix_momentumPrecondStep hβ0
    (hmin_eq.symm ▸ hβchi_lt) hP_prev_pd.posSemidef hd_pd
    (isPrecondRelBounded_momentumPrecondStep_diagonal hp hd hβ0).1 hσ (hH_d s hs)
  rwa [hmin_eq, isScaledHessianBounded_iff,
    show 1 + ((1 + σ) / (1 - β_t * χ_t) - 1) = (1 + σ) / (1 - β_t * χ_t) by ring] at hsc

/-- **Convex (PSD-Hessian) preconditioned gradient-variation step bound**: corollary of
`precondDualNorm_gradient_scaledSgdStep_sub_sq_le_of_hessian_loewnerLE` when `∇² f(z)` is
positive semidefinite and bounded above by `(1 + σ) • d_t` on `[x_t, x_{t+1}]`. -/
theorem precondDualNorm_gradient_scaledSgdStep_sub_sq_le_of_hessian_posSemidef [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {p_prev d_diag : Fin n → ℝ}
    (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i) {β_t σ η_t : ℝ} (hβ0 : 0 ≤ β_t)
    (hβ1 : β_t ≤ 1) (hσ : 0 ≤ 1 + σ) {x_t g_t : EuclideanSpace ℝ (Fin n)}
    (hH_psd : let P_t := momentumPrecondStep β_t (Matrix.diagonal p_prev) (Matrix.diagonal d_diag)
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (hessianMatrix f (x_t + s • (scaledSgdStep x_t η_t P_t g_t - x_t))).PosSemidef)
    (hH_d : let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t (Matrix.diagonal p_prev) d_t
      ∀ s ∈ Set.Icc (0 : ℝ) 1, LoewnerLE
        (hessianMatrix f (x_t + s • (scaledSgdStep x_t η_t P_t g_t - x_t))) ((1 + σ) • d_t)) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
    precondDualNorm P_t (gradient f (scaledSgdStep x_t η_t P_t g_t) - gradient f x_t) ^ 2 ≤
      η_t ^ 2 * ((1 + σ) / (1 - β_t * χ_t)) ^ 2 * precondDualNorm P_t g_t ^ 2 := by
  refine precondDualNorm_gradient_scaledSgdStep_sub_sq_le_of_hessian_loewnerLE hcd hp hd hβ0 hβ1 hσ
    (fun s hs ↦ ?_) hH_d
  rw [loewnerLE_iff, sub_neg_eq_add]
  exact (hH_psd s hs).add ((posDef_momentumPrecondStep hβ0 hβ1 (Matrix.posDef_diagonal_iff.mpr hp)
    (Matrix.posDef_diagonal_iff.mpr hd)).posSemidef.smul
    (div_nonneg hσ (sub_pos.mpr (beta_mul_precondChi_lt_one hp hd hβ0 hβ1)).le))

end LocalHessianCubicAndDescent

end Papers.arxiv_2210_11869
