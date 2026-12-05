module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong and Hojoo Lee,
"Length-minimizing level curves via calibrations", arXiv:2202.00942 (v1),
https://arxiv.org/abs/2202.00942. Original paper copyright (c) 2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2202_00942.CalibrationCriterion

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Harmonic Level Curves and Logarithmic Spiral Calibrations

Let `Ω ⊆ ℝ²` be an open planar domain (`EuclideanSpace ℝ (Fin 2)`) carrying a holomorphic pair
`p + i q` with `0 < ‖∇p‖` on `Ω`. Phase rotation `e^{i α} (p + i q)` produces orthogonal harmonic
calibrations `f_α = (cos α) p - (sin α) q` and level functions `g_α = (sin α) p + (cos α) q` with
`‖∇f_α‖ = ‖∇g_α‖ = ‖∇p‖ = ‖∇q‖ > 0`. This module formalizes the harmonic level-curve calibration
criterion and logarithmic-spiral example of Kwong and Lee (`arXiv:2202.00942v1`,
`\label{harmonic level set}` and lines 414–415 of `main.tex`).

## Main declarations

* `euclid2ComplexEquiv`, `IsHolomorphicPairOn`, `IsHolomorphicPairOn.contDiffOn_fst`,
  `IsHolomorphicPairOn.contDiffOn_snd`, `IsHolomorphicPairOn.gradient_snd_eq`,
  `IsHolomorphicPairOn.inner_gradient_eq_zero`, `IsHolomorphicPairOn.norm_gradient_eq`:
  planar-complex isometric bridge, automatic smoothness, and Cauchy–Riemann gradient relations.
* `harmonicRotatedCalib`, `harmonicRotatedLevel`, `IsHolomorphicPairOn.rotated`,
  `IsHolomorphicPairOn.gradient_harmonicRotatedCalib`,
  `IsHolomorphicPairOn.norm_gradient_harmonicRotatedCalib`,
  `IsHolomorphicPairOn.norm_gradient_harmonicRotatedLevel`:
  phase-rotated holomorphic pair `e^{i α} (p + i q)` and gradient-norm invariance.
* `harmonicLevelSet`, `weightedLength_eq_abs_sub_of_holomorphic_levelCurve`,
  `weightedLength_le_of_holomorphic_levelCurve`,
  `weightedLength_eq_abs_sub_of_holomorphic_levelCurve_injOn`,
  `weightedLength_le_of_holomorphic_levelCurve_injOn`,
  `isLengthMinimizer_conformalGradMetric₀_of_holomorphic_levelCurve`,
  `pathELength_eq_riemannianEDist_conformalGradMetric₀_of_holomorphic_levelCurve`:
  weighted length-minimization and conformal metric-geodesic optimality of harmonic level curves.
* `logSpiralDom`, `isOpen_logSpiralDom`, `ne_zero_of_mem_logSpiralDom`, `logSpiralRealPart`,
  `logSpiralImagPart`, `logSpiralDensity`, `logSpiralRealPart_add_imagPart_mul_I`,
  `isHolomorphicPairOn_logSpiral`, `gradient_logSpiralRealPart`, `norm_gradient_logSpiralRealPart`,
  `norm_gradient_logSpiralRealPart_pos`, `mem_harmonicLevelSet_logSpiral_iff`, `logSpiralCurve`,
  `norm_logSpiralCurve`, `logSpiralCurve_mem_logSpiralDom`, `logSpiralImagPart_logSpiralCurve`,
  `isRegularC1CurveOn_logSpiralCurve`, `logSpiralCurve_mem_harmonicLevelSet`,
  `weightedLength_logSpiralCurve_eq`, `weightedLength_logSpiralCurve_le`:
  logarithmic spiral domain, complex logarithm branch, polar level-set equivalence, and calibrated
  length minimization with respect to `1 / √(x² + y²)`.

## Source correspondence

* `arXiv:2202.00942v1`, `\label{harmonic level set}` (lines 395–412 of `main.tex`):
  `IsHolomorphicPairOn.norm_gradient_harmonicRotatedCalib`,
  `IsHolomorphicPairOn.norm_gradient_harmonicRotatedLevel`,
  `weightedLength_eq_abs_sub_of_holomorphic_levelCurve`,
  `weightedLength_le_of_holomorphic_levelCurve`,
  `weightedLength_le_of_holomorphic_levelCurve_injOn`,
  `isLengthMinimizer_conformalGradMetric₀_of_holomorphic_levelCurve`,
  `pathELength_eq_riemannianEDist_conformalGradMetric₀_of_holomorphic_levelCurve`.
* `arXiv:2202.00942v1`, logarithmic spiral example (lines 414–415 of `main.tex`):
  `isHolomorphicPairOn_logSpiral`, `norm_gradient_logSpiralRealPart`,
  `mem_harmonicLevelSet_logSpiral_iff`, `isRegularC1CurveOn_logSpiralCurve`,
  `logSpiralCurve_mem_harmonicLevelSet`, `weightedLength_logSpiralCurve_eq`,
  `weightedLength_logSpiralCurve_le`.

-/

@[expose] public section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2202_00942

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-! ### Part 1: Planar-Complex Isometric Bridge and Cauchy–Riemann Gradient Relations -/

section HolomorphicPairs

/-- Canonical real linear isometry equivalence identifying `(x, y) ∈ EuclideanSpace ℝ (Fin 2)`
with `x + y * I ∈ ℂ`. -/
def euclid2ComplexEquiv : E2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem euclid2ComplexEquiv_def : euclid2ComplexEquiv = Complex.orthonormalBasisOneI.repr.symm :=
  rfl

@[simp, grind =] theorem euclid2ComplexEquiv_apply (w : E2) :
    euclid2ComplexEquiv w = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply w

@[simp, grind =] theorem euclid2ComplexEquiv_symm_apply (z : ℂ) :
    euclid2ComplexEquiv.symm z = euclid2 z.re z.im := by
  ext i; fin_cases i <;> simp [euclid2ComplexEquiv_def]

private theorem isOpen_image_euclid2ComplexEquiv {Ω : Set E2} (hΩ : IsOpen Ω) :
    IsOpen (euclid2ComplexEquiv '' Ω) := euclid2ComplexEquiv.toHomeomorph.isOpenMap Ω hΩ

/-- Two real-valued functions `p, q : ℝ² → ℝ` form a **holomorphic pair** on `Ω ⊆ ℝ²` if
`z ↦ p(z) + i q(z)` is complex-differentiable on `euclid2ComplexEquiv '' Ω ⊆ ℂ`. -/
def IsHolomorphicPairOn (Ω : Set E2) (p q : E2 → ℝ) : Prop :=
  DifferentiableOn ℂ (fun z : ℂ ↦
    (p (euclid2ComplexEquiv.symm z) : ℂ) + (q (euclid2ComplexEquiv.symm z) : ℂ) * Complex.I)
    (euclid2ComplexEquiv '' Ω)

theorem isHolomorphicPairOn_def (Ω : Set E2) (p q : E2 → ℝ) :
    IsHolomorphicPairOn Ω p q ↔ DifferentiableOn ℂ (fun z : ℂ ↦
      (p (euclid2ComplexEquiv.symm z) : ℂ) + (q (euclid2ComplexEquiv.symm z) : ℂ) * Complex.I)
      (euclid2ComplexEquiv '' Ω) := Iff.rfl

@[simp, grind =] theorem isHolomorphicPairOn_iff {Ω : Set E2} {p q : E2 → ℝ} :
    IsHolomorphicPairOn Ω p q ↔ DifferentiableOn ℂ (fun z : ℂ ↦
      (p (euclid2ComplexEquiv.symm z) : ℂ) + (q (euclid2ComplexEquiv.symm z) : ℂ) * Complex.I)
      (euclid2ComplexEquiv '' Ω) := Iff.rfl

/-- On an open planar domain `Ω`, the real part `p` of a holomorphic pair `p + i q` is
automatically `C^n` (in particular `C^∞` and `C¹`) over `ℝ`. -/
theorem IsHolomorphicPairOn.contDiffOn_fst {Ω : Set E2} {p q : E2 → ℝ} {n : WithTop ℕ∞}
    (hpq : IsHolomorphicPairOn Ω p q) (hΩ : IsOpen Ω) : ContDiffOn ℝ n p Ω := by
  have hF := (hpq.contDiffOn (n := n) (isOpen_image_euclid2ComplexEquiv hΩ)).restrict_scalars ℝ
  exact (Complex.reCLM.contDiff.comp_contDiffOn
    (hF.comp euclid2ComplexEquiv.contDiff.contDiffOn (mapsTo_image _ _))).congr fun w _ ↦ by simp

/-- On an open planar domain `Ω`, the imaginary part `q` of a holomorphic pair `p + i q` is
automatically `C^n` (in particular `C^∞` and `C¹`) over `ℝ`. -/
theorem IsHolomorphicPairOn.contDiffOn_snd {Ω : Set E2} {p q : E2 → ℝ} {n : WithTop ℕ∞}
    (hpq : IsHolomorphicPairOn Ω p q) (hΩ : IsOpen Ω) : ContDiffOn ℝ n q Ω := by
  have hF := (hpq.contDiffOn (n := n) (isOpen_image_euclid2ComplexEquiv hΩ)).restrict_scalars ℝ
  exact (Complex.imCLM.contDiff.comp_contDiffOn
    (hF.comp euclid2ComplexEquiv.contDiff.contDiffOn (mapsTo_image _ _))).congr fun w _ ↦ by simp

private theorem proj_fderiv_comp_symm {F : ℂ → ℂ} {r : E2 → ℝ} (L : ℂ →L[ℝ] ℝ) {w : E2}
    (hF : DifferentiableAt ℝ F (euclid2ComplexEquiv w)) (hr : DifferentiableAt ℝ r w)
    (heq : ∀ u : ℂ, L (F u) = r (euclid2ComplexEquiv.symm u)) (v : ℂ) :
    L (fderiv ℝ F (euclid2ComplexEquiv w) v) = fderiv ℝ r w (euclid2ComplexEquiv.symm v) := by
  have h1 : HasFDerivAt (fun u ↦ L (F u)) (L.comp (fderiv ℝ F (euclid2ComplexEquiv w)))
      (euclid2ComplexEquiv w) := L.hasFDerivAt.comp (euclid2ComplexEquiv w) hF.hasFDerivAt
  have hr_at : HasFDerivAt r (fderiv ℝ r w) (euclid2ComplexEquiv.symm (euclid2ComplexEquiv w)) :=
    (euclid2ComplexEquiv.symm_apply_apply w).symm ▸ hr.hasFDerivAt
  exact DFunLike.congr_fun (((funext heq) ▸ h1).unique
    (hr_at.comp _ euclid2ComplexEquiv.symm.hasFDerivAt)) v

/-- **Cauchy–Riemann gradient identity**: if `p + i q` is holomorphic on an open domain `Ω`, then
at every `w ∈ Ω` the gradient of `q` is `(-∂₁ p(w), ∂₀ p(w))`. -/
theorem IsHolomorphicPairOn.gradient_snd_eq {Ω : Set E2} {p q : E2 → ℝ}
    (hpq : IsHolomorphicPairOn Ω p q) (hΩ : IsOpen Ω) {w : E2} (hw : w ∈ Ω) :
    gradient q w = euclid2 (-(gradient p w 1)) (gradient p w 0) := by
  let F : ℂ → ℂ := fun z ↦
    (p (euclid2ComplexEquiv.symm z) : ℂ) + (q (euclid2ComplexEquiv.symm z) : ℂ) * Complex.I
  have hF_diff : DifferentiableAt ℂ F (euclid2ComplexEquiv w) := hpq.differentiableAt
    ((isOpen_image_euclid2ComplexEquiv hΩ).mem_nhds (mem_image_of_mem _ hw))
  obtain ⟨hF_real, hCR⟩ := differentiableAt_complex_iff_differentiableAt_real.mp hF_diff
  have hp_diff := ((hpq.contDiffOn_fst (n := 1) hΩ).contDiffAt
    (hΩ.mem_nhds hw)).differentiableAt one_ne_zero
  have hq_diff := ((hpq.contDiffOn_snd (n := 1) hΩ).contDiffAt
    (hΩ.mem_nhds hw)).differentiableAt one_ne_zero
  have hre : ∀ v : ℂ, (fderiv ℝ F (euclid2ComplexEquiv w) v).re =
      fderiv ℝ p w (euclid2ComplexEquiv.symm v) :=
    proj_fderiv_comp_symm Complex.reCLM hF_real hp_diff (fun u ↦ by simp [F])
  have him : ∀ v : ℂ, (fderiv ℝ F (euclid2ComplexEquiv w) v).im =
      fderiv ℝ q w (euclid2ComplexEquiv.symm v) :=
    proj_fderiv_comp_symm Complex.imCLM hF_real hq_diff (fun u ↦ by simp [F])
  have hCR_re := congrArg Complex.re hCR; have hCR_im := congrArg Complex.im hCR
  simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    Complex.mul_im, zero_add, hre, him] at hCR_re hCR_im
  have he1 : euclid2ComplexEquiv.symm 1 = euclid2 1 0 := by simp
  have heI : euclid2ComplexEquiv.symm Complex.I = euclid2 0 1 := by simp
  rw [heI, he1] at hCR_re hCR_im
  rw [gradient_eq_coords q w, gradient_eq_coords p w]
  simp only [euclid2_zero, euclid2_one, hCR_re, neg_neg, hCR_im]

/-- **Cauchy–Riemann gradient orthogonality**: for any holomorphic pair `p + i q` on an open
planar domain `Ω`, `⟪∇p(w), ∇q(w)⟫ = 0` at every `w ∈ Ω`. -/
theorem IsHolomorphicPairOn.inner_gradient_eq_zero {Ω : Set E2} {p q : E2 → ℝ}
    (hpq : IsHolomorphicPairOn Ω p q) (hΩ : IsOpen Ω) {w : E2} (hw : w ∈ Ω) :
    inner ℝ (gradient p w) (gradient q w) = 0 := by
  rw [hpq.gradient_snd_eq hΩ hw, inner_eq_coords]; simp; ring

/-- **Cauchy–Riemann gradient norm equality**: for any holomorphic pair `p + i q` on an open
planar domain `Ω`, `‖∇q(w)‖ = ‖∇p(w)‖` at every `w ∈ Ω`. -/
theorem IsHolomorphicPairOn.norm_gradient_eq {Ω : Set E2} {p q : E2 → ℝ}
    (hpq : IsHolomorphicPairOn Ω p q) (hΩ : IsOpen Ω) {w : E2} (hw : w ∈ Ω) :
    ‖gradient q w‖ = ‖gradient p w‖ := by
  have hsq : ‖gradient q w‖ ^ 2 = ‖gradient p w‖ ^ 2 := by
    rw [hpq.gradient_snd_eq hΩ hw, norm_sq_euclid2, norm_sq_eq_coords]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Real part `(cos α) p(w) - (sin α) q(w)` of `e^{i α} (p + i q)`, serving as the calibration
function for `harmonicLevelSet Ω p q α`. -/
def harmonicRotatedCalib (α : ℝ) (p q : E2 → ℝ) (w : E2) : ℝ :=
  Real.cos α * p w - Real.sin α * q w

theorem harmonicRotatedCalib_def (α : ℝ) (p q : E2 → ℝ) (w : E2) :
    harmonicRotatedCalib α p q w = Real.cos α * p w - Real.sin α * q w := rfl

@[simp, grind =] theorem harmonicRotatedCalib_zero (p q : E2 → ℝ) (w : E2) :
    harmonicRotatedCalib 0 p q w = p w := by simp [harmonicRotatedCalib_def]

/-- Imaginary part `(sin α) p(w) + (cos α) q(w)` of `e^{i α} (p + i q)`, whose zero locus in `Ω`
defines `harmonicLevelSet Ω p q α`. -/
def harmonicRotatedLevel (α : ℝ) (p q : E2 → ℝ) (w : E2) : ℝ :=
  Real.sin α * p w + Real.cos α * q w

theorem harmonicRotatedLevel_def (α : ℝ) (p q : E2 → ℝ) (w : E2) :
    harmonicRotatedLevel α p q w = Real.sin α * p w + Real.cos α * q w := rfl

@[simp, grind =] theorem harmonicRotatedLevel_zero (p q : E2 → ℝ) (w : E2) :
    harmonicRotatedLevel 0 p q w = q w := by simp [harmonicRotatedLevel_def]

/-- Rotating a holomorphic pair `p + i q` on `Ω` by `e^{i α}` yields a holomorphic pair
`harmonicRotatedCalib α p q + i harmonicRotatedLevel α p q` on `Ω`. -/
theorem IsHolomorphicPairOn.rotated {Ω : Set E2} {p q : E2 → ℝ}
    (hpq : IsHolomorphicPairOn Ω p q) (α : ℝ) :
    IsHolomorphicPairOn Ω (harmonicRotatedCalib α p q) (harmonicRotatedLevel α p q) := by
  rw [isHolomorphicPairOn_iff]
  refine (hpq.const_mul ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I)).congr fun z _ ↦ ?_
  simp only [harmonicRotatedCalib_def, harmonicRotatedLevel_def]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Gradient formula for `harmonicRotatedCalib α p q` at any point `w ∈ Ω`. -/
theorem IsHolomorphicPairOn.gradient_harmonicRotatedCalib {Ω : Set E2} {p q : E2 → ℝ}
    (hpq : IsHolomorphicPairOn Ω p q) (hΩ : IsOpen Ω) (α : ℝ) {w : E2} (hw : w ∈ Ω) :
    gradient (harmonicRotatedCalib α p q) w =
      Real.cos α • gradient p w - Real.sin α • gradient q w := by
  have hp_d := ((hpq.contDiffOn_fst (n := 1) hΩ).contDiffAt
    (hΩ.mem_nhds hw)).differentiableAt one_ne_zero
  have hq_d := ((hpq.contDiffOn_snd (n := 1) hΩ).contDiffAt
    (hΩ.mem_nhds hw)).differentiableAt one_ne_zero
  have hf : HasFDerivAt (harmonicRotatedCalib α p q)
      (Real.cos α • fderiv ℝ p w - Real.sin α • fderiv ℝ q w) w :=
    (hp_d.hasFDerivAt.const_mul (Real.cos α)).sub (hq_d.hasFDerivAt.const_mul (Real.sin α))
  apply ext_inner_right ℝ; intro v; rw [inner_gradient_left, hf.fderiv]
  simp only [sub_apply, smul_apply, smul_eq_mul, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, inner_gradient_left]

/-- Gradient-norm invariance `‖∇(harmonicRotatedCalib α p q)(w)‖ = ‖∇p(w)‖` for `w ∈ Ω`. -/
theorem IsHolomorphicPairOn.norm_gradient_harmonicRotatedCalib {Ω : Set E2} {p q : E2 → ℝ}
    (hpq : IsHolomorphicPairOn Ω p q) (hΩ : IsOpen Ω) (α : ℝ) {w : E2} (hw : w ∈ Ω) :
    ‖gradient (harmonicRotatedCalib α p q) w‖ = ‖gradient p w‖ := by
  have hsq : ‖gradient (harmonicRotatedCalib α p q) w‖ ^ 2 = ‖gradient p w‖ ^ 2 := by
    rw [hpq.gradient_harmonicRotatedCalib hΩ α hw, hpq.gradient_snd_eq hΩ hw,
      norm_sq_eq_coords, norm_sq_eq_coords]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid2_zero, euclid2_one]
    calc (Real.cos α * gradient p w 0 - Real.sin α * -gradient p w 1) ^ 2 +
          (Real.cos α * gradient p w 1 - Real.sin α * gradient p w 0) ^ 2
        = (Real.cos α ^ 2 + Real.sin α ^ 2) * (gradient p w 0 ^ 2 + gradient p w 1 ^ 2) := by ring
      _ = gradient p w 0 ^ 2 + gradient p w 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Gradient-norm invariance `‖∇(harmonicRotatedLevel α p q)(w)‖ = ‖∇p(w)‖` for `w ∈ Ω`. -/
theorem IsHolomorphicPairOn.norm_gradient_harmonicRotatedLevel {Ω : Set E2} {p q : E2 → ℝ}
    (hpq : IsHolomorphicPairOn Ω p q) (hΩ : IsOpen Ω) (α : ℝ) {w : E2} (hw : w ∈ Ω) :
    ‖gradient (harmonicRotatedLevel α p q) w‖ = ‖gradient p w‖ :=
  ((hpq.rotated α).norm_gradient_eq hΩ hw).trans
    (hpq.norm_gradient_harmonicRotatedCalib hΩ α hw)

end HolomorphicPairs

/-! ### Part 2: Weighted Length-Minimizing Level Curves of Harmonic Functions -/

section HarmonicLevelCurves

/-- The harmonic level set `C_α = {w ∈ Ω | (sin α) p(w) + (cos α) q(w) = 0}` associated with a
holomorphic pair `p + i q` on `Ω` and angle parameter `α ∈ ℝ`. -/
def harmonicLevelSet (Ω : Set E2) (p q : E2 → ℝ) (α : ℝ) : Set E2 :=
  {w ∈ Ω | Real.sin α * p w + Real.cos α * q w = 0}

theorem harmonicLevelSet_def (Ω : Set E2) (p q : E2 → ℝ) (α : ℝ) :
    harmonicLevelSet Ω p q α = {w ∈ Ω | Real.sin α * p w + Real.cos α * q w = 0} := rfl

@[simp, grind =] theorem mem_harmonicLevelSet {Ω : Set E2} {p q : E2 → ℝ} {α : ℝ} {w : E2} :
    w ∈ harmonicLevelSet Ω p q α ↔ w ∈ Ω ∧ Real.sin α * p w + Real.cos α * q w = 0 := Iff.rfl

private theorem weightedLength_norm_gradient_rotated_eq {Ω : Set E2} (hΩ : IsOpen Ω)
    {p q : E2 → ℝ} (hpq : IsHolomorphicPairOn Ω p q) (α : ℝ)
    {Y : ℝ → E2} {u v : ℝ} (huv : u ≤ v) (hmaps : MapsTo Y (Icc u v) Ω) :
    weightedLength (fun w ↦ ‖gradient (harmonicRotatedCalib α p q) w‖) Y u v =
      weightedLength (fun w ↦ ‖gradient p w‖) Y u v := by
  rw [weightedLength_def, weightedLength_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le huv] at ht; rw [hpq.norm_gradient_harmonicRotatedCalib hΩ α (hmaps ht)]

private theorem rotatedLevel_eq_on_curve {Ω : Set E2} {p q : E2 → ℝ} {α : ℝ}
    {Xstar : ℝ → E2} {a b : ℝ} (hab : a ≤ b)
    (hlevel : ∀ t ∈ Icc a b, Xstar t ∈ harmonicLevelSet Ω p q α) :
    ∀ t ∈ Icc a b, harmonicRotatedLevel α p q (Xstar t) =
      harmonicRotatedLevel α p q (Xstar a) := fun t ht ↦ by
  rw [harmonicRotatedLevel_def, harmonicRotatedLevel_def,
    (mem_harmonicLevelSet.mp (hlevel t ht)).2,
    (mem_harmonicLevelSet.mp (hlevel a (left_mem_Icc.mpr hab))).2]

private theorem rotatedPair_ortho_pos {Ω : Set E2} (hΩ : IsOpen Ω) {p q : E2 → ℝ}
    (hpq : IsHolomorphicPairOn Ω p q) (hp_pos : ∀ w ∈ Ω, 0 < ‖gradient p w‖) (α : ℝ) :
    ContDiffOn ℝ 1 (harmonicRotatedCalib α p q) Ω ∧
      ContDiffOn ℝ 1 (harmonicRotatedLevel α p q) Ω ∧
      (∀ w ∈ Ω,
        inner ℝ (gradient (harmonicRotatedCalib α p q) w)
          (gradient (harmonicRotatedLevel α p q) w) = 0) ∧
      (∀ w ∈ Ω, 0 < ‖gradient (harmonicRotatedCalib α p q) w‖) ∧
      (∀ w ∈ Ω, 0 < ‖gradient (harmonicRotatedLevel α p q) w‖) :=
  ⟨(hpq.rotated α).contDiffOn_fst hΩ, (hpq.rotated α).contDiffOn_snd hΩ,
    fun _ hw ↦ (hpq.rotated α).inner_gradient_eq_zero hΩ hw,
    fun w hw ↦ (hpq.norm_gradient_harmonicRotatedCalib hΩ α hw).symm ▸ hp_pos w hw,
    fun w hw ↦ (hpq.norm_gradient_harmonicRotatedLevel hΩ α hw).symm ▸ hp_pos w hw⟩

/-- **Exact calibration identity along a regular harmonic level curve**: if `p + i q` is a
holomorphic pair on an open domain `Ω ⊆ ℝ²` with `0 < ‖∇p‖` on `Ω`, and `Xstar` is a regular `C¹`
curve on `[a, b]` lying in `harmonicLevelSet Ω p q α`, then its `‖∇p‖`-weighted arc length equals
`|harmonicRotatedCalib α p q (Xstar b) - harmonicRotatedCalib α p q (Xstar a)|`. -/
theorem weightedLength_eq_abs_sub_of_holomorphic_levelCurve {Ω : Set E2} (hΩ : IsOpen Ω)
    {p q : E2 → ℝ} (hpq : IsHolomorphicPairOn Ω p q) (hp_pos : ∀ w ∈ Ω, 0 < ‖gradient p w‖)
    (α : ℝ) {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, Xstar t ∈ harmonicLevelSet Ω p q α) :
    weightedLength (fun w ↦ ‖gradient p w‖) Xstar a b =
      |harmonicRotatedCalib α p q (Xstar b) - harmonicRotatedCalib α p q (Xstar a)| := by
  obtain ⟨hf, hg, horth, hf_pos, hg_pos⟩ := rotatedPair_ortho_pos hΩ hpq hp_pos α
  have hXr := isRegularC1CurveOn_iff.mp hXstar
  rw [← weightedLength_norm_gradient_rotated_eq hΩ hpq α hXr.1.le hXr.2.2.1]
  exact weightedLength_eq_abs_sub_of_orthogonal_gradient hΩ hf hg horth hf_pos hg_pos hXstar
    (rotatedLevel_eq_on_curve hXr.1.le hlevel)

/-- **Weighted length-minimizing property of level curves of harmonic functions**: let `p + i q` be
a holomorphic pair on an open planar domain `Ω` with `0 < ‖∇p(w)‖` for all `w ∈ Ω`, and let
`α ∈ ℝ`. Any regular `C¹` curve `Xstar` on `[a, b]` lying in `harmonicLevelSet Ω p q α` minimizes
the `‖∇p‖`-weighted arc length among all `C¹` curves `X` in `Ω` sharing its endpoints. -/
theorem weightedLength_le_of_holomorphic_levelCurve {Ω : Set E2} (hΩ : IsOpen Ω)
    {p q : E2 → ℝ} (hpq : IsHolomorphicPairOn Ω p q)
    (hp_pos : ∀ w ∈ Ω, 0 < ‖gradient p w‖) (α : ℝ)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, Xstar t ∈ harmonicLevelSet Ω p q α)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (fun w ↦ ‖gradient p w‖) Xstar a b ≤
      weightedLength (fun w ↦ ‖gradient p w‖) X c d := by
  obtain ⟨hf, hg, horth, hf_pos, hg_pos⟩ := rotatedPair_ortho_pos hΩ hpq hp_pos α
  have hXr := isRegularC1CurveOn_iff.mp hXstar; have hXc1 := isC1CurveOn_iff.mp hX
  rw [← weightedLength_norm_gradient_rotated_eq hΩ hpq α hXr.1.le hXr.2.2.1,
    ← weightedLength_norm_gradient_rotated_eq hΩ hpq α hXc1.1 hXc1.2.2]
  exact weightedLength_le_of_orthogonal_gradient hΩ hf hg horth hf_pos hg_pos hXstar
    (rotatedLevel_eq_on_curve hXr.1.le hlevel) hX hXc hXd

/-- **Exact calibration identity along a simple (injective) `C¹` harmonic level curve**: any
injective `C¹` curve `Xstar` on `[a, b]` lying in `harmonicLevelSet Ω p q α` has `‖∇p‖`-weighted
arc length equal to `|harmonicRotatedCalib α p q (Xstar b) - harmonicRotatedCalib α p q (Xstar a)|`.
-/
theorem weightedLength_eq_abs_sub_of_holomorphic_levelCurve_injOn {Ω : Set E2} (hΩ : IsOpen Ω)
    {p q : E2 → ℝ} (hpq : IsHolomorphicPairOn Ω p q) (hp_pos : ∀ w ∈ Ω, 0 < ‖gradient p w‖)
    (α : ℝ) {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsC1CurveOn Ω Xstar a b)
    (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, Xstar t ∈ harmonicLevelSet Ω p q α) :
    weightedLength (fun w ↦ ‖gradient p w‖) Xstar a b =
      |harmonicRotatedCalib α p q (Xstar b) - harmonicRotatedCalib α p q (Xstar a)| := by
  obtain ⟨hf, hg, horth, hf_pos, hg_pos⟩ := rotatedPair_ortho_pos hΩ hpq hp_pos α
  have hXc1 := isC1CurveOn_iff.mp hXstar
  rw [← weightedLength_norm_gradient_rotated_eq hΩ hpq α hXc1.1 hXc1.2.2]
  exact weightedLength_eq_abs_sub_of_orthogonal_gradient_injOn hΩ hf hg horth hf_pos hg_pos hXstar
    hinj (rotatedLevel_eq_on_curve hXc1.1 hlevel)

/-- **Weighted length-minimizing property of simple (injective) `C¹` harmonic level curves**: any
injective `C¹` curve `Xstar` on `[a, b]` lying in `harmonicLevelSet Ω p q α` minimizes
`‖∇p‖`-weighted arc length among all `C¹` curves `X` in `Ω` sharing its endpoints. -/
theorem weightedLength_le_of_holomorphic_levelCurve_injOn {Ω : Set E2} (hΩ : IsOpen Ω)
    {p q : E2 → ℝ} (hpq : IsHolomorphicPairOn Ω p q) (hp_pos : ∀ w ∈ Ω, 0 < ‖gradient p w‖)
    (α : ℝ) {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsC1CurveOn Ω Xstar a b)
    (hinj : InjOn Xstar (Icc a b))
    (hlevel : ∀ t ∈ Icc a b, Xstar t ∈ harmonicLevelSet Ω p q α)
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn Ω X c d)
    (hXc : X c = Xstar a) (hXd : X d = Xstar b) :
    weightedLength (fun w ↦ ‖gradient p w‖) Xstar a b ≤
      weightedLength (fun w ↦ ‖gradient p w‖) X c d := by
  obtain ⟨hf, hg, horth, hf_pos, hg_pos⟩ := rotatedPair_ortho_pos hΩ hpq hp_pos α
  have hXs := isC1CurveOn_iff.mp hXstar; have hXc1 := isC1CurveOn_iff.mp hX
  rw [← weightedLength_norm_gradient_rotated_eq hΩ hpq α hXs.1 hXs.2.2,
    ← weightedLength_norm_gradient_rotated_eq hΩ hpq α hXc1.1 hXc1.2.2]
  exact weightedLength_le_of_orthogonal_gradient_injOn hΩ hf hg horth hf_pos hg_pos hXstar hinj
    (rotatedLevel_eq_on_curve hXs.1 hlevel) hX hXc hXd

private theorem ofReal_abs_rotatedCalib_sub_le_pathELength_piecewise {Ω : Set E2} (hΩ : IsOpen Ω)
    {p q : E2 → ℝ} (hpq : IsHolomorphicPairOn Ω p q) (hp_pos : ∀ w ∈ Ω, 0 < ‖gradient p w‖)
    (α : ℝ)
    {σ : ℝ → TauCeti.WithMetric (conformalGradMetric₀ hΩ (hpq.contDiffOn_fst hΩ) hp_pos)}
    {a b : ℝ} (hσ : TauCeti.Manifold.IsPiecewiseContMDiffOn I2 1 σ a b) :
    ENNReal.ofReal
        |harmonicRotatedCalib α p q (σ b).ofWithMetric.1 -
          harmonicRotatedCalib α p q (σ a).ofWithMetric.1| ≤
      Manifold.pathELength I2 σ a b := by
  let f := harmonicRotatedCalib α p q
  change ENNReal.ofReal |f (σ b).ofWithMetric.1 - f (σ a).ofWithMetric.1| ≤ _
  refine hσ.induction_on (fun u v huv hpiece ↦ ?_) (fun u v w huv hvw h1 h2 ↦ ?_)
  · rw [pathELength_conformalGradMetric₀_eq_ofReal_weightedLength hΩ (hpq.contDiffOn_fst hΩ)
      hp_pos huv.le hpiece]
    have hcurve : IsC1CurveOn Ω (fun t ↦ (σ t).ofWithMetric.1) u v := by
      rw [isC1CurveOn_iff]; refine ⟨huv.le, ?_, fun t _ ↦ (σ t).ofWithMetric.2⟩
      rw [← contMDiffOn_iff_contDiffOn]
      exact (contMDiff_subtype_val (U := ⟨Ω, hΩ⟩)).comp_contMDiffOn
        (TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hpiece)
    rw [← weightedLength_norm_gradient_rotated_eq hΩ hpq α huv.le (fun t _ ↦ (σ t).ofWithMetric.2)]
    exact ENNReal.ofReal_le_ofReal
      (abs_sub_le_weightedLength_norm_gradient hΩ ((hpq.rotated α).contDiffOn_fst hΩ) hcurve)
  · have htri : |f (σ w).ofWithMetric.1 - f (σ u).ofWithMetric.1| ≤
        |f (σ v).ofWithMetric.1 - f (σ u).ofWithMetric.1| +
          |f (σ w).ofWithMetric.1 - f (σ v).ofWithMetric.1| := by
      have hsum : f (σ w).ofWithMetric.1 - f (σ u).ofWithMetric.1 =
          (f (σ v).ofWithMetric.1 - f (σ u).ofWithMetric.1) +
            (f (σ w).ofWithMetric.1 - f (σ v).ofWithMetric.1) := by ring
      rw [hsum]; exact abs_add_le _ _
    calc ENNReal.ofReal |f (σ w).ofWithMetric.1 - f (σ u).ofWithMetric.1|
        ≤ ENNReal.ofReal (|f (σ v).ofWithMetric.1 - f (σ u).ofWithMetric.1| +
            |f (σ w).ofWithMetric.1 - f (σ v).ofWithMetric.1|) := ENNReal.ofReal_le_ofReal htri
      _ = ENNReal.ofReal |f (σ v).ofWithMetric.1 - f (σ u).ofWithMetric.1| +
            ENNReal.ofReal |f (σ w).ofWithMetric.1 - f (σ v).ofWithMetric.1| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ Manifold.pathELength I2 σ u v + Manifold.pathELength I2 σ v w := add_le_add h1 h2
      _ = Manifold.pathELength I2 σ u w := Manifold.pathELength_add huv.le hvw.le

/-- **Intrinsic `IsLengthMinimizer` property in the `‖∇p‖² (dx² + dy²)` conformal metric**: for
every angle `α ∈ ℝ`, any regular `C¹` curve `Xstar` in `harmonicLevelSet Ω p q α` lifted to the
`α`-independent conformal manifold `TauCeti.WithMetric (conformalGradMetric₀ hΩ ... hp_pos)`
minimizes `Manifold.pathELength` among all piecewise `C¹` fixed-endpoint curves. -/
theorem isLengthMinimizer_conformalGradMetric₀_of_holomorphic_levelCurve {Ω : Set E2}
    (hΩ : IsOpen Ω) {p q : E2 → ℝ} (hpq : IsHolomorphicPairOn Ω p q)
    (hp_pos : ∀ w ∈ Ω, 0 < ‖gradient p w‖) (α : ℝ)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, Xstar t ∈ harmonicLevelSet Ω p q α) :
    TauCeti.Manifold.IsLengthMinimizer I2
      (liftToWithMetric (conformalGradMetric₀ hΩ (hpq.contDiffOn_fst hΩ) hp_pos) Xstar
        (isRegularC1CurveOn_iff.mp hXstar).1.le (isRegularC1CurveOn_iff.mp hXstar).2.2.1)
      a b := by
  obtain ⟨hab, hXc1, hmaps, _⟩ := isRegularC1CurveOn_iff.mp hXstar
  let m := conformalGradMetric₀ hΩ (hpq.contDiffOn_fst hΩ) hp_pos
  refine ⟨.of_contMDiffOn hab (contMDiffOn_liftToWithMetric m hab.le hmaps hXc1),
    fun σ hσ hσa hσb ↦ ?_⟩
  rw [pathELength_liftToWithMetric_conformalGradMetric₀ hΩ (hpq.contDiffOn_fst hΩ) hp_pos
      hXstar.isC1CurveOn,
    weightedLength_eq_abs_sub_of_holomorphic_levelCurve hΩ hpq hp_pos α hXstar hlevel]
  have ha : Xstar a = (σ a).ofWithMetric.1 := by
    rw [hσa]; exact (ofWithMetric_val_liftToWithMetric_of_mem m Xstar hab.le hmaps
      (left_mem_Icc.mpr hab.le)).symm
  have hb : Xstar b = (σ b).ofWithMetric.1 := by
    rw [hσb]; exact (ofWithMetric_val_liftToWithMetric_of_mem m Xstar hab.le hmaps
      (right_mem_Icc.mpr hab.le)).symm
  rw [ha, hb]; exact ofReal_abs_rotatedCalib_sub_le_pathELength_piecewise hΩ hpq hp_pos α hσ

/-- **Exact `riemannianEDist` realization in the `‖∇p‖² (dx² + dy²)` conformal metric**: for every
`α ∈ ℝ`, the lift of any regular `C¹` curve `Xstar` in `harmonicLevelSet Ω p q α` realizes the
intrinsic distance `Manifold.riemannianEDist` between its endpoints. -/
theorem pathELength_eq_riemannianEDist_conformalGradMetric₀_of_holomorphic_levelCurve {Ω : Set E2}
    (hΩ : IsOpen Ω) {p q : E2 → ℝ} (hpq : IsHolomorphicPairOn Ω p q)
    (hp_pos : ∀ w ∈ Ω, 0 < ‖gradient p w‖) (α : ℝ)
    {Xstar : ℝ → E2} {a b : ℝ} (hXstar : IsRegularC1CurveOn Ω Xstar a b)
    (hlevel : ∀ t ∈ Icc a b, Xstar t ∈ harmonicLevelSet Ω p q α) :
    let γ := liftToWithMetric (conformalGradMetric₀ hΩ (hpq.contDiffOn_fst hΩ) hp_pos) Xstar
      (isRegularC1CurveOn_iff.mp hXstar).1.le (isRegularC1CurveOn_iff.mp hXstar).2.2.1
    Manifold.pathELength I2 γ a b = Manifold.riemannianEDist I2 (γ a) (γ b) := by
  intro γ; obtain ⟨hab, hXc1, hmaps, _⟩ := isRegularC1CurveOn_iff.mp hXstar
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) I2 1 γ (Icc a b) :=
    contMDiffOn_liftToWithMetric _ hab.le hmaps hXc1
  refine le_antisymm ?_ (Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab.le)
  rw [pathELength_liftToWithMetric_conformalGradMetric₀ hΩ (hpq.contDiffOn_fst hΩ) hp_pos
      hXstar.isC1CurveOn,
    weightedLength_eq_abs_sub_of_holomorphic_levelCurve hΩ hpq hp_pos α hXstar hlevel]
  refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun σ h0 h1 hσ ↦ ?_
  have ha : Xstar a = (σ 0).ofWithMetric.1 := by
    rw [h0]; exact (ofWithMetric_val_liftToWithMetric_of_mem _ Xstar hab.le hmaps
      (left_mem_Icc.mpr hab.le)).symm
  have hb : Xstar b = (σ 1).ofWithMetric.1 := by
    rw [h1]; exact (ofWithMetric_val_liftToWithMetric_of_mem _ Xstar hab.le hmaps
      (right_mem_Icc.mpr hab.le)).symm
  rw [ha, hb]; exact ofReal_abs_rotatedCalib_sub_le_pathELength_piecewise hΩ hpq hp_pos α
    (.of_contMDiffOn zero_lt_one hσ)

end HarmonicLevelCurves

/-! ### Part 3: Logarithmic Spiral Calibration (`1 / √(x² + y²)` Length Density) -/

section LogarithmicSpiral

/-- The rotated slit plane `{w ∈ ℝ² | z e^{-i θ₀} ∈ Complex.slitPlane}`, on which the polar angle
branch `θ - θ₀ = arg(z e^{-i θ₀}) ∈ (-π, π)` and `Complex.log` are holomorphic. -/
def logSpiralDom (θ₀ : ℝ) : Set E2 :=
  {w : E2 | euclid2ComplexEquiv w * Complex.exp (-(θ₀ : ℂ) * Complex.I) ∈ Complex.slitPlane}

theorem logSpiralDom_def (θ₀ : ℝ) : logSpiralDom θ₀ =
    {w : E2 | euclid2ComplexEquiv w * Complex.exp (-(θ₀ : ℂ) * Complex.I) ∈ Complex.slitPlane} :=
  rfl

@[simp, grind =] theorem mem_logSpiralDom {θ₀ : ℝ} {w : E2} : w ∈ logSpiralDom θ₀ ↔
    euclid2ComplexEquiv w * Complex.exp (-(θ₀ : ℂ) * Complex.I) ∈ Complex.slitPlane := Iff.rfl

/-- The rotated slit plane `logSpiralDom θ₀` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_logSpiralDom (θ₀ : ℝ) : IsOpen (logSpiralDom θ₀) :=
  Complex.isOpen_slitPlane.preimage (euclid2ComplexEquiv.continuous.mul continuous_const)

/-- Every point of `logSpiralDom θ₀` is nonzero. -/
theorem ne_zero_of_mem_logSpiralDom {θ₀ : ℝ} {w : E2} (hw : w ∈ logSpiralDom θ₀) : w ≠ 0 :=
  fun h0 ↦ Complex.slitPlane_ne_zero hw (by simp [h0])

/-- Real part `p(x, y) = ln(r / r₀)` of the logarithmic-spiral holomorphic function. -/
def logSpiralRealPart (r₀ : ℝ) (w : E2) : ℝ := Real.log (‖w‖ / r₀)

theorem logSpiralRealPart_def (r₀ : ℝ) (w : E2) : logSpiralRealPart r₀ w = Real.log (‖w‖ / r₀) :=
  rfl

/-- Imaginary part `q(x, y) = arg(z e^{-i θ₀}) = θ - θ₀` of the logarithmic-spiral holomorphic
function. -/
def logSpiralImagPart (θ₀ : ℝ) (w : E2) : ℝ :=
  Complex.arg (euclid2ComplexEquiv w * Complex.exp (-(θ₀ : ℂ) * Complex.I))

theorem logSpiralImagPart_def (θ₀ : ℝ) (w : E2) : logSpiralImagPart θ₀ w =
    Complex.arg (euclid2ComplexEquiv w * Complex.exp (-(θ₀ : ℂ) * Complex.I)) := rfl

/-- Radial length density `1 / √(x² + y²)` for the logarithmic spiral calibration. -/
def logSpiralDensity (w : E2) : ℝ := 1 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2)

theorem logSpiralDensity_def (w : E2) : logSpiralDensity w = 1 / Real.sqrt (w 0 ^ 2 + w 1 ^ 2) :=
  rfl

/-- `logSpiralDensity w` agrees with `‖w‖⁻¹`. -/
theorem logSpiralDensity_eq_inv_norm (w : E2) : logSpiralDensity w = ‖w‖⁻¹ := by
  rw [logSpiralDensity_def, ← norm_sq_eq_coords, Real.sqrt_sq (norm_nonneg w), one_div]

private theorem div_r0_cexp_eq_inv_mul {r₀ θ₀ : ℝ} (z : ℂ) :
    z / ((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) =
      ((r₀⁻¹ : ℝ) : ℂ) * (z * Complex.exp (-(θ₀ : ℂ) * Complex.I)) := by
  rw [div_eq_mul_inv, mul_inv, neg_mul, Complex.exp_neg, Complex.ofReal_inv]; ring

private theorem div_r0_cexp_mem_slitPlane {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀) {z : ℂ}
    (hz : z * Complex.exp (-(θ₀ : ℂ) * Complex.I) ∈ Complex.slitPlane) :
    z / ((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)) ∈ Complex.slitPlane := by
  rw [div_r0_cexp_eq_inv_mul, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  rw [Complex.mem_slitPlane_iff] at hz
  exact hz.imp (mul_pos (inv_pos.mpr hr₀)) (mul_ne_zero (inv_pos.mpr hr₀).ne')

/-- For `0 < r₀`, `logSpiralRealPart r₀ w + i logSpiralImagPart θ₀ w` coincides with the principal
complex logarithm `Complex.log (z / (r₀ e^{i θ₀}))`. -/
theorem logSpiralRealPart_add_imagPart_mul_I {r₀ : ℝ} (hr₀ : 0 < r₀) (θ₀ : ℝ) (w : E2) :
    (logSpiralRealPart r₀ w : ℂ) + (logSpiralImagPart θ₀ w : ℂ) * Complex.I =
      Complex.log (euclid2ComplexEquiv w / ((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.log_re,
      logSpiralRealPart_def]
    congr 1; rw [norm_div, euclid2ComplexEquiv.norm_map, norm_mul, Complex.norm_of_nonneg hr₀.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add, Complex.log_im, logSpiralImagPart_def,
      div_r0_cexp_eq_inv_mul]
    exact (Complex.arg_real_mul _ (inv_pos.mpr hr₀)).symm

/-- For `0 < r₀`, `(logSpiralRealPart r₀, logSpiralImagPart θ₀)` is a holomorphic pair on the
rotated slit plane `logSpiralDom θ₀`. -/
theorem isHolomorphicPairOn_logSpiral {r₀ : ℝ} (hr₀ : 0 < r₀) (θ₀ : ℝ) :
    IsHolomorphicPairOn (logSpiralDom θ₀) (logSpiralRealPart r₀) (logSpiralImagPart θ₀) := by
  rw [isHolomorphicPairOn_iff]
  have hlog : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.log (z / ((r₀ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))))
      (euclid2ComplexEquiv '' logSpiralDom θ₀) := fun z ⟨w, hw, hzw⟩ ↦
    hzw ▸ ((differentiableAt_id.div_const _).clog
      (div_r0_cexp_mem_slitPlane hr₀ hw)).differentiableWithinAt
  exact hlog.congr fun z _ ↦ by
    rw [logSpiralRealPart_add_imagPart_mul_I hr₀ θ₀ (euclid2ComplexEquiv.symm z),
      euclid2ComplexEquiv.apply_symm_apply]

/-- At every nonzero point `w ∈ ℝ²`, `gradient (logSpiralRealPart r₀) w = (‖w‖²)⁻¹ • w` for
`0 < r₀`. -/
theorem gradient_logSpiralRealPart {r₀ : ℝ} (hr₀ : 0 < r₀) {w : E2} (hw : w ≠ 0) :
    gradient (logSpiralRealPart r₀) w = (‖w‖ ^ 2)⁻¹ • w := by
  let φ : E2 → ℝ := fun u ↦ u 0 ^ 2 + u 1 ^ 2
  have hφ_grad : HasGradientAt φ (euclid2 (2 * w 0) (2 * w 1)) w :=
    hasGradientAt_add_sep (by simpa using hasDerivAt_pow 2 (w 0))
      (by simpa using hasDerivAt_pow 2 (w 1))
  have hφ_pos : 0 < φ w := by
    change 0 < w 0 ^ 2 + w 1 ^ 2; rw [← norm_sq_eq_coords]; exact pow_pos (norm_pos_iff.mpr hw) 2
  have hlog_deriv : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log s - Real.log r₀)
      ((1 / 2 : ℝ) * (φ w)⁻¹) (φ w) := by
    simpa using ((Real.hasDerivAt_log hφ_pos.ne').const_mul (1 / 2 : ℝ)).sub_const (Real.log r₀)
  have hcomp := hlog_deriv.comp_hasFDerivAt w (hasGradientAt_iff_hasFDerivAt.mp hφ_grad)
  have hev : (fun u : E2 ↦ (1 / 2 : ℝ) * Real.log (φ u) - Real.log r₀) =ᶠ[𝓝 w]
      logSpiralRealPart r₀ := by
    filter_upwards [isOpen_ne.mem_nhds hw] with u hu
    change (1 / 2 : ℝ) * Real.log (u 0 ^ 2 + u 1 ^ 2) - Real.log r₀ = Real.log (‖u‖ / r₀)
    rw [← norm_sq_eq_coords, Real.log_pow, Real.log_div (norm_ne_zero_iff.mpr hu) hr₀.ne']; ring
  have hvec : ((1 / 2 : ℝ) * (φ w)⁻¹) • euclid2 (2 * w 0) (2 * w 1) = (‖w‖ ^ 2)⁻¹ • w := by
    dsimp only [φ]; rw [← norm_sq_eq_coords w]; ext i; fin_cases i <;> simp <;> ring
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [← hvec, map_smul]; exact hcomp.congr_of_eventuallyEq hev.symm

/-- At every nonzero point `w ∈ ℝ²`, `‖gradient (logSpiralRealPart r₀) w‖ = logSpiralDensity w`
for `0 < r₀`. -/
theorem norm_gradient_logSpiralRealPart {r₀ : ℝ} (hr₀ : 0 < r₀) {w : E2} (hw : w ≠ 0) :
    ‖gradient (logSpiralRealPart r₀) w‖ = logSpiralDensity w := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [gradient_logSpiralRealPart hr₀ hw, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg ‖w‖)), logSpiralDensity_eq_inv_norm]
  field_simp [hw_pos.ne']

/-- On `logSpiralDom θ₀`, `gradient (logSpiralRealPart r₀)` (`0 < r₀`) has strictly positive norm
everywhere. -/
theorem norm_gradient_logSpiralRealPart_pos {r₀ : ℝ} (hr₀ : 0 < r₀) {θ₀ : ℝ} {w : E2}
    (hw : w ∈ logSpiralDom θ₀) : 0 < ‖gradient (logSpiralRealPart r₀) w‖ := by
  have hw0 := ne_zero_of_mem_logSpiralDom hw
  rw [norm_gradient_logSpiralRealPart hr₀ hw0, logSpiralDensity_eq_inv_norm]
  exact inv_pos.mpr (norm_pos_iff.mpr hw0)

/-- **Polar characterization of the logarithmic-spiral level curve**: for `0 < r₀`, `α ∈ (0, π)`,
and `w ∈ logSpiralDom θ₀`, `w` lies in `harmonicLevelSet (logSpiralDom θ₀) ... α` if and only if
`‖w‖ = r₀ * exp((-cot α) * logSpiralImagPart θ₀ w)`. -/
theorem mem_harmonicLevelSet_logSpiral_iff {r₀ θ₀ α : ℝ} (hr₀ : 0 < r₀)
    (hα : α ∈ Ioo 0 Real.pi) {w : E2} (hw : w ∈ logSpiralDom θ₀) :
    w ∈ harmonicLevelSet (logSpiralDom θ₀) (logSpiralRealPart r₀) (logSpiralImagPart θ₀) α ↔
      ‖w‖ = r₀ * Real.exp (-Real.cot α * logSpiralImagPart θ₀ w) := by
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (ne_zero_of_mem_logSpiralDom hw)
  rw [mem_harmonicLevelSet, and_iff_right hw, logSpiralRealPart_def]
  constructor
  · intro hlin
    have hlog : Real.log (‖w‖ / r₀) = -Real.cot α * logSpiralImagPart θ₀ w := by
      rw [Real.cot_eq_cos_div_sin]; field_simp [hsin_pos.ne']; linarith
    have hexp := congrArg Real.exp hlog
    rw [Real.exp_log (div_pos hw_pos hr₀)] at hexp
    rw [mul_comm]; exact (div_eq_iff hr₀.ne').mp hexp
  · intro hnorm
    rw [hnorm, mul_div_cancel_left₀ _ hr₀.ne', Real.log_exp, Real.cot_eq_cos_div_sin]
    field_simp [hsin_pos.ne']; ring

/-- Explicit polar parameterization `θ ↦ (r₀ e^{λ (θ - θ₀)} cos θ, r₀ e^{λ (θ - θ₀)} sin θ)` of
the logarithmic spiral in `EuclideanSpace ℝ (Fin 2)`. -/
def logSpiralCurve (r₀ θ₀ lam θ : ℝ) : E2 :=
  euclid2 (r₀ * Real.exp (lam * (θ - θ₀)) * Real.cos θ)
    (r₀ * Real.exp (lam * (θ - θ₀)) * Real.sin θ)

theorem logSpiralCurve_def (r₀ θ₀ lam θ : ℝ) : logSpiralCurve r₀ θ₀ lam θ =
    euclid2 (r₀ * Real.exp (lam * (θ - θ₀)) * Real.cos θ)
      (r₀ * Real.exp (lam * (θ - θ₀)) * Real.sin θ) := rfl

@[simp, grind =] theorem logSpiralCurve_at_base (r₀ θ₀ lam : ℝ) :
    logSpiralCurve r₀ θ₀ lam θ₀ = euclid2 (r₀ * Real.cos θ₀) (r₀ * Real.sin θ₀) := by
  simp [logSpiralCurve_def]

/-- Radial distance `‖logSpiralCurve r₀ θ₀ lam θ‖ = r₀ e^{λ (θ - θ₀)}` for `0 ≤ r₀`. -/
theorem norm_logSpiralCurve {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (θ₀ lam θ : ℝ) :
    ‖logSpiralCurve r₀ θ₀ lam θ‖ = r₀ * Real.exp (lam * (θ - θ₀)) := by
  have hR : 0 ≤ r₀ * Real.exp (lam * (θ - θ₀)) := mul_nonneg hr₀ (Real.exp_nonneg _)
  have hsq : ‖logSpiralCurve r₀ θ₀ lam θ‖ ^ 2 = (r₀ * Real.exp (lam * (θ - θ₀))) ^ 2 := by
    rw [logSpiralCurve_def, norm_sq_euclid2]
    calc (r₀ * Real.exp (lam * (θ - θ₀)) * Real.cos θ) ^ 2 +
          (r₀ * Real.exp (lam * (θ - θ₀)) * Real.sin θ) ^ 2
        = (r₀ * Real.exp (lam * (θ - θ₀))) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (r₀ * Real.exp (lam * (θ - θ₀))) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) hR).mp hsq

private theorem euclid2ComplexEquiv_logSpiralCurve_mul_exp_neg (r₀ θ₀ lam θ : ℝ) :
    euclid2ComplexEquiv (logSpiralCurve r₀ θ₀ lam θ) * Complex.exp (-(θ₀ : ℂ) * Complex.I) =
      ((r₀ * Real.exp (lam * (θ - θ₀)) : ℝ) : ℂ) *
        (Complex.cos ((θ - θ₀ : ℝ) : ℂ) + Complex.sin ((θ - θ₀ : ℝ) : ℂ) * Complex.I) := by
  have hcurve : euclid2ComplexEquiv (logSpiralCurve r₀ θ₀ lam θ) =
      ((r₀ * Real.exp (lam * (θ - θ₀)) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [logSpiralCurve_def, Complex.exp_mul_I]
    simp only [euclid2ComplexEquiv_apply, euclid2_zero, euclid2_one, Complex.ofReal_cos,
      Complex.ofReal_sin, Complex.ofReal_mul]; ring
  rw [hcurve, mul_assoc, ← Complex.exp_add]
  have hexp : (θ : ℂ) * Complex.I + -(θ₀ : ℂ) * Complex.I = ((θ - θ₀ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hexp, Complex.exp_mul_I]

/-- For `0 < r₀` and `θ ∈ (θ₀ - π, θ₀ + π)`, `logSpiralCurve r₀ θ₀ lam θ ∈ logSpiralDom θ₀`. -/
theorem logSpiralCurve_mem_logSpiralDom {r₀ θ₀ lam θ : ℝ} (hr₀ : 0 < r₀)
    (hθ : θ ∈ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi)) :
    logSpiralCurve r₀ θ₀ lam θ ∈ logSpiralDom θ₀ := by
  rw [mem_logSpiralDom, euclid2ComplexEquiv_logSpiralCurve_mul_exp_neg,
    Complex.mem_slitPlane_iff_arg]
  have hR_pos : 0 < r₀ * Real.exp (lam * (θ - θ₀)) := mul_pos hr₀ (Real.exp_pos _)
  have hmem : θ - θ₀ ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have harg := Complex.arg_mul_cos_add_sin_mul_I hR_pos hmem
  refine ⟨by rw [harg]; linarith [hθ.2], mul_ne_zero (Complex.ofReal_ne_zero.mpr hR_pos.ne') ?_⟩
  rw [← Complex.exp_mul_I]; exact Complex.exp_ne_zero _

/-- For `0 < r₀` and `θ ∈ (θ₀ - π, θ₀ + π)`,
`logSpiralImagPart θ₀ (logSpiralCurve r₀ θ₀ lam θ) = θ - θ₀`. -/
theorem logSpiralImagPart_logSpiralCurve {r₀ θ₀ lam θ : ℝ} (hr₀ : 0 < r₀)
    (hθ : θ ∈ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi)) :
    logSpiralImagPart θ₀ (logSpiralCurve r₀ θ₀ lam θ) = θ - θ₀ := by
  rw [logSpiralImagPart_def, euclid2ComplexEquiv_logSpiralCurve_mul_exp_neg]
  exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos hr₀ (Real.exp_pos _))
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

private def logSpiralVelocity (r₀ θ₀ lam θ : ℝ) : E2 :=
  euclid2 (r₀ * Real.exp (lam * (θ - θ₀)) * (lam * Real.cos θ - Real.sin θ))
    (r₀ * Real.exp (lam * (θ - θ₀)) * (lam * Real.sin θ + Real.cos θ))

private theorem hasDerivAt_logSpiralCurve (r₀ θ₀ lam θ : ℝ) :
    HasDerivAt (logSpiralCurve r₀ θ₀ lam) (logSpiralVelocity r₀ θ₀ lam θ) θ := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * (s - θ₀)) lam θ := by
    simpa using ((hasDerivAt_id θ).sub_const θ₀).const_mul lam
  have hR := hlin.exp.const_mul r₀
  have hx : HasDerivAt (fun s : ℝ ↦ r₀ * Real.exp (lam * (s - θ₀)) * Real.cos s)
      (r₀ * Real.exp (lam * (θ - θ₀)) * (lam * Real.cos θ - Real.sin θ)) θ :=
    (hR.mul (Real.hasDerivAt_cos θ)).congr_deriv (by ring)
  have hy : HasDerivAt (fun s : ℝ ↦ r₀ * Real.exp (lam * (s - θ₀)) * Real.sin s)
      (r₀ * Real.exp (lam * (θ - θ₀)) * (lam * Real.sin θ + Real.cos θ)) θ :=
    (hR.mul (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
  exact hasDerivAt_euclid2 hx hy

private theorem norm_sq_logSpiralVelocity (r₀ θ₀ lam θ : ℝ) :
    ‖logSpiralVelocity r₀ θ₀ lam θ‖ ^ 2 =
      (r₀ * Real.exp (lam * (θ - θ₀))) ^ 2 * (lam ^ 2 + 1) := by
  rw [logSpiralVelocity, norm_sq_euclid2]
  calc (r₀ * Real.exp (lam * (θ - θ₀)) * (lam * Real.cos θ - Real.sin θ)) ^ 2 +
        (r₀ * Real.exp (lam * (θ - θ₀)) * (lam * Real.sin θ + Real.cos θ)) ^ 2
      = (r₀ * Real.exp (lam * (θ - θ₀))) ^ 2 *
          ((lam ^ 2 + 1) * (Real.cos θ ^ 2 + Real.sin θ ^ 2)) := by ring
    _ = (r₀ * Real.exp (lam * (θ - θ₀))) ^ 2 * (lam ^ 2 + 1) := by
        rw [Real.cos_sq_add_sin_sq, mul_one]

/-- On any compact angular interval `[a, b] ⊆ (θ₀ - π, θ₀ + π)` with `a < b`, the logarithmic
spiral `logSpiralCurve r₀ θ₀ lam` (`0 < r₀`) is a regular `C¹` curve in `logSpiralDom θ₀`. -/
theorem isRegularC1CurveOn_logSpiralCurve {r₀ θ₀ lam a b : ℝ} (hr₀ : 0 < r₀) (hab : a < b)
    (hsub : Icc a b ⊆ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi)) :
    IsRegularC1CurveOn (logSpiralDom θ₀) (logSpiralCurve r₀ θ₀ lam) a b := by
  have hR_cd : ContDiff ℝ ∞ fun θ : ℝ ↦ r₀ * Real.exp (lam * (θ - θ₀)) :=
    contDiff_const.mul (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hvel_cont : Continuous (logSpiralVelocity r₀ θ₀ lam) :=
    (contDiff_euclid2
      (hR_cd.mul ((contDiff_const.mul Real.contDiff_cos).sub Real.contDiff_sin))
      (hR_cd.mul ((contDiff_const.mul Real.contDiff_sin).add Real.contDiff_cos))).continuous
  refine isRegularC1CurveOn_of_hasDerivAt hab (fun θ _ ↦ hasDerivAt_logSpiralCurve r₀ θ₀ lam θ)
    hvel_cont.continuousOn (fun θ hθ ↦ logSpiralCurve_mem_logSpiralDom hr₀ (hsub hθ))
    fun θ _ hzero ↦ ?_
  have hpos : 0 < (r₀ * Real.exp (lam * (θ - θ₀))) ^ 2 * (lam ^ 2 + 1) :=
    mul_pos (pow_pos (mul_pos hr₀ (Real.exp_pos _)) 2) (by positivity)
  rw [← norm_sq_logSpiralVelocity r₀ θ₀ lam θ, hzero, norm_zero, zero_pow two_ne_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For `0 < r₀`, `α ∈ (0, π)`, and `θ ∈ (θ₀ - π, θ₀ + π)`, the logarithmic spiral point
`logSpiralCurve r₀ θ₀ (-Real.cot α) θ` lies in the harmonic level set
`harmonicLevelSet (logSpiralDom θ₀) (logSpiralRealPart r₀) (logSpiralImagPart θ₀) α`. -/
theorem logSpiralCurve_mem_harmonicLevelSet {r₀ θ₀ α θ : ℝ} (hr₀ : 0 < r₀)
    (hα : α ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi)) :
    logSpiralCurve r₀ θ₀ (-Real.cot α) θ ∈
      harmonicLevelSet (logSpiralDom θ₀) (logSpiralRealPart r₀) (logSpiralImagPart θ₀) α := by
  rw [mem_harmonicLevelSet_logSpiral_iff hr₀ hα (logSpiralCurve_mem_logSpiralDom hr₀ hθ),
    norm_logSpiralCurve hr₀.le, logSpiralImagPart_logSpiralCurve hr₀ hθ]

private theorem weightedLength_logSpiralDensity_eq_norm_grad {r₀ θ₀ : ℝ} (hr₀ : 0 < r₀)
    {Y : ℝ → E2} {u v : ℝ} (huv : u ≤ v) (hmaps : MapsTo Y (Icc u v) (logSpiralDom θ₀)) :
    weightedLength logSpiralDensity Y u v =
      weightedLength (fun w ↦ ‖gradient (logSpiralRealPart r₀) w‖) Y u v := by
  rw [weightedLength_def, weightedLength_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le huv] at ht
  rw [norm_gradient_logSpiralRealPart hr₀ (ne_zero_of_mem_logSpiralDom (hmaps ht))]

/-- Exact `1 / √(x² + y²)`-weighted arc length `(b - a) / sin α` of the logarithmic spiral arc
`logSpiralCurve r₀ θ₀ (-Real.cot α)` on `[a, b] ⊆ (θ₀ - π, θ₀ + π)` (`0 < r₀`, `α ∈ (0, π)`). -/
theorem weightedLength_logSpiralCurve_eq {r₀ θ₀ α a b : ℝ} (hr₀ : 0 < r₀)
    (hα : α ∈ Ioo 0 Real.pi) (hab : a < b) (hsub : Icc a b ⊆ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi)) :
    weightedLength logSpiralDensity (logSpiralCurve r₀ θ₀ (-Real.cot α)) a b =
      (b - a) / Real.sin α := by
  have hreg := isRegularC1CurveOn_logSpiralCurve (lam := -Real.cot α) hr₀ hab hsub
  rw [weightedLength_logSpiralDensity_eq_norm_grad hr₀ hab.le
      (isRegularC1CurveOn_iff.mp hreg).2.2.1,
    weightedLength_eq_abs_sub_of_holomorphic_levelCurve (isOpen_logSpiralDom θ₀)
      (isHolomorphicPairOn_logSpiral hr₀ θ₀)
      (fun _ hw ↦ norm_gradient_logSpiralRealPart_pos hr₀ hw) α hreg
      (fun θ hθ ↦ logSpiralCurve_mem_harmonicLevelSet hr₀ hα (hsub hθ))]
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hval : ∀ θ ∈ Icc a b,
      harmonicRotatedCalib α (logSpiralRealPart r₀) (logSpiralImagPart θ₀)
        (logSpiralCurve r₀ θ₀ (-Real.cot α) θ) = -(θ - θ₀) / Real.sin α := fun θ hθ ↦ by
    rw [harmonicRotatedCalib_def, logSpiralRealPart_def, norm_logSpiralCurve hr₀.le,
      mul_div_cancel_left₀ _ hr₀.ne', Real.log_exp,
      logSpiralImagPart_logSpiralCurve hr₀ (hsub hθ), Real.cot_eq_cos_div_sin]
    field_simp [hsin_pos.ne']
    calc (θ - θ₀) * (-Real.cos α ^ 2 - Real.sin α ^ 2)
        = -((Real.cos α ^ 2 + Real.sin α ^ 2) * (θ - θ₀)) := by ring
      _ = -(θ - θ₀) := by rw [Real.cos_sq_add_sin_sq, one_mul]
  rw [hval b (right_mem_Icc.mpr hab.le), hval a (left_mem_Icc.mpr hab.le)]
  have hdiff : -(b - θ₀) / Real.sin α - -(a - θ₀) / Real.sin α = -((b - a) / Real.sin α) := by
    field_simp [hsin_pos.ne']; ring
  rw [hdiff, abs_neg, abs_of_pos (div_pos (sub_pos.mpr hab) hsin_pos)]

/-- **Weighted length-minimizing property of the logarithmic spiral**: for `0 < r₀`, `α ∈ (0, π)`,
and `[a, b] ⊆ (θ₀ - π, θ₀ + π)` with `a < b`, the logarithmic spiral arc
`logSpiralCurve r₀ θ₀ (-Real.cot α)` minimizes `logSpiralDensity`-weighted (`1 / √(x² + y²)`) arc
length among all `C¹` curves `X` in `logSpiralDom θ₀` sharing its endpoints. -/
theorem weightedLength_logSpiralCurve_le {r₀ θ₀ α a b : ℝ} (hr₀ : 0 < r₀)
    (hα : α ∈ Ioo 0 Real.pi) (hab : a < b) (hsub : Icc a b ⊆ Ioo (θ₀ - Real.pi) (θ₀ + Real.pi))
    {X : ℝ → E2} {c d : ℝ} (hX : IsC1CurveOn (logSpiralDom θ₀) X c d)
    (hXc : X c = logSpiralCurve r₀ θ₀ (-Real.cot α) a)
    (hXd : X d = logSpiralCurve r₀ θ₀ (-Real.cot α) b) :
    weightedLength logSpiralDensity (logSpiralCurve r₀ θ₀ (-Real.cot α)) a b ≤
      weightedLength logSpiralDensity X c d := by
  have hreg := isRegularC1CurveOn_logSpiralCurve (lam := -Real.cot α) hr₀ hab hsub
  have hXc1 := isC1CurveOn_iff.mp hX
  rw [weightedLength_logSpiralDensity_eq_norm_grad hr₀ hab.le
      (isRegularC1CurveOn_iff.mp hreg).2.2.1,
    weightedLength_logSpiralDensity_eq_norm_grad hr₀ hXc1.1 hXc1.2.2]
  exact weightedLength_le_of_holomorphic_levelCurve (isOpen_logSpiralDom θ₀)
    (isHolomorphicPairOn_logSpiral hr₀ θ₀)
    (fun _ hw ↦ norm_gradient_logSpiralRealPart_pos hr₀ hw) α hreg
    (fun θ hθ ↦ logSpiralCurve_mem_harmonicLevelSet hr₀ hα (hsub hθ)) hX hXc hXd

end LogarithmicSpiral
end Papers.arxiv_2202_00942
