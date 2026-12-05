module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "A Dynamic
   Observer for a Class of Infinite-Dimensional Vibrating Flexible Structures",
   arXiv:2211.01918, https://arxiv.org/abs/2211.01918, DOI:
   https://doi.org/10.23919/ECC57647.2023.10178223. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_01918.BeamSpectral

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $\tilde{H}$-Orthogonality and Spectral Multiplicity Analysis of the Flexible Beam

This module formalizes the weighted beam–mass inner product $\langle W_i, W_j \rangle_{\tilde H}$,
proves exact $\tilde H$-orthogonality of eigenfunctions corresponding to distinct positive
eigenfrequencies (`tildeHInner_eq_zero_of_ne`), establishes one-dimensional eigenspace simplicity
under the non-resonance condition $\neg(\sin(\mu l_0) = 0 \wedge \sin(\mu(l - l_0)) = 0)$
(`beamEigenfunction_unique_up_to_smul`), and provides the explicit two-dimensional eigenspace
counterexample at midpoint resonance (`doubleRoot_eigenfunction_dim_two_counterexample`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_01918.tildeHInner`, `Papers.arxiv_2211_01918.tildeHNormSq`: weighted
  beam–mass inner product $\int_0^l \rho f(x) g(x)\,dx + m f(l_0) g(l_0)$ and squared norm.
* `Papers.arxiv_2211_01918.tildeHInner_eq_zero_of_ne`: exact $\tilde H$-orthogonality of
  eigenfunctions associated with distinct positive frequencies $\omega_1 \ne \omega_2$.
* `Papers.arxiv_2211_01918.beamEigenfunction_unique_up_to_smul`: non-resonant eigenspace
  simplicity ($\dim = 1$).
* `Papers.arxiv_2211_01918.doubleRoot_eigenfunction_dim_two_counterexample`: explicit 2-D
  eigenspace witness at `midpointBeamParams κ hκ` and $\omega = 4 \pi^2$.

## Source correspondence

* `root.tex`, Section VI (`\label{sec_beam}`, lines 440–476):
  spectral problem `\label{spectral}` and $\tilde H$-orthogonality (line 475).

## Formalization Notes

* Non-simplicity at doubly resonant attachment coordinates: when $\sin(\mu l_0) = 0$ and
  $\sin(\mu(l - l_0)) = 0$ simultaneously (for instance `midpointBeamParams κ hκ` at
  $\omega = 4 \pi^2$), the eigenspace has dimension $2$ rather than $1$; see
  `doubleRoot_eigenfunction_dim_two_counterexample` and the sharp non-resonant uniqueness theorem
  `beamEigenfunction_unique_up_to_smul`.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2211_01918

/-! ### 1. Weighted $\tilde H$-Inner Product and Orthogonality -/

/-- Weighted beam–mass inner product
$\langle f, g \rangle_{\tilde H} = \int_0^l \rho f(x) g(x)\,dx + m f(l_0) g(l_0)$. -/
def tildeHInner (p : BeamParams) (f g : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..p.l, p.rho * f x * g x) + p.m * f p.l0 * g p.l0

/-- Squared $\tilde H$-norm $\|f\|_{\tilde H}^2 = \langle f, f \rangle_{\tilde H}$. -/
def tildeHNormSq (p : BeamParams) (f : ℝ → ℝ) : ℝ :=
  tildeHInner p f f

theorem tildeHInner_def (p : BeamParams) (f g : ℝ → ℝ) :
    tildeHInner p f g = (∫ x in (0 : ℝ)..p.l, p.rho * f x * g x) + p.m * f p.l0 * g p.l0 := rfl

theorem tildeHNormSq_def (p : BeamParams) (f : ℝ → ℝ) :
    tildeHNormSq p f = tildeHInner p f f := rfl

theorem tildeHInner_comm (p : BeamParams) (f g : ℝ → ℝ) :
    tildeHInner p f g = tildeHInner p g f := by
  simp only [tildeHInner]
  have hint : (∫ x in (0 : ℝ)..p.l, p.rho * f x * g x) =
      ∫ x in (0 : ℝ)..p.l, p.rho * g x * f x :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hint]; ring

theorem tildeHNormSq_pos_of_continuousOn (p : BeamParams) {W : ℝ → ℝ}
    (hcont : ContinuousOn W (Icc 0 p.l)) (hne : ∃ x ∈ Icc 0 p.l, W x ≠ 0) :
    0 < tildeHNormSq p W := by
  have hcont_int : ContinuousOn (fun x ↦ p.rho * W x * W x) (Icc 0 p.l) :=
    (continuousOn_const.mul hcont).mul hcont
  obtain ⟨x₀, hx₀_mem, hx₀_ne⟩ := hne
  have hx₀_pos : 0 < p.rho * W x₀ * W x₀ := by
    rw [mul_assoc]; exact mul_pos p.rho_pos (mul_self_pos.mpr hx₀_ne)
  have hint_pos : 0 < ∫ x in (0 : ℝ)..p.l, p.rho * W x * W x :=
    intervalIntegral.integral_pos p.l_pos hcont_int
      (fun x _ ↦ by rw [mul_assoc]; exact mul_nonneg p.rho_pos.le (mul_self_nonneg (W x)))
      ⟨x₀, hx₀_mem, hx₀_pos⟩
  have hm_nonneg : 0 ≤ p.m * W p.l0 * W p.l0 := by
    rw [mul_assoc]; exact mul_nonneg p.m_pos.le (mul_self_nonneg _)
  exact add_pos_of_pos_of_nonneg hint_pos hm_nonneg

/-- Green's identity on any subinterval `[a, b]` for two smooth functions `f, g : ℝ → ℝ`:
`(f''' g - f'' g' + f' g'' - f g''')' = f'''' g - f g''''`. -/
private lemma hasDerivAt_green_pair {f g : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (x : ℝ) :
    HasDerivAt
      (fun y ↦ iteratedDeriv 3 f y * g y - iteratedDeriv 2 f y * deriv g y +
        deriv f y * iteratedDeriv 2 g y - f y * iteratedDeriv 3 g y)
      (iteratedDeriv 4 f x * g x - f x * iteratedDeriv 4 g x) x := by
  have hdf0 : HasDerivAt f (deriv f x) x := (hf.differentiable (by simp) x).hasDerivAt
  have hdg0 : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
  have hdf1 : HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
    rw [iteratedDeriv_succ]
    simpa only [iteratedDeriv_one] using (hf.differentiable_iteratedDeriv 1 (by simp) x).hasDerivAt
  have hdg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    rw [iteratedDeriv_succ]
    simpa only [iteratedDeriv_one] using (hg.differentiable_iteratedDeriv 1 (by simp) x).hasDerivAt
  have hdf2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (hf.differentiable_iteratedDeriv 2 (WithTop.coe_lt_top _) x).hasDerivAt
  have hdg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := by
    rw [iteratedDeriv_succ (n := 2)]
    exact (hg.differentiable_iteratedDeriv 2 (WithTop.coe_lt_top _) x).hasDerivAt
  have hdf3 : HasDerivAt (iteratedDeriv 3 f) (iteratedDeriv 4 f x) x := by
    rw [iteratedDeriv_succ (n := 3)]
    exact (hf.differentiable_iteratedDeriv 3 (WithTop.coe_lt_top _) x).hasDerivAt
  have hdg3 : HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g x) x := by
    rw [iteratedDeriv_succ (n := 3)]
    exact (hg.differentiable_iteratedDeriv 3 (WithTop.coe_lt_top _) x).hasDerivAt
  have h1 := hdf3.mul hdg0
  have h2 := hdf2.mul hdg1
  have h3 := hdf1.mul hdg2
  have h4 := hdf0.mul hdg3
  exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)

private lemma intervalIntegral_fourth_deriv_green {f g : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    (∫ x in a..b, (iteratedDeriv 4 f x * g x - f x * iteratedDeriv 4 g x)) =
      (iteratedDeriv 3 f b * g b - iteratedDeriv 2 f b * deriv g b +
        deriv f b * iteratedDeriv 2 g b - f b * iteratedDeriv 3 g b) -
      (iteratedDeriv 3 f a * g a - iteratedDeriv 2 f a * deriv g a +
        deriv f a * iteratedDeriv 2 g a - f a * iteratedDeriv 3 g a) := by
  let B : ℝ → ℝ := fun y ↦
    iteratedDeriv 3 f y * g y - iteratedDeriv 2 f y * deriv g y +
      deriv f y * iteratedDeriv 2 g y - f y * iteratedDeriv 3 g y
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt B
      (iteratedDeriv 4 f x * g x - f x * iteratedDeriv 4 g x) x :=
    fun x _ ↦ hasDerivAt_green_pair hf hg x
  have hcont : Continuous (fun x ↦ iteratedDeriv 4 f x * g x - f x * iteratedDeriv 4 g x) :=
    ((hf.continuous_iteratedDeriv 4 le_top).mul hg.continuous).sub
      (hf.continuous.mul (hg.continuous_iteratedDeriv 4 le_top))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)

/-- Exact $\tilde H$-orthogonality identity for any two positive-frequency eigenfunctions:
$(\omega_1^2 - \omega_2^2) \langle W_1, W_2 \rangle_{\tilde H} = 0$. -/
theorem mul_sub_sq_tildeHInner_eq_zero (p : BeamParams) {ω₁ ω₂ : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsBeamEigenfunction p ω₁ W₁) (hW₂ : IsBeamEigenfunction p ω₂ W₂) :
    (ω₁ ^ 2 - ω₂ ^ 2) * tildeHInner p W₁ W₂ = 0 := by
  obtain ⟨A₁, B₁, C₁, D₁, heqL₁, heqR₁, hm0₁, hm1₁, hm2₁, hjump₁⟩ :=
    beamEigenfunction_representation p hω₁ hW₁
  obtain ⟨A₂, B₂, C₂, D₂, heqL₂, heqR₂, hm0₂, hm1₂, hm2₂, hjump₂⟩ :=
    beamEigenfunction_representation p hω₂ hW₂
  let μ₁ := beamMu p ω₁; let μ₂ := beamMu p ω₂
  let fL₁ := leftBeamBasis μ₁ A₁ B₁; let fR₁ := rightBeamBasis μ₁ p.l C₁ D₁
  let fL₂ := leftBeamBasis μ₂ A₂ B₂; let fR₂ := rightBeamBasis μ₂ p.l C₂ D₂
  have hμ₁4 : μ₁ ^ 4 = ω₁ ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω₁
  have hμ₂4 : μ₂ ^ 4 = ω₂ ^ 2 * (p.rho / (p.E * p.I)) := beamMu_pow_four p hω₂
  have hEI : p.E * p.I ≠ 0 := p.EI_pos.ne'
  have hint_split : (∫ x in (0 : ℝ)..p.l, p.rho * W₁ x * W₂ x) =
      (∫ x in (0 : ℝ)..p.l0, p.rho * fL₁ x * fL₂ x) +
        (∫ x in p.l0..p.l, p.rho * fR₁ x * fR₂ x) := by
    have hcont : ContinuousOn (fun x ↦ p.rho * W₁ x * W₂ x) (Icc 0 p.l) :=
      (continuousOn_const.mul hW₁.continuousOn).mul hW₂.continuousOn
    have h1 : IntervalIntegrable (fun x ↦ p.rho * W₁ x * W₂ x) volume 0 p.l0 :=
      (hcont.mono (Icc_subset_Icc_right p.l0_lt_l.le)).intervalIntegrable_of_Icc p.l0_pos.le
    have h2 : IntervalIntegrable (fun x ↦ p.rho * W₁ x * W₂ x) volume p.l0 p.l :=
      (hcont.mono (Icc_subset_Icc_left p.l0_pos.le)).intervalIntegrable_of_Icc p.l0_lt_l.le
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    congr 1
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le p.l0_pos.le] at hx
      rw [heqL₁ hx, heqL₂ hx]
    · refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le p.l0_lt_l.le] at hx
      rw [heqR₁ hx, heqR₂ hx]
  have hgreenL := intervalIntegral_fourth_deriv_green (a := 0) (b := p.l0)
    (contDiff_leftBeamBasis μ₁ A₁ B₁) (contDiff_leftBeamBasis μ₂ A₂ B₂)
  have hgreenR := intervalIntegral_fourth_deriv_green (a := p.l0) (b := p.l)
    (contDiff_rightBeamBasis μ₁ p.l C₁ D₁) (contDiff_rightBeamBasis μ₂ p.l C₂ D₂)
  have hgreenL_lhs : (∫ x in (0 : ℝ)..p.l0,
      (iteratedDeriv 4 fL₁ x * fL₂ x - fL₁ x * iteratedDeriv 4 fL₂ x)) =
      ((ω₁ ^ 2 - ω₂ ^ 2) / (p.E * p.I)) * ∫ x in (0 : ℝ)..p.l0, p.rho * fL₁ x * fL₂ x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change iteratedDeriv 4 (leftBeamBasis μ₁ A₁ B₁) x * fL₂ x -
        fL₁ x * iteratedDeriv 4 (leftBeamBasis μ₂ A₂ B₂) x = _
    rw [iteratedDeriv_four_leftBeamBasis, iteratedDeriv_four_leftBeamBasis, hμ₁4, hμ₂4]
    change ω₁ ^ 2 * (p.rho / (p.E * p.I)) * fL₁ x * fL₂ x -
        fL₁ x * (ω₂ ^ 2 * (p.rho / (p.E * p.I)) * fL₂ x) = _
    ring
  have hgreenR_lhs : (∫ x in p.l0..p.l,
      (iteratedDeriv 4 fR₁ x * fR₂ x - fR₁ x * iteratedDeriv 4 fR₂ x)) =
      ((ω₁ ^ 2 - ω₂ ^ 2) / (p.E * p.I)) * ∫ x in p.l0..p.l, p.rho * fR₁ x * fR₂ x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change iteratedDeriv 4 (rightBeamBasis μ₁ p.l C₁ D₁) x * fR₂ x -
        fR₁ x * iteratedDeriv 4 (rightBeamBasis μ₂ p.l C₂ D₂) x = _
    rw [iteratedDeriv_four_rightBeamBasis, iteratedDeriv_four_rightBeamBasis, hμ₁4, hμ₂4]
    change ω₁ ^ 2 * (p.rho / (p.E * p.I)) * fR₁ x * fR₂ x -
        fR₁ x * (ω₂ ^ 2 * (p.rho / (p.E * p.I)) * fR₂ x) = _
    ring
  have hbnd0 : iteratedDeriv 3 fL₁ 0 * fL₂ 0 - iteratedDeriv 2 fL₁ 0 * deriv fL₂ 0 +
      deriv fL₁ 0 * iteratedDeriv 2 fL₂ 0 - fL₁ 0 * iteratedDeriv 3 fL₂ 0 = 0 := by
    have h0_1 : fL₁ 0 = 0 := by simp [fL₁, leftBeamBasis_apply]
    have h0_2 : fL₂ 0 = 0 := by simp [fL₂, leftBeamBasis_apply]
    have hd2_1 : iteratedDeriv 2 fL₁ 0 = 0 := by
      simp [fL₁, iteratedDeriv_two_leftBeamBasis]
    have hd2_2 : iteratedDeriv 2 fL₂ 0 = 0 := by
      simp [fL₂, iteratedDeriv_two_leftBeamBasis]
    rw [h0_1, h0_2, hd2_1, hd2_2]; ring
  have hbndl : iteratedDeriv 3 fR₁ p.l * fR₂ p.l - iteratedDeriv 2 fR₁ p.l * deriv fR₂ p.l +
      deriv fR₁ p.l * iteratedDeriv 2 fR₂ p.l - fR₁ p.l * iteratedDeriv 3 fR₂ p.l = 0 := by
    have hl_1 : fR₁ p.l = 0 := by simp [fR₁, rightBeamBasis_apply]
    have hl_2 : fR₂ p.l = 0 := by simp [fR₂, rightBeamBasis_apply]
    have hd2_1 : iteratedDeriv 2 fR₁ p.l = 0 := by
      simp [fR₁, iteratedDeriv_two_rightBeamBasis]
    have hd2_2 : iteratedDeriv 2 fR₂ p.l = 0 := by
      simp [fR₂, iteratedDeriv_two_rightBeamBasis]
    rw [hl_1, hl_2, hd2_1, hd2_2]; ring
  rw [hgreenL_lhs, hbnd0, sub_zero] at hgreenL
  rw [hgreenR_lhs, hbndl, zero_sub] at hgreenR
  have hsum := congr_arg₂ (· + ·) hgreenL hgreenR
  have hW₁_l0 : W₁ p.l0 = fL₁ p.l0 := heqL₁ ⟨p.l0_pos.le, le_rfl⟩
  have hW₂_l0 : W₂ p.l0 = fL₂ p.l0 := heqL₂ ⟨p.l0_pos.le, le_rfl⟩
  change fL₁ p.l0 = fR₁ p.l0 at hm0₁
  change fL₂ p.l0 = fR₂ p.l0 at hm0₂
  change deriv fL₁ p.l0 = deriv fR₁ p.l0 at hm1₁
  change deriv fL₂ p.l0 = deriv fR₂ p.l0 at hm1₂
  change iteratedDeriv 2 fL₁ p.l0 = iteratedDeriv 2 fR₁ p.l0 at hm2₁
  change iteratedDeriv 2 fL₂ p.l0 = iteratedDeriv 2 fR₂ p.l0 at hm2₂
  rw [hW₁_l0] at hjump₁
  rw [hW₂_l0] at hjump₂
  change iteratedDeriv 3 fL₁ p.l0 - iteratedDeriv 3 fR₁ p.l0 =
    ((p.kappa - ω₁ ^ 2 * p.m) / (p.E * p.I)) * fL₁ p.l0 at hjump₁
  change iteratedDeriv 3 fL₂ p.l0 - iteratedDeriv 3 fR₂ p.l0 =
    ((p.kappa - ω₂ ^ 2 * p.m) / (p.E * p.I)) * fL₂ p.l0 at hjump₂
  have hrhs_cancel :
      (iteratedDeriv 3 fL₁ p.l0 * fL₂ p.l0 - iteratedDeriv 2 fL₁ p.l0 * deriv fL₂ p.l0 +
        deriv fL₁ p.l0 * iteratedDeriv 2 fL₂ p.l0 - fL₁ p.l0 * iteratedDeriv 3 fL₂ p.l0) +
      -(iteratedDeriv 3 fR₁ p.l0 * fR₂ p.l0 - iteratedDeriv 2 fR₁ p.l0 * deriv fR₂ p.l0 +
        deriv fR₁ p.l0 * iteratedDeriv 2 fR₂ p.l0 - fR₁ p.l0 * iteratedDeriv 3 fR₂ p.l0) =
      (iteratedDeriv 3 fL₁ p.l0 - iteratedDeriv 3 fR₁ p.l0) * fL₂ p.l0 -
        fL₁ p.l0 * (iteratedDeriv 3 fL₂ p.l0 - iteratedDeriv 3 fR₂ p.l0) := by
    rw [← hm0₁, ← hm0₂, ← hm1₁, ← hm1₂, ← hm2₁, ← hm2₂]; ring
  rw [hrhs_cancel, hjump₁, hjump₂] at hsum
  have hsum_EI := congr_arg (· * (p.E * p.I)) hsum
  have hlhs_simp : (((ω₁ ^ 2 - ω₂ ^ 2) / (p.E * p.I) *
      ∫ x in (0 : ℝ)..p.l0, p.rho * fL₁ x * fL₂ x) +
      (ω₁ ^ 2 - ω₂ ^ 2) / (p.E * p.I) * ∫ x in p.l0..p.l, p.rho * fR₁ x * fR₂ x) *
      (p.E * p.I) =
      (ω₁ ^ 2 - ω₂ ^ 2) * ((∫ x in (0 : ℝ)..p.l0, p.rho * fL₁ x * fL₂ x) +
        (∫ x in p.l0..p.l, p.rho * fR₁ x * fR₂ x)) := by
    rw [← mul_add, mul_right_comm, div_mul_cancel₀ _ hEI]
  have hrhs_simp : (((p.kappa - ω₁ ^ 2 * p.m) / (p.E * p.I)) * fL₁ p.l0 * fL₂ p.l0 -
      fL₁ p.l0 * (((p.kappa - ω₂ ^ 2 * p.m) / (p.E * p.I)) * fL₂ p.l0)) * (p.E * p.I) =
      -(ω₁ ^ 2 - ω₂ ^ 2) * (p.m * fL₁ p.l0 * fL₂ p.l0) := by
    calc (((p.kappa - ω₁ ^ 2 * p.m) / (p.E * p.I)) * fL₁ p.l0 * fL₂ p.l0 -
            fL₁ p.l0 * (((p.kappa - ω₂ ^ 2 * p.m) / (p.E * p.I)) * fL₂ p.l0)) * (p.E * p.I)
        = ((p.kappa - ω₁ ^ 2 * p.m) / (p.E * p.I) * (p.E * p.I)) * (fL₁ p.l0 * fL₂ p.l0) -
            ((p.kappa - ω₂ ^ 2 * p.m) / (p.E * p.I) * (p.E * p.I)) * (fL₁ p.l0 * fL₂ p.l0) := by
            ring
      _ = (p.kappa - ω₁ ^ 2 * p.m) * (fL₁ p.l0 * fL₂ p.l0) -
            (p.kappa - ω₂ ^ 2 * p.m) * (fL₁ p.l0 * fL₂ p.l0) := by
            rw [div_mul_cancel₀ _ hEI, div_mul_cancel₀ _ hEI]
      _ = -(ω₁ ^ 2 - ω₂ ^ 2) * (p.m * fL₁ p.l0 * fL₂ p.l0) := by ring
  rw [hlhs_simp, hrhs_simp, ← hint_split, ← hW₁_l0, ← hW₂_l0] at hsum_EI
  rw [tildeHInner_def]
  linarith [hsum_EI]

/-- Exact $\tilde H$-orthogonality: eigenfunctions corresponding to distinct positive frequencies
`ω₁ ≠ ω₂` are orthogonal with respect to `tildeHInner p`. -/
theorem tildeHInner_eq_zero_of_ne (p : BeamParams) {ω₁ ω₂ : ℝ}
    (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) (hne : ω₁ ≠ ω₂) {W₁ W₂ : ℝ → ℝ}
    (hW₁ : IsBeamEigenfunction p ω₁ W₁) (hW₂ : IsBeamEigenfunction p ω₂ W₂) :
    tildeHInner p W₁ W₂ = 0 := by
  have hsq_ne : ω₁ ^ 2 - ω₂ ^ 2 ≠ 0 := by
    intro h0
    have hsq : ω₁ ^ 2 = ω₂ ^ 2 := sub_eq_zero.mp h0
    have heq : ω₁ = ω₂ := (sq_eq_sq₀ hω₁.le hω₂.le).mp hsq
    exact hne heq
  exact (mul_eq_zero.mp (mul_sub_sq_tildeHInner_eq_zero p hω₁ hω₂ hW₁ hW₂)).resolve_left hsq_ne

/-! ### 2. Non-Resonant Eigenspace Simplicity and Double-Root Counterexample -/

/-- Non-resonant eigenspace simplicity: if `ω > 0` satisfies
`¬ (Real.sin (μ * p.l0) = 0 ∧ Real.sin (μ * (p.l - p.l0)) = 0)` where `μ = beamMu p ω`, and
`W₀` is a nonzero eigenfunction at frequency `ω`, then every eigenfunction `W` at frequency `ω` is
a scalar multiple of `W₀` on `[0, l]`. -/
theorem beamEigenfunction_unique_up_to_smul (p : BeamParams) {ω : ℝ} (hω : 0 < ω)
    (hnres : ¬ (Real.sin (beamMu p ω * p.l0) = 0 ∧
      Real.sin (beamMu p ω * (p.l - p.l0)) = 0))
    {W₀ W : ℝ → ℝ} (hW₀ : IsBeamEigenfunction p ω W₀)
    (hW₀_ne : ∃ x ∈ Icc 0 p.l, W₀ x ≠ 0) (hW : IsBeamEigenfunction p ω W) :
    ∃ c : ℝ, EqOn W (c • W₀) (Icc 0 p.l) := by
  let μ := beamMu p ω
  have hμ_pos : 0 < μ := beamMu_pos p hω
  let a := μ * p.l0; let b := μ * (p.l - p.l0)
  let S₁ := Real.sin a; let C₁ := Real.cos a
  let SH₁ := Real.sinh a; let CH₁ := Real.cosh a
  let S₂ := Real.sin b; let C₂ := Real.cos b
  let SH₂ := Real.sinh b; let CH₂ := Real.cosh b
  have hSH₁_pos : 0 < SH₁ := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l0_pos)
  have hSH₂_pos : 0 < SH₂ := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l_sub_l0_pos)
  have hab_add : a + b = μ * p.l := by simp only [a, b]; ring
  have hsin_l : Real.sin (μ * p.l) = S₁ * C₂ + C₁ * S₂ := by rw [← hab_add, Real.sin_add]
  have hsinh_l : Real.sinh (μ * p.l) = SH₁ * CH₂ + CH₁ * SH₂ := by rw [← hab_add, Real.sinh_add]
  have hsh_l_pos : 0 < Real.sinh (μ * p.l) := Real.sinh_pos_iff.mpr (mul_pos hμ_pos p.l_pos)
  -- Helper: any eigenfunction at non-resonant `ω` has `(A₁, B₁, A₂, B₂)` proportional to the
  -- canonical vector `(-sinh(μ l) S₂, sin(μ l) SH₂, -sinh(μ l) S₁, sin(μ l) SH₁)`.
  have hprop : ∀ {U : ℝ → ℝ}, IsBeamEigenfunction p ω U →
      ∃ γ : ℝ, EqOn U
        (fun x ↦ γ * if x ≤ p.l0
          then leftBeamBasis μ (-Real.sinh (μ * p.l) * S₂) (Real.sin (μ * p.l) * SH₂) x
          else rightBeamBasis μ p.l (-Real.sinh (μ * p.l) * S₁) (Real.sin (μ * p.l) * SH₁) x)
        (Icc 0 p.l) := by
    intro U hU
    obtain ⟨A₁, B₁, A₂, B₂, heqL, heqR, hm0, hm1, hm2, _⟩ :=
      beamEigenfunction_representation p hω hU
    have hm0' : A₁ * S₁ + B₁ * SH₁ = A₂ * S₂ + B₂ * SH₂ := by
      simpa only [leftBeamBasis_apply, rightBeamBasis_apply, a, b, S₁, SH₁, S₂, SH₂] using hm0
    have hm2' : -A₁ * S₁ + B₁ * SH₁ = -A₂ * S₂ + B₂ * SH₂ := by
      rw [iteratedDeriv_two_leftBeamBasis, iteratedDeriv_two_rightBeamBasis] at hm2
      exact mul_left_cancel₀ (pow_ne_zero 2 hμ_pos.ne') hm2
    have hAS : A₁ * S₁ = A₂ * S₂ := by linarith
    have hBSH : B₁ * SH₁ = B₂ * SH₂ := by linarith
    have hm1' : A₁ * C₁ + A₂ * C₂ + B₁ * CH₁ + B₂ * CH₂ = 0 := by
      rw [deriv_leftBeamBasis, deriv_rightBeamBasis] at hm1
      refine mul_left_cancel₀ hμ_pos.ne' ?_
      change μ * (A₁ * Real.cos a + A₂ * Real.cos b + B₁ * Real.cosh a + B₂ * Real.cosh b) = μ * 0
      have hm1_val : μ * (A₁ * Real.cos a + B₁ * Real.cosh a) =
          -μ * (A₂ * Real.cos b + B₂ * Real.cosh b) := hm1
      linarith [hm1_val]
    let kB := B₁ / SH₂
    have hB₁_eq : B₁ = kB * SH₂ := by dsimp only [kB]; field_simp [hSH₂_pos.ne']
    have hB₂_eq : B₂ = kB * SH₁ := by
      dsimp only [kB]; field_simp [hSH₁_pos.ne', hSH₂_pos.ne']; linarith [hBSH]
    have hB_sum_CH : B₁ * CH₁ + B₂ * CH₂ = kB * Real.sinh (μ * p.l) := by
      rw [hB₁_eq, hB₂_eq, hsinh_l]; ring
    have hA₁_sin : A₁ * Real.sin (μ * p.l) = -kB * Real.sinh (μ * p.l) * S₂ := by
      rw [hsin_l]
      have hcalc : A₁ * (S₁ * C₂ + C₁ * S₂) = -(B₁ * CH₁ + B₂ * CH₂) * S₂ := by
        calc A₁ * (S₁ * C₂ + C₁ * S₂) = (A₁ * S₁) * C₂ + (A₁ * C₁) * S₂ := by ring
          _ = (A₂ * S₂) * C₂ + (-A₂ * C₂ - (B₁ * CH₁ + B₂ * CH₂)) * S₂ := by
              rw [hAS, show A₁ * C₁ = -A₂ * C₂ - (B₁ * CH₁ + B₂ * CH₂) by linarith [hm1']]
          _ = -(B₁ * CH₁ + B₂ * CH₂) * S₂ := by ring
      rw [hcalc, hB_sum_CH]; ring
    have hA₂_sin : A₂ * Real.sin (μ * p.l) = -kB * Real.sinh (μ * p.l) * S₁ := by
      rw [hsin_l]
      have hcalc : A₂ * (S₁ * C₂ + C₁ * S₂) = -(B₁ * CH₁ + B₂ * CH₂) * S₁ := by
        calc A₂ * (S₁ * C₂ + C₁ * S₂) = (A₂ * S₂) * C₁ + (A₂ * C₂) * S₁ := by ring
          _ = (A₁ * S₁) * C₁ + (-A₁ * C₁ - (B₁ * CH₁ + B₂ * CH₂)) * S₁ := by
              rw [← hAS, show A₂ * C₂ = -A₁ * C₁ - (B₁ * CH₁ + B₂ * CH₂) by linarith [hm1']]
          _ = -(B₁ * CH₁ + B₂ * CH₂) * S₁ := by ring
      rw [hcalc, hB_sum_CH]; ring
    by_cases hsin_l0 : Real.sin (μ * p.l) = 0
    · rw [hsin_l0, mul_zero] at hA₁_sin hA₂_sin
      have hkB0 : kB = 0 := by
        rw [not_and_or] at hnres
        rcases hnres with hS₁_ne | hS₂_ne
        · have h1 : -kB * Real.sinh (μ * p.l) = 0 :=
            (mul_eq_zero.mp hA₂_sin.symm).resolve_right hS₁_ne
          have h2 : -kB = 0 := (mul_eq_zero.mp h1).resolve_right hsh_l_pos.ne'
          linarith
        · have h1 : -kB * Real.sinh (μ * p.l) = 0 :=
            (mul_eq_zero.mp hA₁_sin.symm).resolve_right hS₂_ne
          have h2 : -kB = 0 := (mul_eq_zero.mp h1).resolve_right hsh_l_pos.ne'
          linarith
      have hB0 : B₁ = 0 ∧ B₂ = 0 := by
        rw [hB₁_eq, hB₂_eq, hkB0, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩
      have hS₁_ne : S₁ ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_add] at hsin_l
        have hC₁_ne : C₁ ≠ 0 := by
          intro hC0
          have hsc := Real.sin_sq_add_cos_sq a; change S₁ ^ 2 + C₁ ^ 2 = 1 at hsc
          rw [h0, hC0] at hsc; norm_num at hsc
        have hS₂0 : S₂ = 0 := (mul_eq_zero.mp (hsin_l.symm.trans hsin_l0)).resolve_left hC₁_ne
        exact hnres ⟨h0, hS₂0⟩
      have hS₂_ne : S₂ ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at hsin_l
        have hC₂_ne : C₂ ≠ 0 := by
          intro hC0
          have hsc := Real.sin_sq_add_cos_sq b; change S₂ ^ 2 + C₂ ^ 2 = 1 at hsc
          rw [h0, hC0] at hsc; norm_num at hsc
        have hS₁0 : S₁ = 0 := (mul_eq_zero.mp (hsin_l.symm.trans hsin_l0)).resolve_right hC₂_ne
        exact hnres ⟨hS₁0, h0⟩
      let γ := -A₁ / (Real.sinh (μ * p.l) * S₂)
      have hA₁_eq : A₁ = γ * (-Real.sinh (μ * p.l) * S₂) := by
        dsimp only [γ]; field_simp [hsh_l_pos.ne', hS₂_ne]
      have hA₂_eq : A₂ = γ * (-Real.sinh (μ * p.l) * S₁) := by
        dsimp only [γ]; field_simp [hsh_l_pos.ne', hS₂_ne]; linarith [hAS]
      refine ⟨γ, fun x hx ↦ ?_⟩
      dsimp only
      split_ifs with hle
      · rw [heqL ⟨hx.1, hle⟩, hA₁_eq, hB0.1, hsin_l0]
        simp only [leftBeamBasis_apply]; ring
      · rw [heqR ⟨le_of_not_ge hle, hx.2⟩, hA₂_eq, hB0.2, hsin_l0]
        simp only [rightBeamBasis_apply]; ring
    · let γ := kB / Real.sin (μ * p.l)
      have hA₁_eq : A₁ = γ * (-Real.sinh (μ * p.l) * S₂) := by
        dsimp only [γ]; field_simp [hsin_l0]; linarith [hA₁_sin]
      have hA₂_eq : A₂ = γ * (-Real.sinh (μ * p.l) * S₁) := by
        dsimp only [γ]; field_simp [hsin_l0]; linarith [hA₂_sin]
      have hB₁_eq' : B₁ = γ * (Real.sin (μ * p.l) * SH₂) := by
        dsimp only [γ]; field_simp [hsin_l0]; linarith [hB₁_eq]
      have hB₂_eq' : B₂ = γ * (Real.sin (μ * p.l) * SH₁) := by
        dsimp only [γ]; field_simp [hsin_l0]; linarith [hB₂_eq]
      refine ⟨γ, fun x hx ↦ ?_⟩
      dsimp only
      split_ifs with hle
      · rw [heqL ⟨hx.1, hle⟩, hA₁_eq, hB₁_eq']
        simp only [leftBeamBasis_apply]; ring
      · rw [heqR ⟨le_of_not_ge hle, hx.2⟩, hA₂_eq, hB₂_eq']
        simp only [rightBeamBasis_apply]; ring
  obtain ⟨γ₀, hγ₀⟩ := hprop hW₀
  obtain ⟨γ, hγ⟩ := hprop hW
  have hγ₀_ne : γ₀ ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hWx⟩ := hW₀_ne
    have hzx := hγ₀ hx
    dsimp only at hzx
    rw [h0, zero_mul] at hzx
    exact hWx hzx
  refine ⟨γ / γ₀, fun x hx ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hγ hx, hγ₀ hx]
  dsimp only
  field_simp [hγ₀_ne]

/-- Erratum counterexample 2: at resonant midpoint attachment (`l = 2`, `l₀ = 1`, `ω = 4 π²`) with
tuned positive spring stiffness `κ = (4 π²)² + 4 (2 π)³ cosh(2 π) / sinh(2 π) > 0`, the frequency
`ω = 4 π²` is a root of `beamCharDet p` whose eigenspace contains two linearly independent modes
`W₁` (`W₁(1) = 0`, `W₁(1/4) = 1`) and `W₂` (`W₂(1) = sinh(2 π) > 0`). -/
theorem doubleRoot_eigenfunction_dim_two_counterexample :
    let κ : ℝ := (4 * Real.pi ^ 2) ^ 2 +
      4 * (2 * Real.pi) ^ 3 * Real.cosh (2 * Real.pi) / Real.sinh (2 * Real.pi)
    have hκ : 0 < κ := add_pos (by positivity)
      (div_pos (mul_pos (by positivity) (Real.cosh_pos _))
        (Real.sinh_pos_iff.mpr (by positivity)))
    let p := midpointBeamParams κ hκ
    let ω : ℝ := 4 * Real.pi ^ 2
    ∃ W₁ W₂ : ℝ → ℝ,
      IsBeamEigenfunction p ω W₁ ∧ IsBeamEigenfunction p ω W₂ ∧
      beamCharDet p ω = 0 ∧
      W₁ 1 = 0 ∧ W₁ (1 / 4) = 1 ∧ W₂ 1 = Real.sinh (2 * Real.pi) ∧ W₂ 1 ≠ 0 ∧
      (∀ c₁ c₂ : ℝ, EqOn (c₁ • W₁ + c₂ • W₂) 0 (Icc 0 p.l) → c₁ = 0 ∧ c₂ = 0) := by
  dsimp only
  have hsh : 0 < Real.sinh (2 * Real.pi) := Real.sinh_pos_iff.mpr (by positivity)
  let κ : ℝ := (4 * Real.pi ^ 2) ^ 2 +
    4 * (2 * Real.pi) ^ 3 * Real.cosh (2 * Real.pi) / Real.sinh (2 * Real.pi)
  have hκ : 0 < κ := add_pos (by positivity)
    (div_pos (mul_pos (by positivity) (Real.cosh_pos _)) hsh)
  let p := midpointBeamParams κ hκ
  let ω : ℝ := 4 * Real.pi ^ 2
  have hω : 0 < ω := by positivity
  have hμ : beamMu p ω = 2 * Real.pi := by
    simp only [beamMu_apply, p, ω, midpointBeamParams_rho, midpointBeamParams_E,
      midpointBeamParams_I]
    have hsq : (4 * Real.pi ^ 2 : ℝ) = (2 * Real.pi) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]; norm_num
  let W₁ : ℝ → ℝ := fun x ↦
    if x ≤ p.l0 then leftBeamBasis (beamMu p ω) 1 0 x
    else rightBeamBasis (beamMu p ω) p.l (-1) 0 x
  let A := -Real.cosh (2 * Real.pi)
  let W₂ : ℝ → ℝ := fun x ↦
    if x ≤ p.l0 then leftBeamBasis (beamMu p ω) A 1 x
    else rightBeamBasis (beamMu p ω) p.l A 1 x
  have h21 : (2 : ℝ) - 1 = 1 := by ring
  have hW₁_eig : IsBeamEigenfunction p ω W₁ := by
    refine piecewise_beamBasis_isBeamEigenfunction p hω 1 0 (-1) 0 ?_ ?_ ?_ ?_
    · rw [hμ]; simp [leftBeamBasis_apply, rightBeamBasis_apply, p, h21]
    · rw [deriv_leftBeamBasis, deriv_rightBeamBasis, hμ]
      simp [p, h21]
    · rw [iteratedDeriv_two_leftBeamBasis, iteratedDeriv_two_rightBeamBasis, hμ]
      simp [p, h21]
    · rw [iteratedDeriv_three_leftBeamBasis, iteratedDeriv_three_rightBeamBasis, hμ]
      simp [leftBeamBasis_apply, p, h21]
  have hW₂_eig : IsBeamEigenfunction p ω W₂ := by
    refine piecewise_beamBasis_isBeamEigenfunction p hω A 1 A 1 ?_ ?_ ?_ ?_
    · rw [hμ]; simp [leftBeamBasis_apply, rightBeamBasis_apply, p, h21]
    · rw [deriv_leftBeamBasis, deriv_rightBeamBasis, hμ]
      simp only [p, midpointBeamParams_l, midpointBeamParams_l0, A, h21, mul_one, Real.cos_two_pi]
      ring
    · rw [iteratedDeriv_two_leftBeamBasis, iteratedDeriv_two_rightBeamBasis, hμ]
      simp [p, h21]
    · rw [iteratedDeriv_three_rightBeamBasis, iteratedDeriv_three_leftBeamBasis, hμ]
      simp only [leftBeamBasis_apply, p, midpointBeamParams_l, midpointBeamParams_l0,
        midpointBeamParams_kappa, midpointBeamParams_m, midpointBeamParams_E,
        midpointBeamParams_I, A, ω, κ, h21, mul_one, Real.sin_two_pi, Real.cos_two_pi]
      field_simp [hsh.ne']
      ring
  have hW₁_1 : W₁ 1 = 0 := by
    have hle1 : (1 : ℝ) ≤ p.l0 := by simp [p]
    dsimp only [W₁]
    split_ifs
    simp [leftBeamBasis_apply, hμ]
  have hW₁_quarter : W₁ (1 / 4) = 1 := by
    have hle : (1 / 4 : ℝ) ≤ p.l0 := by simp [p]; norm_num
    dsimp only [W₁]
    split_ifs
    simp only [leftBeamBasis_apply, hμ, one_mul, zero_mul, add_zero]
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hW₂_1 : W₂ 1 = Real.sinh (2 * Real.pi) := by
    have hle1 : (1 : ℝ) ≤ p.l0 := by simp [p]
    dsimp only [W₂]
    split_ifs
    simp [leftBeamBasis_apply, hμ]
  have hdet0 : beamCharDet p ω = 0 :=
    (beamCharDet_eq_zero_iff_exists_eigenfunction p hω).mpr
      ⟨W₁, hW₁_eig, 1 / 4, ⟨by norm_num, by simp [p]; norm_num⟩,
        by rw [hW₁_quarter]; exact one_ne_zero⟩
  refine ⟨W₁, W₂, hW₁_eig, hW₂_eig, hdet0, hW₁_1, hW₁_quarter, hW₂_1,
    by rw [hW₂_1]; exact hsh.ne', ?_⟩
  intro c₁ c₂ hcomb
  have hx1 : (1 : ℝ) ∈ Icc 0 p.l := ⟨by norm_num, by simp [p]⟩
  have hx4 : (1 / 4 : ℝ) ∈ Icc 0 p.l := ⟨by norm_num, by simp [p]; norm_num⟩
  have h_at_1 := hcomb hx1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hW₁_1, hW₂_1, mul_zero,
    zero_add] at h_at_1
  have hc₂ : c₂ = 0 := (mul_eq_zero.mp h_at_1).resolve_right hsh.ne'
  have h_at_4 := hcomb hx4
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc₂, zero_mul, add_zero,
    hW₁_quarter, mul_one] at h_at_4
  exact ⟨h_at_4, hc₂⟩

end Papers.arxiv_2211_01918
