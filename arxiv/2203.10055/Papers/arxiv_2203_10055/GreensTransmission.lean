module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schlosser, "Time evolution of
   superoscillations for the Schr\"odinger equation in $\mathbb{R}\setminus\{0\}$",
   arXiv:2203.10055 (v1), https://arxiv.org/abs/2203.10055. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10055.GreensCore
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Damped Fresnel Representations and Transmission Condition for Theorem 3.3

This module provides shared damped Fresnel bounds (`greensExt_damped_eq_of_core`,
`real_fresnel_integrable_damped`, etc.) and proves Step 3 of Theorem 3.3
(`satz_Greensfunction`) from Peter Schlosser, *Time evolution of superoscillations for the
Schrödinger equation on `ℝ \ {0}`*, `arXiv:2203.10055v1`, `main.tex:495-528`, factored under
`SatisfiesGreensCoreOn (doubleSector α)` for reuse in Corollary 3.4.

## Main declarations

* `Papers.«arxiv-2203.10055».satisfiesTransmission_waveFunction_of_core`: Step 3 of Theorem 3.3
  (`main.tex:495-528`).
-/

public section

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology ENNReal Real Interval Matrix

namespace Papers.arxiv_2203_10055

/-! ### Shared growth, damping, and boundary-domination helpers -/

private lemma greensSinPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.sin α :=
  Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [Real.pi_pos, hα.2])

private lemma greensCosPos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) : 0 < Real.cos α :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, hα.2], hα.2⟩

private lemma rotRayC_eq (α y : ℝ) :
    rotRayC α y = (y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := rfl

lemma greensMaxMemIoo {p q : ℝ} (hp : p ∈ Ioo 0 2) (hq : q ∈ Ioo 0 2) : max p q ∈ Ioo 0 2 :=
  ⟨lt_of_lt_of_le hp.1 (le_max_left p q), max_lt hp.2 hq.2⟩

lemma greensRpowLeOneAdd {p q r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) (hpq : p ≤ q) :
    r ^ p ≤ 1 + r ^ q := by
  rcases le_or_gt r 1 with hr1 | hr1
  · linarith [Real.rpow_le_one hr hr1 hp.le, Real.rpow_nonneg hr q]
  · linarith [Real.rpow_le_rpow_of_exponent_le hr1.le hpq]

lemma greensCombinedExpBound {p q : ℝ} (hp : p ∈ Ioo 0 2) (hq : q ∈ Ioo 0 2)
    {A₀ B₀ A B : ℝ} (hA₀ : 0 ≤ A₀) (hB₀ : 0 ≤ B₀) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {g F : ℂ → ℂ} {z : ℂ} (hg : ‖g z‖ ≤ A₀ * Real.exp (B₀ * ‖z‖ ^ p))
    (hF : ‖F z‖ ≤ A * Real.exp (B * ‖z‖ ^ q)) :
    ‖g z * F z‖ ≤ (A * A₀ * Real.exp (B₀ + B)) * Real.exp ((B₀ + B) * ‖z‖ ^ max p q) := by
  have hp_le := greensRpowLeOneAdd hp.1 (norm_nonneg z) (le_max_left p q)
  have hq_le := greensRpowLeOneAdd hq.1 (norm_nonneg z) (le_max_right p q)
  calc
    ‖g z * F z‖ = ‖g z‖ * ‖F z‖ := norm_mul _ _
    _ ≤ (A₀ * Real.exp (B₀ * ‖z‖ ^ p)) * (A * Real.exp (B * ‖z‖ ^ q)) :=
      mul_le_mul hg hF (norm_nonneg _) (mul_nonneg hA₀ (Real.exp_nonneg _))
    _ = A * A₀ * Real.exp (B₀ * ‖z‖ ^ p + B * ‖z‖ ^ q) := by rw [Real.exp_add]; ring
    _ ≤ A * A₀ * Real.exp ((B₀ + B) * (1 + ‖z‖ ^ max p q)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hA hA₀)
      nlinarith [mul_le_mul_of_nonneg_left hp_le hB₀, mul_le_mul_of_nonneg_left hq_le hB]
    _ = (A * A₀ * Real.exp (B₀ + B)) * Real.exp ((B₀ + B) * ‖z‖ ^ max p q) := by
      rw [mul_add, mul_one, Real.exp_add]; ring

lemma greensExpRpowPairLe {p q : ℝ} (hp : p ∈ Ioo 0 2) (hq : q ∈ Ioo 0 2)
    {MA MB Bk AF BF : ℝ} (hMA : 0 ≤ MA) (hBk_nn : 0 ≤ Bk) (hAF : 0 ≤ AF) (hBF : 0 ≤ BF)
    (hBk_le : Bk + BF ≤ MB) {y u : ℝ} (hv : u ≤ MA * Real.exp (Bk * |y| ^ p))
    {w : ℂ} (hw : ‖w‖ ≤ AF * Real.exp (BF * |y| ^ q)) :
    u * ‖w‖ ≤ AF * MA * Real.exp MB * Real.exp (MB * |y| ^ max p q) := by
  have hp_le := greensRpowLeOneAdd hp.1 (abs_nonneg y) (le_max_left p q)
  have hq_le := greensRpowLeOneAdd hq.1 (abs_nonneg y) (le_max_right p q)
  calc
    u * ‖w‖ ≤ (MA * Real.exp (Bk * |y| ^ p)) * (AF * Real.exp (BF * |y| ^ q)) :=
      mul_le_mul hv hw (norm_nonneg _) (mul_nonneg hMA (Real.exp_nonneg _))
    _ = AF * MA * Real.exp (Bk * |y| ^ p + BF * |y| ^ q) := by rw [Real.exp_add]; ring
    _ ≤ AF * MA * Real.exp (MB * (1 + |y| ^ max p q)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (mul_nonneg hAF hMA)
      have h1 := mul_le_mul_of_nonneg_left hp_le hBk_nn
      have h2 := mul_le_mul_of_nonneg_left hq_le hBF
      nlinarith [mul_le_mul_of_nonneg_right hBk_le (by positivity : 0 ≤ 1 + |y| ^ max p q)]
    _ = AF * MA * Real.exp MB * Real.exp (MB * |y| ^ max p q) := by
      rw [mul_add, mul_one, Real.exp_add]; ring

lemma greensRealPhaseNormOne (a_val x y : ℝ) :
    ‖Complex.exp (Complex.I * (a_val : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2)‖ = 1 := by
  have hre : (Complex.I * (a_val : ℂ) * ((y : ℂ) - (x : ℂ)) ^ 2).re = 0 := by
    simp [sq, Complex.mul_re, Complex.mul_im]
  rw [Complex.norm_exp, hre, Real.exp_zero]

lemma greensNormPhaseExpRotRayC (α a_val x y : ℝ) :
    ‖Complex.exp (Complex.I * (a_val : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ ≤
      Real.exp (-(2 * a_val * Real.sin α * Real.cos α) * y ^ 2 + 2 * |a_val| * |x| * |y|) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  rw [show (Complex.I * (a_val : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2).re =
      -(2 * a_val * Real.sin α * Real.cos α) * y ^ 2 + 2 * (a_val * x * Real.sin α) * y by
    rw [rotRayC_eq]
    simp [sq, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]; ring]
  have hprod : (a_val * x * Real.sin α) * y ≤ |a_val| * |x| * |y| := (le_abs_self _).trans <|
    (by rw [abs_mul, abs_mul, abs_mul] : |(a_val * x * Real.sin α) * y| = _).trans_le <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one α)
        (by positivity)) (abs_nonneg y)).trans_eq (by ring)
  linarith

private lemma ae_ne_zero : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by
  rw [ae_iff]; exact measure_mono_null (fun (y : ℝ) hy ↦ not_not.mp hy) (measure_singleton 0)

private lemma norm_exp_damp_rotRayC (α ε y : ℝ) (hε : 0 ≤ ε) :
    ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2)‖ =
      Real.exp (-ε * (Real.cos α ^ 2 - Real.sin α ^ 2) * y ^ 2) ∧
    ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2)‖ ≤ Real.exp (ε * y ^ 2) := by
  have hre : (-(ε : ℂ) * (rotRayC α y) ^ 2).re =
      -ε * (Real.cos α ^ 2 - Real.sin α ^ 2) * y ^ 2 := by
    rw [rotRayC_eq]
    simp [sq, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]; ring
  have hnorm : ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2)‖ =
      Real.exp (-ε * (Real.cos α ^ 2 - Real.sin α ^ 2) * y ^ 2) := by
    rw [Complex.norm_exp, hre]
  refine ⟨hnorm, hnorm.symm ▸ Real.exp_le_exp.mpr ?_⟩
  have hcos_sq : -(Real.cos α ^ 2 - Real.sin α ^ 2) ≤ 1 := by
    linarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.cos α)]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos_sq hε) (sq_nonneg y)]

private lemma norm_exp_damp_rotRayC_sub_one_le (α ε y : ℝ) (hε : 0 ≤ ε) :
    ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) - 1‖ ≤
      2 * (ε * y ^ 2) * Real.exp (ε * y ^ 2) := by
  have hnorm_z : ‖-(ε : ℂ) * (rotRayC α y) ^ 2‖ = ε * y ^ 2 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε, norm_pow, norm_rotRayC,
      sq_abs]
  by_cases hle : ε * y ^ 2 ≤ 1
  · have h1 := Complex.norm_exp_sub_one_le (hnorm_z ▸ hle)
    rw [hnorm_z] at h1
    exact h1.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  · have hgt : 1 < ε * y ^ 2 := lt_of_not_ge hle
    have hexp := (norm_exp_damp_rotRayC α ε y hε).2
    have h1_le : (1 : ℝ) ≤ Real.exp (ε * y ^ 2) := Real.one_le_exp (by positivity)
    calc
      ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) - 1‖ ≤
          ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.exp (ε * y ^ 2) := by rw [norm_one]; linarith
      _ ≤ 2 * (ε * y ^ 2) * Real.exp (ε * y ^ 2) := by
        nlinarith [Real.exp_pos (ε * y ^ 2)]

private lemma one_add_abs_le_exp_two_abs (u : ℝ) : 1 + |u| ≤ Real.exp (2 * |u|) :=
  (by linarith [abs_nonneg u] : 1 + |u| ≤ 2 * |u| + 1).trans (Real.add_one_le_exp (2 * |u|))

private lemma c₀_lt_two_div_tan {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) {a_val : ℝ}
    (ha : 0 < a_val) : a_val * Real.sin α * Real.cos α < 2 * a_val / Real.tan α := by
  have hsin := greensSinPos hα; have hcos := greensCosPos hα
  rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, lt_div_iff₀ hsin]
  have hsq : Real.sin α ^ 2 * Real.cos α ≤ 1 * Real.cos α :=
    mul_le_mul_of_nonneg_right (by linarith [Real.sin_sq_add_cos_sq α, sq_nonneg (Real.cos α)])
      hcos.le
  nlinarith

private lemma integrable_sq_mul_exp {p q : ℝ} (hp : p ∈ Ioo 0 2) (hq : q ∈ Ioo 0 2)
    {c L B_exp : ℝ} (hc_pos : 0 < c) (hBe : 0 ≤ B_exp) :
    Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-c * y ^ 2 + L * |y| + B_exp * |y| ^ max p q))
      volume := by
  have hpoly_y2 : ∀ y : ℝ, y ^ 2 ≤ Real.exp (2 * |y|) := fun y ↦ by
    have h1 : |y| ≤ Real.exp |y| := (by linarith : |y| ≤ |y| + 1).trans (Real.add_one_le_exp |y|)
    calc
      y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      _ ≤ (Real.exp |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) h1 2
      _ = Real.exp (2 * |y|) := by rw [sq, ← Real.exp_add, two_mul]
  have hint2 := integrable_exp_quad_lin_rpow_real (half_pos hc_pos) (L + 2) hBe
    (greensMaxMemIoo hp hq)
  have hcont : Continuous (fun y : ℝ ↦
      y ^ 2 * Real.exp (-c * y ^ 2 + L * |y| + B_exp * |y| ^ max p q)) :=
    (continuous_pow 2).mul (Real.continuous_exp.comp (((continuous_const.mul
      (continuous_pow 2)).add (continuous_const.mul continuous_abs)).add
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦
        Or.inr (greensMaxMemIoo hp hq).1.le))))
  refine hint2.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg y) (Real.exp_nonneg _))]
  have hex : Real.exp (2 * |y|) * Real.exp (-c * y ^ 2 + L * |y| + B_exp * |y| ^ max p q) ≤
      Real.exp (-(c / 2) * y ^ 2 + (L + 2) * |y| + B_exp * |y| ^ max p q) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (c / 2) * y ^ 2 := by positivity
    linarith
  exact (mul_le_mul_of_nonneg_right (hpoly_y2 y) (Real.exp_nonneg _)).trans hex

private lemma deriv_x_G_eq_Gext {α : ℝ}
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) {y : ℝ} (hy : y ≠ 0) :
    deriv (fun s ↦ G t s y) x = deriv (fun s ↦ Gext t s (y : ℂ)) x := by
  rw [satisfiesGreensCoreOn_def] at hcore
  have hev : (fun s ↦ G t s y) =ᶠ[𝓝 x] fun s ↦ Gext t s (y : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with s hs; exact (hcore.2.1 t ht s hs y hy).symm
  exact hev.deriv_eq

private lemma greensExt_damped_eq_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) {ε : ℝ}
    (hε0 : 0 < ε) (hε_lt : ε < 2 * a t / Real.tan α) :
    (∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) =
      Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
        Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
          Gext t x (rotRayC α y) * F (rotRayC α y) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, hreal, hhol, _, _, _, haPos, _, p, hp, A₀, _, _, B₀, _, _, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
  let f : ℂ → ℂ := fun z ↦ reducedGreensKernel a Gext t x z * F z
  have hred_cont : ContinuousOn (fun z ↦ reducedGreensKernel a Gext t x z) (doubleSector α) :=
    ((Continuous.continuousOn (Complex.continuous_exp.comp
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)))).mul
      (hhol t ht x hx).1).congr fun z _ ↦ reducedGreensKernel_def a Gext t x z
  have hred_holo : DifferentiableOn ℂ (fun z ↦ reducedGreensKernel a Gext t x z)
      (interior (doubleSector α)) :=
    ((Differentiable.differentiableOn (Complex.differentiable_exp.comp
      (Differentiable.const_mul
        ((differentiable_id.sub_const (x : ℂ)).mul (differentiable_id.sub_const (x : ℂ)))
        (-Complex.I * (a t : ℂ))))).mul
      (hhol t ht x hx).2).congr fun z _ ↦ by
        simp only [reducedGreensKernel_def, Function.comp_apply, Pi.mul_apply, id_eq, sq]
  have hf_cont : ContinuousOn f (doubleSector α) := hred_cont.mul hF_diff.continuous.continuousOn
  have hf_holo : DifferentiableOn ℂ f (interior (doubleSector α)) :=
    hred_holo.mul hF_diff.differentiableOn
  have hA₀ := (hc A₀ (by simp)).2 t ht x hx; have hB₀ := (hc B₀ (by simp)).2 t ht x hx
  have hident := fresnel_integral_doubleSector_without_limit (x := x) (haPos t ht) hα hf_cont
    hf_holo (by positivity) (by positivity) (greensMaxMemIoo hp hq)
    (fun z hz ↦ greensCombinedExpBound hp hq hA₀ hB₀ hAF hBF
      (hbnd t ht x hx z hz).1 (hF_bnd z)) 0 hε0 hε_lt
  have hae_L : (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
      Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - x) ^ 2) * f y) =ᵐ[volume]
      (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) := by
    filter_upwards [ae_ne_zero] with y hy0
    dsimp only [f]
    rw [Complex.ofReal_zero, sub_zero, ← mul_assoc _ (reducedGreensKernel _ _ _ _ _),
      mul_assoc (Complex.exp (-(ε : ℂ) * (y : ℂ) ^ 2)), ← greensExt_eq_exp_mul_reduced,
      hreal t ht x hx y hy0, Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hR_eq : (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * (rotRayC α y - (0 : ℝ)) ^ 2) *
      Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - x) ^ 2) * f (rotRayC α y)) =
      (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
        Gext t x (rotRayC α y) * F (rotRayC α y)) := by
    ext y; dsimp only [f]
    rw [Complex.ofReal_zero, sub_zero, ← mul_assoc _ (reducedGreensKernel _ _ _ _ _),
      mul_assoc (Complex.exp (-(ε : ℂ) * _)), ← greensExt_eq_exp_mul_reduced]
  calc
    (∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) =
        ∫ y : ℝ, Complex.exp (-(ε : ℂ) * ((y : ℂ) - (0 : ℝ)) ^ 2) *
          Complex.exp (Complex.I * (a t : ℂ) * ((y : ℂ) - x) ^ 2) * f y :=
      (integral_congr_ae hae_L).symm
    _ = Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
          Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
            Gext t x (rotRayC α y) * F (rotRayC α y) := by
      have hR_eq' : (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) *
            ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - (0 : ℝ)) ^ 2) *
            Complex.exp (Complex.I * (a t : ℂ) *
              ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I) - x) ^ 2) *
            f ((y : ℂ) * Complex.exp ((α : ℂ) * Complex.I))) =
          (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
            Gext t x (rotRayC α y) * F (rotRayC α y)) := by
        simp_rw [← rotRayC_eq]; exact hR_eq
      rw [← hR_eq']
      exact hident

private lemma damped_integrable_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε_lt : ε < a t * Real.sin α * Real.cos α) :
    Integrable (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
      Gext t x (rotRayC α y) * F (rotRayC α y)) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, hhol, _, _, _, haPos, _, p, hp, A₀, _, _, B₀, _, _, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
  have hsin := greensSinPos hα; have hcos := greensCosPos hα
  have hat_pos : 0 < a t := haPos t ht
  set c₀ : ℝ := a t * Real.sin α * Real.cos α
  have hc₀_pos : 0 < c₀ := by positivity
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
        Gext t x (rotRayC α y) * F (rotRayC α y)) volume := by
    have hcont : ContinuousOn (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
        Gext t x (rotRayC α y) * F (rotRayC α y)) puncturedReal :=
      (((Continuous.continuousOn (by fun_prop)).mul ((hhol t ht x hx).1.comp (by fun_prop)
        fun y hy ↦ mul_exp_I_mem_doubleSector hα (mem_puncturedReal_iff.mp hy))).mul
        (hF_diff.continuous.comp (by fun_prop)).continuousOn)
    refine (measurable_piecewise_punctured_of_continuousOn hcont).aestronglyMeasurable.congr ?_
    filter_upwards [ae_ne_zero] with y hy
    exact Set.indicator_of_mem (mem_puncturedReal_iff.mpr hy) _
  have hA₀ := (hc A₀ (by simp)).2 t ht x hx; have hB₀ := (hc B₀ (by simp)).2 t ht x hx
  let maj : ℝ → ℝ := fun y ↦ AF * A₀ t x * Real.exp (B₀ t x + BF) *
    Real.exp (-c₀ * y ^ 2 + (2 * a t * |x|) * |y| + (B₀ t x + BF) * |y| ^ max p q)
  have hmaj_int : Integrable maj volume :=
    (integrable_exp_quad_lin_rpow_real hc₀_pos (2 * a t * |x|) (by positivity)
      (greensMaxMemIoo hp hq)).const_mul _
  refine hmaj_int.mono' hmeas ?_
  filter_upwards [ae_ne_zero] with y hy0
  rw [norm_mul, norm_mul, greensExt_eq_exp_mul_reduced a Gext t x (rotRayC α y), norm_mul]
  have hdamp := (norm_exp_damp_rotRayC α ε y hε0).2
  have hph := greensNormPhaseExpRotRayC α (a t) x y
  rw [abs_of_pos hat_pos] at hph
  have hFb : ‖F (rotRayC α y)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
    simpa only [norm_rotRayC] using hF_bnd (rotRayC α y)
  have hred := greensExpRpowPairLe hp hq hA₀ hB₀ hAF hBF le_rfl
    (norm_rotRayC α y ▸ (hbnd t ht x hx _ (mul_exp_I_mem_doubleSector hα hy0)).1) hFb
  have hmul : ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2)‖ *
      (‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ *
        ‖reducedGreensKernel a Gext t x (rotRayC α y)‖) * ‖F (rotRayC α y)‖ ≤
      Real.exp (ε * y ^ 2) * Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 +
        2 * a t * |x| * |y|) *
      (AF * A₀ t x * Real.exp (B₀ t x + BF) * Real.exp ((B₀ t x + BF) * |y| ^ max p q)) := by
    rw [mul_assoc (‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2)‖),
      mul_assoc (‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖),
      mul_assoc (Real.exp (ε * y ^ 2))]
    exact mul_le_mul hdamp (mul_le_mul hph hred (by positivity) (Real.exp_nonneg _))
      (by positivity) (Real.exp_nonneg _)
  refine hmul.trans ?_
  dsimp only [maj]
  have hrearr : Real.exp (ε * y ^ 2) *
      Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + 2 * a t * |x| * |y|) *
      (AF * A₀ t x * Real.exp (B₀ t x + BF) * Real.exp ((B₀ t x + BF) * |y| ^ max p q)) =
      AF * A₀ t x * Real.exp (B₀ t x + BF) *
      (Real.exp (ε * y ^ 2) * Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 +
        2 * a t * |x| * |y|) * Real.exp ((B₀ t x + BF) * |y| ^ max p q)) := by ring
  rw [hrearr, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  dsimp only [c₀]; nlinarith [hε_lt.le, sq_nonneg y]

lemma realFresnelIntegrableDamped {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, hreal, hhol, _, _, _, _, _, p, hp, A₀, _, _, B₀, _, _, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
  have hA₀ := (hc A₀ (by simp)).2 t ht x hx; have hB₀ := (hc B₀ (by simp)).2 t ht x hx
  have hcont : ContinuousOn (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * Gext t x y * F y)
      puncturedReal :=
    ((Continuous.continuousOn (by fun_prop)).mul
      ((hhol t ht x hx).1.comp Complex.continuous_ofReal.continuousOn fun y hy ↦
        ofReal_mem_doubleSector hα (mem_puncturedReal_iff.mp hy))).mul
      (hF_diff.continuous.comp Complex.continuous_ofReal).continuousOn
  have hmeas : AEStronglyMeasurable
      (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) volume := by
    refine (measurable_piecewise_punctured_of_continuousOn hcont).aestronglyMeasurable.congr ?_
    filter_upwards [ae_ne_zero] with y hy0
    rw [Set.indicator_of_mem (mem_puncturedReal_iff.mpr hy0), hreal t ht x hx y hy0]
  let maj : ℝ → ℝ := fun y ↦ AF * A₀ t x * Real.exp (B₀ t x + BF) *
    Real.exp (-ε * y ^ 2 + 0 * |y| + (B₀ t x + BF) * |y| ^ max p q)
  have hmaj_int : Integrable maj volume :=
    (integrable_exp_quad_lin_rpow_real hε 0 (by positivity) (greensMaxMemIoo hp hq)).const_mul _
  refine hmaj_int.mono' hmeas ?_
  filter_upwards [ae_ne_zero] with y hy0
  rw [← hreal t ht x hx y hy0, greensExt_eq_exp_mul_reduced a Gext t x (y : ℂ),
    norm_mul, norm_mul, norm_mul, greensRealPhaseNormOne, one_mul]
  have hd_norm : ‖(Real.exp (-ε * y ^ 2) : ℂ)‖ = Real.exp (-ε * y ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hFb : ‖F (y : ℂ)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hF_bnd (y : ℂ)
  have hred := greensExpRpowPairLe hp hq hA₀ hB₀ hAF hBF le_rfl
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using
      (hbnd t ht x hx (y : ℂ) (ofReal_mem_doubleSector hα hy0)).1) hFb
  rw [hd_norm, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hred (Real.exp_nonneg _)).trans_eq ?_
  dsimp only [maj]
  rw [zero_mul, add_zero, ← mul_assoc, mul_comm (Real.exp (-ε * y ^ 2)), mul_assoc _ (Real.exp _),
    ← Real.exp_add]

private lemma aestronglyMeasurable_damped_deriv_x {α : ℝ}
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {F : ℂ → ℂ} (hF_cont : Continuous F) {t : ℝ} (ht : t ∈ timeInterval T)
    {x : ℝ} (hx : x ≠ 0) (ε : ℝ) {r : ℝ → ℂ} (hr_cont : Continuous r)
    (hr_mem : ∀ y ≠ 0, r y ∈ doubleSector α) :
    AEStronglyMeasurable (fun y : ℝ ↦
      Complex.exp (-(ε : ℂ) * (r y) ^ 2) * deriv (fun s ↦ Gext t s (r y)) x * F (r y)) volume := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, hhol, hpde, _⟩
  let δ : ℕ → ℝ := fun n ↦ x / (2 * ((n : ℝ) + 1))
  have hδ_ne : ∀ n, δ n ≠ 0 := fun n ↦ div_ne_zero hx (by positivity)
  have hxδ_ne : ∀ n, x + δ n ≠ 0 := fun n ↦ by
    have hpos : (0 : ℝ) < 1 + (2 * ((n : ℝ) + 1))⁻¹ := by positivity
    rw [show x + δ n = x * (1 + (2 * ((n : ℝ) + 1))⁻¹) by dsimp [δ]; ring]
    exact mul_ne_zero hx hpos.ne'
  have hδ_lim : Tendsto δ atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hδ_ne⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ by simp [one_div]
    simpa [mul_zero] using (hinv.const_mul (x / 2)).congr fun n ↦ by dsimp [δ]; field_simp
  let dq : ℕ → ℝ → ℂ := fun n ↦ puncturedReal.indicator fun y : ℝ ↦
    Complex.exp (-(ε : ℂ) * (r y) ^ 2) * (((δ n : ℝ) : ℂ)⁻¹ *
      (Gext t (x + δ n) (r y) - Gext t x (r y))) * F (r y)
  have hdq_meas : ∀ n, Measurable (dq n) := fun n ↦
    measurable_piecewise_punctured_of_continuousOn
      (((Continuous.continuousOn (by fun_prop)).mul (continuousOn_const.mul
        (((hhol t ht _ (hxδ_ne n)).1.comp hr_cont.continuousOn fun y hy ↦
          hr_mem y (mem_puncturedReal_iff.mp hy)).sub
        ((hhol t ht x hx).1.comp hr_cont.continuousOn fun y hy ↦
          hr_mem y (mem_puncturedReal_iff.mp hy))))).mul
        (hF_cont.comp hr_cont).continuousOn)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hdq_meas n).aestronglyMeasurable) ?_
  filter_upwards [ae_ne_zero] with y hy0
  rcases ((memAC12_def T _).mp (hpde _ (hr_mem y hy0)).1).2 t ht with ⟨hg_ac, hdg_ac⟩
  have hdG := (hasDerivAt_of_isLocallyACPunctured_deriv hg_ac hdg_ac hx).1
  have hlim_G : Tendsto (fun n ↦ ((δ n : ℝ) : ℂ)⁻¹ *
      (Gext t (x + δ n) (r y) - Gext t x (r y))) atTop (𝓝 (deriv (fun s ↦ Gext t s (r y)) x)) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hdG).comp hδ_lim).congr fun n ↦ by
      simp [Complex.real_smul]
  refine ((tendsto_const_nhds.mul hlim_G).mul tendsto_const_nhds).congr'
    (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_def, dq]; rw [Set.indicator_of_mem (mem_puncturedReal_iff.mpr hy0)]

private lemma damped_deriv_x_eq_rotated_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) {x : ℝ} (hx : x ≠ 0) {ε : ℝ}
    (hε0 : 0 < ε) (hε_lt : ε < a t * Real.sin α * Real.cos α) :
    Integrable (fun y : ℝ ↦ (Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) x * F (y : ℂ)) ∧
      Integrable (fun y : ℝ ↦ Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
        deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)) ∧
      (∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) x * F (y : ℂ)) =
        Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ,
          Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
            deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y) := by
  have hcore_orig := hcore
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, hreal, _, hpde, _, _, haPos, _, p, hp, A₀, A₁, _, B₀, B₁, _, hc, hbnd, _, _⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
  have hsin := greensSinPos hα; have hcos := greensCosPos hα
  have hat_pos : 0 < a t := haPos t ht
  have hε_lt2 : ε < 2 * a t / Real.tan α := hε_lt.trans (c₀_lt_two_div_tan hα hat_pos)
  set r₀ : ℝ := |x| / 2; have hr₀ : 0 < r₀ := half_pos (abs_pos.mpr hx)
  let K : Set ℝ := Metric.closedBall x (r₀ / 2)
  let s_loc : Set ℝ := Metric.ball x (r₀ / 2)
  have hs_sub : K ⊆ puncturedReal := fun u hu ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at hu
    have hlt : |u - x| < |x| := hu.trans_lt (by dsimp [r₀]; linarith [abs_pos.mpr hx])
    exact mem_puncturedReal_iff.mpr fun h0 ↦ by subst h0; simp at hlt
  have hK_cpt : IsCompact K := isCompact_closedBall x (r₀ / 2)
  have hs_loc : s_loc ∈ 𝓝 x := Metric.ball_mem_nhds x (half_pos hr₀)
  have hs_loc_sub : s_loc ⊆ K := Metric.ball_subset_closedBall
  have hK_bnd : ∀ (Coeff : ℝ → ℝ → ℝ),
      ContinuousOn (Function.uncurry Coeff) (timeInterval T ×ˢ puncturedReal) →
      ∃ M ≥ (0 : ℝ), ∀ u ∈ K, Coeff t u ≤ M := fun Coeff hCc ↦ by
    rcases hK_cpt.exists_bound_of_continuousOn
      (hCc.comp (continuous_const.prodMk continuous_id).continuousOn fun u hu ↦ ⟨ht, hs_sub hu⟩)
      with ⟨M', hM'⟩
    exact ⟨max M' 0, le_max_right _ _, fun u hu ↦
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM' u hu).trans (le_max_left _ _))⟩
  rcases hK_bnd A₀ (hc A₀ (by simp)).1 with ⟨MA₀, hMA₀_nn, hbA₀⟩
  rcases hK_bnd A₁ (hc A₁ (by simp)).1 with ⟨MA₁, hMA₁_nn, hbA₁⟩
  rcases hK_bnd B₀ (hc B₀ (by simp)).1 with ⟨MB₀, _, hbB₀⟩
  rcases hK_bnd B₁ (hc B₁ (by simp)).1 with ⟨MB₁, _, hbB₁⟩
  set Mx : ℝ := |x| + r₀ / 2
  have hMx : ∀ u ∈ K, |u| ≤ Mx := fun u hu ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq] at hu
    have := abs_sub_abs_le_abs_sub u x; dsimp [Mx]; linarith
  set MB : ℝ := max MB₀ MB₁ + BF
  set c₀ : ℝ := a t * Real.sin α * Real.cos α
  have hc₀_pos : 0 < c₀ := by positivity
  let deriv_bnd : ℝ → ℝ → ℝ → ℝ := fun c L y ↦
    AF * (2 * a t * (1 + Mx) * MA₀ + MA₁) * Real.exp MB *
      Real.exp (-c * y ^ 2 + L * |y| + MB * |y| ^ max p q)
  have hdx_bound_gen : ∀ (r : ℝ → ℂ) (hr_mem : ∀ y ≠ 0, r y ∈ doubleSector α)
      (hr_norm : ∀ y, ‖r y‖ = |y|) (c L : ℝ)
      (hphase : ∀ u ∈ K, ∀ y ≠ 0,
        ‖Complex.exp (-(ε : ℂ) * (r y) ^ 2)‖ *
          ‖Complex.exp (Complex.I * (a t : ℂ) * (r y - (u : ℂ)) ^ 2)‖ ≤
          Real.exp (-c * y ^ 2 + L * |y|)),
      ∀ u ∈ s_loc, ∀ y ≠ 0,
        ‖Complex.exp (-(ε : ℂ) * (r y) ^ 2) * deriv (fun s ↦ Gext t s (r y)) u * F (r y)‖ ≤
          deriv_bnd c (L + 2) y := fun r hr_mem hr_norm c L hphase u hu y hy0 ↦ by
    have huK := hs_loc_sub hu
    have hu0 : u ≠ 0 := mem_puncturedReal_iff.mp (hs_sub huK)
    have hz := hr_mem y hy0
    have hdx := norm_deriv_x_greensExt_le a (hpde _ hz).1 ht hu0
    have hFb : ‖F (r y)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
      simpa only [hr_norm y] using hF_bnd (r y)
    have hb_all := hbnd t ht u hu0 (r y) hz
    have ht0 := greensExpRpowPairLe hp hq hMA₀_nn ((hc B₀ (by simp)).2 t ht u hu0) hAF hBF
      (show B₀ t u + BF ≤ MB from by linarith [le_max_left MB₀ MB₁, hbB₀ u huK])
      (hr_norm y ▸ hb_all.1 |>.trans (mul_le_mul_of_nonneg_right (hbA₀ u huK) (Real.exp_nonneg _)))
      hFb
    have ht1 := greensExpRpowPairLe hp hq hMA₁_nn ((hc B₁ (by simp)).2 t ht u hu0) hAF hBF
      (show B₁ t u + BF ≤ MB from by linarith [le_max_right MB₀ MB₁, hbB₁ u huK])
      (hr_norm y ▸ hb_all.2.1 |>.trans (mul_le_mul_of_nonneg_right (hbA₁ u huK)
        (Real.exp_nonneg _))) hFb
    have hzx : ‖r y - (u : ℂ)‖ ≤ (1 + Mx) * Real.exp (2 * |y|) := by
      have h1 : ‖r y - (u : ℂ)‖ ≤ (1 + Mx) * (1 + |y|) := by
        have hsub : ‖r y - (u : ℂ)‖ ≤ |y| + |u| := by
          have := norm_sub_le (r y) (u : ℂ)
          rwa [hr_norm y, Complex.norm_real, Real.norm_eq_abs] at this
        have hadd : |y| + |u| ≤ |y| + Mx := add_le_add_right (hMx u huK) |y|
        have h2 : |y| + Mx ≤ (1 + Mx) * (1 + |y|) := by
          nlinarith [abs_nonneg y, show 0 ≤ Mx by positivity]
        exact hsub.trans (hadd.trans h2)
      exact h1.trans (mul_le_mul_of_nonneg_left (one_add_abs_le_exp_two_abs y) (by positivity))
    have he₁ : (1 : ℝ) ≤ Real.exp (2 * |y|) := Real.one_le_exp (by positivity)
    rw [abs_of_pos hat_pos] at hdx
    have hsum : (2 * a t * ‖r y - (u : ℂ)‖ * ‖reducedGreensKernel a Gext t u (r y)‖ +
          ‖deriv (fun s ↦ reducedGreensKernel a Gext t s (r y)) u‖) * ‖F (r y)‖ ≤
        AF * (2 * a t * (1 + Mx) * MA₀ + MA₁) * Real.exp MB * Real.exp (2 * |y|) *
          Real.exp (MB * |y| ^ max p q) := by
      have hp0 := mul_le_mul_of_nonneg_left (mul_le_mul hzx ht0 (by positivity) (by positivity))
        (by positivity : 0 ≤ 2 * a t)
      have hp1 := mul_le_mul he₁ ht1 (by positivity) (by positivity)
      linarith
    rw [norm_mul, norm_mul, mul_assoc]
    have h1 : ‖Complex.exp (-(ε : ℂ) * (r y) ^ 2)‖ *
          (‖deriv (fun s ↦ Gext t s (r y)) u‖ * ‖F (r y)‖) ≤
        ‖Complex.exp (-(ε : ℂ) * (r y) ^ 2)‖ *
          (‖Complex.exp (Complex.I * (a t : ℂ) * (r y - (u : ℂ)) ^ 2)‖ *
            ((2 * a t * ‖r y - (u : ℂ)‖ * ‖reducedGreensKernel a Gext t u (r y)‖ +
              ‖deriv (fun s ↦ reducedGreensKernel a Gext t s (r y)) u‖) * ‖F (r y)‖)) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hdx (norm_nonneg _)).trans_eq (mul_assoc _ _ _))
        (norm_nonneg _)
    have h2 : (‖Complex.exp (-(ε : ℂ) * (r y) ^ 2)‖ *
          ‖Complex.exp (Complex.I * (a t : ℂ) * (r y - (u : ℂ)) ^ 2)‖) *
          ((2 * a t * ‖r y - (u : ℂ)‖ * ‖reducedGreensKernel a Gext t u (r y)‖ +
            ‖deriv (fun s ↦ reducedGreensKernel a Gext t s (r y)) u‖) * ‖F (r y)‖) ≤
        Real.exp (-c * y ^ 2 + L * |y|) * (AF * (2 * a t * (1 + Mx) * MA₀ + MA₁) *
          Real.exp MB * Real.exp (2 * |y|) * Real.exp (MB * |y| ^ max p q)) :=
      mul_le_mul (hphase u huK y hy0) hsum (mul_nonneg (by positivity) (norm_nonneg _))
        (Real.exp_nonneg _)
    rw [mul_assoc (‖Complex.exp (-(ε : ℂ) * (r y) ^ 2)‖)] at h2
    refine (h1.trans h2).trans_eq ?_
    dsimp only [deriv_bnd]
    have hrearr : Real.exp (-c * y ^ 2 + L * |y|) * (AF * (2 * a t * (1 + Mx) * MA₀ + MA₁) *
        Real.exp MB * Real.exp (2 * |y|) * Real.exp (MB * |y| ^ max p q)) =
        AF * (2 * a t * (1 + Mx) * MA₀ + MA₁) * Real.exp MB *
        (Real.exp (-c * y ^ 2 + L * |y|) * Real.exp (2 * |y|) *
          Real.exp (MB * |y| ^ max p q)) := by ring
    rw [hrearr, ← Real.exp_add, ← Real.exp_add]
    congr 2; ring
  let F_real : ℝ → ℝ → ℂ := fun u y ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t u y * F (y : ℂ)
  let F_real' : ℝ → ℝ → ℂ := fun u y ↦
    (Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) u * F (y : ℂ)
  have hFr_meas : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (F_real u) volume := by
    filter_upwards [hs_loc] with u hu
    exact (realFresnelIntegrableDamped hα hcore_orig hq hF ht
      (mem_puncturedReal_iff.mp (hs_sub (hs_loc_sub hu))) hε0).aestronglyMeasurable
  have hFr'_meas : AEStronglyMeasurable (F_real' x) volume := by
    have hm := aestronglyMeasurable_damped_deriv_x hcore_orig hF_diff.continuous ht hx ε
      Complex.continuous_ofReal (fun y hy0 ↦ ofReal_mem_doubleSector hα hy0)
    refine hm.congr ?_
    filter_upwards [ae_ne_zero] with y hy0
    simp only [F_real', deriv_x_G_eq_Gext hcore_orig ht hx hy0, Complex.ofReal_exp]
    push_cast; rfl
  have hr_bound : ∀ᵐ y : ℝ ∂volume, ∀ u ∈ s_loc, ‖F_real' u y‖ ≤ deriv_bnd ε 2 y := by
    filter_upwards [ae_ne_zero] with y hy0 u hu
    have hu0 : u ≠ 0 := mem_puncturedReal_iff.mp (hs_sub (hs_loc_sub hu))
    have hder := deriv_x_G_eq_Gext hcore_orig ht hu0 hy0
    have hgen := hdx_bound_gen (fun y : ℝ ↦ (y : ℂ)) (fun y hy0 ↦ ofReal_mem_doubleSector hα hy0)
      (fun y ↦ by rw [Complex.norm_real, Real.norm_eq_abs]) ε 0 (fun u _ y _ ↦ by
        rw [greensRealPhaseNormOne, mul_one, zero_mul, add_zero]
        have hex : Complex.exp (-(ε : ℂ) * (y : ℂ) ^ 2) = (Real.exp (-ε * y ^ 2) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hex, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]) u hu y hy0
    simpa [F_real', hder, Complex.ofReal_exp] using hgen
  have hr_diff : ∀ᵐ y : ℝ ∂volume, ∀ u ∈ s_loc,
      HasDerivAt (fun s ↦ F_real s y) (F_real' u y) u := by
    filter_upwards [ae_ne_zero] with y hy0 u hu
    have hu0 : u ≠ 0 := mem_puncturedReal_iff.mp (hs_sub (hs_loc_sub hu))
    rcases ((memAC12_def T _).mp (hpde _ (ofReal_mem_doubleSector hα hy0)).1).2 t ht with
      ⟨hg_ac, hdg_ac⟩
    have hdGext := (hasDerivAt_of_isLocallyACPunctured_deriv hg_ac hdg_ac hu0).1
    have hev : (fun s ↦ G t s y) =ᶠ[𝓝 u] fun s ↦ Gext t s (y : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hu0] with s hs; exact (hreal t ht s hs y hy0).symm
    have hdG : HasDerivAt (fun s ↦ G t s y) (deriv (fun s ↦ G t s y) u) u :=
      (hdGext.congr_of_eventuallyEq hev).congr_deriv hev.deriv_eq.symm
    exact ((hdG.const_mul (Real.exp (-ε * y ^ 2) : ℂ)).mul_const (F (y : ℂ)))
  have hr_main := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_loc hFr_meas
    (realFresnelIntegrableDamped hα hcore_orig hq hF ht hx hε0) hFr'_meas hr_bound
    ((integrable_exp_quad_lin_rpow_real hε0 2 (by positivity)
      (greensMaxMemIoo hp hq)).const_mul _) hr_diff
  let F_rot : ℝ → ℝ → ℂ := fun u y ↦
    Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) * Gext t u (rotRayC α y) * F (rotRayC α y)
  let F_rot' : ℝ → ℝ → ℂ := fun u y ↦
    Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
      deriv (fun s ↦ Gext t s (rotRayC α y)) u * F (rotRayC α y)
  have hFrot_meas : ∀ᶠ u in 𝓝 x, AEStronglyMeasurable (F_rot u) volume := by
    filter_upwards [hs_loc] with u hu
    exact (damped_integrable_of_core hα hcore_orig hq hF ht
      (mem_puncturedReal_iff.mp (hs_sub (hs_loc_sub hu))) hε0.le hε_lt).aestronglyMeasurable
  have hFrot'_meas : AEStronglyMeasurable (F_rot' x) volume :=
    aestronglyMeasurable_damped_deriv_x hcore_orig hF_diff.continuous ht hx ε
      (by fun_prop) (fun y hy0 ↦ mul_exp_I_mem_doubleSector hα hy0)
  have hrot_bound : ∀ᵐ y : ℝ ∂volume, ∀ u ∈ s_loc,
      ‖F_rot' u y‖ ≤ deriv_bnd c₀ (2 * a t * Mx + 2) y := by
    filter_upwards [ae_ne_zero] with y hy0 u hu
    refine hdx_bound_gen (rotRayC α) (fun y hy0 ↦ mul_exp_I_mem_doubleSector hα hy0)
      (norm_rotRayC α) c₀ (2 * a t * Mx) (fun u huK y _ ↦ ?_) u hu y hy0
    have hdamp := (norm_exp_damp_rotRayC α ε y hε0.le).2
    have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (u : ℂ)) ^ 2)‖ ≤
        Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + 2 * a t * Mx * |y|) := by
      refine (greensNormPhaseExpRotRayC α (a t) u y).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos hat_pos]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hMx u huK) (by positivity : 0 ≤ 2 * a t)) (abs_nonneg y)
      linarith
    refine (mul_le_mul hdamp hph (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have heps_le : ε ≤ c₀ := hε_lt.le
    have hysq : ε * y ^ 2 ≤ c₀ * y ^ 2 := mul_le_mul_of_nonneg_right heps_le (sq_nonneg y)
    dsimp only [c₀] at hysq ⊢; linarith
  have hrot_diff : ∀ᵐ y : ℝ ∂volume, ∀ u ∈ s_loc,
      HasDerivAt (fun s ↦ F_rot s y) (F_rot' u y) u := by
    filter_upwards [ae_ne_zero] with y hy0 u hu
    have hu0 : u ≠ 0 := mem_puncturedReal_iff.mp (hs_sub (hs_loc_sub hu))
    rcases ((memAC12_def T _).mp (hpde _ (mul_exp_I_mem_doubleSector hα hy0)).1).2 t ht with
      ⟨hg_ac, hdg_ac⟩
    exact ((hasDerivAt_of_isLocallyACPunctured_deriv hg_ac hdg_ac hu0).1.const_mul _).mul_const _
  have hrot_main := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_loc hFrot_meas
    (damped_integrable_of_core hα hcore_orig hq hF ht hx hε0.le hε_lt) hFrot'_meas hrot_bound
    ((integrable_exp_quad_lin_rpow_real hc₀_pos (2 * a t * Mx + 2) (by positivity)
      (greensMaxMemIoo hp hq)).const_mul _) hrot_diff
  have heq_nbhd : (fun u ↦ ∫ y : ℝ, F_real u y) =ᶠ[𝓝 x]
      fun u ↦ Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ, F_rot u y := by
    filter_upwards [hs_loc] with u hu
    exact greensExt_damped_eq_of_core hα hcore_orig hq hF ht
      (mem_puncturedReal_iff.mp (hs_sub (hs_loc_sub hu))) hε0 hε_lt2
  have hder_L : HasDerivAt (fun u ↦ ∫ y : ℝ, F_real u y)
      (Complex.exp ((α : ℂ) * Complex.I) * ∫ y : ℝ, F_rot' x y) x :=
    (hrot_main.2.const_mul _).congr_of_eventuallyEq heq_nbhd
  exact ⟨hr_main.1, hrot_main.1, (hder_L.unique hr_main.2).symm⟩

/-! ### Step 3: Transmission condition at `x = 0±` -/

private lemma exists_boundary_coeff_bounds_near_zero {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {A₀ A₁ B₀ B₁ : ℝ → ℝ → ℝ} {t : ℝ} (hM_ne : M ≠ 0 ∨ N ≠ 0)
    (hbx : HasBoundaryCoeffBounds M N A₀ A₁ B₀ B₁ t) :
    ∃ δ₀ > (0 : ℝ), ∃ MA₀ MA₁ MB₀ MB₁ : ℝ,
      0 ≤ MA₀ ∧ 0 ≤ MA₁ ∧ 0 ≤ MB₀ ∧ 0 ≤ MB₁ ∧
      (∀ x ≠ 0, |x| < δ₀ → A₀ t x ≤ MA₀ ∧ B₀ t x ≤ MB₀) ∧
      (N ≠ 0 → ∀ x ≠ 0, |x| < δ₀ → A₁ t x ≤ MA₁ ∧ B₁ t x ≤ MB₁) := by
  have unpack_bnd : ∀ {f : ℝ → ℝ}, (∃ C, ∀ᶠ x in 𝓝[≠] (0 : ℝ), f x ≤ C) →
      ∃ δ > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∀ x ≠ 0, |x| < δ → f x ≤ M := fun ⟨C, hC⟩ ↦ by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
    rcases hC with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, max C 0, le_max_right _ _, fun x hx hxd ↦
      (hb (by simpa [Real.dist_eq] using hxd) hx).trans (le_max_left _ _)⟩
  rw [hasBoundaryCoeffBounds_def] at hbx
  rcases hbx with ⟨hM0, hN0⟩ | ⟨_, _, hA₀, hB₀⟩ | ⟨_, hA₀, hA₁, hB₀, hB₁⟩
  · exfalso; exact hM_ne.elim (fun h ↦ h hM0) (fun h ↦ h hN0)
  · rcases unpack_bnd hA₀ with ⟨δ₁, hδ₁, MA₀, hMA₀, hb₁⟩
    rcases unpack_bnd hB₀ with ⟨δ₂, hδ₂, MB₀, hMB₀, hb₂⟩
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, MA₀, 0, MB₀, 0, hMA₀, le_rfl, hMB₀, le_rfl,
      fun x hx hxd ↦ ⟨hb₁ x hx (hxd.trans_le (min_le_left _ _)),
        hb₂ x hx (hxd.trans_le (min_le_right _ _))⟩,
      fun hNne ↦ (hNne ‹N = 0›).elim⟩
  · rcases unpack_bnd hA₀ with ⟨δ₁, hδ₁, MA₀, hMA₀, hb₁⟩
    rcases unpack_bnd hA₁ with ⟨δ₂, hδ₂, MA₁, hMA₁, hb₂⟩
    rcases unpack_bnd hB₀ with ⟨δ₃, hδ₃, MB₀, hMB₀, hb₃⟩
    rcases unpack_bnd hB₁ with ⟨δ₄, hδ₄, MB₁, hMB₁, hb₄⟩
    exact ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
      MA₀, MA₁, MB₀, MB₁, hMA₀, hMA₁, hMB₀, hMB₁,
      fun x hx hxd ↦ ⟨hb₁ x hx (hxd.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
        hb₃ x hx (hxd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩,
      fun _ x hx hxd ↦ ⟨hb₂ x hx (hxd.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
        hb₄ x hx (hxd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩

private lemma exists_common_dom_near_zero {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) (hM_ne : M ≠ 0 ∨ N ≠ 0) :
    ∃ δ₀ > (0 : ℝ), ∃ g₀ : ℝ → ℝ, Integrable g₀ volume ∧ (∀ y, 0 ≤ g₀ y) ∧
      (∀ x ≠ 0, |x| < δ₀ → ∀ ε : ℝ, 0 ≤ ε → ε ≤ a t * Real.sin α * Real.cos α →
        ∀ y ≠ 0,
          ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) * Gext t x (rotRayC α y) *
              F (rotRayC α y)‖ ≤ g₀ y ∧
            ‖(Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) - 1) * Gext t x (rotRayC α y) *
              F (rotRayC α y)‖ ≤ ε * (y ^ 2 * g₀ y)) ∧
      Integrable (fun y ↦ y ^ 2 * g₀ y) volume ∧
      (N ≠ 0 → ∃ g₁ : ℝ → ℝ, Integrable g₁ volume ∧ (∀ y, 0 ≤ g₁ y) ∧
        Integrable (fun y ↦ y ^ 2 * g₁ y) volume ∧
        ∀ x ≠ 0, |x| < δ₀ → ∀ ε : ℝ, 0 ≤ ε → ε ≤ a t * Real.sin α * Real.cos α →
          ∀ y ≠ 0,
            ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
                deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)‖ ≤ g₁ y ∧
              ‖(Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) - 1) *
                deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)‖ ≤
                ε * (y ^ 2 * g₁ y)) := by
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, _, hpde, _, _, haPos, _,
    p, hp, A₀, A₁, _, B₀, B₁, _, hc, hbnd, _, hbx⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨_, AF, hAF, BF, hBF, hF_bnd⟩
  have hsin := greensSinPos hα; have hcos := greensCosPos hα
  have hat_pos : 0 < a t := haPos t ht
  set c₀ : ℝ := a t * Real.sin α * Real.cos α; have hc₀_pos : 0 < c₀ := by positivity
  rcases exists_boundary_coeff_bounds_near_zero hM_ne (hbx t ht) with
    ⟨δ₀', hδ₀', MA₀, MA₁, MB₀, MB₁, hMA₀, hMA₁, _, _, hb₀, hb₁⟩
  set δ₀ : ℝ := min δ₀' 1; have hδ₀ : 0 < δ₀ := lt_min hδ₀' zero_lt_one
  set MB : ℝ := max MB₀ MB₁ + BF
  have damp_pair : ∀ (K₀ L_lin : ℝ) (_ : 0 ≤ K₀) (hcore_u : ℝ → ℝ → ℂ)
      (hb_u : ∀ x ≠ 0, |x| < δ₀ → ∀ y ≠ 0,
        ‖hcore_u x y‖ ≤
          K₀ * Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + L_lin * |y| +
            MB * |y| ^ max p q)),
      ∃ g : ℝ → ℝ, Integrable g volume ∧ (∀ y, 0 ≤ g y) ∧ Integrable (fun y ↦ y ^ 2 * g y) volume ∧
        ∀ x ≠ 0, |x| < δ₀ → ∀ ε : ℝ, 0 ≤ ε → ε ≤ c₀ → ∀ y ≠ 0,
          ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) * hcore_u x y‖ ≤ g y ∧
            ‖(Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) - 1) *
              hcore_u x y‖ ≤ ε * (y ^ 2 * g y) :=
    fun K₀ L_lin hK₀ hcore_u hb_u ↦ by
      let g : ℝ → ℝ := fun y ↦ (2 * K₀) * Real.exp (-c₀ * y ^ 2 + L_lin * |y| + MB * |y| ^ max p q)
      have hg_sq : Integrable (fun y : ℝ ↦ y ^ 2 * g y) volume := by
        have h1 := (integrable_sq_mul_exp hp hq hc₀_pos (show 0 ≤ MB by positivity)
          (L := L_lin)).const_mul (2 * K₀)
        exact h1.congr (Filter.Eventually.of_forall fun y ↦ by dsimp [g]; ring)
      refine ⟨g, (integrable_exp_quad_lin_rpow_real hc₀_pos L_lin (by positivity)
          (greensMaxMemIoo hp hq)).const_mul _,
        fun y ↦ mul_nonneg (by positivity) (Real.exp_nonneg _), hg_sq,
        fun x hx hxd ε hε0 hε_le y hy0 ↦ ?_⟩
      have hdamp := (norm_exp_damp_rotRayC α ε y hε0).2
      have hdamp_sub := norm_exp_damp_rotRayC_sub_one_le α ε y hε0
      have hcomb : Real.exp (ε * y ^ 2) * ‖hcore_u x y‖ ≤
          K₀ * Real.exp (-c₀ * y ^ 2 + L_lin * |y| + MB * |y| ^ max p q) := by
        refine (mul_le_mul_of_nonneg_left (hb_u x hx hxd y hy0) (Real.exp_nonneg _)).trans ?_
        have hr : Real.exp (ε * y ^ 2) * (K₀ * Real.exp (-(2 * a t * Real.sin α * Real.cos α) *
            y ^ 2 + L_lin * |y| + MB * |y| ^ max p q)) =
            K₀ * (Real.exp (ε * y ^ 2) * Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 +
              L_lin * |y| + MB * |y| ^ max p q)) := by ring
        rw [hr, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK₀
        have hysq : ε * y ^ 2 ≤ c₀ * y ^ 2 := mul_le_mul_of_nonneg_right hε_le (sq_nonneg y)
        dsimp only [c₀] at hysq ⊢; linarith
      have hg_eq : 2 * (K₀ * Real.exp (-c₀ * y ^ 2 + L_lin * |y| + MB * |y| ^ max p q)) = g y := by
        dsimp only [g]; ring
      have hex_pos : 0 ≤ K₀ * Real.exp (-c₀ * y ^ 2 + L_lin * |y| + MB * |y| ^ max p q) :=
        mul_nonneg hK₀ (Real.exp_nonneg _)
      refine ⟨?_, ?_⟩
      · rw [norm_mul]
        refine (mul_le_mul hdamp le_rfl (norm_nonneg _) (Real.exp_nonneg _)).trans (hcomb.trans ?_)
        linarith
      · rw [norm_mul]
        refine (mul_le_mul hdamp_sub le_rfl (norm_nonneg _) (by positivity)).trans ?_
        rw [show 2 * (ε * y ^ 2) * Real.exp (ε * y ^ 2) * ‖hcore_u x y‖ =
            ε * (y ^ 2 * (2 * (Real.exp (ε * y ^ 2) * ‖hcore_u x y‖))) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith [hg_eq]) (sq_nonneg y)) hε0
  have hb_base : ∀ x ≠ 0, |x| < δ₀ → ∀ y ≠ 0,
      ‖Gext t x (rotRayC α y) * F (rotRayC α y)‖ ≤
        (AF * MA₀ * Real.exp MB) * Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 +
          2 * a t * δ₀ * |y| + MB * |y| ^ max p q) := fun x hx hxd y hy0 ↦ by
    rcases hb₀ x hx (hxd.trans_le (min_le_left _ _)) with ⟨hAx, _⟩
    have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ ≤
        Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + 2 * a t * δ₀ * |y|) := by
      refine (greensNormPhaseExpRotRayC α (a t) x y).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos hat_pos]
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxd.le (by positivity : 0 ≤ 2 * a t)) (abs_nonneg y)]
    have hFb : ‖F (rotRayC α y)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
      simpa only [norm_rotRayC] using hF_bnd (rotRayC α y)
    have ht0 := greensExpRpowPairLe hp hq hMA₀ ((hc B₀ (by simp)).2 t ht x hx) hAF hBF
      (show B₀ t x + BF ≤ MB from by linarith [le_max_left MB₀ MB₁])
      (norm_rotRayC α y ▸ (hbnd t ht x hx _ (mul_exp_I_mem_doubleSector hα hy0)).1 |>.trans
        (mul_le_mul_of_nonneg_right hAx (Real.exp_nonneg _))) hFb
    rw [greensExt_eq_exp_mul_reduced a Gext t x (rotRayC α y), mul_assoc, norm_mul, norm_mul]
    refine (mul_le_mul hph ht0 (by positivity) (Real.exp_nonneg _)).trans_eq ?_
    have hr : Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + 2 * a t * δ₀ * |y|) *
        (AF * MA₀ * Real.exp MB * Real.exp (MB * |y| ^ max p q)) =
        AF * MA₀ * Real.exp MB *
          (Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + 2 * a t * δ₀ * |y|) *
            Real.exp (MB * |y| ^ max p q)) := by ring
    rw [hr, ← Real.exp_add]
  rcases damp_pair (AF * MA₀ * Real.exp MB) (2 * a t * δ₀) (by positivity)
    (fun x y ↦ Gext t x (rotRayC α y) * F (rotRayC α y)) hb_base
    with ⟨g₀, hg₀_i, hg₀_nn, hg₀_sq, hb_g₀⟩
  refine ⟨δ₀, hδ₀, g₀, hg₀_i, hg₀_nn, fun x hx hxd ε hε0 hε_le y hy0 ↦ ?_, hg₀_sq, fun hNne ↦ ?_⟩
  · simpa [mul_assoc] using hb_g₀ x hx hxd ε hε0 hε_le y hy0
  · refine damp_pair (AF * (2 * a t * (1 + δ₀) * MA₀ + MA₁) * Real.exp MB)
      (2 * a t * δ₀ + 2) (by positivity)
      (fun x y ↦ deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y))
      (fun x hx hxd y hy0 ↦ ?_) |>.imp fun g₁ ⟨hg₁_i, hg₁_nn, hg₁_sq, hb_g₁⟩ ↦
        ⟨hg₁_i, hg₁_nn, hg₁_sq, fun x hx hxd ε hε0 hε_le y hy0 ↦ by
          simpa [mul_assoc] using hb_g₁ x hx hxd ε hε0 hε_le y hy0⟩
    have hxd' : |x| < δ₀' := hxd.trans_le (min_le_left _ _)
    rcases hb₀ x hx hxd' with ⟨hAx0, _⟩; rcases hb₁ hNne x hx hxd' with ⟨hAx1, _⟩
    have hz := mul_exp_I_mem_doubleSector hα hy0
    have hph : ‖Complex.exp (Complex.I * (a t : ℂ) * (rotRayC α y - (x : ℂ)) ^ 2)‖ ≤
        Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + 2 * a t * δ₀ * |y|) := by
      refine (greensNormPhaseExpRotRayC α (a t) x y).trans (Real.exp_le_exp.mpr ?_)
      rw [abs_of_pos hat_pos]
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hxd.le (by positivity : 0 ≤ 2 * a t)) (abs_nonneg y)]
    have hdx := norm_deriv_x_greensExt_le a (hpde _ hz).1 ht hx
    rw [abs_of_pos hat_pos] at hdx
    have hFb : ‖F (rotRayC α y)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
      simpa only [norm_rotRayC] using hF_bnd (rotRayC α y)
    have hb_all := hbnd t ht x hx (rotRayC α y) hz
    have ht0 := greensExpRpowPairLe hp hq hMA₀ ((hc B₀ (by simp)).2 t ht x hx) hAF hBF
      (show B₀ t x + BF ≤ MB from by linarith [le_max_left MB₀ MB₁])
      (norm_rotRayC α y ▸ hb_all.1 |>.trans (mul_le_mul_of_nonneg_right hAx0 (Real.exp_nonneg _)))
      hFb
    have ht1 := greensExpRpowPairLe hp hq hMA₁ ((hc B₁ (by simp)).2 t ht x hx) hAF hBF
      (show B₁ t x + BF ≤ MB from by linarith [le_max_right MB₀ MB₁])
      (norm_rotRayC α y ▸ hb_all.2.1 |>.trans (mul_le_mul_of_nonneg_right hAx1
        (Real.exp_nonneg _))) hFb
    have hzx : ‖rotRayC α y - (x : ℂ)‖ ≤ (1 + δ₀) * Real.exp (2 * |y|) := by
      have h1 : ‖rotRayC α y - (x : ℂ)‖ ≤ (1 + δ₀) * (1 + |y|) := by
        have hsub : ‖rotRayC α y - (x : ℂ)‖ ≤ |y| + |x| := by
          simpa [norm_rotRayC, Complex.norm_real, Real.norm_eq_abs] using
            norm_sub_le (rotRayC α y) (x : ℂ)
        nlinarith [abs_nonneg y]
      exact h1.trans (mul_le_mul_of_nonneg_left (one_add_abs_le_exp_two_abs y) (by linarith [hδ₀]))
    have he₁ : (1 : ℝ) ≤ Real.exp (2 * |y|) := Real.one_le_exp (by positivity)
    have hsum : (2 * a t * ‖rotRayC α y - (x : ℂ)‖ *
          ‖reducedGreensKernel a Gext t x (rotRayC α y)‖ +
          ‖deriv (fun s ↦ reducedGreensKernel a Gext t s (rotRayC α y)) x‖) *
          ‖F (rotRayC α y)‖ ≤
        AF * (2 * a t * (1 + δ₀) * MA₀ + MA₁) * Real.exp MB * Real.exp (2 * |y|) *
          Real.exp (MB * |y| ^ max p q) := by
      have hp0 := mul_le_mul_of_nonneg_left (mul_le_mul hzx ht0 (by positivity) (by positivity))
        (by positivity : 0 ≤ 2 * a t)
      have hp1 := mul_le_mul he₁ ht1 (by positivity) (by positivity)
      linarith
    rw [norm_mul]
    refine (((mul_le_mul_of_nonneg_right hdx (norm_nonneg _)).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul hph hsum (by positivity) (Real.exp_nonneg _))).trans_eq ?_
    have hexp_join : Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + 2 * a t * δ₀ * |y|) *
        (AF * (2 * a t * (1 + δ₀) * MA₀ + MA₁) * Real.exp MB * Real.exp (2 * |y|) *
          Real.exp (MB * |y| ^ max p q)) =
        AF * (2 * a t * (1 + δ₀) * MA₀ + MA₁) * Real.exp MB *
          (Real.exp (-(2 * a t * Real.sin α * Real.cos α) * y ^ 2 + 2 * a t * δ₀ * |y|) *
            Real.exp (2 * |y|) * Real.exp (MB * |y| ^ max p q)) := by ring
    rw [hexp_join, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma side_damped_integral_limit {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {bnd : ℝ → ℝ}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hbnd_int : Integrable bnd volume)
    (hf_meas : ∀ x ≠ 0, AEStronglyMeasurable (f x) volume)
    (hbnd_unif : ∀ x ≠ 0, |x| < δ₀ → ∀ y ≠ 0, ‖f x y‖ ≤ bnd y)
    (hpt_P : ∀ y ≠ 0, Tendsto (fun x ↦ f x y) (𝓝[>] 0) (𝓝 (g y))) :
    Integrable g volume ∧ Tendsto (fun x ↦ ∫ y : ℝ, f x y) (𝓝[>] 0) (𝓝 (∫ y : ℝ, g y)) := by
  have hseq : Tendsto (fun k : ℕ ↦ δ₀ / (2 * ((k : ℝ) + 1))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun k ↦
      div_pos hδ₀ (by positivity)⟩
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ by simp [one_div]
    simpa [mul_zero] using (hinv.const_mul (δ₀ / 2)).congr fun k ↦ by field_simp
  have hg_meas : AEStronglyMeasurable g volume := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k : ℕ ↦ hf_meas (δ₀ / (2 * ((k : ℝ) + 1))) (div_ne_zero hδ₀.ne' (by positivity))) ?_
    filter_upwards [ae_ne_zero] with y hy0
    exact (hpt_P y hy0).comp hseq
  have hg_int : Integrable g volume := by
    refine hbnd_int.mono' hg_meas ?_
    filter_upwards [ae_ne_zero] with y hy0
    refine le_of_tendsto ((hpt_P y hy0).comp hseq).norm (Filter.Eventually.of_forall fun k ↦ ?_)
    have hxpos : 0 < δ₀ / (2 * ((k : ℝ) + 1)) := by positivity
    have hxlt : |δ₀ / (2 * ((k : ℝ) + 1))| < δ₀ := by
      rw [abs_of_pos hxpos, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact hbnd_unif _ hxpos.ne' hxlt y hy0
  refine ⟨hg_int, MeasureTheory.tendsto_integral_filter_of_dominated_convergence bnd ?_ ?_
    hbnd_int ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); exact hf_meas x hx.ne'
  · filter_upwards [Ioo_mem_nhdsGT hδ₀] with x ⟨hx0, hxd⟩
    filter_upwards [ae_ne_zero] with y hy0
    exact hbnd_unif x hx0.ne' (by rwa [abs_of_pos hx0]) y hy0
  · filter_upwards [ae_ne_zero] with y hy0; exact hpt_P y hy0

private lemma tendsto_neg_nhdsGT_zero : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝[<] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ neg_lt_zero.mpr hx⟩

private lemma tendsto_neg_nhdsLT_zero : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hx ↦ neg_pos.mpr hx⟩

private lemma side_damped_integral_limit_neg {f : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {bnd : ℝ → ℝ}
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hbnd_int : Integrable bnd volume)
    (hf_meas : ∀ x ≠ 0, AEStronglyMeasurable (f x) volume)
    (hbnd_unif : ∀ x ≠ 0, |x| < δ₀ → ∀ y ≠ 0, ‖f x y‖ ≤ bnd y)
    (hpt_M : ∀ y ≠ 0, Tendsto (fun x ↦ f x y) (𝓝[<] 0) (𝓝 (g y))) :
    Integrable g volume ∧ Tendsto (fun x ↦ ∫ y : ℝ, f x y) (𝓝[<] 0) (𝓝 (∫ y : ℝ, g y)) := by
  have hpos := side_damped_integral_limit (f := fun x y ↦ f (-x) y) (g := g) hδ₀ hbnd_int
    (fun x hx ↦ hf_meas (-x) (neg_ne_zero.mpr hx))
    (fun x hx hxd y hy0 ↦ hbnd_unif (-x) (neg_ne_zero.mpr hx) (by rwa [abs_neg]) y hy0)
    (fun y hy0 ↦ (hpt_M y hy0).comp tendsto_neg_nhdsGT_zero)
  refine ⟨hpos.1, ?_⟩
  exact (hpos.2.comp tendsto_neg_nhdsLT_zero).congr fun x ↦ by simp

private lemma exists_boundary_values_of_real_damped {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) (hM_ne : M ≠ 0 ∨ N ≠ 0) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ uP uM duP duM : ℂ,
      Tendsto (fun x ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))
        (𝓝[>] 0) (𝓝 uP) ∧
      Tendsto (fun x ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ))
        (𝓝[<] 0) (𝓝 uM) ∧
      (N ≠ 0 →
        Tendsto (fun x ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) x *
          F (y : ℂ)) (𝓝[>] 0) (𝓝 duP) ∧
        Tendsto (fun x ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) x *
          F (y : ℂ)) (𝓝[<] 0) (𝓝 duM)) ∧
      (N = 0 → M ≠ 0 → M *ᵥ ![uP, uM] = 0) ∧
      (N ≠ 0 → M *ᵥ ![uP, uM] = N *ᵥ ![duP, -duM]) := by
  classical
  have hcore_orig := hcore
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, hreal, _, hpde, htr, _, haPos, _,
    p, hp, A₀, A₁, _, B₀, B₁, _, hc, hbnd, _, hbx⟩
  rcases (isExpGrowthEntire_def q F).mp (mem_expGrowthEntireSpace_iff.mp hF) with
    ⟨hF_diff, AF, hAF, BF, hBF, hF_bnd⟩
  have hat_pos : 0 < a t := haPos t ht
  rcases exists_boundary_coeff_bounds_near_zero hM_ne (hbx t ht) with
    ⟨δ₀', hδ₀', MA₀, MA₁, MB₀, MB₁, hMA₀, hMA₁, _, _, hb₀, hb₁⟩
  set δ₀ : ℝ := min δ₀' 1; have hδ₀ : 0 < δ₀ := lt_min hδ₀' zero_lt_one
  set MB : ℝ := max MB₀ MB₁ + BF
  let bnd₀ : ℝ → ℝ := fun y ↦
    AF * MA₀ * Real.exp MB * Real.exp (-ε * y ^ 2 + 0 * |y| + MB * |y| ^ max p q)
  have hbnd₀_int : Integrable bnd₀ volume :=
    (integrable_exp_quad_lin_rpow_real hε0 0 (by positivity) (greensMaxMemIoo hp hq)).const_mul _
  have hbnd₀_unif : ∀ x ≠ 0, |x| < δ₀ → ∀ y ≠ 0,
      ‖(Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)‖ ≤ bnd₀ y := fun x hx hxd y hy0 ↦ by
    rcases hb₀ x hx (hxd.trans_le (min_le_left _ _)) with ⟨hAx, _⟩
    rw [← hreal t ht x hx y hy0, greensExt_eq_exp_mul_reduced a Gext t x (y : ℂ),
      norm_mul, norm_mul, norm_mul, greensRealPhaseNormOne, one_mul]
    have hd_norm : ‖(Real.exp (-ε * y ^ 2) : ℂ)‖ = Real.exp (-ε * y ^ 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hFb : ‖F (y : ℂ)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hF_bnd (y : ℂ)
    have hred_y : ‖reducedGreensKernel a Gext t x (y : ℂ)‖ ≤ MA₀ * Real.exp (B₀ t x * |y| ^ p) := by
      have hb1 := (hbnd t ht x hx (y : ℂ) (ofReal_mem_doubleSector hα hy0)).1
      rw [Complex.norm_real, Real.norm_eq_abs] at hb1
      exact hb1.trans (mul_le_mul_of_nonneg_right hAx (Real.exp_nonneg _))
    have ht0 := greensExpRpowPairLe hp hq hMA₀ ((hc B₀ (by simp)).2 t ht x hx) hAF hBF
      (show B₀ t x + BF ≤ MB from by linarith [le_max_left MB₀ MB₁]) hred_y hFb
    rw [hd_norm, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ht0 (Real.exp_nonneg _)).trans_eq ?_
    dsimp only [bnd₀]; rw [zero_mul, add_zero, ← mul_assoc, mul_comm (Real.exp (-ε * y ^ 2)),
      mul_assoc _ (Real.exp (-ε * y ^ 2)), ← Real.exp_add]
  have hG_tr : ∀ y : ℝ, ∃ gP gM dgP dgM : ℂ,
      (y ≠ 0 → Tendsto (fun x ↦ G t x y) (𝓝[>] 0) (𝓝 gP) ∧
        Tendsto (fun x ↦ G t x y) (𝓝[<] 0) (𝓝 gM)) ∧
      (y ≠ 0 → N ≠ 0 → Tendsto (fun x ↦ deriv (fun s ↦ G t s y) x) (𝓝[>] 0) (𝓝 dgP) ∧
        Tendsto (fun x ↦ deriv (fun s ↦ G t s y) x) (𝓝[<] 0) (𝓝 dgM)) ∧
      (y ≠ 0 → N = 0 → M ≠ 0 → M *ᵥ ![gP, gM] = 0) ∧
      (y ≠ 0 → N ≠ 0 → M *ᵥ ![gP, gM] = N *ᵥ ![dgP, -dgM]) := fun y ↦ by
    by_cases hy0 : y = 0
    · exact ⟨0, 0, 0, 0, fun h ↦ (h hy0).elim, fun h ↦ (h hy0).elim,
        fun h ↦ (h hy0).elim, fun h ↦ (h hy0).elim⟩
    · have htr_y := htr y hy0 t ht; rw [satisfiesTransmission_def] at htr_y
      rcases htr_y with ⟨hM0, hN0⟩ | ⟨_, hN0, gP, gM, hp, hm, hmat⟩ |
          ⟨hNne, gP, gM, dgP, dgM, hp, hm, hdp, hdm, hmat⟩
      · exfalso; exact hM_ne.elim (fun h ↦ h hM0) (fun h ↦ h hN0)
      · exact ⟨gP, gM, 0, 0, fun _ ↦ ⟨hp, hm⟩, fun _ hN ↦ (hN hN0).elim,
          fun _ _ _ ↦ hmat, fun _ hN ↦ (hN hN0).elim⟩
      · exact ⟨gP, gM, dgP, dgM, fun _ ↦ ⟨hp, hm⟩, fun _ _ ↦ ⟨hdp, hdm⟩,
          fun _ hN _ ↦ (hNne hN).elim, fun _ _ ↦ hmat⟩
  choose gP gM dgP dgM hg_lim hdg_lim hmat₀ hmat₁ using hG_tr
  let Iε : ℝ → ℝ → ℂ := fun x y ↦ (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)
  let IεP : ℝ → ℂ := fun y ↦ (Real.exp (-ε * y ^ 2) : ℂ) * gP y * F (y : ℂ)
  let IεM : ℝ → ℂ := fun y ↦ (Real.exp (-ε * y ^ 2) : ℂ) * gM y * F (y : ℂ)
  have hIε_meas : ∀ x ≠ 0, AEStronglyMeasurable (Iε x) volume := fun x hx ↦
    (realFresnelIntegrableDamped hα hcore_orig hq hF ht hx hε0).aestronglyMeasurable
  rcases side_damped_integral_limit hδ₀ hbnd₀_int hIε_meas hbnd₀_unif
    (fun y hy0 ↦ (tendsto_const_nhds.mul (hg_lim y hy0).1).mul tendsto_const_nhds) with
    ⟨hIεP_int, hlim_P⟩
  rcases side_damped_integral_limit_neg hδ₀ hbnd₀_int hIε_meas hbnd₀_unif
    (fun y hy0 ↦ (tendsto_const_nhds.mul (hg_lim y hy0).2).mul tendsto_const_nhds) with
    ⟨hIεM_int, hlim_M⟩
  by_cases hN0 : N = 0
  · refine ⟨∫ y : ℝ, IεP y, ∫ y : ℝ, IεM y, 0, 0, hlim_P, hlim_M,
      fun hNne ↦ (hNne hN0).elim, fun _ hMne ↦ ?_, fun hNne ↦ (hNne hN0).elim⟩
    ext i
    have hzero : (∫ y : ℝ, M i 0 * IεP y + M i 1 * IεM y) = 0 := by
      have hae : (fun y : ℝ ↦ M i 0 * IεP y + M i 1 * IεM y) =ᵐ[volume]
          (fun _ : ℝ ↦ (0 : ℂ)) := by
        filter_upwards [ae_ne_zero] with y hy0
        have hrow := congrFun (hmat₀ y hy0 hN0 hMne) i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hrow
        dsimp only [IεP, IεM]
        linear_combination ((Real.exp (-ε * y ^ 2) : ℂ) * F (y : ℂ)) * hrow
      exact (integral_congr_ae hae).trans (integral_zero ℝ ℂ)
    have hL_eq : (∫ y : ℝ, M i 0 * IεP y + M i 1 * IεM y) =
        M i 0 * (∫ y : ℝ, IεP y) + M i 1 * (∫ y : ℝ, IεM y) :=
      (integral_add (f := fun y ↦ M i 0 * IεP y) (g := fun y ↦ M i 1 * IεM y)
        (hIεP_int.const_mul _) (hIεM_int.const_mul _)).trans
        (by rw [integral_const_mul (μ := volume) (M i 0) IεP,
          integral_const_mul (μ := volume) (M i 1) IεM])
    rw [hL_eq] at hzero
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hzero
  · let bnd₁ : ℝ → ℝ := fun y ↦ AF * (2 * a t * (1 + δ₀) * MA₀ + MA₁) * Real.exp MB *
      Real.exp (-ε * y ^ 2 + 2 * |y| + MB * |y| ^ max p q)
    have hbnd₁_int : Integrable bnd₁ volume :=
      (integrable_exp_quad_lin_rpow_real hε0 2 (by positivity)
        (greensMaxMemIoo hp hq)).const_mul _
    have hbnd₁_unif : ∀ x ≠ 0, |x| < δ₀ → ∀ y ≠ 0,
        ‖(Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) x * F (y : ℂ)‖ ≤ bnd₁ y :=
      fun x hx hxd y hy0 ↦ by
        have hxd' : |x| < δ₀' := hxd.trans_le (min_le_left _ _)
        rcases hb₀ x hx hxd' with ⟨hAx0, _⟩; rcases hb₁ hN0 x hx hxd' with ⟨hAx1, _⟩
        have hder_eq := deriv_x_G_eq_Gext hcore_orig ht hx hy0
        have hyD := ofReal_mem_doubleSector hα hy0
        have hdx := norm_deriv_x_greensExt_le a (hpde _ hyD).1 ht hx
        rw [greensRealPhaseNormOne, one_mul, abs_of_pos hat_pos] at hdx
        have hFb : ‖F (y : ℂ)‖ ≤ AF * Real.exp (BF * |y| ^ q) := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using hF_bnd (y : ℂ)
        have hb_all := hbnd t ht x hx (y : ℂ) hyD
        have hnorm_y : ‖(y : ℂ)‖ = |y| := by rw [Complex.norm_real, Real.norm_eq_abs]
        have ht0 := greensExpRpowPairLe hp hq hMA₀ ((hc B₀ (by simp)).2 t ht x hx) hAF hBF
          (show B₀ t x + BF ≤ MB from by linarith [le_max_left MB₀ MB₁])
          (hnorm_y ▸ hb_all.1 |>.trans (mul_le_mul_of_nonneg_right hAx0 (Real.exp_nonneg _)))
          hFb
        have ht1 := greensExpRpowPairLe hp hq hMA₁ ((hc B₁ (by simp)).2 t ht x hx) hAF hBF
          (show B₁ t x + BF ≤ MB from by linarith [le_max_right MB₀ MB₁])
          (hnorm_y ▸ hb_all.2.1 |>.trans (mul_le_mul_of_nonneg_right hAx1
            (Real.exp_nonneg _))) hFb
        have hzx : ‖(y : ℂ) - (x : ℂ)‖ ≤ (1 + δ₀) * Real.exp (2 * |y|) := by
          have h1 : ‖(y : ℂ) - (x : ℂ)‖ ≤ (1 + δ₀) * (1 + |y|) := by
            have hsub : ‖(y : ℂ) - (x : ℂ)‖ ≤ |y| + |x| := by
              simpa [Complex.norm_real, Real.norm_eq_abs] using norm_sub_le (y : ℂ) (x : ℂ)
            nlinarith [abs_nonneg y]
          exact h1.trans (mul_le_mul_of_nonneg_left (one_add_abs_le_exp_two_abs y)
            (by linarith [hδ₀]))
        have he₁ : (1 : ℝ) ≤ Real.exp (2 * |y|) := Real.one_le_exp (by positivity)
        rw [norm_mul, norm_mul, hder_eq]
        have hd_norm : ‖(Real.exp (-ε * y ^ 2) : ℂ)‖ = Real.exp (-ε * y ^ 2) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        rw [hd_norm, mul_assoc]
        have hprod_le : ‖deriv (fun s ↦ Gext t s (y : ℂ)) x‖ * ‖F (y : ℂ)‖ ≤
            AF * (2 * a t * (1 + δ₀) * MA₀ + MA₁) * Real.exp MB * Real.exp (2 * |y|) *
              Real.exp (MB * |y| ^ max p q) := by
          have hp0 := mul_le_mul_of_nonneg_left
            (mul_le_mul hzx ht0 (by positivity) (by positivity)) (by positivity : 0 ≤ 2 * a t)
          have hp1 := mul_le_mul he₁ ht1 (by positivity) (by positivity)
          linarith [mul_le_mul_of_nonneg_right hdx (norm_nonneg (F (y : ℂ)))]
        refine (mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)).trans_eq ?_
        dsimp only [bnd₁]
        rw [mul_assoc (AF * _ * Real.exp MB), ← Real.exp_add, ← mul_assoc,
          mul_comm (Real.exp (-ε * y ^ 2)), mul_assoc _ (Real.exp (-ε * y ^ 2)), ← Real.exp_add]
        congr 2; ring
    let Iε' : ℝ → ℝ → ℂ := fun x y ↦
      (Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) x * F (y : ℂ)
    let IεP' : ℝ → ℂ := fun y ↦ (Real.exp (-ε * y ^ 2) : ℂ) * dgP y * F (y : ℂ)
    let IεM' : ℝ → ℂ := fun y ↦ (Real.exp (-ε * y ^ 2) : ℂ) * dgM y * F (y : ℂ)
    have hIε'_meas : ∀ x ≠ 0, AEStronglyMeasurable (Iε' x) volume := fun x hx ↦ by
      have hm := aestronglyMeasurable_damped_deriv_x hcore_orig hF_diff.continuous ht hx ε
        Complex.continuous_ofReal (fun y hy0 ↦ ofReal_mem_doubleSector hα hy0)
      refine hm.congr ?_
      filter_upwards [ae_ne_zero] with y hy0
      simp only [Iε', deriv_x_G_eq_Gext hcore_orig ht hx hy0, Complex.ofReal_exp]
      push_cast; rfl
    rcases side_damped_integral_limit hδ₀ hbnd₁_int hIε'_meas hbnd₁_unif
      (fun y hy0 ↦ (tendsto_const_nhds.mul (hdg_lim y hy0 hN0).1).mul tendsto_const_nhds) with
      ⟨hIεP'_int, hlim_P'⟩
    rcases side_damped_integral_limit_neg hδ₀ hbnd₁_int hIε'_meas hbnd₁_unif
      (fun y hy0 ↦ (tendsto_const_nhds.mul (hdg_lim y hy0 hN0).2).mul tendsto_const_nhds) with
      ⟨hIεM'_int, hlim_M'⟩
    refine ⟨∫ y : ℝ, IεP y, ∫ y : ℝ, IεM y, ∫ y : ℝ, IεP' y, ∫ y : ℝ, IεM' y,
      hlim_P, hlim_M, fun _ ↦ ⟨hlim_P', hlim_M'⟩, fun hN_eq ↦ (hN0 hN_eq).elim, fun _ ↦ ?_⟩
    ext i
    have heq0 : (∫ y : ℝ, (M i 0 * IεP y + M i 1 * IεM y) -
        (N i 0 * IεP' y + N i 1 * (-IεM' y))) = 0 := by
      have hae : (fun y : ℝ ↦ (M i 0 * IεP y + M i 1 * IεM y) -
          (N i 0 * IεP' y + N i 1 * (-IεM' y))) =ᵐ[volume] (fun _ : ℝ ↦ (0 : ℂ)) := by
        filter_upwards [ae_ne_zero] with y hy0
        have hrow := congrFun (hmat₁ y hy0 hN0) i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one] at hrow
        dsimp only [IεP, IεM, IεP', IεM']
        linear_combination ((Real.exp (-ε * y ^ 2) : ℂ) * F (y : ℂ)) * hrow
      exact (integral_congr_ae hae).trans (integral_zero ℝ ℂ)
    have hL_int : Integrable (fun y ↦ M i 0 * IεP y + M i 1 * IεM y) volume :=
      (hIεP_int.const_mul (M i 0)).add (hIεM_int.const_mul (M i 1))
    have hR_int : Integrable (fun y ↦ N i 0 * IεP' y + N i 1 * (-IεM' y)) volume :=
      (hIεP'_int.const_mul (N i 0)).add (hIεM'_int.neg.const_mul (N i 1))
    have heq1 : (∫ y : ℝ, M i 0 * IεP y + M i 1 * IεM y) -
        (∫ y : ℝ, N i 0 * IεP' y + N i 1 * (-IεM' y)) = 0 :=
      (integral_sub hL_int hR_int).symm.trans heq0
    have hL_eq : (∫ y : ℝ, M i 0 * IεP y + M i 1 * IεM y) =
        M i 0 * (∫ y : ℝ, IεP y) + M i 1 * (∫ y : ℝ, IεM y) :=
      (integral_add (f := fun y ↦ M i 0 * IεP y) (g := fun y ↦ M i 1 * IεM y)
        (hIεP_int.const_mul _) (hIεM_int.const_mul _)).trans
        (by rw [integral_const_mul (μ := volume) (M i 0) IεP,
          integral_const_mul (μ := volume) (M i 1) IεM])
    have hR_eq : (∫ y : ℝ, N i 0 * IεP' y + N i 1 * (-IεM' y)) =
        N i 0 * (∫ y : ℝ, IεP' y) + N i 1 * (-(∫ y : ℝ, IεM' y)) :=
      (integral_add (f := fun y ↦ N i 0 * IεP' y) (g := fun y ↦ N i 1 * (-IεM' y))
        (hIεP'_int.const_mul _) (hIεM'_int.neg.const_mul _)).trans
        (by rw [integral_const_mul (μ := volume) (N i 0) IεP',
          integral_const_mul (μ := volume) (N i 1) (fun y ↦ -IεM' y), integral_neg])
    have heq1' : (M i 0 * (∫ y : ℝ, IεP y) + M i 1 * (∫ y : ℝ, IεM y)) -
        (N i 0 * (∫ y : ℝ, IεP' y) + N i 1 * (-(∫ y : ℝ, IεM' y))) = 0 := by
      rwa [← hL_eq, ← hR_eq]
    have heq2 := sub_eq_zero.mp heq1'
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using heq2

private lemma tendsto_limit_of_uniform_and_eventually_tendsto
    {F : ℝ → ℝ → ℂ} {f : ℝ → ℂ} {p' : Filter ℝ} [p'.NeBot]
    {L : ℝ → ℂ} (hunif : TendstoUniformlyOnFilter F f (𝓝[>] 0) p')
    (hL : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (F ε) p' (𝓝 (L ε))) :
    ∃ ℓ : ℂ, Tendsto L (𝓝[>] 0) (𝓝 ℓ) ∧ Tendsto f p' (𝓝 ℓ) := by
  have hc : Cauchy (map L (𝓝[>] 0)) := by
    rw [Metric.cauchy_iff]; refine ⟨Filter.map_neBot, fun η hη ↦ ?_⟩
    have hu := (Metric.tendstoUniformlyOnFilter_iff.mp hunif) (η / 3) (by positivity)
    rw [eventually_prod_iff] at hu
    rcases hu with ⟨pε, hpε, px, hpx, hbound⟩
    let Sε : Set ℝ := {ε : ℝ | pε ε ∧ Tendsto (F ε) p' (𝓝 (L ε))}
    refine ⟨L '' Sε, Filter.image_mem_map (hpε.and hL), ?_⟩
    rintro _ ⟨ε₁, ⟨hε₁, hL₁⟩, rfl⟩ _ ⟨ε₂, ⟨hε₂, hL₂⟩, rfl⟩
    have h₁ := hL₁.eventually (Metric.ball_mem_nhds (L ε₁) (by positivity : 0 < η / 6))
    have h₂ := hL₂.eventually (Metric.ball_mem_nhds (L ε₂) (by positivity : 0 < η / 6))
    have hF₁ : ∀ᶠ x in p', dist (f x) (F ε₁ x) < η / 3 := hpx.mono fun x hx ↦ hbound hε₁ hx
    have hF₂ : ∀ᶠ x in p', dist (f x) (F ε₂ x) < η / 3 := hpx.mono fun x hx ↦ hbound hε₂ hx
    rcases ((h₁.and h₂).and (hF₁.and hF₂)).exists with ⟨x, ⟨hx₁, hx₂⟩, ⟨hf₁, hf₂⟩⟩
    linarith [dist_triangle4 (L ε₁) (F ε₁ x) (f x) (F ε₂ x), dist_triangle (L ε₁) (F ε₂ x) (L ε₂),
      dist_comm (F ε₁ x) (L ε₁), dist_comm (F ε₁ x) (f x)]
  rcases cauchy_map_iff_exists_tendsto.mp hc with ⟨ℓ, hℓ⟩
  exact ⟨ℓ, hℓ, hunif.tendsto_of_eventually_tendsto hL hℓ⟩

private lemma continuous_mulVec_pair (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (fun v : ℂ × ℂ ↦ A *ᵥ ![v.1, v.2]) := by
  rw [continuous_pi_iff]; intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)

/-- Step 3 of Theorem 3.3 (`main.tex:495-528`): under `SatisfiesGreensCoreOn (doubleSector α)`,
the wave function `waveFunction G F t` satisfies the transmission condition `M, N` at `x = 0±`
for every `t ∈ (0, T)`. -/
theorem satisfiesTransmission_waveFunction_of_core {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    {T : ℝ≥0∞} {V : ℝ → ℝ → ℂ} {M N : Matrix (Fin 2) (Fin 2) ℂ}
    {G : ℝ → ℝ → ℝ → ℂ} {Gext : ℝ → ℝ → ℂ → ℂ} {a : ℝ → ℝ}
    (hcore : SatisfiesGreensCoreOn (doubleSector α) T V M N G Gext a)
    {q : ℝ} (hq : q ∈ Ioo 0 2) {F : ℂ → ℂ} (hF : F ∈ expGrowthEntireSpace q)
    {t : ℝ} (ht : t ∈ timeInterval T) :
    SatisfiesTransmission M N (waveFunction G F t) := by
  classical
  by_cases hMN0 : M = 0 ∧ N = 0
  · exact (satisfiesTransmission_def M N _).mpr (Or.inl hMN0)
  have hM_ne : M ≠ 0 ∨ N ≠ 0 := not_and_or.mp hMN0
  have hcore_orig := hcore
  rw [satisfiesGreensCoreOn_def] at hcore
  rcases hcore with ⟨_, _, _, _, _, _, haPos, _, _⟩
  have hsin := greensSinPos hα; have hcos := greensCosPos hα
  have hat_pos : 0 < a t := haPos t ht
  set ε₀ : ℝ := a t * Real.sin α * Real.cos α; have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_lt : ε₀ < 2 * a t / Real.tan α := c₀_lt_two_div_tan hα hat_pos
  rcases exists_common_dom_near_zero hα hcore_orig hq hF ht hM_ne with
    ⟨δ₀, hδ₀, g₀, _, hg₀_nn, hb₀, hg₀_sq_int, hN_dom⟩
  have unif_of_dom : ∀ {Iε : ℝ → ℝ → ℂ} {tgt : ℝ → ℂ} {g : ℝ → ℝ}
      (hg_nn : ∀ y, 0 ≤ g y) (hg_sq : Integrable (fun y ↦ y ^ 2 * g y) volume)
      (hdiff_eq : ∀ ε ∈ Ioo 0 ε₀, ∀ x ≠ 0, |x| < δ₀ →
        ‖Iε ε x - tgt x‖ ≤ ∫ y : ℝ, ε * (y ^ 2 * g y))
      (p' : Filter ℝ) (hp' : p' ≤ 𝓟 {x : ℝ | x ≠ 0 ∧ |x| < δ₀}),
      TendstoUniformlyOnFilter Iε tgt (𝓝[>] 0) p' := by
    intro Iε tgt g hg_nn hg_sq hdiff_eq p' hp'
    rw [Metric.tendstoUniformlyOnFilter_iff]; intro η hη
    set K_c : ℝ := ∫ y : ℝ, y ^ 2 * g y
    have hK_nn : 0 ≤ K_c := integral_nonneg fun y ↦ mul_nonneg (sq_nonneg y) (hg_nn y)
    have hK_pos : 0 < K_c + 1 := by linarith
    have hε_small : {ε : ℝ | ε ∈ Ioo 0 (min ε₀ (η / (K_c + 1)))} ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min hε₀_pos (div_pos hη hK_pos))
    filter_upwards [Filter.prod_mem_prod hε_small (hp' (mem_principal_self _))] with
      ⟨ε, x⟩ ⟨⟨hε_pos, hε_ub⟩, hx0, hxd⟩
    have h_le := (hdiff_eq ε ⟨hε_pos, hε_ub.trans_le (min_le_left _ _)⟩ x hx0 hxd).trans_eq
      (integral_const_mul ε (fun y ↦ y ^ 2 * g y))
    rw [dist_eq_norm, norm_sub_rev]
    have h_eb : ε < η / (K_c + 1) := hε_ub.trans_le (min_le_right _ _)
    have hlt2 : ε * (K_c + 1) < η := (lt_div_iff₀ hK_pos).mp h_eb
    have hkc_le : ε * K_c ≤ ε * (K_c + 1) := by
      exact mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
    linarith [h_le]
  let Iε : ℝ → ℝ → ℂ := fun ε x ↦ ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)
  let Iε' : ℝ → ℝ → ℂ := fun ε x ↦
    ∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) x * F (y : ℂ)
  have hunif_0 := unif_of_dom hg₀_nn hg₀_sq_int fun ε ⟨hε_pos, hε_lt⟩ x hx0 hxd ↦ by
    have heq := greensExt_damped_eq_of_core hα hcore_orig hq hF ht hx0 hε_pos (hε_lt.trans hε₀_lt)
    change ‖(∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * G t x y * F (y : ℂ)) -
        waveFunction G F t x‖ ≤ ∫ y : ℝ, ε * (y ^ 2 * g₀ y)
    rw [heq, waveFunction_eq_rotated_integral hα hcore_orig hq hF ht hx0,
      ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      ← integral_sub (damped_integrable_of_core hα hcore_orig hq hF ht hx0 hε_pos.le hε_lt)
        (integrable_rotated_greens_of_core hα hcore_orig hq hF ht hx0)]
    refine norm_integral_le_of_norm_le (hg₀_sq_int.const_mul ε) ?_
    filter_upwards [ae_ne_zero] with y hy0
    have he : Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) * Gext t x (rotRayC α y) *
          F (rotRayC α y) - Gext t x (rotRayC α y) * F (rotRayC α y) =
        (Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) - 1) * Gext t x (rotRayC α y) *
          F (rotRayC α y) := by ring
    change ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) * Gext t x (rotRayC α y) *
        F (rotRayC α y) - Gext t x (rotRayC α y) * F (rotRayC α y)‖ ≤ ε * (y ^ 2 * g₀ y)
    rw [he]; exact (hb₀ x hx0 hxd ε hε_pos.le hε_lt.le y hy0).2
  have hp_gt : 𝓝[>] (0 : ℝ) ≤ 𝓟 {x : ℝ | x ≠ 0 ∧ |x| < δ₀} := le_principal_iff.mpr (by
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with x ⟨hx0, hxd⟩; exact ⟨hx0.ne', by rwa [abs_of_pos hx0]⟩)
  have hp_lt : 𝓝[<] (0 : ℝ) ≤ 𝓟 {x : ℝ | x ≠ 0 ∧ |x| < δ₀} := le_principal_iff.mpr (by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ₀)] with x ⟨hxd, hx0⟩
    exact ⟨hx0.ne, by rw [abs_of_neg hx0]; linarith⟩)
  have hε_bnds : ∀ ε : ℝ, ∃ uP uM duP duM : ℂ, ε ∈ Ioo 0 ε₀ →
      Tendsto (Iε ε) (𝓝[>] 0) (𝓝 uP) ∧ Tendsto (Iε ε) (𝓝[<] 0) (𝓝 uM) ∧
      (N ≠ 0 → Tendsto (Iε' ε) (𝓝[>] 0) (𝓝 duP) ∧ Tendsto (Iε' ε) (𝓝[<] 0) (𝓝 duM)) ∧
      (N = 0 → M ≠ 0 → M *ᵥ ![uP, uM] = 0) ∧
      (N ≠ 0 → M *ᵥ ![uP, uM] = N *ᵥ ![duP, -duM]) := fun ε ↦ by
    by_cases h : ε ∈ Ioo 0 ε₀
    · rcases exists_boundary_values_of_real_damped hα hcore_orig hq hF ht hM_ne h.1 with
        ⟨uP, uM, duP, duM, h1, h2, h3, h4, h5⟩
      exact ⟨uP, uM, duP, duM, fun _ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, 0, 0, 0, fun hh ↦ (h hh).elim⟩
  choose uP uM duP duM hε_spec using hε_bnds
  have hε_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀_pos
  have huP_spec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (Iε ε) (𝓝[>] 0) (𝓝 (uP ε)) :=
    hε_ev.mono fun ε hε ↦ (hε_spec ε hε).1
  have huM_spec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (Iε ε) (𝓝[<] 0) (𝓝 (uM ε)) :=
    hε_ev.mono fun ε hε ↦ (hε_spec ε hε).2.1
  rcases tendsto_limit_of_uniform_and_eventually_tendsto (hunif_0 (𝓝[>] 0) hp_gt) huP_spec with
    ⟨ΨP, hΨP_eps, hΨP_x⟩
  rcases tendsto_limit_of_uniform_and_eventually_tendsto (hunif_0 (𝓝[<] 0) hp_lt) huM_spec with
    ⟨ΨM, hΨM_eps, hΨM_x⟩
  by_cases hN0 : N = 0
  · have hMne : M ≠ 0 := hM_ne.elim id fun h ↦ (h hN0).elim
    refine (satisfiesTransmission_def M N _).mpr (Or.inr (Or.inl ⟨hMne, hN0, ΨP, ΨM,
      hΨP_x, hΨM_x, ?_⟩))
    have hlim_M : Tendsto (fun ε ↦ M *ᵥ ![uP ε, uM ε]) (𝓝[>] 0) (𝓝 (M *ᵥ ![ΨP, ΨM])) :=
      ((continuous_mulVec_pair M).tendsto (ΨP, ΨM)).comp (hΨP_eps.prodMk_nhds hΨM_eps)
    have hev0 : (fun ε ↦ M *ᵥ ![uP ε, uM ε]) =ᶠ[𝓝[>] 0] fun _ ↦ 0 :=
      hε_ev.mono fun ε hε ↦ (hε_spec ε hε).2.2.2.1 hN0 hMne
    exact tendsto_nhds_unique hlim_M (tendsto_const_nhds.congr' hev0.symm)
  · rcases hN_dom hN0 with ⟨g₁, _, hg₁_nn, hg₁_sq_int, hb₁⟩
    have hunif_1 := unif_of_dom hg₁_nn hg₁_sq_int fun ε ⟨hε_pos, hε_lt⟩ x hx0 hxd ↦ by
      rcases damped_deriv_x_eq_rotated_of_core hα hcore_orig hq hF ht hx0 hε_pos hε_lt with
        ⟨_, hrot_1_int, heq_Iε'⟩
      have hrot_0_int : Integrable (fun y : ℝ ↦
          deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)) volume := by
        rcases spatial_deriv_bound_on_compact hα hcore_orig hq hF ht isCompact_singleton
          (singleton_subset_iff.mpr (mem_puncturedReal_iff.mpr hx0)) with
          ⟨g_s, _, hg_s_int, _, _, _, hbs, _⟩
        have hmeas : AEStronglyMeasurable
            (fun y : ℝ ↦ deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)) volume :=
          (hrot_1_int.aestronglyMeasurable.mul
            (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun y : ℝ ↦
              Complex.exp ((ε : ℂ) * (rotRayC α y) ^ 2)))).congr
            (Filter.Eventually.of_forall fun y ↦ by
              dsimp only [Pi.mul_apply]
              have hexp : Complex.exp ((ε : ℂ) * (rotRayC α y) ^ 2) *
                  Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) = 1 := by
                rw [← Complex.exp_add,
                  show (ε : ℂ) * (rotRayC α y) ^ 2 + -(ε : ℂ) * (rotRayC α y) ^ 2 = 0 by ring,
                  Complex.exp_zero]
              linear_combination
                (deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)) * hexp)
        refine hg_s_int.mono' hmeas ?_
        filter_upwards [ae_ne_zero] with y hy0
        simpa only [deriv_mul_const_complex] using hbs x (mem_singleton x) y hy0
      change ‖(∫ y : ℝ, (Real.exp (-ε * y ^ 2) : ℂ) * deriv (fun s ↦ G t s y) x * F (y : ℂ)) -
          deriv (waveFunction G F t) x‖ ≤ ∫ y : ℝ, ε * (y ^ 2 * g₁ y)
      rw [heq_Iε', deriv_x_waveFunction_eq_rotated_of_core hα hcore_orig hq hF ht hx0,
        ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        ← integral_sub hrot_1_int hrot_0_int]
      refine norm_integral_le_of_norm_le (hg₁_sq_int.const_mul ε) ?_
      filter_upwards [ae_ne_zero] with y hy0
      have he : Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
            deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y) -
            deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y) =
          (Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) - 1) *
            deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y) := by ring
      change ‖Complex.exp (-(ε : ℂ) * (rotRayC α y) ^ 2) *
          deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y) -
          deriv (fun s ↦ Gext t s (rotRayC α y)) x * F (rotRayC α y)‖ ≤ ε * (y ^ 2 * g₁ y)
      rw [he]; exact (hb₁ x hx0 hxd ε hε_pos.le hε_lt.le y hy0).2
    have hduP_spec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (Iε' ε) (𝓝[>] 0) (𝓝 (duP ε)) :=
      hε_ev.mono fun ε hε ↦ ((hε_spec ε hε).2.2.1 hN0).1
    have hduM_spec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Tendsto (Iε' ε) (𝓝[<] 0) (𝓝 (duM ε)) :=
      hε_ev.mono fun ε hε ↦ ((hε_spec ε hε).2.2.1 hN0).2
    rcases tendsto_limit_of_uniform_and_eventually_tendsto (hunif_1 (𝓝[>] 0) hp_gt) hduP_spec with
      ⟨dΨP, hdΨP_eps, hdΨP_x⟩
    rcases tendsto_limit_of_uniform_and_eventually_tendsto (hunif_1 (𝓝[<] 0) hp_lt) hduM_spec with
      ⟨dΨM, hdΨM_eps, hdΨM_x⟩
    refine (satisfiesTransmission_def M N _).mpr (Or.inr (Or.inr ⟨hN0, ΨP, ΨM, dΨP, dΨM,
      hΨP_x, hΨM_x, hdΨP_x, hdΨM_x, ?_⟩))
    have hlim_L : Tendsto (fun ε ↦ M *ᵥ ![uP ε, uM ε]) (𝓝[>] 0) (𝓝 (M *ᵥ ![ΨP, ΨM])) :=
      ((continuous_mulVec_pair M).tendsto (ΨP, ΨM)).comp (hΨP_eps.prodMk_nhds hΨM_eps)
    have hlim_R : Tendsto (fun ε ↦ N *ᵥ ![duP ε, -duM ε]) (𝓝[>] 0) (𝓝 (N *ᵥ ![dΨP, -dΨM])) :=
      ((continuous_mulVec_pair N).tendsto (dΨP, -dΨM)).comp (hdΨP_eps.prodMk_nhds hdΨM_eps.neg)
    have hev_eq : (fun ε ↦ M *ᵥ ![uP ε, uM ε]) =ᶠ[𝓝[>] 0] fun ε ↦ N *ᵥ ![duP ε, -duM ε] :=
      hε_ev.mono fun ε hε ↦ (hε_spec ε hε).2.2.2.2 hN0
    exact tendsto_nhds_unique hlim_L (hlim_R.congr' hev_eq.symm)

end Papers.arxiv_2203_10055
