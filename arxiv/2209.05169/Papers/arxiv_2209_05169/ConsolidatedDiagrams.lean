module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Gowdridge, Nikolaos Dervilis, Keith
   Worden, "On the application of the generating series for nonlinear systems with polynomial
   stiffness", arXiv:2209.05169, https://arxiv.org/abs/2209.05169. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05169.Defs
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Asymmetric Duffing Scaling, Consolidated Expansion, and Feynman Tree Diagrams

Formalizes Section 3 (`\label{sec:consol}`, Eqs. 12–21, Rules 1–5, and `figures/Figure_1.tex`)
of Gowdridge, Dervilis, and Worden (`arXiv:2209.05169`).
-/

public section

namespace Papers.arxiv_2209_05169

open scoped BigOperators

/-! ### 1. Non-dimensional scaling of the asymmetric Duffing oscillator (Eq. 2 → Eq. 12) -/

section DuffingScaling

theorem duffingNatFreq_sq {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : duffingNatFreq m k ^ 2 = k / m := by
  rw [duffingNatFreq_def]; exact Real.sq_sqrt (div_nonneg hk.le hm.le)
theorem duffingNatFreq_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < duffingNatFreq m k := by
  rw [duffingNatFreq_def]; exact Real.sqrt_pos.mpr (div_pos hk hm)
/-- Algebraic rescaling reducing Eq. 2 (`\label{eq:aduff}`) to Eq. 12 (`\label{eq:saduff}`). -/
theorem asymmetricDuffing_scaling {m c k k₂ k₃ y₀ y y' y'' x : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hy₀ : y₀ ≠ 0)
    (hode : m * y'' + c * y' + k * y + k₂ * y ^ 2 + k₃ * y ^ 3 = x) :
    let ω₀ := duffingNatFreq m k; let a := duffingScaledDamping m c k
    let ε₁ := duffingScaledQuad k k₂ y₀; let ε₂ := duffingScaledCubic k k₃ y₀
    let z := y / y₀; let z' := y' / (ω₀ * y₀); let z'' := y'' / (ω₀ ^ 2 * y₀)
    z'' + a * z' + z + ε₁ * z ^ 2 + ε₂ * z ^ 3 = x / (k * y₀) := by
  dsimp only; have hω₀_sq := duffingNatFreq_sq hm hk
  rw [duffingScaledDamping_def, duffingScaledQuad_def, duffingScaledCubic_def, ← hode]
  field_simp; rw [hω₀_sq]; field_simp
/-- ODE rescaling $z(\tau) = y(\tau / \omega_0) / y_0$ under $\tau = \omega_0 t$ (Eq. 12). -/
theorem asymmetricDuffing_ode_scaling {m c k k₂ k₃ y₀ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hy₀ : y₀ ≠ 0) (y x y' y'' : ℝ → ℝ)
    (hy₁ : ∀ t : ℝ, HasDerivAt y (y' t) t) (hy₂ : ∀ t : ℝ, HasDerivAt y' (y'' t) t)
    (hode : ∀ t : ℝ, m * y'' t + c * y' t + k * y t + k₂ * (y t) ^ 2 + k₃ * (y t) ^ 3 = x t) :
    let ω₀ := duffingNatFreq m k; let a := duffingScaledDamping m c k
    let ε₁ := duffingScaledQuad k k₂ y₀; let ε₂ := duffingScaledCubic k k₃ y₀
    let z : ℝ → ℝ := fun τ ↦ y (τ / ω₀) / y₀
    let z' : ℝ → ℝ := fun τ ↦ y' (τ / ω₀) / (ω₀ * y₀)
    let z'' : ℝ → ℝ := fun τ ↦ y'' (τ / ω₀) / (ω₀ ^ 2 * y₀)
    (∀ τ : ℝ, HasDerivAt z (z' τ) τ) ∧ (∀ τ : ℝ, HasDerivAt z' (z'' τ) τ) ∧
      (∀ τ : ℝ, z'' τ + a * z' τ + z τ + ε₁ * (z τ) ^ 2 + ε₂ * (z τ) ^ 3 =
        x (τ / ω₀) / (k * y₀)) := by
  dsimp only; set ω₀ := duffingNatFreq m k
  have hlin : ∀ τ : ℝ, HasDerivAt (fun s : ℝ ↦ s / ω₀) ω₀⁻¹ τ := fun τ ↦ by
    simpa [div_eq_mul_inv] using (hasDerivAt_id τ).mul_const ω₀⁻¹
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_, fun τ ↦ asymmetricDuffing_scaling hm hk hy₀ (hode (τ / ω₀))⟩
  · have hc := ((hy₁ (τ / ω₀)).comp τ (hlin τ)).div_const y₀
    dsimp [Function.comp_apply] at hc; convert hc using 1; field_simp
  · have hc := ((hy₂ (τ / ω₀)).comp τ (hlin τ)).div_const (ω₀ * y₀)
    dsimp [Function.comp_apply] at hc; convert hc using 1; field_simp
/-- Symmetric Duffing ODE rescaling (Eq. 3 `\label{eq:sduff}`, $k_2 = 0$). -/
theorem symmetricDuffing_ode_scaling {m c k k₃ y₀ : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hy₀ : y₀ ≠ 0) (y x y' y'' : ℝ → ℝ)
    (hy₁ : ∀ t : ℝ, HasDerivAt y (y' t) t) (hy₂ : ∀ t : ℝ, HasDerivAt y' (y'' t) t)
    (hode : ∀ t : ℝ, m * y'' t + c * y' t + k * y t + k₃ * (y t) ^ 3 = x t) :
    let ω₀ := duffingNatFreq m k; let a := duffingScaledDamping m c k
    let ε₂ := duffingScaledCubic k k₃ y₀
    let z : ℝ → ℝ := fun τ ↦ y (τ / ω₀) / y₀
    let z' : ℝ → ℝ := fun τ ↦ y' (τ / ω₀) / (ω₀ * y₀)
    let z'' : ℝ → ℝ := fun τ ↦ y'' (τ / ω₀) / (ω₀ ^ 2 * y₀)
    (∀ τ : ℝ, HasDerivAt z (z' τ) τ) ∧ (∀ τ : ℝ, HasDerivAt z' (z'' τ) τ) ∧
      (∀ τ : ℝ, z'' τ + a * z' τ + z τ + ε₂ * (z τ) ^ 3 = x (τ / ω₀) / (k * y₀)) := by
  have h := @asymmetricDuffing_ode_scaling m c k 0 k₃ y₀ hm hk hy₀ y x y' y'' hy₁ hy₂
    (fun t ↦ by simp only [zero_mul, add_zero]; exact hode t)
  refine ⟨h.1, h.2.1, fun τ ↦ ?_⟩; have hτ := h.2.2 τ; dsimp only at hτ ⊢
  rw [duffingScaledQuad_def, zero_mul, zero_div, zero_mul, add_zero] at hτ; exact hτ
end DuffingScaling
/-! ### 2. Frequency-domain FRF and consolidated perturbation expansion (Eqs. 13–21) -/
section ConsolidatedExpansion

theorem linearFRF_denom_ne_zero {α ω : ℝ} (h : 1 - ω ^ 2 ≠ 0 ∨ α * ω ≠ 0) :
    (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)) ≠ 0 := by
  intro heq; rcases h with h | h
  · have hre := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.zero_re, zero_mul, mul_zero, sub_zero, add_zero] at hre
    exact h hre
  · have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.zero_im, mul_zero, zero_add, one_mul] at him
    exact h him
theorem linearFRF_mul_denom {α ω : ℝ} (h : 1 - ω ^ 2 ≠ 0 ∨ α * ω ≠ 0) :
    (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)) * linearFRF α ω = 1 := by
  rw [linearFRF_def]; exact mul_inv_cancel₀ (linearFRF_denom_ne_zero h)
/-- Uniform $L^\infty$ bound on $H(\omega) = (1 + i \alpha \omega - \omega^2)^{-1}$. -/
theorem linearFRF_norm_le_of_ne_zero {α : ℝ} (hα : α ≠ 0) (ω : ℝ) :
    ‖linearFRF α ω‖ ≤ max 1 (Real.sqrt 2 / |α|) := by
  set z : ℂ := ((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)
  have hnsq : Complex.normSq z = (1 - ω ^ 2) ^ 2 + (α * ω) ^ 2 := by
    rw [show z = ((1 - ω ^ 2 : ℝ) : ℂ) + ((α * ω : ℝ) : ℂ) * Complex.I by dsimp [z]; ring,
      Complex.normSq_add_mul_I]
  have hlow : min 1 (α ^ 2 / 2) ≤ (1 - ω ^ 2) ^ 2 + (α * ω) ^ 2 := by
    by_cases h2 : 2 ≤ α ^ 2
    · rw [min_eq_left (by linarith)]; nlinarith [sq_nonneg ω, sq_nonneg (ω ^ 2)]
    · push Not at h2; rw [min_eq_right (by linarith)]
      nlinarith [sq_nonneg (ω ^ 2), sq_nonneg (1 - ω ^ 2), sq_nonneg α]
  rw [linearFRF_def, norm_inv, Complex.norm_def, hnsq]
  refine (inv_anti₀ (Real.sqrt_pos.mpr (lt_min zero_lt_one (half_pos (sq_pos_of_ne_zero hα))))
    (Real.sqrt_le_sqrt hlow)).trans ?_
  by_cases h2 : 2 ≤ α ^ 2
  · rw [min_eq_left (by linarith), Real.sqrt_one, inv_one]; exact le_max_left 1 _
  · push Not at h2
    rw [min_eq_right (by linarith), Real.sqrt_div (sq_nonneg α), Real.sqrt_sq_eq_abs, inv_div]
    exact le_max_right 1 _
/-- Commutativity of two-fold frequency convolution $(Y_1 * Y_2)(\omega) = (Y_2 * Y_1)(\omega)$. -/
theorem freqConv2_comm (Y₁ Y₂ : ℝ → ℂ) (ω : ℝ) : freqConv2 Y₁ Y₂ ω = freqConv2 Y₂ Y₁ ω := by
  rw [freqConv2_def, freqConv2_def]
  have h1 : (∫ s : ℝ, Y₁ s * Y₂ (ω - s)) = ∫ s : ℝ, Y₁ (s + ω) * Y₂ (-s) :=
    (MeasureTheory.integral_add_right_eq_self (μ := MeasureTheory.volume)
      (fun s : ℝ ↦ Y₁ s * Y₂ (ω - s)) ω).symm.trans (MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun s ↦ by dsimp; rw [show ω - (s + ω) = -s by ring]))
  have hneg : (∫ s : ℝ, Y₁ (-s + ω) * Y₂ (- -s)) = ∫ s : ℝ, Y₁ (s + ω) * Y₂ (-s) := by
    simpa using MeasureTheory.integral_comp (LinearIsometryEquiv.neg ℝ)
      (fun s : ℝ ↦ Y₁ (s + ω) * Y₂ (-s))
  rw [h1, ← hneg]; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
    dsimp; rw [show -s + ω = ω - s by ring, neg_neg, mul_comm])
/-- Symmetry of three-fold frequency convolution in its last two arguments. -/
theorem freqConv3_swap₂₃ (Y₁ Y₂ Y₃ : ℝ → ℂ) (ω : ℝ) :
    freqConv3 Y₁ Y₂ Y₃ ω = freqConv3 Y₁ Y₃ Y₂ ω := by
  rw [freqConv3_def, freqConv3_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₁ ↦ ?_)
  have h : ∀ A B : ℝ → ℂ, (∫ ω₂ : ℝ, Y₁ ω₁ * A ω₂ * B (ω - ω₁ - ω₂)) =
      Y₁ ω₁ * freqConv2 A B (ω - ω₁) := fun A B ↦ by
    rw [freqConv2_def, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦ by dsimp; ring)
  dsimp only; rw [h, h, freqConv2_comm]
/-- Symmetry of three-fold frequency convolution in its first two arguments via Fubini. -/
theorem freqConv3_swap₁₂ {Y₁ Y₂ Y₃ : ℝ → ℂ} {ω : ℝ}
    (hint : MeasureTheory.Integrable
      (Function.uncurry fun ω₁ ω₂ : ℝ ↦ Y₁ ω₁ * Y₂ ω₂ * Y₃ (ω - ω₁ - ω₂))) :
    freqConv3 Y₁ Y₂ Y₃ ω = freqConv3 Y₂ Y₁ Y₃ ω := by
  rw [freqConv3_def, freqConv3_def, MeasureTheory.integral_integral_swap hint]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₁ ↦ by
      dsimp only [Function.uncurry]; rw [mul_comm (Y₁ ω₁), sub_right_comm]))

private lemma freqConv3_eq_conv2 (Y₁ Y₂ Y₃ : ℝ → ℂ) (ω : ℝ) :
    freqConv3 Y₁ Y₂ Y₃ ω = freqConv2 Y₁ (freqConv2 Y₂ Y₃) ω := by
  rw [freqConv3_def, freqConv2_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₁ ↦ ?_)
  dsimp only; rw [freqConv2_def, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₂ ↦ by dsimp; ring)

/-- Unsymmetric iterated form of three-fold frequency convolution
$(Y_1 * Y_2 * Y_3)(\omega) = \int_{-\infty}^\infty \int_{-\infty}^\infty
Y_1(\omega - \Omega) Y_2(\Omega - \Omega') Y_3(\Omega')\,d\Omega'\,d\Omega$
(Eq. 15 `\label{eq:conv3}`). -/
theorem freqConv3_eq_unsymm (Y₁ Y₂ Y₃ : ℝ → ℂ) (ω : ℝ) :
    freqConv3 Y₁ Y₂ Y₃ ω = ∫ Ω : ℝ, ∫ Ω' : ℝ, Y₁ (ω - Ω) * Y₂ (Ω - Ω') * Y₃ Ω' := by
  rw [freqConv3_eq_conv2, freqConv2_comm, freqConv2_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun Ω ↦ ?_)
  dsimp only
  rw [freqConv2_comm, freqConv2_def, ← MeasureTheory.integral_mul_const]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun Ω' ↦ by dsimp only; ring)
private lemma mp_sub_left (u : ℝ) : MeasureTheory.MeasurePreserving
    (fun s : ℝ ↦ u - s) MeasureTheory.volume MeasureTheory.volume := by
  convert (MeasureTheory.measurePreserving_add_right MeasureTheory.volume u).comp
    (LinearIsometryEquiv.neg ℝ).measurePreserving using 1
  ext s; dsimp [Function.comp_apply]; ring
private lemma qmp_of_sections {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (hsec : ∀ x : ℝ, MeasureTheory.MeasurePreserving (fun y : ℝ ↦ f (x, y))
      MeasureTheory.volume MeasureTheory.volume) :
    MeasureTheory.QuasiMeasurePreserving f
      (MeasureTheory.volume.prod MeasureTheory.volume) MeasureTheory.volume := by
  refine ⟨hm.aemeasurable, MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [MeasureTheory.Measure.map_apply hm hs, MeasureTheory.Measure.prod_apply (hm hs)]
  exact (MeasureTheory.lintegral_congr fun x ↦
    ((hsec x).measure_preimage hs.nullMeasurableSet).trans h0).trans MeasureTheory.lintegral_zero
private lemma integrable_freqConv2 {f g : ℝ → ℂ}
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g) :
    MeasureTheory.Integrable (freqConv2 f g) := by
  have hm : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * g (p.2 - p.1))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (hf.1.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
      (hg.1.comp_quasiMeasurePreserving (qmp_of_sections (f := fun p : ℝ × ℝ ↦ p.2 - p.1)
        (by fun_prop) (MeasureTheory.measurePreserving_sub_right _)))
  have hprod : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ f p.1 * g (p.2 - p.1))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine (MeasureTheory.integrable_prod_iff hm).mpr ⟨Filter.Eventually.of_forall fun x ↦ ?_, ?_⟩
    · simpa using ((MeasureTheory.measurePreserving_sub_right
        MeasureTheory.volume x).integrable_comp_of_integrable hg).const_mul (f x)
    · simp_rw [norm_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ ‖g u‖)]
      exact hf.norm.mul_const _
  refine hprod.integral_prod_right.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; exact (freqConv2_def f g ω).symm
private lemma bdd_freqConv2 {f g : ℝ → ℂ}
    (hf : MeasureTheory.Integrable f) (hg : ∃ M : ℝ, ∀ ω : ℝ, ‖g ω‖ ≤ M) :
    ∃ M : ℝ, ∀ ω : ℝ, ‖freqConv2 f g ω‖ ≤ M := by
  rcases hg with ⟨Mg, hMg⟩; refine ⟨max Mg 0 * ∫ u : ℝ, ‖f u‖, fun ω ↦ ?_⟩
  refine (MeasureTheory.norm_integral_le_of_norm_le (hf.norm.const_mul (max Mg 0))
    (Filter.Eventually.of_forall fun ω₁ ↦ ?_)).trans_eq (MeasureTheory.integral_const_mul _ _)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hMg (ω - ω₁)).trans (le_max_left _ _)) (norm_nonneg _)
private lemma integrable_uncurry_freqConv3 {f g h : ℝ → ℂ}
    (hf : MeasureTheory.Integrable f) (hg : MeasureTheory.Integrable g)
    (hh_int : MeasureTheory.Integrable h) (hh_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖h ω‖ ≤ M) (ω : ℝ) :
    MeasureTheory.Integrable (Function.uncurry fun ω₁ ω₂ : ℝ ↦ f ω₁ * g ω₂ * h (ω - ω₁ - ω₂)) := by
  rcases hh_bdd with ⟨Mh, hMh⟩
  exact ((hf.mul_prod hg).bdd_mul (hh_int.aestronglyMeasurable.comp_quasiMeasurePreserving
    (qmp_of_sections (f := fun p : ℝ × ℝ ↦ ω - p.1 - p.2) (by fun_prop)
      fun x ↦ mp_sub_left (ω - x)))
    (Filter.Eventually.of_forall fun p : ℝ × ℝ ↦ hMh (ω - p.1 - p.2))).congr
    (Filter.Eventually.of_forall fun p ↦ by dsimp [Function.uncurry]; ring)
private lemma integrable_and_bdd_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ x ∈ s, MeasureTheory.Integrable (F x) ∧ ∃ M : ℝ, ∀ ω : ℝ, ‖F x ω‖ ≤ M) :
    MeasureTheory.Integrable (fun ω : ℝ ↦ ∑ x ∈ s, F x ω) ∧
      ∃ M : ℝ, ∀ ω : ℝ, ‖∑ x ∈ s, F x ω‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, 0, fun _ ↦ by simp⟩
  | insert a s ha ih =>
    rcases hF a (Finset.mem_insert_self a s) with ⟨hi_a, Ma, hMa⟩
    rcases ih (fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)) with ⟨hi_s, Ms, hMs⟩
    refine ⟨(hi_a.add hi_s).congr (Filter.Eventually.of_forall fun ω ↦
      (Finset.sum_insert (f := fun x ↦ F x ω) ha).symm), Ma + Ms, fun ω ↦ ?_⟩
    rw [Finset.sum_insert ha]; exact (norm_add_le _ _).trans (add_le_add (hMa ω) (hMs ω))
private lemma integrable_and_bdd_frf_mul {α : ℝ} (hα : α ≠ 0) (c : ℂ) {F : ℝ → ℂ}
    (hF : MeasureTheory.Integrable F) (hFb : ∃ M : ℝ, ∀ ω : ℝ, ‖F ω‖ ≤ M) :
    MeasureTheory.Integrable (fun ω ↦ c * linearFRF α ω * F ω) ∧
      ∃ M : ℝ, ∀ ω : ℝ, ‖c * linearFRF α ω * F ω‖ ≤ M := by
  have hH_bdd := linearFRF_norm_le_of_ne_zero hα
  set C := max 1 (Real.sqrt 2 / |α|); have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hH_meas : MeasureTheory.AEStronglyMeasurable (linearFRF α) :=
    Continuous.aestronglyMeasurable (Continuous.inv₀ (by fun_prop) fun ω ↦
      linearFRF_denom_ne_zero
        (if hω : ω = 0 then Or.inl (by subst hω; norm_num) else Or.inr (mul_ne_zero hα hω)))
  rcases hFb with ⟨M, hM⟩
  refine ⟨((hF.bdd_mul hH_meas (Filter.Eventually.of_forall hH_bdd)).const_mul c).congr
      (Filter.Eventually.of_forall fun ω ↦ by dsimp; ring), ‖c‖ * (C * max M 0), fun ω ↦ ?_⟩
  rw [norm_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hH_bdd ω) ((hM ω).trans (le_max_left _ _)) (norm_nonneg _) hC) (norm_nonneg _)
private lemma integrable_and_bdd_scale (c : ℂ) {F : ℝ → ℂ}
    (h : MeasureTheory.Integrable F ∧ ∃ M : ℝ, ∀ ω : ℝ, ‖F ω‖ ≤ M) :
    MeasureTheory.Integrable (fun ω ↦ c * F ω) ∧ ∃ M : ℝ, ∀ ω : ℝ, ‖c * F ω‖ ≤ M :=
  ⟨h.1.const_mul c, ‖c‖ * max h.2.choose 0, fun ω ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left
      ((h.2.choose_spec ω).trans (le_max_left _ _)) (norm_nonneg _)⟩
private lemma integrable_and_bdd_consolidatedTerm {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M) :
    ∀ (n i j : ℕ), i + j = n →
      MeasureTheory.Integrable (consolidatedTerm α ε₁ ε₂ X i j) ∧
        ∃ M : ℝ, ∀ ω : ℝ, ‖consolidatedTerm α ε₁ ε₂ X i j ω‖ ≤ M := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j hsum; by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      rw [show consolidatedTerm α ε₁ ε₂ X 0 0 = fun ω ↦ 1 * linearFRF α ω * X ω from
        funext fun ω ↦ by simp [consolidatedTerm_def]]
      exact integrable_and_bdd_frf_mul hα 1 hX_int hX_bdd
    · set Y := consolidatedTerm α ε₁ ε₂ X
      set t1 : ℝ → ℂ := fun ω ↦ if _hi : 0 < i then -ε₁ * ∑ i₁ ∈ (Finset.range i).attach,
        ∑ j₁ ∈ (Finset.range (j + 1)).attach,
          freqConv2 (Y i₁.1 j₁.1) (Y (i - 1 - i₁.1) (j - j₁.1)) ω else 0
      set t2 : ℝ → ℂ := fun ω ↦ if _hj : 0 < j then -ε₂ * ∑ i₁ ∈ (Finset.range (i + 1)).attach,
        ∑ i₂ ∈ (Finset.range (i + 1 - i₁.1)).attach, ∑ j₁ ∈ (Finset.range j).attach,
          ∑ j₂ ∈ (Finset.range (j - j₁.1)).attach,
            freqConv3 (Y i₁.1 j₁.1) (Y i₂.1 j₂.1)
              (Y (i - i₁.1 - i₂.1) (j - 1 - j₁.1 - j₂.1)) ω else 0
      have hc2 : ∀ {p₁ q₁ p₂ q₂ : ℕ}, p₁ + q₁ < n → p₂ + q₂ < n →
          MeasureTheory.Integrable (freqConv2 (Y p₁ q₁) (Y p₂ q₂)) ∧
            ∃ M : ℝ, ∀ ω : ℝ, ‖freqConv2 (Y p₁ q₁) (Y p₂ q₂) ω‖ ≤ M := fun h1 h2 ↦
        ⟨integrable_freqConv2 (ih _ h1 _ _ rfl).1 (ih _ h2 _ _ rfl).1,
          bdd_freqConv2 (ih _ h1 _ _ rfl).1 (ih _ h2 _ _ rfl).2⟩
      have ht1 : MeasureTheory.Integrable t1 ∧ ∃ M : ℝ, ∀ ω : ℝ, ‖t1 ω‖ ≤ M := by
        dsimp only [t1]; split_ifs with hi; swap
        · exact ⟨MeasureTheory.integrable_zero _ _ _, 0, fun _ ↦ by simp⟩
        exact integrable_and_bdd_scale (-ε₁) (integrable_and_bdd_sum _ _ fun i₁ _ ↦
          integrable_and_bdd_sum _ _ fun j₁ _ ↦ by
            have := Finset.mem_range.mp i₁.2; have := Finset.mem_range.mp j₁.2
            exact hc2 (by omega) (by omega))
      have ht2 : MeasureTheory.Integrable t2 ∧ ∃ M : ℝ, ∀ ω : ℝ, ‖t2 ω‖ ≤ M := by
        dsimp only [t2]; split_ifs with hj; swap
        · exact ⟨MeasureTheory.integrable_zero _ _ _, 0, fun _ ↦ by simp⟩
        refine integrable_and_bdd_scale (-ε₂) (integrable_and_bdd_sum _ _ fun i₁ _ ↦
          integrable_and_bdd_sum _ _ fun i₂ _ ↦ integrable_and_bdd_sum _ _ fun j₁ _ ↦
            integrable_and_bdd_sum _ _ fun j₂ _ ↦ ?_)
        have := Finset.mem_range.mp i₁.2; have := Finset.mem_range.mp i₂.2
        have := Finset.mem_range.mp j₁.2; have := Finset.mem_range.mp j₂.2
        rw [show freqConv3 (Y i₁.1 j₁.1) (Y i₂.1 j₂.1)
          (Y (i - i₁.1 - i₂.1) (j - 1 - j₁.1 - j₂.1)) = freqConv2 (Y i₁.1 j₁.1)
          (freqConv2 (Y i₂.1 j₂.1) (Y (i - i₁.1 - i₂.1) (j - 1 - j₁.1 - j₂.1))) from
            funext (freqConv3_eq_conv2 _ _ _)]
        exact ⟨integrable_freqConv2 (ih _ (by omega) _ _ rfl).1 (hc2 (by omega) (by omega)).1,
          bdd_freqConv2 (ih _ (by omega) _ _ rfl).1 (hc2 (by omega) (by omega)).2⟩
      rcases ht1 with ⟨h1_int, M1, hM1⟩; rcases ht2 with ⟨h2_int, M2, hM2⟩
      rw [show Y i j = fun ω ↦ 1 * linearFRF α ω * (t1 ω + t2 ω) from funext fun ω ↦ by
        simp only [Y, t1, t2]; rw [consolidatedTerm_def]; simp only [h0, ↓reduceDIte]
        split_ifs <;> ring]
      exact integrable_and_bdd_frf_mul hα 1 (h1_int.add h2_int)
        ⟨M1 + M2, fun ω ↦ (norm_add_le _ _).trans (add_le_add (hM1 ω) (hM2 ω))⟩

theorem integrable_consolidatedTerm {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M)
    (i j : ℕ) : MeasureTheory.Integrable (consolidatedTerm α ε₁ ε₂ X i j) :=
  (integrable_and_bdd_consolidatedTerm hα ε₁ ε₂ hX_int hX_bdd (i + j) i j rfl).1
theorem bdd_consolidatedTerm {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M)
    (i j : ℕ) : ∃ M : ℝ, ∀ ω : ℝ, ‖consolidatedTerm α ε₁ ε₂ X i j ω‖ ≤ M :=
  (integrable_and_bdd_consolidatedTerm hα ε₁ ε₂ hX_int hX_bdd (i + j) i j rfl).2
private lemma freqConv3_ct_swap₁₂ {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M)
    {i₁ j₁ i₂ j₂ i₃ j₃ : ℕ} (ω : ℝ) :
    freqConv3 (consolidatedTerm α ε₁ ε₂ X i₁ j₁) (consolidatedTerm α ε₁ ε₂ X i₂ j₂)
        (consolidatedTerm α ε₁ ε₂ X i₃ j₃) ω =
      freqConv3 (consolidatedTerm α ε₁ ε₂ X i₂ j₂) (consolidatedTerm α ε₁ ε₂ X i₁ j₁)
        (consolidatedTerm α ε₁ ε₂ X i₃ j₃) ω :=
  freqConv3_swap₁₂ (integrable_uncurry_freqConv3 (integrable_consolidatedTerm hα ε₁ ε₂ hX_int
    hX_bdd i₁ j₁) (integrable_consolidatedTerm hα ε₁ ε₂ hX_int hX_bdd i₂ j₂)
    (integrable_consolidatedTerm hα ε₁ ε₂ hX_int hX_bdd i₃ j₃)
    (bdd_consolidatedTerm hα ε₁ ε₂ hX_int hX_bdd i₃ j₃) ω)
private lemma freqConv3_ct_swap₁₃ {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M)
    {i₁ j₁ i₂ j₂ i₃ j₃ : ℕ} (ω : ℝ) :
    freqConv3 (consolidatedTerm α ε₁ ε₂ X i₁ j₁) (consolidatedTerm α ε₁ ε₂ X i₂ j₂)
        (consolidatedTerm α ε₁ ε₂ X i₃ j₃) ω =
      freqConv3 (consolidatedTerm α ε₁ ε₂ X i₃ j₃) (consolidatedTerm α ε₁ ε₂ X i₂ j₂)
        (consolidatedTerm α ε₁ ε₂ X i₁ j₁) ω := by
  rw [freqConv3_ct_swap₁₂ hα ε₁ ε₂ hX_int hX_bdd, freqConv3_swap₂₃,
    freqConv3_ct_swap₁₂ hα ε₁ ε₂ hX_int hX_bdd]
private lemma freqConv2_smul_right (c : ℂ) (Y₁ Y₂ : ℝ → ℂ) (ω : ℝ) :
    freqConv2 Y₁ (fun s ↦ c * Y₂ s) ω = c * freqConv2 Y₁ Y₂ ω := by
  rw [freqConv2_def, freqConv2_def, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
private lemma freqConv2_add_right (Y₁ Y₂ Y₃ : ℝ → ℂ) (ω : ℝ)
    (hi₂ : MeasureTheory.Integrable (fun s : ℝ ↦ Y₁ s * Y₂ (ω - s)))
    (hi₃ : MeasureTheory.Integrable (fun s : ℝ ↦ Y₁ s * Y₃ (ω - s))) :
    freqConv2 Y₁ (fun s ↦ Y₂ s + Y₃ s) ω = freqConv2 Y₁ Y₂ ω + freqConv2 Y₁ Y₃ ω := by
  rw [freqConv2_def, freqConv2_def, freqConv2_def, ← MeasureTheory.integral_add hi₂ hi₃]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
private lemma freqConv3_smul_third (c : ℂ) (Y₁ Y₂ Y₃ : ℝ → ℂ) (ω : ℝ) :
    freqConv3 Y₁ Y₂ (fun s ↦ c * Y₃ s) ω = c * freqConv3 Y₁ Y₂ Y₃ ω := by
  rw [freqConv3_eq_conv2, freqConv3_eq_conv2, show freqConv2 Y₂ (fun s ↦ c * Y₃ s) =
    fun u ↦ c * freqConv2 Y₂ Y₃ u from funext (freqConv2_smul_right c Y₂ Y₃), freqConv2_smul_right]
private lemma integrable_mul_sub {F G : ℝ → ℂ} (u : ℝ) (hF : MeasureTheory.Integrable F)
    (hG : MeasureTheory.Integrable G) (hbG : ∃ M : ℝ, ∀ s : ℝ, ‖G s‖ ≤ M) :
    MeasureTheory.Integrable (fun s : ℝ ↦ F s * G (u - s)) :=
  (hF.bdd_mul (hG.aestronglyMeasurable.comp_measurePreserving (mp_sub_left u))
    (Filter.Eventually.of_forall fun s ↦ hbG.choose_spec (u - s))).congr
    (Filter.Eventually.of_forall fun s ↦ by dsimp [Function.comp_apply]; ring)
private lemma freqConv3_add_third (Y₁ Y₂ Y₃ Y₄ : ℝ → ℂ) (ω : ℝ)
    (hi₃ : MeasureTheory.Integrable Y₃) (hb₃ : ∃ M, ∀ s, ‖Y₃ s‖ ≤ M)
    (hi₄ : MeasureTheory.Integrable Y₄) (hb₄ : ∃ M, ∀ s, ‖Y₄ s‖ ≤ M)
    (hi₁ : MeasureTheory.Integrable Y₁) (hi₂ : MeasureTheory.Integrable Y₂) :
    freqConv3 Y₁ Y₂ (fun s ↦ Y₃ s + Y₄ s) ω = freqConv3 Y₁ Y₂ Y₃ ω + freqConv3 Y₁ Y₂ Y₄ ω := by
  simp_rw [freqConv3_eq_conv2]
  rw [show freqConv2 Y₂ (fun s ↦ Y₃ s + Y₄ s) = fun u ↦ freqConv2 Y₂ Y₃ u + freqConv2 Y₂ Y₄ u from
    funext fun u ↦ freqConv2_add_right Y₂ Y₃ Y₄ u
      (integrable_mul_sub u hi₂ hi₃ hb₃) (integrable_mul_sub u hi₂ hi₄ hb₄)]
  exact freqConv2_add_right Y₁ (freqConv2 Y₂ Y₃) (freqConv2 Y₂ Y₄) ω
    (integrable_mul_sub ω hi₁ (integrable_freqConv2 hi₂ hi₃) (bdd_freqConv2 hi₂ hb₃))
    (integrable_mul_sub ω hi₁ (integrable_freqConv2 hi₂ hi₄) (bdd_freqConv2 hi₂ hb₄))
private lemma sum_attach_one {β : Type*} [AddCommMonoid β]
    (f : {x // x ∈ Finset.range (0 + 1)} → β) :
    (∑ x ∈ (Finset.range (0 + 1)).attach, f x) = f ⟨0, by decide⟩ := by
  rw [show (Finset.range (0 + 1)).attach = {⟨0, by decide⟩} by decide, Finset.sum_singleton]
private lemma sum_attach_two {β : Type*} [AddCommMonoid β]
    (f : {x // x ∈ Finset.range 2} → β) :
    (∑ x ∈ (Finset.range 2).attach, f x) = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
  rw [show (Finset.range 2).attach = {⟨0, by decide⟩, ⟨1, by decide⟩} by decide,
    Finset.sum_pair (by decide)]
private lemma sum_attach_three {β : Type*} [AddCommMonoid β]
    (f : {x // x ∈ Finset.range 3} → β) :
    (∑ x ∈ (Finset.range 3).attach, f x) =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [show (Finset.range 3).attach = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

theorem consolidatedTerm_zero_zero (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 0 0 ω = linearFRF α ω * X ω := by simp [consolidatedTerm_def]
theorem consolidatedTerm_one_zero (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 1 0 ω = -ε₁ * linearFRF α ω *
      freqConv2 (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 0 0) ω := by
  rw [consolidatedTerm_def]; simp only [Nat.one_ne_zero, false_and, ↓reduceDIte,
    Nat.zero_lt_succ, Nat.not_lt_zero, sum_attach_one, Nat.sub_self, add_zero]
theorem consolidatedTerm_zero_one (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 0 1 ω = -ε₂ * linearFRF α ω *
      freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 0 0) ω := by
  rw [consolidatedTerm_def]; simp only [Nat.one_ne_zero, and_false, ↓reduceDIte,
    Nat.not_lt_zero, Nat.zero_lt_succ, Nat.sub_zero, sum_attach_one, Nat.sub_self, zero_add]
theorem consolidatedTerm_two_zero (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 2 0 ω = -ε₁ * linearFRF α ω * (2 *
      freqConv2 (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 1 0) ω) := by
  rw [consolidatedTerm_def]; simp only [Nat.reduceEqDiff, false_and, ↓reduceDIte, Nat.zero_lt_succ,
    Nat.sub_zero, sum_attach_two, sum_attach_one, Nat.sub_self, Nat.not_lt_zero, add_zero]
  rw [freqConv2_comm (consolidatedTerm α ε₁ ε₂ X 1 0) (consolidatedTerm α ε₁ ε₂ X 0 0) ω]; ring
theorem consolidatedTerm_one_one {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 1 1 ω = -ε₁ * linearFRF α ω * (2 *
      freqConv2 (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 0 1) ω) +
      -ε₂ * linearFRF α ω * (3 * freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 1 0) ω) := by
  rw [consolidatedTerm_def]; set Y := consolidatedTerm α ε₁ ε₂ X
  simp only [Nat.one_ne_zero, and_self, ↓reduceDIte, Nat.zero_lt_succ, Nat.sub_self,
    Nat.reduceAdd, Nat.sub_zero, Nat.reduceSub, sum_attach_two, sum_attach_one]
  rw [freqConv2_comm (Y 0 1) (Y 0 0) ω, freqConv3_swap₂₃ (Y 0 0) (Y 1 0),
    freqConv3_ct_swap₁₃ hα ε₁ ε₂ hX_int hX_bdd (i₁ := 1) (j₁ := 0)]; ring
theorem consolidatedTerm_zero_two {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 0 2 ω = -ε₂ * linearFRF α ω * (3 *
      freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 0 1) ω) := by
  rw [consolidatedTerm_def]; set Y := consolidatedTerm α ε₁ ε₂ X
  simp only [Nat.reduceEqDiff, and_false, ↓reduceDIte, Nat.not_lt_zero, Nat.zero_lt_succ,
    Nat.sub_zero, sum_attach_two, sum_attach_one, Nat.sub_self, zero_add]
  rw [freqConv3_swap₂₃ (Y 0 0) (Y 0 1),
    freqConv3_ct_swap₁₃ hα ε₁ ε₂ hX_int hX_bdd (i₁ := 0) (j₁ := 1)]; ring
theorem consolidatedTerm_three_zero (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 3 0 ω = -ε₁ * linearFRF α ω * (2 *
      freqConv2 (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 2 0) ω +
      freqConv2 (consolidatedTerm α ε₁ ε₂ X 1 0) (consolidatedTerm α ε₁ ε₂ X 1 0) ω) := by
  rw [consolidatedTerm_def]; simp only [Nat.reduceEqDiff, false_and, ↓reduceDIte, Nat.zero_lt_succ,
    Nat.sub_zero, sum_attach_three, sum_attach_one, Nat.sub_self, Nat.not_lt_zero, add_zero]
  rw [freqConv2_comm (consolidatedTerm α ε₁ ε₂ X 2 0) (consolidatedTerm α ε₁ ε₂ X 0 0) ω]; ring
theorem consolidatedTerm_two_one {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 2 1 ω = -ε₁ * linearFRF α ω * (2 *
      freqConv2 (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 1 1) ω +
      2 * freqConv2 (consolidatedTerm α ε₁ ε₂ X 1 0) (consolidatedTerm α ε₁ ε₂ X 0 1) ω) +
      -ε₂ * linearFRF α ω * (3 * freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 2 0) ω +
      3 * freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 1 0) (consolidatedTerm α ε₁ ε₂ X 1 0) ω) := by
  rw [consolidatedTerm_def]; set Y := consolidatedTerm α ε₁ ε₂ X
  simp only [Nat.reduceEqDiff, false_and, ↓reduceDIte, Nat.zero_lt_succ, Nat.sub_zero,
    Nat.reduceAdd, Nat.reduceSub, sum_attach_three, sum_attach_two, sum_attach_one, Nat.sub_self]
  have s₁₂ := @freqConv3_ct_swap₁₂ α hα ε₁ ε₂ X hX_int hX_bdd
  have s₁₃ := @freqConv3_ct_swap₁₃ α hα ε₁ ε₂ X hX_int hX_bdd
  rw [freqConv2_comm (Y 1 1) (Y 0 0) ω, freqConv2_comm (Y 0 1) (Y 1 0) ω,
    freqConv3_swap₂₃ (Y 0 0) (Y 2 0), s₁₃ (i₁ := 2) (j₁ := 0),
    s₁₂ (i₁ := 1) (j₁ := 0) (i₂ := 0) (j₂ := 0),
    s₁₃ (i₁ := 1) (j₁ := 0) (i₃ := 0) (j₃ := 0)]; ring
theorem consolidatedTerm_one_two {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 1 2 ω = -ε₁ * linearFRF α ω * (2 *
      freqConv2 (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 0 2) ω +
      freqConv2 (consolidatedTerm α ε₁ ε₂ X 0 1) (consolidatedTerm α ε₁ ε₂ X 0 1) ω) +
      -ε₂ * linearFRF α ω * (6 * freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 1 0) (consolidatedTerm α ε₁ ε₂ X 0 1) ω +
      3 * freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 1 1) ω) := by
  rw [consolidatedTerm_def]; set Y := consolidatedTerm α ε₁ ε₂ X
  simp only [Nat.one_ne_zero, Nat.reduceEqDiff, and_false, ↓reduceDIte, Nat.zero_lt_succ,
    Nat.sub_self, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub, sum_attach_three, sum_attach_two,
    sum_attach_one]
  have s₁₂ := @freqConv3_ct_swap₁₂ α hα ε₁ ε₂ X hX_int hX_bdd
  have s₁₃ := @freqConv3_ct_swap₁₃ α hα ε₁ ε₂ X hX_int hX_bdd
  rw [freqConv2_comm (Y 0 2) (Y 0 0) ω, s₁₃ (i₁ := 1) (j₁ := 1) (i₂ := 0) (j₂ := 0),
    freqConv3_swap₂₃ (Y 0 0) (Y 1 1), s₁₃ (i₁ := 0) (j₁ := 1) (i₂ := 1) (j₂ := 0),
    s₁₂ (i₁ := 0) (j₁ := 1) (i₂ := 0) (j₂ := 0), s₁₂ (i₁ := 1) (j₁ := 0) (i₂ := 0) (j₂ := 0),
    s₁₃ (i₁ := 1) (j₁ := 0) (i₂ := 0) (j₂ := 1), freqConv3_swap₂₃ (Y 0 0) (Y 0 1)]; ring
theorem consolidatedTerm_zero_three {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X 0 3 ω = -ε₂ * linearFRF α ω * (3 *
      freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 0 2) ω +
      3 * freqConv3 (consolidatedTerm α ε₁ ε₂ X 0 0)
        (consolidatedTerm α ε₁ ε₂ X 0 1) (consolidatedTerm α ε₁ ε₂ X 0 1) ω) := by
  rw [consolidatedTerm_def]; set Y := consolidatedTerm α ε₁ ε₂ X
  simp only [Nat.reduceEqDiff, and_false, ↓reduceDIte, Nat.not_lt_zero, Nat.zero_lt_succ,
    Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub, sum_attach_three, sum_attach_two, sum_attach_one,
    Nat.sub_self, zero_add]
  have s₁₂ := @freqConv3_ct_swap₁₂ α hα ε₁ ε₂ X hX_int hX_bdd
  have s₁₃ := @freqConv3_ct_swap₁₃ α hα ε₁ ε₂ X hX_int hX_bdd
  rw [freqConv3_swap₂₃ (Y 0 0) (Y 0 2), s₁₃ (i₁ := 0) (j₁ := 2),
    s₁₂ (i₁ := 0) (j₁ := 1) (i₂ := 0) (j₂ := 0),
    s₁₃ (i₁ := 0) (j₁ := 1) (i₃ := 0) (j₃ := 0)]; ring
private lemma integral_mul3_eq_zero {f g h : ℝ → ℂ} (h0 : f = 0 ∨ g = 0 ∨ h = 0) :
    (∫ x : ℝ, f x * g x * h x) = 0 := by rcases h0 with rfl | rfl | rfl <;> simp
theorem consolidatedTerm_eq_zero_of_eps₁_zero (α : ℝ) (ε₂ : ℂ) (X : ℝ → ℂ) :
    ∀ (n i j : ℕ) (ω : ℝ), i + j = n → 0 < i → consolidatedTerm α 0 ε₂ X i j ω = 0
  | 0, _, _, _, _, hi => by omega
  | n + 1, 0, _, _, _, hi => by omega
  | n + 1, i' + 1, j, ω, hsum, _ => by
    rw [consolidatedTerm_def]; simp only [show ¬(i' + 1 = 0 ∧ j = 0) by omega, ↓reduceDIte,
      Nat.zero_lt_succ, neg_zero, zero_mul, zero_add]
    split_ifs with hj; swap; · rfl
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i₁ _ ↦ Finset.sum_eq_zero fun i₂ _ ↦
      Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun j₂ _ ↦ ?_)
    have := Finset.mem_range.mp i₁.2; have := Finset.mem_range.mp i₂.2
    have := Finset.mem_range.mp j₁.2; have := Finset.mem_range.mp j₂.2
    rw [freqConv3_def]; refine MeasureTheory.integral_eq_zero_of_ae
      (Filter.Eventually.of_forall fun ω₁ ↦ integral_mul3_eq_zero ?_)
    by_cases h1 : 0 < i₁.1
    · exact Or.inl (funext fun _ ↦
        consolidatedTerm_eq_zero_of_eps₁_zero α ε₂ X _ _ _ ω₁ rfl h1)
    · by_cases h2 : 0 < i₂.1
      · exact Or.inr (Or.inl (funext fun ω₂ ↦
          consolidatedTerm_eq_zero_of_eps₁_zero α ε₂ X _ _ _ ω₂ rfl h2))
      · exact Or.inr (Or.inr (funext fun ω₂ ↦ consolidatedTerm_eq_zero_of_eps₁_zero α ε₂ X
          _ _ _ (ω - ω₁ - ω₂) rfl (by omega : 0 < i' + 1 - i₁.1 - i₂.1)))
theorem consolidatedTerm_eq_zero_of_eps₂_zero (α : ℝ) (ε₁ : ℂ) (X : ℝ → ℂ) :
    ∀ (n i j : ℕ) (ω : ℝ), i + j = n → 0 < j → consolidatedTerm α ε₁ 0 X i j ω = 0
  | 0, _, _, _, _, hj => by omega
  | n + 1, i, 0, _, _, hj => by omega
  | n + 1, i, j' + 1, ω, hsum, _ => by
    rw [consolidatedTerm_def]; simp only [show ¬(i = 0 ∧ j' + 1 = 0) by omega, ↓reduceDIte,
      Nat.zero_lt_succ, neg_zero, zero_mul, add_zero]
    split_ifs with hi
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i₁ _ ↦
        Finset.sum_eq_zero fun j₁ _ ↦ ?_)
      have := Finset.mem_range.mp i₁.2; have := Finset.mem_range.mp j₁.2
      rw [freqConv2_def]; by_cases h1 : 0 < j₁.1
      · simp only [consolidatedTerm_eq_zero_of_eps₂_zero α ε₁ X (i₁.1 + j₁.1) _ _ _ rfl h1,
          zero_mul, MeasureTheory.integral_zero]
      · simp only [consolidatedTerm_eq_zero_of_eps₂_zero α ε₁ X
          (i - 1 - i₁.1 + (j' + 1 - j₁.1)) _ _ _ rfl (by omega : 0 < j' + 1 - j₁.1),
          mul_zero, MeasureTheory.integral_zero]
    · rfl
termination_by n => n
decreasing_by all_goals omega
/-- Non-vacuity witness: $X(\omega) = (1 + \omega^2)^{-1}$ with $\alpha = 1$. -/
theorem consolidatedTerm_nonvacuous_witness :
    let α : ℝ := 1; let X : ℝ → ℂ := fun ω : ℝ ↦ (((1 + ω ^ 2 : ℝ) : ℂ))⁻¹
    α ≠ 0 ∧ MeasureTheory.Integrable X ∧ ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M := by
  dsimp only; refine ⟨one_ne_zero, ?_, 1, fun ω ↦ ?_⟩
  · exact integrable_inv_one_add_sq.ofReal.congr
      (Filter.Eventually.of_forall fun ω ↦ by push_cast; rfl)
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ω])
/-- Algebraic equivalence between the frequency-domain asymmetric Duffing equation (Eq. 13
`\label{eq:fsaduff}`) and its recursive FRF integral form (Eq. 18 `\label{eq:sfsaduff}`). -/
theorem freqDomainDuffing_iff_sfsaduff (α : ℝ) (ε₁ ε₂ : ℂ) (X Y : ℝ → ℂ) (ω : ℝ)
    (h : 1 - ω ^ 2 ≠ 0 ∨ α * ω ≠ 0) :
    (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)) * Y ω +
        ε₁ * freqConv2 Y Y ω + ε₂ * freqConv3 Y Y Y ω = X ω ↔
      Y ω = linearFRF α ω * X ω - ε₁ * linearFRF α ω * freqConv2 Y Y ω -
        ε₂ * linearFRF α ω * freqConv3 Y Y Y ω := by
  have hmul := linearFRF_mul_denom h; constructor <;> intro heq
  · linear_combination linearFRF α ω * heq - Y ω * hmul
  · linear_combination (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)) * heq +
      (X ω - ε₁ * freqConv2 Y Y ω - ε₂ * freqConv3 Y Y Y ω) * hmul
/-- Damped specialization ($\alpha \ne 0$) of `freqDomainDuffing_iff_sfsaduff` for all $\omega$. -/
theorem freqDomainDuffing_iff_sfsaduff_of_ne_zero {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ)
    (X Y : ℝ → ℂ) (ω : ℝ) :
    (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)) * Y ω +
        ε₁ * freqConv2 Y Y ω + ε₂ * freqConv3 Y Y Y ω = X ω ↔
      Y ω = linearFRF α ω * X ω - ε₁ * linearFRF α ω * freqConv2 Y Y ω -
        ε₂ * linearFRF α ω * freqConv3 Y Y Y ω :=
  freqDomainDuffing_iff_sfsaduff α ε₁ ε₂ X Y ω
    (if hω : ω = 0 then Or.inl (by subst hω; norm_num) else Or.inr (mul_ne_zero hα hω))

private lemma norm_exp_I_mul (ω t : ℝ) : ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (ω * t)
private lemma integrable_fourier_mul {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F) (t : ℝ) :
    MeasureTheory.Integrable (fun ω : ℝ ↦ F ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
  hF.norm.mono' (hF.1.mul (by fun_prop))
    (Filter.Eventually.of_forall fun ω ↦ by rw [norm_mul, norm_exp_I_mul, mul_one])
private lemma hasDerivAt_fourier_mul {F : ℝ → ℂ} (hF : MeasureTheory.Integrable F)
    (hF' : MeasureTheory.Integrable (fun ω : ℝ ↦ (Complex.I * (ω : ℂ)) * F ω)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ ω : ℝ, F ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
      (∫ ω : ℝ, (Complex.I * (ω : ℂ)) * F ω * Complex.exp (Complex.I * (ω : ℂ) * (t₀ : ℂ))) t₀ := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (t ω : ℝ) ↦ F ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
    (F' := fun (t ω : ℝ) ↦ (Complex.I * (ω : ℂ)) * F ω *
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
    (bound := fun ω : ℝ ↦ ‖(Complex.I * (ω : ℂ)) * F ω‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ (integrable_fourier_mul hF t).1)
    (integrable_fourier_mul hF t₀) (integrable_fourier_mul hF' t₀).1
    (Filter.Eventually.of_forall fun ω t _ ↦ by rw [norm_mul, norm_exp_I_mul, mul_one])
    hF'.norm (Filter.Eventually.of_forall fun ω t _ ↦ ?_)).2
  exact ((Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (ω : ℂ))).cexp.const_mul
    (F ω)).congr_deriv (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]; ring)
private lemma fourier_freqConv2 {F₁ F₂ : ℝ → ℂ}
    (hF₁ : MeasureTheory.Integrable F₁) (hF₂ : MeasureTheory.Integrable F₂) (t : ℝ) :
    (∫ ω : ℝ, F₁ ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) *
        (∫ ω : ℝ, F₂ ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      ∫ ω : ℝ, freqConv2 F₁ F₂ ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  set E : ℝ → ℂ := fun ω ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  rw [← MeasureTheory.integral_prod_mul, MeasureTheory.integral_prod _
    ((integrable_fourier_mul hF₁ t).mul_prod (integrable_fourier_mul hF₂ t))]
  have hinner : ∀ ω₁ : ℝ, (∫ ω₂ : ℝ, F₁ ω₁ * E ω₁ * (F₂ ω₂ * E ω₂)) =
      ∫ ω : ℝ, F₁ ω₁ * F₂ (ω - ω₁) * E ω := fun ω₁ ↦ by
    have heq : (fun ω₂ : ℝ ↦ F₁ ω₁ * E ω₁ * (F₂ ω₂ * E ω₂)) =
        fun ω₂ : ℝ ↦ F₁ ω₁ * F₂ (ω₁ + ω₂ - ω₁) * E (ω₁ + ω₂) := by
      ext ω₂; have hexp : E ω₁ * E ω₂ = E (ω₁ + ω₂) := by
        simp only [E, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [add_sub_cancel_left]; linear_combination F₁ ω₁ * F₂ ω₂ * hexp
    rw [heq, MeasureTheory.integral_add_left_eq_self (fun ω : ℝ ↦ F₁ ω₁ * F₂ (ω - ω₁) * E ω) ω₁]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hinner)]
  have hm_swap : MeasureTheory.AEStronglyMeasurable (Function.uncurry fun ω₁ ω : ℝ ↦
      F₁ ω₁ * F₂ (ω - ω₁) * E ω) (MeasureTheory.volume.prod MeasureTheory.volume) :=
    ((hF₁.1.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_fst).mul
      (hF₂.1.comp_quasiMeasurePreserving (qmp_of_sections (f := fun p : ℝ × ℝ ↦ p.2 - p.1)
        (by fun_prop) (MeasureTheory.measurePreserving_sub_right _)))).mul (by fun_prop)
  have hswap : MeasureTheory.Integrable (Function.uncurry fun ω₁ ω : ℝ ↦
      F₁ ω₁ * F₂ (ω - ω₁) * E ω) (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine (MeasureTheory.integrable_prod_iff hm_swap).mpr
      ⟨Filter.Eventually.of_forall fun ω₁ ↦ ?_, ?_⟩
    · have h1 := ((MeasureTheory.measurePreserving_sub_right MeasureTheory.volume
        ω₁).integrable_comp_of_integrable hF₂).const_mul (F₁ ω₁)
      exact h1.norm.mono' (h1.1.mul (by fun_prop)) (Filter.Eventually.of_forall fun ω ↦ by
        dsimp [Function.uncurry]; rw [norm_mul, norm_exp_I_mul, mul_one])
    · simp_rw [Function.uncurry, E, norm_mul, norm_exp_I_mul, mul_one,
        MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ ‖F₂ u‖)]
      exact hF₁.norm.mul_const _
  exact (MeasureTheory.integral_integral_swap hswap).trans (MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun ω ↦ MeasureTheory.integral_mul_const _ _))

/-- Frequency-domain to time-domain ODE bridge (Eq. 13 `\label{eq:fsaduff}` → Eq. 12
`\label{eq:saduff}`): Fourier inversion yields $\ddot{y} + \alpha \dot{y} + y + \varepsilon_1 y^2
+ \varepsilon_2 y^3 = x$ on $\mathbb{R}$. -/
theorem fourier_asymmetricDuffing_ode (α : ℝ) (ε₁ ε₂ : ℂ) (X Y : ℝ → ℂ)
    (hY_meas : MeasureTheory.AEStronglyMeasurable Y)
    (hY_int : MeasureTheory.Integrable (fun ω : ℝ ↦ (1 + ‖ω‖ ^ 2) * ‖Y ω‖))
    (heq : ∀ ω : ℝ, (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)) * Y ω +
      ε₁ * freqConv2 Y Y ω + ε₂ * freqConv3 Y Y Y ω = X ω) :
    let y : ℝ → ℂ := fun t ↦ ∫ ω : ℝ, Y ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let y' : ℝ → ℂ := fun t ↦
      ∫ ω : ℝ, (Complex.I * (ω : ℂ)) * Y ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let y'' : ℝ → ℂ := fun t ↦
      ∫ ω : ℝ, (-(ω : ℂ) ^ 2) * Y ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let x : ℝ → ℂ := fun t ↦ ∫ ω : ℝ, X ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    (∀ t : ℝ, HasDerivAt y (y' t) t) ∧ (∀ t : ℝ, HasDerivAt y' (y'' t) t) ∧
      (∀ t : ℝ, y'' t + (α : ℂ) * y' t + y t + ε₁ * (y t) ^ 2 + ε₂ * (y t) ^ 3 = x t) := by
  dsimp only
  have hY₀ : MeasureTheory.Integrable Y := hY_int.mono' hY_meas
    (Filter.Eventually.of_forall fun ω ↦ by nlinarith [sq_nonneg ‖ω‖, norm_nonneg (Y ω)])
  have hY₁ : MeasureTheory.Integrable (fun ω : ℝ ↦ (Complex.I * (ω : ℂ)) * Y ω) :=
    hY_int.mono' ((by fun_prop : MeasureTheory.AEStronglyMeasurable fun ω : ℝ ↦
      Complex.I * (ω : ℂ)).mul hY_meas) (Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖ω‖ - 1)]) (norm_nonneg _))
  have hY₂ : MeasureTheory.Integrable (fun ω : ℝ ↦ (-(ω : ℂ) ^ 2) * Y ω) :=
    hY_int.mono' ((by fun_prop : MeasureTheory.AEStronglyMeasurable fun ω : ℝ ↦
      -(ω : ℂ) ^ 2).mul hY_meas) (Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real]; nlinarith [norm_nonneg (Y ω)])
  have hY₂' : MeasureTheory.Integrable
      (fun ω : ℝ ↦ (Complex.I * (ω : ℂ)) * ((Complex.I * (ω : ℂ)) * Y ω)) := hY₂.congr
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [show -(ω : ℂ) ^ 2 =
      Complex.I ^ 2 * (ω : ℂ) ^ 2 by rw [Complex.I_sq]; ring]; ring)
  refine ⟨fun t ↦ hasDerivAt_fourier_mul hY₀ hY₁ t, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine (hasDerivAt_fourier_mul hY₁ hY₂' t).congr_deriv
      (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
    dsimp only; rw [show Complex.I * (ω : ℂ) * (Complex.I * (ω : ℂ) * Y ω) =
      Complex.I ^ 2 * (ω : ℂ) ^ 2 * Y ω by ring, Complex.I_sq]; ring
  · set E : ℝ → ℂ := fun ω ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    have hfc2_int := integrable_freqConv2 hY₀ hY₀
    have hfc3_eq := funext (freqConv3_eq_conv2 Y Y Y)
    have hfc3_int := hfc3_eq ▸ integrable_freqConv2 hY₀ hfc2_int
    have hy2 : (∫ ω : ℝ, Y ω * E ω) ^ 2 = ∫ ω : ℝ, freqConv2 Y Y ω * E ω := by
      rw [sq, fourier_freqConv2 hY₀ hY₀ t]
    have hy3 : (∫ ω : ℝ, Y ω * E ω) ^ 3 = ∫ ω : ℝ, freqConv3 Y Y Y ω * E ω := by
      rw [pow_succ', hy2, fourier_freqConv2 hY₀ hfc2_int t, hfc3_eq]
    have hi0 := integrable_fourier_mul hY₀ t; have hi2 := integrable_fourier_mul hY₂ t
    have hi1 := (integrable_fourier_mul hY₁ t).const_mul (α : ℂ)
    have hic2 := (integrable_fourier_mul hfc2_int t).const_mul ε₁
    have hic3 := (integrable_fourier_mul hfc3_int t).const_mul ε₂
    have hi012 : MeasureTheory.Integrable (fun ω : ℝ ↦
        -(ω : ℂ) ^ 2 * Y ω * E ω + (α : ℂ) * (Complex.I * (ω : ℂ) * Y ω * E ω)) := hi2.add hi1
    have hi0120 : MeasureTheory.Integrable (fun ω : ℝ ↦
        (-(ω : ℂ) ^ 2 * Y ω * E ω + (α : ℂ) * (Complex.I * (ω : ℂ) * Y ω * E ω)) +
          Y ω * E ω) := hi012.add hi0
    have hi0120c2 : MeasureTheory.Integrable (fun ω : ℝ ↦
        ((-(ω : ℂ) ^ 2 * Y ω * E ω + (α : ℂ) * (Complex.I * (ω : ℂ) * Y ω * E ω)) +
          Y ω * E ω) + ε₁ * (freqConv2 Y Y ω * E ω)) := hi0120.add hic2
    rw [hy2, hy3]; dsimp only [E] at hi012 hi0120 hi0120c2 ⊢
    simp_rw [← MeasureTheory.integral_const_mul]
    rw [← MeasureTheory.integral_add hi2 hi1, ← MeasureTheory.integral_add hi012 hi0,
      ← MeasureTheory.integral_add hi0120 hic2, ← MeasureTheory.integral_add hi0120c2 hic3]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [← heq ω]; push_cast; ring)

/-- Non-vacuity witness for `fourier_asymmetricDuffing_ode`: $Y(\omega) = (1 + \omega^2)^{-2}$
is nonzero, measurable, and satisfies $(1 + \|\omega\|^2)\|Y(\omega)\| \in L^1(\mathbb{R})$,
jointly fulfilling all hypotheses and time-domain ODE conclusions with $\alpha = \varepsilon_1 =
\varepsilon_2 = 1$. -/
theorem fourier_asymmetricDuffing_ode_witness :
    let α : ℝ := 1; let ε₁ : ℂ := 1; let ε₂ : ℂ := 1
    let Y : ℝ → ℂ := fun ω : ℝ ↦ (((1 + ω ^ 2) ^ 2 : ℝ) : ℂ)⁻¹
    let X : ℝ → ℂ := fun ω : ℝ ↦
      (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)) * Y ω +
        ε₁ * freqConv2 Y Y ω + ε₂ * freqConv3 Y Y Y ω
    let y : ℝ → ℂ := fun t ↦ ∫ ω : ℝ, Y ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let y' : ℝ → ℂ := fun t ↦
      ∫ ω : ℝ, (Complex.I * (ω : ℂ)) * Y ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let y'' : ℝ → ℂ := fun t ↦
      ∫ ω : ℝ, (-(ω : ℂ) ^ 2) * Y ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    let x : ℝ → ℂ := fun t ↦ ∫ ω : ℝ, X ω * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    Y 0 ≠ 0 ∧ MeasureTheory.AEStronglyMeasurable Y ∧
      MeasureTheory.Integrable (fun ω : ℝ ↦ (1 + ‖ω‖ ^ 2) * ‖Y ω‖) ∧
      (∀ ω : ℝ, (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * ((α * ω : ℝ) : ℂ)) * Y ω +
        ε₁ * freqConv2 Y Y ω + ε₂ * freqConv3 Y Y Y ω = X ω) ∧
      (∀ t : ℝ, HasDerivAt y (y' t) t) ∧ (∀ t : ℝ, HasDerivAt y' (y'' t) t) ∧
      (∀ t : ℝ, y'' t + (α : ℂ) * y' t + y t + ε₁ * (y t) ^ 2 + ε₂ * (y t) ^ 3 = x t) := by
  dsimp only
  set Y : ℝ → ℂ := fun ω : ℝ ↦ (((1 + ω ^ 2) ^ 2 : ℝ) : ℂ)⁻¹
  set X : ℝ → ℂ := fun ω : ℝ ↦
    (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * (((1 : ℝ) * ω : ℝ) : ℂ)) * Y ω +
      (1 : ℂ) * freqConv2 Y Y ω + (1 : ℂ) * freqConv3 Y Y Y ω
  have hY₀ : Y 0 ≠ 0 := by norm_num [Y]
  have hY_cont : Continuous Y := by
    refine Continuous.inv₀ (by fun_prop) fun ω ↦ ?_
    exact_mod_cast (by positivity : (0 : ℝ) < (1 + ω ^ 2) ^ 2).ne'
  have hY_meas : MeasureTheory.AEStronglyMeasurable Y := hY_cont.aestronglyMeasurable
  have hY_int : MeasureTheory.Integrable (fun ω : ℝ ↦ (1 + ‖ω‖ ^ 2) * ‖Y ω‖) := by
    refine integrable_inv_one_add_sq.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Y]
    rw [Real.norm_eq_abs, sq_abs, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      sq (1 + ω ^ 2), mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have heq : ∀ ω : ℝ, (((1 - ω ^ 2 : ℝ) : ℂ) + Complex.I * (((1 : ℝ) * ω : ℝ) : ℂ)) * Y ω +
      (1 : ℂ) * freqConv2 Y Y ω + (1 : ℂ) * freqConv3 Y Y Y ω = X ω := fun _ ↦ rfl
  exact ⟨hY₀, hY_meas, hY_int, heq, fourier_asymmetricDuffing_ode 1 1 1 X Y hY_meas hY_int heq⟩
private lemma freqConv2_const_mul_lr (c₁ c₂ : ℂ) (f g : ℝ → ℂ) (ω : ℝ) :
    freqConv2 (fun s ↦ c₁ * f s) (fun s ↦ c₂ * g s) ω = (c₁ * c₂) * freqConv2 f g ω := by
  rw [freqConv2_def, freqConv2_def, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
private lemma freqConv3_const_mul_triple (c₁ c₂ c₃ : ℂ) (f g h : ℝ → ℂ) (ω : ℝ) :
    freqConv3 (fun s ↦ c₁ * f s) (fun s ↦ c₂ * g s) (fun s ↦ c₃ * h s) ω =
      (c₁ * c₂ * c₃) * freqConv3 f g h ω := by
  rw [freqConv3_eq_conv2, freqConv3_eq_conv2, show freqConv2 (fun s ↦ c₂ * g s)
    (fun s ↦ c₃ * h s) = fun u ↦ (c₂ * c₃) * freqConv2 g h u from
      funext (freqConv2_const_mul_lr c₂ c₃ g h), freqConv2_const_mul_lr]; ring

/-- Homogeneity of the consolidated perturbation terms $Y_{ij}(\omega)$ in $(\varepsilon_1,
\varepsilon_2)$: $Y_{ij}(\omega; \varepsilon_1, \varepsilon_2) = \varepsilon_1^i \varepsilon_2^j
Y_{ij}(\omega; 1, 1)$ (explaining Eq. 20 vs Eq. 21). -/
theorem consolidatedTerm_homog (α : ℝ) (ε₁ ε₂ : ℂ) (X : ℝ → ℂ) (i j : ℕ) (ω : ℝ) :
    consolidatedTerm α ε₁ ε₂ X i j ω =
      ε₁ ^ i * ε₂ ^ j * consolidatedTerm α 1 1 X i j ω := by
  let U := consolidatedTerm α 1 1 X; let V := consolidatedTerm α ε₁ ε₂ X
  suffices h : ∀ (n p q : ℕ) (s : ℝ), p + q = n → V p q s = ε₁ ^ p * ε₂ ^ q * U p q s from
    h (i + j) i j ω rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q s hsum; by_cases h0 : p = 0 ∧ q = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp [U, V, consolidatedTerm_zero_zero]
    · have ih' : ∀ p' q' : ℕ, p' + q' < n → V p' q' = fun u ↦ (ε₁ ^ p' * ε₂ ^ q') * U p' q' u :=
        fun p' q' hlt ↦ funext fun u ↦ ih _ hlt p' q' u rfl
      dsimp only [U, V] at ih' ⊢; rw [consolidatedTerm_def, consolidatedTerm_def]
      simp only [h0, ↓reduceDIte, mul_add]; congr 1
      · by_cases hp : 0 < p; swap; · simp only [hp, ↓reduceDIte, mul_zero]
        obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
        simp only [hp, ↓reduceDIte, Nat.succ_sub_one]
        have hterm : ∀ p₁ ∈ (Finset.range (p' + 1)).attach, ∀ q₁ ∈ (Finset.range (q + 1)).attach,
            freqConv2 (V p₁.1 q₁.1) (V (p' - p₁.1) (q - q₁.1)) s =
              (ε₁ ^ p' * ε₂ ^ q) * freqConv2 (U p₁.1 q₁.1) (U (p' - p₁.1) (q - q₁.1)) s := by
          intro p₁ _ q₁ _; dsimp only [U, V]
          have := Finset.mem_range.mp p₁.2; have := Finset.mem_range.mp q₁.2
          rw [ih' _ _ (by omega), ih' _ _ (by omega), freqConv2_const_mul_lr]; congr 1
          rw [mul_mul_mul_comm, ← pow_add, ← pow_add, show p₁.1 + (p' - p₁.1) = p' by omega,
            show q₁.1 + (q - q₁.1) = q by omega]
        rw [Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl (hterm p₁ hp₁)]
        simp_rw [← Finset.mul_sum]; rw [pow_succ]; ring
      · by_cases hq : 0 < q; swap; · simp only [hq, ↓reduceDIte, mul_zero]
        obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
        simp only [hq, ↓reduceDIte, Nat.succ_sub_one]
        have hterm : ∀ p₁ ∈ (Finset.range (p + 1)).attach,
            ∀ p₂ ∈ (Finset.range (p + 1 - p₁.1)).attach,
            ∀ q₁ ∈ (Finset.range (q' + 1)).attach,
            ∀ q₂ ∈ (Finset.range (q' + 1 - q₁.1)).attach,
            freqConv3 (V p₁.1 q₁.1) (V p₂.1 q₂.1) (V (p - p₁.1 - p₂.1) (q' - q₁.1 - q₂.1)) s =
              (ε₁ ^ p * ε₂ ^ q') * freqConv3 (U p₁.1 q₁.1) (U p₂.1 q₂.1)
                (U (p - p₁.1 - p₂.1) (q' - q₁.1 - q₂.1)) s := by
          intro p₁ _ p₂ _ q₁ _ q₂ _; dsimp only [U, V]
          have := Finset.mem_range.mp p₁.2; have := Finset.mem_range.mp p₂.2
          have := Finset.mem_range.mp q₁.2; have := Finset.mem_range.mp q₂.2
          rw [ih' _ _ (by omega), ih' _ _ (by omega), ih' _ _ (by omega),
            freqConv3_const_mul_triple]; congr 1
          calc ε₁ ^ p₁.1 * ε₂ ^ q₁.1 * (ε₁ ^ p₂.1 * ε₂ ^ q₂.1) *
                (ε₁ ^ (p - p₁.1 - p₂.1) * ε₂ ^ (q' - q₁.1 - q₂.1))
              = (ε₁ ^ p₁.1 * ε₁ ^ p₂.1 * ε₁ ^ (p - p₁.1 - p₂.1)) *
                  (ε₂ ^ q₁.1 * ε₂ ^ q₂.1 * ε₂ ^ (q' - q₁.1 - q₂.1)) := by ring
            _ = ε₁ ^ (p₁.1 + p₂.1 + (p - p₁.1 - p₂.1)) *
                  ε₂ ^ (q₁.1 + q₂.1 + (q' - q₁.1 - q₂.1)) := by simp only [← pow_add]
            _ = ε₁ ^ p * ε₂ ^ q' := by
              rw [show p₁.1 + p₂.1 + (p - p₁.1 - p₂.1) = p by omega,
                show q₁.1 + q₂.1 + (q' - q₁.1 - q₂.1) = q' by omega]
        rw [Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦
          Finset.sum_congr rfl fun q₁ hq₁ ↦ Finset.sum_congr rfl (hterm p₁ hp₁ p₂ hp₂ q₁ hq₁)]
        simp_rw [← Finset.mul_sum]; rw [pow_succ]; ring

private lemma freqConv2_sum_right {ι : Type*} (s : Finset ι) (F : ℝ → ℂ) (G : ι → ℝ → ℂ)
    (ω : ℝ) (hF : MeasureTheory.Integrable F)
    (hG : ∀ x ∈ s, MeasureTheory.Integrable (G x) ∧ ∃ M : ℝ, ∀ u : ℝ, ‖G x u‖ ≤ M) :
    freqConv2 F (fun u ↦ ∑ x ∈ s, G x u) ω = ∑ x ∈ s, freqConv2 F (G x) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [freqConv2_def]
  | @insert a s ha ih =>
    have ha' := hG a (Finset.mem_insert_self a s)
    have hs' := fun x hx ↦ hG x (Finset.mem_insert_of_mem hx)
    have hsum := integrable_and_bdd_sum s G hs'
    rw [show (fun u : ℝ ↦ ∑ x ∈ insert a s, G x u) = fun u ↦ G a u + ∑ x ∈ s, G x u from
      funext fun u ↦ Finset.sum_insert ha, freqConv2_add_right F (G a) _ ω
        (integrable_mul_sub ω hF ha'.1 ha'.2) (integrable_mul_sub ω hF hsum.1 hsum.2),
      ih hs', Finset.sum_insert ha]
private lemma freqConv2_sum_left {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ) (G : ℝ → ℂ)
    (ω : ℝ) (hG : MeasureTheory.Integrable G)
    (hF : ∀ x ∈ s, MeasureTheory.Integrable (F x) ∧ ∃ M : ℝ, ∀ u : ℝ, ‖F x u‖ ≤ M) :
    freqConv2 (fun u ↦ ∑ x ∈ s, F x u) G ω = ∑ x ∈ s, freqConv2 (F x) G ω := by
  rw [freqConv2_comm, freqConv2_sum_right s G F ω hG hF]
  exact Finset.sum_congr rfl fun x _ ↦ freqConv2_comm G (F x) ω
private lemma freqConv3_sum_third {ι : Type*} (s : Finset ι) (F G : ℝ → ℂ) (H : ι → ℝ → ℂ)
    (ω : ℝ) (hF : MeasureTheory.Integrable F) (hG : MeasureTheory.Integrable G)
    (hH : ∀ x ∈ s, MeasureTheory.Integrable (H x) ∧ ∃ M : ℝ, ∀ u : ℝ, ‖H x u‖ ≤ M) :
    freqConv3 F G (fun u ↦ ∑ x ∈ s, H x u) ω = ∑ x ∈ s, freqConv3 F G (H x) ω := by
  simp_rw [freqConv3_eq_conv2]
  rw [show freqConv2 G (fun u ↦ ∑ x ∈ s, H x u) = fun u ↦ ∑ x ∈ s, freqConv2 G (H x) u from
    funext (freqConv2_sum_right s G H · hG hH)]
  exact freqConv2_sum_right s F (fun x u ↦ freqConv2 G (H x) u) ω hF fun x hx ↦
    ⟨integrable_freqConv2 hG (hH x hx).1, bdd_freqConv2 hG (hH x hx).2⟩
private lemma freqConv3_sum_second {ι : Type*} (s : Finset ι) (F : ℝ → ℂ) (G : ι → ℝ → ℂ)
    (H : ℝ → ℂ) (ω : ℝ) (hF : MeasureTheory.Integrable F) (hH : MeasureTheory.Integrable H)
    (hG : ∀ x ∈ s, MeasureTheory.Integrable (G x) ∧ ∃ M : ℝ, ∀ u : ℝ, ‖G x u‖ ≤ M) :
    freqConv3 F (fun u ↦ ∑ x ∈ s, G x u) H ω = ∑ x ∈ s, freqConv3 F (G x) H ω := by
  rw [freqConv3_swap₂₃, freqConv3_sum_third s F H G ω hF hH hG]
  exact Finset.sum_congr rfl fun x _ ↦ freqConv3_swap₂₃ F H (G x) ω
private lemma freqConv3_sum_first {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ) (G H : ℝ → ℂ)
    (ω : ℝ) (hG : MeasureTheory.Integrable G) (hH : MeasureTheory.Integrable H)
    (hbH : ∃ M : ℝ, ∀ u : ℝ, ‖H u‖ ≤ M)
    (hF : ∀ x ∈ s, MeasureTheory.Integrable (F x) ∧ ∃ M : ℝ, ∀ u : ℝ, ‖F x u‖ ≤ M) :
    freqConv3 (fun u ↦ ∑ x ∈ s, F x u) G H ω = ∑ x ∈ s, freqConv3 (F x) G H ω := by
  have hsum := integrable_and_bdd_sum s F hF
  rw [freqConv3_swap₁₂ (integrable_uncurry_freqConv3 hsum.1 hG hH hbH ω), freqConv3_swap₂₃,
    freqConv3_sum_third s G H F ω hG hH hF]
  exact Finset.sum_congr rfl fun x hx ↦ ((freqConv3_swap₁₂ (integrable_uncurry_freqConv3
    (hF x hx).1 hG hH hbH ω)).trans (freqConv3_swap₂₃ _ _ _ ω)).symm
private def idxSet (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun pq ↦ pq.1 + pq.2 ≤ N
private lemma sum_idxSet_ite_le {N a b : ℕ} (hab : a + b ≤ N) (f : ℕ × ℕ → ℂ) :
    (∑ q ∈ idxSet N, if q.1 ≤ a ∧ q.2 ≤ b then f q else 0) =
      ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1), f (x, y) := by
  rw [← Finset.sum_filter, show (idxSet N).filter (fun q : ℕ × ℕ ↦ q.1 ≤ a ∧ q.2 ≤ b) =
    Finset.range (a + 1) ×ˢ Finset.range (b + 1) by ext ⟨x, y⟩; simp [idxSet]; omega,
    Finset.sum_product]
private lemma sum_idxSet_ite_add_eq {N c d a b : ℕ} (hab : a + b ≤ N) (f : ℕ × ℕ → ℂ) :
    (∑ q ∈ idxSet N, if c + q.1 = a ∧ d + q.2 = b then f q else 0) =
      if c ≤ a ∧ d ≤ b then f (a - c, b - d) else 0 := by
  by_cases hcd : c ≤ a ∧ d ≤ b
  · simp only [hcd]
    refine (Finset.sum_eq_single (a - c, b - d) (fun q _ hne ↦ ?_) (fun hnot ↦ absurd
      (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩) hnot)).trans ?_
    · have h : ¬(c + q.1 = a ∧ d + q.2 = b) := fun h ↦ hne (Prod.ext (by omega) (by omega))
      simp only [h, ↓reduceIte]
    · simp only [show c + (a - c) = a ∧ d + (b - d) = b by omega]
  · simp only [hcd, ↓reduceIte]
    exact Finset.sum_eq_zero fun q _ ↦ by
      simp only [show ¬(c + q.1 = a ∧ d + q.2 = b) by omega, ↓reduceIte]
private noncomputable def monoIdx (p q : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 q
private lemma eval_monoIdx (p q : ℕ) (c e₁ e₂ : ℂ) :
    MvPolynomial.eval ![e₁, e₂] (MvPolynomial.monomial (monoIdx p q) c) = c * e₁ ^ p * e₂ ^ q := by
  simp [monoIdx, MvPolynomial.eval_monomial, Finsupp.prod_add_index', pow_add]; ring
private lemma coeff_monoIdx (p q p' q' : ℕ) (c : ℂ) :
    (MvPolynomial.monomial (monoIdx p q) c).coeff (monoIdx p' q') =
      if p = p' ∧ q = q' then c else 0 := by
  simp only [MvPolynomial.coeff_monomial, show monoIdx p q = monoIdx p' q' ↔ p = p' ∧ q = q' from
    ⟨fun h ↦ ⟨by simpa [monoIdx] using DFunLike.congr_fun h 0,
      by simpa [monoIdx] using DFunLike.congr_fun h 1⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩]
private noncomputable def mvPolyQuad (N : ℕ) (G : (ℕ × ℕ) → (ℕ × ℕ) → ℂ) :
    MvPolynomial (Fin 2) ℂ := ∑ p ∈ idxSet N, ∑ q ∈ idxSet N,
  MvPolynomial.monomial (monoIdx (p.1 + q.1 + 1) (p.2 + q.2)) (G p q)
private lemma mvPolyQuad_eval (N : ℕ) (G : (ℕ × ℕ) → (ℕ × ℕ) → ℂ) (e₁ e₂ : ℂ) :
    MvPolynomial.eval ![e₁, e₂] (mvPolyQuad N G) = e₁ * ∑ p ∈ idxSet N, ∑ q ∈ idxSet N,
      (e₁ ^ p.1 * e₂ ^ p.2) * (e₁ ^ q.1 * e₂ ^ q.2) * G p q := by
  simp only [mvPolyQuad, map_sum, eval_monoIdx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [pow_add, pow_add, pow_one]; ring
private lemma mvPolyQuad_coeff {N i j : ℕ} (hhi : i + j ≤ N + 1) (G : (ℕ × ℕ) → (ℕ × ℕ) → ℂ) :
    (mvPolyQuad N G).coeff (monoIdx i j) =
      if _hi : 0 < i then ∑ x ∈ (Finset.range i).attach, ∑ y ∈ (Finset.range (j + 1)).attach,
        G (x.1, y.1) (i - 1 - x.1, j - y.1) else 0 := by
  have hmap : ∀ Q : MvPolynomial (Fin 2) ℂ, Q.coeff (monoIdx i j) =
      MvPolynomial.coeffAddMonoidHom (monoIdx i j) Q := fun _ ↦ rfl
  rw [mvPolyQuad, hmap, map_sum]; simp_rw [map_sum, ← hmap, coeff_monoIdx]
  split_ifs with hi; swap
  · exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp only [show ¬(p.1 + q.1 + 1 = i ∧ p.2 + q.2 = j) by omega, ↓reduceIte]
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'; simp only [Nat.succ_sub_one]
  simp_rw [show ∀ a b : ℕ, (a + b + 1 = i' + 1) ↔ (a + b = i') from fun _ _ ↦ by omega,
    sum_idxSet_ite_add_eq (N := N) (a := i') (b := j) (by omega) _,
    sum_idxSet_ite_le (N := N) (a := i') (b := j) (by omega) _,
    ← Finset.sum_attach (Finset.range (j + 1)), ← Finset.sum_attach (Finset.range (i' + 1))]
private noncomputable def mvPolyCubic (N : ℕ) (G : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → ℂ) :
    MvPolynomial (Fin 2) ℂ := ∑ p ∈ idxSet N, ∑ q ∈ idxSet N, ∑ r ∈ idxSet N,
  MvPolynomial.monomial (monoIdx (p.1 + q.1 + r.1) (p.2 + q.2 + r.2 + 1)) (G p q r)
private lemma mvPolyCubic_eval (N : ℕ) (G : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → ℂ) (e₁ e₂ : ℂ) :
    MvPolynomial.eval ![e₁, e₂] (mvPolyCubic N G) =
      e₂ * ∑ p ∈ idxSet N, ∑ q ∈ idxSet N, ∑ r ∈ idxSet N,
        (e₁ ^ p.1 * e₂ ^ p.2) * (e₁ ^ q.1 * e₂ ^ q.2) * (e₁ ^ r.1 * e₂ ^ r.2) * G p q r := by
  simp only [mvPolyCubic, map_sum, eval_monoIdx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun r _ ↦ by rw [pow_add, pow_add, pow_add, pow_add, pow_one]; ring
private lemma mvPolyCubic_coeff {N i j : ℕ} (hhi : i + j ≤ N + 1)
    (G : (ℕ × ℕ) → (ℕ × ℕ) → (ℕ × ℕ) → ℂ) :
    (mvPolyCubic N G).coeff (monoIdx i j) =
      if _hj : 0 < j then
        ∑ i₁ ∈ (Finset.range (i + 1)).attach, ∑ i₂ ∈ (Finset.range (i + 1 - i₁.1)).attach,
          ∑ j₁ ∈ (Finset.range j).attach, ∑ j₂ ∈ (Finset.range (j - j₁.1)).attach,
            G (i₁.1, j₁.1) (i₂.1, j₂.1) (i - i₁.1 - i₂.1, j - 1 - j₁.1 - j₂.1) else 0 := by
  have hmap : ∀ Q : MvPolynomial (Fin 2) ℂ, Q.coeff (monoIdx i j) =
      MvPolynomial.coeffAddMonoidHom (monoIdx i j) Q := fun _ ↦ rfl
  rw [mvPolyCubic, hmap, map_sum]; simp_rw [map_sum, ← hmap, coeff_monoIdx]
  split_ifs with hj; swap
  · exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦
      Finset.sum_eq_zero fun r _ ↦ by
        simp only [show ¬(p.1 + q.1 + r.1 = i ∧ p.2 + q.2 + r.2 + 1 = j) by omega, ↓reduceIte]
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'; simp only [Nat.succ_sub_one]
  simp_rw [show ∀ a b : ℕ, (a + b + 1 = j' + 1) ↔ (a + b = j') from fun _ _ ↦ by omega,
    sum_idxSet_ite_add_eq (N := N) (a := i) (b := j') (by omega) _]
  have hinner : ∀ p ∈ idxSet N, (∑ q ∈ idxSet N, if p.1 + q.1 ≤ i ∧ p.2 + q.2 ≤ j' then
        G p q (i - (p.1 + q.1), j' - (p.2 + q.2)) else 0) = if p.1 ≤ i ∧ p.2 ≤ j' then
        ∑ i₂ ∈ Finset.range (i - p.1 + 1), ∑ j₂ ∈ Finset.range (j' - p.2 + 1),
          G p (i₂, j₂) (i - (p.1 + i₂), j' - (p.2 + j₂)) else 0 := fun p _ ↦ by
    by_cases hp : p.1 ≤ i ∧ p.2 ≤ j'
    · simp only [hp]
      refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
        (sum_idxSet_ite_le (N := N) (a := i - p.1) (b := j' - p.2) (by omega)
          fun q ↦ G p q (i - (p.1 + q.1), j' - (p.2 + q.2)))
      simp only [show (p.1 + q.1 ≤ i ∧ p.2 + q.2 ≤ j') ↔
        (q.1 ≤ i - p.1 ∧ q.2 ≤ j' - p.2) by omega]
    · simp only [hp, ↓reduceIte]
      exact Finset.sum_eq_zero fun q _ ↦ by
        simp only [show ¬(p.1 + q.1 ≤ i ∧ p.2 + q.2 ≤ j') by omega, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, sum_idxSet_ite_le (N := N) (a := i) (b := j') (by omega) _]
  rw [← Finset.sum_attach (Finset.range (i + 1))]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; have := Finset.mem_range.mp i₁.2
  simp_rw [show i - i₁.1 + 1 = i + 1 - i₁.1 by omega]
  rw [Finset.sum_comm (s := Finset.range (j' + 1)) (t := Finset.range (i + 1 - i₁.1)),
    ← Finset.sum_attach (Finset.range (i + 1 - i₁.1))]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_; rw [← Finset.sum_attach (Finset.range (j' + 1))]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_; have := Finset.mem_range.mp j₁.2
  simp_rw [show j' - j₁.1 + 1 = j' + 1 - j₁.1 by omega]
  rw [← Finset.sum_attach (Finset.range (j' + 1 - j₁.1))]
  exact Finset.sum_congr rfl fun j₂ _ ↦ by rw [Nat.sub_add_eq, Nat.sub_add_eq]

/-- Perturbation balance of Eq. (18) (`\label{eq:sfsaduff}`) against Eqs. (19–21): for $1 \le
i + j \le N + 1$, the unique bivariate polynomial for the truncated RHS has $\varepsilon_1^i
\varepsilon_2^j$ coefficient `consolidatedTerm α 1 1 X i j ω`. -/
theorem consolidatedTerm_perturbation_balance {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ)
    {X : ℝ → ℂ} (hX_int : MeasureTheory.Integrable X)
    (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M)
    (N i j : ℕ) (hlo : 1 ≤ i + j) (hhi : i + j ≤ N + 1) (ω : ℝ) :
    let S := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun pq ↦ pq.1 + pq.2 ≤ N
    let Y_N : ℂ → ℂ → ℝ → ℂ :=
      fun e₁ e₂ s ↦ ∑ pq ∈ S, consolidatedTerm α e₁ e₂ X pq.1 pq.2 s
    ∃! P : MvPolynomial (Fin 2) ℂ,
      (∀ e₁ e₂ : ℂ, MvPolynomial.eval ![e₁, e₂] P =
        linearFRF α ω * X ω -
          e₁ * linearFRF α ω * freqConv2 (Y_N e₁ e₂) (Y_N e₁ e₂) ω -
          e₂ * linearFRF α ω * freqConv3 (Y_N e₁ e₂) (Y_N e₁ e₂) (Y_N e₁ e₂) ω) ∧
      P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) = consolidatedTerm α 1 1 X i j ω ∧
      ε₁ ^ i * ε₂ ^ j * P.coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
        consolidatedTerm α ε₁ ε₂ X i j ω := by
  dsimp only
  set Y_N : ℂ → ℂ → ℝ → ℂ :=
    fun e₁ e₂ s ↦ ∑ pq ∈ idxSet N, consolidatedTerm α e₁ e₂ X pq.1 pq.2 s
  rw [show Finsupp.single 0 i + Finsupp.single 1 j = monoIdx i j from rfl]
  set U := consolidatedTerm α 1 1 X
  let P : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.monomial (monoIdx 0 0) (linearFRF α ω * X ω) +
      mvPolyQuad N (fun p q ↦ -linearFRF α ω * freqConv2 (U p.1 p.2) (U q.1 q.2) ω) +
      mvPolyCubic N (fun p q r ↦
        -linearFRF α ω * freqConv3 (U p.1 p.2) (U q.1 q.2) (U r.1 r.2) ω)
  have hint := fun p q ↦ integrable_consolidatedTerm hα 1 1 hX_int hX_bdd p q
  have hbdd := fun p q ↦ bdd_consolidatedTerm hα 1 1 hX_int hX_bdd p q
  have heval : ∀ e₁ e₂ : ℂ, MvPolynomial.eval ![e₁, e₂] P =
      linearFRF α ω * X ω -
        e₁ * linearFRF α ω * freqConv2 (Y_N e₁ e₂) (Y_N e₁ e₂) ω -
        e₂ * linearFRF α ω * freqConv3 (Y_N e₁ e₂) (Y_N e₁ e₂) (Y_N e₁ e₂) ω := by
    intro e₁ e₂
    let F : ℕ × ℕ → ℝ → ℂ := fun pq s ↦ (e₁ ^ pq.1 * e₂ ^ pq.2) * U pq.1 pq.2 s
    have hterm_ib : ∀ pq ∈ idxSet N, MeasureTheory.Integrable (F pq) ∧
        ∃ M : ℝ, ∀ s : ℝ, ‖F pq s‖ ≤ M :=
      fun pq _ ↦ integrable_and_bdd_scale _ ⟨hint pq.1 pq.2, hbdd pq.1 pq.2⟩
    have hsum_ib := integrable_and_bdd_sum (idxSet N) F hterm_ib
    have hY_eq : Y_N e₁ e₂ = fun s ↦ ∑ pq ∈ idxSet N, F pq s :=
      funext fun s ↦ Finset.sum_congr rfl fun pq _ ↦
        consolidatedTerm_homog α e₁ e₂ X pq.1 pq.2 s
    have hc2 : freqConv2 (Y_N e₁ e₂) (Y_N e₁ e₂) ω = ∑ p ∈ idxSet N, ∑ q ∈ idxSet N,
        (e₁ ^ p.1 * e₂ ^ p.2) * (e₁ ^ q.1 * e₂ ^ q.2) * freqConv2 (U p.1 p.2) (U q.1 q.2) ω := by
      rw [hY_eq, freqConv2_sum_left (idxSet N) _ _ ω hsum_ib.1 hterm_ib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [freqConv2_sum_right (idxSet N) _ _ ω (hterm_ib p hp).1 hterm_ib]
      exact Finset.sum_congr rfl fun q _ ↦ freqConv2_const_mul_lr _ _ _ _ ω
    have hc3 : freqConv3 (Y_N e₁ e₂) (Y_N e₁ e₂) (Y_N e₁ e₂) ω =
        ∑ p ∈ idxSet N, ∑ q ∈ idxSet N, ∑ r ∈ idxSet N, (e₁ ^ p.1 * e₂ ^ p.2) *
          (e₁ ^ q.1 * e₂ ^ q.2) * (e₁ ^ r.1 * e₂ ^ r.2) *
          freqConv3 (U p.1 p.2) (U q.1 q.2) (U r.1 r.2) ω := by
      rw [hY_eq, freqConv3_sum_first (idxSet N) _ _ _ ω hsum_ib.1 hsum_ib.1 hsum_ib.2 hterm_ib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [freqConv3_sum_second (idxSet N) _ _ _ ω (hterm_ib p hp).1 hsum_ib.1 hterm_ib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [freqConv3_sum_third (idxSet N) _ _ _ ω (hterm_ib p hp).1 (hterm_ib q hq).1 hterm_ib]
      exact Finset.sum_congr rfl fun r _ ↦ freqConv3_const_mul_triple _ _ _ _ _ _ ω
    rw [map_add, map_add, eval_monoIdx, mvPolyQuad_eval, mvPolyCubic_eval, pow_zero, mul_one,
      pow_zero, mul_one, hc2, hc3, sub_eq_add_neg, sub_eq_add_neg]; congr 1
    · congr 1; simp_rw [Finset.mul_sum]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    · simp_rw [Finset.mul_sum]; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hcoeff : P.coeff (monoIdx i j) = U i j ω := by
    simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monoIdx,
      mvPolyQuad_coeff hhi, mvPolyCubic_coeff hhi,
      show ¬((0 : ℕ) = i ∧ (0 : ℕ) = j) by omega, ↓reduceIte, zero_add]
    symm; dsimp only [U]; rw [consolidatedTerm_def]
    simp only [show ¬(i = 0 ∧ j = 0) by omega, ↓reduceDIte]; congr 1
    · split_ifs <;> simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    · split_ifs <;> simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  refine ⟨P, ⟨heval, hcoeff, by rw [hcoeff, ← consolidatedTerm_homog]⟩, fun Q ⟨hQ, _⟩ ↦
    MvPolynomial.funext fun v ↦ by
      have hYN : ∀ e₁ e₂, Y_N e₁ e₂ = fun s ↦ ∑ pq ∈ (Finset.range (N + 1) ×ˢ
          Finset.range (N + 1)).filter (fun pq ↦ pq.1 + pq.2 ≤ N),
          consolidatedTerm α e₁ e₂ X pq.1 pq.2 s := fun _ _ ↦ rfl
      simp_rw [hYN] at heval
      rw [show v = ![v 0, v 1] by ext k; fin_cases k <;> rfl, hQ (v 0) (v 1), heval]⟩

/-- Counterexample witnessing that $Y_{i,j} = \varepsilon_1 Y_{i-1,j} + \varepsilon_2 Y_{i,j-1}$
(`imac_21_TG_1.tex:400`) fails for `consolidatedTerm` at `(i, j) = (1, 1)`. -/
theorem note_line400_recurrence :
    let α : ℝ := 1; let ε₁ : ℂ := 1; let ε₂ : ℂ := 1
    let X : ℝ → ℂ := fun ω : ℝ ↦ (1000 : ℂ)⁻¹ * (((1 + ω ^ 2 : ℝ) : ℂ))⁻¹
    α ≠ 0 ∧ MeasureTheory.Integrable X ∧ (∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M) ∧
      consolidatedTerm α ε₁ ε₂ X 1 1 0 ≠
        ε₁ * consolidatedTerm α ε₁ ε₂ X 0 1 0 + ε₂ * consolidatedTerm α ε₁ ε₂ X 1 0 0 := by
  dsimp only; let X : ℝ → ℂ := fun ω : ℝ ↦ (1000 : ℂ)⁻¹ * (((1 + ω ^ 2 : ℝ) : ℂ))⁻¹
  let U := consolidatedTerm 1 1 1 X
  have hX_int : MeasureTheory.Integrable X := (integrable_inv_one_add_sq.ofReal.congr
    (Filter.Eventually.of_forall fun ω ↦ by push_cast; rfl)).const_mul (1000 : ℂ)⁻¹
  have hX_norm : ∀ ω : ℝ, ‖X ω‖ = (1000 : ℝ)⁻¹ * (1 + ω ^ 2)⁻¹ := fun ω ↦ by
    dsimp only [X]; rw [norm_mul, norm_inv, Complex.norm_ofNat, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M := ⟨(1000 : ℝ)⁻¹, fun ω ↦ by
    rw [hX_norm]; exact mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ω]))⟩
  refine ⟨one_ne_zero, hX_int, hX_bdd, ?_⟩
  have hH_le : ∀ ω : ℝ, ‖linearFRF 1 ω‖ ≤ 2 := fun ω ↦
    ((linearFRF_norm_le_of_ne_zero one_ne_zero ω).trans_eq (by rw [abs_one, div_one])).trans
      (max_le (by norm_num) (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩))
  have hU00_le : ∀ ω : ℝ, ‖U 0 0 ω‖ ≤ (500 : ℝ)⁻¹ * (1 + ω ^ 2)⁻¹ := fun ω ↦ by
    dsimp only [U]; rw [consolidatedTerm_zero_zero, norm_mul, hX_norm]
    exact (mul_le_mul_of_nonneg_right (hH_le ω) (by positivity)).trans_eq (by ring)
  have hU00_unif : ∀ ω : ℝ, ‖U 0 0 ω‖ ≤ (500 : ℝ)⁻¹ := fun ω ↦ (hU00_le ω).trans
    (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ω])))
  have hU00_int := integrable_consolidatedTerm one_ne_zero 1 1 hX_int hX_bdd 0 0
  have hU00_L1 : (∫ ω : ℝ, ‖U 0 0 ω‖) ≤ (125 : ℝ)⁻¹ := by
    have h1 := MeasureTheory.integral_mono hU00_int.norm (integrable_inv_one_add_sq.const_mul _)
      hU00_le
    rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq] at h1
    linarith [Real.pi_lt_four]
  have hconv2_le : ∀ (G : ℝ → ℂ) (MG : ℝ), 0 ≤ MG → (∀ u : ℝ, ‖G u‖ ≤ MG) →
      ∀ s : ℝ, ‖freqConv2 (U 0 0) G s‖ ≤ (125 : ℝ)⁻¹ * MG := fun G MG hMG hG s ↦ by
    rw [freqConv2_def]
    refine (MeasureTheory.norm_integral_le_of_norm_le (hU00_int.norm.const_mul MG)
      (Filter.Eventually.of_forall fun u ↦ ?_)).trans ?_
    · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hG (s - u)) (norm_nonneg _)
    · rw [MeasureTheory.integral_const_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hU00_L1 hMG
  have hU10_unif : ∀ s : ℝ, ‖U 1 0 s‖ ≤ (31250 : ℝ)⁻¹ := fun s ↦ by
    dsimp only [U]; rw [consolidatedTerm_one_zero, norm_mul, norm_mul, norm_neg, norm_one, one_mul]
    exact (mul_le_mul (hH_le s) (hconv2_le _ _ (by positivity) hU00_unif s)
      (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hU01_unif : ∀ s : ℝ, ‖U 0 1 s‖ ≤ (3906250 : ℝ)⁻¹ := fun s ↦ by
    dsimp only [U]
    rw [consolidatedTerm_zero_one, norm_mul, norm_mul, norm_neg, norm_one, one_mul,
      freqConv3_eq_conv2]
    exact (mul_le_mul (hH_le s) (hconv2_le _ _ (by positivity) (hconv2_le _ _ (by positivity)
      hU00_unif) s) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hU11_re : -(9765625 : ℝ)⁻¹ ≤ (U 1 1 0).re := by
    have hU11_norm : ‖U 1 1 0‖ ≤ (9765625 : ℝ)⁻¹ := by
      dsimp only [U]
      rw [consolidatedTerm_one_one one_ne_zero 1 1 hX_int hX_bdd 0, freqConv3_eq_conv2]
      have hc2 := hconv2_le _ _ (by positivity) hU01_unif 0
      have hc3 := hconv2_le _ _ (by positivity) (hconv2_le _ _ (by positivity) hU10_unif) 0
      have hH0 := hH_le 0; refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_neg, norm_one, one_mul, Complex.norm_ofNat]
      calc _ ≤ 2 * (2 * ((125 : ℝ)⁻¹ * (3906250 : ℝ)⁻¹)) +
            2 * (3 * ((125 : ℝ)⁻¹ * ((125 : ℝ)⁻¹ * (31250 : ℝ)⁻¹))) := by gcongr
        _ ≤ (9765625 : ℝ)⁻¹ := by norm_num
    have h := Complex.re_le_norm (-U 1 1 0); rw [Complex.neg_re, norm_neg] at h; linarith
  let g : ℝ → ℝ := fun s ↦ ((1 - s ^ 2 + s ^ 4) * (1000 ^ 2 * (1 + s ^ 2) ^ 2))⁻¹
  have hg_eq : ∀ s : ℝ, U 0 0 s * U 0 0 (-s) = ((g s : ℝ) : ℂ) := fun s ↦ by
    simp only [U, consolidatedTerm_zero_zero, X, linearFRF_def, g]; push_cast
    simp only [← mul_inv]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ inv_nonneg.mpr
    (mul_nonneg (by nlinarith [sq_nonneg (s ^ 2 - 1 / 2)]) (by positivity))
  have hg_int : MeasureTheory.Integrable g :=
    (integrable_mul_sub 0 hU00_int hU00_int ⟨(500 : ℝ)⁻¹, hU00_unif⟩).re.congr
      (Filter.Eventually.of_forall fun s ↦ by dsimp; rw [zero_sub, hg_eq s, Complex.ofReal_re])
  have hU10_re : (U 1 0 0).re ≤ -(2000000 : ℝ)⁻¹ := by
    have hint_eq : (∫ s : ℝ, U 0 0 s * U 0 0 (0 - s)) = ∫ s : ℝ, ((g s : ℝ) : ℂ) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [zero_sub, hg_eq s])
    have hcast : (∫ s : ℝ, ((g s : ℝ) : ℂ)) = ((∫ s : ℝ, g s : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hg_int
    have hU10_eq : U 1 0 0 = -((∫ s : ℝ, g s : ℝ) : ℂ) := by
      dsimp only [U]; rw [consolidatedTerm_one_zero, freqConv2_def,
        show linearFRF 1 0 = 1 by simp [linearFRF_def], mul_one, neg_mul, one_mul, hint_eq, hcast]
    rw [hU10_eq, Complex.neg_re, Complex.ofReal_re, neg_le_neg_iff]
    have hmono := MeasureTheory.setIntegral_mono_on (s := Set.Icc (-1 : ℝ) 1)
      (MeasureTheory.integrableOn_const (C := (4000000 : ℝ)⁻¹) measure_Icc_lt_top.ne)
      hg_int.integrableOn measurableSet_Icc fun s ⟨hs1, hs2⟩ ↦ by
        have hs2' : s ^ 2 ≤ 1 := by nlinarith
        have hs4 : s ^ 4 ≤ 1 := by nlinarith
        exact inv_anti₀ (mul_pos (by nlinarith [sq_nonneg (s ^ 2 - 1 / 2)]) (by positivity))
          (by nlinarith)
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)] at hmono
    exact (by linarith : (2000000 : ℝ)⁻¹ ≤ ∫ s in Set.Icc (-1 : ℝ) 1, g s).trans
      (MeasureTheory.setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn))
  have hU01_re : (U 0 1 0).re ≤ (3906250 : ℝ)⁻¹ := (Complex.re_le_norm _).trans (hU01_unif 0)
  intro heq; have hre := congrArg Complex.re heq; simp only [one_mul, Complex.add_re] at hre
  change (U 1 1 0).re = (U 0 1 0).re + (U 1 0 0).re at hre; linarith

end ConsolidatedExpansion

/-! ### 3. Feynman tree diagrams, Rules 1–5, and Figure 1 (Section 3.1 & `Figure_1.tex`) -/

section FeynmanTrees

namespace DuffingTree

/-- Number of branches incident to the root of a `DuffingTree` (Rule 1). -/
def incidentBranches : DuffingTree → ℕ
  | leaf => 1
  | quadNode _ _ => 3
  | cubicNode _ _ _ => 4

/-- Rule 1: Every quadratic vertex has 3 incident branches (1 parent + 2 children), every cubic
vertex has 4 incident branches (1 parent + 3 children), and `allNodes t = solidLines t +
dashedBranches t`. -/
theorem rule1_branch_counts :
    (∀ t₁ t₂ : DuffingTree, incidentBranches (quadNode t₁ t₂) = 3) ∧
      (∀ t₁ t₂ t₃ : DuffingTree, incidentBranches (cubicNode t₁ t₂ t₃) = 4) ∧
      (∀ t : DuffingTree, allNodes t = solidLines t + dashedBranches t) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun t ↦ by
    induction t <;> simp only [allNodes_leaf, solidLines_leaf, dashedBranches_leaf,
      allNodes_quadNode, solidLines_quadNode, dashedBranches_quadNode, allNodes_cubicNode,
      solidLines_cubicNode, dashedBranches_cubicNode, *] <;> omega⟩
theorem rule2_solidLines (t : DuffingTree) : solidLines t = quadVertices t + cubicVertices t := by
  induction t <;> simp only [solidLines_leaf, quadVertices_leaf, cubicVertices_leaf,
    solidLines_quadNode, quadVertices_quadNode, cubicVertices_quadNode, solidLines_cubicNode,
    quadVertices_cubicNode, cubicVertices_cubicNode, *] <;> omega
theorem rule3_dashedBranches (t : DuffingTree) :
    dashedBranches t = quadVertices t + 2 * cubicVertices t + 1 := by
  induction t <;> simp only [dashedBranches_leaf, quadVertices_leaf, cubicVertices_leaf,
    dashedBranches_quadNode, quadVertices_quadNode, cubicVertices_quadNode,
    dashedBranches_cubicNode, quadVertices_cubicNode, cubicVertices_cubicNode, *] <;> omega
private def joinTrees {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (r₁ : V₁) (r₂ : V₂) : SimpleGraph (V₁ ⊕ V₂) :=
  SimpleGraph.fromEdgeSet ({s(Sum.inl r₁, Sum.inr r₂)} ∪
    (Sym2.map Sum.inl '' G₁.edgeSet) ∪ (Sym2.map Sum.inr '' G₂.edgeSet))
private lemma joinTrees_isTree {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (h₁ : G₁.IsTree) (h₂ : G₂.IsTree)
    (r₁ : V₁) (r₂ : V₂) : (joinTrees G₁ G₂ r₁ r₂).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card] at h₁ h₂ ⊢
  have hbridge : (joinTrees G₁ G₂ r₁ r₂).Adj (Sum.inl r₁) (Sum.inr r₂) := by
    simp [joinTrees, SimpleGraph.fromEdgeSet_adj]
  let f₁ : G₁ →g joinTrees G₁ G₂ r₁ r₂ := ⟨Sum.inl, fun hab ↦ by
    simp only [joinTrees, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_image, ne_eq, Sum.inl.injEq, hab.ne, not_false_eq_true, and_true]
    exact Or.inl (Or.inr ⟨s(_, _), hab, rfl⟩)⟩
  let f₂ : G₂ →g joinTrees G₁ G₂ r₁ r₂ := ⟨Sum.inr, fun hab ↦ by
    simp only [joinTrees, SimpleGraph.fromEdgeSet_adj, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_image, ne_eq, Sum.inr.injEq, hab.ne, not_false_eq_true, and_true]
    exact Or.inr ⟨s(_, _), hab, rfl⟩⟩
  have hreach : ∀ u : V₁ ⊕ V₂, (joinTrees G₁ G₂ r₁ r₂).Reachable (Sum.inl r₁) u
    | Sum.inl v₁ => (h₁.1 r₁ v₁).map f₁
    | Sum.inr v₂ => hbridge.reachable.trans ((h₂.1 r₂ v₂).map f₂)
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl r₁⟩
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩, ?_⟩
  have hedge : (joinTrees G₁ G₂ r₁ r₂).edgeSet = {s(Sum.inl r₁, Sum.inr r₂)} ∪
      (Sym2.map Sum.inl '' G₁.edgeSet) ∪ (Sym2.map Sum.inr '' G₂.edgeSet) := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, joinTrees, SimpleGraph.fromEdgeSet_adj, Set.mem_union,
        Set.mem_singleton_iff, Set.mem_image, and_iff_left_iff_imp]
      rintro ((heq | ⟨e₁, he₁, heq⟩) | ⟨e₂, he₂, heq⟩)
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · induction e₁ using Sym2.ind
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [he₁.ne, he₁.ne.symm]
      · induction e₂ using Sym2.ind
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [he₂.ne, he₂.ne.symm]
  have hd₁ : Disjoint ({s(Sum.inl r₁, Sum.inr r₂)} : Set _) (Sym2.map Sum.inl '' G₁.edgeSet) :=
    Set.disjoint_left.mpr fun _ h1 ⟨e₁, _, heq⟩ ↦ by
      rcases h1 with rfl; induction e₁ using Sym2.ind
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩ <;> exact Sum.inl_ne_inr h
  have hd₂ : Disjoint ({s(Sum.inl r₁, Sum.inr r₂)} ∪ (Sym2.map Sum.inl '' G₁.edgeSet))
      (Sym2.map Sum.inr '' G₂.edgeSet) := Set.disjoint_left.mpr fun _ h1 ⟨e₂, _, heq⟩ ↦ by
    induction e₂ using Sym2.ind; rcases h1 with rfl | ⟨e₁, _, rfl⟩
    · rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨_, h⟩ <;> exact Sum.inr_ne_inl h
    · induction e₁ using Sym2.ind
      rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Sum.inr_ne_inl h
  rw [Nat.card_coe_set_eq, hedge, Set.ncard_union_eq hd₂, Set.ncard_union_eq hd₁,
    Set.ncard_singleton, Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective), Nat.card_sum]
  have hc₁ := h₁.2; have hc₂ := h₂.2; rw [Nat.card_coe_set_eq] at hc₁ hc₂; omega
private abbrev TreePack (n : ℕ) :=
  Σ V : Type, Σ' (_ : Fintype V) (G : SimpleGraph V) (_ : V), PProd (V ≃ Fin n) G.IsTree
private def leafPack : TreePack 1 := ⟨Unit, inferInstance, ⊥, (),
  ⟨(Equiv.equivPUnit (Fin 1)).symm, SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨⟨fun a b ↦ Subsingleton.elim a b ▸ SimpleGraph.Reachable.refl a⟩, by simp⟩⟩⟩
private def addChildPack {n₁ n₂ : ℕ} (p₁ : TreePack n₁) (p₂ : TreePack n₂) :
    TreePack (n₁ + n₂) :=
  let ⟨V₁, _, G₁, r₁, e₁, ht₁⟩ := p₁; let ⟨V₂, _, G₂, r₂, e₂, ht₂⟩ := p₂
  ⟨V₁ ⊕ V₂, inferInstance, joinTrees G₁ G₂ r₁ r₂, Sum.inl r₁,
    ⟨(e₁.sumCongr e₂).trans finSumFinEquiv, joinTrees_isTree ht₁ ht₂ r₁ r₂⟩⟩
private def reindexPack {n m : ℕ} (h : n = m) (p : TreePack n) : TreePack m :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, ⟨p.2.2.2.2.1.trans (finCongr h), p.2.2.2.2.2⟩⟩
private def treePack : (t : DuffingTree) → TreePack t.allNodes
  | leaf => leafPack
  | quadNode t₁ t₂ => reindexPack (by simp only [allNodes_quadNode]; omega)
      (addChildPack (addChildPack leafPack (treePack t₁)) (treePack t₂))
  | cubicNode t₁ t₂ t₃ => reindexPack (by simp only [allNodes_cubicNode]; omega)
      (addChildPack (addChildPack (addChildPack leafPack (treePack t₁)) (treePack t₂))
        (treePack t₃))

/-- Rooted tree graph on `Fin t.allNodes` realized by `t` (Rule 4). -/
def toSimpleGraph (t : DuffingTree) : SimpleGraph (Fin t.allNodes) :=
  SimpleGraph.comap (treePack t).2.2.2.2.1.symm (treePack t).2.2.1
/-- Rule 4: Any two distinct vertices of a Feynman tree diagram are connected by a unique simple
path (`SimpleGraph.IsTree`). -/
theorem rule4_isTree (t : DuffingTree) : t.toSimpleGraph.IsTree :=
  (SimpleGraph.Iso.comap (treePack t).2.2.2.2.1.symm (treePack t).2.2.1).isTree_iff.mpr
    (treePack t).2.2.2.2.2
/-- Rule 4 corollary: any two vertices in `t.toSimpleGraph` are joined by a unique simple path. -/
theorem rule4_unique_path (t : DuffingTree) :
    ∀ u v : Fin t.allNodes, ∃! p : t.toSimpleGraph.Walk u v, p.IsPath :=
  (rule4_isTree t).existsUnique_path
theorem rule5_freq_conservation {R : Type*} [AddCommMonoid R] (t : DuffingTree) :
    ∀ (ωs : List R), ωs.length = dashedBranches t → treeFreq t ωs = ωs.sum := by
  induction t with
  | leaf =>
    intro ωs hlen; rcases ωs with _ | ⟨ω, rest⟩; · simp at hlen
    simp only [dashedBranches_leaf, List.length_cons, Nat.add_eq_right] at hlen
    rw [List.length_eq_zero_iff.mp hlen]; simp
  | quadNode t₁ t₂ ih₁ ih₂ =>
    intro ωs hlen; simp only [dashedBranches_quadNode, treeFreq_quadNode] at hlen ⊢
    rw [ih₁ _ (by rw [List.length_take, hlen]; omega),
      ih₂ _ (by rw [List.length_drop, hlen]; omega), ← List.sum_append, List.take_append_drop]
  | cubicNode t₁ t₂ t₃ ih₁ ih₂ ih₃ =>
    intro ωs hlen; simp only [dashedBranches_cubicNode, treeFreq_cubicNode] at hlen ⊢
    rw [ih₁ _ (by rw [List.length_take, hlen]; omega),
      ih₂ _ (by rw [List.length_take, List.length_drop, hlen]; omega),
      ih₃ _ (by rw [List.length_drop, hlen]; omega), ← List.sum_append, ← List.sum_append,
      ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

end DuffingTree

/-- All 18 weighted Feynman tree diagrams depicted in `figures/Figure_1.tex` (`Figure 1`). -/
@[expose] def figure1Diagrams : ℕ → ℕ → List (ℕ × DuffingTree)
  | 1, 0 => [(1, .quadNode .leaf .leaf)]
  | 0, 1 => [(1, .cubicNode .leaf .leaf .leaf)]
  | 2, 0 => [(2, .quadNode .leaf (.quadNode .leaf .leaf))]
  | 1, 1 => [(2, .quadNode .leaf (.cubicNode .leaf .leaf .leaf)),
      (3, .cubicNode .leaf .leaf (.quadNode .leaf .leaf))]
  | 0, 2 => [(3, .cubicNode .leaf .leaf (.cubicNode .leaf .leaf .leaf))]
  | 3, 0 => [(4, .quadNode .leaf (.quadNode .leaf (.quadNode .leaf .leaf))),
      (1, .quadNode (.quadNode .leaf .leaf) (.quadNode .leaf .leaf))]
  | 2, 1 => [(4, .quadNode .leaf (.quadNode .leaf (.cubicNode .leaf .leaf .leaf))),
      (6, .quadNode .leaf (.cubicNode .leaf .leaf (.quadNode .leaf .leaf))),
      (2, .quadNode (.quadNode .leaf .leaf) (.cubicNode .leaf .leaf .leaf)),
      (6, .cubicNode .leaf .leaf (.quadNode .leaf (.quadNode .leaf .leaf))),
      (3, .cubicNode .leaf (.quadNode .leaf .leaf) (.quadNode .leaf .leaf))]
  | 1, 2 => [(6, .quadNode .leaf (.cubicNode .leaf .leaf (.cubicNode .leaf .leaf .leaf))),
      (1, .quadNode (.cubicNode .leaf .leaf .leaf) (.cubicNode .leaf .leaf .leaf)),
      (6, .cubicNode .leaf (.cubicNode .leaf .leaf .leaf) (.quadNode .leaf .leaf)),
      (6, .cubicNode .leaf .leaf (.quadNode .leaf (.cubicNode .leaf .leaf .leaf))),
      (9, .cubicNode .leaf .leaf (.cubicNode .leaf .leaf (.quadNode .leaf .leaf)))]
  | 0, 3 => [(9, .cubicNode .leaf .leaf (.cubicNode .leaf .leaf (.cubicNode .leaf .leaf .leaf))),
      (3, .cubicNode .leaf (.cubicNode .leaf .leaf .leaf) (.cubicNode .leaf .leaf .leaf))]
  | _, _ => []
/-- Total diagram multiplicity for the $(i, j)$ panel in `figures/Figure_1.tex`. -/
@[expose] def figure1MultiplicitySum (i j : ℕ) : ℕ :=
  ((figure1Diagrams i j).map Prod.fst).sum
theorem figure1Diagrams_valid (i j : ℕ) :
    ∀ p ∈ figure1Diagrams i j, p.2.quadVertices = i ∧ p.2.cubicVertices = j ∧
      p.2.solidLines = i + j ∧ p.2.dashedBranches = i + 2 * j + 1 := by
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp [figure1Diagrams]
theorem figure1MultiplicitySum_values :
    figure1MultiplicitySum 1 0 = 1 ∧ figure1MultiplicitySum 0 1 = 1 ∧
    figure1MultiplicitySum 2 0 = 2 ∧ figure1MultiplicitySum 1 1 = 5 ∧
    figure1MultiplicitySum 0 2 = 3 ∧ figure1MultiplicitySum 3 0 = 5 ∧
    figure1MultiplicitySum 2 1 = 21 ∧ figure1MultiplicitySum 1 2 = 28 ∧
    figure1MultiplicitySum 0 3 = 12 := by decide

/-- Exact algebraic equality between the weighted Feynman tree sums in `Figure 1` and the
consolidated perturbation terms $Y_{ij}(\omega)$ for all $1 \le i + j \le 3$. -/
theorem figure1Diagrams_eval_eq_consolidatedTerm {α : ℝ} (hα : α ≠ 0) (ε₁ ε₂ : ℂ) {X : ℝ → ℂ}
    (hX_int : MeasureTheory.Integrable X) (hX_bdd : ∃ M : ℝ, ∀ ω : ℝ, ‖X ω‖ ≤ M)
    (i j : ℕ) (hlo : 1 ≤ i + j) (hhi : i + j ≤ 3) (ω : ℝ) :
    ((figure1Diagrams i j).map fun p ↦ (p.1 : ℂ) * p.2.eval α ε₁ ε₂ X ω).sum =
      consolidatedTerm α ε₁ ε₂ X i j ω := by
  let Y := consolidatedTerm α ε₁ ε₂ X
  have he₀₀ : ∀ s, DuffingTree.leaf.eval α ε₁ ε₂ X s = Y 0 0 s := fun s ↦ by
    dsimp only [Y]; rw [DuffingTree.eval_leaf, consolidatedTerm_zero_zero]
  have he₁₀ : ∀ s, (DuffingTree.quadNode .leaf .leaf).eval α ε₁ ε₂ X s = Y 1 0 s := fun s ↦ by
    dsimp only [Y]; rw [DuffingTree.eval_quadNode, funext he₀₀, consolidatedTerm_one_zero]
  have he₀₁ : ∀ s, (DuffingTree.cubicNode .leaf .leaf .leaf).eval α ε₁ ε₂ X s = Y 0 1 s :=
    fun s ↦ by
      dsimp only [Y]; rw [DuffingTree.eval_cubicNode, funext he₀₀, consolidatedTerm_zero_one]
  have he₂₀ : ∀ s, (DuffingTree.quadNode .leaf (.quadNode .leaf .leaf)).eval α ε₁ ε₂ X s =
      (2 : ℂ)⁻¹ * Y 2 0 s := fun s ↦ by
    dsimp only [Y]
    rw [DuffingTree.eval_quadNode, funext he₀₀, funext he₁₀, consolidatedTerm_two_zero]; ring
  have he₀₂ : ∀ s, (DuffingTree.cubicNode .leaf .leaf
      (.cubicNode .leaf .leaf .leaf)).eval α ε₁ ε₂ X s = (3 : ℂ)⁻¹ * Y 0 2 s := fun s ↦ by
    dsimp only [Y]; rw [DuffingTree.eval_cubicNode, funext he₀₀, funext he₀₁,
      consolidatedTerm_zero_two hα _ _ hX_int hX_bdd]; ring
  have he_qc : ∀ s, (DuffingTree.quadNode .leaf
      (.cubicNode .leaf .leaf .leaf)).eval α ε₁ ε₂ X s =
      (-ε₁) * linearFRF α s * freqConv2 (Y 0 0) (Y 0 1) s :=
    fun s ↦ by rw [DuffingTree.eval_quadNode, funext he₀₀, funext he₀₁]
  have he_cq : ∀ s, (DuffingTree.cubicNode .leaf .leaf
      (.quadNode .leaf .leaf)).eval α ε₁ ε₂ X s =
      (-ε₂) * linearFRF α s * freqConv3 (Y 0 0) (Y 0 0) (Y 1 0) s :=
    fun s ↦ by rw [DuffingTree.eval_cubicNode, funext he₀₀, funext he₁₀]
  have hint := fun p q ↦ integrable_consolidatedTerm hα ε₁ ε₂ hX_int hX_bdd p q
  have hbdd := fun p q ↦ bdd_consolidatedTerm hα ε₁ ε₂ hX_int hX_bdd p q
  have hib_qc := integrable_and_bdd_scale 2 (integrable_and_bdd_frf_mul hα (-ε₁)
    (integrable_freqConv2 (hint 0 0) (hint 0 1)) (bdd_freqConv2 (hint 0 0) (hbdd 0 1)))
  have hib_cq : MeasureTheory.Integrable (fun s ↦ (3 : ℂ) * ((-ε₂) * linearFRF α s *
        freqConv3 (Y 0 0) (Y 0 0) (Y 1 0) s)) ∧ ∃ M, ∀ s, ‖(3 : ℂ) * ((-ε₂) * linearFRF α s *
        freqConv3 (Y 0 0) (Y 0 0) (Y 1 0) s)‖ ≤ M := by
    simp_rw [freqConv3_eq_conv2]; exact integrable_and_bdd_scale 3 (integrable_and_bdd_frf_mul
      hα (-ε₂) (integrable_freqConv2 (hint 0 0) (integrable_freqConv2 (hint 0 0) (hint 1 0)))
      (bdd_freqConv2 (hint 0 0) (bdd_freqConv2 (hint 0 0) (hbdd 1 0))))
  have h11 : (fun s ↦ (2 : ℂ) * ((-ε₁) * linearFRF α s * freqConv2 (Y 0 0) (Y 0 1) s) +
      (3 : ℂ) * ((-ε₂) * linearFRF α s * freqConv3 (Y 0 0) (Y 0 0) (Y 1 0) s)) = Y 1 1 :=
    funext fun s ↦ by dsimp only [Y]; rw [consolidatedTerm_one_one hα ε₁ ε₂ hX_int hX_bdd]; ring
  dsimp only [Y] at he₀₀ he₁₀ he₀₁ he₂₀ he₀₂ he_qc he_cq hib_qc hib_cq h11
  have he₀₀' := funext he₀₀; have he₁₀' := funext he₁₀; have he₀₁' := funext he₀₁
  have he₂₀' := funext he₂₀; have he₀₂' := funext he₀₂
  have he_qc' := funext he_qc; have he_cq' := funext he_cq
  rcases j with _ | _ | _ | _ | j <;> rcases i with _ | _ | _ | _ | i <;> try omega
  all_goals simp only [figure1Diagrams, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Nat.cast_ofNat, Nat.cast_one, one_mul]
  · rw [he₁₀ ω]
  · rw [he₂₀ ω]; ring
  · simp_rw [DuffingTree.eval_quadNode, he₂₀', he₁₀', he₀₀', freqConv2_smul_right]
    rw [consolidatedTerm_three_zero]; ring
  · rw [he₀₁ ω]
  · rw [he_qc ω, he_cq ω]; exact congrFun h11 ω
  · simp_rw [DuffingTree.eval_quadNode, DuffingTree.eval_cubicNode,
      he₂₀', he_qc', he_cq', he₁₀', he₀₁', he₀₀', freqConv3_smul_third]
    rw [consolidatedTerm_two_one hα ε₁ ε₂ hX_int hX_bdd, ← h11]
    simp_rw [freqConv3_eq_conv2] at hib_cq ⊢
    rw [freqConv2_add_right _ _ _ ω (integrable_mul_sub ω (hint 0 0) hib_qc.1 hib_qc.2)
      (integrable_mul_sub ω (hint 0 0) hib_cq.1 hib_cq.2),
      freqConv2_smul_right, freqConv2_smul_right]; ring
  · rw [he₀₂ ω]; ring
  · simp_rw [DuffingTree.eval_quadNode, DuffingTree.eval_cubicNode,
      he₀₂', he_qc', he_cq', he₁₀', he₀₁', he₀₀', freqConv2_smul_right,
      freqConv3_swap₂₃ (consolidatedTerm α ε₁ ε₂ X 0 0) (consolidatedTerm α ε₁ ε₂ X 0 1)]
    rw [consolidatedTerm_one_two hα ε₁ ε₂ hX_int hX_bdd, ← h11]
    rw [freqConv3_add_third _ _ _ _ _ hib_qc.1 hib_qc.2 hib_cq.1 hib_cq.2
      (hint 0 0) (hint 0 0), freqConv3_smul_third, freqConv3_smul_third]; ring
  · simp_rw [DuffingTree.eval_cubicNode, he₀₂', he₀₁', he₀₀', freqConv3_smul_third]
    rw [consolidatedTerm_zero_three hα ε₁ ε₂ hX_int hX_bdd]; ring

end FeynmanTrees
end Papers.arxiv_2209_05169
