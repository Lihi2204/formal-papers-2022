module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Eckmann, Farbod Hassani, Hatem
   Zaag, "Instabilities Appearing in Cosmological Effective Field theories: When and How?",
   arXiv:2205.01055, https://arxiv.org/abs/2205.01055 (DOI:
   https://doi.org/10.1088/1361-6544/ace769). Original paper copyright (c) 2022-2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Papers.arxiv_2205_01055.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Analytic Fourier–Wiener Space for the $\beta = 0$ Cosmological Wave Equation

Defines the closed real Banach space `hermitianL1Submodule` of Hermitian $L^1(\mathbb{R};
\mathbb{C})$ Fourier weights and the exponentially damped inverse Fourier evaluation maps
`analyticFourierEval` and `realAnalyticFourierEval`, establishing real-valuedness, differentiation
under the integral sign, $C^\infty$ spatial smoothness, and the product-to-convolution identity
needed for the Section 1 local Cauchy problem (`main.tex`, lines
266–275).

## Main declarations

- `Papers.arxiv_2205_01055.hermitianL1Submodule`,
  `Papers.arxiv_2205_01055.mem_hermitianL1Submodule_iff`,
  `Papers.arxiv_2205_01055.isClosed_hermitianL1Submodule`.
- `Papers.arxiv_2205_01055.analyticFourierEval`,
  `Papers.arxiv_2205_01055.analyticFourierEval_def`,
  `Papers.arxiv_2205_01055.analyticFourierEval_apply`,
  `Papers.arxiv_2205_01055.realAnalyticFourierEval`,
  `Papers.arxiv_2205_01055.realAnalyticFourierEval_def`,
  `Papers.arxiv_2205_01055.realAnalyticFourierEval_apply`.
- `Papers.arxiv_2205_01055.analyticFourierEval_re_eq`,
  `Papers.arxiv_2205_01055.hasDerivAt_analyticFourierEval`,
  `Papers.arxiv_2205_01055.contDiff_realAnalyticFourierEval`,
  `Papers.arxiv_2205_01055.analyticFourierEval_sq_eq_convolution`,
  `Papers.arxiv_2205_01055.hasDerivAt_realAnalyticFourierEval_sq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_01055

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Hermitian $L^1$ Banach Space -/

section HermitianL1

private lemma ae_neg_iff {P : ℝ → Prop} :
    (∀ᵐ ξ ∂(volume : Measure ℝ), P (-ξ)) ↔ ∀ᵐ ξ ∂(volume : Measure ℝ), P ξ :=
  ⟨fun h ↦ by simpa using (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h,
    fun h ↦ (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h⟩

/-- Closed real subspace of `Lp ℂ 1 (volume : Measure ℝ)` with $w(-\xi) = \overline{w(\xi)}$ a.e. -/
def hermitianL1Submodule : Submodule ℝ (Lp ℂ 1 (volume : Measure ℝ)) where
  carrier := {w | ∀ᵐ ξ ∂(volume : Measure ℝ), (w : ℝ → ℂ) (-ξ) = starRingEnd ℂ ((w : ℝ → ℂ) ξ)}
  zero_mem' := by
    have h0 := Lp.coeFn_zero ℂ 1 (volume : Measure ℝ)
    filter_upwards [h0, ae_neg_iff.mpr h0] with ξ h1 h2; rw [h2, h1]; simp
  add_mem' {w₁ w₂} hw₁ hw₂ := by
    have ha := Lp.coeFn_add w₁ w₂
    filter_upwards [hw₁, hw₂, ha, ae_neg_iff.mpr ha] with ξ h1 h2 h h'; rw [h', h]; simp [h1, h2]
  smul_mem' c {w} hw := by
    have hs := Lp.coeFn_smul c w
    filter_upwards [hw, hs, ae_neg_iff.mpr hs] with ξ h1 h h'
    rw [h', h]; simp [Complex.real_smul, h1]

/-- Membership characterization for `hermitianL1Submodule`. -/
@[simp, grind =]
theorem mem_hermitianL1Submodule_iff {w : Lp ℂ 1 (volume : Measure ℝ)} :
    w ∈ hermitianL1Submodule ↔
      ∀ᵐ ξ ∂(volume : Measure ℝ), (w : ℝ → ℂ) (-ξ) = starRingEnd ℂ ((w : ℝ → ℂ) ξ) := Iff.rfl

/-- `hermitianL1Submodule` is a closed subset of `Lp ℂ 1 (volume : Measure ℝ)`. -/
theorem isClosed_hermitianL1Submodule :
    IsClosed (hermitianL1Submodule : Set (Lp ℂ 1 (volume : Measure ℝ))) := by
  refine IsSeqClosed.isClosed fun u g hu hlim ↦ ?_
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall := ae_all_iff.mpr fun k ↦ mem_hermitianL1Submodule_iff.mp (hu (ns k))
  rw [SetLike.mem_coe, mem_hermitianL1Submodule_iff]
  filter_upwards [hae, ae_neg_iff.mpr hae, hall] with ξ hξ hξn hsym
  exact tendsto_nhds_unique hξn
    ((Complex.continuous_conj.continuousAt.tendsto.comp hξ).congr fun k ↦ (hsym k).symm)

end HermitianL1

/-! ### 2. Analytic Inverse Fourier Evaluation, Real-Valuedness, and Convolution Calculus -/

section AnalyticFourierEval

/-- Exponentially damped inverse Fourier evaluation $\int e^{i x \xi} e^{-r|\xi|} w(\xi)\,d\xi$. -/
def analyticFourierEval (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) (x : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (Real.exp (-r * |ξ|) : ℂ) *
    (w : ℝ → ℂ) ξ

/-- Definitional formula for `analyticFourierEval`. -/
theorem analyticFourierEval_def (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) :
    analyticFourierEval r w = fun x : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ := by rfl

/-- Pointwise evaluation of `analyticFourierEval`. -/
theorem analyticFourierEval_apply (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) (x : ℝ) :
    analyticFourierEval r w x = ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
      (Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ := by rfl

/-- Real-valued analytic inverse Fourier evaluation `(analyticFourierEval r w x).re`. -/
def realAnalyticFourierEval (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) (x : ℝ) : ℝ :=
  (analyticFourierEval r w x).re

/-- Definitional formula for `realAnalyticFourierEval`. -/
theorem realAnalyticFourierEval_def (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) :
    realAnalyticFourierEval r w = fun x : ℝ ↦ (analyticFourierEval r w x).re := by rfl

/-- Pointwise evaluation of `realAnalyticFourierEval`. -/
@[simp]
theorem realAnalyticFourierEval_apply (r : ℝ) (w : Lp ℂ 1 (volume : Measure ℝ)) (x : ℝ) :
    realAnalyticFourierEval r w x = (analyticFourierEval r w x).re := by rfl

private lemma norm_cexp_I_mul (x ξ : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))‖ = 1 := by
  rw [show Complex.I * (x : ℂ) * (ξ : ℂ) = ((x * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma exp_neg_mul_abs_le_one {r : ℝ} (hr : 0 ≤ r) (ξ : ℝ) : Real.exp (-r * |ξ|) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg ξ])

/-- Elementary factorial decay bound `|ξ|^k * exp(-r * |ξ|) ≤ k! / r^k` for `r > 0`. -/
lemma abs_pow_mul_exp_neg_mul_le {r : ℝ} (hr : 0 < r) (k : ℕ) (ξ : ℝ) :
    |ξ| ^ k * Real.exp (-r * |ξ|) ≤ (Nat.factorial k : ℝ) / r ^ k := by
  have hm := mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp (r * |ξ|) (mul_nonneg hr.le (abs_nonneg ξ)) k)
    (Real.exp_pos (-(r * |ξ|))).le
  rw [div_mul_eq_mul_div, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne'] at hm
  have h1 : r ^ k * |ξ| ^ k * Real.exp (-r * |ξ|) ≤ (Nat.factorial k : ℝ) := by
    rw [← mul_pow, neg_mul, Real.exp_neg]
    simpa using (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))).mp hm
  rw [le_div_iff₀ (pow_pos hr k)]; simpa [mul_comm, mul_left_comm, mul_assoc] using h1

/-- For any Hermitian `w ∈ hermitianL1Submodule`, `analyticFourierEval r w x` is real-valued. -/
theorem analyticFourierEval_re_eq {r : ℝ} {w : Lp ℂ 1 (volume : Measure ℝ)}
    (hw : w ∈ hermitianL1Submodule) (x : ℝ) :
    analyticFourierEval r w x = ((analyticFourierEval r w x).re : ℂ) := by
  refine (Complex.conj_eq_iff_re.mp ?_).symm; rw [analyticFourierEval_apply, ← integral_conj]
  have hneg := integral_neg_eq_self (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
    (Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ) volume
  rw [← analyticFourierEval_apply] at hneg; conv_rhs => rw [← analyticFourierEval_apply, ← hneg]
  refine integral_congr_ae ?_; filter_upwards [mem_hermitianL1Submodule_iff.mp hw] with ξ hξ
  have hexp : starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) =
      Complex.exp (Complex.I * (x : ℂ) * ((-ξ : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]; ring
  simp only [map_mul, hexp, Complex.conj_ofReal, abs_neg, hξ]

private lemma cont_cexpI (x : ℝ) :
    Continuous (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma integrable_cexp_mul_fun {g : ℝ → ℂ} (hg : Integrable g volume) (x : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * g ξ) volume :=
  hg.norm.mono' ((cont_cexpI x).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (.of_forall fun ξ ↦ by rw [norm_mul, norm_cexp_I_mul, one_mul])

/-- Differentiation under the integral sign for Fourier integrals `y ↦ ∫ exp(i y ξ) g(ξ) dξ`. -/
lemma hasDerivAt_integral_cexp_mul {g : ℝ → ℂ} (hg0 : Integrable g volume)
    (hg1 : Integrable (fun ξ : ℝ ↦ |ξ| * ‖g ξ‖) volume) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) * g ξ)
      (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * (Complex.I * (ξ : ℂ) * g ξ)) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y ξ : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) * g ξ)
    (F' := fun y ξ : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) *
      (Complex.I * (ξ : ℂ) * g ξ)) Filter.univ_mem
    (.of_forall fun y ↦ (integrable_cexp_mul_fun hg0 y).aestronglyMeasurable)
    (integrable_cexp_mul_fun hg0 x)
    ((show (fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Complex.I * (ξ : ℂ) * g ξ)) = fun ξ : ℝ ↦ (Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Complex.I * (ξ : ℂ))) * g ξ from funext fun _ ↦ by ring) ▸
      ((cont_cexpI x).mul (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
        hg0.aestronglyMeasurable)
    (.of_forall fun ξ y _ ↦ by simp only [norm_mul, norm_cexp_I_mul, one_mul, Complex.norm_I,
      Complex.norm_real, Real.norm_eq_abs, le_rfl]) hg1
    (.of_forall fun ξ y _ ↦ by simpa [mul_assoc] using (((hasDerivAt_id y).ofReal_comp.const_mul
      Complex.I).mul_const (ξ : ℂ)).cexp.mul_const (g ξ))).2

private lemma contDiff_and_iteratedDeriv_cexp_mul :
    ∀ (n : ℕ) (g : ℝ → ℂ), Integrable g volume →
      (∀ k : ℕ, Integrable (fun ξ : ℝ ↦ |ξ| ^ k * ‖g ξ‖) volume) →
      ContDiff ℝ n (fun x : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * g ξ) ∧
        ∀ x : ℝ, iteratedDeriv n (fun y : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) *
          g ξ) x = ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
            ((Complex.I * (ξ : ℂ)) ^ n * g ξ)
  | 0, g, hg0, _ => ⟨by
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_of_dominated (fun x ↦ (integrable_cexp_mul_fun hg0 x).aestronglyMeasurable)
        (fun _ ↦ .of_forall fun ξ ↦ by rw [norm_mul, norm_cexp_I_mul, one_mul]) hg0.norm
        (.of_forall fun _ ↦ (Complex.continuous_exp.comp ((continuous_const.mul
          Complex.continuous_ofReal).mul continuous_const)).mul continuous_const), fun _ ↦ by simp⟩
  | n + 1, g, hg0, hg => by
    have hg1 : Integrable (fun ξ : ℝ ↦ |ξ| * ‖g ξ‖) volume := by simpa using hg 1
    have hderiv := hasDerivAt_integral_cexp_mul hg0 hg1
    have hdeq : deriv (fun y : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) * g ξ) =
        fun x : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
          (Complex.I * (ξ : ℂ) * g ξ) := funext fun x ↦ (hderiv x).deriv
    have hg'_int : Integrable (fun ξ : ℝ ↦ Complex.I * (ξ : ℂ) * g ξ) volume := hg1.mono'
      ((continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable.mul
        hg0.aestronglyMeasurable) (.of_forall fun _ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs])
    have ih := contDiff_and_iteratedDeriv_cexp_mul n (fun ξ ↦ Complex.I * (ξ : ℂ) * g ξ) hg'_int
      fun k ↦ (show (fun ξ : ℝ ↦ |ξ| ^ k * ‖Complex.I * (ξ : ℂ) * g ξ‖) = fun ξ : ℝ ↦
        |ξ| ^ (k + 1) * ‖g ξ‖ from funext fun ξ ↦ by rw [norm_mul, norm_mul, Complex.norm_I,
          one_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ, mul_assoc]) ▸ hg (k + 1)
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨fun x ↦ (hderiv x).differentiableAt, fun h ↦ by simp at h, hdeq ▸ ih.1⟩
    · rw [iteratedDeriv_succ', hdeq, ih.2 x]; congr 1; ext ξ; rw [pow_succ]; ring

private lemma iteratedDeriv_re_eq :
    ∀ (m : ℕ) (F : ℝ → ℂ), ContDiff ℝ ∞ F →
      ∀ x : ℝ, iteratedDeriv m (fun y ↦ (F y).re) x = (iteratedDeriv m F x).re
  | 0, _, _, _ => rfl
  | m + 1, F, hF, x => by
    have hd : deriv (fun y ↦ (F y).re) = fun y ↦ (deriv F y).re := funext fun y ↦
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hF.differentiable (by simp) y).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hd,
      iteratedDeriv_re_eq m (deriv F) (contDiff_infty_iff_deriv.mp hF).2 x, ← iteratedDeriv_succ']

private lemma iteratedDeriv_re_cexp_mul {g : ℝ → ℂ} (hg0 : Integrable g volume)
    (hg : ∀ k : ℕ, Integrable (fun ξ : ℝ ↦ |ξ| ^ k * ‖g ξ‖) volume) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y : ℝ ↦ (∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) * g ξ).re)
      x = (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((Complex.I * (ξ : ℂ)) ^ m * g ξ)).re := by
  have hc : ContDiff ℝ ∞ (fun y : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) *
      g ξ) := contDiff_infty.mpr fun n ↦ (contDiff_and_iteratedDeriv_cexp_mul n g hg0 hg).1
  rw [iteratedDeriv_re_eq m _ hc x, (contDiff_and_iteratedDeriv_cexp_mul m g hg0 hg).2 x]

/-- Exponentially damped `Lp ℂ 1` function `ξ ↦ exp(-r * |ξ|) * w ξ` is integrable for `r ≥ 0`. -/
lemma integrable_exp_neg_mul_L1 {r : ℝ} (hr : 0 ≤ r) (w : Lp ℂ 1 (volume : Measure ℝ)) :
    Integrable (fun ξ : ℝ ↦ (Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ) volume :=
  (L1.integrable_coeFn w).norm.mono' ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    (continuous_const.mul continuous_abs))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable w))
    (.of_forall fun ξ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (exp_neg_mul_abs_le_one hr ξ))

/-- Polynomial-moment integrability `|ξ|^k * ‖exp(-r * |ξ|) * w ξ‖ ∈ L¹(ℝ)` for `r > 0`. -/
lemma integrable_abs_pow_mul_exp_neg_mul_L1 {r : ℝ} (hr : 0 < r)
    (w : Lp ℂ 1 (volume : Measure ℝ)) (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ k * ‖(Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ‖) volume :=
  ((L1.integrable_coeFn w).norm.const_mul ((Nat.factorial k : ℝ) / r ^ k)).mono'
    ((continuous_abs.pow k).aestronglyMeasurable.mul
      (integrable_exp_neg_mul_L1 hr.le w).aestronglyMeasurable.norm) (.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)),
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_pow_mul_exp_neg_mul_le hr k ξ) (norm_nonneg _))

private lemma analyticFourierEval_eq_cexp {r : ℝ} (w : Lp ℂ 1 (volume : Measure ℝ)) :
    analyticFourierEval r w = fun y : ℝ ↦ ∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) *
      ((Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ) :=
  funext fun _ ↦ by rw [analyticFourierEval_apply]; congr 1; ext ξ; ring

/-- For `r > 0`, `analyticFourierEval r w` is differentiable on `ℝ`. -/
theorem hasDerivAt_analyticFourierEval {r : ℝ} (hr : 0 < r)
    (w : Lp ℂ 1 (volume : Measure ℝ)) (x : ℝ) :
    HasDerivAt (analyticFourierEval r w)
      (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Complex.I * (ξ : ℂ) * ((Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ))) x :=
  (analyticFourierEval_eq_cexp w) ▸ hasDerivAt_integral_cexp_mul (integrable_exp_neg_mul_L1 hr.le w)
    (by simpa using integrable_abs_pow_mul_exp_neg_mul_L1 hr w 1) x

/-- For `r > 0`, `realAnalyticFourierEval r w` is `C^∞` on `ℝ`. -/
theorem contDiff_realAnalyticFourierEval {r : ℝ} (hr : 0 < r)
    (w : Lp ℂ 1 (volume : Measure ℝ)) : ContDiff ℝ ∞ (realAnalyticFourierEval r w) :=
  Complex.reCLM.contDiff.comp (contDiff_infty.mpr fun n ↦ (analyticFourierEval_eq_cexp w) ▸
    (contDiff_and_iteratedDeriv_cexp_mul n _ (integrable_exp_neg_mul_L1 hr.le w)
      (integrable_abs_pow_mul_exp_neg_mul_L1 hr w)).1)

/-- Fourier integral representation of the `m`-th spatial derivative of
`realAnalyticFourierEval r w` for `r > 0`. -/
lemma iteratedDeriv_realAnalyticFourierEval {r : ℝ} (hr : 0 < r)
    (w : Lp ℂ 1 (volume : Measure ℝ)) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (realAnalyticFourierEval r w) x =
      (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        ((Complex.I * (ξ : ℂ)) ^ m * ((Real.exp (-r * |ξ|) : ℂ) * (w : ℝ → ℂ) ξ))).re := by
  rw [realAnalyticFourierEval_def, analyticFourierEval_eq_cexp]
  exact iteratedDeriv_re_cexp_mul (integrable_exp_neg_mul_L1 hr.le w)
    (integrable_abs_pow_mul_exp_neg_mul_L1 hr w) m x

/-- Product-to-convolution identity for `analyticFourierEval r w`. -/
theorem analyticFourierEval_sq_eq_convolution {r : ℝ} (hr : 0 < r)
    {w : Lp ℂ 1 (volume : Measure ℝ)} (x : ℝ) :
    (analyticFourierEval r w x) ^ 2 =
      ∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (MeasureTheory.convolution
          (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
          (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
          (ContinuousLinearMap.mul ℝ ℂ) volume ξ) := by
  let φ : ℝ → ℂ := fun η ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η
  let F : ℝ → ℂ := fun η ↦ Complex.exp (Complex.I * (x : ℂ) * (η : ℂ)) * φ η
  have hF := integrable_cexp_mul_fun (integrable_exp_neg_mul_L1 hr.le w) x
  have hconv := integral_convolution (L := ContinuousLinearMap.mul ℝ ℂ) hF hF
  have hconv_eq : MeasureTheory.convolution F F (ContinuousLinearMap.mul ℝ ℂ) volume =
      fun ξ : ℝ ↦ Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        MeasureTheory.convolution φ φ (ContinuousLinearMap.mul ℝ ℂ) volume ξ := by
    ext ξ; rw [convolution_def, convolution_def, ← MeasureTheory.integral_const_mul]
    congr 1; ext η; simp only [ContinuousLinearMap.mul_apply', F]
    have hexp : Complex.exp (Complex.I * (x : ℂ) * (η : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * ((ξ - η : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show Complex.exp (Complex.I * (x : ℂ) * (η : ℂ)) * φ η *
      (Complex.exp (Complex.I * (x : ℂ) * ((ξ - η : ℝ) : ℂ)) * φ (ξ - η)) =
      (Complex.exp (Complex.I * (x : ℂ) * (η : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * ((ξ - η : ℝ) : ℂ))) * (φ η * φ (ξ - η)) by ring, hexp]
  simp only [ContinuousLinearMap.mul_apply'] at hconv
  rw [analyticFourierEval_eq_cexp, sq, ← hconv, hconv_eq]

/-- Pointwise a.e. exponential-weight dominance for the convolution of two exponentially damped
$L^1(\mathbb{R}; \mathbb{C})$ functions. -/
lemma norm_convolution_exp_neg_le {r : ℝ} (hr : 0 ≤ r) {w₁ w₂ : ℝ → ℂ}
    (hw₁ : Integrable w₁ volume) (hw₂ : Integrable w₂ volume) :
    ∀ᵐ ξ ∂(volume : Measure ℝ), ‖MeasureTheory.convolution
      (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * w₁ η)
      (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * w₂ η)
      (ContinuousLinearMap.mul ℝ ℂ) volume ξ‖ ≤ Real.exp (-r * |ξ|) *
        (MeasureTheory.convolution (fun η ↦ ‖w₁ η‖) (fun η ↦ ‖w₂ η‖)
          (ContinuousLinearMap.mul ℝ ℝ) volume ξ) := by
  filter_upwards [hw₁.norm.ae_convolution_exists (L := ContinuousLinearMap.mul ℝ ℝ) hw₂.norm]
    with ξ hξ
  rw [convolution_def, convolution_def, ← MeasureTheory.integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ ↦ norm_nonneg _) (hξ.integrable.const_mul _) (.of_forall fun η ↦ ?_))
  simp only [ContinuousLinearMap.mul_apply', norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hexp : Real.exp (-r * |η|) * Real.exp (-r * |ξ - η|) ≤ Real.exp (-r * |ξ|) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have htri : |ξ| ≤ |η| + |ξ - η| := by simpa [add_sub_cancel] using abs_add_le η (ξ - η)
    nlinarith
  calc Real.exp (-r * |η|) * ‖w₁ η‖ * (Real.exp (-r * |ξ - η|) * ‖w₂ (ξ - η)‖)
      = (Real.exp (-r * |η|) * Real.exp (-r * |ξ - η|)) * (‖w₁ η‖ * ‖w₂ (ξ - η)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma integrable_conv_exp {r : ℝ} (hr : 0 ≤ r) (w : Lp ℂ 1 (volume : Measure ℝ)) :
    Integrable (MeasureTheory.convolution
      (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
      (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
      (ContinuousLinearMap.mul ℝ ℂ) volume) volume :=
  (integrable_exp_neg_mul_L1 hr w).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℂ) (integrable_exp_neg_mul_L1 hr w)

private lemma integrable_abs_pow_convolution_exp {r : ℝ} (hr : 0 < r)
    (w : Lp ℂ 1 (volume : Measure ℝ)) (k : ℕ) :
    Integrable (fun ξ : ℝ ↦ |ξ| ^ k * ‖MeasureTheory.convolution
      (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
      (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
      (ContinuousLinearMap.mul ℝ ℂ) volume ξ‖) volume := by
  have hcn := (L1.integrable_coeFn w).norm.integrable_convolution
    (ContinuousLinearMap.mul ℝ ℝ) (L1.integrable_coeFn w).norm
  refine (hcn.const_mul ((Nat.factorial k : ℝ) / r ^ k)).mono'
    ((continuous_abs.pow k).aestronglyMeasurable.mul
      (integrable_conv_exp hr.le w).aestronglyMeasurable.norm) ?_
  filter_upwards [norm_convolution_exp_neg_le hr.le (L1.integrable_coeFn w)
    (L1.integrable_coeFn w)] with ξ hξ
  let cw := MeasureTheory.convolution (fun η ↦ ‖(w : ℝ → ℂ) η‖) (fun η ↦ ‖(w : ℝ → ℂ) η‖)
    (ContinuousLinearMap.mul ℝ ℝ) volume ξ
  have hnn : 0 ≤ cw := by
    dsimp [cw]; rw [convolution_def]
    exact integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _))]
  calc |ξ| ^ k * ‖_‖ ≤ (|ξ| ^ k * Real.exp (-r * |ξ|)) * cw := by
        have := mul_le_mul_of_nonneg_left hξ (pow_nonneg (abs_nonneg ξ) k); nlinarith
    _ ≤ ((Nat.factorial k : ℝ) / r ^ k) * cw :=
        mul_le_mul_of_nonneg_right (abs_pow_mul_exp_neg_mul_le hr k ξ) hnn

private lemma realAnalyticFourierEval_sq_eq_cexp {r : ℝ} (hr : 0 < r)
    {w : Lp ℂ 1 (volume : Measure ℝ)} (hw : w ∈ hermitianL1Submodule) :
    (fun y : ℝ ↦ (realAnalyticFourierEval r w y) ^ 2) = fun y : ℝ ↦
      (∫ ξ : ℝ, Complex.exp (Complex.I * (y : ℂ) * (ξ : ℂ)) * MeasureTheory.convolution
        (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
        (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
        (ContinuousLinearMap.mul ℝ ℂ) volume ξ).re :=
  funext fun y ↦ by
    rw [← analyticFourierEval_sq_eq_convolution hr y, analyticFourierEval_re_eq hw y,
      ← Complex.ofReal_pow, Complex.ofReal_re, ← realAnalyticFourierEval_apply]

/-- Fourier convolution integral representation of the `m`-th spatial derivative of
`(realAnalyticFourierEval r w ·) ^ 2` for `r > 0` and Hermitian `w`. -/
lemma iteratedDeriv_realAnalyticFourierEval_sq {r : ℝ} (hr : 0 < r)
    {w : Lp ℂ 1 (volume : Measure ℝ)} (hw : w ∈ hermitianL1Submodule) (m : ℕ) (x : ℝ) :
    iteratedDeriv m (fun y ↦ (realAnalyticFourierEval r w y) ^ 2) x =
      (∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) * ((Complex.I * (ξ : ℂ)) ^ m *
        MeasureTheory.convolution
          (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
          (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
          (ContinuousLinearMap.mul ℝ ℂ) volume ξ)).re :=
  (realAnalyticFourierEval_sq_eq_cexp hr hw).symm ▸ iteratedDeriv_re_cexp_mul
    (integrable_conv_exp hr.le w) (integrable_abs_pow_convolution_exp hr w) m x

/-- Differentiating `(realAnalyticFourierEval r w ·) ^ 2` under the integral sign in `x`. -/
theorem hasDerivAt_realAnalyticFourierEval_sq {r : ℝ} (hr : 0 < r)
    {w : Lp ℂ 1 (volume : Measure ℝ)} (hw : w ∈ hermitianL1Submodule) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (realAnalyticFourierEval r w y) ^ 2)
      ((∫ ξ : ℝ, Complex.exp (Complex.I * (x : ℂ) * (ξ : ℂ)) *
        (Complex.I * (ξ : ℂ) * MeasureTheory.convolution
          (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
          (fun η : ℝ ↦ (Real.exp (-r * |η|) : ℂ) * (w : ℝ → ℂ) η)
          (ContinuousLinearMap.mul ℝ ℂ) volume ξ)).re) x :=
  (realAnalyticFourierEval_sq_eq_cexp hr hw).symm ▸
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_integral_cexp_mul
      (integrable_conv_exp hr.le w) (by simpa using integrable_abs_pow_convolution_exp hr w 1) x)

end AnalyticFourierEval

end Papers.arxiv_2205_01055
