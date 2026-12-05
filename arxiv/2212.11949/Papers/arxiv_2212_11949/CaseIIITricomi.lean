module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11949.IntegralReduction
public import Papers.arxiv_2212_11949.TricomiHelpers

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Modified Tricomi, Logarithmic, and Bilateral Exponential Integral Representations

Formalizes modified-Tricomi (`caseIII1W0`, `caseIII1W1`, `caseIII1_isDOrthogonal`), logarithmic
(`caseIII1LogW0`, `caseIII1LogW1`, `caseIII1Log_isDOrthogonal`), and bilateral exponential
(`caseIII1ExpW0`, `caseIII1ExpW1`, `caseIII1Exp_isDOrthogonal`) integral representations under
standard Lean axioms, together with the companion-sign (`caseIII1_tildeK_sign_erratum`) and
half-line Dirac (`caseIII1_dirac_Ioi_eq_zero_of_diff_eq`) counterexamples.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_11949
open Filter MeasureTheory Polynomial Real Set
open scoped Topology

section SetupAndCalculus
/-- Parameters `(η, δ₀, φ, ϑ, χ, ϱ)` for `r = -1, s = 0, β₀ = q - p, α₁ = -(p + q), γ = 2 q`. -/
theorem caseIII1_params (p q : ℝ) : etaParam (-1) (-(p + q)) (2 * q) = 2 * p ∧ deltaSeq (-1 : ℝ) 0
    0 = -1 ∧ phiPoly (-1 : ℝ) 0 (q - p) (-(p + q)) (2 * q) = X ∧ varthetaPoly 0 (q - p) (-(p + q))
    = C (p + q) ∧ chiPoly (q - p) = -X + C (q - p) ∧
    varrhoPoly (-1) 0 (q - p) = -(X - C (q - p)) := by
  refine ⟨by rw [etaParam_def]; ring, by simp [deltaSeq_zero], ?_, by simp [varthetaPoly_def],
    chiPoly_def _, by simp [varrhoPoly_def, deltaSeq_zero]⟩
  rw [phiPoly_def, deltaSeq_zero, deltaSeq_one]
  simp only [map_sub, map_add, map_mul, map_neg, map_zero, map_one, map_ofNat]; ring
/-- Nonvanishing of `γ_k` (`k ≥ 1`) for `p < 0`, `q < 0` under standard Lean axioms. -/
theorem gammaCoeff_caseIII1_ne_zero {p q : ℝ} (hp : p < 0) (hq : q < 0) (k : ℕ) (hk : 1 ≤ k) :
    gammaCoeff (-1 : ℝ) 0 (-(p + q)) (2 * q) k ≠ 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [gammaCoeff_succ]
  refine mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n; rcases Nat.even_or_odd n with hn | hn <;>
    (simp only [epsSign_def, hn.neg_one_pow]; intro h; norm_num at h; linarith)
private lemma gamma_one_sub {x : ℝ} (hx : x ≠ 0) : Gamma (1 - x) = -x * Gamma (-x) := by
  simpa [show -x + 1 = 1 - x by ring] using Gamma_add_one (neg_ne_zero.mpr hx)
private lemma dualSeq_one_apply_X (r s β₀ α₁ γ : ℝ) : dualSeq r s β₀ α₁ γ 1 X = 1 := by
  have hd := isDualSeq_dualSeq r s β₀ α₁ γ
  rw [show (X : ℝ[X]) = (X - C β₀) + β₀ • 1 by simp [smul_eq_C_mul], map_add, map_smul,
    smul_eq_mul, show dualSeq r s β₀ α₁ γ 1 (X - C β₀) = 1 by
      simpa [polySeq_one] using hd.apply_self 1,
    show dualSeq r s β₀ α₁ γ 1 1 = 0 by simpa [polySeq_zero] using hd.apply_ne (by decide : 1 ≠ 0),
    mul_zero, add_zero]
private lemma tendsto_const_mul_zero_congr {α : Type*} {l : Filter α} {f g : α → ℝ} (c : ℝ) (hf :
    Tendsto f l (𝓝 0)) (heq : ∀ᶠ x in l, c * f x = g x) : Tendsto g l (𝓝 0) := by
  simpa only [mul_zero] using (hf.const_mul c).congr' heq
private def scriptUDeriv (x p q : ℝ) : ℝ := scriptU x p q - 2 * scriptU x p (1 + q)
private def scriptUDeriv2 (x p q : ℝ) : ℝ := scriptU x p q - 4 * scriptU x p (1 + q) + 4 * scriptU
  x p (2 + q)
private lemma hasDerivAt_scriptU_one (x p q : ℝ) (hx : 0 < x) (hp : -1 < p) : HasDerivAt (fun t ↦
    scriptU t p q) (scriptUDeriv x p q) x := by
  simpa [scriptUDeriv, one_mul] using hasDerivAt_scriptU one_pos hx hp q
private lemma hasDerivAt_scriptUDeriv (x p q : ℝ) (hx : 0 < x) (hp : -1 < p) : HasDerivAt (fun t ↦
  scriptUDeriv t p q) (scriptUDeriv2 x p q) x := ((hasDerivAt_scriptU_one x p q hx hp).sub
  ((hasDerivAt_scriptU_one x p (1 + q) hx hp).const_mul 2)).congr_deriv (by
    simp only [scriptUDeriv, scriptUDeriv2, show 1 + (1 + q) = 2 + q by ring]; ring)
private lemma scriptU_ode (x p q : ℝ) (hx : 0 < x) (hp : -1 < p) : x * scriptUDeriv2 x p q + (2 +
    p + q) * scriptUDeriv x p q + (q - p - x) * scriptU x p q = 0 := by
  have ha : 0 < 1 + p := by linarith
  have h2x : 0 < 2 * x := by positivity
  have hd_ev : deriv (realKummerU (1 + p) (2 + p + q)) =ᶠ[𝓝 (2 * x)] fun u ↦ -(1 + p) *
    realKummerU (1 + p + 1) (2 + p + q + 1) u := eventually_of_mem (isOpen_Ioi.mem_nhds h2x) fun _
    hu ↦ deriv_realKummerU ha _ hu
  have hd2 : deriv (deriv (realKummerU (1 + p) (2 + p + q))) (2 * x) = (1 + p) * (1 + p + 1) *
      realKummerU (1 + p + 2) (2 + p + q + 2) (2 * x) := by
    rw [hd_ev.deriv_eq, ((hasDerivAt_realKummerU (by linarith) _ h2x).const_mul (-(1 + p))).deriv,
      show 1 + p + 1 + 1 = 1 + p + 2 by ring,
      show 2 + p + q + 1 + 1 = 2 + p + q + 2 by ring]
    ring
  have hode := realKummerU_ode ha (2 + p + q) h2x; rw [hd2, deriv_realKummerU ha _ h2x] at hode
  simp only [scriptUDeriv2, scriptUDeriv, scriptU_def, show 2 + p + (1 + q) = 2 + p + q + 1
    by ring, show 2 + p + (2 + q) = (2 + p + q + 1) + 1 by ring]
  rw [realKummerU_add_one_second ha (2 + p + q + 1) h2x, realKummerU_add_one_second ha (2 + p + q)
    h2x, realKummerU_add_one_second (by linarith : 0 < 1 + p + 1) (2 + p + q + 1) h2x, show 1 + p
    + 1 + 1 = 1 + p + 2 by ring, show 2 + p + q + 1 + 1 = 2 + p + q + 2 by ring]
  linear_combination 2 * exp (-x) * hode
private lemma tendsto_mul_two_nhdsGT : Tendsto (fun x : ℝ ↦ 2 * x) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
    simpa using ((by fun_prop : Continuous fun x : ℝ ↦ 2 * x).tendsto 0).mono_left
      nhdsWithin_le_nhds) (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ mul_pos two_pos hx)
private lemma tendsto_nhdsLT_of_symm {f g : ℝ → ℝ} {L : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 L)) (heq :
  ∀ x < 0, g (-x) = f x) : Tendsto f (𝓝[<] 0) (𝓝 L) := (hg.comp
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
  (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) (Eventually.mono
  self_mem_nhdsWithin fun _ hx ↦ neg_pos.mpr hx))).congr' (Eventually.mono self_mem_nhdsWithin fun
  x hx ↦ heq x hx)
private lemma tendsto_atBot_of_symm {f g : ℝ → ℝ} (c : ℝ) (hg : Tendsto g atTop (𝓝 0)) (heq : ∀ x
  < 0, c * g (-x) = f x) : Tendsto f atBot (𝓝 0) := tendsto_const_mul_zero_congr c (hg.comp
  tendsto_neg_atBot_atTop) (Eventually.mono (eventually_lt_atBot 0) heq)
private lemma integrable_of_Iio_of_Ioi {f : ℝ → ℝ} (hl : IntegrableOn f (Iio 0)) (hr :
  IntegrableOn f (Ioi 0)) : Integrable f := integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸
  integrableOn_union).mpr ⟨by rwa [integrableOn_Iic_iff_integrableOn_Iio], hr⟩)
private lemma integrableOn_Iio_of_neg {f : ℝ → ℝ} (h : IntegrableOn (fun x ↦ f (-x)) (Ioi 0)) :
    IntegrableOn f (Iio 0) := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]; simpa [Function.comp_def] using h
private lemma int_scriptU_lt {p q : ℝ} (hp : -1 < p) (n : ℕ) (hpq : p + q < n) : IntegrableOn (fun
  x : ℝ ↦ x ^ n * scriptU x p q) (Ioi 0) := (integrableOn_rpow_mul_exp_mul_scriptU_Ioi (q := q)
  one_pos zero_lt_one hp (α := (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) hpq).congr_fun
  (fun _ _ ↦ by dsimp only; rw [rpow_natCast, zero_mul, exp_zero, mul_one, one_mul])
  measurableSet_Ioi
private lemma int_scriptU {p q : ℝ} (hp : -1 < p) (hpq : p + q < 0) (n : ℕ) : IntegrableOn (fun x
  : ℝ ↦ x ^ n * scriptU x p q) (Ioi 0) := int_scriptU_lt hp n
  (by linarith [Nat.cast_nonneg (α := ℝ) n])
private lemma top_scriptU {p : ℝ} (hp : -1 < p) (q : ℝ) (n : ℕ) : Tendsto (fun x : ℝ ↦ x ^ n *
    scriptU x p q) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_exp_mul_scriptU_atTop one_pos zero_lt_one hp q n
private lemma tendsto_exp_neg_nhdsGT : Tendsto (fun x : ℝ ↦ exp (-x)) (𝓝[>] 0) (𝓝 1) := by
  simpa using ((by fun_prop : Continuous fun x : ℝ ↦ exp (-x)).tendsto 0).mono_left
    nhdsWithin_le_nhds
private lemma tendsto_mul_scriptU_nhdsGT (p q : ℝ) (hp : -1 < p) (hpq : p + q < 0) : Tendsto (fun
    x : ℝ ↦ x * scriptU x p q) (𝓝[>] 0) (𝓝 0) := by
  have hU := (tendsto_mul_realKummerU_nhdsGT (by linarith : 0 < 1 + p)
    (by linarith : 2 + p + q < 2)).comp tendsto_mul_two_nhdsGT
  simpa only [mul_zero] using ((tendsto_exp_neg_nhdsGT.const_mul (1 / 2 : ℝ)).mul hU).congr fun x
    ↦ by change (1 / 2 : ℝ) * exp (-x) * ((2 * x) * _) = _; rw [scriptU_def]; ring
private lemma tendsto_scriptU_nhdsGT_of_lt (p q : ℝ) (hp : -1 < p) (hpq : p + q < -1) : Tendsto
    (fun x : ℝ ↦ scriptU x p q) (𝓝[>] 0) (𝓝 (Gamma (-1 - p - q) / Gamma (-q))) := by
  have hU := (tendsto_realKummerU_nhdsGT_of_lt_one (by linarith : 0 < 1 + p)
    (by linarith : 2 + p + q < 1)).comp tendsto_mul_two_nhdsGT
  simpa [scriptU_def, show 1 - (2 + p + q) = -1 - p - q
    by ring, show 1 + (1 + p) - (2 + p + q) = -q by ring] using tendsto_exp_neg_nhdsGT.mul hU
private lemma tendsto_scriptU_J_nhdsGT (p q : ℝ) (hp : -1 < p) (hpq : p + q ≤ -1) :
    Tendsto (fun x : ℝ ↦ x * scriptUDeriv x p q + (1 + (p + q)) * scriptU x p q)
      (𝓝[>] 0) (𝓝 (-Gamma (-p - q) / Gamma (-q))) := by
  have h1 := tendsto_mul_scriptU_nhdsGT p q hp (by linarith); rcases hpq.lt_or_eq with hlt | heq
  · have h2 : Tendsto (fun x : ℝ ↦ 2 * (x * scriptU x p (1 + q))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_mul_scriptU_nhdsGT p (1 + q) hp (by linarith)).const_mul 2
    have hG : Gamma (-p - q) = (-1 - p - q) * Gamma (-1 - p - q) := by
      rw [show -p - q = (-1 - p - q) + 1 by ring]; exact Gamma_add_one (by linarith)
    rw [show -Gamma (-p - q) / Gamma (-q) = (0 - 0) + (1 + (p + q)) *
      (Gamma (-1 - p - q) / Gamma (-q)) by rw [hG]; ring]
    exact ((h1.sub h2).add ((tendsto_scriptU_nhdsGT_of_lt p q hp hlt).const_mul
      (1 + (p + q)))).congr fun _ ↦ by simp only [scriptUDeriv]; ring
  · obtain rfl : q = -1 - p := by linarith
    have hU2 := tendsto_exp_neg_nhdsGT.mul ((tendsto_rpow_mul_realKummerU_nhdsGT
      (by linarith : 0 < 1 + p) one_lt_two).comp tendsto_mul_two_nhdsGT)
    rw [show -Gamma (-p - (-1 - p)) / Gamma (-(-1 - p)) = 0 - 1 * (Gamma (2 - 1) / Gamma (1 + p))
      by rw [show -p - (-1 - p) = 1 by ring, show (2 : ℝ) - 1 = 1 by ring, Gamma_one,
          show -(-1 - p) = 1 + p by ring]; ring]
    exact (h1.sub hU2).congr fun x ↦ by
      change x * _ - exp (-x) * ((2 * x) ^ ((2 : ℝ) - 1) * _) = _; dsimp only [scriptUDeriv]
      rw [show (2 : ℝ) - 1 = 1 by ring, rpow_one, scriptU_def, scriptU_def,
        show 2 + p + (1 + (-1 - p)) = 2 by ring, show 1 + (p + (-1 - p)) = 0 by ring]; ring
private lemma tendsto_pow_mul_scriptUDeriv_atTop (p q : ℝ) (hp : -1 < p) (k : ℝ) (n : ℕ) : Tendsto
    (fun x : ℝ ↦ x ^ n * (x * (k * scriptUDeriv x p q))) atTop (𝓝 0) := by
  simpa only [mul_zero, sub_zero] using (((top_scriptU hp q (n + 1)).sub ((top_scriptU hp (1 + q)
    (n + 1)).const_mul 2)).const_mul k).congr fun _ ↦ by simp only [scriptUDeriv, pow_succ]; ring
private theorem caseIII1_split_zero_eq_dualSeq {p q J₀ : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) {w₀ w₁ : ℝ →
    ℝ} (hw₀ : ∀ x ≠ 0, DifferentiableAt ℝ w₀ x) (hw₀' : ∀ x ≠ 0, DifferentiableAt ℝ (deriv w₀) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x ↦ x ^ n * w₀ x)) (hint₁ : ∀ n : ℕ, Integrable (fun x ↦
      x ^ n * w₁ x)) (hint_one : ∫ x : ℝ, w₀ x = 1) (hL : Tendsto (fun x ↦ x * w₀ x) (𝓝[>] 0)
      (𝓝 0) ∧ Tendsto (fun x ↦ x * w₀ x) (𝓝[<] 0) (𝓝 0)) (hJ : Tendsto (fun x ↦ x * deriv w₀ x +
      (1 + (p + q)) * w₀ x) (𝓝[>] 0) (𝓝 J₀) ∧ Tendsto (fun x ↦ x * deriv w₀ x + (1 + (p + q)) *
      w₀ x) (𝓝[<] 0) (𝓝 J₀)) (hbot₀ : ∀ n : ℕ, Tendsto (fun x ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₀' : ∀ n : ℕ, Tendsto (fun x ↦ x ^ n * (x * deriv w₀ x)) atBot (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x ↦ x ^ n * (x * deriv w₀ x)) atTop (𝓝 0))
    (hode : ∀ x ≠ 0, x * deriv (deriv w₀) x + (2 + p + q) * deriv w₀ x + (q - p - x) * w₀ x = 0)
    (hrel : ∀ x ≠ 0, 2 * p * w₁ x = x * deriv w₀ x + (1 + q - p - x) * w₀ x) :
    weightFunctional univ w₀ (fun n ↦ (hint₀ n).integrableOn) = dualSeq (-1) 0 (q - p) (-(p + q))
      (2 * q) 0 ∧ weightFunctional univ w₁ (fun n ↦ (hint₁ n).integrableOn) = dualSeq (-1) 0
      (q - p) (-(p + q)) (2 * q) 1 := by
  have hp_par := caseIII1_params p q
  have hsys := system1_of_split_zero_univ (φ := X) (ϑ := C (p + q)) (χ := -X + C (q - p))
    (ϱ := -(X - C (q - p))) (η := 2 * p) (L₀ := 0) (J₀ := J₀) natDegree_X_le
    (fun _ hx ↦ (hw₀ _ hx.ne).hasDerivAt) (fun _ hx ↦ (hw₀ _ hx.ne').hasDerivAt)
    (fun _ hx ↦ (hw₀' _ hx.ne).hasDerivAt) (fun _ hx ↦ (hw₀' _ hx.ne').hasDerivAt) hint₀ hint₁
    (by simpa only [eval_X] using hL.2) (by simpa only [eval_X] using hL.1)
    (by simpa only [eval_X, derivative_X, eval_one, eval_C] using hJ.2)
    (by simpa only [eval_X, derivative_X, eval_one, eval_C] using hJ.1) hbot₀ htop₀
    (by simpa only [eval_X] using hbot₀') (by simpa only [eval_X] using htop₀')
    (fun _ hx ↦ by
      simp only [eval_X, eval_C, eval_add, eval_neg, derivative_X, derivative_C, eval_one,
        eval_zero]; linear_combination hode _ hx.ne)
    (fun _ hx ↦ by
      simp only [eval_X, eval_C, eval_add, eval_neg, derivative_X, derivative_C, eval_one,
        eval_zero]; linear_combination hode _ hx.ne')
    (fun _ hx ↦ by
      simp only [eval_X, eval_C, eval_sub, eval_neg, derivative_X, eval_one]
      linear_combination hrel _ hx.ne)
    (fun _ hx ↦ by
      simp only [eval_X, eval_C, eval_sub, eval_neg, derivative_X, eval_one]
      linear_combination hrel _ hx.ne')
  rw [← hp_par.2.2.2.1, ← hp_par.2.2.2.2.1, ← hp_par.2.2.2.2.2, ← hp_par.1, ← hp_par.2.2.1] at hsys
  exact eq_dualSeq_of_system1 (mul_ne_zero two_ne_zero hq) (by rw [hp_par.2.1]; norm_num)
    (by rw [hp_par.1]; exact mul_ne_zero two_ne_zero hp)
    (by simp only [weightFunctional_apply, eval_one, one_mul, setIntegral_univ, hint_one]) hsys.1
    hsys.2
end SetupAndCalculus
section ModifiedTricomiCase
/-- Right-half-line modified-Tricomi integral in convergent Euler-hypergeometric form. -/
def caseIII1I1 (p q : ℝ) : ℝ := (1 / 2) * (Gamma (-p - q) / Gamma (1 - q)) * ₂F₁ 1 (-p - q) (1 -
  q) (1 / 2)
theorem caseIII1I1_def (p q) : caseIII1I1 p q = (1 / 2) * (Gamma (-p - q) / Gamma (1 - q)) * ₂F₁ 1
  (-p - q) (1 - q) (1 / 2) := by rfl
/-- Left-half-line modified-Tricomi integral `I₂(p, q) = I₁(q, p)`. -/
def caseIII1I2 (p q : ℝ) : ℝ := caseIII1I1 q p
theorem caseIII1I2_def (p q) : caseIII1I2 p q = caseIII1I1 q p := by rfl
/-- Normalization denominator `Δ(p, q)` in convergent Euler-hypergeometric form at `1 / 2`. -/
def caseIII1Delta (p q : ℝ) : ℝ := (1 / 2) * Gamma (-p - q) * (p * ₂F₁ 1 (-p - q) (1 - q) (1 / 2)
  + q * ₂F₁ 1 (-p - q) (1 - p) (1 / 2))
theorem caseIII1Delta_def (p q) : caseIII1Delta p q = (1 / 2) * Gamma (-p - q) * (p * ₂F₁ 1 (-p -
  q) (1 - q) (1 / 2) + q * ₂F₁ 1 (-p - q) (1 - p) (1 / 2)) := by rfl
/-- Right-half-line normalization constant `k₁` for `caseIII1W0`. -/
def caseIII1K1 (p q : ℝ) : ℝ := p * Gamma (1 - q) / caseIII1Delta p q
theorem caseIII1K1_def (p q) : caseIII1K1 p q = p * Gamma (1 - q) / caseIII1Delta p q := by rfl
/-- Left-half-line normalization constant `k₂` for `caseIII1W0`. -/
def caseIII1K2 (p q : ℝ) : ℝ := q * Gamma (1 - p) / caseIII1Delta p q
theorem caseIII1K2_def (p q) : caseIII1K2 p q = q * Gamma (1 - p) / caseIII1Delta p q := by rfl
/-- Repaired right-half-line constant `tildeK₁ = -q Γ(-q) / (2 Δ(p, q))` for `caseIII1W1`. -/
def caseIII1TildeK1 (p q : ℝ) : ℝ := -q * Gamma (-q) / (2 * caseIII1Delta p q)
theorem caseIII1TildeK1_def (p q) : caseIII1TildeK1 p q = -q * Gamma (-q) / (2 * caseIII1Delta p
  q) := by rfl
/-- Repaired left-half-line constant `tildeK₂ = -q Γ(-p) / (2 Δ(p, q))` for `caseIII1W1`. -/
def caseIII1TildeK2 (p q : ℝ) : ℝ := -q * Gamma (-p) / (2 * caseIII1Delta p q)
theorem caseIII1TildeK2_def (p q) : caseIII1TildeK2 p q = -q * Gamma (-p) / (2 * caseIII1Delta p
  q) := by rfl
/-- Primary modified-Tricomi weight `w₀(x)` on `ℝ` built from `scriptU` and `scriptV`. -/
def caseIII1W0 (p q x : ℝ) : ℝ := if 0 ≤ x then caseIII1K1 p q * scriptU x p q else caseIII1K2 p q
  * scriptV x q p
theorem caseIII1W0_def (p q x) : caseIII1W0 p q x = if 0 ≤ x then caseIII1K1 p q * scriptU x p q
  else caseIII1K2 p q * scriptV x q p := by rfl
@[simp] theorem caseIII1W0_apply (p q x) : caseIII1W0 p q x = if 0 ≤ x then caseIII1K1 p q *
  scriptU x p q else caseIII1K2 p q * scriptV x q p := by rfl
/-- Repaired companion modified-Tricomi weight `w₁(x)` on `ℝ`. -/
def caseIII1W1 (p q x : ℝ) : ℝ := if 0 ≤ x then caseIII1TildeK1 p q * ((1 + q - p) * scriptU x p q
  - 2 * x * scriptU x p (1 + q)) else caseIII1TildeK2 p q * ((1 + q - p - 2 * x) * scriptV x q p +
  2 * x * scriptV x q (1 + p))
theorem caseIII1W1_def (p q x) : caseIII1W1 p q x = if 0 ≤ x then caseIII1TildeK1 p q * ((1 + q -
  p) * scriptU x p q - 2 * x * scriptU x p (1 + q)) else caseIII1TildeK2 p q * ((1 + q - p - 2 *
  x) * scriptV x q p + 2 * x * scriptV x q (1 + p)) := by rfl
@[simp] theorem caseIII1W1_apply (p q x) : caseIII1W1 p q x = if 0 ≤ x then caseIII1TildeK1 p q *
  ((1 + q - p) * scriptU x p q - 2 * x * scriptU x p (1 + q)) else caseIII1TildeK2 p q * ((1 + q -
  p - 2 * x) * scriptV x q p + 2 * x * scriptV x q (1 + p)) := by rfl
private lemma caseIII1K2_eq_symm (p q : ℝ) : caseIII1K2 p q = caseIII1K1 q p := by
  simp only [caseIII1K2_def, caseIII1K1_def, caseIII1Delta_def, show -q - p = -p - q
    by ring, add_comm (p * _) (q * _)]
private lemma W0_of_pos {p q x : ℝ} (hx : 0 < x) : caseIII1W0 p q x = caseIII1K1 p q * scriptU x p
  q := by simp [hx.le]
private lemma W0_of_neg {p q x : ℝ} (hx : x < 0) : caseIII1W0 p q x = caseIII1K2 p q * scriptV x q
  p := by simp [not_le.mpr hx]
private lemma caseIII1W0_neg {p q x : ℝ} (hx : x ≠ 0) : caseIII1W0 p q x = caseIII1W0 q p (-x) :=
  hx.lt_or_gt.elim (fun h ↦ by
      simp only [W0_of_neg h, W0_of_pos (neg_pos.mpr h), caseIII1K2_eq_symm, scriptV_eq_scriptU])
    (fun h ↦ by simp only [W0_of_pos h, W0_of_neg (neg_lt_zero.mpr h), caseIII1K2_eq_symm,
      scriptV_eq_scriptU, neg_neg])
/-- Evaluation of `∫ x in Ioi 0, scriptU x p q` as `caseIII1I1 p q` under standard Lean axioms. -/
theorem integral_scriptU_Ioi {p q : ℝ} (hp : -1 < p) (hpq : p + q < 0) : ∫ x in Ioi (0 : ℝ),
    scriptU x p q = caseIII1I1 p q := by
  let g : ℝ → ℝ := fun u ↦ exp (-(1 / 2 : ℝ) * u) * realKummerU (1 + p) (2 + p + q) u
  simp_rw [show ∀ x, scriptU x p q = g (2 * x) from fun x ↦ by
    dsimp [g]; rw [scriptU_def]; congr 2; ring]
  rw [integral_comp_mul_left_Ioi g 0 two_pos, mul_zero, smul_eq_mul,
    integral_exp_neg_mul_realKummerU (a := 1 + p) (c := 2 + p + q) (z := 1 / 2) (by linarith) (by
    linarith) (by norm_num) (by norm_num), caseIII1I1_def]
  simp only [one_div]; rw [show 2 - (2 + p + q) = -p - q by ring,
    show 2 + (1 + p) - (2 + p + q) = 1 - q by ring, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, mul_assoc]
/-- Evaluation of `∫ x in Iio 0, scriptV x q p` in terms of `caseIII1I2 p q`. -/
theorem integral_scriptV_Iio {p q : ℝ} (hq : -1 < q) (hpq : p + q < 0) : ∫ x in Iio (0 : ℝ),
    scriptV x q p = caseIII1I2 p q := by
  rw [setIntegral_congr_set Iio_ae_eq_Iic]; simp_rw [scriptV_eq_scriptU]
  rw [integral_comp_neg_Iic 0 (fun u ↦ scriptU u q p), neg_zero, integral_scriptU_Ioi (p := q) (q
    := p) hq (by linarith), caseIII1I2_def]
/-- Strict positivity of `caseIII1I1 p q` for `-1 < p` and `p + q < 0`. -/
theorem caseIII1I1_pos {p q : ℝ} (hp : -1 < p) (hpq : p + q < 0) : 0 < caseIII1I1 p q := by
  rw [← integral_scriptU_Ioi hp hpq, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.mono
    (ae_restrict_mem measurableSet_Ioi) fun _ hx ↦ (scriptU_pos hx hp q).le)
    (by simpa using int_scriptU hp hpq 0), inter_eq_right.mpr fun _ hx ↦ (scriptU_pos hx hp
    q).ne']; simp [volume_Ioi]
private lemma caseIII1Delta_eq_comb {p q : ℝ} (hp0 : p < 0) (hq0 : q < 0) : caseIII1Delta p q = p
    * Gamma (1 - q) * caseIII1I1 p q + q * Gamma (1 - p) * caseIII1I1 q p := by
  simp only [caseIII1Delta_def, caseIII1I1_def, show -q - p = -p - q by ring]
  field_simp [(Gamma_pos_of_pos (by linarith : 0 < 1 - q)).ne', (Gamma_pos_of_pos
    (by linarith : 0 < 1 - p)).ne']
/-- Strict negativity of `caseIII1Delta p q` for `-1 < p < 0` and `-1 < q < 0`. -/
theorem caseIII1Delta_lt_zero {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0)
    : caseIII1Delta p q < 0 := by
  linarith [caseIII1Delta_eq_comb hp0 hq0, mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hp0
    (Gamma_pos_of_pos (by linarith : 0 < 1 - q))) (caseIII1I1_pos hp1 (q := q) (by linarith)),
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq0 (Gamma_pos_of_pos (by linarith : 0 < 1 - p)))
    (caseIII1I1_pos hq1 (q := p) (by linarith))]
/-- Nonvanishing of `caseIII1Delta p q` for `-1 < p < 0` and `-1 < q < 0`. -/
theorem caseIII1Delta_ne_zero {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0)
  : caseIII1Delta p q ≠ 0 := (caseIII1Delta_lt_zero hp1 hp0 hq1 hq0).ne
/-- Relation `tildeK₁ = k₁ / (2 p)` for `caseIII1TildeK1`. -/
theorem caseIII1TildeK1_eq_div {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) : caseIII1TildeK1 p q =
    caseIII1K1 p q / (2 * p) := by
  simp only [caseIII1TildeK1_def, caseIII1K1_def, gamma_one_sub hq, div_div]; field_simp [hp]
/-- Relation `tildeK₂ = k₂ / (2 p)` for `caseIII1TildeK2`. -/
theorem caseIII1TildeK2_eq_div {p q : ℝ} (hp : p ≠ 0) : caseIII1TildeK2 p q = caseIII1K2 p q / (2
    * p) := by
  simp only [caseIII1TildeK2_def, caseIII1K2_def, gamma_one_sub hp, div_div]; field_simp [hp]
/-- Ratio balance `k₁ / Γ(-q) = k₂ / Γ(-p)` across the origin. -/
theorem caseIII1K1_div_Gamma_eq {p q : ℝ} (hp : p < 0) (hq : q < 0) : caseIII1K1 p q / Gamma (-q)
    = caseIII1K2 p q / Gamma (-p) := by
  simp only [caseIII1K1_def, caseIII1K2_def, gamma_one_sub hq.ne, gamma_one_sub hp.ne]
  field_simp [(Gamma_pos_of_pos (neg_pos.mpr hp)).ne', (Gamma_pos_of_pos (neg_pos.mpr hq)).ne']
/-- Normalization identity `k₁ I₁(p, q) + k₂ I₂(p, q) = 1`. -/
theorem caseIII1_norm_comb {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) :
    caseIII1K1 p q * caseIII1I1 p q + caseIII1K2 p q * caseIII1I2 p q = 1 := by
  rw [caseIII1K1_def, caseIII1K2_def, caseIII1I2_def, div_mul_eq_mul_div, div_mul_eq_mul_div, ←
    add_div, ← caseIII1Delta_eq_comb hp0 hq0, div_self (caseIII1Delta_ne_zero hp1 hp0 hq1 hq0)]
private lemma hasDerivAt_caseIII1W0_Ioi {p q x : ℝ} (hp : -1 < p) (hx : x ∈ Ioi (0 : ℝ)) :
  HasDerivAt (caseIII1W0 p q) (caseIII1K1 p q * scriptUDeriv x p q) x := ((hasDerivAt_scriptU_one
  x p q hx hp).const_mul (caseIII1K1 p q)).congr_of_eventuallyEq (eventually_of_mem
  (isOpen_Ioi.mem_nhds hx) fun _ ht ↦ W0_of_pos ht)
private lemma hasDerivAt_caseIII1W0_Iio {p q x : ℝ} (hq : -1 < q) (hx : x ∈ Iio (0 : ℝ)) :
  HasDerivAt (caseIII1W0 p q) (-(caseIII1K1 q p * scriptUDeriv (-x) q p)) x :=
  (((hasDerivAt_caseIII1W0_Ioi (p := q) (q := p) hq (neg_pos.mpr hx)).comp x (hasDerivAt_id'
  x).neg).congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ (ht : _ < (0 :
  ℝ)) ↦ caseIII1W0_neg ht.ne)).congr_deriv (by ring)
private lemma deriv_W0_of_pos {p q x : ℝ} (hp : -1 < p) (hx : 0 < x) : deriv (caseIII1W0 p q) x =
  caseIII1K1 p q * scriptUDeriv x p q := (hasDerivAt_caseIII1W0_Ioi hp hx).deriv
private lemma deriv_W0_neg {p q x : ℝ} (hq : -1 < q) (hx : x < 0) : deriv (caseIII1W0 p q) x =
    -deriv (caseIII1W0 q p) (-x) := by
  rw [(hasDerivAt_caseIII1W0_Iio hq hx).deriv, deriv_W0_of_pos hq (neg_pos.mpr hx)]
private lemma hasDerivAt_deriv_caseIII1W0_Ioi {p q x : ℝ} (hp : -1 < p) (hx : x ∈ Ioi (0 : ℝ)) :
  HasDerivAt (deriv (caseIII1W0 p q)) (caseIII1K1 p q * scriptUDeriv2 x p q) x :=
  ((hasDerivAt_scriptUDeriv x p q hx hp).const_mul (caseIII1K1 p q)).congr_of_eventuallyEq
  (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦ deriv_W0_of_pos hp ht)
private lemma hasDerivAt_deriv_caseIII1W0_Iio {p q x : ℝ} (hq : -1 < q) (hx : x ∈ Iio (0 : ℝ)) :
  HasDerivAt (deriv (caseIII1W0 p q)) (caseIII1K1 q p * scriptUDeriv2 (-x) q p) x :=
  (((hasDerivAt_deriv_caseIII1W0_Ioi (p := q) (q := p) hq (neg_pos.mpr hx)).comp x (hasDerivAt_id'
  x).neg).neg.congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ ht ↦
  deriv_W0_neg hq ht)).congr_deriv (by ring)
/-- Second-order differential equation satisfied by `caseIII1W0 p q` on `ℝ \ {0}`. -/
theorem caseIII1W0_ode {p q x : ℝ} (hp : -1 < p) (hq : -1 < q) (hx : x ≠ 0) : x * deriv (deriv
  (caseIII1W0 p q)) x + (2 + p + q) * deriv (caseIII1W0 p q) x + (q - p - x) * caseIII1W0 p q x =
  0 := hx.lt_or_gt.elim (fun h ↦ by
      rw [(hasDerivAt_deriv_caseIII1W0_Iio hq h).deriv, (hasDerivAt_caseIII1W0_Iio hq h).deriv,
        caseIII1W0_neg hx, W0_of_pos (neg_pos.mpr h)]
      linear_combination -caseIII1K1 q p * scriptU_ode (-x) q p (neg_pos.mpr h) hq)
    (fun h ↦ by rw [(hasDerivAt_deriv_caseIII1W0_Ioi hp h).deriv, deriv_W0_of_pos hp h, W0_of_pos h]
                linear_combination caseIII1K1 p q * scriptU_ode x p q h hp)
/-- First-order companion relation linking `caseIII1W1 p q` and `caseIII1W0 p q` on `ℝ \ {0}`. -/
theorem caseIII1_relation {p q x : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0)
    (hx : x ≠ 0) : 2 * p * caseIII1W1 p q x = x * deriv (caseIII1W0 p q) x + (1 + q - p - x) *
    caseIII1W0 p q x := by
  rcases hx.lt_or_gt with hxlt | hxgt
  · rw [(hasDerivAt_caseIII1W0_Iio hq1 hxlt).deriv, ← caseIII1K2_eq_symm, W0_of_neg hxlt,
    caseIII1W1_apply, ite_eq_right_iff.mpr fun h ↦ absurd hxlt (not_lt.mpr h),
    caseIII1TildeK2_eq_div hp0.ne, scriptUDeriv, scriptV_eq_scriptU, scriptV_eq_scriptU]
    field_simp [hp0.ne]; ring
  · rw [deriv_W0_of_pos hp1 hxgt, W0_of_pos hxgt, caseIII1W1_apply, ite_eq_left_iff.mpr fun h ↦
      absurd hxgt.le h, caseIII1TildeK1_eq_div hp0.ne hq0.ne, scriptUDeriv]
    field_simp [hp0.ne]; ring
private lemma integrableOn_W0_Ioi {p q : ℝ} (hp : -1 < p) (hpq : p + q < 0) (n : ℕ) : IntegrableOn
  (fun x : ℝ ↦ x ^ n * caseIII1W0 p q x) (Ioi 0) := IntegrableOn.congr_fun ((int_scriptU hp hpq
  n).const_mul (caseIII1K1 p q)) (fun _ hx ↦ by rw [W0_of_pos hx]; ring) measurableSet_Ioi
/-- Polynomial-moment integrability of `caseIII1W0 p q` on `ℝ` for `-1 < p < 0`, `-1 < q < 0`. -/
theorem integrable_pow_mul_caseIII1W0 {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 :
  q < 0) (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * caseIII1W0 p q x) := integrable_of_Iio_of_Ioi
  (integrableOn_Iio_of_neg (IntegrableOn.congr_fun ((integrableOn_W0_Ioi (p := q) (q := p) hq1 (by
  linarith) n).const_mul ((-1 : ℝ) ^ n)) (fun _ (hx : (0 : ℝ) < _) ↦ by rw [caseIII1W0_neg
  (neg_ne_zero.mpr hx.ne'), neg_neg, ← mul_assoc, ← mul_pow, neg_one_mul]) measurableSet_Ioi))
  (integrableOn_W0_Ioi hp1 (by linarith) n)
/-- Polynomial-moment integrability of `caseIII1W1 p q` on `ℝ` for `-1 < p < 0`, `-1 < q < 0`. -/
theorem integrable_pow_mul_caseIII1W1 {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 :
    q < 0) (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * caseIII1W1 p q x) := by
  have hr_der (a b : ℝ) (ha : -1 < a) (hab : a + b < 0) : IntegrableOn (fun x : ℝ ↦ x ^ n * (x *
    deriv (caseIII1W0 a b) x)) (Ioi 0) := IntegrableOn.congr_fun (((int_scriptU ha hab (n +
    1)).sub ((int_scriptU_lt ha (n + 1) (q := 1 + b) (by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul 2)).const_mul (caseIII1K1 a b))
    (fun x (hx : 0 < x) ↦ by
      change caseIII1K1 a b * (_ - 2 * _) = _
      rw [deriv_W0_of_pos ha hx, scriptUDeriv, pow_succ]; ring) measurableSet_Ioi
  have hder : Integrable (fun x : ℝ ↦ x ^ n * (x * deriv (caseIII1W0 p q) x)) :=
    integrable_of_Iio_of_Ioi (integrableOn_Iio_of_neg (IntegrableOn.congr_fun ((hr_der q p hq1
    (by linarith)).const_mul ((-1 : ℝ) ^ n)) (fun x (hx : 0 < x) ↦ by
        rw [deriv_W0_neg hq1 (neg_lt_zero.mpr hx), neg_neg, ← mul_assoc, ← mul_pow, neg_one_mul]
        ring) measurableSet_Ioi)) (hr_der p q hp1 (by linarith))
  have hw0 := integrable_pow_mul_caseIII1W0 hp1 hp0 hq1 hq0
  refine (((hder.add ((hw0 n).const_mul (1 + q - p))).sub (hw0 (n + 1))).const_mul (2 *
    p)⁻¹).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x (hx : x ≠ 0)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [pow_succ, inv_mul_eq_iff_eq_mul₀ (mul_ne_zero two_ne_zero hp0.ne)]
  linear_combination x ^ n * (caseIII1_relation hp1 hp0 hq1 hq0 hx).symm
/-- Unit total integral `∫ x : ℝ, caseIII1W0 p q x = 1` for `-1 < p < 0`, `-1 < q < 0`. -/
theorem integral_caseIII1W0 {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0) :
    ∫ x : ℝ, caseIII1W0 p q x = 1 := by
  have hint : Integrable (caseIII1W0 p q) := (integrable_pow_mul_caseIII1W0 hp1 hp0 hq1 hq0
    0).congr (Eventually.of_forall fun _ ↦ by simp only [pow_zero, one_mul])
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)), setIntegral_union (Iic_disjoint_Ioi
    le_rfl) measurableSet_Ioi hint.integrableOn hint.integrableOn, ← setIntegral_congr_set
    Iio_ae_eq_Iic, setIntegral_congr_fun measurableSet_Iio fun _ hx ↦ W0_of_neg hx,
    setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ W0_of_pos hx, integral_const_mul,
    integral_const_mul, integral_scriptV_Iio hq1 (by linarith), integral_scriptU_Ioi hp1 (by
    linarith), add_comm]
  exact caseIII1_norm_comb hp1 hp0 hq1 hq0
private lemma tendsto_mul_W0_Ioi {p q : ℝ} (hp : -1 < p) (hpq : p + q < 0) : Tendsto (fun x : ℝ ↦
  x * caseIII1W0 p q x) (𝓝[>] 0) (𝓝 0) := tendsto_const_mul_zero_congr (caseIII1K1 p q)
  (tendsto_mul_scriptU_nhdsGT p q hp hpq) (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ by
    rw [W0_of_pos hx]; ring)
/-- Vanishing of `x * caseIII1W0 p q x` at `0±` when `-1 < p < 0`, `-1 < q < 0`. -/
theorem tendsto_mul_caseIII1W0_zero {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q
  < 0) : Tendsto (fun x : ℝ ↦ x * caseIII1W0 p q x) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (fun x : ℝ ↦ x *
  caseIII1W0 p q x) (𝓝[<] 0) (𝓝 0) := ⟨tendsto_mul_W0_Ioi hp1 (by linarith),
  tendsto_const_mul_zero_congr (-1) (tendsto_nhdsLT_of_symm (tendsto_mul_W0_Ioi (p := q) (q := p)
  hq1 (by linarith)) fun x hx ↦ by rw [← caseIII1W0_neg hx.ne]) (Eventually.of_forall fun _ ↦
  by ring)⟩
private lemma tendsto_caseIII1W0_J_zero {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0
    : q < 0) (hpq : p + q ≤ -1) : Tendsto (fun x : ℝ ↦ x * deriv (caseIII1W0 p q) x + (1 + (p +
    q)) * caseIII1W0 p q x) (𝓝[>] 0) (𝓝 (-(caseIII1K1 p q / Gamma (-q)) * Gamma (-p - q))) ∧
    Tendsto (fun x : ℝ ↦ x * deriv (caseIII1W0 p q) x + (1 + (p + q)) * caseIII1W0 p q x) (𝓝[<] 0)
    (𝓝 (-(caseIII1K1 p q / Gamma (-q)) * Gamma (-p - q))) := by
  have hJr (a b : ℝ) (ha : -1 < a) (hab : a + b ≤ -1) : Tendsto (fun x : ℝ ↦ x * deriv (caseIII1W0
    a b) x + (1 + (a + b)) * caseIII1W0 a b x) (𝓝[>] 0) (𝓝 (-(caseIII1K1 a b / Gamma (-b)) * Gamma
    (-a - b))) := by
    rw [show -(caseIII1K1 a b / Gamma (-b)) * Gamma (-a - b) = caseIII1K1 a b * (-Gamma (-a - b) /
      Gamma (-b)) by ring]
    exact ((tendsto_scriptU_J_nhdsGT a b ha hab).const_mul (caseIII1K1 a b)).congr'
      (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ by
        dsimp only; rw [deriv_W0_of_pos ha hx, W0_of_pos hx]; ring)
  refine ⟨hJr p q hp1 hpq, ?_⟩
  have hbal := caseIII1K1_div_Gamma_eq hp0 hq0; rw [caseIII1K2_eq_symm] at hbal
  rw [show -(caseIII1K1 p q / Gamma (-q)) * Gamma (-p - q) = -(caseIII1K1 q p / Gamma (-p)) *
    Gamma (-q - p) by rw [hbal, show -q - p = -p - q by ring]]
  exact tendsto_nhdsLT_of_symm (hJr q p hq1 (by linarith)) fun x hx ↦ by
    rw [deriv_W0_neg hq1 hx, caseIII1W0_neg hx.ne]; ring
private theorem caseIII1_eq_dualSeq_of_le {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q)
    (hq0 : q < 0) (hpq : p + q ≤ -1) : weightFunctional univ (caseIII1W0 p q) (fun n ↦
    (integrable_pow_mul_caseIII1W0 hp1 hp0 hq1 hq0 n).integrableOn) = dualSeq (-1) 0 (q - p) (-(p
    + q)) (2 * q) 0 ∧ weightFunctional univ (caseIII1W1 p q) (fun n ↦
    (integrable_pow_mul_caseIII1W1 hp1 hp0 hq1 hq0 n).integrableOn) = dualSeq (-1) 0 (q - p) (-(p
    + q)) (2 * q) 1 := by
  have htop_r (a b : ℝ) (ha : -1 < a) (n : ℕ) : Tendsto (fun x : ℝ ↦ x ^ n * caseIII1W0 a b x)
    atTop (𝓝 0) := tendsto_const_mul_zero_congr (caseIII1K1 a b) (top_scriptU ha b n)
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ hx ↦ by rw [W0_of_pos hx]; ring)
  have htop'_r (a b : ℝ) (ha : -1 < a) (n : ℕ) : Tendsto (fun x : ℝ ↦ x ^ n * (x * deriv
    (caseIII1W0 a b) x)) atTop (𝓝 0) := (tendsto_pow_mul_scriptUDeriv_atTop a b ha (caseIII1K1 a
    b) n).congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ hx ↦ by
        dsimp only; rw [deriv_W0_of_pos ha hx])
  exact caseIII1_split_zero_eq_dualSeq hp0.ne hq0.ne (fun _ hx ↦ hx.lt_or_gt.elim (fun h ↦
    (hasDerivAt_caseIII1W0_Iio hq1 h).differentiableAt) (fun h ↦ (hasDerivAt_caseIII1W0_Ioi hp1
    h).differentiableAt)) (fun _ hx ↦ hx.lt_or_gt.elim (fun h ↦ (hasDerivAt_deriv_caseIII1W0_Iio
    hq1 h).differentiableAt) (fun h ↦ (hasDerivAt_deriv_caseIII1W0_Ioi hp1 h).differentiableAt))
    (integrable_pow_mul_caseIII1W0 hp1 hp0 hq1 hq0) (integrable_pow_mul_caseIII1W1 hp1 hp0 hq1
    hq0) (integral_caseIII1W0 hp1 hp0 hq1 hq0) (tendsto_mul_caseIII1W0_zero hp1 hp0 hq1 hq0)
    (tendsto_caseIII1W0_J_zero hp1 hp0 hq1 hq0 hpq) (fun n ↦ tendsto_atBot_of_symm ((-1 : ℝ) ^ n)
    (htop_r q p hq1 n) fun _ hx ↦ by
      rw [← caseIII1W0_neg hx.ne, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]) (htop_r p q hp1)
    (fun n ↦ tendsto_atBot_of_symm ((-1 : ℝ) ^ n) (htop'_r q p hq1 n) fun _ hx ↦ by
      rw [deriv_W0_neg hq1 hx, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]; ring)
    (htop'_r p q hp1) (fun _ hx ↦ caseIII1W0_ode hp1 hq1 hx)
    (fun _ hx ↦ caseIII1_relation hp1 hp0 hq1 hq0 hx)
private lemma tendsto_W0_Ioi {p q : ℝ} (hp : -1 < p) (hpq : p + q < -1) : Tendsto (caseIII1W0 p q)
    (𝓝[>] 0) (𝓝 (caseIII1K1 p q * Gamma (-1 - p - q) / Gamma (-q))) := by
  rw [show caseIII1K1 p q * Gamma (-1 - p - q) / Gamma (-q) = caseIII1K1 p q * (Gamma (-1 - p - q)
    / Gamma (-q)) by ring]
  exact ((tendsto_scriptU_nhdsGT_of_lt p q hp hpq).const_mul (caseIII1K1 p q)).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ (W0_of_pos hx).symm)
/-- Matching finite origin limits `w₀(0⁺) = w₀(0⁻)` when `-2 < p + q < -1`. -/
theorem tendsto_caseIII1W0_zero {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q <
    0) (hpq1 : p + q < -1) : Tendsto (caseIII1W0 p q) (𝓝[>] 0) (𝓝 (caseIII1K1 p q * Gamma (-1 - p
    - q) / Gamma (-q))) ∧ Tendsto (caseIII1W0 p q) (𝓝[<] 0) (𝓝 (caseIII1K1 p q * Gamma (-1 - p -
    q) / Gamma (-q))) := by
  refine ⟨tendsto_W0_Ioi hp1 hpq1, ?_⟩
  have hbal := caseIII1K1_div_Gamma_eq hp0 hq0; rw [caseIII1K2_eq_symm] at hbal
  rw [show caseIII1K1 p q * Gamma (-1 - p - q) / Gamma (-q) = caseIII1K1 q p * Gamma (-1 - q - p)
    / Gamma (-p) by rw [show -1 - q - p = -1 - p - q by ring, mul_div_right_comm, hbal]; ring]
  exact tendsto_nhdsLT_of_symm (tendsto_W0_Ioi hq1 (by linarith)) fun _ hx ↦ (caseIII1W0_neg
    hx.ne).symm
/-- Vanishing of `x * deriv (caseIII1W0 p q) x` at `0±` when `p + q < -1` and `p, q ∈ (-1, 0)`. -/
theorem tendsto_mul_deriv_caseIII1W0_zero {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q)
    (hq0 : q < 0) (hpq1 : p + q < -1) : Tendsto (fun x : ℝ ↦ x * deriv (caseIII1W0 p q) x) (𝓝[>]
    0) (𝓝 0) ∧ Tendsto (fun x : ℝ ↦ x * deriv (caseIII1W0 p q) x) (𝓝[<] 0) (𝓝 0) := by
  have hJ := tendsto_caseIII1W0_J_zero hp1 hp0 hq1 hq0 hpq1.le
  have hW := tendsto_caseIII1W0_zero hp1 hp0 hq1 hq0 hpq1
  have h0 : -(caseIII1K1 p q / Gamma (-q)) * Gamma (-p - q) - (1 + (p + q)) * (caseIII1K1 p q *
    Gamma (-1 - p - q) / Gamma (-q)) = 0 := by
    rw [show -p - q = (-1 - p - q) + 1 by ring, Gamma_add_one (by linarith)]; ring
  exact ⟨by simpa only [h0] using (hJ.1.sub (hW.1.const_mul (1 + (p + q)))).congr fun _ ↦ by ring,
    by simpa only [h0] using (hJ.2.sub (hW.2.const_mul (1 + (p + q)))).congr fun _ ↦ by ring⟩
/-- Dual-sequence match for `(caseIII1W0 p q, caseIII1W1 p q)` under standard Lean axioms. -/
theorem caseIII1_eq_dualSeq {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0)
  (hpq1 : p + q < -1) : weightFunctional univ (caseIII1W0 p q) (fun n ↦
  (integrable_pow_mul_caseIII1W0 hp1 hp0 hq1 hq0 n).integrableOn) = dualSeq (-1) 0 (q - p) (-(p +
  q)) (2 * q) 0 ∧ weightFunctional univ (caseIII1W1 p q) (fun n ↦ (integrable_pow_mul_caseIII1W1
  hp1 hp0 hq1 hq0 n).integrableOn) = dualSeq (-1) 0 (q - p) (-(p + q)) (2 * q) 1 :=
  caseIII1_eq_dualSeq_of_le hp1 hp0 hq1 hq0 hpq1.le
/-- `2`-orthogonality for `(caseIII1W0 p q, caseIII1W1 p q)` under standard Lean axioms. -/
theorem caseIII1_isDOrthogonal {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q) (hq0 : q < 0)
  (hpq1 : p + q < -1) : IsDOrthogonal 2 (polySeq (-1) 0 (q - p) (-(p + q)) (2 * q))
  ![weightFunctional univ (caseIII1W0 p q) fun n ↦ (integrable_pow_mul_caseIII1W0 hp1 hp0 hq1 hq0
  n).integrableOn, weightFunctional univ (caseIII1W1 p q) fun n ↦ (integrable_pow_mul_caseIII1W1
  hp1 hp0 hq1 hq0 n).integrableOn] :=
  let ⟨hu₀, hu₁⟩ := caseIII1_eq_dualSeq hp1 hp0 hq1 hq0 hpq1
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ (gammaCoeff_caseIII1_ne_zero hp0 hq0)
/-- Counterexample to un-negated companion constants `+q Γ(-q) / (2 Δ)` and `+q Γ(-p) / (2 Δ)`
under standard Lean axioms: the resulting weight equals `-caseIII1W1 p q`, fails the companion
relation on `(0, ∞)`, maps `X` to `-1`, and violates the dual system. -/
theorem caseIII1_tildeK_sign_erratum {p q : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (hq1 : -1 < q)
    (hq0 : q < 0) (hpq1 : p + q < -1) :
    let w₁_bad : ℝ → ℝ := fun x ↦ if 0 ≤ x then (q * Gamma (-q) / (2 * caseIII1Delta p q)) *
        ((1 + q - p) * scriptU x p q - 2 * x * scriptU x p (1 + q))
      else (q * Gamma (-p) / (2 * caseIII1Delta p q)) *
        ((1 + q - p - 2 * x) * scriptV x q p + 2 * x * scriptV x q (1 + p))
    let u₀ := weightFunctional univ (caseIII1W0 p q)
      fun n ↦ (integrable_pow_mul_caseIII1W0 hp1 hp0 hq1 hq0 n).integrableOn
    let u₁_bad := weightFunctional univ w₁_bad fun n ↦
      ((integrable_pow_mul_caseIII1W1 hp1 hp0 hq1 hq0 n).neg.congr (Eventually.of_forall fun x ↦ by
        simp only [w₁_bad, Pi.neg_apply, caseIII1W1_apply, caseIII1TildeK1_def, caseIII1TildeK2_def]
        split_ifs <;> ring)).integrableOn
    (∀ x, w₁_bad x = -caseIII1W1 p q x) ∧ (∃ x ∈ Ioi (0 : ℝ), 2 * p * w₁_bad x ≠
      x * deriv (caseIII1W0 p q) x + (1 + q - p - x) * caseIII1W0 p q x) ∧ u₁_bad X = -1 ∧
      u₁_bad ≠ dualSeq (-1) 0 (q - p) (-(p + q)) (2 * q) 1 ∧ etaParam (-1) (-(p + q)) (2 * q) •
      u₁_bad ≠ distributionalDeriv (leftMulFunctional (phiPoly (-1) 0 (q - p) (-(p + q)) (2 * q))
      u₀) + leftMulFunctional (varrhoPoly (-1) 0 (q - p)) u₀ := by
  intro w₁_bad u₀ u₁_bad; have hp_par := caseIII1_params p q
  have hw_eq (x : ℝ) : w₁_bad x = -caseIII1W1 p q x := by
    simp only [w₁_bad, caseIII1W1_apply, caseIII1TildeK1_def, caseIII1TildeK2_def]; split_ifs <;>
      ring
  let u₁ := weightFunctional univ (caseIII1W1 p q)
    fun n ↦ (integrable_pow_mul_caseIII1W1 hp1 hp0 hq1 hq0 n).integrableOn
  have hu_eq := caseIII1_eq_dualSeq hp1 hp0 hq1 hq0 hpq1
  have hsys := (system1_dualSeq (-1 : ℝ) 0 (q - p) (-(p + q)) (2 * q) (by linarith)
    (by rw [hp_par.2.1]; norm_num)).2; rw [← hu_eq.1, ← hu_eq.2] at hsys
  have hu₁_X : u₁ X = 1 := by
    dsimp only [u₁]; rw [hu_eq.2]; exact dualSeq_one_apply_X (-1) 0 (q - p) (-(p + q)) (2 * q)
  have hu₁_bad_X : u₁_bad X = -1 := by
    rw [show u₁_bad = -u₁ from LinearMap.ext fun _ ↦ by simp only [u₁_bad, u₁, LinearMap.neg_apply,
      weightFunctional_apply, hw_eq, mul_neg, integral_neg], LinearMap.neg_apply, hu₁_X]
  have hex : ∃ x ∈ Ioi (0 : ℝ), 2 * p * w₁_bad x ≠ x * deriv (caseIII1W0 p q) x +
      (1 + q - p - x) * caseIII1W0 p q x := by
    by_contra hall; push Not at hall
    have hlim := (((tendsto_mul_deriv_caseIII1W0_zero hp1 hp0 hq1 hq0 hpq1).1).add
      ((tendsto_W0_Ioi hp1 hpq1).const_mul (1 + q - p))).sub
      (tendsto_mul_W0_Ioi (q := q) hp1 (by linarith))
    have h0 := tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0 : ℝ))).congr'
      (Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
        have h1 := hall x hx; rw [hw_eq, mul_neg] at h1; dsimp only
        linear_combination (1 / 2) * (h1 + caseIII1_relation hp1 hp0 hq1 hq0 hx.ne')))
    have hk1 : 0 < caseIII1K1 p q := caseIII1K1_def p q ▸
      div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hp0 (Gamma_pos_of_pos (by linarith)))
        (caseIII1Delta_lt_zero hp1 hp0 hq1 hq0)
    linarith [mul_pos (by linarith : 0 < 1 + q - p) (div_pos (mul_pos hk1 (Gamma_pos_of_pos
      (by linarith : 0 < -1 - p - q))) (Gamma_pos_of_pos (by linarith : 0 < -q)))]
  refine ⟨hw_eq, hex, hu₁_bad_X, fun heq ↦ ?_, fun hbad ↦ ?_⟩
  · have h := congrArg (· X) heq; rw [hu₁_bad_X, dualSeq_one_apply_X] at h; norm_num at h
  · have h := congrArg (· X) (hbad.trans hsys.symm); simp only [LinearMap.smul_apply, smul_eq_mul,
      hp_par.1, hu₁_bad_X] at h; change 2 * p * -1 = 2 * p * u₁ X at h; rw [hu₁_X] at h; linarith
end ModifiedTricomiCase
section DiracImpossibilityAndLogCase
/-- Half-line polynomial-moment integrability for `k * scriptU x p q` on `(0, ∞)`. -/
theorem integrableOn_pow_mul_const_mul_scriptU_Ioi {p q : ℝ} (hp : -1 < p) (hpq : p + q < 0) (k :
  ℝ) (n : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ n * (k * scriptU x p q)) (Ioi 0) :=
  IntegrableOn.congr_fun ((int_scriptU hp hpq n).const_mul k) (fun _ _ ↦ by ring)
  measurableSet_Ioi
/-- Half-line Dirac impossibility under standard Lean axioms: for `-1 < p` and `p + q ≤ -1`, any
`u₀ = ∫_(0, ∞) (·) k scriptU dx + λ₀ δ₀` solving `(φ u₀)'' + (ϑ u₀)' + χ u₀ = 0` is zero. -/
theorem caseIII1_dirac_Ioi_eq_zero_of_diff_eq {p q : ℝ} (hp : -1 < p) (hpq : p + q ≤ -1) (k lam₀ :
  ℝ) (hdiff :
      let u₀ := diracIntegralFunctional (Ioi 0) (fun x ↦ k * scriptU x p q)
        (integrableOn_pow_mul_const_mul_scriptU_Ioi hp (by linarith) k) lam₀
      distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly (-1) 0 (q - p) (-(p +
        q)) (2 * q)) u₀)) + distributionalDeriv (leftMulFunctional (varthetaPoly 0 (q - p) (-(p +
        q))) u₀) + leftMulFunctional (chiPoly (q - p)) u₀ = 0) : lam₀ = 0 ∧ k = 0 := by
  have hp_par := caseIII1_params p q
  have heval (f : ℝ[X]) : k * ((-Gamma (-p - q) / Gamma (-q)) * f.eval 0) + lam₀ * (-(p + q) *
    f.derivative.eval 0 + (q - p) * f.eval 0) = 0 := by
    have hf_eq := DFunLike.congr_fun hdiff f
    rw [LinearMap.zero_apply, system1_diff_eq_eval, diracIntegralFunctional_apply, hp_par.2.2.1,
      hp_par.2.2.2.1, hp_par.2.2.2.2.1] at hf_eq
    have hderiv_H : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ ↦ t * scriptU t p q *
      f.derivative.eval t - (t * scriptUDeriv t p q + (1 + (p + q)) * scriptU t p q) * f.eval t)
      ((FPoly X (C (p + q)) (-X + C (q - p)) f).eval x * scriptU x p q) x := fun x hx ↦ by
        have hdw₀ := hasDerivAt_scriptU_one x p q hx hp
        convert (((hasDerivAt_id' x).mul hdw₀).mul (f.derivative.hasDerivAt x)).sub
          ((((hasDerivAt_id' x).mul (hasDerivAt_scriptUDeriv x p q hx hp)).add (hdw₀.const_mul (1
          + (p + q)))).mul (f.hasDerivAt x)) using 1
        simp only [FPoly_eval, Pi.mul_apply, Pi.add_apply, eval_X, eval_C, eval_add, eval_neg]
        linear_combination f.eval x * scriptU_ode x p q hx hp
    have h0R := ((tendsto_mul_scriptU_nhdsGT p q hp (by linarith)).mul ((continuousAt_poly_eval
      f.derivative 0).tendsto.mono_left nhdsWithin_le_nhds)).sub ((tendsto_scriptU_J_nhdsGT p q hp
      hpq).mul ((continuousAt_poly_eval f 0).tendsto.mono_left nhdsWithin_le_nhds))
    have htopH : Tendsto (fun t : ℝ ↦ t * scriptU t p q * f.derivative.eval t - (t * scriptUDeriv
      t p q + (1 + (p + q)) * scriptU t p q) * f.eval t) atTop (𝓝 0) := by
      simpa only [sub_zero] using ((tendsto_eval_mul_zero_of_pow (top_scriptU hp q) (X *
        f.derivative - C (1 + (p + q)) * f)).sub (tendsto_eval_mul_zero_of_pow
        (tendsto_pow_mul_scriptUDeriv_atTop p q hp 1) f)).congr fun _ ↦ by
            simp only [eval_sub, eval_mul, eval_X, eval_C, one_mul]; ring
    have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero hderiv_H (integrableOn_eval_mul (int_scriptU
      hp (by linarith)) _) h0R htopH
    simp_rw [mul_left_comm _ k] at hf_eq; rw [integral_const_mul, hI] at hf_eq
    simp only [FPoly_eval, eval_X, eval_C, eval_add, eval_neg] at hf_eq; linarith
  have hlam₀ : lam₀ = 0 := by
    have hX := heval X; simp only [eval_X, derivative_X, eval_one, mul_zero, add_zero] at hX
    exact (mul_eq_zero.mp (by linarith : lam₀ * -(p + q) = 0)).resolve_right (by linarith)
  refine ⟨hlam₀, ?_⟩; have h1 := heval 1; rw [hlam₀] at h1
  simp only [eval_one, derivative_one, eval_zero, mul_one, zero_mul, add_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_right (div_ne_zero (neg_ne_zero.mpr (Gamma_pos_of_pos (by
    linarith)).ne') (Gamma_pos_of_pos (by linarith)).ne')
/-- No half-line `k * scriptU + λ₀ δ₀` functional is `dualSeq 0` for `-1 < p`, `p + q ≤ -1`. -/
theorem caseIII1_dirac_Ioi_ne_dualSeq_zero {p q : ℝ} (hp : -1 < p) (hpq : p + q ≤ -1) (k lam₀ : ℝ)
  : diracIntegralFunctional (Ioi 0) (fun x ↦ k * scriptU x p q)
  (integrableOn_pow_mul_const_mul_scriptU_Ioi hp (by linarith) k) lam₀ ≠ dualSeq (-1) 0 (q - p)
  (-(p + q)) (2 * q) 0 := fun heq ↦ by
  have hsys := (system1_dualSeq (-1 : ℝ) 0 (q - p) (-(p + q)) (2 * q) (by linarith) (by
    rw [(caseIII1_params p q).2.1]; norm_num)).1; rw [← heq] at hsys
  obtain ⟨rfl, rfl⟩ := caseIII1_dirac_Ioi_eq_zero_of_diff_eq hp hpq k lam₀ hsys
  have h1 := DFunLike.congr_fun heq 1
  have hd1 : dualSeq (-1 : ℝ) 0 (q - p) (-(p + q)) (2 * q) 0 1 = 1 := by
    simpa [polySeq_zero] using (isDualSeq_dualSeq (-1) 0 (q - p) (-(p + q)) (2 * q)).apply_self 0
  rw [diracIntegralFunctional_apply, hd1] at h1; simp at h1
/-- Repaired full-line primary weight `w₀(x)` on `ℝ` for `1 + p + q = 0` (`q = -1 - p`). -/
def caseIII1LogW0 (p x : ℝ) : ℝ := caseIII1W0 p (-1 - p) x
theorem caseIII1LogW0_def (p x) : caseIII1LogW0 p x = caseIII1W0 p (-1 - p) x := by rfl
@[simp] theorem caseIII1LogW0_apply (p x) : caseIII1LogW0 p x = caseIII1W0 p (-1 - p) x := by rfl
/-- Repaired full-line companion weight `w₁(x)` on `ℝ` for `1 + p + q = 0` (`q = -1 - p`). -/
def caseIII1LogW1 (p x : ℝ) : ℝ := caseIII1W1 p (-1 - p) x
theorem caseIII1LogW1_def (p x) : caseIII1LogW1 p x = caseIII1W1 p (-1 - p) x := by rfl
@[simp] theorem caseIII1LogW1_apply (p x) : caseIII1LogW1 p x = caseIII1W1 p (-1 - p) x := by rfl
/-- Finite matching origin limits `-k₁ / Γ(1 + p)` of `x * deriv (caseIII1LogW0 p) x` at `0±`. -/
theorem tendsto_mul_deriv_caseIII1LogW0_zero {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) : Tendsto (fun x
    : ℝ ↦ x * deriv (caseIII1LogW0 p) x) (𝓝[>] 0) (𝓝 (-caseIII1K1 p (-1 - p) / Gamma (1 + p))) ∧
    Tendsto (fun x : ℝ ↦ x * deriv (caseIII1LogW0 p) x) (𝓝[<] 0) (𝓝 (-caseIII1K1 p (-1 - p) /
    Gamma (1 + p))) := by
  have hJ := tendsto_caseIII1W0_J_zero hp1 hp0 (q := -1 - p) (by linarith) (by linarith) (by
    linarith)
  have hcongr : ∀ x, x * deriv (caseIII1W0 p (-1 - p)) x + (1 + (p + (-1 - p))) * caseIII1W0 p (-1
    - p) x = x * deriv (caseIII1LogW0 p) x := fun _ ↦ by
    rw [funext (caseIII1LogW0_def p), show 1 + (p + (-1 - p)) = 0 by ring, zero_mul, add_zero]
  rw [show -(caseIII1K1 p (-1 - p) / Gamma (-(-1 - p))) * Gamma (-p - (-1 - p)) = -caseIII1K1 p
    (-1 - p) / Gamma (1 + p) by
      rw [show -p - (-1 - p) = 1 by ring, Gamma_one, show -(-1 - p) = 1 + p by ring]; ring] at hJ
  exact ⟨hJ.1.congr hcongr, hJ.2.congr hcongr⟩
/-- Polynomial-moment integrability of `caseIII1LogW0 p` on `ℝ` for `-1 < p < 0`. -/
theorem integrable_pow_mul_caseIII1LogW0 {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (n : ℕ) : Integrable
  (fun x : ℝ ↦ x ^ n * caseIII1LogW0 p x) := integrable_pow_mul_caseIII1W0 hp1 hp0 (by linarith)
  (by linarith) n
/-- Polynomial-moment integrability of `caseIII1LogW1 p` on `ℝ` for `-1 < p < 0`. -/
theorem integrable_pow_mul_caseIII1LogW1 {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) (n : ℕ) : Integrable
  (fun x : ℝ ↦ x ^ n * caseIII1LogW1 p x) := integrable_pow_mul_caseIII1W1 hp1 hp0 (by linarith)
  (by linarith) n
/-- Unit total integral `∫ x : ℝ, caseIII1LogW0 p x = 1` for `-1 < p < 0`. -/
theorem integral_caseIII1LogW0 {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) : ∫ x : ℝ, caseIII1LogW0 p x =
  1 := integral_caseIII1W0 hp1 hp0 (by linarith) (by linarith)
/-- Dual-sequence match for `(caseIII1LogW0 p, caseIII1LogW1 p)` under standard Lean axioms. -/
theorem caseIII1Log_eq_dualSeq {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) : weightFunctional univ
    (caseIII1LogW0 p) (fun n ↦ (integrable_pow_mul_caseIII1LogW0 hp1 hp0 n).integrableOn) =
    dualSeq (-1) 0 (-1 - 2 * p) 1 (-2 * (1 + p)) 0 ∧ weightFunctional univ (caseIII1LogW1 p) (fun
    n ↦ (integrable_pow_mul_caseIII1LogW1 hp1 hp0 n).integrableOn) = dualSeq (-1) 0 (-1 - 2 * p) 1
    (-2 * (1 + p)) 1 := by
  simpa only [show caseIII1LogW0 p = caseIII1W0 p (-1 - p) from funext (caseIII1LogW0_def p),
    show caseIII1LogW1 p = caseIII1W1 p (-1 - p) from funext (caseIII1LogW1_def p),
    show (-1 - p) - p = -1 - 2 * p by ring, show -(p + (-1 - p)) = (1 : ℝ) by ring,
    show 2 * (-1 - p) = -2 * (1 + p) by ring] using
    caseIII1_eq_dualSeq_of_le hp1 hp0 (q := -1 - p) (by linarith) (by linarith) (by linarith)
/-- `2`-orthogonality for `(caseIII1LogW0 p, caseIII1LogW1 p)` under standard Lean axioms. -/
theorem caseIII1Log_isDOrthogonal {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0) : IsDOrthogonal 2 (polySeq
  (-1) 0 (-1 - 2 * p) 1 (-2 * (1 + p))) ![weightFunctional univ (caseIII1LogW0 p) fun n ↦
  (integrable_pow_mul_caseIII1LogW0 hp1 hp0 n).integrableOn, weightFunctional univ (caseIII1LogW1
  p) fun n ↦ (integrable_pow_mul_caseIII1LogW1 hp1 hp0 n).integrableOn] :=
  let ⟨hu₀, hu₁⟩ := caseIII1Log_eq_dualSeq hp1 hp0
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ fun k hk ↦ by
    simpa only [show -(p + (-1 - p)) = (1 : ℝ) by ring, show 2 * (-1 - p) = -2 * (1 + p) by ring]
      using gammaCoeff_caseIII1_ne_zero hp0 (q := -1 - p) (by linarith) k hk
end DiracImpossibilityAndLogCase
section BilateralExponentialCase
/-- Bilateral Laplace weight `w₀(x) = (1 / 2) exp(-|x|)` on `ℝ` for `p = q = -1`. -/
def caseIII1ExpW0 (x : ℝ) : ℝ := (1 / 2) * exp (-|x|)
theorem caseIII1ExpW0_def (x) : caseIII1ExpW0 x = (1 / 2) * exp (-|x|) := by rfl
@[simp] theorem caseIII1ExpW0_apply (x) : caseIII1ExpW0 x = (1 / 2) * exp (-|x|) := by rfl
/-- Companion bilateral exponential weight `w₁(x)` on `ℝ` for `p = q = -1`. -/
def caseIII1ExpW1 (x : ℝ) : ℝ := if 0 ≤ x then -(1 / 4) * (1 - 2 * x) * exp (-x) else -(1 / 4) *
  exp x
theorem caseIII1ExpW1_def (x) : caseIII1ExpW1 x = if 0 ≤ x then -(1 / 4) * (1 - 2 * x) * exp (-x)
  else -(1 / 4) * exp x := by rfl
@[simp] theorem caseIII1ExpW1_apply (x) : caseIII1ExpW1 x = if 0 ≤ x then -(1 / 4) * (1 - 2 * x) *
  exp (-x) else -(1 / 4) * exp x := by rfl
private lemma hasDerivAt_expW0_Ioi {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) : HasDerivAt caseIII1ExpW0
  (-caseIII1ExpW0 x) x := (((hasDerivAt_id' x).neg.exp.const_mul (1 / 2 :
  ℝ)).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun _ ht ↦
  by simp [abs_of_pos ht])).congr_deriv (by simp [abs_of_pos hx])
private lemma hasDerivAt_expW0_Iio {x : ℝ} (hx : x ∈ Iio (0 : ℝ)) : HasDerivAt caseIII1ExpW0
  (caseIII1ExpW0 x) x := (((hasDerivAt_id' x).exp.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
  (eventually_of_mem (isOpen_Iio.mem_nhds hx) fun _ ht ↦ by simp [abs_of_neg ht])).congr_deriv (by
  simp [abs_of_neg hx])
private lemma hasDerivAt_deriv_expW0 {x : ℝ} (hx : x ≠ 0) : HasDerivAt (deriv caseIII1ExpW0)
  (caseIII1ExpW0 x) x := hx.lt_or_gt.elim (fun h ↦ (hasDerivAt_expW0_Iio h).congr_of_eventuallyEq
  (eventually_of_mem (isOpen_Iio.mem_nhds h) fun _ ht ↦ (hasDerivAt_expW0_Iio ht).deriv)) (fun h ↦
  ((hasDerivAt_expW0_Ioi h).neg.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds h)
  fun _ ht ↦ (hasDerivAt_expW0_Ioi ht).deriv)).congr_deriv (neg_neg _))
/-- Second-order differential equation `w₀'' - w₀ = 0` for `caseIII1ExpW0` on `ℝ \ {0}`. -/
theorem caseIII1ExpW0_ode {x : ℝ} (hx : x ≠ 0) :
    deriv (deriv caseIII1ExpW0) x - caseIII1ExpW0 x = 0 := by
  rw [(hasDerivAt_deriv_expW0 hx).deriv, sub_self]
/-- Companion differential relation `2 w₁ = -x w₀' + (x - 1) w₀` on `ℝ \ {0}` for `p = q = -1`. -/
theorem caseIII1Exp_relation {x : ℝ} (hx : x ≠ 0) : 2 * caseIII1ExpW1 x = -x * deriv caseIII1ExpW0
  x + (x - 1) * caseIII1ExpW0 x := hx.lt_or_gt.elim (fun h ↦ by
    rw [(hasDerivAt_expW0_Iio h).deriv, caseIII1ExpW1_apply, caseIII1ExpW0_apply, abs_of_neg h,
      neg_neg, ite_eq_right_iff.mpr fun hle ↦ absurd h (not_lt.mpr hle)]; ring) (fun h ↦ by
        rw [(hasDerivAt_expW0_Ioi h).deriv, caseIII1ExpW1_apply, caseIII1ExpW0_apply, abs_of_pos
          h, ite_eq_left_iff.mpr fun hle ↦ absurd h.le hle]; ring)
private lemma expW0_moment_props (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * caseIII1ExpW0 x) ∧
    Tendsto (fun x : ℝ ↦ x ^ n * caseIII1ExpW0 x) atTop (𝓝 0) ∧ Tendsto (fun x : ℝ ↦ x ^ n *
    caseIII1ExpW0 x) atBot (𝓝 0) := by
  have hr : IntegrableOn (fun x : ℝ ↦ x ^ n * caseIII1ExpW0 x) (Ioi 0) := IntegrableOn.congr_fun
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n one_pos).const_mul (1 / 2 : ℝ)) (fun _ (hx :
    (0 : ℝ) < _) ↦ by simp only [caseIII1ExpW0_apply, abs_of_pos hx, one_mul]; ring)
    measurableSet_Ioi
  have htop : Tendsto (fun x : ℝ ↦ x ^ n * caseIII1ExpW0 x) atTop (𝓝 0) :=
    tendsto_const_mul_zero_congr (1 / 2 : ℝ) (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ)
    1 one_pos) (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun _ hx ↦ by
      simp only [caseIII1ExpW0_apply, abs_of_pos hx, rpow_natCast, neg_one_mul]; ring)
  exact ⟨integrable_of_Iio_of_Ioi (integrableOn_Iio_of_neg (IntegrableOn.congr_fun (hr.const_mul
    ((-1 : ℝ) ^ n)) (fun _ _ ↦ by
      simp only [caseIII1ExpW0_apply, abs_neg, ← mul_assoc, ← mul_pow, neg_one_mul])
    measurableSet_Ioi)) hr, htop, tendsto_atBot_of_symm ((-1 : ℝ) ^ n) htop fun _ _ ↦ by
      simp only [caseIII1ExpW0_apply, abs_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]⟩
/-- Polynomial-moment integrability of `caseIII1ExpW0` on `ℝ`. -/
theorem integrable_pow_mul_caseIII1ExpW0 (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * caseIII1ExpW0
  x) := (expW0_moment_props n).1
/-- Polynomial-moment integrability of `caseIII1ExpW1` on `ℝ`. -/
theorem integrable_pow_mul_caseIII1ExpW1 (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * caseIII1ExpW1
  x) := integrable_of_Iio_of_Ioi (IntegrableOn.congr_fun ((integrable_pow_mul_caseIII1ExpW0
  n).integrableOn.const_mul (-(1 / 2 : ℝ))) (fun _ (hx : _ < (0 : ℝ)) ↦ by
    simp only [caseIII1ExpW1_apply, caseIII1ExpW0_apply, not_le.mpr hx, ↓reduceIte, abs_of_neg hx,
      neg_neg]; ring) measurableSet_Iio) (IntegrableOn.congr_fun
  (((integrable_pow_mul_caseIII1ExpW0 n).integrableOn.const_mul (-(1 / 2 : ℝ))).add
  (integrable_pow_mul_caseIII1ExpW0 (n + 1)).integrableOn) (fun _ (hx : (0 : ℝ) < _) ↦ by
    dsimp only [Pi.add_apply]; simp only [caseIII1ExpW1_apply, caseIII1ExpW0_apply, hx.le,
      ↓reduceIte, abs_of_pos hx, pow_succ]; ring) measurableSet_Ioi)
/-- Unit total integral `∫ x : ℝ, caseIII1ExpW0 x = 1`. -/
theorem integral_caseIII1ExpW0 : ∫ x : ℝ, caseIII1ExpW0 x = 1 := by
  simp_rw [caseIII1ExpW0_apply, show ∀ x : ℝ, -|x| = -(1 * |x|) by intro; ring]
  rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs one_pos]; norm_num
/-- Dual-sequence match for `(caseIII1ExpW0, caseIII1ExpW1)` under standard Lean axioms. -/
theorem caseIII1Exp_eq_dualSeq : weightFunctional univ caseIII1ExpW0 (fun n ↦
    (integrable_pow_mul_caseIII1ExpW0 n).integrableOn) = dualSeq (-1) 0 0 2 (-2) 0 ∧
    weightFunctional univ caseIII1ExpW1 (fun n ↦ (integrable_pow_mul_caseIII1ExpW1
    n).integrableOn) = dualSeq (-1) 0 0 2 (-2) 1 := by
  have hc : Continuous caseIII1ExpW0 := by
    simp only [show caseIII1ExpW0 = _ from funext caseIII1ExpW0_def]; fun_prop
  have hc0 : Continuous fun x : ℝ ↦ x * caseIII1ExpW0 x := continuous_id.mul hc
  have h0_lim (s : Set ℝ) : Tendsto (fun x ↦ x * caseIII1ExpW0 x) (𝓝[s] 0) (𝓝 0) := by
    simpa only [zero_mul] using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds
  have hJ_cont : Continuous fun x : ℝ ↦ (-|x| - 1) * caseIII1ExpW0 x := by fun_prop
  have hJ_0 : Tendsto (fun x ↦ (-|x| - 1) * caseIII1ExpW0 x) (𝓝 0) (𝓝 (-(1 / 2))) := by
    simpa [caseIII1ExpW0_apply, exp_zero] using hJ_cont.tendsto 0
  have h := caseIII1_split_zero_eq_dualSeq (p := -1) (q := -1) (J₀ := -(1 / 2)) (by norm_num)
    (by norm_num) (fun _ hx ↦ hx.lt_or_gt.elim (fun h ↦ (hasDerivAt_expW0_Iio h).differentiableAt)
    (fun h ↦ (hasDerivAt_expW0_Ioi h).differentiableAt)) (fun _ hx ↦ (hasDerivAt_deriv_expW0
    hx).differentiableAt) integrable_pow_mul_caseIII1ExpW0 integrable_pow_mul_caseIII1ExpW1
    integral_caseIII1ExpW0 ⟨h0_lim _, h0_lim _⟩ ⟨(hJ_0.mono_left nhdsWithin_le_nhds).congr'
    (Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
      dsimp only; rw [(hasDerivAt_expW0_Ioi hx).deriv, abs_of_pos hx]; ring), (hJ_0.mono_left
    nhdsWithin_le_nhds).congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ by
      dsimp only; rw [(hasDerivAt_expW0_Iio hx).deriv, abs_of_neg hx]; ring)⟩ (fun n ↦
    (expW0_moment_props n).2.2) (fun n ↦ (expW0_moment_props n).2.1) (fun n ↦ ((expW0_moment_props
    (n + 1)).2.2).congr' (Eventually.mono (eventually_lt_atBot (0 : ℝ)) fun x hx ↦ by
      dsimp only; rw [(hasDerivAt_expW0_Iio hx).deriv, pow_succ]; ring)) (fun n ↦
    tendsto_const_mul_zero_congr (-1) (expW0_moment_props (n + 1)).2.1 (Eventually.mono
    (eventually_gt_atTop (0 : ℝ)) fun x hx ↦ by rw [(hasDerivAt_expW0_Ioi hx).deriv, pow_succ]
                                                ring))
    (fun x hx ↦ by linear_combination x * caseIII1ExpW0_ode hx)
    (fun _ hx ↦ by linear_combination -caseIII1Exp_relation hx)
  simpa only [show (-1 : ℝ) - -1 = 0 by norm_num, show -((-1 : ℝ) + -1) = 2 by norm_num,
    show 2 * (-1 : ℝ) = -2 by norm_num] using h
/-- `2`-orthogonality for `(caseIII1ExpW0, caseIII1ExpW1)` under standard Lean axioms. -/
theorem caseIII1Exp_isDOrthogonal : IsDOrthogonal 2 (polySeq (-1) 0 0 2 (-2)) ![weightFunctional
  univ caseIII1ExpW0 fun n ↦ (integrable_pow_mul_caseIII1ExpW0 n).integrableOn, weightFunctional
  univ caseIII1ExpW1 fun n ↦ (integrable_pow_mul_caseIII1ExpW1 n).integrableOn] :=
  let ⟨hu₀, hu₁⟩ := caseIII1Exp_eq_dualSeq
  isDOrthogonal_of_eq_dualSeq hu₀ hu₁ fun k hk ↦ by
    simpa [show -((-1 : ℝ) + -1) = 2 by norm_num, show 2 * (-1 : ℝ) = -2 by norm_num] using
      gammaCoeff_caseIII1_ne_zero (p := -1) (q := -1) (by norm_num) (by norm_num) k hk
end BilateralExponentialCase
end Papers.arxiv_2212_11949
end
