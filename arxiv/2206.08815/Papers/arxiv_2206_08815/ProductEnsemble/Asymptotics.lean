module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gernot Akemann, Sung-Soo Byun, Markus Ebke,
   "Universality of the Number Variance in Rotational Invariant Two-Dimensional Coulomb Gases",
   arXiv:2206.08815, https://arxiv.org/abs/2206.08815, DOI:
   https://doi.org/10.1007/s10955-022-03005-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08815.SuitablePotential

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Log-Concavity of Product Ginibre Kernels via 1D Brascamp–Lieb

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
logarithmic-coordinate iterated convolution kernel `prodPhi m u`, its $C^2$ regularity and
exponential/super-exponential bounds, strict log-concavity via the 1D Brascamp–Lieb inequality
(`deriv2_prodLog_pos`), and the tilted probability-measure identities for `prodLog (m + 1)`.

## Main declarations

- `Papers.arxiv_2206_08815.prodPhi`, `Papers.arxiv_2206_08815.prodPhi_pos`,
  `Papers.arxiv_2206_08815.prodPhi_contDiff`,
  `Papers.arxiv_2206_08815.prodPhi_contDiff_and_bounds`,
  `Papers.arxiv_2206_08815.prodPhi_succ_conv_exp`,
  `Papers.arxiv_2206_08815.deriv_prodPhi_neg`,
  `Papers.arxiv_2206_08815.deriv_prodPhi_eq_neg_mul`,
  `Papers.arxiv_2206_08815.prodPhi_le_exp_neg`
- `Papers.arxiv_2206_08815.prodLog`, `Papers.arxiv_2206_08815.deriv_prodLog_pos`,
  `Papers.arxiv_2206_08815.deriv2_prodLog_pos`,
  `Papers.arxiv_2206_08815.deriv2_prodLog_succ_eq_sub_exp`

## Source correspondence

- `ABEv2.tex`, Section 1.3 (`\eqref{Q products}`, lines 526–533)
  and Definition 1.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2206_08815

/-! ### 1. Product kernel `prodPhi`: regularity, exponential decay, and Young upper bound -/

private def prodKer0 (w : ℝ) : ℝ := Real.exp (-Real.exp w)
private def prodKer1 (w : ℝ) : ℝ := -Real.exp w * prodKer0 w
private def prodKer2 (w : ℝ) : ℝ := (Real.exp (2 * w) - Real.exp w) * prodKer0 w

private lemma prodKer0_pos (w : ℝ) : 0 < prodKer0 w := Real.exp_pos _
private lemma prodKer0_le_one (w : ℝ) : prodKer0 w ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos w).le)
private lemma prodKer0_le_exp_neg (w : ℝ) : prodKer0 w ≤ Real.exp (-w) :=
  Real.exp_le_exp.mpr (neg_le_neg (by linarith [Real.add_one_le_exp w]))
private lemma hasDerivAt_prodKer0 (w : ℝ) : HasDerivAt prodKer0 (prodKer1 w) w := by
  refine ((Real.hasDerivAt_exp w).neg.exp).congr_deriv ?_; unfold prodKer1 prodKer0; simp; ring
private lemma hasDerivAt_prodKer1 (w : ℝ) : HasDerivAt prodKer1 (prodKer2 w) w := by
  refine ((Real.hasDerivAt_exp w).neg.mul (Real.hasDerivAt_exp w).neg.exp).congr_deriv ?_
  unfold prodKer2 prodKer0; simp only [Pi.neg_apply]; rw [two_mul, Real.exp_add]; ring
private lemma continuous_prodKer0 : Continuous prodKer0 := by unfold prodKer0; fun_prop
private lemma continuous_prodKer1 : Continuous prodKer1 := by unfold prodKer1 prodKer0; fun_prop
private lemma continuous_prodKer2 : Continuous prodKer2 := by unfold prodKer2 prodKer0; fun_prop

private lemma integrable_exp_mul_prodKer0 {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : ℝ ↦ Real.exp (a * w) * prodKer0 w) := by
  refine ((integrable_comp_exp (fun x : ℝ ↦ Real.exp (-x) * x ^ (a - 1))).mpr
    (Real.GammaIntegral_convergent ha)).congr (Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [smul_eq_mul, prodKer0, ← Real.exp_mul, mul_comm w (a - 1),
    mul_comm (Real.exp (-Real.exp w)), ← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integral_pos_of_continuous_pos {f : ℝ → ℝ} (hc : Continuous f)
    (hint : Integrable f) (hpos : ∀ x, 0 < f x) : 0 < ∫ x : ℝ, f x := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc.continuousOn
  have h1 : ∫ _ in Ioo (0 : ℝ) 1, f x₀ ≤ ∫ x in Ioo (0 : ℝ) 1, f x :=
    setIntegral_mono_on (integrableOn_const (hs := by simp)) hint.integrableOn
      measurableSet_Ioo fun x hx ↦ hx₀ (Ioo_subset_Icc_self hx)
  have h2 := setIntegral_le_integral (s := Ioo (0 : ℝ) 1) hint
    (Eventually.of_forall fun x ↦ (hpos x).le)
  rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, one_smul] at h1
  linarith [hpos x₀]

private lemma prodKer2_abs_le (w : ℝ) :
    |prodKer2 w| ≤ (Real.exp (1 * w) + Real.exp (2 * w)) * prodKer0 w := by
  rw [prodKer2, abs_mul, abs_of_pos (prodKer0_pos _), one_mul]
  refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) (prodKer0_pos w).le
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), add_comm]

private lemma integrable_decay_mul_exp_prodKer0 {f : ℝ → ℝ} (hf_c : Continuous f)
    {C : ℝ} (hbd : ∀ v, |f v| ≤ C * Real.exp (-v / 2)) {k : ℝ} (hk : 0 ≤ k) (u : ℝ) :
    Integrable (fun v : ℝ ↦ f v * (Real.exp (k * (u - v)) * prodKer0 (u - v))) := by
  have hcont : Continuous fun v : ℝ ↦ f v * (Real.exp (k * (u - v)) * prodKer0 (u - v)) :=
    hf_c.mul (((continuous_const.mul (continuous_const.sub continuous_id)).rexp).mul
      (continuous_prodKer0.comp (continuous_const.sub continuous_id)))
  have hdom : Integrable (fun v : ℝ ↦ (max C 0 * Real.exp (-u / 2)) *
      (Real.exp ((k + 1 / 2) * (u - v)) * prodKer0 (u - v))) :=
    ((integrable_exp_mul_prodKer0 (by linarith : 0 < k + 1 / 2)).comp_sub_left u).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (prodKer0_pos _))]
  have h1 : |f v| ≤ max C 0 * Real.exp (-v / 2) :=
    (hbd v).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  have h2 : Real.exp (-v / 2) * Real.exp (k * (u - v)) =
      Real.exp (-u / 2) * Real.exp ((k + 1 / 2) * (u - v)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.exp_pos _).le
    (prodKer0_pos _).le)).trans_eq (by
    rw [mul_assoc (max C 0), ← mul_assoc (Real.exp (-v / 2)), h2]; ring)

private lemma conv_prop_of_bound {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ v, 0 < f v)
    {C : ℝ} (hC_bd : ∀ v, |f v| ≤ C * Real.exp (-v / 2)) :
    let F : ℝ → ℝ := fun u ↦ ∫ v : ℝ, f v * prodKer0 (u - v)
    (∀ u, 0 < F u) ∧ ContDiff ℝ 2 F ∧ (∀ u, deriv F u = ∫ v : ℝ, f v * prodKer1 (u - v)) ∧
    (∀ u, deriv (deriv F) u = ∫ v : ℝ, f v * prodKer2 (u - v)) ∧
    (∃ C₀ > 0, ∀ u, |F u| ≤ C₀ * Real.exp (-u / 2)) ∧
    (∃ C₁ > 0, ∀ u, |deriv F u| ≤ C₁ * Real.exp (-u / 2)) ∧
    (∃ C₂ > 0, ∀ u, |deriv (deriv F) u| ≤ C₂ * Real.exp (-u / 2)) := by
  intro F; have hf_nn : ∀ v, 0 ≤ f v := fun v ↦ (hf_pos v).le
  have hdom_k : ∀ (k : ℝ), 0 ≤ k → ∀ u₀ : ℝ, ∃ B : ℝ → ℝ, Integrable B ∧ ∀ v : ℝ,
      ∀ u ∈ Metric.ball u₀ 1, f v * (Real.exp (k * (u - v)) * prodKer0 (u - v)) ≤ B v :=
    fun k hk u₀ ↦ by
      refine ⟨fun v ↦ (max C 0 * Real.exp ((-u₀ + 1) / 2 + 2 * (k + 1 / 2))) *
          (Real.exp ((k + 1 / 2) * (u₀ - 1 - v)) * prodKer0 (u₀ - 1 - v)),
        ((integrable_exp_mul_prodKer0 (by linarith)).comp_sub_left _).const_mul _, fun v u hu ↦ ?_⟩
      have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hu)
      have hker : prodKer0 (u - v) ≤ prodKer0 (u₀ - 1 - v) :=
        Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr (by linarith)))
      have h3 : Real.exp (-v / 2) * Real.exp (k * (u - v)) ≤
          Real.exp ((-u₀ + 1) / 2 + 2 * (k + 1 / 2)) * Real.exp ((k + 1 / 2) * (u₀ - 1 - v)) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hfv : f v ≤ max C 0 * Real.exp (-v / 2) := (le_abs_self _).trans ((hC_bd v).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le))
      have hmain := mul_le_mul h3 hker (prodKer0_pos _).le (by positivity)
      exact ((mul_le_mul_of_nonneg_right hfv (mul_nonneg (Real.exp_pos _).le
        (prodKer0_pos _).le)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hmain (le_max_right C 0)).trans_eq (by ring))
  have hker2_bd : ∀ {B1 B2 : ℝ → ℝ} {u₀ u v : ℝ}, u ∈ Metric.ball u₀ 1 →
      (∀ v u, u ∈ Metric.ball u₀ 1 → f v * (Real.exp (1 * (u - v)) * prodKer0 (u - v)) ≤ B1 v) →
      (∀ v u, u ∈ Metric.ball u₀ 1 → f v * (Real.exp (2 * (u - v)) * prodKer0 (u - v)) ≤ B2 v) →
      ‖f v * prodKer2 (u - v)‖ ≤ B1 v + B2 v := fun {B1 B2 u₀ u v} hu h1 h2 ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn v)]
    linarith [mul_le_mul_of_nonneg_left (prodKer2_abs_le (u - v)) (hf_nn v), h1 v u hu, h2 v u hu]
  have hint0 : ∀ u, Integrable (fun v ↦ f v * prodKer0 (u - v)) := fun u ↦ by
    simpa using integrable_decay_mul_exp_prodKer0 hf_cont hC_bd le_rfl u
  have hint1 : ∀ u, Integrable (fun v ↦ f v * prodKer1 (u - v)) := fun u ↦
    (integrable_decay_mul_exp_prodKer0 hf_cont hC_bd zero_le_one u).neg.congr
      (Eventually.of_forall fun _ ↦ by dsimp; unfold prodKer1; simp only [one_mul]; ring)
  have hint2 : ∀ u, Integrable (fun v ↦ f v * prodKer2 (u - v)) := fun u ↦
    ((integrable_decay_mul_exp_prodKer0 hf_cont hC_bd (k := 1) zero_le_one u).add
      (integrable_decay_mul_exp_prodKer0 hf_cont hC_bd (k := 2) (by norm_num) u)).mono'
      (hf_cont.mul (continuous_prodKer2.comp (continuous_const.sub continuous_id))
        ).aestronglyMeasurable (Eventually.of_forall fun v ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn v)]
        exact (mul_le_mul_of_nonneg_left (prodKer2_abs_le (u - v)) (hf_nn v)).trans_eq
          (by simp only [Pi.add_apply, one_mul]; ring))
  have hd1 : ∀ u₀, HasDerivAt F (∫ v, f v * prodKer1 (u₀ - v)) u₀ := fun u₀ ↦ by
    obtain ⟨B, hB_int, hB⟩ := hdom_k 1 zero_le_one u₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun u v ↦ f v * prodKer1 (u - v)) (Metric.ball_mem_nhds u₀ zero_lt_one)
      (Eventually.of_forall fun u ↦ (hint0 u).aestronglyMeasurable) (hint0 u₀)
      (hint1 u₀).aestronglyMeasurable (Eventually.of_forall fun v u hu ↦ ?_) hB_int
      (Eventually.of_forall fun v u _ ↦ ?_)).2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nn v), prodKer1, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _), abs_of_pos (prodKer0_pos _)]; simpa using hB v u hu
    · refine (((hasDerivAt_prodKer0 (u - v)).comp u ((hasDerivAt_id u).sub_const v)).const_mul
        (f v)).congr_deriv ?_
      ring
  have hF'_eq : deriv F = fun u ↦ ∫ v, f v * prodKer1 (u - v) := funext fun u ↦ (hd1 u).deriv
  have hd2 : ∀ u₀, HasDerivAt (deriv F) (∫ v, f v * prodKer2 (u₀ - v)) u₀ := fun u₀ ↦ by
    rw [hF'_eq]; obtain ⟨B1, hB1_int, hB1⟩ := hdom_k 1 zero_le_one u₀
    obtain ⟨B2, hB2_int, hB2⟩ := hdom_k 2 (by norm_num) u₀
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun u v ↦ f v * prodKer2 (u - v)) (Metric.ball_mem_nhds u₀ zero_lt_one)
      (Eventually.of_forall fun u ↦ (hint1 u).aestronglyMeasurable) (hint1 u₀)
      (hint2 u₀).aestronglyMeasurable (Eventually.of_forall fun _ _ hu ↦ hker2_bd hu hB1 hB2)
      (hB1_int.add hB2_int) (Eventually.of_forall fun v u _ ↦ ?_)).2
    refine (((hasDerivAt_prodKer1 (u - v)).comp u ((hasDerivAt_id u).sub_const v)).const_mul
      (f v)).congr_deriv ?_
    ring
  have hF''_eq : deriv (deriv F) = fun u ↦ ∫ v, f v * prodKer2 (u - v) :=
    funext fun u ↦ (hd2 u).deriv
  have hcont2 : Continuous (deriv (deriv F)) := by
    rw [hF''_eq, continuous_iff_continuousAt]; intro u₀
    obtain ⟨B1, hB1_int, hB1⟩ := hdom_k 1 zero_le_one u₀
    obtain ⟨B2, hB2_int, hB2⟩ := hdom_k 2 (by norm_num) u₀
    refine continuousAt_of_dominated (bound := fun v ↦ B1 v + B2 v)
      (eventually_of_mem (Metric.ball_mem_nhds u₀ zero_lt_one) fun u _ ↦
        (hint2 u).aestronglyMeasurable)
      (eventually_of_mem (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
        Eventually.of_forall fun _ ↦ hker2_bd hu hB1 hB2)
      (hB1_int.add hB2_int) (Eventually.of_forall fun v ↦
        continuousAt_const.mul (continuous_prodKer2.continuousAt.comp
          (continuousAt_id.sub continuousAt_const)))
  have hcd2 : ContDiff ℝ 2 F := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiff_succ_iff_deriv]
    exact ⟨fun u ↦ (hd1 u).differentiableAt, fun h ↦ by simp at h,
      contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hd2 u).differentiableAt, hcont2⟩⟩
  have hbd_gen : ∀ (K : ℝ → ℝ), Integrable (fun w ↦ Real.exp (w / 2) * |K w|) →
      ∀ (G : ℝ → ℝ), (∀ u, G u = ∫ v, f v * K (u - v)) →
      (∀ u, Integrable (fun v ↦ f v * K (u - v))) →
      ∃ C' > 0, ∀ u, |G u| ≤ C' * Real.exp (-u / 2) := fun K hK G hG hintG ↦ by
    let M := max C 0 * ∫ w : ℝ, Real.exp (w / 2) * |K w|
    have hM_nn : 0 ≤ M := mul_nonneg (le_max_right _ _)
      (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    refine ⟨M + 1, by linarith, fun u ↦ ?_⟩; rw [hG u]
    calc |∫ v, f v * K (u - v)| ≤ ∫ v, |f v * K (u - v)| := abs_integral_le_integral_abs
      _ ≤ ∫ v, (max C 0 * Real.exp (-u / 2)) * (Real.exp ((u - v) / 2) * |K (u - v)|) := by
          refine integral_mono (hintG u).abs ((hK.comp_sub_left u).const_mul _) fun v ↦ ?_
          rw [abs_mul, abs_of_nonneg (hf_nn v)]
          have h1 : f v ≤ max C 0 * Real.exp (-v / 2) := (le_abs_self _).trans ((hC_bd v).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le))
          have h2 : Real.exp (-v / 2) = Real.exp (-u / 2) * Real.exp ((u - v) / 2) := by
            rw [← Real.exp_add]; congr 1; ring
          exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (by rw [h2]; ring)
      _ = M * Real.exp (-u / 2) := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun w ↦ Real.exp (w / 2) * |K w|)]
          dsimp [M]; ring
      _ ≤ (M + 1) * Real.exp (-u / 2) := by gcongr; linarith
  have hK0_int : Integrable (fun w ↦ Real.exp (w / 2) * |prodKer0 w|) :=
    (integrable_exp_mul_prodKer0 (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Eventually.of_forall fun w ↦ by dsimp; rw [abs_of_pos (prodKer0_pos w)]; ring_nf)
  have hK1_int : Integrable (fun w ↦ Real.exp (w / 2) * |prodKer1 w|) :=
    (integrable_exp_mul_prodKer0 (by norm_num : (0 : ℝ) < 3 / 2)).congr
      (Eventually.of_forall fun w ↦ by
        dsimp; rw [prodKer1, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
          abs_of_pos (prodKer0_pos _), ← mul_assoc, ← Real.exp_add,
          show 3 / 2 * w = w / 2 + w by ring])
  have hK2_int : Integrable (fun w ↦ Real.exp (w / 2) * |prodKer2 w|) :=
    ((integrable_exp_mul_prodKer0 (by norm_num : (0 : ℝ) < 3 / 2)).add
      (integrable_exp_mul_prodKer0 (by norm_num : (0 : ℝ) < 5 / 2))).mono'
      ((continuous_id.div_const 2).rexp.mul continuous_prodKer2.abs).aestronglyMeasurable
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
        exact (mul_le_mul_of_nonneg_left (prodKer2_abs_le w) (Real.exp_pos _).le).trans_eq (by
          rw [add_mul, mul_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 1 <;> · congr 2; ring))
  exact ⟨fun u ↦ integral_pos_of_continuous_pos
      (hf_cont.mul (continuous_prodKer0.comp (continuous_const.sub continuous_id)))
      (hint0 u) fun v ↦ mul_pos (hf_pos v) (prodKer0_pos _),
    hcd2, fun u ↦ congrFun hF'_eq u, fun u ↦ congrFun hF''_eq u,
    hbd_gen prodKer0 hK0_int F (fun _ ↦ rfl) hint0,
    hbd_gen prodKer1 hK1_int (deriv F) (fun u ↦ congrFun hF'_eq u) hint1,
    hbd_gen prodKer2 hK2_int (deriv (deriv F)) (fun u ↦ congrFun hF''_eq u) hint2⟩

/-- Logarithmic-coordinate iterated convolution kernel `prodPhi m u`, defined by `prodPhi 0 _ = 0`,
`prodPhi 1 u = exp(-exp u)`, and `prodPhi (m + 2) u = ∫ v, prodPhi (m + 1) v * exp(-exp(u - v))`
for $m \ge 1$. -/
def prodPhi : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, u => Real.exp (-Real.exp u)
  | m + 2, u => ∫ v : ℝ, prodPhi (m + 1) v * Real.exp (-Real.exp (u - v))

@[simp] theorem prodPhi_zero (u : ℝ) : prodPhi 0 u = 0 := by unfold prodPhi; rfl
theorem prodPhi_one (u : ℝ) : prodPhi 1 u = Real.exp (-Real.exp u) := by unfold prodPhi; rfl
theorem prodPhi_succ_succ (m : ℕ) (u : ℝ) :
    prodPhi (m + 2) u = ∫ v : ℝ, prodPhi (m + 1) v * Real.exp (-Real.exp (u - v)) := by
  conv_lhs => unfold prodPhi

private lemma prodPhi_succ_conv {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    prodPhi (m + 1) u = ∫ v : ℝ, prodPhi m v * prodKer0 (u - v) := by
  rcases m with _ | k; · omega
  · exact prodPhi_succ_succ k u

/-- Convolution recurrence for `prodPhi (m + 1)` when $m \ge 1$. -/
theorem prodPhi_succ_conv_exp {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    prodPhi (m + 1) u = ∫ v : ℝ, prodPhi m v * Real.exp (-Real.exp (u - v)) :=
  prodPhi_succ_conv hm u

private lemma prodPhi_one_bounds :
    (∀ u, 0 < prodPhi 1 u) ∧ ContDiff ℝ 2 (prodPhi 1) ∧
    (∃ C₀ > 0, ∀ u, |prodPhi 1 u| ≤ C₀ * Real.exp (-u / 2)) ∧
    (∃ C₁ > 0, ∀ u, |deriv (prodPhi 1) u| ≤ C₁ * Real.exp (-u / 2)) ∧
    (∃ C₂ > 0, ∀ u, |deriv (deriv (prodPhi 1)) u| ≤ C₂ * Real.exp (-u / 2)) := by
  have h1_ker0 : prodPhi 1 = prodKer0 := funext prodPhi_one
  have hd1 : deriv (prodPhi 1) = prodKer1 := by
    ext u; rw [h1_ker0]; exact (hasDerivAt_prodKer0 u).deriv
  have hd2 : deriv (deriv (prodPhi 1)) = prodKer2 := by
    rw [hd1]; ext u; exact (hasDerivAt_prodKer1 u).deriv
  have hbd_ker : ∀ a : ℝ, 0 ≤ a → a ≤ 2 → ∀ u : ℝ,
      Real.exp (a * u) * Real.exp (-Real.exp u) ≤ 7 * Real.exp (-u / 2) := fun a ha ha2 u ↦ by
    have hle : ∀ x : ℝ, 0 < x → x ^ (a + 1 / 2) * Real.exp (-x) ≤ 7 := fun x hx ↦ by
      have hpow : x ^ (a + 1 / 2) ≤ 1 + x ^ 3 := by
        rcases le_or_gt x 1 with hx1 | hx1
        · exact (Real.rpow_le_one hx.le hx1 (by linarith)).trans (by linarith [pow_nonneg hx.le 3])
        · have h1 := Real.rpow_le_rpow_of_exponent_le hx1.le
            (by linarith : a + 1 / 2 ≤ ((3 : ℕ) : ℝ))
          rw [Real.rpow_natCast] at h1; linarith
      have hexp3 : x ^ 3 ≤ 6 * Real.exp x := by
        have := Real.pow_div_factorial_le_exp x hx.le 3
        rw [show (3! : ℝ) = 6 by norm_num] at this; linarith
      nlinarith [Real.exp_pos (-x), Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le),
        show Real.exp x * Real.exp (-x) = 1 by rw [← Real.exp_add]; simp]
    rw [← div_le_iff₀ (Real.exp_pos (-u / 2))]
    have heq : Real.exp (a * u) * Real.exp (-Real.exp u) / Real.exp (-u / 2) =
        (Real.exp u) ^ (a + 1 / 2) * Real.exp (-Real.exp u) := by
      rw [← Real.exp_mul, div_eq_mul_inv, ← Real.exp_neg, mul_right_comm, ← Real.exp_add]
      congr 2; ring
    exact heq.symm ▸ hle (Real.exp u) (Real.exp_pos u)
  refine ⟨fun u ↦ by rw [prodPhi_one]; exact Real.exp_pos _,
    by rw [h1_ker0]; unfold prodKer0; fun_prop, ⟨7, by norm_num, fun u ↦ ?_⟩,
    ⟨7, by norm_num, fun u ↦ ?_⟩, ⟨14, by norm_num, fun u ↦ ?_⟩⟩
  · rw [prodPhi_one, abs_of_pos (Real.exp_pos _)]; simpa using hbd_ker 0 le_rfl (by norm_num) u
  · rw [hd1, prodKer1, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos (prodKer0_pos _), prodKer0]; simpa using hbd_ker 1 zero_le_one (by norm_num) u
  · rw [hd2, prodKer2, abs_mul, abs_of_pos (prodKer0_pos _), prodKer0]
    have htri := (abs_sub (Real.exp (2 * u)) (Real.exp u)).trans
      (by rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)])
    have := add_le_add (by simpa using hbd_ker 1 zero_le_one (by norm_num) u)
      (hbd_ker 2 (by norm_num) le_rfl u)
    linarith [mul_le_mul_of_nonneg_right htri (Real.exp_pos (-Real.exp u)).le]

private lemma prodPhi_all_props : ∀ {m : ℕ}, 1 ≤ m →
    (∀ u, 0 < prodPhi m u) ∧ ContDiff ℝ 2 (prodPhi m) ∧
    (∃ C₀ > 0, ∀ u, |prodPhi m u| ≤ C₀ * Real.exp (-u / 2)) ∧
    (∃ C₁ > 0, ∀ u, |deriv (prodPhi m) u| ≤ C₁ * Real.exp (-u / 2)) ∧
    (∃ C₂ > 0, ∀ u, |deriv (deriv (prodPhi m)) u| ≤ C₂ * Real.exp (-u / 2)) := by
  intro m hm; induction m, hm using Nat.le_induction with
  | base => exact prodPhi_one_bounds
  | succ m hm ih =>
    obtain ⟨ih_pos, ih_cd, ⟨C, _, ih_bd⟩, _, _⟩ := ih
    obtain ⟨hpos, hcd, _, _, h0, h1, h2⟩ := conv_prop_of_bound ih_cd.continuous ih_pos ih_bd
    rw [show prodPhi (m + 1) = fun u ↦ ∫ v, prodPhi m v * prodKer0 (u - v) from
      funext (prodPhi_succ_conv hm)]
    exact ⟨hpos, hcd, h0, h1, h2⟩

/-- For every $m \ge 1$ and $u \in \mathbb{R}$, the kernel `prodPhi m u` is strictly positive. -/
theorem prodPhi_pos {m : ℕ} (hm : 1 ≤ m) (u : ℝ) : 0 < prodPhi m u := (prodPhi_all_props hm).1 u

/-- For every $m \in \mathbb{N}$, `prodPhi m` is $C^2$ on $\mathbb{R}$. -/
theorem prodPhi_contDiff (m : ℕ) : ContDiff ℝ 2 (prodPhi m) := by
  rcases m with _ | m
  · rw [show prodPhi 0 = fun _ ↦ (0 : ℝ) from funext prodPhi_zero]; exact contDiff_const
  · exact (prodPhi_all_props (Nat.succ_pos m)).2.1

/-- For every $m \ge 1$, `prodPhi m` is $C^2$ and `prodPhi m`, its first derivative, and its second
derivative all admit uniform $C e^{-u/2}$ decay bounds on $\mathbb{R}$. -/
theorem prodPhi_contDiff_and_bounds {m : ℕ} (hm : 1 ≤ m) :
    ContDiff ℝ 2 (prodPhi m) ∧
    (∃ C₀ > 0, ∀ u : ℝ, |prodPhi m u| ≤ C₀ * Real.exp (-u / 2)) ∧
    (∃ C₁ > 0, ∀ u : ℝ, |deriv (prodPhi m) u| ≤ C₁ * Real.exp (-u / 2)) ∧
    (∃ C₂ > 0, ∀ u : ℝ, |deriv (deriv (prodPhi m)) u| ≤ C₂ * Real.exp (-u / 2)) :=
  (prodPhi_all_props hm).2

private lemma deriv_prodPhi_succ_eq {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    deriv (prodPhi (m + 1)) u = ∫ v : ℝ, prodPhi m v * prodKer1 (u - v) := by
  obtain ⟨hpos, hcd, ⟨C, _, hbd⟩, _, _⟩ := prodPhi_all_props hm
  rw [show prodPhi (m + 1) = fun x ↦ ∫ v, prodPhi m v * prodKer0 (x - v) from
    funext (prodPhi_succ_conv hm)]
  exact (conv_prop_of_bound hcd.continuous hpos hbd).2.2.1 u

private lemma deriv2_prodPhi_succ_eq {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    deriv (deriv (prodPhi (m + 1))) u = ∫ v : ℝ, prodPhi m v * prodKer2 (u - v) := by
  obtain ⟨hpos, hcd, ⟨C, _, hbd⟩, _, _⟩ := prodPhi_all_props hm
  rw [show prodPhi (m + 1) = fun x ↦ ∫ v, prodPhi m v * prodKer0 (x - v) from
    funext (prodPhi_succ_conv hm)]
  exact (conv_prop_of_bound hcd.continuous hpos hbd).2.2.2.1 u

private lemma integrable_prodPhi_mul_exp_prodKer0 {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk : 0 ≤ k)
    (u : ℝ) :
    Integrable (fun v : ℝ ↦ prodPhi m v * (Real.exp (k * (u - v)) * prodKer0 (u - v))) := by
  obtain ⟨hcd, ⟨C, _, hbd⟩, _, _⟩ := prodPhi_contDiff_and_bounds hm
  exact integrable_decay_mul_exp_prodKer0 hcd.continuous hbd hk u

/-- For every $m \ge 1$ and $u \in \mathbb{R}$, `deriv (prodPhi m) u < 0`. -/
theorem deriv_prodPhi_neg {m : ℕ} (hm : 1 ≤ m) (u : ℝ) : deriv (prodPhi m) u < 0 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [show prodPhi 1 = prodKer0 from funext prodPhi_one, (hasDerivAt_prodKer0 u).deriv, prodKer1]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos u)) (prodKer0_pos u)
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩; have hk : 1 ≤ k := by omega
    rw [deriv_prodPhi_succ_eq hk u]
    have hneg_eq : -(∫ v, prodPhi k v * prodKer1 (u - v)) =
        ∫ v, prodPhi k v * (Real.exp (u - v) * prodKer0 (u - v)) := by
      rw [← integral_neg]; congr 1 with v; unfold prodKer1; ring
    have hpos_int : 0 < ∫ v, prodPhi k v * (Real.exp (u - v) * prodKer0 (u - v)) :=
      integral_pos_of_continuous_pos ((prodPhi_contDiff k).continuous.mul
        (((continuous_const.sub continuous_id).rexp).mul
          (continuous_prodKer0.comp (continuous_const.sub continuous_id))))
        (by simpa [one_mul] using integrable_prodPhi_mul_exp_prodKer0 hk zero_le_one u)
        fun v ↦ mul_pos (prodPhi_pos hk v) (mul_pos (Real.exp_pos _) (prodKer0_pos _))
    linarith

/-- Super-exponential upper bound on `prodPhi m u` for $m \ge 1$, $0 < \alpha < 1$, and
$u \ge 0$: $\Phi_m(u) \le C \exp(-\alpha m e^{u/m})$. -/
theorem prodPhi_le_exp_neg {m : ℕ} (hm : 1 ≤ m) : ∀ {α : ℝ}, 0 < α → α < 1 →
    ∃ C > 0, ∀ u : ℝ, 0 ≤ u →
      prodPhi m u ≤ C * Real.exp (-α * (m : ℝ) * Real.exp (u / (m : ℝ))) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro α _ hα1; refine ⟨1, one_pos, fun u _ ↦ ?_⟩
    rw [one_mul, prodPhi_one, Nat.cast_one, mul_one, div_one]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_of_le_one_left (Real.exp_pos u).le hα1.le])
  | succ m hm ih =>
    intro α hα0 hα1; let α' : ℝ := (α + 1) / 2
    obtain ⟨Cm, hCm, hbm⟩ := ih (show 0 < α' by dsimp [α']; linarith)
      (show α' < 1 by dsimp [α']; linarith)
    obtain ⟨_, ⟨C₀, _, hb0⟩, _, _⟩ := prodPhi_contDiff_and_bounds hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have ham_pos : 0 < 1 - α := sub_pos.mpr hα1
    let gL : ℝ → ℝ := fun v ↦ Real.exp (-v / 2) * Real.exp (-(1 - α) * Real.exp (-v))
    have hgL_int : IntegrableOn gL (Iic 0) volume :=
      ((((integrable_exp_mul_prodKer0 (by norm_num : (0 : ℝ) < 1 / 2)).comp_neg
        ).comp_sub_right (Real.log (1 - α))).const_mul (Real.exp (-Real.log (1 - α) / 2))).congr
        (Eventually.of_forall fun v ↦ by
          dsimp [gL, prodKer0]; rw [← mul_assoc, ← Real.exp_add,
            show -Real.log (1 - α) / 2 + 1 / 2 * -(v - Real.log (1 - α)) = -v / 2 by ring,
            show -(v - Real.log (1 - α)) = Real.log (1 - α) - v by ring,
            Real.exp_sub, Real.exp_log ham_pos]; congr 2; rw [Real.exp_neg]; ring) |>.integrableOn
    let gR : ℝ → ℝ := fun v ↦ Real.exp (-((α' - α) * (m : ℝ) * Real.exp (v / (m : ℝ))))
    have hgR_int : IntegrableOn gR (Ioi 0) volume := by
      have hrate : 0 < α' - α := by dsimp [α']; linarith
      refine (integrableOn_exp_neg_abs_half hrate 0).1.1.mono'
        (by unfold gR; fun_prop : Continuous gR).aestronglyMeasurable ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v _
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v / (m : ℝ))) hm_pos.le
      have h2 : v + (m : ℝ) = (m : ℝ) * (v / (m : ℝ) + 1) := by field_simp [hm_pos.ne']
      rw [sub_zero]; nlinarith
    let IL := ∫ v in Iic (0 : ℝ), gL v; let IR := ∫ v in Ioi (0 : ℝ), gR v
    have hIL_nn : 0 ≤ IL := setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by dsimp [gL]; positivity
    have hIR_nn : 0 ≤ IR := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by dsimp [gR]; positivity
    refine ⟨C₀ * Real.exp (α * (m : ℝ)) * IL + Cm * IR + 1, by positivity, fun u _ ↦ ?_⟩
    have hint_full : Integrable (fun v ↦ prodPhi m v * prodKer0 (u - v)) := by
      simpa using integrable_prodPhi_mul_exp_prodKer0 hm le_rfl u
    have hyoung : ∀ v : ℝ, ((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) ≤
        (m : ℝ) * Real.exp (v / (m : ℝ)) + Real.exp (u - v) := fun v ↦ by
      let w₁ : ℝ := (m : ℝ) / ((m + 1 : ℕ) : ℝ); let w₂ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
        (by positivity : 0 ≤ w₂) (Real.exp_pos (v / (m : ℝ))).le (Real.exp_pos (u - v)).le
        (by dsimp [w₁, w₂]; push_cast; field_simp [hm1_pos.ne'])
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, show (v / (m : ℝ)) * w₁ +
        (u - v) * w₂ = u / ((m + 1 : ℕ) : ℝ) by
          dsimp [w₁, w₂]; push_cast; field_simp [hm_pos.ne', hm1_pos.ne']; ring] at hgm
      exact (mul_le_mul_of_nonneg_left hgm hm1_pos.le).trans_eq
        (by dsimp [w₁, w₂]; field_simp [hm1_pos.ne'])
    let E : ℝ := Real.exp (-α * ((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)))
    have hL : ∫ v in Iic (0 : ℝ), prodPhi m v * prodKer0 (u - v) ≤
        (C₀ * Real.exp (α * (m : ℝ)) * E) * IL := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_full.integrableOn (hgL_int.const_mul _)
        measurableSet_Iic fun v (hv : v ≤ 0) ↦ ?_
      have hm_v := mul_le_of_le_one_right hm_pos.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hv hm_pos.le))
      have he1 : α * ((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) -
          α * (m : ℝ) ≤ α * Real.exp (u - v) := by nlinarith [hyoung v, hα0]
      have he2 : (1 - α) * Real.exp (-v) ≤ (1 - α) * Real.exp (u - v) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ham_pos.le
      have hker_le : prodKer0 (u - v) ≤
          (Real.exp (α * (m : ℝ)) * E) * Real.exp (-(1 - α) * Real.exp (-v)) := by
        rw [prodKer0, ← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      exact (mul_le_mul ((le_abs_self _).trans (hb0 v)) hker_le (prodKer0_pos _).le
        (by positivity)).trans_eq (by dsimp [gL]; ring)
    have hR : ∫ v in Ioi (0 : ℝ), prodPhi m v * prodKer0 (u - v) ≤ (Cm * E) * IR := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_full.integrableOn (hgR_int.const_mul _)
        measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      have hae := mul_le_of_le_one_left (Real.exp_pos (u - v)).le hα1.le
      have hexp_s : -α' * (m : ℝ) * Real.exp (v / (m : ℝ)) + -Real.exp (u - v) ≤
          -α * ((m + 1 : ℕ) : ℝ) * Real.exp (u / ((m + 1 : ℕ) : ℝ)) +
            -((α' - α) * (m : ℝ) * Real.exp (v / (m : ℝ))) := by nlinarith [hyoung v, hα0]
      have h1 := mul_le_mul_of_nonneg_right (hbm v hv.le) (prodKer0_pos (u - v)).le
      rw [prodKer0, mul_assoc Cm, ← Real.exp_add] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_s) hCm.le)).trans_eq
        (by dsimp [E, gR]; rw [Real.exp_add]; ring)
    rw [prodPhi_succ_conv hm u,
      ← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint_full, compl_Iic]
    have hE : 0 ≤ E := (Real.exp_pos _).le; nlinarith [add_le_add hL hR]

/-! ### 2. Strict log-concavity via the 1D Brascamp–Lieb inequality -/

/-- Logarithmic potential `prodLog m u = -log (prodPhi m u)` for $m \ge 1$. -/
def prodLog (m : ℕ) (u : ℝ) : ℝ := -Real.log (prodPhi m u)

theorem prodLog_def (m : ℕ) (u : ℝ) : prodLog m u = -Real.log (prodPhi m u) := by rfl
theorem prodLog_one (u : ℝ) : prodLog 1 u = Real.exp u := by
  simp [prodLog_def, prodPhi_one, Real.log_exp]
theorem prodLog_contDiff {m : ℕ} (hm : 1 ≤ m) : ContDiff ℝ 2 (prodLog m) :=
  ((prodPhi_contDiff m).log fun u ↦ (prodPhi_pos hm u).ne').neg

private lemma prodPhi_eq_exp_neg_prodLog {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    prodPhi m u = Real.exp (-prodLog m u) := by
  rw [prodLog_def, neg_neg, Real.exp_log (prodPhi_pos hm u)]

private lemma neg_log_deriv_ids {f : ℝ → ℝ} (hcd : ContDiff ℝ 2 f) (hpos : ∀ u, 0 < f u) (u : ℝ) :
    let L : ℝ → ℝ := fun x ↦ -Real.log (f x)
    HasDerivAt L (-deriv f u / f u) u ∧
    HasDerivAt (deriv L) ((deriv f u / f u) ^ 2 - deriv (deriv f) u / f u) u ∧
    deriv f u = -deriv L u * f u ∧
    deriv (deriv f) u = (deriv L u ^ 2 - deriv (deriv L) u) * f u := by
  intro L; have hf1 := hcd.differentiable (by decide)
  have hf'1 := ((contDiff_succ_iff_deriv (n := 1)).mp hcd).2.2.differentiable (by decide)
  have hdL : ∀ x, HasDerivAt L (-deriv f x / f x) x := fun x ↦
    (((hf1 x).hasDerivAt.log (hpos x).ne').neg).congr_deriv (by ring)
  have hd2L : HasDerivAt (deriv L) ((deriv f u / f u) ^ 2 - deriv (deriv f) u / f u) u := by
    rw [show deriv L = fun x ↦ -deriv f x / f x from funext fun x ↦ (hdL x).deriv]
    refine (((hf'1 u).hasDerivAt.neg).div (hf1 u).hasDerivAt (hpos u).ne').congr_deriv ?_
    simp only [Pi.neg_apply]; field_simp [(hpos u).ne']; ring
  have hL1 := (hdL u).deriv; have hL2 := hd2L.deriv
  exact ⟨hdL u, hd2L, by rw [hL1]; field_simp [(hpos u).ne'],
    by rw [hL1, hL2]; field_simp [(hpos u).ne']; ring⟩

/-- Derivative of `prodPhi m` in terms of `deriv (prodLog m)`. -/
theorem deriv_prodPhi_eq_neg_mul {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    deriv (prodPhi m) u = -deriv (prodLog m) u * prodPhi m u :=
  (neg_log_deriv_ids (prodPhi_contDiff m) (prodPhi_pos hm) u).2.2.1

/-- For every $m \ge 1$ and $u \in \mathbb{R}$, `0 < deriv (prodLog m) u`. -/
theorem deriv_prodLog_pos {m : ℕ} (hm : 1 ≤ m) (u : ℝ) : 0 < deriv (prodLog m) u := by
  have h := (neg_log_deriv_ids (prodPhi_contDiff m) (prodPhi_pos hm) u).1.deriv
  change deriv (prodLog m) u = -deriv (prodPhi m) u / prodPhi m u at h
  rw [h]; exact div_pos (neg_pos.mpr (deriv_prodPhi_neg hm u)) (prodPhi_pos hm u)

private lemma deriv2_prodLog_succ_eq_sub {m : ℕ} (hm : 1 ≤ m) (u₀ : ℝ) :
    let p : ℝ → ℝ := fun v ↦ prodPhi m v * prodKer0 (u₀ - v) / prodPhi (m + 1) u₀
    let ψ : ℝ → ℝ := fun v ↦ Real.exp (u₀ - v)
    let E : ℝ := ∫ v : ℝ, ψ v * p v
    Integrable p ∧ (∫ v : ℝ, p v) = 1 ∧ Integrable (fun v ↦ ψ v * p v) ∧
    Integrable (fun v ↦ ψ v ^ 2 * p v) ∧ deriv (prodLog (m + 1)) u₀ = E ∧
    deriv (deriv (prodLog (m + 1))) u₀ = E - ∫ v : ℝ, (ψ v - E) ^ 2 * p v := by
  intro p ψ E; have hZ : 0 < prodPhi (m + 1) u₀ := prodPhi_pos (by omega) u₀
  have hint0 : Integrable p := ((integrable_prodPhi_mul_exp_prodKer0 hm le_rfl u₀).congr
    (Eventually.of_forall fun _ ↦ by simp)).div_const _
  have hp_int1 : ∫ v : ℝ, p v = 1 := by
    simp only [p, integral_div, ← prodPhi_succ_conv hm u₀, div_self hZ.ne']
  have hint1 : Integrable (fun v ↦ ψ v * p v) :=
    ((integrable_prodPhi_mul_exp_prodKer0 hm zero_le_one u₀).div_const _).congr
      (Eventually.of_forall fun _ ↦ by dsimp [ψ, p]; rw [one_mul]; ring)
  have hint2 : Integrable (fun v ↦ ψ v ^ 2 * p v) :=
    ((integrable_prodPhi_mul_exp_prodKer0 hm (by norm_num : (0 : ℝ) ≤ 2) u₀).div_const _).congr
      (Eventually.of_forall fun v ↦ by
        dsimp [ψ, p]; rw [sq, ← Real.exp_add, show u₀ - v + (u₀ - v) = 2 * (u₀ - v) by ring]; ring)
  have hid := neg_log_deriv_ids (prodPhi_contDiff (m + 1)) (prodPhi_pos (by omega)) u₀
  have hd1_eq : -deriv (prodPhi (m + 1)) u₀ / prodPhi (m + 1) u₀ = E := by
    rw [deriv_prodPhi_succ_eq hm u₀, ← integral_neg, ← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp [ψ, p, prodKer1]; ring)
  have hd2_eq : deriv (deriv (prodPhi (m + 1))) u₀ / prodPhi (m + 1) u₀ =
      (∫ v, ψ v ^ 2 * p v) - E := by
    rw [deriv2_prodPhi_succ_eq hm u₀, ← integral_div, ← integral_sub hint2 hint1]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_); dsimp [ψ, p, prodKer2]
    rw [show Real.exp (2 * (u₀ - v)) = ψ v ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring]; ring
  have hvar : ∫ v, (ψ v - E) ^ 2 * p v = (∫ v, ψ v ^ 2 * p v) - E ^ 2 := by
    have hs := integral_sub hint2 (hint1.const_mul (2 * E)); rw [integral_const_mul] at hs
    have ha := integral_add (f := fun v ↦ ψ v ^ 2 * p v - 2 * E * (ψ v * p v))
      (hint2.sub (hint1.const_mul (2 * E))) (hint0.const_mul (E ^ 2))
    rw [integral_const_mul, hp_int1, hs] at ha
    exact (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)).trans (ha.trans (by ring))
  have hL2 : deriv (deriv (prodLog (m + 1))) u₀ = E - ∫ v, (ψ v - E) ^ 2 * p v := by
    have h := hid.2.1.deriv
    change deriv (deriv (prodLog (m + 1))) u₀ = (deriv (prodPhi (m + 1)) u₀ /
      prodPhi (m + 1) u₀) ^ 2 - deriv (deriv (prodPhi (m + 1))) u₀ / prodPhi (m + 1) u₀ at h
    rw [show (deriv (prodPhi (m + 1)) u₀ / prodPhi (m + 1) u₀) ^ 2 =
      (-deriv (prodPhi (m + 1)) u₀ / prodPhi (m + 1) u₀) ^ 2 by ring, hd1_eq, hd2_eq] at h
    linarith [hvar]
  exact ⟨hint0, hp_int1, hint1, hint2, hid.1.deriv.trans hd1_eq, hL2⟩

/-- Tilted probability density identities for `deriv (prodLog (m + 1))` and
`deriv (deriv (prodLog (m + 1)))` (`m ≥ 1`). -/
theorem deriv2_prodLog_succ_eq_sub_exp {m : ℕ} (hm : 1 ≤ m) (u₀ : ℝ) :
    let p : ℝ → ℝ := fun v ↦ prodPhi m v * Real.exp (-Real.exp (u₀ - v)) / prodPhi (m + 1) u₀
    let ψ : ℝ → ℝ := fun v ↦ Real.exp (u₀ - v)
    let E : ℝ := ∫ v : ℝ, ψ v * p v
    Integrable p ∧ (∫ v : ℝ, p v) = 1 ∧ Integrable (fun v ↦ ψ v * p v) ∧
    Integrable (fun v ↦ ψ v ^ 2 * p v) ∧ deriv (prodLog (m + 1)) u₀ = E ∧
    deriv (deriv (prodLog (m + 1))) u₀ = E - ∫ v : ℝ, (ψ v - E) ^ 2 * p v :=
  deriv2_prodLog_succ_eq_sub hm u₀

private lemma setIntegral_Iic_eq_add_interval {f : ℝ → ℝ} (hf : Integrable f) (v : ℝ) :
    ∫ t in Iic v, f t = (∫ t in Iic (0 : ℝ), f t) + ∫ t in (0 : ℝ)..v, f t := by
  rcases le_total 0 v with hv | hv
  · have hu : Iic v = Iic 0 ∪ Ioc 0 v := Set.ext fun t ↦
      ⟨fun ht ↦ (le_or_gt t 0).imp id fun h0 ↦ ⟨h0, ht⟩, fun h ↦ h.elim (·.trans hv) And.right⟩
    rw [hu, setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ≤ 0) (h2 : 0 < _ ∧ _) ↦
      not_lt_of_ge h1 h2.1) measurableSet_Ioc hf.integrableOn hf.integrableOn,
      intervalIntegral.integral_of_le hv]
  · have hu : Iic (0 : ℝ) = Iic v ∪ Ioc v 0 := Set.ext fun t ↦
      ⟨fun ht ↦ (le_or_gt t v).imp id fun h0 ↦ ⟨h0, ht⟩, fun h ↦ h.elim (·.trans hv) And.right⟩
    have hsum := setIntegral_union (s := Iic v) (t := Ioc v 0)
      (Set.disjoint_left.mpr fun _ (h1 : _ ≤ v) (h2 : v < _ ∧ _) ↦ not_lt_of_ge h1 h2.1)
      measurableSet_Ioc hf.integrableOn hf.integrableOn (f := f)
    rw [← hu, ← intervalIntegral.integral_of_le hv, intervalIntegral.integral_symm 0 v] at hsum
    linarith

private lemma brascamp_lieb_1d {Φ g : ℝ → ℝ} {Z : ℝ} (hZ : 0 < Z)
    (hΦ_cd : ContDiff ℝ 2 Φ) (hΦ''_pos : ∀ v, 0 < deriv (deriv Φ) v) (hg_cd : ContDiff ℝ 1 g)
    (hg_int : Integrable fun v ↦ g v * (Real.exp (-Φ v) / Z))
    (hg_zero : ∫ v : ℝ, g v * (Real.exp (-Φ v) / Z) = 0)
    (hg2_int : Integrable fun v ↦ g v ^ 2 * (Real.exp (-Φ v) / Z))
    (hg'2_int : Integrable fun v ↦ (deriv g v ^ 2 / deriv (deriv Φ) v) * (Real.exp (-Φ v) / Z))
    (hw_bd : ∃ Mw > 0, ∀ v : ℝ,
      |(∫ t in Ioi v, g t * (Real.exp (-Φ t) / Z)) / (Real.exp (-Φ v) / Z)| ≤ Mw)
    (hΦ'_sign : ∃ R₀ ≥ 0, (∀ v ≥ R₀, 0 ≤ deriv Φ v) ∧ (∀ v ≤ -R₀, deriv Φ v ≤ 0))
    (hp_tend : Tendsto (fun v ↦ Real.exp (-Φ v) / Z) atTop (𝓝 0) ∧
      Tendsto (fun v ↦ Real.exp (-Φ v) / Z) atBot (𝓝 0)) :
    ∫ v : ℝ, g v ^ 2 * (Real.exp (-Φ v) / Z) ≤
      ∫ v : ℝ, (deriv g v ^ 2 / deriv (deriv Φ) v) * (Real.exp (-Φ v) / Z) := by
  let p : ℝ → ℝ := fun v ↦ Real.exp (-Φ v) / Z
  have hp_pos : ∀ v, 0 < p v := fun v ↦ div_pos (Real.exp_pos _) hZ
  have hΦ_d := hΦ_cd.differentiable (by decide)
  have hΦ'_cd : ContDiff ℝ 1 (deriv Φ) := (contDiff_succ_iff_deriv (n := 1)).mp hΦ_cd |>.2.2
  have hΦ'_d := hΦ'_cd.differentiable (by decide); have hg_d := hg_cd.differentiable (by decide)
  have hp_d : ∀ v, HasDerivAt p (-deriv Φ v * p v) v := fun v ↦
    ((((hΦ_d v).hasDerivAt.neg).exp).div_const Z).congr_deriv (by dsimp [p]; ring)
  have hp_c : Continuous p := continuous_iff_continuousAt.mpr fun v ↦ (hp_d v).continuousAt
  have hg_c := hg_cd.continuous
  have hg'_c : Continuous (deriv g) := ((contDiff_succ_iff_deriv (n := 0)).mp hg_cd).2.2.continuous
  let Φ' := deriv Φ; let Φ'' := deriv (deriv Φ)
  have hΦ'_c : Continuous Φ' := hΦ'_cd.continuous
  have hΦ''_c : Continuous Φ'' := ((contDiff_succ_iff_deriv (n := 0)).mp hΦ'_cd).2.2.continuous
  let h : ℝ → ℝ := fun v ↦ ∫ t in Iic v, g t * p t
  let w : ℝ → ℝ := fun v ↦ (∫ t in Ioi v, g t * p t) / p v
  let w' : ℝ → ℝ := fun v ↦ Φ' v * w v - g v
  let w'' : ℝ → ℝ := fun v ↦ Φ'' v * w v + Φ' v * w' v - deriv g v
  have hh_eq : ∀ v, h v = -∫ t in Ioi v, g t * p t := fun v ↦ by
    have hs := integral_add_compl (s := Iic v) measurableSet_Iic hg_int; rw [compl_Iic] at hs
    change h v + ∫ t in Ioi v, g t * p t = _ at hs; linarith [hg_zero]
  have hw_p : ∀ v, w v * p v = -h v := fun v ↦ by
    dsimp [w]; rw [div_mul_cancel₀ _ (hp_pos v).ne', hh_eq v, neg_neg]
  have hh_d : ∀ v, HasDerivAt h (g v * p v) v := fun v ↦ by
    have hgp : Continuous (fun t ↦ g t * p t) := hg_c.mul hp_c
    rw [show h = fun x ↦ (∫ t in Iic (0 : ℝ), g t * p t) + ∫ t in (0 : ℝ)..x, g t * p t from
      funext (setIntegral_Iic_eq_add_interval hg_int)]
    exact ((intervalIntegral.integral_hasDerivAt_right (hgp.intervalIntegrable 0 v)
      (hgp.stronglyMeasurableAtFilter _ _) hgp.continuousAt).const_add _).congr_deriv (by ring)
  have hw_d : ∀ v, HasDerivAt w (w' v) v := fun v ↦ by
    rw [show w = fun x ↦ -h x / p x from funext fun x ↦ by dsimp [w]; rw [hh_eq x, neg_neg]]
    refine (((hh_d v).neg).div (hp_d v) (hp_pos v).ne').congr_deriv ?_
    dsimp [w', Φ']; field_simp [(hp_pos v).ne']
    rw [show h v = -(w v * p v) by linarith [hw_p v]]; ring
  have hw'_d : ∀ v, HasDerivAt w' (w'' v) v := fun v ↦
    ((hΦ'_d v).hasDerivAt.mul (hw_d v)).sub (hg_d v).hasDerivAt
  have hw_c : Continuous w := continuous_iff_continuousAt.mpr fun v ↦ (hw_d v).continuousAt
  have hw'_c : Continuous w' := continuous_iff_continuousAt.mpr fun v ↦ (hw'_d v).continuousAt
  obtain ⟨Mw, hMw, hw_le⟩ := hw_bd
  obtain ⟨c_cut, hc_cut, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_closedBall (E := ℝ)
  obtain ⟨R₀, _, hΦ'_R, hΦ'_L⟩ := hΦ'_sign
  choose χ hχ_cd hχ_rng hχ_one hχ_supp hχ_grad _ using fun R : ℕ ↦
    hcut (0 : ℝ) (r := (R : ℝ)) (R := (R : ℝ) + 1) (Nat.cast_nonneg R) (by linarith)
  have hχ_mem : ∀ R v, χ R v ∈ Icc (0 : ℝ) 1 := fun R v ↦ hχ_rng R ⟨v, rfl⟩
  have hχ_zero : ∀ (R : ℕ) v, (R : ℝ) + 1 < |v| → χ R v = 0 := fun R v hv ↦
    (notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ by
      have hcb := hχ_supp R hm; simp only [Metric.mem_closedBall, dist_zero_right,
        Real.norm_eq_abs] at hcb; linarith).eq_of_nhds
  have hχ'_bd : ∀ R v, |deriv (χ R) v| ≤ c_cut := fun R v ↦ by
    have hg := hχ_grad R v
    rwa [gradient_eq_deriv', Real.norm_eq_abs, show (R : ℝ) + 1 - R = 1 by ring, div_one] at hg
  have hχ'_supp : ∀ (R : ℕ) v, deriv (χ R) v ≠ 0 → (R : ℝ) ≤ |v| ∧ |v| ≤ (R : ℝ) + 1 :=
    fun R v hv ↦ by
      by_contra hnot
      have hconst : χ R =ᶠ[𝓝 v] fun _ ↦ χ R v := by
        rcases lt_or_ge |v| (R : ℝ) with hlt | hge
        · have hv_m : v ∈ Metric.ball (0 : ℝ) (R : ℝ) := by
            simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hlt
          filter_upwards [Metric.isOpen_ball.mem_nhds hv_m] with y hy
          rw [hχ_one R (Metric.ball_subset_closedBall hy),
            hχ_one R (Metric.ball_subset_closedBall hv_m)]; rfl
        · have hgt : (R : ℝ) + 1 < |v| := (lt_or_ge _ _).resolve_right fun h1 ↦ hnot ⟨hge, h1⟩
          have hncb : v ∉ Metric.closedBall (0 : ℝ) ((R : ℝ) + 1) := by
            simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; linarith
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ hncb (hχ_supp R hm)] with
            y hy; simp [hy, hχ_zero R v hgt]
      exact hv (hconst.deriv_eq.trans (deriv_const v (χ R v)))
  have hχ_c : ∀ R, Continuous (χ R) := fun R ↦ (hχ_cd R).continuous
  have hχ'_c : ∀ R, Continuous (deriv (χ R)) := fun R ↦
    ((contDiff_succ_iff_deriv (n := 0)).mp ((hχ_cd R).of_le (by simp))).2.2.continuous
  have hsupp_int : ∀ (R : ℕ) {u F : ℝ → ℝ}, Continuous u → Continuous F →
      (∀ v ∉ Icc (-((R : ℝ) + 1)) ((R : ℝ) + 1), u v = 0) → Integrable (fun v ↦ u v * F v) :=
    fun R {u F} hu hF h0 ↦ ((hu.mul hF).integrableOn_Icc (a := -((R : ℝ) + 1))
      (b := (R : ℝ) + 1)).integrable_of_ae_notMem_eq_zero (Eventually.of_forall fun v hv ↦ by
        simp [h0 v hv])
  have hχ_int : ∀ (R : ℕ) {F : ℝ → ℝ}, Continuous F → Integrable (fun v ↦ χ R v * F v) :=
    fun R {F} hF ↦ hsupp_int R (hχ_c R) hF fun v hv ↦ hχ_zero R v (by
      by_contra hle; exact hv (abs_le.mp (not_lt.mp hle)))
  have hχ'_int : ∀ (R : ℕ) {F : ℝ → ℝ}, Continuous F →
      Integrable (fun v ↦ deriv (χ R) v * F v) := fun R {F} hF ↦
    hsupp_int R (hχ'_c R) hF fun v hv ↦ by by_contra hnz; exact hv (abs_le.mp (hχ'_supp R v hnz).2)
  have hχ_ineq : ∀ R : ℕ, ∫ v, χ R v * g v ^ 2 * p v ≤
      (∫ v, χ R v * (deriv g v ^ 2 / Φ'' v) * p v) +
        2 * |∫ v, deriv (χ R) v * g v * w v * p v| +
        |∫ v, deriv (χ R) v * Φ' v * w v ^ 2 * p v| := fun R ↦ by
    have hχ_d := (hχ_cd R).differentiable (by simp)
    have hI_gwp : Integrable fun v ↦ deriv (χ R) v * g v * w v * p v :=
      (hχ'_int R ((hg_c.mul hw_c).mul hp_c)).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
    have hI_dgwp : Integrable fun v ↦ χ R v * deriv g v * w v * p v :=
      (hχ_int R ((hg'_c.mul hw_c).mul hp_c)).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
    have hI_ww'p : Integrable fun v ↦ deriv (χ R) v * w v * w' v * p v :=
      (hχ'_int R ((hw_c.mul hw'_c).mul hp_c)).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
    have hΦ'' : Integrable fun v ↦ χ R v * Φ'' v * w v ^ 2 * p v :=
      (hχ_int R ((hΦ''_c.mul (hw_c.pow 2)).mul hp_c)).congr
        (Eventually.of_forall fun _ ↦ by dsimp; ring)
    let I_g2 := ∫ v, χ R v * g v ^ 2 * p v; let I_dgw := ∫ v, χ R v * deriv g v * w v * p v
    let I_egw := ∫ v, deriv (χ R) v * g v * w v * p v
    let I_Φw2 := ∫ v, χ R v * Φ'' v * w v ^ 2 * p v
    let I_w'2 := ∫ v, χ R v * w' v ^ 2 * p v; let I_eww' := ∫ v, deriv (χ R) v * w v * w' v * p v
    have hibp1 : I_g2 = I_dgw + I_egw := by
      have h1 := integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := fun v ↦ χ R v * g v) (v := fun v ↦ -h v)
        (u' := fun v ↦ deriv (χ R) v * g v + χ R v * deriv g v) (v' := fun v ↦ -(g v * p v))
        (fun v _ ↦ ((hχ_d v).hasDerivAt.mul (hg_d v).hasDerivAt).congr_deriv (by ring))
        (fun v _ ↦ (hh_d v).neg)
        ((hχ_int R ((hg_c.pow 2).mul hp_c)).neg.congr (Eventually.of_forall fun _ ↦ by dsimp; ring))
        ((hI_gwp.add hI_dgwp).congr (Eventually.of_forall fun v ↦ by dsimp; rw [← hw_p v]; ring))
        ((hχ_int R ((hg_c.mul hw_c).mul hp_c)).congr
          (Eventually.of_forall fun v ↦ by dsimp; rw [← hw_p v]; ring))
      rw [show ∫ v, (χ R v * g v) * -(g v * p v) = -I_g2 by
          rw [← integral_neg]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; ring),
        show -∫ v, (deriv (χ R) v * g v + χ R v * deriv g v) * -h v = -(I_egw + I_dgw) by
          rw [← integral_add hI_gwp hI_dgwp]
          exact congrArg Neg.neg (integral_congr_ae
            (Eventually.of_forall fun v ↦ by dsimp; rw [← hw_p v]; ring))] at h1
      linarith
    have hibp2 : I_dgw = I_Φw2 + I_w'2 + I_eww' := by
      have h2 := integral_mul_deriv_eq_deriv_mul_of_integrable
        (u := χ R) (v := fun x ↦ w x * w' x * p x) (u' := deriv (χ R))
        (v' := fun x ↦ (w' x ^ 2 + Φ'' x * w x ^ 2 - deriv g x * w x) * p x)
        (fun v _ ↦ (hχ_d v).hasDerivAt)
        (fun v _ ↦ (((hw_d v).mul (hw'_d v)).mul (hp_d v)).congr_deriv
          (by dsimp [Φ', Φ'', w'']; ring))
        (hχ_int R ((((hw'_c.pow 2).add (hΦ''_c.mul (hw_c.pow 2))).sub (hg'_c.mul hw_c)).mul hp_c))
        (hI_ww'p.congr (Eventually.of_forall fun _ ↦ by dsimp; ring))
        ((hχ_int R ((hw_c.mul hw'_c).mul hp_c)).congr (Eventually.of_forall fun _ ↦ by dsimp))
      have hw'2 : Integrable fun v ↦ χ R v * w' v ^ 2 * p v :=
        (hχ_int R ((hw'_c.pow 2).mul hp_c)).congr (Eventually.of_forall fun _ ↦ by dsimp; ring)
      rw [show ∫ v, χ R v * ((w' v ^ 2 + Φ'' v * w v ^ 2 - deriv g v * w v) * p v) =
          I_w'2 + I_Φw2 - I_dgw by
          rw [integral_congr_ae (Eventually.of_forall fun v ↦
            show χ R v * ((w' v ^ 2 + Φ'' v * w v ^ 2 - deriv g v * w v) * p v) =
              (χ R v * w' v ^ 2 * p v + χ R v * Φ'' v * w v ^ 2 * p v) -
                χ R v * deriv g v * w v * p v by ring),
            integral_sub (f := fun v ↦ χ R v * w' v ^ 2 * p v + χ R v * Φ'' v * w v ^ 2 * p v)
              (hw'2.add hΦ'') hI_dgwp, integral_add hw'2 hΦ''],
        show -∫ v, deriv (χ R) v * (w v * w' v * p v) = -I_eww' from
          congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; ring))] at h2
      linarith
    have hE_sum : I_egw + I_eww' = ∫ v, deriv (χ R) v * Φ' v * w v ^ 2 * p v := by
      rw [← integral_add hI_gwp hI_ww'p]
      exact integral_congr_ae (Eventually.of_forall fun v ↦ by dsimp [w', Φ']; ring)
    have h2MQ : 2 * I_dgw - I_Φw2 ≤ ∫ v, χ R v * (deriv g v ^ 2 / Φ'' v) * p v := by
      have hg'2 : Integrable fun v ↦ χ R v * (deriv g v ^ 2 / Φ'' v) * p v :=
        (hχ_int R (((hg'_c.pow 2).div hΦ''_c fun v ↦ (hΦ''_pos v).ne').mul hp_c)).congr
          (Eventually.of_forall fun _ ↦ by dsimp; ring)
      change 2 * I_dgw - I_Φw2 ≤ _
      rw [show 2 * I_dgw = ∫ v, 2 * (χ R v * deriv g v * w v * p v) from
        (integral_const_mul 2 _).symm, ← integral_sub (hI_dgwp.const_mul 2) hΦ'']
      refine integral_mono ((hI_dgwp.const_mul 2).sub hΦ'') hg'2 fun v ↦ ?_
      have hid : χ R v * (deriv g v ^ 2 / Φ'' v) * p v -
          (2 * (χ R v * deriv g v * w v * p v) - χ R v * Φ'' v * w v ^ 2 * p v) =
          χ R v * p v * ((deriv g v - Φ'' v * w v) ^ 2 / Φ'' v) := by
        dsimp [Φ'']; field_simp [(hΦ''_pos v).ne']; ring
      linarith [mul_nonneg (mul_nonneg (hχ_mem R v).1 (hp_pos v).le)
        (div_nonneg (sq_nonneg (deriv g v - Φ'' v * w v)) (hΦ''_pos v).le)]
    have hW_nn : 0 ≤ I_w'2 :=
      integral_nonneg fun v ↦ mul_nonneg (mul_nonneg (hχ_mem R v).1 (sq_nonneg _)) (hp_pos v).le
    linarith [le_abs_self I_egw, neg_le_abs (∫ v, deriv (χ R) v * Φ' v * w v ^ 2 * p v)]
  have hcut_tend : ∀ {F : ℝ → ℝ}, Continuous F → (∀ v, 0 ≤ F v) →
      Integrable (fun v ↦ F v * p v) →
      Tendsto (fun R : ℕ ↦ ∫ v, χ R v * F v * p v) atTop (𝓝 (∫ v, F v * p v)) :=
    fun {F} hF_c hF_nn hF_int ↦
      tendsto_integral_filter_of_dominated_convergence (fun v ↦ F v * p v)
        (Eventually.of_forall fun R ↦ (((hχ_c R).mul hF_c).mul hp_c).aestronglyMeasurable)
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hχ_mem R v).1 (hF_nn v)) (hp_pos v).le)]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hF_nn v) (hχ_mem R v).2)
            (hp_pos v).le) hF_int (Eventually.of_forall fun v ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |v|
        refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun R hR ↦ ?_)
        have hcb : v ∈ Metric.closedBall (0 : ℝ) (R : ℝ) := by
          simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
            hN.le.trans (by exact_mod_cast hR)
        simp [hχ_one R hcb])
  have hL_tend := hcut_tend (hg_c.pow 2) (fun _ ↦ sq_nonneg _) hg2_int
  have hR_tend := hcut_tend ((hg'_c.pow 2).div hΦ''_c fun v ↦ (hΦ''_pos v).ne')
    (fun v ↦ div_nonneg (sq_nonneg _) (hΦ''_pos v).le) hg'2_int
  have hE1_tend : Tendsto (fun R : ℕ ↦ |∫ v, deriv (χ R) v * g v * w v * p v|) atTop (𝓝 0) := by
    have hgabs : Integrable (fun v ↦ |g v| * p v) := hg_int.norm.congr (Eventually.of_forall fun v ↦
      by dsimp only [p]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hZ)])
    let tailSet : ℕ → Set ℝ := fun R ↦ {v : ℝ | (R : ℝ) ≤ |v|}
    have htail : Tendsto (fun R : ℕ ↦ ∫ v, (tailSet R).indicator (fun x ↦ |g x| * p x) v)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ |g v| * p v)
        (Eventually.of_forall fun _ ↦ ((hg_c.abs.mul hp_c).aestronglyMeasurable).indicator
          (measurableSet_le measurable_const continuous_abs.measurable))
        (Eventually.of_forall fun R ↦ Eventually.of_forall fun v ↦ by
          rw [Real.norm_of_nonneg (indicator_nonneg (s := tailSet R)
            (fun x _ ↦ mul_nonneg (abs_nonneg _) (hp_pos x).le) v)]
          by_cases hv : v ∈ tailSet R <;> simp [hv, mul_nonneg (abs_nonneg (g v)) (hp_pos v).le])
        hgabs (Eventually.of_forall fun v ↦ by
          obtain ⟨N, hN⟩ := exists_nat_gt |v|
          refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun R hR ↦ ?_)
          symm; exact indicator_of_notMem (not_le_of_gt (hN.trans_le (by exact_mod_cast hR))) _)
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun R ↦ ?_)
      (by simpa using htail.const_mul (c_cut * Mw))
    have hcont_gwp : Continuous fun v ↦ g v * w v * p v := (hg_c.mul hw_c).mul hp_c
    refine abs_integral_le_integral_abs.trans ((integral_mono
      ((hχ'_int R hcont_gwp).abs.congr (Eventually.of_forall fun _ ↦ by
        dsimp only; simp only [abs_mul, mul_assoc]))
      ((hgabs.indicator (measurableSet_le measurable_const continuous_abs.measurable)).const_mul
        (c_cut * Mw)) fun v ↦ ?_).trans_eq (integral_const_mul _ _))
    by_cases hnz : deriv (χ R) v = 0
    · simp only [hnz, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hc_cut hMw.le) (indicator_nonneg (s := tailSet R)
        (fun x _ ↦ mul_nonneg (abs_nonneg (g x)) (hp_pos x).le) v)
    · rw [indicator_of_mem (hχ'_supp R v hnz).1, abs_mul, abs_mul, abs_mul, abs_of_pos (hp_pos v)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (hχ'_bd R v)
        (abs_nonneg (g v))) (hw_le v) (abs_nonneg (w v)) (by positivity)) (hp_pos v).le).trans_eq
        (by ring)
  have hE12_tend : Tendsto (fun R : ℕ ↦ |∫ v, deriv (χ R) v * Φ' v * w v ^ 2 * p v|) atTop
      (𝓝 0) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max R₀ 1)
    have hbd : ∀ᶠ R : ℕ in atTop, |∫ v, deriv (χ R) v * Φ' v * w v ^ 2 * p v| ≤
        (c_cut * Mw ^ 2) * (p (-(R : ℝ)) + p (R : ℝ)) := by
      filter_upwards [eventually_ge_atTop N₀] with R hR
      have hR0 : R₀ ≤ (R : ℝ) := (le_max_left _ _).trans (hN₀.trans (by exact_mod_cast hR))
      let S_L := Icc (-((R : ℝ) + 1)) (-(R : ℝ)); let S_R := Icc (R : ℝ) ((R : ℝ) + 1)
      let f_abs : ℝ → ℝ := fun v ↦ |Φ' v| * p v
      have hf_c : Continuous f_abs := hΦ'_c.abs.mul hp_c
      have hfL : Integrable (S_L.indicator f_abs) :=
        hf_c.integrableOn_Icc.integrable_indicator measurableSet_Icc
      have hfR : Integrable (S_R.indicator f_abs) :=
        hf_c.integrableOn_Icc.integrable_indicator measurableSet_Icc
      have hf_nn : ∀ v, 0 ≤ f_abs v := fun v ↦ mul_nonneg (abs_nonneg _) (hp_pos v).le
      have hcont_Φwp : Continuous fun v ↦ Φ' v * w v ^ 2 * p v := (hΦ'_c.mul (hw_c.pow 2)).mul hp_c
      have hdom : |∫ v, deriv (χ R) v * Φ' v * w v ^ 2 * p v| ≤
          (c_cut * Mw ^ 2) * ((∫ v in S_L, f_abs v) + ∫ v in S_R, f_abs v) := by
        refine abs_integral_le_integral_abs.trans ((integral_mono
          ((hχ'_int R hcont_Φwp).abs.congr (Eventually.of_forall fun _ ↦ by
            dsimp only; simp only [abs_mul, mul_assoc]))
          (((hfL.add hfR).const_mul (c_cut * Mw ^ 2)).congr (Eventually.of_forall fun _ ↦ by
            dsimp only [Pi.add_apply])) fun v ↦ ?_).trans_eq ?_)
        · by_cases hnz : deriv (χ R) v = 0
          · simp only [hnz, zero_mul, abs_zero]
            exact mul_nonneg (mul_nonneg hc_cut (sq_nonneg _)) (add_nonneg
              (indicator_nonneg (s := S_L) (fun x _ ↦ hf_nn x) v)
              (indicator_nonneg (s := S_R) (fun x _ ↦ hf_nn x) v))
          · have hs := hχ'_supp R v hnz
            have hsum_le : f_abs v ≤ S_L.indicator f_abs v + S_R.indicator f_abs v := by
              rcases le_or_gt 0 v with h0 | h0
              · rw [abs_of_nonneg h0] at hs
                have hvR : v ∈ S_R := hs
                linarith [indicator_of_mem hvR f_abs,
                  indicator_nonneg (s := S_L) (fun x _ ↦ hf_nn x) v]
              · rw [abs_of_neg h0] at hs
                have hvL : v ∈ S_L := ⟨by linarith [hs.2], by linarith [hs.1]⟩
                linarith [indicator_of_mem hvL f_abs,
                  indicator_nonneg (s := S_R) (fun x _ ↦ hf_nn x) v]
            rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (hp_pos v)]
            have hwv : |w v| ≤ Mw := hw_le v
            have h1 := mul_le_mul (mul_le_mul_of_nonneg_right (hχ'_bd R v) (abs_nonneg (Φ' v)))
              (pow_le_pow_left₀ (abs_nonneg (w v)) hwv 2) (sq_nonneg _) (by positivity)
            exact ((mul_le_mul_of_nonneg_right h1 (hp_pos v).le).trans_eq
              (by dsimp [f_abs]; ring)).trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
        · rw [integral_const_mul, integral_add hfL hfR,
            integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
      have hSL : ∫ v in S_L, f_abs v ≤ p (-(R : ℝ)) := by
        have hc : ∫ v in -((R : ℝ) + 1)..-(R : ℝ), f_abs v =
            ∫ v in -((R : ℝ) + 1)..-(R : ℝ), -deriv Φ v * p v :=
          intervalIntegral.integral_congr fun v hv ↦ by
            rw [uIcc_of_le (by linarith)] at hv
            dsimp [f_abs, Φ']; rw [abs_of_nonpos (hΦ'_L v (hv.2.trans (by linarith)))]
        rw [show S_L = Icc (-((R : ℝ) + 1)) (-(R : ℝ)) from rfl, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith), hc,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := p) (fun v _ ↦ hp_d v)
            ((hΦ'_c.neg.mul hp_c).intervalIntegrable _ _)]
        linarith [(hp_pos (-((R : ℝ) + 1))).le]
      have hSR : ∫ v in S_R, f_abs v ≤ p (R : ℝ) := by
        have hneg : ∫ v in (R : ℝ)..((R : ℝ) + 1), f_abs v =
            -∫ v in (R : ℝ)..((R : ℝ) + 1), -deriv Φ v * p v := by
          rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun v hv ↦ ?_
          rw [uIcc_of_le (by linarith)] at hv
          dsimp [f_abs, Φ']; rw [abs_of_nonneg (hΦ'_R v (hR0.trans hv.1))]; ring
        rw [show S_R = Icc (R : ℝ) ((R : ℝ) + 1) from rfl, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith), hneg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (f := p) (fun v _ ↦ hp_d v)
            ((hΦ'_c.neg.mul hp_c).intervalIntegrable _ _)]
        linarith [(hp_pos ((R : ℝ) + 1)).le]
      nlinarith [mul_nonneg hc_cut (sq_nonneg Mw)]
    have hp_lim : Tendsto (fun R : ℕ ↦ (c_cut * Mw ^ 2) * (p (-(R : ℝ)) + p (R : ℝ))) atTop
        (𝓝 0) := by
      simpa using ((hp_tend.2.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).add
        (hp_tend.1.comp tendsto_natCast_atTop_atTop)).const_mul (c_cut * Mw ^ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp_lim
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hbd
  exact le_of_tendsto_of_tendsto' hL_tend (by
    simpa using (hR_tend.add (hE1_tend.const_mul 2)).add hE12_tend) hχ_ineq

/-- Strict log-concavity of `prodPhi m`: for every $m \ge 1$ and $u \in \mathbb{R}$,
`0 < deriv (deriv (prodLog m)) u`. -/
theorem deriv2_prodLog_pos {m : ℕ} (hm : 1 ≤ m) : ∀ u : ℝ, 0 < deriv (deriv (prodLog m)) u := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro u
    rw [show deriv (prodLog 1) = Real.exp from by
      ext x; rw [show prodLog 1 = Real.exp from funext prodLog_one, Real.deriv_exp], Real.deriv_exp]
    exact Real.exp_pos u
  | succ m hm ih =>
    intro u₀; let Z := prodPhi (m + 1) u₀; have hZ : 0 < Z := prodPhi_pos (by omega) u₀
    let Φ : ℝ → ℝ := fun v ↦ prodLog m v + Real.exp (u₀ - v)
    let p : ℝ → ℝ := fun v ↦ Real.exp (-Φ v) / Z; let ψ : ℝ → ℝ := fun v ↦ Real.exp (u₀ - v)
    let E := ∫ v, ψ v * p v; let g : ℝ → ℝ := fun v ↦ ψ v - E
    have hp_eq : p = fun v ↦ prodPhi m v * prodKer0 (u₀ - v) / Z := funext fun v ↦ by
      dsimp [p, Φ, prodKer0]; rw [neg_add, Real.exp_add, prodPhi_eq_exp_neg_prodLog hm v]
    obtain ⟨hp_int, hp1, hψ_int, hψ2_int, _, hL2_eq⟩ := deriv2_prodLog_succ_eq_sub hm u₀
    rw [← hp_eq] at hp_int hp1 hψ_int hψ2_int hL2_eq
    change deriv (deriv (prodLog (m + 1))) u₀ = E - ∫ v, g v ^ 2 * p v at hL2_eq
    have hL_cd := prodLog_contDiff hm; have hL_d := hL_cd.differentiable (by decide)
    have hL'_cd : ContDiff ℝ 1 (deriv (prodLog m)) := (contDiff_succ_iff_deriv.mp hL_cd).2.2
    have hL'_d := hL'_cd.differentiable (by decide)
    have hL''_c : Continuous (deriv (deriv (prodLog m))) :=
      (contDiff_succ_iff_deriv (n := 0)).mp hL'_cd |>.2.2.continuous
    have hΦ_cd : ContDiff ℝ 2 Φ := hL_cd.add ((contDiff_const.sub contDiff_id).exp)
    have hp_pos : ∀ v, 0 < p v := fun v ↦ div_pos (Real.exp_pos _) hZ
    have hsub_d : ∀ x, HasDerivAt (fun t : ℝ ↦ Real.exp (u₀ - t)) (-Real.exp (u₀ - x)) x :=
      fun x ↦ (((hasDerivAt_const x u₀).sub (hasDerivAt_id x)).exp).congr_deriv (by dsimp; ring)
    have hΦ'_eq : ∀ v, deriv Φ v = deriv (prodLog m) v - Real.exp (u₀ - v) := fun v ↦
      (((hL_d v).hasDerivAt.add (hsub_d v)).congr_deriv (by ring)).deriv
    have hΦ''_eq : ∀ v, deriv (deriv Φ) v =
        deriv (deriv (prodLog m)) v + Real.exp (u₀ - v) := fun v ↦ by
      rw [show deriv Φ = fun x ↦ deriv (prodLog m) x - Real.exp (u₀ - x) from funext hΦ'_eq]
      exact (((hL'_d v).hasDerivAt.sub (hsub_d v)).congr_deriv (by ring)).deriv
    have hΦ''_pos : ∀ v, 0 < deriv (deriv Φ) v := fun v ↦ by
      rw [hΦ''_eq v]; exact add_pos (ih v) (Real.exp_pos _)
    have hg_cd : ContDiff ℝ 1 g := ((contDiff_const.sub contDiff_id).exp).sub contDiff_const
    have hg'_eq : ∀ v, deriv g v = -Real.exp (u₀ - v) := fun v ↦ ((hsub_d v).sub_const E).deriv
    have hg_int : Integrable (fun v ↦ g v * p v) :=
      (hψ_int.sub (hp_int.const_mul E)).congr (Eventually.of_forall fun _ ↦ by dsimp [g]; ring)
    have hg_zero : ∫ v, g v * p v = 0 := by
      rw [show (fun v ↦ g v * p v) = fun v ↦ ψ v * p v - E * p v from funext fun _ ↦ by
        dsimp [g]; ring, integral_sub hψ_int (hp_int.const_mul E), integral_const_mul, hp1]
      change E - E * 1 = 0; ring
    have hg2_int : Integrable (fun v ↦ g v ^ 2 * p v) := by
      refine ((hψ2_int.const_mul 2).add (hp_int.const_mul (2 * E ^ 2))).mono'
        ((hg_cd.continuous.pow 2).mul (hΦ_cd.continuous.neg.rexp.div_const Z)).aestronglyMeasurable
        (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp_pos v).le)]
      exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (ψ v + E)] :
        (ψ v - E) ^ 2 ≤ 2 * ψ v ^ 2 + 2 * E ^ 2) (hp_pos v).le).trans_eq
        (by simp only [Pi.add_apply]; dsimp [ψ]; ring)
    have hg'2_int : Integrable (fun v ↦ (deriv g v ^ 2 / deriv (deriv Φ) v) * p v) := by
      have hcont : Continuous (fun v ↦ (deriv g v ^ 2 / deriv (deriv Φ) v) * p v) := by
        rw [show deriv g = fun v ↦ -Real.exp (u₀ - v) from funext hg'_eq,
          show deriv (deriv Φ) = fun v ↦ deriv (deriv (prodLog m)) v + Real.exp (u₀ - v) from
            funext hΦ''_eq]
        exact (((continuous_const.sub continuous_id).rexp.neg.pow 2).div
          (hL''_c.add (continuous_const.sub continuous_id).rexp)
          fun v ↦ (add_pos (ih v) (Real.exp_pos _)).ne').mul
          (hΦ_cd.continuous.neg.rexp.div_const Z)
      refine hψ_int.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (hΦ''_pos v).le) (hp_pos v).le)]
      refine mul_le_mul_of_nonneg_right ?_ (hp_pos v).le
      rw [hg'_eq v, neg_sq, hΦ''_eq v, sq, div_le_iff₀ (add_pos (ih v) (Real.exp_pos _))]
      have := ih v; nlinarith [Real.exp_pos (u₀ - v)]
    have hL'_mono : StrictMono (deriv (prodLog m)) := strictMono_of_deriv_pos ih
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    obtain ⟨Ca, hCa, hphi_exp⟩ := prodPhi_le_exp_neg hm (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hL_tend : Tendsto (deriv (prodLog m)) atTop atTop := by
      have hge : ∀ v : ℝ, 1 ≤ v →
          (1 / 2 * (m : ℝ) * ((v / (m : ℝ)) ^ 2 / 2) - Real.log Ca - prodLog m 0) / v ≤
            deriv (prodLog m) v := fun v hv ↦ by
        have hv0 := zero_le_one.trans hv
        have hexp_sq := Real.pow_div_factorial_le_exp (v / (m : ℝ)) (div_nonneg hv0 hm_pos.le) 2
        rw [show (2! : ℝ) = 2 by norm_num] at hexp_sq
        have h1 := Real.log_le_log (prodPhi_pos hm v) (hphi_exp v hv0)
        rw [Real.log_mul hCa.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        have hmvt := (convex_Icc 0 v).image_sub_le_mul_sub_of_deriv_le hL_cd.continuous.continuousOn
          (fun t _ ↦ (hL_d t).differentiableWithinAt)
          (fun t ht ↦ hL'_mono.monotone (interior_subset ht).2)
          0 (left_mem_Icc.mpr hv0) v (right_mem_Icc.mpr hv0) hv0
        rw [sub_zero] at hmvt; rw [div_le_iff₀ (zero_lt_one.trans_le hv)]
        linarith [mul_le_mul_of_nonneg_left hexp_sq (by positivity : 0 ≤ 1 / 2 * (m : ℝ)),
          show -prodLog m v ≤ Real.log Ca - 1 / 2 * (m : ℝ) * Real.exp (v / (m : ℝ)) from
            by rw [prodLog_def, neg_neg]; linarith]
      refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 1).mono hge) ?_
      refine ((tendsto_id.const_mul_atTop (by positivity : 0 < 1 / (4 * (m : ℝ)))).atTop_add
        (by simpa using tendsto_inv_atTop_zero.const_mul (-(Real.log Ca + prodLog m 0)))).congr'
        ((eventually_ge_atTop 1).mono fun v hv ↦ ?_)
      simp only [id_eq]; field_simp [hm_pos.ne', (zero_lt_one.trans_le hv).ne']; ring
    obtain ⟨V1, hV1⟩ := eventually_atTop.mp (hL_tend.eventually_ge_atTop 2)
    let V_pos : ℝ := max (max V1 u₀) 1
    have hΦ'_R : ∀ v ≥ V_pos, 1 ≤ deriv Φ v := fun v hv ↦ by
      have h1 := hV1 v ((le_max_left _ _).trans ((le_max_left _ _).trans hv))
      have h2 : u₀ - v ≤ 0 := by linarith [(le_max_right V1 u₀).trans ((le_max_left _ _).trans hv)]
      rw [hΦ'_eq v]; linarith [Real.exp_le_one_iff.mpr h2]
    let B₀ := deriv (prodLog m) 0; have hB₀ : 0 < B₀ := deriv_prodLog_pos hm 0
    let V_neg : ℝ := min 0 (u₀ - Real.log (max (2 * B₀) 1))
    have hΦ'_L : ∀ t ≤ V_neg, deriv Φ t ≤ -(1 / 2) * Real.exp (u₀ - t) ∧
        1 ≤ Real.exp (u₀ - t) := fun t ht ↦ by
      have hexp_ge : max (2 * B₀) 1 ≤ Real.exp (u₀ - t) :=
        (Real.exp_log (lt_max_of_lt_right one_pos)).symm.trans_le
          (Real.exp_le_exp.mpr (by linarith [ht.trans (min_le_right _ _)]))
      have hL'_le := hL'_mono.monotone (ht.trans (min_le_left _ _))
      rw [hΦ'_eq t]
      exact ⟨by linarith [le_max_left (2 * B₀) 1], (le_max_right (2 * B₀) 1).trans hexp_ge⟩
    let R₀ := max V_pos (-V_neg)
    have hΦ'_sign : ∃ R₀ ≥ 0, (∀ v ≥ R₀, 0 ≤ deriv Φ v) ∧ (∀ v ≤ -R₀, deriv Φ v ≤ 0) :=
      ⟨R₀, le_max_of_le_left (by positivity : (0 : ℝ) ≤ V_pos),
        fun v hv ↦ by linarith [hΦ'_R v ((le_max_left _ _).trans hv)], fun v hv ↦ by
          have hvL : v ≤ V_neg := by linarith [le_max_right V_pos (-V_neg)]
          linarith [(hΦ'_L v hvL).1, Real.exp_pos (u₀ - v)]⟩
    obtain ⟨_, ⟨C₀, _, hphi_bd0⟩, _⟩ := prodPhi_contDiff_and_bounds hm
    have hpv_eq : ∀ v, p v = prodPhi m v * prodKer0 (u₀ - v) / Z := fun v ↦ congrFun hp_eq v
    have hp_tend : Tendsto p atTop (𝓝 0) ∧ Tendsto p atBot (𝓝 0) := by
      have hlim1 : Tendsto (fun v ↦ (C₀ / Z) * Real.exp (-v / 2)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.atBot_div_const two_pos)).const_mul (C₀ / Z)
      have hlim2 : Tendsto (fun v ↦ (C₀ * Real.exp (-u₀) / Z) * Real.exp (v / 2)) atBot (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp
          (tendsto_id.atBot_div_const two_pos)).const_mul (C₀ * Real.exp (-u₀) / Z)
      refine ⟨squeeze_zero (fun v ↦ (hp_pos v).le) (fun v ↦ ?_) hlim1,
        squeeze_zero (fun v ↦ (hp_pos v).le) (fun v ↦ ?_) hlim2⟩
      · rw [hpv_eq v]; exact (div_le_div_of_nonneg_right (mul_le_mul ((le_abs_self _).trans
          (hphi_bd0 v)) (prodKer0_le_one _) (prodKer0_pos _).le (by positivity)) hZ.le).trans_eq
          (by ring)
      · rw [hpv_eq v]; refine (div_le_div_of_nonneg_right (mul_le_mul ((le_abs_self _).trans
          (hphi_bd0 v)) (prodKer0_le_exp_neg _) (prodKer0_pos _).le (by positivity)) hZ.le).trans_eq
          ?_
        rw [mul_assoc C₀, ← Real.exp_add, show -v / 2 + -(u₀ - v) = -u₀ + v / 2 by ring,
          Real.exp_add]; ring
    have hh_neg : ∀ v, ∫ t in Ioi v, g t * p t = -∫ t in Iic v, g t * p t := fun v ↦ by
      have hsum := integral_add_compl (s := Iic v) measurableSet_Iic hg_int
      rw [compl_Iic] at hsum; dsimp [p] at hsum ⊢; linarith [hg_zero]
    have hw_bd : ∃ Mw > 0, ∀ v : ℝ, |(∫ t in Ioi v, g t * p t) / p v| ≤ Mw := by
      have hV_pos_bd : ∀ v ≥ V_pos, |(∫ t in Ioi v, g t * p t) / p v| ≤ 1 + |E| := fun v hv ↦ by
        obtain ⟨hexp_int, hexp_val⟩ := (integrableOn_exp_neg_abs_half one_pos v).1
        simp only [one_mul, div_one] at hexp_int hexp_val
        rw [abs_div, abs_of_pos (hp_pos v), div_le_iff₀ (hp_pos v)]
        refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hg_int.integrableOn.abs
          (hexp_int.const_mul _) measurableSet_Ioi fun t (ht : v < t) ↦ ?_).trans_eq (by
            rw [integral_const_mul, hexp_val, mul_one]))
        have hu0 : u₀ - t ≤ 0 := by
          linarith [(le_max_right V1 u₀).trans ((le_max_left _ _).trans (hv.trans ht.le))]
        have hg_le : |g t| ≤ 1 + |E| := (abs_sub _ _).trans (by
          rw [abs_of_pos (Real.exp_pos _)]; linarith [Real.exp_le_one_iff.mpr hu0])
        have hmvt := (convex_Icc v t).mul_sub_le_image_sub_of_le_deriv hΦ_cd.continuous.continuousOn
          (fun x _ ↦ ((hΦ_cd.differentiable (by decide)) x).differentiableWithinAt)
          (fun x hx ↦ hΦ'_R x (hv.trans (interior_subset hx).1))
          v (left_mem_Icc.mpr ht.le) t (right_mem_Icc.mpr ht.le) ht.le
        have hp_le : p t ≤ p v * Real.exp (-(t - v)) := by
          dsimp [p]; rw [div_mul_eq_mul_div, ← Real.exp_add]
          exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hZ.le
        rw [abs_mul, abs_of_pos (hp_pos t)]
        exact (mul_le_mul hg_le hp_le (hp_pos t).le (by positivity)).trans_eq (by ring)
      have hV_neg_bd : ∀ v ≤ V_neg, |(∫ t in Ioi v, g t * p t) / p v| ≤ 2 * (1 + |E|) :=
          fun v hv ↦ by
        let F_aux : ℝ → ℝ := fun t ↦ Real.exp (u₀ - t) * Real.exp (-(1 / 2) * Real.exp (u₀ - t))
        have hF_int : Integrable F_aux := by
          refine ((integrable_exp_mul_prodKer0 one_pos).comp_sub_left
            (u₀ + Real.log (1 / 2))).const_mul 2 |>.congr (Eventually.of_forall fun t ↦ ?_)
          dsimp [F_aux, prodKer0]; rw [one_mul, show u₀ + Real.log (1 / 2) - t =
            Real.log (1 / 2) + (u₀ - t) by ring, Real.exp_add, Real.exp_log (by norm_num),
            ← neg_mul]; ring
        have hF_val : ∫ t in Iic v, F_aux t ≤ 2 * Real.exp (-(1 / 2) * Real.exp (u₀ - v)) := by
          have hlim := intervalIntegral_tendsto_integral_Iic v hF_int.integrableOn tendsto_id
          simp only [id_eq] at hlim
          refine le_of_tendsto hlim ((eventually_le_atBot v).mono fun a _ ↦ ?_)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦
              2 * Real.exp (-(1 / 2) * Real.exp (u₀ - x))) (fun t _ ↦ ((((hsub_d t).const_mul
                (-(1 / 2 : ℝ))).exp).const_mul 2).congr_deriv (by dsimp [F_aux]; ring))
            ((by unfold F_aux; fun_prop : Continuous F_aux).intervalIntegrable a v)]
          linarith [Real.exp_pos (-(1 / 2) * Real.exp (u₀ - a))]
        rw [hh_neg v, neg_div, abs_neg, abs_div, abs_of_pos (hp_pos v), div_le_iff₀ (hp_pos v)]
        let K := (1 + |E|) * p v * Real.exp ((1 / 2) * Real.exp (u₀ - v))
        have hmono : ∫ t in Iic v, |g t * p t| ≤ ∫ t in Iic v, K * F_aux t := by
          refine setIntegral_mono_on hg_int.integrableOn.abs (hF_int.integrableOn.const_mul K)
            measurableSet_Iic fun t (ht : t ≤ v) ↦ ?_
          have hg_le : |g t| ≤ (1 + |E|) * Real.exp (u₀ - t) := by
            dsimp [g]; have := (abs_sub (Real.exp (u₀ - t)) E).trans
              (by rw [abs_of_pos (Real.exp_pos _)])
            linarith [le_mul_of_one_le_right (abs_nonneg E) (hΦ'_L t (ht.trans hv)).2]
          have hmvt := (convex_Icc t v).image_sub_le_mul_sub_of_deriv_le
            (f := fun y ↦ Φ y - 1 / 2 * Real.exp (u₀ - y)) (C := 0)
            (hΦ_cd.continuous.sub ((continuous_const.sub continuous_id).rexp.const_mul
              (1 / 2))).continuousOn
            (fun x _ ↦ (((hΦ_cd.differentiable (by decide)) x).sub
              ((hsub_d x).const_mul (1 / 2)).differentiableAt).differentiableWithinAt)
            (fun x hx ↦ by
              have hd : HasDerivAt (fun y ↦ Φ y - 1 / 2 * Real.exp (u₀ - y))
                  (deriv Φ x + 1 / 2 * Real.exp (u₀ - x)) x := by
                refine (((hΦ_cd.differentiable (by decide)) x).hasDerivAt.sub
                  ((hsub_d x).const_mul (1 / 2))).congr_deriv ?_
                ring
              rw [hd.deriv]; linarith [(hΦ'_L x ((interior_subset hx).2.trans hv)).1])
            t (left_mem_Icc.mpr ht) v (right_mem_Icc.mpr ht) ht
          have hp_le : p t ≤ p v * Real.exp ((1 / 2) * Real.exp (u₀ - v)) *
              Real.exp (-(1 / 2) * Real.exp (u₀ - t)) := by
            dsimp [p] at hmvt ⊢
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Real.exp_add, ← Real.exp_add]
            exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hZ.le
          rw [abs_mul, abs_of_pos (hp_pos t)]
          exact (mul_le_mul hg_le hp_le (hp_pos t).le (by positivity)).trans_eq
            (by dsimp [K, F_aux]; ring)
        refine abs_integral_le_integral_abs.trans (hmono.trans ?_)
        rw [integral_const_mul]
        have hexp_c : Real.exp ((1 / 2) * Real.exp (u₀ - v)) *
            Real.exp (-(1 / 2) * Real.exp (u₀ - v)) = 1 := by rw [← Real.exp_add]; simp
        exact (mul_le_mul_of_nonneg_left hF_val (by dsimp [K]; positivity)).trans_eq (by
          dsimp [K]; rw [show (1 + |E|) * p v * Real.exp ((1 / 2) * Real.exp (u₀ - v)) *
            (2 * Real.exp (-(1 / 2) * Real.exp (u₀ - v))) = 2 * (1 + |E|) * p v *
            (Real.exp ((1 / 2) * Real.exp (u₀ - v)) * Real.exp (-(1 / 2) * Real.exp (u₀ - v))) by
            ring, hexp_c, mul_one])
      let w_fun : ℝ → ℝ := fun v ↦ (∫ t in Ioi v, g t * p t) / p v
      have hw_cont : Continuous w_fun := by
        have hgp := hg_cd.continuous.mul (hΦ_cd.continuous.neg.rexp.div_const Z)
        have hh_cont : Continuous (fun v ↦ ∫ t in Iic v, g t * p t) := by
          rw [show (fun v ↦ ∫ t in Iic v, g t * p t) = fun v ↦ (∫ t in Iic (0 : ℝ), g t * p t) +
            ∫ t in (0 : ℝ)..v, g t * p t from funext (setIntegral_Iic_eq_add_interval hg_int)]
          exact continuous_iff_continuousAt.mpr fun v ↦
            ((intervalIntegral.integral_hasDerivAt_right (hgp.intervalIntegrable 0 v)
              (hgp.stronglyMeasurableAtFilter _ _) hgp.continuousAt).const_add _).continuousAt
        change Continuous (fun v ↦ (∫ t in Ioi v, g t * p t) / p v); simp_rw [hh_neg]
        exact hh_cont.neg.div (hΦ_cd.continuous.neg.rexp.div_const Z) fun v ↦ (hp_pos v).ne'
      obtain ⟨v_max, _, hv_max⟩ := isCompact_Icc.exists_isMaxOn
        (nonempty_Icc.mpr (min_le_max : min V_neg V_pos ≤ max V_neg V_pos)) hw_cont.abs.continuousOn
      refine ⟨max (2 * (1 + |E|)) (|w_fun v_max| + 1), by positivity, fun v ↦ ?_⟩
      rcases le_or_gt v V_neg with hvL | hvL
      · exact (hV_neg_bd v hvL).trans (le_max_left _ _)
      · rcases le_or_gt V_pos v with hvR | hvR
        · exact (hV_pos_bd v hvR).trans (by
            linarith [abs_nonneg E, le_max_left (2 * (1 + |E|)) (|w_fun v_max| + 1)])
        · exact (hv_max ⟨(min_le_left _ _).trans hvL.le, hvR.le.trans (le_max_right _ _)⟩).trans
            (by linarith [le_max_right (2 * (1 + |E|)) (|w_fun v_max| + 1)])
    have hBL := brascamp_lieb_1d hZ hΦ_cd hΦ''_pos hg_cd hg_int hg_zero hg2_int hg'2_int
      hw_bd hΦ'_sign hp_tend
    have heq : (fun v : ℝ ↦ (deriv (deriv (prodLog m)) v * ψ v /
        (deriv (deriv (prodLog m)) v + ψ v)) * p v) =
        fun v ↦ ψ v * p v - (deriv g v ^ 2 / deriv (deriv Φ) v) * p v := by
      ext v; dsimp [ψ]; rw [hg'_eq v, neg_sq, hΦ''_eq v]
      field_simp [(add_pos (ih v) (Real.exp_pos _)).ne']; ring
    have hpos_int : 0 < ∫ v, (deriv (deriv (prodLog m)) v * ψ v /
        (deriv (deriv (prodLog m)) v + ψ v)) * p v :=
      integral_pos_of_continuous_pos ((((hL''_c.mul (continuous_const.sub continuous_id).rexp).div
        (hL''_c.add (continuous_const.sub continuous_id).rexp)
        fun v ↦ (add_pos (ih v) (Real.exp_pos _)).ne').mul (hΦ_cd.continuous.neg.rexp.div_const Z)))
        (heq ▸ hψ_int.sub hg'2_int) fun v ↦ mul_pos (div_pos (mul_pos (ih v) (Real.exp_pos _))
          (add_pos (ih v) (Real.exp_pos _))) (div_pos (Real.exp_pos _) hZ)
    rw [heq, integral_sub hψ_int hg'2_int] at hpos_int
    exact hpos_int.trans_le (by linarith [hBL, hL2_eq])

end Papers.arxiv_2206_08815
