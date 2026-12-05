module

/- Source paper attribution (adapted work):
   Title: The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets
   Creators: Miles B. Gietzmann, Adam J. Ostaszewski
   Source: arXiv:2210.11315 (v2, 2023-02-23), https://arxiv.org/abs/2210.11315
   Copyright: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2210_11315.BaselinePolicies
public import Papers.arxiv_2210_11315.PontryaginAnalysis

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Switching Equilibria and Coexistence

Formalization of the single-switching disclosure strategies of Sections 2 and 5 under standard Lean
axioms: candid-first (`0 → 1`) and sparing-first (`1 → 0`) policies, Lemmas 2a and 2b, Theorems 2a
and 2b (unique location, objective maximization, switching-curve domination, Pontryagin necessity,
and comparative statics $\theta'(\lambda)$), plus coexistence threshold $\lambda_{\mathrm{crit}}$.

## Main declarations

- `candidFirstPolicy`, `sparingFirstPolicy`, `isAdmissibleControl_candidFirstPolicy`,
  `isAdmissibleControl_sparingFirstPolicy`.
- `candidFirstPolicy_controlState`, `lemma2a_costate`, `lemma2a_switchingCurve`,
  `lemma2a_coalescence`, `candidFirst_switchingCurve_stationary`, `candidFirst_objective2_eq`,
  `candidFirst_objective2_hasDerivAt`, `theorem2a_unique_location`, `theorem2a_switchingCurve_iff`,
  `theorem2a_existence_bounds_monotone`, `theorem2a_equilibrium_necessary`, `candidSwitchTime`,
  `theorem2a_comparative_statics`.
- `sparingFirstPolicy_controlState`, `lemma2b_costate`, `lemma2b_switchingCurve`,
  `lemma2b_intersection_iff`, `sparingFirst_objective2_eq`, `sparingFirst_objective2_hasDerivAt`,
  `theorem2b_unique_location`, `theorem2b_switchingCurve_iff`, `theorem2b_equilibrium_necessary`,
  `sparingSwitchTime`, `theorem2b_comparative_statics`, `coexistence_lambda_crit`.

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
Section 2 Theorem 2a and Remark (`lines 352–392`), Theorem 2b (`lines 406–441`), coexistence
threshold $\lambda_{\mathrm{crit}}$ (`lines 444–464`); Section 5 Lemmas 2a/2b and Proofs
(`lines 1177–1310`, `1337–1454`).

## Formalization Notes

In `arXiv:2210.11315v2` Theorem 2a (`lines 369–373, 1285–1299`), left-endpoint domination
$\gamma_0^* > 1$ is necessary for $\gamma_t^* > 1$ on $[0, \theta)$, whereas global domination
across $[0, \theta)$ at $e^{-\lambda g(\theta)} = \kappa$ is characterized exactly by
$\eta(\theta) \le \lambda$ (`theorem2a_switchingCurve_iff`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2210_11315

/-! ### Private analytic and interval-integral helpers -/

private lemma kappa_mem_Ioo {α β κ : ℝ} (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β) :
    0 < β ∧ κ ∈ Ioo (0 : ℝ) 1 :=
  ⟨hα.trans hαβ, hκ ▸ sub_pos.2 ((div_lt_one (hα.trans hαβ)).2 hαβ),
    hκ ▸ sub_lt_self 1 (div_pos hα (hα.trans hαβ))⟩

private lemma intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Ioo a b, f s = g s) : ∫ s in a..b, f s = ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma intervalIntegral_eq_zero_of_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ s ∈ Ioo a b, f s = 0) : ∫ s in a..b, f s = 0 := by
  simpa using intervalIntegral_congr_Ioo hab h

private lemma continuous_exp_mul_discountG (c σ : ℝ) :
    Continuous (fun t ↦ Real.exp (c * discountG σ t)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))

private lemma objIntegrand2_const_integrable (β κ σ lam : ℝ) {pi : ℝ → ℝ}
    (hpi : IntervalIntegrable pi volume 0 1) :
    IntervalIntegrable (objIntegrand2 (fun _ ↦ β) (fun _ ↦ κ) σ lam pi) volume 0 1 := by
  have hs : Continuous (sparingState σ lam) := by
    rw [funext (sparingState_def σ lam)]; exact continuous_exp_mul_discountG (-lam) σ
  have hcont : ContinuousOn
      (fun t ↦ β * (sparingState σ lam t - κ * controlState σ lam pi t)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul
      (hs.continuousOn.sub (continuousOn_const.mul (continuousOn_controlState hpi)))
  exact ((intervalIntegrable_const (c := (1 : ℝ)).sub hpi).mul_continuousOn hcont).congr fun t _ ↦
    by rw [objIntegrand2_def]; ring

private lemma strict_max_on_Icc {F F' : ℝ → ℝ} {θ θ' : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' s) (Icc 0 1) s)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hθ' : θ' ∈ Icc (0 : ℝ) 1) (hne : θ' ≠ θ)
    (hpos : ∀ s ∈ Ioo (0 : ℝ) θ, 0 < F' s) (hneg : ∀ s ∈ Ioo θ 1, F' s < 0) : F θ' < F θ := by
  have hc : ContinuousOn F (Icc 0 1) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hda : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' s) s := fun s hs ↦
    (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact strictMonoOn_of_deriv_pos (convex_Icc 0 θ) (hc.mono (Icc_subset_Icc_right hθ.2))
      (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hda s ⟨hs.1, hs.2.trans_le hθ.2⟩).deriv]
                     exact hpos s hs) ⟨hθ'.1, hlt.le⟩ ⟨hθ.1, le_rfl⟩ hlt
  · exact strictAntiOn_of_deriv_neg (convex_Icc θ 1) (hc.mono (Icc_subset_Icc_left hθ.1))
      (fun s hs ↦ by rw [interior_Icc] at hs; rw [(hda s ⟨hθ.1.trans_lt hs.1, hs.2⟩).deriv]
                     exact hneg s hs) ⟨le_rfl, hθ.2⟩ ⟨hgt.le, hθ'.2⟩ hgt

private def expMulLinH (σ lam c t : ℝ) : ℝ :=
  Real.exp (lam * discountG σ t) * (1 + lam * (c - t) * discountH σ t)

private lemma continuous_expMulLinH (σ lam c : ℝ) : Continuous (expMulLinH σ lam c) :=
  (continuous_exp_mul_discountG lam σ).mul (continuous_const.add
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul (continuous_discountH σ)))

private lemma expMulLinH_pos {σ lam c t : ℝ} (hσ : 0 ≤ σ) (hlam : 0 ≤ lam)
    (hct : t ≤ c) (ht1 : t ≤ 1) : 0 < expMulLinH σ lam c t :=
  mul_pos (Real.exp_pos _)
    (by linarith [mul_nonneg (mul_nonneg hlam (sub_nonneg.2 hct)) (discountH_nonneg hσ ht1)])

private lemma hasDerivAt_const_sub (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c - s) (-1 : ℝ) t := by
  simpa using (hasDerivAt_const t c).fun_sub (hasDerivAt_id t)

private lemma hasDerivAt_expMulLinH {σ : ℝ} (hσ : 0 < σ) (lam c : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (expMulLinH σ lam c)
      (lam * (c - t) * (discountH σ t) ^ 2 * Real.exp (lam * discountG σ t) *
        (lam - etaRatio σ t)) t := by
  have hexp := ((hasDerivAt_discountG σ t).const_mul lam).exp
  have hlin := (hasDerivAt_const t (1 : ℝ)).fun_add
    (((hasDerivAt_const_sub c t).const_mul lam).fun_mul (hasDerivAt_discountH σ t))
  refine (hexp.fun_mul hlin).congr_deriv ?_
  rw [etaRatio_def]; field_simp [(discountH_pos hσ ht).ne']; ring

private lemma split_interval_Icc {f : ℝ → ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hf : IntervalIntegrable f volume 0 1) :
    ∫ t in (0 : ℝ)..1, f t = (∫ t in (0 : ℝ)..θ, f t) + ∫ t in θ..1, f t :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hf.mono_set (by
      rw [uIcc_of_le hθ.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hθ.2))
    (hf.mono_set (by
      rw [uIcc_of_le hθ.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hθ.1))).symm

private lemma strictAntiOn_and_cont_of_left_inv {f g : ℝ → ℝ} {U : Set ℝ}
    (hf : StrictAntiOn f (Ioo 0 1)) (hU : IsOpen U)
    (hinv : ∀ y ∈ U, g y ∈ Ioo (0 : ℝ) 1 ∧ f (g y) = y) :
    StrictAntiOn g U ∧ ∀ y₀ ∈ U, ContinuousAt g y₀ := by
  refine ⟨fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ ?_, fun y₀ hy₀ ↦ ?_⟩
  · by_contra hle
    linarith [hf.antitoneOn (hinv y₁ hy₁).1 (hinv y₂ hy₂).1 (not_lt.1 hle),
      (hinv y₁ hy₁).2, (hinv y₂ hy₂).2]
  · obtain ⟨hg₀, hfg₀⟩ := hinv y₀ hy₀
    rw [ContinuousAt, (nhds_basis_Ioo_pos (g y₀)).tendsto_right_iff]
    rintro ε hε
    let a := max (g y₀ / 2) (g y₀ - ε / 2); let b := min ((g y₀ + 1) / 2) (g y₀ + ε / 2)
    have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (half_pos hg₀.1) (le_max_left _ _),
      max_lt (by linarith [hg₀.1, hg₀.2]) (by linarith [hg₀.2])⟩
    have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by linarith [hg₀.1]) (by linarith [hg₀.1]),
      lt_of_le_of_lt (min_le_left _ _) (by linarith [hg₀.2])⟩
    have hfb : f b < y₀ := hfg₀ ▸ hf hg₀ hb (lt_min (by linarith [hg₀.2]) (by linarith))
    have hfa : y₀ < f a := hfg₀ ▸ hf ha hg₀ (max_lt (half_lt_self hg₀.1) (by linarith))
    filter_upwards [hU.mem_nhds hy₀, Ioo_mem_nhds hfb hfa] with y hyU hyI
    obtain ⟨hgy, hfgy⟩ := hinv y hyU
    have hgt : a < g y := by
      by_contra h; linarith [hf.antitoneOn hgy ha (not_lt.1 h), hyI.2, hfgy]
    have hlt : g y < b := by
      by_contra h; linarith [hf.antitoneOn hb hgy (not_lt.1 h), hyI.1, hfgy]
    exact ⟨lt_of_lt_of_le (by linarith [le_max_right (g y₀ / 2) (g y₀ - ε / 2)]) hgt.le,
      lt_of_le_of_lt hlt.le (by linarith [min_le_right ((g y₀ + 1) / 2) (g y₀ + ε / 2)])⟩

private lemma strictMonoOn_and_cont_of_left_inv {f g : ℝ → ℝ} {U : Set ℝ}
    (hf : StrictMonoOn f (Ioo 0 1)) (hU : IsOpen U)
    (hinv : ∀ y ∈ U, g y ∈ Ioo (0 : ℝ) 1 ∧ f (g y) = y) :
    StrictMonoOn g U ∧ ∀ y₀ ∈ U, ContinuousAt g y₀ := by
  have hneg : StrictAntiOn (fun x ↦ -f x) (Ioo 0 1) := fun _ hx _ hy hxy ↦ neg_lt_neg (hf hx hy hxy)
  obtain ⟨hanti, hcont⟩ := strictAntiOn_and_cont_of_left_inv (g := fun z ↦ g (-z)) hneg
    (hU.preimage continuous_neg) fun z hz ↦ ⟨(hinv (-z) hz).1, by simp [(hinv (-z) hz).2]⟩
  exact ⟨fun y₁ hy₁ y₂ hy₂ hy₁₂ ↦ by
      simpa using hanti (by simpa : -y₂ ∈ Neg.neg ⁻¹' U) (by simpa : -y₁ ∈ Neg.neg ⁻¹' U)
        (neg_lt_neg hy₁₂),
    fun y₀ hy₀ ↦ ((hcont (-y₀) (by simpa)).comp continuous_neg.continuousAt).congr
      (Eventually.of_forall fun z ↦ by simp)⟩

private lemma exp_neg_mul_eq_inv (a b : ℝ) : Real.exp (-a * b) = (Real.exp (a * b))⁻¹ := by
  rw [← Real.exp_neg]; congr 1; ring

private lemma neg_log_div_eq_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -Real.log (a / b) = Real.log (b / a) := by
  rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']; ring

/-! ### 1. Single-Switching Policy Definitions and Admissibility -/

/-- Candid-first single-switching disclosure policy: $\pi_t = 0$ on $(-\infty, \theta)$ and
$\pi_t = 1$ on $[\theta, \infty)$. -/
def candidFirstPolicy (θ t : ℝ) : ℝ := if t < θ then 0 else 1

/-- Definitional unfolding of `candidFirstPolicy`. -/
theorem candidFirstPolicy_def (θ t : ℝ) :
    candidFirstPolicy θ t = if t < θ then 0 else 1 := by rfl

/-- Before the switching time $\theta$, `candidFirstPolicy θ` equals $0$. -/
@[simp]
theorem candidFirstPolicy_of_lt {θ t : ℝ} (h : t < θ) : candidFirstPolicy θ t = 0 := by
  rw [candidFirstPolicy_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

/-- From the switching time $\theta$ onward, `candidFirstPolicy θ` equals $1$. -/
@[simp]
theorem candidFirstPolicy_of_le {θ t : ℝ} (h : θ ≤ t) : candidFirstPolicy θ t = 1 := by
  rw [candidFirstPolicy_def]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- Every candid-first single-switching policy is an admissible control on $[0, 1]$. -/
theorem isAdmissibleControl_candidFirstPolicy (θ : ℝ) :
    IsAdmissibleControl (candidFirstPolicy θ) := by
  rw [isAdmissibleControl_iff]
  have hint : IntervalIntegrable (candidFirstPolicy θ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
      show candidFirstPolicy θ = (Iio θ).piecewise (fun _ ↦ 0) (fun _ ↦ 1) by
        ext t; simp [candidFirstPolicy_def, Set.piecewise]]
    exact Integrable.piecewise measurableSet_Iio.nullMeasurableSet
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegrable_const (c := (0 : ℝ)))).integrableOn
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegrable_const (c := (1 : ℝ)))).integrableOn
  refine ⟨fun t _ ↦ by rw [candidFirstPolicy_def]; split_ifs <;> simp [zero_le_one],
    hint, {θ}, fun t ht ↦ ?_⟩
  rcases lt_or_gt_of_ne (by simpa using ht.2 : t ≠ θ) with hlt | hgt
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun _ hs ↦ (candidFirstPolicy_of_lt hs).symm)
  · exact (continuousAt_const (y := (1 : ℝ))).congr
      (eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun _ hs ↦ (candidFirstPolicy_of_le hs.le).symm)

/-- Sparing-first single-switching disclosure policy: $\pi_t = 1$ on $(-\infty, \theta)$ and
$\pi_t = 0$ on $[\theta, \infty)$. -/
def sparingFirstPolicy (θ t : ℝ) : ℝ := if t < θ then 1 else 0

/-- Definitional unfolding of `sparingFirstPolicy`. -/
theorem sparingFirstPolicy_def (θ t : ℝ) :
    sparingFirstPolicy θ t = if t < θ then 1 else 0 := by rfl

/-- Before the switching time $\theta$, `sparingFirstPolicy θ` equals $1$. -/
@[simp]
theorem sparingFirstPolicy_of_lt {θ t : ℝ} (h : t < θ) : sparingFirstPolicy θ t = 1 := by
  rw [sparingFirstPolicy_def]; exact ite_eq_left_iff.mpr fun hc ↦ absurd h hc

/-- From the switching time $\theta$ onward, `sparingFirstPolicy θ` equals $0$. -/
@[simp]
theorem sparingFirstPolicy_of_le {θ t : ℝ} (h : θ ≤ t) : sparingFirstPolicy θ t = 0 := by
  rw [sparingFirstPolicy_def]; exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)

/-- Every sparing-first single-switching policy is an admissible control on $[0, 1]$. -/
theorem isAdmissibleControl_sparingFirstPolicy (θ : ℝ) :
    IsAdmissibleControl (sparingFirstPolicy θ) := by
  obtain ⟨hrng, hint, F, hcont⟩ := (isAdmissibleControl_iff).1
    (isAdmissibleControl_candidFirstPolicy θ)
  rw [isAdmissibleControl_iff, show sparingFirstPolicy θ = fun t ↦ 1 - candidFirstPolicy θ t by
    ext t; rw [sparingFirstPolicy_def, candidFirstPolicy_def]; split_ifs <;> norm_num]
  exact ⟨fun t ht ↦ ⟨sub_nonneg.2 (hrng t ht).2, sub_le_self 1 (hrng t ht).1⟩,
    intervalIntegrable_const.sub hint, F, fun t ht ↦ continuousAt_const.sub (hcont t ht)⟩

/-! ### 2. Lemma 2a and Stationarity of the Candid-First Switching Curve -/

/-- Piecewise state trajectory for `candidFirstPolicy θ` on $[0, 1]$: identically $1$ on
$[0, \theta]$ and $\exp(-\lambda(g(t) - g(\theta)))$ on $[\theta, 1]$. -/
theorem candidFirstPolicy_controlState {σ lam θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) θ, controlState σ lam (candidFirstPolicy θ) t = 1) ∧
    (∀ t ∈ Icc θ 1, controlState σ lam (candidFirstPolicy θ) t =
      Real.exp (-lam * (discountG σ t - discountG σ θ))) := by
  obtain ⟨-, hpi_int, -⟩ := (isAdmissibleControl_iff).1 (isAdmissibleControl_candidFirstPolicy θ)
  have hint := hpi_int.mul_continuousOn
    (by rw [uIcc_of_le zero_le_one]; exact (continuous_discountH σ).continuousOn)
  refine ⟨fun t ht ↦ by
      rw [controlState_def, intervalIntegral_eq_zero_of_Ioo ht.1 fun u hu ↦ by
        simp [hu.2.trans_le ht.2]]; simp,
    fun t ht ↦ ?_⟩
  have h1 := hint.mono_set (by
    rw [uIcc_of_le hθ.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hθ.2)
  have h2 := hint.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
    exact fun u hu ↦ ⟨hθ.1.trans hu.1, hu.2.trans ht.2⟩)
  rw [controlState_def, ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral_eq_zero_of_Ioo hθ.1 fun u hu ↦ by simp [hu.2], zero_add,
    intervalIntegral_congr_Ioo ht.1 (g := discountH σ) fun u hu ↦ by simp [hu.1.le],
    discountG_def, discountG_def, intervalIntegral.integral_interval_sub_left
      ((continuous_discountH σ).intervalIntegrable 0 t)
      ((continuous_discountH σ).intervalIntegrable 0 θ)]

/-- Explicit piecewise co-state formula for `candidFirstPolicy θ` with constant $(\alpha, \beta)$:
$\mu_t = (\beta - \alpha)(t - \theta)$ on $[0, \theta]$ and $\mu_t = 0$ on $[\theta, 1]$. -/
theorem lemma2a_costate (α β σ lam : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) θ,
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t = (β - α) * (t - θ)) ∧
    (∀ t ∈ Icc θ 1,
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t = 0) := by
  obtain ⟨-, hpi, -⟩ := (isAdmissibleControl_iff).1 (isAdmissibleControl_candidFirstPolicy θ)
  have hc := corollary1_final_candid_to_sparing (α := α) (β := β) (σ := σ) (lam := lam)
    hpi le_rfl hθ.1 hθ.2 (fun _ hs ↦ candidFirstPolicy_of_lt hs.2)
    (fun _ hs ↦ candidFirstPolicy_of_le hs.1.le)
  exact ⟨hc.2, hc.1⟩

/-- Explicit piecewise switching-curve formula for `candidFirstPolicy θ`:
$\gamma_t^* = \gamma_t^1 / (\kappa (1 + \lambda (\theta - t) h(t)))$ on $[0, \theta]$ and
$\gamma_t^* = \gamma_t^1 / \kappa$ on $[\theta, 1]$. -/
theorem lemma2a_switchingCurve {α β κ : ℝ} (σ lam : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hβ : β ≠ 0) (hκ : κ = 1 - α / β) :
    (∀ t ∈ Icc (0 : ℝ) θ,
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t =
        sparingState σ lam t / (κ * (1 + lam * (θ - t) * discountH σ t))) ∧
    (∀ t ∈ Icc θ 1,
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t =
        sparingState σ lam t / κ) := by
  obtain ⟨hL, hR⟩ := lemma2a_costate α β σ lam hθ
  exact ⟨fun t ht ↦ by rw [switchingCurve_def, hL t ht, hκ]; congr 1; field_simp [hβ]; ring,
    fun t ht ↦ by rw [switchingCurve_def, hR t ht, hκ]; simp⟩

/-- Coalescence of state and switching curve on $[\theta, 1]$ when $\theta$ satisfies
$e^{-\lambda g(\theta)} = \kappa$: $\gamma_t = \gamma_t^*$ for all $t \in [\theta, 1]$. -/
theorem lemma2a_coalescence {α β κ σ lam θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hβ : β ≠ 0) (hκ : κ = 1 - α / β)
    (hloc : Real.exp (-lam * discountG σ θ) = κ) :
    ∀ t ∈ Icc θ 1,
      controlState σ lam (candidFirstPolicy θ) t =
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t := fun t ht ↦ by
  rw [(candidFirstPolicy_controlState hθ).2 t ht,
    (lemma2a_switchingCurve σ lam hθ hβ hκ).2 t ht, sparingState_def, ← hloc, ← Real.exp_sub]
  congr 1; ring

/-- Stationarity of the left-branch candid-first switching curve at $t = \theta$, together with
left-derivative stationarity of `switchingCurve` on $(-\infty, \theta]$ when $\theta \in (0, 1]$. -/
theorem candidFirst_switchingCurve_stationary {α β κ : ℝ} (σ lam : ℝ) {θ : ℝ} (hκ_ne : κ ≠ 0) :
    HasDerivAt
      (fun t ↦ Real.exp (-lam * discountG σ t) / (κ * (1 + lam * (θ - t) * discountH σ t)))
      0 θ ∧
    (θ ∈ Ioc (0 : ℝ) 1 → β ≠ 0 → κ = 1 - α / β →
      HasDerivWithinAt
        (switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ))
        0 (Iic θ) θ) := by
  have hnum := ((hasDerivAt_discountG σ θ).const_mul (-lam)).exp
  have hden := (((hasDerivAt_const θ (1 : ℝ)).fun_add
    (((hasDerivAt_const_sub θ θ).const_mul lam).fun_mul (hasDerivAt_discountH σ θ))).const_mul κ)
  have hd : HasDerivAt
      (fun t ↦ Real.exp (-lam * discountG σ t) / (κ * (1 + lam * (θ - t) * discountH σ t)))
      0 θ := by
    refine (hnum.div hden (by simpa using hκ_ne)).congr_deriv ?_
    simp only [sub_self, zero_mul, mul_zero, add_zero, mul_one]; field_simp [hκ_ne]; ring
  refine ⟨hd, fun hθ hβ hκ ↦ ?_⟩
  have hmem : Icc (0 : ℝ) θ ∈ 𝓝[≤] θ :=
    mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hθ.1, fun _ ht ↦ ⟨ht.1.le, ht.2⟩⟩
  have hsw := (lemma2a_switchingCurve σ lam ⟨hθ.1.le, hθ.2⟩ hβ hκ).1
  exact hd.hasDerivWithinAt.congr_of_eventuallyEq
    (eventually_of_mem hmem fun t ht ↦ by rw [hsw t ht, sparingState_def])
    (by rw [hsw θ ⟨hθ.1.le, le_rfl⟩, sparingState_def])

/-! ### 3. Theorem 2a: Candid-First Single-Switching Equilibrium -/

/-- Reduced objective `(obj-2)` under `candidFirstPolicy θ` for $\theta \in [0, 1]$. -/
theorem candidFirst_objective2_eq (β κ σ lam : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ) =
      β * ((∫ t in (0 : ℝ)..θ, Real.exp (-lam * discountG σ t)) - κ * θ) := by
  obtain ⟨-, hpi, -⟩ := (isAdmissibleControl_iff).1 (isAdmissibleControl_candidFirstPolicy θ)
  rw [objective2_def, split_interval_Icc hθ (objIntegrand2_const_integrable β κ σ lam hpi),
    intervalIntegral_eq_zero_of_Ioo hθ.2 fun t ht ↦ by
      rw [objIntegrand2_def, candidFirstPolicy_of_le ht.1.le]; ring,
    add_zero, intervalIntegral_congr_Ioo hθ.1
      (g := fun t ↦ β * (Real.exp (-lam * discountG σ t) - κ)) fun t ht ↦ by
        rw [objIntegrand2_def, candidFirstPolicy_of_lt ht.2,
          (candidFirstPolicy_controlState hθ).1 t ⟨ht.1.le, ht.2.le⟩, sparingState_def]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((continuous_exp_mul_discountG (-lam) σ).intervalIntegrable 0 θ) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm θ κ]

private lemma hasDerivAt_candidFirst_reduced (β κ σ lam θ : ℝ) :
    HasDerivAt
      (fun s ↦ β * ((∫ t in (0 : ℝ)..s, Real.exp (-lam * discountG σ t)) - κ * s))
      (β * (Real.exp (-lam * discountG σ θ) - κ)) θ := by
  have hc := continuous_exp_mul_discountG (-lam) σ
  have hint := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 θ)
    (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt
  exact ((hint.fun_sub (by simpa using (hasDerivAt_id θ).const_mul κ)).const_mul β).congr_deriv rfl

/-- Derivative of `θ' ↦ objective2 ... (candidFirstPolicy θ')` with respect to $\theta$ at every
interior switching time $\theta \in (0, 1)$, together with the within-$[0, 1]$ derivative across
$[0, 1]$. -/
theorem candidFirst_objective2_hasDerivAt (β κ σ lam : ℝ) {θ : ℝ} :
    (θ ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt
        (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy s))
        (β * (Real.exp (-lam * discountG σ θ) - κ)) θ) ∧
    (θ ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt
        (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy s))
        (β * (Real.exp (-lam * discountG σ θ) - κ)) (Icc 0 1) θ) := by
  have hd := hasDerivAt_candidFirst_reduced β κ σ lam θ
  exact ⟨fun hθ ↦ hd.congr_of_eventuallyEq (eventually_of_mem (Icc_mem_nhds hθ.1 hθ.2)
      fun _ hs ↦ candidFirst_objective2_eq β κ σ lam hs),
    fun hθ ↦ hd.hasDerivWithinAt.congr (fun _ hs ↦ candidFirst_objective2_eq β κ σ lam hs)
      (candidFirst_objective2_eq β κ σ lam hθ)⟩

/-- Solvability criterion `(cand)` and unique optimal switching-time location for candid-first
single-switching policies. -/
theorem theorem2a_unique_location {α β κ σ lam : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β) :
    ((∃ θ ∈ Icc (0 : ℝ) 1, Real.exp (-lam * discountG σ θ) = κ) ↔
      Real.exp (-lam * discountG σ 1) ≤ κ) ∧
    (Real.exp (-lam * discountG σ 1) ≤ κ →
      ∃! θ : ℝ, θ ∈ Icc (0 : ℝ) 1 ∧ Real.exp (-lam * discountG σ θ) = κ) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1,
      (Real.exp (-lam * discountG σ θ) = κ ↔ discountG σ θ = -Real.log κ / lam) ∧
      (Real.exp (-lam * discountG σ θ) = κ →
        0 < θ ∧ (θ < 1 ↔ Real.exp (-lam * discountG σ 1) < κ) ∧
        ∀ θ' ∈ Icc (0 : ℝ) 1, θ' ≠ θ →
          objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ') <
            objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ))) := by
  obtain ⟨hβ, hκ0, hκ1⟩ := kappa_mem_Ioo hα hαβ hκ
  let φ : ℝ → ℝ := fun s ↦ Real.exp (-lam * discountG σ s)
  have hφ_anti : StrictAntiOn φ (Icc 0 1) := fun _ ha _ hb hab ↦
    Real.exp_lt_exp.2 (by nlinarith [strictMonoOn_discountG_Iic hσ ha.2 hb.2 hab])
  have hexists : (∃ θ ∈ Icc (0 : ℝ) 1, φ θ = κ) ↔ φ 1 ≤ κ :=
    ⟨by rintro ⟨θ, hθ, rfl⟩; exact hφ_anti.antitoneOn hθ ⟨zero_le_one, le_rfl⟩ hθ.2,
     fun hle ↦ intermediate_value_Icc' zero_le_one
       (continuous_exp_mul_discountG (-lam) σ).continuousOn ⟨hle, by simpa [φ] using hκ1.le⟩⟩
  refine ⟨hexists, fun hle ↦ ?_, fun θ hθ ↦ ?_⟩
  · obtain ⟨θ, hθ, hφθ⟩ := hexists.2 hle
    exact ⟨θ, ⟨hθ, hφθ⟩, fun y ⟨hy, hφy⟩ ↦ hφ_anti.injOn hy hθ (hφy.trans hφθ.symm)⟩
  · refine ⟨⟨fun h ↦ by
        have hl := congrArg Real.log h; rw [Real.log_exp] at hl; field_simp [hlam.ne']; linarith,
      fun h ↦ by
        rw [h, show -lam * (-Real.log κ / lam) = Real.log κ by field_simp [hlam.ne'],
          Real.exp_log hκ0]⟩, fun hφθ ↦ ?_⟩
    refine ⟨lt_of_le_of_ne hθ.1 fun h0 ↦ hκ1.ne (by rw [← h0] at hφθ; simp at hφθ; exact hφθ.symm),
      ⟨fun hlt ↦ hφθ ▸ hφ_anti hθ ⟨zero_le_one, le_rfl⟩ hlt,
       fun hlt ↦ lt_of_le_of_ne hθ.2 fun h1 ↦ hlt.ne (h1 ▸ hφθ)⟩, fun θ' hθ' hne ↦ ?_⟩
    change φ θ = κ at hφθ
    exact strict_max_on_Icc (fun _ hs ↦ (candidFirst_objective2_hasDerivAt β κ σ lam).2 hs)
      hθ hθ' hne
      (fun s hs ↦ mul_pos hβ (sub_pos.2 (hφθ ▸ hφ_anti ⟨hs.1.le, hs.2.le.trans hθ.2⟩ hθ hs.2)))
      (fun s hs ↦ mul_neg_of_pos_of_neg hβ
        (sub_neg.2 (hφθ ▸ hφ_anti hθ ⟨hθ.1.trans hs.1.le, hs.2.le⟩ hs.1)))

private lemma candidFirst_switchingCurve_eq_ratio {α β κ σ lam θ t : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hβ : β ≠ 0) (hκ : κ = 1 - α / β)
    (hloc : Real.exp (-lam * discountG σ θ) = κ) (ht : t ∈ Icc (0 : ℝ) θ) :
    switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t =
      expMulLinH σ lam θ θ / expMulLinH σ lam θ t := by
  rw [(lemma2a_switchingCurve σ lam hθ hβ hκ).1 t ht, sparingState_def, ← hloc]; dsimp [expMulLinH]
  rw [exp_neg_mul_eq_inv lam (discountG σ t), exp_neg_mul_eq_inv lam (discountG σ θ),
    sub_self, mul_zero, zero_mul, add_zero, mul_one]
  field_simp [(Real.exp_pos (lam * discountG σ t)).ne', (Real.exp_pos (lam * discountG σ θ)).ne']

private lemma etaRatio_le_of_expMulLinH_le {σ lam θ : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hle : ∀ t ∈ Ioo (0 : ℝ) θ, expMulLinH σ lam θ t ≤ expMulLinH σ lam θ θ) :
    etaRatio σ θ ≤ lam := by
  by_contra hlt; push Not at hlt
  have hcont_η := (continuousOn_etaRatio_Iio hσ).continuousAt (isOpen_Iio.mem_nhds hθ.2)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.1 <|
    inter_mem (isOpen_Ioo.mem_nhds hθ) (hcont_η.eventually (lt_mem_nhds hlt))
  let a := θ - r / 2
  have ha_ball : a ∈ Metric.ball θ r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [a]; exact ⟨by linarith, by linarith⟩
  have ha_Ioo : a ∈ Ioo (0 : ℝ) θ := ⟨(hr ha_ball).1.1, by dsimp [a]; linarith⟩
  have hanti : StrictAntiOn (expMulLinH σ lam θ) (Icc a θ) :=
    strictAntiOn_of_deriv_neg (convex_Icc a θ) (continuous_expMulLinH σ lam θ).continuousOn
      fun s hs ↦ by
        rw [interior_Icc] at hs
        have hs_b : s ∈ Metric.ball θ r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          dsimp [a] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hs1 : s < 1 := (hr hs_b).1.2
        rw [(hasDerivAt_expMulLinH hσ lam θ hs1).deriv]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos hlam (sub_pos.2 hs.2))
          (pow_pos (discountH_pos hσ hs1) 2)) (Real.exp_pos _)) (sub_neg.2 (hr hs_b).2)
  exact not_lt_of_ge (hle a ha_Ioo) (hanti ⟨le_rfl, ha_Ioo.2.le⟩ ⟨ha_Ioo.2.le, le_rfl⟩ ha_Ioo.2)

/-- Exact characterization of candid-first switching-curve domination $\gamma_t^* > 1$ across
$[0, \theta)$ via $\eta(\theta) \le \lambda$, paired with the left-endpoint characterization
$\gamma_0^* > 1$. -/
theorem theorem2a_switchingCurve_iff {α β κ σ lam θ : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hloc : Real.exp (-lam * discountG σ θ) = κ) :
    ((∀ t ∈ Ico (0 : ℝ) θ,
        1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t) ↔
      etaRatio σ θ ≤ lam) ∧
    (1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) 0 ↔
      lam < (κ⁻¹ - 1) / (θ * discountH σ 0)) ∧
    (1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) 0 ↔
      -Real.log κ / (κ⁻¹ - 1) < discountG σ θ / (θ * discountH σ 0)) := by
  obtain ⟨hβ, hκ0, hκ1⟩ := kappa_mem_Ioo hα hαβ hκ
  have hpt : ∀ t ∈ Icc (0 : ℝ) θ,
      1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t ↔
      expMulLinH σ lam θ t < expMulLinH σ lam θ θ := fun t ht ↦ by
    rw [candidFirst_switchingCurve_eq_ratio (Ioo_subset_Icc_self hθ) hβ.ne' hκ hloc ht,
      one_lt_div (expMulLinH_pos hσ.le hlam.le ht.2 (ht.2.trans hθ.2.le))]
  have hθh0 : 0 < θ * discountH σ 0 := mul_pos hθ.1 (discountH_pos hσ zero_lt_one)
  have hgθ : 0 < discountG σ θ := discountG_pos hσ hθ.1 hθ.2.le
  have h0_lam : 1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) 0 ↔
      lam < (κ⁻¹ - 1) / (θ * discountH σ 0) := by
    rw [hpt 0 ⟨le_rfl, hθ.1.le⟩, lt_div_iff₀ hθh0]; dsimp [expMulLinH]
    rw [discountG_zero, mul_zero, Real.exp_zero, one_mul, sub_zero, sub_self, mul_zero,
      zero_mul, add_zero, mul_one, show Real.exp (lam * discountG σ θ) = κ⁻¹ by
        rw [← hloc, exp_neg_mul_eq_inv, inv_inv]]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  refine ⟨⟨fun hall ↦ etaRatio_le_of_expMulLinH_le hσ hlam hθ fun t ht ↦
      ((hpt t ⟨ht.1.le, ht.2.le⟩).1 (hall t ⟨ht.1.le, ht.2⟩)).le,
    fun hle t ht ↦ (hpt t ⟨ht.1, ht.2.le⟩).2 <|
      strictMonoOn_of_deriv_pos (convex_Icc 0 θ) (continuous_expMulLinH σ lam θ).continuousOn
        (fun s hs ↦ by
          rw [interior_Icc] at hs; have hs1 : s < 1 := hs.2.trans hθ.2
          rw [(hasDerivAt_expMulLinH hσ lam θ hs1).deriv]
          exact mul_pos (mul_pos (mul_pos (mul_pos hlam (sub_pos.2 hs.2))
            (pow_pos (discountH_pos hσ hs1) 2)) (Real.exp_pos _))
            (by linarith [strictMonoOn_etaRatio_Iio hσ hs1 hθ.2 hs.2]))
        ⟨ht.1, ht.2.le⟩ ⟨hθ.1.le, le_rfl⟩ ht.2⟩, h0_lam, ?_⟩
  have hlam_eq : lam = -Real.log κ / discountG σ θ := by
    have hl := congrArg Real.log hloc; rw [Real.log_exp] at hl; field_simp [hgθ.ne']; linarith
  rw [h0_lam, hlam_eq, div_lt_div_iff₀ hgθ hθh0,
    div_lt_div_iff₀ (sub_pos.2 ((one_lt_inv₀ hκ0).2 hκ1)) hθh0]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Monotonicity and endpoint limits in the **Remark after Theorem 2a** (`lines 385–392`):
$t \mapsto g(t) / (t h(0))$ is strictly decreasing on $(0, 1]$ from limit $1$ as $t \to 0^+$ down
to $g(1) / h(0)$ at $t = 1$, while $\kappa \mapsto \log(\kappa^{-1}) / (\kappa^{-1} - 1)$ is
strictly increasing on $(0, 1)$ from limit $0$ as $\kappa \to 0^+$ to limit $1$ as $\kappa \to 1^-$.
-/
theorem theorem2a_existence_bounds_monotone {σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (fun t ↦ discountG σ t / (t * discountH σ 0)) (Ioc 0 1) ∧
    Tendsto (fun t ↦ discountG σ t / (t * discountH σ 0)) (𝓝[>] 0) (𝓝 1) ∧
    StrictMonoOn (fun κ ↦ Real.log κ⁻¹ / (κ⁻¹ - 1)) (Ioo 0 1) ∧
    Tendsto (fun κ ↦ Real.log κ⁻¹ / (κ⁻¹ - 1)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun κ ↦ Real.log κ⁻¹ / (κ⁻¹ - 1)) (𝓝[<] 1) (𝓝 1) := by
  have hh0 : 0 < discountH σ 0 := discountH_pos hσ zero_lt_one
  have hL_anti : StrictAntiOn (fun t ↦ discountG σ t / (t * discountH σ 0)) (Ioc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
    · exact (continuous_discountG σ).continuousOn.div
        (continuous_id.mul continuous_const).continuousOn
        fun t ht ↦ mul_ne_zero ht.1.ne' hh0.ne'
    · intro t ht
      rw [interior_Ioc] at ht
      have hd : HasDerivAt (fun s ↦ discountG σ s / (s * discountH σ 0))
          ((discountH σ t * (t * discountH σ 0) - discountG σ t * discountH σ 0) /
            (t * discountH σ 0) ^ 2) t :=
        (hasDerivAt_discountG σ t).div
          (((hasDerivAt_id' t).mul_const (discountH σ 0)).congr_deriv (one_mul _))
          (mul_ne_zero ht.1.ne' hh0.ne')
      have htrap := trapezoid_lt_discountG_sub hσ ht.1 ht.2.le
      have hh_lt : discountH σ t < discountH σ 0 := strictAnti_discountH hσ ht.1
      have hnum : discountH σ t * (t * discountH σ 0) - discountG σ t * discountH σ 0 < 0 := by
        have h1 : t * discountH σ t < discountG σ t := by
          rw [discountG_zero, sub_zero, sub_zero] at htrap; nlinarith [ht.1]
        have heq : discountH σ t * (t * discountH σ 0) - discountG σ t * discountH σ 0 =
            discountH σ 0 * (t * discountH σ t - discountG σ t) := by ring
        rw [heq]; exact mul_neg_of_pos_of_neg hh0 (sub_neg.2 h1)
      rw [hd.deriv]
      exact div_neg_of_neg_of_pos hnum (pow_pos (mul_pos ht.1 hh0) 2)
  have hL_lim : Tendsto (fun t ↦ discountG σ t / (t * discountH σ 0)) (𝓝[>] 0) (𝓝 1) := by
    have hs := ((hasDerivAt_discountG σ 0).tendsto_slope_zero_right).div_const (discountH σ 0)
    rw [div_self hh0.ne'] at hs
    refine hs.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
    have ht0 : t ≠ 0 := ne_of_gt ht
    simp only [sub_zero, discountG_zero, smul_eq_mul, div_eq_inv_mul]
    ring
  have hR_mono : StrictMonoOn (fun κ ↦ Real.log κ⁻¹ / (κ⁻¹ - 1)) (Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
    · have hinv_cont : ContinuousOn (fun κ : ℝ ↦ κ⁻¹) (Ioo 0 1) :=
        continuousOn_id.inv₀ fun κ hκ ↦ hκ.1.ne'
      exact (Real.continuousOn_log.comp hinv_cont fun κ hκ ↦ inv_ne_zero hκ.1.ne').div
        (hinv_cont.sub continuousOn_const) fun κ hκ ↦
        sub_ne_zero.2 ((one_lt_inv₀ hκ.1).2 hκ.2).ne'
    · intro κ hκ
      rw [interior_Ioo] at hκ
      have hκ_ne : κ ≠ 0 := hκ.1.ne'
      have h1κ_pos : 0 < 1 - κ := sub_pos.2 hκ.2
      have hd_inv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(κ ^ 2)⁻¹) κ := hasDerivAt_inv hκ_ne
      have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log x⁻¹) (-κ⁻¹) κ := by
        refine ((Real.hasDerivAt_log (inv_ne_zero hκ_ne)).comp κ hd_inv).congr_deriv ?_
        rw [inv_inv]; field_simp [hκ_ne]
      have hd_div : HasDerivAt (fun x : ℝ ↦ Real.log x⁻¹ / (x⁻¹ - 1))
          ((-κ⁻¹ * (κ⁻¹ - 1) - Real.log κ⁻¹ * -(κ ^ 2)⁻¹) / (κ⁻¹ - 1) ^ 2) κ :=
        hd_log.div (hd_inv.sub_const 1) (sub_ne_zero.2 ((one_lt_inv₀ hκ.1).2 hκ.2).ne')
      have hd_simp : (-κ⁻¹ * (κ⁻¹ - 1) - Real.log κ⁻¹ * -(κ ^ 2)⁻¹) / (κ⁻¹ - 1) ^ 2 =
          -(1 - κ + Real.log κ) / (1 - κ) ^ 2 := by
        rw [Real.log_inv]; field_simp [hκ_ne, h1κ_pos.ne']; ring
      have hlog_lt : Real.log κ < κ - 1 := Real.log_lt_sub_one_of_pos hκ.1 hκ.2.ne
      rw [hd_div.deriv, hd_simp]
      exact div_pos (by linarith) (pow_pos h1κ_pos 2)
  have hR_lim0 : Tendsto (fun κ ↦ Real.log κ⁻¹ / (κ⁻¹ - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hupper : Tendsto (fun κ : ℝ ↦ 2 * √κ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun κ : ℝ ↦ 2 * √κ) := continuous_const.mul Real.continuous_sqrt
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with κ hκ
      have hu : 1 < κ⁻¹ := (one_lt_inv₀ hκ.1).2 hκ.2
      exact div_nonneg (Real.log_nonneg hu.le) (sub_pos.2 hu).le
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with κ hκ
      have hu : 1 < κ⁻¹ := (one_lt_inv₀ hκ.1).2 hκ.2
      have hsq : 1 < √κ⁻¹ := by simpa using Real.sqrt_lt_sqrt zero_le_one hu
      have hlog_le : Real.log κ⁻¹ ≤ 2 * (√κ⁻¹ - 1) := by
        linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (inv_pos.2 hκ.1)),
          Real.log_sqrt (inv_pos.2 hκ.1).le]
      have hfac : κ⁻¹ - 1 = (√κ⁻¹ - 1) * (√κ⁻¹ + 1) := by
        nlinarith [Real.sq_sqrt (inv_pos.2 hκ.1).le]
      have h1 : Real.log κ⁻¹ / (κ⁻¹ - 1) ≤ 2 / (√κ⁻¹ + 1) := by
        rw [div_le_div_iff₀ (sub_pos.2 hu) (by linarith), hfac]
        nlinarith [sub_pos.2 hsq]
      have h2 : 2 / (√κ⁻¹ + 1) ≤ 2 * √κ := by
        rw [Real.sqrt_inv, div_le_iff₀ (by positivity)]
        have hmul : (√κ)⁻¹ * √κ = 1 := inv_mul_cancel₀ (Real.sqrt_pos.2 hκ.1).ne'
        nlinarith [Real.sqrt_pos.2 hκ.1]
      exact h1.trans h2
  have hR_lim1 : Tendsto (fun κ ↦ Real.log κ⁻¹ / (κ⁻¹ - 1)) (𝓝[<] 1) (𝓝 1) := by
    have hslope := (Real.hasDerivAt_log one_ne_zero).tendsto_slope.mono_left
      (nhdsWithin_mono (1 : ℝ) (s := Iio 1) fun _ hx ↦ ne_of_lt hx)
    have hmul := ((continuous_id.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))).mul hslope
    rw [id_eq, inv_one, mul_one] at hmul
    refine hmul.congr' (eventually_of_mem (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))
      fun κ hκ ↦ ?_)
    have hinv : κ⁻¹ - 1 = -(κ - 1) / κ := by field_simp [hκ.1.ne']; ring
    simp only [id_eq, slope, vsub_eq_sub, Real.log_one, sub_zero, smul_eq_mul, Real.log_inv]
    rw [hinv, div_div_eq_mul_div, neg_mul, neg_div_neg_eq, div_eq_inv_mul]
    ring
  exact ⟨hL_anti, hL_lim, hR_mono, hR_lim0, hR_lim1⟩

/-- Pontryagin necessity for an interior candid-first single-switching equilibrium: if
`candidFirstPolicy θ` ($\theta \in (0, 1)$) maximizes `objective2` over admissible controls, then
$\theta$ satisfies $e^{-\lambda g(\theta)} = \kappa$, $\eta(\theta) \le \lambda$, and
$\gamma_t^* > 1$ on $[0, \theta)$. -/
theorem theorem2a_equilibrium_necessary {α β κ σ lam θ : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hopt : ∀ w, IsAdmissibleControl w →
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam w ≤
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy θ)) :
    Real.exp (-lam * discountG σ θ) = κ ∧ etaRatio σ θ ≤ lam ∧
      (∀ t ∈ Ico (0 : ℝ) θ,
        1 < switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t) ∧
      -Real.log κ / (κ⁻¹ - 1) < discountG σ θ / (θ * discountH σ 0) := by
  obtain ⟨hβ, _, _⟩ := kappa_mem_Ioo hα hαβ hκ
  have hlmax : IsLocalMax
      (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (candidFirstPolicy s)) θ :=
    Filter.Eventually.of_forall fun s ↦ hopt _ (isAdmissibleControl_candidFirstPolicy s)
  have hfoc0 := hlmax.hasDerivAt_eq_zero ((candidFirst_objective2_hasDerivAt β κ σ lam).1 hθ)
  have hloc : Real.exp (-lam * discountG σ θ) = κ :=
    sub_eq_zero.1 ((mul_eq_zero.1 hfoc0).resolve_left hβ.ne')
  have hsw_iff := theorem2a_switchingCurve_iff hσ hlam hα hαβ hκ hθ hloc
  have heta : etaRatio σ θ ≤ lam := etaRatio_le_of_expMulLinH_le hσ hlam hθ fun t ht ↦ by
    have hca : ContinuousAt (candidFirstPolicy θ) t := (continuousAt_const (y := (0 : ℝ))).congr
      (eventually_of_mem (isOpen_Iio.mem_nhds ht.2) fun _ hs ↦ (candidFirstPolicy_of_lt hs).symm)
    have hp := proposition1_necessary hσ.le hlam.le continuousOn_const continuousOn_const
      (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) (fun _ _ ↦ hκ) (isAdmissibleControl_candidFirstPolicy θ)
      hopt ⟨ht.1, ht.2.trans hθ.2⟩ hca
    have hge : 1 ≤ switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (candidFirstPolicy θ) t := by
      by_contra hlt; push Not at hlt
      rw [← (candidFirstPolicy_controlState (Ioo_subset_Icc_self hθ)).1 t ⟨ht.1.le, ht.2.le⟩] at hlt
      exact zero_ne_one (candidFirstPolicy_of_lt ht.2 ▸ hp.1 hlt)
    rwa [candidFirst_switchingCurve_eq_ratio (Ioo_subset_Icc_self hθ) hβ.ne' hκ hloc
      ⟨ht.1.le, ht.2.le⟩,
      one_le_div (expMulLinH_pos hσ.le hlam.le ht.2.le (ht.2.trans hθ.2).le)] at hge
  have hall := hsw_iff.1.2 heta
  exact ⟨hloc, heta, hall, hsw_iff.2.2.1 (hall 0 ⟨le_rfl, hθ.1⟩)⟩

/-- Implicit candid-first switching-time function $\theta(\lambda) = g^{-1}(-\log \kappa / \lambda)$
on $[0, 1]$. -/
def candidSwitchTime (σ κ lam : ℝ) : ℝ :=
  Function.invFunOn (discountG σ) (Icc 0 1) (-Real.log κ / lam)

/-- Definitional unfolding of `candidSwitchTime`. -/
theorem candidSwitchTime_def (σ κ lam : ℝ) :
    candidSwitchTime σ κ lam = Function.invFunOn (discountG σ) (Icc 0 1) (-Real.log κ / lam) := by
  rfl

/-- Comparative statics of the candid-first switching time $\theta(\lambda)$: strict decrease in
$\lambda$ and exact derivative
$\theta'(\lambda) = \log \kappa / (\lambda^2 h(\theta(\lambda))) < 0$. -/
theorem theorem2a_comparative_statics {σ κ : ℝ} (hσ : 0 < σ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    let U : Set ℝ := {lam | 0 < lam ∧ Real.exp (-lam * discountG σ 1) < κ}
    (∀ lam ∈ U, candidSwitchTime σ κ lam ∈ Ioo (0 : ℝ) 1 ∧
      Real.exp (-lam * discountG σ (candidSwitchTime σ κ lam)) = κ ∧
      discountG σ (candidSwitchTime σ κ lam) = -Real.log κ / lam) ∧
    StrictAntiOn (candidSwitchTime σ κ) U ∧
    ∀ lam ∈ U,
      HasDerivAt (candidSwitchTime σ κ)
        (Real.log κ / (lam ^ 2 * discountH σ (candidSwitchTime σ κ lam))) lam ∧
      Real.log κ / (lam ^ 2 * discountH σ (candidSwitchTime σ κ lam)) < 0 := by
  intro U
  have hlog_neg : Real.log κ < 0 := Real.log_neg hκ0 hκ1
  have hinv : ∀ lam ∈ U, candidSwitchTime σ κ lam ∈ Ioo (0 : ℝ) 1 ∧
      Real.exp (-lam * discountG σ (candidSwitchTime σ κ lam)) = κ ∧
      discountG σ (candidSwitchTime σ κ lam) = -Real.log κ / lam := fun lam ⟨hlam, hlt⟩ ↦ by
    have hlog1 : -lam * discountG σ 1 < Real.log κ := Real.exp_lt_exp.1 (by rwa [Real.exp_log hκ0])
    have hdiv_lt : -Real.log κ / lam < discountG σ 1 := (div_lt_iff₀ hlam).2 (by linarith)
    have hdiv_pos : 0 < -Real.log κ / lam := div_pos (neg_pos.2 hlog_neg) hlam
    obtain ⟨hmem, hg_eq⟩ := Function.invFunOn_pos (intermediate_value_Icc zero_le_one
      (continuous_discountG σ).continuousOn ⟨by simp [hdiv_pos.le], hdiv_lt.le⟩)
    rw [candidSwitchTime_def]
    refine ⟨⟨lt_of_le_of_ne hmem.1 fun h0 ↦ hdiv_pos.ne' (by rw [← hg_eq, ← h0, discountG_zero]),
      lt_of_le_of_ne hmem.2 fun h1 ↦ hdiv_lt.ne (by rw [← hg_eq, h1])⟩, ?_, hg_eq⟩
    rw [hg_eq, show -lam * (-Real.log κ / lam) = Real.log κ by field_simp [hlam.ne'],
      Real.exp_log hκ0]
  let f : ℝ → ℝ := fun t ↦ -Real.log κ / discountG σ t
  have hf_anti : StrictAntiOn f (Ioo 0 1) := fun _ ha _ hb hab ↦
    div_lt_div_of_pos_left (neg_pos.2 hlog_neg)
      (discountG_pos hσ ha.1 ha.2.le) (strictMonoOn_discountG_Iic hσ ha.2.le hb.2.le hab)
  have hf_left : ∀ y ∈ U, candidSwitchTime σ κ y ∈ Ioo (0 : ℝ) 1 ∧
      f (candidSwitchTime σ κ y) = y := fun y hy ↦
    ⟨(hinv y hy).1, by dsimp [f]; rw [(hinv y hy).2.2]; field_simp [hy.1.ne', hlog_neg.ne]⟩
  have hU_open : IsOpen U := isOpen_Ioi.inter
    (isOpen_lt (Real.continuous_exp.comp (continuous_neg.mul continuous_const)) continuous_const)
  obtain ⟨hanti, hcont⟩ := strictAntiOn_and_cont_of_left_inv hf_anti hU_open hf_left
  refine ⟨hinv, hanti, fun lam hlam ↦ ?_⟩
  let θ := candidSwitchTime σ κ lam
  obtain ⟨hθ_mem, _, hg_eq⟩ := hinv lam hlam
  have hg_pos : 0 < discountG σ θ := discountG_pos hσ hθ_mem.1 hθ_mem.2.le
  have hh_pos : 0 < discountH σ θ := discountH_pos hσ hθ_mem.2
  have hf_deriv : HasDerivAt f (lam ^ 2 * discountH σ θ / Real.log κ) θ := by
    refine ((((hasDerivAt_discountG σ θ).inv hg_pos.ne').const_mul (-Real.log κ)).congr_deriv
      (g' := Real.log κ * discountH σ θ / (discountG σ θ) ^ 2) (by ring)).congr_deriv ?_
    rw [hg_eq]; field_simp [hlam.1.ne', hlog_neg.ne]
  have hf'_ne : lam ^ 2 * discountH σ θ / Real.log κ ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam.1.ne') hh_pos.ne') hlog_neg.ne
  exact ⟨(HasDerivAt.of_local_left_inverse (hcont lam hlam) hf_deriv hf'_ne
      (eventually_of_mem (hU_open.mem_nhds hlam) fun y hy ↦ (hf_left y hy).2)).congr_deriv
      (by rw [inv_div]),
    div_neg_of_neg_of_pos hlog_neg (mul_pos (pow_pos hlam.1 2) hh_pos)⟩

/-! ### 4. Lemma 2b: Sparing-First Co-State, Switching Curve, and Intersection -/

/-- Piecewise state trajectory for `sparingFirstPolicy θ` on $[0, 1]$: equal to
`sparingState σ lam t` on $[0, \theta]$ and frozen at `sparingState σ lam θ` on $[\theta, 1]$. -/
theorem sparingFirstPolicy_controlState {σ lam θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) θ, controlState σ lam (sparingFirstPolicy θ) t = sparingState σ lam t) ∧
    (∀ t ∈ Icc θ 1, controlState σ lam (sparingFirstPolicy θ) t = sparingState σ lam θ) := by
  obtain ⟨-, hpi, -⟩ := (isAdmissibleControl_iff).1 (isAdmissibleControl_sparingFirstPolicy θ)
  have hint := hpi.mul_continuousOn
    (by rw [uIcc_of_le zero_le_one]; exact (continuous_discountH σ).continuousOn)
  refine ⟨fun t ht ↦ by
      rw [controlState_def, sparingState_def, discountG_def]
      congr 2; exact intervalIntegral_congr_Ioo ht.1 fun u hu ↦ by simp [hu.2.trans_le ht.2],
    fun t ht ↦ ?_⟩
  have h1 := hint.mono_set (by
    rw [uIcc_of_le hθ.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hθ.2)
  have h2 := hint.mono_set (by
    rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]
    exact fun u hu ↦ ⟨hθ.1.trans hu.1, hu.2.trans ht.2⟩)
  rw [controlState_def, sparingState_def, discountG_def,
    ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral_congr_Ioo hθ.1 (g := discountH σ) fun u hu ↦ by simp [hu.2],
    intervalIntegral_eq_zero_of_Ioo ht.1 fun u hu ↦ by simp [hu.1.le], add_zero]

/-- Explicit piecewise co-state formula for `sparingFirstPolicy θ` with constant $(\alpha, \beta)$:
$\mu_t = (\beta - \alpha)(\theta - 1) e^{-\lambda(g(\theta) - g(t))}$ on $[0, \theta]$ and
$\mu_t = (\beta - \alpha)(t - 1)$ on $[\theta, 1]$. -/
theorem lemma2b_costate (α β σ lam : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) θ,
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t =
        (β - α) * (θ - 1) * Real.exp (-lam * (discountG σ θ - discountG σ t))) ∧
    (∀ t ∈ Icc θ 1,
      costate (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t = (β - α) * (t - 1)) := by
  obtain ⟨-, hpi, -⟩ := (isAdmissibleControl_iff).1 (isAdmissibleControl_sparingFirstPolicy θ)
  have hc := corollary1_final_sparing_to_candid (α := α) (β := β) (σ := σ) (lam := lam)
    hpi le_rfl hθ.1 hθ.2 (fun _ hs ↦ sparingFirstPolicy_of_lt hs.2)
    (fun _ hs ↦ sparingFirstPolicy_of_le hs.1.le)
  exact ⟨hc.2.2, hc.1⟩

/-- Explicit piecewise switching-curve formula for `sparingFirstPolicy θ`. -/
theorem lemma2b_switchingCurve {α β κ : ℝ} (σ lam : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hβ : β ≠ 0) (hκ : κ = 1 - α / β) :
    (∀ t ∈ Icc (0 : ℝ) θ,
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t =
        sparingState σ lam t / (κ * (1 + lam * (1 - θ) * discountH σ t *
          Real.exp (-lam * (discountG σ θ - discountG σ t))))) ∧
    (∀ t ∈ Icc θ 1,
      switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t =
        sparingState σ lam t / (κ * (1 + lam * (1 - t) * discountH σ t))) := by
  obtain ⟨hL, hR⟩ := lemma2b_costate α β σ lam hθ
  exact ⟨fun t ht ↦ by rw [switchingCurve_def, hL t ht, hκ]; congr 1; field_simp [hβ]; ring,
    fun t ht ↦ by rw [switchingCurve_def, hR t ht, hκ]; congr 1; field_simp [hβ]; ring⟩

/-- Intersection characterization at $t = \theta$: $\gamma_\theta^* = \gamma_\theta^1$ holds if and
only if $\lambda (1 - \theta) h(\theta) = \kappa^{-1} - 1$. -/
theorem lemma2b_intersection_iff {α β κ σ lam θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hβ : β ≠ 0) (hκ_ne : κ ≠ 0) (hκ : κ = 1 - α / β) :
    switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) θ =
        sparingState σ lam θ ↔ lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1 := by
  rw [(lemma2b_switchingCurve σ lam hθ hβ hκ).2 θ ⟨le_rfl, hθ.2⟩]
  have hs_ne : sparingState σ lam θ ≠ 0 := (sparingState_pos σ lam θ).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [show κ * (1 + lam * (1 - θ) * discountH σ θ) = 1 by rw [h]; field_simp [hκ_ne]; ring,
      div_one]⟩
  have hd_ne : κ * (1 + lam * (1 - θ) * discountH σ θ) ≠ 0 := fun hz ↦
    hs_ne (by rw [hz, div_zero] at h; exact h.symm)
  have hd1 : κ * (1 + lam * (1 - θ) * discountH σ θ) = 1 :=
    mul_left_cancel₀ hs_ne (by linarith [(div_eq_iff hd_ne).1 h])
  have hinv := congrArg (κ⁻¹ * ·) hd1
  simp only [inv_mul_cancel_left₀ hκ_ne, mul_one] at hinv; linarith

/-! ### 5. Theorem 2b: Sparing-First Single-Switching Equilibrium -/

/-- Reduced objective `(obj-2)` under `sparingFirstPolicy θ` for $\theta \in [0, 1]$. -/
theorem sparingFirst_objective2_eq (β κ σ lam : ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy θ) =
      β * ((∫ t in θ..1, Real.exp (-lam * discountG σ t)) -
        κ * Real.exp (-lam * discountG σ θ) * (1 - θ)) := by
  obtain ⟨-, hpi, -⟩ := (isAdmissibleControl_iff).1 (isAdmissibleControl_sparingFirstPolicy θ)
  rw [objective2_def, split_interval_Icc hθ (objIntegrand2_const_integrable β κ σ lam hpi),
    intervalIntegral_eq_zero_of_Ioo hθ.1 fun t ht ↦ by
      rw [objIntegrand2_def, sparingFirstPolicy_of_lt ht.2]; ring,
    zero_add, intervalIntegral_congr_Ioo hθ.2
      (g := fun t ↦ β * (Real.exp (-lam * discountG σ t) -
        κ * Real.exp (-lam * discountG σ θ))) fun t ht ↦ by
        rw [objIntegrand2_def, sparingFirstPolicy_of_le ht.1.le,
          (sparingFirstPolicy_controlState hθ).2 t ⟨ht.1.le, ht.2.le⟩,
          sparingState_def, sparingState_def]; ring,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((continuous_exp_mul_discountG (-lam) σ).intervalIntegrable θ 1) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma hasDerivAt_sparingFirst_reduced (β κ σ lam θ : ℝ) :
    HasDerivAt
      (fun s ↦ β * ((∫ t in s..1, Real.exp (-lam * discountG σ t)) -
        κ * Real.exp (-lam * discountG σ s) * (1 - s)))
      (β * Real.exp (-lam * discountG σ θ) * (-1 + κ + κ * lam * discountH σ θ * (1 - θ))) θ := by
  have hc := continuous_exp_mul_discountG (-lam) σ
  have hint : HasDerivAt (fun s ↦ ∫ t in s..1, Real.exp (-lam * discountG σ t))
      (-Real.exp (-lam * discountG σ θ)) θ := by
    rw [show (fun s ↦ ∫ t in s..1, Real.exp (-lam * discountG σ t)) =
        fun s ↦ -(∫ t in (1 : ℝ)..s, Real.exp (-lam * discountG σ t)) from
      funext fun s ↦ intervalIntegral.integral_symm 1 s]
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 θ)
      (hc.stronglyMeasurableAtFilter volume (𝓝 θ)) hc.continuousAt).neg
  have hexp := (((hasDerivAt_discountG σ θ).const_mul (-lam)).exp).const_mul κ
  exact ((hint.fun_sub (hexp.fun_mul (hasDerivAt_const_sub 1 θ))).const_mul β).congr_deriv (by ring)

/-- Derivative of `θ' ↦ objective2 ... (sparingFirstPolicy θ')` with respect to $\theta$ at every
interior switching time $\theta \in (0, 1)$, together with the within-$[0, 1]$ derivative across
$[0, 1]$. -/
theorem sparingFirst_objective2_hasDerivAt (β κ σ lam : ℝ) {θ : ℝ} :
    (θ ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy s))
        (β * Real.exp (-lam * discountG σ θ) * (-1 + κ + κ * lam * discountH σ θ * (1 - θ))) θ) ∧
    (θ ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy s))
        (β * Real.exp (-lam * discountG σ θ) * (-1 + κ + κ * lam * discountH σ θ * (1 - θ)))
        (Icc 0 1) θ) := by
  have hd := hasDerivAt_sparingFirst_reduced β κ σ lam θ
  exact ⟨fun hθ ↦ hd.congr_of_eventuallyEq (eventually_of_mem (Icc_mem_nhds hθ.1 hθ.2)
      fun _ hs ↦ sparingFirst_objective2_eq β κ σ lam hs),
    fun hθ ↦ hd.hasDerivWithinAt.congr (fun _ hs ↦ sparingFirst_objective2_eq β κ σ lam hs)
      (sparingFirst_objective2_eq β κ σ lam hθ)⟩

/-- Solvability criterion `(spar)` and unique optimal switching-time location for sparing-first
single-switching policies. -/
theorem theorem2b_unique_location {α β κ σ lam : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β) :
    ((∃ θ ∈ Icc (0 : ℝ) 1, lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1) ↔
      (1 + lam * discountH σ 0)⁻¹ ≤ κ) ∧
    ((1 + lam * discountH σ 0)⁻¹ < κ →
      ∃! θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 ∧ lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1) ∧
    (∀ θ ∈ Icc (0 : ℝ) 1,
      (θ < 1 →
        (lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1 ↔
          1 = θ + (κ⁻¹ - 1) / (lam * discountH σ θ))) ∧
      (lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1 →
        θ < 1 ∧ (0 < θ ↔ (1 + lam * discountH σ 0)⁻¹ < κ) ∧
        ∀ θ' ∈ Icc (0 : ℝ) 1, θ' ≠ θ →
          objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy θ') <
            objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy θ))) := by
  obtain ⟨hβ, hκ0, hκ1⟩ := kappa_mem_Ioo hα hαβ hκ
  have hκ_inv1 : 0 < κ⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hκ0).2 hκ1)
  have hh0 : 0 < discountH σ 0 := discountH_pos hσ zero_lt_one
  have h1lam : 0 < 1 + lam * discountH σ 0 := by positivity
  let ψ : ℝ → ℝ := fun s ↦ lam * (1 - s) * discountH σ s
  have hψ_cont : Continuous ψ :=
    (continuous_const.mul (continuous_const.sub continuous_id)).mul (continuous_discountH σ)
  have hψ_anti : StrictAntiOn ψ (Icc 0 1) := fun _ ha _ hb hab ↦ by
    dsimp [ψ]; nlinarith [strictAntiOn_one_sub_mul_discountH hσ ha.2 hb.2 hab]
  have hspar_le : (1 + lam * discountH σ 0)⁻¹ ≤ κ ↔ κ⁻¹ - 1 ≤ lam * discountH σ 0 := by
    rw [inv_le_comm₀ h1lam hκ0]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hspar_lt : (1 + lam * discountH σ 0)⁻¹ < κ ↔ κ⁻¹ - 1 < lam * discountH σ 0 := by
    rw [inv_lt_comm₀ h1lam hκ0]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hexists : (∃ θ ∈ Icc (0 : ℝ) 1, lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1) ↔
      (1 + lam * discountH σ 0)⁻¹ ≤ κ := by
    rw [hspar_le]
    exact ⟨fun ⟨θ, hθ, hψθ⟩ ↦ by
        have hm := hψ_anti.antitoneOn ⟨le_rfl, zero_le_one⟩ hθ hθ.1; dsimp [ψ] at hm; linarith,
      fun hle ↦ intermediate_value_Icc' zero_le_one hψ_cont.continuousOn
        ⟨by simp [ψ, hκ_inv1.le], by simpa [ψ] using hle⟩⟩
  refine ⟨hexists, fun hlt ↦ ?_, fun θ hθ ↦ ?_⟩
  · obtain ⟨θ, hθ, hψθ⟩ := hexists.2 hlt.le
    refine ⟨θ, ⟨⟨lt_of_le_of_ne hθ.1 fun h0 ↦ by
        rw [← h0] at hψθ; simp at hψθ; linarith [hspar_lt.1 hlt],
      lt_of_le_of_ne hθ.2 fun h1 ↦ by rw [h1] at hψθ; simp at hψθ; linarith⟩, hψθ⟩,
      fun y ⟨hy, hψy⟩ ↦ hψ_anti.injOn (Ioo_subset_Icc_self hy) hθ (hψy.trans hψθ.symm)⟩
  · refine ⟨fun hlt1 ↦ by
        have hden : lam * discountH σ θ ≠ 0 := mul_ne_zero hlam.ne' (discountH_pos hσ hlt1).ne'
        rw [show lam * (1 - θ) * discountH σ θ = (1 - θ) * (lam * discountH σ θ) by ring,
          ← eq_div_iff hden]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
      fun hψθ ↦ ⟨lt_of_le_of_ne hθ.2 fun h1 ↦ by rw [h1] at hψθ; simp at hψθ; linarith,
        by rw [hspar_lt]; exact ⟨fun hp ↦ by
            have hm := hψ_anti ⟨le_rfl, zero_le_one⟩ hθ hp; dsimp [ψ] at hm; linarith,
          fun hp ↦ lt_of_le_of_ne hθ.1 fun h0 ↦ by rw [← h0] at hψθ; simp at hψθ; linarith⟩,
        fun θ' hθ' hne ↦ ?_⟩⟩
    have hfac : ∀ s, -1 + κ + κ * lam * discountH σ s * (1 - s) = κ * (ψ s - ψ θ) := fun s ↦ by
      have hκψ : κ * (lam * (1 - θ) * discountH σ θ) = 1 - κ := by
        rw [hψθ, mul_sub, mul_inv_cancel₀ hκ0.ne', mul_one]
      dsimp [ψ]; linear_combination hκψ
    exact strict_max_on_Icc (fun _ hs ↦ (sparingFirst_objective2_hasDerivAt β κ σ lam).2 hs)
      hθ hθ' hne
      (fun s hs ↦ by
        rw [hfac s]; exact mul_pos (mul_pos hβ (Real.exp_pos _))
          (mul_pos hκ0 (sub_pos.2 (hψ_anti ⟨hs.1.le, hs.2.le.trans hθ.2⟩ hθ hs.2))))
      (fun s hs ↦ by
        rw [hfac s]; exact mul_neg_of_pos_of_neg (mul_pos hβ (Real.exp_pos _))
          (mul_neg_of_pos_of_neg hκ0 (sub_neg.2 (hψ_anti hθ ⟨hθ.1.trans hs.1.le, hs.2.le⟩ hs.1))))

private lemma sparingFirst_switchingCurve_left_eq {α β κ σ lam θ t : ℝ}
    (hσ : 0 < σ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) (hκ_ne : κ ≠ 0) (hκ : κ = 1 - α / β)
    (hfoc : lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1) (ht : t ∈ Icc (0 : ℝ) θ) :
    switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t =
      controlState σ lam (sparingFirstPolicy θ) t /
        (κ + (1 - κ) * ((discountH σ t * Real.exp (lam * discountG σ t)) /
          (discountH σ θ * Real.exp (lam * discountG σ θ)))) := by
  have hθ_Icc := Ioo_subset_Icc_self hθ
  rw [(lemma2b_switchingCurve σ lam hθ_Icc hβ hκ).1 t ht,
    (sparingFirstPolicy_controlState hθ_Icc).1 t ht]; congr 1
  have hlam1θ : lam * (1 - θ) = (κ⁻¹ - 1) / discountH σ θ :=
    (eq_div_iff (discountH_pos hσ hθ.2).ne').2 hfoc
  have hexp : Real.exp (-lam * (discountG σ θ - discountG σ t)) =
      Real.exp (lam * discountG σ t) / Real.exp (lam * discountG σ θ) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [show κ * (1 + lam * (1 - θ) * discountH σ t *
      Real.exp (-lam * (discountG σ θ - discountG σ t))) =
      κ * (1 + (lam * (1 - θ)) * discountH σ t *
        Real.exp (-lam * (discountG σ θ - discountG σ t))) by ring, hlam1θ, hexp]
  field_simp [hκ_ne, (discountH_pos hσ hθ.2).ne', (Real.exp_pos (lam * discountG σ θ)).ne']

private lemma sparingFirst_left_lt_iff {α β κ σ lam θ t : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hfoc : lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1)
    (ht : t ∈ Ico (0 : ℝ) θ) :
    switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t <
        controlState σ lam (sparingFirstPolicy θ) t ↔
      discountH σ θ * Real.exp (lam * discountG σ θ) <
        discountH σ t * Real.exp (lam * discountG σ t) := by
  obtain ⟨hβ, hκ0, hκ1⟩ := kappa_mem_Ioo hα hαβ hκ
  rw [sparingFirst_switchingCurve_left_eq hσ hθ hβ.ne' hκ0.ne' hκ hfoc ⟨ht.1, ht.2.le⟩]
  have hHθ : 0 < discountH σ θ * Real.exp (lam * discountG σ θ) :=
    mul_pos (discountH_pos hσ hθ.2) (Real.exp_pos _)
  have hHt : 0 < discountH σ t * Real.exp (lam * discountG σ t) :=
    mul_pos (discountH_pos hσ (ht.2.trans hθ.2)) (Real.exp_pos _)
  have hd_pos : 0 < κ + (1 - κ) * ((discountH σ t * Real.exp (lam * discountG σ t)) /
      (discountH σ θ * Real.exp (lam * discountG σ θ))) :=
    add_pos hκ0 (mul_pos (sub_pos.2 hκ1) (div_pos hHt hHθ))
  have hc_pos := controlState_pos σ lam (sparingFirstPolicy θ) t
  rw [div_lt_iff₀ hd_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ lt_mul_of_one_lt_right hc_pos
    (by linarith [mul_lt_mul_of_pos_left ((one_lt_div hHθ).2 h) (sub_pos.2 hκ1)])⟩
  have hm0 : controlState σ lam (sparingFirstPolicy θ) t * 1 <
      controlState σ lam (sparingFirstPolicy θ) t *
        (κ + (1 - κ) * ((discountH σ t * Real.exp (lam * discountG σ t)) /
          (discountH σ θ * Real.exp (lam * discountG σ θ)))) := by rwa [mul_one]
  exact (one_lt_div hHθ).1
    (lt_of_mul_lt_mul_left (by linarith [lt_of_mul_lt_mul_left hm0 hc_pos.le]) (sub_pos.2 hκ1).le)

private lemma sparingFirst_right_of_lt_eta {α β κ σ lam θ : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hfoc : lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1)
    (heta : lam < etaRatio σ θ) :
    ∀ t ∈ Ioc θ 1,
      controlState σ lam (sparingFirstPolicy θ) t <
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t := by
  obtain ⟨hβ, hκ0, _⟩ := kappa_mem_Ioo hα hαβ hκ
  have hθ_Icc := Ioo_subset_Icc_self hθ
  have hanti : StrictAntiOn (expMulLinH σ lam 1) (Icc θ 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc θ 1) (continuous_expMulLinH σ lam 1).continuousOn
      fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hasDerivAt_expMulLinH hσ lam 1 hs.2).deriv]
        exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos hlam (sub_pos.2 hs.2))
          (pow_pos (discountH_pos hσ hs.2) 2)) (Real.exp_pos _))
          (by linarith [strictMonoOn_etaRatio_Iio hσ hθ.2 hs.2 hs.1])
  intro t ht
  have hratio : switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t =
      controlState σ lam (sparingFirstPolicy θ) t *
        (expMulLinH σ lam 1 θ / expMulLinH σ lam 1 t) := by
    rw [(lemma2b_switchingCurve σ lam hθ_Icc hβ.ne' hκ).2 t ⟨ht.1.le, ht.2⟩,
      (sparingFirstPolicy_controlState hθ_Icc).2 t ⟨ht.1.le, ht.2⟩,
      sparingState_def, sparingState_def]; dsimp [expMulLinH]
    have h1t : 0 < 1 + lam * (1 - t) * discountH σ t := by
      linarith [mul_nonneg (mul_nonneg hlam.le (sub_nonneg.2 ht.2)) (discountH_nonneg hσ.le ht.2)]
    rw [show 1 + lam * (1 - θ) * discountH σ θ = κ⁻¹ by linarith [hfoc],
      exp_neg_mul_eq_inv lam (discountG σ t), exp_neg_mul_eq_inv lam (discountG σ θ)]
    field_simp [hκ0.ne', (Real.exp_pos (lam * discountG σ t)).ne',
      (Real.exp_pos (lam * discountG σ θ)).ne', h1t.ne']
  rw [hratio]
  exact lt_mul_of_one_lt_right (controlState_pos σ lam _ t)
    ((one_lt_div (expMulLinH_pos hσ.le hlam.le ht.2 ht.2)).2
      (hanti ⟨le_rfl, hθ.2.le⟩ ⟨ht.1.le, ht.2⟩ ht.1))

/-- Exact equivalence between full sparing-first switching-curve inequalities on $[0, \theta)$ and
$(\theta, 1]$, the news-arrival bound $\lambda < -\log(h(\theta)/h(0))/g(\theta)$, and the lower
bound on $\theta$ at the location root $\lambda(1 - \theta)h(\theta) = \kappa^{-1} - 1$. -/
theorem theorem2b_switchingCurve_iff {α β κ σ lam θ : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β)
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hfoc : lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1) :
    (((∀ t ∈ Ico (0 : ℝ) θ,
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t <
          controlState σ lam (sparingFirstPolicy θ) t) ∧
      (∀ t ∈ Ioc θ 1,
        controlState σ lam (sparingFirstPolicy θ) t <
          switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t)) ↔
      lam < -Real.log (discountH σ θ / discountH σ 0) / discountG σ θ) ∧
    (lam < -Real.log (discountH σ θ / discountH σ 0) / discountG σ θ ↔
      κ⁻¹ - 1 < (1 - θ) * discountH σ θ *
        (-Real.log (discountH σ θ / discountH σ 0) / discountG σ θ)) := by
  have hh0 : 0 < discountH σ 0 := discountH_pos hσ zero_lt_one
  have hhθ : 0 < discountH σ θ := discountH_pos hσ hθ.2
  have hgθ : 0 < discountG σ θ := discountG_pos hσ hθ.1 hθ.2.le
  have hlog_iff : discountH σ θ * Real.exp (lam * discountG σ θ) <
      discountH σ 0 * Real.exp (lam * discountG σ 0) ↔
      lam < -Real.log (discountH σ θ / discountH σ 0) / discountG σ θ := by
    rw [discountG_zero, mul_zero, Real.exp_zero, mul_one, ← lt_div_iff₀' hhθ,
      ← Real.exp_log (div_pos hh0 hhθ), Real.exp_lt_exp, lt_div_iff₀ hgθ,
      neg_log_div_eq_log_div hhθ hh0]
  have hpos : 0 < (1 - θ) * discountH σ θ := mul_pos (sub_pos.2 hθ.2) hhθ
  refine ⟨?_, ⟨fun h ↦ by nlinarith [hfoc], fun h ↦ by nlinarith [hfoc]⟩⟩
  rw [← hlog_iff, ← forall_discountH_mul_exp_gt_iff hσ hθ.1 hθ.2]
  exact ⟨fun h t ht ↦ (sparingFirst_left_lt_iff hσ hα hαβ hκ hθ hfoc ht).1 (h.1 t ht),
    fun hall ↦ ⟨fun t ht ↦ (sparingFirst_left_lt_iff hσ hα hαβ hκ hθ hfoc ht).2 (hall t ht),
      sparingFirst_right_of_lt_eta hσ hlam hα hαβ hκ hθ hfoc
        (lt_etaRatio_of_discountH_mul_exp_le hσ hθ.1 hθ.2 (hall 0 ⟨le_rfl, hθ.1⟩).le)⟩⟩

/-- Pontryagin necessity for an interior sparing-first single-switching equilibrium: if
`sparingFirstPolicy θ` ($\theta \in (0, 1)$) maximizes `objective2` over admissible controls, then
$\theta$ satisfies $\lambda(1 - \theta)h(\theta) = \kappa^{-1} - 1$, strict switching-curve
separation on $(0, \theta)$ and $(\theta, 1]$, and $\lambda \le -\log(h(\theta)/h(0))/g(\theta)$. -/
theorem theorem2b_equilibrium_necessary {α β κ σ lam θ : ℝ}
    (hσ : 0 < σ) (hlam : 0 < lam) (hα : 0 < α) (hαβ : α < β) (hκ : κ = 1 - α / β)
    (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hopt : ∀ w, IsAdmissibleControl w →
      objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam w ≤
        objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy θ)) :
    lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1 ∧
      lam ≤ -Real.log (discountH σ θ / discountH σ 0) / discountG σ θ ∧
      (∀ t ∈ Ioo (0 : ℝ) θ,
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t <
          controlState σ lam (sparingFirstPolicy θ) t) ∧
      (∀ t ∈ Ioc θ 1,
        controlState σ lam (sparingFirstPolicy θ) t <
          switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t) := by
  obtain ⟨hβ, hκ0, hκ1⟩ := kappa_mem_Ioo hα hαβ hκ
  have hlmax : IsLocalMax
      (fun s ↦ objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (sparingFirstPolicy s)) θ :=
    Filter.Eventually.of_forall fun s ↦ hopt _ (isAdmissibleControl_sparingFirstPolicy s)
  have hlin0 := (mul_eq_zero.1 (hlmax.hasDerivAt_eq_zero
    ((sparingFirst_objective2_hasDerivAt β κ σ lam).1 hθ))).resolve_left
    (mul_ne_zero hβ.ne' (Real.exp_pos _).ne')
  have hfoc : lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1 := by
    have hm := congrArg (κ⁻¹ * ·) hlin0; field_simp [hκ0.ne'] at hm ⊢; linarith
  have hh0 : 0 < discountH σ 0 := discountH_pos hσ zero_lt_one
  have hhθ : 0 < discountH σ θ := discountH_pos hσ hθ.2
  have hHθ : 0 < discountH σ θ * Real.exp (lam * discountG σ θ) := mul_pos hhθ (Real.exp_pos _)
  have hle_Ioo : ∀ t ∈ Ioo (0 : ℝ) θ,
      discountH σ θ * Real.exp (lam * discountG σ θ) ≤
        discountH σ t * Real.exp (lam * discountG σ t) := fun t ht ↦ by
    have hca : ContinuousAt (sparingFirstPolicy θ) t := (continuousAt_const (y := (1 : ℝ))).congr
      (eventually_of_mem (isOpen_Iio.mem_nhds ht.2) fun _ hs ↦ (sparingFirstPolicy_of_lt hs).symm)
    have hp := proposition1_necessary hσ.le hlam.le continuousOn_const continuousOn_const
      (fun _ _ ↦ hαβ) (fun _ _ ↦ hβ) (fun _ _ ↦ hκ) (isAdmissibleControl_sparingFirstPolicy θ)
      hopt ⟨ht.1, ht.2.trans hθ.2⟩ hca
    by_contra hlt; push Not at hlt
    have hd_pos : 0 < κ + (1 - κ) * ((discountH σ t * Real.exp (lam * discountG σ t)) /
        (discountH σ θ * Real.exp (lam * discountG σ θ))) :=
      add_pos hκ0 (mul_pos (sub_pos.2 hκ1)
        (div_pos (mul_pos (discountH_pos hσ (ht.2.trans hθ.2)) (Real.exp_pos _)) hHθ))
    have hd_lt1 : κ + (1 - κ) * ((discountH σ t * Real.exp (lam * discountG σ t)) /
        (discountH σ θ * Real.exp (lam * discountG σ θ))) < 1 := by
      nlinarith [sub_pos.2 hκ1, (div_lt_one hHθ).2 hlt]
    have hgt : controlState σ lam (sparingFirstPolicy θ) t <
        switchingCurve (fun _ ↦ α) (fun _ ↦ β) σ lam (sparingFirstPolicy θ) t := by
      rw [sparingFirst_switchingCurve_left_eq hσ hθ hβ.ne' hκ0.ne' hκ hfoc ⟨ht.1.le, ht.2.le⟩,
        lt_div_iff₀ hd_pos]
      nlinarith [controlState_pos σ lam (sparingFirstPolicy θ) t]
    exact one_ne_zero (sparingFirstPolicy_of_lt ht.2 ▸ hp.2.1 hgt)
  have h0_le : discountH σ θ * Real.exp (lam * discountG σ θ) ≤
      discountH σ 0 * Real.exp (lam * discountG σ 0) :=
    ge_of_tendsto ((((continuous_discountH σ).mul (continuous_exp_mul_discountG lam σ)).tendsto 0)
      |>.mono_left nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsGT hθ.1) hle_Ioo)
  have hlam_le : lam ≤ -Real.log (discountH σ θ / discountH σ 0) / discountG σ θ := by
    have h1 : Real.exp (lam * discountG σ θ) ≤ discountH σ 0 / discountH σ θ :=
      (le_div_iff₀' hhθ).2 (by simpa using h0_le)
    rw [← Real.exp_log (div_pos hh0 hhθ), Real.exp_le_exp] at h1
    rwa [le_div_iff₀ (discountG_pos hσ hθ.1 hθ.2.le), neg_log_div_eq_log_div hhθ hh0]
  exact ⟨hfoc, hlam_le,
    fun t ht ↦ (sparingFirst_left_lt_iff hσ hα hαβ hκ hθ hfoc ⟨ht.1.le, ht.2⟩).2
      ((le_min h0_le le_rfl).trans_lt (discountH_mul_exp_min_endpoints hσ ht.1 ht.2 hθ.2)),
    sparingFirst_right_of_lt_eta hσ hlam hα hαβ hκ hθ hfoc
      (lt_etaRatio_of_discountH_mul_exp_le hσ hθ.1 hθ.2 h0_le)⟩

/-- Implicit sparing-first switching-time function $\theta(\lambda)$ solving
$(1 - \theta) h(\theta) = (\kappa^{-1} - 1) / \lambda$ on $[0, 1]$. -/
def sparingSwitchTime (σ κ lam : ℝ) : ℝ :=
  Function.invFunOn (fun θ ↦ (1 - θ) * discountH σ θ) (Icc 0 1) ((κ⁻¹ - 1) / lam)

/-- Definitional unfolding of `sparingSwitchTime`. -/
theorem sparingSwitchTime_def (σ κ lam : ℝ) :
    sparingSwitchTime σ κ lam =
      Function.invFunOn (fun θ ↦ (1 - θ) * discountH σ θ) (Icc 0 1) ((κ⁻¹ - 1) / lam) := by rfl

/-- Comparative statics of the sparing-first switching time $\theta(\lambda)$: strict increase on
$((\kappa^{-1}-1)/h(0), \infty)$ and exact positive derivative
$\theta'(\lambda) = (1 - \theta) h(\theta) / (\lambda (h(\theta) - (1 - \theta) h'(\theta))) > 0$.
-/
theorem theorem2b_comparative_statics {σ κ : ℝ} (hσ : 0 < σ) (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    let U : Set ℝ := Ioi ((κ⁻¹ - 1) / discountH σ 0)
    (∀ lam ∈ U, sparingSwitchTime σ κ lam ∈ Ioo (0 : ℝ) 1 ∧
      lam * (1 - sparingSwitchTime σ κ lam) * discountH σ (sparingSwitchTime σ κ lam) = κ⁻¹ - 1) ∧
    StrictMonoOn (sparingSwitchTime σ κ) U ∧
    ∀ lam ∈ U,
      let θ := sparingSwitchTime σ κ lam
      HasDerivAt (sparingSwitchTime σ κ)
        ((1 - θ) * discountH σ θ / (lam * (discountH σ θ - (1 - θ) * discountHDeriv σ θ))) lam ∧
      0 < (1 - θ) * discountH σ θ / (lam * (discountH σ θ - (1 - θ) * discountHDeriv σ θ)) := by
  intro U
  have hκ_inv1 : 0 < κ⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hκ0).2 hκ1)
  have hh0 : 0 < discountH σ 0 := discountH_pos hσ zero_lt_one
  let w : ℝ → ℝ := fun t ↦ (1 - t) * discountH σ t
  have hw_cont : Continuous w := (continuous_const.sub continuous_id).mul (continuous_discountH σ)
  have hinv : ∀ lam ∈ U, sparingSwitchTime σ κ lam ∈ Ioo (0 : ℝ) 1 ∧
      lam * (1 - sparingSwitchTime σ κ lam) * discountH σ (sparingSwitchTime σ κ lam) =
        κ⁻¹ - 1 := fun lam hlam ↦ by
    have hlam_pos : 0 < lam := (div_pos hκ_inv1 hh0).trans hlam
    have hdiv_pos : 0 < (κ⁻¹ - 1) / lam := div_pos hκ_inv1 hlam_pos
    have hdiv_lt : (κ⁻¹ - 1) / lam < discountH σ 0 :=
      (div_lt_iff₀ hlam_pos).2 (by linarith [(div_lt_iff₀ hh0).1 hlam])
    have hex : ∃ θ ∈ Icc (0 : ℝ) 1, w θ = (κ⁻¹ - 1) / lam :=
      intermediate_value_Icc' zero_le_one hw_cont.continuousOn
        ⟨by simp [w, hdiv_pos.le], by simpa [w] using hdiv_lt.le⟩
    rw [sparingSwitchTime_def]
    obtain ⟨hmem, hw_eq⟩ := Function.invFunOn_pos hex
    refine ⟨⟨lt_of_le_of_ne hmem.1 fun h0 ↦ by
        rw [← h0] at hw_eq; dsimp [w] at hw_eq; simp at hw_eq; linarith,
      lt_of_le_of_ne hmem.2 fun h1 ↦ by
        rw [h1] at hw_eq; dsimp [w] at hw_eq; simp at hw_eq; linarith⟩, ?_⟩
    have hm := (eq_div_iff hlam_pos.ne').1 hw_eq; dsimp [w] at hm; linarith
  let f : ℝ → ℝ := fun t ↦ (κ⁻¹ - 1) / w t
  have hf_mono : StrictMonoOn f (Ioo 0 1) := fun _ ha _ hb hab ↦
    div_lt_div_of_pos_left hκ_inv1 (mul_pos (sub_pos.2 hb.2) (discountH_pos hσ hb.2))
      (strictAntiOn_one_sub_mul_discountH hσ ha.2.le hb.2.le hab)
  have hf_left : ∀ y ∈ U, sparingSwitchTime σ κ y ∈ Ioo (0 : ℝ) 1 ∧
      f (sparingSwitchTime σ κ y) = y := fun y hy ↦ by
    obtain ⟨hmem, hfoc⟩ := hinv y hy
    have hwy : 0 < w (sparingSwitchTime σ κ y) :=
      mul_pos (sub_pos.2 hmem.2) (discountH_pos hσ hmem.2)
    exact ⟨hmem, by dsimp [f]; rw [div_eq_iff hwy.ne']; dsimp [w]; linarith⟩
  obtain ⟨hmono, hcont⟩ := strictMonoOn_and_cont_of_left_inv hf_mono isOpen_Ioi hf_left
  refine ⟨hinv, hmono, fun lam hlam ↦ ?_⟩
  let θ := sparingSwitchTime σ κ lam
  obtain ⟨hθ_mem, hfoc⟩ := hinv lam hlam
  change θ ∈ Ioo (0 : ℝ) 1 at hθ_mem; change lam * (1 - θ) * discountH σ θ = κ⁻¹ - 1 at hfoc
  have hlam_pos : 0 < lam := (div_pos hκ_inv1 hh0).trans hlam
  have hwθ : 0 < w θ := mul_pos (sub_pos.2 hθ_mem.2) (discountH_pos hσ hθ_mem.2)
  have hbr_pos : 0 < discountH σ θ - (1 - θ) * discountHDeriv σ θ := by
    nlinarith [discountH_pos hσ hθ_mem.2, discountHDeriv_neg hσ θ, sub_pos.2 hθ_mem.2]
  have hw_deriv : HasDerivAt w (-(discountH σ θ - (1 - θ) * discountHDeriv σ θ)) θ :=
    ((hasDerivAt_const_sub 1 θ).fun_mul (hasDerivAt_discountH σ θ)).congr_deriv (by ring)
  have hf_deriv : HasDerivAt f
      (lam * (discountH σ θ - (1 - θ) * discountHDeriv σ θ) / ((1 - θ) * discountH σ θ)) θ := by
    refine (((hw_deriv.inv hwθ.ne').const_mul (κ⁻¹ - 1)).congr_deriv
      (g' := (κ⁻¹ - 1) * (discountH σ θ - (1 - θ) * discountHDeriv σ θ) / (w θ) ^ 2)
      (by ring)).congr_deriv ?_
    rw [← hfoc]; dsimp [w]; field_simp [(sub_pos.2 hθ_mem.2).ne', (discountH_pos hσ hθ_mem.2).ne']
  have hf'_pos : 0 < lam * (discountH σ θ - (1 - θ) * discountHDeriv σ θ) /
      ((1 - θ) * discountH σ θ) := div_pos (mul_pos hlam_pos hbr_pos) hwθ
  exact ⟨(HasDerivAt.of_local_left_inverse (hcont lam hlam) hf_deriv hf'_pos.ne'
      (eventually_of_mem (isOpen_Ioi.mem_nhds hlam) fun y hy ↦ (hf_left y hy).2)).congr_deriv
      (by rw [inv_div]),
    by simpa only [inv_div] using inv_pos.2 hf'_pos⟩

/-! ### 6. Coexistence Threshold $\lambda_{\mathrm{crit}}$ -/

private lemma discountG_one_lt_discountH_zero {σ : ℝ} (hσ : 0 < σ) :
    discountG σ 1 < discountH σ 0 := by
  rw [discountG_def, show discountH σ 0 = ∫ _ in (0 : ℝ)..1, discountH σ 0 by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one (continuous_discountH σ).continuousOn continuousOn_const
    (fun _ hu ↦ (strictAnti_discountH hσ).antitone hu.1.le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, strictAnti_discountH hσ (by norm_num)⟩

private lemma quadratic_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let k : ℝ → ℝ := fun u ↦ Real.exp u - (1 + u + u ^ 2 / 2)
  have hk_mono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [k]; fun_prop)
      (fun u _ ↦ by dsimp [k]; fun_prop) fun u _ ↦ by
        have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) u u :=
          (((hasDerivAt_id' u).pow 2).div_const 2).congr_deriv (by ring)
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (1 + u) u :=
          (((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add hp).congr_deriv
            (by ring)
        rw [((Real.hasDerivAt_exp u).fun_sub h1).deriv]; linarith [Real.add_one_le_exp u]
  have hk0 : 0 ≤ k x := by simpa [k] using hk_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
  dsimp [k] at hk0; linarith

/-- Existence and uniqueness of the positive critical arrival rate $\lambda_{\mathrm{crit}} > 0$
solving $e^{\lambda g(1)} = 1 + \lambda h(0)$, together with the strict coexistence inequality
$(1 + \lambda h(0))^{-1} < e^{-\lambda g(1)}$ on $(0, \lambda_{\mathrm{crit}})$ and its reversal
on $(\lambda_{\mathrm{crit}}, \infty)$. -/
theorem coexistence_lambda_crit {σ : ℝ} (hσ : 0 < σ) :
    (∃! lam_c : ℝ, 0 < lam_c ∧
      Real.exp (lam_c * discountG σ 1) = 1 + lam_c * discountH σ 0) ∧
    ∀ lam_c : ℝ, 0 < lam_c →
      Real.exp (lam_c * discountG σ 1) = 1 + lam_c * discountH σ 0 →
      (∀ lam ∈ Ioo 0 lam_c, (1 + lam * discountH σ 0)⁻¹ < Real.exp (-lam * discountG σ 1) ∧
        ∀ κ ∈ Ico (Real.exp (-lam * discountG σ 1)) 1,
          Real.exp (-lam * discountG σ 1) ≤ κ ∧ (1 + lam * discountH σ 0)⁻¹ < κ) ∧
      (∀ lam, lam_c < lam → Real.exp (-lam * discountG σ 1) < (1 + lam * discountH σ 0)⁻¹) := by
  let g₁ := discountG σ 1; let h₀ := discountH σ 0
  have hg₁_pos : 0 < g₁ := discountG_pos hσ zero_lt_one le_rfl
  have hg₁_lt : g₁ < h₀ := discountG_one_lt_discountH_zero hσ
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (r * g₁) - (1 + r * h₀)
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have hΦ_deriv : ∀ r, HasDerivAt Φ (g₁ * Real.exp (r * g₁) - h₀) r := fun r ↦
    ((((hasDerivAt_id' r).mul_const g₁).exp).fun_sub
      ((hasDerivAt_const r (1 : ℝ)).fun_add ((hasDerivAt_id' r).mul_const h₀))).congr_deriv
      (by ring)
  have hΦ_conv : StrictConvexOn ℝ univ Φ :=
    strictConvexOn_of_deriv2_pos' convex_univ hΦ_cont.continuousOn fun r _ ↦ by
      have hd1 : deriv Φ = fun s ↦ g₁ * Real.exp (s * g₁) - h₀ :=
        funext fun s ↦ (hΦ_deriv s).deriv
      have hd2 : HasDerivAt (deriv Φ) (g₁ ^ 2 * Real.exp (r * g₁)) r := by
        rw [hd1]
        exact (((((hasDerivAt_id' r).mul_const g₁).exp).const_mul g₁).fun_sub
          (hasDerivAt_const r h₀)).congr_deriv (by ring)
      simp only [Function.iterate_succ, Function.iterate_zero, Function.id_comp,
        Function.comp_apply, hd2.deriv]
      exact mul_pos (pow_pos hg₁_pos 2) (Real.exp_pos _)
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hsign : ∀ lam_c : ℝ, 0 < lam_c → Φ lam_c = 0 →
      (∀ lam ∈ Ioo 0 lam_c, Φ lam < 0) ∧ (∀ lam, lam_c < lam → 0 < Φ lam) := fun lam_c hc hc0 ↦
    ⟨fun lam hlam ↦ by
      have hcomb := hΦ_conv.2 (mem_univ 0) (mem_univ lam_c) hc.ne
        (sub_pos.2 ((div_lt_one hc).2 hlam.2)) (div_pos hlam.1 hc) (by ring)
      have hm : (1 - lam / lam_c) • (0 : ℝ) + (lam / lam_c) • lam_c = lam := by simp [hc.ne']
      rwa [hm, hΦ0, hc0, smul_zero, smul_zero, add_zero] at hcomb,
    fun lam hlam ↦ by
      have hl : 0 < lam := hc.trans hlam; have hs : 0 < lam_c / lam := div_pos hc hl
      have hcomb := hΦ_conv.2 (mem_univ 0) (mem_univ lam) hl.ne
        (sub_pos.2 ((div_lt_one hl).2 hlam)) hs (by ring)
      have hm : (1 - lam_c / lam) • (0 : ℝ) + (lam_c / lam) • lam = lam_c := by simp [hl.ne']
      rw [hm, hΦ0, hc0, smul_zero, zero_add, smul_eq_mul] at hcomb
      exact pos_of_mul_pos_right hcomb hs.le⟩
  have hex : ∃ lam_c : ℝ, 0 < lam_c ∧ Φ lam_c = 0 := by
    have hslope := (hasDerivAt_iff_tendsto_slope.1 (hΦ_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)
    have hnb : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    obtain ⟨r₁, hr₁_sl, hr₁_pos⟩ := ((hslope.eventually (gt_mem_nhds
      (by simpa using sub_neg.2 hg₁_lt : g₁ * Real.exp (0 * g₁) - h₀ < 0))).and
      self_mem_nhdsWithin).exists
    rw [slope_def_field, hΦ0, sub_zero, sub_zero, div_lt_iff₀ hr₁_pos] at hr₁_sl
    let r₂ := max r₁ (2 * h₀ / g₁ ^ 2)
    have hr₁₂ : r₁ ≤ r₂ := le_max_left _ _
    have hΦ_r₂ : 0 ≤ Φ r₂ := by
      have hq := quadratic_le_exp_of_nonneg (mul_nonneg (hr₁_pos.trans_le hr₁₂).le hg₁_pos.le)
      have hm : 2 * h₀ ≤ r₂ * g₁ ^ 2 := (div_le_iff₀ (pow_pos hg₁_pos 2)).1 (le_max_right _ _)
      dsimp [Φ]; nlinarith
    obtain ⟨lam_c, hmem, h0⟩ :=
      intermediate_value_Icc hr₁₂ hΦ_cont.continuousOn ⟨by linarith, hΦ_r₂⟩
    exact ⟨lam_c, hr₁_pos.trans_le hmem.1, h0⟩
  refine ⟨?_, fun lam_c hc_pos hc_eq ↦ ?_⟩
  · obtain ⟨lam_c, hc_pos, hc0⟩ := hex
    refine ⟨lam_c, ⟨hc_pos, sub_eq_zero.1 hc0⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩
    rcases lt_trichotomy y lam_c with hlt | rfl | hgt
    · exact absurd (sub_eq_zero.2 hy_eq) ((hsign lam_c hc_pos hc0).1 y ⟨hy_pos, hlt⟩).ne
    · rfl
    · exact absurd (sub_eq_zero.2 hy_eq) ((hsign lam_c hc_pos hc0).2 y hgt).ne'
  · obtain ⟨hneg, hpos⟩ := hsign lam_c hc_pos (sub_eq_zero.2 hc_eq)
    refine ⟨fun lam hlam ↦ ?_, fun lam hlam ↦ ?_⟩
    · have h1 : (1 + lam * h₀)⁻¹ < Real.exp (-lam * g₁) := by
        rw [exp_neg_mul_eq_inv]; exact inv_strictAnti₀ (Real.exp_pos _) (sub_neg.1 (hneg lam hlam))
      exact ⟨h1, fun κ hκ ↦ ⟨hκ.1, h1.trans_le hκ.1⟩⟩
    · have h1pos : 0 < 1 + lam * h₀ := by
        have := hc_pos.trans hlam; have := hg₁_pos.trans hg₁_lt; positivity
      change Real.exp (-lam * g₁) < (1 + lam * h₀)⁻¹
      rw [exp_neg_mul_eq_inv]; exact inv_strictAnti₀ h1pos (sub_pos.1 (hpos lam hlam))

end Papers.arxiv_2210_11315
