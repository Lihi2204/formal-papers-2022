module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.InformationTheory.FDivergence.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# $\varphi$-Divergences, Canonical Generators, and DRO Ambiguity Balls

Preliminaries, empirical context distributions, $\varphi$-divergences, canonical generators
($\chi^2$, Total Variation, Kullback–Leibler), total-variation oscillation bounds, and
distributionally robust optimization (DRO) ambiguity balls and objectives from Sections 2–3 of
*Distributionally Robust Bayesian Optimization with $\varphi$-divergences* (`arXiv:2203.02128v1`).

## Main declarations

* **Preliminaries and empirical context distributions**: `blackBoxObjective`,
  `contextualBOObjective`, `empiricalContextMeasure`,
  `isProbabilityMeasure_empiricalContextMeasure`, `integral_empiricalContextMeasure`.
* **$\varphi$-divergences and canonical generators**: `phiDiv`, `phiDivReal`, `signedPhiDiv`,
  `phiDiv_eq_ofReal_phiDivReal`, `phiDiv_eq_ofReal_phiDivReal_of_convex`, `phiChiSq`, `phiTV`,
  `phiKL`, `phiDiv_phiChiSq`, `phiDiv_phiKL`, `phiDiv_phiTV_of_ac`, `phiDivReal_phiTV_of_ac`,
  `abs_integral_sub_le_half_tvDist_mul_bound`, `abs_integral_sub_le_half_tvDist_mul_range`,
  `integral_ge_integral_sub_half_tvDist_mul_range`.
* **DRO ambiguity balls and objectives**: `droBall`, `droWorstCaseExpect`, `phiDroBall`,
  `signedPhiDroBall`, `nonnegPhiDroBall`, `worstCasePhiExpect`, `signedWorstCasePhiExpect`,
  `nonnegWorstCasePhiExpect`, `drboObjective`, `signedDrboObjective`,
  `worstCasePhiExpect_eq_nonnegWorstCasePhiExpect`.

## Source correspondence

* Section 2 (`content/preliminaries.tex:12-21, 70-87`): `blackBoxObjective`,
  `contextualBOObjective`, `droBall`, `droWorstCaseExpect`.
* Section 3 (`content/theory.tex:3-15`): `empiricalContextMeasure`, `phiDiv`, `phiChiSq`,
  `phiTV`, `phiKL`, `phiDroBall`, `worstCasePhiExpect`, `drboObjective`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

/-! ### 1. Preliminaries, empirical context measures, and `φ`-divergences -/

section Preliminaries

/-- Standard black-box optimization objective `⨆ x : X, f x`. -/
def blackBoxObjective {X : Type*} (f : X → ℝ) : ℝ := ⨆ x : X, f x

theorem blackBoxObjective_def {X : Type*} (f : X → ℝ) :
    blackBoxObjective f = ⨆ x : X, f x := by rfl

/-- Contextual Bayesian optimization objective `⨆ x : X, ∫ c, f x c ∂p`. -/
def contextualBOObjective {X C : Type*} [MeasurableSpace C] (f : X → C → ℝ) (p : Measure C) :
    ℝ :=
  ⨆ x : X, ∫ c, f x c ∂p

theorem contextualBOObjective_def {X C : Type*} [MeasurableSpace C] (f : X → C → ℝ)
    (p : Measure C) :
    contextualBOObjective f p = ⨆ x : X, ∫ c, f x c ∂p := by rfl

theorem contextualBOObjective_eq_blackBoxObjective {X C : Type*} [MeasurableSpace C]
    (f : X → C → ℝ) (p : Measure C) :
    contextualBOObjective f p = blackBoxObjective (fun x ↦ ∫ c, f x c ∂p) := by rfl

theorem le_blackBoxObjective {X : Type*} {f : X → ℝ} (hbdd : BddAbove (Set.range f)) (x : X) :
    f x ≤ blackBoxObjective f := le_ciSup hbdd x

theorem le_contextualBOObjective {X C : Type*} [MeasurableSpace C] {f : X → C → ℝ}
    {p : Measure C} (hbdd : BddAbove (Set.range fun x ↦ ∫ c, f x c ∂p)) (x : X) :
    ∫ c, f x c ∂p ≤ contextualBOObjective f p := le_ciSup hbdd x

/-- Empirical context measure `p_t = t⁻¹ • ∑ s : Fin t, δ_{c_s}`. -/
def empiricalContextMeasure {C : Type*} [MeasurableSpace C] {t : ℕ} (c : Fin t → C) :
    Measure C :=
  (t : ℝ≥0∞)⁻¹ • ∑ s : Fin t, Measure.dirac (c s)

theorem empiricalContextMeasure_def {C : Type*} [MeasurableSpace C] {t : ℕ} (c : Fin t → C) :
    empiricalContextMeasure c = (t : ℝ≥0∞)⁻¹ • ∑ s : Fin t, Measure.dirac (c s) := by rfl

/-- For `t ≠ 0`, `empiricalContextMeasure c` is a probability measure. -/
instance isProbabilityMeasure_empiricalContextMeasure {C : Type*} [MeasurableSpace C]
    {t : ℕ} [NeZero t] (c : Fin t → C) : IsProbabilityMeasure (empiricalContextMeasure c) := by
  refine ⟨?_⟩
  have hsum : ∀ (S : Finset (Fin t)),
      (∑ s ∈ S, Measure.dirac (c s)) Set.univ = (S.card : ℝ≥0∞) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, ih, Finset.card_insert_of_notMem ha, Nat.cast_add,
        Nat.cast_one, add_comm]
  rw [empiricalContextMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    hsum Finset.univ, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne t)) (ENNReal.natCast_ne_top t)

/-- Exact integral formula against the empirical context measure for measurable `h : C → ℝ`. -/
theorem integral_empiricalContextMeasure {C : Type*} [MeasurableSpace C] {t : ℕ}
    (c : Fin t → C) {h : C → ℝ} (hm : Measurable h) :
    ∫ x, h x ∂(empiricalContextMeasure c) = (t : ℝ)⁻¹ * ∑ s : Fin t, h (c s) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [empiricalContextMeasure_def]
  rw [empiricalContextMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  have hint : ∀ s ∈ (Finset.univ : Finset (Fin t)), Integrable h (Measure.dirac (c s)) :=
    fun s _ ↦ ⟨hm.stronglyMeasurable.aestronglyMeasurable,
      by rw [HasFiniteIntegral, lintegral_dirac' _ hm.eNorm]; exact eNorm_lt_top⟩
  rw [integral_finsetSum_measure hint]
  exact Finset.sum_congr rfl fun s _ ↦ integral_dirac' h (c s) hm.stronglyMeasurable

end Preliminaries

section PhiDivergence

/-- Extended-real `φ`-divergence `D_φ(p ‖ q)` built directly on `InformationTheory.fDiv`. -/
def phiDiv {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p q : Measure C) : ℝ≥0∞ :=
  InformationTheory.fDiv φ p q

theorem phiDiv_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p q : Measure C) :
    phiDiv φ p q = InformationTheory.fDiv φ p q := by rfl

/-- Real-valued integral `∫ c, φ (rnDeriv p q c).toReal ∂q` when `p ≪ q`. -/
def phiDivReal {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p q : Measure C) : ℝ :=
  ∫ c, φ (p.rnDeriv q c).toReal ∂q

theorem phiDivReal_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p q : Measure C) :
    phiDivReal φ p q = ∫ c, φ (p.rnDeriv q c).toReal ∂q := by rfl

/-- Signed-density `φ`-divergence functional `∫ c, φ (r c) ∂p`. -/
def signedPhiDiv {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (r : C → ℝ) : ℝ :=
  ∫ c, φ (r c) ∂p

theorem signedPhiDiv_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (r : C → ℝ) : signedPhiDiv φ p r = ∫ c, φ (r c) ∂p := by rfl

theorem phiDiv_self {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (p : Measure C) [SigmaFinite p] : phiDiv φ p p = 0 :=
  InformationTheory.fDiv_self h1 p

theorem phiDiv_of_not_ac {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) {p q : Measure C}
    (hnac : ¬ p ≪ q) : phiDiv φ p q = ⊤ :=
  InformationTheory.fDiv_of_not_ac φ hnac

private lemma convex_subgrad_at_one {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (h1 : φ 1 = 0) :
    ∃ a : ℝ, ∀ t > 0, a * (t - 1) ≤ φ t :=
  ⟨fDivSubgrad φ, fun _ ht ↦ fDivSubgrad_spec hcvx h1 ht⟩

private lemma convexOn_sub_linear_Ioi {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (a : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t ↦ φ t - a * (t - 1)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hle := hcvx.2 hx hy hu hv huv
  simp only [smul_eq_mul] at hle ⊢
  have : a * (u * x + v * y - 1) = u * (a * (x - 1)) + v * (a * (y - 1)) := by
    calc a * (u * x + v * y - 1) = a * (u * x + v * y - (u + v)) := by rw [huv]
      _ = u * (a * (x - 1)) + v * (a * (y - 1)) := by ring
  linarith

/-- General bridge from `phiDiv` to `ENNReal.ofReal (phiDivReal φ p q)` for any convex
generator continuous at `0⁺` (including `phiKL` which can take negative values on `(0, 1)`). -/
theorem phiDiv_eq_ofReal_phiDivReal_of_convex {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    {p q : Measure C} [IsProbabilityMeasure p] [IsProbabilityMeasure q] (hac : p ≪ q)
    (hint : Integrable (fun c ↦ φ (p.rnDeriv q c).toReal) q) :
    phiDiv φ p q = ENNReal.ofReal (phiDivReal φ p q) := by
  obtain ⟨a, ha⟩ := convex_subgrad_at_one hcvx h1
  let g : ℝ → ℝ := fun t ↦ φ t - a * (t - 1)
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g := convexOn_sub_linear_Ioi hcvx a
  have hg1 : g 1 = 0 := by simp [g, h1]
  have hg_nn : ∀ t > 0, 0 ≤ g t := fun t ht ↦ sub_nonneg.mpr (ha t ht)
  have hg_cont0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    hcont0.sub (ContinuousAt.continuousWithinAt (by fun_prop))
  have hg0_nn : 0 ≤ g 0 := ge_of_tendsto hg_cont0 (by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact hg_nn t ht)
  have hf_eq_g : phiDiv φ p q = fDiv g p q := by
    rw [phiDiv_def, fDiv_eq_lintegral_of_subgrad hcvx h1 ha hac,
      fDiv_eq_lintegral_of_subgrad hg_cvx hg1 (a := 0) (fun t ht ↦ by simpa using hg_nn t ht) hac]
    exact lintegral_congr fun c ↦ by simp only [fDivShifted_def, g, zero_mul, sub_zero]
  have hint_rn : Integrable (fun c ↦ (p.rnDeriv q c).toReal) q := Measure.integrable_toReal_rnDeriv
  have hint_lin : Integrable (fun c ↦ a * ((p.rnDeriv q c).toReal - 1)) q :=
    (hint_rn.sub (integrable_const 1)).const_mul a
  have hint_g : Integrable (fun c ↦ g (p.rnDeriv q c).toReal) q := hint.sub hint_lin
  rw [hf_eq_g, fDiv_eq_lintegral_of_nonneg hg_cvx hg1 hg_nn hg_cont0 hac,
    ← ofReal_integral_eq_lintegral_ofReal hint_g]
  · congr 1
    dsimp only [g]
    rw [integral_sub hint hint_lin, integral_const_mul,
      integral_sub hint_rn (integrable_const 1), Measure.integral_toReal_rnDeriv hac,
      integral_const, probReal_univ, smul_eq_mul, probReal_univ]
    simp [phiDivReal_def]
  · exact ae_of_all _ fun c ↦ by
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p.rnDeriv q c).toReal) with h0 | hp
      · simpa [← h0] using hg0_nn
      · exact hg_nn _ hp

/-- Bridge from `phiDiv` to `ENNReal.ofReal (phiDivReal φ p q)` for nonnegative convex
generators continuous at `0⁺`. -/
theorem phiDiv_eq_ofReal_phiDivReal {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (h1 : φ 1 = 0) (hnn : ∀ t > 0, 0 ≤ φ t)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    {p q : Measure C} [IsProbabilityMeasure p] [IsProbabilityMeasure q] (hac : p ≪ q)
    (hint : Integrable (fun c ↦ φ (p.rnDeriv q c).toReal) q) :
    phiDiv φ p q = ENNReal.ofReal (phiDivReal φ p q) := by
  have h0_nn : 0 ≤ φ 0 := ge_of_tendsto hcont0 (by
    filter_upwards [self_mem_nhdsWithin] with t ht; exact hnn t ht)
  rw [phiDiv_def, fDiv_eq_lintegral_of_nonneg hcvx h1 hnn hcont0 hac, phiDivReal_def,
    ← ofReal_integral_eq_lintegral_ofReal hint]
  exact ae_of_all _ fun c ↦ by
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p.rnDeriv q c).toReal) with h0 | hp
    · simpa [← h0] using h0_nn
    · exact hnn _ hp

theorem phiDivReal_nonneg {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    {p q : Measure C} [IsProbabilityMeasure p] [IsProbabilityMeasure q] (hac : p ≪ q)
    (hint : Integrable (fun c ↦ φ (p.rnDeriv q c).toReal) q) :
    0 ≤ phiDivReal φ p q := by
  obtain ⟨a, ha⟩ := convex_subgrad_at_one hcvx h1
  have h0_le : a * (0 - 1) ≤ φ 0 := by
    have hcont : Tendsto (fun s ↦ φ s - a * (s - 1)) (𝓝[>] 0) (𝓝 (φ 0 - a * (0 - 1))) :=
      hcont0.sub (ContinuousAt.continuousWithinAt (by fun_prop))
    have h0_nn : 0 ≤ φ 0 - a * (0 - 1) := ge_of_tendsto hcont (by
      filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_nonneg.mpr (ha s hs))
    linarith
  have hint_rn : Integrable (fun c ↦ (p.rnDeriv q c).toReal) q := Measure.integrable_toReal_rnDeriv
  have hint_lin : Integrable (fun c ↦ a * ((p.rnDeriv q c).toReal - 1)) q :=
    (hint_rn.sub (integrable_const 1)).const_mul a
  have h0 : ∫ c, a * ((p.rnDeriv q c).toReal - 1) ∂q = 0 := by
    rw [integral_const_mul, integral_sub hint_rn (integrable_const 1),
      Measure.integral_toReal_rnDeriv hac, integral_const, probReal_univ, smul_eq_mul,
      probReal_univ]; ring
  rw [phiDivReal_def, ← h0]
  refine integral_mono hint_lin hint fun c ↦ ?_
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (p.rnDeriv q c).toReal) with h0c | hpos
  · simpa [← h0c] using h0_le
  · exact ha _ hpos

private lemma convex_univ_subgrad {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ Set.univ φ) (x₀ : ℝ) :
    ∃ a : ℝ, ∀ t : ℝ, φ x₀ + a * (t - x₀) ≤ φ t := by
  refine ⟨derivWithin φ (Set.Ioi x₀) x₀, fun t ↦ ?_⟩
  have hx₀ : x₀ ∈ interior (Set.univ : Set ℝ) := by simp
  rcases lt_trichotomy t x₀ with hlt | rfl | hgt
  · have hs := hcvx.slope_le_leftDeriv_of_mem_interior (mem_univ t) hx₀ hlt
    have hlr := hcvx.leftDeriv_le_rightDeriv_of_mem_interior hx₀
    rw [slope_def_field] at hs
    have hpos : 0 < x₀ - t := sub_pos.mpr hlt
    have hmul : φ x₀ - φ t ≤ derivWithin φ (Set.Iio x₀) x₀ * (x₀ - t) := (div_le_iff₀ hpos).mp hs
    have := mul_le_mul_of_nonneg_right hlr hpos.le
    linarith
  · simp
  · have hs := hcvx.rightDeriv_le_slope_of_mem_interior hx₀ (mem_univ t) hgt
    rw [slope_def_field] at hs
    have := (le_div_iff₀ (sub_pos.mpr hgt)).mp hs
    linarith

theorem signedPhiDiv_nonneg {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ Set.univ φ) (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p]
    {r : C → ℝ} (hr_int : Integrable r p) (hφ_int : Integrable (fun c ↦ φ (r c)) p)
    (hr_sum : ∫ c, r c ∂p = 1) : 0 ≤ signedPhiDiv φ p r := by
  obtain ⟨a, ha⟩ := convex_univ_subgrad hcvx 1
  simp only [h1, zero_add] at ha
  have hint_lin : Integrable (fun c ↦ a * (r c - 1)) p :=
    (hr_int.sub (integrable_const 1)).const_mul a
  have h0 : ∫ c, a * (r c - 1) ∂p = 0 := by
    rw [integral_const_mul, integral_sub hr_int (integrable_const 1), hr_sum,
      integral_const, probReal_univ, smul_eq_mul]; ring
  rw [signedPhiDiv_def, ← h0]
  exact integral_mono hint_lin hφ_int fun c ↦ ha (r c)

end PhiDivergence

section CanonicalGenerators

/-- Pearson `χ²`-divergence generator `φ(u) = (u - 1) ^ 2`. -/
def phiChiSq (u : ℝ) : ℝ := (u - 1) ^ 2

theorem phiChiSq_def (u : ℝ) : phiChiSq u = (u - 1) ^ 2 := by rfl
@[simp, grind =] theorem phiChiSq_apply (u : ℝ) : phiChiSq u = (u - 1) ^ 2 := by rfl
theorem phiChiSq_one : phiChiSq 1 = 0 := by simp [phiChiSq]
theorem phiChiSq_nonneg (u : ℝ) : 0 ≤ phiChiSq u := sq_nonneg _
theorem continuous_phiChiSq : Continuous phiChiSq := by rw [funext phiChiSq_def]; fun_prop

theorem convexOn_phiChiSq : ConvexOn ℝ Set.univ phiChiSq := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := (Even.convexOn_pow ⟨1, rfl⟩ : ConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2)).2
    (mem_univ (x - 1)) (mem_univ (y - 1)) ha hb hab
  simp only [smul_eq_mul, phiChiSq_apply] at h ⊢
  rwa [show a * (x - 1) + b * (y - 1) = a * x + b * y - 1 by linarith] at h

/-- Total-variation generator `φ(u) = |u - 1|`. -/
def phiTV (u : ℝ) : ℝ := |u - 1|

theorem phiTV_def (u : ℝ) : phiTV u = |u - 1| := by rfl
@[simp, grind =] theorem phiTV_apply (u : ℝ) : phiTV u = |u - 1| := by rfl
theorem phiTV_one : phiTV 1 = 0 := by simp [phiTV]
theorem phiTV_nonneg (u : ℝ) : 0 ≤ phiTV u := abs_nonneg _
theorem continuous_phiTV : Continuous phiTV := by rw [funext phiTV_def]; fun_prop

theorem convexOn_phiTV : ConvexOn ℝ Set.univ phiTV := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, phiTV_apply]
  rw [show a * x + b * y - 1 = a * (x - 1) + b * (y - 1) by linarith]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- Kullback–Leibler generator `φ(u) = u * Real.log u`. -/
def phiKL (u : ℝ) : ℝ := u * Real.log u

theorem phiKL_def (u : ℝ) : phiKL u = u * Real.log u := by rfl
@[simp, grind =] theorem phiKL_apply (u : ℝ) : phiKL u = u * Real.log u := by rfl
theorem phiKL_one : phiKL 1 = 0 := by simp [phiKL]
theorem continuous_phiKL : Continuous phiKL := by
  rw [funext phiKL_def]; exact Real.continuous_mul_log
theorem convexOn_phiKL : ConvexOn ℝ (Set.Ici 0) phiKL := by
  have hfn : phiKL = fun x ↦ x * Real.log x := funext phiKL_def
  rw [hfn]; exact Real.convexOn_mul_log

/-- Exact bridge from `phiDiv phiChiSq` to `InformationTheory.chiSqDiv`. -/
theorem phiDiv_phiChiSq {C : Type*} [MeasurableSpace C] (p q : Measure C)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] : phiDiv phiChiSq p q = chiSqDiv p q := by
  have hfn : phiChiSq = fun t ↦ (t - 1) ^ 2 := funext phiChiSq_def
  rw [phiDiv_def, hfn]; exact fDiv_sub_one_sq p q

/-- Exact bridge from `phiDiv phiKL` to `InformationTheory.klDiv`. -/
theorem phiDiv_phiKL {C : Type*} [MeasurableSpace C] (p q : Measure C)
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] : phiDiv phiKL p q = klDiv p q := by
  have hfn : phiKL = fun t ↦ t * Real.log t := funext phiKL_def
  rw [phiDiv_def, hfn]; exact fDiv_mul_log p q

/-- Exact bridge from `phiDiv phiTV` to `ENNReal.ofReal (tvDist p q)` when `p ≪ q`. -/
theorem phiDiv_phiTV_of_ac {C : Type*} [MeasurableSpace C] {p q : Measure C}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] (hpq : p ≪ q) :
    phiDiv phiTV p q = ENNReal.ofReal (tvDist p q) := by
  have hint : Integrable (fun c ↦ |1 - (p.rnDeriv q c).toReal|) q :=
    ((integrable_const (1 : ℝ)).sub Measure.integrable_toReal_rnDeriv).abs
  rw [phiDiv_def, fDiv_eq_lintegral_of_nonneg (convexOn_phiTV.subset (Ioi_subset_Ici le_rfl |>.trans
      (subset_univ _)) (convex_Ioi 0)) phiTV_one (fun _ _ ↦ phiTV_nonneg _)
      (continuous_phiTV.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hpq,
    tvDist_eq_integral_abs_rnDeriv_of_ac hpq,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact lintegral_congr fun _ ↦ by rw [phiTV_apply, abs_sub_comm]

/-- Exact bridge from `phiDivReal phiTV` to `tvDist p q` when `p ≪ q`. -/
theorem phiDivReal_phiTV_of_ac {C : Type*} [MeasurableSpace C] {p q : Measure C}
    [IsFiniteMeasure p] [IsFiniteMeasure q] (hpq : p ≪ q) : phiDivReal phiTV p q = tvDist p q := by
  have hfn : phiTV = fun u ↦ |u - 1| := funext phiTV_def
  rw [phiDivReal_def, hfn, tvDist_eq_integral_abs_rnDeriv_of_ac hpq]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only; rw [abs_sub_comm])

private lemma integrable_of_bounded_measurable {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] {h : C → ℝ} (hm : Measurable h) {m M : ℝ}
    (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) : Integrable h μ :=
  Integrable.of_mem_Icc m M hm.aemeasurable (ae_of_all _ fun c ↦ ⟨hle c, hge c⟩)

private lemma integrable_mul_of_bounded {C : Type*} [MeasurableSpace C] {p : Measure C}
    {r g : C → ℝ} (hr : Integrable r p) (hgm : Measurable g) {M : ℝ} (hg_bd : ∀ c, |g c| ≤ M) :
    Integrable (fun c ↦ r c * g c) p :=
  (hr.bdd_mul hgm.aestronglyMeasurable
    (ae_of_all _ fun c ↦ by simpa [Real.norm_eq_abs] using hg_bd c)).congr
    (ae_of_all _ fun c ↦ mul_comm _ _)

private lemma abs_le_max_of_Icc {C : Type*} {m M : ℝ} {g : C → ℝ} (hm : ∀ c, m ≤ g c)
    (hM : ∀ c, g c ≤ M) (c : C) : |g c| ≤ max |m| |M| :=
  abs_le.mpr ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le m, hm c]),
    le_trans (hM c) (le_trans (le_abs_self M) (le_max_right _ _))⟩

/-- Fundamental TV expectation bound in terms of explicit lower and upper bounds `m ≤ h c ≤ M`:
`|∫ c, h c ∂q - ∫ c, h c ∂p| ≤ (tvDist q p / 2) * (M - m)` for probability measures `p, q`. -/
theorem abs_integral_sub_le_half_tvDist_mul_bound {C : Type*} [MeasurableSpace C]
    {p q : Measure C} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {h : C → ℝ}
    (hm : Measurable h) {m M : ℝ} (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) :
    |∫ c, h c ∂q - ∫ c, h c ∂p| ≤ (tvDist q p / 2) * (M - m) := by
  let b : ℝ := (m + M) / 2
  let r : C → ℝ := fun c ↦ (q.rnDeriv p c).toReal
  let ν_s : Measure C := q.singularPart p
  have : IsFiniteMeasure ν_s := isFiniteMeasure_of_le q (Measure.singularPart_le q p)
  have hq_decomp : q = p.withDensity (q.rnDeriv p) + ν_s :=
    (Measure.rnDeriv_add_singularPart q p).symm
  have hp_sub_int : Integrable (fun c ↦ h c - b) p :=
    (integrable_of_bounded_measurable p hm hle hge).sub (integrable_const b)
  have hq_sub_int : Integrable (fun c ↦ h c - b) q :=
    (integrable_of_bounded_measurable q hm hle hge).sub (integrable_const b)
  have hwd_sub_int : Integrable (fun c ↦ h c - b) (p.withDensity (q.rnDeriv p)) :=
    hq_sub_int.mono_measure (Measure.withDensity_rnDeriv_le q p)
  have hs_sub_int : Integrable (fun c ↦ h c - b) ν_s :=
    hq_sub_int.mono_measure (Measure.singularPart_le q p)
  have hr_sub_int : Integrable (fun c ↦ r c * (h c - b)) p := by
    change Integrable (fun c ↦ (q.rnDeriv p c).toReal • (h c - b)) p
    rw [← integrable_withDensity_iff_integrable_smul' (E := ℝ)
      (Measure.measurable_rnDeriv q p) (Measure.rnDeriv_lt_top q p)]
    exact hwd_sub_int
  have h_diff : ∫ c, h c ∂q - ∫ c, h c ∂p =
      ∫ c, (r c - 1) * (h c - b) ∂p + ∫ c, (h c - b) ∂ν_s := by
    have hq1 : ∫ c, h c ∂q - b = ∫ c, (h c - b) ∂q := by
      rw [integral_sub (integrable_of_bounded_measurable q hm hle hge) (integrable_const b),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hp1 : ∫ c, h c ∂p - b = ∫ c, (h c - b) ∂p := by
      rw [integral_sub (integrable_of_bounded_measurable p hm hle hge) (integrable_const b),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hq2 : ∫ c, (h c - b) ∂q =
        ∫ c, r c * (h c - b) ∂p + ∫ c, (h c - b) ∂ν_s := by
      conv_lhs => rw [hq_decomp]
      rw [integral_add_measure hwd_sub_int hs_sub_int,
        integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv q p)
          (Measure.rnDeriv_lt_top q p)]
      simp only [smul_eq_mul, r]
    rw [show ∫ c, h c ∂q - ∫ c, h c ∂p = (∫ c, h c ∂q - b) - (∫ c, h c ∂p - b) by ring,
      hq1, hp1, hq2, add_sub_right_comm, ← integral_sub hr_sub_int hp_sub_int]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun c ↦ by dsimp only [r]; ring)
  have hhb_bd : ∀ c, |h c - b| ≤ (M - m) / 2 := fun c ↦ by
    dsimp only [b]; rw [abs_le]; refine ⟨?_, ?_⟩ <;> linarith [hle c, hge c]
  have h_p1 : |∫ c, (r c - 1) * (h c - b) ∂p| ≤ (∫ c, |1 - r c| ∂p) * ((M - m) / 2) := by
    have h1_int : Integrable (fun c ↦ |1 - r c| * ((M - m) / 2)) p :=
      ((integrable_const 1).sub Measure.integrable_toReal_rnDeriv).abs.mul_const _
    calc |∫ c, (r c - 1) * (h c - b) ∂p| ≤ ∫ c, |(r c - 1) * (h c - b)| ∂p :=
          abs_integral_le_integral_abs
      _ ≤ ∫ c, |1 - r c| * ((M - m) / 2) ∂p := by
          refine integral_mono ((hr_sub_int.sub hp_sub_int).congr
            (ae_of_all _ fun c ↦ by simp only [r, Pi.sub_apply]; ring)).abs h1_int fun c ↦ ?_
          rw [abs_mul, abs_sub_comm (r c) 1]
          exact mul_le_mul_of_nonneg_left (hhb_bd c) (abs_nonneg _)
      _ = (∫ c, |1 - r c| ∂p) * ((M - m) / 2) := integral_mul_const _ _
  have h_p2 : |∫ c, (h c - b) ∂ν_s| ≤ ν_s.real Set.univ * ((M - m) / 2) :=
    abs_integral_le_integral_abs.trans
      ((integral_mono hs_sub_int.abs (integrable_const _) hhb_bd).trans_eq
        (by rw [integral_const, smul_eq_mul]))
  rw [h_diff]
  calc |∫ c, (r c - 1) * (h c - b) ∂p + ∫ c, (h c - b) ∂ν_s|
      ≤ |∫ c, (r c - 1) * (h c - b) ∂p| + |∫ c, (h c - b) ∂ν_s| := abs_add_le _ _
    _ ≤ (∫ c, |1 - r c| ∂p + ν_s.real Set.univ) * ((M - m) / 2) := by linarith
    _ = tvDist q p * ((M - m) / 2) := by rw [← tvDist_eq_integral_abs_rnDeriv_add_singularPart]
    _ = (tvDist q p / 2) * (M - m) := by ring

/-- Fundamental TV expectation bound in terms of the global oscillation
`(⨆ c, h c) - (⨅ c, h c)`. -/
theorem abs_integral_sub_le_half_tvDist_mul_range {C : Type*} [MeasurableSpace C]
    {p q : Measure C} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {h : C → ℝ}
    (hm : Measurable h) (hbdd_below : BddBelow (Set.range h))
    (hbdd_above : BddAbove (Set.range h)) :
    |∫ c, h c ∂q - ∫ c, h c ∂p| ≤ (tvDist q p / 2) * ((⨆ c, h c) - (⨅ c, h c)) :=
  abs_integral_sub_le_half_tvDist_mul_bound hm (fun c ↦ ciInf_le hbdd_below c)
    (fun c ↦ le_ciSup hbdd_above c)

/-- Lower-bound form of the TV expectation bound:
`∫ c, h c ∂p - (tvDist q p / 2) * ((⨆ c, h c) - (⨅ c, h c)) ≤ ∫ c, h c ∂q`. -/
theorem integral_ge_integral_sub_half_tvDist_mul_range {C : Type*} [MeasurableSpace C]
    {p q : Measure C} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {h : C → ℝ}
    (hm : Measurable h) (hbdd_below : BddBelow (Set.range h))
    (hbdd_above : BddAbove (Set.range h)) :
    ∫ c, h c ∂p - (tvDist q p / 2) * ((⨆ c, h c) - (⨅ c, h c)) ≤ ∫ c, h c ∂q := by
  have h := abs_sub_le_iff.mp
    (abs_integral_sub_le_half_tvDist_mul_range (p := p) (q := q) hm hbdd_below hbdd_above)
  linarith [h.2]

end CanonicalGenerators

/-! ### 2. DRO ambiguity balls and DRBO objectives -/

section DROObjectives

/-- General DRO ambiguity ball `B_{ε, D}(p) = {q ∈ Δ(C) | D p q ≤ ENNReal.ofReal ε}`. -/
def droBall {C : Type*} [MeasurableSpace C] (D : Measure C → Measure C → ℝ≥0∞)
    (p : Measure C) (ε : ℝ) : Set (Measure C) :=
  {q | IsProbabilityMeasure q ∧ D p q ≤ ENNReal.ofReal ε}

theorem droBall_def {C : Type*} [MeasurableSpace C] (D : Measure C → Measure C → ℝ≥0∞)
    (p : Measure C) (ε : ℝ) :
    droBall D p ε = {q | IsProbabilityMeasure q ∧ D p q ≤ ENNReal.ofReal ε} := by rfl

@[simp] theorem mem_droBall_iff {C : Type*} [MeasurableSpace C]
    (D : Measure C → Measure C → ℝ≥0∞) (p q : Measure C) (ε : ℝ) :
    q ∈ droBall D p ε ↔ IsProbabilityMeasure q ∧ D p q ≤ ENNReal.ofReal ε := by rfl

/-- General worst-case upper expectation over `droBall D p ε`. -/
def droWorstCaseExpect {C : Type*} [MeasurableSpace C] (D : Measure C → Measure C → ℝ≥0∞)
    (p : Measure C) (ε : ℝ) (h : C → ℝ) : ℝ :=
  sSup ((fun q ↦ ∫ c, h c ∂q) '' droBall D p ε)

theorem droWorstCaseExpect_def {C : Type*} [MeasurableSpace C] (D : Measure C → Measure C → ℝ≥0∞)
    (p : Measure C) (ε : ℝ) (h : C → ℝ) :
    droWorstCaseExpect D p ε h = sSup ((fun q ↦ ∫ c, h c ∂q) '' droBall D p ε) := by rfl

/-- `φ`-divergence DRO ambiguity ball `B^φ_ε(p) = {q ∈ Δ(C) | phiDiv φ q p ≤ ENNReal.ofReal ε}`. -/
def phiDroBall {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ) :
    Set (Measure C) :=
  {q | IsProbabilityMeasure q ∧ phiDiv φ q p ≤ ENNReal.ofReal ε}

theorem phiDroBall_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ) :
    phiDroBall φ p ε = {q | IsProbabilityMeasure q ∧ phiDiv φ q p ≤ ENNReal.ofReal ε} := by rfl

@[simp] theorem mem_phiDroBall_iff {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p q : Measure C)
    (ε : ℝ) : q ∈ phiDroBall φ p ε ↔ IsProbabilityMeasure q ∧ phiDiv φ q p ≤ ENNReal.ofReal ε :=
  Iff.rfl

theorem self_mem_phiDroBall {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (p : Measure C) [IsProbabilityMeasure p] (ε : ℝ) : p ∈ phiDroBall φ p ε :=
  ⟨inferInstance, by rw [phiDiv_self h1 p]; exact bot_le⟩

/-- Signed-density `φ`-divergence ambiguity ball around `p`. -/
def signedPhiDroBall {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ) :
    Set (C → ℝ) :=
  {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1 ∧
    signedPhiDiv φ p r ≤ ε}

theorem signedPhiDroBall_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) : signedPhiDroBall φ p ε = {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧
      ∫ c, r c ∂p = 1 ∧ signedPhiDiv φ p r ≤ ε} := by rfl

@[simp] theorem mem_signedPhiDroBall_iff {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ)
    (p : Measure C) (ε : ℝ) (r : C → ℝ) : r ∈ signedPhiDroBall φ p ε ↔ Integrable r p ∧
      Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1 ∧ signedPhiDiv φ p r ≤ ε := by rfl

theorem one_mem_signedPhiDroBall {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (p : Measure C) [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) :
    (fun _ : C ↦ (1 : ℝ)) ∈ signedPhiDroBall φ p ε :=
  ⟨integrable_const 1, by simp [h1], by simp [probReal_univ],
    by simpa [signedPhiDiv_def, h1] using hε⟩

/-- Nonnegative-density `φ`-divergence ambiguity ball around `p`. -/
def nonnegPhiDroBall {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ) :
    Set (C → ℝ) :=
  {r | (∀ c, 0 ≤ r c) ∧ r ∈ signedPhiDroBall φ p ε}

theorem nonnegPhiDroBall_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) : nonnegPhiDroBall φ p ε = {r | (∀ c, 0 ≤ r c) ∧ r ∈ signedPhiDroBall φ p ε} := by rfl

@[simp] theorem mem_nonnegPhiDroBall_iff {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ)
    (p : Measure C) (ε : ℝ) (r : C → ℝ) :
    r ∈ nonnegPhiDroBall φ p ε ↔ (∀ c, 0 ≤ r c) ∧ r ∈ signedPhiDroBall φ p ε := by rfl

theorem one_mem_nonnegPhiDroBall {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (p : Measure C) [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 ≤ ε) :
    (fun _ : C ↦ (1 : ℝ)) ∈ nonnegPhiDroBall φ p ε :=
  ⟨fun _ ↦ zero_le_one, one_mem_signedPhiDroBall h1 p hε⟩

/-- Worst-case expected reward `inf_{q ∈ phiDroBall φ p ε} ∫ c, g c ∂q`. -/
def worstCasePhiExpect {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ)
    (g : C → ℝ) : ℝ :=
  sInf ((fun q ↦ ∫ c, g c ∂q) '' phiDroBall φ p ε)

theorem worstCasePhiExpect_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (g : C → ℝ) :
    worstCasePhiExpect φ p ε g = sInf ((fun q ↦ ∫ c, g c ∂q) '' phiDroBall φ p ε) := by rfl

/-- Worst-case expected reward over signed unit-mass densities `signedPhiDroBall φ p ε`. -/
def signedWorstCasePhiExpect {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (g : C → ℝ) : ℝ :=
  sInf ((fun r ↦ ∫ c, r c * g c ∂p) '' signedPhiDroBall φ p ε)

theorem signedWorstCasePhiExpect_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (g : C → ℝ) : signedWorstCasePhiExpect φ p ε g =
      sInf ((fun r ↦ ∫ c, r c * g c ∂p) '' signedPhiDroBall φ p ε) := by rfl

/-- Worst-case expected reward over nonnegative unit-mass densities `nonnegPhiDroBall φ p ε`. -/
def nonnegWorstCasePhiExpect {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (g : C → ℝ) : ℝ :=
  sInf ((fun r ↦ ∫ c, r c * g c ∂p) '' nonnegPhiDroBall φ p ε)

theorem nonnegWorstCasePhiExpect_def {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (g : C → ℝ) : nonnegWorstCasePhiExpect φ p ε g =
      sInf ((fun r ↦ ∫ c, r c * g c ∂p) '' nonnegPhiDroBall φ p ε) := by rfl

/-- Distributionally robust Bayesian optimization objective `⨆ x : X, worstCasePhiExpect ...`. -/
def drboObjective {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ)
    (f : X → C → ℝ) : ℝ := ⨆ x : X, worstCasePhiExpect φ p ε (f x)

theorem drboObjective_def {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (f : X → C → ℝ) :
    drboObjective φ p ε f = ⨆ x : X, worstCasePhiExpect φ p ε (f x) := by rfl

/-- Signed-density DRBO objective `⨆ x : X, signedWorstCasePhiExpect ...`. -/
def signedDrboObjective {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ)
    (f : X → C → ℝ) : ℝ := ⨆ x : X, signedWorstCasePhiExpect φ p ε (f x)

theorem signedDrboObjective_def {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (f : X → C → ℝ) :
    signedDrboObjective φ p ε f = ⨆ x : X, signedWorstCasePhiExpect φ p ε (f x) := by rfl

theorem worstCasePhiExpect_le_integral {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {p q : Measure C} {ε : ℝ} {g : C → ℝ} (hq : q ∈ phiDroBall φ p ε)
    (hbdd : BddBelow ((fun q' ↦ ∫ c, g c ∂q') '' phiDroBall φ p ε)) :
    worstCasePhiExpect φ p ε g ≤ ∫ c, g c ∂q := csInf_le hbdd ⟨q, hq, rfl⟩

private lemma measurable_piecewise_nonneg_of_Ioi_cvx {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) :
    Measurable (fun t : ℝ ↦ if 0 ≤ t then φ t else 0) := by
  have hcont_pos : ContinuousOn φ (Set.Ioi 0) := by simpa using hcvx.continuousOn_interior
  have hcont_nonneg : ContinuousOn φ (Set.Ici 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
    · change Tendsto φ (𝓝[Set.Ici 0] 0) (𝓝 (φ 0))
      rw [show 𝓝[Set.Ici 0] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 by rw [← Set.insert_Ioi, nhdsWithin_insert],
        tendsto_sup]
      exact ⟨tendsto_pure_nhds _ _, hcont0⟩
    · exact (hcont_pos.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt
  exact hcont_nonneg.measurable_piecewise continuousOn_const measurableSet_Ici

/-- Exact equivalence between `worstCasePhiExpect` over `phiDroBall` and `nonnegWorstCasePhiExpect`
over `nonnegPhiDroBall` for convex generators continuous at `0⁺` and `0 ≤ ε`. -/
theorem worstCasePhiExpect_eq_nonnegWorstCasePhiExpect {C : Type*} [MeasurableSpace C]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {ε : ℝ} (hε : 0 ≤ ε) {g : C → ℝ} (hgm : Measurable g)
    {m M : ℝ} (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    worstCasePhiExpect φ p ε g = nonnegWorstCasePhiExpect φ p ε g := by
  have hmem_p : p ∈ phiDroBall φ p ε := self_mem_phiDroBall h1 p ε
  have hmem_1 : (fun _ : C ↦ (1 : ℝ)) ∈ nonnegPhiDroBall φ p ε :=
    one_mem_nonnegPhiDroBall h1 p hε
  have hbdd_q : BddBelow ((fun q ↦ ∫ c, g c ∂q) '' phiDroBall φ p ε) := ⟨m, by
    rintro _ ⟨q, hq, rfl⟩; have : IsProbabilityMeasure q := hq.1
    calc m = ∫ _ : C, m ∂q := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ c, g c ∂q :=
          integral_mono (integrable_const m) (integrable_of_bounded_measurable q hgm hm hM) hm⟩
  have hbdd_r : BddBelow ((fun r ↦ ∫ c, r c * g c ∂p) '' nonnegPhiDroBall φ p ε) := ⟨m, by
    rintro _ ⟨r, hr, rfl⟩
    dsimp only
    calc m = ∫ c, r c * m ∂p := by rw [integral_mul_const, hr.2.2.2.1, one_mul]
      _ ≤ ∫ c, r c * g c ∂p := integral_mono (hr.2.1.mul_const m)
          (integrable_mul_of_bounded hr.2.1 hgm (abs_le_max_of_Icc hm hM))
          fun c ↦ mul_le_mul_of_nonneg_left (hm c) (hr.1 c)⟩
  obtain ⟨a, ha⟩ := convex_subgrad_at_one hcvx h1
  have hcont_g : Tendsto (fun t ↦ φ t - a * (t - 1)) (𝓝[>] 0) (𝓝 (φ 0 - a * (0 - 1))) :=
    hcont0.sub (ContinuousAt.continuousWithinAt (by fun_prop))
  have hshift_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t - a * (t - 1) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hp
    · exact ge_of_tendsto hcont_g
        (by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_nonneg.mpr (ha s hs))
    · exact sub_nonneg.mpr (ha t hp)
  have hφ_meas := measurable_piecewise_nonneg_of_Ioi_cvx hcvx hcont0
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, ⟨_, hmem_1, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    let r' : C → ℝ := fun c ↦ max (hr.2.1.aemeasurable.mk r c) 0
    have hr'_ae : r =ᵐ[p] r' := by
      filter_upwards [hr.2.1.aemeasurable.ae_eq_mk] with c hc
      dsimp only [r']; rw [← hc, max_eq_left (hr.1 c)]
    let d : C → ℝ≥0∞ := fun c ↦ ENNReal.ofReal (r' c)
    let q : Measure C := p.withDensity d
    have hd_meas : Measurable d :=
      ENNReal.measurable_ofReal.comp (hr.2.1.aemeasurable.measurable_mk.max measurable_const)
    have hq_prob : IsProbabilityMeasure q := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (hr.2.1.congr hr'_ae)
          (ae_of_all _ fun _ ↦ le_max_right _ _),
        ← integral_congr_ae hr'_ae, hr.2.2.2.1, ENNReal.ofReal_one]⟩
    have hq_ac : q ≪ p := withDensity_absolutelyContinuous p d
    have hrn_real_ae : (fun c ↦ (q.rnDeriv p c).toReal) =ᵐ[p] r := by
      filter_upwards [Measure.rnDeriv_withDensity p hd_meas, hr'_ae] with c hc1 hc2
      rw [hc1, hc2]; exact ENNReal.toReal_ofReal (le_max_right _ _)
    have hφ_rn_ae : (fun c ↦ φ (q.rnDeriv p c).toReal) =ᵐ[p] fun c ↦ φ (r c) :=
      hrn_real_ae.mono fun _ hc ↦ congrArg φ hc
    have hq_ball : q ∈ phiDroBall φ p ε := ⟨hq_prob, by
      rw [phiDiv_eq_ofReal_phiDivReal_of_convex hcvx h1 hcont0 hq_ac
        (hr.2.2.1.congr hφ_rn_ae.symm), phiDivReal_def,
        integral_congr_ae hφ_rn_ae, ← signedPhiDiv_def]
      exact ENNReal.ofReal_le_ofReal hr.2.2.2.2⟩
    have hint_eq : ∫ c, g c ∂q = ∫ c, r c * g c ∂p := by
      rw [integral_withDensity_eq_integral_toReal_smul hd_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae ?_
      filter_upwards [hr'_ae] with c hc
      dsimp only [d]; rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _), hc]
    dsimp only; rw [← hint_eq]; exact csInf_le hbdd_q ⟨q, hq_ball, rfl⟩
  · refine le_csInf ⟨_, ⟨_, hmem_p, rfl⟩⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    have : IsProbabilityMeasure q := hq.1
    have hq_ac : q ≪ p := by
      by_contra hnac
      have hle := hq.2; rw [phiDiv_of_not_ac φ hnac] at hle
      exact absurd hle (not_le_of_gt ENNReal.ofReal_lt_top)
    let r : C → ℝ := fun c ↦ (q.rnDeriv p c).toReal
    have hr_nn : ∀ c, 0 ≤ r c := fun _ ↦ ENNReal.toReal_nonneg
    have hr_int : Integrable r p := Measure.integrable_toReal_rnDeriv
    let g_s : ℝ → ℝ := fun t ↦ φ t - a * (t - 1)
    have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g_s := convexOn_sub_linear_Ioi hcvx a
    have hg_nn : ∀ t > 0, 0 ≤ g_s t := fun t ht ↦ sub_nonneg.mpr (ha t ht)
    have hlint_lt : ∫⁻ c, ENNReal.ofReal (g_s (r c)) ∂p < ⊤ := by
      have hf_eq : phiDiv φ q p = fDiv g_s q p := by
        rw [phiDiv_def, fDiv_eq_lintegral_of_subgrad hcvx h1 ha hq_ac,
          fDiv_eq_lintegral_of_subgrad hg_cvx (by simp [g_s, h1]) (a := 0)
            (fun t ht ↦ by simpa using hg_nn t ht) hq_ac]
        exact lintegral_congr fun _ ↦ by simp only [fDivShifted_def, g_s, zero_mul, sub_zero]
      rw [← fDiv_eq_lintegral_of_nonneg hg_cvx (by simp [g_s, h1]) hg_nn hcont_g hq_ac, ← hf_eq]
      exact hq.2.trans_lt ENNReal.ofReal_lt_top
    have hg_meas : Measurable (fun c ↦ g_s (r c)) := by
      have h1_m : Measurable (fun t : ℝ ↦ if 0 ≤ t then g_s t else 0) := by
        have hlin_m : Measurable (fun t : ℝ ↦ if 0 ≤ t then a * (t - 1) else 0) :=
          Measurable.ite measurableSet_Ici
            (continuous_const.mul (continuous_id.sub continuous_const)).measurable measurable_const
        rw [show (fun t : ℝ ↦ if 0 ≤ t then g_s t else 0) =
            (fun t : ℝ ↦ if 0 ≤ t then φ t else 0) -
              (fun t : ℝ ↦ if 0 ≤ t then a * (t - 1) else 0) by
          ext t; simp only [Pi.sub_apply]; split_ifs <;> simp [g_s]]
        exact hφ_meas.sub hlin_m
      have hce : (fun c ↦ if 0 ≤ r c then g_s (r c) else 0) = fun c ↦ g_s (r c) := by
        ext c; simp [hr_nn c]
      rw [← hce]; exact h1_m.comp (Measure.measurable_rnDeriv q p).ennreal_toReal
    have hg_int : Integrable (fun c ↦ g_s (r c)) p := ⟨hg_meas.aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun c ↦ ‖g_s (r c)‖ₑ) = fun c ↦ ENNReal.ofReal (g_s (r c)) from
        funext fun c ↦ Real.eNorm_of_nonneg (hshift_nn _ (hr_nn c))]
      exact hlint_lt⟩
    have hφ_int : Integrable (fun c ↦ φ (r c)) p :=
      (hg_int.add ((hr_int.sub (integrable_const 1)).const_mul a)).congr
        (ae_of_all _ fun c ↦ by simp only [g_s, Pi.add_apply, Pi.sub_apply]; ring)
    have hdiv_le : signedPhiDiv φ p r ≤ ε := (ENNReal.ofReal_le_ofReal_iff hε).mp (by
      rw [signedPhiDiv_def, ← phiDivReal_def,
        ← phiDiv_eq_ofReal_phiDivReal_of_convex hcvx h1 hcont0 hq_ac hφ_int]; exact hq.2)
    have hr_ball : r ∈ nonnegPhiDroBall φ p ε :=
      ⟨hr_nn, hr_int, hφ_int, by dsimp only [r]; rw [Measure.integral_toReal_rnDeriv hq_ac,
        probReal_univ], hdiv_le⟩
    dsimp only; rw [← integral_toReal_rnDeriv_mul hq_ac]; exact csInf_le hbdd_r ⟨r, hr_ball, rfl⟩

end DROObjectives

end Papers.arxiv_2203_02128

end
