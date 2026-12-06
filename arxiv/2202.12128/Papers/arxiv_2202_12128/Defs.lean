module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiona Sloothaak, Alp Akçay, Matthieu van
   der Heijden, Geert-Jan van Houtum, "After-sales services during an asset's lifetime:
   collaborative planning of system upgrades", arXiv:2202.12128 (v2),
   https://arxiv.org/abs/2202.12128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collaborative Planning of System Upgrades: Core Definitions and Regularity

This module formalizes the continuous-time upgrade planning framework over a finite asset lifetime
`H` under standard Lean axioms, establishing the standing cost assumptions, cycle cost
regularity, overhaul schedules, upgrade policies, and S-shaped cost structure.

## Main declarations

* `UpgradeCostAssumptions`, `FunctionalityGapAssumptions`, `FailureCostAssumptions`,
  `CostAssumptions`: standing assumptions on `c₀`, salvage value `v`, functionality gap penalty
  `c_f`, failure rate `h`, and expected minimal-repair cost `k`.
* `aggregatedRepairCost`, `failureCostAssumptions_aggregatedRepairCost`: multi-component repair
  cost aggregation over critical components.
* `cycleCost`: single-cycle cost `-v(T) + ∫₀ᵀ c_f(t) dt + ∫₀ᵀ k(t) h(t) dt`, together with its
  monotonicity, continuity, convexity of the integral term, convexity under concave salvage value,
  and derivative formula.
* `OverhaulSchedule`, `OverhaulSchedule.overhaulMoment`, `OverhaulSchedule.subHorizon`,
  `OverhaulSchedule.tail`: planned asset overhaul intervals and sub-horizon decompositions.
* `UpgradePolicy`, `UpgradePolicy.upgradeTime`, `UpgradePolicy.noUpgrade`,
  `UpgradePolicy.equidistant`, `UpgradePolicy.sShapedTail`, `UpgradePolicy.concat`,
  `UpgradePolicy.eraseCycle`: system upgrade policies and structural constructors.
* `IsSShapedWithInflection`: S-shaped cycle cost specification with inflection point satisfying the
  strict tangent inequality to the right.

## Source correspondence

* Section 3, Assumption 3.1: `UpgradeCostAssumptions`.
* Section 3, Assumption 3.2: `FunctionalityGapAssumptions`.
* Section 3, Assumption 3.3: `FailureCostAssumptions`,
  `CostAssumptions`.
* Section 3, Remark 3.4 (eq. 3.1): `aggregatedRepairCost`,
  `failureCostAssumptions_aggregatedRepairCost`.
* Section 3, eq. 3.2 and Section 4 (`UpgradePolicy.tex:364–368`): `cycleCost`,
  `cycleCost_monotoneOn`, `cycleCost_continuousOn`, `convexOn_cycleIntegral`,
  `cycleCost_convexOn_of_salvage_concave`, `hasDerivAt_cycleCost`, `deriv_cycleCost`.
* Section 3, eqs. 3.3–3.5, Section 4.3 eq. 4.10, and
  Appendix A: `OverhaulSchedule`, `UpgradePolicy`,
  `IsSShapedWithInflection`.
-/

public section

namespace Papers.arxiv_2202_12128

/-! ### Standing Cost Assumptions and Multi-Component Aggregation -/

/-- Standing assumptions on `c₀` and salvage value `v`. -/
structure UpgradeCostAssumptions (c₀ : ℝ) (v : ℝ → ℝ) : Prop where
  c₀_pos : 0 < c₀
  salvage_zero_lt : v 0 < c₀
  salvage_antitone : AntitoneOn v (Set.Ici 0)
  salvage_differentiable : DifferentiableOn ℝ v (Set.Ici 0)

namespace UpgradeCostAssumptions

/-- Net cost `c₀ - v(0)` of an instantaneous upgrade is strictly positive. -/
theorem c₀_sub_salvage_zero_pos {c₀ : ℝ} {v : ℝ → ℝ} (h : UpgradeCostAssumptions c₀ v) :
    0 < c₀ - v 0 := sub_pos.mpr h.salvage_zero_lt

/-- The salvage value function is continuous on `[0, ∞)`. -/
theorem salvage_continuousOn {c₀ : ℝ} {v : ℝ → ℝ} (h : UpgradeCostAssumptions c₀ v) :
    ContinuousOn v (Set.Ici 0) := h.salvage_differentiable.continuousOn

/-- For all `t ≥ 0`, `v(t) ≤ v(0)`. -/
theorem salvage_le_zero_val {c₀ : ℝ} {v : ℝ → ℝ} (h : UpgradeCostAssumptions c₀ v) {t : ℝ}
    (ht : 0 ≤ t) : v t ≤ v 0 := h.salvage_antitone Set.self_mem_Ici ht ht

/-- At any strictly positive age `t > 0`, `v` is differentiable at `t`. -/
theorem salvage_differentiableAt {c₀ : ℝ} {v : ℝ → ℝ} (h : UpgradeCostAssumptions c₀ v) {t : ℝ}
    (ht : 0 < t) : DifferentiableAt ℝ v t :=
  (h.salvage_differentiable t (Set.mem_Ici.mpr ht.le)).differentiableAt (Ici_mem_nhds ht)

end UpgradeCostAssumptions

/-- Standing assumptions on the functionality gap penalty function `c_f`. -/
structure FunctionalityGapAssumptions (c_f : ℝ → ℝ) : Prop where
  gap_zero : c_f 0 = 0
  gap_monotone : MonotoneOn c_f (Set.Ici 0)

namespace FunctionalityGapAssumptions

/-- The functionality gap penalty `c_f(t)` is non-negative for all `t ≥ 0`. -/
theorem gap_nonneg {c_f : ℝ → ℝ} (h : FunctionalityGapAssumptions c_f) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ c_f t := by
  rw [← h.gap_zero]; exact h.gap_monotone Set.self_mem_Ici ht ht

end FunctionalityGapAssumptions

/-- Standing assumptions on the failure rate `h` and expected minimal-repair cost `k`. -/
structure FailureCostAssumptions (h k : ℝ → ℝ) : Prop where
  rate_nonneg : ∀ t ≥ 0, 0 ≤ h t
  repair_nonneg : ∀ t ≥ 0, 0 ≤ k t
  rate_monotone : MonotoneOn h (Set.Ici 0)
  repair_monotone : MonotoneOn k (Set.Ici 0)

namespace FailureCostAssumptions

/-- Instantaneous expected failure repair cost rate `k(t) h(t)` is non-negative for `t ≥ 0`. -/
theorem expectedFailureRateCost_nonneg {h k : ℝ → ℝ} (hf : FailureCostAssumptions h k) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ k t * h t := mul_nonneg (hf.repair_nonneg t ht) (hf.rate_nonneg t ht)

/-- Instantaneous expected failure repair cost rate `t ↦ k(t) h(t)` is monotone on `[0, ∞)`. -/
theorem expectedFailureRateCost_monotoneOn {h k : ℝ → ℝ} (hf : FailureCostAssumptions h k) :
    MonotoneOn (fun t ↦ k t * h t) (Set.Ici 0) := fun a ha b hb hab ↦
  mul_le_mul (hf.repair_monotone ha hb hab) (hf.rate_monotone ha hb hab)
    (hf.rate_nonneg a ha) (hf.repair_nonneg b hb)

end FailureCostAssumptions

/-- Combined standing cost assumptions on `c₀`, `v`, `c_f`, `h`, and `k`. -/
structure CostAssumptions (c₀ : ℝ) (v c_f h k : ℝ → ℝ) : Prop extends
  UpgradeCostAssumptions c₀ v, FunctionalityGapAssumptions c_f, FailureCostAssumptions h k

/-- Multi-component expected repair cost `k(t) = ∑ᵢ kᵢ(t) pᵢ` over `I` critical components. -/
@[expose] def aggregatedRepairCost {I : ℕ} (kComp : Fin I → ℝ → ℝ) (p : Fin I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, kComp i t * p i

@[simp]
theorem aggregatedRepairCost_apply {I : ℕ} (kComp : Fin I → ℝ → ℝ) (p : Fin I → ℝ) (t : ℝ) :
    aggregatedRepairCost kComp p t = ∑ i, kComp i t * p i := rfl

/-- Component-wise non-negative, monotone repair costs weighted by `pᵢ ≥ 0` yield
`FailureCostAssumptions`. -/
theorem failureCostAssumptions_aggregatedRepairCost {I : ℕ} {h : ℝ → ℝ}
    {kComp : Fin I → ℝ → ℝ} {p : Fin I → ℝ}
    (hh_nonneg : ∀ t ≥ 0, 0 ≤ h t) (hh_mono : MonotoneOn h (Set.Ici 0))
    (hk_nonneg : ∀ i, ∀ t ≥ 0, 0 ≤ kComp i t) (hk_mono : ∀ i, MonotoneOn (kComp i) (Set.Ici 0))
    (hp_nonneg : ∀ i, 0 ≤ p i) :
    FailureCostAssumptions h (aggregatedRepairCost kComp p) where
  rate_nonneg := hh_nonneg
  repair_nonneg t ht := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk_nonneg i t ht) (hp_nonneg i)
  rate_monotone := hh_mono
  repair_monotone _ ha _ hb hab := Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (hk_mono i ha hb hab) (hp_nonneg i)

/-! ### Cycle Cost Function and Analytic Regularity -/

/-- Cycle cost `C(T) = -v(T) + ∫₀ᵀ c_f(t) dt + ∫₀ᵀ k(t) h(t) dt` for a cycle of length `T`. -/
@[expose] noncomputable def cycleCost (v c_f h k : ℝ → ℝ) (T : ℝ) : ℝ :=
  -v T + (∫ t in (0 : ℝ)..T, c_f t) + (∫ t in (0 : ℝ)..T, k t * h t)

theorem cycleCost_def (v c_f h k : ℝ → ℝ) (T : ℝ) :
    cycleCost v c_f h k T = -v T + (∫ t in (0 : ℝ)..T, c_f t) + (∫ t in (0 : ℝ)..T, k t * h t) :=
  rfl

@[simp]
theorem cycleCost_zero (v c_f h k : ℝ → ℝ) : cycleCost v c_f h k 0 = -v 0 := by simp [cycleCost]

private lemma intervalIntegrable_of_monotoneOn_Ici {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : IntervalIntegrable f MeasureTheory.volume a b := by
  refine (hf.mono ?_).intervalIntegrable
  intro x hx
  simp only [Set.mem_uIcc] at hx
  rcases hx with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact Set.mem_Ici.mpr (by linarith)

/-- Under `FunctionalityGapAssumptions`, `c_f` is interval-integrable on `a..b` for `a, b ≥ 0`. -/
theorem FunctionalityGapAssumptions.intervalIntegrable {c_f : ℝ → ℝ}
    (hcf : FunctionalityGapAssumptions c_f) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable c_f MeasureTheory.volume a b :=
  intervalIntegrable_of_monotoneOn_Ici hcf.gap_monotone ha hb

/-- Under `FailureCostAssumptions`, `t ↦ k(t) h(t)` is interval-integrable on `a..b` for
`a, b ≥ 0`. -/
theorem FailureCostAssumptions.intervalIntegrable {h k : ℝ → ℝ}
    (hfk : FailureCostAssumptions h k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun t ↦ k t * h t) MeasureTheory.volume a b :=
  intervalIntegrable_of_monotoneOn_Ici hfk.expectedFailureRateCost_monotoneOn ha hb

private lemma monotoneOn_integral_of_nonneg_monotoneOn {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ≥ 0, 0 ≤ f t) (hf_mono : MonotoneOn f (Set.Ici 0)) :
    MonotoneOn (fun T ↦ ∫ t in (0 : ℝ)..T, f t) (Set.Ici 0) := by
  intro a ha b hb hab
  have h1 := intervalIntegrable_of_monotoneOn_Ici hf_mono le_rfl ha
  have h2 := intervalIntegrable_of_monotoneOn_Ici hf_mono ha hb
  dsimp only
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hpos : 0 ≤ ∫ t in a..b, f t :=
    intervalIntegral.integral_nonneg hab fun u hu ↦ hf_nonneg u (le_trans ha hu.1)
  linarith

private lemma continuousOn_integral_of_monotoneOn_Ici {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici 0)) :
    ContinuousOn (fun T ↦ ∫ t in (0 : ℝ)..T, f t) (Set.Ici 0) := by
  intro x hx
  have hx0 : 0 ≤ x := hx
  have hint : IntervalIntegrable f MeasureTheory.volume 0 (x + 1) :=
    intervalIntegrable_of_monotoneOn_Ici hf_mono le_rfl (by linarith)
  have hcont : ContinuousOn (fun T ↦ ∫ t in (0 : ℝ)..T, f t) (Set.uIcc 0 (x + 1)) :=
    intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  rw [Set.uIcc_of_le (by linarith : (0 : ℝ) ≤ x + 1)] at hcont
  have hnhds : Set.Icc (0 : ℝ) (x + 1) ∈ nhdsWithin x (Set.Ici 0) :=
    mem_nhdsWithin.mpr ⟨Set.Iio (x + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith),
      fun _ hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩
  exact (hcont x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma convexOn_integral_of_monotoneOn_Ici {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici 0)) :
    ConvexOn ℝ (Set.Ici 0) (fun T ↦ ∫ t in (0 : ℝ)..T, f t) := by
  refine convexOn_of_slope_mono_adjacent (convex_Ici 0) ?_
  intro x y z hx hz hxy hyz
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := le_trans hx0 hxy.le
  have hz0 : 0 ≤ z := hz
  have h0x := intervalIntegrable_of_monotoneOn_Ici hf_mono le_rfl hx0
  have hxy_int := intervalIntegrable_of_monotoneOn_Ici hf_mono hx0 hy0
  have h0y := intervalIntegrable_of_monotoneOn_Ici hf_mono le_rfl hy0
  have hyz_int := intervalIntegrable_of_monotoneOn_Ici hf_mono hy0 hz0
  have hdiff1 : (∫ t in (0 : ℝ)..y, f t) - (∫ t in (0 : ℝ)..x, f t) = ∫ t in x..y, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0x hxy_int]; ring
  have hdiff2 : (∫ t in (0 : ℝ)..z, f t) - (∫ t in (0 : ℝ)..y, f t) = ∫ t in y..z, f t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0y hyz_int]; ring
  rw [hdiff1, hdiff2]
  have hle1 : (∫ t in x..y, f t) ≤ (y - x) * f y := by
    calc (∫ t in x..y, f t)
        ≤ ∫ _ in x..y, f y :=
          intervalIntegral.integral_mono_on hxy.le hxy_int intervalIntegrable_const
            fun t ht ↦ hf_mono (le_trans hx0 ht.1) hy0 ht.2
      _ = (y - x) * f y := by simp [intervalIntegral.integral_const, smul_eq_mul]
  have hle2 : (z - y) * f y ≤ ∫ t in y..z, f t := by
    calc (z - y) * f y
        = ∫ _ in y..z, f y := by simp [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ t in y..z, f t :=
          intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const hyz_int
            fun t ht ↦ hf_mono hy0 (le_trans hy0 ht.1) ht.1
  exact le_trans ((div_le_iff₀ (sub_pos.mpr hxy)).mpr (by linarith))
    ((le_div_iff₀ (sub_pos.mpr hyz)).mpr (by linarith))

/-- Non-negativity of the cumulative gap and failure integral on `[0, ∞)`. -/
theorem cycleIntegral_nonneg {c_f h k : ℝ → ℝ} (hcf : FunctionalityGapAssumptions c_f)
    (hfk : FailureCostAssumptions h k) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ (∫ t in (0 : ℝ)..T, c_f t) + (∫ t in (0 : ℝ)..T, k t * h t) := by
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..T, c_f t :=
    intervalIntegral.integral_nonneg hT fun u hu ↦ hcf.gap_nonneg hu.1
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..T, k t * h t :=
    intervalIntegral.integral_nonneg hT fun u hu ↦ hfk.expectedFailureRateCost_nonneg hu.1
  linarith

/-- Monotonicity of the cumulative gap and failure integral on `[0, ∞)`. -/
theorem monotoneOn_cycleIntegral {c_f h k : ℝ → ℝ} (hcf : FunctionalityGapAssumptions c_f)
    (hfk : FailureCostAssumptions h k) :
    MonotoneOn (fun T ↦ (∫ t in (0 : ℝ)..T, c_f t) + (∫ t in (0 : ℝ)..T, k t * h t))
      (Set.Ici 0) :=
  (monotoneOn_integral_of_nonneg_monotoneOn (fun _ ht ↦ hcf.gap_nonneg ht) hcf.gap_monotone).add
    (monotoneOn_integral_of_nonneg_monotoneOn (fun _ ht ↦ hfk.expectedFailureRateCost_nonneg ht)
      hfk.expectedFailureRateCost_monotoneOn)

/-- Continuity of the cumulative gap and failure integral on `[0, ∞)`. -/
theorem continuousOn_cycleIntegral {c_f h k : ℝ → ℝ} (hcf : FunctionalityGapAssumptions c_f)
    (hfk : FailureCostAssumptions h k) :
    ContinuousOn (fun T ↦ (∫ t in (0 : ℝ)..T, c_f t) + (∫ t in (0 : ℝ)..T, k t * h t))
      (Set.Ici 0) :=
  (continuousOn_integral_of_monotoneOn_Ici hcf.gap_monotone).add
    (continuousOn_integral_of_monotoneOn_Ici hfk.expectedFailureRateCost_monotoneOn)

/-- Convexity of the cumulative gap and failure integral on `[0, ∞)`. -/
theorem convexOn_cycleIntegral {c_f h k : ℝ → ℝ} (hcf : FunctionalityGapAssumptions c_f)
    (hfk : FailureCostAssumptions h k) :
    ConvexOn ℝ (Set.Ici 0)
      (fun T ↦ (∫ t in (0 : ℝ)..T, c_f t) + (∫ t in (0 : ℝ)..T, k t * h t)) :=
  (convexOn_integral_of_monotoneOn_Ici hcf.gap_monotone).add
    (convexOn_integral_of_monotoneOn_Ici hfk.expectedFailureRateCost_monotoneOn)

/-- Under the standing cost assumptions, `cycleCost` is non-decreasing on `[0, ∞)`. -/
theorem cycleCost_monotoneOn {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) :
    MonotoneOn (cycleCost v c_f h k) (Set.Ici 0) := by
  intro a ha b hb hab
  have hv : -v a ≤ -v b := neg_le_neg (hc.salvage_antitone ha hb hab)
  have hint := monotoneOn_cycleIntegral hc.toFunctionalityGapAssumptions hc.toFailureCostAssumptions
    ha hb hab
  dsimp only [cycleCost] at *; linarith

/-- Under the standing cost assumptions, `cycleCost` is continuous on `[0, ∞)`. -/
theorem cycleCost_continuousOn {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) :
    ContinuousOn (cycleCost v c_f h k) (Set.Ici 0) := by
  have h1 : ContinuousOn (fun T ↦ -v T) (Set.Ici 0) := hc.salvage_continuousOn.neg
  have h2 := continuousOn_cycleIntegral hc.toFunctionalityGapAssumptions hc.toFailureCostAssumptions
  have hsum := h1.add h2
  convert hsum using 1; ext T; simp [cycleCost, add_assoc]

/-- For every non-negative cycle length `T ≥ 0`, `-v(0) ≤ C(T)`. -/
theorem neg_salvage_zero_le_cycleCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {T : ℝ} (hT : 0 ≤ T) :
    -v 0 ≤ cycleCost v c_f h k T := by
  rw [← cycleCost_zero v c_f h k]; exact cycleCost_monotoneOn hc Set.self_mem_Ici hT hT

/-- For every non-negative cycle length `T ≥ 0`, `0 ≤ C(T) + v(0)`. -/
theorem salvage_zero_add_cycleCost_nonneg {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ cycleCost v c_f h k T + v 0 := by linarith [neg_salvage_zero_le_cycleCost hc hT]

/-- When `v` is concave on `[0, H]`, `cycleCost` is convex on `[0, H]`. -/
theorem cycleCost_convexOn_of_salvage_concave {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hv : ConcaveOn ℝ (Set.Icc 0 H) v) :
    ConvexOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k) := by
  have h1 : ConvexOn ℝ (Set.Icc 0 H) (fun T ↦ -v T) := hv.neg
  have h2 : ConvexOn ℝ (Set.Icc 0 H)
      (fun T ↦ (∫ t in (0 : ℝ)..T, c_f t) + (∫ t in (0 : ℝ)..T, k t * h t)) :=
    (convexOn_cycleIntegral hc.toFunctionalityGapAssumptions hc.toFailureCostAssumptions).subset
      Set.Icc_subset_Ici_self (convex_Icc 0 H)
  have hsum := h1.add h2
  convert hsum using 1; ext T; simp [cycleCost, add_assoc]

private lemma stronglyMeasurableAtFilter_of_monotoneOn_Ici {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ici 0)) {T : ℝ} (hT : 0 < T) :
    StronglyMeasurableAtFilter f (nhds T) MeasureTheory.volume := by
  have hint : IntervalIntegrable f MeasureTheory.volume 0 (T + 1) :=
    intervalIntegrable_of_monotoneOn_Ici hf_mono le_rfl (by linarith)
  have hmeas : MeasureTheory.AEStronglyMeasurable f
      (MeasureTheory.volume.restrict (Set.Ioc 0 (T + 1))) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith : (0 : ℝ) ≤ T + 1)).mp hint).aestronglyMeasurable
  exact ⟨Set.Ioc 0 (T + 1), Ioc_mem_nhds hT (by linarith), hmeas⟩

/-- Derivative of `cycleCost` at `T > 0` when `c_f`, `h`, and `k` are continuous at `T`:
`C'(T) = -v'(T) + c_f(T) + k(T) h(T)`. -/
theorem hasDerivAt_cycleCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {T : ℝ} (hT : 0 < T)
    (hcf_cont : ContinuousAt c_f T) (hh_cont : ContinuousAt h T) (hk_cont : ContinuousAt k T) :
    HasDerivAt (cycleCost v c_f h k) (-deriv v T + c_f T + k T * h T) T := by
  have hv : HasDerivAt (fun t ↦ -v t) (-deriv v T) T :=
    (hc.salvage_differentiableAt hT).hasDerivAt.neg
  have hcf_deriv : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, c_f t) (c_f T) T :=
    intervalIntegral.integral_hasDerivAt_right
      (hc.toFunctionalityGapAssumptions.intervalIntegrable le_rfl hT.le)
      (stronglyMeasurableAtFilter_of_monotoneOn_Ici hc.gap_monotone hT) hcf_cont
  have hfk_deriv : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, k t * h t) (k T * h T) T :=
    intervalIntegral.integral_hasDerivAt_right
      (hc.toFailureCostAssumptions.intervalIntegrable le_rfl hT.le)
      (stronglyMeasurableAtFilter_of_monotoneOn_Ici hc.expectedFailureRateCost_monotoneOn hT)
      (hk_cont.mul hh_cont)
  exact (hv.add hcf_deriv).add hfk_deriv

/-- Formula `deriv C(T) = -deriv v(T) + c_f(T) + k(T) h(T)` at `T > 0`. -/
theorem deriv_cycleCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {T : ℝ} (hT : 0 < T)
    (hcf_cont : ContinuousAt c_f T) (hh_cont : ContinuousAt h T) (hk_cont : ContinuousAt k T) :
    deriv (cycleCost v c_f h k) T = -deriv v T + c_f T + k T * h T :=
  (hasDerivAt_cycleCost hc hT hcf_cont hh_cont hk_cont).deriv

/-! ### Overhaul Schedules and Sub-Horizon Structure -/

/-- Planned overhaul schedule over `H`: `m` overhauls partition `[0, H]` into `m + 1` strictly
positive durations `M₀, …, Mₘ` summing to `H`. -/
@[ext]
structure OverhaulSchedule (H : ℝ) where
  /-- Number of planned overhauls during the asset's lifetime. -/
  m : ℕ
  /-- Consecutive inter-overhaul durations `M₀, …, Mₘ`. -/
  M : Fin (m + 1) → ℝ
  /-- Every inter-overhaul duration is strictly positive. -/
  pos : ∀ i, 0 < M i
  /-- Inter-overhaul durations sum to the asset lifetime `H`. -/
  sum_eq : ∑ i, M i = H

namespace OverhaulSchedule

/-- Existence of an overhaul schedule over `H` implies `0 < H`. -/
theorem horizon_pos {H : ℝ} (sched : OverhaulSchedule H) : 0 < H := by
  rw [← sched.sum_eq]; exact Finset.sum_pos (fun i _ ↦ sched.pos i) Finset.univ_nonempty

/-- Trivial overhaul schedule over `H > 0` with zero planned overhauls (`m = 0`). -/
@[expose] def noOverhauls {H : ℝ} (hH : 0 < H) : OverhaulSchedule H where
  m := 0
  M := ![H]
  pos i := by fin_cases i; simpa using hH
  sum_eq := by simp

@[simp]
theorem noOverhauls_m {H : ℝ} (hH : 0 < H) : (noOverhauls hH).m = 0 := rfl

@[simp]
theorem noOverhauls_M {H : ℝ} (hH : 0 < H) (i : Fin ((noOverhauls hH).m + 1)) :
    (noOverhauls hH).M i = H := by
  change (![H] : Fin 1 → ℝ) i = H; fin_cases i; rfl

/-- Equidistant overhaul schedule over `H > 0` with `m` overhauls spaced by `H / (m + 1)`. -/
@[expose] noncomputable def equidistant {H : ℝ} (hH : 0 < H) (m : ℕ) : OverhaulSchedule H where
  m := m
  M _ := H / ((m : ℝ) + 1)
  pos _ := div_pos hH (by positivity)
  sum_eq := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    exact mul_div_cancel₀ H (by positivity)

@[simp]
theorem equidistant_m {H : ℝ} (hH : 0 < H) (m : ℕ) : (equidistant hH m).m = m := rfl

@[simp]
theorem equidistant_M {H : ℝ} (hH : 0 < H) (m : ℕ) (i : Fin ((equidistant hH m).m + 1)) :
    (equidistant hH m).M i = H / ((m : ℝ) + 1) := rfl

/-- Cumulative time `∑_{i ≤ j} Mᵢ` of the `j`-th planned overhaul (0-indexed `j : Fin sched.m`). -/
@[expose] def overhaulMoment {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (sched.m + 1) ↦ i.1 ≤ j.1), sched.M i

theorem overhaulMoment_def {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m) :
    sched.overhaulMoment j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (sched.m + 1) ↦ i.1 ≤ j.1), sched.M i := rfl

/-- Every planned overhaul moment is strictly positive. -/
theorem overhaulMoment_pos {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m) :
    0 < sched.overhaulMoment j := by
  refine Finset.sum_pos (fun i _ ↦ sched.pos i) ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩; simp

/-- Every planned overhaul moment lies strictly before the asset horizon `H`. -/
theorem overhaulMoment_lt_horizon {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m) :
    sched.overhaulMoment j < H := by
  have hsum : sched.overhaulMoment j < ∑ i : Fin (sched.m + 1), sched.M i := by
    rw [overhaulMoment_def]
    refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _)
      (Finset.mem_univ (Fin.last sched.m)) ?_ (sched.pos _) (fun i _ _ ↦ (sched.pos i).le)
    simp [Nat.not_le.mpr j.2]
  exact hsum.trans_eq sched.sum_eq

/-- Planned overhaul moments are strictly increasing with index `j`. -/
theorem overhaulMoment_strictMono {H : ℝ} (sched : OverhaulSchedule H) :
    StrictMono sched.overhaulMoment := by
  intro j₁ j₂ hj
  rw [overhaulMoment_def, overhaulMoment_def]
  have hj' : j₁.1 < j₂.1 := hj
  refine Finset.sum_lt_sum_of_subset
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_trans hi hj'.le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.castSucc j₂), by simp⟩)
    (by simp [Fin.val_castSucc, Nat.not_le.mpr hj'])
    (sched.pos _)
    (fun i _ _ ↦ (sched.pos i).le)

/-- Planned overhaul moments are injective. -/
theorem overhaulMoment_injective {H : ℝ} (sched : OverhaulSchedule H) :
    Function.Injective sched.overhaulMoment := sched.overhaulMoment_strictMono.injective

/-- Sub-horizon length `∑_{l ≤ i ≤ j} Mᵢ` between 0-indexed interval indices `l` and `j`. -/
@[expose] def subHorizon {H : ℝ} (sched : OverhaulSchedule H) (l j : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (sched.m + 1) ↦ l ≤ i.1 ∧ i.1 ≤ j), sched.M i

theorem subHorizon_def {H : ℝ} (sched : OverhaulSchedule H) (l j : ℕ) :
    sched.subHorizon l j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (sched.m + 1) ↦ l ≤ i.1 ∧ i.1 ≤ j), sched.M i :=
  rfl

/-- Every valid sub-horizon `subHorizon l j` with `l ≤ j ≤ m` is strictly positive. -/
theorem subHorizon_pos {H : ℝ} (sched : OverhaulSchedule H) {l j : ℕ} (hlj : l ≤ j)
    (hjm : j ≤ sched.m) : 0 < sched.subHorizon l j := by
  refine Finset.sum_pos (fun i _ ↦ sched.pos i) ⟨⟨l, by omega⟩, ?_⟩; simp [hlj]

/-- Every sub-horizon sum is non-negative. -/
theorem subHorizon_nonneg {H : ℝ} (sched : OverhaulSchedule H) (l j : ℕ) :
    0 ≤ sched.subHorizon l j := Finset.sum_nonneg fun i _ ↦ (sched.pos i).le

@[simp]
theorem subHorizon_self {H : ℝ} (sched : OverhaulSchedule H) (i : Fin (sched.m + 1)) :
    sched.subHorizon i.1 i.1 = sched.M i := by
  have hflt :
      Finset.univ.filter (fun k : Fin (sched.m + 1) ↦ i.1 ≤ k.1 ∧ k.1 ≤ i.1) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [subHorizon_def, hflt, Finset.sum_singleton]

/-- Full sub-horizon `subHorizon 0 m` equals the total asset lifetime `H`. -/
@[simp]
theorem subHorizon_zero_m {H : ℝ} (sched : OverhaulSchedule H) :
    sched.subHorizon 0 sched.m = H := by
  have hflt : Finset.univ.filter (fun i : Fin (sched.m + 1) ↦ 0 ≤ i.1 ∧ i.1 ≤ sched.m) =
      Finset.univ := by ext i; simp [Nat.le_of_lt_succ i.2]
  rw [subHorizon_def, hflt, sched.sum_eq]

/-- Prefix sub-horizon `subHorizon 0 j` coincides with `overhaulMoment j`. -/
theorem overhaulMoment_eq_subHorizon {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m) :
    sched.overhaulMoment j = sched.subHorizon 0 j.1 := by
  simp [overhaulMoment_def, subHorizon_def]

/-- Additive splitting of adjacent sub-horizons: `[l, j]` followed by `[j + 1, k]`. -/
theorem subHorizon_add_subHorizon {H : ℝ} (sched : OverhaulSchedule H) {l j k : ℕ}
    (hlj : l ≤ j) (hjk : j ≤ k) :
    sched.subHorizon l j + sched.subHorizon (j + 1) k = sched.subHorizon l k := by
  rw [subHorizon_def, subHorizon_def, subHorizon_def, ← Finset.sum_union]
  · congr 1
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega

/-- Prefix-suffix splitting at overhaul `j`: `overhaulMoment j + subHorizon (j + 1) m = H`. -/
theorem overhaulMoment_add_subHorizon {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m) :
    sched.overhaulMoment j + sched.subHorizon (j.1 + 1) sched.m = H := by
  rw [overhaulMoment_eq_subHorizon,
    subHorizon_add_subHorizon sched (Nat.zero_le _) (Nat.le_of_lt j.2), subHorizon_zero_m]

/-- Tail overhaul schedule on `(Oⱼ, H]` of length `subHorizon (j + 1) m`. -/
@[expose] def tail {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m) :
    OverhaulSchedule (sched.subHorizon (j.1 + 1) sched.m) where
  m := sched.m - 1 - j.1
  M k := sched.M ⟨j.1 + 1 + k.1, by omega⟩
  pos k := sched.pos _
  sum_eq := by
    rw [subHorizon_def]; symm
    refine Finset.sum_bij (fun (i : Fin (sched.m + 1)) hi ↦
        (⟨i.1 - (j.1 + 1), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ :
          Fin (sched.m - 1 - j.1 + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        rw [Fin.ext_iff] at h ⊢; dsimp at h; omega)
      (fun b _ ↦ ⟨⟨j.1 + 1 + b.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by ext; dsimp; omega⟩)
      (fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        congr 1; ext; dsimp; omega)

@[simp]
theorem tail_m {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m) :
    (sched.tail j).m = sched.m - 1 - j.1 := rfl

@[simp]
theorem tail_M {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m)
    (k : Fin ((sched.tail j).m + 1)) :
    (sched.tail j).M k = sched.M ⟨j.1 + 1 + k.1, by have := k.2; simp [tail_m] at this; omega⟩ :=
  rfl

/-- Overhaul moments of `sched.tail j` shifted by `sched.overhaulMoment j` match `sched`. -/
theorem overhaulMoment_tail {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m)
    (k : Fin (sched.tail j).m) :
    sched.overhaulMoment j + (sched.tail j).overhaulMoment k =
      sched.overhaulMoment ⟨j.1 + 1 + k.1, by have := k.2; simp [tail_m] at this; omega⟩ := by
  have hk : j.1 + 1 + k.1 < sched.m := by have := k.2; simp [tail_m] at this; omega
  rw [overhaulMoment_eq_subHorizon sched j, overhaulMoment_eq_subHorizon sched ⟨j.1 + 1 + k.1, hk⟩]
  rw [← subHorizon_add_subHorizon sched (Nat.zero_le j.1) (by omega : j.1 ≤ j.1 + 1 + k.1)]
  congr 1
  change ∑ i ∈ Finset.univ.filter (fun i : Fin ((sched.tail j).m + 1) ↦ i.1 ≤ k.1),
      (sched.tail j).M i = sched.subHorizon (j.1 + 1) (j.1 + 1 + k.1)
  rw [subHorizon_def sched (j.1 + 1) (j.1 + 1 + k.1)]
  refine Finset.sum_bij (fun (i : Fin ((sched.tail j).m + 1)) _ ↦
      (⟨j.1 + 1 + i.1, by have := i.2; simp [tail_m] at this; omega⟩ : Fin (sched.m + 1)))
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have := hi; simp [tail_m] at this; omega)
    (fun i₁ _ i₂ _ h ↦ by rw [Fin.ext_iff] at h ⊢; dsimp at h; omega)
    (fun b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨b.1 - (j.1 + 1), by simp [tail_m]; omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · ext; dsimp; omega)
    (fun i _ ↦ tail_M sched j i)

end OverhaulSchedule

/-! ### Upgrade Policies, Constructors, and S-Shaped Structure -/

/-- System upgrade policy over `H`: `N` upgrades partition `[0, H]` into `N + 1` non-negative
cycle durations `T₀, …, Tₙ` summing to `H`. -/
@[ext]
structure UpgradePolicy (H : ℝ) where
  /-- Number of system upgrades executed during the asset's lifetime. -/
  N : ℕ
  /-- Cycle durations `T₀, …, Tₙ` between consecutive upgrades and lifetime end. -/
  T : Fin (N + 1) → ℝ
  /-- Every cycle duration is non-negative. -/
  nonneg : ∀ i, 0 ≤ T i
  /-- Cycle durations sum to the asset lifetime `H`. -/
  sum_eq : ∑ i, T i = H

namespace UpgradePolicy

/-- Existence of an upgrade policy over `H` implies `0 ≤ H`. -/
theorem horizon_nonneg {H : ℝ} (pi : UpgradePolicy H) : 0 ≤ H := by
  rw [← pi.sum_eq]; exact Finset.sum_nonneg fun i _ ↦ pi.nonneg i

/-- Every cycle duration `Tᵢ` is at most the horizon `H`. -/
theorem T_le_horizon {H : ℝ} (pi : UpgradePolicy H) (i : Fin (pi.N + 1)) : pi.T i ≤ H := by
  calc pi.T i ≤ ∑ k : Fin (pi.N + 1), pi.T k :=
        Finset.single_le_sum (fun k _ ↦ pi.nonneg k) (Finset.mem_univ i)
    _ = H := pi.sum_eq

/-- Every cycle duration `Tᵢ` belongs to `[0, H]`. -/
theorem T_mem_Icc {H : ℝ} (pi : UpgradePolicy H) (i : Fin (pi.N + 1)) : pi.T i ∈ Set.Icc 0 H :=
  ⟨pi.nonneg i, pi.T_le_horizon i⟩

/-- Cumulative time `∑_{i ≤ n} Tᵢ` of the `n`-th system upgrade (0-indexed `n : Fin pi.N`). -/
@[expose] def upgradeTime {H : ℝ} (pi : UpgradePolicy H) (n : Fin pi.N) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (pi.N + 1) ↦ i.1 ≤ n.1), pi.T i

theorem upgradeTime_def {H : ℝ} (pi : UpgradePolicy H) (n : Fin pi.N) :
    pi.upgradeTime n = ∑ i ∈ Finset.univ.filter (fun i : Fin (pi.N + 1) ↦ i.1 ≤ n.1), pi.T i :=
  rfl

/-- Every upgrade moment is non-negative. -/
theorem upgradeTime_nonneg {H : ℝ} (pi : UpgradePolicy H) (n : Fin pi.N) :
    0 ≤ pi.upgradeTime n := Finset.sum_nonneg fun i _ ↦ pi.nonneg i

/-- Every upgrade moment is at most `H`. -/
theorem upgradeTime_le_horizon {H : ℝ} (pi : UpgradePolicy H) (n : Fin pi.N) :
    pi.upgradeTime n ≤ H := by
  calc pi.upgradeTime n
      ≤ ∑ i : Fin (pi.N + 1), pi.T i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ pi.nonneg i
    _ = H := pi.sum_eq

/-- Upgrade moments are non-decreasing in `n`. -/
theorem upgradeTime_monotone {H : ℝ} (pi : UpgradePolicy H) : Monotone pi.upgradeTime := by
  intro n₁ n₂ hn
  have hn' : n₁.1 ≤ n₂.1 := hn
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun i _ _ ↦ pi.nonneg i)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact le_trans hi hn'

/-- When all cycle lengths are strictly positive, upgrade moments are strictly increasing. -/
theorem upgradeTime_strictMono {H : ℝ} (pi : UpgradePolicy H) (hpos : ∀ i, 0 < pi.T i) :
    StrictMono pi.upgradeTime := by
  intro n₁ n₂ hn
  have hn' : n₁.1 < n₂.1 := hn
  refine Finset.sum_lt_sum_of_subset
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact le_trans hi hn'.le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (Fin.castSucc n₂), by simp⟩)
    (by simp [Fin.val_castSucc, Nat.not_le.mpr hn'])
    (hpos _)
    (fun i _ _ ↦ (hpos i).le)

/-- When all cycle lengths are strictly positive, every upgrade moment lies in `(0, H)`. -/
theorem upgradeTime_mem_Ioo {H : ℝ} (pi : UpgradePolicy H) (hpos : ∀ i, 0 < pi.T i)
    (n : Fin pi.N) : pi.upgradeTime n ∈ Set.Ioo 0 H := by
  constructor
  · refine Finset.sum_pos (fun i _ ↦ hpos i) ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩; simp
  · have hlt : pi.upgradeTime n < ∑ i : Fin (pi.N + 1), pi.T i := by
      rw [upgradeTime_def]
      refine Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _)
        (Finset.mem_univ (Fin.last pi.N)) ?_ (hpos _) (fun i _ _ ↦ (hpos i).le)
      simp [Nat.not_le.mpr n.2]
    exact hlt.trans_eq pi.sum_eq

/-- Policy of never upgrading (`N = 0`, single cycle of length `H`). -/
@[expose] def noUpgrade {H : ℝ} (hH : 0 ≤ H) : UpgradePolicy H where
  N := 0
  T := ![H]
  nonneg i := by fin_cases i; simpa using hH
  sum_eq := by simp

@[simp]
theorem noUpgrade_N {H : ℝ} (hH : 0 ≤ H) : (noUpgrade hH).N = 0 := rfl

@[simp]
theorem noUpgrade_T {H : ℝ} (hH : 0 ≤ H) (i : Fin ((noUpgrade hH).N + 1)) :
    (noUpgrade hH).T i = H := by
  change (![H] : Fin 1 → ℝ) i = H; fin_cases i; rfl

/-- Equidistant upgrade policy with `N` upgrades and `N + 1` equal cycles of length
`H / (N + 1)`. -/
@[expose] noncomputable def equidistant {H : ℝ} (hH : 0 ≤ H) (N : ℕ) : UpgradePolicy H where
  N := N
  T _ := H / ((N : ℝ) + 1)
  nonneg _ := div_nonneg hH (by positivity)
  sum_eq := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    exact mul_div_cancel₀ H (by positivity)

@[simp]
theorem equidistant_N {H : ℝ} (hH : 0 ≤ H) (N : ℕ) : (equidistant hH N).N = N := rfl

@[simp]
theorem equidistant_T {H : ℝ} (hH : 0 ≤ H) (N : ℕ) (i : Fin ((equidistant hH N).N + 1)) :
    (equidistant hH N).T i = H / ((N : ℝ) + 1) := rfl

/-- S-shaped candidate policy with `N ≥ 1` upgrades: `N` equal cycles of length `(H - t) / N`
followed by a final cycle of length `t ∈ [0, H]`. -/
@[expose] noncomputable def sShapedTail {H : ℝ} (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t)
    (htH : t ≤ H) : UpgradePolicy H where
  N := N
  T i := if i.1 < N then (H - t) / (N : ℝ) else t
  nonneg i := by
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr htH) (Nat.cast_nonneg N)
    · exact ht0
  sum_eq := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∀ j : Fin N,
        (if (j.castSucc).1 < N then (H - t) / (N : ℝ) else t) = (H - t) / (N : ℝ) :=
      fun j ↦ by simp [j.2]
    simp only [hinit, Fin.val_last, lt_irrefl, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]; ring

@[simp]
theorem sShapedTail_N {H : ℝ} (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (htH : t ≤ H) :
    (sShapedTail N hN t ht0 htH).N = N := rfl

@[simp]
theorem sShapedTail_T {H : ℝ} (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (htH : t ≤ H)
    (i : Fin ((sShapedTail N hN t ht0 htH).N + 1)) :
    (sShapedTail N hN t ht0 htH).T i = if i.1 < N then (H - t) / (N : ℝ) else t := rfl

/-- Cast an upgrade policy along a horizon equality `H₁ = H₂`. -/
@[expose] def castHorizon {H₁ H₂ : ℝ} (h : H₁ = H₂) (pi : UpgradePolicy H₁) : UpgradePolicy H₂ where
  N := pi.N; T := pi.T; nonneg := pi.nonneg; sum_eq := h ▸ pi.sum_eq

@[simp]
theorem castHorizon_N {H₁ H₂ : ℝ} (h : H₁ = H₂) (pi : UpgradePolicy H₁) :
    (pi.castHorizon h).N = pi.N := rfl

@[simp]
theorem castHorizon_T {H₁ H₂ : ℝ} (h : H₁ = H₂) (pi : UpgradePolicy H₁)
    (i : Fin ((pi.castHorizon h).N + 1)) : (pi.castHorizon h).T i = pi.T i := rfl

@[simp]
theorem castHorizon_upgradeTime {H₁ H₂ : ℝ} (h : H₁ = H₂) (pi : UpgradePolicy H₁)
    (n : Fin (pi.castHorizon h).N) : (pi.castHorizon h).upgradeTime n = pi.upgradeTime n := rfl

/-- Concatenation of `pi₁` on `[0, H₁]` and `pi₂` on `[H₁, H₁ + H₂]` with an upgrade at `H₁`. -/
@[expose] def concat {H₁ H₂ : ℝ} (pi₁ : UpgradePolicy H₁) (pi₂ : UpgradePolicy H₂) :
    UpgradePolicy (H₁ + H₂) where
  N := pi₁.N + 1 + pi₂.N
  T i := Fin.append pi₁.T pi₂.T (Fin.cast (Nat.add_assoc (pi₁.N + 1) pi₂.N 1) i)
  nonneg i := by
    set j := Fin.cast (Nat.add_assoc (pi₁.N + 1) pi₂.N 1) i
    refine Fin.addCases (m := pi₁.N + 1) (n := pi₂.N + 1)
      (motive := fun k ↦ 0 ≤ Fin.append pi₁.T pi₂.T k)
      (fun a ↦ by simpa [Fin.append_left] using pi₁.nonneg a)
      (fun b ↦ by simpa [Fin.append_right] using pi₂.nonneg b) j
  sum_eq := by
    have hbij : ∑ i : Fin ((pi₁.N + 1 + pi₂.N) + 1),
        Fin.append pi₁.T pi₂.T (Fin.cast (Nat.add_assoc (pi₁.N + 1) pi₂.N 1) i) =
        ∑ k : Fin ((pi₁.N + 1) + (pi₂.N + 1)), Fin.append pi₁.T pi₂.T k :=
      Fintype.sum_equiv (Fin.castOrderIso (Nat.add_assoc (pi₁.N + 1) pi₂.N 1)).toEquiv _ _
        fun _ ↦ rfl
    rw [hbij, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, pi₁.sum_eq, pi₂.sum_eq]

@[simp]
theorem concat_N {H₁ H₂ : ℝ} (pi₁ : UpgradePolicy H₁) (pi₂ : UpgradePolicy H₂) :
    (pi₁.concat pi₂).N = pi₁.N + 1 + pi₂.N := rfl

theorem concat_T_left {H₁ H₂ : ℝ} (pi₁ : UpgradePolicy H₁) (pi₂ : UpgradePolicy H₂)
    (i : Fin (pi₁.N + 1)) :
    (pi₁.concat pi₂).T ⟨i.1, by simp [concat_N]; omega⟩ = pi₁.T i := by
  have heq : Fin.cast (Nat.add_assoc (pi₁.N + 1) pi₂.N 1)
      (⟨i.1, by simp [concat_N]; omega⟩ : Fin ((pi₁.concat pi₂).N + 1)) =
      Fin.castAdd (pi₂.N + 1) i := by ext; rfl
  change Fin.append pi₁.T pi₂.T _ = pi₁.T i
  rw [heq]; exact Fin.append_left pi₁.T pi₂.T i

theorem concat_T_right {H₁ H₂ : ℝ} (pi₁ : UpgradePolicy H₁) (pi₂ : UpgradePolicy H₂)
    (k : Fin (pi₂.N + 1)) :
    (pi₁.concat pi₂).T ⟨pi₁.N + 1 + k.1, by simp [concat_N]; omega⟩ = pi₂.T k := by
  have heq : Fin.cast (Nat.add_assoc (pi₁.N + 1) pi₂.N 1)
      (⟨pi₁.N + 1 + k.1, by simp [concat_N]; omega⟩ : Fin ((pi₁.concat pi₂).N + 1)) =
      Fin.natAdd (pi₁.N + 1) k := by ext; rfl
  change Fin.append pi₁.T pi₂.T _ = pi₂.T k
  rw [heq]; exact Fin.append_right pi₁.T pi₂.T k

/-- Upgrade moments of `pi₁.concat pi₂` before `pi₁.N` coincide with `pi₁.upgradeTime`. -/
theorem concat_upgradeTime_left {H₁ H₂ : ℝ} (pi₁ : UpgradePolicy H₁) (pi₂ : UpgradePolicy H₂)
    (n : Fin pi₁.N) :
    (pi₁.concat pi₂).upgradeTime ⟨n.1, by simp; omega⟩ = pi₁.upgradeTime n := by
  rw [upgradeTime_def, upgradeTime_def]
  refine Finset.sum_bij (fun (i : Fin ((pi₁.concat pi₂).N + 1)) hi ↦
      (⟨i.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (pi₁.N + 1)))
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi)
    (fun i₁ _ i₂ _ h ↦ by rw [Fin.ext_iff] at h ⊢; exact h)
    (fun b hb ↦ ⟨⟨b.1, by simp; omega⟩, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb, rfl⟩)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact concat_T_left pi₁ pi₂ ⟨i.1, by omega⟩)

/-- The `pi₁.N`-th upgrade moment of `pi₁.concat pi₂` is the boundary horizon `H₁`. -/
@[simp]
theorem concat_upgradeTime_mid {H₁ H₂ : ℝ} (pi₁ : UpgradePolicy H₁) (pi₂ : UpgradePolicy H₂) :
    (pi₁.concat pi₂).upgradeTime ⟨pi₁.N, by rw [concat_N]; omega⟩ = H₁ := by
  calc (pi₁.concat pi₂).upgradeTime ⟨pi₁.N, by rw [concat_N]; omega⟩
      = ∑ i ∈ Finset.univ.filter (fun i : Fin ((pi₁.concat pi₂).N + 1) ↦ i.1 ≤ pi₁.N),
          (pi₁.concat pi₂).T i := by rw [upgradeTime_def]
    _ = ∑ i : Fin (pi₁.N + 1), pi₁.T i := by
        refine Finset.sum_bij (fun (i : Fin ((pi₁.concat pi₂).N + 1)) hi ↦
            (⟨i.1, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ :
              Fin (pi₁.N + 1)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ _ i₂ _ h ↦ by rw [Fin.ext_iff] at h ⊢; exact h)
          (fun b _ ↦ ⟨⟨b.1, by simp; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ b.2⟩, rfl⟩)
          (fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact concat_T_left pi₁ pi₂ ⟨i.1, by omega⟩)
    _ = H₁ := pi₁.sum_eq

/-- Upgrade moments of `pi₁.concat pi₂` after `pi₁.N` are `H₁ + pi₂.upgradeTime k`. -/
theorem concat_upgradeTime_right {H₁ H₂ : ℝ} (pi₁ : UpgradePolicy H₁) (pi₂ : UpgradePolicy H₂)
    (k : Fin pi₂.N) :
    (pi₁.concat pi₂).upgradeTime ⟨pi₁.N + 1 + k.1, by simp⟩ =
      H₁ + pi₂.upgradeTime k := by
  rw [upgradeTime_def]
  have hpart : Finset.univ.filter
      (fun i : Fin ((pi₁.concat pi₂).N + 1) ↦ i.1 ≤ pi₁.N + 1 + k.1) =
      Finset.univ.filter (fun i : Fin ((pi₁.concat pi₂).N + 1) ↦ i.1 ≤ pi₁.N) ∪
      Finset.univ.filter (fun i : Fin ((pi₁.concat pi₂).N + 1) ↦
        pi₁.N + 1 ≤ i.1 ∧ i.1 ≤ pi₁.N + 1 + k.1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hpart, Finset.sum_union]
  · congr 1
    · have hm := concat_upgradeTime_mid pi₁ pi₂
      rw [upgradeTime_def] at hm; exact hm
    · rw [upgradeTime_def]
      refine Finset.sum_bij (fun (i : Fin ((pi₁.concat pi₂).N + 1)) hi ↦
          (⟨i.1 - (pi₁.N + 1), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have : (pi₁.concat pi₂).N = pi₁.N + 1 + pi₂.N := concat_N pi₁ pi₂
            omega⟩ : Fin (pi₂.N + 1)))
        (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          rw [Fin.ext_iff] at h ⊢; dsimp at h; omega)
        (fun b hb ↦ ⟨⟨pi₁.N + 1 + b.1, by simp; omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; omega,
          by ext; dsimp; omega⟩)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hsub : i.1 - (pi₁.N + 1) < pi₂.N + 1 := by
            have := i.2; simp only [concat_N] at this; omega
          have heq : i = ⟨pi₁.N + 1 + (i.1 - (pi₁.N + 1)), by simp [concat_N]; omega⟩ := by
            ext; dsimp; omega
          have hcr := concat_T_right pi₁ pi₂ ⟨i.1 - (pi₁.N + 1), hsub⟩
          calc (pi₁.concat pi₂).T i
              = (pi₁.concat pi₂).T
                  ⟨pi₁.N + 1 + (i.1 - (pi₁.N + 1)), by simp [concat_N]; omega⟩ :=
                congrArg (pi₁.concat pi₂).T heq
            _ = pi₂.T ⟨i.1 - (pi₁.N + 1), hsub⟩ := hcr)
  · rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega

/-- Prefix policy on `[0, pi.upgradeTime n₀]` obtained by splitting `pi` at upgrade `n₀`. -/
@[expose] def splitLeft {H : ℝ} (pi : UpgradePolicy H) (n₀ : Fin pi.N) :
    UpgradePolicy (pi.upgradeTime n₀) where
  N := n₀.1
  T i := pi.T ⟨i.1, by omega⟩
  nonneg i := pi.nonneg _
  sum_eq := by
    rw [upgradeTime_def]; symm
    refine Finset.sum_bij (fun (i : Fin (pi.N + 1)) hi ↦
        (⟨i.1, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩ : Fin (n₀.1 + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ by rw [Fin.ext_iff] at h ⊢; exact h)
      (fun b _ ↦ ⟨⟨b.1, by omega⟩, by simp [Nat.le_of_lt_succ b.2], rfl⟩)
      (fun _ _ ↦ rfl)

/-- Suffix policy on `[pi.upgradeTime n₀, H]` obtained by splitting `pi` at upgrade `n₀`. -/
@[expose] def splitRight {H : ℝ} (pi : UpgradePolicy H) (n₀ : Fin pi.N) :
    UpgradePolicy (H - pi.upgradeTime n₀) where
  N := pi.N - 1 - n₀.1
  T k := pi.T ⟨n₀.1 + 1 + k.1, by omega⟩
  nonneg k := pi.nonneg _
  sum_eq := by
    have htot := pi.sum_eq
    have hpart : (Finset.univ : Finset (Fin (pi.N + 1))) =
        Finset.univ.filter (fun i : Fin (pi.N + 1) ↦ i.1 ≤ n₀.1) ∪
        Finset.univ.filter (fun i : Fin (pi.N + 1) ↦ n₀.1 + 1 ≤ i.1) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    rw [hpart, Finset.sum_union] at htot
    · have hright : ∑ i ∈ Finset.univ.filter (fun i : Fin (pi.N + 1) ↦ n₀.1 + 1 ≤ i.1),
          pi.T i = H - pi.upgradeTime n₀ := by rw [upgradeTime_def]; linarith
      rw [← hright]
      refine Finset.sum_bij (fun (k : Fin (pi.N - 1 - n₀.1 + 1)) _ ↦
          (⟨n₀.1 + 1 + k.1, by omega⟩ : Fin (pi.N + 1)))
        (fun k _ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_add_right _ _)
        (fun k₁ _ k₂ _ h ↦ by rw [Fin.ext_iff] at h ⊢; dsimp at h; omega)
        (fun b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨⟨b.1 - (n₀.1 + 1), by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
        (fun _ _ ↦ rfl)
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; omega

@[simp]
theorem splitLeft_N {H : ℝ} (pi : UpgradePolicy H) (n₀ : Fin pi.N) :
    (pi.splitLeft n₀).N = n₀.1 := rfl

@[simp]
theorem splitRight_N {H : ℝ} (pi : UpgradePolicy H) (n₀ : Fin pi.N) :
    (pi.splitRight n₀).N = pi.N - 1 - n₀.1 := rfl

/-- Concatenating `pi.splitLeft n₀` and `pi.splitRight n₀` reconstructs `pi`. -/
theorem concat_splitLeft_splitRight {H : ℝ} (pi : UpgradePolicy H) (n₀ : Fin pi.N) :
    ((pi.splitLeft n₀).concat (pi.splitRight n₀)).castHorizon (add_sub_cancel _ _) = pi := by
  have hN : (((pi.splitLeft n₀).concat (pi.splitRight n₀)).castHorizon
      (add_sub_cancel _ _)).N = pi.N := by
    simp [castHorizon_N, concat_N, splitLeft_N, splitRight_N]; omega
  refine UpgradePolicy.ext hN ?_
  refine (Fin.heq_fun_iff (congrArg (· + 1) hN)).mpr fun j ↦ ?_
  rw [castHorizon_T]
  have hj_lt : j.1 < pi.N + 1 := hN ▸ j.2
  by_cases hj : j.1 ≤ n₀.1
  · have htl := concat_T_left (pi.splitLeft n₀) (pi.splitRight n₀) ⟨j.1, by simp; omega⟩
    have hidx : (⟨j.1, by simp [concat_N, splitLeft_N, splitRight_N]; omega⟩ :
        Fin (((pi.splitLeft n₀).concat (pi.splitRight n₀)).N + 1)) = j := by
      ext; rfl
    rw [hidx] at htl
    exact htl
  · have htr := concat_T_right (pi.splitLeft n₀) (pi.splitRight n₀)
      ⟨j.1 - (n₀.1 + 1), by simp [splitRight_N]; omega⟩
    have hidx : (⟨(pi.splitLeft n₀).N + 1 + (j.1 - (n₀.1 + 1)), by
        simp [concat_N, splitLeft_N, splitRight_N]; omega⟩ :
        Fin (((pi.splitLeft n₀).concat (pi.splitRight n₀)).N + 1)) = j := by
      ext; simp [splitLeft_N]; omega
    have hval : (pi.splitRight n₀).T ⟨j.1 - (n₀.1 + 1), by simp [splitRight_N]; omega⟩ =
        pi.T (Fin.cast (congrArg (· + 1) hN) j) := by
      dsimp only [splitRight]
      congr 1
      apply Fin.ext
      change n₀.1 + 1 + (j.1 - (n₀.1 + 1)) = (Fin.cast (congrArg (· + 1) hN) j).1
      rw [Fin.val_cast]; omega
    rw [hidx] at htr
    exact htr.trans hval

/-- Deletion of a zero-length cycle `T(i₀) = 0` from a policy with `N = N' + 1` upgrades. -/
@[expose] def eraseCycle {H : ℝ} (pi : UpgradePolicy H) {N' : ℕ} (hN : pi.N = N' + 1)
    (i₀ : Fin (N' + 2)) (hi₀ : pi.T (Fin.cast (by omega) i₀) = 0) : UpgradePolicy H where
  N := N'
  T j := pi.T (Fin.cast (by omega) (i₀.succAbove j))
  nonneg j := pi.nonneg _
  sum_eq := by
    have hsum : ∑ k : Fin (N' + 2), pi.T (Fin.cast (by omega) k) = H := by
      have heq := Fintype.sum_equiv (Fin.castOrderIso (by omega : N' + 2 = pi.N + 1)).toEquiv
        (fun k ↦ pi.T (Fin.cast (by omega) k)) pi.T fun _ ↦ rfl
      exact heq.trans pi.sum_eq
    rw [Fin.sum_univ_succAbove _ i₀, hi₀, zero_add] at hsum; exact hsum

@[simp]
theorem eraseCycle_N {H : ℝ} (pi : UpgradePolicy H) {N' : ℕ} (hN : pi.N = N' + 1)
    (i₀ : Fin (N' + 2)) (hi₀ : pi.T (Fin.cast (by omega) i₀) = 0) :
    (pi.eraseCycle hN i₀ hi₀).N = N' := rfl

@[simp]
theorem eraseCycle_T {H : ℝ} (pi : UpgradePolicy H) {N' : ℕ} (hN : pi.N = N' + 1)
    (i₀ : Fin (N' + 2)) (hi₀ : pi.T (Fin.cast (by omega) i₀) = 0) (j : Fin (N' + 1)) :
    (pi.eraseCycle hN i₀ hi₀).T j = pi.T (Fin.cast (by omega) (i₀.succAbove j)) := rfl

/-- Every upgrade moment of `eraseCycle` equals a distinct upgrade moment of `pi`. -/
theorem eraseCycle_upgradeTime_eq {H : ℝ} (pi : UpgradePolicy H) {N' : ℕ} (hN : pi.N = N' + 1)
    (i₀ : Fin (N' + 2)) (hi₀ : pi.T (Fin.cast (by omega) i₀) = 0) (m : Fin N') :
    (pi.eraseCycle hN i₀ hi₀).upgradeTime m =
      pi.upgradeTime ⟨if m.1 < i₀.1 then m.1 else m.1 + 1, by
        have hm := m.2; split_ifs <;> omega⟩ := by
  change ∑ j ∈ Finset.univ.filter (fun j : Fin (N' + 1) ↦ j.1 ≤ m.1),
      pi.T (Fin.cast (by omega) (i₀.succAbove j)) =
    ∑ k ∈ Finset.univ.filter
      (fun k : Fin (pi.N + 1) ↦ k.1 ≤ (if m.1 < i₀.1 then m.1 else m.1 + 1)), pi.T k
  by_cases hm : m.1 < i₀.1
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast (by omega) (i₀.succAbove j))
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        rw [Fin.succAbove_of_castSucc_lt i₀ j (Fin.lt_def.mpr (lt_of_le_of_lt hj hm))]; exact hj)
      (fun j₁ _ j₂ _ h ↦ i₀.succAbove_right_injective (Fin.cast_injective _ h))
      (fun b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        refine ⟨⟨b.1, by omega⟩, by simp [hb], ?_⟩
        have hblt : (⟨b.1, by omega⟩ : Fin (N' + 1)).castSucc < i₀ :=
          Fin.lt_def.mpr (lt_of_le_of_lt hb hm)
        ext; simp [Fin.succAbove_of_castSucc_lt _ _ hblt])
      (fun _ _ ↦ rfl)
  · simp only [hm, ↓reduceIte]
    have hi₀_le : i₀.1 ≤ m.1 := Nat.not_lt.mp hm
    have hsplit : Finset.univ.filter (fun k : Fin (pi.N + 1) ↦ k.1 ≤ m.1 + 1) =
        insert (Fin.cast (by omega) i₀)
          ((Finset.univ.filter (fun k : Fin (pi.N + 1) ↦ k.1 ≤ m.1 + 1)).erase
            (Fin.cast (by omega) i₀)) := by
      symm; refine Finset.insert_erase ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]; omega
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _), hi₀, zero_add]
    refine Finset.sum_bij (fun j _ ↦ Fin.cast (by omega) (i₀.succAbove j))
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_erase]
        refine ⟨fun h ↦ Fin.succAbove_ne i₀ j (Fin.cast_injective _ h), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
        by_cases hjlt : j.castSucc < i₀
        · rw [Fin.succAbove_of_castSucc_lt i₀ j hjlt]; dsimp; omega
        · rw [Fin.succAbove_of_le_castSucc i₀ j (not_lt.mp hjlt)]; dsimp; omega)
      (fun j₁ _ j₂ _ h ↦ i₀.succAbove_right_injective (Fin.cast_injective _ h))
      (fun b hb ↦ by
        rw [Finset.mem_erase] at hb
        rcases hb with ⟨hb_ne, hb_le⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb_le
        have hb_ne' : b.1 ≠ i₀.1 := fun h ↦ hb_ne (by ext; exact h)
        by_cases hbi : b.1 < i₀.1
        · refine ⟨⟨b.1, by omega⟩, by simp; omega, ?_⟩
          have hlt : (⟨b.1, by omega⟩ : Fin (N' + 1)).castSucc < i₀ := Fin.lt_def.mpr hbi
          ext; simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
        · refine ⟨⟨b.1 - 1, by omega⟩, by simp; omega, ?_⟩
          have hle : i₀ ≤ (⟨b.1 - 1, by omega⟩ : Fin (N' + 1)).castSucc := by
            rw [Fin.le_def]; dsimp; omega
          ext; simp [Fin.succAbove_of_le_castSucc _ _ hle]; omega)
      (fun _ _ ↦ rfl)

/-- Permutation of cycle durations of `pi` by `σ : Equiv.Perm (Fin (pi.N + 1))`. -/
@[expose] def permute {H : ℝ} (pi : UpgradePolicy H) (σ : Equiv.Perm (Fin (pi.N + 1))) :
    UpgradePolicy H where
  N := pi.N; T i := pi.T (σ i); nonneg i := pi.nonneg (σ i)
  sum_eq := by rw [Equiv.sum_comp σ pi.T, pi.sum_eq]

@[simp]
theorem permute_N {H : ℝ} (pi : UpgradePolicy H) (σ : Equiv.Perm (Fin (pi.N + 1))) :
    (pi.permute σ).N = pi.N := rfl

@[simp]
theorem permute_T {H : ℝ} (pi : UpgradePolicy H) (σ : Equiv.Perm (Fin (pi.N + 1)))
    (i : Fin ((pi.permute σ).N + 1)) : (pi.permute σ).T i = pi.T (σ i) := rfl

end UpgradePolicy

/-- S-shaped cycle cost function `C` on `[0, H]` with inflection point `x ∈ (0, H)`. -/
structure IsSShapedWithInflection (C : ℝ → ℝ) (H x : ℝ) : Prop where
  inflection_mem : x ∈ Set.Ioo 0 H
  convex_left : ConvexOn ℝ (Set.Icc 0 x) C
  concave_right : ConcaveOn ℝ (Set.Icc x H) C
  differentiableAt_inflection : DifferentiableAt ℝ C x
  technical_req : ∀ Δ > 0, x + Δ ≤ H → C (x + Δ) - C x < deriv C x * Δ

namespace IsSShapedWithInflection

theorem inflection_pos {C : ℝ → ℝ} {H x : ℝ} (h : IsSShapedWithInflection C H x) : 0 < x :=
  h.inflection_mem.1

theorem inflection_lt_horizon {C : ℝ → ℝ} {H x : ℝ} (h : IsSShapedWithInflection C H x) : x < H :=
  h.inflection_mem.2

theorem horizon_pos {C : ℝ → ℝ} {H x : ℝ} (h : IsSShapedWithInflection C H x) : 0 < H :=
  lt_trans h.inflection_pos h.inflection_lt_horizon

end IsSShapedWithInflection

end Papers.arxiv_2202_12128
