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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2202_12128.Objectives

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collaborative Planning of System Upgrades: Parameter Sensitivity Analysis

This module formalizes the analytical sensitivity properties of optimal system upgrade policies and
minimal total costs with respect to the off-overhaul penalty `c_d`, the planned overhaul schedule,
the upgrade purchase price `c₀`, and the shape and steepness of the cycle cost curve `C` under
standard Lean axioms.

## Main declarations

* Off-overhaul penalty sensitivity: `offOverhaulCount_le_of_lt_penalty`,
  `antitoneOn_offOverhaulCount_of_isOptimalTotal`,
  `exists_optimal_family_antitone_offOverhaulCount`, `monotoneOn_minTotalCost_penalty`,
  `concaveOn_minTotalCost_penalty`, `isOptimalTotal_of_ge_penalty_of_offOverhaulCount_zero`,
  `minTotalCost_eq_of_ge_penalty_of_offOverhaulCount_zero`,
  `isOptimalTotal_of_isOptimalBase_of_offOverhaulCount_zero`,
  `isOptimalTotal_noUpgrade_of_isOptimalBase`.
* Overhaul schedule sensitivity: `minBaseCost_le_minTotalCost`,
  `minTotalCost_eq_minBaseCost_of_offOverhaulCount_zero`,
  `offOverhaulCount_equidistant_mul_eq_zero`, `minTotalCost_equidistant_eq_minBaseCost_of_mul`,
  `offOverhaulCount_le_of_overhaulMoments_subset`, `minTotalCost_le_of_overhaulMoments_subset`,
  `exists_equidistant_overhaul_cost_increase`.
* Upgrade price sensitivity: `numUpgrades_le_of_lt_price`, `numUpgrades_le_of_lt_price_base`,
  `antitoneOn_numUpgrades_of_isOptimalTotal`, `antitoneOn_numUpgrades_of_isOptimalBase`,
  `exists_optimal_family_antitone_numUpgrades`, `monotoneOn_minTotalCost_price`,
  `concaveOn_minTotalCost_price`.
* Cycle cost sensitivity and post-threshold linearization: `linearizedCycleCost`,
  `isOptimalTotal_of_linearized_after_z`, `isOptimalBase_of_linearized_after_z`,
  `isOptimalTotal_of_linearized_after_z_of_convexOn`,
  `isOptimalTotal_of_linearized_after_z_of_salvage_concave`, `convexOn_linearizedCycleCost`.
* Smooth counterexample to unamended post-threshold linearization:
  `lem67CounterexampleSalvage`, `lem67Counterexample_costAssumptions`,
  `lem67Counterexample_neg_linearized_costAssumptions`,
  `lem67Counterexample_isOptimalTotal_linearized`, `lem67Counterexample_not_isOptimalTotal`.
* Non-monotonicity of optimal upgrade counts under steeper cycle costs:
  `steepExampleA_costAssumptions`, `steepExampleB_costAssumptions`,
  `steepExample_deriv_comparison`, `steepExample_cycleCost_comparison`,
  `steepExampleA_isOptimalBase_noUpgrade`, `steepExampleA_numUpgrades_eq_zero`,
  `steepExampleB_isOptimalBase_equidistant_two`, `steepExampleB_numUpgrades_eq_two`.

## Source correspondence

* Section 6, Section 6.1, Proposition 6.1,
  Corollary 6.2, and Appendix C.2: `offOverhaulCount_le_of_lt_penalty`,
  `antitoneOn_offOverhaulCount_of_isOptimalTotal`,
  `exists_optimal_family_antitone_offOverhaulCount`, `monotoneOn_minTotalCost_penalty`,
  `concaveOn_minTotalCost_penalty`, `isOptimalTotal_of_ge_penalty_of_offOverhaulCount_zero`,
  `minTotalCost_eq_of_ge_penalty_of_offOverhaulCount_zero`,
  `isOptimalTotal_of_isOptimalBase_of_offOverhaulCount_zero`,
  `isOptimalTotal_noUpgrade_of_isOptimalBase`.
* Section 6.2 and Example 6.5 (`UpgradePolicy.tex:829–850`):
  `minBaseCost_le_minTotalCost`, `minTotalCost_eq_minBaseCost_of_offOverhaulCount_zero`,
  `offOverhaulCount_equidistant_mul_eq_zero`, `minTotalCost_equidistant_eq_minBaseCost_of_mul`,
  `offOverhaulCount_le_of_overhaulMoments_subset`, `minTotalCost_le_of_overhaulMoments_subset`,
  `exists_equidistant_overhaul_cost_increase`.
* Section 6.3, Lemma 6.6, and Appendix C.2 proof:
  `numUpgrades_le_of_lt_price`, `numUpgrades_le_of_lt_price_base`,
  `antitoneOn_numUpgrades_of_isOptimalTotal`, `antitoneOn_numUpgrades_of_isOptimalBase`,
  `exists_optimal_family_antitone_numUpgrades`, `monotoneOn_minTotalCost_price`,
  `concaveOn_minTotalCost_price`.
* Section 6.4, Lemma 6.8 (`UpgradePolicy.tex:973–975`), Appendix C.2 proof
  (`UpgradePolicy.tex:1448–1454`), and Example 6.9 (`UpgradePolicy.tex:998–1067`):
  `linearizedCycleCost`, `isOptimalTotal_of_linearized_after_z`,
  `isOptimalTotal_of_linearized_after_z_of_convexOn`, `convexOn_linearizedCycleCost`,
  `lem67Counterexample_isOptimalTotal_linearized`, `lem67Counterexample_not_isOptimalTotal`,
  `steepExampleA_numUpgrades_eq_zero`, `steepExampleB_numUpgrades_eq_two`.

## Formalization Notes

* Section 6.4, Lemma 6.8 (`arXiv:2202.12128v2`, `UpgradePolicy.tex:973–975`; Appendix C.2 proof,
  `UpgradePolicy.tex:1448–1454`) considers an alternate cycle cost function `C̃(t)` coinciding with
  `C(t)` for `t < z` and linearized as `C(z) + (t - z) C'(z)` for `t ≥ z` at some `z ∈ (0, H)`,
  asserting without convexity or lower-tangent assumptions after `z` that an optimal policy `Π̃*`
  for `C̃` whose cycle lengths satisfy `T̃ᵢ* ≤ z` remains optimal for `C`. The proof at
  `UpgradePolicy.tex:1449` invokes `C̃(t) ≤ C(t)` for all `t ∈ [0, H]`, which reflects an omitted
  tangent-lower-bound hypothesis `∀ t ∈ [z, H], C(z) + (t - z) C'(z) ≤ C(t)` (valid in particular
  whenever `C` is convex on `[z, H]`, matching the rapid post-`z` cost increase motivating the
  subsection). Without this hypothesis, a smooth salvage value `v` satisfying all standing
  assumptions can yield an S-shaped `C` concave on `[z, H]` for which `C(t) < C̃(t)` on `(z, H]`;
  `lem67Counterexample_isOptimalTotal_linearized` and `lem67Counterexample_not_isOptimalTotal`
  exhibit such an instance (`H = 2`, `z = 1`, `c₀ = 1`, `c_d = 0`) where `Π̃*` has `N = 2` cycles of
  length `2 / 3 ≤ 1` and is globally optimal for `C̃` (which itself satisfies all standing cost
  assumptions), yet is strictly suboptimal for `C` (`26 / 9 > 2`). The repaired statement with the
  explicit tangent lower bound and its convex specialization are proved in
  `isOptimalTotal_of_linearized_after_z` and `isOptimalTotal_of_linearized_after_z_of_convexOn`.
-/

public section

namespace Papers.arxiv_2202_12128

private lemma sum_affine_le {H : ℝ} (C : ℝ → ℝ) (pi : UpgradePolicy H) (a b : ℝ)
    (hpt : ∀ i : Fin (pi.N + 1), a + b * pi.T i ≤ C (pi.T i)) :
    ((pi.N : ℝ) + 1) * a + b * H ≤ ∑ i : Fin (pi.N + 1), C (pi.T i) := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hlhs : ∑ i : Fin (pi.N + 1), (a + b * pi.T i) = ((pi.N : ℝ) + 1) * a + b * H := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← Finset.mul_sum, pi.sum_eq]
  linarith

private lemma card_filter_le_fin {M : ℕ} (k : Fin M) :
    (Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ k.1)).card = k.1 + 1 := by
  have hset : Finset.univ.filter (fun i : Fin (M + 1) ↦ i.1 ≤ k.1) = Finset.Iic k.castSucc := by
    ext i; simp [Fin.le_def]
  rw [hset, Fin.card_Iic]; rfl

/-! ### Section 6.1: Sensitivity to the Off-Overhaul Penalty `c_d` -/

/-- For any fixed policy `pi`, `totalCost` is non-decreasing in the off-overhaul penalty `c_d`. -/
theorem totalCost_monotone_penalty {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ)
    (pi : UpgradePolicy H) :
    Monotone fun c_d ↦ totalCost C sched c₀ c_d pi := by
  intro c₁ c₂ hc
  dsimp only
  rw [totalCost_def, totalCost_def]
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (offOverhaulCount sched pi))]

/-- When `offOverhaulCount sched pi = 0`, `totalCost` coincides with `baseCost` for any `c_d`. -/
theorem totalCost_of_offOverhaulCount_zero {H : ℝ} (C : ℝ → ℝ) {sched : OverhaulSchedule H}
    (c₀ c_d : ℝ) {pi : UpgradePolicy H} (hoff : offOverhaulCount sched pi = 0) :
    totalCost C sched c₀ c_d pi = baseCost C c₀ pi := by
  rw [totalCost_def, hoff, Nat.cast_zero, zero_mul, zero_add]

/-- As the off-overhaul penalty strictly increases from `c_d₁` to `c_d₂`, the number of off-overhaul
upgrades in any optimal policy cannot increase. -/
theorem offOverhaulCount_le_of_lt_penalty {H : ℝ} {C : ℝ → ℝ} {sched : OverhaulSchedule H}
    {c₀ c_d₁ c_d₂ : ℝ} (hcd : c_d₁ < c_d₂) {pi₁ pi₂ : UpgradePolicy H}
    (hopt₁ : IsOptimalTotal C sched c₀ c_d₁ pi₁) (hopt₂ : IsOptimalTotal C sched c₀ c_d₂ pi₂) :
    offOverhaulCount sched pi₂ ≤ offOverhaulCount sched pi₁ := by
  have h1 := isOptimalTotal_iff.mp hopt₁ pi₂
  have h2 := isOptimalTotal_iff.mp hopt₂ pi₁
  rw [totalCost_def, totalCost_def] at h1 h2
  exact Nat.cast_le.mp (by nlinarith : (offOverhaulCount sched pi₂ : ℝ) ≤ _)

/-- Any family of policies optimal for every non-negative penalty `c_d ≥ 0` has non-increasing
off-overhaul upgrade count on `[0, ∞)`. -/
theorem antitoneOn_offOverhaulCount_of_isOptimalTotal {H : ℝ} {C : ℝ → ℝ}
    {sched : OverhaulSchedule H} {c₀ : ℝ} {pi : ℝ → UpgradePolicy H}
    (hopt : ∀ c_d ≥ 0, IsOptimalTotal C sched c₀ c_d (pi c_d)) :
    AntitoneOn (fun c_d ↦ offOverhaulCount sched (pi c_d)) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact offOverhaulCount_le_of_lt_penalty hlt (hopt c₁ hc₁) (hopt c₂ hc₂)

/-- Under the standing cost assumptions, there exists a penalty-indexed family of optimal policies
on `[0, ∞)` whose off-overhaul upgrade count is non-increasing in `c_d`. -/
theorem exists_optimal_family_antitone_offOverhaulCount {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) :
    ∃ pi : ℝ → UpgradePolicy H,
      (∀ c_d ≥ 0, IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d (pi c_d)) ∧
        AntitoneOn (fun c_d ↦ offOverhaulCount sched (pi c_d)) (Set.Ici 0) := by
  classical
  have hex : ∀ c_d : ℝ, ∃ p : UpgradePolicy H,
      0 ≤ c_d → IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d p := fun c_d ↦
    if hcd : 0 ≤ c_d then
      let ⟨p, hp⟩ := exists_isOptimalTotal hc sched hcd
      ⟨p, fun _ ↦ hp⟩
    else ⟨UpgradePolicy.noUpgrade sched.horizon_pos.le, fun h ↦ False.elim (hcd h)⟩
  choose pi hpi using hex
  exact ⟨pi, hpi, antitoneOn_offOverhaulCount_of_isOptimalTotal hpi⟩

/-- Minimal total cost `minTotalCost` is non-decreasing in the penalty `c_d` on `[0, ∞)`. -/
theorem monotoneOn_minTotalCost_penalty {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) :
    MonotoneOn (fun c_d ↦ minTotalCost (cycleCost v c_f h k) sched c₀ c_d) (Set.Ici 0) := by
  intro c₁ hc₁ c₂ hc₂ hle
  obtain ⟨pi₂, hopt₂⟩ := exists_isOptimalTotal hc sched hc₂
  exact (minTotalCost_le_totalCost hc sched hc₁ pi₂).trans
    ((totalCost_monotone_penalty _ sched c₀ pi₂ hle).trans_eq hopt₂.totalCost_eq_minTotalCost)

/-- Minimal total cost `minTotalCost` is concave in the penalty `c_d` on `[0, ∞)` as the pointwise
minimum of affine functions of `c_d`. -/
theorem concaveOn_minTotalCost_penalty {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) :
    ConcaveOn ℝ (Set.Ici 0)
      (fun c_d ↦ minTotalCost (cycleCost v c_f h k) sched c₀ c_d) := by
  refine ⟨convex_Ici 0, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  have hcomb : 0 ≤ a * c₁ + b * c₂ := by
    have hc₁' : 0 ≤ c₁ := hc₁; have hc₂' : 0 ≤ c₂ := hc₂; positivity
  obtain ⟨pi, hopt⟩ := exists_isOptimalTotal hc sched hcomb
  have hle1 := minTotalCost_le_totalCost hc sched hc₁ pi
  have hle2 := minTotalCost_le_totalCost hc sched hc₂ pi
  have haff : totalCost (cycleCost v c_f h k) sched c₀ (a * c₁ + b * c₂) pi =
      a * totalCost (cycleCost v c_f h k) sched c₀ c₁ pi +
        b * totalCost (cycleCost v c_f h k) sched c₀ c₂ pi := by
    rw [totalCost_def, totalCost_def, totalCost_def]
    set B := baseCost (cycleCost v c_f h k) c₀ pi
    have hB : B = (a + b) * B := by rw [hab, one_mul]
    linarith
  dsimp only [smul_eq_mul]
  rw [← hopt.totalCost_eq_minTotalCost, haff]
  nlinarith

/-- If an optimal policy `pi` at penalty `c_d_bar` executes upgrades only at planned overhauls
(`offOverhaulCount sched pi = 0`), then `pi` remains optimal for every `c_d ≥ c_d_bar`. -/
theorem isOptimalTotal_of_ge_penalty_of_offOverhaulCount_zero {H : ℝ} {C : ℝ → ℝ}
    {sched : OverhaulSchedule H} {c₀ c_d_bar c_d : ℝ} {pi : UpgradePolicy H}
    (hopt : IsOptimalTotal C sched c₀ c_d_bar pi) (hoff : offOverhaulCount sched pi = 0)
    (hcd : c_d_bar ≤ c_d) :
    IsOptimalTotal C sched c₀ c_d pi := by
  rw [isOptimalTotal_iff]
  intro pi'
  calc totalCost C sched c₀ c_d pi
      = baseCost C c₀ pi := totalCost_of_offOverhaulCount_zero C c₀ c_d hoff
    _ = totalCost C sched c₀ c_d_bar pi :=
        (totalCost_of_offOverhaulCount_zero C c₀ c_d_bar hoff).symm
    _ ≤ totalCost C sched c₀ c_d_bar pi' := isOptimalTotal_iff.mp hopt pi'
    _ ≤ totalCost C sched c₀ c_d pi' := totalCost_monotone_penalty C sched c₀ pi' hcd

/-- When an optimal policy at `c_d_bar` upgrades only during planned overhauls, `minTotalCost` is
constant across all `c_d ≥ c_d_bar`. -/
theorem minTotalCost_eq_of_ge_penalty_of_offOverhaulCount_zero {H : ℝ} {C : ℝ → ℝ}
    {sched : OverhaulSchedule H} {c₀ c_d_bar c_d : ℝ} {pi : UpgradePolicy H}
    (hopt : IsOptimalTotal C sched c₀ c_d_bar pi) (hoff : offOverhaulCount sched pi = 0)
    (hcd : c_d_bar ≤ c_d) :
    minTotalCost C sched c₀ c_d = minTotalCost C sched c₀ c_d_bar := by
  have hopt' := isOptimalTotal_of_ge_penalty_of_offOverhaulCount_zero hopt hoff hcd
  rw [← hopt'.totalCost_eq_minTotalCost, ← hopt.totalCost_eq_minTotalCost,
    totalCost_of_offOverhaulCount_zero C c₀ c_d hoff,
    totalCost_of_offOverhaulCount_zero C c₀ c_d_bar hoff]

/-- Any base-case optimal policy whose upgrade times all coincide with planned overhauls is optimal
for every non-negative penalty `c_d ≥ 0`. -/
theorem isOptimalTotal_of_isOptimalBase_of_offOverhaulCount_zero {H : ℝ} {C : ℝ → ℝ}
    {sched : OverhaulSchedule H} {c₀ c_d : ℝ} {pi : UpgradePolicy H}
    (hopt : IsOptimalBase C c₀ pi) (hoff : offOverhaulCount sched pi = 0) (hcd : 0 ≤ c_d) :
    IsOptimalTotal C sched c₀ c_d pi :=
  isOptimalTotal_of_ge_penalty_of_offOverhaulCount_zero
    (isOptimalTotal_zero_penalty_iff.mpr hopt) hoff hcd

/-- If never upgrading is optimal in the base case, it remains optimal for every non-negative
penalty `c_d ≥ 0`. -/
theorem isOptimalTotal_noUpgrade_of_isOptimalBase {H : ℝ} {C : ℝ → ℝ}
    {sched : OverhaulSchedule H} {c₀ c_d : ℝ} (hH : 0 ≤ H)
    (hopt : IsOptimalBase C c₀ (UpgradePolicy.noUpgrade hH)) (hcd : 0 ≤ c_d) :
    IsOptimalTotal C sched c₀ c_d (UpgradePolicy.noUpgrade hH) :=
  isOptimalTotal_of_isOptimalBase_of_offOverhaulCount_zero hopt
    (offOverhaulCount_noUpgrade sched hH) hcd

/-! ### Section 6.2: Sensitivity to the Overhaul Schedule and Overhaul Count -/

/-- For non-negative penalty `c_d ≥ 0`, the base cost of any policy is at most its total cost. -/
theorem baseCost_le_totalCost {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ)
    {c_d : ℝ} (hcd : 0 ≤ c_d) (pi : UpgradePolicy H) :
    baseCost C c₀ pi ≤ totalCost C sched c₀ c_d pi := by
  rw [totalCost_def]
  have hoff : 0 ≤ (offOverhaulCount sched pi : ℝ) * c_d := by positivity
  linarith

/-- Minimal base-case cost lower-bounds minimal general total cost for any `c_d ≥ 0`. -/
theorem minBaseCost_le_minTotalCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) {c_d : ℝ}
    (hcd : 0 ≤ c_d) :
    minBaseCost H (cycleCost v c_f h k) c₀ ≤
      minTotalCost (cycleCost v c_f h k) sched c₀ c_d := by
  obtain ⟨pi, hopt⟩ := exists_isOptimalTotal hc sched hcd
  exact (minBaseCost_le_baseCost hc pi).trans
    ((baseCost_le_totalCost _ sched c₀ hcd pi).trans_eq hopt.totalCost_eq_minTotalCost)

/-- Whenever a base-case optimal policy aligns all upgrades with planned overhauls, minimal general
total cost attains the base-case lower bound `minBaseCost`. -/
theorem minTotalCost_eq_minBaseCost_of_offOverhaulCount_zero {H : ℝ} {C : ℝ → ℝ}
    {sched : OverhaulSchedule H} {c₀ c_d : ℝ} {pi : UpgradePolicy H}
    (hopt : IsOptimalBase C c₀ pi) (hoff : offOverhaulCount sched pi = 0) (hcd : 0 ≤ c_d) :
    minTotalCost C sched c₀ c_d = minBaseCost H C c₀ := by
  have hopt_tot := isOptimalTotal_of_isOptimalBase_of_offOverhaulCount_zero hopt hoff hcd
  rw [← hopt_tot.totalCost_eq_minTotalCost, totalCost_of_offOverhaulCount_zero C c₀ c_d hoff,
    hopt.baseCost_eq_minBaseCost]

private lemma equidistant_upgradeTime_eq {H : ℝ} (hH : 0 ≤ H) (N : ℕ)
    (n : Fin (UpgradePolicy.equidistant hH N).N) :
    (UpgradePolicy.equidistant hH N).upgradeTime n =
      ((n.1 : ℝ) + 1) * (H / ((N : ℝ) + 1)) := by
  rw [UpgradePolicy.upgradeTime_def]
  rw [Finset.sum_congr rfl fun i _ ↦ UpgradePolicy.equidistant_T hH N i, Finset.sum_const,
    nsmul_eq_mul, card_filter_le_fin n, Nat.cast_add, Nat.cast_one]

private lemma equidistant_overhaulMoment_eq {H : ℝ} (hH : 0 < H) (m : ℕ)
    (j : Fin (OverhaulSchedule.equidistant hH m).m) :
    (OverhaulSchedule.equidistant hH m).overhaulMoment j =
      ((j.1 : ℝ) + 1) * (H / ((m : ℝ) + 1)) := by
  rw [OverhaulSchedule.overhaulMoment_def]
  rw [Finset.sum_congr rfl fun i _ ↦ OverhaulSchedule.equidistant_M hH m i, Finset.sum_const,
    nsmul_eq_mul, card_filter_le_fin j, Nat.cast_add, Nat.cast_one]

/-- Under `m = (N + 1) (r + 1) - 1` equidistant overhauls, all `N` equidistant upgrades occur at
planned overhaul moments. -/
theorem offOverhaulCount_equidistant_mul_eq_zero {H : ℝ} (hH : 0 < H) (N r : ℕ) :
    offOverhaulCount (OverhaulSchedule.equidistant hH ((N + 1) * (r + 1) - 1))
      (UpgradePolicy.equidistant hH.le N) = 0 := by
  rw [offOverhaulCount_eq_zero_iff]
  intro n
  have hn_lt : n.1 < N := by simpa only [UpgradePolicy.equidistant_N] using n.2
  have hpos1 : 1 ≤ (n.1 + 1) * (r + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hpos2 : 1 ≤ (N + 1) * (r + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hj_lt : (n.1 + 1) * (r + 1) - 1 < (N + 1) * (r + 1) - 1 := by
    have hle : (n.1 + 1) * (r + 1) + (r + 1) ≤ (N + 1) * (r + 1) := by
      calc (n.1 + 1) * (r + 1) + (r + 1) = (n.1 + 2) * (r + 1) := by ring
        _ ≤ (N + 1) * (r + 1) := Nat.mul_le_mul_right (r + 1) (by omega)
    omega
  let j : Fin (OverhaulSchedule.equidistant hH ((N + 1) * (r + 1) - 1)).m :=
    ⟨(n.1 + 1) * (r + 1) - 1, by simpa only [OverhaulSchedule.equidistant_m] using hj_lt⟩
  refine ⟨j, ?_⟩
  rw [equidistant_upgradeTime_eq hH.le N n,
    equidistant_overhaulMoment_eq hH ((N + 1) * (r + 1) - 1) j]
  have hj_add : ((j.1 : ℝ) + 1) = ((n.1 : ℝ) + 1) * ((r : ℝ) + 1) := by
    exact_mod_cast Nat.sub_add_cancel hpos1
  have hm_add : (((((N + 1) * (r + 1) - 1 : ℕ) : ℝ)) + 1) = ((N : ℝ) + 1) * ((r : ℝ) + 1) := by
    exact_mod_cast Nat.sub_add_cancel hpos2
  rw [hj_add, hm_add]
  have hr_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
  have hN_ne : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- If `N` equidistant upgrades are optimal in the base case, minimal general total cost equals
`minBaseCost` whenever `m = (N + 1) (r + 1) - 1` equidistant overhauls are planned. -/
theorem minTotalCost_equidistant_eq_minBaseCost_of_mul {H : ℝ} (hH : 0 < H) {C : ℝ → ℝ}
    {c₀ c_d : ℝ} {N : ℕ} (r : ℕ)
    (hopt : IsOptimalBase C c₀ (UpgradePolicy.equidistant hH.le N)) (hcd : 0 ≤ c_d) :
    minTotalCost C (OverhaulSchedule.equidistant hH ((N + 1) * (r + 1) - 1)) c₀ c_d =
      minBaseCost H C c₀ :=
  minTotalCost_eq_minBaseCost_of_offOverhaulCount_zero hopt
    (offOverhaulCount_equidistant_mul_eq_zero hH N r) hcd

/-- Refining an overhaul schedule by preserving all existing overhaul moments can only decrease or
preserve `offOverhaulCount`. -/
theorem offOverhaulCount_le_of_overhaulMoments_subset {H : ℝ} {sched₁ sched₂ : OverhaulSchedule H}
    (hsub : Set.range sched₁.overhaulMoment ⊆ Set.range sched₂.overhaulMoment)
    (pi : UpgradePolicy H) :
    offOverhaulCount sched₂ pi ≤ offOverhaulCount sched₁ pi := by
  classical
  rw [offOverhaulCount_def, offOverhaulCount_def]
  refine Finset.card_le_card fun n hn ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
  intro j₁
  obtain ⟨j₂, hj₂⟩ := hsub ⟨j₁, rfl⟩
  exact hj₂ ▸ hn j₂

/-- Refining an overhaul schedule by preserving all existing overhaul moments never increases the
total cost of any policy when `c_d ≥ 0`. -/
theorem totalCost_le_of_overhaulMoments_subset {H : ℝ} (C : ℝ → ℝ)
    {sched₁ sched₂ : OverhaulSchedule H}
    (hsub : Set.range sched₁.overhaulMoment ⊆ Set.range sched₂.overhaulMoment) (c₀ : ℝ) {c_d : ℝ}
    (hcd : 0 ≤ c_d) (pi : UpgradePolicy H) :
    totalCost C sched₂ c₀ c_d pi ≤ totalCost C sched₁ c₀ c_d pi := by
  rw [totalCost_def, totalCost_def]
  linarith [mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (offOverhaulCount_le_of_overhaulMoments_subset hsub pi)) hcd]

/-- Adding planned overhauls to an existing overhaul plan never increases `minTotalCost` when
`c_d ≥ 0`. -/
theorem minTotalCost_le_of_overhaulMoments_subset {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} {sched₁ sched₂ : OverhaulSchedule H}
    (hsub : Set.range sched₁.overhaulMoment ⊆ Set.range sched₂.overhaulMoment) {c_d : ℝ}
    (hcd : 0 ≤ c_d) :
    minTotalCost (cycleCost v c_f h k) sched₂ c₀ c_d ≤
      minTotalCost (cycleCost v c_f h k) sched₁ c₀ c_d := by
  obtain ⟨pi₁, hopt₁⟩ := exists_isOptimalTotal hc sched₁ hcd
  exact (minTotalCost_le_totalCost hc sched₂ hcd pi₁).trans
    ((totalCost_le_of_overhaulMoments_subset _ hsub c₀ hcd pi₁).trans_eq
      hopt₁.totalCost_eq_minTotalCost)

/-- Linear functionality gap function `max 0 (2 t)` generating quadratic cycle cost `C(T) = T²` on
`[0, ∞)`. -/
noncomputable def equidistantOverhaulExampleGap (t : ℝ) : ℝ := max 0 (2 * t)

/-- Standing cost assumptions for `c₀ = 5`, `v = 0`, `c_f(t) = max 0 (2 t)`, `h = 0`, `k = 0`. -/
theorem equidistantOverhaulExample_costAssumptions :
    CostAssumptions 5 (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0) where
  c₀_pos := by norm_num
  salvage_zero_lt := by norm_num
  salvage_antitone _ _ _ _ _ := le_rfl
  salvage_differentiable := differentiableOn_const 0
  gap_zero := by simp [equidistantOverhaulExampleGap]
  gap_monotone _ _ _ _ hab := max_le_max le_rfl (by linarith)
  rate_nonneg _ _ := le_rfl
  repair_nonneg _ _ := le_rfl
  rate_monotone _ _ _ _ _ := le_rfl
  repair_monotone _ _ _ _ _ := le_rfl

/-- Cycle cost for `equidistantOverhaulExampleGap` evaluates to `T ^ 2` for every `T ≥ 0`. -/
theorem equidistantOverhaulExample_cycleCost {T : ℝ} (hT : 0 ≤ T) :
    cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0) T = T ^ 2 := by
  rw [cycleCost_def]
  have heq : Set.EqOn equidistantOverhaulExampleGap (fun t : ℝ ↦ 2 * t) (Set.uIcc 0 T) := by
    intro t ht; rw [Set.uIcc_of_le hT] at ht; exact max_eq_right (by linarith [ht.1])
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1) * 1) x := (hasDerivAt_id x).pow 2
    convert h1 using 1; ring
  have hcont : Continuous (fun t : ℝ ↦ 2 * t) := by continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
  simp

private lemma equidistantOverhaulExample_sum_sq_ge (pi : UpgradePolicy 6) :
    (36 : ℝ) / ((pi.N : ℝ) + 1) ≤
      ∑ i : Fin (pi.N + 1),
        cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0) (pi.T i) := by
  let s : ℝ := 6 / ((pi.N : ℝ) + 1)
  have hsum := sum_affine_le
    (cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0)) pi
    (-s ^ 2) (2 * s) fun i ↦ by
      rw [equidistantOverhaulExample_cycleCost (pi.nonneg i)]
      nlinarith [sq_nonneg (pi.T i - s)]
  have hlhs : ((pi.N : ℝ) + 1) * (-s ^ 2) + 2 * s * 6 = 36 / ((pi.N : ℝ) + 1) := by
    dsimp only [s]
    have hpos : ((pi.N : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  linarith

private lemma quadratic_cost_ge_22 (N : ℕ) {S : ℝ}
    (hsq : (36 : ℝ) / ((N : ℝ) + 1) ≤ S) : (22 : ℝ) ≤ (N : ℝ) * 5 + S := by
  have h0 : 0 ≤ (36 : ℝ) / ((N : ℝ) + 1) := by positivity
  rcases N with _ | _ | _ | _ | _ | n
  · norm_num at hsq ⊢; linarith
  · norm_num at hsq ⊢; linarith
  · norm_num at hsq ⊢; linarith
  · norm_num at hsq ⊢; linarith
  · norm_num at hsq ⊢; linarith
  · have hn5 : (5 : ℝ) ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 5 n
    linarith

private lemma quadratic_cost_ge_23_of_ne_two {N : ℕ} (hN : N ≠ 2) {S : ℝ}
    (hsq : (36 : ℝ) / ((N : ℝ) + 1) ≤ S) : (23 : ℝ) ≤ (N : ℝ) * 5 + S := by
  have h0 : 0 ≤ (36 : ℝ) / ((N : ℝ) + 1) := by positivity
  rcases N with _ | _ | _ | _ | _ | n
  · norm_num at hsq ⊢; linarith
  · norm_num at hsq ⊢; linarith
  · exact False.elim (hN rfl)
  · norm_num at hsq ⊢; linarith
  · norm_num at hsq ⊢; linarith
  · have hn5 : (5 : ℝ) ≤ ((n + 5 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 5 n
    linarith

private lemma equidistantOverhaulExample_baseCost_ge_22 (pi : UpgradePolicy 6) :
    22 ≤ baseCost (cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0))
      5 pi := by
  rw [baseCost_def]
  exact quadratic_cost_ge_22 pi.N (equidistantOverhaulExample_sum_sq_ge pi)

/-- With `m = 2` equidistant overhauls on `H = 6` (`c₀ = 5`, `c_d = 10`), minimal total cost is
`22`. -/
theorem equidistantOverhaulExample_minTotalCost_two :
    minTotalCost (cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0))
      (OverhaulSchedule.equidistant (by norm_num : (0 : ℝ) < 6) 2) 5 10 = 22 := by
  let C := cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0)
  let hH : (0 : ℝ) < 6 := by norm_num
  let sched₂ := OverhaulSchedule.equidistant hH 2
  let pi₂ := UpgradePolicy.equidistant hH.le 2
  have hoff : offOverhaulCount sched₂ pi₂ = 0 := by
    simpa using offOverhaulCount_equidistant_mul_eq_zero hH 2 0
  have hval : totalCost C sched₂ 5 10 pi₂ = 22 := by
    rw [totalCost_of_offOverhaulCount_zero C 5 10 hoff, baseCost_equidistant,
      equidistantBaseCost_def]
    have hdiv : (6 : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 := by norm_num
    rw [hdiv]
    dsimp only [C]
    rw [equidistantOverhaulExample_cycleCost (by norm_num)]; norm_num
  have hopt : IsOptimalTotal C sched₂ 5 10 pi₂ := by
    rw [isOptimalTotal_iff]
    intro pi'
    rw [hval]
    exact (equidistantOverhaulExample_baseCost_ge_22 pi').trans
      (baseCost_le_totalCost C sched₂ 5 (by norm_num) pi')
  exact hopt.totalCost_eq_minTotalCost.symm.trans hval

/-- With `m = 3` equidistant overhauls on `H = 6` (`c₀ = 5`, `c_d = 10`), minimal total cost is
`23`. -/
theorem equidistantOverhaulExample_minTotalCost_three :
    minTotalCost (cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0))
      (OverhaulSchedule.equidistant (by norm_num : (0 : ℝ) < 6) 3) 5 10 = 23 := by
  let C := cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0)
  let hH : (0 : ℝ) < 6 := by norm_num
  let sched₃ := OverhaulSchedule.equidistant hH 3
  let pi₁ := UpgradePolicy.equidistant hH.le 1
  have hoff1 : offOverhaulCount sched₃ pi₁ = 0 := by
    simpa using offOverhaulCount_equidistant_mul_eq_zero hH 1 1
  have hval1 : totalCost C sched₃ 5 10 pi₁ = 23 := by
    rw [totalCost_of_offOverhaulCount_zero C 5 10 hoff1, baseCost_equidistant,
      equidistantBaseCost_def]
    have hdiv : (6 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 3 := by norm_num
    rw [hdiv]; dsimp only [C]
    rw [equidistantOverhaulExample_cycleCost (by norm_num)]; norm_num
  have hopt : IsOptimalTotal C sched₃ 5 10 pi₁ := by
    rw [isOptimalTotal_iff]
    intro pi'
    rw [hval1]
    rcases Nat.eq_zero_or_pos (offOverhaulCount sched₃ pi') with hoff0 | hoff_pos
    · by_cases hN2 : pi'.N = 2
      · rw [totalCost_of_offOverhaulCount_zero C 5 10 hoff0, baseCost_def]
        obtain ⟨j₀, hj₀⟩ := (offOverhaulCount_eq_zero_iff sched₃ pi').mp hoff0 ⟨0, by omega⟩
        obtain ⟨j₁, hj₁⟩ := (offOverhaulCount_eq_zero_iff sched₃ pi').mp hoff0 ⟨1, by omega⟩
        have hu₀ : pi'.upgradeTime ⟨0, by omega⟩ = pi'.T ⟨0, by omega⟩ := by
          rw [UpgradePolicy.upgradeTime_def]
          have hflt : Finset.univ.filter (fun i : Fin (pi'.N + 1) ↦ i.1 ≤ 0) =
              {⟨0, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hflt, Finset.sum_singleton]
        have hu₁ : pi'.upgradeTime ⟨1, by omega⟩ =
            pi'.T ⟨0, by omega⟩ + pi'.T ⟨1, by omega⟩ := by
          rw [UpgradePolicy.upgradeTime_def]
          have hflt : Finset.univ.filter (fun i : Fin (pi'.N + 1) ↦ i.1 ≤ 1) =
              {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]; omega
          rw [hflt, Finset.sum_pair (by intro h; rw [Fin.ext_iff] at h; simp at h)]
        set t₀ := pi'.T ⟨0, by omega⟩
        set t₁ := pi'.T ⟨1, by omega⟩
        set t₂ := pi'.T ⟨2, by omega⟩
        have hsum3 : t₀ + t₁ + t₂ = 6 := by
          have htot := pi'.sum_eq
          have hbij : ∑ i : Fin (pi'.N + 1), pi'.T i = ∑ k : Fin 3, pi'.T ⟨k.1, by omega⟩ :=
            Fintype.sum_equiv (Fin.castOrderIso (by omega : pi'.N + 1 = 3)).toEquiv _ _
              fun _ ↦ rfl
          rw [hbij, Fin.sum_univ_three] at htot; exact htot
        have hCsum : ∑ i : Fin (pi'.N + 1), C (pi'.T i) = t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2 := by
          have hbij : ∑ i : Fin (pi'.N + 1), C (pi'.T i) =
              ∑ k : Fin 3, C (pi'.T ⟨k.1, by omega⟩) :=
            Fintype.sum_equiv (Fin.castOrderIso (by omega : pi'.N + 1 = 3)).toEquiv _ _
              fun _ ↦ rfl
          rw [hbij, Fin.sum_univ_three]
          dsimp only [C]
          rw [equidistantOverhaulExample_cycleCost (pi'.nonneg _),
            equidistantOverhaulExample_cycleCost (pi'.nonneg _),
            equidistantOverhaulExample_cycleCost (pi'.nonneg _)]
          rfl
        rw [hu₀, equidistant_overhaulMoment_eq hH 3 j₀] at hj₀
        rw [hu₁, equidistant_overhaulMoment_eq hH 3 j₁] at hj₁
        have ht₁0 : 0 ≤ t₁ := pi'.nonneg ⟨1, by omega⟩
        have hN_cast : (pi'.N : ℝ) = 2 := by exact_mod_cast hN2
        rw [hCsum, hN_cast]
        have hj₀_lt : j₀.1 < 3 := by simpa [sched₃] using j₀.2
        have hj₁_lt : j₁.1 < 3 := by simpa [sched₃] using j₁.2
        rcases (by omega : j₀.1 = 0 ∨ j₀.1 = 1 ∨ j₀.1 = 2) with h0 | h0 | h0 <;>
          rcases (by omega : j₁.1 = 0 ∨ j₁.1 = 1 ∨ j₁.1 = 2) with h1 | h1 | h1 <;>
          (rw [h0] at hj₀; rw [h1] at hj₁; norm_num at hj₀ hj₁ ⊢; nlinarith)
      · have hbase : 23 ≤ baseCost C 5 pi' := by
          rw [baseCost_def]
          exact quadratic_cost_ge_23_of_ne_two hN2 (equidistantOverhaulExample_sum_sq_ge pi')
        exact hbase.trans (baseCost_le_totalCost C sched₃ 5 (by norm_num) pi')
    · rw [totalCost_def]
      have hoff1' : (1 : ℝ) ≤ (offOverhaulCount sched₃ pi' : ℝ) := by exact_mod_cast hoff_pos
      have hbase22 : 22 ≤ baseCost C 5 pi' := equidistantOverhaulExample_baseCost_ge_22 pi'
      nlinarith
  exact hopt.totalCost_eq_minTotalCost.symm.trans hval1

/-- Increasing equidistant overhauls from `m = 2` to `m = 3` on `H = 6` strictly increases
`minTotalCost` (`22 < 23`). -/
theorem equidistantOverhaulExample_strict_increase :
    minTotalCost (cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0))
      (OverhaulSchedule.equidistant (by norm_num : (0 : ℝ) < 6) 2) 5 10 <
    minTotalCost (cycleCost (fun _ ↦ 0) equidistantOverhaulExampleGap (fun _ ↦ 0) (fun _ ↦ 0))
      (OverhaulSchedule.equidistant (by norm_num : (0 : ℝ) < 6) 3) 5 10 := by
  rw [equidistantOverhaulExample_minTotalCost_two, equidistantOverhaulExample_minTotalCost_three]
  norm_num

/-- Increasing the count `m` of equidistant overhauls to `m + 1` can strictly increase minimal
total cost under genuine standing cost assumptions. -/
theorem exists_equidistant_overhaul_cost_increase :
    ∃ (H c₀ c_d : ℝ) (hH : 0 < H) (v c_f h k : ℝ → ℝ) (m : ℕ),
      CostAssumptions c₀ v c_f h k ∧ 0 ≤ c_d ∧
        minTotalCost (cycleCost v c_f h k) (OverhaulSchedule.equidistant hH m) c₀ c_d <
          minTotalCost (cycleCost v c_f h k) (OverhaulSchedule.equidistant hH (m + 1)) c₀ c_d :=
  ⟨6, 5, 10, by norm_num, fun _ ↦ 0, equidistantOverhaulExampleGap, fun _ ↦ 0, fun _ ↦ 0, 2,
    equidistantOverhaulExample_costAssumptions, by norm_num,
    equidistantOverhaulExample_strict_increase⟩

/-! ### Section 6.3: Sensitivity to the Upgrade Price `c₀` -/

/-- As the upgrade purchase price strictly increases from `c₀₁` to `c₀₂`, the number of upgrades in
any optimal general policy cannot increase. -/
theorem numUpgrades_le_of_lt_price {H : ℝ} {C : ℝ → ℝ} {sched : OverhaulSchedule H}
    {c₀₁ c₀₂ c_d : ℝ} (hc₀ : c₀₁ < c₀₂) {pi₁ pi₂ : UpgradePolicy H}
    (hopt₁ : IsOptimalTotal C sched c₀₁ c_d pi₁) (hopt₂ : IsOptimalTotal C sched c₀₂ c_d pi₂) :
    pi₂.N ≤ pi₁.N := by
  have h1 := isOptimalTotal_iff.mp hopt₁ pi₂
  have h2 := isOptimalTotal_iff.mp hopt₂ pi₁
  rw [totalCost_def, totalCost_def, baseCost_def, baseCost_def] at h1 h2
  exact Nat.cast_le.mp (by nlinarith : (pi₂.N : ℝ) ≤ _)

/-- As the upgrade purchase price strictly increases from `c₀₁` to `c₀₂`, the number of upgrades in
any base-case optimal policy cannot increase. -/
theorem numUpgrades_le_of_lt_price_base {H : ℝ} {C : ℝ → ℝ} {c₀₁ c₀₂ : ℝ} (hc₀ : c₀₁ < c₀₂)
    {pi₁ pi₂ : UpgradePolicy H} (hopt₁ : IsOptimalBase C c₀₁ pi₁)
    (hopt₂ : IsOptimalBase C c₀₂ pi₂) :
    pi₂.N ≤ pi₁.N := by
  have h1 := isOptimalBase_iff.mp hopt₁ pi₂
  have h2 := isOptimalBase_iff.mp hopt₂ pi₁
  rw [baseCost_def, baseCost_def] at h1 h2
  exact Nat.cast_le.mp (by nlinarith : (pi₂.N : ℝ) ≤ _)

/-- Any family of general optimal policies over a price domain `S` has non-increasing upgrade count
`N` on `S`. -/
theorem antitoneOn_numUpgrades_of_isOptimalTotal {H : ℝ} {C : ℝ → ℝ} {sched : OverhaulSchedule H}
    {c_d : ℝ} {S : Set ℝ} {pi : ℝ → UpgradePolicy H}
    (hopt : ∀ c₀ ∈ S, IsOptimalTotal C sched c₀ c_d (pi c₀)) :
    AntitoneOn (fun c₀ ↦ (pi c₀).N) S := by
  intro c₁ hc₁ c₂ hc₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact numUpgrades_le_of_lt_price hlt (hopt c₁ hc₁) (hopt c₂ hc₂)

/-- Any family of base-case optimal policies over a price domain `S` has non-increasing upgrade
count `N` on `S`. -/
theorem antitoneOn_numUpgrades_of_isOptimalBase {H : ℝ} {C : ℝ → ℝ} {S : Set ℝ}
    {pi : ℝ → UpgradePolicy H} (hopt : ∀ c₀ ∈ S, IsOptimalBase C c₀ (pi c₀)) :
    AntitoneOn (fun c₀ ↦ (pi c₀).N) S := by
  intro c₁ hc₁ c₂ hc₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact numUpgrades_le_of_lt_price_base hlt (hopt c₁ hc₁) (hopt c₂ hc₂)

private lemma costAssumptions_of_mem_Ioi {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hv_anti : AntitoneOn v (Set.Ici 0)) (hv_diff : DifferentiableOn ℝ v (Set.Ici 0))
    (hcf : FunctionalityGapAssumptions c_f) (hfk : FailureCostAssumptions h k)
    (hc₀ : c₀ ∈ Set.Ioi (max 0 (v 0))) :
    CostAssumptions c₀ v c_f h k := by
  obtain ⟨hc₀_pos, hv0_lt⟩ := max_lt_iff.mp (Set.mem_Ioi.mp hc₀)
  exact ⟨⟨hc₀_pos, hv0_lt, hv_anti, hv_diff⟩, hcf, hfk⟩

/-- Across the admissible price region `c₀ > max 0 (v 0)`, there exists a price-indexed family of
optimal policies whose upgrade count `N` is non-increasing in `c₀`. -/
theorem exists_optimal_family_antitone_numUpgrades {v c_f h k : ℝ → ℝ}
    (hv_anti : AntitoneOn v (Set.Ici 0)) (hv_diff : DifferentiableOn ℝ v (Set.Ici 0))
    (hcf : FunctionalityGapAssumptions c_f) (hfk : FailureCostAssumptions h k) {H : ℝ}
    (sched : OverhaulSchedule H) {c_d : ℝ} (hcd : 0 ≤ c_d) :
    ∃ pi : ℝ → UpgradePolicy H,
      (∀ c₀ ∈ Set.Ioi (max 0 (v 0)),
        IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d (pi c₀)) ∧
      AntitoneOn (fun c₀ ↦ (pi c₀).N) (Set.Ioi (max 0 (v 0))) := by
  classical
  have hex : ∀ c₀ : ℝ, ∃ p : UpgradePolicy H,
      c₀ ∈ Set.Ioi (max 0 (v 0)) → IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d p :=
    fun c₀ ↦
      if hc₀ : c₀ ∈ Set.Ioi (max 0 (v 0)) then
        let ⟨p, hp⟩ := exists_isOptimalTotal
          (costAssumptions_of_mem_Ioi hv_anti hv_diff hcf hfk hc₀) sched hcd
        ⟨p, fun _ ↦ hp⟩
      else ⟨UpgradePolicy.noUpgrade sched.horizon_pos.le, fun h ↦ False.elim (hc₀ h)⟩
  choose pi hpi using hex
  exact ⟨pi, hpi, antitoneOn_numUpgrades_of_isOptimalTotal hpi⟩

/-- Minimal total cost `minTotalCost` is non-decreasing in the upgrade price `c₀` on
`(max 0 (v 0), ∞)`. -/
theorem monotoneOn_minTotalCost_price {v c_f h k : ℝ → ℝ}
    (hv_anti : AntitoneOn v (Set.Ici 0)) (hv_diff : DifferentiableOn ℝ v (Set.Ici 0))
    (hcf : FunctionalityGapAssumptions c_f) (hfk : FailureCostAssumptions h k) {H : ℝ}
    (sched : OverhaulSchedule H) {c_d : ℝ} (hcd : 0 ≤ c_d) :
    MonotoneOn (fun c₀ ↦ minTotalCost (cycleCost v c_f h k) sched c₀ c_d)
      (Set.Ioi (max 0 (v 0))) := by
  intro c₁ hc₁ c₂ hc₂ hle
  have hca₁ := costAssumptions_of_mem_Ioi hv_anti hv_diff hcf hfk hc₁
  have hca₂ := costAssumptions_of_mem_Ioi hv_anti hv_diff hcf hfk hc₂
  obtain ⟨pi₂, hopt₂⟩ := exists_isOptimalTotal hca₂ sched hcd
  refine (minTotalCost_le_totalCost hca₁ sched hcd pi₂).trans ?_
  dsimp only
  rw [← hopt₂.totalCost_eq_minTotalCost, totalCost_def, totalCost_def, baseCost_def, baseCost_def]
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg pi₂.N)]

/-- Minimal total cost `minTotalCost` is concave in `c₀` on `(max 0 (v 0), ∞)`. -/
theorem concaveOn_minTotalCost_price {v c_f h k : ℝ → ℝ}
    (hv_anti : AntitoneOn v (Set.Ici 0)) (hv_diff : DifferentiableOn ℝ v (Set.Ici 0))
    (hcf : FunctionalityGapAssumptions c_f) (hfk : FailureCostAssumptions h k) {H : ℝ}
    (sched : OverhaulSchedule H) {c_d : ℝ} (hcd : 0 ≤ c_d) :
    ConcaveOn ℝ (Set.Ioi (max 0 (v 0)))
      (fun c₀ ↦ minTotalCost (cycleCost v c_f h k) sched c₀ c_d) := by
  refine ⟨convex_Ioi _, fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a * c₁ + b * c₂ ∈ Set.Ioi (max 0 (v 0)) :=
    (convex_Ioi (max 0 (v 0))) hc₁ hc₂ ha hb hab
  have hca₁ := costAssumptions_of_mem_Ioi hv_anti hv_diff hcf hfk hc₁
  have hca₂ := costAssumptions_of_mem_Ioi hv_anti hv_diff hcf hfk hc₂
  have hca := costAssumptions_of_mem_Ioi hv_anti hv_diff hcf hfk hcomb
  obtain ⟨pi, hopt⟩ := exists_isOptimalTotal hca sched hcd
  have hle1 := minTotalCost_le_totalCost hca₁ sched hcd pi
  have hle2 := minTotalCost_le_totalCost hca₂ sched hcd pi
  have haff : totalCost (cycleCost v c_f h k) sched (a * c₁ + b * c₂) c_d pi =
      a * totalCost (cycleCost v c_f h k) sched c₁ c_d pi +
        b * totalCost (cycleCost v c_f h k) sched c₂ c_d pi := by
    rw [totalCost_def, totalCost_def, totalCost_def, baseCost_def, baseCost_def, baseCost_def]
    set R := (offOverhaulCount sched pi : ℝ) * c_d + ∑ i, cycleCost v c_f h k (pi.T i)
    have hR : R = (a + b) * R := by rw [hab, one_mul]
    linarith
  dsimp only [smul_eq_mul]
  rw [← hopt.totalCost_eq_minTotalCost, haff]
  nlinarith

/-! ### Section 6.4: Post-Threshold Cycle-Cost Linearization and Repaired Optimality Transfer -/

/-- Alternate cycle cost coinciding with `C` strictly below `z` and linearized as
`C(z) + (t - z) C'(z)` for `t ≥ z`. -/
noncomputable def linearizedCycleCost (C : ℝ → ℝ) (z t : ℝ) : ℝ := by
  classical
  exact if t < z then C t else C z + (t - z) * deriv C z

/-- Definitional unfolding of `linearizedCycleCost` under a `Decidable (t < z)` instance. -/
theorem linearizedCycleCost_def (C : ℝ → ℝ) (z t : ℝ) [Decidable (t < z)] :
    linearizedCycleCost C z t = if t < z then C t else C z + (t - z) * deriv C z := by
  dsimp [linearizedCycleCost]; congr

/-- At the linearization point `t = z`, `linearizedCycleCost C z z` equals `C z`. -/
@[simp]
theorem linearizedCycleCost_at (C : ℝ → ℝ) (z : ℝ) :
    linearizedCycleCost C z z = C z := by
  classical rw [linearizedCycleCost_def]; simp

/-- Below `z`, `linearizedCycleCost C z t` equals `C t`. -/
theorem linearizedCycleCost_of_lt (C : ℝ → ℝ) {z t : ℝ} (h : t < z) :
    linearizedCycleCost C z t = C t := by
  classical rw [linearizedCycleCost_def]; split_ifs; rfl

/-- At or below `z`, `linearizedCycleCost C z t` equals `C t`. -/
theorem linearizedCycleCost_of_le (C : ℝ → ℝ) {z t : ℝ} (h : t ≤ z) :
    linearizedCycleCost C z t = C t := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact linearizedCycleCost_of_lt C hlt
  · exact linearizedCycleCost_at C t

/-- From `z` onward, `linearizedCycleCost C z t` equals the tangent line
`C z + (t - z) deriv C z`. -/
theorem linearizedCycleCost_of_ge (C : ℝ → ℝ) {z t : ℝ} (h : z ≤ t) :
    linearizedCycleCost C z t = C z + (t - z) * deriv C z := by
  classical
  rw [linearizedCycleCost_def]
  split_ifs with hlt
  · exfalso; linarith
  · rfl

/-- Base-case specialization of post-threshold linearization optimality transfer under the tangent
lower bound on `[z, H]`. -/
theorem isOptimalBase_of_linearized_after_z {H : ℝ} {C : ℝ → ℝ} {c₀ z : ℝ}
    (htan : ∀ t ∈ Set.Icc z H, C z + (t - z) * deriv C z ≤ C t) {pi : UpgradePolicy H}
    (hopt : IsOptimalBase (linearizedCycleCost C z) c₀ pi)
    (hpi : ∀ i : Fin (pi.N + 1), pi.T i ≤ z) :
    IsOptimalBase C c₀ pi := by
  rw [isOptimalBase_iff]
  intro pi'
  have heq_pi : baseCost C c₀ pi = baseCost (linearizedCycleCost C z) c₀ pi := by
    rw [baseCost_def, baseCost_def]
    rw [Finset.sum_congr rfl fun i _ ↦ (linearizedCycleCost_of_le C (hpi i)).symm]
  have hle_pi' : baseCost (linearizedCycleCost C z) c₀ pi' ≤ baseCost C c₀ pi' := by
    rw [baseCost_def, baseCost_def]
    have hsum : ∑ i : Fin (pi'.N + 1), linearizedCycleCost C z (pi'.T i) ≤
        ∑ i : Fin (pi'.N + 1), C (pi'.T i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases lt_or_ge (pi'.T i) z with hlt | hge
      · rw [linearizedCycleCost_of_lt C hlt]
      · rw [linearizedCycleCost_of_ge C hge]; exact htan (pi'.T i) ⟨hge, pi'.T_le_horizon i⟩
    linarith
  exact (heq_pi.trans_le (isOptimalBase_iff.mp hopt pi')).trans hle_pi'

/-- If the tangent line at `z` lower-bounds `C` on `[z, H]`, then any policy optimal for
`linearizedCycleCost C z` whose cycle durations are all at most `z` is also optimal for `C`. -/
theorem isOptimalTotal_of_linearized_after_z {H : ℝ} {C : ℝ → ℝ} {sched : OverhaulSchedule H}
    {c₀ c_d z : ℝ} (htan : ∀ t ∈ Set.Icc z H, C z + (t - z) * deriv C z ≤ C t)
    {pi : UpgradePolicy H} (hopt : IsOptimalTotal (linearizedCycleCost C z) sched c₀ c_d pi)
    (hpi : ∀ i : Fin (pi.N + 1), pi.T i ≤ z) :
    IsOptimalTotal C sched c₀ c_d pi := by
  rw [isOptimalTotal_iff]
  intro pi'
  have heq_pi : baseCost C c₀ pi = baseCost (linearizedCycleCost C z) c₀ pi := by
    rw [baseCost_def, baseCost_def]
    rw [Finset.sum_congr rfl fun i _ ↦ (linearizedCycleCost_of_le C (hpi i)).symm]
  have hle_pi' : baseCost (linearizedCycleCost C z) c₀ pi' ≤ baseCost C c₀ pi' := by
    rw [baseCost_def, baseCost_def]
    have hsum : ∑ i : Fin (pi'.N + 1), linearizedCycleCost C z (pi'.T i) ≤
        ∑ i : Fin (pi'.N + 1), C (pi'.T i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rcases lt_or_ge (pi'.T i) z with hlt | hge
      · rw [linearizedCycleCost_of_lt C hlt]
      · rw [linearizedCycleCost_of_ge C hge]; exact htan (pi'.T i) ⟨hge, pi'.T_le_horizon i⟩
    linarith
  have htot := isOptimalTotal_iff.mp hopt pi'
  rw [totalCost_def, totalCost_def] at htot ⊢
  linarith

private lemma tangent_le_of_convexOn_Icc {C : ℝ → ℝ} {z H : ℝ} (hdiff : DifferentiableAt ℝ C z)
    (hconv : ConvexOn ℝ (Set.Icc z H) C) :
    ∀ t ∈ Set.Icc z H, C z + (t - z) * deriv C z ≤ C t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hzt
  · simp
  · have hslope := hconv.deriv_le_slope ⟨le_rfl, hzt.le.trans ht.2⟩ ht hzt hdiff
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hzt)] at hslope
    linarith

/-- When `cycleCost v c_f h k` is differentiable at `z` and convex on `[z, H]`, any policy optimal
for the post-`z` linearized cycle cost whose cycle lengths are at most `z` is optimal for the
original cycle cost. -/
theorem isOptimalTotal_of_linearized_after_z_of_convexOn {v c_f h k : ℝ → ℝ} {H : ℝ}
    {sched : OverhaulSchedule H} {c₀ c_d z : ℝ}
    (hdiff : DifferentiableAt ℝ (cycleCost v c_f h k) z)
    (hconv : ConvexOn ℝ (Set.Icc z H) (cycleCost v c_f h k)) {pi : UpgradePolicy H}
    (hopt : IsOptimalTotal (linearizedCycleCost (cycleCost v c_f h k) z) sched c₀ c_d pi)
    (hpi : ∀ i : Fin (pi.N + 1), pi.T i ≤ z) :
    IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d pi :=
  isOptimalTotal_of_linearized_after_z (tangent_le_of_convexOn_Icc hdiff hconv) hopt hpi

/-- Under the standing cost assumptions, continuity of `c_f`, `h`, `k` at `z > 0`, and concavity of
`v` on `[z, H]`, any policy optimal for the post-`z` linearized cycle cost with all cycles `≤ z` is
optimal for the original cycle cost. -/
theorem isOptimalTotal_of_linearized_after_z_of_salvage_concave {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} {sched : OverhaulSchedule H} {c_d z : ℝ}
    (hz : 0 < z) (hcf_cont : ContinuousAt c_f z) (hh_cont : ContinuousAt h z)
    (hk_cont : ContinuousAt k z) (hv_conc : ConcaveOn ℝ (Set.Icc z H) v) {pi : UpgradePolicy H}
    (hopt : IsOptimalTotal (linearizedCycleCost (cycleCost v c_f h k) z) sched c₀ c_d pi)
    (hpi : ∀ i : Fin (pi.N + 1), pi.T i ≤ z) :
    IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d pi := by
  have hdiff := (hasDerivAt_cycleCost hc hz hcf_cont hh_cont hk_cont).differentiableAt
  have hconv : ConvexOn ℝ (Set.Icc z H) (cycleCost v c_f h k) := by
    have h1 : ConvexOn ℝ (Set.Icc z H) (fun T ↦ -v T) := hv_conc.neg
    have hsub : Set.Icc z H ⊆ Set.Ici 0 := fun t ht ↦ Set.mem_Ici.mpr (hz.le.trans ht.1)
    have hsum := h1.add <|
      (convexOn_cycleIntegral hc.toFunctionalityGapAssumptions hc.toFailureCostAssumptions).subset
        hsub (convex_Icc z H)
    convert hsum using 1
    ext T; rw [cycleCost_def]; dsimp only [Pi.add_apply]; ring
  exact isOptimalTotal_of_linearized_after_z_of_convexOn hdiff hconv hopt hpi

/-- If `C` is convex on `[0, z]` and differentiable at `z ≥ 0`, then `linearizedCycleCost C z` is
convex on the entire horizon `[0, H]`. -/
theorem convexOn_linearizedCycleCost {C : ℝ → ℝ} {z H : ℝ} (hz : 0 ≤ z)
    (hconv : ConvexOn ℝ (Set.Icc 0 z) C) (hdiff : DifferentiableAt ℝ C z) :
    ConvexOn ℝ (Set.Icc 0 H) (linearizedCycleCost C z) := by
  refine convexOn_of_slope_mono_adjacent (convex_Icc 0 H) fun {x y w} hx _ hxy hyw ↦ ?_
  have hxy_pos : 0 < y - x := sub_pos.mpr hxy
  have hyw_pos : 0 < w - y := sub_pos.mpr hyw
  have hy0 : 0 ≤ y := hx.1.trans hxy.le
  by_cases hwz : w ≤ z
  · rw [linearizedCycleCost_of_le C (hxy.le.trans (hyw.le.trans hwz)),
      linearizedCycleCost_of_le C (hyw.le.trans hwz), linearizedCycleCost_of_le C hwz]
    have hsec := hconv.secant_mono ⟨hy0, hyw.le.trans hwz⟩ ⟨hx.1, (hxy.trans hyw).le.trans hwz⟩
      ⟨hy0.trans hyw.le, hwz⟩ hxy.ne hyw.ne' (hxy.trans hyw).le
    have hswap : (C x - C y) / (x - y) = (C y - C x) / (y - x) := by
      have : x - y ≠ 0 := sub_ne_zero.mpr hxy.ne; field_simp; ring
    linarith
  · push Not at hwz
    by_cases hzx : z ≤ x
    · rw [linearizedCycleCost_of_ge C hzx, linearizedCycleCost_of_ge C (hzx.trans hxy.le),
        linearizedCycleCost_of_ge C (hzx.trans (hxy.trans hyw).le)]
      have h1 : (C z + (y - z) * deriv C z - (C z + (x - z) * deriv C z)) / (y - x) =
          deriv C z := by field_simp; ring
      have h2 : (C z + (w - z) * deriv C z - (C z + (y - z) * deriv C z)) / (w - y) =
          deriv C z := by field_simp; ring
      linarith
    · push Not at hzx
      have hx_mem : x ∈ Set.Icc 0 z := ⟨hx.1, hzx.le⟩
      have hz_mem : z ∈ Set.Icc 0 z := ⟨hz, le_rfl⟩
      by_cases hzy : z ≤ y
      · rw [linearizedCycleCost_of_lt C hzx, linearizedCycleCost_of_ge C hzy,
          linearizedCycleCost_of_ge C hwz.le]
        have hsl_xz : (C z - C x) / (z - x) ≤ deriv C z := by
          simpa [slope_def_field] using hconv.slope_le_deriv hx_mem hz_mem hzx hdiff
        have hcz : C z - C x ≤ deriv C z * (z - x) := (div_le_iff₀ (sub_pos.mpr hzx)).mp hsl_xz
        have h2 : (C z + (w - z) * deriv C z - (C z + (y - z) * deriv C z)) / (w - y) =
            deriv C z := by field_simp; ring
        rw [h2, div_le_iff₀ hxy_pos]; nlinarith
      · push Not at hzy
        rw [linearizedCycleCost_of_lt C hzx, linearizedCycleCost_of_lt C hzy,
          linearizedCycleCost_of_ge C hwz.le]
        have hy_mem : y ∈ Set.Icc 0 z := ⟨hy0, hzy.le⟩
        have hsl_xy_yz : (C y - C x) / (y - x) ≤ (C z - C y) / (z - y) := by
          have hsec := hconv.secant_mono hy_mem hx_mem hz_mem hxy.ne hzy.ne' hzx.le
          have hswap : (C x - C y) / (x - y) = (C y - C x) / (y - x) := by
            have : x - y ≠ 0 := sub_ne_zero.mpr hxy.ne; field_simp; ring
          linarith
        have hsl_yz_d : (C z - C y) / (z - y) ≤ deriv C z := by
          simpa [slope_def_field] using hconv.slope_le_deriv hy_mem hz_mem hzy hdiff
        have hmul : (w - z) * ((C z - C y) / (z - y)) ≤ (w - z) * deriv C z :=
          mul_le_mul_of_nonneg_left hsl_yz_d (sub_nonneg.mpr hwz.le)
        have hid : (z - y) * ((C z - C y) / (z - y)) = C z - C y :=
          mul_div_cancel₀ _ (sub_pos.mpr hzy).ne'
        exact hsl_xy_yz.trans ((le_div_iff₀ hyw_pos).mpr (by linarith))

/-! ### Smooth Counterexample to Unamended Post-Threshold Linearization -/

/-- Smooth salvage value function equal to `0` on `(-∞, 0]`, `-t³` on `(0, 1]`, `(2 - t)³ - 2` on
`(1, 2]`, and `-2` on `(2, ∞)`. -/
noncomputable def lem67CounterexampleSalvage (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 0 then 0 else if t ≤ 1 then -t ^ 3 else if t ≤ 2 then (2 - t) ^ 3 - 2 else -2

private noncomputable def lem67CounterexampleSalvageDeriv (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 0 then 0 else if t ≤ 1 then -3 * t ^ 2 else if t ≤ 2 then -3 * (2 - t) ^ 2 else 0

private lemma lem67Salvage_le_zero {x : ℝ} (hx : x ≤ 0) : lem67CounterexampleSalvage x = 0 := by
  dsimp [lem67CounterexampleSalvage]; split_ifs; linarith

private lemma lem67Salvage_Icc_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    lem67CounterexampleSalvage x = -x ^ 3 := by
  dsimp [lem67CounterexampleSalvage]; split_ifs with h0
  · have hx : x = 0 := le_antisymm h0 hx0; subst hx; norm_num
  · rfl

private lemma lem67Salvage_Icc_one_two {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    lem67CounterexampleSalvage x = (2 - x) ^ 3 - 2 := by
  dsimp [lem67CounterexampleSalvage]; split_ifs with h0 h1
  · linarith
  · have hx : x = 1 := le_antisymm h1 hx1; subst hx; norm_num
  · rfl

private lemma lem67Salvage_ge_two {x : ℝ} (hx2 : 2 ≤ x) : lem67CounterexampleSalvage x = -2 := by
  dsimp [lem67CounterexampleSalvage]; split_ifs with h0 h1 h2
  · linarith
  · linarith
  · have hx : x = 2 := le_antisymm h2 hx2; subst hx; norm_num
  · rfl

private lemma hasDerivAt_of_piecewise_glue {f g₁ g₂ : ℝ → ℝ} {a b c L : ℝ}
    (hab : a < b) (hbc : b < c) (hg₁ : HasDerivAt g₁ L b) (hg₂ : HasDerivAt g₂ L b)
    (hleft_eq : ∀ x ∈ Set.Ioc a b, f x = g₁ x) (hright_eq : ∀ x ∈ Set.Ico b c, f x = g₂ x) :
    HasDerivAt f L b := by
  have hm1 : Set.Ioc a b ∈ nhdsWithin b (Set.Iic b) :=
    mem_nhdsWithin.mpr ⟨Set.Ioi a, isOpen_Ioi, hab, fun _ hx ↦ ⟨hx.1, hx.2⟩⟩
  have hm2 : Set.Ico b c ∈ nhdsWithin b (Set.Ici b) :=
    mem_nhdsWithin.mpr ⟨Set.Iio c, isOpen_Iio, hbc, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hleft : HasDerivWithinAt f L (Set.Iic b) b :=
    hg₁.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventually_of_mem hm1 hleft_eq)
      (hleft_eq b ⟨hab, le_rfl⟩)
  have hright : HasDerivWithinAt f L (Set.Ici b) b :=
    hg₂.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventually_of_mem hm2 hright_eq)
      (hright_eq b ⟨le_rfl, hbc⟩)
  have hunion := hleft.union hright
  rw [Set.Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

private lemma hasDerivAt_neg_cube (x : ℝ) : HasDerivAt (fun u : ℝ ↦ -u ^ 3) (-3 * x ^ 2) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 3) (-(3 * x ^ (3 - 1) * 1)) x :=
    ((hasDerivAt_id x).pow 3).neg
  convert h1 using 1; ring

private lemma hasDerivAt_shifted_cube (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (2 - u) ^ 3 - 2) (-3 * (2 - x) ^ 2) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 2 - u) (0 - 1) x :=
    (hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)
  have h2 : HasDerivAt (fun u : ℝ ↦ (2 - u) ^ 3 - 2) (3 * (2 - x) ^ (3 - 1) * (0 - 1)) x :=
    (h1.pow 3).sub_const 2
  convert h2 using 1; ring

private lemma hasDerivAt_lem67CounterexampleSalvage (t : ℝ) :
    HasDerivAt lem67CounterexampleSalvage (lem67CounterexampleSalvageDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0_gt
  · have hval : lem67CounterexampleSalvageDeriv t = 0 := by
      dsimp [lem67CounterexampleSalvageDeriv]; split_ifs <;> linarith
    rw [hval]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with x hx using lem67Salvage_le_zero (Set.mem_Iio.mp hx).le
  · have hval : lem67CounterexampleSalvageDeriv 0 = 0 := by
      dsimp [lem67CounterexampleSalvageDeriv]; norm_num
    rw [hval]
    have hd0 : HasDerivAt (fun u : ℝ ↦ -u ^ 3) 0 0 := by
      convert hasDerivAt_neg_cube 0 using 1; norm_num
    exact hasDerivAt_of_piecewise_glue (a := -1) (b := 0) (c := 1) (by norm_num) (by norm_num)
      (hasDerivAt_const 0 (0 : ℝ)) hd0 (fun _ hx ↦ lem67Salvage_le_zero hx.2)
      (fun _ hx ↦ lem67Salvage_Icc_zero_one hx.1 hx.2.le)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1_gt
    · have hval : lem67CounterexampleSalvageDeriv t = -3 * t ^ 2 := by
        dsimp [lem67CounterexampleSalvageDeriv]; split_ifs <;> linarith
      rw [hval]
      refine (hasDerivAt_neg_cube t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0_gt ht1] with x hx using
        lem67Salvage_Icc_zero_one hx.1.le hx.2.le
    · have hval : lem67CounterexampleSalvageDeriv 1 = -3 := by
        dsimp [lem67CounterexampleSalvageDeriv]; norm_num
      rw [hval]
      have hd1 : HasDerivAt (fun u : ℝ ↦ -u ^ 3) (-3) 1 := by
        convert hasDerivAt_neg_cube 1 using 1; norm_num
      have hd2 : HasDerivAt (fun u : ℝ ↦ (2 - u) ^ 3 - 2) (-3) 1 := by
        convert hasDerivAt_shifted_cube 1 using 1; norm_num
      exact hasDerivAt_of_piecewise_glue (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num)
        hd1 hd2 (fun _ hx ↦ lem67Salvage_Icc_zero_one hx.1.le hx.2)
        (fun _ hx ↦ lem67Salvage_Icc_one_two hx.1 hx.2.le)
    · rcases lt_trichotomy t 2 with ht2 | rfl | ht2_gt
      · have hval : lem67CounterexampleSalvageDeriv t = -3 * (2 - t) ^ 2 := by
          dsimp [lem67CounterexampleSalvageDeriv]; split_ifs <;> linarith
        rw [hval]
        refine (hasDerivAt_shifted_cube t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht1_gt ht2] with x hx using
          lem67Salvage_Icc_one_two hx.1.le hx.2.le
      · have hval : lem67CounterexampleSalvageDeriv 2 = 0 := by
          dsimp [lem67CounterexampleSalvageDeriv]; norm_num
        rw [hval]
        have hd2 : HasDerivAt (fun u : ℝ ↦ (2 - u) ^ 3 - 2) 0 2 := by
          convert hasDerivAt_shifted_cube 2 using 1; norm_num
        exact hasDerivAt_of_piecewise_glue (a := 1) (b := 2) (c := 3) (by norm_num) (by norm_num)
          hd2 (hasDerivAt_const 2 (-2 : ℝ)) (fun _ hx ↦ lem67Salvage_Icc_one_two hx.1.le hx.2)
          (fun _ hx ↦ lem67Salvage_ge_two hx.1)
      · have hval : lem67CounterexampleSalvageDeriv t = 0 := by
          dsimp [lem67CounterexampleSalvageDeriv]; split_ifs <;> linarith
        rw [hval]
        refine (hasDerivAt_const t (-2 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht2_gt] with x hx using
          lem67Salvage_ge_two (Set.mem_Ioi.mp hx).le

private lemma differentiable_lem67CounterexampleSalvage :
    Differentiable ℝ lem67CounterexampleSalvage :=
  fun t ↦ (hasDerivAt_lem67CounterexampleSalvage t).differentiableAt

/-- Standing cost assumptions hold for `c₀ = 1`, `v = lem67CounterexampleSalvage`, `c_f = 0`,
`h = 0`, and `k = 0`. -/
theorem lem67Counterexample_costAssumptions :
    CostAssumptions 1 lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  c₀_pos := by norm_num
  salvage_zero_lt := by rw [lem67Salvage_le_zero le_rfl]; norm_num
  salvage_antitone := by
    refine (antitone_of_deriv_nonpos differentiable_lem67CounterexampleSalvage
      fun t ↦ ?_).antitoneOn (Set.Ici 0)
    rw [(hasDerivAt_lem67CounterexampleSalvage t).deriv]
    dsimp [lem67CounterexampleSalvageDeriv]
    split_ifs <;> nlinarith [sq_nonneg t, sq_nonneg (2 - t)]
  salvage_differentiable := differentiable_lem67CounterexampleSalvage.differentiableOn
  gap_zero := rfl
  gap_monotone _ _ _ _ _ := le_rfl
  rate_nonneg _ _ := le_rfl
  repair_nonneg _ _ := le_rfl
  rate_monotone _ _ _ _ _ := le_rfl
  repair_monotone _ _ _ _ _ := le_rfl

private lemma lem67Counterexample_cycleCost_eq (t : ℝ) :
    cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t =
      -lem67CounterexampleSalvage t := by
  rw [cycleCost_def]; simp

/-- Derivative of the counterexample cycle cost at `z = 1` equals `3`. -/
theorem lem67Counterexample_cycleCost_deriv_one :
    deriv (cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) 1 = 3 := by
  rw [funext lem67Counterexample_cycleCost_eq]
  have hd : HasDerivAt (fun t ↦ -lem67CounterexampleSalvage t)
      (-lem67CounterexampleSalvageDeriv 1) 1 := (hasDerivAt_lem67CounterexampleSalvage 1).neg
  have hval : -lem67CounterexampleSalvageDeriv 1 = 3 := by
    dsimp [lem67CounterexampleSalvageDeriv]; norm_num
  rw [hval] at hd; exact hd.deriv

/-- On `[0, 1]`, the post-`1` linearized cycle cost equals `t³`. -/
theorem lem67Counterexample_linearizedCycleCost_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    linearizedCycleCost
      (cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) 1 t = t ^ 3 := by
  rw [linearizedCycleCost_of_le _ ht1, lem67Counterexample_cycleCost_eq,
    lem67Salvage_Icc_zero_one ht0 ht1, neg_neg]

/-- On `[1, ∞)`, the post-`1` linearized cycle cost equals `3 t - 2`. -/
theorem lem67Counterexample_linearizedCycleCost_ge_one {t : ℝ} (ht1 : 1 ≤ t) :
    linearizedCycleCost
      (cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) 1 t =
      3 * t - 2 := by
  rw [linearizedCycleCost_of_ge _ ht1, lem67Counterexample_cycleCost_deriv_one,
    lem67Counterexample_cycleCost_eq, lem67Salvage_Icc_zero_one (by norm_num) le_rfl]
  ring

/-- The negated post-`1` linearized cycle cost also satisfies all standing cost assumptions. -/
theorem lem67Counterexample_neg_linearized_costAssumptions :
    CostAssumptions 1
      (fun t ↦ -linearizedCycleCost
        (cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) 1 t)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  let C := cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  let v_alt : ℝ → ℝ := fun t ↦ -linearizedCycleCost C 1 t
  have hd_lin : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ 2 - 3 * u) (-3) x := fun x ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 - 3 * u) (0 - 3 * 1) x :=
      (hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id x).const_mul 3)
    convert h1 using 1; norm_num
  have hv_le0 : ∀ x ≤ 0, v_alt x = 0 := fun x hx ↦ by
    dsimp [v_alt]; rw [linearizedCycleCost_of_lt C (by linarith : x < 1)]
    dsimp [C]; rw [lem67Counterexample_cycleCost_eq, lem67Salvage_le_zero hx]; norm_num
  have hv_01 : ∀ x, 0 ≤ x → x ≤ 1 → v_alt x = -x ^ 3 := fun x hx0 hx1 ↦ by
    dsimp [v_alt, C]; rw [lem67Counterexample_linearizedCycleCost_le_one hx0 hx1]
  have hv_ge1 : ∀ x, 1 ≤ x → v_alt x = 2 - 3 * x := fun x hx1 ↦ by
    dsimp [v_alt, C]; rw [lem67Counterexample_linearizedCycleCost_ge_one hx1]; ring
  have hderiv : ∀ t : ℝ, HasDerivAt v_alt
      (if t ≤ 0 then 0 else if t ≤ 1 then -3 * t ^ 2 else -3) t := fun t ↦ by
    rcases lt_trichotomy t 0 with ht0 | rfl | ht0_gt
    · simp only [ht0.le, ↓reduceIte]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht0] with x hx using hv_le0 x (Set.mem_Iio.mp hx).le
    · simp only [le_refl, ↓reduceIte]
      have hd0 : HasDerivAt (fun u : ℝ ↦ -u ^ 3) 0 0 := by
        convert hasDerivAt_neg_cube 0 using 1; norm_num
      exact hasDerivAt_of_piecewise_glue (a := -1) (b := 0) (c := 1) (by norm_num) (by norm_num)
        (hasDerivAt_const 0 (0 : ℝ)) hd0 (fun x hx ↦ hv_le0 x hx.2)
        (fun x hx ↦ hv_01 x hx.1 hx.2.le)
    · rcases lt_trichotomy t 1 with ht1 | rfl | ht1_gt
      · simp only [not_le.mpr ht0_gt, ht1.le, ↓reduceIte]
        refine (hasDerivAt_neg_cube t).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht0_gt ht1] with x hx using hv_01 x hx.1.le hx.2.le
      · norm_num
        have hd1 : HasDerivAt (fun u : ℝ ↦ -u ^ 3) (-3) 1 := by
          convert hasDerivAt_neg_cube 1 using 1; norm_num
        exact hasDerivAt_of_piecewise_glue (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num)
          hd1 (hd_lin 1) (fun x hx ↦ hv_01 x hx.1.le hx.2) (fun x hx ↦ hv_ge1 x hx.1)
      · simp only [not_le.mpr (by linarith : 0 < t), not_le.mpr ht1_gt, ↓reduceIte]
        refine (hd_lin t).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds ht1_gt] with x hx using hv_ge1 x (Set.mem_Ioi.mp hx).le
  have hdiff : Differentiable ℝ v_alt := fun t ↦ (hderiv t).differentiableAt
  refine ⟨⟨by norm_num, ?_, ?_, hdiff.differentiableOn⟩, ⟨rfl, fun _ _ _ _ _ ↦ le_rfl⟩,
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl⟩⟩
  · change v_alt 0 < 1; rw [hv_01 0 le_rfl (by norm_num)]; norm_num
  · refine (antitone_of_deriv_nonpos hdiff fun t ↦ ?_).antitoneOn (Set.Ici 0)
    rw [(hderiv t).deriv]; split_ifs <;> nlinarith [sq_nonneg t]

/-- Every cycle of `UpgradePolicy.equidistant _ 2` on `H = 2` has length `2 / 3 ≤ 1`. -/
theorem lem67Counterexample_cycles_le_one
    (i : Fin ((UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 2).N + 1)) :
    (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 2).T i ≤ 1 := by
  rw [UpgradePolicy.equidistant_T]; norm_num

/-- Under `linearizedCycleCost C 1` on `H = 2` (`c₀ = 1`, `c_d = 0`), executing `N = 2` equidistant
upgrades at `2 / 3` and `4 / 3` is globally optimal with total cost `26 / 9`. -/
theorem lem67Counterexample_isOptimalTotal_linearized :
    let C := cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    let sched := OverhaulSchedule.noOverhauls (by norm_num : (0 : ℝ) < 2)
    let pi_tilde := UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 2
    IsOptimalTotal (linearizedCycleCost C 1) sched 1 0 pi_tilde := by
  dsimp only
  let C := cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  let C_lin := linearizedCycleCost C 1
  let pi_tilde := UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 2
  rw [isOptimalTotal_zero_penalty_iff, isOptimalBase_iff]
  have hval : baseCost C_lin 1 pi_tilde = 26 / 9 := by
    rw [baseCost_equidistant, equidistantBaseCost_def]
    have hdiv : (2 : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
    rw [hdiv]; dsimp only [C_lin, C]
    rw [lem67Counterexample_linearizedCycleCost_le_one (by norm_num) (by norm_num)]; norm_num
  intro pi'; rw [hval, baseCost_def]
  by_cases hN : pi'.N ≤ 1
  · have hsum := sum_affine_le C_lin pi' (-2) 3 fun i ↦ by
      rcases le_or_gt (pi'.T i) 1 with ht1 | ht1
      · dsimp only [C_lin, C]
        rw [lem67Counterexample_linearizedCycleCost_le_one (pi'.nonneg i) ht1]
        have h3 : 0 ≤ (pi'.T i - 1) ^ 2 * (pi'.T i + 2) :=
          mul_nonneg (sq_nonneg _) (by linarith [pi'.nonneg i])
        have hid : (pi'.T i) ^ 3 - (-2 + 3 * pi'.T i) = (pi'.T i - 1) ^ 2 * (pi'.T i + 2) := by
          ring
        linarith
      · dsimp only [C_lin, C]
        rw [lem67Counterexample_linearizedCycleCost_ge_one ht1.le]; linarith
    have hN_cast : (pi'.N : ℝ) ≤ 1 := by exact_mod_cast hN
    linarith
  · push Not at hN
    have hsum := sum_affine_le C_lin pi' (-16 / 27) (4 / 3) fun i ↦ by
      rcases le_or_gt (pi'.T i) 1 with ht1 | ht1
      · dsimp only [C_lin, C]
        rw [lem67Counterexample_linearizedCycleCost_le_one (pi'.nonneg i) ht1]
        have h3 : 0 ≤ (pi'.T i - 2 / 3) ^ 2 * (pi'.T i + 4 / 3) :=
          mul_nonneg (sq_nonneg _) (by linarith [pi'.nonneg i])
        have hid : (pi'.T i) ^ 3 - (-16 / 27 + 4 / 3 * pi'.T i) =
            (pi'.T i - 2 / 3) ^ 2 * (pi'.T i + 4 / 3) := by ring
        linarith
      · dsimp only [C_lin, C]
        rw [lem67Counterexample_linearizedCycleCost_ge_one ht1.le]; linarith
    have hN_cast : (2 : ℝ) ≤ (pi'.N : ℝ) := by exact_mod_cast hN
    linarith

/-- Despite being optimal for `linearizedCycleCost C 1` and having all cycle durations `≤ 1`,
`UpgradePolicy.equidistant _ 2` is NOT optimal for the original cycle cost `C` (`26 / 9 > 2`). -/
theorem lem67Counterexample_not_isOptimalTotal :
    let C := cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    let sched := OverhaulSchedule.noOverhauls (by norm_num : (0 : ℝ) < 2)
    let pi_tilde := UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 2
    ¬ IsOptimalTotal C sched 1 0 pi_tilde := by
  dsimp only
  let C := cycleCost lem67CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  let pi_tilde := UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 2) 2
  intro hopt
  have hle := isOptimalTotal_iff.mp hopt (UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 2))
  rw [totalCost_zero_penalty, totalCost_noUpgrade] at hle
  have hC2 : C 2 = 2 := by
    dsimp only [C]; rw [lem67Counterexample_cycleCost_eq, lem67Salvage_ge_two le_rfl]; norm_num
  have hval : baseCost C 1 pi_tilde = 26 / 9 := by
    rw [baseCost_equidistant, equidistantBaseCost_def]
    have hdiv : (2 : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
    rw [hdiv]
    have hC23 : C (2 / 3) = 8 / 27 := by
      dsimp only [C]; rw [lem67Counterexample_cycleCost_eq,
        lem67Salvage_Icc_zero_one (by norm_num) (by norm_num)]; norm_num
    rw [hC23]; norm_num
  linarith

/-! ### Example 6.9: Steeper Cycle Costs Need Not Increase the Optimal Upgrade Count -/

/-- Salvage value `v_A(t) = -t` for the steeper-cycle-cost comparison (Setting A). -/
def steepExampleSalvageA (t : ℝ) : ℝ := -t

/-- Functionality gap `c_fA(t) = max 0 (t / 5)` for the steeper-cycle-cost comparison
(Setting A). -/
noncomputable def steepExampleGapA (t : ℝ) : ℝ := max 0 (t / 5)

/-- Standing cost assumptions for Setting A (`c₀ = 1 / 50`, `v_A(t) = -t`,
`c_fA(t) = max 0 (t / 5)`, `h = 0`, `k = 0`). -/
theorem steepExampleA_costAssumptions :
    CostAssumptions (1 / 50) steepExampleSalvageA steepExampleGapA (fun _ ↦ 0) (fun _ ↦ 0) where
  c₀_pos := by norm_num
  salvage_zero_lt := by simp [steepExampleSalvageA]
  salvage_antitone _ _ _ _ hab := by dsimp [steepExampleSalvageA]; linarith
  salvage_differentiable := differentiable_id.neg.differentiableOn
  gap_zero := by simp [steepExampleGapA]
  gap_monotone _ _ _ _ hab := max_le_max le_rfl (by linarith)
  rate_nonneg _ _ := le_rfl
  repair_nonneg _ _ := le_rfl
  rate_monotone _ _ _ _ _ := le_rfl
  repair_monotone _ _ _ _ _ := le_rfl

/-- Standing cost assumptions for Setting B (`c₀ = 1 / 50`, `v_B = 0`, `c_fB(t) = √t`,
`h = 0`, `k = 0`). -/
theorem steepExampleB_costAssumptions :
    CostAssumptions (1 / 50) (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0) where
  c₀_pos := by norm_num
  salvage_zero_lt := by norm_num
  salvage_antitone _ _ _ _ _ := le_rfl
  salvage_differentiable := differentiableOn_const 0
  gap_zero := Real.sqrt_zero
  gap_monotone _ _ _ _ hab := Real.sqrt_le_sqrt hab
  rate_nonneg _ _ := le_rfl
  repair_nonneg _ _ := le_rfl
  rate_monotone _ _ _ _ _ := le_rfl
  repair_monotone _ _ _ _ _ := le_rfl

/-- Cycle cost in Setting A evaluates to `t + t² / 10` for all `t ≥ 0`. -/
theorem steepExampleA_cycleCost {t : ℝ} (ht : 0 ≤ t) :
    cycleCost steepExampleSalvageA steepExampleGapA (fun _ ↦ 0) (fun _ ↦ 0) t =
      t + t ^ 2 / 10 := by
  rw [cycleCost_def]
  have heq : Set.EqOn steepExampleGapA (fun x : ℝ ↦ x / 5) (Set.uIcc 0 t) := by
    intro x hx; rw [Set.uIcc_of_le ht] at hx; exact max_eq_right (by linarith [hx.1])
  rw [intervalIntegral.integral_congr heq]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 10) (x / 5) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 10) (2 * x ^ (2 - 1) * 1 / 10) x :=
      ((hasDerivAt_id x).pow 2).div_const 10
    convert h1 using 1; ring
  have hcont : Continuous (fun x : ℝ ↦ x / 5) := by continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  simp [steepExampleSalvageA]

/-- Cycle cost in Setting B evaluates to `(2 / 3) * t * √t` for all `t ≥ 0`. -/
theorem steepExampleB_cycleCost {t : ℝ} (ht : 0 ≤ t) :
    cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0) t =
      (2 / 3) * t * Real.sqrt t := by
  rw [cycleCost_def]
  have hcontF : ContinuousOn (fun u : ℝ ↦ (2 / 3) * (u * Real.sqrt u)) (Set.Icc 0 t) :=
    (continuous_const.mul (continuous_id.mul Real.continuous_sqrt)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun u : ℝ ↦ (2 / 3) * (u * Real.sqrt u)) (Real.sqrt x) x := by
    intro x hx
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.sqrt u)
        (1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x))) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_sqrt hx.1.ne')
    have hscale : HasDerivAt (fun u : ℝ ↦ (2 / 3) * (u * Real.sqrt u))
        ((2 / 3) * (1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x)))) x :=
      hmul.const_mul (2 / 3 : ℝ)
    convert hscale using 1
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.1.le
    have hsq_ne : Real.sqrt x ≠ 0 := hsq_pos.ne'
    field_simp; nlinarith
  have hint : IntervalIntegrable Real.sqrt MeasureTheory.volume 0 t :=
    Real.continuous_sqrt.intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcontF hderiv hint]
  simp; ring

/-- On `[0, 1 / 2]`, the marginal cycle-cost rate `1 + t / 5` of Setting A dominates `√t` of
Setting B. -/
theorem steepExample_deriv_comparison {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Real.sqrt t ≤ 1 + t / 5 := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith [ht.1], ?_⟩
  nlinarith [ht.1, ht.2, sq_nonneg t]

/-- On `[0, 1 / 2]`, Setting A has strictly larger (or equal at `0`) cycle cost than Setting B. -/
theorem steepExample_cycleCost_comparison {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0) t ≤
      cycleCost steepExampleSalvageA steepExampleGapA (fun _ ↦ 0) (fun _ ↦ 0) t := by
  rw [steepExampleA_cycleCost ht.1, steepExampleB_cycleCost ht.1]
  nlinarith [steepExample_deriv_comparison ht, ht.1, ht.2, Real.sqrt_nonneg t]

private lemma steepExampleA_strict_suboptimal_of_pos {pi : UpgradePolicy (1 / 2)}
    (hN : 1 ≤ pi.N) :
    baseCost (cycleCost steepExampleSalvageA steepExampleGapA (fun _ ↦ 0) (fun _ ↦ 0)) (1 / 50)
      (UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 1 / 2)) <
    baseCost (cycleCost steepExampleSalvageA steepExampleGapA (fun _ ↦ 0) (fun _ ↦ 0)) (1 / 50)
      pi := by
  let C_A := cycleCost steepExampleSalvageA steepExampleGapA (fun _ ↦ 0) (fun _ ↦ 0)
  have h0 : baseCost C_A (1 / 50) (UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 1 / 2)) =
      21 / 40 := by
    rw [baseCost_noUpgrade]; dsimp only [C_A]
    rw [steepExampleA_cycleCost (by norm_num)]; norm_num
  rw [h0, baseCost_def]
  have hsum : ∑ i : Fin (pi.N + 1), C_A (pi.T i) =
      1 / 2 + (1 / 10) * ∑ i : Fin (pi.N + 1), (pi.T i) ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ steepExampleA_cycleCost (pi.nonneg i)]
    calc ∑ i : Fin (pi.N + 1), (pi.T i + (pi.T i) ^ 2 / 10)
        = (∑ i : Fin (pi.N + 1), pi.T i) + (1 / 10) * ∑ i : Fin (pi.N + 1), (pi.T i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
      _ = 1 / 2 + (1 / 10) * ∑ i : Fin (pi.N + 1), (pi.T i) ^ 2 := by rw [pi.sum_eq]
  rw [hsum]
  by_cases hN1 : pi.N = 1
  · have hsq_ge : (1 / 8 : ℝ) ≤ ∑ i : Fin (pi.N + 1), (pi.T i) ^ 2 := by
      have htan := sum_affine_le (fun t ↦ t ^ 2) pi (-1 / 16) (1 / 2) fun i ↦ by
        nlinarith [sq_nonneg (pi.T i - 1 / 4)]
      have hN1_cast : (pi.N : ℝ) = 1 := by exact_mod_cast hN1
      linarith
    have hN1_cast : (pi.N : ℝ) = 1 := by exact_mod_cast hN1
    linarith
  · have hN2_cast : (2 : ℝ) ≤ (pi.N : ℝ) := by exact_mod_cast (by omega : 2 ≤ pi.N)
    have hsq_nonneg : 0 ≤ ∑ i : Fin (pi.N + 1), (pi.T i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith

/-- In Setting A on `H = 1 / 2` with `c₀ = 1 / 50`, never upgrading (`N = 0`) is base-case
optimal. -/
theorem steepExampleA_isOptimalBase_noUpgrade :
    IsOptimalBase (cycleCost steepExampleSalvageA steepExampleGapA (fun _ ↦ 0) (fun _ ↦ 0))
      (1 / 50) (UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 1 / 2)) := by
  rw [isOptimalBase_iff]
  intro pi
  rcases Nat.eq_zero_or_pos pi.N with hN0 | hNpos
  · have hpi_eq : pi = UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 1 / 2) := by
      have hN_eq : pi.N = (UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 1 / 2)).N := hN0
      refine UpgradePolicy.ext hN_eq ((Fin.heq_fun_iff (congrArg (· + 1) hN_eq)).mpr fun j ↦ ?_)
      have hj0 : j = ⟨0, Nat.zero_lt_succ _⟩ := by ext; have := j.2; simp at this; omega
      subst hj0; rw [UpgradePolicy.noUpgrade_T]
      have htot := pi.sum_eq
      rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩
        (fun b _ hb ↦ False.elim (hb (by ext; omega))) (by simp)] at htot
      exact htot
    rw [hpi_eq]
  · exact (steepExampleA_strict_suboptimal_of_pos hNpos).le

/-- Every base-case optimal policy in Setting A executes `N = 0` upgrades. -/
theorem steepExampleA_numUpgrades_eq_zero {pi : UpgradePolicy (1 / 2)}
    (hopt : IsOptimalBase
      (cycleCost steepExampleSalvageA steepExampleGapA (fun _ ↦ 0) (fun _ ↦ 0)) (1 / 50) pi) :
    pi.N = 0 := by
  by_contra hne
  linarith [steepExampleA_strict_suboptimal_of_pos (Nat.pos_of_ne_zero hne),
    isOptimalBase_iff.mp hopt (UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 1 / 2))]

private lemma steepExampleB_equidistant_le_baseCost (pi : UpgradePolicy (1 / 2)) :
    equidistantBaseCost (cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0))
      (1 / 50) (1 / 2) pi.N ≤
    baseCost (cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0)) (1 / 50) pi := by
  let C_B := cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0)
  let s : ℝ := (1 / 2) / ((pi.N : ℝ) + 1)
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hsum := sum_affine_le C_B pi (C_B s - Real.sqrt s * s) (Real.sqrt s) fun i ↦ by
    have ht0 := pi.nonneg i
    dsimp only [C_B]
    rw [steepExampleB_cycleCost hs_pos.le, steepExampleB_cycleCost ht0]
    set u := Real.sqrt (pi.T i)
    set a := Real.sqrt s
    have hu_sq : u ^ 2 = pi.T i := Real.sq_sqrt ht0
    have ha_sq : a ^ 2 = s := Real.sq_sqrt hs_pos.le
    have hu0 : 0 ≤ u := Real.sqrt_nonneg _
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    rw [← hu_sq, ← ha_sq]
    nlinarith [sq_nonneg (u - a)]
  have hlhs : ((pi.N : ℝ) + 1) * (C_B s - Real.sqrt s * s) + Real.sqrt s * (1 / 2) =
      ((pi.N : ℝ) + 1) * C_B s := by
    dsimp only [s]
    have hpos : ((pi.N : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  rw [equidistantBaseCost_def, baseCost_def]
  change (pi.N : ℝ) * (1 / 50) + ((pi.N : ℝ) + 1) * C_B s ≤
    (pi.N : ℝ) * (1 / 50) + ∑ i : Fin (pi.N + 1), C_B (pi.T i)
  linarith

private lemma steepExampleB_equidistant_two_lt_53_300 :
    equidistantBaseCost (cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0))
      (1 / 50) (1 / 2) 2 < 53 / 300 := by
  rw [equidistantBaseCost_def]
  have hdiv : (1 / 2 : ℝ) / (((2 : ℕ) : ℝ) + 1) = 1 / 6 := by norm_num
  rw [hdiv, steepExampleB_cycleCost (by norm_num)]
  have hsq : Real.sqrt (1 / 6) < 41 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  linarith

private lemma lt_sqrt_one_div {r d : ℝ} (hd : 0 < d) (h : r ^ 2 * d < 1) :
    r < Real.sqrt (1 / d) :=
  Real.lt_sqrt_of_sq_lt ((lt_div_iff₀ hd).mpr h)

private lemma steepExampleB_53_300_lt_of_ne_two {N : ℕ} (hN : N ≠ 2) :
    (53 / 300 : ℝ) <
      equidistantBaseCost (cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0))
        (1 / 50) (1 / 2) N := by
  rw [equidistantBaseCost_def]
  have hs_nonneg : 0 ≤ (1 / 2 : ℝ) / ((N : ℝ) + 1) := by positivity
  rw [steepExampleB_cycleCost hs_nonneg]
  have hsimp : ((N : ℝ) + 1) * ((2 / 3) * ((1 / 2) / ((N : ℝ) + 1)) *
      Real.sqrt ((1 / 2) / ((N : ℝ) + 1))) =
      (1 / 3) * Real.sqrt (1 / (2 * ((N : ℝ) + 1))) := by
    have hpos : ((N : ℝ) + 1) ≠ 0 := by positivity
    have harg : (1 / 2 : ℝ) / ((N : ℝ) + 1) = 1 / (2 * ((N : ℝ) + 1)) := by field_simp
    rw [harg]; field_simp
  rw [hsimp]
  match N with
  | 0 =>
    have hsq := lt_sqrt_one_div (r := 7 / 10) (d := 2 * (((0 : ℕ) : ℝ) + 1))
      (by positivity) (by norm_num)
    linarith [Nat.cast_zero (R := ℝ)]
  | 1 =>
    have hsq := lt_sqrt_one_div (r := 49 / 100) (d := 2 * (((1 : ℕ) : ℝ) + 1))
      (by positivity) (by norm_num)
    linarith [Nat.cast_one (R := ℝ)]
  | 2 => exact False.elim (hN rfl)
  | 3 =>
    have hsq := lt_sqrt_one_div (r := 7 / 20) (d := 2 * (((3 : ℕ) : ℝ) + 1))
      (by positivity) (by norm_num)
    linarith [show (((3 : ℕ) : ℝ)) = 3 by norm_num]
  | 4 =>
    have hsq := lt_sqrt_one_div (r := 3 / 10) (d := 2 * (((4 : ℕ) : ℝ) + 1))
      (by positivity) (by norm_num)
    linarith [show (((4 : ℕ) : ℝ)) = 4 by norm_num]
  | 5 =>
    have hsq := lt_sqrt_one_div (r := 1 / 4) (d := 2 * (((5 : ℕ) : ℝ) + 1))
      (by positivity) (by norm_num)
    linarith [show (((5 : ℕ) : ℝ)) = 5 by norm_num]
  | n + 6 =>
    by_cases hn2 : n ≤ 2
    · have hcast_le : ((n + 6 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (by omega : n + 6 ≤ 8)
      have hsq := lt_sqrt_one_div (r := 2 / 9) (d := 2 * (((n + 6 : ℕ) : ℝ) + 1))
        (by positivity) (by linarith)
      have hn6 : (6 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 6 n
      linarith
    · have hn9 : (9 : ℝ) ≤ ((n + 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 9 ≤ n + 6)
      linarith [Real.sqrt_nonneg (1 / (2 * (((n + 6 : ℕ) : ℝ) + 1)))]

/-- In Setting B on `H = 1 / 2` with `c₀ = 1 / 50`, executing `N = 2` equidistant upgrades is
base-case optimal. -/
theorem steepExampleB_isOptimalBase_equidistant_two :
    IsOptimalBase (cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0)) (1 / 50)
      (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 1 / 2) 2) := by
  rw [isOptimalBase_iff]
  intro pi
  rw [baseCost_equidistant]
  by_cases hN2 : pi.N = 2
  · rw [← hN2]; exact steepExampleB_equidistant_le_baseCost pi
  · exact le_of_lt ((steepExampleB_equidistant_two_lt_53_300.trans
      (steepExampleB_53_300_lt_of_ne_two hN2)).trans_le (steepExampleB_equidistant_le_baseCost pi))

/-- Every base-case optimal policy in Setting B executes `N = 2` upgrades, strictly exceeding the
optimal upgrade count `N = 0` of the steeper Setting A. -/
theorem steepExampleB_numUpgrades_eq_two {pi : UpgradePolicy (1 / 2)}
    (hopt : IsOptimalBase (cycleCost (fun _ ↦ 0) Real.sqrt (fun _ ↦ 0) (fun _ ↦ 0)) (1 / 50) pi) :
    pi.N = 2 := by
  by_contra hne
  have hle := isOptimalBase_iff.mp hopt
    (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 1 / 2) 2)
  rw [baseCost_equidistant] at hle
  linarith [(steepExampleB_equidistant_two_lt_53_300.trans
    (steepExampleB_53_300_lt_of_ne_two hne)).trans_le (steepExampleB_equidistant_le_baseCost pi)]

end Papers.arxiv_2202_12128

end
