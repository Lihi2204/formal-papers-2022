module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fiona Sloothaak, Alp Akçay, Matthieu van
   der Heijden, Geert-Jan van Houtum, "After-sales services during an asset's lifetime:
   collaborative planning of system upgrades", arXiv:2202.12128 (v1),
   https://arxiv.org/abs/2202.12128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12128.Objectives

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Collaborative Planning of System Upgrades: Solution Approach and Dynamic Programming

This module formalizes the optimization algorithms and backward dynamic programming procedures for
optimal system upgrade planning under standard Lean axioms, proving termination, structural
feasibility, and global optimality across convex base-case cycle costs, S-shaped base-case cycle
costs, overhaul-only planning, and general collaborative overhaul-upgrade planning.

## Main declarations

* `greedyEquidistantCount`, `algConvexEquidistantCount`, `algConvexEquidistantPolicy`,
  `algConvexEquidistantCount_le_upperBound`, `isOptimalBase_algConvexEquidistantPolicy`,
  `equidistantBaseCost_algConvexEquidistantCount_eq_minBaseCost`: greedy equidistant search and
  exact base-case optimality under convex cycle costs.
* `algSShapedEquidistantCount`, `equidistantBaseCost_algSShapedEquidistantCount_le_succ`,
  `algSShapedOptimalTail`, `algSShapedOptimalTail_mem_Ioo_of_lt`, `algSShapedCost`,
  `algSShapedPolicy`, `isOptimalBase_algSShapedPolicy`, `algSShapedCost_eq_minBaseCost`: S-shaped
  base-case search and exact global optimality.
* `dpOverhaulOnlyStageCost`, `dpOverhaulOnlyStagePolicy`, `dpOverhaulOnlyCost`,
  `dpOverhaulOnlyPolicy`, `offOverhaulCount_dpOverhaulOnlyPolicy`,
  `totalCost_dpOverhaulOnlyPolicy`, `dpOverhaulOnlyCost_le_of_offOverhaulCount_zero`,
  `isLeast_dpOverhaulOnlyCost`: overhaul-only backward dynamic programming and Bellman optimality.
* `CostAssumptions.add_nonneg`, `penalizedSubproblemPolicy`, `dpGeneralStageCost`,
  `dpGeneralStagePolicy`, `dpGeneralCost`, `dpGeneralPolicy`, `isOptimalTotal_dpGeneralPolicy`,
  `dpGeneralCost_eq_minTotalCost`, `totalCost_dpGeneralPolicy_eq_dpGeneralCost`: general backward
  dynamic programming with `(c₀ + c_d)`-penalized subproblems and global optimality.

## Source correspondence

* Section 5, Section 5.1, Appendix B, Algorithm 1:
  `greedyEquidistantCount`, `algConvexEquidistantCount`, `algConvexEquidistantPolicy`,
  `isOptimalBase_algConvexEquidistantPolicy`.
* Section 5.1 eq. 5.1 and Algorithm 2: `algSShapedEquidistantCount`,
  `equidistantBaseCost_algSShapedEquidistantCount_le_succ`, `algSShapedOptimalTail`,
  `algSShapedOptimalTail_mem_Ioo_of_lt`, `algSShapedCost`, `algSShapedPolicy`,
  `isOptimalBase_algSShapedPolicy`, `algSShapedCost_eq_minBaseCost`.
* Section 5.2 and Algorithm 3: `dpOverhaulOnlyCost`, `dpOverhaulOnlyPolicy`,
  `offOverhaulCount_dpOverhaulOnlyPolicy`, `dpOverhaulOnlyCost_le_of_offOverhaulCount_zero`.
* Section 5.3 eq. 5.2 and Algorithm 4: `penalizedSubproblemPolicy`, `dpGeneralCost`,
  `dpGeneralPolicy`, `isOptimalTotal_dpGeneralPolicy`, `dpGeneralCost_eq_minTotalCost`.
-/

public section

namespace Papers.arxiv_2202_12128

private lemma T_eq_horizon_of_N_eq_zero {H : ℝ} {pi : UpgradePolicy H} (hN : pi.N = 0)
    (i : Fin (pi.N + 1)) : pi.T i = H := by
  have hall : ∀ k : Fin (pi.N + 1), k = i := fun k ↦ by ext; omega
  have hs := pi.sum_eq
  rwa [Finset.sum_eq_single i (fun b _ hb ↦ False.elim (hb (hall b))) (by simp)] at hs
private lemma baseCost_eq_of_N_eq_zero {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ) {pi : UpgradePolicy H}
    (hN : pi.N = 0) : baseCost C c₀ pi = C H := by
  let i0 : Fin (pi.N + 1) := ⟨0, Nat.zero_lt_succ _⟩
  have hall : ∀ k : Fin (pi.N + 1), k = i0 := fun k ↦ by ext; dsimp [i0]; omega
  rw [baseCost_def, Finset.sum_eq_single i0 (fun b _ hb ↦ False.elim (hb (hall b))) (by simp),
    T_eq_horizon_of_N_eq_zero hN i0, hN, Nat.cast_zero, zero_mul, zero_add]
private lemma card_filter_val_lt {M K : ℕ} (hKM : K ≤ M) :
    (Finset.univ.filter fun n : Fin M ↦ n.1 < K).card = K :=
  Finset.card_bij (fun (n : Fin M) hn ↦ (⟨n.1, (Finset.mem_filter.mp hn).2⟩ : Fin K))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by rw [Fin.ext_iff] at h ⊢; exact h)
    (fun (b : Fin K) _ ↦ ⟨⟨b.1, lt_of_lt_of_le b.2 hKM⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩) |>.trans (by simp)

/-! ### Discrete Convexity and Greedy Equidistant Search for Convex Cycle Costs -/

/-- If `C` is convex on `[0, x]` and every cycle of `pi` is at most `x`, equalizing cycle durations
to `H / (pi.N + 1)` does not increase base cost. -/
theorem equidistantBaseCost_le_baseCost_of_le {H x : ℝ} {C : ℝ → ℝ} (c₀ : ℝ)
    (hConv : ConvexOn ℝ (Set.Icc 0 x) C) {pi : UpgradePolicy H} (hle : ∀ i, pi.T i ≤ x) :
    equidistantBaseCost C c₀ H pi.N ≤ baseCost C c₀ pi := by
  rw [equidistantBaseCost_def, baseCost_def]; set M : ℝ := (pi.N : ℝ) + 1
  have hM : 0 < M := by positivity
  have hw1 : ∑ _i ∈ (Finset.univ : Finset (Fin (pi.N + 1))), M⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]; exact mul_inv_cancel₀ hM.ne'
  have hj := hConv.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hM.le) hw1 fun i _ ↦ ⟨pi.nonneg i, hle i⟩
  have havg : (∑ i : Fin (pi.N + 1), M⁻¹ • pi.T i) = H / M := by
    simp only [smul_eq_mul, ← Finset.mul_sum, pi.sum_eq, div_eq_inv_mul]
  have hrhs : (∑ i : Fin (pi.N + 1), M⁻¹ • C (pi.T i)) =
      M⁻¹ * ∑ i : Fin (pi.N + 1), C (pi.T i) := by simp only [smul_eq_mul, ← Finset.mul_sum]
  rw [havg, hrhs] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hM.le
  rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at hmul; linarith

/-- Discrete convexity of `equidistantBaseCost` at `N` when `C` is convex on `[0, x]` and
`H / (N + 1) ≤ x`. -/
theorem equidistantBaseCost_diff_le_diff_of_le {H x : ℝ} {C : ℝ → ℝ} (c₀ : ℝ) (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 x) C) {N : ℕ} (hNx : H / ((N : ℝ) + 1) ≤ x) :
    equidistantBaseCost C c₀ H (N + 1) - equidistantBaseCost C c₀ H N ≤
      equidistantBaseCost C c₀ H (N + 2) - equidistantBaseCost C c₀ H (N + 1) := by
  rw [equidistantBaseCost_def, equidistantBaseCost_def, equidistantBaseCost_def]; push_cast
  set n1 : ℝ := (N : ℝ) + 1; set n2 : ℝ := (N : ℝ) + 1 + 1; set n3 : ℝ := (N : ℝ) + 2 + 1
  have hn1 : 0 < n1 := by positivity
  have hn2 : 0 < n2 := by positivity
  have hn3 : 0 < n3 := by positivity
  have h2n2 : 0 < 2 * n2 := by positivity
  have hmem3 : H / n3 ∈ Set.Icc 0 x := ⟨div_nonneg hH hn3.le,
    le_trans (div_le_div_of_nonneg_left hH hn1 (by dsimp [n1, n3]; linarith)) hNx⟩
  set a : ℝ := n1 / (2 * n2); set b : ℝ := n3 / (2 * n2)
  have hab : a + b = 1 := by
    dsimp [a, b, n1, n2, n3]; rw [← add_div, div_eq_one_iff_eq h2n2.ne']; ring
  have hcomb : a • (H / n1) + b • (H / n3) = H / n2 := by
    simp only [smul_eq_mul, a, b, n1, n2, n3]; field_simp [hn1.ne', hn2.ne', hn3.ne']; ring
  have hpersp := hConv.2 ⟨div_nonneg hH hn1.le, hNx⟩ hmem3 (by positivity) (by positivity) hab
  rw [hcomb] at hpersp; simp only [smul_eq_mul] at hpersp
  have hmul := mul_le_mul_of_nonneg_left hpersp h2n2.le
  have hsimp : (2 * n2) * (a * C (H / n1) + b * C (H / n3)) =
      n1 * C (H / n1) + n3 * C (H / n3) := by dsimp [a, b]; field_simp [hn2.ne']
  rw [hsimp] at hmul; dsimp [n1, n2, n3] at hmul; linarith

/-- Forward differences of `equidistantBaseCost` are non-decreasing for `N ≥ N₀` when `C` is
convex on `[0, x]` and `H / (N₀ + 1) ≤ x`. -/
theorem equidistantBaseCost_diff_mono {H x : ℝ} {C : ℝ → ℝ} (c₀ : ℝ) (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 x) C) {N₀ : ℕ} (hN₀ : H / ((N₀ : ℝ) + 1) ≤ x)
    {m n : ℕ} (hm : N₀ ≤ m) (hmn : m ≤ n) :
    equidistantBaseCost C c₀ H (m + 1) - equidistantBaseCost C c₀ H m ≤
      equidistantBaseCost C c₀ H (n + 1) - equidistantBaseCost C c₀ H n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn; induction d with
  | zero => simp
  | succ d ih =>
    have hle : (N₀ : ℝ) ≤ (m + d : ℕ) := by exact_mod_cast le_trans hm (Nat.le_add_right m d)
    have hmx : H / (((m + d : ℕ) : ℝ) + 1) ≤ x :=
      le_trans (div_le_div_of_nonneg_left hH (by positivity) (by linarith)) hN₀
    exact le_trans ih (by simpa [Nat.add_assoc] using
      equidistantBaseCost_diff_le_diff_of_le c₀ hH hConv hmx)
private lemma equidistantBaseCost_mono_of_le_succ {H x : ℝ} {C : ℝ → ℝ} (c₀ : ℝ) (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 x) C) {N₀ N : ℕ} (hN₀ : H / ((N₀ : ℝ) + 1) ≤ x)
    (hN : N₀ ≤ N) (hstop : equidistantBaseCost C c₀ H N ≤ equidistantBaseCost C c₀ H (N + 1))
    {M : ℕ} (hNM : N ≤ M) : equidistantBaseCost C c₀ H N ≤ equidistantBaseCost C c₀ H M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM; clear hNM; induction d with
  | zero => simp
  | succ d ih =>
    have hdiff := equidistantBaseCost_diff_mono c₀ hH hConv hN₀ hN (Nat.le_add_right N d)
    rw [← Nat.add_assoc]; linarith

/-- Bounded greedy search advancing `N ↦ N + 1` from `N₀` for up to `fuel` steps while
`equidistantBaseCost C c₀ H (N + 1) < equidistantBaseCost C c₀ H N`. -/
noncomputable def greedyEquidistantCount (C : ℝ → ℝ) (c₀ H : ℝ) (N₀ : ℕ) : ℕ → ℕ
  | 0 => N₀
  | fuel + 1 => by
      classical exact if equidistantBaseCost C c₀ H (N₀ + 1) < equidistantBaseCost C c₀ H N₀ then
        greedyEquidistantCount C c₀ H (N₀ + 1) fuel else N₀

/-- Zero fuel returns the starting count `N₀` immediately. -/
@[simp] theorem greedyEquidistantCount_zero (C : ℝ → ℝ) (c₀ H : ℝ) (N₀ : ℕ) :
    greedyEquidistantCount C c₀ H N₀ 0 = N₀ := by rw [greedyEquidistantCount]

/-- One-step unfolding of `greedyEquidistantCount` on `fuel + 1`. -/
theorem greedyEquidistantCount_succ (C : ℝ → ℝ) (c₀ H : ℝ) (N₀ fuel : ℕ)
    [Decidable (equidistantBaseCost C c₀ H (N₀ + 1) < equidistantBaseCost C c₀ H N₀)] :
    greedyEquidistantCount C c₀ H N₀ (fuel + 1) =
      if equidistantBaseCost C c₀ H (N₀ + 1) < equidistantBaseCost C c₀ H N₀ then
        greedyEquidistantCount C c₀ H (N₀ + 1) fuel else N₀ := by
  conv_lhs => rw [greedyEquidistantCount]
  split_ifs <;> rfl

/-- The greedy equidistant count is at least the initial count `N₀`. -/
theorem le_greedyEquidistantCount (C : ℝ → ℝ) (c₀ H : ℝ) (N₀ fuel : ℕ) :
    N₀ ≤ greedyEquidistantCount C c₀ H N₀ fuel := by
  classical induction fuel generalizing N₀ with
  | zero => exact le_rfl
  | succ fuel ih =>
    rw [greedyEquidistantCount_succ]; split_ifs <;>
      [exact le_trans (Nat.le_succ N₀) (ih (N₀ + 1)); exact le_rfl]

/-- The greedy equidistant count advances at most `fuel` steps beyond `N₀`. -/
theorem greedyEquidistantCount_le_add (C : ℝ → ℝ) (c₀ H : ℝ) (N₀ fuel : ℕ) :
    greedyEquidistantCount C c₀ H N₀ fuel ≤ N₀ + fuel := by
  classical induction fuel generalizing N₀ with
  | zero => simp
  | succ fuel ih =>
    rw [greedyEquidistantCount_succ]; split_ifs <;> [exact le_trans (ih (N₀ + 1)) (by omega); omega]

/-- Every visited step `N₀ ≤ k < greedyEquidistantCount C c₀ H N₀ fuel` strictly decreases cost. -/
theorem equidistantBaseCost_succ_lt_of_lt_greedyEquidistantCount (C : ℝ → ℝ) (c₀ H : ℝ)
    {N₀ fuel k : ℕ} (hk1 : N₀ ≤ k) (hk2 : k < greedyEquidistantCount C c₀ H N₀ fuel) :
    equidistantBaseCost C c₀ H (k + 1) < equidistantBaseCost C c₀ H k := by
  classical induction fuel generalizing N₀ with
  | zero => simp at hk2; omega
  | succ fuel ih =>
    rw [greedyEquidistantCount_succ] at hk2; split_ifs at hk2 with hlt
    · rcases eq_or_lt_of_le hk1 with rfl | hgt <;> [exact hlt; exact ih hgt hk2]
    · omega

/-- For `N₀ ≤ k ≤ greedyEquidistantCount`, the returned count has no larger equidistant cost. -/
theorem equidistantBaseCost_greedyEquidistantCount_le_of_le (C : ℝ → ℝ) (c₀ H : ℝ)
    {N₀ fuel k : ℕ} (hk1 : N₀ ≤ k) (hk2 : k ≤ greedyEquidistantCount C c₀ H N₀ fuel) :
    equidistantBaseCost C c₀ H (greedyEquidistantCount C c₀ H N₀ fuel) ≤
      equidistantBaseCost C c₀ H k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk2
  have hsub : ∀ m ≤ d, equidistantBaseCost C c₀ H (k + m) ≤ equidistantBaseCost C c₀ H k := by
    intro m hm; induction m with
    | zero => simp
    | succ m ihm =>
      have hkm : k + m < greedyEquidistantCount C c₀ H N₀ fuel := by omega
      exact le_trans (equidistantBaseCost_succ_lt_of_lt_greedyEquidistantCount C c₀ H
        (le_trans hk1 (Nat.le_add_right k m)) hkm).le (ihm (by omega))
  simpa [← hd] using hsub d le_rfl

/-- Strict descent between `N₀` and `greedyEquidistantCount` whenever at least one step is taken. -/
theorem equidistantBaseCost_greedyEquidistantCount_lt_of_lt (C : ℝ → ℝ) (c₀ H : ℝ)
    {N₀ fuel k : ℕ} (hk1 : N₀ ≤ k) (hk2 : k < greedyEquidistantCount C c₀ H N₀ fuel) :
    equidistantBaseCost C c₀ H (greedyEquidistantCount C c₀ H N₀ fuel) <
      equidistantBaseCost C c₀ H k :=
  lt_of_le_of_lt
    (equidistantBaseCost_greedyEquidistantCount_le_of_le C c₀ H (le_trans hk1 (Nat.le_succ k)) hk2)
    (equidistantBaseCost_succ_lt_of_lt_greedyEquidistantCount C c₀ H hk1 hk2)

/-- Early stopping of `greedyEquidistantCount` implies the next equidistant cost is no smaller. -/
theorem equidistantBaseCost_le_succ_of_greedyEquidistantCount_lt (C : ℝ → ℝ) (c₀ H : ℝ)
    {N₀ fuel : ℕ} (hlt : greedyEquidistantCount C c₀ H N₀ fuel < N₀ + fuel) :
    equidistantBaseCost C c₀ H (greedyEquidistantCount C c₀ H N₀ fuel) ≤
      equidistantBaseCost C c₀ H (greedyEquidistantCount C c₀ H N₀ fuel + 1) := by
  classical induction fuel generalizing N₀ with
  | zero => simp at hlt
  | succ fuel ih =>
    rw [greedyEquidistantCount_succ] at hlt ⊢; split_ifs at hlt ⊢ with hstep <;>
      [exact ih (by omega); exact not_lt.mp hstep]

/-- Under convexity on `[0, x]` with `H / (N₀ + 1) ≤ x`, `greedyEquidistantCount C c₀ H N₀ fuel`
minimizes `equidistantBaseCost` over `N ∈ [N₀, N₀ + fuel]`. -/
theorem equidistantBaseCost_greedyEquidistantCount_le {H x : ℝ} {C : ℝ → ℝ} (c₀ : ℝ) (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 x) C) {N₀ fuel N : ℕ} (hN₀ : H / ((N₀ : ℝ) + 1) ≤ x)
    (hN1 : N₀ ≤ N) (hN2 : N ≤ N₀ + fuel) :
    equidistantBaseCost C c₀ H (greedyEquidistantCount C c₀ H N₀ fuel) ≤
      equidistantBaseCost C c₀ H N := by
  rcases le_or_gt N (greedyEquidistantCount C c₀ H N₀ fuel) with hle | hgt
  · exact equidistantBaseCost_greedyEquidistantCount_le_of_le C c₀ H hN1 hle
  · exact equidistantBaseCost_mono_of_le_succ c₀ hH hConv hN₀
      (le_greedyEquidistantCount C c₀ H N₀ fuel)
      (equidistantBaseCost_le_succ_of_greedyEquidistantCount_lt C c₀ H (lt_of_lt_of_le hgt hN2))
      hgt.le

/-- Optimal equidistant upgrade count returned by the convex base-case greedy search from `0`. -/
noncomputable def algConvexEquidistantCount (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H : ℝ) : ℕ :=
  greedyEquidistantCount (cycleCost v c_f h k) c₀ H 0
    (⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊ + 1)

/-- Unfolding equation for `algConvexEquidistantCount`. -/
theorem algConvexEquidistantCount_def (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H : ℝ) :
    algConvexEquidistantCount c₀ v c_f h k H = greedyEquidistantCount (cycleCost v c_f h k) c₀ H 0
      (⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊ + 1) := by
  unfold algConvexEquidistantCount; rfl

/-- Equidistant upgrade policy returned by the convex base-case greedy search. -/
noncomputable def algConvexEquidistantPolicy (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    UpgradePolicy H := UpgradePolicy.equidistant hH (algConvexEquidistantCount c₀ v c_f h k H)

/-- Unfolding equation for `algConvexEquidistantPolicy`. -/
theorem algConvexEquidistantPolicy_def (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    algConvexEquidistantPolicy c₀ v c_f h k hH =
      UpgradePolicy.equidistant hH (algConvexEquidistantCount c₀ v c_f h k H) := by
  unfold algConvexEquidistantPolicy; rfl

/-- Number of upgrades in `algConvexEquidistantPolicy`. -/
@[simp] theorem algConvexEquidistantPolicy_N (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    (algConvexEquidistantPolicy c₀ v c_f h k hH).N = algConvexEquidistantCount c₀ v c_f h k H := by
  rw [algConvexEquidistantPolicy_def, UpgradePolicy.equidistant_N]

/-- Under standing cost assumptions, the convex greedy search terminates at or below `⌊N̄⌋₊`. -/
theorem algConvexEquidistantCount_le_upperBound {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 ≤ H) :
    algConvexEquidistantCount c₀ v c_f h k H ≤
      ⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊ := by
  set C := cycleCost v c_f h k; set B := ⌊upperBoundUpgrades c₀ v C H⌋₊
  by_contra hgt; push Not at hgt
  have hle : algConvexEquidistantCount c₀ v c_f h k H ≤ B + 1 := by
    simpa [algConvexEquidistantCount_def] using greedyEquidistantCount_le_add C c₀ H 0 (B + 1)
  have heq : algConvexEquidistantCount c₀ v c_f h k H = B + 1 := by omega
  have hdesc := equidistantBaseCost_greedyEquidistantCount_lt_of_lt C c₀ H
    (Nat.zero_le 0) (by rw [← algConvexEquidistantCount_def, heq]; omega : 0 < _)
  rw [← algConvexEquidistantCount_def, heq, equidistantBaseCost_zero] at hdesc
  have hup : upperBoundUpgrades c₀ v C H < ((B + 1 : ℕ) : ℝ) := by
    simpa using Nat.lt_floor_add_one (upperBoundUpgrades c₀ v C H)
  have hnet := net_upgrade_mul_le_baseCost hc (UpgradePolicy.equidistant hH (B + 1))
  rw [baseCost_equidistant, UpgradePolicy.equidistant_N] at hnet
  rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos] at hup; linarith

/-- Stopping inequality `C^{N*}(H) ≤ C^{N*+1}(H)` for `N* = algConvexEquidistantCount`. -/
theorem equidistantBaseCost_algConvexEquidistantCount_le_succ {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 ≤ H) :
    let Nstar := algConvexEquidistantCount c₀ v c_f h k H
    equidistantBaseCost (cycleCost v c_f h k) c₀ H Nstar ≤
      equidistantBaseCost (cycleCost v c_f h k) c₀ H (Nstar + 1) := by
  dsimp only; have hle := algConvexEquidistantCount_le_upperBound hc hH
  rw [algConvexEquidistantCount_def] at hle ⊢
  exact equidistantBaseCost_le_succ_of_greedyEquidistantCount_lt _ c₀ H (by omega)

/-- Global base-case optimality of `algConvexEquidistantPolicy` when `0 < H` and `cycleCost` is
convex on `[0, H]`. -/
theorem isOptimalBase_algConvexEquidistantPolicy {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k)) :
    IsOptimalBase (cycleCost v c_f h k) c₀ (algConvexEquidistantPolicy c₀ v c_f h k hH.le) := by
  set C := cycleCost v c_f h k; set Nstar := algConvexEquidistantCount c₀ v c_f h k H
  intro pi; rw [algConvexEquidistantPolicy_def, baseCost_equidistant]
  have hstop := equidistantBaseCost_algConvexEquidistantCount_le_succ hc hH.le
  have hminN : equidistantBaseCost C c₀ H Nstar ≤ equidistantBaseCost C c₀ H pi.N := by
    rcases le_or_gt pi.N Nstar with hle | hgt
    · dsimp only [Nstar] at hle ⊢; rw [algConvexEquidistantCount_def] at hle ⊢
      exact equidistantBaseCost_greedyEquidistantCount_le_of_le C c₀ H (Nat.zero_le _) hle
    · exact equidistantBaseCost_mono_of_le_succ c₀ hH.le hConv (by simp) zero_le hstop hgt.le
  exact le_trans hminN (equidistantBaseCost_le_baseCost_of_le c₀ hConv pi.T_le_horizon)

/-- Under convex cycle costs on `[0, H]`, the equidistant cost at `algConvexEquidistantCount`
equals `minBaseCost`. -/
theorem equidistantBaseCost_algConvexEquidistantCount_eq_minBaseCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) (cycleCost v c_f h k)) :
    equidistantBaseCost (cycleCost v c_f h k) c₀ H (algConvexEquidistantCount c₀ v c_f h k H) =
      minBaseCost H (cycleCost v c_f h k) c₀ := by
  have heq := (isOptimalBase_algConvexEquidistantPolicy hc hH hConv).baseCost_eq_minBaseCost
  rwa [algConvexEquidistantPolicy_def, baseCost_equidistant] at heq

/-! ### Hybrid Search and Global Optimality for S-Shaped Cycle Costs -/

private lemma ceil_div_sub_one_le_iff {H x : ℝ} (hx : 0 < x) (N : ℕ) :
    ⌈H / x - 1⌉₊ ≤ N ↔ H / ((N : ℝ) + 1) ≤ x := by
  have hN1 : 0 < (N : ℝ) + 1 := by positivity
  rw [Nat.ceil_le, sub_le_iff_le_add, div_le_iff₀ hx, div_le_iff₀ hN1, mul_comm]

/-- Equidistant count examined in the first phase of the S-shaped search from `⌈H / x - 1⌉₊`. -/
noncomputable def algSShapedEquidistantCount (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H x : ℝ) : ℕ :=
  greedyEquidistantCount (cycleCost v c_f h k) c₀ H ⌈H / x - 1⌉₊
    (⌊(equidistantBaseCost (cycleCost v c_f h k) c₀ H ⌈H / x - 1⌉₊ + v 0) / (c₀ - v 0)⌋₊ + 1)

/-- Unfolding equation for `algSShapedEquidistantCount`. -/
theorem algSShapedEquidistantCount_def (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H x : ℝ) :
    algSShapedEquidistantCount c₀ v c_f h k H x = greedyEquidistantCount (cycleCost v c_f h k) c₀ H
      ⌈H / x - 1⌉₊
      (⌊(equidistantBaseCost (cycleCost v c_f h k) c₀ H ⌈H / x - 1⌉₊ + v 0) / (c₀ - v 0)⌋₊ + 1) :=
  by unfold algSShapedEquidistantCount; rfl

/-- The equidistant phase of the S-shaped search terminates at a true stopping point where
`equidistantBaseCost` no longer strictly decreases. -/
theorem equidistantBaseCost_algSShapedEquidistantCount_le_succ {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ} (hH : 0 ≤ H) :
    let C := cycleCost v c_f h k
    let Nstar := algSShapedEquidistantCount c₀ v c_f h k H x
    equidistantBaseCost C c₀ H Nstar ≤ equidistantBaseCost C c₀ H (Nstar + 1) := by
  dsimp only; rw [algSShapedEquidistantCount_def]
  set C := cycleCost v c_f h k; set N₀ := ⌈H / x - 1⌉₊
  set B := ⌊(equidistantBaseCost C c₀ H N₀ + v 0) / (c₀ - v 0)⌋₊
  refine equidistantBaseCost_le_succ_of_greedyEquidistantCount_lt C c₀ H (by_contra fun hge ↦ ?_)
  have heq : greedyEquidistantCount C c₀ H N₀ (B + 1) = N₀ + (B + 1) :=
    le_antisymm (greedyEquidistantCount_le_add C c₀ H N₀ (B + 1)) (not_lt.mp hge)
  have hdesc := equidistantBaseCost_greedyEquidistantCount_lt_of_lt C c₀ H le_rfl
    (by rw [heq]; omega : N₀ < _)
  have hnet := net_upgrade_mul_le_baseCost hc (UpgradePolicy.equidistant hH (N₀ + (B + 1)))
  rw [heq] at hdesc; rw [baseCost_equidistant, UpgradePolicy.equidistant_N, Nat.cast_add,
    Nat.cast_add, Nat.cast_one, add_mul] at hnet
  have hup := (div_lt_iff₀ hc.c₀_sub_salvage_zero_pos).mp
    (Nat.lt_floor_add_one ((equidistantBaseCost C c₀ H N₀ + v 0) / (c₀ - v 0)))
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N₀) hc.c₀_sub_salvage_zero_pos.le]
private lemma equidistantBaseCost_algSShapedEquidistantCount_le {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ}
    (hs : IsSShapedWithInflection (cycleCost v c_f h k) H x) {N : ℕ}
    (hNx : H / ((N : ℝ) + 1) ≤ x) :
    equidistantBaseCost (cycleCost v c_f h k) c₀ H (algSShapedEquidistantCount c₀ v c_f h k H x) ≤
      equidistantBaseCost (cycleCost v c_f h k) c₀ H N := by
  set C := cycleCost v c_f h k; set Nstar := algSShapedEquidistantCount c₀ v c_f h k H x
  have hN0 := (ceil_div_sub_one_le_iff hs.inflection_pos N).mpr hNx
  rcases le_or_gt N Nstar with hle | hgt
  · dsimp only [Nstar] at hle ⊢; rw [algSShapedEquidistantCount_def] at hle ⊢
    exact equidistantBaseCost_greedyEquidistantCount_le_of_le C c₀ H hN0 hle
  · refine equidistantBaseCost_mono_of_le_succ c₀ hs.horizon_pos.le hs.convex_left
      ((ceil_div_sub_one_le_iff hs.inflection_pos _).mp le_rfl) ?_
      (equidistantBaseCost_algSShapedEquidistantCount_le_succ hc hs.horizon_pos.le) hgt.le
    rw [algSShapedEquidistantCount_def]; exact le_greedyEquidistantCount C c₀ H _ _

/-- Continuity of `sShapedTailCost` on `[max(H / (N + 1), x), H]` when `0 ≤ x` and `1 ≤ N`. -/
theorem sShapedTailCost_continuousOn {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (H : ℝ) {x : ℝ} (hx0 : 0 ≤ x) {N : ℕ} (hN : 1 ≤ N) :
    ContinuousOn (sShapedTailCost (cycleCost v c_f h k) c₀ H N)
      (Set.Icc (max (H / ((N : ℝ) + 1)) x) H) := by
  have hC := cycleCost_continuousOn hc; have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let dom := Set.Icc (max (H / ((N : ℝ) + 1)) x) H
  have hsub : ContinuousOn (fun t : ℝ ↦ (H - t) / (N : ℝ)) dom :=
    (continuousOn_const.sub continuousOn_id).div_const (N : ℝ)
  have hterm1 : ContinuousOn (fun t : ℝ ↦ (N : ℝ) * cycleCost v c_f h k ((H - t) / (N : ℝ))) dom :=
    continuousOn_const.mul (hC.comp hsub fun t ht ↦ div_nonneg (sub_nonneg.mpr ht.2) hNpos.le)
  have hterm2 : ContinuousOn (fun t : ℝ ↦ cycleCost v c_f h k t) dom :=
    hC.comp continuousOn_id fun t ht ↦ le_trans hx0 (le_trans (le_max_right _ _) ht.1)
  have hconst : ContinuousOn (fun _ : ℝ ↦ (N : ℝ) * c₀) dom := continuousOn_const
  exact ((hconst.add hterm1).add hterm2).congr fun t _ ↦ sShapedTailCost_def _ c₀ H N t

/-- Minimizer `t* ∈ [max(H / (N + 1), x), H]` of `sShapedTailCost`, defaulting to `H` otherwise. -/
noncomputable def algSShapedOptimalTail (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H x : ℝ) (N : ℕ) : ℝ :=
  let s := Set.Icc (max (H / ((N : ℝ) + 1)) x) H
  by classical exact if hex : ∃ t ∈ s, IsMinOn (sShapedTailCost (cycleCost v c_f h k) c₀ H N) s t
    then Classical.choose hex else H
private lemma exists_isMinOn_sShapedTailCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ} (hx0 : 0 ≤ x) (hxH : x ≤ H) {N : ℕ}
    (hN : 1 ≤ N) : ∃ t ∈ Set.Icc (max (H / ((N : ℝ) + 1)) x) H,
      IsMinOn (sShapedTailCost (cycleCost v c_f h k) c₀ H N)
        (Set.Icc (max (H / ((N : ℝ) + 1)) x) H) t := by
  have hdiv : H / ((N : ℝ) + 1) ≤ H :=
    div_le_self (le_trans hx0 hxH) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  exact isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (max_le hdiv hxH))
    (sShapedTailCost_continuousOn hc H hx0 hN)

/-- Membership of `algSShapedOptimalTail` in `[max(H / (N + 1), x), H]`. -/
theorem algSShapedOptimalTail_mem_Icc {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ} (hx0 : 0 ≤ x) (hxH : x ≤ H) {N : ℕ}
    (hN : 1 ≤ N) :
    algSShapedOptimalTail c₀ v c_f h k H x N ∈ Set.Icc (max (H / ((N : ℝ) + 1)) x) H := by
  classical have hex := exists_isMinOn_sShapedTailCost hc hx0 hxH hN
  unfold algSShapedOptimalTail; dsimp only; split_ifs; exact (Classical.choose_spec hex).1

/-- `algSShapedOptimalTail` minimizes `sShapedTailCost` over `[max(H / (N + 1), x), H]`. -/
theorem isMinOn_algSShapedOptimalTail {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ} (hx0 : 0 ≤ x) (hxH : x ≤ H) {N : ℕ}
    (hN : 1 ≤ N) :
    IsMinOn (sShapedTailCost (cycleCost v c_f h k) c₀ H N)
      (Set.Icc (max (H / ((N : ℝ) + 1)) x) H) (algSShapedOptimalTail c₀ v c_f h k H x N) := by
  classical have hex := exists_isMinOn_sShapedTailCost hc hx0 hxH hN
  unfold algSShapedOptimalTail; dsimp only; split_ifs; exact (Classical.choose_spec hex).2
private lemma equidistantBaseCost_le_sShapedTailCost_at_inflection {H x : ℝ} {C : ℝ → ℝ}
    (c₀ : ℝ) (hxH : x ≤ H) (hConv : ConvexOn ℝ (Set.Icc 0 x) C) {N : ℕ} (hN : 1 ≤ N)
    (hHx : H / ((N : ℝ) + 1) ≤ x) :
    equidistantBaseCost C c₀ H N ≤ sShapedTailCost C c₀ H N x := by
  rw [equidistantBaseCost_def, sShapedTailCost_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hHx' := (div_le_iff₀ hN1pos).mp hHx; have hx0 : 0 ≤ x := by nlinarith
  have hmem1 : (H - x) / (N : ℝ) ∈ Set.Icc 0 x :=
    ⟨div_nonneg (sub_nonneg.mpr hxH) hNpos.le, (div_le_iff₀ hNpos).mpr (by linarith)⟩
  set a : ℝ := (N : ℝ) / ((N : ℝ) + 1); set b : ℝ := 1 / ((N : ℝ) + 1)
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_eq_one_iff_eq hN1pos.ne']
  have hcomb : a • ((H - x) / (N : ℝ)) + b • x = H / ((N : ℝ) + 1) := by
    simp only [smul_eq_mul, a, b]; field_simp [hNpos.ne', hN1pos.ne']; ring
  have hj := hConv.2 hmem1 ⟨hx0, le_rfl⟩ (by positivity) (by positivity) hab
  rw [hcomb] at hj; simp only [smul_eq_mul] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hN1pos.le
  have hsimp : ((N : ℝ) + 1) * (a * C ((H - x) / (N : ℝ)) + b * C x) =
      (N : ℝ) * C ((H - x) / (N : ℝ)) + C x := by dsimp [a, b]; field_simp [hN1pos.ne']
  rw [hsimp] at hmul; linarith

/-- Whenever `1 ≤ N` and `sShapedTailCost` at `algSShapedOptimalTail` is strictly below both `C(H)`
and `C^{N_eq}(H)`, the minimizer lies strictly inside `(x, H)`. -/
theorem algSShapedOptimalTail_mem_Ioo_of_lt {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ}
    (hs : IsSShapedWithInflection (cycleCost v c_f h k) H x) {N : ℕ} (hN : 1 ≤ N)
    (hlt : sShapedTailCost (cycleCost v c_f h k) c₀ H N
        (algSShapedOptimalTail c₀ v c_f h k H x N) <
      min (cycleCost v c_f h k H)
        (equidistantBaseCost (cycleCost v c_f h k) c₀ H
          (algSShapedEquidistantCount c₀ v c_f h k H x))) :
    algSShapedOptimalTail c₀ v c_f h k H x N ∈ Set.Ioo x H := by
  set C := cycleCost v c_f h k; set tstar := algSShapedOptimalTail c₀ v c_f h k H x N
  have hmem : tstar ∈ Set.Icc (max (H / ((N : ℝ) + 1)) x) H :=
    algSShapedOptimalTail_mem_Icc hc hs.inflection_pos.le hs.inflection_lt_horizon.le hN
  have hlt1 : sShapedTailCost C c₀ H N tstar < C H := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 := lt_of_lt_of_le hlt (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · rcases lt_or_eq_of_le (le_trans (le_max_right _ _) hmem.1) with hxt | heq
    · exact hxt
    · exfalso
      have hHx : H / ((N : ℝ) + 1) ≤ x := by linarith [le_max_left (H / ((N : ℝ) + 1)) x, hmem.1]
      have hgreedy := equidistantBaseCost_algSShapedEquidistantCount_le hc hs hHx
      have htail := equidistantBaseCost_le_sShapedTailCost_at_inflection c₀
        hs.inflection_lt_horizon.le hs.convex_left hN hHx
      rw [← heq] at hlt2; linarith
  · rcases lt_or_eq_of_le hmem.2 with htH | heq
    · exact htH
    · exfalso; rw [heq] at hlt1
      have hval : sShapedTailCost C c₀ H N H = (N : ℝ) * (c₀ - v 0) + C H := by
        rw [sShapedTailCost_def, sub_self, zero_div]; dsimp only [C]; rw [cycleCost_zero]; ring
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      linarith [mul_pos hNpos hc.c₀_sub_salvage_zero_pos]

private noncomputable def algSShapedInit (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (x : ℝ) : UpgradePolicy H × ℝ := by
  classical
  let C := cycleCost v c_f h k; let Neq := algSShapedEquidistantCount c₀ v c_f h k H x
  exact if C H < equidistantBaseCost C c₀ H Neq then (UpgradePolicy.noUpgrade hH, C H)
    else (UpgradePolicy.equidistant hH Neq, equidistantBaseCost C c₀ H Neq)
private noncomputable def algSShapedStep (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (x : ℝ) (m : ℕ)
    (prev : UpgradePolicy H × ℝ) : UpgradePolicy H × ℝ := by
  classical
  let tstar := algSShapedOptimalTail c₀ v c_f h k H x (m + 1)
  let ctail := sShapedTailCost (cycleCost v c_f h k) c₀ H (m + 1) tstar
  exact if hcond : 0 ≤ x ∧ tstar ∈ Set.Ioo x H ∧ ctail < prev.2 then
    (UpgradePolicy.sShapedTail (m + 1) (Nat.le_add_left 1 m) tstar
      (le_trans hcond.1 hcond.2.1.1.le) hcond.2.1.2.le, ctail) else prev
private noncomputable def algSShapedLoop (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (x : ℝ) : ℕ → UpgradePolicy H × ℝ
  | 0 => algSShapedInit c₀ v c_f h k hH x
  | m + 1 => algSShapedStep c₀ v c_f h k x m (algSShapedLoop c₀ v c_f h k hH x m)
private noncomputable def algSShapedCostStep (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H x : ℝ) (m : ℕ)
    (prev : ℝ) : ℝ := by
  classical
  let tstar := algSShapedOptimalTail c₀ v c_f h k H x (m + 1)
  let ctail := sShapedTailCost (cycleCost v c_f h k) c₀ H (m + 1) tstar
  exact if 0 ≤ x ∧ tstar ∈ Set.Ioo x H then min prev ctail else prev
private noncomputable def algSShapedCostLoop (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H x : ℝ) : ℕ → ℝ
  | 0 => min (cycleCost v c_f h k H)
      (equidistantBaseCost (cycleCost v c_f h k) c₀ H (algSShapedEquidistantCount c₀ v c_f h k H x))
  | m + 1 => algSShapedCostStep c₀ v c_f h k H x m (algSShapedCostLoop c₀ v c_f h k H x m)
private lemma algSShapedLoop_spec (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H) (x : ℝ)
    (m : ℕ) :
    baseCost (cycleCost v c_f h k) c₀ (algSShapedLoop c₀ v c_f h k hH x m).1 =
      (algSShapedLoop c₀ v c_f h k hH x m).2 ∧
    (algSShapedLoop c₀ v c_f h k hH x m).2 = algSShapedCostLoop c₀ v c_f h k H x m := by
  classical induction m with
  | zero =>
    change baseCost _ c₀ (algSShapedInit c₀ v c_f h k hH x).1 =
        (algSShapedInit c₀ v c_f h k hH x).2 ∧
      (algSShapedInit c₀ v c_f h k hH x).2 = min _ _
    unfold algSShapedInit; dsimp only; split_ifs with hlt
    · exact ⟨baseCost_noUpgrade _ c₀ hH, (min_eq_left hlt.le).symm⟩
    · exact ⟨baseCost_equidistant _ c₀ hH _, (min_eq_right (not_lt.mp hlt)).symm⟩
  | succ m ih =>
    change baseCost _ c₀ (algSShapedStep c₀ v c_f h k x m _).1 =
        (algSShapedStep c₀ v c_f h k x m _).2 ∧
      (algSShapedStep c₀ v c_f h k x m _).2 = algSShapedCostStep c₀ v c_f h k H x m _
    unfold algSShapedStep algSShapedCostStep; dsimp only; split_ifs with h1 h2 h2
    · exact ⟨by simp, by rw [← ih.2, min_eq_right h1.2.2.le]⟩
    · exact absurd ⟨h1.1, h1.2.1⟩ h2
    · refine ⟨ih.1, ?_⟩
      rw [ih.2, min_eq_left (not_lt.mp fun hlt ↦ h1 ⟨h2.1, h2.2, by rwa [ih.2]⟩)]
    · exact ih
private lemma algSShapedCostLoop_antitone (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H x : ℝ) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) :
    algSShapedCostLoop c₀ v c_f h k H x m₂ ≤ algSShapedCostLoop c₀ v c_f h k H x m₁ := by
  classical obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle; induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ ih
    change algSShapedCostStep c₀ v c_f h k H x (m₁ + d) _ ≤ _
    unfold algSShapedCostStep; dsimp only; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

/-- Upgrade policy returned by the S-shaped base-case search procedure. -/
noncomputable def algSShapedPolicy (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H) (x : ℝ) :
    UpgradePolicy H :=
  (algSShapedLoop c₀ v c_f h k hH x ⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊).1

/-- Minimum base-case cost value returned by the S-shaped search procedure. -/
noncomputable def algSShapedCost (c₀ : ℝ) (v c_f h k : ℝ → ℝ) (H x : ℝ) : ℝ :=
  algSShapedCostLoop c₀ v c_f h k H x ⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊

/-- The policy `algSShapedPolicy` achieves base cost equal to `algSShapedCost`. -/
@[simp] theorem baseCost_algSShapedPolicy (c₀ : ℝ) (v c_f h k : ℝ → ℝ) {H : ℝ} (hH : 0 ≤ H)
    (x : ℝ) :
    baseCost (cycleCost v c_f h k) c₀ (algSShapedPolicy c₀ v c_f h k hH x) =
      algSShapedCost c₀ v c_f h k H x := by
  unfold algSShapedPolicy algSShapedCost
  have hsp := algSShapedLoop_spec c₀ v c_f h k hH x
    ⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊
  exact hsp.1.trans hsp.2
private lemma concave_add_le_of_mem_Icc {x H : ℝ} {C : ℝ → ℝ} (hConc : ConcaveOn ℝ (Set.Icc x H) C)
    {a b : ℝ} (hax : x < a) (haH : a ≤ H) (hbx : x < b) (hyH : a + b - x ≤ H) :
    C x + C (a + b - x) ≤ C a + C b := by
  set y : ℝ := a + b - x; set Δ : ℝ := y - x
  have hΔ : 0 < Δ := by dsimp [Δ, y]; linarith
  have hx_mem : x ∈ Set.Icc x H := ⟨le_rfl, le_trans hax.le haH⟩
  have hy_mem : y ∈ Set.Icc x H := ⟨by dsimp [y]; linarith, hyH⟩
  set p : ℝ := (a - x) / Δ; set q : ℝ := (b - x) / Δ
  have hp : 0 ≤ p := div_nonneg (by linarith) hΔ.le
  have hq : 0 ≤ q := div_nonneg (by linarith) hΔ.le
  have hpq : p + q = 1 := by
    dsimp [p, q]; rw [← add_div, div_eq_one_iff_eq hΔ.ne']; dsimp [Δ, y]; ring
  have hqp : q + p = 1 := by linarith
  have hca : q • x + p • y = a := by
    simp only [smul_eq_mul, p, q]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ.ne']; dsimp [Δ, y]; ring
  have hcb : p • x + q • y = b := by
    simp only [smul_eq_mul, p, q]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ.ne']; dsimp [Δ, y]; ring
  have h1 := hConc.2 hx_mem hy_mem hq hp hqp; have h2 := hConc.2 hx_mem hy_mem hp hq hpq
  rw [hca] at h1; rw [hcb] at h2; simp only [smul_eq_mul] at h1 h2
  simpa [hpq, hqp] using (by linarith : (q + p) * C x + (p + q) * C y ≤ C a + C b)
private lemma exists_at_most_one_gt_inflection {H x : ℝ} {C : ℝ → ℝ} (c₀ : ℝ)
    (hs : IsSShapedWithInflection C H x) (pi : UpgradePolicy H) :
    ∃ pi' : UpgradePolicy H, pi'.N = pi.N ∧ baseCost C c₀ pi' ≤ baseCost C c₀ pi ∧
      ∀ i₁ i₂ : Fin (pi'.N + 1), x < pi'.T i₁ → x < pi'.T i₂ → i₁ = i₂ := by
  classical let cnt : ∀ p : UpgradePolicy H, ℕ :=
    fun p ↦ (Finset.univ.filter fun i : Fin (p.N + 1) ↦ x < p.T i).card
  suffices ∀ n : ℕ, ∀ p : UpgradePolicy H, cnt p ≤ n →
      ∃ pi' : UpgradePolicy H, pi'.N = p.N ∧ baseCost C c₀ pi' ≤ baseCost C c₀ p ∧
        ∀ i₁ i₂ : Fin (pi'.N + 1), x < pi'.T i₁ → x < pi'.T i₂ → i₁ = i₂ from
    this (cnt pi) pi le_rfl
  intro n; induction n with
  | zero =>
    intro p hp; refine ⟨p, rfl, le_rfl, fun i₁ _ hi₁ _ ↦ ?_⟩
    have hemp : (Finset.univ.filter fun i : Fin (p.N + 1) ↦ x < p.T i) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hp)
    have hmem : i₁ ∈ Finset.univ.filter fun i : Fin (p.N + 1) ↦ x < p.T i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩
    rw [hemp] at hmem; exact False.elim (Finset.notMem_empty i₁ hmem)
  | succ n ih =>
    intro p hp
    by_cases huniq : ∀ i₁ i₂ : Fin (p.N + 1), x < p.T i₁ → x < p.T i₂ → i₁ = i₂
    · exact ⟨p, rfl, le_rfl, huniq⟩
    · push Not at huniq; rcases huniq with ⟨i₁, i₂, hi₁, hi₂, hne⟩
      let T' : Fin (p.N + 1) → ℝ := fun k ↦
        if k = i₁ then x else if k = i₂ then p.T i₁ + p.T i₂ - x else p.T k
      have hpair_le : p.T i₁ + p.T i₂ ≤ H := by
        have hs2 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i₁, i₂} : Finset _)) fun k _ _ ↦ p.nonneg k
        rwa [Finset.sum_pair hne, p.sum_eq] at hs2
      have hnonneg' : ∀ k, 0 ≤ T' k := fun k ↦ by
        dsimp only [T']; split_ifs <;>
          [exact hs.inflection_pos.le; linarith [hi₁, hi₂, hs.inflection_pos]; exact p.nonneg k]
      have hi₁_mem : i₁ ∈ (Finset.univ : Finset (Fin (p.N + 1))) := Finset.mem_univ i₁
      have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin (p.N + 1))).erase i₁ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
      have hsum_pair : ∀ f : ℝ → ℝ, ∑ k : Fin (p.N + 1), f (T' k) =
          f x + f (p.T i₁ + p.T i₂ - x) + ∑ k ∈ (Finset.univ.erase i₁).erase i₂, f (p.T k) := by
        intro f; rw [← Finset.add_sum_erase _ _ hi₁_mem, ← Finset.add_sum_erase _ _ hi₂_mem]
        have hrest : ∑ k ∈ (Finset.univ.erase i₁).erase i₂, f (T' k) =
            ∑ k ∈ (Finset.univ.erase i₁).erase i₂, f (p.T k) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk' := Finset.mem_erase.mp hk
            simp [T', (Finset.mem_erase.mp hk'.2).1, hk'.1]
        simp [T', hne.symm, hrest, add_assoc]
      have hsum_orig : ∀ f : ℝ → ℝ, ∑ k : Fin (p.N + 1), f (p.T k) =
          f (p.T i₁) + f (p.T i₂) + ∑ k ∈ (Finset.univ.erase i₁).erase i₂, f (p.T k) := fun f ↦ by
        rw [← Finset.add_sum_erase _ _ hi₁_mem, ← Finset.add_sum_erase _ _ hi₂_mem, add_assoc]
      have hsum_eq' : ∑ k, T' k = H := by
        have h1 := hsum_pair id; have h2 := hsum_orig id
        simp only [id_eq] at h1 h2; linarith [p.sum_eq]
      let p₁ : UpgradePolicy H := ⟨p.N, T', hnonneg', hsum_eq'⟩
      have hcost_le : baseCost C c₀ p₁ ≤ baseCost C c₀ p := by
        rw [baseCost_def, baseCost_def]
        change (p.N : ℝ) * c₀ + ∑ k : Fin (p.N + 1), C (T' k) ≤
          (p.N : ℝ) * c₀ + ∑ k : Fin (p.N + 1), C (p.T k)
        rw [hsum_pair C, hsum_orig C]
        linarith [concave_add_le_of_mem_Icc hs.concave_right hi₁ (p.T_le_horizon i₁) hi₂
          (by linarith [hs.inflection_pos])]
      have hcnt_lt : cnt p₁ < cnt p := by
        dsimp only [cnt]
        have hsub : (Finset.univ.filter fun k : Fin (p.N + 1) ↦ x < T' k) ⊆
            (Finset.univ.filter fun k : Fin (p.N + 1) ↦ x < p.T k).erase i₁ := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [Finset.mem_erase, Finset.mem_filter]
          by_cases hk1 : k = i₁
          · subst hk1; simp [T'] at hk
          · refine ⟨hk1, Finset.mem_univ k, ?_⟩
            by_cases hk2 : k = i₂ <;> [exact hk2 ▸ hi₂; simpa [T', hk1, hk2] using hk]
        exact lt_of_le_of_lt (Finset.card_le_card hsub)
          (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩))
      obtain ⟨pi', hN', hcost', huniq'⟩ := ih p₁ (by omega)
      exact ⟨pi', hN', le_trans hcost' hcost_le, huniq'⟩
private lemma algSShapedCost_le_sShapedTailCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ}
    (hs : IsSShapedWithInflection (cycleCost v c_f h k) H x) {N : ℕ} (hN : 1 ≤ N)
    (hNB : N ≤ ⌊upperBoundUpgrades c₀ v (cycleCost v c_f h k) H⌋₊) {t : ℝ}
    (ht : t ∈ Set.Icc (max (H / ((N : ℝ) + 1)) x) H) :
    algSShapedCost c₀ v c_f h k H x ≤ sShapedTailCost (cycleCost v c_f h k) c₀ H N t := by
  classical set C := cycleCost v c_f h k; set B := ⌊upperBoundUpgrades c₀ v C H⌋₊
  set tstar := algSShapedOptimalTail c₀ v c_f h k H x N
  have hmin := isMinOn_algSShapedOptimalTail hc hs.inflection_pos.le hs.inflection_lt_horizon.le hN
  refine le_trans ?_ (hmin ht); unfold algSShapedCost
  have h0_le : algSShapedCostLoop c₀ v c_f h k H x B ≤ algSShapedCostLoop c₀ v c_f h k H x 0 :=
    algSShapedCostLoop_antitone c₀ v c_f h k H x (Nat.zero_le B)
  by_cases hlt0 : sShapedTailCost C c₀ H N tstar <
      min (C H) (equidistantBaseCost C c₀ H (algSShapedEquidistantCount c₀ v c_f h k H x))
  · have hIoo := algSShapedOptimalTail_mem_Ioo_of_lt hc hs hN hlt0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hstep : algSShapedCostLoop c₀ v c_f h k H x (m + 1) ≤
        sShapedTailCost C c₀ H (m + 1) tstar := by
      change algSShapedCostStep c₀ v c_f h k H x m _ ≤ _
      unfold algSShapedCostStep; dsimp only; split_ifs with hcond <;>
        [exact min_le_right _ _; exact False.elim (hcond ⟨hs.inflection_pos.le, hIoo⟩)]
    exact le_trans (algSShapedCostLoop_antitone c₀ v c_f h k H x hNB) hstep
  · push Not at hlt0; exact le_trans h0_le hlt0

/-- Global base-case optimality of `algSShapedPolicy` for any S-shaped cycle cost function with
inflection point `x ∈ (0, H)`. -/
theorem isOptimalBase_algSShapedPolicy {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ}
    (hs : IsSShapedWithInflection (cycleCost v c_f h k) H x) :
    IsOptimalBase (cycleCost v c_f h k) c₀
      (algSShapedPolicy c₀ v c_f h k hs.horizon_pos.le x) := by
  set C := cycleCost v c_f h k; set B := ⌊upperBoundUpgrades c₀ v C H⌋₊
  intro pi; rw [baseCost_algSShapedPolicy]
  have h0_min : algSShapedCost c₀ v c_f h k H x ≤
      min (C H) (equidistantBaseCost C c₀ H (algSShapedEquidistantCount c₀ v c_f h k H x)) :=
    algSShapedCostLoop_antitone c₀ v c_f h k H x (Nat.zero_le B)
  rcases Nat.eq_zero_or_pos pi.N with hN0 | hNpos
  · rw [baseCost_eq_of_N_eq_zero C c₀ hN0]; exact le_trans h0_min (min_le_left _ _)
  · by_cases hNB : pi.N ≤ B
    · obtain ⟨pi', hN', hcost', huniq⟩ := exists_at_most_one_gt_inflection c₀ hs pi
      refine le_trans ?_ hcost'
      have hN'pos : 1 ≤ pi'.N := by omega
      have hN'B : pi'.N ≤ B := by omega
      by_cases hall_le : ∀ i : Fin (pi'.N + 1), pi'.T i ≤ x
      · have hsum_le : H ≤ ((pi'.N : ℝ) + 1) * x := by
          simpa [pi'.sum_eq, nsmul_eq_mul] using
            Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hall_le i
        have hHx : H / ((pi'.N : ℝ) + 1) ≤ x := (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hgreedy := equidistantBaseCost_algSShapedEquidistantCount_le hc hs hHx
        exact le_trans (le_trans h0_min (min_le_right _ _))
          (le_trans hgreedy (equidistantBaseCost_le_baseCost_of_le c₀ hs.convex_left hall_le))
      · push Not at hall_le; rcases hall_le with ⟨i₀, hi₀⟩
        set t : ℝ := pi'.T i₀; let s : Finset (Fin (pi'.N + 1)) := Finset.univ.erase i₀
        have hs_card : s.card = pi'.N := by simp [s, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        have hs_le : ∀ i ∈ s, pi'.T i ≤ x := fun i hi ↦ by
          by_contra hgt; push Not at hgt; exact (Finset.mem_erase.mp hi).1 (huniq i i₀ hgt hi₀)
        have hs_sum : ∑ i ∈ s, pi'.T i = H - t := by
          have htot := Finset.add_sum_erase Finset.univ pi'.T (Finset.mem_univ i₀)
          rw [pi'.sum_eq] at htot; dsimp [s, t] at htot ⊢; linarith
        have hNcast_pos : (0 : ℝ) < (pi'.N : ℝ) := by exact_mod_cast hN'pos
        have hsum_le_x : H - t ≤ (pi'.N : ℝ) * x := by
          simpa [← hs_sum, hs_card, nsmul_eq_mul] using Finset.sum_le_sum hs_le
        have hHt_le : H / ((pi'.N : ℝ) + 1) ≤ t := by
          rw [div_le_iff₀ (by positivity)]; linarith [mul_lt_mul_of_pos_left hi₀ hNcast_pos]
        have ht_mem : t ∈ Set.Icc (max (H / ((pi'.N : ℝ) + 1)) x) H :=
          ⟨max_le hHt_le hi₀.le, pi'.T_le_horizon i₀⟩
        have hw1 : ∑ _i ∈ s, (pi'.N : ℝ)⁻¹ = 1 := by
          simp [hs_card, nsmul_eq_mul, mul_inv_cancel₀ hNcast_pos.ne']
        have hj := hs.convex_left.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hNcast_pos.le) hw1
          fun i hi ↦ ⟨pi'.nonneg i, hs_le i hi⟩
        have havg : (∑ i ∈ s, (pi'.N : ℝ)⁻¹ • pi'.T i) = (H - t) / (pi'.N : ℝ) := by
          simp only [smul_eq_mul, ← Finset.mul_sum, hs_sum, div_eq_inv_mul]
        have hrhs : (∑ i ∈ s, (pi'.N : ℝ)⁻¹ • C (pi'.T i)) =
            (pi'.N : ℝ)⁻¹ * ∑ i ∈ s, C (pi'.T i) := by simp only [smul_eq_mul, ← Finset.mul_sum]
        rw [havg, hrhs] at hj; have hmul := mul_le_mul_of_nonneg_left hj hNcast_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hNcast_pos.ne', one_mul] at hmul
        have hsplitC := Finset.add_sum_erase Finset.univ (fun i ↦ C (pi'.T i)) (Finset.mem_univ i₀)
        have htail_le : sShapedTailCost C c₀ H pi'.N t ≤ baseCost C c₀ pi' := by
          rw [sShapedTailCost_def, baseCost_def, ← hsplitC]; dsimp [s, t] at hmul ⊢; linarith
        exact le_trans (algSShapedCost_le_sShapedTailCost hc hs hN'pos hN'B ht_mem) htail_le
    · push Not at hNB
      have hgt : upperBoundUpgrades c₀ v C H < (pi.N : ℝ) :=
        lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hNB)
      rw [upperBoundUpgrades_def, div_lt_iff₀ hc.c₀_sub_salvage_zero_pos] at hgt
      linarith [net_upgrade_mul_le_baseCost hc pi, le_trans h0_min (min_le_left _ _)]

/-- Under S-shaped cycle costs with inflection point `x ∈ (0, H)`, `algSShapedCost` equals
`minBaseCost`. -/
theorem algSShapedCost_eq_minBaseCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ}
    (hs : IsSShapedWithInflection (cycleCost v c_f h k) H x) :
    algSShapedCost c₀ v c_f h k H x = minBaseCost H (cycleCost v c_f h k) c₀ := by
  have heq := (isOptimalBase_algSShapedPolicy hc hs).baseCost_eq_minBaseCost
  rwa [baseCost_algSShapedPolicy] at heq

/-! ### Shared Backward Dynamic Programming Engine and Policy Splitting Lemmas -/

private lemma subHorizon_tail_eq {H : ℝ} (sched : OverhaulSchedule H) (j : Fin sched.m)
    {a b : ℕ} (hbm : b ≤ (sched.tail j).m) :
    (sched.tail j).subHorizon a b = sched.subHorizon (j.1 + 1 + a) (j.1 + 1 + b) := by
  conv_lhs => rw [OverhaulSchedule.subHorizon_def]
  conv_rhs => rw [OverhaulSchedule.subHorizon_def]
  refine Finset.sum_bij
    (fun (i : Fin ((sched.tail j).m + 1)) _ ↦
      (⟨j.1 + 1 + i.1, by have := i.2; simp at this; omega⟩ : Fin (sched.m + 1)))
    (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by rw [Fin.ext_iff] at h ⊢; dsimp at h; omega)
    (fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1 - (j.1 + 1), by have := hbm; simp; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, by ext; dsimp; omega⟩)
    (fun i _ ↦ OverhaulSchedule.tail_M sched j i)
private noncomputable def backwardDPCostInner {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (c₀ : ℝ) (l : ℕ) (nextCost : ∀ r : ℕ, l < r → ℝ) : ℕ → ℝ
  | 0 => pieceCost (sched.subHorizon l sched.m)
  | k + 1 => min (backwardDPCostInner sched pieceCost c₀ l nextCost k)
      (pieceCost (sched.subHorizon l (l + k)) + c₀ + nextCost (l + k + 1) (by omega))
private noncomputable def backwardDPCostStage {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (c₀ : ℝ) (l : ℕ) : ℝ :=
  if _hl : l < sched.m then
    backwardDPCostInner sched pieceCost c₀ l
      (fun r _ ↦ backwardDPCostStage sched pieceCost c₀ r) (sched.m - l)
  else pieceCost (sched.subHorizon l sched.m)
termination_by sched.m - l
private noncomputable def dpPolStep {H : ℝ} (sched : OverhaulSchedule H)
    (piecePolicy : ∀ L : ℝ, 0 ≤ L → UpgradePolicy L) {l j : ℕ} (hlj : l ≤ j) (hjm : j < sched.m)
    (prevCost cand : ℝ) (prevPol : UpgradePolicy (sched.subHorizon l sched.m))
    (rightPol : UpgradePolicy (sched.subHorizon (j + 1) sched.m)) :
    UpgradePolicy (sched.subHorizon l sched.m) := by
  classical exact if cand < prevCost then
    ((piecePolicy (sched.subHorizon l j) (sched.subHorizon_nonneg l j)).concat
      rightPol).castHorizon (sched.subHorizon_add_subHorizon hlj hjm.le) else prevPol
private noncomputable def backwardDPPolInner {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (piecePolicy : ∀ L : ℝ, 0 ≤ L → UpgradePolicy L) (c₀ : ℝ)
    (l : ℕ) (nextCost : ∀ r : ℕ, l < r → ℝ)
    (nextPol : ∀ r : ℕ, l < r → r ≤ sched.m → UpgradePolicy (sched.subHorizon r sched.m)) :
    ∀ k : ℕ, l + k ≤ sched.m → UpgradePolicy (sched.subHorizon l sched.m)
  | 0, _ => piecePolicy (sched.subHorizon l sched.m) (sched.subHorizon_nonneg l sched.m)
  | k + 1, hk =>
      dpPolStep sched piecePolicy (Nat.le_add_right l k) hk
        (backwardDPCostInner sched pieceCost c₀ l nextCost k)
        (pieceCost (sched.subHorizon l (l + k)) + c₀ + nextCost (l + k + 1) (by omega))
        (backwardDPPolInner sched pieceCost piecePolicy c₀ l nextCost nextPol k (by omega))
        (nextPol (l + k + 1) (by omega) hk)
private noncomputable def backwardDPPolStage {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (piecePolicy : ∀ L : ℝ, 0 ≤ L → UpgradePolicy L) (c₀ : ℝ)
    (l : ℕ) : UpgradePolicy (sched.subHorizon l sched.m) :=
  if _hl : l < sched.m then
    backwardDPPolInner sched pieceCost piecePolicy c₀ l
      (fun r _ ↦ backwardDPCostStage sched pieceCost c₀ r)
      (fun r _ _ ↦ backwardDPPolStage sched pieceCost piecePolicy c₀ r) (sched.m - l) (by omega)
  else piecePolicy (sched.subHorizon l sched.m) (sched.subHorizon_nonneg l sched.m)
termination_by sched.m - l
private lemma backwardDPCostInner_antitone {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (c₀ : ℝ) (l : ℕ) (nextCost : ∀ r : ℕ, l < r → ℝ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    backwardDPCostInner sched pieceCost c₀ l nextCost k₂ ≤
      backwardDPCostInner sched pieceCost c₀ l nextCost k₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; clear hk
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (min_le_left _ _) ih
private lemma backwardDPCostStage_of_ge {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (c₀ : ℝ) {l : ℕ} (hl : sched.m ≤ l) :
    backwardDPCostStage sched pieceCost c₀ l = pieceCost (sched.subHorizon l sched.m) := by
  rw [backwardDPCostStage]; split_ifs <;> [omega; rfl]
private lemma backwardDPPolStage_of_ge {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (piecePolicy : ∀ L : ℝ, 0 ≤ L → UpgradePolicy L) (c₀ : ℝ)
    {l : ℕ} (hl : sched.m ≤ l) :
    backwardDPPolStage sched pieceCost piecePolicy c₀ l =
      piecePolicy (sched.subHorizon l sched.m) (sched.subHorizon_nonneg l sched.m) := by
  rw [backwardDPPolStage]; split_ifs <;> [omega; rfl]
private lemma backwardDPCostStage_le_noSplit {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (c₀ : ℝ) (l : ℕ) :
    backwardDPCostStage sched pieceCost c₀ l ≤ pieceCost (sched.subHorizon l sched.m) := by
  rw [backwardDPCostStage]; split_ifs <;>
    [exact backwardDPCostInner_antitone sched pieceCost c₀ l _ (Nat.zero_le _); exact le_rfl]
private lemma backwardDPCostStage_le_split {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (c₀ : ℝ) {l j : ℕ} (hlj : l ≤ j) (hjm : j < sched.m) :
    backwardDPCostStage sched pieceCost c₀ l ≤
      pieceCost (sched.subHorizon l j) + c₀ + backwardDPCostStage sched pieceCost c₀ (j + 1) := by
  have hl : l < sched.m := lt_of_le_of_lt hlj hjm
  rw [backwardDPCostStage]; split_ifs; set k₀ : ℕ := j - l
  refine le_trans (backwardDPCostInner_antitone sched pieceCost c₀ l
    (fun r _ ↦ backwardDPCostStage sched pieceCost c₀ r) (by omega : k₀ + 1 ≤ sched.m - l)) ?_
  have hj1 : l + k₀ = j := by omega
  refine le_trans (min_le_right _ _) ?_; dsimp only; rw [hj1]
private lemma backwardDPCostStage_tail {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (c₀ : ℝ) (j : Fin sched.m) {a : ℕ} (ha : a ≤ (sched.tail j).m) :
    backwardDPCostStage (sched.tail j) pieceCost c₀ a =
      backwardDPCostStage sched pieceCost c₀ (j.1 + 1 + a) := by
  suffices ∀ rem : ℕ, ∀ a ≤ (sched.tail j).m, (sched.tail j).m - a = rem →
      backwardDPCostStage (sched.tail j) pieceCost c₀ a =
        backwardDPCostStage sched pieceCost c₀ (j.1 + 1 + a) from
    this ((sched.tail j).m - a) a ha rfl
  intro rem; induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro a ha hrem
    by_cases hal : a < (sched.tail j).m
    · have hjl : j.1 + 1 + a < sched.m := by have := hal; simp at this; omega
      have hlen : sched.m - (j.1 + 1 + a) = (sched.tail j).m - a := by simp; omega
      rw [backwardDPCostStage]; conv_rhs => rw [backwardDPCostStage]
      split_ifs
      have hinner : ∀ k : ℕ, a + k ≤ (sched.tail j).m →
          backwardDPCostInner (sched.tail j) pieceCost c₀ a
            (fun r _ ↦ backwardDPCostStage (sched.tail j) pieceCost c₀ r) k =
          backwardDPCostInner sched pieceCost c₀ (j.1 + 1 + a)
            (fun r _ ↦ backwardDPCostStage sched pieceCost c₀ r) k := by
        intro k; induction k with
        | zero =>
          intro _; change pieceCost ((sched.tail j).subHorizon a (sched.tail j).m) =
            pieceCost (sched.subHorizon (j.1 + 1 + a) sched.m)
          rw [subHorizon_tail_eq sched j le_rfl]
          have hshift : j.1 + 1 + (sched.tail j).m = sched.m := by simp; omega
          rw [hshift]
        | succ k ihk =>
          intro hk
          change min _ (pieceCost ((sched.tail j).subHorizon a (a + k)) + c₀ +
              backwardDPCostStage (sched.tail j) pieceCost c₀ (a + k + 1)) =
            min _ (pieceCost (sched.subHorizon (j.1 + 1 + a) (j.1 + 1 + a + k)) + c₀ +
              backwardDPCostStage sched pieceCost c₀ (j.1 + 1 + a + k + 1))
          have hsub : (sched.tail j).subHorizon a (a + k) =
              sched.subHorizon (j.1 + 1 + a) (j.1 + 1 + a + k) := by
            simpa [Nat.add_assoc] using subHorizon_tail_eq sched j (by omega : a + k ≤ _)
          have hnext : backwardDPCostStage (sched.tail j) pieceCost c₀ (a + k + 1) =
              backwardDPCostStage sched pieceCost c₀ (j.1 + 1 + a + k + 1) := by
            have hidx : j.1 + 1 + (a + k + 1) = j.1 + 1 + a + k + 1 := by omega
            rw [← hidx]; exact ih ((sched.tail j).m - (a + k + 1)) (by omega) (a + k + 1) hk rfl
          rw [ihk (by omega), hsub, hnext]
      rw [hlen]; exact hinner ((sched.tail j).m - a) (by omega)
    · have ha_eq : a = (sched.tail j).m := by omega
      subst ha_eq; have hshift : j.1 + 1 + (sched.tail j).m = sched.m := by simp; omega
      rw [backwardDPCostStage_of_ge _ _ _ le_rfl, backwardDPCostStage_of_ge _ _ _ (by omega),
        subHorizon_tail_eq sched j le_rfl, hshift]
private lemma backwardDPStage_rel {H : ℝ} (sched : OverhaulSchedule H)
    (pieceCost : ℝ → ℝ) (piecePolicy : ∀ L : ℝ, 0 ≤ L → UpgradePolicy L) (c₀ : ℝ)
    (R : ∀ l : ℕ, UpgradePolicy (sched.subHorizon l sched.m) → ℝ → Prop)
    (hbase : ∀ l : ℕ, R l (piecePolicy _ (sched.subHorizon_nonneg l sched.m))
      (pieceCost (sched.subHorizon l sched.m)))
    (hstep : ∀ {l j : ℕ} (hlj : l ≤ j) (hjm : j < sched.m)
      {pol : UpgradePolicy (sched.subHorizon (j + 1) sched.m)} {cst : ℝ}, R (j + 1) pol cst →
      R l (((piecePolicy _ (sched.subHorizon_nonneg l j)).concat pol).castHorizon
        (sched.subHorizon_add_subHorizon hlj hjm.le)) (pieceCost (sched.subHorizon l j) + c₀ + cst))
    (l : ℕ) : R l (backwardDPPolStage sched pieceCost piecePolicy c₀ l)
      (backwardDPCostStage sched pieceCost c₀ l) := by
  classical
  suffices ∀ rem : ℕ, ∀ l : ℕ, sched.m - l = rem →
      R l (backwardDPPolStage sched pieceCost piecePolicy c₀ l)
        (backwardDPCostStage sched pieceCost c₀ l) from this (sched.m - l) l rfl
  intro rem; induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro l hrem
    by_cases hl : l < sched.m
    · rw [backwardDPPolStage, backwardDPCostStage]; split_ifs
      have hinner : ∀ k : ℕ, (hk : l + k ≤ sched.m) →
          R l (backwardDPPolInner sched pieceCost piecePolicy c₀ l
            (fun r _ ↦ backwardDPCostStage sched pieceCost c₀ r)
            (fun r _ _ ↦ backwardDPPolStage sched pieceCost piecePolicy c₀ r) k hk)
            (backwardDPCostInner sched pieceCost c₀ l
              (fun r _ ↦ backwardDPCostStage sched pieceCost c₀ r) k) := by
        intro k; induction k with
        | zero => intro _; exact hbase l
        | succ k ihk =>
          intro hk
          change R l (dpPolStep sched piecePolicy (Nat.le_add_right l k) hk _ _ _ _) (min _ _)
          unfold dpPolStep; split_ifs with hlt
          · rw [min_eq_right hlt.le]
            exact hstep (Nat.le_add_right l k) hk
              (ih (sched.m - (l + k + 1)) (by omega) (l + k + 1) rfl)
          · rw [min_eq_left (not_lt.mp hlt)]; exact ihk (by omega)
      exact hinner (sched.m - l) (by omega)
    · have hge : sched.m ≤ l := by omega
      rw [backwardDPPolStage_of_ge _ _ _ _ hge, backwardDPCostStage_of_ge _ _ _ hge]; exact hbase l
private noncomputable def stageOffCount {H : ℝ} (sched : OverhaulSchedule H) (l : ℕ)
    {L : ℝ} (pi : UpgradePolicy L) : ℕ := by
  classical exact (Finset.univ.filter fun n : Fin pi.N ↦
    ∀ r : ℕ, l ≤ r → r < sched.m → pi.upgradeTime n ≠ sched.subHorizon l r).card
private lemma stageOffCount_zero_eq_offOverhaulCount {H : ℝ} (sched : OverhaulSchedule H)
    (pi : UpgradePolicy (sched.subHorizon 0 sched.m)) :
    stageOffCount sched 0 pi = offOverhaulCount sched (pi.castHorizon sched.subHorizon_zero_m) := by
  classical unfold stageOffCount; rw [offOverhaulCount_def]
  exact Finset.card_bij
    (fun (n : Fin pi.N) _ ↦ (⟨n.1, by simp⟩ : Fin (pi.castHorizon sched.subHorizon_zero_m).N))
    (fun n hn ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
      intro j; rw [UpgradePolicy.castHorizon_upgradeTime, sched.overhaulMoment_eq_subHorizon j]
      exact hn j.1 (Nat.zero_le _) j.2)
    (fun _ _ _ _ h ↦ by rw [Fin.ext_iff] at h ⊢; exact h)
    (fun b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨b.1, b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r _ hrm ↦ ?_⟩, rfl⟩
      have hb' := hb ⟨r, hrm⟩
      rwa [UpgradePolicy.castHorizon_upgradeTime,
        sched.overhaulMoment_eq_subHorizon ⟨r, hrm⟩] at hb')
private lemma stageOffCount_le_N {H : ℝ} (sched : OverhaulSchedule H) (l : ℕ) {L : ℝ}
    (pi : UpgradePolicy L) : stageOffCount sched l pi ≤ pi.N := by
  classical unfold stageOffCount; exact le_trans (Finset.card_filter_le _ _) (by simp)
private lemma stageOffCount_noUpgrade {H : ℝ} (sched : OverhaulSchedule H) (l : ℕ) {L : ℝ}
    (hL : 0 ≤ L) : stageOffCount sched l (UpgradePolicy.noUpgrade hL) = 0 :=
  Nat.eq_zero_of_le_zero (le_trans (stageOffCount_le_N sched l _) (by simp))
private lemma stageOffCount_concat_le {H : ℝ} (sched : OverhaulSchedule H) {l j : ℕ}
    (hlj : l ≤ j) (hjm : j < sched.m) (pi₁ : UpgradePolicy (sched.subHorizon l j))
    (pi₂ : UpgradePolicy (sched.subHorizon (j + 1) sched.m)) :
    stageOffCount sched l
      ((pi₁.concat pi₂).castHorizon (sched.subHorizon_add_subHorizon hlj hjm.le)) ≤
      pi₁.N + stageOffCount sched (j + 1) pi₂ := by
  classical
  set pic := (pi₁.concat pi₂).castHorizon (sched.subHorizon_add_subHorizon hlj hjm.le)
  unfold stageOffCount
  let S := Finset.univ.filter fun n : Fin pic.N ↦
    ∀ r : ℕ, l ≤ r → r < sched.m → pic.upgradeTime n ≠ sched.subHorizon l r
  change S.card ≤ _
  rw [(Finset.card_filter_add_card_filter_not (s := S) (fun n : Fin pic.N ↦ n.1 < pi₁.N)).symm]
  refine Nat.add_le_add ?_ ?_
  · have hsub : (S.filter fun n ↦ n.1 < pi₁.N) ⊆
        Finset.univ.filter (fun n : Fin pic.N ↦ n.1 < pi₁.N) :=
      fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ n, (Finset.mem_filter.mp hn).2⟩
    exact le_trans (Finset.card_le_card hsub) (card_filter_val_lt (by simp [pic]; omega)).le
  · have hne_mid : ∀ n ∈ S.filter (fun n ↦ ¬ n.1 < pi₁.N), n.1 ≠ pi₁.N := fun n hn heq ↦ by
      have hnS := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
      have hmid : n = ⟨pi₁.N, by simp [pic]; omega⟩ := Fin.ext heq
      have hut : pic.upgradeTime n = sched.subHorizon l j := by
        rw [hmid, UpgradePolicy.castHorizon_upgradeTime]
        exact UpgradePolicy.concat_upgradeTime_mid pi₁ pi₂
      exact hnS j hlj hjm hut
    rcases Nat.eq_zero_or_pos pi₂.N with hpi2_0 | hpi2_pos
    · have hemp : S.filter (fun n ↦ ¬ n.1 < pi₁.N) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun n hn ↦ by
          have hn_lt : n.1 < pi₁.N + 1 + 0 := by have := n.2; simpa [pic, hpi2_0] using this
          exact hne_mid n hn (by have := (Finset.mem_filter.mp hn).2; omega)
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · refine Finset.card_le_card_of_injOn
        (fun n : Fin pic.N ↦ if _h : pi₁.N + 1 ≤ n.1 then
          ⟨n.1 - (pi₁.N + 1), by have := n.2; simp [pic] at this; omega⟩ else ⟨0, hpi2_pos⟩)
        (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h ↦ ?_)
      · rw [Finset.mem_coe] at hn
        have hgt : pi₁.N + 1 ≤ n.1 := by
          have := (Finset.mem_filter.mp hn).2; have := hne_mid n hn; omega
        simp only [hgt, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        intro r hjr hrm heq_r
        set k : Fin pi₂.N := ⟨n.1 - (pi₁.N + 1), by have := n.2; simp [pic] at this; omega⟩
        have hn_eq : n = ⟨pi₁.N + 1 + k.1, by simp [pic]⟩ := by ext; dsimp [k]; omega
        have hut : pic.upgradeTime n = sched.subHorizon l j + pi₂.upgradeTime k := by
          rw [hn_eq, UpgradePolicy.castHorizon_upgradeTime]
          exact UpgradePolicy.concat_upgradeTime_right pi₁ pi₂ k
        rw [heq_r, sched.subHorizon_add_subHorizon hlj (by omega : j ≤ r)] at hut
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2 r (by omega) hrm hut
      · rw [Finset.mem_coe] at hn₁ hn₂
        have hgt1 : pi₁.N + 1 ≤ n₁.1 := by
          have := (Finset.mem_filter.mp hn₁).2; have := hne_mid n₁ hn₁; omega
        have hgt2 : pi₁.N + 1 ≤ n₂.1 := by
          have := (Finset.mem_filter.mp hn₂).2; have := hne_mid n₂ hn₂; omega
        simp only [hgt1, hgt2, ↓reduceDIte, Fin.ext_iff] at h; ext; omega
private lemma exists_pos_cycles_le {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H)
    (pi : UpgradePolicy H) :
    ∃ pi' : UpgradePolicy H, (∀ i, 0 < pi'.T i) ∧
      offOverhaulCount sched pi' ≤ offOverhaulCount sched pi ∧
      baseCost (cycleCost v c_f h k) c₀ pi' ≤ baseCost (cycleCost v c_f h k) c₀ pi := by
  suffices ∀ n : ℕ, ∀ p : UpgradePolicy H, p.N = n →
      ∃ pi' : UpgradePolicy H, (∀ i, 0 < pi'.T i) ∧
        offOverhaulCount sched pi' ≤ offOverhaulCount sched p ∧
        baseCost (cycleCost v c_f h k) c₀ pi' ≤ baseCost (cycleCost v c_f h k) c₀ p from
    this pi.N pi rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hp
    by_cases hpos : ∀ i, 0 < p.T i
    · exact ⟨p, hpos, le_rfl, le_rfl⟩
    · push Not at hpos; rcases hpos with ⟨i, hi_le⟩
      have hi0 : p.T i = 0 := le_antisymm hi_le (p.nonneg i)
      rcases Nat.eq_zero_or_pos p.N with hN0 | hNpos
      · exfalso; linarith [T_eq_horizon_of_N_eq_zero hN0 i, sched.horizon_pos]
      · obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hNpos)
        let i₀ : Fin (N' + 2) := ⟨i.1, by omega⟩
        have hi₀_eq : p.T (Fin.cast (by omega) i₀) = 0 := by
          have hcast : Fin.cast (by omega : N' + 2 = p.N + 1) i₀ = i := rfl
          rw [hcast]; exact hi0
        let p₁ := p.eraseCycle hN' i₀ hi₀_eq
        have hbase := baseCost_eraseCycle (cycleCost v c_f h k) c₀ p hN' i₀ hi₀_eq
        rw [cycleCost_zero] at hbase
        obtain ⟨pi', hpos', hoff', hbase'⟩ := ih N' (by omega) p₁ rfl
        exact ⟨pi', hpos',
          le_trans hoff' (offOverhaulCount_eraseCycle_le sched p hN' i₀ hi₀_eq),
          le_trans hbase' (by linarith [hc.c₀_sub_salvage_zero_pos])⟩
private lemma split_first_overhaul_decomposition {H : ℝ} (C : ℝ → ℝ) (c₀ : ℝ)
    (sched : OverhaulSchedule H) (pi : UpgradePolicy H) (hpos : ∀ i, 0 < pi.T i)
    (hex : ∃ n : Fin pi.N, ∃ j : Fin sched.m, pi.upgradeTime n = sched.overhaulMoment j) :
    ∃ (j₀ : Fin sched.m) (piL : UpgradePolicy (sched.subHorizon 0 j₀.1))
      (piR : UpgradePolicy (sched.subHorizon (j₀.1 + 1) sched.m)),
      baseCost C c₀ pi = baseCost C c₀ piL + c₀ + baseCost C c₀ piR ∧
      offOverhaulCount sched pi = piL.N + offOverhaulCount (sched.tail j₀) piR := by
  classical let hitSet := Finset.univ.filter fun n : Fin pi.N ↦
    ∃ j : Fin sched.m, pi.upgradeTime n = sched.overhaulMoment j
  have hne : hitSet.Nonempty := by
    rcases hex with ⟨n, hj⟩; exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, hj⟩⟩
  let n₀ : Fin pi.N := hitSet.min' hne
  obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem hitSet hne)).2
  have hn₀_min : ∀ n : Fin pi.N, n.1 < n₀.1 →
      ∀ j : Fin sched.m, pi.upgradeTime n ≠ sched.overhaulMoment j := fun n hlt j heq ↦
    absurd (Fin.le_def.mp (Finset.min'_le hitSet n
      (Finset.mem_filter.mpr ⟨Finset.mem_univ n, ⟨j, heq⟩⟩))) (by omega)
  have hL_eq : pi.upgradeTime n₀ = sched.subHorizon 0 j₀.1 :=
    hj₀.trans (sched.overhaulMoment_eq_subHorizon j₀)
  have hR_eq : H - pi.upgradeTime n₀ = sched.subHorizon (j₀.1 + 1) sched.m := by
    linarith [sched.overhaulMoment_add_subHorizon j₀]
  let piL : UpgradePolicy (sched.subHorizon 0 j₀.1) := (pi.splitLeft n₀).castHorizon hL_eq
  let piR : UpgradePolicy (sched.subHorizon (j₀.1 + 1) sched.m) :=
    (pi.splitRight n₀).castHorizon hR_eq
  refine ⟨j₀, piL, piR, ?_, ?_⟩
  · have hbc := congrArg (baseCost C c₀) (UpgradePolicy.concat_splitLeft_splitRight pi n₀).symm
    rw [baseCost_castHorizon, baseCost_concat] at hbc; simpa [piL, piR] using hbc
  · rw [offOverhaulCount_def, offOverhaulCount_def]
    let offS := Finset.univ.filter fun n : Fin pi.N ↦
      ∀ j : Fin sched.m, pi.upgradeTime n ≠ sched.overhaulMoment j
    change offS.card = _
    rw [(Finset.card_filter_add_card_filter_not (s := offS) (fun n : Fin pi.N ↦ n.1 < n₀.1)).symm]
    congr 1
    · have hoffL_eq : (offS.filter fun n ↦ n.1 < n₀.1) =
          Finset.univ.filter (fun n : Fin pi.N ↦ n.1 < n₀.1) := by
        ext n; simp only [offS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn₀_min n h, h⟩⟩
      rw [hoffL_eq, card_filter_val_lt (Nat.le_of_lt n₀.2)]; rfl
    · have hrec := UpgradePolicy.concat_splitLeft_splitRight pi n₀
      have hright_ut : ∀ k : Fin piR.N,
          pi.upgradeTime ⟨n₀.1 + 1 + k.1, by have := k.2; simp [piR] at this; omega⟩ =
            sched.overhaulMoment j₀ + piR.upgradeTime k := by
        intro k; have hk_lt : k.1 < (pi.splitRight n₀).N := by simpa [piR] using k.2
        let k0 : Fin (pi.splitRight n₀).N := ⟨k.1, hk_lt⟩
        have hut := UpgradePolicy.concat_upgradeTime_right (pi.splitLeft n₀) (pi.splitRight n₀) k0
        have hpi_ut : ∀ (p₁ p₂ : UpgradePolicy H) (hp : p₁ = p₂) (m : Fin p₁.N),
            p₁.upgradeTime m = p₂.upgradeTime ⟨m.1, hp ▸ m.2⟩ := fun _ _ hp _ ↦ by subst hp; rfl
        have hidx_lt : (pi.splitLeft n₀).N + 1 + k0.1 <
            ((pi.splitLeft n₀).concat (pi.splitRight n₀)).N := by
          simp only [UpgradePolicy.concat_N, k0]; omega
        have hlhs := hpi_ut _ pi hrec ⟨(pi.splitLeft n₀).N + 1 + k0.1, hidx_lt⟩
        rw [UpgradePolicy.castHorizon_upgradeTime] at hlhs
        have hval_r : (pi.splitRight n₀).upgradeTime k0 = piR.upgradeTime k :=
          (UpgradePolicy.castHorizon_upgradeTime hR_eq (pi.splitRight n₀) k).symm
        rw [hval_r] at hut
        have hlhs' : pi.upgradeTime ⟨n₀.1 + 1 + k.1, by have := k.2; simp [piR] at this; omega⟩ =
            pi.upgradeTime n₀ + piR.upgradeTime k := by
          simpa [k0, UpgradePolicy.splitLeft_N] using hlhs.symm.trans hut
        rwa [hj₀] at hlhs'
      refine Finset.card_bij
        (fun (n : Fin pi.N) hn ↦ (⟨n.1 - (n₀.1 + 1), by
          rw [Finset.mem_filter] at hn
          have hne : n.1 ≠ n₀.1 := fun hv ↦ (Finset.mem_filter.mp hn.1).2 j₀ (Fin.ext hv ▸ hj₀)
          simp [piR]; omega⟩ : Fin piR.N))
        (fun n hn ↦ by
          rw [Finset.mem_filter] at hn; have hn_off := (Finset.mem_filter.mp hn.1).2
          have hne_val : n.1 ≠ n₀.1 := fun hv ↦ hn_off j₀ (Fin.ext hv ▸ hj₀)
          set k : Fin piR.N := ⟨n.1 - (n₀.1 + 1), by have := hn.2; simp [piR]; omega⟩
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ k, fun r heq_r ↦ ?_⟩
          have hn_idx : n = ⟨n₀.1 + 1 + k.1, by have := k.2; simp [piR] at this; omega⟩ := by
            ext; dsimp [k]; have := hn.2; omega
          have hut := hright_ut k
          rw [← hn_idx, heq_r, sched.overhaulMoment_tail j₀ r] at hut; exact hn_off _ hut)
        (fun n₁ hn₁ n₂ hn₂ h ↦ by
          rw [Finset.mem_filter] at hn₁ hn₂
          have hne1 : n₁.1 ≠ n₀.1 := fun hv ↦ (Finset.mem_filter.mp hn₁.1).2 j₀ (Fin.ext hv ▸ hj₀)
          have hne2 : n₂.1 ≠ n₀.1 := fun hv ↦ (Finset.mem_filter.mp hn₂.1).2 j₀ (Fin.ext hv ▸ hj₀)
          have := hn₁.2; have := hn₂.2; rw [Fin.ext_iff] at h ⊢; dsimp at h; omega)
        (fun k hk ↦ by
          rw [Finset.mem_filter] at hk
          let n : Fin pi.N := ⟨n₀.1 + 1 + k.1, by have := k.2; simp [piR] at this; omega⟩
          refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ n, fun j hj_eq ↦ ?_⟩, by dsimp [n]; omega⟩, by ext; dsimp [n]; omega⟩
          have hut_lt : sched.overhaulMoment j₀ < pi.upgradeTime n := by
            rw [← hj₀]; exact pi.upgradeTime_strictMono hpos (Fin.lt_def.mpr (by dsimp [n]; omega))
          have hj_val : j₀.1 < j.1 := Fin.lt_def.mp <| by
            by_contra hj_le; push Not at hj_le
            linarith [sched.overhaulMoment_strictMono.monotone hj_le]
          let r : Fin (sched.tail j₀).m := ⟨j.1 - (j₀.1 + 1), by simp; omega⟩
          have hj_idx : (⟨j₀.1 + 1 + r.1, by have := r.2; simp at this; omega⟩ : Fin sched.m) = j :=
            by ext; dsimp [r]; omega
          have htail_om := sched.overhaulMoment_tail j₀ r; rw [hj_idx] at htail_om
          have hut := hright_ut k
          change pi.upgradeTime n = sched.overhaulMoment j₀ + piR.upgradeTime k at hut
          exact hk.2 r (by linarith))

/-! ### Overhaul-Only Backward Dynamic Programming -/

/-- Optimal overhaul-only cost on suffix stage `l` covering `sched.subHorizon l sched.m`. -/
noncomputable def dpOverhaulOnlyStageCost {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ : ℝ) (l : ℕ) : ℝ := backwardDPCostStage sched C c₀ l

/-- Optimal overhaul-only policy on suffix stage `l` covering `sched.subHorizon l sched.m`. -/
noncomputable def dpOverhaulOnlyStagePolicy {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ : ℝ) (l : ℕ) : UpgradePolicy (sched.subHorizon l sched.m) :=
  backwardDPPolStage sched C (fun _ hL ↦ UpgradePolicy.noUpgrade hL) c₀ l

/-- Boundary value of `dpOverhaulOnlyStageCost` at `l = sched.m`. -/
@[simp]
theorem dpOverhaulOnlyStageCost_base {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ) :
    dpOverhaulOnlyStageCost C sched c₀ sched.m = C (sched.subHorizon sched.m sched.m) := by
  unfold dpOverhaulOnlyStageCost; exact backwardDPCostStage_of_ge sched C c₀ le_rfl

/-- Bellman upper bound against executing zero upgrades on suffix stage `l`. -/
theorem dpOverhaulOnlyStageCost_le_noUpgrade {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ : ℝ) (l : ℕ) : dpOverhaulOnlyStageCost C sched c₀ l ≤ C (sched.subHorizon l sched.m) := by
  unfold dpOverhaulOnlyStageCost; exact backwardDPCostStage_le_noSplit sched C c₀ l

/-- Bellman transition inequality on `[l, sched.m]` splitting at overhaul index `j`. -/
theorem dpOverhaulOnlyStageCost_le_split {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ : ℝ) {l j : ℕ} (hlj : l ≤ j) (hjm : j < sched.m) :
    dpOverhaulOnlyStageCost C sched c₀ l ≤
      C (sched.subHorizon l j) + c₀ + dpOverhaulOnlyStageCost C sched c₀ (j + 1) := by
  unfold dpOverhaulOnlyStageCost; exact backwardDPCostStage_le_split sched C c₀ hlj hjm

/-- Optimal overhaul-only total cost returned by backward dynamic programming over `sched`. -/
noncomputable def dpOverhaulOnlyCost {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ) :
    ℝ := dpOverhaulOnlyStageCost C sched c₀ 0

/-- Unfolding equation for `dpOverhaulOnlyCost`. -/
theorem dpOverhaulOnlyCost_def {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ) :
    dpOverhaulOnlyCost C sched c₀ = dpOverhaulOnlyStageCost C sched c₀ 0 := by
  unfold dpOverhaulOnlyCost; rfl

/-- Optimal overhaul-only upgrade policy returned by backward dynamic programming over `sched`. -/
noncomputable def dpOverhaulOnlyPolicy {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ) :
    UpgradePolicy H := (dpOverhaulOnlyStagePolicy C sched c₀ 0).castHorizon sched.subHorizon_zero_m

/-- Unfolding equation for `dpOverhaulOnlyPolicy`. -/
theorem dpOverhaulOnlyPolicy_def {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ) :
    dpOverhaulOnlyPolicy C sched c₀ =
      (dpOverhaulOnlyStagePolicy C sched c₀ 0).castHorizon sched.subHorizon_zero_m := by
  unfold dpOverhaulOnlyPolicy; rfl

/-- Suffix stage `j + 1` of `dpOverhaulOnlyStageCost` equals `dpOverhaulOnlyCost` on `tail j`. -/
theorem dpOverhaulOnlyStageCost_tail {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ : ℝ)
    (j : Fin sched.m) :
    dpOverhaulOnlyStageCost C sched c₀ (j.1 + 1) = dpOverhaulOnlyCost C (sched.tail j) c₀ := by
  rw [dpOverhaulOnlyCost_def]; unfold dpOverhaulOnlyStageCost
  exact (backwardDPCostStage_tail sched C c₀ j (Nat.zero_le _)).symm
private lemma dpOverhaulOnlyStage_invariant {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ : ℝ) (l : ℕ) : stageOffCount sched l (dpOverhaulOnlyStagePolicy C sched c₀ l) = 0 ∧
      baseCost C c₀ (dpOverhaulOnlyStagePolicy C sched c₀ l) =
        dpOverhaulOnlyStageCost C sched c₀ l := by
  unfold dpOverhaulOnlyStagePolicy dpOverhaulOnlyStageCost
  refine backwardDPStage_rel sched C (fun _ hL ↦ UpgradePolicy.noUpgrade hL) c₀
    (fun r pol cst ↦ stageOffCount sched r pol = 0 ∧ baseCost C c₀ pol = cst)
    (fun r ↦ ⟨stageOffCount_noUpgrade sched r _, baseCost_noUpgrade C c₀ _⟩)
    (fun {r j} hlj hjm {pol cst} ⟨hoff, hbc⟩ ↦ ⟨?_, ?_⟩) l
  · have hle := stageOffCount_concat_le sched hlj hjm
      (UpgradePolicy.noUpgrade (sched.subHorizon_nonneg r j)) pol
    rw [UpgradePolicy.noUpgrade_N, zero_add, hoff] at hle; exact Nat.eq_zero_of_le_zero hle
  · rw [baseCost_castHorizon, baseCost_concat, baseCost_noUpgrade, hbc]

/-- Every upgrade executed by `dpOverhaulOnlyPolicy` coincides with a planned overhaul moment. -/
@[simp] theorem offOverhaulCount_dpOverhaulOnlyPolicy {H : ℝ} (C : ℝ → ℝ)
    (sched : OverhaulSchedule H) (c₀ : ℝ) :
    offOverhaulCount sched (dpOverhaulOnlyPolicy C sched c₀) = 0 := by
  rw [dpOverhaulOnlyPolicy_def, ← stageOffCount_zero_eq_offOverhaulCount]
  exact (dpOverhaulOnlyStage_invariant C sched c₀ 0).1

/-- Base cost of `dpOverhaulOnlyPolicy` equals `dpOverhaulOnlyCost`. -/
@[simp] theorem baseCost_dpOverhaulOnlyPolicy {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ : ℝ) : baseCost C c₀ (dpOverhaulOnlyPolicy C sched c₀) = dpOverhaulOnlyCost C sched c₀ := by
  rw [dpOverhaulOnlyPolicy_def, baseCost_castHorizon, dpOverhaulOnlyCost_def]
  exact (dpOverhaulOnlyStage_invariant C sched c₀ 0).2

/-- Total cost of `dpOverhaulOnlyPolicy` equals `dpOverhaulOnlyCost` for any penalty `c_d`. -/
@[simp] theorem totalCost_dpOverhaulOnlyPolicy {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ c_d : ℝ) :
    totalCost C sched c₀ c_d (dpOverhaulOnlyPolicy C sched c₀) = dpOverhaulOnlyCost C sched c₀ := by
  rw [totalCost_def, offOverhaulCount_dpOverhaulOnlyPolicy, Nat.cast_zero, zero_mul, zero_add,
    baseCost_dpOverhaulOnlyPolicy]

/-- Bellman optimality of `dpOverhaulOnlyCost` over all policies with `offOverhaulCount = 0`. -/
theorem dpOverhaulOnlyCost_le_of_offOverhaulCount_zero {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) (c_d : ℝ)
    {pi : UpgradePolicy H} (hoff : offOverhaulCount sched pi = 0) :
    dpOverhaulOnlyCost (cycleCost v c_f h k) sched c₀ ≤
      totalCost (cycleCost v c_f h k) sched c₀ c_d pi := by
  set C := cycleCost v c_f h k
  suffices ∀ m_val : ℕ, ∀ {H' : ℝ} (sc : OverhaulSchedule H'), sc.m = m_val →
      ∀ p : UpgradePolicy H', offOverhaulCount sc p = 0 →
        dpOverhaulOnlyCost C sc c₀ ≤ totalCost C sc c₀ c_d p from this sched.m sched rfl pi hoff
  intro m_val; induction m_val using Nat.strong_induction_on with
  | ind m_val ih =>
    intro H' sc hsc p hp_off
    obtain ⟨p', hpos', hoff', hbase'⟩ := exists_pos_cycles_le hc sc p
    have hp'_off : offOverhaulCount sc p' = 0 := Nat.eq_zero_of_le_zero (hp_off ▸ hoff')
    rw [totalCost_def, hp_off, Nat.cast_zero, zero_mul, zero_add]; refine le_trans ?_ hbase'
    rcases Nat.eq_zero_or_pos p'.N with hN0 | hNpos
    · rw [baseCost_eq_of_N_eq_zero C c₀ hN0, dpOverhaulOnlyCost_def]
      simpa using dpOverhaulOnlyStageCost_le_noUpgrade C sc c₀ 0
    · have hex : ∃ n : Fin p'.N, ∃ j : Fin sc.m, p'.upgradeTime n = sc.overhaulMoment j :=
        ⟨⟨0, hNpos⟩, (offOverhaulCount_eq_zero_iff sc p').mp hp'_off ⟨0, hNpos⟩⟩
      obtain ⟨j₀, piL, piR, hbc_eq, hoff_eq⟩ :=
        split_first_overhaul_decomposition C c₀ sc p' hpos' hex
      rw [hp'_off] at hoff_eq
      have hpiL_N : piL.N = 0 := by omega
      have hpiR_off : offOverhaulCount (sc.tail j₀) piR = 0 := by omega
      have htail_ih := ih (sc.tail j₀).m (by simp [← hsc]; omega) (sc.tail j₀) rfl piR hpiR_off
      rw [totalCost_def, hpiR_off, Nat.cast_zero, zero_mul, zero_add] at htail_ih
      have hsplit := dpOverhaulOnlyStageCost_le_split C sc c₀ (Nat.zero_le j₀.1) j₀.2
      rw [← dpOverhaulOnlyCost_def, dpOverhaulOnlyStageCost_tail] at hsplit
      rw [hbc_eq, baseCost_eq_of_N_eq_zero C c₀ hpiL_N]; linarith

/-- `dpOverhaulOnlyCost` is the exact least total cost over overhaul-only upgrade policies. -/
theorem isLeast_dpOverhaulOnlyCost {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (sched : OverhaulSchedule H) (c_d : ℝ) :
    IsLeast (totalCost (cycleCost v c_f h k) sched c₀ c_d ''
        {pi : UpgradePolicy H | offOverhaulCount sched pi = 0})
      (dpOverhaulOnlyCost (cycleCost v c_f h k) sched c₀) := by
  refine ⟨⟨dpOverhaulOnlyPolicy (cycleCost v c_f h k) sched c₀,
      offOverhaulCount_dpOverhaulOnlyPolicy _ sched c₀,
      totalCost_dpOverhaulOnlyPolicy _ sched c₀ c_d⟩, ?_⟩
  rintro _ ⟨pi, hpi, rfl⟩; exact dpOverhaulOnlyCost_le_of_offOverhaulCount_zero hc sched c_d hpi

/-! ### General Backward Dynamic Programming -/

/-- Adding a non-negative off-overhaul penalty `c_d ≥ 0` to `c₀` preserves `CostAssumptions`. -/
theorem CostAssumptions.add_nonneg {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) :
    CostAssumptions (c₀ + c_d) v c_f h k :=
  { hc with c₀_pos := by linarith [hc.c₀_pos]
            salvage_zero_lt := by linarith [hc.salvage_zero_lt] }

/-- Optimal base-case policy on horizon `L ≥ 0` with penalized upgrade cost `c₀ + c_d`. -/
noncomputable def penalizedSubproblemPolicy (C : ℝ → ℝ) (c₀ c_d : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    UpgradePolicy L := by
  classical exact if hex : ∃ pi : UpgradePolicy L, IsOptimalBase C (c₀ + c_d) pi then
    Classical.choose hex else UpgradePolicy.noUpgrade hL

/-- Under `CostAssumptions` and `c_d ≥ 0`, `penalizedSubproblemPolicy` solves the `(c₀ + c_d)` base
subproblem on `L ≥ 0`. -/
theorem isOptimalBase_penalizedSubproblemPolicy {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {L : ℝ} (hL : 0 ≤ L) :
    IsOptimalBase (cycleCost v c_f h k) (c₀ + c_d)
      (penalizedSubproblemPolicy (cycleCost v c_f h k) c₀ c_d hL) := by
  classical have hex := exists_isOptimalBase (hc.add_nonneg hcd) hL
  unfold penalizedSubproblemPolicy; split_ifs; exact Classical.choose_spec hex

/-- Penalized base cost of `penalizedSubproblemPolicy` equals `minBaseCost` at `c₀ + c_d`. -/
theorem penalizedBaseCost_penalizedSubproblemPolicy {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {L : ℝ} (hL : 0 ≤ L) :
    penalizedBaseCost (cycleCost v c_f h k) c₀ c_d
      (penalizedSubproblemPolicy (cycleCost v c_f h k) c₀ c_d hL) =
      minBaseCost L (cycleCost v c_f h k) (c₀ + c_d) := by
  rw [penalizedBaseCost_def]
  exact (isOptimalBase_penalizedSubproblemPolicy hc hcd hL).baseCost_eq_minBaseCost

/-- Optimal general cost on suffix stage `l` covering `sched.subHorizon l sched.m`. -/
noncomputable def dpGeneralStageCost {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ c_d : ℝ) (l : ℕ) : ℝ :=
  backwardDPCostStage sched (fun L ↦ minBaseCost L C (c₀ + c_d)) c₀ l

/-- Optimal general policy on suffix stage `l` covering `sched.subHorizon l sched.m`. -/
noncomputable def dpGeneralStagePolicy {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ c_d : ℝ) (l : ℕ) : UpgradePolicy (sched.subHorizon l sched.m) :=
  backwardDPPolStage sched (fun L ↦ minBaseCost L C (c₀ + c_d))
    (fun _ hL ↦ penalizedSubproblemPolicy C c₀ c_d hL) c₀ l

/-- Boundary value of `dpGeneralStageCost` at `l = sched.m`. -/
@[simp] theorem dpGeneralStageCost_base {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ c_d : ℝ) : dpGeneralStageCost C sched c₀ c_d sched.m =
      minBaseCost (sched.subHorizon sched.m sched.m) C (c₀ + c_d) := by
  unfold dpGeneralStageCost; exact backwardDPCostStage_of_ge sched _ c₀ le_rfl

/-- Bellman upper bound against executing no overhaul-aligned upgrades on suffix stage `l`. -/
theorem dpGeneralStageCost_le_noOverhaul {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ c_d : ℝ) (l : ℕ) :
    dpGeneralStageCost C sched c₀ c_d l ≤
      minBaseCost (sched.subHorizon l sched.m) C (c₀ + c_d) := by
  unfold dpGeneralStageCost; exact backwardDPCostStage_le_noSplit sched _ c₀ l

/-- Bellman transition inequality on `[l, sched.m]` splitting at overhaul index `j`. -/
theorem dpGeneralStageCost_le_split {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H)
    (c₀ c_d : ℝ) {l j : ℕ} (hlj : l ≤ j) (hjm : j < sched.m) :
    dpGeneralStageCost C sched c₀ c_d l ≤ minBaseCost (sched.subHorizon l j) C (c₀ + c_d) + c₀ +
      dpGeneralStageCost C sched c₀ c_d (j + 1) := by
  unfold dpGeneralStageCost; exact backwardDPCostStage_le_split sched _ c₀ hlj hjm

/-- Optimal general total cost returned by backward dynamic programming over `sched`. -/
noncomputable def dpGeneralCost {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ) :
    ℝ := dpGeneralStageCost C sched c₀ c_d 0

/-- Unfolding equation for `dpGeneralCost`. -/
theorem dpGeneralCost_def {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ) :
    dpGeneralCost C sched c₀ c_d = dpGeneralStageCost C sched c₀ c_d 0 := by
  unfold dpGeneralCost; rfl

/-- Optimal general upgrade policy returned by backward dynamic programming over `sched`. -/
noncomputable def dpGeneralPolicy {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ) :
    UpgradePolicy H := (dpGeneralStagePolicy C sched c₀ c_d 0).castHorizon sched.subHorizon_zero_m

/-- Unfolding equation for `dpGeneralPolicy`. -/
theorem dpGeneralPolicy_def {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ) :
    dpGeneralPolicy C sched c₀ c_d =
      (dpGeneralStagePolicy C sched c₀ c_d 0).castHorizon sched.subHorizon_zero_m := by
  unfold dpGeneralPolicy; rfl

/-- Suffix stage `j + 1` of `dpGeneralStageCost` equals `dpGeneralCost` on `sched.tail j`. -/
theorem dpGeneralStageCost_tail {H : ℝ} (C : ℝ → ℝ) (sched : OverhaulSchedule H) (c₀ c_d : ℝ)
    (j : Fin sched.m) :
    dpGeneralStageCost C sched c₀ c_d (j.1 + 1) = dpGeneralCost C (sched.tail j) c₀ c_d := by
  rw [dpGeneralCost_def]; unfold dpGeneralStageCost
  exact (backwardDPCostStage_tail sched (fun L ↦ minBaseCost L C (c₀ + c_d)) c₀ j
    (Nat.zero_le _)).symm
private lemma single_piece_stage_cost_le {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {H : ℝ} (sched : OverhaulSchedule H)
    (l : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    let pi := penalizedSubproblemPolicy (cycleCost v c_f h k) c₀ c_d hL
    (stageOffCount sched l pi : ℝ) * c_d + baseCost (cycleCost v c_f h k) c₀ pi ≤
      minBaseCost L (cycleCost v c_f h k) (c₀ + c_d) := by
  dsimp only; set C := cycleCost v c_f h k; set pi := penalizedSubproblemPolicy C c₀ c_d hL
  have hleN : (stageOffCount sched l pi : ℝ) * c_d ≤ (pi.N : ℝ) * c_d :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (stageOffCount_le_N sched l pi)) hcd
  have hpen : (pi.N : ℝ) * c_d + baseCost C c₀ pi = minBaseCost L C (c₀ + c_d) := by
    rw [← penalizedBaseCost_penalizedSubproblemPolicy hc hcd hL, penalizedBaseCost_def,
      baseCost_def, baseCost_def]; ring
  linarith
private lemma dpGeneralStage_cost_bound {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {H : ℝ} (sched : OverhaulSchedule H)
    (l : ℕ) : let C := cycleCost v c_f h k; let pol := dpGeneralStagePolicy C sched c₀ c_d l
    (stageOffCount sched l pol : ℝ) * c_d + baseCost C c₀ pol ≤
      dpGeneralStageCost C sched c₀ c_d l := by
  set C := cycleCost v c_f h k; unfold dpGeneralStagePolicy dpGeneralStageCost
  refine backwardDPStage_rel sched (fun L ↦ minBaseCost L C (c₀ + c_d))
    (fun _ hL ↦ penalizedSubproblemPolicy C c₀ c_d hL) c₀
    (fun r pol cst ↦ (stageOffCount sched r pol : ℝ) * c_d + baseCost C c₀ pol ≤ cst)
    (fun r ↦ single_piece_stage_cost_le hc hcd sched r _)
    (fun {r j} hlj hjm {pol cst} ih_step ↦ ?_) l
  set pi₁ := penalizedSubproblemPolicy C c₀ c_d (sched.subHorizon_nonneg r j)
  have hoff := stageOffCount_concat_le sched hlj hjm pi₁ pol
  have hoff_mul : (stageOffCount sched r
      ((pi₁.concat pol).castHorizon (sched.subHorizon_add_subHorizon hlj hjm.le)) : ℝ) * c_d ≤
      ((pi₁.N : ℝ) + (stageOffCount sched (j + 1) pol : ℝ)) * c_d := by
    exact_mod_cast mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hoff) hcd
  have hpen1 : (pi₁.N : ℝ) * c_d + baseCost C c₀ pi₁ =
      minBaseCost (sched.subHorizon r j) C (c₀ + c_d) := by
    rw [← penalizedBaseCost_penalizedSubproblemPolicy hc hcd (sched.subHorizon_nonneg r j),
      penalizedBaseCost_def, baseCost_def, baseCost_def]; ring
  rw [baseCost_castHorizon, baseCost_concat]; linarith

/-- Feasibility upper bound: under `CostAssumptions` and `c_d ≥ 0`, the realized total cost of
`dpGeneralPolicy` is at most `dpGeneralCost`. -/
theorem totalCost_dpGeneralPolicy_le {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {H : ℝ} (sched : OverhaulSchedule H) :
    totalCost (cycleCost v c_f h k) sched c₀ c_d
      (dpGeneralPolicy (cycleCost v c_f h k) sched c₀ c_d) ≤
      dpGeneralCost (cycleCost v c_f h k) sched c₀ c_d := by
  rw [totalCost_def, dpGeneralPolicy_def, ← stageOffCount_zero_eq_offOverhaulCount,
    baseCost_castHorizon, dpGeneralCost_def]
  exact dpGeneralStage_cost_bound hc hcd sched 0

/-- Global lower bound: under `CostAssumptions` and `c_d ≥ 0`, `dpGeneralCost` is at most the total
cost of any upgrade policy `pi`. -/
theorem dpGeneralCost_le_totalCost {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {H : ℝ} (sched : OverhaulSchedule H)
    (pi : UpgradePolicy H) : dpGeneralCost (cycleCost v c_f h k) sched c₀ c_d ≤
      totalCost (cycleCost v c_f h k) sched c₀ c_d pi := by
  set C := cycleCost v c_f h k; have hc_pen := hc.add_nonneg hcd
  suffices ∀ m_val : ℕ, ∀ {H' : ℝ} (sc : OverhaulSchedule H'), sc.m = m_val →
      ∀ p : UpgradePolicy H', dpGeneralCost C sc c₀ c_d ≤ totalCost C sc c₀ c_d p from
    this sched.m sched rfl pi
  intro m_val; induction m_val using Nat.strong_induction_on with
  | ind m_val ih =>
    intro H' sc hsc p; obtain ⟨p', hpos', hoff', hbase'⟩ := exists_pos_cycles_le hc sc p
    have hp'_le : totalCost C sc c₀ c_d p' ≤ totalCost C sc c₀ c_d p := by
      rw [totalCost_def, totalCost_def]
      linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hoff') hcd]
    refine le_trans ?_ hp'_le
    by_cases hex : ∃ n : Fin p'.N, ∃ j : Fin sc.m, p'.upgradeTime n = sc.overhaulMoment j
    · obtain ⟨j₀, piL, piR, hbc_eq, hoff_eq⟩ :=
        split_first_overhaul_decomposition C c₀ sc p' hpos' hex
      have htot_eq : totalCost C sc c₀ c_d p' =
          baseCost C (c₀ + c_d) piL + c₀ + totalCost C (sc.tail j₀) c₀ c_d piR := by
        rw [totalCost_def, totalCost_def, hoff_eq, hbc_eq, baseCost_def (c₀ := c₀ + c_d),
          baseCost_def (c₀ := c₀) (pi := piL)]; push_cast; ring
      rw [htot_eq]
      have hleft := minBaseCost_le_baseCost hc_pen piL
      have hright := ih (sc.tail j₀).m (by simp [← hsc]; omega) (sc.tail j₀) rfl piR
      have hsplit := dpGeneralStageCost_le_split C sc c₀ c_d (Nat.zero_le j₀.1) j₀.2
      rw [← dpGeneralCost_def, dpGeneralStageCost_tail] at hsplit; linarith
    · push Not at hex
      have hoffN : offOverhaulCount sc p' = p'.N := (offOverhaulCount_eq_N_iff sc p').mpr hex
      rw [totalCost_eq_penalizedBaseCost_of_eq_N C sc c₀ c_d hoffN, penalizedBaseCost_def]
      have hle1 : dpGeneralCost C sc c₀ c_d ≤ minBaseCost H' C (c₀ + c_d) := by
        rw [dpGeneralCost_def]; simpa using dpGeneralStageCost_le_noOverhaul C sc c₀ c_d 0
      exact le_trans hle1 (minBaseCost_le_baseCost hc_pen p')

/-- Under `CostAssumptions` and `c_d ≥ 0`, the realized total cost of `dpGeneralPolicy` equals
`dpGeneralCost`. -/
theorem totalCost_dpGeneralPolicy_eq_dpGeneralCost {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {H : ℝ} (sched : OverhaulSchedule H) :
    totalCost (cycleCost v c_f h k) sched c₀ c_d
      (dpGeneralPolicy (cycleCost v c_f h k) sched c₀ c_d) =
      dpGeneralCost (cycleCost v c_f h k) sched c₀ c_d :=
  le_antisymm (totalCost_dpGeneralPolicy_le hc hcd sched)
    (dpGeneralCost_le_totalCost hc hcd sched _)

/-- Global optimality of `dpGeneralPolicy` under `CostAssumptions` and `c_d ≥ 0`. -/
theorem isOptimalTotal_dpGeneralPolicy {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {H : ℝ} (sched : OverhaulSchedule H) :
    IsOptimalTotal (cycleCost v c_f h k) sched c₀ c_d
      (dpGeneralPolicy (cycleCost v c_f h k) sched c₀ c_d) := fun pi ↦ by
  rw [totalCost_dpGeneralPolicy_eq_dpGeneralCost hc hcd sched]
  exact dpGeneralCost_le_totalCost hc hcd sched pi

/-- Under `CostAssumptions` and `c_d ≥ 0`, `dpGeneralCost` equals `minTotalCost`. -/
theorem dpGeneralCost_eq_minTotalCost {c₀ c_d : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) (hcd : 0 ≤ c_d) {H : ℝ} (sched : OverhaulSchedule H) :
    dpGeneralCost (cycleCost v c_f h k) sched c₀ c_d =
      minTotalCost (cycleCost v c_f h k) sched c₀ c_d := by
  rw [← totalCost_dpGeneralPolicy_eq_dpGeneralCost hc hcd sched]
  exact (isOptimalTotal_dpGeneralPolicy hc hcd sched).totalCost_eq_minTotalCost

end Papers.arxiv_2202_12128

end
