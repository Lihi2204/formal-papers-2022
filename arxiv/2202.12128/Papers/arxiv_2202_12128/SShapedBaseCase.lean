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

public import Papers.arxiv_2202_12128.BaseCase

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collaborative Planning of System Upgrades: S-Shaped and Piecewise Base-Case Analysis

This module analyzes the base-case upgrade planning problem (`c_d = 0`) over a finite asset
lifetime `H` under standard Lean axioms for S-shaped cycle cost functions (including both the
logistic illustrative example and the piecewise-quadratic non-equidistant spline benchmark) and for
general alternating piecewise convex-concave cycle cost functions.

## Main declarations

* `IsSShapedWithInflection.add_lt_add_of_gt`, `card_gt_inflection_le_one_of_isOptimalBase`,
  `exists_cycle_le_inflection_of_isOptimalBase`, `exists_structured_isOptimalBase_of_sShaped`,
  `exists_no_cycle_mem_Ioo_min_max_of_sShaped`, `sShapedCandidateSet`,
  `mem_sShapedCandidateSet_of_isOptimalBase_sShapedTail`: optimal policy structure, exclusion of
  intermediate cycle lengths, and first-order candidate sets under S-shaped cycle costs.
* `ex49Salvage`, `ex49_costAssumptions`, `ex49_cycleCost_mem_Ioo`, `ex49_deriv_cycleCost`,
  `ex49_deriv_symm`, `ex49_strictMonoOn_deriv_Iic`, `ex49_strictAntiOn_deriv_Ici`,
  `ex49_not_mem_Ioo_twenty_thirty_of_isOptimalBase`, `ex49_isSShapedWithInflection`,
  `ex49_sShapedCandidateSet_eq`, `ex49_sShapedCandidateSet_two_eq_empty`,
  `ex49_sShapedTail_pos_cost`, `ex49_optimal_structure`: logistic salvage value S-shaped analysis
  showing unequal-tail candidates are empty at `N = 2` and strictly suboptimal for `N ≥ 3`, so
  either never upgrading or `N ≥ 2` equidistant upgrades are optimal.
* `ex410Salvage`, `ex410Gap`, `ex410_costAssumptions`, `ex410_cycleCost_eq`,
  `ex410_isSShapedWithInflection`, `ex410_cycleCost_ten`, `ex410_upperBoundUpgrades`,
  `ex410_sShapedTailCost`, `ex410_equidistantBaseCost`, `ex410_isOptimalBase_sShapedTail`,
  `ex410_minBaseCost`: piecewise-quadratic `C¹` S-shaped benchmark with unique non-equidistant
  optimal upgrade time.
* `IsAlternatingConvexConcavePartition`, `isAlternatingConvexConcavePartition_singleton_convex`,
  `isAlternatingConvexConcavePartition_concave`, `isAlternatingConvexConcavePartition_of_sShaped`,
  `exists_isOptimalBase_piecewise_convex_concave`, `prop49_closedEven_counterexample`: optimal
  policy structure for general alternating piecewise convex-concave cycle cost functions and
  boundary-endpoint counterexample when interior even intervals are closed.

## Source correspondence

* Section 4.3, Remark 4.5 (eq. 4.10), Proposition 4.6 (`UpgradePolicy.tex:543–546`), eq. 4.11
  (`UpgradePolicy.tex:568–571`), and Appendix C.1 (Lemmas C.1–C.2):
  `IsSShapedWithInflection.add_lt_add_of_gt`, `exists_no_cycle_mem_Ioo_min_max_of_sShaped`,
  `exists_cycle_le_inflection_of_isOptimalBase`, `exists_structured_isOptimalBase_of_sShaped`,
  `sShapedCandidateSet`, `mem_sShapedCandidateSet_of_isOptimalBase_sShapedTail`.
* Section 4.3, Example 4.7 (`UpgradePolicy.tex:574–596`): `ex49Salvage`,
  `ex49_costAssumptions`, `ex49_cycleCost_mem_Ioo`, `ex49_deriv_cycleCost`, `ex49_deriv_symm`,
  `ex49_strictMonoOn_deriv_Iic`, `ex49_strictAntiOn_deriv_Ici`,
  `ex49_not_mem_Ioo_twenty_thirty_of_isOptimalBase`, `ex49_isSShapedWithInflection`,
  `ex49_sShapedCandidateSet_eq`, `ex49_sShapedCandidateSet_two_eq_empty`,
  `ex49_sShapedTail_pos_cost`, `ex49_optimal_structure`.
* Section 4.3, Example 4.8 (`UpgradePolicy.tex:618–648`): `ex410Salvage`, `ex410Gap`,
  `ex410_costAssumptions`, `ex410_cycleCost_eq`, `ex410_isSShapedWithInflection`,
  `ex410_cycleCost_ten`, `ex410_upperBoundUpgrades`, `ex410_sShapedTailCost`,
  `ex410_equidistantBaseCost`, `ex410_isOptimalBase_sShapedTail`, `ex410_minBaseCost`.
* Section 4.4, Proposition 4.9 (`UpgradePolicy.tex:662–682`):
  `IsAlternatingConvexConcavePartition`, `isAlternatingConvexConcavePartition_singleton_convex`,
  `isAlternatingConvexConcavePartition_concave`, `isAlternatingConvexConcavePartition_of_sShaped`,
  `exists_isOptimalBase_piecewise_convex_concave`, `prop49_closedEven_counterexample`.
-/

public section

namespace Papers.arxiv_2202_12128
open Function

private lemma policy_T_eq_of_eq {H : ℝ} {p₁ p₂ : UpgradePolicy H} (h : p₁ = p₂)
    (i : Fin (p₁.N + 1)) : p₁.T i = p₂.T (Fin.cast (by rw [h]) i) := by subst h; rfl

private lemma card_mul_map_avg_le_sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {D : Set ℝ} {C : ℝ → ℝ} (hConv : ConvexOn ℝ D C) {f : ι → ℝ} (hf : ∀ i ∈ s, f i ∈ D) :
    (s.card : ℝ) * C ((∑ i ∈ s, f i) / (s.card : ℝ)) ≤ ∑ i ∈ s, C (f i) := by
  have hcpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hj := hConv.map_sum_le (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹) (p := f)
    (fun _ _ ↦ inv_nonneg.mpr hcpos.le) (by simp [nsmul_eq_mul, mul_inv_cancel₀ hcpos.ne']) hf
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [show (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i = (∑ i ∈ s, f i) / (s.card : ℝ) by rw [div_eq_inv_mul]]
    at hj
  have hmul := mul_le_mul_of_nonneg_left hj hcpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul

/-! ### S-Shaped Cycle Costs -/

/-- Strict subadditivity above the inflection point `x`: for `u, w > x` with `u + w - x ≤ H`,
`C(x) + C(u + w - x) < C(u) + C(w)`. -/
theorem IsSShapedWithInflection.add_lt_add_of_gt {C : ℝ → ℝ} {H x : ℝ}
    (hs : IsSShapedWithInflection C H x) {u w : ℝ} (hu : x < u) (hw : x < w)
    (hH : u + w - x ≤ H) : C x + C (u + w - x) < C u + C w := by
  set z := u + w - x
  have hzx : 0 < z - x := by dsimp [z]; linarith
  have huz : u < z := by dsimp [z]; linarith
  have hx_mem : x ∈ Set.Icc x H := ⟨le_rfl, hs.inflection_lt_horizon.le⟩
  have hz_mem : z ∈ Set.Icc x H := ⟨by linarith, hH⟩
  set α := (z - u) / (z - x)
  have hα_pos : 0 < α := div_pos (sub_pos.mpr huz) hzx
  have h1α_eq : 1 - α = (u - x) / (z - x) := by dsimp only [α]; field_simp [hzx.ne']; ring
  have h1α_pos : 0 < 1 - α := h1α_eq ▸ div_pos (sub_pos.mpr hu) hzx
  have hu_comb : α * x + (1 - α) * z = u := by dsimp only [α]; field_simp [hzx.ne']; ring
  have hw_comb : (1 - α) * x + α * z = w := by
    have hzw : z - u = w - x := by dsimp [z]; ring
    dsimp only [α]; rw [hzw]; field_simp [hzx.ne']; dsimp only [z]; ring
  have hu_ge : α * C x + (1 - α) * C z ≤ C u := by
    have h := hs.concave_right.2 hx_mem hz_mem hα_pos.le h1α_pos.le (by ring)
    simp only [smul_eq_mul] at h; rwa [hu_comb] at h
  have hw_ge : (1 - α) * C x + α * C z ≤ C w := by
    have h := hs.concave_right.2 hx_mem hz_mem h1α_pos.le hα_pos.le (by ring)
    simp only [smul_eq_mul] at h; rwa [hw_comb] at h
  by_contra hnot; push Not at hnot
  have hu_eq : C u = α * C x + (1 - α) * C z := by linarith
  let g : ℝ → ℝ := fun t ↦ C x + (t - x) * ((C z - C x) / (z - x))
  have hEqOn : Set.EqOn C g (Set.Icc x u) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with htu_eq | htu
    · rw [htu_eq, hu_eq]; dsimp only [g]
      rw [show α * C x + (1 - α) * C z = C x + (1 - α) * (C z - C x) by ring, h1α_eq]; ring
    · have htz : 0 < z - t := by linarith
      set β := (z - t) / (z - x); set θ := (z - u) / (z - t)
      have h1β : 1 - β = (t - x) / (z - x) := by dsimp only [β]; field_simp [hzx.ne']; ring
      have h1θ : 1 - θ = (u - t) / (z - t) := by dsimp only [θ]; field_simp [htz.ne']; ring
      have hθ_pos : 0 < θ := div_pos (sub_pos.mpr huz) htz
      have ht_ge : β * C x + (1 - β) * C z ≤ C t := by
        have h := hs.concave_right.2 hx_mem hz_mem (div_nonneg htz.le hzx.le)
          (h1β ▸ div_nonneg (sub_nonneg.mpr ht.1) hzx.le) (by ring)
        simp only [smul_eq_mul] at h
        rwa [show β * x + (1 - β) * z = t by dsimp only [β]; field_simp [hzx.ne']; ring] at h
      have hu_ge_t : θ * C t + (1 - θ) * C z ≤ C u := by
        have h := hs.concave_right.2 ⟨ht.1, by linarith⟩ hz_mem hθ_pos.le
          (h1θ ▸ div_nonneg (sub_nonneg.mpr htu.le) htz.le) (by ring)
        simp only [smul_eq_mul] at h
        rwa [show θ * t + (1 - θ) * z = u by dsimp only [θ]; field_simp [htz.ne']; ring] at h
      have hθβ : θ * β = α := by dsimp only [θ, β, α]; field_simp [htz.ne', hzx.ne']
      have hlin_id : θ * (β * C x + (1 - β) * C z) + (1 - θ) * C z =
          α * C x + (1 - α) * C z := by linear_combination (C x - C z) * hθβ
      have hmul_le := mul_le_mul_of_nonneg_left ht_ge hθ_pos.le
      rw [mul_left_cancel₀ hθ_pos.ne' (by linarith : θ * C t = θ * (β * C x + (1 - β) * C z))]
      dsimp only [g, β]; field_simp [hzx.ne']; ring
  have hd : HasDerivAt g ((C z - C x) / (z - x)) x := by
    convert (((hasDerivAt_id' x).sub_const x).mul_const ((C z - C x) / (z - x))).const_add (C x)
      using 1; ring
  have hC_deriv1 := hd.hasDerivWithinAt.congr hEqOn (hEqOn ⟨le_rfl, hu.le⟩)
  have hC_deriv2 := hs.differentiableAt_inflection.hasDerivAt.hasDerivWithinAt (s := Set.Icc x u)
  have hderiv_eq : deriv C x = (C z - C x) / (z - x) := by
    simpa using congrArg (fun L ↦ L 1)
      ((uniqueDiffOn_Icc hu x ⟨le_rfl, hu.le⟩).eq hC_deriv2 hC_deriv1)
  have htech := hs.technical_req (z - x) hzx (by linarith)
  rw [show x + (z - x) = z by ring, hderiv_eq, div_mul_cancel₀ _ hzx.ne'] at htech
  exact lt_irrefl _ htech

/-- Any base-case optimal policy under S-shaped costs has at most one cycle strictly above `x`. -/
theorem card_gt_inflection_le_one_of_isOptimalBase {H x : ℝ} {C : ℝ → ℝ} {c₀ : ℝ}
    (hs : IsSShapedWithInflection C H x) {pi : UpgradePolicy H} (hopt : IsOptimalBase C c₀ pi) :
    (Finset.univ.filter fun i : Fin (pi.N + 1) ↦ x < pi.T i).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj; by_contra hij
  have hsum_le := pi.add_T_le_horizon hij
  have hstrict := hs.add_lt_add_of_gt hi hj (by linarith [hs.inflection_pos])
  have hle := hopt (pi.replacePair i j hij x (pi.T i + pi.T j - x) hs.inflection_pos.le
    (by linarith [hs.inflection_pos]) (by ring))
  rw [baseCost_replacePair] at hle; linarith

/-- Any base-case optimal policy with `N ≥ 1` under S-shaped costs has at least one cycle `≤ x`. -/
theorem exists_cycle_le_inflection_of_isOptimalBase {H x : ℝ} {C : ℝ → ℝ} {c₀ : ℝ}
    (hs : IsSShapedWithInflection C H x) {pi : UpgradePolicy H}
    (hopt : IsOptimalBase C c₀ pi) (hN : 1 ≤ pi.N) : ∃ i : Fin (pi.N + 1), pi.T i ≤ x := by
  by_contra hall; push Not at hall
  have h01 : (⟨0, by omega⟩ : Fin (pi.N + 1)) ≠ ⟨1, by omega⟩ := by simp
  exact h01 (Finset.card_le_one_iff.mp (card_gt_inflection_le_one_of_isOptimalBase hs hopt)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall _⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall _⟩))

/-- Given an optimal policy `pi₀` with `1 ≤ pi₀.N` under S-shaped costs, there exists a structured
optimal policy `pi` with `pi.N = pi₀.N` that is equidistant (`≤ x`) or of `sShapedTail` form. -/
theorem exists_structured_isOptimalBase_of_sShaped_of_pos {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ}
    (hs : IsSShapedWithInflection (cycleCost v c_f h k) H x)
    {pi₀ : UpgradePolicy H} (hopt₀ : IsOptimalBase (cycleCost v c_f h k) c₀ pi₀)
    (hN : 1 ≤ pi₀.N) :
    ∃ pi : UpgradePolicy H, pi.N = pi₀.N ∧
      (pi.N : ℝ) ≤ upperBoundUpgrades c₀ v (cycleCost v c_f h k) H ∧
      IsOptimalBase (cycleCost v c_f h k) c₀ pi ∧
      (((∀ i : Fin (pi.N + 1), pi.T i = H / ((pi.N : ℝ) + 1)) ∧ H / ((pi.N : ℝ) + 1) ≤ x) ∨
        ∃ (hN' : 1 ≤ pi.N) (t_rem : ℝ) (ht0 : 0 ≤ t_rem) (htH : t_rem ≤ H),
          x < t_rem ∧ t_rem < H ∧ (H - t_rem) / (pi.N : ℝ) ≤ x ∧
          pi = UpgradePolicy.sShapedTail pi.N hN' t_rem ht0 htH) := by
  set C := cycleCost v c_f h k
  have hN_ub := le_upperBound_of_isOptimalBase hc hopt₀
  by_cases hgt : ∃ i₀ : Fin (pi₀.N + 1), x < pi₀.T i₀
  · obtain ⟨i₀, hi₀⟩ := hgt
    have hcard := card_gt_inflection_le_one_of_isOptimalBase hs hopt₀
    have hother_le : ∀ r : Fin pi₀.N, pi₀.T (i₀.succAbove r) ≤ x := fun r ↦ by
      by_contra hlt; push Not at hlt
      exact Fin.succAbove_ne i₀ r ((Finset.card_le_one_iff.mp hcard
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).symm)
    set t_rem := pi₀.T i₀
    have hsum_split := pi₀.sum_eq; rw [Fin.sum_univ_succAbove pi₀.T i₀] at hsum_split
    have hrem_sum : ∑ r : Fin pi₀.N, pi₀.T (i₀.succAbove r) = H - t_rem := by linarith
    have hpos_sum : 0 < ∑ r : Fin pi₀.N, pi₀.T (i₀.succAbove r) :=
      Finset.sum_pos (fun r _ ↦ cycle_pos_of_isOptimalBase hc hs.horizon_pos hopt₀ _)
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have ht_lt_H : t_rem < H := by linarith
    have hN_pos : (0 : ℝ) < (pi₀.N : ℝ) := by exact_mod_cast (by omega : 0 < pi₀.N)
    have hsum_le_x : ∑ r : Fin pi₀.N, pi₀.T (i₀.succAbove r) ≤ x * (pi₀.N : ℝ) :=
      (Finset.sum_le_sum fun r _ ↦ hother_le r).trans_eq (by simp [nsmul_eq_mul, mul_comm])
    have havg_le_x : (H - t_rem) / (pi₀.N : ℝ) ≤ x := (div_le_iff₀ hN_pos).mpr (by linarith)
    have hj := card_mul_map_avg_le_sum (s := (Finset.univ : Finset (Fin pi₀.N)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ hs.convex_left
      (f := fun r ↦ pi₀.T (i₀.succAbove r)) (fun r _ ↦ ⟨pi₀.nonneg _, hother_le r⟩)
    simp only [Finset.card_univ, Fintype.card_fin, hrem_sum] at hj
    let pi := UpgradePolicy.sShapedTail pi₀.N hN t_rem (pi₀.nonneg i₀) ht_lt_H.le
    have hcost_le : baseCost C c₀ pi ≤ baseCost C c₀ pi₀ := by
      dsimp only [pi]
      rw [baseCost_sShapedTail, sShapedTailCost_def, baseCost_def,
        Fin.sum_univ_succAbove (fun i ↦ C (pi₀.T i)) i₀]; linarith
    exact ⟨pi, rfl, hN_ub, fun pi' ↦ le_trans hcost_le (hopt₀ pi'),
      Or.inr ⟨hN, t_rem, pi₀.nonneg i₀, ht_lt_H.le, hi₀, ht_lt_H, havg_le_x, rfl⟩⟩
  · push Not at hgt
    have hn_pos : (0 : ℝ) < (pi₀.N : ℝ) + 1 := by positivity
    have hle : ∑ i : Fin (pi₀.N + 1), pi₀.T i ≤ x * ((pi₀.N : ℝ) + 1) :=
      (Finset.sum_le_sum fun i _ ↦ hgt i).trans_eq (by simp [nsmul_eq_mul]; ring)
    have havg_le_x : H / ((pi₀.N : ℝ) + 1) ≤ x :=
      (div_le_iff₀ hn_pos).mpr (by linarith [pi₀.sum_eq])
    have hj := card_mul_map_avg_le_sum (s := (Finset.univ : Finset (Fin (pi₀.N + 1))))
      Finset.univ_nonempty hs.convex_left (fun i _ ↦ ⟨pi₀.nonneg i, hgt i⟩)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, pi₀.sum_eq] at hj
    let pi := UpgradePolicy.equidistant hs.horizon_pos.le pi₀.N
    have hcost_le : baseCost C c₀ pi ≤ baseCost C c₀ pi₀ := by
      dsimp only [pi]
      rw [baseCost_equidistant, equidistantBaseCost_def, baseCost_def]; linarith
    exact ⟨pi, rfl, hN_ub, fun pi' ↦ le_trans hcost_le (hopt₀ pi'),
      Or.inl ⟨fun i ↦ UpgradePolicy.equidistant_T hs.horizon_pos.le pi₀.N i, havg_le_x⟩⟩

/-- Structural characterization of base-case optimal policies under S-shaped cycle costs: either
never upgrading is optimal, or there exists an optimal policy with `1 ≤ N ≤ N̄` that is either
equidistant (`Tᵢ = H / (N + 1) ≤ x`) or of `sShapedTail` form (`(H - t) / N ≤ x < t < H`). -/
theorem exists_structured_isOptimalBase_of_sShaped {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ}
    (hs : IsSShapedWithInflection (cycleCost v c_f h k) H x) :
    IsOptimalBase (cycleCost v c_f h k) c₀ (UpgradePolicy.noUpgrade hs.horizon_pos.le) ∨
      ∃ pi : UpgradePolicy H, 1 ≤ pi.N ∧
        (pi.N : ℝ) ≤ upperBoundUpgrades c₀ v (cycleCost v c_f h k) H ∧
        IsOptimalBase (cycleCost v c_f h k) c₀ pi ∧
        (((∀ i : Fin (pi.N + 1), pi.T i = H / ((pi.N : ℝ) + 1)) ∧ H / ((pi.N : ℝ) + 1) ≤ x) ∨
          ∃ (hN : 1 ≤ pi.N) (t_rem : ℝ) (ht0 : 0 ≤ t_rem) (htH : t_rem ≤ H),
            x < t_rem ∧ t_rem < H ∧ (H - t_rem) / (pi.N : ℝ) ≤ x ∧
            pi = UpgradePolicy.sShapedTail pi.N hN t_rem ht0 htH) := by
  obtain ⟨pi₀, hopt₀⟩ := exists_isOptimalBase hc hs.horizon_pos.le
  rcases Nat.eq_zero_or_pos pi₀.N with hN0 | hNpos
  · left; rwa [← UpgradePolicy.eq_noUpgrade_of_N_eq_zero hN0 hs.horizon_pos.le]
  · obtain ⟨pi, hNeq, hN_ub, hopt, hstruct⟩ :=
      exists_structured_isOptimalBase_of_sShaped_of_pos hc hs hopt₀ hNpos
    exact Or.inr ⟨pi, hNeq ▸ hNpos, hN_ub, hopt, hstruct⟩

/-- Exclusion of the open interval `(min(x, H / (N + 1)), max(x, H / (N + 1)))` for an optimal
policy with `1 ≤ N` under S-shaped cycle costs. -/
theorem exists_no_cycle_mem_Ioo_min_max_of_sShaped {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ}
    (hs : IsSShapedWithInflection (cycleCost v c_f h k) H x)
    {pi₀ : UpgradePolicy H} (hopt₀ : IsOptimalBase (cycleCost v c_f h k) c₀ pi₀)
    (hN : 1 ≤ pi₀.N) :
    ∃ pi : UpgradePolicy H, pi.N = pi₀.N ∧ IsOptimalBase (cycleCost v c_f h k) c₀ pi ∧
      ∀ i : Fin (pi.N + 1),
        pi.T i ∉ Set.Ioo (min x (H / ((pi.N : ℝ) + 1))) (max x (H / ((pi.N : ℝ) + 1))) := by
  obtain ⟨pi, hNeq, _, hopt, hstruct⟩ :=
    exists_structured_isOptimalBase_of_sShaped_of_pos hc hs hopt₀ hN
  refine ⟨pi, hNeq, hopt, fun i hmem ↦ ?_⟩
  rcases hstruct with ⟨heq, hle_x⟩ | ⟨hN', t_rem, ht0, htH, hxt, _, havg_le, hpi_eq⟩
  · rw [heq i, min_eq_right hle_x] at hmem; exact lt_irrefl _ hmem.1
  · have hN_pos : (0 : ℝ) < (pi.N : ℝ) := by exact_mod_cast (by omega : 0 < pi.N)
    have hn1_pos : (0 : ℝ) < (pi.N : ℝ) + 1 := by positivity
    have hH_lt : H < t_rem * ((pi.N : ℝ) + 1) := by
      linarith [(div_lt_iff₀ hN_pos).mp (lt_of_le_of_lt havg_le hxt)]
    have hdiv_lt : H / ((pi.N : ℝ) + 1) < t_rem := (div_lt_iff₀ hn1_pos).mpr hH_lt
    have havg_lt : (H - t_rem) / (pi.N : ℝ) < H / ((pi.N : ℝ) + 1) := by
      rw [div_lt_div_iff₀ hN_pos hn1_pos]; linarith
    have hTi : pi.T i = if i.1 < pi.N then (H - t_rem) / (pi.N : ℝ) else t_rem := by
      rw [policy_T_eq_of_eq hpi_eq i, UpgradePolicy.sShapedTail_T]; rfl
    rw [hTi] at hmem; split_ifs at hmem <;>
      [linarith [hmem.1, le_min havg_le havg_lt.le]; linarith [hmem.2, max_lt hxt hdiv_lt]]

/-- Candidate pairs `(t₁, t₂)` for S-shaped costs (`N₁` cycles `≤ x`, `N₂ ∈ {0, 1}` `> x`). -/
@[expose] def sShapedCandidateSet (C : ℝ → ℝ) (H x : ℝ) (N₁ N₂ : ℕ) : Set (ℝ × ℝ) :=
  { p | 0 < p.1 ∧ p.1 ≤ x ∧ x < p.2 ∧ p.2 < H ∧ (N₂ = 0 ∨ N₂ = 1) ∧
      (N₁ : ℝ) * p.1 + (N₂ : ℝ) * p.2 = H ∧ deriv C p.1 = deriv C p.2 }

/-- Explicit set-builder unfolding of `sShapedCandidateSet`. -/
theorem sShapedCandidateSet_def (C : ℝ → ℝ) (H x : ℝ) (N₁ N₂ : ℕ) :
    sShapedCandidateSet C H x N₁ N₂ =
      { p | 0 < p.1 ∧ p.1 ≤ x ∧ x < p.2 ∧ p.2 < H ∧ (N₂ = 0 ∨ N₂ = 1) ∧
          (N₁ : ℝ) * p.1 + (N₂ : ℝ) * p.2 = H ∧ deriv C p.1 = deriv C p.2 } := rfl

@[simp]
theorem mem_sShapedCandidateSet_iff {C : ℝ → ℝ} {H x : ℝ} {N₁ N₂ : ℕ} {p : ℝ × ℝ} :
    p ∈ sShapedCandidateSet C H x N₁ N₂ ↔
      0 < p.1 ∧ p.1 ≤ x ∧ x < p.2 ∧ p.2 < H ∧ (N₂ = 0 ∨ N₂ = 1) ∧
        (N₁ : ℝ) * p.1 + (N₂ : ℝ) * p.2 = H ∧ deriv C p.1 = deriv C p.2 := Iff.rfl

/-- First-order condition `deriv C ((H - t₂) / N) = deriv C t₂` for an optimal `sShapedTail`. -/
theorem deriv_eq_of_isOptimalBase_sShapedTail {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ}
    (hdiff : DifferentiableOn ℝ (cycleCost v c_f h k) (Set.Ioo 0 H))
    {N : ℕ} (hN : 1 ≤ N) {t₂ : ℝ} (ht₂_pos : 0 < t₂) (ht₂_lt : t₂ < H)
    (hopt : IsOptimalBase (cycleCost v c_f h k) c₀
      (UpgradePolicy.sShapedTail N hN t₂ ht₂_pos.le ht₂_lt.le)) :
    deriv (cycleCost v c_f h k) ((H - t₂) / (N : ℝ)) = deriv (cycleCost v c_f h k) t₂ := by
  let pi := UpgradePolicy.sShapedTail N hN t₂ ht₂_pos.le ht₂_lt.le
  have hdeq := deriv_eq_of_isOptimalBase hc (lt_trans ht₂_pos ht₂_lt) hdiff hopt
    ⟨0, Nat.zero_lt_succ _⟩ (Fin.last pi.N)
  have h0 : pi.T ⟨0, Nat.zero_lt_succ _⟩ = (H - t₂) / (N : ℝ) := by
    dsimp only [pi]
    rw [UpgradePolicy.sShapedTail_T]; simp [show 0 < N by omega]
  have hlast : pi.T (Fin.last pi.N) = t₂ := by
    dsimp only [pi]
    rw [UpgradePolicy.sShapedTail_T]; simp
  rwa [h0, hlast] at hdeq

/-- Any base-case optimal `sShapedTail` policy with `(H - t₂) / N ≤ x < t₂ < H` under interior
differentiability of `cycleCost` belongs to `sShapedCandidateSet C H x N 1`. -/
theorem mem_sShapedCandidateSet_of_isOptimalBase_sShapedTail {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H x : ℝ} (hx_pos : 0 < x)
    (hdiff : DifferentiableOn ℝ (cycleCost v c_f h k) (Set.Ioo 0 H))
    {N : ℕ} (hN : 1 ≤ N) {t₂ : ℝ} (hxt₂ : x < t₂) (ht₂_lt : t₂ < H)
    (havg_le : (H - t₂) / (N : ℝ) ≤ x)
    (hopt : IsOptimalBase (cycleCost v c_f h k) c₀
      (UpgradePolicy.sShapedTail N hN t₂ (lt_trans hx_pos hxt₂).le ht₂_lt.le)) :
    ((H - t₂) / (N : ℝ), t₂) ∈ sShapedCandidateSet (cycleCost v c_f h k) H x N 1 := by
  have ht₂_pos : 0 < t₂ := lt_trans hx_pos hxt₂
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  refine ⟨div_pos (sub_pos.mpr ht₂_lt) hN_pos, havg_le, hxt₂, ht₂_lt, Or.inr rfl, ?_,
    deriv_eq_of_isOptimalBase_sShapedTail hc hdiff hN ht₂_pos ht₂_lt hopt⟩
  rw [mul_div_cancel₀ _ hN_pos.ne']; ring

/-! ### Logistic Salvage S-Shaped Analysis -/

/-- Logistic salvage value `v(t) = 1 - (1 + exp(-(t - 10)))⁻¹` for the smooth S-shaped setting
over `H = 30` with inflection point `x = 10`. -/
@[expose] noncomputable def ex49Salvage (t : ℝ) : ℝ := 1 - (1 + Real.exp (-(t - 10)))⁻¹

/-- Explicit formula unfolding of `ex49Salvage`. -/
theorem ex49Salvage_def (t : ℝ) : ex49Salvage t = 1 - (1 + Real.exp (-(t - 10)))⁻¹ := rfl

/-- Closed-form logistic cycle cost `C(t) = -1 + (1 + exp(-(t - 10)))⁻¹` under zero gap and failure
costs. -/
theorem ex49_cycleCost_eq (t : ℝ) :
    cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t =
      -1 + (1 + Real.exp (-(t - 10)))⁻¹ := by
  rw [cycleCost_def]
  simp only [ex49Salvage, mul_zero, intervalIntegral.integral_zero, add_zero]
  ring

private lemma hasDerivAt_ex49_inv (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + Real.exp (-(x - 10)))⁻¹)
      (Real.exp (-(t - 10)) / (1 + Real.exp (-(t - 10))) ^ 2) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -(x - 10)) (-1) t :=
    ((hasDerivAt_id' t).sub_const (10 : ℝ)).neg
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-(x - 10))) (-Real.exp (-(t - 10))) t := by
    convert hlin.exp.const_add (1 : ℝ) using 1; ring
  have hpos : 0 < 1 + Real.exp (-(t - 10)) := by positivity
  convert (hasDerivAt_inv hpos.ne').comp t hden using 1 <;> [rfl; ring]

private lemma hasDerivAt_ex49Salvage (t : ℝ) :
    HasDerivAt ex49Salvage (-(Real.exp (-(t - 10)) / (1 + Real.exp (-(t - 10))) ^ 2)) t :=
  ((hasDerivAt_ex49_inv t).const_sub (1 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall ex49Salvage_def)

private lemma hasDerivAt_ex49_cycleCost (t : ℝ) :
    HasDerivAt (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0))
      (Real.exp (-(t - 10)) / (1 + Real.exp (-(t - 10))) ^ 2) t := by
  have hd : HasDerivAt (fun x : ℝ ↦ -1 + (1 + Real.exp (-(x - 10)))⁻¹)
      (Real.exp (-(t - 10)) / (1 + Real.exp (-(t - 10))) ^ 2) t :=
    (hasDerivAt_ex49_inv t).const_add (-1 : ℝ)
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall ex49_cycleCost_eq)

private lemma ex49_cycleCost_differentiable :
    Differentiable ℝ (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) :=
  fun t ↦ (hasDerivAt_ex49_cycleCost t).differentiableAt

/-- Standing cost assumptions for the logistic S-shaped setting for every `c₀ ≥ 1`. -/
theorem ex49_costAssumptions {c₀ : ℝ} (hc₀ : 1 ≤ c₀) :
    CostAssumptions c₀ ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  c₀_pos := by linarith
  salvage_zero_lt := by
    dsimp only [ex49Salvage]
    have hpos : 0 < (1 + Real.exp (-(0 - 10)))⁻¹ := by positivity
    linarith
  salvage_antitone a _ b _ hab := by
    dsimp only [ex49Salvage]
    have hexp : Real.exp (-(b - 10)) ≤ Real.exp (-(a - 10)) := Real.exp_le_exp.mpr (by linarith)
    have hpos : 0 < 1 + Real.exp (-(b - 10)) := by positivity
    linarith [inv_anti₀ hpos (by linarith : 1 + Real.exp (-(b - 10)) ≤ 1 + Real.exp (-(a - 10)))]
  salvage_differentiable t _ := (hasDerivAt_ex49Salvage t).differentiableAt.differentiableWithinAt
  gap_zero := rfl
  gap_monotone _ _ _ _ _ := le_rfl
  rate_nonneg _ _ := le_rfl
  repair_nonneg _ _ := le_rfl
  rate_monotone _ _ _ _ _ := le_rfl
  repair_monotone _ _ _ _ _ := le_rfl

/-- Every logistic cycle cost value lies strictly inside `(-1, 0)`. -/
theorem ex49_cycleCost_mem_Ioo (t : ℝ) :
    cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t ∈ Set.Ioo (-1) 0 := by
  rw [ex49_cycleCost_eq]
  have hexp : 0 < Real.exp (-(t - 10)) := Real.exp_pos _
  have hinv_pos : 0 < (1 + Real.exp (-(t - 10)))⁻¹ := by positivity
  have hinv_lt : (1 + Real.exp (-(t - 10)))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Derivative `C'(t) = exp(-(t - 10)) / (1 + exp(-(t - 10)))^2` of the logistic cycle cost. -/
theorem ex49_deriv_cycleCost (t : ℝ) :
    deriv (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) t =
      Real.exp (-(t - 10)) / (1 + Real.exp (-(t - 10))) ^ 2 :=
  (hasDerivAt_ex49_cycleCost t).deriv

private lemma ex49_deriv_eq_inv_sum (t : ℝ) :
    deriv (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) t =
      (Real.exp (t - 10) + 2 + Real.exp (10 - t))⁻¹ := by
  rw [ex49_deriv_cycleCost, show -(t - 10) = 10 - t by ring]
  have hprod : Real.exp (10 - t) * Real.exp (t - 10) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hp1 : 0 < (1 + Real.exp (10 - t)) ^ 2 := by positivity
  have hp2 : 0 < Real.exp (t - 10) + 2 + Real.exp (10 - t) := by positivity
  rw [div_eq_iff hp1.ne', eq_inv_mul_iff_mul_eq₀ hp2.ne']
  linear_combination hprod

/-- Reflection symmetry `C'(t) = C'(20 - t)` of the logistic marginal cycle cost around `x = 10`. -/
theorem ex49_deriv_symm (t : ℝ) :
    deriv (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) t =
      deriv (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) (20 - t) := by
  rw [ex49_deriv_eq_inv_sum t, ex49_deriv_eq_inv_sum (20 - t),
    show 20 - t - 10 = 10 - t by ring, show 10 - (20 - t) = t - 10 by ring]
  ring

/-- Strict decrease of the logistic marginal cycle cost `C'` on `[10, ∞)`. -/
theorem ex49_strictAntiOn_deriv_Ici :
    StrictAntiOn (deriv (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)))
      (Set.Ici 10) := by
  intro a ha b hb hab
  have ha10 : 10 ≤ a := ha
  have hb10 : 10 ≤ b := hb
  rw [ex49_deriv_eq_inv_sum a, ex49_deriv_eq_inv_sum b]
  set s₁ := a - 10
  set s₂ := b - 10
  rw [show 10 - a = -s₁ by dsimp [s₁]; ring, show 10 - b = -s₂ by dsimp [s₂]; ring]
  refine inv_strictAnti₀ (by positivity) ?_
  have hs1_lt_s2 : s₁ < s₂ := by dsimp [s₁, s₂]; linarith
  have hsum_pos : 0 < s₁ + s₂ := by dsimp [s₁, s₂]; linarith
  have hexp_lt : Real.exp s₁ < Real.exp s₂ := Real.exp_lt_exp.mpr hs1_lt_s2
  have hexp_neg_lt : Real.exp (-(s₁ + s₂)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hprod_pos : 0 < (Real.exp s₂ - Real.exp s₁) * (1 - Real.exp (-(s₁ + s₂))) :=
    mul_pos (sub_pos.mpr hexp_lt) (sub_pos.mpr hexp_neg_lt)
  have he1 : Real.exp s₂ * Real.exp (-(s₁ + s₂)) = Real.exp (-s₁) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp s₁ * Real.exp (-(s₁ + s₂)) = Real.exp (-s₂) := by
    rw [← Real.exp_add]; congr 1; ring
  have hident : (Real.exp s₂ + Real.exp (-s₂)) - (Real.exp s₁ + Real.exp (-s₁)) =
      (Real.exp s₂ - Real.exp s₁) * (1 - Real.exp (-(s₁ + s₂))) := by
    linear_combination he1 - he2
  linarith

/-- Strict increase of the logistic marginal cycle cost `C'` on `(-∞, 10]`. -/
theorem ex49_strictMonoOn_deriv_Iic :
    StrictMonoOn (deriv (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)))
      (Set.Iic 10) := by
  intro a ha b hb hab
  have ha10 : a ≤ 10 := ha
  have hb10 : b ≤ 10 := hb
  rw [ex49_deriv_symm a, ex49_deriv_symm b]
  exact ex49_strictAntiOn_deriv_Ici (Set.mem_Ici.mpr (by linarith))
    (Set.mem_Ici.mpr (by linarith)) (by linarith)

/-- No base-case optimal policy in the logistic setting (`H = 30`, `c₀ ≥ 1`) has any cycle duration
in `(20, 30)`. -/
theorem ex49_not_mem_Ioo_twenty_thirty_of_isOptimalBase {c₀ : ℝ} (hc₀ : 1 ≤ c₀)
    {pi : UpgradePolicy 30}
    (hopt : IsOptimalBase (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) c₀ pi)
    (i : Fin (pi.N + 1)) : pi.T i ∉ Set.Ioo 20 30 := by
  intro hmem
  rcases Nat.eq_zero_or_pos pi.N with hN0 | hNpos
  · have hpi := UpgradePolicy.eq_noUpgrade_of_N_eq_zero hN0 (by norm_num : (0 : ℝ) ≤ 30)
    have hTi : pi.T i = 30 := by
      rw [policy_T_eq_of_eq hpi i, UpgradePolicy.noUpgrade_T]
    linarith [hmem.2]
  · obtain ⟨j, hij⟩ : ∃ j : Fin (pi.N + 1), i ≠ j :=
      if hi0 : i.1 = 0 then
        ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      else
        ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h)⟩
    have hj_pos : 0 < pi.T j :=
      cycle_pos_of_isOptimalBase (ex49_costAssumptions hc₀) (by norm_num) hopt j
    have hij_sum : pi.T i + pi.T j ≤ 30 := pi.add_T_le_horizon hij
    have hj_lt10 : pi.T j < 10 := by linarith [hmem.1]
    have hdeq := deriv_eq_of_isOptimalBase (ex49_costAssumptions hc₀) (by norm_num)
      ex49_cycleCost_differentiable.differentiableOn hopt i j
    rw [ex49_deriv_symm (pi.T j)] at hdeq
    have hstrict := ex49_strictAntiOn_deriv_Ici
      (Set.mem_Ici.mpr (by linarith : (10 : ℝ) ≤ 20 - pi.T j))
      (Set.mem_Ici.mpr (by linarith [hmem.1] : (10 : ℝ) ≤ pi.T i))
      (by linarith [hmem.1] : 20 - pi.T j < pi.T i)
    linarith

/-- The logistic cycle cost is S-shaped on `[0, 30]` with inflection point `x = 10` satisfying the
strict tangent technical requirement. -/
theorem ex49_isSShapedWithInflection :
    IsSShapedWithInflection
      (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) 30 10 where
  inflection_mem := by norm_num
  convex_left := by
    refine (StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 10)
      ex49_cycleCost_differentiable.continuous.continuousOn ?_).convexOn
    exact ex49_strictMonoOn_deriv_Iic.mono fun t ht ↦ by rw [interior_Icc] at ht; exact ht.2.le
  concave_right := by
    refine (StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 10 30)
      ex49_cycleCost_differentiable.continuous.continuousOn ?_).concaveOn
    exact ex49_strictAntiOn_deriv_Ici.mono fun t ht ↦ by rw [interior_Icc] at ht; exact ht.1.le
  differentiableAt_inflection := ex49_cycleCost_differentiable 10
  technical_req Δ hΔ _ := by
    set C := cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope C (by linarith : (10 : ℝ) < 10 + Δ)
      ex49_cycleCost_differentiable.continuous.continuousOn
      ex49_cycleCost_differentiable.differentiableOn
    have hdiff_eq : C (10 + Δ) - C 10 = deriv C ξ * Δ := by
      rw [show (10 : ℝ) + Δ - 10 = Δ by ring] at hslope
      exact ((eq_div_iff hΔ.ne').mp hslope).symm
    have hlt_deriv : deriv C ξ < deriv C 10 :=
      ex49_strictAntiOn_deriv_Ici (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hξ.1.le) hξ.1
    rw [hdiff_eq]
    exact mul_lt_mul_of_pos_right hlt_deriv hΔ

/-- Exact characterization of unequal-tail stationary candidates in the logistic S-shaped setting
(`H = 30`, `x = 10`, `N₂ = 1`): `(t₁, t₂) ∈ sShapedCandidateSet C 30 10 N 1` iff `3 ≤ N`,
`t₁ = 10 / (N - 1)`, and `t₂ = 20 - 10 / (N - 1)`. -/
theorem ex49_sShapedCandidateSet_eq (N : ℕ) (t₁ t₂ : ℝ) :
    (t₁, t₂) ∈ sShapedCandidateSet
        (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) 30 10 N 1 ↔
      3 ≤ N ∧ t₁ = 10 / ((N : ℝ) - 1) ∧ t₂ = 20 - 10 / ((N : ℝ) - 1) := by
  set C := cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  rw [mem_sShapedCandidateSet_iff]
  constructor
  · rintro ⟨ht₁_pos, ht₁_le, ht₂_gt, _, _, hsum, hdeq⟩
    dsimp only at ht₁_pos ht₁_le ht₂_gt hsum hdeq
    push_cast at hsum
    rw [ex49_deriv_symm t₁] at hdeq
    have ht₂_eq : t₂ = 20 - t₁ :=
      (ex49_strictAntiOn_deriv_Ici.injOn (Set.mem_Ici.mpr (by linarith))
        (Set.mem_Ici.mpr ht₂_gt.le) hdeq).symm
    have ht₁_lt : t₁ < 10 := by linarith
    have hmul : ((N : ℝ) - 1) * t₁ = 10 := by linarith
    have hN3 : 3 ≤ N := by
      by_contra hlt
      have hN2 : (N : ℝ) ≤ 2 := by exact_mod_cast (by omega : N ≤ 2)
      nlinarith
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
      linarith
    have ht₁_val : t₁ = 10 / ((N : ℝ) - 1) :=
      (eq_div_iff hNm1_pos.ne').mpr (by linarith)
    exact ⟨hN3, ht₁_val, by rw [ht₂_eq, ht₁_val]⟩
  · rintro ⟨hN3, rfl, rfl⟩
    have hN3_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    have hNm1_ge : (2 : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hdiv_pos : 0 < 10 / ((N : ℝ) - 1) := div_pos (by norm_num) hNm1_pos
    have hdiv_le5 : 10 / ((N : ℝ) - 1) ≤ 5 := (div_le_iff₀ hNm1_pos).mpr (by linarith)
    refine ⟨hdiv_pos, by linarith, by linarith, by linarith, Or.inr rfl, ?_, ex49_deriv_symm _⟩
    field_simp [hNm1_pos.ne']
    ring

/-- At `N = 2`, the unequal-tail candidate set `sShapedCandidateSet C 30 10 2 1` is empty, because
the formula `(10 / (N - 1), 20 - 10 / (N - 1))` yields `(10, 10)`, violating `10 < t₂`. -/
theorem ex49_sShapedCandidateSet_two_eq_empty :
    sShapedCandidateSet
      (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) 30 10 2 1 = ∅ := by
  ext ⟨t₁, t₂⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have hle := ((ex49_sShapedCandidateSet_eq 2 t₁ t₂).mp h).1
  omega

/-- Antisymmetry identity `C(t) + C(20 - t) = -1` for the logistic cycle cost around `x = 10`. -/
theorem ex49_cycleCost_add_symm (t : ℝ) :
    cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t +
      cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (20 - t) = -1 := by
  rw [ex49_cycleCost_eq t, ex49_cycleCost_eq (20 - t),
    show -(t - 10) = 10 - t by ring, show -(20 - t - 10) = t - 10 by ring]
  have hprod : Real.exp (10 - t) * Real.exp (t - 10) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hp1 : 0 < 1 + Real.exp (10 - t) := by positivity
  have hp2 : 0 < 1 + Real.exp (t - 10) := by positivity
  field_simp [hp1.ne', hp2.ne']
  linear_combination -hprod

/-- Every unequal-tail stationary candidate in the logistic S-shaped setting (`c₀ ≥ 1`, `N ≥ 2`,
`N t₁ + (20 - t₁) = 30`) incurs strictly positive total cost `sShapedTailCost > 0 > C(30)`. -/
theorem ex49_sShapedTail_pos_cost {c₀ : ℝ} (hc₀ : 1 ≤ c₀) {N : ℕ} (hN : 2 ≤ N) {t₁ : ℝ}
    (hsum : (N : ℝ) * t₁ + (20 - t₁) = 30) :
    0 < sShapedTailCost (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0))
      c₀ 30 N (20 - t₁) := by
  set C := cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdiv : (30 - (20 - t₁)) / (N : ℝ) = t₁ :=
    (div_eq_iff hN_pos.ne').mpr (by linarith)
  rw [sShapedTailCost_def, hdiv]
  have hpair := ex49_cycleCost_add_symm t₁
  have hCt₁_gt : -1 < C t₁ := (ex49_cycleCost_mem_Ioo t₁).1
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h1 : (N : ℝ) ≤ (N : ℝ) * c₀ := le_mul_of_one_le_right hN_pos.le hc₀
  have h2 : ((N : ℝ) - 1) * (-1) < ((N : ℝ) - 1) * C t₁ :=
    mul_lt_mul_of_pos_left hCt₁_gt hNm1_pos
  dsimp only [C] at *
  linarith

/-- Optimal policy structure for the logistic S-shaped setting (`H = 30`, `c₀ ≥ 1`): either never
upgrading is optimal, or upgrading `N ≥ 2` times at equidistant intervals `30 / (N + 1)` is
optimal. -/
theorem ex49_optimal_structure {c₀ : ℝ} (hc₀ : 1 ≤ c₀) :
    IsOptimalBase (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) c₀
      (UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 30)) ∨
    ∃ N ≥ 2, IsOptimalBase (cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)) c₀
      (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) N) := by
  set C := cycleCost ex49Salvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  rcases exists_structured_isOptimalBase_of_sShaped (ex49_costAssumptions hc₀)
      ex49_isSShapedWithInflection with hno | ⟨pi, _, _, hopt, hcases⟩
  · exact Or.inl hno
  · rcases hcases with ⟨hT_eq, havg_le⟩ | ⟨hN', t_rem, ht0, htH, hxt, ht_lt, havg_le, hpi_eq⟩
    · have hn1_pos : (0 : ℝ) < (pi.N : ℝ) + 1 := by positivity
      have hle_mul : 30 ≤ 10 * ((pi.N : ℝ) + 1) := (div_le_iff₀ hn1_pos).mp havg_le
      have hN2 : 2 ≤ pi.N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (pi.N : ℝ))
      have hpi_eq : pi = UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 30) pi.N := by
        refine UpgradePolicy.ext rfl (heq_of_eq (funext fun i ↦ ?_))
        rw [hT_eq i]
        exact (UpgradePolicy.equidistant_T (by norm_num : (0 : ℝ) ≤ 30) pi.N i).symm
      exact Or.inr ⟨pi.N, hN2, hpi_eq ▸ hopt⟩
    · exfalso
      have hopt_tail : IsOptimalBase C c₀
          (UpgradePolicy.sShapedTail pi.N hN' t_rem
            (lt_trans (by norm_num : (0 : ℝ) < 10) hxt).le ht_lt.le) := by
        convert hpi_eq ▸ hopt
      have hcand := mem_sShapedCandidateSet_of_isOptimalBase_sShapedTail
        (ex49_costAssumptions hc₀) (by norm_num : (0 : ℝ) < 10)
        ex49_cycleCost_differentiable.differentiableOn hN' hxt ht_lt havg_le hopt_tail
      obtain ⟨hN3, _, ht_eq⟩ := (ex49_sShapedCandidateSet_eq pi.N _ t_rem).mp hcand
      set t₁ := 10 / ((pi.N : ℝ) - 1)
      have hNm1_pos : (0 : ℝ) < (pi.N : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (pi.N : ℝ) := by exact_mod_cast hN3
        linarith
      have hsum : (pi.N : ℝ) * t₁ + (20 - t₁) = 30 := by
        dsimp only [t₁]; field_simp [hNm1_pos.ne']; ring
      have hpos := ex49_sShapedTail_pos_cost hc₀ (by omega : 2 ≤ pi.N) hsum
      have hcost_eq : baseCost C c₀ pi = sShapedTailCost C c₀ 30 pi.N (20 - t₁) :=
        calc baseCost C c₀ pi
            = baseCost C c₀ (UpgradePolicy.sShapedTail pi.N hN' t_rem ht0 htH) :=
              congrArg (baseCost C c₀) hpi_eq
          _ = sShapedTailCost C c₀ 30 pi.N t_rem := baseCost_sShapedTail _ _ _ _ _ _ _
          _ = sShapedTailCost C c₀ 30 pi.N (20 - t₁) := by rw [ht_eq]
      have hle_no := hopt (UpgradePolicy.noUpgrade (by norm_num : (0 : ℝ) ≤ 30))
      rw [baseCost_noUpgrade, hcost_eq] at hle_no
      linarith [(ex49_cycleCost_mem_Ioo 30).2]

/-! ### Non-Equidistant S-Shaped Benchmark -/

private lemma hasDerivAt_ite_le_smooth {f₁ f₂ f₁' f₂' : ℝ → ℝ} {a : ℝ} [DecidablePred (· ≤ a)]
    (hval : f₁ a = f₂ a) (hd_eq : f₁' a = f₂' a)
    (hd₁ : ∀ x, HasDerivAt f₁ (f₁' x) x) (hd₂ : ∀ x, HasDerivAt f₂ (f₂' x) x) (t : ℝ) :
    HasDerivAt (fun x ↦ if x ≤ a then f₁ x else f₂ x) (if t ≤ a then f₁' t else f₂' t) t := by
  rcases lt_trichotomy t a with hlt | hta | hgt
  · simp only [hlt.le, ↓reduceIte]
    exact (hd₁ t).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ by
      simp only [Set.mem_Iio.mp hy |>.le, ↓reduceIte])
  · rw [hta]; simp only [le_rfl, ↓reduceIte]
    have hw1 : HasDerivWithinAt (fun x ↦ if x ≤ a then f₁ x else f₂ x) (f₁' a) (Set.Iic a) a :=
      (hd₁ a).hasDerivWithinAt.congr (fun y hy ↦ by simp only [Set.mem_Iic.mp hy, ↓reduceIte])
        (by simp only [le_rfl, ↓reduceIte])
    have hw2 : HasDerivWithinAt (fun x ↦ if x ≤ a then f₁ x else f₂ x) (f₁' a) (Set.Ici a) a :=
      (hd_eq ▸ (hd₂ a).hasDerivWithinAt).congr (fun y hy ↦ by
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hty <;>
          [simp only [le_rfl, ↓reduceIte, hval]; simp only [not_le.mpr hty, ↓reduceIte]])
        (by simp only [le_rfl, ↓reduceIte, hval])
    have hw := hw1.union hw2; rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hw
  · simp only [not_le.mpr hgt, ↓reduceIte]
    exact (hd₂ t).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy ↦ by
      simp only [not_le.mpr (Set.mem_Ioi.mp hy), ↓reduceIte])

/-- Piecewise-quadratic `C¹` salvage value function for the S-shaped non-equidistant benchmark. -/
noncomputable def ex410Salvage (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 49 / 10 then 3 / 20 else if t ≤ 99 / 20 then 3 / 20 - 30 * (t - 49 / 10) ^ 2
    else if t ≤ 5 then 30 * (5 - t) ^ 2 else 0

/-- Step functionality gap penalty jumping from `0` to `3 / 20` at `t = 49 / 10`. -/
noncomputable def ex410Gap (t : ℝ) : ℝ := by classical exact if t < 49 / 10 then 0 else 3 / 20

private noncomputable def ex410SalvageDeriv (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 49 / 10 then 0 else if t ≤ 99 / 20 then -60 * (t - 49 / 10)
    else if t ≤ 5 then -60 * (5 - t) else 0

private lemma hasDerivAt_ex410Salvage (t : ℝ) :
    HasDerivAt ex410Salvage (ex410SalvageDeriv t) t := by
  classical
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 3 / 20 - 30 * (y - 49 / 10) ^ 2)
      (-60 * (x - 49 / 10)) x := fun x ↦ by
    convert ((((hasDerivAt_id' x).sub_const _).pow 2).const_mul (30 : ℝ)).const_sub (3 / 20 : ℝ)
      using 1; ring
  have hd3 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 30 * (5 - y) ^ 2) (-60 * (5 - x)) x := fun x ↦ by
    convert (((hasDerivAt_id' x).const_sub 5).pow 2).const_mul (30 : ℝ) using 1; ring
  have hs3 := hasDerivAt_ite_le_smooth (a := 5) (by norm_num) (by norm_num) hd3
    (fun x ↦ hasDerivAt_const x 0)
  have hs2 := hasDerivAt_ite_le_smooth (a := 99 / 20) (by norm_num) (by norm_num) hd2 hs3
  have hs1 := hasDerivAt_ite_le_smooth (a := 49 / 10) (by norm_num) (by norm_num)
    (fun x ↦ hasDerivAt_const x (3 / 20 : ℝ)) hs2 t
  convert hs1 using 1 <;> [ext y; skip] <;> simp [ex410Salvage, ex410SalvageDeriv]

private lemma ex410Salvage_differentiable : Differentiable ℝ ex410Salvage :=
  fun t ↦ (hasDerivAt_ex410Salvage t).differentiableAt

private lemma ex410SalvageDeriv_nonpos (t : ℝ) : ex410SalvageDeriv t ≤ 0 := by
  dsimp only [ex410SalvageDeriv]; split_ifs <;> linarith

/-- Standing cost assumptions for the S-shaped non-equidistant benchmark (`c₀ = 3 / 4`). -/
theorem ex410_costAssumptions :
    CostAssumptions (3 / 4) ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0) where
  c₀_pos := by norm_num
  salvage_zero_lt := by norm_num [ex410Salvage]
  salvage_antitone := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    ex410Salvage_differentiable.continuous.continuousOn
    ex410Salvage_differentiable.differentiableOn fun t _ ↦ by
      rw [(hasDerivAt_ex410Salvage t).deriv]; exact ex410SalvageDeriv_nonpos t
  salvage_differentiable := ex410Salvage_differentiable.differentiableOn
  gap_zero := by norm_num [ex410Gap]
  gap_monotone _ _ _ _ hab := by dsimp only [ex410Gap]; split_ifs <;> linarith
  rate_nonneg _ _ := le_rfl
  repair_nonneg _ _ := le_rfl
  rate_monotone _ _ _ _ _ := le_rfl
  repair_monotone _ _ _ _ _ := le_rfl

/-- Explicit four-branch piecewise formula for the S-shaped benchmark `cycleCost` on `[0, ∞)`. -/
theorem ex410_cycleCost_eq {t : ℝ} (ht : 0 ≤ t) :
    cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0) t =
      if t ≤ 49 / 10 then -3 / 20
      else if t ≤ 99 / 20 then -3 / 20 + 30 * (t - 49 / 10) ^ 2 + (3 / 20) * (t - 49 / 10)
      else if t ≤ 5 then -30 * (5 - t) ^ 2 + (3 / 20) * (t - 49 / 10)
      else (3 / 20) * (t - 49 / 10) := by
  rw [cycleCost_def]; simp only [mul_zero, intervalIntegral.integral_zero, add_zero]
  have hint0 : ∫ u in (0 : ℝ)..(49 / 10), ex410Gap u = 0 := by
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
      rw [Set.uIoo_of_lt (by norm_num : (0 : ℝ) < 49 / 10)] at hu; simp [ex410Gap, hu.2]]; simp
  by_cases h1 : t ≤ 49 / 10
  · have hint_t : ∫ u in (0 : ℝ)..t, ex410Gap u = 0 := by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp
      · rw [intervalIntegral.integral_congr_uIoo (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
          rw [Set.uIoo_of_lt hpos] at hu; simp [ex410Gap, lt_of_lt_of_le hu.2 h1]]; simp
    simp only [ex410Salvage, h1, ↓reduceIte, hint_t, add_zero]; norm_num
  · have hgt : 49 / 10 < t := not_le.mp h1
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (ex410_costAssumptions.toFunctionalityGapAssumptions.intervalIntegrable
        (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 49 / 10))
      (ex410_costAssumptions.toFunctionalityGapAssumptions.intervalIntegrable
        (by norm_num : (0 : ℝ) ≤ 49 / 10) ht)).symm
    have hint_tail : ∫ u in (49 / 10 : ℝ)..t, ex410Gap u = (3 / 20) * (t - 49 / 10) := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (3 / 20 : ℝ)) fun u hu ↦ by
          rw [Set.uIcc_of_le hgt.le] at hu; simp [ex410Gap, not_lt.mpr hu.1],
        intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hsplit, hint0, zero_add, hint_tail]
    dsimp only [ex410Salvage]; simp only [h1, ↓reduceIte]; split_ifs <;> ring

/-- The benchmark cycle cost is S-shaped on `[0, 10]` with inflection point `99 / 20`. -/
theorem ex410_isSShapedWithInflection :
    IsSShapedWithInflection
      (cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0)) 10 (99 / 20) := by
  set C := cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0)
  have hv_conc : ConcaveOn ℝ (Set.Icc 0 (99 / 20)) ex410Salvage := by
    refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 (99 / 20))
      ex410Salvage_differentiable.continuous.continuousOn
      ex410Salvage_differentiable.differentiableOn fun a ha b hb hab ↦ ?_
    rw [interior_Icc] at ha hb
    rw [(hasDerivAt_ex410Salvage a).deriv, (hasDerivAt_ex410Salvage b).deriv]
    dsimp only [ex410SalvageDeriv]
    have ha2 : a ≤ 99 / 20 := ha.2.le; have hb2 : b ≤ 99 / 20 := hb.2.le; split_ifs <;> linarith
  have hC_conc_right : ConcaveOn ℝ (Set.Icc (99 / 20) 10) C := by
    let g : ℝ → ℝ := fun t ↦ -ex410Salvage t + (3 / 20) * (t - 49 / 10)
    have hg_diff : ∀ t : ℝ, HasDerivAt g (-ex410SalvageDeriv t + 3 / 20) t := fun t ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ (3 / 20) * (y - 49 / 10)) (3 / 20) t := by
        convert ((hasDerivAt_id' t).sub_const (49 / 10 : ℝ)).const_mul (3 / 20 : ℝ) using 1; ring
      exact (hasDerivAt_ex410Salvage t).neg.add hlin
    have hg_conc : ConcaveOn ℝ (Set.Icc (99 / 20) 10) g := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Icc (99 / 20) 10)
        (fun t _ ↦ (hg_diff t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_diff t).differentiableAt.differentiableWithinAt) fun a ha b hb hab ↦ ?_
      rw [interior_Icc] at ha hb; rw [(hg_diff a).deriv, (hg_diff b).deriv]
      dsimp only [ex410SalvageDeriv]
      simp only [show ¬ a ≤ 49 / 10 by linarith [ha.1], not_le.mpr ha.1,
        show ¬ b ≤ 49 / 10 by linarith [hb.1], not_le.mpr hb.1, ↓reduceIte]; split_ifs <;> linarith
    refine hg_conc.congr fun t ht ↦ ?_
    dsimp only [C, g]; rw [ex410_cycleCost_eq (by linarith [ht.1] : 0 ≤ t)]
    dsimp only [ex410Salvage]
    simp only [show ¬ t ≤ 49 / 10 by linarith [ht.1], ↓reduceIte]
    split_ifs with ht2 <;> [(rw [le_antisymm ht2 ht.1]; norm_num); ring; ring]
  have hgap_cont : ContinuousAt ex410Gap (99 / 20) :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (3 / 20 : ℝ)) (99 / 20)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (49 / 10 : ℝ) < 99 / 20))
        fun y hy ↦ by simp [ex410Gap, not_lt.mpr (hy : 49 / 10 < y).le])
  have hC_hasDeriv : HasDerivAt C (63 / 20) (99 / 20) := by
    have hd := hasDerivAt_cycleCost ex410_costAssumptions (by norm_num : (0 : ℝ) < 99 / 20)
      hgap_cont continuousAt_const continuousAt_const
    rwa [(hasDerivAt_ex410Salvage (99 / 20)).deriv,
      show -ex410SalvageDeriv (99 / 20) + ex410Gap (99 / 20) + 0 * 0 = 63 / 20 by
        norm_num [ex410SalvageDeriv, ex410Gap]] at hd
  refine { inflection_mem := by norm_num
           convex_left := cycleCost_convexOn_of_salvage_concave ex410_costAssumptions hv_conc
           concave_right := hC_conc_right
           differentiableAt_inflection := hC_hasDeriv.differentiableAt
           technical_req := fun Δ hΔ _ ↦ ?_ }
  rw [hC_hasDeriv.deriv]
  have hC_x : C (99 / 20) = -27 / 400 := by
    dsimp only [C]; rw [ex410_cycleCost_eq (by norm_num)]; norm_num
  have hC_dx : C (99 / 20 + Δ) =
      if 99 / 20 + Δ ≤ 5 then -30 * (5 - (99 / 20 + Δ)) ^ 2 + (3 / 20) * (99 / 20 + Δ - 49 / 10)
      else (3 / 20) * (99 / 20 + Δ - 49 / 10) := by
    dsimp only [C]; rw [ex410_cycleCost_eq (by linarith)]
    simp [show ¬ (99 / 20 + Δ ≤ 49 / 10) by linarith, show ¬ (99 / 20 + Δ ≤ 99 / 20) by linarith]
  rw [hC_x, hC_dx]; split_ifs <;> [nlinarith [sq_pos_of_pos hΔ]; linarith]

/-- At `H = 10`, the S-shaped benchmark cycle cost evaluates to `153 / 200` (`0.765`). -/
theorem ex410_cycleCost_ten :
    cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0) 10 = 153 / 200 := by
  rw [ex410_cycleCost_eq (by norm_num)]; norm_num

/-- Upper bound `N̄ = 61 / 40` (`1.525`) on optimal upgrades in the S-shaped benchmark. -/
theorem ex410_upperBoundUpgrades :
    upperBoundUpgrades (3 / 4) ex410Salvage
      (cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0)) 10 = 61 / 40 := by
  rw [upperBoundUpgrades_def, ex410_cycleCost_ten]; norm_num [ex410Salvage]

/-- Cost `63 / 100` (`0.63`) of upgrading once at `T₁ = 49 / 10` (`T₂ = 51 / 10`). -/
theorem ex410_sShapedTailCost :
    sShapedTailCost (cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0))
      (3 / 4) 10 1 (51 / 10) = 63 / 100 := by
  rw [sShapedTailCost_def, show (10 - 51 / 10 : ℝ) / ((1 : ℕ) : ℝ) = 49 / 10 by norm_num,
    ex410_cycleCost_eq (by norm_num), ex410_cycleCost_eq (by norm_num)]; norm_num

/-- Cost `39 / 50` (`0.78`) of the equidistant `N = 1` policy (`T₁ = T₂ = 5`). -/
theorem ex410_equidistantBaseCost :
    equidistantBaseCost (cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0))
      (3 / 4) 10 1 = 39 / 50 := by
  rw [equidistantBaseCost_def, show (10 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 5 by norm_num,
    ex410_cycleCost_eq (by norm_num)]; norm_num

/-- Global optimality of upgrading once at `T₁ = 49 / 10` (`T₂ = 51 / 10`) in the S-shaped
benchmark (`H = 10`, `c₀ = 3 / 4`). -/
theorem ex410_isOptimalBase_sShapedTail :
    IsOptimalBase (cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0)) (3 / 4)
      (UpgradePolicy.sShapedTail (H := 10) 1 le_rfl (51 / 10) (by norm_num) (by norm_num)) := by
  set C := cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0)
  have hpair : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 10 → 63 / 100 ≤ 3 / 4 + C a + C b := by
    suffices hord : ∀ a b : ℝ, 0 ≤ a → 5 ≤ b → a + b = 10 → 63 / 100 ≤ 3 / 4 + C a + C b by
      intro a b ha hb hab
      exact if hb5 : 5 ≤ b then hord a b ha hb5 hab
        else by linarith [hord b a hb (by linarith) (by linarith)]
    intro a b ha hb5 hab
    have hCb : C b = (3 / 20) * (b - 49 / 10) := by
      dsimp only [C]; rw [ex410_cycleCost_eq (by linarith)]
      rcases eq_or_lt_of_le hb5 with rfl | hb_gt <;> [norm_num;
        simp [show ¬ b ≤ 49 / 10 by linarith, show ¬ b ≤ 99 / 20 by linarith, not_le.mpr hb_gt]]
    by_cases hb51 : 51 / 10 ≤ b
    · have hCa := neg_salvage_zero_le_cycleCost ex410_costAssumptions ha
      have hv0 : ex410Salvage 0 = 3 / 20 := by norm_num [ex410Salvage]
      dsimp only [C] at *; rw [hCb]; linarith
    · have ha49 : 49 / 10 ≤ a := by linarith
      have hCa : -3 / 20 + (3 / 20) * (a - 49 / 10) ≤ C a := by
        dsimp only [C]; rw [ex410_cycleCost_eq ha]; split_ifs with h1 h2
        · rw [le_antisymm h1 ha49]; norm_num
        · nlinarith [sq_nonneg (a - 49 / 10)]
        · linarith [show (5 - a) ^ 2 ≤ (1 / 20) ^ 2 by nlinarith]
        · linarith
      rw [hCb]; linarith
  rintro ⟨_ | _ | n, T, hnonneg, hsum⟩
  · rw [baseCost_sShapedTail, ex410_sShapedTailCost,
      UpgradePolicy.eq_noUpgrade_of_N_eq_zero (pi := ⟨0, T, hnonneg, hsum⟩) rfl (by norm_num),
      baseCost_noUpgrade]
    dsimp only [C]; rw [ex410_cycleCost_ten]; norm_num
  · rw [baseCost_sShapedTail, ex410_sShapedTailCost, baseCost_def]
    change (63 / 100 : ℝ) ≤ ((1 : ℕ) : ℝ) * (3 / 4) + ∑ i : Fin 2, C (T i)
    rw [Fin.sum_univ_two] at hsum ⊢
    have hp := hpair (T 0) (T 1) (hnonneg 0) (hnonneg 1) hsum; push_cast; linarith
  · rw [baseCost_sShapedTail, ex410_sShapedTailCost]
    let pi : UpgradePolicy 10 := ⟨n + 2, T, hnonneg, hsum⟩
    have hlow := net_upgrade_mul_le_baseCost ex410_costAssumptions pi
    have hv0 : ex410Salvage 0 = 3 / 20 := by norm_num [ex410Salvage]
    have hN2 : (2 : ℝ) ≤ (pi.N : ℝ) := by
      change (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ); exact_mod_cast (by omega)
    dsimp only [C] at *; rw [hv0] at hlow; linarith

/-- Minimal base-case total cost in the S-shaped benchmark equals `63 / 100` (`0.63`). -/
theorem ex410_minBaseCost :
    minBaseCost 10 (cycleCost ex410Salvage ex410Gap (fun _ ↦ 0) (fun _ ↦ 0)) (3 / 4) =
      63 / 100 := by
  rw [← IsOptimalBase.baseCost_eq_minBaseCost ex410_isOptimalBase_sShapedTail,
    baseCost_sShapedTail, ex410_sShapedTailCost]

/-! ### General Piecewise Convex-Concave Cycle Costs -/

/-- Finite partition of `[0, H]` into `k` pairwise disjoint intervals alternating between closed
intervals on which `C` is convex (`Odd (l.1 + 1)`) and open intervals on which `C` is concave
(`Even (l.1 + 1)`). -/
def IsAlternatingConvexConcavePartition (C : ℝ → ℝ) (H : ℝ) {k : ℕ}
    (part : Fin k → Set ℝ) : Prop :=
  (⋃ l, part l) = Set.Icc 0 H ∧ Pairwise (Disjoint on part) ∧
  (∀ l : Fin k, Odd (l.1 + 1) →
    ∃ a b, 0 ≤ a ∧ a ≤ b ∧ b ≤ H ∧ part l = Set.Icc a b ∧ ConvexOn ℝ (part l) C) ∧
  (∀ l : Fin k, Even (l.1 + 1) →
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ H ∧ part l = Set.Ioo a b ∧ ConcaveOn ℝ (part l) C)

/-- Explicit conjunction unfolding of `IsAlternatingConvexConcavePartition`. -/
theorem isAlternatingConvexConcavePartition_def (C : ℝ → ℝ) (H : ℝ) {k : ℕ}
    (part : Fin k → Set ℝ) :
    IsAlternatingConvexConcavePartition C H part ↔
      (⋃ l, part l) = Set.Icc 0 H ∧ Pairwise (Disjoint on part) ∧
      (∀ l : Fin k, Odd (l.1 + 1) →
        ∃ a b, 0 ≤ a ∧ a ≤ b ∧ b ≤ H ∧ part l = Set.Icc a b ∧ ConvexOn ℝ (part l) C) ∧
      (∀ l : Fin k, Even (l.1 + 1) →
        ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ H ∧ part l = Set.Ioo a b ∧ ConcaveOn ℝ (part l) C) := Iff.rfl

/-- Any convex function on `[0, H]` (`0 ≤ H`) forms a 1-piece alternating partition. -/
theorem isAlternatingConvexConcavePartition_singleton_convex {C : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hConv : ConvexOn ℝ (Set.Icc 0 H) C) :
    IsAlternatingConvexConcavePartition C H (![Set.Icc 0 H]) := by
  rw [isAlternatingConvexConcavePartition_def]
  refine ⟨by ext x; simp, fun i j hij ↦ by fin_cases i; fin_cases j; exact False.elim (hij rfl),
    fun l _ ↦ by fin_cases l; exact ⟨0, H, le_rfl, hH, le_rfl, rfl, hConv⟩,
    fun l hl ↦ by fin_cases l; rcases hl with ⟨k, hk⟩; simp at hk; omega⟩

/-- Any concave function on `[0, H]` (`0 < H`) forms a 3-piece alternating partition
`![Set.Icc 0 0, Set.Ioo 0 H, Set.Icc H H]`. -/
theorem isAlternatingConvexConcavePartition_concave {C : ℝ → ℝ} {H : ℝ} (hH : 0 < H)
    (hConc : ConcaveOn ℝ (Set.Icc 0 H) C) :
    IsAlternatingConvexConcavePartition C H (![Set.Icc 0 0, Set.Ioo 0 H, Set.Icc H H]) := by
  rw [isAlternatingConvexConcavePartition_def]; refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_Icc, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hy0, hyH⟩ ↦
      if hyz : y ≤ 0 then Or.inl ⟨hy0, hyz⟩
      else if hyH' : y < H then Or.inr (Or.inl ⟨not_le.mp hyz, hyH'⟩)
      else Or.inr (Or.inr ⟨not_lt.mp hyH', hyH⟩)⟩
    rintro (⟨hy0, hyz⟩ | ⟨hy0, hyH⟩ | ⟨hyH1, hyH2⟩) <;>
      [exact ⟨hy0, le_trans hyz hH.le⟩; exact ⟨hy0.le, hyH.le⟩; exact ⟨le_trans hH.le hyH1, hyH2⟩]
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
    fin_cases i <;> fin_cases j <;> simp at hij hyi hyj <;> linarith
  · intro l hl; fin_cases l
    · refine ⟨0, 0, le_rfl, le_rfl, hH.le, rfl, convex_Icc 0 0, ?_⟩
      intro a ha b hb α β _ _ hαβ; rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]
      simp only [smul_eq_mul, ← add_mul, hαβ, one_mul, le_rfl]
    · rcases hl with ⟨k, hk⟩; simp at hk
    · refine ⟨H, H, hH.le, le_rfl, le_rfl, rfl, convex_Icc H H, ?_⟩
      intro a ha b hb α β _ _ hαβ; rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]
      simp only [smul_eq_mul, ← add_mul, hαβ, one_mul, le_rfl]
  · intro l hl; fin_cases l
    · rcases hl with ⟨k, hk⟩; simp at hk; omega
    · exact ⟨0, H, le_rfl, hH, le_rfl, rfl,
        hConc.subset Set.Ioo_subset_Icc_self (convex_Ioo 0 H)⟩
    · rcases hl with ⟨k, hk⟩; simp at hk; omega

/-- Any S-shaped function on `[0, H]` with inflection `x ∈ (0, H)` forms a 3-piece alternating
partition `![Set.Icc 0 x, Set.Ioo x H, Set.Icc H H]`. -/
theorem isAlternatingConvexConcavePartition_of_sShaped {C : ℝ → ℝ} {H x : ℝ}
    (hs : IsSShapedWithInflection C H x) :
    IsAlternatingConvexConcavePartition C H (![Set.Icc 0 x, Set.Ioo x H, Set.Icc H H]) := by
  have hx0 : 0 < x := hs.inflection_pos; have hxH : x < H := hs.inflection_lt_horizon
  rw [isAlternatingConvexConcavePartition_def]; refine ⟨?_, ?_, ?_, ?_⟩
  · ext y
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_Icc, Set.mem_Ioo]
    refine ⟨?_, fun ⟨hy0, hyH⟩ ↦
      if hyx : y ≤ x then Or.inl ⟨hy0, hyx⟩
      else if hyH' : y < H then Or.inr (Or.inl ⟨not_le.mp hyx, hyH'⟩)
      else Or.inr (Or.inr ⟨not_lt.mp hyH', hyH⟩)⟩
    rintro (⟨hy0, hyx⟩ | ⟨hyx, hyH⟩ | ⟨hyH1, hyH2⟩) <;>
      [exact ⟨hy0, le_trans hyx hxH.le⟩; exact ⟨le_trans hx0.le hyx.le, hyH.le⟩;
       exact ⟨le_trans (lt_trans hx0 hxH).le hyH1, hyH2⟩]
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
    fin_cases i <;> fin_cases j <;> simp at hij hyi hyj <;> linarith
  · intro l hl; fin_cases l
    · exact ⟨0, x, le_rfl, hx0.le, hxH.le, rfl, hs.convex_left⟩
    · rcases hl with ⟨k, hk⟩; simp at hk
    · refine ⟨H, H, (lt_trans hx0 hxH).le, le_rfl, le_rfl, rfl, convex_Icc H H, ?_⟩
      intro a ha b hb α β _ _ hαβ; rw [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]
      simp only [smul_eq_mul, ← add_mul, hαβ, one_mul, le_rfl]
  · intro l hl; fin_cases l
    · rcases hl with ⟨k, hk⟩; simp at hk; omega
    · exact ⟨x, H, hx0.le, hxH, le_rfl, rfl,
        hs.concave_right.subset Set.Ioo_subset_Icc_self (convex_Ioo x H)⟩
    · rcases hl with ⟨k, hk⟩; simp at hk; omega

private lemma concaveOn_Icc_of_concaveOn_Ioo_of_continuousOn {C : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hCont : ContinuousOn C (Set.Icc a b)) (hConc : ConcaveOn ℝ (Set.Ioo a b) C) :
    ConcaveOn ℝ (Set.Icc a b) C := by
  refine ⟨convex_Icc a b, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]; set mid := (a + b) / 2
  let t : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  let pt : ℝ → ℕ → ℝ := fun z n ↦ (1 - t n) * z + t n * mid
  have ht_pos : ∀ n, 0 < t n := fun n ↦ inv_pos.mpr (by positivity)
  have ht_lt1 : ∀ n, t n < 1 := fun n ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
  have hpt_Ioo : ∀ {z}, z ∈ Set.Icc a b → ∀ n, pt z n ∈ Set.Ioo a b := fun {z} hz n ↦ by
    have := ht_pos n; have := ht_lt1 n; dsimp only [pt, mid]; constructor <;> nlinarith [hz.1, hz.2]
  have hcomb_Ioo : ∀ n, α * pt x n + β * pt y n ∈ Set.Ioo a b := fun n ↦ by
    have hconv : Convex ℝ (Set.Ioo a b) := convex_Ioo a b
    simpa [smul_eq_mul] using hconv (hpt_Ioo hx n) (hpt_Ioo hy n) hα hβ hαβ
  have ht_tend : Filter.Tendsto t Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hconv_pt : ∀ z : ℝ, Filter.Tendsto (pt z) Filter.atTop (nhds z) := fun z ↦ by
    simpa [pt] using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tend).mul_const z).add
      (ht_tend.mul_const mid)
  have hpt_within : ∀ {z}, (hz : z ∈ Set.Icc a b) →
      Filter.Tendsto (pt z) Filter.atTop (nhdsWithin z (Set.Icc a b)) := fun hz ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hconv_pt _)
      (Filter.Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hpt_Ioo hz n))
  have hcomb_mem : α * x + β * y ∈ Set.Icc a b := by
    have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
    simpa [smul_eq_mul] using hconv hx hy hα hβ hαβ
  have hcomb_tend := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((hconv_pt x).const_mul α).add ((hconv_pt y).const_mul β))
    (Filter.Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (hcomb_Ioo n))
  exact le_of_tendsto_of_tendsto
    ((((hCont x hx).tendsto.comp (hpt_within hx)).const_mul α).add
      (((hCont y hy).tendsto.comp (hpt_within hy)).const_mul β))
    ((hCont _ hcomb_mem).tendsto.comp hcomb_tend)
    (Filter.Eventually.of_forall fun n ↦ by
      simpa [smul_eq_mul] using hConc.2 (hpt_Ioo hx n) (hpt_Ioo hy n) hα hβ hαβ)

/-- For any alternating piecewise convex-concave partition of `[0, H]` (`H > 0`), there exists a
base-case optimal policy having at most one cycle in each even (concave open) interval and equal
cycle lengths within each odd (convex closed) interval. -/
theorem exists_isOptimalBase_piecewise_convex_concave {c₀ : ℝ} {v c_f h k : ℝ → ℝ}
    (hc : CostAssumptions c₀ v c_f h k) {H : ℝ} (hH : 0 < H) {m : ℕ} {part : Fin m → Set ℝ}
    (hpart : IsAlternatingConvexConcavePartition (cycleCost v c_f h k) H part) :
    ∃ pi : UpgradePolicy H, IsOptimalBase (cycleCost v c_f h k) c₀ pi ∧
      (∀ l : Fin m, Even (l.1 + 1) → ∀ i j : Fin (pi.N + 1),
        pi.T i ∈ part l → pi.T j ∈ part l → i = j) ∧
      (∀ l : Fin m, Odd (l.1 + 1) → ∀ i j : Fin (pi.N + 1),
        pi.T i ∈ part l → pi.T j ∈ part l → pi.T i = pi.T j) := by
  classical
  set C := cycleCost v c_f h k; obtain ⟨hunion, hdisj, hodd, heven⟩ := hpart
  let inEven : ℝ → Prop := fun t ↦ ∃ l : Fin m, Even (l.1 + 1) ∧ t ∈ part l
  have hendpt_not_inEven : ∀ (l : Fin m) {a b : ℝ},
      a < b → part l = Set.Ioo a b → ¬ inEven a ∧ ¬ inEven b := fun l {a b} hab hpl ↦
    ⟨fun ⟨l', hl'_ev, ha_mem⟩ ↦ by
      have hne : l' ≠ l := fun heq ↦ by rw [heq, hpl] at ha_mem; exact lt_irrefl a ha_mem.1
      obtain ⟨a', b', _, _, _, hpl', _⟩ := heven l' hl'_ev; rw [hpl'] at ha_mem
      have hmin : a < min b b' := lt_min hab ha_mem.2
      exact Set.disjoint_left.mp (hdisj hne)
        (by rw [hpl']; exact ⟨by linarith [ha_mem.1], by linarith [min_le_right b b']⟩ :
          (a + min b b') / 2 ∈ part l')
        (by rw [hpl]; exact ⟨by linarith, by linarith [min_le_left b b']⟩),
     fun ⟨l', hl'_ev, hb_mem⟩ ↦ by
      have hne : l' ≠ l := fun heq ↦ by rw [heq, hpl] at hb_mem; exact lt_irrefl b hb_mem.2
      obtain ⟨a', b', _, _, _, hpl', _⟩ := heven l' hl'_ev; rw [hpl'] at hb_mem
      have hmax : max a a' < b := max_lt hab hb_mem.1
      exact Set.disjoint_left.mp (hdisj hne)
        (by rw [hpl']; exact ⟨by linarith [le_max_right a a'], by linarith [hb_mem.2]⟩ :
          (max a a' + b) / 2 ∈ part l')
        (by rw [hpl]; exact ⟨by linarith [le_max_left a a'], by linarith⟩)⟩
  have hphase1 : ∀ (c : ℕ) (pi : UpgradePolicy H), IsOptimalBase C c₀ pi →
      (Finset.univ.filter fun i : Fin (pi.N + 1) ↦ inEven (pi.T i)).card ≤ c →
      ∃ pi₁ : UpgradePolicy H, IsOptimalBase C c₀ pi₁ ∧
        ∀ l : Fin m, Even (l.1 + 1) →
          (Finset.univ.filter fun i : Fin (pi₁.N + 1) ↦ pi₁.T i ∈ part l).card ≤ 1 := by
    intro c; induction c with
    | zero =>
      intro pi hopt hcard0; refine ⟨pi, hopt, fun l hl ↦ ?_⟩
      have hsub : (Finset.univ.filter fun i : Fin (pi.N + 1) ↦ pi.T i ∈ part l) ⊆
          (Finset.univ.filter fun i : Fin (pi.N + 1) ↦ inEven (pi.T i)) := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact ⟨l, hl, hi⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans hcard0 (Nat.zero_le 1))
    | succ c ih =>
      intro pi hopt hcard
      by_cases hex : ∃ l : Fin m, Even (l.1 + 1) ∧
          1 < (Finset.univ.filter fun i : Fin (pi.N + 1) ↦ pi.T i ∈ part l).card
      · obtain ⟨l, hl_ev, hgt1⟩ := hex
        obtain ⟨i₀, hi₀, j₀, hj₀, hij₀⟩ := Finset.one_lt_card.mp hgt1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hj₀
        obtain ⟨i, j, hij, hi_mem, hj_mem, hij_le⟩ :
            ∃ i j : Fin (pi.N + 1), i ≠ j ∧ pi.T i ∈ part l ∧ pi.T j ∈ part l ∧
              pi.T i ≤ pi.T j :=
          if hle : pi.T i₀ ≤ pi.T j₀ then ⟨i₀, j₀, hij₀, hi₀, hj₀, hle⟩
          else ⟨j₀, i₀, hij₀.symm, hj₀, hi₀, le_of_not_ge hle⟩
        obtain ⟨a, b, ha0, hab, _, hpl, hconc_Ioo⟩ := heven l hl_ev
        have hconc_Icc := concaveOn_Icc_of_concaveOn_Ioo_of_continuousOn hab
          ((cycleCost_continuousOn hc).mono fun x hx ↦ Set.mem_Ici.mpr (le_trans ha0 hx.1))
          (hpl ▸ hconc_Ioo)
        rw [hpl] at hi_mem hj_mem; set δ := min (pi.T i - a) (b - pi.T j)
        have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hi_mem.1) (sub_pos.mpr hj_mem.2)
        set u := pi.T i - δ; set w := pi.T j + δ
        have hu_a : a ≤ u := by dsimp [u]; linarith [min_le_left (pi.T i - a) (b - pi.T j)]
        have hw_b : w ≤ b := by dsimp [w]; linarith [min_le_right (pi.T i - a) (b - pi.T j)]
        have hwu_pos : 0 < w - u := by dsimp [u, w]; linarith
        set α := (w - pi.T i) / (w - u); set β := (pi.T i - u) / (w - u)
        have hα0 : 0 ≤ α := div_nonneg (by dsimp [w]; linarith) hwu_pos.le
        have hβ0 : 0 ≤ β := div_nonneg (by dsimp [u]; linarith) hwu_pos.le
        have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [hwu_pos.ne']; ring
        have hci : α * C u + β * C w ≤ C (pi.T i) := by
          have h := hconc_Icc.2 ⟨hu_a, by dsimp [u]; linarith [hj_mem.2]⟩
            ⟨by dsimp [w]; linarith [hi_mem.1], hw_b⟩ hα0 hβ0 hαβ
          simp only [smul_eq_mul] at h
          rwa [show α * u + β * w = pi.T i by dsimp only [α, β]; field_simp [hwu_pos.ne']; ring]
            at h
        have hcj : β * C u + α * C w ≤ C (pi.T j) := by
          have h1 : pi.T i - u = w - pi.T j := by dsimp [u, w]; ring
          have h2 : w - pi.T i = pi.T j - u := by dsimp [u, w]; ring
          have h := hconc_Icc.2 ⟨hu_a, by dsimp [u]; linarith [hj_mem.2]⟩
            ⟨by dsimp [w]; linarith [hi_mem.1], hw_b⟩ hβ0 hα0 (by linarith)
          simp only [smul_eq_mul] at h
          rwa [show β * u + α * w = pi.T j by
            dsimp only [α, β]; rw [h1, h2]; field_simp [hwu_pos.ne']; ring] at h
        have hCuw : C u + C w ≤ C (pi.T i) + C (pi.T j) := by
          have hsum := add_le_add hci hcj
          rwa [show (α * C u + β * C w) + (β * C u + α * C w) = (α + β) * (C u + C w) by ring,
            hαβ, one_mul] at hsum
        let pi' := pi.replacePair i j hij u w (le_trans ha0 hu_a)
          (le_trans (pi.nonneg j) (by dsimp [w]; linarith)) (by dsimp [u, w]; ring)
        have hcost_le : baseCost C c₀ pi' ≤ baseCost C c₀ pi := by
          dsimp only [pi']; rw [baseCost_replacePair]; linarith
        have hendpts := hendpt_not_inEven l hab hpl
        have hcard_lt : (Finset.univ.filter fun r : Fin (pi'.N + 1) ↦ inEven (pi'.T r)).card <
            (Finset.univ.filter fun r : Fin (pi.N + 1) ↦ inEven (pi.T r)).card := by
          change (Finset.univ.filter fun r : Fin (pi.N + 1) ↦
            inEven ((pi.replacePair i j hij u w (le_trans ha0 hu_a)
              (le_trans (pi.nonneg j) (by dsimp [w]; linarith))
              (by dsimp [u, w]; ring)).T ⟨r.1, r.2⟩)).card < _
          refine Finset.card_lt_card ⟨fun r hr ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            rw [UpgradePolicy.replacePair_T] at hr
            by_cases hri : r.1 = i.1
            · exact ⟨l, hl_ev, (Fin.ext hri : r = i) ▸ hpl.symm ▸ hi_mem⟩
            · by_cases hrj : r.1 = j.1
              · exact ⟨l, hl_ev, (Fin.ext hrj : r = j) ▸ hpl.symm ▸ hj_mem⟩
              · simpa only [hri, hrj, ↓reduceIte] using hr
          · have hij_val : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
            rcases min_choice (pi.T i - a) (b - pi.T j) with hmin | hmin
            · have hi_in' := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, l, hl_ev, hpl.symm ▸ hi_mem⟩))).2
              rw [UpgradePolicy.replacePair_T] at hi_in'
              simp only [↓reduceIte] at hi_in'
              have hua : u = a := by dsimp [u, δ]; linarith
              exact hendpts.1 (hua ▸ hi_in')
            · have hj_in' := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
                ⟨Finset.mem_univ j, l, hl_ev, hpl.symm ▸ hj_mem⟩))).2
              rw [UpgradePolicy.replacePair_T] at hj_in'
              simp only [hij_val, ↓reduceIte] at hj_in'
              have hwb : w = b := by dsimp [w, δ]; linarith
              exact hendpts.2 (hwb ▸ hj_in')
        exact ih pi' (fun p ↦ le_trans hcost_le (hopt p))
          (Nat.lt_succ_iff.mp (lt_of_lt_of_le hcard_lt hcard))
      · push Not at hex; exact ⟨pi, hopt, hex⟩
  obtain ⟨pi₀, hopt₀⟩ := exists_isOptimalBase hc hH.le
  obtain ⟨pi₁, hopt₁, hev₁⟩ := hphase1 (pi₀.N + 1) pi₀ hopt₀
    (le_trans (Finset.card_filter_le _ _) (by simp))
  let S : Fin m → Finset (Fin (pi₁.N + 1)) := fun l ↦ Finset.univ.filter (fun i ↦ pi₁.T i ∈ part l)
  have huniq_part : ∀ (i : Fin (pi₁.N + 1)) {l₁ l₂ : Fin m},
      pi₁.T i ∈ part l₁ → pi₁.T i ∈ part l₂ → l₁ = l₂ := fun i {l₁ l₂} h1 h2 ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) h1 h2
  choose idx hidx using fun i : Fin (pi₁.N + 1) ↦ Set.mem_iUnion.mp (hunion.symm ▸ pi₁.T_mem_Icc i)
  let avg : Fin m → ℝ := fun l ↦ (∑ r ∈ S l, pi₁.T r) / ((S l).card : ℝ)
  have hS_eq : ∀ l, S l = Finset.univ.filter (fun i : Fin (pi₁.N + 1) ↦ idx i = l) := fun l ↦ by
    ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ huniq_part i (hidx i) hi, fun heq ↦ heq ▸ hidx i⟩
  have hfiber_sum : ∀ f : Fin (pi₁.N + 1) → ℝ, ∑ i, f i = ∑ l, ∑ i ∈ S l, f i := fun f ↦ by
    simp only [hS_eq]; exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f).symm
  have havg_mem : ∀ i : Fin (pi₁.N + 1), avg (idx i) ∈ part (idx i) := fun i ↦ by
    have hiS : i ∈ S (idx i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hidx i⟩
    rcases Nat.even_or_odd ((idx i).1 + 1) with hev_l | hodd_l
    · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp
        (le_antisymm (hev₁ (idx i) hev_l) (Finset.card_pos.mpr ⟨i, hiS⟩))
      have hi_eq : i = r₀ := Finset.mem_singleton.mp (hr₀ ▸ hiS)
      have havg_eq : avg (idx i) = pi₁.T r₀ := by dsimp only [avg, S]; rw [hr₀]; simp
      rw [havg_eq, ← hi_eq]; exact hidx i
    · obtain ⟨a, b, _, _, _, hpl, _⟩ := hodd (idx i) hodd_l; rw [hpl]
      have hcpos : (0 : ℝ) < ((S (idx i)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiS⟩)
      have hm := (convex_Icc a b).sum_mem (t := S (idx i))
        (w := fun _ ↦ ((S (idx i)).card : ℝ)⁻¹) (z := pi₁.T)
        (fun _ _ ↦ inv_nonneg.mpr hcpos.le) (by simp [nsmul_eq_mul, mul_inv_cancel₀ hcpos.ne'])
        (fun r hr ↦ hpl ▸ (Finset.mem_filter.mp hr).2)
      simpa [smul_eq_mul, ← Finset.mul_sum, avg, div_eq_inv_mul] using hm
  have hsum_avg : ∑ i : Fin (pi₁.N + 1), avg (idx i) = H := by
    rw [hfiber_sum]
    have hfib : ∀ l : Fin m, ∑ i ∈ S l, avg (idx i) = ∑ i ∈ S l, pi₁.T i := fun l ↦ by
      by_cases hne : (S l).Nonempty
      · have hc1 : ∑ i ∈ S l, avg (idx i) = ∑ _ ∈ S l, avg l := Finset.sum_congr rfl fun i hi ↦ by
          rw [hS_eq l] at hi; rw [(Finset.mem_filter.mp hi).2]
        rw [hc1, Finset.sum_const, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    rw [Finset.sum_congr rfl fun l _ ↦ hfib l, ← hfiber_sum]; exact pi₁.sum_eq
  let pi₂ : UpgradePolicy H :=
    { N := pi₁.N, T := fun i ↦ avg (idx i)
      nonneg := fun _ ↦ div_nonneg (Finset.sum_nonneg fun r _ ↦ pi₁.nonneg r) (Nat.cast_nonneg _)
      sum_eq := hsum_avg }
  have hcost_le : baseCost C c₀ pi₂ ≤ baseCost C c₀ pi₁ := by
    rw [baseCost_def, baseCost_def]
    change (pi₁.N : ℝ) * c₀ + ∑ i : Fin (pi₁.N + 1), C (avg (idx i)) ≤ _
    have hfib_le : ∀ l : Fin m, ∑ i ∈ S l, C (avg (idx i)) ≤ ∑ i ∈ S l, C (pi₁.T i) := fun l ↦ by
      by_cases hne : (S l).Nonempty
      · have hc1 : ∑ i ∈ S l, C (avg (idx i)) = ∑ _ ∈ S l, C (avg l) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hS_eq l] at hi; rw [(Finset.mem_filter.mp hi).2]
        rw [hc1, Finset.sum_const, nsmul_eq_mul]
        rcases Nat.even_or_odd (l.1 + 1) with hev_l | hodd_l
        · obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp
            (le_antisymm (hev₁ l hev_l) (Finset.card_pos.mpr hne))
          dsimp only [avg, S]; rw [hr₀]; simp
        · obtain ⟨_, _, _, _, _, _, hconv_l⟩ := hodd l hodd_l
          exact card_mul_map_avg_le_sum hne hconv_l fun r hr ↦ (Finset.mem_filter.mp hr).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    rw [hfiber_sum (fun i ↦ C (avg (idx i))), hfiber_sum (fun i ↦ C (pi₁.T i))]
    linarith [Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hfib_le l]
  have hmem_iff : ∀ (i : Fin (pi₁.N + 1)) (l : Fin m),
      pi₂.T i ∈ part l ↔ pi₁.T i ∈ part l := fun i l ↦
    ⟨fun hm ↦ (by
      by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (havg_mem i) hm : idx i = l) ▸ hidx i,
     fun hm ↦ huniq_part i (hidx i) hm ▸ havg_mem i⟩
  refine ⟨pi₂, fun p ↦ le_trans hcost_le (hopt₁ p),
    fun l hl_ev i j hi hj ↦ Finset.card_le_one_iff.mp (hev₁ l hl_ev)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hmem_iff i l).mp hi⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hmem_iff j l).mp hj⟩),
    fun l _ i j hi hj ↦ ?_⟩
  change avg (idx i) = avg (idx j)
  rw [huniq_part i (hidx i) ((hmem_iff i l).mp hi), huniq_part j (hidx j) ((hmem_iff j l).mp hj)]

/-- Smooth (`C¹`) salvage value on `[0, 10]` generating a cycle cost convex on `[0, 1]` and
`[5, 10]` and concave on `[1, 5]` with `C(5) = 7`, `C'(5) = 1`, and `C(10) = 37`. -/
noncomputable def prop49CounterexampleSalvage (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 0 then 0
    else if t ≤ 1 then -(t ^ 2)
    else if t ≤ 5 then -(1 + 2 * (t - 1) - (1 / 8) * (t - 1) ^ 2)
    else if t ≤ 10 then -(7 + (t - 5) + (t - 5) ^ 2)
    else -(37 + 11 * (t - 10))

private noncomputable def prop49CounterexampleSalvageDeriv (t : ℝ) : ℝ := by
  classical
  exact if t ≤ 0 then 0
    else if t ≤ 1 then -(2 * t)
    else if t ≤ 5 then -(2 - (1 / 4) * (t - 1))
    else if t ≤ 10 then -(1 + 2 * (t - 5))
    else -11

private lemma hasDerivAt_prop49CounterexampleSalvage (t : ℝ) :
    HasDerivAt prop49CounterexampleSalvage (prop49CounterexampleSalvageDeriv t) t := by
  classical
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x := fun x ↦ by
    convert ((hasDerivAt_id' x).pow 2).neg using 1; ring
  have hd2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -(1 + 2 * (y - 1) - (1 / 8) * (y - 1) ^ 2))
      (-(2 - (1 / 4) * (x - 1))) x := fun x ↦ by
    have h1 := ((hasDerivAt_id' x).sub_const (1 : ℝ)).const_mul (2 : ℝ)
    have h2 := (((hasDerivAt_id' x).sub_const (1 : ℝ)).pow 2).const_mul ((1 : ℝ) / 8)
    convert ((h1.const_add (1 : ℝ)).sub h2).neg using 1; ring
  have hd3 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -(7 + (y - 5) + (y - 5) ^ 2))
      (-(1 + 2 * (x - 5))) x := fun x ↦ by
    have h1 := (hasDerivAt_id' x).sub_const (5 : ℝ)
    have h2 := ((hasDerivAt_id' x).sub_const (5 : ℝ)).pow 2
    convert (((h1.const_add (7 : ℝ)).add h2)).neg using 1; ring
  have hd4 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ -(37 + 11 * (y - 10))) (-11) x := fun x ↦ by
    have h1 := ((hasDerivAt_id' x).sub_const (10 : ℝ)).const_mul (11 : ℝ)
    convert (h1.const_add (37 : ℝ)).neg using 1; ring
  have hs4 := hasDerivAt_ite_le_smooth (a := 10) (by norm_num) (by norm_num) hd3 hd4
  have hs3 := hasDerivAt_ite_le_smooth (a := 5) (by norm_num) (by norm_num) hd2 hs4
  have hs2 := hasDerivAt_ite_le_smooth (a := 1) (by norm_num) (by norm_num) hd1 hs3
  have hs1 := hasDerivAt_ite_le_smooth (a := 0) (by norm_num) (by norm_num)
    (fun x ↦ hasDerivAt_const x 0) hs2 t
  convert hs1 using 1 <;> [ext y; skip] <;>
    simp [prop49CounterexampleSalvage, prop49CounterexampleSalvageDeriv]

private lemma prop49CounterexampleSalvage_differentiable :
    Differentiable ℝ prop49CounterexampleSalvage :=
  fun t ↦ (hasDerivAt_prop49CounterexampleSalvage t).differentiableAt

private lemma prop49CounterexampleSalvageDeriv_nonpos (t : ℝ) :
    prop49CounterexampleSalvageDeriv t ≤ 0 := by
  dsimp only [prop49CounterexampleSalvageDeriv]; split_ifs <;> linarith

/-- Standing cost assumptions hold for `c₀ = 15`, `v = prop49CounterexampleSalvage`, `c_f = 0`,
`h = 0`, `k = 0`. -/
theorem prop49Counterexample_costAssumptions :
    CostAssumptions 15 prop49CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) where
  c₀_pos := by norm_num
  salvage_zero_lt := by norm_num [prop49CounterexampleSalvage]
  salvage_antitone := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    prop49CounterexampleSalvage_differentiable.continuous.continuousOn
    prop49CounterexampleSalvage_differentiable.differentiableOn fun t _ ↦ by
      rw [(hasDerivAt_prop49CounterexampleSalvage t).deriv]
      exact prop49CounterexampleSalvageDeriv_nonpos t
  salvage_differentiable := prop49CounterexampleSalvage_differentiable.differentiableOn
  gap_zero := rfl
  gap_monotone _ _ _ _ _ := le_rfl
  rate_nonneg _ _ := le_rfl
  repair_nonneg _ _ := le_rfl
  rate_monotone _ _ _ _ _ := le_rfl
  repair_monotone _ _ _ _ _ := le_rfl

private lemma prop49Counterexample_cycleCost_eq (t : ℝ) :
    cycleCost prop49CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) t =
      -prop49CounterexampleSalvage t := by
  rw [cycleCost_def]; simp

/-- Counterexample showing why `IsAlternatingConvexConcavePartition` separates even (concave)
intervals as open `Set.Ioo`: if an interior even interval includes its inflection endpoint `5`
(here `part 1 = Set.Ioc 1 5`), the unique optimal policy (`N = 1`, `T₀ = T₁ = 5`) places two
distinct cycles in `part 1`, violating Proposition 4.9(i). -/
theorem prop49_closedEven_counterexample :
    let C := cycleCost prop49CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    let part : Fin 3 → Set ℝ := ![Set.Icc 0 1, Set.Ioc 1 5, Set.Ioc 5 10]
    (⋃ l, part l) = Set.Icc 0 10 ∧ Pairwise (Disjoint on part) ∧
    ConvexOn ℝ (part 0) C ∧ ConcaveOn ℝ (part 1) C ∧ ConvexOn ℝ (part 2) C ∧
    IsOptimalBase C 15 (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 10) 1) ∧
    (∀ pi : UpgradePolicy 10, IsOptimalBase C 15 pi →
      ∃ i j : Fin (pi.N + 1), i ≠ j ∧ pi.T i ∈ part 1 ∧ pi.T j ∈ part 1) := by
  dsimp only
  set C := cycleCost prop49CounterexampleSalvage (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  let part : Fin 3 → Set ℝ := ![Set.Icc 0 1, Set.Ioc 1 5, Set.Ioc 5 10]
  have hC_deriv : ∀ t : ℝ, HasDerivAt C (-prop49CounterexampleSalvageDeriv t) t := fun t ↦ by
    have hCeq : C = fun u ↦ -prop49CounterexampleSalvage u :=
      funext prop49Counterexample_cycleCost_eq
    rw [hCeq]
    exact (hasDerivAt_prop49CounterexampleSalvage t).neg
  have hC_diff : Differentiable ℝ C := fun t ↦ (hC_deriv t).differentiableAt
  have hconv0 : ConvexOn ℝ (Set.Icc 0 1) C := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hC_diff.continuous.continuousOn
      hC_diff.differentiableOn fun a ha b hb hab ↦ ?_
    rw [interior_Icc] at ha hb
    rw [(hC_deriv a).deriv, (hC_deriv b).deriv]
    dsimp only [prop49CounterexampleSalvageDeriv]
    simp only [show ¬ a ≤ 0 by linarith [ha.1], ha.2.le,
      show ¬ b ≤ 0 by linarith [hb.1], hb.2.le, ↓reduceIte]
    linarith
  have hconc1 : ConcaveOn ℝ (Set.Ioc 1 5) C := by
    have hconc_Icc : ConcaveOn ℝ (Set.Icc 1 5) C := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Icc 1 5) hC_diff.continuous.continuousOn
        hC_diff.differentiableOn fun a ha b hb hab ↦ ?_
      rw [interior_Icc] at ha hb
      rw [(hC_deriv a).deriv, (hC_deriv b).deriv]
      dsimp only [prop49CounterexampleSalvageDeriv]
      simp only [show ¬ a ≤ 0 by linarith [ha.1], show ¬ a ≤ 1 by linarith [ha.1], ha.2.le,
        show ¬ b ≤ 0 by linarith [hb.1], show ¬ b ≤ 1 by linarith [hb.1], hb.2.le, ↓reduceIte]
      linarith
    exact hconc_Icc.subset Set.Ioc_subset_Icc_self (convex_Ioc 1 5)
  have hconv2 : ConvexOn ℝ (Set.Ioc 5 10) C := by
    have hconv_Icc : ConvexOn ℝ (Set.Icc 5 10) C := by
      refine MonotoneOn.convexOn_of_deriv (convex_Icc 5 10) hC_diff.continuous.continuousOn
        hC_diff.differentiableOn fun a ha b hb hab ↦ ?_
      rw [interior_Icc] at ha hb
      rw [(hC_deriv a).deriv, (hC_deriv b).deriv]
      dsimp only [prop49CounterexampleSalvageDeriv]
      simp only [show ¬ a ≤ 0 by linarith [ha.1], show ¬ a ≤ 1 by linarith [ha.1],
        show ¬ a ≤ 5 by linarith [ha.1], ha.2.le,
        show ¬ b ≤ 0 by linarith [hb.1], show ¬ b ≤ 1 by linarith [hb.1],
        show ¬ b ≤ 5 by linarith [hb.1], hb.2.le, ↓reduceIte]
      linarith
    exact hconv_Icc.subset Set.Ioc_subset_Icc_self (convex_Ioc 5 10)
  have hC_nonneg : ∀ t ≥ 0, 0 ≤ C t := fun t ht ↦ by
    have h := neg_salvage_zero_le_cycleCost prop49Counterexample_costAssumptions ht
    have hv0 : prop49CounterexampleSalvage 0 = 0 := by norm_num [prop49CounterexampleSalvage]
    dsimp only [C] at h ⊢; linarith
  have hC5 : C 5 = 7 := by
    dsimp only [C]; rw [prop49Counterexample_cycleCost_eq]; norm_num [prop49CounterexampleSalvage]
  have hC10 : C 10 = 37 := by
    dsimp only [C]; rw [prop49Counterexample_cycleCost_eq]; norm_num [prop49CounterexampleSalvage]
  have hpair_ge : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 10 → 14 ≤ C a + C b ∧
      (C a + C b = 14 → a = 5 ∧ b = 5) := by
    suffices hord : ∀ a b : ℝ, 0 ≤ a → 5 ≤ b → a + b = 10 → 14 ≤ C a + C b ∧
        (C a + C b = 14 → a = 5 ∧ b = 5) by
      intro a b ha hb hab
      rcases le_or_gt 5 b with hb5 | hb5
      · exact hord a b ha hb5 hab
      · have ha5 : 5 ≤ a := by linarith
        have h := hord b a hb ha5 (by linarith)
        exact ⟨by linarith [h.1], fun heq ↦ (h.2 (by linarith)).symm⟩
    intro a b ha hb5 hab
    have hb10 : b ≤ 10 := by linarith
    have hCb : C b = 7 + (b - 5) + (b - 5) ^ 2 := by
      dsimp only [C]; rw [prop49Counterexample_cycleCost_eq]
      dsimp only [prop49CounterexampleSalvage]
      by_cases hb5_eq : b = 5
      · subst hb5_eq; norm_num
      · simp only [show ¬ b ≤ 0 by linarith, show ¬ b ≤ 1 by linarith,
          show ¬ b ≤ 5 by exact fun h ↦ hb5_eq (le_antisymm h hb5), hb10, ↓reduceIte]
        ring
    by_cases ha1 : a ≤ 1
    · have ha0 := hC_nonneg a ha
      have hb9 : 9 ≤ b := by linarith
      have hCb_gt : 27 ≤ C b := by rw [hCb]; nlinarith
      exact ⟨by linarith, fun heq ↦ by exfalso; linarith⟩
    · have ha5 : a ≤ 5 := by linarith
      have hCa : C a = 1 + 2 * (a - 1) - (1 / 8) * (a - 1) ^ 2 := by
        dsimp only [C]; rw [prop49Counterexample_cycleCost_eq]
        dsimp only [prop49CounterexampleSalvage]
        simp only [show ¬ a ≤ 0 by linarith, ha1, ha5, ↓reduceIte]; ring
      have hdiff : C a + C b - 14 = (7 / 8) * (5 - a) ^ 2 := by
        rw [hCa, hCb, show b - 5 = 5 - a by linarith]; ring
      have hsq : 0 ≤ (7 / 8 : ℝ) * (5 - a) ^ 2 := by positivity
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have h5a : (5 - a) ^ 2 = 0 := by nlinarith
      have ha_eq : a = 5 := by nlinarith
      exact ⟨ha_eq, by linarith⟩
  have heq_opt : ∀ pi : UpgradePolicy 10, IsOptimalBase C 15 pi ↔
      pi = UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 10) 1 := by
    have hbase1 :
        baseCost C 15 (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 10) 1) = 29 := by
      rw [baseCost_equidistant, equidistantBaseCost_def]
      have hdiv : (10 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 5 := by norm_num
      rw [hdiv, hC5]; norm_num
    have hisopt1 : IsOptimalBase C 15
        (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 10) 1) := by
      rintro ⟨_ | _ | n, T, hnonneg, hsum⟩
      · rw [hbase1, UpgradePolicy.eq_noUpgrade_of_N_eq_zero (pi := ⟨0, T, hnonneg, hsum⟩) rfl
          (by norm_num), baseCost_noUpgrade, hC10]
        norm_num
      · rw [hbase1, baseCost_def]
        change (29 : ℝ) ≤ ((1 : ℕ) : ℝ) * 15 + ∑ i : Fin 2, C (T i)
        rw [Fin.sum_univ_two] at hsum ⊢
        have hp := (hpair_ge (T 0) (T 1) (hnonneg 0) (hnonneg 1) hsum).1
        push_cast; linarith
      · rw [hbase1, baseCost_def]
        have hsum_nn : 0 ≤ ∑ i : Fin (n + 2 + 1), C (T i) :=
          Finset.sum_nonneg fun i _ ↦ hC_nonneg (T i) (hnonneg i)
        have hN2 : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
        linarith
    refine fun pi ↦ ⟨fun hopt ↦ ?_, fun hpi ↦ hpi ▸ hisopt1⟩
    have hcost_eq : baseCost C 15 pi = 29 :=
      le_antisymm (hbase1 ▸ hopt _) (hbase1 ▸ hisopt1 pi)
    rcases pi with ⟨N, T, hnonneg, hsum⟩
    rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
    · have hN0' : N = 0 := by omega
      subst hN0'
      rw [UpgradePolicy.eq_noUpgrade_of_N_eq_zero (pi := ⟨0, T, hnonneg, hsum⟩) rfl (by norm_num),
        baseCost_noUpgrade, hC10] at hcost_eq
      norm_num at hcost_eq
    · rw [baseCost_def] at hcost_eq
      change ((1 : ℕ) : ℝ) * 15 + ∑ i : Fin 2, C (T i) = 29 at hcost_eq
      rw [Fin.sum_univ_two] at hsum hcost_eq
      have h14 : C (T 0) + C (T 1) = 14 := by push_cast at hcost_eq; linarith
      obtain ⟨hT0, hT1⟩ := (hpair_ge (T 0) (T 1) (hnonneg 0) (hnonneg 1) hsum).2 h14
      refine UpgradePolicy.ext rfl (heq_of_eq (funext fun i ↦ ?_))
      change T i =
        (UpgradePolicy.equidistant (by norm_num : (0 : ℝ) ≤ 10) 1).T (Fin.cast (by simp) i)
      rw [UpgradePolicy.equidistant_T]
      have h5 : (10 : ℝ) / (((1 : ℕ) : ℝ) + 1) = 5 := by norm_num
      rw [h5]; fin_cases i <;> [exact hT0; exact hT1]
    · rw [baseCost_def] at hcost_eq
      have hsum_nn : 0 ≤ ∑ i : Fin (N + 1), C (T i) :=
        Finset.sum_nonneg fun i _ ↦ hC_nonneg (T i) (hnonneg i)
      have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      exfalso; linarith
  refine ⟨?_, ?_, hconv0, hconc1, hconv2, (heq_opt _).mpr rfl, fun pi hopt ↦ ?_⟩
  · ext y
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, Set.mem_Icc, Set.mem_Ioc]
    refine ⟨?_, fun ⟨hy0, hy10⟩ ↦
      if hy1 : y ≤ 1 then Or.inl ⟨hy0, hy1⟩
      else if hy5 : y ≤ 5 then Or.inr (Or.inl ⟨not_le.mp hy1, hy5⟩)
      else Or.inr (Or.inr ⟨not_le.mp hy5, hy10⟩)⟩
    rintro (⟨hy0, hy1⟩ | ⟨hy1, hy5⟩ | ⟨hy5, hy10⟩) <;> constructor <;> linarith
  · intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
    fin_cases i <;> fin_cases j <;> simp at hij hyi hyj <;> linarith
  · rcases (heq_opt pi).mp hopt with rfl
    refine ⟨0, 1, by decide, ?_, ?_⟩ <;>
      simp [UpgradePolicy.equidistant_T] <;> norm_num

end Papers.arxiv_2202_12128

end
