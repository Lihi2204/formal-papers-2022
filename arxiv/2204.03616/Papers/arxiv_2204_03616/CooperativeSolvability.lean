module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotong Guo, Ao Qu, Hongmou Zhang, Peyman
   Noursalehi, Jinhua Zhao, "Dissolving the Segmentation of a Shared Mobility Market: A
   Framework and Four Market Structure Designs", arXiv:2204.03616 (arXiv:2204.03616v2),
   https://arxiv.org/abs/2204.03616v2, DOI: https://doi.org/10.1016/j.trc.2023.104397. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03616.CooperativeMarket

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two-Platform Cooperative Solvability and Three-Platform Core Witnesses

This module establishes two-platform supermodularity, core nonemptiness, Shapley core inclusion,
and Equal Profit Method (EPM) and Contribution-Based Allocation (CBA) attainment for cooperative
shared mobility markets, instantiated on New York City pricing parameters alongside concrete
three-platform capacity-4 RTV witnesses with empty and asymmetric nonempty cores under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2204_03616.isSupermodularGame_allianceProfitGame_of_card_le_two`,
  `Papers.arxiv_2204_03616.nonempty_coreSet_allianceProfitGame_of_card_le_two`,
  `Papers.arxiv_2204_03616.allianceShapleyAllocation_mem_coreSet_of_card_le_two`,
  `Papers.arxiv_2204_03616.exists_twoPlatform_epm_and_cba_optimal`,
  `Papers.arxiv_2204_03616.twoPlatform_nyc_cooperative_allocations`.
* `Papers.arxiv_2204_03616.threePlatformPairTripSet`,
  `Papers.arxiv_2204_03616.threePlatformPairFeasTV`,
  `Papers.arxiv_2204_03616.threePlatform_empty_core_rtv_witness`.
* `Papers.arxiv_2204_03616.threePlatformFullTripSet`,
  `Papers.arxiv_2204_03616.threePlatformFullFeasTV`,
  `Papers.arxiv_2204_03616.threePlatformAsymReqDist`,
  `Papers.arxiv_2204_03616.threePlatformAsymVMT`,
  `Papers.arxiv_2204_03616.threePlatformAsymGrandAssignment`,
  `Papers.arxiv_2204_03616.threePlatform_asymmetric_nonempty_core_rtv_witness`.

## Source correspondence

`main.tex` and `appendix.tex`
(Guo, Qu, Zhang, Noursalehi, and Zhao, `arXiv:2204.03616v2`):
- Section 3.6, Sections 4.1.1--4.1.2, and
  Appendix A:
  `Papers.arxiv_2204_03616.isSupermodularGame_allianceProfitGame_of_card_le_two`,
  `Papers.arxiv_2204_03616.nonempty_coreSet_allianceProfitGame_of_card_le_two`,
  `Papers.arxiv_2204_03616.allianceShapleyAllocation_mem_coreSet_of_card_le_two`,
  `Papers.arxiv_2204_03616.exists_twoPlatform_epm_and_cba_optimal`.
- Section 5.1.3, Section 5.2.2, and Appendix A:
  `Papers.arxiv_2204_03616.twoPlatform_nyc_cooperative_allocations`,
  `Papers.arxiv_2204_03616.threePlatform_empty_core_rtv_witness`,
  `Papers.arxiv_2204_03616.threePlatform_asymmetric_nonempty_core_rtv_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_03616

open CooperativeGame

/-! ### 1. Two-platform cooperative core solvability and NYC instantiation -/

section TwoPlatformSolvability
variable {Req Veh Plat : Type*} [Fintype Req] [Fintype Veh] [Fintype Plat]

/-- Every shared mobility coalition profit game over at most two platforms is supermodular. -/
theorem isSupermodularGame_allianceProfitGame_of_card_le_two [DecidableEq Plat]
    (hcard : Fintype.card Plat ≤ 2) (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (reqPlat : Req → Plat) (vehPlat : Veh → Plat) (tripProfit : Finset Req → Veh → ℝ) :
    IsSupermodularGame (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) :=
  isSupermodularGame_of_card_le_two hcard
    (isGrounded_allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)
    (isSuperadditive_allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)
/-- Two-platform cooperative core theorem: for every shared mobility market with
`Fintype.card Plat ≤ 2`, Gillies' core of `allianceProfitGame` is nonempty. -/
theorem nonempty_coreSet_allianceProfitGame_of_card_le_two (hcard : Fintype.card Plat ≤ 2)
    (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (reqPlat : Req → Plat) (vehPlat : Veh → Plat) (tripProfit : Finset Req → Veh → ℝ) :
    (coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)).Nonempty := by
  classical
  exact nonempty_coreSet_of_card_le_two hcard
    (isGrounded_allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)
    (isSuperadditive_allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)
/-- Over at most two platforms, `allianceShapleyAllocation` belongs to Gillies' core
`coreSet (allianceProfitGame ...)`. -/
theorem allianceShapleyAllocation_mem_coreSet_of_card_le_two [DecidableEq Plat]
    (hcard : Fintype.card Plat ≤ 2) (TSet : Set (Finset Req)) (feasTV : Finset Req → Veh → Prop)
    (reqPlat : Req → Plat) (vehPlat : Veh → Plat) (tripProfit : Finset Req → Veh → ℝ) :
    allianceShapleyAllocation TSet feasTV reqPlat vehPlat tripProfit ∈
      coreSet (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) := by
  rw [allianceShapleyAllocation_eq]
  exact shapleyValue_mem_coreSet_of_isSupermodularGame
    (isGrounded_allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit)
    (isSupermodularGame_allianceProfitGame_of_card_le_two hcard
      TSet feasTV reqPlat vehPlat tripProfit)
/-- Over a nonempty platform set with `Fintype.card Plat ≤ 2`, when contribution weights are
strictly positive (`∀ i, 0 < w i`) and standalone platform profits are strictly positive
(`∀ i, 0 < v {i}`), both the EPM and CBA linear programs admit optimal core allocations. -/
theorem exists_twoPlatform_epm_and_cba_optimal [Nonempty Plat] (hcard : Fintype.card Plat ≤ 2)
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {reqPlat : Req → Plat} {vehPlat : Veh → Plat} {tripProfit : Finset Req → Veh → ℝ}
    {w : Plat → ℝ} (hw : ∀ i : Plat, 0 < w i)
    (hv : ∀ i : Plat, 0 < allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit {i}) :
    (∃ α x, IsEPMOptimal (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) α x) ∧
      (∃ β x, IsCBAOptimal (allianceProfitGame TSet feasTV reqPlat vehPlat tripProfit) w β x) := by
  have hne := nonempty_coreSet_allianceProfitGame_of_card_le_two hcard
    TSet feasTV reqPlat vehPlat tripProfit
  exact ⟨exists_alliance_epm_optimal hv hne, exists_alliance_cba_optimal hw hne⟩
end TwoPlatformSolvability

section NYCMarketHelpers
private lemma nyc_dedicatedFare_two_eq :
    nycSimulationPricing.dedicatedFare 2 (constSpeedTime (1 / 2) 2) = 8 := by
  rw [PlatformPricing.dedicatedFare_def, constSpeedTime_def]
  simp only [nycSimulationPricing_dedicatedMinFare, nycSimulationPricing_dedicatedBase,
    nycSimulationPricing_dedicatedDistRate, nycSimulationPricing_dedicatedTimeRate]; norm_num
private lemma nyc_sharedFare_two_eq :
    nycSimulationPricing.sharedFare 2 (constSpeedTime (1 / 2) 2) = 784 / 100 := by
  rw [PlatformPricing.sharedFare_def, constSpeedTime_def]
  simp only [nycSimulationPricing_sharedMinFare, nycSimulationPricing_sharedBase,
    nycSimulationPricing_sharedDistRate, nycSimulationPricing_sharedTimeRate]; norm_num
private lemma nyc_dedicatedFare_six_eq :
    nycSimulationPricing.dedicatedFare 6 (constSpeedTime (1 / 2) 6) = 1725 / 100 := by
  rw [PlatformPricing.dedicatedFare_def, constSpeedTime_def]
  simp only [nycSimulationPricing_dedicatedMinFare, nycSimulationPricing_dedicatedBase,
    nycSimulationPricing_dedicatedDistRate, nycSimulationPricing_dedicatedTimeRate]; norm_num
private lemma nyc_sharedFare_six_eq :
    nycSimulationPricing.sharedFare 6 (constSpeedTime (1 / 2) 6) = 920 / 100 := by
  rw [PlatformPricing.sharedFare_def, constSpeedTime_def]
  simp only [nycSimulationPricing_sharedMinFare, nycSimulationPricing_sharedBase,
    nycSimulationPricing_sharedDistRate, nycSimulationPricing_sharedTimeRate]; norm_num
private lemma nyc_driverPayout_three_eq :
    nycSimulationPricing.driverPayout 3 (constSpeedTime (1 / 2) 3) = 7299 / 1000 := by
  rw [driverPayout_constSpeed]
  simp only [nycSimulationPricing_driverDistRate, nycSimulationPricing_driverTimeRate]; norm_num
private lemma nyc_driverPayout_six_eq :
    nycSimulationPricing.driverPayout 6 (constSpeedTime (1 / 2) 6) = 14598 / 1000 := by
  rw [driverPayout_constSpeed]
  simp only [nycSimulationPricing_driverDistRate, nycSimulationPricing_driverTimeRate]; norm_num
private lemma platformAllianceCost_id_eq {n : ℕ} (vmt : Finset (Fin n) → Fin n → ℝ)
    (m : Finset (Finset (Fin n) × Fin n)) (i : Fin n) :
    platformAllianceCost nycSimulationPricing id vmt (1 / 2) m i =
      ∑ p ∈ m.filter (fun tv ↦ tv.2 = i),
        nycSimulationPricing.driverPayout (vmt p.1 p.2) (constSpeedTime (1 / 2) (vmt p.1 p.2)) := by
  have hslice : platformAssignmentSlice (id : Fin n → Fin n) i m =
      m.filter (fun tv ↦ tv.2 = i) := by ext tv; simp
  rw [platformAllianceCost_def, hslice]
private lemma platformTripCustomerRevenue_id_of_gt_one {n : ℕ} (d : Fin n → ℝ)
    (T : Finset (Fin n)) (hT : ¬ T.card ≤ 1) (i : Fin n) :
    platformTripCustomerRevenue nycSimulationPricing id d (1 / 2) T i =
      if i ∈ T then nycSimulationPricing.sharedFare (d i) (constSpeedTime (1 / 2) (d i))
      else 0 := by
  rw [platformTripCustomerRevenue_def]; simp only [hT, ↓reduceIte, id_eq]
  split_ifs with hi
  · have hf : T.filter (fun r ↦ r = i) = {i} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨And.right, fun h ↦ ⟨h ▸ hi, h⟩⟩
    rw [hf, Finset.sum_singleton]
  · have hf : T.filter (fun r ↦ r = i) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hr rfl; exact hi hr
    rw [hf, Finset.sum_empty]
private lemma platformTripCustomerRevenue_id_singleton {n : ℕ} (d : Fin n → ℝ) (a i : Fin n) :
    platformTripCustomerRevenue nycSimulationPricing id d (1 / 2) {a} i =
      if a = i then nycSimulationPricing.dedicatedFare (d a) (constSpeedTime (1 / 2) (d a))
      else 0 := by
  rw [platformTripCustomerRevenue_def]
  simp only [Finset.card_singleton, le_rfl, ↓reduceIte, id_eq, Finset.filter_singleton]
  split_ifs with h
  · subst h; rw [Finset.sum_singleton]
  · rw [Finset.sum_empty]
private lemma sum_biUnion_fst_le_of_isFeasibleAssignment {Req Veh : Type*}
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Veh → Prop}
    {vehPlat : Veh → Req} {S : Finset Req} {m : Finset (Finset Req × Veh)}
    (hm : IsFeasibleAssignment (alliancePoolSubgraph TSet feasTV id vehPlat (S : Set Req)) m)
    {x : Req → ℝ} (hx_nonneg : ∀ r : Req, 0 ≤ x r) :
    ∑ p ∈ m, ∑ r ∈ p.1, x r ≤ ∑ r ∈ S, x r := by
  classical
  have hdisj : (m : Set (Finset Req × Veh)).PairwiseDisjoint Prod.fst := fun p₁ hp₁ p₂ hp₂ hne ↦
    Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne (hm.eq_of_mem_req hp₁ hp₂ hr₁ hr₂)
  have hsub : m.biUnion Prod.fst ⊆ S := fun r hr ↦ by
    obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hr
    exact (alliancePoolSubgraph_adj_trip_veh.mp (hm.adj_trip_veh hp)).2.2.1 r hrp
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hx_nonneg r
private lemma singleton_feasible_alliancePool {Req : Type*}
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Req → Prop}
    {S : Finset Req} {T : Finset Req} {v : Req}
    (hT : T ∈ TSet) (hf : feasTV T v) (hTS : T ⊆ S) (hvS : v ∈ S) :
    IsFeasibleAssignment (alliancePoolSubgraph TSet feasTV id id (S : Set Req)) {(T, v)} := by
  rw [isFeasibleAssignment_def]
  refine ⟨fun p hp ↦ ?_, fun p hp r hr ↦ ?_, fun p₁ hp₁ p₂ hp₂ _ ↦ ?_,
    fun p₁ hp₁ p₂ hp₂ _ _ _ ↦ ?_⟩
  · rw [Finset.mem_singleton] at hp; subst hp
    exact alliancePoolSubgraph_adj_trip_veh.mpr ⟨hT, hf, fun r hr ↦ hTS hr, hvS⟩
  · rw [Finset.mem_singleton] at hp; subst hp
    exact alliancePoolSubgraph_adj_req_trip.mpr ⟨hT, hr, fun r' hr' ↦ hTS hr'⟩
  · rw [Finset.mem_singleton] at hp₁ hp₂; exact hp₁.trans hp₂.symm
  · rw [Finset.mem_singleton] at hp₁ hp₂; exact hp₁.trans hp₂.symm
private lemma singleton_allianceProfitGame_eq {Req : Type*} [Fintype Req]
    {TSet : Set (Finset Req)} {feasTV : Finset Req → Req → Prop}
    {prof : Finset Req → Req → ℝ} {i : Req} {val : ℝ}
    (hT_ne : ∀ T ∈ TSet, T.Nonempty) (hiT : ({i} : Finset Req) ∈ TSet) (hif : feasTV {i} i)
    (hval : ∀ u : Req, prof {i} u = val) (hnonneg : 0 ≤ val) :
    allianceProfitGame TSet feasTV id id prof {i} = val := by
  rw [allianceProfitGame_def]
  apply le_antisymm
  · rw [maxAssignmentProfit_le_iff]; intro m hm
    have hle : ∀ p ∈ m, prof p.1 p.2 ≤ ∑ _r ∈ p.1, val := fun p hp ↦ by
      have hadj := alliancePoolSubgraph_adj_trip_veh.mp (hm.adj_trip_veh hp)
      obtain ⟨r₀, hr₀⟩ := hT_ne p.1 hadj.1
      have hsub : p.1 ⊆ {i} := fun r hr ↦ by simpa using hadj.2.2.1 r hr
      have hp1 : p.1 = {i} := Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr ((Finset.mem_singleton.mp (hsub hr₀)) ▸ hr₀))
      rw [hp1, hval p.2, Finset.sum_singleton]
    rw [assignmentProfit_def]
    exact (Finset.sum_le_sum hle).trans
      ((sum_biUnion_fst_le_of_isFeasibleAssignment hm (fun _ ↦ hnonneg)).trans (by simp))
  · have hfeas := singleton_feasible_alliancePool hiT hif Finset.Subset.rfl
      (Finset.mem_singleton_self i)
    have hsing : assignmentProfit prof {({i}, i)} = val := by rw [assignmentProfit_singleton, hval]
    rw [← hsing]; exact le_maxAssignmentProfit_of_isFeasibleAssignment hfeas prof
end NYCMarketHelpers

section TwoPlatformNYCInstantiation
private lemma twoPlatformContribWeight_pos_and_sum :
    let vmt : Finset (Fin 2) → Fin 2 → ℝ := fun T _ ↦ if T.Nonempty then 3 else 0
    let w := allianceContribWeight nycSimulationPricing id id (fun _ : Fin 2 ↦ 2) vmt (1 / 2)
      {(Finset.univ, 0)}
    (∀ i : Fin 2, 0 < w i) ∧ ∑ i : Fin 2, w i = 1 := by
  intro vmt w
  let m : Finset (Finset (Fin 2) × Fin 2) := {(Finset.univ, 0)}
  let c := platformAllianceCost nycSimulationPricing id vmt (1 / 2) m
  let R := platformAllianceRevenue nycSimulationPricing id (fun _ : Fin 2 ↦ 2) (1 / 2) m
  have hc_vals : ∀ i : Fin 2, c i = if i = 0 then 7299 / 1000 else 0 := fun i ↦ by
    dsimp only [c]; rw [platformAllianceCost_id_eq]
    fin_cases i <;> dsimp
    · have hf : m.filter (fun tv ↦ tv.2 = 0) = {(Finset.univ, 0)} := by decide
      rw [hf, Finset.sum_singleton]
      simp only [vmt, Finset.univ_nonempty, ↓reduceIte, nyc_driverPayout_three_eq]
    · have hf : m.filter (fun tv ↦ tv.2 = 1) = ∅ := by decide
      simp [hf]
  have hR_vals : ∀ i : Fin 2, R i = 784 / 100 := fun i ↦ by
    dsimp only [R, m]
    rw [platformAllianceRevenue_def, Finset.sum_singleton,
      platformTripCustomerRevenue_id_of_gt_one (fun _ : Fin 2 ↦ 2) Finset.univ (by decide),
      nyc_sharedFare_two_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  have hnet_pos : 0 < assignmentNetProfit nycSimulationPricing (fun _ : Fin 2 ↦ 2) vmt
      (1 / 2) m := by
    have hgt1 : 1 < (Finset.univ : Finset (Fin 2)).card := by decide
    have hnet : assignmentNetProfit nycSimulationPricing (fun _ : Fin 2 ↦ 2) vmt (1 / 2) m =
        8381 / 1000 := by
      rw [assignmentNetProfit_def]; dsimp only [m]
      rw [assignmentProfit_singleton, PlatformPricing.tripNetProfit_def,
        PlatformPricing.tripCustomerRevenue_of_one_lt_card _ _ _ hgt1, nyc_sharedFare_two_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [vmt, Finset.univ_nonempty, ↓reduceIte, nyc_driverPayout_three_eq]; norm_num
    linarith
  have htot_c_pos : 0 < ∑ k : Fin 2, c k := by
    rw [Fin.sum_univ_two, hc_vals 0, hc_vals 1]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; norm_num
  have htot_R_pos : 0 < ∑ k : Fin 2, R k := by rw [Fin.sum_univ_two, hR_vals 0, hR_vals 1]; norm_num
  refine ⟨fun i ↦ allianceContribWeight_pos hnet_pos htot_c_pos htot_R_pos ?_ ?_ ?_,
    sum_allianceContribWeight_eq_one hnet_pos.ne' htot_c_pos.ne' htot_R_pos.ne'⟩
  · change 0 ≤ c i; rw [hc_vals i]; split_ifs <;> norm_num
  · change 0 ≤ R i; rw [hR_vals i]; norm_num
  · change 0 < c i + R i; rw [hc_vals i, hR_vals i]; split_ifs <;> norm_num

/-- Explicit instantiation of two-platform cooperative solvability on the capacity-4
`twoPlatformTripSet` / `twoPlatformFeasTV` RTV market under `nycSimulationPricing` (2-mile trips,
3-mile operating VMT, speed `1 / 2` mile/minute) and the Dai--Chen contribution weights `w` of the
grand-alliance pooled assignment `{(Finset.univ, 0)}`: standalone platform profits are strictly
positive (`v {i} = 701 / 1000`), grand-alliance surplus strictly exceeds the segmented market
(`∑ i, v {i} < v Finset.univ`), the Shapley allocation belongs to the core, `w` is strictly
positive and sums to `1`, and both EPM and CBA admit optimal core allocations. -/
theorem twoPlatform_nyc_cooperative_allocations :
    let vmt : Finset (Fin 2) → Fin 2 → ℝ := fun T _ ↦ if T.Nonempty then 3 else 0
    let prof := nycSimulationPricing.tripNetProfit (fun _ : Fin 2 ↦ 2) vmt (1 / 2)
    let v := allianceNetProfitGame nycSimulationPricing
      twoPlatformTripSet twoPlatformFeasTV id id (fun _ ↦ 2) vmt (1 / 2)
    let w := allianceContribWeight nycSimulationPricing id id (fun _ : Fin 2 ↦ 2) vmt (1 / 2)
      {(Finset.univ, 0)}
    (∀ i : Fin 2, 0 < v {i}) ∧ (∑ i : Fin 2, v {i} < v Finset.univ) ∧
    (allianceShapleyAllocation twoPlatformTripSet twoPlatformFeasTV id id prof ∈ coreSet v) ∧
    (∀ i : Fin 2, 0 < w i) ∧ ∑ i : Fin 2, w i = 1 ∧
    (∃ α x, IsEPMOptimal v α x) ∧ (∃ β x, IsCBAOptimal v w β x) := by
  intro vmt prof v w
  have hv_eq : v = allianceProfitGame twoPlatformTripSet twoPlatformFeasTV id id prof :=
    allianceNetProfitGame_eq _ _ _ _ _ _ _ _
  have hsing_eq : ∀ i : Fin 2, v {i} = 701 / 1000 := fun i ↦ by
    rw [hv_eq]
    refine singleton_allianceProfitGame_eq (fun _ h ↦ mem_twoPlatformTripSet_iff.mp h)
      (by simp) (by simp) (fun _ ↦ ?_) (by norm_num)
    dsimp only [prof, vmt]
    rw [PlatformPricing.tripNetProfit_def, PlatformPricing.tripCustomerRevenue_singleton,
      nyc_dedicatedFare_two_eq]
    simp only [Finset.singleton_nonempty, ↓reduceIte, nyc_driverPayout_three_eq]; norm_num
  have hv_pos : ∀ i : Fin 2, 0 < v {i} := fun i ↦ by linarith [hsing_eq i]
  have hv_pos' : ∀ i : Fin 2,
      0 < allianceProfitGame twoPlatformTripSet twoPlatformFeasTV id id prof {i} := by
    simpa only [← hv_eq] using hv_pos
  have huniv_lb : 8381 / 1000 ≤ v Finset.univ := by
    have hfeas := singleton_feasible_alliancePool
      (mem_twoPlatformTripSet_iff.mpr Finset.univ_nonempty)
      (twoPlatformFeasTV_iff.mpr Finset.univ_nonempty) Finset.Subset.rfl (Finset.mem_univ 0)
    have hcard : 1 < (Finset.univ : Finset (Fin 2)).card := by decide
    have hval : assignmentProfit prof {(Finset.univ, 0)} = 8381 / 1000 := by
      rw [assignmentProfit_singleton]; dsimp only [prof, vmt]
      rw [PlatformPricing.tripNetProfit_def,
        PlatformPricing.tripCustomerRevenue_of_one_lt_card _ _ _ hcard, nyc_sharedFare_two_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [Finset.univ_nonempty, ↓reduceIte, nyc_driverPayout_three_eq]; norm_num
    rw [hv_eq, ← hval, allianceProfitGame_def]
    exact le_maxAssignmentProfit_of_isFeasibleAssignment hfeas prof
  obtain ⟨hw_pos, hw_sum⟩ := twoPlatformContribWeight_pos_and_sum
  have hcard2 : Fintype.card (Fin 2) ≤ 2 := by decide
  obtain ⟨hepm, hcba⟩ := exists_twoPlatform_epm_and_cba_optimal hcard2 hw_pos hv_pos'
  refine ⟨hv_pos, ?_, ?_, hw_pos, hw_sum, hv_eq ▸ hepm, hv_eq ▸ hcba⟩
  · rw [Fin.sum_univ_two, hsing_eq 0, hsing_eq 1]; linarith
  · rw [hv_eq]; exact allianceShapleyAllocation_mem_coreSet_of_card_le_two hcard2 _ _ _ _ _
end TwoPlatformNYCInstantiation

/-! ### 2. Concrete 3-platform capacity-4 RTV empty-core witness -/

section ThreePlatformEmptyCore
/-- Candidate trip set on three requests (`Fin 3`) in which solo and 2-rider pooled trips satisfy
detour feasibility while 3-rider trips exceed the `χ = 1.25` detour bound. -/
def threePlatformPairTripSet : Set (Finset (Fin 3)) := {T | T.Nonempty ∧ T.card ≤ 2}
theorem threePlatformPairTripSet_def :
    threePlatformPairTripSet = {T : Finset (Fin 3) | T.Nonempty ∧ T.card ≤ 2} := by
  unfold threePlatformPairTripSet; rfl
@[simp, grind =] theorem mem_threePlatformPairTripSet_iff {T : Finset (Fin 3)} :
    T ∈ threePlatformPairTripSet ↔ T.Nonempty ∧ T.card ≤ 2 := by
  rw [threePlatformPairTripSet_def]; rfl
/-- Every candidate trip in `threePlatformPairTripSet` is capacity-feasible for the standard
4-passenger fleet capacity `defaultVehicleCapacity`. -/
theorem isCapacityFeasibleTrip_of_mem_threePlatformPairTripSet {T : Finset (Fin 3)}
    (hT : T ∈ threePlatformPairTripSet) : IsCapacityFeasibleTrip defaultVehicleCapacity T := by
  rw [isCapacityFeasibleTrip_iff, defaultVehicleCapacity_def]
  exact ⟨(mem_threePlatformPairTripSet_iff.mp hT).1,
    (mem_threePlatformPairTripSet_iff.mp hT).2.trans (by decide)⟩
/-- Trip-vehicle compatibility relation on `Fin 3` allowing any vehicle to serve any
detour-feasible trip in `threePlatformPairTripSet`. -/
def threePlatformPairFeasTV (T : Finset (Fin 3)) (_ : Fin 3) : Prop :=
  T ∈ threePlatformPairTripSet
theorem threePlatformPairFeasTV_def (T : Finset (Fin 3)) (v : Fin 3) :
    threePlatformPairFeasTV T v = (T ∈ threePlatformPairTripSet) := by
  unfold threePlatformPairFeasTV; rfl
@[simp, grind =] theorem threePlatformPairFeasTV_iff {T : Finset (Fin 3)} {v : Fin 3} :
    threePlatformPairFeasTV T v ↔ T.Nonempty ∧ T.card ≤ 2 := by
  rw [threePlatformPairFeasTV_def, mem_threePlatformPairTripSet_iff]
/-- Concrete 3-platform (`Fin 3`), 3-request, 3-vehicle capacity-4 RTV empty-core witness on
`(threePlatformPairTripSet, threePlatformPairFeasTV)` under `nycSimulationPricing` (2-mile
requests, 3-mile trip VMT, speed `1 / 2` mile/minute): every candidate trip is capacity-4 feasible,
standalone platform profits are strictly positive (`0 < v {i}`), Gillies' core `coreSet v` is
empty, neither EPM nor CBA admits a feasible solution, and `allianceShapleyAllocation` remains
well-defined and efficient outside the core. -/
theorem threePlatform_empty_core_rtv_witness :
    let vmt : Finset (Fin 3) → Fin 3 → ℝ := fun T _ ↦ if T.Nonempty then 3 else 0
    let prof := nycSimulationPricing.tripNetProfit (fun _ : Fin 3 ↦ 2) vmt (1 / 2)
    let v := allianceNetProfitGame nycSimulationPricing
      threePlatformPairTripSet threePlatformPairFeasTV id id (fun _ ↦ 2) vmt (1 / 2)
    (∀ T ∈ threePlatformPairTripSet, IsCapacityFeasibleTrip defaultVehicleCapacity T) ∧
    (∀ i : Fin 3, 0 < v {i}) ∧ coreSet v = ∅ ∧
    (¬ ∃ α x, IsEPMFeasible v α x) ∧ (∀ w : Fin 3 → ℝ, ¬ ∃ β x, IsCBAFeasible v w β x) ∧
    IsEfficient v
      (allianceShapleyAllocation threePlatformPairTripSet threePlatformPairFeasTV id id prof) ∧
    allianceShapleyAllocation threePlatformPairTripSet threePlatformPairFeasTV id id prof ∉
      coreSet v := by
  intro vmt prof v
  have hv_eq : v =
      allianceProfitGame threePlatformPairTripSet threePlatformPairFeasTV id id prof :=
    allianceNetProfitGame_eq _ _ _ _ _ _ _ _
  have htrip_val : ∀ (T : Finset (Fin 3)) (u : Fin 3), T ∈ threePlatformPairTripSet →
      prof T u = if T.card = 1 then 701 / 1000 else 8381 / 1000 := fun T u hT ↦ by
    obtain ⟨hne, hle2⟩ := mem_threePlatformPairTripSet_iff.mp hT
    have hpos : 1 ≤ T.card := Finset.one_le_card.mpr hne
    dsimp only [prof, vmt]
    by_cases hc1 : T.card = 1
    · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hc1
      rw [PlatformPricing.tripNetProfit_def, PlatformPricing.tripCustomerRevenue_singleton,
        nyc_dedicatedFare_two_eq]
      simp only [Finset.singleton_nonempty, ↓reduceIte, Finset.card_singleton,
        nyc_driverPayout_three_eq]; norm_num
    · have hc2 : T.card = 2 := by omega
      rw [PlatformPricing.tripNetProfit_def,
        PlatformPricing.tripCustomerRevenue_of_one_lt_card _ _ _ (by omega), nyc_sharedFare_two_eq,
        Finset.sum_const, hc2, nsmul_eq_mul]
      simp only [hne, ↓reduceIte, nyc_driverPayout_three_eq]; norm_num
  have hsing_pos : ∀ i : Fin 3, 0 < v {i} := fun i ↦ by
    rw [hv_eq]
    have hT : ({i} : Finset (Fin 3)) ∈ threePlatformPairTripSet :=
      mem_threePlatformPairTripSet_iff.mpr ⟨Finset.singleton_nonempty i, by simp⟩
    have hf : threePlatformPairFeasTV {i} i :=
      threePlatformPairFeasTV_iff.mpr ⟨Finset.singleton_nonempty i, by simp⟩
    have heq : allianceProfitGame threePlatformPairTripSet threePlatformPairFeasTV id id prof {i} =
        701 / 1000 :=
      singleton_allianceProfitGame_eq (fun _ h ↦ (mem_threePlatformPairTripSet_iff.mp h).1)
        hT hf (fun u ↦ by rw [htrip_val {i} u hT]; simp) (by norm_num)
    linarith
  have hpair_lb : ∀ {i j : Fin 3}, i ≠ j → 8381 / 1000 ≤ v {i, j} := fun {i j} hij ↦ by
    have hcard : ({i, j} : Finset (Fin 3)).card = 2 := Finset.card_pair hij
    have hT : ({i, j} : Finset (Fin 3)) ∈ threePlatformPairTripSet :=
      mem_threePlatformPairTripSet_iff.mpr ⟨⟨i, by simp⟩, hcard.le⟩
    have hf : threePlatformPairFeasTV {i, j} i :=
      threePlatformPairFeasTV_iff.mpr ⟨⟨i, by simp⟩, hcard.le⟩
    have hfeas := singleton_feasible_alliancePool hT hf Finset.Subset.rfl (by simp)
    have hval : assignmentProfit prof {({i, j}, i)} = 8381 / 1000 := by
      rw [assignmentProfit_singleton, htrip_val {i, j} i hT, hcard]; norm_num
    rw [hv_eq, ← hval, allianceProfitGame_def]
    exact le_maxAssignmentProfit_of_isFeasibleAssignment hfeas prof
  have huniv_ub : v Finset.univ ≤ 9082 / 1000 := by
    rw [hv_eq, allianceProfitGame_def, maxAssignmentProfit_le_iff]; intro m hm
    have hmem_m : ∀ p ∈ m, p.1 ∈ threePlatformPairTripSet := fun p hp ↦
      (alliancePoolSubgraph_adj_trip_veh.mp (hm.adj_trip_veh hp)).1
    have hdisj_m : (m : Set (Finset (Fin 3) × Fin 3)).PairwiseDisjoint Prod.fst :=
      fun p₁ hp₁ p₂ hp₂ hne ↦
        Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne (hm.eq_of_mem_req hp₁ hp₂ hr₁ hr₂)
    have hcard_sum : ∑ p ∈ m, p.1.card ≤ 3 := by
      rw [← Finset.card_biUnion hdisj_m]
      exact (m.biUnion Prod.fst).card_le_univ.trans (by decide)
    by_cases hex2 : ∃ p₀ ∈ m, p₀.1.card = 2
    · obtain ⟨p₀, hp₀, hc₀⟩ := hex2
      have hval₀ : prof p₀.1 p₀.2 = 8381 / 1000 := by
        rw [htrip_val p₀.1 p₀.2 (hmem_m p₀ hp₀), hc₀]; norm_num
      have hsum_er_card : ∑ p ∈ m.erase p₀, p.1.card ≤ 1 := by
        have hadd := Finset.add_sum_erase m (fun p ↦ p.1.card) hp₀; omega
      have her_le : ∀ p ∈ m.erase p₀, prof p.1 p.2 ≤ 701 / 1000 * (p.1.card : ℝ) := fun p hp ↦ by
        have hpm := Finset.mem_of_mem_erase hp
        have hle_p : p.1.card ≤ ∑ q ∈ m.erase p₀, q.1.card :=
          Finset.single_le_sum (f := fun q : Finset (Fin 3) × Fin 3 ↦ q.1.card)
            (fun _ _ ↦ Nat.zero_le _) hp
        have hpos_p := Finset.one_le_card.mpr (mem_threePlatformPairTripSet_iff.mp (hmem_m p hpm)).1
        have hc1 : p.1.card = 1 := by omega
        rw [htrip_val p.1 p.2 (hmem_m p hpm), hc1]; norm_num
      have hcast : ((∑ p ∈ m.erase p₀, p.1.card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hsum_er_card
      have h1 := Finset.sum_le_sum her_le
      rw [← Finset.mul_sum, ← Nat.cast_sum] at h1
      rw [assignmentProfit_def, ← Finset.add_sum_erase m _ hp₀, hval₀]; linarith
    · push Not at hex2
      have hall1 : ∀ p ∈ m, prof p.1 p.2 = 701 / 1000 * (p.1.card : ℝ) := fun p hp ↦ by
        obtain ⟨hne, hle2⟩ := mem_threePlatformPairTripSet_iff.mp (hmem_m p hp)
        have hpos : 1 ≤ p.1.card := Finset.one_le_card.mpr hne
        have hne2 := hex2 p hp
        have hc1 : p.1.card = 1 := by omega
        rw [htrip_val p.1 p.2 (hmem_m p hp), hc1]; norm_num
      have hcast : ((∑ p ∈ m, p.1.card : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hcard_sum
      rw [assignmentProfit_def, Finset.sum_congr rfl hall1, ← Finset.mul_sum, ← Nat.cast_sum]
      linarith
  have hempty : coreSet v = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro x hx
    rcases mem_coreSet_iff_forall_finset.mp hx with ⟨heff, hcoal⟩
    rw [Fin.sum_univ_three] at heff
    have h01 := hcoal {0, 1}; have h02 := hcoal {0, 2}; have h12 := hcoal {1, 2}
    rw [Finset.sum_pair (by decide)] at h01 h02 h12
    linarith [hpair_lb (i := 0) (j := 1) (by decide),
      hpair_lb (i := 0) (j := 2) (by decide), hpair_lb (i := 1) (j := 2) (by decide)]
  have hempty' :
      coreSet (allianceProfitGame threePlatformPairTripSet threePlatformPairFeasTV id id prof) =
        ∅ := hv_eq ▸ hempty
  exact ⟨fun T hT ↦ isCapacityFeasibleTrip_of_mem_threePlatformPairTripSet hT,
    hsing_pos, hempty,
    hv_eq ▸ not_exists_alliance_epm_feasible_of_coreSet_eq_empty hempty',
    fun _ ↦ hv_eq ▸ not_exists_alliance_cba_feasible_of_coreSet_eq_empty hempty',
    hv_eq ▸ isEfficient_allianceShapleyAllocation _ _ _ _ _,
    fun hmem ↦ by rw [hempty] at hmem; exact Set.notMem_empty _ hmem⟩
end ThreePlatformEmptyCore

/-! ### 3. Concrete 3-platform asymmetric nonempty-core RTV witness -/

section ThreePlatformNonemptyCore
/-- Complete capacity-4 candidate trip set on three requests (`Fin 3`). -/
def threePlatformFullTripSet : Set (Finset (Fin 3)) :=
  {T | IsCapacityFeasibleTrip defaultVehicleCapacity T}
theorem threePlatformFullTripSet_def :
    threePlatformFullTripSet =
      {T : Finset (Fin 3) | IsCapacityFeasibleTrip defaultVehicleCapacity T} := by
  unfold threePlatformFullTripSet; rfl
@[simp, grind =] theorem mem_threePlatformFullTripSet_iff {T : Finset (Fin 3)} :
    T ∈ threePlatformFullTripSet ↔ T.Nonempty := by
  have hle : T.card ≤ 4 := T.card_le_univ.trans (by decide)
  rw [threePlatformFullTripSet_def, Set.mem_ofPred_eq, isCapacityFeasibleTrip_iff,
    defaultVehicleCapacity_def]
  exact ⟨And.left, fun h ↦ ⟨h, hle⟩⟩
/-- Trip-vehicle compatibility relation on `Fin 3` allowing any vehicle to serve any nonempty
capacity-4 trip. -/
def threePlatformFullFeasTV (T : Finset (Fin 3)) (_ : Fin 3) : Prop :=
  T ∈ threePlatformFullTripSet
theorem threePlatformFullFeasTV_def (T : Finset (Fin 3)) (v : Fin 3) :
    threePlatformFullFeasTV T v = (T ∈ threePlatformFullTripSet) := by
  unfold threePlatformFullFeasTV; rfl
@[simp, grind =] theorem threePlatformFullFeasTV_iff {T : Finset (Fin 3)} {v : Fin 3} :
    threePlatformFullFeasTV T v ↔ T.Nonempty := by
  rw [threePlatformFullFeasTV_def, mem_threePlatformFullTripSet_iff]
/-- Asymmetric request OD distances on `Fin 3`: `6` miles for platform `2` and `2` miles for
platforms `0` and `1`. -/
def threePlatformAsymReqDist (r : Fin 3) : ℝ := if r = 2 then 6 else 2
theorem threePlatformAsymReqDist_def (r : Fin 3) :
    threePlatformAsymReqDist r = if r = 2 then 6 else 2 := by
  unfold threePlatformAsymReqDist; rfl
/-- Trip VMT on `Fin 3`: `6` miles when serving the 6-mile request `2`, `3` miles for nonempty
trips among `{0, 1}`, and `0` for `∅`. -/
noncomputable def threePlatformAsymVMT (T : Finset (Fin 3)) (_ : Fin 3) : ℝ :=
  if T.Nonempty then (if (2 : Fin 3) ∈ T then 6 else 3) else 0
theorem threePlatformAsymVMT_def (T : Finset (Fin 3)) (v : Fin 3) :
    threePlatformAsymVMT T v = if T.Nonempty then (if (2 : Fin 3) ∈ T then 6 else 3) else 0 := by
  unfold threePlatformAsymVMT; rfl
/-- Optimal grand-alliance assignment `{({0, 1}, 0), ({2}, 2)}` pooling requests `0, 1` in vehicle
`0` while serving the 6-mile request `2` in vehicle `2`. -/
def threePlatformAsymGrandAssignment : Finset (Finset (Fin 3) × Fin 3) := {({0, 1}, 0), ({2}, 2)}
theorem threePlatformAsymGrandAssignment_def :
    threePlatformAsymGrandAssignment = {({0, 1}, 0), ({2}, 2)} := by
  unfold threePlatformAsymGrandAssignment; rfl
private noncomputable def asymCoreWitness (r : Fin 3) : ℝ :=
  if r = 2 then 2652 / 1000 else 8381 / 2000
private lemma asym_sharedFare_eq (r : Fin 3) :
    nycSimulationPricing.sharedFare (threePlatformAsymReqDist r)
      (constSpeedTime (1 / 2) (threePlatformAsymReqDist r)) =
      if r = 2 then 920 / 100 else 784 / 100 := by
  rw [threePlatformAsymReqDist_def]; split_ifs
  · exact nyc_sharedFare_six_eq
  · exact nyc_sharedFare_two_eq
private lemma asym_dedicatedFare_eq (r : Fin 3) :
    nycSimulationPricing.dedicatedFare (threePlatformAsymReqDist r)
      (constSpeedTime (1 / 2) (threePlatformAsymReqDist r)) =
      if r = 2 then 1725 / 100 else 8 := by
  rw [threePlatformAsymReqDist_def]; split_ifs
  · exact nyc_dedicatedFare_six_eq
  · exact nyc_dedicatedFare_two_eq
private lemma asym_trip_le_dual_sum (T : Finset (Fin 3)) (u : Fin 3) (hT : T.Nonempty) :
    nycSimulationPricing.tripNetProfit threePlatformAsymReqDist threePlatformAsymVMT (1 / 2) T u ≤
      ∑ r ∈ T, asymCoreWitness r := by
  by_cases hc1 : T.card ≤ 1
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hc1 (Finset.one_le_card.mpr hT))
    rw [PlatformPricing.tripNetProfit_def, PlatformPricing.tripCustomerRevenue_singleton,
      asym_dedicatedFare_eq, threePlatformAsymVMT_def, Finset.sum_singleton, asymCoreWitness]
    fin_cases r <;> dsimp
    · rw [nyc_driverPayout_three_eq]; norm_num
    · rw [nyc_driverPayout_three_eq]; norm_num
    · rw [nyc_driverPayout_six_eq]; norm_num
  · have hgt1 : 1 < T.card := not_le.mp hc1
    rw [PlatformPricing.tripNetProfit_def,
      PlatformPricing.tripCustomerRevenue_of_one_lt_card _ _ _ hgt1, threePlatformAsymVMT_def]
    simp_rw [asym_sharedFare_eq]
    let f : Fin 3 → ℝ := fun r ↦ if r = 2 then 920 / 100 else 784 / 100
    have her_sub : T.erase 2 ⊆ {0, 1} := fun r hr ↦ by
      have hne2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
      fin_cases r <;> dsimp at hne2 ⊢ <;> simp at hne2 ⊢
    have her_card : ((T.erase 2).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_le_card her_sub).trans (by decide)
    have hdiff_er : ∀ r ∈ T.erase 2, f r - asymCoreWitness r = 7299 / 2000 := fun r hr ↦ by
      have hne2 : r ≠ 2 := (Finset.mem_erase.mp hr).1
      simp only [f, asymCoreWitness, hne2, ↓reduceIte]; norm_num
    have hsum_er : ∑ r ∈ T.erase 2, f r - ∑ r ∈ T.erase 2, asymCoreWitness r ≤ 7299 / 1000 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl hdiff_er, Finset.sum_const, nsmul_eq_mul]
      linarith
    by_cases h2 : (2 : Fin 3) ∈ T
    · simp only [hT, h2, ↓reduceIte, nyc_driverPayout_six_eq]
      change ∑ r ∈ T, f r - 14598 / 1000 ≤ ∑ r ∈ T, asymCoreWitness r
      have hs1 := Finset.add_sum_erase T f h2
      have hs2 := Finset.add_sum_erase T asymCoreWitness h2
      have hf2 : f 2 = 920 / 100 := by simp [f]
      have hx2 : asymCoreWitness 2 = 2652 / 1000 := by simp [asymCoreWitness]
      linarith
    · simp only [hT, h2, ↓reduceIte, nyc_driverPayout_three_eq]
      change ∑ r ∈ T, f r - 7299 / 1000 ≤ ∑ r ∈ T, asymCoreWitness r
      rw [Finset.erase_eq_of_notMem h2] at hsum_er; linarith
private lemma asymGrandAssignment_netProfit_eq :
    assignmentProfit
        (nycSimulationPricing.tripNetProfit threePlatformAsymReqDist threePlatformAsymVMT (1 / 2))
        threePlatformAsymGrandAssignment = 11033 / 1000 := by
  have hne : (({0, 1}, (0 : Fin 3)) : Finset (Fin 3) × Fin 3) ≠ ({2}, 2) := by decide
  have hgt1 : 1 < ({0, 1} : Finset (Fin 3)).card := by decide
  have h2not : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
  rw [threePlatformAsymGrandAssignment_def, assignmentProfit_def, Finset.sum_pair hne,
    PlatformPricing.tripNetProfit_def,
    PlatformPricing.tripCustomerRevenue_of_one_lt_card _ _ _ hgt1,
    Finset.sum_pair (by decide), asym_sharedFare_eq, asym_sharedFare_eq,
    PlatformPricing.tripNetProfit_def, PlatformPricing.tripCustomerRevenue_singleton,
    asym_dedicatedFare_eq, threePlatformAsymVMT_def, threePlatformAsymVMT_def]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    Finset.insert_nonempty, Finset.singleton_nonempty, Finset.mem_singleton, h2not, ↓reduceIte,
    nyc_driverPayout_three_eq, nyc_driverPayout_six_eq]; norm_num
private lemma asymContribWeight_pos_and_sum :
    let w := allianceContribWeight nycSimulationPricing id id threePlatformAsymReqDist
      threePlatformAsymVMT (1 / 2) threePlatformAsymGrandAssignment
    (∀ i : Fin 3, 0 < w i) ∧ ∑ i : Fin 3, w i = 1 := by
  intro w
  let m := threePlatformAsymGrandAssignment
  let c := platformAllianceCost nycSimulationPricing id threePlatformAsymVMT (1 / 2) m
  let R := platformAllianceRevenue nycSimulationPricing id threePlatformAsymReqDist (1 / 2) m
  have hc_vals : ∀ i : Fin 3, c i =
      if i = 0 then 7299 / 1000 else if i = 1 then 0 else 14598 / 1000 := fun i ↦ by
    let m0 : Finset (Finset (Fin 3) × Fin 3) := {({0, 1}, 0), ({2}, 2)}
    have hm0 : m = m0 := threePlatformAsymGrandAssignment_def
    dsimp only [c]; rw [platformAllianceCost_id_eq, hm0]
    fin_cases i <;> dsimp
    · have hf : m0.filter (fun tv ↦ tv.2 = 0) = {({0, 1}, 0)} := by decide
      rw [hf, Finset.sum_singleton, threePlatformAsymVMT_def]
      simp only [Finset.insert_nonempty, show (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) by decide,
        ↓reduceIte, nyc_driverPayout_three_eq]
    · have hf : m0.filter (fun tv ↦ tv.2 = 1) = ∅ := by decide
      simp [hf]
    · have hf : m0.filter (fun tv ↦ tv.2 = 2) = {({2}, 2)} := by decide
      rw [hf, Finset.sum_singleton, threePlatformAsymVMT_def]
      simp only [Finset.singleton_nonempty, Finset.mem_singleton, ↓reduceIte,
        nyc_driverPayout_six_eq]
  have hR_vals : ∀ i : Fin 3, R i = if i = 2 then 1725 / 100 else 784 / 100 := fun i ↦ by
    have hne : (({0, 1}, (0 : Fin 3)) : Finset (Fin 3) × Fin 3) ≠ ({2}, 2) := by decide
    dsimp only [R, m]
    rw [platformAllianceRevenue_def, threePlatformAsymGrandAssignment_def, Finset.sum_pair hne,
      platformTripCustomerRevenue_id_of_gt_one threePlatformAsymReqDist {0, 1} (by decide),
      platformTripCustomerRevenue_id_singleton, asym_sharedFare_eq, asym_dedicatedFare_eq]
    fin_cases i <;> dsimp <;> norm_num
  have hnet_pos : 0 < assignmentNetProfit nycSimulationPricing threePlatformAsymReqDist
      threePlatformAsymVMT (1 / 2) m := by
    rw [assignmentNetProfit_def]; linarith [asymGrandAssignment_netProfit_eq]
  have htot_c_pos : 0 < ∑ k : Fin 3, c k := by
    rw [Fin.sum_univ_three, hc_vals 0, hc_vals 1, hc_vals 2]
    simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]; norm_num
  have htot_R_pos : 0 < ∑ k : Fin 3, R k := by
    rw [Fin.sum_univ_three, hR_vals 0, hR_vals 1, hR_vals 2]
    simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
    norm_num
  refine ⟨fun i ↦ allianceContribWeight_pos hnet_pos htot_c_pos htot_R_pos ?_ ?_ ?_,
    sum_allianceContribWeight_eq_one hnet_pos.ne' htot_c_pos.ne' htot_R_pos.ne'⟩
  · change 0 ≤ c i; rw [hc_vals i]; split_ifs <;> norm_num
  · change 0 ≤ R i; rw [hR_vals i]; split_ifs <;> norm_num
  · change 0 < c i + R i; rw [hc_vals i, hR_vals i]; split_ifs <;> norm_num

/-- Concrete 3-platform asymmetric capacity-4 RTV nonempty-core witness on
`(threePlatformFullTripSet, threePlatformFullFeasTV)` under `nycSimulationPricing` with
`threePlatformAsymReqDist` (`2, 2, 6` miles) and `threePlatformAsymVMT`: every candidate trip is
capacity-4 feasible, standalone platform profits are strictly positive and strictly asymmetric
(`0 < v {0} < v {2}`), Gillies' core `coreSet v` is nonempty, Dai--Chen contribution weights
`allianceContribWeight` in `threePlatformAsymGrandAssignment` are strictly positive (`0 < w i`) and
sum to `1`, `allianceShapleyAllocation` is efficient, and both EPM and CBA admit optimal core
allocations. -/
theorem threePlatform_asymmetric_nonempty_core_rtv_witness :
    let prof := nycSimulationPricing.tripNetProfit threePlatformAsymReqDist threePlatformAsymVMT
      (1 / 2)
    let v := allianceNetProfitGame nycSimulationPricing
      threePlatformFullTripSet threePlatformFullFeasTV id id threePlatformAsymReqDist
      threePlatformAsymVMT (1 / 2)
    let w := allianceContribWeight nycSimulationPricing id id threePlatformAsymReqDist
      threePlatformAsymVMT (1 / 2) threePlatformAsymGrandAssignment
    (∀ T ∈ threePlatformFullTripSet, IsCapacityFeasibleTrip defaultVehicleCapacity T) ∧
    (∀ i : Fin 3, 0 < v {i}) ∧ v {0} < v {2} ∧ (coreSet v).Nonempty ∧
    (∀ i : Fin 3, 0 < w i) ∧ ∑ i : Fin 3, w i = 1 ∧
    IsEfficient v
      (allianceShapleyAllocation threePlatformFullTripSet threePlatformFullFeasTV id id prof) ∧
    (∃ α x, IsEPMOptimal v α x) ∧ (∃ β x, IsCBAOptimal v w β x) := by
  intro prof v w
  have hv_eq : v =
      allianceProfitGame threePlatformFullTripSet threePlatformFullFeasTV id id prof :=
    allianceNetProfitGame_eq _ _ _ _ _ _ _ _
  have hsing_eq : ∀ i : Fin 3, v {i} = if i = 2 then 2652 / 1000 else 701 / 1000 := fun i ↦ by
    rw [hv_eq]
    refine singleton_allianceProfitGame_eq (fun _ h ↦ mem_threePlatformFullTripSet_iff.mp h)
      (by simp) (by simp) (fun _ ↦ ?_) (by split_ifs <;> norm_num)
    dsimp only [prof]
    rw [PlatformPricing.tripNetProfit_def, PlatformPricing.tripCustomerRevenue_singleton,
      asym_dedicatedFare_eq, threePlatformAsymVMT_def]
    by_cases hi2 : i = 2
    · subst hi2
      simp only [Finset.singleton_nonempty, Finset.mem_singleton, ↓reduceIte,
        nyc_driverPayout_six_eq]; norm_num
    · have h2not : (2 : Fin 3) ∉ ({i} : Finset (Fin 3)) := by
        rw [Finset.mem_singleton]; exact Ne.symm hi2
      simp only [hi2, Finset.singleton_nonempty, h2not, ↓reduceIte, nyc_driverPayout_three_eq]
      norm_num
  have hv_pos : ∀ i : Fin 3, 0 < v {i} := fun i ↦ by rw [hsing_eq i]; split_ifs <;> norm_num
  have hv_pos' : ∀ i : Fin 3,
      0 < allianceProfitGame threePlatformFullTripSet threePlatformFullFeasTV id id prof {i} := by
    simpa only [← hv_eq] using hv_pos
  have hxStar_nonneg : ∀ r : Fin 3, 0 ≤ asymCoreWitness r := fun r ↦ by
    rw [asymCoreWitness]; split_ifs <;> norm_num
  have hcoal_ub : ∀ S : Finset (Fin 3), v S ≤ ∑ i ∈ S, asymCoreWitness i := fun S ↦ by
    rw [hv_eq, allianceProfitGame_def, maxAssignmentProfit_le_iff]; intro m hm
    have hle : ∀ p ∈ m, prof p.1 p.2 ≤ ∑ r ∈ p.1, asymCoreWitness r := fun p hp ↦
      asym_trip_le_dual_sum p.1 p.2
        (mem_threePlatformFullTripSet_iff.mp
          (alliancePoolSubgraph_adj_trip_veh.mp (hm.adj_trip_veh hp)).1)
    rw [assignmentProfit_def]
    exact (Finset.sum_le_sum hle).trans
      (sum_biUnion_fst_le_of_isFeasibleAssignment hm hxStar_nonneg)
  have hgrand_feas : IsFeasibleAssignment
      (alliancePoolSubgraph threePlatformFullTripSet threePlatformFullFeasTV id id
        ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))) threePlatformAsymGrandAssignment := by
    have h01 : IsFeasibleAssignment
        (alliancePoolSubgraph threePlatformFullTripSet threePlatformFullFeasTV id id
          ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))) {({0, 1}, 0)} :=
      singleton_feasible_alliancePool (by simp) (by simp) (Finset.subset_univ _) (Finset.mem_univ 0)
    have h2 : IsFeasibleAssignment
        (alliancePoolSubgraph threePlatformFullTripSet threePlatformFullFeasTV id id
          ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))) {({2}, 2)} :=
      singleton_feasible_alliancePool (by simp) (by simp) (Finset.subset_univ _) (Finset.mem_univ 2)
    have hdisj_req : ∀ p₁ ∈ ({({0, 1}, (0 : Fin 3))} : Finset (Finset (Fin 3) × Fin 3)),
        ∀ p₂ ∈ ({({2}, (2 : Fin 3))} : Finset (Finset (Fin 3) × Fin 3)), Disjoint p₁.1 p₂.1 := by
      intro p₁ hp₁ p₂ hp₂; rw [Finset.mem_singleton] at hp₁ hp₂; subst hp₁ hp₂; decide
    have hunion := h01.union h2 le_rfl le_rfl (by simp) hdisj_req
    rw [threePlatformAsymGrandAssignment_def]; simpa using hunion
  have hxStar_sum : ∑ i : Fin 3, asymCoreWitness i = 11033 / 1000 := by
    rw [Fin.sum_univ_three]
    simp only [asymCoreWitness, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      ↓reduceIte]; norm_num
  have huniv_eq : v Finset.univ = 11033 / 1000 := by
    refine le_antisymm ((hcoal_ub Finset.univ).trans hxStar_sum.le) ?_
    rw [hv_eq, ← asymGrandAssignment_netProfit_eq, allianceProfitGame_def]
    exact le_maxAssignmentProfit_of_isFeasibleAssignment hgrand_feas prof
  have hne_core : (coreSet v).Nonempty :=
    ⟨asymCoreWitness, mem_coreSet_iff_forall_finset.mpr ⟨hxStar_sum.trans huniv_eq.symm, hcoal_ub⟩⟩
  have hne_core' :
      (coreSet (allianceProfitGame threePlatformFullTripSet threePlatformFullFeasTV id id
        prof)).Nonempty := hv_eq ▸ hne_core
  obtain ⟨hw_pos, hw_sum⟩ := asymContribWeight_pos_and_sum
  have hasym : v {0} < v {2} := by
    rw [hsing_eq 0, hsing_eq 2]; simp only [show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte]; norm_num
  exact ⟨fun _ hT ↦ by rw [threePlatformFullTripSet_def] at hT; exact hT,
    hv_pos, hasym, hne_core, hw_pos, hw_sum,
    hv_eq ▸ isEfficient_allianceShapleyAllocation _ _ _ _ _,
    hv_eq ▸ exists_alliance_epm_optimal hv_pos' hne_core',
    hv_eq ▸ exists_alliance_cba_optimal hw_pos hne_core'⟩
end ThreePlatformNonemptyCore

end Papers.arxiv_2204_03616
