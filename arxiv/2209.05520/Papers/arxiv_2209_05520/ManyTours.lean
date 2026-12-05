module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.ManyToursCoarseOpt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2209_05520.BigTerminals
import Papers.arxiv_2209_05520.QuadtreeDP

/-!
# Theorem 4 (`thm:manytours`, Section 5.1)

Proves `thm_manytours` (`main.tex:445-448`): for every `ε > 0`, there is a deterministic
polynomial-time `(2 + 300 * ε)`-approximation algorithm for unsplittable Euclidean CVRP under
`HasBoundedDistance ε` and `OPT.length ≥ gammaThreshold ε`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Greedy Iterated-Tour-Partitioning Fallback for `1 / 2 < ε ≤ 1` -/

/-- Simple polynomial-time greedy tour-partitioning algorithm used in the large-`ε` regime
`1 / 2 < ε ≤ 1` (`HasBoundedDistance ε` implies `C ≤ 4`, so `22 * opt ≤ (2 + 300 * ε) * opt`). -/
@[expose] def algGreedyITP (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) :
    CVRPSolution :=
  if x.2.isEmpty then []
  else
    let D := demandCommonDen x
    let tour := (algTSP (zeroDemandInput x)).headD []
    let big := tour.filter fun i => decide (D ≤ 2 * natDem D (x.2.getD i ((0, 0), 0)).2)
    let small := (tour.filter fun i => decide (2 * natDem D (x.2.getD i ((0, 0), 0)).2 < D)).map
      fun i => (i, natDem D (x.2.getD i ((0, 0), 0)).2)
    big.map (fun i => [i]) ++ (greedySegsNat 2 D small).map (List.map Prod.fst)

private theorem computableInPolyTime_greedyITP_nd :
    ComputableInPolyTime
      (fun p : RatCVRPInput × ℕ => natDem (demandCommonDen p.1) (p.1.2.getD p.2 ((0, 0), 0)).2)
      (encPair encCVRPInput encNat) encNat := by
  have hterms : ComputableInPolyTime (fun p : RatCVRPInput × ℕ => p.1.2)
      (encPair encCVRPInput encNat) (encList encTerminal) :=
    (ComputableInPolyTime.snd encRatPoint (encList encTerminal)).comp
      (ComputableInPolyTime.fst encCVRPInput encNat)
  have hD := computableInPolyTime_demandCommonDen
  have hget : ComputableInPolyTime
      (fun p : RatCVRPInput × ℕ => p.1.2.getD p.2 ((0, 0), (0 : ℚ)))
      (encPair encCVRPInput encNat) encTerminal :=
    ComputableInPolyTime.listGetD_binary (encA := encTerminal) (encL := encList encTerminal)
      ((0, 0), (0 : ℚ)) hterms (ComputableInPolyTime.snd encCVRPInput encNat)
  exact computableInPolyTime_congr
    (computableInPolyTime_natDem.comp
      ((hD.comp (ComputableInPolyTime.fst encCVRPInput encNat)).prod
        ((ComputableInPolyTime.snd encRatPoint encRat).comp hget)))
    fun _ => rfl

private theorem computableInPolyTime_greedyITP_tour {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution) :
    ComputableInPolyTime (fun x : RatCVRPInput => (algTSP (zeroDemandInput x)).headD [])
      encCVRPInput (encList encNat) := by
  have hdep := ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hzeroIn : ComputableInPolyTime zeroDemandInput encCVRPInput encCVRPInput := by
    have hzero : ComputableInPolyTime (fun p : RatPoint × ℚ => (p.1, (0 : ℚ)))
        encTerminal encTerminal :=
      (ComputableInPolyTime.fst encRatPoint encRat).prod (ComputableInPolyTime.const (0 : ℚ))
    exact computableInPolyTime_congr (hdep.prod ((ComputableInPolyTime.map hzero).comp hterms))
      fun _ => rfl
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.headD (encA := encList encNat) (encL := encCVRPSolution) []).comp
      (halgTSP.comp hzeroIn))
    fun _ => rfl

private theorem computableInPolyTime_greedyITP_big {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution) :
    ComputableInPolyTime
      (fun x : RatCVRPInput =>
        (((algTSP (zeroDemandInput x)).headD []).filter fun i =>
          decide (demandCommonDen x ≤
            2 * natDem (demandCommonDen x) (x.2.getD i ((0, 0), 0)).2)).map fun i => [i])
      encCVRPInput encCVRPSolution := by
  have htour := computableInPolyTime_greedyITP_tour halgTSP
  have hDpair : ComputableInPolyTime (fun p : RatCVRPInput × ℕ => demandCommonDen p.1)
      (encPair encCVRPInput encNat) encNat :=
    computableInPolyTime_demandCommonDen.comp (ComputableInPolyTime.fst encCVRPInput encNat)
  have h2nd := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.const (encIn := encPair encCVRPInput encNat) (encOut := encNat) 2)
    computableInPolyTime_greedyITP_nd
  have hpredBig := ComputableInPolyTime.binary_le' hDpair h2nd
  have hbig := ComputableInPolyTime.filterWithInput
    (test := fun x i =>
      decide (demandCommonDen x ≤ 2 * natDem (demandCommonDen x) (x.2.getD i ((0, 0), 0)).2))
    htour hpredBig
  have hwrap : ComputableInPolyTime (fun i : ℕ => [i]) encNat (encList encNat) :=
    ComputableInPolyTime.cons' (ComputableInPolyTime.id' (encIn := encNat))
      (ComputableInPolyTime.const (encIn := encNat) (encOut := encList encNat) [])
  exact computableInPolyTime_congr ((ComputableInPolyTime.map hwrap).comp hbig) fun _ => rfl

private theorem computableInPolyTime_greedyITP_segs {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution) :
    ComputableInPolyTime
      (fun x : RatCVRPInput =>
        (greedySegsNat 2 (demandCommonDen x)
          ((((algTSP (zeroDemandInput x)).headD []).filter fun i =>
            decide (2 * natDem (demandCommonDen x) (x.2.getD i ((0, 0), 0)).2 <
              demandCommonDen x)).map
            fun i => (i, natDem (demandCommonDen x) (x.2.getD i ((0, 0), 0)).2))).map
          (List.map Prod.fst))
      encCVRPInput encCVRPSolution := by
  have htour := computableInPolyTime_greedyITP_tour halgTSP
  have hD := computableInPolyTime_demandCommonDen
  have hDpair : ComputableInPolyTime (fun p : RatCVRPInput × ℕ => demandCommonDen p.1)
      (encPair encCVRPInput encNat) encNat :=
    hD.comp (ComputableInPolyTime.fst encCVRPInput encNat)
  have hnd := computableInPolyTime_greedyITP_nd
  have h2nd := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.const (encIn := encPair encCVRPInput encNat) (encOut := encNat) 2) hnd
  have hpredSmall := ComputableInPolyTime.binary_lt' h2nd hDpair
  have hsmall0 : ComputableInPolyTime
      (fun x : RatCVRPInput =>
        ((algTSP (zeroDemandInput x)).headD []).filter fun i =>
          decide (2 * natDem (demandCommonDen x) (x.2.getD i ((0, 0), 0)).2 < demandCommonDen x))
      encCVRPInput (encList encNat) :=
    computableInPolyTime_congr (ComputableInPolyTime.filterWithInput htour hpredSmall) fun _ => rfl
  have hsmall := ComputableInPolyTime.mapWithInput
    (f := fun x i => (i, natDem (demandCommonDen x) (x.2.getD i ((0, 0), 0)).2))
    hsmall0 ((ComputableInPolyTime.snd encCVRPInput encNat).prod hnd)
  exact computableInPolyTime_congr
    ((ComputableInPolyTime.map
      (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat encNat))).comp
      ((computableInPolyTime_greedySegsNat 2).comp (hD.prod hsmall)))
    fun _ => rfl

private theorem computableInPolyTime_algGreedyITP {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ComputableInPolyTime algTSP encCVRPInput encCVRPSolution) :
    ComputableInPolyTime (algGreedyITP algTSP) encCVRPInput encCVRPSolution := by
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hempty : ComputableInPolyTime (fun x : RatCVRPInput => x.2.isEmpty) encCVRPInput encBool :=
    computableInPolyTime_congr ((ComputableInPolyTime.listIsEmpty' encTerminal).comp hterms)
      fun _ => rfl
  have hbigTours := computableInPolyTime_greedyITP_big halgTSP
  have hsegs := computableInPolyTime_greedyITP_segs halgTSP
  have hbody := (ComputableInPolyTime.listAppend (encList encNat)).comp (hbigTours.prod hsegs)
  exact computableInPolyTime_congr
    (hempty.ite (ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encCVRPSolution) [])
      hbody)
    fun x => by
      unfold algGreedyITP
      by_cases h : x.2.isEmpty = true
      · simp only [h, ↓reduceIte]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem algGreedyITP_spec {ε : ℝ} (hεlo : 1 / 2 < ε) (hεhi : ε ≤ 1)
    {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤ 2 * opt (y.toInstance hy))
    (x : RatCVRPInput) (hx : x.ValidNonneg)
    (hbd : HasBoundedDistance ε (x.toInstance hx)) :
    Feasible (x.toInstance hx) (algGreedyITP algTSP x) ∧
      solCost (x.toInstance hx) (algGreedyITP algTSP x) ≤
        (2 + 300 * ε) * opt (x.toInstance hx) := by
  set I := x.toInstance hx
  by_cases hemp : x.2.isEmpty = true
  · have hnil : x.2 = [] := by cases hx2 : x.2 <;> simp [hx2] at hemp; rfl
    have hn0 : I.n = 0 := by simp [I, hnil]
    have hout : algGreedyITP algTSP x = [] := by simp [algGreedyITP, hemp]
    rw [hout]
    refine ⟨⟨(fun _ h => nomatch h), by simp [hn0], (fun _ h => nomatch h)⟩, ?_⟩
    rw [solCost_nil]; exact mul_nonneg (by linarith) (opt_nonneg I)
  · have hpos : 0 < x.2.length := by
      cases hx2 : x.2 with
      | nil => simp [hx2] at hemp
      | cons _ _ => simp
    have hIpos : 0 < I.n := hpos
    obtain ⟨hDmin, hDmax⟩ := hbd hIpos
    have hC_le4 : boundedDistConst ε ≤ 4 := by
      rw [boundedDistConst_eq]
      have h1e_lo : (1 : ℝ) ≤ 1 / ε := (one_le_div (by linarith)).mpr hεhi
      have h1e_hi : 1 / ε ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      have h1 : (1 / ε) ^ (1 / ε) ≤ (2 : ℝ) ^ (1 / ε) :=
        Real.rpow_le_rpow (by linarith) h1e_hi (by linarith)
      have h2 : (2 : ℝ) ^ (1 / ε) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1e_hi
      have h22 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    set x0 := zeroDemandInput x
    have hx0 : x0.ValidNonneg := fun p hp => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; exact ⟨le_rfl, zero_le_one⟩
    set I0 := x0.toInstance hx0
    have hI0_n : I0.n = I.n := List.length_map _
    have hI0_Y : I0.totalDemand ≤ 1 := by
      have h0 : I0.totalDemand = 0 := by
        rw [← sum_map_demandNat_range]
        refine List.sum_eq_zero fun r hr => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
        have hi_lt : i < I0.n := List.mem_range.mp hi
        rw [I0.demandNat_of_lt hi_lt]
        change ((x0.2[i]'hi_lt).2 : ℝ) = 0
        have : (x0.2[i]'hi_lt).2 = 0 := by simp [x0, zeroDemandInput_eq]
        rw [this]; simp
      linarith
    obtain ⟨hfeas0, hlen0, hcost0⟩ := halgTSP x0 hx0 hI0_Y
    have hex_tour : ∃ tour : List ℕ, algTSP x0 = [tour] := by
      cases hs : algTSP x0 with
      | nil =>
        have hcov := hfeas0.covers_exact
        rw [hs, hI0_n] at hcov
        have := hcov.length_eq; simp at this; omega
      | cons t ts =>
        cases ts with
        | nil => exact ⟨t, rfl⟩
        | cons _ _ => rw [hs] at hlen0; simp at hlen0
    obtain ⟨tour, htour_eq⟩ := hex_tour
    have htour_perm : tour.Perm (List.range I.n) := by
      have hcov := hfeas0.covers_exact
      rw [htour_eq, hI0_n] at hcov; simpa using hcov
    have hpos0 : ∀ i < I.n, I0.posNat i = I.posNat i := fun i hi => by
      have hi0 : i < I0.n := hI0_n ▸ hi
      rw [I0.posNat_of_lt hi0, I.posNat_of_lt hi]
      change ratPointToPlane (x0.2[i]'hi0).1 = ratPointToPlane (x.2[i]'hi).1
      simp only [x0, zeroDemandInput_eq, List.getElem_map]; rfl
    have hopt0_le : opt I0 ≤ opt I := by
      obtain ⟨OPT, hOPT⟩ := exists_optimal I
      have hfeas_OPT0 : Feasible I0 OPT :=
        ⟨hOPT.1.nonempty_tours, hI0_n.symm ▸ hOPT.1.covers_exact, fun t ht => by
          rw [tourDemand_eq]
          have h0 : (t.map I0.demandNat).sum = 0 := List.sum_eq_zero fun r hr => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
            have hi0 : i < I0.n := hI0_n ▸ hOPT.1.mem_lt ht hi
            rw [I0.demandNat_of_lt hi0]
            change ((x0.2[i]'hi0).2 : ℝ) = 0
            have : (x0.2[i]'hi0).2 = 0 := by simp [x0, zeroDemandInput_eq]
            rw [this]; simp
          linarith⟩
      have hcost_OPT0 : solCost I0 OPT = solCost I OPT := by
        rw [solCost_eq, solCost_eq]; congr 1
        refine List.map_congr_left fun t ht => ?_
        rw [tourCost_eq, tourCost_eq]
        change tourCostPoints I.depot (t.map I0.posNat) = tourCostPoints I.depot (t.map I.posNat)
        congr 1
        exact List.map_congr_left fun i hi => hpos0 i (hOPT.1.mem_lt ht hi)
      rw [← hOPT.2, ← hcost_OPT0]; exact opt_le_solCost hfeas_OPT0
    have htour_cost_le : tourCost I tour ≤ 2 * opt I := by
      have h1 : tourCost I tour = solCost I0 (algTSP x0) := by
        rw [htour_eq, solCost_cons, solCost_nil, add_zero, tourCost_eq, tourCost_eq]
        change tourCostPoints I.depot (tour.map I.posNat) =
          tourCostPoints I.depot (tour.map I0.posNat)
        congr 1
        exact List.map_congr_left fun i hi =>
          (hpos0 i (List.mem_range.mp (htour_perm.subset hi))).symm
      rw [h1]
      exact hcost0.trans (mul_le_mul_of_nonneg_left hopt0_le zero_le_two)
    set D := demandCommonDen x
    have hD_pos : 0 < D := demandCommonDen_pos x
    have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
    have hnd_eq : ∀ i < I.n, ((natDem D (x.2.getD i ((0, 0), 0)).2 : ℕ) : ℝ) / (D : ℝ) =
        I.demandNat i := fun i hi => by
      rw [getD_of_lt _ _ hi, I.demandNat_of_lt hi]
      exact natDem_div_eq_real hD_pos (hx _ (List.getElem_mem hi)).1
        (dvd_demandCommonDen_of_mem (List.getElem_mem hi))
    set big := tour.filter fun i => decide (D ≤ 2 * natDem D (x.2.getD i ((0, 0), 0)).2)
    set small0 := tour.filter fun i => decide (2 * natDem D (x.2.getD i ((0, 0), 0)).2 < D)
    set small := small0.map fun i => (i, natDem D (x.2.getD i ((0, 0), 0)).2)
    set segs := greedySegsNat 2 D small
    have hout_eq : algGreedyITP algTSP x =
        big.map (fun i => [i]) ++ segs.map (List.map Prod.fst) := by
      unfold algGreedyITP
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      change ((algTSP x0).headD [] |>.filter _).map _ ++ _ = _
      rw [htour_eq, List.headD_cons]
    obtain ⟨hfl, hne, goodSegs, badSegs, hsegs_eq, hbad_len, hgood_ge, hbad_lt, hgood_lt⟩ :=
      greedySegsNat_spec 2 D small
    have hsm_all : ∀ p ∈ small, p.2 * 2 < D := fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have h := of_decide_eq_true (List.mem_filter.mp hi).2; omega
    have hsplit_bs : (big ++ small0).Perm tour := by
      have h := perm_filter_sublist_split
        (fun i => decide (D ≤ 2 * natDem D (x.2.getD i ((0, 0), 0)).2)) tour
      have hnot : tour.filter (fun i => !decide (D ≤ 2 * natDem D (x.2.getD i ((0, 0), 0)).2)) =
          small0 := List.filter_congr fun i _ => by
        set d : ℕ := 2 * natDem D (x.2.getD i ((0, 0), 0)).2
        by_cases hc : D ≤ d
        · simp [hc, Nat.not_lt.mpr hc]
        · simp [hc, Nat.lt_of_not_ge hc]
      rwa [hnot] at h
    have hfeas_out : Feasible I (algGreedyITP algTSP x) := by
      rw [hout_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1; simp
        · obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp h2
          simp [hne seg hseg]
      · rw [List.flatten_append]
        have hbfl : (big.map fun i => [i]).flatten = big := by
          clear hsplit_bs; induction big with | nil => simp | cons _ _ ih => simp [ih]
        have hsfl : (segs.map (List.map Prod.fst)).flatten = small0 := by
          rw [← List.map_flatten, hfl]
          dsimp only [small]; simp [List.map_map, Function.comp_def]
        rw [hbfl, hsfl]
        exact hsplit_bs.trans htour_perm
      · intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
          rw [tourDemand_singleton]; exact I.demandNat_le_one i
        · obtain ⟨seg, hseg, rfl⟩ := List.mem_map.mp h2
          have hs_lt : (seg.map Prod.snd).sum * 2 < 2 * D := by
            dsimp only [segs] at hseg
            rw [hsegs_eq] at hseg
            rcases List.mem_append.mp hseg with hg | hb
            · exact hgood_lt hsm_all seg hg
            · have := hbad_lt seg hb; omega
          have hdem_eq :
              tourDemand I (seg.map Prod.fst) = ((seg.map Prod.snd).sum : ℝ) / (D : ℝ) := by
            rw [tourDemand_eq, List.map_map]
            have hsum_div : ∀ l : List (ℕ × ℕ),
                ((l.map Prod.snd).sum : ℝ) / (D : ℝ) =
                  (l.map fun u => (u.2 : ℝ) / (D : ℝ)).sum := by
              intro l; induction l with
              | nil => simp
              | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
            rw [hsum_div]
            refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
            have hu_sm : u ∈ small := hfl ▸ List.mem_flatten.mpr ⟨seg, hseg, hu⟩
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu_sm
            have hilt : i < I.n := List.mem_range.mp (htour_perm.subset (List.mem_filter.mp hi).1)
            exact (hnd_eq i hilt).symm
          rw [hdem_eq, div_le_one hDR_pos]
          exact_mod_cast (by omega : (seg.map Prod.snd).sum ≤ D)
    have h2Dmin_le_opt : 2 * I.minDist hIpos ≤ opt I := by
      obtain ⟨OPT, hOPT⟩ := exists_optimal I
      have hlen1 : 1 ≤ (OPT.length : ℝ) := by
        have hneO : OPT ≠ [] := fun h => by
          have hcov := hOPT.1.covers_exact; rw [h] at hcov
          have := hcov.length_eq; simp at this; omega
        exact_mod_cast List.length_pos_iff.mpr hneO
      have h := length_mul_two_minDist_le_opt hIpos hOPT
      nlinarith [I.minDist_nonneg hIpos]
    have h2Dmax_le : 2 * I.maxDist hIpos ≤ 4 * opt I := by
      have : 2 * I.maxDist hIpos ≤ 4 * (2 * I.minDist hIpos) := by nlinarith
      linarith
    have hbig_cost : solCost I (big.map fun i => [i]) ≤ 8 * opt I := by
      rw [solCost_eq, List.map_map]
      change (big.map fun i => tourCost I [i]).sum ≤ 8 * opt I
      have heach : ∀ i ∈ big, tourCost I [i] ≤ 4 * I.maxDist hIpos * I.demandNat i := fun i hi => by
        have hf := List.mem_filter.mp hi
        have hilt : i < I.n := List.mem_range.mp (htour_perm.subset hf.1)
        have hge : D ≤ 2 * natDem D (x.2.getD i ((0, 0), 0)).2 := of_decide_eq_true hf.2
        have hgeR : (1 / 2 : ℝ) ≤ I.demandNat i := by
          rw [← hnd_eq i hilt, le_div_iff₀ hDR_pos]
          have : (D : ℝ) ≤ 2 * ((natDem D (x.2.getD i ((0, 0), 0)).2 : ℕ) : ℝ) := by
            exact_mod_cast hge
          linarith
        have hdist : dist (I.posNat i) I.depot ≤ I.maxDist hIpos := by
          rw [I.posNat_of_lt hilt]; have := I.le_maxDist hIpos ⟨i, hilt⟩
          rwa [CVRPInstance.depotDist_eq] at this
        rw [tourCost_singleton]
        nlinarith [I.demandNat_nonneg i, dist_nonneg (x := I.posNat i) (y := I.depot)]
      have h1 := List.sum_le_sum heach
      have hmul : ∀ l : List ℕ,
          (l.map fun i => 4 * I.maxDist hIpos * I.demandNat i).sum =
            4 * I.maxDist hIpos * (l.map I.demandNat).sum := by
        intro l; induction l with | nil => simp | cons a as ih => simp [ih, mul_add]
      rw [hmul] at h1
      have hsub_d : (big.map I.demandNat).sum ≤ I.totalDemand := by
        rw [← sum_map_demandNat_range, ← (htour_perm.map I.demandNat).sum_eq]
        exact List.Sublist.sum_le_sum ((List.filter_sublist).map I.demandNat) fun r hr => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact I.demandNat_nonneg i
      have htot := totalDemand_mul_two_minDist_le_opt hIpos
      have h4max : 4 * I.maxDist hIpos ≤ 8 * (2 * I.minDist hIpos) := by nlinarith
      have h2 : 4 * I.maxDist hIpos * (big.map I.demandNat).sum ≤
          8 * (I.totalDemand * (2 * I.minDist hIpos)) := by
        have hnn : 0 ≤ (big.map I.demandNat).sum :=
          List.sum_nonneg fun r hr => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact I.demandNat_nonneg i
        nlinarith [I.totalDemand_nonneg]
      linarith
    have hsmall_cost : solCost I (segs.map (List.map Prod.fst)) ≤ 14 * opt I := by
      rw [solCost_eq, List.map_map]
      change (segs.map fun seg => tourCost I (seg.map Prod.fst)).sum ≤ 14 * opt I
      have heach : ∀ seg ∈ segs,
          tourCost I (seg.map Prod.fst) ≤
            pathCostPoints ((seg.map Prod.fst).map I.posNat) + 2 * I.maxDist hIpos := by
        intro seg hseg
        have hne_s := hne seg hseg
        rw [tourCost_eq, tourCostPoints_eq_walkCostPoints (by simp [hne_s])]
        cases hsm_pts : (seg.map Prod.fst).map I.posNat with
        | nil => simp [hne_s] at hsm_pts
        | cons p ps =>
          rw [walkCostPoints_cons, walkCostPoints_eq_pathCostPoints_add]
          have hmem_p : p ∈ (seg.map Prod.fst).map I.posNat := hsm_pts ▸ List.mem_cons_self
          have hmem_l : (p :: ps).getLast (List.cons_ne_nil _ _) ∈
              (seg.map Prod.fst).map I.posNat := by
            rw [hsm_pts]
            exact List.getLast_mem (List.cons_ne_nil _ _)
          have hbound : ∀ q ∈ (seg.map Prod.fst).map I.posNat,
              dist q I.depot ≤ I.maxDist hIpos := by
            intro q hq
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
            have hu_sm : u ∈ small := hfl ▸ List.mem_flatten.mpr ⟨seg, hseg, hu⟩
            obtain ⟨j, hj, hEq⟩ := List.mem_map.mp hu_sm
            have hjlt : u.1 < I.n := by
              have : u.1 = j := by rw [← hEq]
              rw [this]; exact List.mem_range.mp (htour_perm.subset (List.mem_filter.mp hj).1)
            rw [I.posNat_of_lt hjlt]
            have := I.le_maxDist hIpos ⟨u.1, hjlt⟩
            rwa [CVRPInstance.depotDist_eq] at this
          have h1 := hbound p hmem_p
          have h2 := hbound _ hmem_l
          rw [dist_comm I.depot p]
          linarith
      have hsum1 := List.sum_le_sum heach
      have hsplit : ∀ L : List (List (ℕ × ℕ)),
          (L.map fun seg =>
            pathCostPoints ((seg.map Prod.fst).map I.posNat) + 2 * I.maxDist hIpos).sum =
          (L.map fun seg => pathCostPoints ((seg.map Prod.fst).map I.posNat)).sum +
            (L.length : ℝ) * (2 * I.maxDist hIpos) := by
        intro L; induction L with
        | nil => simp
        | cons s ss ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
          ring
      rw [hsplit] at hsum1
      have hpath_le :
          (segs.map fun seg => pathCostPoints ((seg.map Prod.fst).map I.posNat)).sum ≤
            tourCost I tour := by
        have h1 := sum_pathCostPoints_le_cycleCostPoints
          (segs.map fun seg => (seg.map Prod.fst).map I.posNat)
        have hfl_pts : (segs.map fun seg => (seg.map Prod.fst).map I.posNat).flatten =
            small0.map I.posNat := by
          have hrew : (segs.map fun seg => (seg.map Prod.fst).map I.posNat) =
              (segs.map (List.map Prod.fst)).map (List.map I.posNat) := by
            rw [List.map_map]; rfl
          rw [hrew, ← List.map_flatten, ← List.map_flatten, hfl]
          dsimp only [small]; simp [List.map_map, Function.comp_def]
        rw [List.map_map, hfl_pts] at h1
        have hcyc_le : cycleCostPoints (small0.map I.posNat) ≤ tourCost I small0 := by
          rw [tourCost_eq]
          cases hs0 : small0.map I.posNat with
          | nil =>
            rw [tourCostPoints_nil]
            have hsub : ([] : List Plane).Sublist [I.depot] := List.nil_sublist _
            have hle := cycleCostPoints_sublist_le hsub
            rw [cycleCostPoints_cons_eq, walkCostPoints_nil, dist_self] at hle
            exact hle
          | cons p ps =>
            rw [cycleCostPoints_cons_eq, tourCostPoints_cons, walkCostPoints_cons,
              walkCostPoints_eq_pathCostPoints_add, walkCostPoints_eq_pathCostPoints_add]
            linarith [dist_triangle ((p :: ps).getLast (List.cons_ne_nil _ _)) I.depot p,
              dist_comm I.depot p]
        have hsub_t : tourCost I small0 ≤ tourCost I tour := by
          rw [tourCost_eq, tourCost_eq]
          exact tourCostPoints_sublist_le ((List.filter_sublist).map I.posNat)
        exact (h1.trans hcyc_le).trans hsub_t
      have hlen_le : (segs.length : ℝ) ≤ 2 * I.totalDemand + 1 := by
        have hnat : goodSegs.length * D ≤ (small.map Prod.snd).sum * 2 := by
          have h1 : (goodSegs.map fun _ => D).sum ≤
              (goodSegs.map fun seg => (seg.map Prod.snd).sum * 2).sum :=
            List.sum_le_sum hgood_ge
          have h2 : (goodSegs.map fun _ => D).sum = goodSegs.length * D := by
            simp [List.sum_replicate, smul_eq_mul]
          have h3 : ∀ L : List (List (ℕ × ℕ)),
              (L.map fun seg => (seg.map Prod.snd).sum * 2).sum =
                (L.flatten.map Prod.snd).sum * 2 := fun L => by
            induction L with
            | nil => simp
            | cons s ss ih => simp [List.map_append, List.sum_append, Nat.add_mul, ih]
          rw [h2, h3 goodSegs] at h1
          have hsub_s : (goodSegs.flatten.map Prod.snd).sum ≤ (small.map Prod.snd).sum := by
            have hfl' : goodSegs.flatten ++ badSegs.flatten = small := by
              rw [← List.flatten_append, ← hsegs_eq, hfl]
            rw [← hfl', List.map_append, List.sum_append]; omega
          exact h1.trans (Nat.mul_le_mul_right 2 hsub_s)
        have hsm_dem : ((small.map Prod.snd).sum : ℝ) / (D : ℝ) ≤ I.totalDemand := by
          have hsum_div : ∀ l : List (ℕ × ℕ),
              ((l.map Prod.snd).sum : ℝ) / (D : ℝ) =
                (l.map fun u => (u.2 : ℝ) / (D : ℝ)).sum := by
            intro l; induction l with
            | nil => simp
            | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
          rw [hsum_div]
          have heq : (small.map fun u => (u.2 : ℝ) / (D : ℝ)) = small0.map I.demandNat := by
            dsimp only [small]; rw [List.map_map]
            refine List.map_congr_left fun i hi =>
              hnd_eq i (List.mem_range.mp (htour_perm.subset (List.mem_filter.mp hi).1))
          rw [heq, ← sum_map_demandNat_range, ← (htour_perm.map I.demandNat).sum_eq]
          exact List.Sublist.sum_le_sum ((List.filter_sublist).map I.demandNat) fun r hr => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact I.demandNat_nonneg i
        have hgood_le : (goodSegs.length : ℝ) ≤ 2 * I.totalDemand := by
          have hR : (goodSegs.length : ℝ) * (D : ℝ) ≤ ((small.map Prod.snd).sum : ℝ) * 2 := by
            exact_mod_cast hnat
          have hdiv : (goodSegs.length : ℝ) ≤ 2 * (((small.map Prod.snd).sum : ℝ) / (D : ℝ)) := by
            have : (goodSegs.length : ℝ) * (D : ℝ) ≤
                2 * (((small.map Prod.snd).sum : ℝ) / (D : ℝ)) * (D : ℝ) := by
              rw [mul_assoc, div_mul_cancel₀ _ hDR_pos.ne']; linarith
            exact le_of_mul_le_mul_right this hDR_pos
          linarith
        have hlen_eq : (segs.length : ℝ) = (goodSegs.length : ℝ) + (badSegs.length : ℝ) := by
          change ((greedySegsNat 2 D small).length : ℝ) = _
          rw [hsegs_eq, List.length_append]; push_cast; rfl
        have hbadR : (badSegs.length : ℝ) ≤ 1 := by exact_mod_cast hbad_len
        linarith
      have htot := totalDemand_mul_two_minDist_le_opt hIpos
      have hconn_le : (segs.length : ℝ) * (2 * I.maxDist hIpos) ≤ 12 * opt I := by
        have hDmax_nn : 0 ≤ 2 * I.maxDist hIpos := by linarith [I.minDist_le_maxDist hIpos]
        have h1 := mul_le_mul_of_nonneg_right hlen_le hDmax_nn
        have h2 : 2 * I.totalDemand * (2 * I.maxDist hIpos) ≤ 8 * opt I := by
          have : 2 * I.maxDist hIpos ≤ 4 * (2 * I.minDist hIpos) := by nlinarith
          nlinarith [I.totalDemand_nonneg]
        linarith
      linarith
    refine ⟨hfeas_out, ?_⟩
    rw [hout_eq, solCost_append]
    have hopt_nn := opt_nonneg I
    nlinarith

/-! ### Theorem 4 (`thm:manytours`, `main.tex:445-448`) -/

/-- **Theorem 4 (`thm:manytours`, `main.tex:445-448`)**:
For every `ε > 0`, there is a deterministic polynomial-time `(2 + 300 * ε)`-approximation
algorithm for unsplittable Euclidean CVRP under `HasBoundedDistance ε` and the many-tours
assumption `OPT.length ≥ gammaThreshold ε`. -/
theorem thm_manytours {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RatCVRPInput → CVRPSolution,
      IsPolyTimeApprox
        (fun x => ∀ hx : x.ValidNonneg,
          HasBoundedDistance ε (x.toInstance hx) ∧
          ∃ OPT, IsOptimal (x.toInstance hx) OPT ∧ gammaThreshold ε ≤ (OPT.length : ℝ))
        (2 + 300 * ε) alg := by
  by_cases hε1 : ε ≤ 1 / 2
  · set qDen : ℕ := Nat.ceil (1 / ε)
    set δ : ℝ := (1 : ℝ) / (qDen : ℝ)
    set C := boundedDistConst ε
    set rp := RatPolarParams.ofEpsC δ C
    have hC1 : 1 ≤ C := one_le_boundedDistConst hε (by linarith)
    have hqDen_pos : 0 < qDen := Nat.ceil_pos.mpr (by positivity)
    have hqDenR_pos : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqDen_pos
    have hδ0 : 0 < δ := div_pos one_pos hqDenR_pos
    have hδ_le_ε : δ ≤ ε := by
      dsimp only [δ]; rw [div_le_iff₀ hqDenR_pos]
      have hceil : 1 / ε ≤ (qDen : ℝ) := Nat.le_ceil (1 / ε)
      rw [div_le_iff₀ hε] at hceil; linarith
    obtain ⟨algTSP, halgTSP_pt, halgTSP_spec⟩ := euclidean_tsp_ptas hδ0
    obtain ⟨algBig, halgBig_pt, halgBig_spec⟩ :=
      lem_big_demands_general_C hδ0 hδ0 (by linarith : (1 : ℝ) ≤ 2 * C + 2)
    refine ⟨algManyTours rp qDen algTSP algBig,
      computableInPolyTime_algManyTours rp qDen halgTSP_pt halgBig_pt, ?_⟩
    intro x hx hP
    set I := x.toInstance hx
    obtain ⟨hbd, OPT, hOPT, hGamma⟩ := hP hx
    by_cases hemp : x.2.isEmpty = true
    · have hnil : x.2 = [] := by cases hx2 : x.2 <;> simp [hx2] at hemp; rfl
      have hn0 : I.n = 0 := by simp [I, hnil]
      have hout : algManyTours rp qDen algTSP algBig x = [] := by simp [algManyTours_eq, hemp]
      rw [hout]
      refine ⟨⟨(fun _ h => nomatch h), by simp [hn0], (fun _ h => nomatch h)⟩, ?_⟩
      rw [solCost_nil]; exact mul_nonneg (by linarith) (opt_nonneg I)
    · have hpos : 0 < x.2.length := by
        cases hx2 : x.2 with
        | nil => simp [hx2] at hemp
        | cons _ _ => simp
      have hIpos : 0 < I.n := hpos
      have hdmin_ne0 : minRatSqDist x ≠ 0 := by
        intro h0
        have hsq := minRatSqDist_eq_minDist_sq x hx hpos
        rw [h0, Rat.cast_zero] at hsq
        have hDmin := (hbd hIpos).1
        nlinarith
      set dminHat := ratSqrtApprox rp.sqrtPrec (minRatSqDist x)
      set D := demandCommonDen x
      set items := manyToursItems rp qDen algTSP x dminHat D
      set x' := manyToursCoarseInput rp qDen algTSP x dminHat D
      have hout : algManyTours rp qDen algTSP algBig x = (algBig x').map (expandTour items) := by
        rw [algManyTours_eq]
        simp only [hemp, hdmin_ne0, Bool.false_eq_true, ↓reduceIte]
        rfl
      obtain ⟨hx', hbig', hbd'⟩ := manyToursCoarseInput_props hε hε1 halgTSP_spec x hx hpos hbd
      obtain ⟨hS'_feas, hS'_cost⟩ := halgBig_spec x' hx' fun _ => ⟨hbig', hbd'⟩
      obtain ⟨hfeas, hcost_exp⟩ := expandSol_feasible_and_cost hδ0 halgTSP_spec rp qDen hqDen_pos
        x hx dminHat D rfl hx' hS'_feas
      have hW := lem_W hε hε1 halgTSP_spec x hx hpos hbd hOPT hGamma
      have hcoarse := lem_coarse hε hε1 halgTSP_spec x hx hpos hbd hOPT hGamma hx'
      rw [hout]
      refine ⟨hfeas, ?_⟩
      have hopt_nn := opt_nonneg I
      have hprod : (1 + δ) * (1 + 187 * ε) + (1 + 11 * ε) ≤ 2 + 300 * ε := by
        have hεsq : ε ^ 2 ≤ ε / 2 := by nlinarith
        nlinarith
      have h1 : solCost (x'.toInstance hx') (algBig x') ≤ (1 + δ) * ((1 + 187 * ε) * opt I) :=
        hS'_cost.trans (mul_le_mul_of_nonneg_left hcoarse (by positivity))
      nlinarith
  · push Not at hε1
    by_cases hε_le1 : ε ≤ 1
    · obtain ⟨algTSP, halgTSP_pt, halgTSP_spec⟩ := euclidean_tsp_ptas one_pos
      refine ⟨algGreedyITP algTSP, computableInPolyTime_algGreedyITP halgTSP_pt, ?_⟩
      intro x hx hP
      exact algGreedyITP_spec hε1 hε_le1
        (fun y hy hY => by
          obtain ⟨h1, h2, h3⟩ := halgTSP_spec y hy hY
          exact ⟨h1, h2, by linarith⟩)
        x hx (hP hx).1
    · push Not at hε_le1
      refine ⟨fun _ => [],
        ComputableInPolyTime.const (encIn := encCVRPInput) (encOut := encCVRPSolution) [], ?_⟩
      intro x hx hP
      set I := x.toInstance hx
      have hn0 : I.n = 0 := by
        by_contra hne0
        have hpos : 0 < I.n := Nat.pos_of_ne_zero hne0
        obtain ⟨hDmin, hDmax⟩ := (hP hx).1 hpos
        have hC_lt1 : boundedDistConst ε < 1 := by
          rw [boundedDistConst_eq]
          exact Real.rpow_lt_one (by positivity) ((div_lt_one hε).mpr hε_le1) (by positivity)
        have hle := I.minDist_le_maxDist hpos
        nlinarith
      refine ⟨⟨(fun _ h => nomatch h), by simp [hn0], (fun _ h => nomatch h)⟩, ?_⟩
      rw [solCost_nil]; exact mul_nonneg (by linarith) (opt_nonneg I)

end Papers.arxiv_2209_05520
