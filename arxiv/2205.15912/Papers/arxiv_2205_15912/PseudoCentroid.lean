module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15912.PseudoCentroidStep

import CslibFrontier.Probability.PMF.Bind
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Part 1b): `GET-PSEUDO-CENTROID` and Lemma `pseudo-centroid-thm`

This module completes the formalization of Algorithm `GET-PSEUDO-CENTROID` (Section 5, L362–L415)
and proves Lemma `pseudo-centroid-thm` (Section 5, L417–L482) of *Efficient Algorithms for Sorting
in Trees* (`arXiv:2205.15912`), unconditionally under standard Lean axioms:

- **`getPseudoCentroidIterProg`** and **`getPseudoCentroidProg`**: randomized Las Vegas loop
  (falling back to `GET-CENTROID` when `n < pseudoCentroidThreshold`, matching Section 5, L344).
- **`getPseudoCentroidProg_spec`**: probability-1 termination, pseudo-centroid validity, and
  worst-case expected time and query complexity at most `448 * d * n` (`O(dn)`).
-/

public section

namespace Papers.arxiv_2205_15912

open scoped ENNReal BigOperators unitInterval
open Cslib Cslib.Probability.PMF

/-! ## 1. Randomized Loop Definition -/

section Defs

/-- One randomized iteration of `GET-PSEUDO-CENTROID` for `n ≥ pseudoCentroidThreshold`. -/
noncomputable def getPseudoCentroidIterProg {α : Type} [DecidableEq α] (xs : List α)
    (hne : xs ≠ []) : RandProg α (α × Bool) :=
  let p := sampleProb xs.length
  let μV : PMF (Fin xs.length → Bool) := pi fun _ ↦ coin p
  let μX : PMF (Fin xs.length) := uniformIndexPMF xs hne
  let μZ : PMF (Fin xs.length → Bool) := pi fun _ ↦ coin p
  RandProg.sample (prod3PMF μV μX μZ) fun s ↦
    RandProg.ofFreeM (getPseudoCentroidStepProg xs s.1 s.2.1 s.2.2)

/-- **Algorithm `GET-PSEUDO-CENTROID` (Section 5, L362–L415)**: finds a pseudo-centroid of a
single-rooted tree `H` in expected `O(dn)` time and queries (falling back to `GET-CENTROID` for
`n < pseudoCentroidThreshold`, as noted in Section 5, L344). -/
noncomputable def getPseudoCentroidProg {α : Type} [DecidableEq α] (xs : List α)
    (hne : xs ≠ []) : RandProg α α :=
  if pseudoCentroidThreshold ≤ xs.length then
    RandProg.repeatUntil (getPseudoCentroidIterProg xs hne) RandProg.pure
  else
    getCentroidProg xs hne

end Defs

/-! ## 2. Per-Iteration Success Probability (`≥ 1 / 8`, L423–L465) -/

section Analysis

private theorem pseudoCentroid_succProb_ge {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (hT : IsTreePoset α) {xs : List α} (hSR : SingleRooted xs.toFinset)
    (hnd : xs.Nodup) (hne : xs ≠ []) (hbig : pseudoCentroidThreshold ≤ xs.length) :
    (1 / 8 : ℝ≥0∞) ≤ loopSuccProb (evalDist compOracleFn (getPseudoCentroidIterProg xs hne)) := by
  classical
  set H := xs.toFinset
  have hlen_xs : xs.length = H.card := (List.toFinset_card_of_nodup hnd).symm
  have hHpos : 1 ≤ H.card := Finset.card_pos.mpr hSR.nonempty
  have hHbig : pseudoCentroidThreshold ≤ H.card := hlen_xs ▸ hbig
  set p : I := sampleProb xs.length
  have hp_val : (p : ℝ) = 1 / Real.log (H.card : ℝ) := by
    dsimp only [p]; rw [sampleProb_val hbig, hlen_xs]
  have hlog2 : 2 ≤ Real.log (H.card : ℝ) := two_le_log_of_ge_threshold hHbig
  have hlog_pos : 0 < Real.log (H.card : ℝ) := by linarith
  have hp_pos : 0 < (p : ℝ) := by rw [hp_val]; positivity
  have hp_half : (p : ℝ) ≤ 1 / 2 := sampleProb_le_half xs.length
  set μV : PMF (Fin xs.length → Bool) := pi fun _ ↦ coin p
  set μX : PMF (Fin xs.length) := uniformIndexPMF xs hne
  set μZ : PMF (Fin xs.length → Bool) := pi fun _ ↦ coin p
  obtain ⟨r, hrH, hrTop⟩ := singleRooted_iff_exists_top.mp hSR
  obtain ⟨c, hcCent, _⟩ := existsUnique_centroid hT hSR
  let E1 : Fin xs.length → Prop := fun idxX ↦ xs[idxX.1]'idxX.2 ≤ c
  let fV : (Fin xs.length → Bool) → α → ℕ := fun v u ↦
    (subtree (selectMask xs v).toFinset u).card
  let E2 : (Fin xs.length → Bool) → Prop := fun v ↦
    estSizeGe xs.length (p : ℝ) (fV v c) = true
  let E3 : (Fin xs.length → Bool) → Prop := fun v ↦
    ∀ u ∈ H, (fV v u : ℝ) < ((subtree H u).card : ℝ) * (p : ℝ) +
      (H.card : ℝ) * (p : ℝ) / 10
  have hgood_ok : ∀ (v : Fin xs.length → Bool) (idxX : Fin xs.length)
      (z : Fin xs.length → Bool), E1 idxX → E2 v → E3 v →
      ((getPseudoCentroidStepProg xs v idxX z).eval
        (TimedCompQuery.oracleOf compOracleFn)).2 = true := by
    intro v idxX z hE1 hE2 hE3
    have hAn := getPseudoCentroidStepProg_analysis hT hSR hnd rfl v idxX z
    rw [hAn.1]
    have hfcr : fV v c ≤ fV v r := Finset.card_le_card (subtree_mono (hrTop c hcCent.1))
    have hroot_ge : estSizeGe xs.length (p : ℝ) (fV v r) = true :=
      estSizeGe_mono hp_pos hfcr hE2
    obtain ⟨a, ha, hres1, ha_true, ha_false, _⟩ := (hAn.2 r hrTop hrH).1 hroot_ge
    rw [hres1]
    set Y := ((partitionAncestorsProg (xs[idxX.1]'idxX.2) xs).eval
      (TimedCompQuery.oracleOf compOracleFn)).1
    set Ysorted := (sortChainDescProg Y).eval (TimedCompQuery.oracleOf compOracleFn)
    have hndY : Y.Nodup := (nodup_eval_partitionAncestorsProg _ hnd).1
    have hYmem : ∀ y, y ∈ Y ↔ y ∈ H ∧ xs[idxX.1]'idxX.2 ≤ y := fun y ↦ by
      simp only [Y, mem_eval_partitionAncestorsProg_fst, H, List.mem_toFinset]
    have hYchain : ∀ a' ∈ Y, ∀ b' ∈ Y, a' ≤ b' ∨ b' ≤ a' := fun a' ha' b' hb' ↦
      hT.le_ancestors_comparable ((hYmem a').mp ha').2 ((hYmem b').mp hb').2
    have hYperm : Ysorted.Perm Y := eval_sortChainDescProg_perm compOracleFn Y
    have hYpw : Ysorted.Pairwise (fun a' b' ↦ b' < a') :=
      eval_sortChainDescProg_strictPairwise hndY hYchain
    have hcIn : c ∈ Ysorted := hYperm.mem_iff.mpr ((hYmem c).mpr ⟨hcCent.1, hE1⟩)
    obtain ⟨kc, hkc, hkcEq⟩ := List.getElem_of_mem hcIn
    have hkc_le_a : kc ≤ a := by
      by_contra hlt
      push Not at hlt
      have hf := ha_false kc hkc hlt
      rw [hkcEq, hE2] at hf
      exact Bool.noConfusion hf
    rcases eq_or_lt_of_le hkc_le_a with rfl | hlt_kc
    · rw [hkcEq]; exact hcCent.isPseudoCentroid
    · have htH : Ysorted[a] ∈ H := ((hYmem _).mp (hYperm.mem_iff.mp (List.getElem_mem ha))).1
      have ht_lt_c : Ysorted[a] < c :=
        hkcEq ▸ (List.pairwise_iff_getElem.mp hYpw) kc a hkc ha hlt_kc
      have hlt_half := card_subtree_lt_half_of_lt_pseudoCentroid hT hcCent.isPseudoCentroid
        htH ht_lt_c
      have hEst : (H.card : ℝ) / 2 - 1 / (p : ℝ) ≤ (fV v Ysorted[a] : ℝ) / (p : ℝ) := by
        rw [← hlen_xs]; exact (estSizeGe_eq_true_iff _ _ _).mp ha_true
      have hErr : (fV v Ysorted[a] : ℝ) < ((subtree H Ysorted[a]).card : ℝ) * (p : ℝ) +
          (H.card : ℝ) * (p : ℝ) / 10 := hE3 Ysorted[a] htH
      have hErrDiv : (fV v Ysorted[a] : ℝ) / (p : ℝ) <
          ((subtree H Ysorted[a]).card : ℝ) + (H.card : ℝ) / 10 := by
        rw [div_lt_iff₀ hp_pos]; linarith
      have hSizeIneq := pseudoCentroid_size_ineq hHbig
      have h1divp : 1 / (p : ℝ) = Real.log (H.card : ℝ) := by rw [hp_val, one_div_one_div]
      have hSge : H.card ≤ 4 * (subtree H Ysorted[a]).card := by
        have : (H.card : ℝ) ≤ 4 * ((subtree H Ysorted[a]).card : ℝ) := by linarith
        exact_mod_cast this
      refine ⟨htH, hSge, fun ch hch ↦ ?_⟩
      have hch_le := Finset.card_le_card (subtree_mono (H := H) (mem_children_iff.mp hch).2.2.1.le)
      dsimp only [Ysorted, Y] at hlt_half
      omega
  have hP1 : (1 / 2 : ℝ) ≤ ∑ idxX : Fin xs.length, if E1 idxX then (μX idxX).toReal else 0 := by
    let S1 : Finset (Fin xs.length) := Finset.univ.filter fun idxX ↦ E1 idxX
    have hS1card : S1.card = (subtree H c).card := by
      refine Finset.card_bij (fun (i : Fin xs.length) _ ↦ xs[i.1]'i.2) ?_ ?_ ?_
      · intro i hi
        have hiH : xs[i.1]'i.2 ∈ H := List.mem_toFinset.mpr (List.getElem_mem i.2)
        exact mem_subtree.mpr ⟨hiH, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
      · intro y hy
        have hyxs : y ∈ xs := List.mem_toFinset.mp (mem_subtree.mp hy).1
        obtain ⟨j, hj, hjEq⟩ := List.getElem_of_mem hyxs
        refine ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hjEq⟩
        exact show xs[j]'hj ≤ c from hjEq.symm ▸ (mem_subtree.mp hy).2
    rw [← Finset.sum_filter]
    have hval : ∀ i ∈ S1, (μX i).toReal = ((H.card : ℝ))⁻¹ := fun i _ ↦ by
      simp [μX, uniformIndexPMF_apply, hlen_xs]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul, hS1card]
    have hHposR : (0 : ℝ) < H.card := by exact_mod_cast hHpos
    have hc2 : (H.card : ℝ) ≤ 2 * ((subtree H c).card : ℝ) := by exact_mod_cast hcCent.2.1
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num) hHposR]
    linarith
  have hP2_fail : (∑ v : Fin xs.length → Bool, if ¬ E2 v then (μV v).toReal else 0) ≤ 1 / 2 := by
    let Sc := subtree H c
    let eSc : Fin Sc.card ≃ Sc :=
      ((Fintype.equivFin Sc).trans (finCongr (Fintype.card_coe Sc))).symm
    let embC : Fin Sc.card ↪ Fin xs.length :=
      { toFun := fun k ↦
          have hmem : (eSc k).1 ∈ xs := List.mem_toFinset.mp (mem_subtree.mp (eSc k).2).1
          ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩
        inj' := fun k₁ k₂ heq ↦ by
          have h1 := (List.getElem_of_mem (List.mem_toFinset.mp
            (mem_subtree.mp (eSc k₁).2).1)).choose_spec.choose_spec
          have h2 := (List.getElem_of_mem (List.mem_toFinset.mp
            (mem_subtree.mp (eSc k₂).2).1)).choose_spec.choose_spec
          have hval : (eSc k₁).1 = (eSc k₂).1 := by
            rw [← h1, ← h2]
            exact congrArg (fun j : Fin xs.length ↦ xs[j.1]'j.2) heq
          exact eSc.injective (Subtype.ext hval) }
    have hembC : ∀ k : Fin Sc.card, xs[(embC k).1]'(embC k).2 = (eSc k).1 := fun k ↦
      (List.getElem_of_mem (List.mem_toFinset.mp
        (mem_subtree.mp (eSc k).2).1)).choose_spec.choose_spec
    have hfV_c : ∀ v : Fin xs.length → Bool,
        fV v c = (Finset.univ.filter fun k : Fin Sc.card ↦ v (embC k) = true).card := by
      intro v
      dsimp only [fV]
      refine Finset.card_bij (fun y hy ↦ eSc.symm ⟨y, ?_⟩) ?_ ?_ ?_
      · obtain ⟨hyV, hyc⟩ := mem_subtree.mp hy
        obtain ⟨i, _, hiEq⟩ := (mem_selectMask xs v y).mp (List.mem_toFinset.mp hyV)
        exact mem_subtree.mpr ⟨List.mem_toFinset.mpr (hiEq ▸ List.getElem_mem i.2), hyc⟩
      · intro y hy
        obtain ⟨hyV, hyc⟩ := mem_subtree.mp hy
        obtain ⟨i, hvi, hiEq⟩ := (mem_selectMask xs v y).mp (List.mem_toFinset.mp hyV)
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        set k := eSc.symm ⟨y, mem_subtree.mpr
          ⟨List.mem_toFinset.mpr (hiEq ▸ List.getElem_mem i.2), hyc⟩⟩
        have hxs_eq : xs[(embC k).1]'(embC k).2 = xs[i.1]'i.2 := by
          rw [hembC k]
          simp [k, hiEq]
        have hfin_eq : embC k = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hxs_eq)
        rw [hfin_eq]; exact hvi
      · intro y₁ _ y₂ _ heq
        have := congrArg (fun k ↦ (eSc k).1) heq
        simpa using this
      · intro k hk
        have hvk := (Finset.mem_filter.mp hk).2
        have hyV : (eSc k).1 ∈ (selectMask xs v).toFinset := by
          rw [List.mem_toFinset, mem_selectMask]
          exact ⟨embC k, hvk, hembC k⟩
        exact ⟨(eSc k).1, mem_subtree.mpr ⟨hyV, (mem_subtree.mp (eSc k).2).2⟩, by simp⟩
    have hfloor_imp : ∀ v : Fin xs.length → Bool,
        Nat.floor ((Sc.card : ℝ) * (p : ℝ)) ≤ fV v c → E2 v := by
      intro v hge
      dsimp only [E2]
      rw [estSizeGe_eq_true_iff, hlen_xs]
      have hfl : (Sc.card : ℝ) * (p : ℝ) - 1 < (Nat.floor ((Sc.card : ℝ) * (p : ℝ)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hSc2 : (H.card : ℝ) / 2 ≤ (Sc.card : ℝ) := by
        have : (H.card : ℝ) ≤ 2 * (Sc.card : ℝ) := by exact_mod_cast hcCent.2.1
        linarith
      have hfgeR : (Nat.floor ((Sc.card : ℝ) * (p : ℝ)) : ℝ) ≤ (fV v c : ℝ) := by exact_mod_cast hge
      have h1 : (H.card : ℝ) * (p : ℝ) / 2 - 1 ≤ (fV v c : ℝ) := by nlinarith
      rw [le_div_iff₀ hp_pos]
      have h2 : ((H.card : ℝ) / 2 - 1 / (p : ℝ)) * (p : ℝ) = (H.card : ℝ) * (p : ℝ) / 2 - 1 := by
        field_simp [hp_pos.ne']
      linarith
    have hle_lt : (∑ v : Fin xs.length → Bool, if ¬ E2 v then (μV v).toReal else 0) ≤
        ∑ v : Fin xs.length → Bool, (μV v).toReal *
          (if (Finset.univ.filter fun k : Fin Sc.card ↦ v (embC k) = true).card <
              Nat.floor ((Sc.card : ℝ) * (p : ℝ)) then (1 : ℝ) else 0) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hE2v : E2 v
      · simp only [hE2v, not_true_eq_false, ↓reduceIte]
        split_ifs <;> positivity
      · have hlt : (Finset.univ.filter fun k : Fin Sc.card ↦ v (embC k) = true).card <
            Nat.floor ((Sc.card : ℝ) * (p : ℝ)) := by
          rw [← hfV_c v]
          by_contra hnot
          exact hE2v (hfloor_imp v (Nat.le_of_not_lt hnot))
        simp [hE2v, hlt]
    have hmarg := sum_pi_coin_comp_emb embC p (fun w ↦
      if (Finset.univ.filter fun k : Fin Sc.card ↦ w k = true).card <
          Nat.floor ((Sc.card : ℝ) * (p : ℝ)) then (1 : ℝ) else 0)
    have hbin := binomial_ge_floor_mul_ge_half Sc.card p hp_half
    rw [toOuterMeasure_toReal_eq_sum] at hbin
    have htot_w : (∑ w : Fin Sc.card → Bool, ((pi fun _ : Fin Sc.card ↦ coin p) w).toReal) = 1 :=
      sum_toReal _
    have hcomp_sum :
        (∑ w : Fin Sc.card → Bool,
          if (Finset.univ.filter fun k : Fin Sc.card ↦ w k = true).card <
              Nat.floor ((Sc.card : ℝ) * (p : ℝ))
          then ((pi fun _ : Fin Sc.card ↦ coin p) w).toReal else 0) +
        (∑ w : Fin Sc.card → Bool,
          if Nat.floor ((Sc.card : ℝ) * (p : ℝ)) ≤
              (Finset.univ.filter fun k : Fin Sc.card ↦ w k = true).card
          then ((pi fun _ : Fin Sc.card ↦ coin p) w).toReal else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← htot_w]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hlt : (Finset.univ.filter fun k : Fin Sc.card ↦ w k = true).card <
          Nat.floor ((Sc.card : ℝ) * (p : ℝ))
      · have hnot : ¬ Nat.floor ((Sc.card : ℝ) * (p : ℝ)) ≤
            (Finset.univ.filter fun k : Fin Sc.card ↦ w k = true).card := not_le_of_gt hlt
        simp [hlt, hnot]
      · have hge : Nat.floor ((Sc.card : ℝ) * (p : ℝ)) ≤
            (Finset.univ.filter fun k : Fin Sc.card ↦ w k = true).card := Nat.le_of_not_lt hlt
        simp [hlt, hge]
    have hsum_eq : (∑ w : Fin Sc.card → Bool, ((pi fun _ : Fin Sc.card ↦ coin p) w).toReal *
        if (Finset.univ.filter fun k : Fin Sc.card ↦ w k = true).card <
            Nat.floor ((Sc.card : ℝ) * (p : ℝ)) then (1 : ℝ) else 0) =
        ∑ w : Fin Sc.card → Bool,
          if (Finset.univ.filter fun k : Fin Sc.card ↦ w k = true).card <
              Nat.floor ((Sc.card : ℝ) * (p : ℝ))
          then ((pi fun _ : Fin Sc.card ↦ coin p) w).toReal else 0 :=
      Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
    calc (∑ v : Fin xs.length → Bool, if ¬ E2 v then (μV v).toReal else 0)
        ≤ _ := hle_lt
      _ = _ := hmarg
      _ = _ := hsum_eq
      _ ≤ 1 / 2 := by linarith
  have hP3_fail : (∑ v : Fin xs.length → Bool, if ¬ E3 v then (μV v).toReal else 0) ≤ 1 / 4 := by
    let embH : H ↪ Fin xs.length :=
      { toFun := fun u ↦
          have hmem : u.1 ∈ xs := List.mem_toFinset.mp u.2
          ⟨(List.getElem_of_mem hmem).choose, (List.getElem_of_mem hmem).choose_spec.choose⟩
        inj' := fun u₁ u₂ heq ↦ by
          have h1 := (List.getElem_of_mem (List.mem_toFinset.mp u₁.2)).choose_spec.choose_spec
          have h2 := (List.getElem_of_mem (List.mem_toFinset.mp u₂.2)).choose_spec.choose_spec
          exact Subtype.ext (by
            rw [← h1, ← h2]
            exact congrArg (fun j : Fin xs.length ↦ xs[j.1]'j.2) heq) }
    have hembH : ∀ u : H, xs[(embH u).1]'(embH u).2 = u.1 := fun u ↦
      (List.getElem_of_mem (List.mem_toFinset.mp u.2)).choose_spec.choose_spec
    have hper_u : ∀ u ∈ H,
        (∑ v : Fin xs.length → Bool,
          if ((subtree H u).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤ (fV v u : ℝ)
          then (μV v).toReal else 0) ≤
        Real.exp (-((H.card : ℝ) / (300 * Real.log (H.card : ℝ)))) := by
      intro u huH
      have hfV_u : ∀ v : Fin xs.length → Bool,
          fV v u = ((subtree H u).attach.filter fun y ↦
            v (embH ⟨y.1, subtree_subset y.2⟩) = true).card := by
        intro v
        dsimp only [fV]
        refine Finset.card_bij (fun y hy ↦ ⟨y, ?_⟩) ?_ ?_ ?_
        · obtain ⟨hyV, hyu⟩ := mem_subtree.mp hy
          obtain ⟨i, _, hiEq⟩ := (mem_selectMask xs v y).mp (List.mem_toFinset.mp hyV)
          exact mem_subtree.mpr ⟨List.mem_toFinset.mpr (hiEq ▸ List.getElem_mem i.2), hyu⟩
        · intro y hy
          obtain ⟨hyV, hyu⟩ := mem_subtree.mp hy
          obtain ⟨i, hvi, hiEq⟩ := (mem_selectMask xs v y).mp (List.mem_toFinset.mp hyV)
          refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
          have hyH : y ∈ H := List.mem_toFinset.mpr (hiEq ▸ List.getElem_mem i.2)
          have hfin : embH ⟨y, hyH⟩ = i :=
            Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp ((hembH ⟨y, hyH⟩).trans hiEq.symm))
          rw [hfin]; exact hvi
        · intro y₁ _ y₂ _ heq; exact congrArg Subtype.val heq
        · intro y hy
          have hvy := (Finset.mem_filter.mp hy).2
          have hyH : y.1 ∈ H := subtree_subset y.2
          have hyV : y.1 ∈ (selectMask xs v).toFinset := by
            rw [List.mem_toFinset, mem_selectMask]
            exact ⟨embH ⟨y.1, hyH⟩, hvy, hembH ⟨y.1, hyH⟩⟩
          exact ⟨y.1, mem_subtree.mpr ⟨hyV, (mem_subtree.mp y.2).2⟩, rfl⟩
      have hch := chernoff_subtree_sample_le (subtree_subset (H := H) (t := u))
        ⟨u, self_mem_subtree huH⟩ p hp_pos
      rw [toOuterMeasure_toReal_eq_sum] at hch
      have hmarg := sum_pi_coin_comp_emb embH p (fun w ↦
        if ((subtree H u).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤
            (((subtree H u).attach.filter fun y ↦ w ⟨y.1, subtree_subset y.2⟩ = true).card : ℝ)
        then (1 : ℝ) else 0)
      have hL_eq : (∑ v : Fin xs.length → Bool,
          if ((subtree H u).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤ (fV v u : ℝ)
          then (μV v).toReal else 0) =
          ∑ v : Fin xs.length → Bool, (μV v).toReal *
            if ((subtree H u).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤
              (((subtree H u).attach.filter fun y ↦
                v (embH ⟨y.1, subtree_subset y.2⟩) = true).card : ℝ)
            then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hfV_u v]; split_ifs <;> ring
      have hR_eq : (∑ w : H → Bool, ((pi fun _ : H ↦ coin p) w).toReal *
          if ((subtree H u).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤
            (((subtree H u).attach.filter fun y ↦ w ⟨y.1, subtree_subset y.2⟩ = true).card : ℝ)
          then (1 : ℝ) else 0) =
          ∑ w : H → Bool,
            if ((subtree H u).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤
              (((subtree H u).attach.filter fun y ↦ w ⟨y.1, subtree_subset y.2⟩ = true).card : ℝ)
            then ((pi fun _ : H ↦ coin p) w).toReal else 0 :=
        Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> ring
      have hexp_eq : -((H.card : ℝ) * (p : ℝ) / 300) =
          -((H.card : ℝ) / (300 * Real.log (H.card : ℝ))) := by rw [hp_val]; ring
      rw [hL_eq, hmarg, hR_eq, ← hexp_eq]
      exact hch
    have hunion : (∑ v : Fin xs.length → Bool, if ¬ E3 v then (μV v).toReal else 0) ≤
        ∑ u ∈ H, ∑ v : Fin xs.length → Bool,
          if ((subtree H u).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤ (fV v u : ℝ)
          then (μV v).toReal else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases hE3v : E3 v
      · simp only [hE3v, not_true_eq_false, ↓reduceIte]
        exact Finset.sum_nonneg fun u _ ↦ by split_ifs <;> positivity
      · rw [ite_eq_left hE3v]
        dsimp only [E3] at hE3v
        push Not at hE3v
        obtain ⟨u₀, hu₀H, hbad⟩ := hE3v
        have h1 : (μV v).toReal =
            if ((subtree H u₀).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤ (fV v u₀ : ℝ)
            then (μV v).toReal else 0 := (ite_eq_left hbad).symm
        conv_lhs => rw [h1]
        exact Finset.single_le_sum
          (f := fun u ↦
            if ((subtree H u).card : ℝ) * (p : ℝ) + (H.card : ℝ) * (p : ℝ) / 10 ≤ (fV v u : ℝ)
            then (μV v).toReal else 0)
          (fun u _ ↦ by split_ifs <;> positivity) hu₀H
    calc (∑ v : Fin xs.length → Bool, if ¬ E3 v then (μV v).toReal else 0)
        ≤ _ := hunion
      _ ≤ ∑ _u ∈ H, Real.exp (-((H.card : ℝ) / (300 * Real.log (H.card : ℝ)))) :=
          Finset.sum_le_sum hper_u
      _ = (H.card : ℝ) * Real.exp (-((H.card : ℝ) / (300 * Real.log (H.card : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 4 := union_bound_exp_le_quarter hHbig
  have hP23 : (1 / 4 : ℝ) ≤
      ∑ v : Fin xs.length → Bool, if E2 v ∧ E3 v then (μV v).toReal else 0 := by
    have htot : (∑ v : Fin xs.length → Bool, (μV v).toReal) = 1 := sum_toReal μV
    have hsplit : (∑ v : Fin xs.length → Bool, (μV v).toReal) ≤
        (∑ v : Fin xs.length → Bool, if E2 v ∧ E3 v then (μV v).toReal else 0) +
        (∑ v : Fin xs.length → Bool, if ¬ E2 v then (μV v).toReal else 0) +
        (∑ v : Fin xs.length → Bool, if ¬ E3 v then (μV v).toReal else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases h2 : E2 v <;> by_cases h3 : E3 v <;> simp [h2, h3]
    linarith
  rw [getPseudoCentroidIterProg, loopSuccProb_sample_ofFreeM]
  have h8_eq : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hreal_prod : (1 / 8 : ℝ) ≤
      ∑ s : (Fin xs.length → Bool) × Fin xs.length × (Fin xs.length → Bool),
        if E1 s.2.1 ∧ E2 s.1 ∧ E3 s.1 then (prod3PMF μV μX μZ s).toReal else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, prod3PMF_apply, ENNReal.toReal_mul]
    have hfac : (∑ v : Fin xs.length → Bool, ∑ idxX : Fin xs.length,
        ∑ z : Fin xs.length → Bool,
          if E1 idxX ∧ E2 v ∧ E3 v then (μV v).toReal * (μX idxX).toReal * (μZ z).toReal
          else 0) =
        (∑ v : Fin xs.length → Bool, if E2 v ∧ E3 v then (μV v).toReal else 0) *
          (∑ idxX : Fin xs.length, if E1 idxX then (μX idxX).toReal else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : E2 v ∧ E3 v
      · rw [ite_eq_left hv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idxX _ ↦ ?_
        by_cases hx : E1 idxX
        · simp only [hx, hv, and_self, ↓reduceIte, ← Finset.mul_sum, sum_toReal, mul_one]
        · simp [hx]
      · rw [ite_eq_right hv, zero_mul]
        refine Finset.sum_eq_zero fun idxX _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
        exact ite_eq_right fun h ↦ hv h.2
    rw [hfac]
    nlinarith
  calc (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := h8_eq
    _ ≤ ENNReal.ofReal (∑ s : (Fin xs.length → Bool) × Fin xs.length × (Fin xs.length → Bool),
          if E1 s.2.1 ∧ E2 s.1 ∧ E3 s.1 then (prod3PMF μV μX μZ s).toReal else 0) :=
        ENNReal.ofReal_le_ofReal hreal_prod
    _ = ∑ s : (Fin xs.length → Bool) × Fin xs.length × (Fin xs.length → Bool),
          if E1 s.2.1 ∧ E2 s.1 ∧ E3 s.1 then prod3PMF μV μX μZ s else 0 := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ by split_ifs <;> positivity)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : E1 s.2.1 ∧ E2 s.1 ∧ E3 s.1
        · rw [ite_eq_left hs, ite_eq_left hs, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
        · simp [hs]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        by_cases hs : E1 s.2.1 ∧ E2 s.1 ∧ E3 s.1
        · rw [ite_eq_left hs, ite_eq_left (hgood_ok s.1 s.2.1 s.2.2 hs.1 hs.2.1 hs.2.2)]
        · simp [hs]

/-! ## 3. Expected Per-Iteration Time Bound (`≤ 23 * d * n`, L467–L480) -/

private theorem pseudoCentroid_iterTime_le {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (hT : IsTreePoset α) {xs : List α} (hSR : SingleRooted xs.toFinset)
    (hnd : xs.Nodup) (hne : xs ≠ []) (hbig : pseudoCentroidThreshold ≤ xs.length) :
    expectedTime compOracleFn (getPseudoCentroidIterProg xs hne) ≤
      ENNReal.ofReal (23 * (maxTreeDeg xs.toFinset : ℝ) * xs.toFinset.card) := by
  classical
  set H := xs.toFinset
  have hlen_xs : xs.length = H.card := (List.toFinset_card_of_nodup hnd).symm
  have hHpos : 1 ≤ H.card := Finset.card_pos.mpr hSR.nonempty
  have hdpos : 1 ≤ maxTreeDeg H := hSR.maxTreeDeg_pos
  have hHbig : pseudoCentroidThreshold ≤ H.card := hlen_xs ▸ hbig
  set p : I := sampleProb xs.length
  have hp_val : (p : ℝ) = 1 / Real.log (H.card : ℝ) := by
    dsimp only [p]; rw [sampleProb_val hbig, hlen_xs]
  have hlog2 : 2 ≤ Real.log (H.card : ℝ) := two_le_log_of_ge_threshold hHbig
  have hlog_pos : 0 < Real.log (H.card : ℝ) := by linarith
  have hp_pos : 0 < (p : ℝ) := by rw [hp_val]; positivity
  set μV : PMF (Fin xs.length → Bool) := pi fun _ ↦ coin p
  set μX : PMF (Fin xs.length) := uniformIndexPMF xs hne
  set μZ : PMF (Fin xs.length → Bool) := pi fun _ ↦ coin p
  obtain ⟨r, hrH, hrTop⟩ := singleRooted_iff_exists_top.mp hSR
  let fV : (Fin xs.length → Bool) → α → ℕ := fun v u ↦
    (subtree (selectMask xs v).toFinset u).card
  let Cbase : ℝ := (2 * (maxTreeDeg H : ℝ) + 9) * H.card
  let Cclog : ℝ := (Nat.clog 2 H.card : ℝ)
  let Clog1 : ℝ := (Nat.log 2 H.card : ℝ) + 1
  have hCclog_nn : 0 ≤ Cclog := Nat.cast_nonneg _
  have hinner : ∀ (v : Fin xs.length → Bool) (idxX : Fin xs.length),
      (∑ z : Fin xs.length → Bool,
        (μZ z).toReal *
          (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ)) ≤
      Cbase + (1 + (H.card : ℝ) * (p : ℝ)) * Cclog +
        2 * ((Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card : ℝ) * Clog1 +
        (1 + 2 / (p : ℝ)) * Cclog := by
    intro v idxX
    let Cv : ℝ := 2 * ((Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card : ℝ) * Clog1
    have hEz_card : (∑ z : Fin xs.length → Bool, (μZ z).toReal *
        ((Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card : ℝ)) =
        (H.card : ℝ) * (p : ℝ) := by
      simpa [μZ, Fintype.card_fin, hlen_xs] using expected_sample_card_eq (ι := Fin xs.length) p
    have hEz_one : (∑ z : Fin xs.length → Bool, (μZ z).toReal) = 1 := sum_toReal μZ
    have hEz_lin : (∑ z : Fin xs.length → Bool, (μZ z).toReal *
        (Cbase + (1 + ((Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card : ℝ)) * Cclog +
          Cv)) =
        Cbase + (1 + (H.card : ℝ) * (p : ℝ)) * Cclog + Cv := by
      have hrew : ∀ z : Fin xs.length → Bool,
          (μZ z).toReal *
            (Cbase + (1 + ((Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card : ℝ)) *
              Cclog + Cv) =
          (μZ z).toReal * (Cbase + Cclog + Cv) +
            ((μZ z).toReal * ((Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card : ℝ)) *
              Cclog := fun z ↦ by ring
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hEz_one, hEz_card]
      ring
    by_cases hrg : estSizeGe xs.length (p : ℝ) (fV v r) = true
    · set Y := ((partitionAncestorsProg (xs[idxX.1]'idxX.2) xs).eval
        (TimedCompQuery.oracleOf compOracleFn)).1
      set Ysorted := (sortChainDescProg Y).eval (TimedCompQuery.oracleOf compOracleFn)
      have hndY : Y.Nodup := (nodup_eval_partitionAncestorsProg _ hnd).1
      have hYperm : Ysorted.Perm Y := eval_sortChainDescProg_perm compOracleFn Y
      have hndYs : Ysorted.Nodup := hYperm.nodup_iff.mpr hndY
      have hYs_sub_xs : ∀ y ∈ Ysorted, y ∈ xs := fun y hy ↦
        ((mem_eval_partitionAncestorsProg_fst _ _ _).mp (hYperm.mem_iff.mp hy)).1
      let embY : Fin Ysorted.length ↪ Fin xs.length :=
        { toFun := fun k ↦
            have hm := hYs_sub_xs (Ysorted[k.1]'k.2) (List.getElem_mem k.2)
            ⟨(List.getElem_of_mem hm).choose, (List.getElem_of_mem hm).choose_spec.choose⟩
          inj' := fun k₁ k₂ heq ↦ by
            have h1 := (List.getElem_of_mem
              (hYs_sub_xs _ (List.getElem_mem k₁.2))).choose_spec.choose_spec
            have h2 := (List.getElem_of_mem
              (hYs_sub_xs _ (List.getElem_mem k₂.2))).choose_spec.choose_spec
            have hyEq : Ysorted[k₁.1]'k₁.2 = Ysorted[k₂.1]'k₂.2 := by
              rw [← h1, ← h2]
              exact congrArg (fun j : Fin xs.length ↦ xs[j.1]'j.2) heq
            exact Fin.ext ((List.Nodup.getElem_inj_iff hndYs).mp hyEq) }
      have hembY : ∀ k : Fin Ysorted.length,
          xs[(embY k).1]'(embY k).2 = Ysorted[k.1]'k.2 := fun k ↦
        (List.getElem_of_mem (hYs_sub_xs _ (List.getElem_mem k.2))).choose_spec.choose_spec
      have hAn0 := getPseudoCentroidStepProg_analysis hT hSR hnd rfl v idxX (fun _ ↦ false)
      obtain ⟨a, ha, _, ha_tr, ha_fl, _⟩ := (hAn0.2 r hrTop hrH).1 hrg
      have hpt_z : ∀ z : Fin xs.length → Bool,
          (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ) ≤
          (Cbase + (1 + ((Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card : ℝ)) *
              Cclog + Cv) +
            ((1 + leftGap Ysorted.length a (fun k ↦ z (embY k)) +
              rightGap Ysorted.length a (fun k ↦ z (embY k)) : ℕ) : ℝ) * Cclog := by
        intro z
        have hAnz := getPseudoCentroidStepProg_analysis hT hSR hnd rfl v idxX z
        obtain ⟨az, haz, _, haz_tr, haz_fl, hcostz⟩ := (hAnz.2 r hrTop hrH).1 hrg
        have haz_eq : az = a := by
          rcases lt_trichotomy az a with h | h | h
          · have := haz_fl a ha h
            rw [ha_tr] at this; exact Bool.noConfusion this
          · exact h
          · have := ha_fl az haz h
            rw [haz_tr] at this; exact Bool.noConfusion this
        have hcz := hcostz embY hembY
        rw [haz_eq] at hcz
        have hczR : (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ) ≤
            (((2 * maxTreeDeg H + 9) * H.card +
              (1 + (Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card) *
                Nat.clog 2 H.card +
              2 * (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card *
                (Nat.log 2 H.card + 1) +
              (1 + leftGap Ysorted.length a (fun k ↦ z (embY k)) +
                rightGap Ysorted.length a (fun k ↦ z (embY k))) * Nat.clog 2 H.card : ℕ) : ℝ) := by
          exact_mod_cast hcz
        simpa [Cbase, Cclog, Clog1, Cv, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
          Nat.cast_ofNat] using hczR
      have hEgap : (∑ z : Fin xs.length → Bool, (μZ z).toReal *
          ((1 + leftGap Ysorted.length a (fun k ↦ z (embY k)) +
            rightGap Ysorted.length a (fun k ↦ z (embY k)) : ℕ) : ℝ)) ≤ 1 + 2 / (p : ℝ) := by
        rw [sum_pi_coin_comp_emb embY p (fun z' ↦
          ((1 + leftGap Ysorted.length a z' + rightGap Ysorted.length a z' : ℕ) : ℝ))]
        exact expected_gap_size_le ha p hp_pos
      calc (∑ z : Fin xs.length → Bool, (μZ z).toReal *
              (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ))
          ≤ ∑ z : Fin xs.length → Bool, (μZ z).toReal *
              ((Cbase + (1 + ((Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card : ℝ)) *
                  Cclog + Cv) +
                ((1 + leftGap Ysorted.length a (fun k ↦ z (embY k)) +
                  rightGap Ysorted.length a (fun k ↦ z (embY k)) : ℕ) : ℝ) * Cclog) :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hpt_z z) ENNReal.toReal_nonneg
        _ = (Cbase + (1 + (H.card : ℝ) * (p : ℝ)) * Cclog + Cv) +
              (∑ z : Fin xs.length → Bool, (μZ z).toReal *
                ((1 + leftGap Ysorted.length a (fun k ↦ z (embY k)) +
                  rightGap Ysorted.length a (fun k ↦ z (embY k)) : ℕ) : ℝ)) * Cclog := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have h4 : (∑ z : Fin xs.length → Bool, (μZ z).toReal *
                (((1 + leftGap Ysorted.length a (fun k ↦ z (embY k)) +
                  rightGap Ysorted.length a (fun k ↦ z (embY k)) : ℕ) : ℝ) * Cclog)) =
                (∑ z : Fin xs.length → Bool, (μZ z).toReal *
                  ((1 + leftGap Ysorted.length a (fun k ↦ z (embY k)) +
                    rightGap Ysorted.length a (fun k ↦ z (embY k)) : ℕ) : ℝ)) * Cclog := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ by ring
            have h123 : (∑ x : Fin xs.length → Bool,
                ((μZ x).toReal * Cbase +
                  (μZ x).toReal *
                    ((1 + ((Finset.univ.filter fun i : Fin xs.length ↦ x i = true).card : ℝ)) *
                      Cclog) +
                  (μZ x).toReal * Cv)) =
                Cbase + (1 + (H.card : ℝ) * (p : ℝ)) * Cclog + Cv := by
              rw [← hEz_lin]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, h123, h4]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hEgap hCclog_nn)
    · have hrf : estSizeGe xs.length (p : ℝ) (fV v r) = false := by
        cases h : estSizeGe xs.length (p : ℝ) (fV v r) <;> simp_all
      have hpt_z : ∀ z : Fin xs.length → Bool,
          (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ) ≤
          Cbase + (1 + ((Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card : ℝ)) *
            Cclog + Cv := by
        intro z
        have hcz :=
          ((getPseudoCentroidStepProg_analysis hT hSR hnd rfl v idxX z).2 r hrTop hrH).2 hrf
        have hczR : (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ) ≤
            (((2 * maxTreeDeg H + 9) * H.card +
              (1 + (Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card) *
                Nat.clog 2 H.card +
              2 * (Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card *
                (Nat.log 2 H.card + 1) : ℕ) : ℝ) := by
          exact_mod_cast hcz
        simpa [Cbase, Cclog, Clog1, Cv, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
          Nat.cast_ofNat] using hczR
      calc (∑ z : Fin xs.length → Bool, (μZ z).toReal *
              (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ))
          ≤ ∑ z : Fin xs.length → Bool, (μZ z).toReal *
              (Cbase + (1 + ((Finset.univ.filter fun i : Fin xs.length ↦ z i = true).card : ℝ)) *
                Cclog + Cv) :=
            Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hpt_z z) ENNReal.toReal_nonneg
        _ = Cbase + (1 + (H.card : ℝ) * (p : ℝ)) * Cclog + Cv := hEz_lin
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
  have hsum_real :
      (∑ s : (Fin xs.length → Bool) × Fin xs.length × (Fin xs.length → Bool),
        (prod3PMF μV μX μZ s).toReal *
          (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs s.1 s.2.1 s.2.2) : ℝ)) ≤
      (2 * (maxTreeDeg H : ℝ) + 20) * (H.card : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, prod3PMF_apply, ENNReal.toReal_mul]
    have hEv_card : (∑ v : Fin xs.length → Bool, (μV v).toReal *
        ((Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card : ℝ)) =
        (H.card : ℝ) * (p : ℝ) := by
      simpa [μV, Fintype.card_fin, hlen_xs] using expected_sample_card_eq (ι := Fin xs.length) p
    have hEv_one : (∑ v : Fin xs.length → Bool, (μV v).toReal) = 1 := sum_toReal μV
    have hEx_one : (∑ idxX : Fin xs.length, (μX idxX).toReal) = 1 := sum_toReal μX
    let Kconst : ℝ := Cbase + (1 + (H.card : ℝ) * (p : ℝ)) * Cclog + (1 + 2 / (p : ℝ)) * Cclog
    have hsum_v :
        (∑ v : Fin xs.length → Bool, ∑ idxX : Fin xs.length, ∑ z : Fin xs.length → Bool,
          (μV v).toReal * (μX idxX).toReal * (μZ z).toReal *
            (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ)) ≤
        Kconst + 2 * ((H.card : ℝ) * (p : ℝ)) * Clog1 := by
      have hstep1 : ∀ v : Fin xs.length → Bool,
          (∑ idxX : Fin xs.length, ∑ z : Fin xs.length → Bool,
            (μV v).toReal * (μX idxX).toReal * (μZ z).toReal *
              (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ)) ≤
          (μV v).toReal *
            (Kconst + 2 * ((Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card : ℝ) *
              Clog1) := by
        intro v
        have hrew : ∀ idxX : Fin xs.length,
            (∑ z : Fin xs.length → Bool,
              (μV v).toReal * (μX idxX).toReal * (μZ z).toReal *
                (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ)) =
            (μV v).toReal * (μX idxX).toReal *
              ∑ z : Fin xs.length → Bool, (μZ z).toReal *
                (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs v idxX z) : ℝ) := by
          intro idxX
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ by ring
        simp_rw [hrew]
        calc _ ≤ ∑ idxX : Fin xs.length, (μV v).toReal * (μX idxX).toReal *
                (Kconst + 2 * ((Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card : ℝ) *
                  Clog1) :=
              Finset.sum_le_sum fun idxX _ ↦
                mul_le_mul_of_nonneg_left
                  ((hinner v idxX).trans (le_of_eq (by dsimp [Kconst]; ring)))
                  (by positivity)
          _ = _ := by
              simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hEx_one, one_mul]
      calc _ ≤ ∑ v : Fin xs.length → Bool, (μV v).toReal *
                (Kconst + 2 * ((Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card : ℝ) *
                  Clog1) := Finset.sum_le_sum fun v _ ↦ hstep1 v
        _ = Kconst + 2 * ((H.card : ℝ) * (p : ℝ)) * Clog1 := by
            have hrew : ∀ v : Fin xs.length → Bool,
                (μV v).toReal *
                  (Kconst + 2 * ((Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card : ℝ) *
                    Clog1) =
                (μV v).toReal * Kconst +
                  ((μV v).toReal *
                    ((Finset.univ.filter fun i : Fin xs.length ↦ v i = true).card : ℝ)) *
                    (2 * Clog1) := fun v ↦ by ring
            simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul, hEv_one, hEv_card]
            ring
    refine hsum_v.trans ?_
    -- Clean isolated real-arithmetic closure for `n ≥ 10^8`
    have hlog_div2 : Real.log (H.card : ℝ) / Real.log 2 ≤ 2 * Real.log (H.card : ℝ) := by
      rw [div_le_iff₀ (by linarith [half_le_log_two])]
      nlinarith [half_le_log_two]
    have hNatLog : (Nat.log 2 H.card : ℝ) ≤ 2 * Real.log (H.card : ℝ) :=
      (nat_log_two_le_real_log hHpos).trans hlog_div2
    have hNatClog : Cclog ≤ 2 * Real.log (H.card : ℝ) + 1 :=
      (nat_clog_two_le_real_log_add_one hHpos).trans (by linarith)
    have hn_real : (100000000 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hHbig
    have hH_posR : (0 : ℝ) < (H.card : ℝ) := by linarith
    have hlog_rt := log_le_four_mul_rpow_quarter hH_posR
    set q4 := (H.card : ℝ) ^ ((1 : ℝ) / 4)
    have hq100 : 100 ≤ q4 := by
      have h4 : (100 : ℝ) ^ (4 : ℝ) = 100000000 := by norm_num
      calc (100 : ℝ) = ((100 : ℝ) ^ (4 : ℝ)) ^ ((1 : ℝ) / 4) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ = (100000000 : ℝ) ^ ((1 : ℝ) / 4) := by rw [h4]
        _ ≤ q4 := Real.rpow_le_rpow (by norm_num) hn_real (by norm_num)
    have hq4 : q4 ^ 4 = (H.card : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH_posR.le]; norm_num
    have hq2 : 10000 ≤ q4 ^ 2 := by nlinarith
    have hlog_sq_le : (Real.log (H.card : ℝ)) ^ 2 ≤ (H.card : ℝ) / 100 := by
      have h1 : (Real.log (H.card : ℝ)) ^ 2 ≤ 16 * q4 ^ 2 := by nlinarith
      have h2 : 1600 * q4 ^ 2 ≤ q4 ^ 4 := by nlinarith
      linarith
    have hlog_le_n : Real.log (H.card : ℝ) ≤ (H.card : ℝ) / 100 := by nlinarith
    have hnp_mul : (H.card : ℝ) * (p : ℝ) * Real.log (H.card : ℝ) = (H.card : ℝ) := by
      rw [hp_val]; field_simp [hlog_pos.ne']
    have hnp_le : (H.card : ℝ) * (p : ℝ) ≤ (H.card : ℝ) / 2 := by
      rw [hp_val, mul_one_div, div_le_div_iff₀ hlog_pos (by norm_num)]
      nlinarith
    have h2inv_p : 2 / (p : ℝ) = 2 * Real.log (H.card : ℝ) := by
      rw [hp_val]; field_simp [hlog_pos.ne']
    have ht1 : (1 + (H.card : ℝ) * (p : ℝ)) * Cclog ≤ 5 * (H.card : ℝ) := by
      have hstep : (1 + (H.card : ℝ) * (p : ℝ)) * Cclog ≤
          (1 + (H.card : ℝ) * (p : ℝ)) * (2 * Real.log (H.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hNatClog (by positivity)
      have hexp : (1 + (H.card : ℝ) * (p : ℝ)) * (2 * Real.log (H.card : ℝ) + 1) =
          2 * Real.log (H.card : ℝ) + 1 + 2 * ((H.card : ℝ) * (p : ℝ) * Real.log (H.card : ℝ)) +
            (H.card : ℝ) * (p : ℝ) := by ring
      rw [hexp, hnp_mul] at hstep
      linarith
    have ht2 : 2 * ((H.card : ℝ) * (p : ℝ)) * Clog1 ≤ 5 * (H.card : ℝ) := by
      have hstep : 2 * ((H.card : ℝ) * (p : ℝ)) * Clog1 ≤
          2 * ((H.card : ℝ) * (p : ℝ)) * (2 * Real.log (H.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by dsimp [Clog1]; linarith) (by positivity)
      have hexp : 2 * ((H.card : ℝ) * (p : ℝ)) * (2 * Real.log (H.card : ℝ) + 1) =
          4 * ((H.card : ℝ) * (p : ℝ) * Real.log (H.card : ℝ)) + 2 * ((H.card : ℝ) * (p : ℝ)) := by
        ring
      rw [hexp, hnp_mul] at hstep
      linarith
    have ht3 : (1 + 2 / (p : ℝ)) * Cclog ≤ (H.card : ℝ) := by
      rw [h2inv_p]
      have hstep : (1 + 2 * Real.log (H.card : ℝ)) * Cclog ≤
          (1 + 2 * Real.log (H.card : ℝ)) * (2 * Real.log (H.card : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hNatClog (by positivity)
      have hexp : (1 + 2 * Real.log (H.card : ℝ)) * (2 * Real.log (H.card : ℝ) + 1) =
          4 * (Real.log (H.card : ℝ)) ^ 2 + 4 * Real.log (H.card : ℝ) + 1 := by ring
      rw [hexp] at hstep
      linarith
    dsimp only [Kconst, Cbase]
    linarith
  rw [getPseudoCentroidIterProg, expectedTime_sample, tsum_fintype]
  have hcast_sum : (∑ s : (Fin xs.length → Bool) × Fin xs.length × (Fin xs.length → Bool),
      prod3PMF μV μX μZ s *
        expectedTime compOracleFn (.ofFreeM (getPseudoCentroidStepProg xs s.1 s.2.1 s.2.2))) =
      ENNReal.ofReal
        (∑ s : (Fin xs.length → Bool) × Fin xs.length × (Fin xs.length → Bool),
          (prod3PMF μV μX μZ s).toReal *
            (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs s.1 s.2.1 s.2.2) : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [expectedTime_ofFreeM, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ENNReal.ofReal_natCast]
  rw [hcast_sum]
  calc (1 : ℝ≥0∞) + ENNReal.ofReal
        (∑ s, (prod3PMF μV μX μZ s).toReal *
          (timedTimeCost compOracleFn (getPseudoCentroidStepProg xs s.1 s.2.1 s.2.2) : ℝ))
      ≤ ENNReal.ofReal 1 + ENNReal.ofReal ((2 * (maxTreeDeg H : ℝ) + 20) * (H.card : ℝ)) := by
        rw [ENNReal.ofReal_one]
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hsum_real)
    _ = ENNReal.ofReal (1 + (2 * (maxTreeDeg H : ℝ) + 20) * (H.card : ℝ)) :=
        (ENNReal.ofReal_add (by norm_num) (by positivity)).symm
    _ ≤ ENNReal.ofReal (23 * (maxTreeDeg H : ℝ) * H.card) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hd_r : (1 : ℝ) ≤ (maxTreeDeg H : ℝ) := by exact_mod_cast hdpos
        have hH_r : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hHpos
        nlinarith

/-! ## 4. Lemma `pseudo-centroid-thm` (Section 5, L417–L482) -/

/-- **Lemma `pseudo-centroid-thm` (Section 5, L417–L482)**: `GET-PSEUDO-CENTROID` terminates with
probability 1, outputs a valid pseudo-centroid of any single-rooted tree `H`, and runs in
worst-case expected time and query complexity at most `448 * d * n` (`O(dn)`). -/
theorem getPseudoCentroidProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {H : Finset α} (hSR : SingleRooted H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H) (hne : xs ≠ []) :
    evalDist compOracleFn (getPseudoCentroidProg xs hne) none = 0 ∧
    (∀ c q t, some (c, q, t) ∈ (evalDist compOracleFn (getPseudoCentroidProg xs hne)).support →
      IsPseudoCentroid H c) ∧
    expectedTime compOracleFn (getPseudoCentroidProg xs hne) ≤
      ENNReal.ofReal (448 * (maxTreeDeg H : ℝ) * H.card) := by
  subst hxs
  set H := xs.toFinset
  have hlen_xs : xs.length = H.card := (List.toFinset_card_of_nodup hnd).symm
  have hHpos : 1 ≤ H.card := Finset.card_pos.mpr hSR.nonempty
  have hdpos : 1 ≤ maxTreeDeg H := hSR.maxTreeDeg_pos
  by_cases hbig : pseudoCentroidThreshold ≤ xs.length
  · have heq_prog : getPseudoCentroidProg xs hne =
        RandProg.repeatUntil (getPseudoCentroidIterProg xs hne) RandProg.pure := by
      rw [getPseudoCentroidProg, ite_eq_left hbig]
    rw [heq_prog]
    have hbody_none : evalDist compOracleFn (getPseudoCentroidIterProg xs hne) none = 0 :=
      evalDist_sample_none_eq_zero _ _ _ fun _ _ ↦ evalDist_ofFreeM_none_eq_zero _ _
    have hsucc_ge := pseudoCentroid_succProb_ge hT hSR hnd hne hbig
    have hsucc_ne : loopSuccProb (evalDist compOracleFn (getPseudoCentroidIterProg xs hne)) ≠ 0 :=
      fun h0 ↦ by rw [h0] at hsucc_ge; norm_num at hsucc_ge
    have hiter_time := pseudoCentroid_iterTime_le hT hSR hnd hne hbig
    refine ⟨?_, ?_, ?_⟩
    · exact evalDist_repeatUntil_none_eq_zero _ _ _ hbody_none hsucc_ne fun _ _ _ _ ↦
        evalDist_pure_none_eq_zero _ _
    · intro c' q t hsup
      obtain ⟨b, q₀, t₀, _, _, hbody_sup, hpure_sup⟩ :=
        mem_support_evalDist_repeatUntil _ _ _ hsup
      rw [evalDist_pure, PMF.mem_support_pure_iff] at hpure_sup
      simp only [Option.some.injEq, Prod.mk.injEq] at hpure_sup
      rcases hpure_sup with ⟨rfl, _, _⟩
      obtain ⟨s, _, _, hfree_sup, _⟩ := mem_support_evalDist_sample _ _ _ hbody_sup
      obtain ⟨heval, _, _⟩ := mem_support_evalDist_ofFreeM _ _ hfree_sup
      have hAn := getPseudoCentroidStepProg_analysis hT hSR hnd rfl s.1 s.2.1 s.2.2
      have htr : ((getPseudoCentroidStepProg xs s.1 s.2.1 s.2.2).eval
          (TimedCompQuery.oracleOf compOracleFn)).2 = true := by rw [← heval]
      have h1 : ((getPseudoCentroidStepProg xs s.1 s.2.1 s.2.2).eval
          (TimedCompQuery.oracleOf compOracleFn)).1 = c' := by rw [← heval]
      rw [← h1]
      exact hAn.1.mp htr
    · have h8_eq : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      have hwald := expectedTime_repeatUntil_le compOracleFn (getPseudoCentroidIterProg xs hne)
        RandProg.pure (q := (1 / 8 : ℝ≥0∞))
        (M := ENNReal.ofReal (23 * (maxTreeDeg H : ℝ) * H.card)) (K := 0)
        hbody_none (by norm_num) hsucc_ge hiter_time (fun _ _ _ _ ↦ by simp)
      refine hwald.trans ?_
      rw [add_zero, h8_eq, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_r : (1 : ℝ) ≤ (maxTreeDeg H : ℝ) := by exact_mod_cast hdpos
      have hH_r : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hHpos
      nlinarith
  · have heq_prog : getPseudoCentroidProg xs hne = getCentroidProg xs hne := by
      rw [getPseudoCentroidProg, ite_eq_right hbig]
    rw [heq_prog]
    obtain ⟨h0, hsup, hET⟩ := getCentroidProg_spec hT hSR hnd rfl hne
    refine ⟨h0, fun c q t hc ↦ (hsup c q t hc).isPseudoCentroid, hET.trans ?_⟩
    refine ENNReal.ofReal_le_ofReal ?_
    have hH_lt : (H.card : ℝ) ≤ (2 : ℝ) ^ (27 : ℕ) :=
      le_pow_27_of_not_ge_threshold (by rwa [← hlen_xs])
    have hlog_le : Real.log (H.card : ℝ) ≤ 27 := by
      have hpos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast hHpos
      have hlog2_le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc Real.log (H.card : ℝ) ≤ Real.log ((2 : ℝ) ^ (27 : ℕ)) := Real.log_le_log hpos hH_lt
        _ = 27 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ ≤ 27 := by linarith
    have hd_r : (1 : ℝ) ≤ (maxTreeDeg H : ℝ) := by exact_mod_cast hdpos
    have hH_r : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hHpos
    nlinarith

end Analysis

end Papers.arxiv_2205_15912
