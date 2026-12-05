module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2210_10583.HullBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversible Hull Merge (`up`) and Unmerge (`down`) Operations (`arXiv:2210.10583`)

This module implements the reversible `O(log n)` Overmars–van Leeuwen hull merge (`mergeHulls`)
and unmerge (`unmergeHulls`) operations on `HullBST`s, proving exact hull composition,
round-trip reconstruction, height bounds, and visit bounds (`mergeHulls_spec`).
-/

public section

namespace Papers.arxiv_2210_10583

section Bridge

variable {ι : Type*}

/-! ### Reversible `mergeHulls` (`up`) and `unmergeHulls` (`down`) -/

/-- Structural tag describing how two child hulls were merged at an internal node. -/
inductive MergeTag where
  /-- Left child hull was completely dominated by `H_R.min` (`H = H_R`). -/
  | allRight : MergeTag
  /-- Right child hull had only a single point tying `H_L.max.x` (`H = H_L`). -/
  | allLeft : MergeTag
  /-- Standard bridge merge: `H = (H_L ≤ splitX) ++ (H_R ≥ q*.x)`. -/
  | bridged (splitX : ℚ) : MergeTag

/-- Partial-hull leftovers at an internal node enabling `O(log n)` `unmergeHulls` (`down`). -/
structure MergeInfo (ι : Type*) where
  /-- How the merged hull was constructed from its two children. -/
  tag : MergeTag
  /-- Discarded right suffix of `H_L` (or all of `H_L` in `allRight`). -/
  leftDrop : HullBST ι
  /-- Discarded left prefix of `H_R` (including any `x`-tie, or all of `H_R` in `allLeft`). -/
  rightDrop : HullBST ι

/-- Merge two nonempty hull trees `tL`, `tR` whose point sets are lexicographically separated
(`∀ a ∈ tL, ∀ b ∈ tR, a.x < b.x ∨ (a.x = b.x ∧ a.y ≤ b.y)`), returning `(mergedHull, mergeInfo)`. -/
@[expose] def mergeHulls (tL tR : HullBST ι) : HullBST ι × MergeInfo ι :=
  match tL.maxElem?, tR.minElem? with
  | some pMax, some qMin =>
      -- Step 1: if `pMax.x = qMin.x`, pop `qMin` from `tR` (it is weakly dominated by `pMax`).
      let (rTied, tR') : HullBST ι × HullBST ι :=
        if pMax.x = qMin.x then
          match tR with
          | .nil => (.nil, .nil)
          | .node rp _ _ _ rl rr =>
              let res := HullBST.splitMin rp rl rr
              (HullBST.singleton res.1, res.2)
        else (.nil, tR)
      match tR' with
      | .nil => (tL, ⟨.allLeft, .nil, rTied⟩)
      | _ =>
        match tL.minElem?, tR'.minElem? with
        | some pMin, some qMin' =>
            if qMin'.y ≤ pMin.y then
              -- `qMin'` dominates every point of `tL`: entire `tL` is dropped, `tR'` wins!
              (tR', ⟨.allRight, tL, rTied⟩)
            else
              match findBridge tL tR' with
              | some (pStar, qStar) =>
                  let (lKeep, lDrop) := HullBST.splitLe pStar.x tL
                  let (rDrop', rKeep) := HullBST.splitLt qStar.x tR'
                  let rDrop := HullBST.concat rTied rDrop'
                  (HullBST.concat lKeep rKeep, ⟨.bridged pStar.x, lDrop, rDrop⟩)
              | none => (tL, ⟨.allLeft, .nil, tR⟩)
        | _, _ => (tL, ⟨.allLeft, .nil, tR⟩)
  | _, _ => (tL, ⟨.allLeft, .nil, tR⟩)

/-- Node visits of `mergeHulls`. -/
@[expose] def mergeHullsVisits (tL tR : HullBST ι) : ℕ :=
  match tL.maxElem?, tR.minElem? with
  | some pMax, some qMin =>
      let (vPop, rTied, tR') : ℕ × HullBST ι × HullBST ι :=
        if pMax.x = qMin.x then
          match tR with
          | .nil => (1, .nil, .nil)
          | .node rp _ _ _ rl rr =>
              let res := HullBST.splitMin rp rl rr
              (HullBST.splitMinVisits rl, HullBST.singleton res.1, res.2)
        else (0, .nil, tR)
      match tR' with
      | .nil => vPop + 1
      | _ =>
        match tL.minElem?, tR'.minElem? with
        | some pMin, some qMin' =>
            if qMin'.y ≤ pMin.y then vPop + 1
            else
              let vBr := findBridgeVisits tL tR'
              match findBridge tL tR' with
              | some (pStar, qStar) =>
                  let (lKeep, _) := HullBST.splitLe pStar.x tL
                  let (rDrop', rKeep) := HullBST.splitLt qStar.x tR'
                  vPop + vBr +
                    HullBST.splitLeVisits pStar.x tL +
                    HullBST.splitLtVisits qStar.x tR' +
                    HullBST.concatVisits rTied rDrop' +
                    HullBST.concatVisits lKeep rKeep
              | none => vPop + vBr + 1
        | _, _ => vPop + 1
  | _, _ => 1

/-- Reconstruct `(H_L, H_R)` from `(info, H_merged)` in `O(log n)` (`down` operation). -/
@[expose] def unmergeHulls (info : MergeInfo ι) (H : HullBST ι) : HullBST ι × HullBST ι :=
  match info.tag with
  | .allLeft => (H, info.rightDrop)
  | .allRight => (info.leftDrop, HullBST.concat info.rightDrop H)
  | .bridged splitX =>
      let (lKeep, rKeep) := HullBST.splitLe splitX H
      (HullBST.concat lKeep info.leftDrop, HullBST.concat info.rightDrop rKeep)

/-- Node visits of `unmergeHulls`. -/
@[expose] def unmergeHullsVisits (info : MergeInfo ι) (H : HullBST ι) : ℕ :=
  match info.tag with
  | .allLeft => 1
  | .allRight => 1 + HullBST.concatVisits info.rightDrop H
  | .bridged splitX =>
      let (lKeep, rKeep) := HullBST.splitLe splitX H
      HullBST.splitLeVisits splitX H +
        HullBST.concatVisits lKeep info.leftDrop +
        HullBST.concatVisits info.rightDrop rKeep

/-- Shape-independent validity invariant linking `info` to the merged hull list `H_list` and
child hull lists `L`, `R`. Because this depends only on `H_list` (not on the AVL tree shape of
`H`), `unmergeHulls info H'` works on any valid `H'` with `H'.toList = H_list`. -/
def MergeInfo.ValidFor (info : MergeInfo ι) (H_list L R : List (HullPoint ι)) : Prop :=
  info.leftDrop.Valid ∧ info.rightDrop.Valid ∧
  match info.tag with
  | .allLeft => H_list = L ∧ info.leftDrop = .nil ∧ info.rightDrop.toList = R
  | .allRight =>
      info.leftDrop.toList = L ∧
      (∀ a ∈ info.rightDrop.toList, ∀ b ∈ H_list, a.x < b.x) ∧
      info.rightDrop.toList ++ H_list = R
  | .bridged splitX =>
      ∃ lKeep rKeep : List (HullPoint ι),
        lKeep ++ rKeep = H_list ∧
        (∀ a ∈ lKeep, a.x ≤ splitX) ∧
        (∀ b ∈ rKeep, splitX < b.x) ∧
        (∀ a ∈ lKeep, ∀ b ∈ info.leftDrop.toList, a.x < b.x) ∧
        (∀ a ∈ info.rightDrop.toList, ∀ b ∈ rKeep, a.x < b.x) ∧
        lKeep ++ info.leftDrop.toList = L ∧
        info.rightDrop.toList ++ rKeep = R

/-- Shape-independent specification of `unmergeHulls`: given any valid `H` satisfying
`info.ValidFor H.toList L R`, `unmergeHulls info H` reconstructs valid child trees with exact
inorder lists `L` and `R` in `O(H.height + info.leftDrop.height + info.rightDrop.height)` visits. -/
theorem unmergeHulls_spec {info : MergeInfo ι} {H : HullBST ι} {L R : List (HullPoint ι)}
    (hHV : H.Valid) (hinfo : info.ValidFor H.toList L R) :
    (unmergeHulls info H).1.Valid ∧
    (unmergeHulls info H).2.Valid ∧
    (unmergeHulls info H).1.toList = L ∧
    (unmergeHulls info H).2.toList = R ∧
    unmergeHullsVisits info H ≤
      8 * H.height + 2 * info.leftDrop.height + 2 * info.rightDrop.height + 6 := by
  rcases info with ⟨tag, lD, rD⟩
  obtain ⟨hlDV, hrDV, htag⟩ := hinfo
  cases tag with
  | allLeft =>
    exact ⟨hHV, hrDV, htag.1, htag.2.2, by simp [unmergeHullsVisits]⟩
  | allRight =>
    obtain ⟨hL, hsep, hR⟩ := htag
    obtain ⟨hcatV, hcatL, hcatVis⟩ := HullBST.concat_spec hrDV hHV hsep
    dsimp only at hcatVis
    exact ⟨hlDV, hcatV, hL, by simpa [unmergeHulls, hcatL] using hR,
      by simp only [unmergeHullsVisits]; omega⟩
  | bridged splitX =>
    obtain ⟨lKeep, rKeep, hLR, hlK_le, hrK_gt, hsepL, hsepR, hLeq, hReq⟩ := htag
    obtain ⟨hu1V, hu2V, huList, hu1_le, hu2_gt, hu1H, hu2H, huVis⟩ :=
      HullBST.splitLe_spec splitX hHV
    set u1 := (HullBST.splitLe splitX H).1
    set u2 := (HullBST.splitLe splitX H).2
    have hcat_eq : u1.toList ++ u2.toList = lKeep ++ rKeep := huList.trans hLR.symm
    have hL1 : (u1.toList ++ u2.toList).length = u1.toList.length + u2.toList.length :=
      List.length_append
    have hL2 : (lKeep ++ rKeep).length = lKeep.length + rKeep.length := List.length_append
    have hcat_len : u1.toList.length + u2.toList.length = lKeep.length + rKeep.length := by
      have := congrArg List.length hcat_eq; omega
    have hlen_eq : u1.toList.length = lKeep.length := by
      rcases lt_trichotomy u1.toList.length lKeep.length with hlt | heq | hgt
      · exfalso
        have hget : (lKeep ++ rKeep)[u1.toList.length]'(by omega) ∈ lKeep := by
          rw [List.getElem_append_left hlt]; exact List.getElem_mem hlt
        have hget2 : (u1.toList ++ u2.toList)[u1.toList.length]'(by omega) ∈ u2.toList := by
          rw [List.getElem_append_right le_rfl]; exact List.getElem_mem (by omega)
        have hpt : (u1.toList ++ u2.toList)[u1.toList.length]'(by omega) =
            (lKeep ++ rKeep)[u1.toList.length]'(by omega) := by
          simp only [hcat_eq]
        rw [hpt] at hget2
        linarith [hlK_le _ hget, hu2_gt _ hget2]
      · exact heq
      · exfalso
        have hget : (u1.toList ++ u2.toList)[lKeep.length]'(by omega) ∈ u1.toList := by
          rw [List.getElem_append_left hgt]; exact List.getElem_mem hgt
        have hget2 : (lKeep ++ rKeep)[lKeep.length]'(by omega) ∈ rKeep := by
          rw [List.getElem_append_right le_rfl]; exact List.getElem_mem (by omega)
        have hpt : (lKeep ++ rKeep)[lKeep.length]'(by omega) =
            (u1.toList ++ u2.toList)[lKeep.length]'(by omega) := by
          simp only [hcat_eq]
        rw [hpt] at hget2
        linarith [hu1_le _ hget, hrK_gt _ hget2]
    obtain ⟨hu1_eq, hu2_eq⟩ := List.append_inj hcat_eq hlen_eq
    have hsep_u1 : ∀ a ∈ u1.toList, ∀ b ∈ lD.toList, a.x < b.x := by
      rw [hu1_eq]; exact hsepL
    have hsep_u2 : ∀ a ∈ rD.toList, ∀ b ∈ u2.toList, a.x < b.x := by
      rw [hu2_eq]; exact hsepR
    obtain ⟨hcLV, hcLL, hcLVis⟩ := HullBST.concat_spec hu1V hlDV hsep_u1
    obtain ⟨hcRV, hcRL, hcRVis⟩ := HullBST.concat_spec hrDV hu2V hsep_u2
    dsimp only at hcLVis hcRVis
    exact ⟨hcLV, hcRV,
      by dsimp only [unmergeHulls]; rw [hcLL, hu1_eq, hLeq],
      by dsimp only [unmergeHulls]; rw [hcRL, hu2_eq, hReq],
      by
        dsimp only [unmergeHullsVisits]
        change HullBST.splitLeVisits splitX H + u1.concatVisits lD + rD.concatVisits u2 ≤ _
        omega⟩

/-- The dropped sub-hulls stored in `info` are valid `HullBST`s. -/
theorem MergeInfo.ValidFor.drop_valid {info : MergeInfo ι} {H_list L R : List (HullPoint ι)}
    (hinfo : info.ValidFor H_list L R) :
    info.leftDrop.Valid ∧ info.rightDrop.Valid :=
  ⟨hinfo.1, hinfo.2.1⟩

/-- The dropped sub-hulls stored in `info` have lengths bounded by `L.length` and `R.length`. -/
theorem MergeInfo.ValidFor.drop_length_le {info : MergeInfo ι} {H_list L R : List (HullPoint ι)}
    (hinfo : info.ValidFor H_list L R) :
    info.leftDrop.toList.length ≤ L.length ∧ info.rightDrop.toList.length ≤ R.length := by
  obtain ⟨_, _, htag⟩ := hinfo
  cases htag_eq : info.tag with
  | allLeft =>
    rw [htag_eq] at htag
    exact ⟨by simp [htag.2.1], by rw [htag.2.2]⟩
  | allRight =>
    rw [htag_eq] at htag
    have hlenR : info.rightDrop.toList.length + H_list.length = R.length := by
      rw [← htag.2.2, List.length_append]
    exact ⟨by rw [htag.1], by omega⟩
  | bridged splitX =>
    rw [htag_eq] at htag
    obtain ⟨lKeep, rKeep, _, _, _, _, _, hLeq, hReq⟩ := htag
    have hlenL : lKeep.length + info.leftDrop.toList.length = L.length := by
      rw [← hLeq, List.length_append]
    have hlenR : info.rightDrop.toList.length + rKeep.length = R.length := by
      rw [← hReq, List.length_append]
    exact ⟨by omega, by omega⟩

/-- Helper: bridging two strictly `x`-separated lower-right chains produces a lower-right chain
forming the exact lower-right convex hull of their union. -/
private theorem bridge_merge_isHull {L R : List (HullPoint ι)}
    (hL : IsLowerRightChain (L.map HullPoint.toProd))
    (hR : IsLowerRightChain (R.map HullPoint.toProd))
    (hsep : ∀ a ∈ L, ∀ b ∈ R, a.x < b.x)
    {pStar qStar : HullPoint ι} (hB : IsBridge L R pStar qStar)
    {lKeep lDrop rDrop rKeep : List (HullPoint ι)}
    (hLeq : lKeep ++ lDrop = L) (hReq : rDrop ++ rKeep = R)
    (hlK : ∀ a ∈ lKeep, a.x ≤ pStar.x) (hlD : ∀ a ∈ lDrop, pStar.x < a.x)
    (hrD : ∀ b ∈ rDrop, b.x < qStar.x) (hrK : ∀ b ∈ rKeep, qStar.x ≤ b.x) :
    IsLowerRightChain ((lKeep ++ rKeep).map HullPoint.toProd) ∧
    IsLowerRightConvexHull (hullCoordSet L ∪ hullCoordSet R)
      (hullCoordSet (lKeep ++ rKeep)) := by
  have hordL : L.Pairwise (fun a b ↦ a.x < b.x) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    have h := (List.pairwise_iff_getElem.mp hL.1 i j (by simpa using hi) (by simpa using hj) hij).1
    simp only [List.getElem_map] at h; exact Rat.cast_lt.mp h
  have hordR : R.Pairwise (fun a b ↦ a.x < b.x) := by
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
    have h := (List.pairwise_iff_getElem.mp hR.1 i j (by simpa using hi) (by simpa using hj) hij).1
    simp only [List.getElem_map] at h; exact Rat.cast_lt.mp h
  have hp_in_lK : pStar ∈ lKeep := by
    have hp := hB.1; rw [← hLeq] at hp
    rcases List.mem_append.mp hp with h | h
    · exact h
    · linarith [hlD pStar h]
  have hq_in_rK : qStar ∈ rKeep := by
    have hq := hB.2.1; rw [← hReq] at hq
    rcases List.mem_append.mp hq with h | h
    · linarith [hrD qStar h]
    · exact h
  have hlKne : lKeep ≠ [] := List.ne_nil_of_mem hp_in_lK
  have hrKne : rKeep ≠ [] := List.ne_nil_of_mem hq_in_rK
  have hlK_last : lKeep.getLast hlKne = pStar := by
    have hmem : lKeep.getLast hlKne ∈ L := by rw [← hLeq]; simp [List.getLast_mem hlKne]
    have hle : (lKeep.getLast hlKne).x ≤ pStar.x := hlK _ (List.getLast_mem hlKne)
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hp_in_lK
    have hge : pStar.x ≤ (lKeep.getLast hlKne).x := by
      rw [List.getLast_eq_getElem]
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with rfl | hlt
      · rw [hget]
      · have hpw := (List.pairwise_append.mp (hLeq.symm ▸ hordL)).1
        have := List.pairwise_iff_getElem.mp hpw i (lKeep.length - 1) hi (by omega) hlt
        rw [hget] at this; exact le_of_lt this
    exact chain_eq_of_x_eq hL hmem hB.1 (le_antisymm hle hge)
  have hrK_head : rKeep.head hrKne = qStar := by
    have hmem : rKeep.head hrKne ∈ R := by rw [← hReq]; simp [List.head_mem hrKne]
    have hge : qStar.x ≤ (rKeep.head hrKne).x := hrK _ (List.head_mem hrKne)
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hq_in_rK
    have hle : (rKeep.head hrKne).x ≤ qStar.x := by
      rw [List.head_eq_getElem_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · rw [hget]
      · have hpw := (List.pairwise_append.mp (hReq.symm ▸ hordR)).2.1
        have := List.pairwise_iff_getElem.mp hpw 0 j (List.length_pos_of_ne_nil hrKne) hj hpos
        rw [hget] at this; exact le_of_lt this
    exact chain_eq_of_x_eq hR hmem hB.2.1 (le_antisymm hle hge)
  -- 1. Prove `IsLowerRightChain ((lKeep ++ rKeep).map toProd)`:
  have hchainM : IsLowerRightChain ((lKeep ++ rKeep).map HullPoint.toProd) := by
    have hpwL : (lKeep.map HullPoint.toProd).Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 < b.2) := by
      have hp := hL.1; rw [← hLeq, List.map_append, List.pairwise_append] at hp; exact hp.1
    have hpwR : (rKeep.map HullPoint.toProd).Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 < b.2) := by
      have hp := hR.1; rw [← hReq, List.map_append, List.pairwise_append] at hp; exact hp.2.1
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.pairwise_append]
      refine ⟨hpwL, hpwR, fun x hx y hy ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
      have haL : a ∈ L := hLeq ▸ List.mem_append_left _ ha
      have hbR : b ∈ R := hReq ▸ List.mem_append_right _ hb
      have hax_le : a.y ≤ pStar.y := by
        rcases eq_or_lt_of_le (hlK a ha) with heq | hlt
        · rw [chain_eq_of_x_eq hL haL hB.1 heq]
        · exact le_of_lt (chain_y_lt_of_x_lt hL haL hB.1 hlt)
      have hby_ge : qStar.y ≤ b.y := by
        rcases eq_or_lt_of_le (hrK b hb) with heq | hlt
        · rw [chain_eq_of_x_eq hR hB.2.1 hbR heq]
        · exact le_of_lt (chain_y_lt_of_x_lt hR hB.2.1 hbR hlt)
      exact ⟨Rat.cast_lt.mpr (hsep a haL b hbR),
        Rat.cast_lt.mpr (lt_of_le_of_lt hax_le (lt_of_lt_of_le hB.2.2.1 hby_ge))⟩
    · intro i hi
      simp only [List.length_map, List.length_append] at hi
      simp only [List.getElem_map]
      have hlK_pos : 0 < lKeep.length := List.length_pos_of_ne_nil hlKne
      have hrK_pos : 0 < rKeep.length := List.length_pos_of_ne_nil hrKne
      have hLsub : ∀ x ∈ lKeep, x ∈ L := fun x hx ↦ hLeq ▸ List.mem_append_left _ hx
      have hRsub : ∀ x ∈ rKeep, x ∈ R := fun x hx ↦ hReq ▸ List.mem_append_right _ hx
      have hLlen : L.length = lKeep.length + lDrop.length := by rw [← hLeq, List.length_append]
      have hRlen : R.length = rDrop.length + rKeep.length := by rw [← hReq, List.length_append]
      have hLRlen : (lKeep ++ rKeep).length = lKeep.length + rKeep.length := List.length_append
      by_cases hc1 : i + 2 < lKeep.length
      · have he0 : (lKeep ++ rKeep)[i]'(by omega) = L[i]'(by omega) := by
          rw [List.getElem_append_left (by omega)]
          have h1 : (lKeep ++ lDrop)[i]'(by rw [List.length_append]; omega) =
              lKeep[i]'(by omega) := List.getElem_append_left (by omega)
          simpa [hLeq] using h1.symm
        have he1 : (lKeep ++ rKeep)[i + 1]'(by omega) = L[i + 1]'(by omega) := by
          rw [List.getElem_append_left (by omega)]
          have h1 : (lKeep ++ lDrop)[i + 1]'(by rw [List.length_append]; omega) =
              lKeep[i + 1]'(by omega) := List.getElem_append_left (by omega)
          simpa [hLeq] using h1.symm
        have he2 : (lKeep ++ rKeep)[i + 2]'(by omega) = L[i + 2]'(by omega) := by
          rw [List.getElem_append_left hc1]
          have h1 : (lKeep ++ lDrop)[i + 2]'(by rw [List.length_append]; omega) =
              lKeep[i + 2]'hc1 := List.getElem_append_left hc1
          simpa [hLeq] using h1.symm
        rw [he0, he1, he2]
        have := hL.2 i (by rw [List.length_map]; omega)
        simpa using this
      · by_cases hc2 : i + 2 = lKeep.length
        · -- Triple `(lKeep[k-2], p*, q*)`:
          have he0 : (lKeep ++ rKeep)[i]'(by omega) = lKeep[i]'(by omega) :=
            List.getElem_append_left (by omega)
          have he1 : (lKeep ++ rKeep)[i + 1]'(by omega) = pStar := by
            rw [List.getElem_append_left (by omega), ← hlK_last, List.getLast_eq_getElem]
            congr 1; omega
          have he2 : (lKeep ++ rKeep)[i + 2]'(by omega) = qStar := by
            rw [List.getElem_append_right (by omega), ← hrK_head, List.head_eq_getElem_zero]
            congr 1; omega
          rw [he0, he1, he2, cross2D_cycle]
          have ha_mem : lKeep[i]'(by omega) ∈ L := hLsub _ (List.getElem_mem _)
          have ha_lt : (lKeep[i]'(by omega)).x < pStar.x := by
            rw [← hlK_last, List.getLast_eq_getElem]
            have hpw : lKeep.Pairwise (fun a b ↦ a.x < b.x) := by
              have h1 := hordL; rw [← hLeq, List.pairwise_append] at h1; exact h1.1
            exact List.pairwise_iff_getElem.mp hpw i (lKeep.length - 1)
              (by omega) (by omega) (by omega)
          exact hB.2.2.2.1 _ ha_mem ha_lt
        · by_cases hc3 : i + 1 = lKeep.length
          · -- Triple `(p*, q*, rKeep[1])`:
            have he0 : (lKeep ++ rKeep)[i]'(by omega) = pStar := by
              rw [List.getElem_append_left (by omega), ← hlK_last, List.getLast_eq_getElem]
              congr 1; omega
            have he1 : (lKeep ++ rKeep)[i + 1]'(by omega) = qStar := by
              rw [List.getElem_append_right (by omega), ← hrK_head, List.head_eq_getElem_zero]
              congr 1; omega
            have he2 : (lKeep ++ rKeep)[i + 2]'(by omega) = rKeep[1]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            rw [he0, he1, he2]
            have hb_mem : rKeep[1]'(by omega) ∈ R := hRsub _ (List.getElem_mem _)
            have hb_gt : qStar.x < (rKeep[1]'(by omega)).x := by
              rw [← hrK_head, List.head_eq_getElem_zero]
              have hpw : rKeep.Pairwise (fun a b ↦ a.x < b.x) := by
                have h1 := hordR; rw [← hReq, List.pairwise_append] at h1; exact h1.2.1
              exact List.pairwise_iff_getElem.mp hpw 0 1 (by omega) (by omega) (by omega)
            exact hB.2.2.2.2.2.2 _ hb_mem hb_gt
          · -- Triple entirely inside `rKeep`!
            have hi_ge : lKeep.length ≤ i := by omega
            let j := i - lKeep.length
            have hj2 : j + 2 < rKeep.length := by dsimp only [j]; omega
            have he0 : (lKeep ++ rKeep)[i]'(by omega) = R[rDrop.length + j]'(by omega) := by
              rw [List.getElem_append_right hi_ge]
              have h1 : (rDrop ++ rKeep)[rDrop.length + j]'(by rw [List.length_append]; omega) =
                  rKeep[rDrop.length + j - rDrop.length]'(by omega) :=
                List.getElem_append_right (by omega)
              have hsub2 : rDrop.length + j - rDrop.length = j := by omega
              simpa [hReq, hsub2, j] using h1.symm
            have he1 : (lKeep ++ rKeep)[i + 1]'(by omega) =
                R[rDrop.length + j + 1]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              have h1 : (rDrop ++ rKeep)[rDrop.length + j + 1]'(by rw [List.length_append]; omega) =
                  rKeep[rDrop.length + j + 1 - rDrop.length]'(by omega) :=
                List.getElem_append_right (by omega)
              have hsub : i + 1 - lKeep.length = j + 1 := by dsimp only [j]; omega
              have hsub2 : rDrop.length + j + 1 - rDrop.length = j + 1 := by omega
              simpa [hReq, hsub, hsub2] using h1.symm
            have he2 : (lKeep ++ rKeep)[i + 2]'(by omega) =
                R[rDrop.length + j + 2]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              have h1 : (rDrop ++ rKeep)[rDrop.length + j + 2]'(by rw [List.length_append]; omega) =
                  rKeep[rDrop.length + j + 2 - rDrop.length]'(by omega) :=
                List.getElem_append_right (by omega)
              have hsub : i + 2 - lKeep.length = j + 2 := by dsimp only [j]; omega
              have hsub2 : rDrop.length + j + 2 - rDrop.length = j + 2 := by omega
              simpa [hReq, hsub, hsub2] using h1.symm
            rw [he0, he1, he2]
            have := hR.2 (rDrop.length + j) (by rw [List.length_map]; omega)
            simpa using this
  -- 2. Prove `IsLowerRightConvexHull` for `lKeep ++ rKeep`:
  refine ⟨hchainM, ?_, ?_⟩
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hz
    rcases List.mem_append.mp hu with huL | huR
    · exact Finset.mem_union_left _
        (mem_hullCoordSet.mpr ⟨u, hLeq ▸ List.mem_append_left _ huL, rfl⟩)
    · exact Finset.mem_union_right _
        (mem_hullCoordSet.mpr ⟨u, hReq ▸ List.mem_append_right _ huR, rfl⟩)
  · intro q hq
    constructor
    · intro hqnot
      -- `q` comes from either `lDrop` or `rDrop`!
      have hq_from : (∃ a ∈ lDrop, a.toProd = q) ∨ (∃ b ∈ rDrop, b.toProd = q) := by
        rcases Finset.mem_union.mp hq with hqL | hqR
        · obtain ⟨a, haL, rfl⟩ := mem_hullCoordSet.mp hqL
          rw [← hLeq] at haL
          rcases List.mem_append.mp haL with haK | haD
          · exact absurd (mem_hullCoordSet.mpr ⟨a, List.mem_append_left _ haK, rfl⟩) hqnot
          · exact Or.inl ⟨a, haD, rfl⟩
        · obtain ⟨b, hbR, rfl⟩ := mem_hullCoordSet.mp hqR
          rw [← hReq] at hbR
          rcases List.mem_append.mp hbR with hbD | hbK
          · exact Or.inr ⟨b, hbD, rfl⟩
          · exact absurd (mem_hullCoordSet.mpr ⟨b, List.mem_append_right _ hbK, rfl⟩) hqnot
      have hpM : pStar.toProd ∈ hullCoordSet (lKeep ++ rKeep) :=
        mem_hullCoordSet.mpr ⟨pStar, List.mem_append_left _ hp_in_lK, rfl⟩
      have hqM : qStar.toProd ∈ hullCoordSet (lKeep ++ rKeep) :=
        mem_hullCoordSet.mpr ⟨qStar, List.mem_append_right _ hq_in_rK, rfl⟩
      rcases hq_from with ⟨a, haD, rfl⟩ | ⟨b, hbD, rfl⟩
      · have haL : a ∈ L := hLeq ▸ List.mem_append_right _ haD
        have hpa : pStar.x < a.x := hlD a haD
        have haq : a.x < qStar.x := hsep a haL qStar hB.2.1
        have hc := hB.2.2.2.2.1 a haL hpa
        simp only [cross2D_eq_det] at hc
        exact Or.inr ⟨pStar.toProd, hpM, qStar.toProd, hqM,
          Rat.cast_lt.mpr hpa, Rat.cast_lt.mpr haq, by linarith⟩
      · have hbR : b ∈ R := hReq ▸ List.mem_append_left _ hbD
        have hpb : pStar.x < b.x := hsep pStar hB.1 b hbR
        have hbq : b.x < qStar.x := hrD b hbD
        have hc := hB.2.2.2.2.2.1 b hbR hbq
        simp only [cross2D_eq_det] at hc
        exact Or.inr ⟨pStar.toProd, hpM, qStar.toProd, hqM,
          Rat.cast_lt.mpr hpb, Rat.cast_lt.mpr hbq, by linarith⟩
    · intro hcov hqM
      -- No point of a lower-right chain can be dominated or on/above a segment in it.
      obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hqM
      obtain ⟨iu, hiu, hgetu⟩ :=
        List.getElem_of_mem (List.mem_map_of_mem (f := HullPoint.toProd) hu)
      rcases hcov with ⟨r, hrM, hne, hrx, hry⟩ | ⟨a, haM, b, hbM, hax, hbx, hseg⟩
      · obtain ⟨r', hr', rfl⟩ := mem_hullCoordSet.mp hrM
        obtain ⟨ir, hir, hgetr⟩ :=
          List.getElem_of_mem (List.mem_map_of_mem (f := HullPoint.toProd) hr')
        rcases lt_trichotomy iu ir with hlt | rfl | hgt
        · have := (List.pairwise_iff_getElem.mp hchainM.1 iu ir hiu hir hlt).2
          rw [hgetu, hgetr] at this; linarith
        · exact hne (by rw [← hgetr, ← hgetu])
        · have := (List.pairwise_iff_getElem.mp hchainM.1 ir iu hir hiu hgt).1
          rw [hgetu, hgetr] at this; linarith
      · obtain ⟨a', ha', rfl⟩ := mem_hullCoordSet.mp haM
        obtain ⟨b', hb', rfl⟩ := mem_hullCoordSet.mp hbM
        obtain ⟨ia, hia, hgeta⟩ :=
          List.getElem_of_mem (List.mem_map_of_mem (f := HullPoint.toProd) ha')
        obtain ⟨ib, hib, hgetb⟩ :=
          List.getElem_of_mem (List.mem_map_of_mem (f := HullPoint.toProd) hb')
        have hiau : ia < iu := by
          rcases lt_trichotomy ia iu with h | rfl | h
          · exact h
          · have heq : a'.toProd = u.toProd := hgeta.symm.trans hgetu
            rw [heq] at hax; exact absurd rfl (ne_of_lt hax)
          · have := (List.pairwise_iff_getElem.mp hchainM.1 iu ia hiu hia h).1
            rw [hgeta, hgetu] at this; linarith
        have hiub : iu < ib := by
          rcases lt_trichotomy iu ib with h | rfl | h
          · exact h
          · have heq : u.toProd = b'.toProd := hgetu.symm.trans hgetb
            rw [heq] at hbx; exact absurd rfl (ne_of_lt hbx)
          · have := (List.pairwise_iff_getElem.mp hchainM.1 ib iu hib hiu h).1
            rw [hgetu, hgetb] at this; linarith
        have hc := hchainM.cross2D_pos hiau hiub hib
        rw [hgeta, hgetu, hgetb] at hc
        simp only [cross2D_eq_det] at hc
        linarith

/-- **Full contract of `mergeHulls` (`up`) and `unmergeHulls` (`down`)**:
given two nonempty hull trees `tL` and `tR` whose represented point sets `ptsL` and `ptsR` are
lexicographically separated (`∀ a ∈ ptsL, ∀ b ∈ ptsR, a.x < b.x ∨ (a.x = b.x ∧ a.y ≤ b.y)`):
1. `H := (mergeHulls tL tR).1` satisfies `IsHullOf (ptsL ++ ptsR) H` and `H ≠ .nil`;
2. `info := (mergeHulls tL tR).2` has valid `leftDrop`, `rightDrop` with heights `≤ tL.height`,
   `≤ tR.height + 1`;
3. `unmergeHulls info H` returns `(tL', tR')` with `tL'.Valid`, `tR'.Valid`,
   `tL'.toList = tL.toList`, `tR'.toList = tR.toList`;
4. `mergeHullsVisits tL tR ≤ 9 * tL.height + 11 * tR.height + 8` and
   `unmergeHullsVisits info H ≤ 8 * H.height + 2 * tL.height + 2 * tR.height + 8`. -/
theorem mergeHulls_spec {ptsL ptsR : List (HullPoint ι)} {tL tR : HullBST ι}
    (hL : IsHullOf ptsL tL) (hR : IsHullOf ptsR tR)
    (hLne : tL ≠ .nil) (hRne : tR ≠ .nil)
    (hlex : ∀ a ∈ ptsL, ∀ b ∈ ptsR, a.x < b.x ∨ (a.x = b.x ∧ a.y ≤ b.y)) :
    let res := mergeHulls tL tR
    IsHullOf (ptsL ++ ptsR) res.1 ∧
    res.1 ≠ .nil ∧
    res.2.ValidFor res.1.toList tL.toList tR.toList ∧
    res.2.leftDrop.height ≤ tL.height ∧
    res.2.rightDrop.height ≤ tR.height + 1 ∧
    (unmergeHulls res.2 res.1).1.Valid ∧
    (unmergeHulls res.2 res.1).2.Valid ∧
    (unmergeHulls res.2 res.1).1.toList = tL.toList ∧
    (unmergeHulls res.2 res.1).2.toList = tR.toList ∧
    mergeHullsVisits tL tR ≤ 9 * tL.height + 11 * tR.height + 8 ∧
    unmergeHullsVisits res.2 res.1 ≤ 8 * res.1.height + 2 * tL.height + 2 * tR.height + 8 := by
  have hLneL : tL.toList ≠ [] := HullBST.toList_eq_nil_iff.not.mpr hLne
  have hRneL : tR.toList ≠ [] := HullBST.toList_eq_nil_iff.not.mpr hRne
  have hLmax : tL.maxElem? = some (tL.toList.getLast hLneL) := by
    rw [hL.1.1.2.2.1.maxElem?_eq_getLast?, List.getLast?_eq_some_getLast hLneL]
  have hRmin : tR.minElem? = some (tR.toList.head hRneL) := by
    rw [hR.1.1.2.2.1.minElem?_eq_head?, List.head?_eq_some_head hRneL]
  have hLmin : tL.minElem? = some (tL.toList.head hLneL) := by
    rw [hL.1.1.2.2.1.minElem?_eq_head?, List.head?_eq_some_head hLneL]
  let pMax := tL.toList.getLast hLneL
  let qMin := tR.toList.head hRneL
  have hlex_LR : ∀ a ∈ tL.toList, ∀ b ∈ tR.toList, a.x < b.x ∨ (a.x = b.x ∧ a.y ≤ b.y) :=
    fun a ha b hb ↦ hlex a (hL.2.1 a ha) b (hR.2.1 b hb)
  -- Step 1: characterize `(rTied, tR', vPop)` for tied vs. strictly separated `x`-coordinates.
  have hstep1 : ∃ (rTied tR' : HullBST ι) (vPop : ℕ),
      (if pMax.x = qMin.x then
        match tR with
        | .nil => (HullBST.nil, HullBST.nil)
        | .node rp _ _ _ rl rr =>
            let r := HullBST.splitMin rp rl rr
            (HullBST.singleton r.1, r.2)
       else (HullBST.nil, tR)) = (rTied, tR') ∧
      (if pMax.x = qMin.x then
        match tR with
        | .nil => (1, HullBST.nil, HullBST.nil)
        | .node rp _ _ _ rl rr =>
            let r := HullBST.splitMin rp rl rr
            (HullBST.splitMinVisits rl, HullBST.singleton r.1, r.2)
       else (0, HullBST.nil, tR)) = (vPop, rTied, tR') ∧
      rTied.Valid ∧ tR'.Valid ∧
      rTied.height ≤ 1 ∧ tR'.height ≤ tR.height ∧ vPop ≤ tR.height ∧
      rTied.toList ++ tR'.toList = tR.toList ∧
      (∀ a ∈ tL.toList, ∀ b ∈ tR'.toList, a.x < b.x) ∧
      (∀ a ∈ rTied.toList, ∀ b ∈ tR'.toList, a.x < b.x) ∧
      (∀ u ∈ rTied.toList, u.x = pMax.x ∧ pMax.y ≤ u.y) ∧
      IsLowerRightChain (tR'.toList.map HullPoint.toProd) := by
    by_cases htie : pMax.x = qMin.x
    · cases hr_eq : tR with
      | nil => exact absurd hr_eq hRne
      | node rp rh rmi rma rl rr =>
        subst hr_eq
        obtain ⟨hsmV, hsmL, hsmLt, hsmHi, _, hsmVis⟩ := HullBST.splitMin_spec hR.1.1
        let m := (HullBST.splitMin rp rl rr).1
        let rest := (HullBST.splitMin rp rl rr).2
        have hm_eq : m = qMin := by
          have hq : qMin = (HullBST.node rp rh rmi rma rl rr).toList.head hRneL := rfl
          rw [hq, List.head_eq_getElem_zero]
          have h0 : (HullBST.node rp rh rmi rma rl rr).toList[0]'(List.length_pos_of_ne_nil hRneL) =
              (m :: rest.toList)[0]'(by simp) := by congr 1; exact hsmL.symm
          rw [h0]; rfl
        have hsep' : ∀ a ∈ tL.toList, ∀ b ∈ rest.toList, a.x < b.x := by
          intro a ha b hb
          have hale : a.x ≤ pMax.x := by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
            simp only [pMax, List.getLast_eq_getElem]
            rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (List.pairwise_iff_getElem.mp hL.1.1.2.2.2.pairwise_lt
                i (tL.toList.length - 1) hi (by omega) hlt)
          have hmb : m.x < b.x := hsmLt b hb
          rw [hm_eq] at hmb
          linarith
        have hchainR' : IsLowerRightChain (rest.toList.map HullPoint.toProd) := by
          have hpw := hR.1.2.1
          rw [← hsmL, List.map_cons, List.pairwise_cons] at hpw
          refine ⟨hpw.2, fun i hi ↦ ?_⟩
          have hi' : i + 1 + 2 < ((HullBST.node rp rh rmi rma rl rr).toList.map
              HullPoint.toProd).length := by
            rw [← hsmL, List.length_map, List.length_cons]
            rw [List.length_map] at hi
            dsimp only [rest] at hi; omega
          have hc := hR.1.2.2 (i + 1) hi'
          simpa [← hsmL] using hc
        refine ⟨HullBST.singleton m, rest, HullBST.splitMinVisits rl,
          by simp [htie, m, rest], by simp [htie, m, rest],
          HullBST.valid_singleton m, hsmV, by simp only [HullBST.height_singleton]; omega,
          hsmHi, hsmVis,
          by simpa [HullBST.toList_singleton] using hsmL, hsep',
          (fun a ha b hb ↦ by
            simp only [HullBST.toList_singleton, List.mem_singleton] at ha
            subst ha; exact hsmLt b hb),
          (fun u hu ↦ by
            simp only [HullBST.toList_singleton, List.mem_singleton] at hu; subst hu
            rw [hm_eq]
            rcases hlex_LR pMax (List.getLast_mem hLneL) qMin (List.head_mem hRneL) with
                hlt | ⟨_, hyle⟩
            · linarith
            · exact ⟨htie.symm, hyle⟩),
          hchainR'⟩
    · have hsep' : ∀ a ∈ tL.toList, ∀ b ∈ tR.toList, a.x < b.x := by
        intro a ha b hb
        have hale : a.x ≤ pMax.x := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          simp only [pMax, List.getLast_eq_getElem]
          rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp hL.1.1.2.2.2.pairwise_lt
              i (tL.toList.length - 1) hi (by omega) hlt)
        have hge : qMin.x ≤ b.x := by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
          simp only [qMin, List.head_eq_getElem_zero]
          rcases Nat.eq_zero_or_pos j with rfl | hpos
          · exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp hR.1.1.2.2.2.pairwise_lt
              0 j (List.length_pos_of_ne_nil hRneL) hj hpos)
        rcases hlex_LR pMax (List.getLast_mem hLneL) qMin (List.head_mem hRneL) with hlt | ⟨heq, _⟩
        · linarith
        · exact absurd heq htie
      refine ⟨.nil, tR, 0, by simp [htie], by simp [htie],
        HullBST.valid_nil, hR.1.1, by simp, le_rfl, Nat.zero_le _,
        by simp, hsep', (fun _ h ↦ by cases h), (fun _ h ↦ by cases h), hR.1.2⟩
  obtain ⟨rTied, tR', vPop, hstep1_eq, hstep1_vis, hrTiedV, htR'V, hrTiedH, htR'H, hvPop,
    hrList, hsep', hrTied_sep, hrTied_dom, hchainR'⟩ := hstep1
  -- Unfold `mergeHulls` and `mergeHullsVisits` and case-split on `tR'`:
  dsimp only
  unfold mergeHulls mergeHullsVisits
  rw [hLmax, hRmin]
  dsimp only
  rw [hstep1_eq, hstep1_vis]
  dsimp only
  cases htR'_eq : tR' with
  | nil =>
    dsimp only
    -- Case `allLeft`: `tR' = nil`, so `tR.toList = rTied.toList` (all weakly dominated by `pMax`).
    have hhull_union : IsLowerRightConvexHull (hullCoordSet tL.toList ∪ hullCoordSet tR.toList)
        (hullCoordSet tL.toList) := by
      have hsub_tL : hullCoordSet tL.toList ⊆ hullCoordSet tL.toList ∪ hullCoordSet tR.toList :=
        Finset.subset_union_left
      refine ⟨hsub_tL, fun q hq ↦ ?_⟩
      constructor
      · intro hqnot
        rcases Finset.mem_union.mp hq with hqL | hqR
        · exact absurd hqL hqnot
        · obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hqR
          rw [← hrList, htR'_eq, HullBST.toList_nil, List.append_nil] at hu
          obtain ⟨hx, hy⟩ := hrTied_dom u hu
          have hpM : pMax.toProd ∈ hullCoordSet tL.toList :=
            mem_hullCoordSet.mpr ⟨pMax, List.getLast_mem hLneL, rfl⟩
          have hne : pMax.toProd ≠ u.toProd := fun heq ↦ hqnot (heq ▸ hpM)
          exact Or.inl ⟨pMax.toProd, hpM, hne, by change (u.x : ℝ) ≤ pMax.x; rw [hx],
            Rat.cast_le.mpr hy⟩
      · intro hcov hqL
        exact (hL.2.2.2 q (hL.2.2.1 hqL)).mpr hcov hqL
    have hhull_all : IsHullOf (ptsL ++ ptsR) tL :=
      ⟨hL.1, fun p hp ↦ List.mem_append_left _ (hL.2.1 p hp), by
        rw [hullCoordSet_append]
        exact isLowerRightConvexHull_union_of_hulls hL.2.2 hR.2.2 hhull_union⟩
    refine ⟨hhull_all, hLne,
      ⟨HullBST.valid_nil, hrTiedV, rfl, rfl, by simpa [htR'_eq] using hrList⟩,
      by simp, by omega,
      hL.1.1, hrTiedV, rfl, by simpa [unmergeHulls, htR'_eq] using hrList,
      by omega, by simp [unmergeHullsVisits]⟩
  | node q' hq' mi' ma' l' r' =>
    dsimp only
    have htR'ne : HullBST.node q' hq' mi' ma' l' r' ≠ .nil := by simp
    have htR'neL : (HullBST.node q' hq' mi' ma' l' r').toList ≠ [] :=
      HullBST.toList_eq_nil_iff.not.mpr htR'ne
    rw [htR'_eq] at htR'V htR'H hrList hsep' hrTied_sep hchainR'
    have hR'min : (HullBST.node q' hq' mi' ma' l' r').minElem? =
        some ((HullBST.node q' hq' mi' ma' l' r').toList.head htR'neL) := by
      rw [htR'V.2.2.1.minElem?_eq_head?, List.head?_eq_some_head htR'neL]
    rw [hLmin, hR'min]
    dsimp only
    set pMin := tL.toList.head hLneL
    set qMin' := (HullBST.node q' hq' mi' ma' l' r').toList.head htR'neL
    by_cases hdom : qMin'.y ≤ pMin.y
    · -- Case `allRight`: `qMin'` dominates every point of `tL` AND every point of `rTied`!
      simp only [hdom, ↓reduceIte]
      have hqMin'_dom_L : ∀ a ∈ tL.toList, a.x < qMin'.x ∧ qMin'.y ≤ a.y := by
        intro a ha
        have hay : pMin.y ≤ a.y := by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
          simp only [pMin, List.head_eq_getElem_zero]
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · exact le_rfl
          · exact le_of_lt (chain_y_lt_of_x_lt hL.1.2 (List.getElem_mem _) (List.getElem_mem _)
              (List.pairwise_iff_getElem.mp hL.1.1.2.2.2.pairwise_lt 0 i
                (List.length_pos_of_ne_nil hLneL) hi hpos))
        exact ⟨hsep' a ha qMin' (List.head_mem htR'neL), le_trans hdom hay⟩
      have hhull_union : IsLowerRightConvexHull (hullCoordSet tL.toList ∪ hullCoordSet tR.toList)
          (hullCoordSet (HullBST.node q' hq' mi' ma' l' r').toList) := by
        refine ⟨fun z hz ↦ Finset.mem_union_right _ (by
          obtain ⟨b, hb, rfl⟩ := mem_hullCoordSet.mp hz
          exact mem_hullCoordSet.mpr ⟨b, hrList ▸ List.mem_append_right _ hb, rfl⟩), fun q hq ↦ ?_⟩
        constructor
        · intro hqnot
          have hqM : qMin'.toProd ∈ hullCoordSet (HullBST.node q' hq' mi' ma' l' r').toList :=
            mem_hullCoordSet.mpr ⟨qMin', List.head_mem htR'neL, rfl⟩
          rcases Finset.mem_union.mp hq with hqL | hqR
          · obtain ⟨a, ha, rfl⟩ := mem_hullCoordSet.mp hqL
            obtain ⟨hax, hay⟩ := hqMin'_dom_L a ha
            exact Or.inl ⟨qMin'.toProd, hqM,
              fun heq ↦ by
                have h1 := congrArg Prod.fst heq
                have h2 : (a.x : ℝ) < (qMin'.x : ℝ) := Rat.cast_lt.mpr hax
                change (qMin'.x : ℝ) = (a.x : ℝ) at h1
                linarith,
              le_of_lt (Rat.cast_lt.mpr hax), Rat.cast_le.mpr hay⟩
          · obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hqR
            rw [← hrList] at hu
            rcases List.mem_append.mp hu with huT | huR'
            · obtain ⟨hux, huy⟩ := hrTied_dom u huT
              obtain ⟨hpx, hpy⟩ := hqMin'_dom_L pMax (List.getLast_mem hLneL)
              exact Or.inl ⟨qMin'.toProd, hqM,
                fun heq ↦ by
                  have h1 := congrArg Prod.fst heq
                  have : (pMax.x : ℝ) < (qMin'.x : ℝ) := Rat.cast_lt.mpr hpx
                  change (qMin'.x : ℝ) = (u.x : ℝ) at h1
                  rw [hux] at h1; linarith,
                le_of_lt (Rat.cast_lt.mpr (hux ▸ hpx)), Rat.cast_le.mpr (le_trans hpy huy)⟩
            · exact absurd (mem_hullCoordSet.mpr ⟨u, huR', rfl⟩) hqnot
        · intro hcov hqIn
          obtain ⟨b, hb, rfl⟩ := mem_hullCoordSet.mp hqIn
          have hbR : b ∈ tR.toList := hrList ▸ List.mem_append_right _ hb
          have hcovR : (∃ r ∈ hullCoordSet tR.toList, Dominates r b.toProd) ∨
              (∃ a ∈ hullCoordSet tR.toList, ∃ c ∈ hullCoordSet tR.toList,
                OnOrAboveSegment a b.toProd c) := by
            have hsub : hullCoordSet (HullBST.node q' hq' mi' ma' l' r').toList ⊆
                hullCoordSet tR.toList := fun z hz ↦ by
              obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hz
              exact mem_hullCoordSet.mpr ⟨u, hrList ▸ List.mem_append_right _ hu, rfl⟩
            rcases hcov with ⟨r, hr, hd⟩ | ⟨a, ha, c, hc, hs⟩
            · exact Or.inl ⟨r, hsub hr, hd⟩
            · exact Or.inr ⟨a, hsub ha, c, hsub hc, hs⟩
          exact (hR.2.2.2 b.toProd (hR.2.2.1 (mem_hullCoordSet.mpr ⟨b, hbR, rfl⟩))).mpr hcovR
            (mem_hullCoordSet.mpr ⟨b, hbR, rfl⟩)
      have hhull_all : IsHullOf (ptsL ++ ptsR) (HullBST.node q' hq' mi' ma' l' r') :=
        ⟨⟨htR'V, hchainR'⟩,
          fun p hp ↦ List.mem_append_right _ (hR.2.1 p (hrList ▸ List.mem_append_right _ hp)),
          by
            rw [hullCoordSet_append]
            exact isLowerRightConvexHull_union_of_hulls hL.2.2 hR.2.2 hhull_union⟩
      obtain ⟨hcatV, hcatL, hcatVis⟩ := HullBST.concat_spec hrTiedV htR'V hrTied_sep
      refine ⟨hhull_all, htR'ne,
        ⟨hL.1.1, hrTiedV, rfl, hrTied_sep, hrList⟩,
        le_rfl, by omega,
        hL.1.1, hcatV, rfl, by simpa [unmergeHulls, hcatL] using hrList,
        by omega, by simp only [unmergeHullsVisits]; omega⟩
    · -- Case `bridged`: `pMin.y < qMin'.y`, invoke `findBridge`!
      simp only [hdom, ↓reduceIte]
      push Not at hdom
      have hR'tree : (HullBST.node q' hq' mi' ma' l' r').IsHullTree := ⟨htR'V, hchainR'⟩
      obtain ⟨pStar, qStar, hbr_eq, hB, hbrVis⟩ :=
        findBridge_spec hL.1 hR'tree hLne htR'ne hsep' (fun a b ha hb ↦ by
          rw [hLmin] at ha; rw [hR'min] at hb
          simp only [Option.some.injEq] at ha hb
          subst ha; subst hb; exact hdom)
      rw [hbr_eq]
      dsimp only
      obtain ⟨hlKV, hlDV, hlList, hlK_le, hlD_gt, hlKH, hlDH, hlVis⟩ :=
        HullBST.splitLe_spec pStar.x hL.1.1
      obtain ⟨hrDV, hrKV, hrList', hrD_lt, hrK_ge, hrDH, hrKH, hrVis⟩ :=
        HullBST.splitLt_spec qStar.x htR'V
      set lKeep := (HullBST.splitLe pStar.x tL).1
      set lDrop := (HullBST.splitLe pStar.x tL).2
      set rDrop' := (HullBST.splitLt qStar.x (HullBST.node q' hq' mi' ma' l' r')).1
      set rKeep := (HullBST.splitLt qStar.x (HullBST.node q' hq' mi' ma' l' r')).2
      have hrT_sep' : ∀ a ∈ rTied.toList, ∀ b ∈ rDrop'.toList, a.x < b.x := fun a ha b hb ↦
        hrTied_sep a ha b (hrList' ▸ List.mem_append_left _ hb)
      obtain ⟨hrDropV, hrDropL, hrDropVis⟩ := HullBST.concat_spec hrTiedV hrDV hrT_sep'
      have hsep_KR : ∀ a ∈ lKeep.toList, ∀ b ∈ rKeep.toList, a.x < b.x := fun a ha b hb ↦
        hsep' a (hlList ▸ List.mem_append_left _ ha) b (hrList' ▸ List.mem_append_right _ hb)
      obtain ⟨hMV, hML, hMVis⟩ := HullBST.concat_spec hlKV hrKV hsep_KR
      obtain ⟨hchainM, hhullM'⟩ := bridge_merge_isHull hL.1.2 hchainR' hsep' hB hlList hrList'
        hlK_le hlD_gt hrD_lt hrK_ge
      -- Lift `hullCoordSet tL ∪ hullCoordSet tR'` to `hullCoordSet tL ∪ hullCoordSet tR`.
      have hhull_union : IsLowerRightConvexHull (hullCoordSet tL.toList ∪ hullCoordSet tR.toList)
          (hullCoordSet (HullBST.concat lKeep rKeep).toList) := by
        rw [hML]
        have hsub : hullCoordSet (lKeep.toList ++ rKeep.toList) ⊆
            hullCoordSet tL.toList ∪ hullCoordSet tR.toList := by
          intro z hz
          obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hz
          rcases List.mem_append.mp hu with h1 | h2
          · exact Finset.mem_union_left _
              (mem_hullCoordSet.mpr ⟨u, hlList ▸ List.mem_append_left _ h1, rfl⟩)
          · exact Finset.mem_union_right _
              (mem_hullCoordSet.mpr ⟨u, hrList ▸ List.mem_append_right _
                (hrList' ▸ List.mem_append_right _ h2), rfl⟩)
        refine ⟨hsub, fun q hq ↦ ?_⟩
        constructor
        · intro hqnot
          by_cases hqIn' : q ∈ hullCoordSet tL.toList ∪
              hullCoordSet (HullBST.node q' hq' mi' ma' l' r').toList
          · exact (hhullM'.2 q hqIn').mp hqnot
          · -- `q` comes from `rTied`: dominated by `pMax` (and hence covered via `pMax ∈ tL`).
            have hqR : q ∈ hullCoordSet tR.toList := by
              rcases Finset.mem_union.mp hq with h1 | h2
              · exact absurd (Finset.mem_union_left _ h1) hqIn'
              · exact h2
            obtain ⟨u, hu, rfl⟩ := mem_hullCoordSet.mp hqR
            rw [← hrList] at hu
            rcases List.mem_append.mp hu with huT | huR'
            · obtain ⟨hux, huy⟩ := hrTied_dom u huT
              -- `pMax.toProd ∈ hullCoordSet tL`, so it is in `lKeep ++ rKeep` or covered.
              have hpMax_in : pMax.toProd ∈ hullCoordSet tL.toList ∪
                  hullCoordSet (HullBST.node q' hq' mi' ma' l' r').toList :=
                Finset.mem_union_left _ (mem_hullCoordSet.mpr ⟨pMax, List.getLast_mem hLneL, rfl⟩)
              by_cases hpM : pMax.toProd ∈ hullCoordSet (lKeep.toList ++ rKeep.toList)
              · exact Or.inl ⟨pMax.toProd, hpM, fun heq ↦ hqnot (heq ▸ hpM),
                  by change (u.x : ℝ) ≤ pMax.x; rw [hux], Rat.cast_le.mpr huy⟩
              · -- `pMax` is covered by `lKeep ++ rKeep` via `ChainEpi`, and `u` is above `pMax`.
                have hneM : (lKeep.toList ++ rKeep.toList).map HullPoint.toProd ≠ [] := by
                  intro hemp
                  have hp_in : pStar ∈ lKeep.toList := by
                    have h := hB.1; rw [← hlList] at h
                    rcases List.mem_append.mp h with h1 | h2
                    · exact h1
                    · linarith [hlD_gt pStar h2]
                  have : pStar.toProd ∈ (lKeep.toList ++ rKeep.toList).map HullPoint.toProd :=
                    List.mem_map_of_mem (List.mem_append_left _ hp_in)
                  rw [hemp] at this; cases this
                have hpE : ChainEpi ((lKeep.toList ++ rKeep.toList).map HullPoint.toProd) hneM
                    pMax.toProd := by
                  rw [mem_chainEpi_iff hchainM hneM]
                  rcases (hhullM'.2 pMax.toProd hpMax_in).mp hpM with
                      ⟨r, hr, hd⟩ | ⟨a, ha, b, hb, hs⟩
                  · obtain ⟨r', hr', rfl⟩ := mem_hullCoordSet.mp hr
                    exact Or.inr (Or.inl ⟨r'.toProd, List.mem_map_of_mem hr', hd⟩)
                  · obtain ⟨a', ha', rfl⟩ := mem_hullCoordSet.mp ha
                    obtain ⟨b', hb', rfl⟩ := mem_hullCoordSet.mp hb
                    exact Or.inr (Or.inr ⟨a'.toProd, List.mem_map_of_mem ha',
                      b'.toProd, List.mem_map_of_mem hb', hs⟩)
                have huE : ChainEpi ((lKeep.toList ++ rKeep.toList).map HullPoint.toProd) hneM
                    u.toProd := by
                  refine ⟨by change (u.x : ℝ) ≤ _; rw [hux]; exact hpE.1,
                    le_trans hpE.2.1 (Rat.cast_le.mpr huy), fun i hi ↦ ?_⟩
                  have hc := hpE.2.2 i hi
                  have h1 :=
                    (List.pairwise_iff_getElem.mp hchainM.1 i (i + 1) (by omega) hi (by omega)).1
                  have h2 : (u.y : ℝ) ≥ pMax.y := Rat.cast_le.mpr huy
                  have h3 : (u.x : ℝ) = pMax.x := congrArg Rat.cast hux
                  simp only [cross2D_eq_det] at hc ⊢
                  simp only [HullPoint.toProd_fst, HullPoint.toProd_snd] at hc ⊢
                  rw [h3]
                  nlinarith only [hc, h1, h2]
                rw [mem_chainEpi_iff hchainM hneM] at huE
                rcases huE with hmem | ⟨r, hr, hd⟩ | ⟨a, ha, b, hb, hs⟩
                · obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hmem
                  exact absurd (mem_hullCoordSet.mpr ⟨w, hw, hweq⟩) hqnot
                · obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
                  exact Or.inl ⟨r'.toProd, mem_hullCoordSet.mpr ⟨r', hr', rfl⟩, hd⟩
                · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
                  obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
                  exact Or.inr ⟨a'.toProd, mem_hullCoordSet.mpr ⟨a', ha', rfl⟩,
                    b'.toProd, mem_hullCoordSet.mpr ⟨b', hb', rfl⟩, hs⟩
            · exact absurd (Finset.mem_union_right _ (mem_hullCoordSet.mpr ⟨u, huR', rfl⟩)) hqIn'
        · intro hcov hqIn
          exact (hhullM'.2 q (hhullM'.1 hqIn)).mpr hcov hqIn
      have hhull_all : IsHullOf (ptsL ++ ptsR) (HullBST.concat lKeep rKeep) :=
        ⟨⟨hMV, by rw [hML]; exact hchainM⟩,
          fun p hp ↦ by
            rw [hML] at hp
            rcases List.mem_append.mp hp with h1 | h2
            · exact List.mem_append_left _ (hL.2.1 p (hlList ▸ List.mem_append_left _ h1))
            · exact List.mem_append_right _ (hR.2.1 p (hrList ▸ List.mem_append_right _
                (hrList' ▸ List.mem_append_right _ h2))),
          by
            rw [hullCoordSet_append]
            exact isLowerRightConvexHull_union_of_hulls hL.2.2 hR.2.2 hhull_union⟩
      have hMne : HullBST.concat lKeep rKeep ≠ .nil := by
        intro hemp
        have hnil : lKeep.toList ++ rKeep.toList = [] := by
          have h0 : (HullBST.concat lKeep rKeep).toList = [] := by rw [hemp]; rfl
          rwa [hML] at h0
        have hp_in : pStar ∈ lKeep.toList := by
          have h := hB.1; rw [← hlList] at h
          rcases List.mem_append.mp h with h1 | h2
          · exact h1
          · linarith [hlD_gt pStar h2]
        have hmem : pStar ∈ lKeep.toList ++ rKeep.toList := List.mem_append_left _ hp_in
        rw [hnil] at hmem
        cases hmem
      -- Now establish `MergeInfo.ValidFor` and deduce `unmergeHulls` via `unmergeHulls_spec`!
      have hsep_lK_lD : ∀ a ∈ lKeep.toList, ∀ b ∈ lDrop.toList, a.x < b.x := fun a ha b hb ↦
        lt_of_le_of_lt (hlK_le a ha) (hlD_gt b hb)
      have hsep_rD_rK : ∀ a ∈ (HullBST.concat rTied rDrop').toList, ∀ b ∈ rKeep.toList,
          a.x < b.x := by
        intro a ha b hb
        rw [hrDropL] at ha
        rcases List.mem_append.mp ha with h1 | h2
        · exact hrTied_sep a h1 b (hrList' ▸ List.mem_append_right _ hb)
        · exact lt_of_lt_of_le (hrD_lt a h2) (hrK_ge b hb)
      have hinfoV : (⟨.bridged pStar.x, lDrop, HullBST.concat rTied rDrop'⟩ : MergeInfo ι).ValidFor
          (HullBST.concat lKeep rKeep).toList tL.toList tR.toList :=
        ⟨hlDV, hrDropV, lKeep.toList, rKeep.toList, hML.symm, hlK_le,
          fun b hb ↦ lt_of_lt_of_le (hsep' pStar hB.1 qStar hB.2.1) (hrK_ge b hb),
          hsep_lK_lD, hsep_rD_rK, hlList,
          by simp only [hrDropL, List.append_assoc, hrList', hrList]⟩
      obtain ⟨hcLV, hcRV, hcLL, hcRL, hcVis⟩ := unmergeHulls_spec hMV hinfoV
      dsimp only at hcVis
      have htR_pos : 1 ≤ tR.height := by
        have h1 : 1 ≤ (HullBST.node q' hq' mi' ma' l' r').height := by
          have := htR'V.1.1
          simp only [HullBST.height_node] at this ⊢
          omega
        omega
      have hrDropH : (HullBST.concat rTied rDrop').height ≤ tR.height + 1 := by
        have hle := HullBST.concat_height_le hrTiedV hrDV hrT_sep'
        omega
      refine ⟨hhull_all, hMne, hinfoV, hlDH, hrDropH, hcLV, hcRV, hcLL, hcRL,
        by omega, by omega⟩

end Bridge

end Papers.arxiv_2210_10583
