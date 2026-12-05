module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13057.GraphClassesThreshold
public import Papers.arxiv_2210_13057.Split

/-!
# Section 3.2 (Part 1): Verifying Universal/Isolated Peeling in `O(sort(n) + scan(m))` I/Os

This module implements the repaired Algorithm 4 (`algo:p4threshold`) in the first-order
external-memory model (`emThresholdPeel`) and proves **Proposition 3** (`prop_universal_isolated`,
Section 3.2 of `arXiv:2210.13057`): given the `α`-relabeled directed edge list `dirEdgeArray W H`
for a non-decreasing degree ordering `α`, checking whether `G` is a threshold graph takes
`O(sort(n) + scan(m))` I/Os (`≤ 20 * sortIO M B n + scanIO B (2 * m)`), with no `sort(m)` term.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Step 1: Computing per-vertex `(|L(v)|, min H(v))` and `n_iso0` in one scan -/

/-- Per-vertex peeling summary array of length `n`:
entry `v` stores `(v, |L(v)|, [L(v) = ∅ ∧ H(v) ≠ ∅], min H(v) or 0)`. -/
@[expose]
def peelSummaryArray (W : ℕ) [NeZero W] {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] : List (EMElem W) :=
  (List.finRange n).map fun v =>
    mkElem W v.val
      (lowerNeighbors H (Equiv.refl (Fin n)) v).card
      (if lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
          (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then 1 else 0)
      (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
        ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val else 0)

/-- Two-stream step scanning `V = [0 .. n - 1]` against `dirEdgeArray W H` to produce
`peelSummaryArray W H` and `initialIsolatedCount H id`.
State: `(lowCnt, minHi, nIso)`. -/
@[expose]
def peelCollectStep {W : ℕ} [NeZero W] :
    (Fin W × Option (Fin W) × Fin W) → Option (EMElem W) → Option (EMElem W) →
      (Fin W × Option (Fin W) × Fin W) × Bool × Bool × Option (EMElem W)
  | (lc, mh, ni), some v, some e =>
      if e.f0.val < v.f0.val then
        ((lc, mh, ni), false, true, none)
      else if e.f0.val = v.f0.val then
        if e.f1.val < v.f0.val then
          ((finOfNat W (lc.val + 1), mh, ni), false, true, none)
        else
          let mh' := match mh with | some m => some m | none => some e.f1
          ((lc, mh', ni), false, true, none)
      else
        let isIso0 := decide (lc.val = 0) && mh.isNone
        let ni' := if isIso0 then finOfNat W (ni.val + 1) else ni
        let flag := if lc.val = 0 ∧ mh.isSome then 1 else 0
        let minVal := (mh.getD ⟨0, NeZero.pos W⟩).val
        ((⟨0, NeZero.pos W⟩, none, ni'), true, false,
          some (mkElem W v.f0.val lc.val flag minVal))
  | (lc, mh, ni), some v, none =>
      let isIso0 := decide (lc.val = 0) && mh.isNone
      let ni' := if isIso0 then finOfNat W (ni.val + 1) else ni
      let flag := if lc.val = 0 ∧ mh.isSome then 1 else 0
      let minVal := (mh.getD ⟨0, NeZero.pos W⟩).val
      ((⟨0, NeZero.pos W⟩, none, ni'), true, false,
        some (mkElem W v.f0.val lc.val flag minVal))
  | st, none, some _ => (st, false, true, none)
  | st, none, none => (st, false, false, none)

private theorem runTwoStream_peelCollect_vert {W n : ℕ} [NeZero W] (hnW : n < W)
    (v : Fin n) (vt : List (EMElem W)) (rest : List (EMElem W))
    (hrest : ∀ e ∈ rest, v.val < e.f0.val)
    (ns : List (Fin n)) (hns_pw : ns.Pairwise (· < ·)) (hns_ne : ∀ u ∈ ns, u ≠ v)
    (lc0 : ℕ) (mh0 : Option (Fin W)) (ni0 : Fin W)
    (hlc_lt : lc0 + (ns.filter (· < v)).length < W)
    (hmh0 : ∀ m, mh0 = some m → m.val < n ∧ ∀ u ∈ ns, v < u → m.val < u.val) :
    let edges := ns.map fun u => mkElem W v.val u.val 0 0
    let lcF := lc0 + (ns.filter (· < v)).length
    let mhF : Option (Fin W) := match mh0 with
      | some m => some m
      | none => (ns.filter (v < ·)).head?.map fun u => ⟨u.val, by omega⟩
    let niF := if lcF = 0 ∧ mhF.isNone then finOfNat W (ni0.val + 1) else ni0
    let elem := mkElem W v.val lcF (if lcF = 0 ∧ mhF.isSome then 1 else 0)
      (mhF.getD ⟨0, NeZero.pos W⟩).val
    runTwoStream (peelCollectStep (W := W)) (⟨lc0, by omega⟩, mh0, ni0)
        (mkElem W v.val 0 0 0 :: vt) (edges ++ rest) =
      let r := runTwoStream (peelCollectStep (W := W)) (⟨0, NeZero.pos W⟩, none, niF) vt rest
      (r.1, elem :: r.2) := by
  induction ns generalizing lc0 mh0 with
  | nil =>
      dsimp only
      simp only [List.map_nil, List.nil_append, List.filter_nil, List.length_nil, Nat.add_zero,
        List.head?_nil, Option.map_none]
      cases rest with
      | nil =>
          rw [runTwoStream_cons_nil]
          simp only [peelCollectStep, mkElem_eq_mk,
            finOfNat_val (by omega : v.val < W)]
          cases mh0 <;> simp [Option.isNone, Option.isSome]
      | cons e et =>
          have hgt : v.val < e.f0.val := hrest e List.mem_cons_self
          have hnotlt : ¬ e.f0.val < v.val := by omega
          have hnoteq : e.f0.val ≠ v.val := by omega
          rw [runTwoStream_cons_cons]
          simp only [peelCollectStep, mkElem_eq_mk,
            finOfNat_val (by omega : v.val < W), hnotlt, hnoteq, ↓reduceIte]
          cases mh0 <;> simp [Option.isNone, Option.isSome]
  | cons u ut ih =>
      rw [List.pairwise_cons] at hns_pw
      have huv_ne : u ≠ v := hns_ne u List.mem_cons_self
      have hlt_or : u < v ∨ v < u := lt_or_gt_of_ne huv_ne
      simp only [List.map_cons, List.cons_append]
      rw [runTwoStream_cons_cons]
      have hvf0 : (mkElem W v.val 0 0 0).f0.val = v.val := finOfNat_val (by omega)
      have hef0 : (mkElem W v.val u.val 0 0).f0.val = v.val := finOfNat_val (by omega)
      have hef1 : (mkElem W v.val u.val 0 0).f1 = ⟨u.val, by omega⟩ :=
        Fin.ext (finOfNat_val (by omega))
      dsimp only [peelCollectStep]
      rw [hvf0, hef0, hef1]
      simp only [lt_irrefl, ↓reduceIte]
      rcases hlt_or with huv | hvu
      · have huv' : u.val < v.val := huv
        have hfn : finOfNat W (lc0 + 1) = ⟨lc0 + 1, by
            simp only [List.filter_cons, decide_eq_true_eq.mpr huv, ↓reduceIte,
              List.length_cons] at hlc_lt; omega⟩ := by
          ext; exact finOfNat_val (by
            simp only [List.filter_cons, decide_eq_true_eq.mpr huv, ↓reduceIte,
              List.length_cons] at hlc_lt; omega)
        simp only [huv', ↓reduceIte, hfn, Bool.not_true, Bool.false_or, Bool.false_eq_true]
        have hrec := ih hns_pw.2 (fun x hx => hns_ne x (List.mem_cons_of_mem u hx))
          (lc0 + 1) mh0 (by
            simp only [List.filter_cons, decide_eq_true_eq.mpr huv, ↓reduceIte,
              List.length_cons] at hlc_lt; omega)
          (fun m hm => ⟨(hmh0 m hm).1, fun x hx => (hmh0 m hm).2 x (List.mem_cons_of_mem u hx)⟩)
        have hadd : lc0 + 1 + (ut.filter (· < v)).length =
            lc0 + ((ut.filter (· < v)).length + 1) := by omega
        cases mh0 <;>
          simpa only [List.filter_cons, decide_eq_true_eq.mpr huv,
            decide_eq_false (not_lt.mpr huv.le), ↓reduceIte, Bool.false_eq_true,
            List.length_cons, hadd, Prod.mk.eta] using hrec
      · have hnot : ¬ u.val < v.val := by have : v.val < u.val := hvu; omega
        simp only [hnot, ↓reduceIte, Bool.not_true, Bool.false_or, Bool.false_eq_true]
        cases mh0 with
        | some m =>
            have hrec := ih hns_pw.2 (fun x hx => hns_ne x (List.mem_cons_of_mem u hx))
              lc0 (some m) (by
                simp only [List.filter_cons, decide_eq_false (not_lt.mpr hvu.le),
                  Bool.false_eq_true, ↓reduceIte] at hlc_lt; exact hlc_lt)
              (fun m' hm' => ⟨(hmh0 m' hm').1,
                fun x hx => (hmh0 m' hm').2 x (List.mem_cons_of_mem u hx)⟩)
            simpa only [List.filter_cons, decide_eq_false (not_lt.mpr hvu.le),
              decide_eq_true_eq.mpr hvu, Bool.false_eq_true, ↓reduceIte] using hrec
        | none =>
            have hrec := ih hns_pw.2 (fun x hx => hns_ne x (List.mem_cons_of_mem u hx))
              lc0 (some ⟨u.val, by omega⟩) (by
                simp only [List.filter_cons, decide_eq_false (not_lt.mpr hvu.le),
                  Bool.false_eq_true, ↓reduceIte] at hlc_lt; exact hlc_lt)
              (fun m' hm' => by
                simp only [Option.some.injEq] at hm'; subst hm'
                exact ⟨u.isLt, fun x hx _ => hns_pw.1 x hx⟩)
            simpa only [List.filter_cons, decide_eq_false (not_lt.mpr hvu.le),
              decide_eq_true_eq.mpr hvu, Bool.false_eq_true, ↓reduceIte, List.head?_cons,
              Option.map_some] using hrec

theorem runTwoStream_peelCollect_spec {W n : ℕ} [NeZero W] (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    let vs := (List.range n).map fun r => mkElem W r 0 0 0
    let r := runTwoStream (peelCollectStep (W := W))
      (⟨0, NeZero.pos W⟩, none, ⟨0, NeZero.pos W⟩) vs (dirEdgeArray W H)
    r.1.2.2.val = initialIsolatedCount H (Equiv.refl (Fin n)) ∧
      r.2 = peelSummaryArray W H := by
  have hgen : ∀ (vs : List (Fin n)) (ni0 : ℕ),
      vs.Pairwise (· < ·) →
      (hni : ni0 + vs.length ≤ n) →
      let edges := vs.flatMap fun v => (adjList H v).map fun u => mkElem W v.val u.val 0 0
      let r := runTwoStream (peelCollectStep (W := W))
        (⟨0, NeZero.pos W⟩, none, ⟨ni0, by omega⟩)
        (vs.map fun v => mkElem W v.val 0 0 0) edges
      r.1.2.2.val = ni0 + (vs.filter fun v =>
          decide (lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
            higherNeighbors H (Equiv.refl (Fin n)) v = ∅)).length ∧
        r.2 = vs.map fun v =>
          mkElem W v.val
            (lowerNeighbors H (Equiv.refl (Fin n)) v).card
            (if lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
                (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then 1 else 0)
            (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
              ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val else 0) := by
    intro vs
    induction vs with
    | nil =>
        intro ni0 _ _
        simp [runTwoStream_nil_nil]
    | cons v vt ih =>
        intro ni0 hpw hni
        rw [List.pairwise_cons] at hpw
        dsimp only
        simp only [List.map_cons, List.flatMap_cons]
        have hpw_adj' : (adjList H v).Pairwise (· < ·) := adjList_pairwise_lt H v
        have hne_adj : ∀ u ∈ adjList H v, u ≠ v := fun u hu h => by
          have hadj := (mem_adjList (G := H) (v := v) (u := u)).mp hu
          rw [h] at hadj; exact H.loopless.irrefl v hadj
        have hrest : ∀ e ∈ vt.flatMap (fun w =>
            (adjList H w).map fun u => mkElem W w.val u.val 0 0), v.val < e.f0.val := by
          intro e he
          simp only [List.mem_flatMap, List.mem_map] at he
          obtain ⟨w, hwt, u, _, rfl⟩ := he
          simp only [mkElem_eq_mk,
            finOfNat_val (by omega : w.val < W)]
          exact hpw.1 w hwt
        -- Characterize filter (< v) and filter (v < ·) on adjList H v
        have hlow_len : ((adjList H v).filter (· < v)).length =
            (lowerNeighbors H (Equiv.refl (Fin n)) v).card := by
          have hnd : ((adjList H v).filter (· < v)).Nodup := (adjList_nodup H v).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          congr 1; ext u
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_adjList,
            mem_lowerNeighbors, Equiv.refl_apply]
          tauto
        have hlow_le : ((adjList H v).filter (· < v)).length ≤ n := by
          rw [hlow_len]
          exact (Finset.card_le_univ _).trans (by simp)
        have hhi_eq : ∀ u : Fin n, u ∈ (adjList H v).filter (v < ·) ↔
            u ∈ higherNeighbors H (Equiv.refl (Fin n)) v := fun u => by
          simp only [List.mem_filter, decide_eq_true_eq, mem_adjList, mem_higherNeighbors,
            Equiv.refl_apply]
          tauto
        have hhi_head :
            (((adjList H v).filter (v < ·)).head?.map fun u => (⟨u.val, by omega⟩ : Fin W)) =
              if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
                some ⟨((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val, by omega⟩
              else none := by
          cases hfl : (adjList H v).filter (v < ·) with
          | nil =>
              have hemp : ¬ (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty := by
                rintro ⟨u, hu⟩
                have := (hhi_eq u).mpr hu; rw [hfl] at this; simp at this
              simp [hemp]
          | cons a at' =>
              have ha_mem : a ∈ higherNeighbors H (Equiv.refl (Fin n)) v :=
                (hhi_eq a).mp (by rw [hfl]; exact List.mem_cons_self)
              have hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty := ⟨a, ha_mem⟩
              have hpw_f : (a :: at').Pairwise (· < ·) := hfl ▸ hpw_adj'.filter _
              rw [List.pairwise_cons] at hpw_f
              have ha_min : (higherNeighbors H (Equiv.refl (Fin n)) v).min' hne = a := by
                apply le_antisymm
                · exact Finset.min'_le _ a ha_mem
                · refine Finset.le_min' _ _ _ fun x hx => ?_
                  have hxf : x ∈ a :: at' := hfl ▸ (hhi_eq x).mpr hx
                  rcases List.mem_cons.mp hxf with rfl | hxt
                  · exact le_rfl
                  · exact (hpw_f.1 x hxt).le
              simp [hne, ha_min]
        have hstep := runTwoStream_peelCollect_vert hnW v
          (vt.map fun w => mkElem W w.val 0 0 0)
          (vt.flatMap fun w => (adjList H w).map fun u => mkElem W w.val u.val 0 0)
          hrest (adjList H v) hpw_adj' hne_adj 0 none ⟨ni0, by omega⟩
          (by omega) (fun _ h => by simp at h)
        dsimp only at hstep
        rw [hstep, Nat.zero_add, hlow_len, hhi_head]
        have hiso_iff :
            ((lowerNeighbors H (Equiv.refl (Fin n)) v).card = 0 ∧
              (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
                some (⟨((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val, by omega⟩ :
                  Fin W)
              else none).isNone = true) ↔
            (lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
              higherNeighbors H (Equiv.refl (Fin n)) v = ∅) := by
          rw [Finset.card_eq_zero]
          by_cases hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty
          · simp [hne, Finset.nonempty_iff_ne_empty.mp hne]
          · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
        have hflag_iff :
            ((lowerNeighbors H (Equiv.refl (Fin n)) v).card = 0 ∧
              (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
                some (⟨((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val, by omega⟩ :
                  Fin W)
              else none).isSome = true) ↔
            (lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
              (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty) := by
          rw [Finset.card_eq_zero]
          by_cases hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty <;> simp [hne]
        have hgetD : ((if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
              some (⟨((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val, by omega⟩ : Fin W)
            else none).getD ⟨0, NeZero.pos W⟩).val =
            if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
              ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val else 0 := by
          by_cases hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty <;> simp [hne]
        set ni1 : ℕ := ni0 + if lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
            higherNeighbors H (Equiv.refl (Fin n)) v = ∅ then 1 else 0
        have hni_fin : (if (lowerNeighbors H (Equiv.refl (Fin n)) v).card = 0 ∧
            (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
              some (⟨((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val, by omega⟩ : Fin W)
            else none).isNone = true then finOfNat W (ni0 + 1) else ⟨ni0, by omega⟩) =
            ⟨ni1, by simp only [ni1]; split_ifs <;> simp at hni <;> omega⟩ := by
          ext
          by_cases h : lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
              higherNeighbors H (Equiv.refl (Fin n)) v = ∅
          · have h1 : (if (lowerNeighbors H (Equiv.refl (Fin n)) v).card = 0 ∧
                (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
                  some (⟨((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val, by omega⟩ :
                    Fin W)
                else none).isNone = true then finOfNat W (ni0 + 1) else ⟨ni0, by omega⟩) =
                finOfNat W (ni0 + 1) := by
              have h' := hiso_iff.mpr h; simp only [h', and_self, ↓reduceIte]
            rw [h1]; simp only [ni1, h, and_self, ↓reduceIte]
            exact finOfNat_val (by simp at hni; omega)
          · simp only [hiso_iff, h, ↓reduceIte, ni1, Nat.add_zero]
        rw [hni_fin]
        have ⟨hrec1, hrec2⟩ := ih ni1 hpw.2 (by
          simp only [ni1] at *; split_ifs <;> simp at hni <;> omega)
        refine ⟨?_, ?_⟩
        · rw [hrec1]
          simp only [List.filter_cons, ni1]
          by_cases h : lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
              higherNeighbors H (Equiv.refl (Fin n)) v = ∅
          · simp [h]; omega
          · simp [h]
        · rw [hrec2]
          simp only [hflag_iff, hgetD]
  have hvs_eq : ((List.range n).map fun r => mkElem W r 0 0 0) =
      (List.finRange n).map fun v => mkElem W v.val 0 0 0 := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2; simp
  have hpw_fr : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab; simp [Fin.lt_def, hab]
  have ⟨h1, h2⟩ := hgen (List.finRange n) 0 hpw_fr (by simp)
  dsimp only at h1 h2 ⊢
  rw [hvs_eq]
  rw [dirEdgeArray_eq_flatMap]
  refine ⟨?_, h2⟩
  rw [h1, Nat.zero_add]
  have hnd : ((List.finRange n).filter fun v =>
      decide (lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
        higherNeighbors H (Equiv.refl (Fin n)) v = ∅)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  rw [initialIsolatedCount_eq_card]
  congr 1; ext v
  simp

/-! ### Step 2: Filtering `S` and descending reverse-peel check -/

/-- Scan-map step filtering `peelSummaryArray W H` to `S` (entries `mkElem W (min H(v)) 0 0 0`
for vertices `v` with `L(v) = ∅ ∧ H(v) ≠ ∅`). -/
@[expose]
def peelFilterSStep {W : ℕ} [NeZero W] :
    Unit → EMElem W → Unit × Option (EMElem W)
  | (), e => ((), if e.f2.val = 1 then some (mkElem W e.f3.val 0 0 0) else none)

theorem stepBlock_peelFilterS_spec {W n : ℕ} [NeZero W] (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] :
    let listS := (stepBlock (peelFilterSStep (W := W)) () (peelSummaryArray W H)).2
    listS.length ≤ n ∧
      (∀ e ∈ listS, ∃ j : Fin n, e = mkElem W j.val 0 0 0) ∧
      (∀ j : Fin n, listS.count (mkElem W j.val 0 0 0) =
        newlyIsolatedCount H (Equiv.refl (Fin n)) j) := by
  have hgen : ∀ (l : List (EMElem W)),
      (stepBlock (peelFilterSStep (W := W)) () l).2 =
        (l.filter fun e => decide (e.f2.val = 1)).map fun e => mkElem W e.f3.val 0 0 0 := by
    intro l
    induction l with
    | nil => simp [stepBlock_nil]
    | cons a tl ih =>
        rw [stepBlock_cons]; dsimp only [peelFilterSStep]
        by_cases h1 : a.f2.val = 1
        · simp [h1, ih]
        · simp [h1, ih]
  dsimp only
  rw [hgen]
  have hlen_le : ((peelSummaryArray W H).filter fun e => decide (e.f2.val = 1)).length ≤ n := by
    have h1 := List.length_filter_le (fun e : EMElem W => decide (e.f2.val = 1))
      (peelSummaryArray W H)
    have h2 : (peelSummaryArray W H).length = n := by simp [peelSummaryArray]
    omega
  refine ⟨by rw [List.length_map]; exact hlen_le, ?_, ?_⟩
  · intro e he
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, peelSummaryArray] at he
    obtain ⟨_, ⟨⟨v, _, rfl⟩, hflag⟩, rfl⟩ := he
    by_cases hcond : lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
        (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty
    · simp only [hcond, ↓reduceDIte, mkElem_eq_mk,
        finOfNat_val (by omega : ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hcond.2).val < W)]
      exact ⟨(higherNeighbors H (Equiv.refl (Fin n)) v).min' hcond.2, rfl⟩
    · simp only [hcond, ↓reduceIte, mkElem_eq_mk,
      finOfNat_val (NeZero.pos W)] at hflag
      omega
  · intro j
    rw [peelSummaryArray, List.filter_map, List.map_map,
      List.count_eq_countP, List.countP_map, List.countP_filter]
    have hnd : ((List.finRange n).filter fun v =>
        decide (lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
          ∃ hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty,
            (higherNeighbors H (Equiv.refl (Fin n)) v).min' hne = j)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [newlyIsolatedCount_eq_card]
    have hcard : (Finset.univ.filter fun r : Fin n =>
        lowerNeighbors H (Equiv.refl (Fin n)) r = ∅ ∧
          ∃ hne : (higherNeighbors H (Equiv.refl (Fin n)) r).Nonempty,
            (higherNeighbors H (Equiv.refl (Fin n)) r).min' hne = j).card =
        ((List.finRange n).filter fun r : Fin n =>
          decide (lowerNeighbors H (Equiv.refl (Fin n)) r = ∅ ∧
            ∃ hne : (higherNeighbors H (Equiv.refl (Fin n)) r).Nonempty,
              (higherNeighbors H (Equiv.refl (Fin n)) r).min' hne = j)).length := by
      rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext r; simp
    rw [hcard, ← List.countP_eq_length_filter]
    apply List.countP_congr
    intro r _
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    by_cases hcond : lowerNeighbors H (Equiv.refl (Fin n)) r = ∅ ∧
        (higherNeighbors H (Equiv.refl (Fin n)) r).Nonempty
    · have h1 : (1 : ℕ) < W := by have := j.isLt; omega
      have hmin_lt : ((higherNeighbors H (Equiv.refl (Fin n)) r).min' hcond.2).val < W := by
        have := ((higherNeighbors H (Equiv.refl (Fin n)) r).min' hcond.2).isLt; omega
      have hf2 : (mkElem W r.val (lowerNeighbors H (Equiv.refl (Fin n)) r).card
          (if lowerNeighbors H (Equiv.refl (Fin n)) r = ∅ ∧
              (higherNeighbors H (Equiv.refl (Fin n)) r).Nonempty then 1 else 0)
          (if hne : (higherNeighbors H (Equiv.refl (Fin n)) r).Nonempty then
            ((higherNeighbors H (Equiv.refl (Fin n)) r).min' hne).val else 0)).f2.val = 1 := by
        simp only [hcond, and_self, ↓reduceIte, mkElem_eq_mk,
          finOfNat_val h1]
      have hf3 : (mkElem W r.val (lowerNeighbors H (Equiv.refl (Fin n)) r).card
          (if lowerNeighbors H (Equiv.refl (Fin n)) r = ∅ ∧
              (higherNeighbors H (Equiv.refl (Fin n)) r).Nonempty then 1 else 0)
          (if hne : (higherNeighbors H (Equiv.refl (Fin n)) r).Nonempty then
            ((higherNeighbors H (Equiv.refl (Fin n)) r).min' hne).val else 0)).f3.val =
          ((higherNeighbors H (Equiv.refl (Fin n)) r).min' hcond.2).val := by
        simp only [hcond.2, ↓reduceDIte, mkElem_eq_mk,
          finOfNat_val hmin_lt]
      rw [hf2, hf3]
      simp only [and_true]
      constructor
      · intro heq
        have hf0 := congrArg (fun e : EMElem W => e.f0.val) heq
        simp only [mkElem_eq_mk, finOfNat_val hmin_lt,
          finOfNat_val (by omega : j.val < W)] at hf0
        exact ⟨hcond.1, hcond.2, Fin.ext hf0⟩
      · rintro ⟨_, _, hmj⟩
        rw [hmj]
    · have h0 : (0 : ℕ) < W := NeZero.pos W
      simp only [hcond, ↓reduceIte, mkElem_eq_mk, finOfNat_val h0]
      constructor
      · rintro ⟨h01, _⟩; omega
      · rintro ⟨hL, hne, _⟩; exact absurd ⟨hL, hne⟩ hcond

/-- Two-stream step verifying `thresholdPeelCheck` in reverse order `(n - 1 .. 0)` against the
descending-sorted `S` array (emits `0` blocks). State: `(nF, nDel, ok)`. -/
@[expose]
def peelCheckStep {W : ℕ} [NeZero W] :
    (Fin W × Fin W × Bool) → Option (EMElem W) → Option (EMElem W) →
      (Fin W × Fin W × Bool) × Bool × Bool × Option (EMElem W)
  | (nF, nd, ok), some v, some s =>
      if v.f0.val < s.f0.val then
        ((nF, finOfNat W (nd.val + 1), ok), false, true, none)
      else if v.f1.val = 0 then
        ((nF, nd, ok), true, false, none)
      else
        let ok' := ok && decide (v.f1.val = nF.val - 1 - nd.val)
        ((nF, finOfNat W (nd.val + 1), ok'), true, false, none)
  | (nF, nd, ok), some v, none =>
      if v.f1.val = 0 then
        ((nF, nd, ok), true, false, none)
      else
        let ok' := ok && decide (v.f1.val = nF.val - 1 - nd.val)
        ((nF, finOfNat W (nd.val + 1), ok'), true, false, none)
  | st, none, some _ => (st, false, true, none)
  | st, none, none => (st, false, false, none)

private theorem peel_disjoint_card_le {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (i : Fin n) :
    initialIsolatedCount H (Equiv.refl (Fin n)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        newlyIsolatedCount H (Equiv.refl (Fin n)) j) ≤ n := by
  classical
  let A := Finset.univ.filter fun r : Fin n =>
    lowerNeighbors H (Equiv.refl (Fin n)) r = ∅ ∧ higherNeighbors H (Equiv.refl (Fin n)) r = ∅
  let B := Finset.univ.filter fun r : Fin n =>
    i < r ∧ (lowerNeighbors H (Equiv.refl (Fin n)) r).Nonempty
  let C := Finset.univ.filter fun r : Fin n =>
    lowerNeighbors H (Equiv.refl (Fin n)) r = ∅ ∧
      ∃ hne : (higherNeighbors H (Equiv.refl (Fin n)) r).Nonempty,
        i < (higherNeighbors H (Equiv.refl (Fin n)) r).min' hne
  have hB_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) = B.card := by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; ext r; simp [B]
  have hC_eq : (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      newlyIsolatedCount H (Equiv.refl (Fin n)) j) = C.card := by
    simp_rw [newlyIsolatedCount_eq_card]
    rw [← Finset.card_biUnion]
    · congr 1; ext r
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, C]
      constructor
      · rintro ⟨j, hij, hL, hne, hmin⟩; exact ⟨hL, hne, hmin.symm ▸ hij⟩
      · rintro ⟨hL, hne, hlt⟩; exact ⟨_, hlt, hL, hne, rfl⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro r hra hrb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hra hrb
      obtain ⟨_, hne1, h1⟩ := hra; obtain ⟨_, hne2, h2⟩ := hrb
      exact hab (h1.symm.trans h2)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro r ha hb
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [ha.1] at hb; exact Finset.not_nonempty_empty hb.2
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro r ha hc
    simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at ha hc
    obtain ⟨hne, _⟩ := hc.2; rw [ha.2] at hne; exact Finset.not_nonempty_empty hne
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro r hb hc
    simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hb hc
    rw [hc.1] at hb; exact Finset.not_nonempty_empty hb.2
  have hcard : (A ∪ B ∪ C).card = A.card + B.card + C.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
      Finset.card_union_of_disjoint hAB]
  have hle : (A ∪ B ∪ C).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  change A.card + _ + _ ≤ n
  rw [hB_eq, hC_eq]; omega

theorem runTwoStream_peelCheck_spec {W n : ℕ} [NeZero W] (hnW : n < W)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (sortedS : List (EMElem W))
    (hS_pw : sortedS.Pairwise fun a b => b.f0.val ≤ a.f0.val)
    (hS_form : ∀ e ∈ sortedS, ∃ j : Fin n, e = mkElem W j.val 0 0 0)
    (hS_cnt : ∀ j : Fin n, sortedS.count (mkElem W j.val 0 0 0) =
      newlyIsolatedCount H (Equiv.refl (Fin n)) j) :
    let r := runTwoStream (peelCheckStep (W := W))
      (⟨n, hnW⟩, ⟨initialIsolatedCount H (Equiv.refl (Fin n)), by
        have hle : initialIsolatedCount H (Equiv.refl (Fin n)) ≤ n :=
          (Finset.card_le_univ _).trans (by simp)
        omega⟩, true)
      (peelSummaryArray W H).reverse sortedS
    r.2 = [] ∧ (r.1.2.2 = true ↔ thresholdPeelCheck H (Equiv.refl (Fin n))) := by
  have hgen : ∀ (d : ℕ) (vs : List (Fin n)) (ss : List (EMElem W)) (nd : ℕ) (ok : Bool),
      vs.length + ss.length = d →
      (∀ (j : ℕ) (hj : j < vs.length), (vs[j]'hj).val = vs.length - 1 - j) →
      vs.length ≤ n →
      ss.Pairwise (fun a b => b.f0.val ≤ a.f0.val) →
      (∀ e ∈ ss, ∃ j : Fin n, e = mkElem W j.val 0 0 0) →
      (∀ j : Fin n, j.val < vs.length →
        ss.count (mkElem W j.val 0 0 0) = newlyIsolatedCount H (Equiv.refl (Fin n)) j) →
      (∀ e ∈ ss, ∀ j : Fin n, e = mkElem W j.val 0 0 0 → j.val ≤ vs.length) →
      (hnd_le : nd + (ss.filter fun e => decide (vs.length ≤ e.f0.val)).length ≤ n) →
      (∀ hi : vs.length ≤ n,
        nd + (ss.filter fun e => decide (vs.length ≤ e.f0.val)).length =
          initialIsolatedCount H (Equiv.refl (Fin n)) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => vs.length ≤ j.val),
            if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin n => vs.length ≤ j.val),
            newlyIsolatedCount H (Equiv.refl (Fin n)) j)) →
      let vElems := vs.map fun v =>
        mkElem W v.val (lowerNeighbors H (Equiv.refl (Fin n)) v).card
          (if lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
              (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then 1 else 0)
          (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
            ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val else 0)
      let r := runTwoStream (peelCheckStep (W := W)) (⟨n, hnW⟩, ⟨nd, by omega⟩, ok) vElems ss
      r.2 = [] ∧
        (r.1.2.2 = true ↔ ok = true ∧
          ∀ i : Fin n, i.val < vs.length →
            (lowerNeighbors H (Equiv.refl (Fin n)) i).Nonempty →
            let nDel := initialIsolatedCount H (Equiv.refl (Fin n)) +
              (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) +
              (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                newlyIsolatedCount H (Equiv.refl (Fin n)) j)
            (lowerNeighbors H (Equiv.refl (Fin n)) i).card = (n - 1) - nDel) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        intro vs ss nd ok hd hvs_idx hvs_le hss_pw hss_form hss_cnt hss_ub hnd_le hnd_eq
        dsimp only
        cases vs with
        | nil =>
            have hdrain : ∀ l : List (EMElem W),
                runTwoStream (peelCheckStep (W := W)) (⟨n, hnW⟩, ⟨nd, by omega⟩, ok) [] l =
                  ((⟨n, hnW⟩, ⟨nd, by omega⟩, ok), []) := by
              intro l; induction l with
              | nil => simp [runTwoStream_nil_nil]
              | cons _ tl ihl => simp [runTwoStream_nil_cons, peelCheckStep, ihl]
            simp [hdrain]
        | cons v vt =>
            have hv_val : v.val = vt.length := by
              have := hvs_idx 0 (by simp); simp at this; omega
            have hvt_idx : ∀ (j : ℕ) (hj : j < vt.length), (vt[j]'hj).val = vt.length - 1 - j := by
              intro j hj
              have := hvs_idx (j + 1) (by simp; omega)
              simp only [List.getElem_cons_succ, List.length_cons] at this; omega
            have hlc_lt : (lowerNeighbors H (Equiv.refl (Fin n)) v).card < W := by
              have hle : (lowerNeighbors H (Equiv.refl (Fin n)) v).card ≤ n :=
                (Finset.card_le_univ _).trans (by simp)
              omega
            -- Split on head of ss
            cases ss with
            | nil =>
                simp only [List.map_cons]
                rw [runTwoStream_cons_nil]
                have hvf1 : (mkElem W v.val (lowerNeighbors H (Equiv.refl (Fin n)) v).card
                    (if lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
                        (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then 1 else 0)
                    (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
                      ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val else 0)).f1.val =
                    (lowerNeighbors H (Equiv.refl (Fin n)) v).card := finOfNat_val hlc_lt
                dsimp only [peelCheckStep]
                rw [hvf1]
                have hnd_v : nd = initialIsolatedCount H (Equiv.refl (Fin n)) +
                    (∑ j ∈ Finset.univ.filter (fun j : Fin n => v < j),
                      if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) +
                    (∑ j ∈ Finset.univ.filter (fun j : Fin n => v < j),
                      newlyIsolatedCount H (Equiv.refl (Fin n)) j) := by
                  have h := hnd_eq hvs_le
                  simp only [List.filter_nil, List.length_nil, Nat.add_zero] at h
                  rw [h]
                  have hf : (Finset.univ.filter fun j : Fin n => (v :: vt).length ≤ j.val) =
                      Finset.univ.filter fun j : Fin n => v < j := by
                    ext j; simp [Fin.lt_def, hv_val]
                  rw [hf]
                have hcnt_v : newlyIsolatedCount H (Equiv.refl (Fin n)) v = 0 := by
                  have h := hss_cnt v (by simp [hv_val]); simp at h; exact h.symm
                have hfilter_split : (Finset.univ.filter fun j : Fin n => vt.length ≤ j.val) =
                    insert v (Finset.univ.filter fun j : Fin n => v < j) := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.lt_def, hv_val]
                  constructor
                  · intro hle
                    by_cases heq : j.val = vt.length
                    · exact Or.inl (Fin.ext (by omega))
                    · exact Or.inr (by omega)
                  · rintro (rfl | hlt) <;> omega
                have hv_notmem : v ∉ Finset.univ.filter (fun j : Fin n => v < j) := by simp
                by_cases hL0 : (lowerNeighbors H (Equiv.refl (Fin n)) v).card = 0
                · have hL_emp : ¬ (lowerNeighbors H (Equiv.refl (Fin n)) v).Nonempty :=
                    Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp hL0)
                  simp only [hL0, ↓reduceIte]
                  have hrec := ih (vt.length + 0) (by simp at hd ⊢; omega) vt [] nd ok rfl
                    hvt_idx (by simp at hvs_le; omega) List.Pairwise.nil
                    (fun _ h => by simp at h)
                    (fun j hj => hss_cnt j (by simp; omega))
                    (fun _ h => by simp at h)
                    (by simp only [List.filter_nil, List.length_nil, add_zero] at hnd_le ⊢
                        exact hnd_le)
                    (fun _ => by
                      simp only [List.filter_nil, List.length_nil, Nat.add_zero, hfilter_split,
                        Finset.sum_insert hv_notmem, hL_emp, ↓reduceIte, hcnt_v, Nat.zero_add]
                      exact hnd_v)
                  refine ⟨hrec.1, ?_⟩
                  rw [hrec.2]
                  constructor
                  · rintro ⟨hok, hall⟩; refine ⟨hok, fun i hi hne => ?_⟩
                    simp only [List.length_cons] at hi
                    by_cases hiv : i.val = vt.length
                    · have hieq : i = v := Fin.ext (by omega)
                      exfalso; exact hL_emp (hieq ▸ hne)
                    · exact hall i (by omega) hne
                  · rintro ⟨hok, hall⟩; exact ⟨hok, fun i hi hne => hall i (by simp; omega) hne⟩
                · have hL_ne : (lowerNeighbors H (Equiv.refl (Fin n)) v).Nonempty :=
                    Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
                  have hnd1_le : nd + 1 ≤ n := by
                    have := peel_disjoint_card_le H v
                    -- Actually nd + 1 ≤ card(A ∪ B' ∪ C) where B' adds v!
                    have hsum_le : nd + 1 ≤ initialIsolatedCount H (Equiv.refl (Fin n)) +
                        (∑ j ∈ Finset.univ.filter (fun j : Fin n => vt.length ≤ j.val),
                          if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) +
                        (∑ j ∈ Finset.univ.filter (fun j : Fin n => vt.length ≤ j.val),
                          newlyIsolatedCount H (Equiv.refl (Fin n)) j) := by
                      rw [hfilter_split, Finset.sum_insert hv_notmem, Finset.sum_insert hv_notmem]
                      simp only [hL_ne, ↓reduceIte, hcnt_v, Nat.zero_add]
                      omega
                    -- Wait: if vt = [] (v = 0), we still have A, B, C pairwise disjoint in Fin n!
                    have htot : initialIsolatedCount H (Equiv.refl (Fin n)) +
                        (∑ j ∈ Finset.univ.filter (fun j : Fin n => vt.length ≤ j.val),
                          if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) +
                        (∑ j ∈ Finset.univ.filter (fun j : Fin n => vt.length ≤ j.val),
                          newlyIsolatedCount H (Equiv.refl (Fin n)) j) ≤ n := by
                      by_cases hv0 : vt.length = 0
                      · -- v = 0, so L(0) = ∅, contradicting hL_ne!
                        exfalso
                        obtain ⟨w, hw⟩ := hL_ne
                        rw [mem_lowerNeighbors] at hw
                        have : w.val < v.val := hw.1
                        omega
                      · have hlt_v : (⟨vt.length - 1, by omega⟩ : Fin n) < v :=
                          Fin.lt_def.mpr (by dsimp only; omega)
                        have hle_tot := peel_disjoint_card_le H ⟨vt.length - 1, by omega⟩
                        have hfeq : (Finset.univ.filter fun j : Fin n =>
                              (⟨vt.length - 1, by omega⟩ : Fin n) < j) =
                            Finset.univ.filter fun j : Fin n => vt.length ≤ j.val := by
                          ext j; simp [Fin.lt_def]; omega
                        rwa [hfeq] at hle_tot
                    omega
                  have hfn1 : finOfNat W (nd + 1) = ⟨nd + 1, by omega⟩ := by
                    ext; exact finOfNat_val (by omega)
                  simp only [hL0, ↓reduceIte, hfn1]
                  have hrec := ih (vt.length + 0) (by simp at hd ⊢; omega) vt [] (nd + 1)
                    (ok && decide ((lowerNeighbors H (Equiv.refl (Fin n)) v).card = n - 1 - nd))
                    rfl hvt_idx (by simp at hvs_le; omega) List.Pairwise.nil
                    (fun _ h => by simp at h)
                    (fun j hj => hss_cnt j (by simp; omega))
                    (fun _ h => by simp at h)
                    (by simp only [List.filter_nil, List.length_nil, add_zero]
                        exact hnd1_le)
                    (fun _ => by
                      simp only [List.filter_nil, List.length_nil, Nat.add_zero, hfilter_split,
                        Finset.sum_insert hv_notmem, hL_ne, ↓reduceIte, hcnt_v, Nat.zero_add]
                      omega)
                  refine ⟨hrec.1, ?_⟩
                  rw [hrec.2]
                  simp only [Bool.and_eq_true, decide_eq_true_eq]
                  constructor
                  · rintro ⟨⟨hok, hcheck⟩, hall⟩
                    refine ⟨hok, fun i hi hne => ?_⟩
                    simp only [List.length_cons] at hi
                    by_cases hiv : i.val = vt.length
                    · have hieq : i = v := Fin.ext (by omega)
                      rw [hieq, ← hnd_v]; exact hcheck
                    · exact hall i (by omega) hne
                  · rintro ⟨hok, hall⟩
                    refine ⟨⟨hok, ?_⟩, fun i hi hne => hall i (by simp; omega) hne⟩
                    rw [hnd_v]; exact hall v (by simp [hv_val]) hL_ne
            | cons s st =>
                rw [List.pairwise_cons] at hss_pw
                obtain ⟨js, rfl⟩ := hss_form s List.mem_cons_self
                have hjs_le : js.val ≤ vt.length + 1 := hss_ub _ List.mem_cons_self js rfl
                simp only [List.map_cons]
                rw [runTwoStream_cons_cons]
                have hvf0 : (mkElem W v.val (lowerNeighbors H (Equiv.refl (Fin n)) v).card
                    (if lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
                        (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then 1 else 0)
                    (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
                      ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val else 0)).f0.val =
                    v.val := finOfNat_val (by omega)
                have hvf1 : (mkElem W v.val (lowerNeighbors H (Equiv.refl (Fin n)) v).card
                    (if lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
                        (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then 1 else 0)
                    (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
                      ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val else 0)).f1.val =
                    (lowerNeighbors H (Equiv.refl (Fin n)) v).card := finOfNat_val hlc_lt
                have hsf0 : (mkElem W js.val 0 0 0).f0.val = js.val := finOfNat_val (by omega)
                dsimp only [peelCheckStep]
                rw [hvf0, hvf1, hsf0]
                by_cases hgt : v.val < js.val
                · -- js.val = vt.length + 1 = (v :: vt).length! Consume s and bump nd!
                  have hjs_eq : js.val = (v :: vt).length := by simp only [List.length_cons]; omega
                  have hfilt_s : ((mkElem W js.val 0 0 0 :: st).filter fun e =>
                      decide ((v :: vt).length ≤ e.f0.val)).length =
                      (st.filter fun e => decide ((v :: vt).length ≤ e.f0.val)).length + 1 := by
                    rw [List.filter_cons, hsf0, hjs_eq]; simp
                  have hfn1 : finOfNat W (nd + 1) = ⟨nd + 1, by rw [hfilt_s] at hnd_le; omega⟩ := by
                    ext; exact finOfNat_val (by rw [hfilt_s] at hnd_le; omega)
                  simp only [hgt, ↓reduceIte, hfn1, Bool.not_true, Bool.false_or,
                    Bool.false_eq_true]
                  have hrec := ih ((v :: vt).length + st.length) (by simp at hd ⊢; omega)
                    (v :: vt) st (nd + 1) ok rfl hvs_idx hvs_le hss_pw.2
                    (fun e he => hss_form e (List.mem_cons_of_mem _ he))
                    (fun j hj => by
                      have hne : mkElem W j.val 0 0 0 ≠ mkElem W js.val 0 0 0 := fun h => by
                        have hv := congrArg (fun e : EMElem W => e.f0.val) h
                        simp only [mkElem_eq_mk,
                          finOfNat_val (by omega : j.val < W),
                          finOfNat_val (by omega : js.val < W)] at hv
                        omega
                      have hc := hss_cnt j hj
                      rw [List.count_cons, beq_eq_false_iff_ne.mpr hne.symm] at hc
                      simpa using hc)
                    (fun e he j hje => hss_ub e (List.mem_cons_of_mem _ he) j hje)
                    (by rw [hfilt_s] at hnd_le; omega)
                    (fun hi => by have h := hnd_eq hi; rw [hfilt_s] at h; omega)
                  simpa only [List.map_cons] using hrec
                · -- js.val ≤ v.val = vt.length, so ALL elements of (s :: st) have f0 ≤ vt.length!
                  have hjs_le_vt : js.val ≤ vt.length := by omega
                  have hall_le_vt : ∀ e ∈ mkElem W js.val 0 0 0 :: st,
                      ∀ j : Fin n, e = mkElem W j.val 0 0 0 → j.val ≤ vt.length := by
                    intro e he j hje
                    rcases List.mem_cons.mp he with rfl | het
                    · have hv := congrArg (fun e : EMElem W => e.f0.val) hje
                      simp only [mkElem_eq_mk,
                        finOfNat_val (by omega : js.val < W),
                        finOfNat_val (by omega : j.val < W)] at hv
                      omega
                    · have hle := hss_pw.1 e het
                      rw [hje] at hle
                      simp only [mkElem_eq_mk,
                        finOfNat_val (by omega : js.val < W),
                        finOfNat_val (by omega : j.val < W)] at hle
                      omega
                  have hfilt_zero : ((mkElem W js.val 0 0 0 :: st).filter fun e =>
                      decide ((v :: vt).length ≤ e.f0.val)).length = 0 := by
                    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
                    intro e he
                    obtain ⟨j, rfl⟩ := hss_form e he
                    have hjle := hall_le_vt _ he j rfl
                    simp only [mkElem_eq_mk,
                      finOfNat_val (by omega : j.val < W),
                      List.length_cons, decide_eq_true_eq]
                    omega
                  have hfilt_vt : ((mkElem W js.val 0 0 0 :: st).filter fun e =>
                      decide (vt.length ≤ e.f0.val)).length =
                      newlyIsolatedCount H (Equiv.refl (Fin n)) v := by
                    have hcnt := hss_cnt v (by simp [hv_val])
                    rw [← hcnt, List.count_eq_countP, List.countP_eq_length_filter]
                    congr 1; apply List.filter_congr
                    intro e he
                    obtain ⟨j, rfl⟩ := hss_form e he
                    have hjle := hall_le_vt _ he j rfl
                    apply Bool.eq_iff_iff.mpr
                    simp only [decide_eq_true_eq, beq_iff_eq, mkElem_eq_mk,
                      finOfNat_val (by omega : j.val < W)]
                    constructor
                    · intro hge
                      have hjv : j.val = v.val := by omega
                      rw [hjv]
                    · intro heq
                      have hv := congrArg (fun x : EMElem W => x.f0.val) heq
                      simp only [finOfNat_val (by omega : j.val < W),
                        finOfNat_val (by omega : v.val < W)] at hv
                      omega
                  have hnd_v : nd = initialIsolatedCount H (Equiv.refl (Fin n)) +
                      (∑ j ∈ Finset.univ.filter (fun j : Fin n => v < j),
                        if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) +
                      (∑ j ∈ Finset.univ.filter (fun j : Fin n => v < j),
                        newlyIsolatedCount H (Equiv.refl (Fin n)) j) := by
                    have h := hnd_eq hvs_le
                    rw [hfilt_zero, Nat.add_zero] at h
                    rw [h]
                    have hf : (Finset.univ.filter fun j : Fin n => (v :: vt).length ≤ j.val) =
                        Finset.univ.filter fun j : Fin n => v < j := by
                      ext j; simp [Fin.lt_def, hv_val]
                    rw [hf]
                  have hfilter_split : (Finset.univ.filter fun j : Fin n => vt.length ≤ j.val) =
                      insert v (Finset.univ.filter fun j : Fin n => v < j) := by
                    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.mem_insert, Fin.lt_def, hv_val]
                    constructor
                    · intro hle
                      by_cases heq : j.val = vt.length
                      · exact Or.inl (Fin.ext (by omega))
                      · exact Or.inr (by omega)
                    · rintro (rfl | hlt) <;> omega
                  have hv_notmem : v ∉ Finset.univ.filter (fun j : Fin n => v < j) := by simp
                  have htot_vt : initialIsolatedCount H (Equiv.refl (Fin n)) +
                      (∑ j ∈ Finset.univ.filter (fun j : Fin n => vt.length ≤ j.val),
                        if (lowerNeighbors H (Equiv.refl (Fin n)) j).Nonempty then 1 else 0) +
                      (∑ j ∈ Finset.univ.filter (fun j : Fin n => vt.length ≤ j.val),
                        newlyIsolatedCount H (Equiv.refl (Fin n)) j) ≤ n := by
                    by_cases hv0 : vt.length = 0
                    · -- v = 0, so L(0) = ∅ and newlyIsolatedCount(0) = 0
                      have hL0 : ¬ (lowerNeighbors H (Equiv.refl (Fin n)) v).Nonempty := by
                        rintro ⟨w, hw⟩; rw [mem_lowerNeighbors] at hw
                        have : w.val < v.val := hw.1; omega
                      have hNI0 : newlyIsolatedCount H (Equiv.refl (Fin n)) v = 0 := by
                        rw [newlyIsolatedCount_eq_card]
                        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                        rintro r _ ⟨_, hne, hmin⟩
                        have hmem := Finset.min'_mem _ hne
                        rw [hmin, mem_higherNeighbors] at hmem
                        have : r.val < v.val := hmem.1; omega
                      rw [hfilter_split, Finset.sum_insert hv_notmem, Finset.sum_insert hv_notmem]
                      simp only [hL0, ↓reduceIte, hNI0, Nat.zero_add]
                      exact peel_disjoint_card_le H v
                    · have hle_tot := peel_disjoint_card_le H ⟨vt.length - 1, by omega⟩
                      have hfeq : (Finset.univ.filter fun j : Fin n =>
                            (⟨vt.length - 1, by omega⟩ : Fin n) < j) =
                          Finset.univ.filter fun j : Fin n => vt.length ≤ j.val := by
                        ext j; simp [Fin.lt_def]; omega
                      rwa [hfeq] at hle_tot
                  simp only [hgt, ↓reduceIte]
                  by_cases hL0 : (lowerNeighbors H (Equiv.refl (Fin n)) v).card = 0
                  · have hL_emp : ¬ (lowerNeighbors H (Equiv.refl (Fin n)) v).Nonempty :=
                      Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp hL0)
                    simp only [hL0, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
                    have hrec := ih (vt.length + (mkElem W js.val 0 0 0 :: st).length)
                      (by simp at hd ⊢; omega) vt (mkElem W js.val 0 0 0 :: st) nd ok rfl
                      hvt_idx (by simp at hvs_le; omega) (List.pairwise_cons.mpr hss_pw)
                      hss_form (fun j hj => hss_cnt j (by simp; omega)) hall_le_vt
                      (by rw [hfilt_vt, hnd_v]
                          rw [hfilter_split, Finset.sum_insert hv_notmem,
                            Finset.sum_insert hv_notmem] at htot_vt
                          simp only [hL_emp, ↓reduceIte, Nat.zero_add] at htot_vt
                          omega)
                      (fun _ => by
                        rw [hfilt_vt, hnd_v, hfilter_split, Finset.sum_insert hv_notmem,
                          Finset.sum_insert hv_notmem]
                        simp only [hL_emp, ↓reduceIte, Nat.zero_add]; omega)
                    refine ⟨hrec.1, ?_⟩
                    rw [hrec.2]
                    constructor
                    · rintro ⟨hok, hall⟩; refine ⟨hok, fun i hi hne => ?_⟩
                      simp only [List.length_cons] at hi
                      by_cases hiv : i.val = vt.length
                      · have hieq : i = v := Fin.ext (by omega)
                        exfalso; exact hL_emp (hieq ▸ hne)
                      · exact hall i (by omega) hne
                    · rintro ⟨hok, hall⟩; exact ⟨hok, fun i hi hne => hall i (by simp; omega) hne⟩
                  · have hL_ne : (lowerNeighbors H (Equiv.refl (Fin n)) v).Nonempty :=
                      Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
                    have hnd1_le : nd + 1 +
                        ((mkElem W js.val 0 0 0 :: st).filter fun e =>
                          decide (vt.length ≤ e.f0.val)).length ≤ n := by
                      rw [hfilt_vt, hnd_v]
                      rw [hfilter_split, Finset.sum_insert hv_notmem,
                        Finset.sum_insert hv_notmem] at htot_vt
                      simp only [hL_ne, ↓reduceIte] at htot_vt
                      omega
                    have hfn1 : finOfNat W (nd + 1) = ⟨nd + 1, by omega⟩ := by
                      ext; exact finOfNat_val (by omega)
                    simp only [hL0, ↓reduceIte, hfn1, Bool.true_or, Bool.false_eq_true]
                    have hrec := ih (vt.length + (mkElem W js.val 0 0 0 :: st).length)
                      (by simp at hd ⊢; omega) vt (mkElem W js.val 0 0 0 :: st) (nd + 1)
                      (ok && decide ((lowerNeighbors H (Equiv.refl (Fin n)) v).card = n - 1 - nd))
                      rfl hvt_idx (by simp at hvs_le; omega) (List.pairwise_cons.mpr hss_pw)
                      hss_form (fun j hj => hss_cnt j (by simp; omega)) hall_le_vt hnd1_le
                      (fun _ => by
                        rw [hfilt_vt, hnd_v, hfilter_split, Finset.sum_insert hv_notmem,
                          Finset.sum_insert hv_notmem]
                        simp only [hL_ne, ↓reduceIte]; omega)
                    refine ⟨hrec.1, ?_⟩
                    rw [hrec.2]
                    simp only [Bool.and_eq_true, decide_eq_true_eq]
                    constructor
                    · rintro ⟨⟨hok, hcheck⟩, hall⟩
                      refine ⟨hok, fun i hi hne => ?_⟩
                      simp only [List.length_cons] at hi
                      by_cases hiv : i.val = vt.length
                      · have hieq : i = v := Fin.ext (by omega)
                        rw [hieq, ← hnd_v]; exact hcheck
                      · exact hall i (by omega) hne
                    · rintro ⟨hok, hall⟩
                      refine ⟨⟨hok, ?_⟩, fun i hi hne => hall i (by simp; omega) hne⟩
                      rw [hnd_v]; exact hall v (by simp [hv_val]) hL_ne
  have hrev_eq : (peelSummaryArray W H).reverse =
      (List.finRange n).reverse.map fun v =>
        mkElem W v.val (lowerNeighbors H (Equiv.refl (Fin n)) v).card
          (if lowerNeighbors H (Equiv.refl (Fin n)) v = ∅ ∧
              (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then 1 else 0)
          (if hne : (higherNeighbors H (Equiv.refl (Fin n)) v).Nonempty then
            ((higherNeighbors H (Equiv.refl (Fin n)) v).min' hne).val else 0) := by
    simp [peelSummaryArray, List.map_reverse]
  have hlen_rev : (List.finRange n).reverse.length = n := by simp
  have hfilt_n : (sortedS.filter fun e => decide (n ≤ e.f0.val)).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro e he; obtain ⟨j, rfl⟩ := hS_form e he
    simp only [mkElem_eq_mk, finOfNat_val (by omega : j.val < W),
      decide_eq_true_eq]
    have := j.isLt; omega
  have hgen0 := hgen ((List.finRange n).reverse.length + sortedS.length)
    (List.finRange n).reverse sortedS (initialIsolatedCount H (Equiv.refl (Fin n))) true rfl
    (fun j hj => by simp [List.getElem_reverse]) (by simp) hS_pw hS_form
    (fun j _ => hS_cnt j)
    (fun e he j hje => by have := j.isLt; rw [hlen_rev]; omega)
    (by rw [hlen_rev, hfilt_n, Nat.add_zero]
        exact (Finset.card_le_univ _).trans (by simp))
    (fun _ => by
      rw [hlen_rev, hfilt_n, Nat.add_zero]
      have hemp : (Finset.univ.filter fun j : Fin n => n ≤ j.val) = ∅ := by
        ext j; simp
      simp [hemp])
  dsimp only at hgen0 ⊢
  rw [hrev_eq]
  refine ⟨hgen0.1, ?_⟩
  rw [hgen0.2]
  simp only [true_and, hlen_rev]
  constructor
  · intro h i hne; exact h i i.isLt hne
  · intro h i _ hne; exact h i hne

/-! ### Complete `emThresholdPeel` program and Proposition 3 (`prop_universal_isolated`) -/

/-- First-order EM program (repaired Algorithm 4) verifying `thresholdPeelCheck` on `dirEdgeArray`
in `O(sort(n) + scan(m))` I/Os using 4 `n`-block scratch buffers `(b1, b2, b3, b4)`.
Input: `(dirBase, n, twoM, b1, b2, b3, b4)`. Output: `Bool`. -/
@[expose]
def emThresholdPeel {W M B : ℕ} [NeZero W] (hF : 6 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W) Bool :=
  let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
  let gen := emGenerate (W := W) (M := M) (B := B) (by omega) (rangeGenStep (W := W))
  let tsCol := emTwoStream (W := W) (M := M) (B := B) (by omega) (peelCollectStep (W := W))
  let mpS := emScanMap (W := W) (M := M) (B := B) (by omega) (peelFilterSStep (W := W))
  let srt := emSort (W := W) (M := M) (B := B) (leF0Desc (W := W))
  let rev := emReverse (W := W) (M := M) (B := B) (by omega)
  let tsChk := emTwoStream (W := W) (M := M) (B := B) (by omega) (peelCheckStep (W := W))
  -- Step 1: V = [0..n-1] -> b1
  let s1 : EMProg W M B In In :=
    (EMProg.pure fun inp =>
        let (_, n, _, b1, _, _, _) := inp; (inp, (b1, n, (⟨0, NeZero.pos W⟩ : Fin W)))).comp
      ((gen.first In).comp (EMProg.pure fun (inp, _) => inp))
  -- Step 2: two-stream (b1, dirBase) -> peelSummaryArray at b2 + nIso
  let s2 : EMProg W M B In (In × Fin W) :=
    (EMProg.pure fun inp =>
        let (dB, n, twoM, b1, b2, _, _) := inp
        (inp, (b1, finOfNat W (numBlocks B n.val), dB, finOfNat W (numBlocks B twoM.val), b2,
          ((⟨0, NeZero.pos W⟩ : Fin W), (none : Option (Fin W)),
            (⟨0, NeZero.pos W⟩ : Fin W))))).comp
      ((tsCol.first In).comp (EMProg.pure fun (inp, ((_, _, nIso), _)) => (inp, nIso)))
  -- Step 3: filter S from b2 -> b1, returning lenS
  let s3 : EMProg W M B (In × Fin W) ((In × Fin W) × Fin W) :=
    (EMProg.pure fun (inp, nIso) =>
        let (_, n, _, b1, b2, _, _) := inp
        ((inp, nIso), (b2, finOfNat W (numBlocks B n.val), b1, ()))).comp
      ((mpS.first (In × Fin W)).comp (EMProg.pure fun (st, (_, lenS)) => (st, lenS)))
  -- Step 4: sort S from b1 -> b4 (scratch b3) in O(sort(n)) I/Os
  let s4 : EMProg W M B ((In × Fin W) × Fin W) ((In × Fin W) × Fin W) :=
    (EMProg.pure fun ((inp, nIso), lenS) =>
        let (_, _, _, b1, _, b3, b4) := inp
        (((inp, nIso), lenS), (b1, finOfNat W (numBlocks B lenS.val), b3, b4))).comp
      ((srt.first ((In × Fin W) × Fin W)).comp (EMProg.pure fun (st, _) => st))
  -- Step 5: reverse peelSummaryArray from b2 -> b3
  let s5 : EMProg W M B ((In × Fin W) × Fin W) ((In × Fin W) × Fin W) :=
    (EMProg.pure fun ((inp, nIso), lenS) =>
        let (_, n, _, _, b2, b3, _) := inp
        (((inp, nIso), lenS), (b2, n, b3))).comp
      ((rev.first ((In × Fin W) × Fin W)).comp (EMProg.pure fun (st, _) => st))
  -- Step 6: two-stream peelCheckStep on (b3, b4 -> out b1, 0 writes)
  let s6 : EMProg W M B ((In × Fin W) × Fin W) Bool :=
    (EMProg.pure fun ((inp, nIso), lenS) =>
        let (_, n, _, b1, _, b3, b4) := inp
        (b3, finOfNat W (numBlocks B n.val), b4, finOfNat W (numBlocks B lenS.val), b1,
          (n, nIso, true))).comp
      (tsChk.comp (EMProg.pure fun ((_, _, ok), _) => ok))
  s1.comp (s2.comp (s3.comp (s4.comp (s5.comp s6))))

/-- **Proposition 3** (`prop:universal-isolated`, Section 3.2 of `arXiv:2210.13057`):
Given a non-decreasing degree ordering `σ` of `G` and the relabeled directed edge list
`dirEdgeArray W (G.comap σ)` at `dirBase`, verifying whether `G` is a threshold graph via repeated
universal/isolated elimination takes `O(sort(n) + scan(m))` I/Os
(`≤ 20 * sortIO M B n + scanIO B (2 * G.edgeFinset.card)`). -/
theorem prop_universal_isolated {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF : 6 ≤ M / B)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (σ : Fin n ≃ Fin n)
    (hdeg : IsNonDecreasingDeg G σ)
    (hnmW : 2 * n + 2 * G.edgeFinset.card + 1 < W)
    {dirBase b1 b2 b3 b4 : Fin W}
    (hdisj :
      let Sn := numBlocks B (2 * n)
      let Sm := numBlocks B (n + 2 * G.edgeFinset.card)
      (b1.val + Sn ≤ dirBase.val ∨ dirBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ b1.val) ∧
      (b2.val + Sm ≤ dirBase.val ∨ dirBase.val + numBlocks B (2 * G.edgeFinset.card) ≤ b2.val) ∧
      (b2.val + Sm ≤ b1.val ∨ b1.val + Sn ≤ b2.val) ∧
      (b3.val + Sn ≤ b1.val ∨ b1.val + Sn ≤ b3.val) ∧
      (b4.val + Sn ≤ b1.val ∨ b1.val + Sn ≤ b4.val) ∧
      (b3.val + Sn ≤ b2.val ∨ b2.val + Sn ≤ b3.val) ∧
      (b4.val + Sn ≤ b2.val ∨ b2.val + Sn ≤ b4.val) ∧
      (b4.val + Sn ≤ b3.val ∨ b3.val + Sn ≤ b4.val))
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hdir : DiskSlice cfg.disk B dirBase.val (dirEdgeArray W (G.comap σ))) :
    ∃ (ans : Bool) (cfg' : EMConfig W (M / B)) (io : ℕ),
      (emThresholdPeel (W := W) (M := M) (B := B) hF).Run
        (dirBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, b1, b2, b3, b4)
        cfg ans cfg' io ∧
      io ≤ 20 * sortIO M B n + scanIO B (2 * G.edgeFinset.card) ∧
      (ans = true ↔ G.IsThresholdGraph) ∧
      (∀ a,
        (a < b1.val ∨ b1.val + numBlocks B n ≤ a) →
        (a < b2.val ∨ b2.val + numBlocks B n ≤ a) →
        (a < b3.val ∨ b3.val + numBlocks B n ≤ a) →
        (a < b4.val ∨ b4.val + numBlocks B n ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  dsimp only at hdisj
  rcases hdisj with ⟨hd1D, hd2D, hd21, hd31, hd41, hd32, hd42, hd43⟩
  set H := G.comap σ
  have hmH : H.edgeFinset.card = G.edgeFinset.card := edgeFinset_comap_card G σ
  have hnb_n_2n : numBlocks B n ≤ numBlocks B (2 * n) := numBlocks_mono (by omega)
  have hfn_nb : ∀ len (hle : len ≤ n + 2 * G.edgeFinset.card),
      finOfNat W (numBlocks B len) =
        ⟨numBlocks B len, by have := numBlocks_le_self (B := B) (N := len) hB; omega⟩ :=
    fun len hle => by
      ext; exact finOfNat_val (by have := numBlocks_le_self (B := B) (N := len) hB; omega)
  -- Step 1: generate V = [0..n-1] at b1
  obtain ⟨cfg₁, hrun₁, hdsV₁, hout₁⟩ := emGenerate_run hB (by omega) (rangeGenStep (W := W))
    (outBase := b1) (len := n) (by omega) ⟨0, NeZero.pos W⟩ cfg hwf
  have hwf₁ : cfg₁.WellFormed B := hrun₁.wellFormed hwf
  have hV_eq : (genList (rangeGenStep (W := W)) n ⟨0, NeZero.pos W⟩).2 =
      (List.range n).map fun r => mkElem W r 0 0 0 := by
    have hgen : ∀ (m s : ℕ) (hs : s + m < W),
        (genList (rangeGenStep (W := W)) m ⟨s, by omega⟩).2 =
          (List.range m).map fun r => mkElem W (s + r) 0 0 0 := by
      intro m; induction m with
      | zero => intro s _; simp [genList_zero]
      | succ m' ih =>
          intro s hs
          simp only [genList_succ, rangeGenStep_eval]
          have hfn : finOfNat W (s + 1) = ⟨s + 1, by omega⟩ := by
            ext; exact finOfNat_val (by omega)
          rw [hfn, ih (s + 1) (by omega), List.range_succ_eq_map, List.map_cons, List.map_map]
          congr 1; apply List.map_congr_left; intro r _; simp [Nat.add_assoc, Nat.add_comm 1 r]
    simpa using hgen n 0 (by omega)
  set listV := (List.range n).map fun r => mkElem W r 0 0 0
  rw [hV_eq] at hdsV₁
  have hlenV : listV.length = n := by simp [listV]
  have hdir₁ : DiskSlice cfg₁.disk B dirBase.val (dirEdgeArray W H) :=
    hdir.frame_unchanged fun r hr => hout₁ _ (by
      rw [dirEdgeArray_length, hmH] at hr; rcases hd1D with h | h <;> [right; left] <;> omega)
  -- Step 2: two-stream peelCollectStep (b1, dirBase -> b2)
  have hcol := runTwoStream_peelCollect_spec (W := W) (by omega) H
  obtain ⟨cfg₂, hrun₂, hdsL₂, hout₂⟩ := emTwoStream_run hB (by omega) (peelCollectStep (W := W))
    (baseL := b1) (baseR := dirBase) (outBase := b2) (xs := listV) (ys := dirEdgeArray W H)
    (by rw [hlenV, dirEdgeArray_length, hmH]; omega)
    (by rw [hlenV, dirEdgeArray_length, hmH]; rcases hd21 with h | h <;> [left; right] <;> omega)
    (by rw [hlenV, dirEdgeArray_length, hmH]; rcases hd2D with h | h <;> [left; right] <;> omega)
    (⟨0, NeZero.pos W⟩, none, ⟨0, NeZero.pos W⟩) cfg₁ hwf₁ hdsV₁ hdir₁
  have hwf₂ : cfg₂.WellFormed B := hrun₂.wellFormed hwf₁
  have hcol2 : (runTwoStream (peelCollectStep (W := W))
      (⟨0, NeZero.pos W⟩, none, ⟨0, NeZero.pos W⟩) listV (dirEdgeArray W H)).2 =
      peelSummaryArray W H := hcol.2
  rw [hcol2] at hdsL₂ hout₂
  have hlenL : (peelSummaryArray W H).length = n := by simp [peelSummaryArray]
  set nIsoF := (runTwoStream (peelCollectStep (W := W))
    (⟨0, NeZero.pos W⟩, none, ⟨0, NeZero.pos W⟩) listV (dirEdgeArray W H)).1.2.2
  -- Step 3: filter S from b2 -> b1
  have hspecS := stepBlock_peelFilterS_spec (W := W) (by omega) H
  set listS := (stepBlock (peelFilterSStep (W := W)) () (peelSummaryArray W H)).2
  obtain ⟨cfg₃, hrun₃, hdsS₃, hout₃⟩ := emScanMap_run hB (by omega) (peelFilterSStep (W := W))
    (inBase := b2) (outBase := b1) (xs := peelSummaryArray W H) (by rw [hlenL]; omega)
    (by rw [hlenL]; have := numBlocks_mono (B := B) (show n ≤ n + 2 * G.edgeFinset.card by omega)
        rcases hd21 with h | h <;> [right; left] <;> omega)
    () cfg₂ hwf₂ hdsL₂
  have hwf₃ : cfg₃.WellFormed B := hrun₃.wellFormed hwf₂
  have hnbS : numBlocks B listS.length ≤ numBlocks B n := numBlocks_mono hspecS.1
  change ∀ a, a < b1.val ∨ b1.val + numBlocks B listS.length ≤ a →
    cfg₃.disk a = cfg₂.disk a at hout₃
  have hdsL₃ : DiskSlice cfg₃.disk B b2.val (peelSummaryArray W H) :=
    hdsL₂.frame_unchanged fun r hr => hout₃ _ (by
      rw [hlenL] at hr
      have := numBlocks_mono (B := B) (show n ≤ n + 2 * G.edgeFinset.card by omega)
      rcases hd21 with h | h <;> [left; right] <;> omega)
  -- Step 4: sort S (b1 -> b4, scratch b3) in ≤ 6 * sortIO M B n
  obtain ⟨sortedS, cfg₄, io₄, hrun₄, hio₄, hpermS, hpwS, hdsSS₄, hout₄⟩ :=
    emSort_run hB hF (leF0Desc (W := W)) leF0Desc_trans leF0Desc_total
      (inBase := b1) (scratchBase := b3) (outBase := b4) (xs := listS) (by omega)
      (by rcases hd41 with h | h <;> [left; right] <;> omega)
      (by rcases hd31 with h | h <;> [left; right] <;> omega)
      (by rcases hd43 with h | h <;> [left; right] <;> omega)
      hwf₃ hdsS₃
  have hwf₄ : cfg₄.WellFormed B := hrun₄.wellFormed hwf₃
  have hlenSS : sortedS.length = listS.length := hpermS.length_eq
  have hdsL₄ : DiskSlice cfg₄.disk B b2.val (peelSummaryArray W H) :=
    hdsL₃.frame_unchanged fun r hr => by
      rw [hlenL] at hr
      exact hout₄ _
        (by rcases hd42 with h | h <;> [right; left] <;> omega)
        (by rcases hd32 with h | h <;> [right; left] <;> omega)
  -- Step 5: reverse peelSummaryArray from b2 -> b3
  obtain ⟨cfg₅, hrun₅, hdsRev₅, hout₅⟩ := emReverse_run hB (by omega)
    (inBase := b2) (len := ⟨n, by omega⟩) (outBase := b3) (xs := peelSummaryArray W H)
    (by rw [hlenL]; omega) (by rw [hlenL])
    (by rw [hlenL]; rcases hd32 with h | h <;> [left; right] <;> omega) hwf₄ hdsL₄
  have hwf₅ : cfg₅.WellFormed B := hrun₅.wellFormed hwf₄
  have hdsSS₅ : DiskSlice cfg₅.disk B b4.val sortedS :=
    hdsSS₄.frame_unchanged fun r hr => hout₅ _ (by
      rw [hlenSS] at hr; rw [hlenL]; rcases hd43 with h | h <;> [left; right] <;> omega)
  -- Step 6: two-stream peelCheckStep on (b3, b4 -> b1, 0 writes)
  have hSS_pw : sortedS.Pairwise fun a b => b.f0.val ≤ a.f0.val :=
    hpwS.imp fun {a b} h => by simp only [leF0Desc_eq_true] at h; exact h
  have hSS_form : ∀ e ∈ sortedS, ∃ j : Fin n, e = mkElem W j.val 0 0 0 :=
    fun e he => hspecS.2.1 e (hpermS.subset he)
  have hSS_cnt : ∀ j : Fin n, sortedS.count (mkElem W j.val 0 0 0) =
      newlyIsolatedCount H (Equiv.refl (Fin n)) j :=
    fun j => by rw [hpermS.count_eq]; exact hspecS.2.2 j
  have hchk := runTwoStream_peelCheck_spec (W := W) (by omega) H sortedS hSS_pw hSS_form hSS_cnt
  have hnIso_eq : nIsoF = ⟨initialIsolatedCount H (Equiv.refl (Fin n)), by
      have hle : initialIsolatedCount H (Equiv.refl (Fin n)) ≤ n :=
        (Finset.card_le_univ _).trans (by simp)
      omega⟩ := Fin.ext hcol.1
  obtain ⟨cfg₆, hrun₆, _, hout₆⟩ := emTwoStream_run hB (by omega) (peelCheckStep (W := W))
    (baseL := b3) (baseR := b4) (outBase := b1)
    (xs := (peelSummaryArray W H).reverse) (ys := sortedS)
    (by rw [List.length_reverse, hlenL, hlenSS]; omega)
    (by rw [List.length_reverse, hlenL, hlenSS]
        have := numBlocks_mono (B := B) (show n + listS.length ≤ 2 * n by omega)
        rcases hd31 with h | h <;> [right; left] <;> omega)
    (by rw [List.length_reverse, hlenL, hlenSS]
        have := numBlocks_mono (B := B) (show n + listS.length ≤ 2 * n by omega)
        rcases hd41 with h | h <;> [right; left] <;> omega)
    (⟨n, by omega⟩, nIsoF, true) cfg₅ hwf₅ hdsRev₅ hdsSS₅
  have hout6_nil : (runTwoStream (peelCheckStep (W := W)) (⟨n, by omega⟩, nIsoF, true)
      (peelSummaryArray W H).reverse sortedS).2 = [] := by
    rw [hnIso_eq]; exact hchk.1
  have hdisk₆ : cfg₆.disk = cfg₅.disk := by
    funext a; exact hout₆ a (by rw [hout6_nil, List.length_nil, numBlocks_zero]; omega)
  set ans := (runTwoStream (peelCheckStep (W := W)) (⟨n, by omega⟩, nIsoF, true)
    (peelSummaryArray W H).reverse sortedS).1.2.2
  have hans_iff : ans = true ↔ G.IsThresholdGraph := by
    have h1 : ans = true ↔ thresholdPeelCheck H (Equiv.refl (Fin n)) := by
      dsimp only [ans]; rw [hnIso_eq]; exact hchk.2
    rw [h1]
    have hdegH : IsNonDecreasingDeg H (Equiv.refl (Fin n)) := by
      intro u v huv
      dsimp only [Equiv.refl_apply]
      have hdeq : ∀ x : Fin n,
          (H.neighborFinset x).card = (G.neighborFinset (σ x)).card := fun x => by
        refine Finset.card_bij (fun y _ => σ y) (fun y hy => ?_) (fun _ _ _ _ h => σ.injective h)
          (fun z hz => ⟨σ.symm z, ?_, σ.apply_symm_apply z⟩)
        · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj] at hy ⊢; exact hy
        · simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
            σ.apply_symm_apply] at hz ⊢; exact hz
      have h1 := hdeg huv
      simp only [← SimpleGraph.card_neighborFinset_eq_degree] at h1 ⊢
      convert h1 using 1 <;> [exact hdeq u; exact hdeq v]
    rw [thresholdPeelCheck_iff_isThresholdGraph hdegH]
    -- `G.comap σ` is isomorphic to `G` via `σ`!
    have hiso : H ≃g G :=
      { toEquiv := σ
        map_rel_iff' := fun {_ _} => Iff.rfl }
    rw [isThresholdGraph_iff_forbidden_and_elim.1, isThresholdGraph_iff_forbidden_and_elim.1]
    constructor
    · rintro ⟨hP4, hC4, h2K2⟩
      exact ⟨⟨fun f => hP4.false (hiso.symm.toEmbedding.comp f)⟩,
        ⟨fun f => hC4.false (hiso.symm.toEmbedding.comp f)⟩,
        ⟨fun f => h2K2.false (hiso.symm.toEmbedding.comp f)⟩⟩
    · rintro ⟨hP4, hC4, h2K2⟩
      exact ⟨⟨fun f => hP4.false (hiso.toEmbedding.comp f)⟩,
        ⟨fun f => hC4.false (hiso.toEmbedding.comp f)⟩,
        ⟨fun f => h2K2.false (hiso.toEmbedding.comp f)⟩⟩
  -- Combine EMProg.Run and I/O bound
  have hnb_n_le : numBlocks B n ≤ sortIO M B n :=
    (numBlocks_le_scanIO B n).trans (scanIO_le_sortIO M B n)
  have hnb_m_le : numBlocks B (2 * G.edgeFinset.card) ≤ scanIO B (2 * G.edgeFinset.card) :=
    numBlocks_le_scanIO B _
  have hio_tot : numBlocks B n +
      ((numBlocks B n + numBlocks B (2 * G.edgeFinset.card) + numBlocks B n) +
        ((numBlocks B n + numBlocks B listS.length) +
          (io₄ + (2 * numBlocks B n + (numBlocks B n + numBlocks B listS.length))))) ≤
      20 * sortIO M B n + scanIO B (2 * G.edgeFinset.card) := by
    have := sortIO_mono (M := M) (B := B) hspecS.1
    omega
  have hrun₂' := hrun₂
  simp only [hlenV, dirEdgeArray_length, hmH, hcol2, hlenL] at hrun₂'
  have hrun₃' := hrun₃; simp only [hlenL] at hrun₃'
  have hrun₅' := hrun₅; simp only [hlenL] at hrun₅'
  have hrun₆' := hrun₆
  simp only [List.length_reverse, hlenL, hlenSS, hout6_nil, List.length_nil, numBlocks_zero,
    Nat.add_zero] at hrun₆'
  refine ⟨ans, cfg₆, _, ?_, hio_tot, hans_iff, fun a h1 h2 h3 h4 => ?_⟩
  · dsimp only [emThresholdPeel]
    let In := Fin W × Fin W × Fin W × Fin W × Fin W × Fin W × Fin W
    let inp0 : In := (dirBase, ⟨n, by omega⟩, ⟨2 * G.edgeFinset.card, by omega⟩, b1, b2, b3, b4)
    let lenSF : Fin W := ⟨listS.length, by omega⟩
    refine EMProg.run_comp hwf (cfg₁ := cfg₁) (c := inp0) ?_ ?_
    · rw [← Nat.zero_add (numBlocks B n)]
      refine EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) ?_
      simpa only [Nat.add_zero] using
        EMProg.run_comp hwf (EMProg.run_first _ hrun₁) (EMProg.run_pure _ _ cfg₁)
    · refine EMProg.run_comp hwf₁ (cfg₁ := cfg₂) (c := (inp0, nIsoF)) ?_ ?_
      · rw [← Nat.zero_add (numBlocks B n + numBlocks B (2 * G.edgeFinset.card) + numBlocks B n)]
        refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
        simp only [inp0, hfn_nb n (by omega), hfn_nb (2 * G.edgeFinset.card) (by omega)]
        simpa only [Nat.add_zero] using
          EMProg.run_comp hwf₁ (EMProg.run_first _ hrun₂') (EMProg.run_pure _ _ cfg₂)
      · refine EMProg.run_comp hwf₂ (cfg₁ := cfg₃) (c := ((inp0, nIsoF), lenSF)) ?_ ?_
        · rw [← Nat.zero_add (numBlocks B n + numBlocks B listS.length)]
          refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
          simp only [inp0, hfn_nb n (by omega)]
          simpa only [Nat.add_zero] using
            EMProg.run_comp hwf₂ (EMProg.run_first _ hrun₃') (EMProg.run_pure _ _ cfg₃)
        · refine EMProg.run_comp hwf₃ (cfg₁ := cfg₄) (c := ((inp0, nIsoF), lenSF)) ?_ ?_
          · rw [← Nat.zero_add io₄]
            refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
            simp only [inp0, lenSF, hfn_nb listS.length (by omega)]
            simpa only [Nat.add_zero] using
              EMProg.run_comp hwf₃ (EMProg.run_first _ hrun₄) (EMProg.run_pure _ _ cfg₄)
          · refine EMProg.run_comp hwf₄ (cfg₁ := cfg₅) (c := ((inp0, nIsoF), lenSF)) ?_ ?_
            · rw [← Nat.zero_add (2 * numBlocks B n)]
              refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
              simpa only [Nat.add_zero] using
                EMProg.run_comp hwf₄ (EMProg.run_first _ hrun₅') (EMProg.run_pure _ _ cfg₅)
            · rw [← Nat.zero_add (numBlocks B n + numBlocks B listS.length)]
              refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
              simp only [inp0, lenSF, hfn_nb n (by omega), hfn_nb listS.length (by omega)]
              simpa only [Nat.add_zero] using
                EMProg.run_comp hwf₅ hrun₆' (EMProg.run_pure _ _ cfg₆)
  · rw [hdisk₆,
      hout₅ a (by rw [hlenL]; exact h3),
      hout₄ a (by rcases h4 with h | h <;> [left; right] <;> omega)
        (by rcases h3 with h | h <;> [left; right] <;> omega),
      hout₃ a (by rcases h1 with h | h <;> [left; right] <;> omega),
      hout₂ a (by rw [hlenL]; exact h2),
      hout₁ a h1]

end Papers.arxiv_2210_13057
