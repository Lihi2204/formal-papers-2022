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

public import Papers.arxiv_2210_13057.EMCycleRankCore

import Mathlib.Tactic.Ring

/-!
# External-Memory Cycle Ranking Primitives & Unwind Step (`emUnwindStep`)

This module implements shared two-stream/sorting primitives and the unwind round (`emUnwindStep`)
of deterministic external-memory cycle ranking (`EMCycleRank.lean`):
- Generic two-stream primitives: lock-step zip (`crZipStep`), concatenation (`crConcatStep`), and
  sorted-key join (`crJoinStep`), plus unique-sort characterizations under `leF0`.
- Survivor numbering steps (`crOldToNewStep`, `crNewToOldStep`) and stack-frame invariant
  (`StackFrame`).
- `emUnwindStep` & `emUnwindStep_run`: pops one stack frame at `sp`, lifts `cycleRankArray` from
  length `L'` to length `L` via `liftCycleRanking` in `≤ 30 * sortIO M B L` I/Os.
-/

public section

namespace Papers.arxiv_2210_13057

/-! ### Generic two-stream & sorting lemmas -/

/-- Lock-step two-stream zip-filter step applying `f` to paired elements. -/
@[expose]
def crZipStep {W : ℕ} (f : EMElem W → EMElem W → Option (EMElem W)) :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some a, some b => ((), true, true, f a b)
  | (), some _, none => ((), true, false, none)
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

theorem runTwoStream_crZip {W : ℕ} (f : EMElem W → EMElem W → Option (EMElem W))
    (xs ys : List (EMElem W)) (hlen : xs.length = ys.length) :
    (runTwoStream (crZipStep f) () xs ys).2 = (List.zipWith f xs ys).filterMap id := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [runTwoStream_nil_nil]
      | cons _ _ => simp at hlen
  | cons a atl ih =>
      cases ys with
      | nil => simp at hlen
      | cons b btl =>
          rw [runTwoStream_cons_cons]
          simp only [crZipStep, Bool.true_or, ↓reduceIte, List.zipWith_cons_cons]
          have h := ih btl (by simpa using hlen)
          cases hf : f a b <;> simp [h]

/-- Two-stream concatenation step emitting `xs` followed by `ys`. -/
@[expose]
def crConcatStep {W : ℕ} :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some a, _ => ((), true, false, some a)
  | (), none, some b => ((), false, true, some b)
  | (), none, none => ((), false, false, none)

theorem runTwoStream_crConcat {W : ℕ} (xs ys : List (EMElem W)) :
    (runTwoStream (crConcatStep (W := W)) () xs ys).2 = xs ++ ys := by
  induction xs with
  | nil =>
      induction ys with
      | nil => simp [runTwoStream_nil_nil]
      | cons b btl ih =>
          rw [runTwoStream_nil_cons]
          simp [crConcatStep, ih]
  | cons a atl ih =>
      cases ys with
      | nil => rw [runTwoStream_cons_nil]; simp [crConcatStep, ih]
      | cons b btl => rw [runTwoStream_cons_cons]; simp [crConcatStep, ih]

/-- Sorted-stream inner join on `f0`: advances whichever side has smaller `f0`; on equality emits
`some (f a b)` and advances both. -/
@[expose]
def crJoinStep {W : ℕ} (f : EMElem W → EMElem W → EMElem W) :
    Unit → Option (EMElem W) → Option (EMElem W) → Unit × Bool × Bool × Option (EMElem W)
  | (), some a, some b =>
      if a.f0.val < b.f0.val then ((), true, false, none)
      else if b.f0.val < a.f0.val then ((), false, true, none)
      else ((), true, true, some (f a b))
  | (), some _, none => ((), true, false, none)
  | (), none, some _ => ((), false, true, none)
  | (), none, none => ((), false, false, none)

theorem runTwoStream_crJoin {W : ℕ} (f : EMElem W → EMElem W → EMElem W)
    {xs ys : List (EMElem W)}
    (hxs : xs.Pairwise fun a b => a.f0.val < b.f0.val)
    (hys : ys.Pairwise fun a b => a.f0.val < b.f0.val)
    (hsub : ∀ y ∈ ys, ∃ x ∈ xs, x.f0.val = y.f0.val) :
    (runTwoStream (crJoinStep f) () xs ys).2 =
      ys.filterMap fun y =>
        (xs.find? fun x => decide (x.f0.val = y.f0.val)).map fun x => f x y := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp [runTwoStream_nil_nil]
      | cons y _ =>
          obtain ⟨x, hx, _⟩ := hsub y List.mem_cons_self
          simp at hx
  | cons a atl ih =>
      rw [List.pairwise_cons] at hxs
      cases ys with
      | nil =>
          rw [runTwoStream_cons_nil]
          simp only [crJoinStep]
          exact ih hxs.2 List.Pairwise.nil (fun _ h => by simp at h)
      | cons b btl =>
          rw [List.pairwise_cons] at hys
          obtain ⟨x₀, hx₀, hx₀_eq⟩ := hsub b List.mem_cons_self
          have ha_le_b : a.f0.val ≤ b.f0.val := by
            simp only [List.mem_cons] at hx₀
            rcases hx₀ with rfl | hmem
            · omega
            · have := hxs.1 x₀ hmem; omega
          rw [runTwoStream_cons_cons]
          simp only [crJoinStep]
          by_cases hlt : a.f0.val < b.f0.val
          · simp only [hlt, ↓reduceIte, Bool.true_or, Bool.false_eq_true]
            have hsub' : ∀ y ∈ b :: btl, ∃ x ∈ atl, x.f0.val = y.f0.val := by
              intro y hy
              obtain ⟨x, hx, hxe⟩ := hsub y hy
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hmem
              · simp only [List.mem_cons] at hy
                rcases hy with rfl | hbtl
                · omega
                · have := hys.1 y hbtl; omega
              · exact ⟨x, hmem, hxe⟩
            rw [ih hxs.2 (List.pairwise_cons.mpr hys) hsub']
            apply List.filterMap_congr
            intro y hy
            have hne : a.f0.val ≠ y.f0.val := by
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hbtl
              · omega
              · have := hys.1 y hbtl; omega
            simp [hne]
          · have heq : a.f0.val = b.f0.val := by omega
            simp only [hlt, show ¬ (b.f0.val < a.f0.val) by omega, ↓reduceIte, Bool.true_or]
            have hsub' : ∀ y ∈ btl, ∃ x ∈ atl, x.f0.val = y.f0.val := by
              intro y hy
              obtain ⟨x, hx, hxe⟩ := hsub y (List.mem_cons_of_mem b hy)
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hmem
              · have := hys.1 y hy; omega
              · exact ⟨x, hmem, hxe⟩
            rw [ih hxs.2 hys.2 hsub', List.filterMap_cons, List.find?_cons,
              show decide (a.f0.val = b.f0.val) = true from decide_eq_true heq]
            simp only [Option.map_some]
            congr 1
            apply List.filterMap_congr
            intro y hy
            have hne : a.f0.val ≠ y.f0.val := by have := hys.1 y hy; omega
            simp [hne]

/-- Unique characterization of `emSort leF0` on a bijection-indexed `finRange L`. -/
theorem sort_leF0_finRange_eq {W L : ℕ} {ys : List (EMElem W)}
    (π : Fin L ≃ Fin L) (g : Fin L → EMElem W)
    (hf0 : ∀ x : Fin L, (g x).f0.val = (π x).val)
    (hperm : ys.Perm ((List.finRange L).map g))
    (hpw : ys.Pairwise fun a b => leF0 a b = true) :
    ys = (List.finRange L).map fun y => g (π.symm y) := by
  have hperm_ref :
      ((List.finRange L).map fun y => g (π.symm y)).Perm ((List.finRange L).map g) := by
    have h1 : ((List.finRange L).map fun y => g (π.symm y)) =
        ((List.finRange L).map π.symm).map g := by rw [List.map_map]; rfl
    rw [h1]
    apply List.Perm.map g
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange L).map π.symm.injective)
      (List.nodup_finRange L)).mpr ?_
    intro x
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨π x, π.symm_apply_apply x⟩
  have hpw_ref : ((List.finRange L).map fun y => g (π.symm y)).Pairwise
      (fun a b => leF0 a b = true) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange L).imp ?_
    intro a b hab
    simp only [leF0_eq_true, hf0, Equiv.apply_symm_apply]
    exact hab.le
  refine eq_of_perm_pairwise (hperm.trans hperm_ref.symm) hpw hpw_ref ?_
  intro a ha b hb h1 h2
  have ha' := hperm.subset ha
  have hb' := hperm.subset hb
  simp only [List.mem_map, List.mem_finRange, true_and] at ha' hb'
  obtain ⟨xa, rfl⟩ := ha'
  obtain ⟨xb, rfl⟩ := hb'
  simp only [leF0_eq_true, hf0] at h1 h2
  have hπ : π xa = π xb := Fin.ext (by omega)
  rw [π.injective hπ]

/-- Unique characterization of `emSort leF0` on a subset of `Fin L` mapped by a key-faithful `g`. -/
theorem sort_leF0_filter_eq {W L : ℕ} {ys : List (EMElem W)}
    (p : Fin L → Bool) (g : Fin L → EMElem W)
    (hf0 : ∀ x : Fin L, p x = true → (g x).f0.val = x.val)
    (hperm : ys.Perm (((List.finRange L).filter p).map g))
    (hpw : ys.Pairwise fun a b => leF0 a b = true) :
    ys = ((List.finRange L).filter p).map g := by
  have hpw_ref : (((List.finRange L).filter p).map g).Pairwise (fun a b => leF0 a b = true) := by
    rw [List.pairwise_map]
    refine ((List.pairwise_lt_finRange L).filter p).imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, List.mem_finRange, true_and] at ha hb
    simp only [leF0_eq_true, hf0 a ha, hf0 b hb]
    exact hab.le
  refine eq_of_perm_pairwise hperm hpw hpw_ref ?_
  intro a ha b hb h1 h2
  have ha' := hperm.subset ha
  have hb' := hperm.subset hb
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at ha' hb'
  obtain ⟨xa, hxa, rfl⟩ := ha'
  obtain ⟨xb, hxb, rfl⟩ := hb'
  simp only [leF0_eq_true, hf0 xa hxa, hf0 xb hxb] at h1 h2
  have : xa = xb := Fin.ext (by omega)
  rw [this]

/-! ### Step definitions for `emContractStep` & `emUnwindStep` -/

/-- Two-stream step assigning sequential survivor indices `0 .. L' - 1` to non-independent,
non-self-looping vertices during one cycle-ranking contraction round. -/
@[expose]
def crOldToNewStep {W : ℕ} [NeZero W] :
    Fin W → Option (EMElem W) → Option (EMElem W) → Fin W × Bool × Bool × Option (EMElem W)
  | cnt, some fl, some jp =>
      if fl.f1.val = 0 ∧ jp.f1.val ≠ fl.f0.val then
        (finOfNat W (cnt.val + 1), true, true, some (mkElem W fl.f0.val cnt.val 1 0))
      else
        (cnt, true, true, some (mkElem W fl.f0.val 0 0 0))
  | cnt, some _, none => (cnt, true, false, none)
  | cnt, none, some _ => (cnt, false, true, none)
  | cnt, none, none => (cnt, false, false, none)

/-- Scan-map step inverting the survivor old-to-new table (`f2 = 1`) into `(newId, oldId)`. -/
@[expose]
def crNewToOldStep {W : ℕ} [NeZero W] : Unit → EMElem W → Unit × Option (EMElem W)
  | (), e =>
      if e.f2.val = 1 then ((), some (mkElem W e.f1.val e.f0.val 0 0)) else ((), none)

theorem runTwoStream_crOldToNew {W L : ℕ} [NeZero W] (hLW : L < W) (hW2 : 2 ≤ W)
    (succ : Fin L ≃ Fin L) (w : Fin L → ℕ) (inI : Fin L → Bool) :
    let flagL := indepFlagArray W L inI
    let jumpL := (List.finRange L).map fun x =>
      mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x) (if inI (succ x) then 1 else 0)
    let r := runTwoStream (crOldToNewStep (W := W)) ⟨0, NeZero.pos W⟩ flagL jumpL
    r.1.val = (survList succ inI).length ∧
    r.2 = (List.finRange L).map fun x =>
      if hx : isSurvOf succ inI x = true then
        mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
      else mkElem W x.val 0 0 0 := by
  dsimp only
  have hsurv_len : (survList succ inI).length ≤ L := by
    exact survList_length_le succ inI
  have hgen : ∀ (xs : List (Fin L)) (pref : List (Fin L)) (cnt : ℕ)
      (_hpref_s : ∀ a ∈ pref, isSurvOf succ inI a = true)
      (_hpref_lt : ∀ a ∈ pref, ∀ b ∈ xs, a.val < b.val)
      (_hpw : xs.Pairwise (· < ·))
      (_hcat : pref ++ xs.filter (isSurvOf succ inI) = survList succ inI)
      (_hcnt : cnt = pref.length),
      let fls := xs.map fun x => mkElem W x.val (if inI x then 1 else 0) 0 0
      let jps := xs.map fun x =>
        mkElem W x.val (jumpOf succ inI x).val (wJumpOf succ w inI x)
          (if inI (succ x) then 1 else 0)
      let r := runTwoStream (crOldToNewStep (W := W))
        ⟨cnt, by
          have hpl : pref.length ≤ (survList succ inI).length := by
            have := congrArg List.length _hcat
            simp only [List.length_append] at this; omega
          omega⟩ fls jps
      r.1.val = (survList succ inI).length ∧
      r.2 = xs.map fun x =>
        if hx : isSurvOf succ inI x = true then
          mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
        else mkElem W x.val 0 0 0 := by
    intro xs
    induction xs with
    | nil =>
        intro pref cnt _ _ _ hcat hcnt
        dsimp only; simp only [List.map_nil, runTwoStream_nil_nil]
        have hlen := congrArg List.length hcat
        simp only [List.filter_nil, List.append_nil] at hlen
        exact ⟨by omega, trivial⟩
    | cons a tl ih =>
        intro pref cnt hpref_s hpref_lt hpw hcat hcnt
        rw [List.pairwise_cons] at hpw
        have hpl : pref.length ≤ (survList succ inI).length := by
          have := congrArg List.length hcat
          simp only [List.length_append] at this; omega
        have hstep_ts :
            runTwoStream (crOldToNewStep (W := W)) ⟨cnt, by omega⟩
              ((a :: tl).map fun x => mkElem W x.val (if inI x then 1 else 0) 0 0)
              ((a :: tl).map fun x => mkElem W x.val (jumpOf succ inI x).val
                (wJumpOf succ w inI x) (if inI (succ x) then 1 else 0)) =
            let st' : Fin W := if isSurvOf succ inI a = true then finOfNat W (cnt + 1)
              else ⟨cnt, by omega⟩
            let out1 := if isSurvOf succ inI a = true then mkElem W a.val cnt 1 0
              else mkElem W a.val 0 0 0
            let tail := runTwoStream (crOldToNewStep (W := W)) st'
              (tl.map fun x => mkElem W x.val (if inI x then 1 else 0) 0 0)
              (tl.map fun x => mkElem W x.val (jumpOf succ inI x).val
                (wJumpOf succ w inI x) (if inI (succ x) then 1 else 0))
            (tail.1, out1 :: tail.2) := by
          rw [List.map_cons, List.map_cons, runTwoStream_cons_cons]
          cases hi : inI a <;> by_cases hj : jumpOf succ inI a = a
          · simp [crOldToNewStep, hi, hj, isSurvOf_eq_and, finOfNat_val (by omega : a.val < W),
              finOfNat_val (by omega : 0 < W)]
          · have hjv : (jumpOf succ inI a).val ≠ a.val := fun h => hj (Fin.ext h)
            simp [crOldToNewStep, hi, hj, hjv, isSurvOf_eq_and, finOfNat_val (by omega : a.val < W),
              finOfNat_val (by omega : 0 < W),
              finOfNat_val (by omega : (jumpOf succ inI a).val < W)]
          · simp [crOldToNewStep, hi, isSurvOf_eq_and, finOfNat_val (by omega : a.val < W),
              finOfNat_val (by omega : 1 < W)]
          · simp [crOldToNewStep, hi, isSurvOf_eq_and, finOfNat_val (by omega : a.val < W),
              finOfNat_val (by omega : 1 < W)]
        dsimp only
        rw [hstep_ts]
        by_cases ha_s : isSurvOf succ inI a = true
        · have hcat' : (pref ++ [a]) ++ tl.filter (isSurvOf succ inI) = survList succ inI := by
            rw [List.append_assoc, List.singleton_append]
            simpa [List.filter_cons, ha_s] using hcat
          have hcnt_lt : cnt < (survList succ inI).length := by
            have := congrArg List.length hcat'
            simp only [List.length_append, List.length_singleton] at this; omega
          have hidx_eq : ((survEquiv succ inI).symm ⟨a, ha_s⟩).val = cnt := by
            have h1 : (survList succ inI)[((survEquiv succ inI).symm ⟨a, ha_s⟩).val]'(by
                exact ((survEquiv succ inI).symm ⟨a, ha_s⟩).isLt) = a := by
              rw [← survEquiv_apply_val]
              exact congrArg Subtype.val ((survEquiv succ inI).apply_symm_apply ⟨a, ha_s⟩)
            have h2 : (survList succ inI)[cnt]'hcnt_lt = a := by
              have hlen1 : cnt < (pref ++ [a]).length := by simp; omega
              simp only [← hcat']
              rw [List.getElem_append_left hlen1, List.getElem_append_right (by omega)]
              simp [hcnt]
            have hfin : (survEquiv succ inI).symm ⟨a, ha_s⟩ = ⟨cnt, hcnt_lt⟩ :=
              (List.nodup_iff_injective_getElem.mp (survList_nodup succ inI)) (h1.trans h2.symm)
            exact congrArg Fin.val hfin
          have hfn : finOfNat W (cnt + 1) = ⟨cnt + 1, by omega⟩ := Fin.ext (finOfNat_val (by omega))
          simp only [ha_s, ↓reduceIte, hfn, List.map_cons, ↓reduceDIte, hidx_eq]
          have hih := ih (pref ++ [a]) (cnt + 1)
            (fun x hx => by
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with h | rfl
              · exact hpref_s x h
              · exact ha_s)
            (fun x hx b hb => by
              simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with h | rfl
              · exact hpref_lt x h b (List.mem_cons_of_mem a hb)
              · exact hpw.1 b hb)
            hpw.2 hcat' (by simp [hcnt])
          dsimp only at hih
          exact ⟨hih.1, congrArg (mkElem W a.val cnt 1 0 :: ·) hih.2⟩
        · have hcat' : pref ++ tl.filter (isSurvOf succ inI) = survList succ inI := by
            simpa [List.filter_cons, ha_s] using hcat
          have hns : isSurvOf succ inI a = false := Bool.eq_false_iff.mpr ha_s
          simp only [hns, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, List.map_cons]
          have hih := ih pref cnt hpref_s
            (fun x hx b hb => hpref_lt x hx b (List.mem_cons_of_mem a hb))
            hpw.2 hcat' hcnt
          dsimp only at hih
          exact ⟨hih.1, congrArg (mkElem W a.val 0 0 0 :: ·) hih.2⟩
  simpa [indepFlagArray_eq_map] using hgen (List.finRange L) [] 0
    (fun _ h => by simp at h) (fun _ h => by simp at h) (List.pairwise_lt_finRange L)
    (by simp [survList_eq_filter]) rfl

theorem stepBlock_crNewToOld {W L : ℕ} [NeZero W] (hLW : L < W) (hW2 : 2 ≤ W)
    (succ : Fin L ≃ Fin L) (inI : Fin L → Bool) :
    (stepBlock (crNewToOldStep (W := W)) ()
      ((List.finRange L).map fun x =>
        if hx : isSurvOf succ inI x = true then
          mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
        else mkElem W x.val 0 0 0)).2 =
      (List.finRange (survList succ inI).length).map fun i =>
        mkElem W i.val (survEquiv succ inI i).val.val 0 0 := by
  have hfilt : ∀ xs : List (EMElem W),
      (stepBlock (crNewToOldStep (W := W)) () xs).2 =
        xs.filterMap fun e => if e.f2.val = 1 then some (mkElem W e.f1.val e.f0.val 0 0)
          else none := by
    intro xs; induction xs with
    | nil => simp [stepBlock_nil]
    | cons a tl ih =>
        rw [stepBlock_cons]; dsimp only [crNewToOldStep]
        split_ifs with h <;> simp [ih, h]
  rw [hfilt, List.filterMap_map]
  have hL'_le : (survList succ inI).length ≤ L := by
    exact survList_length_le succ inI
  have hsimp : ((List.finRange L).filterMap fun x =>
      let e := if hx : isSurvOf succ inI x = true then
        mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
      else mkElem W x.val 0 0 0
      if e.f2.val = 1 then some (mkElem W e.f1.val e.f0.val 0 0) else none) =
      (survList succ inI).map fun x =>
        if hx : isSurvOf succ inI x = true then
          mkElem W ((survEquiv succ inI).symm ⟨x, hx⟩).val x.val 0 0
        else mkElem W 0 0 0 0 := by
    conv_rhs => arg 2; rw [survList_eq_filter]
    have hgen : ∀ l : List (Fin L),
        (l.filterMap fun x =>
          let e := if hx : isSurvOf succ inI x = true then
            mkElem W x.val ((survEquiv succ inI).symm ⟨x, hx⟩).val 1 0
          else mkElem W x.val 0 0 0
          if e.f2.val = 1 then some (mkElem W e.f1.val e.f0.val 0 0) else none) =
        (l.filter (isSurvOf succ inI)).map fun x =>
          if hx : isSurvOf succ inI x = true then
            mkElem W ((survEquiv succ inI).symm ⟨x, hx⟩).val x.val 0 0
          else mkElem W 0 0 0 0 := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases hx : isSurvOf succ inI a = true
          · have hlt_i : ((survEquiv succ inI).symm ⟨a, hx⟩).val < W := by
              have := ((survEquiv succ inI).symm ⟨a, hx⟩).isLt; omega
            have hf0 : (mkElem W a.val ((survEquiv succ inI).symm ⟨a, hx⟩).val 1 0).f0.val =
                a.val := finOfNat_val (by omega)
            have hf1 : (mkElem W a.val ((survEquiv succ inI).symm ⟨a, hx⟩).val 1 0).f1.val =
                ((survEquiv succ inI).symm ⟨a, hx⟩).val := finOfNat_val hlt_i
            have hf2 : (mkElem W a.val ((survEquiv succ inI).symm ⟨a, hx⟩).val 1 0).f2.val = 1 :=
              finOfNat_val (by omega)
            simp only [hx, ↓reduceDIte, hf0, hf1, hf2, ↓reduceIte, List.map_cons, ih]
          · simp [hx, finOfNat_val (by omega : 0 < W), ih]
    exact hgen (List.finRange L)
  simp only [Function.comp_def]
  rw [hsimp]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hiL' : i < (survList succ inI).length := by
      simp only [List.length_map] at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hx : isSurvOf succ inI ((survList succ inI)[i]'hiL') = true :=
      (mem_survList succ inI _).mp (List.getElem_mem hiL')
    simp only [hx, ↓reduceDIte]
    have heq : (survEquiv succ inI).symm ⟨(survList succ inI)[i]'hiL', hx⟩ = ⟨i, hiL'⟩ := by
      apply (survEquiv succ inI).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply, survEquiv_apply_val]
    rw [heq, survEquiv_apply_val]

/-- Slot address inside `workBase` (needs `39 * Q` blocks for `Q = numBlocks B L`). -/
@[expose]
def crSlot {W : ℕ} [NeZero W] (B : ℕ) (lF workBase : Fin W) (idx : ℕ) : Fin W :=
  finOfNat W (workBase.val + idx * numBlocks B lF.val)

/-! ### External-memory unwind step (`emUnwindStep`) -/

/-- One unwind round: input `(sp, curBase, workBase)`, returns `prevSp`. -/
def emUnwindStep {W M B : ℕ} [NeZero W] (hF8 : 8 ≤ M / B) :
    EMProg W M B (Fin W × Fin W × Fin W) (Fin W) :=
  let hF1 : 1 ≤ M / B := by omega
  let hF4 : 4 ≤ M / B := by omega
  let St := (Fin W × Fin W × Fin W) × (Fin W × Fin W × Fin W × Fin W × Fin W)
  let sl (st : St) (idx : ℕ) : Fin W := crSlot B st.2.2.1 st.1.2.2 idx
  let pRead : EMProg W M B (Fin W × Fin W × Fin W) St :=
    EMProg.pure (fun inp => (inp, inp.1))
    |>.comp ((emReadFrameHdr hF1).first (Fin W × Fin W × Fin W))
  let pMapOld : EMProg W M B St St :=
    EMProg.pure (fun st : St =>
      let ((sp, curB, _), (_, _, l'F, nSpl, nRet)) := st
      let n2oB := finOfNat W (sp.val + 2 + numBlocks B nSpl.val + numBlocks B nRet.val)
      let qL' := finOfNat W (numBlocks B l'F.val)
      (st, (curB, qL', n2oB, qL', sl st 0, ())))
    |>.comp (((emTwoStream hF4 (crZipStep fun cr n2o =>
      some (mkElem W n2o.f1.val cr.f1.val cr.f2.val cr.f3.val))).first St).comp
      (EMProg.pure fun (st, _) => st))
  let pCatKeep : EMProg W M B St St :=
    EMProg.pure (fun st : St =>
      let ((sp, _, _), (_, _, l'F, nSpl, nRet)) := st
      let retB := finOfNat W (sp.val + 2 + numBlocks B nSpl.val)
      (st, (sl st 0, finOfNat W (numBlocks B l'F.val), retB,
        finOfNat W (numBlocks B nRet.val), sl st 1, ())))
    |>.comp (((emTwoStream hF4 (crConcatStep (W := W))).first St).comp
      (EMProg.pure fun (st, _) => st))
  let pSortKeep : EMProg W M B St St :=
    EMProg.pure (fun st : St =>
      let (_, (_, _, l'F, _, nRet)) := st
      (st, (sl st 1, finOfNat W (numBlocks B (l'F.val + nRet.val)), sl st 9, sl st 2)))
    |>.comp (((emSort (W := W) (M := M) (B := B) (leF0 (W := W))).first St).comp
      (EMProg.pure fun (st, _) => st))
  let pJoinSpl : EMProg W M B St St :=
    EMProg.pure (fun st : St =>
      let ((sp, _, _), (_, _, l'F, nSpl, nRet)) := st
      let splB := finOfNat W (sp.val + 2)
      (st, (sl st 2, finOfNat W (numBlocks B (l'F.val + nRet.val)), splB,
        finOfNat W (numBlocks B nSpl.val), sl st 3, ())))
    |>.comp (((emTwoStream hF4 (crJoinStep fun k s =>
      mkElem W s.f1.val k.f1.val ((k.f2.val + s.f2.val) % k.f3.val) k.f3.val)).first St).comp
      (EMProg.pure fun (st, _) => st))
  let pCatAll : EMProg W M B St St :=
    EMProg.pure (fun st : St =>
      let (_, (_, _, l'F, nSpl, nRet)) := st
      (st, (sl st 2, finOfNat W (numBlocks B (l'F.val + nRet.val)), sl st 3,
        finOfNat W (numBlocks B nSpl.val), sl st 4, ())))
    |>.comp (((emTwoStream hF4 (crConcatStep (W := W))).first St).comp
      (EMProg.pure fun (st, _) => st))
  let pSortAll : EMProg W M B St (Fin W) :=
    EMProg.pure (fun st : St =>
      let ((_, curB, _), (prevSp, lF, _, _, _)) := st
      (prevSp, (sl st 4, finOfNat W (numBlocks B lF.val), sl st 9, curB)))
    |>.comp (((emSort (W := W) (M := M) (B := B) (leF0 (W := W))).first (Fin W)).comp
      (EMProg.pure fun (prevSp, ()) => prevSp))
  pRead.comp (pMapOld.comp (pCatKeep.comp (pSortKeep.comp (pJoinSpl.comp (pCatAll.comp pSortAll)))))

/-! ### Stack frame invariant & operational theorems -/

/-- Exact contents of one contraction stack frame stored starting at `sp`. -/
structure StackFrame (W B L : ℕ) [NeZero W] (succ : Fin L ≃ Fin L) (w orig : Fin L → ℕ)
    (inI : Fin L → Bool) (prevSp sp : Fin W) (disk : ℕ → List (EMElem W)) : Prop where
  hind : ∀ x : Fin L, inI x = true → inI (succ x) = false
  nSpl_eq : ((List.finRange L).filter fun x => inI (succ x)).length < W
  nRet_eq : ((List.finRange L).filter (isRetOf succ inI)).length < W
  l'_lt : (survList succ inI).length < W
  hdr0 : disk sp.val =
    [mkElem W prevSp.val L (survList succ inI).length
      ((List.finRange L).filter fun x => inI (succ x)).length]
  hdr1 : disk (sp.val + 1) =
    [mkElem W ((List.finRange L).filter (isRetOf succ inI)).length 0 0 0]
  spl : DiskSlice disk B (sp.val + 2)
    (((List.finRange L).filter fun x => inI (succ x)).map fun x =>
      mkElem W x.val (succ x).val (w x) 0)
  ret : DiskSlice disk B
    (sp.val + 2 + numBlocks B ((List.finRange L).filter fun x => inI (succ x)).length)
    (((List.finRange L).filter (isRetOf succ inI)).map fun x =>
      mkElem W x.val (orig x) 0 (wJumpOf succ w inI x))
  n2o : DiskSlice disk B
    (sp.val + 2 + numBlocks B ((List.finRange L).filter fun x => inI (succ x)).length +
      numBlocks B ((List.finRange L).filter (isRetOf succ inI)).length)
    ((List.finRange (survList succ inI).length).map fun i =>
      mkElem W i.val (survEquiv succ inI i).val.val 0 0)

theorem StackFrame.frame_unchanged {W B L : ℕ} [NeZero W] {succ : Fin L ≃ Fin L}
    {w orig : Fin L → ℕ} {inI : Fin L → Bool} {prevSp sp : Fin W}
    {disk₁ disk₂ : ℕ → List (EMElem W)}
    (hf : StackFrame W B L succ w orig inI prevSp sp disk₁)
    (heq : ∀ a, sp.val ≤ a →
      a < sp.val + 2 + numBlocks B ((List.finRange L).filter fun x => inI (succ x)).length +
        numBlocks B ((List.finRange L).filter (isRetOf succ inI)).length +
        numBlocks B (survList succ inI).length →
      disk₂ a = disk₁ a) :
    StackFrame W B L succ w orig inI prevSp sp disk₂ := by
  refine ⟨hf.hind, hf.nSpl_eq, hf.nRet_eq, hf.l'_lt, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq sp.val le_rfl (by omega), hf.hdr0]
  · rw [heq (sp.val + 1) (by omega) (by omega), hf.hdr1]
  · exact hf.spl.frame_unchanged fun t ht => heq _ (by omega) (by simp at ht; omega)
  · exact hf.ret.frame_unchanged fun t ht => heq _ (by omega) (by simp at ht; omega)
  · exact hf.n2o.frame_unchanged fun t ht => heq _ (by omega) (by simp at ht; omega)

private theorem filter_not_split_length' {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons]
      cases p a <;> simp <;> omega

/-- Operational verification of `emUnwindStep`: pops `StackFrame` at `sp` and lifts
`cycleRankArray` from `L'` survivors to all `L` vertices in `≤ 30 * sortIO M B L` I/Os. -/
theorem emUnwindStep_run {W M B : ℕ} [NeZero W] (hB : 1 ≤ B) (hF8 : 8 ≤ M / B)
    {L : ℕ} (hLW : L < W) (h2LW : 2 * L < W)
    {succ : Fin L ≃ Fin L} (hfpf : ∀ x, succ x ≠ x)
    {w orig : Fin L → ℕ} (hw_pos : ∀ x, 1 ≤ w x) (horig_inj : Function.Injective orig)
    (hsumW : Finset.univ.sum w < W) (horigW : ∀ x, orig x < W)
    {inI : Fin L → Bool} {prevSp sp curBase workBase : Fin W}
    {cid' rank' clen' : Fin (survList succ inI).length → ℕ}
    {cfg : EMConfig W (M / B)} (hwf : cfg.WellFormed B)
    (hframe : StackFrame W B L succ w orig inI prevSp sp cfg.disk)
    (hcr' : IsCycleRanking (survSucc succ hframe.hind)
      (fun i => wJumpOf succ w inI (survEquiv succ inI i).val)
      (fun i => orig (survEquiv succ inI i).val) cid' rank' clen')
    (hcur : DiskSlice cfg.disk B curBase.val
      (cycleRankArray W (survList succ inI).length cid' rank' clen'))
    (hworkW : workBase.val + 39 * numBlocks B L < W)
    (hspW : sp.val + 2 + 3 * numBlocks B L < W)
    (hdisj_wc : workBase.val + 39 * numBlocks B L ≤ curBase.val ∨
      curBase.val + numBlocks B L ≤ workBase.val)
    (hdisj_ws : workBase.val + 39 * numBlocks B L ≤ sp.val ∨
      sp.val + 2 + 3 * numBlocks B L ≤ workBase.val) :
    ∃ (cid rank clen : Fin L → ℕ) (cfg' : EMConfig W (M / B)) (io : ℕ),
      IsCycleRanking succ w orig cid rank clen ∧
      (emUnwindStep (W := W) (M := M) (B := B) hF8).Run (sp, curBase, workBase) cfg prevSp cfg' io ∧
      io ≤ 30 * sortIO M B L ∧
      DiskSlice cfg'.disk B curBase.val (cycleRankArray W L cid rank clen) ∧
      (∀ a,
        (a < curBase.val ∨ curBase.val + numBlocks B L ≤ a) →
        (a < workBase.val ∨ workBase.val + 39 * numBlocks B L ≤ a) →
        cfg'.disk a = cfg.disk a) := by
  let Q := numBlocks B L
  let L' := (survList succ inI).length
  let splIdx := (List.finRange L).filter fun x => inI (succ x)
  let retIdx := (List.finRange L).filter (isRetOf succ inI)
  let keepIdx := (List.finRange L).filter fun x => !inI x
  let nSpl := splIdx.length
  let nRet := retIdx.length
  have hQ_le_sort : Q ≤ sortIO M B L :=
    (numBlocks_le_scanIO B L).trans
      (by exact scanIO_le_sortIO _ _ _)
  have hL'_le : L' ≤ L := by
    exact survList_length_le succ inI
  have hnSpl_le : nSpl ≤ L := by
    simpa [nSpl, splIdx] using List.length_filter_le _ (List.finRange L)
  have hnRet_le : nRet ≤ L := by
    simpa [nRet, retIdx] using List.length_filter_le _ (List.finRange L)
  have hkeep_split : ∀ x : Fin L, !inI x = true ↔
      (isSurvOf succ inI x = true ∨ isRetOf succ inI x = true) := fun x => by
    simp only [isSurvOf_eq_and, isRetOf_eq_and, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : jumpOf succ inI x = x <;> simp [h]
  have hdisj_sr : ∀ x : Fin L, ¬ (isSurvOf succ inI x = true ∧ isRetOf succ inI x = true) :=
    fun x h => by
      simp only [isSurvOf_eq_and, isRetOf_eq_and, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.2 h.2.2
  have hkeep_perm : ((survList succ inI) ++ retIdx).Perm keepIdx := by
    refine (List.perm_ext_iff_of_nodup ?_ ((List.nodup_finRange L).filter _)).mpr ?_
    · rw [List.nodup_append]
      exact ⟨survList_nodup succ inI, (List.nodup_finRange L).filter _, fun a ha b hb heq => by
        subst heq
        simp only [survList_eq_filter, retIdx, List.mem_filter, List.mem_finRange,
          true_and] at ha hb
        exact hdisj_sr a ⟨ha, hb⟩⟩
    · intro x
      simp only [survList_eq_filter, retIdx, List.mem_append, List.mem_filter, List.mem_finRange,
      true_and]
      exact (hkeep_split x).symm
  have hkeep_len : L' + nRet = keepIdx.length := by
    have := hkeep_perm.length_eq; simpa [L', nRet] using this
  have hspl_eq_indep : nSpl = ((List.finRange L).filter inI).length := by
    have hperm : (splIdx.map succ).Perm ((List.finRange L).filter inI) := by
      refine (List.perm_ext_iff_of_nodup (((List.nodup_finRange L).filter _).map succ.injective)
        ((List.nodup_finRange L).filter _)).mpr ?_
      intro u; simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨by rintro ⟨x, hx, rfl⟩; exact hx, fun hu => ⟨succ.symm u, by simpa using hu, by simp⟩⟩
    simpa [nSpl] using hperm.length_eq
  have htot_L : L' + nRet + nSpl = L := by
    rw [hkeep_len, hspl_eq_indep]
    have h := filter_not_split_length' (List.finRange L) inI
    rw [List.length_finRange] at h
    change ((List.finRange L).filter fun x => !inI x).length +
      ((List.finRange L).filter inI).length = L
    omega
  have hqL'_le : numBlocks B L' ≤ Q := numBlocks_mono hL'_le
  have hqSpl_le : numBlocks B nSpl ≤ Q := numBlocks_mono hnSpl_le
  have hqRet_le : numBlocks B nRet ≤ Q := numBlocks_mono hnRet_le
  have hqKeep_le : numBlocks B (L' + nRet) ≤ Q := numBlocks_mono (by omega)
  have hnb2L : numBlocks B (L + L) ≤ 2 * Q := by
    have hle : L + L ≤ (2 * Q) * B := by
      have := le_numBlocks_mul (B := B) (N := L) hB; nlinarith
    exact (numBlocks_mono hle).trans (le_of_eq (numBlocks_mul_left hB))
  have hnbW : ∀ k ≤ L, numBlocks B k < W := fun k hk => by
    have := numBlocks_le_self (B := B) (N := k) hB; omega
  -- Define lifted ranking functions
  let e := survEquiv succ inI
  let baseCid (x : Fin L) : ℕ :=
    if hx : isSurvOf succ inI x = true then cid' (e.symm ⟨x, hx⟩) else orig x
  let baseRank (x : Fin L) : ℕ :=
    if hx : isSurvOf succ inI x = true then rank' (e.symm ⟨x, hx⟩) else 0
  let baseClen (x : Fin L) : ℕ :=
    if hx : isSurvOf succ inI x = true then clen' (e.symm ⟨x, hx⟩) else wJumpOf succ w inI x
  let cid (x : Fin L) : ℕ := if inI x then baseCid (succ.symm x) else baseCid x
  let rank (x : Fin L) : ℕ :=
    if inI x then (baseRank (succ.symm x) + w (succ.symm x)) % baseClen (succ.symm x)
    else baseRank x
  let clen (x : Fin L) : ℕ := if inI x then baseClen (succ.symm x) else baseClen x
  have hcr : IsCycleRanking succ w orig cid rank clen :=
    liftCycleRanking hfpf hw_pos horig_inj hframe.hind hcr'
  have hcid_lt : ∀ x, cid x < W := fun x => by
    obtain ⟨z, hz⟩ := hcr.cid_mem x; rw [hz]; exact horigW z
  have hclen_lt : ∀ x, clen x < W := fun x => lt_of_le_of_lt (hcr.clen_le_univ x) hsumW
  have hrank_ltW : ∀ x, rank x < W := fun x => lt_trans (hcr.rank_lt x) (hclen_lt x)
  have hbase_lt : ∀ x, inI x = false → baseCid x < W ∧ baseRank x < W ∧ baseClen x < W :=
    fun x hx => by
      have h1 : cid x = baseCid x := by simp [cid, hx]
      have h2 : rank x = baseRank x := by simp [rank, hx]
      have h3 : clen x = baseClen x := by simp [clen, hx]
      exact ⟨h1 ▸ hcid_lt x, h2 ▸ hrank_ltW x, h3 ▸ hclen_lt x⟩
  have hw_ltW : ∀ x, w x < W := fun x => by
    have : w x ≤ Finset.univ.sum w :=
      Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    omega
  -- Slot addresses
  let slF (idx : ℕ) (hidx : idx ≤ 10) : Fin W := ⟨workBase.val + idx * Q, by
    have : idx * Q ≤ 39 * Q := Nat.mul_le_mul_right Q (by omega); omega⟩
  have hfn_sl : ∀ idx (hidx : idx ≤ 10), crSlot B ⟨L, hLW⟩ workBase idx = slF idx hidx :=
    fun idx hidx => Fin.ext (finOfNat_val (slF idx hidx).isLt)
  let splB : Fin W := ⟨sp.val + 2, by omega⟩
  let retB : Fin W := ⟨sp.val + 2 + numBlocks B nSpl, by omega⟩
  let n2oB : Fin W := ⟨sp.val + 2 + numBlocks B nSpl + numBlocks B nRet, by omega⟩
  have hfn_splB : finOfNat W (sp.val + 2) = splB := Fin.ext (finOfNat_val splB.isLt)
  have hfn_retB : finOfNat W (sp.val + 2 + numBlocks B nSpl) = retB :=
    Fin.ext (finOfNat_val retB.isLt)
  have hfn_n2oB : finOfNat W (sp.val + 2 + numBlocks B nSpl + numBlocks B nRet) = n2oB :=
    Fin.ext (finOfNat_val n2oB.isLt)
  -- Step 1: Read header
  obtain ⟨frames₁, hread₁⟩ := emReadFrameHdr_run (by omega : 1 ≤ M / B) sp prevSp ⟨L, hLW⟩
    ⟨L', by omega⟩ ⟨nSpl, by omega⟩ ⟨nRet, by omega⟩ hwf hframe.hdr0 hframe.hdr1
  let cfg₁ : EMConfig W (M / B) := ⟨frames₁, cfg.disk⟩
  have hwf₁ : cfg₁.WellFormed B := hread₁.wellFormed hwf
  -- Step 2: Map surv newId -> oldId into s0
  let n2oList := (List.finRange L').map fun i => mkElem W i.val (e i).val.val 0 0
  have hn2o_len : n2oList.length = L' := by simp [n2oList]
  have hcur_len : (cycleRankArray W L' cid' rank' clen').length = L' :=
    cycleRankArray_length _ _ _ _ _
  obtain ⟨cfg₂, hts₂, hds₂, hpres₂⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B)
      (crZipStep fun cr n2o => some (mkElem W n2o.f1.val cr.f1.val cr.f2.val cr.f3.val))
      (baseL := curBase) (baseR := n2oB) (outBase := slF 0 (by omega))
      (xs := cycleRankArray W L' cid' rank' clen') (ys := n2oList)
      (by rw [hcur_len, hn2o_len]; omega)
      (by rw [hcur_len, hn2o_len]; dsimp only [slF]
          have : numBlocks B (L' + L') ≤ 2 * Q := (numBlocks_mono (by omega)).trans hnb2L
          rcases hdisj_wc with h | h <;> [left; right] <;> omega)
      (by rw [hcur_len, hn2o_len]; dsimp only [slF, n2oB]
          have : numBlocks B (L' + L') ≤ 2 * Q := (numBlocks_mono (by omega)).trans hnb2L
          rcases hdisj_ws with h | h <;> [left; right] <;> omega)
      () cfg₁ hwf₁ hcur hframe.n2o
  have hwf₂ : cfg₂.WellFormed B := hts₂.wellFormed hwf₁
  have hsurvRes_eq : (runTwoStream (crZipStep fun cr n2o =>
        some (mkElem W n2o.f1.val cr.f1.val cr.f2.val cr.f3.val)) ()
        (cycleRankArray W L' cid' rank' clen') n2oList).2 =
      (survList succ inI).map fun x => mkElem W x.val (baseCid x) (baseRank x) (baseClen x) := by
    rw [runTwoStream_crZip _ _ _ (by rw [hcur_len, hn2o_len])]
    have hfm : ∀ l1 l2 : List (EMElem W),
        (List.zipWith (fun cr n2o =>
          some (mkElem W n2o.f1.val cr.f1.val cr.f2.val cr.f3.val)) l1 l2).filterMap id =
        List.zipWith (fun cr n2o => mkElem W n2o.f1.val cr.f1.val cr.f2.val cr.f3.val) l1 l2 := by
      intro l1; induction l1 with
      | nil => intro l2; cases l2 <;> simp
      | cons a as ih =>
          intro l2; cases l2 with
          | nil => simp
          | cons b bs =>
              simp only [List.zipWith_cons_cons, List.filterMap_cons, id_eq]
              exact congrArg (_ :: ·) (ih bs)
    rw [hfm]
    apply List.ext_getElem
    · simp [cycleRankArray_length, n2oList, L']
    · intro i hi1 hi2
      have hiL' : i < L' := by simp only [List.length_map] at hi2; exact hi2
      simp only [List.getElem_zipWith, cycleRankArray_eq_map, n2oList, List.getElem_map,
        List.getElem_finRange, Fin.cast_mk]
      let idx : Fin L' := ⟨i, hiL'⟩
      let x := (e idx).val
      have hx_surv : isSurvOf succ inI x = true := (e idx).2
      have hx_keep : inI x = false := by
        have := hx_surv; simp only [isSurvOf_eq_and, Bool.and_eq_true, Bool.not_eq_true'] at this
        exact this.1
      have hidx_eq : e.symm ⟨x, hx_surv⟩ = idx := by simp [x]
      have hblt := hbase_lt x hx_keep
      have hc1 : cid' idx = baseCid x := by simp [baseCid, hx_surv, hidx_eq]
      have hc2 : rank' idx = baseRank x := by simp [baseRank, hx_surv, hidx_eq]
      have hc3 : clen' idx = baseClen x := by simp [baseClen, hx_surv, hidx_eq]
      have hx_get : (survList succ inI)[i]'hiL' = x := (survEquiv_apply_val succ inI idx).symm
      rw [hx_get]
      change mkElem W (mkElem W idx.val x.val 0 0).f1.val
          (mkElem W idx.val (cid' idx) (rank' idx) (clen' idx)).f1.val
          (mkElem W idx.val (cid' idx) (rank' idx) (clen' idx)).f2.val
          (mkElem W idx.val (cid' idx) (rank' idx) (clen' idx)).f3.val =
        mkElem W x.val (baseCid x) (baseRank x) (baseClen x)
      simp only [hc1, hc2, hc3, mkElem_eq_mk,
        finOfNat_val (by omega : x.val < W),
        finOfNat_val hblt.1, finOfNat_val hblt.2.1, finOfNat_val hblt.2.2]
  rw [hsurvRes_eq] at hds₂ hpres₂
  set survRes := (survList succ inI).map fun x =>
    mkElem W x.val (baseCid x) (baseRank x) (baseClen x)
  have hsurvRes_len : survRes.length = L' := by simp [survRes, L']
  -- Step 3: Concatenate survRes and retired into s1
  let retList := retIdx.map fun x => mkElem W x.val (orig x) 0 (wJumpOf succ w inI x)
  have hret_eq : retList = retIdx.map fun x =>
      mkElem W x.val (baseCid x) (baseRank x) (baseClen x) := by
    apply List.map_congr_left; intro x hx
    simp only [retIdx, List.mem_filter, List.mem_finRange, true_and] at hx
    have hns : ¬ (isSurvOf succ inI x = true) := fun hs => hdisj_sr x ⟨hs, hx⟩
    simp [baseCid, baseRank, baseClen, hns]
  have hret_len : retList.length = nRet := by simp [retList, nRet]
  have hret₂ : DiskSlice cfg₂.disk B retB.val retList :=
    hframe.ret.frame_unchanged fun t ht =>
      hpres₂ _ (by
        rw [hsurvRes_len]
        have ht' : t < numBlocks B nRet := by simpa [nRet, retIdx] using ht
        have hqSpl' : numBlocks B ((List.finRange L).filter fun x => inI (succ x)).length =
            numBlocks B nSpl := rfl
        dsimp only [slF, retB]; rw [hqSpl']
        rcases hdisj_ws with h | h <;> [right; left] <;> omega)
  obtain ⟨cfg₃, hts₃, hds₃, hpres₃⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crConcatStep (W := W))
      (baseL := slF 0 (by omega)) (baseR := retB) (outBase := slF 1 (by omega))
      (xs := survRes) (ys := retList)
      (by rw [hsurvRes_len, hret_len]; omega)
      (Or.inr (by rw [hsurvRes_len]; dsimp only [slF]; omega))
      (by rw [hsurvRes_len, hret_len]; dsimp only [slF, retB]
          have : numBlocks B (L' + nRet) ≤ Q := hqKeep_le
          rcases hdisj_ws with h | h <;> [left; right] <;> omega)
      () cfg₂ hwf₂ hds₂ hret₂
  have hwf₃ : cfg₃.WellFormed B := hts₃.wellFormed hwf₂
  have hcat_keep : (runTwoStream (crConcatStep (W := W)) () survRes retList).2 =
      survRes ++ retList := runTwoStream_crConcat survRes retList
  rw [hcat_keep] at hds₃ hpres₃
  have hkeepRes_len : (survRes ++ retList).length = L' + nRet := by
    rw [List.length_append, hsurvRes_len, hret_len]
  -- Step 4: Sort keepRes by leF0 into s2
  obtain ⟨keepSorted, cfg₄, ioS1, hsort₄, hioS1, hkp_perm, hkp_pw, hds₄, hpres₄⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 1 (by omega)) (scratchBase := slF 9 (by omega)) (outBase := slF 2 (by omega))
      (xs := survRes ++ retList) (by rw [hkeepRes_len]; omega)
      (Or.inr (by rw [hkeepRes_len]; dsimp only [slF]; omega))
      (Or.inr (by rw [hkeepRes_len]; dsimp only [slF]; omega))
      (Or.inl (by rw [hkeepRes_len]; dsimp only [slF]; omega))
      hwf₃ hds₃
  have hwf₄ : cfg₄.WellFormed B := hsort₄.wellFormed hwf₃
  have hkp_eq : keepSorted = keepIdx.map fun x =>
      mkElem W x.val (baseCid x) (baseRank x) (baseClen x) := by
    refine sort_leF0_filter_eq (fun x => !inI x)
      (fun x => mkElem W x.val (baseCid x) (baseRank x) (baseClen x))
      (fun x _ => by simp [finOfNat_val (by omega : x.val < W)]) ?_ hkp_pw
    have h1 : survRes ++ retList = ((survList succ inI) ++ retIdx).map fun x =>
        mkElem W x.val (baseCid x) (baseRank x) (baseClen x) := by
      rw [hret_eq, List.map_append]
    rw [h1] at hkp_perm
    exact hkp_perm.trans (hkeep_perm.map _)
  rw [hkp_eq] at hds₄
  -- Step 5: Join keepSorted (s2) with spliced (splB) into s3
  let splList := splIdx.map fun x => mkElem W x.val (succ x).val (w x) 0
  have hspl_len : splList.length = nSpl := by simp [splList, nSpl]
  have hspl₄ : DiskSlice cfg₄.disk B splB.val splList :=
    hframe.spl.frame_unchanged fun t ht => by
      have ht' : t < numBlocks B nSpl := by simpa [nSpl, splIdx] using ht
      rw [hpres₄ _ (by rw [hkeepRes_len]; dsimp only [slF, splB]
                       rcases hdisj_ws with h | h <;> [right; left] <;> omega)
          (by rw [hkeepRes_len]; dsimp only [slF, splB]
              rcases hdisj_ws with h | h <;> [right; left] <;> omega),
        hpres₃ _ (by rw [hkeepRes_len]; dsimp only [slF, splB]
                     rcases hdisj_ws with h | h <;> [right; left] <;> omega),
        hpres₂ _ (by rw [hsurvRes_len]; dsimp only [slF, splB]
                     rcases hdisj_ws with h | h <;> [right; left] <;> omega)]
  set keepList := keepIdx.map fun x => mkElem W x.val (baseCid x) (baseRank x) (baseClen x)
  have hkeepList_len : keepList.length = L' + nRet := by simp [keepList, ← hkeep_len]
  obtain ⟨cfg₅, hts₅, hds₅, hpres₅⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B)
      (crJoinStep fun k s => mkElem W s.f1.val k.f1.val ((k.f2.val + s.f2.val) % k.f3.val) k.f3.val)
      (baseL := slF 2 (by omega)) (baseR := splB) (outBase := slF 3 (by omega))
      (xs := keepList) (ys := splList)
      (by rw [hkeepList_len, hspl_len]; omega)
      (Or.inr (by rw [hkeepList_len]; dsimp only [slF]; omega))
      (by rw [hkeepList_len, hspl_len, htot_L]; dsimp only [slF, splB]
          rcases hdisj_ws with h | h <;> [left; right] <;> omega)
      () cfg₄ hwf₄ hds₄ hspl₄
  have hwf₅ : cfg₅.WellFormed B := hts₅.wellFormed hwf₄
  have hsplRes_eq : (runTwoStream (crJoinStep fun k s =>
        mkElem W s.f1.val k.f1.val ((k.f2.val + s.f2.val) % k.f3.val) k.f3.val) ()
        keepList splList).2 =
      splIdx.map fun p => mkElem W (succ p).val (cid (succ p)) (rank (succ p)) (clen (succ p)) := by
    have hpw_k : keepList.Pairwise fun a b => a.f0.val < b.f0.val := by
      rw [List.pairwise_map]
      exact ((List.pairwise_lt_finRange L).filter _).imp fun {a b} hab => by
        simp [finOfNat_val (by omega : a.val < W), finOfNat_val (by omega : b.val < W), hab]
    have hpw_s : splList.Pairwise fun a b => a.f0.val < b.f0.val := by
      rw [List.pairwise_map]
      exact ((List.pairwise_lt_finRange L).filter _).imp fun {a b} hab => by
        simp [finOfNat_val (by omega : a.val < W), finOfNat_val (by omega : b.val < W), hab]
    have hsub_ks : ∀ y ∈ splList, ∃ x ∈ keepList, x.f0.val = y.f0.val := by
      intro y hy
      simp only [splList, splIdx, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hy
      obtain ⟨p, hp, rfl⟩ := hy
      have hp_keep : inI p = false := by
        by_contra hne
        have hpI := Bool.eq_true_of_not_eq_false hne
        have := hframe.hind p hpI; rw [hp] at this; cases this
      refine ⟨mkElem W p.val (baseCid p) (baseRank p) (baseClen p), ?_, rfl⟩
      simp only [keepList, keepIdx, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨p, by simp [hp_keep], rfl⟩
    rw [runTwoStream_crJoin _ hpw_k hpw_s hsub_ks, List.filterMap_map]
    have hgen : ∀ l : List (Fin L), (∀ p ∈ l, inI (succ p) = true) →
        (l.filterMap fun p =>
          (keepList.find? fun x =>
            decide (x.f0.val = (mkElem W p.val (succ p).val (w p) 0).f0.val)).map fun x =>
            mkElem W (mkElem W p.val (succ p).val (w p) 0).f1.val x.f1.val
              ((x.f2.val + (mkElem W p.val (succ p).val (w p) 0).f2.val) % x.f3.val) x.f3.val) =
        l.map fun p => mkElem W (succ p).val (cid (succ p)) (rank (succ p)) (clen (succ p)) := by
      intro l hl; induction l with
      | nil => simp
      | cons p tl ih =>
          have hp : inI (succ p) = true := hl p List.mem_cons_self
          have hp_keep : inI p = false := by
            by_contra hne; have := hframe.hind p (Bool.eq_true_of_not_eq_false hne)
            rw [hp] at this; cases this
          have hfind : keepList.find? (fun x =>
              decide (x.f0.val = (mkElem W p.val (succ p).val (w p) 0).f0.val)) =
              some (mkElem W p.val (baseCid p) (baseRank p) (baseClen p)) := by
            have hmem : mkElem W p.val (baseCid p) (baseRank p) (baseClen p) ∈ keepList := by
              simp only [keepList, keepIdx, List.mem_map, List.mem_filter, List.mem_finRange,
                true_and]
              exact ⟨p, by simp [hp_keep], rfl⟩
            have hpred : decide ((mkElem W p.val (baseCid p) (baseRank p) (baseClen p)).f0.val =
                (mkElem W p.val (succ p).val (w p) 0).f0.val) = true := by simp
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp
              ((List.find?_isSome (xs := keepList)
                (p := fun x : EMElem W =>
                  decide (x.f0.val = (mkElem W p.val (succ p).val (w p) 0).f0.val))).mpr
                ⟨_, hmem, hpred⟩)
            have hz_mem := List.mem_of_find?_eq_some hz
            have hz_p := List.find?_some hz
            simp only [keepList, keepIdx, List.mem_map, List.mem_filter, List.mem_finRange,
              true_and] at hz_mem
            obtain ⟨q, _, rfl⟩ := hz_mem
            simp only [decide_eq_true_eq, mkElem_eq_mk,
              finOfNat_val (by omega : q.val < W),
              finOfNat_val (by omega : p.val < W)] at hz_p
            have : q = p := Fin.ext hz_p
            subst this; exact hz
          have hblt := hbase_lt p hp_keep
          simp only [List.filterMap_cons, hfind, Option.map_some, List.map_cons,
            ih (fun q hq => hl q (List.mem_cons_of_mem p hq))]
          congr 1
          simp only [cid, rank, clen, hp, ↓reduceIte, Equiv.symm_apply_apply, mkElem_eq_mk,
            finOfNat_val (by omega : (succ p).val < W), finOfNat_val (hw_ltW p),
            finOfNat_val hblt.1, finOfNat_val hblt.2.1, finOfNat_val hblt.2.2]
    exact hgen splIdx fun p hp => by
      simp only [splIdx, List.mem_filter, List.mem_finRange, true_and] at hp; exact hp
  rw [hsplRes_eq] at hds₅ hpres₅
  set splRes := splIdx.map fun p =>
    mkElem W (succ p).val (cid (succ p)) (rank (succ p)) (clen (succ p))
  have hsplRes_len : splRes.length = nSpl := by simp [splRes, nSpl]
  -- Step 6: Concatenate keepList (s2) and splRes (s3) into s4
  have hkeep₅ : DiskSlice cfg₅.disk B (slF 2 (by omega)).val keepList :=
    hds₄.frame_unchanged fun t ht =>
      hpres₅ _ (Or.inl (by rw [hkeepList_len] at ht; dsimp only [slF]; omega))
  obtain ⟨cfg₆, hts₆, hds₆, hpres₆⟩ :=
    emTwoStream_run hB (by omega : 4 ≤ M / B) (crConcatStep (W := W))
      (baseL := slF 2 (by omega)) (baseR := slF 3 (by omega)) (outBase := slF 4 (by omega))
      (xs := keepList) (ys := splRes)
      (by rw [hkeepList_len, hsplRes_len]; omega)
      (Or.inr (by rw [hkeepList_len]; dsimp only [slF]; omega))
      (Or.inr (by rw [hsplRes_len]; dsimp only [slF]; omega))
      () cfg₅ hwf₅ hkeep₅ hds₅
  have hwf₆ : cfg₆.WellFormed B := hts₆.wellFormed hwf₅
  have hcat_all : (runTwoStream (crConcatStep (W := W)) () keepList splRes).2 =
      keepList ++ splRes := runTwoStream_crConcat keepList splRes
  rw [hcat_all] at hds₆ hpres₆
  have hall_len : (keepList ++ splRes).length = L := by
    rw [List.length_append, hkeepList_len, hsplRes_len, htot_L]
  -- Step 7: Sort allRes (s4) by leF0 into curBase
  obtain ⟨finalSorted, cfg₇, ioS2, hsort₇, hioS2, hfin_perm, hfin_pw, hds₇, hpres₇⟩ :=
    emSort_run hB (by omega : 6 ≤ M / B) (leF0 (W := W)) leF0_trans leF0_total
      (inBase := slF 4 (by omega)) (scratchBase := slF 9 (by omega)) (outBase := curBase)
      (xs := keepList ++ splRes) (by rw [hall_len]; exact hLW)
      (by rw [hall_len]; dsimp only [slF]; rcases hdisj_wc with h | h <;> [right; left] <;> omega)
      (Or.inr (by rw [hall_len]; dsimp only [slF]; omega))
      (by rw [hall_len]; dsimp only [slF]; rcases hdisj_wc with h | h <;> [right; left] <;> omega)
      hwf₆ hds₆
  have hfin_eq : finalSorted = cycleRankArray W L cid rank clen := by
    have h1 : keepList = keepIdx.map fun x => mkElem W x.val (cid x) (rank x) (clen x) := by
      apply List.map_congr_left; intro x hx
      simp only [keepIdx, List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true'] at hx
      simp [cid, rank, clen, hx]
    have h2 : splRes = (splIdx.map succ).map fun u => mkElem W u.val (cid u) (rank u) (clen u) := by
      rw [List.map_map]; rfl
    have hall_perm : (keepList ++ splRes).Perm (cycleRankArray W L cid rank clen) := by
      rw [h1, h2, ← List.map_append]
      apply List.Perm.map
      refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange L)).mpr ?_
      · rw [List.nodup_append]
        refine ⟨(List.nodup_finRange L).filter _,
          ((List.nodup_finRange L).filter _).map succ.injective,
          fun a ha b hb heq => by
            subst heq
            simp only [keepIdx, splIdx, List.mem_filter, List.mem_finRange, true_and,
              Bool.not_eq_true', List.mem_map] at ha hb
            obtain ⟨p, hp, rfl⟩ := hb; rw [ha] at hp; cases hp⟩
      · intro u; simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, Bool.not_eq_true', keepIdx, splIdx, iff_true]
        cases hu : inI u
        · exact Or.inl rfl
        · exact Or.inr ⟨succ.symm u, by simpa using hu, by simp⟩
    simpa [cycleRankArray_eq_map] using sort_leF0_finRange_eq (Equiv.refl (Fin L))
      (fun x => mkElem W x.val (cid x) (rank x) (clen x))
      (fun x => by simp [finOfNat_val (by omega : x.val < W)])
      (hfin_perm.trans hall_perm) hfin_pw
  rw [hfin_eq] at hds₇
  -- Assemble total execution & I/O bound
  have hio_tot : 2 + ((numBlocks B L' + numBlocks B L' + numBlocks B L') +
      ((numBlocks B L' + numBlocks B nRet + numBlocks B (L' + nRet)) +
        (ioS1 + ((numBlocks B (L' + nRet) + numBlocks B nSpl + numBlocks B nSpl) +
          ((numBlocks B (L' + nRet) + numBlocks B nSpl + numBlocks B L) + ioS2))))) ≤
      30 * sortIO M B L := by
    have h1 : 1 ≤ sortIO M B L := one_le_sortIO M B L
    have hs1 : ioS1 ≤ 6 * sortIO M B L := by
      have : sortIO M B (L' + nRet) ≤ sortIO M B L := sortIO_mono (by omega)
      rw [hkeepRes_len] at hioS1; omega
    have hs2 : ioS2 ≤ 6 * sortIO M B L := by rw [hall_len] at hioS2; exact hioS2
    omega
  refine ⟨cid, rank, clen, cfg₇, _, hcr, ?_, hio_tot, hds₇, fun a ha1 ha2 => ?_⟩
  · dsimp only [emUnwindStep]
    let st₀ := ((sp, curBase, workBase),
      (prevSp, (⟨L, hLW⟩ : Fin W), (⟨L', by omega⟩ : Fin W),
        (⟨nSpl, by omega⟩ : Fin W), (⟨nRet, by omega⟩ : Fin W)))
    have hfn_qL' : finOfNat W (numBlocks B L') = ⟨numBlocks B L', hnbW L' hL'_le⟩ :=
      Fin.ext (finOfNat_val (hnbW L' hL'_le))
    have hfn_qRet : finOfNat W (numBlocks B nRet) = ⟨numBlocks B nRet, hnbW nRet hnRet_le⟩ :=
      Fin.ext (finOfNat_val (hnbW nRet hnRet_le))
    have hfn_qKeep : finOfNat W (numBlocks B (L' + nRet)) =
        ⟨numBlocks B (L' + nRet), hnbW (L' + nRet) (by omega)⟩ :=
      Fin.ext (finOfNat_val (hnbW (L' + nRet) (by omega)))
    have hfn_qSpl : finOfNat W (numBlocks B nSpl) = ⟨numBlocks B nSpl, hnbW nSpl hnSpl_le⟩ :=
      Fin.ext (finOfNat_val (hnbW nSpl hnSpl_le))
    have hfn_qL : finOfNat W (numBlocks B L) = ⟨numBlocks B L, hnbW L le_rfl⟩ :=
      Fin.ext (finOfNat_val (hnbW L le_rfl))
    have hread₁' : (EMProg.pure (fun inp : Fin W × Fin W × Fin W => (inp, inp.1)) |>.comp
        ((emReadFrameHdr (W := W) (M := M) (B := B) (by omega)).first (Fin W × Fin W × Fin W))).Run
        (sp, curBase, workBase) cfg st₀ cfg₁ 2 := by
      rw [← Nat.zero_add 2]
      exact EMProg.run_comp hwf (EMProg.run_pure _ _ cfg) (EMProg.run_first _ hread₁)
    have hts₂' : (emTwoStream (by omega : 4 ≤ M / B) (crZipStep fun cr n2o =>
        some (mkElem W n2o.f1.val cr.f1.val cr.f2.val cr.f3.val))).Run
        (curBase, ⟨numBlocks B L', hnbW L' hL'_le⟩, n2oB, ⟨numBlocks B L', hnbW L' hL'_le⟩,
          slF 0 (by omega), ()) cfg₁
        ((), ⟨L', by omega⟩) cfg₂ (numBlocks B L' + numBlocks B L' + numBlocks B L') := by
      simpa only [hcur_len, hn2o_len, hsurvRes_eq, hsurvRes_len] using hts₂
    have hts₃' : (emTwoStream (by omega : 4 ≤ M / B) (crConcatStep (W := W))).Run
        (slF 0 (by omega), ⟨numBlocks B L', hnbW L' hL'_le⟩, retB,
          ⟨numBlocks B nRet, hnbW nRet hnRet_le⟩, slF 1 (by omega), ()) cfg₂
        ((), ⟨L' + nRet, by omega⟩) cfg₃
        (numBlocks B L' + numBlocks B nRet + numBlocks B (L' + nRet)) := by
      simpa only [hsurvRes_len, hret_len, hcat_keep, hkeepRes_len] using hts₃
    have hsort₄' : (emSort (W := W) (M := M) (B := B) (leF0 (W := W))).Run
        (slF 1 (by omega), ⟨numBlocks B (L' + nRet), hnbW (L' + nRet) (by omega)⟩,
          slF 9 (by omega), slF 2 (by omega)) cfg₃ () cfg₄ ioS1 := by
      simpa only [hkeepRes_len] using hsort₄
    have hts₅' : (emTwoStream (by omega : 4 ≤ M / B) (crJoinStep fun k s =>
        mkElem W s.f1.val k.f1.val ((k.f2.val + s.f2.val) % k.f3.val) k.f3.val)).Run
        (slF 2 (by omega), ⟨numBlocks B (L' + nRet), hnbW (L' + nRet) (by omega)⟩, splB,
          ⟨numBlocks B nSpl, hnbW nSpl hnSpl_le⟩, slF 3 (by omega), ()) cfg₄
        ((), ⟨nSpl, by omega⟩) cfg₅
        (numBlocks B (L' + nRet) + numBlocks B nSpl + numBlocks B nSpl) := by
      simpa only [hkeepList_len, hspl_len, hsplRes_eq, hsplRes_len] using hts₅
    have hts₆' : (emTwoStream (by omega : 4 ≤ M / B) (crConcatStep (W := W))).Run
        (slF 2 (by omega), ⟨numBlocks B (L' + nRet), hnbW (L' + nRet) (by omega)⟩,
          slF 3 (by omega), ⟨numBlocks B nSpl, hnbW nSpl hnSpl_le⟩, slF 4 (by omega), ()) cfg₅
        ((), ⟨L, hLW⟩) cfg₆ (numBlocks B (L' + nRet) + numBlocks B nSpl + numBlocks B L) := by
      simpa only [hkeepList_len, hsplRes_len, hcat_all, hall_len] using hts₆
    have hsort₇' : (emSort (W := W) (M := M) (B := B) (leF0 (W := W))).Run
        (slF 4 (by omega), ⟨numBlocks B L, hnbW L le_rfl⟩, slF 9 (by omega), curBase)
        cfg₆ () cfg₇ ioS2 := by
      simpa only [hall_len] using hsort₇
    refine EMProg.run_comp hwf hread₁' ?_
    refine EMProg.run_comp (c := st₀) (cfg₁ := cfg₂) hwf₁ ?_ ?_
    · rw [← Nat.zero_add (numBlocks B L' + numBlocks B L' + numBlocks B L')]
      refine EMProg.run_comp hwf₁ (EMProg.run_pure _ _ cfg₁) ?_
      dsimp only [st₀]; rw [hfn_n2oB, hfn_qL', hfn_sl 0 (by omega),
        ← Nat.add_zero (numBlocks B L' + numBlocks B L' + numBlocks B L')]
      exact EMProg.run_comp hwf₁ (EMProg.run_first _ hts₂') (EMProg.run_pure _ _ cfg₂)
    · refine EMProg.run_comp (c := st₀) (cfg₁ := cfg₃) hwf₂ ?_ ?_
      · rw [← Nat.zero_add (numBlocks B L' + numBlocks B nRet + numBlocks B (L' + nRet))]
        refine EMProg.run_comp hwf₂ (EMProg.run_pure _ _ cfg₂) ?_
        dsimp only [st₀]
        rw [hfn_retB, hfn_sl 0 (by omega), hfn_sl 1 (by omega), hfn_qL', hfn_qRet,
          ← Nat.add_zero (numBlocks B L' + numBlocks B nRet + numBlocks B (L' + nRet))]
        exact EMProg.run_comp hwf₂ (EMProg.run_first _ hts₃') (EMProg.run_pure _ _ cfg₃)
      · refine EMProg.run_comp (c := st₀) (cfg₁ := cfg₄) hwf₃ ?_ ?_
        · rw [← Nat.zero_add ioS1]
          refine EMProg.run_comp hwf₃ (EMProg.run_pure _ _ cfg₃) ?_
          dsimp only [st₀]
          rw [hfn_sl 1 (by omega), hfn_sl 9 (by omega), hfn_sl 2 (by omega), hfn_qKeep,
            ← Nat.add_zero ioS1]
          exact EMProg.run_comp hwf₃ (EMProg.run_first _ hsort₄') (EMProg.run_pure _ _ cfg₄)
        · refine EMProg.run_comp (c := st₀) (cfg₁ := cfg₅) hwf₄ ?_ ?_
          · rw [← Nat.zero_add (numBlocks B (L' + nRet) + numBlocks B nSpl + numBlocks B nSpl)]
            refine EMProg.run_comp hwf₄ (EMProg.run_pure _ _ cfg₄) ?_
            dsimp only [st₀]
            rw [hfn_splB, hfn_sl 2 (by omega), hfn_sl 3 (by omega), hfn_qKeep, hfn_qSpl,
              ← Nat.add_zero (numBlocks B (L' + nRet) + numBlocks B nSpl + numBlocks B nSpl)]
            exact EMProg.run_comp hwf₄ (EMProg.run_first _ hts₅') (EMProg.run_pure _ _ cfg₅)
          · refine EMProg.run_comp (c := st₀) (cfg₁ := cfg₆) hwf₅ ?_ ?_
            · rw [← Nat.zero_add (numBlocks B (L' + nRet) + numBlocks B nSpl + numBlocks B L)]
              refine EMProg.run_comp hwf₅ (EMProg.run_pure _ _ cfg₅) ?_
              dsimp only [st₀]
              rw [hfn_sl 2 (by omega), hfn_sl 3 (by omega), hfn_sl 4 (by omega), hfn_qKeep,
                hfn_qSpl,
                ← Nat.add_zero (numBlocks B (L' + nRet) + numBlocks B nSpl + numBlocks B L)]
              exact EMProg.run_comp hwf₅ (EMProg.run_first _ hts₆') (EMProg.run_pure _ _ cfg₆)
            · rw [← Nat.zero_add ioS2]
              refine EMProg.run_comp hwf₆ (EMProg.run_pure _ _ cfg₆) ?_
              dsimp only [st₀]
              rw [hfn_sl 4 (by omega), hfn_sl 9 (by omega), hfn_qL, ← Nat.add_zero ioS2]
              exact EMProg.run_comp hwf₆ (EMProg.run_first _ hsort₇') (EMProg.run_pure _ _ cfg₇)
  · have ha_sl : ∀ idx (hidx : idx ≤ 10) (m : ℕ), m ≤ L →
        a < (slF idx hidx).val ∨ (slF idx hidx).val + numBlocks B m ≤ a := fun idx hidx m hm => by
      have hmQ : numBlocks B m ≤ Q := numBlocks_mono hm
      have hmul : idx * Q + Q ≤ 39 * Q := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right Q (by omega)
      dsimp only [slF]; rcases ha2 with h | h <;> [left; right] <;> omega
    rw [hpres₇ a (by rw [hall_len]; exact ha1)
        (by rw [hall_len]; exact ha_sl 9 (by omega) L le_rfl),
      hpres₆ a (by rw [hall_len]; exact ha_sl 4 (by omega) L le_rfl),
      hpres₅ a (by rw [hsplRes_len]; exact ha_sl 3 (by omega) nSpl hnSpl_le),
      hpres₄ a (by rw [hkeepRes_len]; exact ha_sl 2 (by omega) (L' + nRet) (by omega))
        (by rw [hkeepRes_len]; exact ha_sl 9 (by omega) (L' + nRet) (by omega)),
      hpres₃ a (by rw [hkeepRes_len]; exact ha_sl 1 (by omega) (L' + nRet) (by omega)),
      hpres₂ a (by rw [hsurvRes_len]; exact ha_sl 0 (by omega) L' hL'_le)]

end Papers.arxiv_2210_13057
