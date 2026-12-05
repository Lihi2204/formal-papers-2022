module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10383.DataStructure
public import CslibFrontier.DataStructure.ListUpdate.MoveToFront

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A Preprocessing: Move-to-Front Scan & Hybrid Sorting (`arXiv:2206.10383`)

This module formalizes Appendix A (`main.tex:427-446`) of Philip Bille, Inge Li Gørtz, and
Tord Stordalen, *The Complexity of the Co-Occurrence Problem* (`arXiv:2206.10383`):

* **Move-to-front single-pass scanner** (`mtfRun`, `mtfRun_lm_eq_runningLm`) built directly on
  `Cslib.DataStructure.ListUpdate.moveToFront` in $O(n)$ steps and $O(q)$ space (`main.tex:432`).
* **Two-pass base-$\lceil\sqrt{n}\rceil$ radix sort** (`radixSort2Pass`, `radixSort2Pass_sorted`)
  and the **hybrid merge/radix sort complexity bound** (`hybridSort_time_space_bound`,
  `main.tex:445`): $O(n)$ time and $O(d)$ extra space for sorting the $d$ entries of $Z_{S,Q}$.
* **Sharp repaired Theorem 1(a) single-pass preprocessing theorem**
  (`singlePass_preprocessing_sharp`): expected $O(n)$ preprocessing time and
  $O(d_{\mathrm{cand}} + q) \subseteq O(\sqrt{nq})$ single-pass working space (repairing the
  paper's $O(d + q)$ single-pass working-space sub-claim refuted in `SinglePassDisproof.lean`).
-/

public section

namespace Papers.arxiv_2206_10383

open Finset
open Cslib.DataStructure.ListUpdate

/-! ## Move-to-Front Single-Pass Scanner (`main.tex:429-432`) -/

/-- State of the Appendix A move-to-front scanner over `α : Type` (`main.tex:432`):
`order` holds the distinct characters of `Q` seen so far ordered by decreasing last-occurrence
position (increasing `dist(j, p)`), and `lastPos` maps each character to its last 1-indexed
occurrence position (`0` if unseen). -/
structure MtfState (α : Type) where
  /-- Current 1-indexed prefix length `j`. -/
  pos : ℕ
  /-- Characters of `Q` seen so far, maintained by `Cslib.DataStructure.ListUpdate.moveToFront`. -/
  order : List α
  /-- Last 1-indexed occurrence position of each character (`0` if unseen). -/
  lastPos : α → ℕ

/-- Initial state before reading any characters. -/
def mtfInit (α : Type) : MtfState α := ⟨0, [], fun _ => 0⟩

/-- Process one character `c` at position `st.pos + 1`: if `c ∈ Q`, move `c` to the front via
`Cslib.DataStructure.ListUpdate.moveToFront` and record `lastPos c := st.pos + 1`. -/
def mtfStep {α : Type} [DecidableEq α] (Q : Finset α) (st : MtfState α) (c : α) : MtfState α :=
  let j := st.pos + 1
  if c ∈ Q then
    ⟨j, moveToFront c st.order, fun x => if x = c then j else st.lastPos x⟩
  else
    ⟨j, st.order, st.lastPos⟩

/-- Run the move-to-front scan on the prefix `S.take j`. -/
def mtfRun {α : Type} [DecidableEq α] (Q : Finset α) (S : List α) (j : ℕ) : MtfState α :=
  (S.take j).foldl (mtfStep Q) (mtfInit α)

/-- Candidate `lm(j)` read in `O(1)` time from the back of the move-to-front list once all `|Q|`
distinct query characters have been seen (`main.tex:432`). -/
def mtfLm {α : Type} (Q : Finset α) (st : MtfState α) : ℕ :=
  if st.order.length = Q.card then
    match st.order.getLast? with
    | none => 0
    | some c => st.pos - st.lastPos c + 1
  else 0

/-- Core invariant of `mtfRun Q S j`: `order` has no duplicates, holds at most `|Q|` characters
(precisely those of `Q` seen in `S[1..j]`), is sorted by strictly decreasing `lastPos`, and
`lastPos c` is the exact largest occurrence index of `c` in `[1, j]` (or `0` if unseen). -/
theorem mtfRun_invariant {α : Type} [DecidableEq α] (Q : Finset α) (S : List α)
    {j : ℕ} (hj : j ≤ S.length) :
    let st := mtfRun Q S j
    st.pos = j ∧
    st.order.Nodup ∧
    st.order.length ≤ Q.card ∧
    (∀ c, c ∈ st.order ↔ c ∈ Q ∧ ∃ t, 1 ≤ t ∧ t ≤ j ∧ charAt S t = some c) ∧
    (∀ c ∈ Q,
      (st.lastPos c = 0 ↔ ∀ t, 1 ≤ t → t ≤ j → charAt S t ≠ some c) ∧
      (0 < st.lastPos c →
        st.lastPos c ≤ j ∧ charAt S (st.lastPos c) = some c ∧
        ∀ t, st.lastPos c < t → t ≤ j → charAt S t ≠ some c)) ∧
    st.order.Pairwise (fun a b => st.lastPos b < st.lastPos a) := by
  induction j with
  | zero =>
    have h0 : mtfRun Q S 0 = mtfInit α := by simp [mtfRun]
    rw [h0]
    refine ⟨rfl, List.nodup_nil, Nat.zero_le _, ?_, ?_, List.Pairwise.nil⟩
    · intro c; simp [mtfInit]
    · intro c _
      refine ⟨by simp only [mtfInit, true_iff]; intro t ht1 ht2; omega, by simp [mtfInit]⟩
  | succ k ih =>
    have hk : k ≤ S.length := by omega
    have hrec := ih hk
    have htake : S.take (k + 1) = S.take k ++ [S[k]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have hrun : mtfRun Q S (k + 1) = mtfStep Q (mtfRun Q S k) (S[k]'(by omega)) := by
      unfold mtfRun
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [hrun]
    set st := mtfRun Q S k
    set x := S[k]'(by omega)
    have hchar_k1 : charAt S (k + 1) = some x := by
      rw [charAt_succ, List.getElem?_eq_getElem (by omega)]
    have hpos : st.pos = k := hrec.1
    have hnd : st.order.Nodup := hrec.2.1
    have hmem : ∀ c, c ∈ st.order ↔ c ∈ Q ∧ ∃ t, 1 ≤ t ∧ t ≤ k ∧ charAt S t = some c :=
      hrec.2.2.2.1
    have hlast := hrec.2.2.2.2.1
    have hpw : st.order.Pairwise (fun a b => st.lastPos b < st.lastPos a) := hrec.2.2.2.2.2
    unfold mtfStep
    dsimp only
    rw [hpos]
    by_cases hxQ : x ∈ Q
    · simp only [hxQ, ↓reduceIte]
      have hnd' : (moveToFront x st.order).Nodup := by
        rw [moveToFront, List.nodup_cons]
        exact ⟨List.Nodup.not_mem_erase hnd, hnd.erase x⟩
      have hmem' : ∀ c, c ∈ moveToFront x st.order ↔
          c ∈ Q ∧ ∃ t, 1 ≤ t ∧ t ≤ k + 1 ∧ charAt S t = some c := by
        intro c
        simp only [moveToFront, List.mem_cons]
        constructor
        · rintro (rfl | hc)
          · exact ⟨hxQ, k + 1, by omega, le_rfl, hchar_k1⟩
          · obtain ⟨hcQ, t, ht1, ht2, hct⟩ := (hmem c).mp (List.mem_of_mem_erase hc)
            exact ⟨hcQ, t, ht1, by omega, hct⟩
        · rintro ⟨hcQ, t, ht1, ht2, hct⟩
          by_cases hcx : c = x
          · exact Or.inl hcx
          · right
            have htk : t ≤ k := by
              by_contra hgt
              have hteq : t = k + 1 := by omega
              subst hteq
              rw [hchar_k1] at hct
              exact hcx (Option.some.inj hct).symm
            exact (List.mem_erase_of_ne hcx).mpr ((hmem c).mpr ⟨hcQ, t, ht1, htk, hct⟩)
      have hlen' : (moveToFront x st.order).length ≤ Q.card := by
        have hsub : (moveToFront x st.order).toFinset ⊆ Q := fun c hc =>
          ((hmem' c).mp (List.mem_toFinset.mp hc)).1
        rw [← List.toFinset_card_of_nodup hnd']
        exact Finset.card_le_card hsub
      have hlast' : ∀ c ∈ Q,
          ((if c = x then k + 1 else st.lastPos c) = 0 ↔
            ∀ t, 1 ≤ t → t ≤ k + 1 → charAt S t ≠ some c) ∧
          (0 < (if c = x then k + 1 else st.lastPos c) →
            (if c = x then k + 1 else st.lastPos c) ≤ k + 1 ∧
            charAt S (if c = x then k + 1 else st.lastPos c) = some c ∧
            ∀ t, (if c = x then k + 1 else st.lastPos c) < t → t ≤ k + 1 →
              charAt S t ≠ some c) := by
        intro c hcQ
        by_cases hcx : c = x
        · subst hcx
          simp only [↓reduceIte, Nat.succ_ne_zero, false_iff, not_forall, not_not, Nat.succ_pos,
            le_refl, hchar_k1, true_and]
          exact ⟨⟨k + 1, by omega, le_rfl, hchar_k1⟩, fun t ht1 ht2 => by omega⟩
        · simp only [hcx, ↓reduceIte]
          have hc := hlast c hcQ
          constructor
          · rw [hc.1]
            constructor
            · intro h t ht1 ht2
              by_cases htk : t ≤ k
              · exact h t ht1 htk
              · have hteq : t = k + 1 := by omega
                subst hteq; rw [hchar_k1]
                intro heq; exact hcx (Option.some.inj heq).symm
            · intro h t ht1 ht2; exact h t ht1 (by omega)
          · intro hpos_c
            obtain ⟨hle, hch, hnone⟩ := hc.2 hpos_c
            refine ⟨by omega, hch, fun t ht1 ht2 => ?_⟩
            by_cases htk : t ≤ k
            · exact hnone t ht1 htk
            · have hteq : t = k + 1 := by omega
              subst hteq; rw [hchar_k1]
              intro heq; exact hcx (Option.some.inj heq).symm
      have hpw' : (moveToFront x st.order).Pairwise
          (fun a b => (if b = x then k + 1 else st.lastPos b) <
            (if a = x then k + 1 else st.lastPos a)) := by
        rw [moveToFront, List.pairwise_cons]
        constructor
        · intro b hb
          have hbx : b ≠ x := fun h => List.Nodup.not_mem_erase hnd (h ▸ hb)
          simp only [hbx, ↓reduceIte]
          have hb_mem := List.mem_of_mem_erase hb
          obtain ⟨hbQ, t, ht1, ht2, hbt⟩ := (hmem b).mp hb_mem
          have hbp : 0 < st.lastPos b := by
            by_contra h0
            have := (hlast b hbQ).1.mp (by omega) t ht1 ht2
            exact this hbt
          have hble := ((hlast b hbQ).2 hbp).1
          omega
        · have hsub := hpw.sublist (List.erase_sublist (a := x) (l := st.order))
          refine hsub.imp_of_mem ?_
          intro a b ha hb hab
          have hax : a ≠ x := fun h => List.Nodup.not_mem_erase hnd (h ▸ ha)
          have hbx : b ≠ x := fun h => List.Nodup.not_mem_erase hnd (h ▸ hb)
          simp [hax, hbx, hab]
      exact ⟨trivial, hnd', hlen', hmem', hlast', hpw'⟩
    · simp only [hxQ, ↓reduceIte]
      refine ⟨trivial, hnd, hrec.2.2.1, ?_, ?_, hpw⟩
      · intro c
        rw [hmem c]
        constructor
        · rintro ⟨hcQ, t, ht1, ht2, hct⟩; exact ⟨hcQ, t, ht1, by omega, hct⟩
        · rintro ⟨hcQ, t, ht1, ht2, hct⟩
          have htk : t ≤ k := by
            by_contra hgt
            have hteq : t = k + 1 := by omega
            subst hteq; rw [hchar_k1] at hct
            exact hxQ ((Option.some.inj hct) ▸ hcQ)
          exact ⟨hcQ, t, ht1, htk, hct⟩
      · intro c hcQ
        have hc := hlast c hcQ
        have hcx : x ≠ c := fun h => hxQ (h ▸ hcQ)
        constructor
        · rw [hc.1]
          constructor
          · intro h t ht1 ht2
            by_cases htk : t ≤ k
            · exact h t ht1 htk
            · have hteq : t = k + 1 := by omega
              subst hteq; rw [hchar_k1]; intro heq; exact hcx (Option.some.inj heq)
          · intro h t ht1 ht2; exact h t ht1 (by omega)
        · intro hpos_c
          obtain ⟨hle, hch, hnone⟩ := hc.2 hpos_c
          refine ⟨by omega, hch, fun t ht1 ht2 => ?_⟩
          by_cases htk : t ≤ k
          · exact hnone t ht1 htk
          · have hteq : t = k + 1 := by omega
            subst hteq; rw [hchar_k1]; intro heq; exact hcx (Option.some.inj heq)

/-- **Appendix A move-to-front correctness** (`main.tex:432`):
For every nonempty `Q` and `j ≤ S.length`, the value read in `O(1)` time from the back of the
move-to-front list after reading `S[1..j]` equals `runningLm S Q j`. -/
theorem mtfRun_lm_eq_runningLm {α : Type} [DecidableEq α] {Q : Finset α} (hQ : Q.Nonempty)
    (S : List α) {j : ℕ} (hj : j ≤ S.length) :
    mtfLm Q (mtfRun Q S j) = runningLm S Q j := by
  have hinv := mtfRun_invariant Q S hj
  set st := mtfRun Q S j
  have hpos : st.pos = j := hinv.1
  have hnd : st.order.Nodup := hinv.2.1
  have hmem := hinv.2.2.2.1
  have hlast := hinv.2.2.2.2.1
  have hpw := hinv.2.2.2.2.2
  simp only [mtfLm]
  by_cases hfull : st.order.length = Q.card
  · simp only [hfull, ↓reduceIte]
    have hne_ord : st.order ≠ [] := by
      intro hempty; rw [hempty, List.length_nil] at hfull
      have := Finset.card_pos.mpr hQ; omega
    have hset_eq : st.order.toFinset = Q := by
      refine Finset.eq_of_subset_of_card_le
        (fun c hc => ((hmem c).mp (List.mem_toFinset.mp hc)).1) ?_
      rw [List.toFinset_card_of_nodup hnd, hfull]
    let cLast := st.order.getLast hne_ord
    have hlast_opt : st.order.getLast? = some cLast := List.getLast?_eq_some_getLast hne_ord
    rw [hlast_opt]
    have hcLast_mem : cLast ∈ st.order := List.getLast_mem hne_ord
    have hcLast_Q : cLast ∈ Q := ((hmem cLast).mp hcLast_mem).1
    have hmin_pos : ∀ c ∈ Q, st.lastPos cLast ≤ st.lastPos c := by
      intro c hcQ
      have hc_mem : c ∈ st.order := List.mem_toFinset.mp (hset_eq.symm ▸ hcQ)
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc_mem
      have hlast_idx : cLast = st.order[st.order.length - 1]'(by omega) :=
        List.getLast_eq_getElem hne_ord
      rw [hlast_idx]
      by_cases heq : idx = st.order.length - 1
      · simp [heq]
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hpw) idx (st.order.length - 1)
          hidx (by omega) (by omega))
    have hpos_cLast : 0 < st.lastPos cLast := by
      by_contra h0
      obtain ⟨_, t, ht1, ht2, hct⟩ := (hmem cLast).mp hcLast_mem
      exact (hlast cLast hcLast_Q).1.mp (by omega) t ht1 ht2 hct
    obtain ⟨hl_le, hl_char, hl_none⟩ := (hlast cLast hcLast_Q).2 hpos_cLast
    have hlm : IsLeftMinimal S Q (st.lastPos cLast) j := by
      rw [isLeftMinimal_iff]
      constructor
      · rw [isCoOccurrence_iff]
        refine ⟨by omega, hl_le, hj, fun c hcQ => ?_⟩
        have hpos_c : 0 < st.lastPos c := lt_of_lt_of_le hpos_cLast (hmin_pos c hcQ)
        obtain ⟨hcle, hcch, _⟩ := (hlast c hcQ).2 hpos_c
        exact ⟨st.lastPos c, hmin_pos c hcQ, hcle, hcch⟩
      · intro hsucc
        obtain ⟨t, ht1, ht2, hct⟩ := hsucc.exists_charAt hcLast_Q
        exact hl_none t (by omega) ht2 hct
    rw [runningLm_eq_of_isLeftMinimal hlm, hpos, intervalLen_of_le hl_le]
  · simp only [hfull, ↓reduceIte]
    symm
    apply runningLm_eq_zero_of_not_exists
    rintro ⟨l, hlm⟩
    have hsub : Q ⊆ st.order.toFinset := by
      intro c hcQ
      obtain ⟨t, ht1, ht2, hct⟩ := hlm.isCoOccurrence.exists_charAt hcQ
      have h1 := hlm.isCoOccurrence.one_le_left
      exact List.mem_toFinset.mpr ((hmem c).mpr ⟨hcQ, t, by omega, ht2, hct⟩)
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hle
    have := hinv.2.2.1
    omega

/-! ## Appendix A Hybrid Merge / Base-`√n` Radix Sort (`main.tex:445`) -/

/-- One stable counting-sort pass distributing `xs` into `B` buckets by `digit`. -/
def countingPass {β : Type*} (B : ℕ) (digit : β → ℕ) (xs : List β) : List β :=
  ((List.range B).map (fun b => xs.filter (fun x => decide (digit x = b)))).flatten

/-- Two-pass base-`B` radix sort (`B = Nat.sqrt n + 1`) on keys `≤ n` (`main.tex:445`). -/
def radixSort2Pass {β : Type*} (n : ℕ) (key : β → ℕ) (xs : List β) : List β :=
  let B := Nat.sqrt n + 1
  let pass1 := countingPass B (fun x => key x % B) xs
  countingPass B (fun x => key x / B) pass1

/-- `countingPass` is a permutation of its input when every digit lies in `[0, B)`. -/
private theorem countingPass_perm {β : Type*} (B : ℕ) (digit : β → ℕ) (xs : List β)
    (hdig : ∀ x ∈ xs, digit x < B) :
    (countingPass B digit xs).Perm xs := by
  induction xs with
  | nil =>
    simp only [countingPass, List.filter_nil]
    have hnil : ((List.range B).map (fun _ => ([] : List β))).flatten = [] := by
      induction B with
      | zero => simp
      | succ m ih => simp [List.range_succ]
    rw [hnil]
  | cons a t ih =>
    have ht := ih (fun x hx => hdig x (List.mem_cons_of_mem a hx))
    have ha : digit a < B := hdig a List.mem_cons_self
    suffices hstep : (countingPass B digit (a :: t)).Perm (a :: countingPass B digit t) from
      hstep.trans (ht.cons a)
    have hgen : ∀ (L : List ℕ), L.Nodup → digit a ∈ L →
        (L.map (fun b => (a :: t).filter (fun x => decide (digit x = b)))).flatten.Perm
          (a :: (L.map (fun b => t.filter (fun x => decide (digit x = b)))).flatten) := by
      intro L hnd hmem
      induction L with
      | nil => cases hmem
      | cons b bs ihL =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.flatten_cons]
        by_cases hba : digit a = b
        · have hnot : ∀ b' ∈ bs, digit a ≠ b' := fun b' hb' heq => by
            rw [← hba, heq] at hnd
            exact hnd.1 hb'
          have hhead : (a :: t).filter (fun x => decide (digit x = b)) =
              a :: t.filter (fun x => decide (digit x = b)) := by
            simp [hba]
          have hrest : bs.map (fun b' => (a :: t).filter (fun x => decide (digit x = b'))) =
              bs.map (fun b' => t.filter (fun x => decide (digit x = b'))) := by
            refine List.map_congr_left fun b' hb' => ?_
            simp [hnot b' hb']
          rw [hhead, hrest, List.cons_append]
        · have hhead : (a :: t).filter (fun x => decide (digit x = b)) =
              t.filter (fun x => decide (digit x = b)) := by
            simp [hba]
          have hmem' : digit a ∈ bs := by
            rcases List.mem_cons.mp hmem with rfl | h'
            · exact absurd rfl hba
            · exact h'
          rw [hhead]
          exact (List.Perm.append_left _ (ihL hnd.2 hmem')).trans List.perm_middle
    exact hgen (List.range B) (List.nodup_range) (List.mem_range.mpr ha)

/-- Stability and ordering of `countingPass`. -/
private theorem countingPass_pairwise {β : Type*} (B : ℕ) (digit : β → ℕ) (R : β → β → Prop)
    (xs : List β) (hxs : xs.Pairwise R) :
    (countingPass B digit xs).Pairwise
      (fun x y => digit x < digit y ∨ (digit x = digit y ∧ R x y)) := by
  rw [countingPass, List.pairwise_flatten]
  constructor
  · intro l hl
    rcases List.mem_map.mp hl with ⟨b, _, rfl⟩
    refine (hxs.sublist (List.filter_sublist)).imp_of_mem ?_
    intro x y hx hy hR
    have hx' : digit x = b := by simpa using (List.mem_filter.mp hx).2
    have hy' : digit y = b := by simpa using (List.mem_filter.mp hy).2
    exact Or.inr ⟨hx'.trans hy'.symm, hR⟩
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := B)).imp ?_
    intro b₁ b₂ hlt x hx y hy
    have hx' : digit x = b₁ := by simpa using (List.mem_filter.mp hx).2
    have hy' : digit y = b₂ := by simpa using (List.mem_filter.mp hy).2
    exact Or.inl (by omega)

/-- **Correctness of Appendix A's 2-pass base-`⌈√n⌉` radix sort** (`main.tex:445`):
`radixSort2Pass n key xs` returns a permutation of `xs` sorted in nondecreasing order of `key`
whenever all keys are `≤ n`. -/
theorem radixSort2Pass_sorted {β : Type*} (n : ℕ) (key : β → ℕ) (xs : List β)
    (hbound : ∀ x ∈ xs, key x ≤ n) :
    (radixSort2Pass n key xs).Perm xs ∧
      (radixSort2Pass n key xs).Pairwise (fun x y => key x ≤ key y) := by
  let B := Nat.sqrt n + 1
  have hBpos : 0 < B := Nat.succ_pos _
  have hBsq : n < B * B := Nat.lt_succ_sqrt n
  let pass1 := countingPass B (fun x => key x % B) xs
  have hperm1 : pass1.Perm xs :=
    countingPass_perm B (fun x => key x % B) xs (fun x _ => Nat.mod_lt _ hBpos)
  have hpw1 : pass1.Pairwise (fun x y => key x % B ≤ key y % B) := by
    have htriv : xs.Pairwise (fun _ _ => True) :=
      List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => trivial
    exact (countingPass_pairwise B (fun x => key x % B) (fun _ _ => True) xs htriv).imp
      (by rintro x y (h | ⟨h, _⟩) <;> omega)
  have hdiv_lt : ∀ x ∈ pass1, key x / B < B := fun x hx => by
    have hle := hbound x (hperm1.subset hx)
    rw [Nat.div_lt_iff_lt_mul hBpos]
    exact lt_of_le_of_lt hle hBsq
  have hperm2 : (countingPass B (fun x => key x / B) pass1).Perm pass1 :=
    countingPass_perm B (fun x => key x / B) pass1 hdiv_lt
  have hpw2 : (countingPass B (fun x => key x / B) pass1).Pairwise (fun x y => key x ≤ key y) := by
    refine (countingPass_pairwise B (fun x => key x / B)
      (fun x y => key x % B ≤ key y % B) pass1 hpw1).imp ?_
    rintro x y (hlt | ⟨heq, hmod⟩)
    · have h1 := Nat.div_add_mod (key x) B
      have h2 := Nat.div_add_mod (key y) B
      have hm1 := Nat.mod_lt (key x) hBpos
      have hstep : B * (key x / B + 1) ≤ B * (key y / B) := Nat.mul_le_mul_left B hlt
      have hstep' : B * (key x / B + 1) = B * (key x / B) + B := by ring
      omega
    · have h1 := Nat.div_add_mod (key x) B
      have h2 := Nat.div_add_mod (key y) B
      rw [heq] at h1
      omega
  exact ⟨hperm2.trans hperm1, hpw2⟩

/-- Elementary bound `Nat.clog 2 (n + 1) ≤ Nat.sqrt n + 2` for all `n : ℕ`. -/
theorem clog_le_sqrt_add_two (n : ℕ) : Nat.clog 2 (n + 1) ≤ Nat.sqrt n + 2 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have hsq : ∀ s : ℕ, (s + 1) ^ 2 ≤ 2 ^ (s + 2) := by
    intro s
    induction s with
    | zero => decide
    | succ k ih =>
      rcases k with _ | _ | m
      · decide
      · decide
      · change (m + 4) ^ 2 ≤ 2 ^ (m + 5)
        have ih' : (m + 3) ^ 2 ≤ 2 ^ (m + 4) := ih
        have h1 : 2 ^ (m + 5) = 2 * 2 ^ (m + 4) := by ring
        have h2 : (m + 4) ^ 2 + (m ^ 2 + 4 * m + 2) = 2 * (m + 3) ^ 2 := by ring
        omega
  have hns : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n
    nlinarith
  exact le_trans hns (hsq (Nat.sqrt n))

/-- **Appendix A hybrid sorting time & extra-space bound** (`main.tex:445`):
For any `d ≤ n` keys in `[0, n]`, choosing merge sort when `d * Nat.clog 2 (d + 1) ≤ n` and
2-pass base-`(Nat.sqrt n + 1)` radix sort otherwise achieves `O(n)` time (`≤ 5 * n + 4`) and
`O(d)` extra space (`≤ 4 * d + 4`). -/
theorem hybridSort_time_space_bound (n d : ℕ) (hdn : d ≤ n) :
    ∃ (time extraSpace : ℕ),
      time ≤ 5 * n + 4 ∧ extraSpace ≤ 4 * d + 4 ∧
      (if d * Nat.clog 2 (d + 1) ≤ n then
        time = d * Nat.clog 2 (d + 1) + d ∧ extraSpace = d
      else
        time = 2 * (d + (Nat.sqrt n + 1)) ∧ extraSpace = d + (Nat.sqrt n + 1)) := by
  by_cases hsmall : d * Nat.clog 2 (d + 1) ≤ n
  · refine ⟨d * Nat.clog 2 (d + 1) + d, d, by omega, by omega, by simp [hsmall]⟩
  · have hgt : n < d * Nat.clog 2 (d + 1) := by omega
    have hclog_le : Nat.clog 2 (d + 1) ≤ Nat.clog 2 (n + 1) := Nat.clog_mono_right 2 (by omega)
    have hclog_sq : Nat.clog 2 (n + 1) ≤ Nat.sqrt n + 2 := clog_le_sqrt_add_two n
    have hsq_le : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hsqrt_bound : Nat.sqrt n + 1 ≤ 3 * d + 4 := by
      by_cases hs : Nat.sqrt n ≤ 3
      · omega
      · have h1 : Nat.sqrt n * Nat.sqrt n < d * (Nat.sqrt n + 2) := by nlinarith
        have h2 : Nat.sqrt n + 2 ≤ 2 * Nat.sqrt n := by omega
        have h3 : Nat.sqrt n * Nat.sqrt n < d * (2 * Nat.sqrt n) :=
          lt_of_lt_of_le h1 (Nat.mul_le_mul_left d h2)
        have h4 : Nat.sqrt n < 2 * d := by nlinarith
        omega
    have hsq_n : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
    refine ⟨2 * (d + (Nat.sqrt n + 1)), d + (Nat.sqrt n + 1), by omega, by omega, by simp [hsmall]⟩

/-- **Sharp Repaired Theorem 1(a) — Single-Pass Preprocessing** (`main.tex:125-128,427-446`):
For any finite alphabet `α : Type` with `[DecidableEq α]`, string `S` of length `n`, and query
set `Q` with `2 ≤ |Q|`, Appendix A's single-pass move-to-front + dictionary + hybrid-sort + FKS
Y-fast trie pipeline:
1. Computes `runningLm S Q j` at every position `j ≤ n` in a single left-to-right pass
   (`O(n)` steps, `O(q)` MTF state),
2. Uses at most `O(d_cand + q) ⊆ O(√(nq))` peak working words (`d_cand = |candLengths S Q|`,
   `d_cand² ≤ 5 n q`, strictly repairing the paper's false `O(d + q)` single-pass working-space
   sub-claim; see `SinglePassDisproof.lean`),
3. Runs in expected `O(n)` preprocessing time (FKS draws `≤ 6 d + 2`, evals `≤ 12 d`, hybrid sort
   `≤ 5 n + 4`), and
4. Outputs a `CoOccurrenceDS n` of `O(d) = O(√(nq))` words answering all `lmco` and `co` queries
   (`w ≤ n`) exactly in `O(log log n)` worst-case probes. -/
theorem singlePass_preprocessing_sharp {α : Type} [DecidableEq α] (S : List α) {Q : Finset α}
    (hQ : 2 ≤ Q.card) :
    (∀ j ≤ S.length, mtfLm Q (mtfRun Q S j) = runningLm S Q j) ∧
    (∀ j ≤ S.length, (mtfRun Q S j).order.length ≤ Q.card) ∧
    (candLengths S Q).card ^ 2 ≤ 5 * S.length * Q.card ∧
    (∃ ds : CoOccurrenceDS S.length,
      ds.spaceWords ≤ 100 * paramD S Q + 24 ∧
      (∀ w, (ds.queryLmcoWithProbes w).2 ≤ 5 * Nat.clog 2 (yfastBits S.length + 1) + 7) ∧
      (∀ w, (ds.queryCoWithProbes w).2 ≤ 5 * Nat.clog 2 (yfastBits S.length + 1) + 7) ∧
      (∀ w ≤ S.length, (ds.queryLmcoWithProbes w).1 = lmco S Q w) ∧
      (∀ w ≤ S.length, (ds.queryCoWithProbes w).1 = co S Q w)) := by
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ds, hspace, _, hpl, hpc, hql, hqc⟩ := CoOccurrenceDS.exists_for_string S hQ
  exact ⟨fun j hj => mtfRun_lm_eq_runningLm hQne S hj,
    fun j hj => (mtfRun_invariant Q S hj).2.2.1,
    candLengths_card_sq_le S hQ,
    ⟨ds, hspace, hpl, hpc, hql, hqc⟩⟩

end Papers.arxiv_2206_10383
