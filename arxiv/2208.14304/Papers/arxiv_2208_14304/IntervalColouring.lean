module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saswata Jana, Partha Sarathi Mandal,
   "Approximation Algorithms for Drone Delivery Packing Problem", arXiv:2208.14304,
   https://arxiv.org/abs/2208.14304. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2208_14304.Defs
public import Papers.arxiv_2208_14304.GreedyApprox

import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Optimal Interval-Graph `ω`-Colouring in `O(n log n)` Time

This module formalizes the optimal `ω(G)`-colouring of the DDP interval graph `I.intervalGraph`
used in Sections 2 and 4.2 (`main.tex:191-193, 446-448, 527-530`) of Saswata Jana and
Partha Sarathi Mandal, *Approximation Algorithms for Drone Delivery Packing Problem*
(`arXiv:2208.14304`).

Sorting the `n` delivery intervals by launch time via `Cslib.Algorithms.Lean.TimeM.mergeSort` and
sweeping with an `AVLTree` of active intervals (keyed by rendezvous time) plus a free-colour stack
yields an exact `ω(G)`-colouring in `O(n log n)` time, together with an explicit clique witness of
size `ω(G)` proving `χ(G) = ω(G)` unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2208_14304.ActiveInterval`: active interval entry ordered by rendezvous time.
* `Papers.arxiv_2208_14304.popExpired`: removes all expired intervals from the active AVL tree.
* `Papers.arxiv_2208_14304.ColourState`, `colourStep`, `colourLoop`, `colourIntervalGraph`:
  sweep-line optimal `ω(G)`-colouring algorithm in `TimeM ℕ`.

## Main results

* `Papers.arxiv_2208_14304.colourIntervalGraph_correct`: returns a proper `ω(G)`-colouring with
  exact colour count `ω(G)` in at most `n * Nat.clog 2 n + n * (10 * Nat.log 2 (n + 1) + 3)` steps.
* `Papers.arxiv_2208_14304.intervalGraph_colorable_cliqueNum`: `I.intervalGraph.Colorable ω(G)`.
* `Papers.arxiv_2208_14304.intervalGraph_chromaticNumber_eq_cliqueNum`: `χ(G) = ω(G)`.
-/

public section

namespace Papers.arxiv_2208_14304

open Cslib.Algorithms.Lean Cslib.DataStructure
open scoped Cslib.Algorithms.Lean.TimeM List

/-- An active interval stored in the sweep-line AVL tree during optimal interval-graph colouring,
ordered primarily by rendezvous time `rendezvous` for `O(log n)` minimum extraction. -/
@[ext]
structure ActiveInterval (τ : Type) (n : ℕ) where
  /-- Rendezvous time `t_j^R` (primary BST key). -/
  rendezvous : τ
  /-- Delivery index `j ∈ Fin n`. -/
  idx : Fin n
  /-- Assigned colour index. -/
  color : ℕ
  deriving Repr

/-- Lexicographic linear order on `ActiveInterval τ n`, ordered primarily by `rendezvous`. -/
instance instLinearOrderActiveInterval {τ : Type} {n : ℕ} [LinearOrder τ] :
    LinearOrder (ActiveInterval τ n) :=
  LinearOrder.lift'
    (fun a : ActiveInterval τ n => toLex (a.rendezvous, toLex (a.idx, a.color)))
    (fun a b h => by
      have h1 : a.rendezvous = b.rendezvous := congrArg (fun x => (ofLex x).1) h
      have h2 : a.idx = b.idx := congrArg (fun x => (ofLex (ofLex x).2).1) h
      have h3 : a.color = b.color := congrArg (fun x => (ofLex (ofLex x).2).2) h
      exact ActiveInterval.ext h1 h2 h3)

/-- Ordering on `ActiveInterval` is monotone in `rendezvous`. -/
theorem ActiveInterval.rendezvous_le_of_le {τ : Type} {n : ℕ} [LinearOrder τ]
    {a b : ActiveInterval τ n} (h : a ≤ b) : a.rendezvous ≤ b.rendezvous := by
  have hlex : toLex (a.rendezvous, toLex (a.idx, a.color)) ≤
      toLex (b.rendezvous, toLex (b.idx, b.color)) := h
  rw [Prod.Lex.le_iff] at hlex
  rcases hlex with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

section IntervalColouring

variable {n : ℕ} {τ : Type} [LinearOrder τ]

/-- Remove all expired active intervals (`a.rendezvous < tL`) from the AVL tree `active`,
returning their freed colours onto `free` and charging exact AVL minimum/erase visits. -/
def popExpired (tL : τ) : ℕ → AVLTree (ActiveInterval τ n) → List ℕ →
    TimeM ℕ (AVLTree (ActiveInterval τ n) × List ℕ)
  | 0, active, free => pure (active, free)
  | k + 1, active, free =>
    match AVLTree.minimum active with
    | none => ⟨(active, free), AVLTree.minimumVisits active + 1⟩
    | some a =>
      if a.rendezvous < tL then
        let active' := AVLTree.erase a active
        do
          TimeM.tick (AVLTree.minimumVisits active + AVLTree.eraseVisits a active + 1)
          popExpired tL k active' (a.color :: free)
      else
        ⟨(active, free), AVLTree.minimumVisits active + 1⟩

private theorem popExpired_spec {tL : τ} {k : ℕ} {active : AVLTree (ActiveInterval τ n)}
    {free : List ℕ} {usedColors : ℕ}
    (hvalid : active.Valid) (hfuel : active.elements.card ≤ k)
    (hcard_le : active.elements.card ≤ n)
    (hinj : Set.InjOn ActiveInterval.color (active.elements : Set (ActiveInterval τ n)))
    (hnodup : free.Nodup)
    (hdisj : Disjoint (active.elements.image ActiveInterval.color) free.toFinset)
    (hunion : active.elements.image ActiveInterval.color ∪ free.toFinset =
      Finset.range usedColors) :
    let res := (popExpired tL k active free).ret
    res.1.Valid ∧
      res.1.elements = active.elements.filter (fun a => tL ≤ a.rendezvous) ∧
      Set.InjOn ActiveInterval.color (res.1.elements : Set (ActiveInterval τ n)) ∧
      res.2.Nodup ∧
      Disjoint (res.1.elements.image ActiveInterval.color) res.2.toFinset ∧
      res.1.elements.image ActiveInterval.color ∪ res.2.toFinset = Finset.range usedColors ∧
      (popExpired tL k active free).time ≤
        (active.elements.card - res.1.elements.card + 1) * (4 * Nat.log 2 (n + 1) + 1) := by
  induction k generalizing active free with
  | zero =>
    have hempty : active.elements = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hfuel)
    simp only [popExpired, TimeM.ret_pure, TimeM.time_pure]
    exact ⟨hvalid, by rw [hempty]; rfl, hinj, hnodup, hdisj, hunion, Nat.zero_le _⟩
  | succ k ih =>
    have hmin_spec := AVLTree.minimum_spec hvalid.ordered
    have hheight : active.cachedHeight ≤ 2 * Nat.log 2 (n + 1) :=
      hvalid.cachedHeight_le_two_mul_log.trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hcard_le 1)))
    have hmin_vis : AVLTree.minimumVisits active ≤ active.cachedHeight :=
      AVLTree.minimumVisits_le_cachedHeight hvalid.heightConsistent
    simp only [popExpired]
    cases hmin : AVLTree.minimum active with
    | none =>
      rw [hmin] at hmin_spec
      have hempty : active.elements = ∅ := hmin_spec
      dsimp only
      refine ⟨hvalid, by rw [hempty]; rfl, hinj, hnodup, hdisj, hunion, ?_⟩
      rw [Nat.sub_self, zero_add, one_mul]
      omega
    | some a =>
      rw [hmin] at hmin_spec
      obtain ⟨ha_mem, ha_le⟩ := hmin_spec
      dsimp only
      split_ifs with hlt
      · let active' := AVLTree.erase a active
        have hvalid' : active'.Valid := AVLTree.valid_erase hvalid a
        have hel' : active'.elements = active.elements.erase a :=
          AVLTree.elements_erase hvalid.ordered a
        have hcard' : active'.elements.card + 1 = active.elements.card := by
          rw [hel', Finset.card_erase_add_one ha_mem]
        have hinj' : Set.InjOn ActiveInterval.color (active'.elements : Set _) :=
          hinj.mono (by rw [hel']; exact Finset.erase_subset _ _)
        have ha_not_free : a.color ∉ free := by
          intro hmem
          have hmem_img : a.color ∈ active.elements.image ActiveInterval.color :=
            Finset.mem_image.mpr ⟨a, ha_mem, rfl⟩
          exact Finset.disjoint_left.mp hdisj hmem_img (List.mem_toFinset.mpr hmem)
        have hnodup' : (a.color :: free).Nodup := List.nodup_cons.mpr ⟨ha_not_free, hnodup⟩
        have himg_erase : active'.elements.image ActiveInterval.color =
            (active.elements.image ActiveInterval.color).erase a.color := by
          rw [hel']
          ext c
          simp only [Finset.mem_image, Finset.mem_erase]
          constructor
          · rintro ⟨b, ⟨hbne, hbmem⟩, rfl⟩
            exact ⟨fun h => hbne (hinj hbmem ha_mem h), b, hbmem, rfl⟩
          · rintro ⟨hcne, b, hbmem, rfl⟩
            exact ⟨b, ⟨fun h => hcne (congrArg ActiveInterval.color h), hbmem⟩, rfl⟩
        have hdisj' : Disjoint (active'.elements.image ActiveInterval.color)
            (a.color :: free).toFinset := by
          rw [himg_erase, List.toFinset_cons, Finset.disjoint_insert_right]
          exact ⟨Finset.notMem_erase _ _,
            Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hdisj⟩
        have hunion' : active'.elements.image ActiveInterval.color ∪
            (a.color :: free).toFinset = Finset.range usedColors := by
          rw [himg_erase, List.toFinset_cons]
          have ha_img : a.color ∈ active.elements.image ActiveInterval.color :=
            Finset.mem_image.mpr ⟨a, ha_mem, rfl⟩
          rw [← hunion]
          ext c
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
          by_cases hc : c = a.color
          · subst hc; simp [ha_img]
          · simp [hc]
        have hrec := ih hvalid' (by omega) (by omega) hinj' hnodup' hdisj' hunion'
        obtain ⟨hvR, helR, hinjR, hnodupR, hdisjR, hunionR, htimeR⟩ := hrec
        have hfilt_eq : active'.elements.filter (fun b => tL ≤ b.rendezvous) =
            active.elements.filter (fun b => tL ≤ b.rendezvous) := by
          rw [hel']
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hb⟩, hle⟩; exact ⟨hb, hle⟩
          · rintro ⟨hb, hle⟩
            refine ⟨⟨fun h => ?_, hb⟩, hle⟩
            subst h
            exact not_lt.mpr hle hlt
        have herase_vis : AVLTree.eraseVisits a active ≤ active.cachedHeight :=
          AVLTree.eraseVisits_le_cachedHeight hvalid.heightConsistent a
        have hres_le : (popExpired tL k active' (a.color :: free)).ret.1.elements.card ≤
            active'.elements.card := by
          rw [helR]
          exact Finset.card_le_card (Finset.filter_subset _ _)
        refine ⟨hvR, by simpa only [TimeM.ret_bind, TimeM.ret_tick, hfilt_eq] using helR,
          hinjR, hnodupR, hdisjR, hunionR, ?_⟩
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.ret_bind]
        have hsub : active.elements.card -
            (popExpired tL k active' (a.color :: free)).ret.1.elements.card + 1 =
            (active'.elements.card -
              (popExpired tL k active' (a.color :: free)).ret.1.elements.card + 1) + 1 := by
          omega
        dsimp only [active'] at htimeR hsub
        rw [hsub, Nat.add_mul, one_mul]
        omega
      · have hall : ∀ b ∈ active.elements, tL ≤ b.rendezvous := fun b hb =>
          (not_lt.mp hlt).trans (ActiveInterval.rendezvous_le_of_le (ha_le b hb))
        have hfilt : active.elements = active.elements.filter (fun b => tL ≤ b.rendezvous) := by
          ext b
          simp only [Finset.mem_filter, iff_self_and]
          exact hall b
        refine ⟨hvalid, hfilt, hinj, hnodup, hdisj, hunion, ?_⟩
        dsimp only
        rw [Nat.sub_self, zero_add, one_mul]
        omega

/-- Internal state of the sweep-line optimal interval-graph colouring algorithm. -/
structure ColourState (n : ℕ) (τ : Type) where
  /-- Number of colours allocated so far (equals the maximum clique size seen so far). -/
  usedColors : ℕ
  /-- Active intervals overlapping the sweep line, stored in an AVL tree by rendezvous time. -/
  active : AVLTree (ActiveInterval τ n)
  /-- Stack of currently free (recyclable) colours `< usedColors`. -/
  free : List ℕ
  /-- Assigned colour for each processed delivery. -/
  colorOf : Fin n → ℕ

/-- One sweep-line step processing delivery `j`. -/
def colourStep {κ : Type*} [Preorder κ] [Zero κ] (I : DDPInstance n τ κ)
    (st : ColourState n τ) (j : Fin n) : TimeM ℕ (ColourState n τ) := do
  let (active₁, free₁) ← popExpired (I.launch j) st.active.numNodes st.active st.free
  match free₁ with
  | c :: free₂ =>
    let node : ActiveInterval τ n := ⟨I.rendezvous j, j, c⟩
    let active₂ := AVLTree.insert node active₁
    TimeM.tick (AVLTree.searchVisits node active₁ + 1)
    pure
      { usedColors := st.usedColors
        active := active₂
        free := free₂
        colorOf := fun k => if k = j then c else st.colorOf k }
  | [] =>
    let c := st.usedColors
    let node : ActiveInterval τ n := ⟨I.rendezvous j, j, c⟩
    let active₂ := AVLTree.insert node active₁
    TimeM.tick (AVLTree.searchVisits node active₁ + 1)
    pure
      { usedColors := st.usedColors + 1
        active := active₂
        free := []
        colorOf := fun k => if k = j then c else st.colorOf k }

/-- Sweep through the sorted delivery list assigning optimal colours. -/
def colourLoop {κ : Type*} [Preorder κ] [Zero κ] (I : DDPInstance n τ κ) :
    List (Fin n) → ColourState n τ → TimeM ℕ (ColourState n τ)
  | [], st => pure st
  | j :: js, st => do
    let st' ← colourStep I st j
    colourLoop I js st'

/-- **Optimal Interval-Graph `ω`-Colouring** (`main.tex:191-193, 446-448, 528-529`):
sorts intervals by launch time using `TimeM.mergeSort` and sweeps with an `AVLTree` of active
intervals and a free-colour stack in `O(n log n)` time. -/
def colourIntervalGraph {κ : Type*} [Preorder κ] [Zero κ] (I : DDPInstance n τ κ) :
    TimeM ℕ (ColourState n τ) := do
  let entries := (List.finRange n).map fun j => SortEntry.mk (I.launch j) j
  let sorted ← TimeM.mergeSort entries
  let init : ColourState n τ := ⟨0, .nil, [], fun _ => 0⟩
  colourLoop I (sorted.map SortEntry.idx) init

private structure ColourInv {κ : Type*} [Preorder κ] [Zero κ] (I : DDPInstance n τ κ)
    (done : Finset (Fin n)) (st : ColourState n τ) : Prop where
  active_valid : st.active.Valid
  active_nodes : ∀ a ∈ st.active.elements,
    a.idx ∈ done ∧ a.rendezvous = I.rendezvous a.idx ∧ a.color = st.colorOf a.idx
  active_idx_inj : Set.InjOn ActiveInterval.idx (st.active.elements : Set (ActiveInterval τ n))
  active_color_inj :
    Set.InjOn ActiveInterval.color (st.active.elements : Set (ActiveInterval τ n))
  free_nodup : st.free.Nodup
  colors_disj : Disjoint (st.active.elements.image ActiveInterval.color) st.free.toFinset
  colors_union : st.active.elements.image ActiveInterval.color ∪ st.free.toFinset =
    Finset.range st.usedColors
  active_covers : ∀ k ∈ done, ∀ t : τ,
    (∀ d ∈ done, I.launch d ≤ t) → t ≤ I.rendezvous k →
      ∃ a ∈ st.active.elements, a.idx = k
  color_lt : ∀ k ∈ done, st.colorOf k < st.usedColors
  proper : ∀ j ∈ done, ∀ k ∈ done, I.Conflicts j k → st.colorOf j ≠ st.colorOf k
  clique_witness : ∃ K : Finset (Fin n),
    I.intervalGraph.IsClique (K : Set (Fin n)) ∧ K.card = st.usedColors

private theorem colourInv_init {κ : Type*} [Preorder κ] [Zero κ] (I : DDPInstance n τ κ) :
    ColourInv I ∅ ⟨0, .nil, [], fun _ => 0⟩ where
  active_valid := AVLTree.valid_nil
  active_nodes _ ha := by simp at ha
  active_idx_inj _ ha := by simp at ha
  active_color_inj _ ha := by simp at ha
  free_nodup := List.nodup_nil
  colors_disj := by simp
  colors_union := by simp
  active_covers _ hk := (Finset.notMem_empty _ hk).elim
  color_lt _ hk := (Finset.notMem_empty _ hk).elim
  proper _ hj := (Finset.notMem_empty _ hj).elim
  clique_witness := ⟨∅, by simp, rfl⟩

private theorem active_card_le_done {κ : Type*} [Preorder κ] [Zero κ] {I : DDPInstance n τ κ}
    {done : Finset (Fin n)} {st : ColourState n τ} (hinv : ColourInv I done st) :
    st.active.elements.card ≤ done.card := by
  have hsub : st.active.elements.image ActiveInterval.idx ⊆ done := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨a, ha, rfl⟩ := hk
    exact (hinv.active_nodes a ha).1
  calc
    st.active.elements.card = (st.active.elements.image ActiveInterval.idx).card :=
      (Finset.card_image_of_injOn hinv.active_idx_inj).symm
    _ ≤ done.card := Finset.card_le_card hsub

private theorem colourStep_inv_and_time {κ : Type*} [Preorder κ] [Zero κ] {I : DDPInstance n τ κ}
    {done : Finset (Fin n)} {st : ColourState n τ} (hinv : ColourInv I done st)
    {j : Fin n} (hj : j ∉ done) (hle : ∀ k ∈ done, I.launch k ≤ I.launch j) :
    let res := colourStep I st j
    ColourInv I (insert j done) res.ret ∧
      res.time + res.ret.active.elements.card * (4 * Nat.log 2 (n + 1) + 1) ≤
        st.active.elements.card * (4 * Nat.log 2 (n + 1) + 1) +
          (10 * Nat.log 2 (n + 1) + 3) := by
  have hcard_le : st.active.elements.card ≤ n :=
    (active_card_le_done hinv).trans (by simpa using Finset.card_le_univ done)
  have hfuel : st.active.elements.card ≤ st.active.numNodes := by
    rw [AVLTree.card_elements hinv.active_valid.ordered]
  have hpop := popExpired_spec (tL := I.launch j) hinv.active_valid hfuel hcard_le
    hinv.active_color_inj hinv.free_nodup hinv.colors_disj hinv.colors_union
  simp only [colourStep, TimeM.ret_bind, TimeM.time_bind]
  generalize hP : (popExpired (I.launch j) st.active.numNodes st.active st.free).ret = pP
    at hpop ⊢
  rcases pP with ⟨active₁, free₁⟩
  obtain ⟨hv₁, hel₁, hcol_inj₁, hnodup₁, hdisj₁, hunion₁, htime_pop⟩ := hpop
  dsimp only at hv₁ hel₁ hcol_inj₁ hnodup₁ hdisj₁ hunion₁ htime_pop
  have hact₁_sub : active₁.elements ⊆ st.active.elements := by
    rw [hel₁]; exact Finset.filter_subset _ _
  have hact₁_card_le : active₁.elements.card ≤ n :=
    (Finset.card_le_card hact₁_sub).trans hcard_le
  have hh₁ : active₁.cachedHeight ≤ 2 * Nat.log 2 (n + 1) :=
    hv₁.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hact₁_card_le 1)))
  have hj_not_act₁ : ∀ a ∈ active₁.elements, a.idx ≠ j := fun a ha heq =>
    hj (heq ▸ (hinv.active_nodes a (hact₁_sub ha)).1)
  have hconf_in_act₁ : ∀ k ∈ done, I.Conflicts k j →
      ∃ a ∈ active₁.elements, a.idx = k := fun k hk hconf => by
    have hrend : I.launch j ≤ I.rendezvous k := ((I.conflicts_iff k j).mp hconf).2.2
    obtain ⟨a, ha, rfl⟩ := hinv.active_covers k hk (I.launch j) hle hrend
    refine ⟨a, ?_, rfl⟩
    rw [hel₁, Finset.mem_filter]
    exact ⟨ha, (hinv.active_nodes a ha).2.1 ▸ hrend⟩
  cases free₁ with
  | cons c free₂ =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero]
    let node : ActiveInterval τ n := ⟨I.rendezvous j, j, c⟩
    let active₂ := AVLTree.insert node active₁
    have hnode_notmem : node ∉ active₁.elements := fun hmem => hj_not_act₁ node hmem rfl
    have hc_mem_free : c ∈ (c :: free₂).toFinset := by simp
    have hc_not_img : c ∉ active₁.elements.image ActiveInterval.color := fun h =>
      Finset.disjoint_left.mp hdisj₁ h hc_mem_free
    have hc_lt : c < st.usedColors := by
      have : c ∈ Finset.range st.usedColors := by
        rw [← hunion₁]; exact Finset.mem_union_right _ hc_mem_free
      exact Finset.mem_range.mp this
    have hc_not_free₂ : c ∉ free₂ := (List.nodup_cons.mp hnodup₁).1
    have hnodup₂ : free₂.Nodup := (List.nodup_cons.mp hnodup₁).2
    have hv₂ : active₂.Valid := AVLTree.valid_insert hv₁ node
    have hel₂ : active₂.elements = insert node active₁.elements :=
      AVLTree.elements_insert node active₁
    have hcard₂ : active₂.elements.card = active₁.elements.card + 1 := by
      rw [hel₂, Finset.card_insert_of_notMem hnode_notmem]
    have hins_vis : AVLTree.searchVisits node active₁ ≤ active₁.cachedHeight :=
      AVLTree.searchVisits_le_cachedHeight hv₁.heightConsistent node
    constructor
    · refine ⟨hv₂, ?_, ?_, ?_, hnodup₂, ?_, ?_, ?_, ?_, ?_, hinv.clique_witness⟩ <;> dsimp only
      · intro a ha
        rw [hel₂, Finset.mem_insert] at ha
        rcases ha with rfl | ha'
        · exact ⟨Finset.mem_insert_self j _, rfl, by simp [node]⟩
        · have hne : a.idx ≠ j := hj_not_act₁ a ha'
          have hpa := hinv.active_nodes a (hact₁_sub ha')
          exact ⟨Finset.mem_insert_of_mem hpa.1, hpa.2.1, by simp [hne, hpa.2.2]⟩
      · intro a ha b hb hidx
        rw [Finset.mem_coe, hel₂, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · exact absurd hidx.symm (hj_not_act₁ b hb')
        · exact absurd hidx (hj_not_act₁ a ha')
        · exact hinv.active_idx_inj (hact₁_sub ha') (hact₁_sub hb') hidx
      · intro a ha b hb hcol
        rw [Finset.mem_coe, hel₂, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · exact absurd (Finset.mem_image.mpr ⟨b, hb', hcol.symm⟩) hc_not_img
        · exact absurd (Finset.mem_image.mpr ⟨a, ha', hcol⟩) hc_not_img
        · exact hcol_inj₁ ha' hb' hcol
      · rw [hel₂, Finset.image_insert, Finset.disjoint_insert_left]
        exact ⟨by simpa using hc_not_free₂,
          Finset.disjoint_of_subset_right (by intro x hx; simp [List.mem_toFinset.mp hx]) hdisj₁⟩
      · rw [hel₂, Finset.image_insert, ← hunion₁]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, node]
        tauto
      · intro k hk t hdt hrend
        have hlj_le_t : I.launch j ≤ t := hdt j (Finset.mem_insert_self j _)
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact ⟨node, by rw [hel₂]; exact Finset.mem_insert_self _ _, rfl⟩
        · have hrend' : I.launch j ≤ I.rendezvous k := hlj_le_t.trans hrend
          obtain ⟨a, ha, rfl⟩ := hinv.active_covers k hk' (I.launch j) hle hrend'
          refine ⟨a, ?_, rfl⟩
          rw [hel₂]
          exact Finset.mem_insert_of_mem (by
            rw [hel₁, Finset.mem_filter]
            exact ⟨ha, (hinv.active_nodes a ha).2.1 ▸ hrend'⟩)
      · intro k hk
        rcases Finset.mem_insert.mp hk with hkj | hk'
        · simp [hkj, hc_lt]
        · have hne : k ≠ j := fun h => hj (h ▸ hk')
          simpa [hne] using hinv.color_lt k hk'
      · intro a ha b hb hconf
        rcases Finset.mem_insert.mp ha with haeq | ha' <;>
          rcases Finset.mem_insert.mp hb with hbeq | hb'
        · exact absurd (haeq.trans hbeq.symm) ((I.conflicts_iff a b).mp hconf).1
        · rw [haeq] at hconf ⊢
          have hne : b ≠ j := fun h => hj (h ▸ hb')
          simp only [↓reduceIte, hne]
          obtain ⟨x, hx, hxb⟩ := hconf_in_act₁ b hb' hconf.symm
          intro heq
          apply hc_not_img
          refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
          rw [(hinv.active_nodes x (hact₁_sub hx)).2.2, hxb, heq]
        · rw [hbeq] at hconf ⊢
          have hne : a ≠ j := fun h => hj (h ▸ ha')
          simp only [hne, ↓reduceIte]
          obtain ⟨x, hx, hxa⟩ := hconf_in_act₁ a ha' hconf
          intro heq
          apply hc_not_img
          refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
          rw [(hinv.active_nodes x (hact₁_sub hx)).2.2, hxa, ← heq]
        · have hnea : a ≠ j := fun h => hj (h ▸ ha')
          have hneb : b ≠ j := fun h => hj (h ▸ hb')
          simp only [hnea, hneb, ↓reduceIte]
          exact hinv.proper a ha' b hb' hconf
    · have hcard_le_st : active₁.elements.card ≤ st.active.elements.card :=
        Finset.card_le_card hact₁_sub
      have hmul : (st.active.elements.card - active₁.elements.card + 1) *
            (4 * Nat.log 2 (n + 1) + 1) +
            (active₁.elements.card + 1) * (4 * Nat.log 2 (n + 1) + 1) =
          st.active.elements.card * (4 * Nat.log 2 (n + 1) + 1) +
            2 * (4 * Nat.log 2 (n + 1) + 1) := by
        zify [hcard_le_st]
        ring
      change (popExpired (I.launch j) st.active.numNodes st.active st.free).time +
          (AVLTree.searchVisits node active₁ + 1) +
          active₂.elements.card * (4 * Nat.log 2 (n + 1) + 1) ≤ _
      rw [hcard₂]
      omega
  | nil =>
    dsimp only
    simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero]
    let c := st.usedColors
    let node : ActiveInterval τ n := ⟨I.rendezvous j, j, c⟩
    let active₂ := AVLTree.insert node active₁
    have hnode_notmem : node ∉ active₁.elements := fun hmem => hj_not_act₁ node hmem rfl
    have himg_eq : active₁.elements.image ActiveInterval.color = Finset.range st.usedColors := by
      simpa using hunion₁
    have hc_not_img : c ∉ active₁.elements.image ActiveInterval.color := by
      rw [himg_eq]; exact Finset.notMem_range_self
    have hv₂ : active₂.Valid := AVLTree.valid_insert hv₁ node
    have hel₂ : active₂.elements = insert node active₁.elements :=
      AVLTree.elements_insert node active₁
    have hcard₂ : active₂.elements.card = active₁.elements.card + 1 := by
      rw [hel₂, Finset.card_insert_of_notMem hnode_notmem]
    have hins_vis : AVLTree.searchVisits node active₁ ≤ active₁.cachedHeight :=
      AVLTree.searchVisits_le_cachedHeight hv₁.heightConsistent node
    have hclique : ∃ K : Finset (Fin n),
        I.intervalGraph.IsClique (K : Set (Fin n)) ∧ K.card = st.usedColors + 1 := by
      let K : Finset (Fin n) := insert j (active₁.elements.image ActiveInterval.idx)
      have hj_not_img : j ∉ active₁.elements.image ActiveInterval.idx := by
        intro hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨a, ha, hidx⟩ := hmem
        exact hj_not_act₁ a ha hidx
      have hK_mem : ∀ k ∈ K, I.launch j ∈ I.interval k := fun k hk => by
        rcases Finset.mem_insert.mp hk with hkj | hk'
        · rw [hkj]
          exact I.launch_mem_interval j
        · rw [Finset.mem_image] at hk'
          obtain ⟨a, ha, rfl⟩ := hk'
          have hpa := hinv.active_nodes a (hact₁_sub ha)
          have hrend : I.launch j ≤ a.rendezvous := by
            rw [hel₁, Finset.mem_filter] at ha
            exact ha.2
          exact ⟨hle a.idx hpa.1, hpa.2.1 ▸ hrend⟩
      have hK_clique : I.intervalGraph.IsClique (K : Set (Fin n)) := by
        intro u hu v hv hne
        rw [DDPInstance.intervalGraph_adj, DDPInstance.conflicts_iff]
        exact ⟨hne, (hK_mem u hu).1.trans (hK_mem v hv).2, (hK_mem v hv).1.trans (hK_mem u hu).2⟩
      have hK_card : K.card = st.usedColors + 1 := by
        rw [Finset.card_insert_of_notMem hj_not_img,
          Finset.card_image_of_injOn (hinv.active_idx_inj.mono hact₁_sub)]
        have hcol_card : active₁.elements.card = st.usedColors := by
          rw [← Finset.card_image_of_injOn hcol_inj₁, himg_eq, Finset.card_range]
        omega
      exact ⟨K, hK_clique, hK_card⟩
    constructor
    · refine ⟨hv₂, ?_, ?_, ?_, List.nodup_nil, ?_, ?_, ?_, ?_, ?_, hclique⟩ <;> dsimp only
      · intro a ha
        rw [hel₂, Finset.mem_insert] at ha
        rcases ha with rfl | ha'
        · exact ⟨Finset.mem_insert_self j _, rfl, by simp [node, c]⟩
        · have hne : a.idx ≠ j := hj_not_act₁ a ha'
          have hpa := hinv.active_nodes a (hact₁_sub ha')
          exact ⟨Finset.mem_insert_of_mem hpa.1, hpa.2.1, by simp [hne, hpa.2.2]⟩
      · intro a ha b hb hidx
        rw [Finset.mem_coe, hel₂, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · exact absurd hidx.symm (hj_not_act₁ b hb')
        · exact absurd hidx (hj_not_act₁ a ha')
        · exact hinv.active_idx_inj (hact₁_sub ha') (hact₁_sub hb') hidx
      · intro a ha b hb hcol
        rw [Finset.mem_coe, hel₂, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
        · rfl
        · exact absurd (Finset.mem_image.mpr ⟨b, hb', hcol.symm⟩) hc_not_img
        · exact absurd (Finset.mem_image.mpr ⟨a, ha', hcol⟩) hc_not_img
        · exact hcol_inj₁ ha' hb' hcol
      · simp
      · rw [hel₂, Finset.image_insert, himg_eq, List.toFinset_nil, Finset.union_empty,
          Finset.range_add_one]
      · intro k hk t hdt hrend
        have hlj_le_t : I.launch j ≤ t := hdt j (Finset.mem_insert_self j _)
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact ⟨node, by rw [hel₂]; exact Finset.mem_insert_self _ _, rfl⟩
        · have hrend' : I.launch j ≤ I.rendezvous k := hlj_le_t.trans hrend
          obtain ⟨a, ha, rfl⟩ := hinv.active_covers k hk' (I.launch j) hle hrend'
          refine ⟨a, ?_, rfl⟩
          rw [hel₂]
          exact Finset.mem_insert_of_mem (by
            rw [hel₁, Finset.mem_filter]
            exact ⟨ha, (hinv.active_nodes a ha).2.1 ▸ hrend'⟩)
      · intro k hk
        rcases Finset.mem_insert.mp hk with hkj | hk'
        · simp [hkj]
        · have hne : k ≠ j := fun h => hj (h ▸ hk')
          simpa [hne] using Nat.lt_succ_of_lt (hinv.color_lt k hk')
      · intro a ha b hb hconf
        rcases Finset.mem_insert.mp ha with haeq | ha' <;>
          rcases Finset.mem_insert.mp hb with hbeq | hb'
        · exact absurd (haeq.trans hbeq.symm) ((I.conflicts_iff a b).mp hconf).1
        · rw [haeq]
          have hne : b ≠ j := fun h => hj (h ▸ hb')
          simp only [↓reduceIte, hne]
          exact (hinv.color_lt b hb').ne'
        · rw [hbeq]
          have hne : a ≠ j := fun h => hj (h ▸ ha')
          simp only [hne, ↓reduceIte]
          exact (hinv.color_lt a ha').ne
        · have hnea : a ≠ j := fun h => hj (h ▸ ha')
          have hneb : b ≠ j := fun h => hj (h ▸ hb')
          simp only [hnea, hneb, ↓reduceIte]
          exact hinv.proper a ha' b hb' hconf
    · have hcard_le_st : active₁.elements.card ≤ st.active.elements.card :=
        Finset.card_le_card hact₁_sub
      have hmul : (st.active.elements.card - active₁.elements.card + 1) *
            (4 * Nat.log 2 (n + 1) + 1) +
            (active₁.elements.card + 1) * (4 * Nat.log 2 (n + 1) + 1) =
          st.active.elements.card * (4 * Nat.log 2 (n + 1) + 1) +
            2 * (4 * Nat.log 2 (n + 1) + 1) := by
        zify [hcard_le_st]
        ring
      change (popExpired (I.launch j) st.active.numNodes st.active st.free).time +
          (AVLTree.searchVisits node active₁ + 1) +
          active₂.elements.card * (4 * Nat.log 2 (n + 1) + 1) ≤ _
      rw [hcard₂]
      omega

private theorem colourLoop_inv_and_time {κ : Type*} [Preorder κ] [Zero κ]
    (I : DDPInstance n τ κ) (js : List (Fin n)) (done : Finset (Fin n)) (st : ColourState n τ)
    (hinv : ColourInv I done st)
    (hnodup : js.Nodup)
    (hdisj : ∀ j ∈ js, j ∉ done)
    (hsorted : js.Pairwise fun a b => I.launch a ≤ I.launch b)
    (hdone_le : ∀ k ∈ done, ∀ j ∈ js, I.launch k ≤ I.launch j) :
    let res := colourLoop I js st
    ColourInv I (done ∪ js.toFinset) res.ret ∧
      res.time + res.ret.active.elements.card * (4 * Nat.log 2 (n + 1) + 1) ≤
        st.active.elements.card * (4 * Nat.log 2 (n + 1) + 1) +
          js.length * (10 * Nat.log 2 (n + 1) + 3) := by
  induction js generalizing done st with
  | nil =>
    simpa [colourLoop] using hinv
  | cons j js ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.pairwise_cons] at hsorted
    have hj_not : j ∉ done := hdisj j List.mem_cons_self
    have hstep := colourStep_inv_and_time hinv hj_not fun k hk =>
      hdone_le k hk j List.mem_cons_self
    have hdisj' : ∀ j' ∈ js, j' ∉ insert j done := fun j' hj' hmem => by
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact hnodup.1 hj'
      · exact hdisj j' (List.mem_cons_of_mem _ hj') hmem'
    have hdone_le' : ∀ k ∈ insert j done, ∀ j' ∈ js, I.launch k ≤ I.launch j' :=
      fun k hk j' hj' => by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact hsorted.1 j' hj'
        · exact hdone_le k hk' j' (List.mem_cons_of_mem _ hj')
    have hrec := ih (insert j done) (colourStep I st j).ret hstep.1 hnodup.2 hdisj'
      hsorted.2 hdone_le'
    have hunion : insert j done ∪ js.toFinset = done ∪ (j :: js).toFinset := by
      ext k
      simp
    rw [hunion] at hrec
    refine ⟨by simpa [colourLoop] using hrec.1, ?_⟩
    simp only [colourLoop, TimeM.time_bind, TimeM.ret_bind, List.length_cons]
    have h1 := hstep.2
    have h2 := hrec.2
    have hmul : (js.length + 1) * (10 * Nat.log 2 (n + 1) + 3) =
        js.length * (10 * Nat.log 2 (n + 1) + 3) + (10 * Nat.log 2 (n + 1) + 3) := by
      ring
    omega

/-- **Correctness and `O(n log n)` runtime of `colourIntervalGraph`**: produces an exact
`ω(G)`-colouring of `I.intervalGraph` (`usedColors = I.cliqueNum`) in at most
`n * Nat.clog 2 n + n * (10 * Nat.log 2 (n + 1) + 3)` operations. -/
theorem colourIntervalGraph_correct {κ : Type*} [Preorder κ] [Zero κ] (I : DDPInstance n τ κ) :
    let st := (colourIntervalGraph I).ret
    st.usedColors = I.cliqueNum ∧
      (∀ j : Fin n, st.colorOf j < I.cliqueNum) ∧
      (∀ j k : Fin n, I.Conflicts j k → st.colorOf j ≠ st.colorOf k) ∧
      (colourIntervalGraph I).time ≤
        n * Nat.clog 2 n + n * (10 * Nat.log 2 (n + 1) + 3) := by
  let entries := (List.finRange n).map fun j => SortEntry.mk (I.launch j) j
  let sorted := ⟪TimeM.mergeSort entries⟫
  have hperm : sorted ~ entries := TimeM.mergeSort_perm entries
  have hsort : sorted.Pairwise (· ≤ ·) := TimeM.mergeSort_sorted entries
  have hperm_idx : sorted.map SortEntry.idx ~ List.finRange n := by
    have h1 := hperm.map SortEntry.idx
    have h2 : entries.map SortEntry.idx = List.finRange n := by
      simp [entries, Function.comp_def]
    rwa [h2] at h1
  have hnodup : (sorted.map SortEntry.idx).Nodup :=
    hperm_idx.nodup_iff.mpr (List.nodup_finRange n)
  have htoFinset : (sorted.map SortEntry.idx).toFinset = Finset.univ := by
    ext j
    simp [hperm_idx.mem_iff]
  have hlaunch_eq : ∀ e ∈ sorted, e.launch = I.launch e.idx := fun e he => by
    have hmem : e ∈ entries := hperm.mem_iff.mp he
    simp only [entries, List.mem_map, List.mem_finRange, true_and] at hmem
    obtain ⟨j, rfl⟩ := hmem
    rfl
  have hsorted_idx : (sorted.map SortEntry.idx).Pairwise fun a b => I.launch a ≤ I.launch b := by
    rw [List.pairwise_map]
    exact hsort.imp_of_mem fun {a b} ha hb hab => by
      rw [← hlaunch_eq a ha, ← hlaunch_eq b hb]
      exact SortEntry.launch_le_of_le hab
  have hloop := colourLoop_inv_and_time I (sorted.map SortEntry.idx) ∅ ⟨0, .nil, [], fun _ => 0⟩
    (colourInv_init I) hnodup (fun _ _ => Finset.notMem_empty _) hsorted_idx
    (fun _ hk => (Finset.notMem_empty _ hk).elim)
  rw [Finset.empty_union, htoFinset] at hloop
  obtain ⟨hinv, hloop_time⟩ := hloop
  set st := ⟪colourLoop I (sorted.map SortEntry.idx) ⟨0, .nil, [], fun _ => 0⟩⟫
  have hle_omega : st.usedColors ≤ I.cliqueNum := by
    obtain ⟨K, hK_cl, hK_card⟩ := hinv.clique_witness
    exact hK_card ▸ hK_cl.card_le_cliqueNum
  have homega_le : I.cliqueNum ≤ st.usedColors := by
    obtain ⟨K, hK⟩ := I.intervalGraph.exists_isNClique_cliqueNum
    have hinj : Set.InjOn st.colorOf (K : Set (Fin n)) := fun u hu v hv heq => by
      by_contra hne
      exact hinv.proper u (Finset.mem_univ u) v (Finset.mem_univ v)
        (I.intervalGraph_adj.mp (hK.isClique hu hv hne)) heq
    have hsub : K.image st.colorOf ⊆ Finset.range st.usedColors := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨u, _, rfl⟩ := hc
      exact Finset.mem_range.mpr (hinv.color_lt u (Finset.mem_univ u))
    calc
      I.cliqueNum = K.card := hK.card_eq.symm
      _ = (K.image st.colorOf).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range st.usedColors).card := Finset.card_le_card hsub
      _ = st.usedColors := Finset.card_range _
  have hEq : st.usedColors = I.cliqueNum := le_antisymm hle_omega homega_le
  have hsort_time : (TimeM.mergeSort entries).time ≤ n * Nat.clog 2 n := by
    simpa [entries] using TimeM.mergeSort_time entries
  have hlen : (sorted.map SortEntry.idx).length = n := by
    simpa using hperm_idx.length_eq
  have htime_eq : (colourIntervalGraph I).time =
      (TimeM.mergeSort entries).time +
        (colourLoop I (sorted.map SortEntry.idx) ⟨0, .nil, [], fun _ => 0⟩).time := by
    simp [colourIntervalGraph, entries, sorted]
  have hret_eq : (colourIntervalGraph I).ret = st := rfl
  refine ⟨hret_eq ▸ hEq, fun j => hret_eq ▸ hEq ▸ hinv.color_lt j (Finset.mem_univ j),
    fun j k hconf => hret_eq ▸ hinv.proper j (Finset.mem_univ j) k (Finset.mem_univ k) hconf, ?_⟩
  rw [htime_eq]
  simp only [AVLTree.elements_nil, Finset.card_empty, zero_mul, zero_add] at hloop_time
  rw [hlen] at hloop_time
  omega

/-- The interval graph `I.intervalGraph` is `ω(G)`-colourable (`main.tex:192-193, 447`). -/
theorem intervalGraph_colorable_cliqueNum {κ : Type*} [Preorder κ] [Zero κ]
    (I : DDPInstance n τ κ) : I.intervalGraph.Colorable I.cliqueNum := by
  obtain ⟨_, hlt, hprop, _⟩ := colourIntervalGraph_correct I
  refine ⟨⟨fun j => ⟨(colourIntervalGraph I).ret.colorOf j, hlt j⟩, ?_⟩⟩
  intro j k hadj heq
  exact hprop j k (I.intervalGraph_adj.mp hadj) (congrArg Fin.val heq)

/-- **Interval graph weak perfection (`χ(G) = ω(G)`, `main.tex:192`)**: the chromatic number of
the interval graph `I.intervalGraph` equals its maximum clique size `ω(G)`. -/
theorem intervalGraph_chromaticNumber_eq_cliqueNum {κ : Type*} [Preorder κ] [Zero κ]
    (I : DDPInstance n τ κ) :
    I.intervalGraph.chromaticNumber = (I.cliqueNum : ENat) :=
  le_antisymm (intervalGraph_colorable_cliqueNum I).chromaticNumber_le
    I.intervalGraph.cliqueNum_le_chromaticNumber

end IntervalColouring

end Papers.arxiv_2208_14304
