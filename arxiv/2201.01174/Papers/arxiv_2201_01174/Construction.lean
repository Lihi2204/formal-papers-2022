module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mueller Graf, Daniel Lemire, "Binary
   Fuse Filters: Fast and Smaller Than Xor Filters", arXiv:2201.01174,
   https://arxiv.org/abs/2201.01174, DOI: https://doi.org/10.1145/3510449. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01174.Defs
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Binary Fuse Filters: Algorithm 1 Construction, Peeling, and Soundness

This module formalizes Algorithm 1 (, `main.tex`, lines 304–336) and its
practical counter-and-XOR-mask implementation (lines 292–295) in full generality for `r`-wise binary
fuse filters (instantiated explicitly to `r = 3` and `r = 4`):

* `sortByStartSegment`: linear-time bucket partial sort of input keys by starting segment
  (lines 284, 314), proved to be a permutation sorted monotonically by `startSeg`.
* `peelLoop` and `peel`: computable, terminating peeling procedure with linear step-count bound
  `peelSteps h S ≤ cfg.arrayLength + cfg.arity * S.card` (lines 317–326).
* `peel_remaining_eq_maximal_twoCore` and `peel_succeeds_iff`: exact characterization showing that
  Algorithm 1 succeeds (`P.length = S.card`) iff `IsPeelable h S` (empty 2-core) iff there exists
  a valid peeling order `IsPeelingOrder h S order` (lines 217–225, 326).
* `initXorSlots`, `peelXorLoop`, and `peelWithXorSlots_eq_peel`: exact trace equivalence between
  the set-based Algorithm 1 and the counter-and-XOR-mask implementation over `LawfulXor` keys
  (lines 292–295).
* `assignStep`, `assignTable`, `buildFilter`, and `buildFilter_no_false_negatives`: reverse
  back-substitution assignment preserving the write-once / read-never-modified invariant and
  guaranteeing zero false negatives (`bf.query x = true` for all `x ∈ S`) for arbitrary `r`-wise,
  3-wise, and 4-wise binary fuse filters (lines 230–233, 248, 330–334).
-/

public section

namespace Papers.arxiv_2201_01174

/-! ### Computable Singleton Extraction for Finite Sets -/

/-- Computably extract the unique element of a singleton `Finset U`, returning `none` if the
cardinality is not `1`. -/
@[expose] def singletonOption {U : Type*} (s : Finset U) : Option U :=
  Quot.liftOn s.val
    (fun l ↦ match l with | [a] => some a | _ => none)
    (fun l₁ l₂ hperm ↦ by
      cases l₁ with
      | nil =>
        have hlen := hperm.length_eq
        cases l₂ with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons a t₁ =>
        cases t₁ with
        | nil =>
          have hlen : l₂.length = 1 := hperm.length_eq.symm
          cases l₂ with
          | nil => simp at hlen
          | cons b t₂ =>
            cases t₂ with
            | nil =>
              have ha : a ∈ [b] := hperm.subset (List.mem_cons_self ..)
              simp only [List.mem_singleton] at ha
              subst ha
              rfl
            | cons _ _ => simp at hlen
        | cons _ _ =>
          have hlen : 2 ≤ l₂.length := by
            rw [← hperm.length_eq]
            simp
          cases l₂ with
          | nil => simp at hlen
          | cons _ t₂ =>
            cases t₂ with
            | nil => simp at hlen
            | cons _ _ => rfl)

/-- `singletonOption s = some x` iff `s = {x}`. -/
theorem singletonOption_eq_some_iff {U : Type*} (s : Finset U) (x : U) :
    singletonOption s = some x ↔ s = {x} := by
  rcases s with ⟨val, nodup⟩
  refine Quot.inductionOn val (fun l ↦ ?_) nodup
  intro _
  cases l with
  | nil =>
    constructor
    · intro h
      change none = some x at h
      cases h
    · intro h
      have hlen := congrArg Finset.card h
      simp at hlen
  | cons a t =>
    cases t with
    | nil =>
      constructor
      · intro h
        simp only [singletonOption, Option.some.injEq] at h
        subst h
        ext y
        simp
      · intro h
        have ha : a ∈ ({x} : Finset U) := by
          rw [← h]
          exact List.mem_cons_self ..
        simp only [Finset.mem_singleton] at ha
        subst ha
        rfl
    | cons b t' =>
      constructor
      · intro h; simp [singletonOption] at h
      · intro h
        have hlen := congrArg Finset.card h
        simp at hlen

/-- `singletonOption s = none` iff `s.card ≠ 1`. -/
theorem singletonOption_eq_none_iff {U : Type*} (s : Finset U) :
    singletonOption s = none ↔ s.card ≠ 1 := by
  cases hopt : singletonOption s with
  | none =>
    simp only [true_iff]
    intro h1
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hs : singletonOption ({x} : Finset U) = some x :=
      (singletonOption_eq_some_iff {x} x).mpr rfl
    rw [hs] at hopt
    cases hopt
  | some x =>
    simp only [reduceCtorEq, false_iff, not_not]
    have hs : s = {x} := (singletonOption_eq_some_iff s x).mp hopt
    rw [hs, Finset.card_singleton]

/-- Computably extract the unique element of a singleton `Finset U` given `s.card = 1`. -/
@[expose] def singletonElem {U : Type*} (s : Finset U) (h : s.card = 1) : U :=
  (singletonOption s).get (by
    cases hopt : singletonOption s with
    | none => exact absurd h ((singletonOption_eq_none_iff s).mp hopt)
    | some _ => rfl)

/-- A singleton `Finset U` equals `{singletonElem s h}`. -/
theorem eq_singleton_singletonElem {U : Type*} (s : Finset U) (h : s.card = 1) :
    s = {singletonElem s h} := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hopt : singletonOption s = some x := (singletonOption_eq_some_iff s x).mpr hx
  simp only [singletonElem, hopt, Option.get_some]
  exact hx

/-- The extracted element of a singleton `Finset U` belongs to `s`. -/
theorem singletonElem_mem {U : Type*} (s : Finset U) (h : s.card = 1) :
    singletonElem s h ∈ s := by
  have hEq : s = {singletonElem s h} := eq_singleton_singletonElem s h
  exact Finset.mem_of_subset hEq.superset (Finset.mem_singleton_self _)

/-! ### Step 1: Partial Sort by Starting Segment (`main.tex`, lines 284, 314) -/

/-- Bucket-sort a list of keys by their starting segment index `h.startSeg x` (`main.tex`,
lines 284, 314). -/
@[expose] def sortByStartSegment {cfg : FuseConfig} {U : Type*}
    (h : FuseHash cfg U) (keys : List U) : List U :=
  (List.finRange cfg.startSegmentCount).flatMap
    (fun s ↦ keys.filter (fun x ↦ h.startSeg x == s))

/-- Helper: flattening disjoint `Fin`-indexed filter buckets over a prefix of `List.finRange`
permutes the union of those buckets. -/
private theorem flatMap_filter_perm {m : ℕ} {U : Type*} (f : U → Fin m) :
    ∀ (l : List (Fin m)), l.Nodup → ∀ (keys : List U),
      (l.flatMap (fun s ↦ keys.filter (fun x ↦ f x == s))).Perm
        (keys.filter (fun x ↦ decide (f x ∈ l))) := by
  intro l hnd
  induction l with
  | nil =>
    intro keys
    simp
  | cons a t ih =>
    intro keys
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    have hsplit : (keys.filter (fun x ↦ decide (f x ∈ a :: t))).Perm
        (keys.filter (fun x ↦ f x == a) ++ keys.filter (fun x ↦ decide (f x ∈ t))) := by
      induction keys with
      | nil => simp
      | cons k ks ihk =>
        by_cases hka : f k = a
        · simp only [List.filter_cons, hka, List.mem_cons_self, decide_true, beq_self_eq_true,
            hnd.1, decide_false, ↓reduceIte, List.cons_append]
          exact ihk.cons k
        · by_cases hkt : f k ∈ t
          · have hmem : f k ∈ a :: t := List.mem_cons_of_mem a hkt
            have hbeq : (f k == a) = false := beq_false_of_ne hka
            simp only [List.filter_cons, hmem, decide_true, hbeq, hkt]
            exact (ihk.cons k).trans List.perm_middle.symm
          · have hmem : f k ∉ a :: t := by
              intro hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hka rfl
              · exact hkt hm'
            have hbeq : (f k == a) = false := beq_false_of_ne hka
            simp only [List.filter_cons, hmem, decide_false, hbeq, hkt]
            exact ihk
    exact ((List.Perm.refl _).append (ih hnd.2 keys)).trans hsplit.symm

/-- `sortByStartSegment` is an exact permutation of the input key list. -/
theorem sortByStartSegment_perm {cfg : FuseConfig} {U : Type*}
    (h : FuseHash cfg U) (keys : List U) :
    (sortByStartSegment h keys).Perm keys := by
  have hperm := flatMap_filter_perm h.startSeg (List.finRange cfg.startSegmentCount)
    (List.nodup_finRange _) keys
  have hall : keys.filter (fun x ↦ decide (h.startSeg x ∈ List.finRange cfg.startSegmentCount)) =
      keys := by
    apply List.filter_eq_self.mpr
    intro x _
    simp [List.mem_finRange]
  rw [hall] at hperm
  exact hperm

/-- `sortByStartSegment` orders keys monotonically by their starting segment index (`main.tex`,
line 314). -/
theorem sortByStartSegment_sorted {cfg : FuseConfig} {U : Type*}
    (h : FuseHash cfg U) (keys : List U) :
    (sortByStartSegment h keys).Pairwise (fun x y ↦ (h.startSeg x).val ≤ (h.startSeg y).val) := by
  dsimp only [sortByStartSegment]
  have hpwFin : (List.finRange cfg.startSegmentCount).Pairwise (fun a b ↦ a.val ≤ b.val) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_finRange]
    exact Nat.le_of_lt hij
  have hgen : ∀ (l : List (Fin cfg.startSegmentCount)),
      l.Pairwise (fun a b ↦ a.val ≤ b.val) →
      (l.flatMap (fun s ↦ keys.filter (fun x ↦ h.startSeg x == s))).Pairwise
        (fun x y ↦ (h.startSeg x).val ≤ (h.startSeg y).val) := by
    intro l hpw
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hpw
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih hpw.2, ?_⟩
      · refine List.Pairwise.imp_of_mem (R := fun _ _ ↦ True) ?_
          (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ trivial)
        intro x y hx hy _
        have hx' : h.startSeg x = a := by simpa using (List.mem_filter.mp hx).2
        have hy' : h.startSeg y = a := by simpa using (List.mem_filter.mp hy).2
        rw [hx', hy']
      · intro x hx y hy
        have hx' : h.startSeg x = a := by simpa using (List.mem_filter.mp hx).2
        rw [List.mem_flatMap] at hy
        obtain ⟨b, hbt, hyb⟩ := hy
        have hy' : h.startSeg y = b := by simpa using (List.mem_filter.mp hyb).2
        rw [hx', hy']
        exact hpw.1 b hbt
  exact hgen _ hpwFin

/-! ### Step 2: Peeling Algorithm, Linear Step Bound, and 2-Core Equivalence -/

/-- Initialize the singleton stack `Q` by scanning array locations `0, …, M - 1` in order
(`main.tex`, lines 286, 317). -/
@[expose] def initQueue {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U) (S : Finset U) :
    List (Fin cfg.arrayLength) :=
  (List.finRange cfg.arrayLength).foldl
    (fun q i ↦ if (incidentSet h S i).card == 1 then i :: q else q) []

/-- Length of `initQueue` is at most `cfg.arrayLength`. -/
theorem length_initQueue_le {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U) (S : Finset U) :
    (initQueue h S).length ≤ cfg.arrayLength := by
  dsimp only [initQueue]
  have hgen : ∀ (l : List (Fin cfg.arrayLength)) (acc : List (Fin cfg.arrayLength)),
      (l.foldl (fun q i ↦ if (incidentSet h S i).card == 1 then i :: q else q) acc).length ≤
        acc.length + l.length := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      rw [List.foldl_cons]
      split_ifs
      · calc
          _ ≤ (a :: acc).length + t.length := ih (a :: acc)
          _ = acc.length + (a :: t).length := by simp; omega
      · calc
          _ ≤ acc.length + t.length := ih acc
          _ ≤ acc.length + (a :: t).length := by simp
  have h0 := hgen (List.finRange cfg.arrayLength) []
  simpa only [List.length_nil, Nat.zero_add, List.length_finRange] using h0

/-- Every singleton location of `S` is placed on `initQueue h S`. -/
theorem mem_initQueue_of_card_eq_one {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U)
    (S : Finset U) {i : Fin cfg.arrayLength} (hi : (incidentSet h S i).card = 1) :
    i ∈ initQueue h S := by
  dsimp only [initQueue]
  have hgen : ∀ (l : List (Fin cfg.arrayLength)) (acc : List (Fin cfg.arrayLength)),
      (i ∈ acc ∨ i ∈ l) →
      i ∈ l.foldl (fun q j ↦ if (incidentSet h S j).card == 1 then j :: q else q) acc := by
    intro l
    induction l with
    | nil =>
      intro acc hmem
      rcases hmem with hacc | hl
      · exact hacc
      · cases hl
    | cons a t ih =>
      intro acc hmem
      rw [List.foldl_cons]
      apply ih
      rcases hmem with hacc | hcons
      · left
        split_ifs
        · exact List.mem_cons_of_mem a hacc
        · exact hacc
      · rcases List.mem_cons.mp hcons with rfl | ht
        · left
          simp only [hi, beq_self_eq_true, ↓reduceIte, List.mem_cons_self]
        · right
          exact ht
  exact hgen (List.finRange cfg.arrayLength) [] (Or.inr (List.mem_finRange i))

/-- Helper: updating the singleton queue `Q'` after erasing `x` from `R` pushes newly-singleton
locations among `h.loc j x` (`main.tex`, line 323). -/
@[expose] def pushNewSingletons {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U)
    (R' : Finset U) (x : U) (Q' : List (Fin cfg.arrayLength)) : List (Fin cfg.arrayLength) :=
  (List.finRange cfg.arity).foldl
    (fun q j ↦
      let loc := h.loc j x
      if (incidentSet h R' loc).card == 1 then loc :: q else q)
    Q'

/-- Every element already in `Q'` remains in `pushNewSingletons h R' x Q'`. -/
private theorem mem_pushNewSingletons_of_mem {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U)
    (R' : Finset U) (x : U) (Q' : List (Fin cfg.arrayLength)) {k : Fin cfg.arrayLength}
    (hk : k ∈ Q') :
    k ∈ pushNewSingletons h R' x Q' := by
  dsimp only [pushNewSingletons]
  have hgen : ∀ (l : List (Fin cfg.arity)) (acc : List (Fin cfg.arrayLength)),
      k ∈ acc →
      k ∈ l.foldl (fun q j ↦
        let loc := h.loc j x
        if (incidentSet h R' loc).card == 1 then loc :: q else q) acc := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons a t ih =>
      intro acc hacc
      rw [List.foldl_cons]
      apply ih
      dsimp only
      split_ifs
      · exact List.mem_cons_of_mem _ hacc
      · exact hacc
  exact hgen _ Q' hk

/-- If `k = h.loc j x` becomes a singleton in `R'`, then `k ∈ pushNewSingletons h R' x Q'`. -/
private theorem mem_pushNewSingletons_of_loc {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U)
    (R' : Finset U) (x : U) (Q' : List (Fin cfg.arrayLength)) {j : Fin cfg.arity}
    (h1 : (incidentSet h R' (h.loc j x)).card = 1) :
    h.loc j x ∈ pushNewSingletons h R' x Q' := by
  dsimp only [pushNewSingletons]
  have hgen : ∀ (l : List (Fin cfg.arity)) (acc : List (Fin cfg.arrayLength)),
      (h.loc j x ∈ acc ∨ j ∈ l) →
      h.loc j x ∈ l.foldl (fun q j' ↦
        let loc := h.loc j' x
        if (incidentSet h R' loc).card == 1 then loc :: q else q) acc := by
    intro l
    induction l with
    | nil =>
      intro acc hm
      rcases hm with hacc | hl
      · exact hacc
      · cases hl
    | cons a t ih =>
      intro acc hm
      rw [List.foldl_cons]
      apply ih
      rcases hm with hacc | hcons
      · left
        dsimp only
        split_ifs
        · exact List.mem_cons_of_mem _ hacc
        · exact hacc
      · rcases List.mem_cons.mp hcons with rfl | ht
        · left
          dsimp only
          simp only [h1, beq_self_eq_true, ↓reduceIte, List.mem_cons_self]
        · right
          exact ht
  exact hgen _ Q' (Or.inr (List.mem_finRange j))

/-- Length bound on `pushNewSingletons`: when one of `h.loc j x` is empty in `R'` (namely the
peeled location `i`), at most `cfg.arity - 1` locations are pushed onto `Q'`. -/
private theorem length_pushNewSingletons_le {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U)
    (R' : Finset U) (x : U) (Q' : List (Fin cfg.arrayLength)) {j₀ : Fin cfg.arity}
    (hj₀ : (incidentSet h R' (h.loc j₀ x)).card ≠ 1) :
    (pushNewSingletons h R' x Q').length ≤ Q'.length + (cfg.arity - 1) := by
  dsimp only [pushNewSingletons]
  have hgen : ∀ (l : List (Fin cfg.arity)) (acc : List (Fin cfg.arrayLength)),
      (l.foldl (fun q j ↦
        let loc := h.loc j x
        if (incidentSet h R' loc).card == 1 then loc :: q else q) acc).length ≤
        acc.length + (if j₀ ∈ l then l.length - 1 else l.length) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a t ih =>
      intro acc
      rw [List.foldl_cons]
      dsimp only
      by_cases ha : a = j₀
      · subst ha
        have hbeq : ((incidentSet h R' (h.loc a x)).card == 1) = false := beq_false_of_ne hj₀
        have hih := ih acc
        dsimp only at hih ⊢
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons, true_or, List.length_cons,
          Nat.add_sub_cancel]
        split_ifs at hih <;> omega
      · have hmem : (j₀ ∈ a :: t) ↔ (j₀ ∈ t) := by
          simp only [List.mem_cons, Ne.symm ha, false_or]
        by_cases h1 : ((incidentSet h R' (h.loc a x)).card == 1) = true
        · have hih := ih (h.loc a x :: acc)
          dsimp only at hih ⊢
          simp only [h1, ↓reduceIte, List.length_cons, hmem] at hih ⊢
          by_cases ht : j₀ ∈ t
          · have htpos : 1 ≤ t.length := List.length_pos_of_mem ht
            simp only [ht, ↓reduceIte] at hih ⊢
            omega
          · simp only [ht, ↓reduceIte] at hih ⊢
            omega
        · have hih := ih acc
          dsimp only at hih ⊢
          have h1f : ((incidentSet h R' (h.loc a x)).card == 1) = false :=
            Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte, List.length_cons, hmem] at hih ⊢
          by_cases ht : j₀ ∈ t
          · simp only [ht, ↓reduceIte] at hih ⊢
            omega
          · simp only [ht, ↓reduceIte] at hih ⊢
            omega
  have h0 := hgen (List.finRange cfg.arity) Q'
  simpa only [List.mem_finRange, ↓reduceIte, List.length_finRange] using h0

/-- Computable peeling loop of Algorithm 1 (`main.tex`, lines 319–325). Terminates strictly on the
lexicographic measure `(R.card, Q.length)`. -/
@[expose] def peelLoop {cfg : FuseConfig} {U : Type*} [DecidableEq U] (h : FuseHash cfg U)
    (R : Finset U) (Q : List (Fin cfg.arrayLength)) (P : List (U × Fin cfg.arrayLength)) :
    Finset U × List (U × Fin cfg.arrayLength) :=
  match Q with
  | [] => (R, P)
  | i :: Q' =>
    if h1 : (incidentSet h R i).card = 1 then
      let x := singletonElem (incidentSet h R i) h1
      let R' := R.erase x
      let Q'' := pushNewSingletons h R' x Q'
      peelLoop h R' Q'' ((x, i) :: P)
    else
      peelLoop h R Q' P
termination_by (R.card, Q.length)
decreasing_by
  · have hxR : singletonElem (incidentSet h R i) h1 ∈ R :=
      ((mem_incidentSet_iff h R i _).mp (singletonElem_mem (incidentSet h R i) h1)).1
    exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem hxR)
  · exact Prod.Lex.right _ (Nat.lt_succ_self Q'.length)

private theorem peelLoop_nil {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (R : Finset U) (P : List (U × Fin cfg.arrayLength)) :
    peelLoop h R [] P = (R, P) := by
  rw [peelLoop]

private theorem peelLoop_cons_of_ne {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (R : Finset U) (i : Fin cfg.arrayLength)
    (Q' : List (Fin cfg.arrayLength)) (P : List (U × Fin cfg.arrayLength))
    (hne : (incidentSet h R i).card ≠ 1) :
    peelLoop h R (i :: Q') P = peelLoop h R Q' P := by
  rw [peelLoop]
  simp only [hne, ↓reduceDIte]

private theorem peelLoop_cons_of_eq {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (R : Finset U) (i : Fin cfg.arrayLength)
    (Q' : List (Fin cfg.arrayLength)) (P : List (U × Fin cfg.arrayLength))
    (h1 : (incidentSet h R i).card = 1) :
    peelLoop h R (i :: Q') P =
      let x := singletonElem (incidentSet h R i) h1
      peelLoop h (R.erase x) (pushNewSingletons h (R.erase x) x Q') ((x, i) :: P) := by
  rw [peelLoop]
  simp only [h1, ↓reduceDIte]

/-- Full peeling pass of Algorithm 1 (`main.tex`, lines 315–326): returns `(R, P)` where `R` is the
unpeeled remaining set and `P` is the peeling stack (most recently peeled key at head). -/
@[expose] def peel {cfg : FuseConfig} {U : Type*} [DecidableEq U] (h : FuseHash cfg U)
    (S : Finset U) : Finset U × List (U × Fin cfg.arrayLength) :=
  peelLoop h S (initQueue h S) []

/-- Exact count of while-loop iterations executed by `peelLoop`. -/
@[expose] def peelLoopSteps {cfg : FuseConfig} {U : Type*} [DecidableEq U] (h : FuseHash cfg U)
    (R : Finset U) (Q : List (Fin cfg.arrayLength)) : ℕ :=
  match Q with
  | [] => 0
  | i :: Q' =>
    if h1 : (incidentSet h R i).card = 1 then
      let x := singletonElem (incidentSet h R i) h1
      let R' := R.erase x
      let Q'' := pushNewSingletons h R' x Q'
      1 + peelLoopSteps h R' Q''
    else
      1 + peelLoopSteps h R Q'
termination_by (R.card, Q.length)
decreasing_by
  · have hxR : singletonElem (incidentSet h R i) h1 ∈ R :=
      ((mem_incidentSet_iff h R i _).mp (singletonElem_mem (incidentSet h R i) h1)).1
    exact Prod.Lex.left _ _ (Finset.card_erase_lt_of_mem hxR)
  · exact Prod.Lex.right _ (Nat.lt_succ_self Q'.length)

private theorem peelLoopSteps_cons_of_ne {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (R : Finset U) (i : Fin cfg.arrayLength)
    (Q' : List (Fin cfg.arrayLength))
    (hne : (incidentSet h R i).card ≠ 1) :
    peelLoopSteps h R (i :: Q') = 1 + peelLoopSteps h R Q' := by
  rw [peelLoopSteps]
  simp only [hne, ↓reduceDIte]

private theorem peelLoopSteps_cons_of_eq {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (R : Finset U) (i : Fin cfg.arrayLength)
    (Q' : List (Fin cfg.arrayLength))
    (h1 : (incidentSet h R i).card = 1) :
    peelLoopSteps h R (i :: Q') =
      let x := singletonElem (incidentSet h R i) h1
      1 + peelLoopSteps h (R.erase x) (pushNewSingletons h (R.erase x) x Q') := by
  rw [peelLoopSteps]
  simp only [h1, ↓reduceDIte]

/-- Total while-loop iterations executed by `peel h S`. -/
@[expose] def peelSteps {cfg : FuseConfig} {U : Type*} [DecidableEq U] (h : FuseHash cfg U)
    (S : Finset U) : ℕ :=
  peelLoopSteps h S (initQueue h S)

/-- Linear bound on `peelLoopSteps`: at most `Q.length + cfg.arity * R.card` loop iterations. -/
theorem peelLoopSteps_le {cfg : FuseConfig} {U : Type*} [DecidableEq U] (h : FuseHash cfg U)
    (R : Finset U) (Q : List (Fin cfg.arrayLength)) :
    peelLoopSteps h R Q ≤ Q.length + cfg.arity * R.card := by
  induction R, Q using peelLoopSteps.induct h with
  | case1 R =>
    simp [peelLoopSteps]
  | case2 R i Q' h1 x R' Q'' ih =>
    rw [peelLoopSteps_cons_of_eq h R i Q' h1, List.length_cons]
    have hsing : incidentSet h R i = {x} := eq_singleton_singletonElem (incidentSet h R i) h1
    have hxI : x ∈ incidentSet h R i := hsing ▸ Finset.mem_singleton_self x
    obtain ⟨hxR, j₀, hj₀⟩ := (mem_incidentSet_iff h R i x).mp hxI
    have hR'i : (incidentSet h R' (h.loc j₀ x)).card ≠ 1 := by
      rw [hj₀, show R' = R.erase x from rfl, incidentSet_erase, hsing, Finset.erase_singleton]
      simp
    have hQ'' : Q''.length ≤ Q'.length + (cfg.arity - 1) :=
      length_pushNewSingletons_le h R' x Q' hR'i
    have hcardR' : R'.card + 1 = R.card := Finset.card_erase_add_one hxR
    have harity : 1 ≤ cfg.arity := cfg.arity_pos
    have hmul : cfg.arity * R'.card + cfg.arity = cfg.arity * R.card := by
      rw [← hcardR', Nat.mul_add, Nat.mul_one]
    dsimp only [x, R', Q''] at ih hQ'' hcardR' hmul ⊢
    omega
  | case3 R i Q' hne ih =>
    rw [peelLoopSteps_cons_of_ne h R i Q' hne, List.length_cons]
    omega

/-- Linear time iteration bound for Algorithm 1's peeling phase: at most
`cfg.arrayLength + cfg.arity * S.card` loop iterations (`main.tex`, lines 284–290, 319–325). -/
theorem peelSteps_le {cfg : FuseConfig} {U : Type*} [DecidableEq U] (h : FuseHash cfg U)
    (S : Finset U) :
    peelSteps h S ≤ cfg.arrayLength + cfg.arity * S.card := by
  exact le_trans (peelLoopSteps_le h S (initQueue h S))
    (Nat.add_le_add_right (length_initQueue_le h S) _)

/-- Loop invariant for Algorithm 1's peeling phase. -/
private structure PeelInv {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (S R : Finset U) (Q : List (Fin cfg.arrayLength))
    (P : List (U × Fin cfg.arrayLength)) : Prop where
  rem_sub : R ⊆ S
  keys_nodup : (P.map Prod.fst).Nodup
  peeled_mem : ∀ p ∈ P, p.1 ∈ S ∧ p.1 ∉ R
  cover : ∀ x ∈ S, x ∈ R ∨ x ∈ P.map Prod.fst
  primary_mem : ∀ p ∈ P, ∃ j : Fin cfg.arity, h.loc j p.1 = p.2
  no_rem_hit : ∀ p ∈ P, ∀ y ∈ R, ∀ j : Fin cfg.arity, h.loc j y ≠ p.2
  order_pw : P.reverse.Pairwise (fun a b ↦ ∀ j : Fin cfg.arity, h.loc j b.1 ≠ a.2)
  queue_complete : ∀ i : Fin cfg.arrayLength, (incidentSet h R i).card = 1 → i ∈ Q

/-- Preservation of `PeelInv` across `peelLoop`, terminating with empty queue `Q = []`. -/
private theorem peelLoop_inv {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (S R : Finset U) (Q : List (Fin cfg.arrayLength))
    (P : List (U × Fin cfg.arrayLength)) (hinv : PeelInv h S R Q P) :
    PeelInv h S (peelLoop h R Q P).1 [] (peelLoop h R Q P).2 := by
  induction R, Q, P using peelLoop.induct h with
  | case1 R P =>
    simpa only [peelLoop_nil] using hinv
  | case2 R P i Q' h1 x R' Q'' ih =>
    rw [peelLoop_cons_of_eq h R i Q' P h1]
    have hsing : incidentSet h R i = {x} := eq_singleton_singletonElem (incidentSet h R i) h1
    have hxI : x ∈ incidentSet h R i := hsing ▸ Finset.mem_singleton_self x
    obtain ⟨hxR, j₀, hj₀⟩ := (mem_incidentSet_iff h R i x).mp hxI
    have hxS : x ∈ S := hinv.rem_sub hxR
    have hxNotP : x ∉ P.map Prod.fst := by
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, hpx⟩ := hmem
      exact (hinv.peeled_mem p hp).2 (hpx ▸ hxR)
    apply ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Finset.erase_subset x R).trans hinv.rem_sub
    · exact List.nodup_cons.mpr ⟨hxNotP, hinv.keys_nodup⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hxS, Finset.notMem_erase x R⟩
      · have hpm := hinv.peeled_mem p hp'
        exact ⟨hpm.1, fun hmem ↦ hpm.2 (Finset.mem_of_mem_erase hmem)⟩
    · intro y hy
      by_cases hyx : y = x
      · right; subst hyx; exact List.mem_cons_self ..
      · rcases hinv.cover y hy with hyR | hyP
        · left; exact Finset.mem_erase.mpr ⟨hyx, hyR⟩
        · right; exact List.mem_cons_of_mem x hyP
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨j₀, hj₀⟩
      · exact hinv.primary_mem p hp'
    · intro p hp y hy j hj
      rcases List.mem_cons.mp hp with rfl | hp'
      · have hyR : y ∈ R := Finset.mem_of_mem_erase hy
        have hyne : y ≠ x := Finset.ne_of_mem_erase hy
        have hyI : y ∈ incidentSet h R i := (mem_incidentSet_iff h R i y).mpr ⟨hyR, j, hj⟩
        rw [hsing, Finset.mem_singleton] at hyI
        exact hyne hyI
      · exact hinv.no_rem_hit p hp' y (Finset.mem_of_mem_erase hy) j hj
    · rw [List.reverse_cons, List.pairwise_append]
      refine ⟨hinv.order_pw, List.pairwise_singleton _ _, ?_⟩
      intro p hp q hq
      rw [List.mem_singleton] at hq
      subst hq
      rw [List.mem_reverse] at hp
      exact hinv.no_rem_hit p hp x hxR
    · intro k hk
      by_cases hhit : ∃ j : Fin cfg.arity, h.loc j x = k
      · obtain ⟨j, rfl⟩ := hhit
        exact mem_pushNewSingletons_of_loc h R' x Q' hk
      · push Not at hhit
        have hEq : incidentSet h R' k = incidentSet h R k :=
          incidentSet_erase_of_forall_ne h R hhit
        have hkR : (incidentSet h R k).card = 1 := hEq ▸ hk
        have hmem : k ∈ i :: Q' := hinv.queue_complete k hkR
        rcases List.mem_cons.mp hmem with rfl | hk'
        · exact absurd hj₀ (hhit j₀)
        · exact mem_pushNewSingletons_of_mem h R' x Q' hk'
  | case3 R P i Q' hne ih =>
    rw [peelLoop_cons_of_ne h R i Q' P hne]
    apply ih
    refine ⟨hinv.rem_sub, hinv.keys_nodup, hinv.peeled_mem, hinv.cover,
      hinv.primary_mem, hinv.no_rem_hit, hinv.order_pw, ?_⟩
    intro k hk
    have hmem : k ∈ i :: Q' := hinv.queue_complete k hk
    rcases List.mem_cons.mp hmem with rfl | hk'
    · exact absurd hk hne
    · exact hk'

/-- The initial state `(S, initQueue h S, [])` satisfies `PeelInv`. -/
private theorem peelInv_init {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (S : Finset U) :
    PeelInv h S S (initQueue h S) [] := by
  refine ⟨Finset.Subset.refl S, List.nodup_nil, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ hp; cases hp
  · intro x hx; exact Or.inl hx
  · intro _ hp; cases hp
  · intro _ hp; cases hp
  · simp
  · intro i hi; exact mem_initQueue_of_card_eq_one h S hi

/-- Conservation of key count: `R.card + P.length = S.card` after `peel h S`. -/
theorem peel_card_add_length {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (S : Finset U) :
    (peel h S).1.card + (peel h S).2.length = S.card := by
  have hinv : PeelInv h S (peel h S).1 [] (peel h S).2 :=
    peelLoop_inv h S S (initQueue h S) [] (peelInv_init h S)
  set R := (peel h S).1
  set P := (peel h S).2
  have hdisj : Disjoint R (P.map Prod.fst).toFinset := by
    rw [Finset.disjoint_left]
    intro x hxR hxP
    rw [List.mem_toFinset, List.mem_map] at hxP
    obtain ⟨p, hp, rfl⟩ := hxP
    exact (hinv.peeled_mem p hp).2 hxR
  have hunion : R ∪ (P.map Prod.fst).toFinset = S := by
    ext x
    simp only [Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro (hxR | hxP)
      · exact hinv.rem_sub hxR
      · rw [List.mem_map] at hxP
        obtain ⟨p, hp, rfl⟩ := hxP
        exact (hinv.peeled_mem p hp).1
    · exact hinv.cover x
  calc
    R.card + P.length = R.card + (P.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hinv.keys_nodup, List.length_map]
    _ = (R ∪ (P.map Prod.fst).toFinset).card := (Finset.card_union_of_disjoint hdisj).symm
    _ = S.card := by rw [hunion]

/-- After peeling terminates, no location has degree `1` in the remaining unpeeled set `R`. -/
theorem peel_remaining_no_singleton {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (S : Finset U) (i : Fin cfg.arrayLength) :
    (incidentSet h (peel h S).1 i).card ≠ 1 := by
  have hinv := peelLoop_inv h S S (initQueue h S) [] (peelInv_init h S)
  intro h1
  have hmem := hinv.queue_complete i h1
  cases hmem

/-- Every 2-core `T ⊆ S` is contained in the remaining unpeeled set `(peel h S).1`. -/
theorem subset_peel_remaining_of_isTwoCore {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) {S T : Finset U} (hTS : T ⊆ S) (hcore : IsTwoCore h T) :
    T ⊆ (peel h S).1 := by
  have hinv := peelLoop_inv h S S (initQueue h S) [] (peelInv_init h S)
  set R := (peel h S).1
  set P := (peel h S).2
  by_contra hnotSub
  have hex : ∃ p ∈ P.reverse, p.1 ∈ T := by
    rw [Finset.not_subset] at hnotSub
    obtain ⟨x, hxT, hxnotR⟩ := hnotSub
    rcases hinv.cover x (hTS hxT) with hxR | hxP
    · exact absurd hxR hxnotR
    · rw [List.mem_map] at hxP
      obtain ⟨p, hp, rfl⟩ := hxP
      exact ⟨p, List.mem_reverse.mpr hp, hxT⟩
  -- Pick the earliest key in peeling order `P.reverse` that belongs to `T`.
  have hfirst : ∀ (l : List (U × Fin cfg.arrayLength)),
      l.Pairwise (fun a b ↦ ∀ j : Fin cfg.arity, h.loc j b.1 ≠ a.2) →
      (∀ p ∈ l, ∃ j : Fin cfg.arity, h.loc j p.1 = p.2) →
      (∀ p ∈ l, ∀ y ∈ R, ∀ j : Fin cfg.arity, h.loc j y ≠ p.2) →
      (∀ x ∈ T, x ∈ R ∨ x ∈ l.map Prod.fst) →
      (∃ p ∈ l, p.1 ∈ T) → False := by
    intro l
    induction l with
    | nil => intro _ _ _ _ ⟨_, hp, _⟩; cases hp
    | cons a t ih =>
      intro hpw hpm hrem hcov hex'
      rw [List.pairwise_cons] at hpw
      by_cases haT : a.1 ∈ T
      · obtain ⟨j₀, hj₀⟩ := hpm a (List.mem_cons_self ..)
        have hge2 := hcore.two_le_card_incidentSet haT j₀
        rw [hj₀] at hge2
        have hsub : incidentSet h T a.2 ⊆ {a.1} := by
          intro y hy
          rw [Finset.mem_singleton]
          obtain ⟨hyT, jy, hjy⟩ := (mem_incidentSet_iff h T a.2 y).mp hy
          rcases hcov y hyT with hyR | hyL
          · exact absurd hjy (hrem a (List.mem_cons_self ..) y hyR jy)
          · rw [List.map_cons, List.mem_cons] at hyL
            rcases hyL with rfl | hyt
            · rfl
            · rw [List.mem_map] at hyt
              obtain ⟨b, hbt, rfl⟩ := hyt
              exact absurd hjy (hpw.1 b hbt jy)
        have hle1 : (incidentSet h T a.2).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by simp)
        omega
      · apply ih hpw.2 (fun p hp ↦ hpm p (List.mem_cons_of_mem a hp))
          (fun p hp ↦ hrem p (List.mem_cons_of_mem a hp))
        · intro x hxT
          rcases hcov x hxT with hxR | hxL
          · exact Or.inl hxR
          · rw [List.map_cons, List.mem_cons] at hxL
            rcases hxL with rfl | hxt
            · exact absurd hxT haT
            · exact Or.inr hxt
        · obtain ⟨p, hp, hpT⟩ := hex'
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact absurd hpT haT
          · exact ⟨p, hpt, hpT⟩
  have hcovT : ∀ x ∈ T, x ∈ R ∨ x ∈ P.reverse.map Prod.fst := by
    intro x hxT
    rcases hinv.cover x (hTS hxT) with hxR | hxP
    · exact Or.inl hxR
    · rw [List.map_reverse, List.mem_reverse]
      exact Or.inr hxP
  exact hfirst P.reverse hinv.order_pw
    (fun p hp ↦ hinv.primary_mem p (List.mem_reverse.mp hp))
    (fun p hp ↦ hinv.no_rem_hit p (List.mem_reverse.mp hp))
    hcovT hex

/-- When `peel h S` succeeds (`P.length = S.card`), `P.reverse` is a valid peeling order for `S`. -/
theorem isPeelingOrder_reverse_of_peel_length {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (S : Finset U) (hlen : (peel h S).2.length = S.card) :
    IsPeelingOrder h S (peel h S).2.reverse := by
  have hinv : PeelInv h S (peel h S).1 [] (peel h S).2 :=
    peelLoop_inv h S S (initQueue h S) [] (peelInv_init h S)
  have hsum := peel_card_add_length h S
  have hRempty : (peel h S).1 = ∅ := Finset.card_eq_zero.mp (by omega)
  refine ⟨?_, ?_, ?_, hinv.order_pw⟩
  · rw [List.map_reverse, List.nodup_reverse]
    exact hinv.keys_nodup
  · ext x
    rw [List.mem_toFinset, List.map_reverse, List.mem_reverse]
    constructor
    · intro hxP
      rw [List.mem_map] at hxP
      obtain ⟨p, hp, rfl⟩ := hxP
      exact (hinv.peeled_mem p hp).1
    · intro hxS
      rcases hinv.cover x hxS with hxR | hxP
      · rw [hRempty] at hxR; cases hxR
      · exact hxP
  · intro p hp
    exact hinv.primary_mem p (List.mem_reverse.mp hp)

/-- Existence of a peeling order implies absence of any nonempty 2-core. -/
theorem isPeelable_of_isPeelingOrder {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    {h : FuseHash cfg U} {S : Finset U} {order : List (U × Fin cfg.arrayLength)}
    (ho : IsPeelingOrder h S order) :
    IsPeelable h S := by
  rw [isPeelable_iff]
  intro T hTS hcore
  have hex : ∃ p ∈ order, p.1 ∈ T := by
    obtain ⟨x, hxT⟩ := hcore.nonempty
    have hxS : x ∈ S := hTS hxT
    rw [← ho.keys_toFinset, List.mem_toFinset, List.mem_map] at hxS
    obtain ⟨p, hp, rfl⟩ := hxS
    exact ⟨p, hp, hxT⟩
  have hfirst : ∀ (l : List (U × Fin cfg.arrayLength)),
      l.Pairwise (fun a b ↦ ∀ j : Fin cfg.arity, h.loc j b.1 ≠ a.2) →
      (∀ p ∈ l, ∃ j : Fin cfg.arity, h.loc j p.1 = p.2) →
      (∀ x ∈ T, x ∈ l.map Prod.fst) →
      (∃ p ∈ l, p.1 ∈ T) → False := by
    intro l
    induction l with
    | nil => intro _ _ _ ⟨_, hp, _⟩; cases hp
    | cons a t ih =>
      intro hpw hpm hcov hex'
      rw [List.pairwise_cons] at hpw
      by_cases haT : a.1 ∈ T
      · obtain ⟨j₀, hj₀⟩ := hpm a (List.mem_cons_self ..)
        have hge2 := hcore.two_le_card_incidentSet haT j₀
        rw [hj₀] at hge2
        have hsub : incidentSet h T a.2 ⊆ {a.1} := by
          intro y hy
          rw [Finset.mem_singleton]
          obtain ⟨hyT, jy, hjy⟩ := (mem_incidentSet_iff h T a.2 y).mp hy
          have hyL := hcov y hyT
          rw [List.map_cons, List.mem_cons] at hyL
          rcases hyL with rfl | hyt
          · rfl
          · rw [List.mem_map] at hyt
            obtain ⟨b, hbt, rfl⟩ := hyt
            exact absurd hjy (hpw.1 b hbt jy)
        have hle1 : (incidentSet h T a.2).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by simp)
        omega
      · apply ih hpw.2 (fun p hp ↦ hpm p (List.mem_cons_of_mem a hp))
        · intro x hxT
          have hxL := hcov x hxT
          rw [List.map_cons, List.mem_cons] at hxL
          rcases hxL with rfl | hxt
          · exact absurd hxT haT
          · exact hxt
        · obtain ⟨p, hp, hpT⟩ := hex'
          rcases List.mem_cons.mp hp with rfl | hpt
          · exact absurd hpT haT
          · exact ⟨p, hpt, hpT⟩
  have hcovT : ∀ x ∈ T, x ∈ order.map Prod.fst := by
    intro x hxT
    have hxS := hTS hxT
    rwa [← ho.keys_toFinset, List.mem_toFinset] at hxS
  exact hfirst order ho.no_later_hit ho.primary_mem hcovT hex

/-- **Characterization of Algorithm 1 Peeling Success** (`main.tex`, lines 217–225, 326):
Algorithm 1 terminates with `|P| = |S|` iff `S` has no nonempty 2-core (`IsPeelable h S`) iff
there exists a valid peeling order (`∃ order, IsPeelingOrder h S order`). -/
theorem peel_succeeds_iff {cfg : FuseConfig} {U : Type*} [DecidableEq U]
    (h : FuseHash cfg U) (S : Finset U) :
    ((peel h S).2.length = S.card ↔ IsPeelable h S) ∧
      (IsPeelable h S ↔ ∃ order, IsPeelingOrder h S order) := by
  have h12 : (peel h S).2.length = S.card → ∃ order, IsPeelingOrder h S order :=
    fun hlen ↦ ⟨(peel h S).2.reverse, isPeelingOrder_reverse_of_peel_length h S hlen⟩
  have h23 : (∃ order, IsPeelingOrder h S order) → IsPeelable h S :=
    fun ⟨_, ho⟩ ↦ isPeelable_of_isPeelingOrder ho
  have h31 : IsPeelable h S → (peel h S).2.length = S.card := by
    intro hpeel
    have hinv : PeelInv h S (peel h S).1 [] (peel h S).2 :=
      peelLoop_inv h S S (initQueue h S) [] (peelInv_init h S)
    have hsum := peel_card_add_length h S
    have hRempty : (peel h S).1 = ∅ := by
      by_contra hne
      have hnonempty : (peel h S).1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact hpeel.not_isTwoCore hinv.rem_sub
        (isTwoCore_mk hnonempty (peel_remaining_no_singleton h S))
    rw [hRempty, Finset.card_empty, Nat.zero_add] at hsum
    exact hsum
  exact ⟨⟨fun hlen ↦ h23 (h12 hlen), h31⟩, ⟨fun hp ↦ h12 (h31 hp), h23⟩⟩

/-! ### Step 2b: Counter-and-XOR-Mask Peeling Equivalence (`main.tex`, lines 292–295) -/

/-- Add key `x` to the counter-and-XOR-mask slots at all `cfg.arity` hash locations of `x`. -/
@[expose] def addKeyToXorSlots {cfg : FuseConfig} {U : Type*} [XorOp U]
    (h : FuseHash cfg U) (slots : Fin cfg.arrayLength → XorSetSlot U) (x : U) :
    Fin cfg.arrayLength → XorSetSlot U :=
  (List.finRange cfg.arity).foldl
    (fun s j ↦ Function.update s (h.loc j x) ((s (h.loc j x)).add x))
    slots

/-- Remove key `x` from the counter-and-XOR-mask slots at all `cfg.arity` hash locations of `x`. -/
@[expose] def removeKeyFromXorSlots {cfg : FuseConfig} {U : Type*} [XorOp U]
    (h : FuseHash cfg U) (slots : Fin cfg.arrayLength → XorSetSlot U) (x : U) :
    Fin cfg.arrayLength → XorSetSlot U :=
  (List.finRange cfg.arity).foldl
    (fun s j ↦ Function.update s (h.loc j x) ((s (h.loc j x)).remove x))
    slots

/-- Build the initial array of counter-and-XOR-mask slots by scanning `keys` in order
(`main.tex`, lines 292–295, 315–316). -/
@[expose] def initXorSlots {cfg : FuseConfig} {U : Type*} [XorOp U] [Zero U]
    (h : FuseHash cfg U) (keys : List U) : Fin cfg.arrayLength → XorSetSlot U :=
  keys.foldl (addKeyToXorSlots h) (fun _ ↦ XorSetSlot.empty)

/-- Initialize the singleton stack `Q` directly from counter-and-XOR-mask slots. -/
@[expose] def initQueueXor {cfg : FuseConfig} {U : Type*}
    (slots : Fin cfg.arrayLength → XorSetSlot U) : List (Fin cfg.arrayLength) :=
  (List.finRange cfg.arrayLength).foldl
    (fun q i ↦ if (slots i).isSingleton then i :: q else q) []

/-- Push newly-singleton locations of `x` onto `Q'` using counter-and-XOR-mask slots. -/
@[expose] def pushNewSingletonsXor {cfg : FuseConfig} {U : Type*} (h : FuseHash cfg U)
    (slots : Fin cfg.arrayLength → XorSetSlot U) (x : U) (Q' : List (Fin cfg.arrayLength)) :
    List (Fin cfg.arrayLength) :=
  (List.finRange cfg.arity).foldl
    (fun q j ↦
      let loc := h.loc j x
      if (slots loc).isSingleton then loc :: q else q)
    Q'

/-- Counter-and-XOR-mask peeling loop (`main.tex`, lines 292–295, 319–325), indexed by a bound
`rem` on the number of remaining unpeeled keys. -/
@[expose] def peelXorLoop {cfg : FuseConfig} {U : Type*} [XorOp U] [Zero U]
    (h : FuseHash cfg U) :
    ℕ → (Fin cfg.arrayLength → XorSetSlot U) → List (Fin cfg.arrayLength) →
      List (U × Fin cfg.arrayLength) → List (U × Fin cfg.arrayLength)
  | _, _, [], P => P
  | 0, _, _ :: _, P => P
  | rem + 1, slots, i :: Q', P =>
    if (slots i).isSingleton then
      let x := (slots i).mask
      let slots' := removeKeyFromXorSlots h slots x
      let Q'' := pushNewSingletonsXor h slots' x Q'
      peelXorLoop h rem slots' Q'' ((x, i) :: P)
    else
      peelXorLoop h (rem + 1) slots Q' P
termination_by rem _ Q _ => (rem, Q.length)
decreasing_by
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self rem)
  · exact Prod.Lex.right _ (Nat.lt_succ_self Q'.length)

/-- Full counter-and-XOR-mask peeling pass starting from a `Nodup` key list `keys`, first
partially sorted by starting segment (`main.tex`, lines 292–295, 314–325). -/
@[expose] def peelWithXorSlots {cfg : FuseConfig} {U : Type*} [XorOp U] [Zero U]
    (h : FuseHash cfg U) (keys : List U) : List (U × Fin cfg.arrayLength) :=
  let sorted := sortByStartSegment h keys
  let slots := initXorSlots h sorted
  peelXorLoop h sorted.length slots (initQueueXor slots) []

/-- Helper: folding distinct updates over `l : List (Fin cfg.arity)` updates exactly locations
`h.loc j x` for `j ∈ l`. -/
private theorem foldl_update_loc {cfg : FuseConfig} {U β : Type*} (h : FuseHash cfg U)
    (x : U) (f : β → β) :
    ∀ (l : List (Fin cfg.arity)), l.Nodup → ∀ (arr : Fin cfg.arrayLength → β)
      (i : Fin cfg.arrayLength),
      (l.foldl (fun s j ↦ Function.update s (h.loc j x) (f (s (h.loc j x)))) arr) i =
        if ∃ j ∈ l, h.loc j x = i then f (arr i) else arr i := by
  intro l hnd
  induction l with
  | nil =>
    intro arr i
    simp
  | cons a t ih =>
    intro arr i
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2]
    by_cases hia : h.loc a x = i
    · subst hia
      have hnot : ¬ ∃ j ∈ t, h.loc j x = h.loc a x := by
        rintro ⟨j, hjt, heq⟩
        exact hnd.1 (h.loc_injective x heq ▸ hjt)
      have hex : ∃ j ∈ a :: t, h.loc j x = h.loc a x := ⟨a, List.mem_cons_self .., rfl⟩
      simp only [hnot, ↓reduceIte, hex, Function.update_self]
    · have hequiv : (∃ j ∈ a :: t, h.loc j x = i) ↔ (∃ j ∈ t, h.loc j x = i) := by
        constructor
        · rintro ⟨j, hj, heq⟩
          rcases List.mem_cons.mp hj with rfl | hjt
          · exact absurd heq hia
          · exact ⟨j, hjt, heq⟩
        · rintro ⟨j, hjt, heq⟩
          exact ⟨j, List.mem_cons_of_mem a hjt, heq⟩
      rw [Function.update_of_ne (Ne.symm hia)]
      simp only [hequiv]

/-- Adding a fresh key `x ∉ R` via `addKeyToXorSlots` preserves slot representation of
`incidentSet`. -/
private theorem represents_addKeyToXorSlots {cfg : FuseConfig} {U : Type*}
    [DecidableEq U] [XorOp U] [Zero U] [LawfulXor U] (h : FuseHash cfg U)
    {slots : Fin cfg.arrayLength → XorSetSlot U} {R : Finset U}
    (hrep : ∀ i, (slots i).Represents (incidentSet h R i)) {x : U} (hx : x ∉ R) :
    ∀ i, (addKeyToXorSlots h slots x i).Represents (incidentSet h (insert x R) i) := by
  intro i
  have hval : addKeyToXorSlots h slots x i =
      if ∃ j ∈ List.finRange cfg.arity, h.loc j x = i then (slots i).add x else slots i :=
    foldl_update_loc h x (fun s : XorSetSlot U ↦ s.add x) (List.finRange cfg.arity)
      (List.nodup_finRange _) slots i
  rw [hval]
  by_cases hhit : ∃ j ∈ List.finRange cfg.arity, h.loc j x = i
  · simp only [hhit, ↓reduceIte]
    obtain ⟨j, _, hj⟩ := hhit
    have hEq : incidentSet h (insert x R) i = insert x (incidentSet h R i) := by
      ext y
      simp only [mem_incidentSet_iff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hyR, jy, hjy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyR, jy, hjy⟩
      · rintro (rfl | ⟨hyR, jy, hjy⟩)
        · exact ⟨Or.inl rfl, j, hj⟩
        · exact ⟨Or.inr hyR, jy, hjy⟩
    have hxnot : x ∉ incidentSet h R i := fun hm ↦ hx ((mem_incidentSet_iff h R i x).mp hm).1
    rw [hEq]
    exact XorSetSlot.represents_add (hrep i) hxnot
  · simp only [hhit, ↓reduceIte]
    have hEq : incidentSet h (insert x R) i = incidentSet h R i := by
      ext y
      simp only [mem_incidentSet_iff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hyR, jy, hjy⟩
        · exact absurd ⟨jy, List.mem_finRange jy, hjy⟩ hhit
        · exact ⟨hyR, jy, hjy⟩
      · rintro ⟨hyR, jy, hjy⟩
        exact ⟨Or.inr hyR, jy, hjy⟩
    rw [hEq]
    exact hrep i

/-- Removing a present key `x ∈ R` via `removeKeyFromXorSlots` preserves slot representation of
`incidentSet`. -/
private theorem represents_removeKeyFromXorSlots {cfg : FuseConfig} {U : Type*}
    [DecidableEq U] [XorOp U] [Zero U] [LawfulXor U] (h : FuseHash cfg U)
    {slots : Fin cfg.arrayLength → XorSetSlot U} {R : Finset U}
    (hrep : ∀ i, (slots i).Represents (incidentSet h R i)) {x : U} (hx : x ∈ R) :
    ∀ i, (removeKeyFromXorSlots h slots x i).Represents (incidentSet h (R.erase x) i) := by
  intro i
  have hval : removeKeyFromXorSlots h slots x i =
      if ∃ j ∈ List.finRange cfg.arity, h.loc j x = i then (slots i).remove x else slots i :=
    foldl_update_loc h x (fun s : XorSetSlot U ↦ s.remove x) (List.finRange cfg.arity)
      (List.nodup_finRange _) slots i
  rw [hval]
  by_cases hhit : ∃ j ∈ List.finRange cfg.arity, h.loc j x = i
  · simp only [hhit, ↓reduceIte]
    obtain ⟨j, _, hj⟩ := hhit
    have hxI : x ∈ incidentSet h R i := (mem_incidentSet_iff h R i x).mpr ⟨hx, j, hj⟩
    rw [incidentSet_erase]
    exact XorSetSlot.represents_remove (hrep i) hxI
  · simp only [hhit, ↓reduceIte]
    have hno : ∀ j : Fin cfg.arity, h.loc j x ≠ i := fun j hj ↦ hhit ⟨j, List.mem_finRange j, hj⟩
    rw [incidentSet_erase_of_forall_ne h R hno]
    exact hrep i

/-- `initXorSlots h keys` accurately represents `incidentSet h keys.toFinset` for any `Nodup` list
`keys` (`main.tex`, lines 292–295, 315–316). -/
theorem represents_initXorSlots {cfg : FuseConfig} {U : Type*}
    [DecidableEq U] [XorOp U] [Zero U] [LawfulXor U] (h : FuseHash cfg U)
    {keys : List U} (hnd : keys.Nodup) :
    ∀ i, (initXorSlots h keys i).Represents (incidentSet h keys.toFinset i) := by
  have hgen : ∀ (l : List U) (R : Finset U) (slots : Fin cfg.arrayLength → XorSetSlot U),
      l.Nodup → (∀ x ∈ l, x ∉ R) →
      (∀ i, (slots i).Represents (incidentSet h R i)) →
      ∀ i, (l.foldl (addKeyToXorSlots h) slots i).Represents
        (incidentSet h (R ∪ l.toFinset) i) := by
    intro l
    induction l with
    | nil =>
      intro R slots _ _ hrep i
      simpa using hrep i
    | cons a t ih =>
      intro R slots hnd' hdisj hrep i
      rw [List.nodup_cons] at hnd'
      rw [List.foldl_cons]
      have haR : a ∉ R := hdisj a (List.mem_cons_self ..)
      have hrep' := represents_addKeyToXorSlots h hrep haR
      have hdisj' : ∀ x ∈ t, x ∉ insert a R := by
        intro x hxt hxmem
        rcases Finset.mem_insert.mp hxmem with rfl | hxR
        · exact hnd'.1 hxt
        · exact hdisj x (List.mem_cons_of_mem a hxt) hxR
      have hunion : insert a R ∪ t.toFinset = R ∪ (a :: t).toFinset := by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto
      rw [← hunion]
      exact ih (insert a R) (addKeyToXorSlots h slots a) hnd'.2 hdisj' hrep' i
  have h0 := hgen keys ∅ (fun _ ↦ XorSetSlot.empty) hnd (fun _ _ ↦ Finset.notMem_empty _)
    (fun i ↦ by rw [incidentSet_empty]; exact XorSetSlot.represents_empty)
  intro i
  simpa only [initXorSlots, Finset.empty_union] using h0 i

/-- Under the slot representation invariant, `initQueueXor` equals `initQueue`. -/
private theorem initQueueXor_eq_initQueue {cfg : FuseConfig} {U : Type*} [XorOp U] [Zero U]
    [LawfulXor U] (h : FuseHash cfg U) {slots : Fin cfg.arrayLength → XorSetSlot U} {S : Finset U}
    (hrep : ∀ i, (slots i).Represents (incidentSet h S i)) :
    initQueueXor slots = initQueue h S := by
  dsimp only [initQueueXor, initQueue]
  have hfn : (fun q i ↦ if (slots i).isSingleton then i :: q else q) =
      (fun q i ↦ if (incidentSet h S i).card == 1 then i :: q else q) := by
    funext q i
    have h1 : (slots i).isSingleton = ((incidentSet h S i).card == 1) := by
      rw [XorSetSlot.isSingleton_eq_beq, (hrep i).count_eq]
    rw [h1]
  rw [hfn]

/-- Under the slot representation invariant, `pushNewSingletonsXor` equals `pushNewSingletons`. -/
private theorem pushNewSingletonsXor_eq {cfg : FuseConfig} {U : Type*} [XorOp U] [Zero U]
    [LawfulXor U] (h : FuseHash cfg U) {slots : Fin cfg.arrayLength → XorSetSlot U} {R' : Finset U}
    (hrep : ∀ i, (slots i).Represents (incidentSet h R' i))
    (x : U) (Q' : List (Fin cfg.arrayLength)) :
    pushNewSingletonsXor h slots x Q' = pushNewSingletons h R' x Q' := by
  dsimp only [pushNewSingletonsXor, pushNewSingletons]
  have hfn : (fun q j ↦
      let loc := h.loc j x
      if (slots loc).isSingleton then loc :: q else q) =
      (fun q j ↦
        let loc := h.loc j x
        if (incidentSet h R' loc).card == 1 then loc :: q else q) := by
    funext q j
    have h1 : (slots (h.loc j x)).isSingleton = ((incidentSet h R' (h.loc j x)).card == 1) := by
      rw [XorSetSlot.isSingleton_eq_beq, (hrep (h.loc j x)).count_eq]
    simp only [h1]
  rw [hfn]

/-- Loop-level equivalence between `peelXorLoop` and `peelLoop`. -/
private theorem peelXorLoop_eq_peelLoop {cfg : FuseConfig} {U : Type*}
    [DecidableEq U] [XorOp U] [Zero U] [LawfulXor U] (h : FuseHash cfg U)
    (R : Finset U) (Q : List (Fin cfg.arrayLength)) (P : List (U × Fin cfg.arrayLength))
    {rem : ℕ} {slots : Fin cfg.arrayLength → XorSetSlot U}
    (hrem : R.card ≤ rem) (hrep : ∀ i, (slots i).Represents (incidentSet h R i)) :
    peelXorLoop h rem slots Q P = (peelLoop h R Q P).2 := by
  induction R, Q, P using peelLoop.induct h generalizing rem slots with
  | case1 R P =>
    simp [peelXorLoop, peelLoop_nil]
  | case2 R P i Q' h1 x R' Q'' ih =>
    rw [peelLoop_cons_of_eq h R i Q' P h1]
    have hsing : incidentSet h R i = {x} := eq_singleton_singletonElem (incidentSet h R i) h1
    have hxI : x ∈ incidentSet h R i := hsing ▸ Finset.mem_singleton_self x
    have hxR : x ∈ R := ((mem_incidentSet_iff h R i x).mp hxI).1
    have hpos : 0 < R.card := Finset.card_pos.mpr ⟨x, hxR⟩
    cases rem with
    | zero => omega
    | succ rem' =>
      have hcount1 : (slots i).count = 1 := by
        rw [(hrep i).count_eq, hsing, Finset.card_singleton]
      have hsingBool : (slots i).isSingleton = true :=
        XorSetSlot.isSingleton_eq_true_of_count_eq_one hcount1
      have hmask : (slots i).mask = x := by
        have hEq := XorSetSlot.eq_singleton_mask_of_represents (hrep i) hcount1
        rw [hsing] at hEq
        exact (Finset.singleton_injective hEq).symm
      rw [peelXorLoop]
      simp only [hsingBool, ↓reduceIte, hmask]
      have hrep' := represents_removeKeyFromXorSlots h hrep hxR
      have hQeq : pushNewSingletonsXor h (removeKeyFromXorSlots h slots x) x Q' = Q'' :=
        pushNewSingletonsXor_eq h hrep' x Q'
      rw [hQeq]
      have hrem' : R'.card ≤ rem' := by
        have hcard : R'.card + 1 = R.card := Finset.card_erase_add_one hxR
        omega
      exact ih hrem' hrep'
  | case3 R P i Q' hne ih =>
    rw [peelLoop_cons_of_ne h R i Q' P hne]
    have hnotSing : (slots i).isSingleton = false :=
      XorSetSlot.isSingleton_eq_false_of_count_ne_one (by rw [(hrep i).count_eq]; exact hne)
    cases rem with
    | zero =>
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hrem)
      subst hR0
      have hnil : ∀ (Q₁ : List (Fin cfg.arrayLength)), (peelLoop h ∅ Q₁ P).2 = P := by
        intro Q₁
        induction Q₁ with
        | nil => simp [peelLoop_nil]
        | cons j Q₂ ihQ =>
          have hne0 : (incidentSet h ∅ j).card ≠ 1 := by
            rw [incidentSet_empty, Finset.card_empty]
            decide
          rw [peelLoop_cons_of_ne h ∅ j Q₂ P hne0]
          exact ihQ
      rw [peelXorLoop]
      exact (hnil Q').symm
    | succ rem' =>
      rw [peelXorLoop]
      simp only [hnotSing, Bool.false_eq_true, ↓reduceIte]
      exact ih hrem hrep

/-- **Exact Equivalence of Counter-and-XOR-Mask Peeling and Set-Based Peeling**
(`main.tex`, lines 292–295, 314–325): for any `Nodup` key list `keys` over a `LawfulXor` key type
(such as `BitVec 64` or `UInt64`), partially sorting by starting segment and peeling with
counter-and-XOR-mask slots yields the exact same stack `P` as the abstract set-based Algorithm 1. -/
theorem peelWithXorSlots_eq_peel {cfg : FuseConfig} {U : Type*}
    [DecidableEq U] [XorOp U] [Zero U] [LawfulXor U] (h : FuseHash cfg U)
    {keys : List U} (hnd : keys.Nodup) :
    peelWithXorSlots h keys = (peel h keys.toFinset).2 := by
  dsimp only [peelWithXorSlots, peel]
  have hperm := sortByStartSegment_perm h keys
  have hndSorted : (sortByStartSegment h keys).Nodup := hperm.nodup_iff.mpr hnd
  have hfinEq : (sortByStartSegment h keys).toFinset = keys.toFinset := by
    ext x
    simp only [List.mem_toFinset, hperm.mem_iff]
  have hrep := represents_initXorSlots h hndSorted
  rw [hfinEq] at hrep
  rw [initQueueXor_eq_initQueue h hrep]
  have hlen : keys.toFinset.card ≤ (sortByStartSegment h keys).length := by
    rw [hperm.length_eq, List.toFinset_card_of_nodup hnd]
  exact peelXorLoop_eq_peelLoop h keys.toFinset (initQueue h keys.toFinset) [] hlen hrep

/-! ### Step 3: Back-Substitution & Zero-False-Negative Soundness (`main.tex`, lines 330–334) -/

/-- Single reverse-assignment step (`main.tex`, line 332):
`H[i] ← H[h_0(x)] xor … xor H[h_{r-1}(x)] xor F(x)`. -/
@[expose] def assignStep {cfg : FuseConfig} {U : Type*} {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k)
    (H : Fin cfg.arrayLength → BitVec k) (xi : U × Fin cfg.arrayLength) :
    Fin cfg.arrayLength → BitVec k :=
  Function.update H xi.2 (xorAt h H xi.1 ^^^ F xi.1)

/-- Evaluating `assignStep` at the updated primary location `xi.2`. -/
theorem assignStep_self {cfg : FuseConfig} {U : Type*} {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k) (H : Fin cfg.arrayLength → BitVec k)
    (xi : U × Fin cfg.arrayLength) :
    assignStep h F H xi xi.2 = xorAt h H xi.1 ^^^ F xi.1 :=
  Function.update_self xi.2 _ H

/-- Evaluating `assignStep` at any location `j ≠ xi.2` leaves `H j` unchanged. -/
theorem assignStep_of_ne {cfg : FuseConfig} {U : Type*} {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k) (H : Fin cfg.arrayLength → BitVec k)
    (xi : U × Fin cfg.arrayLength) {j : Fin cfg.arrayLength} (hne : j ≠ xi.2) :
    assignStep h F H xi j = H j :=
  Function.update_of_ne hne _ H

/-- Reverse back-substitution loop (`main.tex`, lines 330–334), folding `assignStep` over the stack
`P` starting from the all-zero array `H = 0`. -/
@[expose] def assignTable {cfg : FuseConfig} {U : Type*} {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k) (P : List (U × Fin cfg.arrayLength)) :
    Fin cfg.arrayLength → BitVec k :=
  P.foldl (assignStep h F) (fun _ ↦ 0#k)

/-- Complete Algorithm 1 filter construction (`main.tex`, lines 304–336): runs peeling on `S`; if
all `|S|` keys are peeled, populates `H` via back-substitution and returns the constructed
`BinaryFuseFilter`. -/
@[expose] def buildFilter {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k) (S : Finset U) :
    Option (BinaryFuseFilter cfg U k) :=
  let res := peel h S
  if res.2.length = S.card then
    some ⟨h, F, assignTable h F res.2⟩
  else
    none

/-- Back-substitution invariant: processing a stack `P` whose reverse is in peeling order writes
only to locations in `P.map Prod.snd`, preserves all other slots, and satisfies
`xorAt h H_final x = F x` for every `(x, i) ∈ P`. -/
theorem foldl_assignStep_spec {cfg : FuseConfig} {U : Type*} {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k) :
    ∀ (P : List (U × Fin cfg.arrayLength)) (H₀ : Fin cfg.arrayLength → BitVec k),
      (∀ p ∈ P, ∃ j : Fin cfg.arity, h.loc j p.1 = p.2) →
      P.Pairwise (fun a b ↦ ∀ j : Fin cfg.arity, h.loc j a.1 ≠ b.2) →
      (∀ p ∈ P, H₀ p.2 = 0#k) →
      (∀ loc, loc ∉ P.map Prod.snd → P.foldl (assignStep h F) H₀ loc = H₀ loc) ∧
        (∀ p ∈ P, xorAt h (P.foldl (assignStep h F) H₀) p.1 = F p.1) := by
  intro P
  induction P with
  | nil =>
    intro H₀ _ _ _
    exact ⟨fun _ _ ↦ rfl, fun _ hp ↦ by cases hp⟩
  | cons a rest ih =>
    intro H₀ hpm hpw hzero
    rw [List.pairwise_cons] at hpw
    rw [List.foldl_cons]
    set H₁ := assignStep h F H₀ a
    obtain ⟨j₀, hj₀⟩ := hpm a (List.mem_cons_self ..)
    have hH₀a : H₀ a.2 = 0#k := hzero a (List.mem_cons_self ..)
    have hH₁zero : ∀ p ∈ rest, H₁ p.2 = 0#k := by
      intro p hp
      have hne : p.2 ≠ a.2 := fun hEq ↦ hpw.1 p hp j₀ (hj₀.trans hEq.symm)
      dsimp only [H₁, assignStep]
      rw [Function.update_of_ne hne]
      exact hzero p (List.mem_cons_of_mem a hp)
    have ⟨hpres, hevalRest⟩ := ih H₁
      (fun p hp ↦ hpm p (List.mem_cons_of_mem a hp))
      hpw.2
      hH₁zero
    constructor
    · intro loc hloc
      rw [List.map_cons, List.mem_cons, not_or] at hloc
      rw [hpres loc hloc.2]
      dsimp only [H₁, assignStep]
      exact Function.update_of_ne hloc.1 _ H₀
    · intro p hp
      rcases List.mem_cons.mp hp with hpa | hprest
      · subst hpa
        -- Every `h.loc j p.1` is untouched by `rest`, so `H_final` agrees with `H₁` there.
        have hagree : ∀ j : Fin cfg.arity,
            rest.foldl (assignStep h F) H₁ (h.loc j p.1) = H₁ (h.loc j p.1) := by
          intro j
          apply hpres
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨b, hbrest, hEq⟩ := hmem
          exact hpw.1 b hbrest j hEq.symm
        have hxorFinal : xorAt h (rest.foldl (assignStep h F) H₁) p.1 = xorAt h H₁ p.1 :=
          xorAt_congr hagree
        rw [hxorFinal]
        dsimp only [H₁, assignStep]
        rw [← hj₀, xorAt_update_of_eq, hj₀, hH₀a, BitVec.xor_zero]
        exact xor_cancel_left (xorAt h H₀ p.1) (F p.1)
      · exact hevalRest p hprest

/-- Unassigned ("wasted") array locations remain `0#k` after back-substitution (`main.tex`,
line 187). -/
theorem assignTable_zero_of_notMem {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    {h : FuseHash cfg U} {S : Finset U} {P : List (U × Fin cfg.arrayLength)}
    (ho : IsPeelingOrder h S P.reverse) (F : U → BitVec k)
    {loc : Fin cfg.arrayLength} (hloc : loc ∉ P.map Prod.snd) :
    assignTable h F P loc = 0#k := by
  have hpw : P.Pairwise (fun a b ↦ ∀ j : Fin cfg.arity, h.loc j a.1 ≠ b.2) := by
    have hrev := List.pairwise_reverse.mp ho.no_later_hit
    simpa only [List.reverse_reverse] using hrev
  have hpm : ∀ p ∈ P, ∃ j : Fin cfg.arity, h.loc j p.1 = p.2 :=
    fun p hp ↦ ho.primary_mem p (List.mem_reverse.mpr hp)
  exact (foldl_assignStep_spec h F P (fun _ ↦ 0#k) hpm hpw (fun _ _ ↦ rfl)).1 loc hloc

/-- For any valid peeling order `P.reverse`, back-substitution computes an exact fingerprint map:
`xorAt h (assignTable h F P) x = F x` for every `x ∈ S` (`main.tex`, lines 230–233, 330–334). -/
theorem assignTable_eval_eq {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    {h : FuseHash cfg U} {S : Finset U} {P : List (U × Fin cfg.arrayLength)}
    (ho : IsPeelingOrder h S P.reverse) (F : U → BitVec k) {x : U} (hx : x ∈ S) :
    xorAt h (assignTable h F P) x = F x := by
  have hpw : P.Pairwise (fun a b ↦ ∀ j : Fin cfg.arity, h.loc j a.1 ≠ b.2) := by
    have hrev := List.pairwise_reverse.mp ho.no_later_hit
    simpa only [List.reverse_reverse] using hrev
  have hpm : ∀ p ∈ P, ∃ j : Fin cfg.arity, h.loc j p.1 = p.2 :=
    fun p hp ↦ ho.primary_mem p (List.mem_reverse.mpr hp)
  have hxmem : x ∈ P.map Prod.fst := by
    rw [← ho.keys_toFinset, List.mem_toFinset, List.map_reverse, List.mem_reverse] at hx
    exact hx
  rw [List.mem_map] at hxmem
  obtain ⟨p, hp, rfl⟩ := hxmem
  exact (foldl_assignStep_spec h F P (fun _ ↦ 0#k) hpm hpw (fun _ _ ↦ rfl)).2 p hp

/-- Algorithm 1 (`buildFilter`) succeeds iff `S` is peelable (empty 2-core). -/
theorem buildFilter_isSome_iff {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    (h : FuseHash cfg U) (F : U → BitVec k) (S : Finset U) :
    (buildFilter h F S).isSome ↔ IsPeelable h S := by
  dsimp only [buildFilter]
  split_ifs with hlen
  · simp only [Option.isSome_some, true_iff]
    exact (peel_succeeds_iff h S).1.mp hlen
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hp
    exact hlen ((peel_succeeds_iff h S).1.mpr hp)

/-- When `S` is peelable under `h`, `buildFilter h F S` returns the constructed filter directly. -/
theorem buildFilter_eq_some_of_isPeelable {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    {h : FuseHash cfg U} {S : Finset U} (hpeel : IsPeelable h S) (F : U → BitVec k) :
    buildFilter h F S = some ⟨h, F, assignTable h F (peel h S).2⟩ := by
  have hlen : (peel h S).2.length = S.card := (peel_succeeds_iff h S).1.mpr hpeel
  dsimp only [buildFilter]
  simp only [hlen, ↓reduceIte]

/-- A filter produced by `buildFilter h F S` retains hash family `h`. -/
theorem buildFilter_hash_eq {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    {h : FuseHash cfg U} {F : U → BitVec k} {S : Finset U} {bf : BinaryFuseFilter cfg U k}
    (hbuild : buildFilter h F S = some bf) :
    bf.hash = h := by
  dsimp only [buildFilter] at hbuild
  split_ifs at hbuild
  cases hbuild
  rfl

/-- A filter produced by `buildFilter h F S` retains fingerprint function `F`. -/
theorem buildFilter_fingerprint_eq {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    {h : FuseHash cfg U} {F : U → BitVec k} {S : Finset U} {bf : BinaryFuseFilter cfg U k}
    (hbuild : buildFilter h F S = some bf) :
    bf.fingerprint = F := by
  dsimp only [buildFilter] at hbuild
  split_ifs at hbuild
  cases hbuild
  rfl

/-- **Zero False Negatives for Binary Fuse Filters** (`main.tex`, lines 176, 231, 233, 304–336):
whenever Algorithm 1 succeeds and produces `bf`, every key `x ∈ S` recovers its exact fingerprint
`bf.eval x = F x` and therefore passes the membership test `bf.query x = true`. -/
theorem buildFilter_no_false_negatives {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    {h : FuseHash cfg U} {F : U → BitVec k} {S : Finset U} {bf : BinaryFuseFilter cfg U k}
    (hbuild : buildFilter h F S = some bf) {x : U} (hx : x ∈ S) :
    bf.eval x = F x ∧ bf.query x = true := by
  dsimp only [buildFilter] at hbuild
  split_ifs at hbuild with hlen
  cases hbuild
  have ho : IsPeelingOrder h S (peel h S).2.reverse :=
    isPeelingOrder_reverse_of_peel_length h S hlen
  have heval : xorAt h (assignTable h F (peel h S).2) x = F x :=
    assignTable_eval_eq ho F hx
  exact ⟨heval, (BinaryFuseFilter.query_eq_true_iff _ x).mpr heval⟩

/-- Explicit 3-wise soundness theorem (`main.tex`, Algorithm 1, lines 233, 304–336):
for any 3-wise binary fuse filter constructed by `buildFilter`, every `x ∈ S` satisfies
`H[h₀(x)] ^^^ H[h₁(x)] ^^^ H[h₂(x)] = F x`. -/
theorem buildFilter_three_wise_sound {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    (h3 : cfg.arity = 3) {h : FuseHash cfg U} {F : U → BitVec k} {S : Finset U}
    {bf : BinaryFuseFilter cfg U k} (hbuild : buildFilter h F S = some bf) {x : U} (hx : x ∈ S) :
    bf.table (bf.hash.loc ⟨0, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨1, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨2, by omega⟩ x) = F x := by
  rw [← bf.eval_three h3 x]
  exact (buildFilter_no_false_negatives hbuild hx).1

/-- Explicit 4-wise soundness theorem (`main.tex`, lines 248–249):
for any 4-wise binary fuse filter constructed by `buildFilter`, every `x ∈ S` satisfies
`H[h₀(x)] ^^^ H[h₁(x)] ^^^ H[h₂(x)] ^^^ H[h₃(x)] = F x`. -/
theorem buildFilter_four_wise_sound {cfg : FuseConfig} {U : Type*} [DecidableEq U] {k : ℕ}
    (h4 : cfg.arity = 4) {h : FuseHash cfg U} {F : U → BitVec k} {S : Finset U}
    {bf : BinaryFuseFilter cfg U k} (hbuild : buildFilter h F S = some bf) {x : U} (hx : x ∈ S) :
    bf.table (bf.hash.loc ⟨0, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨1, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨2, by omega⟩ x) ^^^
      bf.table (bf.hash.loc ⟨3, by omega⟩ x) = F x := by
  rw [← bf.eval_four h4 x]
  exact (buildFilter_no_false_negatives hbuild hx).1

end Papers.arxiv_2201_01174
