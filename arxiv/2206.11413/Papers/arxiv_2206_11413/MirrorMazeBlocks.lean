module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Reflections in an
   octagonal mirror maze", arXiv:2206.11413, https://arxiv.org/abs/2206.11413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11413.MirrorMazeRayShooter
public import Papers.arxiv_2206_11413.PartialIETAlgorithm
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Contiguous `D4` Block Layout and Partial IET Band Construction (Lemma 6 Blocks)

This module implements the contiguous slot layout and `O(n²)` band builder converting an octagonal
mirror maze into partial integer IET bands on `[0, M)` with at most `24 n + 9` bands and range
`M ≤ 1 + 32 n N²`:

* `D4` block indexing (`D4.toNat`, `blockBase`, `mazeTotalRange`), disjointness (`block_disjoint`),
  and bijective slot decoding (`SlotState`, `decodeSlot`).
* Critical points (`critPoints`), sorted deduplicated split coordinates (`sortDedupInt`),
  gap partitioning (`gapIntervals`), and backward-ray split pairs (`dirSplitPairs`).
* Band construction (`bandForGap`, `bandsForSegDir`, `bandsForDir`, `startBand`,
  `mazeToPartialIETBands`) together with the band-count and range upper bounds
  (`mazeToPartialIETBands_length_le`, `mazeTotalRange_le`).

## Main definitions

* `Papers.arxiv_2206_11413.blockBase`, `mazeTotalRange`: contiguous slot layout on `[0, M)`.
* `Papers.arxiv_2206_11413.SlotState`, `decodeSlot`: decoding slots `0 ≤ u < M` back to
  ray origins and `D4` orientations.
* `Papers.arxiv_2206_11413.dirSplitPairs`, `gapIntervals`, `mazeToPartialIETBands`:
  the `O(n²)` partial IET band builder.

## Main results

* `Papers.arxiv_2206_11413.block_disjoint`, `decodeSlot_block`: disjointness and decoding of
  segment-orientation blocks.
* `Papers.arxiv_2206_11413.mazeToPartialIETBands_length_le`: at most `24 n + 9` bands.
* `Papers.arxiv_2206_11413.mazeTotalRange_le`: range length `M ≤ 1 + 32 n N²`.
-/

namespace Papers.arxiv_2206_11413

public section

/-! ### `D4` Indexing and Contiguous Block Layout -/

/-- Canonical index `0..7` of an element `g ∈ D4` matching `D4.all`. -/
@[expose] def D4.toNat (g : D4) : ℕ :=
  (if g.swap then 4 else 0) + (if g.negX then 2 else 0) + (if g.negY then 1 else 0)

theorem D4.toNat_lt (g : D4) : g.toNat < 8 := by
  rcases g with ⟨s, x, y⟩; cases s <;> cases x <;> cases y <;> decide

theorem D4.all_getElem_toNat (g : D4) :
    D4.all[g.toNat]'(by simp [D4.all_length, g.toNat_lt]) = g := by
  rcases g with ⟨s, x, y⟩; cases s <;> cases x <;> cases y <;> rfl

theorem D4.toNat_injective : Function.Injective D4.toNat := by
  intro g₁ g₂ h
  rcases g₁ with ⟨s1, x1, y1⟩
  rcases g₂ with ⟨s2, x2, y2⟩
  cases s1 <;> cases x1 <;> cases y1 <;> cases s2 <;> cases x2 <;> cases y2 <;>
    simp [D4.toNat] at h <;> rfl

/-- Total number of interior grid-line slots on segment `s` across all 8 `D4` orientations. -/
@[expose] def segTotalCount (v₀ : ℤ × ℤ) (s : OctSegment) : ℕ :=
  (D4.all.map fun g => segCount v₀ s g).sum

/-- Total range `M = 1 + ∑_{s, g} segCount v₀ s g` of the maze partial IET (slot `0` is start). -/
@[expose] def mazeTotalRange (v₀ : ℤ × ℤ) (segs : List OctSegment) : ℕ :=
  1 + (segs.map (segTotalCount v₀)).sum

theorem mazeTotalRange_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) :
    mazeTotalRange v₀ segs = 1 + (segs.map (segTotalCount v₀)).sum := rfl

/-- Starting slot offset of block `(i, g)` inside `[1, mazeTotalRange v₀ segs)`. -/
@[expose] def blockBase (v₀ : ℤ × ℤ) (segs : List OctSegment) (i : ℕ) (g : D4) : ℕ :=
  1 + ((segs.take i).map (segTotalCount v₀)).sum +
    match segs[i]? with
    | some s => ((D4.all.take g.toNat).map fun g' => segCount v₀ s g').sum
    | none => 0

theorem blockBase_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) (i : ℕ) (g : D4) :
    blockBase v₀ segs i g =
      1 + ((segs.take i).map (segTotalCount v₀)).sum +
        match segs[i]? with
        | some s => ((D4.all.take g.toNat).map fun g' => segCount v₀ s g').sum
        | none => 0 := rfl

private theorem list_sum_take_add_getElem_le {α : Type*} (f : α → ℕ) (l : List α)
    {i : ℕ} (hi : i < l.length) :
    ((l.take i).map f).sum + f l[i] ≤ (l.map f).sum := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    have h1 := (List.take_append_drop (i + 1) l).symm
    have h2 : l.take (i + 1) = l.take i ++ [l[i]] := List.take_succ_eq_append_getElem hi
    rw [h2, List.append_assoc, List.singleton_append] at h1
    exact h1
  conv_rhs => rw [hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem list_sum_take_lt_of_lt {α : Type*} (f : α → ℕ) (l : List α)
    {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    ((l.take i).map f).sum + f l[i] ≤ ((l.take j).map f).sum := by
  have hsub : l.take j = l.take i ++ l[i] :: (l.take j).drop (i + 1) := by
    have h1 := List.take_append_drop (i + 1) (l.take j)
    rw [List.take_take, Nat.min_eq_left (by omega : i + 1 ≤ j)] at h1
    have h2 : l.take (i + 1) = l.take i ++ [l[i]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    rw [h2, List.append_assoc, List.singleton_append] at h1
    exact h1.symm
  conv_rhs => rw [hsub]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem blockBase_ge_one (v₀ : ℤ × ℤ) (segs : List OctSegment) (i : ℕ) (g : D4) :
    1 ≤ blockBase v₀ segs i g := by
  simp only [blockBase]; omega

theorem blockBase_add_count_le (v₀ : ℤ × ℤ) (segs : List OctSegment)
    {i : ℕ} (hi : i < segs.length) (g : D4) :
    blockBase v₀ segs i g + segCount v₀ segs[i] g ≤ mazeTotalRange v₀ segs := by
  simp only [blockBase, mazeTotalRange, List.getElem?_eq_getElem hi]
  have h1 := list_sum_take_add_getElem_le (fun g' => segCount v₀ segs[i] g') D4.all
    (i := g.toNat) (by rw [D4.all_length]; exact g.toNat_lt)
  rw [D4.all_getElem_toNat] at h1
  have h2 := list_sum_take_add_getElem_le (segTotalCount v₀) segs hi
  dsimp only [segTotalCount] at h2
  omega

/-- Distinct `(i, g)` blocks occupy pairwise disjoint subintervals of `[1, M)`. -/
theorem block_disjoint (v₀ : ℤ × ℤ) (segs : List OctSegment)
    {i₁ i₂ : ℕ} (hi₁ : i₁ < segs.length) (hi₂ : i₂ < segs.length) (g₁ g₂ : D4)
    (hne : i₁ ≠ i₂ ∨ g₁ ≠ g₂) :
    blockBase v₀ segs i₁ g₁ + segCount v₀ segs[i₁] g₁ ≤ blockBase v₀ segs i₂ g₂ ∨
    blockBase v₀ segs i₂ g₂ + segCount v₀ segs[i₂] g₂ ≤ blockBase v₀ segs i₁ g₁ := by
  by_cases hi : i₁ = i₂
  · subst hi
    have hg : g₁ ≠ g₂ := hne.resolve_left (fun h => h rfl)
    have hgn : g₁.toNat ≠ g₂.toNat := fun h => hg (D4.toNat_injective h)
    simp only [blockBase, List.getElem?_eq_getElem hi₁]
    rcases lt_or_gt_of_ne hgn with hlt | hgt
    · left
      have h := list_sum_take_lt_of_lt (fun g' => segCount v₀ segs[i₁] g') D4.all hlt
        (by rw [D4.all_length]; exact g₂.toNat_lt)
      rw [D4.all_getElem_toNat] at h; omega
    · right
      have h := list_sum_take_lt_of_lt (fun g' => segCount v₀ segs[i₁] g') D4.all hgt
        (by rw [D4.all_length]; exact g₁.toNat_lt)
      rw [D4.all_getElem_toNat] at h; omega
  · rcases lt_or_gt_of_ne hi with hlt | hgt
    · left
      simp only [blockBase, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂]
      have h1 := list_sum_take_add_getElem_le (fun g' => segCount v₀ segs[i₁] g') D4.all
        (i := g₁.toNat) (by rw [D4.all_length]; exact g₁.toNat_lt)
      rw [D4.all_getElem_toNat] at h1
      have h2 := list_sum_take_lt_of_lt (segTotalCount v₀) segs hlt hi₂
      dsimp only [segTotalCount] at h2; omega
    · right
      simp only [blockBase, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂]
      have h1 := list_sum_take_add_getElem_le (fun g' => segCount v₀ segs[i₂] g') D4.all
        (i := g₂.toNat) (by rw [D4.all_length]; exact g₂.toNat_lt)
      rw [D4.all_getElem_toNat] at h1
      have h2 := list_sum_take_lt_of_lt (segTotalCount v₀) segs hgt hi₁
      dsimp only [segTotalCount] at h2; omega

/-- Every slot `u` with `1 ≤ u < mazeTotalRange v₀ segs` falls into a unique block `(i, g, k)`. -/
theorem exists_block_of_lt_range (v₀ : ℤ × ℤ) (segs : List OctSegment) {u : ℕ}
    (hu1 : 1 ≤ u) (hu2 : u < mazeTotalRange v₀ segs) :
    ∃ (i : Fin segs.length) (g : D4) (k : ℕ),
      k < segCount v₀ segs[i] g ∧ u = blockBase v₀ segs i g + k := by
  have hfind : ∀ {α : Type} (f : α → ℕ) (l : List α) (x : ℕ),
      x < (l.map f).sum →
      ∃ (idx : Fin l.length) (r : ℕ), r < f l[idx] ∧ x = ((l.take idx).map f).sum + r := by
    intro α f l
    induction l with
    | nil => intro x hx; simp at hx
    | cons a as ih =>
      intro x hx
      simp only [List.map_cons, List.sum_cons] at hx
      by_cases hxa : x < f a
      · exact ⟨⟨0, by simp⟩, x, hxa, by simp⟩
      · obtain ⟨idx, r, hr, heq⟩ := ih (x - f a) (by omega)
        refine ⟨idx.succ, r, hr, ?_⟩
        simp only [Fin.val_succ, List.take_succ_cons, List.map_cons, List.sum_cons,
          Fin.getElem_fin] at *
        omega
  simp only [mazeTotalRange] at hu2
  obtain ⟨i, r₁, hr₁, heq₁⟩ := hfind (segTotalCount v₀) segs (u - 1) (by omega)
  dsimp only [segTotalCount] at hr₁
  obtain ⟨j, k, hk, heq₂⟩ := hfind (fun g' => segCount v₀ segs[i] g') D4.all r₁ hr₁
  refine ⟨i, D4.all[j], k, hk, ?_⟩
  have htn : (D4.all[j]).toNat = j.1 := by
    rcases j with ⟨jv, hj⟩
    rw [D4.all_length] at hj
    rcases jv with _ | _ | _ | _ | _ | _ | _ | _ | jv <;> first | rfl | omega
  simp only [blockBase, List.getElem?_eq_getElem i.2, htn]
  simp only [Fin.getElem_fin] at heq₂
  omega

/-- Decoded geometric state corresponding to a slot `u < mazeTotalRange v₀ segs`. -/
inductive SlotState
  | start
  | segSlot (segIdx : ℕ) (g : D4) (κ : ℤ)
  deriving DecidableEq, Repr

/-- Find which `D4` direction owns offset `r < segTotalCount v₀ s`. -/
@[expose] def findDirSlot (v₀ : ℤ × ℤ) (s : OctSegment) (r : ℕ) : List D4 → D4 × ℕ
  | [] => (D4.id, 0)
  | g :: gs =>
      let c := segCount v₀ s g
      if r < c then (g, r) else findDirSlot v₀ s (r - c) gs

/-- Find which segment and direction owns offset `r < (segs.map (segTotalCount v₀)).sum`. -/
@[expose] def findSegSlot (v₀ : ℤ × ℤ) (idx : ℕ) (r : ℕ) : List OctSegment → SlotState
  | [] => .start
  | s :: rest =>
      let c := segTotalCount v₀ s
      if r < c then
        let (g, k) := findDirSlot v₀ s r D4.all
        .segSlot idx g (segKappaLo v₀ s g + 1 + (k : ℤ))
      else
        findSegSlot v₀ (idx + 1) (r - c) rest

theorem findSegSlot_nil (v₀ : ℤ × ℤ) (idx r : ℕ) : findSegSlot v₀ idx r [] = .start := rfl

theorem findSegSlot_cons (v₀ : ℤ × ℤ) (idx r : ℕ) (s : OctSegment) (rest : List OctSegment) :
    findSegSlot v₀ idx r (s :: rest) =
      let c := segTotalCount v₀ s
      if r < c then
        let (g, k) := findDirSlot v₀ s r D4.all
        .segSlot idx g (segKappaLo v₀ s g + 1 + (k : ℤ))
      else
        findSegSlot v₀ (idx + 1) (r - c) rest := rfl

/-- Decode slot `u` into its geometric state (`start` for `u = 0`, or `(segIdx, g, κ)`). -/
@[expose] def decodeSlot (v₀ : ℤ × ℤ) (segs : List OctSegment) (u : ℕ) : SlotState :=
  if u = 0 then .start else findSegSlot v₀ 0 (u - 1) segs

theorem decodeSlot_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) (u : ℕ) :
    decodeSlot v₀ segs u = if u = 0 then .start else findSegSlot v₀ 0 (u - 1) segs := rfl

theorem decodeSlot_zero (v₀ : ℤ × ℤ) (segs : List OctSegment) :
    decodeSlot v₀ segs 0 = .start := rfl

theorem decodeSlot_block (v₀ : ℤ × ℤ) (segs : List OctSegment)
    {i : ℕ} (hi : i < segs.length) (g : D4) {k : ℕ} (hk : k < segCount v₀ segs[i] g) :
    decodeSlot v₀ segs (blockBase v₀ segs i g + k) =
      .segSlot i g (segKappaLo v₀ segs[i] g + 1 + (k : ℤ)) := by
  have hpos : blockBase v₀ segs i g + k ≠ 0 := by
    have := blockBase_ge_one v₀ segs i g; omega
  have hdir : ∀ (l : List D4) (j : ℕ) (hj : j < l.length) (r : ℕ),
      r < segCount v₀ segs[i] l[j] →
      findDirSlot v₀ segs[i] (((l.take j).map fun g' => segCount v₀ segs[i] g').sum + r) l =
        (l[j], r) := by
    intro l
    induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj r hr
      cases j with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, findDirSlot,
          List.getElem_cons_zero] at hr ⊢
        simp [hr]
      | succ j' =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, findDirSlot,
          List.getElem_cons_succ] at hr ⊢
        have hnot : ¬ (segCount v₀ segs[i] a +
            ((as.take j').map fun g' => segCount v₀ segs[i] g').sum + r <
            segCount v₀ segs[i] a) := by omega
        simp only [hnot, ↓reduceIte]
        have hsub : segCount v₀ segs[i] a +
            ((as.take j').map fun g' => segCount v₀ segs[i] g').sum + r -
            segCount v₀ segs[i] a =
            ((as.take j').map fun g' => segCount v₀ segs[i] g').sum + r := by omega
        rw [hsub]
        exact ih j' (by simpa using hj) r hr
  have hseg : ∀ (l : List OctSegment) (base j : ℕ) (hj : j < l.length) (r : ℕ),
      r < segTotalCount v₀ l[j] →
      findSegSlot v₀ base (((l.take j).map (segTotalCount v₀)).sum + r) l =
        let (g', k') := findDirSlot v₀ l[j] r D4.all
        .segSlot (base + j) g' (segKappaLo v₀ l[j] g' + 1 + (k' : ℤ)) := by
    intro l
    induction l with
    | nil => intro _ j hj; simp at hj
    | cons a as ih =>
      intro base j hj r hr
      cases j with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, findSegSlot,
          List.getElem_cons_zero, add_zero] at hr ⊢
        simp [hr]
      | succ j' =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, findSegSlot,
          List.getElem_cons_succ] at hr ⊢
        have hnot : ¬ (segTotalCount v₀ a +
            ((as.take j').map (segTotalCount v₀)).sum + r < segTotalCount v₀ a) := by omega
        simp only [hnot, ↓reduceIte]
        have hsub : segTotalCount v₀ a + ((as.take j').map (segTotalCount v₀)).sum + r -
            segTotalCount v₀ a =
            ((as.take j').map (segTotalCount v₀)).sum + r := by omega
        rw [hsub, ih (base + 1) j' (by simpa using hj) r hr]
        have : base + 1 + j' = base + (j' + 1) := by omega
        rw [this]
  have hr_lt : ((D4.all.take g.toNat).map fun g' => segCount v₀ segs[i] g').sum + k <
      segTotalCount v₀ segs[i] := by
    have hle := list_sum_take_add_getElem_le (fun g' => segCount v₀ segs[i] g') D4.all
      (i := g.toNat) (by rw [D4.all_length]; exact g.toNat_lt)
    rw [D4.all_getElem_toNat] at hle
    dsimp only [segTotalCount]; omega
  simp only [decodeSlot, hpos, ↓reduceIte]
  have harg : blockBase v₀ segs i g + k - 1 =
      ((segs.take i).map (segTotalCount v₀)).sum +
        (((D4.all.take g.toNat).map fun g' => segCount v₀ segs[i] g').sum + k) := by
    simp only [blockBase, List.getElem?_eq_getElem hi]; omega
  rw [harg, hseg segs 0 i hi _ hr_lt]
  have hd := hdir D4.all g.toNat (by rw [D4.all_length]; exact g.toNat_lt) k
    (by simpa [D4.all_getElem_toNat] using hk)
  rw [D4.all_getElem_toNat] at hd
  simp only [hd, zero_add]

/-! ### `O(n²)` Critical-Point Splits and Partial IET Band Construction -/

/-- Critical points for direction `v = g.act v₀`: all `2 n` segment endpoints, plus `startPt`
whenever `v = v₀`. -/
@[expose] def critPoints (segs : List OctSegment) (startPt : ℤ × ℤ) (checkStart : Bool) :
    List (ℤ × ℤ) :=
  segs.flatMap (fun s => [s.startPt, s.endPt]) ++ (if checkStart then [startPt] else [])

theorem critPoints_eq (segs : List OctSegment) (startPt : ℤ × ℤ) (checkStart : Bool) :
    critPoints segs startPt checkStart =
      segs.flatMap (fun s => [s.startPt, s.endPt]) ++ (if checkStart then [startPt] else []) :=
  rfl

theorem critPoints_length_le (segs : List OctSegment) (startPt : ℤ × ℤ) (checkStart : Bool) :
    (critPoints segs startPt checkStart).length ≤ 2 * segs.length + 1 := by
  simp only [critPoints, List.length_append, List.length_flatMap]
  have h1 : (segs.map fun s => [s.startPt, s.endPt].length).sum = 2 * segs.length := by
    induction segs with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, ih]
      simp only [List.length_cons, List.length_nil]
      omega
  rw [h1]
  cases checkStart <;> simp

/-- Insert an integer into a strictly increasing deduplicated list. -/
@[expose] def insertIntDedup (x : ℤ) : List ℤ → List ℤ
  | [] => [x]
  | h :: t =>
      if x < h then x :: h :: t
      else if x = h then h :: t
      else h :: insertIntDedup x t

/-- Sort and deduplicate a list of integers into strictly increasing order. -/
@[expose] def sortDedupInt : List ℤ → List ℤ
  | [] => []
  | h :: t => insertIntDedup h (sortDedupInt t)

theorem insertIntDedup_length_le (x : ℤ) (l : List ℤ) :
    (insertIntDedup x l).length ≤ l.length + 1 := by
  induction l with
  | nil => simp [insertIntDedup]
  | cons h t ih =>
    simp only [insertIntDedup]
    split_ifs <;> simp only [List.length_cons] <;> omega

theorem sortDedupInt_length_le (l : List ℤ) : (sortDedupInt l).length ≤ l.length := by
  induction l with
  | nil => simp [sortDedupInt]
  | cons h t ih =>
    simp only [sortDedupInt, List.length_cons]
    exact le_trans (insertIntDedup_length_le h _) (by omega)

theorem mem_insertIntDedup_iff (x y : ℤ) (l : List ℤ) :
    y ∈ insertIntDedup x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertIntDedup]
  | cons h t ih =>
    simp only [insertIntDedup]
    split_ifs with hlt heq
    · simp [List.mem_cons]
    · subst heq; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

theorem mem_sortDedupInt_iff (y : ℤ) (l : List ℤ) : y ∈ sortDedupInt l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortDedupInt]
  | cons h t ih =>
    simp only [sortDedupInt, mem_insertIntDedup_iff, List.mem_cons, ih]

theorem insertIntDedup_pairwise (x : ℤ) {l : List ℤ} (hp : l.Pairwise (· < ·)) :
    (insertIntDedup x l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [insertIntDedup]
  | cons h t ih =>
    rw [List.pairwise_cons] at hp
    simp only [insertIntDedup]
    split_ifs with hlt heq
    · exact List.pairwise_cons.mpr ⟨fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hyt
        · exact hlt
        · exact lt_trans hlt (hp.1 y hyt), List.pairwise_cons.mpr hp⟩
    · exact List.pairwise_cons.mpr hp
    · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hp.2⟩
      rcases (mem_insertIntDedup_iff x y t).mp hy with rfl | hyt
      · omega
      · exact hp.1 y hyt

theorem sortDedupInt_pairwise (l : List ℤ) : (sortDedupInt l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortDedupInt]
  | cons h t ih => exact insertIntDedup_pairwise h ih

/-- Partition an open integer interval `(lo, hi)` by a strictly increasing list of interior split
coordinates `splits` into open gap pairs `(a, b)`. -/
@[expose] def gapIntervals (lo hi : ℤ) : List ℤ → List (ℤ × ℤ)
  | [] => [(lo, hi)]
  | s :: rest => (lo, s) :: gapIntervals s hi rest

theorem gapIntervals_nil (lo hi : ℤ) : gapIntervals lo hi [] = [(lo, hi)] := rfl

theorem gapIntervals_cons (lo hi s : ℤ) (rest : List ℤ) :
    gapIntervals lo hi (s :: rest) = (lo, s) :: gapIntervals s hi rest := rfl

theorem gapIntervals_length (lo hi : ℤ) (splits : List ℤ) :
    (gapIntervals lo hi splits).length = splits.length + 1 := by
  induction splits generalizing lo with
  | nil => simp [gapIntervals]
  | cons s rest ih => simp [gapIntervals, ih]

/-- Every integer `κ` strictly between `lo` and `hi` that is not in `splits` lies strictly inside
some gap `(a, b) ∈ gapIntervals lo hi splits`, and all gaps are pairwise disjoint inside `(lo, hi)`
and contain no element of `splits`. -/
theorem gapIntervals_spec :
    ∀ (splits : List ℤ) (lo hi : ℤ),
      lo < hi →
      (∀ s ∈ splits, lo < s ∧ s < hi) →
      splits.Pairwise (· < ·) →
      (∀ g ∈ gapIntervals lo hi splits, lo ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ hi ∧
        ∀ s ∈ splits, ¬ (g.1 < s ∧ s < g.2)) ∧
      (gapIntervals lo hi splits).Pairwise (fun g₁ g₂ => g₁.2 ≤ g₂.1) ∧
      (∀ κ : ℤ, lo < κ → κ < hi → κ ∉ splits →
        ∃ g ∈ gapIntervals lo hi splits, g.1 < κ ∧ κ < g.2) := by
  intro splits
  induction splits with
  | nil =>
    intro lo hi hlh _ _
    simp only [gapIntervals, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies,
      implies_true, List.pairwise_singleton, not_false_eq_true, exists_eq_left]
    exact ⟨⟨le_refl _, hlh, le_refl _, trivial⟩, trivial, fun κ h1 h2 _ => ⟨h1, h2⟩⟩
  | cons s rest ih =>
    intro lo hi hlh hdom hpw
    rw [List.pairwise_cons] at hpw
    have hs := hdom s List.mem_cons_self
    have hrest_dom : ∀ r ∈ rest, s < r ∧ r < hi := fun r hr =>
      ⟨hpw.1 r hr, (hdom r (List.mem_cons_of_mem _ hr)).2⟩
    obtain ⟨h1, h2, h3⟩ := ih s hi hs.2 hrest_dom hpw.2
    simp only [gapIntervals]
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hgr
      · refine ⟨le_refl _, hs.1, le_of_lt hs.2, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hrr
        · omega
        · have := hpw.1 r hrr; omega
      · obtain ⟨hg1, hg2, hg3, hgno⟩ := h1 g hgr
        refine ⟨le_trans (le_of_lt hs.1) hg1, hg2, hg3, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hrr
        · omega
        · exact hgno r hrr
    · refine List.pairwise_cons.mpr ⟨fun g hg => (h1 g hg).1, h2⟩
    · intro κ hlo hhi hnot
      have hne : κ ≠ s := fun h => hnot (h ▸ List.mem_cons_self)
      have hnot_rest : κ ∉ rest := fun h => hnot (List.mem_cons_of_mem _ h)
      by_cases hlt : κ < s
      · exact ⟨(lo, s), List.mem_cons_self, hlo, hlt⟩
      · obtain ⟨g, hg, hg1, hg2⟩ := h3 κ (by omega) hhi hnot_rest
        exact ⟨g, List.mem_cons_of_mem _ hg, hg1, hg2⟩

/-- For orientation `g`, collect all `(segIdx, κ)` pairs where the backward ray from a critical
point `e ∈ critPoints` hits `segs[segIdx]` in its open interior. -/
@[expose] def dirSplitPairs (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) (g : D4) :
    List (ℕ × ℤ) :=
  let v := g.act v₀
  let checkStart := decide (v = v₀)
  let crits := critPoints segs startPt checkStart
  crits.filterMap fun e =>
    match shootRayExact segs startPt checkStart (RatPt.ofInt e) (-v.1, -v.2) with
    | some hc =>
      match hc.kind with
      | .segInterior i => some (i, kappaInt v₀ g e)
      | _ => none
    | none => none

theorem dirSplitPairs_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) (g : D4) :
    dirSplitPairs v₀ segs startPt g =
      let v := g.act v₀
      let checkStart := decide (v = v₀)
      (critPoints segs startPt checkStart).filterMap fun e =>
        match shootRayExact segs startPt checkStart (RatPt.ofInt e) (-v.1, -v.2) with
        | some hc =>
          match hc.kind with
          | .segInterior i => some (i, kappaInt v₀ g e)
          | _ => none
        | none => none := rfl

theorem dirSplitPairs_length_le (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) (g : D4) :
    (dirSplitPairs v₀ segs startPt g).length ≤ 2 * segs.length + 1 := by
  simp only [dirSplitPairs]
  exact le_trans (List.length_filterMap_le _ _) (critPoints_length_le segs startPt _)

/-- Emit at most one `Band` for an open integer gap `(a, b)` on segment `(i, g)`. -/
@[expose] def bandForGap (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (i : ℕ) (s : OctSegment) (g : D4) (gap : ℤ × ℤ) : List Band :=
  let (a, b) := gap
  if a + 1 < b then
    let v := g.act v₀
    let checkStart := decide (v = v₀)
    let κSample := a + 1
    let q := segPtOfKappa v₀ s g κSample
    match shootRayExact segs startPt checkStart q v with
    | some hc =>
      match hc.kind with
      | .segInterior j =>
        match segs[j]? with
        | some s₂ =>
          if s₂.isReflectiveFor v then
            let g' := s₂.kind.toD4.mul g
            let shift := kappaReflectShift v₀ s₂.mirror g
            let κ₂ := κSample + shift
            let srcStart := blockBase v₀ segs i g + (a - segKappaLo v₀ s g).toNat
            let tgtStart := blockBase v₀ segs j g' + (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
            let len := (b - a - 1).toNat
            [Band.mk srcStart tgtStart len]
          else []
        | none => []
      | _ => []
    | none => []
  else []

theorem bandForGap_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (i : ℕ) (s : OctSegment) (g : D4) (a b : ℤ) :
    bandForGap v₀ segs startPt i s g (a, b) =
      if a + 1 < b then
        let v := g.act v₀
        let checkStart := decide (v = v₀)
        let κSample := a + 1
        let q := segPtOfKappa v₀ s g κSample
        match shootRayExact segs startPt checkStart q v with
        | some hc =>
          match hc.kind with
          | .segInterior j =>
            match segs[j]? with
            | some s₂ =>
              if s₂.isReflectiveFor v then
                let g' := s₂.kind.toD4.mul g
                let shift := kappaReflectShift v₀ s₂.mirror g
                let κ₂ := κSample + shift
                let srcStart := blockBase v₀ segs i g + (a - segKappaLo v₀ s g).toNat
                let tgtStart := blockBase v₀ segs j g' + (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
                let len := (b - a - 1).toNat
                [Band.mk srcStart tgtStart len]
              else []
            | none => []
          | _ => []
        | none => []
      else [] := rfl

/-- Emit all bands for segment `(i, g)` given the precomputed `dirSplitPairs` for direction `g`. -/
@[expose] def bandsForSegDir (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (g : D4) (pairs : List (ℕ × ℤ)) (i : ℕ) (s : OctSegment) : List Band :=
  if segStep v₀ s g = 0 then []
  else
    let lo := segKappaLo v₀ s g
    let hi := segKappaHi v₀ s g
    let rawSplits := (pairs.filter (fun p => decide (p.1 = i))).map Prod.snd
    let splits := (sortDedupInt rawSplits).filter (fun κ => decide (lo < κ ∧ κ < hi))
    let gaps := gapIntervals lo hi splits
    gaps.flatMap (bandForGap v₀ segs startPt i s g)

theorem bandsForSegDir_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (g : D4) (pairs : List (ℕ × ℤ)) (i : ℕ) (s : OctSegment) :
    bandsForSegDir v₀ segs startPt g pairs i s =
      if segStep v₀ s g = 0 then []
      else
        let lo := segKappaLo v₀ s g
        let hi := segKappaHi v₀ s g
        let rawSplits := (pairs.filter (fun p => decide (p.1 = i))).map Prod.snd
        let splits := (sortDedupInt rawSplits).filter (fun κ => decide (lo < κ ∧ κ < hi))
        let gaps := gapIntervals lo hi splits
        gaps.flatMap (bandForGap v₀ segs startPt i s g) := rfl

/-- Emit all bands across all segments `0..n-1` for a fixed orientation `g : D4`. -/
@[expose] def bandsForDirAux (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (g : D4) (pairs : List (ℕ × ℤ)) : ℕ → List OctSegment → List Band
  | _, [] => []
  | idx, s :: rest =>
      bandsForSegDir v₀ segs startPt g pairs idx s ++
        bandsForDirAux v₀ segs startPt g pairs (idx + 1) rest

theorem bandsForDirAux_nil (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (g : D4) (pairs : List (ℕ × ℤ)) (idx : ℕ) :
    bandsForDirAux v₀ segs startPt g pairs idx [] = [] := rfl

theorem bandsForDirAux_cons (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (g : D4) (pairs : List (ℕ × ℤ)) (idx : ℕ) (s : OctSegment) (rest : List OctSegment) :
    bandsForDirAux v₀ segs startPt g pairs idx (s :: rest) =
      bandsForSegDir v₀ segs startPt g pairs idx s ++
        bandsForDirAux v₀ segs startPt g pairs (idx + 1) rest := rfl

/-- Emit all bands for orientation `g : D4`. -/
@[expose] def bandsForDir (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) (g : D4) :
    List Band :=
  bandsForDirAux v₀ segs startPt g (dirSplitPairs v₀ segs startPt g) 0 segs

theorem bandsForDir_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) (g : D4) :
    bandsForDir v₀ segs startPt g =
      bandsForDirAux v₀ segs startPt g (dirSplitPairs v₀ segs startPt g) 0 segs := rfl

/-- Emit at most one length-1 band for the initial ray (slot `0`, from `startPt` along `v₀`). -/
@[expose] def startBand (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) : List Band :=
  match shootRayExact segs startPt true (RatPt.ofInt startPt) v₀ with
  | some hc =>
    match hc.kind with
    | .segInterior j =>
      match segs[j]? with
      | some s₂ =>
        if s₂.isReflectiveFor v₀ then
          let g' := s₂.kind.toD4.mul D4.id
          let κ₂ := kappaInt v₀ D4.id startPt + kappaReflectShift v₀ s₂.mirror D4.id
          let tgtStart := blockBase v₀ segs j g' + (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
          [Band.mk 0 tgtStart 1]
        else []
      | none => []
    | _ => []
  | none => []

theorem startBand_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) :
    startBand v₀ segs startPt =
      match shootRayExact segs startPt true (RatPt.ofInt startPt) v₀ with
      | some hc =>
        match hc.kind with
        | .segInterior j =>
          match segs[j]? with
          | some s₂ =>
            if s₂.isReflectiveFor v₀ then
              let g' := s₂.kind.toD4.mul D4.id
              let κ₂ := kappaInt v₀ D4.id startPt + kappaReflectShift v₀ s₂.mirror D4.id
              let tgtStart := blockBase v₀ segs j g' + (κ₂ - segKappaLo v₀ s₂ g' - 1).toNat
              [Band.mk 0 tgtStart 1]
            else []
          | none => []
        | _ => []
      | none => [] := rfl

/-- Full list of bands for the partial integer IET corresponding to a mirror maze. -/
@[expose] def mazeToPartialIETBands (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) :
    List Band :=
  startBand v₀ segs startPt ++ D4.all.flatMap (bandsForDir v₀ segs startPt)

theorem mazeToPartialIETBands_eq (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) :
    mazeToPartialIETBands v₀ segs startPt =
      startBand v₀ segs startPt ++ D4.all.flatMap (bandsForDir v₀ segs startPt) := rfl

/-! ### Band-Count (`≤ 24 n + 9`) and Range (`≤ 1 + 32 n N²`) Bounds -/

private theorem bandForGap_length_le (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (i : ℕ) (s : OctSegment) (g : D4) (gap : ℤ × ℤ) :
    (bandForGap v₀ segs startPt i s g gap).length ≤ 1 := by
  rcases gap with ⟨a, b⟩
  simp only [bandForGap]
  split_ifs
  · split
    · split
      · split
        · split_ifs <;> simp
        · simp
      · simp
    · simp
  · simp

private theorem flatMap_length_le_of_le_one {α β : Type*} (f : α → List β) (l : List α)
    (hf : ∀ a ∈ l, (f a).length ≤ 1) : (l.flatMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hf a List.mem_cons_self
    have h2 := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    omega

private theorem sum_filter_eq_le {α : Type*} (pairs : List (ℕ × α)) :
    ∀ (base k : ℕ),
      ((List.range k).map fun d =>
        (pairs.filter fun p => decide (p.1 = base + d)).length).sum ≤ pairs.length := by
  induction pairs with
  | nil =>
    intro base k
    simp
  | cons a rest ih =>
    intro base k
    have h1 : ∀ d, (List.filter (fun p : ℕ × α => decide (p.1 = base + d)) (a :: rest)).length =
        (if a.1 = base + d then 1 else 0) +
          (rest.filter fun p => decide (p.1 = base + d)).length := by
      intro d
      simp only [List.filter_cons]
      by_cases h : a.1 = base + d <;> simp [h]
      omega
    have hsum_add : ∀ (l : List ℕ) (f g : ℕ → ℕ),
        (l.map fun d => f d + g d).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons x xs ihx => simp [ihx]; omega
    have hind : ((List.range k).map fun d => if a.1 = base + d then 1 else 0).sum ≤ 1 := by
      clear ih h1 hsum_add rest
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases hhit : a.1 = base + m
        · have hzero : ((List.range m).map fun d => if a.1 = base + d then 1 else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
            have hlt := List.mem_range.mp hd
            simp [show a.1 ≠ base + d by omega]
          rw [hzero]; simp [hhit]
        · simp only [hhit, ↓reduceIte, add_zero]; exact ihm
    have heq : ((List.range k).map fun d =>
        ((a :: rest).filter fun p => decide (p.1 = base + d)).length).sum =
        ((List.range k).map fun d => if a.1 = base + d then 1 else 0).sum +
        ((List.range k).map fun d =>
          (rest.filter fun p => decide (p.1 = base + d)).length).sum := by
      rw [← hsum_add]
      congr 1; apply List.map_congr_left; intro d _; exact h1 d
    rw [heq]; have := ih base k; simp only [List.length_cons]; omega

theorem bandsForDirAux_length_le (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ)
    (g : D4) (pairs : List (ℕ × ℤ)) :
    ∀ (base : ℕ) (l : List OctSegment),
      (bandsForDirAux v₀ segs startPt g pairs base l).length ≤
        l.length + ((List.range l.length).map fun d =>
          (pairs.filter fun p => decide (p.1 = base + d)).length).sum := by
  intro base l
  induction l generalizing base with
  | nil => simp [bandsForDirAux]
  | cons s rest ih =>
    simp only [bandsForDirAux, List.length_append, List.length_cons]
    have hhead : (bandsForSegDir v₀ segs startPt g pairs base s).length ≤
        1 + (pairs.filter fun p => decide (p.1 = base)).length := by
      unfold bandsForSegDir
      split_ifs
      · simp
      · set raw := (pairs.filter fun p => decide (p.1 = base)).map Prod.snd
        have hlen_raw : raw.length = (pairs.filter fun p => decide (p.1 = base)).length :=
          List.length_map Prod.snd
        calc ((gapIntervals _ _ _).flatMap _).length
            ≤ (gapIntervals _ _ _).length :=
              flatMap_length_le_of_le_one _ _ (fun gp _ => bandForGap_length_le _ _ _ _ _ _ gp)
          _ = ((sortDedupInt raw).filter _).length + 1 := gapIntervals_length _ _ _
          _ ≤ (sortDedupInt raw).length + 1 :=
              Nat.add_le_add_right (List.length_filter_le _ _) 1
          _ ≤ raw.length + 1 := Nat.add_le_add_right (sortDedupInt_length_le raw) 1
          _ = 1 + (pairs.filter fun p => decide (p.1 = base)).length := by omega
    have htail := ih (base + 1)
    have hrange : ((List.range (rest.length + 1)).map fun d =>
        (pairs.filter fun p => decide (p.1 = base + d)).length).sum =
        (pairs.filter fun p => decide (p.1 = base)).length +
        ((List.range rest.length).map fun d =>
          (pairs.filter fun p => decide (p.1 = base + 1 + d)).length).sum := by
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, add_zero, List.map_map]
      congr 2
      apply List.map_congr_left
      intro d _
      simp only [Function.comp_def]
      have hadd : base + (d + 1) = base + 1 + d := by omega
      simp only [hadd]
    rw [hrange]
    omega

/-- **Lemma 6 Band-Count Bound**: the constructed partial IET has at most `24 n + 9` bands. -/
theorem mazeToPartialIETBands_length_le (v₀ : ℤ × ℤ) (segs : List OctSegment) (startPt : ℤ × ℤ) :
    (mazeToPartialIETBands v₀ segs startPt).length ≤ 24 * segs.length + 9 := by
  simp only [mazeToPartialIETBands, List.length_append]
  have hst : (startBand v₀ segs startPt).length ≤ 1 := by
    simp only [startBand]
    split
    · split
      · split
        · split_ifs <;> simp
        · simp
      · simp
    · simp
  have hdir : ∀ g ∈ D4.all, (bandsForDir v₀ segs startPt g).length ≤ 3 * segs.length + 1 := by
    intro g _
    simp only [bandsForDir]
    have h1 := bandsForDirAux_length_le v₀ segs startPt g (dirSplitPairs v₀ segs startPt g) 0 segs
    have h2 := sum_filter_eq_le (dirSplitPairs v₀ segs startPt g) 0 segs.length
    have h3 := dirSplitPairs_length_le v₀ segs startPt g
    omega
  have hflat : ∀ (l : List D4), (∀ g ∈ l, (bandsForDir v₀ segs startPt g).length ≤
      3 * segs.length + 1) →
      (l.flatMap (bandsForDir v₀ segs startPt)).length ≤ l.length * (3 * segs.length + 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hl a List.mem_cons_self
      have has := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      nlinarith
  have h8 := hflat D4.all hdir
  rw [D4.all_length] at h8
  omega

/-- **Lemma 6 Range Bound**: when all input integer coordinates lie in `[-N, N]`,
`mazeTotalRange (primitiveDir startDir) segs ≤ 1 + 32 * segs.length * N * N`. -/
theorem mazeTotalRange_le (maze : MirrorMaze) {N : ℕ} (hN : maze.CoordsBoundedBy N) :
    mazeTotalRange (primitiveDir maze.startDir) maze.segments ≤
      1 + 32 * maze.segments.length * N * N := by
  set v₀ := primitiveDir maze.startDir
  have hv₀ := primitiveDir_natAbs_le maze.startDir_ne_zero
  have hv₀_le : v₀.1.natAbs ≤ N ∧ v₀.2.natAbs ≤ N :=
    ⟨le_trans hv₀.1 hN.2.2.1, le_trans hv₀.2 hN.2.2.2.1⟩
  have hseg_count : ∀ s ∈ maze.segments, segTotalCount v₀ s ≤ 32 * N * N := by
    intro s hs
    obtain ⟨hsx, hsy, hex, hey⟩ := hN.2.2.2.2 s hs
    have hlen_le : s.gridLen ≤ 2 * N := by
      have h1 : s.endPt.1 - s.startPt.1 = (s.gridLen : ℤ) * s.kind.dirVec.1 := by
        simp [OctSegment.endPt_eq]
      have h2 : s.endPt.2 - s.startPt.2 = (s.gridLen : ℤ) * s.kind.dirVec.2 := by
        simp [OctSegment.endPt_eq]
      cases hk : s.kind <;> rw [hk] at h1 h2 <;>
        simp [MirrorKind.dirVec_horizontal, MirrorKind.dirVec_vertical,
          MirrorKind.dirVec_diagPos, MirrorKind.dirVec_diagNeg] at h1 h2 <;> omega
    have hstep_le : ∀ g : D4, segStep v₀ s g ≤ 2 * N := by
      intro g
      have hact : (g.act v₀).1.natAbs ≤ N ∧ (g.act v₀).2.natAbs ≤ N := by
        rcases g with ⟨sw, nx, ny⟩
        cases sw <;> cases nx <;> cases ny <;>
          simp only [D4.act_mk, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg] <;>
          first | exact ⟨hv₀_le.1, hv₀_le.2⟩ | exact ⟨hv₀_le.2, hv₀_le.1⟩
      simp only [segStep_eq]
      cases s.kind <;>
        simp [MirrorKind.dirVec_horizontal, MirrorKind.dirVec_vertical,
          MirrorKind.dirVec_diagPos, MirrorKind.dirVec_diagNeg] <;> omega
    have hcnt_le : ∀ g : D4, segCount v₀ s g ≤ 4 * N * N := by
      intro g
      simp only [segCount_eq_ite]
      split_ifs
      · exact Nat.zero_le _
      · have hmul : s.gridLen * segStep v₀ s g ≤ 4 * N * N := by
          calc s.gridLen * segStep v₀ s g ≤ (2 * N) * (2 * N) :=
                Nat.mul_le_mul hlen_le (hstep_le g)
            _ = 4 * N * N := by ring
        omega
    have hsum : ∀ (l : List D4), (∀ g ∈ l, segCount v₀ s g ≤ 4 * N * N) →
        (l.map fun g => segCount v₀ s g).sum ≤ l.length * (4 * N * N) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have ha := hl a List.mem_cons_self
        have has := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        nlinarith
    have h8 := hsum D4.all (fun g _ => hcnt_le g)
    rw [D4.all_length] at h8
    dsimp only [segTotalCount]; nlinarith
  have hsum_segs : ∀ (l : List OctSegment), (∀ s ∈ l, segTotalCount v₀ s ≤ 32 * N * N) →
      (l.map (segTotalCount v₀)).sum ≤ l.length * (32 * N * N) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hl a List.mem_cons_self
      have has := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      nlinarith
  simp only [mazeTotalRange]
  have := hsum_segs maze.segments hseg_count
  nlinarith

end

end Papers.arxiv_2206_11413
