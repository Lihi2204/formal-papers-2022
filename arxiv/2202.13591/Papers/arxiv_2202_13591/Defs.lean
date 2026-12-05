module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Kouta Okabe, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, "Minimal Absent Words on Run-Length Encoded Strings",
   arXiv:2202.13591, https://arxiv.org/abs/2202.13591. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2202_13591.RLE

/-!
# Core Definitions: Sentinels, Bridges, MAWs, and the Five-Way Partition

This module formalizes Section 2 (`sec:prelim`) of Akagi–Okabe–Mieno–Nakashima–Inenaga
(`arXiv:2202.13591`, `main.tex:188-304`) on top of `RLE.lean`: sentinel-wrapped strings `$ S $`,
occurrence counts `#w`, bridges and the bridge-run-index bijection, bridge substrings `ℬ` and
`B_ℓ`, the iterated inner-bridge operator `w^(t)`, and minimal absent words `MAW(T)` with their
disjoint five-way partition `ℳ₁, …, ℳ₅`.

## Main definitions

- `sentinelize`, `distinctChars`, `substrings`, `occPositions`, `countOcc`: sentinel strings,
  occurring alphabet `Σ'`, substring sets, and occurrence counts `#w`.
- `IsBridge`, `bridgeRunIdxs`, `bridgeFromRuns`, `bridgeSubstrings`, `bridgeSubstringsOfSize`,
  `shrinkBridgeOnce`, `shrinkBridge`: bridges, run-window indexing, `ℬ`, `B_ℓ`, and `w^(t)`.
- `IsMAW`, `IsType1`, `IsType2`, `IsType3`, `IsType4`, `IsType5`, `mawSet`, `M1`..`M5`: minimal
  absent words and their five-way partition.

## Main results

- `countOcc_eq_card_bridgeRunIdxs`: occurrences of any bridge in `T` biject onto its matching run
  windows `bridgeRunIdxs w T`.
- `shrinkBridgeOnce_props`, `shrinkBridge_props`: structural properties of `w^(t)`.
- `maw_partition_pairwise_disjoint`, `maw_partition_union`, `card_mawSet_eq_sum`: `ℳ₁, …, ℳ₅`
  form a disjoint partition of `MAW(T)`.
-/

public section

namespace Papers.arxiv_2202_13591

/-! ### Helper slice operation and sentinels (Section 2.1) -/

section StringsAndBridges

/-- Contiguous slice of `l` from index `i` (inclusive) to `j` (exclusive). -/
@[expose] def listSlice {γ : Type*} (l : List γ) (i j : ℕ) : List γ :=
  (l.drop i).take (j - i)

theorem listSlice_isInfix {γ : Type*} (l : List γ) (i j : ℕ) : listSlice l i j <:+: l :=
  (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

theorem length_listSlice {γ : Type*} (l : List γ) {i j : ℕ} (hj : j ≤ l.length) :
    (listSlice l i j).length = j - i := by
  simp only [listSlice, List.length_take, List.length_drop]
  omega

theorem getElem_listSlice {γ : Type*} (l : List γ) (i j k : ℕ)
    (hk : k < (listSlice l i j).length) :
    (listSlice l i j)[k]'hk =
      l[i + k]'(by simp only [listSlice, List.length_take, List.length_drop] at hk; omega) := by
  simp only [listSlice, List.getElem_take, List.getElem_drop]

/-- Characterizes `listSlice l i j` as `(l.drop i).take (j - i)`. -/
theorem listSlice_eq_drop_take {γ : Type*} (l : List γ) (i j : ℕ) :
    listSlice l i j = (l.drop i).take (j - i) := by rfl

/-- Mapping a function commutes with `listSlice`. -/
theorem listSlice_map {γ δ : Type*} (f : γ → δ) (l : List γ) (i j : ℕ) :
    listSlice (l.map f) i j = (listSlice l i j).map f := by
  simp only [listSlice, List.map_take, List.map_drop]

/-- Wrap a core string `S : List α` with distinct terminal symbols `$` (`none`) at both ends,
representing `T = $ S $` over `Option α`. -/
@[expose] def sentinelize {α : Type*} (S : List α) : List (Option α) :=
  none :: S.map some ++ [none]

/-- The set `Σ'` of distinct characters occurring in `S` (i.e., in `T[2..n-1]`). -/
def distinctChars {α : Type*} [DecidableEq α] (S : List α) : Finset α :=
  S.toFinset

theorem mem_distinctChars_iff {α : Type*} [DecidableEq α] {S : List α} {a : α} :
    a ∈ distinctChars S ↔ a ∈ S := by
  simp [distinctChars]

/-- All contiguous substrings of a list `T`. -/
def substrings {β : Type*} [DecidableEq β] (T : List β) : Finset (List β) :=
  ((Finset.range (T.length + 1)) ×ˢ (Finset.range (T.length + 1))).image
    fun p => listSlice T p.1 p.2

/-- Membership in `substrings T` is exact substring (`<:+:`) membership. -/
theorem mem_substrings_iff {β : Type*} [DecidableEq β] {T w : List β} :
    w ∈ substrings T ↔ w <:+: T := by
  simp only [substrings, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨i, j, -, rfl⟩
    exact listSlice_isInfix T i j
  · rintro ⟨l₁, l₂, hEq⟩
    have hlen : (l₁ ++ w ++ l₂).length = T.length := congrArg List.length hEq
    simp only [List.length_append] at hlen
    refine ⟨l₁.length, l₁.length + w.length, ⟨by omega, by omega⟩, ?_⟩
    rw [listSlice, ← hEq, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left,
      List.take_left]

/-- Starting indices of all occurrences of `w` in `T`. -/
def occPositions {β : Type*} [DecidableEq β] (w T : List β) : Finset ℕ :=
  (Finset.range (T.length + 1)).filter fun i => w <+: T.drop i

/-- The number `#w` of occurrences of `w` in `T`. -/
def countOcc {β : Type*} [DecidableEq β] (w T : List β) : ℕ :=
  (occPositions w T).card

theorem mem_occPositions_iff {β : Type*} [DecidableEq β] {w T : List β} {i : ℕ} :
    i ∈ occPositions w T ↔ i ≤ T.length ∧ w <+: T.drop i := by
  simp [occPositions, Nat.lt_succ_iff]

theorem countOcc_pos_iff {β : Type*} [DecidableEq β] {w T : List β} :
    0 < countOcc w T ↔ w <:+: T := by
  simp only [countOcc, Finset.card_pos, Finset.Nonempty, mem_occPositions_iff]
  constructor
  · rintro ⟨i, -, hpre⟩
    exact hpre.isInfix.trans (List.drop_suffix _ _).isInfix
  · rintro ⟨l₁, l₂, hEq⟩
    have hlen := congrArg List.length hEq
    simp only [List.length_append] at hlen
    refine ⟨l₁.length, by omega, ?_⟩
    rw [← hEq, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _

/-- `rle (sentinelize S)` for any non-empty core string `S`. -/
theorem rle_sentinelize {α : Type*} [DecidableEq α] {S : List α} (hS : S ≠ []) :
    rle (sentinelize S) =
      (none, 1) :: (rle S).map (fun p => (some p.1, p.2)) ++ [(none, 1)] := by
  have hvalS : IsValidRLE ((rle S).map fun p => (some p.1, p.2)) :=
    (isValidRLE_rle S).map_char (Option.some_injective α)
  have hne : ((rle S).map fun p => (some p.1, p.2)) ≠ [] := by simp [hS]
  have hval1 : IsValidRLE ((none, 1) :: (rle S).map (fun p => (some p.1, p.2))) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_rfl
      · exact hvalS.pos q hq
    · cases hmap : (rle S).map (fun p => (some p.1, p.2)) with
      | nil => exact absurd hmap hne
      | cons hd tl =>
        rw [List.isChain_cons_cons]
        have hhd : hd ∈ (rle S).map (fun p => (some p.1, p.2)) := by rw [hmap]; simp
        rcases List.mem_map.mp hhd with ⟨p, -, rfl⟩
        exact ⟨by simp, by rw [← hmap]; exact hvalS.chain⟩
  have hval2 : IsValidRLE (((none, 1) :: (rle S).map (fun p => (some p.1, p.2))) ++
      [(none, 1)]) := by
    refine hval1.append ⟨by simp, List.IsChain.singleton _⟩ ?_
    intro hne₁ _
    have hlast : ((none, 1) :: (rle S).map (fun p => (some p.1, p.2))).getLast hne₁ =
        ((rle S).map (fun p => (some p.1, p.2))).getLast hne := List.getLast_cons hne
    rw [hlast]
    rcases List.mem_map.mp (List.getLast_mem hne) with ⟨p, -, hp⟩
    rw [← hp]
    simp
  have hexp : expandRLE (((none, 1) :: (rle S).map (fun p => (some p.1, p.2))) ++
      [(none, 1)]) = sentinelize S := by
    rw [expandRLE_append, expandRLE_cons, expandRLE_singleton]
    have hmap : expandRLE ((rle S).map fun p => (some p.1, p.2)) = S.map some := by
      conv_rhs => rw [← expandRLE_rle S]
      rw [map_expandRLE]
    simp [hmap, sentinelize]
  rw [← hexp, rle_expandRLE hval2, List.cons_append]

/-- A string `w : List α` occurs in `sentinelize S` via `some` iff `w` occurs in `S`. -/
theorem map_some_isInfix_sentinelize_iff {α : Type*} {S w : List α} :
    w.map some <:+: sentinelize S ↔ w <:+: S := by
  constructor
  · rintro ⟨l₁, l₂, hEq⟩
    cases w with
    | nil => exact List.nil_infix
    | cons a ws =>
      cases l₁ with
      | nil => simp [sentinelize] at hEq
      | cons x l₁' =>
        simp only [sentinelize, List.cons_append, List.map_cons, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, htail⟩
        cases l₂ with
        | nil =>
          have := congrArg List.getLast? htail
          rw [List.append_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at this
          cases hws : ws.map some with
          | nil =>
            rw [hws] at this
            simp at this
          | cons z zs =>
            have hmem : (some a :: z :: zs).getLast (List.cons_ne_nil _ _) ∈
                some a :: ws.map some := by
              rw [hws]; exact List.getLast_mem _
            rw [hws, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at this
            simp only [List.getLast?_singleton, Option.some.injEq] at this
            rw [this] at hmem
            simp at hmem
        | cons y l₂' =>
          have hinit := congrArg List.dropLast htail
          rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil y l₂'),
            List.dropLast_append_of_ne_nil (List.cons_ne_nil none []),
            List.dropLast_singleton, List.append_nil] at hinit
          have hmap_eq : (l₁' ++ some a :: ws.map some ++ (y :: l₂').dropLast).map
              (Option.getD · a) = S := by
            rw [hinit, List.map_map]
            simp
          refine ⟨l₁'.map (Option.getD · a), (y :: l₂').dropLast.map (Option.getD · a), ?_⟩
          simpa [List.map_append, List.map_map] using hmap_eq
  · rintro ⟨l₁, l₂, rfl⟩
    refine ⟨none :: l₁.map some, l₂.map some ++ [none], ?_⟩
    simp [sentinelize, List.map_append, List.append_assoc]

/-- A string `w` of length `≥ 2` is a *bridge* (`main.tex:250-252`) if `w[0] ≠ w[1]` and
`w[w.length - 2] ≠ w[w.length - 1]`. -/
structure IsBridge {β : Type*} (w : List β) : Prop where
  /-- Length is at least `2`. -/
  two_le : 2 ≤ w.length
  /-- First two characters are distinct. -/
  head_ne : w[0]'(by omega) ≠ w[1]'(by omega)
  /-- Last two characters are distinct. -/
  last_ne : w[w.length - 2]'(by omega) ≠ w[w.length - 1]'(by omega)

instance instDecidablePredIsBridge {β : Type*} [DecidableEq β] :
    DecidablePred (IsBridge (β := β)) := fun w =>
  if h : 2 ≤ w.length then
    if h1 : w[0] ≠ w[1] then
      if h2 : w[w.length - 2] ≠ w[w.length - 1] then
        isTrue ⟨h, h1, h2⟩
      else
        isFalse fun hbr => h2 hbr.last_ne
    else
      isFalse fun hbr => h1 hbr.head_ne
  else
    isFalse fun hbr => h hbr.two_le

/-- Bridge characterization via RLE: `w` is a bridge iff `rle w` has length `≥ 2` and both its
first and last runs have exponent `1`. -/
theorem isBridge_iff_rle {β : Type*} [DecidableEq β] {w : List β} :
    IsBridge w ↔ ∃ h : 2 ≤ (rle w).length,
      (rle w)[0].2 = 1 ∧ (rle w)[(rle w).length - 1].2 = 1 := by
  have hval := isValidRLE_rle w
  have hexp := expandRLE_rle w
  constructor
  · rintro ⟨hw2, hfirst, hlast⟩
    have hr2 : 2 ≤ (rle w).length := by
      cases hr : rle w with
      | nil =>
        rw [hr, expandRLE_nil] at hexp; subst hexp; simp at hw2
      | cons p₀ rest =>
        rcases p₀ with ⟨a, k⟩
        cases rest with
        | nil =>
          rw [hr, expandRLE_singleton] at hexp
          have hlen_k : k = w.length := by simpa using congrArg List.length hexp
          have hw0 : w[0] = a := by
            have : (List.replicate k a)[0]'(by simp; omega) = a := by simp
            simpa [hexp] using this
          have hw1 : w[1] = a := by
            have : (List.replicate k a)[1]'(by simp; omega) = a := by simp
            simpa [hexp] using this
          exact absurd (hw0.trans hw1.symm) hfirst
        | cons _ _ => simp
    refine ⟨hr2, ?_, ?_⟩
    · have hk1 : 1 ≤ ((rle w)[0]'(by omega)).2 := hval.pos _ (List.getElem_mem _)
      by_contra hk_ne
      have hk2 : 2 ≤ ((rle w)[0]'(by omega)).2 := by omega
      have hw0 : w[0] = ((rle w)[0]'(by omega)).1 := by
        have := getElem_expandRLE_of_run (rs := rle w) (idx := 0) (off := 0)
          (by omega) (by omega) (by rw [hexp, runStart_zero]; omega)
        simpa [hexp] using this
      have hw1 : w[1] = ((rle w)[0]'(by omega)).1 := by
        have := getElem_expandRLE_of_run (rs := rle w) (idx := 0) (off := 1)
          (by omega) (by omega) (by rw [hexp, runStart_zero]; omega)
        simpa [hexp] using this
      exact hfirst (hw0.trans hw1.symm)
    · set L := (rle w).length with hL_def
      set q := (rle w)[L - 1]'(by omega) with hq_def
      have hq1 : 1 ≤ q.2 := hval.pos q (List.getElem_mem _)
      have hgoal : q.2 = 1 := by
        by_contra hq_ne
        have hq2 : 2 ≤ q.2 := by omega
        have hLfull : runStart (rle w) L = w.length := by rw [runStart_length, hexp]
        have hLstep : runStart (rle w) L = runStart (rle w) (L - 1) + q.2 := by
          have := runStart_succ (rle w) (idx := L - 1) (by omega)
          simpa [show L - 1 + 1 = L by omega, hq_def] using this
        have hlast1 : w[w.length - 1] = q.1 := by
          have h := getElem_expandRLE_of_run (rs := rle w) (idx := L - 1) (off := q.2 - 1)
            (by omega) (by rw [← hq_def]; omega) (by rw [hexp]; omega)
          have hget_eq : (expandRLE (rle w))[runStart (rle w) (L - 1) + (q.2 - 1)]'(by
              rw [hexp]; omega) = w[w.length - 1] := by
            simp only [hexp]
            congr 1; omega
          rw [← hget_eq, h]
        have hlast2 : w[w.length - 2] = q.1 := by
          have h := getElem_expandRLE_of_run (rs := rle w) (idx := L - 1) (off := q.2 - 2)
            (by omega) (by rw [← hq_def]; omega) (by rw [hexp]; omega)
          have hget_eq : (expandRLE (rle w))[runStart (rle w) (L - 1) + (q.2 - 2)]'(by
              rw [hexp]; omega) = w[w.length - 2] := by
            simp only [hexp]
            congr 1; omega
          rw [← hget_eq, h]
        exact hlast (hlast2.trans hlast1.symm)
      exact hgoal
  · rintro ⟨hr2, hfirst, hlast⟩
    have hw2 : 2 ≤ w.length := hr2.trans (rleSize_le_length w)
    have hch := List.isChain_iff_getElem.mp hval.chain
    refine ⟨hw2, ?_, ?_⟩
    · have hw0 : w[0] = (rle w)[0].1 := by
        have := getElem_expandRLE_of_run (rs := rle w) (idx := 0) (off := 0)
          (by omega) (by omega) (by rw [hexp, runStart_zero]; omega)
        simpa [hexp] using this
      have hs1 : runStart (rle w) 1 = 1 := by
        rw [runStart_succ (rle w) (by omega), runStart_zero, Nat.zero_add, hfirst]
      have h1pos : 1 ≤ (rle w)[1].2 := hval.pos _ (List.getElem_mem _)
      have hw1 : w[1] = (rle w)[1].1 := by
        have := getElem_expandRLE_of_run (rs := rle w) (idx := 1) (off := 0)
          (by omega) (by omega) (by rw [hexp, hs1]; omega)
        simpa [hexp, hs1] using this
      rw [hw0, hw1]
      exact hch 0 (by omega)
    · set L := (rle w).length with hL_def
      have hLfull : runStart (rle w) L = w.length := by rw [runStart_length, hexp]
      have hlast' : ((rle w)[L - 1]'(by omega)).2 = 1 := hlast
      have hstepLast : runStart (rle w) L = runStart (rle w) (L - 1) + 1 := by
        have := runStart_succ (rle w) (idx := L - 1) (by omega)
        rw [hlast'] at this
        simpa [show L - 1 + 1 = L by omega] using this
      have hprev_pos : 1 ≤ ((rle w)[L - 2]'(by omega)).2 := hval.pos _ (List.getElem_mem _)
      have hstepPrev : runStart (rle w) (L - 1) =
          runStart (rle w) (L - 2) + ((rle w)[L - 2]'(by omega)).2 := by
        have := runStart_succ (rle w) (idx := L - 2) (by omega)
        simpa [show L - 2 + 1 = L - 1 by omega] using this
      have hlast1 : w[w.length - 1] = ((rle w)[L - 1]'(by omega)).1 := by
        have h := getElem_expandRLE_of_run (rs := rle w) (idx := L - 1) (off := 0)
          (by omega) (by rw [hlast']; omega) (by rw [hexp]; omega)
        have hget_eq : (expandRLE (rle w))[runStart (rle w) (L - 1) + 0]'(by rw [hexp]; omega) =
            w[w.length - 1] := by
          simp only [hexp]; congr 1; omega
        rw [← hget_eq, h]
      have hlast2 : w[w.length - 2] = ((rle w)[L - 2]'(by omega)).1 := by
        have h := getElem_expandRLE_of_run (rs := rle w) (idx := L - 2)
          (off := ((rle w)[L - 2]'(by omega)).2 - 1)
          (by omega) (by omega) (by rw [hexp]; omega)
        have hget_eq : (expandRLE (rle w))[runStart (rle w) (L - 2) +
            (((rle w)[L - 2]'(by omega)).2 - 1)]'(by rw [hexp]; omega) = w[w.length - 2] := by
          simp only [hexp]; congr 1; omega
        rw [← hget_eq, h]
      rw [hlast2, hlast1]
      have hne := hch (L - 2) (by omega)
      have hget : (rle w)[L - 2 + 1]'(by omega) = (rle w)[L - 1]'(by omega) := by congr 1; omega
      rwa [hget] at hne

/-- Set of matching run indices for a bridge `w` inside `T`. -/
def bridgeRunIdxs {β : Type*} [DecidableEq β] (w T : List β) : Finset ℕ :=
  (Finset.range (rle T).length).filter fun idx =>
    idx + (rle w).length ≤ (rle T).length ∧
    ((rle T)[idx]?.map Prod.fst = (rle w)[0]?.map Prod.fst) ∧
    (listSlice (rle T) (idx + 1) (idx + (rle w).length - 1) =
      listSlice (rle w) 1 ((rle w).length - 1)) ∧
    ((rle T)[idx + (rle w).length - 1]?.map Prod.fst =
      (rle w)[(rle w).length - 1]?.map Prod.fst)

theorem mem_bridgeRunIdxs_iff {β : Type*} [DecidableEq β] {w T : List β}
    (hr2 : 2 ≤ (rle w).length) {idx : ℕ} :
    idx ∈ bridgeRunIdxs w T ↔
      ∃ h : idx + (rle w).length ≤ (rle T).length,
        (rle T)[idx].1 = (rle w)[0].1 ∧
        (∀ j, 1 ≤ j → ∀ (hj' : j + 1 < (rle w).length),
          (rle T)[idx + j]'(by omega) = (rle w)[j]'(by omega)) ∧
        ((rle T)[idx + ((rle w).length - 1)]'(by omega)).1 = (rle w)[(rle w).length - 1].1 := by
  simp only [bridgeRunIdxs, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, hlen, h0, hmid, hlast⟩
    refine ⟨hlen, ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h0
      simpa using h0
    · intro j hj hj'
      have h1 : j - 1 < (listSlice (rle T) (idx + 1) (idx + (rle w).length - 1)).length := by
        rw [length_listSlice _ (by omega)]; omega
      have h2 : j - 1 < (listSlice (rle w) 1 ((rle w).length - 1)).length := by
        rw [length_listSlice _ (by omega)]; omega
      have hget := congrArg (fun l => l[j - 1]?) hmid
      rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
        getElem_listSlice, getElem_listSlice, Option.some.injEq] at hget
      have hl : (rle T)[idx + 1 + (j - 1)]'(by omega) = (rle T)[idx + j]'(by omega) := by
        congr 1; omega
      have hr : (rle w)[1 + (j - 1)]'(by omega) = (rle w)[j]'(by omega) := by congr 1; omega
      rw [hl, hr] at hget
      exact hget
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hlast
      simp only [Option.map_some, Option.some.injEq] at hlast
      have hl : (rle T)[idx + (rle w).length - 1]'(by omega) =
          (rle T)[idx + ((rle w).length - 1)]'(by omega) := by congr 1; omega
      rwa [hl] at hlast
  · rintro ⟨hlen, h0, hmid, hlast⟩
    refine ⟨by omega, hlen, ?_, ?_, ?_⟩
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp [h0]
    · refine List.ext_getElem
        (by rw [length_listSlice _ (by omega), length_listSlice _ (by omega)]; omega)
        fun k hk₁ hk₂ => ?_
      rw [length_listSlice _ (by omega)] at hk₂
      rw [getElem_listSlice, getElem_listSlice]
      have h := hmid (1 + k) (by omega) (by omega)
      have hl : (rle T)[idx + 1 + k]'(by omega) = (rle T)[idx + (1 + k)]'(by omega) := by
        congr 1; omega
      rw [hl]
      exact h
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      have hl : (rle T)[idx + (rle w).length - 1]'(by omega) =
          (rle T)[idx + ((rle w).length - 1)]'(by omega) := by congr 1; omega
      rw [hl]
      exact hlast

/-- Key bijection: for any bridge `w`, occurrences of `w` in `T` are in bijection with
`bridgeRunIdxs w T`, sending run index `idx` to `runStart (rle T) (idx + 1) - 1`. -/
theorem countOcc_eq_card_bridgeRunIdxs {β : Type*} [DecidableEq β] {w T : List β}
    (hw : IsBridge w) :
    countOcc w T = (bridgeRunIdxs w T).card := by
  obtain ⟨hr2, hfirst, hlast⟩ := isBridge_iff_rle.mp hw
  have hr := isValidRLE_rle w
  have ht := isValidRLE_rle T
  have hexp_w := expandRLE_rle w
  have hexp_T := expandRLE_rle T
  symm
  refine Finset.card_bij (fun idx _ => runStart (rle T) (idx + 1) - 1) ?_ ?_ ?_
  · intro idx hidx
    obtain ⟨hlen, h0, hmid, hlast_ch⟩ := (mem_bridgeRunIdxs_iff hr2).mp hidx
    have hpos_idx : 1 ≤ (rle T)[idx].2 := ht.pos _ (List.getElem_mem _)
    have hpos_last : 1 ≤ ((rle T)[idx + ((rle w).length - 1)]'(by omega)).2 :=
      ht.pos _ (List.getElem_mem _)
    have hstep := runStart_succ (rle T) (by omega : idx < (rle T).length)
    have hleT : runStart (rle T) (idx + 1) - 1 ≤ T.length := by
      have := runStart_le_length (rle T) (idx + 1)
      rw [hexp_T] at this
      omega
    rw [mem_occPositions_iff]
    refine ⟨hleT, ?_⟩
    have hpre : expandRLE (rle w) <+:
        (expandRLE (rle T)).drop (runStart (rle T) (idx + 1) - 1) := by
      rw [expandRLE_isPrefix_drop_expandRLE_iff hr ht hr2]
      exact ⟨idx, hlen, by rw [hfirst]; omega, by rw [hfirst]; exact hpos_idx, h0, hmid,
        hlast_ch, by rw [hlast]; exact hpos_last⟩
    rwa [hexp_w, hexp_T] at hpre
  · intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨hlen₁, -⟩ := (mem_bridgeRunIdxs_iff hr2).mp hi₁
    obtain ⟨hlen₂, -⟩ := (mem_bridgeRunIdxs_iff hr2).mp hi₂
    have hp₁ : 1 ≤ runStart (rle T) (i₁ + 1) := by
      have := runStart_succ (rle T) (by omega : i₁ < (rle T).length)
      have := ht.pos _ (List.getElem_mem (by omega : i₁ < (rle T).length))
      omega
    have hp₂ : 1 ≤ runStart (rle T) (i₂ + 1) := by
      have := runStart_succ (rle T) (by omega : i₂ < (rle T).length)
      have := ht.pos _ (List.getElem_mem (by omega : i₂ < (rle T).length))
      omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := runStart_strictMono ht.pos (i := i₁ + 1) (j := i₂ + 1) (by omega) (by omega)
      omega
    · have := runStart_strictMono ht.pos (i := i₂ + 1) (j := i₁ + 1) (by omega) (by omega)
      omega
  · intro pos hpos
    rw [mem_occPositions_iff] at hpos
    rcases hpos with ⟨-, hpre⟩
    rw [← hexp_w, ← hexp_T, expandRLE_isPrefix_drop_expandRLE_iff hr ht hr2] at hpre
    obtain ⟨idx, hlen, hpos_eq, -, h0, hmid, hlast_ch, -⟩ := hpre
    refine ⟨idx, (mem_bridgeRunIdxs_iff hr2).mpr ⟨hlen, h0, hmid, hlast_ch⟩, ?_⟩
    rw [hfirst] at hpos_eq
    omega

/-- Construct the bridge string formed from runs `ts[idx .. idx + len - 1]` of a valid RLE `ts`
(for `len ≥ 2`), with the first and last run exponents truncated to `1`. -/
def bridgeFromRuns {β : Type*} (ts : List (β × ℕ)) (idx len : ℕ) : List β :=
  if h : 2 ≤ len ∧ idx + len ≤ ts.length then
    expandRLE ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + len - 1) ++
      [(ts[idx + len - 1].1, 1)])
  else []

/-- Helper for indexing `(a :: mid ++ [b])` at index `0`, interior indices, and last index. -/
private theorem getElem_cons_mid_last_zero {γ : Type*} (a b : γ) (mid : List γ) :
    (a :: mid ++ [b])[0]'(by simp) = a := rfl

private theorem getElem_cons_mid_last_mid {γ : Type*} (a b : γ) (mid : List γ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ mid.length) :
    (a :: mid ++ [b])[j]'(by simp; omega) = mid[j - 1]'(by omega) := by
  cases j with
  | zero => omega
  | succ j' =>
    simp [List.getElem_append_left (by omega : j' < mid.length)]

private theorem getElem_cons_mid_last_end {γ : Type*} (a b : γ) (mid : List γ) :
    (a :: mid ++ [b])[mid.length + 1]'(by simp) = b := by
  simp [List.getElem_append_right le_rfl]

/-- The RLE of `bridgeFromRuns ts idx len` is the exact truncated run window. -/
theorem rle_bridgeFromRuns {β : Type*} [DecidableEq β] {ts : List (β × ℕ)} (ht : IsValidRLE ts)
    {idx len : ℕ} (h2 : 2 ≤ len) (hlen : idx + len ≤ ts.length) :
    rle (bridgeFromRuns ts idx len) =
      (ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + len - 1) ++ [(ts[idx + len - 1].1, 1)] := by
  have hcond : 2 ≤ len ∧ idx + len ≤ ts.length := ⟨h2, hlen⟩
  simp only [bridgeFromRuns, hcond]
  set mid := listSlice ts (idx + 1) (idx + len - 1)
  have hmid_val : IsValidRLE mid := ht.infix (listSlice_isInfix _ _ _)
  have hch := List.isChain_iff_getElem.mp ht.chain
  have hlen_mid : mid.length = len - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  have hval : IsValidRLE ((ts[idx].1, 1) :: mid ++ [(ts[idx + len - 1].1, 1)]) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | hp | rfl
      · exact le_rfl
      · exact hmid_val.pos p hp
      · exact le_rfl
    · rw [List.cons_append]
      cases hmid_eq : mid with
      | nil =>
        have hlen2 : len = 2 := by rw [hmid_eq] at hlen_mid; simp at hlen_mid; omega
        subst hlen2
        rw [List.nil_append, List.isChain_cons_cons]
        have hget : ts[idx + 2 - 1]'(by omega) = ts[idx + 1]'(by omega) := by congr 1
        rw [hget]
        exact ⟨hch idx (by omega), List.IsChain.singleton _⟩
      | cons m₀ mrest =>
        have hlen3 : 3 ≤ len := by rw [hmid_eq] at hlen_mid; simp at hlen_mid; omega
        have hm0 : m₀ = ts[idx + 1]'(by omega) := by
          have h0lt : 0 < mid.length := by omega
          have h := getElem_listSlice ts (idx + 1) (idx + len - 1) 0 h0lt
          have hget0 : mid[0]'h0lt = m₀ := by simp [hmid_eq]
          rw [← hget0]
          simpa using h
        have hleft : IsValidRLE ((ts[idx].1, 1) :: mid) := by
          refine ⟨fun p hp => ?_, ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact le_rfl
            · exact hmid_val.pos p hp
          · rw [hmid_eq, List.isChain_cons_cons]
            exact ⟨hm0 ▸ hch idx (by omega), by rw [← hmid_eq]; exact hmid_val.chain⟩
        have hjoin : (((ts[idx].1, 1) :: mid).getLast (List.cons_ne_nil _ _)).1 ≠
            ts[idx + len - 1].1 := by
          have hne_mid : mid ≠ [] := by rw [hmid_eq]; exact List.cons_ne_nil _ _
          rw [List.getLast_cons hne_mid, List.getLast_eq_getElem]
          have hlt_sl : mid.length - 1 < (listSlice ts (idx + 1) (idx + len - 1)).length := by
            change mid.length - 1 < mid.length; omega
          have hget := getElem_listSlice ts (idx + 1) (idx + len - 1) (mid.length - 1) hlt_sl
          change ((listSlice ts (idx + 1) (idx + len - 1))[mid.length - 1]'hlt_sl).1 ≠ _
          rw [hget]
          have hidx_eq : ts[idx + 1 + (mid.length - 1)]'(by omega) =
              ts[idx + len - 2]'(by omega) := by congr 1; omega
          rw [hidx_eq]
          have hne := hch (idx + len - 2) (by omega)
          have hidx2 : ts[idx + len - 2 + 1]'(by omega) = ts[idx + len - 1]'(by omega) := by
            congr 1; omega
          rwa [hidx2] at hne
        have happ := hleft.append (rs₂ := [(ts[idx + len - 1].1, 1)])
          ⟨by simp, List.IsChain.singleton _⟩ fun _ _ => hjoin
        simpa [List.cons_append, hmid_eq] using happ.chain
  exact rle_expandRLE hval

/-- `bridgeFromRuns ts idx len` is a bridge of RLE size `len`, occurring in `expandRLE ts` at run
index `idx`. -/
theorem isBridge_bridgeFromRuns {β : Type*} [DecidableEq β] {ts : List (β × ℕ)}
    (ht : IsValidRLE ts) {idx len : ℕ} (h2 : 2 ≤ len) (hlen : idx + len ≤ ts.length) :
    IsBridge (bridgeFromRuns ts idx len) ∧
      rleSize (bridgeFromRuns ts idx len) = len ∧
      bridgeFromRuns ts idx len <:+: expandRLE ts := by
  have hr := rle_bridgeFromRuns ht h2 hlen
  have hmid_len : (listSlice ts (idx + 1) (idx + len - 1)).length = len - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  have hlen_r : (rle (bridgeFromRuns ts idx len)).length = len := by
    rw [hr]; simp [hmid_len]; omega
  have hget0 : (rle (bridgeFromRuns ts idx len))[0]'(by omega) = (ts[idx].1, 1) := by
    simp only [hr, getElem_cons_mid_last_zero]
  have hgetLast : (rle (bridgeFromRuns ts idx len))[len - 1]'(by omega) =
      (ts[idx + len - 1].1, 1) := by
    have h1 := getElem_cons_mid_last_end (ts[idx].1, 1) (ts[idx + len - 1].1, 1)
      (listSlice ts (idx + 1) (idx + len - 1))
    have heq_idx : (listSlice ts (idx + 1) (idx + len - 1)).length + 1 = len - 1 := by omega
    have h2' : ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + len - 1) ++
        [(ts[idx + len - 1].1, 1)])[len - 1]'(by simp [hmid_len]; omega) =
        (ts[idx + len - 1].1, 1) := by
      simpa [heq_idx] using h1
    simpa only [hr] using h2'
  have hgetMid : ∀ j, 1 ≤ j → ∀ (hj' : j + 1 < len),
      (rle (bridgeFromRuns ts idx len))[j]'(by omega) = ts[idx + j]'(by omega) := by
    intro j hj hj'
    have h1 := getElem_cons_mid_last_mid (ts[idx].1, 1) (ts[idx + len - 1].1, 1)
      (listSlice ts (idx + 1) (idx + len - 1)) hj (by omega)
    have h2' := getElem_listSlice ts (idx + 1) (idx + len - 1) (j - 1) (by omega)
    have h3 : ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + len - 1) ++
        [(ts[idx + len - 1].1, 1)])[j]'(by simp [hmid_len]; omega) = ts[idx + j]'(by omega) := by
      rw [h1, h2']
      congr 1; omega
    simpa only [hr] using h3
  have hbr : IsBridge (bridgeFromRuns ts idx len) := by
    rw [isBridge_iff_rle]
    refine ⟨by omega, by rw [hget0], ?_⟩
    have hget : (rle (bridgeFromRuns ts idx len))[
        (rle (bridgeFromRuns ts idx len)).length - 1]'(by omega) = (ts[idx + len - 1].1, 1) := by
      simpa [hlen_r] using hgetLast
    rw [hget]
  have hinf : bridgeFromRuns ts idx len <:+: expandRLE ts := by
    rw [← expandRLE_rle (bridgeFromRuns ts idx len),
      isInfix_expandRLE_ge_two_iff (isValidRLE_rle _) ht (by omega)]
    refine ⟨idx, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hget0]; exact ht.pos _ (List.getElem_mem _)
    · rw [hget0]
    · intro j hj hj'
      exact (hgetMid j hj (by omega)).symm
    · have hget : (rle (bridgeFromRuns ts idx len))[
          (rle (bridgeFromRuns ts idx len)).length - 1]'(by omega) = (ts[idx + len - 1].1, 1) := by
        simpa [hlen_r] using hgetLast
      have hidx_eq : ts[idx + ((rle (bridgeFromRuns ts idx len)).length - 1)]'(by omega) =
          ts[idx + len - 1]'(by omega) := by congr 1; omega
      rw [hget, hidx_eq]
    · have hget : (rle (bridgeFromRuns ts idx len))[
          (rle (bridgeFromRuns ts idx len)).length - 1]'(by omega) = (ts[idx + len - 1].1, 1) := by
        simpa [hlen_r] using hgetLast
      rw [hget]
      exact ht.pos _ (List.getElem_mem _)
  exact ⟨hbr, hlen_r, hinf⟩

/-- `idx ∈ bridgeRunIdxs (bridgeFromRuns (rle T) idx len) T` for any valid window. -/
theorem mem_bridgeRunIdxs_bridgeFromRuns {β : Type*} [DecidableEq β] {T : List β}
    {idx len : ℕ} (h2 : 2 ≤ len) (hlen : idx + len ≤ (rle T).length) :
    idx ∈ bridgeRunIdxs (bridgeFromRuns (rle T) idx len) T := by
  have ht := isValidRLE_rle T
  have hr := rle_bridgeFromRuns ht h2 hlen
  have hmid_len : (listSlice (rle T) (idx + 1) (idx + len - 1)).length = len - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  have hlen_r : (rle (bridgeFromRuns (rle T) idx len)).length = len := by
    rw [hr]; simp [hmid_len]; omega
  rw [mem_bridgeRunIdxs_iff (by omega)]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp only [hr, getElem_cons_mid_last_zero]
  · intro j hj hj'
    have h1 := getElem_cons_mid_last_mid ((rle T)[idx].1, 1) ((rle T)[idx + len - 1].1, 1)
      (listSlice (rle T) (idx + 1) (idx + len - 1)) hj (by omega)
    have h2' := getElem_listSlice (rle T) (idx + 1) (idx + len - 1) (j - 1) (by omega)
    have h3 : (((rle T)[idx].1, 1) :: listSlice (rle T) (idx + 1) (idx + len - 1) ++
        [((rle T)[idx + len - 1].1, 1)])[j]'(by simp [hmid_len]; omega) =
        (rle T)[idx + j]'(by omega) := by
      rw [h1, h2']; congr 1; omega
    have h4 : (rle (bridgeFromRuns (rle T) idx len))[j]'(by omega) =
        (rle T)[idx + j]'(by omega) := by simpa only [hr] using h3
    exact h4.symm
  · have h1 := getElem_cons_mid_last_end ((rle T)[idx].1, 1) ((rle T)[idx + len - 1].1, 1)
      (listSlice (rle T) (idx + 1) (idx + len - 1))
    have heq_idx : (listSlice (rle T) (idx + 1) (idx + len - 1)).length + 1 = len - 1 := by omega
    have h2' : (((rle T)[idx].1, 1) :: listSlice (rle T) (idx + 1) (idx + len - 1) ++
        [((rle T)[idx + len - 1].1, 1)])[len - 1]'(by simp [hmid_len]; omega) =
        ((rle T)[idx + len - 1].1, 1) := by simpa [heq_idx] using h1
    have hget1 : (rle (bridgeFromRuns (rle T) idx len))[
        (rle (bridgeFromRuns (rle T) idx len)).length - 1]'(by omega) =
        ((rle T)[idx + len - 1].1, 1) := by
      have h3 : (rle (bridgeFromRuns (rle T) idx len))[len - 1]'(by omega) =
          ((rle T)[idx + len - 1].1, 1) := by simpa only [hr] using h2'
      simpa [hlen_r] using h3
    have hget2 : (rle T)[idx + ((rle (bridgeFromRuns (rle T) idx len)).length - 1)]'(by omega) =
        (rle T)[idx + len - 1]'(by omega) := by congr 1; omega
    rw [hget1, hget2]

/-- Any bridge `w` matching `T` at run index `idx` equals
`bridgeFromRuns (rle T) idx (rleSize w)`. -/
theorem eq_bridgeFromRuns_of_mem_bridgeRunIdxs {β : Type*} [DecidableEq β] {w T : List β}
    (hw : IsBridge w) {idx : ℕ} (hidx : idx ∈ bridgeRunIdxs w T) :
    w = bridgeFromRuns (rle T) idx (rleSize w) := by
  obtain ⟨hr2, hfirst, hlast⟩ := isBridge_iff_rle.mp hw
  obtain ⟨hlen, h0, hmid, hlast_ch⟩ := (mem_bridgeRunIdxs_iff hr2).mp hidx
  have ht := isValidRLE_rle T
  conv_lhs => rw [← expandRLE_rle w]
  conv_rhs => rw [← expandRLE_rle (bridgeFromRuns (rle T) idx (rleSize w))]
  congr 1
  rw [rle_bridgeFromRuns ht (len := rleSize w) hr2 hlen]
  have hsz : rleSize w = (rle w).length := rfl
  have hmid_len : (listSlice (rle T) (idx + 1) (idx + rleSize w - 1)).length =
      (rle w).length - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  refine List.ext_getElem
    (by simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
          hmid_len]; omega)
    fun j hj₁ hj₂ => ?_
  by_cases hj0 : j = 0
  · subst hj0
    rw [getElem_cons_mid_last_zero]
    ext
    · exact h0.symm
    · exact hfirst
  · by_cases hjl : j = (rle w).length - 1
    · subst hjl
      have h1 := getElem_cons_mid_last_end ((rle T)[idx].1, 1)
        ((rle T)[idx + rleSize w - 1].1, 1)
        (listSlice (rle T) (idx + 1) (idx + rleSize w - 1))
      have heq_idx : (listSlice (rle T) (idx + 1) (idx + rleSize w - 1)).length + 1 =
          (rle w).length - 1 := by omega
      have h2' : (((rle T)[idx].1, 1) :: listSlice (rle T) (idx + 1) (idx + rleSize w - 1) ++
          [((rle T)[idx + rleSize w - 1].1, 1)])[(rle w).length - 1]'hj₂ =
          ((rle T)[idx + rleSize w - 1].1, 1) := by simpa only [heq_idx] using h1
      rw [h2']
      ext
      · have hget : (rle T)[idx + rleSize w - 1]'(by omega) =
            (rle T)[idx + ((rle w).length - 1)]'(by omega) := by congr 1; omega
        rw [hget]
        exact hlast_ch.symm
      · exact hlast
    · have h1 := getElem_cons_mid_last_mid ((rle T)[idx].1, 1)
        ((rle T)[idx + rleSize w - 1].1, 1)
        (listSlice (rle T) (idx + 1) (idx + rleSize w - 1)) (j := j) (by omega)
        (by rw [hmid_len]; omega)
      have h2' := getElem_listSlice (rle T) (idx + 1) (idx + rleSize w - 1) (j - 1)
        (by rw [hmid_len]; omega)
      rw [h1, h2']
      have h := hmid j (by omega) (by omega)
      have hget : (rle T)[idx + 1 + (j - 1)]'(by omega) = (rle T)[idx + j]'(by omega) := by
        congr 1; omega
      rw [hget]
      exact h.symm

/-- All bridge substrings of `sentinelize S` (denoted `ℬ`). -/
def bridgeSubstrings {α : Type*} [DecidableEq α] (S : List α) : Finset (List (Option α)) :=
  (substrings (sentinelize S)).filter IsBridge

/-- Bridge substrings of `sentinelize S` with RLE size `ℓ` (denoted `B_ℓ`). -/
def bridgeSubstringsOfSize {α : Type*} [DecidableEq α] (S : List α) (ℓ : ℕ) :
    Finset (List (Option α)) :=
  (bridgeSubstrings S).filter fun w => rleSize w = ℓ

theorem mem_bridgeSubstrings_iff {α : Type*} [DecidableEq α] {S : List α}
    {w : List (Option α)} :
    w ∈ bridgeSubstrings S ↔ w <:+: sentinelize S ∧ IsBridge w := by
  simp [bridgeSubstrings, mem_substrings_iff]

theorem mem_bridgeSubstringsOfSize_iff {α : Type*} [DecidableEq α] {S : List α} {ℓ : ℕ}
    {w : List (Option α)} :
    w ∈ bridgeSubstringsOfSize S ℓ ↔ w <:+: sentinelize S ∧ IsBridge w ∧ rleSize w = ℓ := by
  simp [bridgeSubstringsOfSize, mem_bridgeSubstrings_iff, and_assoc]

/-- The single-step inner bridge operator `w^(1)` (`main.tex:268-274`). -/
def shrinkBridgeOnce {β : Type*} [DecidableEq β] (w : List β) : List β :=
  let rs := rle w
  if h : rs.length ≤ 2 then []
  else if h3 : rs.length = 3 then
    [rs[1].1]
  else
    expandRLE ((rs[1].1, 1) :: listSlice rs 2 (rs.length - 2) ++ [(rs[rs.length - 2].1, 1)])

/-- Iterated inner bridge operator `w^(t)` (`main.tex:274`). -/
def shrinkBridge {β : Type*} [DecidableEq β] (t : ℕ) (w : List β) : List β :=
  shrinkBridgeOnce^[t] w

@[simp] theorem shrinkBridge_zero {β : Type*} [DecidableEq β] (w : List β) :
    shrinkBridge 0 w = w := by
  simp [shrinkBridge]

theorem shrinkBridge_succ {β : Type*} [DecidableEq β] (t : ℕ) (w : List β) :
    shrinkBridge (t + 1) w = shrinkBridgeOnce (shrinkBridge t w) := by
  rw [shrinkBridge, Function.iterate_succ_apply', shrinkBridge]

theorem shrinkBridge_succ_left {β : Type*} [DecidableEq β] (t : ℕ) (w : List β) :
    shrinkBridge (t + 1) w = shrinkBridge t (shrinkBridgeOnce w) := by
  rw [shrinkBridge, Function.iterate_succ_apply, shrinkBridge]

/-- For `R(w) ≥ 4`, `shrinkBridgeOnce w` equals `bridgeFromRuns (rle w) 1 (rleSize w - 2)`. -/
theorem shrinkBridgeOnce_eq_bridgeFromRuns {β : Type*} [DecidableEq β] {w : List β}
    (h4 : 4 ≤ rleSize w) :
    shrinkBridgeOnce w = bridgeFromRuns (rle w) 1 (rleSize w - 2) := by
  have h4' : 4 ≤ (rle w).length := h4
  unfold shrinkBridgeOnce bridgeFromRuns
  dsimp only
  split
  · omega
  · split
    · omega
    · split
      · simp only [rleSize_eq_length_rle, Nat.add_sub_cancel_left]
      · exfalso; simp only [rleSize_eq_length_rle] at *; omega

/-- For `R(w) ≥ 4`, `shrinkBridgeOnce w` is a bridge of RLE size `R(w) - 2` and a substring
of `w`. -/
theorem shrinkBridgeOnce_props {β : Type*} [DecidableEq β] {w : List β} (h4 : 4 ≤ rleSize w) :
    IsBridge (shrinkBridgeOnce w) ∧
      rleSize (shrinkBridgeOnce w) = rleSize w - 2 ∧
      shrinkBridgeOnce w <:+: w := by
  have h4' : 4 ≤ (rle w).length := h4
  rw [shrinkBridgeOnce_eq_bridgeFromRuns h4]
  have h := isBridge_bridgeFromRuns (isValidRLE_rle w) (idx := 1) (len := rleSize w - 2)
    (by rw [rleSize_eq_length_rle]; omega) (by rw [rleSize_eq_length_rle]; omega)
  rwa [expandRLE_rle] at h

/-- When `4 ≤ rleSize w`, `rle (shrinkBridgeOnce w)` is the middle `R(w) - 2` runs with endpoints
truncated to `1`. -/
theorem rle_shrinkBridgeOnce {β : Type*} [DecidableEq β] {w : List β} (h4 : 4 ≤ rleSize w) :
    rle (shrinkBridgeOnce w) =
      (((rle w)[1]'(by rw [rleSize_eq_length_rle] at h4; omega)).1, 1) ::
        listSlice (rle w) 2 ((rle w).length - 2) ++
        [(((rle w)[(rle w).length - 2]'(by rw [rleSize_eq_length_rle] at h4; omega)).1, 1)] := by
  have h4' : 4 ≤ (rle w).length := h4
  rw [shrinkBridgeOnce_eq_bridgeFromRuns h4]
  have h := rle_bridgeFromRuns (isValidRLE_rle w) (idx := 1) (len := rleSize w - 2)
    (by rw [rleSize_eq_length_rle]; omega) (by rw [rleSize_eq_length_rle]; omega)
  have h1 : 1 + (rleSize w - 2) - 1 = (rle w).length - 2 := by rw [rleSize_eq_length_rle]; omega
  simpa [h1] using h

/-- `shrinkBridgeOnce (bridgeFromRuns ts idx (len + 2)) = bridgeFromRuns ts (idx + 1) len` for
`len ≥ 2`. -/
theorem shrinkBridgeOnce_bridgeFromRuns {β : Type*} [DecidableEq β] {ts : List (β × ℕ)}
    (ht : IsValidRLE ts) {idx len : ℕ} (h2 : 2 ≤ len) (hlen : idx + (len + 2) ≤ ts.length) :
    shrinkBridgeOnce (bridgeFromRuns ts idx (len + 2)) = bridgeFromRuns ts (idx + 1) len := by
  have hprops := isBridge_bridgeFromRuns ht (idx := idx) (len := len + 2) (by omega) hlen
  have h4 : 4 ≤ rleSize (bridgeFromRuns ts idx (len + 2)) := by omega
  have hr := rle_bridgeFromRuns ht (idx := idx) (len := len + 2) (by omega) hlen
  have hmid_big : (listSlice ts (idx + 1) (idx + (len + 2) - 1)).length = len := by
    rw [length_listSlice _ (by omega)]; omega
  have hr_len : (rle (bridgeFromRuns ts idx (len + 2))).length = len + 2 := hprops.2.1
  have hmid_sm1 : (listSlice (rle (bridgeFromRuns ts idx (len + 2))) 2
      ((rle (bridgeFromRuns ts idx (len + 2))).length - 2)).length = len - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  have hmid_sm2 : (listSlice ts (idx + 1 + 1) (idx + 1 + len - 1)).length = len - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  have hget_r : ∀ k, 1 ≤ k → ∀ (hk2 : k + 1 < len + 2),
      (rle (bridgeFromRuns ts idx (len + 2)))[k]'(by omega) = ts[idx + k]'(by omega) := by
    intro k hk1 hk2
    have h1 := getElem_cons_mid_last_mid (ts[idx].1, 1) (ts[idx + (len + 2) - 1].1, 1)
      (listSlice ts (idx + 1) (idx + (len + 2) - 1)) hk1 (by omega)
    have h2' := getElem_listSlice ts (idx + 1) (idx + (len + 2) - 1) (k - 1) (by omega)
    have h3 : ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + (len + 2) - 1) ++
        [(ts[idx + (len + 2) - 1].1, 1)])[k]'(by
          simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
            hmid_big]; omega) =
        ts[idx + k]'(by omega) := by
      rw [h1, h2']; congr 1; omega
    simpa only [hr] using h3
  rw [← expandRLE_rle (shrinkBridgeOnce _), ← expandRLE_rle (bridgeFromRuns ts (idx + 1) len)]
  congr 1
  rw [rle_shrinkBridgeOnce h4, rle_bridgeFromRuns ht h2 (by omega)]
  refine List.ext_getElem
    (by simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
          hmid_sm1, hmid_sm2])
    fun j hj₁ hj₂ => ?_
  have hj_lt : j < len := by
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_nil,
      hmid_sm2] at hj₂
    omega
  by_cases hj0 : j = 0
  · subst hj0
    rw [getElem_cons_mid_last_zero, getElem_cons_mid_last_zero, hget_r 1 (le_refl 1) (by omega)]
  · by_cases hjl : j = len - 1
    · subst hjl
      have hl1 := getElem_cons_mid_last_end
        (((rle (bridgeFromRuns ts idx (len + 2)))[1]'(by omega)).1, 1)
        (((rle (bridgeFromRuns ts idx (len + 2)))[
          (rle (bridgeFromRuns ts idx (len + 2))).length - 2]'(by omega)).1, 1)
        (listSlice (rle (bridgeFromRuns ts idx (len + 2))) 2
          ((rle (bridgeFromRuns ts idx (len + 2))).length - 2))
      have hl2 := getElem_cons_mid_last_end
        (ts[idx + 1].1, 1) (ts[idx + 1 + len - 1].1, 1)
        (listSlice ts (idx + 1 + 1) (idx + 1 + len - 1))
      have hidx1 : (listSlice (rle (bridgeFromRuns ts idx (len + 2))) 2
          ((rle (bridgeFromRuns ts idx (len + 2))).length - 2)).length + 1 = len - 1 := by omega
      have hidx2 : (listSlice ts (idx + 1 + 1) (idx + 1 + len - 1)).length + 1 = len - 1 := by omega
      have hl1' : ((((rle (bridgeFromRuns ts idx (len + 2)))[1]'(by omega)).1, 1) ::
          listSlice (rle (bridgeFromRuns ts idx (len + 2))) 2
            ((rle (bridgeFromRuns ts idx (len + 2))).length - 2) ++
          [(((rle (bridgeFromRuns ts idx (len + 2)))[
            (rle (bridgeFromRuns ts idx (len + 2))).length - 2]'(by omega)).1, 1)])[len - 1]'hj₁ =
          (((rle (bridgeFromRuns ts idx (len + 2)))[
            (rle (bridgeFromRuns ts idx (len + 2))).length - 2]'(by omega)).1, 1) := by
        simpa [hidx1] using hl1
      have hl2' : ((ts[idx + 1].1, 1) :: listSlice ts (idx + 1 + 1) (idx + 1 + len - 1) ++
          [(ts[idx + 1 + len - 1].1, 1)])[len - 1]'hj₂ = (ts[idx + 1 + len - 1].1, 1) := by
        simpa only [hidx2] using hl2
      rw [hl1', hl2']
      have hlast1 : (rle (bridgeFromRuns ts idx (len + 2)))[
          (rle (bridgeFromRuns ts idx (len + 2))).length - 2]'(by omega) =
          (rle (bridgeFromRuns ts idx (len + 2)))[len]'(by omega) := by congr 1; omega
      rw [hlast1, hget_r len (by omega) (by omega)]
      have hlast2 : ts[idx + len]'(by omega) = ts[idx + 1 + len - 1]'(by omega) := by
        congr 1; omega
      rw [hlast2]
    · have hm1 := getElem_cons_mid_last_mid
        (((rle (bridgeFromRuns ts idx (len + 2)))[1]'(by omega)).1, 1)
        (((rle (bridgeFromRuns ts idx (len + 2)))[
          (rle (bridgeFromRuns ts idx (len + 2))).length - 2]'(by omega)).1, 1)
        (listSlice (rle (bridgeFromRuns ts idx (len + 2))) 2
          ((rle (bridgeFromRuns ts idx (len + 2))).length - 2)) (j := j) (by omega)
        (by rw [hmid_sm1]; omega)
      have hm2 := getElem_cons_mid_last_mid
        (ts[idx + 1].1, 1) (ts[idx + 1 + len - 1].1, 1)
        (listSlice ts (idx + 1 + 1) (idx + 1 + len - 1)) (j := j) (by omega)
        (by rw [hmid_sm2]; omega)
      rw [hm1, hm2, getElem_listSlice, getElem_listSlice]
      rw [hget_r (2 + (j - 1)) (by omega) (by omega)]
      congr 1; omega

/-- Iterated shrinking drops RLE size by `2 * t` whenever `2 * t + 2 ≤ rleSize w`. -/
theorem shrinkBridge_props {β : Type*} [DecidableEq β] {w : List β} {t : ℕ}
    (ht : 2 * t + 2 ≤ rleSize w) (hw : IsBridge w) :
    IsBridge (shrinkBridge t w) ∧
      rleSize (shrinkBridge t w) = rleSize w - 2 * t ∧
      shrinkBridge t w <:+: w := by
  induction t with
  | zero => exact ⟨hw, by simp, List.infix_refl w⟩
  | succ t ih =>
    obtain ⟨hbr, hsz, hinf⟩ := ih (by omega)
    have h4 : 4 ≤ rleSize (shrinkBridge t w) := by omega
    obtain ⟨hbr', hsz', hinf'⟩ := shrinkBridgeOnce_props h4
    rw [shrinkBridge_succ]
    exact ⟨hbr', by omega, hinf'.trans hinf⟩

/-- If `shrinkBridgeOnce w` is a bridge, then `4 ≤ rleSize w`. -/
theorem four_le_rleSize_of_isBridge_shrinkBridgeOnce {β : Type*} [DecidableEq β] {w : List β}
    (h : IsBridge (shrinkBridgeOnce w)) : 4 ≤ rleSize w := by
  by_contra hlt
  push Not at hlt
  have hbr : rleSize (shrinkBridgeOnce w) ≥ 2 := (isBridge_iff_rle.mp h).1
  by_cases h2 : (rle w).length ≤ 2
  · simp [shrinkBridgeOnce, h2] at hbr
  · have h3 : (rle w).length = 3 := by rw [rleSize_eq_length_rle] at hlt; omega
    have heq : shrinkBridgeOnce w = [((rle w)[1]'(by omega)).1] := by
      simp [shrinkBridgeOnce, h3]
    rw [heq, rleSize_singleton] at hbr
    omega

/-- The sentinelized empty string `$$` has RLE `[(none, 2)]`. -/
theorem rle_sentinelize_nil {α : Type*} [DecidableEq α] :
    rle (sentinelize ([] : List α)) = [(none, 2)] := by
  simpa [sentinelize] using rle_pair_eq (none : Option α)

/-- The sentinelized empty string `$$` has RLE size `1`. -/
theorem rleSize_sentinelize_nil {α : Type*} [DecidableEq α] :
    rleSize (sentinelize ([] : List α)) = 1 := by
  rw [rleSize_eq_length_rle, rle_sentinelize_nil]; rfl

private theorem shrinkBridge_rleSize_le_one {β : Type*} [DecidableEq β] (t : ℕ) {w : List β}
    (hw : rleSize w ≤ 1) : rleSize (shrinkBridge t w) ≤ 1 := by
  induction t generalizing w with
  | zero => simpa using hw
  | succ t ih =>
    rw [shrinkBridge_succ_left]
    have hle2 : (rle w).length ≤ 2 := by rw [rleSize_eq_length_rle] at hw; omega
    have hemp : shrinkBridgeOnce w = [] := by simp [shrinkBridgeOnce, hle2]
    rw [hemp]
    exact ih (by simp)

/-- If `w` and `w^(t)` are both bridges, then `2 * t + 2 ≤ R(w)` and `R(w^(t)) = R(w) - 2 * t`. -/
theorem rleSize_of_isBridge_shrinkBridge {β : Type*} [DecidableEq β] {w : List β} {t : ℕ}
    (hw : IsBridge w) (hbr : IsBridge (shrinkBridge t w)) :
    2 * t + 2 ≤ rleSize w ∧ rleSize (shrinkBridge t w) = rleSize w - 2 * t := by
  induction t generalizing w with
  | zero => exact ⟨(isBridge_iff_rle.mp hw).1, by simp⟩
  | succ t ih =>
    rw [shrinkBridge_succ_left] at hbr ⊢
    have h4 : 4 ≤ rleSize w := by
      by_contra hlt
      push Not at hlt
      have hsmall : rleSize (shrinkBridgeOnce w) ≤ 1 := by
        by_cases h2 : (rle w).length ≤ 2
        · simp [shrinkBridgeOnce, h2]
        · have h3 : (rle w).length = 3 := by rw [rleSize_eq_length_rle] at hlt; omega
          have heq : shrinkBridgeOnce w = [((rle w)[1]'(by omega)).1] := by
            simp [shrinkBridgeOnce, h3]
          rw [heq, rleSize_singleton]
      have hbad := shrinkBridge_rleSize_le_one t hsmall
      have hgood : 2 ≤ rleSize (shrinkBridge t (shrinkBridgeOnce w)) := (isBridge_iff_rle.mp hbr).1
      omega
    obtain ⟨hbr1, hsz1, -⟩ := shrinkBridgeOnce_props h4
    obtain ⟨h2t, hsz⟩ := ih hbr1 hbr
    exact ⟨by omega, by omega⟩

end StringsAndBridges

/-! ### Minimal absent words and the five-way partition (Section 2.3) -/

section MAWs

/-- `w` is a minimal absent word (MAW) for string `S` (`main.tex:284-289`): `w` is non-empty,
does not occur in `S`, and every proper substring of `w` occurs in `S`. -/
structure IsMAW {α : Type*} (S w : List α) : Prop where
  /-- A MAW is non-empty. -/
  ne_nil : w ≠ []
  /-- A MAW does not occur as a substring of `S`. -/
  not_infix : ¬ (w <:+: S)
  /-- Every proper substring of `w` occurs in `S`. -/
  proper_infix : ∀ v, v <:+: w → v ≠ w → v <:+: S

private theorem singleton_isInfix_iff {α : Type*} {a : α} {S : List α} :
    [a] <:+: S ↔ a ∈ S := by
  constructor
  · intro h; exact h.subset List.mem_cons_self
  · intro h
    rcases List.append_of_mem h with ⟨l₁, l₂, rfl⟩
    exact ⟨l₁, l₂, by simp⟩

/-- Alternative characterization of MAWs of length 1 (`main.tex:292-293`). -/
theorem isMAW_singleton_iff {α : Type*} {S : List α} {a : α} :
    IsMAW S [a] ↔ a ∉ S := by
  constructor
  · intro h hmem
    exact h.not_infix (singleton_isInfix_iff.mpr hmem)
  · intro hnot
    refine ⟨List.cons_ne_nil _ _, fun h => hnot (singleton_isInfix_iff.mp h), fun v hinf hne => ?_⟩
    cases v with
    | nil => exact List.nil_infix
    | cons x xs =>
      have hlen := hinf.length_le
      simp only [List.length_cons, List.length_nil] at hlen
      have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hxs
      have hx : x = a := List.mem_singleton.mp (hinf.subset List.mem_cons_self)
      subst hx
      exact absurd rfl hne

/-- Alternative characterization of MAWs of length `≥ 2` (`main.tex:290-291`): `aub` is a MAW for
`S` iff `aub` does not occur in `S` while both `au` and `ub` occur in `S`. -/
theorem isMAW_cons_append_singleton_iff {α : Type*} {S : List α} {a b : α} {u : List α} :
    IsMAW S (a :: u ++ [b]) ↔
      ¬ (a :: u ++ [b] <:+: S) ∧ (a :: u <:+: S) ∧ (u ++ [b] <:+: S) := by
  constructor
  · intro h
    refine ⟨h.not_infix, h.proper_infix (a :: u) ?_ ?_, h.proper_infix (u ++ [b]) ?_ ?_⟩
    · exact ⟨[], [b], by simp⟩
    · intro heq; have := congrArg List.length heq; simp at this
    · exact ⟨[a], [], by simp⟩
    · intro heq; have := congrArg List.length heq; simp at this
  · rintro ⟨hnot, hau, hub⟩
    refine ⟨List.cons_ne_nil _ _, hnot, fun v hinf hne => ?_⟩
    rcases hinf with ⟨l₁, l₂, hEq⟩
    cases l₁ with
    | nil =>
      cases l₂ with
      | nil => simp only [List.nil_append, List.append_nil] at hEq; exact absurd hEq hne
      | cons y l₂' =>
        have hdrop := congrArg List.dropLast hEq
        rw [List.nil_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil y l₂'),
          List.dropLast_append_of_ne_nil (List.cons_ne_nil b []),
          List.dropLast_singleton, List.append_nil] at hdrop
        have hv_pre : v <:+: a :: u := ⟨[], (y :: l₂').dropLast, by simpa using hdrop⟩
        exact hv_pre.trans hau
    | cons x l₁' =>
      have htail := congrArg List.tail hEq
      simp only [List.cons_append, List.tail_cons] at htail
      have hv_sub : v <:+: u ++ [b] := ⟨l₁', l₂, htail⟩
      exact hv_sub.trans hub

/-- Equivalent decidable characterization of `IsMAW S w`. -/
theorem isMAW_iff_dropLast_tail {α : Type*} {S w : List α} :
    IsMAW S w ↔ w ≠ [] ∧ ¬ (w <:+: S) ∧ (w.dropLast <:+: S) ∧ (w.tail <:+: S) := by
  cases w with
  | nil => exact ⟨fun h => absurd rfl h.ne_nil, fun h => absurd rfl h.1⟩
  | cons a rest =>
    cases rest with
    | nil =>
      simp [isMAW_singleton_iff, singleton_isInfix_iff]
    | cons c rest' =>
      have hne : c :: rest' ≠ [] := List.cons_ne_nil _ _
      set u := (c :: rest').dropLast
      set b := (c :: rest').getLast hne
      have hsplit : c :: rest' = u ++ [b] := (List.dropLast_append_getLast hne).symm
      have hw : a :: c :: rest' = a :: u ++ [b] := by rw [List.cons_append, ← hsplit]
      have hdl : (a :: u ++ [b]).dropLast = a :: u := by
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b []),
          List.dropLast_singleton, List.append_nil]
      have htl : (a :: u ++ [b]).tail = u ++ [b] := rfl
      rw [hw, isMAW_cons_append_singleton_iff, hdl, htl]
      simp

instance instDecidablePredIsMAW {α : Type*} [DecidableEq α] (S : List α) :
    DecidablePred (IsMAW S) := fun w =>
  decidable_of_iff _ (isMAW_iff_dropLast_tail (S := S) (w := w)).symm

section Types

variable {α : Type*} [DecidableEq α]

/-- Type-1 MAW predicate (`main.tex:297`): `R(w) = 1`. -/
def IsType1 (w : List α) : Prop := rleSize w = 1

/-- Type-2 MAW predicate (`main.tex:298`): `R(w) = 2` and `|w| = 2` (`u = ε`). -/
def IsType2 (w : List α) : Prop := rleSize w = 2 ∧ w.length = 2

/-- Type-3 MAW predicate (`main.tex:299`): `R(w) = 3` and `w` is a bridge. -/
def IsType3 (w : List α) : Prop := rleSize w = 3 ∧ IsBridge w

/-- Type-4 MAW predicate (`main.tex:300`): `R(w) ≥ 4` and `w` is a bridge. -/
def IsType4 (w : List α) : Prop := 4 ≤ rleSize w ∧ IsBridge w

/-- Type-5 MAW predicate (`main.tex:301`): `R(w) ≥ 2`, `|w| ≥ 3`, and `¬ IsBridge w`. -/
def IsType5 (w : List α) : Prop := 2 ≤ rleSize w ∧ 3 ≤ w.length ∧ ¬ IsBridge w

theorem isType1_iff {w : List α} : IsType1 w ↔ rleSize w = 1 := Iff.rfl

theorem isType2_iff {w : List α} : IsType2 w ↔ rleSize w = 2 ∧ w.length = 2 := Iff.rfl

theorem isType3_iff {w : List α} : IsType3 w ↔ rleSize w = 3 ∧ IsBridge w := Iff.rfl

theorem isType4_iff {w : List α} : IsType4 w ↔ 4 ≤ rleSize w ∧ IsBridge w := Iff.rfl

theorem isType5_iff {w : List α} :
    IsType5 w ↔ 2 ≤ rleSize w ∧ 3 ≤ w.length ∧ ¬ IsBridge w := Iff.rfl

instance instDecidablePredIsType1 : DecidablePred (IsType1 (α := α)) := fun w =>
  inferInstanceAs (Decidable (rleSize w = 1))

instance instDecidablePredIsType2 : DecidablePred (IsType2 (α := α)) := fun w =>
  inferInstanceAs (Decidable (rleSize w = 2 ∧ w.length = 2))

instance instDecidablePredIsType3 : DecidablePred (IsType3 (α := α)) := fun w =>
  inferInstanceAs (Decidable (rleSize w = 3 ∧ IsBridge w))

instance instDecidablePredIsType4 : DecidablePred (IsType4 (α := α)) := fun w =>
  inferInstanceAs (Decidable (4 ≤ rleSize w ∧ IsBridge w))

instance instDecidablePredIsType5 : DecidablePred (IsType5 (α := α)) := fun w =>
  inferInstanceAs (Decidable (2 ≤ rleSize w ∧ 3 ≤ w.length ∧ ¬ IsBridge w))

/-- Literal correspondence of `IsType2` with `main.tex:298`: `ab` with `a ≠ b`. -/
theorem isType2_iff_pair {w : List α} :
    IsType2 w ↔ ∃ a b : α, a ≠ b ∧ w = [a, b] := by
  constructor
  · rintro ⟨hr2, hlen2⟩
    rcases List.length_eq_two.mp hlen2 with ⟨a, b, rfl⟩
    refine ⟨a, b, ?_, rfl⟩
    intro hab; subst hab; rw [rleSize_pair_eq] at hr2; omega
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨rleSize_pair_ne hab, rfl⟩

omit [DecidableEq α] in
/-- Decomposition helper for lists of length `≥ 3` into `a :: u ++ [b]` with `u ≠ []`. -/
private theorem decomp_ge_three {w : List α} (hw3 : 3 ≤ w.length) :
    ∃ (a b : α) (u : List α) (hu : u ≠ []),
      w = a :: u ++ [b] ∧
      w[0] = a ∧ w[1] = u[0]'(List.length_pos_of_ne_nil hu) ∧
      w[w.length - 2] = u[u.length - 1]'(by have := List.length_pos_of_ne_nil hu; omega) ∧
      w[w.length - 1] = b := by
  cases w with
  | nil => simp at hw3
  | cons a rest =>
    have hrest : 2 ≤ rest.length := by simp at hw3; omega
    have hne_rest : rest ≠ [] := List.ne_nil_of_length_pos (by omega)
    set u := rest.dropLast
    set b := rest.getLast hne_rest
    have hu_len : u.length = rest.length - 1 := by simp [u]
    have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsplit : rest = u ++ [b] := (List.dropLast_append_getLast hne_rest).symm
    have hw_eq : a :: rest = a :: u ++ [b] := by rw [List.cons_append, ← hsplit]
    have hlen_eq : (a :: rest).length = u.length + 2 := by simp [hsplit]
    refine ⟨a, b, u, hu_ne, hw_eq, rfl, ?_, ?_, ?_⟩
    · simp only [List.getElem_cons_succ, hsplit,
        List.getElem_append_left (List.length_pos_of_ne_nil hu_ne)]
    · have hu_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu_ne
      have hidx1 : (a :: rest).length - 2 = (u.length - 1) + 1 := by omega
      have hget : (a :: rest)[(a :: rest).length - 2] =
          (a :: rest)[(u.length - 1) + 1]'(by omega) := by congr 1
      rw [hget, List.getElem_cons_succ]
      have hget2 : rest[u.length - 1]'(by omega) = (u ++ [b])[u.length - 1]'(by simp; omega) := by
        simp only [hsplit]
      rw [hget2, List.getElem_append_left (by omega)]
    · have hidx2 : (a :: rest).length - 1 = u.length + 1 := by omega
      have hget : (a :: rest)[(a :: rest).length - 1] = (a :: rest)[u.length + 1]'(by omega) := by
        congr 1
      rw [hget]
      simp only [List.getElem_cons_succ, hsplit, List.getElem_append_right le_rfl,
        Nat.sub_self, List.getElem_singleton]

omit [DecidableEq α] in
/-- Endpoint index identities for `a :: u ++ [b]` when `u ≠ []`. -/
private theorem getElem_cons_append_singleton {a b : α} {u : List α} (hu : u ≠ []) :
    ∃ (hw3 : 3 ≤ (a :: u ++ [b]).length),
      (a :: u ++ [b])[0]'(by omega) = a ∧
      (a :: u ++ [b])[1]'(by omega) = u[0]'(List.length_pos_of_ne_nil hu) ∧
      (a :: u ++ [b])[(a :: u ++ [b]).length - 2]'(by omega) =
        u[u.length - 1]'(by have := List.length_pos_of_ne_nil hu; omega) ∧
      (a :: u ++ [b])[(a :: u ++ [b]).length - 1]'(by omega) = b := by
  have hu_pos : 1 ≤ u.length := List.length_pos_of_ne_nil hu
  have hw3 : 3 ≤ (a :: u ++ [b]).length := by simp; omega
  obtain ⟨a', b', u', hu', hEq', hw0, hw1, hwl2, hwl1⟩ := decomp_ge_three hw3
  have ha_eq : a' = a := by simpa using hw0.symm
  have hsplit : u ++ [b] = u' ++ [b'] := by
    have := congrArg List.tail hEq'
    simpa using this
  have hb_eq : b' = b := by
    have := congrArg (fun l => l.getLast?) hsplit
    simp at this; exact this.symm
  have hu_eq : u' = u := by
    have := congrArg List.dropLast hsplit
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b []),
      List.dropLast_append_of_ne_nil (List.cons_ne_nil b' []),
      List.dropLast_singleton, List.dropLast_singleton,
      List.append_nil, List.append_nil] at this
    exact this.symm
  subst ha_eq; subst hb_eq; subst hu_eq
  exact ⟨hw3, hw0, hw1, hwl2, hwl1⟩

/-- Literal correspondence of `IsType3` with `main.tex:299`. -/
theorem isType3_iff_bridge_decomp {w : List α} :
    IsType3 w ↔ ∃ (a b : α) (u : List α) (hu : u ≠ []),
      w = a :: u ++ [b] ∧ rleSize w = 3 ∧
      a ≠ u[0]'(List.length_pos_of_ne_nil hu) ∧
      b ≠ u[u.length - 1]'(by have := List.length_pos_of_ne_nil hu; omega) := by
  constructor
  · rintro ⟨hr3, hbr⟩
    have h0 := hbr.head_ne
    have hl := hbr.last_ne
    have hw3 : 3 ≤ w.length := by have := rleSize_le_length w; omega
    obtain ⟨a, b, u, hu, hEq, hw0, hw1, hwl2, hwl1⟩ := decomp_ge_three hw3
    refine ⟨a, b, u, hu, hEq, hr3, ?_, ?_⟩
    · rwa [hw0, hw1] at h0
    · rw [hwl2, hwl1] at hl; exact hl.symm
  · rintro ⟨a, b, u, hu, rfl, hr3, ha, hb⟩
    obtain ⟨hw3, hw0, hw1, hwl2, hwl1⟩ := getElem_cons_append_singleton (a := a) (b := b) hu
    refine ⟨hr3, by omega, ?_, ?_⟩
    · rw [hw0, hw1]; exact ha
    · rw [hwl2, hwl1]; exact hb.symm

/-- Literal correspondence of `IsType4` with `main.tex:300`. -/
theorem isType4_iff_bridge_decomp {w : List α} :
    IsType4 w ↔ ∃ (a b : α) (u : List α) (hu : u ≠ []),
      w = a :: u ++ [b] ∧ 4 ≤ rleSize w ∧
      a ≠ u[0]'(List.length_pos_of_ne_nil hu) ∧
      b ≠ u[u.length - 1]'(by have := List.length_pos_of_ne_nil hu; omega) := by
  constructor
  · rintro ⟨hr4, hbr⟩
    have h0 := hbr.head_ne
    have hl := hbr.last_ne
    have hw3 : 3 ≤ w.length := by have := rleSize_le_length w; omega
    obtain ⟨a, b, u, hu, hEq, hw0, hw1, hwl2, hwl1⟩ := decomp_ge_three hw3
    refine ⟨a, b, u, hu, hEq, hr4, ?_, ?_⟩
    · rwa [hw0, hw1] at h0
    · rw [hwl2, hwl1] at hl; exact hl.symm
  · rintro ⟨a, b, u, hu, rfl, hr4, ha, hb⟩
    obtain ⟨hw3, hw0, hw1, hwl2, hwl1⟩ := getElem_cons_append_singleton (a := a) (b := b) hu
    refine ⟨hr4, by omega, ?_, ?_⟩
    · rw [hw0, hw1]; exact ha
    · rw [hwl2, hwl1]; exact hb.symm

/-- Literal correspondence of `IsType5` with `main.tex:301`. -/
theorem isType5_iff_decomp {w : List α} :
    IsType5 w ↔ ∃ (a b : α) (u : List α) (hu : u ≠ []),
      w = a :: u ++ [b] ∧ 2 ≤ rleSize w ∧
      (a = u[0]'(List.length_pos_of_ne_nil hu) ∨
        b = u[u.length - 1]'(by have := List.length_pos_of_ne_nil hu; omega)) := by
  constructor
  · rintro ⟨hr2, hw3, hnbr⟩
    obtain ⟨a, b, u, hu, hEq, hw0, hw1, hwl2, hwl1⟩ := decomp_ge_three hw3
    refine ⟨a, b, u, hu, hEq, hr2, ?_⟩
    by_contra hneither
    push Not at hneither
    apply hnbr
    exact ⟨by omega, by rw [hw0, hw1]; exact hneither.1, by rw [hwl2, hwl1]; exact hneither.2.symm⟩
  · rintro ⟨a, b, u, hu, rfl, hr2, hdisj⟩
    obtain ⟨hw3, hw0, hw1, hwl2, hwl1⟩ := getElem_cons_append_singleton (a := a) (b := b) hu
    refine ⟨hr2, hw3, fun hbr => ?_⟩
    rcases hdisj with ha | hb
    · exact hbr.head_ne (by rw [hw0, hw1]; exact ha)
    · exact hbr.last_ne (by rw [hwl2, hwl1]; exact hb.symm)

/-- Every non-empty string satisfies one of `IsType1`, …, `IsType5`. -/
theorem types_exhaustive {w : List α} (hne : w ≠ []) :
    IsType1 w ∨ IsType2 w ∨ IsType3 w ∨ IsType4 w ∨ IsType5 w := by
  have hpos : 1 ≤ rleSize w := by
    have : rleSize w ≠ 0 := by rwa [ne_eq, rleSize_eq_zero_iff]
    omega
  by_cases h1 : rleSize w = 1
  · exact Or.inl h1
  · by_cases h2 : rleSize w = 2
    · have hw2 : 2 ≤ w.length := by have := rleSize_le_length w; omega
      by_cases hlen2 : w.length = 2
      · exact Or.inr (Or.inl ⟨h2, hlen2⟩)
      · right; right; right; right
        refine ⟨by omega, by omega, fun hbr => ?_⟩
        obtain ⟨_, hf, hl⟩ := isBridge_iff_rle.mp hbr
        have hlen_w : w.length = ((rle w).map Prod.snd).sum := by
          rw [← length_expandRLE, expandRLE_rle]
        rcases List.length_eq_two.mp h2 with ⟨p, q, hpq⟩
        simp only [hpq, List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons,
          List.length_nil, Nat.reduceAdd, show 2 - 1 = 1 from rfl] at hf hl
        rw [hpq] at hlen_w
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf, hl] at hlen_w
        omega
    · by_cases h3 : rleSize w = 3
      · by_cases hbr : IsBridge w
        · exact Or.inr (Or.inr (Or.inl ⟨h3, hbr⟩))
        · have hw3 : 3 ≤ w.length := by have := rleSize_le_length w; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hw3, hbr⟩)))
      · by_cases hbr : IsBridge w
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hbr⟩)))
        · have hw3 : 3 ≤ w.length := by have := rleSize_le_length w; omega
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, hw3, hbr⟩)))

section FiniteAlphabet

variable [Fintype α]

/-- The finite set `\MAW(S)` of all minimal absent words for `S`. -/
def mawSet (S : List α) : Finset (List α) :=
  ((Finset.univ.image fun a : α => [a]) ∪
    ((substrings S) ×ˢ S.toFinset).image fun p => p.1 ++ [p.2]).filter (IsMAW S)

/-- Exact membership characterization of `mawSet S`. -/
theorem mem_mawSet_iff {S w : List α} : w ∈ mawSet S ↔ IsMAW S w := by
  simp only [mawSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_product, mem_substrings_iff, List.mem_toFinset, Prod.exists]
  constructor
  · exact And.right
  · intro hmaw
    refine ⟨?_, hmaw⟩
    have hne := hmaw.ne_nil
    by_cases h1 : w.length = 1
    · rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
      exact Or.inl ⟨a, rfl⟩
    · have h2 : 2 ≤ w.length := by have := List.length_pos_of_ne_nil hne; omega
      have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      have hdl_inf : w.dropLast <:+: S :=
        hmaw.proper_infix w.dropLast ⟨[], [w.getLast hne], by simp [hsplit]⟩ fun h => by
          have := congrArg List.length h; simp at this; omega
      have hlast_inf : [w.getLast hne] <:+: S :=
        hmaw.proper_infix [w.getLast hne] ⟨w.dropLast, [], by simp [hsplit]⟩ fun h => by
          have := congrArg List.length h; simp at this; omega
      exact Or.inr ⟨w.dropLast, w.getLast hne, ⟨hdl_inf, singleton_isInfix_iff.mp hlast_inf⟩,
        hsplit⟩

/-- Type-1 MAWs `ℳ₁(S)`. -/
def M1 (S : List α) : Finset (List α) := (mawSet S).filter IsType1

/-- Type-2 MAWs `ℳ₂(S)`. -/
def M2 (S : List α) : Finset (List α) := (mawSet S).filter IsType2

/-- Type-3 MAWs `ℳ₃(S)`. -/
def M3 (S : List α) : Finset (List α) := (mawSet S).filter IsType3

/-- Type-4 MAWs `ℳ₄(S)`. -/
def M4 (S : List α) : Finset (List α) := (mawSet S).filter IsType4

/-- Type-5 MAWs `ℳ₅(S)`. -/
def M5 (S : List α) : Finset (List α) := (mawSet S).filter IsType5

theorem mem_M1_iff {S w : List α} : w ∈ M1 S ↔ IsMAW S w ∧ IsType1 w := by
  simp [M1, mem_mawSet_iff]

theorem mem_M2_iff {S w : List α} : w ∈ M2 S ↔ IsMAW S w ∧ IsType2 w := by
  simp [M2, mem_mawSet_iff]

theorem mem_M3_iff {S w : List α} : w ∈ M3 S ↔ IsMAW S w ∧ IsType3 w := by
  simp [M3, mem_mawSet_iff]

theorem mem_M4_iff {S w : List α} : w ∈ M4 S ↔ IsMAW S w ∧ IsType4 w := by
  simp [M4, mem_mawSet_iff]

theorem mem_M5_iff {S w : List α} : w ∈ M5 S ↔ IsMAW S w ∧ IsType5 w := by
  simp [M5, mem_mawSet_iff]

/-- The five MAW type subsets `ℳ₁, ℳ₂, ℳ₃, ℳ₄, ℳ₅` are pairwise disjoint. -/
theorem maw_partition_pairwise_disjoint (S : List α) :
    Disjoint (M1 S) (M2 S) ∧ Disjoint (M1 S) (M3 S) ∧ Disjoint (M1 S) (M4 S) ∧
    Disjoint (M1 S) (M5 S) ∧ Disjoint (M2 S) (M3 S) ∧ Disjoint (M2 S) (M4 S) ∧
    Disjoint (M2 S) (M5 S) ∧ Disjoint (M3 S) (M4 S) ∧ Disjoint (M3 S) (M5 S) ∧
    Disjoint (M4 S) (M5 S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [Finset.disjoint_left]
    intro w h₁ h₂
    simp only [mem_M1_iff, mem_M2_iff, mem_M3_iff, mem_M4_iff, mem_M5_iff,
      IsType1, IsType2, IsType3, IsType4, IsType5] at h₁ h₂
    first | omega | exact h₂.2.2.2 h₁.2.2

/-- The union of `ℳ₁, ℳ₂, ℳ₃, ℳ₄, ℳ₅` is `MAW(S)`. -/
theorem maw_partition_union (S : List α) :
    M1 S ∪ M2 S ∪ M3 S ∪ M4 S ∪ M5 S = mawSet S := by
  ext w
  simp only [Finset.mem_union, mem_M1_iff, mem_M2_iff, mem_M3_iff, mem_M4_iff, mem_M5_iff,
    mem_mawSet_iff]
  constructor
  · rintro ((((h | h) | h) | h) | h) <;> exact h.1
  · intro hmaw
    rcases types_exhaustive hmaw.ne_nil with h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hmaw, h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hmaw, h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hmaw, h⟩))
    · exact Or.inl (Or.inr ⟨hmaw, h⟩)
    · exact Or.inr ⟨hmaw, h⟩

/-- Cardinality of `MAW(S)` is the sum of the cardinalities of `ℳ₁, …, ℳ₅`. -/
theorem card_mawSet_eq_sum (S : List α) :
    (mawSet S).card =
      (M1 S).card + (M2 S).card + (M3 S).card + (M4 S).card + (M5 S).card := by
  obtain ⟨d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ := maw_partition_pairwise_disjoint S
  rw [← maw_partition_union S]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_union_of_disjoint]
    · rw [Finset.card_union_of_disjoint]
      · rw [Finset.card_union_of_disjoint d12]
      · exact Finset.disjoint_union_left.mpr ⟨d13, d23⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d14, d24⟩, d34⟩
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d15, d25⟩, d35⟩, d45⟩

end FiniteAlphabet

end Types

end MAWs

end Papers.arxiv_2202_13591
