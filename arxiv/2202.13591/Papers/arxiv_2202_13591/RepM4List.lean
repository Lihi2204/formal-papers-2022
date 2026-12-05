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

public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import Papers.arxiv_2202_13591.RepM4Math
public import Papers.arxiv_2202_13591.WordRAMUtil

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Section 5.4: Singly-Linked List Invariant and Subroutines for Algorithm 1

This module defines the register allocation, singly-linked cursor list invariant `HoldsSList`,
row-filter specifications (`rowKeep`, `rowEmit`), and Word-RAM execution lemmas for the elementary
subroutines of **Algorithm 1** (`alg_M4_enumerate`, `main.tex:967-985`) in
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`).

## Main definitions

- `HoldsSList`, `HoldsSListSeg`: singly-linked cursor list invariants for `C_R` in
  `[scrBase, scrBase + |V_R'| + 1)`.
- `rowKeep`, `rowEmit`: specifications of the surviving `C_R` list and emitted quadruples after
  scanning one left vertex `v_L`.
- `d4InitListCode`, `d4SkipAdjCode`, `d4NonEdgeCode`, `d4CurPrefCode`, `d4LoadNextCode`,
  `d4EdgeOrNonEdgeCode`: `Fin 20` Word-RAM subroutines for Algorithm 1.

## Main results

- `d4InitListCode_exec`: initializes `C_R = [0, ..., nR - 1]` in `6 * nR + 5` instructions.
- `d4SkipAdjCode_exec`, `d4NonEdgeCode_exec`, `d4CurPrefCode_exec`, `d4LoadNextCode_exec`,
  `d4EdgeOrNonEdgeCode_edge_exec`, `d4EdgeOrNonEdgeCode_nonEdge_exec`: step execution lemmas.
- `rowEmit_eq_m4RowQuads`: equivalence between cursor-list emission and `m4RowQuads`.
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

/-! ### Register allocation and elementary Word-RAM subroutines for Algorithm 1 -/

/-- Input-stream cursor register for `𝒟₄` (aliased to `regIn`). -/
abbrev d4Ptr : Fin 20 := regIn
/-- Constant `0` register for `𝒟₄`. -/
abbrev d4Zero : Fin 20 := ⟨4, by omega⟩
/-- Constant `1` register for `𝒟₄`. -/
abbrev d4One : Fin 20 := ⟨5, by omega⟩
/-- Remaining active bridge graphs counter for `𝒟₄`. -/
abbrev d4WRem : Fin 20 := ⟨6, by omega⟩
/-- Current bridge RLE size `rleSize w₀ + 1` register for `𝒟₄`. -/
abbrev d4Rw : Fin 20 := ⟨7, by omega⟩
/-- Remaining left-vertex rows counter for `𝒟₄`. -/
abbrev d4LRem : Fin 20 := ⟨8, by omega⟩
/-- Base address of `d4RightFlat S w₀` register for `𝒟₄`. -/
abbrev d4RBase : Fin 20 := ⟨9, by omega⟩
/-- Current left character `a.val` register for `𝒟₄`. -/
abbrev d4A : Fin 20 := ⟨10, by omega⟩
/-- Current left exponent `e_L` register for `𝒟₄`. -/
abbrev d4EL : Fin 20 := ⟨11, by omega⟩
/-- Current `maxER(v_L)` register for `𝒟₄`. -/
abbrev d4MaxER : Fin 20 := ⟨12, by omega⟩
/-- End address of the current row's adjacency list for `𝒟₄`. -/
abbrev d4AdjEnd : Fin 20 := ⟨13, by omega⟩
/-- Previous linked-list node (`0` for header, `j + 1` for vertex `j`) for `𝒟₄`. -/
abbrev d4Prev : Fin 20 := ⟨14, by omega⟩
/-- Current linked-list node (`0` for nil, `j + 1` for vertex `j`) for `𝒟₄`. -/
abbrev d4Cur : Fin 20 := ⟨15, by omega⟩
/-- Current right-vertex index `j` register for `𝒟₄`. -/
abbrev d4J : Fin 20 := ⟨16, by omega⟩
/-- First scratch register for `𝒟₄`. -/
abbrev d4Tmp1 : Fin 20 := ⟨17, by omega⟩
/-- Second scratch register for `𝒟₄`. -/
abbrev d4Tmp2 : Fin 20 := ⟨18, by omega⟩
/-- Saved successor node `next[cur]` register for `𝒟₄`. -/
abbrev d4Next : Fin 20 := ⟨19, by omega⟩

/-- Initializes the singly-linked cursor list `C_R = [0, ..., nR - 1]` in
`[regScr, regScr + d4Tmp1 + 1)`. -/
def d4InitListCode : Code .standard 20 := ram[
  d4J ← #0;
  while d4J < d4Tmp1 do [
    d4Tmp2 ← regScr + d4J;
    d4Next ← d4J + d4One;
    *d4Tmp2 ← d4Next;
    d4J ← d4Next
  ];
  d4Tmp2 ← regScr + d4Tmp1;
  *d4Tmp2 ← d4Zero
]

/-- Advances `d4Ptr` past all adjacency entries `< d4J` in the current row's sorted list. -/
def d4SkipAdjCode : Code .standard 20 := ram[
  d4Tmp2 ← #1;
  while d4Zero < d4Tmp2 do [
    if d4Ptr < d4AdjEnd then [
      d4Tmp1 ← *d4Ptr;
      if d4Tmp1 < d4J then [
        d4Ptr ← d4Ptr + d4One
      ] else [
        d4Tmp2 ← #0
      ]
    ] else [
      d4Tmp2 ← #0
    ]
  ]
]

/-- Handles a non-edge `(v_L, v_R[j])`: deletes `j` from `C_R` if `maxEL[j] < e_L`, or emits the
corresponding MAW quadruple otherwise. -/
def d4NonEdgeCode : Code .standard 20 := ram[
  d4Tmp1 ← d4J + d4J;
  d4Tmp1 ← d4Tmp1 + d4J;
  d4Tmp1 ← d4RBase + d4Tmp1;
  d4Tmp1 ← d4Tmp1 + d4One;
  d4Tmp2 ← *d4Tmp1;
  if d4Tmp2 < d4EL then [
    d4Tmp1 ← regScr + d4Prev;
    *d4Tmp1 ← d4Next;
    d4Cur ← d4Next
  ] else [
    d4Tmp1 ← d4Tmp1 + d4One;
    d4Tmp2 ← *d4Tmp1;
    *regOut ← d4A;
    regOut ← regOut + d4One;
    *regOut ← d4EL;
    regOut ← regOut + d4One;
    *regOut ← d4Tmp2;
    regOut ← regOut + d4One;
    *regOut ← d4Rw;
    regOut ← regOut + d4One;
    d4Prev ← d4Cur;
    d4Cur ← d4Next
  ]
]

/-- Computes `j = cur - 1` and loads `e_R[j]` into `d4Tmp2`. -/
def d4CurPrefCode : Code .standard 20 := ram[
  d4J ← d4Cur - d4One;
  d4Tmp1 ← d4J + d4J;
  d4Tmp1 ← d4Tmp1 + d4J;
  d4Tmp1 ← d4RBase + d4Tmp1;
  d4Tmp2 ← *d4Tmp1
]

/-- Loads `next[cur]` from `mem[regScr + d4Cur]` into `d4Next`. -/
def d4LoadNextCode : Code .standard 20 := ram[
  d4Tmp1 ← regScr + d4Cur;
  d4Next ← *d4Tmp1
]

/-- Tests whether `d4J` is the current adjacency entry at `d4Ptr`, advancing past edges and invoking
`d4NonEdgeCode` on non-edges. -/
def d4EdgeOrNonEdgeCode : Code .standard 20 := ram[
  if d4Ptr < d4AdjEnd then [
    d4Tmp1 ← *d4Ptr;
    if d4Tmp1 = d4J then [
      d4Ptr ← d4Ptr + d4One;
      d4Prev ← d4Cur;
      d4Cur ← d4Next
    ] else [
      ⟪d4NonEdgeCode⟫
    ]
  ] else [
    ⟪d4NonEdgeCode⟫
  ]
]

/-! ### Singly-linked list invariant `HoldsSList` for Algorithm 1's `C_R` -/

/-- `HoldsSList scrBase head C mem` holds when the singly-linked list stored in
`mem[scrBase + ...]` starting from link pointer `head` visits the indices `C : List ℕ` (each
encoded as `j + 1`) in exact order and terminates with `0`. -/
def HoldsSList (scrBase head : ℕ) : List ℕ → (ℕ → ℕ) → Prop
  | [], mem => mem (scrBase + head) = 0
  | j :: rest, mem => mem (scrBase + head) = j + 1 ∧ HoldsSList scrBase (j + 1) rest mem

/-- `HoldsSListSeg scrBase head C tail mem` holds for a prefix segment of the singly-linked cursor
list starting at `head` and ending at node link `tail`. -/
def HoldsSListSeg (scrBase head : ℕ) : List ℕ → ℕ → (ℕ → ℕ) → Prop
  | [], tail, _ => head = tail
  | j :: rest, tail, mem =>
    mem (scrBase + head) = j + 1 ∧ HoldsSListSeg scrBase (j + 1) rest tail mem

/-- Unfolding `HoldsSList` on the empty list. -/
theorem holdsSList_nil_iff (scrBase head : ℕ) (mem : ℕ → ℕ) :
    HoldsSList scrBase head [] mem ↔ mem (scrBase + head) = 0 := Iff.rfl

/-- Unfolding `HoldsSList` on a nonempty list. -/
theorem holdsSList_cons_iff (scrBase head j : ℕ) (rest : List ℕ) (mem : ℕ → ℕ) :
    HoldsSList scrBase head (j :: rest) mem ↔
      mem (scrBase + head) = j + 1 ∧ HoldsSList scrBase (j + 1) rest mem := Iff.rfl

/-- Unfolding `HoldsSListSeg` on the empty prefix. -/
theorem holdsSListSeg_nil_iff (scrBase head tail : ℕ) (mem : ℕ → ℕ) :
    HoldsSListSeg scrBase head [] tail mem ↔ head = tail := Iff.rfl

/-- Memory framing for `HoldsSList`. -/
theorem holdsSList_frame {scrBase head : ℕ} {C : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : HoldsSList scrBase head C m₁)
    (heq : m₂ (scrBase + head) = m₁ (scrBase + head))
    (hrest : ∀ j ∈ C, m₂ (scrBase + (j + 1)) = m₁ (scrBase + (j + 1))) :
    HoldsSList scrBase head C m₂ := by
  induction C generalizing head with
  | nil => simpa [HoldsSList, heq] using h
  | cons j rest ih =>
    refine ⟨by rw [heq]; exact h.1, ih h.2 (hrest j List.mem_cons_self) fun k hk =>
      hrest k (List.mem_cons_of_mem _ hk)⟩

/-- Memory framing for `HoldsSListSeg`. -/
theorem holdsSListSeg_frame {scrBase head tail : ℕ} {C : List ℕ} {m₁ m₂ : ℕ → ℕ}
    (h : HoldsSListSeg scrBase head C tail m₁)
    (hhead : C ≠ [] → m₂ (scrBase + head) = m₁ (scrBase + head))
    (hrest : ∀ j ∈ C.dropLast, m₂ (scrBase + (j + 1)) = m₁ (scrBase + (j + 1))) :
    HoldsSListSeg scrBase head C tail m₂ := by
  induction C generalizing head with
  | nil => exact h
  | cons j rest ih =>
    refine ⟨by rw [hhead (List.cons_ne_nil _ _)]; exact h.1, ?_⟩
    cases rest with
    | nil => exact h.2
    | cons k ks =>
      exact ih h.2 (fun _ => hrest j (by simp)) fun u hu =>
        hrest u (by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil k ks), hu])

/-- Appending one linked node extends `HoldsSListSeg`. -/
theorem holdsSListSeg_append_one {scrBase head tail j : ℕ} {C : List ℕ} {mem : ℕ → ℕ}
    (hseg : HoldsSListSeg scrBase head C tail mem) (hlink : mem (scrBase + tail) = j + 1) :
    HoldsSListSeg scrBase head (C ++ [j]) (j + 1) mem := by
  induction C generalizing head with
  | nil => subst hseg; exact ⟨hlink, rfl⟩
  | cons u us ih => exact ⟨hseg.1, ih hseg.2⟩

/-- Concatenating a prefix segment and suffix yields `HoldsSList`. -/
theorem holdsSList_of_seg {scrBase head tail : ℕ} {C₁ C₂ : List ℕ} {mem : ℕ → ℕ}
    (hseg : HoldsSListSeg scrBase head C₁ tail mem)
    (hsuf : HoldsSList scrBase tail C₂ mem) :
    HoldsSList scrBase head (C₁ ++ C₂) mem := by
  induction C₁ generalizing head with
  | nil => subst hseg; exact hsuf
  | cons u us ih => exact ⟨hseg.1, ih hseg.2⟩

/-- Every pointer read by a strictly increasing prefix segment lies strictly before `tail`. -/
theorem holdsSListSeg_mem_lt_tail {scrBase head tail : ℕ} {C : List ℕ} {mem : ℕ → ℕ}
    (hseg : HoldsSListSeg scrBase head C tail mem) (hsort : C.Pairwise (· < ·))
    (hh : ∀ x ∈ C, head ≤ x) :
    (C ≠ [] → head < tail) ∧ (∀ j ∈ C.dropLast, j + 1 < tail) := by
  induction C generalizing head with
  | nil => simp
  | cons u us ih =>
    cases us with
    | nil =>
      have htu : u + 1 = tail := hseg.2
      have hhu : head ≤ u := hh u List.mem_cons_self
      exact ⟨fun _ => by omega, by simp⟩
    | cons v vs =>
      rw [List.pairwise_cons] at hsort
      have hih := ih hseg.2 hsort.2 fun x hx => by
        have := hsort.1 x hx; omega
      have hlt_t : u + 1 < tail := hih.1 (List.cons_ne_nil _ _)
      have hhu : head ≤ u := hh u List.mem_cons_self
      refine ⟨fun _ => by omega, fun j hj => ?_⟩
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil v vs), List.mem_cons] at hj
      rcases hj with rfl | hj'
      · exact hlt_t
      · exact hih.2 j hj'

private theorem holdsSList_init {scrBase n : ℕ} {mem : ℕ → ℕ}
    (hstep : ∀ t < n, mem (scrBase + t) = t + 1) (hend : mem (scrBase + n) = 0) :
    HoldsSList scrBase 0 (List.range n) mem := by
  have hgen : ∀ k ≤ n, HoldsSList scrBase k ((List.range (n - k)).map (k + ·)) mem := by
    intro k hk
    induction hrem : n - k generalizing k with
    | zero =>
      have hkn : k = n := by omega
      subst hkn; simp [HoldsSList, hend]
    | succ d ih =>
      have hklt : k < n := by omega
      have hrange : (List.range (d + 1)).map (k + ·) =
          k :: (List.range d).map ((k + 1) + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
        congr 1; apply List.map_congr_left; intro t _; simp only [Function.comp_def]; omega
      rw [hrange]
      exact ⟨hstep k hklt, ih (k + 1) (by omega) (by omega)⟩
  simpa using hgen 0 (Nat.zero_le n)

/-! ### Execution proofs for `d4InitListCode` and `d4SkipAdjCode` -/

/-- `d4InitListCode` builds the initial singly-linked list `List.range nR` at `[scrBase, scrBase +
nR + 1)` in at most `6 * nR + 5` instructions, preserving memory outside `[scrBase, scrBase + nR +
1)`. -/
theorem d4InitListCode_exec {w : ℕ} {x : Data 20} {scrBase nR : ℕ}
    (h0 : x.regs d4Zero = 0) (h1 : x.regs d4One = 1)
    (hscr : x.regs regScr = scrBase) (hn : x.regs d4Tmp1 = nR)
    (hfit : Fits w (scrBase + nR + 1)) :
    ∃ y, ExecWithin w d4InitListCode x y (6 * nR + 5) ∧
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4Ptr = x.regs d4Ptr ∧ y.regs regOut = x.regs regOut ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      y.regs d4WRem = x.regs d4WRem ∧ y.regs d4Rw = x.regs d4Rw ∧
      y.regs d4LRem = x.regs d4LRem ∧ y.regs d4RBase = x.regs d4RBase ∧
      HoldsSList scrBase 0 (List.range nR) y.mem ∧
      (∀ addr, addr < scrBase ∨ scrBase + nR + 1 ≤ addr → y.mem addr = x.mem addr) := by
  have hfit0 : Fits w 0 := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold d4InitListCode
  wram_exec [h0, h1, hscr, hn]
  let I (y : Data 20) : Prop :=
    ∃ t ≤ nR,
      y.regs d4J = t ∧ y.regs d4Tmp1 = nR ∧
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4Ptr = x.regs d4Ptr ∧ y.regs regOut = x.regs regOut ∧
      y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      y.regs d4WRem = x.regs d4WRem ∧ y.regs d4Rw = x.regs d4Rw ∧
      y.regs d4LRem = x.regs d4LRem ∧ y.regs d4RBase = x.regs d4RBase ∧
      (∀ u < t, y.mem (scrBase + u) = u + 1) ∧
      (∀ addr, addr < scrBase ∨ scrBase + t ≤ addr → y.mem addr = x.mem addr)
  refine WP.of_spec (ExecWithin.loop_invariant (T := 4) I (fun y => nR - y.regs d4J) ?_ ?_) ?_
  · rintro y ⟨t, htn, hyt, hyn, hy0, hy1, hyptr, hyout, hyscr, hyhdr, hywr, hyrw, hylr, hyrb,
      hset, hymem⟩ hc
    have htlt : t < nR := by simp only [Cond.holds_lt, hyt, hyn] at hc; exact hc
    wram_exec [hyt, hyn, hy0, hy1, hyscr]
    refine ⟨⟨t + 1, by omega, by wram_simp, by wram_simp [hyn], by wram_simp [hy0],
      by wram_simp [hy1], by wram_simp [hyptr], by wram_simp [hyout], by wram_simp [hyscr],
      by wram_simp [hyhdr], by wram_simp [hywr], by wram_simp [hyrw], by wram_simp [hylr],
      by wram_simp [hyrb], ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
    · intro u hu
      by_cases hut : u = t
      · subst hut; wram_simp
      · wram_simp; exact hset u (by omega)
    · wram_simp; exact hymem addr (by omega)
  · refine ⟨0, Nat.zero_le _, by wram_simp, by wram_simp [hn], by wram_simp [h0], by wram_simp [h1],
      by wram_simp, by wram_simp, by wram_simp [hscr], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, fun _ hu => by omega, fun _ _ => rfl⟩
  · rintro y ⟨⟨t, htn, hyt, hyn, hy0, hy1, hyptr, hyout, hyscr, hyhdr, hywr, hyrw, hylr, hyrb,
      hset, hymem⟩, hnc⟩
    have hteq : t = nR := by simp only [Cond.holds_lt, hyt, hyn, not_lt] at hnc; omega
    subst hteq
    wram_exec [hy0, hy1, hyn, hyscr]
    refine ⟨by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hyptr], by wram_simp [hyout],
      by wram_simp [hyscr], by wram_simp [hyhdr], by wram_simp [hywr], by wram_simp [hyrw],
      by wram_simp [hylr], by wram_simp [hyrb], ?_, fun addr had => ?_⟩
    · refine holdsSList_init (fun u hu => ?_) (by wram_simp)
      wram_simp; exact hset u hu
    · wram_simp; exact hymem addr (by omega)

/-- `d4SkipAdjCode` advances `d4Ptr` to the first entry `≥ j` in the sorted adjacency list `adj`,
without modifying memory, in `6 * (idx' - idx) + 10` instructions. -/
theorem d4SkipAdjCode_exec {w : ℕ} {x : Data 20} {adj : List ℕ}
    {adjBase idx j : ℕ} (hsorted : adj.Pairwise (· < ·)) (hidx_le : idx ≤ adj.length)
    (h0 : x.regs d4Zero = 0) (h1 : x.regs d4One = 1)
    (hptr : x.regs d4Ptr = adjBase + idx) (hend : x.regs d4AdjEnd = adjBase + adj.length)
    (hj : x.regs d4J = j)
    (hhold : Block.HoldsList adjBase adj x.mem)
    (hfitA : Fits w (adjBase + adj.length)) (hfit1 : Fits w 1) :
    let idx' := max idx (adj.filter (· < j)).length
    ∃ y, ExecWithin w d4SkipAdjCode x y (6 * (idx' - idx) + 10) ∧
      y.mem = x.mem ∧
      y.regs d4Ptr = adjBase + idx' ∧
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4WRem = x.regs d4WRem ∧ y.regs d4Rw = x.regs d4Rw ∧
      y.regs d4LRem = x.regs d4LRem ∧ y.regs d4RBase = x.regs d4RBase ∧
      y.regs d4A = x.regs d4A ∧ y.regs d4EL = x.regs d4EL ∧
      y.regs d4MaxER = x.regs d4MaxER ∧ y.regs d4AdjEnd = adjBase + adj.length ∧
      y.regs d4Prev = x.regs d4Prev ∧ y.regs d4Cur = x.regs d4Cur ∧
      y.regs d4J = j ∧
      y.regs regOut = x.regs regOut ∧ y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr := by
  set idx0 := (adj.filter (· < j)).length
  set idx' := max idx idx0
  have hpref := sorted_lt_prefix hsorted j
  have hidx0_le : idx0 ≤ adj.length := hpref.2.1
  have hidx'_le : idx' ≤ adj.length := max_le hidx_le hidx0_le
  have hfit0 : Fits w 0 := hfit1.of_le (by omega)
  apply WP.exists_execWithin
  unfold d4SkipAdjCode
  wram_exec [h0, h1, hptr, hend, hj]
  apply WP.name; intro s₀ hs₀
  let I (y : Data 20) : Prop :=
    ∃ t, idx ≤ t ∧ t ≤ idx' ∧
      y.mem = x.mem ∧
      y.regs d4Ptr = adjBase + t ∧
      (y.regs d4Tmp2 = 1 ∨ (y.regs d4Tmp2 = 0 ∧ t = idx')) ∧
      y.regs d4Zero = 0 ∧ y.regs d4One = 1 ∧
      y.regs d4WRem = x.regs d4WRem ∧ y.regs d4Rw = x.regs d4Rw ∧
      y.regs d4LRem = x.regs d4LRem ∧ y.regs d4RBase = x.regs d4RBase ∧
      y.regs d4A = x.regs d4A ∧ y.regs d4EL = x.regs d4EL ∧
      y.regs d4MaxER = x.regs d4MaxER ∧ y.regs d4AdjEnd = adjBase + adj.length ∧
      y.regs d4Prev = x.regs d4Prev ∧ y.regs d4Cur = x.regs d4Cur ∧
      y.regs d4J = j ∧
      y.regs regOut = x.regs regOut ∧ y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr
  let Φ (y : Data 20) : ℕ :=
    6 * (adjBase + idx' - y.regs d4Ptr) + 7 * y.regs d4Tmp2
  have hloop := ExecWithin.loop_potential (w := w) (x := s₀) (cond := .lt d4Zero d4Tmp2)
    (body := ram[
      if d4Ptr < d4AdjEnd then [
        d4Tmp1 ← *d4Ptr;
        if d4Tmp1 < d4J then [ d4Ptr ← d4Ptr + d4One ] else [ d4Tmp2 ← #0 ]
      ] else [ d4Tmp2 ← #0 ]
    ]) I Φ ?_ ?_
  · obtain ⟨y, hy_exec, ⟨t, -, -, hym, hyptr, hflg, hy0, hy1, hywr, hyrw, hylr, hyrb, hya, hyel,
      hymer, hyend, hypr, hycur, hyj, hyout, hyscr, hyhdr⟩, hnc⟩ := hloop
    have hflg0 : y.regs d4Tmp2 = 0 := by simp only [Cond.holds_lt, hy0, not_lt] at hnc; omega
    have hteq : t = idx' := hflg.elim (fun h => by omega) And.right
    rw [hteq] at hyptr
    have hΦ0 : Φ s₀ = 6 * (idx' - idx) + 7 := by
      have hs_ptr : s₀.regs d4Ptr = adjBase + idx := by rw [hs₀]; wram_simp [hptr]
      have hs_t2 : s₀.regs d4Tmp2 = 1 := by rw [hs₀]; wram_simp
      simp only [Φ, hs_ptr, hs_t2]; omega
    rw [hΦ0] at hy_exec
    refine WP.of_execWithin hy_exec ?_
    exact ⟨by omega, hym, hyptr, hy0, hy1, hywr, hyrw, hylr, hyrb, hya, hyel, hymer, hyend,
      hypr, hycur, hyj, hyout, hyscr, hyhdr⟩
  · rintro y ⟨t, ht1, ht2, hym, hyptr, hflg, hy0, hy1, hywr, hyrw, hylr, hyrb, hya, hyel,
      hymer, hyend, hypr, hycur, hyj, hyout, hyscr, hyhdr⟩ hc
    have hflg1 : y.regs d4Tmp2 = 1 := by
      simp only [Cond.holds_lt, hy0] at hc
      exact hflg.elim id (fun h => by omega)
    by_cases ht_lt : t < idx'
    · have ht_lt0 : t < idx0 := by omega
      have ht_len : t < adj.length := by omega
      have hmem_t : y.mem (adjBase + t) = adj[t]'ht_len := by
        rw [hym]; exact hhold.get t ht_len
      have hval_lt : adj[t]'ht_len < j := hpref.2.2.1 t ht_lt0
      have hstep : ∃ z, ExecWithin w (ram[
          if d4Ptr < d4AdjEnd then [
            d4Tmp1 ← *d4Ptr;
            if d4Tmp1 < d4J then [ d4Ptr ← d4Ptr + d4One ] else [ d4Tmp2 ← #0 ]
          ] else [ d4Tmp2 ← #0 ] ]) y z 4 ∧ I z ∧ 4 + 2 + Φ z ≤ Φ y := by
        apply WP.exists_execWithin
        wram_exec [hy0, hy1, hyptr, hyend, hyj, hmem_t, hval_lt]
        refine ⟨⟨t + 1, by omega, by omega, hym, by wram_simp; omega,
          Or.inl (by wram_simp [hflg1]), by wram_simp [hy0], by wram_simp [hy1],
          by wram_simp [hywr], by wram_simp [hyrw], by wram_simp [hylr], by wram_simp [hyrb],
          by wram_simp [hya], by wram_simp [hyel], by wram_simp [hymer], by wram_simp [hyend],
          by wram_simp [hypr], by wram_simp [hycur], by wram_simp [hyj],
          by wram_simp [hyout], by wram_simp [hyscr], by wram_simp [hyhdr]⟩, ?_⟩
        simp only [Φ]; wram_simp [hyptr, hflg1]; omega
      obtain ⟨z, hz, hIz, hΦ⟩ := hstep
      exact ⟨z, 4, hz, hIz, hΦ⟩
    · have ht_eq : t = idx' := by omega
      have hstep : ∃ z, ExecWithin w (ram[
          if d4Ptr < d4AdjEnd then [
            d4Tmp1 ← *d4Ptr;
            if d4Tmp1 < d4J then [ d4Ptr ← d4Ptr + d4One ] else [ d4Tmp2 ← #0 ]
          ] else [ d4Tmp2 ← #0 ] ]) y z 5 ∧ I z ∧ 5 + 2 + Φ z ≤ Φ y := by
        apply WP.exists_execWithin
        by_cases ht_len : t < adj.length
        · have hmem_t : y.mem (adjBase + t) = adj[t]'ht_len := by
            rw [hym]; exact hhold.get t ht_len
          have hval_ge : j ≤ adj[t]'ht_len := hpref.2.2.2.1 t (by omega) ht_len
          wram_exec [hy0, hy1, hyptr, hyend, hyj, hmem_t, show ¬ (adj[t]'ht_len < j) by omega]
          refine ⟨⟨t, ht1, ht2, hym, by wram_simp [hyptr], Or.inr ⟨by wram_simp, ht_eq⟩,
            by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hywr], by wram_simp [hyrw],
            by wram_simp [hylr], by wram_simp [hyrb], by wram_simp [hya], by wram_simp [hyel],
            by wram_simp [hymer], by wram_simp [hyend], by wram_simp [hypr], by wram_simp [hycur],
            by wram_simp [hyj], by wram_simp [hyout], by wram_simp [hyscr], by wram_simp [hyhdr]⟩,
            ?_⟩
          simp only [Φ]; wram_simp [hyptr, hflg1]; omega
        · have heq_len : t = adj.length := by omega
          wram_exec [hy0, hy1, hyptr, hyend, hyj, heq_len]
          refine ⟨⟨t, ht1, ht2, hym, by wram_simp [hyptr], Or.inr ⟨by wram_simp, ht_eq⟩,
            by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hywr], by wram_simp [hyrw],
            by wram_simp [hylr], by wram_simp [hyrb], by wram_simp [hya], by wram_simp [hyel],
            by wram_simp [hymer], by wram_simp [hyend], by wram_simp [hypr], by wram_simp [hycur],
            by wram_simp [hyj], by wram_simp [hyout], by wram_simp [hyscr], by wram_simp [hyhdr]⟩,
            ?_⟩
          simp only [Φ]; wram_simp [hyptr, hflg1]; omega
      obtain ⟨z, hz, hIz, hΦ⟩ := hstep
      exact ⟨z, 5, hz, hIz, hΦ⟩
  · refine ⟨idx, le_rfl, le_max_left _ _, by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp [hptr],
      Or.inl (by rw [hs₀]; wram_simp), by rw [hs₀]; wram_simp [h0], by rw [hs₀]; wram_simp [h1],
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp,
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp,
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp [hend], by rw [hs₀]; wram_simp,
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp [hj], by rw [hs₀]; wram_simp,
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp⟩

/-! ### Row-scan specification (`rowKeep`, `rowEmit`) and step execution lemmas -/

/-- Surviving right-vertex indices `C_R` after scanning left vertex `vL` in Algorithm 1: deletes
every `j ∈ C` with `e_R[j] ≤ maxER(vL)`, `j ∉ adj(vL)`, and `maxEL[j] < e_L`. -/
noncomputable def rowKeep {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ))
    (vL : Fin σ × ℕ) (C : List ℕ) : List ℕ :=
  let R := m4VRReal S w₀
  let w := w₀.map some
  let maxER := m4MaxER S w (some vL.1, vL.2)
  let adj := m4RowAdj S w₀ vL
  C.filter fun j =>
    match R[j]? with
    | none => true
    | some vR => decide (¬ (vR.1 ≤ maxER ∧ j ∉ adj ∧ m4MaxEL S w (vR.1, some vR.2) < vL.2))

/-- MAW quadruples emitted by scanning candidate right-vertex list `C` for left vertex `vL`. -/
noncomputable def rowEmit {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ))
    (vL : Fin σ × ℕ) (C : List ℕ) : List MawQuad :=
  let R := m4VRReal S w₀
  let w := w₀.map some
  let maxER := m4MaxER S w (some vL.1, vL.2)
  let adj := m4RowAdj S w₀ vL
  C.filterMap fun j =>
    match R[j]? with
    | none => none
    | some vR =>
      if vR.1 ≤ maxER ∧ j ∉ adj ∧ vL.2 ≤ m4MaxEL S w (vR.1, some vR.2) then
        some ⟨vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1⟩
      else none

/-- `rowKeep` on the empty list is empty. -/
theorem rowKeep_nil {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ) :
    rowKeep S w₀ vL [] = [] := by rfl

/-- `rowEmit` on the empty list is empty. -/
theorem rowEmit_nil {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ) :
    rowEmit S w₀ vL [] = [] := by rfl

/-- `rowKeep` never increases the length of `C_R`. -/
theorem rowKeep_length_le {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ))
    (vL : Fin σ × ℕ) (C : List ℕ) :
    (rowKeep S w₀ vL C).length ≤ C.length :=
  List.length_filter_le _ _

/-- `rowKeep` preserves strict ascending order of `C_R`. -/
theorem rowKeep_pairwise {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ))
    (vL : Fin σ × ℕ) {C : List ℕ} (hC : C.Pairwise (· < ·)) :
    (rowKeep S w₀ vL C).Pairwise (· < ·) :=
  hC.filter _

/-- `rowKeep` preserves the upper bound `j < (m4VRReal S w₀).length`. -/
theorem rowKeep_mem_lt {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ))
    (vL : Fin σ × ℕ) {C : List ℕ} (hbound : ∀ j ∈ C, j < (m4VRReal S w₀).length) :
    ∀ j ∈ rowKeep S w₀ vL C, j < (m4VRReal S w₀).length :=
  fun j hj => hbound j (List.mem_filter.mp hj).1

/-- `rowKeep` retains every right vertex `j` with `vL.2 ≤ maxEL[j]`. -/
theorem rowKeep_preserves_ge {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ))
    (vL : Fin σ × ℕ) {C : List ℕ}
    (hcov : ∀ j (hj : j < (m4VRReal S w₀).length),
      vL.2 ≤ m4MaxEL S (w₀.map some) (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) →
      j ∈ C) :
    ∀ j (hj : j < (m4VRReal S w₀).length),
      vL.2 ≤ m4MaxEL S (w₀.map some) (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) →
      j ∈ rowKeep S w₀ vL C := by
  intro j hj hge
  simp only [rowKeep, List.mem_filter, List.getElem?_eq_getElem hj, decide_eq_true_eq]
  exact ⟨hcov j hj hge, fun h => by omega⟩

/-- When every vertex in `C` has exponent exceeding `maxER(vL)`, `rowKeep` leaves `C` unchanged. -/
theorem rowKeep_eq_self_of_gt_maxER {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ) {C : List ℕ}
    (hClt : ∀ u ∈ C, u < (m4VRReal S w₀).length)
    (hgt : ∀ u ∈ C, ∀ (hu : u < (m4VRReal S w₀).length),
      m4MaxER S (w₀.map some) (some vL.1, vL.2) < ((m4VRReal S w₀)[u]'hu).1) :
    rowKeep S w₀ vL C = C := by
  unfold rowKeep; rw [List.filter_eq_self]
  intro u hu
  have hu_lt := hClt u hu
  have hnot : ¬ ((m4VRReal S w₀)[u]'hu_lt).1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2) := by
    have := hgt u hu hu_lt; omega
  simp [List.getElem?_eq_getElem hu_lt, hnot]

/-- When every vertex in `C` has exponent exceeding `maxER(vL)`, `rowEmit` produces `[]`. -/
theorem rowEmit_eq_nil_of_gt_maxER {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ) {C : List ℕ}
    (hClt : ∀ u ∈ C, u < (m4VRReal S w₀).length)
    (hgt : ∀ u ∈ C, ∀ (hu : u < (m4VRReal S w₀).length),
      m4MaxER S (w₀.map some) (some vL.1, vL.2) < ((m4VRReal S w₀)[u]'hu).1) :
    rowEmit S w₀ vL C = [] := by
  unfold rowEmit; rw [List.filterMap_eq_nil_iff]
  intro u hu
  have hu_lt := hClt u hu
  have hnot : ¬ ((m4VRReal S w₀)[u]'hu_lt).1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2) := by
    have := hgt u hu hu_lt; omega
  simp [List.getElem?_eq_getElem hu_lt, hnot]

/-- `rowKeep` keeps an incident edge `j ∈ m4RowAdj S w₀ vL`. -/
theorem rowKeep_cons_mem_adj {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ)
    {j : ℕ} (hj : j < (m4VRReal S w₀).length) (rest : List ℕ)
    (hedge : j ∈ m4RowAdj S w₀ vL) :
    rowKeep S w₀ vL (j :: rest) = j :: rowKeep S w₀ vL rest := by
  simp only [rowKeep, List.filter_cons, List.getElem?_eq_getElem hj]
  simp [hedge]

/-- `rowEmit` skips an incident edge `j ∈ m4RowAdj S w₀ vL`. -/
theorem rowEmit_cons_mem_adj {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ)
    {j : ℕ} (hj : j < (m4VRReal S w₀).length) (rest : List ℕ)
    (hedge : j ∈ m4RowAdj S w₀ vL) :
    rowEmit S w₀ vL (j :: rest) = rowEmit S w₀ vL rest := by
  simp only [rowEmit, List.filterMap_cons, List.getElem?_eq_getElem hj]
  simp [hedge]

/-- `rowKeep` deletes a qualifying non-edge with `maxEL[j] < e_L`. -/
theorem rowKeep_cons_del {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ)
    {j : ℕ} (hj : j < (m4VRReal S w₀).length) (rest : List ℕ)
    (hle : ((m4VRReal S w₀)[j]'hj).1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hne : j ∉ m4RowAdj S w₀ vL)
    (hdel : m4MaxEL S (w₀.map some)
      (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) < vL.2) :
    rowKeep S w₀ vL (j :: rest) = rowKeep S w₀ vL rest := by
  simp only [rowKeep, List.filter_cons, List.getElem?_eq_getElem hj]
  simp [hle, hne, hdel]

/-- `rowEmit` skips a vertex with `maxEL[j] < e_L`. -/
theorem rowEmit_cons_del {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ)
    {j : ℕ} (hj : j < (m4VRReal S w₀).length) (rest : List ℕ)
    (hdel : m4MaxEL S (w₀.map some)
      (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) < vL.2) :
    rowEmit S w₀ vL (j :: rest) = rowEmit S w₀ vL rest := by
  simp only [rowEmit, List.filterMap_cons, List.getElem?_eq_getElem hj]
  have hnot : ¬ vL.2 ≤ m4MaxEL S (w₀.map some)
      (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) := by omega
  simp [hnot]

/-- `rowKeep` retains a vertex with `e_L ≤ maxEL[j]`. -/
theorem rowKeep_cons_emit {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ)
    {j : ℕ} (hj : j < (m4VRReal S w₀).length) (rest : List ℕ)
    (hge : vL.2 ≤ m4MaxEL S (w₀.map some)
      (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2)) :
    rowKeep S w₀ vL (j :: rest) = j :: rowKeep S w₀ vL rest := by
  simp only [rowKeep, List.filter_cons, List.getElem?_eq_getElem hj]
  have hnot : ¬ m4MaxEL S (w₀.map some)
      (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) < vL.2 := by omega
  simp [hnot]

/-- `rowEmit` outputs one quadruple for a qualifying non-edge with `e_L ≤ maxEL[j]`. -/
theorem rowEmit_cons_emit {σ : ℕ} (S w₀ : List (Fin σ)) (vL : Fin σ × ℕ)
    {j : ℕ} (hj : j < (m4VRReal S w₀).length) (rest : List ℕ)
    (hle : ((m4VRReal S w₀)[j]'hj).1 ≤ m4MaxER S (w₀.map some) (some vL.1, vL.2))
    (hne : j ∉ m4RowAdj S w₀ vL)
    (hge : vL.2 ≤ m4MaxEL S (w₀.map some)
      (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2)) :
    rowEmit S w₀ vL (j :: rest) =
      ⟨vL.1.val, vL.2,
        m4RightRunPos S w₀ ((m4VRReal S w₀)[j]'hj).1 ((m4VRReal S w₀)[j]'hj).2,
        rleSize w₀ + 1⟩ :: rowEmit S w₀ vL rest := by
  simp only [rowEmit, List.filterMap_cons, List.getElem?_eq_getElem hj]
  simp [hle, hne, hge]

private theorem sublist_range_of_pairwise_lt {C : List ℕ} {n : ℕ}
    (hsort : C.Pairwise (· < ·)) (hlt : ∀ j ∈ C, j < n) :
    C.Sublist (List.range n) := by
  have hgen : ∀ (k : ℕ) (l : List ℕ), l.Pairwise (· < ·) → (∀ j ∈ l, k ≤ j ∧ j < n) →
      l.Sublist ((List.range (n - k)).map (k + ·)) := by
    intro k l
    induction hrem : n - k generalizing k l with
    | zero =>
      intro _ hl
      cases l with
      | nil => simp
      | cons a _ => have := hl a List.mem_cons_self; omega
    | succ d ih =>
      intro hs hl
      have hrange : (List.range (d + 1)).map (k + ·) =
          k :: (List.range d).map ((k + 1) + ·) := by
        rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, List.map_map]
        congr 1; apply List.map_congr_left; intro t _; simp only [Function.comp_def]; omega
      rw [hrange]
      cases l with
      | nil => exact List.nil_sublist _
      | cons a as =>
        rw [List.pairwise_cons] at hs
        have ha := hl a List.mem_cons_self
        by_cases hak : a = k
        · subst hak
          exact List.Sublist.cons_cons a (ih (a + 1) as (by omega) hs.2 (fun y hy =>
            ⟨by have := hs.1 y hy; omega, (hl y (List.mem_cons_of_mem _ hy)).2⟩))
        · exact List.Sublist.cons k (ih (k + 1) (a :: as) (by omega) (List.pairwise_cons.mpr hs)
            (fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact ⟨by omega, ha.2⟩
              · have := hs.1 y hy'; exact ⟨by omega, (hl y (List.mem_cons_of_mem _ hy')).2⟩))
  simpa using hgen 0 C hsort fun j hj => ⟨Nat.zero_le _, hlt j hj⟩

private theorem filterMap_eq_of_sublist {α β : Type*} {l₁ l₂ : List α} (f : α → Option β)
    (hsub : l₁.Sublist l₂) (hcov : ∀ x ∈ l₂, f x ≠ none → x ∈ l₁) (hnod : l₂.Nodup) :
    l₁.filterMap f = l₂.filterMap f := by
  induction hsub with
  | slnil => rfl
  | cons a h ih =>
    rw [List.nodup_cons] at hnod
    have hfa : f a = none := by
      by_contra hne
      exact hnod.1 (h.subset (hcov a List.mem_cons_self hne))
    simp only [List.filterMap_cons, hfa]
    exact ih (fun x hx hfx => hcov x (List.mem_cons_of_mem _ hx) hfx) hnod.2
  | cons_cons a h ih =>
    rw [List.nodup_cons] at hnod
    simp only [List.filterMap_cons]
    have hrec := ih (fun x hx hfx => by
      have hm := hcov x (List.mem_cons_of_mem _ hx) hfx
      rcases List.mem_cons.mp hm with rfl | hx'
      · exact absurd hx hnod.1
      · exact hx') hnod.2
    cases f a with
    | none => exact hrec
    | some b => exact congrArg (b :: ·) hrec

/-- Under the coverage invariant on `C`, `rowEmit S w₀ vL C` equals `m4RowQuads S w₀ vL`. -/
theorem rowEmit_eq_m4RowQuads {σ : ℕ} (S : List (Fin σ)) (w₀ : List (Fin σ))
    (vL : Fin σ × ℕ) {C : List ℕ}
    (hsort : C.Pairwise (· < ·)) (hlt : ∀ j ∈ C, j < (m4VRReal S w₀).length)
    (hcov : ∀ j (hj : j < (m4VRReal S w₀).length),
      vL.2 ≤ m4MaxEL S (w₀.map some) (((m4VRReal S w₀)[j]'hj).1, some ((m4VRReal S w₀)[j]'hj).2) →
      j ∈ C) :
    rowEmit S w₀ vL C = m4RowQuads S w₀ vL := by
  set R := m4VRReal S w₀
  set w := w₀.map some
  set maxER := m4MaxER S w (some vL.1, vL.2)
  set adj := m4RowAdj S w₀ vL
  let f : ℕ → Option MawQuad := fun j =>
    match R[j]? with
    | none => none
    | some vR =>
      if vR.1 ≤ maxER ∧ j ∉ adj ∧ vL.2 ≤ m4MaxEL S w (vR.1, some vR.2) then
        some ⟨vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1⟩
      else none
  have h1 : rowEmit S w₀ vL C = (List.range R.length).filterMap f := by
    refine filterMap_eq_of_sublist f (sublist_range_of_pairwise_lt hsort hlt) ?_ List.nodup_range
    intro j hj hne
    rw [List.mem_range] at hj
    simp only [f, List.getElem?_eq_getElem hj] at hne
    split_ifs at hne with hc
    · exact hcov j hj hc.2.2
    · exact absurd rfl hne
  rw [h1, m4RowQuads_eq_filter]
  have hrange_eq : ∀ (n : ℕ) (hn : n ≤ R.length),
      (List.range n).filterMap f =
      ((R.take n).filter fun vR =>
        decide (((some vL.1, vL.2), (vR.1, some vR.2)) ∉ m4Edges S w ∧
          vR.1 ≤ maxER ∧ vL.2 ≤ m4MaxEL S w (vR.1, some vR.2))).map fun vR =>
        ⟨vL.1.val, vL.2, m4RightRunPos S w₀ vR.1 vR.2, rleSize w₀ + 1⟩ := by
    intro n hn
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : k < R.length := by omega
      rw [List.range_succ, List.filterMap_append, List.take_succ_eq_append_getElem hk,
        List.filter_append, List.map_append, ih (by omega)]
      congr 1
      have hadj_iff := (m4RowAdj_spec S w₀ vL).2.2 k hk
      simp only [List.filterMap_cons, List.filterMap_nil, f, List.getElem?_eq_getElem hk,
        List.filter_cons, List.filter_nil, adj]
      by_cases hc : (R[k]'hk).1 ≤ maxER ∧ k ∉ m4RowAdj S w₀ vL ∧
          vL.2 ≤ m4MaxEL S w ((R[k]'hk).1, some (R[k]'hk).2)
      · have hc' : ((some vL.1, vL.2), ((R[k]'hk).1, some (R[k]'hk).2)) ∉ m4Edges S w ∧
            (R[k]'hk).1 ≤ maxER ∧ vL.2 ≤ m4MaxEL S w ((R[k]'hk).1, some (R[k]'hk).2) :=
          ⟨fun hm => hc.2.1 (hadj_iff.mpr hm), hc.1, hc.2.2⟩
        simp [hc, hc']
      · have hc' : ¬ (((some vL.1, vL.2), ((R[k]'hk).1, some (R[k]'hk).2)) ∉ m4Edges S w ∧
            (R[k]'hk).1 ≤ maxER ∧ vL.2 ≤ m4MaxEL S w ((R[k]'hk).1, some (R[k]'hk).2)) :=
          fun h => hc ⟨h.2.1, fun hm => h.1 (hadj_iff.mp hm), h.2.2⟩
        simp [hc, hc']
  simpa using hrange_eq R.length le_rfl

/-- Execution specification for `d4NonEdgeCode` in both the delete (`maxEL < eL`) and emit
(`eL ≤ maxEL`) branches. -/
theorem d4NonEdgeCode_exec {w : ℕ} {x : Data 20}
    {rBase scrBase outCur j a eL rw prev cur nextCur maxEL pos : ℕ}
    (h1 : x.regs d4One = 1) (hrb : x.regs d4RBase = rBase)
    (hscr : x.regs regScr = scrBase) (hout : x.regs regOut = outCur)
    (hj : x.regs d4J = j) (ha : x.regs d4A = a) (hel : x.regs d4EL = eL)
    (hrw : x.regs d4Rw = rw) (hprev : x.regs d4Prev = prev) (hcur : x.regs d4Cur = cur)
    (hnext : x.regs d4Next = nextCur)
    (hmem1 : x.mem (rBase + 3 * j + 1) = maxEL)
    (hmem2 : x.mem (rBase + 3 * j + 2) = pos)
    (hfitR : Fits w (rBase + 3 * j + 2))
    (hfitScr : Fits w (scrBase + prev))
    (hfitOut : eL ≤ maxEL → Fits w (outCur + 4)) :
    (maxEL < eL →
      ∃ y, ExecWithin w d4NonEdgeCode x y 9 ∧
        y.regs regOut = outCur ∧ y.regs d4Prev = prev ∧ y.regs d4Cur = nextCur ∧
        y.regs d4Ptr = x.regs d4Ptr ∧ y.regs d4Zero = x.regs d4Zero ∧ y.regs d4One = 1 ∧
        y.regs d4WRem = x.regs d4WRem ∧ y.regs d4Rw = rw ∧ y.regs d4LRem = x.regs d4LRem ∧
        y.regs d4RBase = rBase ∧ y.regs d4A = a ∧ y.regs d4EL = eL ∧
        y.regs d4MaxER = x.regs d4MaxER ∧ y.regs d4AdjEnd = x.regs d4AdjEnd ∧
        y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
        y.mem = Function.update x.mem (scrBase + prev) nextCur) ∧
    (eL ≤ maxEL →
      ∃ y, ExecWithin w d4NonEdgeCode x y 19 ∧
        y.regs regOut = outCur + 4 ∧ y.regs d4Prev = cur ∧ y.regs d4Cur = nextCur ∧
        y.regs d4Ptr = x.regs d4Ptr ∧ y.regs d4Zero = x.regs d4Zero ∧ y.regs d4One = 1 ∧
        y.regs d4WRem = x.regs d4WRem ∧ y.regs d4Rw = rw ∧ y.regs d4LRem = x.regs d4LRem ∧
        y.regs d4RBase = rBase ∧ y.regs d4A = a ∧ y.regs d4EL = eL ∧
        y.regs d4MaxER = x.regs d4MaxER ∧ y.regs d4AdjEnd = x.regs d4AdjEnd ∧
        y.regs regScr = scrBase ∧ y.regs regOutHdr = x.regs regOutHdr ∧
        Block.HoldsList outCur [a, eL, pos, rw] y.mem ∧
        (∀ addr, addr < outCur ∨ outCur + 4 ≤ addr → y.mem addr = x.mem addr)) := by
  have h3j : rBase + (j + j + j) + 1 = rBase + 3 * j + 1 := by omega
  have h3j2 : rBase + (j + j + j) + 1 + 1 = rBase + 3 * j + 2 := by omega
  have hmem1' : x.mem (rBase + (j + j + j) + 1) = maxEL := by rw [h3j]; exact hmem1
  have hmem2' : x.mem (rBase + (j + j + j) + 1 + 1) = pos := by rw [h3j2]; exact hmem2
  constructor
  · intro hlt
    apply WP.exists_execWithin
    unfold d4NonEdgeCode
    wram_exec [h1, hrb, hscr, hout, hj, ha, hel, hrw, hprev, hcur, hnext, hmem1', hlt]
    refine ⟨by wram_simp [hout], by wram_simp [hprev], by wram_simp [hnext], by wram_simp,
      by wram_simp, by wram_simp [h1], by wram_simp, by wram_simp [hrw], by wram_simp,
      by wram_simp [hrb], by wram_simp [ha], by wram_simp [hel], by wram_simp, by wram_simp,
      by wram_simp [hscr], by wram_simp, rfl⟩
  · intro hle
    have hfitO := hfitOut hle
    apply WP.exists_execWithin
    unfold d4NonEdgeCode
    wram_exec [h1, hrb, hscr, hout, hj, ha, hel, hrw, hprev, hcur, hnext, hmem1', hmem2',
      show ¬ (maxEL < eL) by omega]
    refine ⟨by wram_simp, by wram_simp [hcur], by wram_simp [hnext], by wram_simp,
      by wram_simp, by wram_simp [h1], by wram_simp, by wram_simp [hrw], by wram_simp,
      by wram_simp [hrb], by wram_simp [ha], by wram_simp [hel], by wram_simp, by wram_simp,
      by wram_simp [hscr], by wram_simp, ?_, fun addr had => by wram_simp⟩
    wram_simp
    have hq := holdsList_append_quad (acc := [])
      (by simpa [encodeQuads_nil] using Block.holdsList_nil outCur x.mem) ⟨a, eL, pos, rw⟩
    simp only [List.nil_append, encodeQuads_singleton, List.length_nil, Nat.mul_zero,
      Nat.add_zero] at hq
    refine hq.frame fun addr ha1 ha2 => ?_
    rw [show outCur + 1 + 1 = outCur + 2 by omega, show outCur + 2 + 1 = outCur + 3 by omega]

/-- `d4CurPrefCode` sets `d4J = j` and loads `e_R[j]` into `d4Tmp2` in `5` instructions. -/
theorem d4CurPrefCode_exec {w : ℕ} {x : Data 20} {rBase j eR : ℕ}
    (h1 : x.regs d4One = 1) (hcur : x.regs d4Cur = j + 1) (hrb : x.regs d4RBase = rBase)
    (hmem : x.mem (rBase + 3 * j) = eR) (hfit : Fits w (rBase + 3 * j)) :
    ∃ s₁, ExecWithin w d4CurPrefCode x s₁ 5 ∧
      s₁.mem = x.mem ∧ s₁.regs d4J = j ∧ s₁.regs d4Tmp2 = eR ∧
      s₁.regs d4Zero = x.regs d4Zero ∧ s₁.regs d4One = 1 ∧
      s₁.regs d4WRem = x.regs d4WRem ∧ s₁.regs d4Rw = x.regs d4Rw ∧
      s₁.regs d4LRem = x.regs d4LRem ∧ s₁.regs d4RBase = rBase ∧
      s₁.regs d4A = x.regs d4A ∧ s₁.regs d4EL = x.regs d4EL ∧
      s₁.regs d4MaxER = x.regs d4MaxER ∧ s₁.regs d4Ptr = x.regs d4Ptr ∧
      s₁.regs d4AdjEnd = x.regs d4AdjEnd ∧ s₁.regs d4Prev = x.regs d4Prev ∧
      s₁.regs d4Cur = j + 1 ∧ s₁.regs regOut = x.regs regOut ∧
      s₁.regs regScr = x.regs regScr ∧ s₁.regs regOutHdr = x.regs regOutHdr := by
  have h3j : rBase + (j + j + j) = rBase + 3 * j := by omega
  have hmem' : x.mem (rBase + (j + j + j)) = eR := by rw [h3j]; exact hmem
  apply WP.exists_execWithin
  unfold d4CurPrefCode
  wram_exec [h1, hcur, hrb, hmem']
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp [h1], by wram_simp,
    by wram_simp, by wram_simp, by wram_simp [hrb], by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hcur], by wram_simp, by wram_simp,
    by wram_simp⟩

/-- Setting `d4Cur ← #0` clears `d4Cur` in `1` instruction, preserving all other registers. -/
theorem d4SetCurZero_exec {w : ℕ} {x : Data 20} (hfit0 : Fits w 0) :
    ∃ z, ExecWithin w (ram[ d4Cur ← #0 ] : Code .standard 20) x z 1 ∧
      z.mem = x.mem ∧ z.regs d4Cur = 0 ∧
      z.regs d4Prev = x.regs d4Prev ∧ z.regs d4Ptr = x.regs d4Ptr ∧
      z.regs regOut = x.regs regOut ∧ z.regs d4Zero = x.regs d4Zero ∧
      z.regs d4One = x.regs d4One ∧ z.regs d4WRem = x.regs d4WRem ∧
      z.regs d4Rw = x.regs d4Rw ∧ z.regs d4LRem = x.regs d4LRem ∧
      z.regs d4RBase = x.regs d4RBase ∧ z.regs d4A = x.regs d4A ∧
      z.regs d4EL = x.regs d4EL ∧ z.regs d4MaxER = x.regs d4MaxER ∧
      z.regs d4AdjEnd = x.regs d4AdjEnd ∧ z.regs regScr = x.regs regScr ∧
      z.regs regOutHdr = x.regs regOutHdr := by
  have _ := hfit0
  apply WP.exists_execWithin
  wram_exec []
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- `d4LoadNextCode` loads `mem[scrBase + cur]` into `d4Next` in `2` instructions. -/
theorem d4LoadNextCode_exec {w : ℕ} {x : Data 20} {scrBase cur nextCur : ℕ}
    (hscr : x.regs regScr = scrBase) (hcur : x.regs d4Cur = cur)
    (hmem : x.mem (scrBase + cur) = nextCur) (hfit : Fits w (scrBase + cur)) :
    ∃ s, ExecWithin w d4LoadNextCode x s 2 ∧
      s.mem = x.mem ∧ s.regs d4Next = nextCur ∧
      s.regs d4Ptr = x.regs d4Ptr ∧ s.regs d4AdjEnd = x.regs d4AdjEnd ∧
      s.regs d4J = x.regs d4J ∧ s.regs d4Cur = cur ∧
      s.regs d4One = x.regs d4One ∧ s.regs d4Zero = x.regs d4Zero ∧
      s.regs d4WRem = x.regs d4WRem ∧ s.regs d4Rw = x.regs d4Rw ∧
      s.regs d4LRem = x.regs d4LRem ∧ s.regs d4RBase = x.regs d4RBase ∧
      s.regs d4A = x.regs d4A ∧ s.regs d4EL = x.regs d4EL ∧
      s.regs d4MaxER = x.regs d4MaxER ∧ s.regs d4Prev = x.regs d4Prev ∧
      s.regs regOut = x.regs regOut ∧ s.regs regScr = scrBase ∧
      s.regs regOutHdr = x.regs regOutHdr := by
  apply WP.exists_execWithin
  unfold d4LoadNextCode
  wram_exec [hscr, hcur, hmem]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hcur],
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hscr],
    by wram_simp⟩

/-- `d4EdgeOrNonEdgeCode` advances past an incident edge in `6` instructions. -/
theorem d4EdgeOrNonEdgeCode_edge_exec {w : ℕ} {x : Data 20}
    {adjBase idx1 adjLen j nextCur : ℕ}
    (h1 : x.regs d4One = 1) (hptr : x.regs d4Ptr = adjBase + idx1)
    (hend : x.regs d4AdjEnd = adjBase + adjLen) (hj : x.regs d4J = j)
    (hcur : x.regs d4Cur = j + 1) (hnext : x.regs d4Next = nextCur)
    (hlt : idx1 < adjLen) (hmem : x.mem (adjBase + idx1) = j)
    (hfitA : Fits w (adjBase + adjLen)) :
    ∃ z, ExecWithin w d4EdgeOrNonEdgeCode x z 6 ∧
      z.mem = x.mem ∧ z.regs d4Ptr = adjBase + (idx1 + 1) ∧
      z.regs d4Prev = j + 1 ∧ z.regs d4Cur = nextCur ∧
      z.regs regOut = x.regs regOut ∧ z.regs d4Zero = x.regs d4Zero ∧ z.regs d4One = 1 ∧
      z.regs d4WRem = x.regs d4WRem ∧ z.regs d4Rw = x.regs d4Rw ∧
      z.regs d4LRem = x.regs d4LRem ∧ z.regs d4RBase = x.regs d4RBase ∧
      z.regs d4A = x.regs d4A ∧ z.regs d4EL = x.regs d4EL ∧
      z.regs d4MaxER = x.regs d4MaxER ∧ z.regs d4AdjEnd = adjBase + adjLen ∧
      z.regs regScr = x.regs regScr ∧ z.regs regOutHdr = x.regs regOutHdr := by
  have hfit1 : Fits w (adjBase + idx1 + 1) := hfitA.of_le (by omega)
  apply WP.exists_execWithin
  unfold d4EdgeOrNonEdgeCode
  wram_exec [h1, hptr, hend, hj, hcur, hnext, hmem]
  refine ⟨rfl, by wram_simp; omega, by wram_simp [hcur], by wram_simp [hnext], by wram_simp,
    by wram_simp, by wram_simp [h1], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hend], by wram_simp, by wram_simp⟩

/-- `d4EdgeOrNonEdgeCode` dispatches to `d4NonEdgeCode` on a non-edge within `T_ne + 4`
instructions. -/
theorem d4EdgeOrNonEdgeCode_nonEdge_exec {w T_ne : ℕ} {x : Data 20}
    {adjBase idx1 adjLen j : ℕ} {P : Data 20 → Prop}
    (hptr : x.regs d4Ptr = adjBase + idx1) (hend : x.regs d4AdjEnd = adjBase + adjLen)
    (hj : x.regs d4J = j) (hne : idx1 < adjLen → x.mem (adjBase + idx1) ≠ j)
    (hcont : ∀ s' : Data 20, s'.mem = x.mem →
      s'.regs d4One = x.regs d4One → s'.regs d4RBase = x.regs d4RBase →
      s'.regs regScr = x.regs regScr → s'.regs regOut = x.regs regOut →
      s'.regs d4J = j → s'.regs d4A = x.regs d4A → s'.regs d4EL = x.regs d4EL →
      s'.regs d4Rw = x.regs d4Rw → s'.regs d4Prev = x.regs d4Prev →
      s'.regs d4Cur = x.regs d4Cur → s'.regs d4Next = x.regs d4Next →
      s'.regs d4Ptr = adjBase + idx1 → s'.regs d4Zero = x.regs d4Zero →
      s'.regs d4WRem = x.regs d4WRem → s'.regs d4LRem = x.regs d4LRem →
      s'.regs d4MaxER = x.regs d4MaxER → s'.regs d4AdjEnd = adjBase + adjLen →
      s'.regs regOutHdr = x.regs regOutHdr →
      ∃ z, ExecWithin w d4NonEdgeCode s' z T_ne ∧ P z) :
    ∃ z, ExecWithin w d4EdgeOrNonEdgeCode x z (T_ne + 4) ∧ P z := by
  unfold d4EdgeOrNonEdgeCode
  by_cases hlt : idx1 < adjLen
  · have hcond1 : (Cond.lt d4Ptr d4AdjEnd).Holds x := by
      simp only [Cond.holds_lt, hptr, hend]; omega
    have hload : ∃ s', ExecWithin w (ram[ d4Tmp1 ← *d4Ptr ] : Code .standard 20) x s' 1 ∧
        s'.mem = x.mem ∧ s'.regs d4Tmp1 = x.mem (adjBase + idx1) ∧
        s'.regs d4One = x.regs d4One ∧ s'.regs d4RBase = x.regs d4RBase ∧
        s'.regs regScr = x.regs regScr ∧ s'.regs regOut = x.regs regOut ∧
        s'.regs d4J = j ∧ s'.regs d4A = x.regs d4A ∧ s'.regs d4EL = x.regs d4EL ∧
        s'.regs d4Rw = x.regs d4Rw ∧ s'.regs d4Prev = x.regs d4Prev ∧
        s'.regs d4Cur = x.regs d4Cur ∧ s'.regs d4Next = x.regs d4Next ∧
        s'.regs d4Ptr = adjBase + idx1 ∧ s'.regs d4Zero = x.regs d4Zero ∧
        s'.regs d4WRem = x.regs d4WRem ∧ s'.regs d4LRem = x.regs d4LRem ∧
        s'.regs d4MaxER = x.regs d4MaxER ∧ s'.regs d4AdjEnd = adjBase + adjLen ∧
        s'.regs regOutHdr = x.regs regOutHdr := by
      apply WP.exists_execWithin
      wram_exec [hptr]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hj], by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp [hptr], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hend], by wram_simp⟩
    obtain ⟨s', hs'_exec, hs'_mem, hs'_t1, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10',
      h11', h12', h13', h14', h15', h16', h17', h18'⟩ := hload
    have hcond2 : ¬ (Cond.eq d4Tmp1 d4J).Holds s' := by
      simp only [Cond.holds_eq, hs'_t1, h5']; exact hne hlt
    obtain ⟨z, hz_ne, hzP⟩ := hcont s' hs'_mem h1' h2' h3' h4' h5' h6' h7' h8' h9' h10' h11'
      h12' h13' h14' h15' h16' h17' h18'
    exact ⟨z, (ExecWithin.branch_pos hcond1
      (hs'_exec.seq (ExecWithin.branch_neg hcond2 hz_ne))).mono (by omega), hzP⟩
  · have hcond1 : ¬ (Cond.lt d4Ptr d4AdjEnd).Holds x := by
      simp only [Cond.holds_lt, hptr, hend]; omega
    obtain ⟨z, hz_ne, hzP⟩ := hcont x rfl rfl rfl rfl rfl hj rfl rfl rfl rfl rfl rfl hptr rfl rfl
      rfl rfl hend rfl
    exact ⟨z, (ExecWithin.branch_neg hcond1 hz_ne).mono (by omega), hzP⟩

end Papers.arxiv_2202_13591
