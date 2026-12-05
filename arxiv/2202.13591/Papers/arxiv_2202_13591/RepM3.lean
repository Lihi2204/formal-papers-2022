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
public import Papers.arxiv_2202_13591.RepM3Math
public import Papers.arxiv_2202_13591.WordRAMUtil

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Ring

/-!
# Section 5.3: `O(m)`-Space Representation and Enumeration for `ℳ₃`

This module formalizes **Lemma 16** (`M3_expression`, `main.tex:754-849`) of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`) on `Cslib.WordRAM`.

## Main definitions

- `d3Payload`: `O(m)`-word payload (`≤ 10 m + 2` words) switching between explicit quadruple list
  when `|ℳ₃(S)| ≤ m` and compact per-character tables `(ℒ_c, ℛ_c, sparse ℬ𝒮_{acb})` when
  `m < |ℳ₃(S)|`.
- `d3Code`: `Fin 20` Word-RAM subroutine enumerating `encodeQuads (d3Quads S)` with zero scratch
  memory.
- `d3Program`: compiled standalone `WordRAM.Program` for Lemma 16.

## Main results

- `length_d3Payload_le`: `(d3Payload S).length ≤ 10 * rleSize S + 2`.
- `d3Code_exec`: `d3Code` executes within `115 * (M3 S).card + 15` instructions, outputting
  `encodeQuads (d3Quads S)` and preserving `regScr`, `regOutHdr`, and outside memory.
- `M3_expression` (**Lemma 16**, `main.tex:754-849`): `O(m)` space and `O(|ℳ₃(S)|)` enumeration
  time on `Cslib.WordRAM`.
-/

public section

namespace Papers.arxiv_2202_13591

open Cslib.WordRAM

/-! ### Compact Mode-1 payload for `𝒟₃` and `O(m)` space bound -/

/-- Flattened right-character table for middle character `c`: pairs `[j_max, p_{c,b}]` for each
`b ∈ d3RightList S c`. -/
def d3RightFlat {σ : ℕ} (S : List (Fin σ)) (c : Fin σ) : List ℕ :=
  (d3RightList S c).flatMap fun b => [maxRightExp S c b, rightRunPos S c b]

/-- Flattened sparse adjacency entry `[j, |exps|] ++ exps`. -/
def d3AdjEntryFlat (p : ℕ × List ℕ) : List ℕ :=
  [p.1, p.2.length] ++ p.2

/-- Flattened sparse adjacency list for `(c, a)`. -/
def d3RowAdjFlat {σ : ℕ} (S : List (Fin σ)) (c a : Fin σ) : List ℕ :=
  (d3RowAdj S c a).flatMap d3AdjEntryFlat

/-- Flattened left-character record `[a.val, maxLeftExp S c a, |adj|] ++ d3RowAdjFlat S c a`. -/
def d3LeftEntryFlat {σ : ℕ} (S : List (Fin σ)) (c a : Fin σ) : List ℕ :=
  [a.val, maxLeftExp S c a, (d3RowAdj S c a).length] ++ d3RowAdjFlat S c a

/-- Flattened block for active middle character `c`:
`[|ℒ_c|, |ℛ_c|] ++ d3RightFlat S c ++ (ℒ_c).flatMap (d3LeftEntryFlat S c)`. -/
def d3CharBlock {σ : ℕ} (S : List (Fin σ)) (c : Fin σ) : List ℕ :=
  [(d3LeftList S c).length, (d3RightList S c).length] ++
    d3RightFlat S c ++
    (d3LeftList S c).flatMap (d3LeftEntryFlat S c)

/-- Compact payload for `𝒟₃` (Lemma 16):
- Mode `0` (`|ℳ₃(S)| ≤ m`): `0 :: encodeExplicitPayload (d3Quads S)` (`≤ 4 m + 2` words).
- Mode `1` (`m < |ℳ₃(S)|`): `[1, |active|] ++ active.flatMap (d3CharBlock S)`
  (`≤ 10 m + 2` words). -/
def d3Payload {σ : ℕ} (S : List (Fin σ)) : List ℕ :=
  if (M3 S).card ≤ rleSize S then
    0 :: encodeExplicitPayload (d3Quads S)
  else
    [1, (d3ActiveChars S).length] ++ (d3ActiveChars S).flatMap (d3CharBlock S)

private theorem list_sum_add {α : Type*} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_sum_mul {α : Type*} (l : List α) (k : ℕ) (f : α → ℕ) :
    (l.map fun x => k * f x).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem list_sum_const {α : Type*} (l : List α) (k : ℕ) :
    (l.map fun _ => k).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.mul_succ]
    omega

private theorem length_d3RightFlat {σ : ℕ} (S : List (Fin σ)) (c : Fin σ) :
    (d3RightFlat S c).length = 2 * (d3RightList S c).length := by
  simp only [d3RightFlat, List.length_flatMap, List.length_cons, List.length_nil]
  rw [list_sum_const]

private theorem length_d3RowAdjFlat {σ : ℕ} (S : List (Fin σ)) (c a : Fin σ) :
    (d3RowAdjFlat S c a).length =
      2 * (d3RowAdj S c a).length +
        ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum := by
  have h1 : (d3RowAdjFlat S c a).length =
      ((d3RowAdj S c a).map fun p => 2 + p.2.length).sum := by
    simp only [d3RowAdjFlat, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun p _ => by simp [d3AdjEntryFlat]; omega
  rw [h1, list_sum_add, list_sum_const, (d3RowAdj_spec S c a).2.2.2]

private theorem length_d3LeftEntryFlat {σ : ℕ} (S : List (Fin σ)) (c a : Fin σ) :
    (d3LeftEntryFlat S c a).length =
      3 + 2 * (d3RowAdj S c a).length +
        ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum := by
  simp only [d3LeftEntryFlat, List.length_append, List.length_cons, List.length_nil,
    length_d3RowAdjFlat]
  omega

private theorem length_d3CharBlock {σ : ℕ} (S : List (Fin σ)) (c : Fin σ) :
    (d3CharBlock S c).length =
      2 + 2 * (d3RightList S c).length + 3 * (d3LeftList S c).length +
      2 * ((d3LeftList S c).map fun a => (d3RowAdj S c a).length).sum +
      ((d3LeftList S c).map fun a =>
        ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum := by
  simp only [d3CharBlock, List.length_append, List.length_cons, List.length_nil,
    length_d3RightFlat, List.length_flatMap]
  have hmap : ((d3LeftList S c).map fun a => (d3LeftEntryFlat S c a).length) =
      (d3LeftList S c).map fun a =>
        (3 + 2 * (d3RowAdj S c a).length) +
        ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum :=
    List.map_congr_left fun a _ => length_d3LeftEntryFlat S c a
  rw [hmap, list_sum_add, list_sum_add, list_sum_const, list_sum_mul]
  omega

/-- Space bound for `𝒟₃` (Lemma 16): `d3Payload S` uses at most `10 * m + 2` words. -/
theorem length_d3Payload_le {σ : ℕ} (S : List (Fin σ)) :
    (d3Payload S).length ≤ 10 * rleSize S + 2 := by
  unfold d3Payload
  split_ifs with hle
  · rw [List.length_cons, length_encodeExplicitPayload, (d3Quads_represents S).length_eq_card]
    omega
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
    have hmap : ((d3ActiveChars S).map fun c => (d3CharBlock S c).length) =
        (d3ActiveChars S).map fun c =>
          ((2 + 2 * (d3RightList S c).length) + 3 * (d3LeftList S c).length) +
          (2 * ((d3LeftList S c).map fun a => (d3RowAdj S c a).length).sum +
            ((d3LeftList S c).map fun a =>
              ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum) :=
      List.map_congr_left fun c _ => by rw [length_d3CharBlock]; omega
    rw [hmap, list_sum_add, list_sum_add, list_sum_add, list_sum_add,
      list_sum_const, list_sum_mul, list_sum_mul, list_sum_mul]
    have hact := length_d3ActiveChars_le S
    have hL := sum_d3Left_le S
    have hR := sum_d3Right_le S
    have hA := sum_d3Adj_le S
    have hE := sum_d3Exps_le S
    omega

/-! ### `Fin 20` Word-RAM subroutine `d3Code` for Lemma 16 -/

private abbrev d3Ptr : Fin 20 := regIn
private abbrev d3Zero : Fin 20 := ⟨4, by omega⟩
private abbrev d3One : Fin 20 := ⟨5, by omega⟩
private abbrev d3Tmp : Fin 20 := ⟨6, by omega⟩
private abbrev d3CRem : Fin 20 := ⟨7, by omega⟩
private abbrev d3LRem : Fin 20 := ⟨8, by omega⟩
private abbrev d3RBase : Fin 20 := ⟨9, by omega⟩
private abbrev d3RN : Fin 20 := ⟨10, by omega⟩
private abbrev d3A : Fin 20 := ⟨11, by omega⟩
private abbrev d3IMax : Fin 20 := ⟨12, by omega⟩
private abbrev d3AdjRem : Fin 20 := ⟨13, by omega⟩
private abbrev d3J : Fin 20 := ⟨14, by omega⟩
private abbrev d3RPtr : Fin 20 := ⟨15, by omega⟩
private abbrev d3M : Fin 20 := ⟨16, by omega⟩
private abbrev d3Pos : Fin 20 := ⟨17, by omega⟩
private abbrev d3K : Fin 20 := ⟨18, by omega⟩
private abbrev d3ExpRem : Fin 20 := ⟨19, by omega⟩

private def d3EmitGapsCode : Code .standard 20 := ram[
  while d3K < d3M do [
    if d3Zero < d3ExpRem then [
      d3Tmp ← *d3Ptr;
      if d3Tmp = d3K then [
        d3Ptr ← d3Ptr + d3One;
        d3ExpRem ← d3ExpRem - d3One
      ] else [
        *regOut ← d3A;
        regOut ← regOut + d3One;
        *regOut ← d3K;
        regOut ← regOut + d3One;
        *regOut ← d3Pos;
        regOut ← regOut + d3One;
        d3Tmp ← #2;
        *regOut ← d3Tmp;
        regOut ← regOut + d3One
      ]
    ] else [
      *regOut ← d3A;
      regOut ← regOut + d3One;
      *regOut ← d3K;
      regOut ← regOut + d3One;
      *regOut ← d3Pos;
      regOut ← regOut + d3One;
      d3Tmp ← #2;
      *regOut ← d3Tmp;
      regOut ← regOut + d3One
    ];
    d3K ← d3K + d3One
  ]
]

private def d3RowMinCode : Code .standard 20 := ram[
  d3M ← *d3RPtr;
  d3RPtr ← d3RPtr + d3One;
  d3Pos ← *d3RPtr;
  d3RPtr ← d3RPtr + d3One;
  if d3IMax < d3M then [
    d3M ← d3IMax
  ] else [
    d3M ← d3M
  ];
  d3M ← d3M + d3One
]

private def d3RowAdjCode : Code .standard 20 := ram[
  d3ExpRem ← #0;
  if d3Zero < d3AdjRem then [
    d3Tmp ← *d3Ptr;
    if d3Tmp = d3J then [
      d3AdjRem ← d3AdjRem - d3One;
      d3Ptr ← d3Ptr + d3One;
      d3ExpRem ← *d3Ptr;
      d3Ptr ← d3Ptr + d3One
    ] else [
      d3Tmp ← d3Tmp
    ]
  ] else [
    d3Tmp ← d3Tmp
  ];
  d3K ← #1
]

private def d3RowCode : Code .standard 20 := ram[
  while d3J < d3RN do [
    ⟪d3RowMinCode⟫;
    ⟪d3RowAdjCode⟫;
    ⟪d3EmitGapsCode⟫;
    d3J ← d3J + d3One
  ]
]

private def d3LeftPrepCode : Code .standard 20 := ram[
  d3A ← *d3Ptr;
  d3Ptr ← d3Ptr + d3One;
  d3IMax ← *d3Ptr;
  d3Ptr ← d3Ptr + d3One;
  d3AdjRem ← *d3Ptr;
  d3Ptr ← d3Ptr + d3One;
  d3J ← #0;
  d3RPtr ← d3RBase
]

private def d3CharBlockCode : Code .standard 20 := ram[
  d3LRem ← *d3Ptr;
  d3Ptr ← d3Ptr + d3One;
  d3RN ← *d3Ptr;
  d3Ptr ← d3Ptr + d3One;
  d3RBase ← d3Ptr;
  d3Ptr ← d3Ptr + d3RN;
  d3Ptr ← d3Ptr + d3RN;
  while d3Zero < d3LRem do [
    ⟪d3LeftPrepCode⟫;
    ⟪d3RowCode⟫;
    d3LRem ← d3LRem - d3One
  ]
]

private def d3Mode1Code : Code .standard 20 := ram[
  d3Zero ← #0;
  d3One ← #1;
  d3Ptr ← d3Ptr + d3One;
  d3CRem ← *d3Ptr;
  d3Ptr ← d3Ptr + d3One;
  while d3Zero < d3CRem do [
    ⟪d3CharBlockCode⟫;
    d3CRem ← d3CRem - d3One
  ]
]

/-- Word-RAM subroutine for `𝒟₃` (Lemma 16): dispatches on mode `0` (`emitExplicitCode`) or
mode `1` (gap-emission scan over the compact `ℒ_c / ℛ_c / ℬ𝒮_{acb}` blocks in `d3Mode1Code`). -/
def d3Code : Code .standard 20 := ram[
  d3Zero ← #0;
  d3One ← #1;
  d3Tmp ← *regIn;
  if d3Tmp = d3Zero then [
    regIn ← regIn + d3One;
    ⟪emitExplicitCode⟫
  ] else [
    ⟪d3Mode1Code⟫
  ]
]

/-- Compiled standalone Word-RAM program for Lemma 16 (`M3_expression`). -/
def d3Program : Program .standard 20 :=
  standaloneProgram d3Code

/-! ### Execution proofs for the 4 Word-RAM subroutines -/

private theorem d3EmitGapsCode_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20}
    {c a b : Fin σ} {expBase outCur : ℕ}
    (hac : a ≠ c) (hbc : b ≠ c)
    (h0 : x.regs d3Zero = 0) (h1 : x.regs d3One = 1)
    (haReg : x.regs d3A = a.val) (hposReg : x.regs d3Pos = rightRunPos S c b)
    (hmReg : x.regs d3M = min (maxLeftExp S c a) (maxRightExp S c b) + 1)
    (hkReg : x.regs d3K = 1)
    (hptrReg : x.regs d3Ptr = expBase)
    (hremReg : x.regs d3ExpRem = (d3PairExps S c a b).length)
    (houtReg : x.regs regOut = outCur)
    (hexpHold : Block.HoldsList expBase (d3PairExps S c a b) x.mem)
    (hdisj : expBase + (d3PairExps S c a b).length ≤ outCur)
    (hfitOut : Fits w (outCur + 4 * (d3PairQuads S c a b).length))
    (hfitM : Fits w (min (maxLeftExp S c a) (maxRightExp S c b) + 1))
    (hfit2 : Fits w 2) :
    ∃ y, ExecWithin w d3EmitGapsCode x y
        (22 * ((d3PairExps S c a b).length + (d3PairQuads S c a b).length) + 2) ∧
      y.regs regOut = outCur + 4 * (d3PairQuads S c a b).length ∧
      y.regs d3Ptr = expBase + (d3PairExps S c a b).length ∧
      y.regs d3ExpRem = 0 ∧
      y.regs d3Zero = 0 ∧ y.regs d3One = 1 ∧
      y.regs d3CRem = x.regs d3CRem ∧ y.regs d3LRem = x.regs d3LRem ∧
      y.regs d3RBase = x.regs d3RBase ∧ y.regs d3RN = x.regs d3RN ∧
      y.regs d3A = a.val ∧ y.regs d3IMax = x.regs d3IMax ∧
      y.regs d3AdjRem = x.regs d3AdjRem ∧ y.regs d3J = x.regs d3J ∧
      y.regs d3RPtr = x.regs d3RPtr ∧
      y.regs regScr = x.regs regScr ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d3PairQuads S c a b)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (d3PairQuads S c a b).length ≤ addr →
        y.mem addr = x.mem addr) := by
  set M := min (maxLeftExp S c a) (maxRightExp S c b)
  set exps := d3PairExps S c a b
  have hpart : exps.length + (d3PairQuads S c a b).length = M :=
    d3PairExps_add_d3PairQuads hac hbc
  have hsorted : exps.Pairwise (· < ·) := (d3PairExps_spec S c a b).1
  let idxOf (k : ℕ) : ℕ := (exps.filter (· < k)).length
  let emitted (k : ℕ) : List MawQuad :=
    (((List.range (k - 1)).map (· + 1)).filter fun t => t ∉ exps).map fun t =>
      ⟨a.val, t, rightRunPos S c b, 2⟩
  have hem_le : ∀ k, 1 ≤ k → k ≤ M + 1 → (emitted k).length ≤ (d3PairQuads S c a b).length := by
    intro k hk1 hkM
    rw [d3PairQuads_eq_filter]
    simp only [emitted, List.length_map]
    change (((List.range (k - 1)).map (· + 1)).filter fun t => t ∉ exps).length ≤
      (((List.range M).map (· + 1)).filter fun t => t ∉ exps).length
    have hsplit : List.range M =
        List.range (k - 1) ++ (List.range (M - (k - 1))).map ((k - 1) + ·) := by
      have := @List.range_add (k - 1) (M - (k - 1))
      simpa only [Nat.add_sub_cancel' (by omega : k - 1 ≤ M)] using this
    rw [hsplit, List.map_append, List.filter_append, List.length_append]
    omega
  have hem_step : ∀ k, 1 ≤ k →
      (k ∈ exps → emitted (k + 1) = emitted k) ∧
      (k ∉ exps → emitted (k + 1) = emitted k ++ [⟨a.val, k, rightRunPos S c b, 2⟩]) := by
    intro k hk1
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    have hk_eq : (k - 1) + 1 = k := by omega
    constructor
    · intro hmem
      simp only [emitted]
      rw [hsub, List.range_succ, List.map_append, List.map_singleton, hk_eq,
        List.filter_append, List.filter_cons, List.filter_nil]
      simp [hmem]
    · intro hnot
      simp only [emitted]
      rw [hsub, List.range_succ, List.map_append, List.map_singleton, hk_eq,
        List.filter_append, List.filter_cons, List.filter_nil]
      simp [hnot]
  let I (y : Data 20) : Prop :=
    ∃ k, 1 ≤ k ∧ k ≤ M + 1 ∧
      y.regs d3K = k ∧
      y.regs d3M = M + 1 ∧
      y.regs d3Ptr = expBase + idxOf k ∧
      y.regs d3ExpRem = exps.length - idxOf k ∧
      y.regs regOut = outCur + 4 * (emitted k).length ∧
      y.regs d3Zero = 0 ∧ y.regs d3One = 1 ∧
      y.regs d3CRem = x.regs d3CRem ∧ y.regs d3LRem = x.regs d3LRem ∧
      y.regs d3RBase = x.regs d3RBase ∧ y.regs d3RN = x.regs d3RN ∧
      y.regs d3A = a.val ∧ y.regs d3IMax = x.regs d3IMax ∧
      y.regs d3AdjRem = x.regs d3AdjRem ∧ y.regs d3J = x.regs d3J ∧
      y.regs d3RPtr = x.regs d3RPtr ∧ y.regs d3Pos = rightRunPos S c b ∧
      y.regs regScr = x.regs regScr ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (emitted k)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (emitted k).length ≤ addr → y.mem addr = x.mem addr)
  apply WP.exists_execWithin
  unfold d3EmitGapsCode
  refine WP.of_spec (ExecWithin.loop_invariant (T := 20) I (fun y => M + 1 - y.regs d3K) ?_ ?_) ?_
  · rintro y ⟨k, hk1, hkM, hyk, hym, hyptr, hyrem, hyout, hy0, hy1, hycr, hylr, hyrb, hyrn,
      hya, hyim, hyar, hyj, hyrp, hypos, hyscr, hyhdr, hyhold, hymem⟩ hc
    have hklt : k < M + 1 := by simp only [Cond.holds_lt, hyk, hym] at hc; exact hc
    have hpref := sorted_lt_prefix hsorted k
    have hidx_le : idxOf k ≤ exps.length := hpref.2.1
    have hem_le_k := hem_le k hk1 hkM
    by_cases hmem : k ∈ exps
    · obtain ⟨hlt, hget, hstep_idx⟩ := hpref.2.2.2.2.1 hmem
      have hmem_exp : y.mem (expBase + idxOf k) = k := by
        have hlen_e : exps.length = (d3PairExps S c a b).length := rfl
        have hidx_lt : idxOf k < exps.length := hlt
        rw [hymem _ (Or.inl (by omega))]
        have := hexpHold.get (idxOf k) hlt
        rwa [hget] at this
      have hem_eq := (hem_step k hk1).1 hmem
      wram_exec [hyk, hym, hyptr, hyrem, hyout, hy0, hy1, hmem_exp]
      refine ⟨⟨k + 1, by omega, by omega, by wram_simp, by wram_simp [hym],
        by wram_simp [idxOf, hstep_idx]; omega, by wram_simp [idxOf, hstep_idx]; omega,
        by wram_simp [hem_eq, hyout], by wram_simp [hy0], by wram_simp [hy1],
        by wram_simp [hycr], by wram_simp [hylr], by wram_simp [hyrb], by wram_simp [hyrn],
        by wram_simp [hya], by wram_simp [hyim], by wram_simp [hyar], by wram_simp [hyj],
        by wram_simp [hyrp], by wram_simp [hypos], by wram_simp [hyscr], by wram_simp [hyhdr],
        by rw [hem_eq]; exact hyhold,
        fun addr had => hymem addr (by rw [hem_eq] at had; exact had)⟩,
        by wram_simp; omega⟩
    · obtain ⟨hne_get, hstep_idx⟩ := hpref.2.2.2.2.2 hmem
      have hem_succ := (hem_step k hk1).2 hmem
      have hem_len1 : (emitted (k + 1)).length = (emitted k).length + 1 := by
        rw [hem_succ, List.length_append, List.length_singleton]
      have hem_le1 : (emitted k).length + 1 ≤ (d3PairQuads S c a b).length := by
        rw [← hem_len1]; exact hem_le (k + 1) (by omega) (by omega)
      by_cases hlt : idxOf k < exps.length
      · have hne : exps[idxOf k]'hlt ≠ k := hne_get hlt
        have hmem_exp : y.mem (expBase + idxOf k) = exps[idxOf k]'hlt := by
          rw [hymem _ (Or.inl (by omega))]; exact hexpHold.get (idxOf k) hlt
        wram_exec [hyk, hym, hyptr, hyrem, hyout, hy0, hy1, hya, hypos, hmem_exp, hne]
        refine ⟨⟨k + 1, by omega, by omega, by wram_simp, by wram_simp [hym],
          by wram_simp [idxOf, hstep_idx, hyptr], by wram_simp [idxOf, hstep_idx, hyrem],
          by wram_simp [hem_len1]; omega, by wram_simp [hy0], by wram_simp [hy1],
          by wram_simp [hycr], by wram_simp [hylr], by wram_simp [hyrb], by wram_simp [hyrn],
          by wram_simp [hya], by wram_simp [hyim], by wram_simp [hyar], by wram_simp [hyj],
          by wram_simp [hyrp], by wram_simp [hypos], by wram_simp [hyscr], by wram_simp [hyhdr],
          ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
        · rw [hem_succ]; wram_simp
          have hq := holdsList_append_quad hyhold ⟨a.val, k, rightRunPos S c b, 2⟩
          refine hq.frame fun addr ha1 ha2 => ?_
          rw [show outCur + 4 * (emitted k).length + 1 + 1 =
              outCur + 4 * (emitted k).length + 2 by omega,
            show outCur + 4 * (emitted k).length + 2 + 1 =
              outCur + 4 * (emitted k).length + 3 by omega]
        · wram_simp; exact hymem addr (by rw [hem_len1] at had; omega)
      · have hidx_eq : idxOf k = exps.length := by omega
        wram_exec [hyk, hym, hyptr, hyrem, hyout, hy0, hy1, hya, hypos, hidx_eq]
        refine ⟨⟨k + 1, by omega, by omega, by wram_simp, by wram_simp [hym],
          by wram_simp [idxOf, hstep_idx, hyptr], by wram_simp [idxOf, hstep_idx, hyrem],
          by wram_simp [hem_len1]; omega, by wram_simp [hy0], by wram_simp [hy1],
          by wram_simp [hycr], by wram_simp [hylr], by wram_simp [hyrb], by wram_simp [hyrn],
          by wram_simp [hya], by wram_simp [hyim], by wram_simp [hyar], by wram_simp [hyj],
          by wram_simp [hyrp], by wram_simp [hypos], by wram_simp [hyscr], by wram_simp [hyhdr],
          ?_, fun addr had => ?_⟩, by wram_simp; omega⟩
        · rw [hem_succ]; wram_simp
          have hq := holdsList_append_quad hyhold ⟨a.val, k, rightRunPos S c b, 2⟩
          refine hq.frame fun addr ha1 ha2 => ?_
          rw [show outCur + 4 * (emitted k).length + 1 + 1 =
              outCur + 4 * (emitted k).length + 2 by omega,
            show outCur + 4 * (emitted k).length + 2 + 1 =
              outCur + 4 * (emitted k).length + 3 by omega]
        · wram_simp; exact hymem addr (by rw [hem_len1] at had; omega)
  · have hidx1 : idxOf 1 = 0 := by
      simp only [idxOf, List.length_eq_zero_iff, List.filter_eq_nil_iff, decide_eq_true_eq]
      intro ℓ hℓ
      have hb := d3PairExps_bounds hac hbc hℓ
      omega
    have hem1 : emitted 1 = [] := by simp [emitted]
    refine ⟨1, le_rfl, by omega, hkReg, hmReg, by simp [hidx1, hptrReg],
      by simp [hidx1, hremReg], by simp [hem1, houtReg], h0, h1,
      rfl, rfl, rfl, rfl, haReg, rfl, rfl, rfl, rfl, hposReg, rfl, rfl,
      by simpa [hem1, encodeQuads_nil] using Block.holdsList_nil outCur x.mem, fun _ _ => rfl⟩
  · rintro y ⟨⟨k, hk1, hkM, hyk, hym, hyptr, hyrem, hyout, hy0, hy1, hycr, hylr, hyrb, hyrn,
      hya, hyim, hyar, hyj, hyrp, -, hyscr, hyhdr, hyhold, hymem⟩, hnc⟩
    have hk_eq : k = M + 1 := by simp only [Cond.holds_lt, hyk, hym, not_lt] at hnc; omega
    have hidxM : idxOf (M + 1) = exps.length := by
      have hfilt : exps.filter (· < M + 1) = exps := by
        rw [List.filter_eq_self]
        intro ℓ hℓ
        have hb := d3PairExps_bounds hac hbc hℓ
        exact decide_eq_true (by dsimp only [M]; omega)
      simp only [idxOf, hfilt]
    have hemM : emitted (M + 1) = d3PairQuads S c a b := by
      rw [d3PairQuads_eq_filter]
      simp only [emitted, Nat.add_sub_cancel, M, exps]
    rw [hk_eq, hidxM] at hyptr hyrem
    rw [hk_eq, hemM] at hyout hyhold hymem
    refine ⟨by rw [hkReg]; omega, hyout, hyptr, by omega, hy0, hy1, hycr, hylr, hyrb, hyrn,
      hya, hyim, hyar, hyj, hyrp, hyscr, hyhdr, hyhold, hymem⟩

private theorem d3RowMinCode_exec {w : ℕ} {y : Data 20} {rBase j iMax jMax pos : ℕ}
    (h1 : y.regs d3One = 1) (hyrp : y.regs d3RPtr = rBase + 2 * j) (hyim : y.regs d3IMax = iMax)
    (hmem0 : y.mem (rBase + 2 * j) = jMax) (hmem1 : y.mem (rBase + 2 * j + 1) = pos)
    (hfitR : Fits w (rBase + 2 * j + 2)) (hfitM : Fits w (min iMax jMax + 1)) :
    ∃ s, ExecWithin w d3RowMinCode y s 8 ∧
      s.mem = y.mem ∧
      s.regs d3Zero = y.regs d3Zero ∧ s.regs d3One = 1 ∧
      s.regs d3Ptr = y.regs d3Ptr ∧
      s.regs d3CRem = y.regs d3CRem ∧ s.regs d3LRem = y.regs d3LRem ∧
      s.regs d3RBase = y.regs d3RBase ∧ s.regs d3RN = y.regs d3RN ∧
      s.regs d3A = y.regs d3A ∧ s.regs d3IMax = iMax ∧
      s.regs d3AdjRem = y.regs d3AdjRem ∧ s.regs d3J = y.regs d3J ∧
      s.regs d3RPtr = rBase + 2 * (j + 1) ∧
      s.regs d3M = min iMax jMax + 1 ∧
      s.regs d3Pos = pos ∧
      s.regs regOut = y.regs regOut ∧
      s.regs regScr = y.regs regScr ∧ s.regs regOutHdr = y.regs regOutHdr := by
  have hfitR1 : Fits w (rBase + 2 * j + 1) := hfitR.of_le (by omega)
  apply WP.exists_execWithin
  unfold d3RowMinCode
  by_cases hlt : iMax < jMax
  · have hmin : min iMax jMax = iMax := by omega
    rw [hmin] at hfitM ⊢
    wram_exec [h1, hyrp, hyim, hmem0, hmem1, hlt]
    refine ⟨rfl, by wram_simp, by wram_simp [h1], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hyim], by wram_simp, by wram_simp,
      by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  · have hmin : min iMax jMax = jMax := by omega
    rw [hmin] at hfitM ⊢
    wram_exec [h1, hyrp, hyim, hmem0, hmem1, hlt]
    refine ⟨rfl, by wram_simp, by wram_simp [h1], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hyim], by wram_simp, by wram_simp,
      by wram_simp; omega, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

private theorem d3RowAdjCode_exec {σ w : ℕ} {S : List (Fin σ)} {y : Data 20}
    {c a : Fin σ} {adjBase j : ℕ} (hjlt : j < (d3RightList S c).length)
    (h0 : y.regs d3Zero = 0) (h1 : y.regs d3One = 1) (hyj : y.regs d3J = j)
    (hyptr : y.regs d3Ptr = adjBase +
      (((d3RowAdj S c a).take (((d3RowAdj S c a).map Prod.fst).filter (· < j)).length).flatMap
        d3AdjEntryFlat).length)
    (hyar : y.regs d3AdjRem = (d3RowAdj S c a).length -
      (((d3RowAdj S c a).map Prod.fst).filter (· < j)).length)
    (hadjHold : Block.HoldsList adjBase (d3RowAdjFlat S c a) y.mem)
    (hfitA : Fits w (adjBase + (d3RowAdjFlat S c a).length))
    (hfit2 : Fits w 2) :
    let adj := d3RowAdj S c a
    let b := (d3RightList S c)[j]'hjlt
    let exps := d3PairExps S c a b
    let idx1 := ((adj.map Prod.fst).filter (· < j + 1)).length
    let off1 := ((adj.take idx1).flatMap d3AdjEntryFlat).length
    ∃ s expBase, ExecWithin w d3RowAdjCode y s 9 ∧
      s.mem = y.mem ∧
      s.regs d3Zero = 0 ∧ s.regs d3One = 1 ∧
      s.regs d3CRem = y.regs d3CRem ∧ s.regs d3LRem = y.regs d3LRem ∧
      s.regs d3RBase = y.regs d3RBase ∧ s.regs d3RN = y.regs d3RN ∧
      s.regs d3A = y.regs d3A ∧ s.regs d3IMax = y.regs d3IMax ∧
      s.regs d3J = j ∧ s.regs d3RPtr = y.regs d3RPtr ∧
      s.regs d3M = y.regs d3M ∧ s.regs d3Pos = y.regs d3Pos ∧
      s.regs d3AdjRem = adj.length - idx1 ∧
      s.regs d3K = 1 ∧
      s.regs d3Ptr = expBase ∧
      s.regs d3ExpRem = exps.length ∧
      s.regs regOut = y.regs regOut ∧
      s.regs regScr = y.regs regScr ∧ s.regs regOutHdr = y.regs regOutHdr ∧
      Block.HoldsList expBase exps s.mem ∧
      expBase + exps.length = adjBase + off1 := by
  set adj := d3RowAdj S c a
  set b := (d3RightList S c)[j]'hjlt
  set exps := d3PairExps S c a b
  set idx := ((adj.map Prod.fst).filter (· < j)).length
  set off := ((adj.take idx).flatMap d3AdjEntryFlat).length
  set idx1 := ((adj.map Prod.fst).filter (· < j + 1)).length
  set off1 := ((adj.take idx1).flatMap d3AdjEntryFlat).length
  obtain ⟨hadj_sorted, hadj_mem, hadj_iff, -⟩ := d3RowAdj_spec S c a
  have hpref := sorted_lt_prefix hadj_sorted j
  have hidx_le : idx ≤ adj.length := by simpa [idx] using hpref.2.1
  have hfit1 : Fits w 1 := hfit2.of_le (by omega)
  have hfit0 : Fits w 0 := hfit2.of_le (by omega)
  have hslice_adj : ∀ (hlt : idx < adj.length),
      Block.HoldsList (adjBase + off) (d3AdjEntryFlat (adj[idx]'hlt)) y.mem ∧
      off + (d3AdjEntryFlat (adj[idx]'hlt)).length ≤ (d3RowAdjFlat S c a).length := by
    intro hlt
    have hsp : adj = adj.take idx ++ (adj[idx]'hlt :: adj.drop (idx + 1)) := by
      have := List.take_append_drop idx adj
      rw [List.drop_eq_getElem_cons hlt] at this
      exact this.symm
    have hfl : d3RowAdjFlat S c a =
        (adj.take idx).flatMap d3AdjEntryFlat ++
        (d3AdjEntryFlat (adj[idx]'hlt) ++ (adj.drop (idx + 1)).flatMap d3AdjEntryFlat) := by
      unfold d3RowAdjFlat
      conv_lhs => rw [show d3RowAdj S c a = adj from rfl, hsp]
      rw [List.flatMap_append, List.flatMap_cons]
    have hlen_le : off + (d3AdjEntryFlat (adj[idx]'hlt)).length ≤ (d3RowAdjFlat S c a).length := by
      rw [hfl, List.length_append, List.length_append]
      change off + (d3AdjEntryFlat (adj[idx]'hlt)).length ≤ off + (_ + _)
      omega
    rw [hfl] at hadjHold
    have hs1 := (Block.holdsList_append_iff.mp hadjHold).2
    have hs2 := (Block.holdsList_append_iff.mp hs1).1
    exact ⟨hs2, hlen_le⟩
  by_cases hemp : exps = []
  · have hj_not : j ∉ adj.map Prod.fst := by
      intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨p, hp, rfl⟩ := hmem
      obtain ⟨hj_p, hp2, hpne⟩ := hadj_mem p hp
      exact hpne (by rw [hp2]; exact hemp)
    obtain ⟨hne_get, hidx1_eq⟩ := hpref.2.2.2.2.2 hj_not
    have hidx1_val : idx1 = idx := hidx1_eq
    have hoff1_val : off1 = off := by simp [off1, off, hidx1_val]
    suffices ∃ s, ExecWithin w d3RowAdjCode y s 9 ∧
        s.mem = y.mem ∧
        s.regs d3Zero = 0 ∧ s.regs d3One = 1 ∧
        s.regs d3CRem = y.regs d3CRem ∧ s.regs d3LRem = y.regs d3LRem ∧
        s.regs d3RBase = y.regs d3RBase ∧ s.regs d3RN = y.regs d3RN ∧
        s.regs d3A = y.regs d3A ∧ s.regs d3IMax = y.regs d3IMax ∧
        s.regs d3J = j ∧ s.regs d3RPtr = y.regs d3RPtr ∧
        s.regs d3M = y.regs d3M ∧ s.regs d3Pos = y.regs d3Pos ∧
        s.regs d3AdjRem = adj.length - idx1 ∧
        s.regs d3K = 1 ∧
        s.regs d3Ptr = adjBase + off ∧
        s.regs d3ExpRem = 0 ∧
        s.regs regOut = y.regs regOut ∧
        s.regs regScr = y.regs regScr ∧ s.regs regOutHdr = y.regs regOutHdr by
      rcases this with ⟨s, hs_exec, hs_mem, hs0, hs1, hscr, hslr, hsrb, hsrn, hsa, hsim, hsj,
        hsrp, hsm, hspos, hsar, hsk, hsptr, hser, hsout, hsscr, hshdr⟩
      refine ⟨s, adjBase + off, hs_exec, hs_mem, hs0, hs1, hscr, hslr, hsrb, hsrn, hsa, hsim, hsj,
        hsrp, hsm, hspos, hsar, hsk, hsptr,
        by change s.regs d3ExpRem = exps.length; rw [hemp]; exact hser, hsout, hsscr, hshdr,
        by
          change Block.HoldsList (adjBase + off) exps s.mem
          rw [hemp]; exact Block.holdsList_nil _ _,
        by change adjBase + off + exps.length = adjBase + off1; rw [hemp, hoff1_val]; simp⟩
    apply WP.exists_execWithin
    unfold d3RowAdjCode
    by_cases hlt : idx < adj.length
    · have hne_j : (adj[idx]'hlt).1 ≠ j := by
        have h1 := hne_get (by simpa using hlt)
        simpa [List.getElem_map] using h1
      have hmem_j : y.mem (adjBase + off) = (adj[idx]'hlt).1 := by
        simpa [d3AdjEntryFlat] using (hslice_adj hlt).1.get 0 (by simp [d3AdjEntryFlat])
      wram_exec [h0, h1, hyj, hyptr, hyar, hmem_j, hne_j]
      refine ⟨rfl, by wram_simp [h0], by wram_simp [h1], by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hyj],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp [hyar, hidx1_val],
        by wram_simp, by wram_simp [hyptr], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    · have heq_len : idx = adj.length := by omega
      wram_exec [h0, h1, hyj, hyptr, hyar, heq_len]
      refine ⟨rfl, by wram_simp [h0], by wram_simp [h1], by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hyj],
        by wram_simp, by wram_simp, by wram_simp, by wram_simp [hyar, hidx1_val],
        by wram_simp, by wram_simp [hyptr], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  · have hmem_adj : (j, exps) ∈ adj := (hadj_iff j hjlt).mp hemp
    have hj_mem : j ∈ adj.map Prod.fst := List.mem_map.mpr ⟨(j, exps), hmem_adj, rfl⟩
    obtain ⟨hlt_m, hget_m, hidx1_eq⟩ := hpref.2.2.2.2.1 hj_mem
    have hlt : idx < adj.length := by simpa using hlt_m
    have hfst : (adj[idx]'hlt).1 = j := by simpa using hget_m
    obtain ⟨hj_p, hsnd, -⟩ := hadj_mem (adj[idx]'hlt) (List.getElem_mem hlt)
    have hp_eq : adj[idx]'hlt = (j, exps) := Prod.ext hfst (by
      rw [hsnd]; congr 1; simp only [b]; congr 1)
    have hidx1_val : idx1 = idx + 1 := hidx1_eq
    have hoff1_val : off1 = off + 2 + exps.length := by
      simp only [off1, hidx1_val, List.take_succ_eq_append_getElem hlt, List.flatMap_append,
        List.flatMap_singleton, hp_eq, d3AdjEntryFlat, List.length_append, List.length_cons,
        List.length_nil]
      change off + (2 + exps.length) = off + 2 + exps.length
      omega
    obtain ⟨hent_hold, hent_le⟩ := hslice_adj hlt
    rw [hp_eq] at hent_hold hent_le
    simp only [d3AdjEntryFlat] at hent_hold hent_le
    have hmem0 : y.mem (adjBase + off) = j := by simpa using hent_hold.get 0 (by simp)
    have hmem1 : y.mem (adjBase + off + 1) = exps.length := by
      simpa [Nat.add_assoc] using hent_hold.get 1 (by simp)
    have hexps_hold : Block.HoldsList (adjBase + off + 2) exps y.mem := by
      have := (Block.holdsList_append_iff.mp hent_hold).2
      simpa [Nat.add_assoc] using this
    have hlen_ent : ([j, exps.length] ++ exps).length = 2 + exps.length := by simp; omega
    have hfitA1 : Fits w (adjBase + off + 1) := hfitA.of_le (by omega)
    have hfitA2 : Fits w (adjBase + off + 2) := hfitA.of_le (by omega)
    have hfitRem : Fits w (adj.length - idx - 1) := hfitA.of_le (by
      have hlen_le : adj.length ≤ (d3RowAdjFlat S c a).length := by
        have h1 : ∀ l : List (ℕ × List ℕ), l.length ≤ (l.flatMap d3AdjEntryFlat).length := by
          intro l; induction l with
          | nil => simp
          | cons _ _ ih => simp [d3AdjEntryFlat]; omega
        exact h1 adj
      omega)
    suffices ∃ s, ExecWithin w d3RowAdjCode y s 9 ∧
        s.mem = y.mem ∧
        s.regs d3Zero = 0 ∧ s.regs d3One = 1 ∧
        s.regs d3CRem = y.regs d3CRem ∧ s.regs d3LRem = y.regs d3LRem ∧
        s.regs d3RBase = y.regs d3RBase ∧ s.regs d3RN = y.regs d3RN ∧
        s.regs d3A = y.regs d3A ∧ s.regs d3IMax = y.regs d3IMax ∧
        s.regs d3J = j ∧ s.regs d3RPtr = y.regs d3RPtr ∧
        s.regs d3M = y.regs d3M ∧ s.regs d3Pos = y.regs d3Pos ∧
        s.regs d3AdjRem = adj.length - idx1 ∧
        s.regs d3K = 1 ∧
        s.regs d3Ptr = adjBase + off + 2 ∧
        s.regs d3ExpRem = exps.length ∧
        s.regs regOut = y.regs regOut ∧
        s.regs regScr = y.regs regScr ∧ s.regs regOutHdr = y.regs regOutHdr by
      rcases this with ⟨s, hs_exec, hs_mem, hs0, hs1, hscr, hslr, hsrb, hsrn, hsa, hsim, hsj,
        hsrp, hsm, hspos, hsar, hsk, hsptr, hser, hsout, hsscr, hshdr⟩
      refine ⟨s, adjBase + off + 2, hs_exec, hs_mem, hs0, hs1, hscr, hslr, hsrb, hsrn, hsa, hsim,
        hsj, hsrp, hsm, hspos, hsar, hsk, hsptr, hser, hsout, hsscr, hshdr,
        by rw [hs_mem]; exact hexps_hold,
        by change adjBase + off + 2 + exps.length = adjBase + off1; rw [hoff1_val]; omega⟩
    apply WP.exists_execWithin
    unfold d3RowAdjCode
    wram_exec [h0, h1, hyj, hyptr, hyar, hmem0, hmem1]
    refine ⟨rfl, by wram_simp [h0], by wram_simp [h1], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp [hyj],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [hidx1_val]; omega,
      by wram_simp, by wram_simp [Nat.add_assoc], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp⟩

private theorem d3RowCode_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20}
    {c a : Fin σ} {rBase adjBase outCur : ℕ}
    (ha : a ∈ d3LeftList S c)
    (h0 : x.regs d3Zero = 0) (h1 : x.regs d3One = 1)
    (hrb : x.regs d3RBase = rBase) (hrn : x.regs d3RN = (d3RightList S c).length)
    (haReg : x.regs d3A = a.val) (himReg : x.regs d3IMax = maxLeftExp S c a)
    (hjReg : x.regs d3J = 0) (hrpReg : x.regs d3RPtr = rBase)
    (hptrReg : x.regs d3Ptr = adjBase)
    (harReg : x.regs d3AdjRem = (d3RowAdj S c a).length)
    (houtReg : x.regs regOut = outCur)
    (hrHold : Block.HoldsList rBase (d3RightFlat S c) x.mem)
    (hadjHold : Block.HoldsList adjBase (d3RowAdjFlat S c a) x.mem)
    (hdisjR : rBase + (d3RightFlat S c).length ≤ outCur)
    (hdisjA : adjBase + (d3RowAdjFlat S c a).length ≤ outCur)
    (hfitOut : Fits w (outCur + 4 * ((d3RightList S c).flatMap (d3PairQuads S c a)).length))
    (hfitM : ∀ b ∈ d3RightList S c, Fits w (min (maxLeftExp S c a) (maxRightExp S c b) + 1))
    (hfit2 : Fits w 2) :
    ∃ y, ExecWithin w d3RowCode x y
        (24 * ((d3RightList S c).length +
          ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum +
          ((d3RightList S c).flatMap (d3PairQuads S c a)).length) + 2) ∧
      y.regs regOut = outCur + 4 * ((d3RightList S c).flatMap (d3PairQuads S c a)).length ∧
      y.regs d3Ptr = adjBase + (d3RowAdjFlat S c a).length ∧
      y.regs d3AdjRem = 0 ∧
      y.regs d3Zero = 0 ∧ y.regs d3One = 1 ∧
      y.regs d3CRem = x.regs d3CRem ∧ y.regs d3LRem = x.regs d3LRem ∧
      y.regs d3RBase = rBase ∧ y.regs d3RN = (d3RightList S c).length ∧
      y.regs regScr = x.regs regScr ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads ((d3RightList S c).flatMap (d3PairQuads S c a))) y.mem ∧
      (∀ addr, addr < outCur ∨
          outCur + 4 * ((d3RightList S c).flatMap (d3PairQuads S c a)).length ≤ addr →
        y.mem addr = x.mem addr) := by
  set R := d3RightList S c
  set adj := d3RowAdj S c a
  set rowQuads := R.flatMap (d3PairQuads S c a)
  have hac : a ≠ c := (mem_d3LeftList_iff.mp ha).2.1
  obtain ⟨-, hadj_mem, -, -⟩ := d3RowAdj_spec S c a
  let adjIdx (j : ℕ) : ℕ := ((adj.map Prod.fst).filter (· < j)).length
  let adjOff (j : ℕ) : ℕ := ((adj.take (adjIdx j)).flatMap d3AdjEntryFlat).length
  let prefQuads (j : ℕ) : List MawQuad := (R.take j).flatMap (d3PairQuads S c a)
  let remExps (j : ℕ) : ℕ := ((R.drop j).map fun b => (d3PairExps S c a b).length).sum
  let remQuads (j : ℕ) : ℕ := ((R.drop j).flatMap (d3PairQuads S c a)).length
  have htake_drop_q : ∀ j ≤ R.length, (prefQuads j).length + remQuads j = rowQuads.length := by
    intro j hj
    simp only [prefQuads, remQuads, rowQuads]
    rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
  have hr_get : ∀ j (hj : j < R.length),
      x.mem (rBase + 2 * j) = maxRightExp S c (R[j]'hj) ∧
      x.mem (rBase + 2 * j + 1) = rightRunPos S c (R[j]'hj) := by
    intro j hj
    have hsplit : R = R.take j ++ (R[j]'hj :: R.drop (j + 1)) := by
      have := List.take_append_drop j R
      rw [List.drop_eq_getElem_cons hj] at this
      exact this.symm
    have hrf : d3RightFlat S c =
        ((R.take j).flatMap fun b => [maxRightExp S c b, rightRunPos S c b]) ++
        ([maxRightExp S c (R[j]'hj), rightRunPos S c (R[j]'hj)] ++
          ((R.drop (j + 1)).flatMap fun b => [maxRightExp S c b, rightRunPos S c b])) := by
      unfold d3RightFlat
      conv_lhs => rw [show d3RightList S c = R from rfl, hsplit]
      rw [List.flatMap_append, List.flatMap_cons]
    have hpref_len : ((R.take j).flatMap fun b => [maxRightExp S c b, rightRunPos S c b]).length =
        2 * j := by
      simp only [List.length_flatMap, List.length_cons, List.length_nil]
      rw [list_sum_const, List.length_take, Nat.min_eq_left (by omega)]
    rw [hrf] at hrHold
    have hs1 := (Block.holdsList_append_iff.mp hrHold).2
    rw [hpref_len] at hs1
    have hs2 := (Block.holdsList_append_iff.mp hs1).1
    exact ⟨by simpa using hs2.get 0 (by simp), by simpa [Nat.add_assoc] using hs2.get 1 (by simp)⟩
  let I (y : Data 20) : Prop :=
    ∃ j ≤ R.length,
      y.regs d3J = j ∧
      y.regs d3RPtr = rBase + 2 * j ∧
      y.regs d3Ptr = adjBase + adjOff j ∧
      y.regs d3AdjRem = adj.length - adjIdx j ∧
      y.regs regOut = outCur + 4 * (prefQuads j).length ∧
      y.regs d3Zero = 0 ∧ y.regs d3One = 1 ∧
      y.regs d3CRem = x.regs d3CRem ∧ y.regs d3LRem = x.regs d3LRem ∧
      y.regs d3RBase = rBase ∧ y.regs d3RN = R.length ∧
      y.regs d3A = a.val ∧ y.regs d3IMax = maxLeftExp S c a ∧
      y.regs regScr = x.regs regScr ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (prefQuads j)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (prefQuads j).length ≤ addr → y.mem addr = x.mem addr)
  let Φ (y : Data 20) : ℕ :=
    24 * ((R.length - y.regs d3J) + remExps (y.regs d3J) + remQuads (y.regs d3J))
  have hloop := ExecWithin.loop_potential (w := w) (x := x) (cond := .lt d3J d3RN)
    (body := ram[ ⟪d3RowMinCode⟫; ⟪d3RowAdjCode⟫; ⟪d3EmitGapsCode⟫; d3J ← d3J + d3One ])
    I Φ ?_ ?_
  · obtain ⟨y, hy_exec, ⟨j, hjR, hyj, -, hyptr, hyar, hyout, hy0, hy1, hycr, hylr, hyrb, hyrn,
      -, -, hyscr, hyhdr, hyhold, hymem⟩, hnc⟩ := hloop
    have hj_eq : j = R.length := by simp only [Cond.holds_lt, hyj, hyrn, not_lt] at hnc; omega
    have hadj_all : adjIdx R.length = adj.length := by
      have hf : (adj.map Prod.fst).filter (· < R.length) = adj.map Prod.fst := by
        rw [List.filter_eq_self]
        intro t ht
        rw [List.mem_map] at ht
        obtain ⟨p, hp, rfl⟩ := ht
        obtain ⟨hj_p, -, -⟩ := hadj_mem p hp
        exact decide_eq_true hj_p
      simp only [adjIdx, hf, List.length_map]
    have hoff_all : adjOff R.length = (d3RowAdjFlat S c a).length := by
      simp only [adjOff, hadj_all, List.take_length, d3RowAdjFlat, adj]
    have hpref_all : prefQuads R.length = rowQuads := by
      simp only [prefQuads, List.take_length, rowQuads]
    rw [hj_eq, hoff_all] at hyptr
    rw [hj_eq, hadj_all] at hyar
    rw [hj_eq, hpref_all] at hyout hyhold hymem
    have hΦ0 : Φ x = 24 * (R.length + ((R.map fun b => (d3PairExps S c a b).length).sum) +
        rowQuads.length) := by
      simp [Φ, hjReg, remExps, remQuads, rowQuads]
    rw [hΦ0] at hy_exec
    exact ⟨y, hy_exec, hyout, hyptr, by omega, hy0, hy1, hycr, hylr, hyrb, hyrn,
      hyscr, hyhdr, hyhold, hymem⟩
  · rintro y ⟨j, hjR, hyj, hyrp, hyptr, hyar, hyout, hy0, hy1, hycr, hylr, hyrb, hyrn,
      hya, hyim, hyscr, hyhdr, hyhold, hymem⟩ hc
    have hjlt : j < R.length := by simp only [Cond.holds_lt, hyj, hyrn] at hc; exact hc
    set b := R[j]'hjlt
    have hbR : b ∈ R := List.getElem_mem hjlt
    have hbc : b ≠ c := (mem_d3RightList_iff.mp hbR).2.1
    set exps := d3PairExps S c a b
    set qs := d3PairQuads S c a b
    have hstep_pref : prefQuads (j + 1) = prefQuads j ++ qs := by
      simp only [prefQuads, List.take_succ_eq_append_getElem hjlt, List.flatMap_append,
        List.flatMap_singleton, qs, b]
    have hstep_remE : remExps j = exps.length + remExps (j + 1) := by
      simp only [remExps, List.drop_eq_getElem_cons hjlt, List.map_cons, List.sum_cons, exps, b]
    have hstep_remQ : remQuads j = qs.length + remQuads (j + 1) := by
      simp only [remQuads, List.drop_eq_getElem_cons hjlt, List.flatMap_cons, List.length_append,
        qs, b]
    have hpref_le : (prefQuads j).length + qs.length ≤ rowQuads.length := by
      have := htake_drop_q (j + 1) (by omega)
      rw [hstep_pref, List.length_append] at this; omega
    have hdisjR' : rBase + 2 * R.length ≤ outCur := by
      rw [length_d3RightFlat] at hdisjR; exact hdisjR
    have hmem_r0 : y.mem (rBase + 2 * j) = maxRightExp S c b := by
      rw [hymem _ (Or.inl (by omega))]
      exact (hr_get j hjlt).1
    have hmem_r1 : y.mem (rBase + 2 * j + 1) = rightRunPos S c b := by
      rw [hymem _ (Or.inl (by omega))]
      exact (hr_get j hjlt).2
    have hadj_y : Block.HoldsList adjBase (d3RowAdjFlat S c a) y.mem :=
      hadjHold.frame fun addr _ ha2 => hymem addr (Or.inl (by omega))
    obtain ⟨s₁, hs1_exec, hs1_mem, hs1_0, hs1_1, hs1_ptr, hs1_cr, hs1_lr, hs1_rb, hs1_rn,
        hs1_a, hs1_im, hs1_ar, hs1_j, hs1_rp, hs1_m, hs1_pos, hs1_out, hs1_scr, hs1_hdr⟩ :=
      d3RowMinCode_exec hy1 hyrp hyim hmem_r0 hmem_r1
        (hfitOut.of_le (by omega)) (hfitM b hbR)
    obtain ⟨s₂, expBase, hs2_exec, hs2_mem, hs2_0, hs2_1, hs2_cr, hs2_lr, hs2_rb, hs2_rn,
        hs2_a, hs2_im, hs2_j, hs2_rp, hs2_m, hs2_pos, hs2_ar, hs2_k, hs2_ptr, hs2_er,
        hs2_out, hs2_scr, hs2_hdr, hs2_eh, hexp_end⟩ :=
      d3RowAdjCode_exec hjlt (hs1_0.trans hy0) hs1_1 (hs1_j.trans hyj)
        (hs1_ptr.trans hyptr) (hs1_ar.trans hyar) (by rw [hs1_mem]; exact hadj_y)
        (hfitOut.of_le (by omega)) hfit2
    have hoff1_le : adjOff (j + 1) ≤ (d3RowAdjFlat S c a).length := by
      have hsp : adj = adj.take (adjIdx (j + 1)) ++ adj.drop (adjIdx (j + 1)) :=
        (List.take_append_drop _ _).symm
      calc adjOff (j + 1)
          ≤ ((adj.take (adjIdx (j + 1))).flatMap d3AdjEntryFlat).length +
              ((adj.drop (adjIdx (j + 1))).flatMap d3AdjEntryFlat).length := Nat.le_add_right _ _
        _ = (d3RowAdjFlat S c a).length := by
            rw [← List.length_append, ← List.flatMap_append, ← hsp]; rfl
    have hexp_end' : expBase + exps.length = adjBase + adjOff (j + 1) := hexp_end
    have hrow_eq : rowQuads.length = ((d3RightList S c).flatMap (d3PairQuads S c a)).length := rfl
    have hqs_eq : qs.length = (d3PairQuads S c a b).length := rfl
    obtain ⟨z, hz_exec, hz_out, hz_ptr, -, hz_0, hz_1, hz_cr, hz_lr, hz_rb, hz_rn,
        hz_a, hz_im, hz_ar, hz_j, hz_rp, hz_scr, hz_hdr, hz_hold, hz_mem⟩ :=
      d3EmitGapsCode_exec hac hbc hs2_0 hs2_1 (hs2_a.trans (hs1_a.trans hya))
        (hs2_pos.trans hs1_pos) (hs2_m.trans hs1_m) hs2_k hs2_ptr hs2_er
        (hs2_out.trans (hs1_out.trans hyout)) hs2_eh (by dsimp only [exps] at hexp_end'; omega)
        (hfitOut.of_le (by omega)) (hfitM b hbR) hfit2
    have hfitJ : Fits w (j + 1) := hfitOut.of_le (by omega)
    have hstepJ : ExecWithin w (.op (.bin .add d3J d3J d3One)) z (z.set d3J (j + 1)) 1 := by
      have hev : BinOp.add.eval (z.regs d3J) (z.regs d3One) = j + 1 := by
        simp [BinOp.eval, hz_j, hs2_j, hz_1]
      simpa only [hev] using (ExecWithin.bin (w := w) (x := z)
        (f := .add) (d := d3J) (i := d3J) (j := d3One) (by rw [hev]; exact hfitJ))
    have hbody_exec : ExecWithin w
        (ram[ ⟪d3RowMinCode⟫; ⟪d3RowAdjCode⟫; ⟪d3EmitGapsCode⟫; d3J ← d3J + d3One ])
        y (z.set d3J (j + 1)) (8 + (9 + ((22 * (exps.length + qs.length) + 2) + 1))) :=
      hs1_exec.seq (hs2_exec.seq (hz_exec.seq hstepJ))
    refine ⟨z.set d3J (j + 1), _, hbody_exec, ?_, ?_⟩
    · refine ⟨j + 1, by omega, by wram_simp, by wram_simp [hz_rp, hs2_rp, hs1_rp],
        by wram_simp [hz_ptr]; exact hexp_end', by wram_simp [hz_ar, hs2_ar]; rfl,
        by wram_simp [hz_out, hstep_pref, List.length_append, qs]; omega,
        by wram_simp [hz_0], by wram_simp [hz_1], by wram_simp [hz_cr, hs2_cr, hs1_cr, hycr],
        by wram_simp [hz_lr, hs2_lr, hs1_lr, hylr], by wram_simp [hz_rb, hs2_rb, hs1_rb, hyrb],
        by wram_simp [hz_rn, hs2_rn, hs1_rn, hyrn], by wram_simp [hz_a],
        by wram_simp [hz_im, hs2_im, hs1_im], by wram_simp [hz_scr, hs2_scr, hs1_scr, hyscr],
        by wram_simp [hz_hdr, hs2_hdr, hs1_hdr, hyhdr], ?_, fun addr had => ?_⟩
      · rw [hstep_pref, encodeQuads_append]
        have hy_pref : Block.HoldsList outCur (encodeQuads (prefQuads j)) z.mem := by
          refine hyhold.frame fun addr _ ha2 => ?_
          rw [length_encodeQuads] at ha2
          rw [hz_mem addr (Or.inl ha2), hs2_mem, hs1_mem]
        exact hy_pref.append (by rw [length_encodeQuads]; exact hz_hold)
      · rw [hstep_pref, List.length_append] at had
        simp only [Data.set_mem]
        rw [hz_mem addr (by dsimp only [qs] at had; omega), hs2_mem, hs1_mem]
        exact hymem addr (by omega)
    · simp only [Φ, Data.set_regs_self, hyj, hstep_remE, hstep_remQ]
      omega
  · have hidx0 : adjIdx 0 = 0 := by simp [adjIdx]
    have hoff0 : adjOff 0 = 0 := by simp [adjOff, hidx0]
    have hpref0 : prefQuads 0 = [] := by simp [prefQuads]
    refine ⟨0, Nat.zero_le _, hjReg, by simp [hrpReg], by simp [hoff0, hptrReg],
      by simp [hidx0, harReg], by simp [hpref0, houtReg], h0, h1, rfl, rfl, hrb, hrn,
      haReg, himReg, rfl, rfl,
      by simpa [hpref0, encodeQuads_nil] using Block.holdsList_nil outCur x.mem, fun _ _ => rfl⟩

private theorem d3CharBlockCode_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20}
    {c : Fin σ} {blkBase outCur : ℕ}
    (h0 : x.regs d3Zero = 0) (h1 : x.regs d3One = 1)
    (hptrReg : x.regs d3Ptr = blkBase) (houtReg : x.regs regOut = outCur)
    (hblkHold : Block.HoldsList blkBase (d3CharBlock S c) x.mem)
    (hdisj : blkBase + (d3CharBlock S c).length ≤ outCur)
    (hfitOut : Fits w (outCur + 4 *
      ((d3LeftList S c).flatMap fun a => (d3RightList S c).flatMap (d3PairQuads S c a)).length))
    (hfitM : ∀ a ∈ d3LeftList S c, ∀ b ∈ d3RightList S c,
      Fits w (min (maxLeftExp S c a) (maxRightExp S c b) + 1))
    (hfit2 : Fits w 2) :
    let L := d3LeftList S c
    let R := d3RightList S c
    let cQuads := L.flatMap fun a => R.flatMap (d3PairQuads S c a)
    let cExps := (L.map fun a => (R.map fun b => (d3PairExps S c a b).length).sum).sum
    ∃ y, ExecWithin w d3CharBlockCode x y
        (13 * L.length + 24 * (L.length * R.length + cExps + cQuads.length) + 9) ∧
      y.regs regOut = outCur + 4 * cQuads.length ∧
      y.regs d3Ptr = blkBase + (d3CharBlock S c).length ∧
      y.regs d3Zero = 0 ∧ y.regs d3One = 1 ∧
      y.regs d3CRem = x.regs d3CRem ∧
      y.regs regScr = x.regs regScr ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads cQuads) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * cQuads.length ≤ addr → y.mem addr = x.mem addr) := by
  set L := d3LeftList S c
  set R := d3RightList S c
  set cQuads := L.flatMap fun a => R.flatMap (d3PairQuads S c a)
  set cExps := (L.map fun a => (R.map fun b => (d3PairExps S c a b).length).sum).sum
  have hblk_unfold : d3CharBlock S c =
      [L.length, R.length] ++ d3RightFlat S c ++ L.flatMap (d3LeftEntryFlat S c) := rfl
  rw [hblk_unfold] at hblkHold hdisj
  have hsp1 := Block.holdsList_append_iff.mp hblkHold
  have hsp2 := Block.holdsList_append_iff.mp hsp1.1
  have hmem0 : x.mem blkBase = L.length := by simpa using hsp2.1.get 0 (by simp)
  have hmem1 : x.mem (blkBase + 1) = R.length := by simpa using hsp2.1.get 1 (by simp)
  have hrHold : Block.HoldsList (blkBase + 2) (d3RightFlat S c) x.mem := by
    simpa using hsp2.2
  have hlFlatHold : Block.HoldsList (blkBase + 2 + 2 * R.length)
      (L.flatMap (d3LeftEntryFlat S c)) x.mem := by
    have := hsp1.2
    simp only [List.length_append, List.length_cons, List.length_nil, length_d3RightFlat] at this
    convert this using 1; simp only [R]; omega
  have hlen_blk : ([L.length, R.length] ++ d3RightFlat S c ++
      L.flatMap (d3LeftEntryFlat S c)).length =
      2 + 2 * R.length + (L.flatMap (d3LeftEntryFlat S c)).length := by
    simp [length_d3RightFlat, R]; omega
  let lOff (i : ℕ) : ℕ := ((L.take i).flatMap (d3LeftEntryFlat S c)).length
  let prefQ (i : ℕ) : List MawQuad :=
    (L.take i).flatMap fun a => R.flatMap (d3PairQuads S c a)
  let remE (i : ℕ) : ℕ :=
    ((L.drop i).map fun a => (R.map fun b => (d3PairExps S c a b).length).sum).sum
  let remQ (i : ℕ) : ℕ :=
    ((L.drop i).flatMap fun a => R.flatMap (d3PairQuads S c a)).length
  have htd_q : ∀ i ≤ L.length, (prefQ i).length + remQ i = cQuads.length := by
    intro i hi
    simp only [prefQ, remQ, cQuads]
    rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
  have hfit_pro : Fits w (blkBase + 2 + 2 * R.length) := hfitOut.of_le (by omega)
  apply WP.exists_execWithin
  unfold d3CharBlockCode
  wram_exec [h0, h1, hptrReg, houtReg, hmem0, hmem1]
  apply WP.name; intro s₀ hs₀
  let I (y : Data 20) : Prop :=
    ∃ i ≤ L.length,
      y.regs d3LRem = L.length - i ∧
      y.regs d3Ptr = blkBase + 2 + 2 * R.length + lOff i ∧
      y.regs regOut = outCur + 4 * (prefQ i).length ∧
      y.regs d3Zero = 0 ∧ y.regs d3One = 1 ∧
      y.regs d3CRem = x.regs d3CRem ∧
      y.regs d3RBase = blkBase + 2 ∧ y.regs d3RN = R.length ∧
      y.regs regScr = x.regs regScr ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (prefQ i)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (prefQ i).length ≤ addr → y.mem addr = x.mem addr)
  let Φ (y : Data 20) : ℕ :=
    13 * y.regs d3LRem +
    24 * (y.regs d3LRem * R.length + remE (L.length - y.regs d3LRem) +
      remQ (L.length - y.regs d3LRem))
  have hloop := ExecWithin.loop_potential (w := w) (x := s₀) (cond := .lt d3Zero d3LRem)
    (body := ram[ ⟪d3LeftPrepCode⟫; ⟪d3RowCode⟫; d3LRem ← d3LRem - d3One ]) I Φ ?_ ?_
  · obtain ⟨y, hy_exec, ⟨i, hiL, hylr, hyptr, hyout, hy0, hy1, hycr, -, -, hyscr, hyhdr,
      hyhold, hymem⟩, hnc⟩ := hloop
    have hi_eq : i = L.length := by simp only [Cond.holds_lt, hy0, hylr, not_lt] at hnc; omega
    have hoff_L : lOff L.length = (L.flatMap (d3LeftEntryFlat S c)).length := by
      simp only [lOff, List.take_length]
    have hpref_L : prefQ L.length = cQuads := by simp only [prefQ, List.take_length, cQuads]
    rw [hi_eq, hoff_L] at hyptr
    rw [hi_eq, hpref_L] at hyout hyhold hymem
    have hs0_lr : s₀.regs d3LRem = L.length := by rw [hs₀]; wram_simp
    have hΦ0 : Φ s₀ = 13 * L.length + 24 * (L.length * R.length + cExps + cQuads.length) := by
      simp [Φ, hs0_lr, remE, remQ, cExps, cQuads]
    rw [hΦ0] at hy_exec
    refine WP.of_execWithin hy_exec ?_
    have hcQ_eq : cQuads.length =
        (L.flatMap fun a => R.flatMap (d3PairQuads S c a)).length := rfl
    refine ⟨by omega, hyout, by rw [hblk_unfold, hlen_blk]; omega, hy0, hy1, hycr, hyscr, hyhdr,
      hyhold, hymem⟩
  · rintro y ⟨i, hiL, hylr, hyptr, hyout, hy0, hy1, hycr, hyrb, hyrn, hyscr, hyhdr,
      hyhold, hymem⟩ hcond
    have hilt : i < L.length := by simp only [Cond.holds_lt, hy0, hylr] at hcond; omega
    set a := L[i]'hilt
    have haL : a ∈ L := List.getElem_mem hilt
    set aQuads := R.flatMap (d3PairQuads S c a)
    set aExps := (R.map fun b => (d3PairExps S c a b).length).sum
    have hspL : L = L.take i ++ (a :: L.drop (i + 1)) := by
      have := List.take_append_drop i L
      rw [List.drop_eq_getElem_cons hilt] at this
      exact this.symm
    have hflL : L.flatMap (d3LeftEntryFlat S c) =
        (L.take i).flatMap (d3LeftEntryFlat S c) ++
        (d3LeftEntryFlat S c a ++ (L.drop (i + 1)).flatMap (d3LeftEntryFlat S c)) := by
      conv_lhs => rw [hspL]
      rw [List.flatMap_append, List.flatMap_cons]
    have hoff_succ : lOff (i + 1) = lOff i + 3 + (d3RowAdjFlat S c a).length := by
      simp only [lOff, List.take_succ_eq_append_getElem hilt, List.flatMap_append,
        List.flatMap_singleton, d3LeftEntryFlat, List.length_append, List.length_cons,
        List.length_nil]
      change lOff i + (3 + (d3RowAdjFlat S c a).length) = lOff i + 3 + (d3RowAdjFlat S c a).length
      omega
    have hoff_le : lOff (i + 1) ≤ (L.flatMap (d3LeftEntryFlat S c)).length := by
      rw [hoff_succ, hflL, List.length_append, List.length_append]
      change lOff i + 3 + (d3RowAdjFlat S c a).length ≤
        lOff i + ((d3LeftEntryFlat S c a).length + _)
      simp only [d3LeftEntryFlat, List.length_append, List.length_cons, List.length_nil]; omega
    have hstep_pref : prefQ (i + 1) = prefQ i ++ aQuads := by
      simp only [prefQ, List.take_succ_eq_append_getElem hilt, List.flatMap_append,
        List.flatMap_singleton, aQuads, a]
    have hpref_le : (prefQ i).length + aQuads.length ≤ cQuads.length := by
      have := htd_q (i + 1) (by omega)
      rw [hstep_pref, List.length_append] at this; omega
    have hstep_remE : remE i = aExps + remE (i + 1) := by
      simp only [remE, List.drop_eq_getElem_cons hilt, List.map_cons, List.sum_cons, aExps, a]
    have hstep_remQ : remQ i = aQuads.length + remQ (i + 1) := by
      simp only [remQ, List.drop_eq_getElem_cons hilt, List.flatMap_cons, List.length_append,
        aQuads, a]
    have hent_hold_x : Block.HoldsList (blkBase + 2 + 2 * R.length + lOff i)
        (d3LeftEntryFlat S c a) x.mem := by
      have h1 := hlFlatHold
      rw [hflL] at h1
      exact (Block.holdsList_append_iff.mp (Block.holdsList_append_iff.mp h1).2).1
    have hmem_a : y.mem (blkBase + 2 + 2 * R.length + lOff i) = a.val := by
      rw [hymem _ (Or.inl (by omega))]
      simpa [d3LeftEntryFlat] using hent_hold_x.get 0 (by simp [d3LeftEntryFlat])
    have hmem_im : y.mem (blkBase + 2 + 2 * R.length + lOff i + 1) = maxLeftExp S c a := by
      rw [hymem _ (Or.inl (by omega))]
      simpa [d3LeftEntryFlat, Nat.add_assoc] using hent_hold_x.get 1 (by simp [d3LeftEntryFlat])
    have hmem_ar : y.mem (blkBase + 2 + 2 * R.length + lOff i + 2) = (d3RowAdj S c a).length := by
      rw [hymem _ (Or.inl (by omega))]
      simpa [d3LeftEntryFlat, Nat.add_assoc] using hent_hold_x.get 2 (by simp [d3LeftEntryFlat])
    have hadj_hold_x : Block.HoldsList (blkBase + 2 + 2 * R.length + lOff i + 3)
        (d3RowAdjFlat S c a) x.mem := by
      have := (Block.holdsList_append_iff.mp hent_hold_x).2
      simpa [d3LeftEntryFlat, Nat.add_assoc] using this
    have hprep_exec : ∃ s, ExecWithin w d3LeftPrepCode y s 8 ∧
        s.mem = y.mem ∧
        s.regs d3Zero = 0 ∧ s.regs d3One = 1 ∧
        s.regs d3CRem = x.regs d3CRem ∧ s.regs d3LRem = L.length - i ∧
        s.regs d3RBase = blkBase + 2 ∧ s.regs d3RN = R.length ∧
        s.regs d3A = a.val ∧ s.regs d3IMax = maxLeftExp S c a ∧
        s.regs d3J = 0 ∧ s.regs d3RPtr = blkBase + 2 ∧
        s.regs d3Ptr = blkBase + 2 + 2 * R.length + lOff i + 3 ∧
        s.regs d3AdjRem = (d3RowAdj S c a).length ∧
        s.regs regOut = outCur + 4 * (prefQ i).length ∧
        s.regs regScr = x.regs regScr ∧ s.regs regOutHdr = x.regs regOutHdr := by
      apply WP.exists_execWithin
      unfold d3LeftPrepCode
      wram_exec [hy0, hy1, hylr, hyptr, hyout, hyrb, hyrn, hmem_a, hmem_im, hmem_ar]
      refine ⟨rfl, by wram_simp [hy0], by wram_simp [hy1], by wram_simp [hycr], by wram_simp [hylr],
        by wram_simp [hyrb], by wram_simp [hyrn], by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hyrb], by wram_simp [Nat.add_assoc], by wram_simp, by wram_simp [hyout],
        by wram_simp [hyscr], by wram_simp [hyhdr]⟩
    obtain ⟨s, hs_exec, hs_mem, hs0, hs1, hscr, hslr, hsrb, hsrn, hsa, hsim, hsj, hsrp,
      hsptr, hsar, hsout, hsscr, hshdr⟩ := hprep_exec
    have hRlen : R.length = (d3RightList S c).length := rfl
    have haQ_len : aQuads.length = ((d3RightList S c).flatMap (d3PairQuads S c a)).length := rfl
    have hcQ_len : cQuads.length =
        ((d3LeftList S c).flatMap fun a' =>
          (d3RightList S c).flatMap (d3PairQuads S c a')).length := rfl
    have hrHold_s : Block.HoldsList (blkBase + 2) (d3RightFlat S c) s.mem := by
      rw [hs_mem]
      exact hrHold.frame fun addr _ ha2 => hymem addr (Or.inl (by
        rw [length_d3RightFlat] at ha2; omega))
    have hadjHold_s : Block.HoldsList (blkBase + 2 + 2 * R.length + lOff i + 3)
        (d3RowAdjFlat S c a) s.mem := by
      rw [hs_mem]
      exact hadj_hold_x.frame fun addr _ ha2 => hymem addr (Or.inl (by omega))
    obtain ⟨z, hz_exec, hz_out, hz_ptr, -, hz_0, hz_1, hz_cr, hz_lr, hz_rb, hz_rn,
        hz_scr, hz_hdr, hz_hold, hz_mem⟩ :=
      d3RowCode_exec haL hs0 hs1 hsrb hsrn hsa hsim hsj hsrp hsptr hsar hsout hrHold_s hadjHold_s
        (by rw [length_d3RightFlat]; omega) (by omega)
        (hfitOut.of_le (by omega)) (hfitM a haL) hfit2
    have hfitSub : Fits w (L.length - (i + 1)) := hfitOut.of_le (by
      have hle_L : L.length ≤ (L.flatMap (d3LeftEntryFlat S c)).length := by
        have hgen : ∀ l : List (Fin σ), l.length ≤ (l.flatMap (d3LeftEntryFlat S c)).length := by
          intro l; induction l with
          | nil => simp
          | cons _ _ ih => simp [d3LeftEntryFlat]; omega
        exact hgen L
      omega)
    have hstepL : ExecWithin w (.op (.bin .sub d3LRem d3LRem d3One)) z
        (z.set d3LRem (L.length - (i + 1))) 1 := by
      have hev : BinOp.sub.eval (z.regs d3LRem) (z.regs d3One) = L.length - (i + 1) := by
        simp [BinOp.eval, hz_lr, hslr, hz_1]; omega
      simpa only [hev] using (ExecWithin.bin (w := w) (x := z)
        (f := .sub) (d := d3LRem) (i := d3LRem) (j := d3One) (by rw [hev]; exact hfitSub))
    have hbody_exec : ExecWithin w (ram[ ⟪d3LeftPrepCode⟫; ⟪d3RowCode⟫; d3LRem ← d3LRem - d3One ])
        y (z.set d3LRem (L.length - (i + 1)))
        (8 + ((24 * (R.length + aExps + aQuads.length) + 2) + 1)) :=
      hs_exec.seq (hz_exec.seq hstepL)
    refine ⟨z.set d3LRem (L.length - (i + 1)), _, hbody_exec, ?_, ?_⟩
    · refine ⟨i + 1, by omega, by wram_simp, by wram_simp [hz_ptr, hoff_succ]; omega,
        by wram_simp [hz_out, hstep_pref, List.length_append]; omega,
        by wram_simp [hz_0], by wram_simp [hz_1], by wram_simp [hz_cr, hscr], by wram_simp [hz_rb],
        by wram_simp [hz_rn]; rfl, by wram_simp [hz_scr, hsscr], by wram_simp [hz_hdr, hshdr],
        ?_, fun addr had => ?_⟩
      · rw [hstep_pref, encodeQuads_append]
        have hy_pref : Block.HoldsList outCur (encodeQuads (prefQ i)) z.mem := by
          refine hyhold.frame fun addr _ ha2 => ?_
          rw [length_encodeQuads] at ha2
          rw [hz_mem addr (Or.inl ha2), hs_mem]
        exact hy_pref.append (by rw [length_encodeQuads]; exact hz_hold)
      · rw [hstep_pref, List.length_append] at had
        simp only [Data.set_mem]
        rw [hz_mem addr (by omega), hs_mem]
        exact hymem addr (by omega)
    · have hsub1 : L.length - (L.length - i) = i := by omega
      have hsub2 : L.length - (L.length - (i + 1)) = i + 1 := by omega
      simp only [Φ, Data.set_regs_self, hylr, hsub1, hsub2, hstep_remE, hstep_remQ]
      have hmul : (L.length - i) * R.length = R.length + (L.length - (i + 1)) * R.length := by
        have : L.length - i = (L.length - (i + 1)) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]; omega
      omega
  · have hoff0 : lOff 0 = 0 := by simp [lOff]
    have hpref0 : prefQ 0 = [] := by simp [prefQ]
    refine ⟨0, Nat.zero_le _, by rw [hs₀]; wram_simp,
      by rw [hs₀]; wram_simp [hoff0]; omega,
      by rw [hs₀]; wram_simp [hpref0, houtReg]; simp,
      by rw [hs₀]; wram_simp [h0], by rw [hs₀]; wram_simp [h1],
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp [Nat.add_assoc],
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp,
      by rw [hs₀]; wram_simp
         simpa [hpref0, encodeQuads_nil] using Block.holdsList_nil outCur x.mem,
      fun _ _ => by rw [hs₀]; wram_simp⟩

private theorem d3Mode1Code_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20} {inBase outCur : ℕ}
    (hgt : rleSize S < (M3 S).card)
    (hin : x.regs regIn = inBase) (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (d3Payload S) x.mem)
    (hdisj : inBase + (d3Payload S).length ≤ outCur)
    (hfit : Fits w (outCur + 4 * (M3 S).card))
    (hfit2 : Fits w 2) :
    ∃ y, ExecWithin w d3Mode1Code x y (125 * (M3 S).card + 12) ∧
      y.regs regOut = outCur + 4 * (M3 S).card ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d3Quads S)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (M3 S).card ≤ addr → y.mem addr = x.mem addr) := by
  set act := d3ActiveChars S
  have hpay_eq : d3Payload S = [1, act.length] ++ act.flatMap (d3CharBlock S) := by
    unfold d3Payload; simp only [show ¬((M3 S).card ≤ rleSize S) by omega, ↓reduceIte]; rfl
  rw [hpay_eq] at hhold hdisj
  have hsp := Block.holdsList_append_iff.mp hhold
  have hmem1 : x.mem (inBase + 1) = act.length := by simpa using hsp.1.get 1 (by simp)
  have hblksHold : Block.HoldsList (inBase + 2) (act.flatMap (d3CharBlock S)) x.mem := by
    simpa using hsp.2
  have hlen_pay : ([1, act.length] ++ act.flatMap (d3CharBlock S)).length =
      2 + (act.flatMap (d3CharBlock S)).length := by simp; omega
  have hcard_q : (d3Quads S).length = (M3 S).card := (d3Quads_represents S).length_eq_card
  have hfitM_all : ∀ c ∈ act, ∀ a ∈ d3LeftList S c, ∀ b ∈ d3RightList S c,
      Fits w (min (maxLeftExp S c a) (maxRightExp S c b) + 1) := by
    intro c hc a ha b hb
    have hac := (mem_d3LeftList_iff.mp ha).2.1
    have hbc := (mem_d3RightList_iff.mp hb).2.1
    have hpart := d3PairExps_add_d3PairQuads (S := S) hac hbc
    have he_le : (d3PairExps S c a b).length ≤ rleSize S := by
      have h1 : (d3PairExps S c a b).length ≤
          ((d3RightList S c).map fun b' => (d3PairExps S c a b').length).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
      have h2 : ((d3RightList S c).map fun b' => (d3PairExps S c a b').length).sum ≤
          ((d3LeftList S c).map fun a' =>
            ((d3RightList S c).map fun b' => (d3PairExps S c a' b').length).sum).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have h3 : ((d3LeftList S c).map fun a' =>
            ((d3RightList S c).map fun b' => (d3PairExps S c a' b').length).sum).sum ≤
          ((d3ActiveChars S).map fun c' =>
            ((d3LeftList S c').map fun a' =>
              ((d3RightList S c').map fun b' => (d3PairExps S c' a' b').length).sum).sum).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact (h1.trans (h2.trans h3)).trans (sum_d3Exps_le S)
    have hq_le : (d3PairQuads S c a b).length ≤ (M3 S).card := by
      rw [← hcard_q, d3Quads_eq_flatMap]
      have h1 : (d3PairQuads S c a b).length ≤
          ((d3RightList S c).flatMap (d3PairQuads S c a)).length := by
        conv_rhs => rw [List.length_flatMap]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
      have h2 : ((d3RightList S c).flatMap (d3PairQuads S c a)).length ≤
          ((d3LeftList S c).flatMap fun a' =>
            (d3RightList S c).flatMap (d3PairQuads S c a')).length := by
        conv_rhs => rw [List.length_flatMap]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
      have h3 : ((d3LeftList S c).flatMap fun a' =>
            (d3RightList S c).flatMap (d3PairQuads S c a')).length ≤
          ((d3ActiveChars S).flatMap fun c' =>
            (d3LeftList S c').flatMap fun a' =>
              (d3RightList S c').flatMap (d3PairQuads S c' a')).length := by
        conv_rhs => rw [List.length_flatMap]
        exact List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
      exact h1.trans (h2.trans h3)
    exact hfit.of_le (by omega)
  let cOff (k : ℕ) : ℕ := ((act.take k).flatMap (d3CharBlock S)).length
  let cQuadsOf (c : Fin σ) : List MawQuad :=
    (d3LeftList S c).flatMap fun a => (d3RightList S c).flatMap (d3PairQuads S c a)
  let cExpsOf (c : Fin σ) : ℕ :=
    ((d3LeftList S c).map fun a =>
      ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum
  let prefQ (k : ℕ) : List MawQuad := (act.take k).flatMap cQuadsOf
  let remL (k : ℕ) : ℕ := ((act.drop k).map fun c => (d3LeftList S c).length).sum
  let remLR (k : ℕ) : ℕ :=
    ((act.drop k).map fun c => (d3LeftList S c).length * (d3RightList S c).length).sum
  let remE (k : ℕ) : ℕ := ((act.drop k).map cExpsOf).sum
  let remQ (k : ℕ) : ℕ := ((act.drop k).flatMap cQuadsOf).length
  have htd_q : ∀ k ≤ act.length, (prefQ k).length + remQ k = (M3 S).card := by
    intro k hk
    rw [← hcard_q, d3Quads_eq_flatMap]
    simp only [prefQ, remQ, cQuadsOf]
    rw [← List.length_append, ← List.flatMap_append, List.take_append_drop]
  apply WP.exists_execWithin
  unfold d3Mode1Code
  wram_exec [hin, hout, hmem1]
  apply WP.name; intro s₀ hs₀
  let I (y : Data 20) : Prop :=
    ∃ k ≤ act.length,
      y.regs d3CRem = act.length - k ∧
      y.regs d3Ptr = inBase + 2 + cOff k ∧
      y.regs regOut = outCur + 4 * (prefQ k).length ∧
      y.regs d3Zero = 0 ∧ y.regs d3One = 1 ∧
      y.regs regScr = x.regs regScr ∧ y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (prefQ k)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (prefQ k).length ≤ addr → y.mem addr = x.mem addr)
  let Φ (y : Data 20) : ℕ :=
    let k := act.length - y.regs d3CRem
    12 * y.regs d3CRem + 13 * remL k + 24 * (remLR k + remE k + remQ k)
  have hloop := ExecWithin.loop_potential (w := w) (x := s₀) (cond := .lt d3Zero d3CRem)
    (body := ram[ ⟪d3CharBlockCode⟫; d3CRem ← d3CRem - d3One ]) I Φ ?_ ?_
  · obtain ⟨y, hy_exec, ⟨k, hkA, hycr, -, hyout, hy0, -, hyscr, hyhdr, hyhold, hymem⟩, hnc⟩ := hloop
    have hk_eq : k = act.length := by simp only [Cond.holds_lt, hy0, hycr, not_lt] at hnc; omega
    have hpref_A : prefQ act.length = d3Quads S := by
      simp [prefQ, cQuadsOf, d3Quads_eq_flatMap, act]
    rw [hk_eq, hpref_A, hcard_q] at hyout hymem
    rw [hk_eq, hpref_A] at hyhold
    have hs0_cr : s₀.regs d3CRem = act.length := by rw [hs₀]; wram_simp
    have hΦ0 : Φ s₀ ≤ 125 * (M3 S).card := by
      have hact_le := length_d3ActiveChars_le S
      have hL_le := sum_d3Left_le S
      have hP_le := sum_d3Pairs_le S
      have hE_le := sum_d3Exps_le S
      have hQ_eq : remQ 0 = (M3 S).card := by
        have := htd_q 0 (Nat.zero_le _); simpa [prefQ] using this
      have hΦ_eq : Φ s₀ = 12 * act.length + 13 * remL 0 + 24 * (remLR 0 + remE 0 + remQ 0) := by
        simp [Φ, hs0_cr]
      rw [hΦ_eq, hQ_eq]
      change 12 * (d3ActiveChars S).length +
          13 * ((d3ActiveChars S).map fun c => (d3LeftList S c).length).sum +
          24 * (((d3ActiveChars S).map fun c =>
            (d3LeftList S c).length * (d3RightList S c).length).sum +
            ((d3ActiveChars S).map fun c =>
              ((d3LeftList S c).map fun a =>
                ((d3RightList S c).map fun b => (d3PairExps S c a b).length).sum).sum).sum +
            (M3 S).card) ≤ 125 * (M3 S).card
      omega
    refine WP.of_execWithin hy_exec ?_
    exact ⟨by omega, hyout, hyscr, hyhdr, hyhold, hymem⟩
  · rintro y ⟨k, hkA, hycr, hyptr, hyout, hy0, hy1, hyscr, hyhdr, hyhold, hymem⟩ hcond
    have hklt : k < act.length := by simp only [Cond.holds_lt, hy0, hycr] at hcond; omega
    set c := act[k]'hklt
    have hcA : c ∈ act := List.getElem_mem hklt
    have hspA : act = act.take k ++ (c :: act.drop (k + 1)) := by
      have := List.take_append_drop k act
      rw [List.drop_eq_getElem_cons hklt] at this
      exact this.symm
    have hflA : act.flatMap (d3CharBlock S) =
        (act.take k).flatMap (d3CharBlock S) ++
        (d3CharBlock S c ++ (act.drop (k + 1)).flatMap (d3CharBlock S)) := by
      conv_lhs => rw [hspA]
      rw [List.flatMap_append, List.flatMap_cons]
    have hoff_succ : cOff (k + 1) = cOff k + (d3CharBlock S c).length := by
      simp only [cOff, List.take_succ_eq_append_getElem hklt, List.flatMap_append,
        List.flatMap_singleton, List.length_append, c]
    have hoff_le : cOff (k + 1) ≤ (act.flatMap (d3CharBlock S)).length := by
      rw [hoff_succ, hflA, List.length_append, List.length_append]
      change cOff k + (d3CharBlock S c).length ≤ cOff k + ((d3CharBlock S c).length + _)
      omega
    have hstep_pref : prefQ (k + 1) = prefQ k ++ cQuadsOf c := by
      simp only [prefQ, List.take_succ_eq_append_getElem hklt, List.flatMap_append,
        List.flatMap_singleton, c]
    have hpref_le : (prefQ k).length + (cQuadsOf c).length ≤ (M3 S).card := by
      have := htd_q (k + 1) (by omega)
      rw [hstep_pref, List.length_append] at this; omega
    have hstep_remL : remL k = (d3LeftList S c).length + remL (k + 1) := by
      simp only [remL, List.drop_eq_getElem_cons hklt, List.map_cons, List.sum_cons, c]
    have hstep_remLR : remLR k =
        (d3LeftList S c).length * (d3RightList S c).length + remLR (k + 1) := by
      simp only [remLR, List.drop_eq_getElem_cons hklt, List.map_cons, List.sum_cons, c]
    have hstep_remE : remE k = cExpsOf c + remE (k + 1) := by
      simp only [remE, List.drop_eq_getElem_cons hklt, List.map_cons, List.sum_cons, c]
    have hstep_remQ : remQ k = (cQuadsOf c).length + remQ (k + 1) := by
      simp only [remQ, List.drop_eq_getElem_cons hklt, List.flatMap_cons, List.length_append, c]
    have hblk_hold_x : Block.HoldsList (inBase + 2 + cOff k) (d3CharBlock S c) x.mem := by
      have h1 := hblksHold
      rw [hflA] at h1
      exact (Block.holdsList_append_iff.mp (Block.holdsList_append_iff.mp h1).2).1
    have hblk_hold_y : Block.HoldsList (inBase + 2 + cOff k) (d3CharBlock S c) y.mem :=
      hblk_hold_x.frame fun addr _ ha2 => hymem addr (Or.inl (by omega))
    obtain ⟨z, hz_exec, hz_out, hz_ptr, hz_0, hz_1, hz_cr, hz_scr, hz_hdr, hz_hold, hz_mem⟩ :=
      d3CharBlockCode_exec hy0 hy1 hyptr hyout hblk_hold_y (by omega)
        (hfit.of_le (by dsimp only [cQuadsOf] at hpref_le; omega)) (hfitM_all c hcA) hfit2
    have hfitSub : Fits w (act.length - (k + 1)) := hfit.of_le (by
      have hact_le := length_d3ActiveChars_le S; dsimp only [act]; omega)
    have hstepC : ExecWithin w (.op (.bin .sub d3CRem d3CRem d3One)) z
        (z.set d3CRem (act.length - (k + 1))) 1 := by
      have hev : BinOp.sub.eval (z.regs d3CRem) (z.regs d3One) = act.length - (k + 1) := by
        simp [BinOp.eval, hz_cr, hycr, hz_1]; omega
      simpa only [hev] using (ExecWithin.bin (w := w) (x := z)
        (f := .sub) (d := d3CRem) (i := d3CRem) (j := d3One) (by rw [hev]; exact hfitSub))
    refine ⟨z.set d3CRem (act.length - (k + 1)), _, hz_exec.seq hstepC, ?_, ?_⟩
    · refine ⟨k + 1, by omega, by wram_simp, by wram_simp [hz_ptr, hoff_succ]; omega,
        by wram_simp [hz_out, hstep_pref, List.length_append, cQuadsOf]; omega,
        by wram_simp [hz_0], by wram_simp [hz_1], by wram_simp [hz_scr, hyscr],
        by wram_simp [hz_hdr, hyhdr], ?_, fun addr had => ?_⟩
      · rw [hstep_pref, encodeQuads_append]
        have hy_pref : Block.HoldsList outCur (encodeQuads (prefQ k)) z.mem := by
          refine hyhold.frame fun addr _ ha2 => ?_
          rw [length_encodeQuads] at ha2
          exact hz_mem addr (Or.inl ha2)
        exact hy_pref.append (by rw [length_encodeQuads]; exact hz_hold)
      · rw [hstep_pref, List.length_append] at had
        simp only [Data.set_mem]
        rw [hz_mem addr (by dsimp only [cQuadsOf] at had; omega)]
        exact hymem addr (by omega)
    · have hsub1 : act.length - (act.length - k) = k := by omega
      have hsub2 : act.length - (act.length - (k + 1)) = k + 1 := by omega
      simp only [Φ, Data.set_regs_self, hycr, hsub1, hsub2,
        hstep_remL, hstep_remLR, hstep_remE, hstep_remQ, cExpsOf, cQuadsOf]
      omega
  · have hoff0 : cOff 0 = 0 := by simp [cOff]
    have hpref0 : prefQ 0 = [] := by simp [prefQ]
    refine ⟨0, Nat.zero_le _, by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp [hoff0, Nat.add_assoc],
      by rw [hs₀]; wram_simp [hpref0, hout]; simp,
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp,
      by rw [hs₀]; wram_simp, by rw [hs₀]; wram_simp,
      by rw [hs₀]; wram_simp
         simpa [hpref0, encodeQuads_nil] using Block.holdsList_nil outCur x.mem,
      fun _ _ => by rw [hs₀]; wram_simp⟩

/-- Subroutine specification of `d3Code`: writes `encodeQuads (d3Quads S)` at `regOut` in
`≤ 125 * |ℳ₃(S)| + 20` Word-RAM instructions, preserving `regScr`, `regOutHdr`, and memory outside
`[outCur, outCur + 4 * |ℳ₃(S)|)`. -/
theorem d3Code_exec {σ w : ℕ} {S : List (Fin σ)} {x : Data 20} {inBase outCur : ℕ}
    (hin : x.regs regIn = inBase) (hout : x.regs regOut = outCur)
    (hhold : Block.HoldsList inBase (d3Payload S) x.mem)
    (hdisj : inBase + (d3Payload S).length ≤ outCur)
    (hfit : Fits w (outCur + 4 * (M3 S).card))
    (hfit4 : Fits w 4) :
    ∃ y, ExecWithin w d3Code x y (125 * (M3 S).card + 20) ∧
      y.regs regOut = outCur + 4 * (M3 S).card ∧
      y.regs regScr = x.regs regScr ∧
      y.regs regOutHdr = x.regs regOutHdr ∧
      Block.HoldsList outCur (encodeQuads (d3Quads S)) y.mem ∧
      (∀ addr, addr < outCur ∨ outCur + 4 * (M3 S).card ≤ addr → y.mem addr = x.mem addr) := by
  have hcard_q : (d3Quads S).length = (M3 S).card := (d3Quads_represents S).length_eq_card
  apply WP.exists_execWithin
  unfold d3Code
  by_cases hle : (M3 S).card ≤ rleSize S
  · have hpay : d3Payload S = 0 :: encodeExplicitPayload (d3Quads S) := by
      unfold d3Payload; simp only [hle, ↓reduceIte]
    rw [hpay] at hhold hdisj
    have hmem0 : x.mem inBase = 0 := (Block.holdsList_cons_iff.mp hhold).1
    have hexp_hold : Block.HoldsList (inBase + 1) (encodeExplicitPayload (d3Quads S)) x.mem :=
      (Block.holdsList_cons_iff.mp hhold).2
    have hlen_p : (0 :: encodeExplicitPayload (d3Quads S)).length = 2 + 4 * (M3 S).card := by
      rw [List.length_cons, length_encodeExplicitPayload, hcard_q]; omega
    wram_exec [hin, hout, hmem0]
    apply WP.name; intro s hs
    have hs_in : s.regs regIn = inBase + 1 := by rw [hs]; wram_simp
    have hs_out : s.regs regOut = outCur := by rw [hs]; wram_simp [hout]
    have hs_mem : s.mem = x.mem := by rw [hs]; wram_simp
    obtain ⟨y, hy_exec, hy_out, hy_scr, hy_hdr, hy_hold, hy_mem⟩ :=
      emitExplicitCode_exec hs_in hs_out (by rw [hs_mem]; exact hexp_hold)
        (by rw [hcard_q]; omega) (by rw [hcard_q]; exact hfit) hfit4
    refine WP.of_execWithin hy_exec ?_
    rw [hcard_q] at hy_out hy_mem
    exact ⟨by omega, hy_out, hy_scr.trans (by rw [hs]; wram_simp),
      hy_hdr.trans (by rw [hs]; wram_simp), hy_hold,
      fun addr had => (hy_mem addr had).trans (by rw [hs_mem])⟩
  · have hgt : rleSize S < (M3 S).card := by omega
    have hpay : d3Payload S =
        [1, (d3ActiveChars S).length] ++ (d3ActiveChars S).flatMap (d3CharBlock S) := by
      unfold d3Payload; simp only [hle, ↓reduceIte]
    have hmem0 : x.mem inBase = 1 := by
      rw [hpay] at hhold; simpa using hhold.get 0 (by simp)
    wram_exec [hin, hout, hmem0]
    apply WP.name; intro s hs
    have hs_in : s.regs regIn = inBase := by rw [hs]; wram_simp [hin]
    have hs_out : s.regs regOut = outCur := by rw [hs]; wram_simp [hout]
    have hs_mem : s.mem = x.mem := by rw [hs]; wram_simp
    obtain ⟨y, hy_exec, hy_out, hy_scr, hy_hdr, hy_hold, hy_mem⟩ :=
      d3Mode1Code_exec hgt hs_in hs_out (by rw [hs_mem]; exact hhold) hdisj hfit
        (hfit4.of_le (by omega))
    refine WP.of_execWithin hy_exec ?_
    exact ⟨by omega, hy_out, hy_scr.trans (by rw [hs]; wram_simp),
      hy_hdr.trans (by rw [hs]; wram_simp), hy_hold,
      fun addr had => (hy_mem addr had).trans (by rw [hs_mem])⟩

/-- **Lemma 16** (`M3_expression`, `main.tex:754-849`): `d3Payload S` occupies `≤ 10 * m + 2` words
(`O(m)` space) and `d3Program` outputs `encodeQuads (d3Quads S)` representing `M3 S` in
`O(|M3 S|)` Word-RAM instructions (at most `125 * (M3 S).card + 33` instructions). -/
theorem M3_expression {σ w : ℕ} (S : List (Fin σ))
    (hfit : Fits w (2 + (d3Payload S).length + 1 + 4 * (M3 S).card))
    (hfit4 : Fits w 4) :
    (d3Payload S).length ≤ 10 * rleSize S + 2 ∧
    RepresentsMawSet S (M3 S) (d3Quads S) ∧
    ∃ n, ExecutesList w d3Program (.init (0 :: d3Payload S)) (encodeQuads (d3Quads S)) n ∧
      n ≤ 125 * (M3 S).card + 33 := by
  refine ⟨length_d3Payload_le S, d3Quads_represents S, ?_⟩
  have hlen_out : (encodeQuads (d3Quads S)).length = 4 * (M3 S).card := by
    rw [length_encodeQuads, (d3Quads_represents S).length_eq_card]
  have hrun := standaloneProgram_executesList (body := d3Code) (scrWords := 0)
    (payload := d3Payload S) (outWords := encodeQuads (d3Quads S))
    (T := 125 * (M3 S).card + 20)
    (by rw [hlen_out]; simpa using hfit) (hfit4.of_le (by omega))
    (fun x hin hscr hhdr hout hpay => by
      obtain ⟨y, hy_exec, hy_out, -, hy_hdr, hy_hold, -⟩ :=
        d3Code_exec (S := S) hin hout hpay (by omega)
          (by simpa using hfit.of_le (by omega)) hfit4
      exact ⟨y, hy_exec, by rw [hlen_out]; simpa using hy_out, hy_hdr.trans hhdr,
        by simpa using hy_hold⟩)
  obtain ⟨n, hexec, hle⟩ := hrun
  exact ⟨n, hexec, by omega⟩

end Papers.arxiv_2202_13591
