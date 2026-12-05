module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.RAMInput
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Data.Nat.Log

/-!
# Additive-Fragment Static Binary Segment Tree on `Cslib.WordRAM`

This module implements and verifies static binary segment tree construction and point updates in
the additive fragment of `Cslib.WordRAM` (`Code .standard 18`, using only constants, register
copies, addition, truncated subtraction, indirect loads/stores, comparisons, conditionals, and
loops — zero multiplication, division, or shifts). Because every subroutine satisfies
`codeIsAdditive`, any larger simulator built from these subroutines compiles directly to
Cook–Reckhow logarithmic-cost `Cslib.RAM` via `Cslib.WordRAM.ToRAM.haltsWithResultInTime_prepared`.

## Main definitions

* `codeIsAdditive`: structural predicate ensuring a `Cslib.WordRAM.Code .standard r` compiles to
  an additive `Cslib.WordRAM.Program.IsAdditive`.
* `subtreeSum`, `SegTreeRep`, `Pow2Rep`, `nextGeSpec`: semantic specifications of static binary
  segment trees of height `h` (`M = 2 ^ h` leaves) and successor queries.
* `buildPow2Code`, `insertLeafCode`, `deleteLeafCode`: `O(log n)` additive word-RAM subroutines.

## Main results

* `codeIsAdditive_program`: assembling an additive structured program yields `Program.IsAdditive`.
* `execWithin_buildPow2`, `execWithin_insertLeaf`, `execWithin_deleteLeaf`: full functional
  correctness, memory framing, register preservation, and `O(h + 1)` instruction bounds.
-/

public section

namespace Papers.arxiv_2208_14729

open Cslib.WordRAM

/-! ## Additive Fragment Predicate for Structured Programs -/

/-- A structured standard-basis word-RAM program belongs to the additive fragment if every ALU
operation it executes is addition or truncated subtraction (no multiplication, division, shifts,
bitwise operations, or `width%`). -/
@[expose] def codeIsAdditive {r : ℕ} : Code .standard r → Prop
  | .op (.alu (.bin f) _ _) => f = .add ∨ f = .sub
  | .op (.alu .width _ _) => False
  | .op (.const _ _) => True
  | .op (.copy _ _) => True
  | .op (.load _ _) => True
  | .op (.store _ _) => True
  | .seq c₁ c₂ => codeIsAdditive c₁ ∧ codeIsAdditive c₂
  | .branch _ pos neg => codeIsAdditive pos ∧ codeIsAdditive neg
  | .loop _ body => codeIsAdditive body
  | .rand _ _ => True

/-- `Op.const` is additive. -/
theorem codeIsAdditive_const {r : ℕ} (d : Fin r) (k : ℕ) :
    codeIsAdditive (.op (.const d k)) := trivial

/-- `Op.copy` is additive. -/
theorem codeIsAdditive_copy {r : ℕ} (d s : Fin r) :
    codeIsAdditive (.op (.copy d s)) := trivial

/-- `Op.load` is additive. -/
theorem codeIsAdditive_load {r : ℕ} (d a : Fin r) :
    codeIsAdditive (.op (.load d a)) := trivial

/-- `Op.store` is additive. -/
theorem codeIsAdditive_store {r : ℕ} (a s : Fin r) :
    codeIsAdditive (.op (.store a s)) := trivial

/-- `Op.bin .add` is additive. -/
theorem codeIsAdditive_add {r : ℕ} (d i j : Fin r) :
    codeIsAdditive (.op (.bin .add d i j)) := Or.inl rfl

/-- `Op.bin .sub` is additive. -/
theorem codeIsAdditive_sub {r : ℕ} (d i j : Fin r) :
    codeIsAdditive (.op (.bin .sub d i j)) := Or.inr rfl

/-- Sequential composition preserves `codeIsAdditive`. -/
theorem codeIsAdditive_seq {r : ℕ} {c₁ c₂ : Code .standard r}
    (h₁ : codeIsAdditive c₁) (h₂ : codeIsAdditive c₂) :
    codeIsAdditive (.seq c₁ c₂) := ⟨h₁, h₂⟩

/-- Branching preserves `codeIsAdditive`. -/
theorem codeIsAdditive_branch {r : ℕ} {c : Cond r} {p n : Code .standard r}
    (hp : codeIsAdditive p) (hn : codeIsAdditive n) :
    codeIsAdditive (.branch c p n) := ⟨hp, hn⟩

/-- Looping preserves `codeIsAdditive`. -/
theorem codeIsAdditive_loop {r : ℕ} {c : Cond r} {b : Code .standard r}
    (hb : codeIsAdditive b) :
    codeIsAdditive (.loop c b) := hb

/-- Renaming registers preserves `codeIsAdditive`. -/
theorem codeIsAdditive_rename {r r' : ℕ} {c : Code .standard r}
    (hc : codeIsAdditive c) (f : Fin r → Fin r') : codeIsAdditive (c.rename f) := by
  induction c with
  | op o =>
    cases o with
    | const _ _ => trivial
    | copy _ _ => trivial
    | load _ _ => trivial
    | store _ _ => trivial
    | alu g _ _ =>
      cases g with
      | bin b => exact hc
      | width => exact hc
  | seq _ _ ih₁ ih₂ => exact ⟨ih₁ hc.1, ih₂ hc.2⟩
  | branch _ _ _ ihp ihn => exact ⟨ihp hc.1, ihn hc.2⟩
  | loop _ _ ih => exact ih hc
  | rand _ _ => trivial

/-- Every instruction emitted by `Code.assemble` on an additive structured program is additive. -/
theorem codeIsAdditive_assemble {r : ℕ} {c : Code .standard r} (hc : codeIsAdditive c) (pc : ℕ) :
    ∀ i ∈ c.assemble pc, i.IsAdditive := by
  induction c generalizing pc with
  | op o =>
    intro i hi
    simp only [Code.assemble, List.mem_singleton] at hi
    subst hi
    cases o with
    | const _ _ => trivial
    | copy _ _ => trivial
    | load _ _ => trivial
    | store _ _ => trivial
    | alu g _ _ =>
      cases g with
      | bin b => exact hc
      | width => exact hc
  | seq c₁ c₂ ih₁ ih₂ =>
    intro i hi
    simp only [Code.assemble, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ih₁ hc.1 pc i hi
    · exact ih₂ hc.2 (pc + c₁.size) i hi
  | branch cond pos neg ihp ihn =>
    intro i hi
    simp only [Code.assemble, List.cons_append, List.mem_cons, List.mem_append] at hi
    rcases hi with rfl | hi | rfl | hi
    · trivial
    · exact ihn hc.2 (pc + 1) i hi
    · trivial
    · exact ihp hc.1 (pc + neg.size + 2) i hi
  | loop cond body ih =>
    intro i hi
    simp only [Code.assemble, List.cons_append, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | hi | rfl
    · trivial
    · trivial
    · exact ih hc (pc + 2) i hi
    · trivial
  | rand _ _ =>
    intro i hi
    simp only [Code.assemble, List.mem_singleton] at hi
    subst hi
    trivial

/-- An additive structured program compiles to a `Program.IsAdditive` flat program. -/
theorem codeIsAdditive_program {r : ℕ} {c : Code .standard r} (hc : codeIsAdditive c)
    (out : Fin r) : (c.program out).IsAdditive := by
  intro i hi
  simp only [Code.program, List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact codeIsAdditive_assemble hc 0 i hi
  · trivial

/-! ## Pure Semantics of Static Binary Segment Trees -/

/-- Target height `h` of the smallest power-of-two leaf capacity `2 ^ h ≥ max 1 n`. -/
def segHeight (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1

/-- `n ≤ 2 ^ segHeight n`. -/
theorem le_two_pow_segHeight (n : ℕ) : n ≤ 2 ^ segHeight n := by
  unfold segHeight
  split_ifs with h
  · simp; omega
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
    omega

/-- `2 ^ segHeight n ≤ 2 * n + 1`. -/
theorem two_pow_segHeight_le (n : ℕ) : 2 ^ segHeight n ≤ 2 * n + 1 := by
  unfold segHeight
  split_ifs with h
  · simp
  · have hpos : n - 1 ≠ 0 := by omega
    have hle := Nat.pow_log_le_self 2 hpos
    rw [pow_succ']
    omega

/-- `segHeight n ≤ Nat.log 2 (n + 1) + 1`. -/
theorem segHeight_le_log (n : ℕ) : segHeight n ≤ Nat.log 2 (n + 1) + 1 := by
  unfold segHeight
  split_ifs with h
  · omega
  · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

/-- `h < 2 ^ h` for all `h : ℕ`. -/
theorem lt_two_pow_self (h : ℕ) : h < 2 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ']
    omega

/-- Subtree count of active indices in `[l, l + 2 ^ d)` for a boolean array `act : ℕ → Bool`. -/
def subtreeSum (act : ℕ → Bool) (l : ℕ) : ℕ → ℕ
  | 0 => if act l then 1 else 0
  | d + 1 => subtreeSum act l d + subtreeSum act (l + 2 ^ d) d

/-- `subtreeSum` at depth `0`. -/
theorem subtreeSum_zero (act : ℕ → Bool) (l : ℕ) :
    subtreeSum act l 0 = if act l then 1 else 0 := by rfl

/-- `subtreeSum` at depth `d + 1`. -/
theorem subtreeSum_succ (act : ℕ → Bool) (l d : ℕ) :
    subtreeSum act l (d + 1) = subtreeSum act l d + subtreeSum act (l + 2 ^ d) d := by rfl

/-- `subtreeSum` of the all-false array is `0`. -/
theorem subtreeSum_false (l d : ℕ) : subtreeSum (fun _ => false) l d = 0 := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih => simp [subtreeSum, ih]

/-- `subtreeSum act l d ≤ 2 ^ d`. -/
theorem subtreeSum_le_two_pow (act : ℕ → Bool) (l d : ℕ) : subtreeSum act l d ≤ 2 ^ d := by
  induction d generalizing l with
  | zero => simp only [subtreeSum, pow_zero]; split_ifs <;> omega
  | succ d ih =>
    rw [subtreeSum_succ, pow_succ']
    have h1 := ih l
    have h2 := ih (l + 2 ^ d)
    omega

/-- `subtreeSum act l d = 0` iff every index in `[l, l + 2 ^ d)` is inactive. -/
theorem subtreeSum_eq_zero_iff (act : ℕ → Bool) (l d : ℕ) :
    subtreeSum act l d = 0 ↔ ∀ i, l ≤ i → i < l + 2 ^ d → act i = false := by
  induction d generalizing l with
  | zero =>
    simp only [subtreeSum, pow_zero]
    constructor
    · intro h i h1 h2
      have hi : i = l := by omega
      subst hi
      cases hb : act i
      · rfl
      · simp [hb] at h
    · intro h
      have := h l le_rfl (by omega)
      simp [this]
  | succ d ih =>
    rw [subtreeSum_succ, Nat.add_eq_zero_iff, ih l, ih (l + 2 ^ d)]
    constructor
    · rintro ⟨h1, h2⟩ i hi1 hi2
      by_cases hlt : i < l + 2 ^ d
      · exact h1 i hi1 hlt
      · exact h2 i (by omega) (by rw [pow_succ'] at hi2; omega)
    · intro h
      exact ⟨fun i hi1 hi2 => h i hi1 (by rw [pow_succ']; omega),
        fun i hi1 hi2 => h i (by omega) (by rw [pow_succ']; omega)⟩

/-- `0 < subtreeSum act l d` iff some index in `[l, l + 2 ^ d)` is active. -/
theorem subtreeSum_pos_iff (act : ℕ → Bool) (l d : ℕ) :
    0 < subtreeSum act l d ↔ ∃ i, l ≤ i ∧ i < l + 2 ^ d ∧ act i = true := by
  constructor
  · intro hpos
    by_contra hne
    have hall : ∀ i, l ≤ i → i < l + 2 ^ d → act i = false := by
      intro i h1 h2
      cases hb : act i with
      | false => rfl
      | true => exact False.elim (hne ⟨i, h1, h2, hb⟩)
    have h0 := (subtreeSum_eq_zero_iff act l d).mpr hall
    omega
  · rintro ⟨i, h1, h2, hb⟩
    by_contra h0
    have hz : subtreeSum act l d = 0 := by omega
    have hf := (subtreeSum_eq_zero_iff act l d).mp hz i h1 h2
    rw [hf] at hb
    cases hb

/-- Updating `act` outside `[l, l + 2 ^ d)` preserves `subtreeSum act l d`. -/
theorem subtreeSum_update_of_not_mem (act : ℕ → Bool) (l d pos : ℕ) (b : Bool)
    (h : pos < l ∨ l + 2 ^ d ≤ pos) :
    subtreeSum (Function.update act pos b) l d = subtreeSum act l d := by
  induction d generalizing l with
  | zero =>
    have hne : l ≠ pos := by simp only [pow_zero] at h; omega
    simp [subtreeSum, Function.update_of_ne hne]
  | succ d ih =>
    rw [subtreeSum_succ, subtreeSum_succ]
    rw [pow_succ'] at h
    rw [ih l (by omega), ih (l + 2 ^ d) (by omega)]

/-- Activating an inactive index inside `[l, l + 2 ^ d)` increases `subtreeSum` by `1`. -/
theorem subtreeSum_update_true (act : ℕ → Bool) (l d pos : ℕ)
    (h1 : l ≤ pos) (h2 : pos < l + 2 ^ d) (hf : act pos = false) :
    subtreeSum (Function.update act pos true) l d = subtreeSum act l d + 1 := by
  induction d generalizing l with
  | zero =>
    have hEq : l = pos := by simp only [pow_zero] at h2; omega
    subst hEq
    simp [subtreeSum, hf]
  | succ d ih =>
    rw [subtreeSum_succ, subtreeSum_succ]
    by_cases hlt : pos < l + 2 ^ d
    · rw [ih l h1 hlt, subtreeSum_update_of_not_mem _ (l + 2 ^ d) d pos true (Or.inl hlt)]
      omega
    · rw [subtreeSum_update_of_not_mem _ l d pos true (Or.inr (by omega)),
        ih (l + 2 ^ d) (by omega) (by rw [pow_succ'] at h2; omega)]
      omega

/-- Deactivating an active index inside `[l, l + 2 ^ d)` decreases `subtreeSum` by `1`. -/
theorem subtreeSum_update_false (act : ℕ → Bool) (l d pos : ℕ)
    (h1 : l ≤ pos) (h2 : pos < l + 2 ^ d) (ht : act pos = true) :
    subtreeSum (Function.update act pos false) l d + 1 = subtreeSum act l d := by
  induction d generalizing l with
  | zero =>
    have hEq : l = pos := by simp only [pow_zero] at h2; omega
    subst hEq
    simp [subtreeSum, ht]
  | succ d ih =>
    rw [subtreeSum_succ, subtreeSum_succ]
    by_cases hlt : pos < l + 2 ^ d
    · have := ih l h1 hlt
      rw [subtreeSum_update_of_not_mem _ (l + 2 ^ d) d pos false (Or.inl hlt)]
      omega
    · have := ih (l + 2 ^ d) (by omega) (by rw [pow_succ'] at h2; omega)
      rw [subtreeSum_update_of_not_mem _ l d pos false (Or.inr (by omega))]
      omega

/-- Memory representation of the powers-of-two table `pow2[0..h]` at `powBase`. -/
def Pow2Rep (mem : ℕ → ℕ) (powBase h : ℕ) : Prop :=
  ∀ d ≤ h, mem (powBase + d) = 2 ^ d

/-- Lookup lemma for `Pow2Rep`. -/
theorem Pow2Rep.apply {mem : ℕ → ℕ} {powBase h d : ℕ}
    (hrep : Pow2Rep mem powBase h) (hd : d ≤ h) :
    mem (powBase + d) = 2 ^ d :=
  hrep d hd

/-- Memory representation of a static binary segment tree of height `h` at `base` storing
`subtreeSum` counts for `act`. Nodes occupy addresses `base + 1 .. base + 2 * 2 ^ h - 1`. -/
def SegTreeRep (mem : ℕ → ℕ) (base h : ℕ) (act : ℕ → Bool) : Prop :=
  ∀ d ≤ h, ∀ u, 2 ^ (h - d) ≤ u → u < 2 ^ (h - d + 1) →
    mem (base + u) = subtreeSum act ((u - 2 ^ (h - d)) * 2 ^ d) d

/-- Lookup lemma for `SegTreeRep`. -/
theorem SegTreeRep.apply {mem : ℕ → ℕ} {base h d u : ℕ} {act : ℕ → Bool}
    (hrep : SegTreeRep mem base h act) (hd : d ≤ h)
    (hu1 : 2 ^ (h - d) ≤ u) (hu2 : u < 2 ^ (h - d + 1)) :
    mem (base + u) = subtreeSum act ((u - 2 ^ (h - d)) * 2 ^ d) d :=
  hrep d hd u hu1 hu2

/-- All-zero memory in `[base + 1, base + 2 * 2 ^ h)` represents the empty segment tree. -/
theorem segTreeRep_of_zero {mem : ℕ → ℕ} {base h : ℕ}
    (hz : ∀ u, 1 ≤ u → u < 2 * 2 ^ h → mem (base + u) = 0) :
    SegTreeRep mem base h (fun _ => false) := by
  intro d hd u hu1 hu2
  rw [subtreeSum_false]
  have h1 : 1 ≤ u := le_trans Nat.one_le_two_pow hu1
  have h2 : u < 2 * 2 ^ h := by
    have hpow : 2 ^ (h - d + 1) ≤ 2 ^ (h + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at hpow
    omega
  exact hz u h1 h2

/-- Framing for `SegTreeRep`: modifying memory outside `[base + 1, base + 2 * 2 ^ h)` preserves
`SegTreeRep`. -/
theorem SegTreeRep.of_eqOn {mem₁ mem₂ : ℕ → ℕ} {base h : ℕ} {act : ℕ → Bool}
    (hrep : SegTreeRep mem₁ base h act)
    (heq : ∀ u, 1 ≤ u → u < 2 * 2 ^ h → mem₂ (base + u) = mem₁ (base + u)) :
    SegTreeRep mem₂ base h act := by
  intro d hd u hu1 hu2
  have h1 : 1 ≤ u := le_trans Nat.one_le_two_pow hu1
  have h2 : u < 2 * 2 ^ h := by
    have hpow : 2 ^ (h - d + 1) ≤ 2 ^ (h + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ'] at hpow
    omega
  rw [heq u h1 h2]
  exact hrep d hd u hu1 hu2

/-- Framing for `Pow2Rep`: modifying memory outside `[powBase, powBase + h]` preserves `Pow2Rep`. -/
theorem Pow2Rep.of_eqOn {mem₁ mem₂ : ℕ → ℕ} {powBase h : ℕ}
    (hrep : Pow2Rep mem₁ powBase h)
    (heq : ∀ d ≤ h, mem₂ (powBase + d) = mem₁ (powBase + d)) :
    Pow2Rep mem₂ powBase h :=
  fun d hd => (heq d hd).trans (hrep d hd)

/-- Specification of successor query `nextGe`: smallest `i ∈ [pos, M)` with `act i = true`, or
`M` if no such index exists. -/
noncomputable def nextGeSpec (act : ℕ → Bool) (M pos : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, pos ≤ i ∧ i < M ∧ act i = true then Nat.find h else M

/-- Characterization when `nextGeSpec` finds an active index `r < M`. -/
theorem nextGeSpec_eq_of_found {act : ℕ → Bool} {M pos r : ℕ}
    (hr1 : pos ≤ r) (hr2 : r < M) (hact : act r = true)
    (hmin : ∀ i, pos ≤ i → i < r → act i = false) :
    nextGeSpec act M pos = r := by
  unfold nextGeSpec
  split_ifs with hex
  · apply le_antisymm
    · exact Nat.find_min' hex ⟨hr1, hr2, hact⟩
    · by_contra hlt
      have hlt' : Nat.find hex < r := by omega
      obtain ⟨h1, _, h3⟩ := Nat.find_spec hex
      have hf := hmin (Nat.find hex) h1 hlt'
      rw [hf] at h3
      cases h3
  · exact False.elim (hex ⟨r, hr1, hr2, hact⟩)

/-- Characterization when no active index `≥ pos` exists below `M`. -/
theorem nextGeSpec_eq_M_of_none {act : ℕ → Bool} {M pos : ℕ}
    (hnone : ∀ i, pos ≤ i → i < M → act i = false) :
    nextGeSpec act M pos = M := by
  unfold nextGeSpec
  split_ifs with hex
  · obtain ⟨i, h1, h2, h3⟩ := hex
    have hf := hnone i h1 h2
    rw [hf] at h3
    cases h3
  · rfl

/-- Case split characterizing `nextGeSpec act M pos` as either `M` (no active index in `[pos, M)`)
or the least active index in `[pos, M)`. -/
theorem nextGeSpec_cases (act : ℕ → Bool) (M pos : ℕ) :
    (nextGeSpec act M pos = M ∧ ∀ i, pos ≤ i → i < M → act i = false) ∨
    (pos ≤ nextGeSpec act M pos ∧ nextGeSpec act M pos < M ∧ act (nextGeSpec act M pos) = true ∧
      ∀ i, pos ≤ i → i < nextGeSpec act M pos → act i = false) := by
  unfold nextGeSpec
  split_ifs with hex
  · right
    obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
    refine ⟨h1, h2, h3, fun i hi1 hi2 => ?_⟩
    cases hb : act i with
    | false => rfl
    | true =>
      have hle := Nat.find_min' hex ⟨hi1, by omega, hb⟩
      omega
  · left
    refine ⟨rfl, fun i hi1 hi2 => ?_⟩
    cases hb : act i with
    | false => rfl
    | true => exact False.elim (hex ⟨i, hi1, hi2, hb⟩)

/-! ## Register Layout (`Fin 18`) -/

/-- Constant `0` register. -/
abbrev rZero : Fin 18 := 0
/-- Constant `1` register. -/
abbrev rOne : Fin 18 := 1
/-- Input length `n`. -/
abbrev rN : Fin 18 := 2
/-- Segment tree height `h`. -/
abbrev rH : Fin 18 := 3
/-- Leaf capacity `M = 2 ^ h`. -/
abbrev rM : Fin 18 := 4
/-- Base address of `pow2[0..h]` table. -/
abbrev rPowBase : Fin 18 := 5
/-- Base address of current segment tree. -/
abbrev rBase : Fin 18 := 6
/-- Leaf position `pos`. -/
abbrev rPos : Fin 18 := 7
/-- Output register for `nextGe`. -/
abbrev rAns : Fin 18 := 8
/-- Current heap node index `u`. -/
abbrev rU : Fin 18 := 9
/-- Current interval left endpoint `l`. -/
abbrev rL : Fin 18 := 10
/-- Current depth `d`. -/
abbrev rD : Fin 18 := 11
/-- Scratch register 1. -/
abbrev rTmp1 : Fin 18 := 12
/-- Scratch register 2. -/
abbrev rTmp2 : Fin 18 := 13
/-- Phase-1 candidate right-sibling node `candU` (`0` if none). -/
abbrev rCandU : Fin 18 := 14
/-- Phase-1 candidate left endpoint `candL`. -/
abbrev rCandL : Fin 18 := 15
/-- Phase-1 candidate depth `candD`. -/
abbrev rCandD : Fin 18 := 16
/-- Scratch register 3. -/
abbrev rTmp3 : Fin 18 := 17

/-! ## Subroutine 1: `buildPow2Code` -/

/-- Compute `h = segHeight n`, `M = 2 ^ h`, and fill `mem (powBase + d) = 2 ^ d` for `0 ≤ d ≤ h`.
Precondition: `rN = n`, `rPowBase = powBase`. -/
def buildPow2Code : Code .standard 18 := ram[
  rZero ← #0;
  rOne ← #1;
  rH ← #0;
  rM ← #1;
  *rPowBase ← rOne;
  while rM < rN do [
    rM ← rM + rM;
    rH ← rH + rOne;
    rTmp1 ← rPowBase + rH;
    *rTmp1 ← rM
  ]
]

/-- `buildPow2Code` is additive. -/
theorem buildPow2Code_isAdditive : codeIsAdditive buildPow2Code := by
  simp [buildPow2Code, codeIsAdditive, Op.bin]

/-- Correctness and `O(log n)` time bound for `buildPow2Code`. -/
theorem execWithin_buildPow2 {w n powBase : ℕ} {x : Data 18}
    (hw : 1 ≤ w)
    (hfitM : Fits w (2 ^ segHeight n))
    (hfitAddr : Fits w (powBase + segHeight n))
    (hrN : x.regs rN = n)
    (hrPB : x.regs rPowBase = powBase) :
    ∃ y, ExecWithin w buildPow2Code x y (6 * segHeight n + 7) ∧
      y.regs rZero = 0 ∧ y.regs rOne = 1 ∧ y.regs rN = n ∧ y.regs rPowBase = powBase ∧
      y.regs rH = segHeight n ∧ y.regs rM = 2 ^ segHeight n ∧
      Pow2Rep y.mem powBase (segHeight n) ∧
      (∀ a, a < powBase ∨ powBase + segHeight n < a → y.mem a = x.mem a) := by
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := Fits.mono (by decide : Fits 1 1) hw
  -- Run the 5-instruction prefix.
  let x₁ : Data 18 :=
    ((((x.set rZero 0).set rOne 1).set rH 0).set rM 1).write powBase 1
  have hstore : ExecWithin (B := .standard) w ram[*rPowBase ← rOne]
      ((((x.set rZero 0).set rOne 1).set rH 0).set rM 1) x₁ 1 := by
    have hpb : ((((x.set rZero 0).set rOne 1).set rH 0).set rM 1).regs rPowBase = powBase := by
      wram_simp [hrPB]
    have hone : ((((x.set rZero 0).set rOne 1).set rH 0).set rM 1).regs rOne = 1 := by
      wram_simp
    simpa [x₁, hpb, hone] using
      (ExecWithin.store (B := .standard) (w := w)
        (x := (((x.set rZero 0).set rOne 1).set rH 0).set rM 1) (a := rPowBase) (s := rOne))
  -- Loop invariant for `while rM < rN`.
  let I : Data 18 → Prop := fun s =>
    s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rN = n ∧ s.regs rPowBase = powBase ∧
    s.regs rH ≤ segHeight n ∧ s.regs rM = 2 ^ s.regs rH ∧
    Pow2Rep s.mem powBase (s.regs rH) ∧
    (∀ a, a < powBase ∨ powBase + s.regs rH < a → s.mem a = x.mem a)
  have hx₁_I : I x₁ := by
    refine ⟨by wram_simp [x₁],
      by wram_simp [x₁],
      by wram_simp [x₁, hrN],
      by wram_simp [x₁, hrPB],
      by wram_simp [x₁]; omega,
      by wram_simp [x₁]; rfl, ?_, ?_⟩
    · intro d hd
      have hd0 : d = 0 := by
        wram_simp [x₁] at hd
        omega
      subst hd0
      wram_simp [x₁]; rfl
    · intro a ha
      have hne : a ≠ powBase := by
        wram_simp [x₁] at ha
        omega
      wram_simp [x₁]
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt rM rN)
    (body := ram[rM ← rM + rM; rH ← rH + rOne; rTmp1 ← rPowBase + rH; *rTmp1 ← rM])
    I (fun s => segHeight n - s.regs rH) (T := 4) (by
    intro s hIs hcond
    rcases hIs with ⟨h0, h1, hN, hPB, hHle, hMeq, hPow, hFrame⟩
    have hlt : 2 ^ s.regs rH < n := by
      simpa [Cond.holds_lt, hMeq, hN] using hcond
    have hHlt : s.regs rH < segHeight n := by
      by_contra hge
      have heq : s.regs rH = segHeight n := by omega
      have := le_two_pow_segHeight n
      rw [heq] at hlt
      omega
    have hfit2M : Fits w (2 ^ s.regs rH + 2 ^ s.regs rH) := by
      have hle : 2 ^ s.regs rH + 2 ^ s.regs rH ≤ 2 ^ segHeight n := by
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact hfitM.of_le hle
    have hfitH1 : Fits w (s.regs rH + 1) :=
      hfitAddr.of_le (by omega)
    have hfitA1 : Fits w (powBase + (s.regs rH + 1)) :=
      hfitAddr.of_le (by omega)
    let s₁ := s.set rM (2 ^ s.regs rH + 2 ^ s.regs rH)
    let s₂ := s₁.set rH (s.regs rH + 1)
    let s₃ := s₂.set rTmp1 (powBase + (s.regs rH + 1))
    let s₄ := s₃.write (powBase + (s.regs rH + 1)) (2 ^ s.regs rH + 2 ^ s.regs rH)
    have hbody : ExecWithin (B := .standard) w
        ram[rM ← rM + rM; rH ← rH + rOne; rTmp1 ← rPowBase + rH; *rTmp1 ← rM] s s₄ 4 := by
      change ExecWithin (B := .standard) w _ s s₄ (1 + (1 + (1 + 1)))
      refine ExecWithin.seq (y := s₁) ?_ (ExecWithin.seq (y := s₂) ?_
        (ExecWithin.seq (y := s₃) ?_ ?_))
      · simpa [s₁, BinOp.eval, hMeq] using
          (ExecWithin.bin (w := w) (f := .add) (d := rM) (i := rM) (j := rM) (x := s)
            (by simpa [BinOp.eval, hMeq] using hfit2M))
      · have hs1H : s₁.regs rH = s.regs rH := by wram_simp [s₁]
        have hs1One : s₁.regs rOne = 1 := by wram_simp [s₁, h1]
        simpa [s₂, BinOp.eval, hs1H, hs1One] using
          (ExecWithin.bin (w := w) (f := .add) (d := rH) (i := rH) (j := rOne) (x := s₁)
            (by simpa [BinOp.eval, hs1H, hs1One] using hfitH1))
      · have hs2PB : s₂.regs rPowBase = powBase := by wram_simp [s₂, s₁, hPB]
        have hs2H : s₂.regs rH = s.regs rH + 1 := by wram_simp [s₂]
        simpa [s₃, BinOp.eval, hs2PB, hs2H] using
          (ExecWithin.bin (w := w) (f := .add) (d := rTmp1) (i := rPowBase) (j := rH) (x := s₂)
            (by simpa [BinOp.eval, hs2PB, hs2H] using hfitA1))
      · have hs3A : s₃.regs rTmp1 = powBase + (s.regs rH + 1) := by wram_simp [s₃]
        have hs3M : s₃.regs rM = 2 ^ s.regs rH + 2 ^ s.regs rH := by
          wram_simp [s₃, s₂, s₁]
        simpa [s₄, hs3A, hs3M] using
          (ExecWithin.store (B := .standard) (w := w) (x := s₃) (a := rTmp1) (s := rM))
    refine ⟨s₄, hbody, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · wram_simp [s₄, s₃, s₂, s₁, h0]
    · wram_simp [s₄, s₃, s₂, s₁, h1]
    · wram_simp [s₄, s₃, s₂, s₁, hN]
    · wram_simp [s₄, s₃, s₂, s₁, hPB]
    · wram_simp [s₄, s₃, s₂, s₁]; omega
    · wram_simp [s₄, s₃, s₂, s₁, pow_succ', two_mul]
    · intro d hd
      wram_simp [s₄, s₃, s₂] at hd
      by_cases hdeq : d = s.regs rH + 1
      · subst hdeq
        wram_simp [s₄, pow_succ', two_mul]
      · have hne : powBase + d ≠ powBase + (s.regs rH + 1) := by omega
        wram_simp [s₄, s₃, s₂, s₁]
        exact hPow d (by omega)
    · intro a ha
      wram_simp [s₄, s₃, s₂] at ha
      have hne : a ≠ powBase + (s.regs rH + 1) := by omega
      wram_simp [s₄, s₃, s₂, s₁]
      exact hFrame a (by omega)
    · wram_simp [s₄, s₃, s₂]; omega)
    hx₁_I
  obtain ⟨y, hy_exec, ⟨h0, h1, hN, hPB, hHle, hMeq, hPow, hFrame⟩, hstop⟩ := hloop
  have hge : n ≤ 2 ^ y.regs rH := by
    simp only [Cond.holds_lt, hMeq, hN, not_lt] at hstop
    exact hstop
  have hHeq : y.regs rH = segHeight n := by
    by_contra hne
    have hlt : y.regs rH < segHeight n := by omega
    unfold segHeight at hlt
    split_ifs at hlt with hn1
    · omega
    · have hle_log : y.regs rH ≤ Nat.log 2 (n - 1) := by omega
      have hpow_le : 2 ^ y.regs rH ≤ 2 ^ Nat.log 2 (n - 1) :=
        Nat.pow_le_pow_right (by decide) hle_log
      have hlog_le : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
      omega
  have hx₁H : x₁.regs rH = 0 := by
    wram_simp [x₁]
  have htot : ExecWithin w buildPow2Code x y (6 * segHeight n + 7) := by
    have hseq := ExecWithin.seq (ExecWithin.const hfit0)
      (ExecWithin.seq (ExecWithin.const hfit1)
        (ExecWithin.seq (ExecWithin.const hfit0)
          (ExecWithin.seq (ExecWithin.const hfit1)
            (ExecWithin.seq hstore hy_exec))))
    exact hseq.mono (by simp only [hx₁H, Nat.sub_zero]; omega)
  refine ⟨y, htot, h0, h1, hN, hPB, hHeq, hHeq ▸ hMeq, hHeq ▸ hPow, ?_⟩
  simpa [hHeq] using hFrame

/-! ## Subroutines 2 & 3: Top-Down Point Updates (`insertLeafCode` and `deleteLeafCode`) -/

/-- Helper lemma: left-endpoint arithmetic for child descent. -/
theorem child_bounds {h d u l : ℕ} (hd : d + 1 ≤ h)
    (hu1 : 2 ^ (h - (d + 1)) ≤ u) (hu2 : u < 2 ^ (h - (d + 1) + 1))
    (hl : l = (u - 2 ^ (h - (d + 1))) * 2 ^ (d + 1)) :
    (2 ^ (h - d) ≤ 2 * u ∧ 2 * u < 2 ^ (h - d + 1) ∧
      l = (2 * u - 2 ^ (h - d)) * 2 ^ d) ∧
    (2 ^ (h - d) ≤ 2 * u + 1 ∧ 2 * u + 1 < 2 ^ (h - d + 1) ∧
      l + 2 ^ d = (2 * u + 1 - 2 ^ (h - d)) * 2 ^ d) := by
  have hexp : h - d = h - (d + 1) + 1 := by omega
  have hpow1 : 2 ^ (h - d) = 2 * 2 ^ (h - (d + 1)) := by rw [hexp, pow_succ']
  have hpow2 : 2 ^ (h - d + 1) = 2 * 2 ^ (h - (d + 1) + 1) := by rw [hexp, pow_succ']
  have hsubL : 2 * u - 2 ^ (h - d) = 2 * (u - 2 ^ (h - (d + 1))) := by omega
  have hsubR : 2 * u + 1 - 2 ^ (h - d) = 2 * (u - 2 ^ (h - (d + 1))) + 1 := by omega
  refine ⟨⟨by omega, by omega, ?_⟩, ⟨by omega, by omega, ?_⟩⟩
  · rw [hsubL, hl, pow_succ']; ring
  · rw [hsubR, hl, pow_succ']; ring

/-- Distinct depths occupy disjoint ranges of heap indices. -/
private theorem heap_ne_of_depth_ne {h d₁ d₂ u₁ u₂ : ℕ}
    (hd₁ : d₁ ≤ h) (hd₂ : d₂ ≤ h) (hne : d₁ ≠ d₂)
    (h1a : 2 ^ (h - d₁) ≤ u₁) (h1b : u₁ < 2 ^ (h - d₁ + 1))
    (h2a : 2 ^ (h - d₂) ≤ u₂) (h2b : u₂ < 2 ^ (h - d₂ + 1)) : u₁ ≠ u₂ := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (h - d₂ + 1) ≤ 2 ^ (h - d₁) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hpow : 2 ^ (h - d₁ + 1) ≤ 2 ^ (h - d₂) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Distinct nodes at the same depth cover disjoint leaf intervals. -/
private theorem interval_disjoint_of_ne {h d u v pos : ℕ}
    (hu1 : 2 ^ (h - d) ≤ u) (hv1 : 2 ^ (h - d) ≤ v) (hne : u ≠ v)
    (hp1 : (u - 2 ^ (h - d)) * 2 ^ d ≤ pos)
    (hp2 : pos < (u - 2 ^ (h - d)) * 2 ^ d + 2 ^ d) :
    pos < (v - 2 ^ (h - d)) * 2 ^ d ∨ (v - 2 ^ (h - d)) * 2 ^ d + 2 ^ d ≤ pos := by
  have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hstep : (u - 2 ^ (h - d)) + 1 ≤ v - 2 ^ (h - d) := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ d) hstep
    rw [Nat.add_mul, one_mul] at hmul
    omega
  · right
    have hstep : (v - 2 ^ (h - d)) + 1 ≤ u - 2 ^ (h - d) := by omega
    have hmul := Nat.mul_le_mul_right (2 ^ d) hstep
    rw [Nat.add_mul, one_mul] at hmul
    omega

/-- Top-down point insertion (`act pos`: `false → true`) along root-to-leaf path. -/
def insertLeafCode : Code .standard 18 := ram[
  rU ← #1;
  rL ← #0;
  rD ← rH;
  while rZero < rD do [
    rTmp1 ← rBase + rU;
    rTmp2 ← *rTmp1;
    rTmp2 ← rTmp2 + rOne;
    *rTmp1 ← rTmp2;
    rD ← rD - rOne;
    rTmp1 ← rPowBase + rD;
    rTmp1 ← *rTmp1;
    rTmp2 ← rL + rTmp1;
    rU ← rU + rU;
    if rPos < rTmp2 then [
      rZero ← #0
    ] else [
      rU ← rU + rOne;
      rL ← rTmp2
    ]
  ];
  rTmp1 ← rBase + rU;
  rTmp2 ← *rTmp1;
  rTmp2 ← rTmp2 + rOne;
  *rTmp1 ← rTmp2
]

/-- `insertLeafCode` is additive. -/
theorem insertLeafCode_isAdditive : codeIsAdditive insertLeafCode := by
  simp [insertLeafCode, codeIsAdditive, Op.bin]

/-- Top-down point deletion (`act pos`: `true → false`) along root-to-leaf path. -/
def deleteLeafCode : Code .standard 18 := ram[
  rU ← #1;
  rL ← #0;
  rD ← rH;
  while rZero < rD do [
    rTmp1 ← rBase + rU;
    rTmp2 ← *rTmp1;
    rTmp2 ← rTmp2 - rOne;
    *rTmp1 ← rTmp2;
    rD ← rD - rOne;
    rTmp1 ← rPowBase + rD;
    rTmp1 ← *rTmp1;
    rTmp2 ← rL + rTmp1;
    rU ← rU + rU;
    if rPos < rTmp2 then [
      rZero ← #0
    ] else [
      rU ← rU + rOne;
      rL ← rTmp2
    ]
  ];
  rTmp1 ← rBase + rU;
  rTmp2 ← *rTmp1;
  rTmp2 ← rTmp2 - rOne;
  *rTmp1 ← rTmp2
]

/-- `deleteLeafCode` is additive. -/
theorem deleteLeafCode_isAdditive : codeIsAdditive deleteLeafCode := by
  simp [deleteLeafCode, codeIsAdditive, Op.bin]

/-- Unified top-down point update correctness for both `insertLeafCode` and `deleteLeafCode`. -/
private theorem execWithin_updateLeaf {w h powBase base pos : ℕ} {act : ℕ → Bool}
    {x : Data 18} (isInsert : Bool)
    (hw : 1 ≤ w)
    (hpos : pos < 2 ^ h)
    (hact : act pos = !isInsert)
    (hdisj : powBase + h ≤ base)
    (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs rZero = 0) (hrOne : x.regs rOne = 1)
    (hrH : x.regs rH = h) (hrM : x.regs rM = 2 ^ h)
    (hrPB : x.regs rPowBase = powBase) (hrBase : x.regs rBase = base)
    (hrPos : x.regs rPos = pos)
    (hPow : Pow2Rep x.mem powBase h)
    (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w (if isInsert then insertLeafCode else deleteLeafCode) x y (15 * h + 9) ∧
      (∀ r : Fin 18, r = rZero ∨ r = rOne ∨ r = rN ∨ r = rH ∨ r = rM ∨
        r = rPowBase ∨ r = rBase ∨ r = rPos → y.regs r = x.regs r) ∧
      SegTreeRep y.mem base h (Function.update act pos isInsert) ∧
      (∀ a, a < base + 1 ∨ base + 2 * 2 ^ h ≤ a → y.mem a = x.mem a) := by
  let act' := Function.update act pos isInsert
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := Fits.mono (by decide : Fits 1 1) hw
  have hfitM : Fits w (2 ^ h) := hfit.of_le (by omega)
  let x₁ : Data 18 := ((x.set rU 1).set rL 0).set rD h
  have hcopyD : ExecWithin (B := .standard) w ram[rD ← rH] ((x.set rU 1).set rL 0) x₁ 1 := by
    have hH' : ((x.set rU 1).set rL 0).regs rH = h := by wram_simp [hrH]
    simpa [x₁, hH'] using
      (ExecWithin.copy (B := .standard) (w := w) (x := (x.set rU 1).set rL 0) (d := rD) (s := rH))
  -- Loop invariant: ancestors strictly above `rD` hold `act'`, nodes at depth `≤ rD` hold `act`.
  let I : Data 18 → Prop := fun s =>
    s.regs rZero = 0 ∧ s.regs rOne = 1 ∧ s.regs rN = x.regs rN ∧
    s.regs rH = h ∧ s.regs rM = 2 ^ h ∧ s.regs rPowBase = powBase ∧
    s.regs rBase = base ∧ s.regs rPos = pos ∧
    s.regs rD ≤ h ∧
    2 ^ (h - s.regs rD) ≤ s.regs rU ∧ s.regs rU < 2 ^ (h - s.regs rD + 1) ∧
    s.regs rL = (s.regs rU - 2 ^ (h - s.regs rD)) * 2 ^ s.regs rD ∧
    s.regs rL ≤ pos ∧ pos < s.regs rL + 2 ^ s.regs rD ∧
    (∀ d', s.regs rD < d' → d' ≤ h → ∀ v, 2 ^ (h - d') ≤ v → v < 2 ^ (h - d' + 1) →
      s.mem (base + v) = subtreeSum act' ((v - 2 ^ (h - d')) * 2 ^ d') d') ∧
    (∀ d', d' ≤ s.regs rD → ∀ v, 2 ^ (h - d') ≤ v → v < 2 ^ (h - d' + 1) →
      s.mem (base + v) = subtreeSum act ((v - 2 ^ (h - d')) * 2 ^ d') d') ∧
    (∀ a, a < base + 1 ∨ base + 2 * 2 ^ h ≤ a → s.mem a = x.mem a)
  have hx₁_I : I x₁ := by
    refine ⟨by wram_simp [x₁, hrZero],
      by wram_simp [x₁, hrOne],
      by wram_simp [x₁],
      by wram_simp [x₁, hrH],
      by wram_simp [x₁, hrM],
      by wram_simp [x₁, hrPB],
      by wram_simp [x₁, hrBase],
      by wram_simp [x₁, hrPos],
      by wram_simp [x₁]; omega,
      by wram_simp [x₁]; decide,
      by wram_simp [x₁]; decide,
      by wram_simp [x₁]; simp,
      by wram_simp [x₁]; omega,
      by wram_simp [x₁]; exact hpos,
      fun d' hd1 hd2 => by wram_simp [x₁] at hd1; omega,
      fun d' hd v hv1 hv2 => by
        wram_simp [x₁] at hd
        wram_simp [x₁]; exact hSeg d' hd v hv1 hv2,
      fun a _ => by wram_simp [x₁]⟩
  let opStep : Code .standard 18 :=
    if isInsert then ram[rTmp2 ← rTmp2 + rOne] else ram[rTmp2 ← rTmp2 - rOne]
  let body : Code .standard 18 := ram[
    rTmp1 ← rBase + rU;
    rTmp2 ← *rTmp1;
    ⟪opStep⟫;
    *rTmp1 ← rTmp2;
    rD ← rD - rOne;
    rTmp1 ← rPowBase + rD;
    rTmp1 ← *rTmp1;
    rTmp2 ← rL + rTmp1;
    rU ← rU + rU;
    if rPos < rTmp2 then [
      rZero ← #0
    ] else [
      rU ← rU + rOne;
      rL ← rTmp2
    ]
  ]
  have hcode_eq : (if isInsert then insertLeafCode else deleteLeafCode) =
      ram[rU ← #1; rL ← #0; rD ← rH; while rZero < rD do [⟪body⟫];
        rTmp1 ← rBase + rU; rTmp2 ← *rTmp1; ⟪opStep⟫; *rTmp1 ← rTmp2] := by
    cases isInsert <;> rfl
  have hloop := ExecWithin.loop_invariant (w := w) (cond := .lt rZero rD) (body := body)
    I (fun s => s.regs rD) (T := 13) (by
    intro s hIs hcond
    rcases hIs with ⟨h0, h1, hN, hH, hM, hPB, hB, hP, hDle, hu1, hu2, hlEq, hp1, hp2,
      hAbove, hBelow, hFrame⟩
    have hDpos : 0 < s.regs rD := by simpa [Cond.holds_lt, h0] using hcond
    obtain ⟨d, hdEq⟩ := Nat.exists_eq_add_of_le' hDpos
    have hd_lt : d + 1 ≤ h := by omega
    have hu_lt_2M : s.regs rU < 2 * 2 ^ h := by
      have hpow : 2 ^ (h - s.regs rD + 1) ≤ 2 ^ (h + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ'] at hpow
      omega
    have hu_ge_1 : 1 ≤ s.regs rU := le_trans Nat.one_le_two_pow hu1
    have hcur_mem : s.mem (base + s.regs rU) = subtreeSum act (s.regs rL) (d + 1) := by
      have := hBelow (s.regs rD) le_rfl (s.regs rU) hu1 hu2
      simpa [hlEq, hdEq] using this
    have hnew_val : (if isInsert then subtreeSum act (s.regs rL) (d + 1) + 1
        else subtreeSum act (s.regs rL) (d + 1) - 1) = subtreeSum act' (s.regs rL) (d + 1) := by
      cases isInsert
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub := subtreeSum_update_false act (s.regs rL) (d + 1) pos hp1
          (by simpa [hdEq] using hp2) (by simpa using hact)
        dsimp only [act']
        omega
      · simp only [↓reduceIte]
        have hsub := subtreeSum_update_true act (s.regs rL) (d + 1) pos hp1
          (by simpa [hdEq] using hp2) (by simpa using hact)
        exact hsub.symm
    have hfit_addr : Fits w (base + s.regs rU) := hfit.of_le (by omega)
    have hfit_new : Fits w (subtreeSum act' (s.regs rL) (d + 1)) := by
      have hle : subtreeSum act' (s.regs rL) (d + 1) ≤ 2 ^ h :=
        (subtreeSum_le_two_pow act' _ _).trans (Nat.pow_le_pow_right (by decide) hd_lt)
      exact hfitM.of_le hle
    have hfit_d : Fits w d := hfit.of_le (by have := lt_two_pow_self h; omega)
    have hfit_pbd : Fits w (powBase + d) := hfit.of_le (by omega)
    have hPow_s : s.mem (powBase + d) = 2 ^ d := by
      have hlt_b : powBase + d < base + 1 := by omega
      rw [hFrame (powBase + d) (Or.inl hlt_b)]
      exact hPow d (by omega)
    have hfit_mid : Fits w (s.regs rL + 2 ^ d) := by
      have hle : s.regs rL + 2 ^ d ≤ 2 ^ h := by
        have hdEq' : s.regs rD = d + 1 := hdEq
        have hu1' : 2 ^ (h - (d + 1)) ≤ s.regs rU := hdEq' ▸ hu1
        have hu2' : s.regs rU < 2 ^ (h - (d + 1) + 1) := hdEq' ▸ hu2
        have hlEq' : s.regs rL = (s.regs rU - 2 ^ (h - (d + 1))) * 2 ^ (d + 1) := hdEq' ▸ hlEq
        have h1' : (s.regs rU - 2 ^ (h - (d + 1))) + 1 ≤ 2 ^ (h - (d + 1)) := by
          have : 2 ^ (h - (d + 1) + 1) = 2 * 2 ^ (h - (d + 1)) := pow_succ' 2 _
          omega
        have hmul := Nat.mul_le_mul_right (2 ^ (d + 1)) h1'
        rw [Nat.add_mul, one_mul, ← pow_add, show h - (d + 1) + (d + 1) = h by omega] at hmul
        rw [hlEq']
        have h2d : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact hfitM.of_le hle
    have hch := child_bounds hd_lt (hdEq ▸ hu1) (hdEq ▸ hu2) (hdEq ▸ hlEq)
    have h2u_lt : 2 * s.regs rU + 1 < 2 * 2 ^ h := by
      have hpow : 2 ^ (h - d + 1) ≤ 2 ^ (h + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_succ'] at hpow
      omega
    have hfit_2u : Fits w (s.regs rU + s.regs rU) := hfit.of_le (by omega)
    have hfit_2u1 : Fits w (s.regs rU + s.regs rU + 1) := hfit.of_le (by omega)
    -- Step through the 9 straight-line instructions before the branch.
    let s₁ := s.set rTmp1 (base + s.regs rU)
    let s₂ := s₁.set rTmp2 (subtreeSum act (s.regs rL) (d + 1))
    let s₃ := s₂.set rTmp2 (subtreeSum act' (s.regs rL) (d + 1))
    let s₄ := s₃.write (base + s.regs rU) (subtreeSum act' (s.regs rL) (d + 1))
    let s₅ := s₄.set rD d
    let s₆ := s₅.set rTmp1 (powBase + d)
    let s₇ := s₆.set rTmp1 (2 ^ d)
    let s₈ := s₇.set rTmp2 (s.regs rL + 2 ^ d)
    let s₉ := s₈.set rU (s.regs rU + s.regs rU)
    have hstep1 : ExecWithin (B := .standard) w ram[rTmp1 ← rBase + rU] s s₁ 1 := by
      simpa [s₁, BinOp.eval, hB] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp1) (i := rBase) (j := rU) (x := s)
          (by simpa [BinOp.eval, hB] using hfit_addr)
    have hstep2 : ExecWithin (B := .standard) w ram[rTmp2 ← *rTmp1] s₁ s₂ 1 := by
      have hs1A : s₁.regs rTmp1 = base + s.regs rU := by wram_simp [s₁]
      have hs1M : s₁.mem (base + s.regs rU) = subtreeSum act (s.regs rL) (d + 1) := by
        wram_simp [s₁, hcur_mem]
      simpa [s₂, hs1A, hs1M] using
        ExecWithin.load (B := .standard) (w := w) (x := s₁) (d := rTmp2) (a := rTmp1)
    have hstep3 : ExecWithin w opStep s₂ s₃ 1 := by
      have hs2One : s₂.regs rOne = 1 := by wram_simp [s₂, s₁, h1]
      have hs2T : s₂.regs rTmp2 = subtreeSum act (s.regs rL) (d + 1) := by
        wram_simp [s₂]
      cases isInsert
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnew_val
        simpa [opStep, s₃, BinOp.eval, hs2T, hs2One, hnew_val] using
          ExecWithin.bin (w := w) (f := .sub) (d := rTmp2) (i := rTmp2) (j := rOne) (x := s₂)
            (by simpa [BinOp.eval, hs2T, hs2One, hnew_val] using hfit_new)
      · simp only [↓reduceIte] at hnew_val
        simpa [opStep, s₃, BinOp.eval, hs2T, hs2One, hnew_val] using
          ExecWithin.bin (w := w) (f := .add) (d := rTmp2) (i := rTmp2) (j := rOne) (x := s₂)
            (by simpa [BinOp.eval, hs2T, hs2One, hnew_val] using hfit_new)
    have hstep4 : ExecWithin (B := .standard) w ram[*rTmp1 ← rTmp2] s₃ s₄ 1 := by
      have hs3A : s₃.regs rTmp1 = base + s.regs rU := by
        wram_simp [s₃, s₂, s₁]
      have hs3V : s₃.regs rTmp2 = subtreeSum act' (s.regs rL) (d + 1) := by
        wram_simp [s₃]
      simpa [s₄, hs3A, hs3V] using
        ExecWithin.store (B := .standard) (w := w) (x := s₃) (a := rTmp1) (s := rTmp2)
    have hstep5 : ExecWithin (B := .standard) w ram[rD ← rD - rOne] s₄ s₅ 1 := by
      have hs4D : s₄.regs rD = d + 1 := by
        wram_simp [s₄, s₃, s₂, s₁, hdEq]
      have hs4One : s₄.regs rOne = 1 := by
        wram_simp [s₄, s₃, s₂, s₁, h1]
      simpa [s₅, BinOp.eval, hs4D, hs4One] using
        ExecWithin.bin (w := w) (f := .sub) (d := rD) (i := rD) (j := rOne) (x := s₄)
          (by simpa [BinOp.eval, hs4D, hs4One] using hfit_d)
    have hstep6 : ExecWithin (B := .standard) w ram[rTmp1 ← rPowBase + rD] s₅ s₆ 1 := by
      have hs5PB : s₅.regs rPowBase = powBase := by
        wram_simp [s₅, s₄, s₃, s₂, s₁, hPB]
      have hs5D : s₅.regs rD = d := by wram_simp [s₅]
      simpa [s₆, BinOp.eval, hs5PB, hs5D] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp1) (i := rPowBase) (j := rD) (x := s₅)
          (by simpa [BinOp.eval, hs5PB, hs5D] using hfit_pbd)
    have hstep7 : ExecWithin (B := .standard) w ram[rTmp1 ← *rTmp1] s₆ s₇ 1 := by
      have hs6A : s₆.regs rTmp1 = powBase + d := by wram_simp [s₆]
      have hne_pb : powBase + d ≠ base + s.regs rU := by omega
      have hs6M : s₆.mem (powBase + d) = 2 ^ d := by
        wram_simp [s₆, s₅, s₄, s₃, s₂, s₁]
        exact hPow_s
      simpa [s₇, hs6A, hs6M] using
        ExecWithin.load (B := .standard) (w := w) (x := s₆) (d := rTmp1) (a := rTmp1)
    have hstep8 : ExecWithin (B := .standard) w ram[rTmp2 ← rL + rTmp1] s₇ s₈ 1 := by
      have hs7L : s₇.regs rL = s.regs rL := by
        wram_simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁]
      have hs7T : s₇.regs rTmp1 = 2 ^ d := by wram_simp [s₇]
      simpa [s₈, BinOp.eval, hs7L, hs7T] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp2) (i := rL) (j := rTmp1) (x := s₇)
          (by simpa [BinOp.eval, hs7L, hs7T] using hfit_mid)
    have hstep9 : ExecWithin (B := .standard) w ram[rU ← rU + rU] s₈ s₉ 1 := by
      have hs8U : s₈.regs rU = s.regs rU := by
        wram_simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
      simpa [s₉, BinOp.eval, hs8U] using
        ExecWithin.bin (w := w) (f := .add) (d := rU) (i := rU) (j := rU) (x := s₈)
          (by simpa [BinOp.eval, hs8U] using hfit_2u)
    -- Common memory-invariant proof for `s₉.mem` (which equals `s₄.mem`).
    have hmem_above : ∀ d', d < d' → d' ≤ h → ∀ v, 2 ^ (h - d') ≤ v → v < 2 ^ (h - d' + 1) →
        s₉.mem (base + v) = subtreeSum act' ((v - 2 ^ (h - d')) * 2 ^ d') d' := by
      intro d' hd1 hd2 v hv1 hv2
      wram_simp [s₉, s₈, s₇, s₆, s₅]
      by_cases hdeq : d' = d + 1
      · subst hdeq
        by_cases hveq : v = s.regs rU
        · subst hveq
          wram_simp [s₄, hlEq, hdEq]
        · have hne : base + v ≠ base + s.regs rU := by omega
          wram_simp [s₄, s₃, s₂, s₁]
          have hdis := interval_disjoint_of_ne (hdEq ▸ hu1) hv1 (Ne.symm hveq)
            (by simpa [hlEq, hdEq] using hp1) (by simpa [hlEq, hdEq] using hp2)
          rw [hBelow (d + 1) (by omega) v hv1 hv2]
          exact (subtreeSum_update_of_not_mem act _ (d + 1) pos isInsert hdis).symm
      · have hne_u : v ≠ s.regs rU :=
          heap_ne_of_depth_ne hd2 hd_lt hdeq hv1 hv2 (hdEq ▸ hu1) (hdEq ▸ hu2)
        have hne : base + v ≠ base + s.regs rU := by omega
        wram_simp [s₄, s₃, s₂, s₁]
        exact hAbove d' (by omega) hd2 v hv1 hv2
    have hmem_below : ∀ d', d' ≤ d → ∀ v, 2 ^ (h - d') ≤ v → v < 2 ^ (h - d' + 1) →
        s₉.mem (base + v) = subtreeSum act ((v - 2 ^ (h - d')) * 2 ^ d') d' := by
      intro d' hd' v hv1 hv2
      have hne_u : v ≠ s.regs rU :=
        heap_ne_of_depth_ne (by omega) hd_lt (by omega) hv1 hv2 (hdEq ▸ hu1) (hdEq ▸ hu2)
      have hne : base + v ≠ base + s.regs rU := by omega
      wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
      exact hBelow d' (by omega) v hv1 hv2
    have hmem_frame : ∀ a, a < base + 1 ∨ base + 2 * 2 ^ h ≤ a → s₉.mem a = x.mem a := by
      intro a ha
      have hne : a ≠ base + s.regs rU := by omega
      wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]
      exact hFrame a ha
    have hs9P : s₉.regs rPos = pos := by
      wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hP]
    have hs9T2 : s₉.regs rTmp2 = s.regs rL + 2 ^ d := by
      wram_simp [s₉, s₈]
    by_cases hlt : pos < s.regs rL + 2 ^ d
    · let s₁₀ := s₉.set rZero 0
      have hbr : ExecWithin (B := .standard) w
          ram[if rPos < rTmp2 then [rZero ← #0] else [rU ← rU + rOne; rL ← rTmp2]] s₉ s₁₀ 4 := by
        exact (ExecWithin.branch_pos (by simp [Cond.holds_lt, hs9P, hs9T2, hlt])
          (ExecWithin.const hfit0)).mono (by omega)
      have hbody_step : ExecWithin w body s s₁₀ 13 :=
        (hstep1.seq (hstep2.seq (hstep3.seq (hstep4.seq (hstep5.seq (hstep6.seq
          (hstep7.seq (hstep8.seq (hstep9.seq hbr))))))))).mono (by omega)
      refine ⟨s₁₀, hbody_step,
        ⟨by wram_simp [s₁₀],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, h1],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hN],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hH],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hM],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hPB],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hB],
         by wram_simp [s₁₀, hs9P],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅]; omega,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, ← two_mul];
            exact hch.1.1,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, ← two_mul];
            exact hch.1.2.1,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, ← two_mul]; exact hch.1.2.2,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; exact hp1,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; exact hlt,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅]; exact hmem_above,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅]; exact hmem_below,
         by wram_simp [s₁₀]; exact hmem_frame⟩,
        by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, hdEq]; omega⟩
    · let s₁₀ := (s₉.set rU (s.regs rU + s.regs rU + 1)).set rL (s.regs rL + 2 ^ d)
      have hbr : ExecWithin (B := .standard) w
          ram[if rPos < rTmp2 then [rZero ← #0] else [rU ← rU + rOne; rL ← rTmp2]] s₉ s₁₀ 4 := by
        refine (ExecWithin.branch_neg (by simp [Cond.holds_lt, hs9P, hs9T2, hlt])
          (T := 1 + 1) ?_).mono (by omega)
        refine ExecWithin.seq (y := s₉.set rU (s.regs rU + s.regs rU + 1)) ?_ ?_
        · have hs9U : s₉.regs rU = s.regs rU + s.regs rU := by wram_simp [s₉]
          have hs9One : s₉.regs rOne = 1 := by
            wram_simp [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, h1]
          simpa [BinOp.eval, hs9U, hs9One] using
            ExecWithin.bin (w := w) (f := .add) (d := rU) (i := rU) (j := rOne) (x := s₉)
              (by simpa [BinOp.eval, hs9U, hs9One] using hfit_2u1)
        · have hT2' : (s₉.set rU (s.regs rU + s.regs rU + 1)).regs rTmp2 = s.regs rL + 2 ^ d := by
            wram_simp [hs9T2]
          simpa [s₁₀, hT2'] using
            ExecWithin.copy (B := .standard) (w := w)
              (x := s₉.set rU (s.regs rU + s.regs rU + 1)) (d := rL) (s := rTmp2)
      have hbody_step : ExecWithin w body s s₁₀ 13 :=
        (hstep1.seq (hstep2.seq (hstep3.seq (hstep4.seq (hstep5.seq (hstep6.seq
          (hstep7.seq (hstep8.seq (hstep9.seq hbr))))))))).mono (by omega)
      refine ⟨s₁₀, hbody_step,
        ⟨by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, h0],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, h1],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hN],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hH],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hM],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hPB],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, hB],
         by wram_simp [s₁₀, hs9P],
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅]; omega,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, ← two_mul];
            exact hch.2.1,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, ← two_mul];
            exact hch.2.2.1,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, ← two_mul];
            exact hch.2.2.2,
         by wram_simp [s₁₀]; omega,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅];
            rw [hdEq, pow_succ'] at hp2; omega,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅]; exact hmem_above,
         by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅]; exact hmem_below,
         by wram_simp [s₁₀]; exact hmem_frame⟩,
        by wram_simp [s₁₀, s₉, s₈, s₇, s₆, s₅, hdEq]; omega⟩)
    hx₁_I
  obtain ⟨y₀, hy₀_exec, ⟨h0, h1, hN, hH, hM, hPB, hB, hP, hDle, hu1, hu2, hlEq, hp1, hp2,
    hAbove, hBelow, hFrame⟩, hstop⟩ := hloop
  have hD0 : y₀.regs rD = 0 := by simp [Cond.holds_lt, h0] at hstop; omega
  have hl_pos : y₀.regs rL = pos := by simp only [hD0, pow_zero] at hp2; omega
  have hu_ge_1 : 1 ≤ y₀.regs rU := le_trans Nat.one_le_two_pow hu1
  have hu_lt_2M : y₀.regs rU < 2 * 2 ^ h := by
    rw [hD0, Nat.sub_zero, pow_succ'] at hu2; omega
  have hcur0 : y₀.mem (base + y₀.regs rU) = subtreeSum act pos 0 := by
    have := hBelow 0 (by omega) (y₀.regs rU) (by simpa [hD0] using hu1) (by simpa [hD0] using hu2)
    have hidx : y₀.regs rU - 2 ^ h = pos := by
      simpa [hD0] using hlEq.symm.trans hl_pos
    simpa [hidx] using this
  have hnew0 : (if isInsert then subtreeSum act pos 0 + 1 else subtreeSum act pos 0 - 1) =
      subtreeSum act' pos 0 := by
    cases isInsert
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have := subtreeSum_update_false act pos 0 pos le_rfl (by simp) (by simpa using hact)
      dsimp only [act']; omega
    · simp only [↓reduceIte]
      exact (subtreeSum_update_true act pos 0 pos le_rfl (by simp) (by simpa using hact)).symm
  have hfit_a0 : Fits w (base + y₀.regs rU) := hfit.of_le (by omega)
  have hfit_v0 : Fits w (subtreeSum act' pos 0) :=
    hfit1.of_le (by simpa using subtreeSum_le_two_pow act' pos 0)
  let y₁ := y₀.set rTmp1 (base + y₀.regs rU)
  let y₂ := y₁.set rTmp2 (subtreeSum act pos 0)
  let y₃ := y₂.set rTmp2 (subtreeSum act' pos 0)
  let y := y₃.write (base + y₀.regs rU) (subtreeSum act' pos 0)
  have hpost : ExecWithin (B := .standard) w
      ram[rTmp1 ← rBase + rU; rTmp2 ← *rTmp1; ⟪opStep⟫; *rTmp1 ← rTmp2] y₀ y 4 := by
    change ExecWithin (B := .standard) w _ y₀ y (1 + (1 + (1 + 1)))
    refine ExecWithin.seq (y := y₁) ?_ (ExecWithin.seq (y := y₂) ?_
      (ExecWithin.seq (y := y₃) ?_ ?_))
    · simpa [y₁, BinOp.eval, hB] using
        ExecWithin.bin (w := w) (f := .add) (d := rTmp1) (i := rBase) (j := rU) (x := y₀)
          (by simpa [BinOp.eval, hB] using hfit_a0)
    · have hy1A : y₁.regs rTmp1 = base + y₀.regs rU := by wram_simp [y₁]
      have hy1M : y₁.mem (base + y₀.regs rU) = subtreeSum act pos 0 := by wram_simp [y₁, hcur0]
      simpa [y₂, hy1A, hy1M] using
        ExecWithin.load (B := .standard) (w := w) (x := y₁) (d := rTmp2) (a := rTmp1)
    · have hy2One : y₂.regs rOne = 1 := by wram_simp [y₂, y₁, h1]
      have hy2T : y₂.regs rTmp2 = subtreeSum act pos 0 := by wram_simp [y₂]
      cases isInsert
      · simp only [Bool.false_eq_true, ↓reduceIte] at hnew0
        simpa [opStep, y₃, BinOp.eval, hy2T, hy2One, hnew0] using
          ExecWithin.bin (w := w) (f := .sub) (d := rTmp2) (i := rTmp2) (j := rOne) (x := y₂)
            (by simpa [BinOp.eval, hy2T, hy2One, hnew0] using hfit_v0)
      · simp only [↓reduceIte] at hnew0
        simpa [opStep, y₃, BinOp.eval, hy2T, hy2One, hnew0] using
          ExecWithin.bin (w := w) (f := .add) (d := rTmp2) (i := rTmp2) (j := rOne) (x := y₂)
            (by simpa [BinOp.eval, hy2T, hy2One, hnew0] using hfit_v0)
    · have hy3A : y₃.regs rTmp1 = base + y₀.regs rU := by
        wram_simp [y₃, y₂, y₁]
      have hy3V : y₃.regs rTmp2 = subtreeSum act' pos 0 := by wram_simp [y₃]
      simpa [y, hy3A, hy3V] using
        ExecWithin.store (B := .standard) (w := w) (x := y₃) (a := rTmp1) (s := rTmp2)
  have hx₁D : x₁.regs rD = h := by wram_simp [x₁]
  have htot : ExecWithin w (if isInsert then insertLeafCode else deleteLeafCode) x y
      (15 * h + 9) := by
    rw [hcode_eq]
    have hseq := ExecWithin.seq (ExecWithin.const hfit1)
      (ExecWithin.seq (ExecWithin.const hfit0)
        (ExecWithin.seq hcopyD (hy₀_exec.seq hpost)))
    exact hseq.mono (by rw [hx₁D]; omega)
  refine ⟨y, htot, ?_, ?_, ?_⟩
  · intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      wram_simp [y, y₃, y₂, y₁, h0, h1, hN, hH, hM, hPB, hB, hP,
        hrZero, hrOne, hrH, hrM, hrPB, hrBase, hrPos]
  · intro d' hd' v hv1 hv2
    rcases Nat.eq_zero_or_pos d' with rfl | hdpos
    · by_cases hveq : v = y₀.regs rU
      · subst hveq
        have hl' : (y₀.regs rU - 2 ^ h) * 2 ^ 0 = pos := by
          simpa [hD0] using hlEq.symm.trans hl_pos
        wram_simp [y]
        rw [hl']
      · have hne : base + v ≠ base + y₀.regs rU := by omega
        wram_simp [y, y₃, y₂, y₁]
        have hdis := interval_disjoint_of_ne (hD0 ▸ hu1) hv1 (Ne.symm hveq)
          (by simpa [hlEq, hD0] using hp1) (by simpa [hlEq, hD0] using hp2)
        rw [hBelow 0 (by omega) v hv1 hv2]
        exact (subtreeSum_update_of_not_mem act _ 0 pos isInsert hdis).symm
    · have hne_u : v ≠ y₀.regs rU :=
        heap_ne_of_depth_ne hd' (by omega) (by omega) hv1 hv2 (hD0 ▸ hu1) (hD0 ▸ hu2)
      have hne : base + v ≠ base + y₀.regs rU := by omega
      wram_simp [y, y₃, y₂, y₁]
      exact hAbove d' (by omega) hd' v hv1 hv2
  · intro a ha
    have hne : a ≠ base + y₀.regs rU := by omega
    wram_simp [y, y₃, y₂, y₁]
    exact hFrame a ha

/-- Correctness and `O(h + 1)` time bound for `insertLeafCode`. -/
theorem execWithin_insertLeaf {w h powBase base pos : ℕ} {act : ℕ → Bool} {x : Data 18}
    (hw : 1 ≤ w) (hpos : pos < 2 ^ h) (hf : act pos = false)
    (hdisj : powBase + h ≤ base) (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs rZero = 0) (hrOne : x.regs rOne = 1)
    (hrH : x.regs rH = h) (hrM : x.regs rM = 2 ^ h)
    (hrPB : x.regs rPowBase = powBase) (hrBase : x.regs rBase = base)
    (hrPos : x.regs rPos = pos)
    (hPow : Pow2Rep x.mem powBase h) (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w insertLeafCode x y (15 * h + 9) ∧
      (∀ r : Fin 18, r = rZero ∨ r = rOne ∨ r = rN ∨ r = rH ∨ r = rM ∨
        r = rPowBase ∨ r = rBase ∨ r = rPos → y.regs r = x.regs r) ∧
      SegTreeRep y.mem base h (Function.update act pos true) ∧
      (∀ a, a < base + 1 ∨ base + 2 * 2 ^ h ≤ a → y.mem a = x.mem a) :=
  execWithin_updateLeaf true hw hpos hf hdisj hfit hrZero hrOne hrH hrM hrPB hrBase hrPos hPow hSeg

/-- Correctness and `O(h + 1)` time bound for `deleteLeafCode`. -/
theorem execWithin_deleteLeaf {w h powBase base pos : ℕ} {act : ℕ → Bool} {x : Data 18}
    (hw : 1 ≤ w) (hpos : pos < 2 ^ h) (ht : act pos = true)
    (hdisj : powBase + h ≤ base) (hfit : Fits w (base + 2 * 2 ^ h))
    (hrZero : x.regs rZero = 0) (hrOne : x.regs rOne = 1)
    (hrH : x.regs rH = h) (hrM : x.regs rM = 2 ^ h)
    (hrPB : x.regs rPowBase = powBase) (hrBase : x.regs rBase = base)
    (hrPos : x.regs rPos = pos)
    (hPow : Pow2Rep x.mem powBase h) (hSeg : SegTreeRep x.mem base h act) :
    ∃ y, ExecWithin w deleteLeafCode x y (15 * h + 9) ∧
      (∀ r : Fin 18, r = rZero ∨ r = rOne ∨ r = rN ∨ r = rH ∨ r = rM ∨
        r = rPowBase ∨ r = rBase ∨ r = rPos → y.regs r = x.regs r) ∧
      SegTreeRep y.mem base h (Function.update act pos false) ∧
      (∀ a, a < base + 1 ∨ base + 2 * 2 ^ h ≤ a → y.mem a = x.mem a) :=
  execWithin_updateLeaf false hw hpos ht hdisj hfit hrZero hrOne hrH hrM hrPB hrBase hrPos hPow hSeg

end Papers.arxiv_2208_14729
