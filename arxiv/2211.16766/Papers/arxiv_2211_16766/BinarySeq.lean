module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Jing, Aixian Zhang, Keqin Feng,
   "Arithmetic autocorrelation distribution of binary $m$-sequences", arXiv:2211.16766 (v1),
   https://arxiv.org/abs/2211.16766v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.MSequence.ArithmeticCorrelation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Binary Sequences, Arithmetic Autocorrelation, and Block Types

Foundational definitions and APIs for periodic binary sequences over `ZMod 2`, their `2`-adic
integer evaluations, pairwise arithmetic correlation, arithmetic autocorrelation and its
multiset distribution, classical autocorrelation, pattern counts, and window block types from
Xiaoyan Jing, Aixian Zhang, and Keqin Feng, *Arithmetic autocorrelation distribution of binary
$m$-sequences* (`main.tex`, Sections 1–2).

## Main declarations

* `Papers.arxiv_2211_16766.finShiftPerm`, `Papers.arxiv_2211_16766.seqShift`: cyclic left shift
  on `Fin n` and `Fin n → ZMod 2`, with algebraic properties and identification
  `seqShift_eq_cyclicShiftEquiv_symm_pow` with `(TauCeti.cyclicShiftEquiv (ZMod 2) n).symm ^ τ`.
* `Papers.arxiv_2211_16766.HasMinimalPeriod`: predicate asserting `seqShift a τ ≠ a` for
  `1 ≤ τ < n`, with shift invariance and non-constancy (`HasMinimalPeriod.ne_zero`,
  `HasMinimalPeriod.ne_one`).
* `Papers.arxiv_2211_16766.binaryEval`: `2`-adic integer evaluation
  `∑ i : Fin n, (a i).val * 2 ^ (i : ℕ)`, with bitwise decoding (`testBit_binaryEval`),
  injectivity, minimal-period range bounds, and index-splitting identities
  `binaryEval_eq_add_two_mul` and `binaryEval_seqShift_one`.
* `Papers.arxiv_2211_16766.pairArithCorr`, `Papers.arxiv_2211_16766.arithAutocorr`,
  `Papers.arxiv_2211_16766.arithAutocorrDef1Literal`,
  `Papers.arxiv_2211_16766.arithAutocorrDist`: pairwise arithmetic correlation, arithmetic
  autocorrelation (`pairArithCorr_self`, `arithAutocorr_zero`), literal Definition 1 sign
  comparison (`arithAutocorrDef1Literal_eq_neg_arithAutocorr`), the bound `abs_arithAutocorr_le`,
  and the autocorrelation multiset distribution.
* `Papers.arxiv_2211_16766.classicalAutocorr`, `Papers.arxiv_2211_16766.patternCount`:
  classical autocorrelation and cyclic `l`-tuple pattern multiplicity, with shift invariance
  `patternCount_seqShift`.
* `Papers.arxiv_2211_16766.typeBlockMatrix`, `Papers.arxiv_2211_16766.IsTypeBlock`,
  `Papers.arxiv_2211_16766.seqPairWindow`, `Papers.arxiv_2211_16766.blockTypeCount`,
  `Papers.arxiv_2211_16766.pairG`: window block matrices of type `[α, β; l]`, per-shift window
  counts `N(α, β; l)`, and the block-type weight functional `g(M)`.
* `Papers.arxiv_2211_16766.periodicExtend`,
  `Papers.arxiv_2211_16766.classicalAutocorr_eq_classicalAutocorrelation`,
  `Papers.arxiv_2211_16766.arithAutocorr_eq_arithmeticAutocorrelation`: periodic extension to
  `ℕ → ZMod 2` and identification with `InformationTheory.classicalAutocorrelation` and
  `InformationTheory.arithmeticAutocorrelation`.

## Source correspondence

* `main.tex`:
  * Section 1 (`L158–L208`): `Papers.arxiv_2211_16766.patternCount`,
    `Papers.arxiv_2211_16766.classicalAutocorr`, `Papers.arxiv_2211_16766.seqShift`,
    `Papers.arxiv_2211_16766.HasMinimalPeriod`, `Papers.arxiv_2211_16766.binaryEval`,
    `Papers.arxiv_2211_16766.arithAutocorr`,
    `Papers.arxiv_2211_16766.arithAutocorrDef1Literal`,
    `Papers.arxiv_2211_16766.arithAutocorrDist`,
    `Papers.arxiv_2211_16766.abs_arithAutocorr_le`.
  * Section 2 (`L224–L249`, `L354–L385`):
    `Papers.arxiv_2211_16766.pairArithCorr`, `Papers.arxiv_2211_16766.typeBlockMatrix`,
    `Papers.arxiv_2211_16766.IsTypeBlock`, `Papers.arxiv_2211_16766.seqPairWindow`,
    `Papers.arxiv_2211_16766.blockTypeCount`, `Papers.arxiv_2211_16766.pairG`.

## Formalization Notes

* In `main.tex`, Definition 1 (`L193–L203`) writes
  `A_a(τ) = 2 w_2(|σ(a, τ)|) - n` for `σ(a) > σ(a^(τ))` and `n - 2 w_2(|σ(a, τ)|)` for
  `σ(a) < σ(a^(τ))`, whereas Eq. `(1)` (`L243–L249`), Theorem 1 (`L371`), and Section 3
  (`L566`, `L732`, `L789`) use the opposite sign (`n - 2 w_2(...)` for `σ(a) > σ(b)` and
  `2 w_2(...) - n` for `σ(a) < σ(b)`). Here `Papers.arxiv_2211_16766.pairArithCorr` and
  `Papers.arxiv_2211_16766.arithAutocorr` follow Eq. `(1)` and Theorem 1, while
  `Papers.arxiv_2211_16766.arithAutocorrDef1Literal` records the literal Definition 1
  expression and `Papers.arxiv_2211_16766.arithAutocorrDef1Literal_eq_neg_arithAutocorr`
  proves their exact negation relation.
-/

public section

namespace Papers.arxiv_2211_16766

open Finset PaperLib TauCeti

/-! ### Cyclic index and binary-sequence shifts -/

section SeqShift

/-- Cyclic left shift permutation on `Fin n` sending `i ↦ (i + s) % n`. -/
@[expose] def finShiftPerm (n s : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨((i : ℕ) + s) % n, Nat.mod_lt _ i.pos⟩
  invFun i := ⟨((i : ℕ) + (n - s % n)) % n, Nat.mod_lt _ i.pos⟩
  left_inv i := by
    refine Fin.ext ?_
    dsimp only
    have hn : 0 < n := i.pos
    have hs : s % n < n := Nat.mod_lt s hn
    have hmod : (s + (n - s % n)) % n = 0 := by
      rw [← Nat.mod_add_mod, Nat.add_sub_cancel' hs.le, Nat.mod_self]
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, hmod, add_zero,
      Nat.mod_eq_of_lt i.2]
  right_inv i := by
    refine Fin.ext ?_
    dsimp only
    have hn : 0 < n := i.pos
    have hs : s % n < n := Nat.mod_lt s hn
    have hmod : (n - s % n + s) % n = 0 := by
      rw [Nat.add_comm, ← Nat.mod_add_mod, Nat.add_sub_cancel' hs.le, Nat.mod_self]
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, hmod, add_zero,
      Nat.mod_eq_of_lt i.2]

/-- Value of `finShiftPerm n s i` in `ℕ`. -/
@[simp, grind =]
theorem finShiftPerm_apply_val (n s : ℕ) (i : Fin n) :
    (finShiftPerm n s i : ℕ) = ((i : ℕ) + s) % n := rfl

/-- Shifting `Fin n` by `0` is the identity permutation. -/
@[simp]
theorem finShiftPerm_zero (n : ℕ) : finShiftPerm n 0 = 1 := by
  ext i
  simp [Nat.mod_eq_of_lt i.2]

/-- Cyclic index shifts compose additively. -/
theorem finShiftPerm_add (n s t : ℕ) :
    finShiftPerm n (s + t) = finShiftPerm n s * finShiftPerm n t := by
  ext i
  simp [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm s t]

/-- `finShiftPerm n s` coincides with the `s`-th power of `TauCeti.cyclicShiftPerm n`. -/
theorem finShiftPerm_eq_cyclicShiftPerm_pow (n s : ℕ) :
    finShiftPerm n s = (cyclicShiftPerm n) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    ext i
    rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
    cases n with
    | zero => exact absurd i.2 (Nat.not_lt_zero _)
    | succ m =>
      have hi : 0 < m + 1 := Nat.succ_pos m
      change ((i : ℕ) + (s + 1)) % (m + 1) =
        ((cyclicShiftPerm (m + 1) ⟨((i : ℕ) + s) % (m + 1), Nat.mod_lt _ hi⟩ : Fin (m + 1)) : ℕ)
      rw [cyclicShiftPerm_apply_val, Nat.mod_add_mod, Nat.add_assoc]

/-- Cyclic left shift of a length-`n` binary sequence `a` by `τ` positions:
`(seqShift a τ) i = a ((i + τ) % n)`. -/
@[expose] def seqShift {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) : Fin n → ZMod 2 :=
  fun i ↦ a ⟨((i : ℕ) + τ) % n, Nat.mod_lt _ i.pos⟩

/-- Definitional equation for `seqShift`. -/
theorem seqShift_def {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    seqShift a τ = fun i : Fin n ↦ a ⟨((i : ℕ) + τ) % n, Nat.mod_lt _ i.pos⟩ := rfl

/-- Coordinate evaluation of `seqShift`. -/
@[simp, grind =]
theorem seqShift_apply {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) (i : Fin n) :
    seqShift a τ i = a ⟨((i : ℕ) + τ) % n, Nat.mod_lt _ i.pos⟩ := rfl

/-- Evaluation of `seqShift` in terms of `finShiftPerm`. -/
theorem seqShift_apply_finShiftPerm {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) (i : Fin n) :
    seqShift a τ i = a (finShiftPerm n τ i) := rfl

/-- Shifting by `0` leaves a binary sequence unchanged. -/
@[simp]
theorem seqShift_zero {n : ℕ} (a : Fin n → ZMod 2) : seqShift a 0 = a := by
  ext i
  simp [Nat.mod_eq_of_lt i.2]

/-- Iterated cyclic left shifts add their shift offsets. -/
@[simp]
theorem seqShift_add {n : ℕ} (a : Fin n → ZMod 2) (τ₁ τ₂ : ℕ) :
    seqShift (seqShift a τ₁) τ₂ = seqShift a (τ₁ + τ₂) := by
  ext i
  simp only [seqShift_apply]
  congr 1
  ext
  simp [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm τ₁ τ₂]

/-- Shifting a length-`n` sequence by `n` recovers the original sequence. -/
@[simp]
theorem seqShift_period {n : ℕ} (a : Fin n → ZMod 2) : seqShift a n = a := by
  ext i
  simp [Nat.mod_eq_of_lt i.2]

/-- `seqShift a τ` depends only on `τ % n`. -/
theorem seqShift_mod {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    seqShift a (τ % n) = seqShift a τ := by
  ext i
  have hn : 0 < n := i.pos
  simp only [seqShift_apply]
  congr 1
  ext
  simp [Nat.add_mod_mod]

/-- Shifting by `n - s` and then by `s` (for `s ≤ n`) recovers the original sequence. -/
theorem seqShift_sub_add {n : ℕ} (a : Fin n → ZMod 2) {s : ℕ} (hs : s ≤ n) :
    seqShift (seqShift a (n - s)) s = a := by
  rw [seqShift_add, Nat.sub_add_cancel hs, seqShift_period]

/-- Shifting by `s` and then by `n - s` (for `s ≤ n`) recovers the original sequence. -/
theorem seqShift_add_sub {n : ℕ} (a : Fin n → ZMod 2) {s : ℕ} (hs : s ≤ n) :
    seqShift (seqShift a s) (n - s) = a := by
  rw [seqShift_add, Nat.add_sub_cancel' hs, seqShift_period]

/-- Shifting by `s` and then by `n - s % n` unconditionally recovers `a`. -/
theorem seqShift_add_mod_sub {n : ℕ} (a : Fin n → ZMod 2) (s : ℕ) :
    seqShift (seqShift a s) (n - s % n) = a := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    rw [← seqShift_mod a s]
    exact seqShift_add_sub a (Nat.mod_lt s (Nat.succ_pos m)).le

/-- `seqShift` interacts with `finShiftPerm` by shifting the base sequence. -/
theorem seqShift_finShiftPerm {n : ℕ} (a : Fin n → ZMod 2) (s k : ℕ) (i : Fin n) :
    seqShift a k (finShiftPerm n s i) = seqShift (seqShift a s) k i := by
  simp only [seqShift_apply, finShiftPerm_apply_val]
  congr 1
  refine Fin.ext ?_
  simp only [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm s k]

/-- Shifting the all-zero word yields the all-zero word. -/
@[simp]
theorem seqShift_zero_word (n τ : ℕ) : seqShift (0 : Fin n → ZMod 2) τ = 0 := by
  ext i
  simp

/-- Shifting the all-one word yields the all-one word. -/
@[simp]
theorem seqShift_one_word (n τ : ℕ) : seqShift (1 : Fin n → ZMod 2) τ = 1 := by
  ext i
  simp

/-- `seqShift` distributes over pointwise addition of binary sequences. -/
theorem seqShift_add_word {n : ℕ} (a b : Fin n → ZMod 2) (τ : ℕ) :
    seqShift (a + b) τ = seqShift a τ + seqShift b τ := by
  ext i
  simp

/-- Shifting by `τ` preserves equality of binary sequences. -/
@[simp]
theorem seqShift_eq_iff {n : ℕ} {a b : Fin n → ZMod 2} {τ : ℕ} :
    seqShift a τ = seqShift b τ ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (fun x ↦ seqShift x (n - τ % n)) h
    simpa only [seqShift_add_mod_sub] using h'
  · rintro rfl
    rfl

/-- `seqShift · τ` is injective on `Fin n → ZMod 2`. -/
theorem seqShift_injective {n : ℕ} (τ : ℕ) :
    Function.Injective (fun a : Fin n → ZMod 2 ↦ seqShift a τ) :=
  fun _ _ h ↦ seqShift_eq_iff.mp h

/-- `seqShift a τ` equals the `τ`-th iterate of `(cyclicShiftEquiv (ZMod 2) n).symm` on `a`. -/
theorem seqShift_eq_cyclicShiftEquiv_symm_pow {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    seqShift a τ = ((cyclicShiftEquiv (ZMod 2) n).symm ^ τ) a := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ih]
    ext i
    rw [cyclicShiftEquiv_symm_apply, seqShift_apply, seqShift_apply]
    cases n with
    | zero => exact absurd i.2 (Nat.not_lt_zero _)
    | succ m =>
      congr 1
      refine Fin.ext ?_
      simp [cyclicShiftPerm_apply_val, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 τ]

end SeqShift

/-! ### Minimal period predicate -/

section MinimalPeriod

/-- A binary sequence `a : Fin n → ZMod 2` has minimal period `n` if every proper cyclic shift
`1 ≤ τ < n` differs from `a`. -/
def HasMinimalPeriod {n : ℕ} (a : Fin n → ZMod 2) : Prop :=
  ∀ τ : ℕ, 1 ≤ τ → τ < n → seqShift a τ ≠ a

/-- Definitional equation for `HasMinimalPeriod`. -/
theorem hasMinimalPeriod_def {n : ℕ} (a : Fin n → ZMod 2) :
    HasMinimalPeriod a = (∀ τ : ℕ, 1 ≤ τ → τ < n → seqShift a τ ≠ a) := by rfl

/-- Characterization of `HasMinimalPeriod`. -/
@[grind =]
theorem hasMinimalPeriod_iff {n : ℕ} {a : Fin n → ZMod 2} :
    HasMinimalPeriod a ↔ ∀ τ : ℕ, 1 ≤ τ → τ < n → seqShift a τ ≠ a := Iff.rfl

/-- Minimal periodicity is invariant under cyclic shifting. -/
@[simp]
theorem hasMinimalPeriod_seqShift_iff {n : ℕ} (a : Fin n → ZMod 2) (s : ℕ) :
    HasMinimalPeriod (seqShift a s) ↔ HasMinimalPeriod a := by
  simp only [hasMinimalPeriod_iff]
  constructor
  · intro h τ h1 hn heq
    apply h τ h1 hn
    rw [seqShift_add, Nat.add_comm s τ, ← seqShift_add, heq]
  · intro h τ h1 hn heq
    apply h τ h1 hn
    rw [seqShift_add, Nat.add_comm s τ, ← seqShift_add] at heq
    exact seqShift_injective s heq

/-- For `2 ≤ n`, a sequence of minimal period `n` is nonzero. -/
theorem HasMinimalPeriod.ne_zero {n : ℕ} {a : Fin n → ZMod 2}
    (ha : HasMinimalPeriod a) (hn : 2 ≤ n) : a ≠ 0 := by
  intro h0
  apply ha 1 le_rfl (by omega)
  rw [h0, seqShift_zero_word]

/-- For `2 ≤ n`, a sequence of minimal period `n` is not the all-one sequence. -/
theorem HasMinimalPeriod.ne_one {n : ℕ} {a : Fin n → ZMod 2}
    (ha : HasMinimalPeriod a) (hn : 2 ≤ n) : a ≠ 1 := by
  intro h1
  apply ha 1 le_rfl (by omega)
  rw [h1, seqShift_one_word]

end MinimalPeriod

/-! ### 2-adic integer evaluation `binaryEval` -/

section BinaryEval

private lemma zmod_two_val_le_one (x : ZMod 2) : x.val ≤ 1 :=
  Nat.lt_succ_iff.mp (ZMod.val_lt x)

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  generalize hx : x = y
  fin_cases y
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The `2`-adic integer evaluation `σ(a) = ∑ i : Fin n, (a i).val * 2 ^ (i : ℕ)`. -/
@[expose] def binaryEval {n : ℕ} (a : Fin n → ZMod 2) : ℕ :=
  ∑ i : Fin n, (a i).val * 2 ^ (i : ℕ)

/-- Definitional equation for `binaryEval`. -/
theorem binaryEval_def {n : ℕ} (a : Fin n → ZMod 2) :
    binaryEval a = ∑ i : Fin n, (a i).val * 2 ^ (i : ℕ) := rfl

/-- The `2`-adic evaluation of the all-zero word is `0`. -/
@[simp]
theorem binaryEval_zero (n : ℕ) : binaryEval (0 : Fin n → ZMod 2) = 0 := by
  simp [binaryEval_def]

/-- The `2`-adic evaluation of the all-one word is `2 ^ n - 1`. -/
theorem binaryEval_one (n : ℕ) : binaryEval (1 : Fin n → ZMod 2) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [binaryEval_def]
  | succ n ih =>
    have hval1 : (1 : ZMod 2).val = 1 := rfl
    rw [binaryEval_def, Fin.sum_univ_castSucc]
    simp only [Pi.one_apply, hval1, one_mul, Fin.val_castSucc, Fin.val_last]
    have ih' : (∑ i : Fin n, 2 ^ (i : ℕ)) = 2 ^ n - 1 := by
      simpa [binaryEval_def, hval1] using ih
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [ih', pow_succ']
    omega

/-- Every length-`n` binary sequence evaluates strictly below `2 ^ n`. -/
theorem binaryEval_lt_two_pow {n : ℕ} (a : Fin n → ZMod 2) : binaryEval a < 2 ^ n := by
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  have hle : binaryEval a ≤ binaryEval (1 : Fin n → ZMod 2) := by
    rw [binaryEval_def, binaryEval_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa [hval1] using Nat.mul_le_mul_right (2 ^ (i : ℕ)) (zmod_two_val_le_one (a i))
  rw [binaryEval_one] at hle
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  omega

/-- Bit `i` of `binaryEval a` is `true` iff `i < n` and `a ⟨i, h⟩ = 1`. -/
theorem testBit_binaryEval {n : ℕ} (a : Fin n → ZMod 2) (i : ℕ) :
    (binaryEval a).testBit i = if h : i < n then decide (a ⟨i, h⟩ = 1) else false := by
  classical
  have hval1 : (1 : ZMod 2).val = 1 := rfl
  let s : Finset ℕ := (Finset.univ.filter fun j : Fin n ↦ a j = 1).map
    ⟨Fin.val, Fin.val_injective⟩
  have heq : binaryEval a = ∑ k ∈ s, 2 ^ k := by
    rw [binaryEval_def, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ a j = 1)]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ a j = 1),
        (a j).val * 2 ^ (j : ℕ)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hj0 : a j = 0 := (zmod_two_eq_zero_or_one (a j)).resolve_right hj.2
      simp [hj0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    simp [hj.2, hval1]
  rw [heq, Nat.testBit_sum_two_pow]
  by_cases hi : i < n
  · simp only [hi, ↓reduceDIte, s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    refine decide_eq_decide.mpr ?_
    constructor
    · rintro ⟨j, hj, hji⟩
      have hidx : (⟨i, hi⟩ : Fin n) = j := Fin.ext hji.symm
      rw [hidx, hj]
    · intro h1
      exact ⟨⟨i, hi⟩, h1, rfl⟩
  · simp only [hi, ↓reduceDIte, decide_eq_false_iff_not, s, Finset.mem_map,
      Function.Embedding.coeFn_mk, not_exists, not_and]
    rintro j _ rfl
    exact hi j.2

/-- `binaryEval` is injective on `Fin n → ZMod 2`. -/
theorem binaryEval_injective {n : ℕ} : Function.Injective (binaryEval (n := n)) := by
  intro a b hab
  ext i
  have hbit := congrArg (fun k ↦ Nat.testBit k (i : ℕ)) hab
  rw [testBit_binaryEval, testBit_binaryEval] at hbit
  simp only [i.2, ↓reduceDIte, decide_eq_decide] at hbit
  rcases zmod_two_eq_zero_or_one (a i) with ha0 | ha1 <;>
    rcases zmod_two_eq_zero_or_one (b i) with hb0 | hb1
  · rw [ha0, hb0]
  · exact absurd (hbit.mpr hb1) (by rw [ha0]; decide)
  · exact absurd (hbit.mp ha1) (by rw [hb0]; decide)
  · rw [ha1, hb1]

/-- Two sequences have equal `2`-adic evaluation iff they are equal. -/
@[simp, grind =]
theorem binaryEval_eq_iff {n : ℕ} {a b : Fin n → ZMod 2} : binaryEval a = binaryEval b ↔ a = b :=
  binaryEval_injective.eq_iff

/-- For `2 ≤ n`, a minimal-period binary sequence satisfies `1 ≤ binaryEval a`. -/
theorem one_le_binaryEval_of_hasMinimalPeriod {n : ℕ} {a : Fin n → ZMod 2}
    (ha : HasMinimalPeriod a) (hn : 2 ≤ n) : 1 ≤ binaryEval a := by
  have hne : binaryEval a ≠ 0 := by
    intro h0
    rw [← binaryEval_zero n, binaryEval_eq_iff] at h0
    exact ha.ne_zero hn h0
  omega

/-- For `2 ≤ n`, a minimal-period binary sequence satisfies `binaryEval a ≤ 2 ^ n - 2`. -/
theorem binaryEval_le_two_pow_sub_two_of_hasMinimalPeriod {n : ℕ} {a : Fin n → ZMod 2}
    (ha : HasMinimalPeriod a) (hn : 2 ≤ n) : binaryEval a ≤ 2 ^ n - 2 := by
  have hlt : binaryEval a < 2 ^ n := binaryEval_lt_two_pow a
  have hne : binaryEval a ≠ 2 ^ n - 1 := by
    intro h1
    rw [← binaryEval_one n, binaryEval_eq_iff] at h1
    exact ha.ne_one hn h1
  omega

/-- For `1 ≤ n`, `binaryEval a` decomposes into bit `0` plus twice the evaluation of the
tail `j ↦ a (j + 1)`. -/
theorem binaryEval_eq_add_two_mul {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod 2) :
    binaryEval a =
      (a ⟨0, hn⟩).val + 2 * binaryEval fun j : Fin (n - 1) ↦ a ⟨(j : ℕ) + 1, by omega⟩ := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    rw [binaryEval_def, binaryEval_def, Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : j.succ = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext (Fin.val_succ j)
      rw [hidx]
      change (a ⟨(j : ℕ) + 1, by omega⟩).val * 2 ^ ((j : ℕ) + 1) =
        2 * ((a ⟨(j : ℕ) + 1, by omega⟩).val * 2 ^ (j : ℕ))
      rw [pow_succ']
      ring

/-- For `1 ≤ n`, `binaryEval (seqShift a 1)` equals the tail evaluation plus
`(a 0).val * 2 ^ (n - 1)`. -/
theorem binaryEval_seqShift_one {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ZMod 2) :
    binaryEval (seqShift a 1) =
      (binaryEval fun j : Fin (n - 1) ↦ a ⟨(j : ℕ) + 1, by omega⟩) +
        (a ⟨0, hn⟩).val * 2 ^ (n - 1) := by
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    rw [binaryEval_def, binaryEval_def, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [seqShift_apply, Fin.val_castSucc]
      have hidx : (⟨((j : ℕ) + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) =
          ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [hidx]
    · simp only [seqShift_apply, Fin.val_last, Nat.mod_self, Nat.add_sub_cancel]

end BinaryEval

/-! ### Pairwise arithmetic correlation and arithmetic autocorrelation -/

section ArithmeticCorrelation

/-- Pairwise arithmetic correlation of length-`n` binary sequences `a` and `b`:
`n - 2 * w_2(|σ(a) - σ(b)|)` when `σ(b) ≤ σ(a)`, and `2 * w_2(|σ(a) - σ(b)|) - n` otherwise
(when `σ(a) < σ(b)`). -/
def pairArithCorr {n : ℕ} (a b : Fin n → ZMod 2) : ℤ :=
  if (binaryEval b : ℤ) ≤ binaryEval a then
    (n : ℤ) - 2 * (((binaryEval a : ℤ) - binaryEval b).natAbs.popcount : ℤ)
  else
    2 * (((binaryEval a : ℤ) - binaryEval b).natAbs.popcount : ℤ) - n

/-- Definitional equation for `pairArithCorr`. -/
theorem pairArithCorr_def {n : ℕ} (a b : Fin n → ZMod 2) :
    pairArithCorr a b =
      if (binaryEval b : ℤ) ≤ binaryEval a then
        (n : ℤ) - 2 * (((binaryEval a : ℤ) - binaryEval b).natAbs.popcount : ℤ)
      else
        2 * (((binaryEval a : ℤ) - binaryEval b).natAbs.popcount : ℤ) - n := by rfl

/-- Evaluation of `pairArithCorr a b` when `binaryEval b ≤ binaryEval a`. -/
theorem pairArithCorr_of_ge {n : ℕ} {a b : Fin n → ZMod 2} (h : binaryEval b ≤ binaryEval a) :
    pairArithCorr a b = (n : ℤ) - 2 * ((binaryEval a - binaryEval b).popcount : ℤ) := by
  have hz : (binaryEval b : ℤ) ≤ binaryEval a := Int.ofNat_le.mpr h
  have habs : ((binaryEval a : ℤ) - binaryEval b).natAbs = binaryEval a - binaryEval b := by
    omega
  rw [pairArithCorr_def, ite_eq_left hz, habs]

/-- Evaluation of `pairArithCorr a b` when `binaryEval b < binaryEval a`. -/
theorem pairArithCorr_of_gt {n : ℕ} {a b : Fin n → ZMod 2} (h : binaryEval b < binaryEval a) :
    pairArithCorr a b = (n : ℤ) - 2 * ((binaryEval a - binaryEval b).popcount : ℤ) :=
  pairArithCorr_of_ge h.le

/-- Evaluation of `pairArithCorr a b` when `binaryEval a < binaryEval b`. -/
theorem pairArithCorr_of_lt {n : ℕ} {a b : Fin n → ZMod 2} (h : binaryEval a < binaryEval b) :
    pairArithCorr a b = 2 * ((binaryEval b - binaryEval a).popcount : ℤ) - n := by
  have hz : ¬ (binaryEval b : ℤ) ≤ binaryEval a := by omega
  have habs : ((binaryEval a : ℤ) - binaryEval b).natAbs = binaryEval b - binaryEval a := by
    omega
  rw [pairArithCorr_def, ite_eq_right hz, habs]

/-- Pairwise arithmetic correlation of a sequence with itself equals `n`. -/
@[simp, grind =]
theorem pairArithCorr_self {n : ℕ} (a : Fin n → ZMod 2) : pairArithCorr a a = n := by
  rw [pairArithCorr_of_ge le_rfl, Nat.sub_self, Nat.popcount_zero]
  ring

/-- Swapping distinct sequences negates `pairArithCorr`. -/
theorem pairArithCorr_symm_neg {n : ℕ} {a b : Fin n → ZMod 2} (hab : a ≠ b) :
    pairArithCorr a b = - pairArithCorr b a := by
  have hne : binaryEval a ≠ binaryEval b := fun h ↦ hab (binaryEval_injective h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [pairArithCorr_of_lt hlt, pairArithCorr_of_gt hlt]
    ring
  · rw [pairArithCorr_of_gt hgt, pairArithCorr_of_lt hgt]
    ring

/-- For distinct `a` and `b`, `1 ≤ |σ(a) - σ(b)|`. -/
theorem one_le_natAbs_sub_binaryEval {n : ℕ} {a b : Fin n → ZMod 2} (hab : a ≠ b) :
    1 ≤ ((binaryEval a : ℤ) - binaryEval b).natAbs := by
  have hne : binaryEval a ≠ binaryEval b := fun h ↦ hab (binaryEval_injective h)
  omega

/-- If `1 ≤ σ(a), σ(b) ≤ 2 ^ n - 2`, then `|σ(a) - σ(b)| ≤ 2 ^ n - 3`. -/
theorem natAbs_sub_binaryEval_le_of_bounds {n : ℕ} {a b : Fin n → ZMod 2}
    (ha1 : 1 ≤ binaryEval a) (ha2 : binaryEval a ≤ 2 ^ n - 2)
    (hb1 : 1 ≤ binaryEval b) (hb2 : binaryEval b ≤ 2 ^ n - 2) :
    ((binaryEval a : ℤ) - binaryEval b).natAbs ≤ 2 ^ n - 3 := by
  omega

/-- Under `1 ≤ σ(a), σ(b) ≤ 2 ^ n - 2` and `a ≠ b`, the binary weight of `|σ(a) - σ(b)|`
lies in `[1, n - 1]`. -/
theorem popcount_natAbs_sub_binaryEval_bounds {n : ℕ} {a b : Fin n → ZMod 2}
    (ha1 : 1 ≤ binaryEval a) (ha2 : binaryEval a ≤ 2 ^ n - 2)
    (hb1 : 1 ≤ binaryEval b) (hb2 : binaryEval b ≤ 2 ^ n - 2) (hab : a ≠ b) :
    1 ≤ ((binaryEval a : ℤ) - binaryEval b).natAbs.popcount ∧
      ((binaryEval a : ℤ) - binaryEval b).natAbs.popcount ≤ n - 1 := by
  set d := ((binaryEval a : ℤ) - binaryEval b).natAbs
  have hd1 : 1 ≤ d := one_le_natAbs_sub_binaryEval hab
  have hd2 : d ≤ 2 ^ n - 3 := natAbs_sub_binaryEval_le_of_bounds ha1 ha2 hb1 hb2
  have hn2 : 2 ≤ n := by
    by_contra hn
    have hpow : 2 ^ n ≤ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl <;> decide
    omega
  have hpow4 : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn2
  have hdlt : d < 2 ^ n := by omega
  have hcomp_pos : 0 < 2 ^ n - 1 - d := by omega
  have hdual := Nat.popcount_two_pow_sub_one_sub hdlt
  have hpop_d : 0 < d.popcount := Nat.popcount_pos_iff.mpr (by omega)
  have hpop_c : 0 < (2 ^ n - 1 - d).popcount := Nat.popcount_pos_iff.mpr hcomp_pos
  omega

/-- Under `1 ≤ σ(a), σ(b) ≤ 2 ^ n - 2` and `a ≠ b`, `|pairArithCorr a b| ≤ n - 2`. -/
theorem abs_pairArithCorr_le_of_bounds {n : ℕ} {a b : Fin n → ZMod 2}
    (ha1 : 1 ≤ binaryEval a) (ha2 : binaryEval a ≤ 2 ^ n - 2)
    (hb1 : 1 ≤ binaryEval b) (hb2 : binaryEval b ≤ 2 ^ n - 2) (hab : a ≠ b) :
    |pairArithCorr a b| ≤ (n : ℤ) - 2 := by
  obtain ⟨hp1, hp2⟩ := popcount_natAbs_sub_binaryEval_bounds ha1 ha2 hb1 hb2 hab
  have hpz1 : (1 : ℤ) ≤ (((binaryEval a : ℤ) - binaryEval b).natAbs.popcount : ℤ) := by omega
  have hpz2 : (((binaryEval a : ℤ) - binaryEval b).natAbs.popcount : ℤ) ≤ (n : ℤ) - 1 := by
    omega
  rw [pairArithCorr_def, abs_le]
  split_ifs <;> omega

/-- Arithmetic autocorrelation `A_a(τ) = pairArithCorr a (seqShift a τ)`. -/
def arithAutocorr {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) : ℤ :=
  pairArithCorr a (seqShift a τ)

/-- Definitional equation for `arithAutocorr`. -/
theorem arithAutocorr_def {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    arithAutocorr a τ = pairArithCorr a (seqShift a τ) := by rfl

/-- Arithmetic autocorrelation at shift `τ = 0` equals `n`. -/
@[simp, grind =]
theorem arithAutocorr_zero {n : ℕ} (a : Fin n → ZMod 2) : arithAutocorr a 0 = n := by
  rw [arithAutocorr_def, seqShift_zero, pairArithCorr_self]

/-- For `2 ≤ n` and `a` of minimal period `n`, `|arithAutocorr a τ| ≤ n - 2` whenever
`1 ≤ τ ≤ n - 1`. -/
theorem abs_arithAutocorr_le {n : ℕ} {a : Fin n → ZMod 2} (hn : 2 ≤ n)
    (ha : HasMinimalPeriod a) {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ ≤ n - 1) :
    |arithAutocorr a τ| ≤ (n : ℤ) - 2 := by
  have hshift : HasMinimalPeriod (seqShift a τ) := (hasMinimalPeriod_seqShift_iff a τ).mpr ha
  have hne : a ≠ seqShift a τ := (ha τ hτ₁ (by omega)).symm
  exact abs_pairArithCorr_le_of_bounds
    (one_le_binaryEval_of_hasMinimalPeriod ha hn)
    (binaryEval_le_two_pow_sub_two_of_hasMinimalPeriod ha hn)
    (one_le_binaryEval_of_hasMinimalPeriod hshift hn)
    (binaryEval_le_two_pow_sub_two_of_hasMinimalPeriod hshift hn)
    hne

/-- Negated-sign arithmetic autocorrelation variant returning `2 * w_2(|σ(a) - σ(a^(τ))|) - n`
when `σ(a^(τ)) ≤ σ(a)` and `n - 2 * w_2(|σ(a) - σ(a^(τ))|)` otherwise. -/
def arithAutocorrDef1Literal {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) : ℤ :=
  if (binaryEval (seqShift a τ) : ℤ) ≤ binaryEval a then
    2 * (((binaryEval a : ℤ) - binaryEval (seqShift a τ)).natAbs.popcount : ℤ) - n
  else
    (n : ℤ) - 2 * (((binaryEval a : ℤ) - binaryEval (seqShift a τ)).natAbs.popcount : ℤ)

/-- Definitional equation for `arithAutocorrDef1Literal`. -/
theorem arithAutocorrDef1Literal_def {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    arithAutocorrDef1Literal a τ =
      if (binaryEval (seqShift a τ) : ℤ) ≤ binaryEval a then
        2 * (((binaryEval a : ℤ) - binaryEval (seqShift a τ)).natAbs.popcount : ℤ) - n
      else
        (n : ℤ) -
          2 * (((binaryEval a : ℤ) - binaryEval (seqShift a τ)).natAbs.popcount : ℤ) := by rfl

/-- The negated-sign autocorrelation variant `arithAutocorrDef1Literal a τ` equals
`-arithAutocorr a τ`. -/
theorem arithAutocorrDef1Literal_eq_neg_arithAutocorr {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    arithAutocorrDef1Literal a τ = - arithAutocorr a τ := by
  rw [arithAutocorrDef1Literal_def, arithAutocorr_def, pairArithCorr_def]
  split_ifs <;> ring

/-- Arithmetic autocorrelation multiset distribution `D(a) = {A_a(τ) | 1 ≤ τ ≤ n - 1}`. -/
def arithAutocorrDist (n : ℕ) (a : Fin n → ZMod 2) : Multiset ℤ :=
  (Finset.Ico 1 n).val.map (arithAutocorr a)

/-- Definitional equation for `arithAutocorrDist`. -/
theorem arithAutocorrDist_def (n : ℕ) (a : Fin n → ZMod 2) :
    arithAutocorrDist n a = (Finset.Ico 1 n).val.map (arithAutocorr a) := by rfl

/-- Cardinality of `arithAutocorrDist n a` is `n - 1`. -/
theorem card_arithAutocorrDist (n : ℕ) (a : Fin n → ZMod 2) :
    (arithAutocorrDist n a).card = n - 1 := by
  rw [arithAutocorrDist_def, Multiset.card_map, Finset.card_val, Nat.card_Ico]

/-- Membership characterization for `arithAutocorrDist`. -/
@[simp]
theorem mem_arithAutocorrDist_iff {n : ℕ} {a : Fin n → ZMod 2} {x : ℤ} :
    x ∈ arithAutocorrDist n a ↔ ∃ τ : ℕ, 1 ≤ τ ∧ τ < n ∧ arithAutocorr a τ = x := by
  simp [arithAutocorrDist_def, and_assoc]

private theorem multiset_count_map_val {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (x : β) :
    Multiset.count x (s.val.map f) = (s.filter fun t ↦ f t = x).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons, ih,
      Finset.filter_insert]
    by_cases hfx : f a = x
    · rw [ite_eq_left hfx.symm, ite_eq_left hfx, Finset.card_insert_of_notMem (by simp [ha])]
    · rw [ite_eq_right (Ne.symm hfx), ite_eq_right hfx, add_zero]

/-- Multiplicity of `x` in `arithAutocorrDist n a` counts shifts `1 ≤ τ < n` with
`arithAutocorr a τ = x`. -/
theorem count_arithAutocorrDist (n : ℕ) (a : Fin n → ZMod 2) (x : ℤ) :
    Multiset.count x (arithAutocorrDist n a) =
      ((Finset.Ico 1 n).filter fun τ ↦ arithAutocorr a τ = x).card := by
  rw [arithAutocorrDist_def, multiset_count_map_val]

end ArithmeticCorrelation

/-! ### Classical autocorrelation and pattern counts -/

section ClassicalAndPatterns

/-- Classical autocorrelation `∑ i : Fin n, (-1) ^ (a i + seqShift a τ i).val`. -/
def classicalAutocorr {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) : ℤ :=
  ∑ i : Fin n, (-1 : ℤ) ^ (a i + seqShift a τ i).val

/-- Definitional equation for `classicalAutocorr`. -/
theorem classicalAutocorr_def {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    classicalAutocorr a τ = ∑ i : Fin n, (-1 : ℤ) ^ (a i + seqShift a τ i).val := by rfl

/-- Termwise agreement/disagreement expansion of `classicalAutocorr`. -/
theorem classicalAutocorr_eq_sum_ite {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    classicalAutocorr a τ = ∑ i : Fin n, if a i = seqShift a τ i then (1 : ℤ) else -1 := by
  rw [classicalAutocorr_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx : ∀ x y : ZMod 2, (-1 : ℤ) ^ (x + y).val = if x = y then 1 else -1 := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide
  exact hx (a i) (seqShift a τ i)

/-- Pattern multiplicity `N(p)` counting cyclic positions `i : Fin n` whose `l`-step window
matches `p : Fin l → ZMod 2`. -/
def patternCount {n : ℕ} (a : Fin n → ZMod 2) (l : ℕ) (p : Fin l → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin l, seqShift a (j : ℕ) i = p j).card

/-- Definitional equation for `patternCount`. -/
theorem patternCount_def {n : ℕ} (a : Fin n → ZMod 2) (l : ℕ) (p : Fin l → ZMod 2) :
    patternCount a l p =
      (Finset.univ.filter fun i : Fin n ↦ ∀ j : Fin l, seqShift a (j : ℕ) i = p j).card := by
  rfl

/-- Pattern counts are invariant under cyclic shifting of the sequence. -/
@[simp, grind =]
theorem patternCount_seqShift {n : ℕ} (a : Fin n → ZMod 2) (s l : ℕ) (p : Fin l → ZMod 2) :
    patternCount (seqShift a s) l p = patternCount a l p := by
  classical
  simp only [patternCount_def, Finset.card_filter]
  refine Fintype.sum_equiv (finShiftPerm n s) _ _ fun i ↦ ?_
  congr 1
  refine propext (forall_congr' fun j ↦ ?_)
  rw [seqShift_finShiftPerm]

end ClassicalAndPatterns

/-! ### Section 2 block types `[α, β; l]`, `N(α, β; l)`, and `g(M)` -/

section BlockTypes

/-- The `2 × (l + 2)` binary block matrix of type `[α, β; l]` with first column `(α, 1 - α)ᵀ`,
interior constant columns `(γ c, γ c)ᵀ` at column `c + 1` (`c : Fin l`), and last column
`(β, 1 - β)ᵀ`. -/
def typeBlockMatrix (α β : ZMod 2) {l : ℕ} (γ : Fin l → ZMod 2) :
    Matrix (Fin 2) (Fin (l + 2)) (ZMod 2) :=
  Matrix.of fun r c ↦
    if hc0 : c.val = 0 then
      if r = 0 then α else 1 - α
    else if hc1 : c.val = l + 1 then
      if r = 0 then β else 1 - β
    else
      γ ⟨c.val - 1, by have hlt := c.isLt; omega⟩

/-- Definitional equation for `typeBlockMatrix`. -/
theorem typeBlockMatrix_def (α β : ZMod 2) {l : ℕ} (γ : Fin l → ZMod 2) :
    typeBlockMatrix α β γ =
      Matrix.of fun (r : Fin 2) (c : Fin (l + 2)) ↦
        if hc0 : c.val = 0 then
          if r = 0 then α else 1 - α
        else if hc1 : c.val = l + 1 then
          if r = 0 then β else 1 - β
        else
          γ ⟨c.val - 1, by have hlt := c.isLt; omega⟩ := by rfl

/-- Top-left entry `(0, 0)` of `typeBlockMatrix α β γ` is `α`. -/
@[simp]
theorem typeBlockMatrix_zero_zero (α β : ZMod 2) {l : ℕ} (γ : Fin l → ZMod 2) :
    typeBlockMatrix α β γ 0 0 = α := by
  simp [typeBlockMatrix_def]

/-- Bottom-left entry `(1, 0)` of `typeBlockMatrix α β γ` is `1 - α`. -/
@[simp]
theorem typeBlockMatrix_one_zero (α β : ZMod 2) {l : ℕ} (γ : Fin l → ZMod 2) :
    typeBlockMatrix α β γ 1 0 = 1 - α := by
  simp [typeBlockMatrix_def]

/-- Top-right entry `(0, l + 1)` of `typeBlockMatrix α β γ` is `β`. -/
@[simp]
theorem typeBlockMatrix_zero_last (α β : ZMod 2) {l : ℕ} (γ : Fin l → ZMod 2) :
    typeBlockMatrix α β γ 0 (Fin.last (l + 1)) = β := by
  simp [typeBlockMatrix_def]

/-- Bottom-right entry `(1, l + 1)` of `typeBlockMatrix α β γ` is `1 - β`. -/
@[simp]
theorem typeBlockMatrix_one_last (α β : ZMod 2) {l : ℕ} (γ : Fin l → ZMod 2) :
    typeBlockMatrix α β γ 1 (Fin.last (l + 1)) = 1 - β := by
  simp [typeBlockMatrix_def]

/-- Interior entry `(r, c + 1)` of `typeBlockMatrix α β γ` equals `γ c`. -/
@[simp]
theorem typeBlockMatrix_castSucc_succ (α β : ZMod 2) {l : ℕ} (γ : Fin l → ZMod 2)
    (r : Fin 2) (c : Fin l) :
    typeBlockMatrix α β γ r c.castSucc.succ = γ c := by
  have hc0 : (c.castSucc.succ : Fin (l + 2)).val ≠ 0 := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  have hc1 : (c.castSucc.succ : Fin (l + 2)).val ≠ l + 1 := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [typeBlockMatrix_def, Matrix.of_apply, dite_eq_right hc0, dite_eq_right hc1]
  congr 1

/-- Predicate expressing that a `2 × (l + 2)` binary matrix `M` has type `[α, β; l]`. -/
def IsTypeBlock (α β : ZMod 2) (l : ℕ) (M : Matrix (Fin 2) (Fin (l + 2)) (ZMod 2)) : Prop :=
  ∃ γ : Fin l → ZMod 2, M = typeBlockMatrix α β γ

/-- Definitional equation for `IsTypeBlock`. -/
theorem isTypeBlock_def (α β : ZMod 2) (l : ℕ) (M : Matrix (Fin 2) (Fin (l + 2)) (ZMod 2)) :
    IsTypeBlock α β l M = (∃ γ : Fin l → ZMod 2, M = typeBlockMatrix α β γ) := by rfl

private lemma fin_two_eq_zero_or_one (r : Fin 2) : r = 0 ∨ r = 1 := by
  rcases r with ⟨r, hr⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hr) with rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Fin.ext rfl)

/-- Explicit coordinate characterization of `IsTypeBlock α β l M`. -/
@[simp, grind =]
theorem isTypeBlock_iff {α β : ZMod 2} {l : ℕ}
    {M : Matrix (Fin 2) (Fin (l + 2)) (ZMod 2)} :
    IsTypeBlock α β l M ↔
      M 0 0 = α ∧ M 1 0 = 1 - α ∧
        M 0 (Fin.last (l + 1)) = β ∧ M 1 (Fin.last (l + 1)) = 1 - β ∧
          ∀ c : Fin l, M 0 c.castSucc.succ = M 1 c.castSucc.succ := by
  constructor
  · rintro ⟨γ, rfl⟩
    refine ⟨by simp, by simp, by simp, by simp, fun c ↦ by simp⟩
  · rintro ⟨h00, h10, h01, h11, hmid⟩
    refine ⟨fun c ↦ M 0 c.castSucc.succ, ?_⟩
    ext r c
    rcases fin_two_eq_zero_or_one r with rfl | rfl
    · by_cases hc0 : c.val = 0
      · have hceq : c = 0 := Fin.ext hc0
        subst hceq
        simpa using h00
      · by_cases hc1 : c.val = l + 1
        · have hceq : c = Fin.last (l + 1) := Fin.ext hc1
          subst hceq
          simpa using h01
        · let c' : Fin l := ⟨c.val - 1, by have := c.isLt; omega⟩
          have hceq : c = c'.castSucc.succ := Fin.ext (by
            simp only [Fin.val_succ, Fin.val_castSucc, c']
            omega)
          rw [hceq, typeBlockMatrix_castSucc_succ]
    · by_cases hc0 : c.val = 0
      · have hceq : c = 0 := Fin.ext hc0
        subst hceq
        simpa using h10
      · by_cases hc1 : c.val = l + 1
        · have hceq : c = Fin.last (l + 1) := Fin.ext hc1
          subst hceq
          simpa using h11
        · let c' : Fin l := ⟨c.val - 1, by have := c.isLt; omega⟩
          have hceq : c = c'.castSucc.succ := Fin.ext (by
            simp only [Fin.val_succ, Fin.val_castSucc, c']
            omega)
          rw [hceq, typeBlockMatrix_castSucc_succ]
          exact (hmid c').symm

/-- Decidability of `IsTypeBlock α β l M`. -/
instance instDecidableIsTypeBlock (α β : ZMod 2) (l : ℕ)
    (M : Matrix (Fin 2) (Fin (l + 2)) (ZMod 2)) :
    Decidable (IsTypeBlock α β l M) :=
  decidable_of_iff' _ isTypeBlock_iff

/-- The `2 × (l + 2)` cyclic window matrix starting at index `t : Fin n` formed by rows
`a` and `b`. -/
def seqPairWindow {n : ℕ} (a b : Fin n → ZMod 2) (l : ℕ) (t : Fin n) :
    Matrix (Fin 2) (Fin (l + 2)) (ZMod 2) :=
  Matrix.of fun r c ↦ if r = 0 then seqShift a (c : ℕ) t else seqShift b (c : ℕ) t

/-- Definitional equation for `seqPairWindow`. -/
theorem seqPairWindow_def {n : ℕ} (a b : Fin n → ZMod 2) (l : ℕ) (t : Fin n) :
    seqPairWindow a b l t =
      Matrix.of fun (r : Fin 2) (c : Fin (l + 2)) ↦
        if r = 0 then seqShift a (c : ℕ) t else seqShift b (c : ℕ) t := by rfl

/-- Top-row entry of `seqPairWindow a b l t`. -/
@[simp, grind =]
theorem seqPairWindow_apply_zero {n : ℕ} (a b : Fin n → ZMod 2) (l : ℕ) (t : Fin n)
    (c : Fin (l + 2)) :
    seqPairWindow a b l t 0 c = seqShift a (c : ℕ) t := by rfl

/-- Bottom-row entry of `seqPairWindow a b l t`. -/
@[simp, grind =]
theorem seqPairWindow_apply_one {n : ℕ} (a b : Fin n → ZMod 2) (l : ℕ) (t : Fin n)
    (c : Fin (l + 2)) :
    seqPairWindow a b l t 1 c = seqShift b (c : ℕ) t := by
  simp [seqPairWindow_def]

/-- Window matrices of simultaneously shifted sequences match windows at the shifted index. -/
theorem seqPairWindow_seqShift {n : ℕ} (a b : Fin n → ZMod 2) (s l : ℕ) (t : Fin n) :
    seqPairWindow (seqShift a s) (seqShift b s) l t =
      seqPairWindow a b l (finShiftPerm n s t) := by
  ext r c
  rcases fin_two_eq_zero_or_one r with rfl | rfl
  · rw [seqPairWindow_apply_zero, seqPairWindow_apply_zero, seqShift_finShiftPerm]
  · rw [seqPairWindow_apply_one, seqPairWindow_apply_one, seqShift_finShiftPerm]

/-- Block-type multiplicity `N(α, β; l)` counting indices `t : Fin n` where
`seqPairWindow a b l t` has type `[α, β; l]`. -/
def blockTypeCount {n : ℕ} (a b : Fin n → ZMod 2) (α β : ZMod 2) (l : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ IsTypeBlock α β l (seqPairWindow a b l t)).card

/-- Definitional equation for `blockTypeCount`. -/
theorem blockTypeCount_def {n : ℕ} (a b : Fin n → ZMod 2) (α β : ZMod 2) (l : ℕ) :
    blockTypeCount a b α β l =
      (Finset.univ.filter fun t : Fin n ↦ IsTypeBlock α β l (seqPairWindow a b l t)).card := by
  rfl

/-- `blockTypeCount` is invariant under simultaneous cyclic shifting of `a` and `b`. -/
@[simp, grind =]
theorem blockTypeCount_seqShift {n : ℕ} (a b : Fin n → ZMod 2) (α β : ZMod 2) (l s : ℕ) :
    blockTypeCount (seqShift a s) (seqShift b s) α β l = blockTypeCount a b α β l := by
  classical
  simp only [blockTypeCount_def, Finset.card_filter]
  refine Fintype.sum_equiv (finShiftPerm n s) _ _ fun t ↦ ?_
  rw [seqPairWindow_seqShift]

/-- Weighted block-type count sum
`∑ l < n, l * (N(0, 0; l) + N(0, 1; l)) + ∑ l < n, (N(1, 0; l) + N(1, 1; l))` for length-`n`
binary sequences `a` and `b`. -/
def pairG {n : ℕ} (a b : Fin n → ZMod 2) : ℕ :=
  (∑ l ∈ Finset.range n, l * (blockTypeCount a b 0 0 l + blockTypeCount a b 0 1 l)) +
    ∑ l ∈ Finset.range n, (blockTypeCount a b 1 0 l + blockTypeCount a b 1 1 l)

/-- Definitional equation for `pairG`. -/
theorem pairG_def {n : ℕ} (a b : Fin n → ZMod 2) :
    pairG a b =
      (∑ l ∈ Finset.range n, l * (blockTypeCount a b 0 0 l + blockTypeCount a b 0 1 l)) +
        ∑ l ∈ Finset.range n, (blockTypeCount a b 1 0 l + blockTypeCount a b 1 1 l) := by rfl

/-- `pairG` is invariant under simultaneous cyclic shifting of `a` and `b`. -/
@[simp, grind =]
theorem pairG_seqShift {n : ℕ} (a b : Fin n → ZMod 2) (s : ℕ) :
    pairG (seqShift a s) (seqShift b s) = pairG a b := by
  simp [pairG_def]

end BlockTypes

/-! ### Canonical `InformationTheory.MSequence.ArithmeticCorrelation` bridge -/

section CanonicalArithmeticCorrelationBridge

/-- Periodic extension of a finite binary word `a : Fin n → ZMod 2` to `ℕ → ZMod 2`
(totalized to `0` when `n = 0`). -/
def periodicExtend {n : ℕ} (a : Fin n → ZMod 2) : ℕ → ZMod 2 :=
  fun i ↦ if h : 0 < n then a ⟨i % n, Nat.mod_lt i h⟩ else 0

/-- Definitional equation for `periodicExtend`. -/
theorem periodicExtend_def {n : ℕ} (a : Fin n → ZMod 2) :
    periodicExtend a =
      fun i ↦ if h : 0 < n then a ⟨i % n, Nat.mod_lt i h⟩ else 0 := by rfl

/-- Evaluation of `periodicExtend a` on an index `i : Fin n`. -/
@[simp]
theorem periodicExtend_apply {n : ℕ} (a : Fin n → ZMod 2) (i : Fin n) :
    periodicExtend a i = a i := by
  rw [periodicExtend_def]
  dsimp only
  rw [dite_eq_left i.pos]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Evaluation of `periodicExtend a i` when `0 < n`. -/
theorem periodicExtend_apply_of_pos {n : ℕ} (hn : 0 < n) (a : Fin n → ZMod 2) (i : ℕ) :
    periodicExtend a i = a ⟨i % n, Nat.mod_lt i hn⟩ := by
  rw [periodicExtend_def]
  dsimp only
  rw [dite_eq_left hn]

/-- `periodicExtend a` is `n`-periodic for every `n : ℕ`. -/
theorem periodicExtend_periodic {n : ℕ} (a : Fin n → ZMod 2) :
    Function.Periodic (periodicExtend a) n := by
  intro i
  by_cases hn : 0 < n
  · rw [periodicExtend_apply_of_pos hn, periodicExtend_apply_of_pos hn]
    congr 1
    exact Fin.ext (Nat.add_mod_right i n)
  · have hn0 : n = 0 := by omega
    subst hn0
    rw [add_zero]

/-- Shifting `a : Fin n → ZMod 2` by `τ` corresponds to shifting `periodicExtend a` by `τ`. -/
theorem periodicExtend_seqShift {n : ℕ} (a : Fin n → ZMod 2) (τ i : ℕ) :
    periodicExtend (seqShift a τ) i = periodicExtend a (i + τ) := by
  by_cases hn : 0 < n
  · rw [periodicExtend_apply_of_pos hn, periodicExtend_apply_of_pos hn, seqShift_apply]
    congr 1
    exact Fin.ext (Nat.mod_add_mod i n τ)
  · rw [periodicExtend_def, periodicExtend_def]
    dsimp only
    rw [dite_eq_right hn, dite_eq_right hn]

/-- `classicalAutocorr a τ` coincides with `InformationTheory.classicalAutocorrelation`
of the periodic extension `periodicExtend a`. -/
theorem classicalAutocorr_eq_classicalAutocorrelation {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    classicalAutocorr a τ =
      InformationTheory.classicalAutocorrelation (periodicExtend a) n τ := by
  rw [classicalAutocorr_eq_sum_ite, InformationTheory.classicalAutocorrelation_def,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← periodicExtend_seqShift, periodicExtend_apply, periodicExtend_apply]
  have hz : ∀ x y : ZMod 2,
      (if x = y then (1 : ℤ) else -1) = if x + y = 0 then 1 else -1 := by
    intro x y
    fin_cases x <;> fin_cases y <;> decide
  exact hz (a i) (seqShift a τ i)

/-- `arithAutocorr a τ` coincides with `InformationTheory.arithmeticAutocorrelation`
of the periodic extension `periodicExtend a`. -/
theorem arithAutocorr_eq_arithmeticAutocorrelation {n : ℕ} (a : Fin n → ZMod 2) (τ : ℕ) :
    arithAutocorr a τ =
      InformationTheory.arithmeticAutocorrelation (periodicExtend a) n τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hseq : seqShift a τ = a := Subsingleton.elim _ _
    rw [arithAutocorr_def, hseq, pairArithCorr_self,
      InformationTheory.arithmeticAutocorrelation_zero_period]
    rfl
  · have hper : Function.Periodic (periodicExtend a) n := periodicExtend_periodic a
    have hS : (∑ i ∈ Finset.range n, ((periodicExtend a i).val : ℤ) * 2 ^ i) =
        (binaryEval a : ℤ) := by
      rw [binaryEval_def, Finset.sum_range]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [periodicExtend_apply]
    have hSτ : (∑ i ∈ Finset.range n, ((periodicExtend a (i + τ)).val : ℤ) * 2 ^ i) =
        (binaryEval (seqShift a τ) : ℤ) := by
      simp_rw [← periodicExtend_seqShift a τ]
      rw [binaryEval_def, Finset.sum_range]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [periodicExtend_apply]
    rcases le_or_gt (binaryEval (seqShift a τ)) (binaryEval a) with hle | hlt
    · have hge : (∑ i ∈ Finset.range n, ((periodicExtend a (i + τ)).val : ℤ) * 2 ^ i) ≤
          ∑ i ∈ Finset.range n, ((periodicExtend a i).val : ℤ) * 2 ^ i := by
        rw [hS, hSτ]
        exact Int.ofNat_le.mpr hle
      rw [arithAutocorr_def, pairArithCorr_of_ge hle,
        InformationTheory.arithmeticAutocorrelation_eq_of_ge hn hper τ hge, hS, hSτ]
      have hsub : ((binaryEval a : ℤ) - binaryEval (seqShift a τ)).toNat =
          binaryEval a - binaryEval (seqShift a τ) := by
        omega
      rw [hsub]
    · have hlt' : (∑ i ∈ Finset.range n, ((periodicExtend a i).val : ℤ) * 2 ^ i) <
          ∑ i ∈ Finset.range n, ((periodicExtend a (i + τ)).val : ℤ) * 2 ^ i := by
        rw [hS, hSτ]
        exact Int.ofNat_lt.mpr hlt
      rw [arithAutocorr_def, pairArithCorr_of_lt hlt,
        InformationTheory.arithmeticAutocorrelation_eq_of_lt hn hper τ hlt', hS, hSτ]
      have hsub : ((binaryEval (seqShift a τ) : ℤ) - binaryEval a).toNat =
          binaryEval (seqShift a τ) - binaryEval a := by
        omega
      rw [hsub]

end CanonicalArithmeticCorrelationBridge

end Papers.arxiv_2211_16766
