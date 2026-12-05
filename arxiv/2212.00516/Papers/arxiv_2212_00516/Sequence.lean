module

public import PaperLib.Computability.AutomaticSequence.PeriodDoubling
public import PaperLib.RingTheory.LaurentSeries.ContinuedFraction
public import Mathlib.Data.Nat.PadicValNat

import PaperLib.Algebra.ContinuedFractions.Continuant
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import TauCeti.Computability.AutomaticSequence.Cobham
import TauCeti.Computability.AutomaticSequence.Kernel

/-!
# Derived Words, Ultimately Periodic Types, and Convergent Recurrences

This module formalizes the combinatorial sequence construction, type-$(l, d)$ classification,
$2$-automaticity, and continued-fraction convergent recurrence $(R)$ from the first part of
Alain Lasjaunias's note (`main.tex`, lines 29–96), using only
standard Lean axioms:

1. **Words $W_n$ and derived sequence $\mathbf{s}(\boldsymbol{\varepsilon})$** (`main.tex` L33–40):
   `wordSeq`, length $2^n - 1$, palindrome symmetry, prefix inclusion, middle-letter evaluation
   at index $2^{n-1} - 1$ (evaluating to $\varepsilon_{n-1}$ for $n \ge 1$), the $2$-adic valuation
   sequence `derivedSeq`, and dyadic recursions.
2. **Type $(l, d)$ and unconditional $2$-automaticity** (`main.tex` L50–54, L239–241): `IsTypeOf`,
   purely periodic and shifted characterizations, arithmetic-progression invariance, and finiteness
   of the $2$-kernel yielding `TauCeti.IsAutomatic 2 (derivedSeq ε)`.
3. **Basic illustrations and the $d = 1$ case** (`main.tex` L56–59, L71–72, L241): the $(2, 1)$ /
   $(3, 1)$ example `(a, b, a, c)^∞`, the $(0, 2)$ period-doubling coding `TauCeti.periodDoubling`,
   and eventual periodicity of period $2^l$ (hence $p$-automaticity for all $p \ge 2$) when $d = 1$.
4. **Convergents $(u_n, v_n)$, recurrence $(R)$, and $\varepsilon(n, i)$** (`main.tex` L76–95):
   identification of $(u_n, v_n)$ with Euler–Muir continuant transfer matrices of `wordSeq ε n`,
   the characteristic-$2$ recurrence $u_{n+1} = \varepsilon_n u_n^2$ and
   $v_{n+1} = \varepsilon_n u_n v_n + 1$, partial-fraction sum $v_n / u_n = \sum_{i=1}^n u_i^{-1}$,
   and iterated squaring weights `epsPow ε n i` preserving type $(l, d)$.
-/

public section

namespace Papers.arxiv_2212_00516

/-! ### Words $W_n$ and Derived Sequence $\mathbf{s}(\boldsymbol{\varepsilon})$ -/

section Words

variable {α : Type*}

/-- Recursive word sequence $W_0 = []$, $W_{n+1} = W_n \,\|\, [\varepsilon_n] \,\|\, W_n$. -/
def wordSeq (ε : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => wordSeq ε n ++ [ε n] ++ wordSeq ε n

/-- Defining equation for `wordSeq`. -/
theorem wordSeq_def (ε : ℕ → α) (n : ℕ) :
    wordSeq ε n =
      match n with
      | 0 => []
      | m + 1 => wordSeq ε m ++ [ε m] ++ wordSeq ε m := by
  cases n <;> rfl

/-- The zeroth word `wordSeq ε 0` is empty. -/
@[simp, grind =]
theorem wordSeq_zero (ε : ℕ → α) : wordSeq ε 0 = [] := by
  rfl

/-- Successor step `wordSeq ε (n + 1) = wordSeq ε n ++ [ε n] ++ wordSeq ε n`. -/
@[simp, grind =]
theorem wordSeq_succ (ε : ℕ → α) (n : ℕ) :
    wordSeq ε (n + 1) = wordSeq ε n ++ [ε n] ++ wordSeq ε n := by
  rfl

/-- Each word `wordSeq ε n` has length $2^n - 1$. -/
@[simp, grind =]
theorem wordSeq_length (ε : ℕ → α) (n : ℕ) : (wordSeq ε n).length = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [wordSeq_succ, List.length_append, List.length_append, ih, List.length_singleton,
      pow_succ']
    omega

/-- Every word `wordSeq ε n` is a palindrome. -/
@[simp, grind =]
theorem wordSeq_reverse (ε : ℕ → α) (n : ℕ) : (wordSeq ε n).reverse = wordSeq ε n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, List.append_assoc]

/-- Each word `wordSeq ε n` is a prefix of `wordSeq ε (n + 1)`. -/
theorem wordSeq_isPrefix (ε : ℕ → α) (n : ℕ) : wordSeq ε n <+: wordSeq ε (n + 1) :=
  ⟨[ε n] ++ wordSeq ε n, by simp [List.append_assoc]⟩

/-- For `n ≥ 1`, the middle letter of `wordSeq ε n` at index $2^{n-1} - 1$ is $\varepsilon_{n-1}$.
(Note: line 36 of the source writes $\varepsilon_n$ by an indexing slip, e.g.
$W_1 = [\varepsilon_0]$.) -/
theorem wordSeq_center (ε : ℕ → α) {n : ℕ} (hn : 1 ≤ n) :
    (wordSeq ε n)[2 ^ (n - 1) - 1]? = some (ε (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show m.succ - 1 = m by omega, wordSeq_succ, List.append_assoc, ← wordSeq_length ε m,
    List.getElem?_append_right le_rfl, Nat.sub_self, List.cons_append, List.getElem?_cons_zero]

/-- Derived infinite sequence $s(\varepsilon)_k = \varepsilon_{v_2(k+1)}$. -/
def derivedSeq (ε : ℕ → α) (k : ℕ) : α :=
  ε (padicValNat 2 (k + 1))

/-- Unapplied definitional equality for `derivedSeq`. -/
theorem derivedSeq_def (ε : ℕ → α) :
    derivedSeq ε = fun k ↦ ε (padicValNat 2 (k + 1)) := by
  rfl

/-- Pointwise evaluation formula for `derivedSeq`. -/
theorem derivedSeq_apply (ε : ℕ → α) (k : ℕ) :
    derivedSeq ε k = ε (padicValNat 2 (k + 1)) := by
  rfl

/-- At every even index `2 * k`, `derivedSeq ε (2 * k) = ε 0`. -/
@[simp, grind =]
theorem derivedSeq_two_mul (ε : ℕ → α) (k : ℕ) : derivedSeq ε (2 * k) = ε 0 := by
  rw [derivedSeq_apply, Nat.padicValNat_def,
    multiplicity_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * k + 1)]

/-- Evaluation of `derivedSeq ε` at `0`. -/
@[simp, grind =]
theorem derivedSeq_zero (ε : ℕ → α) : derivedSeq ε 0 = ε 0 := by
  simpa using derivedSeq_two_mul ε 0

/-- At every odd index `2 * k + 1`, `derivedSeq` shifts `ε` by one. -/
@[simp, grind =]
theorem derivedSeq_two_mul_add_one (ε : ℕ → α) (k : ℕ) :
    derivedSeq ε (2 * k + 1) = derivedSeq (fun i ↦ ε (i + 1)) k := by
  rw [derivedSeq_apply, derivedSeq_apply,
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega, Nat.padicValNat_def, Nat.padicValNat_def,
    multiplicity_base_mul one_lt_two (Nat.succ_ne_zero k)]

/-- Evaluation of `derivedSeq ε` at `1`. -/
@[simp, grind =]
theorem derivedSeq_one (ε : ℕ → α) : derivedSeq ε 1 = ε 1 := by
  simpa using derivedSeq_two_mul_add_one ε 0

/-- At index $2^m - 1$, `derivedSeq ε` evaluates to $\varepsilon_m$. -/
@[simp, grind =]
theorem derivedSeq_two_pow_sub_one (ε : ℕ → α) (m : ℕ) :
    derivedSeq ε (2 ^ m - 1) = ε m := by
  rw [derivedSeq_apply, Nat.sub_add_cancel Nat.one_le_two_pow, Nat.padicValNat_def,
    multiplicity_base_pow one_lt_two m]

/-- Dyadic block invariance: `derivedSeq ε (2 ^ n + r) = derivedSeq ε r` for `r < 2 ^ n - 1`. -/
theorem derivedSeq_two_pow_add (ε : ℕ → α) {n r : ℕ} (hr : r < 2 ^ n - 1) :
    derivedSeq ε (2 ^ n + r) = derivedSeq ε r := by
  induction n generalizing ε r with
  | zero => simp at hr
  | succ n ih =>
    rcases Nat.mod_two_eq_zero_or_one r with hmod | hmod
    · have hr0 : r = 2 * (r / 2) := by omega
      have hsum : 2 ^ (n + 1) + r = 2 * (2 ^ n + r / 2) := by
        rw [pow_succ']
        omega
      rw [hsum, derivedSeq_two_mul]
      conv_rhs => rw [hr0, derivedSeq_two_mul]
    · have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hq : r / 2 < 2 ^ n - 1 := by
        rw [pow_succ'] at hr
        omega
      have hr1 : r = 2 * (r / 2) + 1 := by omega
      have hsum : 2 ^ (n + 1) + r = 2 * (2 ^ n + r / 2) + 1 := by
        rw [pow_succ']
        omega
      rw [hsum, derivedSeq_two_mul_add_one, ih _ hq]
      conv_rhs => rw [hr1, derivedSeq_two_mul_add_one]

/-- Each word `wordSeq ε n` is the prefix of length $2^n - 1$ of `derivedSeq ε`. -/
theorem wordSeq_eq_map_range (ε : ℕ → α) (n : ℕ) :
    wordSeq ε n = (List.range (2 ^ n - 1)).map (derivedSeq ε) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsplit : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by
      rw [pow_succ']
      omega
    have hpow : 2 ^ n = (2 ^ n - 1) + 1 := by omega
    rw [wordSeq_succ, ih, hsplit, List.range_add, List.map_append, hpow, List.range_succ,
      List.map_append, List.map_singleton, derivedSeq_two_pow_sub_one, List.map_map]
    congr 1
    refine List.map_congr_left fun r hr ↦ ?_
    rw [Function.comp_apply, ← hpow]
    exact (derivedSeq_two_pow_add ε (List.mem_range.mp hr)).symm

/-- For `k < 2 ^ n - 1`, the `k`-th letter of `wordSeq ε n` is `derivedSeq ε k`. -/
theorem wordSeq_getElem? (ε : ℕ → α) {n k : ℕ} (hk : k < 2 ^ n - 1) :
    (wordSeq ε n)[k]? = some (derivedSeq ε k) := by
  rw [wordSeq_eq_map_range, List.getElem?_map, List.getElem?_range hk, Option.map_some]

end Words

/-! ### Type $(l, d)$ and $2$-Automaticity -/

section TypeAndAutomaticity

variable {α : Type*}

/-- A sequence `ε : ℕ → α` is of **type `(l, d)`** when `1 ≤ d` and `ε (n + d) = ε n` for all
`n ≥ l`. -/
def IsTypeOf (ε : ℕ → α) (l d : ℕ) : Prop :=
  1 ≤ d ∧ ∀ n, l ≤ n → ε (n + d) = ε n

/-- Definitional unfolding for `IsTypeOf`. -/
theorem isTypeOf_def (ε : ℕ → α) (l d : ℕ) :
    IsTypeOf ε l d ↔ 1 ≤ d ∧ ∀ n, l ≤ n → ε (n + d) = ε n :=
  Iff.rfl

/-- Purely periodic characterization (`l = 0`). -/
theorem isTypeOf_zero_iff (ε : ℕ → α) (d : ℕ) :
    IsTypeOf ε 0 d ↔ 1 ≤ d ∧ ∀ n, ε (n + d) = ε n := by
  simp [isTypeOf_def]

/-- Shifted periodic tail characterization (`l > 0` or general `l`). -/
theorem isTypeOf_pos_iff (ε : ℕ → α) (l d : ℕ) :
    IsTypeOf ε l d ↔ 1 ≤ d ∧ ∀ n, ε (l + n + d) = ε (l + n) := by
  simp only [isTypeOf_def, and_congr_right_iff]
  intro _
  refine ⟨fun h n ↦ by simpa [Nat.add_assoc] using h (l + n) (Nat.le_add_right l n), ?_⟩
  intro h n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_assoc] using h k

/-- Periodicity across multiples of `d`: `ε (n + m * d) = ε n` for `n ≥ l`. -/
theorem isTypeOf_add_mul {ε : ℕ → α} {l d : ℕ} (h : IsTypeOf ε l d) {n : ℕ} (m : ℕ)
    (hn : l ≤ n) : ε (n + m * d) = ε n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_mul, one_mul, ← Nat.add_assoc, h.2 (n + m * d) (hn.trans (Nat.le_add_right _ _)),
      ih]

/-- Shifting an ultimately periodic sequence preserves its period and reduces the prefix length. -/
theorem isTypeOf_shift {ε : ℕ → α} {l d : ℕ} (h : IsTypeOf ε l d) (e : ℕ) :
    IsTypeOf (fun n ↦ ε (n + e)) (l - e) d := by
  refine ⟨h.1, fun n hn ↦ ?_⟩
  dsimp only
  rw [show n + d + e = n + e + d by omega]
  exact h.2 (n + e) (by omega)

/-- If `ε` has type `(l, d)`, then `derivedSeq ε` is `2`-automatic (its `2`-kernel has at most
`2 * (l + d)` elements). -/
theorem derivedSeq_isAutomatic_two {ε : ℕ → α} {l d : ℕ} (h : IsTypeOf ε l d) :
    TauCeti.IsAutomatic 2 (derivedSeq ε) := by
  let S : Set (ℕ → α) :=
    Set.range (fun i : Fin (l + d) ↦ fun _ : ℕ ↦ ε i) ∪
      Set.range (fun e : Fin (l + d) ↦ derivedSeq (fun n ↦ ε (n + e)))
  have hpos : 0 < l + d := Nat.lt_of_lt_of_le h.1 (Nat.le_add_left d l)
  have hmem : derivedSeq ε ∈ S := by
    refine Or.inr ⟨⟨0, hpos⟩, ?_⟩
    simp
  have hclosed : ∀ b ∈ S, ∀ δ < 2, (fun n ↦ b (2 * n + δ)) ∈ S := by
    rintro b (⟨i, rfl⟩ | ⟨e, rfl⟩) δ hδ
    · exact Or.inl ⟨i, rfl⟩
    · rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl
      · refine Or.inl ⟨e, funext fun n ↦ ?_⟩
        simp [derivedSeq_two_mul]
      · by_cases he : (e : ℕ) + 1 < l + d
        · refine Or.inr ⟨⟨(e : ℕ) + 1, he⟩, funext fun n ↦ ?_⟩
          dsimp only
          rw [derivedSeq_two_mul_add_one]
          congr 1
          ext m
          exact congrArg ε (by omega)
        · have hl_lt : l < l + d := Nat.lt_add_of_pos_right h.1
          have he_eq : (e : ℕ) + 1 = l + d := by omega
          refine Or.inr ⟨⟨l, hl_lt⟩, funext fun n ↦ ?_⟩
          dsimp only
          rw [derivedSeq_two_mul_add_one]
          congr 1
          ext m
          rw [show m + 1 + (e : ℕ) = (m + l) + d by omega, h.2 (m + l) (Nat.le_add_left l m)]
  have hfin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  exact TauCeti.isAutomatic_of_finite_kernel le_rfl
    (hfin.subset (TauCeti.kernel_subset_of_mem_of_forall hmem hclosed))

end TypeAndAutomaticity

/-! ### Basic Illustrations and the $d = 1$ Case -/

section Illustrations

variable {α : Type*}

/-- First illustration from `main.tex` L57: the sequence $a, b, (c)^\infty$. -/
def caseOneSeq (a b c : α) : ℕ → α :=
  fun n ↦ if n = 0 then a else if n = 1 then b else c

/-- Definitional formula for `caseOneSeq`. -/
theorem caseOneSeq_def (a b c : α) :
    caseOneSeq a b c = fun n ↦ if n = 0 then a else if n = 1 then b else c := by
  rfl

/-- Evaluation of `caseOneSeq` at `0`. -/
@[simp, grind =]
theorem caseOneSeq_zero (a b c : α) : caseOneSeq a b c 0 = a := by
  rfl

/-- Evaluation of `caseOneSeq` at `1`. -/
@[simp, grind =]
theorem caseOneSeq_one (a b c : α) : caseOneSeq a b c 1 = b := by
  rfl

/-- Evaluation of `caseOneSeq` at `n ≥ 2`. -/
@[simp, grind =]
theorem caseOneSeq_of_two_le (a b c : α) {n : ℕ} (hn : 2 ≤ n) : caseOneSeq a b c n = c := by
  rw [caseOneSeq_def]
  dsimp only
  rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- `caseOneSeq a b c` is of type `(2, 1)` and of type `(3, 1)`. -/
theorem isTypeOf_caseOneSeq (a b c : α) :
    IsTypeOf (caseOneSeq a b c) 2 1 ∧ IsTypeOf (caseOneSeq a b c) 3 1 := by
  refine ⟨⟨le_rfl, fun n hn ↦ ?_⟩, ⟨le_rfl, fun n hn ↦ ?_⟩⟩
  · rw [caseOneSeq_of_two_le a b c (by omega), caseOneSeq_of_two_le a b c hn]
  · rw [caseOneSeq_of_two_le a b c (by omega), caseOneSeq_of_two_le a b c (by omega)]

/-- The derived sequence of `caseOneSeq a b c` is the periodic word `(a, b, a, c)^∞`. -/
theorem derivedSeq_caseOneSeq (a b c : α) (k : ℕ) :
    derivedSeq (caseOneSeq a b c) k =
      if k % 4 = 0 then a else if k % 4 = 1 then b else if k % 4 = 2 then a else c := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · have hndvd : ¬ 2 ∣ k + 1 := by omega
    rw [derivedSeq_apply, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
    simp [h0]
  · have hk : k + 1 = 2 * (2 * (k / 4) + 1) := by omega
    have hndvd : ¬ 2 ∣ 2 * (k / 4) + 1 := by omega
    rw [derivedSeq_apply, hk, Nat.padicValNat_def,
      multiplicity_base_mul one_lt_two (by omega : 2 * (k / 4) + 1 ≠ 0),
      multiplicity_eq_zero_of_not_dvd hndvd, zero_add]
    simp [h1]
  · have hndvd : ¬ 2 ∣ k + 1 := by omega
    rw [derivedSeq_apply, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd]
    simp [h2]
  · have hk : k + 1 = 2 * (2 * (k / 4 + 1)) := by omega
    have hval : 2 ≤ padicValNat 2 (k + 1) := by
      rw [hk, Nat.padicValNat_def,
        multiplicity_base_mul one_lt_two (by omega : 2 * (k / 4 + 1) ≠ 0),
        multiplicity_base_mul one_lt_two (Nat.succ_ne_zero _)]
      omega
    rw [derivedSeq_apply, caseOneSeq_of_two_le a b c hval]
    simp [h3]

/-- `derivedSeq (caseOneSeq a b c)` is purely periodic with period `4`. -/
theorem derivedSeq_caseOneSeq_periodic (a b c : α) (k : ℕ) :
    derivedSeq (caseOneSeq a b c) (k + 4) = derivedSeq (caseOneSeq a b c) k := by
  simp [derivedSeq_caseOneSeq]

/-- Second illustration from `main.tex` L58: the alternating sequence `(a, b)^∞`. -/
def caseTwoSeq (a b : α) : ℕ → α :=
  fun n ↦ if n % 2 = 0 then a else b

/-- Definitional formula for `caseTwoSeq`. -/
theorem caseTwoSeq_def (a b : α) :
    caseTwoSeq a b = fun n ↦ if n % 2 = 0 then a else b := by
  rfl

/-- Pointwise evaluation formula for `caseTwoSeq`. -/
theorem caseTwoSeq_apply (a b : α) (n : ℕ) :
    caseTwoSeq a b n = if n % 2 = 0 then a else b := by
  rfl

/-- Evaluation of `caseTwoSeq` at `0`. -/
@[simp, grind =]
theorem caseTwoSeq_zero (a b : α) : caseTwoSeq a b 0 = a := by
  rfl

/-- Evaluation of `caseTwoSeq` at `1`. -/
@[simp, grind =]
theorem caseTwoSeq_one (a b : α) : caseTwoSeq a b 1 = b := by
  rfl

/-- `(a, b)^∞` is purely periodic of type `(0, 2)`. -/
theorem isTypeOf_caseTwoSeq (a b : α) : IsTypeOf (caseTwoSeq a b) 0 2 := by
  refine ⟨by decide, fun n _ ↦ ?_⟩
  simp [caseTwoSeq_apply]

/-- `derivedSeq (caseTwoSeq a b)` coincides with the period-doubling coding on `{a, b}`. -/
theorem derivedSeq_caseTwoSeq (a b : α) (k : ℕ) :
    derivedSeq (caseTwoSeq a b) k = if TauCeti.periodDoubling k then b else a := by
  rw [derivedSeq_apply, caseTwoSeq_apply, TauCeti.periodDoubling_def]
  rcases Nat.mod_two_eq_zero_or_one (padicValNat 2 (k + 1)) with hmod | hmod <;> simp [hmod]

/-- The period-doubling coding `derivedSeq (caseTwoSeq a b)` is `2`-automatic. -/
theorem isAutomatic_derivedSeq_caseTwoSeq (a b : α) :
    TauCeti.IsAutomatic 2 (derivedSeq (caseTwoSeq a b)) :=
  derivedSeq_isAutomatic_two (isTypeOf_caseTwoSeq a b)

/-- When `d = 1` (`ε` is ultimately constant of type `(l, 1)`), `derivedSeq ε` is purely periodic
with period `2 ^ l`. -/
theorem derivedSeq_periodic_of_type_one {ε : ℕ → α} {l : ℕ} (h : IsTypeOf ε l 1) (k : ℕ) :
    derivedSeq ε (k + 2 ^ l) = derivedSeq ε k := by
  induction l generalizing ε k with
  | zero =>
    rw [pow_zero, derivedSeq_apply, derivedSeq_apply]
    have hconst : ∀ n, ε n = ε 0 := fun n ↦ by
      simpa using isTypeOf_add_mul h n (Nat.zero_le 0)
    rw [hconst (padicValNat 2 (k + 1 + 1)), hconst (padicValNat 2 (k + 1))]
  | succ l ih =>
    have hshift : IsTypeOf (fun i ↦ ε (i + 1)) l 1 := by simpa using isTypeOf_shift h 1
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [show 2 * m + 2 ^ (l + 1) = 2 * (m + 2 ^ l) by rw [pow_succ']; omega,
        derivedSeq_two_mul, derivedSeq_two_mul]
    · rw [show 2 * m + 1 + 2 ^ (l + 1) = 2 * (m + 2 ^ l) + 1 by rw [pow_succ']; omega,
        derivedSeq_two_mul_add_one, derivedSeq_two_mul_add_one]
      exact ih hshift m

/-- For `d = 1`, `derivedSeq ε` is `p`-automatic in every base `p ≥ 2` (`main.tex` L241). -/
theorem derivedSeq_isAutomatic_of_type_one {ε : ℕ → α} {l p : ℕ} [NeZero p]
    (h : IsTypeOf ε l 1) (hp : 2 ≤ p) : TauCeti.IsAutomatic p (derivedSeq ε) := by
  obtain ⟨q, hqp, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have : NeZero q := ⟨hq.ne_zero⟩
  have hq2 : 2 ≤ q := by omega
  have hind : ∀ m n, 0 < m → 0 < n → p ^ m ≠ q ^ n := by
    intro m n hm hn hpq
    have hdvd : q ∣ p ^ m := by
      rw [hpq]
      exact dvd_pow_self q hn.ne'
    have hle : q ≤ p := Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow hdvd)
    omega
  exact ((TauCeti.isAutomatic_and_isAutomatic_iff hp hq2 hind).mpr
    ⟨0, 2 ^ l, Nat.two_pow_pos l, fun t _ ↦ derivedSeq_periodic_of_type_one h t⟩).1

end Illustrations

/-! ### Convergents $(u_n, v_n)$, Recurrence $(R)$, and $\varepsilon(n, i)$ -/

section Convergents

section FieldBase

variable {K : Type*} [Field K]

/-- Subsequence of convergent numerators $u_n = x_{2^n - 1}$ (`uSeq ε 0 = 1`, and for $n \ge 1$,
the numerator of $[s_0, \dots, s_{2^n - 2}]$). -/
noncomputable def uSeq (ε : ℕ → Polynomial K) (n : ℕ) : Polynomial K :=
  if n = 0 then 1 else LaurentSeries.cfNum (derivedSeq ε) (2 ^ n - 2)

/-- Subsequence of convergent denominators $v_n = y_{2^n - 1}$ (`vSeq ε 0 = 0`, and for $n \ge 1$,
the denominator of $[s_0, \dots, s_{2^n - 2}]$). -/
noncomputable def vSeq (ε : ℕ → Polynomial K) (n : ℕ) : Polynomial K :=
  if n = 0 then 0 else LaurentSeries.cfDen (derivedSeq ε) (2 ^ n - 2)

/-- Definitional formula for `uSeq`. -/
theorem uSeq_def (ε : ℕ → Polynomial K) (n : ℕ) :
    uSeq ε n = if n = 0 then 1 else LaurentSeries.cfNum (derivedSeq ε) (2 ^ n - 2) := by
  rfl

/-- Definitional formula for `vSeq`. -/
theorem vSeq_def (ε : ℕ → Polynomial K) (n : ℕ) :
    vSeq ε n = if n = 0 then 0 else LaurentSeries.cfDen (derivedSeq ε) (2 ^ n - 2) := by
  rfl

/-- Base value `uSeq ε 0 = 1`. -/
@[simp, grind =]
theorem uSeq_zero (ε : ℕ → Polynomial K) : uSeq ε 0 = 1 := by
  rfl

/-- Base value `vSeq ε 0 = 0`. -/
@[simp, grind =]
theorem vSeq_zero (ε : ℕ → Polynomial K) : vSeq ε 0 = 0 := by
  rfl

/-- Positive-index formula for `uSeq`. -/
theorem uSeq_of_pos (ε : ℕ → Polynomial K) {n : ℕ} (hn : 1 ≤ n) :
    uSeq ε n = LaurentSeries.cfNum (derivedSeq ε) (2 ^ n - 2) := by
  rw [uSeq_def, ite_eq_right_iff.mpr (by omega)]

/-- Positive-index formula for `vSeq`. -/
theorem vSeq_of_pos (ε : ℕ → Polynomial K) {n : ℕ} (hn : 1 ≤ n) :
    vSeq ε n = LaurentSeries.cfDen (derivedSeq ε) (2 ^ n - 2) := by
  rw [vSeq_def, ite_eq_right_iff.mpr (by omega)]

/-- Initial convergent numerator `u_1 = ε_0`. -/
@[simp, grind =]
theorem uSeq_one (ε : ℕ → Polynomial K) : uSeq ε 1 = ε 0 := by
  simp [uSeq_of_pos ε le_rfl]

/-- Initial convergent denominator `v_1 = 1`. -/
@[simp, grind =]
theorem vSeq_one (ε : ℕ → Polynomial K) : vSeq ε 1 = 1 := by
  simp [vSeq_of_pos ε le_rfl]

/-- Unsimplified continued-fraction formula for `u_2` (`main.tex` L77):
`u_2 = s_0 * s_1 * s_2 + s_0 + s_2`. -/
theorem uSeq_two_cf (ε : ℕ → Polynomial K) :
    uSeq ε 2 =
      derivedSeq ε 0 * derivedSeq ε 1 * derivedSeq ε 2 + derivedSeq ε 0 + derivedSeq ε 2 := by
  rw [uSeq_of_pos ε (by omega), show (2 ^ 2 - 2 : ℕ) = 2 by decide,
    LaurentSeries.cfNum_add_two, LaurentSeries.cfNum_one, LaurentSeries.cfNum_zero]
  ring

/-- Continued-fraction formula for `v_2` (`main.tex` L77): `v_2 = s_1 * s_2 + 1`. -/
theorem vSeq_two_cf (ε : ℕ → Polynomial K) :
    vSeq ε 2 = derivedSeq ε 1 * derivedSeq ε 2 + 1 := by
  rw [vSeq_of_pos ε (by omega), show (2 ^ 2 - 2 : ℕ) = 2 by decide,
    LaurentSeries.cfDen_add_two, LaurentSeries.cfDen_one, LaurentSeries.cfDen_zero]
  ring

/-- Explicit formula `v_2 = ε_0 * ε_1 + 1`. -/
@[simp, grind =]
theorem vSeq_two (ε : ℕ → Polynomial K) : vSeq ε 2 = ε 0 * ε 1 + 1 := by
  rw [vSeq_two_cf, derivedSeq_one, show (2 : ℕ) = 2 * 1 by decide, derivedSeq_two_mul]
  ring

private lemma cfStepMat_eq_simpStepMatrix (p : Polynomial K) :
    LaurentSeries.cfStepMat p = GenContFract.simpStepMatrix p := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp

private lemma cfMat_eq_continuantMatrix (a : ℕ → Polynomial K) (m : ℕ) :
    LaurentSeries.cfMat a m = GenContFract.continuantMatrix ((List.range (m + 1)).map a) := by
  induction m with
  | zero =>
    simp [cfStepMat_eq_simpStepMatrix]
  | succ m ih =>
    rw [LaurentSeries.cfMat_succ, ih, cfStepMat_eq_simpStepMatrix,
      ← GenContFract.continuantMatrix_singleton, ← GenContFract.continuantMatrix_append,
      ← List.map_singleton, ← List.map_append, ← List.range_succ]

private lemma cfMat_two_pow_sub_two (ε : ℕ → Polynomial K) {n : ℕ} (hn : 1 ≤ n) :
    LaurentSeries.cfMat (derivedSeq ε) (2 ^ n - 2) =
      GenContFract.continuantMatrix (wordSeq ε n) := by
  have hpow : 2 ≤ 2 ^ n := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  rw [cfMat_eq_continuantMatrix, show 2 ^ n - 2 + 1 = 2 ^ n - 1 by omega, wordSeq_eq_map_range]

end FieldBase

section CharTwo

variable {K : Type*} [Field K] [CharP K 2]

/-- In characteristic `2`, `u_2 = ε_0 ^ 2 * ε_1`. -/
@[simp, grind =]
theorem uSeq_two (ε : ℕ → Polynomial K) : uSeq ε 2 = ε 0 ^ 2 * ε 1 := by
  rw [uSeq_two_cf, derivedSeq_zero, derivedSeq_one, show (2 : ℕ) = 2 * 1 by decide,
    derivedSeq_two_mul]
  have h2 : (2 : Polynomial K) = 0 := CharP.cast_eq_zero (Polynomial K) 2
  calc
    ε 0 * ε 1 * ε 0 + ε 0 + ε 0 = ε 0 ^ 2 * ε 1 + 2 * ε 0 := by ring
    _ = ε 0 ^ 2 * ε 1 := by rw [h2, zero_mul, add_zero]

private lemma continuantMatrix_wordSeq_symm_det (ε : ℕ → Polynomial K) {n : ℕ} (hn : 1 ≤ n) :
    GenContFract.continuantMatrix (wordSeq ε n) 0 0 = uSeq ε n ∧
      GenContFract.continuantMatrix (wordSeq ε n) 1 0 = vSeq ε n ∧
      GenContFract.continuantMatrix (wordSeq ε n) 0 1 = vSeq ε n ∧
      GenContFract.continuantMatrix (wordSeq ε n) 0 0 *
          GenContFract.continuantMatrix (wordSeq ε n) 1 1 +
        GenContFract.continuantMatrix (wordSeq ε n) 0 1 *
          GenContFract.continuantMatrix (wordSeq ε n) 1 0 = 1 := by
  have hM : GenContFract.continuantMatrix (wordSeq ε n) =
      LaurentSeries.cfMat (derivedSeq ε) (2 ^ n - 2) :=
    (cfMat_two_pow_sub_two ε hn).symm
  have h00 : GenContFract.continuantMatrix (wordSeq ε n) 0 0 = uSeq ε n := by
    rw [uSeq_of_pos ε hn, LaurentSeries.cfNum_def, ← hM]
  have h10 : GenContFract.continuantMatrix (wordSeq ε n) 1 0 = vSeq ε n := by
    rw [vSeq_of_pos ε hn, LaurentSeries.cfDen_def, ← hM]
  have h01 : GenContFract.continuantMatrix (wordSeq ε n) 0 1 = vSeq ε n := by
    have hT : (GenContFract.continuantMatrix (wordSeq ε n)).transpose =
        GenContFract.continuantMatrix (wordSeq ε n) := by
      rw [GenContFract.transpose_continuantMatrix, wordSeq_reverse]
    calc
      GenContFract.continuantMatrix (wordSeq ε n) 0 1
          = (GenContFract.continuantMatrix (wordSeq ε n)).transpose 1 0 := rfl
      _ = GenContFract.continuantMatrix (wordSeq ε n) 1 0 := by rw [hT]
      _ = vSeq ε n := h10
  have hdet : GenContFract.continuantMatrix (wordSeq ε n) 0 0 *
        GenContFract.continuantMatrix (wordSeq ε n) 1 1 +
      GenContFract.continuantMatrix (wordSeq ε n) 0 1 *
        GenContFract.continuantMatrix (wordSeq ε n) 1 0 = 1 := by
    have hd := GenContFract.det_continuantMatrix (wordSeq ε n)
    have h2 : (2 : Polynomial K) = 0 := CharP.cast_eq_zero (Polynomial K) 2
    have hm1 : (-1 : Polynomial K) = 1 :=
      (eq_neg_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2])).symm
    have hneg :
        -(GenContFract.continuantMatrix (wordSeq ε n) 0 1 *
            GenContFract.continuantMatrix (wordSeq ε n) 1 0) =
          GenContFract.continuantMatrix (wordSeq ε n) 0 1 *
            GenContFract.continuantMatrix (wordSeq ε n) 1 0 := by
      rw [← mul_neg_one, hm1, mul_one]
    rw [Matrix.det_fin_two, hm1, one_pow, sub_eq_add_neg, hneg] at hd
    exact hd
  exact ⟨h00, h10, h01, hdet⟩

/-- Recurrence `(R)` for numerator convergents (`main.tex` L82):
`u_{n+1} = ε_n * u_n ^ 2` for all `n ≥ 1`. -/
theorem uSeq_succ {ε : ℕ → Polynomial K} {n : ℕ} (hn : 1 ≤ n) :
    uSeq ε (n + 1) = ε n * uSeq ε n ^ 2 := by
  obtain ⟨h00, h10, h01, _⟩ := continuantMatrix_wordSeq_symm_det ε hn
  have hstep : LaurentSeries.cfMat (derivedSeq ε) (2 ^ (n + 1) - 2) =
      GenContFract.continuantMatrix (wordSeq ε n) * GenContFract.simpStepMatrix (ε n) *
        GenContFract.continuantMatrix (wordSeq ε n) := by
    rw [cfMat_two_pow_sub_two ε (by omega), wordSeq_succ,
      GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_singleton]
  rw [uSeq_of_pos ε (by omega), LaurentSeries.cfNum_def, hstep, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10]
  simp only [GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
    GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one, mul_one, mul_zero,
    add_zero]
  have h2 : (2 : Polynomial K) = 0 := CharP.cast_eq_zero (Polynomial K) 2
  calc
    (uSeq ε n * ε n + vSeq ε n) * uSeq ε n + uSeq ε n * vSeq ε n
        = ε n * uSeq ε n ^ 2 + 2 * (uSeq ε n * vSeq ε n) := by ring
    _ = ε n * uSeq ε n ^ 2 := by rw [h2, zero_mul, add_zero]

/-- Recurrence `(R)` for denominator convergents (`main.tex` L82):
`v_{n+1} = ε_n * u_n * v_n + 1` for all `n ≥ 1`. -/
theorem vSeq_succ {ε : ℕ → Polynomial K} {n : ℕ} (hn : 1 ≤ n) :
    vSeq ε (n + 1) = ε n * uSeq ε n * vSeq ε n + 1 := by
  obtain ⟨h00, h10, h01, hdet⟩ := continuantMatrix_wordSeq_symm_det ε hn
  have hstep : LaurentSeries.cfMat (derivedSeq ε) (2 ^ (n + 1) - 2) =
      GenContFract.continuantMatrix (wordSeq ε n) * GenContFract.simpStepMatrix (ε n) *
        GenContFract.continuantMatrix (wordSeq ε n) := by
    rw [cfMat_two_pow_sub_two ε (by omega), wordSeq_succ,
      GenContFract.continuantMatrix_append, GenContFract.continuantMatrix_append,
      GenContFract.continuantMatrix_singleton]
  rw [vSeq_of_pos ε (by omega), LaurentSeries.cfDen_def, hstep, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [GenContFract.simpStepMatrix_zero_zero, GenContFract.simpStepMatrix_zero_one,
    GenContFract.simpStepMatrix_one_zero, GenContFract.simpStepMatrix_one_one, mul_one, mul_zero,
    add_zero]
  set M := GenContFract.continuantMatrix (wordSeq ε n)
  have hdet' : M 0 0 * M 1 1 + M 0 1 * M 1 0 = 1 := hdet
  have hsq : M 1 0 * M 1 0 = M 0 1 * M 1 0 := by rw [h01, h10]
  calc
    (M 1 0 * ε n + M 1 1) * M 0 0 + M 1 0 * M 1 0
        = ε n * M 0 0 * M 1 0 + (M 0 0 * M 1 1 + M 1 0 * M 1 0) := by ring
    _ = ε n * M 0 0 * M 1 0 + (M 0 0 * M 1 1 + M 0 1 * M 1 0) := by rw [hsq]
    _ = ε n * uSeq ε n * vSeq ε n + 1 := by rw [hdet', h00, h10]

/-- Nonvanishing of `uSeq ε n` for `n ≥ 1` whenever all `ε m` are nonzero. -/
theorem uSeq_ne_zero {ε : ℕ → Polynomial K} (hε : ∀ n, ε n ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    uSeq ε n ≠ 0 := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hε 0
  | succ n hn ih =>
    rw [uSeq_succ hn]
    exact mul_ne_zero (hε n) (pow_ne_zero 2 ih)

/-- Degree growth lower bound `2 ^ (n - 1) ≤ (uSeq ε n).natDegree` when `1 ≤ (ε m).natDegree`. -/
theorem two_pow_pred_le_natDegree_uSeq {ε : ℕ → Polynomial K}
    (hε : ∀ n, 1 ≤ (ε n).natDegree) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ (uSeq ε n).natDegree := by
  have hne : ∀ m, ε m ≠ 0 := fun m hm ↦ by
    have := hε m
    rw [hm, Polynomial.natDegree_zero] at this
    omega
  induction n, hn using Nat.le_induction with
  | base => simpa using hε 0
  | succ n hn ih =>
    have hun : uSeq ε n ≠ 0 := uSeq_ne_zero hne hn
    rw [show n.succ - 1 = n by omega, uSeq_succ hn,
      Polynomial.natDegree_mul (hne n) (pow_ne_zero 2 hun), Polynomial.natDegree_pow]
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [show m.succ - 1 = m by omega, pow_succ']
    omega

/-- Partial-fraction identity `v_{n+1} / u_{n+1} = ∑ i ≤ n, 1 / u_{i+1}` in `RatFunc K`
(`main.tex` L84). -/
theorem ratFunc_vSeq_div_uSeq (ε : ℕ → Polynomial K) (hε : ∀ n, ε n ≠ 0) (n : ℕ) :
    algebraMap (Polynomial K) (RatFunc K) (vSeq ε (n + 1)) /
        algebraMap (Polynomial K) (RatFunc K) (uSeq ε (n + 1)) =
      ∑ i ∈ Finset.range (n + 1),
        (algebraMap (Polynomial K) (RatFunc K) (uSeq ε (i + 1)))⁻¹ := by
  have hinj : Function.Injective (algebraMap (Polynomial K) (RatFunc K)) :=
    IsFractionRing.injective (Polynomial K) (RatFunc K)
  induction n with
  | zero => simp [one_div]
  | succ n ih =>
    have hn : 1 ≤ n + 1 := Nat.succ_pos n
    have hεn1 : algebraMap (Polynomial K) (RatFunc K) (ε (n + 1)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (hε (n + 1))
    have hun1 : algebraMap (Polynomial K) (RatFunc K) (uSeq ε (n + 1)) ≠ 0 :=
      (map_ne_zero_iff _ hinj).mpr (uSeq_ne_zero hε hn)
    have hu2 : uSeq ε (n + 2) = ε (n + 1) * uSeq ε (n + 1) ^ 2 := uSeq_succ hn
    rw [Finset.sum_range_succ, ← ih, vSeq_succ hn, hu2, map_add, map_mul, map_mul, map_mul,
      map_pow, map_one, add_div, ← one_div]
    congr 1
    field_simp [hεn1, hun1]

/-- Laurent-series embedding of `ratFunc_vSeq_div_uSeq` (`main.tex` L84). -/
theorem polyAtInf_vSeq_div_uSeq (ε : ℕ → Polynomial K) (hε : ∀ n, ε n ≠ 0) (n : ℕ) :
    LaurentSeries.polyAtInf (vSeq ε (n + 1)) / LaurentSeries.polyAtInf (uSeq ε (n + 1)) =
      ∑ i ∈ Finset.range (n + 1), (LaurentSeries.polyAtInf (uSeq ε (i + 1)))⁻¹ := by
  have h := congrArg (LaurentSeries.ratFuncAtInf (K := K)) (ratFunc_vSeq_div_uSeq ε hε n)
  simpa [LaurentSeries.ratFuncAtInf_div, map_sum, map_inv₀, LaurentSeries.ratFuncAtInf_algebraMap]
    using h

/-- Reciprocal convergent formula `(cfConv (derivedSeq ε) (2 ^ (n + 1) - 2))⁻¹ = ∑ i ≤ n, u_{i+1}⁻¹`
in `LaurentSeries K`. -/
theorem inv_cfConv_two_pow_sub_two (ε : ℕ → Polynomial K) (hε : ∀ n, ε n ≠ 0) (n : ℕ) :
    (LaurentSeries.cfConv (derivedSeq ε) (2 ^ (n + 1) - 2))⁻¹ =
      ∑ i ∈ Finset.range (n + 1), (LaurentSeries.polyAtInf (uSeq ε (i + 1)))⁻¹ := by
  rw [LaurentSeries.cfConv_def, inv_div, ← uSeq_of_pos ε (Nat.succ_pos n),
    ← vSeq_of_pos ε (Nat.succ_pos n), polyAtInf_vSeq_div_uSeq ε hε n]

end CharTwo

/-! ### Iterated Squaring Weights $\varepsilon(n, i)$ -/

section EpsPow

variable {R : Type*} [CommRing R]

/-- Iterated squaring weights $\varepsilon(n, i)$ (`main.tex` L88):
$\varepsilon(n, 0) = 1$ and $\varepsilon(n, i + 1) = \varepsilon(n, i)^2 \varepsilon_{n+i}$. -/
def epsPow (ε : ℕ → R) (n : ℕ) : ℕ → R
  | 0 => 1
  | i + 1 => epsPow ε n i ^ 2 * ε (n + i)

/-- Definitional equation for `epsPow`. -/
theorem epsPow_def (ε : ℕ → R) (n i : ℕ) :
    epsPow ε n i =
      match i with
      | 0 => 1
      | j + 1 => epsPow ε n j ^ 2 * ε (n + j) := by
  cases i <;> rfl

/-- Base case `epsPow ε n 0 = 1`. -/
@[simp, grind =]
theorem epsPow_zero (ε : ℕ → R) (n : ℕ) : epsPow ε n 0 = 1 := by
  rfl

/-- Inductive step `epsPow ε n (i + 1) = epsPow ε n i ^ 2 * ε (n + i)`. -/
@[simp, grind =]
theorem epsPow_succ (ε : ℕ → R) (n i : ℕ) :
    epsPow ε n (i + 1) = epsPow ε n i ^ 2 * ε (n + i) := by
  rfl

/-- First weight `epsPow ε n 1 = ε n`. -/
@[grind =]
theorem epsPow_one (ε : ℕ → R) (n : ℕ) : epsPow ε n 1 = ε n := by
  simp

/-- Functoriality of `epsPow` under ring homomorphisms. -/
theorem epsPow_map {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (ε : ℕ → R) (n i : ℕ) :
    f (epsPow ε n i) = epsPow (fun k ↦ f (ε k)) n i := by
  induction i with
  | zero => simp
  | succ i ih => simp [ih]

/-- Remark (`main.tex` L93–95): for every `i ≥ 1`, `n ↦ epsPow ε n i` is of type `(l, d)`
whenever `ε` is of type `(l, d)`. -/
theorem isTypeOf_epsPow {ε : ℕ → R} {l d : ℕ} (h : IsTypeOf ε l d) {i : ℕ} (hi : 1 ≤ i) :
    IsTypeOf (fun n ↦ epsPow ε n i) l d := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine ⟨h.1, fun n hn ↦ ?_⟩
    simpa using h.2 n hn
  | succ i _ ih =>
    refine ⟨h.1, fun n hn ↦ ?_⟩
    dsimp only
    have hih : epsPow ε (n + d) i = epsPow ε n i := ih.2 n hn
    rw [epsPow_succ, epsPow_succ, hih, show n + d + i = (n + i) + d by omega,
      h.2 (n + i) (hn.trans (Nat.le_add_right n i))]

end EpsPow

section EpsPowField

variable {K : Type*} [Field K] [CharP K 2]

/-- Specialization `epsPow ε 0 d = uSeq ε d` for `d ≥ 1`. -/
theorem epsPow_zero_eq_uSeq (ε : ℕ → Polynomial K) {d : ℕ} (hd : 1 ≤ d) :
    epsPow ε 0 d = uSeq ε d := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [epsPow_succ, zero_add, ih, uSeq_succ hd, mul_comm]

/-- Weight identity `(u_n⁻¹) ^ (2 ^ i) = epsPow ε n i / u_{n + i}` embedded via
`LaurentSeries.polyAtInf` (`main.tex` L91–92). -/
theorem polyAtInf_epsPow_div_uSeq {ε : ℕ → Polynomial K} (hε : ∀ m, ε m ≠ 0) {n : ℕ}
    (hn : 1 ≤ n) (i : ℕ) :
    LaurentSeries.polyAtInf (epsPow ε n i) / LaurentSeries.polyAtInf (uSeq ε (n + i)) =
      (LaurentSeries.polyAtInf (uSeq ε n))⁻¹ ^ 2 ^ i := by
  induction i with
  | zero => simp [one_div]
  | succ i ih =>
    have hni : 1 ≤ n + i := by omega
    have hεni : LaurentSeries.polyAtInf (ε (n + i)) ≠ 0 :=
      mt LaurentSeries.polyAtInf_eq_zero_iff.mp (hε (n + i))
    rw [show n + (i + 1) = (n + i) + 1 by omega, epsPow_succ, uSeq_succ hni, map_mul, map_mul,
      map_pow, map_pow, mul_comm (LaurentSeries.polyAtInf (ε (n + i))),
      mul_div_mul_right _ _ hεni, ← div_pow, ih, ← pow_mul, ← pow_succ]

end EpsPowField

end Convergents

end Papers.arxiv_2212_00516
