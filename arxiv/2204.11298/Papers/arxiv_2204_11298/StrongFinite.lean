module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iosif Petrakis,
   "Constructive Combinatorics of Dickson's Lemma", arXiv:2204.11298 (v1),
   https://arxiv.org/abs/2204.11298v1. Original paper copyright (c) 2022 Iosif Petrakis,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2204_11298.Defs

/-!
# Strong Finite Cases of Dickson's Lemma

This module formalizes Section 2 of Iosif Petrakis,
*Constructive Combinatorics of Dickson's Lemma* (`arXiv:2204.11298v1`), constructing explicit
computable upper bounds and `Papers.arxiv_2204_11298.StrongDicksonWitness` witnesses for all
finite cases `\mathrm{DL}^*(k, l)` of Dickson's lemma:

1. **Base case `\mathrm{DL}^*(1, 2)` and corollaries**: optimal bound `boundOneTwo` (`α 0 + 1`),
   computable ascent `findAscent`, `exists_lt_le_succ_of_le`, `strongDicksonWitnessOneTwo`,
   `dicksonStrongOneTwo`, optimality `exists_seq_not_goodPair_lt_boundOneTwo`, prescribed-gap pairs
   `exists_le_sum_le_add` with optimality `exists_seq_optimality_sum_add`, bounded strict-increase
   impossibility `not_exists_strictMono_lt`, non-embeddability of `ℕ ×_lex ℕ` into `ℕ`
   (`not_exists_orderIso_nat_prod_lex`), and unbounded-gap pairs from `\forall l \ge 2,
   \mathrm{DL}(1, l)` (`exists_sub_ge_le_of_forall_dicksonFinite`).
2. **Horizontal and vertical engines**: length extension `strongDicksonWitnessStepLen` and
   `strongDicksonWitnessOfTwo` (`\mathrm{DL}^*(k, 2) \to \mathrm{DL}^*(k, l)`), and dimension
   extension `strongDicksonWitnessSuccDimTwo` (`\forall l \ge 2, \mathrm{DL}^*(k, l) \to
   \mathrm{DL}^*(k + 1, 2)`).
3. **One-dimensional `\mathrm{DL}^*(1, l)` and finite Stolzenberg pigeonhole**: `boundOne`,
   `strongDicksonWitnessOne`, `dicksonStrongOne`, `boundOne_three_eq`, `dicksonStrongOne_three`,
   `not_exists_consecutive_le_mod_two`, `pigeonholeInfSeqFinite_two_of_dicksonFinite_one`,
   `pigeonholeNatFinite_two_of_dicksonFinite_one`, `boundPigeonholeTwo`, and
   `pigeonholeNatFinite_two_bound`.
4. **Two-dimensional and general `\mathrm{DL}^*(k, l)`**: `blockSumTwoTwo`, `boundTwoTwo`,
   `strongDicksonWitnessTwoTwo`, `dicksonStrongTwoTwo`, `dicksonStrongTwoTwo_of_forall_one`,
   `exists_not_lt_blockSumTwoTwo`, `boundTwo`, `strongDicksonWitnessTwo`, `dicksonStrongTwo`,
   `strongDicksonWitness`, and `dicksonFinite`.

## Main declarations

- `Papers.arxiv_2204_11298.boundOneTwo`, `Papers.arxiv_2204_11298.exists_lt_le_succ_of_le`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessOneTwo`,
  `Papers.arxiv_2204_11298.dicksonStrongOneTwo`,
  `Papers.arxiv_2204_11298.exists_seq_not_goodPair_lt_boundOneTwo`.
- `Papers.arxiv_2204_11298.exists_le_sum_le_add`,
  `Papers.arxiv_2204_11298.exists_seq_optimality_sum_add`,
  `Papers.arxiv_2204_11298.not_exists_strictMono_lt`,
  `Papers.arxiv_2204_11298.not_exists_orderIso_nat_prod_lex`,
  `Papers.arxiv_2204_11298.exists_sub_ge_le_of_forall_dicksonFinite`.
- `Papers.arxiv_2204_11298.strongDicksonWitnessStepLen`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessOfTwo`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessSuccDimTwo`.
- `Papers.arxiv_2204_11298.boundOne`, `Papers.arxiv_2204_11298.strongDicksonWitnessOne`,
  `Papers.arxiv_2204_11298.dicksonStrongOne`, `Papers.arxiv_2204_11298.boundOne_three_eq`,
  `Papers.arxiv_2204_11298.dicksonStrongOne_three`,
  `Papers.arxiv_2204_11298.not_exists_consecutive_le_mod_two`.
- `Papers.arxiv_2204_11298.pigeonholeInfSeqFinite_two_of_dicksonFinite_one`,
  `Papers.arxiv_2204_11298.pigeonholeNatFinite_two_of_dicksonFinite_one`,
  `Papers.arxiv_2204_11298.boundPigeonholeTwo`,
  `Papers.arxiv_2204_11298.pigeonholeNatFinite_two_bound`.
- `Papers.arxiv_2204_11298.blockSumTwoTwo`, `Papers.arxiv_2204_11298.boundTwoTwo`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessTwoTwo`,
  `Papers.arxiv_2204_11298.dicksonStrongTwoTwo`,
  `Papers.arxiv_2204_11298.dicksonStrongTwoTwo_of_forall_one`,
  `Papers.arxiv_2204_11298.exists_not_lt_blockSumTwoTwo`, `Papers.arxiv_2204_11298.boundTwo`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessTwo`, `Papers.arxiv_2204_11298.dicksonStrongTwo`,
  `Papers.arxiv_2204_11298.strongDicksonWitness`, `Papers.arxiv_2204_11298.dicksonFinite`.

## Source correspondence

- `\label{prp: 12}` (`main.tex`, lines 610–631):
  `Papers.arxiv_2204_11298.boundOneTwo`, `Papers.arxiv_2204_11298.exists_lt_le_succ_of_le`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessOneTwo`,
  `Papers.arxiv_2204_11298.dicksonStrongOneTwo`,
  `Papers.arxiv_2204_11298.exists_seq_not_goodPair_lt_boundOneTwo`.
- `\label{crl: cor12}` and remark (`main.tex`, lines 639–690):
  `Papers.arxiv_2204_11298.exists_le_sum_le_add`,
  `Papers.arxiv_2204_11298.exists_seq_optimality_sum_add`,
  `Papers.arxiv_2204_11298.not_exists_strictMono_lt`,
  `Papers.arxiv_2204_11298.not_exists_orderIso_nat_prod_lex`,
  `Papers.arxiv_2204_11298.exists_sub_ge_le_of_forall_dicksonFinite`.
- `\label{prp: 1l}` and parity remark (`main.tex`, lines 695–749):
  `Papers.arxiv_2204_11298.boundOne`, `Papers.arxiv_2204_11298.boundOne_succ_of_two_le`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessOne`, `Papers.arxiv_2204_11298.dicksonStrongOne`,
  `Papers.arxiv_2204_11298.boundOne_three_eq`, `Papers.arxiv_2204_11298.dicksonStrongOne_three`,
  `Papers.arxiv_2204_11298.not_exists_consecutive_le_mod_two`.
- `\label{prp: stolz}` (`main.tex`, lines 781–802):
  `Papers.arxiv_2204_11298.pigeonholeInfSeqFinite_two_of_dicksonFinite_one`,
  `Papers.arxiv_2204_11298.pigeonholeNatFinite_two_of_dicksonFinite_one`,
  `Papers.arxiv_2204_11298.boundPigeonholeTwo`,
  `Papers.arxiv_2204_11298.pigeonholeInfSeqFinite_two_bound`,
  `Papers.arxiv_2204_11298.pigeonholeNatFinite_two_bound`.
- `\label{prp: 22}` (`main.tex`, lines 807–876):
  `Papers.arxiv_2204_11298.strongDicksonWitnessTwoTwoOfForallOne`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessTwoTwo`,
  `Papers.arxiv_2204_11298.blockSumTwoTwo`, `Papers.arxiv_2204_11298.boundTwoTwo`,
  `Papers.arxiv_2204_11298.dicksonStrongTwoTwo_le_blockSum`,
  `Papers.arxiv_2204_11298.dicksonStrongTwoTwo`,
  `Papers.arxiv_2204_11298.dicksonStrongTwoTwo_of_forall_one`,
  `Papers.arxiv_2204_11298.exists_not_lt_blockSumTwoTwo`.
- `\label{prp: 2l}` (`main.tex`, lines 882–931):
  `Papers.arxiv_2204_11298.boundTwo`, `Papers.arxiv_2204_11298.boundTwo_succ_of_two_le`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessTwo`, `Papers.arxiv_2204_11298.dicksonStrongTwo`,
  `Papers.arxiv_2204_11298.dicksonStrongTwo_three`.
- General `\mathrm{DL}^*(k, l)` (`main.tex`, lines 935–980):
  `Papers.arxiv_2204_11298.strongDicksonWitnessStepLen`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessOfTwo`,
  `Papers.arxiv_2204_11298.strongDicksonWitnessSuccDimTwo`,
  `Papers.arxiv_2204_11298.strongDicksonWitness`, `Papers.arxiv_2204_11298.dicksonFinite`.

## Formalization Notes

- In Proposition 2.6 (`\label{prp: 22}`, `arXiv:2204.11298v1`, lines 809–815), the conclusion is
  written with strict inequality `i < j < M_{α, β}(2, 2)` where `M_{α, β}(2, 2) = ∑_{j=1}^K M_j`,
  `M_1 = M_α(1, 3)`, and `β(i_1^{(1)}) ≤ 1 → K = 1`. For `α = (1, 0, 0, …)` and `β = (0, 1, 0, …)`,
  `M_α(1, 3) = 3` and `i_1^{(1)} = 1`, so `β(i_1^{(1)}) = 1 ≤ 1` forces `K = 1` and
  `∑_{j=1}^K M_j = 3`, while no pair `i < j < 3` is simultaneously good for `α` and `β`
  (`Papers.arxiv_2204_11298.exists_not_lt_blockSumTwoTwo`); the unique common good pair in
  `{0, 1, 2, 3}` is `(2, 3)`. Consequently, the exact block sum `blockSumTwoTwo α β` satisfies the
  inclusive bound `j ≤ blockSumTwoTwo α β`
  (`Papers.arxiv_2204_11298.dicksonStrongTwoTwo_le_blockSum`, matching `\label{prp: 1l}` and
  `\label{prp: 2l}`), and the strict inequality holds with
  `boundTwoTwo α β := blockSumTwoTwo α β + 1` (`Papers.arxiv_2204_11298.dicksonStrongTwoTwo`).
-/

@[expose] public section

namespace Papers.arxiv_2204_11298

section ShiftsAndCongruence

private lemma vecOne_zero {X : Type*} (x : X) : (![x] : Fin 1 → X) 0 = x := rfl
private lemma vecTwo_zero {X : Type*} (x y : X) : (![x, y] : Fin 2 → X) 0 = x := rfl
private lemma vecTwo_one {X : Type*} (x y : X) : (![x, y] : Fin 2 → X) 1 = y := rfl

/-- Shifts `α : ℕ → ℕ` by `d` indices, returning `α` definitionally at `0`. -/
def shiftNat (α : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => α
  | d + 1 => fun n ↦ α (d + 1 + n)

@[simp, grind =] theorem shiftNat_zero (α : ℕ → ℕ) : shiftNat α 0 = α := rfl

@[simp, grind =]
theorem shiftNat_apply (α : ℕ → ℕ) (d n : ℕ) : shiftNat α d n = α (d + n) := by
  cases d with
  | zero => simp only [shiftNat_zero, Nat.zero_add]
  | succ d => rfl

/-- Shifts `α : Fin k → ℕ → ℕ` by `d` indices, returning `α` definitionally at `0`. -/
def shiftSeq {k : ℕ} (α : Fin k → ℕ → ℕ) : ℕ → Fin k → ℕ → ℕ
  | 0 => α
  | d + 1 => fun m n ↦ α m (d + 1 + n)

@[simp, grind =] theorem shiftSeq_zero {k : ℕ} (α : Fin k → ℕ → ℕ) : shiftSeq α 0 = α := rfl

@[simp, grind =]
theorem shiftSeq_apply {k : ℕ} (α : Fin k → ℕ → ℕ) (d : ℕ) (m : Fin k) (n : ℕ) :
    shiftSeq α d m n = α m (d + n) := by
  cases d with
  | zero => simp only [shiftSeq_zero, Nat.zero_add]
  | succ d => rfl

/-- Transports a `StrongDicksonWitness` across pointwise-equal sequence families while preserving
`bound` and `idx` definitionally. -/
def StrongDicksonWitness.congr {k l : ℕ} {α₁ α₂ : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (k := k) (l := l) α₁) (h : ∀ m n, α₁ m n = α₂ m n) :
    StrongDicksonWitness (k := k) (l := l) α₂ :=
  StrongDicksonWitness.mk' w.bound w.idx
    (isGoodChain_iff.mpr ⟨w.strictMono_idx, fun r s hrs m ↦ by
      rw [← h m (w.idx r), ← h m (w.idx s)]; exact w.good_idx hrs m⟩)
    w.idx_le_bound

@[simp, grind =]
theorem StrongDicksonWitness.bound_congr {k l : ℕ} {α₁ α₂ : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (k := k) (l := l) α₁) (h : ∀ m n, α₁ m n = α₂ m n) :
    (w.congr h).bound = w.bound := rfl

@[simp, grind =]
theorem StrongDicksonWitness.idx_congr {k l : ℕ} {α₁ α₂ : Fin k → ℕ → ℕ}
    (w : StrongDicksonWitness (k := k) (l := l) α₁) (h : ∀ m n, α₁ m n = α₂ m n) :
    (w.congr h).idx = w.idx := rfl

/-- Builds a length-`2` `IsGoodChain` from `i < j` and coordinatewise inequality `α m i ≤ α m j`. -/
theorem IsGoodChain.pair_of_lt {k : ℕ} {α : Fin k → ℕ → ℕ} {i j : ℕ} (hij : i < j)
    (hle : ∀ m : Fin k, α m i ≤ α m j) : IsGoodChain α ![i, j] := by
  rw [isGoodChain_iff_succ]
  refine ⟨fun a b hab ↦ ?_, fun r hr m ↦ ?_⟩
  · have hab_val : a.1 < b.1 := hab
    have ha2 : a.1 < 2 := a.2
    have hb2 : b.1 < 2 := b.2
    have ha0 : a = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    have hb1 : b = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
    rw [ha0, hb1, vecTwo_zero, vecTwo_one]; exact hij
  · have hr2 : r.1 + 1 < 2 := hr
    have hr1 : (⟨r.1 + 1, hr⟩ : Fin 2) = 1 := Fin.ext (by simp only [Fin.val_one]; omega)
    have hr0 : r = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [hr1, hr0, vecTwo_zero, vecTwo_one]; exact hle m

end ShiftsAndCongruence

section BaseOneTwo

/-- Optimal bound `M_α(1, 2) := α 0 + 1` for `\mathrm{DL}^*(1, 2)`. -/
def boundOneTwo (α : ℕ → ℕ) : ℕ := α 0 + 1

/-- Definitional unfolding of `Papers.arxiv_2204_11298.boundOneTwo`. -/
theorem boundOneTwo_def (α : ℕ → ℕ) : boundOneTwo α = α 0 + 1 := rfl

@[simp, grind =] theorem boundOneTwo_eq (α : ℕ → ℕ) : boundOneTwo α = α 0 + 1 := rfl

/-- Computable search extracting an index `i < α 0 + 1` with `α i ≤ α (i + 1)` given `α 0 ≤ n`. -/
def findAscent : ∀ (n : ℕ) (α : ℕ → ℕ), α 0 ≤ n → { i : ℕ // i < α 0 + 1 ∧ α i ≤ α (i + 1) }
  | 0, α, _ => ⟨0, Nat.succ_pos _, by omega⟩
  | n + 1, α, h =>
      if h01 : α 0 ≤ α 1 then
        ⟨0, Nat.succ_pos _, h01⟩
      else
        let sub := findAscent n (fun r ↦ α (r + 1)) (by
          have hlt : α (0 + 1) < α 0 := Nat.lt_of_not_ge h01
          omega)
        ⟨sub.1 + 1, by
          have hj : sub.1 < α 1 + 1 := sub.2.1
          omega, sub.2.2⟩

/-- Strong base case `\mathrm{DL}^*(1, 2)` by induction on `n`: if `α 0 ≤ n`, there exists
`i < α 0 + 1` such that `α i ≤ α (i + 1)`. -/
theorem exists_lt_le_succ_of_le (n : ℕ) (α : ℕ → ℕ) (h : α 0 ≤ n) :
    ∃ i < α 0 + 1, α i ≤ α (i + 1) :=
  let w := findAscent n α h
  ⟨w.1, w.2.1, w.2.2⟩

/-- Computable `StrongDicksonWitness` for `\mathrm{DL}^*(1, 2)` with bound `boundOneTwo α`. -/
def strongDicksonWitnessOneTwo (α : ℕ → ℕ) : StrongDicksonWitness (k := 1) (l := 2) ![α] :=
  let w := findAscent (α 0) α le_rfl
  StrongDicksonWitness.mk' (boundOneTwo α) ![w.1, w.1 + 1]
    (IsGoodChain.pair_of_lt (Nat.lt_succ_self w.1) (Fin.forall_fin_one.mpr w.2.2))
    (Fin.forall_fin_two.mpr ⟨Nat.le_of_lt w.2.1, w.2.1⟩)

@[simp, grind =]
theorem bound_strongDicksonWitnessOneTwo (α : ℕ → ℕ) :
    (strongDicksonWitnessOneTwo α).bound = boundOneTwo α := rfl

/-- The second index of `strongDicksonWitnessOneTwo α` is the successor of its first index. -/
theorem idx_one_strongDicksonWitnessOneTwo (α : ℕ → ℕ) :
    (strongDicksonWitnessOneTwo α).idx 1 = (strongDicksonWitnessOneTwo α).idx 0 + 1 := rfl

/-- Unconditional `\mathrm{DL}^*(1, 2)`: every `α : ℕ → ℕ` admits `i < boundOneTwo α` with
`α i ≤ α (i + 1)`. -/
theorem dicksonStrongOneTwo (α : ℕ → ℕ) : ∃ i < boundOneTwo α, α i ≤ α (i + 1) :=
  exists_lt_le_succ_of_le (α 0) α le_rfl

/-- Optimality of `boundOneTwo`: for every `m : ℕ`, there exists `α : ℕ → ℕ` with `α 0 = m` that
strictly decreases on `{0, …, m}` and admits no good pair `(i, j)` with `j < boundOneTwo α`. -/
theorem exists_seq_not_goodPair_lt_boundOneTwo (m : ℕ) :
    ∃ α : ℕ → ℕ,
      α 0 = m ∧ (∀ i < α 0, α (i + 1) < α i) ∧
        ∀ i j : ℕ, j < boundOneTwo α → ¬ IsGoodPair ![α] i j := by
  refine ⟨fun r ↦ m - r, Nat.sub_zero m, fun i hi ↦ ?_, fun i j hj hgood ↦ ?_⟩
  · dsimp only at hi ⊢; omega
  · have hij : i < j := hgood.lt
    have hle : m - i ≤ m - j := hgood.le 0
    have hj' : j < m + 1 := by simpa only [boundOneTwo_eq, Nat.sub_zero] using hj
    omega

end BaseOneTwo

section CorollariesOneTwo

/-- For every `α : ℕ → ℕ` and `n > 0`, there exists `i ≤ ∑ j ∈ Finset.range n, α j` with
`α i ≤ α (i + n)`. -/
theorem exists_le_sum_le_add (α : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ i ≤ ∑ j ∈ Finset.range n, α j, α i ≤ α (i + n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let β : ℕ → ℕ := fun r ↦ ∑ j ∈ Finset.range (m + 1), α (r + j)
  obtain ⟨i, hi_lt, hβ⟩ := dicksonStrongOneTwo β
  have hi_le : i ≤ ∑ j ∈ Finset.range (m + 1), α j := by
    rw [boundOneTwo_eq] at hi_lt
    simpa only [β, Nat.zero_add] using Nat.lt_succ_iff.mp hi_lt
  have hleft : β i = α i + ∑ j ∈ Finset.range m, α (i + 1 + j) := by
    dsimp only [β]
    rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
    exact congrArg (α i + ·) (Finset.sum_congr rfl fun j _ ↦ congrArg α (by omega))
  have hright : β (i + 1) = (∑ j ∈ Finset.range m, α (i + 1 + j)) + α (i + (m + 1)) := by
    dsimp only [β]
    rw [Finset.sum_range_succ]
    exact congrArg (_ + ·) (congrArg α (by omega))
  rw [hleft, hright] at hβ
  exact ⟨i, hi_le, by omega⟩

/-- Optimality of the prefix-sum bound: for every `n > 0`, there exists `α : ℕ → ℕ` with positive
prefix sum such that `α (i + n) < α i` for all `i < ∑ j ∈ Finset.range n, α j`. -/
theorem exists_seq_optimality_sum_add {n : ℕ} (hn : 0 < n) :
    ∃ α : ℕ → ℕ,
      0 < ∑ j ∈ Finset.range n, α j ∧
        ∀ i < ∑ j ∈ Finset.range n, α j, α (i + n) < α i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let α : ℕ → ℕ := fun k ↦ if k = 0 then 1 else 0
  have hsum : ∑ j ∈ Finset.range (m + 1), α j = 1 := by
    rw [Finset.sum_range_succ']
    simp only [α, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Finset.sum_const_zero,
      Nat.zero_add]
  refine ⟨α, by rw [hsum]; exact Nat.zero_lt_one, fun i hi ↦ ?_⟩
  rw [hsum] at hi
  have hi0 : i = 0 := by omega
  subst hi0
  dsimp only [α]
  rw [Nat.zero_add, ite_eq_right (Nat.succ_ne_zero m), ite_eq_left rfl]
  exact Nat.zero_lt_one

/-- For every `n : ℕ`, there is no strictly increasing sequence `α : ℕ → ℕ` bounded strictly above
by `n`. -/
theorem not_exists_strictMono_lt (n : ℕ) :
    ¬ ∃ α : ℕ → ℕ, ∀ k : ℕ, α k < α (k + 1) ∧ α k < n := by
  rintro ⟨α, hα⟩
  let β : ℕ → ℕ := fun r ↦ if r = 0 then n else α (n + 1 - r)
  obtain ⟨i, hi_lt, hle⟩ := dicksonStrongOneTwo β
  have hi_le : i ≤ n := by
    simpa only [β, boundOneTwo_eq, ↓reduceIte] using Nat.lt_succ_iff.mp hi_lt
  rcases Decidable.eq_or_ne i 0 with rfl | hi_pos
  · have h0 : β 0 = n := rfl
    have h1 : β 1 = α n := by simp only [β, one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [h0, h1] at hle
    exact Nat.not_le.mpr (hα n).2 hle
  · have hdesc : β (i + 1) < β i := by
      simp only [β, hi_pos, Nat.succ_ne_zero i, ↓reduceIte]
      have hidx : n + 1 - i = (n + 1 - (i + 1)) + 1 := by omega
      rw [hidx]
      exact (hα (n + 1 - (i + 1))).1
    exact Nat.not_le.mpr hdesc hle

/-- There exists no function `f : ℕ × ℕ → ℕ` embedding the lexicographic order on `ℕ × ℕ` strictly
monotonically into `(ℕ, <)`. -/
theorem not_exists_orderIso_nat_prod_lex :
    ¬ ∃ f : ℕ × ℕ → ℕ,
      ∀ n₁ m₁ n₂ m₂ : ℕ,
        f (n₁, m₁) < f (n₂, m₂) ↔ n₁ < n₂ ∨ n₁ = n₂ ∧ m₁ < m₂ := by
  rintro ⟨f, hf⟩
  refine not_exists_strictMono_lt (f (1, 0)) ⟨fun k ↦ f (0, k), fun k ↦ ⟨?_, ?_⟩⟩
  · exact (hf 0 k 0 (k + 1)).mpr (Or.inr ⟨rfl, Nat.lt_succ_self k⟩)
  · exact (hf 0 k 1 0).mpr (Or.inl Nat.zero_lt_one)

private lemma idx_zero_add_le_idx {l : ℕ} {idx : Fin l → ℕ} (hmono : StrictMono idx) :
    ∀ (r : ℕ) (hr : r < l), idx ⟨0, by omega⟩ + r ≤ idx ⟨r, hr⟩
  | 0, _ => Nat.add_zero _ ▸ le_rfl
  | r + 1, hr => by
      have hr' : r < l := by omega
      have hih := idx_zero_add_le_idx hmono r hr'
      have hlt : idx ⟨r, hr'⟩ < idx ⟨r + 1, hr⟩ := hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      omega

/-- From `\forall l \ge 2, \mathrm{DL}(1, l)`, every sequence `α : ℕ → ℕ` and `n > 0` admit indices
`i, j : ℕ` with `n ≤ j - i` and `α i ≤ α j`. -/
theorem exists_sub_ge_le_of_forall_dicksonFinite
    (hDL : ∀ l : ℕ, 2 ≤ l → DicksonFinite 1 l) (α : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ i j : ℕ, n ≤ j - i ∧ α i ≤ α j := by
  obtain ⟨idx, hchain⟩ := dicksonFinite_iff_isGoodChain.mp (hDL (n + 1) (by omega)) ![α]
  let iN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hdist : idx 0 + n ≤ idx iN := idx_zero_add_le_idx hchain.strictMono n (Nat.lt_succ_self n)
  exact ⟨idx 0, idx iN, by omega, hchain.le (Fin.zero_le iN) 0⟩

end CorollariesOneTwo

section HorizontalEngine

/-- Cumulative tail offsets `S_0 = 0`, `S_{n+1} = S_n + (Wl (shiftSeq α S_n)).bound`. -/
def horizOffset {k l : ℕ}
    (Wl : ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (α : Fin k → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      let d := horizOffset Wl α n
      d + (Wl (shiftSeq α d)).bound

@[simp, grind =]
theorem horizOffset_zero {k l : ℕ}
    (Wl : ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (α : Fin k → ℕ → ℕ) : horizOffset Wl α 0 = 0 := rfl

@[simp, grind =]
theorem horizOffset_succ {k l : ℕ}
    (Wl : ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (α : Fin k → ℕ → ℕ) (n : ℕ) :
    horizOffset Wl α (n + 1) =
      horizOffset Wl α n + (Wl (shiftSeq α (horizOffset Wl α n))).bound := rfl

/-- Monotonicity of `Papers.arxiv_2204_11298.horizOffset`. -/
theorem monotone_horizOffset {k l : ℕ}
    (Wl : ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (α : Fin k → ℕ → ℕ) : Monotone (horizOffset Wl α) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- Horizontal step `\mathrm{DL}^*(k, l) \to \mathrm{DL}^*(k, l + 1)` (`2 ≤ l`) using `W₂` on the
leading indices of consecutive `Wl`-tail blocks. -/
def strongDicksonWitnessStepLen {k l : ℕ} (hl : 2 ≤ l)
    (W₂ : ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := 2) β)
    (Wl : ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (α : Fin k → ℕ → ℕ) : StrongDicksonWitness (k := k) (l := l + 1) α :=
  let d := horizOffset Wl α
  let w := fun n ↦ Wl (shiftSeq α (d n))
  let z0 : Fin l := ⟨0, by omega⟩
  let z1 : Fin l := ⟨1, by omega⟩
  let firstIdx : ℕ → ℕ := fun n ↦ d n + (w n).idx z0
  let u := W₂ (fun m n ↦ α m (firstIdx n))
  let s := u.idx 0
  let t := u.idx 1
  let chain : Fin (l + 1) → ℕ := Fin.cases (firstIdx s) (fun r ↦ d t + (w t).idx r)
  have hfirst_lt : ∀ n : ℕ, firstIdx n < d (n + 1) := fun n ↦ by
    have hlt01 : (w n).idx z0 < (w n).idx z1 := (w n).strictMono_idx (Fin.mk_lt_mk.mpr zero_lt_one)
    have hle1 : (w n).idx z1 ≤ (w n).bound := (w n).idx_le_bound z1
    change d n + (w n).idx z0 < d n + (w n).bound; omega
  have hst : s < t := u.strictMono_idx (Fin.mk_lt_mk.mpr zero_lt_one)
  have hfirst_st : firstIdx s < firstIdx t :=
    Nat.lt_of_lt_of_le (hfirst_lt s)
      (Nat.le_trans (monotone_horizOffset Wl α hst) (Nat.le_add_right _ _))
  StrongDicksonWitness.mk' (d (u.bound + 1)) chain
    (by
      rw [isGoodChain_iff_succ]
      refine ⟨fun a b hab ↦ ?_, fun r hr m ↦ ?_⟩
      · cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => exact False.elim (Nat.lt_irrefl _ hab)
          | succ b' =>
            simp only [chain, Fin.cases_zero, Fin.cases_succ]
            have h0le : (w t).idx z0 ≤ (w t).idx b' :=
              (w t).strictMono_idx.monotone (Fin.mk_le_mk.mpr (Nat.zero_le b'.1))
            exact Nat.lt_of_lt_of_le hfirst_st (Nat.add_le_add_left h0le (d t))
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact False.elim (Nat.not_lt_zero _ hab)
          | succ b' =>
            simp only [chain, Fin.cases_succ]
            exact Nat.add_lt_add_left ((w t).strictMono_idx (Fin.succ_lt_succ_iff.mp hab)) (d t)
      · rcases Nat.eq_zero_or_pos r.1 with hr0 | hr_pos
        · have hr_eq : r = 0 := Fin.ext hr0
          have hsucc_eq : (⟨r.1 + 1, hr⟩ : Fin (l + 1)) = z0.succ :=
            Fin.ext (by simp only [Fin.val_succ, z0, hr0, Nat.zero_add])
          rw [hsucc_eq, hr_eq]
          simp only [chain, Fin.cases_zero, Fin.cases_succ]
          exact u.good_idx (Fin.zero_le 1) m
        · let prev : Fin l := ⟨r.1 - 1, by omega⟩
          let curr : Fin l := ⟨r.1, by omega⟩
          have hr_eq : r = prev.succ := Fin.ext (by simp only [Fin.val_succ, prev]; omega)
          have hsucc_eq : (⟨r.1 + 1, hr⟩ : Fin (l + 1)) = curr.succ := Fin.ext rfl
          rw [hsucc_eq, hr_eq]
          simp only [chain, Fin.cases_succ]
          simpa only [shiftSeq_apply] using
            (w t).good_idx (Fin.mk_le_mk.mpr (by omega)) m)
    (fun r ↦ by
      have ht_bound : d (t + 1) ≤ d (u.bound + 1) :=
        monotone_horizOffset Wl α (Nat.succ_le_succ (u.idx_le_bound 1))
      cases r using Fin.cases with
      | zero =>
        simp only [chain, Fin.cases_zero]
        exact Nat.le_trans (Nat.le_of_lt hfirst_st)
          (Nat.le_trans (Nat.le_of_lt (hfirst_lt t)) ht_bound)
      | succ r' =>
        simp only [chain, Fin.cases_succ]
        exact Nat.le_trans (Nat.add_le_add_left ((w t).idx_le_bound r') (d t)) ht_bound)

/-- Iterates horizontal length extension `\mathrm{DL}^*(k, 2) \to \mathrm{DL}^*(k, l)` across all
`l : ℕ`. -/
def strongDicksonWitnessOfTwo {k : ℕ}
    (W₂ : ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := 2) β) :
    ∀ (l : ℕ) (α : Fin k → ℕ → ℕ), StrongDicksonWitness (k := k) (l := l) α
  | 0, _ =>
      StrongDicksonWitness.mk' 0 Fin.elim0
        (isGoodChain_iff.mpr ⟨fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩) (fun r ↦ Fin.elim0 r)
  | 1, _ =>
      StrongDicksonWitness.mk' 0 (fun _ ↦ 0)
        (isGoodChain_iff.mpr ⟨fun r s hrs ↦ by
          have hrs_val : r.1 < s.1 := hrs
          have hr1 : r.1 < 1 := r.2
          have hs1 : s.1 < 1 := s.2
          omega, fun _ _ _ _ ↦ le_rfl⟩)
        (fun _ ↦ le_rfl)
  | 2, α => W₂ α
  | l + 3, α =>
      strongDicksonWitnessStepLen (by omega) W₂ (strongDicksonWitnessOfTwo W₂ (l + 2)) α

end HorizontalEngine

section StrongOneLengthL

/-- Pointwise agreement of `![β 0]` with `β : Fin 1 → ℕ → ℕ`. -/
theorem eq_vecOne_seq (β : Fin 1 → ℕ → ℕ) (m : Fin 1) (n : ℕ) :
    (![β 0] : Fin 1 → ℕ → ℕ) m n = β m n :=
  (Fin.forall_fin_one.mpr rfl : ∀ i : Fin 1, (![β 0] : Fin 1 → ℕ → ℕ) i n = β i n) m

/-- Computable `StrongDicksonWitness` for `\mathrm{DL}^*(1, l)` on `α : ℕ → ℕ` for every `l : ℕ`. -/
def strongDicksonWitnessOne (α : ℕ → ℕ) (l : ℕ) :
    StrongDicksonWitness (k := 1) (l := l) ![α] :=
  strongDicksonWitnessOfTwo
    (fun β ↦ (strongDicksonWitnessOneTwo (β 0)).congr (eq_vecOne_seq β)) l ![α]

/-- Extracted upper bound `M_α(1, l)` for `\mathrm{DL}^*(1, l)` on `α : ℕ → ℕ`. -/
def boundOne (α : ℕ → ℕ) (l : ℕ) : ℕ := (strongDicksonWitnessOne α l).bound

/-- Definitional unfolding of `Papers.arxiv_2204_11298.boundOne`. -/
theorem boundOne_def (α : ℕ → ℕ) (l : ℕ) : boundOne α l = (strongDicksonWitnessOne α l).bound := rfl

@[simp, grind =]
theorem bound_strongDicksonWitnessOne (α : ℕ → ℕ) (l : ℕ) :
    (strongDicksonWitnessOne α l).bound = boundOne α l := rfl

@[simp, grind =] theorem boundOne_zero (α : ℕ → ℕ) : boundOne α 0 = 0 := rfl
@[simp, grind =] theorem boundOne_one (α : ℕ → ℕ) : boundOne α 1 = 0 := rfl
@[simp, grind =] theorem boundOne_two (α : ℕ → ℕ) : boundOne α 2 = boundOneTwo α := rfl

/-- Cumulative tail offsets `S_0 = 0`, `S_{j+1} = S_j + boundOne (shiftNat α S_j) l`. -/
def cumOffsetOne (α : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      let s := cumOffsetOne α l j
      s + boundOne (shiftNat α s) l

@[simp, grind =] theorem cumOffsetOne_zero (α : ℕ → ℕ) (l : ℕ) : cumOffsetOne α l 0 = 0 := rfl

@[simp, grind =]
theorem cumOffsetOne_succ (α : ℕ → ℕ) (l j : ℕ) :
    cumOffsetOne α l (j + 1) =
      cumOffsetOne α l j + boundOne (shiftNat α (cumOffsetOne α l j)) l := rfl

private lemma shiftSeq_singleton_eq (α : ℕ → ℕ) (d : ℕ) :
    shiftSeq ![α] d = ![shiftNat α d] := by
  ext m n
  revert m
  refine Fin.forall_fin_one.mpr ?_
  simp only [shiftSeq_apply, vecOne_zero, shiftNat_apply]

private lemma horizOffset_one_eq_cumOffsetOne (α : ℕ → ℕ) (l : ℕ) :
    ∀ j : ℕ,
      horizOffset (strongDicksonWitnessOfTwo
        (fun β : Fin 1 → ℕ → ℕ ↦ (strongDicksonWitnessOneTwo (β 0)).congr (eq_vecOne_seq β)) l)
        ![α] j = cumOffsetOne α l j
  | 0 => rfl
  | j + 1 => by
      rw [horizOffset_succ, cumOffsetOne_succ, horizOffset_one_eq_cumOffsetOne α l j,
        shiftSeq_singleton_eq]
      rfl

private lemma cumOffsetOne_eq_sum (α : ℕ → ℕ) (l N : ℕ) :
    cumOffsetOne α l N = ∑ j ∈ Finset.range N, boundOne (shiftNat α (cumOffsetOne α l j)) l := by
  induction N with
  | zero => simp only [cumOffsetOne_zero, Finset.range_zero, Finset.sum_empty]
  | succ r ih => rw [cumOffsetOne_succ, Finset.sum_range_succ, ← ih]

/-- Recursive block-sum formula for `boundOne α (l + 1)` (`2 ≤ l`) with `N = α(i^{(1)}) + 2`. -/
theorem boundOne_succ_of_two_le (α : ℕ → ℕ) {l : ℕ} (hl : 2 ≤ l) :
    boundOne α (l + 1) =
      ∑ j ∈ Finset.range (α ((strongDicksonWitnessOne α l).idx ⟨0, by omega⟩) + 2),
        boundOne (shiftNat α (cumOffsetOne α l j)) l := by
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 2 := ⟨l - 2, by omega⟩
  let W₂ : ∀ β : Fin 1 → ℕ → ℕ, StrongDicksonWitness (k := 1) (l := 2) β :=
    fun β ↦ (strongDicksonWitnessOneTwo (β 0)).congr (eq_vecOne_seq β)
  let Wl := strongDicksonWitnessOfTwo W₂ (d + 2)
  change horizOffset Wl ![α]
    ((W₂ (fun m n ↦ (![α] : Fin 1 → ℕ → ℕ) m
      (horizOffset Wl ![α] n +
        (Wl (shiftSeq ![α] (horizOffset Wl ![α] n))).idx 0))).bound + 1) = _
  have hN : (W₂ (fun m n ↦ (![α] : Fin 1 → ℕ → ℕ) m
      (horizOffset Wl ![α] n +
        (Wl (shiftSeq ![α] (horizOffset Wl ![α] n))).idx 0))).bound + 1 =
      α ((strongDicksonWitnessOne α (d + 2)).idx ⟨0, by omega⟩) + 2 := by
    change α (0 + (strongDicksonWitnessOne α (d + 2)).idx 0) + 2 =
      α ((strongDicksonWitnessOne α (d + 2)).idx 0) + 2
    rw [Nat.zero_add]
  rw [hN, horizOffset_one_eq_cumOffsetOne, cumOffsetOne_eq_sum]

/-- Explicit block-sum formula for `M_α(1, 3)` with `M_j = α(S_j) + 1` and `N = α(i^{(1)}) + 2`. -/
theorem boundOne_three_eq (α : ℕ → ℕ) :
    boundOne α 3 =
      ∑ j ∈ Finset.range (α ((strongDicksonWitnessOneTwo α).idx 0) + 2),
        (α (cumOffsetOne α 2 j) + 1) := by
  rw [boundOne_succ_of_two_le α (le_refl 2)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp only [boundOne_two, boundOneTwo_eq, shiftNat_apply, Nat.add_zero]

/-- Strong one-sequence Dickson's lemma `\mathrm{DL}^*(1, l)` for every `α : ℕ → ℕ` and `l : ℕ`. -/
theorem dicksonStrongOne (α : ℕ → ℕ) (l : ℕ) :
    ∃ idx : Fin l → ℕ, IsBoundedGoodChain ![α] (boundOne α l) idx :=
  ⟨(strongDicksonWitnessOne α l).idx, (strongDicksonWitnessOne α l).isBoundedGoodChain⟩

/-- Explicit `l = 3` specialization `\mathrm{DL}^*(1, 3)` on `α : ℕ → ℕ`. -/
theorem dicksonStrongOne_three (α : ℕ → ℕ) :
    ∃ i₁ i₂ i₃ : ℕ,
      i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ boundOne α 3 ∧ α i₁ ≤ α i₂ ∧ α i₂ ≤ α i₃ :=
  let w := strongDicksonWitnessOne α 3
  ⟨w.idx 0, w.idx 1, w.idx 2, w.strictMono_idx (by decide), w.strictMono_idx (by decide),
    w.idx_le_bound 2, w.good_idx (by decide : (0 : Fin 3) ≤ 1) 0,
    w.good_idx (by decide : (1 : Fin 3) ≤ 2) 0⟩

/-- The alternating parity sequence `n ↦ n % 2` does not weakly increase on any consecutive
triple `i, i + 1, i + 2`. -/
theorem not_exists_consecutive_le_mod_two :
    ¬ ∃ i : ℕ, i % 2 ≤ (i + 1) % 2 ∧ (i + 1) % 2 ≤ (i + 2) % 2 := by
  rintro ⟨i, h₁, h₂⟩; omega

end StrongOneLengthL

section FiniteStolzenbergPigeonhole

/-- For `2 ≤ l`, `\mathrm{DL}(1, l)` implies `\mathrm{PH}(2, \mathbb{N}, l)` on any carrier `A`. -/
theorem pigeonholeInfSeqFinite_two_of_dicksonFinite_one {A : Type*} {l : ℕ} (hl : 2 ≤ l)
    (hDL : DicksonFinite 1 l) : PigeonholeInfSeqFinite A 2 l := by
  rw [pigeonholeInfSeqFinite_iff]
  intro α χ
  have hstep : ∀ m : ℕ,
      (∃ idx : Fin l → ℕ, StrictMono idx ∧ ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s))) ∨
        ∃ ones : Fin m → ℕ, StrictMono ones ∧ ∀ t : Fin m, χ (α (ones t)) = 1 := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩
    | succ m ih =>
      rcases ih with hfound | ⟨ones, hmono, hones⟩
      · exact Or.inl hfound
      · let d : ℕ := if hm : m = 0 then 0 else ones ⟨m - 1, by omega⟩ + 1
        obtain ⟨c, hc⟩ := dicksonFinite_iff_isGoodChain.mp hDL ![fun n ↦ (χ (α (d + n))).1]
        let last : Fin l := ⟨l - 1, by omega⟩
        rcases Decidable.eq_or_ne (χ (α (d + c last))) 0 with h0 | h1
        · refine Or.inl ⟨fun r ↦ d + c r, fun a b hab ↦ Nat.add_lt_add_left (hc.strictMono hab) d,
            fun r s ↦ ?_⟩
          have hcolor : ∀ q : Fin l, χ (α (d + c q)) = 0 := fun q ↦ by
            have hq : q ≤ last := Fin.mk_le_mk.mpr (by have := q.2; omega)
            have hle : (χ (α (d + c q))).1 ≤ (χ (α (d + c last))).1 := hc.le hq 0
            rw [h0, Fin.val_zero] at hle
            exact Fin.ext (by omega)
          rw [hcolor r, hcolor s]
        · have hlast1 : χ (α (d + c last)) = 1 := by
            have hlt2 := (χ (α (d + c last))).2
            have hne0 : (χ (α (d + c last))).1 ≠ 0 := fun hv ↦ h1 (Fin.ext hv)
            exact Fin.ext (by omega)
          let ones' : Fin (m + 1) → ℕ := fun t ↦
            if ht : t.1 < m then ones ⟨t.1, ht⟩ else d + c last
          refine Or.inr ⟨ones', fun a b hab ↦ ?_, fun t ↦ ?_⟩
          · have hab_val : a.1 < b.1 := hab
            by_cases hb : b.1 < m
            · have ha : a.1 < m := Nat.lt_trans hab_val hb
              simp only [ones', ha, hb, ↓reduceDIte]
              exact hmono (Fin.mk_lt_mk.mpr hab_val)
            · have hb_le : b.1 < m + 1 := b.2
              have ha : a.1 < m := by omega
              have hm_ne : m ≠ 0 := by omega
              simp only [ones', ha, hb, ↓reduceDIte]
              have hd_eq : d = ones ⟨m - 1, by omega⟩ + 1 := dite_eq_right hm_ne
              have hale : ones ⟨a.1, ha⟩ ≤ ones ⟨m - 1, by omega⟩ :=
                hmono.monotone (Fin.mk_le_mk.mpr (by omega))
              omega
          · by_cases ht : t.1 < m <;> simp only [ones', ht, ↓reduceDIte]
            · exact hones ⟨t.1, ht⟩
            · exact hlast1
  rcases hstep l with hfound | ⟨ones, hmono, hones⟩
  · exact hfound
  · exact ⟨ones, hmono, fun r s ↦ by rw [hones r, hones s]⟩

/-- For `2 ≤ l`, `\mathrm{DL}(1, l)` implies `\mathrm{PH}(2, \mathbb{N}, l)` on `ℕ → ℕ`. -/
theorem pigeonholeNatFinite_two_of_dicksonFinite_one {l : ℕ} (hl : 2 ≤ l)
    (hDL : DicksonFinite 1 l) : PigeonholeNatFinite 2 l :=
  pigeonholeInfSeqFinite_two_of_dicksonFinite_one hl hDL

/-- Recursive upper-bound accumulator for `\mathrm{PH}(2, \mathbb{N}, l)` iterating a
`\mathrm{DL}^*(1, l)` witness operator `W` across at most `rem` tails. -/
def pigeonholeTwoBoundAux {A : Type*} {l : ℕ} (hl : 2 ≤ l)
    (W : ∀ γ : ℕ → ℕ, StrongDicksonWitness (k := 1) (l := l) ![γ]) :
    ℕ → (ℕ → A) → (A → Fin 2) → ℕ
  | 0, _, _ => 0
  | rem + 1, α, χ =>
      let w := W (fun n ↦ (χ (α n)).1)
      let p := w.idx ⟨l - 1, by omega⟩
      if χ (α p) = 0 then w.bound
      else if rem = 0 then w.bound
      else w.bound + 1 + pigeonholeTwoBoundAux hl W rem (fun n ↦ α (p + 1 + n)) χ

private lemma exists_le_pigeonholeTwoBoundAux {A : Type*} {l : ℕ} (hl : 2 ≤ l)
    (W : ∀ γ : ℕ → ℕ, StrongDicksonWitness (k := 1) (l := l) ![γ]) :
    ∀ (rem : ℕ) (α : ℕ → A) (χ : A → Fin 2),
      (∃ idx : Fin l → ℕ, StrictMono idx ∧
          (∀ r : Fin l, idx r ≤ pigeonholeTwoBoundAux hl W rem α χ) ∧
          ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s))) ∨
        ∃ ones : Fin rem → ℕ, StrictMono ones ∧
          (∀ t : Fin rem, ones t ≤ pigeonholeTwoBoundAux hl W rem α χ) ∧
          ∀ t : Fin rem, χ (α (ones t)) = 1 := by
  intro rem
  induction rem with
  | zero =>
    intro α χ
    exact Or.inr ⟨Fin.elim0, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t, fun t ↦ Fin.elim0 t⟩
  | succ rem ih =>
    intro α χ
    let w := W (fun n ↦ (χ (α n)).1)
    let last : Fin l := ⟨l - 1, by omega⟩
    let p := w.idx last
    have hp_le : p ≤ w.bound := w.idx_le_bound last
    by_cases h0 : χ (α p) = 0
    · have hB : pigeonholeTwoBoundAux hl W (rem + 1) α χ = w.bound := by
        rw [pigeonholeTwoBoundAux]
        exact ite_eq_left h0
      rw [hB]
      refine Or.inl ⟨w.idx, w.strictMono_idx, w.idx_le_bound, fun r s ↦ ?_⟩
      have hcolor : ∀ q : Fin l, χ (α (w.idx q)) = 0 := fun q ↦ by
        have hq : q ≤ last := Fin.mk_le_mk.mpr (by have := q.2; omega)
        have hle : (χ (α (w.idx q))).1 ≤ (χ (α p)).1 := w.good_idx hq 0
        rw [h0, Fin.val_zero] at hle
        exact Fin.ext (by omega)
      rw [hcolor r, hcolor s]
    · have hp1 : χ (α p) = 1 := by
        have hlt2 := (χ (α p)).2
        have hne0 : (χ (α p)).1 ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
        exact Fin.ext (by omega)
      by_cases hrem : rem = 0
      · subst hrem
        have hB : pigeonholeTwoBoundAux hl W 1 α χ = w.bound := by
          rw [pigeonholeTwoBoundAux, ite_eq_right h0, ite_eq_left rfl]
        rw [hB]
        refine Or.inr ⟨fun _ ↦ p, fun a b hab ↦ ?_, fun _ ↦ hp_le, fun _ ↦ hp1⟩
        have hab_val : a.1 < b.1 := hab
        have ha := a.2; have hb := b.2; omega
      · let B' := pigeonholeTwoBoundAux hl W rem (fun n ↦ α (p + 1 + n)) χ
        have hB : pigeonholeTwoBoundAux hl W (rem + 1) α χ = w.bound + 1 + B' := by
          rw [pigeonholeTwoBoundAux, ite_eq_right h0, ite_eq_right hrem]
        rw [hB]
        rcases ih (fun n ↦ α (p + 1 + n)) χ with ⟨idx, hmono, hbd, hcol⟩ | ⟨ones, hmono, hbd, h1⟩
        · refine Or.inl ⟨fun r ↦ p + 1 + idx r,
            fun a b hab ↦ Nat.add_lt_add_left (hmono hab) (p + 1), fun r ↦ ?_, hcol⟩
          dsimp only [p] at hp_le ⊢
          have hr : idx r ≤ B' := hbd r
          omega
        · refine Or.inr ⟨Fin.cases p fun t ↦ p + 1 + ones t, fun a b hab ↦ ?_, fun t ↦ ?_,
            fun t ↦ ?_⟩
          · cases a using Fin.cases with
            | zero =>
              cases b using Fin.cases with
              | zero => exact False.elim (Nat.lt_irrefl _ hab)
              | succ b' => simp only [Fin.cases_zero, Fin.cases_succ]; omega
            | succ a' =>
              cases b using Fin.cases with
              | zero => exact False.elim (Nat.not_lt_zero _ hab)
              | succ b' =>
                simp only [Fin.cases_succ]
                exact Nat.add_lt_add_left (hmono (Fin.succ_lt_succ_iff.mp hab)) (p + 1)
          · dsimp only [p] at hp_le ⊢
            cases t using Fin.cases with
            | zero => simp only [Fin.cases_zero]; omega
            | succ t' =>
              simp only [Fin.cases_succ]
              have ht' : ones t' ≤ B' := hbd t'
              omega
          · cases t using Fin.cases with
            | zero => exact hp1
            | succ t' => simp only [Fin.cases_succ]; exact h1 t'

/-- Extracted bound for `\mathrm{PH}(2, \mathbb{N}, l)` built from `boundOne` across at most `l`
color-tail iterations. -/
def boundPigeonholeTwo {A : Type*} (α : ℕ → A) (χ : A → Fin 2) (l : ℕ) : ℕ :=
  if hl : 2 ≤ l then
    pigeonholeTwoBoundAux hl (fun γ ↦ strongDicksonWitnessOne γ l) l α χ
  else 0

/-- Bounded `2`-color pigeonhole principle on `ℕ → A` with bound `boundPigeonholeTwo α χ l`. -/
theorem pigeonholeInfSeqFinite_two_bound {A : Type*} {l : ℕ} (hl : 2 ≤ l)
    (α : ℕ → A) (χ : A → Fin 2) :
    ∃ idx : Fin l → ℕ,
      StrictMono idx ∧ (∀ r : Fin l, idx r ≤ boundPigeonholeTwo α χ l) ∧
        ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s)) := by
  simp only [boundPigeonholeTwo, hl, ↓reduceDIte]
  rcases exists_le_pigeonholeTwoBoundAux hl (fun γ ↦ strongDicksonWitnessOne γ l) l α χ with
    hfound | ⟨ones, hmono, hbd, h1⟩
  · exact hfound
  · exact ⟨ones, hmono, hbd, fun r s ↦ by rw [h1 r, h1 s]⟩

/-- Bounded `2`-color pigeonhole principle `\mathrm{PH}^*(2, \mathbb{N}, l)` on `α : ℕ → ℕ` with
bound `boundPigeonholeTwo α χ l` extracted from `boundOne`. -/
theorem pigeonholeNatFinite_two_bound {l : ℕ} (hl : 2 ≤ l) (α : ℕ → ℕ) (χ : ℕ → Fin 2) :
    ∃ idx : Fin l → ℕ,
      StrictMono idx ∧ (∀ r : Fin l, idx r ≤ boundPigeonholeTwo α χ l) ∧
        ∀ r s : Fin l, χ (α (idx r)) = χ (α (idx s)) :=
  pigeonholeInfSeqFinite_two_bound hl α χ

end FiniteStolzenbergPigeonhole

section VerticalEngineAndTwoTwo

/-- Builds a length-`2` `IsGoodChain` on `Fin (k + 1)` by splitting into the first `k` coordinates
and `Fin.last k`. -/
theorem IsGoodChain.pair_snoc {k : ℕ} {α : Fin (k + 1) → ℕ → ℕ} {i j : ℕ} (hij : i < j)
    (hinit : ∀ m : Fin k, α m.castSucc i ≤ α m.castSucc j)
    (hlast : α (Fin.last k) i ≤ α (Fin.last k) j) : IsGoodChain α ![i, j] :=
  IsGoodChain.pair_of_lt hij fun m ↦ Fin.lastCases hlast hinit m

/-- Early-stop witness extraction inside a single `(e + 2)`-chain block whenever the last
coordinate `α (Fin.last k)` at the block's first index is `≤ e`. -/
def earlyStopWitness {k : ℕ} {α : Fin (k + 1) → ℕ → ℕ} (d e : ℕ)
    (w : StrongDicksonWitness (k := k) (l := e + 2) (shiftSeq (fun m ↦ α m.castSucc) d))
    (hγ : α (Fin.last k) (d + w.idx 0) ≤ e) :
    StrongDicksonWitness (k := k + 1) (l := 2) α :=
  let γ := α (Fin.last k)
  let δ : ℕ → ℕ := fun t ↦ if ht : t < e + 2 then γ (d + w.idx ⟨t, ht⟩) else 0
  let asc := findAscent e δ (by simp only [δ, Nat.zero_lt_succ, ↓reduceDIte]; exact hγ)
  have hδ0 : δ 0 ≤ e := by simp only [δ, Nat.zero_lt_succ, ↓reduceDIte]; exact hγ
  have hq_lt : asc.1 < δ 0 + 1 := asc.2.1
  have hq1 : asc.1 < e + 2 := by omega
  have hq2 : asc.1 + 1 < e + 2 := by omega
  let r₁ : Fin (e + 2) := ⟨asc.1, hq1⟩
  let r₂ : Fin (e + 2) := ⟨asc.1 + 1, hq2⟩
  StrongDicksonWitness.mk' (d + w.bound) ![d + w.idx r₁, d + w.idx r₂]
    (IsGoodChain.pair_snoc
      (Nat.add_lt_add_left (w.strictMono_idx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self asc.1))) d)
      (fun m ↦ by simpa only [shiftSeq_apply] using w.good_idx (Fin.mk_le_mk.mpr (Nat.le_succ _)) m)
      (by simpa only [δ, hq1, hq2, ↓reduceDIte, γ] using asc.2.2))
    (Fin.forall_fin_two.mpr
      ⟨Nat.add_le_add_left (w.idx_le_bound r₁) d, Nat.add_le_add_left (w.idx_le_bound r₂) d⟩)

/-- Adaptive vertical tail-block sequence storing `(offset, len - 2)` and the corresponding
`StrongDicksonWitness` on the first `k` coordinates. -/
def vertTower {k : ℕ}
    (Wk : ∀ l : ℕ, 2 ≤ l → ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (αInit : Fin k → ℕ → ℕ) (γ : ℕ → ℕ) :
    ℕ → Σ p : ℕ × ℕ, StrongDicksonWitness (k := k) (l := p.2 + 2) (shiftSeq αInit p.1)
  | 0 => ⟨(0, 1), Wk 3 (by omega) αInit⟩
  | r + 1 =>
      let prev := vertTower Wk αInit γ r
      let d' := prev.1.1 + prev.2.bound
      let e' := γ (prev.1.1 + prev.2.idx 0) - 1
      ⟨(d', e'), Wk (e' + 2) (by omega) (shiftSeq αInit d')⟩

/-- Monotonicity of the cumulative offsets in `Papers.arxiv_2204_11298.vertTower`. -/
theorem monotone_vertTower_offset {k : ℕ}
    (Wk : ∀ l : ℕ, 2 ≤ l → ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (αInit : Fin k → ℕ → ℕ) (γ : ℕ → ℕ) :
    Monotone (fun r ↦ (vertTower Wk αInit γ r).1.1) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- Each block's leading index in `Papers.arxiv_2204_11298.vertTower` lies strictly below the next
cumulative offset. -/
theorem vertTower_first_lt_next_offset {k : ℕ}
    (Wk : ∀ l : ℕ, 2 ≤ l → ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (αInit : Fin k → ℕ → ℕ) (γ : ℕ → ℕ) (r : ℕ) :
    (vertTower Wk αInit γ r).1.1 + (vertTower Wk αInit γ r).2.idx 0 <
      (vertTower Wk αInit γ (r + 1)).1.1 := by
  let b := vertTower Wk αInit γ r
  have hlt01 : b.2.idx 0 < b.2.idx ⟨1, by omega⟩ :=
    b.2.strictMono_idx (Fin.mk_lt_mk.mpr zero_lt_one)
  have hle1 : b.2.idx ⟨1, by omega⟩ ≤ b.2.bound := b.2.idx_le_bound ⟨1, by omega⟩
  change b.1.1 + b.2.idx 0 < b.1.1 + b.2.bound; omega

/-- Structural finite-step vertical scan either stopping early when the last coordinate drops or
completing after `rem` monotone steps to apply `u`. -/
def vertScan {k : ℕ}
    (Wk : ∀ l : ℕ, 2 ≤ l → ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (α : Fin (k + 1) → ℕ → ℕ)
    (u : StrongDicksonWitness (k := k) (l := 2) (fun i r ↦
      α i.castSucc ((vertTower Wk (fun q ↦ α q.castSucc) (α (Fin.last k)) r).1.1 +
        (vertTower Wk (fun q ↦ α q.castSucc) (α (Fin.last k)) r).2.idx 0))) :
    ∀ (rem m : ℕ), m + rem = u.bound →
      2 ≤ α (Fin.last k) ((vertTower Wk (fun q ↦ α q.castSucc) (α (Fin.last k)) m).1.1 +
        (vertTower Wk (fun q ↦ α q.castSucc) (α (Fin.last k)) m).2.idx 0) →
      (∀ x y : ℕ, x ≤ y → y ≤ m →
        α (Fin.last k) ((vertTower Wk (fun q ↦ α q.castSucc) (α (Fin.last k)) x).1.1 +
          (vertTower Wk (fun q ↦ α q.castSucc) (α (Fin.last k)) x).2.idx 0) ≤
        α (Fin.last k) ((vertTower Wk (fun q ↦ α q.castSucc) (α (Fin.last k)) y).1.1 +
          (vertTower Wk (fun q ↦ α q.castSucc) (α (Fin.last k)) y).2.idx 0)) →
      StrongDicksonWitness (k := k + 1) (l := 2) α
  | 0, m, hm, _, hmono =>
      let αInit : Fin k → ℕ → ℕ := fun q ↦ α q.castSucc
      let γ : ℕ → ℕ := α (Fin.last k)
      let b := vertTower Wk αInit γ
      let firstIdx : ℕ → ℕ := fun r ↦ (b r).1.1 + (b r).2.idx 0
      have hfirst_strict : StrictMono firstIdx := fun r s hrs ↦
        Nat.lt_of_lt_of_le (vertTower_first_lt_next_offset Wk αInit γ r)
          (Nat.le_trans (monotone_vertTower_offset Wk αInit γ hrs) (Nat.le_add_right _ _))
      let s := u.idx 0
      let t := u.idx 1
      have hst : s < t := u.strictMono_idx (Fin.mk_lt_mk.mpr zero_lt_one)
      have ht_le : t ≤ m := by have hub := u.idx_le_bound 1; omega
      StrongDicksonWitness.mk' ((b (u.bound + 1)).1.1) ![firstIdx s, firstIdx t]
        (IsGoodChain.pair_snoc (hfirst_strict hst)
          (fun i ↦ u.good_idx (Fin.zero_le 1) i)
          (hmono s t (Nat.le_of_lt hst) ht_le))
        (by
          have ht_bound : (b (t + 1)).1.1 ≤ (b (u.bound + 1)).1.1 :=
            monotone_vertTower_offset Wk αInit γ (Nat.succ_le_succ (u.idx_le_bound 1))
          have hft_le : firstIdx t ≤ (b (u.bound + 1)).1.1 :=
            Nat.le_trans (Nat.le_of_lt (vertTower_first_lt_next_offset Wk αInit γ t)) ht_bound
          exact Fin.forall_fin_two.mpr
            ⟨Nat.le_trans (Nat.le_of_lt (hfirst_strict hst)) hft_le, hft_le⟩)
  | rem' + 1, m, hm, hge, hmono =>
      let αInit : Fin k → ℕ → ℕ := fun q ↦ α q.castSucc
      let γ : ℕ → ℕ := α (Fin.last k)
      let b := vertTower Wk αInit γ
      let firstIdx : ℕ → ℕ := fun r ↦ (b r).1.1 + (b r).2.idx 0
      if hdrop : γ (firstIdx (m + 1)) < γ (firstIdx m) then
        earlyStopWitness (b (m + 1)).1.1 (b (m + 1)).1.2 (b (m + 1)).2 (by
          change γ (firstIdx (m + 1)) ≤ γ (firstIdx m) - 1
          dsimp only [γ, firstIdx, b, αInit] at hdrop hge ⊢; omega)
      else
        vertScan Wk α u rem' (m + 1) (by omega)
          (by dsimp only [γ, firstIdx, b, αInit] at hdrop hge ⊢; omega)
          (fun x y hxy hym1 ↦ by
            rcases Nat.eq_or_lt_of_le hym1 with rfl | hylt
            · rcases Nat.eq_or_lt_of_le hxy with rfl | hxlt
              · exact le_rfl
              · have hxm := hmono x m (by omega) le_rfl
                dsimp only [γ, firstIdx, b, αInit] at hdrop ⊢; omega
            · exact hmono x y hxy (by omega))

/-- Vertical dimension-extension step `\forall l \ge 2, \mathrm{DL}^*(k, l) \to
\mathrm{DL}^*(k + 1, 2)`. -/
def strongDicksonWitnessSuccDimTwo {k : ℕ}
    (Wk : ∀ l : ℕ, 2 ≤ l → ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (α : Fin (k + 1) → ℕ → ℕ) : StrongDicksonWitness (k := k + 1) (l := 2) α :=
  let αInit : Fin k → ℕ → ℕ := fun m ↦ α m.castSucc
  let γ : ℕ → ℕ := α (Fin.last k)
  let b := vertTower Wk αInit γ
  let firstIdx : ℕ → ℕ := fun r ↦ (b r).1.1 + (b r).2.idx 0
  let u := Wk 2 (le_refl 2) (fun m r ↦ αInit m (firstIdx r))
  if h0 : γ (firstIdx 0) ≤ 1 then
    earlyStopWitness 0 1 (b 0).2 h0
  else
    vertScan Wk α u u.bound 0 (Nat.zero_add u.bound)
      (by dsimp only [γ, firstIdx, b, αInit] at h0 ⊢; omega)
      (fun x y hxy hy0 ↦ by
        have hx0 : x = 0 := by omega
        have hy0' : y = 0 := by omega
        rw [hx0, hy0'])

/-- Constructive witness operator `\forall l \ge 2, \mathrm{DL}^*(1, l) \to \mathrm{DL}^*(2, 2)`. -/
def strongDicksonWitnessTwoTwoOfForallOne
    (W₁ : ∀ l : ℕ, 2 ≤ l → ∀ γ : ℕ → ℕ, StrongDicksonWitness (k := 1) (l := l) ![γ])
    (α β : ℕ → ℕ) : StrongDicksonWitness (k := 2) (l := 2) ![α, β] :=
  strongDicksonWitnessSuccDimTwo
    (fun l hl δ ↦ (W₁ l hl (δ 0)).congr (eq_vecOne_seq δ)) ![α, β]

/-- Constructive implication `\forall l \ge 2, \mathrm{DL}^*(1, l) \to \mathrm{DL}^*(2, 2)`. -/
theorem dicksonStrongTwoTwo_of_forall_one
    (W₁ : ∀ l : ℕ, 2 ≤ l → ∀ γ : ℕ → ℕ, StrongDicksonWitness (k := 1) (l := l) ![γ])
    (α β : ℕ → ℕ) :
    ∃ i j : ℕ,
      i < j ∧ j ≤ (strongDicksonWitnessTwoTwoOfForallOne W₁ α β).bound ∧
        α i ≤ α j ∧ β i ≤ β j :=
  let w := strongDicksonWitnessTwoTwoOfForallOne W₁ α β
  ⟨w.idx 0, w.idx 1, w.strictMono_idx (Fin.mk_lt_mk.mpr zero_lt_one), w.idx_le_bound 1,
    w.good_idx (Fin.zero_le 1) 0, w.good_idx (Fin.zero_le 1) 1⟩

/-- Computable `StrongDicksonWitness` for `\mathrm{DL}^*(2, 2)` on `α, β : ℕ → ℕ`. -/
def strongDicksonWitnessTwoTwo (α β : ℕ → ℕ) :
    StrongDicksonWitness (k := 2) (l := 2) ![α, β] :=
  strongDicksonWitnessTwoTwoOfForallOne (fun l _ γ ↦ strongDicksonWitnessOne γ l) α β

/-- Cumulative block sum `\sum_{j=1}^K M_j` in `\mathrm{DL}^*(2, 2)`, satisfying
`j ≤ blockSumTwoTwo α β`. -/
def blockSumTwoTwo (α β : ℕ → ℕ) : ℕ := (strongDicksonWitnessTwoTwo α β).bound

/-- Definitional unfolding of `Papers.arxiv_2204_11298.blockSumTwoTwo`. -/
theorem blockSumTwoTwo_def (α β : ℕ → ℕ) :
    blockSumTwoTwo α β = (strongDicksonWitnessTwoTwo α β).bound := rfl

@[simp, grind =]
theorem bound_strongDicksonWitnessTwoTwo (α β : ℕ → ℕ) :
    (strongDicksonWitnessTwoTwo α β).bound = blockSumTwoTwo α β := rfl

/-- Strict upper bound `M_{α, β}(2, 2) := blockSumTwoTwo α β + 1` for `\mathrm{DL}^*(2, 2)`. -/
def boundTwoTwo (α β : ℕ → ℕ) : ℕ := blockSumTwoTwo α β + 1

/-- Definitional unfolding of `Papers.arxiv_2204_11298.boundTwoTwo`. -/
theorem boundTwoTwo_def (α β : ℕ → ℕ) : boundTwoTwo α β = blockSumTwoTwo α β + 1 := rfl

@[simp, grind =]
theorem boundTwoTwo_eq (α β : ℕ → ℕ) : boundTwoTwo α β = blockSumTwoTwo α β + 1 := rfl

/-- Inclusive-bound form of `\mathrm{DL}^*(2, 2)`: there exist `i < j ≤ blockSumTwoTwo α β` with
`α i ≤ α j` and `β i ≤ β j`. -/
theorem dicksonStrongTwoTwo_le_blockSum (α β : ℕ → ℕ) :
    ∃ i j : ℕ, i < j ∧ j ≤ blockSumTwoTwo α β ∧ α i ≤ α j ∧ β i ≤ β j :=
  dicksonStrongTwoTwo_of_forall_one (fun l _ γ ↦ strongDicksonWitnessOne γ l) α β

/-- Strong two-sequence theorem `\mathrm{DL}^*(2, 2)`: there exist `i < j < boundTwoTwo α β` with
`α i ≤ α j` and `β i ≤ β j`. -/
theorem dicksonStrongTwoTwo (α β : ℕ → ℕ) :
    ∃ i j : ℕ, i < j ∧ j < boundTwoTwo α β ∧ α i ≤ α j ∧ β i ≤ β j := by
  obtain ⟨i, j, hij, hj, hα, hβ⟩ := dicksonStrongTwoTwo_le_blockSum α β
  exact ⟨i, j, hij, Nat.lt_succ_of_le hj, hα, hβ⟩

private lemma bound_succ_dim_two_of_le_one {k : ℕ}
    (Wk : ∀ l : ℕ, 2 ≤ l → ∀ β : Fin k → ℕ → ℕ, StrongDicksonWitness (k := k) (l := l) β)
    (α : Fin (k + 1) → ℕ → ℕ)
    (h : α (Fin.last k) ((Wk 3 (by omega) (fun m ↦ α m.castSucc)).idx 0) ≤ 1) :
    (strongDicksonWitnessSuccDimTwo Wk α).bound =
      (Wk 3 (by omega) (fun m ↦ α m.castSucc)).bound := by
  let b0 := vertTower Wk (fun m ↦ α m.castSucc) (α (Fin.last k)) 0
  have hcond : α (Fin.last k) (b0.1.1 + b0.2.idx 0) ≤ 1 := by
    change α (Fin.last k) (0 + (Wk 3 _ (fun m ↦ α m.castSucc)).idx 0) ≤ 1
    rw [Nat.zero_add]
    exact h
  change (if h0 : α (Fin.last k) (b0.1.1 + b0.2.idx 0) ≤ 1 then
      earlyStopWitness 0 1 b0.2 h0 else _).bound = _
  rw [dite_eq_left hcond]
  exact Nat.zero_add _

/-- Early-stop `K = 1` equation: if `β(i_1^{(1)}) ≤ 1`, then `blockSumTwoTwo α β = boundOne α 3`. -/
theorem blockSumTwoTwo_of_le_one (α β : ℕ → ℕ)
    (hβ : β ((strongDicksonWitnessOne α 3).idx 0) ≤ 1) :
    blockSumTwoTwo α β = boundOne α 3 :=
  bound_succ_dim_two_of_le_one
    (fun l _ δ ↦ (strongDicksonWitnessOne (δ 0) l).congr (eq_vecOne_seq δ)) ![α, β] hβ

/-- Sharpness counterexample on `α = (1, 0, 0, …)` and `β = (0, 1, 0, …)` showing that
`blockSumTwoTwo α β = 3` and no pair `i < j < 3` is simultaneously good for `α` and `β`. -/
theorem exists_not_lt_blockSumTwoTwo :
    ∃ α β : ℕ → ℕ,
      blockSumTwoTwo α β = 3 ∧
        ¬ ∃ i j : ℕ, i < j ∧ j < blockSumTwoTwo α β ∧ α i ≤ α j ∧ β i ≤ β j := by
  let α : ℕ → ℕ := fun n ↦ if n = 0 then 1 else 0
  let β : ℕ → ℕ := fun n ↦ if n = 1 then 1 else 0
  have hβ_le : ∀ n : ℕ, β n ≤ 1 := fun n ↦ by dsimp only [β]; split_ifs <;> omega
  have hi0 : (strongDicksonWitnessOneTwo α).idx 0 = 1 := by
    let asc := findAscent (α 0) α le_rfl
    have hlt : asc.1 < 2 := asc.2.1
    have hle : α asc.1 ≤ α (asc.1 + 1) := asc.2.2
    have hne0 : asc.1 ≠ 0 := by intro h; rw [h] at hle; exact absurd hle (by decide)
    change asc.1 = 1; omega
  have hb3 : boundOne α 3 = 3 := by
    rw [boundOne_three_eq, hi0]
    have hα1 : α 1 = 0 := rfl
    rw [hα1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [cumOffsetOne_zero, cumOffsetOne_succ, boundOne_two, boundOneTwo_eq, shiftNat_zero]
    decide
  have hblock : blockSumTwoTwo α β = 3 := by
    rw [blockSumTwoTwo_of_le_one α β (hβ_le _), hb3]
  refine ⟨α, β, hblock, ?_⟩
  rintro ⟨i, j, hij, hj, hα, hβ⟩
  rw [hblock] at hj
  have hcases : i = 0 ∧ (j = 1 ∨ j = 2) ∨ i = 1 ∧ j = 2 := by omega
  rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hα (by decide)
  · exact absurd hα (by decide)
  · exact absurd hβ (by decide)

end VerticalEngineAndTwoTwo

section TwoLengthLAndGeneral

/-- Pointwise agreement of `![δ 0, δ 1]` with `δ : Fin 2 → ℕ → ℕ`. -/
theorem eq_vecTwo_seq (δ : Fin 2 → ℕ → ℕ) (m : Fin 2) (n : ℕ) :
    (![δ 0, δ 1] : Fin 2 → ℕ → ℕ) m n = δ m n :=
  (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩ : ∀ i : Fin 2, (![δ 0, δ 1] : Fin 2 → ℕ → ℕ) i n = δ i n) m

/-- Computable `StrongDicksonWitness` for `\mathrm{DL}^*(2, l)` on `α, β : ℕ → ℕ` across `l : ℕ`. -/
def strongDicksonWitnessTwo (α β : ℕ → ℕ) (l : ℕ) :
    StrongDicksonWitness (k := 2) (l := l) ![α, β] :=
  strongDicksonWitnessOfTwo
    (fun δ ↦ (strongDicksonWitnessTwoTwo (δ 0) (δ 1)).congr (eq_vecTwo_seq δ)) l ![α, β]

/-- Extracted upper bound `M_{α, β}(2, l)` for `\mathrm{DL}^*(2, l)`. -/
def boundTwo (α β : ℕ → ℕ) (l : ℕ) : ℕ := (strongDicksonWitnessTwo α β l).bound

/-- Definitional unfolding of `Papers.arxiv_2204_11298.boundTwo`. -/
theorem boundTwo_def (α β : ℕ → ℕ) (l : ℕ) :
    boundTwo α β l = (strongDicksonWitnessTwo α β l).bound := rfl

@[simp, grind =]
theorem bound_strongDicksonWitnessTwo (α β : ℕ → ℕ) (l : ℕ) :
    (strongDicksonWitnessTwo α β l).bound = boundTwo α β l := rfl

@[simp, grind =] theorem boundTwo_zero (α β : ℕ → ℕ) : boundTwo α β 0 = 0 := rfl
@[simp, grind =] theorem boundTwo_one (α β : ℕ → ℕ) : boundTwo α β 1 = 0 := rfl
@[simp, grind =] theorem boundTwo_two (α β : ℕ → ℕ) : boundTwo α β 2 = blockSumTwoTwo α β := rfl

/-- Cumulative tail offsets `T_0 = 0`,
`T_{n+1} = T_n + boundTwo (shiftNat α T_n) (shiftNat β T_n) l`. -/
def cumOffsetTwo (α β : ℕ → ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
      let t := cumOffsetTwo α β l n
      t + boundTwo (shiftNat α t) (shiftNat β t) l

@[simp, grind =] theorem cumOffsetTwo_zero (α β : ℕ → ℕ) (l : ℕ) : cumOffsetTwo α β l 0 = 0 := rfl

@[simp, grind =]
theorem cumOffsetTwo_succ (α β : ℕ → ℕ) (l n : ℕ) :
    cumOffsetTwo α β l (n + 1) =
      cumOffsetTwo α β l n +
        boundTwo (shiftNat α (cumOffsetTwo α β l n)) (shiftNat β (cumOffsetTwo α β l n)) l := rfl

private lemma shiftSeq_pair_eq (α β : ℕ → ℕ) (d : ℕ) :
    shiftSeq ![α, β] d = ![shiftNat α d, shiftNat β d] := by
  ext m r
  revert m
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp only [shiftSeq_apply, vecTwo_zero, vecTwo_one, shiftNat_apply]

private lemma horizOffset_two_eq_cumOffsetTwo (α β : ℕ → ℕ) (l : ℕ) :
    ∀ n : ℕ,
      horizOffset (strongDicksonWitnessOfTwo
        (fun δ : Fin 2 → ℕ → ℕ ↦
          (strongDicksonWitnessTwoTwo (δ 0) (δ 1)).congr (eq_vecTwo_seq δ)) l) ![α, β] n =
        cumOffsetTwo α β l n
  | 0 => rfl
  | n + 1 => by
      rw [horizOffset_succ, cumOffsetTwo_succ, horizOffset_two_eq_cumOffsetTwo α β l n,
        shiftSeq_pair_eq]
      rfl

/-- Horizontal block-sum formula for `boundTwo α β (l + 1)` (`2 ≤ l`). -/
theorem boundTwo_succ_of_two_le (α β : ℕ → ℕ) {l : ℕ} (hl : 2 ≤ l) :
    let p : ℕ → ℕ := fun n ↦
      cumOffsetTwo α β l n +
        (strongDicksonWitnessTwo (shiftNat α (cumOffsetTwo α β l n))
          (shiftNat β (cumOffsetTwo α β l n)) l).idx ⟨0, by omega⟩
    boundTwo α β (l + 1) =
      ∑ n ∈ Finset.range (boundTwoTwo (fun n ↦ α (p n)) (fun n ↦ β (p n))),
        boundTwo (shiftNat α (cumOffsetTwo α β l n)) (shiftNat β (cumOffsetTwo α β l n)) l := by
  intro p
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 2 := ⟨l - 2, by omega⟩
  let W₂ : ∀ δ : Fin 2 → ℕ → ℕ, StrongDicksonWitness (k := 2) (l := 2) δ :=
    fun δ ↦ (strongDicksonWitnessTwoTwo (δ 0) (δ 1)).congr (eq_vecTwo_seq δ)
  let Wl := strongDicksonWitnessOfTwo W₂ (d + 2)
  have hfun : (fun m n ↦ (![α, β] : Fin 2 → ℕ → ℕ) m
      (horizOffset Wl ![α, β] n + (Wl (shiftSeq ![α, β] (horizOffset Wl ![α, β] n))).idx 0)) =
      (fun m n ↦ (![α, β] : Fin 2 → ℕ → ℕ) m (p n)) := by
    ext m n
    refine congrArg ((![α, β] : Fin 2 → ℕ → ℕ) m) ?_
    have h_off := horizOffset_two_eq_cumOffsetTwo α β (d + 2) n
    dsimp only [Wl, p]
    rw [h_off, shiftSeq_pair_eq]
    rfl
  change horizOffset Wl ![α, β]
    ((W₂ (fun m n ↦ (![α, β] : Fin 2 → ℕ → ℕ) m
      (horizOffset Wl ![α, β] n +
        (Wl (shiftSeq ![α, β] (horizOffset Wl ![α, β] n))).idx 0))).bound + 1) = _
  rw [hfun]
  have hK : (W₂ (fun m n ↦ (![α, β] : Fin 2 → ℕ → ℕ) m (p n))).bound + 1 =
      boundTwoTwo (fun n ↦ α (p n)) (fun n ↦ β (p n)) := rfl
  rw [hK, horizOffset_two_eq_cumOffsetTwo]
  induction (boundTwoTwo (fun n ↦ α (p n)) (fun n ↦ β (p n))) with
  | zero => simp only [cumOffsetTwo_zero, Finset.range_zero, Finset.sum_empty]
  | succ r ih => rw [cumOffsetTwo_succ, Finset.sum_range_succ, ← ih]

/-- Strong two-sequence Dickson's lemma `\mathrm{DL}^*(2, l)` for all `α, β : ℕ → ℕ` and `l : ℕ`. -/
theorem dicksonStrongTwo (α β : ℕ → ℕ) (l : ℕ) :
    ∃ idx : Fin l → ℕ, IsBoundedGoodChain ![α, β] (boundTwo α β l) idx :=
  ⟨(strongDicksonWitnessTwo α β l).idx, (strongDicksonWitnessTwo α β l).isBoundedGoodChain⟩

/-- Explicit `l = 3` specialization `\mathrm{DL}^*(2, 3)` on `α, β : ℕ → ℕ`. -/
theorem dicksonStrongTwo_three (α β : ℕ → ℕ) :
    ∃ i₁ i₂ i₃ : ℕ,
      i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ boundTwo α β 3 ∧
        α i₁ ≤ α i₂ ∧ α i₂ ≤ α i₃ ∧ β i₁ ≤ β i₂ ∧ β i₂ ≤ β i₃ :=
  let w := strongDicksonWitnessTwo α β 3
  ⟨w.idx 0, w.idx 1, w.idx 2, w.strictMono_idx (by decide), w.strictMono_idx (by decide),
    w.idx_le_bound 2, w.good_idx (by decide : (0 : Fin 3) ≤ 1) 0,
    w.good_idx (by decide : (1 : Fin 3) ≤ 2) 0, w.good_idx (by decide : (0 : Fin 3) ≤ 1) 1,
    w.good_idx (by decide : (1 : Fin 3) ≤ 2) 1⟩

/-- Computable length-`2` witness `StrongDicksonWitness (k := k) (l := 2) α` across all `k : ℕ`. -/
def strongDicksonWitnessDimTwo :
    ∀ (k : ℕ) (α : Fin k → ℕ → ℕ), StrongDicksonWitness (k := k) (l := 2) α
  | 0, _ =>
      StrongDicksonWitness.mk' 1 Fin.val
        (isGoodChain_iff.mpr ⟨fun _ _ h ↦ h, fun _ _ _ m ↦ Fin.elim0 m⟩)
        (fun r ↦ Nat.le_of_lt_succ r.2)
  | 1, α =>
      (strongDicksonWitnessOneTwo (α 0)).congr (eq_vecOne_seq α)
  | k + 2, α =>
      strongDicksonWitnessSuccDimTwo
        (fun l _ β ↦ strongDicksonWitnessOfTwo (strongDicksonWitnessDimTwo (k + 1)) l β) α

/-- General computable witness for `\mathrm{DL}^*(k, l)` across all dimensions `k : ℕ` and chain
lengths `l : ℕ`. -/
def strongDicksonWitness (k l : ℕ) (α : Fin k → ℕ → ℕ) :
    StrongDicksonWitness (k := k) (l := l) α :=
  strongDicksonWitnessOfTwo (strongDicksonWitnessDimTwo k) l α

/-- Constructive proof of all finite cases `\mathrm{DL}(k, l)` (`DicksonFinite k l`) of Dickson's
lemma via witness erasure from `strongDicksonWitness`. -/
theorem dicksonFinite (k l : ℕ) : DicksonFinite k l :=
  DicksonFinite.of_strong (strongDicksonWitness k l)

end TwoLengthLAndGeneral

end Papers.arxiv_2204_11298
