module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v6 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.Padics.PadicVal.Defs
import TauCeti.Computability.Primrec.Bitwise

/-!
# Binary Support Functions, Apartness, Binary Blocks, and Parity Coloring

This module formalizes the binary-expansion support functions, binary apartness relations,
dyadic block intervals, weak apartness, and the binary-ones parity request coloring from
Section 2 of Yuke Liao's paper (`arXiv:2206.06859v6`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `mu` and `lam` extract the highest and lowest set-bit indices of a positive natural number
  via `Nat.log 2` and `padicValNat 2`, agreeing with the maximum and minimum exponents in a
  nonempty sum of distinct powers of `2` (`mu_sum_two_pow`, `lam_sum_two_pow`).
- `BinaryApart` and `HasApartness` formalize the binary apartness relation $x \ll y$
  ($0 < x$, $0 < y$, and $\mu(x) < \lambda(y)$), together with additivity formulas for $\lambda$
  and $\mu$ on binary-apart pairs and finite binary-apart chains.
- `bitBlock` and `bitBlockLe` represent the dyadic blocks
  $B^n = \{x \in \mathbb{Z}^+ : \mu(x) = n\}$ and
  $B^{\le n} = \{x \in \mathbb{Z}^+ : \mu(x) \le n\}$ as finite intervals.
- `HasWeakApartness` formalizes weak apartness ($|B^m \cap A| \le 1$ for every $m$ and at most
  two positive elements of $A$ sharing any given $\lambda$-value), along with its implication
  from apartness and the growth of $\lambda(x)$ as $x \to \infty$ in $A$.
- `binaryOnesParity` and `example_2_2` construct the primitive-recursive `{0, 1}`-coloring by the
  parity of binary digit `1`s and prove $c(w) \neq c(w + 2^n)$ whenever $n < \lambda(w)$.

## Main declarations

- `Papers.arxiv_2206_06859.mu`, `Papers.arxiv_2206_06859.lam`,
  `Papers.arxiv_2206_06859.primrec_mu`, `Papers.arxiv_2206_06859.primrec_lam`: highest and
  lowest binary bit positions of a positive integer and their primitive-recursiveness.
- `Papers.arxiv_2206_06859.BinaryApart`, `Papers.arxiv_2206_06859.HasApartness`: binary
  apartness $x \ll y$ on positive integers and apartness of subsets of `ℕ`.
- `Papers.arxiv_2206_06859.bitBlock`, `Papers.arxiv_2206_06859.bitBlockLe`: dyadic blocks
  $B^n$ and $B^{\le n}$.
- `Papers.arxiv_2206_06859.HasWeakApartness`,
  `Papers.arxiv_2206_06859.not_hasWeakApartness_iff`: weak apartness, its witness negation,
  and its asymptotic $\lambda$-bound `HasWeakApartness.exists_gt_lam_gt`.
- `Papers.arxiv_2206_06859.binaryOnesParity`, `Papers.arxiv_2206_06859.example_2_2`:
  parity of binary `1`-digits and separation of $w$ from $w + 2^n$ for $n < \lambda(w)$.

## Source correspondence

- Definition 2.1 (`mypaper_test.tex:164–180`, `arXiv:2206.06859v6`): `mu`, `lam`,
  `mu_sum_two_pow`, `lam_sum_two_pow`, `BinaryApart`, `HasApartness`, `bitBlock`, `bitBlockLe`,
  `HasWeakApartness`, `HasWeakApartness.exists_gt_lam_gt`.
- Example 2.2 (`mypaper_test.tex:194–198`, `arXiv:2206.06859v6`): `binaryOnesParity`,
  `primrec_binaryOnesParity`, `computable_binaryOnesParity`, `binaryOnesParity_two`,
  `binaryOnesParity_three`, `binaryOnesParity_four`, `binaryOnesParity_five`, `example_2_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06859

/-! ### Highest and lowest binary bit positions -/

/-- Highest binary bit index $\mu(x) = \lfloor \log_2 x \rfloor$ on positive integers (taking
the totalized value `0` at `0`). -/
def mu (x : ℕ) : ℕ :=
  Nat.log 2 x

/-- Unfolding identity for `mu` in terms of `Nat.log 2`. -/
theorem mu_def (x : ℕ) : mu x = Nat.log 2 x := by
  rfl

/-- The totalized value of `mu` at `0` is `0`. -/
@[simp]
theorem mu_zero : mu 0 = 0 := by
  exact Nat.log_zero_right 2

/-- The highest binary bit index of `1 = 2 ^ 0` is `0`. -/
@[simp]
theorem mu_one : mu 1 = 0 := by
  exact Nat.log_one_right 2

/-- For every `n : ℕ`, the highest binary bit index of `2 ^ n` is `n`. -/
@[simp]
theorem mu_two_pow (n : ℕ) : mu (2 ^ n) = n := by
  exact Nat.log_pow Nat.one_lt_two n

/-- Every positive integer `x` is at least `2 ^ mu x`. -/
theorem two_pow_mu_le {x : ℕ} (hx : 0 < x) : 2 ^ mu x ≤ x := by
  exact Nat.pow_log_le_self 2 hx.ne'

/-- Every natural number `x` is strictly below `2 ^ (mu x + 1)`. -/
theorem lt_two_pow_mu_succ (x : ℕ) : x < 2 ^ (mu x + 1) := by
  exact Nat.lt_pow_succ_log_self Nat.one_lt_two x

/-- Characterization of `mu x = n` for positive `x` by the dyadic interval
`[2 ^ n, 2 ^ (n + 1))`. -/
theorem mu_eq_iff {x n : ℕ} (hx : 0 < x) :
    mu x = n ↔ 2 ^ n ≤ x ∧ x < 2 ^ (n + 1) := by
  exact Nat.log_eq_iff (Or.inr ⟨Nat.one_lt_two, hx.ne'⟩)

/-- Monotonicity of `mu`. -/
theorem mu_mono {x y : ℕ} (h : x ≤ y) : mu x ≤ mu y := by
  exact Nat.log_mono_right h

private theorem sum_range_two_pow_lt (k : ℕ) :
    ∑ i ∈ Finset.range k, 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- For any nonempty finite set `S` of exponents, `mu (∑ n ∈ S, 2 ^ n)` is the maximum element
of `S`. -/
theorem mu_sum_two_pow {S : Finset ℕ} (hS : S.Nonempty) :
    mu (∑ n ∈ S, 2 ^ n) = S.max' hS := by
  let m := S.max' hS
  have hm : m ∈ S := Finset.max'_mem S hS
  have hle : 2 ^ m ≤ ∑ n ∈ S, 2 ^ n :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm
  have hpos : 0 < ∑ n ∈ S, 2 ^ n := lt_of_lt_of_le (by positivity) hle
  have hsub : S ⊆ Finset.range (m + 1) := by
    intro n hn
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_max' S n hn))
  have hlt : ∑ n ∈ S, 2 ^ n < 2 ^ (m + 1) :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub) (sum_range_two_pow_lt (m + 1))
  exact (mu_eq_iff hpos).2 ⟨hle, hlt⟩

private theorem bitIndices_ne_nil_of_pos {m : ℕ} (hm : 0 < m) : m.bitIndices ≠ [] := by
  intro hnil
  have hsum := Nat.sum_map_two_pow_bitIndices m
  rw [hnil] at hsum
  simp only [List.map_nil, List.sum_nil] at hsum
  omega

private theorem mu_eq_headI_reverse_bitIndices (x : ℕ) :
    mu x = x.bitIndices.reverse.headI := by
  induction x using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · cases b <;> simp [Nat.bit]
    · have hmu : mu (Nat.bit b m) = mu m + 1 := Nat.log_two_bit hm.ne'
      have hne : m.bitIndices.reverse ≠ [] :=
        List.reverse_ne_nil_iff.2 (bitIndices_ne_nil_of_pos hm)
      cases hrev : m.bitIndices.reverse with
      | nil => exact absurd hrev hne
      | cons a R =>
        rw [hmu, ih, hrev]
        cases b <;> simp [← List.map_reverse, hrev]

/-- `mu` is primitive recursive. -/
theorem primrec_mu : Primrec mu := by
  refine (Primrec.list_headI.comp
    (Primrec.list_reverse.comp Primrec.nat_bitIndices)).of_eq fun x ↦ ?_
  exact (mu_eq_headI_reverse_bitIndices x).symm

/-- `mu` is total computable (recursive). -/
theorem computable_mu : Computable mu :=
  primrec_mu.to_comp

/-- Lowest binary bit index $\lambda(x) = v_2(x)$ on positive integers (taking the totalized
value `0` at `0`). -/
def lam (x : ℕ) : ℕ :=
  padicValNat 2 x

/-- Unfolding identity for `lam` in terms of `padicValNat 2`. -/
theorem lam_def (x : ℕ) : lam x = padicValNat 2 x := by
  rfl

/-- The totalized value of `lam` at `0` is `0`. -/
@[simp]
theorem lam_zero : lam 0 = 0 := by
  rw [lam, Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  simp

/-- The lowest binary bit index of `1 = 2 ^ 0` is `0`. -/
@[simp]
theorem lam_one : lam 1 = 0 := by
  rw [lam, Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
  simp

/-- For every `n : ℕ`, the lowest binary bit index of `2 ^ n` is `n`. -/
@[simp]
theorem lam_two_pow (n : ℕ) : lam (2 ^ n) = n := by
  rw [lam, Nat.padicValNat_def, multiplicity_base_pow Nat.one_lt_two]

/-- Strict positivity of `lam x` (or any strict lower bound `n < lam x`) forces `0 < x`. -/
theorem pos_of_lt_lam {n x : ℕ} (h : n < lam x) : 0 < x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp at h
  · exact hx

/-- `2 ^ lam x` divides `x` for every `x : ℕ`. -/
theorem two_pow_lam_dvd (x : ℕ) : 2 ^ lam x ∣ x := by
  exact ⟨x.divMaxPow 2, ((mul_comm _ _).trans (Nat.divMaxPow_mul_pow_padicValNat 2 x)).symm⟩

private theorem two_pow_dvd_iff_le_lam {k x : ℕ} (hx : 0 < x) :
    2 ^ k ∣ x ↔ k ≤ lam x := by
  rw [lam, Nat.padicValNat_def]
  exact Nat.pow_dvd_iff_le_multiplicity (by decide) hx.ne'

/-- For positive `x`, `2 ^ (lam x + 1)` does not divide `x`. -/
theorem not_two_pow_lam_succ_dvd {x : ℕ} (hx : 0 < x) : ¬ 2 ^ (lam x + 1) ∣ x := by
  rw [two_pow_dvd_iff_le_lam hx]
  omega

/-- For positive `x`, `n < lam x` iff `2 ^ (n + 1) ∣ x`. -/
theorem lt_lam_iff_dvd {n x : ℕ} (hx : 0 < x) : n < lam x ↔ 2 ^ (n + 1) ∣ x := by
  rw [two_pow_dvd_iff_le_lam hx]
  omega

/-- Any strict bound `n < lam x` implies `2 ^ (n + 1) ∣ x` (automatically ensuring `0 < x`). -/
theorem two_pow_succ_dvd_of_lt_lam {n x : ℕ} (h : n < lam x) : 2 ^ (n + 1) ∣ x :=
  (lt_lam_iff_dvd (pos_of_lt_lam h)).1 h

/-- Characterization of `lam x = l` for positive `x` by exact divisibility by `2 ^ l`. -/
theorem lam_eq_iff {x l : ℕ} (hx : 0 < x) :
    lam x = l ↔ 2 ^ l ∣ x ∧ ¬ 2 ^ (l + 1) ∣ x := by
  rw [two_pow_dvd_iff_le_lam hx, two_pow_dvd_iff_le_lam hx]
  omega

/-- For every positive integer `x`, the lowest set bit is at most the highest set bit. -/
theorem lam_le_mu {x : ℕ} (hx : 0 < x) : lam x ≤ mu x :=
  Nat.le_log_of_pow_le Nat.one_lt_two (Nat.le_of_dvd hx (two_pow_lam_dvd x))

/-- Ultrametric identity for `lam`: if `0 < x`, `0 < y`, and `lam x < lam y`, then
`lam (x + y) = lam x`. -/
theorem lam_add_of_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : lam x < lam y) :
    lam (x + y) = lam x := by
  rw [lam_eq_iff (add_pos hx hy)]
  have hdvd_y_succ : 2 ^ (lam x + 1) ∣ y := (lt_lam_iff_dvd hy).1 h
  have hdvd_y : 2 ^ lam x ∣ y :=
    dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ (lam x))) hdvd_y_succ
  refine ⟨Nat.dvd_add (two_pow_lam_dvd x) hdvd_y, fun hdvd_sum ↦ ?_⟩
  exact not_two_pow_lam_succ_dvd hx ((Nat.dvd_add_iff_left hdvd_y_succ).2 hdvd_sum)

/-- For any nonempty finite set `S` of exponents, `lam (∑ n ∈ S, 2 ^ n)` is the minimum element
of `S`. -/
theorem lam_sum_two_pow {S : Finset ℕ} (hS : S.Nonempty) :
    lam (∑ n ∈ S, 2 ^ n) = S.min' hS := by
  let l := S.min' hS
  have hl : l ∈ S := Finset.min'_mem S hS
  have hle : 2 ^ l ≤ ∑ n ∈ S, 2 ^ n :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl
  have hpos : 0 < ∑ n ∈ S, 2 ^ n := lt_of_lt_of_le (by positivity) hle
  rw [lam_eq_iff hpos]
  have hdvd : 2 ^ l ∣ ∑ n ∈ S, 2 ^ n :=
    Finset.dvd_sum fun n hn ↦ Nat.pow_dvd_pow 2 (Finset.min'_le S n hn)
  refine ⟨hdvd, fun hdvd_succ ↦ ?_⟩
  have hsplit : ∑ n ∈ S, 2 ^ n = 2 ^ l + ∑ n ∈ S.erase l, 2 ^ n :=
    (Finset.add_sum_erase S (fun n ↦ 2 ^ n) hl).symm
  have hdvd_rest : 2 ^ (l + 1) ∣ ∑ n ∈ S.erase l, 2 ^ n := by
    refine Finset.dvd_sum fun n hn ↦ ?_
    have hne : n ≠ l := (Finset.mem_erase.1 hn).1
    have hmin : l ≤ n := Finset.min'_le S n (Finset.mem_erase.1 hn).2
    exact Nat.pow_dvd_pow 2 (Nat.lt_of_le_of_ne hmin hne.symm)
  rw [hsplit] at hdvd_succ
  have hdvd_pow : 2 ^ (l + 1) ∣ 2 ^ l := (Nat.dvd_add_iff_left hdvd_rest).2 hdvd_succ
  have hpow_pos : 0 < 2 ^ l := by positivity
  have hnot : ¬ 2 ^ (lam (2 ^ l) + 1) ∣ 2 ^ l := not_two_pow_lam_succ_dvd hpow_pos
  rw [lam_two_pow] at hnot
  exact hnot hdvd_pow

private theorem lam_eq_headI_bitIndices (x : ℕ) :
    lam x = x.bitIndices.headI := by
  induction x using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    cases b
    · rw [Nat.bit_false]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hlam : lam (2 * m) = lam m + 1 := by
          rw [lam_eq_iff (by positivity : 0 < 2 * m)]
          refine ⟨?_, fun hdvd ↦ ?_⟩
          · rw [pow_succ']
            exact Nat.mul_dvd_mul_left 2 (two_pow_lam_dvd m)
          · rw [pow_succ' 2 (lam m + 1)] at hdvd
            exact not_two_pow_lam_succ_dvd hm ((Nat.mul_dvd_mul_iff_left (by decide)).1 hdvd)
        have hne : m.bitIndices ≠ [] := bitIndices_ne_nil_of_pos hm
        cases hb : m.bitIndices with
        | nil => exact absurd hb hne
        | cons a R => simp [hlam, ih, hb]
    · rw [Nat.bit_true]
      have hlam : lam (2 * m + 1) = 0 := by
        rw [lam_eq_iff (by positivity : 0 < 2 * m + 1)]
        refine ⟨one_dvd _, ?_⟩
        omega
      simp [hlam]

/-- `lam` is primitive recursive. -/
theorem primrec_lam : Primrec lam := by
  refine (Primrec.list_headI.comp Primrec.nat_bitIndices).of_eq fun x ↦ ?_
  exact (lam_eq_headI_bitIndices x).symm

/-- `lam` is total computable (recursive). -/
theorem computable_lam : Computable lam :=
  primrec_lam.to_comp

/-! ### Binary apartness -/

/-- Binary apartness $x \ll y$ on positive integers: `0 < x`, `0 < y`, and `mu x < lam y`. -/
def BinaryApart (x y : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ mu x < lam y

/-- Unfolding identity for `BinaryApart`. -/
theorem binaryApart_def (x y : ℕ) :
    BinaryApart x y = (0 < x ∧ 0 < y ∧ mu x < lam y) := by
  rfl

/-- Logical equivalence unfolding `BinaryApart`. -/
@[simp, grind =]
theorem binaryApart_iff {x y : ℕ} :
    BinaryApart x y ↔ 0 < x ∧ 0 < y ∧ mu x < lam y := by
  rfl

/-- Left argument of a binary-apart pair is positive. -/
theorem BinaryApart.pos_left {x y : ℕ} (h : BinaryApart x y) : 0 < x := by
  exact h.1

/-- Right argument of a binary-apart pair is positive. -/
theorem BinaryApart.pos_right {x y : ℕ} (h : BinaryApart x y) : 0 < y := by
  exact h.2.1

/-- For `BinaryApart x y`, the highest bit of `x` lies strictly below the lowest bit of `y`. -/
theorem BinaryApart.mu_lt_lam {x y : ℕ} (h : BinaryApart x y) : mu x < lam y := by
  exact h.2.2

/-- Binary apartness implies strict numerical order `x < y`. -/
theorem BinaryApart.lt {x y : ℕ} (h : BinaryApart x y) : x < y := by
  have hx : x < 2 ^ (mu x + 1) := lt_two_pow_mu_succ x
  have hpow : 2 ^ (mu x + 1) ≤ 2 ^ mu y :=
    Nat.pow_le_pow_right Nat.zero_lt_two
      ((Nat.succ_le_of_lt h.mu_lt_lam).trans (lam_le_mu h.pos_right))
  exact lt_of_lt_of_le hx (hpow.trans (two_pow_mu_le h.pos_right))

/-- Binary-apart numbers are distinct. -/
theorem BinaryApart.ne {x y : ℕ} (h : BinaryApart x y) : x ≠ y :=
  h.lt.ne

/-- Transitivity of `BinaryApart`. -/
theorem BinaryApart.trans {x y z : ℕ} (hxy : BinaryApart x y) (hyz : BinaryApart y z) :
    BinaryApart x z := by
  exact ⟨hxy.pos_left, hyz.pos_right,
    (hxy.mu_lt_lam.trans_le (lam_le_mu hxy.pos_right)).trans hyz.mu_lt_lam⟩

/-- When `BinaryApart x y`, the lowest set bit of `x + y` equals `lam x`. -/
theorem BinaryApart.lam_add {x y : ℕ} (h : BinaryApart x y) : lam (x + y) = lam x :=
  lam_add_of_lt h.pos_left h.pos_right ((lam_le_mu h.pos_left).trans_lt h.mu_lt_lam)

/-- When `BinaryApart x y`, the highest set bit of `x + y` equals `mu y`. -/
theorem BinaryApart.mu_add {x y : ℕ} (h : BinaryApart x y) : mu (x + y) = mu y := by
  have hpos : 0 < x + y := add_pos h.pos_left h.pos_right
  rw [mu_eq_iff hpos]
  refine ⟨(two_pow_mu_le h.pos_right).trans (Nat.le_add_left y x), ?_⟩
  let k := mu x + 1
  obtain ⟨q, hq⟩ := two_pow_succ_dvd_of_lt_lam h.mu_lt_lam
  have hk_le : k ≤ mu y :=
    (Nat.succ_le_of_lt h.mu_lt_lam).trans (lam_le_mu h.pos_right)
  have hy_lt : 2 ^ k * q < 2 ^ k * 2 ^ (mu y + 1 - k) := by
    calc
      2 ^ k * q = y := hq.symm
      _ < 2 ^ (mu y + 1) := lt_two_pow_mu_succ y
      _ = 2 ^ (k + (mu y + 1 - k)) := by rw [Nat.add_sub_of_le (by omega)]
      _ = 2 ^ k * 2 ^ (mu y + 1 - k) := pow_add 2 k _
  have hq_lt : q < 2 ^ (mu y + 1 - k) :=
    (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ k)).1 hy_lt
  have hx_lt : x < 2 ^ k := lt_two_pow_mu_succ x
  calc
    x + y = x + 2 ^ k * q := by rw [hq]
    _ < 2 ^ k + 2 ^ k * q := Nat.add_lt_add_right hx_lt _
    _ = 2 ^ k * (q + 1) := by ring
    _ ≤ 2 ^ k * 2 ^ (mu y + 1 - k) := Nat.mul_le_mul_left (2 ^ k) (Nat.succ_le_of_lt hq_lt)
    _ = 2 ^ (k + (mu y + 1 - k)) := (pow_add 2 k _).symm
    _ = 2 ^ (mu y + 1) := by rw [Nat.add_sub_of_le (by omega)]

/-- If `BinaryApart x y` and `BinaryApart y z`, then `BinaryApart x (y + z)`. -/
theorem BinaryApart.add_right {x y z : ℕ} (hxy : BinaryApart x y) (hyz : BinaryApart y z) :
    BinaryApart x (y + z) := by
  refine ⟨hxy.pos_left, add_pos hyz.pos_left hyz.pos_right, ?_⟩
  rw [hyz.lam_add]
  exact hxy.mu_lt_lam

/-- If `BinaryApart x y` and `BinaryApart y z`, then `BinaryApart (x + y) z`. -/
theorem BinaryApart.add_left {x y z : ℕ} (hxy : BinaryApart x y) (hyz : BinaryApart y z) :
    BinaryApart (x + y) z := by
  refine ⟨add_pos hxy.pos_left hxy.pos_right, hyz.pos_right, ?_⟩
  rw [hxy.mu_add]
  exact hyz.mu_lt_lam

/-- Any finite sequence `x : Fin (m + 1) → ℕ` whose consecutive entries are binary apart is
strictly increasing. -/
theorem binaryApart_chain_strictMono {m : ℕ} {x : Fin (m + 1) → ℕ}
    (h : ∀ i : Fin m, BinaryApart (x i.castSucc) (x i.succ)) : StrictMono x :=
  Fin.strictMono_iff_lt_succ.2 fun i ↦ (h i).lt

/-- Every entry of a finite binary-apart chain with positive initial term is positive. -/
theorem binaryApart_chain_forall_pos {m : ℕ} {x : Fin (m + 1) → ℕ} (hx0 : 0 < x 0)
    (h : ∀ i : Fin m, BinaryApart (x i.castSucc) (x i.succ)) (i : Fin (m + 1)) :
    0 < x i := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact hx0
  · exact (h j).pos_right

/-- The sum of a binary-apart chain of length at least `2` is positive. -/
theorem binaryApart_chain_pos {m : ℕ} {x : Fin (m + 2) → ℕ}
    (h : ∀ i : Fin (m + 1), BinaryApart (x i.castSucc) (x i.succ)) : 0 < ∑ i, x i := by
  have hle : x 0 ≤ ∑ i, x i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
  exact lt_of_lt_of_le (h 0).pos_left hle

/-- In any finite binary-apart chain `x : Fin (m + 1) → ℕ`, the lowest binary bit of the total
sum equals that of the first term `x 0`. -/
theorem binaryApart_chain_lam_sum {m : ℕ} {x : Fin (m + 1) → ℕ}
    (h : ∀ i : Fin m, BinaryApart (x i.castSucc) (x i.succ)) :
    lam (∑ i, x i) = lam (x 0) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have htail : ∀ j : Fin k, BinaryApart (x j.castSucc.succ) (x j.succ.succ) := fun j ↦ by
      rw [Fin.succ_castSucc]
      exact h j.succ
    have h01 : BinaryApart (x 0) (x 1) := h 0
    have hle_tail : x ((0 : Fin (k + 1)).succ) ≤ ∑ j : Fin (k + 1), x j.succ :=
      Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ x j.succ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (0 : Fin (k + 1)))
    have hpos_tail : 0 < ∑ j : Fin (k + 1), x j.succ :=
      lt_of_lt_of_le h01.pos_right hle_tail
    have hlam_tail : lam (∑ j : Fin (k + 1), x j.succ) = lam (x 1) :=
      ih (x := fun j ↦ x j.succ) htail
    have hapart : BinaryApart (x 0) (∑ j : Fin (k + 1), x j.succ) :=
      ⟨h01.pos_left, hpos_tail, by rw [hlam_tail]; exact h01.mu_lt_lam⟩
    exact hapart.lam_add

/-- In any finite binary-apart chain `x : Fin (m + 1) → ℕ`, the highest binary bit of the total
sum equals that of the last term `x (Fin.last m)`. -/
theorem binaryApart_chain_mu_sum {m : ℕ} {x : Fin (m + 1) → ℕ}
    (h : ∀ i : Fin m, BinaryApart (x i.castSucc) (x i.succ)) :
    mu (∑ i, x i) = mu (x (Fin.last m)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have htail : ∀ j : Fin k, BinaryApart (x j.castSucc.succ) (x j.succ.succ) := fun j ↦ by
      rw [Fin.succ_castSucc]
      exact h j.succ
    have h01 : BinaryApart (x 0) (x 1) := h 0
    have hle_tail : x ((0 : Fin (k + 1)).succ) ≤ ∑ j : Fin (k + 1), x j.succ :=
      Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ x j.succ) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ (0 : Fin (k + 1)))
    have hpos_tail : 0 < ∑ j : Fin (k + 1), x j.succ :=
      lt_of_lt_of_le h01.pos_right hle_tail
    have hlam_tail : lam (∑ j : Fin (k + 1), x j.succ) = lam (x 1) :=
      binaryApart_chain_lam_sum (x := fun j ↦ x j.succ) htail
    have hapart : BinaryApart (x 0) (∑ j : Fin (k + 1), x j.succ) :=
      ⟨h01.pos_left, hpos_tail, by rw [hlam_tail]; exact h01.mu_lt_lam⟩
    rw [hapart.mu_add, ih (x := fun j ↦ x j.succ) htail, Fin.succ_last]

/-- A subset `A : Set ℕ` has apartness if it consists of positive integers and any two elements
`x < y` in `A` satisfy `BinaryApart x y`. -/
def HasApartness (A : Set ℕ) : Prop :=
  (∀ x ∈ A, 0 < x) ∧ ∀ x ∈ A, ∀ y ∈ A, x < y → BinaryApart x y

/-- Unfolding identity for `HasApartness`. -/
theorem hasApartness_def (A : Set ℕ) :
    HasApartness A = ((∀ x ∈ A, 0 < x) ∧ ∀ x ∈ A, ∀ y ∈ A, x < y → BinaryApart x y) := by
  rfl

/-- Logical equivalence unfolding `HasApartness`. -/
@[simp, grind =]
theorem hasApartness_iff {A : Set ℕ} :
    HasApartness A ↔ (∀ x ∈ A, 0 < x) ∧ ∀ x ∈ A, ∀ y ∈ A, x < y → BinaryApart x y := by
  rfl

/-- Apartness is downward closed under set inclusion. -/
theorem HasApartness.subset {A B : Set ℕ} (hAB : A ⊆ B) (hB : HasApartness B) :
    HasApartness A := by
  exact ⟨fun x hx ↦ hB.1 x (hAB hx), fun x hx y hy hxy ↦ hB.2 x (hAB hx) y (hAB hy) hxy⟩

/-! ### Dyadic binary blocks -/

/-- The `n`-th dyadic block $B^n = \{x \in \mathbb{Z}^+ : \mu(x) = n\} = [2^n, 2^{n+1})$. -/
def bitBlock (n : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ n) (2 ^ (n + 1))

/-- Unfolding identity for `bitBlock`. -/
theorem bitBlock_def (n : ℕ) : bitBlock n = Finset.Ico (2 ^ n) (2 ^ (n + 1)) := by
  rfl

/-- Interval membership characterization of `bitBlock n`. -/
theorem mem_bitBlock_iff_Ico {n x : ℕ} :
    x ∈ bitBlock n ↔ 2 ^ n ≤ x ∧ x < 2 ^ (n + 1) := by
  exact Finset.mem_Ico

/-- Membership in `bitBlock n` is equivalent to `0 < x ∧ mu x = n`. -/
@[simp, grind =]
theorem mem_bitBlock_iff {n x : ℕ} : x ∈ bitBlock n ↔ 0 < x ∧ mu x = n := by
  rw [mem_bitBlock_iff_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : 0 < x := lt_of_lt_of_le (by positivity) h1
    exact ⟨hx, (mu_eq_iff hx).2 ⟨h1, h2⟩⟩
  · rintro ⟨hx, hmu⟩
    exact (mu_eq_iff hx).1 hmu

/-- `bitBlock n` has cardinality `2 ^ n`. -/
@[simp]
theorem card_bitBlock (n : ℕ) : (bitBlock n).card = 2 ^ n := by
  rw [bitBlock_def, Nat.card_Ico, pow_succ]
  omega

/-- `2 ^ n` is the minimum element of `bitBlock n`. -/
theorem two_pow_mem_bitBlock (n : ℕ) : 2 ^ n ∈ bitBlock n := by
  rw [mem_bitBlock_iff]
  exact ⟨by positivity, mu_two_pow n⟩

/-- Every dyadic block `bitBlock n` is nonempty. -/
theorem nonempty_bitBlock (n : ℕ) : (bitBlock n).Nonempty :=
  ⟨2 ^ n, two_pow_mem_bitBlock n⟩

/-- `2 ^ (n + 1) - 1` is the maximum element of `bitBlock n`. -/
theorem two_pow_succ_sub_one_mem_bitBlock (n : ℕ) : 2 ^ (n + 1) - 1 ∈ bitBlock n := by
  rw [mem_bitBlock_iff_Ico]
  have hpos : 0 < 2 ^ n := by positivity
  rw [pow_succ]
  omega

/-- Every element of `bitBlock n` is at most `2 ^ (n + 1) - 1`. -/
theorem le_two_pow_succ_sub_one_of_mem_bitBlock {n x : ℕ} (hx : x ∈ bitBlock n) :
    x ≤ 2 ^ (n + 1) - 1 := by
  have hlt := (mem_bitBlock_iff_Ico.1 hx).2
  omega

/-- Distinct dyadic blocks `bitBlock m` and `bitBlock n` are disjoint. -/
theorem disjoint_bitBlock {m n : ℕ} (h : m ≠ n) : Disjoint (bitBlock m) (bitBlock n) := by
  rw [Finset.disjoint_left]
  intro x hxm hxn
  rw [mem_bitBlock_iff] at hxm hxn
  exact h (hxm.2.symm.trans hxn.2)

/-- Cumulative dyadic block $B^{\le n} = \{x \in \mathbb{Z}^+ : \mu(x) \le n\} = [1, 2^{n+1})$. -/
def bitBlockLe (n : ℕ) : Finset ℕ :=
  Finset.Ico 1 (2 ^ (n + 1))

/-- Unfolding identity for `bitBlockLe`. -/
theorem bitBlockLe_def (n : ℕ) : bitBlockLe n = Finset.Ico 1 (2 ^ (n + 1)) := by
  rfl

/-- Membership in `bitBlockLe n` is equivalent to `0 < x ∧ mu x ≤ n`. -/
@[simp, grind =]
theorem mem_bitBlockLe_iff {n x : ℕ} : x ∈ bitBlockLe n ↔ 0 < x ∧ mu x ≤ n := by
  rw [bitBlockLe_def, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    have hx : 0 < x := h1
    refine ⟨hx, ?_⟩
    by_contra! hgt
    have hpow : 2 ^ (n + 1) ≤ 2 ^ mu x :=
      Nat.pow_le_pow_right Nat.zero_lt_two (Nat.succ_le_of_lt hgt)
    exact (lt_of_lt_of_le h2 (hpow.trans (two_pow_mu_le hx))).false
  · rintro ⟨hx, hmu⟩
    refine ⟨hx, lt_of_lt_of_le (lt_two_pow_mu_succ x) ?_⟩
    exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.add_le_add_right hmu 1)

/-- Monotonicity inclusion `bitBlock m ⊆ bitBlockLe n` for `m ≤ n`. -/
theorem bitBlock_subset_bitBlockLe {m n : ℕ} (h : m ≤ n) : bitBlock m ⊆ bitBlockLe n := by
  intro x hx
  rw [mem_bitBlock_iff] at hx
  rw [mem_bitBlockLe_iff]
  exact ⟨hx.1, hx.2 ▸ h⟩

/-- `bitBlockLe n` is the disjoint union of `bitBlock m` for `0 ≤ m ≤ n`. -/
theorem biUnion_bitBlock_eq_bitBlockLe (n : ℕ) :
    (Finset.range (n + 1)).biUnion bitBlock = bitBlockLe n := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_bitBlock_iff, mem_bitBlockLe_iff,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨m, hm, hx, rfl⟩
    exact ⟨hx, hm⟩
  · rintro ⟨hx, hmu⟩
    exact ⟨mu x, hmu, hx, rfl⟩

/-- Every infinite subset `A ⊆ ℕ` meets `bitBlock n` for infinitely many `n : ℕ` (without any
apartness assumption, since `[0, 2 ^ (N + 1))` is finite for each `N`). -/
theorem infinite_bitBlocks_of_infinite {A : Set ℕ} (hinf : A.Infinite) :
    {n : ℕ | ((bitBlock n : Set ℕ) ∩ A).Nonempty}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  have hfin : (Finset.range (2 ^ (N + 1)) : Set ℕ).Finite := Finset.finite_toSet _
  obtain ⟨x, hxA, hx_not⟩ := (hinf.sdiff hfin).nonempty
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hx_not
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_not
  have hN_lt : N < mu x := by
    by_contra! hle
    have hmem : x ∈ bitBlockLe N := mem_bitBlockLe_iff.2 ⟨hx_pos, hle⟩
    rw [bitBlockLe_def, Finset.mem_Ico] at hmem
    omega
  exact ⟨mu x, ⟨x, mem_bitBlock_iff.2 ⟨hx_pos, rfl⟩, hxA⟩, hN_lt⟩

/-! ### Weak apartness -/

/-- A subset `A : Set ℕ` has weak apartness if every dyadic block `bitBlock m` meets `A` in at
most one element, and for every `l : ℕ` there are at most two positive elements `x ∈ A` with
`lam x = l` (stated via `Set.encard ≤ 2` so infinite fibers are genuinely excluded). -/
def HasWeakApartness (A : Set ℕ) : Prop :=
  (∀ m : ℕ, ((bitBlock m : Set ℕ) ∩ A).Subsingleton) ∧
    ∀ l : ℕ, {x ∈ A | 0 < x ∧ lam x = l}.encard ≤ 2

/-- Unfolding identity for `HasWeakApartness`. -/
theorem hasWeakApartness_def (A : Set ℕ) :
    HasWeakApartness A =
      ((∀ m : ℕ, ((bitBlock m : Set ℕ) ∩ A).Subsingleton) ∧
        ∀ l : ℕ, {x ∈ A | 0 < x ∧ lam x = l}.encard ≤ 2) := by
  rfl

/-- Logical equivalence unfolding `HasWeakApartness`. -/
@[simp, grind =]
theorem hasWeakApartness_iff {A : Set ℕ} :
    HasWeakApartness A ↔
      (∀ m : ℕ, ((bitBlock m : Set ℕ) ∩ A).Subsingleton) ∧
        ∀ l : ℕ, {x ∈ A | 0 < x ∧ lam x = l}.encard ≤ 2 := by
  rfl

/-- Under `HasWeakApartness A`, each positive `lam`-fiber `{x ∈ A | 0 < x ∧ lam x = l}` is
finite. -/
theorem HasWeakApartness.lam_fiber_finite {A : Set ℕ} (hA : HasWeakApartness A) (l : ℕ) :
    {x ∈ A | 0 < x ∧ lam x = l}.Finite := by
  exact Set.finite_of_encard_le_coe (k := 2) (hA.2 l)

/-- Under `HasWeakApartness A`, each positive `lam`-fiber `{x ∈ A | 0 < x ∧ lam x = l}` has
`Set.ncard` at most `2`. -/
theorem HasWeakApartness.lam_fiber_ncard_le {A : Set ℕ} (hA : HasWeakApartness A) (l : ℕ) :
    {x ∈ A | 0 < x ∧ lam x = l}.ncard ≤ 2 := by
  have hfin := hA.lam_fiber_finite l
  have henc := hA.2 l
  rw [← hfin.cast_ncard_eq] at henc
  exact_mod_cast henc

/-- Equivalent formulation of `HasWeakApartness` using `Set.Finite` and `Set.ncard ≤ 2`. -/
theorem hasWeakApartness_iff_finite_ncard {A : Set ℕ} :
    HasWeakApartness A ↔
      (∀ m : ℕ, ((bitBlock m : Set ℕ) ∩ A).Subsingleton) ∧
        ∀ l : ℕ, {x ∈ A | 0 < x ∧ lam x = l}.Finite ∧
          {x ∈ A | 0 < x ∧ lam x = l}.ncard ≤ 2 := by
  refine ⟨fun hA ↦ ⟨hA.1, fun l ↦ ⟨hA.lam_fiber_finite l, hA.lam_fiber_ncard_le l⟩⟩, ?_⟩
  rintro ⟨h1, h2⟩
  refine ⟨h1, fun l ↦ ?_⟩
  obtain ⟨hfin, hnc⟩ := h2 l
  rw [← hfin.cast_ncard_eq]
  exact_mod_cast hnc

/-- Weak apartness is downward closed under set inclusion. -/
theorem HasWeakApartness.subset {A B : Set ℕ} (hAB : A ⊆ B) (hB : HasWeakApartness B) :
    HasWeakApartness A := by
  refine ⟨fun m ↦ (hB.1 m).anti (Set.inter_subset_inter_right _ hAB), fun l ↦ ?_⟩
  have hsub : {x ∈ A | 0 < x ∧ lam x = l} ⊆ {x ∈ B | 0 < x ∧ lam x = l} :=
    fun x hx ↦ ⟨hAB hx.1, hx.2⟩
  exact (Set.encard_le_encard hsub).trans (hB.2 l)

/-- Every set with apartness has weak apartness. -/
theorem HasApartness.hasWeakApartness {A : Set ℕ} (hA : HasApartness A) :
    HasWeakApartness A := by
  refine ⟨fun m x hx y hy ↦ ?_, fun l ↦ ?_⟩
  · have hxm : mu x = m := (mem_bitBlock_iff.1 hx.1).2
    have hym : mu y = m := (mem_bitBlock_iff.1 hy.1).2
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hap := hA.2 x hx.2 y hy.2 hlt
      have hle := lam_le_mu hap.pos_right
      have hlt' := hap.mu_lt_lam
      omega
    · rfl
    · have hap := hA.2 y hy.2 x hx.2 hgt
      have hle := lam_le_mu hap.pos_right
      have hlt' := hap.mu_lt_lam
      omega
  · have hsub : {x ∈ A | 0 < x ∧ lam x = l}.Subsingleton := by
      rintro x ⟨hxA, _, hxl⟩ y ⟨hyA, _, hyl⟩
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · have hap := hA.2 x hxA y hyA hlt
        have hle := lam_le_mu hap.pos_left
        have hlt' := hap.mu_lt_lam
        omega
      · rfl
      · have hap := hA.2 y hyA x hxA hgt
        have hle := lam_le_mu hap.pos_left
        have hlt' := hap.mu_lt_lam
        omega
    exact (Set.encard_le_one_iff_subsingleton.2 hsub).trans (by decide)

/-- If `A` has weak apartness, then for every `L : ℕ` there exists `M : ℕ` such that every
`x ∈ A` with `M < x` satisfies `L < lam x`. -/
theorem HasWeakApartness.exists_gt_lam_gt {A : Set ℕ} (hA : HasWeakApartness A) (L : ℕ) :
    ∃ M : ℕ, ∀ x ∈ A, M < x → L < lam x := by
  classical
  let S : Set ℕ := ⋃ l ∈ (Finset.range (L + 1) : Set ℕ), {x ∈ A | 0 < x ∧ lam x = l}
  have hS : S.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet (Finset.range (L + 1))) fun l _ ↦
      hA.lam_fiber_finite l
  refine ⟨hS.toFinset.sup id, fun x hxA hMx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hMx
  by_contra! hle
  have hxS : x ∈ S :=
    Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))
      ⟨hxA, hx0, rfl⟩
  have hx_le : x ≤ hS.toFinset.sup id :=
    Finset.le_sup (f := id) (hS.mem_toFinset.2 hxS)
  exact (lt_of_lt_of_le hMx hx_le).false

/-- Every infinite set `A` with weak apartness contains elements strictly above `M` whose
`lam`-value strictly exceeds `L`. -/
theorem HasWeakApartness.exists_mem_gt_lam_gt {A : Set ℕ} (hinf : A.Infinite)
    (hA : HasWeakApartness A) (M L : ℕ) : ∃ x ∈ A, M < x ∧ L < lam x := by
  obtain ⟨M₁, hM₁⟩ := hA.exists_gt_lam_gt L
  have hfin : (Finset.range (max M M₁ + 1) : Set ℕ).Finite := Finset.finite_toSet _
  obtain ⟨x, hxA, hx_not⟩ := (hinf.sdiff hfin).nonempty
  simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hx_not
  have hM : M < x := by omega
  have hM₁' : M₁ < x := by omega
  exact ⟨x, hxA, hM, hM₁ x hxA hM₁'⟩

/-- Given an infinite set `A` with weak apartness, any `x > 0`, and any bound `L : ℕ`, there
exists `y ∈ A` with `BinaryApart x y` and `L < lam y`. -/
theorem HasWeakApartness.exists_mem_binaryApart {A : Set ℕ} (hinf : A.Infinite)
    (hA : HasWeakApartness A) {x : ℕ} (hx : 0 < x) (L : ℕ) :
    ∃ y ∈ A, BinaryApart x y ∧ L < lam y := by
  obtain ⟨y, hyA, hy0, hlam⟩ := hA.exists_mem_gt_lam_gt hinf 0 (max (mu x) L)
  exact ⟨y, hyA, ⟨hx, hy0, lt_of_le_of_lt (le_max_left _ _) hlam⟩,
    lt_of_le_of_lt (le_max_right _ _) hlam⟩

/-- Every infinite set `A` with weak apartness meets infinitely many dyadic blocks `bitBlock n`. -/
theorem HasWeakApartness.infinite_blocks {A : Set ℕ} (hinf : A.Infinite)
    (hA : HasWeakApartness A) : {n : ℕ | ((bitBlock n : Set ℕ) ∩ A).Nonempty}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨x, hxA, hx0, hlam⟩ := hA.exists_mem_gt_lam_gt hinf 0 N
  exact ⟨mu x, ⟨x, mem_bitBlock_iff.2 ⟨hx0, rfl⟩, hxA⟩, lt_of_lt_of_le hlam (lam_le_mu hx0)⟩

/-- Every infinite set `A` with weak apartness meets infinitely many dyadic blocks `bitBlock n`
with `i < n`. -/
theorem HasWeakApartness.infinite_blocks_gt {A : Set ℕ} (hinf : A.Infinite)
    (hA : HasWeakApartness A) (i : ℕ) :
    {n : ℕ | i < n ∧ ((bitBlock n : Set ℕ) ∩ A).Nonempty}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨x, hxA, hx0, hlam⟩ := hA.exists_mem_gt_lam_gt hinf 0 (max i N)
  have hmu : max i N < mu x := lt_of_lt_of_le hlam (lam_le_mu hx0)
  exact ⟨mu x, ⟨lt_of_le_of_lt (le_max_left _ _) hmu, x, mem_bitBlock_iff.2 ⟨hx0, rfl⟩, hxA⟩,
    lt_of_le_of_lt (le_max_right _ _) hmu⟩

/-- Witness characterization of `¬ HasWeakApartness A`: either some block `bitBlock m` contains
two distinct elements of `A`, or some `l : ℕ` admits three pairwise distinct positive elements
of `A` with `lam = l`. -/
theorem not_hasWeakApartness_iff {A : Set ℕ} :
    ¬ HasWeakApartness A ↔
      (∃ m x₁ x₂, x₁ ∈ bitBlock m ∧ x₁ ∈ A ∧ x₂ ∈ bitBlock m ∧ x₂ ∈ A ∧ x₁ ≠ x₂) ∨
        ∃ l x₁ x₂ x₃, x₁ ∈ A ∧ x₂ ∈ A ∧ x₃ ∈ A ∧
          0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
          lam x₁ = l ∧ lam x₂ = l ∧ lam x₃ = l ∧
          x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  rw [hasWeakApartness_iff, not_and_or]
  refine or_congr ?_ ?_
  · simp only [not_forall, Set.not_subsingleton_iff, Set.Nontrivial, Set.mem_inter_iff,
      Finset.mem_coe]
    constructor
    · rintro ⟨m, x₁, ⟨hx₁b, hx₁A⟩, x₂, ⟨hx₂b, hx₂A⟩, hne⟩
      exact ⟨m, x₁, x₂, hx₁b, hx₁A, hx₂b, hx₂A, hne⟩
    · rintro ⟨m, x₁, x₂, hx₁b, hx₁A, hx₂b, hx₂A, hne⟩
      exact ⟨m, x₁, ⟨hx₁b, hx₁A⟩, x₂, ⟨hx₂b, hx₂A⟩, hne⟩
  · simp only [not_forall, not_le]
    refine exists_congr fun l ↦ ?_
    let S : Set ℕ := {x ∈ A | 0 < x ∧ lam x = l}
    constructor
    · intro hgt
      have h1 : 1 < S.encard := lt_trans (by decide : (1 : ℕ∞) < 2) hgt
      obtain ⟨x₁, x₂, hx₁, hx₂, h12⟩ := Set.one_lt_encard_iff.1 h1
      have hne_sub : (S \ {x₁, x₂}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        have hle2 : S.encard ≤ ({x₁, x₂} : Set ℕ).encard := Set.encard_le_encard hempty
        rw [Set.encard_pair h12] at hle2
        exact (lt_of_lt_of_le hgt hle2).false
      obtain ⟨x₃, hx₃S, hx₃_not⟩ := hne_sub
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx₃_not
      exact ⟨x₁, x₂, x₃, hx₁.1, hx₂.1, hx₃S.1, hx₁.2.1, hx₂.2.1, hx₃S.2.1,
        hx₁.2.2, hx₂.2.2, hx₃S.2.2, h12, Ne.symm hx₃_not.1, Ne.symm hx₃_not.2⟩
    · rintro ⟨x₁, x₂, x₃, hx₁A, hx₂A, hx₃A, hp₁, hp₂, hp₃, hl₁, hl₂, hl₃, h12, h13, h23⟩
      have hsub : ({x₁, x₂, x₃} : Set ℕ) ⊆ S := by
        rintro z (rfl | rfl | rfl)
        · exact ⟨hx₁A, hp₁, hl₁⟩
        · exact ⟨hx₂A, hp₂, hl₂⟩
        · exact ⟨hx₃A, hp₃, hl₃⟩
      have hcard : ({x₁, x₂, x₃} : Set ℕ).encard = 3 := by
        have hnot : x₁ ∉ ({x₂, x₃} : Set ℕ) := by simp [h12, h13]
        rw [Set.encard_insert_of_notMem hnot, Set.encard_pair h23]
        rfl
      exact lt_of_lt_of_le (by rw [hcard]; decide) (Set.encard_le_encard hsub)

/-! ### Binary ones parity coloring -/

private theorem sum_digits_two_eq_length_bitIndices (w : ℕ) :
    (Nat.digits 2 w).sum = w.bitIndices.length := by
  induction w using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    cases b
    · rw [Nat.bit_false]
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hpos : 0 < 2 * m := by positivity
        have hdiv : 2 * m / 2 = m := by omega
        have hmod : 2 * m % 2 = 0 := by omega
        rw [Nat.digits_def' Nat.one_lt_two hpos, hmod, hdiv, List.sum_cons, zero_add, ih,
          Nat.bitIndices_two_mul, List.length_map]
    · rw [Nat.bit_true]
      have hpos : 0 < 2 * m + 1 := by positivity
      have hdiv : (2 * m + 1) / 2 = m := by omega
      have hmod : (2 * m + 1) % 2 = 1 := by omega
      rw [Nat.digits_def' Nat.one_lt_two hpos, hmod, hdiv, List.sum_cons, ih,
        Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]
      omega

/-- Parity in `Fin 2` of the number of `1`s in the binary representation of `w`. -/
def binaryOnesParity (w : ℕ) : Fin 2 :=
  ⟨(Nat.digits 2 w).sum % 2, Nat.mod_lt _ Nat.zero_lt_two⟩

/-- Unfolding identity for `binaryOnesParity`. -/
theorem binaryOnesParity_def (w : ℕ) :
    binaryOnesParity w = ⟨(Nat.digits 2 w).sum % 2, Nat.mod_lt _ Nat.zero_lt_two⟩ := by
  rfl

/-- Underlying natural-number value of `binaryOnesParity w`. -/
@[simp]
theorem val_binaryOnesParity (w : ℕ) :
    (binaryOnesParity w).1 = (Nat.digits 2 w).sum % 2 := by
  rfl

/-- `binaryOnesParity` is primitive recursive. -/
theorem primrec_binaryOnesParity : Primrec binaryOnesParity := by
  rw [← Primrec.fin_val_iff]
  refine (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.nat_bitIndices)
    (Primrec.const 2)).of_eq fun w ↦ ?_
  simp [sum_digits_two_eq_length_bitIndices]

/-- `binaryOnesParity` is total computable (recursive). -/
theorem computable_binaryOnesParity : Computable binaryOnesParity :=
  primrec_binaryOnesParity.to_comp

/-- Binary representation of `2 = 10_2` has `1` digit `1`, so `binaryOnesParity 2 = 1`. -/
theorem binaryOnesParity_two : binaryOnesParity 2 = 1 := by decide

/-- Binary representation of `3 = 11_2` has `2` digits `1`, so `binaryOnesParity 3 = 0`. -/
theorem binaryOnesParity_three : binaryOnesParity 3 = 0 := by decide

/-- Binary representation of `4 = 100_2` has `1` digit `1`, so `binaryOnesParity 4 = 1`. -/
theorem binaryOnesParity_four : binaryOnesParity 4 = 1 := by decide

/-- Binary representation of `5 = 101_2` has `2` digits `1`, so `binaryOnesParity 5 = 0`. -/
theorem binaryOnesParity_five : binaryOnesParity 5 = 0 := by decide

/-- Adding `2 ^ n` to `w` when `n < lam w` (equivalently `2 ^ (n + 1) ∣ w`) sets bit `n` from `0`
to `1` without carry, increasing the binary digit sum by `1`. -/
theorem sum_digits_two_add_two_pow {w n : ℕ} (h : n < lam w) :
    (Nat.digits 2 (w + 2 ^ n)).sum = (Nat.digits 2 w).sum + 1 := by
  obtain ⟨q, rfl⟩ := two_pow_succ_dvd_of_lt_lam h
  have hw1 : 2 ^ (n + 1) * q = 2 ^ n * (2 * q) := by ring
  have hw2 : 2 ^ (n + 1) * q + 2 ^ n = 2 ^ n * (2 * q + 1) := by ring
  rw [sum_digits_two_eq_length_bitIndices, sum_digits_two_eq_length_bitIndices, hw2, hw1]
  simp

/-- For every `w` and `n` with `n < lam w`, `w` and `w + 2 ^ n` receive distinct colors under
`binaryOnesParity`. -/
theorem example_2_2 (w n : ℕ) (h : n < lam w) :
    binaryOnesParity w ≠ binaryOnesParity (w + 2 ^ n) := by
  intro heq
  have hval : (binaryOnesParity w).1 = (binaryOnesParity (w + 2 ^ n)).1 :=
    congrArg Fin.val heq
  rw [val_binaryOnesParity, val_binaryOnesParity, sum_digits_two_add_two_pow h] at hval
  omega

end Papers.arxiv_2206_06859
