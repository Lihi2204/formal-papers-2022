module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić and Luka Podrug, "Identities for full-history Horadam sequences", arXiv:2212.06734
(2022-12-13 preprint), https://arxiv.org/abs/2212.06734. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.NarayanaCows
public import PaperLib.Combinatorics.Enumerative.Padovan
public import PaperLib.NumberTheory.Diophantine.KBonacci.Basic
public import PaperLib.NumberTheory.FibonacciPolynomial.Multistep
public import Papers.arxiv_2212_06734.MasterIdentity

/-!
# Higher-Order Recurrence Applications of the Master Identity

Formalization of the bounded-order applications in Section 4 of Tomislav Došlić and Luka Podrug,
*Identities for full-history Horadam sequences* (`main.tex`, lines
530–652), deriving identities directly from `master_identity_of_bounded_recurrence` for
Narayana's cows (`N_n`, recalling `Nat.narayanaCows`), Padovan (`Nat.padovan`), Tribonacci
(`Nat.tribonacci`, with repaired odd-index identity), and Tetranacci (`Nat.kBonacci 4` /
`Nat.tetranacci`). (Linear weights `a_k = k` are formalized in
`Papers/arxiv_2212_06734/LinearWeightApplications.lean`.)

## Main declarations

- **Narayana's cows** (recalling `Nat.narayanaCows`): `Papers.arxiv_2212_06734.narayanaCows`,
  `Papers.arxiv_2212_06734.narayanaCows_def`, `Papers.arxiv_2212_06734.narayanaCows_zero`,
  `Papers.arxiv_2212_06734.narayanaCows_one`, `Papers.arxiv_2212_06734.narayanaCows_two`,
  `Papers.arxiv_2212_06734.narayanaCows_add_three`,
  `Papers.arxiv_2212_06734.narayanaCowsZ`, `Papers.arxiv_2212_06734.narayanaCowsZ_def`,
  `Papers.arxiv_2212_06734.narayanaCowsZ_ofNat`,
  `Papers.arxiv_2212_06734.narayanaCowsZ_of_neg`,
  `Papers.arxiv_2212_06734.narayanaCowsZ_eq_fullHistorySeq`,
  `Papers.arxiv_2212_06734.narayanaCowsZ_add`, `Papers.arxiv_2212_06734.narayanaCowsZ_two_mul`,
  `Papers.arxiv_2212_06734.narayanaCowsZ_two_mul_add_one`,
  `Papers.arxiv_2212_06734.narayanaCows_add`, `Papers.arxiv_2212_06734.narayanaCows_two_mul`,
  `Papers.arxiv_2212_06734.narayanaCows_two_mul_add_one`.
- **Padovan** (on `Nat.padovan`): `Papers.arxiv_2212_06734.padovan_add_three_eq_fullHistorySeq`,
  `Papers.arxiv_2212_06734.padovan_add`, `Papers.arxiv_2212_06734.padovan_two_mul`,
  `Papers.arxiv_2212_06734.padovan_two_mul_add_one`.
- **Tribonacci** (on `Nat.tribonacci`):
  `Papers.arxiv_2212_06734.tribonacci_add_two_eq_fullHistorySeq`,
  `Papers.arxiv_2212_06734.tribonacci_add`, `Papers.arxiv_2212_06734.tribonacci_two_mul`,
  `Papers.arxiv_2212_06734.tribonacci_two_mul_add_one_int`,
  `Papers.arxiv_2212_06734.tribonacci_two_mul_add_one`.
- **Tetranacci** (on `Nat.kBonacci 4`, bridged to `Nat.fibStep 4` and `Nat.tetranacci`):
  `Papers.arxiv_2212_06734.kBonacci_four_add_one_eq_fibStep`,
  `Papers.arxiv_2212_06734.kBonacci_four_add_two_eq_tetranacci`,
  `Papers.arxiv_2212_06734.tetranacci_add_three_eq_fullHistorySeq`,
  `Papers.arxiv_2212_06734.tetranacci_add`, `Papers.arxiv_2212_06734.tetranacci_two_mul_int`,
  `Papers.arxiv_2212_06734.tetranacci_two_mul`,
  `Papers.arxiv_2212_06734.tetranacci_two_mul_add_one_int`,
  `Papers.arxiv_2212_06734.tetranacci_two_mul_add_one`.
- **Concrete verification**: `Papers.arxiv_2212_06734.higher_order_identities_check`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (`lines 530–652`):
- Lines 532–561 (`Corollary \ref{narayanacor}`, Remark): `narayanaCows*`, `narayanaCowsZ*`.
- Lines 563–593 (`Corollary \ref{padovancor}`, Remark): `padovan*`.
- Lines 595–623, 646–648 (Tribonacci Corollary, Remark): `tribonacci*`.
- Lines 595–604, 627–644, 646, 649–651 (Tetranacci Corollary, Remark):
  `kBonacci_four_*`, `tetranacci*`.

## Formalization Notes

- Line 648 (Tribonacci Remark): prints $T_{2n+1} = T_n^2 - 2 T_{n+1}^2 + 2 T_{n+1} T_{n+2}$,
  which fails at $n = 1$ ($T_3 = 1 \neq 0$) and $n = 2$ ($T_5 = 4 \neq 3$). Eliminating $T_{n-1}$
  from $T_{n+k}$ at $k = n + 1$ via $T_n + T_{n-1} = T_{n+2} - T_{n+1}$ yields the sharp identity
  $T_{2n+1} = T_n^2 - T_{n+1}^2 + 2 T_{n+1} T_{n+2}$ (`tribonacci_two_mul_add_one_int`,
  `tribonacci_two_mul_add_one`).
- Lines 539–560 (`Corollary \ref{narayanacor}` and Remark): on `ℕ`, the shifted terms require
  `2 ≤ n` (and `2 ≤ k`), whereas `narayanaCowsZ` satisfies all three identities for all `n, k : ℕ`.
- Lines 609–643 (Tribonacci and Tetranacci Corollaries): require `1 ≤ n` and `1 ≤ k`
  (`tribonacci_add`, `tetranacci_add`), whereas the doubled/odd Remark identities hold for all `n`.
-/

@[expose] public section

namespace Papers.arxiv_2212_06734

open Finset PaperLib

/-! ### Shared Bounded-Recurrence and Shift Helpers -/

section Helpers

private lemma sum_filter_pos_mul {s : Finset ℕ} (a : ℕ → ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ s.filter (fun i ↦ 0 < a i), a i * f i = ∑ i ∈ s, a i * f i := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [Nat.eq_zero_of_not_pos h, zero_mul]

private lemma master_identity_order3 (a₁ a₂ a₃ : ℕ)
    {S : ℤ → ℕ} (h0 : S 0 = 1) (hneg : ∀ m < 0, S m = 0)
    (hrec : ∀ n : ℤ, 1 ≤ n →
      S n = a₁ * S (n - 1) + a₂ * S (n - 2) + a₃ * S (n - 3))
    (n k : ℕ) :
    S ((n : ℤ) + k) =
      S n * S k + a₂ * (S ((n : ℤ) - 1) * S ((k : ℤ) - 1)) +
        a₃ * (S ((n : ℤ) - 1) * S ((k : ℤ) - 2) + S ((n : ℤ) - 2) * S ((k : ℤ) - 1)) := by
  let a : ℕ → ℕ := fun i ↦ if i = 1 then a₁ else if i = 2 then a₂ else if i = 3 then a₃ else 0
  have ha : ∀ i > 3, a i = 0 := fun i hi ↦ by dsimp [a]; split_ifs <;> omega
  have ha1 : a 1 = a₁ := by simp [a]
  have ha2 : a 2 = a₂ := by simp [a]
  have ha3 : a 3 = a₃ := by simp [a]
  have hrec' : ∀ m : ℤ, 1 ≤ m → S m = ∑ j ∈ Finset.Icc 1 3, a j * S (m - j) := by
    intro m hm
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hrec m hm]
    simp only [Nat.cast_one, Nat.cast_ofNat, ha1, ha2, ha3]; ring
  have hm := master_identity_of_bounded_recurrence a ha h0 hneg hrec' n k
  rw [sum_filter_pos_mul, show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide,
    Finset.sum_pair (by decide), show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_singleton, Finset.sum_pair (by decide)] at hm
  simp only [Nat.cast_one, Nat.cast_ofNat, ha2, ha3] at hm
  rw [hm, show (k : ℤ) - 2 + 1 = (k : ℤ) - 1 by omega,
    show (k : ℤ) - 3 + 1 = (k : ℤ) - 2 by omega, show (k : ℤ) - 3 + 2 = (k : ℤ) - 1 by omega]
  ring

private lemma master_identity_order4 (a₁ a₂ a₃ a₄ : ℕ)
    {S : ℤ → ℕ} (h0 : S 0 = 1) (hneg : ∀ m < 0, S m = 0)
    (hrec : ∀ n : ℤ, 1 ≤ n →
      S n = a₁ * S (n - 1) + a₂ * S (n - 2) + a₃ * S (n - 3) + a₄ * S (n - 4))
    (n k : ℕ) :
    S ((n : ℤ) + k) =
      S n * S k + a₂ * (S ((n : ℤ) - 1) * S ((k : ℤ) - 1)) +
        a₃ * (S ((n : ℤ) - 1) * S ((k : ℤ) - 2) + S ((n : ℤ) - 2) * S ((k : ℤ) - 1)) +
        a₄ * (S ((n : ℤ) - 1) * S ((k : ℤ) - 3) +
          S ((n : ℤ) - 2) * S ((k : ℤ) - 2) + S ((n : ℤ) - 3) * S ((k : ℤ) - 1)) := by
  let a : ℕ → ℕ := fun i ↦
    if i = 1 then a₁ else if i = 2 then a₂ else if i = 3 then a₃ else if i = 4 then a₄ else 0
  have ha : ∀ i > 4, a i = 0 := fun i hi ↦ by dsimp [a]; split_ifs <;> omega
  have ha1 : a 1 = a₁ := by simp [a]
  have ha2 : a 2 = a₂ := by simp [a]
  have ha3 : a 3 = a₃ := by simp [a]
  have ha4 : a 4 = a₄ := by simp [a]
  have hrec' : ∀ m : ℤ, 1 ≤ m → S m = ∑ j ∈ Finset.Icc 1 4, a j * S (m - j) := by
    intro m hm
    rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hrec m hm]
    simp only [Nat.cast_one, Nat.cast_ofNat, ha1, ha2, ha3, ha4]; ring
  have hm := master_identity_of_bounded_recurrence a ha h0 hneg hrec' n k
  rw [sum_filter_pos_mul, show Finset.Icc 2 4 = ({2, 3, 4} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    show Finset.Icc 1 1 = ({1} : Finset ℕ) by decide,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
    Finset.sum_singleton, Finset.sum_pair (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hm
  simp only [Nat.cast_one, Nat.cast_ofNat, ha2, ha3, ha4] at hm
  rw [hm, show (k : ℤ) - 2 + 1 = (k : ℤ) - 1 by omega,
    show (k : ℤ) - 3 + 1 = (k : ℤ) - 2 by omega, show (k : ℤ) - 3 + 2 = (k : ℤ) - 1 by omega,
    show (k : ℤ) - 4 + 1 = (k : ℤ) - 3 by omega, show (k : ℤ) - 4 + 2 = (k : ℤ) - 2 by omega,
    show (k : ℤ) - 4 + 3 = (k : ℤ) - 1 by omega]
  ring

private def shiftedSeq (f : ℕ → ℕ) (s : ℕ) (m : ℤ) : ℕ := if 0 ≤ m then f (m.toNat + s) else 0

private lemma shiftedSeq_ofNat (f : ℕ → ℕ) (s n : ℕ) : shiftedSeq f s n = f (n + s) := by
  simp [shiftedSeq]

private lemma shiftedSeq_of_neg {f : ℕ → ℕ} {s : ℕ} {m : ℤ} (hm : m < 0) :
    shiftedSeq f s m = 0 := by simp [shiftedSeq, not_le.mpr hm]

private lemma shiftedSeq_sub_nat {f : ℕ → ℕ} {s j n : ℕ} (hjs : j ≤ n + s)
    (hz : n + s - j < s → f (n + s - j) = 0) :
    shiftedSeq f s ((n : ℤ) - (j : ℕ)) = f (n + s - j) := by
  rcases le_or_gt j n with hjn | hnj
  · rw [show (n : ℤ) - (j : ℕ) = ((n - j : ℕ) : ℤ) by omega, shiftedSeq_ofNat]; congr 1; omega
  · rw [shiftedSeq_of_neg (by omega), hz (by omega)]

private lemma shiftedSeq_sub1 {f : ℕ → ℕ} {s n : ℕ} (hs : 1 ≤ s) (hz : f (s - 1) = 0) :
    shiftedSeq f s ((n : ℤ) - 1) = f (n + s - 1) := by
  simpa using shiftedSeq_sub_nat (j := 1) (n := n) (by omega) fun h ↦ by
    rw [show n + s - 1 = s - 1 by omega, hz]

private lemma shiftedSeq_sub2 {f : ℕ → ℕ} {s n : ℕ} (hs : 2 ≤ s)
    (hz : ∀ i, s - 2 ≤ i → i < s → f i = 0) :
    shiftedSeq f s ((n : ℤ) - 2) = f (n + s - 2) := by
  simpa using shiftedSeq_sub_nat (j := 2) (n := n) (by omega) fun h ↦ hz _ (by omega) h

private lemma shiftedSeq_sub3 {f : ℕ → ℕ} {s n : ℕ} (h3 : 3 ≤ n + s)
    (hz : ∀ i, n + s - 3 ≤ i → i < s → f i = 0) :
    shiftedSeq f s ((n : ℤ) - 3) = f (n + s - 3) := by
  simpa using shiftedSeq_sub_nat (j := 3) (n := n) h3 fun h ↦ hz _ le_rfl h

private lemma shiftedSeq_sub4 {f : ℕ → ℕ} {s n : ℕ} (h4 : 4 ≤ n + s)
    (hz : ∀ i, i < s → f i = 0) : shiftedSeq f s ((n : ℤ) - 4) = f (n + s - 4) := by
  simpa using shiftedSeq_sub_nat (j := 4) (n := n) h4 (hz _)

end Helpers

/-! ### Narayana's Cows Sequence (`Corollary \ref{narayanacor}`) -/

section NarayanaCows

/-- Narayana's cows sequence $N_n$ (`A000930`), recalling canonical `Nat.narayanaCows`. -/
abbrev narayanaCows : ℕ → ℕ := Nat.narayanaCows

/-- Definitional unfolding of `Papers.arxiv_2212_06734.narayanaCows`. -/
theorem narayanaCows_def (n : ℕ) :
    narayanaCows n = match n with
      | 0 => 1 | 1 => 1 | 2 => 1 | m + 3 => narayanaCows (m + 2) + narayanaCows m :=
  Nat.narayanaCows_def n

/-- Base value $N_0 = 1$. -/
@[simp] theorem narayanaCows_zero : narayanaCows 0 = 1 := Nat.narayanaCows_zero
/-- Base value $N_1 = 1$. -/
@[simp] theorem narayanaCows_one : narayanaCows 1 = 1 := Nat.narayanaCows_one
/-- Base value $N_2 = 1$. -/
@[simp] theorem narayanaCows_two : narayanaCows 2 = 1 := Nat.narayanaCows_two

/-- Defining recurrence $N_{n+3} = N_{n+2} + N_n$. -/
@[simp] theorem narayanaCows_add_three (n : ℕ) :
    narayanaCows (n + 3) = narayanaCows (n + 2) + narayanaCows n :=
  Nat.narayanaCows_add_three n

/-- Zero-extended Narayana's cows sequence on `ℤ`: `narayanaCows m.toNat` for `0 ≤ m`
and `0` for `m < 0`. -/
def narayanaCowsZ (m : ℤ) : ℕ :=
  if 0 ≤ m then narayanaCows m.toNat else 0

/-- Definitional unfolding of `Papers.arxiv_2212_06734.narayanaCowsZ`. -/
theorem narayanaCowsZ_def (m : ℤ) :
    narayanaCowsZ m = if 0 ≤ m then narayanaCows m.toNat else 0 := rfl

/-- On natural numbers `n : ℕ`, `narayanaCowsZ n = narayanaCows n`. -/
@[simp] theorem narayanaCowsZ_ofNat (n : ℕ) : narayanaCowsZ n = narayanaCows n := by
  simp [narayanaCowsZ_def]

/-- Boundary values `narayanaCowsZ m = 0` for `m < 0`. -/
theorem narayanaCowsZ_of_neg {m : ℤ} (hm : m < 0) : narayanaCowsZ m = 0 := by
  simp [narayanaCowsZ_def, not_le.mpr hm]

private lemma narayanaCowsZ_rec :
    ∀ n : ℤ, 1 ≤ n →
      narayanaCowsZ n =
        1 * narayanaCowsZ (n - 1) + 0 * narayanaCowsZ (n - 2) + 1 * narayanaCowsZ (n - 3) := by
  intro n hn
  rw [one_mul, zero_mul, add_zero, one_mul]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  have hnm : n = ((m + 1 : ℕ) : ℤ) := by omega
  rw [hnm]
  match m with
  | 0 =>
    rw [show ((0 + 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by rfl,
      narayanaCowsZ_ofNat, narayanaCowsZ_ofNat, narayanaCowsZ_of_neg (by omega)]; simp
  | 1 =>
    rw [show ((1 + 1 : ℕ) : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      show ((2 : ℕ) : ℤ) - 1 = ((1 : ℕ) : ℤ) by rfl,
      narayanaCowsZ_ofNat, narayanaCowsZ_ofNat, narayanaCowsZ_of_neg (by omega)]; simp
  | k + 2 =>
    rw [show ((k + 2 + 1 : ℕ) : ℤ) = ((k + 3 : ℕ) : ℤ) by omega,
      show ((k + 3 : ℕ) : ℤ) - 1 = ((k + 2 : ℕ) : ℤ) by omega,
      show ((k + 3 : ℕ) : ℤ) - 3 = (k : ℤ) by omega,
      narayanaCowsZ_ofNat, narayanaCowsZ_ofNat, narayanaCowsZ_ofNat, narayanaCows_add_three]

/-- Identification of `narayanaCowsZ` with `fullHistorySeq` for active tile lengths `{1, 3}`
(`a 1 = a 3 = 1`, `a k = 0` otherwise). -/
theorem narayanaCowsZ_eq_fullHistorySeq (m : ℤ) :
    narayanaCowsZ m = fullHistorySeq (fun k ↦ if k = 1 ∨ k = 3 then 1 else 0) m := by
  let a : ℕ → ℕ := fun k ↦ if k = 1 ∨ k = 3 then 1 else 0
  have ha : ∀ k > 3, a k = 0 := fun k hk ↦ by dsimp [a]; split_ifs <;> omega
  have hrec : ∀ n : ℤ, 1 ≤ n →
      narayanaCowsZ n = ∑ k ∈ Finset.Icc 1 3, a k * narayanaCowsZ (n - k) := by
    intro n hn
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have ha1 : a 1 = 1 := by simp [a]
    have ha2 : a 2 = 0 := by simp [a]
    have ha3 : a 3 = 1 := by simp [a]
    simp only [Nat.cast_one, Nat.cast_ofNat, ha1, ha2, ha3, ← add_assoc]
    exact narayanaCowsZ_rec n hn
  exact eq_fullHistorySeq_of_recurrence_bounded ha (narayanaCowsZ_ofNat 0)
    (fun _ hk ↦ narayanaCowsZ_of_neg hk) hrec m

/-- Unconditional integer-indexed Narayana's cows convolution identity, derived from
`master_identity_of_bounded_recurrence`:
$N_{n+k} = N_n N_k + N_{n-1} N_{k-2} + N_{n-2} N_{k-1}$ for all `n, k : ℕ`. -/
theorem narayanaCowsZ_add (n k : ℕ) :
    narayanaCowsZ (n + k) =
      narayanaCowsZ n * narayanaCowsZ k +
        narayanaCowsZ ((n : ℤ) - 1) * narayanaCowsZ ((k : ℤ) - 2) +
        narayanaCowsZ ((n : ℤ) - 2) * narayanaCowsZ ((k : ℤ) - 1) := by
  have hm := master_identity_order3 1 0 1 (narayanaCowsZ_ofNat 0)
    (fun _ h ↦ narayanaCowsZ_of_neg h) narayanaCowsZ_rec n k
  rw [hm]; ring

/-- Unconditional even-index Narayana's cows identity on `ℤ`:
$N_{2n} = N_n^2 + 2 N_{n-1} N_{n-2}$ for all `n : ℕ`. -/
theorem narayanaCowsZ_two_mul (n : ℕ) :
    narayanaCowsZ (2 * n) =
      narayanaCowsZ n ^ 2 + 2 * narayanaCowsZ ((n : ℤ) - 1) * narayanaCowsZ ((n : ℤ) - 2) := by
  have h := narayanaCowsZ_add n n
  rw [show 2 * (n : ℤ) = (n : ℤ) + n by omega, h]; ring

/-- Unconditional odd-index Narayana's cows identity on `ℤ`:
$N_{2n+1} = N_{n-1}^2 + N_n (N_{n-2} + N_{n+1})$ for all `n : ℕ`. -/
theorem narayanaCowsZ_two_mul_add_one (n : ℕ) :
    narayanaCowsZ (2 * n + 1) =
      narayanaCowsZ ((n : ℤ) - 1) ^ 2 +
        narayanaCowsZ n * (narayanaCowsZ ((n : ℤ) - 2) + narayanaCowsZ (n + 1)) := by
  have h := narayanaCowsZ_add n (n + 1)
  rw [show 2 * (n : ℤ) + 1 = (n : ℤ) + ((n + 1 : ℕ) : ℤ) by omega, h,
    show ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 by omega,
    show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega]
  ring

/-- Narayana's cows convolution identity on `ℕ`:
$N_{n+k} = N_n N_k + N_{n-1} N_{k-2} + N_{n-2} N_{k-1}$ for `2 ≤ n` and `2 ≤ k`. -/
theorem narayanaCows_add {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    narayanaCows (n + k) =
      narayanaCows n * narayanaCows k +
        narayanaCows (n - 1) * narayanaCows (k - 2) +
        narayanaCows (n - 2) * narayanaCows (k - 1) := by
  have h := narayanaCowsZ_add n k
  rw [show (n : ℤ) + k = ((n + k : ℕ) : ℤ) by omega,
    show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) by omega,
    show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
    show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega] at h
  simpa only [narayanaCowsZ_ofNat] using h

/-- Even-index Narayana's cows identity on `ℕ`:
$N_{2n} = N_n^2 + 2 N_{n-1} N_{n-2}$ for `2 ≤ n`. -/
theorem narayanaCows_two_mul {n : ℕ} (hn : 2 ≤ n) :
    narayanaCows (2 * n) =
      narayanaCows n ^ 2 + 2 * narayanaCows (n - 1) * narayanaCows (n - 2) := by
  rw [two_mul, narayanaCows_add hn hn]; ring

/-- Odd-index Narayana's cows identity on `ℕ`:
$N_{2n+1} = N_{n-1}^2 + N_n (N_{n-2} + N_{n+1})$ for `2 ≤ n`. -/
theorem narayanaCows_two_mul_add_one {n : ℕ} (hn : 2 ≤ n) :
    narayanaCows (2 * n + 1) =
      narayanaCows (n - 1) ^ 2 +
        narayanaCows n * (narayanaCows (n - 2) + narayanaCows (n + 1)) := by
  rw [show 2 * n + 1 = n + (n + 1) by omega, narayanaCows_add hn (by omega : 2 ≤ n + 1),
    show n + 1 - 2 = n - 1 by omega, show n + 1 - 1 = n by omega]
  ring

end NarayanaCows

/-! ### Padovan Sequence (`Corollary \ref{padovancor}`) -/

section Padovan

private lemma padovan_one_two {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i < 3) : Nat.padovan i = 0 := by
  match i with | 1 => rfl | 2 => rfl

private lemma padovan_shift_rec :
    ∀ n : ℤ, 1 ≤ n →
      shiftedSeq Nat.padovan 3 n =
        0 * shiftedSeq Nat.padovan 3 (n - 1) + 1 * shiftedSeq Nat.padovan 3 (n - 2) +
          1 * shiftedSeq Nat.padovan 3 (n - 3) := by
  intro n hn
  rw [zero_mul, zero_add, one_mul, one_mul]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  rw [show n = ((m + 1 : ℕ) : ℤ) by omega, shiftedSeq_ofNat,
    show m + 1 + 3 = (m + 1) + 3 by omega, Nat.padovan_add_three,
    shiftedSeq_sub2 (by omega) (fun i _ hi3 ↦ padovan_one_two (by omega) hi3),
    shiftedSeq_sub3 (by omega) (fun i hi1 hi3 ↦ padovan_one_two (by omega) hi3)]
  congr 1

/-- Identification of the shifted Padovan sequence `n ↦ P_{n+3}` with `fullHistorySeq` for active
tile lengths `{2, 3}` (`S(-2) = P_1 = 0`, `S(-1) = P_2 = 0`, `S_0 = P_3 = 1`, `S_n = P_{n+3}`). -/
theorem padovan_add_three_eq_fullHistorySeq (n : ℕ) :
    Nat.padovan (n + 3) = fullHistorySeq (fun k ↦ if k = 2 ∨ k = 3 then 1 else 0) n := by
  let a : ℕ → ℕ := fun k ↦ if k = 2 ∨ k = 3 then 1 else 0
  have ha : ∀ k > 3, a k = 0 := fun k hk ↦ by dsimp [a]; split_ifs <;> omega
  have h0 : shiftedSeq Nat.padovan 3 0 = 1 := by rw [← Nat.cast_zero, shiftedSeq_ofNat]; simp
  have hrec : ∀ m : ℤ, 1 ≤ m →
      shiftedSeq Nat.padovan 3 m =
        ∑ k ∈ Finset.Icc 1 3, a k * shiftedSeq Nat.padovan 3 (m - k) := by
    intro m hm
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have ha1 : a 1 = 0 := by simp [a]
    have ha2 : a 2 = 1 := by simp [a]
    have ha3 : a 3 = 1 := by simp [a]
    simp only [Nat.cast_one, Nat.cast_ofNat, ha1, ha2, ha3, ← add_assoc]
    exact padovan_shift_rec m hm
  rw [← shiftedSeq_ofNat Nat.padovan 3 n]
  exact eq_fullHistorySeq_of_recurrence_bounded ha h0 (fun _ hk ↦ shiftedSeq_of_neg hk) hrec n

/-- Padovan convolution identity: for all `n, k : ℕ`,
$P_{n+k} = P_{n+1} P_{k+2} + P_{n+2} P_{k+1} + P_n P_k$. -/
theorem padovan_add (n k : ℕ) :
    Nat.padovan (n + k) =
      Nat.padovan (n + 1) * Nat.padovan (k + 2) + Nat.padovan (n + 2) * Nat.padovan (k + 1) +
        Nat.padovan n * Nat.padovan k := by
  match n, k with
  | 0, k => simp
  | 1, k => simp [add_comm 1 k]
  | n' + 2, 0 => simp
  | n' + 2, k' + 1 =>
    have h0 : shiftedSeq Nat.padovan 3 0 = 1 := by rw [← Nat.cast_zero, shiftedSeq_ofNat]; simp
    have hm := master_identity_order3 0 1 1 h0 (fun _ h ↦ shiftedSeq_of_neg h)
      padovan_shift_rec n' k'
    rw [one_mul, one_mul, show (n' : ℤ) + k' = ((n' + k' : ℕ) : ℤ) by omega,
      shiftedSeq_ofNat, shiftedSeq_ofNat, shiftedSeq_ofNat,
      shiftedSeq_sub1 (by omega) rfl, shiftedSeq_sub1 (by omega) rfl,
      shiftedSeq_sub2 (by omega) (fun i _ hi3 ↦ padovan_one_two (by omega) hi3),
      shiftedSeq_sub2 (by omega) (fun i _ hi3 ↦ padovan_one_two (by omega) hi3)] at hm
    have hrecP : Nat.padovan (n' + 4) = Nat.padovan (n' + 2) + Nat.padovan (n' + 1) :=
      Nat.padovan_add_three (n' + 1)
    rw [show n' + 2 + (k' + 1) = n' + k' + 3 by omega, hm,
      show n' + 3 - 1 = n' + 2 by omega, show k' + 3 - 1 = k' + 2 by omega,
      show k' + 3 - 2 = k' + 1 by omega, show n' + 3 - 2 = n' + 1 by omega,
      show n' + 2 + 1 = n' + 3 by omega, show n' + 2 + 2 = n' + 4 by omega,
      show k' + 1 + 2 = k' + 3 by omega, show k' + 1 + 1 = k' + 2 by omega, hrecP]; ring

/-- Even-index Padovan identity: $P_{2n} = P_n^2 + 2 P_{n+1} P_{n+2}$ for all `n : ℕ`. -/
theorem padovan_two_mul (n : ℕ) :
    Nat.padovan (2 * n) = Nat.padovan n ^ 2 + 2 * Nat.padovan (n + 1) * Nat.padovan (n + 2) := by
  rw [two_mul, padovan_add n n]; ring

/-- Odd-index Padovan identity: $P_{2n+1} = P_{n+2}^2 + P_{n+1} P_{n+3} + P_n P_{n+1}$
for all `n : ℕ`. -/
theorem padovan_two_mul_add_one (n : ℕ) :
    Nat.padovan (2 * n + 1) =
      Nat.padovan (n + 2) ^ 2 + Nat.padovan (n + 1) * Nat.padovan (n + 3) +
        Nat.padovan n * Nat.padovan (n + 1) := by
  rw [show 2 * n + 1 = n + (n + 1) by omega, padovan_add n (n + 1)]; ring

end Padovan

/-! ### Tribonacci Sequence (Tribonacci Corollary and Remark) -/

section Tribonacci

private lemma tribonacci_lt_two {i : ℕ} (hi : i < 2) : Nat.tribonacci i = 0 := by
  match i with | 0 => rfl | 1 => rfl

private lemma tribonacci_shift_rec :
    ∀ n : ℤ, 1 ≤ n →
      shiftedSeq Nat.tribonacci 2 n =
        1 * shiftedSeq Nat.tribonacci 2 (n - 1) + 1 * shiftedSeq Nat.tribonacci 2 (n - 2) +
          1 * shiftedSeq Nat.tribonacci 2 (n - 3) := by
  intro n hn
  rw [one_mul, one_mul, one_mul]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  rw [show n = ((m + 1 : ℕ) : ℤ) by omega, shiftedSeq_ofNat,
    show m + 1 + 2 = m + 3 by omega, Nat.tribonacci_add_three,
    shiftedSeq_sub1 (by omega) rfl,
    shiftedSeq_sub2 (by omega) (fun i _ hi2 ↦ tribonacci_lt_two hi2),
    shiftedSeq_sub3 (by omega) (fun i _ hi2 ↦ tribonacci_lt_two hi2),
    show m + 1 + 2 - 1 = m + 2 by omega, show m + 1 + 2 - 2 = m + 1 by omega,
    show m + 1 + 2 - 3 = m by omega]
  omega

/-- Identification of the shifted Tribonacci sequence `n ↦ T_{n+2}` with `fullHistorySeq` for
active tile lengths `{1, 2, 3}` (`S(-2) = T_0 = 0`, `S(-1) = T_1 = 0`, `S_0 = T_2 = 1`,
`S_n = T_{n+2}`). -/
theorem tribonacci_add_two_eq_fullHistorySeq (n : ℕ) :
    Nat.tribonacci (n + 2) =
      fullHistorySeq (fun k ↦ if k = 1 ∨ k = 2 ∨ k = 3 then 1 else 0) n := by
  let a : ℕ → ℕ := fun k ↦ if k = 1 ∨ k = 2 ∨ k = 3 then 1 else 0
  have ha : ∀ k > 3, a k = 0 := fun k hk ↦ by dsimp [a]; split_ifs <;> omega
  have h0 : shiftedSeq Nat.tribonacci 2 0 = 1 := by rw [← Nat.cast_zero, shiftedSeq_ofNat]; simp
  have hrec : ∀ m : ℤ, 1 ≤ m →
      shiftedSeq Nat.tribonacci 2 m =
        ∑ k ∈ Finset.Icc 1 3, a k * shiftedSeq Nat.tribonacci 2 (m - k) := by
    intro m hm
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    have ha1 : a 1 = 1 := by simp [a]
    have ha2 : a 2 = 1 := by simp [a]
    have ha3 : a 3 = 1 := by simp [a]
    simp only [Nat.cast_one, Nat.cast_ofNat, ha1, ha2, ha3, ← add_assoc]
    exact tribonacci_shift_rec m hm
  rw [← shiftedSeq_ofNat Nat.tribonacci 2 n]
  exact eq_fullHistorySeq_of_recurrence_bounded ha h0 (fun _ hk ↦ shiftedSeq_of_neg hk) hrec n

/-- Tribonacci convolution identity: for `1 ≤ n` and `1 ≤ k`,
$T_{n+k} = T_{n+1} T_{k+1} + T_n T_k + T_n T_{k-1} + T_{n-1} T_k$. -/
theorem tribonacci_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.tribonacci (n + k) =
      Nat.tribonacci (n + 1) * Nat.tribonacci (k + 1) +
        Nat.tribonacci n * Nat.tribonacci k +
        Nat.tribonacci n * Nat.tribonacci (k - 1) +
        Nat.tribonacci (n - 1) * Nat.tribonacci k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h0 : shiftedSeq Nat.tribonacci 2 0 = 1 := by rw [← Nat.cast_zero, shiftedSeq_ofNat]; simp
  have hm := master_identity_order3 1 1 1 h0 (fun _ h ↦ shiftedSeq_of_neg h)
    tribonacci_shift_rec n' k'
  rw [one_mul, one_mul, show (n' : ℤ) + k' = ((n' + k' : ℕ) : ℤ) by omega,
    shiftedSeq_ofNat, shiftedSeq_ofNat, shiftedSeq_ofNat,
    shiftedSeq_sub1 (by omega) rfl, shiftedSeq_sub1 (by omega) rfl,
    shiftedSeq_sub2 (by omega) (fun i _ hi2 ↦ tribonacci_lt_two hi2),
    shiftedSeq_sub2 (by omega) (fun i _ hi2 ↦ tribonacci_lt_two hi2)] at hm
  rw [show n' + 1 + (k' + 1) = n' + k' + 2 by omega, hm,
    show n' + 2 - 1 = n' + 1 by omega, show k' + 2 - 1 = k' + 1 by omega]
  simp only [Nat.add_sub_cancel]; ring

/-- Even-index Tribonacci identity: $T_{2n} = T_{n+1}^2 + T_n^2 + 2 T_n T_{n-1}$
for all `n : ℕ`. -/
theorem tribonacci_two_mul (n : ℕ) :
    Nat.tribonacci (2 * n) =
      Nat.tribonacci (n + 1) ^ 2 + Nat.tribonacci n ^ 2 +
        2 * Nat.tribonacci n * Nat.tribonacci (n - 1) := by
  rcases n with _ | n'
  · simp
  · rw [two_mul, tribonacci_add (by omega) (by omega)]; ring

/-- Odd-index Tribonacci identity over `ℤ`: for all `n : ℕ`,
$T_{2n+1} = T_n^2 - T_{n+1}^2 + 2 T_{n+1} T_{n+2}$. -/
theorem tribonacci_two_mul_add_one_int (n : ℕ) :
    (Nat.tribonacci (2 * n + 1) : ℤ) =
      (Nat.tribonacci n : ℤ) ^ 2 - (Nat.tribonacci (n + 1) : ℤ) ^ 2 +
        2 * (Nat.tribonacci (n + 1) : ℤ) * (Nat.tribonacci (n + 2) : ℤ) := by
  rcases n with _ | n'
  · simp
  · have h := tribonacci_add (n := n' + 1) (k := n' + 2) (by omega) (by omega)
    have hrec : Nat.tribonacci (n' + 3) =
        Nat.tribonacci n' + Nat.tribonacci (n' + 1) + Nat.tribonacci (n' + 2) :=
      Nat.tribonacci_add_three n'
    rw [show n' + 1 + (n' + 2) = 2 * (n' + 1) + 1 by omega, show n' + 1 + 1 = n' + 2 by omega,
      show n' + 2 + 1 = n' + 3 by omega, show n' + 2 - 1 = n' + 1 by omega,
      show n' + 1 - 1 = n' by omega] at h
    zify at h hrec
    have hsub : (Nat.tribonacci n' : ℤ) =
        (Nat.tribonacci (n' + 3) : ℤ) - (Nat.tribonacci (n' + 2) : ℤ) -
          (Nat.tribonacci (n' + 1) : ℤ) := by
      omega
    rw [show n' + 1 + 1 = n' + 2 by omega, show n' + 1 + 2 = n' + 3 by omega, h, hsub]; ring

/-- Sharp repaired odd-index Tribonacci identity on `ℕ`:
$T_{2n+1} = T_n^2 + (2 T_{n+1} T_{n+2} - T_{n+1}^2)$ for all `n : ℕ`
(non-truncating since $T_{n+1} \le T_{n+2} \le 2 T_{n+2}$). -/
theorem tribonacci_two_mul_add_one (n : ℕ) :
    Nat.tribonacci (2 * n + 1) =
      Nat.tribonacci n ^ 2 +
        (2 * Nat.tribonacci (n + 1) * Nat.tribonacci (n + 2) - Nat.tribonacci (n + 1) ^ 2) := by
  have hle : Nat.tribonacci (n + 1) ≤ 2 * Nat.tribonacci (n + 2) :=
    le_trans (Nat.tribonacci_mono (by omega : n + 1 ≤ n + 2)) (by omega)
  have hle_sq : Nat.tribonacci (n + 1) ^ 2 ≤
    2 * Nat.tribonacci (n + 1) * Nat.tribonacci (n + 2) := by
    simpa [sq, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left (Nat.tribonacci (n + 1)) hle
  zify [hle_sq]; rw [tribonacci_two_mul_add_one_int]; ring

end Tribonacci

/-! ### Tetranacci Sequence (Tetranacci Corollary and Remark) -/

section Tetranacci

/-- Bridge between canonical `Nat.kBonacci 4` and multistep `Nat.fibStep 4`:
`Nat.kBonacci 4 (n + 3) = Nat.fibStep 4 (n + 1)` for all `n : ℕ`. -/
theorem kBonacci_four_add_one_eq_fibStep (n : ℕ) :
    Nat.kBonacci 4 (n + 3) = Nat.fibStep 4 (n + 1) :=
  (Nat.fibStep_succ_eq_kBonacci (by omega : 2 ≤ 4) n).symm

/-- Bridge between `Nat.kBonacci 4` and `Nat.tetranacci`:
`Nat.kBonacci 4 (n + 2) = Nat.tetranacci n` for all `n : ℕ`. -/
theorem kBonacci_four_add_two_eq_tetranacci (n : ℕ) :
    Nat.kBonacci 4 (n + 2) = Nat.tetranacci n := by
  rcases n with _ | m
  · rw [Nat.kBonacci_eq_zero_of_lt (by omega : 2 < 4 - 1), Nat.tetranacci_zero]
  · rw [show m + 1 + 2 = m + 3 by omega, kBonacci_four_add_one_eq_fibStep, Nat.tetranacci_def]

private lemma kBonacci_four_add_four (n : ℕ) :
    Nat.kBonacci 4 (n + 4) =
      Nat.kBonacci 4 (n + 3) + Nat.kBonacci 4 (n + 2) +
        Nat.kBonacci 4 (n + 1) + Nat.kBonacci 4 n := by
  rw [Nat.kBonacci_add_eq_sum (by omega : 1 ≤ 4) n,
    show Finset.Ico n (n + 4) = ({n, n + 1, n + 2, n + 3} : Finset ℕ) by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_pair (by omega)]
  omega

private lemma kBonacci_four_lt_three {i : ℕ} (hi : i < 3) : Nat.kBonacci 4 i = 0 :=
  Nat.kBonacci_eq_zero_of_lt (by omega : i < 4 - 1)

private lemma tetranacci_shift_rec :
    ∀ n : ℤ, 1 ≤ n →
      shiftedSeq (Nat.kBonacci 4) 3 n =
        1 * shiftedSeq (Nat.kBonacci 4) 3 (n - 1) +
          1 * shiftedSeq (Nat.kBonacci 4) 3 (n - 2) +
          1 * shiftedSeq (Nat.kBonacci 4) 3 (n - 3) +
          1 * shiftedSeq (Nat.kBonacci 4) 3 (n - 4) := by
  intro n hn
  rw [one_mul, one_mul, one_mul, one_mul]
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n - 1)
  rw [show n = ((m + 1 : ℕ) : ℤ) by omega, shiftedSeq_ofNat,
    show m + 1 + 3 = m + 4 by omega, kBonacci_four_add_four,
    shiftedSeq_sub1 (by omega) rfl,
    shiftedSeq_sub2 (by omega) (fun i _ hi3 ↦ kBonacci_four_lt_three hi3),
    shiftedSeq_sub3 (by omega) (fun i _ hi3 ↦ kBonacci_four_lt_three hi3),
    shiftedSeq_sub4 (by omega) (fun i hi3 ↦ kBonacci_four_lt_three hi3)]
  congr 1

/-- Identification of the shifted Tetranacci sequence `n ↦ Q_{n+3}` with `fullHistorySeq` for
active tile lengths `{1, 2, 3, 4}` (`S(-3) = Q_0 = 0`, `S(-2) = Q_1 = 0`, `S(-1) = Q_2 = 0`,
`S_0 = Q_3 = 1`, `S_n = Q_{n+3}`). -/
theorem tetranacci_add_three_eq_fullHistorySeq (n : ℕ) :
    Nat.kBonacci 4 (n + 3) =
      fullHistorySeq (fun k ↦ if k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 then 1 else 0) n := by
  let a : ℕ → ℕ := fun k ↦ if k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 then 1 else 0
  have ha : ∀ k > 4, a k = 0 := fun k hk ↦ by dsimp [a]; split_ifs <;> omega
  have h0 : shiftedSeq (Nat.kBonacci 4) 3 0 = 1 := by
    rw [← Nat.cast_zero, shiftedSeq_ofNat]
    exact Nat.kBonacci_sub_one (by omega : 1 ≤ 4)
  have hrec : ∀ m : ℤ, 1 ≤ m →
      shiftedSeq (Nat.kBonacci 4) 3 m =
        ∑ k ∈ Finset.Icc 1 4, a k * shiftedSeq (Nat.kBonacci 4) 3 (m - k) := by
    intro m hm
    rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]
    have ha1 : a 1 = 1 := by simp [a]
    have ha2 : a 2 = 1 := by simp [a]
    have ha3 : a 3 = 1 := by simp [a]
    have ha4 : a 4 = 1 := by simp [a]
    simp only [Nat.cast_one, Nat.cast_ofNat, ha1, ha2, ha3, ha4, ← add_assoc]
    exact tetranacci_shift_rec m hm
  rw [← shiftedSeq_ofNat (Nat.kBonacci 4) 3 n]
  exact eq_fullHistorySeq_of_recurrence_bounded ha h0 (fun _ hk ↦ shiftedSeq_of_neg hk) hrec n

/-- Tetranacci convolution identity: for `1 ≤ n` and `1 ≤ k`,
$Q_{n+k} = Q_{n+2} Q_{k+1} + Q_{n+1} (Q_{k+2} - Q_{k+1}) + Q_n (Q_{k-1} + Q_k) + Q_{n-1} Q_k$. -/
theorem tetranacci_add {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.kBonacci 4 (n + k) =
      Nat.kBonacci 4 (n + 2) * Nat.kBonacci 4 (k + 1) +
        Nat.kBonacci 4 (n + 1) * (Nat.kBonacci 4 (k + 2) - Nat.kBonacci 4 (k + 1)) +
        Nat.kBonacci 4 n * (Nat.kBonacci 4 (k - 1) + Nat.kBonacci 4 k) +
        Nat.kBonacci 4 (n - 1) * Nat.kBonacci 4 k := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases Nat.eq_or_lt_of_le hk with rfl | hk2
  · simp [Nat.kBonacci_sub_one (by omega : 1 ≤ 4)]
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk2
    have h0 : shiftedSeq (Nat.kBonacci 4) 3 0 = 1 := by
      rw [← Nat.cast_zero, shiftedSeq_ofNat]
      exact Nat.kBonacci_sub_one (by omega : 1 ≤ 4)
    have hm := master_identity_order4 1 1 1 1 h0 (fun _ h ↦ shiftedSeq_of_neg h)
      tetranacci_shift_rec n' k'
    rw [one_mul, one_mul, one_mul, show (n' : ℤ) + k' = ((n' + k' : ℕ) : ℤ) by omega,
      shiftedSeq_ofNat, shiftedSeq_ofNat, shiftedSeq_ofNat,
      shiftedSeq_sub1 (by omega) rfl, shiftedSeq_sub1 (by omega) rfl,
      shiftedSeq_sub2 (by omega) (fun i _ hi3 ↦ kBonacci_four_lt_three hi3),
      shiftedSeq_sub2 (by omega) (fun i _ hi3 ↦ kBonacci_four_lt_three hi3),
      shiftedSeq_sub3 (by omega) (fun i _ hi3 ↦ kBonacci_four_lt_three hi3),
      shiftedSeq_sub3 (by omega) (fun i _ hi3 ↦ kBonacci_four_lt_three hi3)] at hm
    have hsubQ : Nat.kBonacci 4 (k' + 4) - Nat.kBonacci 4 (k' + 3) =
        Nat.kBonacci 4 (k' + 2) + Nat.kBonacci 4 (k' + 1) + Nat.kBonacci 4 k' := by
      rw [kBonacci_four_add_four]; omega
    rw [show n' + 1 + (k' + 2) = n' + k' + 3 by omega, hm]
    simp only [Nat.add_sub_cancel]
    rw [show n' + 3 - 1 = n' + 2 by omega, show n' + 3 - 2 = n' + 1 by omega,
      show k' + 3 - 1 = k' + 2 by omega, show k' + 3 - 2 = k' + 1 by omega,
      show n' + 1 + 2 = n' + 3 by omega, show n' + 1 + 1 = n' + 2 by omega,
      show k' + 2 + 1 = k' + 3 by omega, show k' + 2 + 2 = k' + 4 by omega,
      show k' + 2 - 1 = k' + 1 by omega, hsubQ]
    ring

/-- Even-index Tetranacci identity over `ℤ`:
$Q_{2n} = 2 Q_{n+2} Q_{n+1} - Q_{n+1}^2 + Q_n^2 + 2 Q_n Q_{n-1}$ for all `n : ℕ`. -/
theorem tetranacci_two_mul_int (n : ℕ) :
    (Nat.kBonacci 4 (2 * n) : ℤ) =
      2 * (Nat.kBonacci 4 (n + 2) : ℤ) * (Nat.kBonacci 4 (n + 1) : ℤ) -
        (Nat.kBonacci 4 (n + 1) : ℤ) ^ 2 + (Nat.kBonacci 4 n : ℤ) ^ 2 +
        2 * (Nat.kBonacci 4 n : ℤ) * (Nat.kBonacci 4 (n - 1) : ℤ) := by
  rcases n with _ | n'
  · simp
  · have h := tetranacci_add (n := n' + 1) (k := n' + 1) (by omega) (by omega)
    rw [← two_mul] at h
    zify [Nat.kBonacci_mono (by omega : 2 ≤ 4) (by omega : n' + 2 ≤ n' + 3)] at h
    rw [h]; ring

/-- Even-index Tetranacci identity on `ℕ`:
$Q_{2n} = (2 Q_{n+2} Q_{n+1} - Q_{n+1}^2) + Q_n^2 + 2 Q_n Q_{n-1}$ for all `n : ℕ`. -/
theorem tetranacci_two_mul (n : ℕ) :
    Nat.kBonacci 4 (2 * n) =
      (2 * Nat.kBonacci 4 (n + 2) * Nat.kBonacci 4 (n + 1) - Nat.kBonacci 4 (n + 1) ^ 2) +
        Nat.kBonacci 4 n ^ 2 + 2 * Nat.kBonacci 4 n * Nat.kBonacci 4 (n - 1) := by
  have hle : Nat.kBonacci 4 (n + 1) ≤ 2 * Nat.kBonacci 4 (n + 2) :=
    le_trans (Nat.kBonacci_mono (by omega : 2 ≤ 4) (by omega : n + 1 ≤ n + 2)) (by omega)
  have hle_sq : Nat.kBonacci 4 (n + 1) ^ 2 ≤
    2 * Nat.kBonacci 4 (n + 2) * Nat.kBonacci 4 (n + 1) := by
    simpa [sq] using Nat.mul_le_mul_right (Nat.kBonacci 4 (n + 1)) hle
  zify [hle_sq]; rw [tetranacci_two_mul_int]

/-- Odd-index Tetranacci identity over `ℤ`:
$Q_{2n+1} = Q_{n+2}^2 - Q_{n+1}^2 + Q_n^2 + 2 Q_{n+1} (Q_{n+3} - Q_{n+2})$ for all `n : ℕ`. -/
theorem tetranacci_two_mul_add_one_int (n : ℕ) :
    (Nat.kBonacci 4 (2 * n + 1) : ℤ) =
      (Nat.kBonacci 4 (n + 2) : ℤ) ^ 2 - (Nat.kBonacci 4 (n + 1) : ℤ) ^ 2 +
        (Nat.kBonacci 4 n : ℤ) ^ 2 +
        2 * (Nat.kBonacci 4 (n + 1) : ℤ) *
          ((Nat.kBonacci 4 (n + 3) : ℤ) - (Nat.kBonacci 4 (n + 2) : ℤ)) := by
  rcases n with _ | n'
  · simp
  · have h := tetranacci_add (n := n' + 1) (k := n' + 2) (by omega) (by omega)
    have hrec : Nat.kBonacci 4 (n' + 4) =
        Nat.kBonacci 4 (n' + 3) + Nat.kBonacci 4 (n' + 2) +
          Nat.kBonacci 4 (n' + 1) + Nat.kBonacci 4 n' :=
      kBonacci_four_add_four n'
    rw [show n' + 1 + (n' + 2) = 2 * (n' + 1) + 1 by omega, show n' + 1 + 2 = n' + 3 by omega,
      show n' + 2 + 1 = n' + 3 by omega, show n' + 1 + 1 = n' + 2 by omega,
      show n' + 2 + 2 = n' + 4 by omega, show n' + 2 - 1 = n' + 1 by omega,
      show n' + 1 - 1 = n' by omega] at h
    zify [Nat.kBonacci_mono (by omega : 2 ≤ 4) (by omega : n' + 3 ≤ n' + 4)] at h
    zify at hrec
    have hsub : (Nat.kBonacci 4 n' : ℤ) =
        (Nat.kBonacci 4 (n' + 4) : ℤ) - (Nat.kBonacci 4 (n' + 3) : ℤ) -
          (Nat.kBonacci 4 (n' + 2) : ℤ) - (Nat.kBonacci 4 (n' + 1) : ℤ) := by omega
    rw [show n' + 1 + 2 = n' + 3 by omega, show n' + 1 + 1 = n' + 2 by omega,
      show n' + 1 + 3 = n' + 4 by omega, h, hsub]; ring

/-- Odd-index Tetranacci identity on `ℕ`:
$Q_{2n+1} = (Q_{n+2}^2 - Q_{n+1}^2) + Q_n^2 + 2 Q_{n+1} (Q_{n+3} - Q_{n+2})$ for all `n : ℕ`. -/
theorem tetranacci_two_mul_add_one (n : ℕ) :
    Nat.kBonacci 4 (2 * n + 1) =
      (Nat.kBonacci 4 (n + 2) ^ 2 - Nat.kBonacci 4 (n + 1) ^ 2) + Nat.kBonacci 4 n ^ 2 +
        2 * Nat.kBonacci 4 (n + 1) * (Nat.kBonacci 4 (n + 3) - Nat.kBonacci 4 (n + 2)) := by
  have hle1 : Nat.kBonacci 4 (n + 1) ^ 2 ≤ Nat.kBonacci 4 (n + 2) ^ 2 :=
    Nat.pow_le_pow_left (Nat.kBonacci_mono (by omega : 2 ≤ 4) (by omega : n + 1 ≤ n + 2)) 2
  have hle2 : Nat.kBonacci 4 (n + 2) ≤ Nat.kBonacci 4 (n + 3) :=
    Nat.kBonacci_mono (by omega : 2 ≤ 4) (by omega : n + 2 ≤ n + 3)
  zify [hle1, hle2]; rw [tetranacci_two_mul_add_one_int]

end Tetranacci

/-! ### Concrete Evaluation Checks -/

section ConcreteChecks

/-- Concrete consistency checks instantiating the addition and duplication identities for
Narayana's cows, Padovan, Tribonacci (including the repaired odd-index identity), and
Tetranacci sequences. -/
theorem higher_order_identities_check :
    narayanaCows (2 + 3) = 4 ∧
      narayanaCows (2 * 3) = 6 ∧
      Nat.padovan (3 + 4) = 1 ∧
      Nat.padovan (2 * 4) = 2 ∧
      Nat.tribonacci (2 + 3) = 4 ∧
      (Nat.tribonacci (2 * 2 + 1) : ℤ) = 4 ∧
      Nat.kBonacci 4 (2 + 3) = 2 ∧
      Nat.kBonacci 4 (2 * 3) = 4 ∧
      Nat.kBonacci 4 (2 * 3 + 1) = 8 := by
  have h3 : Nat.kBonacci 4 3 = 1 := Nat.kBonacci_sub_one (by omega : 1 ≤ 4)
  have h4 : Nat.kBonacci 4 4 = 1 := by
    simpa [Nat.kBonacci_eq_zero_of_lt, h3] using kBonacci_four_add_four 0
  have h5 : Nat.kBonacci 4 5 = 2 := by
    simpa [Nat.kBonacci_eq_zero_of_lt, h3, h4] using kBonacci_four_add_four 1
  have h6 : Nat.kBonacci 4 6 = 4 := by
    simpa [Nat.kBonacci_eq_zero_of_lt, h3, h4, h5] using kBonacci_four_add_four 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [narayanaCows_add (by omega : 2 ≤ 2) (by omega : 2 ≤ 3)]; simp
  · rw [narayanaCows_two_mul (by omega : 2 ≤ 3)]; simp
  · rw [padovan_add 3 4]; simp
  · rw [padovan_two_mul 4]; simp
  · rw [tribonacci_add (by omega : 1 ≤ 2) (by omega : 1 ≤ 3)]; simp
  · rw [tribonacci_two_mul_add_one_int 2]; simp
  · rw [tetranacci_add (by omega : 1 ≤ 2) (by omega : 1 ≤ 3)]
    simp [Nat.kBonacci_eq_zero_of_lt, h3, h4, h5]
  · rw [tetranacci_two_mul 3]
    simp [Nat.kBonacci_eq_zero_of_lt, h3, h4, h5]
  · rw [tetranacci_two_mul_add_one 3]
    simp [h3, h4, h5, h6]

end ConcreteChecks

end Papers.arxiv_2212_06734
