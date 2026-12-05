module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić and Luka Podrug, "Identities for full-history Horadam sequences", arXiv:2212.06734
(2022-12-13 preprint), https://arxiv.org/abs/2212.06734. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_06734.MasterIdentity
public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas

/-!
# Second-Order and Horadam Applications of the Master Identity

Formalization of Section 4 (`lines 462–529`) of Tomislav Došlić and Luka Podrug, *Identities for
full-history Horadam sequences* (`main.tex`), deriving addition and
duplication identities for Fibonacci, Pell, Jacobsthal, and general `(a, b)`-Horadam sequences from
`Papers.arxiv_2212_06734.master_identity_of_bounded_recurrence` (for nonnegative parameters over
`ℕ`) and from `LinearRecurrence.lucasU_add_one` (for arbitrary integer parameters over `ℤ`),
together with the nearest-integer and rounding characterizations of `Nat.jacobsthal` relative to
`2 ^ n / 3`.

## Main declarations

- **General combinatorial Horadam core (`ℕ`)**:
  - `Papers.arxiv_2212_06734.horadam_nat_add`,
    `Papers.arxiv_2212_06734.horadam_nat_two_mul_add_one`,
    `Papers.arxiv_2212_06734.horadam_nat_two_mul`: addition and duplication identities for
    `LinearRecurrence.horadam (0 : ℕ) 1 a b`, proved directly from
    `Papers.arxiv_2212_06734.master_identity_of_bounded_recurrence`.
- **Fibonacci numbers (`Corollary \ref{fibonacci}`)**:
  - `Papers.arxiv_2212_06734.fib_eq_horadam`, `Papers.arxiv_2212_06734.fib_add_eq`,
    `Papers.arxiv_2212_06734.fib_two_mul_add_one`, `Papers.arxiv_2212_06734.fib_two_mul`.
- **Pell numbers (`Corollary \ref{pell}`, on canonical `Nat.pell`)**:
  - `Papers.arxiv_2212_06734.pell_eq_horadam`, `Papers.arxiv_2212_06734.pell_add_eq`,
    `Papers.arxiv_2212_06734.pell_two_mul_add_one`, `Papers.arxiv_2212_06734.pell_two_mul`.
- **General integer Horadam sequences (`(a, 1)` and `(a, b)` remarks)**:
  - `Papers.arxiv_2212_06734.horadam_int_add`,
    `Papers.arxiv_2212_06734.horadam_int_two_mul_add_one`,
    `Papers.arxiv_2212_06734.horadam_int_two_mul`,
    `Papers.arxiv_2212_06734.horadam_int_one_add`,
    `Papers.arxiv_2212_06734.horadam_int_one_two_mul_add_one`,
    `Papers.arxiv_2212_06734.horadam_int_one_two_mul`,
    `Papers.arxiv_2212_06734.horadam_two_seq_add`,
    `Papers.arxiv_2212_06734.horadam_two_seq_two_mul_add_one`,
    `Papers.arxiv_2212_06734.horadam_two_seq_two_mul`,
    `Papers.arxiv_2212_06734.horadam_one_seq_add`,
    `Papers.arxiv_2212_06734.horadam_one_seq_two_mul_add_one`,
    `Papers.arxiv_2212_06734.horadam_one_seq_two_mul`.
- **Jacobsthal numbers (`Corollary \ref{Jacob}`, on canonical `Nat.jacobsthal`)**:
  - `Papers.arxiv_2212_06734.jacobsthal_eq_horadam`,
    `Papers.arxiv_2212_06734.three_mul_jacobsthal_eq`,
    `Papers.arxiv_2212_06734.jacobsthal_sub_two_pow_div_three_abs`,
    `Papers.arxiv_2212_06734.jacobsthal_sub_two_pow_div_three_lt_half`,
    `Papers.arxiv_2212_06734.jacobsthal_nearest_int`,
    `Papers.arxiv_2212_06734.round_two_pow_div_three`,
    `Papers.arxiv_2212_06734.jacobsthal_add_eq`,
    `Papers.arxiv_2212_06734.jacobsthal_two_mul_add_one`,
    `Papers.arxiv_2212_06734.jacobsthal_two_mul`.
- **Concrete non-vacuous checks**:
  - `Papers.arxiv_2212_06734.pell_identities_check`,
    `Papers.arxiv_2212_06734.jacobsthal_identities_and_nearest_int_check`,
    `Papers.arxiv_2212_06734.horadam_int_negative_param_check`.

## Source correspondence

Corresponds to `main.tex` (`lines 462–529`):
- `Corollary \ref{fibonacci}` (`lines 463–484`): `fib_eq_horadam`, `fib_add_eq`,
  `fib_two_mul_add_one`, `fib_two_mul`.
- `Corollary \ref{pell}` (`lines 486–500`): `pell_eq_horadam`, `pell_add_eq`,
  `pell_two_mul_add_one`, `pell_two_mul` (on canonical `Nat.pell`).
- `(a, 1)`-Horadam remark (`lines 501–505`): `horadam_int_one_add`,
  `horadam_int_one_two_mul_add_one`, `horadam_int_one_two_mul`, `horadam_one_seq_add`,
  `horadam_one_seq_two_mul_add_one`, `horadam_one_seq_two_mul`.
- Jacobsthal nearest-integer remark and `Corollary \ref{Jacob}` (`lines 506–524`):
  `jacobsthal_eq_horadam`, `three_mul_jacobsthal_eq`, `jacobsthal_sub_two_pow_div_three_abs`,
  `jacobsthal_sub_two_pow_div_three_lt_half`, `jacobsthal_nearest_int`, `round_two_pow_div_three`,
  `jacobsthal_add_eq`, `jacobsthal_two_mul_add_one`, `jacobsthal_two_mul` (on canonical
  `Nat.jacobsthal`).
- General `(a, b)`-Horadam remark (`lines 526–528`): `horadam_int_add`,
  `horadam_int_two_mul_add_one`, `horadam_int_two_mul`, `horadam_two_seq_add`,
  `horadam_two_seq_two_mul_add_one`, `horadam_two_seq_two_mul`.

## Formalization Notes

Statement and indexing discrepancies noted in `main.tex`:
- Lines 468 and 514: write `a_{n-1} = a_{n-2} = 1` and `a_{n-1} = 1, a_{n-2} = 2` (reversed
  weight indices), whereas line 493 writes `a_1 = 2, a_2 = 1`; all three correspond to tile-length
  weights `a_1, a_2` (`M = 2`).
- Line 474: omits the weight factor `a_i` inside the straddling sum (`a_2 = 1` here, so values
  coincide).
- Lines 464, 480, 496, 511, 521, 527: state `W_{n+k} = W_{n+1} W_k + b W_n W_{k-1}` without the
  index guard `1 ≤ k` (required on `ℕ` since truncated `0 - 1 = 0` yields `W_n = 0` at `k = 0` for
  `n ≥ 1`), and omit `1 ≤ n` on `W_{2n} = (W_{n+1} + b W_{n-1}) W_n` (which still holds at `n = 0`
  because `W_0 = 0`).
- Line 502: says `\ref{generalizedformula}` "does not depend on the number `a_1`"; the algebraic
  template `S_{n+k} = S_{n+1} S_k + S_n S_{k-1}` omits an explicit `a_1` factor, though the sequence
  values `S_n` depend on `a_1`.
- Line 519 (proof of `Corollary \ref{Jacob}`): prints `J_{n+k+1} = J_{n+1} J_{k+1} + J_n J_k`,
  omitting the factor `2` in front of `J_n J_k` present in lines 517 and 521.
- Line 526: generalizes to arbitrary integers `a, b : ℤ`, whereas the combinatorial tiling proof
  (`master_identity_of_bounded_recurrence`) requires nonnegative integer counts `a, b : ℕ`; for
  `a, b : ℤ`, the identity follows algebraically from `LinearRecurrence.lucasU_add_one`.
-/

public section

namespace Papers.arxiv_2212_06734

/-! ### Combinatorial `(0, 1; a, b)`-Horadam Core over `ℕ` -/

section HoradamNat

private def shiftedHoradamSeq (a b : ℕ) : ℤ → ℕ
  | Int.ofNat m => LinearRecurrence.horadam (0 : ℕ) 1 a b (m + 1)
  | Int.negSucc _ => 0

private lemma shiftedHoradamSeq_zero (a b : ℕ) : shiftedHoradamSeq a b 0 = 1 := by
  change LinearRecurrence.horadam (0 : ℕ) 1 a b 1 = 1
  exact LinearRecurrence.horadam_one 0 1 a b

private lemma shiftedHoradamSeq_of_neg (a b : ℕ) {m : ℤ} (hm : m < 0) :
    shiftedHoradamSeq a b m = 0 := by
  cases m with
  | ofNat n => exact False.elim ((Int.natCast_nonneg n).not_gt hm)
  | negSucc _ => rfl

private lemma shiftedHoradamSeq_ofNat (a b n : ℕ) :
    shiftedHoradamSeq a b n = LinearRecurrence.horadam (0 : ℕ) 1 a b (n + 1) :=
  rfl

private lemma shiftedHoradamSeq_sub_one (a b n : ℕ) :
    shiftedHoradamSeq a b ((n : ℤ) - 1) = LinearRecurrence.horadam (0 : ℕ) 1 a b n := by
  cases n with
  | zero =>
    change shiftedHoradamSeq a b (-1) = LinearRecurrence.horadam (0 : ℕ) 1 a b 0
    rw [shiftedHoradamSeq_of_neg a b (by omega), LinearRecurrence.horadam_zero]
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, shiftedHoradamSeq_ofNat]

/-- **Combinatorial Horadam addition law on `ℕ`**: derived directly from
`master_identity_of_bounded_recurrence` with tile-length color weights `w 1 = a`, `w 2 = b`, and
`w i = 0` for `i ≥ 3` (supporting both `0 < b` and `b = 0`). -/
theorem horadam_nat_add (a b n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.horadam (0 : ℕ) 1 a b (n + k) =
      LinearRecurrence.horadam 0 1 a b (n + 1) * LinearRecurrence.horadam 0 1 a b k +
        b * LinearRecurrence.horadam 0 1 a b n * LinearRecurrence.horadam 0 1 a b (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  let w : ℕ → ℕ := fun i ↦ if i = 1 then a else if i = 2 then b else 0
  have hw1 : w 1 = a := by simp [w]
  have hw2 : w 2 = b := by simp [w]
  have ha : ∀ i > 2, w i = 0 := fun i hi ↦ by
    dsimp [w]
    split_ifs <;> omega
  have hrec : ∀ z : ℤ, 1 ≤ z →
      shiftedHoradamSeq a b z =
        ∑ i ∈ Finset.Icc 1 2, w i * shiftedHoradamSeq a b (z - i) := by
    intro z hz
    lift z to ℕ using (by omega) with r
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : r ≠ 0)
    have hIcc12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [hIcc12, Finset.sum_pair (by decide), hw1, hw2]
    rw [show ((r' + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = (r' : ℤ) by omega,
      show ((r' + 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = (r' : ℤ) - 1 by omega]
    rw [shiftedHoradamSeq_ofNat, shiftedHoradamSeq_ofNat, shiftedHoradamSeq_sub_one,
      LinearRecurrence.horadam_add_two]
  have hmaster := master_identity_of_bounded_recurrence w ha
    (shiftedHoradamSeq_zero a b) (fun z hz ↦ shiftedHoradamSeq_of_neg a b hz) hrec n m
  have hlhs : shiftedHoradamSeq a b ((n : ℤ) + (m : ℤ)) =
      LinearRecurrence.horadam (0 : ℕ) 1 a b (n + (m + 1)) := by
    rw [show (n : ℤ) + (m : ℤ) = ((n + m : ℕ) : ℤ) by omega, shiftedHoradamSeq_ofNat,
      add_assoc]
  have hstraddle :
      (∑ i ∈ (Finset.Icc 2 2).filter (fun i ↦ 0 < w i),
        w i * ∑ j ∈ Finset.Icc 1 (i - 1),
          shiftedHoradamSeq a b ((n : ℤ) - j) * shiftedHoradamSeq a b ((m : ℤ) - i + j)) =
        b * LinearRecurrence.horadam (0 : ℕ) 1 a b n *
          LinearRecurrence.horadam (0 : ℕ) 1 a b m := by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hfilt : (Finset.Icc 2 2).filter (fun i ↦ 0 < w i) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and, w]
        intro hi
        split_ifs <;> omega
      rw [hfilt, Finset.sum_empty, zero_mul, zero_mul]
    · have hfilt : (Finset.Icc 2 2).filter (fun i ↦ 0 < w i) = {2} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, w]
        constructor
        · rintro ⟨⟨hi2, hle2⟩, _⟩
          omega
        · rintro rfl
          exact ⟨⟨le_rfl, le_rfl⟩, by simpa using hb⟩
      have hIcc11 : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
      rw [hfilt, Finset.sum_singleton, hIcc11, Finset.sum_singleton, hw2, Nat.cast_one]
      rw [show (m : ℤ) - ((2 : ℕ) : ℤ) + 1 = (m : ℤ) - 1 by omega,
        shiftedHoradamSeq_sub_one, shiftedHoradamSeq_sub_one, mul_assoc]
  rw [hlhs, shiftedHoradamSeq_ofNat, shiftedHoradamSeq_ofNat, hstraddle] at hmaster
  simpa only [Nat.add_sub_cancel] using hmaster

/-- **Combinatorial Horadam odd-index duplication law on `ℕ`**:
`W_{2n+1} = W_{n+1}^2 + b W_n^2`. -/
theorem horadam_nat_two_mul_add_one (a b n : ℕ) :
    LinearRecurrence.horadam (0 : ℕ) 1 a b (2 * n + 1) =
      LinearRecurrence.horadam 0 1 a b (n + 1) ^ 2 +
        b * LinearRecurrence.horadam 0 1 a b n ^ 2 := by
  have h := horadam_nat_add a b n (k := n + 1) (by omega)
  rw [show n + (n + 1) = 2 * n + 1 by omega, Nat.add_sub_cancel] at h
  rw [h]
  ring

/-- **Combinatorial Horadam even-index duplication law on `ℕ`**:
`W_{2n} = (W_{n+1} + b W_{n-1}) W_n`. -/
theorem horadam_nat_two_mul (a b n : ℕ) :
    LinearRecurrence.horadam (0 : ℕ) 1 a b (2 * n) =
      (LinearRecurrence.horadam 0 1 a b (n + 1) + b * LinearRecurrence.horadam 0 1 a b (n - 1)) *
        LinearRecurrence.horadam 0 1 a b n := by
  cases n with
  | zero => simp
  | succ m =>
    have h := horadam_nat_add a b (m + 1) (k := m + 1) (by omega)
    rw [show (m + 1) + (m + 1) = 2 * (m + 1) by omega, Nat.add_sub_cancel] at h
    rw [h, Nat.add_sub_cancel]
    ring

end HoradamNat

/-! ### Fibonacci Numbers (`Corollary \ref{fibonacci}`) -/

section Fibonacci

/-- Identification of `Nat.fib` with `LinearRecurrence.horadam (0 : ℕ) 1 1 1`. -/
theorem fib_eq_horadam (n : ℕ) : Nat.fib n = LinearRecurrence.horadam (0 : ℕ) 1 1 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [Nat.fib_add_two, LinearRecurrence.horadam_add_two, ih0, ih1, one_mul, one_mul, add_comm]

/-- **Fibonacci addition identity**: for `1 ≤ k`, `F_{n+k} = F_{n+1} F_k + F_n F_{k-1}`. -/
theorem fib_add_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.fib (n + k) = Nat.fib (n + 1) * Nat.fib k + Nat.fib n * Nat.fib (k - 1) := by
  simpa only [fib_eq_horadam, one_mul] using horadam_nat_add 1 1 n hk

/-- **Fibonacci odd-index duplication identity**: `F_{2n+1} = F_{n+1}^2 + F_n^2`. -/
theorem fib_two_mul_add_one (n : ℕ) :
    Nat.fib (2 * n + 1) = Nat.fib (n + 1) ^ 2 + Nat.fib n ^ 2 := by
  simpa only [fib_eq_horadam, one_mul] using horadam_nat_two_mul_add_one 1 1 n

/-- **Fibonacci even-index duplication identity**: `F_{2n} = (F_{n+1} + F_{n-1}) F_n`. -/
theorem fib_two_mul (n : ℕ) :
    Nat.fib (2 * n) = (Nat.fib (n + 1) + Nat.fib (n - 1)) * Nat.fib n := by
  simpa only [fib_eq_horadam, one_mul] using horadam_nat_two_mul 1 1 n

end Fibonacci

/-! ### Pell Numbers (`Corollary \ref{pell}`) -/

section Pell

/-- Identification of canonical `Nat.pell` with `LinearRecurrence.horadam (0 : ℕ) 1 2 1`. -/
theorem pell_eq_horadam (n : ℕ) :
    Nat.pell n = LinearRecurrence.horadam (0 : ℕ) 1 2 1 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [Nat.pell_add_two, LinearRecurrence.horadam_add_two, ih0, ih1, one_mul]

/-- **Pell addition identity**: for `1 ≤ k`, `P_{n+k} = P_{n+1} P_k + P_n P_{k-1}`. -/
theorem pell_add_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.pell (n + k) = Nat.pell (n + 1) * Nat.pell k + Nat.pell n * Nat.pell (k - 1) := by
  simpa only [pell_eq_horadam, one_mul] using horadam_nat_add 2 1 n hk

/-- **Pell odd-index duplication identity**: `P_{2n+1} = P_{n+1}^2 + P_n^2`. -/
theorem pell_two_mul_add_one (n : ℕ) :
    Nat.pell (2 * n + 1) = Nat.pell (n + 1) ^ 2 + Nat.pell n ^ 2 := by
  simpa only [pell_eq_horadam, one_mul] using horadam_nat_two_mul_add_one 2 1 n

/-- **Pell even-index duplication identity**: `P_{2n} = (P_{n+1} + P_{n-1}) P_n`. -/
theorem pell_two_mul (n : ℕ) :
    Nat.pell (2 * n) = (Nat.pell (n + 1) + Nat.pell (n - 1)) * Nat.pell n := by
  simpa only [pell_eq_horadam, one_mul] using horadam_nat_two_mul 2 1 n

end Pell

/-! ### General Integer `(a, 1)`- and `(a, b)`-Horadam Sequences -/

section HoradamInt

/-- **General `(a, b)`-Horadam addition law over `ℤ`**: derived via
`LinearRecurrence.horadam_zero_one_eq_lucasU` and `LinearRecurrence.lucasU_add_one`. -/
theorem horadam_int_add (a b : ℤ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.horadam (0 : ℤ) 1 a b (n + k) =
      LinearRecurrence.horadam 0 1 a b (n + 1) * LinearRecurrence.horadam 0 1 a b k +
        b * LinearRecurrence.horadam 0 1 a b n * LinearRecurrence.horadam 0 1 a b (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  simp only [LinearRecurrence.horadam_zero_one_eq_lucasU, Nat.add_sub_cancel]
  rw [show n + (m + 1) = n + m + 1 by omega, LinearRecurrence.lucasU_add_one]
  ring

/-- **General `(a, b)`-Horadam odd-index duplication law over `ℤ`**:
`W_{2n+1} = W_{n+1}^2 + b W_n^2`. -/
theorem horadam_int_two_mul_add_one (a b : ℤ) (n : ℕ) :
    LinearRecurrence.horadam (0 : ℤ) 1 a b (2 * n + 1) =
      LinearRecurrence.horadam 0 1 a b (n + 1) ^ 2 +
        b * LinearRecurrence.horadam 0 1 a b n ^ 2 := by
  have h := horadam_int_add a b n (k := n + 1) (by omega)
  rw [show n + (n + 1) = 2 * n + 1 by omega, Nat.add_sub_cancel] at h
  rw [h]
  ring

/-- **General `(a, b)`-Horadam even-index duplication law over `ℤ`**:
`W_{2n} = (W_{n+1} + b W_{n-1}) W_n`. -/
theorem horadam_int_two_mul (a b : ℤ) (n : ℕ) :
    LinearRecurrence.horadam (0 : ℤ) 1 a b (2 * n) =
      (LinearRecurrence.horadam 0 1 a b (n + 1) + b * LinearRecurrence.horadam 0 1 a b (n - 1)) *
        LinearRecurrence.horadam 0 1 a b n := by
  cases n with
  | zero => simp
  | succ m =>
    have h := horadam_int_add a b (m + 1) (k := m + 1) (by omega)
    rw [show (m + 1) + (m + 1) = 2 * (m + 1) by omega, Nat.add_sub_cancel] at h
    rw [h, Nat.add_sub_cancel]
    ring

/-- **Generalized `(a, 1)`-Horadam addition identity over `ℤ`**: for `1 ≤ k`,
`S_{n+k} = S_{n+1} S_k + S_n S_{k-1}`. -/
theorem horadam_int_one_add (a : ℤ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    LinearRecurrence.horadam (0 : ℤ) 1 a 1 (n + k) =
      LinearRecurrence.horadam 0 1 a 1 (n + 1) * LinearRecurrence.horadam 0 1 a 1 k +
        LinearRecurrence.horadam 0 1 a 1 n * LinearRecurrence.horadam 0 1 a 1 (k - 1) := by
  simpa only [one_mul] using horadam_int_add a 1 n hk

/-- **Generalized `(a, 1)`-Horadam odd-index duplication identity over `ℤ`**:
`S_{2n+1} = S_{n+1}^2 + S_n^2`. -/
theorem horadam_int_one_two_mul_add_one (a : ℤ) (n : ℕ) :
    LinearRecurrence.horadam (0 : ℤ) 1 a 1 (2 * n + 1) =
      LinearRecurrence.horadam 0 1 a 1 (n + 1) ^ 2 + LinearRecurrence.horadam 0 1 a 1 n ^ 2 := by
  simpa only [one_mul] using horadam_int_two_mul_add_one a 1 n

/-- **Generalized `(a, 1)`-Horadam even-index duplication identity over `ℤ`**:
`S_{2n} = (S_{n+1} + S_{n-1}) S_n`. -/
theorem horadam_int_one_two_mul (a : ℤ) (n : ℕ) :
    LinearRecurrence.horadam (0 : ℤ) 1 a 1 (2 * n) =
      (LinearRecurrence.horadam 0 1 a 1 (n + 1) + LinearRecurrence.horadam 0 1 a 1 (n - 1)) *
        LinearRecurrence.horadam 0 1 a 1 n := by
  simpa only [one_mul] using horadam_int_two_mul a 1 n

/-- **Arbitrary `(a, b)`-Horadam sequence addition law over `ℤ`**: any sequence `S : ℕ → ℤ`
with `S 0 = 0`, `S 1 = 1`, and `S (m + 2) = a * S (m + 1) + b * S m` satisfies
`S_{n+k} = S_{n+1} S_k + b S_n S_{k-1}` for `1 ≤ k`. -/
theorem horadam_two_seq_add (a b : ℤ) {S : ℕ → ℤ} (h0 : S 0 = 0) (h1 : S 1 = 1)
    (hrec : ∀ m : ℕ, S (m + 2) = a * S (m + 1) + b * S m) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    S (n + k) = S (n + 1) * S k + b * S n * S (k - 1) := by
  have hsol : (LinearRecurrence.orderTwo a (-b)).IsSolution S := by
    rw [LinearRecurrence.isSolution_orderTwo_iff]
    intro m
    simpa only [neg_mul, sub_neg_eq_add] using hrec m
  have heq : ∀ m : ℕ, S m = LinearRecurrence.horadam (0 : ℤ) 1 a b m := by
    intro m
    have h := LinearRecurrence.horadam_eq_of_isSolution hsol m
    rw [h0, h1] at h
    exact h.symm
  simpa only [heq] using horadam_int_add a b n hk

/-- **Arbitrary `(a, 1)`-Horadam sequence addition law over `ℤ`**: any sequence `S : ℕ → ℤ`
with `S 0 = 0`, `S 1 = 1`, and `S (m + 2) = a * S (m + 1) + S m` satisfies
`S_{n+k} = S_{n+1} S_k + S_n S_{k-1}` for `1 ≤ k`. -/
theorem horadam_one_seq_add (a : ℤ) {S : ℕ → ℤ} (h0 : S 0 = 0) (h1 : S 1 = 1)
    (hrec : ∀ m : ℕ, S (m + 2) = a * S (m + 1) + S m) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    S (n + k) = S (n + 1) * S k + S n * S (k - 1) := by
  simpa only [one_mul] using
    horadam_two_seq_add a 1 h0 h1 (fun m ↦ by simpa only [one_mul] using hrec m) n hk

/-- **Arbitrary `(a, b)`-Horadam sequence odd-index duplication law over `ℤ`**: any sequence
`S : ℕ → ℤ` with `S 0 = 0`, `S 1 = 1`, and `S (m + 2) = a * S (m + 1) + b * S m` satisfies
`S_{2n+1} = S_{n+1}^2 + b S_n^2`. -/
theorem horadam_two_seq_two_mul_add_one (a b : ℤ) {S : ℕ → ℤ} (h0 : S 0 = 0) (h1 : S 1 = 1)
    (hrec : ∀ m : ℕ, S (m + 2) = a * S (m + 1) + b * S m) (n : ℕ) :
    S (2 * n + 1) = S (n + 1) ^ 2 + b * S n ^ 2 := by
  have h := horadam_two_seq_add a b h0 h1 hrec n (k := n + 1) (by omega)
  rw [show n + (n + 1) = 2 * n + 1 by omega, Nat.add_sub_cancel] at h
  rw [h]
  ring

/-- **Arbitrary `(a, b)`-Horadam sequence even-index duplication law over `ℤ`**: any sequence
`S : ℕ → ℤ` with `S 0 = 0`, `S 1 = 1`, and `S (m + 2) = a * S (m + 1) + b * S m` satisfies
`S_{2n} = (S_{n+1} + b S_{n-1}) S_n`. -/
theorem horadam_two_seq_two_mul (a b : ℤ) {S : ℕ → ℤ} (h0 : S 0 = 0) (h1 : S 1 = 1)
    (hrec : ∀ m : ℕ, S (m + 2) = a * S (m + 1) + b * S m) (n : ℕ) :
    S (2 * n) = (S (n + 1) + b * S (n - 1)) * S n := by
  cases n with
  | zero => simp [h0]
  | succ m =>
    have h := horadam_two_seq_add a b h0 h1 hrec (m + 1) (k := m + 1) (by omega)
    rw [show (m + 1) + (m + 1) = 2 * (m + 1) by omega, Nat.add_sub_cancel] at h
    rw [h, Nat.add_sub_cancel]
    ring

/-- **Arbitrary `(a, 1)`-Horadam sequence odd-index duplication law over `ℤ`**: any sequence
`S : ℕ → ℤ` with `S 0 = 0`, `S 1 = 1`, and `S (m + 2) = a * S (m + 1) + S m` satisfies
`S_{2n+1} = S_{n+1}^2 + S_n^2`. -/
theorem horadam_one_seq_two_mul_add_one (a : ℤ) {S : ℕ → ℤ} (h0 : S 0 = 0) (h1 : S 1 = 1)
    (hrec : ∀ m : ℕ, S (m + 2) = a * S (m + 1) + S m) (n : ℕ) :
    S (2 * n + 1) = S (n + 1) ^ 2 + S n ^ 2 := by
  simpa only [one_mul] using
    horadam_two_seq_two_mul_add_one a 1 h0 h1 (fun m ↦ by simpa only [one_mul] using hrec m) n

/-- **Arbitrary `(a, 1)`-Horadam sequence even-index duplication law over `ℤ`**: any sequence
`S : ℕ → ℤ` with `S 0 = 0`, `S 1 = 1`, and `S (m + 2) = a * S (m + 1) + S m` satisfies
`S_{2n} = (S_{n+1} + S_{n-1}) S_n`. -/
theorem horadam_one_seq_two_mul (a : ℤ) {S : ℕ → ℤ} (h0 : S 0 = 0) (h1 : S 1 = 1)
    (hrec : ∀ m : ℕ, S (m + 2) = a * S (m + 1) + S m) (n : ℕ) :
    S (2 * n) = (S (n + 1) + S (n - 1)) * S n := by
  simpa only [one_mul] using
    horadam_two_seq_two_mul a 1 h0 h1 (fun m ↦ by simpa only [one_mul] using hrec m) n

end HoradamInt

/-! ### Jacobsthal Numbers (`Corollary \ref{Jacob}`) and Nearest-Integer Property -/

section Jacobsthal

/-- Identification of canonical `Nat.jacobsthal` with `LinearRecurrence.horadam (0 : ℕ) 1 1 2`. -/
theorem jacobsthal_eq_horadam (n : ℕ) :
    Nat.jacobsthal n = LinearRecurrence.horadam (0 : ℕ) 1 1 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [Nat.jacobsthal_add_two, LinearRecurrence.horadam_add_two, ih0, ih1, one_mul]

/-- Closed-form Binet identity `3 * J_n = 2 ^ n - (-1) ^ n` over `ℤ`. -/
theorem three_mul_jacobsthal_eq (n : ℕ) :
    3 * (Nat.jacobsthal n : ℤ) = (2 : ℤ) ^ n - (-1 : ℤ) ^ n :=
  Nat.three_mul_cast_jacobsthal_eq ℤ n

/-- Exact approximation error `|(J_n : ℝ) - 2 ^ n / 3| = 1 / 3` for all `n : ℕ`. -/
theorem jacobsthal_sub_two_pow_div_three_abs (n : ℕ) :
    |(Nat.jacobsthal n : ℝ) - (2 : ℝ) ^ n / 3| = 1 / 3 := by
  have hz : (3 : ℝ) * (Nat.jacobsthal n : ℝ) = (2 : ℝ) ^ n - (-1 : ℝ) ^ n := by
    exact_mod_cast three_mul_jacobsthal_eq n
  have hdiff : (Nat.jacobsthal n : ℝ) - (2 : ℝ) ^ n / 3 = -((-1 : ℝ) ^ n) / 3 := by linarith
  rw [hdiff, abs_div, abs_neg, abs_pow]
  norm_num

/-- Strict half-unit approximation bound `|(J_n : ℝ) - 2 ^ n / 3| < 1 / 2` for all `n : ℕ`. -/
theorem jacobsthal_sub_two_pow_div_three_lt_half (n : ℕ) :
    |(Nat.jacobsthal n : ℝ) - (2 : ℝ) ^ n / 3| < 1 / 2 := by
  rw [jacobsthal_sub_two_pow_div_three_abs]
  norm_num

/-- **Nearest-integer characterization of Jacobsthal numbers**: for every `n : ℕ`,
`Nat.jacobsthal n` is the unique integer strictly closest to `2 ^ n / 3`. -/
theorem jacobsthal_nearest_int (n : ℕ) (k : ℤ) (hk : k ≠ Nat.jacobsthal n) :
    |(Nat.jacobsthal n : ℝ) - (2 : ℝ) ^ n / 3| < |(k : ℝ) - (2 : ℝ) ^ n / 3| := by
  have hsub : k - (Nat.jacobsthal n : ℤ) ≠ 0 := sub_ne_zero.mpr hk
  have h1Z : (1 : ℤ) ≤ |k - (Nat.jacobsthal n : ℤ)| := Int.one_le_abs hsub
  have h1R : (1 : ℝ) ≤ |(k : ℝ) - (Nat.jacobsthal n : ℝ)| := by exact_mod_cast h1Z
  have htri :
      |(k : ℝ) - (Nat.jacobsthal n : ℝ)| ≤
        |(k : ℝ) - (2 : ℝ) ^ n / 3| + |(2 : ℝ) ^ n / 3 - (Nat.jacobsthal n : ℝ)| := by
    have h := abs_add_le ((k : ℝ) - (2 : ℝ) ^ n / 3) ((2 : ℝ) ^ n / 3 - (Nat.jacobsthal n : ℝ))
    simpa [sub_add_sub_cancel] using h
  have hjabs := jacobsthal_sub_two_pow_div_three_abs n
  rw [abs_sub_comm ((2 : ℝ) ^ n / 3) (Nat.jacobsthal n : ℝ), hjabs] at htri
  rw [hjabs]
  linarith

/-- **Rounding characterization of Jacobsthal numbers**: `round (2 ^ n / 3) = J_n` for every
`n : ℕ`. -/
theorem round_two_pow_div_three (n : ℕ) :
    round ((2 : ℝ) ^ n / 3) = (Nat.jacobsthal n : ℤ) := by
  rw [round_eq, Int.floor_eq_iff]
  have hlt := abs_lt.mp (jacobsthal_sub_two_pow_div_three_lt_half n)
  push_cast
  constructor <;> linarith

/-- **Jacobsthal addition identity**: for `1 ≤ k`, `J_{n+k} = J_{n+1} J_k + 2 J_n J_{k-1}`. -/
theorem jacobsthal_add_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Nat.jacobsthal (n + k) =
      Nat.jacobsthal (n + 1) * Nat.jacobsthal k +
        2 * Nat.jacobsthal n * Nat.jacobsthal (k - 1) := by
  simpa only [jacobsthal_eq_horadam] using horadam_nat_add 1 2 n hk

/-- **Jacobsthal odd-index duplication identity**: `J_{2n+1} = J_{n+1}^2 + 2 J_n^2`. -/
theorem jacobsthal_two_mul_add_one (n : ℕ) :
    Nat.jacobsthal (2 * n + 1) = Nat.jacobsthal (n + 1) ^ 2 + 2 * Nat.jacobsthal n ^ 2 := by
  simpa only [jacobsthal_eq_horadam] using horadam_nat_two_mul_add_one 1 2 n

/-- **Jacobsthal even-index duplication identity**: `J_{2n} = (J_{n+1} + 2 J_{n-1}) J_n`. -/
theorem jacobsthal_two_mul (n : ℕ) :
    Nat.jacobsthal (2 * n) =
      (Nat.jacobsthal (n + 1) + 2 * Nat.jacobsthal (n - 1)) * Nat.jacobsthal n := by
  simpa only [jacobsthal_eq_horadam] using horadam_nat_two_mul 1 2 n

end Jacobsthal

/-! ### Non-Vacuity Concrete Witnesses on Nontrivial Indices -/

section ConcreteChecks

/-- Positive concrete check of Pell identities at `(n, k) = (2, 4)` and `n = 2`:
`P_6 = 70 = P_3 P_4 + P_2 P_3`, `P_5 = 29 = P_3^2 + P_2^2`, and `P_4 = 12 = (P_3 + P_1) P_2`. -/
theorem pell_identities_check :
    Nat.pell 2 = 2 ∧
      Nat.pell 3 = 5 ∧
      Nat.pell 4 = 12 ∧
      Nat.pell 5 = 29 ∧
      Nat.pell (2 + 4) = 70 ∧
      Nat.pell (2 + 1) * Nat.pell 4 + Nat.pell 2 * Nat.pell (4 - 1) = 70 ∧
      Nat.pell (2 + 1) ^ 2 + Nat.pell 2 ^ 2 = 29 ∧
      (Nat.pell (2 + 1) + Nat.pell (2 - 1)) * Nat.pell 2 = 12 := by
  have h2 : Nat.pell 2 = 2 := by decide
  have h3 : Nat.pell 3 = 5 := by decide
  have h4 : Nat.pell 4 = 12 := by decide
  have h5 : Nat.pell 5 = 29 := by decide
  have h6 : Nat.pell (2 + 4) = 70 := by decide
  refine ⟨h2, h3, h4, h5, h6, ?_, ?_, ?_⟩
  · rw [← pell_add_eq 2 (k := 4) (by omega), h6]
  · rw [← pell_two_mul_add_one 2, h5]
  · rw [← pell_two_mul 2, h4]

/-- Positive concrete check of Jacobsthal identities and nearest-integer approximation at
`(n, k) = (3, 2)` and `n = 3`: `J_5 = 11`, `J_6 = 21`, `J_7 = 43`,
`|(J_3 : ℝ) - 2^3 / 3| = 1 / 3 < 1 / 2`, and `|(J_3 : ℝ) - 2^3 / 3| < |(2 : ℝ) - 2^3 / 3|`. -/
theorem jacobsthal_identities_and_nearest_int_check :
    Nat.jacobsthal 2 = 1 ∧
      Nat.jacobsthal 3 = 3 ∧
      Nat.jacobsthal 4 = 5 ∧
      Nat.jacobsthal (3 + 2) = 11 ∧
      Nat.jacobsthal (3 + 1) * Nat.jacobsthal 2 +
        2 * Nat.jacobsthal 3 * Nat.jacobsthal (2 - 1) = 11 ∧
      Nat.jacobsthal (2 * 3) = 21 ∧
      (Nat.jacobsthal (3 + 1) + 2 * Nat.jacobsthal (3 - 1)) * Nat.jacobsthal 3 = 21 ∧
      Nat.jacobsthal (2 * 3 + 1) = 43 ∧
      Nat.jacobsthal (3 + 1) ^ 2 + 2 * Nat.jacobsthal 3 ^ 2 = 43 ∧
      |(Nat.jacobsthal 3 : ℝ) - (2 : ℝ) ^ 3 / 3| = 1 / 3 ∧
      |(Nat.jacobsthal 3 : ℝ) - (2 : ℝ) ^ 3 / 3| < 1 / 2 ∧
      |(Nat.jacobsthal 3 : ℝ) - (2 : ℝ) ^ 3 / 3| < |(2 : ℝ) - (2 : ℝ) ^ 3 / 3| := by
  have h2 : Nat.jacobsthal 2 = 1 := by decide
  have h3 : Nat.jacobsthal 3 = 3 := by decide
  have h4 : Nat.jacobsthal 4 = 5 := by decide
  have h5 : Nat.jacobsthal (3 + 2) = 11 := by decide
  have h6 : Nat.jacobsthal (2 * 3) = 21 := by decide
  have h7 : Nat.jacobsthal (2 * 3 + 1) = 43 := by decide
  refine ⟨h2, h3, h4, h5, ?_, h6, ?_, h7, ?_,
    jacobsthal_sub_two_pow_div_three_abs 3,
    jacobsthal_sub_two_pow_div_three_lt_half 3, ?_⟩
  · rw [← jacobsthal_add_eq 3 (k := 2) (by omega), h5]
  · rw [← jacobsthal_two_mul 3, h6]
  · rw [← jacobsthal_two_mul_add_one 3, h7]
  · exact jacobsthal_nearest_int 3 2 (by decide)

/-- Positive concrete check for `horadam_int_add` and duplication identities with negative
parameter `b = -1` (`a = 2`) at `(n, k) = (2, 3)` and `n = 2`. -/
theorem horadam_int_negative_param_check :
    LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) (2 + 3) = 5 ∧
      LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) (2 + 1) *
          LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) 3 +
        (-1) * LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) 2 *
          LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) (3 - 1) = 5 ∧
      LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) (2 * 2) = 4 ∧
      (LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) (2 + 1) +
          (-1) * LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) (2 - 1)) *
        LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) 2 = 4 := by
  have hpar : ∀ m : ℕ, LinearRecurrence.horadam (0 : ℤ) 1 2 (-1) m = (m : ℤ) :=
    LinearRecurrence.horadam_parabolic_zero_one_one
  refine ⟨by norm_num [hpar], ?_, by norm_num [hpar], ?_⟩
  · rw [← horadam_int_add 2 (-1) 2 (k := 3) (by omega), hpar]
    norm_num
  · rw [← horadam_int_two_mul 2 (-1) 2, hpar]
    norm_num

end ConcreteChecks

end Papers.arxiv_2212_06734
