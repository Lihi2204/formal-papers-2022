module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08334.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto

/-!
# Vanishing and Parity Structure of Chromatic Matrix Products

This module formalizes the algebraic observations from Section 1 (Observations 1 and 2) of
Florian Sprung's `arXiv:2211.08334` governing products of chromatic digit matrices
$Y = \begin{pmatrix} a_p & 1 \\ -\varepsilon & 0 \end{pmatrix}$ and
$Z = \begin{pmatrix} 0 & 0 \\ -\varepsilon & 0 \end{pmatrix}$:
- Observation 1: any digit list containing two consecutive nonzero digits has vanishing chromatic
  matrix product;
- Observation 2 at $a_p = 0$: an even interior run of zeros between two nonzero digits annihilates
  the chromatic product ($Z Y^m Z = 0$ for even $m$), whereas when all runs after the first are odd
  over a domain with $\varepsilon^2 = 1$, the chromatic product takes one of the four signed
  rank-one forms $\begin{pmatrix} 0 & \pm 1 \\ 0 & 0 \end{pmatrix}$ or
  $\begin{pmatrix} 0 & 0 \\ 0 & \pm 1 \end{pmatrix}$;
- Parity characterization at $a_p = 0$: over a field with $\varepsilon \neq 0$ (and after right
  multiplication by the invertible root matrix $R_n$, including automatically for Hecke root pairs
  in characteristic zero), the chromatic product is nonzero if and only if either all odd-indexed
  digits vanish or all even-indexed digits vanish.

## Main declarations

- `Papers.«arxiv-2211.08334».prod_chromaticMatrix_eq_zero_of_consecutive_nonzero`: vanishing for
  consecutive nonzero digits (Observation 1).
- `nonzeroDigitMatrix_mul_zeroDigitMatrix_pow_mul_nonzeroDigitMatrix_of_even`:
  $Z Y^m Z = 0$ for even $m$ at $a_p = 0$.
- `Papers.«arxiv-2211.08334».prod_chromaticMatrix_eq_zero_of_ap_zero_of_even_gap`: vanishing
  for even interior zero gaps at $a_p = 0$.
- `Papers.«arxiv-2211.08334».prod_chromaticMatrix_of_ap_zero_of_odd_runs`: explicit signed
  rank-one form when all non-initial zero runs have odd length.
- `Papers.«arxiv-2211.08334».prod_chromaticMatrix_of_ap_zero_ne_zero_iff` and
  `Papers.«arxiv-2211.08334».prod_chromaticMatrix_mul_rootMatrix_of_ap_zero_ne_zero_iff`: parity
  characterization of non-vanishing at $a_p = 0$.
- `Papers.«arxiv-2211.08334».IsHeckeRootPair.ne_of_ap_zero` and
  `IsHeckeRootPair.prod_chromaticMatrix_mul_rootMatrix_of_ap_zero_ne_zero_iff`:
  distinctness of Hecke roots at $a_p = 0$ in characteristic zero and the resulting parity
  characterization with $R_n$.

## Source correspondence

- Section 1 (`arXiv:2211.08334`, p. 2, Observations 1–2): vanishing for consecutive nonzero digits,
  even zero gaps at $a_p = 0$, signed rank-one form for odd runs, and parity characterization of
  non-vanishing.
-/

public section

open Matrix

namespace Papers.arxiv_2211_08334

/-! ### Chromatic matrix product observations (Section 1, Observations 1–2) -/

section ChromaticObservations

/-- Observation 1: if a digit list contains two consecutive nonzero digits, its chromatic matrix
product vanishes. -/
theorem prod_chromaticMatrix_eq_zero_of_consecutive_nonzero {R : Type*} [CommRing R]
    (a_p ε : R) {digits : List ℕ}
    (h : ∃ i, ∃ hi : i + 1 < digits.length, digits[i] ≠ 0 ∧ digits[i + 1] ≠ 0) :
    (digits.map (chromaticMatrix a_p ε)).prod = 0 := by
  induction digits with
  | nil =>
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | cons d ds ih =>
    cases ds with
    | nil =>
      obtain ⟨i, hi, _⟩ := h
      simp at hi
    | cons d' ds' =>
      obtain ⟨i, hi, h1, h2⟩ := h
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2
        simp [h1, h2, ← Matrix.mul_assoc, nonzeroDigitMatrix_sq]
      | succ k =>
        have hsub : ∃ j, ∃ hj : j + 1 < (d' :: ds').length,
            (d' :: ds')[j] ≠ 0 ∧ (d' :: ds')[j + 1] ≠ 0 :=
          ⟨k, Nat.lt_of_succ_lt_succ hi, h1, h2⟩
        rw [List.map_cons, List.prod_cons, ih hsub, Matrix.mul_zero]

private lemma zeroDigitMatrix_ap_zero_sq {R : Type*} [CommRing R] (ε : R) :
    zeroDigitMatrix (0 : R) ε * zeroDigitMatrix (0 : R) ε =
      (-ε) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma zeroDigitMatrix_ap_zero_pow_two_mul {R : Type*} [CommRing R] (ε : R) (k : ℕ) :
    zeroDigitMatrix (0 : R) ε ^ (2 * k) =
      (-ε) ^ k • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hexp, pow_add, ih, sq, zeroDigitMatrix_ap_zero_sq, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, pow_succ]

private lemma zeroDigitMatrix_ap_zero_pow_two_mul_add_one {R : Type*} [CommRing R] (ε : R)
    (k : ℕ) :
    zeroDigitMatrix (0 : R) ε ^ (2 * k + 1) =
      (-ε) ^ k • zeroDigitMatrix (0 : R) ε := by
  rw [pow_succ, zeroDigitMatrix_ap_zero_pow_two_mul, Matrix.smul_mul, Matrix.one_mul]

private lemma nonzeroDigitMatrix_mul_zeroDigitMatrix_ap_zero {R : Type*} [CommRing R] (ε : R) :
    nonzeroDigitMatrix ε * zeroDigitMatrix (0 : R) ε =
      (-ε) • Matrix.of (fun i j : Fin 2 ↦ match i, j with | 1, 1 => (1 : R) | _, _ => 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma nonzeroDigitMatrix_mul_zeroDigitMatrix_ap_zero_mul_nonzeroDigitMatrix
    {R : Type*} [CommRing R] (ε : R) :
    nonzeroDigitMatrix ε * zeroDigitMatrix (0 : R) ε * nonzeroDigitMatrix ε =
      (-ε) • nonzeroDigitMatrix ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- When $a_p = 0$ and $m$ is even, $Z Y^m Z = 0$. -/
theorem nonzeroDigitMatrix_mul_zeroDigitMatrix_pow_mul_nonzeroDigitMatrix_of_even
    {R : Type*} [CommRing R] (ε : R) {m : ℕ} (hm : Even m) :
    nonzeroDigitMatrix ε * zeroDigitMatrix (0 : R) ε ^ m * nonzeroDigitMatrix ε = 0 := by
  obtain ⟨k, rfl⟩ := hm
  rw [← two_mul, zeroDigitMatrix_ap_zero_pow_two_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, nonzeroDigitMatrix_sq, smul_zero]

private lemma nonzeroDigitMatrix_mul_zeroDigitMatrix_pow_mul_nonzeroDigitMatrix_of_odd
    {R : Type*} [CommRing R] (ε : R) {m : ℕ} (hm : Odd m) :
    nonzeroDigitMatrix ε * zeroDigitMatrix (0 : R) ε ^ m * nonzeroDigitMatrix ε =
      (-ε) ^ (m / 2 + 1) • nonzeroDigitMatrix ε := by
  obtain ⟨k, rfl⟩ := hm
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv, zeroDigitMatrix_ap_zero_pow_two_mul_add_one, Matrix.mul_smul, Matrix.smul_mul,
    nonzeroDigitMatrix_mul_zeroDigitMatrix_ap_zero_mul_nonzeroDigitMatrix, smul_smul,
    pow_succ]

private lemma runLengthMatrixProduct_eq_zero_of_even_gap {R : Type*} [CommRing R] (ε : R) :
    ∀ L : List ℕ, (∃ m ∈ L.tail.dropLast, Even m) →
      runLengthMatrixProduct (0 : R) ε L = 0
  | [], ⟨m, hm, _⟩ => by simp at hm
  | [_], ⟨m, hm, _⟩ => by simp at hm
  | [_, _], ⟨m, hm, _⟩ => by simp at hm
  | m₁ :: m₂ :: m₃ :: ms, ⟨m, hm, hmeven⟩ => by
    simp only [List.tail_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil m₃ ms),
      List.mem_cons] at hm
    rw [runLengthMatrixProduct_cons_cons]
    rcases hm with rfl | htail
    · rw [runLengthMatrixProduct_cons_cons, ← Matrix.mul_assoc (zeroDigitMatrix 0 ε ^ m₁ * _),
        Matrix.mul_assoc (zeroDigitMatrix 0 ε ^ m₁),
        ← Matrix.mul_assoc (nonzeroDigitMatrix ε),
        nonzeroDigitMatrix_mul_zeroDigitMatrix_pow_mul_nonzeroDigitMatrix_of_even ε hmeven,
        Matrix.mul_zero, Matrix.zero_mul]
    · have hih := runLengthMatrixProduct_eq_zero_of_even_gap ε (m₂ :: m₃ :: ms)
        ⟨m, by simpa using htail, hmeven⟩
      rw [hih, Matrix.mul_zero]

/-- Observation 2 (vanishing for even interior gaps): when $a_p = 0$, if any interior zero-run
length (between two nonzero digits) is even, the chromatic matrix product vanishes. -/
theorem prod_chromaticMatrix_eq_zero_of_ap_zero_of_even_gap {R : Type*} [CommRing R] (ε : R)
    {digits : List ℕ} (hgap : ∃ m ∈ (zeroRunLengths digits).tail.dropLast, Even m) :
    (digits.map (chromaticMatrix (0 : R) ε)).prod = 0 := by
  rw [prod_chromaticMatrix_eq_runLengthMatrixProduct]
  exact runLengthMatrixProduct_eq_zero_of_even_gap ε (zeroRunLengths digits) hgap

private lemma nonzeroDigitMatrix_mul_runLength_of_all_odd {R : Type*} [CommRing R] (ε : R) :
    ∀ ms : List ℕ, ms ≠ [] → (∀ m ∈ ms, Odd m) →
      ∃ k : ℕ, nonzeroDigitMatrix ε * runLengthMatrixProduct (0 : R) ε ms =
        (-ε) ^ k • Matrix.of (fun i j : Fin 2 ↦ match i, j with | 1, 1 => (1 : R) | _, _ => 0)
  | [], hne, _ => absurd rfl hne
  | [m], _, hodd => by
    obtain ⟨t, rfl⟩ := hodd m (List.mem_singleton_self m)
    refine ⟨t + 1, ?_⟩
    rw [runLengthMatrixProduct_singleton, zeroDigitMatrix_ap_zero_pow_two_mul_add_one,
      Matrix.mul_smul, nonzeroDigitMatrix_mul_zeroDigitMatrix_ap_zero, smul_smul, pow_succ]
  | m :: m' :: ms, _, hodd => by
    have hm : Odd m := hodd m (List.mem_cons_self ..)
    have hrest : ∀ x ∈ m' :: ms, Odd x := fun x hx ↦ hodd x (List.mem_cons_of_mem m hx)
    obtain ⟨k, hk⟩ := nonzeroDigitMatrix_mul_runLength_of_all_odd ε (m' :: ms)
      (List.cons_ne_nil m' ms) hrest
    refine ⟨m / 2 + 1 + k, ?_⟩
    rw [runLengthMatrixProduct_cons_cons, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      nonzeroDigitMatrix_mul_zeroDigitMatrix_pow_mul_nonzeroDigitMatrix_of_odd ε hm,
      Matrix.smul_mul, hk, smul_smul, ← pow_add]

/-- Observation 2 (signed rank-one form for odd runs): over a domain $R$ with $\varepsilon^2 = 1$
and $a_p = 0$, if `zeroRunLengths digits = m₁ :: ms` with `ms ≠ []` and every run length in `ms`
is odd, then the chromatic matrix product is one of the four matrices
$\begin{pmatrix} 0 & \pm 1 \\ 0 & 0 \end{pmatrix}$ or
$\begin{pmatrix} 0 & 0 \\ 0 & \pm 1 \end{pmatrix}$. -/
theorem prod_chromaticMatrix_of_ap_zero_of_odd_runs {R : Type*} [CommRing R] [IsDomain R]
    {ε : R} (hε : ε ^ 2 = 1) {digits : List ℕ} {m₁ : ℕ} {ms : List ℕ}
    (hruns : zeroRunLengths digits = m₁ :: ms) (hms : ms ≠ [])
    (hodd : ∀ m ∈ ms, Odd m) :
    ∃ s : R, (s = 1 ∨ s = -1) ∧
      ((digits.map (chromaticMatrix (0 : R) ε)).prod =
          Matrix.of (fun i j : Fin 2 ↦ match i, j with | 0, 1 => s | _, _ => 0) ∨
        (digits.map (chromaticMatrix (0 : R) ε)).prod =
          Matrix.of (fun i j : Fin 2 ↦ match i, j with | 1, 1 => s | _, _ => 0)) := by
  have hpm : ∀ n : ℕ, (-ε) ^ n = 1 ∨ (-ε) ^ n = -1 := by
    have hε1 : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp hε
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      rw [pow_succ]
      rcases ih with h | h <;> rcases hε1 with rfl | rfl <;> simp [h]
  rw [prod_chromaticMatrix_eq_runLengthMatrixProduct, hruns]
  cases ms with
  | nil => exact absurd rfl hms
  | cons m₂ ms' =>
    obtain ⟨k, hk⟩ := nonzeroDigitMatrix_mul_runLength_of_all_odd ε (m₂ :: ms')
      (List.cons_ne_nil _ _) hodd
    rw [runLengthMatrixProduct_cons_cons, Matrix.mul_assoc, hk, Matrix.mul_smul]
    rcases Nat.even_or_odd m₁ with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine ⟨(-ε) ^ (k + r), hpm _, Or.inr ?_⟩
      rw [← two_mul, zeroDigitMatrix_ap_zero_pow_two_mul, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, ← pow_add]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · refine ⟨(-ε) ^ (k + r), hpm _, Or.inl ?_⟩
      rw [zeroDigitMatrix_ap_zero_pow_two_mul_add_one, Matrix.smul_mul, smul_smul, ← pow_add]
      have hYE11 : zeroDigitMatrix (0 : R) ε *
          Matrix.of (fun i j : Fin 2 ↦ match i, j with | 1, 1 => (1 : R) | _, _ => 0) =
          Matrix.of (fun i j : Fin 2 ↦ match i, j with | 0, 1 => (1 : R) | _, _ => 0) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hYE11]
      ext i j
      fin_cases i <;> fin_cases j <;> simp

private lemma prod_chromaticMatrix_ap_zero_rows_iff {K : Type*} [Field K] {ε : K} (hε : ε ≠ 0) :
    ∀ digits : List ℕ,
      let P := (digits.map (chromaticMatrix (0 : K) ε)).prod
      ((P 0 0 ≠ 0 ∨ P 0 1 ≠ 0) ↔ ∀ i (hi : i < digits.length), Even i → digits[i] = 0) ∧
      ((P 1 0 ≠ 0 ∨ P 1 1 ≠ 0) ↔ ∀ i (hi : i < digits.length), Odd i → digits[i] = 0)
  | [] => by simp
  | d :: ds => by
    obtain ⟨ih0, ih1⟩ := prod_chromaticMatrix_ap_zero_rows_iff hε ds
    set P := (ds.map (chromaticMatrix (0 : K) ε)).prod
    have hodd_cons : (∀ i (hi : i < (d :: ds).length), Odd i → (d :: ds)[i] = 0) ↔
        (∀ i (hi : i < ds.length), Even i → ds[i] = 0) := by
      constructor
      · intro h i hi heven
        exact h (i + 1) (Nat.succ_lt_succ hi) (Even.add_one heven)
      · intro h i hi hodd
        cases i with
        | zero => exact absurd hodd Nat.not_odd_zero
        | succ k =>
          exact h k (Nat.lt_of_succ_lt_succ hi) (Nat.even_iff.mpr (by
            have := Nat.odd_iff.mp hodd; omega))
    have heven_cons : (∀ i (hi : i < (d :: ds).length), Even i → (d :: ds)[i] = 0) ↔
        (d = 0 ∧ ∀ i (hi : i < ds.length), Odd i → ds[i] = 0) := by
      constructor
      · intro h
        refine ⟨h 0 (Nat.zero_lt_succ _) Even.zero, fun i hi hodd ↦ ?_⟩
        exact h (i + 1) (Nat.succ_lt_succ hi) (Odd.add_one hodd)
      · rintro ⟨hd0, h⟩ i hi heven
        cases i with
        | zero => exact hd0
        | succ k =>
          exact h k (Nat.lt_of_succ_lt_succ hi) (Nat.odd_iff.mpr (by
            have := Nat.even_iff.mp heven; omega))
    simp only [List.map_cons, List.prod_cons, heven_cons, hodd_cons]
    by_cases hd : d = 0
    · subst hd
      simp only [chromaticMatrix_zero, true_and]
      have h00 : (zeroDigitMatrix (0 : K) ε * P) 0 0 = P 1 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h01 : (zeroDigitMatrix (0 : K) ε * P) 0 1 = P 1 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h10 : (zeroDigitMatrix (0 : K) ε * P) 1 0 = -ε * P 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : (zeroDigitMatrix (0 : K) ε * P) 1 1 = -ε * P 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00, h01, h10, h11]
      simp [hε, ih0, ih1]
    · simp only [chromaticMatrix_of_ne_zero _ _ hd, hd, false_and]
      have h00 : (nonzeroDigitMatrix ε * P) 0 0 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h01 : (nonzeroDigitMatrix ε * P) 0 1 = 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h10 : (nonzeroDigitMatrix ε * P) 1 0 = -ε * P 0 0 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      have h11 : (nonzeroDigitMatrix ε * P) 1 1 = -ε * P 0 1 := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00, h01, h10, h11]
      simp [hε, ih0]

/-- Observation 2 (parity characterization at $a_p = 0$): over a field $K$ with
$\varepsilon \neq 0$, the chromatic matrix product of `digits` is nonzero if and only if either all
odd-indexed digits vanish or all even-indexed digits vanish. -/
theorem prod_chromaticMatrix_of_ap_zero_ne_zero_iff {K : Type*} [Field K] {ε : K} (hε : ε ≠ 0)
    (digits : List ℕ) :
    (digits.map (chromaticMatrix (0 : K) ε)).prod ≠ 0 ↔
      (∀ i (hi : i < digits.length), Odd i → digits[i] = 0) ∨
        (∀ i (hi : i < digits.length), Even i → digits[i] = 0) := by
  obtain ⟨h0, h1⟩ := prod_chromaticMatrix_ap_zero_rows_iff hε digits
  set P := (digits.map (chromaticMatrix (0 : K) ε)).prod
  have hne : P ≠ 0 ↔ (P 1 0 ≠ 0 ∨ P 1 1 ≠ 0) ∨ (P 0 0 ≠ 0 ∨ P 0 1 ≠ 0) := by
    rw [ne_eq, ← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, Matrix.zero_apply]
    tauto
  rw [hne, h0, h1]

/-- Parity characterization including the invertible root matrix $R_n$: when $a_p = 0$,
$\varepsilon p \neq 0$, and $\alpha \neq \beta$, the product with `rootMatrix 0 ε α β p n` is
nonzero if and only if all odd-indexed digits vanish or all even-indexed digits vanish. -/
theorem prod_chromaticMatrix_mul_rootMatrix_of_ap_zero_ne_zero_iff {K : Type*} [Field K]
    {ε α β : K} {p : ℕ} (n : ℕ) (hεp : ε * (p : K) ≠ 0) (hαβ : α ≠ β) (digits : List ℕ) :
    (digits.map (chromaticMatrix (0 : K) ε)).prod * rootMatrix 0 ε α β p n ≠ 0 ↔
      (∀ i (hi : i < digits.length), Odd i → digits[i] = 0) ∨
        (∀ i (hi : i < digits.length), Even i → digits[i] = 0) := by
  have hunit : IsUnit (rootMatrix (0 : K) ε α β p n) := isUnit_rootMatrix n hεp hαβ
  have hmul : (digits.map (chromaticMatrix (0 : K) ε)).prod * rootMatrix 0 ε α β p n ≠ 0 ↔
      (digits.map (chromaticMatrix (0 : K) ε)).prod ≠ 0 := by
    rw [ne_eq, ne_eq, not_iff_not]
    exact ⟨fun h ↦ hunit.mul_left_eq_zero.mp h, fun h ↦ by rw [h, Matrix.zero_mul]⟩
  rw [hmul]
  exact prod_chromaticMatrix_of_ap_zero_ne_zero_iff (left_ne_zero_of_mul hεp) digits

/-- Over a characteristic-zero field $K$, any Hecke root pair $(\alpha, \beta)$ at $a_p = 0$ with
$\varepsilon p \neq 0$ consists of distinct roots $\alpha \neq \beta$. -/
theorem IsHeckeRootPair.ne_of_ap_zero {K : Type*} [Field K] [CharZero K]
    {ε α β : K} {p : ℕ} (h : IsHeckeRootPair (0 : K) ε p α β) (hεp : ε * (p : K) ≠ 0) :
    α ≠ β := by
  obtain ⟨hsum, hprod⟩ := isHeckeRootPair_iff.mp h
  intro hαβ
  subst hαβ
  have hα0 : α = 0 := by
    have htwo : (2 : K) * α = 0 := by linear_combination hsum
    exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero
  rw [hα0, zero_mul] at hprod
  exact hεp hprod.symm

/-- Observation 2 over a characteristic-zero field $K$: for any Hecke root pair $(\alpha, \beta)$
at $a_p = 0$ with $\varepsilon p \neq 0$, the product of the chromatic matrices of `digits` with
$R_n$ is nonzero if and only if either all odd-indexed digits vanish or all even-indexed digits
vanish. -/
theorem IsHeckeRootPair.prod_chromaticMatrix_mul_rootMatrix_of_ap_zero_ne_zero_iff
    {K : Type*} [Field K] [CharZero K] {ε α β : K} {p : ℕ}
    (h : IsHeckeRootPair (0 : K) ε p α β) (n : ℕ) (hεp : ε * (p : K) ≠ 0) (digits : List ℕ) :
    (digits.map (chromaticMatrix (0 : K) ε)).prod * rootMatrix 0 ε α β p n ≠ 0 ↔
      (∀ i (hi : i < digits.length), Odd i → digits[i] = 0) ∨
        (∀ i (hi : i < digits.length), Even i → digits[i] = 0) := by
  exact Papers.arxiv_2211_08334.prod_chromaticMatrix_mul_rootMatrix_of_ap_zero_ne_zero_iff n hεp
    (h.ne_of_ap_zero hεp) digits

end ChromaticObservations

end Papers.arxiv_2211_08334

end
