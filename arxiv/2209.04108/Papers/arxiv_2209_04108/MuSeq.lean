module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and Walter Trump,
"The Binary Two-Up Sequence", arXiv:2209.04108 (v1), https://arxiv.org/abs/2209.04108.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Data.Nat.Nth

/-!
# OEIS A029744 (`μ(m)`) and Weight-2 Binary Exponent Pairs (`arXiv:2209.04108v1`)

This module formalizes the auxiliary sequence $\mu(m)$ (OEIS A029744, enumerating numbers of the
form $2^k$ and $3 \cdot 2^k$ for $m \ge 1$) together with the bracket notation $[e, f] = 2^e + 2^f$
and computable colexicographic comparison on strictly increasing binary exponent lists used
throughout Sections 1, 5, and 6 of *The Binary Two-Up Sequence* (`arXiv:2209.04108v1`).

## Main declarations

* `BinaryTwoUp.IsTwoOrThreeTwoPow`, `BinaryTwoUp.instDecidablePredIsTwoOrThreeTwoPow`,
  `BinaryTwoUp.infinite_setOf_isTwoOrThreeTwoPow`: predicate characterizing numbers of the form
  `2 ^ k` or `3 * 2 ^ k`, its logarithmic decision procedure, and infinitude of its extension.
* `BinaryTwoUp.muSeq`: the 1-indexed sequence `μ(m)` (`Nat.nth IsTwoOrThreeTwoPow (m - 1)`), with
  closed-form parity formulas (`muSeq_two_mul`, `muSeq_two_mul_add_one`), shift recurrences
  (`muSeq_add_two`, `muSeq_add_four`, `muSeq_add_four_add_two_pow`), strict monotonicity on
  `Set.Ici 1` (`strictMonoOn_muSeq`), range characterization (`mem_range_muSeq_iff`), and the 17
  displayed initial values (`muSeq_initial_values`).
* `BinaryTwoUp.twoPowPair`: the weight-2 binary sum `2 ^ e + 2 ^ f`, together with its binary
  support (`equivBitIndices_twoPowPair`), Hamming weight (`popcount_twoPowPair`), bit-testing law
  (`testBit_twoPowPair`), and colexicographic order/equality characterizations
  (`twoPowPair_lt_two_pow`, `twoPowPair_lt_twoPowPair_iff`, `twoPowPair_eq_twoPowPair_iff`,
  `twoPowPair_lt_sum_three`, `twoPowPair_lt_twoPowPair_right`).
* `BinaryTwoUp.expListSum`, `BinaryTwoUp.expListLt`, `BinaryTwoUp.expListLt_eq_true_iff`,
  `BinaryTwoUp.expListSum_inj`: evaluation of binary exponent lists `∑ 2 ^ e` and fast computable
  colexicographic comparison via reverse-lexicographic order on strictly increasing `List ℕ`.

## Source correspondence

* `A354169_11.tex` (`arXiv:2209.04108v1`):
  * Section 1, Notation & `\label{Eqmu}` (lines 259–275): `IsTwoOrThreeTwoPow`, `muSeq`,
    `muSeq_initial_values`, `twoPowPair`, `expListSum`, `expListLt`.
  * Section 5, `\label{Sec5}` (lines 1015–1064): `muSeq_two_mul`, `muSeq_two_mul_add_one`,
    `muSeq_add_two`, `muSeq_add_four`, `muSeq_add_four_add_two_pow`.
-/

public section

namespace Papers.arxiv_2209_04108.BinaryTwoUp

/-! ### The sequence `μ(m)` (OEIS A029744) -/

/-- Predicate characterizing the terms of OEIS A029744: natural numbers of the form `2 ^ k` or
`3 * 2 ^ k` for some `k : ℕ`. -/
def IsTwoOrThreeTwoPow (n : ℕ) : Prop :=
  (∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 3 * 2 ^ k)

/-- Definitional expansion of `BinaryTwoUp.IsTwoOrThreeTwoPow`. -/
theorem isTwoOrThreeTwoPow_def (n : ℕ) :
    IsTwoOrThreeTwoPow n = ((∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 3 * 2 ^ k)) := by
  rfl

@[simp, grind =]
theorem isTwoOrThreeTwoPow_iff {n : ℕ} :
    IsTwoOrThreeTwoPow n ↔ (∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 3 * 2 ^ k) := by
  rfl

/-- Computable decision procedure for `BinaryTwoUp.IsTwoOrThreeTwoPow` testing the candidate
exponents `Nat.log 2 n` and `Nat.log 2 (n / 3)`. -/
instance instDecidablePredIsTwoOrThreeTwoPow : DecidablePred IsTwoOrThreeTwoPow := fun n ↦
  decidable_of_iff (n = 2 ^ Nat.log 2 n ∨ n = 3 * 2 ^ Nat.log 2 (n / 3)) <| by
    rw [isTwoOrThreeTwoPow_iff]
    refine ⟨?_, ?_⟩
    · rintro (h | h)
      · exact Or.inl ⟨Nat.log 2 n, h⟩
      · exact Or.inr ⟨Nat.log 2 (n / 3), h⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact Or.inl (by rw [Nat.log_pow (by decide)])
      · refine Or.inr ?_
        rw [Nat.mul_div_cancel_left (2 ^ k) (by decide), Nat.log_pow (by decide)]

/-- Infinitely many natural numbers have the form `2 ^ k` or `3 * 2 ^ k`. -/
theorem infinite_setOf_isTwoOrThreeTwoPow : {n : ℕ | IsTwoOrThreeTwoPow n}.Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by decide : 2 ≤ 2))
    fun k ↦ isTwoOrThreeTwoPow_iff.mpr (Or.inl ⟨k, rfl⟩)

/-- The sequence `μ(m)` (OEIS A029744), 1-indexed for `m ≥ 1` via `Nat.nth IsTwoOrThreeTwoPow`,
enumerating all natural numbers of the form `2 ^ k` or `3 * 2 ^ k` in strictly increasing
order. -/
noncomputable def muSeq (m : ℕ) : ℕ :=
  Nat.nth IsTwoOrThreeTwoPow (m - 1)

/-- Definitional expansion of `BinaryTwoUp.muSeq` in terms of `Nat.nth`. -/
theorem muSeq_def (m : ℕ) : muSeq m = Nat.nth IsTwoOrThreeTwoPow (m - 1) := by
  rfl

private def muNth : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
    if i % 2 = 0 then 2 ^ (i / 2 + 1)
    else 3 * 2 ^ (i / 2)

private theorem muNth_strictMono : StrictMono muNth := by
  refine strictMono_nat_of_lt_succ fun i ↦ ?_
  cases i with
  | zero => decide
  | succ j =>
    by_cases hj : j % 2 = 0
    · have hj1 : (j + 1) % 2 ≠ 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 := by omega
      have hpos : 0 < 2 ^ (j / 2) := Nat.two_pow_pos (j / 2)
      simp only [muNth, ite_eq_left hj, ite_eq_right hj1, hdiv, pow_succ']
      omega
    · have hj1 : (j + 1) % 2 = 0 := by omega
      have hdiv : (j + 1) / 2 = j / 2 + 1 := by omega
      have hpos : 0 < 2 ^ (j / 2) := Nat.two_pow_pos (j / 2)
      have hpow : 2 ^ (j / 2 + 1 + 1) = 4 * 2 ^ (j / 2) := by
        rw [pow_succ', pow_succ']
        ring
      simp only [muNth, ite_eq_right hj, ite_eq_left hj1, hdiv, hpow]
      omega

private theorem isTwoOrThreeTwoPow_muNth (i : ℕ) : IsTwoOrThreeTwoPow (muNth i) := by
  rw [isTwoOrThreeTwoPow_iff]
  cases i with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ j =>
    by_cases hj : j % 2 = 0
    · simp only [muNth, ite_eq_left hj]
      exact Or.inl ⟨j / 2 + 1, rfl⟩
    · simp only [muNth, ite_eq_right hj]
      exact Or.inr ⟨j / 2, rfl⟩

private theorem exists_muNth_eq {n : ℕ} (hn : IsTwoOrThreeTwoPow n) : ∃ i : ℕ, muNth i = n := by
  rcases isTwoOrThreeTwoPow_iff.mp hn with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => exact ⟨0, rfl⟩
    | succ j =>
      refine ⟨2 * j + 1, ?_⟩
      simp [muNth]
  · refine ⟨2 * k + 2, ?_⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [muNth, hdiv]

private theorem nth_isTwoOrThreeTwoPow_eq (i : ℕ) :
    Nat.nth IsTwoOrThreeTwoPow i = muNth i := by
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := IsTwoOrThreeTwoPow) muNth
    (fun x hx ↦
      let ⟨j, hj⟩ := exists_muNth_eq hx
      ⟨j, fun hf ↦ (infinite_setOf_isTwoOrThreeTwoPow hf).elim, hj⟩)
    (fun j _ ↦ isTwoOrThreeTwoPow_muNth j)
    (muNth_strictMono.strictMonoOn _)
  exact (heq fun hf ↦ (infinite_setOf_isTwoOrThreeTwoPow hf).elim).symm

@[simp, grind =]
theorem muSeq_zero : muSeq 0 = 1 := by
  rw [muSeq_def, Nat.zero_sub, nth_isTwoOrThreeTwoPow_eq]
  rfl

@[simp, grind =]
theorem muSeq_one : muSeq 1 = 1 := by
  rw [muSeq_def, Nat.sub_self, nth_isTwoOrThreeTwoPow_eq]
  rfl

/-- At positive even indices `2 * k` (`1 ≤ k`), `μ(2k) = 2 ^ k`. -/
theorem muSeq_two_mul {k : ℕ} (hk : 1 ≤ k) : muSeq (2 * k) = 2 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [muSeq_def, hsub, nth_isTwoOrThreeTwoPow_eq]
  simp [muNth]

/-- At odd indices `2 * k + 1` (`1 ≤ k`), `μ(2k + 1) = 3 * 2 ^ (k - 1)`. -/
theorem muSeq_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) : muSeq (2 * k + 1) = 3 * 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsub : (2 * (j + 1) + 1) - 1 = (2 * j + 1) + 1 := by omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  rw [muSeq_def, hsub, nth_isTwoOrThreeTwoPow_eq]
  simp [muNth, hdiv]

/-- Two-step doubling recurrence: `μ(m + 2) = 2 * μ(m)` for every `m ≥ 2`. -/
theorem muSeq_add_two {m : ℕ} (hm : 2 ≤ m) : muSeq (m + 2) = 2 * muSeq m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    have hadd : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [hadd, muSeq_two_mul (by omega), muSeq_two_mul hk, pow_succ']
  · have hk : 1 ≤ k := by omega
    have hadd : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hadd, muSeq_two_mul_add_one (by omega), muSeq_two_mul_add_one (by omega)]
    simp only [Nat.add_sub_cancel, pow_succ']
    ring

/-- Four-step quadrupling recurrence: `μ(m + 4) = 4 * μ(m)` for every `m ≥ 2`. -/
theorem muSeq_add_four {m : ℕ} (hm : 2 ≤ m) : muSeq (m + 4) = 4 * muSeq m := by
  have h1 : muSeq (m + 2 + 2) = 2 * muSeq (m + 2) := muSeq_add_two (by omega)
  have h2 : muSeq (m + 2) = 2 * muSeq m := muSeq_add_two hm
  have h3 : m + 4 = m + 2 + 2 := by omega
  rw [h3, h1, h2]
  ring

/-- Additive step identity between consecutive terms from `k + 4` to `k + 5`:
`μ(k + 4) + 2 ^ (k / 2 + 1) = μ(k + 5)` for every `k : ℕ`. -/
theorem muSeq_add_four_add_two_pow (k : ℕ) : muSeq (k + 4) + 2 ^ (k / 2 + 1) = muSeq (k + 5) := by
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · have h4 : 2 * q + 4 = 2 * (q + 2) := by omega
    have h5 : 2 * q + 5 = 2 * (q + 2) + 1 := by omega
    have hdiv : 2 * q / 2 + 1 = q + 1 := by omega
    rw [h4, h5, hdiv, muSeq_two_mul (by omega), muSeq_two_mul_add_one (by omega)]
    simp only [show q + 2 - 1 = q + 1 by omega, show q + 2 = (q + 1) + 1 by omega, pow_succ']
    ring
  · have h4 : 2 * q + 1 + 4 = 2 * (q + 2) + 1 := by omega
    have h5 : 2 * q + 1 + 5 = 2 * (q + 3) := by omega
    have hdiv : (2 * q + 1) / 2 + 1 = q + 1 := by omega
    rw [h4, h5, hdiv, muSeq_two_mul_add_one (by omega), muSeq_two_mul (by omega)]
    simp only [show q + 2 - 1 = q + 1 by omega, show q + 3 = (q + 1) + 1 + 1 by omega, pow_succ']
    ring

/-- Every value `μ(m)` is strictly positive. -/
theorem muSeq_pos (m : ℕ) : 0 < muSeq m := by
  rw [muSeq_def, nth_isTwoOrThreeTwoPow_eq]
  exact lt_of_lt_of_le (by decide : 0 < muNth 0) (muNth_strictMono.monotone (Nat.zero_le _))

/-- For `m ≥ 2`, `μ(m) ≥ 2`. -/
theorem two_le_muSeq {m : ℕ} (hm : 2 ≤ m) : 2 ≤ muSeq m := by
  have hm1 : 1 ≤ m - 1 := by omega
  rw [muSeq_def, nth_isTwoOrThreeTwoPow_eq]
  exact le_trans (by decide : 2 ≤ muNth 1) (muNth_strictMono.monotone hm1)

/-- The sequence `μ` is strictly increasing on `Set.Ici 1`. -/
theorem strictMonoOn_muSeq : StrictMonoOn muSeq (Set.Ici 1) := by
  intro a ha b hb hab
  rw [muSeq_def, muSeq_def]
  exact Nat.nth_strictMono infinite_setOf_isTwoOrThreeTwoPow
    (by simp only [Set.mem_Ici] at ha hb; omega)

/-- Order-reflection for `μ` on positive indices: `μ(a) ≤ μ(b) ↔ a ≤ b` for `1 ≤ a` and `1 ≤ b`. -/
theorem muSeq_le_muSeq_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    muSeq a ≤ muSeq b ↔ a ≤ b :=
  strictMonoOn_muSeq.le_iff_le ha hb

/-- Strict order-reflection for `μ` on positive indices: `μ(a) < μ(b) ↔ a < b` for `1 ≤ a` and
`1 ≤ b`. -/
theorem muSeq_lt_muSeq_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    muSeq a < muSeq b ↔ a < b :=
  strictMonoOn_muSeq.lt_iff_lt ha hb

/-- Every term `μ(m)` belongs to OEIS A029744 (`IsTwoOrThreeTwoPow`). -/
theorem isTwoOrThreeTwoPow_muSeq (m : ℕ) : IsTwoOrThreeTwoPow (muSeq m) := by
  rw [muSeq_def]
  exact Nat.nth_mem_of_infinite infinite_setOf_isTwoOrThreeTwoPow (m - 1)

/-- A natural number `n` occurs as `μ(m)` for some `m ≥ 1` if and only if `n` has the form `2 ^ k`
or `3 * 2 ^ k`. -/
theorem mem_range_muSeq_iff {n : ℕ} : (∃ m ≥ 1, muSeq m = n) ↔ IsTwoOrThreeTwoPow n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, -, rfl⟩
    exact isTwoOrThreeTwoPow_muSeq m
  · intro hn
    obtain ⟨i, rfl⟩ := exists_muNth_eq hn
    refine ⟨i + 1, by omega, ?_⟩
    rw [muSeq_def, Nat.add_sub_cancel, nth_isTwoOrThreeTwoPow_eq]

/-- Initial values of `μ(m)` for `1 ≤ m ≤ 17` displayed in OEIS A029744:
`1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384`. -/
theorem muSeq_initial_values :
    muSeq 1 = 1 ∧ muSeq 2 = 2 ∧ muSeq 3 = 3 ∧ muSeq 4 = 4 ∧ muSeq 5 = 6 ∧
      muSeq 6 = 8 ∧ muSeq 7 = 12 ∧ muSeq 8 = 16 ∧ muSeq 9 = 24 ∧ muSeq 10 = 32 ∧
      muSeq 11 = 48 ∧ muSeq 12 = 64 ∧ muSeq 13 = 96 ∧ muSeq 14 = 128 ∧ muSeq 15 = 192 ∧
      muSeq 16 = 256 ∧ muSeq 17 = 384 := by
  refine ⟨muSeq_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using muSeq_two_mul (k := 1) (by omega)
  · simpa using muSeq_two_mul_add_one (k := 1) (by omega)
  · simpa using muSeq_two_mul (k := 2) (by omega)
  · simpa using muSeq_two_mul_add_one (k := 2) (by omega)
  · simpa using muSeq_two_mul (k := 3) (by omega)
  · simpa using muSeq_two_mul_add_one (k := 3) (by omega)
  · simpa using muSeq_two_mul (k := 4) (by omega)
  · simpa using muSeq_two_mul_add_one (k := 4) (by omega)
  · simpa using muSeq_two_mul (k := 5) (by omega)
  · simpa using muSeq_two_mul_add_one (k := 5) (by omega)
  · simpa using muSeq_two_mul (k := 6) (by omega)
  · simpa using muSeq_two_mul_add_one (k := 6) (by omega)
  · simpa using muSeq_two_mul (k := 7) (by omega)
  · simpa using muSeq_two_mul_add_one (k := 7) (by omega)
  · simpa using muSeq_two_mul (k := 8) (by omega)
  · simpa using muSeq_two_mul_add_one (k := 8) (by omega)

/-! ### Weight-2 exponent pairs `[e, f]` and binary sum comparison -/

/-- Sum of two powers of two `[e, f] = 2 ^ e + 2 ^ f`. -/
def twoPowPair (e f : ℕ) : ℕ :=
  2 ^ e + 2 ^ f

/-- Definitional expansion of `BinaryTwoUp.twoPowPair`. -/
theorem twoPowPair_def (e f : ℕ) : twoPowPair e f = 2 ^ e + 2 ^ f := by
  rfl

/-- Symmetry of `twoPowPair` in its two exponents. -/
theorem twoPowPair_comm (e f : ℕ) : twoPowPair e f = twoPowPair f e := by
  rw [twoPowPair_def, twoPowPair_def, add_comm]

/-- Every `twoPowPair e f` is strictly positive. -/
theorem twoPowPair_pos (e f : ℕ) : 0 < twoPowPair e f := by
  rw [twoPowPair_def]
  exact Nat.add_pos_left (Nat.two_pow_pos e) (2 ^ f)

/-- For distinct exponents `e ≠ f`, the binary support `Finset.equivBitIndices (twoPowPair e f)`
is `{e, f}`. -/
theorem equivBitIndices_twoPowPair {e f : ℕ} (hne : e ≠ f) :
    Finset.equivBitIndices (twoPowPair e f) = {e, f} := by
  have hsum : Finset.equivBitIndices.symm {e, f} = twoPowPair e f := by
    simp [twoPowPair_def, Finset.sum_pair hne]
  rw [← hsum, Finset.equivBitIndices.apply_symm_apply]

/-- For distinct exponents `e ≠ f`, `twoPowPair e f` has binary Hamming weight `2`. -/
@[simp]
theorem popcount_twoPowPair {e f : ℕ} (hne : e ≠ f) : (twoPowPair e f).popcount = 2 := by
  rw [Nat.popcount_def, equivBitIndices_twoPowPair hne, Finset.card_pair hne]

/-- For distinct exponents `e ≠ f`, bit `i` of `twoPowPair e f` is set precisely when `i = e` or
`i = f`. -/
theorem testBit_twoPowPair {e f i : ℕ} (hne : e ≠ f) :
    (twoPowPair e f).testBit i = decide (i = e ∨ i = f) := by
  have hsum : ∑ j ∈ ({e, f} : Finset ℕ), 2 ^ j = twoPowPair e f := by
    rw [Finset.sum_pair hne, twoPowPair_def]
  rw [← hsum, Nat.testBit_sum_two_pow]
  simp

/-- Any sum of two distinct powers of two below `2 ^ z` is strictly less than `2 ^ z`. -/
theorem twoPowPair_lt_two_pow {e f z : ℕ} (he : e < z) (hf : f < z) (hne : e ≠ f) :
    twoPowPair e f < 2 ^ z := by
  rcases lt_or_gt_of_ne hne with hef | hfe
  · have he1 : 2 ^ e + 2 ^ e ≤ 2 ^ f := by
      have hpow : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ, mul_two]
      exact hpow ▸ Nat.pow_le_pow_right (by decide) hef
    have hf1 : 2 ^ f + 2 ^ f ≤ 2 ^ z := by
      have hpow : 2 ^ f + 2 ^ f = 2 ^ (f + 1) := by rw [pow_succ, mul_two]
      exact hpow ▸ Nat.pow_le_pow_right (by decide) hf
    rw [twoPowPair_def]
    have hpos : 0 < 2 ^ e := Nat.two_pow_pos e
    omega
  · have hf1 : 2 ^ f + 2 ^ f ≤ 2 ^ e := by
      have hpow : 2 ^ f + 2 ^ f = 2 ^ (f + 1) := by rw [pow_succ, mul_two]
      exact hpow ▸ Nat.pow_le_pow_right (by decide) hfe
    have he1 : 2 ^ e + 2 ^ e ≤ 2 ^ z := by
      have hpow : 2 ^ e + 2 ^ e = 2 ^ (e + 1) := by rw [pow_succ, mul_two]
      exact hpow ▸ Nat.pow_le_pow_right (by decide) he
    rw [twoPowPair_def]
    have hpos : 0 < 2 ^ f := Nat.two_pow_pos f
    omega

/-- Colexicographic order characterization for ordered exponent pairs `e₁ < f₁` and `e₂ < f₂`:
`[e₁, f₁] < [e₂, f₂]` holds if and only if `f₁ < f₂` or `(f₁ = f₂ ∧ e₁ < e₂)`. -/
theorem twoPowPair_lt_twoPowPair_iff {e₁ f₁ e₂ f₂ : ℕ} (h₁ : e₁ < f₁) (h₂ : e₂ < f₂) :
    twoPowPair e₁ f₁ < twoPowPair e₂ f₂ ↔ f₁ < f₂ ∨ (f₁ = f₂ ∧ e₁ < e₂) := by
  refine ⟨?_, ?_⟩
  · intro hlt
    rcases lt_trichotomy f₁ f₂ with hf | rfl | hf
    · exact Or.inl hf
    · refine Or.inr ⟨rfl, ?_⟩
      rw [twoPowPair_def, twoPowPair_def, add_lt_add_iff_right] at hlt
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    · exfalso
      have hrev : twoPowPair e₂ f₂ < 2 ^ f₁ :=
        twoPowPair_lt_two_pow (h₂.trans hf) hf h₂.ne
      have he₁ : 0 < 2 ^ e₁ := Nat.two_pow_pos e₁
      rw [twoPowPair_def e₁ f₁] at hlt
      omega
  · rintro (hf | ⟨rfl, he⟩)
    · have hlt : twoPowPair e₁ f₁ < 2 ^ f₂ :=
        twoPowPair_lt_two_pow (h₁.trans hf) hf h₁.ne
      have he₂ : 0 < 2 ^ e₂ := Nat.two_pow_pos e₂
      rw [twoPowPair_def e₂ f₂]
      omega
    · rw [twoPowPair_def, twoPowPair_def, add_lt_add_iff_right]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) he

/-- Injectivity of `twoPowPair` on strictly ordered pairs `e₁ < f₁` and `e₂ < f₂`. -/
theorem twoPowPair_eq_twoPowPair_iff {e₁ f₁ e₂ f₂ : ℕ} (h₁ : e₁ < f₁) (h₂ : e₂ < f₂) :
    twoPowPair e₁ f₁ = twoPowPair e₂ f₂ ↔ e₁ = e₂ ∧ f₁ = f₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨he, hf⟩ ↦ by rw [he, hf]⟩
  have hset : ({e₁, f₁} : Finset ℕ) = {e₂, f₂} := by
    rw [← equivBitIndices_twoPowPair h₁.ne, heq, equivBitIndices_twoPowPair h₂.ne]
  have he₁ : e₁ = e₂ ∨ e₁ = f₂ := by
    simpa using Finset.ext_iff.mp hset e₁ |>.mp (by simp)
  have hf₁ : f₁ = e₂ ∨ f₁ = f₂ := by
    simpa using Finset.ext_iff.mp hset f₁ |>.mp (by simp)
  omega

/-! ### Computable colexicographic comparison on strictly increasing exponent lists -/

/-- Binary sum `∑_{e ∈ l} 2 ^ e` evaluated on a list of exponents `l : List ℕ`. -/
def expListSum (l : List ℕ) : ℕ :=
  (l.map (2 ^ ·)).sum

/-- Definitional expansion of `BinaryTwoUp.expListSum`. -/
theorem expListSum_def (l : List ℕ) : expListSum l = (l.map (2 ^ ·)).sum := by
  rfl

@[simp, grind =]
theorem expListSum_nil : expListSum [] = 0 := by
  rfl

@[simp, grind =]
theorem expListSum_cons (e : ℕ) (l : List ℕ) :
    expListSum (e :: l) = 2 ^ e + expListSum l := by
  simp [expListSum_def]

/-- Two-element exponent list evaluation agrees with `twoPowPair`. -/
theorem expListSum_pair (e f : ℕ) : expListSum [e, f] = twoPowPair e f := by
  simp [twoPowPair_def]

/-- Fast computable colexicographic strict comparison on strictly increasing exponent lists,
defined by comparing `l₁.reverse` and `l₂.reverse` lexicographically. -/
def expListLt (l₁ l₂ : List ℕ) : Bool :=
  List.lex l₁.reverse l₂.reverse

/-- Definitional expansion of `BinaryTwoUp.expListLt`. -/
theorem expListLt_def (l₁ l₂ : List ℕ) :
    expListLt l₁ l₂ = List.lex l₁.reverse l₂.reverse := by
  rfl

private theorem sum_map_two_pow_lt_two_pow :
    ∀ {r : List ℕ} {m : ℕ}, r.Pairwise (· > ·) → (∀ x ∈ r, x < m) →
      (r.map (2 ^ ·)).sum < 2 ^ m
  | [], _, _, _ => Nat.two_pow_pos _
  | x :: xs, m, hpair, hlt => by
    rw [List.pairwise_cons] at hpair
    have hxm : x < m := hlt x List.mem_cons_self
    have hxs : (xs.map (2 ^ ·)).sum < 2 ^ x :=
      sum_map_two_pow_lt_two_pow hpair.2 hpair.1
    have hpow : 2 ^ x + 2 ^ x ≤ 2 ^ m := by
      have h1 : 2 ^ x + 2 ^ x = 2 ^ (x + 1) := by rw [pow_succ, mul_two]
      exact h1 ▸ Nat.pow_le_pow_right (by decide) hxm
    rw [List.map_cons, List.sum_cons]
    omega

private theorem lex_eq_true_iff_sum_lt :
    ∀ {r₁ r₂ : List ℕ}, r₁.Pairwise (· > ·) → r₂.Pairwise (· > ·) →
      (List.lex r₁ r₂ = true ↔ (r₁.map (2 ^ ·)).sum < (r₂.map (2 ^ ·)).sum)
  | [], [], _, _ => by simp
  | [], b :: t₂, _, _ => by
    simp only [List.lex, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, true_iff]
    have hb : 0 < 2 ^ b := Nat.two_pow_pos b
    omega
  | a :: t₁, [], _, _ => by simp [List.lex]
  | a :: t₁, b :: t₂, h₁, h₂ => by
    have h₁' := List.pairwise_cons.mp h₁
    have h₂' := List.pairwise_cons.mp h₂
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hsum : ((a :: t₁).map (2 ^ ·)).sum < 2 ^ b :=
        sum_map_two_pow_lt_two_pow h₁ fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hab
          · exact (h₁'.1 x hxt).trans hab
      rw [List.map_cons, List.sum_cons] at hsum
      simp only [List.lex, decide_eq_true hab, Bool.true_or, List.map_cons, List.sum_cons,
        true_iff]
      omega
    · simp only [List.lex, lt_irrefl, decide_false, beq_self_eq_true, Bool.true_and, Bool.false_or,
        List.map_cons, List.sum_cons, add_lt_add_iff_left]
      exact lex_eq_true_iff_sum_lt h₁'.2 h₂'.2
    · have hsum : ((b :: t₂).map (2 ^ ·)).sum < 2 ^ a :=
        sum_map_two_pow_lt_two_pow h₂ fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hxt
          · exact hba
          · exact (h₂'.1 x hxt).trans hba
      rw [List.map_cons, List.sum_cons] at hsum
      have hne : (a == b) = false := beq_eq_false_iff_ne.mpr hba.ne'
      have hlt : decide (a < b) = false := decide_eq_false hba.not_gt
      simp only [List.lex, hlt, hne, Bool.false_and, Bool.or_self, List.map_cons, List.sum_cons,
        Bool.false_eq_true, false_iff]
      omega

/-- For strictly increasing exponent lists `l₁` and `l₂`, `expListLt l₁ l₂ = true` holds if and
only if `expListSum l₁ < expListSum l₂`. -/
theorem expListLt_eq_true_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    expListLt l₁ l₂ = true ↔ expListSum l₁ < expListSum l₂ := by
  rw [expListLt_def, lex_eq_true_iff_sum_lt (List.pairwise_reverse.mpr h₁)
    (List.pairwise_reverse.mpr h₂), List.map_reverse, List.sum_reverse, List.map_reverse,
    List.sum_reverse, ← expListSum_def, ← expListSum_def]

/-- For strictly increasing exponent lists `l₁` and `l₂`, `expListLt l₁ l₂ = false` holds if and
only if `expListSum l₂ ≤ expListSum l₁`. -/
theorem expListLt_eq_false_iff {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    expListLt l₁ l₂ = false ↔ expListSum l₂ ≤ expListSum l₁ := by
  rw [← Bool.not_eq_true, expListLt_eq_true_iff h₁ h₂, not_lt]

/-- For a strictly increasing exponent list `l`, the sorted bit-index list
`(expListSum l).bitIndices` recovers `l`. -/
theorem bitIndices_expListSum {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (expListSum l).bitIndices = l := by
  rw [expListSum_def]
  exact Nat.bitIndices_sum_map_two_pow hl.sortedLT

/-- For `e < f`, the sorted bit-index list `(twoPowPair e f).bitIndices` is `[e, f]`. -/
theorem bitIndices_twoPowPair {e f : ℕ} (hef : e < f) :
    (twoPowPair e f).bitIndices = [e, f] := by
  rw [← expListSum_pair, bitIndices_expListSum (by simp [hef])]

/-- For a strictly increasing exponent list `l`, the binary support
`Finset.equivBitIndices (expListSum l)` equals `l.toFinset`. -/
theorem equivBitIndices_expListSum {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    Finset.equivBitIndices (expListSum l) = l.toFinset := by
  rw [Finset.equivBitIndices_apply, bitIndices_expListSum hl]

/-- For a strictly increasing exponent list `l`, the binary Hamming weight
`(expListSum l).popcount` equals `l.length`. -/
theorem popcount_expListSum {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (expListSum l).popcount = l.length := by
  rw [Nat.popcount_eq_length_bitIndices, bitIndices_expListSum hl]

/-- For a strictly increasing exponent list `l`, bit `i` of `expListSum l` records membership
`i ∈ l`. -/
theorem testBit_expListSum {l : List ℕ} (hl : l.Pairwise (· < ·)) (i : ℕ) :
    (expListSum l).testBit i = decide (i ∈ l) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, ← Nat.mem_bitIndices, bitIndices_expListSum hl]

/-- Binary expansion uniqueness on strictly increasing exponent lists:
`expListSum l₁ = expListSum l₂` holds if and only if `l₁ = l₂`. -/
theorem expListSum_inj {l₁ l₂ : List ℕ}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) :
    expListSum l₁ = expListSum l₂ ↔ l₁ = l₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [← bitIndices_expListSum h₁, h, bitIndices_expListSum h₂]

/-- Three-bit comparison helper: for `a < b < c`, `[a, c] < 2 ^ a + 2 ^ b + 2 ^ c`. -/
theorem twoPowPair_lt_sum_three {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    twoPowPair a c < 2 ^ a + 2 ^ b + 2 ^ c := by
  have hac : a < c := hab.trans hbc
  have h₁ : [a, c].Pairwise (· < ·) := by simp [hac]
  have h₂ : [a, b, c].Pairwise (· < ·) := by simp [hab, hbc, hac]
  have hlex : expListLt [a, c] [a, b, c] = true := by
    simp [expListLt_def, List.lex, hab]
  have hlt := (expListLt_eq_true_iff h₁ h₂).mp hlex
  simp only [expListSum_cons, expListSum_nil, add_zero] at hlt
  rw [twoPowPair_def]
  omega

/-- Three-bit comparison helper: for `a < b < c`, `[a, c] < [b, c]`. -/
theorem twoPowPair_lt_twoPowPair_right {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    twoPowPair a c < twoPowPair b c :=
  (twoPowPair_lt_twoPowPair_iff (hab.trans hbc) hbc).mpr (Or.inr ⟨rfl, hab⟩)

end Papers.arxiv_2209_04108.BinaryTwoUp
