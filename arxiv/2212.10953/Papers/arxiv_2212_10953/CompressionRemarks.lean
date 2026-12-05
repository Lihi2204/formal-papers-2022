module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilias S. Kotsireas and Arne Winterhof,
   "Quaternary Legendre Pairs", arXiv:2212.10953 (dated 2022-12-21),
   https://arxiv.org/abs/2212.10953. Original paper copyright (c) 2022 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10953.CompressionCriteria

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Quaternary Legendre Pairs: Eligible Half-PSD Table and Section 4 Remarks

Finite table of eligible `(PSD(A, ℓ / 2), PSD(B, ℓ / 2))` pairs for `ℓ ≤ 24` and the Eisenstein,
Gaussian-integer, and `3`-compressed seed remarks of Section 4 of `arXiv:2212.10953`.

## Main declarations

1. **Eligible `(PSD(A, ℓ / 2), PSD(B, ℓ / 2))` pairs**: `existsSqLeAux`, `IsEligibleHalfPSD`,
   `isEligibleHalfPSD_def`, `isEligibleHalfPSD_iff`, `isEligibleHalfPSD_iff_bool`,
   `instDecidableIsEligibleHalfPSD`, `isEligibleHalfPSD_compress_two`,
   `isEligibleHalfPSD_compress_four`, `isEligibleHalfPSD_two_iff`,
   `isEligibleHalfPSD_four_iff`, `isEligibleHalfPSD_eight_iff`,
   `isEligibleHalfPSD_twelve_iff`, `isEligibleHalfPSD_sixteen_iff`,
   `isEligibleHalfPSD_eighteen_iff`, `isEligibleHalfPSD_twenty_iff`,
   `isEligibleHalfPSD_twentyTwo_iff`, `isEligibleHalfPSD_twentyFour_iff`.
2. **Eisenstein, Gaussian-integer, and `3`-compressed seed criteria (Remarks 1–3)**:
   `norm_sq_add_mul_exp_two_pi_div_three`,
   `not_prime_mod_three_eq_two_dvd_sqfreeCore_eisenstein`,
   `not_prime_mod_three_eq_two_dvd_squarefreePart_eisenstein`,
   `dftPos_compress_three_of_sub_eq_intCast`, `psd_compress_three_of_sub_eq_intCast`,
   `psd_compress_six_one_of_sub_eq_intCast`,
   `psd_compress_three_and_six_of_intCast_entries`,
   `psd_compress_three_and_six_of_im_eq_zero`,
   `dftPos_compress_three_mem_gaussianInt_of_eq`, `psd_compress_three_of_eq`,
   `dftPos_compress_six_mem_gaussianInt_of_sum_eq`, `psd_compress_six_of_sum_eq`,
   `dftPos_compress_three_seed`, `dftPos_compress_three_seed_eq_mul_I_sqrt`,
   `psd_compress_three_seed`, `compress_three_seed_bounds`,
   `compress_three_seed_norm_sq_le`, `compress_three_seed_six_dvd`.

## Source correspondence

- `main.tex` (`arXiv:2212.10953`, Section 4, lines 439–547):
  - Lines 439–458: `IsEligibleHalfPSD`, `isEligibleHalfPSD_two_iff`, ...,
    `isEligibleHalfPSD_twentyFour_iff`.
  - Lines 503–515: `norm_sq_add_mul_exp_two_pi_div_three`,
    `not_prime_mod_three_eq_two_dvd_sqfreeCore_eisenstein`,
    `psd_compress_three_of_sub_eq_intCast`, `psd_compress_six_one_of_sub_eq_intCast`,
    `psd_compress_three_and_six_of_im_eq_zero`.
  - Lines 531–536: `dftPos_compress_three_mem_gaussianInt_of_eq`,
    `psd_compress_three_of_eq`, `dftPos_compress_six_mem_gaussianInt_of_sum_eq`,
    `psd_compress_six_of_sum_eq`.
  - Lines 538–546: `dftPos_compress_three_seed`,
    `dftPos_compress_three_seed_eq_mul_I_sqrt`, `psd_compress_three_seed`,
    `compress_three_seed_bounds`, `compress_three_seed_norm_sq_le`,
    `compress_three_seed_six_dvd`.

## Formalization notes

- `main.tex` (`arXiv:2212.10953`), line 532: states that if
  `a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)`, then `PSD(A_6, 1)` (omitting "the square-free part
  of") is not divisible by a prime `p ≡ 3 (mod 4)`. `PSD(A_6, 1)` itself can be divisible by such
  primes (`0` in the `ℓ = 24` example is divisible by every prime); its square-free core
  `Nat.sqfreeCore` has no prime factor `q ≡ 3 (mod 4)`.
-/

public section

namespace Papers.arxiv_2212_10953

open PaperLib ZMod
open scoped BigOperators ComplexConjugate

/-! ### Eligible `(PSD(A, ℓ / 2), PSD(B, ℓ / 2))` Pairs Table -/

section EligibleTable

/-- Structurally recursive boolean search checking whether `∃ j ≥ k, j < k + fuel ∧ j ^ 2 ≤ n ∧
f j = true`. -/
@[expose] def existsSqLeAux (f : ℕ → Bool) (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, k =>
    if k * k ≤ n then f k || existsSqLeAux f n fuel (k + 1) else false

private lemma existsSqLeAux_eq_true (f : ℕ → Bool) (n fuel k : ℕ) :
    existsSqLeAux f n fuel k = true ↔
      ∃ j : ℕ, k ≤ j ∧ j < k + fuel ∧ j * j ≤ n ∧ f j = true := by
  induction fuel generalizing k with
  | zero => simp only [existsSqLeAux, Bool.false_eq_true, Nat.add_zero, false_iff]
            rintro ⟨j, hj1, hj2, _⟩; omega
  | succ fuel ih =>
    rw [existsSqLeAux]; split_ifs with hle
    · rw [Bool.or_eq_true, ih (k + 1)]
      refine ⟨?_, ?_⟩
      · rintro (hk | ⟨j, hj1, hj2, hjsq, hfj⟩)
        · exact ⟨k, le_rfl, by omega, hle, hk⟩
        · exact ⟨j, by omega, by omega, hjsq, hfj⟩
      · rintro ⟨j, hj1, hj2, hjsq, hfj⟩
        rcases eq_or_lt_of_le hj1 with rfl | hlt
        · exact Or.inl hfj
        · exact Or.inr ⟨j, hlt, by omega, hjsq, hfj⟩
    · simp only [false_iff, not_exists, not_and]
      intro j hj1 _ hjsq; have hsq : k * k ≤ j * j := Nat.mul_le_mul hj1 hj1; omega

/-- Eligibility predicate for a pair `(nA, nB)` to occur as `(PSD(A, ℓ / 2), PSD(B, ℓ / 2))` (or
`(PSD(A, ℓ / 4), PSD(B, ℓ / 4))` when `4 ∣ ℓ`) of a balanced quaternary Legendre pair of length
`ℓ`. -/
@[expose] def IsEligibleHalfPSD (ℓ nA nB : ℕ) : Prop :=
  nA + nB = 2 * ℓ + 2 ∧ nB % 8 = 2 ∧
    (∃ x y : ℕ, nB = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA = u ^ 2 + v ^ 2)

/-- Definitional equality for `IsEligibleHalfPSD`. -/
theorem isEligibleHalfPSD_def (ℓ nA nB : ℕ) :
    IsEligibleHalfPSD ℓ nA nB =
      (nA + nB = 2 * ℓ + 2 ∧ nB % 8 = 2 ∧
        (∃ x y : ℕ, nB = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA = u ^ 2 + v ^ 2)) := rfl

/-- Characterization of `IsEligibleHalfPSD`. -/
theorem isEligibleHalfPSD_iff (ℓ nA nB : ℕ) :
    IsEligibleHalfPSD ℓ nA nB ↔
      nA + nB = 2 * ℓ + 2 ∧ nB % 8 = 2 ∧
        (∃ x y : ℕ, nB = x ^ 2 + y ^ 2) ∧ (∃ u v : ℕ, nA = u ^ 2 + v ^ 2) := Iff.rfl

/-- Boolean equivalence for `IsEligibleHalfPSD` via bounded search `existsSqLeAux`. -/
theorem isEligibleHalfPSD_iff_bool (ℓ nA nB : ℕ) :
    IsEligibleHalfPSD ℓ nA nB ↔
      ((nA + nB == 2 * ℓ + 2) && (nB % 8 == 2) &&
        existsSqLeAux (fun x ↦ existsSqLeAux (fun y ↦ x ^ 2 + y ^ 2 == nB) nB (nB + 1) 0)
          nB (nB + 1) 0 &&
        existsSqLeAux (fun u ↦ existsSqLeAux (fun v ↦ u ^ 2 + v ^ 2 == nA) nA (nA + 1) 0)
          nA (nA + 1) 0) = true := by
  have hsq (n : ℕ) : (∃ x y : ℕ, n = x ^ 2 + y ^ 2) ↔
      existsSqLeAux (fun x ↦ existsSqLeAux (fun y ↦ x ^ 2 + y ^ 2 == n) n (n + 1) 0)
        n (n + 1) 0 = true := by
    rw [existsSqLeAux_eq_true]
    constructor
    · rintro ⟨x, y, hxy⟩
      have hxle : x ≤ n := by nlinarith
      have hyle : y ≤ n := by nlinarith
      refine ⟨x, Nat.zero_le x, by omega, by rw [← sq]; omega, ?_⟩
      rw [existsSqLeAux_eq_true]
      exact ⟨y, Nat.zero_le y, by omega, by rw [← sq]; omega, by simp [hxy]⟩
    · rintro ⟨x, _, _, _, hy⟩
      rw [existsSqLeAux_eq_true] at hy
      obtain ⟨y, _, _, _, heq⟩ := hy; exact ⟨x, y, (beq_iff_eq.mp heq).symm⟩
  simp only [isEligibleHalfPSD_iff, Bool.and_eq_true, beq_iff_eq, hsq nB, hsq nA, and_assoc]

/-- Decidability instance for `IsEligibleHalfPSD`. -/
instance instDecidableIsEligibleHalfPSD (ℓ nA nB : ℕ) :
    Decidable (IsEligibleHalfPSD ℓ nA nB) :=
  decidable_of_iff' _ (isEligibleHalfPSD_iff_bool ℓ nA nB)

/-- Every quaternary Legendre pair of even length `2 ∣ ℓ` with `∑ B = 1 + i` produces an eligible
`IsEligibleHalfPSD` pair at `(PSD(A_2, 1), PSD(B_2, 1))`. -/
theorem isEligibleHalfPSD_compress_two {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B)
    (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h2 : 2 ∣ ℓ) :
    ∃ nA nB : ℕ, psd (compress h2 A) 1 = (nA : ℝ) ∧ psd (compress h2 B) 1 = (nB : ℝ) ∧
      IsEligibleHalfPSD ℓ nA nB :=
  let ⟨nB, nA, hnB, hnA, _, hsum, hmod8, hsqB, hsqA⟩ :=
    psd_compress_two_eq_natCast hA hB hAB hsumB h2
  ⟨nA, nB, hnA, hnB, hsum, hmod8, hsqB, hsqA⟩

/-- Every quaternary Legendre pair of length `4 ∣ ℓ` with `∑ B = 1 + i` produces an eligible
`IsEligibleHalfPSD` pair at `(PSD(A_4, 1), PSD(B_4, 1))`. -/
theorem isEligibleHalfPSD_compress_four {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B)
    (hsumB : ∑ j : ZMod ℓ, B j = 1 + Complex.I) (h4 : 4 ∣ ℓ) :
    ∃ nA nB : ℕ, psd (compress h4 A) 1 = (nA : ℝ) ∧ psd (compress h4 B) 1 = (nB : ℝ) ∧
      IsEligibleHalfPSD ℓ nA nB :=
  let ⟨nB, nA, hnB, hnA, _, hsum, hmod8, hsqB, hsqA⟩ :=
    psd_compress_four_eq_natCast hA hB hAB hsumB h4
  ⟨nA, nB, hnA, hnB, hsum, hmod8, hsqB, hsqA⟩

private lemma isEligibleHalfPSD_iff_mem_filter {ℓ nA nB : ℕ} {S : Finset (ℕ × ℕ)}
    (hfilt : ((Finset.range (2 * ℓ + 3)).filter
      (fun b ↦ IsEligibleHalfPSD ℓ (2 * ℓ + 2 - b) b)).image
      (fun b ↦ (2 * ℓ + 2 - b, b)) = S) :
    IsEligibleHalfPSD ℓ nA nB ↔ (nA, nB) ∈ S := by
  constructor
  · intro h
    have hsum : nA + nB = 2 * ℓ + 2 := h.1
    have hnA : nA = 2 * ℓ + 2 - nB := by omega
    rw [← hfilt, Finset.mem_image]
    exact ⟨nB, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnA ▸ h⟩, by rw [← hnA]⟩
  · intro h; rw [← hfilt, Finset.mem_image] at h
    obtain ⟨b, hb, heq⟩ := h; rw [Finset.mem_filter] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hb.2

/-- Exact eligible `(PSD(A, 1), PSD(B, 1))` pairs for `ℓ = 2`: only `(4, 2)`. -/
theorem isEligibleHalfPSD_two_iff (nA nB : ℕ) : IsEligibleHalfPSD 2 nA nB ↔ nA = 4 ∧ nB = 2 := by
  simpa using isEligibleHalfPSD_iff_mem_filter (S := {(4, 2)}) (by decide)

/-- Exact eligible `(PSD(A, 2), PSD(B, 2))` pairs for `ℓ = 4`: `(0, 10)` or `(8, 2)`. -/
theorem isEligibleHalfPSD_four_iff (nA nB : ℕ) :
    IsEligibleHalfPSD 4 nA nB ↔ (nA = 0 ∧ nB = 10) ∨ (nA = 8 ∧ nB = 2) := by
  simpa [or_comm] using isEligibleHalfPSD_iff_mem_filter (S := {(8, 2), (0, 10)}) (by decide)

/-- Exact eligible `(PSD(A, 4), PSD(B, 4))` pairs for `ℓ = 8`: `(0, 18)`, `(8, 10)`, or
`(16, 2)`. -/
theorem isEligibleHalfPSD_eight_iff (nA nB : ℕ) :
    IsEligibleHalfPSD 8 nA nB ↔
      (nA = 0 ∧ nB = 18) ∨ (nA = 8 ∧ nB = 10) ∨ (nA = 16 ∧ nB = 2) := by
  simpa [or_assoc, or_left_comm, or_comm] using
    isEligibleHalfPSD_iff_mem_filter (S := {(16, 2), (8, 10), (0, 18)}) (by decide)

/-- Exact eligible `(PSD(A, 6), PSD(B, 6))` pairs for `ℓ = 12`: `(0, 26)`, `(8, 18)`, or
`(16, 10)`. -/
theorem isEligibleHalfPSD_twelve_iff (nA nB : ℕ) :
    IsEligibleHalfPSD 12 nA nB ↔
      (nA = 0 ∧ nB = 26) ∨ (nA = 8 ∧ nB = 18) ∨ (nA = 16 ∧ nB = 10) := by
  simpa [or_assoc, or_left_comm, or_comm] using
    isEligibleHalfPSD_iff_mem_filter (S := {(16, 10), (8, 18), (0, 26)}) (by decide)

/-- Exact eligible `(PSD(A, 8), PSD(B, 8))` pairs for `ℓ = 16`: `(0, 34)`, `(8, 26)`,
`(16, 18)`, or `(32, 2)`. -/
theorem isEligibleHalfPSD_sixteen_iff (nA nB : ℕ) :
    IsEligibleHalfPSD 16 nA nB ↔
      (nA = 0 ∧ nB = 34) ∨ (nA = 8 ∧ nB = 26) ∨
        (nA = 16 ∧ nB = 18) ∨ (nA = 32 ∧ nB = 2) := by
  simpa [or_assoc, or_left_comm, or_comm] using
    isEligibleHalfPSD_iff_mem_filter (S := {(32, 2), (16, 18), (8, 26), (0, 34)}) (by decide)

/-- Exact eligible `(PSD(A, 9), PSD(B, 9))` pairs for `ℓ = 18`: `(4, 34)`, `(20, 18)`, or
`(36, 2)`. -/
theorem isEligibleHalfPSD_eighteen_iff (nA nB : ℕ) :
    IsEligibleHalfPSD 18 nA nB ↔
      (nA = 4 ∧ nB = 34) ∨ (nA = 20 ∧ nB = 18) ∨ (nA = 36 ∧ nB = 2) := by
  simpa [or_assoc, or_left_comm, or_comm] using
    isEligibleHalfPSD_iff_mem_filter (S := {(36, 2), (20, 18), (4, 34)}) (by decide)

/-- Exact eligible `(PSD(A, 10), PSD(B, 10))` pairs for `ℓ = 20`: `(8, 34)`, `(16, 26)`,
`(32, 10)`, or `(40, 2)`. -/
theorem isEligibleHalfPSD_twenty_iff (nA nB : ℕ) :
    IsEligibleHalfPSD 20 nA nB ↔
      (nA = 8 ∧ nB = 34) ∨ (nA = 16 ∧ nB = 26) ∨
        (nA = 32 ∧ nB = 10) ∨ (nA = 40 ∧ nB = 2) := by
  simpa [or_assoc, or_left_comm, or_comm] using
    isEligibleHalfPSD_iff_mem_filter (S := {(40, 2), (32, 10), (16, 26), (8, 34)}) (by decide)

/-- Exact eligible `(PSD(A, 11), PSD(B, 11))` pairs for `ℓ = 22`: `(20, 26)` or `(36, 10)`. -/
theorem isEligibleHalfPSD_twentyTwo_iff (nA nB : ℕ) :
    IsEligibleHalfPSD 22 nA nB ↔ (nA = 20 ∧ nB = 26) ∨ (nA = 36 ∧ nB = 10) := by
  simpa [or_comm] using isEligibleHalfPSD_iff_mem_filter (S := {(36, 10), (20, 26)}) (by decide)

/-- Exact eligible `(PSD(A, 12), PSD(B, 12))` pairs for `ℓ = 24`: `(0, 50)`, `(16, 34)`,
`(32, 18)`, or `(40, 10)`. -/
theorem isEligibleHalfPSD_twentyFour_iff (nA nB : ℕ) :
    IsEligibleHalfPSD 24 nA nB ↔
      (nA = 0 ∧ nB = 50) ∨ (nA = 16 ∧ nB = 34) ∨
        (nA = 32 ∧ nB = 18) ∨ (nA = 40 ∧ nB = 10) := by
  simpa [or_assoc, or_left_comm, or_comm] using
    isEligibleHalfPSD_iff_mem_filter (S := {(40, 10), (32, 18), (16, 34), (0, 50)}) (by decide)

end EligibleTable

/-! ### Root-of-Unity Evaluations and Helpers (`3` and `6`) -/

section RootHelpers

private lemma compress_eq_gaussianInt {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (j : ZMod k) :
    ∃ g : GaussianInt, compress hk A j = (g : ℂ) :=
  (compress_exists_gaussianInt_of_isQuaternarySeq hk hA j).imp fun _ h ↦ h.1

private lemma psd_eq_natAbs_norm_of_dftPos_eq_gaussianInt {ℓ : ℕ} [NeZero ℓ] {A : ZMod ℓ → ℂ}
    {g : GaussianInt} (hg : dftPos A 1 = (g : ℂ)) :
    psd A 1 = (g.norm.natAbs : ℝ) ∧ g.norm.natAbs = g.re.natAbs ^ 2 + g.im.natAbs ^ 2 := by
  refine ⟨?_, by rw [GaussianInt.natAbs_norm_eq, sq, sq]⟩
  have hn : (g.norm.natAbs : ℝ) = (g.norm : ℝ) := by
    rw [← Int.cast_natCast, GaussianInt.abs_natCast_norm]
  rw [psd_def, hg, ← Complex.normSq_eq_norm_sq, ← GaussianInt.intCast_real_norm, hn]

private lemma half_cast_ne_zero {ℓ k : ℕ} [NeZero ℓ] (hk : k ∣ ℓ) (hk2 : 2 ≤ k) :
    ((ℓ / k : ℕ) : ZMod ℓ) ≠ 0 := by
  intro h0
  have hpos : 0 < ℓ := NeZero.pos ℓ
  have hdiv_pos : 0 < ℓ / k := Nat.div_pos (Nat.le_of_dvd hpos hk) (by omega)
  have hdiv_lt : ℓ / k < ℓ := Nat.div_lt_self hpos (by omega)
  have hv := congrArg ZMod.val h0
  rw [val_natCast_of_lt hdiv_lt, val_zero] at hv; omega

private lemma sum_zmod_three (f : ZMod 3 → ℂ) : ∑ j : ZMod 3, f j = f 0 + f 1 + f 2 := by
  rw [← (finEquiv 3).toEquiv.sum_comp f, Fin.sum_univ_three]; rfl

private lemma sum_zmod_six (f : ZMod 6 → ℂ) :
    ∑ j : ZMod 6, f j = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [← (finEquiv 6).toEquiv.sum_comp f, Fin.sum_univ_six]; rfl

private lemma stdAddChar_three_one :
    stdAddChar (1 : ZMod 3) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl, stdAddChar_coe]; push_cast; ring_nf

private lemma stdAddChar_three_two :
    stdAddChar (2 : ZMod 3) = (stdAddChar (1 : ZMod 3)) ^ 2 := by
  rw [show (2 : ZMod 3) = 2 • (1 : ZMod 3) by decide, AddChar.map_nsmul_eq_pow]

private lemma one_add_stdAddChar_three_add_sq :
    1 + stdAddChar (1 : ZMod 3) + (stdAddChar (1 : ZMod 3)) ^ 2 = 0 := by
  have hsum := AddChar.sum_eq_zero_of_ne_one
    (isPrimitive_stdAddChar 3 (by decide : (1 : ZMod 3) ≠ 0))
  rw [sum_zmod_three] at hsum
  simpa [AddChar.mulShift_apply, one_mul, AddChar.map_zero_eq_one,
    show (1 : ZMod 3) * 2 = 2 by decide, stdAddChar_three_two] using hsum

private lemma star_stdAddChar_three_one :
    star (stdAddChar (1 : ZMod 3)) = (stdAddChar (1 : ZMod 3)) ^ 2 := by
  have hnorm : ‖stdAddChar (1 : ZMod 3)‖ = 1 := (stdAddChar (N := 3)).norm_apply 1
  have hmul : stdAddChar (1 : ZMod 3) * star (stdAddChar (1 : ZMod 3)) = 1 := by
    simpa [Complex.normSq_eq_norm_sq, hnorm] using Complex.mul_conj (stdAddChar (1 : ZMod 3))
  have hmul' : stdAddChar (1 : ZMod 3) * (stdAddChar (1 : ZMod 3)) ^ 2 = 1 := by
    rw [← stdAddChar_three_two, ← AddChar.map_add_eq_mul, show (1 : ZMod 3) + 2 = 0 by decide,
      AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (fun h0 ↦ by simp [h0] at hmul) (hmul.trans hmul'.symm)

private lemma stdAddChar_three_sub_sq :
    stdAddChar (1 : ZMod 3) - stdAddChar (2 : ZMod 3) = Complex.I * Real.sqrt 3 := by
  rw [stdAddChar_three_two, ← star_stdAddChar_three_one]
  have hdiff : ∀ z : ℂ, z - star z = 2 * Complex.I * (z.im : ℂ) := fun z ↦ by
    apply Complex.ext <;> [simp; (simp; ring)]
  rw [hdiff, stdAddChar_three_one, show 2 * (Real.pi : ℂ) * Complex.I / 3 =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]
  push_cast; ring

private lemma stdAddChar_six_pow (n : ℕ) :
    stdAddChar (n : ZMod 6) = (stdAddChar (1 : ZMod 6)) ^ n := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma stdAddChar_six_two : stdAddChar (2 : ZMod 6) = stdAddChar (1 : ZMod 3) := by
  rw [show (2 : ZMod 6) = ((2 : ℤ) : ZMod 6) from rfl,
    show (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) from rfl, stdAddChar_coe, stdAddChar_coe]
  congr 1; push_cast; ring

private lemma stdAddChar_six_three : stdAddChar (3 : ZMod 6) = -1 := by
  rw [show (3 : ZMod 6) = ((3 : ℤ) : ZMod 6) from rfl, stdAddChar_coe,
    show 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℤ) : ℂ) / ((6 : ℕ) : ℂ) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma stdAddChar_six_one_eq : stdAddChar (1 : ZMod 6) = 1 + stdAddChar (1 : ZMod 3) := by
  set ξ3 : ℂ := stdAddChar (1 : ZMod 3)
  set ξ6 : ℂ := stdAddChar (1 : ZMod 6)
  have h6 : ξ6 ^ 2 = ξ3 := by
    change (stdAddChar (1 : ZMod 6)) ^ 2 = stdAddChar (1 : ZMod 3)
    rw [← stdAddChar_six_pow 2, show ((2 : ℕ) : ZMod 6) = (2 : ZMod 6) from rfl, stdAddChar_six_two]
  have hcube : ξ6 ^ 3 = -1 := by
    change (stdAddChar (1 : ZMod 6)) ^ 3 = -1
    rw [← stdAddChar_six_pow 3, show ((3 : ℕ) : ZMod 6) = (3 : ZMod 6) from rfl,
      stdAddChar_six_three]
  have hzero : 1 + ξ3 + ξ3 ^ 2 = 0 := one_add_stdAddChar_three_add_sq
  have hsq : ξ3 ^ 2 = -ξ6 := by
    rw [← h6, ← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, hcube, neg_one_mul]
  linear_combination -hzero + hsq

end RootHelpers

/-! ### Section 4 Remarks 1, 2, and 3 -/

section Remarks

/-! #### Remark 1: Eisenstein Norm Criteria for `3 ∣ ℓ` and `6 ∣ ℓ` -/

/-- Squared modulus of an Eisenstein integer `a + b * exp(2 * π * i / 3)`:
`‖a + b * exp(2 * π * i / 3)‖ ^ 2 = a ^ 2 - a * b + b ^ 2`. -/
theorem norm_sq_add_mul_exp_two_pi_div_three (a b : ℤ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)‖ ^ 2 =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  set ζ : ℂ := stdAddChar (1 : ZMod 3)
  have hnorm_ζ : ζ * star ζ = 1 := by
    have h := Complex.mul_conj ζ
    rw [Complex.normSq_eq_norm_sq, show ‖ζ‖ = 1 from (stdAddChar (N := 3)).norm_apply 1] at h
    simpa using h
  have hadd_conj : ζ + star ζ = -1 := by
    rw [star_stdAddChar_three_one]; linear_combination one_add_stdAddChar_three_add_sq
  have hcplx : ((‖(a : ℂ) + (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3)‖ ^ 2 : ℝ) : ℂ) =
      (((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) : ℂ) := by
    rw [← stdAddChar_three_one, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
    simp only [star_add, star_mul', Complex.star_def, map_intCast, Complex.ofReal_intCast]
    rw [← Complex.star_def]; push_cast
    linear_combination (a : ℂ) * (b : ℂ) * hadd_conj + (b : ℂ) ^ 2 * hnorm_ζ
  exact Complex.ofReal_injective hcplx

private lemma dvd_and_dvd_of_dvd_eisenstein_norm {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2)
    {a b : ℤ} (hdvd : (q : ℤ) ∣ a ^ 2 - a * b + b ^ 2) : (q : ℤ) ∣ a ∧ (q : ℤ) ∣ b := by
  rcases eq_or_ne q 2 with rfl | hq2
  · have hmod : (a : ZMod 2) ^ 2 - (a : ZMod 2) * (b : ZMod 2) + (b : ZMod 2) ^ 2 = 0 := by
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 - a * b + b ^ 2) 2).mpr hdvd
      push_cast at hz; exact hz
    have hkey : ∀ x y : ZMod 2, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
    obtain ⟨ha0, hb0⟩ := hkey _ _ hmod
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha0,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb0⟩
  · have : Fact q.Prime := ⟨hq⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hq_odd : q % 2 = 1 := (Nat.Prime.eq_two_or_odd hq).resolve_left hq2
    have hleg_neg3 : legendreSym q (-3) = -1 := by
      rw [show (-3 : ℤ) = (-1) * ((3 : ℕ) : ℤ) by norm_num, legendreSym.mul,
        legendreSym.at_neg_one hq2, legendreSym.quadratic_reciprocity' (by decide : 3 ≠ 2) hq2,
        ZMod.χ₄_eq_neg_one_pow hq_odd, show 3 / 2 = 1 by norm_num, one_mul]
      have hsq : ((-1 : ℤ) ^ (q / 2)) * ((-1 : ℤ) ^ (q / 2)) = 1 := by
        rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hleg3 : legendreSym 3 (q : ℤ) = -1 := by
        rw [legendreSym.mod, show (q : ℤ) % ((3 : ℕ) : ℤ) = 2 by omega,
          legendreSym.at_two (p := 3) (by decide)]
        decide
      rw [← mul_assoc, hsq, one_mul, hleg3]
    have hdvd4 : (q : ℤ) ∣ (2 * a - b) ^ 2 - (-3 : ℤ) * b ^ 2 := by
      rw [show (2 * a - b) ^ 2 - (-3 : ℤ) * b ^ 2 = 4 * (a ^ 2 - a * b + b ^ 2) by ring]
      exact dvd_mul_of_dvd_right hdvd 4
    obtain ⟨h2ab, hb⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg_neg3 hdvd4
    have hcop : IsCoprime (q : ℤ) 2 := ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).isCoprime
    exact ⟨hcop.dvd_of_dvd_mul_left (by simpa [sub_add_cancel] using dvd_add h2ab hb), hb⟩

private lemma eisenstein_norm_nonneg (a b : ℤ) : 0 ≤ a ^ 2 - a * b + b ^ 2 := by
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

private lemma not_dvd_sqfreeCore_eisenstein_aux (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 2) :
    ∀ n : ℕ, ∀ a b : ℤ, n = (a ^ 2 - a * b + b ^ 2).natAbs → ¬ q ∣ Nat.sqfreeCore n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hn hqdvd
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.sqfreeCore_zero] at hqdvd; exact hq.not_dvd_one hqdvd
    · have hqdvd_n : q ∣ n := hqdvd.trans ⟨(Nat.sqfreeRoot n) ^ 2, by
        rw [mul_comm, Nat.sqfreeRoot_sq_mul_sqfreeCore]⟩
      have hqdvd_int : (q : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := by
        rw [← Int.ofNat_natAbs_of_nonneg (eisenstein_norm_nonneg a b), ← hn]
        exact_mod_cast hqdvd_n
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := dvd_and_dvd_of_dvd_eisenstein_norm hq hq3 hqdvd_int
      set m := (a' ^ 2 - a' * b' + b' ^ 2).natAbs
      have hqsq : n = q ^ 2 * m := by
        have heq : a ^ 2 - a * b + b ^ 2 = (q : ℤ) ^ 2 * (a' ^ 2 - a' * b' + b' ^ 2) := by
          rw [ha', hb']; ring
        rw [hn, heq, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hn0 (by rw [hqsq, hm0, mul_zero])
      have hm_lt : m < n := by
        rw [hqsq]; exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hq.one_lt two_ne_zero)
      have hcore : Nat.sqfreeCore n = Nat.sqfreeCore m := Nat.sqfreeCore_eq_of_sq_mul_squarefree
        (Nat.squarefree_sqfreeCore m) (Nat.mul_pos hq.pos (Nat.sqfreeRoot_pos hm_pos))
        (by rw [hqsq, mul_pow, mul_assoc, Nat.sqfreeRoot_sq_mul_sqfreeCore])
      rw [hcore] at hqdvd; exact ih m hm_lt a' b' rfl hqdvd

/-- No prime `q ≡ 2 (mod 3)` divides `Nat.sqfreeCore (a ^ 2 - a * b + b ^ 2).natAbs`. -/
theorem not_prime_mod_three_eq_two_dvd_sqfreeCore_eisenstein (a b : ℤ) {q : ℕ}
    (hq : q.Prime) (hq3 : q % 3 = 2) :
    ¬ q ∣ Nat.sqfreeCore (a ^ 2 - a * b + b ^ 2).natAbs :=
  not_dvd_sqfreeCore_eisenstein_aux q hq hq3 _ a b rfl

/-- Rational `Rat.squarefreePart` form of `not_prime_mod_three_eq_two_dvd_sqfreeCore_eisenstein`
for `(a, b) ≠ (0, 0)`. -/
theorem not_prime_mod_three_eq_two_dvd_squarefreePart_eisenstein {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0)
    {q : ℕ} (hq : q.Prime) (hq3 : q % 3 = 2) :
    ¬ (q : ℤ) ∣ ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℚ).squarefreePart := by
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  have hneZ : a ^ 2 - a * b + b ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at h4
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    subst hb
    have ha : a = 0 := by nlinarith [sq_nonneg (2 * a)]
    exact hne.elim (fun h ↦ h ha) (fun h ↦ h rfl)
  have hn0 : (a ^ 2 - a * b + b ^ 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hneZ
  have hcast : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℚ) =
      (((a ^ 2 - a * b + b ^ 2).natAbs : ℕ) : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ), Int.natAbs_of_nonneg (eisenstein_norm_nonneg a b)]
  rw [hcast, Nat.rat_squarefreePart_natCast hn0, Int.ofNat_dvd]
  exact not_prime_mod_three_eq_two_dvd_sqfreeCore_eisenstein a b hq hq3

/-- DFT of a `3`-compressed sequence in terms of `a_0^(3) - a_2^(3)` and `a_1^(3) - a_2^(3)`. -/
theorem dftPos_compress_three_of_sub_eq_intCast {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ)
    {A : ZMod ℓ → ℂ} {a b : ℤ} (h0 : compress h3 A 0 - compress h3 A 2 = (a : ℂ))
    (h1 : compress h3 A 1 - compress h3 A 2 = (b : ℂ)) :
    dftPos (compress h3 A) 1 = (a : ℂ) + (b : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [dftPos_def, sum_zmod_three, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_one, mul_one,
    stdAddChar_three_two]
  have hsq : (stdAddChar (1 : ZMod 3)) ^ 2 = -1 - stdAddChar (1 : ZMod 3) := by
    linear_combination one_add_stdAddChar_three_add_sq
  rw [hsq, ← stdAddChar_three_one, ← h0, ← h1]; ring

/-- When `3 ∣ ℓ` and `compress h3 A 0 - compress h3 A 2`, `compress h3 A 1 - compress h3 A 2` are
integers `a, b : ℤ`, `PSD(A_3, 1) = a ^ 2 - a * b + b ^ 2` is a natural number whose square-free
core has no prime factor `q ≡ 2 (mod 3)`. -/
theorem psd_compress_three_of_sub_eq_intCast {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ)
    {A : ZMod ℓ → ℂ} {a b : ℤ} (h0 : compress h3 A 0 - compress h3 A 2 = (a : ℂ))
    (h1 : compress h3 A 1 - compress h3 A 2 = (b : ℂ)) :
    psd (compress h3 A) 1 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) ∧
      ∃ n : ℕ, psd A ((ℓ / 3 : ℕ) : ZMod ℓ) = (n : ℝ) ∧
        psd (compress h3 A) 1 = (n : ℝ) ∧ n = (a ^ 2 - a * b + b ^ 2).natAbs ∧
        ∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ Nat.sqfreeCore n := by
  have hpsd : psd (compress h3 A) 1 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
    rw [psd_def, dftPos_compress_three_of_sub_eq_intCast h3 h0 h1,
      norm_sq_add_mul_exp_two_pi_div_three]
  have hnat : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) =
      (((a ^ 2 - a * b + b ^ 2).natAbs : ℕ) : ℝ) := by
    rw [← Int.cast_natCast (R := ℝ), Int.natAbs_of_nonneg (eisenstein_norm_nonneg a b)]
  have hpsd_A : psd A ((ℓ / 3 : ℕ) : ZMod ℓ) = psd (compress h3 A) 1 := by
    simpa only [Nat.cast_one, one_mul] using (psd_compress h3 A 1).symm
  exact ⟨hpsd, (a ^ 2 - a * b + b ^ 2).natAbs, hpsd_A.trans (hpsd.trans hnat),
    hpsd.trans hnat, rfl,
    fun q hq hq3 ↦ not_prime_mod_three_eq_two_dvd_sqfreeCore_eisenstein a b hq hq3⟩

private lemma dftPos_compress_six_eq {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    dftPos (compress h6 A) 1 =
      (compress h6 A 0 - compress h6 A 3 + compress h6 A 1 - compress h6 A 4) +
        (compress h6 A 1 + compress h6 A 2 - compress h6 A 4 - compress h6 A 5) *
          stdAddChar (1 : ZMod 3) := by
  rw [dftPos_def, sum_zmod_six, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_one, mul_one,
    mul_one, mul_one, mul_one]
  have h6_1 : stdAddChar (1 : ZMod 6) = 1 + stdAddChar (1 : ZMod 3) := stdAddChar_six_one_eq
  have h6_2 : stdAddChar (2 : ZMod 6) = stdAddChar (1 : ZMod 3) := stdAddChar_six_two
  have h6_3 : stdAddChar (3 : ZMod 6) = -1 := stdAddChar_six_three
  have h6_4 : stdAddChar (4 : ZMod 6) = -(1 + stdAddChar (1 : ZMod 3)) := by
    rw [show (4 : ZMod 6) = 3 + 1 by decide, AddChar.map_add_eq_mul, h6_3, h6_1, neg_one_mul]
  have h6_5 : stdAddChar (5 : ZMod 6) = -stdAddChar (1 : ZMod 3) := by
    rw [show (5 : ZMod 6) = 3 + 2 by decide, AddChar.map_add_eq_mul, h6_3, h6_2, neg_one_mul]
  rw [h6_1, h6_2, h6_3, h6_4, h6_5]; ring

private lemma dftPos_compress_six_one_mul_exp {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    stdAddChar (2 : ZMod 6) * dftPos (compress h6 A) 1 =
      (compress h6 A 4 - compress h6 A 1 + compress h6 A 5 - compress h6 A 2) +
        (compress h6 A 0 - compress h6 A 3 + compress h6 A 5 - compress h6 A 2) *
          Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [dftPos_compress_six_eq h6 A, stdAddChar_six_two, ← stdAddChar_three_one]
  have hsq : (stdAddChar (1 : ZMod 3)) ^ 2 = -1 - stdAddChar (1 : ZMod 3) := by
    linear_combination one_add_stdAddChar_three_add_sq
  linear_combination (compress h6 A 1 + compress h6 A 2 - compress h6 A 4 - compress h6 A 5) * hsq

/-- When `6 ∣ ℓ` and `a_0 - a_3 + a_5 - a_2`, `a_4 - a_1 + a_5 - a_2` are integers `a, b : ℤ`,
`PSD(A, ℓ / 6) = PSD(A_6, 1) = a ^ 2 - a * b + b ^ 2` is a natural number whose square-free core
has no prime factor `q ≡ 2 (mod 3)`. -/
theorem psd_compress_six_one_of_sub_eq_intCast {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ)
    {A : ZMod ℓ → ℂ} {a b : ℤ}
    (h0 : compress h6 A 0 - compress h6 A 3 + compress h6 A 5 - compress h6 A 2 = (a : ℂ))
    (h1 : compress h6 A 4 - compress h6 A 1 + compress h6 A 5 - compress h6 A 2 = (b : ℂ)) :
    psd (compress h6 A) 1 = ((b ^ 2 - b * a + a ^ 2 : ℤ) : ℝ) ∧
      ∃ n : ℕ, psd A ((ℓ / 6 : ℕ) : ZMod ℓ) = (n : ℝ) ∧
        psd (compress h6 A) 1 = (n : ℝ) ∧ n = (a ^ 2 - a * b + b ^ 2).natAbs ∧
        ∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ Nat.sqfreeCore n := by
  have hpsd_eq :
      psd (compress h6 A) 1 = ‖stdAddChar (2 : ZMod 6) * dftPos (compress h6 A) 1‖ ^ 2 := by
    rw [psd_def, norm_mul, (stdAddChar (N := 6)).norm_apply 2, one_mul]
  rw [dftPos_compress_six_one_mul_exp h6 A, h0, h1, norm_sq_add_mul_exp_two_pi_div_three]
    at hpsd_eq
  have hnat : ((b ^ 2 - b * a + a ^ 2 : ℤ) : ℝ) =
      (((a ^ 2 - a * b + b ^ 2).natAbs : ℕ) : ℝ) := by
    rw [show b ^ 2 - b * a + a ^ 2 = a ^ 2 - a * b + b ^ 2 by ring, ← Int.cast_natCast (R := ℝ),
      Int.natAbs_of_nonneg (eisenstein_norm_nonneg a b)]
  have hpsd_A : psd A ((ℓ / 6 : ℕ) : ZMod ℓ) = psd (compress h6 A) 1 := by
    simpa only [Nat.cast_one, one_mul] using (psd_compress h6 A 1).symm
  exact ⟨hpsd_eq, (a ^ 2 - a * b + b ^ 2).natAbs, hpsd_A.trans (hpsd_eq.trans hnat),
    hpsd_eq.trans hnat, rfl,
    fun q hq hq3 ↦ not_prime_mod_three_eq_two_dvd_sqfreeCore_eisenstein a b hq hq3⟩

private lemma compress_three_eq_compress_six {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ)
    (A : ZMod ℓ → ℂ) (j : ZMod 3) :
    compress (dvd_trans (by decide : 3 ∣ 6) h6) A j =
      compress h6 A (j.val : ZMod 6) + compress h6 A ((j.val + 3 : ℕ) : ZMod 6) := by
  rw [compress_dvd_apply (dvd_trans (by decide : 3 ∣ 6) h6) h6 (by decide : 3 ∣ 6) A j,
    show (6 / 3 : ℕ) = 2 by decide, Fin.sum_univ_two]
  simp [mul_zero, mul_one, add_zero]

/-- If `6 ∣ ℓ` and all entries of `compress h6 A` are integer casts, then both
`PSD(A, ℓ / 3) = PSD(A_3, 1) = PSD(A_6, 2)` and `PSD(A, ℓ / 6) = PSD(A_6, 1)` are natural numbers
whose square-free cores have no prime factor `q ≡ 2 (mod 3)`. -/
theorem psd_compress_three_and_six_of_intCast_entries {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hint : ∀ j : ZMod 6, ∃ m : ℤ, compress h6 A j = (m : ℂ)) :
    (∃ n3 : ℕ, psd A ((ℓ / 3 : ℕ) : ZMod ℓ) = (n3 : ℝ) ∧
        psd (compress (dvd_trans (by decide : 3 ∣ 6) h6) A) 1 = (n3 : ℝ) ∧
        psd (compress h6 A) 2 = (n3 : ℝ) ∧
        ∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ Nat.sqfreeCore n3) ∧
      (∃ n6 : ℕ, psd A ((ℓ / 6 : ℕ) : ZMod ℓ) = (n6 : ℝ) ∧
        psd (compress h6 A) 1 = (n6 : ℝ) ∧
        ∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ Nat.sqfreeCore n6) := by
  choose m hm using hint
  let h3 : 3 ∣ ℓ := dvd_trans (by decide : 3 ∣ 6) h6
  have hc (j : ZMod 3) : compress h3 A j =
      ((m (j.val : ZMod 6) + m ((j.val + 3 : ℕ) : ZMod 6) : ℤ) : ℂ) := by
    rw [compress_three_eq_compress_six h6 A j, hm, hm]; push_cast; rfl
  obtain ⟨_, n3, hA3, h3_1, _, hq3⟩ := psd_compress_three_of_sub_eq_intCast h3
    (a := (m 0 + m 3) - (m 2 + m 5)) (b := (m 1 + m 4) - (m 2 + m 5))
    (by rw [hc 0, hc 2]; push_cast; rfl) (by rw [hc 1, hc 2]; push_cast; rfl)
  have h6_2 : psd (compress h6 A) 2 = (n3 : ℝ) := by
    have hmul : 2 * (ℓ / 6) = ℓ / 3 := by obtain ⟨k, rfl⟩ := h6; omega
    rw [show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) from rfl, psd_compress h6 A 2, hmul]; exact hA3
  obtain ⟨_, n6, hA6, h6_1, _, hq6⟩ := psd_compress_six_one_of_sub_eq_intCast h6
    (a := m 0 - m 3 + m 5 - m 2) (b := m 4 - m 1 + m 5 - m 2)
    (by rw [hm 0, hm 3, hm 5, hm 2]; push_cast; rfl)
    (by rw [hm 4, hm 1, hm 5, hm 2]; push_cast; rfl)
  exact ⟨⟨n3, hA3, h3_1, h6_2, hq3⟩, ⟨n6, hA6, h6_1, hq6⟩⟩

/-- For a quaternary sequence `A` with `6 ∣ ℓ`, if every entry of `compress h6 A` has zero
imaginary part `(compress h6 A j).im = 0`, then `compress h6 A` has integer entries and both
`PSD(A_3, 1) = PSD(A_6, 2)` and `PSD(A_6, 1)` are natural numbers whose square-free cores have no
prime factor `q ≡ 2 (mod 3)`. -/
theorem psd_compress_three_and_six_of_im_eq_zero {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (him : ∀ j : ZMod 6, (compress h6 A j).im = 0) :
    (∃ n3 : ℕ, psd A ((ℓ / 3 : ℕ) : ZMod ℓ) = (n3 : ℝ) ∧
        psd (compress (dvd_trans (by decide : 3 ∣ 6) h6) A) 1 = (n3 : ℝ) ∧
        psd (compress h6 A) 2 = (n3 : ℝ) ∧
        ∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ Nat.sqfreeCore n3) ∧
      (∃ n6 : ℕ, psd A ((ℓ / 6 : ℕ) : ZMod ℓ) = (n6 : ℝ) ∧
        psd (compress h6 A) 1 = (n6 : ℝ) ∧
        ∀ q : ℕ, q.Prime → q % 3 = 2 → ¬ q ∣ Nat.sqfreeCore n6) := by
  refine psd_compress_three_and_six_of_intCast_entries h6 fun j ↦ ?_
  obtain ⟨g, hg⟩ := compress_eq_gaussianInt h6 hA j
  have hgim : g.im = 0 := by
    have h0 := him j; rw [hg, GaussianInt.toComplex_def] at h0
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add] at h0
    exact_mod_cast h0
  exact ⟨g.re, by rw [hg, GaussianInt.toComplex_def, hgim]; simp⟩

/-! #### Remark 2: Gaussian-Integer Criteria for `3 ∣ ℓ` and `6 ∣ ℓ` -/

/-- If `3 ∣ ℓ`, `A` is quaternary, and `compress h3 A 2 = compress h3 A 1`, then
`dftPos (compress h3 A) 1` lies in `GaussianInt` (cast to `ℂ`). -/
theorem dftPos_compress_three_mem_gaussianInt_of_eq {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (heq : compress h3 A 2 = compress h3 A 1) :
    ∃ g : GaussianInt, dftPos (compress h3 A) 1 = (g : ℂ) := by
  choose g hg using compress_eq_gaussianInt h3 hA
  refine ⟨g 0 - g 1, ?_⟩
  rw [dftPos_def, sum_zmod_three, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_one, mul_one,
    stdAddChar_three_two, heq]
  have hsum : stdAddChar (1 : ZMod 3) + (stdAddChar (1 : ZMod 3)) ^ 2 = -1 := by
    linear_combination one_add_stdAddChar_three_add_sq
  rw [show compress h3 A 0 + compress h3 A 1 * stdAddChar (1 : ZMod 3) +
      compress h3 A 1 * (stdAddChar (1 : ZMod 3)) ^ 2 = compress h3 A 0 + compress h3 A 1 *
        (stdAddChar (1 : ZMod 3) + (stdAddChar (1 : ZMod 3)) ^ 2) by ring,
    hsum, GaussianInt.toComplex_sub, hg 0, hg 1]; ring

/-- If `6 ∣ ℓ`, `A` is quaternary, and `compress h3 A 2 = compress h3 A 1`, then
`PSD(A_3, 1) = PSD(A_6, 2)` is a sum of two integer squares and its square-free core is not
divisible by any prime `q ≡ 3 (mod 4)`. -/
theorem psd_compress_three_of_eq {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ) (h6 : 6 ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A) (heq : compress h3 A 2 = compress h3 A 1) :
    psd (compress h3 A) 1 = psd (compress h6 A) 2 ∧
      ∃ n x y : ℕ, psd (compress h3 A) 1 = (n : ℝ) ∧ n = x ^ 2 + y ^ 2 ∧
        ∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ q ∣ Nat.sqfreeCore n := by
  obtain ⟨g, hg⟩ := dftPos_compress_three_mem_gaussianInt_of_eq h3 hA heq
  obtain ⟨hpsd, hnorm⟩ := psd_eq_natAbs_norm_of_dftPos_eq_gaussianInt hg
  refine ⟨?_, g.norm.natAbs, g.re.natAbs, g.im.natAbs, hpsd, hnorm,
    fun q hq hq4 ↦ not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq hnorm hq hq4⟩
  have hmul : 2 * (ℓ / 6) = ℓ / 3 := by obtain ⟨k, rfl⟩ := h6; omega
  rw [show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) from rfl,
    show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) from rfl, psd_compress, psd_compress, one_mul, hmul]

/-- If `6 ∣ ℓ`, `A` is quaternary, and
`compress h6 A 4 + compress h6 A 5 = compress h6 A 1 + compress h6 A 2`, then
`dftPos (compress h6 A) 1` lies in `GaussianInt` (cast to `ℂ`). -/
theorem dftPos_compress_six_mem_gaussianInt_of_sum_eq {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A)
    (heq : compress h6 A 4 + compress h6 A 5 = compress h6 A 1 + compress h6 A 2) :
    ∃ g : GaussianInt, dftPos (compress h6 A) 1 = (g : ℂ) := by
  choose g hg using compress_eq_gaussianInt h6 hA
  refine ⟨g 0 - g 3 + g 1 - g 4, ?_⟩
  rw [dftPos_compress_six_eq h6 A,
    show compress h6 A 1 + compress h6 A 2 - compress h6 A 4 - compress h6 A 5 = 0 by
      linear_combination -heq, zero_mul, add_zero]
  simp only [GaussianInt.toComplex_sub, GaussianInt.toComplex_add, hg 0, hg 3, hg 1, hg 4]

/-- If `6 ∣ ℓ`, `A` is quaternary, and
`compress h6 A 4 + compress h6 A 5 = compress h6 A 1 + compress h6 A 2`, then `PSD(A_6, 1)` is a
sum of two integer squares and its square-free core is not divisible by any prime
`q ≡ 3 (mod 4)`. -/
theorem psd_compress_six_of_sum_eq {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ)
    {A : ZMod ℓ → ℂ} (hA : IsQuaternarySeq A)
    (heq : compress h6 A 4 + compress h6 A 5 = compress h6 A 1 + compress h6 A 2) :
    ∃ n x y : ℕ, psd (compress h6 A) 1 = (n : ℝ) ∧ n = x ^ 2 + y ^ 2 ∧
      ∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ q ∣ Nat.sqfreeCore n :=
  let ⟨g, hg⟩ := dftPos_compress_six_mem_gaussianInt_of_sum_eq h6 hA heq
  let ⟨hpsd, hnorm⟩ := psd_eq_natAbs_norm_of_dftPos_eq_gaussianInt hg
  ⟨g.norm.natAbs, g.re.natAbs, g.im.natAbs, hpsd, hnorm,
    fun _ hq hq4 ↦ not_prime_mod_four_eq_three_dvd_sqfreeCore_of_eq_sq_add_sq hnorm hq hq4⟩

/-! #### Remark 3: `3`-Compressed Seeds `[0, a + i b, -(a + i b)]` -/

/-- Exact DFT formula for a `3`-compressed seed `[0, a + i b, -(a + i b)]`:
`DFT(A, ℓ / 3) = (a + i b) * (stdAddChar (1 : ZMod 3) - stdAddChar (2 : ZMod 3))`. -/
theorem dftPos_compress_three_seed {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ) {A : ZMod ℓ → ℂ}
    {a b : ℤ} (h0 : compress h3 A 0 = 0)
    (h1 : compress h3 A 1 = (a : ℂ) + (b : ℂ) * Complex.I)
    (h2 : compress h3 A 2 = -((a : ℂ) + (b : ℂ) * Complex.I)) :
    dftPos A ((ℓ / 3 : ℕ) : ZMod ℓ) =
      ((a : ℂ) + (b : ℂ) * Complex.I) * (stdAddChar (1 : ZMod 3) - stdAddChar (2 : ZMod 3)) := by
  have hdec := dftPos_compress h3 A 1; simp only [Nat.cast_one, one_mul] at hdec
  rw [← hdec, dftPos_def, sum_zmod_three, h0, h1, h2, zero_mul, zero_add, mul_one, mul_one]; ring

/-- `Complex.I * Real.sqrt 3` form of `dftPos_compress_three_seed`:
`DFT(A, ℓ / 3) = (a + i b) * (i * √3)`. -/
theorem dftPos_compress_three_seed_eq_mul_I_sqrt {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ)
    {A : ZMod ℓ → ℂ} {a b : ℤ} (h0 : compress h3 A 0 = 0)
    (h1 : compress h3 A 1 = (a : ℂ) + (b : ℂ) * Complex.I)
    (h2 : compress h3 A 2 = -((a : ℂ) + (b : ℂ) * Complex.I)) :
    dftPos A ((ℓ / 3 : ℕ) : ZMod ℓ) =
      ((a : ℂ) + (b : ℂ) * Complex.I) * (Complex.I * Real.sqrt 3) := by
  rw [dftPos_compress_three_seed h3 h0 h1 h2, stdAddChar_three_sub_sq]

/-- Power spectral density of a `3`-compressed seed `[0, a + i b, -(a + i b)]`:
`PSD(A_3, 1) = 3 * (a ^ 2 + b ^ 2)`. -/
theorem psd_compress_three_seed {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ) {A : ZMod ℓ → ℂ}
    {a b : ℤ} (h0 : compress h3 A 0 = 0)
    (h1 : compress h3 A 1 = (a : ℂ) + (b : ℂ) * Complex.I)
    (h2 : compress h3 A 2 = -((a : ℂ) + (b : ℂ) * Complex.I)) :
    psd (compress h3 A) 1 = 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
  have hdec : psd (compress h3 A) 1 = psd A ((ℓ / 3 : ℕ) : ZMod ℓ) := by
    simpa only [Nat.cast_one, one_mul] using psd_compress h3 A 1
  rw [hdec, psd_def, dftPos_compress_three_seed_eq_mul_I_sqrt h3 h0 h1 h2, norm_mul, mul_pow]
  have hnorm1 : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [show (a : ℂ) + (b : ℂ) * Complex.I = ((⟨a, b⟩ : GaussianInt) : ℂ) from
      (GaussianInt.toComplex_def' a b).symm, ← Complex.normSq_eq_norm_sq,
      ← GaussianInt.intCast_real_norm, Zsqrtd.norm_def]
    push_cast; ring
  have hnorm2 : ‖Complex.I * (Real.sqrt 3 : ℂ)‖ ^ 2 = 3 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  rw [hnorm1, hnorm2]; ring

/-- Alphabet bounds for a `3`-compressed seed `[0, a + i b, -(a + i b)]` of a quaternary sequence:
`|a| + |b| ≤ ℓ / 3`, `(a + b) % 2 = (ℓ / 3) % 2`, and `(|a| + |b|) % 2 = (ℓ / 3) % 2`. -/
theorem compress_three_seed_bounds {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ) {A : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) {a b : ℤ} (h1 : compress h3 A 1 = (a : ℂ) + (b : ℂ) * Complex.I) :
    |a| + |b| ≤ ((ℓ / 3 : ℕ) : ℤ) ∧ (a + b) % 2 = ((ℓ / 3 : ℕ) : ℤ) % 2 ∧
      (|a| + |b|) % 2 = ((ℓ / 3 : ℕ) : ℤ) % 2 := by
  have hmem := compress_mem_compressionAlphabet h3 hA 1
  rw [h1, mem_compressionAlphabet_iff] at hmem
  obtain ⟨a', b', heq, hle, hmod⟩ := hmem
  obtain rfl : a = a' := by simpa using congrArg Complex.re heq
  obtain rfl : b = b' := by simpa using congrArg Complex.im heq
  refine ⟨hle, hmod, ?_⟩
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;> omega

/-- Legendre-pair norm bound for a `3`-compressed seed `[0, a + i b, -(a + i b)]`:
`a ^ 2 + b ^ 2 ≤ (2 * ℓ + 2) / 3` (in `ℤ`, and hence `(a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ (2 * ℓ + 2) / 3`
in `ℝ`). -/
theorem compress_three_seed_norm_sq_le {ℓ : ℕ} [NeZero ℓ] (h3 : 3 ∣ ℓ) {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B)
    {a b : ℤ} (h0 : compress h3 A 0 = 0)
    (h1 : compress h3 A 1 = (a : ℂ) + (b : ℂ) * Complex.I)
    (h2 : compress h3 A 2 = -((a : ℂ) + (b : ℂ) * Complex.I)) :
    a ^ 2 + b ^ 2 ≤ (2 * (ℓ : ℤ) + 2) / 3 ∧
      (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≤ (2 * (ℓ : ℝ) + 2) / 3 := by
  have hle_real : 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ≤ 2 * (ℓ : ℝ) + 2 := by
    have hsum := hAB.psd_add_psd_eq hA.norm_eq_one hB.norm_eq_one (half_cast_ne_zero h3 (by decide))
    have hdec : psd (compress h3 A) 1 = psd A ((ℓ / 3 : ℕ) : ZMod ℓ) := by
      simpa only [Nat.cast_one, one_mul] using psd_compress h3 A 1
    linarith [hsum, hdec, psd_compress_three_seed h3 h0 h1 h2, psd_nonneg B ((ℓ / 3 : ℕ) : ZMod ℓ)]
  have hle_int : 3 * (a ^ 2 + b ^ 2) ≤ 2 * (ℓ : ℤ) + 2 := by exact_mod_cast hle_real
  exact ⟨by omega, by linarith⟩

/-- Combined `6 ∣ ℓ` statement for a `3`-compressed seed `[0, a + i b, -(a + i b)]` of a
quaternary Legendre pair `(A, B)`. -/
theorem compress_three_seed_six_dvd {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ) {A B : ZMod ℓ → ℂ}
    (hA : IsQuaternarySeq A) (hB : IsQuaternarySeq B) (hAB : IsLegendrePair A B) {a b : ℤ}
    (h0 : compress (dvd_trans (by decide : 3 ∣ 6) h6) A 0 = 0)
    (h1 : compress (dvd_trans (by decide : 3 ∣ 6) h6) A 1 = (a : ℂ) + (b : ℂ) * Complex.I)
    (h2 : compress (dvd_trans (by decide : 3 ∣ 6) h6) A 2 = -((a : ℂ) + (b : ℂ) * Complex.I)) :
    dftPos A ((ℓ / 3 : ℕ) : ZMod ℓ) =
        ((a : ℂ) + (b : ℂ) * Complex.I) * (stdAddChar (1 : ZMod 3) - stdAddChar (2 : ZMod 3)) ∧
      dftPos A ((ℓ / 3 : ℕ) : ZMod ℓ) =
        ((a : ℂ) + (b : ℂ) * Complex.I) * (Complex.I * Real.sqrt 3) ∧
      psd (compress (dvd_trans (by decide : 3 ∣ 6) h6) A) 1 = 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ∧
      |a| + |b| ≤ ((ℓ / 3 : ℕ) : ℤ) ∧ (a + b) % 2 = ((ℓ / 3 : ℕ) : ℤ) % 2 ∧
      a ^ 2 + b ^ 2 ≤ (2 * (ℓ : ℤ) + 2) / 3 :=
  let h3 : 3 ∣ ℓ := dvd_trans (by decide : 3 ∣ 6) h6
  let ⟨habs, hpar, _⟩ := compress_three_seed_bounds h3 hA h1
  let ⟨hnorm, _⟩ := compress_three_seed_norm_sq_le h3 hA hB hAB h0 h1 h2
  ⟨dftPos_compress_three_seed h3 h0 h1 h2,
    dftPos_compress_three_seed_eq_mul_I_sqrt h3 h0 h1 h2,
    psd_compress_three_seed h3 h0 h1 h2, habs, hpar, hnorm⟩

end Remarks

end Papers.arxiv_2212_10953
