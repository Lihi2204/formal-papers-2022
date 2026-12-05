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
public import Papers.arxiv_2212_10953.CompressionRemarks
public import Papers.arxiv_2212_10953.Hadamard
public import Papers.arxiv_2212_10953.SeedDecompression

/-!
# Explicit Even-Length Quaternary Legendre Pairs (`ℓ ≤ 24`) and Compression Witnesses

Formal verification of all explicit balanced even-length quaternary Legendre pairs `(A, B)` for
`ℓ ∈ {2, 4, 8, 12, 16, 18, 20, 22, 24}` from Section 4 of Ilias S. Kotsireas and Arne Winterhof,
*Quaternary Legendre Pairs* (`arXiv:2212.10953`), together with their quaternary Hadamard matrices
of order `2 * ℓ + 2`, binary Hadamard matrices of order `4 * ℓ + 4`, exact `(PSD(A, ℓ / 2),
PSD(B, ℓ / 2))` and `(PSD(A, ℓ / 4), PSD(B, ℓ / 4))` table values, and concrete witnesses for
Section 4 Remarks 1, 2, and 3.

## Main declarations

1. **General compression and PSD evaluation helpers (`Papers.arxiv_2212_10953`)**:
   - `compressList`, `compressList_def`, `compressList_length`, `compress_ofListSeq`.
   - `dftPos_compress_two_one`, `psd_compress_two_one`, `psd_compress_two_one_of_eq`,
     `dftPos_compress_four_one`, `psd_compress_four_one`, `psd_compress_four_one_of_eq`,
     `psd_half_eq_psd_compress_two`, `psd_quarter_eq_psd_compress_four`.
2. **Explicit quaternary Legendre pairs (`Papers.arxiv_2212_10953`)**:
   - `evenA2`, `evenB2`, `evenA4`, `evenB4`, `evenA8`, `evenB8`, `evenA12`, `evenB12`, `evenA16`,
     `evenB16`, `evenA18`, `evenB18`, `evenA20`, `evenB20`, `evenA22`, `evenB22`, `evenA24`,
     `evenB24` (with `_def` unfoldings, `IsQuaternarySeq`, `IsLegendrePair`, and balance
     normalizations).
3. **Exact PSD table verifications (`Papers.arxiv_2212_10953`)**:
   - `psd_even_half_2`, `psd_even_half_4`, `psd_even_half_8`, `psd_even_half_12`,
     `psd_even_half_16`, `psd_even_half_18`, `psd_even_half_20`, `psd_even_half_22`,
     `psd_even_half_24`.
   - `psd_even_quarter_4`, `psd_even_quarter_8`, `psd_even_quarter_12`, `psd_even_quarter_16`,
     `psd_even_quarter_20`, `psd_even_quarter_24`.
4. **Section 4 Remark 1, 2, and 3 concrete witnesses (`Papers.arxiv_2212_10953`)**:
   - `decompressedA_three_one_eq`, `compress_six_decompressedA_three_one`,
     `psd_compress_six_decompressedA_three_one`, `remark2_cond2_decompressedA_three_one`.
   - `compress_six_evenA12`, `psd_compress_six_evenA12_one`, `psd_compress_six_evenA12_two`,
     `psd_compress_six_evenA12_two_ne_sixteen`, `remark2_evenA12`.
   - `compress_six_evenA24`, `psd_compress_six_evenA24`, `remark2_cond2_evenA24`,
     `evenA24_psd_compress_six_zero_div_three`, `remark2_second_cond_without_sqfree_false`.
   - `compress_three_evenA18`, `psd_compress_three_evenA18`.
5. **Explicit quaternary and binary Hadamard matrices (`Papers.arxiv_2212_10953`)**:
   - `isQuaternaryHadamard_evenLegendreHadamard_2`, ...,
     `isQuaternaryHadamard_evenLegendreHadamard_24` (orders `2 * ℓ + 2`).
   - `isBinaryHadamard_cohnBinaryHadamard_even_2`, ...,
     `isBinaryHadamard_cohnBinaryHadamard_even_24` (orders `4 * ℓ + 4`).

## Source correspondence

- `main.tex` (`arXiv:2212.10953`, Section 4, lines 439–546):
  - Lines 441–451: `psd_even_half_2`, ..., `psd_even_half_24`.
  - Lines 462–493: `evenA2`, `evenB2`, ..., `evenA24`, `evenB24`,
    `isQuaternaryHadamard_evenLegendreHadamard_*`, `isBinaryHadamard_cohnBinaryHadamard_even_*`.
  - Lines 495–500: `psd_even_quarter_4`, ..., `psd_even_quarter_24`.
  - Lines 515–523: `compress_six_decompressedA_three_one`,
    `psd_compress_six_decompressedA_three_one`, `compress_six_evenA12`,
    `psd_compress_six_evenA12_one`, `psd_compress_six_evenA12_two`,
    `psd_compress_six_evenA12_two_ne_sixteen`, `compress_six_evenA24`, `psd_compress_six_evenA24`.
  - Lines 531–536: `remark2_evenA12`, `remark2_cond2_decompressedA_three_one`,
    `remark2_cond2_evenA24`, `evenA24_psd_compress_six_zero_div_three`,
    `remark2_second_cond_without_sqfree_false`.
  - Lines 544–545: `compress_three_evenA18`, `psd_compress_three_evenA18`.

## Formalization notes

- `main.tex` (`arXiv:2212.10953`), line 521: states
  `PSD(A_6, 1) = PSD(A_6, 2) = 16` for the `ℓ = 12` sequence `A` from line 467
  (`A_6 = [2, 0, 0, -2, 0, 0]`). In fact `A_3 = [0, 0, 0]`, so `PSD(A_6, 2) = PSD(A_3, 1) = 0 ≠ 16`
  (`psd_compress_six_evenA12_two`, `psd_compress_six_evenA12_two_ne_sixteen`).
- `main.tex` (`arXiv:2212.10953`), line 532: omits "the square-free
  part of" when stating that `PSD(A_6, 1)` is not divisible by any prime `p ≡ 3 (mod 4)`. For the
  `ℓ = 24` sequence `evenA24`, `a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)` holds, yet
  `PSD(A_6, 1) = 0` is divisible by `3 ≡ 3 (mod 4)`, while `¬ 3 ∣ Nat.sqfreeCore 0`
  (`evenA24_psd_compress_six_zero_div_three`, `remark2_second_cond_without_sqfree_false`).
-/

public section

namespace Papers.arxiv_2212_10953

open PaperLib ZMod Matrix
open scoped BigOperators

/-! ### 1. General Compression and PSD Evaluation Helpers -/

section Helpers

private lemma sum_zmod_two (f : ZMod 2 → ℂ) : ∑ j : ZMod 2, f j = f 0 + f 1 := by
  rw [← (finEquiv 2).toEquiv.sum_comp f, Fin.sum_univ_two]; rfl

private lemma sum_zmod_four (f : ZMod 4 → ℂ) :
    ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
  rw [← (finEquiv 4).toEquiv.sum_comp f, Fin.sum_univ_four]; rfl

private lemma stdAddChar_two_one : stdAddChar (1 : ZMod 2) = -1 := by
  rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) from rfl, stdAddChar_coe,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma stdAddChar_four_one : stdAddChar (1 : ZMod 4) = Complex.I := by
  rw [show (1 : ZMod 4) = ((1 : ℤ) : ZMod 4) from rfl, stdAddChar_coe,
    show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((4 : ℕ) : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

private lemma stdAddChar_four_two : stdAddChar (2 : ZMod 4) = -1 := by
  rw [show (2 : ZMod 4) = 1 + 1 by decide, AddChar.map_add_eq_mul, stdAddChar_four_one,
    Complex.I_mul_I]

private lemma stdAddChar_four_three : stdAddChar (3 : ZMod 4) = -Complex.I := by
  rw [show (3 : ZMod 4) = 2 + 1 by decide, AddChar.map_add_eq_mul, stdAddChar_four_two,
    stdAddChar_four_one, neg_one_mul]

private lemma norm_sq_int_add_mul_I (a b : ℤ) :
    ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_intCast a, ← Complex.ofReal_intCast b,
    Complex.normSq_add_mul_I]
  push_cast
  ring

/-- Computable `ℓ / k`-compression of a Gaussian-integer pair list `xs` of length `ℓ`. -/
@[expose] def compressList (ℓ k : ℕ) (xs : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (List.range k).map fun j ↦
    listPairSum ((List.range (ℓ / k)).map fun n ↦ xs[k * n + j]?.getD (0, 0))

/-- Definitional unfolding of `compressList`. -/
theorem compressList_def (ℓ k : ℕ) (xs : List (ℤ × ℤ)) :
    compressList ℓ k xs =
      (List.range k).map fun j ↦
        listPairSum ((List.range (ℓ / k)).map fun n ↦ xs[k * n + j]?.getD (0, 0)) := rfl

/-- Length of `compressList ℓ k xs` equals `k`. -/
@[simp, grind =]
theorem compressList_length (ℓ k : ℕ) (xs : List (ℤ × ℤ)) :
    (compressList ℓ k xs).length = k := by
  simp [compressList_def]

private lemma sum_zmod_eq_sum_fin {m : ℕ} [NeZero m] (f : ZMod m → ℂ) :
    ∑ n : ZMod m, f n = ∑ n : Fin m, f (n.val : ZMod m) := by
  refine (Fintype.sum_equiv (finEquiv m).toEquiv _ _ fun n ↦ ?_).symm
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m' =>
    change f (n.val : ZMod (m' + 1)) = f n
    congr 1
    exact Fin.cast_val_eq_self n

/-- Compression of `ofListSeq ℓ xs` along `k ∣ ℓ` agrees with `ofListSeq` applied to
`compressList ℓ k xs`. -/
theorem compress_ofListSeq {ℓ k : ℕ} [NeZero ℓ] [NeZero k] (hk : k ∣ ℓ)
    (xs : List (ℤ × ℤ)) :
    compress hk (ofListSeq ℓ xs) = ofListSeq k (compressList ℓ k xs) := by
  have hdiv_ne : ℓ / k ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨ne_zero_of_dvd_ne_zero (NeZero.ne ℓ) hk,
      Nat.le_of_dvd (NeZero.pos ℓ) hk⟩
  have hne_div : NeZero (ℓ / k) := ⟨hdiv_ne⟩
  have hmul : k * (ℓ / k) = ℓ := Nat.mul_div_cancel' hk
  funext j
  rw [compress_apply, ofListSeq_apply, compressList_def]
  have hj_lt : j.val < k := j.val_lt
  rw [List.getElem?_map, List.getElem?_range hj_lt]
  dsimp only [Option.map_some, Option.getD_some]
  set ys : List (ℤ × ℤ) :=
    (List.range (ℓ / k)).map fun n ↦ xs[k * n + j.val]?.getD (0, 0)
  have hys_len : ys.length = ℓ / k := by simp [ys]
  have hsum := sum_ofListSeq_eq (ℓ := ℓ / k) (xs := ys) hys_len
  rw [← hsum, sum_zmod_eq_sum_fin]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hn_lt : n.val < ℓ / k := n.isLt
  have hknj_lt : k * n.val + j.val < ℓ := by
    have hstep : k * (n.val + 1) ≤ k * (ℓ / k) := Nat.mul_le_mul_left k hn_lt
    linarith
  rw [ofListSeq_natCast_of_lt ℓ xs hknj_lt, ofListSeq_natCast_of_lt (ℓ / k) ys hn_lt]
  dsimp only [ys]
  rw [List.getElem?_map, List.getElem?_range hn_lt]
  simp

/-- Discrete Fourier transform at frequency `1` of a `2`-compressed sequence:
`DFT(A_2, 1) = a_0^(2) - a_1^(2)`. -/
theorem dftPos_compress_two_one {ℓ : ℕ} [NeZero ℓ] (h2 : 2 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    dftPos (compress h2 A) 1 = compress h2 A 0 - compress h2 A 1 := by
  rw [dftPos_def, sum_zmod_two, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_one,
    stdAddChar_two_one, mul_neg_one, sub_eq_add_neg]

/-- Power spectral density at frequency `1` of a `2`-compressed sequence:
`PSD(A_2, 1) = ‖a_0^(2) - a_1^(2)‖ ^ 2`. -/
theorem psd_compress_two_one {ℓ : ℕ} [NeZero ℓ] (h2 : 2 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    psd (compress h2 A) 1 = ‖compress h2 A 0 - compress h2 A 1‖ ^ 2 := by
  rw [psd_def, dftPos_compress_two_one]

/-- Exact integer-norm evaluation of `PSD(A_2, 1)` from the `2`-compression entry values
`a0 + b0 i` and `a1 + b1 i`. -/
theorem psd_compress_two_one_of_eq {ℓ : ℕ} [NeZero ℓ] (h2 : 2 ∣ ℓ) {A : ZMod ℓ → ℂ}
    {a0 b0 a1 b1 : ℤ}
    (h0 : compress h2 A 0 = (a0 : ℂ) + (b0 : ℂ) * Complex.I)
    (h1 : compress h2 A 1 = (a1 : ℂ) + (b1 : ℂ) * Complex.I) :
    psd (compress h2 A) 1 = (((a0 - a1) ^ 2 + (b0 - b1) ^ 2 : ℤ) : ℝ) := by
  rw [psd_compress_two_one, h0, h1,
    show ((a0 : ℂ) + (b0 : ℂ) * Complex.I) - ((a1 : ℂ) + (b1 : ℂ) * Complex.I) =
      (((a0 - a1 : ℤ) : ℂ) + ((b0 - b1 : ℤ) : ℂ) * Complex.I) by push_cast; ring,
    norm_sq_int_add_mul_I]

/-- Discrete Fourier transform at frequency `1` of a `4`-compressed sequence:
`DFT(A_4, 1) = a_0^(4) + i * a_1^(4) - a_2^(4) - i * a_3^(4)`. -/
theorem dftPos_compress_four_one {ℓ : ℕ} [NeZero ℓ] (h4 : 4 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    dftPos (compress h4 A) 1 =
      compress h4 A 0 + Complex.I * compress h4 A 1 - compress h4 A 2 -
        Complex.I * compress h4 A 3 := by
  rw [dftPos_def, sum_zmod_four, zero_mul, AddChar.map_zero_eq_one, mul_one, mul_one, mul_one,
    mul_one, stdAddChar_four_one, stdAddChar_four_two, stdAddChar_four_three]
  ring

/-- Power spectral density at frequency `1` of a `4`-compressed sequence:
`PSD(A_4, 1) = ‖a_0^(4) + i * a_1^(4) - a_2^(4) - i * a_3^(4)‖ ^ 2`. -/
theorem psd_compress_four_one {ℓ : ℕ} [NeZero ℓ] (h4 : 4 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    psd (compress h4 A) 1 =
      ‖compress h4 A 0 + Complex.I * compress h4 A 1 - compress h4 A 2 -
        Complex.I * compress h4 A 3‖ ^ 2 := by
  rw [psd_def, dftPos_compress_four_one]

/-- Exact integer-norm evaluation of `PSD(A_4, 1)` from the `4`-compression entry values
`a_j + b_j i` (`j = 0, 1, 2, 3`). -/
theorem psd_compress_four_one_of_eq {ℓ : ℕ} [NeZero ℓ] (h4 : 4 ∣ ℓ) {A : ZMod ℓ → ℂ}
    {a0 b0 a1 b1 a2 b2 a3 b3 : ℤ}
    (h0 : compress h4 A 0 = (a0 : ℂ) + (b0 : ℂ) * Complex.I)
    (h1 : compress h4 A 1 = (a1 : ℂ) + (b1 : ℂ) * Complex.I)
    (h2 : compress h4 A 2 = (a2 : ℂ) + (b2 : ℂ) * Complex.I)
    (h3 : compress h4 A 3 = (a3 : ℂ) + (b3 : ℂ) * Complex.I) :
    psd (compress h4 A) 1 =
      (((a0 - a2 + b3 - b1) ^ 2 + (b0 - b2 + a1 - a3) ^ 2 : ℤ) : ℝ) := by
  rw [psd_compress_four_one, h0, h1, h2, h3]
  have heq :
      ((a0 : ℂ) + (b0 : ℂ) * Complex.I) +
          Complex.I * ((a1 : ℂ) + (b1 : ℂ) * Complex.I) -
          ((a2 : ℂ) + (b2 : ℂ) * Complex.I) -
          Complex.I * ((a3 : ℂ) + (b3 : ℂ) * Complex.I) =
        (((a0 - a2 + b3 - b1 : ℤ) : ℂ) + ((b0 - b2 + a1 - a3 : ℤ) : ℂ) * Complex.I) := by
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [heq, norm_sq_int_add_mul_I]

/-- Decimation identity `PSD(A, ℓ / 2) = PSD(A_2, 1)` for even `ℓ`. -/
theorem psd_half_eq_psd_compress_two {ℓ : ℕ} [NeZero ℓ] (h2 : 2 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    psd A ((ℓ / 2 : ℕ) : ZMod ℓ) = psd (compress h2 A) 1 := by
  simpa only [Nat.cast_one, one_mul] using (psd_compress h2 A 1).symm

/-- Decimation identity `PSD(A, ℓ / 4) = PSD(A_4, 1)` for `4 ∣ ℓ`. -/
theorem psd_quarter_eq_psd_compress_four {ℓ : ℕ} [NeZero ℓ] (h4 : 4 ∣ ℓ) (A : ZMod ℓ → ℂ) :
    psd A ((ℓ / 4 : ℕ) : ZMod ℓ) = psd (compress h4 A) 1 := by
  simpa only [Nat.cast_one, one_mul] using (psd_compress h4 A 1).symm

private def halfPsdAux : List (ℤ × ℤ) → ℤ
  | [(a0, b0), (a1, b1)] => (a0 - a1) ^ 2 + (b0 - b1) ^ 2
  | _ => 0

private def quarterPsdAux : List (ℤ × ℤ) → ℤ
  | [(a0, b0), (a1, b1), (a2, b2), (a3, b3)] =>
    (a0 - a2 + b3 - b1) ^ 2 + (b0 - b2 + a1 - a3) ^ 2
  | _ => 0

private lemma isQuat_of_def {ℓ : ℕ} [NeZero ℓ] {A : ZMod ℓ → ℂ} {xs : List (ℤ × ℤ)}
    (hA : A = ofListSeq ℓ xs) (hchk : checkQuatSeqList ℓ xs = true) :
    IsQuaternarySeq A := by
  rw [hA]
  exact isQuaternarySeq_ofListSeq_of_check hchk

private lemma isLP_of_def {ℓ : ℕ} [NeZero ℓ] {A B : ZMod ℓ → ℂ} {xs ys : List (ℤ × ℤ)}
    (hA : A = ofListSeq ℓ xs) (hB : B = ofListSeq ℓ ys) (hchk : checkQuatLPList ℓ xs ys = true) :
    IsLegendrePair A B := by
  rw [hA, hB]
  exact isLegendrePair_ofListSeq_of_check hchk

private lemma sum_zero_of_def {ℓ : ℕ} [NeZero ℓ] {A : ZMod ℓ → ℂ} {xs : List (ℤ × ℤ)}
    (hA : A = ofListSeq ℓ xs) (hlen : xs.length = ℓ) (hsum : listPairSum xs = (0, 0)) :
    ∑ j : ZMod ℓ, A j = 0 := by
  rw [hA, sum_ofListSeq_eq hlen, hsum]
  simp

private lemma sum_one_add_I_of_def {ℓ : ℕ} [NeZero ℓ] {B : ZMod ℓ → ℂ} {ys : List (ℤ × ℤ)}
    (hB : B = ofListSeq ℓ ys) (hlen : ys.length = ℓ) (hsum : listPairSum ys = (1, 1)) :
    ∑ j : ZMod ℓ, B j = 1 + Complex.I := by
  rw [hB, sum_ofListSeq_eq hlen, hsum]
  simp

private lemma psd_half_ofListSeq {ℓ : ℕ} [NeZero ℓ] {A : ZMod ℓ → ℂ} {xs : List (ℤ × ℤ)}
    (hA : A = ofListSeq ℓ xs) (h2 : 2 ∣ ℓ) (n : ℕ)
    (hcalc : halfPsdAux (compressList ℓ 2 xs) = (n : ℤ)) :
    psd A ((ℓ / 2 : ℕ) : ZMod ℓ) = (n : ℝ) := by
  have hcomp_len : (compressList ℓ 2 xs).length = 2 := compressList_length ℓ 2 xs
  rcases hlist : compressList ℓ 2 xs with _ | ⟨p0, _ | ⟨p1, rest⟩⟩
  · simp [hlist] at hcomp_len
  · simp [hlist] at hcomp_len
  · have hrest : rest = [] := by
      rw [hlist] at hcomp_len
      simpa using hcomp_len
    subst hrest
    have hcomp_eq : compress h2 A = ofListSeq 2 [p0, p1] := by
      rw [hA, compress_ofListSeq h2 xs, hlist]
    have h0 : compress h2 A 0 = (p0.1 : ℂ) + (p0.2 : ℂ) * Complex.I := by
      rw [hcomp_eq, ofListSeq_zero]
      rfl
    have h1 : compress h2 A 1 = (p1.1 : ℂ) + (p1.2 : ℂ) * Complex.I := by
      rw [hcomp_eq, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) from rfl,
        ofListSeq_natCast_of_lt 2 [p0, p1] (by decide)]
      rfl
    rw [psd_half_eq_psd_compress_two h2 A, psd_compress_two_one_of_eq h2 h0 h1]
    rw [hlist] at hcalc
    change (p0.1 - p1.1) ^ 2 + (p0.2 - p1.2) ^ 2 = (n : ℤ) at hcalc
    exact_mod_cast hcalc

private lemma psd_quarter_ofListSeq {ℓ : ℕ} [NeZero ℓ] {A : ZMod ℓ → ℂ} {xs : List (ℤ × ℤ)}
    (hA : A = ofListSeq ℓ xs) (h4 : 4 ∣ ℓ) (n : ℕ)
    (hcalc : quarterPsdAux (compressList ℓ 4 xs) = (n : ℤ)) :
    psd A ((ℓ / 4 : ℕ) : ZMod ℓ) = (n : ℝ) := by
  have hcomp_len : (compressList ℓ 4 xs).length = 4 := compressList_length ℓ 4 xs
  rcases hlist : compressList ℓ 4 xs with
    _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, rest⟩⟩⟩⟩
  · simp [hlist] at hcomp_len
  · simp [hlist] at hcomp_len
  · simp [hlist] at hcomp_len
  · simp [hlist] at hcomp_len
  · have hrest : rest = [] := by
      rw [hlist] at hcomp_len
      simpa using hcomp_len
    subst hrest
    have hcomp_eq : compress h4 A = ofListSeq 4 [p0, p1, p2, p3] := by
      rw [hA, compress_ofListSeq h4 xs, hlist]
    have h0 : compress h4 A 0 = (p0.1 : ℂ) + (p0.2 : ℂ) * Complex.I := by
      rw [hcomp_eq, ofListSeq_zero]; rfl
    have h1 : compress h4 A 1 = (p1.1 : ℂ) + (p1.2 : ℂ) * Complex.I := by
      rw [hcomp_eq, show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) from rfl,
        ofListSeq_natCast_of_lt 4 [p0, p1, p2, p3] (by decide)]; rfl
    have h2 : compress h4 A 2 = (p2.1 : ℂ) + (p2.2 : ℂ) * Complex.I := by
      rw [hcomp_eq, show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) from rfl,
        ofListSeq_natCast_of_lt 4 [p0, p1, p2, p3] (by decide)]; rfl
    have h3 : compress h4 A 3 = (p3.1 : ℂ) + (p3.2 : ℂ) * Complex.I := by
      rw [hcomp_eq, show (3 : ZMod 4) = ((3 : ℕ) : ZMod 4) from rfl,
        ofListSeq_natCast_of_lt 4 [p0, p1, p2, p3] (by decide)]; rfl
    rw [psd_quarter_eq_psd_compress_four h4 A, psd_compress_four_one_of_eq h4 h0 h1 h2 h3]
    rw [hlist] at hcalc
    change (p0.1 - p2.1 + p3.2 - p1.2) ^ 2 + (p0.2 - p2.2 + p1.1 - p3.1) ^ 2 = (n : ℤ) at hcalc
    exact_mod_cast hcalc

end Helpers

/-! ### 2. Explicit Balanced Quaternary Legendre Pairs (`ℓ ∈ {2, 4, 8, 12, 16, 18, 20, 22, 24}`) -/

section ExplicitPairs

/-- First sequence `A` of the explicit length-`2` quaternary Legendre pair. -/
@[expose] def evenA2 : ZMod 2 → ℂ :=
  ofListSeq 2 [(1, 0), (-1, 0)]

/-- Definitional unfolding of `evenA2`. -/
theorem evenA2_def : evenA2 = ofListSeq 2 [(1, 0), (-1, 0)] := rfl

/-- Second sequence `B` of the explicit length-`2` quaternary Legendre pair. -/
@[expose] def evenB2 : ZMod 2 → ℂ :=
  ofListSeq 2 [(1, 0), (0, 1)]

/-- Definitional unfolding of `evenB2`. -/
theorem evenB2_def : evenB2 = ofListSeq 2 [(1, 0), (0, 1)] := rfl

/-- `evenA2` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA2 : IsQuaternarySeq evenA2 :=
  isQuat_of_def evenA2_def rfl

/-- `evenB2` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB2 : IsQuaternarySeq evenB2 :=
  isQuat_of_def evenB2_def rfl

/-- `(evenA2, evenB2)` is a Legendre pair of length `2`. -/
theorem isLegendrePair_even_2 : IsLegendrePair evenA2 evenB2 :=
  isLP_of_def evenA2_def evenB2_def rfl

/-- Entry sum normalization `∑ j, evenA2 j = 0`. -/
theorem sum_evenA2 : ∑ j : ZMod 2, evenA2 j = 0 :=
  sum_zero_of_def evenA2_def rfl rfl

/-- Entry sum normalization `∑ j, evenB2 j = 1 + i`. -/
theorem sum_evenB2 : ∑ j : ZMod 2, evenB2 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB2_def rfl rfl

/-- First sequence `A` of the explicit length-`4` quaternary Legendre pair. -/
@[expose] def evenA4 : ZMod 4 → ℂ :=
  ofListSeq 4 [(1, 0), (1, 0), (-1, 0), (-1, 0)]

/-- Definitional unfolding of `evenA4`. -/
theorem evenA4_def : evenA4 = ofListSeq 4 [(1, 0), (1, 0), (-1, 0), (-1, 0)] := rfl

/-- Second sequence `B` of the explicit length-`4` quaternary Legendre pair. -/
@[expose] def evenB4 : ZMod 4 → ℂ :=
  ofListSeq 4 [(1, 0), (0, 1), (1, 0), (-1, 0)]

/-- Definitional unfolding of `evenB4`. -/
theorem evenB4_def : evenB4 = ofListSeq 4 [(1, 0), (0, 1), (1, 0), (-1, 0)] := rfl

/-- `evenA4` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA4 : IsQuaternarySeq evenA4 :=
  isQuat_of_def evenA4_def rfl

/-- `evenB4` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB4 : IsQuaternarySeq evenB4 :=
  isQuat_of_def evenB4_def rfl

/-- `(evenA4, evenB4)` is a Legendre pair of length `4`. -/
theorem isLegendrePair_even_4 : IsLegendrePair evenA4 evenB4 :=
  isLP_of_def evenA4_def evenB4_def rfl

/-- Entry sum normalization `∑ j, evenA4 j = 0`. -/
theorem sum_evenA4 : ∑ j : ZMod 4, evenA4 j = 0 :=
  sum_zero_of_def evenA4_def rfl rfl

/-- Entry sum normalization `∑ j, evenB4 j = 1 + i`. -/
theorem sum_evenB4 : ∑ j : ZMod 4, evenB4 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB4_def rfl rfl

/-- First sequence `A` of the explicit length-`8` quaternary Legendre pair. -/
@[expose] def evenA8 : ZMod 8 → ℂ :=
  ofListSeq 8 [(1, 0), (1, 0), (-1, 0), (0, -1), (-1, 0), (1, 0), (-1, 0), (0, 1)]

/-- Definitional unfolding of `evenA8`. -/
theorem evenA8_def :
    evenA8 =
      ofListSeq 8 [(1, 0), (1, 0), (-1, 0), (0, -1), (-1, 0), (1, 0), (-1, 0), (0, 1)] := rfl

/-- Second sequence `B` of the explicit length-`8` quaternary Legendre pair. -/
@[expose] def evenB8 : ZMod 8 → ℂ :=
  ofListSeq 8 [(1, 0), (1, 0), (1, 0), (0, 1), (-1, 0), (1, 0), (-1, 0), (-1, 0)]

/-- Definitional unfolding of `evenB8`. -/
theorem evenB8_def :
    evenB8 =
      ofListSeq 8 [(1, 0), (1, 0), (1, 0), (0, 1), (-1, 0), (1, 0), (-1, 0), (-1, 0)] := rfl

/-- `evenA8` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA8 : IsQuaternarySeq evenA8 :=
  isQuat_of_def evenA8_def rfl

/-- `evenB8` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB8 : IsQuaternarySeq evenB8 :=
  isQuat_of_def evenB8_def rfl

/-- `(evenA8, evenB8)` is a Legendre pair of length `8`. -/
theorem isLegendrePair_even_8 : IsLegendrePair evenA8 evenB8 :=
  isLP_of_def evenA8_def evenB8_def rfl

/-- Entry sum normalization `∑ j, evenA8 j = 0`. -/
theorem sum_evenA8 : ∑ j : ZMod 8, evenA8 j = 0 :=
  sum_zero_of_def evenA8_def rfl rfl

/-- Entry sum normalization `∑ j, evenB8 j = 1 + i`. -/
theorem sum_evenB8 : ∑ j : ZMod 8, evenB8 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB8_def rfl rfl

/-- First sequence `A` of the explicit length-`12` quaternary Legendre pair. -/
@[expose] def evenA12 : ZMod 12 → ℂ :=
  ofListSeq 12 [(1, 0), (1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (-1, 0),
    (-1, 0), (0, -1), (0, 1)]

/-- Definitional unfolding of `evenA12`. -/
theorem evenA12_def :
    evenA12 =
      ofListSeq 12 [(1, 0), (1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 0), (-1, 0), (-1, 0),
        (-1, 0), (0, -1), (0, 1)] := rfl

/-- Second sequence `B` of the explicit length-`12` quaternary Legendre pair. -/
@[expose] def evenB12 : ZMod 12 → ℂ :=
  ofListSeq 12 [(1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0),
    (1, 0), (1, 0), (0, 1)]

/-- Definitional unfolding of `evenB12`. -/
theorem evenB12_def :
    evenB12 =
      ofListSeq 12 [(1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0),
        (1, 0), (1, 0), (0, 1)] := rfl

/-- `evenA12` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA12 : IsQuaternarySeq evenA12 :=
  isQuat_of_def evenA12_def rfl

/-- `evenB12` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB12 : IsQuaternarySeq evenB12 :=
  isQuat_of_def evenB12_def rfl

/-- `(evenA12, evenB12)` is a Legendre pair of length `12`. -/
theorem isLegendrePair_even_12 : IsLegendrePair evenA12 evenB12 :=
  isLP_of_def evenA12_def evenB12_def rfl

/-- Entry sum normalization `∑ j, evenA12 j = 0`. -/
theorem sum_evenA12 : ∑ j : ZMod 12, evenA12 j = 0 :=
  sum_zero_of_def evenA12_def rfl rfl

/-- Entry sum normalization `∑ j, evenB12 j = 1 + i`. -/
theorem sum_evenB12 : ∑ j : ZMod 12, evenB12 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB12_def rfl rfl

/-- First sequence `A` of the explicit length-`16` quaternary Legendre pair. -/
@[expose] def evenA16 : ZMod 16 → ℂ :=
  ofListSeq 16 [(1, 0), (1, 0), (1, 0), (-1, 0), (0, -1), (-1, 0), (0, 1), (1, 0), (0, 1),
    (-1, 0), (0, 1), (-1, 0), (0, -1), (0, -1), (0, 1), (0, -1)]

/-- Definitional unfolding of `evenA16`. -/
theorem evenA16_def :
    evenA16 =
      ofListSeq 16 [(1, 0), (1, 0), (1, 0), (-1, 0), (0, -1), (-1, 0), (0, 1), (1, 0), (0, 1),
        (-1, 0), (0, 1), (-1, 0), (0, -1), (0, -1), (0, 1), (0, -1)] := rfl

/-- Second sequence `B` of the explicit length-`16` quaternary Legendre pair. -/
@[expose] def evenB16 : ZMod 16 → ℂ :=
  ofListSeq 16 [(1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0),
    (0, 1), (0, -1), (0, -1), (-1, 0), (0, 1), (0, 1), (-1, 0)]

/-- Definitional unfolding of `evenB16`. -/
theorem evenB16_def :
    evenB16 =
      ofListSeq 16 [(1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0),
        (0, 1), (0, -1), (0, -1), (-1, 0), (0, 1), (0, 1), (-1, 0)] := rfl

/-- `evenA16` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA16 : IsQuaternarySeq evenA16 :=
  isQuat_of_def evenA16_def rfl

/-- `evenB16` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB16 : IsQuaternarySeq evenB16 :=
  isQuat_of_def evenB16_def rfl

/-- `(evenA16, evenB16)` is a Legendre pair of length `16`. -/
theorem isLegendrePair_even_16 : IsLegendrePair evenA16 evenB16 :=
  isLP_of_def evenA16_def evenB16_def rfl

/-- Entry sum normalization `∑ j, evenA16 j = 0`. -/
theorem sum_evenA16 : ∑ j : ZMod 16, evenA16 j = 0 :=
  sum_zero_of_def evenA16_def rfl rfl

/-- Entry sum normalization `∑ j, evenB16 j = 1 + i`. -/
theorem sum_evenB16 : ∑ j : ZMod 16, evenB16 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB16_def rfl rfl

/-- First sequence `A` of the explicit length-`18` quaternary Legendre pair. -/
@[expose] def evenA18 : ZMod 18 → ℂ :=
  ofListSeq 18 [(1, 0), (1, 0), (-1, 0), (0, 1), (-1, 0), (-1, 0), (0, -1), (1, 0), (-1, 0),
    (0, 1), (0, -1), (1, 0), (-1, 0), (0, -1), (1, 0), (0, -1), (0, 1), (0, 1)]

/-- Definitional unfolding of `evenA18`. -/
theorem evenA18_def :
    evenA18 =
      ofListSeq 18 [(1, 0), (1, 0), (-1, 0), (0, 1), (-1, 0), (-1, 0), (0, -1), (1, 0), (-1, 0),
        (0, 1), (0, -1), (1, 0), (-1, 0), (0, -1), (1, 0), (0, -1), (0, 1), (0, 1)] := rfl

/-- Second sequence `B` of the explicit length-`18` quaternary Legendre pair. -/
@[expose] def evenB18 : ZMod 18 → ℂ :=
  ofListSeq 18 [(1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, 0), (1, 0), (-1, 0), (1, 0),
    (0, 1), (-1, 0), (-1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (0, -1), (0, -1)]

/-- Definitional unfolding of `evenB18`. -/
theorem evenB18_def :
    evenB18 =
      ofListSeq 18 [(1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, 0), (1, 0), (-1, 0), (1, 0),
        (0, 1), (-1, 0), (-1, 0), (0, 1), (0, 1), (1, 0), (1, 0), (0, -1), (0, -1)] := rfl

/-- `evenA18` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA18 : IsQuaternarySeq evenA18 :=
  isQuat_of_def evenA18_def rfl

/-- `evenB18` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB18 : IsQuaternarySeq evenB18 :=
  isQuat_of_def evenB18_def rfl

/-- `(evenA18, evenB18)` is a Legendre pair of length `18`. -/
theorem isLegendrePair_even_18 : IsLegendrePair evenA18 evenB18 :=
  isLP_of_def evenA18_def evenB18_def rfl

/-- Entry sum normalization `∑ j, evenA18 j = 0`. -/
theorem sum_evenA18 : ∑ j : ZMod 18, evenA18 j = 0 :=
  sum_zero_of_def evenA18_def rfl rfl

/-- Entry sum normalization `∑ j, evenB18 j = 1 + i`. -/
theorem sum_evenB18 : ∑ j : ZMod 18, evenB18 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB18_def rfl rfl

/-- First sequence `A` of the explicit length-`20` quaternary Legendre pair. -/
@[expose] def evenA20 : ZMod 20 → ℂ :=
  ofListSeq 20 [(1, 0), (1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (0, -1), (0, 1), (0, 1),
    (1, 0), (0, 1), (-1, 0), (-1, 0), (0, -1), (-1, 0), (1, 0), (0, -1), (0, -1), (0, 1),
    (-1, 0)]

/-- Definitional unfolding of `evenA20`. -/
theorem evenA20_def :
    evenA20 =
      ofListSeq 20 [(1, 0), (1, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (0, -1), (0, 1), (0, 1),
        (1, 0), (0, 1), (-1, 0), (-1, 0), (0, -1), (-1, 0), (1, 0), (0, -1), (0, -1), (0, 1),
        (-1, 0)] := rfl

/-- Second sequence `B` of the explicit length-`20` quaternary Legendre pair. -/
@[expose] def evenB20 : ZMod 20 → ℂ :=
  ofListSeq 20 [(1, 0), (1, 0), (1, 0), (0, -1), (0, -1), (0, -1), (0, 1), (-1, 0), (0, -1),
    (0, 1), (0, -1), (0, 1), (1, 0), (-1, 0), (0, 1), (1, 0), (0, 1), (-1, 0), (0, 1),
    (-1, 0)]

/-- Definitional unfolding of `evenB20`. -/
theorem evenB20_def :
    evenB20 =
      ofListSeq 20 [(1, 0), (1, 0), (1, 0), (0, -1), (0, -1), (0, -1), (0, 1), (-1, 0), (0, -1),
        (0, 1), (0, -1), (0, 1), (1, 0), (-1, 0), (0, 1), (1, 0), (0, 1), (-1, 0), (0, 1),
        (-1, 0)] := rfl

/-- `evenA20` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA20 : IsQuaternarySeq evenA20 :=
  isQuat_of_def evenA20_def rfl

/-- `evenB20` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB20 : IsQuaternarySeq evenB20 :=
  isQuat_of_def evenB20_def rfl

/-- `(evenA20, evenB20)` is a Legendre pair of length `20`. -/
theorem isLegendrePair_even_20 : IsLegendrePair evenA20 evenB20 :=
  isLP_of_def evenA20_def evenB20_def rfl

/-- Entry sum normalization `∑ j, evenA20 j = 0`. -/
theorem sum_evenA20 : ∑ j : ZMod 20, evenA20 j = 0 :=
  sum_zero_of_def evenA20_def rfl rfl

/-- Entry sum normalization `∑ j, evenB20 j = 1 + i`. -/
theorem sum_evenB20 : ∑ j : ZMod 20, evenB20 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB20_def rfl rfl

/-- First sequence `A` of the explicit length-`22` quaternary Legendre pair. -/
@[expose] def evenA22 : ZMod 22 → ℂ :=
  ofListSeq 22 [(1, 0), (1, 0), (1, 0), (1, 0), (-1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0),
    (1, 0), (-1, 0), (0, -1), (0, 1), (1, 0), (-1, 0), (-1, 0), (0, -1), (0, 1), (0, -1),
    (0, -1), (0, 1), (0, 1)]

/-- Definitional unfolding of `evenA22`. -/
theorem evenA22_def :
    evenA22 =
      ofListSeq 22 [(1, 0), (1, 0), (1, 0), (1, 0), (-1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0),
        (1, 0), (-1, 0), (0, -1), (0, 1), (1, 0), (-1, 0), (-1, 0), (0, -1), (0, 1), (0, -1),
        (0, -1), (0, 1), (0, 1)] := rfl

/-- Second sequence `B` of the explicit length-`22` quaternary Legendre pair. -/
@[expose] def evenB22 : ZMod 22 → ℂ :=
  ofListSeq 22 [(1, 0), (1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (0, -1),
    (1, 0), (0, -1), (0, 1), (0, 1), (0, 1), (-1, 0), (0, -1), (-1, 0), (0, 1), (0, -1),
    (-1, 0), (0, 1), (-1, 0)]

/-- Definitional unfolding of `evenB22`. -/
theorem evenB22_def :
    evenB22 =
      ofListSeq 22 [(1, 0), (1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0), (0, -1),
        (1, 0), (0, -1), (0, 1), (0, 1), (0, 1), (-1, 0), (0, -1), (-1, 0), (0, 1), (0, -1),
        (-1, 0), (0, 1), (-1, 0)] := rfl

/-- `evenA22` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA22 : IsQuaternarySeq evenA22 :=
  isQuat_of_def evenA22_def rfl

/-- `evenB22` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB22 : IsQuaternarySeq evenB22 :=
  isQuat_of_def evenB22_def rfl

/-- `(evenA22, evenB22)` is a Legendre pair of length `22`. -/
theorem isLegendrePair_even_22 : IsLegendrePair evenA22 evenB22 :=
  isLP_of_def evenA22_def evenB22_def rfl

/-- Entry sum normalization `∑ j, evenA22 j = 0`. -/
theorem sum_evenA22 : ∑ j : ZMod 22, evenA22 j = 0 :=
  sum_zero_of_def evenA22_def rfl rfl

/-- Entry sum normalization `∑ j, evenB22 j = 1 + i`. -/
theorem sum_evenB22 : ∑ j : ZMod 22, evenB22 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB22_def rfl rfl

/-- First sequence `A` of the explicit length-`24` quaternary Legendre pair. -/
@[expose] def evenA24 : ZMod 24 → ℂ :=
  ofListSeq 24 [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0),
    (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0),
    (-1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0)]

/-- Definitional unfolding of `evenA24`. -/
theorem evenA24_def :
    evenA24 =
      ofListSeq 24 [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (-1, 0), (1, 0), (1, 0), (-1, 0),
        (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0),
        (-1, 0), (-1, 0), (1, 0), (-1, 0), (-1, 0)] := rfl

/-- Second sequence `B` of the explicit length-`24` quaternary Legendre pair. -/
@[expose] def evenB24 : ZMod 24 → ℂ :=
  ofListSeq 24 [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 1), (-1, 0), (-1, 0), (0, -1),
    (1, 0), (-1, 0), (0, 1), (1, 0), (-1, 0), (0, -1), (-1, 0), (1, 0), (0, 1), (-1, 0),
    (1, 0), (0, -1), (-1, 0), (-1, 0), (0, 1)]

/-- Definitional unfolding of `evenB24`. -/
theorem evenB24_def :
    evenB24 =
      ofListSeq 24 [(1, 0), (1, 0), (1, 0), (1, 0), (1, 0), (0, 1), (-1, 0), (-1, 0), (0, -1),
        (1, 0), (-1, 0), (0, 1), (1, 0), (-1, 0), (0, -1), (-1, 0), (1, 0), (0, 1), (-1, 0),
        (1, 0), (0, -1), (-1, 0), (-1, 0), (0, 1)] := rfl

/-- `evenA24` is a quaternary sequence. -/
theorem isQuaternarySeq_evenA24 : IsQuaternarySeq evenA24 :=
  isQuat_of_def evenA24_def rfl

/-- `evenB24` is a quaternary sequence. -/
theorem isQuaternarySeq_evenB24 : IsQuaternarySeq evenB24 :=
  isQuat_of_def evenB24_def rfl

/-- `(evenA24, evenB24)` is a Legendre pair of length `24`. -/
theorem isLegendrePair_even_24 : IsLegendrePair evenA24 evenB24 :=
  isLP_of_def evenA24_def evenB24_def rfl

/-- Entry sum normalization `∑ j, evenA24 j = 0`. -/
theorem sum_evenA24 : ∑ j : ZMod 24, evenA24 j = 0 :=
  sum_zero_of_def evenA24_def rfl rfl

/-- Entry sum normalization `∑ j, evenB24 j = 1 + i`. -/
theorem sum_evenB24 : ∑ j : ZMod 24, evenB24 j = 1 + Complex.I :=
  sum_one_add_I_of_def evenB24_def rfl rfl

end ExplicitPairs

/-! ### 3. Exact `(PSD(A, ℓ / 2), PSD(B, ℓ / 2))` and `(PSD(A, ℓ / 4), PSD(B, ℓ / 4))` Tables -/

section PsdTables

/-- Exact half-length PSD pair for `ℓ = 2`: `(PSD(A, 1), PSD(B, 1)) = (4, 2)`. -/
theorem psd_even_half_2 :
    psd evenA2 ((2 / 2 : ℕ) : ZMod 2) = 4 ∧ psd evenB2 ((2 / 2 : ℕ) : ZMod 2) = 2 :=
  ⟨psd_half_ofListSeq evenA2_def (by decide) 4 rfl,
    psd_half_ofListSeq evenB2_def (by decide) 2 rfl⟩

/-- Exact half-length PSD pair for `ℓ = 4`: `(PSD(A, 2), PSD(B, 2)) = (0, 10)`. -/
theorem psd_even_half_4 :
    psd evenA4 ((4 / 2 : ℕ) : ZMod 4) = 0 ∧ psd evenB4 ((4 / 2 : ℕ) : ZMod 4) = 10 :=
  ⟨by simpa using psd_half_ofListSeq evenA4_def (by decide) 0 rfl,
    psd_half_ofListSeq evenB4_def (by decide) 10 rfl⟩

/-- Exact half-length PSD pair for `ℓ = 8`: `(PSD(A, 4), PSD(B, 4)) = (16, 2)`. -/
theorem psd_even_half_8 :
    psd evenA8 ((8 / 2 : ℕ) : ZMod 8) = 16 ∧ psd evenB8 ((8 / 2 : ℕ) : ZMod 8) = 2 :=
  ⟨psd_half_ofListSeq evenA8_def (by decide) 16 rfl,
    psd_half_ofListSeq evenB8_def (by decide) 2 rfl⟩

/-- Exact half-length PSD pair for `ℓ = 12`: `(PSD(A, 6), PSD(B, 6)) = (16, 10)`. -/
theorem psd_even_half_12 :
    psd evenA12 ((12 / 2 : ℕ) : ZMod 12) = 16 ∧ psd evenB12 ((12 / 2 : ℕ) : ZMod 12) = 10 :=
  ⟨psd_half_ofListSeq evenA12_def (by decide) 16 rfl,
    psd_half_ofListSeq evenB12_def (by decide) 10 rfl⟩

/-- Exact half-length PSD pair for `ℓ = 16`: `(PSD(A, 8), PSD(B, 8)) = (32, 2)`. -/
theorem psd_even_half_16 :
    psd evenA16 ((16 / 2 : ℕ) : ZMod 16) = 32 ∧ psd evenB16 ((16 / 2 : ℕ) : ZMod 16) = 2 :=
  ⟨psd_half_ofListSeq evenA16_def (by decide) 32 rfl,
    psd_half_ofListSeq evenB16_def (by decide) 2 rfl⟩

/-- Exact half-length PSD pair for `ℓ = 18`: `(PSD(A, 9), PSD(B, 9)) = (20, 18)`. -/
theorem psd_even_half_18 :
    psd evenA18 ((18 / 2 : ℕ) : ZMod 18) = 20 ∧ psd evenB18 ((18 / 2 : ℕ) : ZMod 18) = 18 :=
  ⟨psd_half_ofListSeq evenA18_def (by decide) 20 rfl,
    psd_half_ofListSeq evenB18_def (by decide) 18 rfl⟩

/-- Exact half-length PSD pair for `ℓ = 20`: `(PSD(A, 10), PSD(B, 10)) = (16, 26)`. -/
theorem psd_even_half_20 :
    psd evenA20 ((20 / 2 : ℕ) : ZMod 20) = 16 ∧ psd evenB20 ((20 / 2 : ℕ) : ZMod 20) = 26 :=
  ⟨psd_half_ofListSeq evenA20_def (by decide) 16 rfl,
    psd_half_ofListSeq evenB20_def (by decide) 26 rfl⟩

/-- Exact half-length PSD pair for `ℓ = 22`: `(PSD(A, 11), PSD(B, 11)) = (36, 10)`. -/
theorem psd_even_half_22 :
    psd evenA22 ((22 / 2 : ℕ) : ZMod 22) = 36 ∧ psd evenB22 ((22 / 2 : ℕ) : ZMod 22) = 10 :=
  ⟨psd_half_ofListSeq evenA22_def (by decide) 36 rfl,
    psd_half_ofListSeq evenB22_def (by decide) 10 rfl⟩

/-- Exact half-length PSD pair for `ℓ = 24`: `(PSD(A, 12), PSD(B, 12)) = (0, 50)`. -/
theorem psd_even_half_24 :
    psd evenA24 ((24 / 2 : ℕ) : ZMod 24) = 0 ∧ psd evenB24 ((24 / 2 : ℕ) : ZMod 24) = 50 :=
  ⟨by simpa using psd_half_ofListSeq evenA24_def (by decide) 0 rfl,
    psd_half_ofListSeq evenB24_def (by decide) 50 rfl⟩

/-- Exact quarter-length PSD pair for `ℓ = 4`: `(PSD(A, 1), PSD(B, 1)) = (8, 2)`. -/
theorem psd_even_quarter_4 :
    psd evenA4 ((4 / 4 : ℕ) : ZMod 4) = 8 ∧ psd evenB4 ((4 / 4 : ℕ) : ZMod 4) = 2 :=
  ⟨psd_quarter_ofListSeq evenA4_def (by decide) 8 rfl,
    psd_quarter_ofListSeq evenB4_def (by decide) 2 rfl⟩

/-- Exact quarter-length PSD pair for `ℓ = 8`: `(PSD(A, 2), PSD(B, 2)) = (8, 10)`. -/
theorem psd_even_quarter_8 :
    psd evenA8 ((8 / 4 : ℕ) : ZMod 8) = 8 ∧ psd evenB8 ((8 / 4 : ℕ) : ZMod 8) = 10 :=
  ⟨psd_quarter_ofListSeq evenA8_def (by decide) 8 rfl,
    psd_quarter_ofListSeq evenB8_def (by decide) 10 rfl⟩

/-- Exact quarter-length PSD pair for `ℓ = 12`: `(PSD(A, 3), PSD(B, 3)) = (16, 10)`. -/
theorem psd_even_quarter_12 :
    psd evenA12 ((12 / 4 : ℕ) : ZMod 12) = 16 ∧ psd evenB12 ((12 / 4 : ℕ) : ZMod 12) = 10 :=
  ⟨psd_quarter_ofListSeq evenA12_def (by decide) 16 rfl,
    psd_quarter_ofListSeq evenB12_def (by decide) 10 rfl⟩

/-- Exact quarter-length PSD pair for `ℓ = 16`: `(PSD(A, 4), PSD(B, 4)) = (16, 18)`. -/
theorem psd_even_quarter_16 :
    psd evenA16 ((16 / 4 : ℕ) : ZMod 16) = 16 ∧ psd evenB16 ((16 / 4 : ℕ) : ZMod 16) = 18 :=
  ⟨psd_quarter_ofListSeq evenA16_def (by decide) 16 rfl,
    psd_quarter_ofListSeq evenB16_def (by decide) 18 rfl⟩

/-- Exact quarter-length PSD pair for `ℓ = 20`: `(PSD(A, 5), PSD(B, 5)) = (32, 10)`. -/
theorem psd_even_quarter_20 :
    psd evenA20 ((20 / 4 : ℕ) : ZMod 20) = 32 ∧ psd evenB20 ((20 / 4 : ℕ) : ZMod 20) = 10 :=
  ⟨psd_quarter_ofListSeq evenA20_def (by decide) 32 rfl,
    psd_quarter_ofListSeq evenB20_def (by decide) 10 rfl⟩

/-- Exact quarter-length PSD pair for `ℓ = 24`: `(PSD(A, 6), PSD(B, 6)) = (0, 50)`. -/
theorem psd_even_quarter_24 :
    psd evenA24 ((24 / 4 : ℕ) : ZMod 24) = 0 ∧ psd evenB24 ((24 / 4 : ℕ) : ZMod 24) = 50 :=
  ⟨by simpa using psd_quarter_ofListSeq evenA24_def (by decide) 0 rfl,
    psd_quarter_ofListSeq evenB24_def (by decide) 50 rfl⟩

end PsdTables

/-! ### 4. Section 4 Remark 1, 2, and 3 Concrete Witnesses and Formalization Notes -/

section RemarksWitnesses

private lemma zmod_six_cases (j : ZMod 6) :
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
  rcases j with ⟨k, hk⟩
  interval_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private lemma psd_compress_six_one_two_of_intList {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ)
    {A : ZMod ℓ → ℂ} {a0 a1 a2 a3 a4 a5 : ℤ}
    (hc : compress h6 A =
      ofListSeq 6 [(a0, 0), (a1, 0), (a2, 0), (a3, 0), (a4, 0), (a5, 0)]) (n1 n2 : ℕ)
    (hn1 : (a4 - a1 + a5 - a2) ^ 2 - (a4 - a1 + a5 - a2) * (a0 - a3 + a5 - a2) +
      (a0 - a3 + a5 - a2) ^ 2 = (n1 : ℤ))
    (hn2 : ((a0 + a3) - (a2 + a5)) ^ 2 - ((a0 + a3) - (a2 + a5)) * ((a1 + a4) - (a2 + a5)) +
      ((a1 + a4) - (a2 + a5)) ^ 2 = (n2 : ℤ)) :
    psd (compress h6 A) 1 = (n1 : ℝ) ∧ psd (compress h6 A) 2 = (n2 : ℝ) := by
  have hcast (k : ℕ) (hk : k < 6) :
      compress h6 A (k : ZMod 6) =
        ((([(a0, 0), (a1, 0), (a2, 0), (a3, 0), (a4, 0), (a5, 0)][k]?.getD (0, 0)).1 : ℤ) :
          ℂ) := by
    rw [hc, ofListSeq_natCast_of_lt 6 _ hk]
    interval_cases k <;> simp
  have hv0 : compress h6 A 0 = (a0 : ℂ) := hcast 0 (by decide)
  have hv1 : compress h6 A 1 = (a1 : ℂ) := hcast 1 (by decide)
  have hv2 : compress h6 A 2 = (a2 : ℂ) := hcast 2 (by decide)
  have hv3 : compress h6 A 3 = (a3 : ℂ) := hcast 3 (by decide)
  have hv4 : compress h6 A 4 = (a4 : ℂ) := hcast 4 (by decide)
  have hv5 : compress h6 A 5 = (a5 : ℂ) := hcast 5 (by decide)
  have h3 : 3 ∣ ℓ := dvd_trans (by decide : 3 ∣ 6) h6
  have hpsd1 := (psd_compress_six_one_of_sub_eq_intCast h6
    (a := a0 - a3 + a5 - a2) (b := a4 - a1 + a5 - a2)
    (by rw [hv0, hv3, hv5, hv2]; push_cast; rfl)
    (by rw [hv4, hv1, hv5, hv2]; push_cast; rfl)).1
  have hc3 (k : ℕ) (hk : k < 3) : compress h3 A (k : ZMod 3) =
      compress h6 A (k : ZMod 6) + compress h6 A ((k + 3 : ℕ) : ZMod 6) := by
    rw [compress_dvd_apply h3 h6 (by decide : 3 ∣ 6) A (k : ZMod 3),
      show (6 / 3 : ℕ) = 2 by decide, Fin.sum_univ_two, val_natCast_of_lt hk]
    simp only [Fin.val_zero, mul_zero, add_zero, Fin.val_one, mul_one]
  have hw0 : compress h3 A 0 = ((a0 + a3 : ℤ) : ℂ) := by
    rw [show (0 : ZMod 3) = ((0 : ℕ) : ZMod 3) from rfl, hc3 0 (by decide),
      show ((0 : ℕ) : ZMod 6) = 0 from rfl, show ((0 + 3 : ℕ) : ZMod 6) = 3 from rfl, hv0, hv3]
    push_cast
    rfl
  have hw1 : compress h3 A 1 = ((a1 + a4 : ℤ) : ℂ) := by
    rw [show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) from rfl, hc3 1 (by decide),
      show ((1 : ℕ) : ZMod 6) = 1 from rfl, show ((1 + 3 : ℕ) : ZMod 6) = 4 from rfl, hv1, hv4]
    push_cast
    rfl
  have hw2 : compress h3 A 2 = ((a2 + a5 : ℤ) : ℂ) := by
    rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) from rfl, hc3 2 (by decide),
      show ((2 : ℕ) : ZMod 6) = 2 from rfl, show ((2 + 3 : ℕ) : ZMod 6) = 5 from rfl, hv2, hv5]
    push_cast
    rfl
  have hpsd3 := (psd_compress_three_of_sub_eq_intCast h3
    (a := (a0 + a3) - (a2 + a5)) (b := (a1 + a4) - (a2 + a5))
    (by rw [hw0, hw2]; push_cast; rfl)
    (by rw [hw1, hw2]; push_cast; rfl)).1
  have hmul : 2 * (ℓ / 6) = ℓ / 3 := by obtain ⟨k, rfl⟩ := h6; omega
  have hpsd2_eq : psd (compress h6 A) 2 = psd (compress h3 A) 1 := by
    rw [show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) from rfl,
      show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) from rfl,
      psd_compress h6 A 2, psd_compress h3 A 1, one_mul, hmul]
  refine ⟨?_, ?_⟩
  · rw [hpsd1]
    exact_mod_cast hn1
  · rw [hpsd2_eq, hpsd3]
    exact_mod_cast hn2

private lemma remark2_cond2_of_compress_six {ℓ : ℕ} [NeZero ℓ] (h6 : 6 ∣ ℓ) {A : ZMod ℓ → ℂ}
    {xs : List (ℤ × ℤ)} (hc : compress h6 A = ofListSeq 6 xs)
    (heq :
      ((xs[4]?.getD (0, 0)).1 + (xs[5]?.getD (0, 0)).1,
          (xs[4]?.getD (0, 0)).2 + (xs[5]?.getD (0, 0)).2) =
        ((xs[1]?.getD (0, 0)).1 + (xs[2]?.getD (0, 0)).1,
          (xs[1]?.getD (0, 0)).2 + (xs[2]?.getD (0, 0)).2)) :
    compress h6 A 4 + compress h6 A 5 = compress h6 A 1 + compress h6 A 2 := by
  let p1 : ℤ × ℤ := xs[1]?.getD (0, 0)
  let p2 : ℤ × ℤ := xs[2]?.getD (0, 0)
  let p4 : ℤ × ℤ := xs[4]?.getD (0, 0)
  let p5 : ℤ × ℤ := xs[5]?.getD (0, 0)
  rw [hc,
    show (4 : ZMod 6) = ((4 : ℕ) : ZMod 6) from rfl,
    show (5 : ZMod 6) = ((5 : ℕ) : ZMod 6) from rfl,
    show (1 : ZMod 6) = ((1 : ℕ) : ZMod 6) from rfl,
    show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) from rfl,
    ofListSeq_natCast_of_lt 6 xs (by decide), ofListSeq_natCast_of_lt 6 xs (by decide),
    ofListSeq_natCast_of_lt 6 xs (by decide), ofListSeq_natCast_of_lt 6 xs (by decide)]
  change (p4.1 : ℂ) + (p4.2 : ℂ) * Complex.I + ((p5.1 : ℂ) + (p5.2 : ℂ) * Complex.I) =
    (p1.1 : ℂ) + (p1.2 : ℂ) * Complex.I + ((p2.1 : ℂ) + (p2.2 : ℂ) * Complex.I)
  have hre : p4.1 + p5.1 = p1.1 + p2.1 := congrArg Prod.fst heq
  have him : p4.2 + p5.2 = p1.2 + p2.2 := congrArg Prod.snd heq
  calc
    (p4.1 : ℂ) + (p4.2 : ℂ) * Complex.I + ((p5.1 : ℂ) + (p5.2 : ℂ) * Complex.I)
        = ((p4.1 + p5.1 : ℤ) : ℂ) + ((p4.2 + p5.2 : ℤ) : ℂ) * Complex.I := by
          push_cast; ring
    _ = ((p1.1 + p2.1 : ℤ) : ℂ) + ((p1.2 + p2.2 : ℤ) : ℂ) * Complex.I := by rw [hre, him]
    _ = (p1.1 : ℂ) + (p1.2 : ℂ) * Complex.I + ((p2.1 : ℂ) + (p2.2 : ℂ) * Complex.I) := by
          push_cast; ring

/-- Explicit `ofListSeq` presentation of `decompressedA 3 1 = [1, 1, -1, -1, 1, -1]`. -/
theorem decompressedA_three_one_eq :
    decompressedA 3 1 = ofListSeq 6 [(1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0)] := by
  have hleg2 : legendreSym 3 2 = -1 := by
    rw [legendreSym.at_two (p := 3) (by decide)]
    decide
  funext j
  rcases zmod_six_cases j with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [decompressedA_zero, ofListSeq_zero]
    simp
  · rw [decompressedA_apply_of_ne 1 (by decide) (by decide),
      show (1 : ZMod 6).val % 3 = 1 from rfl, Nat.cast_one, legendreSym.at_one,
      show (1 : ZMod 6) = ((1 : ℕ) : ZMod 6) from rfl, ofListSeq_natCast_of_lt 6 _ (by decide)]
    simp
  · rw [decompressedA_apply_of_ne 1 (by decide) (by decide),
      show (2 : ZMod 6).val % 3 = 2 from rfl, show ((2 : ℕ) : ℤ) = 2 from rfl, hleg2,
      show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) from rfl, ofListSeq_natCast_of_lt 6 _ (by decide)]
    simp
  · change decompressedA 3 1 ((3 : ℕ) : ZMod (2 * 3)) =
      ofListSeq 6 [(1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0)] 3
    rw [decompressedA_half, show (3 : ZMod 6) = ((3 : ℕ) : ZMod 6) from rfl,
      ofListSeq_natCast_of_lt 6 _ (by decide)]
    simp
  · rw [decompressedA_apply_of_ne 1 (by decide) (by decide),
      show (4 : ZMod 6).val % 3 = 1 from rfl, Nat.cast_one, legendreSym.at_one,
      show (4 : ZMod 6) = ((4 : ℕ) : ZMod 6) from rfl, ofListSeq_natCast_of_lt 6 _ (by decide)]
    simp
  · rw [decompressedA_apply_of_ne 1 (by decide) (by decide),
      show (5 : ZMod 6).val % 3 = 2 from rfl, show ((2 : ℕ) : ℤ) = 2 from rfl, hleg2,
      show (5 : ZMod 6) = ((5 : ℕ) : ZMod 6) from rfl, ofListSeq_natCast_of_lt 6 _ (by decide)]
    simp

/-- For `ℓ = 6`, the `6`-compression of `decompressedA 3 1` is `[1, 1, -1, -1, 1, -1]`. -/
theorem compress_six_decompressedA_three_one :
    compress (by decide : 6 ∣ 6) (decompressedA 3 1) =
      ofListSeq 6 [(1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0)] := by
  rw [decompressedA_three_one_eq, compress_ofListSeq (by decide : 6 ∣ 6)]
  rfl

/-- For `ℓ = 6`, `(PSD(A_6, 1), PSD(A_6, 2)) = (4, 12)` for `A = decompressedA 3 1`. -/
theorem psd_compress_six_decompressedA_three_one :
    psd (compress (by decide : 6 ∣ 6) (decompressedA 3 1)) 1 = 4 ∧
      psd (compress (by decide : 6 ∣ 6) (decompressedA 3 1)) 2 = 12 :=
  psd_compress_six_one_two_of_intList (by decide : 6 ∣ 6)
    compress_six_decompressedA_three_one 4 12 (by norm_num) (by norm_num)

/-- Secondary `6`-compression equality condition `a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)` for
`ℓ = 6` (`decompressedA 3 1`). -/
theorem remark2_cond2_decompressedA_three_one :
    compress (by decide : 6 ∣ 6) (decompressedA 3 1) 4 +
        compress (by decide : 6 ∣ 6) (decompressedA 3 1) 5 =
      compress (by decide : 6 ∣ 6) (decompressedA 3 1) 1 +
        compress (by decide : 6 ∣ 6) (decompressedA 3 1) 2 :=
  remark2_cond2_of_compress_six (by decide : 6 ∣ 6) compress_six_decompressedA_three_one rfl

/-- For `ℓ = 12`, the `6`-compression of `evenA12` is `[2, 0, 0, -2, 0, 0]`. -/
theorem compress_six_evenA12 :
    compress (by decide : 6 ∣ 12) evenA12 =
      ofListSeq 6 [(2, 0), (0, 0), (0, 0), (-2, 0), (0, 0), (0, 0)] := by
  rw [evenA12_def, compress_ofListSeq (by decide : 6 ∣ 12)]
  rfl

/-- For `ℓ = 12`, `PSD(A_6, 1) = 16` for `A = evenA12`. -/
theorem psd_compress_six_evenA12_one :
    psd (compress (by decide : 6 ∣ 12) evenA12) 1 = 16 :=
  (psd_compress_six_one_two_of_intList (by decide : 6 ∣ 12) compress_six_evenA12
    16 0 (by norm_num) (by norm_num)).1

/-- For `ℓ = 12`, `PSD(A_6, 2) = 0` for `A = evenA12`. -/
theorem psd_compress_six_evenA12_two :
    psd (compress (by decide : 6 ∣ 12) evenA12) 2 = 0 := by
  simpa using (psd_compress_six_one_two_of_intList (by decide : 6 ∣ 12) compress_six_evenA12
    16 0 (by norm_num) (by norm_num)).2

/-- Compiling witness showing that the balanced quaternary Legendre pair `(evenA12, evenB12)` has
`A_6 = [2, 0, 0, -2, 0, 0]` and `PSD(A_6, 1) = 16`, while `PSD(A_6, 2) ≠ 16`. -/
theorem psd_compress_six_evenA12_two_ne_sixteen :
    psd (compress (by decide : 6 ∣ 12) evenA12) 2 ≠ 16 := by
  rw [psd_compress_six_evenA12_two]
  norm_num

/-- Both `3`- and `6`-compression equality conditions `a_2^(3) = a_1^(3)` and
`a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)` hold for `ℓ = 12` (`evenA12`). -/
theorem remark2_evenA12 :
    compress (by decide : 3 ∣ 12) evenA12 2 = compress (by decide : 3 ∣ 12) evenA12 1 ∧
      compress (by decide : 6 ∣ 12) evenA12 4 + compress (by decide : 6 ∣ 12) evenA12 5 =
        compress (by decide : 6 ∣ 12) evenA12 1 + compress (by decide : 6 ∣ 12) evenA12 2 := by
  refine ⟨?_, remark2_cond2_of_compress_six (by decide : 6 ∣ 12) compress_six_evenA12 rfl⟩
  have hc3 : compress (by decide : 3 ∣ 12) evenA12 =
      ofListSeq 3 [(0, 0), (0, 0), (0, 0)] := by
    rw [evenA12_def, compress_ofListSeq (by decide : 3 ∣ 12)]
    rfl
  rw [hc3, show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) from rfl,
    show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) from rfl]
  simp only [ofListSeq_natCast]
  norm_num

/-- For `ℓ = 24`, the `6`-compression of `evenA24` is `[2, 0, -2, 2, 0, -2]`. -/
theorem compress_six_evenA24 :
    compress (by decide : 6 ∣ 24) evenA24 =
      ofListSeq 6 [(2, 0), (0, 0), (-2, 0), (2, 0), (0, 0), (-2, 0)] := by
  rw [evenA24_def, compress_ofListSeq (by decide : 6 ∣ 24)]
  rfl

/-- For `ℓ = 24`, `(PSD(A_6, 1), PSD(A_6, 2)) = (0, 48)` for `A = evenA24`. -/
theorem psd_compress_six_evenA24 :
    psd (compress (by decide : 6 ∣ 24) evenA24) 1 = 0 ∧
      psd (compress (by decide : 6 ∣ 24) evenA24) 2 = 48 := by
  simpa using psd_compress_six_one_two_of_intList (by decide : 6 ∣ 24) compress_six_evenA24
    0 48 (by norm_num) (by norm_num)

/-- Secondary `6`-compression equality condition `a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)` for
`ℓ = 24` (`evenA24`). -/
theorem remark2_cond2_evenA24 :
    compress (by decide : 6 ∣ 24) evenA24 4 + compress (by decide : 6 ∣ 24) evenA24 5 =
      compress (by decide : 6 ∣ 24) evenA24 1 + compress (by decide : 6 ∣ 24) evenA24 2 :=
  remark2_cond2_of_compress_six (by decide : 6 ∣ 24) compress_six_evenA24 rfl

/-- Compiling witness showing that `evenA24` satisfies `a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)`,
yet `PSD(A_6, 1) = (0 : ℕ)` is divisible by the prime `3 ≡ 3 (mod 4)`, while
`¬ 3 ∣ Nat.sqfreeCore 0`. -/
theorem evenA24_psd_compress_six_zero_div_three :
    Nat.Prime 3 ∧ 3 % 4 = 3 ∧
      psd (compress (by decide : 6 ∣ 24) evenA24) 1 = ((0 : ℕ) : ℝ) ∧
      3 ∣ (0 : ℕ) ∧ ¬ 3 ∣ Nat.sqfreeCore 0 := by
  refine ⟨Nat.prime_three, rfl, by simpa using psd_compress_six_evenA24.1, dvd_zero 3, ?_⟩
  rw [Nat.sqfreeCore_zero]
  exact Nat.prime_three.not_dvd_one

/-- Concrete counterexample to the literal unqualified claim at `main.tex` line 532:
there exist `ℓ` divisible by `6` and a balanced quaternary Legendre pair `(A, B)` satisfying
`a_4^(6) + a_5^(6) = a_1^(6) + a_2^(6)` such that `PSD(A_6, 1)` is a natural number divisible
by a prime `q ≡ 3 (mod 4)` (namely `ℓ = 24`, `(evenA24, evenB24)`, `PSD(A_6, 1) = 0`,
`q = 3`). -/
theorem remark2_second_cond_without_sqfree_false :
    ∃ (ℓ : ℕ) (_ : NeZero ℓ) (h6 : 6 ∣ ℓ) (A B : ZMod ℓ → ℂ),
      IsQuaternarySeq A ∧ IsQuaternarySeq B ∧ IsLegendrePair A B ∧
        ∑ j : ZMod ℓ, A j = 0 ∧ ∑ j : ZMod ℓ, B j = 1 + Complex.I ∧
        compress h6 A 4 + compress h6 A 5 = compress h6 A 1 + compress h6 A 2 ∧
        ∃ n : ℕ, psd (compress h6 A) 1 = (n : ℝ) ∧
          ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ n :=
  ⟨24, ⟨by decide⟩, by decide, evenA24, evenB24,
    isQuaternarySeq_evenA24, isQuaternarySeq_evenB24, isLegendrePair_even_24,
    sum_evenA24, sum_evenB24, remark2_cond2_evenA24,
    0, by simpa using psd_compress_six_evenA24.1, 3, Nat.prime_three, rfl, dvd_zero 3⟩

/-- For `ℓ = 18`, the `3`-compression of `evenA18` is `[0, 1 - i, -1 + i]`. -/
theorem compress_three_evenA18 :
    compress (by decide : 3 ∣ 18) evenA18 = ofListSeq 3 [(0, 0), (1, -1), (-1, 1)] := by
  rw [evenA18_def, compress_ofListSeq (by decide : 3 ∣ 18)]
  rfl

/-- For `ℓ = 18`, `PSD(A_3, 1) = 6` for `A = evenA18`. -/
theorem psd_compress_three_evenA18 :
    psd (compress (by decide : 3 ∣ 18) evenA18) 1 = 6 := by
  have h0 : compress (by decide : 3 ∣ 18) evenA18 0 = 0 := by
    rw [compress_three_evenA18, ofListSeq_zero]
    norm_num
  have h1 : compress (by decide : 3 ∣ 18) evenA18 1 =
      ((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I := by
    rw [compress_three_evenA18, show (1 : ZMod 3) = ((1 : ℕ) : ZMod 3) from rfl,
      ofListSeq_natCast_of_lt 3 _ (by decide)]
    norm_num
  have h2 : compress (by decide : 3 ∣ 18) evenA18 2 =
      -(((1 : ℤ) : ℂ) + ((-1 : ℤ) : ℂ) * Complex.I) := by
    rw [compress_three_evenA18, show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) from rfl,
      ofListSeq_natCast_of_lt 3 _ (by decide)]
    norm_num
    ring
  rw [psd_compress_three_seed (by decide : 3 ∣ 18) (a := 1) (b := -1) h0 h1 h2]
  norm_num

end RemarksWitnesses

/-! ### 5. Quaternary (`2 * ℓ + 2`) and Binary (`4 * ℓ + 4`) Hadamard Matrices -/

section WitnessHadamard

/-- Quaternary Hadamard matrix of order `2 * 2 + 2 = 6` from `(evenA2, evenB2)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_2 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA2 evenB2) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA2
    isQuaternarySeq_evenB2 isLegendrePair_even_2 sum_evenA2 sum_evenB2

/-- Binary Hadamard matrix of order `4 * 2 + 4 = 12` from `(evenA2, evenB2)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_2 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA2 evenB2) :
        Matrix (Fin (4 * 2 + 4)) (Fin (4 * 2 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_2

/-- Quaternary Hadamard matrix of order `2 * 4 + 2 = 10` from `(evenA4, evenB4)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_4 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA4 evenB4) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA4
    isQuaternarySeq_evenB4 isLegendrePair_even_4 sum_evenA4 sum_evenB4

/-- Binary Hadamard matrix of order `4 * 4 + 4 = 20` from `(evenA4, evenB4)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_4 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA4 evenB4) :
        Matrix (Fin (4 * 4 + 4)) (Fin (4 * 4 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_4

/-- Quaternary Hadamard matrix of order `2 * 8 + 2 = 18` from `(evenA8, evenB8)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_8 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA8 evenB8) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA8
    isQuaternarySeq_evenB8 isLegendrePair_even_8 sum_evenA8 sum_evenB8

/-- Binary Hadamard matrix of order `4 * 8 + 4 = 36` from `(evenA8, evenB8)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_8 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA8 evenB8) :
        Matrix (Fin (4 * 8 + 4)) (Fin (4 * 8 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_8

/-- Quaternary Hadamard matrix of order `2 * 12 + 2 = 26` from `(evenA12, evenB12)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_12 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA12 evenB12) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA12
    isQuaternarySeq_evenB12 isLegendrePair_even_12 sum_evenA12 sum_evenB12

/-- Binary Hadamard matrix of order `4 * 12 + 4 = 52` from `(evenA12, evenB12)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_12 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA12 evenB12) :
        Matrix (Fin (4 * 12 + 4)) (Fin (4 * 12 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_12

/-- Quaternary Hadamard matrix of order `2 * 16 + 2 = 34` from `(evenA16, evenB16)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_16 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA16 evenB16) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA16
    isQuaternarySeq_evenB16 isLegendrePair_even_16 sum_evenA16 sum_evenB16

/-- Binary Hadamard matrix of order `4 * 16 + 4 = 68` from `(evenA16, evenB16)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_16 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA16 evenB16) :
        Matrix (Fin (4 * 16 + 4)) (Fin (4 * 16 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_16

/-- Quaternary Hadamard matrix of order `2 * 18 + 2 = 38` from `(evenA18, evenB18)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_18 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA18 evenB18) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA18
    isQuaternarySeq_evenB18 isLegendrePair_even_18 sum_evenA18 sum_evenB18

/-- Binary Hadamard matrix of order `4 * 18 + 4 = 76` from `(evenA18, evenB18)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_18 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA18 evenB18) :
        Matrix (Fin (4 * 18 + 4)) (Fin (4 * 18 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_18

/-- Quaternary Hadamard matrix of order `2 * 20 + 2 = 42` from `(evenA20, evenB20)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_20 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA20 evenB20) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA20
    isQuaternarySeq_evenB20 isLegendrePair_even_20 sum_evenA20 sum_evenB20

/-- Binary Hadamard matrix of order `4 * 20 + 4 = 84` from `(evenA20, evenB20)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_20 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA20 evenB20) :
        Matrix (Fin (4 * 20 + 4)) (Fin (4 * 20 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_20

/-- Quaternary Hadamard matrix of order `2 * 22 + 2 = 46` from `(evenA22, evenB22)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_22 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA22 evenB22) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA22
    isQuaternarySeq_evenB22 isLegendrePair_even_22 sum_evenA22 sum_evenB22

/-- Binary Hadamard matrix of order `4 * 22 + 4 = 92` from `(evenA22, evenB22)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_22 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA22 evenB22) :
        Matrix (Fin (4 * 22 + 4)) (Fin (4 * 22 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_22

/-- Quaternary Hadamard matrix of order `2 * 24 + 2 = 50` from `(evenA24, evenB24)`. -/
theorem isQuaternaryHadamard_evenLegendreHadamard_24 :
    IsQuaternaryHadamard (evenLegendreHadamard evenA24 evenB24) :=
  isQuaternaryHadamard_evenLegendreHadamard isQuaternarySeq_evenA24
    isQuaternarySeq_evenB24 isLegendrePair_even_24 sum_evenA24 sum_evenB24

/-- Binary Hadamard matrix of order `4 * 24 + 4 = 100` from `(evenA24, evenB24)`. -/
theorem isBinaryHadamard_cohnBinaryHadamard_even_24 :
    IsBinaryHadamard
      (cohnBinaryHadamard (evenLegendreHadamard evenA24 evenB24) :
        Matrix (Fin (4 * 24 + 4)) (Fin (4 * 24 + 4)) ℝ) :=
  isBinaryHadamard_cohnBinaryHadamard isQuaternaryHadamard_evenLegendreHadamard_24

end WitnessHadamard

end Papers.arxiv_2212_10953
