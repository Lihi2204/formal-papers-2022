module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yoshinori Kanamura and Hyuga Yoshizaki, "Some periodic integer continued fraction expansions of
sqrt(m) and application to the Pell equations", arXiv:2208.08347 (v1),
https://arxiv.org/abs/2208.08347. Original paper copyright (c) 2022 Yoshinori Kanamura and Hyuga
Yoshizaki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2208_08347.PCFVariety
public import Papers.arxiv_2208_08347.IntegerPoints
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Int.Basic

/-!
# Classification of `(1, l)`-Type PICF Expansions of `√m` for `l = 1, 2, 3`

Formalizes the Appendix transfer-matrix computations and the existence, explicit convergence, and
completeness classification of all `(1, l)`-type periodic integer continued fraction (PICF)
expansions of `√m` for `l = 1, 2, 3` following Kanamura and Yoshizaki (`arXiv:2208.08347v1`),
under standard Lean axioms.

## Main declarations

- **Appendix transfer matrices and cyclic continuants**: `pcfMatrixE_type11`,
  `pcfMatrixE_type12_1`, `pcfMatrixE_type12_2`, `pcfMatrixE_type13`, `pcfMatrixE_newPICF1_Q`,
  `pcfMatrixE_newPICF1_R`, `pcfMatrixE_newPICF2_O`, `pcfMatrixE_newPICF2_L`, and
  `appendix_cyclic_den_type11`..`appendix_cyclic_den_L`.
- **Explicit PICF expansions**: `picfConvergesTo_type11`, `picfConvergesTo_type12_1`,
  `picfConvergesTo_type12_2`, `picfConvergesTo_type13`, `picfConvergesTo_newPICF1_Q`,
  `picfConvergesTo_newPICF1_R`, `picfConvergesTo_newPICF2_O`, `picfConvergesTo_newPICF2_L`,
  `picfConvergesTo_sqrt_two_O`, `picfConvergesTo_sqrt_two_L`.
- **Existence criteria**: `exists_picf_one_one_iff`, `exists_picf_one_two_iff`,
  `exists_picf_one_two_minPeriod_iff`, `exists_picf_one_three_iff`,
  `exists_picf_one_three_minPeriod_iff`.
- **Completeness classification**: `picf_one_one_eq_of_convergesTo_sqrt`,
  `picf_one_two_eq_of_convergesTo_sqrt`, `picf_one_two_minPeriod_eq_of_convergesTo_sqrt`,
  `picf_one_three_eq_of_convergesTo_sqrt`.
- **Counterexample witness**: `counterexample_newPICFexpansion2_neg_one`.

## Source correspondence

In `contifrac_third_draft_ver2.tex` (`arXiv:2208.08347v1`):
- Appendix A: explicit transfer matrices `E(P)` and cyclic `(2, 1)` continuant entries for
  `P₁, P₂, P₂', P₃, Q, R, O, L`.
- Section 1 & Section 4.1 (Theorem 1.2): `exists_picf_one_one_iff`,
  `exists_picf_one_two_iff`, `exists_picf_one_two_minPeriod_iff`, `exists_picf_one_three_iff`,
  `exists_picf_one_three_minPeriod_iff`.
- Section 1 & Section 4.2 (Theorem 1.3, Equations (1.2)–(1.7)):
  `picfConvergesTo_type11`..`picfConvergesTo_sqrt_two_L` and completeness theorems
  `picf_one_one_eq_of_convergesTo_sqrt`..`picf_one_three_eq_of_convergesTo_sqrt`.
-/

public section

open GenContFract (continuantMatrix continuantMatrix_cons)

namespace Papers.arxiv_2208_08347

/-! ### Appendix Transfer Matrices and Cyclic Continuant Entries -/

section AppendixTransferMatrices

/-- Explicit transfer matrix `E([t], [2t])` for the `(1, 1)`-type family `P₁(t)`. -/
theorem pcfMatrixE_type11 (t : ℤ) :
    pcfMatrixE [t] [2 * t] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => t | 0, 1 => polyM1 t | 1, 0 => 1 | 1, 1 => t := by
  rw [pcfMatrixE_one_one, polyM1_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit transfer matrix `E([st], [2s, 2st])` for the first `(1, 2)`-type family `P₂(s, t)`. -/
theorem pcfMatrixE_type12_1 (s t : ℤ) :
    pcfMatrixE [s * t] [2 * s, 2 * s * t] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2 * s ^ 2 * t + 1 | 0, 1 => 2 * s * polyM2 s t
      | 1, 0 => 2 * s | 1, 1 => 2 * s ^ 2 * t + 1 := by
  rw [pcfMatrixE_one_two, polyM2_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit transfer matrix `E([st], [s, 2st])` for the second `(1, 2)`-type family
`P₂'(s, t)`. -/
theorem pcfMatrixE_type12_2 (s t : ℤ) :
    pcfMatrixE [s * t] [s, 2 * s * t] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => s ^ 2 * t + 1 | 0, 1 => s * polyM2Prime s t
      | 1, 0 => s | 1, 1 => s ^ 2 * t + 1 := by
  rw [pcfMatrixE_one_two, polyM2Prime_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit transfer matrix `E([s + (4s² + 1)t], [2s, 2s, 2(s + (4s² + 1)t)])` for the main
`(1, 3)`-type family `P₃(s, t)`. -/
theorem pcfMatrixE_type13 (s t : ℤ) :
    pcfMatrixE [s + (4 * s ^ 2 + 1) * t] [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t
        | 0, 1 => (4 * s ^ 2 + 1) * polyM3 s t
        | 1, 0 => 4 * s ^ 2 + 1
        | 1, 1 => 16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t := by
  rw [pcfMatrixE_one_three, polyM3_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit transfer matrix `E([-2 + t], [1, -2, -1 + 2t])` for the `(1, 3)`-type family
`Q(t)`. -/
theorem pcfMatrixE_newPICF1_Q (t : ℤ) :
    pcfMatrixE [-2 + t] [1, -2, -1 + 2 * t] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -t | 0, 1 => -polyM3 0 t | 1, 0 => -1 | 1, 1 => -t := by
  rw [pcfMatrixE_one_three, polyM3_zero_left]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit transfer matrix `E([-1 + t], [2, -1, 1 + 2t])` for the `(1, 3)`-type family
`R(t)`. -/
theorem pcfMatrixE_newPICF1_R (t : ℤ) :
    pcfMatrixE [-1 + t] [2, -1, 1 + 2 * t] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -t | 0, 1 => -polyM3 0 t | 1, 0 => -1 | 1, 1 => -t := by
  rw [pcfMatrixE_one_three, polyM3_zero_left]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit transfer matrix `E([2 + 5t], [-2, 3, 3 + 10t])` for the `(1, 3)`-type family
`O(t)`. -/
theorem pcfMatrixE_newPICF2_O (t : ℤ) :
    pcfMatrixE [2 + 5 * t] [-2, 3, 3 + 10 * t] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -25 * t - 7 | 0, 1 => -5 * polyM3 1 t | 1, 0 => -5 | 1, 1 => -25 * t - 7 := by
  rw [pcfMatrixE_one_three, polyM3_one_left]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Explicit transfer matrix `E([1 + 5t], [3, -2, 3 + 10t])` for the `(1, 3)`-type family
`L(t)`. -/
theorem pcfMatrixE_newPICF2_L (t : ℤ) :
    pcfMatrixE [1 + 5 * t] [3, -2, 3 + 10 * t] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -25 * t - 7 | 0, 1 => -5 * polyM3 1 t | 1, 0 => -5 | 1, 1 => -25 * t - 7 := by
  rw [pcfMatrixE_one_three, polyM3_one_left]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Cyclic `(2, 1)` continuant entry for `P₁(t)`. -/
theorem appendix_cyclic_den_type11 (t : ℤ) : continuantMatrix [2 * t] 1 0 = 1 := by simp

/-- Cyclic `(2, 1)` continuant entries for `P₂(s, t)`. -/
theorem appendix_cyclic_den_type12_1 (s t : ℤ) :
    continuantMatrix [2 * s, 2 * s * t] 1 0 = 2 * s * t ∧
      continuantMatrix [2 * s * t, 2 * s] 1 0 = 2 * s := by
  constructor <;> simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic `(2, 1)` continuant entries for `P₂'(s, t)`. -/
theorem appendix_cyclic_den_type12_2 (s t : ℤ) :
    continuantMatrix [s, 2 * s * t] 1 0 = 2 * s * t ∧
      continuantMatrix [2 * s * t, s] 1 0 = s := by
  constructor <;> simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic `(2, 1)` continuant entries for `P₃(s, t)`. -/
theorem appendix_cyclic_den_type13 (s t : ℤ) :
    continuantMatrix [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] 1 0 =
        16 * t * s ^ 3 + 4 * s ^ 2 + 4 * t * s + 1 ∧
      continuantMatrix [2 * s, 2 * (s + (4 * s ^ 2 + 1) * t), 2 * s] 1 0 =
        16 * t * s ^ 3 + 4 * s ^ 2 + 4 * t * s + 1 ∧
      continuantMatrix [2 * (s + (4 * s ^ 2 + 1) * t), 2 * s, 2 * s] 1 0 = 4 * s ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Cyclic `(2, 1)` continuant entries for `Q(t)`. -/
theorem appendix_cyclic_den_Q (t : ℤ) :
    continuantMatrix [1, -2, -1 + 2 * t] 1 0 = -4 * t + 3 ∧
      continuantMatrix [-2, -1 + 2 * t, 1] 1 0 = 2 * t ∧
      continuantMatrix [-1 + 2 * t, 1, -2] 1 0 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic `(2, 1)` continuant entries for `R(t)`. -/
theorem appendix_cyclic_den_R (t : ℤ) :
    continuantMatrix [2, -1, 1 + 2 * t] 1 0 = -2 * t ∧
      continuantMatrix [-1, 1 + 2 * t, 2] 1 0 = 4 * t + 3 ∧
      continuantMatrix [1 + 2 * t, 2, -1] 1 0 = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic `(2, 1)` continuant entries for `O(t)`. -/
theorem appendix_cyclic_den_O (t : ℤ) :
    continuantMatrix [-2, 3, 3 + 10 * t] 1 0 = 30 * t + 10 ∧
      continuantMatrix [3, 3 + 10 * t, -2] 1 0 = -20 * t - 5 ∧
      continuantMatrix [3 + 10 * t, -2, 3] 1 0 = -5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]

/-- Cyclic `(2, 1)` continuant entries for `L(t)`. -/
theorem appendix_cyclic_den_L (t : ℤ) :
    continuantMatrix [3, -2, 3 + 10 * t] 1 0 = -20 * t - 5 ∧
      continuantMatrix [-2, 3 + 10 * t, 3] 1 0 = 30 * t + 10 ∧
      continuantMatrix [3 + 10 * t, 3, -2] 1 0 = -5 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [continuantMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two]

end AppendixTransferMatrices

/-! ### Explicit PICF Convergence Theorems -/

section PICFExpansions

private lemma sign_eq_sign_of_pos_mul {a b : ℤ} (hab : 0 < a * b) :
    Int.sign a = Int.sign b := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hab.ne') with ha | ha
  · have hb : b < 0 := by nlinarith
    rw [Int.sign_eq_neg_one_of_neg ha, Int.sign_eq_neg_one_of_neg hb]
  · have hb : 0 < b := by nlinarith
    rw [Int.sign_eq_one_of_pos ha, Int.sign_eq_one_of_pos hb]

private lemma type12_1_e00_sign {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hpos : 0 < polyM2 s t) :
    Int.sign ((2 * s ^ 2 * t + 1) * (2 * s)) = Int.sign (s * t) ∧
      2 * s ^ 2 * t + 1 ≠ 0 := by
  have hs2 : 1 ≤ s ^ 2 := by nlinarith [Int.one_le_abs hs, sq_abs s]
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · rw [polyM2_def] at hpos
    have hst : 2 ≤ s ^ 2 * (-t) := by
      have h1 : 1 ≤ -t := by omega
      have hprod : (-t) < (-t) * (s ^ 2 * (-t)) := by nlinarith
      have hgt : 1 < s ^ 2 * (-t) := by nlinarith
      omega
    have he00 : 2 * s ^ 2 * t + 1 < 0 := by nlinarith
    refine ⟨sign_eq_sign_of_pos_mul ?_, he00.ne⟩
    have h1 : 0 < -(2 * s ^ 2 * t + 1) * (-t) := mul_pos (by omega) (by omega)
    nlinarith
  · have he00 : 0 < 2 * s ^ 2 * t + 1 := by nlinarith
    refine ⟨sign_eq_sign_of_pos_mul ?_, he00.ne'⟩
    have h1 : 0 < (2 * s ^ 2 * t + 1) * t := mul_pos he00 ht_pos
    nlinarith

private lemma type12_2_e00_sign {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hpos : 0 < polyM2Prime s t) :
    Int.sign ((s ^ 2 * t + 1) * s) = Int.sign (s * t) ∧ s ^ 2 * t + 1 ≠ 0 := by
  have hs2 : 1 ≤ s ^ 2 := by nlinarith [Int.one_le_abs hs, sq_abs s]
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · rw [polyM2Prime_def] at hpos
    have h1 : 1 ≤ -t := by omega
    have hprod : 2 * (-t) < (-t) * (s ^ 2 * (-t)) := by nlinarith
    have hst : 3 ≤ s ^ 2 * (-t) := by nlinarith
    have he00 : s ^ 2 * t + 1 < 0 := by nlinarith
    refine ⟨sign_eq_sign_of_pos_mul ?_, he00.ne⟩
    have h2 : 0 < -(s ^ 2 * t + 1) * (-t) := mul_pos (by omega) (by omega)
    nlinarith
  · have he00 : 0 < s ^ 2 * t + 1 := by nlinarith
    refine ⟨sign_eq_sign_of_pos_mul ?_, he00.ne'⟩
    have h2 : 0 < (s ^ 2 * t + 1) * t := mul_pos he00 ht_pos
    nlinarith

private lemma abs_cubic_lt_four_sq_add_one_sq (s : ℤ) :
    |s * (4 * s ^ 2 + 3)| < (4 * s ^ 2 + 1) ^ 2 := by
  have h4pos : 0 < 4 * s ^ 2 + 3 := by positivity
  rw [abs_mul, abs_of_pos h4pos]
  set u : ℤ := |s|
  have hu_nonneg : 0 ≤ u := abs_nonneg s
  have hu2 : u ^ 2 = s ^ 2 := sq_abs s
  rw [← hu2]
  by_cases hu0 : u = 0
  · rw [hu0]; norm_num
  · have hu1 : 1 ≤ u := by omega
    nlinarith [sq_nonneg u, sq_nonneg (u - 1)]

private lemma type13_e00_sign {s t : ℤ} (ht : t ≠ 0) :
    Int.sign ((16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t) * (4 * s ^ 2 + 1)) =
        Int.sign t ∧
      16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t ≠ 0 := by
  set e00 : ℤ := 16 * t * s ^ 4 + 4 * s ^ 3 + 8 * t * s ^ 2 + 3 * s + t
  have heq : e00 = (4 * s ^ 2 + 1) ^ 2 * t + s * (4 * s ^ 2 + 3) := by dsimp only [e00]; ring
  have hlt := abs_cubic_lt_four_sq_add_one_sq s
  have hlo : -((4 * s ^ 2 + 1) ^ 2) < s * (4 * s ^ 2 + 3) := by
    linarith [neg_abs_le (s * (4 * s ^ 2 + 3))]
  have hhi : s * (4 * s ^ 2 + 3) < (4 * s ^ 2 + 1) ^ 2 := lt_of_le_of_lt (le_abs_self _) hlt
  have h4pos : 0 < 4 * s ^ 2 + 1 := by positivity
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have he00_neg : e00 < 0 := by nlinarith [sq_nonneg (4 * s ^ 2 + 1)]
    exact ⟨by rw [Int.sign_eq_neg_one_of_neg (mul_neg_of_neg_of_pos he00_neg h4pos),
      Int.sign_eq_neg_one_of_neg ht_neg], he00_neg.ne⟩
  · have he00_pos : 0 < e00 := by nlinarith [sq_nonneg (4 * s ^ 2 + 1)]
    exact ⟨by rw [Int.sign_eq_one_of_pos (mul_pos he00_pos h4pos),
      Int.sign_eq_one_of_pos ht_pos], he00_pos.ne'⟩

/-- Explicit `(1, 1)`-type PICF expansion: `[t, \overline{2t}]` converges to
`sgn(t) √(m₁(t))` for every nonzero integer `t`. -/
theorem picfConvergesTo_type11 {t : ℤ} (ht : t ≠ 0) :
    PICFConvergesTo [t] [2 * t] (by simp) ((Int.sign t : ℝ) * Real.sqrt (polyM1 t : ℝ)) := by
  have hm : 0 < polyM1 t := lt_of_lt_of_le (by norm_num) (two_le_polyM1 ht)
  have hE := pcfMatrixE_type11 t
  have hV : InPCFVariety (polyM1 t) [t] [2 * t] := by rw [inPCFVariety_def, hE]; simp
  have h := picfConvergesTo_sqrt_of_inPCFVariety hm (not_isSquare_polyM1 ht) (by simp) hV
    (by rw [hE]; simpa using ht) (by rw [hE]; simp)
  rw [hE] at h; simp only [Matrix.of_apply, mul_one] at h; exact h

/-- Explicit first `(1, 2)`-type PICF expansion: `[st, \overline{2s, 2st}]` converges to
`sgn(st) √(m₂(s, t))` for all nonzero integers `s, t` with `m₂(s, t) > 0`. -/
theorem picfConvergesTo_type12_1 {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) (hpos : 0 < polyM2 s t) :
    PICFConvergesTo [s * t] [2 * s, 2 * s * t] (by simp)
      ((Int.sign (s * t) : ℝ) * Real.sqrt (polyM2 s t : ℝ)) := by
  have hE := pcfMatrixE_type12_1 s t
  have hV : InPCFVariety (polyM2 s t) [s * t] [2 * s, 2 * s * t] := by
    rw [inPCFVariety_def, hE]; simp [mul_comm]
  obtain ⟨hsign, he00⟩ := type12_1_e00_sign hs ht hpos
  have h := picfConvergesTo_sqrt_of_inPCFVariety hpos (not_isSquare_polyM2 hs ht hpos) (by simp)
    hV (by rw [hE]; simpa using he00) (by rw [hE]; simp [hs])
  rw [hE] at h; simp only [Matrix.of_apply] at h; rwa [hsign] at h

/-- Explicit second `(1, 2)`-type PICF expansion: `[st, \overline{s, 2st}]` converges to
`sgn(st) √(m₂'(s, t))` for all nonzero integers `s, t` with `m₂'(s, t) > 0`. -/
theorem picfConvergesTo_type12_2 {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hpos : 0 < polyM2Prime s t) :
    PICFConvergesTo [s * t] [s, 2 * s * t] (by simp)
      ((Int.sign (s * t) : ℝ) * Real.sqrt (polyM2Prime s t : ℝ)) := by
  have hE := pcfMatrixE_type12_2 s t
  have hV : InPCFVariety (polyM2Prime s t) [s * t] [s, 2 * s * t] := by
    rw [inPCFVariety_def, hE]; simp [mul_comm]
  obtain ⟨hsign, he00⟩ := type12_2_e00_sign hs ht hpos
  have h := picfConvergesTo_sqrt_of_inPCFVariety hpos (not_isSquare_polyM2Prime hs ht hpos)
    (by simp) hV (by rw [hE]; simpa using he00) (by rw [hE]; simpa using hs)
  rw [hE] at h; simp only [Matrix.of_apply] at h; rwa [hsign] at h

/-- Explicit main `(1, 3)`-type PICF expansion:
`[s + (4s² + 1)t, \overline{2s, 2s, 2(s + (4s² + 1)t)}]` converges to `sgn(t) √(m₃(s, t))`
for all nonzero integers `s, t`. -/
theorem picfConvergesTo_type13 {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) :
    PICFConvergesTo [s + (4 * s ^ 2 + 1) * t] [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)]
      (by simp) ((Int.sign t : ℝ) * Real.sqrt (polyM3 s t : ℝ)) := by
  have hm : 0 < polyM3 s t := lt_of_lt_of_le (by norm_num) (two_le_polyM3 (Or.inl hs))
  have hE := pcfMatrixE_type13 s t
  have hV : InPCFVariety (polyM3 s t) [s + (4 * s ^ 2 + 1) * t]
      [2 * s, 2 * s, 2 * (s + (4 * s ^ 2 + 1) * t)] := by
    rw [inPCFVariety_def, hE]; simp [mul_comm]
  obtain ⟨hsign, he00⟩ := type13_e00_sign (s := s) ht
  have h := picfConvergesTo_sqrt_of_inPCFVariety hm (not_isSquare_polyM3 (Or.inl hs)) (by simp)
    hV (by rw [hE]; simpa using he00) (by rw [hE]; simp only [Matrix.of_apply]; positivity)
  rw [hE] at h; simp only [Matrix.of_apply] at h; rwa [hsign] at h

/-- Explicit `(1, 3)`-type PICF expansion `Q(t)`: `[-2 + t, \overline{1, -2, -1 + 2t}]` converges
to `sgn(t) √(m₃(0, t))` for every nonzero integer `t`. -/
theorem picfConvergesTo_newPICF1_Q {t : ℤ} (ht : t ≠ 0) :
    PICFConvergesTo [-2 + t] [1, -2, -1 + 2 * t] (by simp)
      ((Int.sign t : ℝ) * Real.sqrt (polyM3 0 t : ℝ)) := by
  have hm : 0 < polyM3 0 t := lt_of_lt_of_le (by norm_num) (two_le_polyM3 (Or.inr ht))
  have hE := pcfMatrixE_newPICF1_Q t
  have hV : InPCFVariety (polyM3 0 t) [-2 + t] [1, -2, -1 + 2 * t] := by
    rw [inPCFVariety_def, hE]; simp
  have h := picfConvergesTo_sqrt_of_inPCFVariety hm (not_isSquare_polyM3 (Or.inr ht)) (by simp)
    hV (by rw [hE]; simp [ht]) (by rw [hE]; simp)
  rw [hE] at h; simp only [Matrix.of_apply, mul_neg, mul_one, neg_neg] at h; exact h

/-- Explicit `(1, 3)`-type PICF expansion `R(t)`: `[-1 + t, \overline{2, -1, 1 + 2t}]` converges
to `sgn(t) √(m₃(0, t))` for every nonzero integer `t`. -/
theorem picfConvergesTo_newPICF1_R {t : ℤ} (ht : t ≠ 0) :
    PICFConvergesTo [-1 + t] [2, -1, 1 + 2 * t] (by simp)
      ((Int.sign t : ℝ) * Real.sqrt (polyM3 0 t : ℝ)) := by
  have hm : 0 < polyM3 0 t := lt_of_lt_of_le (by norm_num) (two_le_polyM3 (Or.inr ht))
  have hE := pcfMatrixE_newPICF1_R t
  have hV : InPCFVariety (polyM3 0 t) [-1 + t] [2, -1, 1 + 2 * t] := by
    rw [inPCFVariety_def, hE]; simp
  have h := picfConvergesTo_sqrt_of_inPCFVariety hm (not_isSquare_polyM3 (Or.inr ht)) (by simp)
    hV (by rw [hE]; simp [ht]) (by rw [hE]; simp)
  rw [hE] at h; simp only [Matrix.of_apply, mul_neg, mul_one, neg_neg] at h; exact h

private lemma sign_OL_prod {t : ℤ} (ht : t ≠ 0) :
    Int.sign ((-25 * t - 7) * (-5)) = Int.sign t ∧ -25 * t - 7 ≠ 0 := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · exact ⟨by rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg hneg],
      by omega⟩
  · exact ⟨by rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos hpos], by omega⟩

/-- Explicit `(1, 3)`-type PICF expansion `O(t)`: `[2 + 5t, \overline{-2, 3, 3 + 10t}]` converges
to `sgn(t) √(m₃(1, t))` for every nonzero integer `t`. -/
theorem picfConvergesTo_newPICF2_O {t : ℤ} (ht : t ≠ 0) :
    PICFConvergesTo [2 + 5 * t] [-2, 3, 3 + 10 * t] (by simp)
      ((Int.sign t : ℝ) * Real.sqrt (polyM3 1 t : ℝ)) := by
  have hm : 0 < polyM3 1 t := lt_of_lt_of_le (by norm_num) (two_le_polyM3 (Or.inl one_ne_zero))
  have hE := pcfMatrixE_newPICF2_O t
  have hV : InPCFVariety (polyM3 1 t) [2 + 5 * t] [-2, 3, 3 + 10 * t] := by
    rw [inPCFVariety_def, hE]; simp [mul_comm]
  obtain ⟨hsign, he00⟩ := sign_OL_prod ht
  have h := picfConvergesTo_sqrt_of_inPCFVariety hm (not_isSquare_polyM3 (Or.inl one_ne_zero))
    (by simp) hV (by rw [hE]; simpa using he00) (by rw [hE]; simp)
  rw [hE] at h; simp only [Matrix.of_apply] at h; rwa [hsign] at h

/-- Explicit `(1, 3)`-type PICF expansion `L(t)`: `[1 + 5t, \overline{3, -2, 3 + 10t}]` converges
to `sgn(t) √(m₃(1, t))` for every nonzero integer `t`. -/
theorem picfConvergesTo_newPICF2_L {t : ℤ} (ht : t ≠ 0) :
    PICFConvergesTo [1 + 5 * t] [3, -2, 3 + 10 * t] (by simp)
      ((Int.sign t : ℝ) * Real.sqrt (polyM3 1 t : ℝ)) := by
  have hm : 0 < polyM3 1 t := lt_of_lt_of_le (by norm_num) (two_le_polyM3 (Or.inl one_ne_zero))
  have hE := pcfMatrixE_newPICF2_L t
  have hV : InPCFVariety (polyM3 1 t) [1 + 5 * t] [3, -2, 3 + 10 * t] := by
    rw [inPCFVariety_def, hE]; simp [mul_comm]
  obtain ⟨hsign, he00⟩ := sign_OL_prod ht
  have h := picfConvergesTo_sqrt_of_inPCFVariety hm (not_isSquare_polyM3 (Or.inl one_ne_zero))
    (by simp) hV (by rw [hE]; simpa using he00) (by rw [hE]; simp)
  rw [hE] at h; simp only [Matrix.of_apply] at h; rwa [hsign] at h

/-- Boundary `t = 0` case of `O(t)`: `[2, \overline{-2, 3, 3}]` converges to `√2`. -/
theorem picfConvergesTo_sqrt_two_O :
    PICFConvergesTo [2] [-2, 3, 3] (by simp) (Real.sqrt (2 : ℝ)) := by
  have hE : pcfMatrixE [2] [-2, 3, 3] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -7 | 0, 1 => -5 * polyM3 1 0 | 1, 0 => -5 | 1, 1 => -7 := by
    simpa using pcfMatrixE_newPICF2_O 0
  have h2 : polyM3 1 0 = 2 := by rw [polyM3_one_left]; norm_num
  have hV : InPCFVariety (polyM3 1 0) [2] [-2, 3, 3] := by
    rw [inPCFVariety_def, hE]; simp [mul_comm]
  have hpos : 0 < pcfMatrixE [2] [-2, 3, 3] 0 0 * pcfMatrixE [2] [-2, 3, 3] 1 0 := by
    rw [hE]; norm_num
  have h := picfConvergesTo_sqrt_of_inPCFVariety_pos
    (lt_of_lt_of_le (by norm_num) (two_le_polyM3 (Or.inl one_ne_zero)))
    (not_isSquare_polyM3 (Or.inl one_ne_zero)) (by simp) hV hpos
  simpa [h2] using h

/-- Boundary `t = 0` case of `L(t)`: `[1, \overline{3, -2, 3}]` converges to `√2`. -/
theorem picfConvergesTo_sqrt_two_L :
    PICFConvergesTo [1] [3, -2, 3] (by simp) (Real.sqrt (2 : ℝ)) := by
  have hE : pcfMatrixE [1] [3, -2, 3] = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -7 | 0, 1 => -5 * polyM3 1 0 | 1, 0 => -5 | 1, 1 => -7 := by
    simpa using pcfMatrixE_newPICF2_L 0
  have h2 : polyM3 1 0 = 2 := by rw [polyM3_one_left]; norm_num
  have hV : InPCFVariety (polyM3 1 0) [1] [3, -2, 3] := by
    rw [inPCFVariety_def, hE]; simp [mul_comm]
  have hpos : 0 < pcfMatrixE [1] [3, -2, 3] 0 0 * pcfMatrixE [1] [3, -2, 3] 1 0 := by
    rw [hE]; norm_num
  have h := picfConvergesTo_sqrt_of_inPCFVariety_pos
    (lt_of_lt_of_le (by norm_num) (two_le_polyM3 (Or.inl one_ne_zero)))
    (not_isSquare_polyM3 (Or.inl one_ne_zero)) (by simp) hV hpos
  simpa [h2] using h

end PICFExpansions

/-! ### Existence Criteria for `(1, 1)`, `(1, 2)`, and `(1, 3)`-Type PICFs -/

section ExistenceClassification

private lemma inPCFVarietyNonDeg_of_picf_one {m b₁ a₁ : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (ha₁ : a₁ ≠ 0) (hconv : PICFConvergesTo [b₁] [a₁] (by simp) (Real.sqrt (m : ℝ))) :
    InPCFVarietyNonDeg m [b₁] [a₁] :=
  (inPCFVarietyNonDeg_def _ _ _).mpr
    ⟨inPCFVariety_of_picfConvergesTo_sqrt (by omega) hsq (by simp) (Or.inl hconv),
      fun a ha ↦ by simp only [List.mem_singleton] at ha; rwa [ha]⟩

private lemma inPCFVarietyNonDeg_of_picf_two {m b₁ a₁ a₂ : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hconv : PICFConvergesTo [b₁] [a₁, a₂] (by simp) (Real.sqrt (m : ℝ))) :
    InPCFVarietyNonDeg m [b₁] [a₁, a₂] :=
  (inPCFVarietyNonDeg_def _ _ _).mpr
    ⟨inPCFVariety_of_picfConvergesTo_sqrt (by omega) hsq (by simp) (Or.inl hconv),
      fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> assumption⟩

private lemma inPCFVarietyNonDeg_of_picf_three {m b₁ a₁ a₂ a₃ : ℤ} (hm : 2 ≤ m)
    (hsq : ¬ IsSquare m) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hconv : PICFConvergesTo [b₁] [a₁, a₂, a₃] (by simp) (Real.sqrt (m : ℝ))) :
    InPCFVarietyNonDeg m [b₁] [a₁, a₂, a₃] :=
  (inPCFVarietyNonDeg_def _ _ _).mpr
    ⟨inPCFVariety_of_picfConvergesTo_sqrt (by omega) hsq (by simp) (Or.inl hconv),
      fun a ha ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> assumption⟩

private lemma picf_sign_pos_of_convergesTo_sqrt {m : ℤ} (hm : 0 < m)
    {pre per : List ℤ} {hper : per ≠ []} {k : ℤ} (hk : k ≠ 0)
    (h1 : PICFConvergesTo pre per hper (Real.sqrt (m : ℝ)))
    (h2 : PICFConvergesTo pre per hper ((Int.sign k : ℝ) * Real.sqrt (m : ℝ))) :
    0 < k := by
  have heq : (Int.sign k : ℝ) * Real.sqrt (m : ℝ) = Real.sqrt (m : ℝ) := by
    rw [picfConvergesTo_def, pcfConvergesTo_def] at h1 h2
    exact h2.unique h1
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hsign : Int.sign k = 1 := by exact_mod_cast (show (Int.sign k : ℝ) = 1 by nlinarith)
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · rw [Int.sign_eq_neg_one_of_neg hneg] at hsign; omega
  · exact hpos

private lemma picf_sign_neg_of_neg_convergesTo_sqrt {m : ℤ} (hm : 0 < m)
    {pre per : List ℤ} {hper : per ≠ []} {k : ℤ} (hk : k ≠ 0)
    (h1 : PICFConvergesTo (pre.map (-·)) (per.map (-·)) (by simpa using hper)
      (Real.sqrt (m : ℝ)))
    (h2 : PICFConvergesTo pre per hper ((Int.sign k : ℝ) * Real.sqrt (m : ℝ))) :
    k < 0 := by
  have h2' : PICFConvergesTo (pre.map (-·)) (per.map (-·)) (by simpa using hper)
      ((Int.sign (-k) : ℝ) * Real.sqrt (m : ℝ)) := by
    have h := h2.neg
    rw [Int.sign_neg, Int.cast_neg, neg_mul]; exact h
  have hpos := picf_sign_pos_of_convergesTo_sqrt hm (neg_ne_zero.mpr hk) h1 h2'
  omega

private lemma picf_sqrt_ne_neg_sqrt {m : ℤ} (hm : 0 < m)
    {pre per : List ℤ} {hper : per ≠ []}
    (h1 : PICFConvergesTo pre per hper (Real.sqrt (m : ℝ)))
    (h2 : PICFConvergesTo pre per hper (-Real.sqrt (m : ℝ))) : False := by
  rw [picfConvergesTo_def, pcfConvergesTo_def] at h1 h2
  have heq := h1.unique h2
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  linarith

private lemma align_sign_left {s t : ℤ} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ s' : ℤ, s' ≠ 0 ∧ 0 < s' * t ∧ (s' = s ∨ s' = -s) := by
  rcases lt_or_gt_of_ne (mul_ne_zero hs ht) with hneg | hpos
  · exact ⟨-s, neg_ne_zero.mpr hs, by nlinarith, Or.inr rfl⟩
  · exact ⟨s, hs, hpos, Or.inl rfl⟩

/-- Necessary and sufficient condition for `√m` (`2 ≤ m`, non-square) to admit a non-degenerate
`(1, 1)`-type PICF expansion: `m = polyM1 t` for some nonzero integer `t`. -/
theorem exists_picf_one_one_iff {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (∃ b₁ a₁ : ℤ, a₁ ≠ 0 ∧ PICFConvergesTo [b₁] [a₁] (by simp) (Real.sqrt (m : ℝ))) ↔
      ∃ t : ℤ, t ≠ 0 ∧ m = polyM1 t := by
  constructor
  · rintro ⟨b₁, a₁, ha₁, hconv⟩
    exact (exists_inPCFVarietyNonDeg_one_one_iff m).mp
      ⟨b₁, a₁, inPCFVarietyNonDeg_of_picf_one hm hsq ha₁ hconv⟩
  · rintro ⟨t, ht, rfl⟩
    set u : ℤ := |t|
    have hu : 0 < u := abs_pos.mpr ht
    have hmu : polyM1 u = polyM1 t := by simp only [polyM1_def, u, sq_abs]
    refine ⟨u, 2 * u, by omega, ?_⟩
    have h := picfConvergesTo_type11 hu.ne'
    rwa [Int.sign_eq_one_of_pos hu, Int.cast_one, one_mul, hmu] at h

/-- Necessary and sufficient condition for `√m` (`2 ≤ m`, non-square) to admit a non-degenerate
`(1, 2)`-type PICF expansion (period dividing `2`): `m = polyM2 s t` or `m = polyM2Prime s t` for
some nonzero integers `s, t`. -/
theorem exists_picf_one_two_iff {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (∃ b₁ a₁ a₂ : ℤ, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
        PICFConvergesTo [b₁] [a₁, a₂] (by simp) (Real.sqrt (m : ℝ))) ↔
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ (m = polyM2 s t ∨ m = polyM2Prime s t) := by
  constructor
  · rintro ⟨b₁, a₁, a₂, ha₁, ha₂, hconv⟩
    exact (exists_inPCFVarietyNonDeg_one_two_iff m).mp
      ⟨b₁, a₁, a₂, inPCFVarietyNonDeg_of_picf_two hm hsq ha₁ ha₂ hconv⟩
  · rintro ⟨s, t, hs, ht, rfl | rfl⟩
    · obtain ⟨s', hs', hst', hcases⟩ := align_sign_left hs ht
      have hmeq : polyM2 s' t = polyM2 s t := by rcases hcases with rfl | rfl <;> simp
      refine ⟨s' * t, 2 * s', 2 * s' * t, by omega, mul_ne_zero (by omega) ht, ?_⟩
      have h := picfConvergesTo_type12_1 hs' ht (by omega)
      rwa [Int.sign_eq_one_of_pos hst', Int.cast_one, one_mul, hmeq] at h
    · obtain ⟨s', hs', hst', hcases⟩ := align_sign_left hs ht
      have hmeq : polyM2Prime s' t = polyM2Prime s t := by rcases hcases with rfl | rfl <;> simp
      refine ⟨s' * t, s', 2 * s' * t, hs', mul_ne_zero (by omega) ht, ?_⟩
      have h := picfConvergesTo_type12_2 hs' ht (by omega)
      rwa [Int.sign_eq_one_of_pos hst', Int.cast_one, one_mul, hmeq] at h

/-- Minimal-period refinement of the `(1, 2)`-type PICF existence criterion: imposing
`HasMinimalPeriod [a₁, a₂]` excludes `t = 1` in the `polyM2` branch. -/
theorem exists_picf_one_two_minPeriod_iff {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (∃ b₁ a₁ a₂ : ℤ, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ HasMinimalPeriod [a₁, a₂] ∧
        PICFConvergesTo [b₁] [a₁, a₂] (by simp) (Real.sqrt (m : ℝ))) ↔
      ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ ((t ≠ 1 ∧ m = polyM2 s t) ∨ m = polyM2Prime s t) := by
  constructor
  · rintro ⟨b₁, a₁, a₂, ha₁, ha₂, hmin, hconv⟩
    exact (exists_inPCFVarietyNonDeg_one_two_minPeriod_iff m).mp
      ⟨b₁, a₁, a₂, inPCFVarietyNonDeg_of_picf_two hm hsq ha₁ ha₂ hconv, hmin⟩
  · rintro ⟨s, t, hs, ht, ⟨ht1, rfl⟩ | rfl⟩
    · obtain ⟨s', hs', hst', hcases⟩ := align_sign_left hs ht
      have hmeq : polyM2 s' t = polyM2 s t := by rcases hcases with rfl | rfl <;> simp
      refine ⟨s' * t, 2 * s', 2 * s' * t, by omega, mul_ne_zero (by omega) ht, ?_, ?_⟩
      · rw [hasMinimalPeriod_pair_iff]
        intro h
        have hfac : 2 * s' * (t - 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hfac with h2s | ht0 <;> omega
      · have h := picfConvergesTo_type12_1 hs' ht (by omega)
        rwa [Int.sign_eq_one_of_pos hst', Int.cast_one, one_mul, hmeq] at h
    · obtain ⟨s', hs', hst', hcases⟩ := align_sign_left hs ht
      have hmeq : polyM2Prime s' t = polyM2Prime s t := by rcases hcases with rfl | rfl <;> simp
      refine ⟨s' * t, s', 2 * s' * t, hs', mul_ne_zero (by omega) ht, ?_, ?_⟩
      · rw [hasMinimalPeriod_pair_iff]
        intro h
        have hfac : s' * (2 * t - 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.mp hfac with hs0 | ht0
        · exact hs' hs0
        · omega
      · have h := picfConvergesTo_type12_2 hs' ht (by omega)
        rwa [Int.sign_eq_one_of_pos hst', Int.cast_one, one_mul, hmeq] at h

/-- Necessary and sufficient condition for `√m` (`2 ≤ m`, non-square) to admit a minimal-period
non-degenerate `(1, 3)`-type PICF expansion: `m = polyM3 s t` for some `(s, t) ≠ (0, 0)`. -/
theorem exists_picf_one_three_minPeriod_iff {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (∃ b₁ a₁ a₂ a₃ : ℤ, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧ HasMinimalPeriod [a₁, a₂, a₃] ∧
        PICFConvergesTo [b₁] [a₁, a₂, a₃] (by simp) (Real.sqrt (m : ℝ))) ↔
      ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ m = polyM3 s t := by
  constructor
  · rintro ⟨b₁, a₁, a₂, a₃, ha₁, ha₂, ha₃, hmin, hconv⟩
    exact (exists_inPCFVarietyNonDeg_one_three_minPeriod_iff (by omega)).mp
      ⟨b₁, a₁, a₂, a₃, inPCFVarietyNonDeg_of_picf_three hm hsq ha₁ ha₂ ha₃ hconv, hmin⟩
  · rintro ⟨s, t, hst, rfl⟩
    by_cases hs : s = 0
    · subst hs
      have ht : t ≠ 0 := hst.resolve_left (not_not.mpr rfl)
      set u : ℤ := |t|; have hu : 0 < u := abs_pos.mpr ht
      have hmu : polyM3 0 u = polyM3 0 t := by simp only [polyM3_zero_left, u, sq_abs]
      refine ⟨-2 + u, 1, -2, -1 + 2 * u, by omega, by omega, by omega,
        by rw [hasMinimalPeriod_triple_iff]; omega, ?_⟩
      have h := picfConvergesTo_newPICF1_Q hu.ne'
      rwa [Int.sign_eq_one_of_pos hu, Int.cast_one, one_mul, hmu] at h
    · by_cases ht : t = 0
      · subst ht
        set u : ℤ := |s|; have hu : 0 < u := abs_pos.mpr hs
        have hmu : polyM3 0 u = polyM3 s 0 := by
          simp only [polyM3_zero_left, polyM3_zero_right, u, sq_abs]
        refine ⟨-2 + u, 1, -2, -1 + 2 * u, by omega, by omega, by omega,
          by rw [hasMinimalPeriod_triple_iff]; omega, ?_⟩
        have h := picfConvergesTo_newPICF1_Q hu.ne'
        rwa [Int.sign_eq_one_of_pos hu, Int.cast_one, one_mul, hmu] at h
      · set s' : ℤ := if 0 < t then s else -s
        set t' : ℤ := if 0 < t then t else -t
        have hs' : s' ≠ 0 := by dsimp only [s']; split_ifs <;> omega
        have ht' : 0 < t' := by dsimp only [t']; split_ifs <;> omega
        have hmeq : polyM3 s' t' = polyM3 s t := by dsimp only [s', t']; split_ifs <;> simp
        have ha3_ne : 2 * (s' + (4 * s' ^ 2 + 1) * t') ≠ 0 := by
          intro h0
          have habs : |s'| = (4 * s' ^ 2 + 1) * t' := by
            have h4 : 0 < 4 * s' ^ 2 + 1 := by positivity
            calc |s'| = |-((4 * s' ^ 2 + 1) * t')| := congrArg abs (by linarith)
              _ = (4 * s' ^ 2 + 1) * t' := by rw [abs_neg, abs_of_pos (mul_pos h4 ht')]
          nlinarith [Int.one_le_abs hs', sq_abs s']
        refine ⟨s' + (4 * s' ^ 2 + 1) * t', 2 * s', 2 * s', 2 * (s' + (4 * s' ^ 2 + 1) * t'),
          by omega, by omega, ha3_ne, ?_, ?_⟩
        · rw [hasMinimalPeriod_triple_iff]
          rintro ⟨_, h23⟩
          have h0 : 2 * (4 * s' ^ 2 + 1) * t' = 0 := by linear_combination -h23
          have hpos : 0 < 2 * (4 * s' ^ 2 + 1) * t' := mul_pos (by positivity) ht'
          omega
        · have h := picfConvergesTo_type13 hs' ht'.ne'
          rwa [Int.sign_eq_one_of_pos ht', Int.cast_one, one_mul, hmeq] at h

/-- Unconstrained (period dividing `3`) existence criterion for non-degenerate `(1, 3)`-type PICFs
of `√m` (`2 ≤ m`, non-square): equivalent to the minimal-period criterion. -/
theorem exists_picf_one_three_iff {m : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m) :
    (∃ b₁ a₁ a₂ a₃ : ℤ, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ a₃ ≠ 0 ∧
        PICFConvergesTo [b₁] [a₁, a₂, a₃] (by simp) (Real.sqrt (m : ℝ))) ↔
      ∃ s t : ℤ, (s ≠ 0 ∨ t ≠ 0) ∧ m = polyM3 s t := by
  constructor
  · rintro ⟨b₁, a₁, a₂, a₃, ha₁, ha₂, ha₃, hconv⟩
    exact (exists_inPCFVarietyNonDeg_one_three_iff (by omega)).mp
      ⟨b₁, a₁, a₂, a₃, inPCFVarietyNonDeg_of_picf_three hm hsq ha₁ ha₂ ha₃ hconv⟩
  · intro h
    obtain ⟨b₁, a₁, a₂, a₃, ha₁, ha₂, ha₃, _, hconv⟩ :=
      (exists_picf_one_three_minPeriod_iff hm hsq).mpr h
    exact ⟨b₁, a₁, a₂, a₃, ha₁, ha₂, ha₃, hconv⟩

end ExistenceClassification

/-! ### Completeness of the `(1, 1)`, `(1, 2)`, and `(1, 3)`-Type PICF Classification -/

section CompletenessClassification

/-- Completeness for `(1, 1)`-type PICFs of `√m` (`2 ≤ m`, non-square): every non-degenerate
`(1, 1)`-type PICF converging to `+√m` equals `[t, \overline{2t}]` for some `t > 0` with
`m = polyM1 t`. -/
theorem picf_one_one_eq_of_convergesTo_sqrt {m b₁ a₁ : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (ha₁ : a₁ ≠ 0) (hconv : PICFConvergesTo [b₁] [a₁] (by simp) (Real.sqrt (m : ℝ))) :
    ∃ t : ℤ, 0 < t ∧ m = polyM1 t ∧ b₁ = t ∧ a₁ = 2 * t := by
  have hV := inPCFVarietyNonDeg_of_picf_one hm hsq ha₁ hconv
  obtain ⟨t₀, ht₀, rfl⟩ := (exists_inPCFVarietyNonDeg_one_one_iff m).mp ⟨b₁, a₁, hV⟩
  rcases (inPCFVarietyNonDeg_one_one_iff_eq ht₀ b₁ a₁).mp hV with ⟨hb, ha⟩ | ⟨hb, ha⟩
  · rw [hb, ha] at hconv
    exact ⟨t₀, picf_sign_pos_of_convergesTo_sqrt (by omega) ht₀ hconv (picfConvergesTo_type11 ht₀),
      rfl, hb, ha⟩
  · rw [hb, ha] at hconv
    have hnt : -t₀ ≠ 0 := neg_ne_zero.mpr ht₀
    have hconv' : PICFConvergesTo [-t₀] [2 * (-t₀)] (by simp) (Real.sqrt (polyM1 (-t₀) : ℝ)) := by
      simpa [mul_neg, polyM1_neg] using hconv
    exact ⟨-t₀,
      picf_sign_pos_of_convergesTo_sqrt (by rw [polyM1_neg]; omega) hnt hconv'
        (picfConvergesTo_type11 hnt),
      (polyM1_neg t₀).symm, hb, by omega⟩

/-- Completeness for non-degenerate `(1, 2)`-type PICFs of `√m` (`2 ≤ m`, non-square): every
non-degenerate `(1, 2)`-type PICF converging to `+√m` belongs to `P₂(s, t)` or `P₂'(s, t)` with
`s * t > 0`. -/
theorem picf_one_two_eq_of_convergesTo_sqrt {m b₁ a₁ a₂ : ℤ} (hm : 2 ≤ m) (hsq : ¬ IsSquare m)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hconv : PICFConvergesTo [b₁] [a₁, a₂] (by simp) (Real.sqrt (m : ℝ))) :
    (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 0 < s * t ∧ m = polyM2 s t ∧
      b₁ = s * t ∧ a₁ = 2 * s ∧ a₂ = 2 * s * t) ∨
    (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 0 < s * t ∧ m = polyM2Prime s t ∧
      b₁ = s * t ∧ a₁ = s ∧ a₂ = 2 * s * t) := by
  have hV := inPCFVarietyNonDeg_of_picf_two hm hsq ha₁ ha₂ hconv
  rcases (inPCFVarietyNonDeg_one_two_iff_param m b₁ a₁ a₂).mp hV with
    ⟨s, t, hs, ht, rfl, ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩⟩ |
    ⟨s, t, hs, ht, rfl, ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩⟩
  · rw [hb, h1, h2] at hconv
    exact Or.inl ⟨s, t, hs, ht,
      picf_sign_pos_of_convergesTo_sqrt (by omega) (mul_ne_zero hs ht) hconv
        (picfConvergesTo_type12_1 hs ht (by omega)),
      rfl, hb, h1, h2⟩
  · rw [hb, h1, h2] at hconv
    have hns : -s ≠ 0 := neg_ne_zero.mpr hs
    have hconv' : PICFConvergesTo [(-s) * t] [2 * (-s), 2 * (-s) * t] (by simp)
        (Real.sqrt (polyM2 (-s) t : ℝ)) := by
      simpa [neg_mul, mul_neg, polyM2_neg_left] using hconv
    exact Or.inl ⟨-s, t, hns, ht,
      picf_sign_pos_of_convergesTo_sqrt (by rw [polyM2_neg_left]; omega) (mul_ne_zero hns ht)
        hconv' (picfConvergesTo_type12_1 hns ht (by rw [polyM2_neg_left]; omega)),
      (polyM2_neg_left s t).symm, by rw [hb]; ring, by rw [h1]; ring, by rw [h2]; ring⟩
  · rw [hb, h1, h2] at hconv
    exact Or.inr ⟨s, t, hs, ht,
      picf_sign_pos_of_convergesTo_sqrt (by omega) (mul_ne_zero hs ht) hconv
        (picfConvergesTo_type12_2 hs ht (by omega)),
      rfl, hb, h1, h2⟩
  · rw [hb, h1, h2] at hconv
    have hns : -s ≠ 0 := neg_ne_zero.mpr hs
    have hconv' : PICFConvergesTo [(-s) * t] [-s, 2 * (-s) * t] (by simp)
        (Real.sqrt (polyM2Prime (-s) t : ℝ)) := by
      simpa [neg_mul, mul_neg, polyM2Prime_neg_left] using hconv
    exact Or.inr ⟨-s, t, hns, ht,
      picf_sign_pos_of_convergesTo_sqrt (by rw [polyM2Prime_neg_left]; omega)
        (mul_ne_zero hns ht) hconv'
        (picfConvergesTo_type12_2 hns ht (by rw [polyM2Prime_neg_left]; omega)),
      (polyM2Prime_neg_left s t).symm, by rw [hb]; ring, h1, by rw [h2]; ring⟩

/-- Minimal-period completeness for `(1, 2)`-type PICFs of `√m` (`2 ≤ m`, non-square): imposing
`HasMinimalPeriod [a₁, a₂]` additionally excludes `t = 1` in the `polyM2` branch. -/
theorem picf_one_two_minPeriod_eq_of_convergesTo_sqrt {m b₁ a₁ a₂ : ℤ} (hm : 2 ≤ m)
    (hsq : ¬ IsSquare m) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hmin : HasMinimalPeriod [a₁, a₂])
    (hconv : PICFConvergesTo [b₁] [a₁, a₂] (by simp) (Real.sqrt (m : ℝ))) :
    (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 0 < s * t ∧ t ≠ 1 ∧ m = polyM2 s t ∧
      b₁ = s * t ∧ a₁ = 2 * s ∧ a₂ = 2 * s * t) ∨
    (∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 0 < s * t ∧ m = polyM2Prime s t ∧
      b₁ = s * t ∧ a₁ = s ∧ a₂ = 2 * s * t) := by
  rcases picf_one_two_eq_of_convergesTo_sqrt hm hsq ha₁ ha₂ hconv with
    ⟨s, t, hs, ht, hst, hm_eq, rfl, rfl, rfl⟩ | h2
  · left
    refine ⟨s, t, hs, ht, hst, ?_, hm_eq, rfl, rfl, rfl⟩
    rintro rfl
    rw [hasMinimalPeriod_pair_iff] at hmin
    exact hmin (by ring)
  · exact Or.inr h2

/-- Completeness for minimal-period non-degenerate `(1, 3)`-type PICFs of `√m` (`2 ≤ m`,
non-square): every minimal-period `(1, 3)`-type PICF converging to `+√m` equals `P₃(s, t)`
(`t > 0`), `Q(t)`/`R(t)` (`t > 0`), `-Q(t)`/`-R(t)` (`t < 0`), `O(t)`/`L(t)` (`t ≥ 0`), or
`-O(t)`/`-L(t)` (`t < 0`). -/
theorem picf_one_three_eq_of_convergesTo_sqrt {m b₁ a₁ a₂ a₃ : ℤ} (hm : 2 ≤ m)
    (hsq : ¬ IsSquare m) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0)
    (hmin : HasMinimalPeriod [a₁, a₂, a₃])
    (hconv : PICFConvergesTo [b₁] [a₁, a₂, a₃] (by simp) (Real.sqrt (m : ℝ))) :
    (∃ s t : ℤ, s ≠ 0 ∧ 0 < t ∧ m = polyM3 s t ∧
      b₁ = s + (4 * s ^ 2 + 1) * t ∧ a₁ = 2 * s ∧ a₂ = 2 * s ∧
      a₃ = 2 * (s + (4 * s ^ 2 + 1) * t)) ∨
    (∃ t : ℤ, 0 < t ∧ m = polyM3 0 t ∧
      ((b₁ = -2 + t ∧ a₁ = 1 ∧ a₂ = -2 ∧ a₃ = -1 + 2 * t) ∨
        (b₁ = -1 + t ∧ a₁ = 2 ∧ a₂ = -1 ∧ a₃ = 1 + 2 * t))) ∨
    (∃ t : ℤ, t < 0 ∧ m = polyM3 0 t ∧
      ((b₁ = -(-2 + t) ∧ a₁ = -1 ∧ a₂ = 2 ∧ a₃ = -(-1 + 2 * t)) ∨
        (b₁ = -(-1 + t) ∧ a₁ = -2 ∧ a₂ = 1 ∧ a₃ = -(1 + 2 * t)))) ∨
    (∃ t : ℤ, 0 ≤ t ∧ m = polyM3 1 t ∧
      ((b₁ = 2 + 5 * t ∧ a₁ = -2 ∧ a₂ = 3 ∧ a₃ = 3 + 10 * t) ∨
        (b₁ = 1 + 5 * t ∧ a₁ = 3 ∧ a₂ = -2 ∧ a₃ = 3 + 10 * t))) ∨
    (∃ t : ℤ, t < 0 ∧ m = polyM3 1 t ∧
      ((b₁ = -(2 + 5 * t) ∧ a₁ = 2 ∧ a₂ = -3 ∧ a₃ = -(3 + 10 * t)) ∨
        (b₁ = -(1 + 5 * t) ∧ a₁ = -3 ∧ a₂ = 2 ∧ a₃ = -(3 + 10 * t)))) := by
  have hV := inPCFVarietyNonDeg_of_picf_three hm hsq ha₁ ha₂ ha₃ hconv
  rcases (inPCFVarietyNonDeg_one_three_minPeriod_iff_param (by omega) b₁ a₁ a₂ a₃).mp
      ⟨hV, hmin⟩ with
    ⟨s, t, hs, ht, rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
    ⟨t, ht, rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩ |
    ⟨t, rfl, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact Or.inl ⟨s, t, hs,
      picf_sign_pos_of_convergesTo_sqrt (by omega) ht hconv (picfConvergesTo_type13 hs ht),
      rfl, rfl, rfl, rfl, rfl⟩
  · have hneg : t < 0 :=
      picf_sign_neg_of_neg_convergesTo_sqrt (by omega) ht (by simpa using hconv)
        (picfConvergesTo_type13 hs ht)
    exact Or.inl ⟨-s, -t, neg_ne_zero.mpr hs, by omega, (polyM3_neg_neg s t).symm,
      by ring, by ring, by ring, by ring⟩
  · exact Or.inr (Or.inl ⟨t,
      picf_sign_pos_of_convergesTo_sqrt (by omega) ht hconv (picfConvergesTo_newPICF1_Q ht),
      rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t,
      picf_sign_neg_of_neg_convergesTo_sqrt (by omega) ht (by simpa using hconv)
        (picfConvergesTo_newPICF1_Q ht),
      rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩))
  · exact Or.inr (Or.inl ⟨t,
      picf_sign_pos_of_convergesTo_sqrt (by omega) ht hconv (picfConvergesTo_newPICF1_R ht),
      rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t,
      picf_sign_neg_of_neg_convergesTo_sqrt (by omega) ht (by simpa using hconv)
        (picfConvergesTo_newPICF1_R ht),
      rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩))
  · by_cases ht0 : t = 0
    · subst ht0
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, le_rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)))
    · have htpos := picf_sign_pos_of_convergesTo_sqrt (by omega) ht0 hconv
        (picfConvergesTo_newPICF2_O ht0)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, htpos.le, rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)))
  · by_cases ht0 : t = 0
    · subst ht0
      have h2 : polyM3 1 0 = 2 := by rw [polyM3_one_left]; norm_num
      have h1 : PICFConvergesTo [2] [-2, 3, 3] (by simp) (-Real.sqrt (2 : ℝ)) := by
        simpa [h2] using hconv.neg
      exact False.elim (picf_sqrt_ne_neg_sqrt (m := 2) (by norm_num)
        picfConvergesTo_sqrt_two_O h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t,
        picf_sign_neg_of_neg_convergesTo_sqrt (by omega) ht0 (by simpa using hconv)
          (picfConvergesTo_newPICF2_O ht0),
        rfl, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩)))
  · by_cases ht0 : t = 0
    · subst ht0
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, le_rfl, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩)))
    · have htpos := picf_sign_pos_of_convergesTo_sqrt (by omega) ht0 hconv
        (picfConvergesTo_newPICF2_L ht0)
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t, htpos.le, rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩)))
  · by_cases ht0 : t = 0
    · subst ht0
      have h2 : polyM3 1 0 = 2 := by rw [polyM3_one_left]; norm_num
      have h1 : PICFConvergesTo [1] [3, -2, 3] (by simp) (-Real.sqrt (2 : ℝ)) := by
        simpa [h2] using hconv.neg
      exact False.elim (picf_sqrt_ne_neg_sqrt (m := 2) (by norm_num)
        picfConvergesTo_sqrt_two_L h1)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨t,
        picf_sign_neg_of_neg_convergesTo_sqrt (by omega) ht0 (by simpa using hconv)
          (picfConvergesTo_newPICF2_L ht0),
        rfl, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩)))

end CompletenessClassification

/-! ### Compiled-Source Discrepancy Counterexample Witness -/

section ErrataWitness

/-- Genuine-carrier counterexample to the `s = -1` sign in the printed `(1, 3)` expansion for
`O(t)` and `L(t)`: at `t = 1`, `polyM3 (-1) 1 = 13` is positive and square-free, yet neither
`[2 + 5·1, \overline{-2, 3, 3 + 10·1}]` nor `[1 + 5·1, \overline{3, -2, 3 + 10·1}]` converges
to `√(polyM3 (-1) 1) = √13` (both converge to `√41 = √(polyM3 1 1)`). -/
theorem counterexample_newPICFexpansion2_neg_one :
    Squarefree (13 : ℤ) ∧ polyM3 (-1) 1 = 13 ∧ polyM3 1 1 = 41 ∧
      ¬ PICFConvergesTo [2 + 5 * 1] [-2, 3, 3 + 10 * 1] (by simp)
        ((Int.sign 1 : ℝ) * Real.sqrt (polyM3 (-1) 1 : ℝ)) ∧
      ¬ PICFConvergesTo [1 + 5 * 1] [3, -2, 3 + 10 * 1] (by simp)
        ((Int.sign 1 : ℝ) * Real.sqrt (polyM3 (-1) 1 : ℝ)) := by
  have h13_sqf : Squarefree (13 : ℤ) :=
    (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (13 : ℤ).natAbs)).squarefree
  have hm1 : polyM3 (-1) 1 = 13 := by rw [polyM3_neg_one_left]; norm_num
  have hp1 : polyM3 1 1 = 41 := by rw [polyM3_one_left]; norm_num
  have hsqrt_ne : Real.sqrt (41 : ℝ) ≠ Real.sqrt (13 : ℝ) := by
    intro h
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) h
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  refine ⟨h13_sqf, hm1, hp1, ?_, ?_⟩
  · intro h13
    have h41 := picfConvergesTo_newPICF2_O (t := 1) one_ne_zero
    rw [hm1] at h13; rw [hp1] at h41
    rw [picfConvergesTo_def, pcfConvergesTo_def] at h13 h41
    have heq := h41.unique h13
    simp only [Int.sign_one, Int.cast_one, one_mul, Int.cast_ofNat] at heq
    exact hsqrt_ne heq
  · intro h13
    have h41 := picfConvergesTo_newPICF2_L (t := 1) one_ne_zero
    rw [hm1] at h13; rw [hp1] at h41
    rw [picfConvergesTo_def, pcfConvergesTo_def] at h13 h41
    have heq := h41.unique h13
    simp only [Int.sign_one, Int.cast_one, one_mul, Int.cast_ofNat] at heq
    exact hsqrt_ne heq

end ErrataWitness

end Papers.arxiv_2208_08347
