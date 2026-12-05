module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalie Behague, Natasha Morrison, Jonathan
   A. Noel, "Common pairs of graphs", arXiv:2208.02045, https://arxiv.org/abs/2208.02045, DOI:
   https://doi.org/10.1017/s0963548325000094. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02045.FlagClasses
import all Papers.arxiv_2208_02045.FlagClasses
import all Papers.arxiv_2208_02045.FlagAlgebras

/-!
# Repaired `(1/3, 2/3)` Flag Algebra Certificate for `(C₄, C₅)`

This module proves the `(1/3, 2/3)`-commonality part of  of Natalie
Behague, Natasha Morrison, and Jonathan A. Noel, *Common Pairs of Graphs* (`arXiv:2208.02045`),
using a repaired exact rational positive semidefinite certificate with denominator `3840`.
All results are proved under standard Lean axioms without `sorry` or `native_decide`.

## Main declarations

- `thirdDenom`, `thirdScaledMatrix`, `thirdMatrix`: the repaired exact integer matrices
  `N₀, …, N₃`, common denominator `3840`, and real scaled matrices `M_i = (3840 : ℝ)⁻¹ • N_i`.
- `thirdScaledMatrix_isSymm`, `thirdMatrix_isSymm`: symmetry of the repaired certificate
  matrices.
- `thirdScaledMatrix_mulVec_constFlag`: exact complementary slackness `N_i *ᵥ v₁₃ = 0` on the
  constant-`1/3` graphon flag vector `v₁₃ = (8, 4, 4, 4, 2, 2, 2, 1)`.
- `thirdMatrix_posSemidef`: kernel-verified positive semidefiniteness of every `thirdMatrix i`
  via exact unscaled (`scale = 1`) integer rank-1 sum-of-squares decompositions.
- `flagQuadSum_thirdScaledMatrix_eq`, `flagQuadSum_thirdScaledMatrix_le`: kernel-verified exact
  equality (and inequality) across all `34` isomorphism classes of 5-vertex graphs.
- `isCommonPair_cycleGraph_four_five_third`: `(C₄, C₅)` is `(1/3, 2/3)`-common.

## Source correspondence

- `common1.tex:827, 1286-1325` (, `(1/3, 2/3)` case) ->
  `thirdScaledMatrix`, `thirdMatrix`, `thirdMatrix_posSemidef`,
  `flagQuadSum_thirdScaledMatrix_eq`, `isCommonPair_cycleGraph_four_five_third`.

## Formalization Notes

The four `(1/3, 2/3)` matrices printed in `common1.tex:1288-1323` (`(1 / 53084160) • S'_i`) fail
complementary slackness on `v₁₃ = (8, 4, 4, 4, 2, 2, 2, 1)` and are not positive semidefinite
(proved in `Papers/arxiv_2208_02045/ErrataCounterexamples.lean`). This module supplies a
repaired exact symmetric rational certificate `thirdMatrix i = (3840 : ℝ)⁻¹ • N_i` that
preserves the full automorphism symmetry of each 3-vertex type `F_i`, satisfies exact
complementary slackness `N_i *ᵥ v₁₃ = 0`, admits an exact integer rank-1 SOS decomposition,
and attains exact equality in all `34` 5-vertex flag class inequalities.
-/

public section

namespace Papers.arxiv_2208_02045

section RepairedCertificate

/-- Common positive denominator `3840` for the repaired `(1/3, 2/3)` flag certificate. -/
def thirdDenom : ℕ := 3840

/-- Definitional value of `thirdDenom`. -/
theorem thirdDenom_def : thirdDenom = 3840 := by rfl

/-- `thirdDenom` is strictly positive. -/
theorem thirdDenom_pos : 0 < thirdDenom := by decide

/-- The four repaired `8 × 8` symmetric integer certificate matrices `N₀, …, N₃` for `(C₄, C₅)`
at `(1/3, 2/3)`, before scaling by `(thirdDenom : ℝ)⁻¹`. -/
def thirdScaledMatrix : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => !![
    3056, -6, -6, -6, -2924, -2924, -2924, -6832;
    -6, 3364, -958, -958, 532, 532, -3516, -840;
    -6, -958, 3364, -958, 532, -3516, 532, -840;
    -6, -958, -958, 3364, -3516, 532, 532, -840;
    -2924, 532, 532, -3516, 10144, 1472, 1472, 7024;
    -2924, 532, -3516, 532, 1472, 10144, 1472, 7024;
    -2924, -3516, 532, 532, 1472, 1472, 10144, 7024;
    -6832, -840, -840, -840, 7024, 7024, 7024, 22592]
  | 1 => !![
    8100, -1365, -1365, 2304, -11508, -5550, -5550, -17880;
    -1365, 7116, -648, -2208, 4032, -5376, -2100, 768;
    -1365, -648, 7116, -2208, 4032, -2100, -5376, 768;
    2304, -2208, -2208, 12372, -12648, -2688, -2688, -14208;
    -11508, 4032, 4032, -12648, 34944, 5904, 5904, 16896;
    -5550, -5376, -2100, -2688, 5904, 26112, 1536, 17952;
    -5550, -2100, -5376, -2688, 5904, 1536, 26112, 17952;
    -17880, 768, 768, -14208, 16896, 17952, 17952, 88128]
  | 2 => !![
    7428, 168, -540, -540, -6144, -6144, -7848, -15504;
    168, 9504, -576, -576, -4032, -4032, -2880, -12864;
    -540, -576, 10944, -4584, -192, -6912, -2112, -384;
    -540, -576, -4584, 10944, -6912, -192, -2112, -384;
    -6144, -4032, -192, -6912, 33792, -3264, 7488, 17664;
    -6144, -4032, -6912, -192, -3264, 33792, 7488, 17664;
    -7848, -2880, -2112, -2112, 7488, 7488, 26688, 7872;
    -15504, -12864, -384, -384, 17664, 17664, 7872, 92160]
  | 3 => !![
    4604, -552, -552, -552, -3936, -3936, -3936, -6592;
    -552, 7488, -2496, -2496, 1152, 1152, -4992, -192;
    -552, -2496, 7488, -2496, 1152, -4992, 1152, -192;
    -552, -2496, -2496, 7488, -4992, 1152, 1152, -192;
    -3936, 1152, 1152, -4992, 15552, 1536, 1536, 4992;
    -3936, 1152, -4992, 1152, 1536, 15552, 1536, 4992;
    -3936, -4992, 1152, 1152, 1536, 1536, 15552, 4992;
    -6592, -192, -192, -192, 4992, 4992, 4992, 25088]

/-- Every repaired scaled integer matrix `thirdScaledMatrix i` is symmetric. -/
theorem thirdScaledMatrix_isSymm (i : Fin 4) : (thirdScaledMatrix i).IsSymm := by
  fin_cases i <;> decide

/-- Every repaired scaled integer matrix annihilates the constant-`1/3` flag vector
`![8, 4, 4, 4, 2, 2, 2, 1]` (exact complementary slackness). -/
theorem thirdScaledMatrix_mulVec_constFlag (i : Fin 4) :
    (thirdScaledMatrix i).mulVec ![8, 4, 4, 4, 2, 2, 2, 1] = 0 := by
  fin_cases i <;> decide

/-- The four repaired real `(1/3, 2/3)` flag certificate matrices
`(thirdDenom : ℝ)⁻¹ • thirdScaledMatrix i`. -/
noncomputable def thirdMatrix (i : Fin 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  ((thirdDenom : ℝ)⁻¹ : ℝ) • (thirdScaledMatrix i).map ((↑) : ℤ → ℝ)

/-- Definitional formula for `thirdMatrix`. -/
theorem thirdMatrix_def (i : Fin 4) :
    thirdMatrix i = ((thirdDenom : ℝ)⁻¹ : ℝ) • (thirdScaledMatrix i).map ((↑) : ℤ → ℝ) := by
  rfl

/-- Entrywise formula for `thirdMatrix`. -/
@[simp]
theorem thirdMatrix_apply (i : Fin 4) (a b : Fin 8) :
    thirdMatrix i a b = (thirdDenom : ℝ)⁻¹ * (thirdScaledMatrix i a b : ℝ) := by
  simp [thirdMatrix]

/-- Every repaired real certificate matrix `thirdMatrix i` is symmetric. -/
theorem thirdMatrix_isSymm (i : Fin 4) : (thirdMatrix i).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, thirdMatrix_apply, thirdMatrix_apply,
    (thirdScaledMatrix_isSymm i).apply a b]

end RepairedCertificate

section PosSemidefVerification

private def thirdSosTerms : Fin 4 → List (ℕ × (Fin 8 → ℤ))
  | 0 => [
    (1, ![53, 8, 0, 0, -54, -55, -55, -128]),
    (1, ![0, 13, -56, 17, -9, 63, -10, 16]),
    (1, ![0, 43, 0, -23, 26, 3, -69, 0]),
    (1, ![0, 0, 0, 46, -51, -10, -19, -24]),
    (1, ![0, 0, 0, 0, 26, -54, 17, 22]),
    (1, ![0, 0, 0, 0, 43, 0, -24, -38]),
    (1, ![0, 0, 0, 0, 0, 0, 25, -50]),
    (6, ![1, -1, -1, 0, 0, 0, 0, 0]),
    (58, ![1, -1, 0, -1, 0, 0, 0, 0]),
    (52, ![1, -2, 0, 1, -2, 0, 0, 0]),
    (9, ![1, -2, 0, 0, 1, -1, 0, 0]),
    (33, ![1, -2, 0, 0, 1, 0, -1, 0]),
    (24, ![1, -2, 0, 0, 0, 0, 1, -2]),
    (14, ![0, 2, -1, -1, 0, 0, 0, 0]),
    (20, ![0, 1, -1, 1, -2, 0, 0, 0]),
    (12, ![0, 1, -1, 0, 1, -1, 0, 0]),
    (28, ![0, 1, -1, 0, 0, 0, 1, -2]),
    (86, ![0, 1, 0, 0, -2, 0, 0, 0]),
    (18, ![0, 1, 0, -1, -1, 1, 0, 0]),
    (57, ![0, 1, 0, -1, 1, 0, -1, 0]),
    (32, ![0, 1, 0, -1, 0, 0, 1, -2]),
    (8, ![0, 0, 0, 1, -3, 1, 0, 0]),
    (72, ![0, 0, 0, 1, -1, 0, -1, 0]),
    (36, ![0, 0, 0, 1, -2, 0, 1, -2]),
    (26, ![0, 0, 0, 0, 0, -1, 1, 0]),
    (38, ![0, 0, 0, 0, 1, -1, -1, 2]),
    (63, ![0, 0, 0, 0, 1, 0, 0, -2]),
    (65, ![1, -2, 0, 0, 0, 0, 0, 0]),
    (148, ![0, 1, -1, 0, 0, 0, 0, 0]),
    (29, ![0, 1, 0, -1, 0, 0, 0, 0]),
    (34, ![0, 0, 0, 1, -2, 0, 0, 0]),
    (14, ![0, 0, 0, 0, 1, -1, 0, 0]),
    (45, ![0, 0, 0, 0, 1, 0, -1, 0]),
    (16, ![0, 0, 0, 0, 0, 0, 1, -2])]
  | 1 => [
    (1, ![88, -7, -16, 26, -130, -63, -63, -204]),
    (1, ![0, 5, -81, 22, -24, 38, 79, 30]),
    (1, ![0, 69, 0, -25, 47, -87, -42, -12]),
    (1, ![0, 0, 0, 99, -68, -41, -39, -100]),
    (1, ![0, 0, 0, 0, -2, -105, 102, 10]),
    (1, ![0, 0, 0, 0, 90, 0, -6, -168]),
    (1, ![0, 0, 0, 0, 0, 0, 38, -76]),
    (43, ![1, -3, 1, 0, 0, 0, 0, 0]),
    (6, ![1, -1, 0, -1, 0, 0, 0, 0]),
    (22, ![1, -2, 0, 1, -2, 0, 0, 0]),
    (6, ![1, -2, 0, 0, 1, -1, 0, 0]),
    (30, ![1, -2, 0, 0, -1, 0, 1, 0]),
    (36, ![1, -2, 0, 0, 0, 0, -1, 2]),
    (30, ![0, 0, -1, 1, 0, 0, 0, 0]),
    (20, ![0, 1, -1, -1, 2, 0, 0, 0]),
    (30, ![0, 1, -1, 0, -1, 1, 0, 0]),
    (18, ![0, 1, -1, 0, -1, 0, 1, 0]),
    (33, ![0, 1, -1, 0, 0, 0, -1, 2]),
    (81, ![0, 1, 0, 0, -2, 0, 0, 0]),
    (46, ![0, 1, 0, -1, 1, -1, 0, 0]),
    (13, ![0, 1, 0, -1, -1, 0, 1, 0]),
    (48, ![0, 1, 0, -1, 0, 0, -1, 2]),
    (48, ![0, 0, 0, 1, -1, -1, 0, 0]),
    (54, ![0, 0, 0, 1, -3, 0, 1, 0]),
    (66, ![0, 0, 0, 1, -2, 0, -1, 2]),
    (45, ![0, 0, 0, 0, 0, -1, 1, 0]),
    (67, ![0, 0, 0, 0, 1, -1, -1, 2]),
    (65, ![0, 0, 0, 0, 1, 0, -2, 2]),
    (213, ![1, -2, 0, 0, 0, 0, 0, 0]),
    (125, ![0, 1, -1, 0, 0, 0, 0, 0]),
    (246, ![0, 1, 0, -1, 0, 0, 0, 0]),
    (187, ![0, 0, 0, 1, -2, 0, 0, 0]),
    (182, ![0, 0, 0, 0, 1, -1, 0, 0]),
    (36, ![0, 0, 0, 0, 1, 0, -1, 0]),
    (27, ![0, 0, 0, 0, 0, 0, 1, -2])]
  | 2 => [
    (1, ![83, 15, -7, -6, -74, -74, -95, -186]),
    (1, ![0, 0, -102, 45, 6, 73, 27, 16]),
    (1, ![0, 78, 0, 1, -38, -37, -18, -130]),
    (1, ![0, 0, 0, 88, -74, -45, -45, -24]),
    (1, ![0, 0, 0, 0, 97, -138, 29, 24]),
    (1, ![0, 0, 0, 0, 93, 0, -65, -56]),
    (1, ![0, 0, 0, 0, 0, 0, 92, -184]),
    (41, ![1, -3, 1, 0, 0, 0, 0, 0]),
    (42, ![1, -1, 0, -1, 0, 0, 0, 0]),
    (2, ![1, -2, 0, 0, 1, -1, 0, 0]),
    (4, ![1, -2, 0, 0, -1, 0, 1, 0]),
    (33, ![1, -2, 0, 0, 0, 0, 1, -2]),
    (102, ![0, 0, -1, 1, 0, 0, 0, 0]),
    (66, ![0, 1, -1, -1, 2, 0, 0, 0]),
    (16, ![0, 1, -1, 0, 1, -1, 0, 0]),
    (50, ![0, 1, -1, 0, -1, 0, 1, 0]),
    (27, ![0, 1, -1, 0, 0, 0, -1, 2]),
    (72, ![0, 1, 0, 0, -2, 0, 0, 0]),
    (24, ![0, 1, 0, -1, 1, -1, 0, 0]),
    (60, ![0, 1, 0, -1, 1, 0, -1, 0]),
    (60, ![0, 1, 0, -1, 0, 0, 1, -2]),
    (52, ![0, 0, 0, 1, -3, 1, 0, 0]),
    (32, ![0, 0, 0, 1, -3, 0, 1, 0]),
    (49, ![0, 0, 0, 1, -2, 0, 1, -2]),
    (125, ![0, 0, 0, 0, 0, -1, 1, 0]),
    (77, ![0, 0, 0, 0, 1, -1, 1, -2]),
    (37, ![0, 0, 0, 0, 1, 0, 0, -2]),
    (417, ![1, -2, 0, 0, 0, 0, 0, 0]),
    (189, ![0, 1, -1, 0, 0, 0, 0, 0]),
    (396, ![0, 1, 0, -1, 0, 0, 0, 0]),
    (255, ![0, 0, 0, 1, -2, 0, 0, 0]),
    (253, ![0, 0, 0, 0, 1, -1, 0, 0]),
    (255, ![0, 0, 0, 0, 1, 0, -1, 0]),
    (283, ![0, 0, 0, 0, 0, 0, 1, -2])]
  | 3 => [
    (1, ![65, 2, -8, -8, -61, -60, -60, -102]),
    (1, ![0, 25, -84, 31, -9, 66, -7, 12]),
    (1, ![0, 69, 0, -43, 23, -5, -68, -4]),
    (1, ![0, 0, 0, 63, -57, -25, -31, -26]),
    (1, ![0, 0, 0, 0, 31, -81, 34, 32]),
    (1, ![0, 0, 0, 0, 70, 0, -46, -48]),
    (1, ![0, 0, 0, 0, 0, 0, 48, -96]),
    (32, ![1, -1, -1, 0, 0, 0, 0, 0]),
    (44, ![1, -1, 0, -1, 0, 0, 0, 0]),
    (12, ![1, -2, 0, 1, -2, 0, 0, 0]),
    (36, ![1, -2, 0, 0, 1, -1, 0, 0]),
    (17, ![1, -2, 0, 0, 1, 0, -1, 0]),
    (19, ![1, -2, 0, 0, 0, 0, -1, 2]),
    (76, ![0, 2, -1, -1, 0, 0, 0, 0]),
    (32, ![0, 1, -1, 1, -2, 0, 0, 0]),
    (72, ![0, 1, -1, 0, 1, -1, 0, 0]),
    (84, ![0, 1, -1, 0, 1, 0, -1, 0]),
    (58, ![0, 1, 0, 0, -2, 0, 0, 0]),
    (33, ![0, 1, 0, -1, 1, -1, 0, 0]),
    (39, ![0, 1, 0, -1, -1, 0, 1, 0]),
    (32, ![0, 1, 0, -1, 0, 0, -1, 2]),
    (47, ![0, 0, 0, 1, -1, -1, 0, 0]),
    (75, ![0, 0, 0, 1, -2, 0, -1, 2]),
    (38, ![0, 0, 0, 0, 2, -1, -1, 0]),
    (1, ![0, 0, 0, 0, 1, -1, 1, -2]),
    (79, ![0, 0, 0, 0, 1, 0, -2, 2]),
    (219, ![1, -2, 0, 0, 0, 0, 0, 0]),
    (72, ![0, 1, -1, 0, 0, 0, 0, 0]),
    (84, ![0, 1, 0, -1, 0, 0, 0, 0]),
    (171, ![0, 0, 0, 1, -2, 0, 0, 0]),
    (158, ![0, 0, 0, 0, 1, -1, 0, 0]),
    (1, ![0, 0, 0, 0, 1, 0, -1, 0]),
    (120, ![0, 0, 0, 0, 0, 0, 1, -2])]

private lemma thirdScaledMatrix_eq_sos (i : Fin 4) (a b : Fin 8) :
    (1 : ℤ) * thirdScaledMatrix i a b = sosEntrySum (thirdSosTerms i) a b := by
  fin_cases i <;> revert a b <;> decide

/-- Every repaired real certificate matrix `thirdMatrix i` (`i : Fin 4`) is positive
semidefinite. -/
theorem thirdMatrix_posSemidef (i : Fin 4) : (thirdMatrix i).PosSemidef := by
  rw [thirdMatrix_def]
  exact posSemidef_of_nat_sos_entry thirdDenom 1 (by decide)
    (thirdScaledMatrix i) (thirdSosTerms i) (thirdScaledMatrix_eq_sos i)

end PosSemidefVerification

section ClassInequalitiesAndMainTheorem

private def allPow2Bool (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => allPow2Bool p d lo && allPow2Bool p d (lo + (1 <<< d))

private lemma allPow2Bool_iff (p : ℕ → Bool) :
    ∀ (d lo : ℕ), allPow2Bool p d lo = true ↔ ∀ k < 2 ^ d, p (lo + k) = true
  | 0, lo => by simp [allPow2Bool]
  | d + 1, lo => by
    have ih := allPow2Bool_iff p d
    simp only [allPow2Bool, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hk1 : k < 2 ^ d
      · exact h1 k hk1
      · have hk2 : k - 2 ^ d < 2 ^ d := by omega
        have hadd : lo + 2 ^ d + (k - 2 ^ d) = lo + k := by omega
        simpa [hadd] using h2 (k - 2 ^ d) hk2
    · intro h
      refine ⟨fun k hk ↦ h k (by omega), fun k hk ↦ ?_⟩
      simpa [Nat.add_assoc] using h (2 ^ d + k) (by omega)

private def gluedClsChunk (c : ℕ) : ℕ :=
  match c with
  | 0 => 0x38a287246246183183142081204102102102081081081040
  | 1 => 0x38a24624628714218318308138a246287246183142183081
  | 2 => 0x51140c3cb40c24628724610251140c40c3cb287246246102
  | 3 => 0x69551151151138a38a38a2045113cb40c40c246246287102
  | 4 => 0x51044c40a3c93072c62441823892862862451c31821820c1
  | 5 => 0x61248c48c48d3473073071c351040a44c3c93072442c6182
  | 6 => 0x7196535d15d248c44c40a2866d75d25d258f48d3c93c9245
  | 7 => 0x79d7197196d76125105103897195d16535d248c40a44c286
  | 8 => 0x69455150e50e44a44a38828450f44b4094093063062841c2
  | 9 => 0x7176515d065248a4cc44a3067176516525d04cc48a44a306
  | 10 => 0x79c7596d47185d065250e40979c7597186d46525d050e409
  | 11 => 0x81f7dd79c79c71771769450f7dd75575975965165155144b
  | 12 => 0x79b75771471465065060e4896d65cf5cf5cf489489489345
  | 13 => 0x79b71471475760e65065048979b71475771465060e650489
  | 14 => 0x81e7dc79a7dc7147577145cf81e7dc7dc79a7577147145cf
  | _ => 0x86081e81e81e79b79b79b6d681e79a7dc7dc7147147575cf

private def gluedClsTable (i : Fin 4) (a b : Fin 8) (e45 : Bool) : Fin 34 :=
  let idx := (((i.val * 8 + a.val) * 8 + b.val) * 2) + (if e45 then 1 else 0)
  ⟨((gluedClsChunk (idx >>> 5) >>> ((idx &&& 31) * 6)) &&& 63) % 34,
    Nat.mod_lt _ (by decide)⟩

private def gluedClsMatch (k : ℕ) : Bool :=
  let i : Fin 4 := ⟨(k >>> 7) % 4, Nat.mod_lt _ (by decide)⟩
  let a : Fin 8 := ⟨(k >>> 4) % 8, Nat.mod_lt _ (by decide)⟩
  let b : Fin 8 := ⟨(k >>> 1) % 8, Nat.mod_lt _ (by decide)⟩
  let e45 : Bool := (k &&& 1) == 1
  gluedClsIdx i a b e45 == gluedClsTable i a b e45

private theorem gluedClsMatch_check : allPow2Bool gluedClsMatch 9 0 = true := by
  decide

private lemma gluedClsIdx_eq_table (i : Fin 4) (a b : Fin 8) (e45 : Bool) :
    gluedClsIdx i a b e45 = gluedClsTable i a b e45 := by
  let k := (((i.val * 8 + a.val) * 8 + b.val) * 2) + (if e45 then 1 else 0)
  have hk : k < 2 ^ 9 := by
    have hi := i.isLt; have ha := a.isLt; have hb := b.isLt
    cases e45 <;> dsimp [k] <;> omega
  have h := (allPow2Bool_iff gluedClsMatch 9 0).mp gluedClsMatch_check k hk
  have hi_eq : (⟨(k >>> 7) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = i := by
    apply Fin.ext
    have hi := i.isLt; have ha := a.isLt; have hb := b.isLt
    cases e45 <;> simp [k, Nat.shiftRight_eq_div_pow] <;> omega
  have ha_eq : (⟨(k >>> 4) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = a := by
    apply Fin.ext
    have hi := i.isLt; have ha := a.isLt; have hb := b.isLt
    cases e45 <;> simp [k, Nat.shiftRight_eq_div_pow] <;> omega
  have hb_eq : (⟨(k >>> 1) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = b := by
    apply Fin.ext
    have hi := i.isLt; have ha := a.isLt; have hb := b.isLt
    cases e45 <;> simp [k, Nat.shiftRight_eq_div_pow]
    · omega
  have he_eq : ((k &&& 1) == 1) = e45 := by
    cases e45 <;> simp [k, Nat.and_one_is_mod]
  simp only [Nat.zero_add, gluedClsMatch, hi_eq, ha_eq, hb_eq, he_eq, beq_iff_eq] at h
  exact h

private def flagQuadSumFast (S : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ) (s : Fin 34) : ℤ :=
  (Fin.foldl 4 (fun acc i ↦
    acc + Fin.foldl 8 (fun acc' a ↦
      acc' + Fin.foldl 8 (fun acc'' b ↦
        acc'' + if gluedClsTable i a b false == s || gluedClsTable i a b true == s
          then S i a b else 0) 0) 0) 0)

private lemma foldl_add_eq_sum {n : ℕ} (f : Fin n → ℤ) :
    ∀ init : ℤ, Fin.foldl n (fun acc i ↦ acc + f i) init = init + ∑ i : Fin n, f i := by
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]
    ring

private lemma flagQuadSum_eq_fast (S : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ) (s : Fin 34) :
    flagQuadSum S s = flagQuadSumFast S s := by
  rw [flagQuadSum_eq_sum]
  simp only [flagQuadSumFast, foldl_add_eq_sum, zero_add, gluedClsIdx_eq_table,
    Bool.or_eq_true, beq_iff_eq]

private def thirdEqPred (s : Fin 34) : Bool :=
  ((600 * (1 : ℤ) * 3 + 480 * (2 : ℤ) * 3) * (thirdDenom : ℤ) * (1 : ℤ) ^ 3 * (2 : ℤ) ^ 4 ==
    5 * (c4InjCount s : ℤ) * (thirdDenom : ℤ) * (3 : ℤ) ^ 4 * 3 * (2 : ℤ) ^ 4 +
    4 * (c5ComplInjCount s : ℤ) * (thirdDenom : ℤ) * 3 * (3 : ℤ) ^ 5 * (1 : ℤ) ^ 3 -
    20 * flagQuadSumFast thirdScaledMatrix s * (autVal s : ℤ) * 3 * 3 *
      (1 : ℤ) ^ 3 * (2 : ℤ) ^ 4)

private theorem thirdEqPred_check :
    allPow2Bool (fun s ↦ if hs : s < 34 then thirdEqPred ⟨s, hs⟩ else true) 6 0 = true := by
  decide

/-- Exact `34`-class flag certificate equality for `thirdScaledMatrix` at `(1/3, 2/3)`. -/
theorem flagQuadSum_thirdScaledMatrix_eq (s : Fin 34) :
    (600 * (1 : ℤ) * 3 + 480 * (2 : ℤ) * 3) * (thirdDenom : ℤ) * (1 : ℤ) ^ 3 * (2 : ℤ) ^ 4 =
      5 * (c4InjCount s : ℤ) * (thirdDenom : ℤ) * (3 : ℤ) ^ 4 * 3 * (2 : ℤ) ^ 4 +
      4 * (c5ComplInjCount s : ℤ) * (thirdDenom : ℤ) * 3 * (3 : ℤ) ^ 5 * (1 : ℤ) ^ 3 -
      20 * flagQuadSum thirdScaledMatrix s * (autVal s : ℤ) * 3 * 3 *
        (1 : ℤ) ^ 3 * (2 : ℤ) ^ 4 := by
  rw [flagQuadSum_eq_fast]
  have h := (allPow2Bool_iff _ 6 0).mp thirdEqPred_check s.val (lt_trans s.isLt (by decide))
  simp only [Nat.zero_add, s.isLt, ↓reduceDIte, Fin.eta] at h
  exact beq_iff_eq.mp h

/-- The `34`-class integer flag inequality for `thirdScaledMatrix` at `(1/3, 2/3)`. -/
theorem flagQuadSum_thirdScaledMatrix_le (s : Fin 34) :
    (600 * (1 / 3 : ℚ).num * ((2 / 3 : ℚ).den : ℤ) +
      480 * (2 / 3 : ℚ).num * ((1 / 3 : ℚ).den : ℤ)) *
        (thirdDenom : ℤ) * (1 / 3 : ℚ).num ^ 3 * (2 / 3 : ℚ).num ^ 4 ≤
      5 * (c4InjCount s : ℤ) * (thirdDenom : ℤ) * ((1 / 3 : ℚ).den : ℤ) ^ 4 *
        ((2 / 3 : ℚ).den : ℤ) * (2 / 3 : ℚ).num ^ 4 +
      4 * (c5ComplInjCount s : ℤ) * (thirdDenom : ℤ) * ((1 / 3 : ℚ).den : ℤ) *
        ((2 / 3 : ℚ).den : ℤ) ^ 5 * (1 / 3 : ℚ).num ^ 3 -
      20 * flagQuadSum thirdScaledMatrix s * (autVal s : ℤ) *
        ((1 / 3 : ℚ).den : ℤ) * ((2 / 3 : ℚ).den : ℤ) *
        (1 / 3 : ℚ).num ^ 3 * (2 / 3 : ℚ).num ^ 4 := by
  have hn1 : (1 / 3 : ℚ).num = 1 := by norm_num
  have hd1 : (1 / 3 : ℚ).den = 3 := by norm_num
  have hn2 : (2 / 3 : ℚ).num = 2 := by norm_num
  have hd2 : (2 / 3 : ℚ).den = 3 := by norm_num
  rw [hn1, hd1, hn2, hd2]
  exact le_of_eq (flagQuadSum_thirdScaledMatrix_eq s)

/-- `(C₄, C₅)` is `(1/3, 2/3)`-common. -/
theorem isCommonPair_cycleGraph_four_five_third :
    IsCommonPair (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5) (1 / 3) (2 / 3) := by
  have h : IsCommonPair (SimpleGraph.cycleGraph 4) (SimpleGraph.cycleGraph 5)
      ((1 / 3 : ℚ) : ℝ) ((2 / 3 : ℚ) : ℝ) :=
    isCommonPair_cycleGraph_four_five_of_scaledInt (1 / 3) (2 / 3) (by norm_num)
      (by norm_num) (by norm_num) thirdDenom thirdDenom_pos thirdScaledMatrix
      (fun i ↦ by simpa [thirdMatrix_def] using thirdMatrix_posSemidef i)
      flagQuadSum_thirdScaledMatrix_le
  simpa using h

end ClassInequalitiesAndMainTheorem

end Papers.arxiv_2208_02045
