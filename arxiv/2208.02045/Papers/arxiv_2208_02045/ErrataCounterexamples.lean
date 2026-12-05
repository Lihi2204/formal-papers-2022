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

public import Papers.arxiv_2208_02045.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Counterexamples to the Printed `(1/3, 2/3)` Flag Certificates

This module transcribes verbatim the four printed `8 × 8` matrices `M'₁, …, M'₄` from Section 5
(`common1.tex:1286-1324`) of Natalie Behague, Natasha Morrison, and Jonathan A. Noel,
*Common Pairs of Graphs* (`arXiv:2208.02045`), and proves under standard Lean axioms that none
of the four printed matrices is positive semidefinite.

## Main declarations

- `printedThirdScaledMatrix`, `printedThirdMatrixRat`, `printedThirdMatrix`: the verbatim integer
  matrices `S'₁, …, S'₄` (`common1.tex:1288-1323`), rational `(1 / 53084160) • S'ᵢ`, and real
  lifts `M'ᵢ`.
- `printedThirdMatrix_isSymm`: symmetry of each `M'ᵢ`.
- `thirdConstantFlagVecInt`, `thirdConstantFlagVec`: the constant-`1/3` graphon flag vector
  `v₁₃ = (8, 4, 4, 4, 2, 2, 2, 1)`.
- `thirdConstantFlagVec_quadForm_printedThirdMatrix`,
  `printedThirdMatrix_mulVec_thirdConstantFlagVec_ne_zero`: complementary-slackness failure
  (`v₁₃ᵀ M'ᵢ v₁₃ = 0` yet `M'ᵢ *ᵥ v₁₃ ≠ 0`).
- `errataWitnessVecInt`, `errataWitnessVec`,
  `errataWitnessVec_quadForm_printedThirdMatrix_neg`, `printedThirdMatrix_not_posSemidef`:
  explicit integer witnesses `zᵢ ∈ ℤ⁸` giving `zᵢᵀ S'ᵢ zᵢ ∈ {-60, -696, -3456, -120}` and
  refuting `(printedThirdMatrix i).PosSemidef` for every `i : Fin 4`.

## Source correspondence

- `common1.tex:1286-1323` -> `printedThirdScaledMatrix`, `printedThirdMatrixRat`,
  `printedThirdMatrix`.
- `common1.tex:1286-1324` (claim that the printed `(1/3, 2/3)` matrices are positive
  semidefinite) -> refuted for all `i : Fin 4` by `printedThirdMatrix_not_posSemidef`.

## Formalization Notes

In `common1.tex:1286-1324`, each printed matrix `M'ᵢ = (1 / 53084160) * S'ᵢ` satisfies
`v₁₃ᵀ M'ᵢ v₁₃ = 0` for `v₁₃ = (8, 4, 4, 4, 2, 2, 2, 1)` while `M'ᵢ *ᵥ v₁₃ ≠ 0`, violating
positive-semidefinite complementary slackness. Every `M'ᵢ` (`i : Fin 4`) attains a negative
quadratic-form value on `errataWitnessVec i` and is therefore not positive semidefinite.
-/

public section

namespace Papers.arxiv_2208_02045

section PrintedMatrices

/-- The four `8 × 8` integer matrices `S'₁, …, S'₄` printed verbatim in `common1.tex:1288-1323`
(indexed by `0, 1, 2, 3 : Fin 4`), before scaling by `1 / 53084160`. -/
def printedThirdScaledMatrix : Fin 4 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => !![
    42246144, 582094, 582094, 582094, -42135552, -42135552, -42135552, -92141034;
    582094, 49243392, -15842304, -15842304, 7796736, 7796736, -46514496, -13049856;
    582094, -15842304, 49243392, -15842304, 7796736, -46514496, 7796736, -13049856;
    582094, -15842304, -15842304, 49243392, -46514496, 7796736, 7796736, -13049856;
    -42135552, 7796736, 7796736, -46514496, 138599424, 21676032, 21676032, 96865624;
    -42135552, 7796736, -46514496, 7796736, 21676032, 138599424, 21676032, 96865624;
    -42135552, -46514496, 7796736, 7796736, 21676032, 21676032, 138599424, 96865624;
    -92141034, -13049856, -13049856, -13049856, 96865624, 96865624, 96865624, 312532992]
  | 1 => !![
    107984172, -18972513, -18972513, 41642346, -163858752, -76966047, -76966047, -243081216;
    -18972513, 98249718, -4893696, -36052992, 56408379, -75589632, -25408512, 11747760;
    -18972513, -4893696, 98249718, -36052992, 56408379, -25408512, -75589632, 11747760;
    41642346, -36052992, -36052992, 162533628, -171260478, -38375424, -38375424, -198826518;
    -163858752, 56408379, 56408379, -171260478, 487876608, 83816640, 83816640, 233625600;
    -76966047, -75589632, -25408512, -38375424, 83816640, 359826702, 20736000, 244463616;
    -76966047, -25408512, -75589632, -38375424, 83816640, 20736000, 359826702, 244463616;
    -243081216, 11747760, 11747760, -198826518, 233625600, 244463616, 244463616, 1200867840]
  | 2 => !![
    101172144, 5282292, -6580224, -6580224, -85681152, -85681152, -110108160, -214922952;
    5282292, 126774228, -8879739, -8879739, -55406592, -55406592, -39429504, -177831936;
    -6580224, -8879739, 151234560, -62871552, -3815424, -96242688, -30360144, -4455024;
    -6580224, -8879739, -62871552, 151234560, -96242688, -3815424, -30360144, -4455024;
    -85681152, -55406592, -3815424, -96242688, 466255872, -44568576, 109264896, 245402496;
    -85681152, -55406592, -96242688, -3815424, -44568576, 466255872, 109264896, 245402496;
    -110108160, -39429504, -30360144, -30360144, 109264896, 109264896, 367946496, 108512640;
    -214922952, -177831936, -4455024, -4455024, 245402496, 245402496, 108512640, 1267716096]
  | 3 => !![
    64971648, -8197220, -8197220, -8197220, -54645562, -54645562, -54645562, -93533184;
    -8197220, 104755556, -34466080, -34466080, 15801488, 15801488, -69672960, -1575936;
    -8197220, -34466080, 104755556, -34466080, 15801488, -69672960, 15801488, -1575936;
    -8197220, -34466080, -34466080, 104755556, -69672960, 15801488, 15801488, -1575936;
    -54645562, 15801488, 15801488, -69672960, 214917120, 22387584, 22387584, 70060032;
    -54645562, 15801488, -69672960, 15801488, 22387584, 214917120, 22387584, 70060032;
    -54645562, -69672960, 15801488, 15801488, 22387584, 22387584, 214917120, 70060032;
    -93533184, -1575936, -1575936, -1575936, 70060032, 70060032, 70060032, 346816512]

/-- Explicit matrix value for `printedThirdScaledMatrix 0` (`S'₁`). -/
theorem printedThirdScaledMatrix_zero :
    printedThirdScaledMatrix 0 = !![
    42246144, 582094, 582094, 582094, -42135552, -42135552, -42135552, -92141034;
    582094, 49243392, -15842304, -15842304, 7796736, 7796736, -46514496, -13049856;
    582094, -15842304, 49243392, -15842304, 7796736, -46514496, 7796736, -13049856;
    582094, -15842304, -15842304, 49243392, -46514496, 7796736, 7796736, -13049856;
    -42135552, 7796736, 7796736, -46514496, 138599424, 21676032, 21676032, 96865624;
    -42135552, 7796736, -46514496, 7796736, 21676032, 138599424, 21676032, 96865624;
    -42135552, -46514496, 7796736, 7796736, 21676032, 21676032, 138599424, 96865624;
    -92141034, -13049856, -13049856, -13049856, 96865624, 96865624, 96865624, 312532992] := by
  rfl

/-- Explicit matrix value for `printedThirdScaledMatrix 1` (`S'₂`). -/
theorem printedThirdScaledMatrix_one :
    printedThirdScaledMatrix 1 = !![
    107984172, -18972513, -18972513, 41642346, -163858752, -76966047, -76966047, -243081216;
    -18972513, 98249718, -4893696, -36052992, 56408379, -75589632, -25408512, 11747760;
    -18972513, -4893696, 98249718, -36052992, 56408379, -25408512, -75589632, 11747760;
    41642346, -36052992, -36052992, 162533628, -171260478, -38375424, -38375424, -198826518;
    -163858752, 56408379, 56408379, -171260478, 487876608, 83816640, 83816640, 233625600;
    -76966047, -75589632, -25408512, -38375424, 83816640, 359826702, 20736000, 244463616;
    -76966047, -25408512, -75589632, -38375424, 83816640, 20736000, 359826702, 244463616;
    -243081216, 11747760, 11747760, -198826518, 233625600, 244463616, 244463616, 1200867840] :=
  by rfl

/-- Explicit matrix value for `printedThirdScaledMatrix 2` (`S'₃`). -/
theorem printedThirdScaledMatrix_two :
    printedThirdScaledMatrix 2 = !![
    101172144, 5282292, -6580224, -6580224, -85681152, -85681152, -110108160, -214922952;
    5282292, 126774228, -8879739, -8879739, -55406592, -55406592, -39429504, -177831936;
    -6580224, -8879739, 151234560, -62871552, -3815424, -96242688, -30360144, -4455024;
    -6580224, -8879739, -62871552, 151234560, -96242688, -3815424, -30360144, -4455024;
    -85681152, -55406592, -3815424, -96242688, 466255872, -44568576, 109264896, 245402496;
    -85681152, -55406592, -96242688, -3815424, -44568576, 466255872, 109264896, 245402496;
    -110108160, -39429504, -30360144, -30360144, 109264896, 109264896, 367946496, 108512640;
    -214922952, -177831936, -4455024, -4455024, 245402496, 245402496, 108512640, 1267716096] :=
  by rfl

/-- Explicit matrix value for `printedThirdScaledMatrix 3` (`S'₄`). -/
theorem printedThirdScaledMatrix_three :
    printedThirdScaledMatrix 3 = !![
    64971648, -8197220, -8197220, -8197220, -54645562, -54645562, -54645562, -93533184;
    -8197220, 104755556, -34466080, -34466080, 15801488, 15801488, -69672960, -1575936;
    -8197220, -34466080, 104755556, -34466080, 15801488, -69672960, 15801488, -1575936;
    -8197220, -34466080, -34466080, 104755556, -69672960, 15801488, 15801488, -1575936;
    -54645562, 15801488, 15801488, -69672960, 214917120, 22387584, 22387584, 70060032;
    -54645562, 15801488, -69672960, 15801488, 22387584, 214917120, 22387584, 70060032;
    -54645562, -69672960, 15801488, 15801488, 22387584, 22387584, 214917120, 70060032;
    -93533184, -1575936, -1575936, -1575936, 70060032, 70060032, 70060032, 346816512] := by
  rfl

/-- Every printed scaled integer matrix `S'ᵢ` is symmetric. -/
theorem printedThirdScaledMatrix_isSymm (i : Fin 4) : (printedThirdScaledMatrix i).IsSymm := by
  fin_cases i <;> decide

/-- The four printed rational `(1/3, 2/3)` certificate matrices `(1 / 53084160) • S'ᵢ`. -/
def printedThirdMatrixRat (i : Fin 4) : Matrix (Fin 8) (Fin 8) ℚ :=
  (1 / 53084160 : ℚ) • (printedThirdScaledMatrix i).map ((↑) : ℤ → ℚ)

/-- Definitional unfolding of `printedThirdMatrixRat`. -/
theorem printedThirdMatrixRat_def (i : Fin 4) :
    printedThirdMatrixRat i =
      (1 / 53084160 : ℚ) • (printedThirdScaledMatrix i).map ((↑) : ℤ → ℚ) := by
  rfl

/-- Entrywise formula for `printedThirdMatrixRat`. -/
@[simp]
theorem printedThirdMatrixRat_apply (i : Fin 4) (a b : Fin 8) :
    printedThirdMatrixRat i a b = (1 / 53084160 : ℚ) * (printedThirdScaledMatrix i a b : ℚ) := by
  rfl

/-- Every rational printed matrix `printedThirdMatrixRat i` is symmetric. -/
theorem printedThirdMatrixRat_isSymm (i : Fin 4) : (printedThirdMatrixRat i).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, printedThirdMatrixRat_apply, printedThirdMatrixRat_apply,
    (printedThirdScaledMatrix_isSymm i).apply a b]

/-- The four printed real `(1/3, 2/3)` certificate matrices `M'₁, …, M'₄`
(`common1.tex:1286-1323`). -/
def printedThirdMatrix (i : Fin 4) : Matrix (Fin 8) (Fin 8) ℝ :=
  (printedThirdMatrixRat i).map ((↑) : ℚ → ℝ)

/-- Definitional unfolding of `printedThirdMatrix`. -/
theorem printedThirdMatrix_def (i : Fin 4) :
    printedThirdMatrix i = (printedThirdMatrixRat i).map ((↑) : ℚ → ℝ) := by
  rfl

/-- Entrywise formula for `printedThirdMatrix` in terms of `printedThirdMatrixRat`. -/
@[simp]
theorem printedThirdMatrix_apply (i : Fin 4) (a b : Fin 8) :
    printedThirdMatrix i a b = (printedThirdMatrixRat i a b : ℝ) := by
  rfl

/-- Entrywise formula for `printedThirdMatrix` in terms of `printedThirdScaledMatrix`. -/
theorem printedThirdMatrix_apply_intCast (i : Fin 4) (a b : Fin 8) :
    printedThirdMatrix i a b = (1 / 53084160 : ℝ) * (printedThirdScaledMatrix i a b : ℝ) := by
  simp only [printedThirdMatrix_apply, printedThirdMatrixRat_apply]
  push_cast
  ring

/-- Every printed real matrix `M'ᵢ` (`i : Fin 4`) is symmetric. -/
theorem printedThirdMatrix_isSymm (i : Fin 4) : (printedThirdMatrix i).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply, printedThirdMatrix_apply, printedThirdMatrix_apply,
    (printedThirdMatrixRat_isSymm i).apply a b]

end PrintedMatrices

section CastHelpers

private lemma mulVec_real_of_int {c : ℝ} {S : Matrix (Fin 8) (Fin 8) ℤ}
    {M : Matrix (Fin 8) (Fin 8) ℝ} (hM : ∀ a b : Fin 8, M a b = c * (S a b : ℝ))
    {v : Fin 8 → ℤ} {vR : Fin 8 → ℝ} (hv : ∀ a : Fin 8, vR a = (v a : ℝ)) (a : Fin 8) :
    M.mulVec vR a = c * (((S.mulVec v) a : ℤ) : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, hM, hv, Int.cast_sum, Int.cast_mul, mul_assoc,
    ← Finset.mul_sum]

private lemma quadForm_real_of_int {c : ℝ} {S : Matrix (Fin 8) (Fin 8) ℤ}
    {M : Matrix (Fin 8) (Fin 8) ℝ} (hM : ∀ a b : Fin 8, M a b = c * (S a b : ℝ))
    {u v : Fin 8 → ℤ} {uR vR : Fin 8 → ℝ}
    (hu : ∀ a : Fin 8, uR a = (u a : ℝ)) (hv : ∀ a : Fin 8, vR a = (v a : ℝ)) :
    uR ⬝ᵥ M.mulVec vR = c * ((u ⬝ᵥ S.mulVec v : ℤ) : ℝ) := by
  simp only [dotProduct, mulVec_real_of_int hM hv, hu, mul_left_comm, ← Finset.mul_sum,
    Int.cast_sum, Int.cast_mul]

end CastHelpers

section ComplementarySlacknessFailure

/-- Integer-scaled constant-`1/3` graphon flag vector `v₁₃ = (8, 4, 4, 4, 2, 2, 2, 1)`. -/
def thirdConstantFlagVecInt : Fin 8 → ℤ := ![8, 4, 4, 4, 2, 2, 2, 1]

/-- Definitional unfolding of `thirdConstantFlagVecInt`. -/
theorem thirdConstantFlagVecInt_def :
    thirdConstantFlagVecInt = ![8, 4, 4, 4, 2, 2, 2, 1] := by rfl

/-- Real lift of the constant-`1/3` graphon flag vector `v₁₃ = (8, 4, 4, 4, 2, 2, 2, 1)`. -/
def thirdConstantFlagVec : Fin 8 → ℝ := fun a ↦ (thirdConstantFlagVecInt a : ℝ)

/-- Definitional unfolding of `thirdConstantFlagVec`. -/
theorem thirdConstantFlagVec_def :
    thirdConstantFlagVec = fun a ↦ (thirdConstantFlagVecInt a : ℝ) := by rfl

/-- Entrywise formula for `thirdConstantFlagVec`. -/
@[simp]
theorem thirdConstantFlagVec_apply (a : Fin 8) :
    thirdConstantFlagVec a = (thirdConstantFlagVecInt a : ℝ) := by rfl

/-- Every printed scaled matrix `S'ᵢ` vanishes quadratically on `v₁₃`. -/
theorem thirdConstantFlagVecInt_quadForm_printedThirdScaledMatrix (i : Fin 4) :
    thirdConstantFlagVecInt ⬝ᵥ (printedThirdScaledMatrix i).mulVec thirdConstantFlagVecInt =
      0 := by
  revert i
  decide

/-- Every printed matrix `M'ᵢ` satisfies `v₁₃ᵀ M'ᵢ v₁₃ = 0`. -/
theorem thirdConstantFlagVec_quadForm_printedThirdMatrix (i : Fin 4) :
    star thirdConstantFlagVec ⬝ᵥ (printedThirdMatrix i).mulVec thirdConstantFlagVec = 0 := by
  have hstar : star thirdConstantFlagVec = thirdConstantFlagVec := by ext a; simp
  rw [hstar, quadForm_real_of_int (printedThirdMatrix_apply_intCast i)
    thirdConstantFlagVec_apply thirdConstantFlagVec_apply,
    thirdConstantFlagVecInt_quadForm_printedThirdScaledMatrix i]
  simp

/-- Exact `0`-th coordinate of `S'ᵢ *ᵥ v₁₃`, showing `S'ᵢ *ᵥ v₁₃ ≠ 0` for each `i : Fin 4`. -/
theorem printedThirdScaledMatrix_mulVec_thirdConstantFlagVecInt_zero (i : Fin 4) :
    (printedThirdScaledMatrix i).mulVec thirdConstantFlagVecInt 0 =
      ![-66, -252, 648, -12] i := by
  revert i
  decide

/-- None of the printed scaled matrices `S'ᵢ` annihilates `v₁₃`. -/
theorem printedThirdScaledMatrix_mulVec_thirdConstantFlagVecInt_ne_zero (i : Fin 4) :
    (printedThirdScaledMatrix i).mulVec thirdConstantFlagVecInt ≠ 0 := by
  have h0 : (printedThirdScaledMatrix i).mulVec thirdConstantFlagVecInt 0 ≠ 0 := by
    rw [printedThirdScaledMatrix_mulVec_thirdConstantFlagVecInt_zero i]
    revert i
    decide
  exact fun h ↦ h0 (congrFun h 0)

/-- Complementary-slackness failure: despite `v₁₃ᵀ M'ᵢ v₁₃ = 0`, we have `M'ᵢ *ᵥ v₁₃ ≠ 0` for
every `i : Fin 4`. -/
theorem printedThirdMatrix_mulVec_thirdConstantFlagVec_ne_zero (i : Fin 4) :
    (printedThirdMatrix i).mulVec thirdConstantFlagVec ≠ 0 := by
  have h0 : (printedThirdMatrix i).mulVec thirdConstantFlagVec 0 ≠ 0 := by
    rw [mulVec_real_of_int (printedThirdMatrix_apply_intCast i) thirdConstantFlagVec_apply 0,
      printedThirdScaledMatrix_mulVec_thirdConstantFlagVecInt_zero i]
    have hZ : ![-66, -252, 648, -12] i ≠ (0 : ℤ) := by
      revert i
      decide
    refine mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hZ)
  exact fun h ↦ h0 (congrFun h 0)

end ComplementarySlacknessFailure

section NegativeWitnesses

/-- Integer counterexample vectors `z₀, z₁, z₂, z₃ ∈ ℤ⁸` proving that none of `M'₁, …, M'₄` is
positive semidefinite. -/
def errataWitnessVecInt : Fin 4 → Fin 8 → ℤ
  | 0 => ![2560377, 1280188, 1280188, 1280188, 640094, 640094, 640094, 320047]
  | 1 => ![1176690, 588345, 588345, 588344, 294172, 294173, 294173, 147086]
  | 2 => ![434817, 217409, 217409, 217409, 108705, 108705, 108704, 54352]
  | 3 => ![1773045, 886523, 886523, 886523, 443261, 443261, 443261, 221631]

/-- Explicit vector value for `errataWitnessVecInt 0`. -/
theorem errataWitnessVecInt_zero :
    errataWitnessVecInt 0 =
      ![2560377, 1280188, 1280188, 1280188, 640094, 640094, 640094, 320047] := by rfl

/-- Explicit vector value for `errataWitnessVecInt 1`. -/
theorem errataWitnessVecInt_one :
    errataWitnessVecInt 1 =
      ![1176690, 588345, 588345, 588344, 294172, 294173, 294173, 147086] := by rfl

/-- Explicit vector value for `errataWitnessVecInt 2`. -/
theorem errataWitnessVecInt_two :
    errataWitnessVecInt 2 =
      ![434817, 217409, 217409, 217409, 108705, 108705, 108704, 54352] := by rfl

/-- Explicit vector value for `errataWitnessVecInt 3`. -/
theorem errataWitnessVecInt_three :
    errataWitnessVecInt 3 =
      ![1773045, 886523, 886523, 886523, 443261, 443261, 443261, 221631] := by rfl

/-- Real lifts of the integer counterexample vectors `z₀, …, z₃`. -/
def errataWitnessVec (i : Fin 4) : Fin 8 → ℝ := fun a ↦ (errataWitnessVecInt i a : ℝ)

/-- Definitional unfolding of `errataWitnessVec`. -/
theorem errataWitnessVec_def (i : Fin 4) :
    errataWitnessVec i = fun a ↦ (errataWitnessVecInt i a : ℝ) := by rfl

/-- Entrywise formula for `errataWitnessVec`. -/
@[simp]
theorem errataWitnessVec_apply (i : Fin 4) (a : Fin 8) :
    errataWitnessVec i a = (errataWitnessVecInt i a : ℝ) := by rfl

/-- Exact integer quadratic forms `zᵢ ⬝ᵥ S'ᵢ *ᵥ zᵢ = -60, -696, -3456, -120`
for `i = 0, 1, 2, 3`. -/
theorem errataWitnessVecInt_quadForm_printedThirdScaledMatrix (i : Fin 4) :
    errataWitnessVecInt i ⬝ᵥ (printedThirdScaledMatrix i).mulVec (errataWitnessVecInt i) =
      ![-60, -696, -3456, -120] i := by
  revert i
  decide

/-- Strictly negative integer quadratic forms `zᵢ ⬝ᵥ S'ᵢ *ᵥ zᵢ < 0` for all `i : Fin 4`. -/
theorem errataWitnessVecInt_quadForm_printedThirdScaledMatrix_neg (i : Fin 4) :
    errataWitnessVecInt i ⬝ᵥ
      (printedThirdScaledMatrix i).mulVec (errataWitnessVecInt i) < 0 := by
  rw [errataWitnessVecInt_quadForm_printedThirdScaledMatrix i]
  revert i
  decide

/-- Exact real quadratic form values `zᵢᵀ M'ᵢ zᵢ` for `i : Fin 4`. -/
theorem errataWitnessVec_quadForm_printedThirdMatrix_eq (i : Fin 4) :
    star (errataWitnessVec i) ⬝ᵥ (printedThirdMatrix i).mulVec (errataWitnessVec i) =
      ((![-60, -696, -3456, -120] i : ℤ) : ℝ) / 53084160 := by
  have hstar : star (errataWitnessVec i) = errataWitnessVec i := by ext a; simp
  rw [hstar, quadForm_real_of_int (printedThirdMatrix_apply_intCast i)
    (errataWitnessVec_apply i) (errataWitnessVec_apply i),
    errataWitnessVecInt_quadForm_printedThirdScaledMatrix i]
  ring

/-- Strictly negative real quadratic forms `zᵢᵀ M'ᵢ zᵢ < 0` for all `i : Fin 4`. -/
theorem errataWitnessVec_quadForm_printedThirdMatrix_neg (i : Fin 4) :
    star (errataWitnessVec i) ⬝ᵥ (printedThirdMatrix i).mulVec (errataWitnessVec i) < 0 := by
  have hstar : star (errataWitnessVec i) = errataWitnessVec i := by ext a; simp
  rw [hstar, quadForm_real_of_int (printedThirdMatrix_apply_intCast i)
    (errataWitnessVec_apply i) (errataWitnessVec_apply i)]
  exact mul_neg_of_pos_of_neg (by norm_num)
    (Int.cast_lt_zero.mpr (errataWitnessVecInt_quadForm_printedThirdScaledMatrix_neg i))

/-- Refutation of positive semidefiniteness for all four printed `(1/3, 2/3)` matrices
`M'₁, …, M'₄` (`common1.tex:1286-1324`). -/
theorem printedThirdMatrix_not_posSemidef (i : Fin 4) :
    ¬ (printedThirdMatrix i).PosSemidef := by
  intro hpsd
  have hnonneg :
      0 ≤ star (errataWitnessVec i) ⬝ᵥ (printedThirdMatrix i).mulVec (errataWitnessVec i) :=
    hpsd.dotProduct_mulVec_nonneg (errataWitnessVec i)
  have hneg :
      star (errataWitnessVec i) ⬝ᵥ (printedThirdMatrix i).mulVec (errataWitnessVec i) < 0 :=
    errataWitnessVec_quadForm_printedThirdMatrix_neg i
  linarith

end NegativeWitnesses

end Papers.arxiv_2208_02045
