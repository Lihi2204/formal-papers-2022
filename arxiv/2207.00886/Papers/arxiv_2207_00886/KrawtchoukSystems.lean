module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassil Yorgov, "Derivatives of Complete
   Weight Enumerators and New Balance Principle of Binary Self-Dual Codes", arXiv:2207.00886
   (v1), https://arxiv.org/abs/2207.00886. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.BinaryMacWilliams
public import TauCeti.InformationTheory.Coding.CharacterSum
public import TauCeti.InformationTheory.Coding.Matrix

import PaperLib.InformationTheory.Coding.DivisibleCode
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Krawtchouk Linear Systems, Suffix Weight Counts, and Shadow Doubly-Evenness Certificates

This module formalizes the binary Krawtchouk matrix equations, length-8 self-dual weight enumerator
candidates and concrete code realizations, general Poisson-summation Krawtchouk identities for
suffix weight counts and 5-design split weight distributions, and automatic doubly-evenness
theorems for `[24, 12, 8]`, `[48, 24, 12]`, and `[72, 36, 16]` binary self-dual codes from
V. Yorgov, *Derivatives of Complete Weight Enumerators and New Balance Principle of Binary
Self-Dual Codes* (`arXiv:2207.00886v1`).

## Main declarations

* `Papers.arxiv_2207_00886.krawtchoukMatrix`,
  `Papers.arxiv_2207_00886.krawtchoukMatrix_apply`,
  `Papers.arxiv_2207_00886.weightDistribution_vecMul_krawtchoukMatrix_transpose`:
  the `(n + 1) × (n + 1)` binary Krawtchouk matrix `K_n`, its binomial-sum entry formula, and the
  eigenvector equation `X K_n^T = 2^(n / 2) X` for the weight distribution of a binary self-dual
  code.
* `Papers.arxiv_2207_00886.length8Candidate`,
  `Papers.arxiv_2207_00886.length8WeightEnumeratorA`,
  `Papers.arxiv_2207_00886.length8WeightEnumeratorB`,
  `Papers.arxiv_2207_00886.length8Candidate_vecMul_krawtchoukMatrix_transpose`,
  `Papers.arxiv_2207_00886.length8_krawtchouk_eigenvector_iff`,
  `Papers.arxiv_2207_00886.length8_even_krawtchouk_eigenvector_iff`:
  classification of the eight nonnegative integer solutions of `X K_8^T = 2^4 X`.
* `Papers.arxiv_2207_00886.codeLength8A`, `Papers.arxiv_2207_00886.isSelfDual_codeLength8A`,
  `Papers.arxiv_2207_00886.weightDistribution_codeLength8A`,
  `Papers.arxiv_2207_00886.codeLength8B`, `Papers.arxiv_2207_00886.isSelfDual_codeLength8B`,
  `Papers.arxiv_2207_00886.weightDistribution_codeLength8B`:
  concrete binary self-dual codes of length `8` realizing `W_a` and `W_b`.
* `Papers.arxiv_2207_00886.suffixWeightCount`,
  `Papers.arxiv_2207_00886.suffixWeightCount_krawtchouk_identity`,
  `Papers.arxiv_2207_00886.fiveDesign_krawtchouk_identity`:
  general Poisson-summation Krawtchouk identities for suffix weight counts and 5-design split
  weight distributions of binary self-dual codes.
* `Papers.arxiv_2207_00886.isDoublyEven_of_length24_isSelfDual_minWeight8`,
  `Papers.arxiv_2207_00886.isDoublyEven_of_length48_isSelfDual_minWeight12`,
  `Papers.arxiv_2207_00886.isDoublyEven_of_length72_isSelfDual_minWeight16`:
  shadow MacWilliams proofs that every `[24, 12, 8]`, `[48, 24, 12]`, or `[72, 36, 16]` binary
  self-dual code is automatically doubly even.

## Source correspondence

* Section 4.1 (`main.tex`, lines 360–381):
  `krawtchoukMatrix`, `krawtchoukMatrix_apply`,
  `weightDistribution_vecMul_krawtchoukMatrix_transpose`, `length8Candidate`,
  `length8WeightEnumeratorA`, `length8WeightEnumeratorB`,
  `length8Candidate_vecMul_krawtchoukMatrix_transpose`, `length8_krawtchouk_eigenvector_iff`,
  `length8_even_krawtchouk_eigenvector_iff`, `codeLength8A`, `codeLength8B`.
* Sections 4.2–4.4 (`main.tex`, lines 399–542):
  `suffixWeightCount`, `suffixWeightCount_krawtchouk_identity`, `fiveDesign_krawtchouk_identity`,
  `isDoublyEven_of_length24_isSelfDual_minWeight8`,
  `isDoublyEven_of_length48_isSelfDual_minWeight12`,
  `isDoublyEven_of_length72_isSelfDual_minWeight16`.
-/

@[expose] public section

namespace Papers.arxiv_2207_00886

open Finset Matrix TauCeti

/-! ### 1. Krawtchouk matrix `K_n` and length-8 self-dual weight enumerator candidates -/

private def binKrawtchouk (n w j : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (w + 1),
    (-1 : ℤ) ^ m * (j.choose m : ℤ) * ((n - j).choose (w - m) : ℤ)

private theorem krawtchouk_two_eq_binKrawtchouk (n w j : ℕ) :
    TauCeti.krawtchouk 2 n w j = binKrawtchouk n w j := by
  simp [TauCeti.krawtchouk_def, binKrawtchouk]

/-- The `(n + 1) × (n + 1)` binary Krawtchouk matrix `K_n`, whose `(i, j)` entry is `K_i^n(j)`. -/
def krawtchoukMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j ↦ TauCeti.krawtchouk 2 n i.1 j.1

/-- Definitional unfolding of `krawtchoukMatrix`. -/
theorem krawtchoukMatrix_def (n : ℕ) :
    krawtchoukMatrix n = Matrix.of fun i j ↦ TauCeti.krawtchouk 2 n i.1 j.1 := rfl

/-- Explicit binomial-sum formula for the `(i, j)` entry of the binary Krawtchouk matrix `K_n`. -/
theorem krawtchoukMatrix_apply (n : ℕ) (i j : Fin (n + 1)) :
    krawtchoukMatrix n i j =
      ∑ m ∈ Finset.range (i.1 + 1),
        (-1 : ℤ) ^ m * (j.1.choose m : ℤ) * ((n - j.1).choose (i.1 - m) : ℤ) := by
  simp [krawtchoukMatrix, TauCeti.krawtchouk_def]

/-- The weight distribution row vector `X = (A_0, ..., A_n)` of a binary self-dual code of length
`n` satisfies the Krawtchouk eigenvector equation `X K_n^T = 2^(n / 2) X`. -/
theorem weightDistribution_vecMul_krawtchoukMatrix_transpose {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual) :
    (fun i : Fin (n + 1) ↦ ((C : Set (Fin n → ZMod 2)).weightDistribution i.1 : ℤ)) ᵥ*
        (krawtchoukMatrix n).transpose =
      (2 ^ (n / 2) : ℤ) •
        (fun i : Fin (n + 1) ↦ ((C : Set (Fin n → ZMod 2)).weightDistribution i.1 : ℤ)) := by
  have hdim : Module.finrank (ZMod 2) C = n / 2 := by
    have h := hC.two_mul_finrank_eq_card
    simp only [Fintype.card_fin] at h
    omega
  ext w
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, krawtchoukMatrix,
    Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    ((C : Set (Fin n → ZMod 2)).weightDistribution j : ℤ) * TauCeti.krawtchouk 2 n w.1 j)]
  have hmw := TauCeti.binary_macWilliams_identity C w.1
  simpa only [Fintype.card_fin, hC.euclideanDual_eq, hdim] using hmw.symm

/-- The eight nonnegative integer candidate weight enumerators of length `8` satisfying
`X K_8^T = 2^4 X`, parameterized by `a = A_2 = A_6 ∈ {0, 1, ..., 7}` with `A_4 = 14 - 2a`. -/
def length8Candidate (a : Fin 8) : Fin 9 → ℕ :=
  ![1, 0, a.1, 0, 14 - 2 * a.1, 0, a.1, 0, 1]

/-- The first genuine binary self-dual weight enumerator of length `8`:
`W_a = (1, 0, 0, 0, 14, 0, 0, 0, 1)`. -/
abbrev length8WeightEnumeratorA : Fin 9 → ℕ := length8Candidate 0

/-- The second genuine binary self-dual weight enumerator of length `8`:
`W_b = (1, 0, 4, 0, 6, 0, 4, 0, 1)`. -/
abbrev length8WeightEnumeratorB : Fin 9 → ℕ := length8Candidate 4

/-- Every candidate `length8Candidate a` (`a : Fin 8`) satisfies the Krawtchouk eigenvector
equation `X K_8^T = 2^4 X`. -/
theorem length8Candidate_vecMul_krawtchoukMatrix_transpose (a : Fin 8) :
    (fun i : Fin 9 ↦ (length8Candidate a i : ℤ)) ᵥ* (krawtchoukMatrix 8).transpose =
      (2 ^ 4 : ℤ) • (fun i : Fin 9 ↦ (length8Candidate a i : ℤ)) := by
  ext w
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, krawtchoukMatrix, Matrix.of_apply,
    krawtchouk_two_eq_binKrawtchouk, Pi.smul_apply, smul_eq_mul]
  revert a w
  decide +kernel

private theorem length8_vecMul_eq_iff_coords (X : Fin 9 → ℕ)
    (h : (fun i : Fin 9 ↦ (X i : ℤ)) ᵥ* (krawtchoukMatrix 8).transpose =
      (2 ^ 4 : ℤ) • (fun i : Fin 9 ↦ (X i : ℤ))) :
    ((X 0 : ℤ) + X 1 + X 2 + X 3 + X 4 + X 5 + X 6 + X 7 + X 8 = 16 * (X 0 : ℤ)) ∧
    (8 * (X 0 : ℤ) + 6 * X 1 + 4 * X 2 + 2 * X 3 - 2 * X 5 - 4 * X 6 - 6 * X 7 - 8 * X 8 =
      16 * (X 1 : ℤ)) ∧
    ((X 0 : ℤ) - X 1 + X 2 - X 3 + X 4 - X 5 + X 6 - X 7 + X 8 = 16 * (X 8 : ℤ)) := by
  have hk0 (j : Fin 9) : binKrawtchouk 8 0 j.1 = 1 := by revert j; decide +kernel
  have hk1 (j : Fin 9) : binKrawtchouk 8 1 j.1 = 8 - 2 * (j.1 : ℤ) := by
    revert j; decide +kernel
  have hk8 (j : Fin 9) : binKrawtchouk 8 8 j.1 = (-1 : ℤ) ^ j.1 := by revert j; decide +kernel
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h8 := congrFun h 8
  simp only [Matrix.vecMul, dotProduct, Matrix.transpose_apply, krawtchoukMatrix, Matrix.of_apply,
    krawtchouk_two_eq_binKrawtchouk, Pi.smul_apply, smul_eq_mul,
    Fin.val_zero, hk0, Fin.val_one, hk1, show (8 : Fin 9).1 = 8 from rfl, hk8,
    Fin.sum_univ_castSucc, Fin.sum_univ_zero, Fin.val_castSucc, Fin.val_last] at h0 h1 h8
  change 0 + (X 0 : ℤ) * 1 + (X 1 : ℤ) * 1 + (X 2 : ℤ) * 1 + (X 3 : ℤ) * 1 +
    (X 4 : ℤ) * 1 + (X 5 : ℤ) * 1 + (X 6 : ℤ) * 1 + (X 7 : ℤ) * 1 +
    (X 8 : ℤ) * 1 = (2 ^ 4 : ℤ) * (X 0 : ℤ) at h0
  change 0 + (X 0 : ℤ) * (8 - 2 * (0 : ℕ)) + (X 1 : ℤ) * (8 - 2 * (1 : ℕ)) +
    (X 2 : ℤ) * (8 - 2 * (2 : ℕ)) + (X 3 : ℤ) * (8 - 2 * (3 : ℕ)) +
    (X 4 : ℤ) * (8 - 2 * (4 : ℕ)) + (X 5 : ℤ) * (8 - 2 * (5 : ℕ)) +
    (X 6 : ℤ) * (8 - 2 * (6 : ℕ)) + (X 7 : ℤ) * (8 - 2 * (7 : ℕ)) +
    (X 8 : ℤ) * (8 - 2 * (8 : ℕ)) = (2 ^ 4 : ℤ) * (X 1 : ℤ) at h1
  change 0 + (X 0 : ℤ) * (-1 : ℤ) ^ 0 + (X 1 : ℤ) * (-1 : ℤ) ^ 1 +
    (X 2 : ℤ) * (-1 : ℤ) ^ 2 + (X 3 : ℤ) * (-1 : ℤ) ^ 3 +
    (X 4 : ℤ) * (-1 : ℤ) ^ 4 + (X 5 : ℤ) * (-1 : ℤ) ^ 5 +
    (X 6 : ℤ) * (-1 : ℤ) ^ 6 + (X 7 : ℤ) * (-1 : ℤ) ^ 7 +
    (X 8 : ℤ) * (-1 : ℤ) ^ 8 = (2 ^ 4 : ℤ) * (X 8 : ℤ) at h8
  push_cast at h1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Complete classification of nonnegative integer solutions `X : Fin 9 → ℕ` of
`X K_8^T = 2^4 X` with `X 0 = 1` and `X 8 = 1`: there are exactly the eight candidates
`length8Candidate a` (`a : Fin 8`). -/
theorem length8_krawtchouk_eigenvector_iff {X : Fin 9 → ℕ} (h0 : X 0 = 1) (h8 : X 8 = 1) :
    (fun i : Fin 9 ↦ (X i : ℤ)) ᵥ* (krawtchoukMatrix 8).transpose =
        (2 ^ 4 : ℤ) • (fun i : Fin 9 ↦ (X i : ℤ)) ↔
      ∃ a : Fin 8, X = length8Candidate a := by
  constructor
  · intro h
    obtain ⟨heq0, heq1, heq8⟩ := length8_vecMul_eq_iff_coords X h
    refine ⟨⟨X 2, by omega⟩, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [length8Candidate] <;> omega
  · rintro ⟨a, rfl⟩
    exact length8Candidate_vecMul_krawtchoukMatrix_transpose a

/-- Complete classification of even-weight nonnegative integer solutions `X : Fin 9 → ℕ` of
`X K_8^T = 2^4 X` with `X 0 = 1`: there are exactly the eight candidates `length8Candidate a`
(`a : Fin 8`). -/
theorem length8_even_krawtchouk_eigenvector_iff {X : Fin 9 → ℕ} (h0 : X 0 = 1)
    (heven : ∀ i : Fin 9, Odd i.1 → X i = 0) :
    (fun i : Fin 9 ↦ (X i : ℤ)) ᵥ* (krawtchoukMatrix 8).transpose =
        (2 ^ 4 : ℤ) • (fun i : Fin 9 ↦ (X i : ℤ)) ↔
      ∃ a : Fin 8, X = length8Candidate a := by
  constructor
  · intro h
    have h1 : X 1 = 0 := heven 1 (by decide)
    have h3 : X 3 = 0 := heven 3 (by decide)
    have h5 : X 5 = 0 := heven 5 (by decide)
    have h7 : X 7 = 0 := heven 7 (by decide)
    obtain ⟨heq0, heq1, heq8⟩ := length8_vecMul_eq_iff_coords X h
    refine ⟨⟨X 2, by omega⟩, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [length8Candidate] <;> omega
  · rintro ⟨a, rfl⟩
    exact length8Candidate_vecMul_krawtchoukMatrix_transpose a

/-- Systematic `4 × 8` generator matrix `[I_4 | J_4 - I_4]` for the `[8, 4, 4]` extended Hamming
self-dual code realizing `W_a = (1, 0, 0, 0, 14, 0, 0, 0, 1)`. -/
def codeLength8AGenerator : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 0, 0, 1, 1, 1;
     0, 1, 0, 0, 1, 0, 1, 1;
     0, 0, 1, 0, 1, 1, 0, 1;
     0, 0, 0, 1, 1, 1, 1, 0]

/-- The binary linear code of length `8` generated by `codeLength8AGenerator`. -/
noncomputable def codeLength8A : TauCeti.LinearCode (ZMod 2) (Fin 8) :=
  codeLength8AGenerator.generatedBy

/-- `4 × 8` generator matrix for the 4-fold direct sum `i_2^4` realizing
`W_b = (1, 0, 4, 0, 6, 0, 4, 0, 1)`. -/
def codeLength8BGenerator : Matrix (Fin 4) (Fin 8) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 1]

/-- The binary linear code of length `8` generated by `codeLength8BGenerator`. -/
noncomputable def codeLength8B : TauCeti.LinearCode (ZMod 2) (Fin 8) :=
  codeLength8BGenerator.generatedBy

private theorem isSelfDual_of_mul_transpose_and_injective {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (hgram : G * G.transpose = 0)
    (hinj : Function.Injective (fun a : Fin k → ZMod 2 ↦ a ᵥ* G))
    (hn : n ≤ 2 * k) : G.generatedBy.IsSelfDual := by
  apply Matrix.generatedBy_isSelfDual_of_mul_transpose_eq_zero_and_card_le G hgram
  rw [← Matrix.finrank_generatedBy]
  have heq := (LinearCode.IsGeneratorMatrix.encodingEquiv
    ((LinearCode.isGeneratorMatrix_def _ _).mpr rfl)
    (Matrix.vecMul_injective_iff.mp hinj)).finrank_eq
  simp only [Module.finrank_pi, Fintype.card_fin] at heq ⊢
  omega

private theorem weightDistribution_generatedBy_eq_card_filter {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (ZMod 2))
    (hinj : Function.Injective (fun a : Fin k → ZMod 2 ↦ a ᵥ* G)) (w : ℕ) :
    (G.generatedBy : Set (Fin n → ZMod 2)).weightDistribution w =
      (Finset.univ.filter fun a : Fin k → ZMod 2 ↦ hammingNorm (a ᵥ* G) = w).card := by
  rw [Set.weightDistribution_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  let e := LinearCode.IsGeneratorMatrix.encodingEquiv
    ((LinearCode.isGeneratorMatrix_def _ _).mpr rfl)
    (Matrix.vecMul_injective_iff.mp hinj)
  refine (e.toEquiv.subtypeEquiv
    (q := fun x : G.generatedBy ↦ hammingNorm (x : Fin n → ZMod 2) = w) ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Fin n → ZMod 2 ↦ x ∈ G.generatedBy)
      (fun x ↦ hammingNorm x = w))
  intro a
  simp [e, LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply]

private theorem vecMul_codeLength8AGenerator_injective :
    Function.Injective (fun a : Fin 4 → ZMod 2 ↦ a ᵥ* codeLength8AGenerator) := by
  decide +kernel

private theorem vecMul_codeLength8BGenerator_injective :
    Function.Injective (fun a : Fin 4 → ZMod 2 ↦ a ᵥ* codeLength8BGenerator) := by
  decide +kernel

/-- The length-`8` extended Hamming code `codeLength8A` is Euclidean self-dual. -/
theorem isSelfDual_codeLength8A : codeLength8A.IsSelfDual :=
  isSelfDual_of_mul_transpose_and_injective codeLength8AGenerator (by decide +kernel)
    vecMul_codeLength8AGenerator_injective (by decide)

/-- The weight distribution of `codeLength8A` is `W_a = (1, 0, 0, 0, 14, 0, 0, 0, 1)`. -/
theorem weightDistribution_codeLength8A :
    (fun i : Fin 9 ↦ (codeLength8A : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
      length8WeightEnumeratorA := by
  funext i
  rw [codeLength8A,
    weightDistribution_generatedBy_eq_card_filter _ vecMul_codeLength8AGenerator_injective]
  revert i
  decide +kernel

/-- The length-`8` code `codeLength8B` (`i_2^4`) is Euclidean self-dual. -/
theorem isSelfDual_codeLength8B : codeLength8B.IsSelfDual :=
  isSelfDual_of_mul_transpose_and_injective codeLength8BGenerator (by decide +kernel)
    vecMul_codeLength8BGenerator_injective (by decide)

/-- The weight distribution of `codeLength8B` is `W_b = (1, 0, 4, 0, 6, 0, 4, 0, 1)`. -/
theorem weightDistribution_codeLength8B :
    (fun i : Fin 9 ↦ (codeLength8B : Set (Fin 8 → ZMod 2)).weightDistribution i.1) =
      length8WeightEnumeratorB := by
  funext i
  rw [codeLength8B,
    weightDistribution_generatedBy_eq_card_filter _ vecMul_codeLength8BGenerator_injective]
  revert i
  decide +kernel

/-! ### 2. General Krawtchouk identities for suffix weight counts and 5-designs -/

/-- For a binary code `C` of length `n`, `t ≤ n`, a suffix word `v : Fin (n - t) → ZMod 2` on the
last `n - t` coordinates, and a weight `b : ℕ`, `suffixWeightCount C ht v b` is the number of
prefix words `u : Fin t → ZMod 2` of Hamming weight `b` whose concatenation `Fin.append u v` lies
in `C`. -/
noncomputable def suffixWeightCount {n t : ℕ} (C : Set (Fin n → ZMod 2))
    (ht : t ≤ n) (v : Fin (n - t) → ZMod 2) (b : ℕ) : ℕ :=
  Nat.card {u : Fin t → ZMod 2 //
    Fin.append u v ∘ Fin.cast (Nat.add_sub_of_le ht).symm ∈ C ∧ hammingNorm u = b}

/-- Definitional unfolding of `suffixWeightCount`. -/
theorem suffixWeightCount_def {n t : ℕ} (C : Set (Fin n → ZMod 2))
    (ht : t ≤ n) (v : Fin (n - t) → ZMod 2) (b : ℕ) :
    suffixWeightCount C ht v b = Nat.card {u : Fin t → ZMod 2 //
      Fin.append u v ∘ Fin.cast (Nat.add_sub_of_le ht).symm ∈ C ∧ hammingNorm u = b} := rfl

private def splitEquiv {n t : ℕ} (ht : t ≤ n) :
    (Fin t → ZMod 2) × (Fin (n - t) → ZMod 2) ≃ (Fin n → ZMod 2) :=
  (Fin.appendEquiv t (n - t)).trans
    (Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (Fin.castOrderIso (Nat.add_sub_of_le ht)).toEquiv)

private theorem splitEquiv_apply {n t : ℕ} (ht : t ≤ n)
    (p : (Fin t → ZMod 2) × (Fin (n - t) → ZMod 2)) :
    splitEquiv ht p = Fin.append p.1 p.2 ∘ Fin.cast (Nat.add_sub_of_le ht).symm := rfl

private theorem splitEquiv_symm_fst {n t : ℕ} (ht : t ≤ n) (y : Fin n → ZMod 2) (i : Fin t) :
    ((splitEquiv ht).symm y).1 i = y (Fin.cast (Nat.add_sub_of_le ht) (Fin.castAdd (n - t) i)) := by
  obtain ⟨⟨u, w⟩, rfl⟩ := (splitEquiv ht).surjective y
  rw [Equiv.symm_apply_apply]
  simp [splitEquiv_apply]

private theorem splitEquiv_symm_snd {n t : ℕ} (ht : t ≤ n) (y : Fin n → ZMod 2)
    (j : Fin (n - t)) :
    ((splitEquiv ht).symm y).2 j = y (Fin.cast (Nat.add_sub_of_le ht) (Fin.natAdd t j)) := by
  obtain ⟨⟨u, w⟩, rfl⟩ := (splitEquiv ht).surjective y
  rw [Equiv.symm_apply_apply]
  simp [splitEquiv_apply]

private theorem dotProduct_splitEquiv {n t : ℕ} (ht : t ≤ n)
    (p q : (Fin t → ZMod 2) × (Fin (n - t) → ZMod 2)) :
    splitEquiv ht p ⬝ᵥ splitEquiv ht q = p.1 ⬝ᵥ q.1 + p.2 ⬝ᵥ q.2 := by
  simp only [dotProduct, splitEquiv_apply, Function.comp_apply]
  rw [← (Fin.castOrderIso (Nat.add_sub_of_le ht)).toEquiv.sum_comp, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp

private theorem hammingNorm_splitEquiv {n t : ℕ} (ht : t ≤ n)
    (p : (Fin t → ZMod 2) × (Fin (n - t) → ZMod 2)) :
    hammingNorm (splitEquiv ht p) = hammingNorm p.1 + hammingNorm p.2 := by
  rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm,
    ← TauCeti.sum_val_eq_hammingNorm]
  simp only [splitEquiv_apply, Function.comp_apply]
  rw [← (Fin.castOrderIso (Nat.add_sub_of_le ht)).toEquiv.sum_comp, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> simp

private def binChar : AddChar (ZMod 2) ℤ where
  toFun x := if x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by fin_cases x <;> fin_cases y <;> decide

private theorem isPrimitive_binChar : binChar.IsPrimitive := by
  intro a ha hmul
  rw [(by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) a ha] at hmul
  have h1 := congrFun (congrArg DFunLike.coe hmul) 1
  simp [binChar] at h1

private theorem sum_binChar_dotProduct_X_pow_hammingNorm {t : ℕ} (c₁ : Fin t → ZMod 2) :
    ∑ u : Fin t → ZMod 2,
        Polynomial.C (binChar (c₁ ⬝ᵥ u)) * (Polynomial.X : Polynomial ℤ) ^ hammingNorm u =
      (1 + Polynomial.X) ^ (t - hammingNorm c₁) * (1 - Polynomial.X) ^ hammingNorm c₁ := by
  have hmon (u : Fin t → ZMod 2) :
      (Polynomial.X : Polynomial ℤ) ^ hammingNorm u =
        ∏ i : Fin t, (if u i = 0 then 1 else Polynomial.X) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, one_mul, hammingNorm]
  have hdot (u : Fin t → ZMod 2) : binChar (c₁ ⬝ᵥ u) = ∏ i : Fin t, binChar (c₁ i * u i) :=
    map_prod binChar.toMonoidHom (fun i ↦ Multiplicative.ofAdd (c₁ i * u i)) Finset.univ
  simp_rw [hmon, hdot, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦
    Polynomial.C (binChar (c₁ i * a)) * (if a = 0 then (1 : Polynomial ℤ) else Polynomial.X))]
  have hpair (x : ZMod 2) :
      ∑ a : ZMod 2, Polynomial.C (binChar (x * a)) *
          (if a = 0 then (1 : Polynomial ℤ) else Polynomial.X) =
        if x = 0 then 1 + Polynomial.X else 1 - Polynomial.X := by
    rw [(by decide : (Finset.univ : Finset (ZMod 2)) = {0, 1}), Finset.sum_pair (by decide)]
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) x with rfl | rfl <;>
      simp [show binChar 0 = 1 from rfl, show binChar 1 = -1 from rfl, sub_eq_add_neg]
  simp_rw [hpair]
  have hcard : (Finset.univ.filter fun i : Fin t ↦ c₁ i = 0).card = t - hammingNorm c₁ := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t))) (fun i ↦ c₁ i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    exact eq_tsub_of_add_eq h
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard]
  rfl

private theorem sum_binChar_dotProduct_add_eq_ite {m : ℕ} (c₂ v : Fin m → ZMod 2) :
    ∑ w : Fin m → ZMod 2, binChar (c₂ ⬝ᵥ w) * binChar (w ⬝ᵥ v) =
      if c₂ = v then (2 ^ m : ℤ) else 0 := by
  have hmul (w : Fin m → ZMod 2) :
      binChar (c₂ ⬝ᵥ w) * binChar (w ⬝ᵥ v) = binChar ((c₂ + v) ⬝ᵥ w) := by
    rw [dotProduct_comm w v, ← AddChar.map_add_eq_mul, ← add_dotProduct]
  simp_rw [hmul]
  rw [AddChar.sum_apply_dotProduct isPrimitive_binChar (c₂ + v)]
  have heq : c₂ + v = 0 ↔ c₂ = v := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply]
    exact forall_congr' fun i ↦ by
      have : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
      exact this (c₂ i) (v i)
  simp [heq, ZMod.card]

private theorem card_filter_suffixWeightCount {n t : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) [Fintype C]
    (ht : t ≤ n) (v : Fin (n - t) → ZMod 2) (b : ℕ) :
    (Finset.univ.filter fun c : C ↦
      ((splitEquiv ht).symm (c : Fin n → ZMod 2)).2 = v ∧
        hammingNorm ((splitEquiv ht).symm (c : Fin n → ZMod 2)).1 = b).card =
      suffixWeightCount (C : Set (Fin n → ZMod 2)) ht v b := by
  rw [suffixWeightCount_def, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun c ↦ ⟨((splitEquiv ht).symm (c.1 : Fin n → ZMod 2)).1, ?_⟩
      invFun := fun u ↦ ⟨⟨splitEquiv ht (u.1, v), u.2.1⟩, ?_⟩
      left_inv := fun c ↦ ?_
      right_inv := fun u ↦ ?_ }
  · refine ⟨?_, c.2.2⟩
    let y : Fin n → ZMod 2 := (c.1 : Fin n → ZMod 2)
    have hy : ((splitEquiv ht).symm y).2 = v := c.2.1
    have hc : splitEquiv ht (((splitEquiv ht).symm y).1, v) = y := by
      rw [← hy, Prod.mk.eta, Equiv.apply_symm_apply]
    change splitEquiv ht (((splitEquiv ht).symm y).1, v) ∈ C
    rw [hc]
    exact c.1.2
  · simp [Equiv.symm_apply_apply, u.2.2]
  · apply Subtype.ext
    apply Subtype.ext
    let y : Fin n → ZMod 2 := (c.1 : Fin n → ZMod 2)
    have hy : ((splitEquiv ht).symm y).2 = v := c.2.1
    change splitEquiv ht (((splitEquiv ht).symm y).1, v) = y
    rw [← hy, Prod.mk.eta, Equiv.apply_symm_apply]
  · apply Subtype.ext
    simp [Equiv.symm_apply_apply]

/-- **General Poisson-summation Krawtchouk identity for suffix weight counts**:
for a binary self-dual code `C` of length `n` with minimum weight `d`, any `t ≤ n`, any suffix
`v : Fin (n - t) → ZMod 2`, and any `k` with `k + (n - t) < d`,
`2^(n - t) * ∑ b ≤ t, suffixWeightCount C ht v b * K_k^t(b) = if k = 0 then 2^(n / 2) else 0`. -/
theorem suffixWeightCount_krawtchouk_identity {n t d : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    (ht : t ≤ n) (v : Fin (n - t) → ZMod 2) {k : ℕ} (hk : k + (n - t) < d) :
    (2 ^ (n - t) : ℤ) * ∑ b ∈ Finset.range (t + 1),
        (suffixWeightCount (C : Set (Fin n → ZMod 2)) ht v b : ℤ) *
          TauCeti.krawtchouk 2 t k b =
      if k = 0 then (2 ^ (n / 2) : ℤ) else 0 := by
  classical
  let f : (Fin n → ZMod 2) → Polynomial ℤ := fun y ↦
    Polynomial.C (binChar (((splitEquiv ht).symm y).2 ⬝ᵥ v)) *
      Polynomial.X ^ hammingNorm ((splitEquiv ht).symm y).1
  have hpoisson := Submodule.sum_sum_addChar_dotProduct_smul (C := C) isPrimitive_binChar f
  have hinner (c : C) :
      (∑ y : Fin n → ZMod 2, binChar ((c : Fin n → ZMod 2) ⬝ᵥ y) • f y).coeff k =
        if ((splitEquiv ht).symm (c : Fin n → ZMod 2)).2 = v then
          (2 ^ (n - t) : ℤ) *
            TauCeti.krawtchouk 2 t k (hammingNorm ((splitEquiv ht).symm (c : Fin n → ZMod 2)).1)
        else 0 := by
    rw [← (splitEquiv ht).sum_comp, Fintype.sum_prod_type]
    have hterm (u : Fin t → ZMod 2) (w : Fin (n - t) → ZMod 2) :
        binChar ((c : Fin n → ZMod 2) ⬝ᵥ splitEquiv ht (u, w)) • f (splitEquiv ht (u, w)) =
          Polynomial.C (binChar (((splitEquiv ht).symm (c : Fin n → ZMod 2)).2 ⬝ᵥ w) *
            binChar (w ⬝ᵥ v)) *
          (Polynomial.C (binChar (((splitEquiv ht).symm (c : Fin n → ZMod 2)).1 ⬝ᵥ u)) *
            Polynomial.X ^ hammingNorm u) := by
      have hc : (c : Fin n → ZMod 2) = splitEquiv ht ((splitEquiv ht).symm (c : Fin n → ZMod 2)) :=
        ((splitEquiv ht).apply_symm_apply _).symm
      rw [Algebra.smul_def, Polynomial.algebraMap_eq]
      dsimp only [f]
      rw [Equiv.symm_apply_apply, hc, dotProduct_splitEquiv, Equiv.symm_apply_apply,
        AddChar.map_add_eq_mul, Polynomial.C_mul, Polynomial.C_mul]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum,
      sum_binChar_dotProduct_add_eq_ite, sum_binChar_dotProduct_X_pow_hammingNorm]
    by_cases hcv : ((splitEquiv ht).symm (c : Fin n → ZMod 2)).2 = v
    · simp only [hcv, ↓reduceIte, Polynomial.coeff_C_mul]
      have hg := TauCeti.coeff_krawtchouk_generating 2 t k
        (hammingNorm ((splitEquiv ht).symm (c : Fin n → ZMod 2)).1)
      simpa [show (2 - 1 : Polynomial ℤ) = 1 by norm_num] using congrArg ((2 ^ (n - t) : ℤ) * ·) hg
    · simp [hcv]
  have hcoeff := congrArg (fun p : Polynomial ℤ ↦ p.coeff k) hpoisson
  rw [Polynomial.finsetSum_coeff] at hcoeff
  simp_rw [hinner] at hcoeff
  have hlhs :
      (∑ c : C,
        if ((splitEquiv ht).symm (c : Fin n → ZMod 2)).2 = v then
          (2 ^ (n - t) : ℤ) *
            TauCeti.krawtchouk 2 t k (hammingNorm ((splitEquiv ht).symm (c : Fin n → ZMod 2)).1)
        else 0) =
      (2 ^ (n - t) : ℤ) * ∑ b ∈ Finset.range (t + 1),
        (suffixWeightCount (C : Set (Fin n → ZMod 2)) ht v b : ℤ) *
          TauCeti.krawtchouk 2 t k b := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun c : C ↦ hammingNorm ((splitEquiv ht).symm (c : Fin n → ZMod 2)).1)
      (t := Finset.range (t + 1)) (fun c _ ↦ by
        simp only [Finset.mem_range, Nat.lt_succ_iff, hammingNorm]
        exact (Finset.card_le_univ _).trans (by simp))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfilt :
        (Finset.univ.filter fun c : C ↦
            ((splitEquiv ht).symm (c : Fin n → ZMod 2)).2 = v).filter
          (fun c : C ↦ hammingNorm ((splitEquiv ht).symm (c : Fin n → ZMod 2)).1 = b) =
        Finset.univ.filter fun c : C ↦
          ((splitEquiv ht).symm (c : Fin n → ZMod 2)).2 = v ∧
            hammingNorm ((splitEquiv ht).symm (c : Fin n → ZMod 2)).1 = b := by
      ext c; simp
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2],
      Finset.sum_const, hfilt, card_filter_suffixWeightCount, nsmul_eq_mul]
    ring
  have hrhs :
      (Fintype.card C • ∑ y : C.euclideanDual, f (y : Fin n → ZMod 2)).coeff k =
        if k = 0 then (2 ^ (n / 2) : ℤ) else 0 := by
    rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
      Polynomial.finsetSum_coeff]
    have hsum_dual : ∑ y : C.euclideanDual, (f (y : Fin n → ZMod 2)).coeff k =
        if k = 0 then 1 else 0 := by
      rw [Finset.sum_eq_single (0 : C.euclideanDual)]
      · dsimp only [f]
        have h01 : ((splitEquiv ht).symm ((0 : C.euclideanDual) : Fin n → ZMod 2)).1 = 0 := by
          ext i; simp [splitEquiv_symm_fst]
        have h02 : ((splitEquiv ht).symm ((0 : C.euclideanDual) : Fin n → ZMod 2)).2 = 0 := by
          ext j; simp [splitEquiv_symm_snd]
        rw [h01, h02, zero_dotProduct, show binChar 0 = 1 from rfl, map_one, one_mul,
          hammingNorm_zero, pow_zero, Polynomial.coeff_one]
      · intro y _ hy0
        dsimp only [f]
        rw [Polynomial.coeff_C_mul_X_pow]
        have hne : k ≠ hammingNorm ((splitEquiv ht).symm (y : Fin n → ZMod 2)).1 := by
          intro hkeq
          let yv : Fin n → ZMod 2 := (y : Fin n → ZMod 2)
          have hyv : yv ∈ C.euclideanDual := y.2
          have hyC : yv ∈ C := by rwa [hC.euclideanDual_eq] at hyv
          have hy_ne : yv ≠ 0 := Subtype.coe_ne_coe.mpr hy0
          have hmin := hd yv hyC hy_ne
          dsimp only [yv] at hmin
          have hnorm : hammingNorm (y : Fin n → ZMod 2) =
              hammingNorm ((splitEquiv ht).symm (y : Fin n → ZMod 2)).1 +
                hammingNorm ((splitEquiv ht).symm (y : Fin n → ZMod 2)).2 := by
            conv_lhs => rw [← (splitEquiv ht).apply_symm_apply (y : Fin n → ZMod 2)]
            exact hammingNorm_splitEquiv ht _
          have hle2 : hammingNorm ((splitEquiv ht).symm (y : Fin n → ZMod 2)).2 ≤ n - t :=
            (Finset.card_le_univ _).trans (by simp)
          omega
        simp [hne]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hcardC : (Fintype.card C : ℤ) = (2 ^ (n / 2) : ℤ) := by
      have hdim : Module.finrank (ZMod 2) C = n / 2 := by
        have h := hC.two_mul_finrank_eq_card; simp only [Fintype.card_fin] at h; omega
      rw [← Nat.card_eq_fintype_card, TauCeti.natCard_binaryLinearCode, hdim, Nat.cast_pow,
        Nat.cast_ofNat]
    rw [hsum_dual, hcardC, mul_ite, mul_one, mul_zero]
  exact hlhs.symm.trans (hcoeff.trans hrhs)

private theorem sum_alt_krawtchouk_five (a : Fin 6) :
    (∑ u ∈ Finset.range 6, (-1 : ℤ) ^ u * TauCeti.krawtchouk 2 5 u a.1) =
      if a.1 = 5 then 32 else 0 := by
  simp only [krawtchouk_two_eq_binKrawtchouk]
  revert a
  decide +kernel

/-- **General 5-design Krawtchouk identity**:
for a binary self-dual code `C` of length `n` with minimum weight `d`, any `5`-element subset
`T : Finset (Fin n)`, and any `k` with `k + 5 < d`,
`32 * ∑ b ≤ n - 5, splitWeightDistribution C T 5 b * K_k^(n - 5)(b) =
  if k = 0 then 2^(n / 2) else 0`. -/
theorem fiveDesign_krawtchouk_identity {n d : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c)
    (T : Finset (Fin n)) (hT : T.card = 5) {k : ℕ} (hk : k + 5 < d) :
    32 * ∑ b ∈ Finset.range (n - 5 + 1),
        ((C : Set (Fin n → ZMod 2)).splitWeightDistribution T 5 b : ℤ) *
          TauCeti.krawtchouk 2 (n - 5) k b =
      if k = 0 then (2 ^ (n / 2) : ℤ) else 0 := by
  have hdim : Module.finrank (ZMod 2) C = n / 2 := by
    have h := hC.two_mul_finrank_eq_card; simp only [Fintype.card_fin] at h; omega
  have hTc : Tᶜ.card = n - 5 := by
    rw [Finset.card_compl, Fintype.card_fin, hT]
  have hdual_split {u : ℕ} (hu : u ∈ Finset.range 6) :
      ((C : Set (Fin n → ZMod 2)).splitWeightDistribution T u k : ℤ) =
        if u = 0 ∧ k = 0 then 1 else 0 := by
    rw [Finset.mem_range] at hu
    by_cases huk : u = 0 ∧ k = 0
    · rcases huk with ⟨rfl, rfl⟩
      simp [Set.splitWeightDistribution_zero_zero C.zero_mem T]
    · simp only [huk, ↓reduceIte, Nat.cast_eq_zero]
      have hpos : 0 < u + k := by omega
      have hlt : u + k < d := by omega
      have hw0 : (C : Set (Fin n → ZMod 2)).weightDistribution (u + k) = 0 := by
        by_contra hne
        obtain ⟨c, hc, hwt⟩ :=
          (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
        have hc0 : c ≠ 0 := by rintro rfl; simp at hwt; omega
        have := hd c hc hc0
        omega
      have hsum := Set.sum_splitWeightDistribution_eq_weightDistribution
        (C : Set (Fin n → ZMod 2)) T (u + k)
      rw [hw0] at hsum
      have hmem : (u, k) ∈ Finset.antidiagonal (u + k) := Finset.mem_antidiagonal.mpr rfl
      have hle := Finset.single_le_sum
        (f := fun p : ℕ × ℕ ↦ (C : Set (Fin n → ZMod 2)).splitWeightDistribution T p.1 p.2)
        (fun _ _ ↦ Nat.zero_le _) hmem
      dsimp only at hle
      omega
  have hsum_u :
      ∑ u ∈ Finset.range 6,
        (-1 : ℤ) ^ u *
          ((2 ^ Module.finrank (ZMod 2) C : ℤ) *
            ((Submodule.euclideanDual C : Set (Fin n → ZMod 2)).splitWeightDistribution
              T u k : ℤ)) =
      if k = 0 then (2 ^ (n / 2) : ℤ) else 0 := by
    rw [hC.euclideanDual_eq, hdim]
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [hdual_split hu]]
    rw [Finset.sum_eq_single 0]
    · by_cases hk0 : k = 0 <;> simp [hk0]
    · intro u _ hu0; simp [hu0]
    · simp
  have hrhs_u :
      ∑ u ∈ Finset.range 6,
        (-1 : ℤ) ^ u *
          ((2 ^ Module.finrank (ZMod 2) C : ℤ) *
            ((Submodule.euclideanDual C : Set (Fin n → ZMod 2)).splitWeightDistribution
              T u k : ℤ)) =
      32 * ∑ b ∈ Finset.range (n - 5 + 1),
        ((C : Set (Fin n → ZMod 2)).splitWeightDistribution T 5 b : ℤ) *
          TauCeti.krawtchouk 2 (n - 5) k b := by
    simp_rw [TauCeti.splitMacWilliams_identity C T _ k, hT, hTc, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (a : ℕ) (ha : a ∈ Finset.range 6) :
        ∑ u ∈ Finset.range 6, ∑ b ∈ Finset.range (n - 5 + 1),
            (-1 : ℤ) ^ u *
              (((C : Set (Fin n → ZMod 2)).splitWeightDistribution T a b : ℤ) *
                TauCeti.krawtchouk 2 5 u a * TauCeti.krawtchouk 2 (n - 5) k b) =
          (if a = 5 then (32 : ℤ) else 0) *
            ∑ b ∈ Finset.range (n - 5 + 1),
              ((C : Set (Fin n → ZMod 2)).splitWeightDistribution T a b : ℤ) *
                TauCeti.krawtchouk 2 (n - 5) k b := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← sum_alt_krawtchouk_five ⟨a, Finset.mem_range.mp ha⟩, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 5]
    · rw [← Finset.mul_sum]; simp
    · intro a _ ha5; simp [ha5]
    · simp
  exact hrhs_u.symm.trans hsum_u

/-! ### 3. Shadow MacWilliams certificates and automatic doubly-evenness -/

private theorem weightDistribution_doublyEvenSubcode {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual) (j : ℕ) :
    ((TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal :
        Set (Fin n → ZMod 2)).weightDistribution j : ℤ) =
      if 4 ∣ j then ((C : Set (Fin n → ZMod 2)).weightDistribution j : ℤ) else 0 := by
  by_cases hj : 4 ∣ j
  · simp only [hj, ↓reduceIte, Nat.cast_inj]
    rw [Set.weightDistribution_def, Set.weightDistribution_def]
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun x ↦ ?_
    change x ∈ TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal ∧ hammingNorm x = j ↔
      x ∈ C ∧ hammingNorm x = j
    rw [TauCeti.BinaryCode.mem_doublyEvenSubcode]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hj⟩, h.2⟩⟩
  · simp only [hj, ↓reduceIte, Nat.cast_eq_zero]
    rw [Set.weightDistribution_def, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨x, hx, hwt⟩ ↦ hj ?_⟩
    rw [← hwt]
    exact (TauCeti.BinaryCode.mem_doublyEvenSubcode hC.isSelfOrthogonal).mp hx |>.2

private theorem shadow_macWilliams_identity {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual)
    (hnot : ¬ TauCeti.BinaryCode.IsDoublyEven C) (w : ℕ) :
    (2 ^ (n / 2) : ℤ) *
        ((((TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal).euclideanDual :
            Set (Fin n → ZMod 2)).weightDistribution w : ℤ) -
          ((C : Set (Fin n → ZMod 2)).weightDistribution w : ℤ)) =
      ∑ j ∈ Finset.range (n + 1),
        (if 4 ∣ j then (1 : ℤ) else -1) *
          ((C : Set (Fin n → ZMod 2)).weightDistribution j : ℤ) *
            TauCeti.krawtchouk 2 n w j := by
  let C₀ := TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal
  have hle : C₀ ≤ C := TauCeti.BinaryCode.doublyEvenSubcode_le C hC.isSelfOrthogonal
  have hfin_sub : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C := by
    rcases TauCeti.BinaryCode.finrank_doublyEvenSubcode C hC.isSelfOrthogonal with heq | hsucc
    · exfalso
      apply hnot
      have hCeq : C₀ = C := Submodule.eq_of_le_of_finrank_eq hle heq
      rw [← hCeq]
      exact TauCeti.BinaryCode.isDoublyEven_doublyEvenSubcode C hC.isSelfOrthogonal
    · exact hsucc
  have hdim : Module.finrank (ZMod 2) C = n / 2 := by
    have h := hC.two_mul_finrank_eq_card
    simp only [Fintype.card_fin] at h
    omega
  have hpow : (2 : ℤ) * (2 ^ Module.finrank (ZMod 2) C₀ : ℤ) = (2 ^ (n / 2) : ℤ) := by
    rw [← hdim, ← hfin_sub, pow_succ']
  have hmw0 := TauCeti.binary_macWilliams_identity C₀ w
  have hmwC := TauCeti.binary_macWilliams_identity C w
  simp only [Fintype.card_fin] at hmw0 hmwC
  rw [hC.euclideanDual_eq, hdim] at hmwC
  have h2mw0 :
      (2 ^ (n / 2) : ℤ) * ((C₀.euclideanDual : Set (Fin n → ZMod 2)).weightDistribution w : ℤ) =
        ∑ j ∈ Finset.range (n + 1),
          (2 : ℤ) * ((C₀ : Set (Fin n → ZMod 2)).weightDistribution j : ℤ) *
            TauCeti.krawtchouk 2 n w j := by
    have hmul := congrArg (fun z : ℤ ↦ (2 : ℤ) * z) hmw0
    rw [← mul_assoc, hpow, Finset.mul_sum] at hmul
    refine hmul.trans (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [mul_sub, h2mw0, hmwC, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightDistribution_doublyEvenSubcode C hC j]
  split_ifs <;> ring

private theorem shadow_sum_nonneg {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual)
    (hnot : ¬ TauCeti.BinaryCode.IsDoublyEven C) (w : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (n + 1),
      (if 4 ∣ j then (1 : ℤ) else -1) *
        ((C : Set (Fin n → ZMod 2)).weightDistribution j : ℤ) *
          TauCeti.krawtchouk 2 n w j := by
  let C₀ := TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal
  rw [← shadow_macWilliams_identity C hC hnot w]
  have hle_dual : C ≤ C₀.euclideanDual := by
    intro x hx
    rw [Submodule.mem_euclideanDual]
    intro y hy
    exact Submodule.isSelfOrthogonal_iff.mp hC.isSelfOrthogonal y
      (TauCeti.BinaryCode.doublyEvenSubcode_le C hC.isSelfOrthogonal hy) x hx
  have hcard :
      (C : Set (Fin n → ZMod 2)).weightDistribution w ≤
        (C₀.euclideanDual : Set (Fin n → ZMod 2)).weightDistribution w := by
    classical
    rw [Set.weightDistribution_def, Set.weightDistribution_def, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
    exact Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SetLike.mem_coe] at hx ⊢
      exact ⟨hle_dual hx.1, hx.2⟩
  have hsub : (0 : ℤ) ≤
      ((C₀.euclideanDual : Set (Fin n → ZMod 2)).weightDistribution w : ℤ) -
        ((C : Set (Fin n → ZMod 2)).weightDistribution w : ℤ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hcard)
  exact mul_nonneg (by positivity) hsub

private theorem shadow_sum_zero {n : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual)
    (hnot : ¬ TauCeti.BinaryCode.IsDoublyEven C) :
    ∑ j ∈ Finset.range (n + 1),
      (if 4 ∣ j then (1 : ℤ) else -1) *
        ((C : Set (Fin n → ZMod 2)).weightDistribution j : ℤ) = 0 := by
  have h := shadow_macWilliams_identity C hC hnot 0
  simp only [TauCeti.krawtchouk_two_zero, mul_one,
    Set.weightDistribution_zero C.zero_mem,
    Set.weightDistribution_zero
      (TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal).euclideanDual.zero_mem,
    sub_self, mul_zero] at h
  exact h.symm

private def shadowCert (n : ℕ) (ws : List (ℕ × ℤ)) (b0 : ℤ) (ks : List (ℕ × ℤ)) (j : ℕ) : ℤ :=
  (ws.foldl (fun acc p ↦ acc + p.2 * (if 4 ∣ j then (1 : ℤ) else -1) * binKrawtchouk n p.1 j) 0) -
    b0 * (if 4 ∣ j then (1 : ℤ) else -1) -
    (ks.foldl (fun acc p ↦ acc + p.2 * binKrawtchouk n p.1 j) 0)

private theorem foldl_add_mul_sum {α : Type*} (l : List α) (f : α → ℕ → ℤ) (A : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), A j * (l.foldl (fun acc x ↦ acc + f x j) 0) =
      l.foldl (fun acc x ↦ acc + ∑ j ∈ Finset.range (n + 1), A j * f x j) 0 := by
  suffices h : ∀ (init : ℕ → ℤ),
      ∑ j ∈ Finset.range (n + 1), A j * (l.foldl (fun acc x ↦ acc + f x j) (init j)) =
        l.foldl (fun acc x ↦ acc + ∑ j ∈ Finset.range (n + 1), A j * f x j)
          (∑ j ∈ Finset.range (n + 1), A j * init j) by
    simpa using h (fun _ ↦ 0)
  induction l with
  | nil => intro init; rfl
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih (fun j ↦ init j + f a j)]
    congr 1
    simp_rw [mul_add, Finset.sum_add_distrib]

private theorem isDoublyEven_of_shadow_certificate {n d : ℕ}
    (hn0 : 0 < n) (ws : List (ℕ × ℤ)) (b0 : ℤ) (ks : List (ℕ × ℤ))
    (hws_nonneg : ∀ p ∈ ws, 0 ≤ p.2)
    (hks_lt : ∀ p ∈ ks, p.1 < d)
    (hmid : ∀ j : Fin (n + 1), Even j.1 → d ≤ j.1 → j.1 ≤ n - d → shadowCert n ws b0 ks j.1 = 0)
    (hneg : shadowCert n ws b0 ks 0 + shadowCert n ws b0 ks n +
      ks.foldl (fun acc p ↦ acc + if p.1 = 0 then p.2 * (2 ^ (n / 2) : ℤ) else 0) 0 < 0)
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) :
    TauCeti.BinaryCode.IsDoublyEven C := by
  by_contra hnot
  let A : ℕ → ℤ := fun j ↦ ((C : Set (Fin n → ZMod 2)).weightDistribution j : ℤ)
  have hdim : Module.finrank (ZMod 2) C = n / 2 := by
    have h := hC.two_mul_finrank_eq_card
    simp only [Fintype.card_fin] at h
    omega
  have hA0 : A 0 = 1 := by
    simp [A, Set.weightDistribution_zero C.zero_mem]
  have hAn : A n = 1 := by
    dsimp only [A]
    have h1mem : (1 : Fin n → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hC
    have h1wt : hammingNorm (1 : Fin n → ZMod 2) = n := by simp [hammingNorm]
    have hcard :
        Nat.card {x : Fin n → ZMod 2 // x ∈ (C : Set (Fin n → ZMod 2)) ∧ hammingNorm x = n} =
          1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨1, h1mem, h1wt⟩, fun x ↦ Subtype.ext ?_⟩
      ext i
      have hc : (Finset.univ.filter fun j : Fin n ↦ x.1 j ≠ 0).card =
          (Finset.univ : Finset (Fin n)).card := by simpa [hammingNorm] using x.2.2
      have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hc.ge
      have hi : i ∈ Finset.univ.filter fun j : Fin n ↦ x.1 j ≠ 0 := by
        rw [heq]; exact Finset.mem_univ i
      exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (x.1 i) (Finset.mem_filter.mp hi).2
    rw [← Set.weightDistribution_def] at hcard
    exact_mod_cast hcard
  have hA_zero : ∀ j : ℕ, j ≠ 0 → j ≠ n → (¬ Even j ∨ j < d ∨ n - d < j) → A j = 0 := by
    intro j hj0 hjn hcond
    dsimp only [A]
    rw [Nat.cast_eq_zero]
    by_contra hne
    obtain ⟨c, hc, hwt⟩ := (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mp hne
    have hc0 : c ≠ 0 := by rintro rfl; simp at hwt; exact hj0 hwt.symm
    have heven : Even (hammingNorm c) :=
      TauCeti.BinaryCode.isEven_iff.mp
        (TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hC.isSelfOrthogonal) c hc
    have hge : d ≤ hammingNorm c := hd c hc hc0
    have hc1_ne : c + 1 ≠ 0 := by
      intro hsum
      have hc1 : c = 1 := by
        ext i
        have hi := congrFun hsum i
        exact (by decide : ∀ a : ZMod 2, a + 1 = 0 → a = 1) (c i) hi
      subst hc1
      simp [hammingNorm] at hwt
      exact hjn hwt.symm
    have hge1 : d ≤ hammingNorm (c + 1) :=
      hd (c + 1) (C.add_mem hc (TauCeti.BinaryCode.one_mem_of_isSelfDual hC)) hc1_ne
    have hcompl : hammingNorm (c + 1) + hammingNorm c = n := by
      rw [← TauCeti.sum_val_eq_hammingNorm, ← TauCeti.sum_val_eq_hammingNorm,
        ← Finset.sum_add_distrib]
      have hval (a : ZMod 2) : ((a + 1 : ZMod 2).val + a.val) = 1 := by fin_cases a <;> rfl
      simp [hval]
    rcases hcond with hodd | hlt | hgt
    · exact hodd (hwt ▸ heven)
    · omega
    · omega
  have hrhs : ∑ j ∈ Finset.range (n + 1), A j * shadowCert n ws b0 ks j =
      shadowCert n ws b0 ks 0 + shadowCert n ws b0 ks n := by
    rw [Finset.sum_range_succ]
    have hmid_zero : ∑ j ∈ Finset.range (n - 1),
        A (j + 1) * shadowCert n ws b0 ks (j + 1) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjlt : j + 1 < n := by rw [Finset.mem_range] at hj; omega
      by_cases hcond : Even (j + 1) ∧ d ≤ j + 1 ∧ j + 1 ≤ n - d
      · rw [hmid ⟨j + 1, by omega⟩ hcond.1 hcond.2.1 hcond.2.2, mul_zero]
      · have hnotcond : ¬ Even (j + 1) ∨ j + 1 < d ∨ n - d < j + 1 := by
          by_cases he : Even (j + 1)
          · by_cases hlt : j + 1 < d
            · exact Or.inr (Or.inl hlt)
            · exact Or.inr (Or.inr (Nat.lt_of_not_le fun hle ↦
                hcond ⟨he, Nat.le_of_not_lt hlt, hle⟩))
          · exact Or.inl he
        rw [hA_zero (j + 1) (by omega) (by omega) hnotcond, zero_mul]
    have hsum_mid : ∑ j ∈ Finset.range n, A j * shadowCert n ws b0 ks j =
        shadowCert n ws b0 ks 0 := by
      cases n with
      | zero => omega
      | succ m =>
        rw [Finset.sum_range_succ']
        have hm : m = m + 1 - 1 := by omega
        rw [← hm] at hmid_zero
        rw [hmid_zero, zero_add, hA0, one_mul]
    rw [hsum_mid, hAn, one_mul]
  have hsum_ws :
      0 ≤ ws.foldl (fun acc p ↦ acc + ∑ j ∈ Finset.range (n + 1),
        A j * (p.2 * (if 4 ∣ j then (1 : ℤ) else -1) * binKrawtchouk n p.1 j)) 0 := by
    have hgen : ∀ (l : List (ℕ × ℤ)) (init : ℤ), 0 ≤ init → (∀ p ∈ l, 0 ≤ p.2) →
        0 ≤ l.foldl (fun acc p ↦ acc + ∑ j ∈ Finset.range (n + 1),
          A j * (p.2 * (if 4 ∣ j then (1 : ℤ) else -1) * binKrawtchouk n p.1 j)) init := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons p l ih =>
        intro init hi hpl
        simp only [List.foldl_cons]
        apply ih
        · have hp : 0 ≤ p.2 := hpl p (List.mem_cons_self ..)
          have hterm : 0 ≤ ∑ j ∈ Finset.range (n + 1),
              A j * (p.2 * (if 4 ∣ j then (1 : ℤ) else -1) * binKrawtchouk n p.1 j) := by
            have heq : ∑ j ∈ Finset.range (n + 1),
                A j * (p.2 * (if 4 ∣ j then (1 : ℤ) else -1) * binKrawtchouk n p.1 j) =
                p.2 * ∑ j ∈ Finset.range (n + 1),
                  (if 4 ∣ j then (1 : ℤ) else -1) * A j * TauCeti.krawtchouk 2 n p.1 j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [krawtchouk_two_eq_binKrawtchouk]; ring
            rw [heq]
            exact mul_nonneg hp (shadow_sum_nonneg C hC hnot p.1)
          linarith
        · intro q hq; exact hpl q (List.mem_cons_of_mem p hq)
    exact hgen ws 0 le_rfl hws_nonneg
  have hsum_ks :
      ks.foldl (fun acc p ↦ acc + ∑ j ∈ Finset.range (n + 1),
        A j * (p.2 * binKrawtchouk n p.1 j)) 0 =
      ks.foldl (fun acc p ↦ acc + if p.1 = 0 then p.2 * (2 ^ (n / 2) : ℤ) else 0) 0 := by
    have hgen : ∀ (l : List (ℕ × ℤ)) (init : ℤ), (∀ p ∈ l, p.1 < d) →
        l.foldl (fun acc p ↦ acc + ∑ j ∈ Finset.range (n + 1),
          A j * (p.2 * binKrawtchouk n p.1 j)) init =
        l.foldl (fun acc p ↦ acc + if p.1 = 0 then p.2 * (2 ^ (n / 2) : ℤ) else 0) init := by
      intro l
      induction l with
      | nil => intro init _; rfl
      | cons p l ih =>
        intro init hpl
        simp only [List.foldl_cons]
        have hlt : p.1 < d := hpl p (List.mem_cons_self ..)
        have hterm : ∑ j ∈ Finset.range (n + 1), A j * (p.2 * binKrawtchouk n p.1 j) =
            if p.1 = 0 then p.2 * (2 ^ (n / 2) : ℤ) else 0 := by
          have hmw := TauCeti.binary_macWilliams_identity C p.1
          simp only [Fintype.card_fin, hC.euclideanDual_eq, hdim] at hmw
          have heq : ∑ j ∈ Finset.range (n + 1), A j * (p.2 * binKrawtchouk n p.1 j) =
              p.2 * ∑ j ∈ Finset.range (n + 1), A j * TauCeti.krawtchouk 2 n p.1 j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [krawtchouk_two_eq_binKrawtchouk]; ring
          rw [heq, ← hmw]
          by_cases hp0 : p.1 = 0
          · simp [hp0, Set.weightDistribution_zero C.zero_mem]
          · have hAp0 : ((C : Set (Fin n → ZMod 2)).weightDistribution p.1 : ℤ) = 0 := by
              by_cases hpn : p.1 = n
              · exfalso
                have h1mem : (1 : Fin n → ZMod 2) ∈ C :=
                  TauCeti.BinaryCode.one_mem_of_isSelfDual hC
                have h1ne : (1 : Fin n → ZMod 2) ≠ 0 := by
                  intro h0
                  have := congrFun h0 ⟨0, hn0⟩
                  exact one_ne_zero this
                have := hd 1 h1mem h1ne
                simp [hammingNorm] at this
                omega
              · exact hA_zero p.1 hp0 hpn (Or.inr (Or.inl hlt))
            simp [hp0, hAp0]
        rw [hterm]
        exact ih _ fun q hq ↦ hpl q (List.mem_cons_of_mem p hq)
    exact hgen ks 0 hks_lt
  have hsum_b0 : ∑ j ∈ Finset.range (n + 1),
      A j * (b0 * (if 4 ∣ j then (1 : ℤ) else -1)) = 0 := by
    have heq : ∑ j ∈ Finset.range (n + 1), A j * (b0 * (if 4 ∣ j then (1 : ℤ) else -1)) =
        b0 * ∑ j ∈ Finset.range (n + 1), (if 4 ∣ j then (1 : ℤ) else -1) * A j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, shadow_sum_zero C hC hnot, mul_zero]
  have hdecomp : ∑ j ∈ Finset.range (n + 1), A j * shadowCert n ws b0 ks j =
      ws.foldl (fun acc p ↦ acc + ∑ j ∈ Finset.range (n + 1),
        A j * (p.2 * (if 4 ∣ j then (1 : ℤ) else -1) * binKrawtchouk n p.1 j)) 0 -
      (∑ j ∈ Finset.range (n + 1), A j * (b0 * (if 4 ∣ j then (1 : ℤ) else -1))) -
      ks.foldl (fun acc p ↦ acc + ∑ j ∈ Finset.range (n + 1),
        A j * (p.2 * binKrawtchouk n p.1 j)) 0 := by
    simp only [shadowCert, mul_sub, Finset.sum_sub_distrib]
    rw [foldl_add_mul_sum ws (fun p j ↦ p.2 * (if 4 ∣ j then (1 : ℤ) else -1) *
        binKrawtchouk n p.1 j) A n,
      foldl_add_mul_sum ks (fun p j ↦ p.2 * binKrawtchouk n p.1 j) A n]
  rw [hrhs, hsum_b0, hsum_ks] at hdecomp
  linarith

/-- Every `[24, 12, 8]` binary self-dual code is automatically doubly even. -/
theorem isDoublyEven_of_length24_isSelfDual_minWeight8
    (C : TauCeti.LinearCode (ZMod 2) (Fin 24)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 8 ≤ hammingNorm c) :
    TauCeti.BinaryCode.IsDoublyEven C :=
  isDoublyEven_of_shadow_certificate (n := 24) (d := 8) (by decide)
    [] 16 [(0, -22), (2, -6), (4, -1)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) C hC hd

/-- Every `[48, 24, 12]` binary self-dual code is automatically doubly even. -/
theorem isDoublyEven_of_length48_isSelfDual_minWeight12
    (C : TauCeti.LinearCode (ZMod 2) (Fin 48)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 12 ≤ hammingNorm c) :
    TauCeti.BinaryCode.IsDoublyEven C :=
  isDoublyEven_of_shadow_certificate (n := 48) (d := 12) (by decide)
    [(8, 64)] 4224 [(0, -2112), (2, -2948), (6, -237), (8, 32), (10, 5)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) C hC hd

/-- Every `[72, 36, 16]` binary self-dual code is automatically doubly even. -/
theorem isDoublyEven_of_length72_isSelfDual_minWeight16
    (C : TauCeti.LinearCode (ZMod 2) (Fin 72)) (hC : C.IsSelfDual)
    (hd : ∀ c ∈ C, c ≠ 0 → 16 ≤ hammingNorm c) :
    TauCeti.BinaryCode.IsDoublyEven C :=
  isDoublyEven_of_shadow_certificate (n := 72) (d := 16) (by decide)
    [(8, 1920), (12, 256)] 84864
    [(0, -42432), (2, -110058), (6, -13494), (8, 960), (10, -833), (12, 128), (14, 13)]
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) C hC hd

end Papers.arxiv_2207_00886
