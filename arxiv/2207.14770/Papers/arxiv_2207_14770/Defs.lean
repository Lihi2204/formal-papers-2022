module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jaap Eising and Jorge Cortés, "Informativity for centralized design of distributed controllers
for networked systems", arXiv:2207.14770v1 (2022-07-29), https://arxiv.org/abs/2207.14770.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Optimization.Conic.SProcedure

/-!
# Data-Driven Control Informativity, Noise Models, and LMI Foundations

Foundational definitions and algebraic/order bridges for Eising and Cortés (2022), Sections 2–3:

1. **Quadratic noise model and consistent systems**: `noiseMatrix` ($\Phi$), `satisfiesNoiseModel`
   (`[I, W_minus] Φ [I; W_minusᵀ] ≥ 0`), the energy-bound specialization `W_minus W_minusᵀ ≤ Q`
   (`satisfiesNoiseModel_energyBound_iff`), the consistent state-matrix set `consistentMatrices`
   ($\Sigma$), and the data informativity matrix `dataInfoMatrix` ($N$) with its exact QMI
   equivalence `mem_consistentMatrices_iff_qmi`.
2. **Quadratic stabilization and informativity**: `IsQuadraticallyStabilizingFor`,
   `IsInformativeForQuadStab`, QMI reformulation `isQuadraticallyStabilizingFor_iff_qmi`, shared
   quadratic Lyapunov function `V(x) = xᵀ P⁻¹ x` (`IsQuadraticallyStabilizingFor.lyapunov_inv`),
   and closed-loop Schur stability (`IsQuadraticallyStabilizingFor.isSchurStable`).
3. **Stabilization LMI**: `stabLMI` and its scaling homogeneity and Schur-complement
   characterization `stabLMI_posSemidef_iff_schur`.
4. **Trajectory and networked-system bridges**: finite-horizon trajectory matrix packers
   `trajPlus`, `trajMinus`, `inputMinus`, `noiseMinus` showing `A_s ∈ consistentMatrices`
   whenever data come from a trajectory `x(t+1) = A_s x(t) + B u(t) + w(t)`, together with
   block-diagonal input matrices `networkInputMatrix` (`blockdiag(B₁, ..., B_r)`) and per-agent
   feedback.

## Main declarations

- `Papers.arxiv_2207_14770.noiseMatrix`, `Papers.arxiv_2207_14770.satisfiesNoiseModel`,
  `Papers.arxiv_2207_14770.satisfiesNoiseModel_energyBound_iff`
- `Papers.arxiv_2207_14770.consistentMatrices`, `Papers.arxiv_2207_14770.dataInfoMatrix`,
  `Papers.arxiv_2207_14770.mem_consistentMatrices_iff_qmi`
- `Papers.arxiv_2207_14770.IsQuadraticallyStabilizingFor`,
  `Papers.arxiv_2207_14770.IsInformativeForQuadStab`,
  `Papers.arxiv_2207_14770.isQuadraticallyStabilizingFor_iff_qmi`,
  `Papers.arxiv_2207_14770.IsQuadraticallyStabilizingFor.lyapunov_inv`,
  `Papers.arxiv_2207_14770.IsQuadraticallyStabilizingFor.isSchurStable`
- `Papers.arxiv_2207_14770.stabLMI`, `Papers.arxiv_2207_14770.stabLMI_smul`,
  `Papers.arxiv_2207_14770.stabLMI_posSemidef_iff_schur`
- `Papers.arxiv_2207_14770.trajPlus`, `Papers.arxiv_2207_14770.trajMinus`,
  `Papers.arxiv_2207_14770.inputMinus`, `Papers.arxiv_2207_14770.noiseMinus`,
  `Papers.arxiv_2207_14770.mem_consistentMatrices_of_traj`,
  `Papers.arxiv_2207_14770.networkInputMatrix`,
  `Papers.arxiv_2207_14770.networkFeedback_apply`

## Source correspondence

Formalizes Section 2 and Section 3 (,
equations `\eqref{eq:asnoise}`–`\eqref{eq:qmi stab}`, Remark 3.1, and Definition 3.2) of
`arXiv:2207.14770v1` (`2022-07-29`).

## Formalization notes

None in the definitions of Sections 2–3.
-/

public section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2207_14770

/-! ### Quadratic noise model and consistent systems -/

section NoiseModel

variable {n T : Type*}

/-- Block symmetric matrix `Φ = [[Φ₁₁, Φ₁₂], [Φ₁₂ᵀ, Φ₂₂]]` defining the quadratic noise model
in `Matrix (n ⊕ T) (n ⊕ T) ℝ`. -/
@[expose]
def noiseMatrix (Φ₁₁ : Matrix n n ℝ) (Φ₁₂ : Matrix n T ℝ) (Φ₂₂ : Matrix T T ℝ) :
    Matrix (n ⊕ T) (n ⊕ T) ℝ :=
  fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂

/-- Definitional expansion of `noiseMatrix`. -/
lemma noiseMatrix_def (Φ₁₁ : Matrix n n ℝ) (Φ₁₂ : Matrix n T ℝ) (Φ₂₂ : Matrix T T ℝ) :
    noiseMatrix Φ₁₁ Φ₁₂ Φ₂₂ = fromBlocks Φ₁₁ Φ₁₂ Φ₁₂ᵀ Φ₂₂ := rfl

@[simp, grind =]
lemma noiseMatrix_toBlocks₁₁ (Φ₁₁ : Matrix n n ℝ) (Φ₁₂ : Matrix n T ℝ) (Φ₂₂ : Matrix T T ℝ) :
    (noiseMatrix Φ₁₁ Φ₁₂ Φ₂₂).toBlocks₁₁ = Φ₁₁ := rfl

@[simp, grind =]
lemma noiseMatrix_toBlocks₁₂ (Φ₁₁ : Matrix n n ℝ) (Φ₁₂ : Matrix n T ℝ) (Φ₂₂ : Matrix T T ℝ) :
    (noiseMatrix Φ₁₁ Φ₁₂ Φ₂₂).toBlocks₁₂ = Φ₁₂ := rfl

@[simp, grind =]
lemma noiseMatrix_toBlocks₂₁ (Φ₁₁ : Matrix n n ℝ) (Φ₁₂ : Matrix n T ℝ) (Φ₂₂ : Matrix T T ℝ) :
    (noiseMatrix Φ₁₁ Φ₁₂ Φ₂₂).toBlocks₂₁ = Φ₁₂ᵀ := rfl

@[simp, grind =]
lemma noiseMatrix_toBlocks₂₂ (Φ₁₁ : Matrix n n ℝ) (Φ₁₂ : Matrix n T ℝ) (Φ₂₂ : Matrix T T ℝ) :
    (noiseMatrix Φ₁₁ Φ₁₂ Φ₂₂).toBlocks₂₂ = Φ₂₂ := rfl

/-- `noiseMatrix Φ₁₁ Φ₁₂ Φ₂₂` is symmetric if and only if both diagonal blocks `Φ₁₁` and `Φ₂₂`
are symmetric. -/
@[grind =]
theorem noiseMatrix_isSymm_iff {Φ₁₁ : Matrix n n ℝ} {Φ₁₂ : Matrix n T ℝ}
    {Φ₂₂ : Matrix T T ℝ} :
    (noiseMatrix Φ₁₁ Φ₁₂ Φ₂₂).IsSymm ↔ Φ₁₁.IsSymm ∧ Φ₂₂.IsSymm := by
  rw [noiseMatrix_def, IsSymm, fromBlocks_transpose, transpose_transpose, fromBlocks_inj]
  exact ⟨fun ⟨h₁₁, _, _, h₂₂⟩ ↦ ⟨h₁₁, h₂₂⟩, fun ⟨h₁₁, h₂₂⟩ ↦ ⟨h₁₁, rfl, rfl, h₂₂⟩⟩

/-- The quadratic noise-model inequality `[I; Wᵀ]ᵀ Φ [I; Wᵀ] ≥ 0` (`PosSemidef`) for noise
matrix `W : Matrix n T ℝ`. -/
@[expose]
def satisfiesNoiseModel [Fintype n] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (W : Matrix n T ℝ) : Prop :=
  ((fromRows (1 : Matrix n n ℝ) Wᵀ)ᵀ * Φ * fromRows (1 : Matrix n n ℝ) Wᵀ).PosSemidef

/-- Definitional expansion of `satisfiesNoiseModel`. -/
lemma satisfiesNoiseModel_def [Fintype n] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (W : Matrix n T ℝ) :
    satisfiesNoiseModel Φ W =
      ((fromRows (1 : Matrix n n ℝ) Wᵀ)ᵀ * Φ * fromRows (1 : Matrix n n ℝ) Wᵀ).PosSemidef := rfl

/-- Column-partitioned reformulation of `satisfiesNoiseModel` using
`fromCols 1 W`. -/
theorem satisfiesNoiseModel_iff_fromCols [Fintype n] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (W : Matrix n T ℝ) :
    satisfiesNoiseModel Φ W ↔
      (fromCols (1 : Matrix n n ℝ) W * Φ * (fromCols (1 : Matrix n n ℝ) W)ᵀ).PosSemidef := by
  have htr : (fromRows (1 : Matrix n n ℝ) Wᵀ)ᵀ = fromCols (1 : Matrix n n ℝ) W := by
    rw [transpose_fromRows, transpose_one, transpose_transpose]
  have htr' : fromRows (1 : Matrix n n ℝ) Wᵀ = (fromCols (1 : Matrix n n ℝ) W)ᵀ := by
    rw [← htr, transpose_transpose]
  rw [satisfiesNoiseModel_def, htr, htr']

/-- Loewner-order reformulation `0 ≤ [I; Wᵀ]ᵀ Φ [I; Wᵀ]` of
`satisfiesNoiseModel`. -/
theorem satisfiesNoiseModel_iff_nonneg [Fintype n] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (W : Matrix n T ℝ) :
    satisfiesNoiseModel Φ W ↔
      0 ≤ (fromRows (1 : Matrix n n ℝ) Wᵀ)ᵀ * Φ * fromRows (1 : Matrix n n ℝ) Wᵀ := by
  rw [satisfiesNoiseModel_def, Matrix.nonneg_iff_posSemidef]

/-- **Energy-bound noise specialization**: taking `Φ₁₁ = Q`, `Φ₁₂ = 0`, and `Φ₂₂ = -1` in
`noiseMatrix` yields `W * Wᵀ ≤ Q ↔ satisfiesNoiseModel (noiseMatrix Q 0 (-1)) W`. -/
theorem satisfiesNoiseModel_energyBound_iff [Fintype n] [Fintype T] [DecidableEq n]
    [DecidableEq T] (Q : Matrix n n ℝ) (W : Matrix n T ℝ) :
    W * Wᵀ ≤ Q ↔ satisfiesNoiseModel (noiseMatrix Q 0 (-1)) W := by
  rw [Matrix.le_iff, satisfiesNoiseModel_iff_fromCols, noiseMatrix_def, transpose_zero]
  have hmul : fromCols (1 : Matrix n n ℝ) W * fromBlocks Q (0 : Matrix n T ℝ) 0 (-1) *
      (fromCols (1 : Matrix n n ℝ) W)ᵀ = Q - W * Wᵀ := by
    rw [fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_zero,
      zero_add, Matrix.mul_neg, Matrix.mul_one, transpose_fromCols, transpose_one,
      fromCols_mul_fromRows, Matrix.mul_one, Matrix.neg_mul, ← sub_eq_add_neg]
  rw [hmul]

end NoiseModel

/-! ### Consistent system set and data informativity matrix -/

section ConsistentSystems

variable {n m T : Type*}

/-- The set `Σ` of state matrices `A : Matrix n n ℝ` consistent with data `(U_minus, X_minus,
X_plus)` and input matrix `B` under the noise model `Φ`. -/
@[expose]
def consistentMatrices [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ)
    (U_minus : Matrix m T ℝ) : Set (Matrix n n ℝ) :=
  { A | satisfiesNoiseModel Φ (X_plus - A * X_minus - B * U_minus) }

/-- Definitional equality for `consistentMatrices`. -/
lemma consistentMatrices_def [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ)
    (U_minus : Matrix m T ℝ) :
    consistentMatrices Φ B X_plus X_minus U_minus =
      { A | satisfiesNoiseModel Φ (X_plus - A * X_minus - B * U_minus) } := rfl

/-- Membership characterization for `consistentMatrices`. -/
@[simp, grind =]
lemma mem_consistentMatrices_iff [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} {B : Matrix n m ℝ} {X_plus X_minus : Matrix n T ℝ}
    {U_minus : Matrix m T ℝ} {A : Matrix n n ℝ} :
    A ∈ consistentMatrices Φ B X_plus X_minus U_minus ↔
      satisfiesNoiseModel Φ (X_plus - A * X_minus - B * U_minus) := Iff.rfl

/-- The `(2n) × (2n)` data informativity matrix `N = [[I, X_plus - B U_minus], [0, -X_minus]] Φ
[[I, X_plus - B U_minus], [0, -X_minus]]ᵀ`. -/
@[expose]
def dataInfoMatrix [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ)
    (U_minus : Matrix m T ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  let H : Matrix (n ⊕ n) (n ⊕ T) ℝ :=
    fromBlocks (1 : Matrix n n ℝ) (X_plus - B * U_minus) 0 (-X_minus)
  H * Φ * Hᵀ

/-- Definitional expansion of `dataInfoMatrix`. -/
lemma dataInfoMatrix_def [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ)
    (U_minus : Matrix m T ℝ) :
    dataInfoMatrix Φ B X_plus X_minus U_minus =
      fromBlocks (1 : Matrix n n ℝ) (X_plus - B * U_minus) 0 (-X_minus) * Φ *
        (fromBlocks (1 : Matrix n n ℝ) (X_plus - B * U_minus) 0 (-X_minus))ᵀ := rfl

/-- Symmetry of `dataInfoMatrix` whenever `Φ` is symmetric. -/
theorem IsSymm.dataInfoMatrix [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} (hΦ : Φ.IsSymm) (B : Matrix n m ℝ)
    (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ) :
    (dataInfoMatrix Φ B X_plus X_minus U_minus).IsSymm := by
  rw [dataInfoMatrix_def, IsSymm, transpose_mul, transpose_mul, transpose_transpose, hΦ.eq,
    Matrix.mul_assoc]

/-- The bottom-right `n × n` block of `dataInfoMatrix Φ B X_plus X_minus U_minus` equals
`X_minus * Φ.toBlocks₂₂ * X_minusᵀ`. -/
theorem dataInfoMatrix_toBlocks₂₂ [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ)
    (U_minus : Matrix m T ℝ) :
    (dataInfoMatrix Φ B X_plus X_minus U_minus).toBlocks₂₂ =
      X_minus * Φ.toBlocks₂₂ * X_minusᵀ := by
  rw [dataInfoMatrix_def, ← fromBlocks_toBlocks Φ, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  simp [toBlocks_fromBlocks₂₂, Matrix.mul_assoc]

/-- Algebraic factor identity
`[I, A] * [[I, X_plus - B U_minus], [0, -X_minus]] = [I, X_plus - A X_minus - B U_minus]`. -/
private lemma fromCols_mul_dataFactor [Fintype n] [Fintype m] [DecidableEq n]
    (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ) (U_minus : Matrix m T ℝ)
    (A : Matrix n n ℝ) :
    fromCols (1 : Matrix n n ℝ) A *
        fromBlocks (1 : Matrix n n ℝ) (X_plus - B * U_minus) 0 (-X_minus) =
      fromCols (1 : Matrix n n ℝ) (X_plus - A * X_minus - B * U_minus) := by
  rw [fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.one_mul,
    Matrix.mul_neg]
  congr 1
  abel

/-- **QMI characterization of consistent systems**: `A ∈ Σ` if and only if `[I; Aᵀ]ᵀ N [I; Aᵀ] ≥ 0`
(`PosSemidef`). -/
theorem mem_consistentMatrices_iff_qmi [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ)
    (U_minus : Matrix m T ℝ) (A : Matrix n n ℝ) :
    A ∈ consistentMatrices Φ B X_plus X_minus U_minus ↔
      ((fromRows (1 : Matrix n n ℝ) Aᵀ)ᵀ * dataInfoMatrix Φ B X_plus X_minus U_minus *
        fromRows (1 : Matrix n n ℝ) Aᵀ).PosSemidef := by
  rw [mem_consistentMatrices_iff, satisfiesNoiseModel_iff_fromCols, dataInfoMatrix_def]
  have hL : (fromRows (1 : Matrix n n ℝ) Aᵀ)ᵀ = fromCols (1 : Matrix n n ℝ) A := by
    rw [transpose_fromRows, transpose_one, transpose_transpose]
  have hR : fromRows (1 : Matrix n n ℝ) Aᵀ = (fromCols (1 : Matrix n n ℝ) A)ᵀ := by
    rw [← hL, transpose_transpose]
  rw [hL, hR]
  have hfac := fromCols_mul_dataFactor B X_plus X_minus U_minus A
  have hfacT : (fromBlocks (1 : Matrix n n ℝ) (X_plus - B * U_minus) 0 (-X_minus))ᵀ *
      (fromCols (1 : Matrix n n ℝ) A)ᵀ =
      (fromCols (1 : Matrix n n ℝ) (X_plus - A * X_minus - B * U_minus))ᵀ := by
    rw [← transpose_mul, hfac]
  have hassoc :
      fromCols (1 : Matrix n n ℝ) A *
          (fromBlocks (1 : Matrix n n ℝ) (X_plus - B * U_minus) 0 (-X_minus) * Φ *
            (fromBlocks (1 : Matrix n n ℝ) (X_plus - B * U_minus) 0 (-X_minus))ᵀ) *
          (fromCols (1 : Matrix n n ℝ) A)ᵀ =
        fromCols (1 : Matrix n n ℝ) (X_plus - A * X_minus - B * U_minus) * Φ *
          (fromCols (1 : Matrix n n ℝ) (X_plus - A * X_minus - B * U_minus))ᵀ := by
    rw [← Matrix.mul_assoc (fromCols 1 A), ← Matrix.mul_assoc (fromCols 1 A), hfac,
      Matrix.mul_assoc (fromCols 1 (X_plus - A * X_minus - B * U_minus) * Φ), hfacT]
  rw [hassoc]

end ConsistentSystems

/-! ### Quadratic stabilization, Lyapunov invariance, and stabilization LMI -/

section QuadStab

variable {n m T : Type*}

/-- A feedback gain `K : Matrix m n ℝ` and symmetric matrix `P : Matrix n n ℝ` quadratically
stabilize all systems in `S` if `P.PosDef` and `P - (A + B * K) * P * (A + B * K)ᵀ` is positive
definite for every `A ∈ S`. -/
@[expose]
def IsQuadraticallyStabilizingFor [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (S : Set (Matrix n n ℝ)) (K : Matrix m n ℝ) (P : Matrix n n ℝ) : Prop :=
  P.PosDef ∧ ∀ A ∈ S, (P - (A + B * K) * P * (A + B * K)ᵀ).PosDef

/-- Definitional equality for `IsQuadraticallyStabilizingFor`. -/
lemma isQuadraticallyStabilizingFor_def [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (S : Set (Matrix n n ℝ)) (K : Matrix m n ℝ) (P : Matrix n n ℝ) :
    IsQuadraticallyStabilizingFor B S K P =
      (P.PosDef ∧ ∀ A ∈ S, (P - (A + B * K) * P * (A + B * K)ᵀ).PosDef) := rfl

/-- Equivalence characterization of `IsQuadraticallyStabilizingFor`. -/
@[grind =]
theorem isQuadraticallyStabilizingFor_iff [Fintype n] [Fintype m]
    {B : Matrix n m ℝ} {S : Set (Matrix n n ℝ)} {K : Matrix m n ℝ} {P : Matrix n n ℝ} :
    IsQuadraticallyStabilizingFor B S K P ↔
      P.PosDef ∧ ∀ A ∈ S, (P - (A + B * K) * P * (A + B * K)ᵀ).PosDef := Iff.rfl

/-- **QMI expansion of the Lyapunov inequality**: `P - (A + B * K) * P * (A + B * K)ᵀ` equals
`[I; Aᵀ]ᵀ [[P - B K P Kᵀ Bᵀ, -B K P], [-P Kᵀ Bᵀ, -P]] [I; Aᵀ]`. -/
theorem lyapunovDiff_eq_qmi [Fintype n] [Fintype m] [DecidableEq n]
    (B : Matrix n m ℝ) (K : Matrix m n ℝ) (P : Matrix n n ℝ) (A : Matrix n n ℝ) :
    P - (A + B * K) * P * (A + B * K)ᵀ =
      (fromRows (1 : Matrix n n ℝ) Aᵀ)ᵀ *
        fromBlocks (P - B * K * P * Kᵀ * Bᵀ) (-(B * K * P)) (-(P * Kᵀ * Bᵀ)) (-P) *
        fromRows (1 : Matrix n n ℝ) Aᵀ := by
  have hL : (fromRows (1 : Matrix n n ℝ) Aᵀ)ᵀ = fromCols (1 : Matrix n n ℝ) A := by
    rw [transpose_fromRows, transpose_one, transpose_transpose]
  have hR : fromRows (1 : Matrix n n ℝ) Aᵀ = (fromCols (1 : Matrix n n ℝ) A)ᵀ := by
    rw [← hL, transpose_transpose]
  rw [hL, hR, fromCols_mul_fromBlocks, transpose_fromCols, transpose_one, fromCols_mul_fromRows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, Matrix.add_mul,
    Matrix.mul_add, transpose_add, transpose_mul, Matrix.mul_assoc]
  abel

/-- QMI characterization of `IsQuadraticallyStabilizingFor`. -/
theorem isQuadraticallyStabilizingFor_iff_qmi [Fintype n] [Fintype m] [DecidableEq n]
    {B : Matrix n m ℝ} {S : Set (Matrix n n ℝ)} {K : Matrix m n ℝ} {P : Matrix n n ℝ} :
    IsQuadraticallyStabilizingFor B S K P ↔
      P.PosDef ∧ ∀ A ∈ S,
        ((fromRows (1 : Matrix n n ℝ) Aᵀ)ᵀ *
          fromBlocks (P - B * K * P * Kᵀ * Bᵀ) (-(B * K * P)) (-(P * Kᵀ * Bᵀ)) (-P) *
          fromRows (1 : Matrix n n ℝ) Aᵀ).PosDef := by
  refine and_congr_right fun _ ↦ forall₂_congr fun A _ ↦ ?_
  rw [lyapunovDiff_eq_qmi B K P A]

/-- If `P.PosDef` and `(P - M * P * Mᵀ).PosDef`, then `P⁻¹ - Mᵀ * P⁻¹ * M` is positive definite
(so `V(x) = xᵀ P⁻¹ x` is a shared quadratic Lyapunov function for `M`). -/
theorem posDef_inv_stein_of_posDef_sub_mul [Fintype n] [DecidableEq n]
    {P M : Matrix n n ℝ} (hP : P.PosDef) (hM : (P - M * P * Mᵀ).PosDef) :
    (P⁻¹ - Mᵀ * P⁻¹ * M).PosDef := by
  let _ : Invertible P := hP.isUnit.invertible
  have hPinv : P⁻¹.PosDef := hP.inv
  have hT : (M * P)ᵀ = P * Mᵀ := by rw [transpose_mul, hP.isHermitian.isSymm.eq]
  have h11_neg : (fromBlocks P (-(M * P)) (-(P * Mᵀ)) P).PosDef := by
    have hswap := Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-P) (M * P) hP
    rw [hT] at hswap
    have hneg_eq : -(-P + M * P * P⁻¹ * (P * Mᵀ)) = P - M * P * Mᵀ := by
      calc -(-P + M * P * P⁻¹ * (P * Mᵀ))
          = P - M * (P * P⁻¹) * (P * Mᵀ) := by simp only [Matrix.mul_assoc]; abel
        _ = P - M * 1 * (P * Mᵀ) := by rw [Matrix.mul_inv_of_invertible]
        _ = P - M * P * Mᵀ := by rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hneg_eq] at hswap
    have hres := hswap.mpr hM
    rw [fromBlocks_neg] at hres
    simpa only [neg_neg] using hres
  have h22 := Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ hP (M * P) (-P)
  rw [hT] at h22
  have hblk_neg : (-fromBlocks (-P) (M * P) (P * Mᵀ) (-P)) =
      fromBlocks P (-(M * P)) (-(P * Mᵀ)) P := by
    rw [fromBlocks_neg]
    simp only [neg_neg]
  have hS : (P - P * Mᵀ * P⁻¹ * (M * P)).PosDef := by
    have hpos := h22.mp (hblk_neg ▸ h11_neg)
    have heq : -(-P + P * Mᵀ * P⁻¹ * (M * P)) = P - P * Mᵀ * P⁻¹ * (M * P) := by abel
    rwa [heq] at hpos
  have hPinvInj : Function.Injective P⁻¹.mulVec := hPinv.mulVec_injective
  have hcong : P⁻¹ᴴ * (P - P * Mᵀ * P⁻¹ * (M * P)) * P⁻¹ = P⁻¹ - Mᵀ * P⁻¹ * M := by
    rw [conjTranspose_eq_transpose_of_trivial, hPinv.isHermitian.isSymm.eq, Matrix.mul_sub,
      Matrix.sub_mul]
    have hL : P⁻¹ * P * P⁻¹ = P⁻¹ := by
      rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
    have hR : P⁻¹ * (P * Mᵀ * P⁻¹ * (M * P)) * P⁻¹ = Mᵀ * P⁻¹ * M := by
      calc P⁻¹ * (P * Mᵀ * P⁻¹ * (M * P)) * P⁻¹
          = (P⁻¹ * P) * Mᵀ * P⁻¹ * M * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 * Mᵀ * P⁻¹ * M * 1 := by
              rw [Matrix.inv_mul_of_invertible, Matrix.mul_inv_of_invertible]
        _ = Mᵀ * P⁻¹ * M := by rw [Matrix.one_mul, Matrix.mul_one]
    rw [hL, hR]
  rw [← hcong]
  exact hS.conjTranspose_mul_mul_same hPinvInj

/-- If `(K, P)` quadratically stabilizes `S` for `(A, B)`, then `V(x) = xᵀ P⁻¹ x` satisfies
`P⁻¹ - (A + B * K)ᵀ * P⁻¹ * (A + B * K) > 0` for every `A ∈ S`. -/
theorem IsQuadraticallyStabilizingFor.lyapunov_inv [Fintype n] [Fintype m] [DecidableEq n]
    {B : Matrix n m ℝ} {S : Set (Matrix n n ℝ)} {K : Matrix m n ℝ} {P : Matrix n n ℝ}
    (h : IsQuadraticallyStabilizingFor B S K P) {A : Matrix n n ℝ} (hA : A ∈ S) :
    (P⁻¹ - (A + B * K)ᵀ * P⁻¹ * (A + B * K)).PosDef :=
  posDef_inv_stein_of_posDef_sub_mul h.1 (h.2 A hA)

/-- Every quadratically stabilizing feedback gain `K` renders `A + B * K` discrete-time
asymptotically (Schur) stable for every `A ∈ S`. -/
theorem IsQuadraticallyStabilizingFor.isSchurStable [Fintype n] [Fintype m] [DecidableEq n]
    {B : Matrix n m ℝ} {S : Set (Matrix n n ℝ)} {K : Matrix m n ℝ} {P : Matrix n n ℝ}
    (h : IsQuadraticallyStabilizingFor B S K P) {A : Matrix n n ℝ} (hA : A ∈ S) :
    (A + B * K).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  exact ⟨P⁻¹, P⁻¹ - (A + B * K)ᵀ * P⁻¹ * (A + B * K), h.1.inv, h.lyapunov_inv hA, rfl⟩

/-- Data `(U_minus, X_minus, X_plus)` are *informative for quadratic stabilization* if there exist
a feedback gain `K` and a positive definite matrix `P` quadratically stabilizing all consistent
systems `A ∈ Σ`. -/
@[expose]
def IsInformativeForQuadStab [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ)
    (U_minus : Matrix m T ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, ∃ P : Matrix n n ℝ,
    IsQuadraticallyStabilizingFor B (consistentMatrices Φ B X_plus X_minus U_minus) K P

/-- Definitional equality for `IsInformativeForQuadStab`. -/
lemma isInformativeForQuadStab_def [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    (Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ) (B : Matrix n m ℝ) (X_plus X_minus : Matrix n T ℝ)
    (U_minus : Matrix m T ℝ) :
    IsInformativeForQuadStab Φ B X_plus X_minus U_minus =
      ∃ K P, IsQuadraticallyStabilizingFor B
        (consistentMatrices Φ B X_plus X_minus U_minus) K P := rfl

/-- Equivalence characterization of `IsInformativeForQuadStab`. -/
@[grind =]
theorem isInformativeForQuadStab_iff [Fintype n] [Fintype m] [Fintype T] [DecidableEq n]
    {Φ : Matrix (n ⊕ T) (n ⊕ T) ℝ} {B : Matrix n m ℝ} {X_plus X_minus : Matrix n T ℝ}
    {U_minus : Matrix m T ℝ} :
    IsInformativeForQuadStab Φ B X_plus X_minus U_minus ↔
      ∃ K : Matrix m n ℝ, ∃ P : Matrix n n ℝ,
        P.PosDef ∧ ∀ A ∈ consistentMatrices Φ B X_plus X_minus U_minus,
          (P - (A + B * K) * P * (A + B * K)ᵀ).PosDef := Iff.rfl

/-- The `(3n) × (3n)` linear matrix inequality matrix appearing in Theorem 3.3
(`\eqref{eq:lmi stab}`). -/
@[expose]
def stabLMI [Fintype m] [DecidableEq n]
    (N : Matrix (n ⊕ n) (n ⊕ n) ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ) :
    Matrix ((n ⊕ n) ⊕ n) ((n ⊕ n) ⊕ n) ℝ :=
  fromBlocks
    (fromBlocks (P - β • (1 : Matrix n n ℝ)) 0 0 0 - α • N)
    (fromRows (B * L) P)
    (fromCols (Lᵀ * Bᵀ) Pᵀ)
    P

/-- Definitional expansion of `stabLMI`. -/
lemma stabLMI_def [Fintype m] [DecidableEq n]
    (N : Matrix (n ⊕ n) (n ⊕ n) ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) (L : Matrix m n ℝ) (α β : ℝ) :
    stabLMI N B P L α β =
      fromBlocks
        (fromBlocks (P - β • (1 : Matrix n n ℝ)) 0 0 0 - α • N)
        (fromRows (B * L) P)
        (fromCols (Lᵀ * Bᵀ) Pᵀ)
        P := rfl

/-- Positive-homogeneity scaling of `stabLMI` in `(P, L, α, β)`. -/
theorem stabLMI_smul [Fintype m] [DecidableEq n]
    (N : Matrix (n ⊕ n) (n ⊕ n) ℝ) (B : Matrix n m ℝ)
    (P : Matrix n n ℝ) (L : Matrix m n ℝ) (α β c : ℝ) :
    stabLMI N B (c • P) (c • L) (c * α) (c * β) = c • stabLMI N B P L α β := by
  ext ((i | i) | i) ((j | j) | j) <;>
    simp [stabLMI_def, Matrix.mul_smul, smul_mul, mul_assoc]
  ring

/-- Symmetry of `stabLMI` when `N` and `P` are symmetric. -/
theorem stabLMI_isSymm [Fintype m] [DecidableEq n]
    {N : Matrix (n ⊕ n) (n ⊕ n) ℝ} (hN : N.IsSymm)
    (B : Matrix n m ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) (L : Matrix m n ℝ) (α β : ℝ) :
    (stabLMI N B P L α β).IsSymm := by
  rw [stabLMI_def, IsSymm, fromBlocks_transpose]
  have h11 : (fromBlocks (P - β • (1 : Matrix n n ℝ)) 0 0 0 - α • N).IsSymm := by
    refine IsSymm.sub ?_ (hN.smul α)
    rw [IsSymm, fromBlocks_transpose, transpose_zero, transpose_sub, hP.eq,
      transpose_smul, transpose_one]
  have h12 : (fromCols (Lᵀ * Bᵀ) Pᵀ)ᵀ = fromRows (B * L) P := by
    rw [transpose_fromCols, transpose_mul, transpose_transpose, transpose_transpose,
      transpose_transpose]
  have h21 : (fromRows (B * L) P)ᵀ = fromCols (Lᵀ * Bᵀ) Pᵀ := by
    rw [transpose_fromRows, transpose_mul]
  rw [h11.eq, h12, h21, hP.eq]

/-- **Schur-complement characterization of `stabLMI`**: for `P.PosDef`,
`stabLMI N B P L α β` is positive semidefinite if and only if with `K := L * P⁻¹`,
`[[P - β I - B K P Kᵀ Bᵀ, -B K P], [-P Kᵀ Bᵀ, -P]] - α N` is positive semidefinite. -/
theorem stabLMI_posSemidef_iff_schur [Fintype n] [Fintype m] [DecidableEq n]
    {N : Matrix (n ⊕ n) (n ⊕ n) ℝ} (B : Matrix n m ℝ)
    {P : Matrix n n ℝ} (hP : P.PosDef) (L : Matrix m n ℝ) (α β : ℝ) :
    (stabLMI N B P L α β).PosSemidef ↔
      (fromBlocks (P - β • (1 : Matrix n n ℝ) - B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ)
        (-(B * (L * P⁻¹) * P)) (-(P * (L * P⁻¹)ᵀ * Bᵀ)) (-P) - α • N).PosSemidef := by
  let _ : Invertible P := hP.isUnit.invertible
  have hPsym : P.IsSymm := hP.isHermitian.isSymm
  have hPsymInv : P⁻¹.IsSymm := hP.inv.isHermitian.isSymm
  have hBT : (fromRows (B * L) P)ᴴ = fromCols (Lᵀ * Bᵀ) Pᵀ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_fromRows, transpose_mul]
  rw [stabLMI_def, ← hBT]
  rw [Matrix.PosDef.fromBlocks₂₂ _ (fromRows (B * L) P) hP]
  have hmul : fromRows (B * L) P * P⁻¹ * (fromRows (B * L) P)ᴴ =
      fromBlocks (B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ) (B * (L * P⁻¹) * P)
        (P * (L * P⁻¹)ᵀ * Bᵀ) P := by
    have hK : L * P⁻¹ * P = L := by
      rw [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    have hKT : P * (L * P⁻¹)ᵀ * Bᵀ = Lᵀ * Bᵀ := by
      rw [transpose_mul, hPsymInv.eq, Matrix.mul_assoc, Matrix.mul_assoc P⁻¹ Lᵀ Bᵀ,
        ← Matrix.mul_assoc P P⁻¹, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    have hquad : B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ = B * L * P⁻¹ * (Lᵀ * Bᵀ) := by
      calc B * (L * P⁻¹) * P * (L * P⁻¹)ᵀ * Bᵀ
          = B * (L * P⁻¹ * P) * ((L * P⁻¹)ᵀ * Bᵀ) := by simp only [Matrix.mul_assoc]
        _ = B * L * (P⁻¹ * Lᵀ * Bᵀ) := by rw [hK, transpose_mul, hPsymInv.eq, Matrix.mul_assoc]
        _ = B * L * P⁻¹ * (Lᵀ * Bᵀ) := by simp only [Matrix.mul_assoc]
    rw [hquad, show B * (L * P⁻¹) * P = B * L by simp only [Matrix.mul_assoc, hK], hKT]
    rw [hBT, hPsym.eq, fromRows_mul, Matrix.mul_assoc, fromRows_mul_fromCols]
    have h12 : B * L * P⁻¹ * P = B * L := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    have h21 : P * (P⁻¹ * Lᵀ * Bᵀ) = Lᵀ * Bᵀ := by
      rw [Matrix.mul_assoc P⁻¹ Lᵀ Bᵀ, ← Matrix.mul_assoc P P⁻¹, Matrix.mul_inv_of_invertible,
        Matrix.one_mul]
    have h22 : P * (P⁻¹ * P) = P := by
      rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    simp only [Matrix.mul_assoc] at h12 h21 h22 ⊢
    rw [h12, h21, h22]
  rw [hmul]
  refine iff_of_eq (congrArg Matrix.PosSemidef ?_)
  ext (i | i) (j | j) <;> simp [sub_eq_add_neg] <;> ring

end QuadStab

/-! ### Finite-horizon trajectories and networked block-diagonal inputs -/

section Trajectories

variable {n m : Type*}

/-- Pack state vectors `x 1, ..., x T` into `Matrix n (Fin T) ℝ`. -/
@[expose]
def trajPlus {T : ℕ} (x : Fin (T + 1) → n → ℝ) : Matrix n (Fin T) ℝ :=
  Matrix.of fun i t ↦ x t.succ i

/-- Pack state vectors `x 0, ..., x (T - 1)` into `Matrix n (Fin T) ℝ`. -/
@[expose]
def trajMinus {T : ℕ} (x : Fin (T + 1) → n → ℝ) : Matrix n (Fin T) ℝ :=
  Matrix.of fun i t ↦ x t.castSucc i

/-- Pack input vectors `u 0, ..., u (T - 1)` into `Matrix m (Fin T) ℝ`. -/
@[expose]
def inputMinus {T : ℕ} (u : Fin T → m → ℝ) : Matrix m (Fin T) ℝ :=
  Matrix.of fun i t ↦ u t i

/-- Pack noise vectors `w 0, ..., w (T - 1)` into `Matrix n (Fin T) ℝ`. -/
@[expose]
def noiseMinus {T : ℕ} (w : Fin T → n → ℝ) : Matrix n (Fin T) ℝ :=
  Matrix.of fun i t ↦ w t i

@[simp, grind =]
lemma trajPlus_apply {T : ℕ} (x : Fin (T + 1) → n → ℝ) (i : n) (t : Fin T) :
    trajPlus x i t = x t.succ i := rfl

@[simp, grind =]
lemma trajMinus_apply {T : ℕ} (x : Fin (T + 1) → n → ℝ) (i : n) (t : Fin T) :
    trajMinus x i t = x t.castSucc i := rfl

@[simp, grind =]
lemma inputMinus_apply {T : ℕ} (u : Fin T → m → ℝ) (i : m) (t : Fin T) :
    inputMinus u i t = u t i := rfl

@[simp, grind =]
lemma noiseMinus_apply {T : ℕ} (w : Fin T → n → ℝ) (i : n) (t : Fin T) :
    noiseMinus w i t = w t i := rfl

/-- If `x(t+1) = A_s x(t) + B u(t) + w(t)` for all `t`, then
`W_minus = X_plus - A_s X_minus - B U_minus`. -/
theorem noiseMinus_eq_sub [Fintype n] [Fintype m] {T : ℕ}
    (A_s : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : Fin (T + 1) → n → ℝ) (u : Fin T → m → ℝ) (w : Fin T → n → ℝ)
    (hstep : ∀ t : Fin T, x t.succ = A_s *ᵥ x t.castSucc + B *ᵥ u t + w t) :
    noiseMinus w = trajPlus x - A_s * trajMinus x - B * inputMinus u := by
  ext i t
  have hi := congrFun (hstep t) i
  simp only [Pi.add_apply, mulVec, dotProduct] at hi
  simp only [noiseMinus_apply, Matrix.sub_apply, trajPlus_apply, Matrix.mul_apply,
    trajMinus_apply, inputMinus_apply, hi]
  ring

/-- Any system matrix `A_s` generating a trajectory with noise satisfying `Φ` belongs to
`consistentMatrices Φ B (trajPlus x) (trajMinus x) (inputMinus u)`. -/
theorem mem_consistentMatrices_of_traj [Fintype n] [Fintype m] [DecidableEq n] {T : ℕ}
    {Φ : Matrix (n ⊕ Fin T) (n ⊕ Fin T) ℝ} (A_s : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : Fin (T + 1) → n → ℝ) (u : Fin T → m → ℝ) (w : Fin T → n → ℝ)
    (hstep : ∀ t : Fin T, x t.succ = A_s *ᵥ x t.castSucc + B *ᵥ u t + w t)
    (hnoise : satisfiesNoiseModel Φ (noiseMinus w)) :
    A_s ∈ consistentMatrices Φ B (trajPlus x) (trajMinus x) (inputMinus u) := by
  rw [mem_consistentMatrices_iff, ← noiseMinus_eq_sub A_s B x u w hstep]
  exact hnoise

/-- Block-diagonal input matrix `B = blockdiag(B₁, ..., B_r)` for a heterogeneous networked system
of `r` agents with subsystem dimensions `n_i, m_i`. -/
@[expose]
def networkInputMatrix {r : ℕ} {ni mi : Fin r → ℕ}
    (B : ∀ i : Fin r, Matrix (Fin (ni i)) (Fin (mi i)) ℝ) :
    Matrix ((i : Fin r) × Fin (ni i)) ((i : Fin r) × Fin (mi i)) ℝ :=
  Matrix.blockDiagonal' B

/-- Definitional expansion of `networkInputMatrix`. -/
lemma networkInputMatrix_def {r : ℕ} {ni mi : Fin r → ℕ}
    (B : ∀ i : Fin r, Matrix (Fin (ni i)) (Fin (mi i)) ℝ) :
    networkInputMatrix B = Matrix.blockDiagonal' B := rfl

@[simp, grind =]
lemma networkInputMatrix_apply_eq {r : ℕ} {ni mi : Fin r → ℕ}
    (B : ∀ i : Fin r, Matrix (Fin (ni i)) (Fin (mi i)) ℝ)
    (i : Fin r) (a : Fin (ni i)) (b : Fin (mi i)) :
    networkInputMatrix B ⟨i, a⟩ ⟨i, b⟩ = B i a b :=
  Matrix.blockDiagonal'_apply_eq B i a b

@[simp, grind =]
lemma networkInputMatrix_apply_ne {r : ℕ} {ni mi : Fin r → ℕ}
    (B : ∀ i : Fin r, Matrix (Fin (ni i)) (Fin (mi i)) ℝ)
    {i j : Fin r} (a : Fin (ni i)) (b : Fin (mi j)) (hij : i ≠ j) :
    networkInputMatrix B ⟨i, a⟩ ⟨j, b⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne B a b hij

/-- Closed-loop networked state feedback `u_i = ∑ j, K_{ij} x_j` for a partitioned feedback
matrix `K`. -/
theorem networkFeedback_apply {r : ℕ} {ni mi : Fin r → ℕ}
    (K : Matrix ((i : Fin r) × Fin (mi i)) ((j : Fin r) × Fin (ni j)) ℝ)
    (x : ((j : Fin r) × Fin (ni j)) → ℝ) (i : Fin r) (a : Fin (mi i)) :
    (K *ᵥ x) ⟨i, a⟩ =
      ∑ j : Fin r, ((Matrix.of fun b c ↦ K ⟨i, b⟩ ⟨j, c⟩) *ᵥ fun c ↦ x ⟨j, c⟩) a := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Matrix.of_apply]

end Trajectories

end Papers.arxiv_2207_14770
