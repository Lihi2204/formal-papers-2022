module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Shenyu Liu, Sonia Martinez,
   Jorge Cortes, "Using data informativity for online stabilization of unknown switched linear
   systems", arXiv:2207.14767, https://arxiv.org/abs/2207.14767. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SProcedure
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Data Informativity for Uniform Stabilization

This module formalizes the initialization-phase data informativity theory of Section 3.1
(`\label{subsec:initialization}`) of Eising, Liu, Martínez, and Cortés (`arXiv:2207.14767v2`).

Given finite-horizon noiseless trajectory measurements $X \in \mathbb{R}^{n \times (T+1)}$ and
$U_- \in \mathbb{R}^{m \times T}$, we define the state slices $X_-$ and $X_+$, the consistent
system set $\Sigma(U_-, X)$, non-strict and strict data informativity for uniform stabilization
with decay rate $\lambda$, the one-step Lyapunov decay inequality, the block linear matrix
inequality (LMI) `\label{eqn:common_K_LMI}`, both directions of `\label{thm:common_K}` for strict
informativity, a controllable 1D sharpness counterexample showing that the converse fails for
non-strict informativity, and the multi-mode initialization hypothesis `\label{ass:ass_on_data-I}`.

## Main declarations

- `Papers.arxiv_2207_14767.trajXMinus`, `Papers.arxiv_2207_14767.trajXPlus`: state trajectory
  slices $X_-$ and $X_+$.
- `Papers.arxiv_2207_14767.consistentSystems`,
  `Papers.arxiv_2207_14767.mem_consistentSystems_traj_iff`: consistent linear systems
  $\Sigma(U_-, X)$ and trajectory column characterization.
- `Papers.arxiv_2207_14767.IsInformativeForUniformStabilization`,
  `Papers.arxiv_2207_14767.IsStrictlyInformativeForUniformStabilization`,
  `Papers.arxiv_2207_14767.IsStrictlyInformativeForUniformStabilization.to_nonStrict`: non-strict
  and strict data informativity for uniform stabilization with decay rate $\lambda$.
- `Papers.arxiv_2207_14767.uniformStabilization_decay`: one-step quadratic Lyapunov decay
  inequality.
- `Papers.arxiv_2207_14767.commonKLMI`: block LMI on `((Fin n ⊕ Fin n ⊕ Fin m) ⊕ Fin n)`.
- `Papers.arxiv_2207_14767.isStrictlyInformative_of_commonKLMI`,
  `Papers.arxiv_2207_14767.isInformative_of_commonKLMI`,
  `Papers.arxiv_2207_14767.exists_commonKLMI_of_isStrictlyInformative`,
  `Papers.arxiv_2207_14767.isStrictlyInformative_iff_exists_commonKLMI`: sufficiency, necessity
  under `0 < lam` and nonempty consistent set, and exact equivalence for strict stabilization.
- `Papers.arxiv_2207_14767.isInformative_not_exists_commonKLMI_counterexample`: 1D controllable
  counterexample showing non-strict informativity does not imply feasibility of `commonKLMI`.
- `Papers.arxiv_2207_14767.IsModeDataInformative`,
  `Papers.arxiv_2207_14767.IsModeDataInformative.exists_gains`: multi-mode uniform stabilization
  data assumption and gain/certificate extraction.
- `Papers.arxiv_2207_14767.exists_commonKLMI_witness_fin_two`: concrete nontrivial `Fin 2` witness
  with unidentifiable dynamics.

## Source correspondence

- Section 3.1 ($X_-$, $X_+$, $\Sigma(U_-, X)$): `Papers.arxiv_2207_14767.trajXMinus`,
  `Papers.arxiv_2207_14767.trajXPlus`, `Papers.arxiv_2207_14767.consistentSystems`,
  `Papers.arxiv_2207_14767.mem_consistentSystems_traj_iff`.
- Definition 3.1 (`\label{def:informativity for uniform stabilization}`,
  `\label{eqn:informativity for uniform stabilization}`):
  `Papers.arxiv_2207_14767.IsInformativeForUniformStabilization`,
  `Papers.arxiv_2207_14767.IsStrictlyInformativeForUniformStabilization`,
  `Papers.arxiv_2207_14767.IsStrictlyInformativeForUniformStabilization.to_nonStrict`.
- `\label{eq:decay-rate}`: `Papers.arxiv_2207_14767.uniformStabilization_decay`.
- `\label{eqn:common_K_LMI}`: `Papers.arxiv_2207_14767.commonKLMI`.
- Theorem 3.2 (`\label{thm:common_K}`):
  `Papers.arxiv_2207_14767.isStrictlyInformative_of_commonKLMI`,
  `Papers.arxiv_2207_14767.isInformative_of_commonKLMI`,
  `Papers.arxiv_2207_14767.exists_commonKLMI_of_isStrictlyInformative`,
  `Papers.arxiv_2207_14767.isStrictlyInformative_iff_exists_commonKLMI`,
  `Papers.arxiv_2207_14767.isInformative_not_exists_commonKLMI_counterexample`.
- Assumption 1 (`\label{ass:ass_on_data-I}`): `Papers.arxiv_2207_14767.IsModeDataInformative`,
  `Papers.arxiv_2207_14767.IsModeDataInformative.exists_gains`.

## Formalization notes

In `arXiv:2207.14767v2`, Theorem 3.2 (`\label{thm:common_K}`) states an equivalence between the
non-strict uniform stabilization inequality `(A + B * K)ᵀ * P * (A + B * K) ≤ lam • P`
(`\label{eqn:informativity for uniform stabilization}`) and feasibility of the non-strict LMI
`0 ≤ commonKLMI X_plus X_minus U_minus lam Q L` (`\label{eqn:common_K_LMI}` with `Q.PosDef`).
While feasibility of `commonKLMI` with `0 < lam` unconditionally implies strict informativity
(`(lam • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef`), and strict informativity together with
`(consistentSystems X_plus X_minus U_minus).Nonempty` is equivalent to feasibility of `commonKLMI`,
the converse fails for non-strict informativity:
`isInformative_not_exists_commonKLMI_counterexample` exhibits a
controllable 1D system (`lam = 1 / 4 ∈ Set.Ioo 0 1`, nonempty consistent set) that is
non-strictly informative yet admits no `Q.PosDef` and `L` satisfying `0 ≤ commonKLMI`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2207_14767

/-! ### Trajectory Slices and Consistent Systems -/

section Definitions

/-- State trajectory slice `X_- = [x(0) ⋯ x(T - 1)]` extracted from
`X : Matrix (Fin n) (Fin (T + 1)) ℝ`. -/
def trajXMinus {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i j ↦ X i j.castSucc

/-- Definitional expansion of `Papers.«arxiv-2207.14767».trajXMinus`. -/
lemma trajXMinus_def {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    trajXMinus X = Matrix.of fun i j ↦ X i j.castSucc := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2207.14767».trajXMinus`. -/
@[simp, grind =]
lemma trajXMinus_apply {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (i : Fin n) (j : Fin T) :
    trajXMinus X i j = X i j.castSucc := rfl

/-- Shifted state trajectory slice `X_+ = [x(1) ⋯ x(T)]` extracted from
`X : Matrix (Fin n) (Fin (T + 1)) ℝ`. -/
def trajXPlus {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) : Matrix (Fin n) (Fin T) ℝ :=
  Matrix.of fun i j ↦ X i j.succ

/-- Definitional expansion of `Papers.«arxiv-2207.14767».trajXPlus`. -/
lemma trajXPlus_def {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) :
    trajXPlus X = Matrix.of fun i j ↦ X i j.succ := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2207.14767».trajXPlus`. -/
@[simp, grind =]
lemma trajXPlus_apply {n T : ℕ} (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (i : Fin n) (j : Fin T) :
    trajXPlus X i j = X i j.succ := rfl

/-- The set of matrix pairs `(A, B)` consistent with the data `(X_plus, X_minus, U_minus)`:
`X_plus = A * X_minus + B * U_minus`. -/
def consistentSystems {n m T : ℕ} (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ)
    (U_minus : Matrix (Fin m) (Fin T) ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin m) ℝ) :=
  {P | X_plus = P.1 * X_minus + P.2 * U_minus}

/-- Definitional expansion of `Papers.«arxiv-2207.14767».consistentSystems`. -/
lemma consistentSystems_def {n m T : ℕ} (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ)
    (U_minus : Matrix (Fin m) (Fin T) ℝ) :
    consistentSystems X_plus X_minus U_minus = {P | X_plus = P.1 * X_minus + P.2 * U_minus} :=
  rfl

/-- Membership characterization for `Papers.«arxiv-2207.14767».consistentSystems`. -/
@[simp, grind =]
lemma mem_consistentSystems_iff {n m T : ℕ} {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ}
    {U_minus : Matrix (Fin m) (Fin T) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ consistentSystems X_plus X_minus U_minus ↔ X_plus = A * X_minus + B * U_minus :=
  Iff.rfl

/-- Consistency of `(A, B)` with sliced trajectory data `(trajXPlus X, trajXMinus X, U_minus)`
is equivalent to columnwise transition consistency `X.col j.succ = A *ᵥ X.col j.castSucc +
B *ᵥ U_minus.col j`. -/
theorem mem_consistentSystems_traj_iff {n m T : ℕ} {X : Matrix (Fin n) (Fin (T + 1)) ℝ}
    {U_minus : Matrix (Fin m) (Fin T) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ consistentSystems (trajXPlus X) (trajXMinus X) U_minus ↔
      ∀ j : Fin T, X.col j.succ = A *ᵥ X.col j.castSucc + B *ᵥ U_minus.col j := by
  rw [mem_consistentSystems_iff]
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · ext i
    simpa [Matrix.mul_apply, mulVec, dotProduct, trajXPlus, trajXMinus] using congrFun₂ h i j
  · ext i j
    simpa [Matrix.mul_apply, mulVec, dotProduct, trajXPlus, trajXMinus] using congrFun (h j) i

/-- Data `(X_plus, X_minus, U_minus)` is informative for uniform stabilization by state feedback
with decay rate `lam` if there exist a gain `K` and a positive definite matrix `P` such that
`(A + B * K)ᵀ * P * (A + B * K) ≤ lam • P` for all consistent pairs `(A, B)`. -/
def IsInformativeForUniformStabilization {n m T : ℕ} (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ)
    (U_minus : Matrix (Fin m) (Fin T) ℝ) (lam : ℝ) : Prop :=
  ∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
    P.PosDef ∧
      ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
        (A + B * K)ᵀ * P * (A + B * K) ≤ lam • P

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsInformativeForUniformStabilization`. -/
lemma isInformativeForUniformStabilization_def {n m T : ℕ}
    (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ) (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (lam : ℝ) :
    IsInformativeForUniformStabilization X_plus X_minus U_minus lam =
      (∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef ∧
          ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
            (A + B * K)ᵀ * P * (A + B * K) ≤ lam • P) :=
  rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsInformativeForUniformStabilization`. -/
@[simp, grind =]
lemma isInformativeForUniformStabilization_iff {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {lam : ℝ} :
    IsInformativeForUniformStabilization X_plus X_minus U_minus lam ↔
      ∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef ∧
          ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
            (A + B * K)ᵀ * P * (A + B * K) ≤ lam • P :=
  Iff.rfl

/-- Strict data informativity for uniform stabilization with decay rate `lam`: there exist `K`
and positive definite `P` such that `lam • P - (A + B * K)ᵀ * P * (A + B * K)` is positive
definite for every consistent pair `(A, B)`. -/
def IsStrictlyInformativeForUniformStabilization {n m T : ℕ}
    (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ) (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (lam : ℝ) : Prop :=
  ∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
    P.PosDef ∧
      ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
        (lam • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef

/-- Definitional expansion of
`Papers.«arxiv-2207.14767».IsStrictlyInformativeForUniformStabilization`. -/
lemma isStrictlyInformativeForUniformStabilization_def {n m T : ℕ}
    (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ) (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (lam : ℝ) :
    IsStrictlyInformativeForUniformStabilization X_plus X_minus U_minus lam =
      (∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef ∧
          ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
            (lam • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef) :=
  rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsStrictlyInformativeForUniformStabilization`. -/
@[simp, grind =]
lemma isStrictlyInformativeForUniformStabilization_iff {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {lam : ℝ} :
    IsStrictlyInformativeForUniformStabilization X_plus X_minus U_minus lam ↔
      ∃ (K : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef ∧
          ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
            (lam • P - (A + B * K)ᵀ * P * (A + B * K)).PosDef :=
  Iff.rfl

/-- Strict informativity for uniform stabilization implies non-strict informativity for uniform
stabilization. -/
theorem IsStrictlyInformativeForUniformStabilization.to_nonStrict {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {lam : ℝ} (h : IsStrictlyInformativeForUniformStabilization X_plus X_minus U_minus lam) :
    IsInformativeForUniformStabilization X_plus X_minus U_minus lam := by
  obtain ⟨K, P, hP, hstrict⟩ := h
  exact ⟨K, P, hP, fun A B hAB ↦ Matrix.le_iff.mpr (hstrict A B hAB).posSemidef⟩

/-- One-step quadratic Lyapunov decay under closed-loop state feedback `u = K *ᵥ x` when
`(A + B * K)ᵀ * P * (A + B * K) ≤ lam • P`. -/
theorem uniformStabilization_decay {n m : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ} {lam : ℝ}
    (h : (A + B * K)ᵀ * P * (A + B * K) ≤ lam • P) (x : Fin n → ℝ) :
    (A *ᵥ x + B *ᵥ (K *ᵥ x)) ⬝ᵥ P *ᵥ (A *ᵥ x + B *ᵥ (K *ᵥ x)) ≤ lam * (x ⬝ᵥ P *ᵥ x) := by
  have hcl : A *ᵥ x + B *ᵥ (K *ᵥ x) = (A + B * K) *ᵥ x := by
    rw [add_mulVec, mulVec_mulVec]
  have hquad :
      ((A + B * K) *ᵥ x) ⬝ᵥ P *ᵥ ((A + B * K) *ᵥ x) =
        x ⬝ᵥ ((A + B * K)ᵀ * P * (A + B * K)) *ᵥ x := by
    nth_rw 1 [← vecMul_transpose]
    rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hnonneg :
      0 ≤ x ⬝ᵥ (lam • P - (A + B * K)ᵀ * P * (A + B * K)) *ᵥ x := by
    simpa only [star_trivial] using (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hnonneg
  rw [hcl, hquad]
  linarith

end Definitions

/-! ### Block LMI Formulation and Equivalence -/

section CommonKLMI

/-- Block linear matrix inequality characterization of uniform stabilization from data:
`fromBlocks (fromBlocks (lam • Q) 0 0 0) (fromRows 0 (fromRows Q L)) (fromCols 0 (fromCols Q Lᵀ)) Q
+ fromBlocks (W * Wᵀ) 0 0 0` on `((Fin n ⊕ Fin n ⊕ Fin m) ⊕ Fin n)`, where
`W = fromRows X_plus (fromRows (-X_minus) (-U_minus))`. -/
def commonKLMI {n m T : ℕ} (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ)
    (U_minus : Matrix (Fin m) (Fin T) ℝ) (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin n) ℝ) :
    Matrix ((Fin n ⊕ Fin n ⊕ Fin m) ⊕ Fin n) ((Fin n ⊕ Fin n ⊕ Fin m) ⊕ Fin n) ℝ :=
  let W : Matrix (Fin n ⊕ Fin n ⊕ Fin m) (Fin T) ℝ :=
    fromRows X_plus (fromRows (-X_minus) (-U_minus))
  fromBlocks (fromBlocks (lam • Q) 0 0 0) (fromRows 0 (fromRows Q L))
      (fromCols 0 (fromCols Q Lᵀ)) Q +
    fromBlocks (W * Wᵀ) 0 0 0

/-- Definitional expansion of `Papers.«arxiv-2207.14767».commonKLMI`. -/
lemma commonKLMI_def {n m T : ℕ} (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ)
    (U_minus : Matrix (Fin m) (Fin T) ℝ) (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin n) ℝ) :
    commonKLMI X_plus X_minus U_minus lam Q L =
      fromBlocks (fromBlocks (lam • Q) 0 0 0) (fromRows 0 (fromRows Q L))
          (fromCols 0 (fromCols Q Lᵀ)) Q +
        fromBlocks
          (fromRows X_plus (fromRows (-X_minus) (-U_minus)) *
            (fromRows X_plus (fromRows (-X_minus) (-U_minus)))ᵀ)
          0 0 0 :=
  rfl

/-- Lower-right diagonal block entry of `Papers.«arxiv-2207.14767».commonKLMI`. -/
@[simp, grind =]
lemma commonKLMI_inr_inr {n m T : ℕ} (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ)
    (U_minus : Matrix (Fin m) (Fin T) ℝ) (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    commonKLMI X_plus X_minus U_minus lam Q L (Sum.inr i) (Sum.inr j) = Q i j := by
  simp [commonKLMI_def]

/-- `Papers.«arxiv-2207.14767».commonKLMI` is symmetric if and only if `Q` is symmetric. -/
@[simp, grind =]
lemma commonKLMI_isSymm_iff {n m T : ℕ} {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ}
    {U_minus : Matrix (Fin m) (Fin T) ℝ} {lam : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {L : Matrix (Fin m) (Fin n) ℝ} :
    (commonKLMI X_plus X_minus U_minus lam Q L).IsSymm ↔ Q.IsSymm := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun hQ ↦ ?_⟩
  · simpa using h.apply (Sum.inr i) (Sum.inr j)
  · rw [commonKLMI_def]
    refine IsSymm.add ?_ ?_
    · ext ((i | (i | i)) | i) ((j | (j | j)) | j) <;> simp [hQ.apply]
    · have hW :
          (fromRows X_plus (fromRows (-X_minus) (-U_minus)) *
            (fromRows X_plus (fromRows (-X_minus) (-U_minus)))ᵀ).IsSymm := by
        rw [← isHermitian_iff_isSymm, ← conjTranspose_eq_transpose_of_trivial]
        exact isHermitian_mul_conjTranspose_self _
      ext (i | i) (j | j)
      · exact hW.apply i j
      · simp
      · simp
      · simp

private def dataStack {n m T : ℕ} (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ)
    (U_minus : Matrix (Fin m) (Fin T) ℝ) : Matrix (Fin n ⊕ Fin n ⊕ Fin m) (Fin T) ℝ :=
  fromRows X_plus (fromRows (-X_minus) (-U_minus))

private def schurCore {n m : ℕ} (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n ⊕ Fin m) (Fin n ⊕ Fin n ⊕ Fin m) ℝ :=
  fromBlocks (lam • Q) 0 0 (-((fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K) * Q *
    (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ))

private lemma isHermitian_mul_conjTranspose_self_of_isHermitian {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) :
    (A * Q * Aᴴ).IsHermitian := by
  rw [isHermitian_iff_isSymm, IsSymm, transpose_mul, transpose_mul,
    conjTranspose_eq_transpose_of_trivial, transpose_transpose,
    (isHermitian_iff_isSymm.mp hQ).eq, Matrix.mul_assoc]

private lemma isSymm_schurCore {n m : ℕ} (lam : ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (K : Matrix (Fin m) (Fin n) ℝ) : (schurCore lam Q K).IsSymm := by
  have hsub₀ :
      ((fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K) * Q *
        (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ).IsSymm := by
    rw [← isHermitian_iff_isSymm, ← conjTranspose_eq_transpose_of_trivial]
    exact isHermitian_mul_conjTranspose_self_of_isHermitian (isHermitian_iff_isSymm.mpr hQ)
  have hsub :
      (-((fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K) * Q *
        (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ)).IsSymm := hsub₀.neg
  rw [schurCore]
  ext (i | i) (j | j)
  · exact hQ.apply i j |> fun h ↦ by simp [h]
  · simp
  · simp
  · exact hsub.apply i j

private lemma commonKLMI_nonneg_iff_schur {n m T : ℕ}
    (X_plus X_minus : Matrix (Fin n) (Fin T) ℝ) (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (lam : ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (L : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ commonKLMI X_plus X_minus U_minus lam Q L ↔
      (schurCore lam Q (L * Q⁻¹) +
        dataStack X_plus X_minus U_minus * (dataStack X_plus X_minus U_minus)ᵀ).PosSemidef := by
  let _ : Invertible Q := hQ.isUnit.invertible
  let B : Matrix (Fin n ⊕ Fin n ⊕ Fin m) (Fin n) ℝ := fromRows 0 (fromRows Q L)
  let W := dataStack X_plus X_minus U_minus
  have hQsym : Qᵀ = Q := (isHermitian_iff_isSymm.mp hQ.isHermitian).eq
  have hBH : Bᴴ = fromCols 0 (fromCols Q Lᵀ) := by
    rw [conjTranspose_eq_transpose_of_trivial]
    simp [B, transpose_fromRows, hQsym]
  have hLMI :
      commonKLMI X_plus X_minus U_minus lam Q L =
        fromBlocks (fromBlocks (lam • Q) 0 0 0 + W * Wᵀ) B Bᴴ Q := by
    rw [commonKLMI_def, hBH]
    change fromBlocks (fromBlocks (lam • Q) 0 0 0) B (fromCols 0 (fromCols Q Lᵀ)) Q +
        fromBlocks (W * Wᵀ) 0 0 0 =
      fromBlocks (fromBlocks (lam • Q) 0 0 0 + W * Wᵀ) B (fromCols 0 (fromCols Q Lᵀ)) Q
    rw [fromBlocks_add, add_zero, add_zero, add_zero]
  rw [Matrix.nonneg_iff_posSemidef, hLMI, hQ.fromBlocks₂₂ _ B]
  have hBmul :
      B * Q⁻¹ * Bᴴ =
        fromBlocks 0 0 0 ((fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (L * Q⁻¹)) * Q *
          (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (L * Q⁻¹))ᵀ) := by
    have hBQ : B * Q⁻¹ = fromRows 0 (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (L * Q⁻¹)) := by
      simp only [B, fromRows_mul, Matrix.zero_mul, Matrix.mul_inv_of_invertible]
    have hQinvT : (Q⁻¹)ᵀ = Q⁻¹ := (isHermitian_iff_isSymm.mp hQ.inv.isHermitian).eq
    have hQRT : Q * (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (L * Q⁻¹))ᵀ = fromCols Q Lᵀ := by
      rw [transpose_fromRows, transpose_one, transpose_mul, hQinvT, mul_fromCols, Matrix.mul_one,
        ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
    rw [hBQ, hBH, fromRows_mul_fromCols]
    simp only [Matrix.zero_mul, Matrix.mul_zero]
    congr 1
    rw [Matrix.mul_assoc (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (L * Q⁻¹)), hQRT,
      fromRows_mul_fromCols]
  have hsub :
      fromBlocks (lam • Q) 0 0 0 + W * Wᵀ - B * Q⁻¹ * Bᴴ =
        schurCore lam Q (L * Q⁻¹) + W * Wᵀ := by
    rw [hBmul, add_sub_right_comm, schurCore]
    congr 1
    simp only [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, add_zero, zero_add]
  rw [hsub]

private lemma posDef_sub_transpose_mul_inv_iff {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (F : Matrix (Fin n) (Fin n) ℝ) :
    (lam • Q - F * Q * Fᵀ).PosDef ↔ (lam • Q⁻¹ - Fᵀ * Q⁻¹ * F).PosDef := by
  let P : Matrix (Fin n) (Fin n) ℝ := Q⁻¹
  have hP : P.PosDef := hQ.inv
  let _ : Invertible Q := hQ.isUnit.invertible
  have hPQ : P⁻¹ = Q := Matrix.inv_inv_of_invertible Q
  have h1 := Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ (-(lam • Q)) (-F) hP
  have h2 := Matrix.neg_fromBlocks_posDef_iff_of_posDef₁₁ (hQ.smul hlam) (-F) (-P)
  have hR1 : -(-(lam • Q) + (-F) * P⁻¹ * (-F)ᵀ) = lam • Q - F * Q * Fᵀ := by
    simp only [hPQ, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, sub_eq_add_neg]
    abel
  have hlamQinv : (lam • Q)⁻¹ = lam⁻¹ • P := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul,
      Matrix.mul_inv_of_invertible]
  have hR2 : -(-P + (-F)ᵀ * (lam • Q)⁻¹ * (-F)) = lam⁻¹ • (lam • P - Fᵀ * P * F) := by
    simp only [hlamQinv, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [Matrix.mul_smul, Matrix.smul_mul, neg_add, neg_neg, smul_sub, smul_smul,
      inv_mul_cancel₀ hlam.ne', one_smul, ← sub_eq_add_neg]
  rw [hR1] at h1
  rw [hR2] at h2
  have hsmul : (lam⁻¹ • (lam • P - Fᵀ * P * F)).PosDef ↔ (lam • P - Fᵀ * P * F).PosDef :=
    ⟨fun h ↦ by simpa [smul_smul, mul_inv_cancel₀ hlam.ne'] using h.smul hlam,
      fun h ↦ h.smul (inv_pos.mpr hlam)⟩
  exact h1.symm.trans (h2.trans hsmul)

private lemma consistent_test_row_mul_dataStack {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hAB : (A, B) ∈ consistentSystems X_plus X_minus U_minus) :
    fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (fromCols A B) *
        dataStack X_plus X_minus U_minus = 0 := by
  rw [mem_consistentSystems_iff] at hAB
  rw [dataStack, fromCols_mul_fromRows, Matrix.one_mul, fromCols_mul_fromRows,
    Matrix.mul_neg, Matrix.mul_neg, ← neg_add, hAB, add_neg_cancel]

private lemma consistent_test_row_mul_schurCore {n m : ℕ} (lam : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    let R := fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (fromCols A B)
    R * schurCore lam Q K * Rᵀ = lam • Q - (A + B * K) * Q * (A + B * K)ᵀ := by
  intro R
  have hRT : Rᵀ = fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (fromCols A B)ᵀ := by
    dsimp [R]
    rw [transpose_fromCols, transpose_one]
  have hABK : fromCols A B * fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K = A + B * K := by
    rw [fromCols_mul_fromRows, Matrix.mul_one]
  rw [hRT, schurCore]
  dsimp [R]
  rw [fromCols_mul_fromBlocks, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_zero,
    zero_add, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
    ← sub_eq_add_neg]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fromCols A B), hABK]
  have hT : (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ * (fromCols A B)ᵀ = (A + B * K)ᵀ := by
    rw [← transpose_mul, hABK]
  simp only [← Matrix.mul_assoc, hT]

/-- Sufficiency direction: if `0 < lam`, `Q.PosDef`, and
`0 ≤ commonKLMI X_plus X_minus U_minus lam Q L`, then `P := Q⁻¹` is positive definite and
`K := L * Q⁻¹` strictly stabilizes every system in `consistentSystems X_plus X_minus U_minus`
with decay rate `lam`. -/
theorem isStrictlyInformative_of_commonKLMI {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {lam : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}
    (hlam : 0 < lam) (hQ : Q.PosDef) (hLMI : 0 ≤ commonKLMI X_plus X_minus U_minus lam Q L) :
    Q⁻¹.PosDef ∧
      ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
        (lam • Q⁻¹ - (A + B * (L * Q⁻¹))ᵀ * Q⁻¹ * (A + B * (L * Q⁻¹))).PosDef := by
  refine ⟨hQ.inv, fun A B hAB ↦ ?_⟩
  let K : Matrix (Fin m) (Fin n) ℝ := L * Q⁻¹
  let W := dataStack X_plus X_minus U_minus
  let S := schurCore lam Q K + W * Wᵀ
  have hS : S.PosSemidef := (commonKLMI_nonneg_iff_schur X_plus X_minus U_minus lam hQ L).mp hLMI
  let R : Matrix (Fin n) (Fin n ⊕ Fin n ⊕ Fin m) ℝ :=
    fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (fromCols A B)
  have hRW : R * W = 0 := consistent_test_row_mul_dataStack hAB
  have hconj : R * S * Rᵀ = lam • Q - (A + B * K) * Q * (A + B * K)ᵀ := by
    calc R * (schurCore lam Q K + W * Wᵀ) * Rᵀ
        = R * schurCore lam Q K * Rᵀ + (R * W) * (R * W)ᵀ := by
            rw [Matrix.mul_add, Matrix.add_mul, transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = lam • Q - (A + B * K) * Q * (A + B * K)ᵀ := by
            rw [hRW, Matrix.zero_mul, add_zero, consistent_test_row_mul_schurCore]
  have hpsd : (lam • Q - (A + B * K) * Q * (A + B * K)ᵀ).PosSemidef := by
    rw [← hconj]
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same R
  have hposQ : (lam • Q - (A + B * K) * Q * (A + B * K)ᵀ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
    have hnonneg : 0 ≤ x ⬝ᵥ (lam • Q - (A + B * K) * Q * (A + B * K)ᵀ) *ᵥ x := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
    refine lt_of_le_of_ne hnonneg fun hzero ↦ hx ?_
    let z : Fin n ⊕ Fin n ⊕ Fin m → ℝ := Rᵀ *ᵥ x
    have hz_quad : star z ⬝ᵥ S *ᵥ z = 0 := by
      have hquad : z ⬝ᵥ S *ᵥ z = x ⬝ᵥ (R * S * Rᵀ) *ᵥ x := by
        dsimp [z]
        nth_rw 1 [← vecMul_transpose]
        rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, transpose_transpose]
      simp only [star_trivial] at hzero ⊢
      rw [hquad, hconj, hzero]
    have hSz : S *ᵥ z = 0 := hS.dotProduct_mulVec_zero_iff.mp hz_quad
    have hWz : (W * Wᵀ) *ᵥ z = 0 := by
      have hWTz : Wᵀ *ᵥ z = 0 := by
        rw [show z = Rᵀ *ᵥ x from rfl, mulVec_mulVec, ← transpose_mul, hRW, transpose_zero,
          zero_mulVec]
      rw [← mulVec_mulVec, hWTz, mulVec_zero]
    have hMz : schurCore lam Q K *ᵥ z = 0 := by
      have hsum : schurCore lam Q K *ᵥ z + (W * Wᵀ) *ᵥ z = 0 := by
        simpa only [S, add_mulVec] using hSz
      rwa [hWz, add_zero] at hsum
    have htop : (lam • Q) *ᵥ (z ∘ Sum.inl) = 0 := by
      have hsplit : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) :=
        (Sum.elim_comp_inl_inr z).symm
      rw [schurCore] at hMz
      nth_rw 1 [hsplit] at hMz
      rw [fromBlocks_mulVec, zero_mulVec, add_zero] at hMz
      exact funext fun i ↦ by simpa using congrFun hMz (Sum.inl i)
    have hzx : z ∘ Sum.inl = x := by
      have hRT : Rᵀ = fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (fromCols A B)ᵀ := by
        rw [show R = fromCols (1 : Matrix (Fin n) (Fin n) ℝ) (fromCols A B) from rfl,
          transpose_fromCols, transpose_one]
      ext i
      simp [z, hRT, fromRows_mulVec]
    rw [hzx] at htop
    exact (hQ.smul hlam).mulVec_injective (by simpa only [mulVec_zero] using htop)
  exact (posDef_sub_transpose_mul_inv_iff hlam hQ (A + B * K)).mp hposQ

private lemma exists_pos_quad_lower_bound {q : Type*} [Fintype q]
    (U : Submodule ℝ (EuclideanSpace ℝ q)) (f : EuclideanSpace ℝ q → ℝ)
    (hf_cont : Continuous f) (hf_hom : ∀ (c : ℝ) (x : EuclideanSpace ℝ q), f (c • x) = c ^ 2 * f x)
    (hf_pos : ∀ x ∈ U, x ≠ 0 → 0 < f x) :
    ∃ m > 0, ∀ x ∈ U, m * ‖x‖ ^ 2 ≤ f x := by
  classical
  let S : Set (EuclideanSpace ℝ q) := Metric.sphere (0 : EuclideanSpace ℝ q) 1 ∩ (U : Set _)
  have hS_compact : IsCompact S :=
    (isCompact_sphere (0 : EuclideanSpace ℝ q) 1).inter_right
      (Submodule.isClosed_of_finiteDimensional U)
  by_cases hS_ne : S.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀.1
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx₀_norm
      exact zero_ne_one hx₀_norm
    refine ⟨f x₀, hf_pos x₀ hx₀.2 hx₀_ne, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0
      have hf0 : f 0 = 0 := by simpa using hf_hom 0 0
      simp [hf0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let y : EuclideanSpace ℝ q := ‖x‖⁻¹ • x
      have hy_mem : y ∈ S := by
        refine ⟨?_, U.smul_mem _ hx⟩
        simp only [Metric.mem_sphere, dist_zero_right, y, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_norm, inv_mul_cancel₀ hnx.ne']
      have hle : f x₀ ≤ f y := hmin hy_mem
      rw [hf_hom, inv_pow] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖x‖)
      rwa [mul_comm (‖x‖ ^ 2) (f x₀), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hnx.ne'),
        one_mul] at hmul
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    have hx0 : x = 0 := by
      by_contra hne
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hne
      apply hS_ne
      refine ⟨‖x‖⁻¹ • x, ?_, U.smul_mem _ hx⟩
      simp [norm_smul, hnx.ne']
    subst hx0
    have hf0 : f 0 = 0 := by simpa using hf_hom 0 0
    simp [hf0]

private lemma vecMulVec_mul_add_vecMulVec_mul_eq_zero {n m T : ℕ}
    (X_minus : Matrix (Fin n) (Fin T) ℝ) (U_minus : Matrix (Fin m) (Fin T) ℝ)
    (v : Fin n → ℝ) (d₂ : Fin n → ℝ) (d₃ : Fin m → ℝ)
    (hd : X_minusᵀ *ᵥ d₂ + U_minusᵀ *ᵥ d₃ = 0) :
    vecMulVec v d₂ * X_minus + vecMulVec v d₃ * U_minus = 0 := by
  ext i t
  have hdt := congrFun hd t
  simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply] at hdt
  simp only [Matrix.add_apply, Matrix.mul_apply, vecMulVec_apply, Matrix.zero_apply]
  calc ∑ k, v i * d₂ k * X_minus k t + ∑ l, v i * d₃ l * U_minus l t
      = v i * (∑ k, X_minus k t * d₂ k + ∑ l, U_minus l t * d₃ l) := by
          simp only [mul_assoc, Finset.mul_sum, mul_add]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [hdt, mul_zero]

private lemma transpose_vecMulVec_mulVec {m n : Type*} [Fintype m]
    (v : m → ℝ) (d : n → ℝ) : (vecMulVec v d)ᵀ *ᵥ v = (v ⬝ᵥ v) • d := by
  ext j
  simp only [mulVec, dotProduct, transpose_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ i, v i * d j * v i = (∑ i, v i * v i) * d j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma schurCore_mulVec_of_top_zero {n m : ℕ} (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (z₂ : Fin n → ℝ) (z₃ : Fin m → ℝ)
    (hw : z₂ + Kᵀ *ᵥ z₃ = 0) :
    schurCore lam Q K *ᵥ (0 ⊕ᵥ (z₂ ⊕ᵥ z₃)) = 0 := by
  rw [schurCore, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, add_zero, zero_add,
    neg_mulVec]
  have hT : (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ *ᵥ (z₂ ⊕ᵥ z₃) = 0 := by
    rw [transpose_fromRows, transpose_one, fromCols_mulVec_sumElim, one_mulVec, hw]
  rw [Matrix.mul_assoc (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K) Q, ← mulVec_mulVec,
    ← mulVec_mulVec, hT, mulVec_zero, mulVec_zero, neg_zero, Sum.elim_zero_zero]

private lemma dotProduct_schurCore_mulVec {n m : ℕ} (lam : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) (z₁ z₂ : Fin n → ℝ) (z₃ : Fin m → ℝ) :
    (z₁ ⊕ᵥ (z₂ ⊕ᵥ z₃)) ⬝ᵥ schurCore lam Q K *ᵥ (z₁ ⊕ᵥ (z₂ ⊕ᵥ z₃)) =
      z₁ ⬝ᵥ (lam • Q) *ᵥ z₁ - (z₂ + Kᵀ *ᵥ z₃) ⬝ᵥ Q *ᵥ (z₂ + Kᵀ *ᵥ z₃) := by
  rw [schurCore, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim, neg_mulVec, dotProduct_neg]
  rw [← sub_eq_add_neg]
  congr 1
  have hT : (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ *ᵥ (z₂ ⊕ᵥ z₃) = z₂ + Kᵀ *ᵥ z₃ := by
    rw [transpose_fromRows, transpose_one, fromCols_mulVec_sumElim, one_mulVec]
  calc (z₂ ⊕ᵥ z₃) ⬝ᵥ (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K * Q *
          (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ) *ᵥ (z₂ ⊕ᵥ z₃)
      = (z₂ ⊕ᵥ z₃) ⬝ᵥ (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K) *ᵥ
          (Q *ᵥ ((fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ *ᵥ (z₂ ⊕ᵥ z₃))) := by
          rw [Matrix.mul_assoc (fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K), ← mulVec_mulVec,
            ← mulVec_mulVec]
    _ = ((fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ *ᵥ (z₂ ⊕ᵥ z₃)) ⬝ᵥ
          (Q *ᵥ ((fromRows (1 : Matrix (Fin n) (Fin n) ℝ) K)ᵀ *ᵥ (z₂ ⊕ᵥ z₃))) := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = (z₂ + Kᵀ *ᵥ z₃) ⬝ᵥ Q *ᵥ (z₂ + Kᵀ *ᵥ z₃) := by rw [hT]

private lemma ker_dataStack_nonneg_and_eq_zero {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {lam : ℝ} (hlam : 0 < lam) {Q₀ : Matrix (Fin n) (Fin n) ℝ} (hQ₀ : Q₀.PosDef)
    {K : Matrix (Fin m) (Fin n) ℝ}
    (hne : (consistentSystems X_plus X_minus U_minus).Nonempty)
    (hstrict : ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
      (lam • Q₀⁻¹ - (A + B * K)ᵀ * Q₀⁻¹ * (A + B * K)).PosDef)
    (hn : Nonempty (Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n ⊕ Fin m))
    (hz : (dataStack X_plus X_minus U_minus)ᵀ.toEuclideanLin z = 0) :
    0 ≤ ⟪z, (schurCore lam Q₀ K).toEuclideanLin z⟫_ℝ ∧
      (⟪z, (schurCore lam Q₀ K).toEuclideanLin z⟫_ℝ = 0 →
        (schurCore lam Q₀ K).toEuclideanLin z = 0) := by
  obtain ⟨⟨A₀, B₀⟩, hAB₀⟩ := hne
  rw [mem_consistentSystems_iff] at hAB₀
  let P : Matrix (Fin n) (Fin n) ℝ := Q₀⁻¹
  have hP : P.PosDef := hQ₀.inv
  let z₁ : Fin n → ℝ := z.ofLp ∘ Sum.inl
  let z₂ : Fin n → ℝ := (z.ofLp ∘ Sum.inr) ∘ Sum.inl
  let z₃ : Fin m → ℝ := (z.ofLp ∘ Sum.inr) ∘ Sum.inr
  have hz_eq : z.ofLp = z₁ ⊕ᵥ (z₂ ⊕ᵥ z₃) := by
    ext ((i | (i | i))) <;> rfl
  have hWTz : X_plusᵀ *ᵥ z₁ = X_minusᵀ *ᵥ z₂ + U_minusᵀ *ᵥ z₃ := by
    have hz_mv : (dataStack X_plus X_minus U_minus)ᵀ *ᵥ z.ofLp = 0 :=
      congrArg WithLp.ofLp hz
    rw [hz_eq, dataStack, transpose_fromRows, transpose_fromRows, transpose_neg, transpose_neg,
      fromCols_mulVec_sumElim, fromCols_mulVec_sumElim, neg_mulVec, neg_mulVec] at hz_mv
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg, add_assoc, neg_add] using hz_mv)
  by_cases hz₁ : z₁ = 0
  · have hKer : X_minusᵀ *ᵥ z₂ + U_minusᵀ *ᵥ z₃ = 0 := by
      rw [← hWTz, hz₁, mulVec_zero]
    let w : Fin n → ℝ := z₂ + Kᵀ *ᵥ z₃
    have hw0 : w = 0 := by
      by_contra hne_w
      let ⟨i₀⟩ := hn
      let v : Fin n → ℝ := Pi.single i₀ 1
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        have hv0i : v i₀ = 0 := congrFun hv0 i₀
        simp [v] at hv0i
      have hvPv : 0 < v ⬝ᵥ P *ᵥ v := by
        simpa only [star_trivial] using hP.dotProduct_mulVec_pos hv_ne
      let s : ℝ := w ⬝ᵥ w
      have hs : 0 < s := by
        refine lt_of_le_of_ne (dotProduct_self_star_nonneg w) fun hs0 ↦ hne_w ?_
        exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using hs0.symm)
      let u₀ : Fin n → ℝ := (A₀ + B₀ * K) *ᵥ w
      have hbound : ∀ t : ℝ,
          ((u₀ + (t * s) • v) ⬝ᵥ P *ᵥ (u₀ + (t * s) • v)) ≤ lam * (w ⬝ᵥ P *ᵥ w) := by
        intro t
        let At : Matrix (Fin n) (Fin n) ℝ := A₀ + t • vecMulVec v z₂
        let Bt : Matrix (Fin n) (Fin m) ℝ := B₀ + t • vecMulVec v z₃
        have hABt : (At, Bt) ∈ consistentSystems X_plus X_minus U_minus := by
          rw [mem_consistentSystems_iff]
          have hkill := vecMulVec_mul_add_vecMulVec_mul_eq_zero X_minus U_minus v z₂ z₃ hKer
          calc X_plus = A₀ * X_minus + B₀ * U_minus := hAB₀
            _ = A₀ * X_minus + B₀ * U_minus +
                  t • (vecMulVec v z₂ * X_minus + vecMulVec v z₃ * U_minus) := by
                  rw [hkill, smul_zero, add_zero]
            _ = At * X_minus + Bt * U_minus := by
                  simp only [At, Bt, Matrix.add_mul, Matrix.smul_mul, smul_add]
                  abel
        have hpos_t := hstrict At Bt hABt
        have hle_t : (At + Bt * K)ᵀ * P * (At + Bt * K) ≤ lam • P :=
          Matrix.le_iff.mpr hpos_t.posSemidef
        have hcl_t : (At + Bt * K) *ᵥ w = u₀ + (t * s) • v := by
          have hvw : (vecMulVec v z₂ + vecMulVec v z₃ * K) *ᵥ w = s • v := by
            rw [add_mulVec, ← mulVec_mulVec]
            ext i
            have hw_def : w = z₂ + Kᵀ *ᵥ z₃ := rfl
            simp only [Pi.add_apply, mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply,
              smul_eq_mul, s, mul_assoc]
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
            have hsum : ∑ j, z₂ j * w j + ∑ j, z₃ j * (K *ᵥ w) j = ∑ j, w j * w j := by
              have hdot : z₂ ⬝ᵥ w + z₃ ⬝ᵥ (K *ᵥ w) = w ⬝ᵥ w := by
                calc z₂ ⬝ᵥ w + z₃ ⬝ᵥ (K *ᵥ w)
                    = z₂ ⬝ᵥ w + (z₃ ᵥ* K) ⬝ᵥ w := by rw [dotProduct_mulVec]
                  _ = z₂ ⬝ᵥ w + (Kᵀ *ᵥ z₃) ⬝ᵥ w := by rw [← mulVec_transpose]
                  _ = (z₂ + Kᵀ *ᵥ z₃) ⬝ᵥ w := (add_dotProduct _ _ _).symm
                  _ = w ⬝ᵥ w := rfl
              simpa only [dotProduct] using hdot
            simp only [mulVec, dotProduct] at hsum
            rw [hsum, mul_comm]
          calc (At + Bt * K) *ᵥ w
              = (A₀ + B₀ * K) *ᵥ w + t • ((vecMulVec v z₂ + vecMulVec v z₃ * K) *ᵥ w) := by
                  simp only [At, Bt, Matrix.add_mul, Matrix.smul_mul, add_mulVec, smul_mulVec,
                    smul_add]
                  abel
            _ = u₀ + (t * s) • v := by rw [hvw, smul_smul]
        have hdec := uniformStabilization_decay hle_t w
        have hAtBt : At *ᵥ w + Bt *ᵥ (K *ᵥ w) = (At + Bt * K) *ᵥ w := by
          rw [mulVec_mulVec, ← add_mulVec]
        rwa [hAtBt, hcl_t] at hdec
      have hP_sym : u₀ ⬝ᵥ P *ᵥ v = v ⬝ᵥ P *ᵥ u₀ := by
        rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hP.isHermitian).eq,
          dotProduct_comm]
      have hquad_bound : ∀ t : ℝ,
          t ^ 2 * s ^ 2 * (v ⬝ᵥ P *ᵥ v) ≤ lam * (w ⬝ᵥ P *ᵥ w) - u₀ ⬝ᵥ P *ᵥ u₀ := by
        intro t
        have hp := hbound t
        have hm := hbound (-t)
        simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, hP_sym] at hp hm
        linarith
      let M : ℝ := max 0 (lam * (w ⬝ᵥ P *ᵥ w) - u₀ ⬝ᵥ P *ᵥ u₀) + 1
      have hcoeff : 0 < s ^ 2 * (v ⬝ᵥ P *ᵥ v) := mul_pos (sq_pos_of_pos hs) hvPv
      let t₀ : ℝ := M / (s ^ 2 * (v ⬝ᵥ P *ᵥ v)) + 1
      have ht₀ : 1 ≤ t₀ := by
        have hdiv : 0 ≤ M / (s ^ 2 * (v ⬝ᵥ P *ᵥ v)) := div_nonneg (by positivity) hcoeff.le
        linarith
      have ht₀_sq : M / (s ^ 2 * (v ⬝ᵥ P *ᵥ v)) < t₀ ^ 2 := by
        have h1 : t₀ ≤ t₀ ^ 2 := le_self_pow₀ ht₀ (by omega)
        linarith
      have hbig : M < t₀ ^ 2 * s ^ 2 * (v ⬝ᵥ P *ᵥ v) := by
        rw [mul_assoc]
        exact (div_lt_iff₀ hcoeff).mp ht₀_sq
      have hleM := hquad_bound t₀
      have hM : lam * (w ⬝ᵥ P *ᵥ w) - u₀ ⬝ᵥ P *ᵥ u₀ < M := by
        have := le_max_right 0 (lam * (w ⬝ᵥ P *ᵥ w) - u₀ ⬝ᵥ P *ᵥ u₀)
        linarith
      linarith
    have hMz0 : schurCore lam Q₀ K *ᵥ z.ofLp = 0 := by
      rw [hz_eq, hz₁]
      exact schurCore_mulVec_of_top_zero lam Q₀ K z₂ z₃ hw0
    have hMz_lin : (schurCore lam Q₀ K).toEuclideanLin z = 0 := WithLp.ofLp_injective 2 hMz0
    have hzero : ⟪z, (schurCore lam Q₀ K).toEuclideanLin z⟫_ℝ = 0 := by
      rw [hMz_lin, inner_zero_right]
    exact ⟨hzero.ge, fun _ ↦ hMz_lin⟩
  · let c : ℝ := (z₁ ⬝ᵥ z₁)⁻¹
    have hz₁_pos : 0 < z₁ ⬝ᵥ z₁ := by
      refine lt_of_le_of_ne (dotProduct_self_star_nonneg z₁) fun h0 ↦ hz₁ ?_
      exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using h0.symm)
    let d₂ : Fin n → ℝ := z₂ - A₀ᵀ *ᵥ z₁
    let d₃ : Fin m → ℝ := z₃ - B₀ᵀ *ᵥ z₁
    have hd : X_minusᵀ *ᵥ d₂ + U_minusᵀ *ᵥ d₃ = 0 := by
      have hABT : X_minusᵀ *ᵥ (A₀ᵀ *ᵥ z₁) + U_minusᵀ *ᵥ (B₀ᵀ *ᵥ z₁) = X_plusᵀ *ᵥ z₁ := by
        rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← transpose_mul, ← add_mulVec,
          ← transpose_add, ← hAB₀]
      simp only [d₂, d₃, mulVec_sub]
      rw [show X_minusᵀ *ᵥ z₂ - X_minusᵀ *ᵥ A₀ᵀ *ᵥ z₁ + (U_minusᵀ *ᵥ z₃ - U_minusᵀ *ᵥ B₀ᵀ *ᵥ z₁) =
          (X_minusᵀ *ᵥ z₂ + U_minusᵀ *ᵥ z₃) - (X_minusᵀ *ᵥ (A₀ᵀ *ᵥ z₁) + U_minusᵀ *ᵥ (B₀ᵀ *ᵥ z₁))
        by abel, hABT, hWTz, sub_self]
    let A : Matrix (Fin n) (Fin n) ℝ := A₀ + c • vecMulVec z₁ d₂
    let B : Matrix (Fin n) (Fin m) ℝ := B₀ + c • vecMulVec z₁ d₃
    have hAB : (A, B) ∈ consistentSystems X_plus X_minus U_minus := by
      rw [mem_consistentSystems_iff]
      have hkill := vecMulVec_mul_add_vecMulVec_mul_eq_zero X_minus U_minus z₁ d₂ d₃ hd
      calc X_plus = A₀ * X_minus + B₀ * U_minus := hAB₀
        _ = A₀ * X_minus + B₀ * U_minus +
              c • (vecMulVec z₁ d₂ * X_minus + vecMulVec z₁ d₃ * U_minus) := by
              rw [hkill, smul_zero, add_zero]
        _ = A * X_minus + B * U_minus := by
              simp only [A, B, Matrix.add_mul, Matrix.smul_mul, smul_add]
              abel
    have hAz : Aᵀ *ᵥ z₁ = z₂ := by
      rw [transpose_add, transpose_smul, add_mulVec, smul_mulVec, transpose_vecMulVec_mulVec,
        smul_smul, inv_mul_cancel₀ hz₁_pos.ne', one_smul]
      simp [d₂]
    have hBz : Bᵀ *ᵥ z₁ = z₃ := by
      rw [transpose_add, transpose_smul, add_mulVec, smul_mulVec, transpose_vecMulVec_mulVec,
        smul_smul, inv_mul_cancel₀ hz₁_pos.ne', one_smul]
      simp [d₃]
    have hFz : (A + B * K)ᵀ *ᵥ z₁ = z₂ + Kᵀ *ᵥ z₃ := by
      rw [transpose_add, transpose_mul, add_mulVec, ← mulVec_mulVec, hAz, hBz]
    have hposQ : (lam • Q₀ - (A + B * K) * Q₀ * (A + B * K)ᵀ).PosDef :=
      (posDef_sub_transpose_mul_inv_iff hlam hQ₀ (A + B * K)).mpr (hstrict A B hAB)
    have hpos_val : 0 < z₁ ⬝ᵥ (lam • Q₀ - (A + B * K) * Q₀ * (A + B * K)ᵀ) *ᵥ z₁ := by
      simpa only [star_trivial] using hposQ.dotProduct_mulVec_pos hz₁
    have heq_val :
        ⟪z, (schurCore lam Q₀ K).toEuclideanLin z⟫_ℝ =
          z₁ ⬝ᵥ (lam • Q₀ - (A + B * K) * Q₀ * (A + B * K)ᵀ) *ᵥ z₁ := by
      rw [Matrix.inner_toEuclideanLin_eq_dotProduct, hz_eq, dotProduct_schurCore_mulVec,
        sub_mulVec, dotProduct_sub]
      congr 1
      have hquad :
          z₁ ⬝ᵥ ((A + B * K) * Q₀ * (A + B * K)ᵀ) *ᵥ z₁ =
            (z₂ + Kᵀ *ᵥ z₃) ⬝ᵥ Q₀ *ᵥ (z₂ + Kᵀ *ᵥ z₃) := by
        rw [Matrix.mul_assoc (A + B * K), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          ← mulVec_transpose, hFz]
      rw [hquad]
    rw [heq_val]
    exact ⟨hpos_val.le, fun h0 ↦ absurd h0 hpos_val.ne'⟩

/-- Necessity direction under strict informativity and nonempty consistent set: if
`0 < lam`, `(consistentSystems X_plus X_minus U_minus).Nonempty`, and
`IsStrictlyInformativeForUniformStabilization X_plus X_minus U_minus lam`, then there exist
`Q.PosDef` and `L` such that `0 ≤ commonKLMI X_plus X_minus U_minus lam Q L`. -/
theorem exists_commonKLMI_of_isStrictlyInformative {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hne : (consistentSystems X_plus X_minus U_minus).Nonempty)
    (hstrict : IsStrictlyInformativeForUniformStabilization X_plus X_minus U_minus lam) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ),
      Q.PosDef ∧ 0 ≤ commonKLMI X_plus X_minus U_minus lam Q L := by
  rcases isEmpty_or_nonempty (Fin n) with hn_empty | hn_nonempty
  · refine ⟨1, 0, PosDef.one, ?_⟩
    rw [commonKLMI_nonneg_iff_schur X_plus X_minus U_minus lam PosDef.one 0, Matrix.zero_mul]
    have hM0 : schurCore (m := m) lam (1 : Matrix (Fin n) (Fin n) ℝ) 0 = 0 := by
      ext (i | (i | i)) (j | (j | j))
      · exact (hn_empty.false i).elim
      · exact (hn_empty.false i).elim
      · exact (hn_empty.false i).elim
      · exact (hn_empty.false i).elim
      · exact (hn_empty.false i).elim
      · exact (hn_empty.false i).elim
      · exact (hn_empty.false j).elim
      · exact (hn_empty.false j).elim
      · simp [schurCore]
    rw [hM0, zero_add]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose (dataStack X_plus X_minus U_minus)
  · obtain ⟨K, P, hP, hdec⟩ := hstrict
    let Q₀ : Matrix (Fin n) (Fin n) ℝ := P⁻¹
    have hQ₀ : Q₀.PosDef := hP.inv
    let _ : Invertible P := hP.isUnit.invertible
    have hQ₀_inv : Q₀⁻¹ = P := Matrix.inv_inv_of_invertible P
    let L₀ : Matrix (Fin m) (Fin n) ℝ := K * Q₀
    let W := dataStack X_plus X_minus U_minus
    let M₀ := schurCore lam Q₀ K
    have hM₀_sym : M₀.IsSymm := isSymm_schurCore lam (isHermitian_iff_isSymm.mp hQ₀.isHermitian) K
    have hdec' :
        ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
          (lam • Q₀⁻¹ - (A + B * K)ᵀ * Q₀⁻¹ * (A + B * K)).PosDef := by
      simpa only [hQ₀_inv] using hdec
    have hker := fun z hz ↦
      ker_dataStack_nonneg_and_eq_zero hlam hQ₀ hne hdec' hn_nonempty z hz
    let E := EuclideanSpace ℝ (Fin n ⊕ Fin n ⊕ Fin m)
    let K_sub : Submodule ℝ E := LinearMap.ker Wᵀ.toEuclideanLin
    let K₀ : Submodule ℝ E := K_sub ⊓ LinearMap.ker M₀.toEuclideanLin
    let K₁ : Submodule ℝ E := K_sub ⊓ K₀ᗮ
    let V₁ : Submodule ℝ E := K_subᗮ
    have hfM_cont : Continuous (fun z : E ↦ ⟪z, M₀.toEuclideanLin z⟫_ℝ) :=
      continuous_id.inner (LinearMap.continuous_of_finiteDimensional M₀.toEuclideanLin)
    have hfM_hom : ∀ (c : ℝ) (z : E),
        ⟪c • z, M₀.toEuclideanLin (c • z)⟫_ℝ = c ^ 2 * ⟪z, M₀.toEuclideanLin z⟫_ℝ := fun c z ↦ by
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    have hfM_pos : ∀ z ∈ K₁, z ≠ 0 → 0 < ⟪z, M₀.toEuclideanLin z⟫_ℝ := fun z hz hne0 ↦ by
      have hzK : z ∈ K_sub := hz.1
      have hnn := (hker z hzK).1
      refine lt_of_le_of_ne hnn fun h0 ↦ hne0 ?_
      have hMz : M₀.toEuclideanLin z = 0 := (hker z hzK).2 h0.symm
      have hzK₀ : z ∈ K₀ := ⟨hzK, hMz⟩
      exact inner_self_eq_zero.mp (hz.2 z hzK₀)
    obtain ⟨mK, hmK, hK₁_bound⟩ :=
      exists_pos_quad_lower_bound K₁ (fun z : E ↦ ⟪z, M₀.toEuclideanLin z⟫_ℝ)
        hfM_cont hfM_hom hfM_pos
    have hfW_cont : Continuous (fun z : E ↦ ‖Wᵀ.toEuclideanLin z‖ ^ 2) :=
      (LinearMap.continuous_of_finiteDimensional Wᵀ.toEuclideanLin).norm.pow 2
    have hfW_hom : ∀ (c : ℝ) (z : E),
        ‖Wᵀ.toEuclideanLin (c • z)‖ ^ 2 = c ^ 2 * ‖Wᵀ.toEuclideanLin z‖ ^ 2 := fun c z ↦ by
      rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hfW_pos : ∀ z ∈ V₁, z ≠ 0 → 0 < ‖Wᵀ.toEuclideanLin z‖ ^ 2 := fun z hz hne0 ↦ by
      refine sq_pos_of_pos (norm_pos_iff.mpr fun hWz ↦ hne0 ?_)
      have hzK : z ∈ K_sub := hWz
      exact inner_self_eq_zero.mp (hz z hzK)
    obtain ⟨mW, hmW, hV₁_bound⟩ :=
      exists_pos_quad_lower_bound V₁ (fun z : E ↦ ‖Wᵀ.toEuclideanLin z‖ ^ 2)
        hfW_cont hfW_hom hfW_pos
    let C : ℝ := ‖M₀‖
    have hC_nonneg : 0 ≤ C := norm_nonneg M₀
    let α : ℝ := (C ^ 2 / mK + C + 1) / mW
    have hα : 0 < α := div_pos (by positivity) hmW
    have hpsd : (M₀ + α • (W * Wᵀ)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.mpr (hM₀_sym.add ?_)) fun z_vec ↦ ?_
      · have hWWT : (W * Wᵀ).IsSymm := by
          rw [← isHermitian_iff_isSymm, ← conjTranspose_eq_transpose_of_trivial]
          exact isHermitian_mul_conjTranspose_self W
        exact hWWT.smul α
      · let z : E := WithLp.toLp 2 z_vec
        obtain ⟨k, hk, v₁, hv₁, hkv₁⟩ := K_sub.exists_add_mem_mem_orthogonal z
        obtain ⟨k₀, hk₀, k₁, hk₁_orth, hk₀k₁⟩ := K₀.exists_add_mem_mem_orthogonal k
        have hk₀_sub : k₀ ∈ K_sub := hk₀.1
        have hk₀_ker : M₀.toEuclideanLin k₀ = 0 := hk₀.2
        have hk₁_sub : k₁ ∈ K_sub := by
          have hk₁_eq : k₁ = k - k₀ := eq_sub_of_add_eq' hk₀k₁.symm
          rw [hk₁_eq]
          exact K_sub.sub_mem hk hk₀_sub
        have hk₁ : k₁ ∈ K₁ := ⟨hk₁_sub, hk₁_orth⟩
        have hz_split : z = k₀ + (k₁ + v₁) := by
          rw [hkv₁, hk₀k₁, add_assoc]
        have hM_expand :
            ⟪z, M₀.toEuclideanLin z⟫_ℝ =
              ⟪k₁, M₀.toEuclideanLin k₁⟫_ℝ + 2 * ⟪k₁, M₀.toEuclideanLin v₁⟫_ℝ +
                ⟪v₁, M₀.toEuclideanLin v₁⟫_ℝ := by
          have hleft : ∀ u : E, ⟪k₀, M₀.toEuclideanLin u⟫_ℝ = 0 := fun u ↦ by
            rw [Matrix.inner_toEuclideanLin_comm_of_isSymm hM₀_sym, hk₀_ker, inner_zero_right]
          have hright : ∀ u : E, ⟪u, M₀.toEuclideanLin k₀⟫_ℝ = 0 := fun u ↦ by
            rw [hk₀_ker, inner_zero_right]
          simp only [hz_split, map_add, inner_add_left, inner_add_right, hleft, hright, zero_add]
          rw [Matrix.inner_toEuclideanLin_comm_of_isSymm hM₀_sym v₁ k₁]
          ring
        have hW_expand : ⟪z, (W * Wᵀ).toEuclideanLin z⟫_ℝ = ‖Wᵀ.toEuclideanLin v₁‖ ^ 2 := by
          have hW_z : Wᵀ.toEuclideanLin z = Wᵀ.toEuclideanLin v₁ := by
            have hk₀W : Wᵀ.toEuclideanLin k₀ = 0 := hk₀_sub
            have hk₁W : Wᵀ.toEuclideanLin k₁ = 0 := hk₁_sub
            rw [hz_split, map_add, map_add, hk₀W, hk₁W, zero_add, zero_add]
          have hWT_mul : W * Wᵀ = (Wᵀ)ᵀ * Wᵀ := by rw [transpose_transpose]
          rw [hWT_mul, Matrix.inner_transpose_mul_self_toEuclideanLin, hW_z]
        have hcross : |⟪k₁, M₀.toEuclideanLin v₁⟫_ℝ| ≤ C * ‖k₁‖ * ‖v₁‖ := by
          calc |⟪k₁, M₀.toEuclideanLin v₁⟫_ℝ|
              ≤ ‖k₁‖ * ‖M₀.toEuclideanLin v₁‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖k₁‖ * (C * ‖v₁‖) :=
                mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le M₀ v₁) (norm_nonneg _)
            _ = C * ‖k₁‖ * ‖v₁‖ := by ring
        have hvM : |⟪v₁, M₀.toEuclideanLin v₁⟫_ℝ| ≤ C * ‖v₁‖ ^ 2 := by
          calc |⟪v₁, M₀.toEuclideanLin v₁⟫_ℝ|
              ≤ ‖v₁‖ * ‖M₀.toEuclideanLin v₁‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖v₁‖ * (C * ‖v₁‖) :=
                mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le M₀ v₁) (norm_nonneg _)
            _ = C * ‖v₁‖ ^ 2 := by ring
        have hK₁_lb : mK * ‖k₁‖ ^ 2 ≤ ⟪k₁, M₀.toEuclideanLin k₁⟫_ℝ := hK₁_bound k₁ hk₁
        have hV₁_lb : mW * ‖v₁‖ ^ 2 ≤ ‖Wᵀ.toEuclideanLin v₁‖ ^ 2 := hV₁_bound v₁ hv₁
        have hcross_lb : -(C * ‖k₁‖ * ‖v₁‖) ≤ ⟪k₁, M₀.toEuclideanLin v₁⟫_ℝ :=
          (abs_le.mp hcross).1
        have hvM_lb : -(C * ‖v₁‖ ^ 2) ≤ ⟪v₁, M₀.toEuclideanLin v₁⟫_ℝ := (abs_le.mp hvM).1
        have hα_mul : α * mW = C ^ 2 / mK + C + 1 := by
          dsimp [α]
          exact div_mul_cancel₀ _ hmW.ne'
        have hsq : 0 ≤ (mK * ‖k₁‖ - C * ‖v₁‖) ^ 2 := sq_nonneg _
        have hquad_nonneg :
            0 ≤ mK * ‖k₁‖ ^ 2 - 2 * (C * ‖k₁‖ * ‖v₁‖) - C * ‖v₁‖ ^ 2 +
              α * (mW * ‖v₁‖ ^ 2) := by
          have hrewrite :
              mK * ‖k₁‖ ^ 2 - 2 * (C * ‖k₁‖ * ‖v₁‖) - C * ‖v₁‖ ^ 2 + α * (mW * ‖v₁‖ ^ 2) =
                (mK * ‖k₁‖ ^ 2 - 2 * C * ‖k₁‖ * ‖v₁‖ + (C ^ 2 / mK) * ‖v₁‖ ^ 2) +
                  ‖v₁‖ ^ 2 := by
            rw [← mul_assoc α mW, hα_mul]
            ring
          have hpoly :
              mK * (mK * ‖k₁‖ ^ 2 - 2 * C * ‖k₁‖ * ‖v₁‖ + (C ^ 2 / mK) * ‖v₁‖ ^ 2) =
                (mK * ‖k₁‖ - C * ‖v₁‖) ^ 2 := by
            field_simp [hmK.ne']
            ring
          have hfirst :
              0 ≤ mK * ‖k₁‖ ^ 2 - 2 * C * ‖k₁‖ * ‖v₁‖ + (C ^ 2 / mK) * ‖v₁‖ ^ 2 := by
            nlinarith
          linarith [sq_nonneg ‖v₁‖]
        have hdot_eq :
            star z_vec ⬝ᵥ (M₀ + α • (W * Wᵀ)) *ᵥ z_vec =
              ⟪z, M₀.toEuclideanLin z⟫_ℝ + α * ⟪z, (W * Wᵀ).toEuclideanLin z⟫_ℝ := by
          rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
            ← Matrix.inner_toEuclideanLin_eq_dotProduct M₀ z z,
            ← Matrix.inner_toEuclideanLin_eq_dotProduct (W * Wᵀ) z z]
        rw [hdot_eq, hM_expand, hW_expand]
        nlinarith
    let ε : ℝ := α⁻¹
    have hε : 0 < ε := inv_pos.mpr hα
    let Q : Matrix (Fin n) (Fin n) ℝ := ε • Q₀
    let L : Matrix (Fin m) (Fin n) ℝ := ε • L₀
    have hQ : Q.PosDef := hQ₀.smul hε
    refine ⟨Q, L, hQ, ?_⟩
    rw [commonKLMI_nonneg_iff_schur X_plus X_minus U_minus lam hQ L]
    have hLQinv : L * Q⁻¹ = K := by
      let _ : Invertible Q₀ := hQ₀.isUnit.invertible
      have hQinv : Q⁻¹ = ε⁻¹ • Q₀⁻¹ := by
        apply Matrix.inv_eq_right_inv
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hε.ne', one_smul,
          Matrix.mul_inv_of_invertible]
      calc L * Q⁻¹ = (ε • (K * Q₀)) * (ε⁻¹ • Q₀⁻¹) := by rw [hQinv]
        _ = (ε * ε⁻¹) • (K * (Q₀ * Q₀⁻¹)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        _ = K := by rw [mul_inv_cancel₀ hε.ne', one_smul, Matrix.mul_inv_of_invertible,
            Matrix.mul_one]
    have hschur_smul : schurCore lam Q K = ε • M₀ := by
      dsimp [M₀, Q]
      rw [schurCore, schurCore, fromBlocks_smul, smul_zero, smul_zero, smul_comm ε lam Q₀,
        Matrix.mul_smul, Matrix.smul_mul, smul_neg]
    rw [hLQinv, hschur_smul]
    have hsum : ε • M₀ + W * Wᵀ = ε • (M₀ + α • (W * Wᵀ)) := by
      rw [smul_add, smul_smul, show ε * α = 1 from inv_mul_cancel₀ hα.ne', one_smul]
    rw [hsum]
    exact hpsd.smul hε.le

/-- Exact equivalence for strict uniform stabilization: when `0 < lam` and
`(consistentSystems X_plus X_minus U_minus).Nonempty`, strict informativity for uniform
stabilization is equivalent to feasibility of `commonKLMI` with `Q.PosDef`. -/
theorem isStrictlyInformative_iff_exists_commonKLMI {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {lam : ℝ} (hlam : 0 < lam)
    (hne : (consistentSystems X_plus X_minus U_minus).Nonempty) :
    IsStrictlyInformativeForUniformStabilization X_plus X_minus U_minus lam ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin m) (Fin n) ℝ),
        Q.PosDef ∧ 0 ≤ commonKLMI X_plus X_minus U_minus lam Q L := by
  refine ⟨exists_commonKLMI_of_isStrictlyInformative hlam hne, ?_⟩
  rintro ⟨Q, L, hQ, hLMI⟩
  obtain ⟨hP, hdec⟩ := isStrictlyInformative_of_commonKLMI hlam hQ hLMI
  exact ⟨L * Q⁻¹, Q⁻¹, hP, hdec⟩

/-- Non-strict uniform stabilization certificate extracted from a feasible block LMI solution: if
`0 < lam`, `Q.PosDef`, and `0 ≤ commonKLMI X_plus X_minus U_minus lam Q L`, then `P := Q⁻¹` and
`K := L * Q⁻¹` witness `IsInformativeForUniformStabilization`. -/
theorem isInformative_of_commonKLMI {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {lam : ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin m) (Fin n) ℝ}
    (hlam : 0 < lam) (hQ : Q.PosDef) (hLMI : 0 ≤ commonKLMI X_plus X_minus U_minus lam Q L) :
    Q⁻¹.PosDef ∧
      (∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
        (A + B * (L * Q⁻¹))ᵀ * Q⁻¹ * (A + B * (L * Q⁻¹)) ≤ lam • Q⁻¹) ∧
      IsInformativeForUniformStabilization X_plus X_minus U_minus lam := by
  obtain ⟨hP, hdec⟩ := isStrictlyInformative_of_commonKLMI hlam hQ hLMI
  have hle : ∀ A B, (A, B) ∈ consistentSystems X_plus X_minus U_minus →
      (A + B * (L * Q⁻¹))ᵀ * Q⁻¹ * (A + B * (L * Q⁻¹)) ≤ lam • Q⁻¹ :=
    fun A B hAB ↦ Matrix.le_iff.mpr (hdec A B hAB).posSemidef
  exact ⟨hP, hle, L * Q⁻¹, Q⁻¹, hP, hle⟩

/-- Counterexample showing that the converse of the LMI characterization fails for non-strict
informativity: for `n = 1, m = 1, T = 1`, contiguous trajectory `X = [1, 1 / 2]`, `U_minus = 0`,
and `lam = 1 / 4 ∈ Set.Ioo 0 1`, the consistent set contains the controllable pair
`((1 / 2) • 1, 1)` and `(trajXPlus X, trajXMinus X, U_minus)` is non-strictly informative
(via `K = 0`, `P = 1`), yet `commonKLMI` has no feasible solution `(Q, L)` with `Q.PosDef`. -/
theorem isInformative_not_exists_commonKLMI_counterexample :
    let X : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 1 / 2
    let X_plus : Matrix (Fin 1) (Fin 1) ℝ := trajXPlus X
    let X_minus : Matrix (Fin 1) (Fin 1) ℝ := trajXMinus X
    let U_minus : Matrix (Fin 1) (Fin 1) ℝ := 0
    let lam : ℝ := 1 / 4
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let B₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      (A₀, B₀) ∈ consistentSystems X_plus X_minus U_minus ∧
      Matrix.IsControllable A₀ B₀ ∧
      IsInformativeForUniformStabilization X_plus X_minus U_minus lam ∧
      ¬ ∃ (Q : Matrix (Fin 1) (Fin 1) ℝ) (L : Matrix (Fin 1) (Fin 1) ℝ),
        Q.PosDef ∧ 0 ≤ commonKLMI X_plus X_minus U_minus lam Q L := by
  intro X X_plus X_minus U_minus lam A₀ B₀
  have hXp : X_plus = (1 / 2 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j; simp [X_plus, X]
  have hXm : X_minus = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [X_minus, X]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_, ?_, ?_⟩
  · rw [mem_consistentSystems_iff, hXp, hXm]
    simp [U_minus, A₀, B₀]
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro x
    have hx : (A₀ ^ 0 * B₀) *ᵥ x = x := by simp [B₀]
    rw [← hx]
    exact Matrix.pow_mul_mulVec_mem_reachableSubmodule A₀ B₀ 0 x
  · refine ⟨0, 1, PosDef.one, fun A B hAB ↦ ?_⟩
    rw [mem_consistentSystems_iff, hXp, hXm] at hAB
    have hA : A = (1 / 2 : ℝ) • 1 := by
      simpa [U_minus] using hAB.symm
    rw [hA, Matrix.mul_zero, add_zero, Matrix.mul_one, transpose_smul, transpose_one,
      Matrix.smul_mul, Matrix.one_mul, smul_smul]
    norm_num [lam]
  · rintro ⟨Q, L, hQ, hLMI⟩
    have hlam : 0 < lam := by norm_num [lam]
    obtain ⟨_, hstrict⟩ := isStrictlyInformative_of_commonKLMI hlam hQ hLMI
    have hA0 : (A₀, (0 : Matrix (Fin 1) (Fin 1) ℝ)) ∈ consistentSystems X_plus X_minus U_minus := by
      rw [mem_consistentSystems_iff, hXp, hXm]
      simp [U_minus, A₀]
    have hpos := hstrict A₀ 0 hA0
    have hzero : lam • Q⁻¹ - (A₀ + 0 * (L * Q⁻¹))ᵀ * Q⁻¹ * (A₀ + 0 * (L * Q⁻¹)) = 0 := by
      simp only [Matrix.zero_mul, add_zero, A₀, transpose_smul, transpose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, lam]
      norm_num
    rw [hzero] at hpos
    have hlt := hpos.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
      (fun h ↦ one_ne_zero (congrFun h 0))
    simp at hlt

end CommonKLMI

/-! ### Multi-Mode Initialization Assumption and `Fin 2` Witness -/

section ModeInitialization

/-- Multi-mode initialization condition: the decay rate `lam` lies in `(0, 1)` and each
mode's initialization data `(X_plus i, X_minus i, U_minus i)` is informative for uniform
stabilization with decay rate `lam`. -/
def IsModeDataInformative {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ) (lam : ℝ) : Prop :=
  lam ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ i : Fin p, IsInformativeForUniformStabilization (X_plus i) (X_minus i) (U_minus i) lam

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsModeDataInformative`. -/
lemma isModeDataInformative_def {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ) (lam : ℝ) :
    IsModeDataInformative X_plus X_minus U_minus lam =
      (lam ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ i : Fin p, IsInformativeForUniformStabilization (X_plus i) (X_minus i) (U_minus i) lam) :=
  rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsModeDataInformative`. -/
@[simp, grind =]
lemma isModeDataInformative_iff {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ} {lam : ℝ} :
    IsModeDataInformative X_plus X_minus U_minus lam ↔
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ i : Fin p, IsInformativeForUniformStabilization (X_plus i) (X_minus i) (U_minus i) lam :=
  Iff.rfl

/-- Under `Papers.«arxiv-2207.14767».IsModeDataInformative`, extract per-mode feedback gains `K i`
  and
positive definite Lyapunov certificates `P i`. -/
theorem IsModeDataInformative.exists_gains {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ} {lam : ℝ}
    (h : IsModeDataInformative X_plus X_minus U_minus lam) :
    ∃ (K : Fin p → Matrix (Fin m) (Fin n) ℝ) (P : Fin p → Matrix (Fin n) (Fin n) ℝ),
      (∀ i, (P i).PosDef) ∧
        ∀ i A B, (A, B) ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) →
          (A + B * K i)ᵀ * P i * (A + B * K i) ≤ lam • P i := by
  classical
  choose K P hP hdec using h.2
  exact ⟨K, P, hP, hdec⟩

/-- Concrete nontrivial `Fin 2` witness (`n = 2, m = 1, T = 2`) from a contiguous state trajectory
`X : Matrix (Fin 2) (Fin 3) ℝ` with `lam = 3 / 4 ∈ (0, 1)`, non-singleton consistent set
containing multiple systems, strict informativity via non-identity `P = diagonal ![2, 1]`, and a
feasible LMI pair `(Q, L)` satisfying `Q.PosDef` and `0 ≤ commonKLMI`. -/
theorem exists_commonKLMI_witness_fin_two :
    let X : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun i j ↦
        if i = 1 ∧ j = 0 then (1 : ℝ) else if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
    let X_plus : Matrix (Fin 2) (Fin 2) ℝ := trajXPlus X
    let X_minus : Matrix (Fin 2) (Fin 2) ℝ := trajXMinus X
    let U_minus : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let lam : ℝ := 3 / 4
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (1 / 2 : ℝ) else 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 / 2 : ℝ) else 0
    let B₂ : Matrix (Fin 2) (Fin 1) ℝ := 0
    lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      (A₁, B₁) ∈ consistentSystems X_plus X_minus U_minus ∧
      (A₂, B₂) ∈ consistentSystems X_plus X_minus U_minus ∧
      (A₁, B₁) ≠ (A₂, B₂) ∧
      IsStrictlyInformativeForUniformStabilization X_plus X_minus U_minus lam ∧
      ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 1) (Fin 2) ℝ),
        Q.PosDef ∧ 0 ≤ commonKLMI X_plus X_minus U_minus lam Q L := by
  intro X X_plus X_minus U_minus lam A₁ B₁ A₂ B₂
  have h1 : (A₁, B₁) ∈ consistentSystems X_plus X_minus U_minus := by
    rw [mem_consistentSystems_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X_plus, X_minus, X, U_minus, A₁, B₁, Matrix.mul_apply]
  have h2 : (A₂, B₂) ∈ consistentSystems X_plus X_minus U_minus := by
    rw [mem_consistentSystems_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X_plus, X_minus, X, U_minus, A₂, B₂, Matrix.mul_apply]
  have hne12 : (A₁, B₁) ≠ (A₂, B₂) := by
    intro h
    have h01 := congrFun₂ (congrArg Prod.fst h) 0 1
    simp [A₁, A₂] at h01
  have hstrict : IsStrictlyInformativeForUniformStabilization X_plus X_minus U_minus lam := by
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    have hP : P.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    refine ⟨K, P, hP, fun A B hAB ↦ ?_⟩
    rw [mem_consistentSystems_iff] at hAB
    have hF : A + B * K = A₂ := by
      have h00 := congrFun₂ hAB 0 0
      have h01 := congrFun₂ hAB 0 1
      have h10 := congrFun₂ hAB 1 0
      have h11 := congrFun₂ hAB 1 1
      simp [X_plus, X_minus, X, U_minus, Matrix.mul_apply] at h00 h01 h10 h11
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A₂, K, Matrix.mul_apply] <;> linarith
    have hdiff : lam • P - (A + B * K)ᵀ * P * (A + B * K) = Matrix.diagonal ![3 / 2, 1 / 4] := by
      rw [hF]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lam, P, A₂, Matrix.mul_apply] <;> norm_num
    rw [hdiff]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hlmi :=
    exists_commonKLMI_of_isStrictlyInformative (by norm_num [lam]) ⟨(A₁, B₁), h1⟩ hstrict
  exact ⟨⟨by norm_num, by norm_num⟩, h1, h2, hne12, hstrict, hlmi⟩

end ModeInitialization

end Papers.arxiv_2207_14767
