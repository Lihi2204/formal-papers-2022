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

public import Papers.arxiv_2207_14767.Informativity

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Online Mode Detection and Experiment Design

This module formalizes the online mode detection theory of Section 3.2 (`\label{subsec:MD}`) of
Eising, Liu, Martínez, and Cortés (`arXiv:2207.14767v2`).

Given initialization datasets $\{(U_-^i, X^i)\}_{i \in \calP}$ and online trajectory measurements
$(U_-^{\mathrm{on}}, X^{\mathrm{on}})$, we formalize data compatibility, its exact kernel
characterization (`\label{lem:exact dis}`), the multi-mode controllability and pairwise
incompatibility assumption (`\label{ass:ass_on_data-II}`), informativity for mode detection,
van Waarde's experiment-design kernel lemma and rank-increment machinery, Algorithm 1
(`\label{alg:mode_detection}`) on discrete-time trajectories, the repaired finite-time
identification bound (`\label{cor:at-most-n+m}`), a 1D counterexample at `x(0) = 0`, and a
concrete `Fin 2` non-vacuity witness with unidentifiable initialization data.

## Main declarations

- `Papers.arxiv_2207_14767.AreCompatibleData`,
  `Papers.arxiv_2207_14767.areCompatibleData_iff_ker_le`:
  pairwise data compatibility and its kernel-inclusion characterization.
- `Papers.arxiv_2207_14767.HasControllableIncompatibleInit`,
  `Papers.arxiv_2207_14767.IsConsistentModeInit`,
  `Papers.arxiv_2207_14767.IsInformativeForModeDetection`: multi-mode initialization assumptions
  and informativity for mode detection.
- `Papers.arxiv_2207_14767.exists_ker_snd_ne_zero_of_isControllable`,
  `Papers.arxiv_2207_14767.rank_fromCols_replicateCol_eq_add_one`,
  `Papers.arxiv_2207_14767.consistentSystems_eq_singleton_of_rank_eq`,
  `Papers.arxiv_2207_14767.areCompatibleData_iff_eq_of_rank_eq`,
  `Papers.arxiv_2207_14767.isInformativeForModeDetection_of_rank_eq`: experiment-design kernel
  existence, column-append rank increment, and unique mode identification from full row rank.
- `Papers.arxiv_2207_14767.onlineXMinus`, `Papers.arxiv_2207_14767.onlineXPlus`,
  `Papers.arxiv_2207_14767.onlineUMinus`, `Papers.arxiv_2207_14767.IsModeDetectionInput`,
  `Papers.arxiv_2207_14767.isModeDetectionInput_iff_of_rank_lt`,
  `Papers.arxiv_2207_14767.matchingModes`, `Papers.arxiv_2207_14767.matchingModes_zero`,
  `Papers.arxiv_2207_14767.matchingModes_succ`,
  `Papers.arxiv_2207_14767.IsModeDetectionTrajectory`,
  `Papers.arxiv_2207_14767.exists_modeDetectionTrajectory`: online trajectory slices, Algorithm 1
  input and candidate-mode filter, and trajectory existence for any `0 < u_max`.
- `Papers.arxiv_2207_14767.rank_onlineData_add_one_of_lt`,
  `Papers.arxiv_2207_14767.matchingModes_eq_singleton_at_add_of_prefix`,
  `Papers.arxiv_2207_14767.isInformativeForModeDetection_after_at_most_n_add_m_add_one`,
  `Papers.arxiv_2207_14767.isInformativeForModeDetection_after_at_most_n_add_m_of_ne_zero`,
  `Papers.arxiv_2207_14767.modeDetection_x0_zero_counterexample`,
  `Papers.arxiv_2207_14767.modeDetection_witness_fin_two`: repaired finite-time detection bounds,
  `x(0) = 0` counterexample, and `Fin 2` witness.

## Source correspondence

- Definition 3.3 (`\label{subsec:MD}`): `Papers.arxiv_2207_14767.AreCompatibleData`.
- Lemma 3.4 (`\label{lem:exact dis}`, `\label{eq:kernel}`):
  `Papers.arxiv_2207_14767.areCompatibleData_iff_ker_le`.
- Assumption 2 (`\label{ass:ass_on_data-II}`):
  `Papers.arxiv_2207_14767.HasControllableIncompatibleInit`,
  `Papers.arxiv_2207_14767.IsConsistentModeInit`.
- Definition 3.5 (`\label{subsec:MD}`): `Papers.arxiv_2207_14767.IsInformativeForModeDetection`.
- Algorithm 1 (`\label{alg:mode_detection}`): `Papers.arxiv_2207_14767.onlineXMinus`,
  `Papers.arxiv_2207_14767.onlineXPlus`, `Papers.arxiv_2207_14767.onlineUMinus`,
  `Papers.arxiv_2207_14767.IsModeDetectionInput`,
  `Papers.arxiv_2207_14767.isModeDetectionInput_iff_of_rank_lt`,
  `Papers.arxiv_2207_14767.matchingModes`, `Papers.arxiv_2207_14767.IsModeDetectionTrajectory`,
  `Papers.arxiv_2207_14767.exists_modeDetectionTrajectory`.
- Corollary 3.6 (`\label{cor:at-most-n+m}`):
  `Papers.arxiv_2207_14767.matchingModes_eq_singleton_at_add_of_prefix`,
  `Papers.arxiv_2207_14767.isInformativeForModeDetection_after_at_most_n_add_m_add_one`,
  `Papers.arxiv_2207_14767.isInformativeForModeDetection_after_at_most_n_add_m_of_ne_zero`,
  `Papers.arxiv_2207_14767.modeDetection_x0_zero_counterexample`.

## Formalization notes

In `arXiv:2207.14767v2`, Corollary 3.6 (`\label{cor:at-most-n+m}`) states that the online data
generated by Algorithm 1 (`\label{alg:mode_detection}`) are informative for mode detection after at
most `n + m` time steps. At `t = 0`, however, the matrix `U_-^{\mathrm{on}}` is empty (`[]`), so
Algorithm 1 assigns `u(0) = 0`. When `x(0) = 0`, the first transition produces `x(1) = 0` and
appends the zero column `[0; 0]` to `[X_-^{\mathrm{on}}; U_-^{\mathrm{on}}]`, leaving its rank at
`0` after step `t = 0`. Consequently, full row rank `n + m` and mode detection can require
`n + m + 1` steps when `x(0) = 0`. `Papers.arxiv_2207_14767.modeDetection_x0_zero_counterexample`
exhibits a 1D instance (`n = 1, m = 1, p = 2, u_max = 1, x(0) = 0`) satisfying Assumptions 1 and
2 in
which both modes remain compatible at `t = n + m = 2`. The repaired general bound `t ≤ n + m + 1`
is proved in `Papers.arxiv_2207_14767.isInformativeForModeDetection_after_at_most_n_add_m_add_one`,
while `Papers.arxiv_2207_14767.isInformativeForModeDetection_after_at_most_n_add_m_of_ne_zero`
recovers the `t ≤ n + m` bound whenever `x(0) ≠ 0`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder InnerProductSpace

namespace Papers.arxiv_2207_14767

/-! ### Data Compatibility and Multi-Mode Assumptions -/

section CompatibilityAndAssumptions

/-- Two datasets `(X_plus₁, X_minus₁, U_minus₁)` and `(X_plus₂, X_minus₂, U_minus₂)` are
compatible if there exists a matrix pair `(A, B)` consistent with both datasets. -/
def AreCompatibleData {n m T₁ T₂ : ℕ}
    (X_plus₁ X_minus₁ : Matrix (Fin n) (Fin T₁) ℝ) (U_minus₁ : Matrix (Fin m) (Fin T₁) ℝ)
    (X_plus₂ X_minus₂ : Matrix (Fin n) (Fin T₂) ℝ) (U_minus₂ : Matrix (Fin m) (Fin T₂) ℝ) :
    Prop :=
  (consistentSystems X_plus₁ X_minus₁ U_minus₁ ∩
    consistentSystems X_plus₂ X_minus₂ U_minus₂).Nonempty

/-- Definitional expansion of `Papers.«arxiv-2207.14767».AreCompatibleData`. -/
lemma areCompatibleData_def {n m T₁ T₂ : ℕ}
    (X_plus₁ X_minus₁ : Matrix (Fin n) (Fin T₁) ℝ) (U_minus₁ : Matrix (Fin m) (Fin T₁) ℝ)
    (X_plus₂ X_minus₂ : Matrix (Fin n) (Fin T₂) ℝ) (U_minus₂ : Matrix (Fin m) (Fin T₂) ℝ) :
    AreCompatibleData X_plus₁ X_minus₁ U_minus₁ X_plus₂ X_minus₂ U_minus₂ =
      (consistentSystems X_plus₁ X_minus₁ U_minus₁ ∩
        consistentSystems X_plus₂ X_minus₂ U_minus₂).Nonempty := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».AreCompatibleData`. -/
@[simp, grind =]
lemma areCompatibleData_iff {n m T₁ T₂ : ℕ}
    {X_plus₁ X_minus₁ : Matrix (Fin n) (Fin T₁) ℝ} {U_minus₁ : Matrix (Fin m) (Fin T₁) ℝ}
    {X_plus₂ X_minus₂ : Matrix (Fin n) (Fin T₂) ℝ} {U_minus₂ : Matrix (Fin m) (Fin T₂) ℝ} :
    AreCompatibleData X_plus₁ X_minus₁ U_minus₁ X_plus₂ X_minus₂ U_minus₂ ↔
      (consistentSystems X_plus₁ X_minus₁ U_minus₁ ∩
        consistentSystems X_plus₂ X_minus₂ U_minus₂).Nonempty := Iff.rfl

/-- Symmetry of data compatibility. -/
lemma AreCompatibleData.symm {n m T₁ T₂ : ℕ}
    {X_plus₁ X_minus₁ : Matrix (Fin n) (Fin T₁) ℝ} {U_minus₁ : Matrix (Fin m) (Fin T₁) ℝ}
    {X_plus₂ X_minus₂ : Matrix (Fin n) (Fin T₂) ℝ} {U_minus₂ : Matrix (Fin m) (Fin T₂) ℝ}
    (h : AreCompatibleData X_plus₁ X_minus₁ U_minus₁ X_plus₂ X_minus₂ U_minus₂) :
    AreCompatibleData X_plus₂ X_minus₂ U_minus₂ X_plus₁ X_minus₁ U_minus₁ := by
  simpa only [areCompatibleData_iff, Set.inter_comm] using h

private lemma mem_consistentSystems_inter_iff_fromCols_eq {n m T₁ T₂ : ℕ}
    {X_plus₁ X_minus₁ : Matrix (Fin n) (Fin T₁) ℝ} {U_minus₁ : Matrix (Fin m) (Fin T₁) ℝ}
    {X_plus₂ X_minus₂ : Matrix (Fin n) (Fin T₂) ℝ} {U_minus₂ : Matrix (Fin m) (Fin T₂) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ consistentSystems X_plus₁ X_minus₁ U_minus₁ ∩
        consistentSystems X_plus₂ X_minus₂ U_minus₂ ↔
      fromCols X_plus₁ X_plus₂ =
        fromCols A B * fromRows (fromCols X_minus₁ X_minus₂) (fromCols U_minus₁ U_minus₂) := by
  rw [Set.mem_inter_iff, mem_consistentSystems_iff, mem_consistentSystems_iff,
    fromCols_mul_fromRows, mul_fromCols, mul_fromCols]
  have hsum :
      fromCols (A * X_minus₁) (A * X_minus₂) + fromCols (B * U_minus₁) (B * U_minus₂) =
        fromCols (A * X_minus₁ + B * U_minus₁) (A * X_minus₂ + B * U_minus₂) := by
    ext i (j | j) <;> simp
  rw [hsum, fromCols_ext_iff]

/-- Exact kernel-inclusion characterization of data compatibility: two datasets are compatible
if and only if the kernel of the concatenated regressor matrix `[X₋¹ X₋²; U₋¹ U₋²]` is contained
in the kernel of `[X₊¹ X₊²]`. -/
theorem areCompatibleData_iff_ker_le {n m T₁ T₂ : ℕ}
    {X_plus₁ X_minus₁ : Matrix (Fin n) (Fin T₁) ℝ} {U_minus₁ : Matrix (Fin m) (Fin T₁) ℝ}
    {X_plus₂ X_minus₂ : Matrix (Fin n) (Fin T₂) ℝ} {U_minus₂ : Matrix (Fin m) (Fin T₂) ℝ} :
    AreCompatibleData X_plus₁ X_minus₁ U_minus₁ X_plus₂ X_minus₂ U_minus₂ ↔
      LinearMap.ker
          (fromRows (fromCols X_minus₁ X_minus₂) (fromCols U_minus₁ U_minus₂)).mulVecLin ≤
        LinearMap.ker (fromCols X_plus₁ X_plus₂).mulVecLin := by
  let D : Matrix (Fin n ⊕ Fin m) (Fin T₁ ⊕ Fin T₂) ℝ :=
    fromRows (fromCols X_minus₁ X_minus₂) (fromCols U_minus₁ U_minus₂)
  let Y : Matrix (Fin n) (Fin T₁ ⊕ Fin T₂) ℝ := fromCols X_plus₁ X_plus₂
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨A, B⟩, hAB⟩ v hv
    rw [mem_consistentSystems_inter_iff_fromCols_eq] at hAB
    have hDv : D *ᵥ v = 0 := hv
    change (fromCols X_plus₁ X_plus₂) *ᵥ v = 0
    rw [hAB, ← mulVec_mulVec]
    change (fromCols A B) *ᵥ (D *ᵥ v) = 0
    rw [hDv, mulVec_zero]
  · intro hker
    let f := D.mulVecLin
    let g := Y.mulVecLin
    let q : ((Fin T₁ ⊕ Fin T₂ → ℝ) ⧸ LinearMap.ker f) →ₗ[ℝ] (Fin n → ℝ) :=
      (LinearMap.ker f).liftQ g hker
    let h₁ : LinearMap.range f →ₗ[ℝ] (Fin n → ℝ) :=
      q.comp f.quotKerEquivRange.symm.toLinearMap
    obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (LinearMap.range f)
    let P : (Fin n ⊕ Fin m → ℝ) →ₗ[ℝ] LinearMap.range f :=
      Submodule.projectionOnto (LinearMap.range f) W hcompl
    let C : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ := LinearMap.toMatrix' (h₁.comp P)
    have hCD : Y = C * D := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_apply', Matrix.toLin'_apply']
      refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
      change g v i = (Matrix.toLin' C (f v)) i
      rw [show C = LinearMap.toMatrix' (h₁ ∘ₗ P) from rfl, Matrix.toLin'_toMatrix']
      have hPv : P (f v) = ⟨f v, LinearMap.mem_range_self f v⟩ :=
        Submodule.projectionOnto_apply_left hcompl ⟨f v, LinearMap.mem_range_self f v⟩
      have hquot : f.quotKerEquivRange.symm ⟨f v, LinearMap.mem_range_self f v⟩ =
          (LinearMap.ker f).mkQ v := by
        apply f.quotKerEquivRange.injective
        simp
      simp only [LinearMap.comp_apply, hPv, h₁, LinearEquiv.coe_coe, hquot, q]
      rfl
    refine ⟨(C.toCols₁, C.toCols₂), ?_⟩
    rw [mem_consistentSystems_inter_iff_fromCols_eq, fromCols_toCols]
    exact hCD

/-- Multi-mode initialization hypothesis: every mode `(A i, B i)` is controllable and distinct
modes have incompatible initialization datasets. -/
def HasControllableIncompatibleInit {n m p : ℕ} {T : Fin p → ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ) : Prop :=
  (∀ i : Fin p, Matrix.IsControllable (A i) (B i)) ∧
    ∀ i j : Fin p, i ≠ j →
      ¬ AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
          (X_plus j) (X_minus j) (U_minus j)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».HasControllableIncompatibleInit`. -/
lemma hasControllableIncompatibleInit_def {n m p : ℕ} {T : Fin p → ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ) :
    HasControllableIncompatibleInit A B X_plus X_minus U_minus =
      ((∀ i : Fin p, Matrix.IsControllable (A i) (B i)) ∧
        ∀ i j : Fin p, i ≠ j →
          ¬ AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
              (X_plus j) (X_minus j) (U_minus j)) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».HasControllableIncompatibleInit`. -/
@[simp, grind =]
lemma hasControllableIncompatibleInit_iff {n m p : ℕ} {T : Fin p → ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ} :
    HasControllableIncompatibleInit A B X_plus X_minus U_minus ↔
      (∀ i : Fin p, Matrix.IsControllable (A i) (B i)) ∧
        ∀ i j : Fin p, i ≠ j →
          ¬ AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
              (X_plus j) (X_minus j) (U_minus j) := Iff.rfl

/-- Consistency of each true mode `(A i, B i)` with its initialization dataset. -/
def IsConsistentModeInit {n m p : ℕ} {T : Fin p → ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ) : Prop :=
  ∀ i : Fin p, (A i, B i) ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsConsistentModeInit`. -/
lemma isConsistentModeInit_def {n m p : ℕ} {T : Fin p → ℕ}
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (B : Fin p → Matrix (Fin n) (Fin m) ℝ)
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ) :
    IsConsistentModeInit A B X_plus X_minus U_minus =
      (∀ i : Fin p, (A i, B i) ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i)) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsConsistentModeInit`. -/
@[simp, grind =]
lemma isConsistentModeInit_iff {n m p : ℕ} {T : Fin p → ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ} :
    IsConsistentModeInit A B X_plus X_minus U_minus ↔
      ∀ i : Fin p, (A i, B i) ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) := Iff.rfl

/-- Initialization datasets `{(X_plus i, X_minus i, U_minus i)}` and online data
`(X_plus_on, X_minus_on, U_minus_on)` are informative for mode detection if there is a unique
mode index `i : Fin p` compatible with the online data. -/
def IsInformativeForModeDetection {n m p T_on : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (X_plus_on X_minus_on : Matrix (Fin n) (Fin T_on) ℝ)
    (U_minus_on : Matrix (Fin m) (Fin T_on) ℝ) : Prop :=
  ∃! i : Fin p,
    AreCompatibleData (X_plus i) (X_minus i) (U_minus i) X_plus_on X_minus_on U_minus_on

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsInformativeForModeDetection`. -/
lemma isInformativeForModeDetection_def {n m p T_on : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (X_plus_on X_minus_on : Matrix (Fin n) (Fin T_on) ℝ)
    (U_minus_on : Matrix (Fin m) (Fin T_on) ℝ) :
    IsInformativeForModeDetection X_plus X_minus U_minus X_plus_on X_minus_on U_minus_on =
      (∃! i : Fin p,
        AreCompatibleData (X_plus i) (X_minus i) (U_minus i) X_plus_on X_minus_on U_minus_on) :=
  rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsInformativeForModeDetection`. -/
@[simp, grind =]
lemma isInformativeForModeDetection_iff {n m p T_on : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {X_plus_on X_minus_on : Matrix (Fin n) (Fin T_on) ℝ}
    {U_minus_on : Matrix (Fin m) (Fin T_on) ℝ} :
    IsInformativeForModeDetection X_plus X_minus U_minus X_plus_on X_minus_on U_minus_on ↔
      ∃! i : Fin p,
        AreCompatibleData (X_plus i) (X_minus i) (U_minus i) X_plus_on X_minus_on U_minus_on :=
  Iff.rfl

end CompatibilityAndAssumptions

/-! ### Experiment-Design Kernel Lemma and Rank Increment -/

section ExperimentDesign

/-- When `(A, B)` is controllable, `X_plus = A * X_minus + B * U_minus` has image contained in
the image of `X_minus`, and `[X_minus; U_minus]` has rank strictly less than `n + m`, there
exists a vector `(ξ, η)` in the left kernel of `[X_minus; U_minus]` with `η ≠ 0`. -/
theorem exists_ker_snd_ne_zero_of_isControllable {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    (hctrl : Matrix.IsControllable A B)
    (hcons : X_plus = A * X_minus + B * U_minus)
    (hrange : LinearMap.range X_plus.mulVecLin ≤ LinearMap.range X_minus.mulVecLin)
    (hrank : (fromRows X_minus U_minus).rank < n + m) :
    ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ), X_minusᵀ *ᵥ ξ + U_minusᵀ *ᵥ η = 0 ∧ η ≠ 0 := by
  by_contra hno
  push Not at hno
  let D : Matrix (Fin n ⊕ Fin m) (Fin T) ℝ := fromRows X_minus U_minus
  let E := EuclideanSpace ℝ (Fin n ⊕ Fin m)
  let W : Submodule ℝ E := LinearMap.range D.toEuclideanLin
  have hadj : ∀ (v : EuclideanSpace ℝ (Fin T)) (z : E),
      ⟪D.toEuclideanLin v, z⟫_ℝ = ⟪v, Dᵀ.toEuclideanLin z⟫_ℝ := fun v z ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change z.ofLp ⬝ᵥ (D *ᵥ v.ofLp) = (Dᵀ *ᵥ z.ofLp) ⬝ᵥ v.ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have hW_orth : Wᗮ = LinearMap.ker Dᵀ.toEuclideanLin := by
    ext z
    rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
    refine ⟨fun hz ↦ ?_, fun hz y ⟨v, hv⟩ ↦ by rw [← hv, hadj, hz, inner_zero_right]⟩
    refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
    have hz' := hz (D.toEuclideanLin (Dᵀ.toEuclideanLin z)) ⟨Dᵀ.toEuclideanLin z, rfl⟩
    rwa [hadj] at hz'
  have hzero_u_mem : ∀ u : Fin m → ℝ, ((0 : Fin n → ℝ) ⊕ᵥ u) ∈ LinearMap.range D.mulVecLin := by
    intro u
    let z : E := WithLp.toLp 2 ((0 : Fin n → ℝ) ⊕ᵥ u)
    have hz_orth : z ∈ Wᗮᗮ := by
      rw [hW_orth, Submodule.mem_orthogonal]
      intro k hk
      rw [LinearMap.mem_ker] at hk
      have hk_mv : Dᵀ *ᵥ k.ofLp = 0 := congrArg WithLp.ofLp hk
      let ξ : Fin n → ℝ := k.ofLp ∘ Sum.inl
      let η : Fin m → ℝ := k.ofLp ∘ Sum.inr
      have hk_eq : X_minusᵀ *ᵥ ξ + U_minusᵀ *ᵥ η = 0 := by
        simpa only [D, transpose_fromRows, fromCols_mulVec] using hk_mv
      have hη0 : η = 0 := hno ξ η hk_eq
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change k.ofLp ⬝ᵥ ((0 : Fin n → ℝ) ⊕ᵥ u) = 0
      rw [show k.ofLp = ξ ⊕ᵥ η from (Sum.elim_comp_inl_inr k.ofLp).symm,
        sumElim_dotProduct_sumElim, dotProduct_zero, hη0, zero_dotProduct, add_zero]
    rw [W.orthogonal_orthogonal] at hz_orth
    rcases hz_orth with ⟨v, hv⟩
    exact ⟨v.ofLp, congrArg WithLp.ofLp hv⟩
  have hB_le : LinearMap.range B.mulVecLin ≤ LinearMap.range X_minus.mulVecLin := by
    rintro y ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := hzero_u_mem u
    have hv' : D *ᵥ v = (0 : Fin n → ℝ) ⊕ᵥ u := hv
    have hXv : X_minus *ᵥ v = 0 := by
      simpa only [D, fromRows_mulVec, Sum.elim_comp_inl] using congrArg (fun f ↦ f ∘ Sum.inl) hv'
    have hUv : U_minus *ᵥ v = u := by
      simpa only [D, fromRows_mulVec, Sum.elim_comp_inr] using congrArg (fun f ↦ f ∘ Sum.inr) hv'
    have hXp : X_plus *ᵥ v = B *ᵥ u := by
      rw [hcons, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hXv, hUv, mulVec_zero, zero_add]
    change B *ᵥ u ∈ LinearMap.range X_minus.mulVecLin
    rw [← hXp]
    exact hrange ⟨v, rfl⟩
  have hA_inv : Submodule.map A.mulVecLin (LinearMap.range X_minus.mulVecLin) ≤
      LinearMap.range X_minus.mulVecLin := by
    rintro y ⟨x, ⟨v, rfl⟩, rfl⟩
    have hXp : X_plus *ᵥ v = A *ᵥ (X_minus *ᵥ v) + B *ᵥ (U_minus *ᵥ v) := by
      rw [hcons, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    change A *ᵥ (X_minus *ᵥ v) ∈ LinearMap.range X_minus.mulVecLin
    rw [eq_sub_of_add_eq hXp.symm]
    exact sub_mem (hrange ⟨v, rfl⟩) (hB_le ⟨U_minus *ᵥ v, rfl⟩)
  have hreach_le : Matrix.reachableSubmodule A B ≤ LinearMap.range X_minus.mulVecLin := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    induction k with
    | zero => simpa only [pow_zero, Matrix.one_mul] using hB_le
    | succ k ih =>
      rintro y ⟨u, rfl⟩
      change (A ^ (k + 1) * B) *ᵥ u ∈ LinearMap.range X_minus.mulVecLin
      rw [pow_succ', Matrix.mul_assoc, ← mulVec_mulVec]
      exact hA_inv ⟨(A ^ k * B) *ᵥ u, ih ⟨u, rfl⟩, rfl⟩
  rw [Matrix.isControllable_iff] at hctrl
  rw [hctrl, top_le_iff] at hreach_le
  have hD_top : LinearMap.range D.mulVecLin = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    let y : Fin n → ℝ := z ∘ Sum.inl
    let u : Fin m → ℝ := z ∘ Sum.inr
    obtain ⟨v₁, hv₁⟩ := (Submodule.eq_top_iff'.mp hreach_le) y
    obtain ⟨v₂, hv₂⟩ := hzero_u_mem (u - U_minus *ᵥ v₁)
    refine ⟨v₁ + v₂, ?_⟩
    have hv₁' : X_minus *ᵥ v₁ = y := hv₁
    have hv₂' : D *ᵥ v₂ = (0 : Fin n → ℝ) ⊕ᵥ (u - U_minus *ᵥ v₁) := hv₂
    have hD1 : D *ᵥ v₁ = y ⊕ᵥ (U_minus *ᵥ v₁) := by
      simpa only [D, fromRows_mulVec] using congrArg (fun f ↦ f ⊕ᵥ (U_minus *ᵥ v₁)) hv₁'
    rw [mulVecLin_apply, mulVec_add, hD1, hv₂']
    ext (i | j) <;> simp [y, u]
  have hD_rank : D.rank = n + m := by
    rw [Matrix.rank, hD_top, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin]
  have hrank' : D.rank < n + m := hrank
  omega

private lemma rank_fromCols_replicateCol_eq_add_one_aux {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) {v : α → ℝ} (hv : v ∉ LinearMap.range M.mulVecLin) :
    (fromCols M (replicateCol (Fin 1) v)).rank = M.rank + 1 := by
  let N := fromCols M (replicateCol (Fin 1) v)
  have hrep : ∀ y : Fin 1 → ℝ, (replicateCol (Fin 1) v) *ᵥ y = (y 0) • v := fun y ↦ by
    ext i
    simp [mulVec, dotProduct, replicateCol, mul_comm]
  have hrange :
      LinearMap.range N.mulVecLin = LinearMap.range M.mulVecLin ⊔ Submodule.span ℝ {v} := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro z ⟨w, rfl⟩
      rw [mulVecLin_apply, fromCols_mulVec, hrep]
      exact Submodule.add_mem_sup ⟨w ∘ Sum.inl, rfl⟩
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    · rintro z ⟨x, rfl⟩
      refine ⟨x ⊕ᵥ 0, ?_⟩
      simp [N]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨0 ⊕ᵥ (fun _ ↦ 1), ?_⟩
      simp [N, hrep]
  have hdisj : LinearMap.range M.mulVecLin ⊓ Submodule.span ℝ {v} = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hzM, hzv⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hzv
    rcases hzv with ⟨a, rfl⟩
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      apply hv
      have hmem : v = a⁻¹ • (a • v) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      rw [hmem]
      exact Submodule.smul_mem _ a⁻¹ hzM
  have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ Submodule.zero_mem _)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M.mulVecLin) (Submodule.span ℝ {v})
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv_ne] at hdim
  rw [Matrix.rank, hrange, hdim, ← Matrix.rank]

/-- Appending a column `v` not in the column space of `M` increases the rank of `M` by `1`. -/
theorem rank_fromCols_replicateCol_eq_add_one {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    {v : Fin r → ℝ} (hv : v ∉ LinearMap.range M.mulVecLin) :
    (fromCols M (replicateCol (Fin 1) v)).rank = M.rank + 1 :=
  rank_fromCols_replicateCol_eq_add_one_aux M hv

/-- If `(A, B)` is consistent with `(X_plus, X_minus, U_minus)` and `[X_minus; U_minus]` has full
row rank `n + m`, then `(A, B)` is the unique consistent system. -/
theorem consistentSystems_eq_singleton_of_rank_eq {n m T : ℕ}
    {X_plus X_minus : Matrix (Fin n) (Fin T) ℝ} {U_minus : Matrix (Fin m) (Fin T) ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    (hAB : (A, B) ∈ consistentSystems X_plus X_minus U_minus)
    (hrank : (fromRows X_minus U_minus).rank = n + m) :
    consistentSystems X_plus X_minus U_minus = {(A, B)} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨hAB, fun ⟨A', B'⟩ hAB' ↦ ?_⟩
  rw [mem_consistentSystems_iff] at hAB hAB'
  let D : Matrix (Fin n ⊕ Fin m) (Fin T) ℝ := fromRows X_minus U_minus
  have hDT_rank : Dᵀ.rank = Fintype.card (Fin n ⊕ Fin m) := by
    rw [rank_transpose, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact hrank
  have hinj : Function.Injective Dᵀ.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective Dᵀ).mp hDT_rank
  have hdiff : fromCols (A' - A) (B' - B) * D = 0 := by
    rw [fromCols_mul_fromRows, Matrix.sub_mul, Matrix.sub_mul]
    have heq : A' * X_minus + B' * U_minus = A * X_minus + B * U_minus := hAB'.symm.trans hAB
    calc A' * X_minus - A * X_minus + (B' * U_minus - B * U_minus)
        = (A' * X_minus + B' * U_minus) - (A * X_minus + B * U_minus) := by abel
      _ = 0 := by rw [heq, sub_self]
  have hDT_mul : Dᵀ * (fromCols (A' - A) (B' - B))ᵀ = 0 := by
    rw [← transpose_mul, hdiff, transpose_zero]
  have hC_zero : fromCols (A' - A) (B' - B) = 0 := by
    rw [← transpose_transpose (fromCols (A' - A) (B' - B)), transpose_eq_zero]
    ext k j
    have hcol : Dᵀ *ᵥ (fromCols (A' - A) (B' - B))ᵀ.col j = Dᵀ *ᵥ 0 := by
      ext i
      have hij := congrFun₂ hDT_mul i j
      simpa [Matrix.mul_apply, mulVec, dotProduct] using hij
    exact congrFun (hinj hcol) k
  have h1 : A' - A = 0 := by
    ext i j
    simpa only [fromCols_apply_inl, Matrix.zero_apply] using congrFun₂ hC_zero i (Sum.inl j)
  have h2 : B' - B = 0 := by
    ext i j
    simpa only [fromCols_apply_inr, Matrix.zero_apply] using congrFun₂ hC_zero i (Sum.inr j)
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

/-- Under pairwise incompatibility and full row rank `n + m` of the online regressor matrix, a
mode is compatible with the online data if and only if it equals the true active mode `θ`. -/
theorem areCompatibleData_iff_eq_of_rank_eq {n m p T_on : ℕ} {T : Fin p → ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {X_plus_on X_minus_on : Matrix (Fin n) (Fin T_on) ℝ}
    {U_minus_on : Matrix (Fin m) (Fin T_on) ℝ} {θ : Fin p}
    (hincomp : ∀ i j : Fin p, i ≠ j →
      ¬ AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
          (X_plus j) (X_minus j) (U_minus j))
    (hinit : (A θ, B θ) ∈ consistentSystems (X_plus θ) (X_minus θ) (U_minus θ))
    (hon : (A θ, B θ) ∈ consistentSystems X_plus_on X_minus_on U_minus_on)
    (hrank : (fromRows X_minus_on U_minus_on).rank = n + m) (i : Fin p) :
    AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
      X_plus_on X_minus_on U_minus_on ↔ i = θ := by
  have hsing := consistentSystems_eq_singleton_of_rank_eq hon hrank
  rw [areCompatibleData_iff, hsing]
  refine ⟨fun ⟨P, hP_init, hP_on⟩ ↦ ?_, fun hi ↦ ?_⟩
  · rw [Set.mem_singleton_iff] at hP_on
    subst hP_on
    by_contra hne
    exact hincomp i θ hne ⟨(A θ, B θ), hP_init, hinit⟩
  · rw [hi]
    exact ⟨(A θ, B θ), hinit, rfl⟩

/-- Under pairwise incompatibility, consistency of mode `θ`, and full row rank `n + m` of the
online regressor matrix, the online data are informative for mode detection. -/
theorem isInformativeForModeDetection_of_rank_eq {n m p T_on : ℕ} {T : Fin p → ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {X_plus_on X_minus_on : Matrix (Fin n) (Fin T_on) ℝ}
    {U_minus_on : Matrix (Fin m) (Fin T_on) ℝ} {θ : Fin p}
    (hincomp : ∀ i j : Fin p, i ≠ j →
      ¬ AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
          (X_plus j) (X_minus j) (U_minus j))
    (hinit : (A θ, B θ) ∈ consistentSystems (X_plus θ) (X_minus θ) (U_minus θ))
    (hon : (A θ, B θ) ∈ consistentSystems X_plus_on X_minus_on U_minus_on)
    (hrank : (fromRows X_minus_on U_minus_on).rank = n + m) :
    IsInformativeForModeDetection X_plus X_minus U_minus X_plus_on X_minus_on U_minus_on := by
  have hiff := areCompatibleData_iff_eq_of_rank_eq hincomp hinit hon hrank
  exact ⟨θ, (hiff θ).mpr rfl, fun i hi ↦ (hiff i).mp hi⟩

end ExperimentDesign

/-! ### Online Trajectory Data, Mode-Detection Inputs, and Matching Modes -/

section OnlineModeDetection

/-- Online past state matrix `[x(0) ⋯ x(t - 1)]` extracted from `x : ℕ → Fin n → ℝ`. -/
def onlineXMinus {n : ℕ} (x : ℕ → Fin n → ℝ) (t : ℕ) : Matrix (Fin n) (Fin t) ℝ :=
  Matrix.of fun i j ↦ x j.1 i

/-- Definitional expansion of `Papers.«arxiv-2207.14767».onlineXMinus`. -/
lemma onlineXMinus_def {n : ℕ} (x : ℕ → Fin n → ℝ) (t : ℕ) :
    onlineXMinus x t = Matrix.of fun i j ↦ x j.1 i := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2207.14767».onlineXMinus`. -/
@[simp, grind =]
lemma onlineXMinus_apply {n : ℕ} (x : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) (j : Fin t) :
    onlineXMinus x t i j = x j.1 i := rfl

/-- Online shifted state matrix `[x(1) ⋯ x(t)]` extracted from `x : ℕ → Fin n → ℝ`. -/
def onlineXPlus {n : ℕ} (x : ℕ → Fin n → ℝ) (t : ℕ) : Matrix (Fin n) (Fin t) ℝ :=
  Matrix.of fun i j ↦ x (j.1 + 1) i

/-- Definitional expansion of `Papers.«arxiv-2207.14767».onlineXPlus`. -/
lemma onlineXPlus_def {n : ℕ} (x : ℕ → Fin n → ℝ) (t : ℕ) :
    onlineXPlus x t = Matrix.of fun i j ↦ x (j.1 + 1) i := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2207.14767».onlineXPlus`. -/
@[simp, grind =]
lemma onlineXPlus_apply {n : ℕ} (x : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin n) (j : Fin t) :
    onlineXPlus x t i j = x (j.1 + 1) i := rfl

/-- Online input matrix `[u(0) ⋯ u(t - 1)]` extracted from `u : ℕ → Fin m → ℝ`. -/
def onlineUMinus {m : ℕ} (u : ℕ → Fin m → ℝ) (t : ℕ) : Matrix (Fin m) (Fin t) ℝ :=
  Matrix.of fun i j ↦ u j.1 i

/-- Definitional expansion of `Papers.«arxiv-2207.14767».onlineUMinus`. -/
lemma onlineUMinus_def {m : ℕ} (u : ℕ → Fin m → ℝ) (t : ℕ) :
    onlineUMinus u t = Matrix.of fun i j ↦ u j.1 i := rfl

/-- Entrywise evaluation of `Papers.«arxiv-2207.14767».onlineUMinus`. -/
@[simp, grind =]
lemma onlineUMinus_apply {m : ℕ} (u : ℕ → Fin m → ℝ) (t : ℕ) (i : Fin m) (j : Fin t) :
    onlineUMinus u t i j = u j.1 i := rfl

/-- Consistency of `(A, B)` with online data up to time `t` is equivalent to satisfying the
state transition equation `x (k + 1) = A *ᵥ x k + B *ᵥ u k` for all `k < t`. -/
theorem mem_consistentSystems_online_iff {n m : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {t : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} :
    (A, B) ∈ consistentSystems (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t) ↔
      ∀ k < t, x (k + 1) = A *ᵥ x k + B *ᵥ u k := by
  rw [mem_consistentSystems_iff]
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · ext i
    simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun₂ h i ⟨k, hk⟩
  · ext i j
    simpa [Matrix.mul_apply, mulVec, dotProduct] using congrFun (h j.1 j.2) i

/-- The set of systems consistent with online trajectory data is antitone in the horizon `t`. -/
theorem consistentSystems_online_antitone {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    Antitone fun t ↦ consistentSystems (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t) := by
  intro t₁ t₂ hle P hP
  rw [mem_consistentSystems_online_iff] at hP ⊢
  exact fun k hk ↦ hP k (lt_of_lt_of_le hk hle)

/-- Compatibility of a fixed dataset with online trajectory data is antitone in the horizon `t`. -/
theorem areCompatibleData_online_antitone {n m T₁ : ℕ}
    {X_plus₁ X_minus₁ : Matrix (Fin n) (Fin T₁) ℝ} {U_minus₁ : Matrix (Fin m) (Fin T₁) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (hcompat : AreCompatibleData X_plus₁ X_minus₁ U_minus₁
      (onlineXPlus x t₂) (onlineXMinus x t₂) (onlineUMinus u t₂)) :
    AreCompatibleData X_plus₁ X_minus₁ U_minus₁
      (onlineXPlus x t₁) (onlineXMinus x t₁) (onlineUMinus u t₁) := by
  rw [areCompatibleData_iff] at hcompat ⊢
  exact hcompat.mono (Set.inter_subset_inter_right _ (consistentSystems_online_antitone x u h))

/-- Mode-detection input law at time step `t`. -/
def IsModeDetectionInput {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (u_max : ℝ) (t : ℕ) : Prop :=
  @ite Prop
    (0 < t ∧ x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin ∧
      ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
        (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0)
    (Classical.propDecidable _)
    (‖WithLp.toLp 2 (u t)‖ ≤ u_max ∧
      ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
        (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0 ∧
          ξ ⬝ᵥ x t + η ⬝ᵥ u t ≠ 0)
    (u t = 0)

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsModeDetectionInput`. -/
lemma isModeDetectionInput_def {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (u_max : ℝ) (t : ℕ) :
    IsModeDetectionInput x u u_max t =
      @ite Prop
        (0 < t ∧ x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin ∧
          ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
            (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0)
        (Classical.propDecidable _)
        (‖WithLp.toLp 2 (u t)‖ ≤ u_max ∧
          ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
            (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0 ∧
              ξ ⬝ᵥ x t + η ⬝ᵥ u t ≠ 0)
        (u t = 0) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsModeDetectionInput`. -/
@[simp, grind =]
lemma isModeDetectionInput_iff {n m : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {u_max : ℝ} {t : ℕ} :
    IsModeDetectionInput x u u_max t ↔
      @ite Prop
        (0 < t ∧ x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin ∧
          ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
            (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0)
        (Classical.propDecidable _)
        (‖WithLp.toLp 2 (u t)‖ ≤ u_max ∧
          ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
            (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0 ∧
              ξ ⬝ᵥ x t + η ⬝ᵥ u t ≠ 0)
        (u t = 0) := Iff.rfl

/-- Whenever `0 ≤ u_max`, a mode-detection input satisfies the Euclidean norm bound `≤ u_max`. -/
theorem IsModeDetectionInput.norm_le {n m : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {u_max : ℝ} {t : ℕ} (h : IsModeDetectionInput x u u_max t) (hu : 0 ≤ u_max) :
    ‖WithLp.toLp 2 (u t)‖ ≤ u_max := by
  rw [isModeDetectionInput_iff] at h
  split_ifs at h
  · exact h.1
  · simp [h, hu]

/-- When `(A, B)` is controllable, generates `(x, u)` up to `t`, and the online regressor matrix
has rank `< n + m`, the kernel-existence clause in `IsModeDetectionInput` is redundant, matching
the exact guard `0 < t ∧ x t ∈ range (onlineXMinus x t)`. -/
theorem isModeDetectionInput_iff_of_rank_lt {n m : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {u_max : ℝ} {t : ℕ}
    (hctrl : Matrix.IsControllable A B)
    (hstep : ∀ k < t, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hrank : (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank < n + m) :
    IsModeDetectionInput x u u_max t ↔
      @ite Prop (0 < t ∧ x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin)
        (Classical.propDecidable _)
        (‖WithLp.toLp 2 (u t)‖ ≤ u_max ∧
          ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
            (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0 ∧
              ξ ⬝ᵥ x t + η ⬝ᵥ u t ≠ 0)
        (u t = 0) := by
  rw [isModeDetectionInput_iff]
  have hcond_iff :
      (0 < t ∧ x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin ∧
        ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
          (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0) ↔
        (0 < t ∧ x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin) := by
    refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨ht_pos, hxt⟩ ↦ ⟨ht_pos, hxt, ?_⟩⟩
    have hrange_plus : LinearMap.range (onlineXPlus x t).mulVecLin ≤
        LinearMap.range (onlineXMinus x t).mulVecLin := by
      rw [Matrix.range_mulVecLin, Submodule.span_le]
      rintro y ⟨j, rfl⟩
      rcases lt_or_eq_of_le (Nat.add_one_le_of_lt j.2) with hj_lt | hj_eq
      · refine ⟨Pi.single ⟨j.1 + 1, hj_lt⟩ 1, ?_⟩
        ext i; simp [mulVec, dotProduct, onlineXPlus, onlineXMinus, Pi.single_apply]
      · change x (j.1 + 1) ∈ LinearMap.range (onlineXMinus x t).mulVecLin
        rwa [hj_eq]
    have hcons : onlineXPlus x t = A * onlineXMinus x t + B * onlineUMinus u t :=
      mem_consistentSystems_iff.mp (mem_consistentSystems_online_iff.mpr hstep)
    exact exists_ker_snd_ne_zero_of_isControllable hctrl hcons hrange_plus hrank
  by_cases h : 0 < t ∧ x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin
  · rw [ite_eq_left (hcond_iff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hcond_iff.mp h), ite_eq_right h]

/-- The finite set of mode indices compatible with the online trajectory up to time `t`. -/
def matchingModes {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) : Finset (Fin p) :=
  @Finset.filter (Fin p)
    (fun i ↦ AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
      (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t))
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `Papers.«arxiv-2207.14767».matchingModes`. -/
lemma matchingModes_def {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    matchingModes X_plus X_minus U_minus x u t =
      @Finset.filter (Fin p)
        (fun i ↦ AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
          (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t))
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `Papers.«arxiv-2207.14767».matchingModes`. -/
@[simp, grind =]
lemma mem_matchingModes_iff {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {t : ℕ} {i : Fin p} :
    i ∈ matchingModes X_plus X_minus U_minus x u t ↔
      AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
        (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t) := by
  classical
  simp [matchingModes_def]

/-- At `t = 0`, if every mode's initialization dataset admits at least one consistent system, all
modes belong to `Papers.«arxiv-2207.14767».matchingModes`. -/
theorem matchingModes_zero {n m p : ℕ} {T : Fin p → ℕ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    (h_ne : ∀ i : Fin p, (consistentSystems (X_plus i) (X_minus i) (U_minus i)).Nonempty)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    matchingModes X_plus X_minus U_minus x u 0 = Finset.univ := by
  ext i
  rw [mem_matchingModes_iff, areCompatibleData_iff]
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨⟨A₀, B₀⟩, hAB₀⟩ := h_ne i
  refine ⟨(A₀, B₀), hAB₀, ?_⟩
  rw [mem_consistentSystems_online_iff]
  intro k hk
  omega

/-- Step-by-step update of `Papers.«arxiv-2207.14767».matchingModes`: a candidate mode survives step
  `t`
if and only if it was in `matchingModes ... t` and satisfies the kernel inclusion condition at
`t + 1`. -/
theorem matchingModes_succ {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (t : ℕ) :
    matchingModes X_plus X_minus U_minus x u (t + 1) =
      @Finset.filter (Fin p)
        (fun i ↦ LinearMap.ker
            (fromRows (fromCols (X_minus i) (onlineXMinus x (t + 1)))
              (fromCols (U_minus i) (onlineUMinus u (t + 1)))).mulVecLin ≤
          LinearMap.ker (fromCols (X_plus i) (onlineXPlus x (t + 1))).mulVecLin)
        (Classical.decPred _) (matchingModes X_plus X_minus U_minus x u t) := by
  classical
  ext i
  simp only [Finset.mem_filter, mem_matchingModes_iff, ← areCompatibleData_iff_ker_le]
  exact ⟨fun h ↦ ⟨areCompatibleData_online_antitone (Nat.le_succ t) h, h⟩, fun h ↦ h.2⟩

/-- `Papers.«arxiv-2207.14767».matchingModes` is antitone in the time horizon `t`. -/
theorem matchingModes_antitone {n m p : ℕ} {T : Fin p → ℕ}
    (X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ)
    (U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    Antitone (matchingModes X_plus X_minus U_minus x u) := by
  intro t₁ t₂ hle i hi
  rw [mem_matchingModes_iff] at hi ⊢
  exact areCompatibleData_online_antitone hle hi

/-- A trajectory `(x, u)` generated by system `(A, B)` under the mode-detection input law with
bound `u_max`. -/
def IsModeDetectionTrajectory {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (u_max : ℝ) : Prop :=
  (∀ t : ℕ, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧ ∀ t : ℕ, IsModeDetectionInput x u u_max t

/-- Definitional expansion of `Papers.«arxiv-2207.14767».IsModeDetectionTrajectory`. -/
lemma isModeDetectionTrajectory_def {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (u_max : ℝ) :
    IsModeDetectionTrajectory x u A B u_max =
      ((∀ t : ℕ, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        ∀ t : ℕ, IsModeDetectionInput x u u_max t) := rfl

/-- Characterization of `Papers.«arxiv-2207.14767».IsModeDetectionTrajectory`. -/
@[simp, grind =]
lemma isModeDetectionTrajectory_iff {n m : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {u_max : ℝ} :
    IsModeDetectionTrajectory x u A B u_max ↔
      (∀ t : ℕ, x (t + 1) = A *ᵥ x t + B *ᵥ u t) ∧
        ∀ t : ℕ, IsModeDetectionInput x u u_max t := Iff.rfl

private def chooseModeDetectionInput {n m : ℕ} (u_max : ℝ) (t : ℕ)
    (X_m : Matrix (Fin n) (Fin t) ℝ) (U_m : Matrix (Fin m) (Fin t) ℝ) (xt : Fin n → ℝ) :
    Fin m → ℝ :=
  @dite (Fin m → ℝ)
    (0 < t ∧ xt ∈ LinearMap.range X_m.mulVecLin ∧
      ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ), X_mᵀ *ᵥ ξ + U_mᵀ *ᵥ η = 0 ∧ η ≠ 0)
    (Classical.propDecidable _)
    (fun h ↦
      let ξ := Classical.choose h.2.2
      let η := Classical.choose (Classical.choose_spec h.2.2)
      @ite (Fin m → ℝ) (ξ ⬝ᵥ xt = 0) (Classical.propDecidable _)
        ((u_max / ‖WithLp.toLp 2 η‖) • η)
        0)
    (fun _ ↦ 0)

private lemma chooseModeDetectionInput_spec {n m : ℕ} {u_max : ℝ} (hu_max : 0 < u_max)
    (t : ℕ) (X_m : Matrix (Fin n) (Fin t) ℝ) (U_m : Matrix (Fin m) (Fin t) ℝ)
    (xt : Fin n → ℝ) :
    let ut := chooseModeDetectionInput u_max t X_m U_m xt
    @ite Prop
      (0 < t ∧ xt ∈ LinearMap.range X_m.mulVecLin ∧
        ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ), X_mᵀ *ᵥ ξ + U_mᵀ *ᵥ η = 0 ∧ η ≠ 0)
      (Classical.propDecidable _)
      (‖WithLp.toLp 2 ut‖ ≤ u_max ∧
        ∃ (ξ : Fin n → ℝ) (η : Fin m → ℝ),
          X_mᵀ *ᵥ ξ + U_mᵀ *ᵥ η = 0 ∧ η ≠ 0 ∧ ξ ⬝ᵥ xt + η ⬝ᵥ ut ≠ 0)
      (ut = 0) := by
  classical
  dsimp only [chooseModeDetectionInput]
  split_ifs with h hdot
  · set ξ := Classical.choose h.2.2
    set η := Classical.choose (Classical.choose_spec h.2.2)
    have hξη := Classical.choose_spec (Classical.choose_spec h.2.2)
    have hη_lp : WithLp.toLp 2 η ≠ 0 := fun h0 ↦ hξη.2 (congrArg WithLp.ofLp h0)
    have hη_norm : 0 < ‖WithLp.toLp 2 η‖ := norm_pos_iff.mpr hη_lp
    have hη_dot : 0 < η ⬝ᵥ η := by
      refine lt_of_le_of_ne (dotProduct_self_star_nonneg η) fun h0 ↦ hξη.2 ?_
      exact dotProduct_star_self_eq_zero.mp (by simpa only [star_trivial] using h0.symm)
    refine ⟨?_, ξ, η, hξη.1, hξη.2, ?_⟩
    · have hsmul : WithLp.toLp 2 ((u_max / ‖WithLp.toLp 2 η‖) • η) =
          (u_max / ‖WithLp.toLp 2 η‖) • WithLp.toLp 2 η := rfl
      rw [hsmul, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hu_max hη_norm), div_mul_cancel₀ _ hη_norm.ne']
    · rw [hdot, zero_add, dotProduct_smul, smul_eq_mul]
      exact (mul_pos (div_pos hu_max hη_norm) hη_dot).ne'
  · set ξ := Classical.choose h.2.2
    set η := Classical.choose (Classical.choose_spec h.2.2)
    have hξη := Classical.choose_spec (Classical.choose_spec h.2.2)
    refine ⟨?_, ξ, η, hξη.1, hξη.2, ?_⟩
    · simp [hu_max.le]
    · simpa only [dotProduct_zero, add_zero] using hdot
  · rfl

private def modeDetectionPrefix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u_max : ℝ) :
    ℕ → (ℕ → Fin n → ℝ) × (ℕ → Fin m → ℝ)
  | 0 => (fun _ ↦ x₀, fun _ ↦ 0)
  | t + 1 =>
    let p := modeDetectionPrefix A B x₀ u_max t
    let X_m : Matrix (Fin n) (Fin t) ℝ := Matrix.of fun i j ↦ p.1 j.1 i
    let U_m : Matrix (Fin m) (Fin t) ℝ := Matrix.of fun i j ↦ p.2 j.1 i
    let ut := chooseModeDetectionInput u_max t X_m U_m (p.1 t)
    (fun k ↦ if k ≤ t then p.1 k else A *ᵥ p.1 t + B *ᵥ ut,
      fun k ↦ if k < t then p.2 k else ut)

private lemma modeDetectionPrefix_fst_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u_max : ℝ) {k t₁ t₂ : ℕ}
    (hk : k ≤ t₁) (ht : t₁ ≤ t₂) :
    (modeDetectionPrefix A B x₀ u_max t₂).1 k = (modeDetectionPrefix A B x₀ u_max t₁).1 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : (modeDetectionPrefix A B x₀ u_max (t₁ + d + 1)).1 k =
        (modeDetectionPrefix A B x₀ u_max (t₁ + d)).1 k := by
      simp only [modeDetectionPrefix]
      split_ifs <;> first | rfl | omega
    rw [hstep, ih (by omega)]

private lemma modeDetectionPrefix_snd_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u_max : ℝ) {k t₁ t₂ : ℕ}
    (hk : k < t₁) (ht : t₁ ≤ t₂) :
    (modeDetectionPrefix A B x₀ u_max t₂).2 k = (modeDetectionPrefix A B x₀ u_max t₁).2 k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc]
    have hstep : (modeDetectionPrefix A B x₀ u_max (t₁ + d + 1)).2 k =
        (modeDetectionPrefix A B x₀ u_max (t₁ + d)).2 k := by
      simp only [modeDetectionPrefix]
      split_ifs <;> first | rfl | omega
    rw [hstep, ih (by omega)]

/-- For any matrices `(A, B)`, initial state `x₀`, and positive input bound `u_max > 0`, there
exists an online state-input trajectory `(x, u)` starting at `x 0 = x₀` that follows the
mode-detection input law. -/
theorem exists_modeDetectionTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u_max : ℝ) (hu_max : 0 < u_max) :
    ∃ (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ),
      x 0 = x₀ ∧ IsModeDetectionTrajectory x u A B u_max := by
  let x : ℕ → Fin n → ℝ := fun k ↦ (modeDetectionPrefix A B x₀ u_max k).1 k
  let u : ℕ → Fin m → ℝ := fun k ↦ (modeDetectionPrefix A B x₀ u_max (k + 1)).2 k
  refine ⟨x, u, rfl, ?_⟩
  rw [isModeDetectionTrajectory_iff]
  have hx_mat : ∀ t : ℕ,
      onlineXMinus x t = Matrix.of fun i j ↦ (modeDetectionPrefix A B x₀ u_max t).1 j.1 i := by
    intro t
    ext i j
    exact congrFun (modeDetectionPrefix_fst_eq A B x₀ u_max le_rfl j.2.le).symm i
  have hu_mat : ∀ t : ℕ,
      onlineUMinus u t = Matrix.of fun i j ↦ (modeDetectionPrefix A B x₀ u_max t).2 j.1 i := by
    intro t
    ext i j
    exact congrFun (modeDetectionPrefix_snd_eq A B x₀ u_max (Nat.lt_succ_self j.1) j.2).symm i
  have hu_val : ∀ t : ℕ,
      u t = chooseModeDetectionInput u_max t (onlineXMinus x t) (onlineUMinus u t) (x t) := by
    intro t
    rw [hx_mat t, hu_mat t]
    simp only [u, x, modeDetectionPrefix, lt_self_iff_false, ↓reduceIte]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hnot : ¬ t + 1 ≤ t := by omega
    have hsucc : x (t + 1) =
        A *ᵥ (modeDetectionPrefix A B x₀ u_max t).1 t +
          B *ᵥ chooseModeDetectionInput u_max t
            (Matrix.of fun i j ↦ (modeDetectionPrefix A B x₀ u_max t).1 j.1 i)
            (Matrix.of fun i j ↦ (modeDetectionPrefix A B x₀ u_max t).2 j.1 i)
            ((modeDetectionPrefix A B x₀ u_max t).1 t) := by
      simp only [x, modeDetectionPrefix, hnot, ↓reduceIte]
    rw [hsucc, ← hx_mat t, ← hu_mat t, ← hu_val t]
  · rw [isModeDetectionInput_iff, hu_val t]
    exact chooseModeDetectionInput_spec hu_max t (onlineXMinus x t) (onlineUMinus u t) (x t)

end OnlineModeDetection

/-! ### Finite-Time Mode Detection, Counterexample, and `Fin 2` Witness -/

section FiniteTimeModeDetection

private lemma onlineData_fromCols_equiv {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (t : ℕ) :
    (fromRows (onlineXMinus x (t + 1)) (onlineUMinus u (t + 1))).submatrix id finSumFinEquiv =
      fromCols (fromRows (onlineXMinus x t) (onlineUMinus u t))
        (replicateCol (Fin 1) (x t ⊕ᵥ u t)) := by
  ext (i | i) (j | j) <;> simp [finSumFinEquiv, replicateCol]

private lemma rank_onlineData_mono {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) :
    Monotone fun t ↦ (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank := by
  intro t₁ t₂ hle
  have hsub : fromRows (onlineXMinus x t₁) (onlineUMinus u t₁) =
      (fromRows (onlineXMinus x t₂) (onlineUMinus u t₂)).submatrix id (Fin.castLE hle) := by
    ext (i | i) j <;> simp
  dsimp only
  rw [hsub]
  exact rank_submatrix_le _ _ _

private lemma rank_onlineData_add_one_of_prefix {n m : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {u_max : ℝ} {t : ℕ}
    (hstep : ∀ k < t, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hin_t : IsModeDetectionInput x u u_max t)
    (hctrl : Matrix.IsControllable A B)
    (hlt : (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank < n + m)
    (ht0 : 0 < t ∨ x 0 ≠ 0) :
    (fromRows (onlineXMinus x (t + 1)) (onlineUMinus u (t + 1))).rank =
      (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank + 1 := by
  let D := fromRows (onlineXMinus x t) (onlineUMinus u t)
  have hnot : (x t ⊕ᵥ u t) ∉ LinearMap.range D.mulVecLin := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have hx0 : x 0 ≠ 0 := by simpa using ht0
      rintro ⟨v, hv⟩
      have h0 : (0 : Fin n → ℝ) = x 0 := by
        simpa [D] using congrArg (fun f ↦ f ∘ Sum.inl) hv
      exact hx0 h0.symm
    · by_cases hxt : x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin
      · have hrange_plus : LinearMap.range (onlineXPlus x t).mulVecLin ≤
            LinearMap.range (onlineXMinus x t).mulVecLin := by
          rw [Matrix.range_mulVecLin, Submodule.span_le]
          rintro y ⟨j, rfl⟩
          have hj : j.1 + 1 ≤ t := j.2
          rcases lt_or_eq_of_le hj with hj_lt | hj_eq
          · refine ⟨Pi.single ⟨j.1 + 1, hj_lt⟩ 1, ?_⟩
            ext i
            simp [mulVec, dotProduct, onlineXPlus, onlineXMinus, Pi.single_apply]
          · change x (j.1 + 1) ∈ LinearMap.range (onlineXMinus x t).mulVecLin
            rw [hj_eq]
            exact hxt
        have hcons : onlineXPlus x t = A * onlineXMinus x t + B * onlineUMinus u t := by
          rw [← mem_consistentSystems_iff, mem_consistentSystems_online_iff]
          exact hstep
        have hex := exists_ker_snd_ne_zero_of_isControllable hctrl hcons hrange_plus hlt
        have hin := hin_t
        rw [isModeDetectionInput_iff,
          ite_eq_left_of_eq_true _ _ (eq_true ⟨ht_pos, hxt, hex⟩)] at hin
        obtain ⟨ξ, η, hker, _, hne0⟩ := hin.2
        rintro ⟨v, hv⟩
        have hXv : onlineXMinus x t *ᵥ v = x t := by
          simpa [D] using congrArg (fun f ↦ f ∘ Sum.inl) hv
        have hUv : onlineUMinus u t *ᵥ v = u t := by
          simpa [D] using congrArg (fun f ↦ f ∘ Sum.inr) hv
        apply hne0
        calc ξ ⬝ᵥ x t + η ⬝ᵥ u t
            = ξ ⬝ᵥ (onlineXMinus x t *ᵥ v) + η ⬝ᵥ (onlineUMinus u t *ᵥ v) := by
                rw [hXv, hUv]
          _ = ((onlineXMinus x t)ᵀ *ᵥ ξ) ⬝ᵥ v + ((onlineUMinus u t)ᵀ *ᵥ η) ⬝ᵥ v := by
                rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_mulVec, ← mulVec_transpose]
          _ = ((onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η) ⬝ᵥ v :=
                (add_dotProduct _ _ _).symm
          _ = 0 := by rw [hker, zero_dotProduct]
      · rintro ⟨v, hv⟩
        apply hxt
        refine ⟨v, ?_⟩
        simpa [D] using congrArg (fun f ↦ f ∘ Sum.inl) hv
  have hsub_rank : (fromRows (onlineXMinus x (t + 1)) (onlineUMinus u (t + 1))).rank =
      ((fromRows (onlineXMinus x (t + 1)) (onlineUMinus u (t + 1))).submatrix id
        finSumFinEquiv).rank :=
    (rank_submatrix _ (Equiv.refl _) finSumFinEquiv).symm
  rw [hsub_rank, onlineData_fromCols_equiv]
  change (fromCols D (replicateCol (Fin 1) (x t ⊕ᵥ u t))).rank = D.rank + 1
  exact rank_fromCols_replicateCol_eq_add_one_aux D hnot

/-- At any step `t` with `0 < t` or `x 0 ≠ 0`, if the online regressor matrix `[X₋; U₋]` has
rank strictly below `n + m` and the active mode `(A, B)` is controllable, the mode-detection
trajectory increases its rank by `1` at step `t + 1`. -/
theorem rank_onlineData_add_one_of_lt {n m : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {u_max : ℝ}
    (htraj : IsModeDetectionTrajectory x u A B u_max)
    (hctrl : Matrix.IsControllable A B) {t : ℕ}
    (hlt : (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank < n + m)
    (ht0 : 0 < t ∨ x 0 ≠ 0) :
    (fromRows (onlineXMinus x (t + 1)) (onlineUMinus u (t + 1))).rank =
      (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank + 1 := by
  rw [isModeDetectionTrajectory_iff] at htraj
  exact rank_onlineData_add_one_of_prefix (fun k _ ↦ htraj.1 k) (htraj.2 t) hctrl hlt ht0

private lemma rank_onlineData_le_add {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (t : ℕ) :
    (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank ≤ n + m := by
  calc (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank
      ≤ Fintype.card (Fin n ⊕ Fin m) := rank_le_card_height _
    _ = n + m := by simp

private lemma rank_onlineData_at_add_of_step_prefix {n m : ℕ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u_max : ℝ} (t₀ : ℕ)
    (hstep : ∀ k < t₀ + (n + m), x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hin : ∀ k < n + m, IsModeDetectionInput x u u_max (t₀ + k))
    (hctrl : Matrix.IsControllable A B) (ht₀ : 0 < t₀ ∨ x 0 ≠ 0) :
    (fromRows (onlineXMinus x (t₀ + (n + m))) (onlineUMinus u (t₀ + (n + m)))).rank = n + m := by
  have hinv : ∀ k ≤ n + m,
      (fromRows (onlineXMinus x (t₀ + k)) (onlineUMinus u (t₀ + k))).rank = n + m ∨
        k ≤ (fromRows (onlineXMinus x (t₀ + k)) (onlineUMinus u (t₀ + k))).rank := by
    intro k hk
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      have hk_lt : k < n + m := hk
      rw [← Nat.add_assoc]
      rcases ih (Nat.le_of_lt hk_lt) with hk_eq | hk_le
      · left
        have hle := rank_onlineData_le_add x u (t₀ + k + 1)
        have hmono := rank_onlineData_mono x u (Nat.le_add_right (t₀ + k) 1)
        dsimp only at hmono
        omega
      · rcases lt_or_ge (fromRows (onlineXMinus x (t₀ + k)) (onlineUMinus u (t₀ + k))).rank
            (n + m) with hlt | hge
        · have hstep0 : 0 < t₀ + k ∨ x 0 ≠ 0 :=
            ht₀.elim (fun h ↦ Or.inl (by omega)) Or.inr
          have hinc := rank_onlineData_add_one_of_prefix
            (fun j hj ↦ hstep j (by omega)) (hin k hk_lt) hctrl hlt hstep0
          right
          omega
        · left
          have hle := rank_onlineData_le_add x u (t₀ + k + 1)
          have hmono := rank_onlineData_mono x u (Nat.le_add_right (t₀ + k) 1)
          dsimp only at hmono
          omega
  have hle := rank_onlineData_le_add x u (t₀ + (n + m))
  rcases hinv (n + m) le_rfl with h_eq | h_ge
  · exact h_eq
  · omega

private lemma rank_onlineData_at_add_of_step {n m : ℕ} {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {u_max : ℝ}
    (htraj : IsModeDetectionTrajectory x u A B u_max) (hctrl : Matrix.IsControllable A B)
    (t₀ : ℕ) (ht₀ : 0 < t₀ ∨ x 0 ≠ 0) :
    (fromRows (onlineXMinus x (t₀ + (n + m))) (onlineUMinus u (t₀ + (n + m)))).rank = n + m := by
  rw [isModeDetectionTrajectory_iff] at htraj
  exact rank_onlineData_at_add_of_step_prefix t₀
    (fun k _ ↦ htraj.1 k) (fun k _ ↦ htraj.2 (t₀ + k)) hctrl ht₀

/-- Finite-horizon mode identification lemma: if a prefix of length `n + m + 1` obeys the active
mode `(A θ, B θ)` and the mode-detection input law, then `matchingModes` at horizon `n + m + 1`
is `{θ}` and the online data are informative for mode detection. -/
theorem matchingModes_eq_singleton_at_add_of_prefix {n m p : ℕ} {T : Fin p → ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {u_max : ℝ} {θ : Fin p}
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (hstep : ∀ k < n + m + 1, x (k + 1) = A θ *ᵥ x k + B θ *ᵥ u k)
    (hin : ∀ k < n + m + 1, IsModeDetectionInput x u u_max k) :
    IsInformativeForModeDetection X_plus X_minus U_minus
        (onlineXPlus x (n + m + 1)) (onlineXMinus x (n + m + 1))
        (onlineUMinus u (n + m + 1)) ∧
      matchingModes X_plus X_minus U_minus x u (n + m + 1) = {θ} := by
  rw [hasControllableIncompatibleInit_iff] at hinit2
  rw [isConsistentModeInit_iff] at hcons
  have hrank :
      (fromRows (onlineXMinus x (n + m + 1)) (onlineUMinus u (n + m + 1))).rank = n + m := by
    have hr := rank_onlineData_at_add_of_step_prefix 1
      (fun k hk ↦ hstep k (by omega)) (fun k hk ↦ hin (1 + k) (by omega))
      (hinit2.1 θ) (Or.inl Nat.one_pos)
    rwa [Nat.add_comm 1 (n + m)] at hr
  have hon :
      (A θ, B θ) ∈ consistentSystems (onlineXPlus x (n + m + 1))
        (onlineXMinus x (n + m + 1)) (onlineUMinus u (n + m + 1)) :=
    mem_consistentSystems_online_iff.mpr hstep
  refine ⟨isInformativeForModeDetection_of_rank_eq hinit2.2 (hcons θ) hon hrank, ?_⟩
  ext i
  rw [mem_matchingModes_iff, Finset.mem_singleton]
  exact areCompatibleData_iff_eq_of_rank_eq hinit2.2 (hcons θ) hon hrank i

private lemma modeDetection_stabilizes_from_rank_eq {n m p : ℕ} {T : Fin p → ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {u_max : ℝ} {θ : Fin p}
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (htraj : IsModeDetectionTrajectory x u (A θ) (B θ) u_max)
    {t : ℕ} (hrank : (fromRows (onlineXMinus x t) (onlineUMinus u t)).rank = n + m) :
    IsInformativeForModeDetection X_plus X_minus U_minus
        (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t) ∧
      matchingModes X_plus X_minus U_minus x u t = {θ} ∧
      ∀ s ≥ t,
        IsInformativeForModeDetection X_plus X_minus U_minus
            (onlineXPlus x s) (onlineXMinus x s) (onlineUMinus u s) ∧
          matchingModes X_plus X_minus U_minus x u s = {θ} := by
  rw [hasControllableIncompatibleInit_iff] at hinit2
  rw [isConsistentModeInit_iff] at hcons
  rw [isModeDetectionTrajectory_iff] at htraj
  have hon : ∀ s : ℕ,
      (A θ, B θ) ∈ consistentSystems (onlineXPlus x s) (onlineXMinus x s) (onlineUMinus u s) :=
    fun s ↦ mem_consistentSystems_online_iff.mpr fun k _ ↦ htraj.1 k
  have hcompat_all : ∀ s : ℕ,
      AreCompatibleData (X_plus θ) (X_minus θ) (U_minus θ)
        (onlineXPlus x s) (onlineXMinus x s) (onlineUMinus u s) :=
    fun s ↦ ⟨(A θ, B θ), hcons θ, hon s⟩
  have hmatch_t : matchingModes X_plus X_minus U_minus x u t = {θ} := by
    ext i
    rw [mem_matchingModes_iff, Finset.mem_singleton]
    exact areCompatibleData_iff_eq_of_rank_eq hinit2.2 (hcons θ) (hon t) hrank i
  have hinfo_t := isInformativeForModeDetection_of_rank_eq hinit2.2 (hcons θ) (hon t) hrank
  refine ⟨hinfo_t, hmatch_t, fun s hs ↦ ?_⟩
  have hsub := matchingModes_antitone X_plus X_minus U_minus x u hs
  have hθ_mem : θ ∈ matchingModes X_plus X_minus U_minus x u s :=
    mem_matchingModes_iff.mpr (hcompat_all s)
  have hmatch_s : matchingModes X_plus X_minus U_minus x u s = {θ} := by
    ext i
    rw [Finset.mem_singleton]
    refine ⟨fun hi ↦ ?_, fun hi ↦ hi ▸ hθ_mem⟩
    have hi_t := hsub hi
    rwa [hmatch_t, Finset.mem_singleton] at hi_t
  refine ⟨⟨θ, hcompat_all s, fun i hi ↦ ?_⟩, hmatch_s⟩
  have hi_mem : i ∈ matchingModes X_plus X_minus U_minus x u s :=
    mem_matchingModes_iff.mpr hi
  rwa [hmatch_s, Finset.mem_singleton] at hi_mem

/-- Repaired finite-time mode detection theorem: under controllability, pairwise incompatibility,
consistency of initialization data, and a mode-detection trajectory for mode `θ`, the online data
are informative for mode detection and uniquely identify `θ` after at most `n + m + 1` steps. -/
theorem isInformativeForModeDetection_after_at_most_n_add_m_add_one
    {n m p : ℕ} {T : Fin p → ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {u_max : ℝ} {θ : Fin p}
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (htraj : IsModeDetectionTrajectory x u (A θ) (B θ) u_max) :
    ∃ t ≤ n + m + 1,
      IsInformativeForModeDetection X_plus X_minus U_minus
        (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t) ∧
      matchingModes X_plus X_minus U_minus x u t = {θ} ∧
      IsInformativeForModeDetection X_plus X_minus U_minus
        (onlineXPlus x (n + m + 1)) (onlineXMinus x (n + m + 1))
        (onlineUMinus u (n + m + 1)) ∧
      ∀ s ≥ t, matchingModes X_plus X_minus U_minus x u s = {θ} := by
  have hctrl : Matrix.IsControllable (A θ) (B θ) :=
    (hasControllableIncompatibleInit_iff.mp hinit2).1 θ
  have hrank := rank_onlineData_at_add_of_step htraj hctrl 1 (Or.inl Nat.one_pos)
  rw [Nat.add_comm 1 (n + m)] at hrank
  obtain ⟨hinfo, hmatch, hge⟩ := modeDetection_stabilizes_from_rank_eq hinit2 hcons htraj hrank
  exact ⟨n + m + 1, le_rfl, hinfo, hmatch, hinfo, fun s hs ↦ (hge s hs).2⟩

/-- When the initial state satisfies `x 0 ≠ 0`, mode detection is guaranteed within at most
`n + m` steps. -/
theorem isInformativeForModeDetection_after_at_most_n_add_m_of_ne_zero
    {n m p : ℕ} {T : Fin p → ℕ}
    {A : Fin p → Matrix (Fin n) (Fin n) ℝ} {B : Fin p → Matrix (Fin n) (Fin m) ℝ}
    {X_plus X_minus : ∀ i : Fin p, Matrix (Fin n) (Fin (T i)) ℝ}
    {U_minus : ∀ i : Fin p, Matrix (Fin m) (Fin (T i)) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ} {u_max : ℝ} {θ : Fin p}
    (hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus)
    (hcons : IsConsistentModeInit A B X_plus X_minus U_minus)
    (htraj : IsModeDetectionTrajectory x u (A θ) (B θ) u_max)
    (hx0 : x 0 ≠ 0) :
    ∃ t ≤ n + m,
      IsInformativeForModeDetection X_plus X_minus U_minus
        (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t) ∧
      matchingModes X_plus X_minus U_minus x u t = {θ} ∧
      IsInformativeForModeDetection X_plus X_minus U_minus
        (onlineXPlus x (n + m)) (onlineXMinus x (n + m)) (onlineUMinus u (n + m)) ∧
      ∀ s ≥ t, matchingModes X_plus X_minus U_minus x u s = {θ} := by
  have hctrl : Matrix.IsControllable (A θ) (B θ) :=
    (hasControllableIncompatibleInit_iff.mp hinit2).1 θ
  have hrank := rank_onlineData_at_add_of_step htraj hctrl 0 (Or.inr hx0)
  rw [Nat.zero_add] at hrank
  obtain ⟨hinfo, hmatch, hge⟩ := modeDetection_stabilizes_from_rank_eq hinit2 hcons htraj hrank
  exact ⟨n + m, le_rfl, hinfo, hmatch, hinfo, fun s hs ↦ (hge s hs).2⟩

/-- Concrete 1D counterexample (`n = 1, m = 1, p = 2`) with contiguous initialization trajectories
`X`, `x 0 = 0`, `u_max = 1`, and `lam = 1 / 2`: all standing initialization and trajectory
assumptions hold, yet at step `t = n + m = 2` both modes remain compatible and the online data are
not informative for mode detection. -/
theorem modeDetection_x0_zero_counterexample :
    let T : Fin 2 → ℕ := fun _ ↦ 2
    let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun i ↦ if i = 0 then 0 else 1
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let X : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i + 1)) ℝ :=
      fun i ↦ Matrix.of fun _ j ↦
        if j.1 = 0 then (1 : ℝ)
        else if j.1 = 1 then (if i = 0 then 0 else 1)
        else (if i = 0 then 1 else 2)
    let X_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun i ↦ trajXMinus (X i)
    let X_plus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun i ↦ trajXPlus (X i)
    let U_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ :=
      fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (0 : ℝ) else 1
    let x : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 2 then (1 : ℝ) else 0
    let u : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 1 then (1 : ℝ) else 0
    IsModeDataInformative X_plus X_minus U_minus (1 / 2) ∧
      HasControllableIncompatibleInit A B X_plus X_minus U_minus ∧
      IsConsistentModeInit A B X_plus X_minus U_minus ∧
      x 0 = 0 ∧
      IsModeDetectionTrajectory x u (A 0) (B 0) 1 ∧
      ¬ IsInformativeForModeDetection X_plus X_minus U_minus
          (onlineXPlus x 2) (onlineXMinus x 2) (onlineUMinus u 2) ∧
      matchingModes X_plus X_minus U_minus x u 2 = Finset.univ := by
  intro T A B X X_minus X_plus U_minus x u
  have hcons : IsConsistentModeInit A B X_plus X_minus U_minus := by
    rw [isConsistentModeInit_iff]
    intro i
    rw [mem_consistentSystems_iff]
    ext a b
    (fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [T, X_plus, X_minus, X, U_minus, A, B]); norm_num
  have hsys_eq : ∀ (i : Fin 2) (A' B' : Matrix (Fin 1) (Fin 1) ℝ),
      (A', B') ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) →
        A' = A i ∧ B' = B i := by
    intro i A' B' hAB
    rw [mem_consistentSystems_iff] at hAB
    have h0 := congrFun₂ hAB 0 0
    have h1 := congrFun₂ hAB 0 1
    fin_cases i
    · simp [T, X_plus, X_minus, X, U_minus, Matrix.mul_apply] at h0 h1
      exact ⟨Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [A]; linarith,
        Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [B]; linarith⟩
    · simp [T, X_plus, X_minus, X, U_minus, Matrix.mul_apply] at h0 h1
      exact ⟨Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [A]; linarith,
        Matrix.ext fun a b ↦ by fin_cases a; fin_cases b; simp [B]; linarith⟩
  have hmode_info : IsModeDataInformative X_plus X_minus U_minus (1 / 2) := by
    rw [isModeDataInformative_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
    rw [isInformativeForUniformStabilization_iff]
    fin_cases i
    · refine ⟨0, 1, PosDef.one, fun A' B' hAB' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := hsys_eq 0 A' B' hAB'
      simp only [A, ↓reduceIte, Matrix.mul_zero, add_zero, transpose_zero, Matrix.le_iff, sub_zero]
      exact (PosSemidef.one (R := ℝ)).smul (by norm_num)
    · refine ⟨-1, 1, PosDef.one, fun A' B' hAB' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := hsys_eq 1 A' B' hAB'
      simp only [A, B, Fin.isValue, one_ne_zero, ↓reduceIte, Matrix.mul_neg, Matrix.mul_one,
        add_neg_cancel, transpose_zero, Matrix.zero_mul, Matrix.le_iff, sub_zero]
      exact (PosSemidef.one (R := ℝ)).smul (by norm_num)
  have hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus := by
    rw [hasControllableIncompatibleInit_iff]
    refine ⟨fun i ↦ ?_, fun i j hij hcomp ↦ ?_⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      have hv : (A i ^ 0 * B i) *ᵥ v = v := by simp [B]
      rw [← hv]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmodule (A i) (B i) 0 v
    · rw [areCompatibleData_iff] at hcomp
      obtain ⟨⟨A', B'⟩, hi, hj⟩ := hcomp
      have hA_eq : A i = A j := (hsys_eq i A' B' hi).1.symm.trans (hsys_eq j A' B' hj).1
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · simpa [A] using congrFun₂ hA_eq 0 0
      · simpa [A] using congrFun₂ hA_eq 0 0
      · exact hij rfl
  have hx0 : x 0 = 0 := by ext k; simp [x]
  have htraj : IsModeDetectionTrajectory x u (A 0) (B 0) 1 := by
    rw [isModeDetectionTrajectory_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · ext k
      simp only [A, B, ↓reduceIte, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, x, u]
      have hif : t + 1 = 2 ↔ t = 1 := by omega
      simp [hif]
    · rw [isModeDetectionInput_iff]
      rcases lt_trichotomy t 1 with ht0 | rfl | ht_gt
      · have ht_eq : t = 0 := by omega
        subst ht_eq
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))]
        ext k
        simp [u]
      · have hcond : 0 < (1 : ℕ) ∧ x 1 ∈ LinearMap.range (onlineXMinus x 1).mulVecLin ∧
            ∃ (ξ : Fin 1 → ℝ) (η : Fin 1 → ℝ),
              (onlineXMinus x 1)ᵀ *ᵥ ξ + (onlineUMinus u 1)ᵀ *ᵥ η = 0 ∧ η ≠ 0 := by
          refine ⟨Nat.one_pos, ⟨0, by ext k; simp [x]⟩, 0, fun _ ↦ 1, ?_, fun h0 ↦
              one_ne_zero (congrFun h0 0)⟩
          ext j
          fin_cases j
          simp [onlineXMinus, onlineUMinus, x, u, mulVec, dotProduct]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
        refine ⟨?_, 0, fun _ ↦ 1, ?_, fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
        · rw [EuclideanSpace.norm_eq]
          simp [u]
        · ext j
          fin_cases j
          simp [onlineXMinus, onlineUMinus, x, u, mulVec, dotProduct]
        · simp [x, u, dotProduct]
      · have hnot : ¬ (0 < t ∧ x t ∈ LinearMap.range (onlineXMinus x t).mulVecLin ∧
            ∃ (ξ : Fin 1 → ℝ) (η : Fin 1 → ℝ),
              (onlineXMinus x t)ᵀ *ᵥ ξ + (onlineUMinus u t)ᵀ *ᵥ η = 0 ∧ η ≠ 0) := by
          rcases eq_or_lt_of_le (show 2 ≤ t by omega) with rfl | ht3
          · rintro ⟨_, ⟨v, hv⟩, _⟩
            have hv0 : (onlineXMinus x 2 *ᵥ v) 0 = x 2 0 := congrFun hv 0
            have hzero : (onlineXMinus x 2 *ᵥ v) 0 = 0 := by
              simp [onlineXMinus, x, mulVec, dotProduct]
            rw [hzero] at hv0
            simp [x] at hv0
          · rintro ⟨_, _, ξ, η, hker, hη⟩
            have hcol1 := congrFun hker ⟨1, by omega⟩
            have hη0 : η 0 = 0 := by
              simpa [onlineXMinus, onlineUMinus, x, u, mulVec, dotProduct] using hcol1
            exact hη (funext fun i ↦ by fin_cases i; exact hη0)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        ext k
        simp [u, show t ≠ 1 by omega]
  have hcomp2 : ∀ i : Fin 2,
      AreCompatibleData (X_plus i) (X_minus i) (U_minus i)
        (onlineXPlus x 2) (onlineXMinus x 2) (onlineUMinus u 2) := by
    intro i
    refine ⟨(A i, B i), hcons i, ?_⟩
    rw [mem_consistentSystems_online_iff]
    intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      · ext a; simp [A, B, x, u, mulVec, dotProduct]
  have hnot_info : ¬ IsInformativeForModeDetection X_plus X_minus U_minus
      (onlineXPlus x 2) (onlineXMinus x 2) (onlineUMinus u 2) := by
    rw [isInformativeForModeDetection_iff]
    rintro ⟨i, _, hi⟩
    exact zero_ne_one ((hi 0 (hcomp2 0)).trans (hi 1 (hcomp2 1)).symm)
  have hmatch2 : matchingModes X_plus X_minus U_minus x u 2 = Finset.univ := by
    ext i
    rw [mem_matchingModes_iff]
    simpa only [Finset.mem_univ, iff_true] using hcomp2 i
  exact ⟨hmode_info, hinit2, hcons, hx0, htraj, hnot_info, hmatch2⟩

/-- Non-vacuity witness in dimension `n = 2, m = 1, p = 2` with `T = 2` from contiguous
initialization trajectories `X i : Matrix (Fin 2) (Fin 3) ℝ` (unidentifiable initialization
datasets) and `x 0 ≠ 0`: both uniform stabilizability and controllable pairwise-incompatible
initialization assumptions along with `IsConsistentModeInit` hold, a mode-detection trajectory
exists for mode `0`, and mode detection uniquely identifies mode `0` within at most `n + m = 3`
steps. -/
theorem modeDetection_witness_fin_two :
    let T : Fin 2 → ℕ := fun _ ↦ 2
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun m ↦ Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then (if m = 0 then (1 : ℝ) else 1 / 2) else 0
    let B : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ Matrix.of fun i _ ↦
      if i = 1 then (1 : ℝ) else 0
    let X : ∀ i : Fin 2, Matrix (Fin 2) (Fin (T i + 1)) ℝ := fun m ↦ Matrix.of fun r j ↦
      if r = 1 ∧ j.1 = 0 then (1 : ℝ)
      else if r = 0 ∧ j.1 = 1 then (if m = 0 then (1 : ℝ) else 1 / 2) else 0
    let X_minus : ∀ i : Fin 2, Matrix (Fin 2) (Fin (T i)) ℝ := fun i ↦ trajXMinus (X i)
    let U_minus : ∀ i : Fin 2, Matrix (Fin 1) (Fin (T i)) ℝ := fun _ ↦ 0
    let X_plus : ∀ i : Fin 2, Matrix (Fin 2) (Fin (T i)) ℝ := fun i ↦ trajXPlus (X i)
    IsModeDataInformative X_plus X_minus U_minus (1 / 2) ∧
      HasControllableIncompatibleInit A B X_plus X_minus U_minus ∧
      IsConsistentModeInit A B X_plus X_minus U_minus ∧
      ∃ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ),
        x 0 ≠ 0 ∧ IsModeDetectionTrajectory x u (A 0) (B 0) 1 ∧
        ∃ t ≤ 3,
          IsInformativeForModeDetection X_plus X_minus U_minus
            (onlineXPlus x t) (onlineXMinus x t) (onlineUMinus u t) ∧
          matchingModes X_plus X_minus U_minus x u t = {0} := by
  intro T A B X X_minus U_minus X_plus
  have hcons : IsConsistentModeInit A B X_plus X_minus U_minus := by
    rw [isConsistentModeInit_iff]
    intro i
    rw [mem_consistentSystems_iff]
    ext r s
    fin_cases i <;> fin_cases r <;> fin_cases s <;>
      simp [T, X_plus, X_minus, X, U_minus, A, Matrix.mul_apply]
  have hA_eq : ∀ (i : Fin 2) (A' : Matrix (Fin 2) (Fin 2) ℝ) (B' : Matrix (Fin 2) (Fin 1) ℝ),
      (A', B') ∈ consistentSystems (X_plus i) (X_minus i) (U_minus i) → A' = A i := by
    intro i A' B' hAB
    rw [mem_consistentSystems_iff] at hAB
    have h00 := congrFun₂ hAB 0 0
    have h01 := congrFun₂ hAB 0 1
    have h10 := congrFun₂ hAB 1 0
    have h11 := congrFun₂ hAB 1 1
    fin_cases i <;>
      · simp [T, X_plus, X_minus, X, U_minus, Matrix.mul_apply] at h00 h01 h10 h11
        ext r s
        fin_cases r <;> fin_cases s <;> simp [A] <;> linarith
  have hmode_info : IsModeDataInformative X_plus X_minus U_minus (1 / 2) := by
    rw [isModeDataInformative_iff]
    refine ⟨⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
    rw [isInformativeForUniformStabilization_iff]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    have hP : P.PosDef := PosDef.diagonal fun k ↦ by fin_cases k <;> norm_num
    refine ⟨0, P, hP, fun A' B' hAB' ↦ ?_⟩
    rw [hA_eq i A' B' hAB', Matrix.mul_zero, add_zero, Matrix.le_iff]
    have hdiff : (1 / 2 : ℝ) • P - (A i)ᵀ * P * A i =
        Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (1 / 2 : ℝ) else
          if i = 0 then 0 else 3 / 4) := by
      ext r s
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
      (fin_cases i <;> fin_cases r <;> fin_cases s <;> simp [P, A]); norm_num
    rw [hdiff]
    refine PosSemidef.diagonal fun k ↦ ?_
    fin_cases i <;> fin_cases k <;> norm_num
  have hinit2 : HasControllableIncompatibleInit A B X_plus X_minus U_minus := by
    rw [hasControllableIncompatibleInit_iff]
    refine ⟨fun i ↦ ?_, fun i j hij hcomp ↦ ?_⟩
    · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
      intro v
      let u₁ : Fin 1 → ℝ := fun _ ↦ if i = 0 then v 0 else 2 * v 0
      let u₀ : Fin 1 → ℝ := fun _ ↦ v 1
      have hv_decomp : v = (A i ^ 1 * B i) *ᵥ u₁ + (A i ^ 0 * B i) *ᵥ u₀ := by
        rw [pow_one, pow_zero, Matrix.one_mul]
        ext k
        simp only [Pi.add_apply, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_one]
        fin_cases i <;> fin_cases k <;> simp [A, B, u₁, u₀]
      rw [hv_decomp]
      exact add_mem
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule (A i) (B i) 1 u₁)
        (Matrix.pow_mul_mulVec_mem_reachableSubmodule (A i) (B i) 0 u₀)
    · rw [areCompatibleData_iff] at hcomp
      obtain ⟨⟨A', B'⟩, hi, hj⟩ := hcomp
      have heq := congrFun₂ ((hA_eq i A' B' hi).symm.trans (hA_eq j A' B' hj)) 0 1
      fin_cases i <;> fin_cases j <;> simp [A] at heq hij
  let x₀ : Fin 2 → ℝ := ![0, 1]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1
    simp [x₀] at h1
  obtain ⟨x, u, hx_init, htraj⟩ :=
    exists_modeDetectionTrajectory (A 0) (B 0) x₀ 1 one_pos
  have hx0_ne : x 0 ≠ 0 := by rwa [hx_init]
  obtain ⟨t, ht_le, hinfo, hmatch, _, _⟩ :=
    isInformativeForModeDetection_after_at_most_n_add_m_of_ne_zero
      hinit2 hcons htraj hx0_ne
  exact ⟨hmode_info, hinit2, hcons, x, u, hx0_ne, htraj, t, ht_le, hinfo, hmatch⟩

end FiniteTimeModeDetection

end Papers.arxiv_2207_14767
