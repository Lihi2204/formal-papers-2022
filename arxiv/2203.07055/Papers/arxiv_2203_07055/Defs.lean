module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Controllability.Gramian
public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.Controllability.Steering
public import PaperLib.Optimization.Control.Willems.Basic
public import PaperLib.Optimization.Control.Willems.FundamentalLemma
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Problem Setup, Disturbance Propagation, and Constraint Tightening Coefficients

Core definitions and algebraic/analytic lemmas for Section 2 and
Subsection 3.1 of Klöppelt, Berberich, Allgöwer, and Müller
(`arXiv:2203.07055v1`), including:

1. **Hypercube constraint sets**: `inDisturbanceBox`, `inInputBox`, `inStateBox`, `inOutputBox`
   using the canonical `Pi` `ℓ∞` norm on `n → ℝ`, `m → ℝ`, and `p → ℝ`.
2. **Pre-stabilized discrete-time LTI dynamics and cumulated disturbances**: `preStabMatrix`,
   `preStabInput`, `IsDisturbedStateTrajectory`, `disturbedStateStep`, `cumulatedDisturbance`,
   `undisturbedState`, and the measurement-noise extension `effDisturbanceWithMeasNoise`.
3. **Disturbance bounds, controllability gain, and data-driven Hankel constant**: `IsPowerBound`,
   `IsDisturbanceBound`, `canonicalPowerBound`, `canonicalDisturbanceBound`, `HasDeadbeatGain`
   (together with constructive existence `exists_hasDeadbeatGain_of_isControllable`),
   `hankelInputUndistState`, and `cPeConstant`.
4. **Constraint tightening coefficients**: `cAlpha`, `cSigma`, and the block-inductive state and
   input tightening sequences `aU`, `aAlpha`, `aSigma`, `aC`, `bU`, `bAlpha`, `bSigma`, `bC`,
   along with non-negativity and linear disturbance-bound scaling lemmas.

## Main declarations

- `inDisturbanceBox`, `inInputBox`, `inStateBox`, `inOutputBox`.
- `preStabMatrix`, `preStabInput`, `IsDisturbedStateTrajectory`, `disturbedStateStep`,
  `cumulatedDisturbance`, `undisturbedState`, `isLtiTrajectory_undisturbedState`,
  `effDisturbanceWithMeasNoise`.
- `IsPowerBound`, `IsDisturbanceBound`, `canonicalPowerBound`, `canonicalDisturbanceBound`,
  `norm_cumulatedDisturbance_le`, `HasDeadbeatGain`, `exists_hasDeadbeatGain_of_isControllable`,
  `hankelInputUndistState`, `cPeConstant`.
- `cAlpha`, `cSigma`, `aU`, `aAlpha`, `aSigma`, `aC`, `bU`, `bAlpha`, `bSigma`, `bC`.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`):
- , , : `preStabMatrix`,
  `preStabInput`, `IsDisturbedStateTrajectory`, `disturbedStateStep`.
- , , :
  `cumulatedDisturbance`, `undisturbedState`, `isLtiTrajectory_undisturbedState`,
  `effDisturbanceWithMeasNoise`.
- , , ,
  : `IsPowerBound`, `IsDisturbanceBound`, `canonicalPowerBound`,
  `canonicalDisturbanceBound`, `hankelInputUndistState`, `cPeConstant`, `HasDeadbeatGain`.
- , : `cAlpha`, `cSigma`, `aU`,
  `aAlpha`, `aSigma`, `aC`, `bU`, `bAlpha`, `bSigma`, `bC`.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix

/-! ### 1. Hypercube constraint sets -/

section Boxes

/-- Disturbance hypercube `𝕎 = {w ∈ ℝⁿ | ‖w‖_∞ ≤ w_max}`. -/
def inDisturbanceBox {n : Type*} [Fintype n] (wMax : ℝ) (w : n → ℝ) : Prop :=
  ‖w‖ ≤ wMax

@[simp, grind =]
lemma inDisturbanceBox_iff {n : Type*} [Fintype n] {wMax : ℝ} {w : n → ℝ} :
    inDisturbanceBox wMax w ↔ ‖w‖ ≤ wMax := Iff.rfl

/-- Input hypercube `𝕌 = {u ∈ ℝᵐ | ‖u‖_∞ ≤ u_max}`. -/
def inInputBox {m : Type*} [Fintype m] (uMax : ℝ) (u : m → ℝ) : Prop :=
  ‖u‖ ≤ uMax

@[simp, grind =]
lemma inInputBox_iff {m : Type*} [Fintype m] {uMax : ℝ} {u : m → ℝ} :
    inInputBox uMax u ↔ ‖u‖ ≤ uMax := Iff.rfl

/-- State hypercube `𝕏 = {x ∈ ℝⁿ | ‖x‖_∞ ≤ x_max}`. -/
def inStateBox {n : Type*} [Fintype n] (xMax : ℝ) (x : n → ℝ) : Prop :=
  ‖x‖ ≤ xMax

@[simp, grind =]
lemma inStateBox_iff {n : Type*} [Fintype n] {xMax : ℝ} {x : n → ℝ} :
    inStateBox xMax x ↔ ‖x‖ ≤ xMax := Iff.rfl

/-- Output hypercube `𝕐 = {y ∈ ℝᵖ | ‖y‖_∞ ≤ y_max}`. -/
def inOutputBox {p : Type*} [Fintype p] (yMax : ℝ) (y : p → ℝ) : Prop :=
  ‖y‖ ≤ yMax

@[simp, grind =]
lemma inOutputBox_iff {p : Type*} [Fintype p] {yMax : ℝ} {y : p → ℝ} :
    inOutputBox yMax y ↔ ‖y‖ ≤ yMax := Iff.rfl

end Boxes

/-! ### 2. Pre-stabilized dynamics and cumulated process disturbances -/

section PreStabBasic

/-- Pre-stabilized state transition matrix `A_K = A + B K`. -/
def preStabMatrix {n m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  A + B * K

theorem preStabMatrix_def {n m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) :
    preStabMatrix A B K = A + B * K := rfl

/-- Pre-stabilizing state-feedback control law `u = K x + ν`. -/
def preStabInput {n m : Type*} [Fintype n]
    (K : Matrix m n ℝ) (x : n → ℝ) (nu : m → ℝ) : m → ℝ :=
  K *ᵥ x + nu

theorem preStabInput_def {n m : Type*} [Fintype n]
    (K : Matrix m n ℝ) (x : n → ℝ) (nu : m → ℝ) :
    preStabInput K x nu = K *ᵥ x + nu := rfl

lemma preStabMatrix_mulVec_add_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (x : n → ℝ) (nu : m → ℝ) :
    preStabMatrix A B K *ᵥ x + B *ᵥ nu = A *ᵥ x + B *ᵥ preStabInput K x nu := by
  simp only [preStabMatrix, preStabInput, add_mulVec, mulVec_mulVec, mulVec_add, add_assoc]

/-- Trajectory relation `x_{k+1} = A_K x_k + B ν_k + w_k` on `{0, ..., T - 1}`. -/
def IsDisturbedStateTrajectory {n m : Type*} [Fintype n] [Fintype m]
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x : ℕ → n → ℝ) (nu : ℕ → m → ℝ) (w : ℕ → n → ℝ) (T : ℕ) : Prop :=
  ∀ k < T, x (k + 1) = A_K *ᵥ x k + B *ᵥ nu k + w k

/-- Recursive rollout of `x_{k+1} = A_K x_k + B ν_k + w_k` from `x₀`. -/
def disturbedStateStep {n m : Type*} [Fintype n] [Fintype m]
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (nu : ℕ → m → ℝ) (w : ℕ → n → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => A_K *ᵥ disturbedStateStep A_K B x₀ nu w k + B *ᵥ nu k + w k

@[simp, grind =]
lemma disturbedStateStep_zero {n m : Type*} [Fintype n] [Fintype m]
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (nu : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    disturbedStateStep A_K B x₀ nu w 0 = x₀ := rfl

@[simp, grind =]
lemma disturbedStateStep_succ {n m : Type*} [Fintype n] [Fintype m]
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (nu : ℕ → m → ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    disturbedStateStep A_K B x₀ nu w (k + 1) =
      A_K *ᵥ disturbedStateStep A_K B x₀ nu w k + B *ᵥ nu k + w k := rfl

lemma isDisturbedStateTrajectory_disturbedStateStep {n m : Type*} [Fintype n] [Fintype m]
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ)
    (x₀ : n → ℝ) (nu : ℕ → m → ℝ) (w : ℕ → n → ℝ) (T : ℕ) :
    IsDisturbedStateTrajectory A_K B (disturbedStateStep A_K B x₀ nu w) nu w T :=
  fun _ _ ↦ rfl

lemma IsDisturbedStateTrajectory.eq_disturbedStateStep {n m : Type*} [Fintype n] [Fintype m]
    {A_K : Matrix n n ℝ} {B : Matrix n m ℝ}
    {x : ℕ → n → ℝ} {nu : ℕ → m → ℝ} {w : ℕ → n → ℝ} {T : ℕ}
    (hx : IsDisturbedStateTrajectory A_K B x nu w T) {k : ℕ} (hk : k ≤ T) :
    x k = disturbedStateStep A_K B (x 0) nu w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hx k (by omega), ih (by omega), disturbedStateStep_succ]

end PreStabBasic

section CumulatedDisturbance

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Cumulated disturbance `d_k = ∑_{i=0}^{k-1} A_K^{k-1-i} w_i`. -/
def cumulatedDisturbance (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ) (k : ℕ) : n → ℝ :=
  ∑ i ∈ Finset.range k, (A_K ^ (k - 1 - i)) *ᵥ w i

theorem cumulatedDisturbance_def (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    cumulatedDisturbance A_K w k = ∑ i ∈ Finset.range k, (A_K ^ (k - 1 - i)) *ᵥ w i := rfl

@[simp, grind =]
lemma cumulatedDisturbance_zero (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ) :
    cumulatedDisturbance A_K w 0 = 0 := by
  simp [cumulatedDisturbance]

lemma cumulatedDisturbance_succ (A_K : Matrix n n ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    cumulatedDisturbance A_K w (k + 1) = A_K *ᵥ cumulatedDisturbance A_K w k + w k := by
  simp only [cumulatedDisturbance, Finset.sum_range_succ, mulVec_sum]
  have hlast : A_K ^ (k + 1 - 1 - k) *ᵥ w k = w k := by
    have : k + 1 - 1 - k = 0 := by omega
    rw [this, pow_zero, one_mulVec]
  rw [hlast]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hexp : k + 1 - 1 - i = (k - 1 - i) + 1 := by omega
  rw [hexp, pow_succ', mulVec_mulVec]

/-- Superposition of nominal undisturbed trajectory and cumulated process disturbance. -/
theorem disturbedStateStep_eq_controlTrajectory_add_cumulatedDisturbance
    {m : Type*} [Fintype m]
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ)
    (nu : ℕ → m → ℝ) (w : ℕ → n → ℝ) (k : ℕ) :
    disturbedStateStep A_K B x₀ nu w k =
      Matrix.controlTrajectory A_K B x₀ nu k + cumulatedDisturbance A_K w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [disturbedStateStep_succ, ih, Matrix.controlTrajectory_succ, cumulatedDisturbance_succ,
      mulVec_add]
    abel

/-- Undisturbed state trajectory `x̂_k^d = x_k^d - d_k^d`. -/
def undisturbedState (A_K : Matrix n n ℝ) (x w : ℕ → n → ℝ) (k : ℕ) : n → ℝ :=
  x k - cumulatedDisturbance A_K w k

theorem undisturbedState_def (A_K : Matrix n n ℝ) (x w : ℕ → n → ℝ) (k : ℕ) :
    undisturbedState A_K x w k = x k - cumulatedDisturbance A_K w k := rfl

lemma undisturbedState_zero (A_K : Matrix n n ℝ) (x w : ℕ → n → ℝ) :
    undisturbedState A_K x w 0 = x 0 := by
  simp [undisturbedState]

lemma undisturbedState_succ_of_isDisturbed {m : Type*} [Fintype m]
    {A_K : Matrix n n ℝ} {B : Matrix n m ℝ}
    {x : ℕ → n → ℝ} {nu : ℕ → m → ℝ} {w : ℕ → n → ℝ} {T : ℕ}
    (hx : IsDisturbedStateTrajectory A_K B x nu w T) {k : ℕ} (hk : k < T) :
    undisturbedState A_K x w (k + 1) = A_K *ᵥ undisturbedState A_K x w k + B *ᵥ nu k := by
  simp only [undisturbedState, hx k hk, cumulatedDisturbance_succ, mulVec_sub]
  abel

/-- The undisturbed data sequence `(ν^d, x̂^d, x̂^d)` is an exact noiseless LTI trajectory of
`(A_K, B, I_n, 0)` on `{0, ..., T}`. -/
theorem isLtiTrajectory_undisturbedState {m : Type*} [Fintype m]
    {A_K : Matrix n n ℝ} {B : Matrix n m ℝ}
    {x : ℕ → n → ℝ} {nu : ℕ → m → ℝ} {w : ℕ → n → ℝ} {T : ℕ}
    (hx : IsDisturbedStateTrajectory A_K B x nu w T) :
    Matrix.IsLtiTrajectory A_K B (1 : Matrix n n ℝ) 0
      (undisturbedState A_K x w) nu (undisturbedState A_K x w) (T + 1) :=
  ⟨fun k hk ↦ undisturbedState_succ_of_isDisturbed hx (by omega),
   fun k _ ↦ by simp⟩

/-- Effective cumulated disturbance under both process noise `w_k` and additive state
measurement noise `ε_k`. -/
def effDisturbanceWithMeasNoise {m : Type*} [Fintype m]
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (w eps : ℕ → n → ℝ) (k : ℕ) : n → ℝ :=
  eps k + cumulatedDisturbance A_K (fun i ↦ w i + (B * K) *ᵥ eps i) k

/-- Extension to state measurement noise: if `y_k = x_k + ε_k` and
`x_{k+1} = A x_k + B(K y_k + ν_k) + w_k`, then `y_k - d_k^{eff}` satisfies the exact
undisturbed pre-stabilized recurrence `z_{k+1} = A_K z_k + B ν_k`. -/
theorem sub_effDisturbanceWithMeasNoise_succ {m : Type*} [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (K : Matrix m n ℝ) {x y w eps : ℕ → n → ℝ} {nu : ℕ → m → ℝ} (k : ℕ)
    (hy0 : y k = x k + eps k) (hy1 : y (k + 1) = x (k + 1) + eps (k + 1))
    (hx : x (k + 1) = A *ᵥ x k + B *ᵥ preStabInput K (y k) (nu k) + w k) :
    (y (k + 1) - effDisturbanceWithMeasNoise (preStabMatrix A B K) B K w eps (k + 1)) =
      preStabMatrix A B K *ᵥ
        (y k - effDisturbanceWithMeasNoise (preStabMatrix A B K) B K w eps k) + B *ᵥ nu k := by
  ext i
  simp only [effDisturbanceWithMeasNoise, cumulatedDisturbance_succ, hy0, hy1, hx,
    preStabMatrix, preStabInput, add_mulVec, mulVec_add, mulVec_sub, mulVec_mulVec,
    Pi.add_apply, Pi.sub_apply]
  ring

end CumulatedDisturbance

/-! ### 3. System constants, operator norm bounds, and controllability gain -/

section SystemConstants

/-- Canonical `ℓ∞`-induced power bound `ρ_{A,k} = ‖A_K^k‖_∞`. -/
noncomputable def canonicalPowerBound {n : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (k : ℕ) : ℝ :=
  Matrix.maxRowL1Norm (A_K ^ k)

theorem canonicalPowerBound_def {n : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (k : ℕ) :
    canonicalPowerBound A_K k = Matrix.maxRowL1Norm (A_K ^ k) := rfl

/-- Canonical `ℓ∞`-induced disturbance bound `d̄_k = ∑_{i=0}^{k-1} ‖A_K^{k-1-i}‖_∞ w_max`. -/
noncomputable def canonicalDisturbanceBound {n : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (wMax : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, Matrix.maxRowL1Norm (A_K ^ (k - 1 - i)) * wMax

theorem canonicalDisturbanceBound_def {n : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (wMax : ℝ) (k : ℕ) :
    canonicalDisturbanceBound A_K wMax k =
      ∑ i ∈ Finset.range k, Matrix.maxRowL1Norm (A_K ^ (k - 1 - i)) * wMax := rfl

/-- Certificate that `ρ_{A,k} ≥ ‖A_K^k‖_∞` for all `k`. -/
def IsPowerBound {n : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (rhoA : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Matrix.maxRowL1Norm (A_K ^ k) ≤ rhoA k

/-- Certificate that `d̄_k ≥ ∑_{i=0}^{k-1} ‖A_K^{k-1-i}‖_∞ w_max`. -/
def IsDisturbanceBound {n : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (wMax : ℝ) (dBar : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∑ i ∈ Finset.range k, Matrix.maxRowL1Norm (A_K ^ (k - 1 - i)) * wMax ≤ dBar k

lemma isPowerBound_canonical {n : Type*} [Fintype n] [DecidableEq n] (A_K : Matrix n n ℝ) :
    IsPowerBound A_K (canonicalPowerBound A_K) :=
  fun _ ↦ le_rfl

lemma isDisturbanceBound_canonical {n : Type*} [Fintype n] [DecidableEq n]
    (A_K : Matrix n n ℝ) (wMax : ℝ) :
    IsDisturbanceBound A_K wMax (canonicalDisturbanceBound A_K wMax) :=
  fun _ ↦ le_rfl

lemma IsPowerBound.nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A_K : Matrix n n ℝ} {rhoA : ℕ → ℝ}
    (h : IsPowerBound A_K rhoA) (k : ℕ) : 0 ≤ rhoA k :=
  le_trans (Matrix.maxRowL1Norm_nonneg _) (h k)

lemma IsDisturbanceBound.nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {A_K : Matrix n n ℝ} {wMax : ℝ} {dBar : ℕ → ℝ}
    (h : IsDisturbanceBound A_K wMax dBar) (hw : 0 ≤ wMax) (k : ℕ) : 0 ≤ dBar k := by
  refine le_trans (Finset.sum_nonneg fun i _ ↦ ?_) (h k)
  exact mul_nonneg (Matrix.maxRowL1Norm_nonneg _) hw

/-- Propagated disturbance bound `‖d_k‖_∞ ≤ d̄_k`. -/
theorem norm_cumulatedDisturbance_le {n : Type*} [Fintype n] [DecidableEq n]
    {A_K : Matrix n n ℝ} {wMax : ℝ} {dBar : ℕ → ℝ}
    (hd : IsDisturbanceBound A_K wMax dBar) {w : ℕ → n → ℝ} {k : ℕ}
    (hw : ∀ i < k, inDisturbanceBox wMax (w i)) :
    ‖cumulatedDisturbance A_K w k‖ ≤ dBar k := by
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (hd k))
  have hik : i < k := Finset.mem_range.mp hi
  refine le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _) ?_
  exact mul_le_mul_of_nonneg_left (hw i hik) (Matrix.maxRowL1Norm_nonneg _)

/-- Controllability constant `Γ > 0` bounding the `ℓ₁` norm of a deadbeat steering input
sequence of length `n = |n|`. -/
def HasDeadbeatGain {n m : Type*} [Fintype n] [Fintype m]
    (A_K : Matrix n n ℝ) (B : Matrix n m ℝ) (Gamma : ℝ) : Prop :=
  0 < Gamma ∧ ∀ x₀ : n → ℝ, ∃ nu : Fin (Fintype.card n) → m → ℝ,
    Matrix.controlTrajectory A_K B x₀
      (fun k ↦ if h : k < Fintype.card n then nu ⟨k, h⟩ else 0) (Fintype.card n) = 0 ∧
    (∑ k : Fin (Fintype.card n), ∑ j : m, |nu k j|) ≤ Gamma * ‖x₀‖

/-- Constructive existence of a deadbeat steering constant `Γ > 0` for `(A_K, B)` whenever
`(A, B)` is Kalman controllable, via Gramian minimum-energy steering. -/
theorem exists_hasDeadbeatGain_of_isControllable {n m : Type*}
    [Fintype n] [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (K : Matrix m n ℝ)
    (hctrl : Matrix.IsControllable A B) :
    ∃ Gamma : ℝ, HasDeadbeatGain (preStabMatrix A B K) B Gamma := by
  set A_K := preStabMatrix A B K
  set N := Fintype.card n
  have hctrlK : Matrix.IsControllable A_K B :=
    (Matrix.isControllable_add_mul_iff K).mpr hctrl
  have hW : (Matrix.controllabilityGramian A_K B N).PosDef :=
    Matrix.isControllable_iff_posDef_controllabilityGramian_card.mp hctrlK
  let G (k : Fin N) : Matrix m n ℝ :=
    Bᵀ * (A_Kᵀ ^ (N - 1 - k.1)) * (Matrix.controllabilityGramian A_K B N)⁻¹ * (-(A_K ^ N))
  let Gamma : ℝ := 1 + (Fintype.card m : ℝ) * ∑ k : Fin N, Matrix.maxRowL1Norm (G k)
  refine ⟨Gamma, ?_, fun x₀ ↦ ?_⟩
  · have hsum : 0 ≤ ∑ k : Fin N, Matrix.maxRowL1Norm (G k) :=
      Finset.sum_nonneg fun k _ ↦ Matrix.maxRowL1Norm_nonneg _
    have hm : 0 ≤ (Fintype.card m : ℝ) := Nat.cast_nonneg _
    linarith [mul_nonneg hm hsum]
  · let eta : n → ℝ :=
      (Matrix.controllabilityGramian A_K B N)⁻¹ *ᵥ (0 - (A_K ^ N) *ᵥ x₀)
    refine ⟨fun k ↦ Matrix.gramianSteeringControl A_K B N eta k.1, ?_, ?_⟩
    · have heq :
          (fun k ↦ if h : k < N then Matrix.gramianSteeringControl A_K B N eta k else 0) =
          Matrix.gramianSteeringControl A_K B N eta := by
        ext k r
        split_ifs with hk
        · rfl
        · rw [Matrix.gramianSteeringControl_of_le A_K B N eta (Nat.not_lt.mp hk)]
      rw [heq]
      exact Matrix.controlTrajectory_gramianSteeringControl_inv hW x₀ 0
    · have hterm : ∀ k : Fin N,
          ∑ j : m, |Matrix.gramianSteeringControl A_K B N eta k.1 j| ≤
            ((Fintype.card m : ℝ) * Matrix.maxRowL1Norm (G k)) * ‖x₀‖ := by
        intro k
        have hvec : Matrix.gramianSteeringControl A_K B N eta k.1 = G k *ᵥ x₀ := by
          rw [Matrix.gramianSteeringControl_of_lt A_K B N eta k.2]
          simp [G, eta, zero_sub, mulVec_neg, neg_mulVec, mulVec_mulVec, Matrix.mul_assoc]
        rw [hvec]
        have hsum_le : ∑ j : m, |(G k *ᵥ x₀) j| ≤
            (Fintype.card m : ℝ) * ‖G k *ᵥ x₀‖ := by
          have h1 : ∑ j : m, |(G k *ᵥ x₀) j| ≤ ∑ _j : m, ‖G k *ᵥ x₀‖ :=
            Finset.sum_le_sum fun j _ ↦ by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (G k *ᵥ x₀) j
          simpa [Finset.sum_const, nsmul_eq_mul] using h1
        refine le_trans hsum_le ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact Matrix.norm_mulVec_le_maxRowL1Norm_mul _ _
      calc
        ∑ k : Fin N, ∑ j : m, |Matrix.gramianSteeringControl A_K B N eta k.1 j|
            ≤ ∑ k : Fin N, ((Fintype.card m : ℝ) * Matrix.maxRowL1Norm (G k)) * ‖x₀‖ :=
          Finset.sum_le_sum fun k _ ↦ hterm k
        _ = ((Fintype.card m : ℝ) * ∑ k : Fin N, Matrix.maxRowL1Norm (G k)) * ‖x₀‖ := by
          rw [← Finset.sum_mul, Finset.mul_sum]
        _ ≤ Gamma * ‖x₀‖ := by
          gcongr
          linarith

/-- Data Hankel matrix `H_{u x̂}`. -/
def hankelInputUndistState {n m : Type*} (nu_d : ℕ → m → ℝ) (xHat_d : ℕ → n → ℝ) (L N : ℕ) :
    Matrix (Fin L × m ⊕ n) (Fin (N + 1 - L)) ℝ :=
  Matrix.fromRows (Matrix.colBlockHankel nu_d L (N + 1 - L))
    ((Matrix.colBlockHankel xHat_d 1 (N + 1 - L)).submatrix (Prod.mk 0) id)

theorem hankelInputUndistState_def {n m : Type*} (nu_d : ℕ → m → ℝ) (xHat_d : ℕ → n → ℝ)
    (L N : ℕ) :
    hankelInputUndistState nu_d xHat_d L N =
      Matrix.fromRows (Matrix.colBlockHankel nu_d L (N + 1 - L))
        ((Matrix.colBlockHankel xHat_d 1 (N + 1 - L)).submatrix (Prod.mk 0) id) := rfl

/-- Excitation-conditioning constant `c_{pe} = ‖H_{u x̂}†‖₁`. -/
noncomputable def cPeConstant {n m : Type*} [Fintype n] [Fintype m]
    (nu_d : ℕ → m → ℝ) (xHat_d : ℕ → n → ℝ) (L N : ℕ) : ℝ :=
  Matrix.maxColL1Norm (hankelInputUndistState nu_d xHat_d L N).pinv

theorem cPeConstant_def {n m : Type*} [Fintype n] [Fintype m]
    (nu_d : ℕ → m → ℝ) (xHat_d : ℕ → n → ℝ) (L N : ℕ) :
    cPeConstant nu_d xHat_d L N =
      Matrix.maxColL1Norm (hankelInputUndistState nu_d xHat_d L N).pinv := rfl

lemma cPeConstant_nonneg {n m : Type*} [Fintype n] [Fintype m]
    (nu_d : ℕ → m → ℝ) (xHat_d : ℕ → n → ℝ) (L N : ℕ) :
    0 ≤ cPeConstant nu_d xHat_d L N :=
  Matrix.maxColL1Norm_nonneg _

end SystemConstants

/-! ### 4. Prediction error and constraint tightening coefficients -/

section TighteningCoefficients

/-- Prediction-error multiplier `c_{α,k} = ρ_{A,k} d̄_{N-L} + d̄_{N-L+k}`. -/
def cAlpha (rhoA dBar : ℕ → ℝ) (N L k : ℕ) : ℝ :=
  rhoA k * dBar (N - L) + dBar (N - L + k)

theorem cAlpha_def (rhoA dBar : ℕ → ℝ) (N L k : ℕ) :
    cAlpha rhoA dBar N L k = rhoA k * dBar (N - L) + dBar (N - L + k) := rfl

/-- Slack prediction-error multiplier `c_{σ,k} = ρ_{A,k} + 1`. -/
def cSigma (rhoA : ℕ → ℝ) (k : ℕ) : ℝ :=
  rhoA k + 1

theorem cSigma_def (rhoA : ℕ → ℝ) (k : ℕ) :
    cSigma rhoA k = rhoA k + 1 := rfl

lemma cAlpha_nonneg {rhoA dBar : ℕ → ℝ} (hrho : ∀ j, 0 ≤ rhoA j) (hd : ∀ j, 0 ≤ dBar j)
    (N L k : ℕ) : 0 ≤ cAlpha rhoA dBar N L k :=
  add_nonneg (mul_nonneg (hrho k) (hd (N - L))) (hd (N - L + k))

lemma cSigma_nonneg {rhoA : ℕ → ℝ} (hrho : ∀ j, 0 ≤ rhoA j) (k : ℕ) :
    0 ≤ cSigma rhoA k :=
  add_nonneg (hrho k) zero_le_one

lemma one_le_cSigma {rhoA : ℕ → ℝ} (hrho : ∀ j, 0 ≤ rhoA j) (k : ℕ) :
    1 ≤ cSigma rhoA k :=
  le_add_of_nonneg_left (hrho k)

/-- State-constraint tightening coefficient tuple `(a_{u,k}, a_{α,k}, a_{σ,k}, a_{c,k})`
defined recursively in `n`-step blocks. -/
def stateTighteningTuple (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | k =>
    if hk : k < dim then
      (0, cAlpha rhoA dBar N L k, cSigma rhoA k, dBar k)
    else
      have : k - dim < k := Nat.sub_lt (by omega) hdim
      let prev := stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k - dim)
      let au := prev.1 + prev.2.1 * cPe + prev.2.2.1 * cPe * dBar N
      let aalpha := au * Gamma * cAlpha rhoA dBar N L L + cAlpha rhoA dBar N L k
      let asigma := au * Gamma * cSigma rhoA L + cSigma rhoA k
      let ac := prev.2.2.2 + prev.2.1 * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * dBar dim) +
        prev.2.2.1 * (dBar N * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * dBar dim) +
          dBar dim) + dBar dim
      (au, aalpha, asigma, ac)

/-- Input-constraint tightening coefficient tuple `(b_{u,k}, b_{α,k}, b_{σ,k}, b_{c,k})`
defined recursively in `n`-step blocks (,
, using terminal prediction index `L`). -/
def inputTighteningTuple (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | k =>
    if hk : k < dim then
      (0, kBar * cAlpha rhoA dBar N L k, kBar * cSigma rhoA k, kBar * dBar k)
    else
      have : k - dim < k := Nat.sub_lt (by omega) hdim
      let prev := inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k - dim)
      let bu := prev.1 + prev.2.1 * cPe + prev.2.2.1 * cPe * dBar N
      let balpha := bu * Gamma * cAlpha rhoA dBar N L L + kBar * cAlpha rhoA dBar N L k
      let bsigma := bu * Gamma * cSigma rhoA L + kBar * cSigma rhoA k
      let bc := prev.2.2.2 + prev.2.1 * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * dBar dim) +
        prev.2.2.1 * (dBar N * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * dBar dim) +
          dBar dim) + kBar * dBar dim
      (bu, balpha, bsigma, bc)

/-- Coefficient `a_{u,k}` in . -/
def aU (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ) (k : ℕ) : ℝ :=
  (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k).1

theorem aU_def (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ) (k : ℕ) :
    aU dim N L hdim rhoA dBar cPe Gamma xMax k =
      (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k).1 := rfl

/-- Coefficient `a_{α,k}` in . -/
def aAlpha (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ) (k : ℕ) : ℝ :=
  (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k).2.1

theorem aAlpha_def (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ)
    (k : ℕ) :
    aAlpha dim N L hdim rhoA dBar cPe Gamma xMax k =
      (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k).2.1 := rfl

/-- Coefficient `a_{σ,k}` in . -/
def aSigma (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ) (k : ℕ) : ℝ :=
  (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k).2.2.1

theorem aSigma_def (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ)
    (k : ℕ) :
    aSigma dim N L hdim rhoA dBar cPe Gamma xMax k =
      (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k).2.2.1 := rfl

/-- Coefficient `a_{c,k}` in . -/
def aC (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ) (k : ℕ) : ℝ :=
  (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k).2.2.2

theorem aC_def (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ) (cPe Gamma xMax : ℝ) (k : ℕ) :
    aC dim N L hdim rhoA dBar cPe Gamma xMax k =
      (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k).2.2.2 := rfl

/-- Coefficient `b_{u,k}` in . -/
def bU (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) : ℝ :=
  (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k).1

theorem bU_def (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) :
    bU dim N L hdim rhoA dBar cPe Gamma xMax kBar k =
      (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k).1 := rfl

/-- Coefficient `b_{α,k}` in . -/
def bAlpha (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) : ℝ :=
  (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k).2.1

theorem bAlpha_def (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) :
    bAlpha dim N L hdim rhoA dBar cPe Gamma xMax kBar k =
      (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k).2.1 := rfl

/-- Coefficient `b_{σ,k}` in . -/
def bSigma (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) : ℝ :=
  (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k).2.2.1

theorem bSigma_def (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) :
    bSigma dim N L hdim rhoA dBar cPe Gamma xMax kBar k =
      (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k).2.2.1 := rfl

/-- Coefficient `b_{c,k}` in . -/
def bC (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) : ℝ :=
  (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k).2.2.2

theorem bC_def (dim N L : ℕ) (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) :
    bC dim N L hdim rhoA dBar cPe Gamma xMax kBar k =
      (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k).2.2.2 := rfl

@[simp]
lemma stateTighteningTuple_of_lt {dim N L : ℕ} (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax : ℝ) {k : ℕ} (hk : k < dim) :
    stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k =
      (0, cAlpha rhoA dBar N L k, cSigma rhoA k, dBar k) := by
  rw [stateTighteningTuple]
  simp only [hk, ↓reduceDIte]

@[simp]
lemma stateTighteningTuple_add_dim {dim N L : ℕ} (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax : ℝ) (k : ℕ) :
    stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k + dim) =
      let prev := stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax k
      let au := prev.1 + prev.2.1 * cPe + prev.2.2.1 * cPe * dBar N
      let aalpha := au * Gamma * cAlpha rhoA dBar N L L + cAlpha rhoA dBar N L (k + dim)
      let asigma := au * Gamma * cSigma rhoA L + cSigma rhoA (k + dim)
      let ac := prev.2.2.2 + prev.2.1 * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * dBar dim) +
        prev.2.2.1 * (dBar N * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * dBar dim) +
          dBar dim) + dBar dim
      (au, aalpha, asigma, ac) := by
  rw [stateTighteningTuple, dite_eq_right fun hlt ↦ by omega]
  simp only [Nat.add_sub_cancel]

@[simp]
lemma inputTighteningTuple_of_lt {dim N L : ℕ} (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) {k : ℕ} (hk : k < dim) :
    inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k =
      (0, kBar * cAlpha rhoA dBar N L k, kBar * cSigma rhoA k, kBar * dBar k) := by
  rw [inputTighteningTuple]
  simp only [hk, ↓reduceDIte]

@[simp]
lemma inputTighteningTuple_add_dim {dim N L : ℕ} (hdim : 0 < dim) (rhoA dBar : ℕ → ℝ)
    (cPe Gamma xMax kBar : ℝ) (k : ℕ) :
    inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k + dim) =
      let prev := inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar k
      let bu := prev.1 + prev.2.1 * cPe + prev.2.2.1 * cPe * dBar N
      let balpha :=
        bu * Gamma * cAlpha rhoA dBar N L L + kBar * cAlpha rhoA dBar N L (k + dim)
      let bsigma := bu * Gamma * cSigma rhoA L + kBar * cSigma rhoA (k + dim)
      let bc := prev.2.2.2 + prev.2.1 * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * dBar dim) +
        prev.2.2.1 * (dBar N * cPe * ((dim : ℝ) * xMax + (dim : ℝ) * dBar dim) +
          dBar dim) + kBar * dBar dim
      (bu, balpha, bsigma, bc) := by
  rw [inputTighteningTuple, dite_eq_right fun hlt ↦ by omega]
  simp only [Nat.add_sub_cancel]

lemma stateTighteningTuple_nonneg {dim N L : ℕ} (hdim : 0 < dim) {rhoA dBar : ℕ → ℝ}
    (hrho : ∀ j, 0 ≤ rhoA j) (hd : ∀ j, 0 ≤ dBar j) {cPe Gamma xMax : ℝ}
    (hcPe : 0 ≤ cPe) (hGamma : 0 ≤ Gamma) (hxMax : 0 ≤ xMax) (k : ℕ) :
    0 ≤ aU dim N L hdim rhoA dBar cPe Gamma xMax k ∧
    0 ≤ aAlpha dim N L hdim rhoA dBar cPe Gamma xMax k ∧
    0 ≤ aSigma dim N L hdim rhoA dBar cPe Gamma xMax k ∧
    0 ≤ aC dim N L hdim rhoA dBar cPe Gamma xMax k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < dim
    · simp only [aU, aAlpha, aSigma, aC,
        stateTighteningTuple_of_lt hdim rhoA dBar cPe Gamma xMax hk]
      exact ⟨le_rfl, cAlpha_nonneg hrho hd N L k, cSigma_nonneg hrho k, hd k⟩
    · have hksub : k - dim < k := Nat.sub_lt (by omega) hdim
      have hkeq : k - dim + dim = k := Nat.sub_add_cancel (Nat.not_lt.mp hk)
      obtain ⟨hu, ha, hs, hc⟩ := ih (k - dim) hksub
      rw [← hkeq]
      simp only [aU, aAlpha, aSigma, aC,
        stateTighteningTuple_add_dim hdim rhoA dBar cPe Gamma xMax (k - dim)]
      have hdim_nonneg : 0 ≤ (dim : ℝ) := Nat.cast_nonneg dim
      have hd1 : 0 ≤ dBar N := hd N
      have hd2 : 0 ≤ dBar dim := hd dim
      have hca1 : 0 ≤ cAlpha rhoA dBar N L L := cAlpha_nonneg hrho hd N L L
      have hca2 : 0 ≤ cAlpha rhoA dBar N L (k - dim + dim) :=
        cAlpha_nonneg hrho hd N L (k - dim + dim)
      have hcs1 : 0 ≤ cSigma rhoA L := cSigma_nonneg hrho L
      have hcs2 : 0 ≤ cSigma rhoA (k - dim + dim) := cSigma_nonneg hrho (k - dim + dim)
      have hu' : 0 ≤ (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k - dim)).1 :=
        hu
      have ha' :
          0 ≤ (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k - dim)).2.1 :=
        ha
      have hs' :
          0 ≤ (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k - dim)).2.2.1 :=
        hs
      have hc' :
          0 ≤ (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k - dim)).2.2.2 :=
        hc
      have hau : 0 ≤ (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k - dim)).1 +
          (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k - dim)).2.1 * cPe +
          (stateTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax (k - dim)).2.2.1 * cPe *
            dBar N := by positivity
      exact ⟨hau, by positivity, by positivity, by positivity⟩

lemma inputTighteningTuple_nonneg {dim N L : ℕ} (hdim : 0 < dim) {rhoA dBar : ℕ → ℝ}
    (hrho : ∀ j, 0 ≤ rhoA j) (hd : ∀ j, 0 ≤ dBar j) {cPe Gamma xMax kBar : ℝ}
    (hcPe : 0 ≤ cPe) (hGamma : 0 ≤ Gamma) (hxMax : 0 ≤ xMax) (hkBar : 0 ≤ kBar) (k : ℕ) :
    0 ≤ bU dim N L hdim rhoA dBar cPe Gamma xMax kBar k ∧
    0 ≤ bAlpha dim N L hdim rhoA dBar cPe Gamma xMax kBar k ∧
    0 ≤ bSigma dim N L hdim rhoA dBar cPe Gamma xMax kBar k ∧
    0 ≤ bC dim N L hdim rhoA dBar cPe Gamma xMax kBar k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k < dim
    · simp only [bU, bAlpha, bSigma, bC,
        inputTighteningTuple_of_lt hdim rhoA dBar cPe Gamma xMax kBar hk]
      exact ⟨le_rfl, mul_nonneg hkBar (cAlpha_nonneg hrho hd N L k),
        mul_nonneg hkBar (cSigma_nonneg hrho k), mul_nonneg hkBar (hd k)⟩
    · have hksub : k - dim < k := Nat.sub_lt (by omega) hdim
      have hkeq : k - dim + dim = k := Nat.sub_add_cancel (Nat.not_lt.mp hk)
      obtain ⟨hu, ha, hs, hc⟩ := ih (k - dim) hksub
      rw [← hkeq]
      simp only [bU, bAlpha, bSigma, bC,
        inputTighteningTuple_add_dim hdim rhoA dBar cPe Gamma xMax kBar (k - dim)]
      have hdim_nonneg : 0 ≤ (dim : ℝ) := Nat.cast_nonneg dim
      have hd1 : 0 ≤ dBar N := hd N
      have hd2 : 0 ≤ dBar dim := hd dim
      have hca1 : 0 ≤ cAlpha rhoA dBar N L L := cAlpha_nonneg hrho hd N L L
      have hca2 : 0 ≤ cAlpha rhoA dBar N L (k - dim + dim) :=
        cAlpha_nonneg hrho hd N L (k - dim + dim)
      have hcs1 : 0 ≤ cSigma rhoA L := cSigma_nonneg hrho L
      have hcs2 : 0 ≤ cSigma rhoA (k - dim + dim) := cSigma_nonneg hrho (k - dim + dim)
      have hu' :
          0 ≤ (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k - dim)).1 :=
        hu
      have ha' :
          0 ≤ (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k - dim)).2.1 :=
        ha
      have hs' :
          0 ≤ (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k - dim)).2.2.1 :=
        hs
      have hc' :
          0 ≤ (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k - dim)).2.2.2 :=
        hc
      have hbu : 0 ≤ (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k - dim)).1 +
          (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k - dim)).2.1 * cPe +
          (inputTighteningTuple dim N L hdim rhoA dBar cPe Gamma xMax kBar (k - dim)).2.2.1 * cPe *
            dBar N := by positivity
      exact ⟨hbu, by positivity, by positivity, by positivity⟩

end TighteningCoefficients

end Papers.arxiv_2203_07055
