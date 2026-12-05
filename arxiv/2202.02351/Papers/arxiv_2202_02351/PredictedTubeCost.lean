module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anilkumar Parsi, Andrea Iannelli, Roy S.
   Smith, "An explicit dual control approach for constrained reference tracking of uncertain
   linear systems", arXiv:2202.02351 (v1), https://arxiv.org/abs/2202.02351. Original paper
   copyright (c) 2022 Anilkumar Parsi, Andrea Iannelli, Roy S. Smith, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2202_02351.Foundations

import Mathlib.Basic.Real.Pointwise
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Predicted Parameter Sets, Predicted State Tubes, and Exploration-Aware MPC Cost

This module formalizes under standard Lean axioms Sections III.A–III.C of Parsi, Iannelli, and
Smith (`arXiv:2202.02351v1`): nominal lookahead rollouts and predicted parameter polyhedra,
predicted homothetic state-tube propagation and its Ben-Tal–El Ghaoui–Nemirovski robust LP dual
reformulation, and $\ell_\infty$ stage, contractivity-discounted terminal, and total MPC costs.

## Main declarations

- **Section III.A (Predicted parameter set)**: `predictedStateTraj`, `predictedInputTraj`,
  `predictedNonFalsifiedSet`, `predictedDeltaMat`, `predictedDeltaRhs`, `predictedParamMat`,
  `predictedParamRhs`, `predictedParamSet`, `predictedParamSet_eq_inter`, `predictedParamSet_zero`,
  `predictedParamSet_anti`, `predictedParamSet_subset_paramSetOf`, `mem_predictedParamSet_self`,
  `predictedParamSet_nonempty`, `predictedNonFalsifiedSet_one_congr`,
  `predictedNonFalsifiedSet_one_indep_A_param`,
  `mem_predictedNonFalsifiedSet_one_update_iff_of_B_param_eq_zero`.
- **Section III.B (Predicted state tube & LP duality)**: `predTubeVertex`, `predTubeInputVertex`,
  `predTubeRegressorVertex`, `predTubeResidualVertex`, `literalPredTubeResidualVertex`,
  `SatisfiesPredictedTubeSemantics`, `SatisfiesPredictedTubeLP`, `SatisfiesLiteralPredictedTubeLP`,
  `predictedTubeSemantics_iff_exists_dual`, `satisfiesPredictedTubeSemantics_of_paramSetOf`,
  `satisfiesPredictedTubeLP_fromCols_zero`,
  `exists_predictedTubeSemantics_not_satisfiesLiteralPredictedTubeLP`.
- **Section III.C (Predicted stage, terminal, & total cost)**: `horizonDiscountFactor`,
  `horizonDiscountFactor_eq_geom_sum`, `horizonDiscountFactor_nonneg`,
  `horizonDiscountFactor_eq_zero_of_le`, `predictedStageCost`, `predictedTerminalCost`,
  `predictedTotalCost`, `predictedStageCost_nonneg`, `predictedTerminalCost_nonneg`,
  `predictedTotalCost_nonneg`, `predictedStageCost_homotheticSet_eq_sup'`,
  `exists_vertex_achieving_predictedStageCost`, `predictedTerminalCost_homotheticSet_eq_sup'`,
  `exists_vertex_achieving_predictedTerminalCost`, `predictedStageCost_mono`,
  `predictedTerminalCost_mono`, `predictedTotalCost_mono_of_homotheticSet_subset`.

## Source correspondence

- Section III.A (`eq:xhat`–`eq:PredictedParameterSet`, `main.tex` lines 544–593, Remark 4, Fig. 1):
  `predictedStateTraj` through `mem_predictedNonFalsifiedSet_one_update_iff_of_B_param_eq_zero`.
- Section III.B (`eq:PredictedStateTube`–`eq:lambda_tilConstraints`, `main.tex` lines 595–672,
  Proposition 3, Fig. 2): `predTubeVertex` through `predictedTubeSemantics_iff_exists_dual`, with
  stage-$l$ multiplier columns indexed by `Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)` matching the
  rows of $\hat{H}_{\theta_{\min(l, N_\theta)|k}}$ in `eq:PredictedStateTube`.
- Section III.C (`eq:MPCcost`–`eq:MPC_terminalCost`, `main.tex` lines 673–704, Remark 5):
  `horizonDiscountFactor` through `predictedTotalCost_mono_of_homotheticSet_subset`.

## Formalization Notes

- In Section III.B (`eq:x_til_jlk`, `main.tex` line 608 of `arXiv:2202.02351v1`),
  $\hat{d}_{l|k}^j = A_0 x_{l|k}^j + B_0 u_{l|k}^j - \hat{z}_{l+1|k}$ uses unhatted robust-tube
  vertices instead of $\hat{d}_{l|k}^j = A_0 \hat{x}_{l|k}^j + B_0 \hat{u}_{l|k}^j -
  \hat{z}_{l+1|k}$, breaking Proposition 3 when the predicted tube shrinks strictly inside the
  robust tube (`exists_predictedTubeSemantics_not_satisfiesLiteralPredictedTubeLP`, and
  `twoState_erratum_literalPredictedTubeLP` in `SimulationModels.lean`). Both
  `predTubeResidualVertex` (`SatisfiesPredictedTubeLP`) and `literalPredTubeResidualVertex`
  (`SatisfiesLiteralPredictedTubeLP`) are formalized.
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Papers.arxiv_2202_02351

/-! ### 1. Predicted parameter set and lookahead dynamics (Section III.A) -/

section PredictedRolloutAndDelta

variable {n m p n_y n_θ n_w n_c N : ℕ} (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
  (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ)
  (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ)

/-- Nominal predicted state rollout $\hat{x}_{t|k}$ from `x_k` under `θ_bar_k` and affine tracking
inputs `K(\hat{x}_{t|k} - \bar{x}_{t|k}) + v_t` for `t < N` (and `0` for `t ≥ N`). -/
def predictedStateTraj : ℕ → Fin n → ℝ
  | 0 => x_k
  | t + 1 =>
    let x_t := predictedStateTraj t
    let u_t := if ht : t < N then
      affineControlLaw K (x_bar ⟨t, Nat.lt_succ_of_lt ht⟩) (v ⟨t, ht⟩) x_t else 0
    sys.stateMat θ_bar_k *ᵥ x_t + sys.inputMat θ_bar_k *ᵥ u_t

/-- Nominal predicted control input sequence $\hat{u}_{t|k}$ along `predictedStateTraj`. -/
def predictedInputTraj (t : ℕ) : Fin m → ℝ :=
  if ht : t < N then affineControlLaw K (x_bar ⟨t, Nat.lt_succ_of_lt ht⟩) (v ⟨t, ht⟩)
    (predictedStateTraj sys K θ_bar_k x_k x_bar v t) else 0
lemma predictedInputTraj_def (t : ℕ) : predictedInputTraj sys K θ_bar_k x_k x_bar v t =
    if ht : t < N then affineControlLaw K (x_bar ⟨t, Nat.lt_succ_of_lt ht⟩) (v ⟨t, ht⟩)
      (predictedStateTraj sys K θ_bar_k x_k x_bar v t) else 0 := rfl

@[simp, grind =] lemma predictedStateTraj_zero :
    predictedStateTraj sys K θ_bar_k x_k x_bar v 0 = x_k := rfl
@[simp, grind =] lemma predictedStateTraj_succ (t : ℕ) :
    predictedStateTraj sys K θ_bar_k x_k x_bar v (t + 1) =
      sys.stateMat θ_bar_k *ᵥ predictedStateTraj sys K θ_bar_k x_k x_bar v t +
        sys.inputMat θ_bar_k *ᵥ predictedInputTraj sys K θ_bar_k x_k x_bar v t := rfl
lemma predictedStateTraj_def (t : ℕ) : predictedStateTraj sys K θ_bar_k x_k x_bar v t =
    match t with
    | 0 => x_k
    | s + 1 => sys.stateMat θ_bar_k *ᵥ predictedStateTraj sys K θ_bar_k x_k x_bar v s +
        sys.inputMat θ_bar_k *ᵥ predictedInputTraj sys K θ_bar_k x_k x_bar v s := by
  cases t <;> rfl

@[simp, grind =] lemma predictedInputTraj_of_lt {t : ℕ} (ht : t < N) :
    predictedInputTraj sys K θ_bar_k x_k x_bar v t = affineControlLaw K
      (x_bar ⟨t, Nat.lt_succ_of_lt ht⟩) (v ⟨t, ht⟩)
      (predictedStateTraj sys K θ_bar_k x_k x_bar v t) := by
  rw [predictedInputTraj_def]; split_ifs; rfl
lemma predictedInputTraj_of_ge {t : ℕ} (ht : N ≤ t) :
    predictedInputTraj sys K θ_bar_k x_k x_bar v t = 0 := by
  rw [predictedInputTraj_def]; split_ifs with hlt <;> [omega; rfl]
lemma predictedStateTraj_succ_of_lt {t : ℕ} (ht : t < N) :
    predictedStateTraj sys K θ_bar_k x_k x_bar v (t + 1) =
      sys.stateMat θ_bar_k *ᵥ predictedStateTraj sys K θ_bar_k x_k x_bar v t +
        sys.inputMat θ_bar_k *ᵥ affineControlLaw K (x_bar ⟨t, Nat.lt_succ_of_lt ht⟩) (v ⟨t, ht⟩)
          (predictedStateTraj sys K θ_bar_k x_k x_bar v t) := by
  rw [predictedStateTraj_succ, predictedInputTraj_of_lt sys K θ_bar_k x_k x_bar v ht]

/-- `predictedStateTraj` agrees with the disturbance-free `closedLoopTraj` at `θ_bar_k`. -/
theorem predictedStateTraj_eq_closedLoopTraj (t : ℕ) :
    predictedStateTraj sys K θ_bar_k x_k x_bar v t =
      sys.closedLoopTraj θ_bar_k (fun s x ↦ if hs : s < N then
        affineControlLaw K (x_bar ⟨s, Nat.lt_succ_of_lt hs⟩) (v ⟨s, hs⟩) x else 0) 0 x_k t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [predictedStateTraj_succ, sys.closedLoopTraj_succ, ← ih, sys.step_def, Pi.zero_apply,
      add_zero, predictedInputTraj_def]

/-- Predicted non-falsified parameter set $\hat{\Delta}_{s|k}$ over `s` nominal lookahead steps. -/
def predictedNonFalsifiedSet (s : ℕ) : Set (Fin p → ℝ) :=
  {θ | ∀ t : Fin s, predictedStateTraj sys K θ_bar_k x_k x_bar v (t.val + 1) -
    sys.stateMat θ *ᵥ predictedStateTraj sys K θ_bar_k x_k x_bar v t.val -
    sys.inputMat θ *ᵥ predictedInputTraj sys K θ_bar_k x_k x_bar v t.val ∈ sys.disturbanceSet}
lemma predictedNonFalsifiedSet_def (s : ℕ) : predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v s =
    {θ | ∀ t : Fin s, predictedStateTraj sys K θ_bar_k x_k x_bar v (t.val + 1) -
      sys.stateMat θ *ᵥ predictedStateTraj sys K θ_bar_k x_k x_bar v t.val -
      sys.inputMat θ *ᵥ predictedInputTraj sys K θ_bar_k x_k x_bar v t.val ∈
      sys.disturbanceSet} := rfl

/-- Stacked polyhedral normal matrix $\hat{H}_{\Delta_{s|k}} \in \mathbb{R}^{(s n_w) \times p}$. -/
def predictedDeltaMat (s : ℕ) : Matrix (Fin s × Fin n_w) (Fin p) ℝ :=
  Matrix.of fun ⟨t, rw⟩ col ↦ (-(sys.H_w * sys.regressorMat
    (predictedStateTraj sys K θ_bar_k x_k x_bar v t.val)
    (predictedInputTraj sys K θ_bar_k x_k x_bar v t.val))) rw col
lemma predictedDeltaMat_def (s : ℕ) : predictedDeltaMat sys K θ_bar_k x_k x_bar v s =
    Matrix.of fun ⟨t, rw⟩ col ↦ (-(sys.H_w * sys.regressorMat
      (predictedStateTraj sys K θ_bar_k x_k x_bar v t.val)
      (predictedInputTraj sys K θ_bar_k x_k x_bar v t.val))) rw col := rfl
@[simp, grind =] lemma predictedDeltaMat_apply (s : ℕ) (idx : Fin s × Fin n_w) (col : Fin p) :
    predictedDeltaMat sys K θ_bar_k x_k x_bar v s idx col =
      -(sys.H_w * sys.regressorMat (predictedStateTraj sys K θ_bar_k x_k x_bar v idx.1.val)
        (predictedInputTraj sys K θ_bar_k x_k x_bar v idx.1.val)) idx.2 col := rfl

/-- Stacked polyhedral right-hand side $\hat{h}_{\Delta_{s|k}} \in \mathbb{R}^{s n_w}$. -/
def predictedDeltaRhs (s : ℕ) : Fin s × Fin n_w → ℝ := fun ⟨t, rw⟩ ↦
  (sys.h_w + sys.H_w *ᵥ sys.nominalResidual (predictedStateTraj sys K θ_bar_k x_k x_bar v t.val)
    (predictedInputTraj sys K θ_bar_k x_k x_bar v t.val)
    (predictedStateTraj sys K θ_bar_k x_k x_bar v (t.val + 1))) rw
lemma predictedDeltaRhs_def (s : ℕ) : predictedDeltaRhs sys K θ_bar_k x_k x_bar v s =
    fun ⟨t, rw⟩ ↦ (sys.h_w + sys.H_w *ᵥ sys.nominalResidual
      (predictedStateTraj sys K θ_bar_k x_k x_bar v t.val)
      (predictedInputTraj sys K θ_bar_k x_k x_bar v t.val)
      (predictedStateTraj sys K θ_bar_k x_k x_bar v (t.val + 1))) rw := rfl
@[simp, grind =] lemma predictedDeltaRhs_apply (s : ℕ) (idx : Fin s × Fin n_w) :
    predictedDeltaRhs sys K θ_bar_k x_k x_bar v s idx = (sys.h_w + sys.H_w *ᵥ sys.nominalResidual
      (predictedStateTraj sys K θ_bar_k x_k x_bar v idx.1.val)
      (predictedInputTraj sys K θ_bar_k x_k x_bar v idx.1.val)
      (predictedStateTraj sys K θ_bar_k x_k x_bar v (idx.1.val + 1))) idx.2 := rfl

/-- Combined predicted parameter polyhedron matrix $\hat{H}_{\theta_{s|k}}$. -/
def predictedParamMat (s : ℕ) : Matrix (Fin n_θ ⊕ (Fin s × Fin n_w)) (Fin p) ℝ :=
  Matrix.fromRows sys.H_θ (predictedDeltaMat sys K θ_bar_k x_k x_bar v s)
lemma predictedParamMat_def (s : ℕ) : predictedParamMat sys K θ_bar_k x_k x_bar v s =
    Matrix.fromRows sys.H_θ (predictedDeltaMat sys K θ_bar_k x_k x_bar v s) := rfl
@[simp, grind =] lemma predictedParamMat_inl (s : ℕ) (i : Fin n_θ) (col : Fin p) :
    predictedParamMat sys K θ_bar_k x_k x_bar v s (Sum.inl i) col = sys.H_θ i col := rfl
@[simp, grind =] lemma predictedParamMat_inr (s : ℕ) (idx : Fin s × Fin n_w) (col : Fin p) :
    predictedParamMat sys K θ_bar_k x_k x_bar v s (Sum.inr idx) col =
      predictedDeltaMat sys K θ_bar_k x_k x_bar v s idx col := rfl

end PredictedRolloutAndDelta

section PredictedParamPolyhedron

variable {n m p n_y n_θ n_w n_c N : ℕ} (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
  (h_θ_k : Fin n_θ → ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ)
  (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ)

/-- Combined predicted parameter polyhedron right-hand side $\hat{h}_{\theta_{s|k}}$. -/
def predictedParamRhs (s : ℕ) : Fin n_θ ⊕ (Fin s × Fin n_w) → ℝ :=
  Sum.elim h_θ_k (predictedDeltaRhs sys K θ_bar_k x_k x_bar v s)
lemma predictedParamRhs_def (s : ℕ) : predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s =
    Sum.elim h_θ_k (predictedDeltaRhs sys K θ_bar_k x_k x_bar v s) := rfl
@[simp, grind =] lemma predictedParamRhs_inl (s : ℕ) (i : Fin n_θ) :
    predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s (Sum.inl i) = h_θ_k i := rfl
@[simp, grind =] lemma predictedParamRhs_inr (s : ℕ) (idx : Fin s × Fin n_w) :
    predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s (Sum.inr idx) =
      predictedDeltaRhs sys K θ_bar_k x_k x_bar v s idx := rfl

/-- Predicted parameter polyhedron $\hat{\Theta}_{s|k} = \{\theta \in \mathbb{R}^p \mid
\hat{H}_{\theta_{s|k}} \theta \le \hat{h}_{\theta_{s|k}}\}$. -/
def predictedParamSet (s : ℕ) : Set (Fin p → ℝ) :=
  Matrix.matrixPolyhedron (predictedParamMat sys K θ_bar_k x_k x_bar v s)
    (predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s)
lemma predictedParamSet_def (s : ℕ) : predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s =
    Matrix.matrixPolyhedron (predictedParamMat sys K θ_bar_k x_k x_bar v s)
      (predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s) := rfl

end PredictedParamPolyhedron

section PredictedParamTheorems

variable {n m p n_y n_θ n_w n_c N : ℕ}

@[simp, grind =] lemma mem_predictedNonFalsifiedSet_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {K : Matrix (Fin m) (Fin n) ℝ}
    {θ_bar_k : Fin p → ℝ} {x_k : Fin n → ℝ} {x_bar : Fin (N + 1) → Fin n → ℝ}
    {v : Fin N → Fin m → ℝ} {s : ℕ} {θ : Fin p → ℝ} :
    θ ∈ predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v s ↔
      ∀ t : Fin s, predictedStateTraj sys K θ_bar_k x_k x_bar v (t.val + 1) -
        sys.stateMat θ *ᵥ predictedStateTraj sys K θ_bar_k x_k x_bar v t.val -
        sys.inputMat θ *ᵥ predictedInputTraj sys K θ_bar_k x_k x_bar v t.val ∈
        sys.disturbanceSet := Iff.rfl

@[simp, grind =] lemma mem_predictedParamSet_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {h_θ_k : Fin n_θ → ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {θ_bar_k : Fin p → ℝ} {x_k : Fin n → ℝ}
    {x_bar : Fin (N + 1) → Fin n → ℝ} {v : Fin N → Fin m → ℝ} {s : ℕ} {θ : Fin p → ℝ} :
    θ ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s ↔
      predictedParamMat sys K θ_bar_k x_k x_bar v s *ᵥ θ ≤
        predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s := Iff.rfl

section PredictedParamExplicitSys

variable (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)

/-- Strict causality of `predictedStateTraj` in the setpoint and input decision sequences. -/
theorem predictedStateTraj_congr (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ)
    (x_k : Fin n → ℝ) {x_bar₁ x_bar₂ : Fin (N + 1) → Fin n → ℝ} {v₁ v₂ : Fin N → Fin m → ℝ}
    {t : ℕ} (hx_bar : ∀ l : Fin N, l.val < t → x_bar₁ l.castSucc = x_bar₂ l.castSucc)
    (hv : ∀ l : Fin N, l.val < t → v₁ l = v₂ l) :
    predictedStateTraj sys K θ_bar_k x_k x_bar₁ v₁ t =
      predictedStateTraj sys K θ_bar_k x_k x_bar₂ v₂ t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have hstate := ih (fun l hl ↦ hx_bar l (Nat.lt_succ_of_lt hl))
      (fun l hl ↦ hv l (Nat.lt_succ_of_lt hl))
    rw [predictedStateTraj_succ, predictedStateTraj_succ, hstate]; congr 2
    rw [predictedInputTraj_def, predictedInputTraj_def]; split_ifs with hs
    · change affineControlLaw K (x_bar₁ (Fin.castSucc ⟨s, hs⟩)) (v₁ ⟨s, hs⟩) _ =
        affineControlLaw K (x_bar₂ (Fin.castSucc ⟨s, hs⟩)) (v₂ ⟨s, hs⟩) _
      rw [hx_bar ⟨s, hs⟩ (Nat.lt_succ_self s), hv ⟨s, hs⟩ (Nat.lt_succ_self s), hstate]
    · rfl

/-- Polyhedral representation of `predictedNonFalsifiedSet` via `predictedDeltaMat`. -/
theorem matrixPolyhedron_predictedDeltaMat_eq (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ)
    (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) (s : ℕ) :
    Matrix.matrixPolyhedron (predictedDeltaMat sys K θ_bar_k x_k x_bar v s)
        (predictedDeltaRhs sys K θ_bar_k x_k x_bar v s) =
      predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v s := by
  ext θ
  rw [Matrix.mem_matrixPolyhedron_iff, mem_predictedNonFalsifiedSet_iff, Pi.le_def, Prod.forall]
  refine forall_congr' fun t ↦ ?_
  let x_t := predictedStateTraj sys K θ_bar_k x_k x_bar v t.val
  let u_t := predictedInputTraj sys K θ_bar_k x_k x_bar v t.val
  let x_next := predictedStateTraj sys K θ_bar_k x_k x_bar v (t.val + 1)
  have hw_eq : x_next - sys.stateMat θ *ᵥ x_t - sys.inputMat θ *ᵥ u_t =
      -(sys.nominalResidual x_t u_t x_next + sys.regressorMat x_t u_t *ᵥ θ) := by
    rw [sys.nominalResidual_def, sys.regressorMat_mulVec_eq_sub]; abel
  rw [sys.mem_disturbanceSet_iff]
  change (∀ rw : Fin n_w, (predictedDeltaMat sys K θ_bar_k x_k x_bar v s *ᵥ θ) (t, rw) ≤
      predictedDeltaRhs sys K θ_bar_k x_k x_bar v s (t, rw)) ↔
    sys.H_w *ᵥ (x_next - sys.stateMat θ *ᵥ x_t - sys.inputMat θ *ᵥ u_t) ≤ sys.h_w
  rw [hw_eq, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.le_def]
  refine forall_congr' fun rw ↦ ?_
  have hlhs : (predictedDeltaMat sys K θ_bar_k x_k x_bar v s *ᵥ θ) (t, rw) =
      -((sys.H_w * sys.regressorMat x_t u_t) *ᵥ θ) rw := by
    simp [Matrix.mulVec, dotProduct, x_t, u_t]
  have hrhs : predictedDeltaRhs sys K θ_bar_k x_k x_bar v s (t, rw) =
      sys.h_w rw + (sys.H_w *ᵥ sys.nominalResidual x_t u_t x_next) rw := rfl
  rw [hlhs, hrhs]; simp only [Pi.neg_apply, Pi.add_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Exact set identity**: $\hat{\Theta}_{s|k} = \Theta_k \cap \hat{\Delta}_{s|k}$. -/
theorem predictedParamSet_eq_inter (h_θ_k : Fin n_θ → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) (s : ℕ) :
    predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s =
      sys.paramSetOf h_θ_k ∩ predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v s := by
  rw [← matrixPolyhedron_predictedDeltaMat_eq]; ext θ
  simp only [mem_predictedParamSet_iff, Set.mem_inter_iff, sys.mem_paramSetOf_iff,
    Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Sum.forall]
  refine and_congr (forall_congr' fun _ ↦ ?_) (forall_congr' fun _ ↦ ?_) <;>
    simp [Matrix.mulVec, dotProduct]

/-- At lookahead step count `s = 0`, `predictedNonFalsifiedSet` imposes no constraints. -/
@[simp] theorem predictedNonFalsifiedSet_zero (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) :
    predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v 0 = Set.univ := by ext θ; simp

/-- At lookahead step count `s = 0`, $\hat{\Theta}_{0|k} = \Theta_k$. -/
@[simp] theorem predictedParamSet_zero (h_θ_k : Fin n_θ → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) :
    predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v 0 = sys.paramSetOf h_θ_k := by
  rw [predictedParamSet_eq_inter, predictedNonFalsifiedSet_zero, Set.inter_univ]

/-- Antitone nesting of `predictedNonFalsifiedSet` in the lookahead step count `s`. -/
theorem predictedNonFalsifiedSet_anti (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ)
    (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) {s₁ s₂ : ℕ}
    (hs : s₁ ≤ s₂) :
    predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v s₂ ⊆
      predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v s₁ :=
  fun _ hθ t ↦ hθ ⟨t.val, lt_of_lt_of_le t.isLt hs⟩

/-- **Antitone nesting of predicted parameter sets**: $\hat{\Theta}_{s_2|k} \subseteq
\hat{\Theta}_{s_1|k}$ for `s₁ ≤ s₂`. -/
theorem predictedParamSet_anti (h_θ_k : Fin n_θ → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s₂ ⊆
      predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s₁ := by
  rw [predictedParamSet_eq_inter, predictedParamSet_eq_inter]
  exact Set.inter_subset_inter_right _ (predictedNonFalsifiedSet_anti sys K θ_bar_k x_k x_bar v hs)

/-- **Containment in current parameter set**: $\hat{\Theta}_{s|k} \subseteq \Theta_k$. -/
theorem predictedParamSet_subset_paramSetOf (h_θ_k : Fin n_θ → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) (s : ℕ) :
    predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s ⊆ sys.paramSetOf h_θ_k := by
  simpa using predictedParamSet_anti sys h_θ_k K θ_bar_k x_k x_bar v (Nat.zero_le s)

/-- Every `predictedParamSet` is closed. -/
theorem isClosed_predictedParamSet (h_θ_k : Fin n_θ → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) (s : ℕ) :
    IsClosed (predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s) :=
  Matrix.isClosed_matrixPolyhedron _ _

/-- Every `predictedParamSet` is convex. -/
theorem convex_predictedParamSet (h_θ_k : Fin n_θ → ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ)
    (v : Fin N → Fin m → ℝ) (s : ℕ) :
    Convex ℝ (predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s) :=
  Matrix.convex_matrixPolyhedron _ _

/-- Lookahead causality of `predictedNonFalsifiedSet` in `x_bar` and `v` at stages `< s`. -/
theorem predictedNonFalsifiedSet_congr (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ)
    (x_k : Fin n → ℝ) {x_bar₁ x_bar₂ : Fin (N + 1) → Fin n → ℝ} {v₁ v₂ : Fin N → Fin m → ℝ}
    {s : ℕ} (hx_bar : ∀ l : Fin N, l.val < s → x_bar₁ l.castSucc = x_bar₂ l.castSucc)
    (hv : ∀ l : Fin N, l.val < s → v₁ l = v₂ l) :
    predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar₁ v₁ s =
      predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar₂ v₂ s := by
  ext θ; simp only [mem_predictedNonFalsifiedSet_iff]; refine forall_congr' fun t ↦ ?_
  have hxt := predictedStateTraj_congr sys K θ_bar_k x_k
    (fun l hl ↦ hx_bar l (lt_trans hl t.isLt)) (fun l hl ↦ hv l (lt_trans hl t.isLt))
  have hxnext := predictedStateTraj_congr sys K θ_bar_k x_k
    (fun l hl ↦ hx_bar l (lt_of_le_of_lt (Nat.le_of_lt_succ hl) t.isLt))
    (fun l hl ↦ hv l (lt_of_le_of_lt (Nat.le_of_lt_succ hl) t.isLt))
  have hut : predictedInputTraj sys K θ_bar_k x_k x_bar₁ v₁ t.val =
      predictedInputTraj sys K θ_bar_k x_k x_bar₂ v₂ t.val := by
    rw [predictedInputTraj_def, predictedInputTraj_def]; split_ifs with ht
    · change affineControlLaw K (x_bar₁ (Fin.castSucc ⟨t.val, ht⟩)) (v₁ ⟨t.val, ht⟩) _ =
        affineControlLaw K (x_bar₂ (Fin.castSucc ⟨t.val, ht⟩)) (v₂ ⟨t.val, ht⟩) _
      rw [hx_bar ⟨t.val, ht⟩ t.isLt, hv ⟨t.val, ht⟩ t.isLt, hxt]
    · rfl
  rw [hxt, hxnext, hut]

/-- **Single-step lookahead input invariance**: at `s = 1` (`0 < N`), `predictedNonFalsifiedSet`
depends on `v` exclusively through `v ⟨0, hN⟩`. -/
theorem predictedNonFalsifiedSet_one_congr (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ)
    (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) {v₁ v₂ : Fin N → Fin m → ℝ} (hN : 0 < N)
    (hv0 : v₁ ⟨0, hN⟩ = v₂ ⟨0, hN⟩) :
    predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v₁ 1 =
      predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v₂ 1 := by
  refine predictedNonFalsifiedSet_congr sys K θ_bar_k x_k (fun _ _ ↦ rfl) fun l hl ↦ ?_
  have hl0 : l = ⟨0, hN⟩ := by ext; simp; omega
  exact hl0 ▸ hv0

/-- Explicit one-step characterization of `predictedNonFalsifiedSet ... 1` for `0 < N`. -/
theorem predictedNonFalsifiedSet_one_eq (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ)
    (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) (hN : 0 < N) :
    predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v 1 =
      {θ | (sys.stateMat θ_bar_k - sys.stateMat θ) *ᵥ x_k +
        (sys.inputMat θ_bar_k - sys.inputMat θ) *ᵥ
          affineControlLaw K (x_bar 0) (v ⟨0, hN⟩) x_k ∈ sys.disturbanceSet} := by
  ext θ
  simp only [mem_predictedNonFalsifiedSet_iff, Fin.forall_fin_one, Fin.val_zero,
    predictedStateTraj_succ, predictedStateTraj_zero, Set.mem_ofPred_eq]
  rw [predictedInputTraj_of_lt sys K θ_bar_k x_k x_bar v hN, predictedStateTraj_zero]
  have h0 : (⟨0, Nat.lt_succ_of_lt hN⟩ : Fin (N + 1)) = 0 := rfl
  rw [h0, Matrix.sub_mulVec, Matrix.sub_mulVec]
  have heq : sys.stateMat θ_bar_k *ᵥ x_k +
        sys.inputMat θ_bar_k *ᵥ affineControlLaw K (x_bar 0) (v ⟨0, hN⟩) x_k -
        sys.stateMat θ *ᵥ x_k -
        sys.inputMat θ *ᵥ affineControlLaw K (x_bar 0) (v ⟨0, hN⟩) x_k =
      (sys.stateMat θ_bar_k *ᵥ x_k - sys.stateMat θ *ᵥ x_k) +
        (sys.inputMat θ_bar_k *ᵥ affineControlLaw K (x_bar 0) (v ⟨0, hN⟩) x_k -
          sys.inputMat θ *ᵥ affineControlLaw K (x_bar 0) (v ⟨0, hN⟩) x_k) := by abel
  rw [heq]

/-- When `x_k = 0`, `sys.stateMat θ *ᵥ predictedStateTraj ... 0` vanishes identically. -/
theorem stateMat_mulVec_predictedStateTraj_zero_of_zero (K : Matrix (Fin m) (Fin n) ℝ)
    (θ θ_bar_k : Fin p → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) :
    sys.stateMat θ *ᵥ predictedStateTraj sys K θ_bar_k 0 x_bar v 0 = 0 := by simp

/-- **Absence of state-matrix dual action at `N_θ = 1` from `x_k = 0`**: `predictedNonFalsifiedSet`
at `s = 1` and `x_k = 0` is independent of `A0` and `A_param`. -/
theorem predictedNonFalsifiedSet_one_indep_A_param (A0' : Matrix (Fin n) (Fin n) ℝ)
    (A_param' : Fin p → Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ_bar_k : Fin p → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) :
    predictedNonFalsifiedSet { sys with A0 := A0', A_param := A_param' } K θ_bar_k 0 x_bar v 1 =
      predictedNonFalsifiedSet sys K θ_bar_k 0 x_bar v 1 := by
  let sys' : UncertainLinearSystem n m p n_y n_θ n_w n_c :=
    { sys with A0 := A0', A_param := A_param' }
  have hu0 : predictedInputTraj sys' K θ_bar_k 0 x_bar v 0 =
      predictedInputTraj sys K θ_bar_k 0 x_bar v 0 := by
    rw [predictedInputTraj_def, predictedInputTraj_def]; split_ifs <;> rfl
  ext θ
  simp only [mem_predictedNonFalsifiedSet_iff, Fin.forall_fin_one, Fin.val_zero,
    predictedStateTraj_succ, predictedStateTraj_zero, Matrix.mulVec_zero, zero_add, sub_zero]
  rw [hu0]; rfl

end PredictedParamExplicitSys

/-- Whenever `sys.paramSetOf h_θ_k` is compact, every `predictedParamSet` is compact. -/
theorem isCompact_predictedParamSet {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    {h_θ_k : Fin n_θ → ℝ} (hcomp : IsCompact (sys.paramSetOf h_θ_k))
    (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) (s : ℕ) :
    IsCompact (predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s) :=
  hcomp.of_isClosed_subset (isClosed_predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s)
    (predictedParamSet_subset_paramSetOf sys h_θ_k K θ_bar_k x_k x_bar v s)

/-- `θ_bar_k` belongs to `predictedNonFalsifiedSet ... s` whenever `0 ∈ sys.disturbanceSet`. -/
theorem mem_predictedNonFalsifiedSet_self {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ) (x_k : Fin n → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) (s : ℕ)
    (hw0 : (0 : Fin n → ℝ) ∈ sys.disturbanceSet) :
    θ_bar_k ∈ predictedNonFalsifiedSet sys K θ_bar_k x_k x_bar v s := by
  rw [mem_predictedNonFalsifiedSet_iff]; intro t
  have hzero : predictedStateTraj sys K θ_bar_k x_k x_bar v (t.val + 1) -
      sys.stateMat θ_bar_k *ᵥ predictedStateTraj sys K θ_bar_k x_k x_bar v t.val -
      sys.inputMat θ_bar_k *ᵥ predictedInputTraj sys K θ_bar_k x_k x_bar v t.val = 0 := by
    rw [predictedStateTraj_succ]; abel
  exact hzero ▸ hw0

/-- **Nominal parameter membership**: if `θ_bar_k ∈ sys.paramSetOf h_θ_k` and
`0 ∈ sys.disturbanceSet`, then `θ_bar_k ∈ predictedParamSet ... s` for every `s : ℕ`. -/
theorem mem_predictedParamSet_self {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    {h_θ_k : Fin n_θ → ℝ} (K : Matrix (Fin m) (Fin n) ℝ) {θ_bar_k : Fin p → ℝ}
    (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) (s : ℕ)
    (hθ_bar : θ_bar_k ∈ sys.paramSetOf h_θ_k) (hw0 : (0 : Fin n → ℝ) ∈ sys.disturbanceSet) :
    θ_bar_k ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s := by
  rw [predictedParamSet_eq_inter]
  exact ⟨hθ_bar, mem_predictedNonFalsifiedSet_self K θ_bar_k x_k x_bar v s hw0⟩

/-- **Nonemptiness of every predicted parameter set** under `θ_bar_k ∈ sys.paramSetOf h_θ_k` and
`0 ∈ sys.disturbanceSet`. -/
theorem predictedParamSet_nonempty {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c}
    {h_θ_k : Fin n_θ → ℝ} (K : Matrix (Fin m) (Fin n) ℝ) {θ_bar_k : Fin p → ℝ}
    (x_k : Fin n → ℝ) (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ) (s : ℕ)
    (hθ_bar : θ_bar_k ∈ sys.paramSetOf h_θ_k) (hw0 : (0 : Fin n → ℝ) ∈ sys.disturbanceSet) :
    (predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s).Nonempty :=
  ⟨θ_bar_k, mem_predictedParamSet_self K x_k x_bar v s hθ_bar hw0⟩

/-- **Unconstrained state-only parameters at `N_θ = 1` and `x_k = 0`**: if `sys.B_param i = 0`,
varying `θ i` leaves membership in `predictedNonFalsifiedSet sys K θ_bar_k 0 x_bar v 1` invariant.
-/
theorem mem_predictedNonFalsifiedSet_one_update_iff_of_B_param_eq_zero
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (K : Matrix (Fin m) (Fin n) ℝ) (θ_bar_k : Fin p → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (v : Fin N → Fin m → ℝ)
    {i : Fin p} (hBi : sys.B_param i = 0) (θ : Fin p → ℝ) (c : ℝ) :
    Function.update θ i c ∈ predictedNonFalsifiedSet sys K θ_bar_k 0 x_bar v 1 ↔
      θ ∈ predictedNonFalsifiedSet sys K θ_bar_k 0 x_bar v 1 := by
  have hinput : sys.inputMat (Function.update θ i c) = sys.inputMat θ := by
    rw [sys.inputMat_def, sys.inputMat_def]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij; simp [hBi]
    · simp [Function.update_of_ne hij]
  simp only [mem_predictedNonFalsifiedSet_iff, Fin.forall_fin_one, Fin.val_zero,
    predictedStateTraj_succ, predictedStateTraj_zero, Matrix.mulVec_zero, zero_add, sub_zero,
    hinput]

end PredictedParamTheorems

/-! ### 2. Predicted state tube and robust LP duality (Section III.B) -/

section PredictedStateTube

variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

/-- Predicted state-tube vertex $\hat{x}_{l|k}^j = \hat{z}_{l|k} + \hat{\alpha}_{l|k} x^j$. -/
def predTubeVertex (X0 : TubePolytope n n_x q) (z_hat : Fin n → ℝ) (α_hat : ℝ) (j : Fin q) :
    Fin n → ℝ := z_hat + α_hat • X0.vertices j
lemma predTubeVertex_def (X0 : TubePolytope n n_x q) (z_hat : Fin n → ℝ) (α_hat : ℝ) (j : Fin q) :
    predTubeVertex X0 z_hat α_hat j = z_hat + α_hat • X0.vertices j := rfl
@[simp, grind =] lemma predTubeVertex_apply (X0 : TubePolytope n n_x q) (z_hat : Fin n → ℝ)
    (α_hat : ℝ) (j : Fin q) (i : Fin n) :
    predTubeVertex X0 z_hat α_hat j i = z_hat i + α_hat * X0.vertices j i := rfl

/-- Predicted control input $\hat{u}_{l|k}^j = K(\hat{x}_{l|k}^j - \bar{x}_{l|k}) + v_{l|k}$. -/
def predTubeInputVertex (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_hat x_bar : Fin n → ℝ) (α_hat : ℝ) (v : Fin m → ℝ) (j : Fin q) : Fin m → ℝ :=
  affineControlLaw K x_bar v (predTubeVertex X0 z_hat α_hat j)
lemma predTubeInputVertex_def (X0 : TubePolytope n n_x q) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_hat x_bar : Fin n → ℝ) (α_hat : ℝ) (v : Fin m → ℝ) (j : Fin q) :
    predTubeInputVertex X0 K z_hat x_bar α_hat v j =
      affineControlLaw K x_bar v (predTubeVertex X0 z_hat α_hat j) := rfl
@[simp, grind =] lemma predTubeInputVertex_apply (X0 : TubePolytope n n_x q)
    (K : Matrix (Fin m) (Fin n) ℝ) (z_hat x_bar : Fin n → ℝ) (α_hat : ℝ) (v : Fin m → ℝ)
    (j : Fin q) (i : Fin m) :
    predTubeInputVertex X0 K z_hat x_bar α_hat v j i =
      (K *ᵥ (predTubeVertex X0 z_hat α_hat j - x_bar)) i + v i := rfl

section PredictedStateTubeExplicit

variable (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (X0 : TubePolytope n n_x q)
  (K : Matrix (Fin m) (Fin n) ℝ)

/-- Predicted regressor matrix $\hat{D}_{l|k}^j = D(\hat{x}_{l|k}^j, \hat{u}_{l|k}^j)$. -/
def predTubeRegressorVertex (z_hat x_bar : Fin n → ℝ) (α_hat : ℝ) (v : Fin m → ℝ) (j : Fin q) :
    Matrix (Fin n) (Fin p) ℝ :=
  sys.regressorMat (predTubeVertex X0 z_hat α_hat j)
    (predTubeInputVertex X0 K z_hat x_bar α_hat v j)
lemma predTubeRegressorVertex_def (z_hat x_bar : Fin n → ℝ) (α_hat : ℝ) (v : Fin m → ℝ)
    (j : Fin q) : predTubeRegressorVertex sys X0 K z_hat x_bar α_hat v j =
      sys.regressorMat (predTubeVertex X0 z_hat α_hat j)
        (predTubeInputVertex X0 K z_hat x_bar α_hat v j) := rfl
@[simp, grind =] lemma predTubeRegressorVertex_apply (z_hat x_bar : Fin n → ℝ) (α_hat : ℝ)
    (v : Fin m → ℝ) (j : Fin q) (row : Fin n) (col : Fin p) :
    predTubeRegressorVertex sys X0 K z_hat x_bar α_hat v j row col =
      (sys.A_param col *ᵥ predTubeVertex X0 z_hat α_hat j) row +
        (sys.B_param col *ᵥ predTubeInputVertex X0 K z_hat x_bar α_hat v j) row := rfl

/-- Repaired predicted vertex residual $\hat{d}_{l|k}^j = A_0 \hat{x}_{l|k}^j + B_0 \hat{u}_{l|k}^j
- \hat{z}_{l+1|k}$. -/
def predTubeResidualVertex (z_hat_cur z_hat_next x_bar : Fin n → ℝ) (α_hat_cur : ℝ)
    (v : Fin m → ℝ) (j : Fin q) : Fin n → ℝ :=
  sys.nominalResidual (predTubeVertex X0 z_hat_cur α_hat_cur j)
    (predTubeInputVertex X0 K z_hat_cur x_bar α_hat_cur v j) z_hat_next
lemma predTubeResidualVertex_def (z_hat_cur z_hat_next x_bar : Fin n → ℝ) (α_hat_cur : ℝ)
    (v : Fin m → ℝ) (j : Fin q) :
    predTubeResidualVertex sys X0 K z_hat_cur z_hat_next x_bar α_hat_cur v j =
      sys.nominalResidual (predTubeVertex X0 z_hat_cur α_hat_cur j)
        (predTubeInputVertex X0 K z_hat_cur x_bar α_hat_cur v j) z_hat_next := rfl
@[simp, grind =] lemma predTubeResidualVertex_apply (z_hat_cur z_hat_next x_bar : Fin n → ℝ)
    (α_hat_cur : ℝ) (v : Fin m → ℝ) (j : Fin q) (row : Fin n) :
    predTubeResidualVertex sys X0 K z_hat_cur z_hat_next x_bar α_hat_cur v j row =
      (sys.A0 *ᵥ predTubeVertex X0 z_hat_cur α_hat_cur j) row +
        (sys.B0 *ᵥ predTubeInputVertex X0 K z_hat_cur x_bar α_hat_cur v j) row -
        z_hat_next row := rfl

/-- Literal unhatted-vertex residual $A_0 x_{l|k}^j + B_0 u_{l|k}^j - \hat{z}_{l+1|k}$ using
robust-tube parameters `(z_cur, α_cur)` instead of `(z_hat_cur, α_hat_cur)`. -/
def literalPredTubeResidualVertex (z_cur z_hat_next x_bar : Fin n → ℝ) (α_cur : ℝ)
    (v : Fin m → ℝ) (j : Fin q) : Fin n → ℝ :=
  sys.nominalResidual (predTubeVertex X0 z_cur α_cur j)
    (predTubeInputVertex X0 K z_cur x_bar α_cur v j) z_hat_next
lemma literalPredTubeResidualVertex_def (z_cur z_hat_next x_bar : Fin n → ℝ) (α_cur : ℝ)
    (v : Fin m → ℝ) (j : Fin q) :
    literalPredTubeResidualVertex sys X0 K z_cur z_hat_next x_bar α_cur v j =
      sys.nominalResidual (predTubeVertex X0 z_cur α_cur j)
        (predTubeInputVertex X0 K z_cur x_bar α_cur v j) z_hat_next := rfl
@[simp, grind =] lemma literalPredTubeResidualVertex_apply (z_cur z_hat_next x_bar : Fin n → ℝ)
    (α_cur : ℝ) (v : Fin m → ℝ) (j : Fin q) (row : Fin n) :
    literalPredTubeResidualVertex sys X0 K z_cur z_hat_next x_bar α_cur v j row =
      (sys.A0 *ᵥ predTubeVertex X0 z_cur α_cur j) row +
        (sys.B0 *ᵥ predTubeInputVertex X0 K z_cur x_bar α_cur v j) row - z_hat_next row := rfl

/-- Exact transition decomposition $A(\theta)\hat{x}_{l|k}^j + B(\theta)\hat{u}_{l|k}^j + w -
\hat{z}_{l+1|k} = \hat{d}_{l|k}^j + \hat{D}_{l|k}^j \theta + w$. -/
theorem step_predTubeVertex_sub_eq (θ : Fin p → ℝ) (z_hat_cur z_hat_next x_bar : Fin n → ℝ)
    (α_hat_cur : ℝ) (v : Fin m → ℝ) (w : Fin n → ℝ) (j : Fin q) :
    sys.step θ (predTubeVertex X0 z_hat_cur α_hat_cur j)
        (affineControlLaw K x_bar v (predTubeVertex X0 z_hat_cur α_hat_cur j)) w - z_hat_next =
      predTubeResidualVertex sys X0 K z_hat_cur z_hat_next x_bar α_hat_cur v j +
        predTubeRegressorVertex sys X0 K z_hat_cur x_bar α_hat_cur v j *ᵥ θ + w := by
  rw [← predTubeInputVertex_def, sys.step_def, ← sys.nominal_add_regressorMat_mulVec,
    predTubeResidualVertex_def, sys.nominalResidual_def, predTubeRegressorVertex_def]; abel

/-- Set-theoretic predicted state-tube inclusion semantics across stages `0 ≤ l < N`. -/
def SatisfiesPredictedTubeSemantics (N N_θ : ℕ) (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_bar z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (v : Fin N → Fin m → ℝ) : Prop :=
  x_k ∈ X0.homotheticSet (z_hat 0) (α_hat 0) ∧
    ∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z_hat l.castSucc) (α_hat l.castSucc),
      ∀ θ ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ),
      ∀ w ∈ sys.disturbanceSet,
        sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
          X0.homotheticSet (z_hat l.succ) (α_hat l.succ)
lemma satisfiesPredictedTubeSemantics_def (N N_θ : ℕ) (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_bar z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (v : Fin N → Fin m → ℝ) :
    SatisfiesPredictedTubeSemantics sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat v =
      (x_k ∈ X0.homotheticSet (z_hat 0) (α_hat 0) ∧
        ∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z_hat l.castSucc) (α_hat l.castSucc),
          ∀ θ ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ),
          ∀ w ∈ sys.disturbanceSet, sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
            X0.homotheticSet (z_hat l.succ) (α_hat l.succ)) := rfl

/-- Dual bilinear LP multiplier constraints for the predicted state tube. -/
def SatisfiesPredictedTubeLP (N N_θ : ℕ) (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_bar z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (v : Fin N → Fin m → ℝ) (Λ_hat : ∀ l : Fin N, Fin q →
      Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ) : Prop :=
  (∀ l : Fin N, ∀ j : Fin q, ∀ r c, 0 ≤ Λ_hat l j r c) ∧
    -X0.H_x *ᵥ z_hat 0 - α_hat 0 • 1 ≤ -X0.H_x *ᵥ x_k ∧
    (∀ l : Fin N, ∀ j : Fin q,
      Λ_hat l j *ᵥ predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ) +
        X0.H_x *ᵥ predTubeResidualVertex sys X0 K (z_hat l.castSucc) (z_hat l.succ)
          (x_bar l.castSucc) (α_hat l.castSucc) (v l) j - α_hat l.succ • 1 ≤ -supportWBar sys X0) ∧
    (∀ l : Fin N, ∀ j : Fin q,
      X0.H_x * predTubeRegressorVertex sys X0 K (z_hat l.castSucc) (x_bar l.castSucc)
        (α_hat l.castSucc) (v l) j =
        Λ_hat l j * predictedParamMat sys K θ_bar_k x_k x_bar v (min l.val N_θ))
lemma satisfiesPredictedTubeLP_def (N N_θ : ℕ) (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_bar z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (v : Fin N → Fin m → ℝ) (Λ_hat : ∀ l : Fin N, Fin q →
      Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ) :
    SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat v Λ_hat =
      ((∀ l : Fin N, ∀ j : Fin q, ∀ r c, 0 ≤ Λ_hat l j r c) ∧
        -X0.H_x *ᵥ z_hat 0 - α_hat 0 • 1 ≤ -X0.H_x *ᵥ x_k ∧
        (∀ l : Fin N, ∀ j : Fin q,
          Λ_hat l j *ᵥ predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ) +
            X0.H_x *ᵥ predTubeResidualVertex sys X0 K (z_hat l.castSucc) (z_hat l.succ)
              (x_bar l.castSucc) (α_hat l.castSucc) (v l) j -
            α_hat l.succ • 1 ≤ -supportWBar sys X0) ∧
        (∀ l : Fin N, ∀ j : Fin q,
          X0.H_x * predTubeRegressorVertex sys X0 K (z_hat l.castSucc) (x_bar l.castSucc)
            (α_hat l.castSucc) (v l) j =
            Λ_hat l j * predictedParamMat sys K θ_bar_k x_k x_bar v (min l.val N_θ))) := rfl

/-- Literal counterpart of `SatisfiesPredictedTubeLP` using `literalPredTubeResidualVertex`
at robust-tube parameters `(z, α)`. -/
def SatisfiesLiteralPredictedTubeLP (N N_θ : ℕ) (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_bar z : Fin (N + 1) → Fin n → ℝ) (α : Fin (N + 1) → ℝ)
    (z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ)
    (Λ_hat : ∀ l : Fin N, Fin q →
      Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ) : Prop :=
  (∀ l : Fin N, ∀ j : Fin q, ∀ r c, 0 ≤ Λ_hat l j r c) ∧
    -X0.H_x *ᵥ z_hat 0 - α_hat 0 • 1 ≤ -X0.H_x *ᵥ x_k ∧
    (∀ l : Fin N, ∀ j : Fin q,
      Λ_hat l j *ᵥ predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ) +
        X0.H_x *ᵥ literalPredTubeResidualVertex sys X0 K (z l.castSucc) (z_hat l.succ)
          (x_bar l.castSucc) (α l.castSucc) (v l) j - α_hat l.succ • 1 ≤ -supportWBar sys X0) ∧
    (∀ l : Fin N, ∀ j : Fin q,
      X0.H_x * predTubeRegressorVertex sys X0 K (z_hat l.castSucc) (x_bar l.castSucc)
        (α_hat l.castSucc) (v l) j =
        Λ_hat l j * predictedParamMat sys K θ_bar_k x_k x_bar v (min l.val N_θ))
lemma satisfiesLiteralPredictedTubeLP_def (N N_θ : ℕ) (x_k : Fin n → ℝ) (h_θ_k : Fin n_θ → ℝ)
    (θ_bar_k : Fin p → ℝ) (x_bar z : Fin (N + 1) → Fin n → ℝ) (α : Fin (N + 1) → ℝ)
    (z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ)
    (Λ_hat : ∀ l : Fin N, Fin q →
      Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ) :
    SatisfiesLiteralPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z α z_hat α_hat
        v Λ_hat =
      ((∀ l : Fin N, ∀ j : Fin q, ∀ r c, 0 ≤ Λ_hat l j r c) ∧
        -X0.H_x *ᵥ z_hat 0 - α_hat 0 • 1 ≤ -X0.H_x *ᵥ x_k ∧
        (∀ l : Fin N, ∀ j : Fin q,
          Λ_hat l j *ᵥ predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ) +
            X0.H_x *ᵥ literalPredTubeResidualVertex sys X0 K (z l.castSucc) (z_hat l.succ)
              (x_bar l.castSucc) (α l.castSucc) (v l) j -
            α_hat l.succ • 1 ≤ -supportWBar sys X0) ∧
        (∀ l : Fin N, ∀ j : Fin q,
          X0.H_x * predTubeRegressorVertex sys X0 K (z_hat l.castSucc) (x_bar l.castSucc)
            (α_hat l.castSucc) (v l) j =
            Λ_hat l j * predictedParamMat sys K θ_bar_k x_k x_bar v (min l.val N_θ))) := rfl

/-- When `(z, α) = (z_hat, α_hat)`, `SatisfiesLiteralPredictedTubeLP` coincides with
`SatisfiesPredictedTubeLP`. -/
theorem satisfiesLiteralPredictedTubeLP_self_iff (N N_θ : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (x_bar z_hat : Fin (N + 1) → Fin n → ℝ)
    (α_hat : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ)
    (Λ_hat : ∀ l : Fin N, Fin q →
      Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ) :
    SatisfiesLiteralPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat
        z_hat α_hat v Λ_hat ↔
      SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat v Λ_hat :=
  Iff.rfl

/-- Any state tube `(z, α)` robust across `sys.paramSetOf h_θ_k` satisfies
`SatisfiesPredictedTubeSemantics` for every `N_θ` and `θ_bar_k`. -/
theorem satisfiesPredictedTubeSemantics_of_paramSetOf (N N_θ : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (x_bar z : Fin (N + 1) → Fin n → ℝ)
    (α : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ) (h0 : x_k ∈ X0.homotheticSet (z 0) (α 0))
    (hrob : ∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z l.castSucc) (α l.castSucc),
      ∀ θ ∈ sys.paramSetOf h_θ_k, ∀ w ∈ sys.disturbanceSet,
        sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
          X0.homotheticSet (z l.succ) (α l.succ)) :
    SatisfiesPredictedTubeSemantics sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z α v :=
  ⟨h0, fun l x hx θ hθ w hw ↦ hrob l x hx θ
    (predictedParamSet_subset_paramSetOf sys h_θ_k K θ_bar_k x_k x_bar v _ hθ) w hw⟩

/-- Zero-padding a robust multiplier family `Λ` via `Matrix.fromCols (Λ l j) 0` directly satisfies
`SatisfiesPredictedTubeLP`. -/
theorem satisfiesPredictedTubeLP_fromCols_zero (N N_θ : ℕ) (x_k : Fin n → ℝ)
    (h_θ_k : Fin n_θ → ℝ) (θ_bar_k : Fin p → ℝ) (x_bar z : Fin (N + 1) → Fin n → ℝ)
    (α : Fin (N + 1) → ℝ) (v : Fin N → Fin m → ℝ) (Λ : Fin N → Fin q → Matrix (Fin n_x) (Fin n_θ) ℝ)
    (hnn : ∀ l : Fin N, ∀ j : Fin q, ∀ r c, 0 ≤ Λ l j r c)
    (h0 : -X0.H_x *ᵥ z 0 - α 0 • 1 ≤ -X0.H_x *ᵥ x_k)
    (hineq : ∀ l : Fin N, ∀ j : Fin q,
      Λ l j *ᵥ h_θ_k + X0.H_x *ᵥ predTubeResidualVertex sys X0 K (z l.castSucc) (z l.succ)
        (x_bar l.castSucc) (α l.castSucc) (v l) j - α l.succ • 1 ≤ -supportWBar sys X0)
    (heq : ∀ l : Fin N, ∀ j : Fin q,
      X0.H_x * predTubeRegressorVertex sys X0 K (z l.castSucc) (x_bar l.castSucc)
        (α l.castSucc) (v l) j = Λ l j * sys.H_θ) :
    SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z α v
      (fun l j ↦ Matrix.fromCols (Λ l j) 0) := by
  refine ⟨fun l j r c ↦ ?_, h0, fun l j ↦ ?_, fun l j ↦ ?_⟩
  · cases c with | inl c₁ => exact hnn l j r c₁ | inr _ => exact le_rfl
  · have hmul : Matrix.fromCols (Λ l j) (0 : Matrix (Fin n_x) (Fin (min l.val N_θ) × Fin n_w) ℝ) *ᵥ
        predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ) = Λ l j *ᵥ h_θ_k := by
      ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hmul]; exact hineq l j
  · have hmul : Matrix.fromCols (Λ l j) (0 : Matrix (Fin n_x) (Fin (min l.val N_θ) × Fin n_w) ℝ) *
        predictedParamMat sys K θ_bar_k x_k x_bar v (min l.val N_θ) = Λ l j * sys.H_θ := by
      ext r c; simp [Matrix.mul_apply, Fintype.sum_sum_type]
    rw [hmul]; exact heq l j

end PredictedStateTubeExplicit

@[simp, grind =] lemma satisfiesPredictedTubeSemantics_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {x_bar z_hat : Fin (N + 1) → Fin n → ℝ}
    {α_hat : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ} :
    SatisfiesPredictedTubeSemantics sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat v ↔
      x_k ∈ X0.homotheticSet (z_hat 0) (α_hat 0) ∧
        ∀ l : Fin N, ∀ x ∈ X0.homotheticSet (z_hat l.castSucc) (α_hat l.castSucc),
          ∀ θ ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ),
          ∀ w ∈ sys.disturbanceSet, sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
            X0.homotheticSet (z_hat l.succ) (α_hat l.succ) := Iff.rfl

@[simp, grind =] lemma satisfiesPredictedTubeLP_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {x_bar z_hat : Fin (N + 1) → Fin n → ℝ}
    {α_hat : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ}
    {Λ_hat : ∀ l : Fin N, Fin q →
      Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ} :
    SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat v Λ_hat ↔
      (∀ l : Fin N, ∀ j : Fin q, ∀ r c, 0 ≤ Λ_hat l j r c) ∧
        -X0.H_x *ᵥ z_hat 0 - α_hat 0 • 1 ≤ -X0.H_x *ᵥ x_k ∧
        (∀ l : Fin N, ∀ j : Fin q,
          Λ_hat l j *ᵥ predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ) +
            X0.H_x *ᵥ predTubeResidualVertex sys X0 K (z_hat l.castSucc) (z_hat l.succ)
              (x_bar l.castSucc) (α_hat l.castSucc) (v l) j -
            α_hat l.succ • 1 ≤ -supportWBar sys X0) ∧
        (∀ l : Fin N, ∀ j : Fin q,
          X0.H_x * predTubeRegressorVertex sys X0 K (z_hat l.castSucc) (x_bar l.castSucc)
            (α_hat l.castSucc) (v l) j =
            Λ_hat l j * predictedParamMat sys K θ_bar_k x_k x_bar v (min l.val N_θ)) := Iff.rfl

@[simp, grind =] lemma satisfiesLiteralPredictedTubeLP_iff
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    {K : Matrix (Fin m) (Fin n) ℝ} {N N_θ : ℕ} {x_k : Fin n → ℝ} {h_θ_k : Fin n_θ → ℝ}
    {θ_bar_k : Fin p → ℝ} {x_bar z : Fin (N + 1) → Fin n → ℝ} {α : Fin (N + 1) → ℝ}
    {z_hat : Fin (N + 1) → Fin n → ℝ} {α_hat : Fin (N + 1) → ℝ} {v : Fin N → Fin m → ℝ}
    {Λ_hat : ∀ l : Fin N, Fin q →
      Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ} :
    SatisfiesLiteralPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z α z_hat α_hat
        v Λ_hat ↔
      (∀ l : Fin N, ∀ j : Fin q, ∀ r c, 0 ≤ Λ_hat l j r c) ∧
        -X0.H_x *ᵥ z_hat 0 - α_hat 0 • 1 ≤ -X0.H_x *ᵥ x_k ∧
        (∀ l : Fin N, ∀ j : Fin q,
          Λ_hat l j *ᵥ predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ) +
            X0.H_x *ᵥ literalPredTubeResidualVertex sys X0 K (z l.castSucc) (z_hat l.succ)
              (x_bar l.castSucc) (α l.castSucc) (v l) j -
            α_hat l.succ • 1 ≤ -supportWBar sys X0) ∧
        (∀ l : Fin N, ∀ j : Fin q,
          X0.H_x * predTubeRegressorVertex sys X0 K (z_hat l.castSucc) (x_bar l.castSucc)
            (α_hat l.castSucc) (v l) j =
            Λ_hat l j * predictedParamMat sys K θ_bar_k x_k x_bar v (min l.val N_θ)) := Iff.rfl

private lemma step_affineControlLaw_convex_combination
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) (K : Matrix (Fin m) (Fin n) ℝ)
    (θ : Fin p → ℝ) (x_bar : Fin n → ℝ) (v : Fin m → ℝ) (w : Fin n → ℝ)
    {x₁ x₂ : Fin n → ℝ} {a b : ℝ} (hab : a + b = 1) :
    sys.step θ (a • x₁ + b • x₂) (affineControlLaw K x_bar v (a • x₁ + b • x₂)) w =
      a • sys.step θ x₁ (affineControlLaw K x_bar v x₁) w +
        b • sys.step θ x₂ (affineControlLaw K x_bar v x₂) w := by
  have hb_eq : b = 1 - a := by linarith
  rw [sys.step_affineControlLaw, sys.step_affineControlLaw, sys.step_affineControlLaw]
  have hsub : a • x₁ + b • x₂ - x_bar = a • (x₁ - x_bar) + b • (x₂ - x_bar) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hb_eq]; ring
  rw [hsub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hb_eq]; ring

private lemma forall_homotheticSet_step_mem_iff_forall_vertex
    (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ) (θ : Fin p → ℝ)
    (z_cur z_next x_bar : Fin n → ℝ) (α_cur α_next : ℝ) (v : Fin m → ℝ) (w : Fin n → ℝ) :
    (∀ x ∈ X0.homotheticSet z_cur α_cur,
      sys.step θ x (affineControlLaw K x_bar v x) w ∈ X0.homotheticSet z_next α_next) ↔
    (∀ j : Fin q, sys.step θ (predTubeVertex X0 z_cur α_cur j)
      (affineControlLaw K x_bar v (predTubeVertex X0 z_cur α_cur j)) w ∈
      X0.homotheticSet z_next α_next) := by
  refine ⟨fun hx j ↦ hx _ (X0.translated_vertex_mem_homotheticSet hX0 z_cur α_cur j), fun hvtx ↦ ?_⟩
  rw [X0.homotheticSet_eq_convexHull_vertices hX0 z_cur α_cur]
  have hsub : Set.range (fun j : Fin q ↦ z_cur + α_cur • X0.vertices j) ⊆
      {x : Fin n → ℝ | sys.step θ x (affineControlLaw K x_bar v x) w ∈
        X0.homotheticSet z_next α_next} := by rintro _ ⟨j, rfl⟩; exact hvtx j
  refine convexHull_min hsub fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_
  rw [Set.mem_ofPred_eq, step_affineControlLaw_convex_combination sys K θ x_bar v w hab]
  exact X0.convex_homotheticSet z_next α_next hx₁ hx₂ ha hb hab

/-- **Exact dual LP reformulation of predicted state-tube dynamics**: under `X0.IsValidPolytope`,
`θ_bar_k ∈ sys.paramSetOf h_θ_k`, `0 ∈ sys.disturbanceSet`, `IsCompact sys.disturbanceSet`, and
`0 ≤ α_hat l` for all `l`, `SatisfiesPredictedTubeSemantics` holds iff there exist entrywise
nonnegative dual multipliers `Λ_hat` satisfying `SatisfiesPredictedTubeLP`. -/
theorem predictedTubeSemantics_iff_exists_dual
    {sys : UncertainLinearSystem n m p n_y n_θ n_w n_c} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (K : Matrix (Fin m) (Fin n) ℝ) (N N_θ : ℕ)
    (x_k : Fin n → ℝ) {h_θ_k : Fin n_θ → ℝ} {θ_bar_k : Fin p → ℝ}
    (hθ_bar : θ_bar_k ∈ sys.paramSetOf h_θ_k) (hw0 : (0 : Fin n → ℝ) ∈ sys.disturbanceSet)
    (hw_comp : IsCompact sys.disturbanceSet) (x_bar z_hat : Fin (N + 1) → Fin n → ℝ)
    {α_hat : Fin (N + 1) → ℝ} (hα_hat : ∀ l : Fin (N + 1), 0 ≤ α_hat l) (v : Fin N → Fin m → ℝ) :
    SatisfiesPredictedTubeSemantics sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat v ↔
      ∃ Λ_hat,
        SatisfiesPredictedTubeLP sys X0 K N N_θ x_k h_θ_k θ_bar_k x_bar z_hat α_hat v Λ_hat := by
  have hinit : x_k ∈ X0.homotheticSet (z_hat 0) (α_hat 0) ↔
      -X0.H_x *ᵥ z_hat 0 - α_hat 0 • 1 ≤ -X0.H_x *ᵥ x_k := by
    rw [X0.mem_homotheticSet_iff_halfspace hX0 (hα_hat 0), Matrix.mulVec_sub]
    simp only [Pi.le_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      Matrix.neg_mulVec, Pi.neg_apply]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hstage : ∀ l : Fin N,
      (∀ x ∈ X0.homotheticSet (z_hat l.castSucc) (α_hat l.castSucc),
        ∀ θ ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ),
        ∀ w ∈ sys.disturbanceSet, sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
          X0.homotheticSet (z_hat l.succ) (α_hat l.succ)) ↔
      (∀ j : Fin q, ∃ Λ : Matrix (Fin n_x) (Fin n_θ ⊕ (Fin (min l.val N_θ) × Fin n_w)) ℝ,
        (∀ r c, 0 ≤ Λ r c) ∧
        Λ *ᵥ predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v (min l.val N_θ) +
          X0.H_x *ᵥ predTubeResidualVertex sys X0 K (z_hat l.castSucc) (z_hat l.succ)
            (x_bar l.castSucc) (α_hat l.castSucc) (v l) j - α_hat l.succ • 1 ≤ -supportWBar sys X0 ∧
        X0.H_x * predTubeRegressorVertex sys X0 K (z_hat l.castSucc) (x_bar l.castSucc)
          (α_hat l.castSucc) (v l) j =
          Λ * predictedParamMat sys K θ_bar_k x_k x_bar v (min l.val N_θ)) := by
    intro l; let s := min l.val N_θ
    have hne_θ := predictedParamSet_nonempty K x_k x_bar v s hθ_bar hw0
    have hswap :
        (∀ x ∈ X0.homotheticSet (z_hat l.castSucc) (α_hat l.castSucc),
          ∀ θ ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s, ∀ w ∈ sys.disturbanceSet,
            sys.step θ x (affineControlLaw K (x_bar l.castSucc) (v l) x) w ∈
              X0.homotheticSet (z_hat l.succ) (α_hat l.succ)) ↔
        (∀ j : Fin q, ∀ θ ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s,
          ∀ w ∈ sys.disturbanceSet,
            sys.step θ (predTubeVertex X0 (z_hat l.castSucc) (α_hat l.castSucc) j)
              (affineControlLaw K (x_bar l.castSucc) (v l)
                (predTubeVertex X0 (z_hat l.castSucc) (α_hat l.castSucc) j)) w ∈
              X0.homotheticSet (z_hat l.succ) (α_hat l.succ)) :=
      ⟨fun hall j θ hθ w hw ↦ hall _ (X0.translated_vertex_mem_homotheticSet hX0 _ _ j) θ hθ w hw,
        fun hvtx x hx θ hθ w hw ↦
          (forall_homotheticSet_step_mem_iff_forall_vertex sys hX0 K θ _ _ _ _ _ _ w).mpr
            (fun j ↦ hvtx j θ hθ w hw) x hx⟩
    rw [hswap]; refine forall_congr' fun j ↦ ?_
    let d_j := predTubeResidualVertex sys X0 K (z_hat l.castSucc) (z_hat l.succ)
      (x_bar l.castSucc) (α_hat l.castSucc) (v l) j
    let D_j := predTubeRegressorVertex sys X0 K (z_hat l.castSucc) (x_bar l.castSucc)
      (α_hat l.castSucc) (v l) j
    have hdist :
        (∀ θ ∈ predictedParamSet sys h_θ_k K θ_bar_k x_k x_bar v s, ∀ w ∈ sys.disturbanceSet,
          sys.step θ (predTubeVertex X0 (z_hat l.castSucc) (α_hat l.castSucc) j)
            (affineControlLaw K (x_bar l.castSucc) (v l)
              (predTubeVertex X0 (z_hat l.castSucc) (α_hat l.castSucc) j)) w ∈
            X0.homotheticSet (z_hat l.succ) (α_hat l.succ)) ↔
        (∀ θ ∈ Matrix.matrixPolyhedron (predictedParamMat sys K θ_bar_k x_k x_bar v s)
            (predictedParamRhs sys h_θ_k K θ_bar_k x_k x_bar v s),
          (X0.H_x * D_j) *ᵥ θ + (X0.H_x *ᵥ d_j - α_hat l.succ • 1) ≤ -supportWBar sys X0) := by
      rw [predictedParamSet_def]; refine forall₂_congr fun θ _ ↦ ?_
      have hw_iff :
          (∀ w ∈ sys.disturbanceSet,
            sys.step θ (predTubeVertex X0 (z_hat l.castSucc) (α_hat l.castSucc) j)
              (affineControlLaw K (x_bar l.castSucc) (v l)
                (predTubeVertex X0 (z_hat l.castSucc) (α_hat l.castSucc) j)) w ∈
              X0.homotheticSet (z_hat l.succ) (α_hat l.succ)) ↔
          (∀ r : Fin n_x, ∀ w ∈ sys.disturbanceSet,
            (X0.H_x *ᵥ w) r ≤ α_hat l.succ - (X0.H_x *ᵥ d_j) r - ((X0.H_x * D_j) *ᵥ θ) r) := by
        constructor
        · intro hw r w hwm
          have hmem := (X0.mem_homotheticSet_iff_halfspace hX0 (hα_hat l.succ)).mp (hw w hwm) r
          rw [step_predTubeVertex_sub_eq, Matrix.mulVec_add, Matrix.mulVec_add,
            Matrix.mulVec_mulVec] at hmem
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one] at hmem
          dsimp only [d_j, D_j]; linarith
        · intro hr w hwm
          rw [X0.mem_homotheticSet_iff_halfspace hX0 (hα_hat l.succ),
            step_predTubeVertex_sub_eq, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec]
          intro r; have hwr := hr r w hwm
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
          dsimp only [d_j, D_j] at hwr; linarith
      rw [hw_iff, Pi.le_def]; refine forall_congr' fun r ↦ ?_
      rw [forall_mem_disturbanceSet_le_iff_supportWBar_le ⟨0, hw0⟩ hw_comp X0 r]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.one_apply, mul_one]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hdist, Matrix.forall_mem_matrixPolyhedron_mulVec_add_le_iff hne_θ]
    refine exists_congr fun Λ ↦ and_congr_right fun _ ↦ ?_; rw [and_comm, eq_comm, add_sub_assoc]
  rw [satisfiesPredictedTubeSemantics_iff, hinit]
  refine ⟨fun ⟨h0, hst⟩ ↦ ?_, fun ⟨Λ_hat, hnn, h0, hineq, heq⟩ ↦
    ⟨h0, fun l ↦ (hstage l).mpr fun j ↦ ⟨Λ_hat l j, hnn l j, hineq l j, heq l j⟩⟩⟩
  choose Λ_hat hnn hineq heq using fun (l : Fin N) (j : Fin q) ↦ (hstage l).mp (hst l) j
  exact ⟨Λ_hat, hnn, h0, hineq, heq⟩

/-- **Source-erratum witness for `literalPredTubeResidualVertex`**: on a non-degenerate uncertain
linear system satisfying `IsWellPosedDomains` with a valid polytope `X0` (`[-1, 1]`), horizons
`N = 2` and `N_θ = 2`, a feasible robust tube `(z, α)`, and a strictly tighter feasible predicted
tube `(z_hat, α_hat)`, `SatisfiesPredictedTubeSemantics` holds while no `Λ_hat` satisfies
`SatisfiesLiteralPredictedTubeLP`. -/
theorem exists_predictedTubeSemantics_not_satisfiesLiteralPredictedTubeLP :
    ∃ (sys : UncertainLinearSystem 1 1 1 1 2 2 4) (X0 : TubePolytope 1 2 2)
      (z : Fin 3 → Fin 1 → ℝ) (α : Fin 3 → ℝ) (z_hat : Fin 3 → Fin 1 → ℝ) (α_hat : Fin 3 → ℝ),
      sys.IsWellPosedDomains ∧ X0.IsValidPolytope ∧
      (∀ l : Fin 3, 0 ≤ α l ∧ 0 ≤ α_hat l ∧
        X0.homotheticSet (z_hat l) (α_hat l) ⊆ X0.homotheticSet (z l) (α l)) ∧
      (0 : Fin 1 → ℝ) ∈ sys.paramSet ∧ (0 : Fin 1 → ℝ) ∈ X0.homotheticSet (z 0) (α 0) ∧
      (∀ l : Fin 2, ∀ x ∈ X0.homotheticSet (z l.castSucc) (α l.castSucc),
        ∀ θ ∈ sys.paramSet, ∀ w ∈ sys.disturbanceSet,
          sys.step θ x (affineControlLaw 0 0 0 x) w ∈ X0.homotheticSet (z l.succ) (α l.succ) ∧
          (x, affineControlLaw 0 0 0 x) ∈ sys.constraintSet) ∧
      SatisfiesPredictedTubeSemantics sys X0 0 2 2 0 sys.h_θ 0 0 z_hat α_hat 0 ∧
      ¬ ∃ Λ_hat, SatisfiesLiteralPredictedTubeLP sys X0 0 2 2 0 sys.h_θ 0 0
          z α z_hat α_hat 0 Λ_hat := by
  let H_ivl : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let F_box : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![1], ![-1], ![0], ![0]]
  let G_box : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of ![![0], ![0], ![1], ![-1]]
  let sys : UncertainLinearSystem 1 1 1 1 2 2 4 :=
    { A0 := 1, A_param := fun _ ↦ 0, B0 := 1, B_param := fun _ ↦ 1, C := 1,
      H_θ := H_ivl, h_θ := ![1, 1], H_w := H_ivl, h_w := ![1 / 4, 1 / 4], F := F_box, G := G_box }
  let X0 : TubePolytope 1 2 2 := { H_x := H_ivl, vertices := ![![1], ![-1]] }
  let α : Fin 3 → ℝ := ![1 / 2, 3 / 4, 1]
  let α_hat : Fin 3 → ℝ := ![0, 1 / 4, 1 / 2]
  have hmem_ivl : ∀ (b : ℝ) (v : Fin 1 → ℝ), H_ivl *ᵥ v ≤ ![b, b] ↔ -b ≤ v 0 ∧ v 0 ≤ b := by
    intro b v; simp only [Pi.le_def, Fin.forall_fin_two, Matrix.mulVec, dotProduct,
      Fintype.sum_unique, Fin.default_eq_zero, H_ivl, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, neg_mul]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
  have hcomp_ivl : ∀ (b : ℝ), 0 ≤ b → IsCompact (Matrix.matrixPolyhedron H_ivl ![b, b]) := by
    intro b hb; refine Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨Matrix.isClosed_matrixPolyhedron _ _, isBounded_iff_forall_norm_le.mpr ⟨b, fun v hv ↦ ?_⟩⟩
    rw [pi_norm_le_iff_of_nonneg hb]; intro i; rw [Subsingleton.elim i 0, Real.norm_eq_abs, abs_le]
    exact (hmem_ivl b v).mp hv
  have hθ0 : (0 : Fin 1 → ℝ) ∈ sys.paramSet := by
    rw [sys.mem_paramSet_iff]; change H_ivl *ᵥ 0 ≤ ![1, 1]; rw [hmem_ivl]; norm_num
  have hw0 : (0 : Fin 1 → ℝ) ∈ sys.disturbanceSet := by
    rw [sys.mem_disturbanceSet_iff]; change H_ivl *ᵥ 0 ≤ ![1 / 4, 1 / 4]; rw [hmem_ivl]; norm_num
  have hcomp_Z : IsCompact sys.constraintSet := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨sys.isClosed_constraintSet, isBounded_iff_forall_norm_le.mpr ⟨1, fun xu hxu ↦ ?_⟩⟩
    have h0 := hxu 0; have h1 := hxu 1; have h2 := hxu 2; have h3 := hxu 3
    simp only [Pi.add_apply, Pi.one_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique,
      Fin.default_eq_zero, sys, F_box, G_box, Matrix.of_apply, Matrix.cons_val] at h0 h1 h2 h3
    rw [Prod.norm_def, max_le_iff]; constructor <;>
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i; rw [Subsingleton.elim i 0]
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hX0 : X0.IsValidPolytope := by
    rw [X0.isValidPolytope_iff]; refine ⟨by omega, Set.Subset.antisymm ?_ ?_⟩
    · intro x hx
      have hb : -1 ≤ x 0 ∧ x 0 ≤ 1 := (hmem_ivl 1 x).mp
        (fun r ↦ by fin_cases r <;> [exact hx 0; exact hx 1])
      let a : ℝ := (1 + x 0) / 2; let b : ℝ := (1 - x 0) / 2
      have hcomb : a • X0.vertices 0 + b • X0.vertices 1 = x := by
        ext i; rw [Subsingleton.elim i 0]; dsimp [a, b, X0]; ring
      rw [X0.vertexHull_def, ← hcomb]
      exact convex_convexHull ℝ (Set.range X0.vertices)
        (subset_convexHull ℝ (Set.range X0.vertices) ⟨0, rfl⟩)
        (subset_convexHull ℝ (Set.range X0.vertices) ⟨1, rfl⟩)
        (by dsimp [a]; linarith) (by dsimp [b]; linarith) (by dsimp [a, b]; ring)
    · rw [X0.vertexHull_def]; refine convexHull_min ?_ X0.convex_halfspaceSet
      rintro _ ⟨j, rfl⟩; rw [X0.mem_halfspaceSet_iff]
      have h1 : (1 : Fin 2 → ℝ) = ![1, 1] := by ext r; fin_cases r <;> rfl
      rw [h1]; change H_ivl *ᵥ X0.vertices j ≤ ![1, 1]; rw [hmem_ivl]; fin_cases j <;> simp [X0]
  have hα_pos : ∀ l : Fin 3, 0 ≤ α l ∧ 0 ≤ α_hat l := by
    intro l; fin_cases l <;> simp [α, α_hat]; norm_num
  have hhom_ivl : ∀ (r_rad : ℝ), 0 ≤ r_rad →
      X0.homotheticSet 0 r_rad = {x : Fin 1 → ℝ | -r_rad ≤ x 0 ∧ x 0 ≤ r_rad} := by
    intro r_rad hr; ext x; rw [X0.mem_homotheticSet_iff_halfspace hX0 hr, sub_zero]
    have hr1 : r_rad • (1 : Fin 2 → ℝ) = ![r_rad, r_rad] := by ext i; fin_cases i <;> simp
    rw [hr1]; exact hmem_ivl r_rad x
  have hstep0 : ∀ θ x w, sys.step θ x (affineControlLaw 0 0 0 x) w = x + w := by
    intro θ x w; ext i; rw [Subsingleton.elim i 0]; simp [sys, Matrix.mulVec, dotProduct]
  have hcomp_w : IsCompact sys.disturbanceSet := hcomp_ivl (1 / 4) (by norm_num)
  refine ⟨sys, X0, 0, α, 0, α_hat, ⟨⟨0, hθ0⟩, hcomp_ivl 1 (by norm_num), hw0, hcomp_w, hcomp_Z⟩,
    hX0, ?_, hθ0, X0.center_mem_homotheticSet _ _, ?_, ?_, ?_⟩
  · intro l; refine ⟨(hα_pos l).1, (hα_pos l).2, ?_⟩
    exact X0.homotheticSet_mono 0 (hα_pos l).2 (by fin_cases l <;> simp [α, α_hat] <;> norm_num)
  · intro l x hx θ _ w hw
    have hwb := (hmem_ivl (1 / 4) w).mp hw
    have hxb : -α l.castSucc ≤ x 0 ∧ x 0 ≤ α l.castSucc := by
      change x ∈ X0.homotheticSet 0 (α l.castSucc) at hx
      rwa [hhom_ivl (α l.castSucc) (hα_pos l.castSucc).1] at hx
    have hα_le : α l.castSucc + 1 / 4 ≤ α l.succ ∧ α l.castSucc ≤ 1 := by
      fin_cases l <;> simp [α] <;> norm_num
    rw [hstep0]; refine ⟨?_, ?_⟩
    · change x + w ∈ X0.homotheticSet 0 (α l.succ)
      rw [hhom_ivl (α l.succ) (hα_pos l.succ).1]; simp only [Set.mem_ofPred_eq, Pi.add_apply]
      constructor <;> linarith
    · rw [sys.mem_constraintSet_iff]; intro c
      simp only [affineControlLaw_apply, Matrix.zero_mulVec, add_zero, Matrix.mulVec_zero,
        Pi.add_apply, Pi.one_apply]
      fin_cases c <;> simp [sys, F_box, Matrix.mulVec, dotProduct] <;> linarith
  · refine ⟨X0.center_mem_homotheticSet _ _, fun l x hx θ _ w hw ↦ ?_⟩
    have hwb := (hmem_ivl (1 / 4) w).mp hw
    have hxb : -α_hat l.castSucc ≤ x 0 ∧ x 0 ≤ α_hat l.castSucc := by
      change x ∈ X0.homotheticSet 0 (α_hat l.castSucc) at hx
      rwa [hhom_ivl (α_hat l.castSucc) (hα_pos l.castSucc).2] at hx
    have hα_eq : α_hat l.castSucc + 1 / 4 = α_hat l.succ := by
      fin_cases l <;> simp [α_hat]; norm_num
    change sys.step θ x (affineControlLaw 0 0 0 x) w ∈ X0.homotheticSet 0 (α_hat l.succ)
    rw [hstep0, hhom_ivl (α_hat l.succ) (hα_pos l.succ).2]
    simp only [Set.mem_ofPred_eq, Pi.add_apply]; constructor <;> linarith
  · rintro ⟨Λ_hat, hnn, _, hineq, _⟩
    have hrow := hineq 0 0 0
    have hsupp : (1 / 4 : ℝ) ≤ supportWBar sys X0 0 := by
      have hmem_q : (![1 / 4] : Fin 1 → ℝ) ∈ sys.disturbanceSet := by
        rw [sys.mem_disturbanceSet_iff]; change H_ivl *ᵥ ![1 / 4] ≤ ![1 / 4, 1 / 4]
        rw [hmem_ivl]; simp
      simpa [X0, H_ivl, Matrix.mulVec, dotProduct] using le_supportWBar hcomp_w X0 hmem_q 0
    have hΛ_nonneg : 0 ≤ (Λ_hat 0 0 *ᵥ
        predictedParamRhs (N := 2) sys sys.h_θ 0 0 0 0 0 (min (0 : Fin 2).val 2)) 0 := by
      simp only [Fin.val_zero, Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun c _ ↦ mul_nonneg (hnn 0 0 0 c) ?_
      rcases c with c₁ | ⟨t, _⟩
      · fin_cases c₁ <;> simp [sys]
      · exact Fin.elim0 t
    have hres : (X0.H_x *ᵥ
        literalPredTubeResidualVertex sys X0 0 0 0 0 (α (Fin.castSucc 0)) 0 0) 0 = 1 / 2 := by
      simp [predTubeVertex_def, X0, H_ivl, sys, α, Matrix.mulVec, dotProduct]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one,
      Pi.neg_apply, Pi.zero_apply] at hrow
    have hα1 : α_hat (Fin.succ (0 : Fin 2)) = 1 / 4 := by simp [α_hat]
    rw [hres, hα1] at hrow; linarith

end PredictedStateTube

/-! ### 3. Predicted stage, terminal, and total MPC cost functions (Section III.C) -/

section PredictedDiscountAndCompact

/-- Finite-horizon contractivity discount factor $\beta(s) = (1 - \lambda_c^{T - s}) /
(1 - \lambda_c)$. -/
noncomputable def horizonDiscountFactor (lam_c : ℝ) (T s : ℕ) : ℝ :=
  (1 - lam_c ^ (T - s)) / (1 - lam_c)
lemma horizonDiscountFactor_def (lam_c : ℝ) (T s : ℕ) :
    horizonDiscountFactor lam_c T s = (1 - lam_c ^ (T - s)) / (1 - lam_c) := rfl

/-- Geometric-series expansion $\beta(s) = \sum_{i=0}^{T - s - 1} \lambda_c^i$ for `lam_c ≠ 1`. -/
theorem horizonDiscountFactor_eq_geom_sum {lam_c : ℝ} (hlam : lam_c ≠ 1) (T s : ℕ) :
    horizonDiscountFactor lam_c T s = ∑ i ∈ Finset.range (T - s), lam_c ^ i := by
  rw [horizonDiscountFactor_def]; have hden : 1 - lam_c ≠ 0 := sub_ne_zero.mpr hlam.symm
  induction (T - s) with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ← ih]; field_simp [hden]; ring

/-- Nonnegativity of `horizonDiscountFactor lam_c T s` for `0 ≤ lam_c` and `lam_c < 1`. -/
theorem horizonDiscountFactor_nonneg {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1)
    (T s : ℕ) : 0 ≤ horizonDiscountFactor lam_c T s := by
  rw [horizonDiscountFactor_eq_geom_sum (ne_of_lt hlam1)]
  exact Finset.sum_nonneg fun i _ ↦ pow_nonneg hlam0 i

/-- Whenever `T ≤ s`, `horizonDiscountFactor lam_c T s = 0`. -/
theorem horizonDiscountFactor_eq_zero_of_le (lam_c : ℝ) {T s : ℕ} (hTs : T ≤ s) :
    horizonDiscountFactor lam_c T s = 0 := by
  rw [horizonDiscountFactor_def, Nat.sub_eq_zero_of_le hTs, pow_zero, sub_self, zero_div]

@[simp] theorem horizonDiscountFactor_self (lam_c : ℝ) (T : ℕ) :
    horizonDiscountFactor lam_c T T = 0 := horizonDiscountFactor_eq_zero_of_le lam_c le_rfl

/-- One-step Bellman recursion $\beta(s) = 1 + \lambda_c \beta(s + 1)$ for `s < T`, `lam_c ≠ 1`. -/
theorem horizonDiscountFactor_eq_one_add_mul_succ {lam_c : ℝ} (hlam : lam_c ≠ 1) {T s : ℕ}
    (hs : s < T) :
    horizonDiscountFactor lam_c T s = 1 + lam_c * horizonDiscountFactor lam_c T (s + 1) := by
  have hsub : T - s = (T - (s + 1)) + 1 := by omega
  rw [horizonDiscountFactor_eq_geom_sum hlam, horizonDiscountFactor_eq_geom_sum hlam, hsub,
    Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [pow_succ']

/-- Under `X0.IsValidPolytope`, every homothetic cross-section `X0.homotheticSet z α` is compact. -/
theorem isCompact_homotheticSet {n n_x q : ℕ} {X0 : TubePolytope n n_x q}
    (hX0 : X0.IsValidPolytope) (z : Fin n → ℝ) (α : ℝ) : IsCompact (X0.homotheticSet z α) := by
  rw [X0.homotheticSet_def]; have hcont : Continuous (fun x : Fin n → ℝ ↦ z + α • x) := by fun_prop
  exact (X0.isCompact_halfspaceSet hX0).image hcont

end PredictedDiscountAndCompact

section PredictedStageAndTerminalCost

variable {n m p n_y n_θ n_w n_c : ℕ} (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
  (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)

/-- Worst-case predicted stage cost over a state set `S`. -/
noncomputable def predictedStageCost (S : Set (Fin n → ℝ)) (r_step : Fin n_y → ℝ)
    (x_bar : Fin n → ℝ) (u_bar v : Fin m → ℝ) : ℝ := sSup ((fun x ↦
  fhocpStageCost Q R (sys.output x) r_step (affineControlLaw K x_bar v x) u_bar) '' S)
lemma predictedStageCost_def (S : Set (Fin n → ℝ)) (r_step : Fin n_y → ℝ)
    (x_bar : Fin n → ℝ) (u_bar v : Fin m → ℝ) :
    predictedStageCost sys Q R K S r_step x_bar u_bar v = sSup ((fun x ↦
      fhocpStageCost Q R (sys.output x) r_step (affineControlLaw K x_bar v x) u_bar) '' S) := rfl

/-- Contractivity-discounted worst-case terminal cost at step `k + N`. -/
noncomputable def predictedTerminalCost (lam_c : ℝ) (T k N : ℕ) (S_term : Set (Fin n → ℝ))
    (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ) : ℝ :=
  sSup ((fun x ↦ horizonDiscountFactor lam_c T (k + N) *
    fhocpStageCost Q R (sys.output x) r_term (affineControlLaw K x_bar_N u_tilde_N x) u_bar_N) ''
    S_term)
lemma predictedTerminalCost_def (lam_c : ℝ) (T k N : ℕ) (S_term : Set (Fin n → ℝ))
    (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ) :
    predictedTerminalCost sys Q R K lam_c T k N S_term r_term x_bar_N u_bar_N u_tilde_N =
      sSup ((fun x ↦ horizonDiscountFactor lam_c T (k + N) * fhocpStageCost Q R (sys.output x)
        r_term (affineControlLaw K x_bar_N u_tilde_N x) u_bar_N) '' S_term) := rfl

/-- Continuity of the state-dependent stage tracking cost under `affineControlLaw`. -/
theorem continuous_fhocpStageCost_affineControlLaw (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ)
    (u_bar v : Fin m → ℝ) : Continuous (fun x : Fin n → ℝ ↦
      fhocpStageCost Q R (sys.output x) r_step (affineControlLaw K x_bar v x) u_bar) := by
  have heq : (fun x : Fin n → ℝ ↦
        fhocpStageCost Q R (sys.output x) r_step (affineControlLaw K x_bar v x) u_bar) =
      fun x : Fin n → ℝ ↦
        ‖fun i : Fin n_y ↦ ∑ j : Fin n_y, Q i j * ((∑ d : Fin n, sys.C j d * x d) - r_step j)‖ +
          ‖fun i : Fin m ↦ ∑ j : Fin m,
            R i j * ((∑ d : Fin n, K j d * (x d - x_bar d)) + v j - u_bar j)‖ := by ext x; rfl
  rw [heq]; fun_prop

/-- Convexity of the state-dependent stage tracking cost under `affineControlLaw`. -/
theorem convexOn_fhocpStageCost_affineControlLaw (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ)
    (u_bar v : Fin m → ℝ) : ConvexOn ℝ Set.univ (fun x : Fin n → ℝ ↦
      fhocpStageCost Q R (sys.output x) r_step (affineControlLaw K x_bar v x) u_bar) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hout : Q *ᵥ (sys.output (a • x₁ + b • x₂) - r_step) =
      a • (Q *ᵥ (sys.output x₁ - r_step)) + b • (Q *ᵥ (sys.output x₂ - r_step)) := by
    have hC : sys.output (a • x₁ + b • x₂) - r_step =
        a • (sys.output x₁ - r_step) + b • (sys.output x₂ - r_step) := by
      rw [sys.output_def, sys.output_def, sys.output_def, Matrix.mulVec_add,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hb_eq]; ring
    rw [hC, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hinp : R *ᵥ (affineControlLaw K x_bar v (a • x₁ + b • x₂) - u_bar) =
      a • (R *ᵥ (affineControlLaw K x_bar v x₁ - u_bar)) +
        b • (R *ᵥ (affineControlLaw K x_bar v x₂ - u_bar)) := by
    have hK : affineControlLaw K x_bar v (a • x₁ + b • x₂) - u_bar =
        a • (affineControlLaw K x_bar v x₁ - u_bar) +
          b • (affineControlLaw K x_bar v x₂ - u_bar) := by
      have hsub : a • x₁ + b • x₂ - x_bar = a • (x₁ - x_bar) + b • (x₂ - x_bar) := by
        ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hb_eq]; ring
      simp only [affineControlLaw_apply, hsub, Matrix.mulVec_add, Matrix.mulVec_smul]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [hb_eq]; ring
    rw [hK, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [fhocpStageCost_apply, smul_eq_mul]
  have h1 : ‖Q *ᵥ (sys.output (a • x₁ + b • x₂) - r_step)‖ ≤
      a * ‖Q *ᵥ (sys.output x₁ - r_step)‖ + b * ‖Q *ᵥ (sys.output x₂ - r_step)‖ := by
    rw [hout]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 : ‖R *ᵥ (affineControlLaw K x_bar v (a • x₁ + b • x₂) - u_bar)‖ ≤
      a * ‖R *ᵥ (affineControlLaw K x_bar v x₁ - u_bar)‖ +
        b * ‖R *ᵥ (affineControlLaw K x_bar v x₂ - u_bar)‖ := by
    rw [hinp]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  linarith

private lemma bddAbove_predictedStageCost_image {S : Set (Fin n → ℝ)} (hcomp : IsCompact S)
    (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ) (u_bar v : Fin m → ℝ) : BddAbove ((fun x ↦
      fhocpStageCost Q R (sys.output x) r_step (affineControlLaw K x_bar v x) u_bar) '' S) :=
  (hcomp.image
    (continuous_fhocpStageCost_affineControlLaw sys Q R K r_step x_bar u_bar v)).bddAbove

/-- Factoring `predictedTerminalCost` via `horizonDiscountFactor` (`0 ≤ lam_c < 1`). -/
theorem predictedTerminalCost_eq_mul_predictedStageCost {lam_c : ℝ} (hlam0 : 0 ≤ lam_c)
    (hlam1 : lam_c < 1) (T k N : ℕ) (S_term : Set (Fin n → ℝ))
    (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ) :
    predictedTerminalCost sys Q R K lam_c T k N S_term r_term x_bar_N u_bar_N u_tilde_N =
      horizonDiscountFactor lam_c T (k + N) *
        predictedStageCost sys Q R K S_term r_term x_bar_N u_bar_N u_tilde_N := by
  let c := horizonDiscountFactor lam_c T (k + N)
  let g := fun x : Fin n → ℝ ↦
    fhocpStageCost Q R (sys.output x) r_term (affineControlLaw K x_bar_N u_tilde_N x) u_bar_N
  have himg : (fun x ↦ c * g x) '' S_term = c • (g '' S_term) := by
    ext y; simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨g x, ⟨x, hx, rfl⟩, hxy⟩, fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩
  rw [predictedTerminalCost_def, predictedStageCost_def]
  change sSup ((fun x ↦ c * g x) '' S_term) = c * sSup (g '' S_term)
  rw [himg, Real.sSup_smul_of_nonneg (horizonDiscountFactor_nonneg hlam0 hlam1 T (k + N)),
    smul_eq_mul]

/-- Pointwise upper bound by `predictedStageCost` on any compact set `S`. -/
theorem le_predictedStageCost {S : Set (Fin n → ℝ)} (hcomp : IsCompact S)
    (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ) (u_bar v : Fin m → ℝ) {x : Fin n → ℝ} (hx : x ∈ S) :
    fhocpStageCost Q R (sys.output x) r_step (affineControlLaw K x_bar v x) u_bar ≤
      predictedStageCost sys Q R K S r_step x_bar u_bar v :=
  le_csSup (bddAbove_predictedStageCost_image sys Q R K hcomp r_step x_bar u_bar v) ⟨x, hx, rfl⟩

/-- Pointwise upper bound by `predictedTerminalCost` on any compact `S_term` for `0 ≤ lam_c < 1`. -/
theorem le_predictedTerminalCost {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1)
    (T k N : ℕ) {S_term : Set (Fin n → ℝ)} (hcomp : IsCompact S_term)
    (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ)
    {x : Fin n → ℝ} (hx : x ∈ S_term) :
    horizonDiscountFactor lam_c T (k + N) *
      fhocpStageCost Q R (sys.output x) r_term (affineControlLaw K x_bar_N u_tilde_N x) u_bar_N ≤
      predictedTerminalCost sys Q R K lam_c T k N S_term r_term x_bar_N u_bar_N u_tilde_N := by
  rw [predictedTerminalCost_eq_mul_predictedStageCost sys Q R K hlam0 hlam1]
  exact mul_le_mul_of_nonneg_left
    (le_predictedStageCost sys Q R K hcomp r_term x_bar_N u_bar_N u_tilde_N hx)
    (horizonDiscountFactor_nonneg hlam0 hlam1 T (k + N))

/-- **Nonnegativity of `predictedStageCost`** on any nonempty compact set `S`. -/
theorem predictedStageCost_nonneg {S : Set (Fin n → ℝ)} (hne : S.Nonempty) (hcomp : IsCompact S)
    (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ) (u_bar v : Fin m → ℝ) :
    0 ≤ predictedStageCost sys Q R K S r_step x_bar u_bar v := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact (fhocpStageCost_nonneg Q R _ _ _ _).trans
    (le_predictedStageCost sys Q R K hcomp r_step x_bar u_bar v hx₀)

/-- **Nonnegativity of `predictedTerminalCost`** on nonempty compact `S_term` (`0 ≤ lam_c < 1`). -/
theorem predictedTerminalCost_nonneg {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1)
    (T k N : ℕ) {S_term : Set (Fin n → ℝ)} (hne : S_term.Nonempty) (hcomp : IsCompact S_term)
    (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ) :
    0 ≤ predictedTerminalCost sys Q R K lam_c T k N S_term r_term x_bar_N u_bar_N u_tilde_N := by
  rw [predictedTerminalCost_eq_mul_predictedStageCost sys Q R K hlam0 hlam1]
  exact mul_nonneg (horizonDiscountFactor_nonneg hlam0 hlam1 T (k + N))
    (predictedStageCost_nonneg sys Q R K hne hcomp r_term x_bar_N u_bar_N u_tilde_N)

/-- Attainment of `predictedStageCost` on any nonempty compact set `S`. -/
theorem exists_mem_achieving_predictedStageCost {S : Set (Fin n → ℝ)} (hne : S.Nonempty)
    (hcomp : IsCompact S) (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ) (u_bar v : Fin m → ℝ) :
    ∃ x_opt ∈ S, fhocpStageCost Q R (sys.output x_opt) r_step
        (affineControlLaw K x_bar v x_opt) u_bar =
      predictedStageCost sys Q R K S r_step x_bar u_bar v := by
  have hcont := continuous_fhocpStageCost_affineControlLaw sys Q R K r_step x_bar u_bar v
  obtain ⟨x_opt, hx_opt, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨x_opt, hx_opt,
    le_antisymm (le_predictedStageCost sys Q R K hcomp r_step x_bar u_bar v hx_opt) ?_⟩
  rw [predictedStageCost_def]; exact csSup_le (hne.image _) fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hmax hx

/-- **Tube-inclusion monotonicity of `predictedStageCost`** for nonempty `S₁ ⊆ S₂` compact. -/
theorem predictedStageCost_mono {S₁ S₂ : Set (Fin n → ℝ)} (hne₁ : S₁.Nonempty)
    (hcomp₂ : IsCompact S₂) (hsub : S₁ ⊆ S₂) (r_step : Fin n_y → ℝ)
    (x_bar : Fin n → ℝ) (u_bar v : Fin m → ℝ) :
    predictedStageCost sys Q R K S₁ r_step x_bar u_bar v ≤
      predictedStageCost sys Q R K S₂ r_step x_bar u_bar v :=
  csSup_le_csSup (bddAbove_predictedStageCost_image sys Q R K hcomp₂ r_step x_bar u_bar v)
    (hne₁.image _) (Set.image_mono hsub)

/-- **Tube-inclusion monotonicity of `predictedTerminalCost`** when `0 ≤ lam_c` and `lam_c < 1`. -/
theorem predictedTerminalCost_mono {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1) (T k N : ℕ)
    {S₁ S₂ : Set (Fin n → ℝ)} (hne₁ : S₁.Nonempty) (hcomp₂ : IsCompact S₂) (hsub : S₁ ⊆ S₂)
    (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ) :
    predictedTerminalCost sys Q R K lam_c T k N S₁ r_term x_bar_N u_bar_N u_tilde_N ≤
      predictedTerminalCost sys Q R K lam_c T k N S₂ r_term x_bar_N u_bar_N u_tilde_N := by
  rw [predictedTerminalCost_eq_mul_predictedStageCost sys Q R K hlam0 hlam1,
    predictedTerminalCost_eq_mul_predictedStageCost sys Q R K hlam0 hlam1]
  exact mul_le_mul_of_nonneg_left
    (predictedStageCost_mono sys Q R K hne₁ hcomp₂ hsub r_term x_bar_N u_bar_N u_tilde_N)
    (horizonDiscountFactor_nonneg hlam0 hlam1 T (k + N))

end PredictedStageAndTerminalCost

section PredictedTotalAndHomotheticCost

variable {n m p n_y n_θ n_w n_c n_x q : ℕ}

/-- Total dual-adaptive MPC predicted cost $\Omega$ over `(\hat{z}, \hat{\alpha})`. -/
noncomputable def predictedTotalCost (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (lam_c : ℝ) (T k N : ℕ)
    (r : ℕ → Fin n_y → ℝ) (z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (u_bar : Fin (N + 1) → Fin m → ℝ)
    (v : Fin N → Fin m → ℝ) (u_tilde_N : Fin m → ℝ) : ℝ :=
  (∑ l : Fin N, predictedStageCost sys Q R K
      (X0.homotheticSet (z_hat l.castSucc) (α_hat l.castSucc))
      (r (k + l.val)) (x_bar l.castSucc) (u_bar l.castSucc) (v l)) +
    predictedTerminalCost sys Q R K lam_c T k N
      (X0.homotheticSet (z_hat (Fin.last N)) (α_hat (Fin.last N)))
      (r (k + N)) (x_bar (Fin.last N)) (u_bar (Fin.last N)) u_tilde_N
lemma predictedTotalCost_def (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c)
    (X0 : TubePolytope n n_x q) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (lam_c : ℝ) (T k N : ℕ)
    (r : ℕ → Fin n_y → ℝ) (z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (u_bar : Fin (N + 1) → Fin m → ℝ)
    (v : Fin N → Fin m → ℝ) (u_tilde_N : Fin m → ℝ) :
    predictedTotalCost sys X0 Q R K lam_c T k N r z_hat α_hat x_bar u_bar v u_tilde_N =
      (∑ l : Fin N, predictedStageCost sys Q R K
          (X0.homotheticSet (z_hat l.castSucc) (α_hat l.castSucc))
          (r (k + l.val)) (x_bar l.castSucc) (u_bar l.castSucc) (v l)) +
        predictedTerminalCost sys Q R K lam_c T k N
          (X0.homotheticSet (z_hat (Fin.last N)) (α_hat (Fin.last N)))
          (r (k + N)) (x_bar (Fin.last N)) (u_bar (Fin.last N)) u_tilde_N := rfl

variable (sys : UncertainLinearSystem n m p n_y n_θ n_w n_c) {X0 : TubePolytope n n_x q}

/-- **Nonnegativity of `predictedStageCost` on `X0.homotheticSet z α`** (`X0.IsValidPolytope`). -/
theorem predictedStageCost_homotheticSet_nonneg (hX0 : X0.IsValidPolytope)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (α : ℝ) (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ) (u_bar v : Fin m → ℝ) :
    0 ≤ predictedStageCost sys Q R K (X0.homotheticSet z α) r_step x_bar u_bar v :=
  predictedStageCost_nonneg sys Q R K ⟨z, X0.center_mem_homotheticSet z α⟩
    (isCompact_homotheticSet hX0 z α) r_step x_bar u_bar v

/-- **Nonnegativity of `predictedTerminalCost` on `X0.homotheticSet z α`** (`0 ≤ lam_c < 1`). -/
theorem predictedTerminalCost_homotheticSet_nonneg (hX0 : X0.IsValidPolytope)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1) (T k N : ℕ) (z : Fin n → ℝ) (α : ℝ)
    (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ) :
    0 ≤ predictedTerminalCost sys Q R K lam_c T k N (X0.homotheticSet z α)
      r_term x_bar_N u_bar_N u_tilde_N :=
  predictedTerminalCost_nonneg sys Q R K hlam0 hlam1 T k N
    ⟨z, X0.center_mem_homotheticSet z α⟩ (isCompact_homotheticSet hX0 z α)
    r_term x_bar_N u_bar_N u_tilde_N

/-- **Nonnegativity of `predictedTotalCost`** under `X0.IsValidPolytope`, `0 ≤ lam_c < 1`. -/
theorem predictedTotalCost_nonneg (hX0 : X0.IsValidPolytope) (Q : Matrix (Fin n_y) (Fin n_y) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) {lam_c : ℝ}
    (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1) (T k N : ℕ) (r : ℕ → Fin n_y → ℝ)
    (z_hat : Fin (N + 1) → Fin n → ℝ) (α_hat : Fin (N + 1) → ℝ)
    (x_bar : Fin (N + 1) → Fin n → ℝ) (u_bar : Fin (N + 1) → Fin m → ℝ)
    (v : Fin N → Fin m → ℝ) (u_tilde_N : Fin m → ℝ) :
    0 ≤ predictedTotalCost sys X0 Q R K lam_c T k N r z_hat α_hat x_bar u_bar v u_tilde_N := by
  rw [predictedTotalCost_def]
  exact add_nonneg
    (Finset.sum_nonneg fun l _ ↦ predictedStageCost_homotheticSet_nonneg sys hX0 Q R K _ _ _ _ _ _)
    (predictedTerminalCost_homotheticSet_nonneg sys hX0 Q R K hlam0 hlam1 T k N _ _ _ _ _ _)

/-- **Exact vertex-maximization formula for `predictedStageCost`** on `X0.homotheticSet z_hat α_hat`
under `X0.IsValidPolytope`. -/
theorem predictedStageCost_homotheticSet_eq_sup' (hX0 : X0.IsValidPolytope)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_hat : Fin n → ℝ) (α_hat : ℝ) (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ)
    (u_bar v : Fin m → ℝ) :
    predictedStageCost sys Q R K (X0.homotheticSet z_hat α_hat) r_step x_bar u_bar v =
      Finset.univ.sup' ⟨⟨0, hX0.1⟩, Finset.mem_univ _⟩ fun j : Fin q ↦
        fhocpStageCost Q R (sys.output (predTubeVertex X0 z_hat α_hat j)) r_step
          (predTubeInputVertex X0 K z_hat x_bar α_hat v j) u_bar := by
  let g := fun x : Fin n → ℝ ↦
    fhocpStageCost Q R (sys.output x) r_step (affineControlLaw K x_bar v x) u_bar
  let hne_univ : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hX0.1⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne_univ fun j : Fin q ↦ g (predTubeVertex X0 z_hat α_hat j)
  have hconv := convexOn_fhocpStageCost_affineControlLaw sys Q R K r_step x_bar u_bar v
  have hsub_level : X0.homotheticSet z_hat α_hat ⊆ {x : Fin n → ℝ | g x ≤ M} := by
    rw [X0.homotheticSet_eq_convexHull_vertices hX0 z_hat α_hat]; refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact Finset.le_sup' (f := fun j : Fin q ↦ g (predTubeVertex X0 z_hat α_hat j))
        (Finset.mem_univ j)
    · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      have hc := hconv.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
      change g (a • x₁ + b • x₂) ≤ M
      have h1 := mul_le_mul_of_nonneg_left hx₁ ha; have h2 := mul_le_mul_of_nonneg_left hx₂ hb
      have hb_eq : b = 1 - a := by linarith
      calc g (a • x₁ + b • x₂) ≤ a * g x₁ + b * g x₂ := hc
        _ ≤ a * M + b * M := add_le_add h1 h2
        _ = M := by rw [hb_eq]; ring
  obtain ⟨j_max, _, hj_max⟩ :=
    Finset.exists_mem_eq_sup' hne_univ fun j : Fin q ↦ g (predTubeVertex X0 z_hat α_hat j)
  have hne_hom : (X0.homotheticSet z_hat α_hat).Nonempty :=
    ⟨z_hat, X0.center_mem_homotheticSet z_hat α_hat⟩
  change predictedStageCost sys Q R K (X0.homotheticSet z_hat α_hat) r_step x_bar u_bar v = M
  refine le_antisymm ?_ ?_
  · rw [predictedStageCost_def]
    exact csSup_le (hne_hom.image _) fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ hsub_level hx
  · dsimp only [M]; rw [hj_max]
    exact le_predictedStageCost sys Q R K (isCompact_homotheticSet hX0 z_hat α_hat)
      r_step x_bar u_bar v (X0.translated_vertex_mem_homotheticSet hX0 z_hat α_hat j_max)

/-- **Vertex attainment of `predictedStageCost`** on `X0.homotheticSet z_hat α_hat`
(`X0.IsValidPolytope`). -/
theorem exists_vertex_achieving_predictedStageCost (hX0 : X0.IsValidPolytope)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_hat : Fin n → ℝ) (α_hat : ℝ) (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ)
    (u_bar v : Fin m → ℝ) :
    ∃ j : Fin q, predTubeVertex X0 z_hat α_hat j ∈ X0.homotheticSet z_hat α_hat ∧
      fhocpStageCost Q R (sys.output (predTubeVertex X0 z_hat α_hat j)) r_step
        (predTubeInputVertex X0 K z_hat x_bar α_hat v j) u_bar =
        predictedStageCost sys Q R K (X0.homotheticSet z_hat α_hat) r_step x_bar u_bar v := by
  let hne_univ : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hX0.1⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne_univ fun j : Fin q ↦
    fhocpStageCost Q R (sys.output (predTubeVertex X0 z_hat α_hat j)) r_step
      (predTubeInputVertex X0 K z_hat x_bar α_hat v j) u_bar
  refine ⟨j, X0.translated_vertex_mem_homotheticSet hX0 z_hat α_hat j, ?_⟩
  rw [predictedStageCost_homotheticSet_eq_sup' sys hX0 Q R K z_hat α_hat r_step x_bar u_bar v]
  exact hj.symm

/-- **Epigraph LP characterization of `predictedStageCost`** via vertex inequalities. -/
theorem predictedStageCost_homotheticSet_le_iff_forall_vertex (hX0 : X0.IsValidPolytope)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (z_hat : Fin n → ℝ) (α_hat : ℝ) (r_step : Fin n_y → ℝ) (x_bar : Fin n → ℝ)
    (u_bar v : Fin m → ℝ) (γ : ℝ) :
    predictedStageCost sys Q R K (X0.homotheticSet z_hat α_hat) r_step x_bar u_bar v ≤ γ ↔
      ∀ j : Fin q, fhocpStageCost Q R (sys.output (predTubeVertex X0 z_hat α_hat j)) r_step
        (predTubeInputVertex X0 K z_hat x_bar α_hat v j) u_bar ≤ γ := by
  rw [predictedStageCost_homotheticSet_eq_sup' sys hX0 Q R K z_hat α_hat r_step x_bar u_bar v]
  exact (Finset.sup'_le_iff _ _).trans ⟨fun h j ↦ h j (Finset.mem_univ j), fun h j _ ↦ h j⟩

/-- **Exact vertex-maximization formula for `predictedTerminalCost`** (`0 ≤ lam_c < 1`). -/
theorem predictedTerminalCost_homotheticSet_eq_sup' (hX0 : X0.IsValidPolytope)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1) (T k N : ℕ) (z_hat_N : Fin n → ℝ)
    (α_hat_N : ℝ) (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ) :
    predictedTerminalCost sys Q R K lam_c T k N (X0.homotheticSet z_hat_N α_hat_N)
        r_term x_bar_N u_bar_N u_tilde_N =
      Finset.univ.sup' ⟨⟨0, hX0.1⟩, Finset.mem_univ _⟩ fun j : Fin q ↦
        horizonDiscountFactor lam_c T (k + N) *
          fhocpStageCost Q R (sys.output (predTubeVertex X0 z_hat_N α_hat_N j)) r_term
            (predTubeInputVertex X0 K z_hat_N x_bar_N α_hat_N u_tilde_N j) u_bar_N := by
  let hne_univ : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hX0.1⟩, Finset.mem_univ _⟩
  let c := horizonDiscountFactor lam_c T (k + N)
  have hc : 0 ≤ c := horizonDiscountFactor_nonneg hlam0 hlam1 T (k + N)
  let f := fun j : Fin q ↦ fhocpStageCost Q R (sys.output (predTubeVertex X0 z_hat_N α_hat_N j))
    r_term (predTubeInputVertex X0 K z_hat_N x_bar_N α_hat_N u_tilde_N j) u_bar_N
  rw [predictedTerminalCost_eq_mul_predictedStageCost sys Q R K hlam0 hlam1,
    predictedStageCost_homotheticSet_eq_sup' sys hX0 Q R K]
  change c * Finset.univ.sup' hne_univ f = Finset.univ.sup' hne_univ fun j ↦ c * f j
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' hne_univ f
  refine le_antisymm ?_ ?_
  · rw [hj_max]; exact Finset.le_sup' (f := fun j : Fin q ↦ c * f j) (Finset.mem_univ j_max)
  · exact (Finset.sup'_le_iff _ _).mpr fun j _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ j)) hc

/-- **Vertex attainment of `predictedTerminalCost`** (`X0.IsValidPolytope`, `0 ≤ lam_c < 1`). -/
theorem exists_vertex_achieving_predictedTerminalCost (hX0 : X0.IsValidPolytope)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1) (T k N : ℕ) (z_hat_N : Fin n → ℝ)
    (α_hat_N : ℝ) (r_term : Fin n_y → ℝ) (x_bar_N : Fin n → ℝ) (u_bar_N u_tilde_N : Fin m → ℝ) :
    ∃ j : Fin q, predTubeVertex X0 z_hat_N α_hat_N j ∈ X0.homotheticSet z_hat_N α_hat_N ∧
      horizonDiscountFactor lam_c T (k + N) *
        fhocpStageCost Q R (sys.output (predTubeVertex X0 z_hat_N α_hat_N j)) r_term
          (predTubeInputVertex X0 K z_hat_N x_bar_N α_hat_N u_tilde_N j) u_bar_N =
        predictedTerminalCost sys Q R K lam_c T k N (X0.homotheticSet z_hat_N α_hat_N)
          r_term x_bar_N u_bar_N u_tilde_N := by
  let hne_univ : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hX0.1⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne_univ fun j : Fin q ↦
    horizonDiscountFactor lam_c T (k + N) *
      fhocpStageCost Q R (sys.output (predTubeVertex X0 z_hat_N α_hat_N j)) r_term
        (predTubeInputVertex X0 K z_hat_N x_bar_N α_hat_N u_tilde_N j) u_bar_N
  refine ⟨j, X0.translated_vertex_mem_homotheticSet hX0 z_hat_N α_hat_N j, ?_⟩
  rw [predictedTerminalCost_homotheticSet_eq_sup' sys hX0 Q R K hlam0 hlam1 T k N]; exact hj.symm

/-- **Dual-control exploration incentive (`predictedTotalCost` monotonicity)**: under
`X0.IsValidPolytope` and `0 ≤ lam_c < 1`, stagewise shrinking of the predicted homothetic state
tube monotonically reduces `predictedTotalCost`. -/
theorem predictedTotalCost_mono_of_homotheticSet_subset (hX0 : X0.IsValidPolytope)
    (Q : Matrix (Fin n_y) (Fin n_y) ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {lam_c : ℝ} (hlam0 : 0 ≤ lam_c) (hlam1 : lam_c < 1) (T k N : ℕ) (r : ℕ → Fin n_y → ℝ)
    {z_hat₁ z_hat₂ : Fin (N + 1) → Fin n → ℝ} {α_hat₁ α_hat₂ : Fin (N + 1) → ℝ}
    (hsub : ∀ l : Fin (N + 1),
      X0.homotheticSet (z_hat₁ l) (α_hat₁ l) ⊆ X0.homotheticSet (z_hat₂ l) (α_hat₂ l))
    (x_bar : Fin (N + 1) → Fin n → ℝ) (u_bar : Fin (N + 1) → Fin m → ℝ)
    (v : Fin N → Fin m → ℝ) (u_tilde_N : Fin m → ℝ) :
    predictedTotalCost sys X0 Q R K lam_c T k N r z_hat₁ α_hat₁ x_bar u_bar v u_tilde_N ≤
      predictedTotalCost sys X0 Q R K lam_c T k N r z_hat₂ α_hat₂ x_bar u_bar v u_tilde_N := by
  rw [predictedTotalCost_def, predictedTotalCost_def]
  refine add_le_add (Finset.sum_le_sum fun l _ ↦ ?_) ?_
  · exact predictedStageCost_mono sys Q R K ⟨z_hat₁ l.castSucc, X0.center_mem_homotheticSet _ _⟩
      (isCompact_homotheticSet hX0 (z_hat₂ l.castSucc) (α_hat₂ l.castSucc))
      (hsub l.castSucc) _ _ _ _
  · exact predictedTerminalCost_mono sys Q R K hlam0 hlam1 T k N
      ⟨z_hat₁ (Fin.last N), X0.center_mem_homotheticSet _ _⟩
      (isCompact_homotheticSet hX0 (z_hat₂ (Fin.last N)) (α_hat₂ (Fin.last N)))
      (hsub (Fin.last N)) _ _ _ _

end PredictedTotalAndHomotheticCost

end Papers.arxiv_2202_02351
