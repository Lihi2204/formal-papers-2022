/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v1), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03614.RowSumLumping

import PaperLib.LinearAlgebra.Matrix.DiagDominant

/-!
# Newmark Time Integration, Central Difference Decoupling, and Critical Time Step Enlargement

Formalization of the Newmark time integration method (Algorithm 1) for semi-discrete wave
equations `M \ddot{u} + K u = f`, dynamic equilibrium across trajectories, explicit decoupling
at `\beta = 0` (`centralDiffStep` at `\beta = 0, \gamma = 1/2`), the central-difference critical
time step `\Delta t_c = 2 / \sqrt{\lambda_n(K, M)}`, monotonic enlargement under Loewner ordering
and banded lumped mass preconditioners `P_i`, and a non-vacuity `3 \times 3` witness.

## Main declarations

- **Newmark method and equilibrium**:
  `Papers.arxiv_2212_03614.NewmarkState`,
  `Papers.arxiv_2212_03614.newmarkInitAccel`,
  `Papers.arxiv_2212_03614.newmarkPredictDisp`,
  `Papers.arxiv_2212_03614.newmarkPredictVel`,
  `Papers.arxiv_2212_03614.newmarkStep`,
  `Papers.arxiv_2212_03614.newmarkRun`,
  `Papers.arxiv_2212_03614.centralDiffStep`,
  `Papers.arxiv_2212_03614.newmarkStep_explicit`,
  `Papers.arxiv_2212_03614.isUnit_newmarkSystemMatrix`,
  `Papers.arxiv_2212_03614.newmarkStep_equilibrium`,
  `Papers.arxiv_2212_03614.newmarkRun_equilibrium`.
- **Critical time step enlargement and witness**:
  `Papers.arxiv_2212_03614.criticalTimeStep`,
  `Papers.arxiv_2212_03614.criticalTimeStep_pos`,
  `Papers.arxiv_2212_03614.criticalTimeStep_le_of_loewner`,
  `Papers.arxiv_2212_03614.criticalTimeStep_lumpingOperator_ge`,
  `Papers.arxiv_2212_03614.criticalTimeStep_lumpedPrecond_antitone`,
  `Papers.arxiv_2212_03614.lumping_precond_fin_three_witness`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v1`), Section 2
(`\label{eq: semi_discrete_pb}`, `\label{algo: Newmark}`, `\label{eq: delta_t_crit_central_diff}`)
and Section 3.3 critical time step monotonicity under `P_i`.
-/

public section

noncomputable section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2212_03614

/-! ### 1. Newmark Time Integration and Dynamic Equilibrium -/

section NewmarkMethod

/-- Discrete state `(u_s, v_s, a_s)` of the Newmark method for `M \ddot{u} + K u = f`. -/
@[ext]
structure NewmarkState (n : ℕ) where
  /-- Approximate nodal displacement vector `u_s`. -/
  disp : Fin n → ℝ
  /-- Approximate nodal velocity vector `v_s`. -/
  vel : Fin n → ℝ
  /-- Approximate nodal acceleration vector `a_s`. -/
  accel : Fin n → ℝ

/-- Initial acceleration `a_0 = M^{-1} (f_0 - K u_0)` in the Newmark method. -/
def newmarkInitAccel {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (u₀ f₀ : Fin n → ℝ) :
    Fin n → ℝ := M⁻¹ *ᵥ (f₀ - K *ᵥ u₀)

/-- Definitional unfolding of `newmarkInitAccel`. -/
theorem newmarkInitAccel_def {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (u₀ f₀ : Fin n → ℝ) :
    newmarkInitAccel M K u₀ f₀ = M⁻¹ *ᵥ (f₀ - K *ᵥ u₀) := by rfl

/-- Newmark predicted displacement
`\tilde{u}_{s+1} = u_s + \Delta t v_s + (1/2 - \beta)\Delta t^2 a_s`. -/
def newmarkPredictDisp {n : ℕ} (beta dt : ℝ) (st : NewmarkState n) : Fin n → ℝ :=
  st.disp + dt • st.vel + ((1 / 2 - beta) * dt ^ 2) • st.accel

/-- Definitional unfolding of `newmarkPredictDisp`. -/
theorem newmarkPredictDisp_def {n : ℕ} (beta dt : ℝ) (st : NewmarkState n) :
    newmarkPredictDisp beta dt st =
      st.disp + dt • st.vel + ((1 / 2 - beta) * dt ^ 2) • st.accel := by rfl

/-- Newmark predicted velocity `\tilde{v}_{s+1} = v_s + (1 - \gamma)\Delta t a_s`. -/
def newmarkPredictVel {n : ℕ} (gamma dt : ℝ) (st : NewmarkState n) : Fin n → ℝ :=
  st.vel + ((1 - gamma) * dt) • st.accel

/-- Definitional unfolding of `newmarkPredictVel`. -/
theorem newmarkPredictVel_def {n : ℕ} (gamma dt : ℝ) (st : NewmarkState n) :
    newmarkPredictVel gamma dt st = st.vel + ((1 - gamma) * dt) • st.accel := by rfl

/-- One step `(u_s, v_s, a_s) \mapsto (u_{s+1}, v_{s+1}, a_{s+1})` of the Newmark method. -/
def newmarkStep {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (beta gamma dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) : NewmarkState n :=
  let uPred := newmarkPredictDisp beta dt st
  let vPred := newmarkPredictVel gamma dt st
  let aNext := (M + (beta * dt ^ 2) • K)⁻¹ *ᵥ (fNext - K *ᵥ uPred)
  { disp := uPred + (beta * dt ^ 2) • aNext, vel := vPred + (gamma * dt) • aNext, accel := aNext }

/-- Definitional unfolding of `newmarkStep`. -/
theorem newmarkStep_def {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (beta gamma dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) :
    newmarkStep M K beta gamma dt fNext st =
      let uPred := newmarkPredictDisp beta dt st
      let vPred := newmarkPredictVel gamma dt st
      let aNext := (M + (beta * dt ^ 2) • K)⁻¹ *ᵥ (fNext - K *ᵥ uPred)
      { disp := uPred + (beta * dt ^ 2) • aNext
        vel := vPred + (gamma * dt) • aNext, accel := aNext } := by rfl

/-- Full Newmark trajectory `{ (u_s, v_s, a_s) }_{s \in \mathbb{N}}`. -/
def newmarkRun {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (beta gamma dt : ℝ)
    (f : ℕ → Fin n → ℝ) (u₀ v₀ : Fin n → ℝ) : ℕ → NewmarkState n
  | 0 => { disp := u₀, vel := v₀, accel := newmarkInitAccel M K u₀ (f 0) }
  | s + 1 => newmarkStep M K beta gamma dt (f (s + 1)) (newmarkRun M K beta gamma dt f u₀ v₀ s)

@[simp, grind =]
theorem newmarkRun_zero {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (beta gamma dt : ℝ)
    (f : ℕ → Fin n → ℝ) (u₀ v₀ : Fin n → ℝ) :
    newmarkRun M K beta gamma dt f u₀ v₀ 0 =
      { disp := u₀, vel := v₀, accel := newmarkInitAccel M K u₀ (f 0) } := by rfl

@[simp, grind =]
theorem newmarkRun_succ {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (beta gamma dt : ℝ)
    (f : ℕ → Fin n → ℝ) (u₀ v₀ : Fin n → ℝ) (s : ℕ) :
    newmarkRun M K beta gamma dt f u₀ v₀ (s + 1) =
      newmarkStep M K beta gamma dt (f (s + 1)) (newmarkRun M K beta gamma dt f u₀ v₀ s) := by rfl

/-- Explicit Newmark decoupling at `\beta = 0`: the linear system matrix reduces solely to `M`
and the updated displacement equals `newmarkPredictDisp 0 dt st`. -/
theorem newmarkStep_explicit {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (gamma dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) :
    newmarkStep M K 0 gamma dt fNext st =
      { disp := newmarkPredictDisp 0 dt st
        vel := newmarkPredictVel gamma dt st +
          (gamma * dt) • (M⁻¹ *ᵥ (fNext - K *ᵥ newmarkPredictDisp 0 dt st))
        accel := M⁻¹ *ᵥ (fNext - K *ᵥ newmarkPredictDisp 0 dt st) } := by
  rw [newmarkStep_def]
  simp only [zero_mul, zero_smul, add_zero]

/-- The central difference step (`\beta = 0, \gamma = 1/2`). -/
def centralDiffStep {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) : NewmarkState n :=
  newmarkStep M K 0 (1 / 2) dt fNext st

/-- Definitional unfolding of `centralDiffStep`. -/
theorem centralDiffStep_def {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) :
    centralDiffStep M K dt fNext st = newmarkStep M K 0 (1 / 2) dt fNext st := by rfl

@[simp, grind =]
theorem centralDiffStep_disp {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) :
    (centralDiffStep M K dt fNext st).disp =
      st.disp + dt • st.vel + (1 / 2 * dt ^ 2) • st.accel := by
  rw [centralDiffStep_def, newmarkStep_explicit, newmarkPredictDisp_def, sub_zero]

@[simp, grind =]
theorem centralDiffStep_accel {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) :
    (centralDiffStep M K dt fNext st).accel =
      M⁻¹ *ᵥ (fNext - K *ᵥ (centralDiffStep M K dt fNext st).disp) := by
  rw [centralDiffStep_disp, centralDiffStep_def, newmarkStep_explicit, newmarkPredictDisp_def,
    sub_zero]

/-- Velocity update identity for `centralDiffStep`. -/
theorem centralDiffStep_vel {n : ℕ} (M K : Matrix (Fin n) (Fin n) ℝ) (dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) :
    (centralDiffStep M K dt fNext st).vel =
      st.vel + (1 / 2 * dt) • (st.accel + (centralDiffStep M K dt fNext st).accel) := by
  rw [centralDiffStep_accel, centralDiffStep_disp, centralDiffStep_def, newmarkStep_explicit,
    newmarkPredictVel_def, newmarkPredictDisp_def, sub_zero]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- For `M.PosDef`, `K.PosSemidef`, and `0 ≤ \beta`, the Newmark system matrix is positive
definite. -/
theorem posDef_newmarkSystemMatrix {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {beta : ℝ} (hbeta : 0 ≤ beta) (dt : ℝ) :
    (M + (beta * dt ^ 2) • K).PosDef :=
  hM.add_posSemidef (hK.smul (mul_nonneg hbeta (sq_nonneg dt)))

/-- Unconditional invertibility of the Newmark system matrix for `M.PosDef`, `K.PosSemidef`, and
`0 ≤ \beta`. -/
theorem isUnit_newmarkSystemMatrix {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {beta : ℝ} (hbeta : 0 ≤ beta) (dt : ℝ) :
    IsUnit (M + (beta * dt ^ 2) • K) := (posDef_newmarkSystemMatrix hM hK hbeta dt).isUnit

/-- Initial acceleration satisfies `M a_0 + K u_0 = f_0` when `M.PosDef`. -/
theorem newmarkInitAccel_spec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (K : Matrix (Fin n) (Fin n) ℝ) (u₀ f₀ : Fin n → ℝ) :
    M *ᵥ newmarkInitAccel M K u₀ f₀ + K *ᵥ u₀ = f₀ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [newmarkInitAccel_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet,
    Matrix.one_mulVec, sub_add_cancel]

/-- Each Newmark step satisfies `M a_{s+1} + K u_{s+1} = f_{s+1}` whenever `M.PosDef`,
`K.PosSemidef`, and `0 ≤ \beta`. -/
theorem newmarkStep_equilibrium {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {beta : ℝ} (hbeta : 0 ≤ beta) (gamma dt : ℝ)
    (fNext : Fin n → ℝ) (st : NewmarkState n) :
    let st' := newmarkStep M K beta gamma dt fNext st
    M *ᵥ st'.accel + K *ᵥ st'.disp = fNext := by
  intro st'
  have hsys : IsUnit (M + (beta * dt ^ 2) • K).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_newmarkSystemMatrix hM hK hbeta dt)
  have h1 : (M + (beta * dt ^ 2) • K) *ᵥ st'.accel =
      fNext - K *ᵥ newmarkPredictDisp beta dt st := by
    simp only [st', newmarkStep_def, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hsys, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, Matrix.smul_mulVec] at h1
  rw [show K *ᵥ st'.disp = K *ᵥ newmarkPredictDisp beta dt st +
      (beta * dt ^ 2) • (K *ᵥ st'.accel) by
    simp only [st', newmarkStep_def, Matrix.mulVec_add, Matrix.mulVec_smul]]
  ext i
  have hi := congrFun h1 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linarith

/-- Every state along a Newmark trajectory satisfies `M a_s + K u_s = f(s)` whenever `M.PosDef`,
`K.PosSemidef`, and `0 ≤ \beta`. -/
theorem newmarkRun_equilibrium {n : ℕ} {M K : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {beta : ℝ} (hbeta : 0 ≤ beta) (gamma dt : ℝ)
    (f : ℕ → Fin n → ℝ) (u₀ v₀ : Fin n → ℝ) (s : ℕ) :
    let st := newmarkRun M K beta gamma dt f u₀ v₀ s
    M *ᵥ st.accel + K *ᵥ st.disp = f s := by
  induction s with
  | zero => exact newmarkInitAccel_spec hM K u₀ (f 0)
  | succ s _ =>
      rw [newmarkRun_succ]
      exact newmarkStep_equilibrium hM hK hbeta gamma dt (f (s + 1)) _

end NewmarkMethod

/-! ### 2. Critical Time Step and Enlargement Under Mass Lumping -/

section CriticalTimeStep

/-- Critical time step `\Delta t_c = 2 / \sqrt{\lambda_n(K, M)}` for central difference. -/
def criticalTimeStep {n : ℕ} (hn : 0 < n) (K M : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.IsSymm) (hM : M.PosDef) : ℝ :=
  2 / Real.sqrt (pencilEigenvalues K M hK hM
    ⟨n - 1, (Fintype.card_fin n).symm ▸ Nat.sub_lt hn Nat.one_pos⟩)

/-- Definitional unfolding of `criticalTimeStep`. -/
theorem criticalTimeStep_def {n : ℕ} (hn : 0 < n) (K M : Matrix (Fin n) (Fin n) ℝ)
    (hK : K.IsSymm) (hM : M.PosDef) :
    criticalTimeStep hn K M hK hM = 2 / Real.sqrt (pencilEigenvalues K M hK hM
      ⟨n - 1, (Fintype.card_fin n).symm ▸ Nat.sub_lt hn Nat.one_pos⟩) := by rfl

/-- When both `K` and `M` are symmetric positive definite, `criticalTimeStep` is positive. -/
theorem criticalTimeStep_pos {n : ℕ} (hn : 0 < n) {K M : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (hM : M.PosDef) :
    0 < criticalTimeStep hn K M hK.isHermitian.isSymm hM := by
  rw [criticalTimeStep_def]
  exact div_pos (by norm_num) (Real.sqrt_pos.mpr (posDef_pencilEigenvalues_pos hK hM _))

/-- Loewner monotonicity of the critical time step: `M \preceq \tilde{M}` implies
`\Delta t_c(K, M) \leq \Delta t_c(K, \tilde{M})`. -/
theorem criticalTimeStep_le_of_loewner {n : ℕ} (hn : 0 < n) {K M Mt : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosDef) (hM : M.PosDef) (hMt : Mt.PosDef) (hMMt : M ≤ Mt) :
    criticalTimeStep hn K M hK.isHermitian.isSymm hM ≤
      criticalTimeStep hn K Mt hK.isHermitian.isSymm hMt := by
  rw [criticalTimeStep_def, criticalTimeStep_def]
  exact div_le_div_of_nonneg_left (by norm_num)
    (Real.sqrt_pos.mpr (posDef_pencilEigenvalues_pos hK hMt _))
    (Real.sqrt_le_sqrt (loewner_imp_pencilEigenvalues_le hK hM hMt hMMt _))

/-- Row-sum mass lumping does not decrease the critical time step. -/
theorem criticalTimeStep_lumpingOperator_ge {n : ℕ} (hn : 0 < n)
    {K M : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (hM : M.PosDef) :
    criticalTimeStep hn K M hK.isHermitian.isSymm hM ≤ criticalTimeStep hn K (lumpingOperator M)
      hK.isHermitian.isSymm (PosDef.lumpingOperator hM) :=
  criticalTimeStep_le_of_loewner hn hK hM (PosDef.lumpingOperator hM)
    (lumpingOperator_loewner_bounds hM.isHermitian.isSymm).2

/-- Monotonicity of the critical time step across the banded lumped preconditioner family for
`1 ≤ i ≤ j`:
`\Delta t_c(K, B) \leq \Delta t_c(K, P_j) \leq \Delta t_c(K, P_i)
  \leq \Delta t_c(K, \mathcal{L}(B))`. -/
theorem criticalTimeStep_lumpedPrecond_antitone {n : ℕ} (hn : 0 < n)
    {K B : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosDef) (hB : B.PosDef)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) :
    criticalTimeStep hn K B hK.isHermitian.isSymm hB ≤ criticalTimeStep hn K (lumpedPrecond j B)
        hK.isHermitian.isSymm (PosDef.lumpedPrecond j hB) ∧
    criticalTimeStep hn K (lumpedPrecond j B) hK.isHermitian.isSymm (PosDef.lumpedPrecond j hB) ≤
      criticalTimeStep hn K (lumpedPrecond i B)
        hK.isHermitian.isSymm (PosDef.lumpedPrecond i hB) ∧
    criticalTimeStep hn K (lumpedPrecond i B) hK.isHermitian.isSymm (PosDef.lumpedPrecond i hB) ≤
      criticalTimeStep hn K (lumpingOperator B)
        hK.isHermitian.isSymm (PosDef.lumpingOperator hB) :=
  ⟨criticalTimeStep_le_of_loewner hn hK hB (PosDef.lumpedPrecond j hB)
      (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm (le_refl j)).2,
    criticalTimeStep_le_of_loewner hn hK (PosDef.lumpedPrecond j hB) (PosDef.lumpedPrecond i hB)
      (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm hij).1,
    criticalTimeStep_le_of_loewner hn hK (PosDef.lumpedPrecond i hB) (PosDef.lumpingOperator hB)
      (by rw [← lumpedPrecond_one_of_posDef hB]
          exact (loewner_lumpedPrecond_antitone hB.isHermitian.isSymm hi1).1)⟩

end CriticalTimeStep

/-! ### 3. Non-Vacuity Concrete `Fin 3` Witness -/

section Witness

private lemma finThree_stiffness_posDef :
    (Matrix.of fun i j : Fin 3 ↦
      if i = j then (2 : ℝ) else if Nat.dist i.val j.val = 1 then -1 else 0).PosDef := by
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = j then (2 : ℝ) else if Nat.dist i.val j.val = 1 then -1 else 0
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Nat.dist_eq_max_sub_min]
  · have hsum : star x ⬝ᵥ K *ᵥ x =
        (x 0) ^ 2 + (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + (x 2) ^ 2 := by
      simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Nat.dist_eq_max_sub_min]; ring
    rw [hsum]
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    have h01 : x 0 - x 1 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1 - x 2), sq_nonneg (x 2)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2)]
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h0; (change x 1 = 0; linarith); exact h2])

/-- Concrete `3 \times 3` non-vacuity witness with a non-diagonal pentadiagonal nonnegative SPD
mass matrix `B`, tridiagonal 1D-Laplace stiffness matrix `K`, strict preconditioner separation
`P_1 ≠ P_2`, `P_2 ≠ P_3`, tridiagonal `P_2.IsBanded 1 1`, exact recovery `P_3 = B`, strict
critical time step enlargement, and an explicit `centralDiffStep` evaluation. -/
theorem lumping_precond_fin_three_witness :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if i = j then 4 else 1
    let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = j then (2 : ℝ) else if Nat.dist i.val j.val = 1 then -1 else 0
    let st0 : NewmarkState 3 := { disp := ![1, 0, 0], vel := ![0, 1, 0], accel := ![0, 0, 0] }
    ∃ (hB : B.PosDef) (hK : K.PosDef),
      (∀ p q, 0 ≤ B p q) ∧ B.IsBanded 2 2 ∧ ¬ B.IsBanded 1 1 ∧ K.IsBanded 1 1 ∧
      lumpedPrecond 1 B ≠ lumpedPrecond 2 B ∧ lumpedPrecond 2 B ≠ lumpedPrecond 3 B ∧
      (lumpedPrecond 2 B).IsBanded 1 1 ∧ lumpedPrecond 3 B = B ∧
      criticalTimeStep (by decide) K B hK.isHermitian.isSymm hB ≤
        criticalTimeStep (by decide) K (lumpedPrecond 2 B)
          hK.isHermitian.isSymm (PosDef.lumpedPrecond 2 hB) ∧
      criticalTimeStep (by decide) K (lumpedPrecond 2 B)
          hK.isHermitian.isSymm (PosDef.lumpedPrecond 2 hB) ≤
        criticalTimeStep (by decide) K (lumpingOperator B)
          hK.isHermitian.isSymm (PosDef.lumpingOperator hB) ∧
      criticalTimeStep (by decide) K B hK.isHermitian.isSymm hB <
        criticalTimeStep (by decide) K (lumpingOperator B)
          hK.isHermitian.isSymm (PosDef.lumpingOperator hB) ∧
      centralDiffStep (lumpingOperator B) K 1 0 st0 =
        { disp := ![1, 1, 0], vel := ![(-1 / 12 : ℝ), 11 / 12, 1 / 12],
          accel := ![(-1 / 6 : ℝ), -1 / 6, 1 / 6] } := by
  intro B K st0
  have hB_symm : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB : B.PosDef := by
    refine (Matrix.isHermitian_iff_isSymm.mpr hB_symm).posDef_of_isStrictlyRowDiagDominant
      (fun i ↦ by simp [B]) ?_
    rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro i; fin_cases i <;> simp [B, Matrix.offDiagRowSum_def, Fin.sum_univ_three] <;> norm_num
  have hK : K.PosDef := finThree_stiffness_posDef
  have hB_nonneg : ∀ p q, 0 ≤ B p q := fun p q ↦ by by_cases h : p = q <;> simp [B, h]
  have hB_band2 : B.IsBanded 2 2 := (Matrix.isBanded_self_iff_natDist B 2).mpr fun p q hdist ↦ by
    have hp := p.isLt; have hq := q.isLt; rw [Nat.dist_eq_max_sub_min] at hdist; omega
  have hB_nband1 : ¬ B.IsBanded 1 1 := fun hb ↦ by
    have h02 := (Matrix.isBanded_self_iff_natDist B 1).mp hb 0 2 (by decide); simp [B] at h02
  have hK_band1 : K.IsBanded 1 1 := (Matrix.isBanded_self_iff_natDist K 1).mpr fun p q hdist ↦ by
    have hne : p ≠ q := fun h ↦ by subst h; simp at hdist
    simp [K, hne, show Nat.dist p.val q.val ≠ 1 by omega]
  have hP12 : lumpedPrecond 1 B ≠ lumpedPrecond 2 B := fun heq ↦ by
    have h01 := congr_fun₂ heq 0 1
    simp [lumpedPrecond_apply, bandedDiagPart_apply, B, Nat.dist_eq_max_sub_min] at h01
  have hP23 : lumpedPrecond 2 B ≠ lumpedPrecond 3 B := fun heq ↦ by
    have h02 := congr_fun₂ heq 0 2
    simp [lumpedPrecond_apply, bandedDiagPart_apply, B, Nat.dist_eq_max_sub_min] at h02
  have hP3 : lumpedPrecond 3 B = B := lumpedPrecond_of_le (by decide) (le_refl 3) B
  have hdt2 := criticalTimeStep_le_of_loewner (by decide) hK hB (PosDef.lumpedPrecond 2 hB) (by
    simpa only [hP3] using (loewner_lumpedPrecond_antitone hB_symm (by decide : 2 ≤ 3)).1)
  have hdtL := (criticalTimeStep_lumpedPrecond_antitone (by decide : 0 < 3) hK hB
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3)).2.2
  have hLB : lumpingOperator B = (6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [B, Fin.sum_univ_three] <;> norm_num
  have hstrict : criticalTimeStep (by decide) K B hK.isHermitian.isSymm hB <
      criticalTimeStep (by decide) K (lumpingOperator B)
        hK.isHermitian.isSymm (PosDef.lumpingOperator hB) := by
    let last : Fin (Fintype.card (Fin 3)) := ⟨2, by simp⟩
    have hlamB_ge : 1 ≤ pencilEigenvalues K B hK.isHermitian.isSymm hB last := by
      let v : Fin 3 → ℝ := ![1, -1, 1]
      have hv : v ≠ 0 := fun h0 ↦ by have h00 := congrFun h0 0; simp [v] at h00
      have hKv : v ⬝ᵥ K *ᵥ v = 10 := by
        simp [K, v, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Nat.dist_eq_max_sub_min]
        norm_num
      have hBv : v ⬝ᵥ B *ᵥ v = 10 := by
        simp [B, v, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
      exact (show rayleighPencil K B v = 1 by rw [rayleighPencil_def, hKv, hBv]; norm_num) ▸
        rayleighPencil_le_pencilEigenvalues_last hK.isHermitian.isSymm hB hv
    have hlamL_le : pencilEigenvalues K (lumpingOperator B) hK.isHermitian.isSymm
        (PosDef.lumpingOperator hB) last ≤ 5 / 6 := by
      obtain ⟨u, _, heig, -, -⟩ :=
        exists_pencilEigenpairs_basis hK.isHermitian.isSymm (PosDef.lumpingOperator hB)
      have hposL : 0 < u last ⬝ᵥ lumpingOperator B *ᵥ u last := by
        simpa only [star_trivial] using
          (PosDef.lumpingOperator hB).dotProduct_mulVec_pos (heig last).ne_zero
      have hK_le : u last ⬝ᵥ K *ᵥ u last ≤ 5 * (u last ⬝ᵥ u last) := by
        set x := u last
        have hdiff : 5 * (x ⬝ᵥ x) - x ⬝ᵥ K *ᵥ x = 2 * (x 0) ^ 2 + (x 0 + x 1) ^ 2 +
            (x 1) ^ 2 + (x 1 + x 2) ^ 2 + 2 * (x 2) ^ 2 := by
          simp [K, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Nat.dist_eq_max_sub_min]; ring
        linarith [show 0 ≤ 5 * (x ⬝ᵥ x) - x ⬝ᵥ K *ᵥ x by rw [hdiff]; positivity]
      have hL_eq : u last ⬝ᵥ lumpingOperator B *ᵥ u last = 6 * (u last ⬝ᵥ u last) := by
        rw [hLB, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      rw [(heig last).eq_rayleigh_div_of_posDef (PosDef.lumpingOperator hB),
        div_le_iff₀ hposL, hL_eq]
      linarith
    have hlamL_pos := posDef_pencilEigenvalues_pos hK (PosDef.lumpingOperator hB) last
    have hlam_lt := lt_of_le_of_lt hlamL_le (lt_of_lt_of_le (by norm_num) hlamB_ge)
    rw [criticalTimeStep_def, criticalTimeStep_def]
    exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr hlamL_pos)
      (Real.sqrt_lt_sqrt hlamL_pos.le (by simpa only [show last = ⟨3 - 1, by simp⟩ from rfl] using
        hlam_lt))
  have hstep : centralDiffStep (lumpingOperator B) K 1 0 st0 =
      { disp := ![1, 1, 0], vel := ![(-1 / 12 : ℝ), 11 / 12, 1 / 12],
        accel := ![(-1 / 6 : ℝ), -1 / 6, 1 / 6] } := by
    have hLB_inv : (lumpingOperator B)⁻¹ = (1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
      Matrix.inv_eq_right_inv (by
        rw [hLB, smul_mul_assoc, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num)
    have hudisp : (centralDiffStep (lumpingOperator B) K 1 0 st0).disp = ![1, 1, 0] := by
      rw [centralDiffStep_disp]; ext i; fin_cases i <;> simp [st0]
    have hKdisp : K *ᵥ (centralDiffStep (lumpingOperator B) K 1 0 st0).disp = ![1, 1, -1] := by
      rw [hudisp]; ext i; fin_cases i <;> simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Nat.dist_eq_max_sub_min] <;> norm_num
    have hacc : (centralDiffStep (lumpingOperator B) K 1 0 st0).accel =
        ![(-1 / 6 : ℝ), -1 / 6, 1 / 6] := by
      rw [centralDiffStep_accel, hKdisp, hLB_inv]
      ext i; fin_cases i <;> simp [Matrix.smul_mulVec, Matrix.one_mulVec] <;> norm_num
    ext i
    · rw [hudisp]
    · rw [centralDiffStep_vel, hacc]; fin_cases i <;> simp [st0] <;> norm_num
    · rw [hacc]
  exact ⟨hB, hK, hB_nonneg, hB_band2, hB_nband1, hK_band1, hP12, hP23,
    isBanded_lumpedPrecond (by decide) B, hP3, hdt2, hdtL, hstrict, hstep⟩

end Witness

end Papers.arxiv_2212_03614
