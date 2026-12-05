module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v1),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2204_02134.Stability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Mass-Spring-Damper Benchmark and Joint Non-Vacuity (`arXiv:2204.02134v1`)

Formalization of an explicit discrete-time uncertain mass-spring-damper (MSD) linear fractional
transformation (LFT) system modeled on Section 5.1 (`\eqref{eq:MSD_Dyn}`) of *Scalable tube model
predictive control of uncertain linear systems using ellipsoidal sets* (`arXiv:2204.02134v1`),
establishing **joint intended-domain non-vacuity** across all offline and online hypotheses and
main theorems:

1. **Uncertain discrete-time MSD LFT plant (`msdPlant`)**:
   - Two-state position-velocity dynamics (`nx = Fin 2`) with control force (`nu = Fin 1`),
     exogenous velocity disturbance (`nw = Fin 1`), **two independent structured uncertainty
     channels** (`δ = 2`, `nΔ = fun _ ↦ Fin 1`) representing `±10%` spring-stiffness and damping
     uncertainties (`Bp ≠ 0`, `Cq ≠ 0`), block-diagonal `PΔ = I_2`, and compact box polytopic
     state-input constraints `|x_0| ≤ 2`, `|x_1| ≤ 2`, `|u_0| ≤ 2` (`nc = Fin 6`, `0 ∈ interior C`).
   - Euler discretization (`T_s = 3/10`, `k_nom = 4/5`, `c_nom = 1/2`, `k_u = c_u = 1/10`,
     `w_b = 1/20`), matching Section 5.1 (`T_s = 0.3`, `k ∈ [0.7, 0.9]`, `c ∈ [0.3, 0.7]`,
     `k_u = c_u = 0.1`, `w_b = 0.05`, state/input magnitude bound `2`).
2. **Offline terminal set, controller, and terminal cost (`msdOfflineSol`, `msdPC`)**:
   - Explicit positive-definite inverse shape matrix `P⁻¹`, non-zero stabilizing state-feedback
     gain `K` (`u = K x`), and multipliers `(τ_{1,O}, τ_{2,O}, τ_{3,O})` certified to satisfy
     `IsOfflineFeasible msdPlant msdOfflineSol` (`\eqref{eq:OfflineOpt}`).
   - Explicit Cholesky factor `msdL` (`msdOfflineSol.P = msdLᵀ * msdL`) and positive-definite
     terminal cost matrix `msdPC` (`\eqref{eq:P_Cdesign}`) certified via `exists_pcDesign`.
3. **Nontrivial `N = 2` online feasibility outside `\mathcal{X}_T` (`msdInitialState`)**:
   - Explicit initial state `x₀ = (3/4, 0) ≠ 0` lying **strictly outside** the terminal ellipsoid
     `baseEllipsoid msdOfflineSol.P` yet **inside** `feasibleInitialSet` for prediction horizon
     `N = 2`, demonstrating genuine multi-step homothetic tube steering into `\mathcal{X}_T`.
4. **Joint instantiation of Proposition 5, Theorem 1, and Proposition 6**:
   `Papers.«arxiv-2204.02134».msd_joint_nonvacuity` simultaneously instantiating all headline
   offline, terminal-cost, recursive-feasibility, Regional ISpS, and exponential-convergence
   results on `(msdPlant, msdOfflineSol, msdL, msdPC, msdInitialState)`.

## Main declarations

- `Papers.«arxiv-2204.02134».msdPlant`, `Papers.«arxiv-2204.02134».isCompact_msdConstraintPolytope`,
  `Papers.«arxiv-2204.02134».isBlockDiag_msdPΔ`.
- `Papers.«arxiv-2204.02134».msdOfflineSol`, `Papers.«arxiv-2204.02134».msd_isOfflineFeasible`,
  `Papers.«arxiv-2204.02134».msdL`, `Papers.«arxiv-2204.02134».msd_cholesky`,
  `Papers.«arxiv-2204.02134».msdPC`, `Papers.«arxiv-2204.02134».msd_pcDesign`.
- `Papers.«arxiv-2204.02134».msdInitialState`,
  `Papers.«arxiv-2204.02134».msdInitialState_not_mem_terminalSet`,
  `Papers.«arxiv-2204.02134».msdInitialState_mem_feasibleInitialSet`.
- `Papers.«arxiv-2204.02134».msd_joint_nonvacuity`.

## Source correspondence

- Section 5.1 Mass-spring-damper system (`\label{Sec:MSD}`, `\eqref{eq:MSD_Dyn}`,
  `main.tex`, lines 834--882):
  `Papers.«arxiv-2204.02134».msdPlant`, `Papers.«arxiv-2204.02134».msd_joint_nonvacuity`.

## Formalization notes

None in Section 5.1; note the minor typo in Eq. (52) (`\eqref{eq:MSD_Dyn}`, line 868: `C_q` row 3
has `(0, 0, -1, 0, 1, 1)` instead of `(0, 0, -1, 0, 1, 0)` for relative displacement `x_5 - x_3`),
documented in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Matrix Set Filter Topology
open scoped MatrixOrder

namespace Papers.arxiv_2204_02134

section MSDBenchmark

/-- Polytopic state constraint matrix `F ∈ ℝ^{6 × 2}` encoding `|x_0| ≤ 2` and `|x_1| ≤ 2`
(magnitude bound `2` of Section 5.1, line 881). -/
def msdF : Matrix (Fin 6) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1 / 2
    else if i = 1 ∧ j = 0 then -1 / 2
    else if i = 2 ∧ j = 1 then 1 / 2
    else if i = 3 ∧ j = 1 then -1 / 2
    else 0

/-- Polytopic input constraint matrix `G ∈ ℝ^{6 × 1}` encoding `|u_0| ≤ 2`
(magnitude bound `2` of Section 5.1, line 881). -/
def msdG : Matrix (Fin 6) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦
    if i = 4 then 1 / 2
    else if i = 5 then -1 / 2
    else 0

/-- Single-mass Euler-discretized uncertain mass-spring-damper plant (`nx = Fin 2`, `nu = Fin 1`,
`nw = Fin 1`, `nc = Fin 6`, `δ = 2` independent stiffness and damping uncertainty channels
`nΔ = fun _ ↦ Fin 1`) with Section 5.1 parameters (`T_s = 3/10`, `k_{12} = 4/5`, `c_{12} = 1/2`,
`k_u = c_u = 1/10`, `w_b = 1/20`):
- `A = [[1, 3/10], [-6/25, 17/20]]`, `B = [[0], [3/10]]`
- `Bp = [[0, 0], [3/125, 3/200]]`, `Bw = [[0], [1/20]]`
- `Cq = [[-1, 0], [0, -1]]`, `Du = 0`, `Dw = 0`
- `PΔ = I_2`, `Pw = I_1`, `Qx = diag(1, 1/10)`, `Qu = I_1`. -/
def msdPlant : LFTPlant (Fin 2) (Fin 1) (Fin 1) (Fin 6) 2 (fun _ ↦ Fin 1) where
  A := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then 3 / 10
    else if i = 1 ∧ j = 0 then -6 / 25
    else 17 / 20
  B := Matrix.of fun i _ ↦ if i = 0 then 0 else 3 / 10
  Bp := Matrix.of fun i p ↦
    if i = 0 then 0
    else if p.1 = 0 then 3 / 125
    else 3 / 200
  Bw := Matrix.of fun i _ ↦ if i = 0 then 0 else 1 / 20
  Cq := Matrix.of fun p j ↦
    if p.1 = 0 ∧ j = 0 then -1
    else if p.1 = 1 ∧ j = 1 then -1
    else 0
  Du := 0
  Dw := 0
  PΔ := 1
  Pw := 1
  F := msdF
  G := msdG
  Qx := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then 1 / 10
    else 0
  Qu := 1
  hPΔ_pos := PosDef.one
  hPw_pos := PosDef.one
  hQx_pos := by
    refine posDef_of_diag_dom ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro i
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
      fin_cases i <;> norm_num
  hQu_pos := PosDef.one

/-- Block-diagonality of `msdPlant.PΔ = I_2` across the `δ = 2` uncertainty channels. -/
theorem isBlockDiag_msdPΔ : IsBlockDiag (fun _ : Fin 2 ↦ Fin 1) msdPlant.PΔ := by
  rintro p q hpq a b
  simp [msdPlant, hpq]

/-- Non-degeneracy of all structural matrices of `Papers.«arxiv-2204.02134».msdPlant`. -/
theorem msdPlant_matrices_ne_zero :
    msdPlant.A ≠ 0 ∧ msdPlant.B ≠ 0 ∧ msdPlant.Bp ≠ 0 ∧ msdPlant.Bw ≠ 0 ∧
    msdPlant.Cq ≠ 0 ∧ msdPlant.F ≠ 0 ∧ msdPlant.G ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have h0 := congrFun (congrFun h 0) 1; norm_num [msdPlant] at h0
  · intro h; have h0 := congrFun (congrFun h 1) 0; norm_num [msdPlant] at h0
  · intro h; have h0 := congrFun (congrFun h 1) ⟨0, 0⟩; norm_num [msdPlant] at h0
  · intro h; have h0 := congrFun (congrFun h 1) 0; norm_num [msdPlant] at h0
  · intro h; have h0 := congrFun (congrFun h ⟨0, 0⟩) 0; norm_num [msdPlant] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; norm_num [msdPlant, msdF] at h0
  · intro h; have h0 := congrFun (congrFun h 4) 0; norm_num [msdPlant, msdG] at h0

/-- Compactness of `msdPlant.constraintPolytope = [-2, 2]² × [-2, 2]` and interiority of the
origin. -/
theorem isCompact_msdConstraintPolytope :
    IsCompact msdPlant.constraintPolytope ∧
    ((0 : Fin 2 → ℝ), (0 : Fin 1 → ℝ)) ∈ interior msdPlant.constraintPolytope := by
  refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩, ?_⟩
  · have heq :
        msdPlant.constraintPolytope =
          ⋂ i : Fin 6, { xu : (Fin 2 → ℝ) × (Fin 1 → ℝ) |
            (msdPlant.F *ᵥ xu.1 + msdPlant.G *ᵥ xu.2) i ≤ 1 } := by
      ext ⟨x, u⟩
      simp [LFTPlant.mem_constraintPolytope_iff]
    rw [heq]
    exact isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const
  · refine isBounded_iff_forall_norm_le.mpr ⟨2, ?_⟩
    rintro ⟨x, u⟩ hxu
    rw [msdPlant.mem_constraintPolytope_iff] at hxu
    have h0 := hxu 0; have h1 := hxu 1; have h2 := hxu 2
    have h3 := hxu 3; have h4 := hxu 4; have h5 := hxu 5
    simp only [msdPlant, msdF, msdG, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, Matrix.of_apply, Pi.add_apply] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    have hx0 : |x 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx1 : |x 1| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hu0 : |u 0| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx_norm : ‖x‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i <;> simpa [Real.norm_eq_abs]
    have hu_norm : ‖u‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
      fin_cases i; simpa [Real.norm_eq_abs] using hu0
    rw [Prod.norm_def]
    exact max_le hx_norm hu_norm
  · refine mem_interior.mpr
      ⟨Metric.ball ((0 : Fin 2 → ℝ), (0 : Fin 1 → ℝ)) 1, ?_, Metric.isOpen_ball,
        Metric.mem_ball_self zero_lt_one⟩
    rintro ⟨x, u⟩ hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hball
    have hdx : ‖x‖ < 1 := by simpa [dist_zero_right] using hball.1
    have hdu : ‖u‖ < 1 := by simpa [dist_zero_right] using hball.2
    have hx0 : |x 0| < 1 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm x 0) hdx
    have hx1 : |x 1| < 1 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm x 1) hdx
    have hu0 : |u 0| < 1 := by
      simpa [Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm u 0) hdu
    rw [msdPlant.mem_constraintPolytope_iff]
    intro i
    fin_cases i <;>
    · simp only [msdPlant, msdF, msdG, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.isValue, Matrix.of_apply, Pi.add_apply]
      norm_num
      linarith [abs_lt.mp hx0, abs_lt.mp hx1, abs_lt.mp hu0]

/-- Lower-triangular Cholesky factor `L = [[1, 0], [1, 2]]` for `P = Lᵀ * L = [[2, 2], [2, 4]]`. -/
def msdL : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then 2
    else 0

/-- Terminal ellipsoid shape matrix `P = [[2, 2], [2, 4]]` for the MSD benchmark. -/
def msdP : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 2
    else if i = 1 ∧ j = 1 then 4
    else 2

/-- Inverse terminal ellipsoid shape matrix `P⁻¹ = [[1, -1/2], [-1/2, 1/2]]` for the MSD
benchmark. -/
def msdPinv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 1
    else if i = 1 ∧ j = 1 then 1 / 2
    else -1 / 2

/-- Terminal state-feedback gain `K = [-1, -3]` for the MSD benchmark. -/
def msdK : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then -1 else -3

/-- Offline decision matrix `Y = K P⁻¹ = [1/2, -1]` for the MSD benchmark. -/
def msdY : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 / 2 else -1

/-- Explicit feasible offline solution of `\eqref{eq:OfflineOpt}` for `msdPlant`, with
`P⁻¹ = [[1, -1/2], [-1/2, 1/2]]`, `Y = [1/2, -1]`, `τ_{1,O} = 95/100`, `τ_{2,O} = (10, 10)`,
`τ_{3,O} = 1/20`. -/
def msdOfflineSol : OfflineSolution (Fin 2) (Fin 1) 2 where
  Pinv := msdPinv
  Y := msdY
  τ₁O := 95 / 100
  τ₂O := fun _ ↦ 10
  τ₃O := 1 / 20

private lemma msdP_posDef : msdP.PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [msdP, Fin.isValue]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Fin.sum_univ_two]
    simp only [msdP, Matrix.of_apply, star_trivial, Fin.isValue]
    norm_num
    by_contra hle
    push Not at hle
    have hsq : 0 ≤ (x 0) ^ 2 + (x 0 + 2 * x 1) ^ 2 := by positivity
    have hid : x 0 * 2 * x 0 + x 0 * 2 * x 1 + (x 1 * 2 * x 0 + x 1 * 4 * x 1) =
        (x 0) ^ 2 + (x 0 + 2 * x 1) ^ 2 := by ring
    have hx0 : x 0 = 0 := by nlinarith
    have hx1 : x 1 = 0 := by nlinarith
    exact hx (Finsupp.ext fun i ↦ by fin_cases i <;> simp [hx0, hx1])

private lemma msdPinv_mul_msdP : msdPinv * msdP = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [msdPinv, msdP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma msdOfflineSol_p_eq : msdOfflineSol.P = msdP := by
  rw [offlineSolution_p_def]
  exact Matrix.inv_eq_right_inv msdPinv_mul_msdP

private lemma msdOfflineSol_k_eq : msdOfflineSol.K = msdK := by
  simp only [offlineSolution_k_def, msdOfflineSol, Matrix.inv_eq_right_inv msdPinv_mul_msdP]
  ext i j
  fin_cases i; fin_cases j <;>
    simp [msdY, msdP, msdK, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Cholesky factorization identity `msdOfflineSol.P = msdLᵀ * msdL`. -/
theorem msd_cholesky : msdOfflineSol.P = msdLᵀ * msdL := by
  rw [msdOfflineSol_p_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [msdP, msdL, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] <;> norm_num

private lemma msd_blockScale_one :
    blockScale (fun _ : Fin 2 ↦ Fin 1) (fun _ ↦ (1 : ℝ)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

/-- Certification that `msdOfflineSol` is a feasible solution of the offline design problem
`\eqref{eq:OfflineOpt}` for `msdPlant`. -/
theorem msd_isOfflineFeasible : IsOfflineFeasible msdPlant msdOfflineSol := by
  have hPinv_eq : msdOfflineSol.Pinv = msdP⁻¹ :=
    (Matrix.inv_eq_left_inv msdPinv_mul_msdP).symm
  have hPinv_pos : msdOfflineSol.Pinv.PosDef := by
    rw [hPinv_eq]
    exact posDef_inv msdP_posDef
  have hT₂ : blockScale (fun _ : Fin 2 ↦ Fin 1) msdOfflineSol.τ₂O = (10 : ℝ) • 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [msdOfflineSol]
  have hInvLMI :
      invarianceLMI msdPlant msdOfflineSol.Pinv msdOfflineSol.Y
        msdOfflineSol.τ₁O msdOfflineSol.τ₂O msdOfflineSol.τ₃O ≤ 0 := by
    rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [invarianceLMI_def]
      dsimp only
      have hM₁₁_symm :
          (fromBlocks
            (fromBlocks (-msdOfflineSol.τ₁O • msdOfflineSol.Pinv) 0 0
              (-blockScale (fun _ ↦ Fin 1) msdOfflineSol.τ₂O * msdPlant.PΔ))
            0 0 (-msdOfflineSol.τ₃O • msdPlant.Pw)).IsSymm := by
        refine isSymm_fromBlocks_diag
          (isSymm_fromBlocks_diag
            ((isHermitian_iff_isSymm.mp hPinv_pos.isHermitian).smul _)
            (by rw [hT₂]; simp [IsSymm, msdPlant]))
          (by simp [IsSymm, msdPlant])
      have hM₂₂_symm :
          (fromBlocks (-msdOfflineSol.Pinv) 0 0
            (-blockScale (fun _ : Fin 2 ↦ Fin 1) msdOfflineSol.τ₂O)).IsSymm :=
        isSymm_fromBlocks_diag
          (isHermitian_iff_isSymm.mp hPinv_pos.isHermitian).neg
          (by rw [hT₂]; simp [IsSymm])
      exact isSymm_fromBlocks_symm hM₁₁_symm hM₂₂_symm
    · let u₁ : Fin 2 → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inl i)))
      let u₂ : (Σ _ : Fin 2, Fin 1) → ℝ := fun i ↦ v (Sum.inl (Sum.inl (Sum.inr i)))
      let u₃ : Fin 1 → ℝ := fun i ↦ v (Sum.inl (Sum.inr i))
      let u₄ : Fin 2 → ℝ := fun i ↦ v (Sum.inr (Sum.inl i))
      let u₅ : (Σ _ : Fin 2, Fin 1) → ℝ := fun i ↦ v (Sum.inr (Sum.inr i))
      have hv_eq : v = invarianceVec u₁ u₂ u₃ u₄ u₅ := by
        ext (((i | i) | i) | (i | i)) <;> rfl
      rw [hv_eq, dotProduct_invarianceLMI_mulVec msdPlant
        (isHermitian_iff_isSymm.mp hPinv_pos.isHermitian), hT₂]
      simp only [msdPlant, msdOfflineSol, msdPinv, msdY, zero_mulVec, dotProduct, mulVec,
        Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
        Pi.add_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      norm_num
      set a0 := u₁ 0
      set a1 := u₁ 1
      set b0 := u₂ ⟨0, 0⟩
      set b1 := u₂ ⟨1, 0⟩
      set w0 := u₃ 0
      set c0 := u₄ 0
      set c1 := u₄ 1
      set d0 := u₅ ⟨0, 0⟩
      set d1 := u₅ ⟨1, 0⟩
      have hsos :
          0 ≤ (10 : ℝ) * (a0 / 10 - a1 / 20 + d0) ^ 2 +
            (10 : ℝ) * (-a0 / 20 + a1 / 20 + d1) ^ 2 +
            (1 : ℝ) * (-17 * a0 / 20 + 7 * a1 / 20 + c0 - c1 / 2) ^ 2 +
            (1 / 4 : ℝ) * (9 * a0 / 25 - 7 * a1 / 25 - 24 * b0 / 25 - 3 * b1 / 5 +
              c1 - w0 / 5) ^ 2 +
            (1 / 25 : ℝ) * (9 * a0 / 20 - 7 * a1 / 20 - 6 * b0 / 5 - 3 * b1 / 4 + w0) ^ 2 +
            (1214 / 125 : ℝ) * (27 * a0 / 2428 - 21 * a1 / 2428 + b0 - 45 * b1 / 2428) ^ 2 +
            (95995 / 9712 : ℝ) * (135 * a0 / 19199 - 105 * a1 / 19199 + b1) ^ 2 +
            (463159 / 7679600 : ℝ) * (a0 - 535159 * a1 / 463159) ^ 2 +
            (454959 / 2315795 : ℝ) * a1 ^ 2 := by positivity
      linarith [show -(95 / 100 * (a0 * (a0 + -(1 / 2 * a1)) + a1 * (-(1 / 2 * a0) + 1 / 2 * a1))) -
          (b0 * (10 * b0) + b1 * (10 * b1)) - 1 / 20 * (w0 * w0) -
          (c0 * (c0 + -(1 / 2 * c1)) + c1 * (-(1 / 2 * c0) + 1 / 2 * c1)) -
          (d0 * (10 * d0) + d1 * (10 * d1)) +
          2 * (c0 * (a0 + -(1 / 2 * a1) + 3 / 10 * (-(1 / 2 * a0) + 1 / 2 * a1)) +
            c1 * (-(6 / 25 * (a0 + -(1 / 2 * a1))) + 17 / 20 * (-(1 / 2 * a0) + 1 / 2 * a1) +
              3 / 10 * (1 / 2 * a0 + -a1) +
              (3 / 125 * (10 * b0) + 3 / 200 * (10 * b1)) + 1 / 20 * w0)) +
          2 * (d0 * -(a0 + -(1 / 2 * a1)) + d1 * -(-(1 / 2 * a0) + 1 / 2 * a1)) +
          ((10 : ℝ) * (a0 / 10 - a1 / 20 + d0) ^ 2 +
            (10 : ℝ) * (-a0 / 20 + a1 / 20 + d1) ^ 2 +
            (1 : ℝ) * (-17 * a0 / 20 + 7 * a1 / 20 + c0 - c1 / 2) ^ 2 +
            (1 / 4 : ℝ) * (9 * a0 / 25 - 7 * a1 / 25 - 24 * b0 / 25 - 3 * b1 / 5 +
              c1 - w0 / 5) ^ 2 +
            (1 / 25 : ℝ) * (9 * a0 / 20 - 7 * a1 / 20 - 6 * b0 / 5 - 3 * b1 / 4 + w0) ^ 2 +
            (1214 / 125 : ℝ) * (27 * a0 / 2428 - 21 * a1 / 2428 + b0 - 45 * b1 / 2428) ^ 2 +
            (95995 / 9712 : ℝ) * (135 * a0 / 19199 - 105 * a1 / 19199 + b1) ^ 2 +
            (463159 / 7679600 : ℝ) * (a0 - 535159 * a1 / 463159) ^ 2 +
            (454959 / 2315795 : ℝ) * a1 ^ 2) = 0 by ring]
  have hConstrLMI :
      ∀ i : Fin 6, offlineConstraintLMI msdPlant msdOfflineSol.Pinv msdOfflineSol.Y i ≤ 0 := by
    have hPoly :
        ∀ y ∈ baseEllipsoid msdP, (y, msdK *ᵥ y) ∈ msdPlant.constraintPolytope := by
      intro y hy
      rw [mem_baseEllipsoid_iff] at hy
      simp only [msdP, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply] at hy
      norm_num at hy
      have hy_quad : 2 * y 0 ^ 2 + 4 * y 0 * y 1 + 4 * y 1 ^ 2 ≤ 1 := by
        linarith [show y 0 * (2 * y 0 + 2 * y 1) + y 1 * (2 * y 0 + 4 * y 1) =
          2 * y 0 ^ 2 + 4 * y 0 * y 1 + 4 * y 1 ^ 2 by ring]
      have hy0_sq : (y 0) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (y 0 + 2 * y 1)]
      have hy1_sq : (y 1) ^ 2 ≤ 1 / 2 := by
        nlinarith [sq_nonneg (y 0 + y 1)]
      have hku_sq : (y 0 + 3 * y 1) ^ 2 ≤ 5 / 2 := by
        nlinarith [sq_nonneg (2 * y 0 + y 1)]
      have hy0_abs : |y 0| ≤ 2 := by
        have h : |y 0| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith
        have habs := sq_le_sq.mp h
        rwa [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
      have hy1_abs : |y 1| ≤ 2 := by
        have h : |y 1| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith
        have habs := sq_le_sq.mp h
        rwa [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
      have hku_abs : |y 0 + 3 * y 1| ≤ 2 := by
        have h : |y 0 + 3 * y 1| ^ 2 ≤ 2 ^ 2 := by rw [sq_abs]; linarith
        have habs := sq_le_sq.mp h
        rwa [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
      rw [msdPlant.mem_constraintPolytope_iff]
      intro i
      fin_cases i <;>
      · simp only [msdPlant, msdF, msdG, msdK, mulVec, dotProduct, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Pi.add_apply]
        norm_num
        linarith [abs_le.mp hy0_abs, abs_le.mp hy1_abs, abs_le.mp hku_abs]
    have hiff := (offlineConstraintLMI_iff msdPlant msdP_posDef msdK).mp hPoly
    have hY_eq : msdK * msdP⁻¹ = msdOfflineSol.Y := by
      rw [← hPinv_eq]
      ext i j; fin_cases i; fin_cases j <;>
        simp [msdK, msdOfflineSol, msdPinv, msdY, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.isValue] <;> norm_num
    rw [hPinv_eq, ← hY_eq]
    exact hiff
  exact ⟨hPinv_pos, fun _ ↦ by norm_num [msdOfflineSol], by norm_num [msdOfflineSol],
    by norm_num [msdOfflineSol], hInvLMI, by norm_num [msdOfflineSol], hConstrLMI⟩

/-- Explicit positive-definite terminal cost matrix `P_C = [[30, 12], [12, 30]]` for `msdPlant`. -/
def msdPC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 30 else 12

/-- Positive definiteness of `Papers.«arxiv-2204.02134».msdPC`. -/
theorem msdPC_posDef : msdPC.PosDef := by
  refine posDef_of_diag_dom ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [msdPC]
  · intro i
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two]
    fin_cases i <;> norm_num [msdPC]

/-- Certification that `msdPC` and `τ_{4,O} = (1, 1)` satisfy the terminal cost LMI
`\eqref{eq:P_Cdesign1}` for `(msdPlant, msdOfflineSol.K)`. -/
theorem msd_pcDesign :
    pcDesignLMI msdPlant msdOfflineSol.K msdPC (fun _ : Fin 2 ↦ (1 : ℝ)) ≤ 0 := by
  have hPC_symm : msdPC.IsSymm := isHermitian_iff_isSymm.mp msdPC_posDef.isHermitian
  have hACL :
      msdPlant.A + msdPlant.B * msdK =
        Matrix.of fun i j ↦
          if i = 0 ∧ j = 0 then 1
          else if i = 0 ∧ j = 1 then 3 / 10
          else if i = 1 ∧ j = 0 then -(27 / 50)
          else -(1 / 20) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [msdPlant, msdK, Matrix.mul_apply, Fin.isValue] <;> norm_num
  have hCCL : msdPlant.Cq + msdPlant.Du * msdK = msdPlant.Cq := by
    simp [msdPlant]
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [pcDesignLMI_def, msdOfflineSol_k_eq, msd_blockScale_one, hACL, hCCL]
    dsimp only
    have hM₁₁_symm :
        ((Matrix.of fun i j : Fin 2 ↦
            if i = 0 ∧ j = 0 then (1 : ℝ)
            else if i = 0 ∧ j = 1 then 3 / 10
            else if i = 1 ∧ j = 0 then -(27 / 50)
            else -(1 / 20))ᵀ * msdPC *
          (Matrix.of fun i j : Fin 2 ↦
            if i = 0 ∧ j = 0 then (1 : ℝ)
            else if i = 0 ∧ j = 1 then 3 / 10
            else if i = 1 ∧ j = 0 then -(27 / 50)
            else -(1 / 20)) - msdPC +
          msdPlant.Qx + msdKᵀ * msdPlant.Qu * msdK +
          msdPlant.Cqᵀ *
            (1 : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) *
            msdPlant.Cq).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [msdPlant, msdK, msdPC, Matrix.mul_apply, Matrix.transpose_apply,
          Fintype.sum_sigma, Fin.sum_univ_two, Fin.isValue, Function.swap] <;> norm_num
    have hM₂₂_symm :
        (-(1 : Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) * msdPlant.PΔ +
            msdPlant.Bpᵀ * msdPC * msdPlant.Bp).IsSymm := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
        simp [msdPlant, msdPC, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue] <;> norm_num
    exact isSymm_fromBlocks_symm hM₁₁_symm hM₂₂_symm
  · let u₁ : Fin 2 → ℝ := fun i ↦ v (Sum.inl i)
    let u₂ : (Σ _ : Fin 2, Fin 1) → ℝ := fun i ↦ v (Sum.inr i)
    have hv_eq : v = Sum.elim u₁ u₂ := by ext (i | i) <;> rfl
    rw [hv_eq, dotProduct_pcDesignLMI_mulVec msdPlant msdOfflineSol.K hPC_symm,
      msdOfflineSol_k_eq, msd_blockScale_one, hACL, hCCL]
    simp only [msdPlant, msdK, msdPC, Matrix.mul_apply, dotProduct, mulVec,
      Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
      Pi.add_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    norm_num
    set x0 := u₁ 0
    set x1 := u₁ 1
    set q0 := u₂ ⟨0, 0⟩
    set q1 := u₂ ⟨1, 0⟩
    have hsos :
        0 ≤ (303 / 250 : ℝ) * (x0 + (289 / 202 : ℝ) * x1 + (42 / 505 : ℝ) * q0 +
              (21 / 404 : ℝ) * q1) ^ 2 +
          (757711 / 50500 : ℝ) * (x1 - (9828 / 757711 : ℝ) * q0 -
              (12285 / 1515422 : ℝ) * q1) ^ 2 +
          (18408823 / 18942775 : ℝ) * (q0 - (333720 / 18408823 : ℝ) * q1) ^ 2 +
          (18200248 / 18408823 : ℝ) * q1 ^ 2 := by positivity
    linarith [show ((x0 + 3 / 10 * x1) *
          (30 * (x0 + 3 / 10 * x1) +
            12 * (-(27 / 50) * x0 + -(1 / 20) * x1 + (3 / 125 * q0 + 3 / 200 * q1))) +
        (-(27 / 50) * x0 + -(1 / 20) * x1 + (3 / 125 * q0 + 3 / 200 * q1)) *
          (12 * (x0 + 3 / 10 * x1) +
            30 * (-(27 / 50) * x0 + -(1 / 20) * x1 + (3 / 125 * q0 + 3 / 200 * q1))) -
        (x0 * (30 * x0 + 12 * x1) + x1 * (12 * x0 + 30 * x1)) +
        (x0 * x0 + x1 * (1 / 10 * x1)) +
        (-x0 + -(3 * x1)) * (-x0 + -(3 * x1)) +
        (x0 * x0 + x1 * x1) -
        (q0 * q0 + q1 * q1)) +
      ((303 / 250 : ℝ) * (x0 + (289 / 202 : ℝ) * x1 + (42 / 505 : ℝ) * q0 +
            (21 / 404 : ℝ) * q1) ^ 2 +
        (757711 / 50500 : ℝ) * (x1 - (9828 / 757711 : ℝ) * q0 -
            (12285 / 1515422 : ℝ) * q1) ^ 2 +
        (18408823 / 18942775 : ℝ) * (q0 - (333720 / 18408823 : ℝ) * q1) ^ 2 +
        (18200248 / 18408823 : ℝ) * q1 ^ 2) = 0 by ring]

/-- Non-zero initial state `x₀ = (3/4, 0)` lying outside the terminal ellipsoid `\mathcal{X}_T`
yet inside the `N = 2` feasible initial set `\mathbb{X}_2(\mathcal{X}_T)`. -/
def msdInitialState : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 3 / 4 else 0

/-- `msdInitialState = (3/4, 0)` is strictly outside `baseEllipsoid msdOfflineSol.P`
(`x₀ᵀ P x₀ = 9/8 > 1`). -/
theorem msdInitialState_not_mem_terminalSet :
    msdInitialState ∉ baseEllipsoid msdOfflineSol.P := by
  rw [msdOfflineSol_p_eq, mem_baseEllipsoid_iff]
  simp only [msdInitialState, msdP, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply]
  norm_num

private def msdZ1 : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 3 / 4 else -81 / 200

private def msdZ2 : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1257 / 2000 else -1539 / 4000

private lemma msd_z2_tube_subset :
    tubeEllipsoid msdOfflineSol.P msdZ2 (7 / 20) ⊆ baseEllipsoid msdOfflineSol.P := by
  rw [msdOfflineSol_p_eq]
  intro x hx
  rw [mem_tubeEllipsoid_iff] at hx
  rw [mem_baseEllipsoid_iff]
  simp only [msdP, msdZ2, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.of_apply, Pi.sub_apply] at hx ⊢
  norm_num at hx ⊢
  set d0 := x 0 - 1257 / 2000
  set d1 := x 1 + 1539 / 4000
  have hd_quad : 2 * d0 ^ 2 + 4 * d0 * d1 + 4 * d1 ^ 2 ≤ 49 / 400 := by
    linarith [show d0 * (2 * d0 + 2 * d1) + d1 * (2 * d0 + 4 * d1) =
      2 * d0 ^ 2 + 4 * d0 * d1 + 4 * d1 ^ 2 by ring]
  have hcross : 2 * ((1257 / 2000 : ℝ) * (2 * d0 + 2 * d1) +
      (-(1539 / 4000 : ℝ)) * (2 * d0 + 4 * d1)) ≤ 23 / 50 := by
    nlinarith [sq_nonneg (39 / 40 - (73 / 10) * (d0 + d1)),
      sq_nonneg (1539 / 1000 + (73 / 10) * d1)]
  linarith [show x 0 * (2 * x 0 + 2 * x 1) + x 1 * (2 * x 0 + 4 * x 1) =
    (2 * (1257 / 2000) ^ 2 + 4 * (1257 / 2000) * (-(1539 / 4000)) + 4 * (-(1539 / 4000)) ^ 2) +
    2 * ((1257 / 2000 : ℝ) * (2 * d0 + 2 * d1) + (-(1539 / 4000 : ℝ)) * (2 * d0 + 4 * d1)) +
    (2 * d0 ^ 2 + 4 * d0 * d1 + 4 * d1 ^ 2) by simp [d0, d1]; ring]

private lemma msd_inclusion_step0_quad (a0 a1 b0 b1 w0 s c0 c1 d0 d1 : ℝ) :
    -(3 / 20 * (a0 * (2 * a0 + 2 * a1) + a1 * (2 * a0 + 4 * a1))) -
      (b0 * (14 * b0) + b1 * (14 * b1)) -
      1 / 20 * (w0 * w0) + -(1 / 20 * s ^ 2) -
      1 / 4 * (c0 * (c0 + -(1 / 2 * c1)) + c1 * (-(1 / 2 * c0) + 1 / 2 * c1)) -
      (d0 * (14 * d0) + d1 * (14 * d1)) +
      2 * (c0 * (1 / 10 * (a0 + 3 / 10 * a1)) +
        c1 * (1 / 10 * (-(6 / 25 * a0) + 17 / 20 * a1 +
            (-(3 / 10 * a0) + -(9 / 10 * a1))) +
          (3 / 125 * (14 * b0) + 3 / 200 * (14 * b1)) + 1 / 20 * w0)) +
      2 * (d0 * (-(1 / 10 * a0) + -(s * (3 / 4))) + -(d1 * (1 / 10 * a1))) ≤ 0 := by
  have hsos :
      0 ≤ (3 / 10 : ℝ) * (a0 + a1 - c0 / 3 + 9 * c1 / 50 + d0 / 3) ^ 2 +
        (3 / 10 : ℝ) * (a1 + 7 * c0 / 30 - 49 * c1 / 300 - d0 / 3 + d1 / 3) ^ 2 +
        (14 : ℝ) * (b0 - 3 * c1 / 125) ^ 2 +
        (14 : ℝ) * (b1 - 3 * c1 / 200) ^ 2 +
        (1 / 20 : ℝ) * (-c1 + w0) ^ 2 +
        (1 / 20 : ℝ) * (15 * d0 + s) ^ 2 +
        (601 / 3000 : ℝ) * (c0 - 2867 * c1 / 6010 + 170 * d0 / 601 - 70 * d1 / 601) ^ 2 +
        (427049 / 901500000 : ℝ) * (c1 - 6582000 * d0 / 427049 + 670000 * d1 / 61007) ^ 2 +
        (21820269 / 8540980 : ℝ) * (d0 + 1025920 * d1 / 21820269) ^ 2 +
        (303327191 / 21820269 : ℝ) * d1 ^ 2 := by positivity
  linarith [show (-(3 / 20 * (a0 * (2 * a0 + 2 * a1) + a1 * (2 * a0 + 4 * a1))) -
      (b0 * (14 * b0) + b1 * (14 * b1)) -
      1 / 20 * (w0 * w0) + -(1 / 20 * s ^ 2) -
      1 / 4 * (c0 * (c0 + -(1 / 2 * c1)) + c1 * (-(1 / 2 * c0) + 1 / 2 * c1)) -
      (d0 * (14 * d0) + d1 * (14 * d1)) +
      2 * (c0 * (1 / 10 * (a0 + 3 / 10 * a1)) +
        c1 * (1 / 10 * (-(6 / 25 * a0) + 17 / 20 * a1 +
            (-(3 / 10 * a0) + -(9 / 10 * a1))) +
          (3 / 125 * (14 * b0) + 3 / 200 * (14 * b1)) + 1 / 20 * w0)) +
      2 * (d0 * (-(1 / 10 * a0) + -(s * (3 / 4))) + -(d1 * (1 / 10 * a1)))) +
    ((3 / 10 : ℝ) * (a0 + a1 - c0 / 3 + 9 * c1 / 50 + d0 / 3) ^ 2 +
      (3 / 10 : ℝ) * (a1 + 7 * c0 / 30 - 49 * c1 / 300 - d0 / 3 + d1 / 3) ^ 2 +
      (14 : ℝ) * (b0 - 3 * c1 / 125) ^ 2 +
      (14 : ℝ) * (b1 - 3 * c1 / 200) ^ 2 +
      (1 / 20 : ℝ) * (-c1 + w0) ^ 2 +
      (1 / 20 : ℝ) * (15 * d0 + s) ^ 2 +
      (601 / 3000 : ℝ) * (c0 - 2867 * c1 / 6010 + 170 * d0 / 601 - 70 * d1 / 601) ^ 2 +
      (427049 / 901500000 : ℝ) * (c1 - 6582000 * d0 / 427049 + 670000 * d1 / 61007) ^ 2 +
      (21820269 / 8540980 : ℝ) * (d0 + 1025920 * d1 / 21820269) ^ 2 +
      (303327191 / 21820269 : ℝ) * d1 ^ 2) = 0 by ring]

private lemma msd_inclusion_step0 :
    inclusionLMI msdPlant msdOfflineSol.P msdOfflineSol.K msdInitialState msdZ1
      (msdOfflineSol.K *ᵥ msdInitialState) (1 / 10) (1 / 4) (3 / 20)
      (fun _ ↦ 14) (1 / 20) ≤ 0 := by
  have hP_symm : msdP.IsSymm := isHermitian_iff_isSymm.mp msdP_posDef.isHermitian
  have hPinv_eq : msdP⁻¹ = msdPinv := Matrix.inv_eq_left_inv msdPinv_mul_msdP
  have hPinv_pos : msdPinv.PosDef := by rw [← hPinv_eq]; exact posDef_inv msdP_posDef
  have hT₂ : blockScale (fun _ : Fin 2 ↦ Fin 1) (fun _ : Fin 2 ↦ (14 : ℝ)) = (14 : ℝ) • 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [inclusionLMI_def, msdOfflineSol_p_eq, msdOfflineSol_k_eq, hPinv_eq, hT₂]
    dsimp only
    refine isSymm_fromBlocks_symm
      (isSymm_fromBlocks_diag
        (isSymm_fromBlocks_diag (hP_symm.smul _) (by simp [IsSymm, msdPlant]))
        (isSymm_fromBlocks_diag (by simp [IsSymm, msdPlant]) (by ext ⟨⟩ ⟨⟩; rfl)))
      (isSymm_fromBlocks_diag
        ((isHermitian_iff_isSymm.mp hPinv_pos.isHermitian).smul _)
        (by simp [IsSymm]))
  · let u₁ : Fin 2 → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inl i)))
    let u₂ : (Σ _ : Fin 2, Fin 1) → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inr i)))
    let u₃ : Fin 1 → ℝ := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
    let u₄ : ℝ := w (Sum.inl (Sum.inr (Sum.inr ())))
    let u₅ : Fin 2 → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
    let u₆ : (Σ _ : Fin 2, Fin 1) → ℝ := fun i ↦ w (Sum.inr (Sum.inr i))
    have hw_eq : w = inclusionVec u₁ u₂ u₃ u₄ u₅ u₆ := by
      ext (((i | i) | (i | ⟨⟩)) | (i | i)) <;> rfl
    rw [hw_eq, dotProduct_inclusionLMI_mulVec, msdOfflineSol_p_eq, msdOfflineSol_k_eq, hPinv_eq,
      hT₂]
    have hd_zero :
        msdPlant.A *ᵥ msdInitialState + msdPlant.B *ᵥ (msdK *ᵥ msdInitialState) - msdZ1 = 0 := by
      ext i; fin_cases i
      · simp [msdPlant, msdK, msdInitialState, msdZ1, mulVec, dotProduct, Matrix.mul_apply,
          Fin.isValue]
      · simp [msdPlant, msdK, msdInitialState, msdZ1, mulVec, dotProduct, Matrix.mul_apply,
          Fin.isValue]; norm_num
    rw [hd_zero, smul_zero, add_zero]
    simp only [msdPlant, msdP, msdPinv, msdK, msdInitialState, zero_mulVec,
      Matrix.add_mulVec, dotProduct, mulVec, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    norm_num
    exact msd_inclusion_step0_quad (u₁ 0) (u₁ 1) (u₂ ⟨0, 0⟩) (u₂ ⟨1, 0⟩) (u₃ 0) u₄
      (u₅ 0) (u₅ 1) (u₆ ⟨0, 0⟩) (u₆ ⟨1, 0⟩)

private lemma msd_inclusion_step1_quad (a0 a1 b0 b1 w0 s c0 c1 d0 d1 : ℝ) :
    -(21 / 100 * (a0 * (2 * a0 + 2 * a1) + a1 * (2 * a0 + 4 * a1))) -
      (b0 * (15 * b0) + b1 * (15 * b1)) -
      7 / 100 * (w0 * w0) + -(7 / 100 * s ^ 2) -
      7 / 20 * (c0 * (c0 + -(1 / 2 * c1)) + c1 * (-(1 / 2 * c0) + 1 / 2 * c1)) -
      (d0 * (15 * d0) + d1 * (15 * d1)) +
      2 * (c0 * (1 / 4 * (a0 + 3 / 10 * a1)) +
        c1 * (1 / 4 * (-(6 / 25 * a0) + 17 / 20 * a1 +
            (-(3 / 10 * a0) + -(9 / 10 * a1))) +
          (3 / 125 * (15 * b0) + 3 / 200 * (15 * b1)) + 1 / 20 * w0)) +
      2 * (d0 * (-(1 / 4 * a0) + -(s * (3 / 4))) +
        d1 * (-(1 / 4 * a1) + s * (81 / 200))) ≤ 0 := by
  have hsos :
      0 ≤ (21 / 50 : ℝ) * (a0 + a1 - 25 * c0 / 42 + 9 * c1 / 28 + 25 * d0 / 42) ^ 2 +
        (21 / 50 : ℝ) * (a1 + 5 * c0 / 12 - 7 * c1 / 24 - 25 * d0 / 42 + 25 * d1 / 42) ^ 2 +
        (15 : ℝ) * (b0 - 3 * c1 / 125) ^ 2 +
        (15 : ℝ) * (b1 - 3 * c1 / 200) ^ 2 +
        (7 / 100 : ℝ) * (-5 * c1 / 7 + w0) ^ 2 +
        (7 / 100 : ℝ) * (75 * d0 / 7 - 81 * d1 / 14 + s) ^ 2 +
        (431 / 3360 : ℝ) * (c0 - 293 * c1 / 862 + 850 * d0 / 431 - 350 * d1 / 431) ^ 2 +
        (60330947 / 1810200000 : ℝ) * (c1 - 121800000 * d0 / 60330947 +
          67900000 * d1 / 60330947) ^ 2 +
        (20379033005 / 3378533032 : ℝ) * (d0 + 16113086471 * d1 / 20379033005) ^ 2 +
        (98262561437809 / 11412258482800 : ℝ) * d1 ^ 2 := by positivity
  linarith [show (-(21 / 100 * (a0 * (2 * a0 + 2 * a1) + a1 * (2 * a0 + 4 * a1))) -
      (b0 * (15 * b0) + b1 * (15 * b1)) -
      7 / 100 * (w0 * w0) + -(7 / 100 * s ^ 2) -
      7 / 20 * (c0 * (c0 + -(1 / 2 * c1)) + c1 * (-(1 / 2 * c0) + 1 / 2 * c1)) -
      (d0 * (15 * d0) + d1 * (15 * d1)) +
      2 * (c0 * (1 / 4 * (a0 + 3 / 10 * a1)) +
        c1 * (1 / 4 * (-(6 / 25 * a0) + 17 / 20 * a1 +
            (-(3 / 10 * a0) + -(9 / 10 * a1))) +
          (3 / 125 * (15 * b0) + 3 / 200 * (15 * b1)) + 1 / 20 * w0)) +
      2 * (d0 * (-(1 / 4 * a0) + -(s * (3 / 4))) +
        d1 * (-(1 / 4 * a1) + s * (81 / 200)))) +
    ((21 / 50 : ℝ) * (a0 + a1 - 25 * c0 / 42 + 9 * c1 / 28 + 25 * d0 / 42) ^ 2 +
      (21 / 50 : ℝ) * (a1 + 5 * c0 / 12 - 7 * c1 / 24 - 25 * d0 / 42 + 25 * d1 / 42) ^ 2 +
      (15 : ℝ) * (b0 - 3 * c1 / 125) ^ 2 +
      (15 : ℝ) * (b1 - 3 * c1 / 200) ^ 2 +
      (7 / 100 : ℝ) * (-5 * c1 / 7 + w0) ^ 2 +
      (7 / 100 : ℝ) * (75 * d0 / 7 - 81 * d1 / 14 + s) ^ 2 +
      (431 / 3360 : ℝ) * (c0 - 293 * c1 / 862 + 850 * d0 / 431 - 350 * d1 / 431) ^ 2 +
      (60330947 / 1810200000 : ℝ) * (c1 - 121800000 * d0 / 60330947 +
        67900000 * d1 / 60330947) ^ 2 +
      (20379033005 / 3378533032 : ℝ) * (d0 + 16113086471 * d1 / 20379033005) ^ 2 +
      (98262561437809 / 11412258482800 : ℝ) * d1 ^ 2) = 0 by ring]

private lemma msd_inclusion_step1 :
    inclusionLMI msdPlant msdOfflineSol.P msdOfflineSol.K msdZ1 msdZ2
      (msdOfflineSol.K *ᵥ msdZ1) (1 / 4) (7 / 20) (21 / 100)
      (fun _ ↦ 15) (7 / 100) ≤ 0 := by
  have hP_symm : msdP.IsSymm := isHermitian_iff_isSymm.mp msdP_posDef.isHermitian
  have hPinv_eq : msdP⁻¹ = msdPinv := Matrix.inv_eq_left_inv msdPinv_mul_msdP
  have hPinv_pos : msdPinv.PosDef := by rw [← hPinv_eq]; exact posDef_inv msdP_posDef
  have hT₂ : blockScale (fun _ : Fin 2 ↦ Fin 1) (fun _ : Fin 2 ↦ (15 : ℝ)) = (15 : ℝ) • 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨?_, fun w ↦ ?_⟩
  · rw [inclusionLMI_def, msdOfflineSol_p_eq, msdOfflineSol_k_eq, hPinv_eq, hT₂]
    dsimp only
    refine isSymm_fromBlocks_symm
      (isSymm_fromBlocks_diag
        (isSymm_fromBlocks_diag (hP_symm.smul _) (by simp [IsSymm, msdPlant]))
        (isSymm_fromBlocks_diag (by simp [IsSymm, msdPlant]) (by ext ⟨⟩ ⟨⟩; rfl)))
      (isSymm_fromBlocks_diag
        ((isHermitian_iff_isSymm.mp hPinv_pos.isHermitian).smul _)
        (by simp [IsSymm]))
  · let u₁ : Fin 2 → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inl i)))
    let u₂ : (Σ _ : Fin 2, Fin 1) → ℝ := fun i ↦ w (Sum.inl (Sum.inl (Sum.inr i)))
    let u₃ : Fin 1 → ℝ := fun i ↦ w (Sum.inl (Sum.inr (Sum.inl i)))
    let u₄ : ℝ := w (Sum.inl (Sum.inr (Sum.inr ())))
    let u₅ : Fin 2 → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
    let u₆ : (Σ _ : Fin 2, Fin 1) → ℝ := fun i ↦ w (Sum.inr (Sum.inr i))
    have hw_eq : w = inclusionVec u₁ u₂ u₃ u₄ u₅ u₆ := by
      ext (((i | i) | (i | ⟨⟩)) | (i | i)) <;> rfl
    rw [hw_eq, dotProduct_inclusionLMI_mulVec, msdOfflineSol_p_eq, msdOfflineSol_k_eq, hPinv_eq,
      hT₂]
    have hd_zero :
        msdPlant.A *ᵥ msdZ1 + msdPlant.B *ᵥ (msdK *ᵥ msdZ1) - msdZ2 = 0 := by
      ext i; fin_cases i <;>
        simp [msdPlant, msdK, msdZ1, msdZ2, mulVec, dotProduct, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.isValue] <;> norm_num
    rw [hd_zero, smul_zero, add_zero]
    simp only [msdPlant, msdP, msdPinv, msdK, msdZ1, zero_mulVec,
      Matrix.add_mulVec, dotProduct, mulVec, Matrix.mul_apply, Fintype.sum_sigma,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Pi.add_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    norm_num
    exact msd_inclusion_step1_quad (u₁ 0) (u₁ 1) (u₂ ⟨0, 0⟩) (u₂ ⟨1, 0⟩) (u₃ 0) u₄
      (u₅ 0) (u₅ 1) (u₆ ⟨0, 0⟩) (u₆ ⟨1, 0⟩)

private lemma msd_tightening_step0 (i : Fin 6) :
    (msdPlant.F *ᵥ msdInitialState + msdPlant.G *ᵥ (msdOfflineSol.K *ᵥ msdInitialState)) i +
      (1 / 10 : ℝ) * stateInputTightening msdPlant msdOfflineSol.P msdOfflineSol.K i ≤ 1 := by
  have hP : msdOfflineSol.P.PosDef := msd_isOfflineFeasible.p_posDef
  have hmem :
      ∀ x ∈ tubeEllipsoid msdOfflineSol.P msdInitialState (1 / 10),
        (x, tubeControlLaw msdOfflineSol.K msdInitialState
          (msdOfflineSol.K *ᵥ msdInitialState) x) ∈ msdPlant.constraintPolytope := by
    intro x hx
    rw [msdOfflineSol_p_eq, mem_tubeEllipsoid_iff] at hx
    simp only [msdP, msdInitialState, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Pi.sub_apply] at hx
    norm_num at hx
    have hx_quad : 2 * (x 0 - 3 / 4) ^ 2 + 4 * (x 0 - 3 / 4) * x 1 + 4 * x 1 ^ 2 ≤ 1 / 100 := by
      linarith [show (x 0 - 3 / 4) * (2 * (x 0 - 3 / 4) + 2 * x 1) +
        x 1 * (2 * (x 0 - 3 / 4) + 4 * x 1) =
        2 * (x 0 - 3 / 4) ^ 2 + 4 * (x 0 - 3 / 4) * x 1 + 4 * x 1 ^ 2 by ring]
    have hd0 : (x 0 - 3 / 4) ^ 2 ≤ 1 / 100 := by
      nlinarith [sq_nonneg ((x 0 - 3 / 4) + 2 * x 1)]
    have hd1 : (x 1) ^ 2 ≤ 1 / 200 := by
      nlinarith [sq_nonneg ((x 0 - 3 / 4) + x 1)]
    have hx0_abs : |x 0 - 3 / 4| ≤ 1 / 5 := by
      have h : |x 0 - 3 / 4| ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      have habs := sq_le_sq.mp h
      rwa [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at habs
    have hx1_abs : |x 1| ≤ 1 / 5 := by
      have h : |x 1| ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      have habs := sq_le_sq.mp h
      rwa [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at habs
    rw [msdPlant.mem_constraintPolytope_iff]
    intro j
    rw [tubeControlLaw_def, msdOfflineSol_k_eq]
    fin_cases j <;>
    · simp only [msdPlant, msdF, msdG, msdK, msdInitialState, mulVec, dotProduct,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Pi.add_apply,
        Pi.sub_apply]
      norm_num
      linarith [abs_le.mp hx0_abs, abs_le.mp hx1_abs]
  exact (mem_constraintPolytope_iff_tightening msdPlant hP msdOfflineSol.K
    msdInitialState (msdOfflineSol.K *ᵥ msdInitialState) (by norm_num)).mp hmem i

private lemma msd_tightening_step1 (i : Fin 6) :
    (msdPlant.F *ᵥ msdZ1 + msdPlant.G *ᵥ (msdOfflineSol.K *ᵥ msdZ1)) i +
      (1 / 4 : ℝ) * stateInputTightening msdPlant msdOfflineSol.P msdOfflineSol.K i ≤ 1 := by
  have hP : msdOfflineSol.P.PosDef := msd_isOfflineFeasible.p_posDef
  have hmem :
      ∀ x ∈ tubeEllipsoid msdOfflineSol.P msdZ1 (1 / 4),
        (x, tubeControlLaw msdOfflineSol.K msdZ1 (msdOfflineSol.K *ᵥ msdZ1) x) ∈
          msdPlant.constraintPolytope := by
    intro x hx
    rw [msdOfflineSol_p_eq, mem_tubeEllipsoid_iff] at hx
    simp only [msdP, msdZ1, mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Pi.sub_apply] at hx
    norm_num at hx
    set d0 := x 0 - 3 / 4
    set d1 := x 1 + 81 / 200
    have hd_quad : 2 * d0 ^ 2 + 4 * d0 * d1 + 4 * d1 ^ 2 ≤ 1 / 16 := by
      linarith [show d0 * (2 * d0 + 2 * d1) + d1 * (2 * d0 + 4 * d1) =
        2 * d0 ^ 2 + 4 * d0 * d1 + 4 * d1 ^ 2 by ring]
    have hd0 : d0 ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (d0 + 2 * d1)]
    have hd1 : d1 ^ 2 ≤ 1 / 32 := by nlinarith [sq_nonneg (d0 + d1)]
    have hku : (d0 + 3 * d1) ^ 2 ≤ 5 / 32 := by nlinarith [sq_nonneg (2 * d0 + d1)]
    have hd0_abs : |d0| ≤ 1 / 4 := by
      have h : |d0| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      have habs := sq_le_sq.mp h
      rwa [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at habs
    have hd1_abs : |d1| ≤ 1 / 5 := by
      have h : |d1| ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      have habs := sq_le_sq.mp h
      rwa [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)] at habs
    have hku_abs : |d0 + 3 * d1| ≤ 2 / 5 := by
      have h : |d0 + 3 * d1| ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by rw [sq_abs]; linarith
      have habs := sq_le_sq.mp h
      rwa [abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)] at habs
    have h0 : x 0 = d0 + 3 / 4 := by simp [d0]
    have h1 : x 1 = d1 - 81 / 200 := by simp [d1]
    rw [msdPlant.mem_constraintPolytope_iff, tubeControlLaw_def, msdOfflineSol_k_eq]
    intro j
    fin_cases j <;>
    · simp only [msdPlant, msdF, msdG, msdK, msdZ1, mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.isValue, Matrix.of_apply, Pi.add_apply, Pi.sub_apply, h0, h1]
      norm_num
      linarith [abs_le.mp hd0_abs, abs_le.mp hd1_abs, abs_le.mp hku_abs]
  exact (mem_constraintPolytope_iff_tightening msdPlant hP msdOfflineSol.K
    msdZ1 (msdOfflineSol.K *ᵥ msdZ1) (by norm_num)).mp hmem i

/-- Explicit 2-step homothetic tube steering `msdInitialState = (3/4, 0) ∉ \mathcal{X}_T` into
`\mathcal{X}_T` (`msdInitialState ∈ feasibleInitialSet msdPlant ... 2`). -/
theorem msdInitialState_mem_feasibleInitialSet :
    msdInitialState ∈
      feasibleInitialSet msdPlant msdOfflineSol.P msdL msdOfflineSol.K msdPC 2 := by
  have hP : msdOfflineSol.P.PosDef := msd_isOfflineFeasible.p_posDef
  obtain ⟨τ₁T, hτ₁T_pos, hTermCons⟩ :=
    (subset_baseEllipsoid_iff_termConsLMI hP msdZ2 (by norm_num)).mp msd_z2_tube_subset
  obtain ⟨γT, τ₂T, hγT_pos, hτ₂T_pos, hTermCost⟩ :=
    exists_termCostLMI_of_posDef hP msdPC_posDef msdZ2 (α := 7 / 20) (by norm_num)
  obtain ⟨γ₀, τ₄₀, hγ₀, hτ₄₀, hStage0⟩ :=
    exists_stageCostLMI_of_posDef msdPlant hP msdOfflineSol.K msdInitialState
      (α := 1 / 10) (by norm_num)
  obtain ⟨γ₁, τ₄₁, hγ₁, hτ₄₁, hStage1⟩ :=
    exists_stageCostLMI_of_posDef msdPlant hP msdOfflineSol.K msdZ1
      (α := 1 / 4) (by norm_num)
  let R : OnlineSolution (Fin 2) (Fin 1) 2 2 :=
    { z := fun l ↦ if l.val = 0 then msdInitialState else if l.val = 1 then msdZ1 else msdZ2
      α := fun l ↦ if l.val = 0 then 1 / 10 else if l.val = 1 then 1 / 4 else 7 / 20
      v := fun l ↦ if l.val = 0 then msdOfflineSol.K *ᵥ msdInitialState
        else msdOfflineSol.K *ᵥ msdZ1
      τ₁ := fun l ↦ if l.val = 0 then 3 / 20 else 21 / 100
      τ₂ := fun l _ ↦ if l.val = 0 then 14 else 15
      τ₃ := fun l ↦ if l.val = 0 then 1 / 20 else 7 / 100
      τ₄ := fun l ↦ if l.val = 0 then τ₄₀ else τ₄₁
      γ := fun l ↦ if l.val = 0 then γ₀ else γ₁
      τ₁T := τ₁T
      τ₂T := τ₂T
      γT := γT }
  refine ⟨R, ?_⟩
  rw [isOnlineFeasible_def]
  refine ⟨hτ₁T_pos, hτ₂T_pos, hγT_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l; fin_cases l <;> norm_num [R]
  · intro l; fin_cases l
    · exact ⟨by norm_num [R], fun _ ↦ by norm_num [R], by norm_num [R],
        by simpa [R] using hτ₄₀, by simpa [R] using hγ₀⟩
    · exact ⟨by norm_num [R], fun _ ↦ by norm_num [R], by norm_num [R],
        by simpa [R] using hτ₄₁, by simpa [R] using hγ₁⟩
  · rw [initCondConstraint_iff_mem_tubeEllipsoid msd_cholesky, mem_tubeEllipsoid_iff]
    · simp [R]
    · norm_num [R]
  · intro l i; fin_cases l
    · simpa [R] using msd_tightening_step0 i
    · simpa [R] using msd_tightening_step1 i
  · simpa [R] using hTermCons
  · simpa [R] using hTermCost
  · intro l; fin_cases l
    · simpa [R] using msd_inclusion_step0
    · simpa [R] using msd_inclusion_step1
  · intro l; fin_cases l
    · simpa [R] using hStage0
    · simpa [R] using hStage1

/-- **Joint Intended-Domain Non-Vacuity Theorem**:
On the non-degenerate 2-state, 2-uncertainty-channel discrete-time mass-spring-damper LFT system
`msdPlant` (Section 5.1, `\eqref{eq:MSD_Dyn}`), all hypotheses of the offline design
`\eqref{eq:OfflineOpt}`, terminal cost design Proposition 5 (`\eqref{eq:P_Cdesign}`), online
optimization `\eqref{eq:OnlOptiProb}` for horizon `N = 2` at an initial state `x₀ ∉ \mathcal{X}_T`,
Theorem 1 (`\label{Th:RecFeasStab}`), and Proposition 6 (`\label{Prop:Stability}`) are **jointly
satisfied** and yield all closed-loop infinite-horizon cost, recursive feasibility, Regional ISpS,
finite-time terminal-set entry, and exponential convergence conclusions. -/
theorem msd_joint_nonvacuity :
    ∃ (solver : (Fin 2 → ℝ) → OnlineSolution (Fin 2) (Fin 1) 2 2),
      IsSoundOnlineSolver msdPlant msdOfflineSol.P msdL msdOfflineSol.K msdPC 2 solver ∧
      msdInitialState ∈
        feasibleInitialSet msdPlant msdOfflineSol.P msdL msdOfflineSol.K msdPC 2 ∧
      (∀ (x : ℕ → Fin 2 → ℝ) (u : ℕ → Fin 1 → ℝ)
          (Δ : ℕ → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ),
        (∀ l, Δ l ∈ msdPlant.deltaSet) →
        (∀ l, u l = msdOfflineSol.K *ᵥ x l) →
        (∀ l, x (l + 1) = msdPlant.closedLoopStep (Δ l) (x l) (u l) 0) →
        ∀ k : ℕ,
          Summable (fun l : ℕ ↦
            x (k + l) ⬝ᵥ msdPlant.Qx *ᵥ x (k + l) + u (k + l) ⬝ᵥ msdPlant.Qu *ᵥ u (k + l)) ∧
          (∑' l : ℕ,
            (x (k + l) ⬝ᵥ msdPlant.Qx *ᵥ x (k + l) + u (k + l) ⬝ᵥ msdPlant.Qu *ᵥ u (k + l))) ≤
            x k ⬝ᵥ msdPC *ᵥ x k) ∧
      (∀ (Δ : ℕ → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) (w : ℕ → Fin 1 → ℝ),
        (∀ k, Δ k ∈ msdPlant.deltaSet) →
        (∀ k, w k ∈ msdPlant.disturbanceSet) →
        ∀ k : ℕ,
          etmpcRollout msdPlant msdOfflineSol.K solver msdInitialState Δ w k ∈
            feasibleInitialSet msdPlant msdOfflineSol.P msdL msdOfflineSol.K msdPC 2 ∧
          (etmpcRollout msdPlant msdOfflineSol.K solver msdInitialState Δ w k,
            etmpcControl msdOfflineSol.K solver
              (etmpcRollout msdPlant msdOfflineSol.K solver msdInitialState Δ w k)) ∈
            msdPlant.constraintPolytope) ∧
      (∀ (Δ : ℕ → Matrix (Σ _ : Fin 2, Fin 1) (Σ _ : Fin 2, Fin 1) ℝ) (w : ℕ → Fin 1 → ℝ)
          (t₁ t₂ : ℕ),
        (∀ k, Δ k ∈ msdPlant.deltaSet) →
        (∀ k, w k ∈ msdPlant.disturbanceSet) →
        (∀ k ≥ t₂, w k = 0) →
        (∀ k ≥ t₁ + 2,
          switchingRollout msdPlant msdOfflineSol.K solver t₁ msdInitialState Δ w k ∈
            baseEllipsoid msdOfflineSol.P) ∧
        Tendsto (switchingRollout msdPlant msdOfflineSol.K solver t₁ msdInitialState Δ w)
          atTop (𝓝 0)) := by
  obtain ⟨solver, hSolver⟩ :=
    exists_soundOnlineSolver msdPlant msdOfflineSol.P msdL msdOfflineSol.K msdPC 2
  have hThm1 :=
    theorem_1_recursiveFeasibility_and_isps msdPlant isCompact_msdConstraintPolytope.1
      msd_isOfflineFeasible msd_cholesky msdPC_posDef 2 hSolver
  refine ⟨solver, hSolver, msdInitialState_mem_feasibleInitialSet, ?_, ?_, ?_⟩
  · intro x u Δ hΔ hu hdyn k
    have hpc :=
      proposition_5_pcDesign msdPlant msdOfflineSol.K
        (Matrix.nonneg_iff_posSemidef.mpr msdPC_posDef.posSemidef)
        (fun _ ↦ zero_le_one) msd_pcDesign x Δ (fun _ ↦ 0) hΔ
        (fun l ↦ by rw [hdyn l, hu l]) k (fun _ _ ↦ rfl)
    simpa only [← hu] using hpc
  · intro Δ w hΔ hw k
    have hk :=
      hThm1.2.2.2.1 msdInitialState msdInitialState_mem_feasibleInitialSet Δ w hΔ hw k
    exact ⟨hk.1, hk.2.2⟩
  · intro Δ w t₁ t₂ hΔ hw hw0
    have hProp6 :=
      proposition_6_stability msdPlant msd_isOfflineFeasible msd_cholesky msdPC_posDef hSolver
        msdInitialState_mem_feasibleInitialSet t₁ hΔ hw
    exact ⟨hProp6.2.2.1, (hProp6.2.2.2.2 t₂ hw0).2.2⟩

end MSDBenchmark

end Papers.arxiv_2204_02134
