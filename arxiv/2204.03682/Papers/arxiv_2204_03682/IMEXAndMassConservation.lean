module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Nakao, Jiajie Chen, Jingmei Qiu, "An
   Eulerian-Lagrangian Runge-Kutta finite volume (EL-RK-FV) method for solving convection and
   convection-diffusion equations", arXiv:2204.03682v1, https://arxiv.org/abs/2204.03682v1, DOI:
   https://doi.org/10.1016/j.jcp.2022.111589. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03682.Tableaus
public import Papers.arxiv_2204_03682.SSPRK3And2DSplitting

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# IMEX Algorithm 5, Sub-Space-Time Regions, Mass Conservation, and IMEX(2,2,2)

Formalization of Sections 3.2, 3.3, and Appendix D of Nakao–Chen–Qiu
(`ELRKFV_paper.tex:500-634, 1864-1901`):

1. **Sub-space-time regions and Algorithm 5 linear systems** (`ELRKFV_paper.tex:538-611`,
   Figs. `spacetime1`, `spacetime2`): `subSpaceTimeTraceline`, `subTracebackFace`, periodic
   traceback cell length, `alg5ImplicitOp` positive definiteness (`PosDef`) and unique solvability
   for every Appendix C tableau (`appendixC_implicit_diag_nonneg`), general `\eqref{IMEXsubstage}`
   implicit stage right-hand side `alg5SubstageRHS`, unique stage solvability, and total-mass
   invariance.
2. **Proposition 1 (Mass conservation)** (`ELRKFV_paper.tex:617-633`):
   continuous semi-discrete mass conservation (`prop1_continuous_mass_conservation`,
   `prop1_continuous_mass_conservation_pureConvection`) and fully discrete Algorithm 5 conservation
   for arbitrary `IMEXButcherTableau s` (`alg5InitCellIntegral`, `alg5DiffusiveStage`,
   `prop1_discrete_alg5_mass_conservation`, `prop1_discrete_alg5_cellAvg_mass_conservation`),
   with non-vacuity witnesses on non-constant periodic fields and nonuniform traceback grids.
3. **Appendix D `IMEX(2,2,2)` walkthrough and Step 2 source note**
   (`ELRKFV_paper.tex:1864-1901`, Fig. `IMEX222`): Step 1c and Step 2 linear systems, equivalence to
   `\eqref{IMEXsubstage}` and `\eqref{IMEX}` for `ars222Tableau`, unique solvability, and formal
   disproof of the printed Step 2 `\hat{K}_1` typo (`not_imex222_step2_printed_eq_corrected`,
   `imex222_step2_printed_ne_corrected_witness`).

## Formalization notes

- `ELRKFV_paper.tex:1898` (Appendix D, Step 2): the printed equation writes
  `(1 - γ) Δt \hat{K}_1` instead of `(1 - γ) Δt K_1`. We formalize the corrected formula
  `imex222Step2CorrectedRHS`, prove equivalence to `alg5FinalUpdate ars222Tableau`, and disprove
  equality with `imex222Step2PrintedRHS` (`not_imex222_step2_printed_eq_corrected`,
  `imex222_step2_printed_ne_corrected_witness`).
-/

public section

namespace Papers.arxiv_2204_03682

open MeasureTheory Filter Set
open NumericalAnalysis NumericalAnalysis.FiniteVolume
open scoped Matrix

/-! ### 1. Sub-Space-Time Regions and Algorithm 5 Linear Systems -/

section SubSpaceTimeAndAlg5

/-- Sub-space-time characteristic traceline on `${}_μΩ_j` tracing back from `(x, tn + cμ * dt)`
with speed `ν` (`ELRKFV_paper.tex:538-555`, Figs. `spacetime1`, `spacetime2`). -/
def subSpaceTimeTraceline (x ν tn cμ dt t : ℝ) : ℝ :=
  charTraceline x ν tn (cμ * dt) t

lemma subSpaceTimeTraceline_def (x ν tn cμ dt t : ℝ) :
    subSpaceTimeTraceline x ν tn cμ dt t = charTraceline x ν tn (cμ * dt) t := by rfl

@[simp, grind =] lemma subSpaceTimeTraceline_apply (x ν tn cμ dt t : ℝ) :
    subSpaceTimeTraceline x ν tn cμ dt t = x - ν * (cμ * dt) + ν * (t - tn) := by
  rw [subSpaceTimeTraceline_def, charTraceline_apply, tracebackFace_apply]

/-- Sub-space-time traceback foot `${}_μx^* = x - ν * (c_μ * Δt)` at time `t^n`. -/
def subTracebackFace (x ν cμ dt : ℝ) : ℝ := tracebackFace x ν (cμ * dt)

lemma subTracebackFace_def (x ν cμ dt : ℝ) :
    subTracebackFace x ν cμ dt = tracebackFace x ν (cμ * dt) := by rfl

@[simp, grind =] lemma subTracebackFace_apply (x ν cμ dt : ℝ) :
    subTracebackFace x ν cμ dt = x - ν * (cμ * dt) := by
  rw [subTracebackFace_def, tracebackFace_apply]

/-- At `t = tn`, `subSpaceTimeTraceline` hits `subTracebackFace x ν cμ dt`. -/
theorem subSpaceTimeTraceline_left (x ν tn cμ dt : ℝ) :
    subSpaceTimeTraceline x ν tn cμ dt tn = subTracebackFace x ν cμ dt :=
  charTraceline_left x ν tn (cμ * dt)

/-- At `t = tn + cμ * dt`, `subSpaceTimeTraceline` returns to the uniform grid face `x`. -/
theorem subSpaceTimeTraceline_right (x ν tn cμ dt : ℝ) :
    subSpaceTimeTraceline x ν tn cμ dt (tn + cμ * dt) = x :=
  charTraceline_right x ν tn (cμ * dt)

/-- Constant velocity `ν` along `subSpaceTimeTraceline`. -/
theorem hasDerivAt_subSpaceTimeTraceline (x ν tn cμ dt t : ℝ) :
    HasDerivAt (subSpaceTimeTraceline x ν tn cμ dt) ν t :=
  hasDerivAt_charTraceline x ν tn (cμ * dt) t

/-- Periodic total length of sub-space-time traceback cells at `t^n` equals `N * Δx`. -/
theorem sum_subTracebackWidth_periodic (a dx cμ dt : ℝ) {ν : ℤ → ℝ} {N : ℕ}
    (hν : ∀ j : ℤ, ν (j + (N : ℤ)) = ν j) :
    ∑ j ∈ Finset.Icc 1 (N : ℤ), tracebackWidth
        (subTracebackFace (gridFace a dx (j - 1)) (ν (j - 1)) cμ dt)
        (subTracebackFace (gridFace a dx j) (ν j) cμ dt) = (N : ℝ) * dx := by
  simpa only [subTracebackFace_def] using sum_tracebackWidth_periodic a dx (cμ * dt) hν

/-- Algorithm 5 implicit linear-system matrix `I - (a_{μμ} * ε * Δt / Δx²) • D₄`
(`ELRKFV_paper.tex:600`). -/
noncomputable def alg5ImplicitOp {N : ℕ} (aμμ ε dt dx : ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  (1 : Matrix (ZMod N) (ZMod N) ℝ) - (aμμ * ε * dt / dx ^ 2) • fivePointLaplacianMatrix N

lemma alg5ImplicitOp_def {N : ℕ} (aμμ ε dt dx : ℝ) :
    alg5ImplicitOp (N := N) aμμ ε dt dx =
      (1 : Matrix (ZMod N) (ZMod N) ℝ) -
        (aμμ * ε * dt / dx ^ 2) • fivePointLaplacianMatrix N := by rfl

@[simp, grind =] lemma alg5ImplicitOp_apply {N : ℕ} (aμμ ε dt dx : ℝ) (i k : ZMod N) :
    alg5ImplicitOp aμμ ε dt dx i k =
      (if i = k then (1 : ℝ) else 0) -
        (aμμ * ε * dt / dx ^ 2) * fivePointLaplacianMatrix N i k := by
  simp only [alg5ImplicitOp_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul]

/-- Positive definiteness of `alg5ImplicitOp` when `[NeZero N]`, `0 ≤ aμμ`, `0 ≤ ε`, `0 ≤ dt`. -/
theorem alg5ImplicitOp_posDef {N : ℕ} [NeZero N] {aμμ ε dt : ℝ} (ha : 0 ≤ aμμ)
    (hε : 0 ≤ ε) (hdt : 0 ≤ dt) (dx : ℝ) :
    (alg5ImplicitOp (N := N) aμμ ε dt dx).PosDef := by
  rw [alg5ImplicitOp_def]
  exact posDef_one_sub_smul_fivePointLaplacianMatrix (N := N) (by positivity)

/-- Unique solvability of the Algorithm 5 implicit linear system `alg5ImplicitOp *ᵥ U = rhs`
for `[NeZero N]`, `0 ≤ aμμ`, `0 ≤ ε`, `0 ≤ dt`. -/
theorem alg5ImplicitOp_existsUnique {N : ℕ} [NeZero N] {aμμ ε dt : ℝ} (ha : 0 ≤ aμμ)
    (hε : 0 ≤ ε) (hdt : 0 ≤ dt) (dx : ℝ) (rhs : ZMod N → ℝ) :
    ∃! U : ZMod N → ℝ, alg5ImplicitOp aμμ ε dt dx *ᵥ U = rhs := by
  simp_rw [alg5ImplicitOp_def]
  exact existsUnique_one_sub_smul_fivePointLaplacianMatrix_mulVec (by positivity) rhs

/-- Nonnegativity of all implicit diagonal entries `a_{ii}` across all seven Appendix C IMEX
tableaus (`IMEX(1,1,1)`, `IMEX(1,2,2)`, `IMEX(2,2,2)`, `IMEX(2,3,3)`, `IMEX(2,3,2)`,
`IMEX(3,4,3)`, `IMEX(4,4,3)`). -/
theorem appendixC_implicit_diag_nonneg :
    (∀ i : Fin 2, 0 ≤ ars111Tableau.implicit.matrix i i) ∧
      (∀ i : Fin 2, 0 ≤ ars122Tableau.implicit.matrix i i) ∧
      (∀ i : Fin 3, 0 ≤ ars222Tableau.implicit.matrix i i) ∧
      (∀ i : Fin 3, 0 ≤ ars233Tableau.implicit.matrix i i) ∧
      (∀ i : Fin 3, 0 ≤ ars232Tableau.implicit.matrix i i) ∧
      (∀ i : Fin 4, 0 ≤ ars343ExactTableau.implicit.matrix i i) ∧
      (∀ i : Fin 5, 0 ≤ ars443Tableau.implicit.matrix i i) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · change 0 ≤ ars111Tableau.implicit.matrix 0 0; rw [ars111Tableau_implicit_matrix_zero_zero]
    · change 0 ≤ ars111Tableau.implicit.matrix 1 1
      rw [ars111Tableau_implicit_matrix_one_one]; norm_num
  · fin_cases i <;> simp [ars122Tableau_implicit_matrix_apply]
  · fin_cases i
    · change 0 ≤ ars222Tableau.implicit.matrix 0 0; rw [ars222Tableau_implicit_matrix_zero_zero]
    · change 0 ≤ ars222Tableau.implicit.matrix 1 1
      rw [ars222Tableau_implicit_matrix_one_one]; exact dirk2Nu_pos.le
    · change 0 ≤ ars222Tableau.implicit.matrix 2 2
      rw [ars222Tableau_implicit_matrix_two_two]; exact dirk2Nu_pos.le
  · fin_cases i <;> simp [ars233Tableau_implicit_matrix_apply, ars233Gamma_pos.le]
  · fin_cases i <;> simp [ars232Tableau_implicit_matrix_apply, dirk2Nu_pos.le]
  · fin_cases i <;> simp [dirk3Nu_pos.le]
  · cases i using Fin.cases with
    | zero => rw [ars443Tableau_implicit_col_zero]
    | succ k => rw [ars443Tableau_implicit_diag_succ]; norm_num

/-- Total-mass invariance of multiplying by `(1 - α • D₄)` on `ZMod N`. -/
theorem sum_one_sub_smul_fivePointLaplacianMatrix_mulVec {N : ℕ} [NeZero N] (α : ℝ)
    (U : ZMod N → ℝ) :
    ∑ j : ZMod N, (((1 : Matrix (ZMod N) (ZMod N) ℝ) - α • fivePointLaplacianMatrix N) *ᵥ U) j =
      ∑ j : ZMod N, U j := by
  have hD : fivePointLaplacianMatrix N *ᵥ U = fivePointCellLaplacianZMod 1 U := by
    simpa only [one_pow, inv_one, one_smul] using fivePointLaplacianMatrix_mulVec_eq (1 : ℝ) U
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hD,
    sum_fivePointCellLaplacianZMod_eq_zero, mul_zero, sub_zero]

/-- Total-mass invariance of multiplying by `alg5ImplicitOp aμμ ε dt dx` on `ZMod N`. -/
theorem sum_alg5ImplicitOp_mulVec {N : ℕ} [NeZero N] (aμμ ε dt dx : ℝ) (U : ZMod N → ℝ) :
    ∑ j : ZMod N, (alg5ImplicitOp aμμ ε dt dx *ᵥ U) j = ∑ j : ZMod N, U j := by
  rw [alg5ImplicitOp_def]
  exact sum_one_sub_smul_fivePointLaplacianMatrix_mulVec (aμμ * ε * dt / dx ^ 2) U

/-- Any implicit stage solution `(1 - α • D₄) *ᵥ U_stage = U_rhs` preserves total mass. -/
theorem alg5_implicit_stage_sum_eq {N : ℕ} [NeZero N] {α : ℝ} {U_stage U_rhs : ZMod N → ℝ}
    (h : ((1 : Matrix (ZMod N) (ZMod N) ℝ) - α • fivePointLaplacianMatrix N) *ᵥ U_stage =
      U_rhs) :
    ∑ j : ZMod N, U_stage j = ∑ j : ZMod N, U_rhs j := by
  rw [← sum_one_sub_smul_fivePointLaplacianMatrix_mulVec α U_stage, h]

/-- Right-hand side of Algorithm 5 Step 1.iii (`ELRKFV_paper.tex:600`) at stage `μ : Fin s`:
`{}_μU^n + Δt ∑_{ν < μ} a_{μν} ({}_μK_ν) + Δt ∑_{ν < μ} â_{μν} ({}_μK̂_ν) + a_{μμ} Δt g^{(μ)}`.
Note: in PaperLib's padded 0-based `IMEXButcherTableau s` encoding of ARS tables, stage
index `μ` corresponds to row `μ + 1` of the explicit table, so the explicit stages already
computed before solving for `{}_μU^{(μ)}` are strictly `ν < μ` (`0, ..., μ - 1`, corresponding
to paper stages `1, ..., μ`, with `T.explicit.matrix μ μ = 0` when `T.IsDIRKExplicit`). -/
def alg5SubstageRHS {N s : ℕ} (T : IMEXButcherTableau s) (μ : Fin s) (dt : ℝ)
    (UnSub : ZMod N → ℝ) (KSub KhatSub : Fin s → ZMod N → ℝ) (gVec : ZMod N → ℝ) :
    ZMod N → ℝ :=
  UnSub +
    dt • ∑ ν ∈ Finset.univ.filter (fun ν : Fin s ↦ ν < μ), T.implicit.matrix μ ν • KSub ν +
    dt • ∑ ν ∈ Finset.univ.filter (fun ν : Fin s ↦ ν < μ), T.explicit.matrix μ ν • KhatSub ν +
    (T.implicit.matrix μ μ * dt) • gVec

lemma alg5SubstageRHS_def {N s : ℕ} (T : IMEXButcherTableau s) (μ : Fin s) (dt : ℝ)
    (UnSub : ZMod N → ℝ) (KSub KhatSub : Fin s → ZMod N → ℝ) (gVec : ZMod N → ℝ) :
    alg5SubstageRHS T μ dt UnSub KSub KhatSub gVec =
      UnSub +
        dt • ∑ ν ∈ Finset.univ.filter (fun ν : Fin s ↦ ν < μ), T.implicit.matrix μ ν • KSub ν +
        dt • ∑ ν ∈ Finset.univ.filter (fun ν : Fin s ↦ ν < μ), T.explicit.matrix μ ν • KhatSub ν +
        (T.implicit.matrix μ μ * dt) • gVec := by rfl

/-- Unique solvability of the general Algorithm 5 substage linear system `(600)` for any
`T : IMEXButcherTableau s` with `0 ≤ T.implicit.matrix μ μ`, `0 ≤ ε`, `0 ≤ dt`, `[NeZero N]`. -/
theorem alg5_substage_existsUnique {N s : ℕ} [NeZero N] (T : IMEXButcherTableau s) (μ : Fin s)
    {ε dt : ℝ} (ha : 0 ≤ T.implicit.matrix μ μ) (hε : 0 ≤ ε) (hdt : 0 ≤ dt) (dx : ℝ)
    (UnSub : ZMod N → ℝ) (KSub KhatSub : Fin s → ZMod N → ℝ) (gVec : ZMod N → ℝ) :
    ∃! Uμ : ZMod N → ℝ,
      alg5ImplicitOp (T.implicit.matrix μ μ) ε dt dx *ᵥ Uμ =
        alg5SubstageRHS T μ dt UnSub KSub KhatSub gVec :=
  alg5ImplicitOp_existsUnique ha hε hdt dx _

/-- Mass invariance at Algorithm 5 substage `μ` when `gVec = 0` and earlier substage operators
(`ν < μ`) preserve zero total sum. -/
theorem alg5_substage_mass_conservation {N s : ℕ} [NeZero N] (T : IMEXButcherTableau s)
    (μ : Fin s) (ε dt dx : ℝ) (UnSub Uμ : ZMod N → ℝ) (KSub KhatSub : Fin s → ZMod N → ℝ)
    (hK : ∀ ν < μ, ∑ j : ZMod N, KSub ν j = 0)
    (hKhat : ∀ ν < μ, ∑ j : ZMod N, KhatSub ν j = 0)
    (hsolve : alg5ImplicitOp (T.implicit.matrix μ μ) ε dt dx *ᵥ Uμ =
      alg5SubstageRHS T μ dt UnSub KSub KhatSub 0) :
    ∑ j : ZMod N, Uμ j = ∑ j : ZMod N, UnSub j := by
  rw [← sum_alg5ImplicitOp_mulVec (T.implicit.matrix μ μ) ε dt dx Uμ, hsolve,
    alg5SubstageRHS_def, smul_zero, add_zero]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have h1' : ∑ x : ZMod N, ∑ i ∈ Finset.univ.filter (fun ν : Fin s ↦ ν < μ),
      T.implicit.matrix μ i * KSub i x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rw [← Finset.mul_sum, hK ν (Finset.mem_filter.mp hν).2, mul_zero]
  have h2' : ∑ x : ZMod N, ∑ i ∈ Finset.univ.filter (fun ν : Fin s ↦ ν < μ),
      T.explicit.matrix μ i * KhatSub i x = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ν hν ↦ ?_
    rw [← Finset.mul_sum, hKhat ν (Finset.mem_filter.mp hν).2, mul_zero]
  rw [h1', h2', mul_zero, add_zero, add_zero]

end SubSpaceTimeAndAlg5

/-! ### 2. Proposition 1: Continuous and Discrete Mass Conservation (Section 3.3) -/

section Proposition1MassConservation

private lemma sum_Icc_one_integral_adjacent (f : ℝ → ℝ) (b : ℤ → ℝ) (N : ℕ)
    (hf : ∀ j ∈ Finset.Icc 1 (N : ℤ), IntervalIntegrable f volume (b (j - 1)) (b j)) :
    IntervalIntegrable f volume (b 0) (b (N : ℤ)) ∧
      ∑ j ∈ Finset.Icc 1 (N : ℤ), ∫ x in b (j - 1)..b j, f x = ∫ x in b 0..b (N : ℤ), f x := by
  induction N with
  | zero => exact ⟨by simp, by simp⟩
  | succ m ih =>
    have hsub := ih fun j hj ↦ hf j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
      have := (Finset.mem_Icc.mp hj).2; omega⟩)
    have hl := hf ((m + 1 : ℕ) : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.cast_succ, show (m : ℤ) + 1 - 1 = (m : ℤ) by omega] at hl
    have hIcc : Finset.Icc 1 ((m + 1 : ℕ) : ℤ) = insert ((m : ℤ) + 1) (Finset.Icc 1 (m : ℤ)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), hsub.2,
      Nat.cast_succ, show (m : ℤ) + 1 - 1 = (m : ℤ) by omega]
    exact ⟨hsub.1.trans hl, (add_comm _ _).trans
      (intervalIntegral.integral_add_adjacent_intervals hsub.1 hl)⟩

/-- Integral conservation identities (`ELRKFV_paper.tex:625-626`) on cell `j` from
`\eqref{semidiscrete3}` (`g = 0`) and the spatial fundamental theorem of calculus. -/
theorem semidiscrete_integral_convDiff {u ux uxx : ℝ → ℝ → ℝ} {xL xR FL FR : ℝ → ℝ}
    {ε tn dt : ℝ} (hdt : 0 ≤ dt)
    (hcont : ContinuousOn (fun t ↦ ∫ x in xL t..xR t, u t x) (Icc tn (tn + dt)))
    (hsemi : ∀ t ∈ Ioo tn (tn + dt),
      HasDerivWithinAt (fun τ ↦ ∫ x in xL τ..xR τ, u τ x)
        (-((FR t - FL t) - ε * ∫ x in xL t..xR t, uxx t x)) (Ioi t) t)
    (hux_deriv : ∀ t ∈ Ioo tn (tn + dt), ∀ x ∈ uIcc (xL t) (xR t),
      HasDerivAt (fun ξ ↦ ux t ξ) (uxx t x) x)
    (huxx_int : ∀ t ∈ Ioo tn (tn + dt), IntervalIntegrable (uxx t) volume (xL t) (xR t))
    (hflux_int : IntervalIntegrable (fun t ↦ FR t - FL t) volume tn (tn + dt))
    (hux_int : IntervalIntegrable (fun t ↦ ux t (xR t) - ux t (xL t)) volume tn (tn + dt)) :
    (∫ x in xL (tn + dt)..xR (tn + dt), u (tn + dt) x = (∫ x in xL tn..xR tn, u tn x) -
      ∫ t in tn..(tn + dt), ((FR t - FL t) - ε * ∫ x in xL t..xR t, uxx t x)) ∧
    (∫ x in xL (tn + dt)..xR (tn + dt), u (tn + dt) x = (∫ x in xL tn..xR tn, u tn x) -
      ∫ t in tn..(tn + dt), ((FR t - FL t) - ε * (ux t (xR t) - ux t (xL t)))) := by
  let g1 : ℝ → ℝ := fun t ↦ (FR t - FL t) - ε * ∫ x in xL t..xR t, uxx t x
  let g2 : ℝ → ℝ := fun t ↦ (FR t - FL t) - ε * (ux t (xR t) - ux t (xL t))
  have hux_eq : ∀ t ∈ Ioo tn (tn + dt), g1 t = g2 t := fun t ht ↦ by
    simp only [g1, g2, intervalIntegral.integral_eq_sub_of_hasDerivAt (hux_deriv t ht)
      (huxx_int t ht)]
  have hderiv2 : ∀ t ∈ Ioo tn (tn + dt),
      HasDerivWithinAt (fun τ ↦ ∫ x in xL τ..xR τ, u τ x) (-g2 t) (Ioi t) t := fun t ht ↦
    (hsemi t ht).congr_deriv (by rw [← hux_eq t ht])
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (le_add_of_nonneg_right hdt) hcont hderiv2 (hflux_int.sub (hux_int.const_mul ε)).neg
  rw [intervalIntegral.integral_neg] at hftc2
  have heq2 : ∫ x in xL (tn + dt)..xR (tn + dt), u (tn + dt) x =
      (∫ x in xL tn..xR tn, u tn x) - ∫ t in tn..(tn + dt), g2 t := by linarith
  have hae : ∀ᵐ t ∂volume, t ∈ uIoc tn (tn + dt) → g1 t = g2 t := by
    filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬t ≠ tn + dt} = 0)] with t hne ht
    rw [uIoc_of_le (le_add_of_nonneg_right hdt)] at ht
    exact hux_eq t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  exact ⟨(intervalIntegral.integral_congr_ae hae) ▸ heq2, heq2⟩

/-- Proposition 1 (`ELRKFV_paper.tex:617-633`, continuous semi-discrete mass conservation):
when `g = 0`, spatial numerical fluxes `Fhat` and derivative traces `ux` are periodic, and
`u(·, tn)` is `(b - a)`-periodic, summing `\eqref{semidiscrete3}` over `j = 1, ..., N` gives
`∫ x in a..b, u (tn + dt) x = ∫ x in a..b, u tn x`. -/
theorem prop1_continuous_mass_conservation {N : ℕ} [NeZero N] {a b ε tn dt : ℝ} (hdt : 0 ≤ dt)
    {ν : ℤ → ℝ} (hν : ∀ j : ℤ, ν (j + (N : ℤ)) = ν j)
    {Fhat : ℤ → ℝ → ℝ}
    (hFhat_per : ∀ j : ℤ, ∀ t ∈ Icc tn (tn + dt), Fhat (j + (N : ℤ)) t = Fhat j t)
    {u ux uxx : ℝ → ℝ → ℝ} (hu_per : Function.Periodic (u tn) (b - a))
    (hux_per : ∀ t ∈ Icc tn (tn + dt), Function.Periodic (ux t) (b - a))
    (hu_np1_int : ∀ j ∈ Finset.Icc 1 (N : ℤ), IntervalIntegrable (u (tn + dt)) volume
      (gridFace a (uniformMeshStep a b N) (j - 1)) (gridFace a (uniformMeshStep a b N) j))
    (hu_n_int : ∀ j ∈ Finset.Icc 1 (N : ℤ), IntervalIntegrable (u tn) volume
      (tracebackFace (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) dt)
      (tracebackFace (gridFace a (uniformMeshStep a b N) j) (ν j) dt))
    (hcont : ∀ j ∈ Finset.Icc 1 (N : ℤ), ContinuousOn (fun t ↦ ∫ x in
        charTraceline (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) tn dt t..
        charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt t, u t x)
      (Icc tn (tn + dt)))
    (hsemi : ∀ j ∈ Finset.Icc 1 (N : ℤ), ∀ t ∈ Ioo tn (tn + dt), HasDerivWithinAt (fun τ ↦ ∫ x in
        charTraceline (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) tn dt τ..
        charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt τ, u τ x)
      (-((Fhat j t - Fhat (j - 1) t) - ε * ∫ x in
        charTraceline (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) tn dt t..
        charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt t, uxx t x)) (Ioi t) t)
    (hux_deriv : ∀ j ∈ Finset.Icc 1 (N : ℤ), ∀ t ∈ Ioo tn (tn + dt), ∀ x ∈ uIcc
        (charTraceline (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) tn dt t)
        (charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt t),
      HasDerivAt (fun ξ ↦ ux t ξ) (uxx t x) x)
    (huxx_int : ∀ j ∈ Finset.Icc 1 (N : ℤ), ∀ t ∈ Ioo tn (tn + dt),
      IntervalIntegrable (uxx t) volume
        (charTraceline (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) tn dt t)
        (charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt t))
    (hFhat_int : ∀ j ∈ Finset.Icc 0 (N : ℤ), IntervalIntegrable (Fhat j) volume tn (tn + dt))
    (hux_trace_int : ∀ j ∈ Finset.Icc 0 (N : ℤ), IntervalIntegrable (fun t ↦
      ux t (charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt t))
      volume tn (tn + dt)) :
    ∫ x in a..b, u (tn + dt) x = ∫ x in a..b, u tn x := by
  let xTilde : ℤ → ℝ → ℝ :=
    fun j t ↦ charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt t
  let gCell : ℤ → ℝ → ℝ := fun j t ↦
    (Fhat j t - Fhat (j - 1) t) - ε * (ux t (xTilde j t) - ux t (xTilde (j - 1) t))
  have hN_ne : N ≠ 0 := NeZero.ne N
  have hN_pos : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hN_ne
  have hmem0 : ∀ {j : ℤ}, j ∈ Finset.Icc 1 (N : ℤ) →
      j ∈ Finset.Icc 0 (N : ℤ) ∧ j - 1 ∈ Finset.Icc 0 (N : ℤ) := fun hj ↦ by
    have h := Finset.mem_Icc.mp hj
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, h.2⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hg_int : ∀ j ∈ Finset.Icc 1 (N : ℤ), IntervalIntegrable (gCell j) volume tn (tn + dt) :=
    fun j hj ↦ ((hFhat_int j (hmem0 hj).1).sub (hFhat_int (j - 1) (hmem0 hj).2)).sub
      (((hux_trace_int j (hmem0 hj).1).sub (hux_trace_int (j - 1) (hmem0 hj).2)).const_mul ε)
  have hcell : ∀ j ∈ Finset.Icc 1 (N : ℤ),
      ∫ x in gridFace a (uniformMeshStep a b N) (j - 1)..gridFace a (uniformMeshStep a b N) j,
          u (tn + dt) x =
        (∫ x in tracebackFace (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) dt..
            tracebackFace (gridFace a (uniformMeshStep a b N) j) (ν j) dt, u tn x) -
          ∫ t in tn..(tn + dt), gCell j t := fun j hj ↦ by
    have h := (semidiscrete_integral_convDiff hdt (hcont j hj) (hsemi j hj) (hux_deriv j hj)
      (huxx_int j hj) ((hFhat_int j (hmem0 hj).1).sub (hFhat_int (j - 1) (hmem0 hj).2))
      ((hux_trace_int j (hmem0 hj).1).sub (hux_trace_int (j - 1) (hmem0 hj).2))).2
    simpa only [xTilde, charTraceline_right, charTraceline_left] using h
  have hsum_np1 : ∑ j ∈ Finset.Icc 1 (N : ℤ),
        ∫ x in gridFace a (uniformMeshStep a b N) (j - 1)..
          gridFace a (uniformMeshStep a b N) j, u (tn + dt) x = ∫ x in a..b, u (tn + dt) x := by
    have hadj := (sum_Icc_one_integral_adjacent (u (tn + dt))
      (gridFace a (uniformMeshStep a b N)) N hu_np1_int).2
    rwa [gridFace_zero, gridFace_nat_uniformMeshStep a b hN_ne] at hadj
  have hxTilde_per : ∀ t, xTilde (N : ℤ) t = xTilde 0 t + (b - a) := fun t ↦ by
    have hν0 : ν (N : ℤ) = ν 0 := by simpa using hν 0
    have hgridN : gridFace a (uniformMeshStep a b N) (N : ℤ) =
        gridFace a (uniformMeshStep a b N) 0 + (b - a) := by
      simpa using gridFace_add_period (a := a) (b := b) hN_ne 0
    simp only [xTilde, charTraceline_apply, tracebackFace_apply, hν0, hgridN]; ring
  have hsum_n : ∑ j ∈ Finset.Icc 1 (N : ℤ),
        ∫ x in tracebackFace (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) dt..
          tracebackFace (gridFace a (uniformMeshStep a b N) j) (ν j) dt, u tn x =
      ∫ x in a..b, u tn x := by
    let xStar : ℤ → ℝ := fun j ↦ tracebackFace (gridFace a (uniformMeshStep a b N) j) (ν j) dt
    have hadj := (sum_Icc_one_integral_adjacent (u tn) xStar N hu_n_int).2
    have hxStarN : xStar (N : ℤ) = xStar 0 + (b - a) := by
      simpa only [xStar, xTilde, charTraceline_left] using hxTilde_per tn
    rw [hadj, hxStarN, hu_per.intervalIntegral_add_eq (xStar 0) a, add_sub_cancel]
  have hsum_g : ∑ j ∈ Finset.Icc 1 (N : ℤ), ∫ t in tn..(tn + dt), gCell j t = 0 := by
    rw [← intervalIntegral.integral_finsetSum hg_int]
    have hae : ∀ᵐ t ∂volume, t ∈ uIoc tn (tn + dt) →
        ∑ j ∈ Finset.Icc 1 (N : ℤ), gCell j t = 0 := by
      filter_upwards with t ht
      have ht_icc : t ∈ Icc tn (tn + dt) :=
        (uIoc_subset_uIcc.trans (uIcc_of_le (le_add_of_nonneg_right hdt) ▸ Subset.rfl)) ht
      have hF_tel : ∑ j ∈ Finset.Icc 1 (N : ℤ), (Fhat j t - Fhat (j - 1) t) = 0 := by
        rw [sum_Icc_sub_pred_int (fun j ↦ Fhat j t) hN_pos, show (1 : ℤ) - 1 = 0 by rfl,
          show Fhat (N : ℤ) t = Fhat 0 t by simpa using hFhat_per 0 t ht_icc, sub_self]
      have hux_tel :
          ∑ j ∈ Finset.Icc 1 (N : ℤ), (ux t (xTilde j t) - ux t (xTilde (j - 1) t)) = 0 := by
        rw [sum_Icc_sub_pred_int (fun j ↦ ux t (xTilde j t)) hN_pos,
          show (1 : ℤ) - 1 = 0 by rfl, hxTilde_per t, (hux_per t ht_icc) (xTilde 0 t), sub_self]
      simp only [gCell, Finset.sum_sub_distrib, ← Finset.mul_sum, hF_tel, hux_tel, mul_zero,
        sub_zero]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_zero]
  have htotal := Finset.sum_congr rfl hcell
  rwa [Finset.sum_sub_distrib, hsum_np1, hsum_n, hsum_g, sub_zero] at htotal

/-- Pure-convection (`ε = 0`) corollary of `prop1_continuous_mass_conservation`, requiring no
second-derivative or `ux` hypotheses (`ELRKFV_paper.tex:615`). -/
theorem prop1_continuous_mass_conservation_pureConvection {N : ℕ} [NeZero N] {a b tn dt : ℝ}
    (hdt : 0 ≤ dt) {ν : ℤ → ℝ} (hν : ∀ j : ℤ, ν (j + (N : ℤ)) = ν j)
    {Fhat : ℤ → ℝ → ℝ}
    (hFhat_per : ∀ j : ℤ, ∀ t ∈ Icc tn (tn + dt), Fhat (j + (N : ℤ)) t = Fhat j t)
    {u : ℝ → ℝ → ℝ} (hu_per : Function.Periodic (u tn) (b - a))
    (hu_np1_int : ∀ j ∈ Finset.Icc 1 (N : ℤ), IntervalIntegrable (u (tn + dt)) volume
      (gridFace a (uniformMeshStep a b N) (j - 1)) (gridFace a (uniformMeshStep a b N) j))
    (hu_n_int : ∀ j ∈ Finset.Icc 1 (N : ℤ), IntervalIntegrable (u tn) volume
      (tracebackFace (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) dt)
      (tracebackFace (gridFace a (uniformMeshStep a b N) j) (ν j) dt))
    (hcont : ∀ j ∈ Finset.Icc 1 (N : ℤ), ContinuousOn (fun t ↦ ∫ x in
        charTraceline (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) tn dt t..
        charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt t, u t x)
      (Icc tn (tn + dt)))
    (hsemi : ∀ j ∈ Finset.Icc 1 (N : ℤ), ∀ t ∈ Ioo tn (tn + dt), HasDerivWithinAt (fun τ ↦ ∫ x in
        charTraceline (gridFace a (uniformMeshStep a b N) (j - 1)) (ν (j - 1)) tn dt τ..
        charTraceline (gridFace a (uniformMeshStep a b N) j) (ν j) tn dt τ, u τ x)
      (-(Fhat j t - Fhat (j - 1) t)) (Ioi t) t)
    (hFhat_int : ∀ j ∈ Finset.Icc 0 (N : ℤ), IntervalIntegrable (Fhat j) volume tn (tn + dt)) :
    ∫ x in a..b, u (tn + dt) x = ∫ x in a..b, u tn x :=
  prop1_continuous_mass_conservation (ε := 0) hdt hν hFhat_per hu_per (fun _ _ _ ↦ rfl)
    hu_np1_int hu_n_int hcont (fun j hj t ht ↦ by simpa using hsemi j hj t ht)
    (fun _ _ _ _ _ _ ↦ hasDerivAt_const _ 0) (fun _ _ _ _ ↦ intervalIntegrable_const)
    hFhat_int (fun _ _ ↦ intervalIntegrable_const)

private lemma zmod_finEquiv_symm_val {N : ℕ} [NeZero N] (j : ZMod N) :
    ((ZMod.finEquiv N).symm j).val = j.val := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne N) with ⟨m, rfl⟩
  rfl

/-- Algorithm 5 implicit stage cell-integral contribution
`K_μ = ε ∫_{\tilde{I}_j(t^{(μ)})} u_{xx}(x, t^{(μ)}) dx + ∫_{\tilde{I}_j(t^{(μ)})} g(x, t^{(μ)}) dx`
computed via Algorithm 1 (`wenoAOIntegralRemapPeriodic`) on `fivePointCellLaplacianZMod dx uBar`
plus the source integral over `xTilde ((j.val : ℤ) - 1)..xTilde (j.val : ℤ)`
(`ELRKFV_paper.tex:526, 603-607`). -/
noncomputable def alg5DiffusiveStage {N : ℕ} [NeZero N] (ε a dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod N → Fin 4 → ℝ) (xTilde : ℤ → ℝ) (uBar : ZMod N → ℝ) (g : ℝ → ℝ)
    (j : ZMod N) : ℝ :=
  let idx : ℤ := (((ZMod.finEquiv N).symm j).val : ℤ)
  ε * wenoAOIntegralRemapPeriodic a dx εWENO lam si
    (fivePointCellLaplacianZMod dx uBar) (xTilde (idx - 1)) (xTilde idx) +
    ∫ x in xTilde (idx - 1)..xTilde idx, g x

lemma alg5DiffusiveStage_def {N : ℕ} [NeZero N] (ε a dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si : ZMod N → Fin 4 → ℝ) (xTilde : ℤ → ℝ) (uBar : ZMod N → ℝ) (g : ℝ → ℝ) :
    alg5DiffusiveStage ε a dx εWENO lam si xTilde uBar g = fun j ↦
      let idx : ℤ := (((ZMod.finEquiv N).symm j).val : ℤ)
      ε * wenoAOIntegralRemapPeriodic a dx εWENO lam si
        (fivePointCellLaplacianZMod dx uBar) (xTilde (idx - 1)) (xTilde idx) +
        ∫ x in xTilde (idx - 1)..xTilde idx, g x := by
  rfl

@[simp, grind =] lemma alg5DiffusiveStage_apply {N : ℕ} [NeZero N] (ε a dx εWENO : ℝ)
    (lam : Fin 4 → ℝ) (si : ZMod N → Fin 4 → ℝ) (xTilde : ℤ → ℝ) (uBar : ZMod N → ℝ)
    (g : ℝ → ℝ) (j : ZMod N) :
    alg5DiffusiveStage ε a dx εWENO lam si xTilde uBar g j =
      ε * wenoAOIntegralRemapPeriodic a dx εWENO lam si
        (fivePointCellLaplacianZMod dx uBar)
        (xTilde ((j.val : ℤ) - 1)) (xTilde (j.val : ℤ)) +
        ∫ x in xTilde ((j.val : ℤ) - 1)..xTilde (j.val : ℤ), g x := by
  simp only [alg5DiffusiveStage_def, zmod_finEquiv_symm_val]

/-- Algorithm 5 Step 0 initial traceback cell-integral vector
`U_j^n = ∫_{\tilde{I}_j(t^n)} u(x, t^n) dx` computed from uniform cell averages
`uBarN : ZMod N → ℝ` over the initial traceback grid `xTilde0` via Algorithm 1
(`wenoAOIntegralRemapPeriodic`) (`ELRKFV_paper.tex:591`). -/
noncomputable def alg5InitCellIntegral {N : ℕ} [NeZero N] (a dx εWENO : ℝ) (lam : Fin 4 → ℝ)
    (si0 : ZMod N → Fin 4 → ℝ) (xTilde0 : ℤ → ℝ) (uBarN : ZMod N → ℝ) (j : ZMod N) : ℝ :=
  let idx : ℤ := (((ZMod.finEquiv N).symm j).val : ℤ)
  wenoAOIntegralRemapPeriodic a dx εWENO lam si0 uBarN (xTilde0 (idx - 1)) (xTilde0 idx)

@[simp, grind =] lemma alg5InitCellIntegral_apply {N : ℕ} [NeZero N] (a dx εWENO : ℝ)
    (lam : Fin 4 → ℝ) (si0 : ZMod N → Fin 4 → ℝ) (xTilde0 : ℤ → ℝ) (uBarN : ZMod N → ℝ)
    (j : ZMod N) :
    alg5InitCellIntegral a dx εWENO lam si0 xTilde0 uBarN j =
      wenoAOIntegralRemapPeriodic a dx εWENO lam si0 uBarN
        (xTilde0 ((j.val : ℤ) - 1)) (xTilde0 (j.val : ℤ)) := by
  simp only [alg5InitCellIntegral, zmod_finEquiv_symm_val]

/-- Algorithm 5 / `\eqref{IMEX}` final cell-integral update
`U^{n+1} = U^n + Δt ∑ b_μ K_μ + Δt ∑ b̂_μ K̂_μ` for any `T : IMEXButcherTableau s`
(`ELRKFV_paper.tex:505, 609`). -/
def alg5FinalUpdate {N s : ℕ} (T : IMEXButcherTableau s) (dt : ℝ)
    (Un : ZMod N → ℝ) (K Khat : Fin s → ZMod N → ℝ) : ZMod N → ℝ :=
  Un + dt • ∑ μ : Fin s, T.implicit.weights μ • K μ +
    dt • ∑ μ : Fin s, T.explicit.weights μ • Khat μ

lemma alg5FinalUpdate_def {N s : ℕ} (T : IMEXButcherTableau s) (dt : ℝ)
    (Un : ZMod N → ℝ) (K Khat : Fin s → ZMod N → ℝ) :
    alg5FinalUpdate T dt Un K Khat =
      Un + dt • ∑ μ : Fin s, T.implicit.weights μ • K μ +
        dt • ∑ μ : Fin s, T.explicit.weights μ • Khat μ := by rfl

@[simp, grind =] lemma alg5FinalUpdate_apply {N s : ℕ} (T : IMEXButcherTableau s) (dt : ℝ)
    (Un : ZMod N → ℝ) (K Khat : Fin s → ZMod N → ℝ) (j : ZMod N) :
    alg5FinalUpdate T dt Un K Khat j =
      Un j + dt * ∑ μ : Fin s, T.implicit.weights μ * K μ j +
        dt * ∑ μ : Fin s, T.explicit.weights μ * Khat μ j := by
  simp [alg5FinalUpdate_def, Finset.sum_apply]

private theorem wenoAOIntegralRemapPeriodic_shift {N : ℕ} (a : ℝ) {dx εWENO : ℝ} (hdx : 0 < dx)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) {si : ZMod N → Fin 4 → ℝ}
    (hsi : ∀ j l, 0 ≤ si j l) (v : ZMod N → ℝ) {xTilde : ℤ → ℝ}
    (hx_mono : ∀ j : ℤ, xTilde (j - 1) ≤ xTilde j)
    (hx_per : ∀ j : ℤ, xTilde (j + (N : ℤ)) = xTilde j + (N : ℝ) * dx) :
    wenoAOIntegralRemapPeriodic a dx εWENO lam si v (xTilde ((N : ℤ) - 1)) (xTilde (N : ℤ)) =
      wenoAOIntegralRemapPeriodic a dx εWENO lam si v (xTilde (0 - 1)) (xTilde 0) := by
  let vZ : ℤ → ℝ := fun k ↦ v (k : ZMod N)
  let siZ : ℤ → Fin 4 → ℝ := fun k ↦ si (k : ZMod N)
  let P := wenoAOCellPoly εWENO lam siZ vZ
  have hP : ∀ k : ℤ, P (k + (N : ℤ)) = P k := fun k ↦ by
    have hsi_eq : siZ (k + (N : ℤ)) = siZ k := by simp [siZ]
    have hst_eq : cellStencil5 vZ (k + (N : ℤ)) = cellStencil5 vZ k := by
      ext i; rw [cellStencil5_def, cellStencil5_def]
      fin_cases i <;> exact congrArg v (by push_cast; simp)
    simp only [P, wenoAOCellPoly_def, hsi_eq, hst_eq]
  have hcons : ∀ k : ℤ, ∫ η in (-1 / 2 : ℝ)..(1 / 2), (P k).eval η = vZ k := fun k ↦ by
    simpa [P, wenoAOCellPoly_def, cellStencil5_two] using
      intervalIntegral_wenoAO53Poly_center hlam hsum hlam0 hε (hsi _) (cellStencil5 vZ k)
  rw [wenoAOIntegralRemapPeriodic_def, wenoAOIntegralRemapPeriodic_def,
    ← integral_piecewiseCellRecon_eq_wenoAOIntegralRemap a hdx P vZ (hx_mono (N : ℤ))
      (fun k _ ↦ hcons k),
    ← integral_piecewiseCellRecon_eq_wenoAOIntegralRemap a hdx P vZ (hx_mono 0)
      (fun k _ ↦ hcons k)]
  have hxm1 : xTilde ((N : ℤ) - 1) = xTilde (0 - 1) + (N : ℝ) * dx := by
    rw [show (N : ℤ) - 1 = -1 + (N : ℤ) by omega, show (0 : ℤ) - 1 = -1 by omega, hx_per (-1)]
  have hx0 : xTilde (N : ℤ) = xTilde 0 + (N : ℝ) * dx := by simpa using hx_per 0
  rw [hxm1, hx0,
    ← intervalIntegral.integral_comp_add_right (piecewiseCellRecon a dx P) ((N : ℝ) * dx)]
  exact intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦
    piecewiseCellRecon_periodic a hdx hP x)

private theorem sum_zmod_eq_sum_Icc_one {N : ℕ} [NeZero N] (F : ℤ → ℝ)
    (hF : F (N : ℤ) = F 0) :
    ∑ j : ZMod N, F (j.val : ℤ) = ∑ k ∈ Finset.Icc 1 (N : ℤ), F k := by
  have hN_pos : 0 < N := NeZero.pos N
  refine Finset.sum_bij (fun j _ ↦ if j.val = 0 then (N : ℤ) else (j.val : ℤ))
    (fun j _ ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun k hk ↦ ?_) (fun j _ ↦ ?_)
  · by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte, Finset.mem_Icc]; omega
    · have := ZMod.val_lt j; simp only [h0, ↓reduceIte, Finset.mem_Icc]; omega
  · have h1 := ZMod.val_lt j₁; have h2 := ZMod.val_lt j₂
    by_cases h01 : j₁.val = 0 <;> by_cases h02 : j₂.val = 0 <;>
      simp only [h01, h02, ↓reduceIte] at h
    · exact ZMod.val_injective N (by omega)
    · omega
    · omega
    · exact ZMod.val_injective N (by omega)
  · have hk_mem := Finset.mem_Icc.mp hk
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    by_cases hm : m = N
    · exact ⟨0, Finset.mem_univ _, by simp [hm]⟩
    · have hm_lt : m < N := by omega
      exact ⟨(m : ZMod N), Finset.mem_univ _, by
        simp [ZMod.val_natCast_of_lt hm_lt, show m ≠ 0 by omega]⟩
  · by_cases h0 : j.val = 0 <;> simp [h0, hF]

private lemma sum_wenoAOIntegralRemapPeriodic_zmod {N : ℕ} [NeZero N] (a : ℝ) {dx εWENO : ℝ}
    (hdx : 0 < dx) {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) {si : ZMod N → Fin 4 → ℝ}
    (hsi : ∀ j l, 0 ≤ si j l) {xTilde : ℤ → ℝ}
    (hx_mono : ∀ j : ℤ, xTilde (j - 1) ≤ xTilde j)
    (hx_per : ∀ j : ℤ, xTilde (j + (N : ℤ)) = xTilde j + (N : ℝ) * dx)
    (v : ZMod N → ℝ) :
    ∑ j : ZMod N, wenoAOIntegralRemapPeriodic a dx εWENO lam si v
        (xTilde ((j.val : ℤ) - 1)) (xTilde (j.val : ℤ)) = dx * ∑ j : ZMod N, v j := by
  let F : ℤ → ℝ := fun k ↦
    wenoAOIntegralRemapPeriodic a dx εWENO lam si v (xTilde (k - 1)) (xTilde k)
  have hsum_zmod : ∑ j : ZMod N, F (j.val : ℤ) = ∑ k ∈ Finset.Icc 1 (N : ℤ), F k :=
    sum_zmod_eq_sum_Icc_one F
      (wenoAOIntegralRemapPeriodic_shift a hdx hlam hsum hlam0 hε hsi v hx_mono hx_per)
  have hval : ∀ j : ZMod N, ((j.val : ℤ) : ZMod N) = j := fun j ↦ by
    exact_mod_cast ZMod.natCast_zmod_val j
  have hsum_v : ∑ k ∈ Finset.Icc 1 (N : ℤ), v (k : ZMod N) = ∑ j : ZMod N, v j := by
    have hl := sum_zmod_eq_sum_Icc_one (N := N) (fun k : ℤ ↦ v (k : ZMod N)) (by simp)
    simp_rw [hval] at hl
    exact hl.symm
  change ∑ j : ZMod N, F (j.val : ℤ) = dx * ∑ j : ZMod N, v j
  rw [hsum_zmod, sum_wenoAOIntegralRemapPeriodic_eq a hdx hlam hsum hlam0 hε hsi v hx_mono hx_per,
    hsum_v]

/-- Total discrete mass of `alg5InitCellIntegral`: summing the Algorithm 5 Step 0 remapped
initial cell integrals over `j : ZMod N` recovers `dx * ∑ j, uBarN j`. -/
theorem sum_alg5InitCellIntegral_eq {N : ℕ} [NeZero N] (a : ℝ) {dx εWENO : ℝ} (hdx : 0 < dx)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) {si0 : ZMod N → Fin 4 → ℝ}
    (hsi0 : ∀ j l, 0 ≤ si0 j l) {xTilde0 : ℤ → ℝ}
    (hx0_mono : ∀ j : ℤ, xTilde0 (j - 1) ≤ xTilde0 j)
    (hx0_per : ∀ j : ℤ, xTilde0 (j + (N : ℤ)) = xTilde0 j + (N : ℝ) * dx)
    (uBarN : ZMod N → ℝ) :
    ∑ j : ZMod N, alg5InitCellIntegral a dx εWENO lam si0 xTilde0 uBarN j =
      dx * ∑ j : ZMod N, uBarN j := by
  simp_rw [alg5InitCellIntegral_apply]
  exact sum_wenoAOIntegralRemapPeriodic_zmod a hdx hlam hsum hlam0 hε hsi0 hx0_mono hx0_per uBarN

/-- Total periodic sum of `alg5DiffusiveStage` with a periodic source term `g`: the diffusive
WENO-AO remapped five-point Laplacian cancels to `0` and the cell source integrals telescope to
`∫ x in a..a + N * dx, g x`. -/
theorem sum_alg5DiffusiveStage_eq_integral {N : ℕ} [NeZero N] (ε a : ℝ) {dx εWENO : ℝ}
    (hdx : 0 < dx) {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) {si : ZMod N → Fin 4 → ℝ}
    (hsi : ∀ j l, 0 ≤ si j l) {xTilde : ℤ → ℝ}
    (hx_mono : ∀ j : ℤ, xTilde (j - 1) ≤ xTilde j)
    (hx_per : ∀ j : ℤ, xTilde (j + (N : ℤ)) = xTilde j + (N : ℝ) * dx)
    (uBar : ZMod N → ℝ) {g : ℝ → ℝ} (hg_per : Function.Periodic g ((N : ℝ) * dx))
    (hg_int : ∀ k ∈ Finset.Icc 1 (N : ℤ),
      IntervalIntegrable g volume (xTilde (k - 1)) (xTilde k)) :
    ∑ j : ZMod N, alg5DiffusiveStage ε a dx εWENO lam si xTilde uBar g j =
      ∫ x in a..a + (N : ℝ) * dx, g x := by
  simp only [alg5DiffusiveStage_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiff : ∑ j : ZMod N, wenoAOIntegralRemapPeriodic a dx εWENO lam si
      (fivePointCellLaplacianZMod dx uBar) (xTilde ((j.val : ℤ) - 1)) (xTilde (j.val : ℤ)) =
      0 := by
    rw [sum_wenoAOIntegralRemapPeriodic_zmod a hdx hlam hsum hlam0 hε hsi hx_mono hx_per,
      sum_fivePointCellLaplacianZMod_eq_zero, mul_zero]
  let G : ℤ → ℝ := fun k ↦ ∫ x in xTilde (k - 1)..xTilde k, g x
  have hG_per : G (N : ℤ) = G 0 := by
    have hxm1 : xTilde ((N : ℤ) - 1) = xTilde (0 - 1) + (N : ℝ) * dx := by
      rw [show (N : ℤ) - 1 = -1 + (N : ℤ) by omega, show (0 : ℤ) - 1 = -1 by omega, hx_per (-1)]
    have hx0 : xTilde (N : ℤ) = xTilde 0 + (N : ℝ) * dx := by simpa using hx_per 0
    simp only [G, hxm1, hx0, ← intervalIntegral.integral_comp_add_right g ((N : ℝ) * dx)]
    exact intervalIntegral.integral_congr_ae (ae_of_all _ fun x _ ↦ hg_per x)
  have hsrc : ∑ j : ZMod N, G (j.val : ℤ) = ∫ x in a..a + (N : ℝ) * dx, g x := by
    rw [sum_zmod_eq_sum_Icc_one G hG_per, (sum_Icc_one_integral_adjacent g xTilde N hg_int).2]
    have hxN : xTilde (N : ℤ) = xTilde 0 + (N : ℝ) * dx := by simpa using hx_per 0
    rw [hxN, hg_per.intervalIntegral_add_eq (xTilde 0) a]
  rw [hdiff, mul_zero, zero_add]
  exact hsrc

/-- Total discrete periodic mass conservation of `alg5DiffusiveStage` when `g = 0`: summing the
WENO-AO remapped five-point Laplacian over `j : ZMod N` yields `0`. -/
theorem sum_alg5DiffusiveStage_eq_zero {N : ℕ} [NeZero N] (ε a : ℝ) {dx εWENO : ℝ}
    (hdx : 0 < dx) {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) {si : ZMod N → Fin 4 → ℝ}
    (hsi : ∀ j l, 0 ≤ si j l) {xTilde : ℤ → ℝ}
    (hx_mono : ∀ j : ℤ, xTilde (j - 1) ≤ xTilde j)
    (hx_per : ∀ j : ℤ, xTilde (j + (N : ℤ)) = xTilde j + (N : ℝ) * dx)
    (uBar : ZMod N → ℝ) :
    ∑ j : ZMod N, alg5DiffusiveStage ε a dx εWENO lam si xTilde uBar 0 j = 0 := by
  simpa using sum_alg5DiffusiveStage_eq_integral ε a hdx hlam hsum hlam0 hε hsi hx_mono hx_per
    uBar (g := (0 : ℝ → ℝ)) (fun _ ↦ rfl) (fun _ _ ↦ intervalIntegrable_const)

/-- Proposition 1 (`ELRKFV_paper.tex:617-633`, fully discrete Algorithm 5 mass conservation):
for ANY `IMEXButcherTableau s`, when `g = 0`, `alg5FinalUpdate` conserves total periodic discrete
mass `∑ j : ZMod N, U_j^{n+1} = ∑ j, U_j^n`. -/
theorem prop1_discrete_alg5_mass_conservation {N s : ℕ} [NeZero N]
    (T : IMEXButcherTableau s) (ε dt a : ℝ) {dx εWENO : ℝ} (hdx : 0 < dx)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO) (si : Fin s → ZMod N → Fin 4 → ℝ)
    (hsi : ∀ μ j l, 0 ≤ si μ j l) (xTilde : Fin s → ℤ → ℝ)
    (hx_mono : ∀ μ j, xTilde μ (j - 1) ≤ xTilde μ j)
    (hx_per : ∀ μ j, xTilde μ (j + (N : ℤ)) = xTilde μ j + (N : ℝ) * dx)
    (uBar Fhat : Fin s → ZMod N → ℝ) (Un : ZMod N → ℝ) :
    ∑ j : ZMod N, alg5FinalUpdate T dt Un
        (fun μ ↦ alg5DiffusiveStage ε a dx εWENO lam (si μ) (xTilde μ) (uBar μ) 0)
        (fun μ ↦ periodicFluxDiff (Fhat μ)) j = ∑ j : ZMod N, Un j := by
  simp only [alg5FinalUpdate_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hK : ∑ j : ZMod N, ∑ μ : Fin s, T.implicit.weights μ *
        alg5DiffusiveStage ε a dx εWENO lam (si μ) (xTilde μ) (uBar μ) 0 j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [← Finset.mul_sum, sum_alg5DiffusiveStage_eq_zero ε a hdx hlam hsum hlam0 hε
      (hsi μ) (hx_mono μ) (hx_per μ) (uBar μ), mul_zero]
  have hKhat : ∑ j : ZMod N, ∑ μ : Fin s, T.explicit.weights μ *
        periodicFluxDiff (Fhat μ) j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [← Finset.mul_sum, sum_periodicFluxDiff_eq_zero (Fhat μ), mul_zero]
  rw [hK, hKhat, mul_zero, add_zero, add_zero]

/-- End-to-end Algorithm 5 cell-average corollary of `prop1_discrete_alg5_mass_conservation`:
combining Step 0 WENO-AO remapping (`alg5InitCellIntegral` over initial traceback grid `xTilde0`)
with `alg5FinalUpdate` and dividing by `dx ≠ 0` preserves total cell-average mass
`∑ j, ū_j^{n+1} = ∑ j, ū_j^n` (`ELRKFV_paper.tex:591, 609-610`). -/
theorem prop1_discrete_alg5_cellAvg_mass_conservation {N s : ℕ} [NeZero N]
    (T : IMEXButcherTableau s) (ε dt a : ℝ) {dx εWENO : ℝ} (hdx : 0 < dx)
    {lam : Fin 4 → ℝ} (hlam : ∀ l, 0 ≤ lam l) (hsum : ∑ l : Fin 4, lam l = 1)
    (hlam0 : lam 0 ≠ 0) (hε : 0 < εWENO)
    (si0 : ZMod N → Fin 4 → ℝ) (hsi0 : ∀ j l, 0 ≤ si0 j l)
    (xTilde0 : ℤ → ℝ) (hx0_mono : ∀ j : ℤ, xTilde0 (j - 1) ≤ xTilde0 j)
    (hx0_per : ∀ j : ℤ, xTilde0 (j + (N : ℤ)) = xTilde0 j + (N : ℝ) * dx)
    (si : Fin s → ZMod N → Fin 4 → ℝ) (hsi : ∀ μ j l, 0 ≤ si μ j l)
    (xTilde : Fin s → ℤ → ℝ) (hx_mono : ∀ μ j, xTilde μ (j - 1) ≤ xTilde μ j)
    (hx_per : ∀ μ j, xTilde μ (j + (N : ℤ)) = xTilde μ j + (N : ℝ) * dx)
    (uBar Fhat : Fin s → ZMod N → ℝ) (uBarN : ZMod N → ℝ) :
    ∑ j : ZMod N, alg5FinalUpdate T dt (alg5InitCellIntegral a dx εWENO lam si0 xTilde0 uBarN)
        (fun μ ↦ alg5DiffusiveStage ε a dx εWENO lam (si μ) (xTilde μ) (uBar μ) 0)
        (fun μ ↦ periodicFluxDiff (Fhat μ)) j / dx = ∑ j : ZMod N, uBarN j := by
  rw [← Finset.sum_div, prop1_discrete_alg5_mass_conservation T ε dt a hdx hlam hsum hlam0 hε
    si hsi xTilde hx_mono hx_per uBar Fhat _,
    sum_alg5InitCellIntegral_eq a hdx hlam hsum hlam0 hε hsi0 hx0_mono hx0_per uBarN,
    mul_div_cancel_left₀ _ hdx.ne']

/-- Non-vacuity witness for `prop1_continuous_mass_conservation` on `N = 2`, `[0, 2π]`, `ε = 1`,
`dt = 1`, unit speed `ν ≡ 1`, zero modified flux `Fhat ≡ 0`, and non-constant traveling-decaying
wave `u(t, x) = sin (x - t) * exp (-t)`. -/
theorem prop1_continuous_mass_conservation_witness :
    let u : ℝ → ℝ → ℝ := fun t x ↦ Real.sin (x - t) * Real.exp (-t)
    ∫ x in (0 : ℝ)..(2 * Real.pi), u (0 + 1) x = ∫ x in (0 : ℝ)..(2 * Real.pi), u 0 x := by
  let u : ℝ → ℝ → ℝ := fun t x ↦ Real.sin (x - t) * Real.exp (-t)
  let ux : ℝ → ℝ → ℝ := fun t x ↦ Real.cos (x - t) * Real.exp (-t)
  let uxx : ℝ → ℝ → ℝ := fun t x ↦ -Real.sin (x - t) * Real.exp (-t)
  let dx : ℝ := uniformMeshStep 0 (2 * Real.pi) 2
  have hu_cont : ∀ t : ℝ, Continuous (u t) := fun t ↦
    (Real.continuous_sin.comp (continuous_id.sub continuous_const)).mul continuous_const
  have huxx_cont : ∀ t : ℝ, Continuous (uxx t) := fun t ↦
    (Real.continuous_sin.comp (continuous_id.sub continuous_const)).neg.mul continuous_const
  have hint_shift : ∀ (A B τ : ℝ),
      ∫ x in (A + τ)..(B + τ), u τ x = Real.exp (-τ) * ∫ y in A..B, Real.sin y := by
    intro A B τ
    simp only [u, intervalIntegral.integral_mul_const]
    have hcomp : ∫ x in (A + τ)..(B + τ), Real.sin (x - τ) = ∫ y in A..B, Real.sin y := by
      simp [sub_eq_add_neg]
    rw [hcomp, mul_comm]
  have hx_eq : ∀ (j : ℤ) (τ : ℝ),
      charTraceline (gridFace 0 dx j) 1 0 1 τ = (gridFace 0 dx j - 1) + τ := fun j τ ↦ by
    simp only [charTraceline_apply, tracebackFace_apply, one_mul, sub_zero]
  refine prop1_continuous_mass_conservation (N := 2) (a := 0) (b := 2 * Real.pi) (ε := 1)
    (tn := 0) (dt := 1) zero_le_one (ν := fun _ ↦ 1) (fun _ ↦ rfl)
    (Fhat := fun _ _ ↦ 0) (fun _ _ _ ↦ rfl) (u := u) (ux := ux) (uxx := uxx)
    (fun x ↦ by simp [u, show x + 2 * Real.pi - 0 = x - 0 + 2 * Real.pi by ring,
      Real.sin_add_two_pi])
    (fun t _ x ↦ by simp [ux, show x + 2 * Real.pi - t = x - t + 2 * Real.pi by ring,
      Real.cos_add_two_pi])
    (fun j _ ↦ (hu_cont (0 + 1)).intervalIntegrable _ _)
    (fun j _ ↦ (hu_cont 0).intervalIntegrable _ _)
    (fun j _ ↦ ?_) (fun j _ t _ ↦ ?_) (fun j _ t _ x _ ↦ ?_)
    (fun j _ t _ ↦ (huxx_cont t).intervalIntegrable _ _)
    (fun j _ ↦ intervalIntegrable_const) (fun j _ ↦ ?_)
  · have hfn : (fun t ↦ ∫ x in charTraceline (gridFace 0 dx (j - 1)) 1 0 1 t..
        charTraceline (gridFace 0 dx j) 1 0 1 t, u t x) =
        fun t ↦ Real.exp (-t) * ∫ y in (gridFace 0 dx (j - 1) - 1)..(gridFace 0 dx j - 1),
          Real.sin y := funext fun t ↦ by
      rw [hx_eq (j - 1) t, hx_eq j t, hint_shift]
    rw [hfn]
    exact ((Real.continuous_exp.comp continuous_neg).mul continuous_const).continuousOn
  · have hfn : (fun τ ↦ ∫ x in charTraceline (gridFace 0 dx (j - 1)) 1 0 1 τ..
        charTraceline (gridFace 0 dx j) 1 0 1 τ, u τ x) =
        fun τ ↦ Real.exp (-τ) * ∫ y in (gridFace 0 dx (j - 1) - 1)..(gridFace 0 dx j - 1),
          Real.sin y := funext fun τ ↦ by
      rw [hx_eq (j - 1) τ, hx_eq j τ, hint_shift]
    rw [hfn]
    have hd : HasDerivAt (fun τ ↦ Real.exp (-τ) *
        ∫ y in (gridFace 0 dx (j - 1) - 1)..(gridFace 0 dx j - 1), Real.sin y)
        ((-Real.exp (-t)) *
          ∫ y in (gridFace 0 dx (j - 1) - 1)..(gridFace 0 dx j - 1), Real.sin y) t := by
      simpa using ((hasDerivAt_neg t).exp).mul_const
        (∫ y in (gridFace 0 dx (j - 1) - 1)..(gridFace 0 dx j - 1), Real.sin y)
    refine hd.hasDerivWithinAt.congr_deriv ?_
    have huxx_eq : ∫ x in charTraceline (gridFace 0 dx (j - 1)) 1 0 1 t..
        charTraceline (gridFace 0 dx j) 1 0 1 t, uxx t x =
        -(Real.exp (-t) * ∫ y in (gridFace 0 dx (j - 1) - 1)..(gridFace 0 dx j - 1),
          Real.sin y) := by
      simp only [uxx, neg_mul, intervalIntegral.integral_neg]
      rw [hx_eq (j - 1) t, hx_eq j t, hint_shift]
    rw [huxx_eq]
    ring
  · have hsub : HasDerivAt (fun ξ : ℝ ↦ ξ - t) 1 x := (hasDerivAt_id' x).sub_const t
    simpa [ux, uxx, mul_one] using hsub.cos.mul_const (Real.exp (-t))
  · have hfn : (fun t ↦ ux t (charTraceline (gridFace 0 dx j) 1 0 1 t)) =
        fun t ↦ Real.cos (gridFace 0 dx j - 1) * Real.exp (-t) := funext fun t ↦ by
      simp only [ux, hx_eq j t]
      ring_nf
    rw [hfn]
    exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable _ _

/-- Non-vacuity witness for `prop1_discrete_alg5_mass_conservation` on `ars222Tableau`, `N = 3`,
`ε = 1`, `dt = 1`, `dx = 1`, and non-constant `uBar`, `Fhat`. -/
theorem prop1_discrete_alg5_mass_conservation_witness :
    let lam : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let si : Fin 3 → ZMod 3 → Fin 4 → ℝ := fun _ _ _ ↦ 1
    let xTilde : Fin 3 → ℤ → ℝ := fun _ j ↦ (j : ℝ)
    let uBar : Fin 3 → ZMod 3 → ℝ := fun _ j ↦ (j.val : ℝ) - 1
    let Fhat : Fin 3 → ZMod 3 → ℝ := fun _ j ↦ (j.val : ℝ)
    let Un : ZMod 3 → ℝ := fun j ↦ (j.val : ℝ)
    ∑ j : ZMod 3, alg5FinalUpdate ars222Tableau 1 Un
        (fun μ ↦ alg5DiffusiveStage 1 0 1 (1 / 1000000) lam (si μ) (xTilde μ) (uBar μ) 0)
        (fun μ ↦ periodicFluxDiff (Fhat μ)) j = ∑ j : ZMod 3, Un j :=
  prop1_discrete_alg5_mass_conservation (N := 3) ars222Tableau 1 1 0 one_pos
    (fun l ↦ by fin_cases l <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num)
    (by norm_num) (by norm_num) _ (fun _ _ _ ↦ zero_le_one) _
    (fun _ j ↦ by simp) (fun _ j ↦ by push_cast; ring) _ _ _

/-- Non-vacuity witness for `prop1_discrete_alg5_cellAvg_mass_conservation` on `ars222Tableau`,
`N = 3`, `dx = 2`, genuinely nonuniform shifted traceback grids `xTilde0` and `xTilde`, and
non-constant `uBarN`, `uBar`, `Fhat`. -/
theorem prop1_discrete_alg5_cellAvg_mass_conservation_witness :
    let lam : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    let si0 : ZMod 3 → Fin 4 → ℝ := fun _ _ ↦ 1
    let xTilde0 : ℤ → ℝ := fun j ↦ 2 * (j : ℝ) - 1 / 3
    let si : Fin 3 → ZMod 3 → Fin 4 → ℝ := fun _ _ _ ↦ 1
    let xTilde : Fin 3 → ℤ → ℝ := fun _ j ↦ 2 * (j : ℝ) - 1 / 5
    let uBar : Fin 3 → ZMod 3 → ℝ := fun _ j ↦ (j.val : ℝ) - 1
    let Fhat : Fin 3 → ZMod 3 → ℝ := fun _ j ↦ (j.val : ℝ)
    let uBarN : ZMod 3 → ℝ := fun j ↦ (j.val : ℝ) + 1
    ∑ j : ZMod 3, alg5FinalUpdate ars222Tableau 1
        (alg5InitCellIntegral 0 2 (1 / 1000000) lam si0 xTilde0 uBarN)
        (fun μ ↦ alg5DiffusiveStage 1 0 2 (1 / 1000000) lam (si μ) (xTilde μ) (uBar μ) 0)
        (fun μ ↦ periodicFluxDiff (Fhat μ)) j / 2 = ∑ j : ZMod 3, uBarN j :=
  prop1_discrete_alg5_cellAvg_mass_conservation (N := 3) ars222Tableau 1 1 0 (by norm_num)
    (fun l ↦ by fin_cases l <;> norm_num) (by simp [Fin.sum_univ_four]; norm_num)
    (by norm_num) (by norm_num) _ (fun _ _ ↦ zero_le_one) _
    (fun j ↦ by push_cast; linarith) (fun j ↦ by push_cast; ring) _
    (fun _ _ _ ↦ zero_le_one) _ (fun _ j ↦ by push_cast; linarith)
    (fun _ j ↦ by push_cast; ring) _ _ _

end Proposition1MassConservation

/-! ### 3. Appendix D: `IMEX(2,2,2)` Steps 1c and 2 and Step 2 Source Note -/

section AppendixDIMEX222

/-- Left-hand side `(I - (γ * ε * Δt / Δx²) * D₄) *ᵥ {}_1 U^{(1)}` of Step 1c of `IMEX(2,2,2)`
(`ELRKFV_paper.tex:1881`), with `γ = dirk2Nu`. -/
noncomputable def imex222Step1cLHS {N : ℕ} [NeZero N] (ε dt dx : ℝ)
    (U1 : ZMod N → ℝ) : ZMod N → ℝ :=
  alg5ImplicitOp dirk2Nu ε dt dx *ᵥ U1

lemma imex222Step1cLHS_def {N : ℕ} [NeZero N] (ε dt dx : ℝ) (U1 : ZMod N → ℝ) :
    imex222Step1cLHS ε dt dx U1 = alg5ImplicitOp dirk2Nu ε dt dx *ᵥ U1 := by rfl

@[simp, grind =] lemma imex222Step1cLHS_apply {N : ℕ} [NeZero N] (ε dt dx : ℝ)
    (U1 : ZMod N → ℝ) (j : ZMod N) :
    imex222Step1cLHS ε dt dx U1 j = (alg5ImplicitOp dirk2Nu ε dt dx *ᵥ U1) j := by rfl

/-- Right-hand side `{}_1 U^n + γ Δt {}_1 \hat{K}_1 + γ Δt g(x, t^{(1)})` of Step 1c of
`IMEX(2,2,2)` (`ELRKFV_paper.tex:1881`). -/
noncomputable def imex222Step1cRHS {N : ℕ} (dt : ℝ) (U1n Khat1 g1 : ZMod N → ℝ) : ZMod N → ℝ :=
  U1n + (dirk2Nu * dt) • Khat1 + (dirk2Nu * dt) • g1

lemma imex222Step1cRHS_def {N : ℕ} (dt : ℝ) (U1n Khat1 g1 : ZMod N → ℝ) :
    imex222Step1cRHS dt U1n Khat1 g1 =
      U1n + (dirk2Nu * dt) • Khat1 + (dirk2Nu * dt) • g1 := by rfl

@[simp, grind =] lemma imex222Step1cRHS_apply {N : ℕ} (dt : ℝ) (U1n Khat1 g1 : ZMod N → ℝ)
    (j : ZMod N) :
    imex222Step1cRHS dt U1n Khat1 g1 j =
      U1n j + (dirk2Nu * dt) * Khat1 j + (dirk2Nu * dt) * g1 j := by rfl

/-- Equivalence of Step 1c (`ELRKFV_paper.tex:1881`) with `\eqref{IMEXsubstage}` specialized to
`ars222Tableau` stage `1 : Fin 3`. -/
theorem imex222_step1c_eq {N : ℕ} [NeZero N] (ε dt dx : ℝ) (U1 U1n Khat1 g1 : ZMod N → ℝ) :
    imex222Step1cLHS ε dt dx U1 = imex222Step1cRHS dt U1n Khat1 g1 ↔
      U1 = U1n +
        dt • ∑ ν : Fin 3, ars222Tableau.implicit.matrix 1 ν •
          (![0, (ε / dx ^ 2) • (fivePointLaplacianMatrix N *ᵥ U1) + g1, 0] ν) +
        dt • ∑ ν : Fin 3, ars222Tableau.explicit.matrix 1 ν • (![Khat1, 0, 0] ν) := by
  let K : Fin 3 → ZMod N → ℝ := ![0, (ε / dx ^ 2) • (fivePointLaplacianMatrix N *ᵥ U1) + g1, 0]
  let Khat : Fin 3 → ZMod N → ℝ := ![Khat1, 0, 0]
  have hK1 : K 1 = (ε / dx ^ 2) • (fivePointLaplacianMatrix N *ᵥ U1) + g1 := rfl
  have hKh0 : Khat 0 = Khat1 := rfl
  have hsum_eq :
      U1n + dt • ∑ ν : Fin 3, ars222Tableau.implicit.matrix 1 ν • K ν +
          dt • ∑ ν : Fin 3, ars222Tableau.explicit.matrix 1 ν • Khat ν =
        imex222Step1cRHS dt U1n Khat1 g1 +
          (dirk2Nu * ε * dt / dx ^ 2) • (fivePointLaplacianMatrix N *ᵥ U1) := by
    ext j
    simp only [Fin.sum_univ_three, ars222Tableau_implicit_matrix_one_zero,
      ars222Tableau_implicit_matrix_one_one, ars222Tableau_implicit_matrix_one_two,
      ars222Tableau_explicit_matrix_one_zero, ars222Tableau_explicit_matrix_one_one,
      ars222Tableau_explicit_matrix_one_two, hK1, hKh0, zero_smul, zero_add, add_zero,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, imex222Step1cRHS_apply]
    ring
  change imex222Step1cLHS ε dt dx U1 = imex222Step1cRHS dt U1n Khat1 g1 ↔
    U1 = U1n + dt • ∑ ν : Fin 3, ars222Tableau.implicit.matrix 1 ν • K ν +
      dt • ∑ ν : Fin 3, ars222Tableau.explicit.matrix 1 ν • Khat ν
  rw [hsum_eq, imex222Step1cLHS_def, alg5ImplicitOp_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  exact sub_eq_iff_eq_add

/-- Unique solvability of the Step 1c linear system of `IMEX(2,2,2)` for `[NeZero N]`, `0 ≤ ε`,
`0 ≤ dt`. -/
theorem imex222_step1c_existsUnique {N : ℕ} [NeZero N] {ε dt : ℝ} (hε : 0 ≤ ε) (hdt : 0 ≤ dt)
    (dx : ℝ) (U1n Khat1 g1 : ZMod N → ℝ) :
    ∃! U1 : ZMod N → ℝ, imex222Step1cLHS ε dt dx U1 = imex222Step1cRHS dt U1n Khat1 g1 :=
  alg5ImplicitOp_existsUnique dirk2Nu_pos.le hε hdt dx _

/-- Left-hand side `(I - (γ * ε * Δt / Δx²) * D₄) *ᵥ U^{n+1}` of Step 2 of `IMEX(2,2,2)`
(`ELRKFV_paper.tex:1898`). -/
noncomputable def imex222Step2LHS {N : ℕ} [NeZero N] (ε dt dx : ℝ)
    (Unp1 : ZMod N → ℝ) : ZMod N → ℝ :=
  alg5ImplicitOp dirk2Nu ε dt dx *ᵥ Unp1

lemma imex222Step2LHS_def {N : ℕ} [NeZero N] (ε dt dx : ℝ) (Unp1 : ZMod N → ℝ) :
    imex222Step2LHS ε dt dx Unp1 = alg5ImplicitOp dirk2Nu ε dt dx *ᵥ Unp1 := by rfl

@[simp, grind =] lemma imex222Step2LHS_apply {N : ℕ} [NeZero N] (ε dt dx : ℝ)
    (Unp1 : ZMod N → ℝ) (j : ZMod N) :
    imex222Step2LHS ε dt dx Unp1 j = (alg5ImplicitOp dirk2Nu ε dt dx *ᵥ Unp1) j := by rfl

/-- Corrected Step 2 right-hand side consistent with `\eqref{IMEX}`
(`ELRKFV_paper.tex:505, 1898`):
`U^n + (1 - γ) Δt K_1 + Δt (δ \hat{K}_1 + (1 - δ) \hat{K}_2) + γ Δt g^{n+1}`. -/
noncomputable def imex222Step2CorrectedRHS {N : ℕ} (dt : ℝ)
    (Un K1 Khat1 Khat2 gnp1 : ZMod N → ℝ) : ZMod N → ℝ :=
  Un + ((1 - dirk2Nu) * dt) • K1 +
    dt • (ars222Delta • Khat1 + (1 - ars222Delta) • Khat2) + (dirk2Nu * dt) • gnp1

lemma imex222Step2CorrectedRHS_def {N : ℕ} (dt : ℝ) (Un K1 Khat1 Khat2 gnp1 : ZMod N → ℝ) :
    imex222Step2CorrectedRHS dt Un K1 Khat1 Khat2 gnp1 =
      Un + ((1 - dirk2Nu) * dt) • K1 +
        dt • (ars222Delta • Khat1 + (1 - ars222Delta) • Khat2) + (dirk2Nu * dt) • gnp1 := by rfl

@[simp, grind =] lemma imex222Step2CorrectedRHS_apply {N : ℕ} (dt : ℝ)
    (Un K1 Khat1 Khat2 gnp1 : ZMod N → ℝ) (j : ZMod N) :
    imex222Step2CorrectedRHS dt Un K1 Khat1 Khat2 gnp1 j =
      Un j + ((1 - dirk2Nu) * dt) * K1 j +
        dt * (ars222Delta * Khat1 j + (1 - ars222Delta) * Khat2 j) +
        (dirk2Nu * dt) * gnp1 j := by rfl

/-- Literal printed Step 2 right-hand side in `ELRKFV_paper.tex:1898`, which writes
`(1 - γ) Δt \hat{K}_1` in place of `(1 - γ) Δt K_1`. -/
noncomputable def imex222Step2PrintedRHS {N : ℕ} (dt : ℝ)
    (Un Khat1 Khat2 gnp1 : ZMod N → ℝ) : ZMod N → ℝ :=
  Un + ((1 - dirk2Nu) * dt) • Khat1 +
    dt • (ars222Delta • Khat1 + (1 - ars222Delta) • Khat2) + (dirk2Nu * dt) • gnp1

lemma imex222Step2PrintedRHS_def {N : ℕ} (dt : ℝ) (Un Khat1 Khat2 gnp1 : ZMod N → ℝ) :
    imex222Step2PrintedRHS dt Un Khat1 Khat2 gnp1 =
      Un + ((1 - dirk2Nu) * dt) • Khat1 +
        dt • (ars222Delta • Khat1 + (1 - ars222Delta) • Khat2) + (dirk2Nu * dt) • gnp1 := by rfl

@[simp, grind =] lemma imex222Step2PrintedRHS_apply {N : ℕ} (dt : ℝ)
    (Un Khat1 Khat2 gnp1 : ZMod N → ℝ) (j : ZMod N) :
    imex222Step2PrintedRHS dt Un Khat1 Khat2 gnp1 j =
      Un j + ((1 - dirk2Nu) * dt) * Khat1 j +
        dt * (ars222Delta * Khat1 j + (1 - ars222Delta) * Khat2 j) +
        (dirk2Nu * dt) * gnp1 j := by rfl

/-- Equivalence between corrected Step 2 (`imex222Step2LHS = imex222Step2CorrectedRHS`) and
`\eqref{IMEX}` (`alg5FinalUpdate`) specialized to `ars222Tableau`. -/
theorem imex222_step2_corrected_eq_imex {N : ℕ} [NeZero N] (ε dt dx : ℝ)
    (Unp1 Un K1 Khat1 Khat2 gnp1 : ZMod N → ℝ) :
    imex222Step2LHS ε dt dx Unp1 = imex222Step2CorrectedRHS dt Un K1 Khat1 Khat2 gnp1 ↔
      Unp1 = alg5FinalUpdate ars222Tableau dt Un
        ![0, K1, (ε / dx ^ 2) • (fivePointLaplacianMatrix N *ᵥ Unp1) + gnp1]
        ![Khat1, Khat2, 0] := by
  let K : Fin 3 → ZMod N → ℝ :=
    ![0, K1, (ε / dx ^ 2) • (fivePointLaplacianMatrix N *ᵥ Unp1) + gnp1]
  let Khat : Fin 3 → ZMod N → ℝ := ![Khat1, Khat2, 0]
  have hK1 : K 1 = K1 := rfl
  have hK2 : K 2 = (ε / dx ^ 2) • (fivePointLaplacianMatrix N *ᵥ Unp1) + gnp1 := rfl
  have hKh0 : Khat 0 = Khat1 := rfl
  have hKh1 : Khat 1 = Khat2 := rfl
  have hrhs :
      alg5FinalUpdate ars222Tableau dt Un K Khat =
        imex222Step2CorrectedRHS dt Un K1 Khat1 Khat2 gnp1 +
          (dirk2Nu * ε * dt / dx ^ 2) • (fivePointLaplacianMatrix N *ᵥ Unp1) := by
    ext j
    simp only [alg5FinalUpdate_apply, Fin.sum_univ_three, ars222Tableau_implicit_weights_zero,
      ars222Tableau_implicit_weights_one, ars222Tableau_implicit_weights_two,
      ars222Tableau_explicit_weights_zero, ars222Tableau_explicit_weights_one,
      ars222Tableau_explicit_weights_two, hK1, hK2, hKh0, hKh1, zero_mul, zero_add, add_zero,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, imex222Step2CorrectedRHS_apply]
    ring
  change imex222Step2LHS ε dt dx Unp1 = imex222Step2CorrectedRHS dt Un K1 Khat1 Khat2 gnp1 ↔
    Unp1 = alg5FinalUpdate ars222Tableau dt Un K Khat
  rw [hrhs, imex222Step2LHS_def, alg5ImplicitOp_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec]
  exact sub_eq_iff_eq_add

/-- Unique solvability of the corrected Step 2 linear system of `IMEX(2,2,2)` for `[NeZero N]`,
`0 ≤ ε`, `0 ≤ dt`. -/
theorem imex222_step2_existsUnique {N : ℕ} [NeZero N] {ε dt : ℝ} (hε : 0 ≤ ε) (hdt : 0 ≤ dt)
    (dx : ℝ) (Un K1 Khat1 Khat2 gnp1 : ZMod N → ℝ) :
    ∃! Unp1 : ZMod N → ℝ,
      imex222Step2LHS ε dt dx Unp1 = imex222Step2CorrectedRHS dt Un K1 Khat1 Khat2 gnp1 :=
  alg5ImplicitOp_existsUnique dirk2Nu_pos.le hε hdt dx _

/-- Exact discrepancy `((1 - γ) * Δt) • (\hat{K}_1 - K_1)` between the printed Step 2 RHS
(`ELRKFV_paper.tex:1898`) and the consistent `\eqref{IMEX}` RHS. -/
theorem imex222_step2_printed_sub_corrected {N : ℕ} (dt : ℝ)
    (Un K1 Khat1 Khat2 gnp1 : ZMod N → ℝ) :
    imex222Step2PrintedRHS dt Un Khat1 Khat2 gnp1 -
        imex222Step2CorrectedRHS dt Un K1 Khat1 Khat2 gnp1 =
      ((1 - dirk2Nu) * dt) • (Khat1 - K1) := by
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    imex222Step2PrintedRHS_apply, imex222Step2CorrectedRHS_apply]
  ring

/-- Whenever `dt ≠ 0` and `K1 ≠ Khat1`, the printed Step 2 RHS (`ELRKFV_paper.tex:1898`) differs
from the corrected `\eqref{IMEX}` Step 2 RHS. -/
theorem not_imex222_step2_printed_eq_corrected {N : ℕ} {dt : ℝ}
    (Un K1 Khat1 Khat2 gnp1 : ZMod N → ℝ) (hdt : dt ≠ 0) (hK : K1 ≠ Khat1) :
    imex222Step2PrintedRHS dt Un Khat1 Khat2 gnp1 ≠
      imex222Step2CorrectedRHS dt Un K1 Khat1 Khat2 gnp1 := by
  intro heq
  have hsub : ((1 - dirk2Nu) * dt) • (Khat1 - K1) = 0 := by
    rw [← imex222_step2_printed_sub_corrected dt Un K1 Khat1 Khat2 gnp1, heq, sub_self]
  rcases smul_eq_zero.mp hsub with hcoef | hdiff
  · exact mul_ne_zero (by linarith [dirk2Nu_lt_one_third]) hdt hcoef
  · exact hK (sub_eq_zero.mp hdiff).symm

/-- Concrete non-degenerate witness demonstrating the `ELRKFV_paper.tex:1898` Step 2 `\hat{K}_1`
discrepancy on `N = 5`, `dt = 1`, and non-constant periodic vectors `Un`, `K1`, `Khat1`, `Khat2`,
`gnp1`. -/
theorem imex222_step2_printed_ne_corrected_witness :
    let Un : ZMod 5 → ℝ := fun j ↦ (j.val : ℝ) + 1
    let K1 : ZMod 5 → ℝ := fun j ↦ (j.val : ℝ) ^ 2 + 1
    let Khat1 : ZMod 5 → ℝ := fun j ↦ (j.val : ℝ)
    let Khat2 : ZMod 5 → ℝ := fun j ↦ 2 * (j.val : ℝ) - 1
    let gnp1 : ZMod 5 → ℝ := fun j ↦ (j.val : ℝ) + 3
    imex222Step2PrintedRHS (N := 5) 1 Un Khat1 Khat2 gnp1 ≠
      imex222Step2CorrectedRHS (N := 5) 1 Un K1 Khat1 Khat2 gnp1 :=
  not_imex222_step2_printed_eq_corrected _ _ _ _ _ one_ne_zero
    (fun h ↦ by simpa using congr_fun h 0)

end AppendixDIMEX222

end Papers.arxiv_2204_03682
