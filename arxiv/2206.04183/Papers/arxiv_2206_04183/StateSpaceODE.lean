module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongmin Song, Xiaoran Zhang, Sascha
   Eisenträger, Ankit Ankit, "High-order implicit time integration scheme with controllable
   numerical dissipation based on mixed-order Padé expansions", arXiv:2206.04183,
   https://arxiv.org/abs/2206.04183, DOI: https://doi.org/10.1016/j.compstruc.2023.107071.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.ForcedLinear
public import Papers.arxiv_2206_04183.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Dimensionless State-Space ODE, Exact Duhamel Solution, and Midpoint Forcing Expansion

Exact reformulation inside `namespace Papers.arxiv_2206_04183` of the forced second-order
structural dynamics equation $\mathbf{M}\ddot{\mathbf{u}}(t) + \mathbf{C}\dot{\mathbf{u}}(t) +
\mathbf{K}\mathbf{u}(t) = \mathbf{f}(t)$ as a first-order state-space system in dimensionless
step time $t(s) = t_0 + s \Delta t$, together with its exact Duhamel variation-of-constants
solution and midpoint-centered polynomial forcing expansion
$\mathbf{F}(s) = \sum_{k=0}^{p_{\mathrm{f}}} (s - 1/2)^k \tilde{\mathbf{F}}^{(k)}$ with
recursive integration matrices $\mathbf{B}_k$:

* **Dimensionless time derivatives and first-order equivalence**: chain rule
  `hasDerivAt_comp_dimensionlessTime`, dimensionless equation of motion
  `IsSecondOrderForcedODE.dimensionless_eq`, state-space derivative
  `hasDerivAt_stateSpaceVector_dimensionless`, and full two-way equivalence
  `isSecondOrderForcedODE_iff_stateSpaceODE`.
* **Exact Duhamel state-space solution**: `stateSpaceDuhamel`, its factored exponential integral
  representation `stateSpaceDuhamel_eq_exp_integral`, two-way equivalence with
  `NumericalAnalysis.IsSemilinearMatrixODESolution` for continuous forcing
  (`isSemilinearMatrixODESolution_stateSpaceDuhamel`,
  `eq_stateSpaceDuhamel_of_isSemilinearMatrixODESolution`,
  `isSemilinearMatrixODESolution_iff_eq_stateSpaceDuhamel`), and direct solution formula
  `stateSpaceVector_eq_stateSpaceDuhamel`.
* **Midpoint polynomial forcing matrices $\mathbf{B}_k$ and Duhamel specialization**:
  `expForcingMatrix`, $\varphi$-series expansion `expForcingMatrix_eq_sum_phiSeries`, commutation
  `commute_expForcingMatrix`, base case `expForcingMatrix_zero` /
  `expForcingMatrix_zero_eq_inv_mul`, recurrences `mul_expForcingMatrix_succ` /
  `expForcingMatrix_succ_eq_inv_mul`, and exact step-end polynomial response
  `duhamel_polyMidpoint_eq` and `stateSpaceDuhamel_one_of_polyMidpoint`.
* **Coupled 2-DOF structural benchmarks**: non-vacuous instantiations on `coupledMassTwo`,
  `coupledDampTwo`, and `coupledStiffTwo` (`exists_stateSpaceODE_coupledTwo`,
  `exists_not_stateSpaceODE_coupledTwo`, `isSecondOrderForcedODE_coupledTwo_stateSpaceDuhamel`,
  and `coupledTwo_duhamel_polyMidpoint_eq`).

## Main declarations

* `hasDerivAt_comp_dimensionlessTime`, `IsSecondOrderForcedODE.dimensionless_eq`,
  `hasDerivAt_stateSpaceVector_dimensionless`, `isSecondOrderForcedODE_iff_stateSpaceODE`.
* `stateSpaceDuhamel`, `stateSpaceDuhamel_def`, `stateSpaceDuhamel_zero`,
  `stateSpaceDuhamel_zero_forcing`, `stateSpaceDuhamel_eq_exp_integral`,
  `isSemilinearMatrixODESolution_stateSpaceDuhamel`,
  `eq_stateSpaceDuhamel_of_isSemilinearMatrixODESolution`,
  `isSemilinearMatrixODESolution_iff_eq_stateSpaceDuhamel`, `stateSpaceVector_eq_stateSpaceDuhamel`.
* `expForcingMatrix`, `expForcingMatrix_def`, `expForcingMatrix_mulVec_eq_integral`,
  `commute_expForcingMatrix`, `commute_expForcingMatrix_self`, `expForcingMatrix_eq_sum_phiSeries`,
  `expForcingMatrix_zero`, `mul_expForcingMatrix_zero`, `expForcingMatrix_zero_eq_inv_mul`,
  `mul_expForcingMatrix_succ`, `expForcingMatrix_succ_eq_inv_mul`,
  `mul_expForcingMatrix_of_one_le`, `expForcingMatrix_eq_inv_mul_of_one_le`,
  `duhamel_polyMidpoint_eq`, `stateSpaceDuhamel_one_of_polyMidpoint`.
* `exists_stateSpaceODE_coupledTwo`, `exists_not_stateSpaceODE_coupledTwo`,
  `isSecondOrderForcedODE_coupledTwo_stateSpaceDuhamel`, `coupledTwo_duhamel_polyMidpoint_eq`.

## Source correspondence

`HighOrderTimeIntgNumDamping.tex` (`arXiv:2206.04183`),
Section `\label{sec:Summary-time-stepping-schemes}`:
* `\label{eq:velocity in dimensionless time}`,
  `\label{eq:eqn of motion in dimensionless}` (lines 280–290):
  `hasDerivAt_comp_dimensionlessTime`, `IsSecondOrderForcedODE.dimensionless_eq`.
* `\label{eq:1st order ODE}` (lines 301–317):
  `hasDerivAt_stateSpaceVector_dimensionless`, `isSecondOrderForcedODE_iff_stateSpaceODE`.
* `\label{eq:general solution}` (lines 322–324):
  `stateSpaceDuhamel`, `stateSpaceDuhamel_eq_exp_integral`,
  `isSemilinearMatrixODESolution_stateSpaceDuhamel`,
  `eq_stateSpaceDuhamel_of_isSemilinearMatrixODESolution`, `stateSpaceVector_eq_stateSpaceDuhamel`.
* `\label{eq:ForceExpansion}`, `\label{eq:sol s=00003D1}` (lines 328–334):
  `duhamel_polyMidpoint_eq`, `stateSpaceDuhamel_one_of_polyMidpoint`.
* `\label{eq:intergrationExpmI}`, `\label{eq:integrationExpm0}` (lines 338–343):
  `expForcingMatrix`, `expForcingMatrix_zero`, `mul_expForcingMatrix_zero`,
  `expForcingMatrix_zero_eq_inv_mul`, `mul_expForcingMatrix_succ`,
  `expForcingMatrix_succ_eq_inv_mul`, `mul_expForcingMatrix_of_one_le`,
  `expForcingMatrix_eq_inv_mul_of_one_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory NormedSpace NumericalAnalysis
open scoped Matrix

namespace Papers.arxiv_2206_04183

/-! ### Dimensionless Time Derivatives and Second-Order to First-Order Equivalence -/

section DimensionlessStateSpace

/-- Chain rule in dimensionless step time $t(s) = t_0 + s \Delta t$: if `u` has derivative `v` at
`dimensionlessTime t0 dt s`, then `r ↦ u (dimensionlessTime t0 dt r)` has derivative `dt • v` at
`s`. -/
theorem hasDerivAt_comp_dimensionlessTime {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {v : E} {t0 dt s : ℝ} (hu : HasDerivAt u v (dimensionlessTime t0 dt s)) :
    HasDerivAt (fun r : ℝ ↦ u (dimensionlessTime t0 dt r)) (dt • v) s :=
  hu.scomp s (hasDerivAt_dimensionlessTime t0 dt s)

variable {n : Type*} [Fintype n]

/-- Dimensionless-time form of a forced second-order ODE: any solution pair `(u, v)` of
`IsSecondOrderForcedODE M C K f u v` satisfies the scaled velocity and acceleration derivative
laws and $\mathbf{M}(\Delta t^2 \mathbf{a}) + \Delta t \mathbf{C}(\Delta t \mathbf{v}) +
\Delta t^2 \mathbf{K}\mathbf{u} = \Delta t^2 \mathbf{f}$ at every `s : ℝ`. -/
theorem IsSecondOrderForcedODE.dimensionless_eq {M C K : Matrix n n ℝ} {f u v : ℝ → n → ℝ}
    (h : IsSecondOrderForcedODE M C K f u v) (t0 dt s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ u (dimensionlessTime t0 dt r))
        (dt • v (dimensionlessTime t0 dt s)) s ∧
      ∃ a : n → ℝ,
        HasDerivAt (fun r : ℝ ↦ v (dimensionlessTime t0 dt r)) (dt • a) s ∧
        HasDerivAt (fun r : ℝ ↦ dt • v (dimensionlessTime t0 dt r)) (dt ^ 2 • a) s ∧
        M *ᵥ (dt ^ 2 • a) + dt • (C *ᵥ (dt • v (dimensionlessTime t0 dt s))) +
          dt ^ 2 • (K *ᵥ u (dimensionlessTime t0 dt s)) =
          dt ^ 2 • f (dimensionlessTime t0 dt s) := by
  obtain ⟨hu, a, hv, heq⟩ :=
    (isSecondOrderForcedODE_iff M C K f u v).mp h (dimensionlessTime t0 dt s)
  refine ⟨hasDerivAt_comp_dimensionlessTime hu, a, hasDerivAt_comp_dimensionlessTime hv, ?_, ?_⟩
  · exact ((hasDerivAt_comp_dimensionlessTime hv).fun_const_smul dt).congr_deriv
      (by rw [smul_smul, sq])
  · have heq_smul := congrArg (dt ^ 2 • ·) heq
    simp only [smul_add, Matrix.mulVec_smul, smul_smul] at heq_smul ⊢
    rw [show dt * dt = dt ^ 2 by ring]
    exact heq_smul

variable [DecidableEq n]

private lemma stateSpaceMatrix_mulVec_stateSpaceVector_add_force
    (M C K : Matrix n n ℝ) (dt : ℝ) (v₀ u₀ f₀ : n → ℝ) :
    stateSpaceMatrix M C K dt *ᵥ stateSpaceVector dt v₀ u₀ + stateSpaceForce M dt f₀ =
      Sum.elim (dt ^ 2 • (M⁻¹ *ᵥ (f₀ - C *ᵥ v₀ - K *ᵥ u₀))) (dt • v₀) := by
  rw [stateSpaceVector_def, stateSpaceMatrix_mulVec, stateSpaceForce_def]
  ext (i | i)
  · simp only [Pi.add_apply, Sum.elim_inl, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_smul, Matrix.mulVec_sub]
    ring
  · simp

/-- Forward first-order state-space derivative: when `M` is invertible, any solution pair
`(u, v)` of `IsSecondOrderForcedODE M C K f u v` yields a state vector
`s ↦ stateSpaceVector dt (v (dimensionlessTime t0 dt s)) (u (dimensionlessTime t0 dt s))`
solving the first-order ODE `z'(s) = A *ᵥ z(s) + F(s)` for every step size `dt : ℝ`. -/
theorem hasDerivAt_stateSpaceVector_dimensionless {M C K : Matrix n n ℝ} (hM : IsUnit M)
    {f u v : ℝ → n → ℝ} (h : IsSecondOrderForcedODE M C K f u v) (t0 dt s : ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ stateSpaceVector dt (v (dimensionlessTime t0 dt r))
        (u (dimensionlessTime t0 dt r)))
      (stateSpaceMatrix M C K dt *ᵥ
          stateSpaceVector dt (v (dimensionlessTime t0 dt s))
            (u (dimensionlessTime t0 dt s)) +
        stateSpaceForce M dt (f (dimensionlessTime t0 dt s)))
      s := by
  have hu := hasDerivAt_comp_dimensionlessTime
    ((isSecondOrderForcedODE_iff M C K f u v).mp h (dimensionlessTime t0 dt s)).1
  have hv := hasDerivAt_comp_dimensionlessTime
    (h.hasDerivAt_vel hM (dimensionlessTime t0 dt s))
  rw [stateSpaceMatrix_mulVec_stateSpaceVector_add_force, hasDerivAt_pi]
  rw [hasDerivAt_pi] at hu hv
  rintro (i | i)
  · have hvi := (hv i).const_mul dt
    simpa only [stateSpaceVector_inl, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      ← sq] using hvi
  · simpa only [stateSpaceVector_inr, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] using hu i

/-- Equivalence between the classical second-order structural dynamics ODE
`IsSecondOrderForcedODE M C K f u v` and the dimensionless-time first-order state-space ODE
`IsSemilinearMatrixODESolution (stateSpaceMatrix M C K dt) ...` whenever `M` is invertible and
`dt ≠ 0`. -/
theorem isSecondOrderForcedODE_iff_stateSpaceODE {M C K : Matrix n n ℝ} (hM : IsUnit M)
    {f u v : ℝ → n → ℝ} (t0 : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    IsSecondOrderForcedODE M C K f u v ↔
      IsSemilinearMatrixODESolution (stateSpaceMatrix M C K dt)
        (fun s _ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt s)))
        (fun s ↦ stateSpaceVector dt (v (dimensionlessTime t0 dt s))
          (u (dimensionlessTime t0 dt s))) := by
  constructor
  · intro h
    rw [isSemilinearMatrixODESolution_iff]
    intro s
    exact hasDerivAt_stateSpaceVector_dimensionless hM h t0 dt s
  · intro hz
    rw [isSemilinearMatrixODESolution_iff] at hz
    rw [isSecondOrderForcedODE_iff]
    intro t
    let s : ℝ := (t - t0) / dt
    have hts : dimensionlessTime t0 dt s = t := by
      rw [dimensionlessTime_def]
      dsimp only [s]
      rw [div_mul_cancel₀ _ hdt, add_sub_cancel]
    have hinv_deriv : HasDerivAt (fun r : ℝ ↦ (r - t0) / dt) dt⁻¹ t :=
      (((hasDerivAt_id' t).sub_const t0).div_const dt).congr_deriv (one_div dt)
    have hzs := hz s
    rw [stateSpaceMatrix_mulVec_stateSpaceVector_add_force, hts, hasDerivAt_pi] at hzs
    refine ⟨?_, M⁻¹ *ᵥ (f t - C *ᵥ v t - K *ᵥ u t), ?_, ?_⟩
    · rw [hasDerivAt_pi]
      intro i
      have hcomp := (hzs (Sum.inr i)).scomp t hinv_deriv
      change HasDerivAt (fun r : ℝ ↦ stateSpaceVector dt
          (v (dimensionlessTime t0 dt ((r - t0) / dt)))
          (u (dimensionlessTime t0 dt ((r - t0) / dt))) (Sum.inr i)) _ t at hcomp
      have hfun : (fun r : ℝ ↦ stateSpaceVector dt (v (dimensionlessTime t0 dt ((r - t0) / dt)))
            (u (dimensionlessTime t0 dt ((r - t0) / dt))) (Sum.inr i)) =
          fun r : ℝ ↦ u r i := by
        ext r
        rw [stateSpaceVector_inr, dimensionlessTime_def, div_mul_cancel₀ _ hdt, add_sub_cancel]
      rw [hfun] at hcomp
      refine hcomp.congr_deriv ?_
      simp [inv_mul_cancel_left₀ hdt]
    · rw [hasDerivAt_pi]
      intro i
      have hcomp := ((hzs (Sum.inl i)).scomp t hinv_deriv).const_mul dt⁻¹
      change HasDerivAt (fun r : ℝ ↦ dt⁻¹ * stateSpaceVector dt
          (v (dimensionlessTime t0 dt ((r - t0) / dt)))
          (u (dimensionlessTime t0 dt ((r - t0) / dt))) (Sum.inl i)) _ t at hcomp
      have hfun : (fun r : ℝ ↦ dt⁻¹ * stateSpaceVector dt
            (v (dimensionlessTime t0 dt ((r - t0) / dt)))
            (u (dimensionlessTime t0 dt ((r - t0) / dt))) (Sum.inl i)) =
          fun r : ℝ ↦ v r i := by
        ext r
        rw [stateSpaceVector_inl, dimensionlessTime_def, div_mul_cancel₀ _ hdt, add_sub_cancel,
          inv_mul_cancel_left₀ hdt]
      rw [hfun] at hcomp
      refine hcomp.congr_deriv ?_
      simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, sq]
      field_simp
    · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
        Matrix.one_mulVec]
      abel

end DimensionlessStateSpace

/-! ### Exact Duhamel State-Space Solution -/

section StateSpaceDuhamel

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_exp_smul_mulVec_local {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) {g : ℝ → m → ℝ} (hg : Continuous g) :
    Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • A) *ᵥ g τ := by
  open scoped Matrix.Norms.Operator in
  have hexp : Continuous fun τ : ℝ ↦ NormedSpace.exp (τ • A) :=
    (differentiable_exp_smul_const ℝ A).continuous
  exact continuous_pi fun i ↦
    continuous_finsetSum _ fun l _ ↦ (hexp.matrix_elem i l).mul ((continuous_apply l).comp hg)

private lemma continuous_stateSpaceForce_comp (M : Matrix n n ℝ) {f : ℝ → n → ℝ}
    (hf : Continuous f) (t0 dt : ℝ) :
    Continuous fun τ : ℝ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt τ)) := by
  have hcomp : Continuous fun τ : ℝ ↦ f (dimensionlessTime t0 dt τ) :=
    hf.comp (by rw [show dimensionlessTime t0 dt = fun τ ↦ t0 + τ * dt from
      funext (dimensionlessTime_def t0 dt)]; fun_prop)
  refine continuous_pi ?_
  rintro (i | i)
  · simp_rw [stateSpaceForce_inl, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact continuous_const.mul
      (continuous_finsetSum _ fun l _ ↦ continuous_const.mul ((continuous_apply l).comp hcomp))
  · simp_rw [stateSpaceForce_inr]
    exact continuous_const

private lemma exp_smul_mul_exp_smul_local {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (a b : ℝ) :
    NormedSpace.exp (a • A) * NormedSpace.exp (b • A) = NormedSpace.exp ((a + b) • A) := by
  rw [add_smul]
  exact (Matrix.exp_add_of_commute (a • A) (b • A)
    (((Commute.refl A).smul_left a).smul_right b)).symm

private lemma exp_smul_mulVec_intervalIntegral_local {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) (c a b : ℝ) {g : ℝ → m → ℝ} (hg : IntervalIntegrable g volume a b) :
    NormedSpace.exp (c • A) *ᵥ (∫ τ in a..b, g τ) =
      ∫ τ in a..b, NormedSpace.exp (c • A) *ᵥ g τ := by
  let T : (m → ℝ) →L[ℝ] (m → ℝ) :=
    { toLinearMap := Matrix.mulVecLin (NormedSpace.exp (c • A))
      cont := continuous_pi fun i ↦
        continuous_finsetSum _ fun l _ ↦ continuous_const.mul (continuous_apply l) }
  exact (T.intervalIntegral_comp_comm hg).symm

/-- Exact Duhamel variation-of-constants state-space solution at dimensionless time `s` over the
step starting at `t0` with step size `dt` and initial state `z0`. -/
noncomputable def stateSpaceDuhamel (M C K : Matrix n n ℝ) (f : ℝ → n → ℝ)
    (z0 : n ⊕ n → ℝ) (t0 dt s : ℝ) : n ⊕ n → ℝ :=
  matrixForcedLinearDuhamel (stateSpaceMatrix M C K dt)
    (fun τ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt τ))) z0 s

/-- Definitional formula for `stateSpaceDuhamel`. -/
theorem stateSpaceDuhamel_def (M C K : Matrix n n ℝ) (f : ℝ → n → ℝ)
    (z0 : n ⊕ n → ℝ) (t0 dt s : ℝ) :
    stateSpaceDuhamel M C K f z0 t0 dt s =
      matrixForcedLinearDuhamel (stateSpaceMatrix M C K dt)
        (fun τ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt τ))) z0 s := rfl

@[simp, grind =]
theorem stateSpaceDuhamel_zero (M C K : Matrix n n ℝ) (f : ℝ → n → ℝ)
    (z0 : n ⊕ n → ℝ) (t0 dt : ℝ) :
    stateSpaceDuhamel M C K f z0 t0 dt 0 = z0 := by
  rw [stateSpaceDuhamel_def, matrixForcedLinearDuhamel_zero]

@[simp, grind =]
theorem stateSpaceDuhamel_zero_forcing (M C K : Matrix n n ℝ) (z0 : n ⊕ n → ℝ) (t0 dt s : ℝ) :
    stateSpaceDuhamel M C K 0 z0 t0 dt s =
      NormedSpace.exp (s • stateSpaceMatrix M C K dt) *ᵥ z0 := by
  rw [stateSpaceDuhamel_def,
    show (fun τ : ℝ ↦ stateSpaceForce M dt ((0 : ℝ → n → ℝ) (dimensionlessTime t0 dt τ))) = 0 from
      funext fun _ ↦ stateSpaceForce_zero M dt,
    matrixForcedLinearDuhamel_zero_forcing]

/-- Factored exponential Duhamel formula: for continuous forcing `f`,
$\mathbf{z}(s) = e^{s \mathbf{A}} \mathbf{z}_0 + e^{s \mathbf{A}} \int_0^s e^{-\tau \mathbf{A}}
\mathbf{F}(t_0 + \tau \Delta t)\,\mathrm{d}\tau$. -/
theorem stateSpaceDuhamel_eq_exp_integral (M C K : Matrix n n ℝ) {f : ℝ → n → ℝ}
    (hf : Continuous f) (z0 : n ⊕ n → ℝ) (t0 dt s : ℝ) :
    stateSpaceDuhamel M C K f z0 t0 dt s =
      NormedSpace.exp (s • stateSpaceMatrix M C K dt) *ᵥ z0 +
        NormedSpace.exp (s • stateSpaceMatrix M C K dt) *ᵥ
          ∫ τ in (0 : ℝ)..s,
            NormedSpace.exp ((-τ) • stateSpaceMatrix M C K dt) *ᵥ
              stateSpaceForce M dt (f (dimensionlessTime t0 dt τ)) := by
  let A := stateSpaceMatrix M C K dt
  let b : ℝ → n ⊕ n → ℝ := fun τ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt τ))
  have hb_cont : Continuous b := continuous_stateSpaceForce_comp M hf t0 dt
  have hneg_cont : Continuous fun τ : ℝ ↦ NormedSpace.exp ((-τ) • A) *ᵥ b τ := by
    simpa only [neg_smul, ← smul_neg] using continuous_exp_smul_mulVec_local (-A) hb_cont
  rw [stateSpaceDuhamel_def, matrixForcedLinearDuhamel_def]
  congr 1
  rw [exp_smul_mulVec_intervalIntegral_local A s 0 s (hneg_cont.intervalIntegrable 0 s)]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [Matrix.mulVec_mulVec, exp_smul_mul_exp_smul_local, ← sub_eq_add_neg]

/-- When `f` is continuous, `stateSpaceDuhamel M C K f z0 t0 dt` solves the dimensionless-time
first-order state-space ODE everywhere on `ℝ`. -/
theorem isSemilinearMatrixODESolution_stateSpaceDuhamel (M C K : Matrix n n ℝ)
    {f : ℝ → n → ℝ} (hf : Continuous f) (z0 : n ⊕ n → ℝ) (t0 dt : ℝ) :
    IsSemilinearMatrixODESolution (stateSpaceMatrix M C K dt)
      (fun s _ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt s)))
      (stateSpaceDuhamel M C K f z0 t0 dt) := by
  rw [show stateSpaceDuhamel M C K f z0 t0 dt =
    matrixForcedLinearDuhamel (stateSpaceMatrix M C K dt)
      (fun τ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt τ))) z0 from rfl]
  exact isSemilinearMatrixODESolution_matrixForcedLinearDuhamel
    (stateSpaceMatrix M C K dt) (continuous_stateSpaceForce_comp M hf t0 dt) z0

/-- Uniqueness of solutions to the dimensionless-time state-space ODE: when `f` is continuous, any
solution `z` satisfies `z s = stateSpaceDuhamel M C K f (z 0) t0 dt s` for every `s : ℝ`. -/
theorem eq_stateSpaceDuhamel_of_isSemilinearMatrixODESolution {M C K : Matrix n n ℝ}
    {f : ℝ → n → ℝ} (hf : Continuous f) {t0 dt : ℝ} {z : ℝ → n ⊕ n → ℝ}
    (hz : IsSemilinearMatrixODESolution (stateSpaceMatrix M C K dt)
      (fun s _ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt s))) z) (s : ℝ) :
    z s = stateSpaceDuhamel M C K f (z 0) t0 dt s := by
  have hcont : Continuous fun τ : ℝ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt τ)) :=
    continuous_stateSpaceForce_comp M hf t0 dt
  have hduh := ((isSemilinearMatrixODESolution_iff_duhamel (u := z) hcont).mp hz).2 0 s
  simp only [zero_add] at hduh
  rw [stateSpaceDuhamel_def, matrixForcedLinearDuhamel_def]
  exact hduh

/-- Full two-way characterization of solutions to the dimensionless-time first-order state-space
ODE via `stateSpaceDuhamel` when `f` is continuous. -/
theorem isSemilinearMatrixODESolution_iff_eq_stateSpaceDuhamel {M C K : Matrix n n ℝ}
    {f : ℝ → n → ℝ} (hf : Continuous f) {t0 dt : ℝ} {z : ℝ → n ⊕ n → ℝ} :
    IsSemilinearMatrixODESolution (stateSpaceMatrix M C K dt)
        (fun s _ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt s))) z ↔
      ∀ s : ℝ, z s = stateSpaceDuhamel M C K f (z 0) t0 dt s := by
  constructor
  · intro hz s
    exact eq_stateSpaceDuhamel_of_isSemilinearMatrixODESolution hf hz s
  · intro h
    have hz_eq : z = stateSpaceDuhamel M C K f (z 0) t0 dt := funext h
    rw [hz_eq]
    exact isSemilinearMatrixODESolution_stateSpaceDuhamel M C K hf (z 0) t0 dt

/-- Exact Duhamel representation of any classical second-order solution pair `(u, v)` of
`IsSecondOrderForcedODE M C K f u v` when `M` is invertible, `dt ≠ 0`, and `f` is continuous. -/
theorem stateSpaceVector_eq_stateSpaceDuhamel {M C K : Matrix n n ℝ} (hM : IsUnit M)
    {f u v : ℝ → n → ℝ} (hf : Continuous f) (h : IsSecondOrderForcedODE M C K f u v)
    (t0 : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (s : ℝ) :
    stateSpaceVector dt (v (dimensionlessTime t0 dt s)) (u (dimensionlessTime t0 dt s)) =
      stateSpaceDuhamel M C K f (stateSpaceVector dt (v t0) (u t0)) t0 dt s := by
  have hz := (isSecondOrderForcedODE_iff_stateSpaceODE hM t0 hdt).mp h
  simpa only [dimensionlessTime_zero] using
    eq_stateSpaceDuhamel_of_isSemilinearMatrixODESolution hf hz s

end StateSpaceDuhamel

/-! ### Midpoint Polynomial Forcing Expansion and Recursive Matrices $\mathbf{B}_k$ -/

section AlgExpForcing

private noncomputable def algExpForcing {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (a : 𝔸) (k : ℕ) : 𝔸 :=
  ∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((1 - τ) • a)

private lemma algExpForcing_eq_sum_phiSeries {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (a : 𝔸) (k : ℕ) :
    algExpForcing a k =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * (j.factorial : ℝ) * (-1 / 2 : ℝ) ^ (k - j)) •
          phiSeries (j + 1) a := by
  have hrew : (fun τ : ℝ ↦ (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((1 - τ) • a)) =
      fun τ : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * (j.factorial : ℝ) * (-1 / 2 : ℝ) ^ (k - j)) •
          ((τ ^ j / (j.factorial : ℝ)) • NormedSpace.exp ((1 - τ) • a)) := by
    ext τ
    have hpow : (τ - 1 / 2 : ℝ) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose k j : ℝ) * (j.factorial : ℝ) * (-1 / 2 : ℝ) ^ (k - j)) *
            (τ ^ j / (j.factorial : ℝ)) := by
      rw [sub_eq_add_neg, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      field_simp
    rw [hpow, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul]
  rw [algExpForcing, hrew, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_smul, ← phiSeries_succ_eq_integral]
  · intro j _
    exact Continuous.intervalIntegrable
      (continuous_const.smul
        (((continuous_pow j).div_const _).smul
          ((differentiable_exp_smul_const ℝ a).continuous.comp
            (continuous_const.sub continuous_id)))) 0 1

private lemma mul_algExpForcing_succ {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (a : 𝔸) (k : ℕ) :
    a * algExpForcing a (k + 1) =
      ((k + 1 : ℕ) : ℝ) • algExpForcing a k +
        (-1 / 2 : ℝ) ^ (k + 1) • (NormedSpace.exp a - (-1 : ℝ) ^ (k + 1) • (1 : 𝔸)) := by
  let G : ℝ → 𝔸 := fun τ ↦ (τ - 1 / 2 : ℝ) ^ (k + 1) • NormedSpace.exp ((1 - τ) • a)
  let g₁ : ℝ → 𝔸 := fun τ ↦
    ((k + 1 : ℕ) : ℝ) • ((τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((1 - τ) • a))
  let g₂ : ℝ → 𝔸 := fun τ ↦
    a * ((τ - 1 / 2 : ℝ) ^ (k + 1) • NormedSpace.exp ((1 - τ) • a))
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (g₁ τ - g₂ τ) τ := fun τ _ ↦ by
    have hpow : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2 : ℝ) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (τ - 1 / 2 : ℝ) ^ k) τ := by
      simpa using (((hasDerivAt_id' τ).sub_const (1 / 2 : ℝ)).fun_pow (k + 1))
    have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((1 - r) • a))
        (-(a * NormedSpace.exp ((1 - τ) • a))) τ := by
      simpa using (hasDerivAt_exp_smul_const' a (1 - τ)).comp_const_sub 1 τ
    refine (hpow.smul hexp).congr_deriv ?_
    dsimp only [g₁, g₂]
    rw [smul_neg, add_comm, Algebra.mul_smul_comm, smul_smul]
    abel
  have hint1 : IntervalIntegrable g₁ volume 0 1 := by
    have hcont : Continuous g₁ := continuous_const.smul
      (((continuous_id.sub continuous_const).pow k).smul
        ((differentiable_exp_smul_const ℝ a).continuous.comp
          (continuous_const.sub continuous_id)))
    exact hcont.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable g₂ volume 0 1 := by
    have hcont : Continuous g₂ := continuous_const.mul
      (((continuous_id.sub continuous_const).pow (k + 1)).smul
        ((differentiable_exp_smul_const ℝ a).continuous.comp
          (continuous_const.sub continuous_id)))
    exact hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hint_g1 : ∫ τ in (0 : ℝ)..1, g₁ τ = ((k + 1 : ℕ) : ℝ) • algExpForcing a k := by
    dsimp only [g₁]
    rw [intervalIntegral.integral_smul, algExpForcing]
  have hint_g2 : ∫ τ in (0 : ℝ)..1, g₂ τ = a * algExpForcing a (k + 1) := by
    let L : 𝔸 →L[ℝ] 𝔸 :=
      { toLinearMap :=
          { toFun := fun x ↦ a * x
            map_add' := mul_add a
            map_smul' := fun c x ↦ Algebra.mul_smul_comm c a x }
        cont := continuous_const.mul continuous_id }
    have hint_core : IntervalIntegrable
        (fun τ : ℝ ↦ (τ - 1 / 2 : ℝ) ^ (k + 1) • NormedSpace.exp ((1 - τ) • a)) volume 0 1 :=
      Continuous.intervalIntegrable
        (((continuous_id.sub continuous_const).pow (k + 1)).smul
          ((differentiable_exp_smul_const ℝ a).continuous.comp
            (continuous_const.sub continuous_id))) 0 1
    exact L.intervalIntegral_comp_comm hint_core
  rw [hint_g1, hint_g2] at hftc
  have hbd : G 1 - G 0 =
      -((-1 / 2 : ℝ) ^ (k + 1) • (NormedSpace.exp a - (-1 : ℝ) ^ (k + 1) • (1 : 𝔸))) := by
    dsimp only [G]
    rw [sub_self, zero_smul, NormedSpace.exp_zero, sub_zero, one_smul, smul_sub, smul_smul]
    have h1 : (1 - 1 / 2 : ℝ) ^ (k + 1) = (-1 / 2 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]
      norm_num
    have h0 : (0 - 1 / 2 : ℝ) ^ (k + 1) = (-1 / 2 : ℝ) ^ (k + 1) := by
      norm_num
    rw [h1, h0]
    abel
  rw [hbd] at hftc
  rw [eq_comm, ← sub_eq_zero]
  calc ((k + 1 : ℕ) : ℝ) • algExpForcing a k +
        (-1 / 2 : ℝ) ^ (k + 1) • (NormedSpace.exp a - (-1 : ℝ) ^ (k + 1) • (1 : 𝔸)) -
        a * algExpForcing a (k + 1)
      = (((k + 1 : ℕ) : ℝ) • algExpForcing a k - a * algExpForcing a (k + 1)) +
          (-1 / 2 : ℝ) ^ (k + 1) • (NormedSpace.exp a - (-1 : ℝ) ^ (k + 1) • (1 : 𝔸)) := by
        abel
    _ = 0 := by rw [hftc, neg_add_cancel]

end AlgExpForcing

section MidpointForcingMatrices

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- Midpoint-centered Duhamel forcing matrix
$\mathbf{B}_k(\mathbf{A}) = e^{\mathbf{A}} \int_0^1 (\tau - 1/2)^k e^{-\tau \mathbf{A}}\,
\mathrm{d}\tau$ defined entrywise without exposing matrix norm instances. -/
noncomputable def expForcingMatrix (A : Matrix m m ℝ) (k : ℕ) : Matrix m m ℝ :=
  NormedSpace.exp A *
    Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k * NormedSpace.exp ((-τ) • A) i j

/-- Definitional entrywise integral formula for `expForcingMatrix`. -/
theorem expForcingMatrix_def (A : Matrix m m ℝ) (k : ℕ) :
    expForcingMatrix A k =
      NormedSpace.exp A *
        Matrix.of fun i j ↦
          ∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k * NormedSpace.exp ((-τ) • A) i j := rfl

private lemma expForcingMatrix_eq_algExpForcing (A : Matrix m m ℝ) (k : ℕ) :
    open scoped Matrix.Norms.Operator in
    expForcingMatrix A k = algExpForcing A k := by
  open scoped Matrix.Norms.Operator in
  let _ : ENormedAddMonoid (Matrix m m ℝ) := NormedAddGroup.toENormedAddMonoid
  open scoped Matrix.Norms.Operator in
  have hint_neg : IntervalIntegrable
      (fun τ : ℝ ↦ (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A)) volume 0 1 := by
    have hcont : Continuous fun τ : ℝ ↦
        (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A) :=
      ((continuous_id.sub continuous_const).pow k).smul
        ((differentiable_exp_smul_const ℝ A).continuous.comp continuous_neg)
    exact hcont.intervalIntegrable 0 1
  open scoped Matrix.Norms.Operator in
  have hof : Matrix.of (fun i j ↦
        ∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k * NormedSpace.exp ((-τ) • A) i j) =
      ∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A) := by
    ext i j
    let e : Matrix m m ℝ →L[ℝ] ℝ :=
      { toLinearMap :=
          { toFun := fun M ↦ M i j
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        cont := continuous_id.matrix_elem i j }
    calc Matrix.of (fun i j ↦
            ∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k * NormedSpace.exp ((-τ) • A) i j) i j
        = ∫ τ in (0 : ℝ)..1, e ((τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A)) := by
            rw [Matrix.of_apply]
            exact intervalIntegral.integral_congr fun τ _ ↦ rfl
      _ = e (∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A)) :=
            e.intervalIntegral_comp_comm hint_neg
      _ = (∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A)) i j := rfl
  open scoped Matrix.Norms.Operator in
  let L : Matrix m m ℝ →L[ℝ] Matrix m m ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix m m ℝ) (NormedSpace.exp A)
  open scoped Matrix.Norms.Operator in
  calc expForcingMatrix A k
      = L (∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A)) := by
          rw [expForcingMatrix_def, hof]; rfl
    _ = ∫ τ in (0 : ℝ)..1, L ((τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A)) :=
          (L.intervalIntegral_comp_comm hint_neg).symm
    _ = algExpForcing A k := by
          rw [algExpForcing]
          refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          change NormedSpace.exp A * ((τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((-τ) • A)) = _
          rw [Algebra.mul_smul_comm]
          congr 1
          nth_rw 1 [← one_smul ℝ A]
          change NormedSpace.exp ((1 : ℝ) • A) * NormedSpace.exp ((-τ) • A) =
            NormedSpace.exp ((1 - τ) • A)
          rw [exp_smul_mul_exp_smul_local, ← sub_eq_add_neg]

/-- Action of `expForcingMatrix A k` as a Bochner integral in `m → ℝ`:
$\mathbf{B}_k(\mathbf{A}) \mathbf{v} = \int_0^1 (\tau - 1/2)^k e^{(1-\tau)\mathbf{A}}
\mathbf{v}\,\mathrm{d}\tau$. -/
theorem expForcingMatrix_mulVec_eq_integral (A : Matrix m m ℝ) (k : ℕ) (v : m → ℝ) :
    expForcingMatrix A k *ᵥ v =
      ∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k • (NormedSpace.exp ((1 - τ) • A) *ᵥ v) := by
  open scoped Matrix.Norms.Operator in
  let _ : ENormedAddMonoid (Matrix m m ℝ) := NormedAddGroup.toENormedAddMonoid
  open scoped Matrix.Norms.Operator in
  let L : Matrix m m ℝ →L[ℝ] (m → ℝ) :=
    { toLinearMap :=
        { toFun := fun M ↦ M *ᵥ v
          map_add' := fun M N ↦ Matrix.add_mulVec M N v
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
      cont := continuous_pi fun i ↦
        continuous_finsetSum _ fun l _ ↦ (continuous_id.matrix_elem i l).mul continuous_const }
  open scoped Matrix.Norms.Operator in
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ (τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((1 - τ) • A)) volume 0 1 :=
    Continuous.intervalIntegrable
      (((continuous_id.sub continuous_const).pow k).smul
        ((differentiable_exp_smul_const ℝ A).continuous.comp
          (continuous_const.sub continuous_id))) 0 1
  open scoped Matrix.Norms.Operator in
  calc expForcingMatrix A k *ᵥ v
      = L (algExpForcing A k) := congrArg L (expForcingMatrix_eq_algExpForcing A k)
    _ = ∫ τ in (0 : ℝ)..1, L ((τ - 1 / 2 : ℝ) ^ k • NormedSpace.exp ((1 - τ) • A)) :=
        (L.intervalIntegral_comp_comm hint).symm
    _ = ∫ τ in (0 : ℝ)..1, (τ - 1 / 2 : ℝ) ^ k • (NormedSpace.exp ((1 - τ) • A) *ᵥ v) :=
        intervalIntegral.integral_congr fun τ _ ↦ L.map_smul _ _

/-- Binomial expansion of `expForcingMatrix A k` as a finite linear combination of entire
$\varphi$-series matrices $\varphi_{j+1}(\mathbf{A})$ for $0 \le j \le k$. -/
theorem expForcingMatrix_eq_sum_phiSeries (A : Matrix m m ℝ) (k : ℕ) :
    expForcingMatrix A k =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * (j.factorial : ℝ) * (-1 / 2 : ℝ) ^ (k - j)) •
          phiSeries (j + 1) A := by
  open scoped Matrix.Norms.Operator in
  exact (expForcingMatrix_eq_algExpForcing A k).trans (algExpForcing_eq_sum_phiSeries A k)

/-- If `A` commutes with `B`, then `expForcingMatrix A k` commutes with `B`. -/
theorem commute_expForcingMatrix (A : Matrix m m ℝ) (k : ℕ) {B : Matrix m m ℝ}
    (h : Commute A B) : Commute (expForcingMatrix A k) B := by
  rw [expForcingMatrix_eq_sum_phiSeries]
  exact Commute.sum_left _ _ _ fun j _ ↦ (matrix_commute_phiSeries (j + 1) h).smul_left _

/-- Every forcing matrix `expForcingMatrix A k` commutes with `A`. -/
theorem commute_expForcingMatrix_self (A : Matrix m m ℝ) (k : ℕ) :
    Commute (expForcingMatrix A k) A :=
  commute_expForcingMatrix A k (Commute.refl A)

/-- Zeroth midpoint forcing matrix: $\mathbf{B}_0(\mathbf{A}) = \varphi_1(\mathbf{A})$. -/
@[simp, grind =]
theorem expForcingMatrix_zero (A : Matrix m m ℝ) : expForcingMatrix A 0 = phiSeries 1 A := by
  rw [expForcingMatrix_eq_sum_phiSeries]
  simp

/-- Invertibility-free identity for the zeroth forcing matrix:
$\mathbf{A} \mathbf{B}_0(\mathbf{A}) = e^{\mathbf{A}} - \mathbf{I}$. -/
theorem mul_expForcingMatrix_zero (A : Matrix m m ℝ) :
    A * expForcingMatrix A 0 = NormedSpace.exp A - 1 := by
  rw [expForcingMatrix_zero, matrix_mul_phiSeries_succ 0 A, matrix_phiSeries_zero]
  simp

/-- Explicit inverse formula for the zeroth forcing matrix when `A` is invertible:
$\mathbf{B}_0(\mathbf{A}) = \mathbf{A}^{-1} (e^{\mathbf{A}} - \mathbf{I})$. -/
theorem expForcingMatrix_zero_eq_inv_mul {A : Matrix m m ℝ} (hA : IsUnit A) :
    expForcingMatrix A 0 = A⁻¹ * (NormedSpace.exp A - 1) := by
  rw [← mul_expForcingMatrix_zero A, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]

/-- Invertibility-free recursive identity for the midpoint forcing matrices:
$\mathbf{A} \mathbf{B}_{k+1}(\mathbf{A}) = (k + 1) \mathbf{B}_k(\mathbf{A}) +
(-1/2)^{k+1} (e^{\mathbf{A}} - (-1)^{k+1} \mathbf{I})$. -/
theorem mul_expForcingMatrix_succ (A : Matrix m m ℝ) (k : ℕ) :
    A * expForcingMatrix A (k + 1) =
      ((k + 1 : ℕ) : ℝ) • expForcingMatrix A k +
        (-1 / 2 : ℝ) ^ (k + 1) • (NormedSpace.exp A - (-1 : ℝ) ^ (k + 1) • 1) := by
  open scoped Matrix.Norms.Operator in
  have h : A * algExpForcing A (k + 1) =
      ((k + 1 : ℕ) : ℝ) • algExpForcing A k +
        (-1 / 2 : ℝ) ^ (k + 1) • (NormedSpace.exp A - (-1 : ℝ) ^ (k + 1) • (1 : Matrix m m ℝ)) :=
    mul_algExpForcing_succ A k
  open scoped Matrix.Norms.Operator in
  rw [← expForcingMatrix_eq_algExpForcing, ← expForcingMatrix_eq_algExpForcing] at h
  exact h

/-- Explicit inverse recursive formula for the midpoint forcing matrices when `A` is invertible:
$\mathbf{B}_{k+1}(\mathbf{A}) = \mathbf{A}^{-1} \left((k + 1) \mathbf{B}_k(\mathbf{A}) +
(-1/2)^{k+1} (e^{\mathbf{A}} - (-1)^{k+1} \mathbf{I})\right)$. -/
theorem expForcingMatrix_succ_eq_inv_mul {A : Matrix m m ℝ} (hA : IsUnit A) (k : ℕ) :
    expForcingMatrix A (k + 1) =
      A⁻¹ * (((k + 1 : ℕ) : ℝ) • expForcingMatrix A k +
        (-1 / 2 : ℝ) ^ (k + 1) • (NormedSpace.exp A - (-1 : ℝ) ^ (k + 1) • 1)) := by
  rw [← mul_expForcingMatrix_succ A k, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]

/-- Invertibility-free recursive identity indexed by `k ≥ 1`:
$\mathbf{A} \mathbf{B}_k(\mathbf{A}) = k \mathbf{B}_{k-1}(\mathbf{A}) +
(-1/2)^k (e^{\mathbf{A}} - (-1)^k \mathbf{I})$. -/
theorem mul_expForcingMatrix_of_one_le (A : Matrix m m ℝ) {k : ℕ} (hk : 1 ≤ k) :
    A * expForcingMatrix A k =
      (k : ℝ) • expForcingMatrix A (k - 1) +
        (-1 / 2 : ℝ) ^ k • (NormedSpace.exp A - (-1 : ℝ) ^ k • 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using mul_expForcingMatrix_succ A j

/-- Explicit inverse recursive formula indexed by `k ≥ 1` when `A` is invertible:
$\mathbf{B}_k(\mathbf{A}) = \mathbf{A}^{-1} \left(k \mathbf{B}_{k-1}(\mathbf{A}) +
(-1/2)^k (e^{\mathbf{A}} - (-1)^k \mathbf{I})\right)$. -/
theorem expForcingMatrix_eq_inv_mul_of_one_le {A : Matrix m m ℝ} (hA : IsUnit A)
    {k : ℕ} (hk : 1 ≤ k) :
    expForcingMatrix A k =
      A⁻¹ * ((k : ℝ) • expForcingMatrix A (k - 1) +
        (-1 / 2 : ℝ) ^ k • (NormedSpace.exp A - (-1 : ℝ) ^ k • 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using expForcingMatrix_succ_eq_inv_mul hA j

/-- Exact step-end Duhamel response at $s = 1$ for any forcing `F` agreeing on $[0, 1]$ with a
midpoint-centered polynomial $\sum_{k=0}^{p_{\mathrm{f}}} (\tau - 1/2)^k \tilde{\mathbf{F}}^{(k)}$:
$e^{\mathbf{A}} \mathbf{z}_0 + \int_0^1 e^{(1-\tau)\mathbf{A}} \mathbf{F}(\tau)\,\mathrm{d}\tau
= e^{\mathbf{A}} \mathbf{z}_0 + \sum_{k=0}^{p_{\mathrm{f}}} \mathbf{B}_k(\mathbf{A})
\tilde{\mathbf{F}}^{(k)}$. -/
theorem duhamel_polyMidpoint_eq (A : Matrix m m ℝ) (z0 : m → ℝ) (pf : ℕ)
    (F : ℝ → m → ℝ) (Ftilde : ℕ → m → ℝ)
    (hF : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      F τ = ∑ k ∈ Finset.range (pf + 1), (τ - 1 / 2 : ℝ) ^ k • Ftilde k) :
    NormedSpace.exp A *ᵥ z0 + ∫ τ in (0 : ℝ)..1, NormedSpace.exp ((1 - τ) • A) *ᵥ F τ =
      NormedSpace.exp A *ᵥ z0 + ∑ k ∈ Finset.range (pf + 1), expForcingMatrix A k *ᵥ Ftilde k := by
  congr 1
  have hcongr : ∫ τ in (0 : ℝ)..1, NormedSpace.exp ((1 - τ) • A) *ᵥ F τ =
      ∫ τ in (0 : ℝ)..1, ∑ k ∈ Finset.range (pf + 1),
        (τ - 1 / 2 : ℝ) ^ k • (NormedSpace.exp ((1 - τ) • A) *ᵥ Ftilde k) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hτ
    rw [hF τ hτ, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul]
  rw [hcongr, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ (expForcingMatrix_mulVec_eq_integral A k (Ftilde k)).symm
  · intro k _
    open scoped Matrix.Norms.Operator in
    have hexp : Continuous fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • A) :=
      (differentiable_exp_smul_const ℝ A).continuous.comp (continuous_const.sub continuous_id)
    exact Continuous.intervalIntegrable
      (((continuous_id.sub continuous_const).pow k).smul
        (continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
          (hexp.matrix_elem i l).mul continuous_const)) 0 1

/-- Specialization of `duhamel_polyMidpoint_eq` to `stateSpaceDuhamel` at step end $s = 1$ when
the physical forcing `f (dimensionlessTime t0 dt τ)` agrees on $[0, 1]$ with a midpoint-centered
polynomial $\sum_{k=0}^{p_{\mathrm{f}}} (\tau - 1/2)^k \tilde{\mathbf{f}}^{(k)}$. -/
theorem stateSpaceDuhamel_one_of_polyMidpoint {n : Type*} [Fintype n] [DecidableEq n]
    (M C K : Matrix n n ℝ) (f : ℝ → n → ℝ) (z0 : n ⊕ n → ℝ) (t0 dt : ℝ)
    (pf : ℕ) (ftilde : ℕ → n → ℝ)
    (hf : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      f (dimensionlessTime t0 dt τ) =
        ∑ k ∈ Finset.range (pf + 1), (τ - 1 / 2 : ℝ) ^ k • ftilde k) :
    stateSpaceDuhamel M C K f z0 t0 dt 1 =
      NormedSpace.exp (stateSpaceMatrix M C K dt) *ᵥ z0 +
        ∑ k ∈ Finset.range (pf + 1),
          expForcingMatrix (stateSpaceMatrix M C K dt) k *ᵥ stateSpaceForce M dt (ftilde k) := by
  rw [stateSpaceDuhamel_def, matrixForcedLinearDuhamel_def, one_smul]
  refine duhamel_polyMidpoint_eq (stateSpaceMatrix M C K dt) z0 pf
    (fun τ ↦ stateSpaceForce M dt (f (dimensionlessTime t0 dt τ)))
    (fun k ↦ stateSpaceForce M dt (ftilde k)) fun τ hτ ↦ ?_
  rw [hf τ hτ]
  have hsum : ∀ s : Finset ℕ,
      stateSpaceForce M dt (∑ k ∈ s, (τ - 1 / 2 : ℝ) ^ k • ftilde k) =
        ∑ k ∈ s, (τ - 1 / 2 : ℝ) ^ k • stateSpaceForce M dt (ftilde k) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [stateSpaceForce_zero]
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, stateSpaceForce_add, stateSpaceForce_smul, ih,
        Finset.sum_insert hks]
  exact hsum (Finset.range (pf + 1))

end MidpointForcingMatrices

/-! ### Coupled Non-Diagonal 2-DOF Structural Benchmarks -/

section CoupledBenchmarks

/-- Positive state-space ODE witness on the non-commuting SPD `Fin 2` system: for any `t0 : ℝ`
and `dt ≠ 0`, `exists_isSecondOrderForcedODE_coupledTwo` transports to a non-constant solution
of the dimensionless first-order state-space ODE. -/
theorem exists_stateSpaceODE_coupledTwo (t0 : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    ∃ (f u v : ℝ → Fin 2 → ℝ), u 1 ≠ u 0 ∧
      IsSemilinearMatrixODESolution
        (stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo dt)
        (fun s _ ↦ stateSpaceForce coupledMassTwo dt (f (dimensionlessTime t0 dt s)))
        (fun s ↦ stateSpaceVector dt (v (dimensionlessTime t0 dt s))
          (u (dimensionlessTime t0 dt s))) := by
  obtain ⟨f, u, v, hne, hode⟩ := exists_isSecondOrderForcedODE_coupledTwo
  exact ⟨f, u, v, hne,
    (isSecondOrderForcedODE_iff_stateSpaceODE posDef_coupledMassTwo.isUnit t0 hdt).mp hode⟩

/-- Negative state-space ODE witness on the non-commuting SPD `Fin 2` system: for any `t0 : ℝ`
and `dt ≠ 0`, `exists_not_isSecondOrderForcedODE_coupledTwo` yields a continuous trajectory
failing `IsSemilinearMatrixODESolution` for the state-space operator. -/
theorem exists_not_stateSpaceODE_coupledTwo (t0 : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    ∃ (f u v : ℝ → Fin 2 → ℝ), Continuous u ∧ Continuous v ∧
      ¬ IsSemilinearMatrixODESolution
          (stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo dt)
          (fun s _ ↦ stateSpaceForce coupledMassTwo dt (f (dimensionlessTime t0 dt s)))
          (fun s ↦ stateSpaceVector dt (v (dimensionlessTime t0 dt s))
            (u (dimensionlessTime t0 dt s))) := by
  obtain ⟨f, u, v, hcu, hcv, hnot⟩ := exists_not_isSecondOrderForcedODE_coupledTwo
  exact ⟨f, u, v, hcu, hcv, fun hz ↦
    hnot ((isSecondOrderForcedODE_iff_stateSpaceODE posDef_coupledMassTwo.isUnit t0 hdt).mpr hz)⟩

/-- Non-vacuous benchmark connecting the coupled 2-DOF structural witness
`(coupledMassTwo, coupledDampTwo, coupledStiffTwo)` to both the second-order/first-order
equivalence and the exact Duhamel solution `stateSpaceDuhamel`. -/
theorem isSecondOrderForcedODE_coupledTwo_stateSpaceDuhamel (t0 : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    ∃ (f u v : ℝ → Fin 2 → ℝ), u 1 ≠ u 0 ∧ Continuous f ∧
      IsSecondOrderForcedODE coupledMassTwo coupledDampTwo coupledStiffTwo f u v ∧
      IsSemilinearMatrixODESolution
        (stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo dt)
        (fun s _ ↦ stateSpaceForce coupledMassTwo dt (f (dimensionlessTime t0 dt s)))
        (fun s ↦ stateSpaceVector dt (v (dimensionlessTime t0 dt s))
          (u (dimensionlessTime t0 dt s))) ∧
      (∀ s : ℝ, stateSpaceVector dt (v (dimensionlessTime t0 dt s))
          (u (dimensionlessTime t0 dt s)) =
        stateSpaceDuhamel coupledMassTwo coupledDampTwo coupledStiffTwo f
          (stateSpaceVector dt (v t0) (u t0)) t0 dt s) := by
  let v₀ : Fin 2 → ℝ := fun _ ↦ 1
  let u : ℝ → Fin 2 → ℝ := fun t _ ↦ t
  let v : ℝ → Fin 2 → ℝ := fun _ ↦ v₀
  let f : ℝ → Fin 2 → ℝ := fun t ↦ coupledDampTwo *ᵥ v₀ + coupledStiffTwo *ᵥ u t
  have hf_cont : Continuous f := by
    refine continuous_const.add (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul continuous_id
  have hode : IsSecondOrderForcedODE coupledMassTwo coupledDampTwo coupledStiffTwo f u v := by
    rw [isSecondOrderForcedODE_iff]
    intro t
    refine ⟨?_, 0, hasDerivAt_const t v₀, ?_⟩
    · rw [hasDerivAt_pi]
      intro _
      exact hasDerivAt_id' t
    · simp [f, v]
  have hsol := (isSecondOrderForcedODE_iff_stateSpaceODE
    posDef_coupledMassTwo.isUnit t0 hdt).mp hode
  refine ⟨f, u, v, fun h ↦ one_ne_zero (congr_fun h 0), hf_cont, hode, hsol, fun s ↦ ?_⟩
  exact stateSpaceVector_eq_stateSpaceDuhamel posDef_coupledMassTwo.isUnit hf_cont hode t0 hdt s

/-- Concrete benchmark evaluating `duhamel_polyMidpoint_eq`,
`stateSpaceDuhamel_one_of_polyMidpoint`, and the recursive inverse formulas for
`expForcingMatrix` on `stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo 1`. -/
theorem coupledTwo_duhamel_polyMidpoint_eq :
    let A := stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo 1
    let v₀ : Fin 2 → ℝ := fun _ ↦ 1
    let u : ℝ → Fin 2 → ℝ := fun t _ ↦ t
    let f : ℝ → Fin 2 → ℝ := fun t ↦ coupledDampTwo *ᵥ v₀ + coupledStiffTwo *ᵥ u t
    let ftilde : ℕ → Fin 2 → ℝ := fun
      | 0 => coupledDampTwo *ᵥ v₀ + (1 / 2 : ℝ) • (coupledStiffTwo *ᵥ v₀)
      | _ => coupledStiffTwo *ᵥ v₀
    let F : ℝ → Fin 2 ⊕ Fin 2 → ℝ :=
      fun τ ↦ stateSpaceForce coupledMassTwo 1 (f (dimensionlessTime 0 1 τ))
    let Ftilde : ℕ → Fin 2 ⊕ Fin 2 → ℝ :=
      fun k ↦ stateSpaceForce coupledMassTwo 1 (ftilde k)
    let z0 := stateSpaceVector 1 v₀ (u 0)
    NormedSpace.exp A *ᵥ z0 + ∫ τ in (0 : ℝ)..1, NormedSpace.exp ((1 - τ) • A) *ᵥ F τ =
      NormedSpace.exp A *ᵥ z0 +
        (expForcingMatrix A 0 *ᵥ Ftilde 0 + expForcingMatrix A 1 *ᵥ Ftilde 1) ∧
    stateSpaceDuhamel coupledMassTwo coupledDampTwo coupledStiffTwo f z0 0 1 1 =
      NormedSpace.exp A *ᵥ z0 +
        (expForcingMatrix A 0 *ᵥ Ftilde 0 + expForcingMatrix A 1 *ᵥ Ftilde 1) ∧
    expForcingMatrix A 1 =
      A⁻¹ * (expForcingMatrix A 0 + (-1 / 2 : ℝ) • (NormedSpace.exp A + 1)) := by
  intro A v₀ u f ftilde F Ftilde z0
  have hunit : IsUnit A := isUnit_stateSpaceMatrix_coupledTwo one_ne_zero
  have hf_exp : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      f (dimensionlessTime 0 1 τ) =
        ∑ k ∈ Finset.range (1 + 1), (τ - 1 / 2 : ℝ) ^ k • ftilde k := by
    intro τ _
    rw [dimensionlessTime_def, zero_add, mul_one, Finset.sum_range_succ, Finset.sum_range_one]
    have hu_smul : u τ = τ • v₀ := by ext i; simp [u, v₀]
    simp only [f, ftilde, hu_smul, Matrix.mulVec_smul, pow_zero, one_smul, pow_one]
    rw [add_assoc, ← add_smul]
    simp
  have hF_exp : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      F τ = ∑ k ∈ Finset.range (1 + 1), (τ - 1 / 2 : ℝ) ^ k • Ftilde k := by
    intro τ hτ
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h1 := hf_exp τ hτ
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_smul, pow_one] at h1
    dsimp only [F, Ftilde]
    rw [h1, stateSpaceForce_add, stateSpaceForce_smul, pow_zero, one_smul, pow_one]
  refine ⟨?_, ?_, ?_⟩
  · have hpoly := duhamel_polyMidpoint_eq A z0 1 F Ftilde hF_exp
    rwa [Finset.sum_range_succ, Finset.sum_range_one] at hpoly
  · have hduh := stateSpaceDuhamel_one_of_polyMidpoint
      coupledMassTwo coupledDampTwo coupledStiffTwo f z0 0 1 1 ftilde hf_exp
    rwa [Finset.sum_range_succ, Finset.sum_range_one] at hduh
  · have hrec := expForcingMatrix_succ_eq_inv_mul hunit 0
    simpa only [Nat.zero_add, Nat.cast_one, one_smul, pow_one, neg_one_smul,
      sub_neg_eq_add] using hrec

end CoupledBenchmarks

end Papers.arxiv_2206_04183
