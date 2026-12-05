module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Omel'chenko, "Periodic orbits in the
   Ott-Antonsen manifold", arXiv:2206.01481 (v1), https://arxiv.org/abs/2206.01481, DOI:
   https://doi.org/10.1088/1361-6544/aca94c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix
public import Papers.arxiv_2206_01481.MoebiusClassification
public import Papers.arxiv_2206_01481.OttAntonsenModels
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Linear Propagator Lift and Poincaré Maps of Periodic Complex Riccati Equations

This module formalizes the linear `2 × 2` complex ODE lift, the representation of Poincaré return
maps as Möbius transformations on `OnePoint ℂ`, the existence, uniqueness, and stability of
periodic orbits inside the unit disc, and the applications to driven phase oscillators and theta
neurons from Section 3 of Oleh Omel'chenko (*Periodic orbits in the Ott-Antonsen manifold*,
`arXiv:2206.01481v1`), verified under the standard Lean axioms.

## Main declarations

* `riccatiCoeffMatrix`, `riccatiPropagatorMatrix`, `riccatiPropagatorMatrix_det_eq_one`,
  `riccatiPropagatorGL`, `riccatiPoincareMap`: traceless `2 × 2` linear lift, Dyson-series
  fundamental matrix solution in `SL(2, ℂ)`, `GL(2, ℂ)` propagator, and Poincaré return matrix.
* `riccati_quotient_hasDerivAt`, `isComplexRiccatiSolOn_gl2MoebiusEval`, `riccati_uniqueness_Icc`,
  `riccati_uniqueness_univ`, `isComplexRiccatiSolOn_eq_gl2MoebiusEval_on_Icc`: exact
  correspondence between complex Riccati solutions and Möbius flows on `OnePoint ℂ`.
* `exists_riccatiSol_on_Ici_of_isRiccatiDiscInward`,
  `norm_lt_one_on_Icc_of_isRiccatiDiscInwardOn`: global forward existence in `𝕔𝔻` and strict
  preservation of `𝔻` under non-strict boundary inwardness.
* `proposition_sln_of_mapsClosedDiscIntoOpenDisc`, `proposition_sln`, `remark_minus`,
  `proposition_sln_compl_point`: periodic-orbit existence, uniqueness, and attraction under strict
  inwardness, outwardness (via time reversal), and punctured-circle inwardness with a non-unit
  backward orbit.
* `continuous_oscillatorRiccatiCoeffs`, `continuous_thetaNeuronRiccatiCoeffs`,
  `oscillator_poincare_periodic_sol`, `thetaNeuron_poincare_periodic_sol`: specializations to the
  driven phase-oscillator and theta-neuron Ott–Antonsen equations.

## Source correspondence

* Section 3, Eq. (12) (`Def:M`) and Poincaré-map correspondence (lines 300–335):
  `riccatiCoeffMatrix`, `riccatiPropagatorMatrix`, `riccatiPropagatorGL`, `riccatiPoincareMap`,
  `isComplexRiccatiSolOn_gl2MoebiusEval`, `isComplexRiccatiSolOn_eq_gl2MoebiusEval_on_Icc`.
* Section 3, Proposition 3.3 (`Proposition:Sln`): `proposition_sln`.
* Section 3, Remark 3.5 (`Remark:Minus`): `remark_minus`.
* Section 3, Proposition 3.6 (`Proposition:Sln_`): `proposition_sln_compl_point`.
* Section 3, applications to Eqs. (4) and (6) (lines 436–473):
  `oscillator_poincare_periodic_sol`, `thetaNeuron_poincare_periodic_sol`.
-/

@[expose] public section

namespace Papers.arxiv_2206_01481

noncomputable section

open Set Filter Metric Complex
open scoped Topology

/-! ### Linear 2 × 2 Complex Lift and Propagator -/

/-- The traceless `2 × 2` complex matrix lifting `dz/dt = c₀(t) + c₁(t) z + c₂(t) z^2` to the
linear system `du/dt = (c₁/2) u + c₀ v`, `dv/dt = -c₂ u - (c₁/2) v`. -/
def riccatiCoeffMatrix (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![c₁ t / 2, c₀ t], ![-c₂ t, -c₁ t / 2]]

/-- Unfolding formula for `riccatiCoeffMatrix`. -/
lemma riccatiCoeffMatrix_def (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) :
    riccatiCoeffMatrix c₀ c₁ c₂ t = Matrix.of ![![c₁ t / 2, c₀ t], ![-c₂ t, -c₁ t / 2]] :=
  rfl

@[simp]
lemma riccatiCoeffMatrix_apply_00 (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) :
    riccatiCoeffMatrix c₀ c₁ c₂ t 0 0 = c₁ t / 2 := rfl

@[simp]
lemma riccatiCoeffMatrix_apply_01 (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) :
    riccatiCoeffMatrix c₀ c₁ c₂ t 0 1 = c₀ t := rfl

@[simp]
lemma riccatiCoeffMatrix_apply_10 (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) :
    riccatiCoeffMatrix c₀ c₁ c₂ t 1 0 = -c₂ t := rfl

@[simp]
lemma riccatiCoeffMatrix_apply_11 (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) :
    riccatiCoeffMatrix c₀ c₁ c₂ t 1 1 = -c₁ t / 2 := rfl

/-- The lift coefficient matrix `riccatiCoeffMatrix` is traceless at every time. -/
theorem riccatiCoeffMatrix_trace (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) :
    (riccatiCoeffMatrix c₀ c₁ c₂ t).trace = 0 := by
  rw [Matrix.trace_fin_two, riccatiCoeffMatrix_apply_00, riccatiCoeffMatrix_apply_11]
  ring

/-- Continuity of the complex Riccati coefficients implies continuity of `riccatiCoeffMatrix`
in the standard matrix topology. -/
theorem continuous_riccatiCoeffMatrix {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) :
    Continuous (riccatiCoeffMatrix c₀ c₁ c₂) := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · simpa using hc₁.div_const 2
  · simpa using hc₀
  · simpa using hc₂.neg
  · simpa using hc₁.neg.div_const 2

/-- Periodicity of the Riccati coefficients transfers to `riccatiCoeffMatrix`. -/
theorem periodic_riccatiCoeffMatrix {c₀ c₁ c₂ : ℝ → ℂ} {d : ℝ}
    (hp₀ : Function.Periodic c₀ d) (hp₁ : Function.Periodic c₁ d)
    (hp₂ : Function.Periodic c₂ d) :
    Function.Periodic (riccatiCoeffMatrix c₀ c₁ c₂) d := fun t => by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hp₀ t, hp₁ t, hp₂ t]

section FrobeniusPropagator

open scoped Matrix.Norms.Frobenius

private lemma continuous_riccatiCoeffMatrix_frobenius {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) :
    Continuous (riccatiCoeffMatrix c₀ c₁ c₂) :=
  continuous_riccatiCoeffMatrix hc₀ hc₁ hc₂

/-- Fundamental matrix propagator solving `M'(t) = riccatiCoeffMatrix c₀ c₁ c₂ t * M(t)` with
`M(0) = 1`, defined via the left Dyson series under the Frobenius norm. -/
def riccatiPropagatorMatrix (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.dysonSeriesLeft (riccatiCoeffMatrix c₀ c₁ c₂) t

/-- At `t = 0`, the fundamental matrix propagator is the identity matrix. -/
@[simp]
theorem riccatiPropagatorMatrix_zero (c₀ c₁ c₂ : ℝ → ℂ) :
    riccatiPropagatorMatrix c₀ c₁ c₂ 0 = 1 :=
  TauCeti.dysonSeriesLeft_zero _

/-- The fundamental matrix propagator solves the linear matrix ODE `M'(t) = A(t) M(t)`. -/
theorem hasDerivAt_riccatiPropagatorMatrix {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (t : ℝ) :
    HasDerivAt (riccatiPropagatorMatrix c₀ c₁ c₂)
      (riccatiCoeffMatrix c₀ c₁ c₂ t * riccatiPropagatorMatrix c₀ c₁ c₂ t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft (continuous_riccatiCoeffMatrix_frobenius hc₀ hc₁ hc₂) t

/-- Entrywise derivative of `riccatiPropagatorMatrix` without matrix-norm typeclasses. -/
theorem hasDerivAt_riccatiPropagatorMatrix_apply {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => riccatiPropagatorMatrix c₀ c₁ c₂ s i j)
      ((riccatiCoeffMatrix c₀ c₁ c₂ t * riccatiPropagatorMatrix c₀ c₁ c₂ t) i j) t := by
  let ev : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun M => by
        change ‖M i j‖ ≤ 1 * ‖M‖
        rw [one_mul]
        exact Matrix.norm_apply_le_frobenius_norm M i j)
  exact ev.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_riccatiPropagatorMatrix hc₀ hc₁ hc₂ t)

/-- For a periodic Riccati equation, the propagator satisfies `M(t + d) = M(t) * M(d)`. -/
theorem riccatiPropagatorMatrix_add_of_periodic {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) {d : ℝ}
    (hp₀ : Function.Periodic c₀ d) (hp₁ : Function.Periodic c₁ d)
    (hp₂ : Function.Periodic c₂ d) (t : ℝ) :
    riccatiPropagatorMatrix c₀ c₁ c₂ (t + d) =
      riccatiPropagatorMatrix c₀ c₁ c₂ t * riccatiPropagatorMatrix c₀ c₁ c₂ d :=
  TauCeti.dysonSeriesLeft_add_of_periodic
    (continuous_riccatiCoeffMatrix_frobenius hc₀ hc₁ hc₂)
    (periodic_riccatiCoeffMatrix hp₀ hp₁ hp₂) t

/-- For a `d`-periodic Riccati equation, the propagator at `n * d` equals `M(d) ^ n`. -/
theorem riccatiPropagatorMatrix_natCast_mul_of_periodic {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) {d : ℝ}
    (hp₀ : Function.Periodic c₀ d) (hp₁ : Function.Periodic c₁ d)
    (hp₂ : Function.Periodic c₂ d) (n : ℕ) :
    riccatiPropagatorMatrix c₀ c₁ c₂ (n * d) = riccatiPropagatorMatrix c₀ c₁ c₂ d ^ n :=
  TauCeti.dysonSeriesLeft_natCast_mul_of_periodic
    (continuous_riccatiCoeffMatrix_frobenius hc₀ hc₁ hc₂)
    (periodic_riccatiCoeffMatrix hp₀ hp₁ hp₂) n

/-- Time-reversal identity: the propagator of `(fun s => -cₖ (-s))` at `t` equals `M(-t)`. -/
theorem riccatiPropagatorMatrix_neg_coeffs {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (t : ℝ) :
    riccatiPropagatorMatrix (fun s => -c₀ (-s)) (fun s => -c₁ (-s)) (fun s => -c₂ (-s)) t =
      riccatiPropagatorMatrix c₀ c₁ c₂ (-t) := by
  let A_rev := riccatiCoeffMatrix (fun s => -c₀ (-s)) (fun s => -c₁ (-s)) (fun s => -c₂ (-s))
  have hA_rev_eq : ∀ s : ℝ, A_rev s = -riccatiCoeffMatrix c₀ c₁ c₂ (-s) := fun s => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A_rev, neg_div]
  have hA_cont : Continuous A_rev := continuous_riccatiCoeffMatrix_frobenius
    (hc₀.neg.comp continuous_neg) (hc₁.neg.comp continuous_neg) (hc₂.neg.comp continuous_neg)
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s => riccatiPropagatorMatrix c₀ c₁ c₂ (-s)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (A_rev s * f s) s := fun s => by
    have hcomp := (hasDerivAt_riccatiPropagatorMatrix hc₀ hc₁ hc₂ (-s)).scomp s (hasDerivAt_neg s)
    refine hcomp.congr_deriv ?_
    rw [hA_rev_eq s]
    simp [f]
  have heq := TauCeti.eq_dysonSeriesLeft_mul hA_cont hf_deriv t
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0, mul_one] at heq
  exact heq.symm

end FrobeniusPropagator

/-- Continuity of `riccatiPropagatorMatrix` in the standard matrix topology. -/
theorem continuous_riccatiPropagatorMatrix {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) :
    Continuous (riccatiPropagatorMatrix c₀ c₁ c₂) :=
  continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ t i j).continuousAt

private lemma hasDerivAt_propagator_col_linear {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (z₀ : ℂ) (t : ℝ) :
    let M := riccatiPropagatorMatrix c₀ c₁ c₂
    let u := fun s => M s 0 0 * z₀ + M s 0 1
    let v := fun s => M s 1 0 * z₀ + M s 1 1
    HasDerivAt u ((c₁ t / 2) * u t + c₀ t * v t) t ∧
      HasDerivAt v (-c₂ t * u t - (c₁ t / 2) * v t) t := by
  intro M u v
  have h00 := (hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ t 0 0).mul_const z₀
  have h01 := hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ t 0 1
  have h10 := (hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ t 1 0).mul_const z₀
  have h11 := hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ t 1 1
  refine ⟨(h00.add h01).congr_deriv ?_, (h10.add h11).congr_deriv ?_⟩ <;>
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, riccatiCoeffMatrix_apply_00,
        riccatiCoeffMatrix_apply_01, riccatiCoeffMatrix_apply_10, riccatiCoeffMatrix_apply_11,
        u, v]
      ring

/-- Since `riccatiCoeffMatrix` is traceless and `M(0) = 1`, the propagator has determinant `1`
for all `t : ℝ`. -/
theorem riccatiPropagatorMatrix_det_eq_one {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (t : ℝ) :
    (riccatiPropagatorMatrix c₀ c₁ c₂ t).det = 1 := by
  let d : ℝ → ℂ := fun s => (riccatiPropagatorMatrix c₀ c₁ c₂ s).det
  have hd_eq : d = fun s =>
      riccatiPropagatorMatrix c₀ c₁ c₂ s 0 0 * riccatiPropagatorMatrix c₀ c₁ c₂ s 1 1 -
        riccatiPropagatorMatrix c₀ c₁ c₂ s 0 1 * riccatiPropagatorMatrix c₀ c₁ c₂ s 1 0 :=
    funext fun s => Matrix.det_fin_two _
  have hd_deriv : ∀ s : ℝ, HasDerivAt d 0 s := fun s => by
    rw [hd_eq]
    have h00 := hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ s 0 0
    have h01 := hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ s 0 1
    have h10 := hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ s 1 0
    have h11 := hasDerivAt_riccatiPropagatorMatrix_apply hc₀ hc₁ hc₂ s 1 1
    refine ((h00.mul h11).sub (h01.mul h10)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two, riccatiCoeffMatrix_apply_00,
      riccatiCoeffMatrix_apply_01, riccatiCoeffMatrix_apply_10, riccatiCoeffMatrix_apply_11]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd_deriv s).differentiableAt)
    (fun s => (hd_deriv s).deriv) t 0
  exact hconst.trans (by simp [d])

/-- Fundamental matrix propagator lifted into `GL (Fin 2) ℂ`. -/
def riccatiPropagatorGL (c₀ c₁ c₂ : ℝ → ℂ)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (t : ℝ) :
    GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (riccatiPropagatorMatrix c₀ c₁ c₂ t)
    (by rw [riccatiPropagatorMatrix_det_eq_one hc₀ hc₁ hc₂ t]; exact one_ne_zero)

/-- Underlying matrix of `riccatiPropagatorGL`. -/
@[simp]
theorem coe_riccatiPropagatorGL (c₀ c₁ c₂ : ℝ → ℂ)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (t : ℝ) :
    (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t : Matrix (Fin 2) (Fin 2) ℂ) =
      riccatiPropagatorMatrix c₀ c₁ c₂ t := rfl

/-- Entrywise unfolding of `riccatiPropagatorGL`. -/
@[simp]
theorem riccatiPropagatorGL_apply (c₀ c₁ c₂ : ℝ → ℂ)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) (t : ℝ) (i j : Fin 2) :
    riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t i j =
      riccatiPropagatorMatrix c₀ c₁ c₂ t i j := rfl

/-- At `t = 0`, `riccatiPropagatorGL` is the identity element of `GL (Fin 2) ℂ`. -/
@[simp]
theorem riccatiPropagatorGL_zero (c₀ c₁ c₂ : ℝ → ℂ)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) :
    riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ 0 = 1 := by
  ext i j; simp

/-- Translation composition law for `riccatiPropagatorGL` of a `d`-periodic Riccati ODE. -/
theorem riccatiPropagatorGL_add_of_periodic {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) {d : ℝ}
    (hp₀ : Function.Periodic c₀ d) (hp₁ : Function.Periodic c₁ d)
    (hp₂ : Function.Periodic c₂ d) (t : ℝ) :
    riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ (t + d) =
      riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t *
        riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ d := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, coe_riccatiPropagatorGL, coe_riccatiPropagatorGL,
    coe_riccatiPropagatorGL]
  exact riccatiPropagatorMatrix_add_of_periodic hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ t

/-- `n`-fold period iteration law for `riccatiPropagatorGL`. -/
theorem riccatiPropagatorGL_natCast_mul_of_periodic {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) {d : ℝ}
    (hp₀ : Function.Periodic c₀ d) (hp₁ : Function.Periodic c₁ d)
    (hp₂ : Function.Periodic c₂ d) (n : ℕ) :
    riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ (n * d) =
      riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ d ^ n := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, coe_riccatiPropagatorGL, coe_riccatiPropagatorGL]
  exact riccatiPropagatorMatrix_natCast_mul_of_periodic hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ n

/-- Propagator over `-d` equals the inverse propagator over one period `d`. -/
theorem riccatiPropagatorGL_neg_period_eq_inv {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) {d : ℝ}
    (hp₀ : Function.Periodic c₀ d) (hp₁ : Function.Periodic c₁ d)
    (hp₂ : Function.Periodic c₂ d) :
    riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ (-d) =
      (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ d)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← riccatiPropagatorGL_add_of_periodic hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ (-d), neg_add_cancel,
      riccatiPropagatorGL_zero])

/-- Poincaré return matrix of a continuous `2π`-periodic complex Riccati equation. -/
def riccatiPoincareMap (c₀ c₁ c₂ : ℝ → ℂ)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) : GL (Fin 2) ℂ :=
  riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ (2 * Real.pi)

/-- Unfolding formula for `riccatiPoincareMap`. -/
theorem riccatiPoincareMap_def (c₀ c₁ c₂ : ℝ → ℂ)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) :
    riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂ =
      riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ (2 * Real.pi) := rfl

/-- For a `2π`-periodic complex Riccati equation, the Poincaré map of `(fun s => -cₖ (-s))`
equals `(riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂)⁻¹`. -/
theorem riccatiPoincareMap_neg_coeffs {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hp₀ : Function.Periodic c₀ (2 * Real.pi)) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hc₀' : Continuous fun s => -c₀ (-s)) (hc₁' : Continuous fun s => -c₁ (-s))
    (hc₂' : Continuous fun s => -c₂ (-s)) :
    riccatiPoincareMap (fun s => -c₀ (-s)) (fun s => -c₁ (-s)) (fun s => -c₂ (-s))
        hc₀' hc₁' hc₂' =
      (riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂)⁻¹ := by
  apply Units.ext
  rw [riccatiPoincareMap_def, coe_riccatiPropagatorGL,
    riccatiPropagatorMatrix_neg_coeffs hc₀ hc₁ hc₂ (2 * Real.pi),
    ← coe_riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ (-(2 * Real.pi)),
    riccatiPropagatorGL_neg_period_eq_inv hc₀ hc₁ hc₂ hp₀ hp₁ hp₂, riccatiPoincareMap_def]

/-! ### Exact Correspondence Between Complex Riccati Solutions and Möbius Flows -/

private lemma riccatiRHS_eq (c₀ c₁ c₂ : ℝ → ℂ) (t : ℝ) (z : ℂ) :
    riccatiRHS c₀ c₁ c₂ t z = c₀ t + c₁ t * z + c₂ t * z ^ 2 := rfl

private lemma gl2MoebiusEval_one (z : ℂ) : gl2MoebiusEval 1 z = z := by
  rw [gl2MoebiusEval_def]
  simp

private lemma hasDerivAt_comp_neg {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (-t)) :
    HasDerivAt (fun s => f (-s)) (-f') t := by
  simpa [Function.comp_def] using hf.scomp t (hasDerivAt_neg t)

private lemma hasDerivAt_comp_sub_const {f : ℝ → ℂ} {f' : ℂ} {t a : ℝ}
    (hf : HasDerivAt f f' (t - a)) :
    HasDerivAt (fun s => f (s - a)) f' t := by
  simpa [Function.comp_def] using hf.scomp t ((hasDerivAt_id t).sub_const a)

/-- Quotient of two components solving the `2 × 2` linear lift satisfies the complex Riccati
equation wherever the denominator `v t` is nonzero. -/
theorem riccati_quotient_hasDerivAt {c₀ c₁ c₂ : ℝ → ℂ} {u v : ℝ → ℂ} {t : ℝ}
    (hu : HasDerivAt u ((c₁ t / 2) * u t + c₀ t * v t) t)
    (hv : HasDerivAt v (-c₂ t * u t - (c₁ t / 2) * v t) t)
    (hvt : v t ≠ 0) :
    HasDerivAt (fun s => u s / v s) (riccatiRHS c₀ c₁ c₂ t (u t / v t)) t := by
  refine (hu.div hv hvt).congr_deriv ?_
  rw [riccatiRHS_eq]
  field_simp [hvt]
  ring

/-- Away from poles of `M(t) 1 0 * z₀ + M(t) 1 1`, the Möbius evolution
`t ↦ gl2MoebiusEval (M(t)) z₀` solves the complex Riccati equation. -/
theorem isComplexRiccatiSolOn_gl2MoebiusEval {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (z₀ : ℂ) (S : Set ℝ)
    (hden : ∀ t ∈ S,
      riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 0 * z₀ +
        riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 1 ≠ 0) :
    IsComplexRiccatiSolOn c₀ c₁ c₂ S
      (fun t => gl2MoebiusEval (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) z₀) := by
  rw [isComplexRiccatiSolOn_def]
  intro t ht
  have hfn :
      (fun s => gl2MoebiusEval (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ s) z₀) =
        fun s =>
          (riccatiPropagatorMatrix c₀ c₁ c₂ s 0 0 * z₀ +
            riccatiPropagatorMatrix c₀ c₁ c₂ s 0 1) /
          (riccatiPropagatorMatrix c₀ c₁ c₂ s 1 0 * z₀ +
            riccatiPropagatorMatrix c₀ c₁ c₂ s 1 1) := by
    ext s
    rw [gl2MoebiusEval_def]
    rfl
  rw [hfn]
  have hcol := hasDerivAt_propagator_col_linear hc₀ hc₁ hc₂ z₀ t
  exact riccati_quotient_hasDerivAt hcol.1 hcol.2 (hden t ht)

private lemma hasDerivAt_normSq_of_linear_ode {w m : ℝ → ℂ} {t : ℝ}
    (hw : HasDerivAt w (m t * w t) t) :
    HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * (m t).re * ‖w t‖ ^ 2) t := by
  have hfn : (fun s => ‖w s‖ ^ 2) = fun s => (w s * starRingEnd ℂ (w s)).re := by
    ext s; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hre : HasDerivAt (fun s => (w s * starRingEnd ℂ (w s)).re)
      (m t * w t * starRingEnd ℂ (w t) + w t * starRingEnd ℂ (m t * w t)).re t := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using!
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hw.mul hw.star)
  have hnorm : w t * starRingEnd ℂ (w t) = (‖w t‖ ^ 2 : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hm_sum : m t + starRingEnd ℂ (m t) = ((2 * (m t).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  have hval : (m t * w t * starRingEnd ℂ (w t) + w t * starRingEnd ℂ (m t * w t)).re =
      2 * (m t).re * ‖w t‖ ^ 2 := by
    have halg : m t * w t * starRingEnd ℂ (w t) + w t * starRingEnd ℂ (m t * w t) =
        (m t + starRingEnd ℂ (m t)) * (‖w t‖ ^ 2 : ℂ) := by
      rw [← hnorm, map_mul]; ring
    rw [halg, hm_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hfn, ← hval]
  exact hre

private lemma linear_ode_eq_zero_right_of_Icc {w m : ℝ → ℂ} {a b C : ℝ}
    (hw_cont : ContinuousOn w (Icc a b))
    (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (m t * w t) t)
    (hm_bound : ∀ t ∈ Ioo a b, 2 * ‖m t‖ ≤ C) (ha : w a = 0) :
    ∀ t ∈ Icc a b, w t = 0 := by
  let E : ℝ → ℝ := fun t => ‖w t‖ ^ 2
  have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E (2 * (m t).re * E t) t := fun t ht =>
    hasDerivAt_normSq_of_linear_ode (hw_deriv t ht)
  have hE_le : ∀ t ∈ Ioo a b, deriv E t ≤ C * E t := fun t ht => by
    rw [(hE_deriv t ht).deriv]
    have hre_le : 2 * (m t).re ≤ C := by
      linarith [Complex.re_le_norm (m t), hm_bound t ht]
    exact mul_le_mul_of_nonneg_right hre_le (sq_nonneg _)
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (hw_cont.norm.pow 2)
    (fun t ht => (hE_deriv t ht).differentiableAt) (by simp [ha])
    (fun _ _ => sq_nonneg _) hE_le
  intro t ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hE_zero ht))

private lemma complex_linear_ode_eq_zero_on_Icc {w m : ℝ → ℂ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hw_cont : ContinuousOn w (Icc a b))
    (hm_cont : ContinuousOn m (Icc a b))
    (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (m t * w t) t) (hw0 : w t₀ = 0) :
    ∀ t ∈ Icc a b, w t = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hm_cont
  have hm_bound : ∀ t ∈ Icc a b, 2 * ‖m t‖ ≤ 2 * M := fun t ht => by linarith [hM t ht]
  intro t ht
  rcases le_or_gt t₀ t with hle | hlt
  · exact linear_ode_eq_zero_right_of_Icc (hw_cont.mono (Icc_subset_Icc_left ht₀.1))
      (fun s hs => hw_deriv s (Ioo_subset_Ioo_left ht₀.1 hs))
      (fun s hs => hm_bound s (Icc_subset_Icc_left ht₀.1 (Ioo_subset_Icc_self hs)))
      hw0 t ⟨hle, ht.2⟩
  · have hmap : MapsTo Neg.neg (Icc (-t₀) (-a)) (Icc a t₀) :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hz := linear_ode_eq_zero_right_of_Icc (w := fun s => w (-s)) (m := fun s => -m (-s))
      (C := 2 * M)
      ((hw_cont.mono (Icc_subset_Icc_right ht₀.2)).comp continuousOn_neg hmap)
      (fun s hs => by
        have hms : -s ∈ Ioo a t₀ := ⟨lt_neg.mp hs.2, neg_lt.mp hs.1⟩
        simpa [neg_mul] using hasDerivAt_comp_neg (hw_deriv (-s) (Ioo_subset_Ioo_right ht₀.2 hms)))
      (fun s hs => by
        simpa using hm_bound (-s) (Icc_subset_Icc_right ht₀.2 (hmap (Ioo_subset_Icc_self hs))))
      (by simpa using hw0) (-t) ⟨neg_le_neg hlt.le, neg_le_neg ht.1⟩
    simpa using hz

/-- Uniqueness of complex Riccati solutions on any closed interval `Icc a b` given agreement at a
single point `t₀ ∈ Icc a b`. -/
theorem riccati_uniqueness_Icc {c₀ c₁ c₂ : ℝ → ℂ} {a b t₀ : ℝ}
    (hc₁ : ContinuousOn c₁ (Icc a b)) (hc₂ : ContinuousOn c₂ (Icc a b))
    {z₁ z₂ : ℝ → ℂ} (hz₁ : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc a b) z₁)
    (hz₂ : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc a b) z₂)
    (ht₀ : t₀ ∈ Icc a b) (heq : z₁ t₀ = z₂ t₀) :
    EqOn z₁ z₂ (Icc a b) := by
  have hz₁_cont : ContinuousOn z₁ (Icc a b) := fun t ht =>
    (hz₁ t ht).differentiableAt.continuousAt.continuousWithinAt
  have hz₂_cont : ContinuousOn z₂ (Icc a b) := fun t ht =>
    (hz₂ t ht).differentiableAt.continuousAt.continuousWithinAt
  have hw_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => z₁ s - z₂ s) ((c₁ t + c₂ t * (z₁ t + z₂ t)) * (z₁ t - z₂ t)) t :=
    fun t ht => by
      refine ((hz₁ t (Ioo_subset_Icc_self ht)).sub
        (hz₂ t (Ioo_subset_Icc_self ht))).congr_deriv ?_
      rw [riccatiRHS_eq, riccatiRHS_eq]
      ring
  have hw_zero := complex_linear_ode_eq_zero_on_Icc ht₀ (hz₁_cont.sub hz₂_cont)
    (hc₁.add (hc₂.mul (hz₁_cont.add hz₂_cont))) hw_deriv (sub_eq_zero.mpr heq)
  exact fun t ht => sub_eq_zero.mp (hw_zero t ht)

/-- Global uniqueness on `ℝ` for complex Riccati solutions agreeing at one point. -/
theorem riccati_uniqueness_univ {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    {z₁ z₂ : ℝ → ℂ} (hz₁ : IsComplexRiccatiSol c₀ c₁ c₂ z₁)
    (hz₂ : IsComplexRiccatiSol c₀ c₁ c₂ z₂)
    {t₀ : ℝ} (heq : z₁ t₀ = z₂ t₀) :
    z₁ = z₂ := by
  ext t
  exact riccati_uniqueness_Icc hc₁.continuousOn hc₂.continuousOn
    (fun s _ => hz₁ s) (fun s _ => hz₂ s)
    ⟨min_le_right t t₀, le_max_right t t₀⟩ heq ⟨min_le_left t t₀, le_max_left t t₀⟩

/-- Every solution of the complex Riccati equation on a closed interval `[a, b]` containing `0`
coincides with the Möbius flow of the linear propagator applied to `z(0)`. -/
theorem isComplexRiccatiSolOn_eq_gl2MoebiusEval_on_Icc {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) {z : ℝ → ℂ}
    (hz : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc a b) z) :
    ∀ t ∈ Icc a b,
      (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 0 * z 0 +
        riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 1 ≠ 0) ∧
      z t = gl2MoebiusEval (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) (z 0) ∧
      (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) • ((z 0 : ℂ) : OnePoint ℂ) =
        (z t : OnePoint ℂ) := by
  let M := riccatiPropagatorMatrix c₀ c₁ c₂
  let u : ℝ → ℂ := fun t => M t 0 0 * z 0 + M t 0 1
  let v : ℝ → ℂ := fun t => M t 1 0 * z 0 + M t 1 1
  have hM_cont : Continuous M := continuous_riccatiPropagatorMatrix hc₀ hc₁ hc₂
  have hu_cont : Continuous u :=
    ((hM_cont.matrix_elem 0 0).mul continuous_const).add (hM_cont.matrix_elem 0 1)
  have hv_cont : Continuous v :=
    ((hM_cont.matrix_elem 1 0).mul continuous_const).add (hM_cont.matrix_elem 1 1)
  have hz_cont : ContinuousOn z (Icc a b) := fun t ht =>
    (hz t ht).differentiableAt.continuousAt.continuousWithinAt
  have hw_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => u s - z s * v s) ((c₁ t / 2 + c₂ t * z t) * (u t - z t * v t)) t :=
    fun t ht => by
      have hcol := hasDerivAt_propagator_col_linear hc₀ hc₁ hc₂ (z 0) t
      refine (hcol.1.sub ((hz t (Ioo_subset_Icc_self ht)).mul hcol.2)).congr_deriv ?_
      rw [riccatiRHS_eq]
      dsimp only [u, v]
      ring
  have hw_zero := complex_linear_ode_eq_zero_on_Icc ⟨ha, hb⟩
    (hu_cont.continuousOn.sub (hz_cont.mul hv_cont.continuousOn))
    ((hc₁.div_const 2).continuousOn.add (hc₂.continuousOn.mul hz_cont))
    hw_deriv (by simp [u, v, M])
  intro t ht
  have huv_zero : u t - z t * v t = 0 := hw_zero t ht
  have hv_ne : v t ≠ 0 := by
    intro hv0
    have hu0 : u t = 0 := by rw [sub_eq_zero.mp huv_zero, hv0, mul_zero]
    have hdet := riccatiPropagatorMatrix_det_eq_one hc₀ hc₁ hc₂ t
    rw [Matrix.det_fin_two] at hdet
    have hid : -M t 1 0 * u t + M t 0 0 * v t = M t 0 0 * M t 1 1 - M t 0 1 * M t 1 0 := by
      dsimp only [u, v]; ring
    rw [hu0, hv0] at hid
    dsimp only [M] at hid
    simp only [mul_zero, add_zero] at hid
    exact zero_ne_one (hid.trans hdet)
  have hden : riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 0 * z 0 +
      riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 1 ≠ 0 := by
    simpa [v, M] using hv_ne
  have hzt : z t = gl2MoebiusEval (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) (z 0) := by
    have hmoeb : gl2MoebiusEval (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) (z 0) = u t / v t := by
      rw [gl2MoebiusEval_def]
      rfl
    rw [hmoeb, eq_div_iff hv_ne]
    exact (sub_eq_zero.mp huv_zero).symm
  refine ⟨hden, hzt, ?_⟩
  rw [gl2_smul_coe_eq_of_den_ne_zero hden, ← hzt]

/-- Along any solution `z` on `[0, ∞)` of a `2π`-periodic complex Riccati equation, the states at
integer multiples of `2π` satisfy `z(n * 2π) = ℳ^n • z(0)`. -/
theorem isComplexRiccatiSolOn_Ici_natCast_period_smul_eq {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hp₀ : Function.Periodic c₀ (2 * Real.pi)) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    {z : ℝ → ℂ} (hz : IsComplexRiccatiSolOn c₀ c₁ c₂ (Ici 0) z) (n : ℕ) :
    (riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂ ^ n) • ((z 0 : ℂ) : OnePoint ℂ) =
      (z (n * (2 * Real.pi)) : OnePoint ℂ) := by
  have hn_nonneg : 0 ≤ (n : ℝ) * (2 * Real.pi) := by positivity
  have hrep := (isComplexRiccatiSolOn_eq_gl2MoebiusEval_on_Icc hc₀ hc₁ hc₂ le_rfl hn_nonneg
    (fun s hs => hz s hs.1) (n * (2 * Real.pi)) ⟨hn_nonneg, le_rfl⟩).2.2
  rwa [riccatiPropagatorGL_natCast_mul_of_periodic hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ n] at hrep

/-! ### Global Forward Existence in 𝕔𝔻 and Strict Disc Preservation -/

/-- Under non-strict boundary inwardness on `[0, ∞)`, every initial value `z₀ ∈ 𝕔𝔻` admits a
global forward complex Riccati solution `t ↦ gl2MoebiusEval (M(t)) z₀` on `[0, ∞)` remaining in
`𝕔𝔻`. -/
theorem exists_riccatiSol_on_Ici_of_isRiccatiDiscInward {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Ici 0)) {z₀ : ℂ} (hz₀ : ‖z₀‖ ≤ 1) :
    (∀ t ∈ Ici (0 : ℝ),
      riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 0 * z₀ +
        riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 1 ≠ 0) ∧
    let z := fun t => gl2MoebiusEval (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) z₀
    z 0 = z₀ ∧ IsComplexRiccatiSolOn c₀ c₁ c₂ (Ici 0) z ∧
      (∀ t ∈ Ici (0 : ℝ), ‖z t‖ ≤ 1) ∧
      ∀ t ∈ Ici (0 : ℝ),
        (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) • (z₀ : OnePoint ℂ) = (z t : OnePoint ℂ) := by
  let M := riccatiPropagatorMatrix c₀ c₁ c₂
  let u : ℝ → ℂ := fun t => M t 0 0 * z₀ + M t 0 1
  let v : ℝ → ℂ := fun t => M t 1 0 * z₀ + M t 1 1
  have hM_cont : Continuous M := continuous_riccatiPropagatorMatrix hc₀ hc₁ hc₂
  have hu_cont : Continuous u :=
    ((hM_cont.matrix_elem 0 0).mul continuous_const).add (hM_cont.matrix_elem 0 1)
  have hv_cont : Continuous v :=
    ((hM_cont.matrix_elem 1 0).mul continuous_const).add (hM_cont.matrix_elem 1 1)
  have hv_ne : ∀ t ∈ Ici (0 : ℝ), v t ≠ 0 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨t₀, ht₀_nonneg, ht₀_zero⟩
    let S : Set ℝ := {t ∈ Ici (0 : ℝ) | v t = 0}
    have hS_closed : IsClosed S :=
      hv_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
    have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1⟩
    set t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨t₀, ht₀_nonneg, ht₀_zero⟩ hS_bdd
    have hv0 : v 0 = 1 := by simp [v, M]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h0 => by
      have hzero : v 0 = 0 := h0 ▸ ht₁_mem.2
      rw [hv0] at hzero
      exact one_ne_zero hzero
    have hv_lt : ∀ s ∈ Ico 0 t₁, v s ≠ 0 := fun s hs hvs =>
      (csInf_le hS_bdd ⟨hs.1, hvs⟩).not_gt hs.2
    have hle_lt : ∀ s ∈ Ioo 0 t₁, ‖u s‖ ≤ ‖v s‖ := fun s hs => by
      have hsol_on : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc 0 s) (fun r => u r / v r) := by
        rw [isComplexRiccatiSolOn_def]
        intro r hr
        have hcol := hasDerivAt_propagator_col_linear hc₀ hc₁ hc₂ z₀ r
        exact riccati_quotient_hasDerivAt hcol.1 hcol.2 (hv_lt r ⟨hr.1, hr.2.trans_lt hs.2⟩)
      have hle := norm_le_one_on_Icc_of_isComplexRiccatiSolOn hc₀.continuousOn hc₂.continuousOn
        hsol_on (fun r hr => hin r hr.1) (by simpa [u, v, M] using hz₀) s ⟨hs.1.le, le_rfl⟩
      rwa [norm_div, div_le_one (norm_pos_iff.mpr (hv_lt s ⟨hs.1.le, hs.2⟩))] at hle
    have hnorm_le : ‖u t₁‖ ≤ ‖v t₁‖ := by
      rw [← sub_nonpos]
      refine le_of_tendsto
        ((hu_cont.norm.sub hv_cont.norm).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio t₁))) ?_
      filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
      exact sub_nonpos.mpr (hle_lt s hs)
    have hu_t₁ : u t₁ = 0 := by
      rw [ht₁_mem.2, norm_zero] at hnorm_le
      exact norm_eq_zero.mp (le_antisymm hnorm_le (norm_nonneg _))
    have hdet := riccatiPropagatorMatrix_det_eq_one hc₀ hc₁ hc₂ t₁
    rw [Matrix.det_fin_two] at hdet
    have hid : -M t₁ 1 0 * u t₁ + M t₁ 0 0 * v t₁ =
        M t₁ 0 0 * M t₁ 1 1 - M t₁ 0 1 * M t₁ 1 0 := by dsimp only [u, v]; ring
    rw [hu_t₁, ht₁_mem.2] at hid
    dsimp only [M] at hid
    simp only [mul_zero, add_zero] at hid
    exact zero_ne_one (hid.trans hdet)
  have hden : ∀ t ∈ Ici (0 : ℝ),
      riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 0 * z₀ +
        riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t 1 1 ≠ 0 := fun t ht => by
    simpa [v, M] using hv_ne t ht
  refine ⟨hden, ?_⟩
  intro z
  have hz_zero : z 0 = z₀ := by
    dsimp only [z]
    rw [riccatiPropagatorGL_zero, gl2MoebiusEval_one]
  have hz_sol : IsComplexRiccatiSolOn c₀ c₁ c₂ (Ici 0) z :=
    isComplexRiccatiSolOn_gl2MoebiusEval hc₀ hc₁ hc₂ z₀ (Ici 0) hden
  have hz_le : ∀ t ∈ Ici (0 : ℝ), ‖z t‖ ≤ 1 := fun t ht => by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simpa [hz_zero] using hz₀
    · exact norm_le_one_of_isComplexRiccatiSolOn hc₀.continuousOn hc₂.continuousOn
        hz_sol hin (by simpa [hz_zero] using hz₀) t ht_pos
  exact ⟨hz_zero, hz_sol, hz_le, fun t ht => gl2_smul_coe_eq_of_den_ne_zero (hden t ht)⟩

private lemma riccati_normSq_deriv_le_inside {c₀ c₁ c₂ : ℝ → ℂ} {S : Set ℝ}
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ S) {t : ℝ} (ht : t ∈ S) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    2 * (starRingEnd ℂ (c₀ t) * w + (c₁ t + c₂ t * w) * (‖w‖ ^ 2 : ℂ)).re ≤
      (2 * ‖c₀ t‖ + 2 * ‖c₂ t‖) * (1 - ‖w‖ ^ 2) := by
  by_cases hw0 : w = 0
  · simp only [hw0, mul_zero, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Complex.ofReal_zero, Complex.zero_re, sub_zero, mul_one]
    positivity
  set r : ℝ := ‖w‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hw0
  let u : Circle := ⟨w / (r : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_of_nonneg hr_pos.le, div_self hr_pos.ne'])⟩
  have hw_eq : w = (r : ℂ) * (u : ℂ) := by
    change w = (r : ℂ) * (w / (r : ℂ))
    rw [mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  set A : ℂ := starRingEnd ℂ (c₀ t) * (u : ℂ)
  set C : ℂ := c₂ t * (u : ℂ)
  have halg : starRingEnd ℂ (c₀ t) * w + (c₁ t + c₂ t * w) * (r ^ 2 : ℂ) =
      ((r ^ 2 : ℝ) : ℂ) * (A + c₁ t + C) + ((r - r ^ 2 : ℝ) : ℂ) * A +
        ((r ^ 3 - r ^ 2 : ℝ) : ℂ) * C := by
    rw [hw_eq]; dsimp only [A, C]; push_cast; ring
  have hre : (starRingEnd ℂ (c₀ t) * w + (c₁ t + c₂ t * w) * (r ^ 2 : ℂ)).re =
      r ^ 2 * (A + c₁ t + C).re + (r - r ^ 2) * A.re + (r ^ 3 - r ^ 2) * C.re := by
    rw [halg, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
  have hA_re : A.re ≤ ‖c₀ t‖ := by
    simpa [A, Circle.norm_coe] using Complex.re_le_norm A
  have hC_re : -C.re ≤ ‖c₂ t‖ := by
    have hnorm : ‖C‖ = ‖c₂ t‖ := by simp [C, Circle.norm_coe]
    exact hnorm ▸ neg_le_of_neg_le (abs_le.mp (Complex.abs_re_le_norm C)).1
  have h1 : r ^ 2 * (A + c₁ t + C).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (hin t ht u)
  have h2 : (r - r ^ 2) * A.re ≤ (1 - r ^ 2) * ‖c₀ t‖ :=
    (mul_le_mul_of_nonneg_left hA_re (by nlinarith)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _))
  have h3 : (r ^ 3 - r ^ 2) * C.re ≤ (1 - r ^ 2) * ‖c₂ t‖ := by
    have hstep : (r ^ 3 - r ^ 2) * C.re = (r ^ 2 - r ^ 3) * (-C.re) := by ring
    have hpoly : r ^ 2 - r ^ 3 ≤ 1 - r ^ 2 := by nlinarith [sq_nonneg r, sq_nonneg (1 - r)]
    rw [hstep]
    exact (mul_le_mul_of_nonneg_left hC_re (by nlinarith)).trans
      (mul_le_mul_of_nonneg_right hpoly (norm_nonneg _))
  rw [hre]
  linarith

/-- Under non-strict boundary inwardness on `[0, T]`, any complex Riccati solution starting inside
`𝔻` stays inside `𝔻` on all of `[0, T]`. -/
theorem norm_lt_one_on_Icc_of_isRiccatiDiscInwardOn {c₀ c₁ c₂ : ℝ → ℂ} {T : ℝ}
    (hc₀ : ContinuousOn c₀ (Icc 0 T)) (hc₂ : ContinuousOn c₂ (Icc 0 T)) {z : ℝ → ℂ}
    (hz : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc 0 T) z)
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Icc 0 T)) (hz0 : ‖z 0‖ < 1) :
    ∀ t ∈ Icc 0 T, ‖z t‖ < 1 := by
  have hle := norm_le_one_on_Icc_of_isComplexRiccatiSolOn hc₀ hc₂ hz hin hz0.le
  have hz_cont : ContinuousOn z (Icc 0 T) := fun t ht =>
    (hz t ht).differentiableAt.continuousAt.continuousWithinAt
  let f : ℝ → ℝ := fun s => 1 - ‖z s‖ ^ 2
  let q : ℝ → ℝ := fun s => 2 * ‖c₀ s‖ + 2 * ‖c₂ s‖
  let f' : ℝ → ℝ := fun s =>
    -(2 * (starRingEnd ℂ (c₀ s) * z s + (c₁ s + c₂ s * z s) * (‖z s‖ ^ 2 : ℂ)).re)
  intro t ht
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hq_cont : ContinuousOn q (Icc 0 t) :=
    (continuousOn_const.mul (hc₀.mono hsub).norm).add
      (continuousOn_const.mul (hc₂.mono hsub).norm)
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht.1
    (continuousOn_const.sub ((hz_cont.mono hsub).norm.pow 2))
    (hq_cont.mono Ioo_subset_Icc_self) (hq_cont.intervalIntegrable_of_Icc ht.1)
    (fun s hs => (hasDerivAt_normSq_of_isComplexRiccatiSolOn hz
      (hsub (Ioo_subset_Icc_self hs))).const_sub 1)
    (fun s hs => by
      have hm := hsub (Ioo_subset_Icc_self hs)
      have hbd := riccati_normSq_deriv_le_inside hin hm (hle s hm)
      dsimp only [f', q, f]
      simp only [Pi.sub_apply, Pi.pow_apply]
      linarith)
  have hf0 : 0 < f 0 := by dsimp only [f]; nlinarith [norm_nonneg (z 0)]
  have hft : 0 < f t := lt_of_lt_of_le (mul_pos hf0 (Real.exp_pos _)) hcomp
  dsimp only [f] at hft
  nlinarith [norm_nonneg (z t)]

private lemma exists_shift_mem_Icc_two_pi (t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  let k : ℤ := Int.floor (t / (2 * Real.pi))
  refine ⟨k, ?_, ?_⟩
  · have hk := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
    linarith
  · have hk := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
    linarith

/-- Periodicity extends non-strict disc inwardness from `[0, 2π]` to all of `ℝ`. -/
theorem isRiccatiDiscInwardOn_univ_of_periodic_Icc {c₀ c₁ c₂ : ℝ → ℂ}
    (hp₀ : Function.Periodic c₀ (2 * Real.pi)) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Icc 0 (2 * Real.pi))) :
    IsRiccatiDiscInwardOn c₀ c₁ c₂ univ := by
  rw [isRiccatiDiscInwardOn_def] at hin ⊢
  intro t _ z
  obtain ⟨k, hk⟩ := exists_shift_mem_Icc_two_pi t
  rw [← hp₀.sub_int_mul_eq k, ← hp₁.sub_int_mul_eq k, ← hp₂.sub_int_mul_eq k]
  exact hin _ hk z

/-! ### Proposition 3.3, Remark 3.5, and Proposition 3.6 -/

private lemma periodic_riccati_sol_of_fixedPoint {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hp₀ : Function.Periodic c₀ (2 * Real.pi)) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Icc 0 (2 * Real.pi)))
    {z_s : Complex.UnitDisc}
    (hfix : riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂ • ((z_s : ℂ) : OnePoint ℂ) =
      ((z_s : ℂ) : OnePoint ℂ)) :
    ∃ z : ℝ → ℂ,
      IsComplexRiccatiSol c₀ c₁ c₂ z ∧ Function.Periodic z (2 * Real.pi) ∧
      (∀ t : ℝ, ‖z t‖ < 1) ∧ z 0 = (z_s : ℂ) := by
  let M_GL := riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂
  have hin_ici : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Ici 0) :=
    fun t _ => isRiccatiDiscInwardOn_univ_of_periodic_Icc hp₀ hp₁ hp₂ hin t trivial
  have hfwd := exists_riccatiSol_on_Ici_of_isRiccatiDiscInward hc₀ hc₁ hc₂ hin_ici
    (z₀ := (z_s : ℂ)) z_s.norm_lt_one.le
  have hsmul_per : ∀ t : ℝ, M_GL (t + 2 * Real.pi) • ((z_s : ℂ) : OnePoint ℂ) =
      M_GL t • ((z_s : ℂ) : OnePoint ℂ) := fun t => by
    rw [show M_GL (t + 2 * Real.pi) = M_GL t * riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂ from
      riccatiPropagatorGL_add_of_periodic hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ t, mul_smul, hfix]
  have hsmul_nat : ∀ (n : ℕ) (t : ℝ),
      M_GL (t + (n : ℝ) * (2 * Real.pi)) • ((z_s : ℂ) : OnePoint ℂ) =
        M_GL t • ((z_s : ℂ) : OnePoint ℂ) := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih => intro t; rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hsmul_per, ih]
  have hden_all : ∀ t : ℝ, M_GL t 1 0 * (z_s : ℂ) + M_GL t 1 1 ≠ 0 := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_ge (-t / (2 * Real.pi))
    have hnonneg : 0 ≤ t + (n : ℝ) * (2 * Real.pi) := by
      linarith [(div_le_iff₀ Real.two_pi_pos).mp hn]
    have hne_inf : M_GL (t + (n : ℝ) * (2 * Real.pi)) • ((z_s : ℂ) : OnePoint ℂ) ≠
        OnePoint.infty := by
      rw [hfwd.2.2.2.2 _ hnonneg]
      exact OnePoint.coe_ne_infty _
    rw [hsmul_nat n t] at hne_inf
    exact mt OnePoint.smul_some_eq_infty_iff.mpr hne_inf
  let z : ℝ → ℂ := fun t => gl2MoebiusEval (M_GL t) (z_s : ℂ)
  have hz_sol : IsComplexRiccatiSol c₀ c₁ c₂ z :=
    (isComplexRiccatiSol_iff_on_univ _ _ _ _).mpr
      (isComplexRiccatiSolOn_gl2MoebiusEval hc₀ hc₁ hc₂ (z_s : ℂ) univ (fun t _ => hden_all t))
  have hz_smul : ∀ t : ℝ, M_GL t • ((z_s : ℂ) : OnePoint ℂ) = (z t : OnePoint ℂ) :=
    fun t => gl2_smul_coe_eq_of_den_ne_zero (hden_all t)
  have hz_per : Function.Periodic z (2 * Real.pi) := fun t =>
    OnePoint.coe_injective (by rw [← hz_smul (t + 2 * Real.pi), ← hz_smul t, hsmul_per t])
  have hz0 : z 0 = (z_s : ℂ) := by
    dsimp only [z, M_GL]
    rw [riccatiPropagatorGL_zero, gl2MoebiusEval_one]
  have hz_lt_Icc := norm_lt_one_on_Icc_of_isRiccatiDiscInwardOn hc₀.continuousOn hc₂.continuousOn
    (fun s _ => hz_sol s) hin (by rw [hz0]; exact z_s.norm_lt_one)
  have hz_lt : ∀ t : ℝ, ‖z t‖ < 1 := fun t => by
    obtain ⟨k, hk⟩ := exists_shift_mem_Icc_two_pi t
    rw [← hz_per.sub_int_mul_eq k]
    exact hz_lt_Icc _ hk
  exact ⟨z, hz_sol, hz_per, hz_lt, hz0⟩

/-- Predicate holding when the Poincaré map of a continuous complex Riccati equation is
hyperbolic or loxodromic with a unique attracting fixed point `z_s ∈ 𝔻`, a repelling fixed point
outside `𝕔𝔻`, and a unique globally attracting `2π`-periodic orbit inside `𝔻`. -/
def HasUniqueAttractorInDisc (c₀ c₁ c₂ : ℝ → ℂ)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) : Prop :=
  let ℳ := riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂
  (IsHyperbolicMoebius ℳ ∨ IsLoxodromicMoebius ℳ) ∧
  ∃ z_s : Complex.UnitDisc,
    ℳ • ((z_s : ℂ) : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) ∧
    (∀ z' : Complex.UnitDisc,
      ℳ • ((z' : ℂ) : OnePoint ℂ) = ((z' : ℂ) : OnePoint ℂ) → z' = z_s) ∧
    (∃ z_u : OnePoint ℂ,
      (∀ w : ℂ, ‖w‖ ≤ 1 → z_u ≠ (w : OnePoint ℂ)) ∧ ℳ • z_u = z_u ∧
      ∀ p : OnePoint ℂ, ℳ • p = p → p = ((z_s : ℂ) : OnePoint ℂ) ∨ p = z_u) ∧
    (∃ z : ℝ → ℂ,
      IsComplexRiccatiSol c₀ c₁ c₂ z ∧ Function.Periodic z (2 * Real.pi) ∧
      (∀ t : ℝ, ‖z t‖ < 1) ∧ z 0 = (z_s : ℂ) ∧
      ∀ w : ℝ → ℂ, IsComplexRiccatiSol c₀ c₁ c₂ w → Function.Periodic w (2 * Real.pi) →
        ‖w 0‖ ≤ 1 → w = z) ∧
    (∀ w : ℝ → ℂ, IsComplexRiccatiSolOn c₀ c₁ c₂ (Ici 0) w → ‖w 0‖ ≤ 1 →
      Tendsto (fun n : ℕ => w (n * (2 * Real.pi))) atTop (nhds (z_s : ℂ)))

/-- Unfolding formula for `HasUniqueAttractorInDisc`. -/
theorem hasUniqueAttractorInDisc_def (c₀ c₁ c₂ : ℝ → ℂ)
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) :
    HasUniqueAttractorInDisc c₀ c₁ c₂ hc₀ hc₁ hc₂ ↔
      let ℳ := riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂
      (IsHyperbolicMoebius ℳ ∨ IsLoxodromicMoebius ℳ) ∧
      ∃ z_s : Complex.UnitDisc,
        ℳ • ((z_s : ℂ) : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) ∧
        (∀ z' : Complex.UnitDisc,
          ℳ • ((z' : ℂ) : OnePoint ℂ) = ((z' : ℂ) : OnePoint ℂ) → z' = z_s) ∧
        (∃ z_u : OnePoint ℂ,
          (∀ w : ℂ, ‖w‖ ≤ 1 → z_u ≠ (w : OnePoint ℂ)) ∧ ℳ • z_u = z_u ∧
          ∀ p : OnePoint ℂ, ℳ • p = p → p = ((z_s : ℂ) : OnePoint ℂ) ∨ p = z_u) ∧
        (∃ z : ℝ → ℂ,
          IsComplexRiccatiSol c₀ c₁ c₂ z ∧ Function.Periodic z (2 * Real.pi) ∧
          (∀ t : ℝ, ‖z t‖ < 1) ∧ z 0 = (z_s : ℂ) ∧
          ∀ w : ℝ → ℂ, IsComplexRiccatiSol c₀ c₁ c₂ w → Function.Periodic w (2 * Real.pi) →
            ‖w 0‖ ≤ 1 → w = z) ∧
        (∀ w : ℝ → ℂ, IsComplexRiccatiSolOn c₀ c₁ c₂ (Ici 0) w → ‖w 0‖ ≤ 1 →
          Tendsto (fun n : ℕ => w (n * (2 * Real.pi))) atTop (nhds (z_s : ℂ))) :=
  Iff.rfl

/-- Core periodic-orbit and asymptotic-stability theorem derived from closed-disc contraction of
the Poincaré return map and non-strict boundary inwardness. -/
theorem proposition_sln_of_mapsClosedDiscIntoOpenDisc {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hp₀ : Function.Periodic c₀ (2 * Real.pi)) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hin : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Icc 0 (2 * Real.pi)))
    (hmaps : MapsClosedDiscIntoOpenDisc (riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂)) :
    HasUniqueAttractorInDisc c₀ c₁ c₂ hc₀ hc₁ hc₂ := by
  dsimp only [HasUniqueAttractorInDisc]
  set ℳ := riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂
  obtain ⟨htype, z_s, hfix_s, huniq_s, ⟨z_u, hu_out, hfix_u, hfix_all⟩, hconv⟩ :=
    hyperbolic_or_loxodromic_of_mapsClosedDiscIntoOpenDisc hmaps
  obtain ⟨z, hz_sol, hz_per, hz_lt, hz0⟩ :=
    periodic_riccati_sol_of_fixedPoint hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ hin hfix_s
  refine ⟨htype, z_s, hfix_s, huniq_s, ⟨z_u, hu_out, hfix_u, hfix_all⟩, ?_, ?_⟩
  · refine ⟨z, hz_sol, hz_per, hz_lt, hz0, fun w hw hw_per hw0 => ?_⟩
    have hsmul : ℳ • ((w 0 : ℂ) : OnePoint ℂ) = (w (2 * Real.pi) : OnePoint ℂ) :=
      (isComplexRiccatiSolOn_eq_gl2MoebiusEval_on_Icc hc₀ hc₁ hc₂ le_rfl
        Real.two_pi_pos.le (fun s _ => hw s) (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩).2.2
    have hw_fix : ℳ • ((w 0 : ℂ) : OnePoint ℂ) = ((w 0 : ℂ) : OnePoint ℂ) := by
      rw [hsmul, hw_per.eq]
    have hw_eq : (w 0 : OnePoint ℂ) = ((z_s : ℂ) : OnePoint ℂ) :=
      (hfix_all _ hw_fix).resolve_right (fun h2 => hu_out (w 0) hw0 h2.symm)
    exact riccati_uniqueness_univ hc₁ hc₂ hw hz_sol
      ((OnePoint.coe_injective hw_eq).trans hz0.symm)
  · intro w hw hw0
    have htend : Tendsto (fun n : ℕ => ((w (n * (2 * Real.pi)) : ℂ) : OnePoint ℂ))
        atTop (nhds ((z_s : ℂ) : OnePoint ℂ)) :=
      (hconv (w 0) hw0).congr fun n =>
        isComplexRiccatiSolOn_Ici_natCast_period_smul_eq hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ hw n
    exact (OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff
      (f := fun n : ℕ => w (n * (2 * Real.pi))) (y := (z_s : ℂ))).mpr htend

/-- For a continuous `2π`-periodic complex Riccati equation satisfying strict boundary inwardness
on `[0, 2π]`, the Poincaré return map contracts `𝕔𝔻` into `𝔻`, is hyperbolic or loxodromic with
attracting fixed point in `𝔻` and repelling fixed point outside `𝕔𝔻`, and yields a unique
globally attracting `2π`-periodic orbit inside `𝔻`. -/
theorem proposition_sln {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hp₀ : Function.Periodic c₀ (2 * Real.pi)) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hstrict : IsStrictRiccatiDiscInwardOn c₀ c₁ c₂ (Icc 0 (2 * Real.pi))) :
    MapsClosedDiscIntoOpenDisc (riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂) ∧
      HasUniqueAttractorInDisc c₀ c₁ c₂ hc₀ hc₁ hc₂ := by
  set ℳ := riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂
  have hin := hstrict.isRiccatiDiscInwardOn
  have hin_ici : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Ici 0) :=
    fun t _ => isRiccatiDiscInwardOn_univ_of_periodic_Icc hp₀ hp₁ hp₂ hin t trivial
  have hden : ∀ z₀ : ℂ, ‖z₀‖ ≤ 1 → ℳ 1 0 * z₀ + ℳ 1 1 ≠ 0 := fun z₀ hz₀ =>
    (exists_riccatiSol_on_Ici_of_isRiccatiDiscInward hc₀ hc₁ hc₂ hin_ici hz₀).1
      (2 * Real.pi) Real.two_pi_pos.le
  have hbdy : ∀ u : Circle, ‖gl2MoebiusEval ℳ (u : ℂ)‖ < 1 := fun u => by
    have hsol :=
      exists_riccatiSol_on_Ici_of_isRiccatiDiscInward hc₀ hc₁ hc₂ hin_ici u.norm_coe.le
    let z : ℝ → ℂ := fun t => gl2MoebiusEval (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) u
    have hz0 : ‖z 0‖ ≤ 1 := by
      dsimp only [z]
      rw [riccatiPropagatorGL_zero, gl2MoebiusEval_one]
      exact u.norm_coe.le
    exact norm_lt_one_on_Ioc_of_isStrictRiccatiDiscInwardOn hc₀.continuousOn hc₂.continuousOn
      (fun s hs => hsol.2.2.1 s hs.1) hstrict hz0 (2 * Real.pi) ⟨Real.two_pi_pos, le_rfl⟩
  have hmaps : MapsClosedDiscIntoOpenDisc ℳ := mapsClosedDiscIntoOpenDisc_of_boundary hden hbdy
  exact ⟨hmaps, proposition_sln_of_mapsClosedDiscIntoOpenDisc hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ hin hmaps⟩

private lemma isScalarGL2_inv_iff (g : GL (Fin 2) ℂ) :
    IsScalarGL2 g⁻¹ ↔ IsScalarGL2 g := by
  suffices H : ∀ a : GL (Fin 2) ℂ, IsScalarGL2 a → IsScalarGL2 a⁻¹ from
    ⟨fun h => inv_inv g ▸ H g⁻¹ h, H g⟩
  rintro a ⟨c, hc⟩
  have hc0 : c ≠ 0 := by rintro rfl; apply a.det_ne_zero; rw [← hc]; simp
  refine ⟨c⁻¹, ?_⟩
  have hmul : (a : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.scalar (Fin 2) c⁻¹ = 1 := by
    rw [← hc, ← map_mul, mul_inv_cancel₀ hc0, map_one]
  have hinv : ((a⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (a : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  calc Matrix.scalar (Fin 2) c⁻¹ =
      1 * Matrix.scalar (Fin 2) c⁻¹ := (Matrix.one_mul _).symm
    _ = (((a⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          (a : Matrix (Fin 2) (Fin 2) ℂ)) *
          Matrix.scalar (Fin 2) c⁻¹ := by rw [hinv]
    _ = ((a⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          ((a : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.scalar (Fin 2) c⁻¹) := Matrix.mul_assoc _ _ _
    _ = ((a⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hmul, Matrix.mul_one]

private lemma hyperbolic_or_loxodromic_of_inv {g : GL (Fin 2) ℂ}
    (h : IsHyperbolicMoebius g⁻¹ ∨ IsLoxodromicMoebius g⁻¹) :
    IsHyperbolicMoebius g ∨ IsLoxodromicMoebius g := by
  have hsc : ¬ IsScalarGL2 g⁻¹ → ¬ IsScalarGL2 g := mt (isScalarGL2_inv_iff g).mpr
  rcases h with ⟨hns, r, hr4, hreq⟩ | ⟨hns, hno⟩
  · exact Or.inl ⟨hsc hns, r, hr4, moebiusTraceSq_inv g ▸ hreq⟩
  · exact Or.inr ⟨hsc hns, fun h => hno (moebiusTraceSq_inv g ▸ h)⟩

private lemma isComplexRiccatiSol_neg_coeffs_iff {c₀ c₁ c₂ : ℝ → ℂ} (z : ℝ → ℂ) :
    IsComplexRiccatiSol (fun s => -c₀ (-s)) (fun s => -c₁ (-s)) (fun s => -c₂ (-s))
        (fun s => z (-s)) ↔
      IsComplexRiccatiSol c₀ c₁ c₂ z := by
  rw [isComplexRiccatiSol_def, isComplexRiccatiSol_def]
  constructor
  · intro h t
    have hcomp := hasDerivAt_comp_neg (h (-t))
    simp only [neg_neg] at hcomp
    refine hcomp.congr_deriv ?_
    rw [riccatiRHS_eq, riccatiRHS_eq]
    simp only [neg_neg]
    ring
  · intro h s
    refine (hasDerivAt_comp_neg (h (-s))).congr_deriv ?_
    rw [riccatiRHS_eq, riccatiRHS_eq]
    ring

/-- Under strict boundary outwardness on `[0, 2π]`, the Poincaré return map `ℳ` has `ℳ⁻¹`
contracting `𝕔𝔻` into `𝔻`, is hyperbolic or loxodromic with unstable fixed point `z_u ∈ 𝔻` and
attracting fixed point outside `𝕔𝔻`, and yields a unique `2π`-periodic orbit in `𝔻`, attracting in
backward time. -/
theorem remark_minus {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hp₀ : Function.Periodic c₀ (2 * Real.pi)) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hout : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ z : Circle,
      0 < (starRingEnd ℂ (c₀ t) * (z : ℂ) + c₁ t + c₂ t * (z : ℂ)).re) :
    let ℳ := riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂
    MapsClosedDiscIntoOpenDisc ℳ⁻¹ ∧
    (IsHyperbolicMoebius ℳ ∨ IsLoxodromicMoebius ℳ) ∧
    ∃ z_u : Complex.UnitDisc,
      ℳ • ((z_u : ℂ) : OnePoint ℂ) = ((z_u : ℂ) : OnePoint ℂ) ∧
      (∀ z' : Complex.UnitDisc,
        ℳ • ((z' : ℂ) : OnePoint ℂ) = ((z' : ℂ) : OnePoint ℂ) → z' = z_u) ∧
      (∃ z_s : OnePoint ℂ,
        (∀ w : ℂ, ‖w‖ ≤ 1 → z_s ≠ (w : OnePoint ℂ)) ∧ ℳ • z_s = z_s ∧
        ∀ p : OnePoint ℂ, ℳ • p = p → p = ((z_u : ℂ) : OnePoint ℂ) ∨ p = z_s) ∧
      (∃ z : ℝ → ℂ,
        IsComplexRiccatiSol c₀ c₁ c₂ z ∧ Function.Periodic z (2 * Real.pi) ∧
        (∀ t : ℝ, ‖z t‖ < 1) ∧ z 0 = (z_u : ℂ) ∧
        ∀ w : ℝ → ℂ, IsComplexRiccatiSol c₀ c₁ c₂ w → Function.Periodic w (2 * Real.pi) →
          ‖w 0‖ ≤ 1 → w = z) ∧
      (∀ w : ℝ → ℂ, IsComplexRiccatiSolOn c₀ c₁ c₂ (Iic 0) w → ‖w 0‖ ≤ 1 →
        Tendsto (fun n : ℕ => w (-(n * (2 * Real.pi)))) atTop (nhds (z_u : ℂ))) := by
  intro ℳ
  let c₀' : ℝ → ℂ := fun s => -c₀ (-s)
  let c₁' : ℝ → ℂ := fun s => -c₁ (-s)
  let c₂' : ℝ → ℂ := fun s => -c₂ (-s)
  have hc₀' : Continuous c₀' := hc₀.neg.comp continuous_neg
  have hc₁' : Continuous c₁' := hc₁.neg.comp continuous_neg
  have hc₂' : Continuous c₂' := hc₂.neg.comp continuous_neg
  have hp₀' : Function.Periodic c₀' (2 * Real.pi) := fun s => by
    simp only [c₀', neg_add_rev, add_comm, ← sub_eq_add_neg (-s), hp₀.sub_eq]
  have hp₁' : Function.Periodic c₁' (2 * Real.pi) := fun s => by
    simp only [c₁', neg_add_rev, add_comm, ← sub_eq_add_neg (-s), hp₁.sub_eq]
  have hp₂' : Function.Periodic c₂' (2 * Real.pi) := fun s => by
    simp only [c₂', neg_add_rev, add_comm, ← sub_eq_add_neg (-s), hp₂.sub_eq]
  have hstrict' : IsStrictRiccatiDiscInwardOn c₀' c₁' c₂' (Icc 0 (2 * Real.pi)) := by
    rw [isStrictRiccatiDiscInwardOn_def]
    intro s hs u
    have hmem : 2 * Real.pi - s ∈ Icc 0 (2 * Real.pi) :=
      ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have halg : starRingEnd ℂ (c₀' s) * (u : ℂ) + c₁' s + c₂' s * (u : ℂ) =
        -(starRingEnd ℂ (c₀ (2 * Real.pi - s)) * (u : ℂ) +
          c₁ (2 * Real.pi - s) + c₂ (2 * Real.pi - s) * (u : ℂ)) := by
      simp only [c₀', c₁', c₂', hp₀.sub_eq', hp₁.sub_eq', hp₂.sub_eq', map_neg]
      ring
    rw [halg, Complex.neg_re, neg_lt_zero]
    exact hout (2 * Real.pi - s) hmem u
  obtain ⟨hmaps_inv, htype_inv, z_u, hfix_inv_u, huniq_inv_u,
      ⟨z_s, hs_out, hfix_inv_s, hfix_inv_all⟩,
      ⟨z_tilde, hz_tilde_sol, hz_tilde_per, hz_tilde_lt, hz_tilde0, hz_tilde_uniq⟩, hconv_inv⟩ :=
    proposition_sln hc₀' hc₁' hc₂' hp₀' hp₁' hp₂' hstrict'
  have hM_inv : riccatiPoincareMap c₀' c₁' c₂' hc₀' hc₁' hc₂' = ℳ⁻¹ :=
    riccatiPoincareMap_neg_coeffs hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ hc₀' hc₁' hc₂'
  rw [hM_inv] at hmaps_inv htype_inv hfix_inv_u huniq_inv_u hfix_inv_s hfix_inv_all
  have hfix_iff : ∀ p : OnePoint ℂ, ℳ • p = p ↔ ℳ⁻¹ • p = p := fun p =>
    ⟨fun h => calc ℳ⁻¹ • p = ℳ⁻¹ • (ℳ • p) := congrArg (ℳ⁻¹ • ·) h.symm
      _ = p := inv_smul_smul ℳ p,
     fun h => calc ℳ • p = ℳ • (ℳ⁻¹ • p) := congrArg (ℳ • ·) h.symm
      _ = p := smul_inv_smul ℳ p⟩
  refine ⟨hmaps_inv, hyperbolic_or_loxodromic_of_inv htype_inv, z_u,
    (hfix_iff _).mpr hfix_inv_u, fun z' hz' => huniq_inv_u z' ((hfix_iff _).mp hz'),
    ⟨z_s, hs_out, (hfix_iff _).mpr hfix_inv_s, fun p hp => hfix_inv_all p ((hfix_iff _).mp hp)⟩,
    ?_, ?_⟩
  · let z : ℝ → ℂ := fun t => z_tilde (-t)
    have hz_sol : IsComplexRiccatiSol c₀ c₁ c₂ z :=
      (isComplexRiccatiSol_neg_coeffs_iff z).mp (by simpa only [z, neg_neg] using hz_tilde_sol)
    have hz_per : Function.Periodic z (2 * Real.pi) := fun t => by
      dsimp only [z]; rw [neg_add, ← sub_eq_add_neg, hz_tilde_per.sub_eq]
    refine ⟨z, hz_sol, hz_per, fun t => hz_tilde_lt (-t), by simpa [z] using hz_tilde0, ?_⟩
    intro w hw hw_per hw0
    have hw_eq := hz_tilde_uniq (fun s => w (-s)) ((isComplexRiccatiSol_neg_coeffs_iff w).mpr hw)
      (fun s => by dsimp only; rw [neg_add, ← sub_eq_add_neg, hw_per.sub_eq]) (by simpa using hw0)
    exact funext fun t => by simpa [z] using congrFun hw_eq (-t)
  · intro w hw hw0
    let w_tilde : ℝ → ℂ := fun s => w (-s)
    have hw_tilde_sol : IsComplexRiccatiSolOn c₀' c₁' c₂' (Ici 0) w_tilde := by
      rw [isComplexRiccatiSolOn_def]
      intro s hs
      refine (hasDerivAt_comp_neg (hw (-s) (neg_nonpos.mpr hs))).congr_deriv ?_
      rw [riccatiRHS_eq, riccatiRHS_eq]
      dsimp only [w_tilde, c₀', c₁', c₂']
      ring
    simpa [w_tilde] using hconv_inv w_tilde hw_tilde_sol (by simpa [w_tilde] using hw0)

private lemma isRiccatiDiscInwardOn_of_compl_point {c₀ c₁ c₂ : ℝ → ℂ} {z_star : Circle}
    (hstrict_compl : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ z : Circle, (z : ℂ) ≠ (z_star : ℂ) →
      (starRingEnd ℂ (c₀ t) * (z : ℂ) + c₁ t + c₂ t * (z : ℂ)).re < 0) :
    IsRiccatiDiscInwardOn c₀ c₁ c₂ (Icc 0 (2 * Real.pi)) := by
  rw [isRiccatiDiscInwardOn_def]
  intro t ht z
  by_cases hz : (z : ℂ) = (z_star : ℂ)
  · let θ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let w : ℕ → Circle := fun n => Circle.exp (θ n) * z_star
    have hw_ne : ∀ n : ℕ, ((w n : Circle) : ℂ) ≠ (z_star : ℂ) := fun n heq => by
      have heq' : (Circle.exp (θ n) : ℂ) * (z_star : ℂ) = (z_star : ℂ) := by
        simpa [w, Circle.coe_mul] using heq
      have hexp1 : Complex.exp ((θ n : ℂ) * Complex.I) = 1 := by
        have h1 : (Circle.exp (θ n) : ℂ) = 1 :=
          mul_right_cancel₀ (Circle.coe_ne_zero z_star) (by simpa using heq')
        simpa [Circle.coe_exp] using h1
      rw [Complex.exp_eq_one_iff] at hexp1
      rcases hexp1 with ⟨k, hk⟩
      have hreal_c : (θ n : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) := by
        have hmul : (θ n : ℂ) * Complex.I = ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
          push_cast
          linear_combination hk
        exact mul_right_cancel₀ Complex.I_ne_zero hmul
      have hreal : θ n = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_inj.mp hreal_c
      have hk_pos : 0 < k := by
        by_contra hk0
        have hle0 : θ n ≤ 0 := hreal ▸ mul_nonpos_of_nonpos_of_nonneg
          (Int.cast_nonpos.mpr (not_lt.mp hk0)) Real.two_pi_pos.le
        exact (by positivity : 0 < θ n).not_ge hle0
      have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk_pos
      have hge : 2 * Real.pi ≤ θ n := by rw [hreal]; nlinarith [Real.two_pi_pos]
      have hlt : θ n < 2 * Real.pi := by
        have h1 : θ n ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith [Real.two_le_pi]
      exact hlt.not_ge hge
    have hw_lim : Tendsto (fun n : ℕ => (w n : ℂ)) atTop (nhds (z : ℂ)) := by
      have hexp_lim : Tendsto (fun n : ℕ => (Circle.exp (θ n) : ℂ)) atTop (nhds 1) := by
        have hcont : Continuous (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        have h0 : Tendsto (fun n : ℕ => Complex.exp (((θ n : ℝ) : ℂ) * Complex.I))
            atTop (nhds (Complex.exp (((0 : ℝ) : ℂ) * Complex.I))) :=
          (hcont.continuousAt.tendsto).comp tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Circle.coe_exp] using h0
      simpa [w, Circle.coe_mul, hz] using hexp_lim.mul_const (z_star : ℂ)
    have hf_lim : Tendsto (fun n : ℕ =>
        (starRingEnd ℂ (c₀ t) * (w n : ℂ) + c₁ t + c₂ t * (w n : ℂ)).re)
        atTop (nhds (starRingEnd ℂ (c₀ t) * (z : ℂ) + c₁ t + c₂ t * (z : ℂ)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((((continuous_const.mul continuous_id).add continuous_const).add
          (continuous_const.mul continuous_id)).continuousAt.tendsto.comp hw_lim)
    exact le_of_tendsto hf_lim
      (Eventually.of_forall fun n => (hstrict_compl t ht (w n) (hw_ne n)).le)
  · exact (hstrict_compl t ht z hz).le

/-- Punctured-circle strict inwardness (omitting one point `z_star ∈ 𝕊`) together with a
backward solution on `[-2π, 0]` starting at `z_star` whose value at `-2π` does not lie on `𝕊`
implies contraction of `𝕔𝔻` into `𝔻`, hyperbolic/loxodromic Poincaré dynamics, and a unique
globally attracting `2π`-periodic orbit in `𝔻`. -/
theorem proposition_sln_compl_point {c₀ c₁ c₂ : ℝ → ℂ}
    (hc₀ : Continuous c₀) (hc₁ : Continuous c₁) (hc₂ : Continuous c₂)
    (hp₀ : Function.Periodic c₀ (2 * Real.pi)) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (z_star : Circle)
    (hstrict_compl : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ z : Circle, (z : ℂ) ≠ (z_star : ℂ) →
      (starRingEnd ℂ (c₀ t) * (z : ℂ) + c₁ t + c₂ t * (z : ℂ)).re < 0)
    {ζ : ℝ → ℂ}
    (hζ_sol : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc (-2 * Real.pi) 0) ζ)
    (hζ_zero : ζ 0 = (z_star : ℂ)) (hζ_neg : ‖ζ (-2 * Real.pi)‖ ≠ 1) :
    MapsClosedDiscIntoOpenDisc (riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂) ∧
      HasUniqueAttractorInDisc c₀ c₁ c₂ hc₀ hc₁ hc₂ := by
  set ℳ := riccatiPoincareMap c₀ c₁ c₂ hc₀ hc₁ hc₂
  have hin := isRiccatiDiscInwardOn_of_compl_point hstrict_compl
  have hin_ici : IsRiccatiDiscInwardOn c₀ c₁ c₂ (Ici 0) :=
    fun t _ => isRiccatiDiscInwardOn_univ_of_periodic_Icc hp₀ hp₁ hp₂ hin t trivial
  have hden : ∀ z₀ : ℂ, ‖z₀‖ ≤ 1 → ℳ 1 0 * z₀ + ℳ 1 1 ≠ 0 := fun z₀ hz₀ =>
    (exists_riccatiSol_on_Ici_of_isRiccatiDiscInward hc₀ hc₁ hc₂ hin_ici hz₀).1
      (2 * Real.pi) Real.two_pi_pos.le
  have hbdy : ∀ u : Circle, ‖gl2MoebiusEval ℳ (u : ℂ)‖ < 1 := fun u => by
    have hsol :=
      exists_riccatiSol_on_Ici_of_isRiccatiDiscInward hc₀ hc₁ hc₂ hin_ici u.norm_coe.le
    let z : ℝ → ℂ := fun t => gl2MoebiusEval (riccatiPropagatorGL c₀ c₁ c₂ hc₀ hc₁ hc₂ t) u
    have hz_icc : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc 0 (2 * Real.pi)) z :=
      fun s hs => hsol.2.2.1 s hs.1
    by_contra hnot
    push Not at hnot
    have hz_norm1 : ‖z (2 * Real.pi)‖ = 1 :=
      le_antisymm (hsol.2.2.2.1 (2 * Real.pi) Real.two_pi_pos.le) hnot
    by_cases hz_eq : z (2 * Real.pi) = (z_star : ℂ)
    · let ζ_shift : ℝ → ℂ := fun t => ζ (t - 2 * Real.pi)
      have hζ_shift_sol : IsComplexRiccatiSolOn c₀ c₁ c₂ (Icc 0 (2 * Real.pi)) ζ_shift := by
        rw [isComplexRiccatiSolOn_def]
        intro t ht
        have hcomp := hasDerivAt_comp_sub_const
          (hζ_sol (t - 2 * Real.pi) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        refine hcomp.congr_deriv ?_
        rw [riccatiRHS_eq, riccatiRHS_eq, hp₀.sub_eq, hp₁.sub_eq, hp₂.sub_eq]
      have heq_on := riccati_uniqueness_Icc hc₁.continuousOn hc₂.continuousOn hζ_shift_sol hz_icc
        ⟨Real.two_pi_pos.le, le_rfl⟩ (by simp [ζ_shift, hζ_zero, hz_eq])
      have h0 := heq_on ⟨le_rfl, Real.two_pi_pos.le⟩
      have hval : ζ (-2 * Real.pi) = (u : ℂ) := by
        have h0' : ζ (-(2 * Real.pi)) = z 0 := by simpa [ζ_shift] using h0
        have hneg : -(2 * Real.pi) = -2 * Real.pi := by ring
        rw [hneg] at h0'
        dsimp only [z] at h0'
        rw [riccatiPropagatorGL_zero, gl2MoebiusEval_one] at h0'
        exact h0'
      exact hζ_neg (by rw [hval]; exact u.norm_coe)
    · let w_end : Circle := ⟨z (2 * Real.pi), mem_sphere_zero_iff_norm.mpr hz_norm1⟩
      have hg_nonneg := deriv_nonneg_of_le_on_Icc Real.two_pi_pos
        (fun s hs => by
          have hs1 := hsol.2.2.2.1 s hs.1
          rw [hz_norm1, one_pow]
          nlinarith [norm_nonneg (z s)])
        (hasDerivAt_normSq_of_isComplexRiccatiSolOn hz_icc ⟨Real.two_pi_pos.le, le_rfl⟩)
      have hre : starRingEnd ℂ (c₀ (2 * Real.pi)) * z (2 * Real.pi) +
          (c₁ (2 * Real.pi) + c₂ (2 * Real.pi) * z (2 * Real.pi)) *
            (‖z (2 * Real.pi)‖ ^ 2 : ℂ) =
          starRingEnd ℂ (c₀ (2 * Real.pi)) * (w_end : ℂ) + c₁ (2 * Real.pi) +
            c₂ (2 * Real.pi) * (w_end : ℂ) := by
        rw [hz_norm1]
        change starRingEnd ℂ (c₀ (2 * Real.pi)) * (w_end : ℂ) +
            (c₁ (2 * Real.pi) + c₂ (2 * Real.pi) * (w_end : ℂ)) * ((1 : ℝ) ^ 2 : ℂ) = _
        push_cast; ring
      rw [hre] at hg_nonneg
      linarith [hstrict_compl (2 * Real.pi) ⟨Real.two_pi_pos.le, le_rfl⟩ w_end hz_eq]
  have hmaps : MapsClosedDiscIntoOpenDisc ℳ := mapsClosedDiscIntoOpenDisc_of_boundary hden hbdy
  exact ⟨hmaps, proposition_sln_of_mapsClosedDiscIntoOpenDisc hc₀ hc₁ hc₂ hp₀ hp₁ hp₂ hin hmaps⟩

/-! ### Applications to Driven Oscillators and Theta Neurons -/

/-- Continuity of the Riccati coefficient tuple `oscillatorRiccatiCoeffs γ ω₀ W`. -/
lemma continuous_oscillatorRiccatiCoeffs {γ ω₀ : ℝ} {W : ℝ → ℂ} (hW : Continuous W) :
    Continuous (oscillatorRiccatiCoeffs γ ω₀ W).1 ∧
    Continuous (oscillatorRiccatiCoeffs γ ω₀ W).2.1 ∧
    Continuous (oscillatorRiccatiCoeffs γ ω₀ W).2.2 :=
  ⟨continuous_const.mul hW, continuous_const, continuous_const.mul (continuous_star.comp hW)⟩

/-- Continuity of the Riccati coefficient tuple `thetaNeuronRiccatiCoeffs γ η₀ J`. -/
lemma continuous_thetaNeuronRiccatiCoeffs {γ η₀ : ℝ} {J : ℝ → ℝ} (hJ : Continuous J) :
    Continuous (thetaNeuronRiccatiCoeffs γ η₀ J).1 ∧
    Continuous (thetaNeuronRiccatiCoeffs γ η₀ J).2.1 ∧
    Continuous (thetaNeuronRiccatiCoeffs γ η₀ J).2.2 := by
  have hre : Continuous fun t => (((η₀ + J t - 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.add hJ).sub continuous_const)
  have him : Continuous fun t => (((η₀ + J t + 1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.add hJ).add continuous_const)
  refine ⟨continuous_const.mul (continuous_const.add (continuous_const.mul hre)),
    continuous_const.add (continuous_const.mul him),
    continuous_const.mul (continuous_const.add (continuous_const.mul hre))⟩

/-- For `γ > 0` and continuous `2π`-periodic forcing `W`, the driven phase-oscillator
Ott–Antonsen equation has a closed-disc-contracting hyperbolic/loxodromic Poincaré map and admits
a unique globally attracting `2π`-periodic orbit in `𝔻`. -/
theorem oscillator_poincare_periodic_sol {γ : ℝ} (hγ : 0 < γ) (ω₀ : ℝ) {W : ℝ → ℂ}
    (hW : Continuous W) (hW_per : Function.Periodic W (2 * Real.pi)) :
    let c := oscillatorRiccatiCoeffs γ ω₀ W
    let hc := continuous_oscillatorRiccatiCoeffs (γ := γ) (ω₀ := ω₀) hW
    let ℳ := riccatiPoincareMap c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2
    MapsClosedDiscIntoOpenDisc ℳ ∧
    HasUniqueAttractorInDisc c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2 ∧
    (∃ z : ℝ → ℂ,
      (∀ t : ℝ, HasDerivAt z (oscillatorOARHS γ ω₀ W t (z t)) t) ∧
      Function.Periodic z (2 * Real.pi) ∧ (∀ t : ℝ, ‖z t‖ < 1) ∧
      ∀ w : ℝ → ℂ, (∀ t : ℝ, HasDerivAt w (oscillatorOARHS γ ω₀ W t (w t)) t) →
        Function.Periodic w (2 * Real.pi) → ‖w 0‖ ≤ 1 → w = z) := by
  intro c hc ℳ
  have hp₀ : Function.Periodic c.1 (2 * Real.pi) := fun t => by
    change (1 / 2 : ℂ) * W (t + 2 * Real.pi) = (1 / 2 : ℂ) * W t; rw [hW_per t]
  have hp₁ : Function.Periodic c.2.1 (2 * Real.pi) := fun _ => rfl
  have hp₂ : Function.Periodic c.2.2 (2 * Real.pi) := fun t => by
    change -(1 / 2 : ℂ) * starRingEnd ℂ (W (t + 2 * Real.pi)) =
      -(1 / 2 : ℂ) * starRingEnd ℂ (W t)
    rw [hW_per t]
  obtain ⟨hmaps, hattr⟩ :=
    proposition_sln hc.1 hc.2.1 hc.2.2 hp₀ hp₁ hp₂
      (isStrictRiccatiDiscInward_oscillator hγ ω₀ W (Icc 0 (2 * Real.pi)))
  have ⟨_, _, _, _, _, ⟨z, hz_sol, hz_per, hz_lt, _, hz_uniq⟩, _⟩ := hattr
  refine ⟨hmaps, hattr,
    ⟨z, fun t => by simpa only [riccatiRHS_oscillator] using hz_sol t, hz_per, hz_lt,
      fun w hw hw_per hw0 =>
        hz_uniq w (fun t => by simpa only [riccatiRHS_oscillator] using hw t) hw_per hw0⟩⟩

/-- For `γ > 0` and continuous `2π`-periodic input current `J`, if the backward solution starting
at `z(0) = -1` exists on `[-2π, 0]` with `‖z(-2π)‖ ≠ 1`, then the theta-neuron Ott–Antonsen
equation has a closed-disc-contracting hyperbolic/loxodromic Poincaré map and admits a unique
globally attracting `2π`-periodic orbit in `𝔻`. -/
theorem thetaNeuron_poincare_periodic_sol {γ : ℝ} (hγ : 0 < γ) (η₀ : ℝ) {J : ℝ → ℝ}
    (hJ : Continuous J) (hJ_per : Function.Periodic J (2 * Real.pi))
    {ζ : ℝ → ℂ}
    (hζ_sol : ∀ t ∈ Icc (-2 * Real.pi) 0, HasDerivAt ζ (thetaNeuronOARHS γ η₀ J t (ζ t)) t)
    (hζ_zero : ζ 0 = -1) (hζ_neg : ‖ζ (-2 * Real.pi)‖ ≠ 1) :
    let c := thetaNeuronRiccatiCoeffs γ η₀ J
    let hc := continuous_thetaNeuronRiccatiCoeffs (γ := γ) (η₀ := η₀) hJ
    let ℳ := riccatiPoincareMap c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2
    MapsClosedDiscIntoOpenDisc ℳ ∧
    HasUniqueAttractorInDisc c.1 c.2.1 c.2.2 hc.1 hc.2.1 hc.2.2 ∧
    (∃ z : ℝ → ℂ,
      (∀ t : ℝ, HasDerivAt z (thetaNeuronOARHS γ η₀ J t (z t)) t) ∧
      Function.Periodic z (2 * Real.pi) ∧ (∀ t : ℝ, ‖z t‖ < 1) ∧
      ∀ w : ℝ → ℂ, (∀ t : ℝ, HasDerivAt w (thetaNeuronOARHS γ η₀ J t (w t)) t) →
        Function.Periodic w (2 * Real.pi) → ‖w 0‖ ≤ 1 → w = z) := by
  intro c hc ℳ
  have hp₀ : Function.Periodic c.1 (2 * Real.pi) := fun t => by
    change (1 / 2 : ℂ) * ((-γ : ℂ) + Complex.I * ((η₀ + J (t + 2 * Real.pi) - 1 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * ((-γ : ℂ) + Complex.I * ((η₀ + J t - 1 : ℝ) : ℂ))
    rw [hJ_per t]
  have hp₁ : Function.Periodic c.2.1 (2 * Real.pi) := fun t => by
    change (-γ : ℂ) + Complex.I * ((η₀ + J (t + 2 * Real.pi) + 1 : ℝ) : ℂ) =
      (-γ : ℂ) + Complex.I * ((η₀ + J t + 1 : ℝ) : ℂ)
    rw [hJ_per t]
  have hp₂ : Function.Periodic c.2.2 (2 * Real.pi) := hp₀
  have hstrict_compl : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ z : Circle,
      (z : ℂ) ≠ ((-1 : Circle) : ℂ) →
        (starRingEnd ℂ (c.1 t) * (z : ℂ) + c.2.1 t + c.2.2 t * (z : ℂ)).re < 0 :=
    fun t _ z hz =>
      isStrictRiccatiDiscInward_thetaNeuron_compl_neg_one hγ η₀ J t (by simpa using hz)
  obtain ⟨hmaps, hattr⟩ :=
    proposition_sln_compl_point hc.1 hc.2.1 hc.2.2 hp₀ hp₁ hp₂ (-1 : Circle) hstrict_compl
      ((isComplexRiccatiSolOn_thetaNeuron_iff γ η₀ J (Icc (-2 * Real.pi) 0) ζ).mpr hζ_sol)
      (by simpa using hζ_zero) hζ_neg
  have ⟨_, _, _, _, _, ⟨z, hz_sol, hz_per, hz_lt, _, hz_uniq⟩, _⟩ := hattr
  refine ⟨hmaps, hattr,
    ⟨z, fun t => by simpa only [riccatiRHS_thetaNeuron] using hz_sol t, hz_per, hz_lt,
      fun w hw hw_per hw0 =>
        hz_uniq w (fun t => by simpa only [riccatiRHS_thetaNeuron] using hw t) hw_per hw0⟩⟩

end

end Papers.arxiv_2206_01481
