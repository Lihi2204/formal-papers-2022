module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Chertock, P. Degond, G. Dimarco, M.
   Lukáčová-Medviďová, A. Ruhi, "On a hybrid continuum-kinetic model for complex fluids",
   arXiv:2202.00327v1, https://arxiv.org/abs/2202.00327v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.Isentropic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Macroscopic Continuum Models and 2D Conservative Forms (`arXiv:2202.00327`)

Formalization of the macroscopic continuum fluid models and 2D conservative vector forms from
Chertock--Degond--Dimarco--Lukáčová-Medviďová--Ruhi, *On a hybrid continuum-kinetic model for
complex fluids* (`arXiv:2202.00327`), on spacetime `ℝ × EuclideanSpace ℝ (Fin d)`.
The linearized `HM2` perturbation system and damped acoustic-viscous wave witness live in
`Papers.arxiv_2202_00327.ContinuumLinearization`.

## Main declarations

- **Spacetime operators & calculus API**: `upperHalfSpace`, `timeDeriv`, `spacePartial`,
  `spaceGrad`, `velJac`, `spaceDiv`, `tensorDiv`, `outerProd`, `directionalAdvection`, plus
  product/sum/component differentiation helpers (`diff_of_c`, `contDiffOn_spacePartial`,
  `timeDeriv_add`, `spacePartial_add`, `spaceDiv_smul`, `tensorDiv_add`, `tensorDiv_const_smul`,
  `tensorDiv_scalar_one`, `spacePartial_exp_trig_2d`).
- **Classical models**: `idealGasPressure`, `idealGasPressure_eq_isenPressure`,
  `cauchyMassResidual`, `cauchyMomentumResidual`, `IsCauchyFluidSolution`, `eulerStressTensor`,
  `cauchyTotalStress`, `IsEulerSolution`, `isEulerSolution_iff_isCauchyFluidSolution`,
  `newtonianViscousStress`, `trace_newtonianViscousStress`, `IsNavierStokesNRRSolution`,
  `isNavierStokesNRRSolution_iff_isCauchyFluidSolution`, `nsViscousStress`,
  `IsNavierStokesIsentropicSolution`, `isNavierStokesIsentropicSolution_iff_isCauchyFluidSolution`.
- **Hybrid multiscale model (`HM2`)**: `hmmTau`, `hmmViscousStress`, `hm2MassResidual`,
  `hm2MomentumResidual`, `IsHM2Solution`, `isHM2Solution_to_isCauchyFluidSolution`,
  `isEulerSolution_of_isHM2Solution_of_hmmTau_eq_zero`,
  `isHM2Solution_iff_isEulerSolution_of_hmmTau_eq_zero`,
  `isHM2Solution_alpha_zero_iff_isEulerSolution`, `isHM2Solution_tauHat_zero_iff_isEulerSolution`,
  `hm2VelocityMomentumResidual`, `IsHM2VelocityFormSolution`, `conservativeMomentumLHS_eq`,
  `isHM2Solution_iff_velocityForm`, `isHM2Solution_iff_invDensityVelocityForm`.
- **2D conservative forms**: `hmmState2D`, `hmmFluxX2D`, `hmmFluxY2D`, `hmmStress2D`,
  `hmmSource2D`, `nsStress2D`, `nsSource2D`, `IsConservative2DSolution`,
  `isHM2Solution_fin2_iff_conservative2D`, `isNavierStokesIsentropic_fin2_iff_conservative2D`.
- **Nonlinear witnesses**: `constDensity`, `constVelocity`, `isEulerSolution_const`,
  `isHM2Solution_const`, `accelVelocity`, `not_isHM2Solution_accel`, `not_isEulerSolution_accel`,
  `kolmogorovShear2D`, `kolmogorovShear2D_nonconst`, `isHM2Solution_kolmogorovShear2D`.

## Source correspondence

Corresponds to `Hybrid_complex_fluids_submitted.tex`:
Sections 2.1 (`\label{sec2.1}`, `\label{eq2}`, `\label{eq3}`, `\label{NRR}`), 2.3
(`\label{HM2_vector_form}`), and 4.2 / 4.2.1 (`\label{Euler_eq}`, `\label{eq:euler_sys}`,
`\label{eqn.tauVisc}`, `\label{NS}`, `\label{eq:S}`, `\label{eqn.tauNS}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_00327

open Set Filter Topology
open scoped ContDiff Matrix

/-! ### 1. Spacetime Differential Operators and Regularity Helpers -/

section DifferentialOperators

/-- Open forward spacetime half-space $\{(t, \mathbf{x}) \mid t > 0\}$. -/
def upperHalfSpace (d : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | 0 < p.1}
theorem upperHalfSpace_def (d : ℕ) :
    upperHalfSpace d = {p : ℝ × EuclideanSpace ℝ (Fin d) | 0 < p.1} := rfl
@[simp, grind =] theorem mem_upperHalfSpace_iff {d : ℕ} {p : ℝ × EuclideanSpace ℝ (Fin d)} :
    p ∈ upperHalfSpace d ↔ 0 < p.1 := Iff.rfl
/-- `upperHalfSpace d` is open in $\mathbb{R} \times \mathbb{R}^d$. -/
theorem isOpen_upperHalfSpace (d : ℕ) : IsOpen (upperHalfSpace d) :=
  isOpen_lt continuous_const continuous_fst
/-- Time partial derivative $\partial_t f(t, \mathbf{x})$. -/
def timeDeriv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d)) : E :=
  deriv (fun s ↦ f (s, p.2)) p.1
theorem timeDeriv_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × EuclideanSpace ℝ (Fin d) → E) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    timeDeriv f p = deriv (fun s ↦ f (s, p.2)) p.1 := rfl
/-- `j`-th spatial partial derivative $\partial_{x_j} f(t, \mathbf{x})$. -/
def spacePartial {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : ℝ × EuclideanSpace ℝ (Fin d) → E)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : E :=
  fderiv ℝ (fun y ↦ f (p.1, y)) p.2 (EuclideanSpace.single j (1 : ℝ))
theorem spacePartial_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (f : ℝ × EuclideanSpace ℝ (Fin d) → E)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : spacePartial j f p =
      fderiv ℝ (fun y ↦ f (p.1, y)) p.2 (EuclideanSpace.single j (1 : ℝ)) := rfl
/-- Spatial gradient $\nabla_{\mathbf{x}} f(t, \mathbf{x}) \in \mathbb{R}^d$. -/
def spaceGrad {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ spacePartial i f p)
theorem spaceGrad_def {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spaceGrad f p = WithLp.toLp 2 (fun i ↦ spacePartial i f p) := rfl
@[simp, grind =] theorem spaceGrad_apply {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) : spaceGrad f p i = spacePartial i f p := rfl
/-- Spatial Jacobian matrix $\nabla_{\mathbf{x}} \mathbf{u}(p)$. -/
def velJac {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ spacePartial j (fun q ↦ u q i) p
theorem velJac_def {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    velJac u p = Matrix.of fun i j ↦ spacePartial j (fun q ↦ u q i) p := rfl
@[simp, grind =] theorem velJac_apply {d : ℕ}
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    velJac u p i j = spacePartial j (fun q ↦ u q i) p := rfl
/-- Spatial divergence $\nabla_{\mathbf{x}} \cdot \mathbf{u}(p)$. -/
def spaceDiv {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i : Fin d, spacePartial i (fun q ↦ u q i) p
theorem spaceDiv_def {d : ℕ} (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spaceDiv u p = ∑ i : Fin d, spacePartial i (fun q ↦ u q i) p := rfl
/-- Row-wise spatial divergence $\nabla_{\mathbf{x}} \cdot \mathbb{T}(p)$. -/
def tensorDiv {d : ℕ} (T : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, spacePartial j (fun q ↦ T q i j) p)
theorem tensorDiv_def {d : ℕ} (T : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : tensorDiv T p =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, spacePartial j (fun q ↦ T q i j) p) := rfl
@[simp, grind =] theorem tensorDiv_apply {d : ℕ}
    (T : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tensorDiv T p i = ∑ j : Fin d, spacePartial j (fun q ↦ T q i j) p := rfl
/-- Outer tensor product $\mathbf{v} \otimes \mathbf{w}$ on `EuclideanSpace ℝ (Fin d)`. -/
def outerProd {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ v i * w j
theorem outerProd_def {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    outerProd v w = Matrix.of fun i j ↦ v i * w j := rfl
@[simp, grind =] theorem outerProd_apply {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    outerProd v w i j = v i * w j := rfl
/-- Directional advection $(\mathbf{v} \cdot \nabla_{\mathbf{x}}) \mathbf{u}(p)$. -/
def directionalAdvection {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, v j * spacePartial j (fun q ↦ u q i) p)
theorem directionalAdvection_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : directionalAdvection v u p =
      WithLp.toLp 2 (fun i ↦ ∑ j : Fin d, v j * spacePartial j (fun q ↦ u q i) p) := rfl
@[simp, grind =] theorem directionalAdvection_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    directionalAdvection v u p i = ∑ j : Fin d, v j * spacePartial j (fun q ↦ u q i) p := rfl

end DifferentialOperators

section CalculusHelpers

/-- Time-slice differentiability of a spacetime-differentiable map. -/
theorem diff_time {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × EuclideanSpace ℝ (Fin d) → E} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f p) : DifferentiableAt ℝ (fun s ↦ f (s, p.2)) p.1 :=
  hf.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))
/-- Spatial-slice differentiability of a spacetime-differentiable map. -/
theorem diff_space {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × EuclideanSpace ℝ (Fin d) → E} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f p) : DifferentiableAt ℝ (fun y ↦ f (p.1, y)) p.2 :=
  hf.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
/-- A $C^2$ map on open $\Omega$ has $C^1$ spatial partial derivatives on $\Omega$. -/
theorem contDiffOn_spacePartial {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (j : Fin d)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → E} (hf : ContDiffOn ℝ 2 f Ω) :
    ContDiffOn ℝ 1 (spacePartial j f) Ω := by
  have hfd := hf.fderiv_of_isOpen hΩ (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  refine ((ContinuousLinearMap.apply ℝ E
    ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hfd).congr fun q hq ↦ ?_
  have hd : DifferentiableAt ℝ f (q.1, q.2) :=
    (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by norm_num)
  have hc := hd.hasFDerivAt.comp q.2 ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2))
  rw [spacePartial_def, show (fun y ↦ f (q.1, y)) = f ∘ Prod.mk q.1 from rfl, hc.fderiv]; rfl
/-- Pointwise differentiability from `ContDiffOn` of order $n \ge 1$ on open $\Omega$. -/
theorem diff_of_c {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {n : WithTop ℕ∞} (hn : 1 ≤ n)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → E} (hf : ContDiffOn ℝ n f Ω)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω) : DifferentiableAt ℝ f p :=
  (hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (lt_of_lt_of_le (by norm_num) hn).ne'
/-- Component differentiability of a differentiable `EuclideanSpace` field. -/
theorem diff_coord {d : ℕ} {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u p) (i : Fin d) :
    DifferentiableAt ℝ (fun q ↦ u q i) p := ((differentiableAt_piLp 2).mp hu) i
/-- Component `ContDiffOn` regularity of a `ContDiffOn` `EuclideanSpace` field. -/
theorem cd_coord {d : ℕ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {n : WithTop ℕ∞}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ n u Ω)
    (i : Fin d) : ContDiffOn ℝ n (fun q ↦ u q i) Ω := ((contDiffOn_piLp 2).mp hu) i
/-- Time derivative of a constant field vanishes. -/
@[simp] theorem timeDeriv_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (p : ℝ × EuclideanSpace ℝ (Fin d)) : timeDeriv (fun _ ↦ c) p = 0 := by
  simp [timeDeriv_def]
/-- Spatial partial derivative of a constant field vanishes. -/
@[simp] theorem spacePartial_const {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (c : E) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spacePartial j (fun _ ↦ c) p = 0 := by simp [spacePartial_def]
/-- Linearity of `timeDeriv` under addition. -/
theorem timeDeriv_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → E} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    timeDeriv (fun q ↦ f q + g q) p = timeDeriv f p + timeDeriv g p :=
  deriv_fun_add (diff_time hf) (diff_time hg)
/-- Linearity of `spacePartial` under addition. -/
theorem spacePartial_add {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) {f g : ℝ × EuclideanSpace ℝ (Fin d) → E} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    spacePartial j (fun q ↦ f q + g q) p = spacePartial j f p + spacePartial j g p := by
  rw [spacePartial_def, fderiv_fun_add (diff_space hf) (diff_space hg), add_apply]; rfl
/-- Linearity of `timeDeriv` under scalar multiplication. -/
theorem timeDeriv_const_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → E} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f p) : timeDeriv (fun q ↦ c • f q) p = c • timeDeriv f p :=
  deriv_const_smul c (diff_time hf)
/-- Linearity of `spacePartial` under scalar multiplication. -/
theorem spacePartial_const_smul {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : Fin d) (c : ℝ) {f : ℝ × EuclideanSpace ℝ (Fin d) → E}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f p) :
    spacePartial j (fun q ↦ c • f q) p = c • spacePartial j f p := by
  rw [spacePartial_def, fderiv_fun_const_smul (diff_space hf) c, smul_apply]; rfl
/-- Leibniz product rule for `timeDeriv`. -/
theorem timeDeriv_mul {d : ℕ} {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    timeDeriv (fun q ↦ f q * g q) p = timeDeriv f p * g p + f p * timeDeriv g p :=
  deriv_fun_mul (diff_time hf) (diff_time hg)
/-- Leibniz product rule for `spacePartial`. -/
theorem spacePartial_mul {d : ℕ} (j : Fin d) {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) :
    spacePartial j (fun q ↦ f q * g q) p = spacePartial j f p * g p + f p * spacePartial j g p := by
  rw [spacePartial_def, fderiv_fun_mul (diff_space hf) (diff_space hg), add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, spacePartial_def, spacePartial_def]; ring
/-- Component projection commutes with `timeDeriv` on `EuclideanSpace ℝ (Fin d)`. -/
theorem timeDeriv_coord {d : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u p) (i : Fin d) :
    timeDeriv u p i = timeDeriv (fun q ↦ u q i) p :=
  ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (u p) i).comp_hasDerivAt p.1
    (diff_time hu).hasDerivAt).deriv.symm
/-- Component projection commutes with `timeDeriv` on `Fin m → ℝ`. -/
theorem timeDeriv_pi {d m : ℕ} {Q : ℝ × EuclideanSpace ℝ (Fin d) → Fin m → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hQ : ∀ i, DifferentiableAt ℝ (fun q ↦ Q q i) p)
    (i : Fin m) : timeDeriv Q p i = timeDeriv (fun q ↦ Q q i) p :=
  ((hasDerivAt_pi.mp (diff_time (differentiableAt_pi.mpr hQ)).hasDerivAt) i).deriv.symm
/-- Component projection commutes with `spacePartial` on `Fin m → ℝ`. -/
theorem spacePartial_pi {d m : ℕ} (j : Fin d)
    {Q : ℝ × EuclideanSpace ℝ (Fin d) → Fin m → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin d)}
    (hQ : ∀ i, DifferentiableAt ℝ (fun q ↦ Q q i) p) (i : Fin m) :
    spacePartial j Q p i = spacePartial j (fun q ↦ Q q i) p := by
  have hfd := (hasFDerivAt_pi'.mp (diff_space (differentiableAt_pi.mpr hQ)).hasFDerivAt) i
  exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
    hfd.fderiv.symm
/-- Locality of `tensorDiv` on an open set $\Omega$. -/
theorem tensorDiv_congr_of_isOpen {d : ℕ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω)
    {A B : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hAB : ∀ q ∈ Ω, A q = B q) : tensorDiv A p = tensorDiv B p := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (p.1, y)) :=
    continuous_const.prodMk continuous_id
  have hnhds : (fun y ↦ (p.1, y)) ⁻¹' Ω ∈ 𝓝 p.2 :=
    hcont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hp)
  ext i; simp only [tensorDiv_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hev : (fun y ↦ A (p.1, y) i j) =ᶠ[𝓝 p.2] fun y ↦ B (p.1, y) i j := by
    filter_upwards [hnhds] with y hy
    exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) (hAB (p.1, y) hy)
  rw [spacePartial_def, spacePartial_def, hev.fderiv_eq]
/-- Divergence of a constant vector field vanishes. -/
theorem spaceDiv_const {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : spaceDiv (fun _ ↦ c) p = 0 := by simp [spaceDiv_def]
/-- Additivity of `spaceDiv`. -/
theorem spaceDiv_add {d : ℕ}
    {u v : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) :
    spaceDiv (fun q ↦ u q + v q) p = spaceDiv u p + spaceDiv v p := by
  simp only [spaceDiv_def, PiLp.add_apply]; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ spacePartial_add i (diff_coord hu i) (diff_coord hv i)
/-- Scalar homogeneity of `spaceDiv`. -/
theorem spaceDiv_const_smul {d : ℕ} (c : ℝ)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hu : DifferentiableAt ℝ u p) :
    spaceDiv (fun q ↦ c • u q) p = c * spaceDiv u p := by
  simp only [spaceDiv_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ spacePartial_const_smul i c (diff_coord hu i)
/-- Product rule for divergence of a scalar times a vector field. -/
theorem spaceDiv_smul {d : ℕ} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : DifferentiableAt ℝ ρ p)
    (hu : DifferentiableAt ℝ u p) :
    spaceDiv (fun q ↦ ρ q • u q) p = ρ p * spaceDiv u p + inner ℝ (u p) (spaceGrad ρ p) := by
  simp only [spaceDiv_def, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, spaceGrad_apply,
    RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_congr rfl fun i _ ↦ spacePartial_mul i hρ (diff_coord hu i),
    Finset.sum_add_distrib, ← Finset.mul_sum]; ring
/-- Tensor divergence of a constant matrix field vanishes. -/
theorem tensorDiv_const {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : tensorDiv (fun _ ↦ M) p = 0 := by
  ext i; simp [tensorDiv_apply]
/-- Additivity of `tensorDiv`. -/
theorem tensorDiv_add {d : ℕ}
    {A B : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hA : ∀ i j, DifferentiableAt ℝ (fun q ↦ A q i j) p)
    (hB : ∀ i j, DifferentiableAt ℝ (fun q ↦ B q i j) p) :
    tensorDiv (fun q ↦ A q + B q) p = tensorDiv A p + tensorDiv B p := by
  ext i; simp only [tensorDiv_apply, PiLp.add_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ spacePartial_add j (hA i j) (hB i j)
/-- Scalar homogeneity of `tensorDiv`. -/
theorem tensorDiv_const_smul {d : ℕ} (c : ℝ)
    {A : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hA : ∀ i j, DifferentiableAt ℝ (fun q ↦ A q i j) p) :
    tensorDiv (fun q ↦ c • A q) p = c • tensorDiv A p := by
  ext i
  simp only [tensorDiv_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simpa only [smul_eq_mul] using spacePartial_const_smul j c (hA i j)

/-- Tensor divergence of a scalar multiple of the identity equals the spatial gradient. -/
theorem tensorDiv_scalar_one {d : ℕ} {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} :
    tensorDiv (fun q ↦ f q • (1 : Matrix (Fin d) (Fin d) ℝ)) p = spaceGrad f p := by
  ext i; rw [tensorDiv_apply, spaceGrad_apply]
  have hs : ∑ j : Fin d, spacePartial j (fun q ↦ (f q • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) p =
      ∑ j : Fin d, if i = j then spacePartial i f p else 0 := Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hs]; simp

end CalculusHelpers

/-! ### 2. Ideal Gas EOS, General Cauchy Balance, Euler, and Navier–Stokes Systems -/

section ConstitutiveAndClassicalModels

/-- Ideal gas equation of state $p_{\mathrm{ideal}}(R, T, \rho) = \rho R T$. -/
def idealGasPressure (R T ρ : ℝ) : ℝ := ρ * R * T
theorem idealGasPressure_def (R T ρ : ℝ) : idealGasPressure R T ρ = ρ * R * T := rfl
@[simp, grind =] theorem idealGasPressure_zero_density (R T : ℝ) :
    idealGasPressure R T 0 = 0 := by simp [idealGasPressure_def]
@[simp, grind =] theorem idealGasPressure_one_one (ρ : ℝ) :
    idealGasPressure 1 1 ρ = ρ := by simp [idealGasPressure_def]
/-- Bridge to `CompressibleEuler.isenPressure`: for $\rho \ge 0$, $p_{\mathrm{ideal}}(R, T, \rho)
= p_{\mathrm{isen}}(RT, 1, \rho)$. -/
theorem idealGasPressure_eq_isenPressure (R T : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    idealGasPressure R T ρ = CompressibleEuler.isenPressure (R * T) 1 ρ := by
  have hnn : 0 ≤ ρ := hρ
  rw [idealGasPressure_def, CompressibleEuler.isenPressure_def, Real.rpow_one]; ring
/-- General Cauchy mass residual $\partial_t \rho + \nabla_{\mathbf{x}} \cdot (\rho \mathbf{u})$. -/
def cauchyMassResidual {d : ℕ} (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ := timeDeriv ρ p + spaceDiv (fun q ↦ ρ q • u q) p
theorem cauchyMassResidual_def {d : ℕ} (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    cauchyMassResidual ρ u p = timeDeriv ρ p + spaceDiv (fun q ↦ ρ q • u q) p := rfl
/-- General Cauchy momentum residual. -/
def cauchyMomentumResidual {d : ℕ} (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T_tensor : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  timeDeriv (fun q ↦ ρ q • u q) p +
    tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p - tensorDiv T_tensor p
theorem cauchyMomentumResidual_def {d : ℕ} (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T_tensor : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    cauchyMomentumResidual ρ u T_tensor p = timeDeriv (fun q ↦ ρ q • u q) p +
      tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p - tensorDiv T_tensor p := rfl
/-- Classical $C^1$ solution predicate on open $\Omega$ for the general Cauchy balance system. -/
def IsCauchyFluidSolution {d : ℕ} (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T_tensor : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧ ContDiffOn ℝ 1 u Ω ∧
    (∀ i j : Fin d, ContDiffOn ℝ 1 (fun q ↦ T_tensor q i j) Ω) ∧
    (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
    (∀ p ∈ Ω, cauchyMomentumResidual ρ u T_tensor p = 0)
theorem isCauchyFluidSolution_def {d : ℕ} (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (T_tensor : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsCauchyFluidSolution Ω ρ u T_tensor ↔ IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧ ContDiffOn ℝ 1 u Ω ∧
      (∀ i j : Fin d, ContDiffOn ℝ 1 (fun q ↦ T_tensor q i j) Ω) ∧
      (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
      (∀ p ∈ Ω, cauchyMomentumResidual ρ u T_tensor p = 0) := Iff.rfl
/-- Inviscid Euler Cauchy stress tensor $\mathbb{T}_{\mathrm{Euler}} = -p \mathbb{I}$. -/
def eulerStressTensor {d : ℕ} (p_scalar : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (-p_scalar) • (1 : Matrix (Fin d) (Fin d) ℝ)
theorem eulerStressTensor_def {d : ℕ} (p_scalar : ℝ) :
    eulerStressTensor (d := d) p_scalar = (-p_scalar) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
@[simp, grind =] theorem eulerStressTensor_apply {d : ℕ} (p_scalar : ℝ) (i j : Fin d) :
    eulerStressTensor p_scalar i j = if i = j then -p_scalar else 0 := by
  simp [eulerStressTensor_def, Matrix.one_apply]
/-- Viscous decomposition of the Cauchy stress tensor $\mathbb{T} = -p \mathbb{I} + \mathbb{S}$. -/
def cauchyTotalStress {d : ℕ} (p_scalar : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := eulerStressTensor p_scalar + S
theorem cauchyTotalStress_def {d : ℕ} (p_scalar : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    cauchyTotalStress p_scalar S = eulerStressTensor p_scalar + S := rfl
@[simp, grind =] theorem cauchyTotalStress_apply {d : ℕ} (p_scalar : ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    cauchyTotalStress p_scalar S i j = (if i = j then -p_scalar else 0) + S i j := by
  simp [cauchyTotalStress_def]
/-- Classical $C^1$ solution predicate on open $\Omega$ for the compressible Euler equations. -/
def IsEulerSolution {d : ℕ} (R T : ℝ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧ ContDiffOn ℝ 1 u Ω ∧
    (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
    (∀ p ∈ Ω, timeDeriv (fun q ↦ ρ q • u q) p +
      tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
      spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p = 0)
theorem isEulerSolution_def {d : ℕ} (R T : ℝ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsEulerSolution R T Ω ρ u ↔ IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧ ContDiffOn ℝ 1 u Ω ∧
      (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
      (∀ p ∈ Ω, timeDeriv (fun q ↦ ρ q • u q) p +
        tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
        spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p = 0) := Iff.rfl

private lemma tensorDiv_eulerStress_eq {d : ℕ} (R T : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiffOn ℝ 1 ρ Ω)
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hp : p ∈ Ω) :
    tensorDiv (fun q ↦ eulerStressTensor (idealGasPressure R T (ρ q))) p =
      -spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p := by
  have hp_diff : DifferentiableAt ℝ (fun q ↦ idealGasPressure R T (ρ q)) p :=
    ((diff_of_c hΩ le_rfl hρ hp).fun_mul (differentiableAt_const R)).fun_mul
      (differentiableAt_const T)
  rw [show (fun q ↦ eulerStressTensor (idealGasPressure R T (ρ q))) =
      fun q ↦ (-idealGasPressure R T (ρ q)) • (1 : Matrix (Fin d) (Fin d) ℝ) from rfl,
    tensorDiv_scalar_one]
  ext i; rw [spaceGrad_apply, PiLp.neg_apply, spaceGrad_apply,
    show (fun q ↦ -idealGasPressure R T (ρ q)) = fun q ↦ (-1 : ℝ) • idealGasPressure R T (ρ q)
      from by ext q; simp,
    spacePartial_const_smul i (-1 : ℝ) hp_diff, neg_one_smul]

private lemma contDiffOn_eulerStress_entry {d : ℕ} (R T : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiffOn ℝ 1 ρ Ω) (i j : Fin d) :
    ContDiffOn ℝ 1 (fun q ↦ eulerStressTensor (idealGasPressure R T (ρ q)) i j) Ω := by
  by_cases hij : i = j
  · refine ((hρ.const_smul (R * T)).neg).congr fun q _ ↦ ?_
    simp [hij, idealGasPressure_def, smul_eq_mul]; ring
  · simpa [hij] using contDiffOn_const

private lemma cauchyTotalStress_iff_viscous {d : ℕ} (R T : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {S : ℝ × EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hSc : IsOpen Ω → ContDiffOn ℝ 1 ρ Ω →
      ∀ i j, ContDiffOn ℝ 1 (fun q ↦ S q i j) Ω) :
    (IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧ ContDiffOn ℝ 1 u Ω ∧
      (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
      (∀ p ∈ Ω, timeDeriv (fun q ↦ ρ q • u q) p +
        tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
        spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p - tensorDiv S p = 0)) ↔
    IsCauchyFluidSolution Ω ρ u
      (fun q ↦ cauchyTotalStress (idealGasPressure R T (ρ q)) (S q)) := by
  have hmom_eq : ∀ (hΩ : IsOpen Ω) (hρ : ContDiffOn ℝ 1 ρ Ω) {p}, p ∈ Ω →
      cauchyMomentumResidual ρ u (fun q ↦ cauchyTotalStress (idealGasPressure R T (ρ q)) (S q)) p =
        timeDeriv (fun q ↦ ρ q • u q) p + tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
          spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p - tensorDiv S p := fun hΩ hρ p hp ↦ by
    have hp_d := fun i j ↦ diff_of_c hΩ le_rfl (contDiffOn_eulerStress_entry R T hρ i j) hp
    have hs_d := fun i j ↦ diff_of_c hΩ le_rfl (hSc hΩ hρ i j) hp
    rw [cauchyMomentumResidual_def, show (fun q ↦ cauchyTotalStress (idealGasPressure R T (ρ q))
        (S q)) = fun q ↦ eulerStressTensor (idealGasPressure R T (ρ q)) + S q from rfl,
      tensorDiv_add hp_d hs_d, tensorDiv_eulerStress_eq R T hΩ hρ hp]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply]; ring
  exact ⟨fun ⟨hΩ, hρ, hu, hmass, hmom⟩ ↦ ⟨hΩ, hρ, hu,
      fun i j ↦ (contDiffOn_eulerStress_entry R T hρ i j).add (hSc hΩ hρ i j), hmass,
      fun p hp ↦ (hmom_eq hΩ hρ hp).symm ▸ hmom p hp⟩,
    fun ⟨hΩ, hρ, hu, _, hmass, hmom⟩ ↦ ⟨hΩ, hρ, hu, hmass,
      fun p hp ↦ (hmom_eq hΩ hρ hp) ▸ hmom p hp⟩⟩

/-- Equivalence between `IsEulerSolution` and `IsCauchyFluidSolution` with stress
$-p \mathbb{I}$. -/
theorem isEulerSolution_iff_isCauchyFluidSolution {d : ℕ} {R T : ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsEulerSolution R T Ω ρ u ↔
      IsCauchyFluidSolution Ω ρ u (fun q ↦ eulerStressTensor (idealGasPressure R T (ρ q))) := by
  rw [isEulerSolution_def]
  simpa [cauchyTotalStress_def, tensorDiv_const] using cauchyTotalStress_iff_viscous R T
    (Ω := Ω) (ρ := ρ) (u := u) (S := fun _ ↦ 0) (fun _ _ _ _ ↦ contDiffOn_const)

/-- Newton rheological rule (`NRR`) viscous stress tensor (guarded by $0 < d$). -/
def newtonianViscousStress {d : ℕ} (μ lam : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  μ • (velJac u p + (velJac u p)ᵀ -
      ((2 : ℝ) / (d : ℝ)) • (spaceDiv u p • (1 : Matrix (Fin d) (Fin d) ℝ))) +
    lam • (spaceDiv u p • (1 : Matrix (Fin d) (Fin d) ℝ))
theorem newtonianViscousStress_def {d : ℕ} (μ lam : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    newtonianViscousStress μ lam u p = μ • (velJac u p + (velJac u p)ᵀ -
      ((2 : ℝ) / (d : ℝ)) • (spaceDiv u p • (1 : Matrix (Fin d) (Fin d) ℝ))) +
      lam • (spaceDiv u p • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl

/-- When $0 < d$, the trace of `newtonianViscousStress μ lam u p` equals
$d \lambda (\nabla_{\mathbf{x}} \cdot \mathbf{u}(p))$. -/
theorem trace_newtonianViscousStress {d : ℕ} (hd : 0 < d) (μ lam : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    (newtonianViscousStress μ lam u p).trace = (d : ℝ) * lam * spaceDiv u p := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [newtonianViscousStress_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  have htr : (velJac u p).trace = spaceDiv u p := rfl
  rw [htr, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; field_simp [hd_ne]; ring

/-- Classical solution predicate on open $\Omega$ for compressible Navier--Stokes (`NRR`,
$d > 0$). -/
def IsNavierStokesNRRSolution {d : ℕ} (μ lam R T : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < d ∧ IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
    (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
    (∀ p ∈ Ω, timeDeriv (fun q ↦ ρ q • u q) p +
      tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
      spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p -
      tensorDiv (newtonianViscousStress μ lam u) p = 0)
theorem isNavierStokesNRRSolution_def {d : ℕ} (μ lam R T : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsNavierStokesNRRSolution μ lam R T Ω ρ u ↔ 0 < d ∧ IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧
      ContDiffOn ℝ 2 u Ω ∧ (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
      (∀ p ∈ Ω, timeDeriv (fun q ↦ ρ q • u q) p +
        tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
        spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p -
        tensorDiv (newtonianViscousStress μ lam u) p = 0) := Iff.rfl

private lemma contDiffOn_newtonianViscousStress {d : ℕ} (μ lam : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u Ω) (i j : Fin d) :
    ContDiffOn ℝ 1 (fun q ↦ newtonianViscousStress μ lam u q i j) Ω := by
  have hpart := fun k l ↦ contDiffOn_spacePartial hΩ l (cd_coord hu k)
  have hdiv : ContDiffOn ℝ 1 (spaceDiv u) Ω := ContDiffOn.sum fun k _ ↦ hpart k k
  have h1 : ContDiffOn ℝ 1 (fun _ ↦ if i = j then (1 : ℝ) else 0) Ω := contDiffOn_const
  exact (((contDiffOn_const (c := μ)).mul (((hpart i j).add (hpart j i)).sub
    ((contDiffOn_const (c := (2 : ℝ) / d)).mul (hdiv.mul h1)))).add
    ((contDiffOn_const (c := lam)).mul (hdiv.mul h1))).congr fun q _ ↦ by
    simp [newtonianViscousStress_def, Matrix.one_apply]

/-- Equivalence between `IsNavierStokesNRRSolution` and `IsCauchyFluidSolution`. -/
theorem isNavierStokesNRRSolution_iff_isCauchyFluidSolution {d : ℕ} (hd : 0 < d)
    {μ lam R T : ℝ} {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u Ω) :
    IsNavierStokesNRRSolution μ lam R T Ω ρ u ↔
      IsCauchyFluidSolution Ω ρ u (fun q ↦ cauchyTotalStress (idealGasPressure R T (ρ q))
        (newtonianViscousStress μ lam u q)) := by
  rw [← cauchyTotalStress_iff_viscous R T
    (fun hΩ _ ↦ contDiffOn_newtonianViscousStress μ lam hΩ hu)]
  exact ⟨fun ⟨_, hΩ, hρ, _, hm, hmom⟩ ↦ ⟨hΩ, hρ, hu.of_le (by norm_num), hm, hmom⟩,
    fun ⟨hΩ, hρ, _, hm, hmom⟩ ↦ ⟨hd, hΩ, hρ, hu, hm, hmom⟩⟩

/-- Isentropic Navier--Stokes viscous stress tensor
$\varepsilon R T \rho (\nabla_{\mathbf{x}} \mathbf{u} + \nabla_{\mathbf{x}} \mathbf{u}^T)$. -/
def nsViscousStress {d : ℕ} (eps R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (eps * R * T * ρ p) • (velJac u p + (velJac u p)ᵀ)
theorem nsViscousStress_def {d : ℕ} (eps R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    nsViscousStress eps R T ρ u p = (eps * R * T * ρ p) • (velJac u p + (velJac u p)ᵀ) := rfl
@[simp, grind =] theorem nsViscousStress_apply {d : ℕ} (eps R T : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    nsViscousStress eps R T ρ u p i j = (eps * R * T * ρ p) *
      (spacePartial j (fun q ↦ u q i) p + spacePartial i (fun q ↦ u q j) p) := by
  simp [nsViscousStress_def, Matrix.transpose_apply]

/-- Classical solution predicate on open $\Omega$ for the isentropic Navier--Stokes equations. -/
def IsNavierStokesIsentropicSolution {d : ℕ} (eps R T : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
    (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
    (∀ p ∈ Ω, timeDeriv (fun q ↦ ρ q • u q) p +
      tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
      spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p -
      tensorDiv (nsViscousStress eps R T ρ u) p = 0)
theorem isNavierStokesIsentropicSolution_def {d : ℕ} (eps R T : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsNavierStokesIsentropicSolution eps R T Ω ρ u ↔ IsOpen Ω ∧ ContDiffOn ℝ 1 ρ Ω ∧
      ContDiffOn ℝ 2 u Ω ∧ (∀ p ∈ Ω, cauchyMassResidual ρ u p = 0) ∧
      (∀ p ∈ Ω, timeDeriv (fun q ↦ ρ q • u q) p +
        tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
        spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p -
        tensorDiv (nsViscousStress eps R T ρ u) p = 0) := Iff.rfl

private lemma contDiffOn_nsViscousStress {d : ℕ} (eps R T : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiffOn ℝ 1 ρ Ω)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 2 u Ω)
    (i j : Fin d) : ContDiffOn ℝ 1 (fun q ↦ nsViscousStress eps R T ρ u q i j) Ω :=
  (((contDiffOn_const (c := eps * R * T)).mul hρ).mul
    ((contDiffOn_spacePartial hΩ j (cd_coord hu i)).add
      (contDiffOn_spacePartial hΩ i (cd_coord hu j)))).congr fun q _ ↦
    (nsViscousStress_apply eps R T ρ u q i j).symm

/-- Equivalence between `IsNavierStokesIsentropicSolution` and `IsCauchyFluidSolution`. -/
theorem isNavierStokesIsentropicSolution_iff_isCauchyFluidSolution {d : ℕ} {eps R T : ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u Ω) :
    IsNavierStokesIsentropicSolution eps R T Ω ρ u ↔
      IsCauchyFluidSolution Ω ρ u (fun q ↦ cauchyTotalStress (idealGasPressure R T (ρ q))
        (nsViscousStress eps R T ρ u q)) := by
  rw [← cauchyTotalStress_iff_viscous R T (fun hΩ hρ ↦ contDiffOn_nsViscousStress eps R T hΩ hρ hu)]
  exact ⟨fun ⟨hΩ, hρ, _, hm, hmom⟩ ↦ ⟨hΩ, hρ, hu.of_le (by norm_num), hm, hmom⟩,
    fun ⟨hΩ, hρ, _, hm, hmom⟩ ↦ ⟨hΩ, hρ, hu, hm, hmom⟩⟩

end ConstitutiveAndClassicalModels

/-! ### 3. Hybrid Multiscale Model (`HM2`), Euler Limit, and Velocity Form -/

section HybridMultiscaleModel

/-- Hybrid multiscale relaxation scale $\tau_{\mathrm{hmm}}(\alpha, \hat{\tau}) =
\alpha^{3/2} \hat{\tau}$. -/
def hmmTau (α τ_hat : ℝ) : ℝ := α ^ (3 / 2 : ℝ) * τ_hat
theorem hmmTau_def (α τ_hat : ℝ) : hmmTau α τ_hat = α ^ (3 / 2 : ℝ) * τ_hat := rfl
@[simp, grind =] theorem hmmTau_zero_left (τ_hat : ℝ) : hmmTau 0 τ_hat = 0 := by
  simp [hmmTau_def, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
@[simp, grind =] theorem hmmTau_zero_right (α : ℝ) : hmmTau α 0 = 0 := by simp [hmmTau_def]
/-- Characterization of when `hmmTau α τ_hat = 0` for $\alpha \ge 0$. -/
theorem hmmTau_eq_zero_iff {α τ_hat : ℝ} (hα : 0 ≤ α) :
    hmmTau α τ_hat = 0 ↔ α = 0 ∨ τ_hat = 0 := by
  rw [hmmTau_def, mul_eq_zero, Real.rpow_eq_zero hα (by norm_num)]
/-- Nonnegativity of `hmmTau` for $\alpha \ge 0$ and $\hat{\tau} \ge 0$. -/
theorem hmmTau_nonneg {α τ_hat : ℝ} (hα : 0 ≤ α) (hτ : 0 ≤ τ_hat) :
    0 ≤ hmmTau α τ_hat := mul_nonneg (Real.rpow_nonneg hα _) hτ

/-- Hybrid multiscale viscous stress tensor. -/
def hmmViscousStress {d : ℕ} (τ_hmm R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (τ_hmm * R * T) • ((2 * ρ p) • (velJac u p + (velJac u p)ᵀ) +
    spaceDiv (fun q ↦ ρ q • u q) p • (1 : Matrix (Fin d) (Fin d) ℝ))
theorem hmmViscousStress_def {d : ℕ} (τ_hmm R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    hmmViscousStress τ_hmm R T ρ u p = (τ_hmm * R * T) • ((2 * ρ p) • (velJac u p + (velJac u p)ᵀ) +
      spaceDiv (fun q ↦ ρ q • u q) p • (1 : Matrix (Fin d) (Fin d) ℝ)) := rfl
@[simp, grind =] theorem hmmViscousStress_apply {d : ℕ} (τ_hmm R T : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hmmViscousStress τ_hmm R T ρ u p i j = (τ_hmm * R * T) *
      (2 * ρ p * (spacePartial j (fun q ↦ u q i) p + spacePartial i (fun q ↦ u q j) p) +
        if i = j then spaceDiv (fun q ↦ ρ q • u q) p else 0) := by
  simp only [hmmViscousStress_def, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.one_apply, velJac_apply, smul_eq_mul, mul_add]; split_ifs <;> ring
@[simp, grind =] theorem hmmViscousStress_zero {d : ℕ} (R T : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : hmmViscousStress 0 R T ρ u p = 0 := by
  simp [hmmViscousStress_def]

/-- `HM2` continuity residual $\partial_t \rho + \nabla_{\mathbf{x}} \cdot (\rho \mathbf{u})$. -/
def hm2MassResidual {d : ℕ} (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ := cauchyMassResidual ρ u p
theorem hm2MassResidual_def {d : ℕ} (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    hm2MassResidual ρ u p = timeDeriv ρ p + spaceDiv (fun q ↦ ρ q • u q) p := rfl

/-- `HM2` conservative momentum residual (LHS minus RHS) with $p = \rho R T$. -/
def hm2MomentumResidual {d : ℕ} (τ_hmm R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  timeDeriv (fun q ↦ ρ q • u q) p + tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
    spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p - tensorDiv (hmmViscousStress τ_hmm R T ρ u) p
theorem hm2MomentumResidual_def {d : ℕ} (τ_hmm R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    hm2MomentumResidual τ_hmm R T ρ u p = timeDeriv (fun q ↦ ρ q • u q) p +
      tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
      spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p -
      tensorDiv (hmmViscousStress τ_hmm R T ρ u) p := rfl

/-- Classical $C^2$ solution predicate on open $\Omega$ for `HM2` with $\alpha \ge 0$. -/
def IsHM2Solution {d : ℕ} (α τ_hat R T : ℝ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
    (∀ p ∈ Ω, hm2MassResidual ρ u p = 0) ∧
    (∀ p ∈ Ω, hm2MomentumResidual (hmmTau α τ_hat) R T ρ u p = 0)
theorem isHM2Solution_def {d : ℕ} (α τ_hat R T : ℝ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsHM2Solution α τ_hat R T Ω ρ u ↔ 0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ Ω ∧
      ContDiffOn ℝ 2 u Ω ∧ (∀ p ∈ Ω, hm2MassResidual ρ u p = 0) ∧
      (∀ p ∈ Ω, hm2MomentumResidual (hmmTau α τ_hat) R T ρ u p = 0) := Iff.rfl

/-- $C^1$ entrywise regularity of `hmmViscousStress` for $C^2$ fields on open $\Omega$. -/
theorem contDiffOn_hmmViscousStress {d : ℕ} (τ_hmm R T : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiffOn ℝ 2 ρ Ω)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiffOn ℝ 2 u Ω)
    (i j : Fin d) : ContDiffOn ℝ 1 (fun q ↦ hmmViscousStress τ_hmm R T ρ u q i j) Ω := by
  have hρ1 := hρ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hu_part := fun k l ↦ contDiffOn_spacePartial hΩ l (cd_coord hu k)
  have hdiv : ContDiffOn ℝ 1 (spaceDiv (fun q ↦ ρ q • u q)) Ω :=
    ContDiffOn.sum fun k _ ↦ contDiffOn_spacePartial hΩ k (hρ.mul (cd_coord hu k))
  have hdiag : ContDiffOn ℝ 1 (fun q ↦ if i = j then spaceDiv (fun r ↦ ρ r • u r) q else 0) Ω :=
    if hij : i = j then by simpa [hij] using hdiv else by simpa [hij] using contDiffOn_const
  exact ((contDiffOn_const (c := τ_hmm * R * T)).mul
    ((((contDiffOn_const (c := (2 : ℝ))).mul hρ1).mul
      ((hu_part i j).add (hu_part j i))).add hdiag)).congr fun q _ ↦ by
    simp [hmmViscousStress_apply]

/-- Every `IsHM2Solution` satisfies `IsCauchyFluidSolution`. -/
theorem isHM2Solution_to_isCauchyFluidSolution {d : ℕ} {α τ_hat R T : ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsol : IsHM2Solution α τ_hat R T Ω ρ u) :
    IsCauchyFluidSolution Ω ρ u (fun q ↦ cauchyTotalStress (idealGasPressure R T (ρ q))
      (hmmViscousStress (hmmTau α τ_hat) R T ρ u q)) := by
  rcases hsol with ⟨_, hΩ, hρ2, hu2, hmass, hmom⟩
  exact (cauchyTotalStress_iff_viscous R T fun hΩ' _ ↦
    contDiffOn_hmmViscousStress (hmmTau α τ_hat) R T hΩ' hρ2 hu2).mp
    ⟨hΩ, hρ2.of_le (by norm_num), hu2.of_le (by norm_num), hmass, hmom⟩

/-- Whenever $\tau_{\mathrm{hmm}}(\alpha, \hat{\tau}) = 0$, every `IsHM2Solution` recovers an
inviscid `IsEulerSolution`. -/
theorem isEulerSolution_of_isHM2Solution_of_hmmTau_eq_zero {d : ℕ} {α τ_hat R T : ℝ}
    (htau : hmmTau α τ_hat = 0) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsol : IsHM2Solution α τ_hat R T Ω ρ u) : IsEulerSolution R T Ω ρ u := by
  rcases hsol with ⟨_, hΩ, hρ2, hu2, hmass, hmom⟩
  have hz : hmmViscousStress 0 R T ρ u = fun _ ↦ 0 :=
    funext fun q ↦ hmmViscousStress_zero R T ρ u q
  refine ⟨hΩ, hρ2.of_le (by norm_num), hu2.of_le (by norm_num), hmass, fun p hp ↦ ?_⟩
  have hmp := hmom p hp; rwa [hm2MomentumResidual_def, htau, hz, tensorDiv_const, sub_zero] at hmp

/-- For $C^2$ fields and $\alpha \ge 0$ with $\tau_{\mathrm{hmm}} = 0$, `IsHM2Solution` is
equivalent to `IsEulerSolution`. -/
theorem isHM2Solution_iff_isEulerSolution_of_hmmTau_eq_zero {d : ℕ} {α τ_hat R T : ℝ}
    (hα : 0 ≤ α) (htau : hmmTau α τ_hat = 0) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffOn ℝ 2 ρ Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    IsHM2Solution α τ_hat R T Ω ρ u ↔ IsEulerSolution R T Ω ρ u := by
  refine ⟨isEulerSolution_of_isHM2Solution_of_hmmTau_eq_zero htau,
    fun ⟨hΩ, _, _, hmass, hmom⟩ ↦ ⟨hα, hΩ, hρ, hu, hmass, fun p hp ↦ ?_⟩⟩
  have hz : hmmViscousStress 0 R T ρ u = fun _ ↦ 0 :=
    funext fun q ↦ hmmViscousStress_zero R T ρ u q
  rw [hm2MomentumResidual_def, htau, hz, tensorDiv_const, sub_zero]; exact hmom p hp

/-- At $\alpha = 0$, `IsHM2Solution` for $C^2$ fields reduces to `IsEulerSolution`. -/
theorem isHM2Solution_alpha_zero_iff_isEulerSolution {d : ℕ} (τ_hat R T : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffOn ℝ 2 ρ Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    IsHM2Solution 0 τ_hat R T Ω ρ u ↔ IsEulerSolution R T Ω ρ u :=
  isHM2Solution_iff_isEulerSolution_of_hmmTau_eq_zero le_rfl (hmmTau_zero_left τ_hat) hρ hu

/-- At $\hat{\tau} = 0$ ($\alpha \ge 0$), `IsHM2Solution` for $C^2$ fields reduces to
`IsEulerSolution`. -/
theorem isHM2Solution_tauHat_zero_iff_isEulerSolution {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (R T : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ : ContDiffOn ℝ 2 ρ Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    IsHM2Solution α 0 R T Ω ρ u ↔ IsEulerSolution R T Ω ρ u :=
  isHM2Solution_iff_isEulerSolution_of_hmmTau_eq_zero hα (hmmTau_zero_right α) hρ hu

/-- Non-conservative (velocity-form) `HM2` momentum residual. -/
def hm2VelocityMomentumResidual {d : ℕ} (τ_hmm R T : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ρ p • (timeDeriv u p + directionalAdvection (u p) u p) +
    spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p - tensorDiv (hmmViscousStress τ_hmm R T ρ u) p
theorem hm2VelocityMomentumResidual_def {d : ℕ} (τ_hmm R T : ℝ)
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    hm2VelocityMomentumResidual τ_hmm R T ρ u p =
      ρ p • (timeDeriv u p + directionalAdvection (u p) u p) +
        spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p -
        tensorDiv (hmmViscousStress τ_hmm R T ρ u) p := rfl

/-- Chain-rule velocity-form solution predicate for `HM2` on open $\Omega$. -/
def IsHM2VelocityFormSolution {d : ℕ} (α τ_hat R T : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
    (∀ p ∈ Ω, hm2MassResidual ρ u p = 0) ∧
    (∀ p ∈ Ω, hm2VelocityMomentumResidual (hmmTau α τ_hat) R T ρ u p = 0)
theorem isHM2VelocityFormSolution_def {d : ℕ} (α τ_hat R T : ℝ)
    (Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))) (ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsHM2VelocityFormSolution α τ_hat R T Ω ρ u ↔ 0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ Ω ∧
      ContDiffOn ℝ 2 u Ω ∧ (∀ p ∈ Ω, hm2MassResidual ρ u p = 0) ∧
      (∀ p ∈ Ω, hm2VelocityMomentumResidual (hmmTau α τ_hat) R T ρ u p = 0) := Iff.rfl

/-- Product-rule expansion of conservative momentum convection via the continuity residual. -/
theorem conservativeMomentumLHS_eq {d : ℕ} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ × EuclideanSpace ℝ (Fin d)} (hρ : DifferentiableAt ℝ ρ p)
    (hu : DifferentiableAt ℝ u p) :
    timeDeriv (fun q ↦ ρ q • u q) p + tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p =
      hm2MassResidual ρ u p • u p + ρ p • (timeDeriv u p + directionalAdvection (u p) u p) := by
  have hru_diff : DifferentiableAt ℝ (fun q ↦ ρ q • u q) p := hρ.fun_smul hu
  ext i
  have hui := diff_coord hu i
  have htime : timeDeriv (fun q ↦ ρ q • u q) p i =
      timeDeriv ρ p * u p i + ρ p * timeDeriv u p i := by
    rw [timeDeriv_coord hru_diff i, timeDeriv_coord hu i,
      show (fun q ↦ (ρ q • u q) i) = fun q ↦ ρ q * u q i from rfl, timeDeriv_mul hρ hui]
  have hdiv : tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p i =
      spaceDiv (fun q ↦ ρ q • u q) p * u p i + ρ p * directionalAdvection (u p) u p i := by
    rw [tensorDiv_apply, spaceDiv_def, directionalAdvection_apply]
    have hterm : ∀ j : Fin d, spacePartial j (fun q ↦ (ρ q • outerProd (u q) (u q)) i j) p =
        spacePartial j (fun q ↦ ρ q * u q j) p * u p i +
          ρ p * (u p j * spacePartial j (fun q ↦ u q i) p) := fun j ↦ by
      rw [show (fun q ↦ (ρ q • outerProd (u q) (u q)) i j) = fun q ↦ (ρ q * u q j) * u q i from by
        ext q; simp [outerProd_apply]; ring,
        spacePartial_mul j (hρ.fun_mul (diff_coord hu j)) hui]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm2MassResidual_def]
  rw [htime, hdiv]; ring

/-- Equivalence between conservative `IsHM2Solution` and `IsHM2VelocityFormSolution`. -/
theorem isHM2Solution_iff_velocityForm {d : ℕ} {α τ_hat R T : ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsHM2Solution α τ_hat R T Ω ρ u ↔ IsHM2VelocityFormSolution α τ_hat R T Ω ρ u := by
  have heq : ∀ {p}, IsOpen Ω → ContDiffOn ℝ 2 ρ Ω → ContDiffOn ℝ 2 u Ω → p ∈ Ω →
      hm2MassResidual ρ u p = 0 → hm2MomentumResidual (hmmTau α τ_hat) R T ρ u p =
        hm2VelocityMomentumResidual (hmmTau α τ_hat) R T ρ u p := fun hΩ hρ hu hp hm ↦ by
    rw [hm2MomentumResidual_def, hm2VelocityMomentumResidual_def,
      conservativeMomentumLHS_eq (diff_of_c hΩ (by norm_num) hρ hp)
        (diff_of_c hΩ (by norm_num) hu hp), hm, zero_smul, zero_add]
  exact ⟨fun ⟨hα, hΩ, hρ, hu, hmass, hmom⟩ ↦
      ⟨hα, hΩ, hρ, hu, hmass, fun p hp ↦ (heq hΩ hρ hu hp (hmass p hp)) ▸ hmom p hp⟩,
    fun ⟨hα, hΩ, hρ, hu, hmass, hmom⟩ ↦
      ⟨hα, hΩ, hρ, hu, hmass, fun p hp ↦ (heq hΩ hρ hu hp (hmass p hp)).symm ▸ hmom p hp⟩⟩

/-- For positive-density $C^2$ solutions ($\rho > 0$ on $\Omega$), `IsHM2Solution` is equivalent
to the $\rho^{-1}$-divided velocity form coupled with the continuity equation. -/
theorem isHM2Solution_iff_invDensityVelocityForm {d : ℕ} {α τ_hat R T : ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} {ρ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hρ_pos : ∀ p ∈ Ω, 0 < ρ p) :
    IsHM2Solution α τ_hat R T Ω ρ u ↔
      0 ≤ α ∧ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
        (∀ p ∈ Ω, hm2MassResidual ρ u p = 0) ∧
        (∀ p ∈ Ω, timeDeriv u p + directionalAdvection (u p) u p +
          (ρ p)⁻¹ • spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p -
          (ρ p)⁻¹ • tensorDiv (hmmViscousStress (hmmTau α τ_hat) R T ρ u) p = 0) := by
  rw [isHM2Solution_iff_velocityForm, isHM2VelocityFormSolution_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun p hp ↦ ?_
  have hne : ρ p ≠ 0 := (hρ_pos p hp).ne'
  rw [hm2VelocityMomentumResidual_def]
  refine ⟨fun h ↦ by
      have hc := congrArg (fun v ↦ (ρ p)⁻¹ • v) h
      simpa [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hne] using hc,
    fun h ↦ by
      have hs := congrArg (fun v ↦ ρ p • v) h
      simp only [smul_zero, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul] at hs
      rwa [← smul_add] at hs⟩

end HybridMultiscaleModel

/-! ### 4. Section 4.2 2D Conservative Vector Form Equivalence -/

section ConservativeVectorForm2D

/-- Conservative 2D state vector $Q = (\rho, \rho u_x, \rho u_y)^T$. -/
def hmmState2D (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ
  | 0 => ρ | 1 => ρ * u 0 | 2 => ρ * u 1
@[simp, grind =] theorem hmmState2D_zero (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmState2D ρ u 0 = ρ := rfl
@[simp, grind =] theorem hmmState2D_one (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmState2D ρ u 1 = ρ * u 0 := rfl
@[simp, grind =] theorem hmmState2D_two (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmState2D ρ u 2 = ρ * u 1 := rfl

/-- Conservative 2D $x$-flux vector $F(Q) = (\rho u_x, \rho u_x^2 + p, \rho u_x u_y)^T$. -/
def hmmFluxX2D (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ
  | 0 => ρ * u 0 | 1 => ρ * (u 0) ^ 2 + idealGasPressure R T ρ | 2 => ρ * u 0 * u 1
@[simp, grind =] theorem hmmFluxX2D_zero (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmFluxX2D R T ρ u 0 = ρ * u 0 := rfl
@[simp, grind =] theorem hmmFluxX2D_one (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmFluxX2D R T ρ u 1 = ρ * (u 0) ^ 2 + idealGasPressure R T ρ := rfl
@[simp, grind =] theorem hmmFluxX2D_two (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmFluxX2D R T ρ u 2 = ρ * u 0 * u 1 := rfl

/-- Conservative 2D $y$-flux vector $G(Q) = (\rho u_y, \rho u_y u_x, \rho u_y^2 + p)^T$. -/
def hmmFluxY2D (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ
  | 0 => ρ * u 1 | 1 => ρ * u 1 * u 0 | 2 => ρ * (u 1) ^ 2 + idealGasPressure R T ρ
@[simp, grind =] theorem hmmFluxY2D_zero (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmFluxY2D R T ρ u 0 = ρ * u 1 := rfl
@[simp, grind =] theorem hmmFluxY2D_one (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmFluxY2D R T ρ u 1 = ρ * u 1 * u 0 := rfl
@[simp, grind =] theorem hmmFluxY2D_two (R T ρ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    hmmFluxY2D R T ρ u 2 = ρ * (u 1) ^ 2 + idealGasPressure R T ρ := rfl

/-- Two-dimensional `HM2` stress tensor $\xi = (\xi_{xx}, \xi_{xy}; \xi_{yx}, \xi_{yy})$. -/
def hmmStress2D (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 4 * ρ p * spacePartial 0 (fun q ↦ u q 0) p +
        spacePartial 0 (fun q ↦ ρ q * u q 0) p + spacePartial 1 (fun q ↦ ρ q * u q 1) p
    | 0, 1 => 2 * ρ p * (spacePartial 1 (fun q ↦ u q 0) p + spacePartial 0 (fun q ↦ u q 1) p)
    | 1, 0 => 2 * ρ p * (spacePartial 1 (fun q ↦ u q 0) p + spacePartial 0 (fun q ↦ u q 1) p)
    | 1, 1 => 4 * ρ p * spacePartial 1 (fun q ↦ u q 1) p +
        spacePartial 1 (fun q ↦ ρ q * u q 1) p + spacePartial 0 (fun q ↦ ρ q * u q 0) p

@[simp, grind =] theorem hmmStress2D_apply (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    hmmStress2D ρ u p i j = hmmViscousStress 1 1 1 ρ u p i j := by
  match i, j with
  | 0, 0 =>
    simp only [hmmStress2D, Matrix.of_apply, hmmViscousStress_apply, spaceDiv_def,
      Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, ite_true, one_mul]; ring
  | 0, 1 =>
    simp only [hmmStress2D, Matrix.of_apply, hmmViscousStress_apply, one_mul,
      ite_false, (by decide : ¬((0 : Fin 2) = 1)), add_zero]
  | 1, 0 =>
    simp only [hmmStress2D, Matrix.of_apply, hmmViscousStress_apply, one_mul,
      ite_false, (by decide : ¬((1 : Fin 2) = 0))]
    ring
  | 1, 1 =>
    simp only [hmmStress2D, Matrix.of_apply, hmmViscousStress_apply, spaceDiv_def,
      Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, ite_true, one_mul]; ring
/-- Two-dimensional `HM2` conservative source vector $S_{\mathrm{hmm}}(Q)$. -/
def hmmSource2D (τ_hmm : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ
  | 0 => 0
  | 1 => τ_hmm * (spacePartial 0 (fun q ↦ hmmStress2D ρ u q 0 0) p +
      spacePartial 1 (fun q ↦ hmmStress2D ρ u q 1 0) p)
  | 2 => τ_hmm * (spacePartial 0 (fun q ↦ hmmStress2D ρ u q 0 1) p +
      spacePartial 1 (fun q ↦ hmmStress2D ρ u q 1 1) p)
@[simp, grind =] theorem hmmSource2D_zero (τ_hmm : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : hmmSource2D τ_hmm ρ u p 0 = 0 := rfl
@[simp, grind =] theorem hmmSource2D_one (τ_hmm : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : hmmSource2D τ_hmm ρ u p 1 = τ_hmm *
      (spacePartial 0 (fun q ↦ hmmStress2D ρ u q 0 0) p +
        spacePartial 1 (fun q ↦ hmmStress2D ρ u q 1 0) p) := rfl
@[simp, grind =] theorem hmmSource2D_two (τ_hmm : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : hmmSource2D τ_hmm ρ u p 2 = τ_hmm *
      (spacePartial 0 (fun q ↦ hmmStress2D ρ u q 0 1) p +
        spacePartial 1 (fun q ↦ hmmStress2D ρ u q 1 1) p) := rfl
/-- Two-dimensional Navier--Stokes viscous stress tensor $\xi^{\mathrm{NS}}$. -/
def nsStress2D (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 * ρ p * spacePartial 0 (fun q ↦ u q 0) p
    | 0, 1 => ρ p * (spacePartial 1 (fun q ↦ u q 0) p + spacePartial 0 (fun q ↦ u q 1) p)
    | 1, 0 => ρ p * (spacePartial 1 (fun q ↦ u q 0) p + spacePartial 0 (fun q ↦ u q 1) p)
    | 1, 1 => 2 * ρ p * spacePartial 1 (fun q ↦ u q 1) p
@[simp, grind =] theorem nsStress2D_apply (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    nsStress2D ρ u p i j = nsViscousStress 1 1 1 ρ u p i j := by
  match i, j with
  | 0, 0 => simp only [nsStress2D, Matrix.of_apply, nsViscousStress_apply, one_mul]; ring
  | 0, 1 => simp only [nsStress2D, Matrix.of_apply, nsViscousStress_apply, one_mul]
  | 1, 0 => simp only [nsStress2D, Matrix.of_apply, nsViscousStress_apply, one_mul, add_comm]
  | 1, 1 => simp only [nsStress2D, Matrix.of_apply, nsViscousStress_apply, one_mul]; ring
/-- Two-dimensional Navier--Stokes conservative source vector $S_{\mathrm{NS}}(Q)$. -/
def nsSource2D (eps R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : Fin 3 → ℝ
  | 0 => 0
  | 1 => (eps * R * T) * (spacePartial 0 (fun q ↦ nsStress2D ρ u q 0 0) p +
      spacePartial 1 (fun q ↦ nsStress2D ρ u q 1 0) p)
  | 2 => (eps * R * T) * (spacePartial 0 (fun q ↦ nsStress2D ρ u q 0 1) p +
      spacePartial 1 (fun q ↦ nsStress2D ρ u q 1 1) p)
@[simp, grind =] theorem nsSource2D_zero (eps R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : nsSource2D eps R T ρ u p 0 = 0 := rfl
@[simp, grind =] theorem nsSource2D_one (eps R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : nsSource2D eps R T ρ u p 1 = (eps * R * T) *
      (spacePartial 0 (fun q ↦ nsStress2D ρ u q 0 0) p +
        spacePartial 1 (fun q ↦ nsStress2D ρ u q 1 0) p) := rfl
@[simp, grind =] theorem nsSource2D_two (eps R T : ℝ) (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) : nsSource2D eps R T ρ u p 2 = (eps * R * T) *
      (spacePartial 0 (fun q ↦ nsStress2D ρ u q 0 1) p +
        spacePartial 1 (fun q ↦ nsStress2D ρ u q 1 1) p) := rfl

/-- Classical $C^2$ solution predicate on open $\Omega \subseteq \mathbb{R} \times \mathbb{R}^2$
for the 2D conservative vector balance law $Q_t + F(Q)_x + G(Q)_y = S$. -/
def IsConservative2DSolution (R T : ℝ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (S : ℝ × EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ) : Prop :=
  IsOpen Ω ∧ ContDiffOn ℝ 2 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
    (∀ p ∈ Ω, timeDeriv (fun q ↦ hmmState2D (ρ q) (u q)) p +
      spacePartial 0 (fun q ↦ hmmFluxX2D R T (ρ q) (u q)) p +
      spacePartial 1 (fun q ↦ hmmFluxY2D R T (ρ q) (u q)) p = S p)
theorem isConservative2DSolution_def (R T : ℝ) (Ω : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
    (ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (S : ℝ × EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ) :
    IsConservative2DSolution R T Ω ρ u S ↔ IsOpen Ω ∧ ContDiffOn ℝ 2 ρ Ω ∧ ContDiffOn ℝ 2 u Ω ∧
      (∀ p ∈ Ω, timeDeriv (fun q ↦ hmmState2D (ρ q) (u q)) p +
        spacePartial 0 (fun q ↦ hmmFluxX2D R T (ρ q) (u q)) p +
        spacePartial 1 (fun q ↦ hmmFluxY2D R T (ρ q) (u q)) p = S p) := Iff.rfl

private lemma conservative2D_iff_momentum_components {R T : ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ} (hρ : ContDiffOn ℝ 2 ρ Ω)
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hu : ContDiffOn ℝ 2 u Ω)
    {V : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {S : ℝ × EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ}
    (hS0 : ∀ p ∈ Ω, S p 0 = 0) (hV : ∀ p ∈ Ω, V p 0 = S p 1 ∧ V p 1 = S p 2) :
    ((∀ p ∈ Ω, hm2MassResidual ρ u p = 0) ∧
      (∀ p ∈ Ω, timeDeriv (fun q ↦ ρ q • u q) p +
        tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
        spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p - V p = 0)) ↔
    (∀ p ∈ Ω, timeDeriv (fun q ↦ hmmState2D (ρ q) (u q)) p +
      spacePartial 0 (fun q ↦ hmmFluxX2D R T (ρ q) (u q)) p +
      spacePartial 1 (fun q ↦ hmmFluxY2D R T (ρ q) (u q)) p = S p) := by
  have hlhs : ∀ {p}, p ∈ Ω →
      (timeDeriv (fun q ↦ hmmState2D (ρ q) (u q)) p +
          spacePartial 0 (fun q ↦ hmmFluxX2D R T (ρ q) (u q)) p +
          spacePartial 1 (fun q ↦ hmmFluxY2D R T (ρ q) (u q)) p) 0 = hm2MassResidual ρ u p ∧
        (timeDeriv (fun q ↦ hmmState2D (ρ q) (u q)) p +
          spacePartial 0 (fun q ↦ hmmFluxX2D R T (ρ q) (u q)) p +
          spacePartial 1 (fun q ↦ hmmFluxY2D R T (ρ q) (u q)) p) 1 =
          (timeDeriv (fun q ↦ ρ q • u q) p + tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
            spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p) 0 ∧
        (timeDeriv (fun q ↦ hmmState2D (ρ q) (u q)) p +
          spacePartial 0 (fun q ↦ hmmFluxX2D R T (ρ q) (u q)) p +
          spacePartial 1 (fun q ↦ hmmFluxY2D R T (ρ q) (u q)) p) 2 =
          (timeDeriv (fun q ↦ ρ q • u q) p + tensorDiv (fun q ↦ ρ q • outerProd (u q) (u q)) p +
            spaceGrad (fun q ↦ idealGasPressure R T (ρ q)) p) 1 := by
    intro p hp
    have hρd := diff_of_c hΩ (by norm_num) hρ hp; have hud := diff_of_c hΩ (by norm_num) hu hp
    have hu0 := diff_coord hud 0; have hu1 := diff_coord hud 1
    have hQ : ∀ i : Fin 3, DifferentiableAt ℝ (fun q ↦ hmmState2D (ρ q) (u q) i) p := fun i ↦ by
      fin_cases i; exacts [hρd, hρd.fun_mul hu0, hρd.fun_mul hu1]
    have hp_d : DifferentiableAt ℝ (fun q ↦ idealGasPressure R T (ρ q)) p :=
      (hρd.fun_mul (differentiableAt_const R)).fun_mul (differentiableAt_const T)
    have hF : ∀ i : Fin 3, DifferentiableAt ℝ (fun q ↦ hmmFluxX2D R T (ρ q) (u q) i) p := fun i ↦ by
      fin_cases i; exacts [hρd.fun_mul hu0, (hρd.fun_mul (hu0.fun_pow 2)).fun_add hp_d,
        (hρd.fun_mul hu0).fun_mul hu1]
    have hG : ∀ i : Fin 3, DifferentiableAt ℝ (fun q ↦ hmmFluxY2D R T (ρ q) (u q) i) p := fun i ↦ by
      fin_cases i; exacts [hρd.fun_mul hu1, (hρd.fun_mul hu1).fun_mul hu0,
        (hρd.fun_mul (hu1.fun_pow 2)).fun_add hp_d]
    have hru : DifferentiableAt ℝ (fun q ↦ ρ q • u q) p := hρd.fun_smul hud
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply, timeDeriv_pi hQ 0, spacePartial_pi 0 hF 0, spacePartial_pi 1 hG 0,
        hmmState2D_zero, hmmFluxX2D_zero, hmmFluxY2D_zero, hm2MassResidual_def, spaceDiv_def,
        Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, show (fun q ↦ ρ q) = ρ from rfl]; ring
    · simp only [Pi.add_apply, timeDeriv_pi hQ 1, spacePartial_pi 0 hF 1, spacePartial_pi 1 hG 1,
        hmmState2D_one, hmmFluxX2D_one, hmmFluxY2D_one, PiLp.add_apply, tensorDiv_apply,
        spaceGrad_apply, Fin.sum_univ_two]
      rw [timeDeriv_coord hru 0, show (fun q ↦ (ρ q • u q) 0) = fun q ↦ ρ q * u q 0 from rfl,
        show (fun q ↦ ρ q * (u q 0) ^ 2 + idealGasPressure R T (ρ q)) =
          fun q ↦ ρ q * (u q 0 * u q 0) + idealGasPressure R T (ρ q) from by ext q; ring,
        spacePartial_add 0 (hρd.fun_mul (hu0.fun_mul hu0)) hp_d,
        show (fun q ↦ ρ q * u q 1 * u q 0) = fun q ↦ ρ q * (u q 0 * u q 1) from by ext q; ring,
        show (fun q ↦ (ρ q • outerProd (u q) (u q)) 0 0) = fun q ↦ ρ q * (u q 0 * u q 0) from by
          ext q; simp [outerProd_apply],
        show (fun q ↦ (ρ q • outerProd (u q) (u q)) 0 1) = fun q ↦ ρ q * (u q 0 * u q 1) from by
          ext q; simp [outerProd_apply]]; ring
    · simp only [Pi.add_apply, timeDeriv_pi hQ 2, spacePartial_pi 0 hF 2, spacePartial_pi 1 hG 2,
        hmmState2D_two, hmmFluxX2D_two, hmmFluxY2D_two, PiLp.add_apply, tensorDiv_apply,
        spaceGrad_apply, Fin.sum_univ_two]
      rw [timeDeriv_coord hru 1, show (fun q ↦ (ρ q • u q) 1) = fun q ↦ ρ q * u q 1 from rfl,
        show (fun q ↦ ρ q * u q 0 * u q 1) = fun q ↦ ρ q * (u q 1 * u q 0) from by ext q; ring,
        show (fun q ↦ ρ q * (u q 1) ^ 2 + idealGasPressure R T (ρ q)) =
          fun q ↦ ρ q * (u q 1 * u q 1) + idealGasPressure R T (ρ q) from by ext q; ring,
        spacePartial_add 1 (hρd.fun_mul (hu1.fun_mul hu1)) hp_d,
        show (fun q ↦ (ρ q • outerProd (u q) (u q)) 1 0) = fun q ↦ ρ q * (u q 1 * u q 0) from by
          ext q; simp [outerProd_apply],
        show (fun q ↦ (ρ q • outerProd (u q) (u q)) 1 1) = fun q ↦ ρ q * (u q 1 * u q 1) from by
          ext q; simp [outerProd_apply]]; ring
  constructor
  · rintro ⟨hmass, hmom⟩ p hp
    obtain ⟨hc0, hc1, hc2⟩ := hlhs hp; obtain ⟨hv0, hv1⟩ := hV p hp
    have hm0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hmom p hp)
    have hm1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hmom p hp)
    simp only [PiLp.sub_apply, PiLp.zero_apply] at hm0 hm1
    ext k; match k with
    | 0 => rw [hc0, hS0 p hp]; exact hmass p hp
    | 1 => rw [hc1, ← hv0]; exact sub_eq_zero.mp hm0
    | 2 => rw [hc2, ← hv1]; exact sub_eq_zero.mp hm1
  · intro hpde; refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · obtain ⟨hc0, _, _⟩ := hlhs hp
      have hk0 := congrArg (fun f : Fin 3 → ℝ ↦ f 0) (hpde p hp); rwa [hc0, hS0 p hp] at hk0
    · obtain ⟨_, hc1, hc2⟩ := hlhs hp; obtain ⟨hv0, hv1⟩ := hV p hp
      have hk1 := congrArg (fun f : Fin 3 → ℝ ↦ f 1) (hpde p hp)
      have hk2 := congrArg (fun f : Fin 3 → ℝ ↦ f 2) (hpde p hp)
      ext i; match i with
      | 0 => simp only [PiLp.sub_apply, PiLp.zero_apply]; rw [← hc1, hv0]; exact sub_eq_zero.mpr hk1
      | 1 => simp only [PiLp.sub_apply, PiLp.zero_apply]; rw [← hc2, hv1]; exact sub_eq_zero.mpr hk2

/-- **Main 2D Conservative Form Equivalence (`HM2`)**: for $\alpha \ge 0$ and $R = T = 1$ on
$\mathbb{R} \times \mathbb{R}^2$, `IsHM2Solution` is equivalent to
$Q_t + F(Q)_x + G(Q)_y = S_{\mathrm{hmm}}(Q)$. -/
theorem isHM2Solution_fin2_iff_conservative2D {α τ_hat : ℝ} (hα : 0 ≤ α)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 2))} {ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    IsHM2Solution α τ_hat 1 1 Ω ρ u ↔
      IsConservative2DSolution 1 1 Ω ρ u (hmmSource2D (hmmTau α τ_hat) ρ u) := by
  have hvisc : ∀ (hΩ : IsOpen Ω) (hρ : ContDiffOn ℝ 2 ρ Ω) (hu : ContDiffOn ℝ 2 u Ω)
      (p : ℝ × EuclideanSpace ℝ (Fin 2)), p ∈ Ω →
      tensorDiv (hmmViscousStress (hmmTau α τ_hat) 1 1 ρ u) p 0 =
          hmmSource2D (hmmTau α τ_hat) ρ u p 1 ∧
        tensorDiv (hmmViscousStress (hmmTau α τ_hat) 1 1 ρ u) p 1 =
          hmmSource2D (hmmTau α τ_hat) ρ u p 2 := fun hΩ hρ hu p hp ↦ by
    have hst : ∀ i j, DifferentiableAt ℝ (fun q ↦ hmmStress2D ρ u q i j) p := fun i j ↦ by
      rw [show (fun q ↦ hmmStress2D ρ u q i j) = fun q ↦ hmmViscousStress 1 1 1 ρ u q i j from by
        ext q; exact hmmStress2D_apply ρ u q i j]
      exact diff_of_c hΩ le_rfl (contDiffOn_hmmViscousStress 1 1 1 hΩ hρ hu i j) hp
    rw [show hmmViscousStress (hmmTau α τ_hat) 1 1 ρ u =
        fun q ↦ hmmTau α τ_hat • hmmStress2D ρ u q from by
        ext q i j; simp [hmmViscousStress_apply, hmmStress2D_apply],
      tensorDiv_const_smul (hmmTau α τ_hat) hst]
    constructor <;> simp [hmmSource2D_one, hmmSource2D_two, Fin.sum_univ_two, hmmStress2D]
  exact ⟨fun ⟨_, hΩ, hρ, hu, hmass, hmom⟩ ↦ ⟨hΩ, hρ, hu,
      (conservative2D_iff_momentum_components hΩ hρ hu (fun _ _ ↦ rfl)
        (hvisc hΩ hρ hu)).mp ⟨hmass, hmom⟩⟩,
    fun ⟨hΩ, hρ, hu, hpde⟩ ↦ ⟨hα, hΩ, hρ, hu,
      (conservative2D_iff_momentum_components hΩ hρ hu (fun _ _ ↦ rfl)
        (hvisc hΩ hρ hu)).mpr hpde⟩⟩

/-- **Main 2D Conservative Form Equivalence (`NS`)**: for $C^2$ fields $(\rho, \mathbf{u})$ on
$\mathbb{R} \times \mathbb{R}^2$, `IsNavierStokesIsentropicSolution` is equivalent to
$Q_t + F(Q)_x + G(Q)_y = S_{\mathrm{NS}}(Q)$. -/
theorem isNavierStokesIsentropic_fin2_iff_conservative2D {eps R T : ℝ}
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 2))} {ρ : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hρ : ContDiffOn ℝ 2 ρ Ω) :
    IsNavierStokesIsentropicSolution eps R T Ω ρ u ↔
      IsConservative2DSolution R T Ω ρ u (nsSource2D eps R T ρ u) := by
  have hvisc : ∀ (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
      (p : ℝ × EuclideanSpace ℝ (Fin 2)), p ∈ Ω →
      tensorDiv (nsViscousStress eps R T ρ u) p 0 = nsSource2D eps R T ρ u p 1 ∧
        tensorDiv (nsViscousStress eps R T ρ u) p 1 = nsSource2D eps R T ρ u p 2 := by
    intro hΩ hu p hp
    have hρ1 := hρ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    have hst : ∀ i j, DifferentiableAt ℝ (fun q ↦ nsStress2D ρ u q i j) p := fun i j ↦ by
      rw [show (fun q ↦ nsStress2D ρ u q i j) = fun q ↦ nsViscousStress 1 1 1 ρ u q i j from by
        ext q; exact nsStress2D_apply ρ u q i j]
      exact diff_of_c hΩ le_rfl (contDiffOn_nsViscousStress 1 1 1 hΩ hρ1 hu i j) hp
    rw [show nsViscousStress eps R T ρ u = fun q ↦ (eps * R * T) • nsStress2D ρ u q from by
        ext q i j; simp [nsViscousStress_apply, nsStress2D_apply]; ring,
      tensorDiv_const_smul (eps * R * T) hst]
    constructor <;> simp [nsSource2D_one, nsSource2D_two, Fin.sum_univ_two, nsStress2D]
  exact ⟨fun ⟨hΩ, _, hu, hmass, hmom⟩ ↦ ⟨hΩ, hρ, hu,
      (conservative2D_iff_momentum_components hΩ hρ hu (fun _ _ ↦ rfl) (hvisc hΩ hu)).mp
        ⟨hmass, hmom⟩⟩,
    fun ⟨hΩ, _, hu, hpde⟩ ↦ ⟨hΩ, hρ.of_le (by norm_num), hu,
      (conservative2D_iff_momentum_components hΩ hρ hu (fun _ _ ↦ rfl) (hvisc hΩ hu)).mpr hpde⟩⟩

end ConservativeVectorForm2D

/-! ### 5. Nonlinear Intended-Domain Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Constant density field $\rho(p) = \rho_0$. -/
def constDensity {d : ℕ} (ρ₀ : ℝ) : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ ρ₀
theorem constDensity_def {d : ℕ} (ρ₀ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    constDensity ρ₀ p = ρ₀ := rfl

/-- Constant velocity field $\mathbf{u}(p) = \mathbf{u}_0$. -/
def constVelocity {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d)) :
    ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ ↦ u₀
theorem constVelocity_def {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : constVelocity u₀ p = u₀ := rfl

/-- Every constant state $(\rho_0, \mathbf{u}_0)$ solves `IsEulerSolution`. -/
theorem isEulerSolution_const {d : ℕ} (R T ρ₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) :
    IsEulerSolution R T Ω (constDensity ρ₀) (constVelocity u₀) :=
  ⟨hΩ, contDiffOn_const, contDiffOn_const, fun p _ ↦ by
      have h0 : timeDeriv (constDensity ρ₀) p = 0 := timeDeriv_const ρ₀ p
      simp [cauchyMassResidual_def, h0, constDensity, constVelocity, spaceDiv_const],
    fun p _ ↦ by
      have h1 : timeDeriv (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ ρ₀ • u₀) p = 0 :=
        timeDeriv_const (ρ₀ • u₀) p
      have h2 : spaceGrad (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ idealGasPressure R T ρ₀) p = 0 :=
        by ext i; simp [spaceGrad_apply]
      simp [constDensity, constVelocity, outerProd_def, tensorDiv_const, h1, h2]⟩

/-- Every constant state $(\rho_0, \mathbf{u}_0)$ ($\alpha \ge 0$) solves `IsHM2Solution`. -/
theorem isHM2Solution_const {d : ℕ} {α : ℝ} (hα : 0 ≤ α) (τ_hat R T ρ₀ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) {Ω : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) :
    IsHM2Solution α τ_hat R T Ω (constDensity ρ₀) (constVelocity u₀) := by
  have hhm : hmmViscousStress (hmmTau α τ_hat) R T (constDensity ρ₀) (constVelocity u₀) =
      fun _ ↦ 0 := funext fun q ↦ by
    ext i j; simp [hmmViscousStress_apply, constDensity, constVelocity, spaceDiv_def]
  exact ⟨hα, hΩ, contDiffOn_const, contDiffOn_const, fun p _ ↦ by
      have h0 : timeDeriv (constDensity ρ₀) p = 0 := timeDeriv_const ρ₀ p
      simp [hm2MassResidual_def, h0, constDensity, constVelocity, spaceDiv_const],
    fun p _ ↦ by
      have h1 : timeDeriv (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ ρ₀ • u₀) p = 0 :=
        timeDeriv_const (ρ₀ • u₀) p
      have h2 : spaceGrad (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ idealGasPressure R T ρ₀) p = 0 :=
        by ext i; simp [spaceGrad_apply]
      simp [hm2MomentumResidual_def, constDensity, constVelocity, hhm, outerProd_def,
        tensorDiv_const, h1, h2]⟩

/-- Uniformly accelerating velocity field $\mathbf{u}(t, \mathbf{x}) = t \mathbf{e}_0$ ($d > 0$). -/
def accelVelocity {d : ℕ} (hd : 0 < d) :
    ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
  fun p ↦ p.1 • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
theorem accelVelocity_def {d : ℕ} (hd : 0 < d) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    accelVelocity hd p = p.1 • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := rfl

/-- Negative witness: `(constDensity 1, accelVelocity hd)` violates `IsHM2Solution`. -/
theorem not_isHM2Solution_accel {d : ℕ} (hd : 0 < d) (α τ_hat R T : ℝ) :
    ¬ IsHM2Solution α τ_hat R T (upperHalfSpace d) (constDensity 1) (accelVelocity hd) := by
  rintro ⟨_, _, _, _, _, hmom⟩
  have hm := hmom (1, 0) (mem_upperHalfSpace_iff.mpr zero_lt_one)
  have ht : timeDeriv (fun q ↦ constDensity 1 q • accelVelocity hd q) (1, 0) ⟨0, hd⟩ = 1 := by
    let i₀ : Fin d := ⟨0, hd⟩
    have hd_at : HasDerivAt (fun s : ℝ ↦ s • EuclideanSpace.single i₀ (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)) 1 :=
      (hasDerivAt_id (1 : ℝ)).smul_const (EuclideanSpace.single i₀ (1 : ℝ))
    have hda : DifferentiableAt ℝ (accelVelocity hd) (1, 0) :=
      differentiableAt_fst.smul_const (EuclideanSpace.single i₀ (1 : ℝ))
    rw [show (fun q ↦ constDensity 1 q • accelVelocity hd q) = accelVelocity hd from by
        ext q i; simp [constDensity], timeDeriv_coord hda i₀, timeDeriv_def,
      show (fun s ↦ (accelVelocity hd (s, 0)).ofLp i₀) =
        (fun f : EuclideanSpace ℝ (Fin d) ↦ f.ofLp i₀) ∘
          (fun s : ℝ ↦ s • EuclideanSpace.single i₀ (1 : ℝ)) from rfl,
      ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 _ i₀).comp_hasDerivAt 1 hd_at).deriv]
    simp [i₀]
  have houter : tensorDiv (fun q ↦ constDensity 1 q •
      outerProd (accelVelocity hd q) (accelVelocity hd q)) (1, 0) = 0 := by
    ext i; simp only [tensorDiv_apply, PiLp.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (constDensity 1 q •
        outerProd (accelVelocity hd q) (accelVelocity hd q)) i j) =
        fun q ↦ q.1 ^ 2 * (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) i *
          EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) j) from funext fun q ↦ by
        simp only [constDensity_def, accelVelocity_def, outerProd_apply, Matrix.smul_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring]
    rw [spacePartial_def]
    simp only [fderiv_const_apply, zero_apply]
  have hvisc : hmmViscousStress (hmmTau α τ_hat) R T (constDensity 1) (accelVelocity hd) =
      fun _ ↦ 0 := by
    ext q i j
    have hsp : ∀ k l, spacePartial l (fun r ↦ accelVelocity hd r k) q = 0 := fun k l ↦ by
      rw [show (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ accelVelocity hd r k) =
        fun r ↦ r.1 * EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) k from by ext r; simp [accelVelocity]]
      simp [spacePartial_def]
    simp [hmmViscousStress_apply, spaceDiv_def, constDensity, hsp]
  have hgrad : spaceGrad (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      idealGasPressure R T (constDensity 1 q)) (1, 0) = 0 := by
    ext i; simp [spaceGrad_apply, constDensity, idealGasPressure_def]
  rw [hm2MomentumResidual_def, houter, hgrad, hvisc, tensorDiv_const, add_zero, add_zero,
    sub_zero] at hm
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) hm
  rw [ht] at hi; exact one_ne_zero hi

/-- Negative witness: `(constDensity 1, accelVelocity hd)` violates `IsEulerSolution`. -/
theorem not_isEulerSolution_accel {d : ℕ} (hd : 0 < d) (R T : ℝ) :
    ¬ IsEulerSolution R T (upperHalfSpace d) (constDensity 1) (accelVelocity hd) := fun heul ↦
  not_isHM2Solution_accel hd 0 0 R T ((isHM2Solution_alpha_zero_iff_isEulerSolution 0 R T
    contDiffOn_const ((contDiff_fst.smul contDiff_const).contDiffOn)).mpr heul)

/-- Spatial partial derivative helper for separable exponential-trigonometric fields in 2D. -/
theorem spacePartial_exp_trig_2d (idx j : Fin 2) (a b : ℝ) {h : ℝ → ℝ} {h' : ℝ}
    (p : ℝ × EuclideanSpace ℝ (Fin 2)) (hh : HasDerivAt h h' (b * p.2 idx)) :
    spacePartial j (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (a * q.1) * h (b * q.2 idx)) p =
      if j = idx then Real.exp (a * p.1) * b * h' else 0 := by
  have hc := (hh.comp_hasFDerivAt p.2 ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 idx).const_mul
    b)).const_mul (Real.exp (a * p.1))
  rw [spacePartial_def, show (fun y : EuclideanSpace ℝ (Fin 2) ↦
    Real.exp (a * p.1) * h (b * y idx)) =
    fun y ↦ Real.exp (a * p.1) * (h ∘ fun y ↦ b * y idx) y from rfl, hc.fderiv]
  simp only [smul_apply, smul_eq_mul]
  split_ifs with hj
  · subst hj; simp; ring
  · simp [EuclideanSpace.single, Ne.symm hj]

/-- Damped 2D Kolmogorov shear velocity
$\mathbf{u}(t, x_0, x_1) = (e^{-2\nu k^2 t} \cos(k x_1), 0)$. -/
def kolmogorovShear2D (ν k : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then Real.exp (-2 * ν * k ^ 2 * p.1) * Real.cos (k * p.2 1) else 0)
theorem kolmogorovShear2D_def (ν k : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin 2)) :
    kolmogorovShear2D ν k p = WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then Real.exp (-2 * ν * k ^ 2 * p.1) * Real.cos (k * p.2 1) else 0) := rfl

/-- The 2D damped Kolmogorov shear flow is non-constant for $k = 1, \nu = 1$. -/
theorem kolmogorovShear2D_nonconst :
    kolmogorovShear2D 1 1 (0, 0) ≠ kolmogorovShear2D 1 1 (1, 0) := by
  intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp [kolmogorovShear2D] at h0
  exact absurd h0.symm (ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num)))

/-- Non-constant time-and-space-dependent $C^\infty$ witness: damped 2D Kolmogorov shear flow
solves `IsHM2Solution` on every open domain $\Omega$. -/
theorem isHM2Solution_kolmogorovShear2D {α : ℝ} (hα : 0 ≤ α) (τ_hat R T ρ₀ k : ℝ)
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) :
    IsHM2Solution α τ_hat R T Ω (constDensity ρ₀)
      (kolmogorovShear2D (hmmTau α τ_hat * R * T) k) := by
  let ν := hmmTau α τ_hat * R * T
  have h0_cd : ContDiff ℝ 2 (fun r : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-2 * ν * k ^ 2 * r.1) * Real.cos (k * r.2 1)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
      (Real.contDiff_cos.comp (contDiff_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (n := 2) 2 (i := (1 : Fin 2))).comp contDiff_snd)))
  have hu_cd : ContDiff ℝ 2 (kolmogorovShear2D ν k) := by
    refine (contDiff_piLp 2).2 fun i ↦ ?_; match i with
    | 0 => exact h0_cd | 1 => exact contDiff_const
  have hsp : ∀ (i l : Fin 2) (q : ℝ × EuclideanSpace ℝ (Fin 2)),
      spacePartial l (fun r ↦ kolmogorovShear2D ν k r i) q =
        if i = 0 ∧ l = 1 then -Real.exp (-2 * ν * k ^ 2 * q.1) * k * Real.sin (k * q.2 1)
        else 0 := fun i l q ↦ by
    match i with
    | 0 =>
      rw [show (fun r ↦ kolmogorovShear2D ν k r 0) = fun r ↦ Real.exp (-2 * ν * k ^ 2 * r.1) *
          Real.cos (k * r.2 1) from rfl,
        spacePartial_exp_trig_2d 1 l (-2 * ν * k ^ 2) k q (Real.hasDerivAt_cos (k * q.2 1))]
      match l with | 0 => simp | 1 => simp
    | 1 => rw [show (fun r ↦ kolmogorovShear2D ν k r 1) = fun _ ↦ 0 from rfl, spacePartial_const]
           simp
  have hdiv : ∀ q, spaceDiv (fun r ↦ constDensity ρ₀ r • kolmogorovShear2D ν k r) q = 0 :=
    fun q ↦ by
    have hd := diff_coord (hu_cd.differentiable (by norm_num) q) 0
    have h0 : spacePartial 0 (fun r ↦ constDensity ρ₀ r * kolmogorovShear2D ν k r 0) q = 0 := by
      rw [show (fun r ↦ constDensity ρ₀ r * kolmogorovShear2D ν k r 0) =
        fun r ↦ ρ₀ • kolmogorovShear2D ν k r 0 from rfl,
        spacePartial_const_smul 0 ρ₀ hd, hsp 0 0 q]; simp
    simp [spaceDiv_def, Fin.sum_univ_two, h0, show (fun r ↦ constDensity ρ₀ r *
      kolmogorovShear2D ν k r 1) = fun _ ↦ 0 from by ext r; simp [kolmogorovShear2D]]
  refine ⟨hα, hΩ, contDiffOn_const, hu_cd.contDiffOn, fun p _ ↦ by
      have h0 : timeDeriv (constDensity ρ₀) p = 0 := timeDeriv_const ρ₀ p
      rw [hm2MassResidual_def, h0, zero_add]; exact hdiv p,
    fun p _ ↦ ?_⟩
  have hdt : timeDeriv (fun q ↦ constDensity ρ₀ q • kolmogorovShear2D ν k q) p =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then -2 * ν * k ^ 2 * ρ₀ * kolmogorovShear2D ν k p 0 else 0) := by
    ext i
    have hda : DifferentiableAt ℝ (fun q ↦ constDensity ρ₀ q • kolmogorovShear2D ν k q) p :=
      (differentiableAt_const ρ₀).smul (hu_cd.differentiable (by norm_num) p)
    rw [timeDeriv_coord hda i]
    match i with
    | 0 =>
      have he := ((Real.hasDerivAt_exp (-2 * ν * k ^ 2 * p.1)).comp p.1
        ((hasDerivAt_id p.1).const_mul (-2 * ν * k ^ 2))).mul_const (ρ₀ * Real.cos (k * p.2 1))
      rw [timeDeriv_def, show (fun s ↦ (constDensity ρ₀ (s, p.2) •
          kolmogorovShear2D ν k (s, p.2)) 0) = fun y ↦
          (Real.exp ∘ HMul.hMul (-2 * ν * k ^ 2)) y * (ρ₀ * Real.cos (k * p.2 1)) from by
          ext s; simp [constDensity, kolmogorovShear2D]; ring, he.deriv]
      simp [kolmogorovShear2D]; ring
    | 1 => simp [timeDeriv_def, kolmogorovShear2D]
  have hconv : tensorDiv (fun q ↦ constDensity ρ₀ q •
      outerProd (kolmogorovShear2D ν k q) (kolmogorovShear2D ν k q)) p = 0 := by
    ext i; simp only [tensorDiv_apply, PiLp.zero_apply, Fin.sum_univ_two]
    match i with
    | 0 =>
      have hin := ((Real.hasDerivAt_cos (k * p.2 1)).comp_hasFDerivAt p.2
        ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 p.2 1).const_mul k)).pow 2 |>.const_mul
        (ρ₀ * Real.exp (-2 * ν * k ^ 2 * p.1) ^ 2)
      have h00_y : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (constDensity ρ₀ (p.1, y) •
          outerProd (kolmogorovShear2D ν k (p.1, y)) (kolmogorovShear2D ν k (p.1, y))) 0 0) =
          fun y ↦ (ρ₀ * Real.exp (-2 * ν * k ^ 2 * p.1) ^ 2) *
            (Real.cos ∘ fun y ↦ k * y 1) y ^ 2 := by
        ext y; simp [constDensity, kolmogorovShear2D, outerProd_apply]; ring
      rw [show (fun q ↦ (constDensity ρ₀ q •
          outerProd (kolmogorovShear2D ν k q) (kolmogorovShear2D ν k q)) 0 1) = fun _ ↦ 0 from by
          ext q; simp [constDensity, kolmogorovShear2D],
        spacePartial_const, add_zero, spacePartial_def, h00_y, hin.fderiv]; simp
    | 1 =>
      rw [show (fun q ↦ (constDensity ρ₀ q •
          outerProd (kolmogorovShear2D ν k q) (kolmogorovShear2D ν k q)) 1 0) = fun _ ↦ 0 from by
          ext q; simp [constDensity, kolmogorovShear2D],
        show (fun q ↦ (constDensity ρ₀ q •
          outerProd (kolmogorovShear2D ν k q) (kolmogorovShear2D ν k q)) 1 1) = fun _ ↦ 0 from by
          ext q; simp [constDensity, kolmogorovShear2D]]; simp
  have hvisc_div : tensorDiv (hmmViscousStress (hmmTau α τ_hat) R T (constDensity ρ₀)
      (kolmogorovShear2D ν k)) p =
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then -2 * ν * k ^ 2 * ρ₀ * kolmogorovShear2D ν k p 0 else 0) := by
    ext i; rw [tensorDiv_apply, Fin.sum_univ_two]
    have hsin_cd : ContDiff ℝ 2 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-2 * ν * k ^ 2 * q.1) * Real.sin (k * q.2 1)) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul
        (Real.contDiff_sin.comp (contDiff_const.mul
          ((contDiff_piLp_apply (𝕜 := ℝ) (n := 2) 2 (i := (1 : Fin 2))).comp contDiff_snd)))
    have hd_sin := hsin_cd.differentiable (by norm_num) p
    have h00 : (fun q ↦ hmmViscousStress (hmmTau α τ_hat) R T (constDensity ρ₀)
        (kolmogorovShear2D ν k) q 0 0) = fun _ ↦ 0 := by
      ext q; simp [hmmViscousStress_apply, hsp, hdiv]
    have h11 : (fun q ↦ hmmViscousStress (hmmTau α τ_hat) R T (constDensity ρ₀)
        (kolmogorovShear2D ν k) q 1 1) = fun _ ↦ 0 := by
      ext q; simp [hmmViscousStress_apply, hsp, hdiv]
    have h01 : (fun q ↦ hmmViscousStress (hmmTau α τ_hat) R T (constDensity ρ₀)
        (kolmogorovShear2D ν k) q 0 1) = fun q ↦ (-2 * ν * ρ₀ * k) •
          (Real.exp (-2 * ν * k ^ 2 * q.1) * Real.sin (k * q.2 1)) := by
      ext q; simp only [hmmViscousStress_apply, hsp, constDensity, smul_eq_mul, ν]; norm_num; ring
    have h10 : (fun q ↦ hmmViscousStress (hmmTau α τ_hat) R T (constDensity ρ₀)
        (kolmogorovShear2D ν k) q 1 0) = fun q ↦ (-2 * ν * ρ₀ * k) •
          (Real.exp (-2 * ν * k ^ 2 * q.1) * Real.sin (k * q.2 1)) := by
      ext q; simp only [hmmViscousStress_apply, hsp, constDensity, smul_eq_mul, ν]; norm_num; ring
    match i with
    | 0 =>
      rw [h00, h01, spacePartial_const, zero_add, spacePartial_const_smul 1 _ hd_sin,
        spacePartial_exp_trig_2d 1 1 (-2 * ν * k ^ 2) k p (Real.hasDerivAt_sin (k * p.2 1))]
      simp [kolmogorovShear2D]; ring
    | 1 =>
      rw [h10, h11, spacePartial_const, add_zero, spacePartial_const_smul 0 _ hd_sin,
        spacePartial_exp_trig_2d 1 0 (-2 * ν * k ^ 2) k p (Real.hasDerivAt_sin (k * p.2 1))]; simp
  have hgrad : spaceGrad (fun q ↦ idealGasPressure R T (constDensity ρ₀ q)) p = 0 := by
    ext i; simp [spaceGrad_apply, constDensity, idealGasPressure_def]
  rw [hm2MomentumResidual_def, hdt, hconv, hgrad, hvisc_div]; ext i; fin_cases i <;> simp

end Witnesses

end Papers.arxiv_2202_00327
