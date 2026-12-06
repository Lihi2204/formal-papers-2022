module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Philip E. Paré,
and Karl H. Johansson, "Feedback Design for Devising Optimal Epidemic Control Policies",
arXiv:2211.11258v2 (source file arXiv_-_01Apr23.tex, 2023-04-01; initial arXiv 2022-11-21),
https://arxiv.org/abs/2211.11258.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2211_11258.System

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# SIDHER Epidemic Model, Vector Form, Invariance, Lipschitz Bound, and Observability

This module formalizes Section 6.1 (Model Design) and Remark 2.1 (SIR embedding) of Niazi, Paré,
and Johansson, *Feedback Design for Devising Optimal Epidemic Control Policies*
(`arXiv:2211.11258v2`, source file `arXiv_-_01Apr23.tex`):

1. **Parameters and tables**: `Papers.arxiv_2211_11258.SidherParams`, admissibility
   `Papers.arxiv_2211_11258.SidherParams.IsAdmissible`, and Table 3 parameter instances
   `Papers.arxiv_2211_11258.sidherTrueParams` and `Papers.arxiv_2211_11258.sidherEstParams`.
2. **SIDHER compartments, vector field, and matrix form `(14)`**: state and control domains
   (`Papers.arxiv_2211_11258.sidherStateDomain`, `Papers.arxiv_2211_11258.sidherStateBox`,
   `Papers.arxiv_2211_11258.sidherControlBox`), the 6-compartment ODE vector field
   `Papers.arxiv_2211_11258.sidherRHS`, classical trajectory predicate
   `Papers.arxiv_2211_11258.IsSidherTrajectoryOn`, state-space matrices
   `(sidherA, sidherG, sidherH, sidherC)` with nonlinearity
   `Papers.arxiv_2211_11258.sidherNonlin`, `{0, 1}`-selector certification
   `Papers.arxiv_2211_11258.isZeroOneMatrix_sidherH`, and vector-form equivalence
   `Papers.arxiv_2211_11258.sidher_vector_form_eq` and
   `Papers.arxiv_2211_11258.isSidherTrajectoryOn_iff_isSystemTrajectoryOn`.
3. **Total population conservation `(15)`, simplex invariance, and well-posedness**:
   `Papers.arxiv_2211_11258.sidherRHS_sum_eq_zero`, inward-pointing boundary condition
   `Papers.arxiv_2211_11258.sidherRHS_inward`, hypercube Lipschitz bound
   `Papers.arxiv_2211_11258.lipschitzOnWith_sidherRHS_boxCube`, simplex forward invariance
   `Papers.arxiv_2211_11258.sidher_mem_massSimplex` (with
   `Papers.arxiv_2211_11258.sidher_total_population_eq_one`), and global well-posedness
   `Papers.arxiv_2211_11258.existsUnique_sidher_sol_on_Icc`.
4. **Jacobian and output-variable Lipschitz bound**: explicit Jacobian
   `Papers.arxiv_2211_11258.sidherJacobian`, Fréchet differentiability
   `Papers.arxiv_2211_11258.hasFDerivAt_sidherNonlin`, exact singular-value supremum
   `Papers.arxiv_2211_11258.jacobianLipschitzConst_sidherNonlin_eq` (`√5`), and output Lipschitz
   certifications `Papers.arxiv_2211_11258.isOutputLipschitzOn_sidherNonlin_sqrt_five` and
   `Papers.arxiv_2211_11258.isOutputLipschitzOn_sidherNonlin`.
5. **Kalman observability of `(A, C)`**: exact algebraic characterization
   `Papers.arxiv_2211_11258.isObservable_sidher_iff` (`ν ≠ 0 ∧ (τ ≠ 0 ∨ lam ≠ 0)`),
   verification on `sidherTrueParams` and `sidherEstParams`, unobservability counterexamples when
   `ν = 0` or `τ = lam = 0`, and local trajectory observability via
   `Papers.arxiv_2211_11258.isLocallyObservable_linear_of_isObservable`.
6. **Remark 2.1 controlled SIR embedding**: `Papers.arxiv_2211_11258.sirRHS`,
   `(sirA, sirG, sirH, sirC, sirNonlin)`, `Papers.arxiv_2211_11258.IsSirTrajectoryOn`,
   `Papers.arxiv_2211_11258.isZeroOneMatrix_sirH`, `Papers.arxiv_2211_11258.sir_vector_form_eq`,
   `Papers.arxiv_2211_11258.isSirTrajectoryOn_iff_isSystemTrajectoryOn`, and
   `Papers.arxiv_2211_11258.sirRHS_sum_eq_zero`.

## Main declarations

- `Papers.arxiv_2211_11258.SidherParams`, `Papers.arxiv_2211_11258.SidherParams.IsAdmissible`,
  `Papers.arxiv_2211_11258.sidherTrueParams`, `Papers.arxiv_2211_11258.sidherEstParams`,
  `Papers.arxiv_2211_11258.isAdmissible_sidherTrueParams`,
  `Papers.arxiv_2211_11258.isAdmissible_sidherEstParams`.
- `Papers.arxiv_2211_11258.sidherStateDomain`, `Papers.arxiv_2211_11258.sidherStateBox`,
  `Papers.arxiv_2211_11258.sidherControlBox`, `Papers.arxiv_2211_11258.sidherRHS`,
  `Papers.arxiv_2211_11258.IsSidherTrajectoryOn`,
  `Papers.arxiv_2211_11258.sidherA`, `Papers.arxiv_2211_11258.sidherG`,
  `Papers.arxiv_2211_11258.sidherH`, `Papers.arxiv_2211_11258.sidherC`,
  `Papers.arxiv_2211_11258.sidherNonlin`,
  `Papers.arxiv_2211_11258.isZeroOneMatrix_sidherH`,
  `Papers.arxiv_2211_11258.sidher_vector_form_eq`,
  `Papers.arxiv_2211_11258.isSidherTrajectoryOn_iff_isSystemTrajectoryOn`.
- `Papers.arxiv_2211_11258.sidherRHS_sum_eq_zero`, `Papers.arxiv_2211_11258.sidherRHS_inward`,
  `Papers.arxiv_2211_11258.sidherBoxLipschitz`,
  `Papers.arxiv_2211_11258.lipschitzOnWith_sidherRHS_boxCube`,
  `Papers.arxiv_2211_11258.sidher_mem_massSimplex`,
  `Papers.arxiv_2211_11258.sidher_total_population_eq_one`,
  `Papers.arxiv_2211_11258.existsUnique_sidher_sol_on_Icc`.
- `Papers.arxiv_2211_11258.sidherJacobian`, `Papers.arxiv_2211_11258.hasFDerivAt_sidherNonlin`,
  `Papers.arxiv_2211_11258.sigmaMax_sidherJacobian_le_sqrt_five`,
  `Papers.arxiv_2211_11258.jacobianLipschitzConst_sidherNonlin_eq`,
  `Papers.arxiv_2211_11258.isOutputLipschitzOn_sidherNonlin_sqrt_five`,
  `Papers.arxiv_2211_11258.isOutputLipschitzOn_sidherNonlin`.
- `Papers.arxiv_2211_11258.isObservable_sidher_iff`,
  `Papers.arxiv_2211_11258.isObservable_sidher_trueParams`,
  `Papers.arxiv_2211_11258.isObservable_sidher_estParams`,
  `Papers.arxiv_2211_11258.not_isObservable_sidher_of_nu_eq_zero`,
  `Papers.arxiv_2211_11258.exists_unobservable_admissible_sidherParams`,
  `Papers.arxiv_2211_11258.exists_unobservable_admissible_sidherParams_tau_lam_zero`,
  `Papers.arxiv_2211_11258.isLocallyObservable_sidher_linear`.
- `Papers.arxiv_2211_11258.sirRHS`,
  `Papers.arxiv_2211_11258.sirA`, `Papers.arxiv_2211_11258.sirG`,
  `Papers.arxiv_2211_11258.sirH`, `Papers.arxiv_2211_11258.sirC`,
  `Papers.arxiv_2211_11258.sirNonlin`,
  `Papers.arxiv_2211_11258.IsSirTrajectoryOn`, `Papers.arxiv_2211_11258.isZeroOneMatrix_sirH`,
  `Papers.arxiv_2211_11258.sir_vector_form_eq`,
  `Papers.arxiv_2211_11258.isSirTrajectoryOn_iff_isSystemTrajectoryOn`,
  `Papers.arxiv_2211_11258.sirRHS_sum_eq_zero`.

## Source correspondence

- Source file: `arXiv_-_01Apr23.tex` (`arXiv:2211.11258v2`).
- Section 2:
  - Remark 2.1 (SIR model in form `(1)`, `arXiv_-_01Apr23.tex:194-196`):
    `Papers.arxiv_2211_11258.sirRHS`, `Papers.arxiv_2211_11258.sirA`,
    `Papers.arxiv_2211_11258.sirG`, `Papers.arxiv_2211_11258.sirH`,
    `Papers.arxiv_2211_11258.sirC`, `Papers.arxiv_2211_11258.sirNonlin`,
    `Papers.arxiv_2211_11258.IsSirTrajectoryOn`,
    `Papers.arxiv_2211_11258.isZeroOneMatrix_sirH`,
    `Papers.arxiv_2211_11258.sir_vector_form_eq`,
    `Papers.arxiv_2211_11258.isSirTrajectoryOn_iff_isSystemTrajectoryOn`,
    `Papers.arxiv_2211_11258.sirRHS_sum_eq_zero`.
  - Eqs. `(2)`–`(3)` (`arXiv_-_01Apr23.tex:184-190`) applied to SIDHER:
    `Papers.arxiv_2211_11258.sidherJacobian`,
    `Papers.arxiv_2211_11258.hasFDerivAt_sidherNonlin`,
    `Papers.arxiv_2211_11258.sigmaMax_sidherJacobian_le_sqrt_five`,
    `Papers.arxiv_2211_11258.jacobianLipschitzConst_sidherNonlin_eq`,
    `Papers.arxiv_2211_11258.isOutputLipschitzOn_sidherNonlin_sqrt_five`,
    `Papers.arxiv_2211_11258.isOutputLipschitzOn_sidherNonlin`.
- Section 6.1 (Model design, `arXiv_-_01Apr23.tex:457-626`):
  - Eqs. `(14a)`–`(14f)` (`arXiv_-_01Apr23.tex:460-470`): `Papers.arxiv_2211_11258.sidherRHS`,
    `Papers.arxiv_2211_11258.IsSidherTrajectoryOn`.
  - Eq. `(15)` (`arXiv_-_01Apr23.tex:472-474`): `Papers.arxiv_2211_11258.sidherRHS_sum_eq_zero`,
    `Papers.arxiv_2211_11258.sidher_mem_massSimplex`,
    `Papers.arxiv_2211_11258.sidher_total_population_eq_one`,
    `Papers.arxiv_2211_11258.existsUnique_sidher_sol_on_Icc`.
  - Table 2, control/parameter bounds (`arXiv_-_01Apr23.tex:516-557`):
    `Papers.arxiv_2211_11258.SidherParams`,
    `Papers.arxiv_2211_11258.SidherParams.IsAdmissible`,
    `Papers.arxiv_2211_11258.sidherControlBox`.
  - Model in vector form (`A, G, H, C, f`) & observability of `(A, C)`
    (`arXiv_-_01Apr23.tex:575-615`):
    `Papers.arxiv_2211_11258.sidherA`,
    `Papers.arxiv_2211_11258.sidherG`, `Papers.arxiv_2211_11258.sidherH`,
    `Papers.arxiv_2211_11258.sidherC`, `Papers.arxiv_2211_11258.sidherNonlin`,
    `Papers.arxiv_2211_11258.sidher_vector_form_eq`,
    `Papers.arxiv_2211_11258.isSidherTrajectoryOn_iff_isSystemTrajectoryOn`,
    `Papers.arxiv_2211_11258.isObservable_sidher_iff`,
    `Papers.arxiv_2211_11258.isLocallyObservable_sidher_linear`.
- Section 6.2 Table 3 (`arXiv_-_01Apr23.tex:650-669`):
  `Papers.arxiv_2211_11258.sidherTrueParams`, `Papers.arxiv_2211_11258.sidherEstParams`,
  `Papers.arxiv_2211_11258.isAdmissible_sidherTrueParams`,
  `Papers.arxiv_2211_11258.isAdmissible_sidherEstParams`,
  `Papers.arxiv_2211_11258.isObservable_sidher_trueParams`,
  `Papers.arxiv_2211_11258.isObservable_sidher_estParams`.

## Formalization Notes

Section 6.1 (`arXiv_-_01Apr23.tex:615`) states that `(A, C)` is an observable pair;
`Papers.arxiv_2211_11258.isObservable_sidher_iff` shows that Kalman observability holds if and
only if `p.ν ≠ 0 ∧ (p.τ ≠ 0 ∨ p.lam ≠ 0)` (which is satisfied by both Table 3 parameter sets
and fails when `p.ν = 0` or `p.τ = 0 ∧ p.lam = 0`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2211_11258

/-! ### 1. SIDHER Model Parameters (Tables 2 & 3) -/

section Parameters

/-- Parameters of the SIDHER epidemic model from Table 2 (Section 6.1). -/
@[ext]
structure SidherParams where
  /-- Infection rate `β ≥ 0` (1/day). -/
  β : ℝ
  /-- Recovery rate `γ ∈ [0, 1]` of undetected infected cases (1/day). -/
  γ : ℝ
  /-- Recovery rate `ρ ∈ [0, 1]` of detected cases (1/day). -/
  ρ : ℝ
  /-- Recovery rate `σ ∈ [0, 1]` of hospitalized cases (1/day). -/
  σ : ℝ
  /-- Mortality rate `ξ ∈ [0, 1]` of hospitalized cases (1/day). -/
  ξ : ℝ
  /-- Immunity-loss rate `λ ∈ [0, 1]` of recovered/vaccinated cases (1/day). -/
  lam : ℝ
  /-- Hospitalization rate `φ ∈ [0, 1]` of detected cases (1/day). -/
  φ : ℝ
  /-- Testing rate `τ ∈ [0, 1]` of undetected cases (1/day). -/
  τ : ℝ
  /-- Vaccination rate `ν ∈ [0, 1]` of susceptible cases (1/day). -/
  ν : ℝ

/-- Admissibility condition for SIDHER model parameters (Section 6.1): `β ≥ 0` and the eight
transition/intervention rates `γ, ρ, σ, ξ, λ, φ, τ, ν` lie in `[0, 1]`. -/
def SidherParams.IsAdmissible (p : SidherParams) : Prop :=
  0 ≤ p.β ∧ p.γ ∈ Icc 0 1 ∧ p.ρ ∈ Icc 0 1 ∧ p.σ ∈ Icc 0 1 ∧
    p.ξ ∈ Icc 0 1 ∧ p.lam ∈ Icc 0 1 ∧ p.φ ∈ Icc 0 1 ∧ p.τ ∈ Icc 0 1 ∧ p.ν ∈ Icc 0 1

/-- Definitional characterization of `Papers.arxiv_2211_11258.SidherParams.IsAdmissible`. -/
@[grind =]
theorem SidherParams.isAdmissible_iff {p : SidherParams} :
    p.IsAdmissible ↔
      0 ≤ p.β ∧ p.γ ∈ Icc 0 1 ∧ p.ρ ∈ Icc 0 1 ∧ p.σ ∈ Icc 0 1 ∧
        p.ξ ∈ Icc 0 1 ∧ p.lam ∈ Icc 0 1 ∧ p.φ ∈ Icc 0 1 ∧ p.τ ∈ Icc 0 1 ∧ p.ν ∈ Icc 0 1 :=
  Iff.rfl

/-- True SIDHER parameter values from Table 3 (Section 6.2). -/
def sidherTrueParams : SidherParams where
  β := 0.35
  γ := 0.1
  ρ := 0.05
  σ := 0.04
  ξ := 0.02
  lam := 0.0167
  φ := 0.1429
  τ := 0.3
  ν := 0.01

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherTrueParams`. -/
theorem sidherTrueParams_def :
    sidherTrueParams =
      ⟨0.35, 0.1, 0.05, 0.04, 0.02, 0.0167, 0.1429, 0.3, 0.01⟩ := by rfl

/-- Estimated SIDHER parameter values from Table 3 (Section 6.2). -/
def sidherEstParams : SidherParams where
  β := 0.353
  γ := 0.0981
  ρ := 0.0501
  σ := 0.0399
  ξ := 0.0202
  lam := 0.0383
  φ := 0.1428
  τ := 0.2757
  ν := 0.01

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherEstParams`. -/
theorem sidherEstParams_def :
    sidherEstParams =
      ⟨0.353, 0.0981, 0.0501, 0.0399, 0.0202, 0.0383, 0.1428, 0.2757, 0.01⟩ := by rfl

/-- The Table 3 true SIDHER parameters are admissible. -/
theorem isAdmissible_sidherTrueParams : sidherTrueParams.IsAdmissible := by
  simp only [SidherParams.isAdmissible_iff, sidherTrueParams, mem_Icc]
  norm_num

/-- The Table 3 estimated SIDHER parameters are admissible. -/
theorem isAdmissible_sidherEstParams : sidherEstParams.IsAdmissible := by
  simp only [SidherParams.isAdmissible_iff, sidherEstParams, mem_Icc]
  norm_num

end Parameters

/-! ### 2. Domains, ODE `(14)`, and Vector Form `(A, G, H, C, f)` -/

section ModelAndVectorForm

/-- Normalized SIDHER state simplex `ODE.massSimplex (Fin 6) 1` (`S + I + D + H + E + R = 1`
with nonnegative compartments). -/
def sidherStateDomain : Set (EuclideanSpace ℝ (Fin 6)) := ODE.massSimplex (Fin 6) 1

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherStateDomain`. -/
theorem sidherStateDomain_def : sidherStateDomain = ODE.massSimplex (Fin 6) 1 := by rfl

/-- Coordinatewise characterization of `Papers.arxiv_2211_11258.sidherStateDomain`. -/
@[grind =]
theorem mem_sidherStateDomain_iff {x : EuclideanSpace ℝ (Fin 6)} :
    x ∈ sidherStateDomain ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 :=
  ODE.mem_massSimplex_iff

/-- Unit hypercube `ODE.boxCube (Fin 6) 0 1` containing the SIDHER compartments `[0, 1]^6`. -/
def sidherStateBox : Set (EuclideanSpace ℝ (Fin 6)) := ODE.boxCube (Fin 6) 0 1

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherStateBox`. -/
theorem sidherStateBox_def : sidherStateBox = ODE.boxCube (Fin 6) 0 1 := by rfl

/-- Coordinatewise characterization of `Papers.arxiv_2211_11258.sidherStateBox`. -/
@[simp, grind =]
theorem mem_sidherStateBox_iff {x : EuclideanSpace ℝ (Fin 6)} :
    x ∈ sidherStateBox ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
  ODE.mem_boxCube_iff

/-- `sidherStateDomain` is a subset of `Papers.arxiv_2211_11258.sidherStateBox`. -/
theorem sidherStateDomain_subset_sidherStateBox :
    sidherStateDomain ⊆ sidherStateBox :=
  ODE.massSimplex_subset_boxCube (Fin 6) 1

/-- Admissible SIDHER control box `[0, 1]^4` (`ODE.boxCube (Fin 4) 0 1`). -/
def sidherControlBox : Set (EuclideanSpace ℝ (Fin 4)) := ODE.boxCube (Fin 4) 0 1

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherControlBox`. -/
theorem sidherControlBox_def : sidherControlBox = ODE.boxCube (Fin 4) 0 1 := by rfl

/-- Coordinatewise characterization of `Papers.arxiv_2211_11258.sidherControlBox`. -/
@[simp, grind =]
theorem mem_sidherControlBox_iff {u : EuclideanSpace ℝ (Fin 4)} :
    u ∈ sidherControlBox ↔ ∀ i, 0 ≤ u i ∧ u i ≤ 1 :=
  ODE.mem_boxCube_iff

/-- Right-hand side of the SIDHER differential equations `(14a)`–`(14f)` for state
`x = (S, I, D, H, E, R)` and control `u = (u₁, u₂, u₃, u₄)`. -/
def sidherRHS (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![
    p.lam * x 5 - p.β * x 0 * x 1 * (1 - u 0) - p.ν * x 0 * u 3,
    -p.γ * x 1 + p.β * x 0 * x 1 * (1 - u 0) - p.τ * x 1 * u 2,
    -(p.ρ + p.φ) * x 2 + p.τ * x 1 * u 2,
    -p.ξ * x 3 * (1 - u 1) + p.φ * x 2 - p.σ * x 3 * u 1,
    p.ξ * x 3 * (1 - u 1),
    -p.lam * x 5 + p.γ * x 1 + p.ρ * x 2 + p.ν * x 0 * u 3 + p.σ * x 3 * u 1
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherRHS`. -/
theorem sidherRHS_def (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    sidherRHS p x u =
      WithLp.toLp 2 ![
        p.lam * x 5 - p.β * x 0 * x 1 * (1 - u 0) - p.ν * x 0 * u 3,
        -p.γ * x 1 + p.β * x 0 * x 1 * (1 - u 0) - p.τ * x 1 * u 2,
        -(p.ρ + p.φ) * x 2 + p.τ * x 1 * u 2,
        -p.ξ * x 3 * (1 - u 1) + p.φ * x 2 - p.σ * x 3 * u 1,
        p.ξ * x 3 * (1 - u 1),
        -p.lam * x 5 + p.γ * x 1 + p.ρ * x 2 + p.ν * x 0 * u 3 + p.σ * x 3 * u 1
      ] := by rfl

@[simp, grind =]
theorem sidherRHS_apply_zero (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    sidherRHS p x u 0 = p.lam * x 5 - p.β * x 0 * x 1 * (1 - u 0) - p.ν * x 0 * u 3 := by rfl

@[simp, grind =]
theorem sidherRHS_apply_one (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    sidherRHS p x u 1 = -p.γ * x 1 + p.β * x 0 * x 1 * (1 - u 0) - p.τ * x 1 * u 2 := by rfl

@[simp, grind =]
theorem sidherRHS_apply_two (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    sidherRHS p x u 2 = -(p.ρ + p.φ) * x 2 + p.τ * x 1 * u 2 := by rfl

@[simp, grind =]
theorem sidherRHS_apply_three (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    sidherRHS p x u 3 = -p.ξ * x 3 * (1 - u 1) + p.φ * x 2 - p.σ * x 3 * u 1 := by rfl

@[simp, grind =]
theorem sidherRHS_apply_four (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    sidherRHS p x u 4 = p.ξ * x 3 * (1 - u 1) := by rfl

@[simp, grind =]
theorem sidherRHS_apply_five (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    sidherRHS p x u 5 =
      -p.lam * x 5 + p.γ * x 1 + p.ρ * x 2 + p.ν * x 0 * u 3 + p.σ * x 3 * u 1 := by rfl

/-- Linear state matrix `A` in the vector form of the SIDHER model (Section 6.1). -/
def sidherA (p : SidherParams) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![
    ![0, 0, 0, 0, 0, p.lam],
    ![0, -p.γ, 0, 0, 0, 0],
    ![0, 0, -(p.ρ + p.φ), 0, 0, 0],
    ![0, 0, p.φ, -p.ξ, 0, 0],
    ![0, 0, 0, p.ξ, 0, 0],
    ![0, p.γ, p.ρ, 0, 0, -p.lam]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherA`. -/
theorem sidherA_def (p : SidherParams) :
    sidherA p = Matrix.of ![
      ![0, 0, 0, 0, 0, p.lam], ![0, -p.γ, 0, 0, 0, 0], ![0, 0, -(p.ρ + p.φ), 0, 0, 0],
      ![0, 0, p.φ, -p.ξ, 0, 0], ![0, 0, 0, p.ξ, 0, 0], ![0, p.γ, p.ρ, 0, 0, -p.lam]
    ] := by rfl

@[simp, grind =]
theorem sidherA_apply (p : SidherParams) (i j : Fin 6) :
    sidherA p i j =
      (![
        ![0, 0, 0, 0, 0, p.lam], ![0, -p.γ, 0, 0, 0, 0], ![0, 0, -(p.ρ + p.φ), 0, 0, 0],
        ![0, 0, p.φ, -p.ξ, 0, 0], ![0, 0, 0, p.ξ, 0, 0], ![0, p.γ, p.ρ, 0, 0, -p.lam]
      ] : Fin 6 → Fin 6 → ℝ) i j := by rfl

/-- Nonlinear coupling matrix `G` in the vector form of the SIDHER model (Section 6.1). -/
def sidherG (p : SidherParams) : Matrix (Fin 6) (Fin 5) ℝ :=
  Matrix.of ![
    ![-p.β, p.β, 0, 0, -p.ν],
    ![p.β, -p.β, 0, -p.τ, 0],
    ![0, 0, 0, p.τ, 0],
    ![0, 0, -p.σ + p.ξ, 0, 0],
    ![0, 0, -p.ξ, 0, 0],
    ![0, 0, p.σ, 0, p.ν]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherG`. -/
theorem sidherG_def (p : SidherParams) :
    sidherG p = Matrix.of ![
      ![-p.β, p.β, 0, 0, -p.ν], ![p.β, -p.β, 0, -p.τ, 0], ![0, 0, 0, p.τ, 0],
      ![0, 0, -p.σ + p.ξ, 0, 0], ![0, 0, -p.ξ, 0, 0], ![0, 0, p.σ, 0, p.ν]
    ] := by rfl

@[simp, grind =]
theorem sidherG_apply (p : SidherParams) (i : Fin 6) (j : Fin 5) :
    sidherG p i j =
      (![
        ![-p.β, p.β, 0, 0, -p.ν], ![p.β, -p.β, 0, -p.τ, 0], ![0, 0, 0, p.τ, 0],
        ![0, 0, -p.σ + p.ξ, 0, 0], ![0, 0, -p.ξ, 0, 0], ![0, 0, p.σ, 0, p.ν]
      ] : Fin 6 → Fin 5 → ℝ) i j := by rfl

/-- Selector matrix `H` extracting `(S, I, H)` from `(S, I, D, H, E, R)` (Section 6.1). -/
def sidherH : Matrix (Fin 3) (Fin 6) ℝ :=
  Matrix.of ![
    ![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherH`. -/
theorem sidherH_def :
    sidherH = Matrix.of
      ![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0]] := by rfl

@[simp, grind =]
theorem sidherH_apply (i : Fin 3) (j : Fin 6) :
    sidherH i j =
      (![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0],
        ![0, 0, 0, 1, 0, 0]] : Fin 3 → Fin 6 → ℝ) i j := by rfl

/-- Output matrix `C` for the 10 measured SIDHER outputs `(y₁, …, y₁₀)` (Section 6.1). -/
def sidherC (p : SidherParams) : Matrix (Fin 10) (Fin 6) ℝ :=
  Matrix.of ![
    ![p.ν, 0, 0, 0, 0, 0],
    ![0, p.τ, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, p.ρ, 0, 0, 0],
    ![0, 0, p.φ, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, p.σ, 0, 0],
    ![0, 0, 0, p.ξ, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![1, 1, 0, 0, 0, 1]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherC`. -/
theorem sidherC_def (p : SidherParams) :
    sidherC p = Matrix.of ![
      ![p.ν, 0, 0, 0, 0, 0], ![0, p.τ, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
      ![0, 0, p.ρ, 0, 0, 0], ![0, 0, p.φ, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 0, 0, p.σ, 0, 0], ![0, 0, 0, p.ξ, 0, 0], ![0, 0, 0, 0, 1, 0],
      ![1, 1, 0, 0, 0, 1]
    ] := by rfl

@[simp, grind =]
theorem sidherC_apply (p : SidherParams) (i : Fin 10) (j : Fin 6) :
    sidherC p i j =
      (![
        ![p.ν, 0, 0, 0, 0, 0], ![0, p.τ, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0],
        ![0, 0, p.ρ, 0, 0, 0], ![0, 0, p.φ, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
        ![0, 0, 0, p.σ, 0, 0], ![0, 0, 0, p.ξ, 0, 0], ![0, 0, 0, 0, 1, 0],
        ![1, 1, 0, 0, 0, 1]
      ] : Fin 10 → Fin 6 → ℝ) i j := by rfl

/-- Nonlinearity `f(z, u) = (z₀ z₁, z₀ z₁ u₀, z₂ u₁, z₁ u₂, z₀ u₃)` of the SIDHER model, where
`z = H x = (S, I, H)` and `u = (u₁, u₂, u₃, u₄)`. -/
def sidherNonlin (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![z 0 * z 1, z 0 * z 1 * u 0, z 2 * u 1, z 1 * u 2, z 0 * u 3]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherNonlin`. -/
theorem sidherNonlin_def (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    sidherNonlin z u =
      WithLp.toLp 2 ![z 0 * z 1, z 0 * z 1 * u 0, z 2 * u 1, z 1 * u 2, z 0 * u 3] := by rfl

@[simp, grind =]
theorem sidherNonlin_apply_zero (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    sidherNonlin z u 0 = z 0 * z 1 := by rfl

@[simp, grind =]
theorem sidherNonlin_apply_one (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    sidherNonlin z u 1 = z 0 * z 1 * u 0 := by rfl

@[simp, grind =]
theorem sidherNonlin_apply_two (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    sidherNonlin z u 2 = z 2 * u 1 := by rfl

@[simp, grind =]
theorem sidherNonlin_apply_three (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    sidherNonlin z u 3 = z 1 * u 2 := by rfl

@[simp, grind =]
theorem sidherNonlin_apply_four (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    sidherNonlin z u 4 = z 0 * u 3 := by rfl

/-- Classical trajectory predicate for the SIDHER model `(14)` with measured output `y = C x` on
`[t₀, t₁]`. -/
def IsSidherTrajectoryOn (p : SidherParams) (u : ℝ → EuclideanSpace ℝ (Fin 4))
    (x : ℝ → EuclideanSpace ℝ (Fin 6)) (y : ℝ → EuclideanSpace ℝ (Fin 10))
    (t₀ t₁ : ℝ) : Prop :=
  ContinuousOn x (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (sidherRHS p (x t) (u t)) (Icc t₀ t₁) t) ∧
    (∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t))

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsSidherTrajectoryOn`. -/
@[grind =]
theorem isSidherTrajectoryOn_iff {p : SidherParams} {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {y : ℝ → EuclideanSpace ℝ (Fin 10)} {t₀ t₁ : ℝ} :
    IsSidherTrajectoryOn p u x y t₀ t₁ ↔
      ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (sidherRHS p (x t) (u t)) (Icc t₀ t₁) t) ∧
        (∀ t ∈ Icc t₀ t₁, y t = (sidherC p).toEuclideanLin (x t)) :=
  Iff.rfl

/-- The SIDHER selector matrix `sidherH` is a `{0, 1}`-valued matrix. -/
theorem isZeroOneMatrix_sidherH : IsZeroOneMatrix sidherH := by
  rw [isZeroOneMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Helper evaluation of `sidherH.toEuclideanLin x` on coordinates `0, 1, 2`. -/
private theorem sidherH_toEuclideanLin_coords (x : EuclideanSpace ℝ (Fin 6)) :
    sidherH.toEuclideanLin x 0 = x 0 ∧
      sidherH.toEuclideanLin x 1 = x 1 ∧
      sidherH.toEuclideanLin x 2 = x 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six]

/-- **Vector-form identity for the SIDHER model**: `A x + G f(H x, u) = sidherRHS p x u`. -/
theorem sidher_vector_form_eq (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    (sidherA p).toEuclideanLin x +
        (sidherG p).toEuclideanLin (sidherNonlin (sidherH.toEuclideanLin x) u) =
      sidherRHS p x u := by
  obtain ⟨h0, h1, h2⟩ := sidherH_toEuclideanLin_coords x
  ext i
  change (sidherA p *ᵥ x.ofLp) i +
      (sidherG p *ᵥ (sidherNonlin (sidherH.toEuclideanLin x) u).ofLp) i =
    sidherRHS p x u i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Fin.sum_univ_five]
  fin_cases i <;>
    simp [h0, h1, h2] <;>
    ring

/-- **Equivalence between the componentwise SIDHER trajectory predicate `(14)` and the generic
epidemic system `(1)`** (`Papers.arxiv_2211_11258.IsSystemTrajectoryOn`). -/
theorem isSidherTrajectoryOn_iff_isSystemTrajectoryOn (p : SidherParams)
    (u : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ → EuclideanSpace ℝ (Fin 6))
    (y : ℝ → EuclideanSpace ℝ (Fin 10)) (t₀ t₁ : ℝ) :
    IsSidherTrajectoryOn p u x y t₀ t₁ ↔
      IsSystemTrajectoryOn (sidherA p) (sidherG p) (sidherC p) sidherH sidherNonlin rfl
        u x y t₀ t₁ := by
  rw [isSidherTrajectoryOn_iff, isSystemTrajectoryOn_iff]
  simp_rw [sidher_vector_form_eq]

end ModelAndVectorForm

/-! ### 3. Conservation `(15)`, Forward Invariance, and Global Well-Posedness -/

section InvarianceAndWellPosedness

/-- **Total-population conservation identity `(15)`**: the coordinate sum of `sidherRHS p x u`
vanishes identically for all parameters, states, and controls. -/
theorem sidherRHS_sum_eq_zero (p : SidherParams) (x : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) :
    ∑ i, sidherRHS p x u i = 0 := by
  rw [Fin.sum_univ_six]
  simp only [sidherRHS_apply_zero, sidherRHS_apply_one, sidherRHS_apply_two,
    sidherRHS_apply_three, sidherRHS_apply_four, sidherRHS_apply_five]
  ring

/-- Inward-pointing boundary condition on the entire nonnegative orthant `ODE.nonnegOrthant (Fin 6)`
for admissible `p` and `u ∈ sidherControlBox`. -/
private theorem sidherRHS_inward_nonneg {p : SidherParams} (hp : p.IsAdmissible)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ sidherControlBox)
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.nonnegOrthant (Fin 6))
    {i : Fin 6} (hxi : x i = 0) :
    0 ≤ sidherRHS p x u i := by
  rw [SidherParams.isAdmissible_iff] at hp
  rw [mem_sidherControlBox_iff] at hu
  rw [ODE.mem_nonnegOrthant_iff] at hx
  obtain ⟨_, hγ, hρ, hσ, hξ, hlam, hφ, hτ, hν⟩ := hp
  have hu0 : 0 ≤ u 0 ∧ u 0 ≤ 1 := hu 0
  have hu1 : 0 ≤ u 1 ∧ u 1 ≤ 1 := hu 1
  have hu2 : 0 ≤ u 2 ∧ u 2 ≤ 1 := hu 2
  have hu3 : 0 ≤ u 3 ∧ u 3 ≤ 1 := hu 3
  fin_cases i
  · dsimp only [Fin.reduceFinMk, Fin.isValue] at hxi ⊢
    rw [sidherRHS_apply_zero, hxi]
    have hlam_nonneg : 0 ≤ p.lam * x 5 := mul_nonneg hlam.1 (hx 5)
    linarith
  · dsimp only [Fin.reduceFinMk, Fin.isValue] at hxi ⊢
    rw [sidherRHS_apply_one, hxi]
    norm_num
  · dsimp only [Fin.reduceFinMk, Fin.isValue] at hxi ⊢
    rw [sidherRHS_apply_two, hxi]
    have hτ_nonneg : 0 ≤ p.τ * x 1 * u 2 := mul_nonneg (mul_nonneg hτ.1 (hx 1)) hu2.1
    linarith
  · dsimp only [Fin.reduceFinMk, Fin.isValue] at hxi ⊢
    rw [sidherRHS_apply_three, hxi]
    have hφ_nonneg : 0 ≤ p.φ * x 2 := mul_nonneg hφ.1 (hx 2)
    linarith
  · dsimp only [Fin.reduceFinMk, Fin.isValue] at hxi ⊢
    rw [sidherRHS_apply_four]
    exact mul_nonneg (mul_nonneg hξ.1 (hx 3)) (sub_nonneg.mpr hu1.2)
  · dsimp only [Fin.reduceFinMk, Fin.isValue] at hxi ⊢
    rw [sidherRHS_apply_five, hxi]
    have h1 : 0 ≤ p.γ * x 1 := mul_nonneg hγ.1 (hx 1)
    have h2 : 0 ≤ p.ρ * x 2 := mul_nonneg hρ.1 (hx 2)
    have h3 : 0 ≤ p.ν * x 0 * u 3 := mul_nonneg (mul_nonneg hν.1 (hx 0)) hu3.1
    have h4 : 0 ≤ p.σ * x 3 * u 1 := mul_nonneg (mul_nonneg hσ.1 (hx 3)) hu1.1
    linarith

/-- **Inward-pointing boundary condition** on the zero faces of `ODE.boxCube (Fin 6) 0 1` for
admissible SIDHER parameters and controls in `sidherControlBox`. -/
theorem sidherRHS_inward {p : SidherParams} (hp : p.IsAdmissible)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ sidherControlBox)
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.boxCube (Fin 6) 0 1)
    {i : Fin 6} (hxi : x i = 0) :
    0 ≤ sidherRHS p x u i := by
  rw [ODE.mem_boxCube_iff] at hx
  exact sidherRHS_inward_nonneg hp hu (ODE.mem_nonnegOrthant_iff.mpr fun j ↦ (hx j).1) hxi

/-- Quadratic bound on `sidherNonlin` over symmetric hypercubes `ODE.boxCube (Fin 3) (-R) R`. -/
private theorem norm_sidherNonlin_sub_le_radius {R : ℝ} (hR : 0 ≤ R)
    {z zHat : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ ODE.boxCube (Fin 3) (-R) R) (hzHat : zHat ∈ ODE.boxCube (Fin 3) (-R) R)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ sidherControlBox) :
    ‖sidherNonlin z u - sidherNonlin zHat u‖ ≤ Real.sqrt (4 * R ^ 2 + 1) * ‖z - zHat‖ := by
  rw [ODE.mem_boxCube_iff] at hz hzHat
  rw [mem_sidherControlBox_iff] at hu
  have hsq : ‖sidherNonlin z u - sidherNonlin zHat u‖ ^ 2 ≤
      (Real.sqrt (4 * R ^ 2 + 1) * ‖z - zHat‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, sidherNonlin_apply_zero, sidherNonlin_apply_one,
      sidherNonlin_apply_two, sidherNonlin_apply_three, sidherNonlin_apply_four]
    have hz1sq : z 1 ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr ((abs_le.mpr (hz 1)).trans_eq (abs_of_nonneg hR).symm)
    have hzHat0sq : zHat 0 ^ 2 ≤ R ^ 2 :=
      sq_le_sq.mpr ((abs_le.mpr (hzHat 0)).trans_eq (abs_of_nonneg hR).symm)
    have hu0sq : u 0 ^ 2 ≤ 1 := by nlinarith [hu 0]
    have hu1sq : u 1 ^ 2 ≤ 1 := by nlinarith [hu 1]
    have hu2sq : u 2 ^ 2 ≤ 1 := by nlinarith [hu 2]
    have hu3sq : u 3 ^ 2 ≤ 1 := by nlinarith [hu 3]
    have hprod : (z 0 * z 1 - zHat 0 * zHat 1) ^ 2 ≤
        2 * R ^ 2 * ((z 0 - zHat 0) ^ 2 + (z 1 - zHat 1) ^ 2) := by
      have hid : z 0 * z 1 - zHat 0 * zHat 1 =
          z 1 * (z 0 - zHat 0) + zHat 0 * (z 1 - zHat 1) := by ring
      rw [hid]
      have h2ab : (z 1 * (z 0 - zHat 0) + zHat 0 * (z 1 - zHat 1)) ^ 2 ≤
          2 * (z 1 ^ 2 * (z 0 - zHat 0) ^ 2 + zHat 0 ^ 2 * (z 1 - zHat 1) ^ 2) := by
        nlinarith [sq_nonneg (z 1 * (z 0 - zHat 0) - zHat 0 * (z 1 - zHat 1))]
      nlinarith [sq_nonneg (z 0 - zHat 0), sq_nonneg (z 1 - zHat 1)]
    have hprod_u : (z 0 * z 1 * u 0 - zHat 0 * zHat 1 * u 0) ^ 2 ≤
        2 * R ^ 2 * ((z 0 - zHat 0) ^ 2 + (z 1 - zHat 1) ^ 2) := by
      have hid : (z 0 * z 1 * u 0 - zHat 0 * zHat 1 * u 0) ^ 2 =
          u 0 ^ 2 * (z 0 * z 1 - zHat 0 * zHat 1) ^ 2 := by ring
      rw [hid]
      exact (mul_le_of_le_one_left (sq_nonneg _) hu0sq).trans hprod
    have h2 : (z 2 * u 1 - zHat 2 * u 1) ^ 2 ≤ (z 2 - zHat 2) ^ 2 := by
      rw [← sub_mul, mul_pow, mul_comm]
      exact mul_le_of_le_one_left (sq_nonneg _) hu1sq
    have h3 : (z 1 * u 2 - zHat 1 * u 2) ^ 2 ≤ (z 1 - zHat 1) ^ 2 := by
      rw [← sub_mul, mul_pow, mul_comm]
      exact mul_le_of_le_one_left (sq_nonneg _) hu2sq
    have h4 : (z 0 * u 3 - zHat 0 * u 3) ^ 2 ≤ (z 0 - zHat 0) ^ 2 := by
      rw [← sub_mul, mul_pow, mul_comm]
      exact mul_le_of_le_one_left (sq_nonneg _) hu3sq
    nlinarith [sq_nonneg (z 0 - zHat 0), sq_nonneg (z 1 - zHat 1), sq_nonneg (z 2 - zHat 2),
      sq_nonneg R]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- `sidherH.toEuclideanLin` is `1`-Lipschitz. -/
private theorem norm_sidherH_toEuclideanLin_le (x : EuclideanSpace ℝ (Fin 6)) :
    ‖sidherH.toEuclideanLin x‖ ≤ ‖x‖ := by
  obtain ⟨h0, h1, h2⟩ := sidherH_toEuclideanLin_coords x
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_six, h0, h1, h2]
  nlinarith [sq_nonneg (x 2), sq_nonneg (x 4), sq_nonneg (x 5)]

private theorem sidherH_mapsTo_boxCube (l u : ℝ) :
    MapsTo sidherH.toEuclideanLin (ODE.boxCube (Fin 6) l u) (ODE.boxCube (Fin 3) l u) := by
  intro x hx
  rw [ODE.mem_boxCube_iff] at hx ⊢
  obtain ⟨h0, h1, h2⟩ := sidherH_toEuclideanLin_coords x
  intro i
  fin_cases i
  · simpa [h0] using hx 0
  · simpa [h1] using hx 1
  · simpa [h2] using hx 3

/-- Lipschitz bound for `sidherRHS p · u` on any symmetric hypercube `ODE.boxCube (Fin 6) (-R) R`
with `0 ≤ R`, uniformly over `u ∈ sidherControlBox`. -/
private theorem lipschitzOnWith_sidherRHS_radius (p : SidherParams) {R : ℝ} (hR : 0 ≤ R)
    {u : EuclideanSpace ℝ (Fin 4)} (hu : u ∈ sidherControlBox) :
    LipschitzOnWith
      (sigmaMax (sidherA p) + sigmaMax (sidherG p) * Real.sqrt (4 * R ^ 2 + 1)).toNNReal
      (fun x ↦ sidherRHS p x u) (ODE.boxCube (Fin 6) (-R) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← sidher_vector_form_eq p x u, ← sidher_vector_form_eq p y u]
  have hlin : (sidherA p).toEuclideanLin x +
        (sidherG p).toEuclideanLin (sidherNonlin (sidherH.toEuclideanLin x) u) -
      ((sidherA p).toEuclideanLin y +
        (sidherG p).toEuclideanLin (sidherNonlin (sidherH.toEuclideanLin y) u)) =
      (sidherA p).toEuclideanLin (x - y) +
        (sidherG p).toEuclideanLin
          (sidherNonlin (sidherH.toEuclideanLin x) u -
            sidherNonlin (sidherH.toEuclideanLin y) u) := by
    simp only [map_sub]; abel
  rw [hlin]
  have hA : ‖(sidherA p).toEuclideanLin (x - y)‖ ≤ sigmaMax (sidherA p) * ‖x - y‖ :=
    norm_toEuclideanLin_le_sigmaMax_mul _ _
  have hG : ‖(sidherG p).toEuclideanLin
      (sidherNonlin (sidherH.toEuclideanLin x) u -
        sidherNonlin (sidherH.toEuclideanLin y) u)‖ ≤
      sigmaMax (sidherG p) * ‖sidherNonlin (sidherH.toEuclideanLin x) u -
        sidherNonlin (sidherH.toEuclideanLin y) u‖ :=
    norm_toEuclideanLin_le_sigmaMax_mul _ _
  have hN := norm_sidherNonlin_sub_le_radius hR
    (sidherH_mapsTo_boxCube (-R) R hx) (sidherH_mapsTo_boxCube (-R) R hy) hu
  have hH : ‖sidherH.toEuclideanLin x - sidherH.toEuclideanLin y‖ ≤ ‖x - y‖ := by
    rw [← map_sub]
    exact norm_sidherH_toEuclideanLin_le (x - y)
  have hsum : ‖(sidherA p).toEuclideanLin (x - y) +
      (sidherG p).toEuclideanLin
        (sidherNonlin (sidherH.toEuclideanLin x) u -
          sidherNonlin (sidherH.toEuclideanLin y) u)‖ ≤
      (sigmaMax (sidherA p) + sigmaMax (sidherG p) * Real.sqrt (4 * R ^ 2 + 1)) * ‖x - y‖ := by
    calc ‖(sidherA p).toEuclideanLin (x - y) +
          (sidherG p).toEuclideanLin
            (sidherNonlin (sidherH.toEuclideanLin x) u -
              sidherNonlin (sidherH.toEuclideanLin y) u)‖
      _ ≤ ‖(sidherA p).toEuclideanLin (x - y)‖ +
          ‖(sidherG p).toEuclideanLin
            (sidherNonlin (sidherH.toEuclideanLin x) u -
              sidherNonlin (sidherH.toEuclideanLin y) u)‖ := norm_add_le _ _
      _ ≤ sigmaMax (sidherA p) * ‖x - y‖ +
          sigmaMax (sidherG p) * (Real.sqrt (4 * R ^ 2 + 1) * ‖sidherH.toEuclideanLin x -
            sidherH.toEuclideanLin y‖) :=
          add_le_add hA (hG.trans (mul_le_mul_of_nonneg_left hN (sigmaMax_nonneg _)))
      _ ≤ sigmaMax (sidherA p) * ‖x - y‖ +
          sigmaMax (sidherG p) * (Real.sqrt (4 * R ^ 2 + 1) * ‖x - y‖) := by
          gcongr
          exact sigmaMax_nonneg _
      _ = (sigmaMax (sidherA p) + sigmaMax (sidherG p) * Real.sqrt (4 * R ^ 2 + 1)) *
          ‖x - y‖ := by ring
  exact hsum.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

/-- Explicit uniform Lipschitz constant on `ODE.boxCube (Fin 6) 0 1` for `sidherRHS p · u` over
`u ∈ sidherControlBox`. -/
noncomputable def sidherBoxLipschitz (p : SidherParams) : ℝ≥0 :=
  (sigmaMax (sidherA p) + 3 * sigmaMax (sidherG p)).toNNReal

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherBoxLipschitz`. -/
theorem sidherBoxLipschitz_def (p : SidherParams) :
    sidherBoxLipschitz p = (sigmaMax (sidherA p) + 3 * sigmaMax (sidherG p)).toNNReal := by rfl

/-- **Uniform Lipschitz bound on `ODE.boxCube (Fin 6) 0 1`**: for every control
`u ∈ sidherControlBox`, `x ↦ sidherRHS p x u` is `sidherBoxLipschitz p`-Lipschitz on
`ODE.boxCube (Fin 6) 0 1`. -/
theorem lipschitzOnWith_sidherRHS_boxCube (p : SidherParams) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ sidherControlBox) :
    LipschitzOnWith (sidherBoxLipschitz p) (fun x ↦ sidherRHS p x u) (ODE.boxCube (Fin 6) 0 1) := by
  have hsub : ODE.boxCube (Fin 6) 0 1 ⊆ ODE.boxCube (Fin 6) (-1) 1 := by
    intro x hx
    rw [ODE.mem_boxCube_iff] at hx ⊢
    intro i
    exact ⟨by linarith [(hx i).1], (hx i).2⟩
  have hlip := (lipschitzOnWith_sidherRHS_radius p zero_le_one hu).mono hsub
  have hle : (sigmaMax (sidherA p) + sigmaMax (sidherG p) * Real.sqrt (4 * 1 ^ 2 + 1)).toNNReal ≤
      sidherBoxLipschitz p := by
    rw [sidherBoxLipschitz_def]
    refine Real.toNNReal_le_toNNReal ?_
    have hsqrt : Real.sqrt (4 * (1 : ℝ) ^ 2 + 1) ≤ 3 := by
      rw [show (4 * (1 : ℝ) ^ 2 + 1 : ℝ) = 5 by norm_num]
      exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    nlinarith [sigmaMax_nonneg (sidherG p)]
  exact hlip.weaken hle

/-- **Forward invariance of the SIDHER state simplex**: every SIDHER trajectory starting in
`sidherStateDomain` with controls in `sidherControlBox` remains in `sidherStateDomain` for all
`t ∈ Icc t₀ t₁`. -/
theorem sidher_mem_massSimplex {p : SidherParams} (hp : p.IsAdmissible)
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {y : ℝ → EuclideanSpace ℝ (Fin 10)} {t₀ t₁ : ℝ}
    (htraj : IsSidherTrajectoryOn p u x y t₀ t₁)
    (hx₀ : x t₀ ∈ sidherStateDomain)
    (hu : ∀ t ∈ Icc t₀ t₁, u t ∈ sidherControlBox) :
    ∀ t ∈ Icc t₀ t₁, x t ∈ sidherStateDomain := by
  rcases lt_trichotomy t₀ t₁ with ht₀₁ | rfl | ht₁₀
  · rw [isSidherTrajectoryOn_iff] at htraj
    rcases htraj with ⟨hx_cont, hx_deriv, _⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
    let R : ℝ := max C 1
    have hR_ge1 : 1 ≤ R := le_max_right C 1
    have hR_nonneg : 0 ≤ R := zero_le_one.trans hR_ge1
    have hR : -R ≤ R := by linarith
    let vClamp : ℝ → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
      fun t z ↦ sidherRHS p (ODE.clampCube hR z) (u t)
    let Lnn : ℝ≥0 :=
      (sigmaMax (sidherA p) + sigmaMax (sidherG p) * Real.sqrt (4 * R ^ 2 + 1)).toNNReal
    let L : ℝ := (Lnn : ℝ)
    have hx_box : ∀ t ∈ Icc t₀ t₁, x t ∈ ODE.boxCube (Fin 6) (-R) R := by
      intro t ht
      rw [ODE.mem_boxCube_iff]
      intro i
      have hi : |x t i| ≤ R := by
        have hpi : ‖x t i‖ ≤ ‖x t‖ := PiLp.norm_apply_le (x t) i
        rw [Real.norm_eq_abs] at hpi
        exact hpi.trans ((hC t ht).trans (le_max_left C 1))
      exact abs_le.mp hi
    have hx_deriv_clamp : ∀ t ∈ Ioo t₀ t₁, HasDerivAt x (vClamp t (x t)) t := by
      intro t ht
      have hsub : t ∈ Icc t₀ t₁ := Ioo_subset_Icc_self ht
      have hd := (hx_deriv t hsub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      dsimp only [vClamp]
      rwa [ODE.clampCube_eq_self hR (hx_box t hsub)]
    have hv_lip : ∀ t ∈ Ioo t₀ t₁, ∀ z₁ z₂, ‖vClamp t z₁ - vClamp t z₂‖ ≤ L * ‖z₁ - z₂‖ := by
      intro t ht z₁ z₂
      have hlip := lipschitzOnWith_sidherRHS_radius p hR_nonneg (hu t (Ioo_subset_Icc_self ht))
      have h1 := hlip.norm_sub_le (ODE.clampCube_mem_boxCube hR z₁)
        (ODE.clampCube_mem_boxCube hR z₂)
      have h2 : ‖ODE.clampCube hR z₁ - ODE.clampCube hR z₂‖ ≤ ‖z₁ - z₂‖ := by
        simpa only [NNReal.coe_one, one_mul] using
          (ODE.lipschitzWith_one_clampCube hR).norm_sub_le z₁ z₂
      exact h1.trans (mul_le_mul_of_nonneg_left h2 Lnn.2)
    have hv_inward : ∀ t ∈ Ioo t₀ t₁, ∀ z ∈ ODE.nonnegOrthant (Fin 6), ∀ i,
        z i = 0 → 0 ≤ vClamp t z i := by
      intro t ht z hz i hzi
      dsimp only [vClamp]
      have hz_clamp_nonneg : ODE.clampCube hR z ∈ ODE.nonnegOrthant (Fin 6) := by
        rw [ODE.mem_nonnegOrthant_iff] at hz ⊢
        intro j
        rw [ODE.clampCube_apply]
        change 0 ≤ max (-R) (min R (z j))
        exact le_max_of_le_right (le_min hR_nonneg (hz j))
      have hzi_clamp : ODE.clampCube hR z i = 0 := by
        rw [ODE.clampCube_apply, hzi, Set.projIcc_of_mem hR ⟨by linarith, hR_nonneg⟩]
      exact sidherRHS_inward_nonneg hp (hu t (Ioo_subset_Icc_self ht)) hz_clamp_nonneg hzi_clamp
    rw [sidherStateDomain_def] at hx₀ ⊢
    exact ODE.mem_massSimplex_of_inward_conservative hx_cont hx_deriv_clamp hx₀ hv_lip
      (fun _ _ z ↦ sidherRHS_sum_eq_zero p _ _) hv_inward
  · intro t ht
    have hteq : t = t₀ := le_antisymm ht.2 ht.1
    simpa only [hteq] using hx₀
  · intro t ht
    exact absurd (ht.1.trans ht.2) (not_le_of_gt ht₁₀)

/-- **Equation `(15)`**: along any SIDHER trajectory starting in
`sidherStateDomain` with controls in `sidherControlBox`, total population `∑ i, x t i = 1` is
conserved and every compartment stays in `[0, 1]`. -/
theorem sidher_total_population_eq_one {p : SidherParams} (hp : p.IsAdmissible)
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {y : ℝ → EuclideanSpace ℝ (Fin 10)} {t₀ t₁ : ℝ}
    (htraj : IsSidherTrajectoryOn p u x y t₀ t₁)
    (hx₀ : x t₀ ∈ sidherStateDomain)
    (hu : ∀ t ∈ Icc t₀ t₁, u t ∈ sidherControlBox) :
    ∀ t ∈ Icc t₀ t₁, ∑ i, x t i = 1 ∧ ∀ i, x t i ∈ Icc 0 1 := by
  intro t ht
  have hx := sidher_mem_massSimplex hp htraj hx₀ hu t ht
  have hx_box := sidherStateDomain_subset_sidherStateBox hx
  rw [mem_sidherStateDomain_iff] at hx
  rw [mem_sidherStateBox_iff] at hx_box
  exact ⟨hx.2, fun i ↦ hx_box i⟩

/-- Continuity of `sidherRHS p z` with respect to the control input `u`. -/
private theorem continuous_sidherRHS_control (p : SidherParams) (z : EuclideanSpace ℝ (Fin 6)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin 4) ↦ sidherRHS p z u) := by
  have hpi : Continuous (fun u : EuclideanSpace ℝ (Fin 4) ↦
      ![p.lam * z 5 - p.β * z 0 * z 1 * (1 - u 0) - p.ν * z 0 * u 3,
        -p.γ * z 1 + p.β * z 0 * z 1 * (1 - u 0) - p.τ * z 1 * u 2,
        -(p.ρ + p.φ) * z 2 + p.τ * z 1 * u 2,
        -p.ξ * z 3 * (1 - u 1) + p.φ * z 2 - p.σ * z 3 * u 1,
        p.ξ * z 3 * (1 - u 1),
        -p.lam * z 5 + p.γ * z 1 + p.ρ * z 2 + p.ν * z 0 * u 3 + p.σ * z 3 * u 1]) := by
    rw [continuous_pi_iff]
    have hproj (i : Fin 4) : Continuous (fun u : EuclideanSpace ℝ (Fin 4) ↦ u i) :=
      (EuclideanSpace.proj i).continuous
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 6 ↦ ℝ)).symm.continuous.comp hpi

/-- **Global existence and uniqueness of SIDHER trajectories on `[t₀, t₁]`**: for any `t₀ ≤ t₁`,
admissible parameters `p`, continuous control `u` into `sidherControlBox`, and initial state
`x₀ ∈ sidherStateDomain`, there exists a unique SIDHER trajectory `(x, y)` on `[t₀, t₁]` with
`x t₀ = x₀`, and it remains in `sidherStateDomain` for all `t ∈ [t₀, t₁]`. -/
theorem existsUnique_sidher_sol_on_Icc {p : SidherParams} (hp : p.IsAdmissible)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu_cont : ContinuousOn u (Icc t₀ t₁))
    (hu_mem : ∀ t ∈ Icc t₀ t₁, u t ∈ sidherControlBox)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : x₀ ∈ sidherStateDomain) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6), ∃ y : ℝ → EuclideanSpace ℝ (Fin 10),
      x t₀ = x₀ ∧ IsSidherTrajectoryOn p u x y t₀ t₁ ∧
      (∀ t ∈ Icc t₀ t₁, x t ∈ sidherStateDomain) ∧
      ∀ x' y', IsSidherTrajectoryOn p u x' y' t₀ t₁ → x' t₀ = x₀ →
        EqOn x' x (Icc t₀ t₁) ∧ EqOn y' y (Icc t₀ t₁) := by
  rw [sidherStateDomain_def] at hx₀
  obtain ⟨x, hx_cont, hx_init, hx_simplex, hx_dIcc, -, hx_uniq⟩ :=
    ODE.existsUnique_simplex_sol_on_Icc (v := fun t z ↦ sidherRHS p z (u t)) ht zero_le_one
      (L := sidherBoxLipschitz p) hx₀
      (fun z _ ↦ (continuous_sidherRHS_control p z).continuousOn.comp hu_cont (mapsTo_univ _ _))
      (fun t ht_mem ↦ lipschitzOnWith_sidherRHS_boxCube p (hu_mem t ht_mem))
      (fun _ _ z _ ↦ sidherRHS_sum_eq_zero p z _)
      (fun t ht_mem z hz i hzi ↦ sidherRHS_inward hp (hu_mem t ht_mem) hz hzi)
  let y : ℝ → EuclideanSpace ℝ (Fin 10) := fun t ↦ (sidherC p).toEuclideanLin (x t)
  have htraj : IsSidherTrajectoryOn p u x y t₀ t₁ :=
    isSidherTrajectoryOn_iff.mpr ⟨hx_cont, hx_dIcc, fun _ _ ↦ rfl⟩
  refine ⟨x, y, hx_init, htraj, ?_, fun x' y' htraj' hx'_init ↦ ?_⟩
  · simpa only [sidherStateDomain_def] using hx_simplex
  · have hx'_simplex := sidher_mem_massSimplex hp htraj'
      (by rwa [hx'_init, sidherStateDomain_def]) hu_mem
    have htraj'_exp := isSidherTrajectoryOn_iff.mp htraj'
    have hx'_eq : EqOn x' x (Icc t₀ t₁) := hx_uniq x' htraj'_exp.1 hx'_init
      (fun t ht_mem ↦ ODE.massSimplex_subset_boxCube (Fin 6) 1
        (by simpa only [sidherStateDomain_def] using hx'_simplex t (Ioo_subset_Icc_self ht_mem)))
      (fun t ht_mem ↦ (htraj'_exp.2.1 t (Ioo_subset_Icc_self ht_mem)).hasDerivAt
        (Icc_mem_nhds ht_mem.1 ht_mem.2))
    refine ⟨hx'_eq, fun t ht_mem ↦ ?_⟩
    rw [htraj'_exp.2.2 t ht_mem, hx'_eq ht_mem]

end InvarianceAndWellPosedness

/-! ### 4. Jacobian and Output-Variable Lipschitz Bound -/

section JacobianLipschitz

/-- Jacobian matrix `∂(sidherNonlin z u)/∂z : Matrix (Fin 5) (Fin 3) ℝ`. -/
def sidherJacobian (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![
    ![z 1, z 0, 0],
    ![z 1 * u 0, z 0 * u 0, 0],
    ![0, 0, u 1],
    ![0, u 2, 0],
    ![u 3, 0, 0]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sidherJacobian`. -/
theorem sidherJacobian_def (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    sidherJacobian z u = Matrix.of ![
      ![z 1, z 0, 0],
      ![z 1 * u 0, z 0 * u 0, 0],
      ![0, 0, u 1],
      ![0, u 2, 0],
      ![u 3, 0, 0]
    ] := by rfl

@[simp, grind =]
theorem sidherJacobian_apply (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4))
    (i : Fin 5) (j : Fin 3) :
    sidherJacobian z u i j =
      (![
        ![z 1, z 0, 0],
        ![z 1 * u 0, z 0 * u 0, 0],
        ![0, 0, u 1],
        ![0, u 2, 0],
        ![u 3, 0, 0]
      ] : Fin 5 → Fin 3 → ℝ) i j := by rfl

private theorem sidherJacobian_mulVec_coords (z : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    (sidherJacobian z u *ᵥ v.ofLp) 0 = z 1 * v 0 + z 0 * v 1 ∧
      (sidherJacobian z u *ᵥ v.ofLp) 1 = z 1 * u 0 * v 0 + z 0 * u 0 * v 1 ∧
      (sidherJacobian z u *ᵥ v.ofLp) 2 = u 1 * v 2 ∧
      (sidherJacobian z u *ᵥ v.ofLp) 3 = u 2 * v 1 ∧
      (sidherJacobian z u *ᵥ v.ofLp) 4 = u 3 * v 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Fréchet derivative of `w ↦ sidherNonlin w u` at `z` equals
`(sidherJacobian z u).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_sidherNonlin (z : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun w ↦ sidherNonlin w u)
      (sidherJacobian z u).toEuclideanLin.toContinuousLinearMap z := by
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt
  have hp2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt
  let L : Fin 5 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ![
    z 0 • EuclideanSpace.proj 1 + z 1 • EuclideanSpace.proj 0,
    u 0 • (z 0 • EuclideanSpace.proj 1 + z 1 • EuclideanSpace.proj 0),
    u 1 • EuclideanSpace.proj 2,
    u 2 • EuclideanSpace.proj 1,
    u 3 • EuclideanSpace.proj 0
  ]
  have hpi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ (sidherNonlin w u).ofLp)
      (ContinuousLinearMap.pi L) z := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · simpa [L, sidherNonlin_apply_zero] using hp0.fun_mul hp1
    · simpa [L, sidherNonlin_apply_one] using (hp0.fun_mul hp1).mul_const (u 0)
    · simpa [L, sidherNonlin_apply_two] using hp2.mul_const (u 1)
    · simpa [L, sidherNonlin_apply_three] using hp1.mul_const (u 2)
    · simpa [L, sidherNonlin_apply_four] using hp0.mul_const (u 3)
  have hcomp :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm.hasFDerivAt.comp z hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := sidherJacobian_mulVec_coords z u v
  change L i v = (sidherJacobian z u *ᵥ v.ofLp) i
  fin_cases i
  · simp [L, hr0, smul_eq_mul]; ring
  · simp [L, hr1, smul_eq_mul]; ring
  · simp [L, hr2, smul_eq_mul]
  · simp [L, hr3, smul_eq_mul]
  · simp [L, hr4, smul_eq_mul]

/-- Sharp singular-value bound `σ_max (sidherJacobian z u) ≤ √5` for `z ∈ [0, 1]^3` and
`u ∈ [0, 1]^4`. -/
theorem sigmaMax_sidherJacobian_le_sqrt_five {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ ODE.boxCube (Fin 3) 0 1) {u : EuclideanSpace ℝ (Fin 4)}
    (hu : u ∈ sidherControlBox) :
    sigmaMax (sidherJacobian z u) ≤ Real.sqrt 5 := by
  rw [sigmaMax_eq_opNorm, ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg 5)]
  intro v
  rw [ODE.mem_boxCube_iff] at hz
  rw [mem_sidherControlBox_iff] at hu
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := sidherJacobian_mulVec_coords z u v
  have hsq : ‖(sidherJacobian z u).toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt 5 * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five, Fin.sum_univ_three]
    change (sidherJacobian z u *ᵥ v.ofLp) 0 ^ 2 + (sidherJacobian z u *ᵥ v.ofLp) 1 ^ 2 +
        (sidherJacobian z u *ᵥ v.ofLp) 2 ^ 2 + (sidherJacobian z u *ᵥ v.ofLp) 3 ^ 2 +
        (sidherJacobian z u *ᵥ v.ofLp) 4 ^ 2 ≤
      5 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)
    rw [hr0, hr1, hr2, hr3, hr4]
    have hz0 : z 0 ^ 2 ≤ 1 := by nlinarith [hz 0]
    have hz1 : z 1 ^ 2 ≤ 1 := by nlinarith [hz 1]
    have hu0 : u 0 ^ 2 ≤ 1 := by nlinarith [hu 0]
    have hu1 : u 1 ^ 2 ≤ 1 := by nlinarith [hu 1]
    have hu2 : u 2 ^ 2 ≤ 1 := by nlinarith [hu 2]
    have hu3 : u 3 ^ 2 ≤ 1 := by nlinarith [hu 3]
    have hlin : (z 1 * v 0 + z 0 * v 1) ^ 2 ≤ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
      have h1 : (z 1 * v 0 + z 0 * v 1) ^ 2 ≤ 2 * (z 1 ^ 2 * v 0 ^ 2 + z 0 ^ 2 * v 1 ^ 2) := by
        nlinarith [sq_nonneg (z 1 * v 0 - z 0 * v 1)]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hlin_u : (z 1 * u 0 * v 0 + z 0 * u 0 * v 1) ^ 2 ≤ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
      have hid : (z 1 * u 0 * v 0 + z 0 * u 0 * v 1) ^ 2 =
          u 0 ^ 2 * (z 1 * v 0 + z 0 * v 1) ^ 2 := by ring
      rw [hid]
      exact (mul_le_of_le_one_left (sq_nonneg _) hu0).trans hlin
    have h2 : (u 1 * v 2) ^ 2 ≤ v 2 ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hu1
    have h3 : (u 2 * v 1) ^ 2 ≤ v 1 ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hu2
    have h4 : (u 3 * v 0) ^ 2 ≤ v 0 ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hu3
    linarith [sq_nonneg (v 2)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Exact Jacobian Lipschitz constant `(3)` for `sidherNonlin`
on `ODE.boxCube (Fin 6) 0 1 × sidherControlBox`: `jacobianLipschitzConst = √5`. -/
theorem jacobianLipschitzConst_sidherNonlin_eq :
    jacobianLipschitzConst sidherH sidherJacobian (ODE.boxCube (Fin 6) 0 1) sidherControlBox =
      Real.sqrt 5 := by
  rw [jacobianLipschitzConst_def]
  let x₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1, 1, 0, 0, 0, 0]
  let u₀ : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 1, 1, 1]
  have hx₀ : x₀ ∈ ODE.boxCube (Fin 6) 0 1 := by
    rw [ODE.mem_boxCube_iff]
    intro i; fin_cases i <;> simp [x₀]
  have hu₀ : u₀ ∈ sidherControlBox := by
    rw [mem_sidherControlBox_iff]
    intro i; fin_cases i <;> simp [u₀]
  have hne : {c : ℝ | ∃ x ∈ ODE.boxCube (Fin 6) 0 1, ∃ u ∈ sidherControlBox,
      c = sigmaMax (sidherJacobian (sidherH.toEuclideanLin x) u)}.Nonempty :=
    ⟨_, ⟨x₀, hx₀, u₀, hu₀, rfl⟩⟩
  have hle : ∀ c ∈ {c : ℝ | ∃ x ∈ ODE.boxCube (Fin 6) 0 1, ∃ u ∈ sidherControlBox,
      c = sigmaMax (sidherJacobian (sidherH.toEuclideanLin x) u)}, c ≤ Real.sqrt 5 := by
    rintro c ⟨x, hx, u, hu, rfl⟩
    exact sigmaMax_sidherJacobian_le_sqrt_five (sidherH_mapsTo_boxCube 0 1 hx) hu
  have hge : Real.sqrt 5 ≤ sigmaMax (sidherJacobian (sidherH.toEuclideanLin x₀) u₀) := by
    let v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    have hv₀_norm : ‖v₀‖ = Real.sqrt 2 := by
      rw [euclideanNorm_eq_sqrt_dotProduct]
      congr 1
      simpa [dotProduct, Fin.sum_univ_three, v₀] using (by norm_num : (1 : ℝ) + 1 = 2)
    have hjv₀_norm : ‖(sidherJacobian (sidherH.toEuclideanLin x₀) u₀).toEuclideanLin v₀‖ =
        Real.sqrt 10 := by
      rw [euclideanNorm_eq_sqrt_dotProduct]
      congr 1
      obtain ⟨h0, h1, _⟩ := sidherH_toEuclideanLin_coords x₀
      obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ :=
        sidherJacobian_mulVec_coords (sidherH.toEuclideanLin x₀) u₀ v₀
      change (sidherJacobian (sidherH.toEuclideanLin x₀) u₀ *ᵥ v₀.ofLp) ⬝ᵥ
        (sidherJacobian (sidherH.toEuclideanLin x₀) u₀ *ᵥ v₀.ofLp) = 10
      rw [dotProduct, Fin.sum_univ_five, hr0, hr1, hr2, hr3, hr4, h0, h1]
      norm_num [x₀, u₀, v₀]
    have hmul := norm_toEuclideanLin_le_sigmaMax_mul
      (sidherJacobian (sidherH.toEuclideanLin x₀) u₀) v₀
    rw [hv₀_norm, hjv₀_norm] at hmul
    have hsq10 : Real.sqrt 10 = Real.sqrt 5 * Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    rw [hsq10] at hmul
    exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr (by norm_num))
  exact le_antisymm (csSup_le hne hle)
    (hge.trans (le_csSup ⟨Real.sqrt 5, hle⟩ ⟨x₀, hx₀, u₀, hu₀, rfl⟩))

/-- Sharp output-variable Lipschitz certification `(2)` with constant `√5`. -/
theorem isOutputLipschitzOn_sidherNonlin_sqrt_five :
    IsOutputLipschitzOn sidherH sidherNonlin (ODE.boxCube (Fin 6) 0 1) sidherControlBox
      (Real.sqrt 5) :=
  isOutputLipschitzOn_of_sigmaMax_fderiv_le (Real.sqrt_nonneg 5) (ODE.convex_boxCube (Fin 6) 0 1)
    (fun u _ z _ ↦ hasFDerivAt_sidherNonlin z u)
    (fun _ hx _ hu ↦ sigmaMax_sidherJacobian_le_sqrt_five (sidherH_mapsTo_boxCube 0 1 hx) hu)

/-- Output-variable Lipschitz certification `(2)` with explicit integer constant `3`. -/
theorem isOutputLipschitzOn_sidherNonlin :
    IsOutputLipschitzOn sidherH sidherNonlin (ODE.boxCube (Fin 6) 0 1) sidherControlBox 3 := by
  have h5 : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [isOutputLipschitzOn_iff]
  refine ⟨by norm_num, fun x hx xHat hxHat u hu ↦ ?_⟩
  have h := (isOutputLipschitzOn_iff.mp isOutputLipschitzOn_sidherNonlin_sqrt_five).2
    x hx xHat hxHat u hu
  exact h.trans (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))

end JacobianLipschitz

/-! ### 5. Kalman Observability of `(sidherA p, sidherC p)` -/

section Observability

private theorem sidherC_mulVec_eq_zero_iff (p : SidherParams) (v : Fin 6 → ℝ) :
    sidherC p *ᵥ v = 0 ↔
      p.ν * v 0 = 0 ∧ p.τ * v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 0 + v 1 + v 5 = 0 := by
  constructor
  · intro h
    have h0 : p.ν * v 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 0
    have h1 : p.τ * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 1
    have h2 : v 2 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 2
    have h3 : v 3 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 5
    have h4 : v 4 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using congrFun h 8
    have h5 : v 0 + v 1 + v 5 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six, add_assoc] using congrFun h 9
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]

private theorem mulVec_pow_eq_zero_of_eigenvector {m n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin m) (Fin n) ℝ}
    {v : Fin n → ℝ} {c : ℝ} (hAv : A *ᵥ v = c • v) (hCv : C *ᵥ v = 0) (k : ℕ) :
    (C * A ^ k) *ᵥ v = 0 := by
  have hpow : ∀ k : ℕ, A ^ k *ᵥ v = c ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ',
        mul_comm]
  rw [← Matrix.mulVec_mulVec, hpow k, Matrix.mulVec_smul, hCv, smul_zero]

/-- **Kalman observability characterization of the SIDHER linear pair `(A, C)`**:
`(sidherA p, sidherC p)` is observable if and only if `p.ν ≠ 0 ∧ (p.τ ≠ 0 ∨ p.lam ≠ 0)`. -/
theorem isObservable_sidher_iff (p : SidherParams) :
    Matrix.IsObservable (sidherA p) (sidherC p) ↔ p.ν ≠ 0 ∧ (p.τ ≠ 0 ∨ p.lam ≠ 0) := by
  rw [Matrix.isObservable_iff_forall_eq_zero]
  constructor
  · intro hobs
    refine ⟨?_, ?_⟩
    · intro hν
      let v : Fin 6 → ℝ := ![1, 0, 0, 0, 0, -1]
      have hCv : sidherC p *ᵥ v = 0 := (sidherC_mulVec_eq_zero_iff p v).mpr
        ⟨by simp [v, hν], by simp [v], rfl, rfl, rfl, by simp [v]⟩
      have hAv : sidherA p *ᵥ v = (-p.lam) • v := by
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v]
      have hv0 := hobs v (mulVec_pow_eq_zero_of_eigenvector hAv hCv)
      have hv_at_0 := congrFun hv0 0
      simp [v] at hv_at_0
    · by_contra hnot
      push Not at hnot
      obtain ⟨hτ, hlam⟩ := hnot
      let v : Fin 6 → ℝ := ![0, 1, 0, 0, 0, -1]
      have hCv : sidherC p *ᵥ v = 0 := (sidherC_mulVec_eq_zero_iff p v).mpr
        ⟨by simp [v], by simp [v, hτ], rfl, rfl, rfl, by simp [v]⟩
      have hAv : sidherA p *ᵥ v = (-p.γ) • v := by
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v, hlam]
      have hv0 := hobs v (mulVec_pow_eq_zero_of_eigenvector hAv hCv)
      have hv_at_1 := congrFun hv0 1
      simp [v] at hv_at_1
  · rintro ⟨hν, hτ_or_lam⟩ v hk
    have hCv : sidherC p *ᵥ v = 0 := by simpa [Matrix.mul_one] using hk 0
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (sidherC_mulVec_eq_zero_iff p v).mp hCv
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0).resolve_left hν
    have hv15 : v 1 = 0 ∧ v 5 = 0 := by
      rcases hτ_or_lam with hτ | hlam
      · have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_left hτ
        exact ⟨hv1, by linarith⟩
      · have hk1_raw := congrFun (hk 1) 0
        rw [pow_one, ← Matrix.mulVec_mulVec] at hk1_raw
        have hk1 : p.ν * (p.lam * v 5) = 0 := by
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_six] using hk1_raw
        have hv5 : v 5 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hk1).resolve_left hν)).resolve_left hlam
        exact ⟨by linarith, hv5⟩
    ext i
    fin_cases i <;> simp [hv0, hv15.1, h2, h3, h4, hv15.2]

/-- The Table 3 true SIDHER parameters yield an observable linear pair `(A, C)`. -/
theorem isObservable_sidher_trueParams :
    Matrix.IsObservable (sidherA sidherTrueParams) (sidherC sidherTrueParams) := by
  rw [isObservable_sidher_iff]
  simp only [sidherTrueParams]
  norm_num

/-- The Table 3 estimated SIDHER parameters yield an observable linear pair `(A, C)`. -/
theorem isObservable_sidher_estParams :
    Matrix.IsObservable (sidherA sidherEstParams) (sidherC sidherEstParams) := by
  rw [isObservable_sidher_iff]
  simp only [sidherEstParams]
  norm_num

/-- Sharpness: whenever the vaccination rate `p.ν = 0`, the pair `(sidherA p, sidherC p)` is not
Kalman observable. -/
theorem not_isObservable_sidher_of_nu_eq_zero {p : SidherParams} (hν : p.ν = 0) :
    ¬ Matrix.IsObservable (sidherA p) (sidherC p) := by
  rw [isObservable_sidher_iff]
  intro h
  exact h.1 hν

/-- Admissible sharpness witness: setting `ν := 0` in `sidherTrueParams` yields an admissible
SIDHER parameter set whose `(A, C)` pair fails Kalman observability. -/
theorem exists_unobservable_admissible_sidherParams :
    ∃ p : SidherParams, p.IsAdmissible ∧ p.ν = 0 ∧
      ¬ Matrix.IsObservable (sidherA p) (sidherC p) := by
  let p : SidherParams := { sidherTrueParams with ν := 0 }
  have hp_adm : p.IsAdmissible := by
    simp only [SidherParams.isAdmissible_iff, p, sidherTrueParams, mem_Icc]
    norm_num
  exact ⟨p, hp_adm, rfl, not_isObservable_sidher_of_nu_eq_zero rfl⟩

/-- Admissible sharpness witness: setting `τ := 0` and `lam := 0` in `sidherTrueParams` also
yields an admissible SIDHER parameter set whose `(A, C)` pair fails Kalman observability. -/
theorem exists_unobservable_admissible_sidherParams_tau_lam_zero :
    ∃ p : SidherParams, p.IsAdmissible ∧ p.τ = 0 ∧ p.lam = 0 ∧
      ¬ Matrix.IsObservable (sidherA p) (sidherC p) := by
  let p : SidherParams := { sidherTrueParams with τ := 0, lam := 0 }
  have hp_adm : p.IsAdmissible := by
    simp only [SidherParams.isAdmissible_iff, p, sidherTrueParams, mem_Icc]
    norm_num
  exact ⟨p, hp_adm, rfl, rfl, fun h ↦ by
    have hcond := (isObservable_sidher_iff p).mp h
    exact (by simp [p] : ¬ (p.τ ≠ 0 ∨ p.lam ≠ 0)) hcond.2⟩

/-- Local observability bridge for linearizations `x'(t) = (sidherA p) *ᵥ x(t)` with measured
output `y(t) = (sidherC p) x(t)` via
`Papers.arxiv_2211_11258.isLocallyObservable_linear_of_isObservable`. -/
theorem isLocallyObservable_sidher_linear {p : SidherParams}
    (hp : p.ν ≠ 0 ∧ (p.τ ≠ 0 ∨ p.lam ≠ 0))
    (X_dom : Set (EuclideanSpace ℝ (Fin 6)))
    (traj : (ℝ → EuclideanSpace ℝ (Fin 4)) → ℝ → EuclideanSpace ℝ (Fin 6) → ℝ →
      EuclideanSpace ℝ (Fin 6))
    (htraj_ode : ∀ u τ xτ t,
      HasDerivAt (fun s ↦ (traj u τ xτ s).ofLp) ((sidherA p) *ᵥ (traj u τ xτ t).ofLp) t)
    (htraj_at : ∀ u τ xτ, traj u τ xτ τ = xτ) :
    IsLocallyObservable X_dom (fun u τ xτ t ↦ (sidherC p).toEuclideanLin (traj u τ xτ t)) :=
  isLocallyObservable_linear_of_isObservable ((isObservable_sidher_iff p).mpr hp)
    X_dom traj htraj_ode htraj_at

end Observability

/-! ### 6. Remark 2.1: Controlled SIR Model in Generic Form `(1)` -/

section SirEmbedding

/-- Right-hand side of the controlled SIR epidemic model `(S, I, R)` with infection rate `β`,
recovery rate `γ`, and intervention control `u₀`:
`S' = -β S I (1 - u₀)`, `I' = β S I (1 - u₀) - γ I`, `R' = γ I`. -/
def sirRHS (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    -β * x 0 * x 1 * (1 - u 0),
    β * x 0 * x 1 * (1 - u 0) - γ * x 1,
    γ * x 1
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sirRHS`. -/
theorem sirRHS_def (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    sirRHS β γ x u =
      WithLp.toLp 2 ![
        -β * x 0 * x 1 * (1 - u 0),
        β * x 0 * x 1 * (1 - u 0) - γ * x 1,
        γ * x 1
      ] := by rfl

@[simp, grind =]
theorem sirRHS_apply_zero (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) :
    sirRHS β γ x u 0 = -β * x 0 * x 1 * (1 - u 0) := by rfl

@[simp, grind =]
theorem sirRHS_apply_one (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) :
    sirRHS β γ x u 1 = β * x 0 * x 1 * (1 - u 0) - γ * x 1 := by rfl

@[simp, grind =]
theorem sirRHS_apply_two (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) :
    sirRHS β γ x u 2 = γ * x 1 := by rfl

/-- Linear state matrix `A` of the controlled SIR model (Remark 2.1). -/
def sirA (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![0, 0, 0],
    ![0, -γ, 0],
    ![0, γ, 0]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sirA`. -/
theorem sirA_def (γ : ℝ) :
    sirA γ = Matrix.of ![![0, 0, 0], ![0, -γ, 0], ![0, γ, 0]] := by rfl

@[simp, grind =]
theorem sirA_apply (γ : ℝ) (i j : Fin 3) :
    sirA γ i j = (![![0, 0, 0], ![0, -γ, 0], ![0, γ, 0]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Nonlinear coupling matrix `G` of the controlled SIR model (Remark 2.1). -/
def sirG (β : ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![
    ![-β, β],
    ![β, -β],
    ![0, 0]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sirG`. -/
theorem sirG_def (β : ℝ) :
    sirG β = Matrix.of ![![-β, β], ![β, -β], ![0, 0]] := by rfl

@[simp, grind =]
theorem sirG_apply (β : ℝ) (i : Fin 3) (j : Fin 2) :
    sirG β i j = (![![-β, β], ![β, -β], ![0, 0]] : Fin 3 → Fin 2 → ℝ) i j := by rfl

/-- Selector matrix `H` extracting `(S, I)` from `(S, I, R)` in the SIR model (Remark 2.1). -/
def sirH : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![
    ![1, 0, 0],
    ![0, 1, 0]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sirH`. -/
theorem sirH_def :
    sirH = Matrix.of ![![1, 0, 0], ![0, 1, 0]] := by rfl

@[simp, grind =]
theorem sirH_apply (i : Fin 2) (j : Fin 3) :
    sirH i j = (![![1, 0, 0], ![0, 1, 0]] : Fin 2 → Fin 3 → ℝ) i j := by rfl

/-- Output matrix `C` observing infected and recovered compartments `(I, R)` in the SIR model
(Remark 2.1). -/
def sirC : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![
    ![0, 1, 0],
    ![0, 0, 1]
  ]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sirC`. -/
theorem sirC_def :
    sirC = Matrix.of ![![0, 1, 0], ![0, 0, 1]] := by rfl

@[simp, grind =]
theorem sirC_apply (i : Fin 2) (j : Fin 3) :
    sirC i j = (![![0, 1, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℝ) i j := by rfl

/-- Nonlinearity `f(z, u) = (z₀ z₁, z₀ z₁ u₀)` of the controlled SIR model (Remark 2.1). -/
def sirNonlin (z : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 0 * z 1, z 0 * z 1 * u 0]

/-- Definitional unfolding of `Papers.arxiv_2211_11258.sirNonlin`. -/
theorem sirNonlin_def (z : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    sirNonlin z u = WithLp.toLp 2 ![z 0 * z 1, z 0 * z 1 * u 0] := by rfl

@[simp, grind =]
theorem sirNonlin_apply_zero (z : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    sirNonlin z u 0 = z 0 * z 1 := by rfl

@[simp, grind =]
theorem sirNonlin_apply_one (z : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    sirNonlin z u 1 = z 0 * z 1 * u 0 := by rfl

/-- Classical trajectory predicate for the controlled SIR model with output `y = sirC x` on
`[t₀, t₁]`. -/
def IsSirTrajectoryOn (β γ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 1))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (y : ℝ → EuclideanSpace ℝ (Fin 2))
    (t₀ t₁ : ℝ) : Prop :=
  ContinuousOn x (Icc t₀ t₁) ∧
    (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (sirRHS β γ (x t) (u t)) (Icc t₀ t₁) t) ∧
    (∀ t ∈ Icc t₀ t₁, y t = sirC.toEuclideanLin (x t))

/-- Definitional characterization of `Papers.arxiv_2211_11258.IsSirTrajectoryOn`. -/
@[grind =]
theorem isSirTrajectoryOn_iff {β γ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin 1)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {y : ℝ → EuclideanSpace ℝ (Fin 2)} {t₀ t₁ : ℝ} :
    IsSirTrajectoryOn β γ u x y t₀ t₁ ↔
      ContinuousOn x (Icc t₀ t₁) ∧
        (∀ t ∈ Icc t₀ t₁, HasDerivWithinAt x (sirRHS β γ (x t) (u t)) (Icc t₀ t₁) t) ∧
        (∀ t ∈ Icc t₀ t₁, y t = sirC.toEuclideanLin (x t)) :=
  Iff.rfl

/-- The SIR selector matrix `sirH` is a `{0, 1}`-valued matrix. -/
theorem isZeroOneMatrix_sirH : IsZeroOneMatrix sirH := by
  rw [isZeroOneMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private theorem sirH_toEuclideanLin_coords (x : EuclideanSpace ℝ (Fin 3)) :
    sirH.toEuclideanLin x 0 = x 0 ∧ sirH.toEuclideanLin x 1 = x 1 := by
  refine ⟨?_, ?_⟩ <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three]

/-- **Remark 2.1 SIR vector-form identity**:
`(sirA γ) x + (sirG β) sirNonlin(sirH x, u) = sirRHS β γ x u`. -/
theorem sir_vector_form_eq (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) :
    (sirA γ).toEuclideanLin x +
        (sirG β).toEuclideanLin (sirNonlin (sirH.toEuclideanLin x) u) =
      sirRHS β γ x u := by
  obtain ⟨h0, h1⟩ := sirH_toEuclideanLin_coords x
  ext i
  change (sirA γ *ᵥ x.ofLp) i + (sirG β *ᵥ (sirNonlin (sirH.toEuclideanLin x) u).ofLp) i =
    sirRHS β γ x u i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  fin_cases i <;> simp [h0, h1] <;> ring

/-- Equivalence between `Papers.arxiv_2211_11258.IsSirTrajectoryOn` and the generic epidemic
system `(1)`. -/
theorem isSirTrajectoryOn_iff_isSystemTrajectoryOn (β γ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 1))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) (y : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t₁ : ℝ) :
    IsSirTrajectoryOn β γ u x y t₀ t₁ ↔
      IsSystemTrajectoryOn (sirA γ) (sirG β) sirC sirH sirNonlin rfl u x y t₀ t₁ := by
  rw [isSirTrajectoryOn_iff, isSystemTrajectoryOn_iff]
  simp_rw [sir_vector_form_eq]

/-- Total-population conservation identity `∑ i, sirRHS β γ x u i = 0` for the controlled SIR
model. -/
theorem sirRHS_sum_eq_zero (β γ : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 1)) :
    ∑ i, sirRHS β γ x u i = 0 := by
  rw [Fin.sum_univ_three]
  simp only [sirRHS_apply_zero, sirRHS_apply_one, sirRHS_apply_two]
  ring

end SirEmbedding

attribute [nolint defsWithUnderscore]
  SidherParams.β SidherParams.γ SidherParams.ρ SidherParams.σ SidherParams.ξ
  SidherParams.lam SidherParams.φ SidherParams.τ SidherParams.ν SidherParams.IsAdmissible
  sidherTrueParams sidherEstParams sidherStateDomain sidherStateBox sidherControlBox sidherRHS
  sidherA sidherG sidherH sidherC sidherNonlin IsSidherTrajectoryOn sidherBoxLipschitz
  sidherJacobian sirRHS sirA sirG sirH sirC sirNonlin IsSirTrajectoryOn

end Papers.arxiv_2211_11258

end
