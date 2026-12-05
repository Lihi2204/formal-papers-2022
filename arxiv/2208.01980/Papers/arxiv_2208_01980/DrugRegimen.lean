module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Nayak, Bishal Chhetri, D. K. K.
   Vamsi, Swapna Muthusamy, Vijay M. Bhagat, "A Comprehensive and Detailed Within-Host Modeling
   Study involving crucial Bio markers and Optimal Drug regimen for Lepra Type-I Reaction : A
   Deterministic Approach", arXiv:2208.01980, https://arxiv.org/abs/2208.01980. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01980.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multi-Drug Therapy and Corticosteroid Optimal Control Formulations

Optimal control dynamics, admissible control sets, Lagrangians, objective functionals, Pontryagin
Hamiltonians, canonical co-state vector fields, and closed-form feedback operators for both the
Multi-Drug Therapy (MDT) regimen (`main.tex` Section 7.1–7.3, L805–952) and the delayed MDT plus
corticosteroid regimen (`main.tex` Section 7.5, L1116–1197) in Nayak et al. (`arXiv:2208.01980v1`).

## Main declarations

- `Papers.arxiv_2208_01980.IsAdmissibleMDTControl`, `mdtControlledField`, `IsMDTStateSolution`:
  admissible 8-tuple MDT controls $(D_1, D_2, D_3)$ and controlled state ODE `(7)–(9)`.
- `Papers.arxiv_2208_01980.mdtLagrangian`, `mdtCubicLagrangian`, `mdtCost`, `mdtCubicCost`:
  running costs and integral objective functionals (`main.tex` L820, L836, L898–899).
- `Papers.arxiv_2208_01980.mdtHamiltonian`, `mdtCubicHamiltonian`, `mdtAdjointField`:
  Pontryagin Hamiltonians `(11)` and canonical adjoint equations `(13)` (`main.tex` L921–939).
- `Papers.arxiv_2208_01980.mdtOptimalControlD1`, `mdtCubicOptimalControlD2`,
  `mdtQuadOptimalControlD2`, `mdtOptimalControlD3`: exact Hamiltonian-minimizing feedback controls,
  alongside `printedControlD13`, `printedControlD23`, `printedControlD33` (`main.tex` L944–951).
- `Papers.arxiv_2208_01980.IsAdmissibleSteroidMDTControl`, `steroidControlledField`,
  `IsSteroidStateSolution`, `steroidLagrangian`, `steroidCost`, `steroidHamiltonian`,
  `steroidAdjointField`, `steroidOptimalControlC`, `printedSteroidControlC`: delayed MDT plus
  corticosteroid optimal control system `(14)–(21)` (`main.tex` L1126–1196).

## Source correspondence

- Equations `opti` and `sec11equ1`–`sec11equ3` (`main.tex` L813–841, L898–899):
  `IsAdmissibleMDTControl`, `mdtControlledField`, `IsMDTStateSolution`, `mdtLagrangian`,
  `mdtCubicLagrangian`, `mdtCost`, `mdtCubicCost`.
- Hamiltonian, adjoint system, and optimal control laws (`main.tex` L921–951): `mdtHamiltonian`,
  `mdtCubicHamiltonian`, `mdtAdjointField`, `mdtOptimalControlD1`, `mdtCubicOptimalControlD2`,
  `mdtQuadOptimalControlD2`, `mdtOptimalControlD3`.
- Equations `opti2` and `sec11.3equ1`–`sec11.3equ3` and delayed Pontryagin laws (`main.tex`
  L1126–1196): `IsAdmissibleSteroidMDTControl`, `steroidControlledField`, `IsSteroidStateSolution`,
  `steroidLagrangian`, `steroidCost`, `steroidHamiltonian`, `steroidAdjointField`,
  `steroidOptimalControlC`.

## Formalization notes

- Both the quadratic-$D_{23}$ penalty $Q\|D_2\|^2$ printed in `(6)`/`(10)`/`(11)` (`main.tex` L820,
  L836, L921) and the cubic-$D_{23}^3$ penalty $Q(D_{21}^2 + D_{22}^2 + D_{23}^3)$ printed in L899
  and `(14)`/`(18)` (L1133, L1149) are defined here, together with both the repaired and literal
  printed expressions for $D_{13}^*$, $D_{23}^*$, $D_{33}^*$, and $C^*$.
-/

public section

namespace Papers.arxiv_2208_01980

open MeasureTheory Set

/-! ### Section 7.1–7.3: Multi-Drug Therapy (MDT) optimal control definitions -/

/-- Admissibility of an 8-tuple MDT drug regimen $(D_1, D_2, D_3)$ on $[0, T]$, where
$D_1 = (D_{11}, D_{12}, D_{13}) \in \mathbb{R}^3$ (rifampin),
$D_2 = (D_{21}, D_{22}, D_{23}) \in \mathbb{R}^3$ (dapsone), and
$D_3 = (D_{31}, D_{33}) \in \mathbb{R}^2$ (clofazimine) are Lebesgue measurable and take values
pointwise in the prescribed box constraints $[0, D_{ij,\max}]$ (`main.tex` L813, L832). -/
def IsAdmissibleMDTControl
    (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  AEStronglyMeasurable D₁ (volume.restrict (Icc 0 T)) ∧
    AEStronglyMeasurable D₂ (volume.restrict (Icc 0 T)) ∧
    AEStronglyMeasurable D₃ (volume.restrict (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T,
      (∀ i : Fin 3, D₁ t i ∈ Icc 0 (D₁_max i)) ∧
      (∀ i : Fin 3, D₂ t i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j : Fin 2, D₃ t j ∈ Icc 0 (D₃_max j))

theorem isAdmissibleMDTControl_def
    (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (T : ℝ) (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃ =
      (AEStronglyMeasurable D₁ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable D₂ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable D₃ (volume.restrict (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T,
          (∀ i : Fin 3, D₁ t i ∈ Icc 0 (D₁_max i)) ∧
          (∀ i : Fin 3, D₂ t i ∈ Icc 0 (D₂_max i)) ∧
          (∀ j : Fin 2, D₃ t j ∈ Icc 0 (D₃_max j))) := by rfl

@[simp]
theorem isAdmissibleMDTControl_iff
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {T : ℝ} {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsAdmissibleMDTControl D₁_max D₂_max D₃_max T D₁ D₂ D₃ ↔
      AEStronglyMeasurable D₁ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable D₂ (volume.restrict (Icc 0 T)) ∧
        AEStronglyMeasurable D₃ (volume.restrict (Icc 0 T)) ∧
        ∀ t ∈ Icc 0 T,
          (∀ i : Fin 3, D₁ t i ∈ Icc 0 (D₁_max i)) ∧
          (∀ i : Fin 3, D₂ t i ∈ Icc 0 (D₂_max i)) ∧
          (∀ j : Fin 2, D₃ t j ∈ Icc 0 (D₃_max j)) := by rfl

/-- Controlled vector field `(7)–(9)` under instant MDT values $(d_1, d_2, d_3)$
(`main.tex` L827–830). -/
noncomputable def mdtControlledField (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0 - d₁ 0 * x 0 - d₂ 0 * x 0 + d₃ 0 * x 0,
      β * x 0 * x 2 - δ * x 1 - μ₁ * x 1 - d₁ 1 * x 1 - d₂ 1 * x 1,
      (α - (d₂ 2) ^ 2 - d₃ 1) * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2 -
        (d₁ 2) ^ 2 * x 2]

theorem mdtControlledField_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x =
      WithLp.toLp 2
        ![ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0 - d₁ 0 * x 0 - d₂ 0 * x 0 + d₃ 0 * x 0,
          β * x 0 * x 2 - δ * x 1 - μ₁ * x 1 - d₁ 1 * x 1 - d₂ 1 * x 1,
          (α - (d₂ 2) ^ 2 - d₃ 1) * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2 -
            (d₁ 2) ^ 2 * x 2] := by rfl

@[simp]
theorem mdtControlledField_apply_zero (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x 0 =
      ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0 - d₁ 0 * x 0 - d₂ 0 * x 0 + d₃ 0 * x 0 := by rfl

@[simp]
theorem mdtControlledField_apply_one (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x 1 =
      β * x 0 * x 2 - δ * x 1 - μ₁ * x 1 - d₁ 1 * x 1 - d₂ 1 * x 1 := by rfl

@[simp]
theorem mdtControlledField_apply_two (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 3)) :
    mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x 2 =
      (α - (d₂ 2) ^ 2 - d₃ 1) * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2 -
        (d₁ 2) ^ 2 * x 2 := by rfl

/-- Carathéodory integral solution of the controlled MDT state system `(7)–(9)` on $[0, T]$ from
initial state `x₀` (`main.tex` L827–830, L841). -/
def IsMDTStateSolution (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (T : ℝ)
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
    ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ s in (0 : ℝ)..t,
        mdtControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (x s)

theorem isMDTStateSolution_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (T : ℝ)
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x =
      (AbsolutelyContinuousOnInterval x 0 T ∧
        ∀ t ∈ Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t,
            mdtControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (x s)) := by rfl

@[simp]
theorem isMDTStateSolution_iff {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsMDTStateSolution ω β γ μ₁ δ α μ₂ d x₀ T D₁ D₂ D₃ x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
        ∀ t ∈ Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t,
            mdtControlledField ω β γ μ₁ δ α μ₂ d (D₁ s) (D₂ s) (D₃ s) (x s) := by rfl

/-- Running cost Lagrangian `(10)` (`main.tex` L820, L836) with Euclidean squared norm
$Q\|D_2\|^2 + R\|D_3\|^2$. -/
noncomputable def mdtLagrangian (P Q R : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1 + x 2 + P * ((d₁ 0) ^ 2 + (d₁ 1) ^ 2 + (d₁ 2) ^ 3) + Q * ‖d₂‖ ^ 2 + R * ‖d₃‖ ^ 2

theorem mdtLagrangian_def (P Q R : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) :
    mdtLagrangian P Q R x d₁ d₂ d₃ =
      x 1 + x 2 + P * ((d₁ 0) ^ 2 + (d₁ 1) ^ 2 + (d₁ 2) ^ 3) +
        Q * ‖d₂‖ ^ 2 + R * ‖d₃‖ ^ 2 := by rfl

/-- Running cost Lagrangian written in the proof of Theorem 5 and Section 7.5 (`main.tex` L898–899,
L1133, L1149) with cubic dapsone-bactericidal penalty $Q(D_{21}^2 + D_{22}^2 + D_{23}^3)$. -/
noncomputable def mdtCubicLagrangian (P Q R : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 1 + x 2 + P * ((d₁ 0) ^ 2 + (d₁ 1) ^ 2 + (d₁ 2) ^ 3) +
    Q * ((d₂ 0) ^ 2 + (d₂ 1) ^ 2 + (d₂ 2) ^ 3) + R * ‖d₃‖ ^ 2

theorem mdtCubicLagrangian_def (P Q R : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) :
    mdtCubicLagrangian P Q R x d₁ d₂ d₃ =
      x 1 + x 2 + P * ((d₁ 0) ^ 2 + (d₁ 1) ^ 2 + (d₁ 2) ^ 3) +
        Q * ((d₂ 0) ^ 2 + (d₂ 1) ^ 2 + (d₂ 2) ^ 3) + R * ‖d₃‖ ^ 2 := by rfl

/-- Objective cost functional $\mathcal{J}$ `(6)` (`main.tex` L820) integrated over $[0, T]$. -/
noncomputable def mdtCost (P Q R T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..T, mdtLagrangian P Q R (x t) (D₁ t) (D₂ t) (D₃ t)

theorem mdtCost_def (P Q R T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    mdtCost P Q R T x D₁ D₂ D₃ =
      ∫ t in (0 : ℝ)..T, mdtLagrangian P Q R (x t) (D₁ t) (D₂ t) (D₃ t) := by rfl

/-- Objective cost functional $\mathcal{J}$ with cubic $D_{23}^3$ penalty (`main.tex` L898–899). -/
noncomputable def mdtCubicCost (P Q R T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (0 : ℝ)..T, mdtCubicLagrangian P Q R (x t) (D₁ t) (D₂ t) (D₃ t)

theorem mdtCubicCost_def (P Q R T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    mdtCubicCost P Q R T x D₁ D₂ D₃ =
      ∫ t in (0 : ℝ)..T, mdtCubicLagrangian P Q R (x t) (D₁ t) (D₂ t) (D₃ t) := by rfl

/-- Pontryagin Hamiltonian `(11)` (`main.tex` L921) with quadratic $Q\|D_2\|^2$ penalty. -/
noncomputable def mdtHamiltonian (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (P Q R : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mdtLagrangian P Q R x d₁ d₂ d₃ +
    inner ℝ lam (mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x)

theorem mdtHamiltonian_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (P Q R : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) :
    mdtHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ =
      mdtLagrangian P Q R x d₁ d₂ d₃ +
        inner ℝ lam (mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x) := by rfl

/-- Pontryagin Hamiltonian corresponding to the cubic-$D_{23}^3$ Lagrangian (`main.tex` L898–899,
L1162). -/
noncomputable def mdtCubicHamiltonian (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (P Q R : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  mdtCubicLagrangian P Q R x d₁ d₂ d₃ +
    inner ℝ lam (mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x)

theorem mdtCubicHamiltonian_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ) (P Q R : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) :
    mdtCubicHamiltonian ω β γ μ₁ δ α μ₂ d P Q R x lam d₁ d₂ d₃ =
      mdtCubicLagrangian P Q R x d₁ d₂ d₃ +
        inner ℝ lam (mdtControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x) := by rfl

/-- Canonical co-state (adjoint) vector field `(13)` (`main.tex` L935–939)
$\dot{\lambda} = -\nabla_{S,I,B} H$. -/
noncomputable def mdtAdjointField (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(β * x 2 + μ₁ + γ + d₁ 0 + d₂ 0 - d₃ 0) * lam 0 - (β * x 2) * lam 1,
      (μ₁ + δ + d₁ 1 + d₂ 1) * lam 1 - (α - (d₂ 2) ^ 2 - d₃ 1) * lam 2 - 1,
      (β * x 0) * lam 0 - (β * x 0) * lam 1 +
        (cytokineRemovalSum d + μ₂ + (d₁ 2) ^ 2) * lam 2 - 1]

theorem mdtAdjointField_def (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x lam =
      WithLp.toLp 2
        ![(β * x 2 + μ₁ + γ + d₁ 0 + d₂ 0 - d₃ 0) * lam 0 - (β * x 2) * lam 1,
          (μ₁ + δ + d₁ 1 + d₂ 1) * lam 1 - (α - (d₂ 2) ^ 2 - d₃ 1) * lam 2 - 1,
          (β * x 0) * lam 0 - (β * x 0) * lam 1 +
            (cytokineRemovalSum d + μ₂ + (d₁ 2) ^ 2) * lam 2 - 1] := by rfl

@[simp]
theorem mdtAdjointField_apply_zero (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x lam 0 =
      (β * x 2 + μ₁ + γ + d₁ 0 + d₂ 0 - d₃ 0) * lam 0 - (β * x 2) * lam 1 := by rfl

@[simp]
theorem mdtAdjointField_apply_one (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x lam 1 =
      (μ₁ + δ + d₁ 1 + d₂ 1) * lam 1 - (α - (d₂ 2) ^ 2 - d₃ 1) * lam 2 - 1 := by rfl

@[simp]
theorem mdtAdjointField_apply_two (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ x lam 2 =
      (β * x 0) * lam 0 - (β * x 0) * lam 1 +
        (cytokineRemovalSum d + μ₂ + (d₁ 2) ^ 2) * lam 2 - 1 := by rfl

/-- Exact Pontryagin Hamiltonian-minimizing rifampin control
$D_1^* = (\min\{\max\{\frac{S\lambda_1}{2P},0\}, D_{11,\max}\},
\min\{\max\{\frac{I\lambda_2}{2P},0\}, D_{12,\max}\},
\min\{\max\{\frac{2B\lambda_3}{3P},0\}, D_{13,\max}\})$ (repairing $I \mapsto B$ in $D_{13}^*$ on
`main.tex` L944–946). -/
noncomputable def mdtOptimalControlD1 (P : ℝ) (D₁_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![min (max ((x 0 * lam 0) / (2 * P)) 0) (D₁_max 0),
      min (max ((x 1 * lam 1) / (2 * P)) 0) (D₁_max 1),
      min (max ((2 * x 2 * lam 2) / (3 * P)) 0) (D₁_max 2)]

theorem mdtOptimalControlD1_def (P : ℝ) (D₁_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtOptimalControlD1 P D₁_max x lam =
      WithLp.toLp 2
        ![min (max ((x 0 * lam 0) / (2 * P)) 0) (D₁_max 0),
          min (max ((x 1 * lam 1) / (2 * P)) 0) (D₁_max 1),
          min (max ((2 * x 2 * lam 2) / (3 * P)) 0) (D₁_max 2)] := by rfl

@[simp]
theorem mdtOptimalControlD1_apply_zero (P : ℝ) (D₁_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtOptimalControlD1 P D₁_max x lam 0 =
      min (max ((x 0 * lam 0) / (2 * P)) 0) (D₁_max 0) := by rfl

@[simp]
theorem mdtOptimalControlD1_apply_one (P : ℝ) (D₁_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtOptimalControlD1 P D₁_max x lam 1 =
      min (max ((x 1 * lam 1) / (2 * P)) 0) (D₁_max 1) := by rfl

@[simp]
theorem mdtOptimalControlD1_apply_two (P : ℝ) (D₁_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtOptimalControlD1 P D₁_max x lam 2 =
      min (max ((2 * x 2 * lam 2) / (3 * P)) 0) (D₁_max 2) := by rfl

/-- Exact Pontryagin Hamiltonian-minimizing dapsone control under the cubic-$D_{23}^3$ cost:
$D_2^* = (\min\{\max\{\frac{S\lambda_1}{2Q},0\}, D_{21,\max}\},
\min\{\max\{\frac{I\lambda_2}{2Q},0\}, D_{22,\max}\},
\min\{\max\{\frac{2I\lambda_3}{3Q},0\}, D_{23,\max}\})$ (repairing $B \mapsto I$ in $D_{23}^*$ on
`main.tex` L947–949). -/
noncomputable def mdtCubicOptimalControlD2 (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![min (max ((x 0 * lam 0) / (2 * Q)) 0) (D₂_max 0),
      min (max ((x 1 * lam 1) / (2 * Q)) 0) (D₂_max 1),
      min (max ((2 * x 1 * lam 2) / (3 * Q)) 0) (D₂_max 2)]

theorem mdtCubicOptimalControlD2_def (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtCubicOptimalControlD2 Q D₂_max x lam =
      WithLp.toLp 2
        ![min (max ((x 0 * lam 0) / (2 * Q)) 0) (D₂_max 0),
          min (max ((x 1 * lam 1) / (2 * Q)) 0) (D₂_max 1),
          min (max ((2 * x 1 * lam 2) / (3 * Q)) 0) (D₂_max 2)] := by rfl

@[simp]
theorem mdtCubicOptimalControlD2_apply_zero (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtCubicOptimalControlD2 Q D₂_max x lam 0 =
      min (max ((x 0 * lam 0) / (2 * Q)) 0) (D₂_max 0) := by rfl

@[simp]
theorem mdtCubicOptimalControlD2_apply_one (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtCubicOptimalControlD2 Q D₂_max x lam 1 =
      min (max ((x 1 * lam 1) / (2 * Q)) 0) (D₂_max 1) := by rfl

@[simp]
theorem mdtCubicOptimalControlD2_apply_two (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtCubicOptimalControlD2 Q D₂_max x lam 2 =
      min (max ((2 * x 1 * lam 2) / (3 * Q)) 0) (D₂_max 2) := by rfl

/-- Exact Pontryagin Hamiltonian-minimizing dapsone control under the quadratic $Q\|D_2\|^2$ cost
(`main.tex` L820, L921), where $(Q - I\lambda_3) D_{23}^2$ is minimized at $0$ when
$I\lambda_3 \le Q$ and at $D_{23,\max}$ when $Q < I\lambda_3$. -/
noncomputable def mdtQuadOptimalControlD2 (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![min (max ((x 0 * lam 0) / (2 * Q)) 0) (D₂_max 0),
      min (max ((x 1 * lam 1) / (2 * Q)) 0) (D₂_max 1),
      if Q < x 1 * lam 2 then D₂_max 2 else 0]

theorem mdtQuadOptimalControlD2_def (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtQuadOptimalControlD2 Q D₂_max x lam =
      WithLp.toLp 2
        ![min (max ((x 0 * lam 0) / (2 * Q)) 0) (D₂_max 0),
          min (max ((x 1 * lam 1) / (2 * Q)) 0) (D₂_max 1),
          if Q < x 1 * lam 2 then D₂_max 2 else 0] := by rfl

@[simp]
theorem mdtQuadOptimalControlD2_apply_zero (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtQuadOptimalControlD2 Q D₂_max x lam 0 =
      min (max ((x 0 * lam 0) / (2 * Q)) 0) (D₂_max 0) := by rfl

@[simp]
theorem mdtQuadOptimalControlD2_apply_one (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtQuadOptimalControlD2 Q D₂_max x lam 1 =
      min (max ((x 1 * lam 1) / (2 * Q)) 0) (D₂_max 1) := by rfl

@[simp]
theorem mdtQuadOptimalControlD2_apply_two (Q : ℝ) (D₂_max : EuclideanSpace ℝ (Fin 3))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtQuadOptimalControlD2 Q D₂_max x lam 2 =
      if Q < x 1 * lam 2 then D₂_max 2 else 0 := by rfl

/-- Exact Pontryagin Hamiltonian-minimizing clofazimine control
$D_3^* = (\min\{\max\{\frac{-S\lambda_1}{2R},0\}, D_{31,\max}\},
\min\{\max\{\frac{I\lambda_3}{2R},0\}, D_{33,\max}\})$ (repairing $\lambda_2 \mapsto \lambda_3$ in
$D_{33}^*$ on `main.tex` L950–951). -/
noncomputable def mdtOptimalControlD3 (R : ℝ) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![min (max (-(x 0 * lam 0) / (2 * R)) 0) (D₃_max 0),
      min (max ((x 1 * lam 2) / (2 * R)) 0) (D₃_max 1)]

theorem mdtOptimalControlD3_def (R : ℝ) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtOptimalControlD3 R D₃_max x lam =
      WithLp.toLp 2
        ![min (max (-(x 0 * lam 0) / (2 * R)) 0) (D₃_max 0),
          min (max ((x 1 * lam 2) / (2 * R)) 0) (D₃_max 1)] := by rfl

@[simp]
theorem mdtOptimalControlD3_apply_zero (R : ℝ) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtOptimalControlD3 R D₃_max x lam 0 =
      min (max (-(x 0 * lam 0) / (2 * R)) 0) (D₃_max 0) := by rfl

@[simp]
theorem mdtOptimalControlD3_apply_one (R : ℝ) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    mdtOptimalControlD3 R D₃_max x lam 1 =
      min (max ((x 1 * lam 2) / (2 * R)) 0) (D₃_max 1) := by rfl

/-- The literal printed expression $\min\{\max\{\frac{2 I \lambda_3}{3P}, 0\}, D_{13,\max}\}$ for
$D_{13}^*$ on `main.tex` L946 and L1190. -/
noncomputable def printedControlD13 (P d₁₃_max : ℝ) (x lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min (max ((2 * x 1 * lam 2) / (3 * P)) 0) d₁₃_max

theorem printedControlD13_def (P d₁₃_max : ℝ) (x lam : EuclideanSpace ℝ (Fin 3)) :
    printedControlD13 P d₁₃_max x lam =
      min (max ((2 * x 1 * lam 2) / (3 * P)) 0) d₁₃_max := by rfl

/-- The literal printed expression $\min\{\max\{\frac{2 B \lambda_3}{3Q}, 0\}, D_{23,\max}\}$ for
$D_{23}^*$ on `main.tex` L949 and L1193. -/
noncomputable def printedControlD23 (Q d₂₃_max : ℝ) (x lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min (max ((2 * x 2 * lam 2) / (3 * Q)) 0) d₂₃_max

theorem printedControlD23_def (Q d₂₃_max : ℝ) (x lam : EuclideanSpace ℝ (Fin 3)) :
    printedControlD23 Q d₂₃_max x lam =
      min (max ((2 * x 2 * lam 2) / (3 * Q)) 0) d₂₃_max := by rfl

/-- The literal printed expression $\min\{\max\{\frac{I \lambda_2}{2R}, 0\}, D_{33,\max}\}$ for
$D_{33}^*$ on `main.tex` L951 and L1195. -/
noncomputable def printedControlD33 (R d₃₃_max : ℝ) (x lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min (max ((x 1 * lam 1) / (2 * R)) 0) d₃₃_max

theorem printedControlD33_def (R d₃₃_max : ℝ) (x lam : EuclideanSpace ℝ (Fin 3)) :
    printedControlD33 R d₃₃_max x lam =
      min (max ((x 1 * lam 1) / (2 * R)) 0) d₃₃_max := by rfl

/-! ### Section 7.5: Delayed MDT plus corticosteroid optimal control definitions -/

/-- Admissibility of a delayed MDT plus corticosteroid regimen $(D_1, D_2, D_3, C)$ on horizon
$[0, T]$ with delay $\tau \ge 0$, where $D_1, D_2, D_3$ are measurable and box-constrained on
$[-\tau, T]$ (covering both $[-\tau, T - \tau]$ and $[0, T]$) and $C$ is measurable on $[0, T]$
taking values in $[0, C_{\max}]$ (`main.tex` L1126). -/
def IsAdmissibleSteroidMDTControl
    (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (C_max τ T : ℝ) (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable D₁ (volume.restrict (Icc (-τ) T)) ∧
    AEStronglyMeasurable D₂ (volume.restrict (Icc (-τ) T)) ∧
    AEStronglyMeasurable D₃ (volume.restrict (Icc (-τ) T)) ∧
    AEStronglyMeasurable C (volume.restrict (Icc 0 T)) ∧
    (∀ s ∈ Icc (-τ) T,
      (∀ i : Fin 3, D₁ s i ∈ Icc 0 (D₁_max i)) ∧
      (∀ i : Fin 3, D₂ s i ∈ Icc 0 (D₂_max i)) ∧
      (∀ j : Fin 2, D₃ s j ∈ Icc 0 (D₃_max j))) ∧
    (∀ t ∈ Icc 0 T, C t ∈ Icc 0 C_max)

theorem isAdmissibleSteroidMDTControl_def
    (D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)) (D₃_max : EuclideanSpace ℝ (Fin 2))
    (C_max τ T : ℝ) (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℝ → ℝ) :
    IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C =
      (AEStronglyMeasurable D₁ (volume.restrict (Icc (-τ) T)) ∧
        AEStronglyMeasurable D₂ (volume.restrict (Icc (-τ) T)) ∧
        AEStronglyMeasurable D₃ (volume.restrict (Icc (-τ) T)) ∧
        AEStronglyMeasurable C (volume.restrict (Icc 0 T)) ∧
        (∀ s ∈ Icc (-τ) T,
          (∀ i : Fin 3, D₁ s i ∈ Icc 0 (D₁_max i)) ∧
          (∀ i : Fin 3, D₂ s i ∈ Icc 0 (D₂_max i)) ∧
          (∀ j : Fin 2, D₃ s j ∈ Icc 0 (D₃_max j))) ∧
        (∀ t ∈ Icc 0 T, C t ∈ Icc 0 C_max)) := by rfl

@[simp]
theorem isAdmissibleSteroidMDTControl_iff
    {D₁_max D₂_max : EuclideanSpace ℝ (Fin 3)} {D₃_max : EuclideanSpace ℝ (Fin 2)}
    {C_max τ T : ℝ} {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ} :
    IsAdmissibleSteroidMDTControl D₁_max D₂_max D₃_max C_max τ T D₁ D₂ D₃ C ↔
      AEStronglyMeasurable D₁ (volume.restrict (Icc (-τ) T)) ∧
        AEStronglyMeasurable D₂ (volume.restrict (Icc (-τ) T)) ∧
        AEStronglyMeasurable D₃ (volume.restrict (Icc (-τ) T)) ∧
        AEStronglyMeasurable C (volume.restrict (Icc 0 T)) ∧
        (∀ s ∈ Icc (-τ) T,
          (∀ i : Fin 3, D₁ s i ∈ Icc 0 (D₁_max i)) ∧
          (∀ i : Fin 3, D₂ s i ∈ Icc 0 (D₂_max i)) ∧
          (∀ j : Fin 2, D₃ s j ∈ Icc 0 (D₃_max j))) ∧
        (∀ t ∈ Icc 0 T, C t ∈ Icc 0 C_max) := by rfl

/-- Controlled vector field `(15)–(17)` (`main.tex` L1140–1143) under delayed MDT values
$(d_1, d_2, d_3) = (D_1(t-\tau), D_2(t-\tau), D_3(t-\tau))$ and steroid control $c = C(t)$. -/
noncomputable def steroidControlledField (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0 - d₁ 0 * x 0 - d₂ 0 * x 0 +
        d₃ 0 * x 0 + c * x 0,
      β * x 0 * x 2 - δ * x 1 - μ₁ * x 1 - d₁ 1 * x 1 - d₂ 1 * x 1,
      (α - (d₂ 2) ^ 2 - d₃ 1) * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2 -
        (d₁ 2) ^ 2 * x 2]

theorem steroidControlledField_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x =
      WithLp.toLp 2
        ![ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0 - d₁ 0 * x 0 - d₂ 0 * x 0 +
            d₃ 0 * x 0 + c * x 0,
          β * x 0 * x 2 - δ * x 1 - μ₁ * x 1 - d₁ 1 * x 1 - d₂ 1 * x 1,
          (α - (d₂ 2) ^ 2 - d₃ 1) * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2 -
            (d₁ 2) ^ 2 * x 2] := by rfl

@[simp]
theorem steroidControlledField_apply_zero (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x 0 =
      ω - β * x 0 * x 2 - γ * x 0 - μ₁ * x 0 - d₁ 0 * x 0 - d₂ 0 * x 0 +
        d₃ 0 * x 0 + c * x 0 := by rfl

@[simp]
theorem steroidControlledField_apply_one (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x 1 =
      β * x 0 * x 2 - δ * x 1 - μ₁ * x 1 - d₁ 1 * x 1 - d₂ 1 * x 1 := by rfl

@[simp]
theorem steroidControlledField_apply_two (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x 2 =
      (α - (d₂ 2) ^ 2 - d₃ 1) * x 1 - cytokineRemovalSum d * x 2 - μ₂ * x 2 -
        (d₁ 2) ^ 2 * x 2 := by rfl

/-- Carathéodory integral solution of the delayed MDT plus steroid system `(15)–(17)` on $[0, T]$
(`main.tex` L1140–1143). -/
def IsSteroidStateSolution (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (τ T : ℝ)
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
    ∀ t ∈ Icc 0 T,
      x t = x₀ + ∫ s in (0 : ℝ)..t,
        steroidControlledField ω β γ μ₁ δ α μ₂ d
          (D₁ (s - τ)) (D₂ (s - τ)) (D₃ (s - τ)) (C s) (x s)

theorem isSteroidStateSolution_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (τ T : ℝ)
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2)) (C : ℝ → ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x =
      (AbsolutelyContinuousOnInterval x 0 T ∧
        ∀ t ∈ Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t,
            steroidControlledField ω β γ μ₁ δ α μ₂ d
              (D₁ (s - τ)) (D₂ (s - τ)) (D₃ (s - τ)) (C s) (x s)) := by rfl

@[simp]
theorem isSteroidStateSolution_iff {ω β γ μ₁ δ α μ₂ : ℝ} {d : Fin 7 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {τ T : ℝ}
    {D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {D₃ : ℝ → EuclideanSpace ℝ (Fin 2)} {C : ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} :
    IsSteroidStateSolution ω β γ μ₁ δ α μ₂ d x₀ τ T D₁ D₂ D₃ C x ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
        ∀ t ∈ Icc 0 T,
          x t = x₀ + ∫ s in (0 : ℝ)..t,
            steroidControlledField ω β γ μ₁ δ α μ₂ d
              (D₁ (s - τ)) (D₂ (s - τ)) (D₃ (s - τ)) (C s) (x s) := by rfl

/-- Running cost Lagrangian `(18)` (`main.tex` L1148–1150), denoting the steroid quadratic penalty
weight by `W_C` (printed as $T$ alongside horizon $T$ in L1133 and L1200). -/
noncomputable def steroidLagrangian (P Q R W_C : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : ℝ :=
  mdtCubicLagrangian P Q R x d₁ d₂ d₃ + W_C * c ^ 2

theorem steroidLagrangian_def (P Q R W_C : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    steroidLagrangian P Q R W_C x d₁ d₂ d₃ c =
      mdtCubicLagrangian P Q R x d₁ d₂ d₃ + W_C * c ^ 2 := by rfl

/-- Objective cost functional `(14)` (`main.tex` L1132–1134) for delayed MDT plus steroids. -/
noncomputable def steroidCost (P Q R W_C τ T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
    (C : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, steroidLagrangian P Q R W_C (x t)
    (D₁ (t - τ)) (D₂ (t - τ)) (D₃ (t - τ)) (C t)

theorem steroidCost_def (P Q R W_C τ T : ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 3))
    (D₁ D₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (D₃ : ℝ → EuclideanSpace ℝ (Fin 2))
    (C : ℝ → ℝ) :
    steroidCost P Q R W_C τ T x D₁ D₂ D₃ C =
      ∫ t in (0 : ℝ)..T, steroidLagrangian P Q R W_C (x t)
        (D₁ (t - τ)) (D₂ (t - τ)) (D₃ (t - τ)) (C t) := by rfl

/-- Pontryagin Hamiltonian `(19)` (`main.tex` L1162) for delayed MDT plus steroids. -/
noncomputable def steroidHamiltonian (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q R W_C : ℝ) (x lam : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) : ℝ :=
  steroidLagrangian P Q R W_C x d₁ d₂ d₃ c +
    inner ℝ lam (steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x)

theorem steroidHamiltonian_def (ω β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (P Q R W_C : ℝ) (x lam : EuclideanSpace ℝ (Fin 3))
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    steroidHamiltonian ω β γ μ₁ δ α μ₂ d P Q R W_C x lam d₁ d₂ d₃ c =
      steroidLagrangian P Q R W_C x d₁ d₂ d₃ c +
        inner ℝ lam (steroidControlledField ω β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x) := by rfl

/-- Canonical co-state vector field `(21)` (`main.tex` L1177–1180, with `D₃₁(t - τ)` in place of
the typo `D₃₁(1 - τ)` on L1177). -/
noncomputable def steroidAdjointField (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(β * x 2 + μ₁ + γ + d₁ 0 + d₂ 0 - d₃ 0 - c) * lam 0 - (β * x 2) * lam 1,
      (μ₁ + δ + d₁ 1 + d₂ 1) * lam 1 - (α - (d₂ 2) ^ 2 - d₃ 1) * lam 2 - 1,
      (β * x 0) * lam 0 - (β * x 0) * lam 1 +
        (cytokineRemovalSum d + μ₂ + (d₁ 2) ^ 2) * lam 2 - 1]

theorem steroidAdjointField_def (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x lam =
      WithLp.toLp 2
        ![(β * x 2 + μ₁ + γ + d₁ 0 + d₂ 0 - d₃ 0 - c) * lam 0 - (β * x 2) * lam 1,
          (μ₁ + δ + d₁ 1 + d₂ 1) * lam 1 - (α - (d₂ 2) ^ 2 - d₃ 1) * lam 2 - 1,
          (β * x 0) * lam 0 - (β * x 0) * lam 1 +
            (cytokineRemovalSum d + μ₂ + (d₁ 2) ^ 2) * lam 2 - 1] := by rfl

@[simp]
theorem steroidAdjointField_apply_zero (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x lam 0 =
      (β * x 2 + μ₁ + γ + d₁ 0 + d₂ 0 - d₃ 0 - c) * lam 0 - (β * x 2) * lam 1 := by rfl

@[simp]
theorem steroidAdjointField_apply_one (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x lam 1 =
      (μ₁ + δ + d₁ 1 + d₂ 1) * lam 1 - (α - (d₂ 2) ^ 2 - d₃ 1) * lam 2 - 1 := by rfl

@[simp]
theorem steroidAdjointField_apply_two (β γ μ₁ δ α μ₂ : ℝ) (d : Fin 7 → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (d₃ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    steroidAdjointField β γ μ₁ δ α μ₂ d d₁ d₂ d₃ c x lam 2 =
      (β * x 0) * lam 0 - (β * x 0) * lam 1 +
        (cytokineRemovalSum d + μ₂ + (d₁ 2) ^ 2) * lam 2 - 1 := by rfl

/-- Exact Pontryagin Hamiltonian-minimizing steroid control
$C^* = \min\{\max\{\frac{-S\lambda_1}{2 W_C}, 0\}, C_{\max}\}$ (repairing the sign and $C_{\max}$
cap on `main.tex` L1196). -/
noncomputable def steroidOptimalControlC (W_C C_max : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min (max (-(x 0 * lam 0) / (2 * W_C)) 0) C_max

theorem steroidOptimalControlC_def (W_C C_max : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    steroidOptimalControlC W_C C_max x lam =
      min (max (-(x 0 * lam 0) / (2 * W_C)) 0) C_max := by rfl

/-- The literal printed steroid formula $\min\{\max\{\frac{S\lambda_1}{2 W_C}, 0\}, D_{33,\max}\}$
from `main.tex` L1196. -/
noncomputable def printedSteroidControlC (W_C d₃₃_max : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min (max ((x 0 * lam 0) / (2 * W_C)) 0) d₃₃_max

theorem printedSteroidControlC_def (W_C d₃₃_max : ℝ)
    (x lam : EuclideanSpace ℝ (Fin 3)) :
    printedSteroidControlC W_C d₃₃_max x lam =
      min (max ((x 0 * lam 0) / (2 * W_C)) 0) d₃₃_max := by rfl

end Papers.arxiv_2208_01980
