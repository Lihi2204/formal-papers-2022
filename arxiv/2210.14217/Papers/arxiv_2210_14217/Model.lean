module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.ODE.Gronwall

/-!
# Microfluidic Cell-Chemotaxis PDEs, Non-Dimensionalization, and Characteristic Families

Formalization in Lean with standard Lean axioms of Sections 2.1, 2.2.1 (characteristic families),
and 3.1 of Ayensa-Jiménez, Doweidar, Doblaré, and Gaffney (`arXiv:2210.14217`):
1. Dimensional and dimensionless microfluidic PDEs (Section 3.1), boundary conditions, `Π₁..Π₄`,
   exact non-dimensionalization, and divergence/expanded equivalence.
2. Chemotaxis parabolic and outer hyperbolic PDEs (`IsChemotaxisParabolicSol`, `HasZeroFluxBC`,
   `HasInitialCondition`, `IsOuterHyperbolicSol`, boundary `u = 0` reduction, and `D = 0`).
3. First and second characteristic families (`IsFirstFamilyCharSol`, `IsSecondFamilyCharSol`)
   and Grönwall-based boundary uniqueness (`u ≡ 0`).

All spacetime fields `(T, X) ↦ C_n T X` and `(t, x) ↦ u t x` take time first, space second.

## Main declarations

* `dimCellFlux`, `dimlessCellFlux`, `IsDimMicrofluidicSol`, `IsReducedDimSol`,
  `isDimMicrofluidicSol_zero_death_iff`, `HasDimMicrofluidicBC`, `HasDimensionlessMicrofluidicBC`,
  `rescaledField`, `piOne`, `piTwo`, `piThree`, `piFour`, `piFourPaper`, `dimlessGrowth`,
  `dimlessConsumption`, `IsDimensionlessMicrofluidicSol`,
  `isDimensionlessMicrofluidicSol_iff_expanded`,
  `isDimensionlessMicrofluidicSol_of_isReducedDimSol`,
  `isDimensionlessMicrofluidicSol_Ioo_of_isReducedDimSol`,
  `hasDimensionlessMicrofluidicBC_of_hasDimMicrofluidicBC`.
* `IsChemotaxisParabolicSol`, `HasZeroFluxBC`, `HasInitialCondition`, `IsOuterHyperbolicSol`,
  `isOuterHyperbolicSol_iff_expanded`, `isChemotaxisParabolicSol_zero_diffusion_iff`,
  `eq_zero_at_zero_of_hasZeroFluxBC_of_deriv_zero`,
  `eq_zero_at_zero_of_hasZeroFluxBC_zero_diffusion`.
* `IsFirstFamilyCharSol`, `IsSecondFamilyCharSol`, `time_eq_of_isFirstFamilyCharSol`,
  `time_eq_of_isSecondFamilyCharSol`, `isSecondFamilyCharSol_zero_u`,
  `eq_zero_on_Icc_of_hasDerivWithinAt_mul`, `eq_zero_on_Icc_of_isSecondFamilyCharSol`.

## Source correspondence

* `template_v1.2.tex`: Section 2.1 (`eq:eq_governing`,
  `eq:eq_boundary`, `eq:eq_initial`), Section 2.2.1 (`eq:eq_governing_simp`, `eq:cF1_general`,
  `eq:cF2_general`, `eq:t_sol`), Section 3.1 (`eq:governing`, `eq:boundary`, `eq:igoverning`,
  `eq:dimensionless_variables`, `eq:governing_d`, `eq:Pi`, `eq:boundary_d`,
  `eq:governing_dimensionless_1`).

## Formalization Notes

Four discrepancies in Section 3.1 of `template_v1.2.tex` are resolved:
1. `eq:governing_b_d` writes `+ Π_4 w(v, u)`, whereas `eq:igoverning_b`,
   `eq:governing_dimensionless_1b`, and Section 3.1.2/Appendix B carry `- Π_4 w(v, u)`.
2. `eq:Pi_2` writes `\chi O_2^*` for `\chi B^*`; `piTwo` uses general `B^*`.
3. `eq:Pi_4` writes `\Pi_4 = \alpha_B c_{\mathrm{sat}} / (\alpha_n B^*)`, which carries an extra
   factor `c_{\mathrm{sat}}` relative to `eq:igoverning_b` and `eq:s`; the exact chain-rule
   coefficient `piFour` is `\alpha_B / (\alpha_n B^*)` (`piFourPaper` records the printed formula).
4. `eq:boundary` and `eq:boundary_d` write `\partial f_n / \partial x` at `0, L` (resp. `0, 1`),
   whereas `eq:eq_boundary` and the accompanying text specify zero-flux `f_n = 0`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_14217

/-! ### 1. Dimensional and dimensionless microfluidic PDEs (Section 3.1) -/

section MicrofluidicPDE

/-- Dimensional alive-cell flux `f_n = D ∂_X C_n - χ C_n ∂_X B` at `(T, X)`. -/
noncomputable def dimCellFlux (D χ : ℝ) (C_n B : ℝ → ℝ → ℝ) (T X : ℝ) : ℝ :=
  D * deriv (C_n T) X - χ * C_n T X * deriv (B T) X

/-- Defining equation for `dimCellFlux`. -/
theorem dimCellFlux_def (D χ : ℝ) (C_n B : ℝ → ℝ → ℝ) :
    dimCellFlux D χ C_n B = fun T X ↦ D * deriv (C_n T) X - χ * C_n T X * deriv (B T) X := by rfl

/-- Pointwise evaluation of `dimCellFlux`. -/
@[simp, grind =] theorem dimCellFlux_apply (D χ : ℝ) (C_n B : ℝ → ℝ → ℝ) (T X : ℝ) :
    dimCellFlux D χ C_n B T X = D * deriv (C_n T) X - χ * C_n T X * deriv (B T) X := by rfl

/-- Dimensionless alive-cell flux `f_n = pi₁ ∂_x u - pi₂ u ∂_x v` at `(t, x)`. -/
noncomputable def dimlessCellFlux (pi₁ pi₂ : ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  pi₁ * deriv (u t) x - pi₂ * u t x * deriv (v t) x

/-- Defining equation for `dimlessCellFlux`. -/
theorem dimlessCellFlux_def (pi₁ pi₂ : ℝ) (u v : ℝ → ℝ → ℝ) :
    dimlessCellFlux pi₁ pi₂ u v = fun t x ↦ pi₁ * deriv (u t) x - pi₂ * u t x * deriv (v t) x := by
  rfl

/-- Pointwise evaluation of `dimlessCellFlux`. -/
@[simp, grind =] theorem dimlessCellFlux_apply (pi₁ pi₂ : ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    dimlessCellFlux pi₁ pi₂ u v t x = pi₁ * deriv (u t) x - pi₂ * u t x * deriv (v t) x := by rfl

/-- Classical solution predicate for the full dimensional `(C_n, C_d, B)` microfluidic system. -/
def IsDimMicrofluidicSol (D χ α_n c_sat α_nd D_B α_B : ℝ) (M_g M_d : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) (I Ω : Set ℝ) (C_n C_d B : ℝ → ℝ → ℝ) : Prop :=
  ∀ T ∈ I, ∀ X ∈ Ω,
    DifferentiableAt ℝ (fun S ↦ C_n S X) T ∧ DifferentiableAt ℝ (fun S ↦ C_d S X) T ∧
      DifferentiableAt ℝ (fun S ↦ B S X) T ∧ DifferentiableAt ℝ (C_n T) X ∧
      DifferentiableAt ℝ (B T) X ∧ DifferentiableAt ℝ (dimCellFlux D χ C_n B T) X ∧
      DifferentiableAt ℝ (fun Y ↦ D_B * deriv (B T) Y) X ∧
      deriv (fun S ↦ C_n S X) T = deriv (dimCellFlux D χ C_n B T) X +
        α_n * M_g (B T X) * C_n T X * (1 - C_n T X / c_sat) - α_nd * M_d (B T X) * C_n T X ∧
      deriv (fun S ↦ C_d S X) T = α_nd * M_d (B T X) * C_n T X ∧
      deriv (fun S ↦ B S X) T =
        deriv (fun Y ↦ D_B * deriv (B T) Y) X - α_B * W (B T X) (C_n T X)

/-- Characterization of `IsDimMicrofluidicSol`. -/
@[simp, grind =] theorem isDimMicrofluidicSol_iff (D χ α_n c_sat α_nd D_B α_B : ℝ)
    (M_g M_d : ℝ → ℝ) (W : ℝ → ℝ → ℝ) (I Ω : Set ℝ) (C_n C_d B : ℝ → ℝ → ℝ) :
    IsDimMicrofluidicSol D χ α_n c_sat α_nd D_B α_B M_g M_d W I Ω C_n C_d B ↔
      ∀ T ∈ I, ∀ X ∈ Ω, DifferentiableAt ℝ (fun S ↦ C_n S X) T ∧
        DifferentiableAt ℝ (fun S ↦ C_d S X) T ∧ DifferentiableAt ℝ (fun S ↦ B S X) T ∧
        DifferentiableAt ℝ (C_n T) X ∧ DifferentiableAt ℝ (B T) X ∧
        DifferentiableAt ℝ (dimCellFlux D χ C_n B T) X ∧
        DifferentiableAt ℝ (fun Y ↦ D_B * deriv (B T) Y) X ∧
        deriv (fun S ↦ C_n S X) T = deriv (dimCellFlux D χ C_n B T) X +
          α_n * M_g (B T X) * C_n T X * (1 - C_n T X / c_sat) - α_nd * M_d (B T X) * C_n T X ∧
        deriv (fun S ↦ C_d S X) T = α_nd * M_d (B T X) * C_n T X ∧
        deriv (fun S ↦ B S X) T =
          deriv (fun Y ↦ D_B * deriv (B T) Y) X - α_B * W (B T X) (C_n T X) := by rfl

/-- Classical solution predicate for the reduced dimensional `(C_n, B)` microfluidic system. -/
def IsReducedDimSol (D χ α_n c_sat D_B α_B : ℝ) (M_g : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (I Ω : Set ℝ) (C_n B : ℝ → ℝ → ℝ) : Prop :=
  ∀ T ∈ I, ∀ X ∈ Ω,
    DifferentiableAt ℝ (fun S ↦ C_n S X) T ∧ DifferentiableAt ℝ (fun S ↦ B S X) T ∧
      DifferentiableAt ℝ (C_n T) X ∧ DifferentiableAt ℝ (B T) X ∧
      DifferentiableAt ℝ (dimCellFlux D χ C_n B T) X ∧
      DifferentiableAt ℝ (fun Y ↦ D_B * deriv (B T) Y) X ∧
      deriv (fun S ↦ C_n S X) T = deriv (dimCellFlux D χ C_n B T) X +
        α_n * M_g (B T X) * C_n T X * (1 - C_n T X / c_sat) ∧
      deriv (fun S ↦ B S X) T =
        deriv (fun Y ↦ D_B * deriv (B T) Y) X - α_B * W (B T X) (C_n T X)

/-- Characterization of `IsReducedDimSol`. -/
@[simp, grind =] theorem isReducedDimSol_iff (D χ α_n c_sat D_B α_B : ℝ) (M_g : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) (I Ω : Set ℝ) (C_n B : ℝ → ℝ → ℝ) :
    IsReducedDimSol D χ α_n c_sat D_B α_B M_g W I Ω C_n B ↔
      ∀ T ∈ I, ∀ X ∈ Ω, DifferentiableAt ℝ (fun S ↦ C_n S X) T ∧
        DifferentiableAt ℝ (fun S ↦ B S X) T ∧ DifferentiableAt ℝ (C_n T) X ∧
        DifferentiableAt ℝ (B T) X ∧ DifferentiableAt ℝ (dimCellFlux D χ C_n B T) X ∧
        DifferentiableAt ℝ (fun Y ↦ D_B * deriv (B T) Y) X ∧
        deriv (fun S ↦ C_n S X) T = deriv (dimCellFlux D χ C_n B T) X +
          α_n * M_g (B T X) * C_n T X * (1 - C_n T X / c_sat) ∧
        deriv (fun S ↦ B S X) T =
          deriv (fun Y ↦ D_B * deriv (B T) Y) X - α_B * W (B T X) (C_n T X) := by rfl

/-- Setting `α_{nd} = 0` decouples the dead-cell slave equation from `(C_n, B)`. -/
theorem isDimMicrofluidicSol_zero_death_iff (D χ α_n c_sat D_B α_B : ℝ) (M_g M_d : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) (I Ω : Set ℝ) (C_n C_d B : ℝ → ℝ → ℝ) :
    IsDimMicrofluidicSol D χ α_n c_sat 0 D_B α_B M_g M_d W I Ω C_n C_d B ↔
      IsReducedDimSol D χ α_n c_sat D_B α_B M_g W I Ω C_n B ∧
        ∀ T ∈ I, ∀ X ∈ Ω,
          DifferentiableAt ℝ (fun S ↦ C_d S X) T ∧ deriv (fun S ↦ C_d S X) T = 0 := by
  refine ⟨fun h ↦ ⟨fun T hT X hX ↦ ?_, fun T hT X hX ↦ ?_⟩, fun ⟨hred, hcd⟩ T hT X hX ↦ ?_⟩
  · rcases h T hT X hX with ⟨h1, _, h3, h4, h5, h6, h7, h8, _, h10⟩
    exact ⟨h1, h3, h4, h5, h6, h7, by simpa using h8, h10⟩
  · rcases h T hT X hX with ⟨_, h2, _, _, _, _, _, _, h9, _⟩; exact ⟨h2, by simpa using h9⟩
  · rcases hred T hT X hX with ⟨h1, h3, h4, h5, h6, h7, h8, h10⟩
    rcases hcd T hT X hX with ⟨h2, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, by simpa using h8, by simpa using h9, h10⟩

/-- Dimensional boundary conditions on `I`: zero cell flux at `0, L` and `B = B_L, B_R`. -/
def HasDimMicrofluidicBC (D χ L : ℝ) (B_L B_R : ℝ → ℝ) (I : Set ℝ) (C_n B : ℝ → ℝ → ℝ) : Prop :=
  ∀ T ∈ I, DifferentiableAt ℝ (C_n T) 0 ∧ DifferentiableAt ℝ (B T) 0 ∧
    DifferentiableAt ℝ (C_n T) L ∧ DifferentiableAt ℝ (B T) L ∧
    dimCellFlux D χ C_n B T 0 = 0 ∧ dimCellFlux D χ C_n B T L = 0 ∧
    B T 0 = B_L T ∧ B T L = B_R T

/-- Characterization of `HasDimMicrofluidicBC`. -/
@[simp, grind =] theorem hasDimMicrofluidicBC_iff (D χ L : ℝ) (B_L B_R : ℝ → ℝ) (I : Set ℝ)
    (C_n B : ℝ → ℝ → ℝ) :
    HasDimMicrofluidicBC D χ L B_L B_R I C_n B ↔
      ∀ T ∈ I, DifferentiableAt ℝ (C_n T) 0 ∧ DifferentiableAt ℝ (B T) 0 ∧
        DifferentiableAt ℝ (C_n T) L ∧ DifferentiableAt ℝ (B T) L ∧
        dimCellFlux D χ C_n B T 0 = 0 ∧ dimCellFlux D χ C_n B T L = 0 ∧
        B T 0 = B_L T ∧ B T L = B_R T := by rfl

/-- Dimensionless boundary conditions on `I`: zero cell flux at `0, 1` and `v = ψ₁, ψ₂`. -/
def HasDimensionlessMicrofluidicBC (pi₁ pi₂ : ℝ) (ψ₁ ψ₂ : ℝ → ℝ) (I : Set ℝ)
    (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ (u t) 0 ∧ DifferentiableAt ℝ (v t) 0 ∧
    DifferentiableAt ℝ (u t) 1 ∧ DifferentiableAt ℝ (v t) 1 ∧
    dimlessCellFlux pi₁ pi₂ u v t 0 = 0 ∧ dimlessCellFlux pi₁ pi₂ u v t 1 = 0 ∧
    v t 0 = ψ₁ t ∧ v t 1 = ψ₂ t

/-- Characterization of `HasDimensionlessMicrofluidicBC`. -/
@[simp, grind =] theorem hasDimensionlessMicrofluidicBC_iff (pi₁ pi₂ : ℝ) (ψ₁ ψ₂ : ℝ → ℝ)
    (I : Set ℝ) (u v : ℝ → ℝ → ℝ) :
    HasDimensionlessMicrofluidicBC pi₁ pi₂ ψ₁ ψ₂ I u v ↔
      ∀ t ∈ I, DifferentiableAt ℝ (u t) 0 ∧ DifferentiableAt ℝ (v t) 0 ∧
        DifferentiableAt ℝ (u t) 1 ∧ DifferentiableAt ℝ (v t) 1 ∧
        dimlessCellFlux pi₁ pi₂ u v t 0 = 0 ∧ dimlessCellFlux pi₁ pi₂ u v t 1 = 0 ∧
        v t 0 = ψ₁ t ∧ v t 1 = ψ₂ t := by rfl

/-- Dimensionless rescaling `(t, x) ↦ F(t / α_n, L * x) / scale` of a dimensional field `F`. -/
noncomputable def rescaledField (scale L α_n : ℝ) (F : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  F (t / α_n) (L * x) / scale

/-- Defining equation for `rescaledField`. -/
theorem rescaledField_def (scale L α_n : ℝ) (F : ℝ → ℝ → ℝ) :
    rescaledField scale L α_n F = fun t x ↦ F (t / α_n) (L * x) / scale := by rfl

/-- Pointwise evaluation of `rescaledField`. -/
@[simp, grind =] theorem rescaledField_apply (scale L α_n : ℝ) (F : ℝ → ℝ → ℝ) (t x : ℝ) :
    rescaledField scale L α_n F t x = F (t / α_n) (L * x) / scale := by rfl

/-- Dimensionless parameter `Π₁ = D / (α_n L²)`. -/
noncomputable def piOne (D α_n L : ℝ) : ℝ := D / (α_n * L ^ 2)

/-- Defining equation for `piOne`. -/
theorem piOne_def (D α_n L : ℝ) : piOne D α_n L = D / (α_n * L ^ 2) := by rfl

/-- Evaluation lemma for `piOne`. -/
@[simp, grind =] theorem piOne_apply (D α_n L : ℝ) : piOne D α_n L = D / (α_n * L ^ 2) := by rfl

/-- Dimensionless parameter `Π₂ = χ B^* / (α_n L²)`. -/
noncomputable def piTwo (χ B_star α_n L : ℝ) : ℝ := χ * B_star / (α_n * L ^ 2)

/-- Defining equation for `piTwo`. -/
theorem piTwo_def (χ B_star α_n L : ℝ) : piTwo χ B_star α_n L = χ * B_star / (α_n * L ^ 2) := by rfl

/-- Evaluation lemma for `piTwo`. -/
@[simp, grind =] theorem piTwo_apply (χ B_star α_n L : ℝ) :
    piTwo χ B_star α_n L = χ * B_star / (α_n * L ^ 2) := by rfl

/-- Dimensionless parameter `Π₃ = D_B / (α_n L²)`. -/
noncomputable def piThree (D_B α_n L : ℝ) : ℝ := D_B / (α_n * L ^ 2)

/-- Defining equation for `piThree`. -/
theorem piThree_def (D_B α_n L : ℝ) : piThree D_B α_n L = D_B / (α_n * L ^ 2) := by rfl

/-- Evaluation lemma for `piThree`. -/
@[simp, grind =] theorem piThree_apply (D_B α_n L : ℝ) :
    piThree D_B α_n L = D_B / (α_n * L ^ 2) := by rfl

/-- Exact dimensionless consumption parameter `Π₄ = α_B / (α_n B^*)`. -/
noncomputable def piFour (α_B α_n B_star : ℝ) : ℝ := α_B / (α_n * B_star)

/-- Defining equation for `piFour`. -/
theorem piFour_def (α_B α_n B_star : ℝ) : piFour α_B α_n B_star = α_B / (α_n * B_star) := by rfl

/-- Evaluation lemma for `piFour`. -/
@[simp, grind =] theorem piFour_apply (α_B α_n B_star : ℝ) :
    piFour α_B α_n B_star = α_B / (α_n * B_star) := by rfl

/-- Consumption parameter formula `α_B c_sat / (α_n B^*)` printed in `eq:Pi_4`. -/
noncomputable def piFourPaper (α_B c_sat α_n B_star : ℝ) : ℝ := α_B * c_sat / (α_n * B_star)

/-- Defining equation for `piFourPaper`. -/
theorem piFourPaper_def (α_B c_sat α_n B_star : ℝ) :
    piFourPaper α_B c_sat α_n B_star = α_B * c_sat / (α_n * B_star) := by rfl

/-- Evaluation lemma for `piFourPaper`. -/
@[simp, grind =] theorem piFourPaper_apply (α_B c_sat α_n B_star : ℝ) :
    piFourPaper α_B c_sat α_n B_star = α_B * c_sat / (α_n * B_star) := by rfl

/-- Dimensionless growth modifier `m(v) = M_g(B^* v)`. -/
def dimlessGrowth (M_g : ℝ → ℝ) (B_star v : ℝ) : ℝ := M_g (B_star * v)

/-- Defining equation for `dimlessGrowth`. -/
theorem dimlessGrowth_def (M_g : ℝ → ℝ) (B_star : ℝ) :
    dimlessGrowth M_g B_star = fun v ↦ M_g (B_star * v) := by rfl

/-- Evaluation lemma for `dimlessGrowth`. -/
@[simp, grind =] theorem dimlessGrowth_apply (M_g : ℝ → ℝ) (B_star v : ℝ) :
    dimlessGrowth M_g B_star v = M_g (B_star * v) := by rfl

/-- Dimensionless consumption rate `w(v, u) = W(B^* v, c_sat u)`. -/
def dimlessConsumption (W : ℝ → ℝ → ℝ) (B_star c_sat v u : ℝ) : ℝ :=
  W (B_star * v) (c_sat * u)

/-- Defining equation for `dimlessConsumption`. -/
theorem dimlessConsumption_def (W : ℝ → ℝ → ℝ) (B_star c_sat : ℝ) :
    dimlessConsumption W B_star c_sat = fun v u ↦ W (B_star * v) (c_sat * u) := by rfl

/-- Evaluation lemma for `dimlessConsumption`. -/
@[simp, grind =] theorem dimlessConsumption_apply (W : ℝ → ℝ → ℝ) (B_star c_sat v u : ℝ) :
    dimlessConsumption W B_star c_sat v u = W (B_star * v) (c_sat * u) := by rfl

/-- Classical solution predicate for the dimensionless microfluidic `(u, v)` system on `I × Ω`
(using `- pi₄ w(v, u)` matching `eq:igoverning_b` and `eq:governing_dimensionless_1b`). -/
def IsDimensionlessMicrofluidicSol (pi₁ pi₂ pi₃ pi₄ : ℝ) (m : ℝ → ℝ) (w : ℝ → ℝ → ℝ)
    (I Ω : Set ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
      DifferentiableAt ℝ (u t) x ∧ DifferentiableAt ℝ (v t) x ∧
      DifferentiableAt ℝ (dimlessCellFlux pi₁ pi₂ u v t) x ∧
      DifferentiableAt ℝ (fun y ↦ pi₃ * deriv (v t) y) x ∧
      deriv (fun s ↦ u s x) t =
        deriv (dimlessCellFlux pi₁ pi₂ u v t) x + m (v t x) * u t x * (1 - u t x) ∧
      deriv (fun s ↦ v s x) t =
        deriv (fun y ↦ pi₃ * deriv (v t) y) x - pi₄ * w (v t x) (u t x)

/-- Characterization of `IsDimensionlessMicrofluidicSol`. -/
@[simp, grind =] theorem isDimensionlessMicrofluidicSol_iff (pi₁ pi₂ pi₃ pi₄ : ℝ) (m : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (I Ω : Set ℝ) (u v : ℝ → ℝ → ℝ) :
    IsDimensionlessMicrofluidicSol pi₁ pi₂ pi₃ pi₄ m w I Ω u v ↔
      ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧ DifferentiableAt ℝ (u t) x ∧
        DifferentiableAt ℝ (v t) x ∧ DifferentiableAt ℝ (dimlessCellFlux pi₁ pi₂ u v t) x ∧
        DifferentiableAt ℝ (fun y ↦ pi₃ * deriv (v t) y) x ∧
        deriv (fun s ↦ u s x) t =
          deriv (dimlessCellFlux pi₁ pi₂ u v t) x + m (v t x) * u t x * (1 - u t x) ∧
        deriv (fun s ↦ v s x) t =
          deriv (fun y ↦ pi₃ * deriv (v t) y) x - pi₄ * w (v t x) (u t x) := by rfl

/-- Equivalence of `IsDimensionlessMicrofluidicSol` with the expanded PDE form. -/
theorem isDimensionlessMicrofluidicSol_iff_expanded {pi₁ pi₂ pi₃ pi₄ : ℝ} {m : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} {I Ω : Set ℝ} {u v : ℝ → ℝ → ℝ}
    (hu₂ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (deriv (u t)) x)
    (hv₂ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (deriv (v t)) x)
    (hvu : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun y ↦ deriv (v t) y * u t y) x) :
    IsDimensionlessMicrofluidicSol pi₁ pi₂ pi₃ pi₄ m w I Ω u v ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (fun s ↦ v s x) t ∧
          DifferentiableAt ℝ (u t) x ∧ DifferentiableAt ℝ (v t) x ∧
          deriv (fun s ↦ u s x) t =
            pi₁ * deriv (deriv (u t)) x - pi₂ * deriv (fun y ↦ deriv (v t) y * u t y) x +
              m (v t x) * u t x * (1 - u t x) ∧
          deriv (fun s ↦ v s x) t = pi₃ * deriv (deriv (v t)) x - pi₄ * w (v t x) (u t x) := by
  have hflux_id : ∀ t ∈ I, ∀ x ∈ Ω, HasDerivAt (dimlessCellFlux pi₁ pi₂ u v t)
      (pi₁ * deriv (deriv (u t)) x - pi₂ * deriv (fun y ↦ deriv (v t) y * u t y) x) x := by
    intro t ht x hx
    have hsub := ((hu₂ t ht x hx).hasDerivAt.const_mul pi₁).fun_sub
      ((hvu t ht x hx).hasDerivAt.const_mul pi₂)
    have hcongr : (fun y ↦ pi₁ * deriv (u t) y - pi₂ * (deriv (v t) y * u t y)) =
        dimlessCellFlux pi₁ pi₂ u v t := by ext y; simp only [dimlessCellFlux_apply]; ring
    rwa [hcongr] at hsub
  refine ⟨fun h t ht x hx ↦ ?_, fun h t ht x hx ↦ ?_⟩
  · rcases h t ht x hx with ⟨h1, h2, h3, h4, _, _, h7, h8⟩
    exact ⟨h1, h2, h3, h4, by rw [(hflux_id t ht x hx).deriv] at h7; exact h7,
      by rw [((hv₂ t ht x hx).hasDerivAt.const_mul pi₃).deriv] at h8; exact h8⟩
  · rcases h t ht x hx with ⟨h1, h2, h3, h4, h7, h8⟩
    have hf := hflux_id t ht x hx
    have hvf := (hv₂ t ht x hx).hasDerivAt.const_mul pi₃
    exact ⟨h1, h2, h3, h4, hf.differentiableAt, hvf.differentiableAt,
      by rw [hf.deriv]; exact h7, by rw [hvf.deriv]; exact h8⟩

private lemma differentiableAt_rescale_time {f : ℝ → ℝ} {scale α_n t : ℝ}
    (hf : DifferentiableAt ℝ f (t / α_n)) :
    DifferentiableAt ℝ (fun s ↦ f (s / α_n) / scale) t := by
  have ht : HasDerivAt (fun s : ℝ ↦ s / α_n) α_n⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id' t).div_const α_n
  exact ((hf.hasDerivAt.comp t ht).div_const scale).differentiableAt

private lemma deriv_rescale_time {f : ℝ → ℝ} {scale α_n t : ℝ}
    (hf : DifferentiableAt ℝ f (t / α_n)) :
    deriv (fun s ↦ f (s / α_n) / scale) t = deriv f (t / α_n) / (α_n * scale) := by
  have ht : HasDerivAt (fun s : ℝ ↦ s / α_n) α_n⁻¹ t := by
    simpa [one_div] using (hasDerivAt_id' t).div_const α_n
  have hc : HasDerivAt (fun s ↦ f (s / α_n) / scale) (deriv f (t / α_n) * α_n⁻¹ / scale) t :=
    (hf.hasDerivAt.comp t ht).div_const scale
  rw [hc.deriv]; ring

private lemma differentiableAt_rescale_space {f : ℝ → ℝ} {scale L x : ℝ}
    (hf : DifferentiableAt ℝ f (L * x)) :
    DifferentiableAt ℝ (fun y ↦ f (L * y) / scale) x := by
  have hx : HasDerivAt (fun y : ℝ ↦ L * y) L x := by simpa using (hasDerivAt_id' x).const_mul L
  exact ((hf.hasDerivAt.comp x hx).div_const scale).differentiableAt

private lemma deriv_rescale_space_uncond {f : ℝ → ℝ} {scale L y : ℝ}
    (hs : scale ≠ 0) (hL : L ≠ 0) :
    deriv (fun z ↦ f (L * z) / scale) y = L * deriv f (L * y) / scale := by
  by_cases hf : DifferentiableAt ℝ f (L * y)
  · have hx : HasDerivAt (fun z : ℝ ↦ L * z) L y := by simpa using (hasDerivAt_id' y).const_mul L
    have hc : HasDerivAt (fun z ↦ f (L * z) / scale) (deriv f (L * y) * L / scale) y :=
      (hf.hasDerivAt.comp y hx).div_const scale
    rw [hc.deriv]; ring
  · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ f (L * z) / scale) y := by
      intro hdy
      have hmul_eq : (fun z ↦ scale * (f (L * z) / scale)) = fun z ↦ f (L * z) := by
        ext z; exact mul_div_cancel₀ _ hs
      have h0 : HasDerivAt (fun z ↦ f (L * z)) (scale * deriv (fun z ↦ f (L * z) / scale) y) y :=
        hmul_eq ▸ (hdy.hasDerivAt.const_mul scale)
      have h1 : HasDerivAt (fun z ↦ f (L * z))
          (scale * deriv (fun z ↦ f (L * z) / scale) y) (L⁻¹ * (L * y)) := by
        rwa [inv_mul_cancel_left₀ hL]
      have hinv : HasDerivAt (fun w : ℝ ↦ L⁻¹ * w) L⁻¹ (L * y) := by
        simpa using (hasDerivAt_id' (L * y)).const_mul L⁻¹
      have hcomp := h1.comp (L * y) hinv
      have hlin : (fun w : ℝ ↦ f (L * (L⁻¹ * w))) = f := by ext w; simp [hL]
      rw [Function.comp_def, hlin] at hcomp; exact hf hcomp.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnd]; ring

private lemma dimlessCellFlux_rescale {D χ c_sat B_star L α_n : ℝ}
    (hc : c_sat ≠ 0) (hB : B_star ≠ 0) (hL : L ≠ 0) (hα : α_n ≠ 0)
    (C_n B : ℝ → ℝ → ℝ) (t y : ℝ) :
    dimlessCellFlux (piOne D α_n L) (piTwo χ B_star α_n L)
      (rescaledField c_sat L α_n C_n) (rescaledField B_star L α_n B) t y =
      dimCellFlux D χ C_n B (t / α_n) (L * y) / (α_n * c_sat * L) := by
  have hdu : deriv (rescaledField c_sat L α_n C_n t) y =
      L * deriv (C_n (t / α_n)) (L * y) / c_sat :=
    deriv_rescale_space_uncond hc hL
  have hdv : deriv (rescaledField B_star L α_n B t) y =
      L * deriv (B (t / α_n)) (L * y) / B_star :=
    deriv_rescale_space_uncond hB hL
  simp only [dimlessCellFlux_apply, piOne_apply, piTwo_apply, dimCellFlux_apply, hdu, hdv,
    rescaledField_apply]
  field_simp [hc, hB, hL, hα]

/-- **Non-dimensionalization theorem**: rescaling a solution `(C_n, B)` of `IsReducedDimSol`
produces a solution `(u, v)` of `IsDimensionlessMicrofluidicSol`. -/
theorem isDimensionlessMicrofluidicSol_of_isReducedDimSol
    {D χ α_n c_sat B_star L D_B α_B : ℝ} {M_g : ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    {I_T Ω_X I_t Ω_x : Set ℝ} {C_n B : ℝ → ℝ → ℝ}
    (hc : c_sat ≠ 0) (hB : B_star ≠ 0) (hL : L ≠ 0) (hα : α_n ≠ 0)
    (hI : ∀ t ∈ I_t, t / α_n ∈ I_T) (hΩ : ∀ x ∈ Ω_x, L * x ∈ Ω_X)
    (hsol : IsReducedDimSol D χ α_n c_sat D_B α_B M_g W I_T Ω_X C_n B) :
    IsDimensionlessMicrofluidicSol (piOne D α_n L) (piTwo χ B_star α_n L)
      (piThree D_B α_n L) (piFour α_B α_n B_star) (dimlessGrowth M_g B_star)
      (dimlessConsumption W B_star c_sat) I_t Ω_x
      (rescaledField c_sat L α_n C_n) (rescaledField B_star L α_n B) := by
  intro t ht x hx
  set T := t / α_n; set X := L * x
  set u := rescaledField c_sat L α_n C_n; set v := rescaledField B_star L α_n B
  rcases hsol T (hI t ht) X (hΩ x hx) with
    ⟨hCnT, hBT, hCnX, hBX, hfluxX, hBfluxX, hpdeCn, hpdeB⟩
  have hflux_eq : dimlessCellFlux (piOne D α_n L) (piTwo χ B_star α_n L) u v t =
      fun y ↦ dimCellFlux D χ C_n B T (L * y) / (α_n * c_sat * L) :=
    funext fun y ↦ dimlessCellFlux_rescale hc hB hL hα C_n B t y
  have hBflux_eq : (fun y ↦ piThree D_B α_n L * deriv (v t) y) =
      fun y ↦ (D_B * deriv (B T) (L * y)) / (α_n * B_star * L) := by
    ext y
    have hdv : deriv (v t) y = L * deriv (B T) (L * y) / B_star := deriv_rescale_space_uncond hB hL
    simp only [piThree_apply, hdv]; field_simp [hB, hL, hα]
  have hflux_deriv : deriv (dimlessCellFlux (piOne D α_n L) (piTwo χ B_star α_n L) u v t) x =
      L * deriv (dimCellFlux D χ C_n B T) X / (α_n * c_sat * L) := by
    rw [hflux_eq]; exact deriv_rescale_space_uncond (mul_ne_zero (mul_ne_zero hα hc) hL) hL
  have hBflux_deriv : deriv (fun y ↦ piThree D_B α_n L * deriv (v t) y) x =
      L * deriv (fun Y ↦ D_B * deriv (B T) Y) X / (α_n * B_star * L) := by
    rw [hBflux_eq]
    exact deriv_rescale_space_uncond (f := fun Y ↦ D_B * deriv (B T) Y)
      (mul_ne_zero (mul_ne_zero hα hB) hL) hL
  refine ⟨differentiableAt_rescale_time hCnT, differentiableAt_rescale_time hBT,
    differentiableAt_rescale_space hCnX, differentiableAt_rescale_space hBX,
    hflux_eq ▸ differentiableAt_rescale_space hfluxX,
    hBflux_eq ▸ differentiableAt_rescale_space hBfluxX, ?_, ?_⟩
  · rw [show deriv (fun s ↦ u s x) t = deriv (fun S ↦ C_n S X) T / (α_n * c_sat) from
      deriv_rescale_time hCnT, hpdeCn, hflux_deriv]
    simp only [dimlessGrowth_apply, u, v, rescaledField_apply, T, X]
    field_simp [hc, hB, hL, hα]
  · rw [show deriv (fun s ↦ v s x) t = deriv (fun S ↦ B S X) T / (α_n * B_star) from
      deriv_rescale_time hBT, hpdeB, hBflux_deriv]
    simp only [piFour_apply, dimlessConsumption_apply, u, v, rescaledField_apply, T, X,
      mul_div_cancel₀ _ hB, mul_div_cancel₀ _ hc]
    field_simp [hB, hL, hα]

/-- Specialization of `isDimensionlessMicrofluidicSol_of_isReducedDimSol` to
`(0, T_max) × (0, L)`. -/
theorem isDimensionlessMicrofluidicSol_Ioo_of_isReducedDimSol
    {D χ α_n c_sat B_star L T_max D_B α_B : ℝ} {M_g : ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    {C_n B : ℝ → ℝ → ℝ} (hc : 0 < c_sat) (hB : 0 < B_star) (hL : 0 < L) (hα : 0 < α_n)
    (hsol : IsReducedDimSol D χ α_n c_sat D_B α_B M_g W (Ioo 0 T_max) (Ioo 0 L) C_n B) :
    IsDimensionlessMicrofluidicSol (piOne D α_n L) (piTwo χ B_star α_n L)
      (piThree D_B α_n L) (piFour α_B α_n B_star) (dimlessGrowth M_g B_star)
      (dimlessConsumption W B_star c_sat) (Ioo 0 (α_n * T_max)) (Ioo 0 1)
      (rescaledField c_sat L α_n C_n) (rescaledField B_star L α_n B) :=
  isDimensionlessMicrofluidicSol_of_isReducedDimSol hc.ne' hB.ne' hL.ne' hα.ne'
    (fun t ht ↦ Set.mem_Ioo.2 ⟨div_pos ht.1 hα, (div_lt_iff₀' hα).mpr ht.2⟩)
    (fun x hx ↦ Set.mem_Ioo.2 ⟨mul_pos hL hx.1, by simpa using mul_lt_mul_of_pos_left hx.2 hL⟩)
    hsol

/-- Exact rescaling of `HasDimMicrofluidicBC` into `HasDimensionlessMicrofluidicBC`. -/
theorem hasDimensionlessMicrofluidicBC_of_hasDimMicrofluidicBC
    {D χ L c_sat B_star α_n : ℝ} {B_L B_R : ℝ → ℝ} {I_T I_t : Set ℝ} {C_n B : ℝ → ℝ → ℝ}
    (hc : c_sat ≠ 0) (hB : B_star ≠ 0) (hL : L ≠ 0) (hα : α_n ≠ 0)
    (hI : ∀ t ∈ I_t, t / α_n ∈ I_T)
    (hbc : HasDimMicrofluidicBC D χ L B_L B_R I_T C_n B) :
    HasDimensionlessMicrofluidicBC (piOne D α_n L) (piTwo χ B_star α_n L)
      (fun t ↦ B_L (t / α_n) / B_star) (fun t ↦ B_R (t / α_n) / B_star) I_t
      (rescaledField c_sat L α_n C_n) (rescaledField B_star L α_n B) := by
  intro t ht
  rcases hbc (t / α_n) (hI t ht) with ⟨hCn0, hB0, hCnL, hBL, hf0, hfL, hBL_val, hBR_val⟩
  have hu0 : DifferentiableAt ℝ (rescaledField c_sat L α_n C_n t) 0 :=
    differentiableAt_rescale_space (by simpa [mul_zero] using hCn0)
  have hv0 : DifferentiableAt ℝ (rescaledField B_star L α_n B t) 0 :=
    differentiableAt_rescale_space (by simpa [mul_zero] using hB0)
  have hu1 : DifferentiableAt ℝ (rescaledField c_sat L α_n C_n t) 1 :=
    differentiableAt_rescale_space (by simpa [mul_one] using hCnL)
  have hv1 : DifferentiableAt ℝ (rescaledField B_star L α_n B t) 1 :=
    differentiableAt_rescale_space (by simpa [mul_one] using hBL)
  refine ⟨hu0, hv0, hu1, hv1, ?_, ?_, ?_, ?_⟩
  · rw [dimlessCellFlux_rescale hc hB hL hα, mul_zero, hf0, zero_div]
  · rw [dimlessCellFlux_rescale hc hB hL hα, mul_one, hfL, zero_div]
  · simp [rescaledField_apply, mul_zero, hBL_val]
  · simp [rescaledField_apply, mul_one, hBR_val]

end MicrofluidicPDE

/-! ### 2. Chemotaxis parabolic PDE and outer hyperbolic PDE (Sections 2.1–2.2.1) -/

section ChemotaxisAndOuterPDE

/-- Classical solution predicate for `u_t + (α u)_x = D u_{xx} + β u (1 - u)` on `I × Ω`. -/
def IsChemotaxisParabolicSol (α β : ℝ → ℝ → ℝ) (D : ℝ) (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x ∧
      DifferentiableAt ℝ (deriv (u t)) x ∧ DifferentiableAt ℝ (fun y ↦ α t y * u t y) x ∧
      deriv (fun s ↦ u s x) t + deriv (fun y ↦ α t y * u t y) x =
        D * deriv (deriv (u t)) x + β t x * u t x * (1 - u t x)

/-- Characterization of `IsChemotaxisParabolicSol`. -/
@[simp, grind =] theorem isChemotaxisParabolicSol_iff (α β : ℝ → ℝ → ℝ) (D : ℝ) (I Ω : Set ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsChemotaxisParabolicSol α β D I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (u t) x ∧ DifferentiableAt ℝ (deriv (u t)) x ∧
        DifferentiableAt ℝ (fun y ↦ α t y * u t y) x ∧
        deriv (fun s ↦ u s x) t + deriv (fun y ↦ α t y * u t y) x =
          D * deriv (deriv (u t)) x + β t x * u t x * (1 - u t x) := by rfl

/-- Zero-flux boundary conditions `D u_x - α(t, x) u = 0` at `x = 0` and `x = L`. -/
def HasZeroFluxBC (α : ℝ → ℝ → ℝ) (D L : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ (u t) 0 ∧ DifferentiableAt ℝ (u t) L ∧
    D * deriv (u t) 0 - α t 0 * u t 0 = 0 ∧ D * deriv (u t) L - α t L * u t L = 0

/-- Characterization of `HasZeroFluxBC`. -/
@[simp, grind =] theorem hasZeroFluxBC_iff (α : ℝ → ℝ → ℝ) (D L : ℝ) (I : Set ℝ)
    (u : ℝ → ℝ → ℝ) :
    HasZeroFluxBC α D L I u ↔
      ∀ t ∈ I, DifferentiableAt ℝ (u t) 0 ∧ DifferentiableAt ℝ (u t) L ∧
        D * deriv (u t) 0 - α t 0 * u t 0 = 0 ∧ D * deriv (u t) L - α t L * u t L = 0 := by rfl

/-- If `u` satisfies zero-flux at `x = 0` and `u_x(t, 0) = 0` with `α(t, 0) ≠ 0`, then `u(t, 0) = 0`
(Section 2.2.1 boundary data for the second characteristic family). -/
theorem eq_zero_at_zero_of_hasZeroFluxBC_of_deriv_zero {α : ℝ → ℝ → ℝ} {D L : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hbc : HasZeroFluxBC α D L I u) {t : ℝ} (ht : t ∈ I)
    (hdx : deriv (u t) 0 = 0) (hα : α t 0 ≠ 0) : u t 0 = 0 := by
  have h0 := (hbc t ht).2.2.1
  rw [hdx, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
  exact h0.resolve_left hα

/-- In the zero-diffusion outer limit `D = 0`, zero-flux at `x = 0` and `α(t, 0) ≠ 0` force
`u(t, 0) = 0`. -/
theorem eq_zero_at_zero_of_hasZeroFluxBC_zero_diffusion {α : ℝ → ℝ → ℝ} {L : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hbc : HasZeroFluxBC α 0 L I u) {t : ℝ} (ht : t ∈ I) (hα : α t 0 ≠ 0) :
    u t 0 = 0 := by
  have h0 := (hbc t ht).2.2.1
  rw [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h0
  exact h0.resolve_left hα

/-- Initial condition `u(0, x) = u_0(x)` on `Ω`. -/
def HasInitialCondition (u₀ : ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x ∈ Ω, u 0 x = u₀ x

/-- Characterization of `HasInitialCondition`. -/
@[simp, grind =] theorem hasInitialCondition_iff (u₀ : ℝ → ℝ) (Ω : Set ℝ) (u : ℝ → ℝ → ℝ) :
    HasInitialCondition u₀ Ω u ↔ ∀ x ∈ Ω, u 0 x = u₀ x := by rfl

/-- Classical solution predicate for the outer hyperbolic PDE `u_t + (α u)_x = β u (1 - u)`. -/
def IsOuterHyperbolicSol (α β : ℝ → ℝ → ℝ) (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x ∧
      DifferentiableAt ℝ (fun y ↦ α t y * u t y) x ∧
      deriv (fun s ↦ u s x) t + deriv (fun y ↦ α t y * u t y) x = β t x * u t x * (1 - u t x)

/-- Characterization of `IsOuterHyperbolicSol`. -/
@[simp, grind =] theorem isOuterHyperbolicSol_iff (α β : ℝ → ℝ → ℝ) (I Ω : Set ℝ)
    (u : ℝ → ℝ → ℝ) :
    IsOuterHyperbolicSol α β I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        DifferentiableAt ℝ (u t) x ∧ DifferentiableAt ℝ (fun y ↦ α t y * u t y) x ∧
        deriv (fun s ↦ u s x) t + deriv (fun y ↦ α t y * u t y) x =
          β t x * u t x * (1 - u t x) := by rfl

/-- Equivalence of `IsOuterHyperbolicSol` with `u_t + α u_x + α_x u = β u (1 - u)`. -/
theorem isOuterHyperbolicSol_iff_expanded {α β : ℝ → ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hα : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (α t) x) :
    IsOuterHyperbolicSol α β I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧ DifferentiableAt ℝ (u t) x ∧
          deriv (fun s ↦ u s x) t + α t x * deriv (u t) x + deriv (α t) x * u t x =
            β t x * u t x * (1 - u t x) := by
  refine ⟨fun h t ht x hx ↦ ?_, fun h t ht x hx ↦ ?_⟩
  · rcases h t ht x hx with ⟨htd, hxd, _, hpde⟩
    exact ⟨htd, hxd,
      by rw [((hα t ht x hx).hasDerivAt.fun_mul hxd.hasDerivAt).deriv] at hpde; linarith⟩
  · rcases h t ht x hx with ⟨htd, hxd, hpde⟩
    have hmul := (hα t ht x hx).hasDerivAt.fun_mul hxd.hasDerivAt
    exact ⟨htd, hxd, hmul.differentiableAt, by rw [hmul.deriv]; linarith⟩

/-- Setting `D = 0` in `IsChemotaxisParabolicSol` reduces to `IsOuterHyperbolicSol`. -/
theorem isChemotaxisParabolicSol_zero_diffusion_iff {α β : ℝ → ℝ → ℝ} {I Ω : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hu₂ : ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (deriv (u t)) x) :
    IsChemotaxisParabolicSol α β 0 I Ω u ↔ IsOuterHyperbolicSol α β I Ω u :=
  ⟨fun h t ht x hx ↦ let ⟨h1, h2, _, h4, h5⟩ := h t ht x hx; ⟨h1, h2, h4, by simpa using h5⟩,
    fun h t ht x hx ↦ let ⟨h1, h2, h4, h5⟩ := h t ht x hx
      ⟨h1, h2, hu₂ t ht x hx, h4, by simpa using h5⟩⟩

end ChemotaxisAndOuterPDE

/-! ### 3. Characteristic families and boundary uniqueness (Section 2.2.1) -/

section CharacteristicFamilies

/-- First characteristic family (`eq:cF1_general`), emerging from `(t, x) = (0, s)`. -/
def IsFirstFamilyCharSol (α β : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (s : ℝ) (I : Set ℝ)
    (t x u : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ t 0 = 0 ∧ x 0 = s ∧ u 0 = u₀ s ∧
    ∀ τ ∈ I, HasDerivWithinAt t 1 I τ ∧ HasDerivWithinAt x (α (t τ) (x τ)) I τ ∧
      DifferentiableAt ℝ (α (t τ)) (x τ) ∧
      HasDerivWithinAt u (u τ * (β (t τ) (x τ) * (1 - u τ) - deriv (α (t τ)) (x τ))) I τ

/-- Characterization of `IsFirstFamilyCharSol`. -/
@[simp, grind =] theorem isFirstFamilyCharSol_iff (α β : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (s : ℝ)
    (I : Set ℝ) (t x u : ℝ → ℝ) :
    IsFirstFamilyCharSol α β u₀ s I t x u ↔
      0 ∈ I ∧ t 0 = 0 ∧ x 0 = s ∧ u 0 = u₀ s ∧
        ∀ τ ∈ I, HasDerivWithinAt t 1 I τ ∧ HasDerivWithinAt x (α (t τ) (x τ)) I τ ∧
          DifferentiableAt ℝ (α (t τ)) (x τ) ∧
          HasDerivWithinAt u
            (u τ * (β (t τ) (x τ) * (1 - u τ) - deriv (α (t τ)) (x τ))) I τ := by rfl

/-- Second characteristic family (`eq:cF2_general`), emerging from `(t, x) = (s, 0)`. -/
def IsSecondFamilyCharSol (α β : ℝ → ℝ → ℝ) (s : ℝ) (I : Set ℝ) (t x u : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ t 0 = s ∧ x 0 = 0 ∧ u 0 = 0 ∧
    ∀ τ ∈ I, HasDerivWithinAt t 1 I τ ∧ HasDerivWithinAt x (α (t τ) (x τ)) I τ ∧
      DifferentiableAt ℝ (α (t τ)) (x τ) ∧
      HasDerivWithinAt u (u τ * (β (t τ) (x τ) * (1 - u τ) - deriv (α (t τ)) (x τ))) I τ

/-- Characterization of `IsSecondFamilyCharSol`. -/
@[simp, grind =] theorem isSecondFamilyCharSol_iff (α β : ℝ → ℝ → ℝ) (s : ℝ) (I : Set ℝ)
    (t x u : ℝ → ℝ) :
    IsSecondFamilyCharSol α β s I t x u ↔
      0 ∈ I ∧ t 0 = s ∧ x 0 = 0 ∧ u 0 = 0 ∧
        ∀ τ ∈ I, HasDerivWithinAt t 1 I τ ∧ HasDerivWithinAt x (α (t τ) (x τ)) I τ ∧
          DifferentiableAt ℝ (α (t τ)) (x τ) ∧
          HasDerivWithinAt u
            (u τ * (β (t τ) (x τ) * (1 - u τ) - deriv (α (t τ)) (x τ))) I τ := by rfl

private lemma linear_time_eq {I : Set ℝ} (hIc : Convex ℝ I) (h0 : 0 ∈ I) {s : ℝ}
    {t : ℝ → ℝ} (ht0 : t 0 = s) (ht' : ∀ τ ∈ I, HasDerivWithinAt t 1 I τ) :
    ∀ τ ∈ I, t τ = s + τ := by
  intro τ hτ
  have hd : ∀ σ ∈ I, HasDerivWithinAt (fun r ↦ t r - (s + r)) 0 I σ := fun σ hσ ↦ by
    simpa using (ht' σ hσ).fun_sub ((hasDerivAt_id' σ).hasDerivWithinAt.const_add s)
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ _ ↦ norm_zero.le) hIc h0 hτ
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, ht0] at hnorm; linarith

/-- On a convex interval `I` containing `0`, the first family satisfies `t(τ) = τ`. -/
theorem time_eq_of_isFirstFamilyCharSol {α β : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {s : ℝ}
    {I : Set ℝ} (hIc : Convex ℝ I) {t x u : ℝ → ℝ}
    (hsol : IsFirstFamilyCharSol α β u₀ s I t x u) : ∀ τ ∈ I, t τ = τ := fun τ hτ ↦ by
  linarith [linear_time_eq hIc hsol.1 hsol.2.1 (fun σ hσ ↦ (hsol.2.2.2.2 σ hσ).1) τ hτ]

/-- On a convex interval `I` containing `0`, the second family satisfies `t(τ) = s + τ`. -/
theorem time_eq_of_isSecondFamilyCharSol {α β : ℝ → ℝ → ℝ} {s : ℝ} {I : Set ℝ}
    (hIc : Convex ℝ I) {t x u : ℝ → ℝ} (hsol : IsSecondFamilyCharSol α β s I t x u) :
    ∀ τ ∈ I, t τ = s + τ :=
  linear_time_eq hIc hsol.1 hsol.2.1 (fun σ hσ ↦ (hsol.2.2.2.2 σ hσ).1)

/-- The trivial profile `u ≡ 0` solves the `u`-equation of the second characteristic family. -/
theorem isSecondFamilyCharSol_zero_u {α β : ℝ → ℝ → ℝ} {s : ℝ} {I : Set ℝ} {t x : ℝ → ℝ}
    (h0 : 0 ∈ I) (ht0 : t 0 = s) (hx0 : x 0 = 0)
    (htx : ∀ τ ∈ I, HasDerivWithinAt t 1 I τ ∧ HasDerivWithinAt x (α (t τ) (x τ)) I τ ∧
      DifferentiableAt ℝ (α (t τ)) (x τ)) :
    IsSecondFamilyCharSol α β s I t x (fun _ ↦ 0) :=
  ⟨h0, ht0, hx0, rfl, fun τ hτ ↦ let ⟨h1, h2, h3⟩ := htx τ hτ
    ⟨h1, h2, h3, by simpa using hasDerivWithinAt_const τ I (0 : ℝ)⟩⟩

/-- General two-sided uniqueness on `[a, b]` for `u' = u * g` vanishing at `s₀ ∈ [a, b]`. -/
theorem eq_zero_on_Icc_of_hasDerivWithinAt_mul {u g : ℝ → ℝ} {a b s₀ M : ℝ}
    (hs₀ : s₀ ∈ Icc a b) (hu : ∀ τ ∈ Icc a b, HasDerivWithinAt u (u τ * g τ) (Icc a b) τ)
    (hg : ∀ τ ∈ Icc a b, |g τ| ≤ M) (hus₀ : u s₀ = 0) :
    ∀ τ ∈ Icc a b, u τ = 0 :=
  TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hu (K := M) (fun τ hτ ↦ by
    calc ‖u τ * g τ‖ = |g τ| * ‖u τ‖ := by simp [Real.norm_eq_abs, mul_comm]
    _ ≤ M * ‖u τ‖ := mul_le_mul_of_nonneg_right (hg τ hτ) (norm_nonneg _)) hs₀ hus₀

/-- **Boundary characteristic uniqueness (Section 2.2.1)**: on `[a, b]` containing `0` along
which `β(t(τ), x(τ))` and `α_x(t(τ), x(τ))` are continuous, every solution of the second
characteristic family `eq:cF2_general` satisfies `u ≡ 0` on `[a, b]`. -/
theorem eq_zero_on_Icc_of_isSecondFamilyCharSol {α β : ℝ → ℝ → ℝ} {s a b : ℝ}
    {t x u : ℝ → ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hsol : IsSecondFamilyCharSol α β s (Icc a b) t x u)
    (hβ : ContinuousOn (fun τ ↦ β (t τ) (x τ)) (Icc a b))
    (hαx : ContinuousOn (fun τ ↦ deriv (α (t τ)) (x τ)) (Icc a b)) :
    ∀ τ ∈ Icc a b, u τ = 0 := by
  have hu_cont : ContinuousOn u (Icc a b) :=
    fun τ hτ ↦ (hsol.2.2.2.2 τ hτ).2.2.2.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hβ.mul (continuousOn_const.sub hu_cont)).sub hαx)
  exact eq_zero_on_Icc_of_hasDerivWithinAt_mul h0 (fun τ hτ ↦ (hsol.2.2.2.2 τ hτ).2.2.2)
    (fun τ hτ ↦ by simpa [Real.norm_eq_abs] using hM τ hτ) hsol.2.2.2.1

end CharacteristicFamilies

end Papers.arxiv_2210_14217
