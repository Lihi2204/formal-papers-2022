module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2201_12873.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Two-Variable Ethnogenesis Models, Equilibria, and Global Well-Posedness

Formalizes Section 2 of Piunovskiy and Vasiev, *"Modelling Ethnogenesis"* (`arXiv:2201.12873v1`,
`Gumilev9.tex` lines 80–163), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12873.linearLVField_eq_kolmogorovTwoField`,
  `Papers.arxiv_2201_12873.cubicTwoField_eq_kolmogorovTwoField`,
  `Papers.arxiv_2201_12873.excitableTwoField_eq_kolmogorovTwoField`: specialization of the
  general Kolmogorov two-species vector field (`Gumilev9.tex`, equation (1)) to the generalized
  Lotka–Volterra model (2), the cubic-passionary model (4), and the excitable model (6).
* `Papers.arxiv_2201_12873.nondimLVField_rescaling`,
  `Papers.arxiv_2201_12873.excitableTwoField_rescaling`: exact state-and-time
  nondimensionalization transformations reducing equation (2) to equation (3) (`Gumilev9.tex`,
  lines 100–108) and equation (4) to equation (6) (`Gumilev9.tex`, lines 127–135).
* `Papers.arxiv_2201_12873.IsTwoVarEquilibrium`,
  `Papers.arxiv_2201_12873.isTwoVarEquilibrium_nondimLVField_iff`,
  `Papers.arxiv_2201_12873.nondimLVField_competitive_equilibria_pos`,
  `Papers.arxiv_2201_12873.nondimLVField_competitive_coexistence_pos_iff`,
  `Papers.arxiv_2201_12873.nondimLVField_competitive_erratum_witness`,
  `Papers.arxiv_2201_12873.isTwoVarEquilibrium_cubicTwoField_horizontal_roots`,
  `Papers.arxiv_2201_12873.isTwoVarEquilibrium_excitableTwoField_iff`,
  `Papers.arxiv_2201_12873.fig2Params_equilibria`,
  `Papers.arxiv_2201_12873.fig3Params_equilibria`: complete steady-state classifications for
  equations (3), (4), and (6), competitive Lotka–Volterra coexistence positivity characterization
  and erratum witness, and exact benchmark evaluations for Figures 2 and 3 (`Gumilev9.tex`,
  lines 110–158).
* `Papers.arxiv_2201_12873.excitableTwoField_contDiff`,
  `Papers.arxiv_2201_12873.excitableTwoField_locallyLipschitz`,
  `Papers.arxiv_2201_12873.excitableTwoField_unique_on_Icc`,
  `Papers.arxiv_2201_12873.existsUnique_global_excitableTwoField`: smoothness, local Lipschitz
  regularity, forward uniqueness, and global existence, positivity, and boundedness on `[0, ∞)`
  for positive initial conditions when `0 < α, y₀, γ`, `β₁ ≤ 0`, and `0 ≤ β₂` (`Gumilev9.tex`,
  lines 136–137).

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`):
  * Equations (1)–(3) and competitive equilibria (lines 83–110):
    `linearLVField_eq_kolmogorovTwoField`, `nondimLVField_rescaling`,
    `isTwoVarEquilibrium_nondimLVField_iff`, `nondimLVField_competitive_equilibria_pos`,
    `nondimLVField_competitive_coexistence_pos_iff`, `nondimLVField_competitive_erratum_witness`.
  * Equations (4)–(6) and equilibrium analysis (lines 113–138):
    `cubicTwoField_eq_kolmogorovTwoField`, `excitableTwoField_eq_kolmogorovTwoField`,
    `excitableTwoField_rescaling`, `isTwoVarEquilibrium_cubicTwoField_zero`,
    `isTwoVarEquilibrium_cubicTwoField_vertical`,
    `isTwoVarEquilibrium_cubicTwoField_horizontal_iff`,
    `isTwoVarEquilibrium_cubicTwoField_horizontal_roots`,
    `isTwoVarEquilibrium_cubicTwoField_coexistence_iff`,
    `isTwoVarEquilibrium_excitableTwoField_iff`.
  * Figures 2 and 3 parameter regimes and absence of extra equilibria (lines 137–158):
    `fig2Params_equilibria`, `fig3Params_equilibria`.
  * Global existence, uniqueness, positivity, and boundedness on `[0, ∞)` (lines 136–137):
    `excitableTwoField_contDiff`, `excitableTwoField_locallyLipschitz`,
    `excitableTwoField_unique_on_Icc`, `existsUnique_global_excitableTwoField`.
-/

public section

open Set Metric
open scoped NNReal Topology

namespace Papers.arxiv_2201_12873

/-! ### Vector-field hierarchy and nondimensionalization reductions (eqs. (1)–(4), (6)) -/

section HierarchyAndRescaling

/-- Specialization of the general two-variable Kolmogorov system (`Gumilev9.tex`, equation (1)) to
the generalized linear Lotka–Volterra system (`Gumilev9.tex`, equation (2)). -/
theorem linearLVField_eq_kolmogorovTwoField (a₀ a₁ c₁ b₀ b₁ d₁ : ℝ) :
    linearLVField a₀ a₁ c₁ b₀ b₁ d₁ =
      kolmogorovTwoField (fun u ↦ a₀ + a₁ * u 0 + c₁ * u 1)
        (fun u ↦ b₀ + b₁ * u 1 + d₁ * u 0) := by
  ext u i
  fin_cases i <;> rfl

/-- Specialization of the general two-variable Kolmogorov system (`Gumilev9.tex`, equation (1)) to
the cubic-passionary two-variable system (`Gumilev9.tex`, equation (4)). -/
theorem cubicTwoField_eq_kolmogorovTwoField (a₀ a₁ a₂ c₁ b₀ b₁ d₁ : ℝ) :
    cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁ =
      kolmogorovTwoField (fun u ↦ a₀ + a₁ * u 0 + a₂ * u 0 ^ 2 + c₁ * u 1)
        (fun u ↦ b₀ + b₁ * u 1 + d₁ * u 0) := by
  ext u i
  fin_cases i <;> rfl

/-- Specialization of the general two-variable Kolmogorov system (`Gumilev9.tex`, equation (1)) to
the nondimensionalized excitable two-variable system (`Gumilev9.tex`, equation (6)). -/
theorem excitableTwoField_eq_kolmogorovTwoField (p : TwoVarParams) :
    excitableTwoField p =
      kolmogorovTwoField (fun u ↦ (1 - u 0) * (u 0 - p.α) + p.β₁ * (u 1 - p.y₀))
        (fun u ↦ p.γ * (p.y₀ - u 1 + p.β₂ * u 0)) := by
  ext u i
  fin_cases i
  · rfl
  · simp [excitableTwoField_one, kolmogorovTwoField_one]
    ring

/-- Algebraic vector-field transformation underlying the nondimensionalization from equation (2)
to equation (3) (`Gumilev9.tex`, lines 100–108). -/
theorem linearLVField_rescale {a₀ a₁ c₁ b₀ b₁ d₁ : ℝ}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (z : Fin 2 → ℝ) :
    let β₁ := c₁ * b₀ / (a₀ * (-b₁))
    let β₂ := d₁ * a₀ / (b₀ * (-a₁))
    let γ := b₀ / a₀
    let u : Fin 2 → ℝ := ![-(a₀ / a₁) * z 0, -(b₀ / b₁) * z 1]
    linearLVField a₀ a₁ c₁ b₀ b₁ d₁ u =
      ![-(a₀ / a₁) * a₀ * nondimLVField β₁ β₂ γ z 0,
        -(b₀ / b₁) * a₀ * nondimLVField β₁ β₂ γ z 1] := by
  ext i
  fin_cases i
  · simp [linearLVField_zero, nondimLVField_zero]
    field_simp [ha₀, ha₁, hb₁]
    ring
  · simp [linearLVField_one, nondimLVField_one]
    field_simp [ha₀, ha₁, hb₀, hb₁]
    ring

/-- Nondimensionalization of the generalized Lotka–Volterra system (`Gumilev9.tex`, equation (2),
lines 100–108): under `0 < a₀`, `0 < b₀`, `a₁ < 0`, `b₁ < 0`, if `w` is a forward solution to
`nondimLVField β₁ β₂ γ` with `β₁ = c₁ b₀ / (a₀ (-b₁))`, `β₂ = d₁ a₀ / (b₀ (-a₁))`, `γ = b₀ / a₀`,
then `u(t) = (-(a₀/a₁) w_0(a₀ t), -(b₀/b₁) w_1(a₀ t))` is a forward solution to
`linearLVField a₀ a₁ c₁ b₀ b₁ d₁`. -/
theorem nondimLVField_rescaling {a₀ a₁ c₁ b₀ b₁ d₁ : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha₁ : a₁ < 0) (hb₁ : b₁ < 0)
    {w₀ : Fin 2 → ℝ} {w : ℝ → Fin 2 → ℝ}
    (hw : IsForwardSolution (nondimLVField (c₁ * b₀ / (a₀ * (-b₁)))
      (d₁ * a₀ / (b₀ * (-a₁))) (b₀ / a₀)) w₀ w) :
    IsForwardSolution (linearLVField a₀ a₁ c₁ b₀ b₁ d₁)
      ![-(a₀ / a₁) * w₀ 0, -(b₀ / b₁) * w₀ 1]
      (fun t ↦ ![-(a₀ / a₁) * w (a₀ * t) 0, -(b₀ / b₁) * w (a₀ * t) 1]) := by
  have hmaps : MapsTo (fun t : ℝ ↦ a₀ * t) (Ici 0) (Ici 0) := fun t ht ↦
    mul_nonneg ha₀.le ht
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_
    have hcomp : ContinuousOn (fun s : ℝ ↦ w (a₀ * s)) (Ici 0) :=
      hw.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps
    fin_cases i
    · exact continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hcomp)
    · exact continuousOn_const.mul ((continuous_apply 1).comp_continuousOn hcomp)
  · ext i
    fin_cases i <;> simp [hw.eval_zero]
  · have hlin : HasDerivWithinAt (fun s : ℝ ↦ a₀ * s) a₀ (Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul a₀
    have hw_comp : HasDerivWithinAt (fun s : ℝ ↦ w (a₀ * s))
        (a₀ • nondimLVField (c₁ * b₀ / (a₀ * (-b₁)))
          (d₁ * a₀ / (b₀ * (-a₁))) (b₀ / a₀) (w (a₀ * t))) (Ici 0) t :=
      (hw.hasDerivWithinAt (hmaps ht)).scomp t hlin hmaps
    have hvec := linearLVField_rescale (c₁ := c₁) (d₁ := d₁) ha₀.ne' ha₁.ne hb₀.ne' hb₁.ne
      (w (a₀ * t))
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have hd0 := ((hasDerivWithinAt_pi.mp hw_comp) 0).const_mul (-(a₀ / a₁))
      have heq0 : -(a₀ / a₁) * (a₀ • nondimLVField (c₁ * b₀ / (a₀ * (-b₁)))
          (d₁ * a₀ / (b₀ * (-a₁))) (b₀ / a₀) (w (a₀ * t))) 0 =
          linearLVField a₀ a₁ c₁ b₀ b₁ d₁
            ![-(a₀ / a₁) * w (a₀ * t) 0, -(b₀ / b₁) * w (a₀ * t) 1] 0 := by
        rw [hvec]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
        ring
      rwa [heq0] at hd0
    · have hd1 := ((hasDerivWithinAt_pi.mp hw_comp) 1).const_mul (-(b₀ / b₁))
      have heq1 : -(b₀ / b₁) * (a₀ • nondimLVField (c₁ * b₀ / (a₀ * (-b₁)))
          (d₁ * a₀ / (b₀ * (-a₁))) (b₀ / a₀) (w (a₀ * t))) 1 =
          linearLVField a₀ a₁ c₁ b₀ b₁ d₁
            ![-(a₀ / a₁) * w (a₀ * t) 0, -(b₀ / b₁) * w (a₀ * t) 1] 1 := by
        rw [hvec]
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
        ring
      rwa [heq1] at hd1

/-- Algebraic vector-field transformation converting the dimensional cubic-passionary vector
field (`Gumilev9.tex`, equation (4)) into the nondimensionalized excitable vector field
(`Gumilev9.tex`, equation (6), lines 127–135) under `x`-scale `L` and time-scale `(-a₂) L^2`. -/
theorem cubicTwoField_rescale {a₀ a₁ a₂ c₁ b₀ b₁ d₁ L : ℝ} (p : TwoVarParams)
    (ha₂ : a₂ ≠ 0) (hb₁ : b₁ ≠ 0) (hL : L ≠ 0)
    (hα : a₁ = (-a₂) * L * (1 + p.α))
    (ha₀ : a₀ + c₁ * (-b₀ / b₁) = (-a₂) * L ^ 2 * (-p.α))
    (hy₀ : p.y₀ = -b₀ / b₁)
    (hβ₁ : p.β₁ = c₁ / ((-a₂) * L ^ 2))
    (hβ₂ : p.β₂ = d₁ * L / (-b₁))
    (hγ : p.γ = (-b₁) / ((-a₂) * L ^ 2))
    (z : Fin 2 → ℝ) :
    cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁ ![L * z 0, z 1] =
      ![L * ((-a₂) * L ^ 2) * excitableTwoField p z 0,
        ((-a₂) * L ^ 2) * excitableTwoField p z 1] := by
  have hL2 : (-a₂) * L ^ 2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha₂) (pow_ne_zero 2 hL)
  have ha₀' : a₀ = (-a₂) * L ^ 2 * (-p.α - p.β₁ * p.y₀) := by
    rw [hy₀, hβ₁]
    have hc : (-a₂) * L ^ 2 * (c₁ / ((-a₂) * L ^ 2) * (-b₀ / b₁)) = c₁ * (-b₀ / b₁) := by
      field_simp [hL2]
    linarith
  ext i
  fin_cases i
  · simp [cubicTwoField_zero, excitableTwoField_zero, ha₀', hα, hβ₁]
    field_simp [ha₂, hL, hL2]
    ring
  · simp [cubicTwoField_one, excitableTwoField_one, hy₀, hβ₂, hγ]
    field_simp [ha₂, hb₁, hL, hL2]
    ring

/-- Nondimensionalization of the cubic-passionary system (`Gumilev9.tex`, equation (4) to
equation (6), lines 127–135): under `a₂ < 0`, `b₁ < 0`, and `0 < L`, scaling `x` by `L` and time
by `(-a₂) L^2` transforms a forward solution `w` of `excitableTwoField p` into a forward
solution `u(t) = (L w_0((-a₂) L^2 t), w_1((-a₂) L^2 t))` of `cubicTwoField`. -/
theorem excitableTwoField_rescaling {a₀ a₁ a₂ c₁ b₀ b₁ d₁ L : ℝ} (p : TwoVarParams)
    (ha₂ : a₂ < 0) (hb₁ : b₁ < 0) (hL : 0 < L)
    (hα : a₁ = (-a₂) * L * (1 + p.α))
    (ha₀ : a₀ + c₁ * (-b₀ / b₁) = (-a₂) * L ^ 2 * (-p.α))
    (hy₀ : p.y₀ = -b₀ / b₁)
    (hβ₁ : p.β₁ = c₁ / ((-a₂) * L ^ 2))
    (hβ₂ : p.β₂ = d₁ * L / (-b₁))
    (hγ : p.γ = (-b₁) / ((-a₂) * L ^ 2))
    {w₀ : Fin 2 → ℝ} {w : ℝ → Fin 2 → ℝ}
    (hw : IsForwardSolution (excitableTwoField p) w₀ w) :
    IsForwardSolution (cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁) ![L * w₀ 0, w₀ 1]
      (fun t ↦ ![L * w ((-a₂) * L ^ 2 * t) 0, w ((-a₂) * L ^ 2 * t) 1]) := by
  set τ : ℝ := (-a₂) * L ^ 2
  have hτ : 0 < τ := mul_pos (neg_pos.mpr ha₂) (sq_pos_of_pos hL)
  have hmaps : MapsTo (fun t : ℝ ↦ τ * t) (Ici 0) (Ici 0) := fun t ht ↦ mul_nonneg hτ.le ht
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_
    have hcomp : ContinuousOn (fun s : ℝ ↦ w (τ * s)) (Ici 0) :=
      hw.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hmaps
    fin_cases i
    · exact continuousOn_const.mul ((continuous_apply 0).comp_continuousOn hcomp)
    · change ContinuousOn (fun s : ℝ ↦ w (τ * s) 1) (Ici 0)
      exact (continuous_apply 1).comp_continuousOn hcomp
  · ext i
    fin_cases i <;> simp [hw.eval_zero]
  · have hlin : HasDerivWithinAt (fun s : ℝ ↦ τ * s) τ (Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul τ
    have hw_comp : HasDerivWithinAt (fun s : ℝ ↦ w (τ * s))
        (τ • excitableTwoField p (w (τ * t))) (Ici 0) t :=
      (hw.hasDerivWithinAt (hmaps ht)).scomp t hlin hmaps
    have hvec := cubicTwoField_rescale p ha₂.ne hb₁.ne hL.ne' hα ha₀ hy₀ hβ₁ hβ₂ hγ (w (τ * t))
    refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · have hd0 := ((hasDerivWithinAt_pi.mp hw_comp) 0).const_mul L
      have heq0 : L * (τ • excitableTwoField p (w (τ * t))) 0 =
          cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁
            ![L * w (τ * t) 0, w (τ * t) 1] 0 := by
        rw [hvec]
        simp only [τ, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
        ring
      rwa [heq0] at hd0
    · have hd1 := (hasDerivWithinAt_pi.mp hw_comp) 1
      have heq1 : (τ • excitableTwoField p (w (τ * t))) 1 =
          cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁
            ![L * w (τ * t) 0, w (τ * t) 1] 1 := by
        rw [hvec]
        simp only [τ, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
      rwa [heq1] at hd1

end HierarchyAndRescaling

/-! ### Equilibrium classifications for equations (3), (4), and (6) -/

section Equilibria

/-- `IsTwoVarEquilibrium F u` states that `u : Fin 2 → ℝ` is an equilibrium (`F u = 0`) of a
two-variable vector field `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` (`Gumilev9.tex`, Section 2). -/
@[expose] def IsTwoVarEquilibrium (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : Fin 2 → ℝ) : Prop :=
  F u = 0

/-- Definitional unfolding of `IsTwoVarEquilibrium`. -/
theorem isTwoVarEquilibrium_def (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (u : Fin 2 → ℝ) :
    IsTwoVarEquilibrium F u = (F u = 0) := rfl

/-- Equational characterization of `IsTwoVarEquilibrium`. -/
@[simp, grind =]
theorem isTwoVarEquilibrium_iff {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {u : Fin 2 → ℝ} :
    IsTwoVarEquilibrium F u ↔ F u = 0 := by rfl

/-- Componentwise characterization of `IsTwoVarEquilibrium`. -/
theorem isTwoVarEquilibrium_iff_coords {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {u : Fin 2 → ℝ} :
    IsTwoVarEquilibrium F u ↔ F u 0 = 0 ∧ F u 1 = 0 := by
  rw [isTwoVarEquilibrium_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

/-- Complete classification of the four equilibria of the nondimensionalized Lotka–Volterra system
(`Gumilev9.tex`, equation (3), line 110) under `γ ≠ 0` and `1 - β₁ * β₂ ≠ 0`. -/
theorem isTwoVarEquilibrium_nondimLVField_iff {β₁ β₂ γ : ℝ}
    (hγ : γ ≠ 0) (hdet : 1 - β₁ * β₂ ≠ 0) (u : Fin 2 → ℝ) :
    IsTwoVarEquilibrium (nondimLVField β₁ β₂ γ) u ↔
      u = ![0, 0] ∨
      u = ![1, 0] ∨
      u = ![0, 1] ∨
      u = ![(1 + β₁) / (1 - β₁ * β₂), (1 + β₂) / (1 - β₁ * β₂)] := by
  have hu_eq : u = ![u 0, u 1] := by
    ext i
    fin_cases i <;> rfl
  rw [isTwoVarEquilibrium_iff_coords]
  simp only [nondimLVField_zero, nondimLVField_one]
  constructor
  · rintro ⟨h0, h1⟩
    rcases mul_eq_zero.mp h0 with hx0 | hbx
    · rcases mul_eq_zero.mp h1 with hγy0 | hby
      · have hy0 : u 1 = 0 := (mul_eq_zero.mp hγy0).resolve_left hγ
        left
        rw [hu_eq, hx0, hy0]
      · right; right; left
        rw [hx0, mul_zero, add_zero] at hby
        have hy1 : u 1 = 1 := by linarith
        rw [hu_eq, hx0, hy1]
    · rcases mul_eq_zero.mp h1 with hγy0 | hby
      · have hy0 : u 1 = 0 := (mul_eq_zero.mp hγy0).resolve_left hγ
        right; left
        rw [hy0, mul_zero, add_zero] at hbx
        have hx1 : u 0 = 1 := by linarith
        rw [hu_eq, hx1, hy0]
      · right; right; right
        have hx_val : u 0 = (1 + β₁) / (1 - β₁ * β₂) := by
          have hlin : (1 - β₁ * β₂) * u 0 = 1 + β₁ := by linear_combination -hbx - β₁ * hby
          exact (eq_div_iff hdet).mpr (by linarith [hlin])
        have hy_val : u 1 = (1 + β₂) / (1 - β₁ * β₂) := by
          have hlin : (1 - β₁ * β₂) * u 1 = 1 + β₂ := by linear_combination -hby - β₂ * hbx
          exact (eq_div_iff hdet).mpr (by linarith [hlin])
        rw [hu_eq, hx_val, hy_val]
  · rintro (rfl | rfl | rfl | rfl)
    · simp
    · simp
    · simp
    · simp only [Matrix.cons_val]
      refine ⟨?_, ?_⟩
      · have h1 : (1 - β₁ * β₂) *
            (1 - (1 + β₁) / (1 - β₁ * β₂) + β₁ * ((1 + β₂) / (1 - β₁ * β₂))) = 0 := by
          field_simp [hdet]
          ring
        rw [(mul_eq_zero.mp h1).resolve_left hdet, mul_zero]
      · have h2 : (1 - β₁ * β₂) *
            (1 - (1 + β₂) / (1 - β₁ * β₂) + β₂ * ((1 + β₁) / (1 - β₁ * β₂))) = 0 := by
          field_simp [hdet]
          ring
        rw [(mul_eq_zero.mp h2).resolve_left hdet, mul_zero]

/-- In the weak-competition regime `β₁ < 0`, `β₂ < 0`, `1 + β₁ > 0`, `1 + β₂ > 0`
(`Gumilev9.tex`, line 110), `0 < β₁ * β₂ < 1`, `1 - β₁ * β₂ > 0`, and all four equilibria of
`nondimLVField` lie in `[0, ∞)^2`, with the coexistence equilibrium strictly positive. -/
theorem nondimLVField_competitive_equilibria_pos {β₁ β₂ : ℝ}
    (hβ₁ : β₁ < 0) (hβ₂ : β₂ < 0) (h1 : 0 < 1 + β₁) (h2 : 0 < 1 + β₂) :
    0 < β₁ * β₂ ∧
    0 < 1 - β₁ * β₂ ∧
    0 < (1 + β₁) / (1 - β₁ * β₂) ∧
    0 < (1 + β₂) / (1 - β₁ * β₂) := by
  have hpos : 0 < β₁ * β₂ := mul_pos_of_neg_of_neg hβ₁ hβ₂
  have hprod : β₁ * β₂ < 1 := by nlinarith
  have hdet : 0 < 1 - β₁ * β₂ := sub_pos.mpr hprod
  exact ⟨hpos, hdet, div_pos h1 hdet, div_pos h2 hdet⟩

/-- Exact positivity characterization of the competitive Lotka–Volterra coexistence equilibrium
`![(1 + β₁) / (1 - β₁ * β₂), (1 + β₂) / (1 - β₁ * β₂)]` (`Gumilev9.tex`, equation (3), line 110):
for `β₁ < 0`, `β₂ < 0`, and `1 - β₁ * β₂ ≠ 0`, both coordinates are strictly positive if and only
if either weak competition (`0 < 1 + β₁ ∧ 0 < 1 + β₂`) or strong competition
(`1 + β₁ < 0 ∧ 1 + β₂ < 0`) holds. -/
theorem nondimLVField_competitive_coexistence_pos_iff {β₁ β₂ : ℝ}
    (hβ₁ : β₁ < 0) (hβ₂ : β₂ < 0) (hdet : 1 - β₁ * β₂ ≠ 0) :
    (0 < (1 + β₁) / (1 - β₁ * β₂) ∧ 0 < (1 + β₂) / (1 - β₁ * β₂)) ↔
      (0 < 1 + β₁ ∧ 0 < 1 + β₂) ∨ (1 + β₁ < 0 ∧ 1 + β₂ < 0) := by
  constructor
  · rintro ⟨hx, hy⟩
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · right
      exact ⟨((div_pos_iff.mp hx).resolve_left fun h ↦ by linarith [h.2]).1,
        ((div_pos_iff.mp hy).resolve_left fun h ↦ by linarith [h.2]).1⟩
    · left
      exact ⟨((div_pos_iff.mp hx).resolve_right fun h ↦ by linarith [h.2]).1,
        ((div_pos_iff.mp hy).resolve_right fun h ↦ by linarith [h.2]).1⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have hprod : (-β₁) * (-β₂) < 1 * 1 :=
        mul_lt_mul'' (by linarith) (by linarith) (neg_nonneg.mpr hβ₁.le) (neg_nonneg.mpr hβ₂.le)
      have hd : 0 < 1 - β₁ * β₂ := by linarith
      exact ⟨div_pos h1 hd, div_pos h2 hd⟩
    · have hd : 1 - β₁ * β₂ < 0 := by nlinarith
      exact ⟨div_pos_of_neg_of_neg h1 hd, div_pos_of_neg_of_neg h2 hd⟩

/-- **Erratum witness for `nondimLVField` (`Gumilev9.tex`, line 110)**:
for `β₁ = -1/2 < 0`, `β₂ = -3 < 0`, and `γ = 1 > 0`, we have `1 - β₁ * β₂ ≠ 0`, the point
`![-1, 4]` is the unique coexistence (`u 0 ≠ 0 ∧ u 1 ≠ 0`) equilibrium of `nondimLVField β₁ β₂ γ`,
and its first coordinate is strictly negative (`-1 < 0`), refuting the literal claim that all four
equilibria have non-negative coordinates for arbitrary `β₁ < 0`, `β₂ < 0`. -/
theorem nondimLVField_competitive_erratum_witness :
    let β₁ : ℝ := -1 / 2
    let β₂ : ℝ := -3
    let γ : ℝ := 1
    β₁ < 0 ∧ β₂ < 0 ∧ 0 < γ ∧ 1 - β₁ * β₂ ≠ 0 ∧
    IsTwoVarEquilibrium (nondimLVField β₁ β₂ γ) ![-1, 4] ∧
    (∀ u : Fin 2 → ℝ, IsTwoVarEquilibrium (nondimLVField β₁ β₂ γ) u →
      u 0 ≠ 0 → u 1 ≠ 0 → u = ![-1, 4]) ∧
    ((-1 : ℝ) < 0) := by
  dsimp only
  have hdet : (1 : ℝ) - (-1 / 2) * (-3) ≠ 0 := by norm_num
  have hcoex : (![(1 + (-1 / 2 : ℝ)) / (1 - (-1 / 2) * (-3)),
      (1 + (-3 : ℝ)) / (1 - (-1 / 2) * (-3))] : Fin 2 → ℝ) = ![-1, 4] := by
    ext i
    fin_cases i <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, hdet, ?_, ?_, by norm_num⟩
  · rw [isTwoVarEquilibrium_nondimLVField_iff (by norm_num) hdet, hcoex]
    exact Or.inr (Or.inr (Or.inr rfl))
  · intro u heq hx hy
    rw [isTwoVarEquilibrium_nondimLVField_iff (by norm_num) hdet, hcoex] at heq
    rcases heq with rfl | rfl | rfl | rfl
    · exact False.elim (hx rfl)
    · exact False.elim (hy rfl)
    · exact False.elim (hx rfl)
    · rfl

/-- The origin `(0, 0)` is always an equilibrium of `cubicTwoField` (`Gumilev9.tex`, line 122). -/
theorem isTwoVarEquilibrium_cubicTwoField_zero (a₀ a₁ a₂ c₁ b₀ b₁ d₁ : ℝ) :
    IsTwoVarEquilibrium (cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁) ![0, 0] := by
  rw [isTwoVarEquilibrium_iff_coords]
  simp

/-- The vertical-axis steady state `(0, -b₀ / b₁)` is always an equilibrium of `cubicTwoField`
when `b₁ ≠ 0` (`Gumilev9.tex`, line 122). -/
theorem isTwoVarEquilibrium_cubicTwoField_vertical (a₀ a₁ a₂ c₁ b₀ d₁ : ℝ) {b₁ : ℝ}
    (hb₁ : b₁ ≠ 0) :
    IsTwoVarEquilibrium (cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁) ![0, -b₀ / b₁] := by
  rw [isTwoVarEquilibrium_iff_coords]
  simp only [cubicTwoField_zero, cubicTwoField_one, Matrix.cons_val, zero_mul, true_and]
  have hbr : b₀ + b₁ * (-b₀ / b₁) + d₁ * 0 = 0 := by
    field_simp [hb₁]
    ring
  rw [hbr, mul_zero]

/-- Characterization of horizontal-axis equilibria `(x, 0)` (`x ≠ 0`) of `cubicTwoField`
(`Gumilev9.tex`, lines 123–126). -/
theorem isTwoVarEquilibrium_cubicTwoField_horizontal_iff (a₀ a₁ a₂ c₁ b₀ b₁ d₁ : ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    IsTwoVarEquilibrium (cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁) ![x, 0] ↔
      a₀ + a₁ * x + a₂ * x ^ 2 = 0 := by
  rw [isTwoVarEquilibrium_iff_coords]
  simp only [cubicTwoField_zero, cubicTwoField_one, Matrix.cons_val, mul_zero, add_zero, zero_mul,
    and_true]
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hx, fun h ↦ by rw [h, mul_zero]⟩

/-- Quadratic root formula (`Gumilev9.tex`, equation (5), , line 124) for
horizontal-axis equilibria `(x, 0)` (`x ≠ 0`) of `cubicTwoField` when `a₂ ≠ 0` and
`0 ≤ a₁^2 - 4 a₀ a₂`. -/
theorem isTwoVarEquilibrium_cubicTwoField_horizontal_roots (a₀ a₁ c₁ b₀ b₁ d₁ : ℝ)
    {a₂ : ℝ} (ha₂ : a₂ ≠ 0) (hdisc : 0 ≤ a₁ ^ 2 - 4 * a₀ * a₂) {x : ℝ} (hx : x ≠ 0) :
    IsTwoVarEquilibrium (cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁) ![x, 0] ↔
      x = (-a₁ + Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)) / (2 * a₂) ∨
      x = (-a₁ - Real.sqrt (a₁ ^ 2 - 4 * a₀ * a₂)) / (2 * a₂) := by
  rw [isTwoVarEquilibrium_cubicTwoField_horizontal_iff a₀ a₁ a₂ c₁ b₀ b₁ d₁ hx]
  set Δ := a₁ ^ 2 - 4 * a₀ * a₂
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hdisc
  have h2a₂ : 2 * a₂ ≠ 0 := mul_ne_zero two_ne_zero ha₂
  have hfactor : 4 * a₂ * (a₀ + a₁ * x + a₂ * x ^ 2) =
      (2 * a₂ * x + a₁ - Real.sqrt Δ) * (2 * a₂ * x + a₁ + Real.sqrt Δ) := by
    calc
      4 * a₂ * (a₀ + a₁ * x + a₂ * x ^ 2)
        = (2 * a₂ * x + a₁) ^ 2 - Δ := by simp only [Δ]; ring
      _ = (2 * a₂ * x + a₁) ^ 2 - Real.sqrt Δ ^ 2 := by rw [hsq]
      _ = (2 * a₂ * x + a₁ - Real.sqrt Δ) * (2 * a₂ * x + a₁ + Real.sqrt Δ) := by ring
  constructor
  · intro hquad
    have hprod : (2 * a₂ * x + a₁ - Real.sqrt Δ) * (2 * a₂ * x + a₁ + Real.sqrt Δ) = 0 := by
      rw [← hfactor, hquad, mul_zero]
    rcases mul_eq_zero.mp hprod with hm | hp
    · left
      exact (eq_div_iff h2a₂).mpr (by linarith)
    · right
      exact (eq_div_iff h2a₂).mpr (by linarith)
  · rintro (hr | hr)
    · have hlin : 2 * a₂ * x + a₁ - Real.sqrt Δ = 0 := by
        have := (eq_div_iff h2a₂).mp hr
        linarith
      have h4 : 4 * a₂ * (a₀ + a₁ * x + a₂ * x ^ 2) = 0 := by
        rw [hfactor, hlin, zero_mul]
      exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) ha₂)
    · have hlin : 2 * a₂ * x + a₁ + Real.sqrt Δ = 0 := by
        have := (eq_div_iff h2a₂).mp hr
        linarith
      have h4 : 4 * a₂ * (a₀ + a₁ * x + a₂ * x ^ 2) = 0 := by
        rw [hfactor, hlin, mul_zero]
      exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) ha₂)

/-- Coexistence equilibria `(x, y)` (`x ≠ 0`, `y ≠ 0`) of `cubicTwoField` are characterized by the
intersection of the line `b₀ + b₁ y + d₁ x = 0` and parabola `a₀ + a₁ x + a₂ x^2 + c₁ y = 0`
(`Gumilev9.tex`, line 127). -/
theorem isTwoVarEquilibrium_cubicTwoField_coexistence_iff (a₀ a₁ a₂ c₁ b₀ b₁ d₁ : ℝ)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    IsTwoVarEquilibrium (cubicTwoField a₀ a₁ a₂ c₁ b₀ b₁ d₁) ![x, y] ↔
      b₀ + b₁ * y + d₁ * x = 0 ∧ a₀ + a₁ * x + a₂ * x ^ 2 + c₁ * y = 0 := by
  rw [isTwoVarEquilibrium_iff_coords]
  simp only [cubicTwoField_zero, cubicTwoField_one, Matrix.cons_val]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨(mul_eq_zero.mp h1).resolve_left hy, (mul_eq_zero.mp h0).resolve_left hx⟩
  · rintro ⟨hl, hp⟩
    rw [hl, hp, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩

/-- Complete classification of equilibria of the nondimensionalized excitable two-variable system
(`Gumilev9.tex`, equation (6), lines 137–138) under `γ ≠ 0`. -/
theorem isTwoVarEquilibrium_excitableTwoField_iff {p : TwoVarParams} (hγ : p.γ ≠ 0)
    (u : Fin 2 → ℝ) :
    IsTwoVarEquilibrium (excitableTwoField p) u ↔
      u = ![0, 0] ∨
      u = ![0, p.y₀] ∨
      (∃ x, x ≠ 0 ∧ (1 - x) * (x - p.α) - p.β₁ * p.y₀ = 0 ∧ u = ![x, 0]) ∨
      (∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ y = p.y₀ + p.β₂ * x ∧
        (1 - x) * (x - p.α) + p.β₁ * p.β₂ * x = 0 ∧ u = ![x, y]) := by
  have hu_eq : u = ![u 0, u 1] := by
    ext i
    fin_cases i <;> rfl
  rw [isTwoVarEquilibrium_iff_coords]
  simp only [excitableTwoField_zero, excitableTwoField_one]
  constructor
  · rintro ⟨h0, h1⟩
    rcases eq_or_ne (u 0) 0 with hx0 | hx0
    · rcases eq_or_ne (u 1) 0 with hy0 | hy0
      · left
        rw [hu_eq, hx0, hy0]
      · right; left
        rw [hx0] at h1
        have hγy : p.γ * u 1 ≠ 0 := mul_ne_zero hγ hy0
        have hbr := (mul_eq_zero.mp h1).resolve_left hγy
        have hy_val : u 1 = p.y₀ := by linarith
        rw [hu_eq, hx0, hy_val]
    · rcases eq_or_ne (u 1) 0 with hy0 | hy0
      · right; right; left
        rw [hy0] at h0
        have hbr := (mul_eq_zero.mp h0).resolve_left hx0
        refine ⟨u 0, hx0, by linarith, ?_⟩
        rw [hu_eq, hy0]
        simp
      · right; right; right
        have hγy : p.γ * u 1 ≠ 0 := mul_ne_zero hγ hy0
        have hbr1 := (mul_eq_zero.mp h1).resolve_left hγy
        have hy_val : u 1 = p.y₀ + p.β₂ * u 0 := by linarith
        have hbr0 := (mul_eq_zero.mp h0).resolve_left hx0
        have hquad : (1 - u 0) * (u 0 - p.α) + p.β₁ * p.β₂ * u 0 = 0 := by
          have : u 1 - p.y₀ = p.β₂ * u 0 := by linarith
          rw [this] at hbr0
          linarith
        exact ⟨u 0, u 1, hx0, hy0, hy_val, hquad, hu_eq⟩
  · rintro (rfl | rfl | ⟨x, _hx, hquad, rfl⟩ | ⟨x, y, _hx, _hy, hy_val, hquad, rfl⟩)
    · simp
    · simp
    · simp only [Matrix.cons_val]
      refine ⟨?_, by simp⟩
      have : (1 - x) * (x - p.α) + p.β₁ * (0 - p.y₀) = 0 := by linarith
      rw [this, mul_zero]
    · simp only [Matrix.cons_val]
      refine ⟨?_, ?_⟩
      · have : (1 - x) * (x - p.α) + p.β₁ * (y - p.y₀) = 0 := by
          rw [hy_val]
          linarith
        rw [this, mul_zero]
      · have : p.y₀ - y + p.β₂ * x = 0 := by linarith
        rw [this, mul_zero]

/-! ### Benchmark parameter sets of Figures 2 and 3 (`Gumilev9.tex`, lines 137–158) -/

section Benchmarks

/-- For the Figure 2 parameter set (`Gumilev9.tex`, line 142), `IsPositiveCore` holds, `(0, 0)`
and `(0, y₀)` are equilibria, the coexistence quadratic is strictly negative everywhere, and
there are zero coexistence equilibria (`x ≠ 0, y ≠ 0`) (`Gumilev9.tex`, line 137). -/
theorem fig2Params_equilibria :
    fig2Params.IsPositiveCore ∧
    IsTwoVarEquilibrium (excitableTwoField fig2Params) ![0, 0] ∧
    IsTwoVarEquilibrium (excitableTwoField fig2Params) ![0, fig2Params.y₀] ∧
    (∀ x : ℝ, (1 - x) * (x - fig2Params.α) + fig2Params.β₁ * fig2Params.β₂ * x < 0) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      ¬ IsTwoVarEquilibrium (excitableTwoField fig2Params) ![x, y]) := by
  have hpos : fig2Params.IsPositiveCore := by simp [TwoVarParams.isPositiveCore_iff]
  have hquad : ∀ x : ℝ,
      (1 - x) * (x - fig2Params.α) + fig2Params.β₁ * fig2Params.β₂ * x < 0 := by
    intro x
    simp only [fig2Params_α, fig2Params_β₁, fig2Params_β₂]
    nlinarith [sq_nonneg (x - 7 / 75)]
  refine ⟨hpos, ?_, ?_, hquad, ?_⟩
  · exact (isTwoVarEquilibrium_excitableTwoField_iff (p := fig2Params) (by simp) ![0, 0]).mpr
      (Or.inl rfl)
  · exact (isTwoVarEquilibrium_excitableTwoField_iff (p := fig2Params) (by simp)
      ![0, fig2Params.y₀]).mpr (Or.inr (Or.inl rfl))
  · intro x y hx hy heq
    rcases (isTwoVarEquilibrium_excitableTwoField_iff (p := fig2Params) (by simp) ![x, y]).mp
      heq with h0 | h1 | ⟨x', _, _, h2⟩ | ⟨x', y', _, _, _, hq', h3⟩
    · exact hx (by simpa using congr_fun h0 0)
    · exact hx (by simpa using congr_fun h1 0)
    · exact hy (by simpa using congr_fun h2 1)
    · have hx_eq : x = x' := by simpa using congr_fun h3 0
      linarith [hquad x, hx_eq ▸ hq']

/-- For the Figure 3 parameter set (`Gumilev9.tex`, line 156), `IsPositiveCore` holds, `(0, 0)`
and `(0, y₀)` are equilibria, the coexistence quadratic is strictly negative everywhere, and
there are zero coexistence equilibria (`x ≠ 0, y ≠ 0`) (`Gumilev9.tex`, line 137). -/
theorem fig3Params_equilibria :
    fig3Params.IsPositiveCore ∧
    IsTwoVarEquilibrium (excitableTwoField fig3Params) ![0, 0] ∧
    IsTwoVarEquilibrium (excitableTwoField fig3Params) ![0, fig3Params.y₀] ∧
    (∀ x : ℝ, (1 - x) * (x - fig3Params.α) + fig3Params.β₁ * fig3Params.β₂ * x < 0) ∧
    (∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
      ¬ IsTwoVarEquilibrium (excitableTwoField fig3Params) ![x, y]) := by
  have hpos : fig3Params.IsPositiveCore := by simp [TwoVarParams.isPositiveCore_iff]
  have hquad : ∀ x : ℝ,
      (1 - x) * (x - fig3Params.α) + fig3Params.β₁ * fig3Params.β₂ * x < 0 := by
    intro x
    simp only [fig3Params_α, fig3Params_β₁, fig3Params_β₂]
    nlinarith [sq_nonneg (x - 7 / 75)]
  refine ⟨hpos, ?_, ?_, hquad, ?_⟩
  · exact (isTwoVarEquilibrium_excitableTwoField_iff (p := fig3Params) (by simp) ![0, 0]).mpr
      (Or.inl rfl)
  · exact (isTwoVarEquilibrium_excitableTwoField_iff (p := fig3Params) (by simp)
      ![0, fig3Params.y₀]).mpr (Or.inr (Or.inl rfl))
  · intro x y hx hy heq
    rcases (isTwoVarEquilibrium_excitableTwoField_iff (p := fig3Params) (by simp) ![x, y]).mp
      heq with h0 | h1 | ⟨x', _, _, h2⟩ | ⟨x', y', _, _, _, hq', h3⟩
    · exact hx (by simpa using congr_fun h0 0)
    · exact hx (by simpa using congr_fun h1 0)
    · exact hy (by simpa using congr_fun h2 1)
    · have hx_eq : x = x' := by simpa using congr_fun h3 0
      linarith [hquad x, hx_eq ▸ hq']

end Benchmarks

end Equilibria

/-! ### Smoothness, uniqueness, and global existence on `[0, ∞)` (eq. (6)) -/

section GlobalWellPosedness

private def excitableTwoBracket (p : TwoVarParams) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 - u 0) * (u 0 - p.α) + p.β₁ * (u 1 - p.y₀),
    p.γ * (p.y₀ - u 1 + p.β₂ * u 0)]

private theorem excitableTwoBracket_contDiff (p : TwoVarParams) :
    ContDiff ℝ ⊤ (excitableTwoBracket p) := by
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact ((contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).mul
      ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).sub contDiff_const))
  · exact contDiff_const.mul ((contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).add
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)))

/-- The excitable two-variable vector field `excitableTwoField p` (`Gumilev9.tex`, equation (6)) is
smooth (`ContDiff ℝ ⊤`). -/
theorem excitableTwoField_contDiff (p : TwoVarParams) : ContDiff ℝ ⊤ (excitableTwoField p) := by
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).mul
      ((contDiff_pi.mp (excitableTwoBracket_contDiff p)) 0)
  · exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).mul
      (((contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).add
        (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0))))

/-- The excitable two-variable vector field `excitableTwoField p` is locally Lipschitz on
`Fin 2 → ℝ`. -/
theorem excitableTwoField_locallyLipschitz (p : TwoVarParams) :
    LocallyLipschitz (excitableTwoField p) :=
  ((excitableTwoField_contDiff p).of_le le_top).locallyLipschitz

/-- Forward uniqueness on any compact interval `[0, T]` for solutions of `excitableTwoField p`
sharing the same initial state at `t = 0`. -/
theorem excitableTwoField_unique_on_Icc (p : TwoVarParams) {T : ℝ} {u₁ u₂ : ℝ → Fin 2 → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Icc 0 T))
    (hu₁_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt u₁ (excitableTwoField p (u₁ t)) (Ici t) t)
    (hu₂_cont : ContinuousOn u₂ (Icc 0 T))
    (hu₂_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt u₂ (excitableTwoField p (u₂ t)) (Ici t) t)
    (h0 : u₁ 0 = u₂ 0) :
    EqOn u₁ u₂ (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | _hT
  · intro t ht
    linarith [ht.1, ht.2]
  · have hcomp1 : IsCompact (u₁ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hu₁_cont
    have hcomp2 : IsCompact (u₂ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hu₂_cont
    obtain ⟨R₁, hR₁⟩ := hcomp1.isBounded.subset_closedBall 0
    obtain ⟨R₂, hR₂⟩ := hcomp2.isBounded.subset_closedBall 0
    set R := max R₁ R₂
    have hmem1 : ∀ t ∈ Icc 0 T, u₁ t ∈ closedBall (0 : Fin 2 → ℝ) R := fun t ht ↦
      closedBall_subset_closedBall (le_max_left R₁ R₂) (hR₁ (mem_image_of_mem u₁ ht))
    have hmem2 : ∀ t ∈ Icc 0 T, u₂ t ∈ closedBall (0 : Fin 2 → ℝ) R := fun t ht ↦
      closedBall_subset_closedBall (le_max_right R₁ R₂) (hR₂ (mem_image_of_mem u₂ ht))
    obtain ⟨K, hK⟩ :=
      (excitableTwoField_locallyLipschitz p).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (isCompact_closedBall (0 : Fin 2 → ℝ) R)
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hK) hu₁_cont hu₁_deriv
      (fun t ht ↦ hmem1 t (Ico_subset_Icc_self ht)) hu₂_cont hu₂_deriv
      (fun t ht ↦ hmem2 t (Ico_subset_Icc_self ht)) h0

private noncomputable def expVec2 (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ Real.exp (v i)

private noncomputable def logVec2 (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ Real.log (u i)

private noncomputable def logExcitableTwoField (p : TwoVarParams) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  excitableTwoBracket p (expVec2 v)

private theorem excitableTwoField_expVec2 (p : TwoVarParams) (v : Fin 2 → ℝ) (i : Fin 2) :
    excitableTwoField p (expVec2 v) i = expVec2 v i * logExcitableTwoField p v i := by
  fin_cases i
  · rfl
  · simp [excitableTwoField_one, logExcitableTwoField, excitableTwoBracket, expVec2]
    ring

private theorem expVec2_logVec2 {u : Fin 2 → ℝ} (hu : ∀ i, 0 < u i) :
    expVec2 (logVec2 u) = u := by
  ext i
  exact Real.exp_log (hu i)

private theorem isForwardSolution_expVec2_of_log {p : TwoVarParams} {u₀ : Fin 2 → ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) {v : ℝ → Fin 2 → ℝ}
    (hv : IsForwardSolution (logExcitableTwoField p) (logVec2 u₀) v) :
    IsForwardSolution (excitableTwoField p) u₀ (fun t ↦ expVec2 (v t)) := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_
    exact Real.continuous_exp.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hv.continuousOn)
  · ext i
    simp [hv.eval_zero, expVec2, logVec2, Real.exp_log (hu₀ i)]
  · refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    have hvi : HasDerivWithinAt (fun s ↦ v s i) (logExcitableTwoField p (v t) i) (Ici 0) t :=
      (hasDerivWithinAt_pi.mp (hv.hasDerivWithinAt ht)) i
    have hexp_d : HasDerivWithinAt (fun s ↦ expVec2 (v s) i)
        (Real.exp (v t i) * logExcitableTwoField p (v t) i) (Ici 0) t := hvi.exp
    have heq_f : Real.exp (v t i) * logExcitableTwoField p (v t) i =
        excitableTwoField p (expVec2 (v t)) i :=
      (excitableTwoField_expVec2 p (v t) i).symm
    rwa [heq_f] at hexp_d

private def clampPrism (cap v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ min (v i) (cap i)

private theorem clampPrism_le (cap v : Fin 2 → ℝ) (i : Fin 2) :
    clampPrism cap v i ≤ cap i :=
  min_le_right _ _

private theorem clampPrism_of_le {cap v : Fin 2 → ℝ} (hv : ∀ i, v i ≤ cap i) :
    clampPrism cap v = v := by
  ext i
  exact min_eq_left (hv i)

private theorem lipschitzWith_clampPrism (cap : Fin 2 → ℝ) :
    LipschitzWith 1 (clampPrism cap) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun v w ↦ ?_
  rw [NNReal.coe_one, one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  have habs : |min (v i) (cap i) - min (w i) (cap i)| ≤ |v i - w i| := by
    rcases le_total (v i) (cap i) with hv | hv <;> rcases le_total (w i) (cap i) with hw | hw
    · simp [min_eq_left hv, min_eq_left hw]
    · rw [min_eq_left hv, min_eq_right hw, abs_of_nonpos (sub_nonpos.mpr hv),
        abs_of_nonpos (sub_nonpos.mpr (hv.trans hw))]
      linarith
    · rw [min_eq_right hv, min_eq_left hw, abs_of_nonneg (sub_nonneg.mpr hw),
        abs_of_nonneg (sub_nonneg.mpr (hw.trans hv))]
      linarith
    · simp [min_eq_right hv, min_eq_right hw]
  simpa [clampPrism, Real.norm_eq_abs] using habs.trans (norm_le_pi_norm (v - w) i)

private noncomputable def truncLogField (p : TwoVarParams) (a b : ℝ) (v : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  logExcitableTwoField p (clampPrism ![Real.log a, Real.log b] v)

private theorem truncLogField_bounded_and_lipschitz (p : TwoVarParams) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ (L K : ℝ≥0), (∀ v : Fin 2 → ℝ, ‖truncLogField p a b v‖ ≤ L) ∧
      LipschitzWith K (truncLogField p a b) := by
  set cap : Fin 2 → ℝ := ![Real.log a, Real.log b]
  set box : Set (Fin 2 → ℝ) := Icc ![0, 0] ![a, b]
  have hexp_mem : ∀ w : Fin 2 → ℝ, (∀ i, w i ≤ cap i) → expVec2 w ∈ box := by
    intro w hw
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> exact (Real.exp_pos _).le
    · fin_cases i
      · simpa [expVec2, cap, Real.exp_log ha] using Real.exp_le_exp.mpr (hw 0)
      · simpa [expVec2, cap, Real.exp_log hb] using Real.exp_le_exp.mpr (hw 1)
  have hcomp_box : IsCompact box := isCompact_Icc
  obtain ⟨L₀, hL₀⟩ := hcomp_box.exists_bound_of_continuousOn
    ((excitableTwoBracket_contDiff p).continuous.continuousOn)
  set L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hloc_br : LocallyLipschitz (excitableTwoBracket p) :=
    ((excitableTwoBracket_contDiff p).of_le le_top).locallyLipschitz
  obtain ⟨K_br, hK_br⟩ := hloc_br.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp_box
  have hexp_lip_coord : ∀ (c : ℝ) {x y : ℝ}, x ≤ c → y ≤ c →
      |Real.exp x - Real.exp y| ≤ Real.exp c * |x - y| := by
    intro c x y hx hy
    let C : ℝ≥0 := ⟨Real.exp c, (Real.exp_pos c).le⟩
    have hlip : LipschitzOnWith C Real.exp (Iic c) :=
      (convex_Iic c).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt)
        (fun z hz ↦ by
          change ‖Real.exp z‖₊ ≤ C
          rw [Real.nnNorm_of_nonneg (Real.exp_pos z).le]
          exact Subtype.mk_le_mk.mpr (Real.exp_le_exp.mpr hz))
    exact hlip.norm_sub_le hx hy
  set K_exp : ℝ≥0 := ⟨max a b, le_max_of_le_left ha.le⟩
  have hexp_lip : ∀ w₁ w₂ : Fin 2 → ℝ, (∀ i, w₁ i ≤ cap i) → (∀ i, w₂ i ≤ cap i) →
      ‖expVec2 w₁ - expVec2 w₂‖ ≤ K_exp * ‖w₁ - w₂‖ := by
    intro w₁ w₂ hw₁ hw₂
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    have hci : Real.exp (cap i) ≤ K_exp := by
      fin_cases i
      · change Real.exp (Real.log a) ≤ max a b
        rw [Real.exp_log ha]
        exact le_max_left a b
      · change Real.exp (Real.log b) ≤ max a b
        rw [Real.exp_log hb]
        exact le_max_right a b
    have h1 := hexp_lip_coord (cap i) (hw₁ i) (hw₂ i)
    have h2 : |w₁ i - w₂ i| ≤ ‖w₁ - w₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (w₁ - w₂) i
    calc
      ‖expVec2 w₁ i - expVec2 w₂ i‖ = |Real.exp (w₁ i) - Real.exp (w₂ i)| := Real.norm_eq_abs _
      _ ≤ Real.exp (cap i) * |w₁ i - w₂ i| := h1
      _ ≤ (K_exp : ℝ) * ‖w₁ - w₂‖ := mul_le_mul hci h2 (abs_nonneg _) K_exp.2
  refine ⟨L, K_br * K_exp, fun v ↦ ?_, ?_⟩
  · have hmem := hexp_mem (clampPrism cap v) (clampPrism_le cap v)
    exact (hL₀ _ hmem).trans (le_max_left L₀ 0)
  · refine lipschitzWith_iff_norm_sub_le.mpr fun v₁ v₂ ↦ ?_
    set w₁ := clampPrism cap v₁
    set w₂ := clampPrism cap v₂
    have hw₁ := clampPrism_le cap v₁
    have hw₂ := clampPrism_le cap v₂
    have hcl : ‖w₁ - w₂‖ ≤ ‖v₁ - v₂‖ := by
      simpa [w₁, w₂] using (lipschitzWith_clampPrism cap).norm_sub_le v₁ v₂
    calc
      ‖truncLogField p a b v₁ - truncLogField p a b v₂‖
        = ‖excitableTwoBracket p (expVec2 w₁) - excitableTwoBracket p (expVec2 w₂)‖ := rfl
      _ ≤ (K_br : ℝ) * ‖expVec2 w₁ - expVec2 w₂‖ :=
        hK_br.norm_sub_le (hexp_mem w₁ hw₁) (hexp_mem w₂ hw₂)
      _ ≤ (K_br : ℝ) * ((K_exp : ℝ) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left (hexp_lip w₁ w₂ hw₁ hw₂) K_br.2
      _ ≤ (K_br : ℝ) * ((K_exp : ℝ) * ‖v₁ - v₂‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcl K_exp.2) K_br.2
      _ = ((K_br * K_exp : ℝ≥0) : ℝ) * ‖v₁ - v₂‖ := by push_cast; ring

private theorem exists_global_forward_of_bounded_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {L K : ℝ≥0} (hb : ∀ x : E, ‖F x‖ ≤ L) (hLip : LipschitzWith K F) (x₀ : E) :
    ∃ x : ℝ → E, IsForwardSolution F x₀ x := by
  have hex_n : ∀ n : ℕ, ∃ α : ℝ → E,
      α 0 = x₀ ∧ ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt α (F (α t)) (Icc (0 : ℝ) n) t := by
    intro n
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    set a_n : ℝ≥0 := L * ⟨(n : ℝ), hn⟩ + 1
    have hpl : IsPicardLindelof (fun _ ↦ F) (tmin := 0) (tmax := (n : ℝ))
        ⟨0, ⟨le_rfl, hn⟩⟩ x₀ a_n 0 L K := by
      refine IsPicardLindelof.of_time_independent (fun x _ ↦ hb x) hLip.lipschitzOnWith ?_
      change (L : ℝ) * max ((n : ℝ) - 0) (0 - 0) ≤ (L : ℝ) * (n : ℝ) + 1 - 0
      rw [sub_zero, sub_self, max_eq_left hn]
      linarith
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hαd using hex_n
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Icc (0 : ℝ) m) := by
    intro m n hmn
    have hm_le : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    refine ODE_solution_unique (fun _ ↦ hLip)
      (fun t ht ↦ (hαd m t ht).continuousWithinAt)
      (fun t ht ↦ ?_)
      (fun t ht ↦ ((hαd n t ⟨ht.1, ht.2.trans hm_le⟩).continuousWithinAt).mono
        (Icc_subset_Icc_right hm_le))
      (fun t ht ↦ ?_)
      (by rw [hα0 m, hα0 n])
    · have hnhds : Icc (0 : ℝ) m ∈ 𝓝[Ici t] t := by
        refine Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2)) ?_
        rintro s ⟨hs1, hs2⟩
        exact ⟨ht.1.trans hs1, hs2.le⟩
      exact (hαd m t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin hnhds
    · have hnhds : Icc (0 : ℝ) n ∈ 𝓝[Ici t] t := by
        refine Filter.mem_of_superset
          (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds (lt_of_lt_of_le ht.2 hm_le))) ?_
        rintro s ⟨hs1, hs2⟩
        exact ⟨ht.1.trans hs1, hs2.le⟩
      exact (hαd n t (Ico_subset_Icc_self ⟨ht.1, lt_of_lt_of_le ht.2 hm_le⟩)).mono_of_mem_nhdsWithin
        hnhds
  let x : ℝ → E := fun t ↦ α (Nat.ceil (max t 0) + 1) t
  have hx_eq_on : ∀ N : ℕ, EqOn x (α N) (Icc (0 : ℝ) N) := by
    intro N t ht
    have hceil : Nat.ceil (max t 0) + 1 ≤ N + 1 := by
      have hmax : max t 0 = t := max_eq_left ht.1
      rw [hmax]
      exact Nat.add_le_add_right (Nat.ceil_le.mpr ht.2) 1
    have ht_ceil : t ≤ ((Nat.ceil (max t 0) + 1 : ℕ) : ℝ) := by
      have h1 : t ≤ (Nat.ceil (max t 0) : ℝ) := (le_max_left t 0).trans (Nat.le_ceil _)
      push_cast
      linarith
    have h1 := hagree (Nat.ceil (max t 0) + 1) (N + 1) hceil ⟨ht.1, ht_ceil⟩
    have h2 := hagree N (N + 1) (Nat.le_succ N) ht
    exact h1.trans h2.symm
  refine ⟨x, ?_, ?_, fun t ht ↦ ?_⟩
  · intro t ht
    obtain ⟨N, hN⟩ := exists_nat_ge (t + 1)
    have htN : t ≤ (N : ℝ) := by linarith
    have hltN : t < (N : ℝ) := by linarith
    have hsub : Icc (0 : ℝ) N ∈ 𝓝[Ici 0] t := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hltN)) ?_
      rintro s ⟨hs1, hs2⟩
      exact ⟨hs1, hs2.le⟩
    have hcontN : ContinuousWithinAt (α N) (Ici 0) t :=
      ((hαd N t ⟨ht, htN⟩).continuousWithinAt).mono_of_mem_nhdsWithin hsub
    exact hcontN.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hsub fun s hs ↦ hx_eq_on N hs) (hx_eq_on N ⟨ht, htN⟩)
  · have h0 : x 0 = α 0 0 := hx_eq_on 0 ⟨le_rfl, Nat.cast_nonneg 0⟩
    rw [h0, hα0 0]
  · obtain ⟨N, hN⟩ := exists_nat_ge (t + 1)
    have htN : t ≤ (N : ℝ) := by linarith
    have hltN : t < (N : ℝ) := by linarith
    have hsub : Icc (0 : ℝ) N ∈ 𝓝[Ici 0] t := by
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hltN)) ?_
      rintro s ⟨hs1, hs2⟩
      exact ⟨hs1, hs2.le⟩
    have hdN : HasDerivWithinAt (α N) (F (α N t)) (Ici 0) t :=
      (hαd N t ⟨ht, htN⟩).mono_of_mem_nhdsWithin hsub
    have hxt : x t = α N t := hx_eq_on N ⟨ht, htN⟩
    rw [hxt]
    exact hdN.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem hsub fun s hs ↦ hx_eq_on N hs) hxt

private theorem hasDerivAt_neg_strict_anti_left {g : ℝ → ℝ} {d t₀ : ℝ}
    (hg : HasDerivAt g d t₀) (hd : d < 0) :
    ∃ δ > 0, ∀ s ∈ Ioo (t₀ - δ) t₀, g t₀ < g s := by
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), h⁻¹ • (g (t₀ + h) - g t₀) < 0 :=
    hg.tendsto_slope_zero.eventually (Iio_mem_nhds hd)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hne : s - t₀ ∈ ({0} : Set ℝ)ᶜ := sub_ne_zero.mpr hs.2.ne
  have hdist : dist (s - t₀) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg (sub_neg.mpr hs.2)]
    linarith [hs.1]
  have hsl : (s - t₀)⁻¹ • (g (t₀ + (s - t₀)) - g t₀) < 0 := hball hdist hne
  rw [add_sub_cancel, smul_eq_mul] at hsl
  have hinv_neg : (s - t₀)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hs.2)
  nlinarith

/-- Global existence, uniqueness, strict positivity, and boundedness on `[0, ∞)` for the
excitable two-variable system (`Gumilev9.tex`, equation (6), lines 136–137) under `0 < α, y₀, γ`,
`β₁ ≤ 0`, `0 ≤ β₂`, and strictly positive initial data `0 < u₀ 0 ∧ 0 < u₀ 1`. -/
theorem existsUnique_global_excitableTwoField {p : TwoVarParams}
    (hp : p.IsPositiveCore) (hβ₁ : p.β₁ ≤ 0) (hβ₂ : 0 ≤ p.β₂)
    {u₀ : Fin 2 → ℝ} (hu₀ : 0 < u₀ 0 ∧ 0 < u₀ 1) :
    ∃ u : ℝ → Fin 2 → ℝ,
      IsForwardSolution (excitableTwoField p) u₀ u ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < u t 0 ∧ 0 < u t 1) ∧
      (∃ M : ℝ, ∀ t ∈ Ici (0 : ℝ), ‖u t‖ ≤ M) ∧
      (∀ u' : ℝ → Fin 2 → ℝ,
        IsForwardSolution (excitableTwoField p) u₀ u' → EqOn u' u (Ici 0)) := by
  obtain ⟨hα, hy₀, hγ⟩ := hp
  set a : ℝ := max (max 2 (u₀ 0 + 1)) (|1 + p.α| + |p.α| + |p.β₁ * p.y₀| + 2)
  have ha2 : 2 ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have ha_u₀ : u₀ 0 < a := lt_of_lt_of_le (by linarith)
    ((le_max_right _ _).trans (le_max_left _ _))
  have ha_pos : 0 < a := by linarith
  have ha_face : (1 - a) * (a - p.α) - p.β₁ * p.y₀ < 0 := by
    have ha_b : |1 + p.α| + |p.α| + |p.β₁ * p.y₀| + 2 ≤ a := le_max_right _ _
    have h1 : 1 + p.α ≤ |1 + p.α| := le_abs_self _
    have h2 : -p.α ≤ |p.α| := neg_le_abs _
    have h3 : -(p.β₁ * p.y₀) ≤ |p.β₁ * p.y₀| := neg_le_abs _
    have _hsq : 2 * a ≤ a * a := by nlinarith
    have hlin : (1 + p.α) * a ≤ |1 + p.α| * a :=
      mul_le_mul_of_nonneg_right h1 ha_pos.le
    nlinarith [abs_nonneg (1 + p.α), abs_nonneg p.α, abs_nonneg (p.β₁ * p.y₀)]
  set b : ℝ := max (max 2 (u₀ 1 + 1)) (p.y₀ + p.β₂ * a + 1)
  have hb_u₀ : u₀ 1 < b := lt_of_lt_of_le (by linarith)
    ((le_max_right _ _).trans (le_max_left _ _))
  have hb_pos : 0 < b := by
    linarith [show (2 : ℝ) ≤ b from (le_max_left _ _).trans (le_max_left _ _)]
  have hb_face : p.y₀ - b + p.β₂ * a < 0 := by
    have hb_b : p.y₀ + p.β₂ * a + 1 ≤ b := le_max_right _ _
    linarith
  obtain ⟨L, K, hb_trunc, hLip_trunc⟩ := truncLogField_bounded_and_lipschitz p ha_pos hb_pos
  obtain ⟨v, hv⟩ := exists_global_forward_of_bounded_lipschitz hb_trunc hLip_trunc (logVec2 u₀)
  set cap : Fin 2 → ℝ := ![Real.log a, Real.log b]
  have hv_prism : ∀ t ∈ Ici (0 : ℝ), v t 0 ≤ Real.log a ∧ v t 1 ≤ Real.log b := by
    by_contra hnot
    push Not at hnot
    obtain ⟨T, hT0, hTnot⟩ := hnot
    let φ : ℝ → ℝ := fun t ↦ max (v t 0 - Real.log a) (v t 1 - Real.log b)
    have hφ_cont : ContinuousOn φ (Icc 0 T) :=
      (((continuous_apply 0).comp_continuousOn (hv.continuousOn.mono Icc_subset_Ici_self)).sub
        continuousOn_const).sup
        (((continuous_apply 1).comp_continuousOn (hv.continuousOn.mono Icc_subset_Ici_self)).sub
          continuousOn_const)
    have hφ0 : φ 0 < 0 := by
      simp only [φ, hv.eval_zero, logVec2, max_lt_iff, sub_neg]
      exact ⟨Real.log_lt_log hu₀.1 ha_u₀, Real.log_lt_log hu₀.2 hb_u₀⟩
    have hφT : 0 < φ T := by
      simp only [φ, lt_max_iff, sub_pos]
      by_cases h0 : Real.log a < v T 0
      · exact Or.inl h0
      · push Not at h0
        exact Or.inr (hTnot h0)
    let S : Set ℝ := {t ∈ Icc 0 T | 0 ≤ φ t}
    have hS_closed : IsClosed S :=
      hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_ne : S.Nonempty := ⟨T, ⟨hT0, le_rfl⟩, hφT.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    set t_star := sInf S
    have ht_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht_pos : 0 < t_star := by
      rcases eq_or_lt_of_le ht_mem.1.1 with h0 | hpos
      · have hφ_eq : φ 0 = φ t_star := congr_arg φ h0
        linarith [ht_mem.2]
      · exact hpos
    have hlt_before : ∀ s ∈ Ico 0 t_star, φ s < 0 := by
      intro s hs
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht_mem.1.2⟩, hge⟩
      exact hs.2.not_ge (csInf_le hS_bdd hsS)
    have hφ_star : φ t_star = 0 := by
      refine le_antisymm ?_ ht_mem.2
      have hnhds : Ico 0 t_star ∈ 𝓝[<] t_star := Ico_mem_nhdsLT ht_pos
      have hnhds_icc : Icc 0 T ∈ 𝓝[<] t_star :=
        Filter.mem_of_superset hnhds fun s hs ↦ ⟨hs.1, hs.2.le.trans ht_mem.1.2⟩
      have htend : Filter.Tendsto φ (𝓝[<] t_star) (𝓝 (φ t_star)) :=
        (hφ_cont t_star ht_mem.1).mono_left (nhdsWithin_le_iff.mpr hnhds_icc)
      exact le_of_tendsto htend (Filter.eventually_of_mem hnhds fun s hs ↦ (hlt_before s hs).le)
    have hv_star_le : ∀ i, v t_star i ≤ cap i := by
      intro i
      have hmax_le : max (v t_star 0 - Real.log a) (v t_star 1 - Real.log b) ≤ 0 := hφ_star.le
      fin_cases i
      · simpa [cap] using sub_nonpos.mp (max_le_iff.mp hmax_le).1
      · simpa [cap] using sub_nonpos.mp (max_le_iff.mp hmax_le).2
    have htrunc_eq : truncLogField p a b (v t_star) = logExcitableTwoField p (v t_star) := by
      simp only [truncLogField, cap] at hv_star_le ⊢
      rw [clampPrism_of_le hv_star_le]
    have hderiv_star : HasDerivAt v (logExcitableTwoField p (v t_star)) t_star := by
      rw [← htrunc_eq]
      exact (hv.hasDerivWithinAt ht_mem.1.1).hasDerivAt (Ici_mem_nhds ht_pos)
    have hmax_cases := max_eq_iff.mp hφ_star
    rcases hmax_cases with ⟨h0_eq, _⟩ | ⟨h1_eq, _⟩
    · have hv0 : v t_star 0 = Real.log a := by linarith
      have hd0 : HasDerivAt (fun s ↦ v s 0) (logExcitableTwoField p (v t_star) 0) t_star :=
        (hasDerivAt_pi.mp hderiv_star) 0
      have hneg0 : logExcitableTwoField p (v t_star) 0 < 0 := by
        simp only [logExcitableTwoField, excitableTwoBracket, expVec2, Matrix.cons_val, hv0,
          Real.exp_log ha_pos]
        have hbeta : p.β₁ * Real.exp (v t_star 1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hβ₁ (Real.exp_pos _).le
        linarith
      obtain ⟨δ, hδ, hanti⟩ := hasDerivAt_neg_strict_anti_left hd0 hneg0
      set s := max (t_star / 2) (t_star - δ / 2)
      have hs_lt : s < t_star := max_lt (by linarith) (by linarith)
      have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hs_gt : t_star - δ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hvs := hanti s ⟨hs_gt, hs_lt⟩
      have hφs := hlt_before s ⟨hs_pos.le, hs_lt⟩
      have hvs_lt : v s 0 < Real.log a := by linarith [(max_lt_iff.mp hφs).1]
      linarith
    · have hv1 : v t_star 1 = Real.log b := by linarith
      have hd1 : HasDerivAt (fun s ↦ v s 1) (logExcitableTwoField p (v t_star) 1) t_star :=
        (hasDerivAt_pi.mp hderiv_star) 1
      have hv0_le : v t_star 0 ≤ Real.log a := hv_star_le 0
      have hneg1 : logExcitableTwoField p (v t_star) 1 < 0 := by
        simp only [logExcitableTwoField, excitableTwoBracket, expVec2, Matrix.cons_val, hv1,
          Real.exp_log hb_pos]
        have hexp0 : Real.exp (v t_star 0) ≤ a := by
          simpa [Real.exp_log ha_pos] using Real.exp_le_exp.mpr hv0_le
        have hbeta : p.β₂ * Real.exp (v t_star 0) ≤ p.β₂ * a :=
          mul_le_mul_of_nonneg_left hexp0 hβ₂
        exact mul_neg_of_pos_of_neg hγ (by linarith)
      obtain ⟨δ, hδ, hanti⟩ := hasDerivAt_neg_strict_anti_left hd1 hneg1
      set s := max (t_star / 2) (t_star - δ / 2)
      have hs_lt : s < t_star := max_lt (by linarith) (by linarith)
      have hs_pos : 0 < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hs_gt : t_star - δ < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hvs := hanti s ⟨hs_gt, hs_lt⟩
      have hφs := hlt_before s ⟨hs_pos.le, hs_lt⟩
      have hvs_lt : v s 1 < Real.log b := by linarith [(max_lt_iff.mp hφs).2]
      linarith
  have hv_log : IsForwardSolution (logExcitableTwoField p) (logVec2 u₀) v := by
    refine ⟨hv.continuousOn, hv.eval_zero, fun t ht ↦ ?_⟩
    have hle : ∀ i, v t i ≤ cap i := by
      intro i
      fin_cases i
      · exact (hv_prism t ht).1
      · exact (hv_prism t ht).2
    have htr : truncLogField p a b (v t) = logExcitableTwoField p (v t) := by
      simp only [truncLogField]
      rw [clampPrism_of_le hle]
    simpa [htr] using hv.hasDerivWithinAt ht
  set u : ℝ → Fin 2 → ℝ := fun t ↦ expVec2 (v t)
  have hu_sol : IsForwardSolution (excitableTwoField p) u₀ u :=
    isForwardSolution_expVec2_of_log (fun i ↦ by fin_cases i <;> [exact hu₀.1; exact hu₀.2]) hv_log
  refine ⟨u, hu_sol, ?_, ⟨max a b, ?_⟩, ?_⟩
  · intro t _
    exact ⟨Real.exp_pos _, Real.exp_pos _⟩
  · intro t ht
    refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left ha_pos.le)).mpr fun i ↦ ?_
    fin_cases i
    · have hle : Real.exp (v t 0) ≤ a := by
        simpa [Real.exp_log ha_pos] using Real.exp_le_exp.mpr (hv_prism t ht).1
      simpa [u, expVec2, Real.norm_of_nonneg (Real.exp_pos _).le] using hle.trans (le_max_left a b)
    · have hle : Real.exp (v t 1) ≤ b := by
        simpa [Real.exp_log hb_pos] using Real.exp_le_exp.mpr (hv_prism t ht).2
      simpa [u, expVec2, Real.norm_of_nonneg (Real.exp_pos _).le] using
        hle.trans (le_max_right a b)
  · intro u' hu' t ht
    exact excitableTwoField_unique_on_Icc p
      (hu'.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hu'.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (hu_sol.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hu_sol.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (hu'.eval_zero.trans hu_sol.eval_zero.symm)
      ⟨ht, le_rfl⟩

end GlobalWellPosedness

end Papers.arxiv_2201_12873

end
