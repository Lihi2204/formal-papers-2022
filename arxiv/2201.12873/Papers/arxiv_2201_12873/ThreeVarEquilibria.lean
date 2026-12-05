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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three-Variable Equilibria, Picard–Lindelöf Well-Posedness, and Log–Exp ODE Equivalence

Formalizes Section 3 and the deterministic logarithmic coordinate transformation of Section 4 of
Piunovskiy and Vasiev, *"Modelling Ethnogenesis"* (`arXiv:2201.12873v1`, `Gumilev9.tex`
lines 164–262), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_12873.threeVarField_contDiff`,
  `Papers.arxiv_2201_12873.threeVarField_locallyLipschitz`,
  `Papers.arxiv_2201_12873.threeVarField_isPicardLindelof`,
  `Papers.arxiv_2201_12873.threeVarField_exists_local_solution`,
  `Papers.arxiv_2201_12873.threeVarField_unique_on_Icc`: smoothness, local Lipschitz
  regularity, local Picard–Lindelöf well-posedness, and forward uniqueness on `[0, T]` for the
  three-variable ODE system (`Gumilev9.tex`, equation (7), line 177).
* `Papers.arxiv_2201_12873.IsEquilibrium`,
  `Papers.arxiv_2201_12873.isEquilibrium_zero`,
  `Papers.arxiv_2201_12873.isEquilibrium_semiTrivialY`,
  `Papers.arxiv_2201_12873.isEquilibrium_zero_pos_pos_iff`,
  `Papers.arxiv_2201_12873.isEquilibrium_zero_zero_pos_iff`,
  `Papers.arxiv_2201_12873.isEquilibrium_x_zero_iff`: complete classification of steady states
  with `x = 0` (`Gumilev9.tex`, lines 180–191).
* `Papers.arxiv_2201_12873.fig4Params_equilibria`,
  `Papers.arxiv_2201_12873.fig4Params_y_eq_zero_of_x_ne_zero`,
  `Papers.arxiv_2201_12873.fig4Params_x_ne_zero_cases`,
  `Papers.arxiv_2201_12873.fig4Params_ten_real_eight_nonneg_equilibria`,
  `Papers.arxiv_2201_12873.fig5Params_equilibria`,
  `Papers.arxiv_2201_12873.fig6Params_equilibria`: exact steady-state evaluations, `x ≠ 0`
  equilibrium classification and 10-real / 8-nonnegative count erratum witness for `fig4Params`,
  and benchmark evaluations for Figures 5 and 6 (`Gumilev9.tex`, lines 204–205, 220, 227).
* `Papers.arxiv_2201_12873.isForwardSolution_logThreeVarField_iff`,
  `Papers.arxiv_2201_12873.isForwardSolution_threeVarField_pos_iff`,
  `Papers.arxiv_2201_12873.threeVarField_forward_pos_of_log_solution`: equivalence between
  forward solutions of the log-transformed ODE (`Gumilev9.tex`, equation (9)) and strictly
  positive forward solutions of the original ODE (`Gumilev9.tex`, equation (7)) under the
  coordinate transformations (8).

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`):
  * Equation (7) and local Picard–Lindelöf existence/uniqueness (lines 167–177):
    `threeVarField_contDiff`, `threeVarField_locallyLipschitz`, `threeVarField_isPicardLindelof`,
    `threeVarField_exists_local_solution`, `threeVarField_unique_on_Icc`.
  * Steady states with `x = 0` (lines 180–191): `IsEquilibrium`, `isEquilibrium_zero`,
    `isEquilibrium_semiTrivialY`, `isEquilibrium_zero_pos_pos_iff`,
    `isEquilibrium_zero_zero_pos_iff`, `isEquilibrium_x_zero_iff`.
  * Benchmark steady-state evaluations for Figures 4, 5, and 6 (lines 204–205, 220, 227):
    `fig4Params_equilibria`, `fig4Params_y_eq_zero_of_x_ne_zero`, `fig4Params_x_ne_zero_cases`,
    `fig4Params_ten_real_eight_nonneg_equilibria`, `fig5Params_equilibria`, `fig6Params_equilibria`.
  * Logarithmic transformation (8)–(9) and solution correspondence (lines 248–261):
    `isForwardSolution_logThreeVarField_iff`, `isForwardSolution_threeVarField_pos_iff`,
    `threeVarField_forward_pos_of_log_solution`.
-/

public section

open Set Metric
open scoped NNReal

namespace Papers.arxiv_2201_12873

/-! ### Smoothness, local Lipschitz property, and Picard–Lindelöf well-posedness -/

section WellPosedness

/-- The per-capita growth bracket vector `threeVarBracket p` is smooth (`C^∞`, in fact analytic
`ContDiff ℝ ⊤`). -/
theorem threeVarBracket_contDiff (p : ThreeVarParams) : ContDiff ℝ ⊤ (threeVarBracket p) := by
  refine contDiff_pi' fun i ↦ ?_
  fin_cases i
  · exact (((contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0)).mul
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).sub contDiff_const)).add
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).sub contDiff_const))).add
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).sub contDiff_const))
  · exact ((contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1)).add
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0))).add
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).sub contDiff_const))
  · exact (((contDiff_const.sub (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)).mul
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).sub contDiff_const)).add
      (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0))).add
      (contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).sub contDiff_const))

/-- The three-variable vector field `threeVarField p` (`Gumilev9.tex`, equation (7)) is smooth
(`ContDiff ℝ ⊤`). -/
theorem threeVarField_contDiff (p : ThreeVarParams) : ContDiff ℝ ⊤ (threeVarField p) := by
  refine contDiff_pi' fun i ↦ ?_
  have hbr : ContDiff ℝ ⊤ fun u : Fin 3 → ℝ ↦ threeVarBracket p u i :=
    (contDiff_pi.mp (threeVarBracket_contDiff p)) i
  exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i)).mul hbr

/-- The log-transformed three-variable vector field `logThreeVarField p` (`Gumilev9.tex`,
equation (9)) is smooth (`ContDiff ℝ ⊤`). -/
theorem logThreeVarField_contDiff (p : ThreeVarParams) : ContDiff ℝ ⊤ (logThreeVarField p) := by
  have hexp : ContDiff ℝ ⊤ expVec :=
    contDiff_pi' fun i ↦ (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).exp
  refine contDiff_pi' fun i ↦ ?_
  have hcomp : ContDiff ℝ ⊤ fun v : Fin 3 → ℝ ↦ threeVarBracket p (expVec v) i :=
    (contDiff_pi.mp ((threeVarBracket_contDiff p).comp hexp)) i
  exact contDiff_const.mul hcomp

/-- The three-variable vector field `threeVarField p` is locally Lipschitz on `Fin 3 → ℝ`
(`Gumilev9.tex`, line 177). -/
theorem threeVarField_locallyLipschitz (p : ThreeVarParams) :
    LocallyLipschitz (threeVarField p) :=
  ((threeVarField_contDiff p).of_le le_top).locallyLipschitz

/-- The log-transformed vector field `logThreeVarField p` is locally Lipschitz on `Fin 3 → ℝ`. -/
theorem logThreeVarField_locallyLipschitz (p : ThreeVarParams) :
    LocallyLipschitz (logThreeVarField p) :=
  ((logThreeVarField_contDiff p).of_le le_top).locallyLipschitz

/-- Local Picard–Lindelöf hypothesis bundle `IsPicardLindelof` for `threeVarField p` at every
initial state `u₀ : Fin 3 → ℝ` (`Gumilev9.tex`, line 177). -/
theorem threeVarField_isPicardLindelof (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a : ℝ≥0) (r : ℝ≥0) (L : ℝ≥0) (K : ℝ≥0) (_ : 0 < r),
      ∀ t₀ : ℝ, IsPicardLindelof (fun _ ↦ threeVarField p)
        (tmin := t₀ - ε) (tmax := t₀ + ε) ⟨t₀, by simp [le_of_lt hε]⟩ u₀ a r L K :=
  IsPicardLindelof.of_contDiffAt_one ((threeVarField_contDiff p).contDiffAt.of_le le_top)

/-- Local Picard–Lindelöf hypothesis bundle `IsPicardLindelof` for `logThreeVarField p` at every
initial state `v₀ : Fin 3 → ℝ`. -/
theorem logThreeVarField_isPicardLindelof (p : ThreeVarParams) (v₀ : Fin 3 → ℝ) :
    ∃ (ε : ℝ) (hε : 0 < ε) (a : ℝ≥0) (r : ℝ≥0) (L : ℝ≥0) (K : ℝ≥0) (_ : 0 < r),
      ∀ t₀ : ℝ, IsPicardLindelof (fun _ ↦ logThreeVarField p)
        (tmin := t₀ - ε) (tmax := t₀ + ε) ⟨t₀, by simp [le_of_lt hε]⟩ v₀ a r L K :=
  IsPicardLindelof.of_contDiffAt_one ((logThreeVarField_contDiff p).contDiffAt.of_le le_top)

/-- Local existence of a continuously differentiable solution to the three-variable system
(`Gumilev9.tex`, equation (7), line 177) near `t = 0`. -/
theorem threeVarField_exists_local_solution (p : ThreeVarParams) (u₀ : Fin 3 → ℝ) :
    ∃ (ε : ℝ) (_ : 0 < ε) (u : ℝ → Fin 3 → ℝ),
      u 0 = u₀ ∧ ∀ t ∈ Icc (-ε) ε, HasDerivWithinAt u (threeVarField p (u t)) (Icc (-ε) ε) t := by
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ := threeVarField_isPicardLindelof p u₀
  obtain ⟨u, hu0, hud⟩ :=
    (hpl 0).exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_self (le_of_lt hr))
  simp only [zero_sub, zero_add] at hu0 hud
  exact ⟨ε, hε, u, hu0, hud⟩

/-- Forward uniqueness on any compact interval `[0, T]` for solutions of `threeVarField p`
sharing the same initial state at `t = 0` (`Gumilev9.tex`, line 177). -/
theorem threeVarField_unique_on_Icc (p : ThreeVarParams) {T : ℝ} {u₁ u₂ : ℝ → Fin 3 → ℝ}
    (hu₁_cont : ContinuousOn u₁ (Icc 0 T))
    (hu₁_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt u₁ (threeVarField p (u₁ t)) (Ici t) t)
    (hu₂_cont : ContinuousOn u₂ (Icc 0 T))
    (hu₂_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt u₂ (threeVarField p (u₂ t)) (Ici t) t)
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
    have hmem1 : ∀ t ∈ Icc 0 T, u₁ t ∈ closedBall (0 : Fin 3 → ℝ) R := fun t ht ↦
      closedBall_subset_closedBall (le_max_left R₁ R₂) (hR₁ (mem_image_of_mem u₁ ht))
    have hmem2 : ∀ t ∈ Icc 0 T, u₂ t ∈ closedBall (0 : Fin 3 → ℝ) R := fun t ht ↦
      closedBall_subset_closedBall (le_max_right R₁ R₂) (hR₂ (mem_image_of_mem u₂ ht))
    obtain ⟨K, hK⟩ :=
      (threeVarField_locallyLipschitz p).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (isCompact_closedBall (0 : Fin 3 → ℝ) R)
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hK) hu₁_cont hu₁_deriv
      (fun t ht ↦ hmem1 t (Ico_subset_Icc_self ht)) hu₂_cont hu₂_deriv
      (fun t ht ↦ hmem2 t (Ico_subset_Icc_self ht)) h0

end WellPosedness

/-! ### Steady states with `x = 0` (`Gumilev9.tex`, lines 180–191) -/

section Equilibria

/-- `IsEquilibrium p u` states that `u : Fin 3 → ℝ` is a steady state (equilibrium) of the
three-variable deterministic vector field `threeVarField p` (`Gumilev9.tex`, equation (7)). -/
@[expose] def IsEquilibrium (p : ThreeVarParams) (u : Fin 3 → ℝ) : Prop :=
  threeVarField p u = 0

/-- Definitional unfolding of `IsEquilibrium`. -/
theorem isEquilibrium_def (p : ThreeVarParams) (u : Fin 3 → ℝ) :
    IsEquilibrium p u = (threeVarField p u = 0) := rfl

/-- Equational characterization of `IsEquilibrium`. -/
@[simp, grind =]
theorem isEquilibrium_iff {p : ThreeVarParams} {u : Fin 3 → ℝ} :
    IsEquilibrium p u ↔ threeVarField p u = 0 := by rfl

/-- Componentwise characterization of `IsEquilibrium p u`. -/
theorem isEquilibrium_iff_coords {p : ThreeVarParams} {u : Fin 3 → ℝ} :
    IsEquilibrium p u ↔
      threeVarField p u 0 = 0 ∧ threeVarField p u 1 = 0 ∧ threeVarField p u 2 = 0 := by
  rw [isEquilibrium_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  rfl

/-- The extinction state `(x₁, y₁, z₁) = (0, 0, 0)` is always an equilibrium
(`Gumilev9.tex`, line 182). -/
theorem isEquilibrium_zero (p : ThreeVarParams) :
    IsEquilibrium p ![0, 0, 0] := by
  rw [isEquilibrium_iff_coords]
  simp [threeVarField_apply]

/-- The harmonious-only state `(x₂, y₂, z₂) = (0, y₀ - β₂₃ z₀, 0)` is always an equilibrium
(`Gumilev9.tex`, line 183). -/
theorem isEquilibrium_semiTrivialY (p : ThreeVarParams) :
    IsEquilibrium p ![0, p.y₀ - p.β₂₃ * p.z₀, 0] := by
  rw [isEquilibrium_iff_coords]
  simp only [threeVarField_apply, threeVarRate_zero, threeVarRate_one, threeVarRate_two,
    threeVarBracket_zero, threeVarBracket_one, threeVarBracket_two, Matrix.cons_val]
  refine ⟨by ring, ?_, by ring⟩
  have hbr : p.y₀ - (p.y₀ - p.β₂₃ * p.z₀) + p.β₂₁ * 0 + p.β₂₃ * (0 - p.z₀) = 0 := by ring
  rw [hbr, mul_zero]

/-- Characterization of equilibria `(0, y, z)` with `y ≠ 0` and `z ≠ 0` (`Gumilev9.tex`,
lines 184–188): under `0 < γ₂` and `0 < γ₃`, `(0, y, z)` is an equilibrium iff the two bracket
equations hold, which holds iff `y = y₀ + β₂₃ (z - z₀)` and `z ∈ {z₀, α₂ + β₂₃ β₃₂}`. -/
theorem isEquilibrium_zero_pos_pos_iff {p : ThreeVarParams} (hγ₂ : 0 < p.γ₂) (hγ₃ : 0 < p.γ₃)
    {y z : ℝ} (hy : y ≠ 0) (hz : z ≠ 0) :
    IsEquilibrium p ![0, y, z] ↔
      (p.y₀ - y + p.β₂₃ * (z - p.z₀) = 0 ∧
        (p.z₀ - z) * (z - p.α₂) + p.β₃₂ * (y - p.y₀) = 0) := by
  rw [isEquilibrium_iff_coords]
  simp only [threeVarField_apply, threeVarRate_zero, threeVarRate_one, threeVarRate_two,
    threeVarBracket_zero, threeVarBracket_one, threeVarBracket_two, Matrix.cons_val,
    mul_zero, zero_mul, true_and]
  have h1 : p.γ₂ * y ≠ 0 := mul_ne_zero hγ₂.ne' hy
  have h2 : p.γ₃ * z ≠ 0 := mul_ne_zero hγ₃.ne' hz
  constructor
  · rintro ⟨heq1, heq2⟩
    refine ⟨?_, ?_⟩
    · have := (mul_eq_zero.mp heq1).resolve_left h1
      linarith
    · have := (mul_eq_zero.mp heq2).resolve_left h2
      linarith
  · rintro ⟨hb1, hb2⟩
    refine ⟨?_, ?_⟩
    · have : p.y₀ - y + 0 + p.β₂₃ * (z - p.z₀) = 0 := by linarith
      rw [this, mul_zero]
    · have : (p.z₀ - z) * (z - p.α₂) + 0 + p.β₃₂ * (y - p.y₀) = 0 := by linarith
      rw [this, mul_zero]

/-- Explicit algebraic solution of the `(y₃,₄, z₃,₄)` equilibrium system (`Gumilev9.tex`,
lines 184–188). -/
theorem bracket_zero_pos_pos_iff (p : ThreeVarParams) (y z : ℝ) :
    (p.y₀ - y + p.β₂₃ * (z - p.z₀) = 0 ∧
      (p.z₀ - z) * (z - p.α₂) + p.β₃₂ * (y - p.y₀) = 0) ↔
    (y = p.y₀ + p.β₂₃ * (z - p.z₀) ∧ (z = p.z₀ ∨ z = p.α₂ + p.β₂₃ * p.β₃₂)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y = p.y₀ + p.β₂₃ * (z - p.z₀) := by linarith
    refine ⟨hy, ?_⟩
    have hfac : -(z - p.z₀) * (z - (p.α₂ + p.β₂₃ * p.β₃₂)) = 0 := by
      calc
        -(z - p.z₀) * (z - (p.α₂ + p.β₂₃ * p.β₃₂))
          = (p.z₀ - z) * (z - p.α₂) + p.β₃₂ * (y - p.y₀) := by rw [hy]; ring
        _ = 0 := h2
    rcases mul_eq_zero.mp hfac with hz0 | hz1
    · left; linarith
    · right; linarith
  · rintro ⟨hy, hz | hz⟩
    · subst hz
      refine ⟨by linarith, ?_⟩
      rw [hy]
      ring
    · refine ⟨by linarith, ?_⟩
      rw [hy, hz]
      ring

/-- Combined classification of equilibria `(0, y, z)` with `y ≠ 0` and `z ≠ 0`
(`Gumilev9.tex`, lines 184–188). -/
theorem isEquilibrium_zero_pos_pos_explicit_iff {p : ThreeVarParams}
    (hγ₂ : 0 < p.γ₂) (hγ₃ : 0 < p.γ₃) {y z : ℝ} (hy : y ≠ 0) (hz : z ≠ 0) :
    IsEquilibrium p ![0, y, z] ↔
      (y = p.y₀ + p.β₂₃ * (z - p.z₀) ∧ (z = p.z₀ ∨ z = p.α₂ + p.β₂₃ * p.β₃₂)) :=
  (isEquilibrium_zero_pos_pos_iff hγ₂ hγ₃ hy hz).trans (bracket_zero_pos_pos_iff p y z)

/-- Characterization of equilibria `(0, 0, z)` with `z ≠ 0` (`Gumilev9.tex`, lines 189–190):
under `0 < γ₃`, `(0, 0, z)` is an equilibrium iff `(z₀ - z)(z - α₂) - β₃₂ y₀ = 0`. -/
theorem isEquilibrium_zero_zero_pos_iff {p : ThreeVarParams} (hγ₃ : 0 < p.γ₃)
    {z : ℝ} (hz : z ≠ 0) :
    IsEquilibrium p ![0, 0, z] ↔ (p.z₀ - z) * (z - p.α₂) - p.β₃₂ * p.y₀ = 0 := by
  rw [isEquilibrium_iff_coords]
  simp only [threeVarField_apply, threeVarRate_zero, threeVarRate_one, threeVarRate_two,
    threeVarBracket_zero, threeVarBracket_one, threeVarBracket_two, Matrix.cons_val,
    mul_zero, zero_mul, true_and]
  have h2 : p.γ₃ * z ≠ 0 := mul_ne_zero hγ₃.ne' hz
  constructor
  · intro heq
    have := (mul_eq_zero.mp heq).resolve_left h2
    linarith
  · intro hb
    have : (p.z₀ - z) * (z - p.α₂) + 0 + p.β₃₂ * (0 - p.y₀) = 0 := by linarith
    rw [this, mul_zero]

/-- Complete classification of steady states of `threeVarField p` on the invariant plane `x = 0`
(`Gumilev9.tex`, lines 180–191). -/
theorem isEquilibrium_x_zero_iff {p : ThreeVarParams} (hγ₂ : 0 < p.γ₂) (hγ₃ : 0 < p.γ₃)
    {u : Fin 3 → ℝ} (hx : u 0 = 0) :
    IsEquilibrium p u ↔
      u = ![0, 0, 0] ∨
      u = ![0, p.y₀ - p.β₂₃ * p.z₀, 0] ∨
      (∃ y z, y ≠ 0 ∧ z ≠ 0 ∧ y = p.y₀ + p.β₂₃ * (z - p.z₀) ∧
        (z = p.z₀ ∨ z = p.α₂ + p.β₂₃ * p.β₃₂) ∧ u = ![0, y, z]) ∨
      (∃ z, z ≠ 0 ∧ (p.z₀ - z) * (z - p.α₂) - p.β₃₂ * p.y₀ = 0 ∧ u = ![0, 0, z]) := by
  have hu_eq : u = ![0, u 1, u 2] := by
    ext i
    fin_cases i
    · exact hx
    · rfl
    · rfl
  constructor
  · intro heq
    rw [hu_eq] at heq
    rcases eq_or_ne (u 1) 0 with hy0 | hy0
    · rcases eq_or_ne (u 2) 0 with hz0 | hz0
      · left
        rw [hu_eq, hy0, hz0]
      · right; right; right
        rw [hy0] at heq
        refine ⟨u 2, hz0, (isEquilibrium_zero_zero_pos_iff hγ₃ hz0).mp heq, ?_⟩
        rw [hu_eq, hy0]
        rfl
    · rcases eq_or_ne (u 2) 0 with hz0 | hz0
      · right; left
        rw [hz0, isEquilibrium_iff_coords] at heq
        simp only [threeVarField_apply, threeVarRate_one, threeVarBracket_one,
          Matrix.cons_val] at heq
        have h1 : p.γ₂ * u 1 ≠ 0 := mul_ne_zero hγ₂.ne' hy0
        have hbr := (mul_eq_zero.mp heq.2.1).resolve_left h1
        have hy_val : u 1 = p.y₀ - p.β₂₃ * p.z₀ := by linarith
        rw [hu_eq, hy_val, hz0]
      · right; right; left
        obtain ⟨hy_val, hz_val⟩ :=
          (isEquilibrium_zero_pos_pos_explicit_iff hγ₂ hγ₃ hy0 hz0).mp heq
        exact ⟨u 1, u 2, hy0, hz0, hy_val, hz_val, hu_eq⟩
  · rintro (rfl | rfl | ⟨y, z, hy, hz, hy_val, hz_val, rfl⟩ | ⟨z, hz, hb, rfl⟩)
    · exact isEquilibrium_zero p
    · exact isEquilibrium_semiTrivialY p
    · exact (isEquilibrium_zero_pos_pos_explicit_iff hγ₂ hγ₃ hy hz).mpr ⟨hy_val, hz_val⟩
    · exact (isEquilibrium_zero_zero_pos_iff hγ₃ hz).mpr hb

end Equilibria

/-! ### Benchmark steady-state evaluations for Figures 4, 5, and 6 -/

section BenchmarkEquilibria

/-- The Figure 4 parameter set satisfies the standing parameter regime `IsStandard`. -/
theorem fig4Params_isStandard : fig4Params.IsStandard := by
  simp [ThreeVarParams.isStandard_iff]

/-- Exact verification of the six steady states `(x₁, y₁, z₁), …, (x₆, y₆, z₆)` with `x = 0` for
`fig4Params` (`Gumilev9.tex`, lines 204–205):
`(0, 0, 0)`, `(0, 53/1000, 0)`, `(0, 64/1000, 11/100)`, `(0, 75/1000, 22/100)`,
`(0, 0, 22/100)`, and `(0, 0, 11/100)`. -/
theorem fig4Params_equilibria :
    IsEquilibrium fig4Params ![0, 0, 0] ∧
    IsEquilibrium fig4Params ![0, 53 / 1000, 0] ∧
    IsEquilibrium fig4Params ![0, 64 / 1000, 11 / 100] ∧
    IsEquilibrium fig4Params ![0, 75 / 1000, 22 / 100] ∧
    IsEquilibrium fig4Params ![0, 0, 22 / 100] ∧
    IsEquilibrium fig4Params ![0, 0, 11 / 100] := by
  refine ⟨isEquilibrium_zero fig4Params, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ![0, fig4Params.y₀ - fig4Params.β₂₃ * fig4Params.z₀, 0] =
        (![0, 53 / 1000, 0] : Fin 3 → ℝ) := by
      ext i; fin_cases i <;> simp; norm_num
    rw [← h]
    exact isEquilibrium_semiTrivialY fig4Params
  · refine (isEquilibrium_zero_pos_pos_explicit_iff (by simp) (by simp)
      (by norm_num) (by norm_num)).mpr ⟨?_, Or.inr ?_⟩
    · simp; norm_num
    · simp
  · refine (isEquilibrium_zero_pos_pos_explicit_iff (by simp) (by simp)
      (by norm_num) (by norm_num)).mpr ⟨?_, Or.inl ?_⟩
    · simp
    · simp
  · refine (isEquilibrium_zero_zero_pos_iff (by simp) (by norm_num)).mpr ?_
    simp
  · refine (isEquilibrium_zero_zero_pos_iff (by simp) (by norm_num)).mpr ?_
    simp

/-- For `fig4Params` (`Gumilev9.tex`, lines 196–204), every equilibrium with `x ≠ 0` must lie on the
invariant plane `y = 0`: because `β₁₂ * β₂₃ + β₁₃ = (-6) * (1/10) + 6/10 = 0`, assuming `y ≠ 0`
forces `B₁ = -x² - (17/100) x - 3/100 < 0`. -/
theorem fig4Params_y_eq_zero_of_x_ne_zero {u : Fin 3 → ℝ}
    (heq : IsEquilibrium fig4Params u) (hx : u 0 ≠ 0) :
    u 1 = 0 := by
  by_contra hy
  rw [isEquilibrium_iff_coords] at heq
  simp only [threeVarField_apply, threeVarRate_zero, threeVarRate_one, threeVarBracket_zero,
    threeVarBracket_one, fig4Params_α₁, fig4Params_y₀, fig4Params_z₀, fig4Params_β₁₂,
    fig4Params_β₁₃, fig4Params_β₂₁, fig4Params_β₂₃, fig4Params_γ₁, fig4Params_γ₂] at heq
  have h1 : (1 - u 0) * (u 0 - 3 / 100) + (-6) * (u 1 - 75 / 1000) +
      (6 / 10) * (u 2 - 22 / 100) = 0 :=
    (mul_eq_zero.mp heq.1).resolve_left (by simp [hx])
  have h2 : 75 / 1000 - u 1 + (2 / 10) * u 0 + (1 / 10) * (u 2 - 22 / 100) = 0 :=
    (mul_eq_zero.mp heq.2.1).resolve_left (mul_ne_zero (by norm_num) hy)
  nlinarith [sq_nonneg (u 0 + 17 / 200)]

/-- Complete algebraic classification of all `fig4Params` equilibria with `x ≠ 0`
(`Gumilev9.tex`, line 204): necessarily `y = 0`, and either `z = 0` with
`x² - (103/100) x - 288/1000 = 0`, or `z ≠ 0` with `x = 2 (z - 22/100)(z - 11/100)` and
`-x² + (103/100) x + 288/1000 + (6/10) z = 0`. -/
theorem fig4Params_x_ne_zero_cases {u : Fin 3 → ℝ}
    (heq : IsEquilibrium fig4Params u) (hx : u 0 ≠ 0) :
    u 1 = 0 ∧
      ((u 2 = 0 ∧ u 0 ^ 2 - (103 / 100) * u 0 - 288 / 1000 = 0) ∨
        (u 2 ≠ 0 ∧ u 0 = 2 * (u 2 - 22 / 100) * (u 2 - 11 / 100) ∧
          -(u 0 ^ 2) + (103 / 100) * u 0 + 288 / 1000 + (6 / 10) * u 2 = 0)) := by
  have hy : u 1 = 0 := fig4Params_y_eq_zero_of_x_ne_zero heq hx
  refine ⟨hy, ?_⟩
  rw [isEquilibrium_iff_coords] at heq
  simp only [threeVarField_apply, threeVarRate_zero, threeVarRate_two, threeVarBracket_zero,
    threeVarBracket_two, fig4Params_α₁, fig4Params_α₂, fig4Params_y₀, fig4Params_z₀,
    fig4Params_β₁₂, fig4Params_β₁₃, fig4Params_β₃₁, fig4Params_β₃₂, fig4Params_γ₁,
    fig4Params_γ₃, hy] at heq
  have h1 : (1 - u 0) * (u 0 - 3 / 100) + (-6) * (0 - 75 / 1000) +
      (6 / 10) * (u 2 - 22 / 100) = 0 :=
    (mul_eq_zero.mp heq.1).resolve_left (by simp [hx])
  have h1' : -(u 0 ^ 2) + (103 / 100) * u 0 + 288 / 1000 + (6 / 10) * u 2 = 0 := by linarith
  rcases eq_or_ne (u 2) 0 with hz | hz
  · left
    exact ⟨hz, by rw [hz] at h1'; linarith⟩
  · right
    have h3 : (22 / 100 - u 2) * (u 2 - 11 / 100) + (5 / 10) * u 0 + 0 * (0 - 75 / 1000) = 0 :=
      (mul_eq_zero.mp heq.2.2).resolve_left (mul_ne_zero (by norm_num) hz)
    refine ⟨hz, by linarith, h1'⟩

private noncomputable def fig4TenFamily (x₁ x₂ xPos xNeg zPos zNeg : ℝ) (k : Fin 10) : Fin 3 → ℝ :=
  match k.1 with
  | 0 => ![0, 0, 0]
  | 1 => ![0, 53 / 1000, 0]
  | 2 => ![0, 64 / 1000, 11 / 100]
  | 3 => ![0, 75 / 1000, 22 / 100]
  | 4 => ![0, 0, 22 / 100]
  | 5 => ![0, 0, 11 / 100]
  | 6 => ![x₁, 0, 0]
  | 7 => ![xPos, 0, zPos]
  | 8 => ![x₂, 0, 0]
  | _ => ![xNeg, 0, zNeg]

private lemma fig4TenFamily_injective {x₁ x₂ xPos xNeg zPos zNeg : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : x₂ < 0) (hxPos : 0 < xPos) (hzPos : 1 < zPos)
    (hxNeg : 0 < xNeg) (hzNeg : zNeg < 0) :
    Function.Injective (fig4TenFamily x₁ x₂ xPos xNeg zPos zNeg) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have h0 := congrFun hij 0
  have h1 := congrFun hij 1
  have h2 := congrFun hij 2
  have hz_lt : ∀ m (hm : m < 10), m < 6 →
      fig4TenFamily x₁ x₂ xPos xNeg zPos zNeg ⟨m, hm⟩ 0 = 0 := by
    intro m hm hm6
    interval_cases m <;> rfl
  have hnz_ge : ∀ m (hm : m < 10), 6 ≤ m →
      fig4TenFamily x₁ x₂ xPos xNeg zPos zNeg ⟨m, hm⟩ 0 ≠ 0 := by
    intro m hm hm6
    interval_cases m <;> simp only [fig4TenFamily, Matrix.cons_val] <;> linarith
  by_cases hi6 : i < 6
  · by_cases hj6 : j < 6
    · ext
      dsimp only
      interval_cases i <;> interval_cases j <;>
        simp only [fig4TenFamily, Matrix.cons_val] at h1 h2 <;>
        first | rfl | linarith
    · exact False.elim (hnz_ge j hj (by omega) (h0.symm.trans (hz_lt i hi hi6)))
  · by_cases hj6 : j < 6
    · exact False.elim (hnz_ge i hi (by omega) (h0.trans (hz_lt j hj hj6)))
    · ext
      dsimp only
      interval_cases i <;> interval_cases j <;>
        simp only [fig4TenFamily, Matrix.cons_val] at h0 h2 <;>
        first | rfl | linarith

private noncomputable def fig4XFn (z : ℝ) : ℝ :=
  2 * (z - 22 / 100) * (z - 11 / 100)

private noncomputable def fig4G (z : ℝ) : ℝ :=
  -(fig4XFn z) ^ 2 + (103 / 100) * fig4XFn z + 288 / 1000 + (6 / 10) * z

private lemma fig4G_continuous : Continuous fig4G := by
  have hx_cont : Continuous fig4XFn :=
    (continuous_const.mul (continuous_id.sub continuous_const)).mul
      (continuous_id.sub continuous_const)
  exact ((((hx_cont.pow 2).neg).add (continuous_const.mul hx_cont)).add continuous_const).add
    (continuous_const.mul continuous_id)

private lemma hasDerivAt_fig4G (z : ℝ) :
    HasDerivAt fig4G
      ((-2 * fig4XFn z + 103 / 100) * (4 * z - 66 / 100) + 6 / 10) z := by
  have hx1 : HasDerivAt (fun w : ℝ ↦ w - 22 / 100) 1 z :=
    (hasDerivAt_sub_const_iff (22 / 100 : ℝ)).mpr (hasDerivAt_id z)
  have hx2 : HasDerivAt (fun w : ℝ ↦ w - 11 / 100) 1 z :=
    (hasDerivAt_sub_const_iff (11 / 100 : ℝ)).mpr (hasDerivAt_id z)
  have hx : HasDerivAt fig4XFn (4 * z - 66 / 100) z := by
    have hmul := (hx1.const_mul 2).mul hx2
    exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring)
  have hsq : HasDerivAt (fun w ↦ fig4XFn w * fig4XFn w)
      ((4 * z - 66 / 100) * fig4XFn z + fig4XFn z * (4 * z - 66 / 100)) z :=
    hx.mul hx
  have hzlin : HasDerivAt (fun w : ℝ ↦ (6 / 10 : ℝ) * w) ((6 / 10) * 1) z :=
    (hasDerivAt_id z).const_mul (6 / 10 : ℝ)
  have h1 := (hasDerivAt_add_const_iff (288 / 1000 : ℝ)).mpr
    ((hsq.neg.add (hx.const_mul (103 / 100))).add hzlin)
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)).congr_deriv (by ring)
  change -(fig4XFn w) ^ 2 + (103 / 100) * fig4XFn w + 288 / 1000 + (6 / 10) * w =
    -(fig4XFn w * fig4XFn w) + (103 / 100) * fig4XFn w + (6 / 10) * w + 288 / 1000
  ring

private lemma fig4G_pos_on_Icc {z : ℝ} (hz : z ∈ Icc (-3 / 10 : ℝ) (85 / 100)) :
    0 < fig4G z := by
  have hx_eq : fig4XFn z = 2 * (z - 33 / 200) ^ 2 - 121 / 20000 := by
    simp only [fig4XFn]
    ring
  have hx_lo : -(1 / 100 : ℝ) ≤ fig4XFn z := by
    have hsq : 0 ≤ (z - 33 / 200) ^ 2 := sq_nonneg _
    linarith
  have hdiff_mul : 0 ≤ (137 / 200 - (z - 33 / 200)) * ((z - 33 / 200) + 137 / 200) :=
    mul_nonneg (by linarith [hz.2]) (by linarith [hz.1])
  have _hsq_id : (z - 33 / 200) ^ 2 =
      (137 / 200) ^ 2 - (137 / 200 - (z - 33 / 200)) * ((z - 33 / 200) + 137 / 200) := by
    ring
  have _hx_hi : fig4XFn z ≤ 104 / 100 := by linarith
  have hprod : 0 ≤ (fig4XFn z + 1 / 100) * (104 / 100 - fig4XFn z) :=
    mul_nonneg (by linarith) (by linarith)
  have hg_id : fig4G z =
      (fig4XFn z + 1 / 100) * (104 / 100 - fig4XFn z) - 104 / 10000 +
        288 / 1000 + (6 / 10) * z := by
    simp only [fig4G]
    ring
  linarith [hz.1]

private lemma fig4G_strictMonoOn_Iic : StrictMonoOn fig4G (Iic (-3 / 10 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic (-3 / 10 : ℝ)) fig4G_continuous.continuousOn
    fun z hz ↦ ?_
  have hz_le : z ≤ -3 / 10 := interior_subset hz
  rw [(hasDerivAt_fig4G z).deriv]
  have hpoly : (-2 * fig4XFn z + 103 / 100) * (4 * z - 66 / 100) + 6 / 10 =
      16 * (-3 / 10 - z) ^ 3 + (558 / 25) * (-3 / 10 - z) ^ 2 +
        (7763 / 1250) * (-3 / 10 - z) + 33801 / 125000 := by
    simp only [fig4XFn]
    ring
  rw [hpoly]
  have _ht : 0 ≤ -3 / 10 - z := by linarith
  positivity

private lemma fig4G_strictAntiOn_Ici : StrictAntiOn fig4G (Ici (85 / 100 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici (85 / 100 : ℝ)) fig4G_continuous.continuousOn
    fun z hz ↦ ?_
  have hz_ge : (85 / 100 : ℝ) ≤ z := interior_subset hz
  rw [(hasDerivAt_fig4G z).deriv]
  have hpoly : -((-2 * fig4XFn z + 103 / 100) * (4 * z - 66 / 100) + 6 / 10) =
      16 * (z - 85 / 100) ^ 3 + (822 / 25) * (z - 85 / 100) ^ 2 +
        (22943 / 1250) * (z - 85 / 100) + 210919 / 125000 := by
    simp only [fig4XFn]
    ring
  have _ht : 0 ≤ z - 85 / 100 := by linarith
  have hpos : 0 < -((-2 * fig4XFn z + 103 / 100) * (4 * z - 66 / 100) + 6 / 10) := by
    rw [hpoly]
    positivity
  linarith

/-- **Erratum witness for `fig4Params` equilibrium count (`Gumilev9.tex`, line 204)**:
for `fig4Params`, there exist exactly 10 pairwise distinct real equilibria, of which exactly 8
lie in the non-negative octant `[0, ∞)^3` (the six `x = 0` steady states, one positive root on
`y = z = 0`, and one positive root on `y = 0, z > 1`), plus two additional real equilibria with a
negative coordinate (one on `y = z = 0` with `x < 0` and one on `y = 0, z ∈ (-1, -3/10]` with
`x > 0`), refuting the literal claim that the system has only 8 real / 7 non-negative steady
states. -/
theorem fig4Params_ten_real_eight_nonneg_equilibria :
    ∃ f : Fin 10 → Fin 3 → ℝ,
      Function.Injective f ∧
      (∀ k : Fin 10, IsEquilibrium fig4Params (f k)) ∧
      (∀ k : Fin 8, ∀ j : Fin 3, 0 ≤ f ⟨k.1, by omega⟩ j) ∧
      (∀ k : Fin 10, 8 ≤ k.1 → ∃ j : Fin 3, f k j < 0) ∧
      (∀ u : Fin 3 → ℝ, IsEquilibrium fig4Params u → u ∈ Set.range f) := by
  have hg1 : 0 < fig4G 1 := by simp only [fig4G, fig4XFn]; norm_num
  have hg2 : fig4G 2 < 0 := by simp only [fig4G, fig4XFn]; norm_num
  have hgm03 : 0 < fig4G (-3 / 10) := by simp only [fig4G, fig4XFn]; norm_num
  have hgm1 : fig4G (-1) < 0 := by simp only [fig4G, fig4XFn]; norm_num
  obtain ⟨zPos, hzPos_mem, hzPos_root⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) fig4G_continuous.continuousOn
      ⟨hg2.le, hg1.le⟩
  have hzPos_gt : 1 < zPos := by
    rcases eq_or_lt_of_le hzPos_mem.1 with h | h
    · linarith [h ▸ hzPos_root]
    · exact h
  have hxPos_pos : 0 < fig4XFn zPos := by
    simp only [fig4XFn]
    have h1 : 0 < zPos - 22 / 100 := by linarith
    have h2 : 0 < zPos - 11 / 100 := by linarith
    positivity
  obtain ⟨zNeg, hzNeg_mem, hzNeg_root⟩ :=
    intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ -3 / 10) fig4G_continuous.continuousOn
      ⟨hgm1.le, hgm03.le⟩
  have hzNeg_lt : zNeg < 0 := by linarith [hzNeg_mem.2]
  have hxNeg_pos : 0 < fig4XFn zNeg := by
    simp only [fig4XFn]
    have h1 : zNeg - 22 / 100 < 0 := by linarith
    have h2 : zNeg - 11 / 100 < 0 := by linarith
    have hprod : 0 < (zNeg - 22 / 100) * (zNeg - 11 / 100) := mul_pos_of_neg_of_neg h1 h2
    linarith
  set x₁ : ℝ := (103 + Real.sqrt 22129) / 200
  set x₂ : ℝ := (103 - Real.sqrt 22129) / 200
  have hsq : Real.sqrt 22129 ^ 2 = 22129 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : (103 : ℝ) < Real.sqrt 22129 := by
    have hnonneg : (0 : ℝ) ≤ Real.sqrt 22129 := Real.sqrt_nonneg _
    nlinarith
  have hx₁_pos : 0 < x₁ := by simp only [x₁]; linarith
  have hx₂_neg : x₂ < 0 := by simp only [x₂]; linarith
  have hquad_eq : ∀ x : ℝ, x ^ 2 - (103 / 100) * x - 288 / 1000 = 0 →
      IsEquilibrium fig4Params ![x, 0, 0] := by
    intro x hq
    rw [isEquilibrium_iff_coords]
    simp only [threeVarField_apply, threeVarRate_zero, threeVarRate_one, threeVarRate_two,
      threeVarBracket_zero, threeVarBracket_one, threeVarBracket_two, fig4Params_α₁,
      fig4Params_α₂, fig4Params_y₀, fig4Params_z₀, fig4Params_β₁₂, fig4Params_β₁₃,
      fig4Params_β₂₁, fig4Params_β₂₃, fig4Params_β₃₁, fig4Params_β₃₂, fig4Params_γ₁,
      fig4Params_γ₂, fig4Params_γ₃, Matrix.cons_val]
    refine ⟨?_, by ring, by ring⟩
    have hbr : (1 - x) * (x - 3 / 100) + (-6) * (0 - 75 / 1000) +
        (6 / 10) * (0 - 22 / 100) = 0 := by linarith
    rw [hbr, mul_zero]
  have hcurve_eq : ∀ z : ℝ, fig4G z = 0 → IsEquilibrium fig4Params ![fig4XFn z, 0, z] := by
    intro z hgz
    rw [isEquilibrium_iff_coords]
    simp only [threeVarField_apply, threeVarRate_zero, threeVarRate_one, threeVarRate_two,
      threeVarBracket_zero, threeVarBracket_one, threeVarBracket_two, fig4Params_α₁,
      fig4Params_α₂, fig4Params_y₀, fig4Params_z₀, fig4Params_β₁₂, fig4Params_β₁₃,
      fig4Params_β₂₁, fig4Params_β₂₃, fig4Params_β₃₁, fig4Params_β₃₂, fig4Params_γ₁,
      fig4Params_γ₂, fig4Params_γ₃, Matrix.cons_val]
    refine ⟨?_, by ring, ?_⟩
    · have hbr : (1 - fig4XFn z) * (fig4XFn z - 3 / 100) + (-6) * (0 - 75 / 1000) +
          (6 / 10) * (z - 22 / 100) = fig4G z := by simp only [fig4G]; ring
      rw [hbr, hgz, mul_zero]
    · have hbr : (22 / 100 - z) * (z - 11 / 100) + (5 / 10) * fig4XFn z +
          0 * (0 - 75 / 1000) = 0 := by simp only [fig4XFn]; ring
      rw [hbr, mul_zero]
  refine ⟨fig4TenFamily x₁ x₂ (fig4XFn zPos) (fig4XFn zNeg) zPos zNeg,
    fig4TenFamily_injective hx₁_pos hx₂_neg hxPos_pos hzPos_gt hxNeg_pos hzNeg_lt,
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have hbase := fig4Params_equilibria
    interval_cases k
    · exact hbase.1
    · exact hbase.2.1
    · exact hbase.2.2.1
    · exact hbase.2.2.2.1
    · exact hbase.2.2.2.2.1
    · exact hbase.2.2.2.2.2
    · exact hquad_eq x₁ (by simp only [x₁]; nlinarith [hsq])
    · exact hcurve_eq zPos hzPos_root
    · exact hquad_eq x₂ (by simp only [x₂]; nlinarith [hsq])
    · exact hcurve_eq zNeg hzNeg_root
  · rintro ⟨k, hk⟩ j
    interval_cases k
    · fin_cases j <;> norm_num [fig4TenFamily]
    · fin_cases j <;> norm_num [fig4TenFamily]
    · fin_cases j <;> norm_num [fig4TenFamily]
    · fin_cases j <;> norm_num [fig4TenFamily]
    · fin_cases j <;> norm_num [fig4TenFamily]
    · fin_cases j <;> norm_num [fig4TenFamily]
    · fin_cases j
      · exact hx₁_pos.le
      · exact le_rfl
      · exact le_rfl
    · fin_cases j
      · exact hxPos_pos.le
      · exact le_rfl
      · exact zero_le_one.trans hzPos_gt.le
  · intro k hk8
    fin_cases k <;> simp at hk8
    · exact ⟨0, hx₂_neg⟩
    · exact ⟨2, hzNeg_lt⟩
  · intro u heq
    by_cases hx0 : u 0 = 0
    · have hclass := (isEquilibrium_x_zero_iff (by simp : 0 < fig4Params.γ₂)
        (by simp : 0 < fig4Params.γ₃) hx0).mp heq
      rcases hclass with hu | hu | ⟨y, z, -, -, hy, hz, hu⟩ | ⟨z, -, hb, hu⟩
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rw [hu]
        rfl
      · refine ⟨⟨1, by omega⟩, ?_⟩
        rw [hu]
        change (![0, 53 / 1000, 0] : Fin 3 → ℝ) = _
        ext i
        fin_cases i
        · rfl
        · simp; norm_num
        · rfl
      · rcases hz with rfl | rfl
        · refine ⟨⟨3, by omega⟩, ?_⟩
          rw [hu, hy]
          change (![0, 75 / 1000, 22 / 100] : Fin 3 → ℝ) = _
          ext i
          fin_cases i
          · rfl
          · simp
          · simp
        · refine ⟨⟨2, by omega⟩, ?_⟩
          rw [hu, hy]
          change (![0, 64 / 1000, 11 / 100] : Fin 3 → ℝ) = _
          ext i
          fin_cases i
          · rfl
          · simp; norm_num
          · simp
      · rw [fig4Params_z₀, fig4Params_α₂, fig4Params_β₃₂, zero_mul, sub_zero] at hb
        rcases mul_eq_zero.mp hb with hz22 | hz11
        · have hz_eq : z = 22 / 100 := by linarith
          refine ⟨⟨4, by omega⟩, ?_⟩
          rw [hu, hz_eq]
          rfl
        · have hz_eq : z = 11 / 100 := by linarith
          refine ⟨⟨5, by omega⟩, ?_⟩
          rw [hu, hz_eq]
          rfl
    · obtain ⟨hy, (⟨hz0, hq⟩ | ⟨-, hu0_eq, hg_eq⟩)⟩ := fig4Params_x_ne_zero_cases heq hx0
      · have hid : (200 * u 0 - 103 - Real.sqrt 22129) *
            (200 * u 0 - 103 + Real.sqrt 22129) =
            40000 * (u 0 ^ 2 - (103 / 100) * u 0 - 288 / 1000) +
              (22129 - Real.sqrt 22129 ^ 2) := by
          ring
        have hprod : (200 * u 0 - 103 - Real.sqrt 22129) *
            (200 * u 0 - 103 + Real.sqrt 22129) = 0 := by
          rw [hid, hq, hsq]
          norm_num
        rcases mul_eq_zero.mp hprod with hroot1 | hroot2
        · have hx_eq : u 0 = x₁ := by simp only [x₁]; linarith
          refine ⟨⟨6, by omega⟩, ?_⟩
          change (![x₁, 0, 0] : Fin 3 → ℝ) = u
          ext i
          fin_cases i
          · exact hx_eq.symm
          · exact hy.symm
          · exact hz0.symm
        · have hx_eq : u 0 = x₂ := by simp only [x₂]; linarith
          refine ⟨⟨8, by omega⟩, ?_⟩
          change (![x₂, 0, 0] : Fin 3 → ℝ) = u
          ext i
          fin_cases i
          · exact hx_eq.symm
          · exact hy.symm
          · exact hz0.symm
      · have hu0_fn : u 0 = fig4XFn (u 2) := hu0_eq
        have hg_root : fig4G (u 2) = 0 := by
          change -(fig4XFn (u 2)) ^ 2 + (103 / 100) * fig4XFn (u 2) +
            288 / 1000 + (6 / 10) * u 2 = 0
          rw [← hu0_fn]
          exact hg_eq
        rcases le_or_gt (u 2) (-3 / 10) with hz_le | hz_gt
        · have hz_eq : u 2 = zNeg :=
            fig4G_strictMonoOn_Iic.injOn hz_le hzNeg_mem.2 (hg_root.trans hzNeg_root.symm)
          refine ⟨⟨9, by omega⟩, ?_⟩
          change (![fig4XFn zNeg, 0, zNeg] : Fin 3 → ℝ) = u
          ext i
          fin_cases i
          · exact (hu0_fn.trans (congrArg fig4XFn hz_eq)).symm
          · exact hy.symm
          · exact hz_eq.symm
        · rcases le_or_gt (85 / 100) (u 2) with hz_ge | hz_lt
          · have hz_eq : u 2 = zPos :=
              fig4G_strictAntiOn_Ici.injOn hz_ge (le_trans (by norm_num) hzPos_mem.1)
                (hg_root.trans hzPos_root.symm)
            refine ⟨⟨7, by omega⟩, ?_⟩
            change (![fig4XFn zPos, 0, zPos] : Fin 3 → ℝ) = u
            ext i
            fin_cases i
            · exact (hu0_fn.trans (congrArg fig4XFn hz_eq)).symm
            · exact hy.symm
            · exact hz_eq.symm
          · exact False.elim ((fig4G_pos_on_Icc ⟨hz_gt.le, hz_lt.le⟩).ne' hg_root)

/-- For `fig5Params` (`z₀ = 0`), the steady states `(x₂, y₂, z₂) = (0, y₀ - β₂₃ z₀, 0)` and
`(x₄, y₄, z₄) = (0, y₀, z₀)` both coincide at `(0, 75/1000, 0)` (`Gumilev9.tex`, line 220),
while the third interior branch `(0, y₀ + β₂₃ (α₂ + β₂₃ β₃₂ - z₀), α₂ + β₂₃ β₃₂)` evaluates to
the equilibrium `(0, 86/1000, 11/100)` (coinciding with `(0, y₀, 0)` iff `α₂ + β₂₃ β₃₂ = 0`). -/
theorem fig5Params_equilibria :
    (![0, fig5Params.y₀ - fig5Params.β₂₃ * fig5Params.z₀, 0] : Fin 3 → ℝ) =
      ![0, 75 / 1000, 0] ∧
    (![0, fig5Params.y₀, fig5Params.z₀] : Fin 3 → ℝ) = ![0, 75 / 1000, 0] ∧
    IsEquilibrium fig5Params ![0, 75 / 1000, 0] ∧
    (![0, fig5Params.y₀ + fig5Params.β₂₃ * (fig5Params.α₂ + fig5Params.β₂₃ * fig5Params.β₃₂ -
      fig5Params.z₀), fig5Params.α₂ + fig5Params.β₂₃ * fig5Params.β₃₂] : Fin 3 → ℝ) =
      ![0, 86 / 1000, 11 / 100] ∧
    IsEquilibrium fig5Params ![0, 86 / 1000, 11 / 100] := by
  have h2 : (![0, fig5Params.y₀ - fig5Params.β₂₃ * fig5Params.z₀, 0] : Fin 3 → ℝ) =
      ![0, 75 / 1000, 0] := by
    ext i; fin_cases i <;> simp
  have h4 : (![0, fig5Params.y₀, fig5Params.z₀] : Fin 3 → ℝ) = ![0, 75 / 1000, 0] := by
    ext i; fin_cases i <;> simp
  have h3 : (![0, fig5Params.y₀ + fig5Params.β₂₃ * (fig5Params.α₂ +
      fig5Params.β₂₃ * fig5Params.β₃₂ - fig5Params.z₀),
      fig5Params.α₂ + fig5Params.β₂₃ * fig5Params.β₃₂] : Fin 3 → ℝ) =
      ![0, 86 / 1000, 11 / 100] := by
    ext i; fin_cases i <;> simp; norm_num
  refine ⟨h2, h4, ?_, h3, ?_⟩
  · rw [← h2]
    exact isEquilibrium_semiTrivialY fig5Params
  · refine (isEquilibrium_zero_pos_pos_explicit_iff (by simp) (by simp)
      (by norm_num) (by norm_num)).mpr ⟨?_, Or.inr ?_⟩
    · simp; norm_num
    · simp

/-- Exact verification of the steady states `(x₂, y₂, z₂) = (0, 12/100, 0)` and
`(x₄, y₄, z₄) = (0, 75/1000, 6/10)` for `fig6Params` (`Gumilev9.tex`, line 227). -/
theorem fig6Params_equilibria :
    (![0, fig6Params.y₀ - fig6Params.β₂₃ * fig6Params.z₀, 0] : Fin 3 → ℝ) = ![0, 12 / 100, 0] ∧
    IsEquilibrium fig6Params ![0, 12 / 100, 0] ∧
    (![0, fig6Params.y₀, fig6Params.z₀] : Fin 3 → ℝ) = ![0, 75 / 1000, 6 / 10] ∧
    IsEquilibrium fig6Params ![0, 75 / 1000, 6 / 10] := by
  have h2 : (![0, fig6Params.y₀ - fig6Params.β₂₃ * fig6Params.z₀, 0] : Fin 3 → ℝ) =
      ![0, 12 / 100, 0] := by
    ext i; fin_cases i <;> simp; norm_num
  have h4 : (![0, fig6Params.y₀, fig6Params.z₀] : Fin 3 → ℝ) = ![0, 75 / 1000, 6 / 10] := by
    ext i; fin_cases i <;> simp
  refine ⟨h2, ?_, h4, ?_⟩
  · rw [← h2]
    exact isEquilibrium_semiTrivialY fig6Params
  · refine (isEquilibrium_zero_pos_pos_explicit_iff (by simp) (by simp)
      (by norm_num) (by norm_num)).mpr ⟨?_, Or.inl ?_⟩
    · simp
    · simp

end BenchmarkEquilibria

/-! ### Equivalence between the logarithmic ODE (9) and positive solutions of (7) -/

section LogExpEquivalence

/-- `logVec` is left-inverse to `expVec` everywhere on `Fin 3 → ℝ`. -/
@[simp]
theorem logVec_expVec (v : Fin 3 → ℝ) : logVec (expVec v) = v := by
  ext i
  exact Real.log_exp (v i)

/-- `expVec` is left-inverse to `logVec` on strictly positive vectors `u : Fin 3 → ℝ`. -/
theorem expVec_logVec {u : Fin 3 → ℝ} (hu : ∀ i, 0 < u i) : expVec (logVec u) = u := by
  ext i
  exact Real.exp_log (hu i)

/-- Every coordinate of `expVec v` is strictly positive. -/
theorem expVec_pos (v : Fin 3 → ℝ) (i : Fin 3) : 0 < expVec v i :=
  Real.exp_pos (v i)

/-- Algebraic relation `threeVarField p (expVec v) i = expVec v i * logThreeVarField p v i`
linking equations (7) and (9) (`Gumilev9.tex`, lines 167–175 and 252–260). -/
theorem threeVarField_expVec (p : ThreeVarParams) (v : Fin 3 → ℝ) (i : Fin 3) :
    threeVarField p (expVec v) i = expVec v i * logThreeVarField p v i := by
  simp only [threeVarField_apply, logThreeVarField_apply]
  ring

/-- Congruence of `IsForwardSolution` under functions agreeing on `Ici 0`. -/
theorem IsForwardSolution.congr_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {x₀ : E} {x y : ℝ → E}
    (hx : IsForwardSolution f x₀ x) (hxy : EqOn x y (Ici 0)) :
    IsForwardSolution f x₀ y := by
  refine ⟨hx.continuousOn.congr (fun t ht ↦ (hxy ht).symm), ?_, fun t ht ↦ ?_⟩
  · rw [← hxy (by simp), hx.eval_zero]
  · have hderiv := (hx.hasDerivWithinAt ht).congr (fun s hs ↦ (hxy hs).symm) (hxy ht).symm
    rwa [hxy ht] at hderiv

/-- If `v` is a forward solution of the logarithmic ODE `logThreeVarField p` (`Gumilev9.tex`,
equation (9)) starting at `logVec u₀` with `u₀ > 0`, then `u t = expVec (v t)` is a strictly
positive forward solution of `threeVarField p` (`Gumilev9.tex`, equation (7)) starting at `u₀`. -/
theorem IsForwardSolution.expVec_of_log {p : ThreeVarParams} {u₀ : Fin 3 → ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) {v : ℝ → Fin 3 → ℝ}
    (hv : IsForwardSolution (logThreeVarField p) (logVec u₀) v) :
    IsForwardSolution (threeVarField p) u₀ (fun t ↦ expVec (v t)) := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_
    exact Real.continuous_exp.comp_continuousOn
      ((continuous_apply i).comp_continuousOn hv.continuousOn)
  · simp [hv.eval_zero, expVec_logVec hu₀]
  · refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    have hvi : HasDerivWithinAt (fun s ↦ v s i) (logThreeVarField p (v t) i) (Ici 0) t :=
      (hasDerivWithinAt_pi.mp (hv.hasDerivWithinAt ht)) i
    have hexp_d : HasDerivWithinAt (fun s ↦ expVec (v s) i)
        (Real.exp (v t i) * logThreeVarField p (v t) i) (Ici 0) t := hvi.exp
    have heq_f : Real.exp (v t i) * logThreeVarField p (v t) i =
        threeVarField p (expVec (v t)) i :=
      (threeVarField_expVec p (v t) i).symm
    rwa [heq_f] at hexp_d

/-- If `u` is a strictly positive forward solution on `[0, ∞)` of `threeVarField p`
(`Gumilev9.tex`, equation (7)) starting at `u₀`, then `v t = logVec (u t)` is a forward solution
of the logarithmic ODE `logThreeVarField p` (`Gumilev9.tex`, equation (9)) starting at
`logVec u₀`. -/
theorem IsForwardSolution.logVec_of_pos {p : ThreeVarParams} {u₀ : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} (hu : IsForwardSolution (threeVarField p) u₀ u)
    (hpos : ∀ t ∈ Ici (0 : ℝ), ∀ i, 0 < u t i) :
    IsForwardSolution (logThreeVarField p) (logVec u₀) (fun t ↦ logVec (u t)) := by
  refine ⟨?_, ?_, fun t ht ↦ ?_⟩
  · refine continuousOn_pi.mpr fun i ↦ ?_
    exact ((continuous_apply i).comp_continuousOn hu.continuousOn).log
      (fun s hs ↦ (hpos s hs i).ne')
  · simp [hu.eval_zero]
  · refine hasDerivWithinAt_pi.mpr fun i ↦ ?_
    have hui : HasDerivWithinAt (fun s ↦ u s i) (threeVarField p (u t) i) (Ici 0) t :=
      (hasDerivWithinAt_pi.mp (hu.hasDerivWithinAt ht)) i
    have hlog_d : HasDerivWithinAt (fun s ↦ logVec (u s) i)
        (threeVarField p (u t) i / u t i) (Ici 0) t :=
      hui.log (hpos t ht i).ne'
    have hne : u t i ≠ 0 := (hpos t ht i).ne'
    have hexp : expVec (logVec (u t)) = u t := expVec_logVec (hpos t ht)
    have heq_f : threeVarField p (u t) i / u t i = logThreeVarField p (logVec (u t)) i := by
      simp only [threeVarField_apply, logThreeVarField_apply, hexp]
      field_simp [hne]
    rwa [heq_f] at hlog_d

/-- Full equivalence between forward solutions `v` of `logThreeVarField p` starting at
`logVec u₀` (`Gumilev9.tex`, equation (9)) and forward solutions of `threeVarField p` of the
form `t ↦ expVec (v t)` starting at `u₀` (`Gumilev9.tex`, equation (7)) for `u₀ > 0`. -/
theorem isForwardSolution_logThreeVarField_iff {p : ThreeVarParams} {u₀ : Fin 3 → ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) (v : ℝ → Fin 3 → ℝ) :
    IsForwardSolution (logThreeVarField p) (logVec u₀) v ↔
      IsForwardSolution (threeVarField p) u₀ (fun t ↦ expVec (v t)) := by
  constructor
  · exact IsForwardSolution.expVec_of_log hu₀
  · intro hu
    have hlog := hu.logVec_of_pos (fun t _ i ↦ expVec_pos (v t) i)
    simpa [logVec_expVec] using hlog

/-- Full equivalence between strictly positive forward solutions `u` of `threeVarField p`
starting at `u₀` (`Gumilev9.tex`, equation (7)) and forward solutions `t ↦ logVec (u t)` of
`logThreeVarField p` starting at `logVec u₀` (`Gumilev9.tex`, equation (9)). -/
theorem isForwardSolution_threeVarField_pos_iff {p : ThreeVarParams} {u₀ : Fin 3 → ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) {u : ℝ → Fin 3 → ℝ}
    (hpos : ∀ t ∈ Ici (0 : ℝ), ∀ i, 0 < u t i) :
    IsForwardSolution (threeVarField p) u₀ u ↔
      IsForwardSolution (logThreeVarField p) (logVec u₀) (fun t ↦ logVec (u t)) := by
  constructor
  · exact fun hu ↦ hu.logVec_of_pos hpos
  · intro hv
    exact (hv.expVec_of_log hu₀).congr_of_eqOn (fun t ht ↦ expVec_logVec (hpos t ht))

/-- Forward uniqueness for `threeVarField p` implies that if `u` is any forward solution
starting at `u₀ > 0` and `v` is a forward solution of `logThreeVarField p` starting at
`logVec u₀`, then `u t = expVec (v t)` and `0 < u t i` for all `t ≥ 0` (`Gumilev9.tex`,
lines 241–242, 248–261). -/
theorem threeVarField_forward_pos_of_log_solution {p : ThreeVarParams} {u₀ : Fin 3 → ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) {u v : ℝ → Fin 3 → ℝ}
    (hu : IsForwardSolution (threeVarField p) u₀ u)
    (hv : IsForwardSolution (logThreeVarField p) (logVec u₀) v) :
    ∀ t ∈ Ici (0 : ℝ), u t = expVec (v t) ∧ ∀ i, 0 < u t i := by
  have hexp : IsForwardSolution (threeVarField p) u₀ (fun t ↦ expVec (v t)) :=
    hv.expVec_of_log hu₀
  intro t ht
  have heq : u t = expVec (v t) := by
    refine threeVarField_unique_on_Icc p (hu.continuousOn.mono Icc_subset_Ici_self) ?_
      (hexp.continuousOn.mono Icc_subset_Ici_self) ?_ (hu.eval_zero.trans hexp.eval_zero.symm)
      ⟨ht, le_rfl⟩
    · intro s hs
      exact (hu.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1)
    · intro s hs
      exact (hexp.hasDerivWithinAt hs.1).mono (Ici_subset_Ici.mpr hs.1)
  exact ⟨heq, fun i ↦ heq ▸ expVec_pos (v t) i⟩

end LogExpEquivalence

end Papers.arxiv_2201_12873

end
