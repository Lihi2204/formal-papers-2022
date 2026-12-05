module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Omenyi, Aloysius Ezaka, Henry O.
   Adagba, Gerald Ozoigbo, Kafayat Elebute, "A sensitivity analysis of a gonorrhoea dynamics and
   control model", arXiv:2209.15419 (v1), https://arxiv.org/abs/2209.15419. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15419.Defs
public import PaperLib.Analysis.ODE.AutonomousFlow

import PaperLib.Analysis.ODE.LyapunovComparison
import Papers.arxiv_2209_15419.EquilibriaAndNGM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Gonorrhoea Transmission and Control Model: Positivity, Invariance, and Well-Posedness

Forward invariance of the nonnegative orthant, strict positivity of compartments, total-population
carrying-capacity bounds, positive invariance of the biologically feasible region, global forward
existence and uniqueness, exact passive-immune trajectories, waning-rate comparisons, and global
convergence to the disease-free equilibrium at vanishing direct contact rate
(`arXiv:2209.15419v1`).

## Main declarations

* `Papers.arxiv_2209_15419.IsNonnegContactParams`: parameter admissibility predicate relaxing
  `0 < θ` to `0 ≤ θ`.
* `Papers.arxiv_2209_15419.controlledField_inward`,
  `Papers.arxiv_2209_15419.contDiff_controlledField`,
  `Papers.arxiv_2209_15419.exists_lipschitzOnWith_boxCube_controlledField`: inward-pointing
  boundary condition on `ODE.nonnegOrthant (Fin 6)`, smoothness, and local Lipschitz bounds on
  hypercubes.
* `Papers.arxiv_2209_15419.nonnegOrthant_invariant_Icc`,
  `Papers.arxiv_2209_15419.nonnegOrthant_invariant_Ici`,
  `Papers.arxiv_2209_15419.pos_of_pos_initial_Ici`,
  `Papers.arxiv_2209_15419.pos_immune_and_susceptible_of_pos_time`: non-negativity and strict
  positivity of forward trajectories.
* `Papers.arxiv_2209_15419.totalPop_le_exp_bound`,
  `Papers.arxiv_2209_15419.feasibleRegion_invariant`,
  `Papers.arxiv_2209_15419.existsUnique_globalForward_nonnegOrthant`,
  `Papers.arxiv_2209_15419.existsUnique_globalForward_feasibleRegion`,
  `Papers.arxiv_2209_15419.existsUnique_globalForward_uncontrolled_feasibleRegion`,
  `Papers.arxiv_2209_15419.table1State_div_globalForward`: exponential carrying-capacity bound,
  positive invariance of `feasibleRegion p`, global forward well-posedness, and concrete Table 1
  instantiation.
* `Papers.arxiv_2209_15419.immune_eq_explicit`,
  `Papers.arxiv_2209_15419.tendsto_immune_atTop`,
  `Papers.arxiv_2209_15419.immune_strictAnti_of_dfeImmune_lt`,
  `Papers.arxiv_2209_15419.immune_lt_of_waning_lt`,
  `Papers.arxiv_2209_15419.tendsto_dfe_of_contact_zero`,
  `Papers.arxiv_2209_15419.subthresholdDFEParams_const_sol_nonneg_not_all_pos`,
  `Papers.arxiv_2209_15419.exists_table1_feasible_sol_totalPop_not_tendsto_capacity`: closed-form
  passive-immune trajectory, waning-rate comparison, global convergence to
  `diseaseFreeEquilibrium p` when `θ = 0`, and boundary / carrying-capacity counterexamples.

## Source correspondence

* Section 3 (Lemma `\label{T1}`): `nonnegOrthant_invariant_Icc`, `nonnegOrthant_invariant_Ici`,
  `pos_of_pos_initial_Ici`, `pos_immune_and_susceptible_of_pos_time`,
  `subthresholdDFEParams_const_sol_nonneg_not_all_pos`.
* Section 3 (Proposition `\label{T2}`): `totalPop_le_exp_bound`, `feasibleRegion_invariant`,
  `existsUnique_globalForward_nonnegOrthant`, `existsUnique_globalForward_feasibleRegion`,
  `existsUnique_globalForward_uncontrolled_feasibleRegion`,
  `exists_table1_feasible_sol_totalPop_not_tendsto_capacity`.
* Section 3 (Figures 1–2 and Figure 5): `immune_eq_explicit`, `tendsto_immune_atTop`,
  `immune_strictAnti_of_dfeImmune_lt`, `immune_lt_of_waning_lt`, `tendsto_dfe_of_contact_zero`.

## Formalization Notes

* In Lemma `\label{T1}`, solutions starting in `ODE.nonnegOrthant (Fin 6)` remain non-negative
  (`≥ 0`), while strict positivity (`> 0`) for `t > 0` holds for `Q` when `f > 0`, for `S` when
  `f < 1 ∨ Q(0) > 0 ∨ S(0) > 0`, and for all six compartments when all initial coordinates are
  strictly positive; boundary solutions starting at `diseaseFreeEquilibrium subthresholdDFEParams`
  keep `L = I = R = T = 0` (`subthresholdDFEParams_const_sol_nonneg_not_all_pos`).
* In Proposition `\label{T2}`, when `γ > 0`, feasible trajectories with `0 < totalPop (x t) ≤ σ / μ`
  need not converge to `σ / μ` (for instance, the constant trajectory at the positive endemic
  equilibrium of `table1Params` satisfies `totalPop (x t) < table1Params.σ / table1Params.μ` for
  all `t ≥ 0`, `exists_table1_feasible_sol_totalPop_not_tendsto_capacity`).
-/

@[expose] public section

open Filter Finset Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2209_15419

/-! ### 1. Non-Negative Contact Parameter Regime -/

section NonnegContactParams

/-- Admissible epidemiological parameter regime allowing vanishing direct contact rate `θ = 0`
(`0 ≤ θ`), encompassing both `IsBiologicalParams p` and the contact-free limit `θ = 0`. -/
def IsNonnegContactParams (p : GonorrhoeaParams) : Prop :=
  0 < p.σ ∧ 0 < p.υ ∧ 0 < p.μ ∧ 0 ≤ p.θ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.α ∧
    0 < p.β ∧ 0 < p.ω ∧ 0 < p.δ ∧ 0 ≤ p.f ∧ p.f ≤ 1 ∧ 0 ≤ p.k₁ ∧ 0 ≤ p.k₂ ∧ p.k₂ ≤ 1

/-- Defining equality for `IsNonnegContactParams`. -/
theorem isNonnegContactParams_def (p : GonorrhoeaParams) :
    IsNonnegContactParams p =
      (0 < p.σ ∧ 0 < p.υ ∧ 0 < p.μ ∧ 0 ≤ p.θ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.α ∧
        0 < p.β ∧ 0 < p.ω ∧ 0 < p.δ ∧ 0 ≤ p.f ∧ p.f ≤ 1 ∧ 0 ≤ p.k₁ ∧ 0 ≤ p.k₂ ∧ p.k₂ ≤ 1) :=
  rfl

/-- Characterization of `IsNonnegContactParams`. -/
@[grind =]
theorem isNonnegContactParams_iff (p : GonorrhoeaParams) :
    IsNonnegContactParams p ↔
      0 < p.σ ∧ 0 < p.υ ∧ 0 < p.μ ∧ 0 ≤ p.θ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.α ∧
        0 < p.β ∧ 0 < p.ω ∧ 0 < p.δ ∧ 0 ≤ p.f ∧ p.f ≤ 1 ∧ 0 ≤ p.k₁ ∧ 0 ≤ p.k₂ ∧ p.k₂ ≤ 1 :=
  Iff.rfl

/-- Every `IsBiologicalParams` configuration satisfies `IsNonnegContactParams`. -/
theorem IsBiologicalParams.nonnegContact {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    IsNonnegContactParams p := by
  rw [isBiologicalParams_iff] at hp
  rw [isNonnegContactParams_iff]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.le, hp.2.2.2.2⟩

/-- Removing control measures preserves `IsNonnegContactParams`. -/
theorem withoutControl_isNonnegContactParams {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) :
    IsNonnegContactParams (withoutControl p) := by
  rw [isNonnegContactParams_iff] at hp ⊢
  simp only [withoutControl_σ, withoutControl_υ, withoutControl_μ, withoutControl_θ,
    withoutControl_η, withoutControl_γ, withoutControl_α, withoutControl_β, withoutControl_ω,
    withoutControl_δ, withoutControl_f, withoutControl_k₁, withoutControl_k₂]
  exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, le_rfl, le_rfl, zero_le_one⟩

private theorem nnc_σ {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.σ := hp.1

private theorem nnc_υ {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.υ := hp.2.1

private theorem nnc_μ {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.μ := hp.2.2.1

private theorem nnc_θ {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 ≤ p.θ :=
  hp.2.2.2.1

private theorem nnc_η {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.η :=
  hp.2.2.2.2.1

private theorem nnc_γ {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.γ :=
  hp.2.2.2.2.2.1

private theorem nnc_α {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.α :=
  hp.2.2.2.2.2.2.1

private theorem nnc_β {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.β :=
  hp.2.2.2.2.2.2.2.1

private theorem nnc_ω {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.ω :=
  hp.2.2.2.2.2.2.2.2.1

private theorem nnc_δ {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 < p.δ :=
  hp.2.2.2.2.2.2.2.2.2.1

private theorem nnc_f0 {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 ≤ p.f :=
  hp.2.2.2.2.2.2.2.2.2.2.1

private theorem nnc_f1 {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : p.f ≤ 1 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.1

private theorem nnc_k₁ {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 ≤ p.k₁ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem nnc_k₂0 {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : 0 ≤ p.k₂ :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem nnc_k₂1 {p : GonorrhoeaParams} (hp : IsNonnegContactParams p) : p.k₂ ≤ 1 :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end NonnegContactParams

/-! ### 2. Inward-Pointing Boundary Condition and Regularity of `controlledField` -/

section VectorFieldRegularity

/-- On the boundary faces of `ODE.nonnegOrthant (Fin 6)`, `controlledField p` points inward
(`y ∈ ODE.nonnegOrthant (Fin 6)`, `y i = 0 → 0 ≤ controlledField p y i`) whenever
`IsNonnegContactParams p`. -/
theorem controlledField_inward {p : GonorrhoeaParams} (hp : IsNonnegContactParams p)
    {y : EuclideanSpace ℝ (Fin 6)} (hy : y ∈ ODE.nonnegOrthant (Fin 6))
    {i : Fin 6} (hyi : y i = 0) :
    0 ≤ controlledField p y i := by
  have hσ := nnc_σ hp
  have hυ := nnc_υ hp
  have hθ := nnc_θ hp
  have hη := nnc_η hp
  have hα := nnc_α hp
  have hβ := nnc_β hp
  have hω := nnc_ω hp
  have hδ := nnc_δ hp
  have hf0 := nnc_f0 hp
  have h1f : 0 ≤ 1 - p.f := sub_nonneg.mpr (nnc_f1 hp)
  have hk₁ := nnc_k₁ hp
  have hk₂ := nnc_k₂0 hp
  have h1k₂ : 0 ≤ 1 - p.k₂ := sub_nonneg.mpr (nnc_k₂1 hp)
  have hy0 : 0 ≤ y 0 := hy 0
  have hy1 : 0 ≤ y 1 := hy 1
  have hy2 : 0 ≤ y 2 := hy 2
  have hy3 : 0 ≤ y 3 := hy 3
  have hy4 : 0 ≤ y 4 := hy 4
  have hy5 : 0 ≤ y 5 := hy 5
  fin_cases i
  · change 0 ≤ controlledField p y 0
    have hy0' : y 0 = 0 := hyi
    rw [controlledField_zero, hy0']
    simp only [mul_zero, sub_zero]
    positivity
  · change 0 ≤ controlledField p y 1
    have hy1' : y 1 = 0 := hyi
    rw [controlledField_one, hy1']
    simp only [mul_zero, zero_mul, sub_zero]
    positivity
  · change 0 ≤ controlledField p y 2
    have hy2' : y 2 = 0 := hyi
    rw [controlledField_two, hy2']
    simp only [mul_zero, sub_zero]
    positivity
  · change 0 ≤ controlledField p y 3
    have hy3' : y 3 = 0 := hyi
    rw [controlledField_three, hy3']
    simp only [mul_zero, sub_zero]
    positivity
  · change 0 ≤ controlledField p y 4
    have hy4' : y 4 = 0 := hyi
    rw [controlledField_four, hy4']
    simp only [mul_zero, sub_zero]
    positivity
  · change 0 ≤ controlledField p y 5
    have hy5' : y 5 = 0 := hyi
    rw [controlledField_five, hy5']
    simp only [mul_zero, sub_zero]
    positivity

/-- The vector field `controlledField p` is `C^∞` (`ContDiff ℝ ⊤`) on
`EuclideanSpace ℝ (Fin 6)`. -/
theorem contDiff_controlledField (p : GonorrhoeaParams) :
    ContDiff ℝ ⊤ (controlledField p) := by
  have hproj (j : Fin 6) : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦ y j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hcoord : ∀ i : Fin 6,
      ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦ controlledField p y i) := by
    intro i
    fin_cases i
    · change ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦ p.f * p.σ - (p.υ + p.μ) * y 0)
      exact contDiff_const.sub (contDiff_const.mul (hproj 0))
    · change ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦
        p.υ * y 0 + (1 - p.f) * p.σ - p.θ * y 1 * (1 - p.k₂) + p.δ * y 4 - p.μ * y 1 -
          p.θ * y 1 * y 3)
      exact (((((contDiff_const.mul (hproj 0)).add contDiff_const).sub
        ((contDiff_const.mul (hproj 1)).mul contDiff_const)).add
        (contDiff_const.mul (hproj 4))).sub (contDiff_const.mul (hproj 1))).sub
        ((contDiff_const.mul (hproj 1)).mul (hproj 3))
    · change ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦
        p.θ * y 1 * y 3 - (p.β + p.μ + p.η * (1 + p.k₁)) * y 2)
      exact ((contDiff_const.mul (hproj 1)).mul (hproj 3)).sub
        (contDiff_const.mul (hproj 2))
    · change ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦
        p.β * y 2 + p.θ * y 1 * (1 - p.k₂) - (p.μ + p.γ + p.α * (1 + p.k₂)) * y 3)
      exact ((contDiff_const.mul (hproj 2)).add
        ((contDiff_const.mul (hproj 1)).mul contDiff_const)).sub
        (contDiff_const.mul (hproj 3))
    · change ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦ p.ω * y 5 - (p.μ + p.δ) * y 4)
      exact (contDiff_const.mul (hproj 5)).sub (contDiff_const.mul (hproj 4))
    · change ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 6) ↦
        p.η * (1 + p.k₁) * y 2 + p.α * (1 + p.k₂) * y 3 - (p.μ + p.ω) * y 5)
      exact ((contDiff_const.mul (hproj 2)).add (contDiff_const.mul (hproj 3))).sub
        (contDiff_const.mul (hproj 5))
  have heq : controlledField p =
      (EuclideanSpace.equiv (Fin 6) ℝ).symm ∘ (fun y i ↦ controlledField p y i) := by
    ext y i
    rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcoord)

private lemma abs_coord_sub_le_norm (z : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le z i

private lemma abs_mul_sub_mul_le_boxCube {R : ℝ} (hR : 0 ≤ R)
    {x y : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ ODE.boxCube (Fin 6) (-R) R)
    (hy : y ∈ ODE.boxCube (Fin 6) (-R) R) (i j : Fin 6) :
    |x i * x j - y i * y j| ≤ 2 * R * ‖x - y‖ := by
  have hxj : |x j| ≤ R := abs_le.mpr (hx j)
  have hyi : |y i| ≤ R := abs_le.mpr (hy i)
  have hxi_sub : |x i - y i| ≤ ‖x - y‖ := abs_coord_sub_le_norm (x - y) i
  have hxj_sub : |x j - y j| ≤ ‖x - y‖ := abs_coord_sub_le_norm (x - y) j
  have hid : x i * x j - y i * y j = (x i - y i) * x j + y i * (x j - y j) := by ring
  rw [hid]
  calc |(x i - y i) * x j + y i * (x j - y j)|
      ≤ |(x i - y i) * x j| + |y i * (x j - y j)| := abs_add_le _ _
    _ = |x i - y i| * |x j| + |y i| * |x j - y j| := by rw [abs_mul, abs_mul]
    _ ≤ ‖x - y‖ * R + R * ‖x - y‖ :=
        add_le_add (mul_le_mul hxi_sub hxj (abs_nonneg _) (norm_nonneg _))
          (mul_le_mul hyi hxj_sub (abs_nonneg _) hR)
    _ = 2 * R * ‖x - y‖ := by ring

/-- On any symmetric hypercube `ODE.boxCube (Fin 6) (-R) R` (`R ≥ 0`), `controlledField p` is
globally Lipschitz. -/
theorem exists_lipschitzOnWith_boxCube_controlledField (p : GonorrhoeaParams)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzOnWith L (controlledField p) (ODE.boxCube (Fin 6) (-R) R) := by
  let C : ℝ :=
    |p.υ + p.μ| + |p.υ| + |p.θ * (1 - p.k₂)| + |p.δ| + |p.μ| + 2 * |p.θ| * R +
      |p.β + p.μ + p.η * (1 + p.k₁)| + |p.β| + |p.μ + p.γ + p.α * (1 + p.k₂)| +
      |p.ω| + |p.μ + p.δ| + |p.η * (1 + p.k₁)| + |p.α * (1 + p.k₂)| + |p.μ + p.ω|
  have ha0 : 0 ≤ |p.υ + p.μ| := abs_nonneg _
  have ha1 : 0 ≤ |p.υ| := abs_nonneg _
  have ha2 : 0 ≤ |p.θ * (1 - p.k₂)| := abs_nonneg _
  have ha3 : 0 ≤ |p.δ| := abs_nonneg _
  have ha4 : 0 ≤ |p.μ| := abs_nonneg _
  have ha5 : 0 ≤ 2 * |p.θ| * R := by positivity
  have ha6 : 0 ≤ |p.β + p.μ + p.η * (1 + p.k₁)| := abs_nonneg _
  have ha7 : 0 ≤ |p.β| := abs_nonneg _
  have ha8 : 0 ≤ |p.μ + p.γ + p.α * (1 + p.k₂)| := abs_nonneg _
  have ha9 : 0 ≤ |p.ω| := abs_nonneg _
  have ha10 : 0 ≤ |p.μ + p.δ| := abs_nonneg _
  have ha11 : 0 ≤ |p.η * (1 + p.k₁)| := abs_nonneg _
  have ha12 : 0 ≤ |p.α * (1 + p.k₂)| := abs_nonneg _
  have ha13 : 0 ≤ |p.μ + p.ω| := abs_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let L : ℝ≥0 := ⟨3 * C, by positivity⟩
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hcoord : ∀ i : Fin 6, |controlledField p x i - controlledField p y i| ≤ C * ‖x - y‖ := by
    intro i
    have hd0 : |x 0 - y 0| ≤ ‖x - y‖ := abs_coord_sub_le_norm (x - y) 0
    have hd1 : |x 1 - y 1| ≤ ‖x - y‖ := abs_coord_sub_le_norm (x - y) 1
    have hd2 : |x 2 - y 2| ≤ ‖x - y‖ := abs_coord_sub_le_norm (x - y) 2
    have hd3 : |x 3 - y 3| ≤ ‖x - y‖ := abs_coord_sub_le_norm (x - y) 3
    have hd4 : |x 4 - y 4| ≤ ‖x - y‖ := abs_coord_sub_le_norm (x - y) 4
    have hd5 : |x 5 - y 5| ≤ ‖x - y‖ := abs_coord_sub_le_norm (x - y) 5
    have hq13 : |x 1 * x 3 - y 1 * y 3| ≤ 2 * R * ‖x - y‖ :=
      abs_mul_sub_mul_le_boxCube hR hx hy 1 3
    have hq_mul : |p.θ| * |x 1 * x 3 - y 1 * y 3| ≤ (2 * |p.θ| * R) * ‖x - y‖ := by
      calc |p.θ| * |x 1 * x 3 - y 1 * y 3|
          ≤ |p.θ| * (2 * R * ‖x - y‖) := mul_le_mul_of_nonneg_left hq13 (abs_nonneg _)
        _ = (2 * |p.θ| * R) * ‖x - y‖ := by ring
    have hnorm : 0 ≤ ‖x - y‖ := norm_nonneg _
    fin_cases i <;> simp only [Fin.reduceFinMk]
    · rw [controlledField_zero, controlledField_zero]
      have hid : (p.f * p.σ - (p.υ + p.μ) * x 0) - (p.f * p.σ - (p.υ + p.μ) * y 0) =
          -(p.υ + p.μ) * (x 0 - y 0) := by ring
      rw [hid, abs_mul, abs_neg]
      have h1 : |p.υ + p.μ| * |x 0 - y 0| ≤ |p.υ + p.μ| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd0 ha0
      have hsum : |p.υ + p.μ| ≤ C := by
        dsimp [C]
        linarith only [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13]
      exact h1.trans (mul_le_mul_of_nonneg_right hsum hnorm)
    · rw [controlledField_one, controlledField_one]
      have hid : (p.υ * x 0 + (1 - p.f) * p.σ - p.θ * x 1 * (1 - p.k₂) + p.δ * x 4 - p.μ * x 1 -
          p.θ * x 1 * x 3) - (p.υ * y 0 + (1 - p.f) * p.σ - p.θ * y 1 * (1 - p.k₂) + p.δ * y 4 -
          p.μ * y 1 - p.θ * y 1 * y 3) =
          p.υ * (x 0 - y 0) - p.θ * (1 - p.k₂) * (x 1 - y 1) + p.δ * (x 4 - y 4) -
            p.μ * (x 1 - y 1) - p.θ * (x 1 * x 3 - y 1 * y 3) := by ring
      rw [hid]
      have htri : |p.υ * (x 0 - y 0) - p.θ * (1 - p.k₂) * (x 1 - y 1) + p.δ * (x 4 - y 4) -
          p.μ * (x 1 - y 1) - p.θ * (x 1 * x 3 - y 1 * y 3)| ≤
          |p.υ| * |x 0 - y 0| + |p.θ * (1 - p.k₂)| * |x 1 - y 1| + |p.δ| * |x 4 - y 4| +
            |p.μ| * |x 1 - y 1| + |p.θ| * |x 1 * x 3 - y 1 * y 3| := by
        simp only [← abs_mul]
        calc |p.υ * (x 0 - y 0) - p.θ * (1 - p.k₂) * (x 1 - y 1) + p.δ * (x 4 - y 4) -
              p.μ * (x 1 - y 1) - p.θ * (x 1 * x 3 - y 1 * y 3)|
            ≤ |p.υ * (x 0 - y 0) - p.θ * (1 - p.k₂) * (x 1 - y 1) + p.δ * (x 4 - y 4) -
                p.μ * (x 1 - y 1)| + |p.θ * (x 1 * x 3 - y 1 * y 3)| := abs_sub _ _
          _ ≤ (|p.υ * (x 0 - y 0) - p.θ * (1 - p.k₂) * (x 1 - y 1) + p.δ * (x 4 - y 4)| +
                |p.μ * (x 1 - y 1)|) + |p.θ * (x 1 * x 3 - y 1 * y 3)| :=
              add_le_add (abs_sub _ _) le_rfl
          _ ≤ ((|p.υ * (x 0 - y 0) - p.θ * (1 - p.k₂) * (x 1 - y 1)| + |p.δ * (x 4 - y 4)|) +
                |p.μ * (x 1 - y 1)|) + |p.θ * (x 1 * x 3 - y 1 * y 3)| :=
              add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
          _ ≤ (((|p.υ * (x 0 - y 0)| + |p.θ * (1 - p.k₂) * (x 1 - y 1)|) + |p.δ * (x 4 - y 4)|) +
                |p.μ * (x 1 - y 1)|) + |p.θ * (x 1 * x 3 - y 1 * y 3)| :=
              add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
      have h1 : |p.υ| * |x 0 - y 0| ≤ |p.υ| * ‖x - y‖ := mul_le_mul_of_nonneg_left hd0 ha1
      have h2 : |p.θ * (1 - p.k₂)| * |x 1 - y 1| ≤ |p.θ * (1 - p.k₂)| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd1 ha2
      have h3 : |p.δ| * |x 4 - y 4| ≤ |p.δ| * ‖x - y‖ := mul_le_mul_of_nonneg_left hd4 ha3
      have h4 : |p.μ| * |x 1 - y 1| ≤ |p.μ| * ‖x - y‖ := mul_le_mul_of_nonneg_left hd1 ha4
      have hsum : |p.υ| + |p.θ * (1 - p.k₂)| + |p.δ| + |p.μ| + 2 * |p.θ| * R ≤ C := by
        dsimp [C]
        linarith only [ha0, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13]
      calc |p.υ * (x 0 - y 0) - p.θ * (1 - p.k₂) * (x 1 - y 1) + p.δ * (x 4 - y 4) -
              p.μ * (x 1 - y 1) - p.θ * (x 1 * x 3 - y 1 * y 3)|
          ≤ |p.υ| * ‖x - y‖ + |p.θ * (1 - p.k₂)| * ‖x - y‖ + |p.δ| * ‖x - y‖ +
              |p.μ| * ‖x - y‖ + (2 * |p.θ| * R) * ‖x - y‖ := by
            linarith only [htri, h1, h2, h3, h4, hq_mul]
        _ = (|p.υ| + |p.θ * (1 - p.k₂)| + |p.δ| + |p.μ| + 2 * |p.θ| * R) * ‖x - y‖ := by ring
        _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right hsum hnorm
    · rw [controlledField_two, controlledField_two]
      have hid : (p.θ * x 1 * x 3 - (p.β + p.μ + p.η * (1 + p.k₁)) * x 2) -
          (p.θ * y 1 * y 3 - (p.β + p.μ + p.η * (1 + p.k₁)) * y 2) =
          p.θ * (x 1 * x 3 - y 1 * y 3) - (p.β + p.μ + p.η * (1 + p.k₁)) * (x 2 - y 2) := by ring
      rw [hid]
      have htri : |p.θ * (x 1 * x 3 - y 1 * y 3) - (p.β + p.μ + p.η * (1 + p.k₁)) * (x 2 - y 2)| ≤
          |p.θ| * |x 1 * x 3 - y 1 * y 3| + |p.β + p.μ + p.η * (1 + p.k₁)| * |x 2 - y 2| := by
        simpa only [← abs_mul] using
          abs_sub (p.θ * (x 1 * x 3 - y 1 * y 3)) ((p.β + p.μ + p.η * (1 + p.k₁)) * (x 2 - y 2))
      have h1 : |p.β + p.μ + p.η * (1 + p.k₁)| * |x 2 - y 2| ≤
          |p.β + p.μ + p.η * (1 + p.k₁)| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd2 ha6
      have hsum : 2 * |p.θ| * R + |p.β + p.μ + p.η * (1 + p.k₁)| ≤ C := by
        dsimp [C]
        linarith only [ha0, ha1, ha2, ha3, ha4, ha7, ha8, ha9, ha10, ha11, ha12, ha13]
      calc |p.θ * (x 1 * x 3 - y 1 * y 3) - (p.β + p.μ + p.η * (1 + p.k₁)) * (x 2 - y 2)|
          ≤ (2 * |p.θ| * R) * ‖x - y‖ + |p.β + p.μ + p.η * (1 + p.k₁)| * ‖x - y‖ := by
              linarith only [htri, hq_mul, h1]
        _ = (2 * |p.θ| * R + |p.β + p.μ + p.η * (1 + p.k₁)|) * ‖x - y‖ := by ring
        _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right hsum hnorm
    · rw [controlledField_three, controlledField_three]
      have hid : (p.β * x 2 + p.θ * x 1 * (1 - p.k₂) - (p.μ + p.γ + p.α * (1 + p.k₂)) * x 3) -
          (p.β * y 2 + p.θ * y 1 * (1 - p.k₂) - (p.μ + p.γ + p.α * (1 + p.k₂)) * y 3) =
          p.β * (x 2 - y 2) + p.θ * (1 - p.k₂) * (x 1 - y 1) -
            (p.μ + p.γ + p.α * (1 + p.k₂)) * (x 3 - y 3) := by ring
      rw [hid]
      have htri : |p.β * (x 2 - y 2) + p.θ * (1 - p.k₂) * (x 1 - y 1) -
          (p.μ + p.γ + p.α * (1 + p.k₂)) * (x 3 - y 3)| ≤
          |p.β| * |x 2 - y 2| + |p.θ * (1 - p.k₂)| * |x 1 - y 1| +
            |p.μ + p.γ + p.α * (1 + p.k₂)| * |x 3 - y 3| := by
        simp only [← abs_mul]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h1 : |p.β| * |x 2 - y 2| ≤ |p.β| * ‖x - y‖ := mul_le_mul_of_nonneg_left hd2 ha7
      have h2 : |p.θ * (1 - p.k₂)| * |x 1 - y 1| ≤ |p.θ * (1 - p.k₂)| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd1 ha2
      have h3 : |p.μ + p.γ + p.α * (1 + p.k₂)| * |x 3 - y 3| ≤
          |p.μ + p.γ + p.α * (1 + p.k₂)| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd3 ha8
      have hsum : |p.β| + |p.θ * (1 - p.k₂)| + |p.μ + p.γ + p.α * (1 + p.k₂)| ≤ C := by
        dsimp [C]
        linarith only [ha0, ha1, ha3, ha4, ha5, ha6, ha9, ha10, ha11, ha12, ha13]
      calc |p.β * (x 2 - y 2) + p.θ * (1 - p.k₂) * (x 1 - y 1) -
              (p.μ + p.γ + p.α * (1 + p.k₂)) * (x 3 - y 3)|
          ≤ |p.β| * ‖x - y‖ + |p.θ * (1 - p.k₂)| * ‖x - y‖ +
              |p.μ + p.γ + p.α * (1 + p.k₂)| * ‖x - y‖ := by linarith only [htri, h1, h2, h3]
        _ = (|p.β| + |p.θ * (1 - p.k₂)| + |p.μ + p.γ + p.α * (1 + p.k₂)|) * ‖x - y‖ := by ring
        _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right hsum hnorm
    · rw [controlledField_four, controlledField_four]
      have hid : (p.ω * x 5 - (p.μ + p.δ) * x 4) - (p.ω * y 5 - (p.μ + p.δ) * y 4) =
          p.ω * (x 5 - y 5) - (p.μ + p.δ) * (x 4 - y 4) := by ring
      rw [hid]
      have htri : |p.ω * (x 5 - y 5) - (p.μ + p.δ) * (x 4 - y 4)| ≤
          |p.ω| * |x 5 - y 5| + |p.μ + p.δ| * |x 4 - y 4| := by
        simpa only [← abs_mul] using abs_sub (p.ω * (x 5 - y 5)) ((p.μ + p.δ) * (x 4 - y 4))
      have h1 : |p.ω| * |x 5 - y 5| ≤ |p.ω| * ‖x - y‖ := mul_le_mul_of_nonneg_left hd5 ha9
      have h2 : |p.μ + p.δ| * |x 4 - y 4| ≤ |p.μ + p.δ| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd4 ha10
      have hsum : |p.ω| + |p.μ + p.δ| ≤ C := by
        dsimp [C]
        linarith only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha11, ha12, ha13]
      calc |p.ω * (x 5 - y 5) - (p.μ + p.δ) * (x 4 - y 4)|
          ≤ |p.ω| * ‖x - y‖ + |p.μ + p.δ| * ‖x - y‖ := by linarith only [htri, h1, h2]
        _ = (|p.ω| + |p.μ + p.δ|) * ‖x - y‖ := by ring
        _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right hsum hnorm
    · rw [controlledField_five, controlledField_five]
      have hid : (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3 - (p.μ + p.ω) * x 5) -
          (p.η * (1 + p.k₁) * y 2 + p.α * (1 + p.k₂) * y 3 - (p.μ + p.ω) * y 5) =
          p.η * (1 + p.k₁) * (x 2 - y 2) + p.α * (1 + p.k₂) * (x 3 - y 3) -
            (p.μ + p.ω) * (x 5 - y 5) := by ring
      rw [hid]
      have htri : |p.η * (1 + p.k₁) * (x 2 - y 2) + p.α * (1 + p.k₂) * (x 3 - y 3) -
          (p.μ + p.ω) * (x 5 - y 5)| ≤
          |p.η * (1 + p.k₁)| * |x 2 - y 2| + |p.α * (1 + p.k₂)| * |x 3 - y 3| +
            |p.μ + p.ω| * |x 5 - y 5| := by
        simp only [← abs_mul]
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h1 : |p.η * (1 + p.k₁)| * |x 2 - y 2| ≤ |p.η * (1 + p.k₁)| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd2 ha11
      have h2 : |p.α * (1 + p.k₂)| * |x 3 - y 3| ≤ |p.α * (1 + p.k₂)| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd3 ha12
      have h3 : |p.μ + p.ω| * |x 5 - y 5| ≤ |p.μ + p.ω| * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left hd5 ha13
      have hsum : |p.η * (1 + p.k₁)| + |p.α * (1 + p.k₂)| + |p.μ + p.ω| ≤ C := by
        dsimp [C]
        linarith only [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10]
      calc |p.η * (1 + p.k₁) * (x 2 - y 2) + p.α * (1 + p.k₂) * (x 3 - y 3) -
              (p.μ + p.ω) * (x 5 - y 5)|
          ≤ |p.η * (1 + p.k₁)| * ‖x - y‖ + |p.α * (1 + p.k₂)| * ‖x - y‖ +
              |p.μ + p.ω| * ‖x - y‖ := by linarith only [htri, h1, h2, h3]
        _ = (|p.η * (1 + p.k₁)| + |p.α * (1 + p.k₂)| + |p.μ + p.ω|) * ‖x - y‖ := by ring
        _ ≤ C * ‖x - y‖ := mul_le_mul_of_nonneg_right hsum hnorm
  rw [← abs_of_nonneg (norm_nonneg (controlledField p x - controlledField p y)),
    ← abs_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ)) (norm_nonneg (x - y))),
    ← sq_le_sq]
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin 6, (controlledField p x i - controlledField p y i) ^ 2
      ≤ ∑ _ : Fin 6, (C * ‖x - y‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ sq_le_sq' (abs_le.mp (hcoord i)).1 (abs_le.mp (hcoord i)).2
    _ = 6 * (C * ‖x - y‖) ^ 2 := by simp
    _ ≤ ((L : ℝ) * ‖x - y‖) ^ 2 := by
        have hL_coe : (L : ℝ) = 3 * C := rfl
        rw [hL_coe]
        nlinarith [sq_nonneg (C * ‖x - y‖)]

end VectorFieldRegularity

/-! ### 3. Non-Negativity and Strict Positivity of Solutions (Lemma 3.1) -/

section PositivityAndOrthantInvariance

/-- **Lemma 3.1 (Non-negativity on compact intervals)**: under `IsNonnegContactParams p`, any
continuous solution on `Icc a b` starting in `ODE.nonnegOrthant (Fin 6)` remains in
`ODE.nonnegOrthant (Fin 6)` throughout `Icc a b`. -/
theorem nonnegOrthant_invariant_Icc {p : GonorrhoeaParams} {a b : ℝ}
    (hp : IsNonnegContactParams p) {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (controlledField p (x t)) t)
    (hxa : x a ∈ ODE.nonnegOrthant (Fin 6)) :
    ∀ t ∈ Icc a b, x t ∈ ODE.nonnegOrthant (Fin 6) := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hx_cont).isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin 6))
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right R₀ 0
  have hR_neg : -R ≤ R := by linarith
  have hx_box : ∀ t ∈ Icc a b, x t ∈ ODE.boxCube (Fin 6) (-R) R := fun t ht i ↦ by
    have hnorm : ‖x t‖ ≤ R :=
      (mem_closedBall_zero_iff.mp (hR₀ (mem_image_of_mem x ht))).trans (le_max_left R₀ 0)
    exact abs_le.mp ((abs_coord_sub_le_norm (x t) i).trans hnorm)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_boxCube_controlledField p hR
  let vClamp : ℝ → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun _ y ↦ controlledField p (ODE.clampCube hR_neg y)
  have hx_deriv' : ∀ t ∈ Ioo a b, HasDerivAt x (vClamp t (x t)) t := fun t ht ↦ by
    dsimp only [vClamp]
    rw [ODE.clampCube_eq_self hR_neg (hx_box t (Ioo_subset_Icc_self ht))]
    exact hx_deriv t ht
  have hv_lip : ∀ t ∈ Ioo a b, ∀ y z, ‖vClamp t y - vClamp t z‖ ≤ L * ‖y - z‖ := fun _ _ y z ↦ by
    dsimp only [vClamp]
    have h1 := hL.norm_sub_le (ODE.clampCube_mem_boxCube hR_neg y)
      (ODE.clampCube_mem_boxCube hR_neg z)
    have h2 : ‖ODE.clampCube hR_neg y - ODE.clampCube hR_neg z‖ ≤ ‖y - z‖ := by
      simpa only [NNReal.coe_one, one_mul] using
        (ODE.lipschitzWith_one_clampCube hR_neg).norm_sub_le y z
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  have hv_inward : ∀ t ∈ Ioo a b, ∀ y ∈ ODE.nonnegOrthant (Fin 6), ∀ i,
      y i = 0 → 0 ≤ vClamp t y i := fun _ _ y hy i hyi ↦ by
    dsimp only [vClamp]
    have hy_clamp : ODE.clampCube hR_neg y ∈ ODE.nonnegOrthant (Fin 6) := fun j ↦ by
      rw [ODE.clampCube_apply]
      rcases le_total (y j) R with hjR | hjR
      · rw [Set.projIcc_of_mem hR_neg ⟨by linarith [hy j], hjR⟩]
        exact hy j
      · rw [Set.projIcc_of_right_le hR_neg hjR]
        exact hR
    have hy_clamp_i : ODE.clampCube hR_neg y i = 0 := by
      rw [ODE.clampCube_apply, hyi, Set.projIcc_of_mem hR_neg ⟨by linarith, hR⟩]
    exact controlledField_inward hp hy_clamp hy_clamp_i
  exact ODE.mem_nonnegOrthant_of_inward hx_cont hx_deriv' hxa hv_lip hv_inward

/-- **Lemma 3.1 (Non-negativity on `[0, ∞)`)**: under `IsNonnegContactParams p`, every forward
solution on `Ici 0` starting in `ODE.nonnegOrthant (Fin 6)` stays in `ODE.nonnegOrthant (Fin 6)`
for all `t ≥ 0`. -/
theorem nonnegOrthant_invariant_Ici {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 6)) :
    ∀ t ∈ Ici (0 : ℝ), x t ∈ ODE.nonnegOrthant (Fin 6) := by
  intro t ht
  have hx_cont0 : ContinuousOn x (Ici 0) := fun s hs ↦ (hx s hs).continuousWithinAt
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
  exact nonnegOrthant_invariant_Icc hp (hx_cont0.mono hsub)
    (fun s hs ↦ (hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
    hx0 t ⟨ht, le_rfl⟩

private lemma hasDerivAt_coord {x : ℝ → EuclideanSpace ℝ (Fin 6)} {v : EuclideanSpace ℝ (Fin 6)}
    {t : ℝ} (hx : HasDerivAt x v t) (i : Fin 6) :
    HasDerivAt (fun s ↦ x s i) (v i) t := by
  change HasDerivAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
    (EuclideanSpace.proj (𝕜 := ℝ) i v) t
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hx

private lemma pos_of_hasDerivAt_ge_neg_mul {y y' : ℝ → ℝ} {t r : ℝ} (ht : 0 ≤ t)
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt y (y' s) s)
    (hy0 : 0 < y 0) (hineq : ∀ s ∈ Ioo 0 t, -r * y s ≤ y' s) :
    0 < y t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hy0
  · let g : ℝ → ℝ := fun s ↦ Real.exp (r * s) * y s
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hy_cont
    have hg_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt g
        (Real.exp (r * s) * (r * y s + y' s)) (interior (Icc 0 t)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (Real.exp (r * s) * r) s := by
        simpa using ((hasDerivAt_id' s).const_mul r).exp
      have hmul := hexp.mul (hy_deriv s hs)
      exact (hmul.congr_deriv (by ring)).hasDerivWithinAt
    have hmono : MonotoneOn g (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hg_cont hg_deriv fun s hs ↦ by
        rw [interior_Icc] at hs
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hineq s hs])
    have hle : g 0 ≤ g t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hg0 : g 0 = y 0 := by simp [g]
    rw [hg0] at hle
    exact pos_of_mul_pos_right (hy0.trans_le hle) (Real.exp_pos (r * t)).le

private lemma pos_of_hasDerivAt_gt_neg_mul {y y' : ℝ → ℝ} {t r : ℝ} (ht : 0 < t)
    (hy_cont : ContinuousOn y (Icc 0 t)) (hy_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt y (y' s) s)
    (hy0 : 0 ≤ y 0) (hineq : ∀ s ∈ Ioo 0 t, -r * y s < y' s) :
    0 < y t := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (r * s) * y s
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hy_cont
  have hg_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt g
      (Real.exp (r * s) * (r * y s + y' s)) (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (Real.exp (r * s) * r) s := by
      simpa using ((hasDerivAt_id' s).const_mul r).exp
    have hmul := hexp.mul (hy_deriv s hs)
    exact (hmul.congr_deriv (by ring)).hasDerivWithinAt
  have hmono : StrictMonoOn g (Icc 0 t) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t) hg_cont hg_deriv fun s hs ↦ by
      rw [interior_Icc] at hs
      exact mul_pos (Real.exp_pos _) (by linarith [hineq s hs])
  have hlt : g 0 < g t := hmono ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht
  have hg0 : g 0 = y 0 := by simp [g]
  rw [hg0] at hlt
  exact pos_of_mul_pos_right (hy0.trans_lt hlt) (Real.exp_pos (r * t)).le

/-- **Lemma 3.1 (Strict positivity from strictly positive initial state)**: under
`IsNonnegContactParams p`, if every compartment is strictly positive at `t = 0`, then every
compartment remains strictly positive for all `t ≥ 0`. -/
theorem pos_of_pos_initial_Ici {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t)
    (hx0 : ∀ i : Fin 6, 0 < x 0 i) :
    ∀ t ≥ 0, ∀ i : Fin 6, 0 < x t i := by
  have hx_nn : ∀ s ∈ Ici (0 : ℝ), x s ∈ ODE.nonnegOrthant (Fin 6) :=
    nonnegOrthant_invariant_Ici hp hx (fun i ↦ (hx0 i).le)
  have hx_cont0 : ContinuousOn x (Ici 0) := fun s hs ↦ (hx s hs).continuousWithinAt
  intro t ht i
  have hx_cont : ContinuousOn x (Icc 0 t) := hx_cont0.mono Icc_subset_Ici_self
  have hcoord_cont (j : Fin 6) : ContinuousOn (fun s ↦ x s j) (Icc 0 t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hx_cont
  have hcoord_deriv (j : Fin 6) :
      ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ x u j) (controlledField p (x s) j) s := fun s hs ↦
    hasDerivAt_coord ((hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) j
  have hσ := nnc_σ hp
  have hυ := nnc_υ hp
  have hθ := nnc_θ hp
  have hδ := nnc_δ hp
  have hβ := nnc_β hp
  have hω := nnc_ω hp
  have hη := nnc_η hp
  have hα := nnc_α hp
  have hf0 := nnc_f0 hp
  have h1f : 0 ≤ 1 - p.f := sub_nonneg.mpr (nnc_f1 hp)
  have hk₁ := nnc_k₁ hp
  have hk₂ := nnc_k₂0 hp
  have h1k₂ : 0 ≤ 1 - p.k₂ := sub_nonneg.mpr (nnc_k₂1 hp)
  fin_cases i
  · refine pos_of_hasDerivAt_ge_neg_mul ht (hcoord_cont 0) (hcoord_deriv 0) (hx0 0)
      (r := p.υ + p.μ) fun s _ ↦ ?_
    rw [controlledField_zero]
    nlinarith [mul_nonneg hf0 hσ.le]
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcoord_cont 3)
    refine pos_of_hasDerivAt_ge_neg_mul ht (hcoord_cont 1) (hcoord_deriv 1) (hx0 1)
      (r := p.θ * (1 - p.k₂) + p.μ + p.θ * M) fun s hs ↦ ?_
    have hs_nn := hx_nn s hs.1.le
    have hx3_le : x s 3 ≤ M :=
      (le_abs_self (x s 3)).trans (by simpa [Real.norm_eq_abs] using hM s (Ioo_subset_Icc_self hs))
    rw [controlledField_one]
    have h0 : 0 ≤ p.υ * x s 0 := mul_nonneg hυ.le (hs_nn 0)
    have h1 : 0 ≤ (1 - p.f) * p.σ := mul_nonneg h1f hσ.le
    have h4 : 0 ≤ p.δ * x s 4 := mul_nonneg hδ.le (hs_nn 4)
    have h3 : 0 ≤ p.θ * (M - x s 3) * x s 1 :=
      mul_nonneg (mul_nonneg hθ (sub_nonneg.mpr hx3_le)) (hs_nn 1)
    linarith
  · refine pos_of_hasDerivAt_ge_neg_mul ht (hcoord_cont 2) (hcoord_deriv 2) (hx0 2)
      (r := p.β + p.μ + p.η * (1 + p.k₁)) fun s hs ↦ ?_
    have hs_nn := hx_nn s hs.1.le
    rw [controlledField_two]
    have h13 : 0 ≤ p.θ * x s 1 * x s 3 := mul_nonneg (mul_nonneg hθ (hs_nn 1)) (hs_nn 3)
    linarith
  · refine pos_of_hasDerivAt_ge_neg_mul ht (hcoord_cont 3) (hcoord_deriv 3) (hx0 3)
      (r := p.μ + p.γ + p.α * (1 + p.k₂)) fun s hs ↦ ?_
    have hs_nn := hx_nn s hs.1.le
    rw [controlledField_three]
    have h2 : 0 ≤ p.β * x s 2 := mul_nonneg hβ.le (hs_nn 2)
    have h1 : 0 ≤ p.θ * x s 1 * (1 - p.k₂) := mul_nonneg (mul_nonneg hθ (hs_nn 1)) h1k₂
    linarith
  · refine pos_of_hasDerivAt_ge_neg_mul ht (hcoord_cont 4) (hcoord_deriv 4) (hx0 4)
      (r := p.μ + p.δ) fun s hs ↦ ?_
    have hs_nn := hx_nn s hs.1.le
    rw [controlledField_four]
    have h5 : 0 ≤ p.ω * x s 5 := mul_nonneg hω.le (hs_nn 5)
    linarith
  · refine pos_of_hasDerivAt_ge_neg_mul ht (hcoord_cont 5) (hcoord_deriv 5) (hx0 5)
      (r := p.μ + p.ω) fun s hs ↦ ?_
    have hs_nn := hx_nn s hs.1.le
    rw [controlledField_five]
    have h2 : 0 ≤ p.η * (1 + p.k₁) * x s 2 :=
      mul_nonneg (mul_nonneg hη.le (by linarith)) (hs_nn 2)
    have h3 : 0 ≤ p.α * (1 + p.k₂) * x s 3 :=
      mul_nonneg (mul_nonneg hα.le (by linarith)) (hs_nn 3)
    linarith

/-- **Lemma 3.1 (Strict positivity of `Q(t)` and `S(t)` for `t > 0`)**: under
`IsNonnegContactParams p` and `x 0 ∈ ODE.nonnegOrthant (Fin 6)`:
1. if `0 < p.f`, then `0 < x t 0` for all `t > 0`;
2. if additionally `p.f < 1 ∨ 0 < x 0 0 ∨ 0 < x 0 1`, then `0 < x t 1` for all `t > 0`. -/
theorem pos_immune_and_susceptible_of_pos_time {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 6)) (hf : 0 < p.f) :
    (∀ t > 0, 0 < x t 0) ∧
      ((p.f < 1 ∨ 0 < x 0 0 ∨ 0 < x 0 1) → ∀ t > 0, 0 < x t 1) := by
  have hx_nn : ∀ s ∈ Ici (0 : ℝ), x s ∈ ODE.nonnegOrthant (Fin 6) :=
    nonnegOrthant_invariant_Ici hp hx hx0
  have hx_cont0 : ContinuousOn x (Ici 0) := fun s hs ↦ (hx s hs).continuousWithinAt
  have hQ_pos : ∀ t > 0, 0 < x t 0 := by
    intro t ht
    have hx_cont : ContinuousOn x (Icc 0 t) := hx_cont0.mono Icc_subset_Ici_self
    have h0_cont : ContinuousOn (fun s ↦ x s 0) (Icc 0 t) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hx_cont
    have h0_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ x u 0) (controlledField p (x s) 0) s :=
      fun s hs ↦ hasDerivAt_coord ((hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) 0
    refine pos_of_hasDerivAt_gt_neg_mul ht h0_cont h0_deriv (hx0 0)
      (r := p.υ + p.μ) fun s _ ↦ ?_
    rw [controlledField_zero]
    have hfσ : 0 < p.f * p.σ := mul_pos hf (nnc_σ hp)
    linarith
  refine ⟨hQ_pos, fun _ t ht ↦ ?_⟩
  have hx_cont : ContinuousOn x (Icc 0 t) := hx_cont0.mono Icc_subset_Ici_self
  have h1_cont : ContinuousOn (fun s ↦ x s 1) (Icc 0 t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp_continuousOn hx_cont
  have h3_cont : ContinuousOn (fun s ↦ x s 3) (Icc 0 t) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp_continuousOn hx_cont
  have h1_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u ↦ x u 1) (controlledField p (x s) 1) s :=
    fun s hs ↦ hasDerivAt_coord ((hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn h3_cont
  refine pos_of_hasDerivAt_gt_neg_mul ht h1_cont h1_deriv (hx0 1)
    (r := p.θ * (1 - p.k₂) + p.μ + p.θ * M) fun s hs ↦ ?_
  have hs_nn := hx_nn s hs.1.le
  have hx3_le : x s 3 ≤ M :=
    (le_abs_self (x s 3)).trans (by simpa [Real.norm_eq_abs] using hM s (Ioo_subset_Icc_self hs))
  rw [controlledField_one]
  have h0_pos : 0 < p.υ * x s 0 := mul_pos (nnc_υ hp) (hQ_pos s hs.1)
  have h1_nn : 0 ≤ (1 - p.f) * p.σ := mul_nonneg (sub_nonneg.mpr (nnc_f1 hp)) (nnc_σ hp).le
  have h4_nn : 0 ≤ p.δ * x s 4 := mul_nonneg (nnc_δ hp).le (hs_nn 4)
  have h3_nn : 0 ≤ p.θ * (M - x s 3) * x s 1 :=
    mul_nonneg (mul_nonneg (nnc_θ hp) (sub_nonneg.mpr hx3_le)) (hs_nn 1)
  linarith

end PositivityAndOrthantInvariance

/-! ### 4. Carrying-Capacity Bound, Feasible Region Invariance, and Global Well-Posedness -/

section FeasibleRegionAndGlobalWellPosedness

private lemma hasDerivWithinAt_totalPop {p : GonorrhoeaParams}
    {x : ℝ → EuclideanSpace ℝ (Fin 6)} {s : ℝ}
    (hx : HasDerivWithinAt x (controlledField p (x s)) (Ici 0) s) :
    HasDerivWithinAt (fun r ↦ totalPop (x r)) (totalPop (controlledField p (x s))) (Ici 0) s := by
  have hsum : HasDerivWithinAt (fun r ↦ ∑ i : Fin 6, x r i)
      (∑ i : Fin 6, controlledField p (x s) i) (Ici 0) s :=
    HasDerivWithinAt.fun_sum fun i _ ↦ by
      change HasDerivWithinAt (EuclideanSpace.proj i ∘ x)
        (EuclideanSpace.proj i (controlledField p (x s))) (Ici 0) s
      exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt s hx
  simpa only [totalPop_def] using hsum

/-- **Proposition 3.2 (Exponential carrying-capacity upper bound)**: under `IsNonnegContactParams p`
and `x 0 ∈ ODE.nonnegOrthant (Fin 6)`, any forward solution `x` on `Ici 0` satisfies
`totalPop (x t) ≤ p.σ / p.μ - ((p.σ - p.μ * totalPop (x 0)) / p.μ) * Real.exp (-p.μ * t)`
for all `t ≥ 0`. -/
theorem totalPop_le_exp_bound {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t)
    (hx0 : x 0 ∈ ODE.nonnegOrthant (Fin 6)) {t : ℝ} (ht : 0 ≤ t) :
    totalPop (x t) ≤
      p.σ / p.μ - ((p.σ - p.μ * totalPop (x 0)) / p.μ) * Real.exp (-p.μ * t) := by
  have hμ := nnc_μ hp
  have hγ := nnc_γ hp
  have hx_nn := nonnegOrthant_invariant_Ici hp hx hx0
  have hN_cont : ContinuousOn (fun s ↦ totalPop (x s)) (Ici 0) :=
    continuous_totalPop.comp_continuousOn fun s hs ↦ (hx s hs).continuousWithinAt
  have hN_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ totalPop (x r)) (totalPop (controlledField p (x s))) (Ici s) s :=
    fun s hs ↦ (hasDerivWithinAt_totalPop (hx s hs)).mono (Ici_subset_Ici.mpr hs)
  have hN_ineq : ∀ s ∈ Ici (0 : ℝ),
      totalPop (controlledField p (x s)) ≤ -p.μ * totalPop (x s) + p.σ := fun s hs ↦ by
    rw [totalPop_controlledField]
    have hγx : 0 ≤ p.γ * x s 3 := mul_nonneg hγ.le (hx_nn s hs 3)
    linarith
  have hbound := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hμ hN_cont hN_deriv hN_ineq ht
  have halg : totalPop (x 0) * Real.exp (-p.μ * t) + (p.σ / p.μ) * (1 - Real.exp (-p.μ * t)) =
      p.σ / p.μ - ((p.σ - p.μ * totalPop (x 0)) / p.μ) * Real.exp (-p.μ * t) := by
    field_simp [hμ.ne']
    ring
  exact halg ▸ hbound

/-- **Proposition 3.2 (Positive invariance of `feasibleRegion p`)**: under
`IsNonnegContactParams p`, any forward solution `x` on `Ici 0` starting in `feasibleRegion p`
remains in `feasibleRegion p` for all `t ≥ 0`. -/
theorem feasibleRegion_invariant {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t)
    (hx0 : x 0 ∈ feasibleRegion p) :
    ∀ t ≥ 0, x t ∈ feasibleRegion p := by
  rw [mem_feasibleRegion_iff] at hx0
  intro t ht
  rw [mem_feasibleRegion_iff]
  refine ⟨nonnegOrthant_invariant_Ici hp hx hx0.1 t ht, ?_⟩
  have hbound := totalPop_le_exp_bound hp hx hx0.1 ht
  have hμ := nnc_μ hp
  have hnum : 0 ≤ p.σ - p.μ * totalPop (x 0) := by
    have hmul : p.μ * totalPop (x 0) ≤ p.σ := (le_div_iff₀' hμ).mp hx0.2
    linarith
  have hrem : 0 ≤ ((p.σ - p.μ * totalPop (x 0)) / p.μ) * Real.exp (-p.μ * t) :=
    mul_nonneg (div_nonneg hnum hμ.le) (Real.exp_pos _).le
  linarith

/-- **Global forward existence and uniqueness on `ODE.nonnegOrthant (Fin 6)`**: under
`IsNonnegContactParams p`, every initial state `x₀ ∈ ODE.nonnegOrthant (Fin 6)` admits a unique
global forward solution `x` on `Ici 0` staying in `ODE.nonnegOrthant (Fin 6)`. -/
theorem existsUnique_globalForward_nonnegOrthant {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 6)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6),
      x 0 = x₀ ∧
      (∀ t ≥ 0, x t ∈ ODE.nonnegOrthant (Fin 6) ∧
        HasDerivAt x (controlledField p (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 6), y 0 = x₀ →
        (∀ t ≥ 0, HasDerivWithinAt y (controlledField p (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  have hμ := nnc_μ hp
  have hpγ := nnc_γ hp
  let M : ℝ := max (totalPop x₀) (p.σ / p.μ)
  let K : Set (EuclideanSpace ℝ (Fin 6)) := Metric.closedBall 0 M
  have hv_c1 : ContDiffOn ℝ 1 (controlledField p) univ :=
    (contDiff_controlledField p).contDiffOn.of_le le_top
  have htrap : ∀ (T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 6)), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ (univ : Set (EuclideanSpace ℝ (Fin 6))) ∧
        HasDerivWithinAt γ (controlledField p (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := by
    intro T γ _ hγ0 hγ
    have hγ_cont : ContinuousOn γ (Ico 0 T) :=
      fun s hs ↦ (hγ s hs).2.continuousWithinAt.mono Ico_subset_Ici_self
    have hγ_nn : ∀ t ∈ Ico 0 T, γ t ∈ ODE.nonnegOrthant (Fin 6) := fun t ht ↦ by
      have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      exact nonnegOrthant_invariant_Icc hp (hγ_cont.mono hsub)
        (fun s hs ↦ (hγ s (hsub (Ioo_subset_Icc_self hs))).2.hasDerivAt (Ici_mem_nhds hs.1))
        (hγ0.symm ▸ hx₀) t ⟨ht.1, le_rfl⟩
    have hN_cont : ContinuousOn (fun s ↦ totalPop (γ s)) (Ico 0 T) :=
      continuous_totalPop.comp_continuousOn hγ_cont
    have hN_deriv : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt (fun r ↦ totalPop (γ r)) (totalPop (controlledField p (γ s))) (Ici s) s :=
      fun s hs ↦ (hasDerivWithinAt_totalPop (hγ s hs).2).mono (Ici_subset_Ici.mpr hs.1)
    have hN_ineq : ∀ s ∈ Ico 0 T,
        totalPop (controlledField p (γ s)) ≤ -p.μ * totalPop (γ s) + p.σ := fun s hs ↦ by
      rw [totalPop_controlledField]
      have hγx : 0 ≤ p.γ * γ s 3 := mul_nonneg hpγ.le (hγ_nn s hs 3)
      linarith
    intro t ht
    have hN_le : totalPop (γ t) ≤ M := by
      have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico_zero hμ hN_cont hN_deriv hN_ineq ht
      rw [hγ0] at haff
      have he_nonneg : 0 ≤ Real.exp (-p.μ * t) := (Real.exp_pos _).le
      have he_le_one : Real.exp (-p.μ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have h1 : totalPop x₀ * Real.exp (-p.μ * t) ≤ M * Real.exp (-p.μ * t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) he_nonneg
      have h2 : (p.σ / p.μ) * (1 - Real.exp (-p.μ * t)) ≤ M * (1 - Real.exp (-p.μ * t)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr he_le_one)
      linarith
    have htot_nn : 0 ≤ totalPop (γ t) := Finset.sum_nonneg fun i _ ↦ hγ_nn t ht i
    have hnorm : ‖γ t‖ ≤ totalPop (γ t) :=
      ODE.norm_le_of_mem_massSimplex htot_nn ⟨hγ_nn t ht, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hnorm.trans hN_le)
  obtain ⟨x, hx0_eq, hx_sol, huniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ hv_c1 (mem_univ x₀)
      (isCompact_closedBall 0 M) (subset_univ _) htrap
  have hx_nn : ∀ t ∈ Ici (0 : ℝ), x t ∈ ODE.nonnegOrthant (Fin 6) :=
    nonnegOrthant_invariant_Ici hp (fun t ht ↦ (hx_sol t ht).2.2.hasDerivWithinAt)
      (hx0_eq.symm ▸ hx₀)
  refine ⟨x, hx0_eq, fun t ht ↦ ⟨hx_nn t ht, (hx_sol t ht).2.2⟩, fun y hy0 hy ↦ ?_⟩
  exact huniq y hy0 fun t ht ↦ ⟨mem_univ _, hy t ht⟩

/-- **Global forward existence and uniqueness on `feasibleRegion p`**: under
`IsNonnegContactParams p`, every initial state `x₀ ∈ feasibleRegion p` admits a unique global
forward solution `x` on `Ici 0` remaining in `feasibleRegion p` for all `t ≥ 0`. -/
theorem existsUnique_globalForward_feasibleRegion {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : x₀ ∈ feasibleRegion p) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6),
      x 0 = x₀ ∧
      (∀ t ≥ 0, x t ∈ feasibleRegion p ∧
        HasDerivAt x (controlledField p (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 6), y 0 = x₀ →
        (∀ t ≥ 0, HasDerivWithinAt y (controlledField p (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  obtain ⟨x, hx0_eq, hx_sol, huniq⟩ :=
    existsUnique_globalForward_nonnegOrthant hp (feasibleRegion_subset_nonnegOrthant p hx₀)
  have hx_feas : ∀ t ≥ 0, x t ∈ feasibleRegion p :=
    feasibleRegion_invariant hp (fun t ht ↦ (hx_sol t ht).2.hasDerivWithinAt)
      (hx0_eq.symm ▸ hx₀)
  exact ⟨x, hx0_eq, fun t ht ↦ ⟨hx_feas t ht, (hx_sol t ht).2⟩, huniq⟩

/-- **Global forward existence and uniqueness for the uncontrolled model**: under
`IsNonnegContactParams p`, every initial state `x₀ ∈ feasibleRegion p` admits a unique global
forward solution `x` of `uncontrolledField p` on `Ici 0` remaining in `feasibleRegion p`. -/
theorem existsUnique_globalForward_uncontrolled_feasibleRegion {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) {x₀ : EuclideanSpace ℝ (Fin 6)}
    (hx₀ : x₀ ∈ feasibleRegion p) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6),
      x 0 = x₀ ∧
      (∀ t ≥ 0, x t ∈ feasibleRegion p ∧
        HasDerivAt x (uncontrolledField p (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 6), y 0 = x₀ →
        (∀ t ≥ 0, HasDerivWithinAt y (uncontrolledField p (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  have hx₀' : x₀ ∈ feasibleRegion (withoutControl p) := by
    rw [mem_feasibleRegion_iff] at hx₀ ⊢
    simpa only [withoutControl_σ, withoutControl_μ] using hx₀
  obtain ⟨x, hx0_eq, hx_sol, huniq⟩ :=
    existsUnique_globalForward_feasibleRegion (withoutControl_isNonnegContactParams hp) hx₀'
  rw [← uncontrolledField_eq_controlledField p] at hx_sol huniq
  refine ⟨x, hx0_eq, fun t ht ↦ ⟨?_, (hx_sol t ht).2⟩, huniq⟩
  have hmem := (hx_sol t ht).1
  rw [mem_feasibleRegion_iff] at hmem ⊢
  simpa only [withoutControl_σ, withoutControl_μ] using hmem

private theorem table1_σ : table1Params.σ = 2 / 5 := rfl

private theorem table1_μ : table1Params.μ = 1 / 5 := rfl

private theorem table1State_zero : table1State 0 = 1000 := rfl

private theorem table1State_one : table1State 1 = 2000 := rfl

private theorem table1State_two : table1State 2 = 1000 := rfl

private theorem table1State_three : table1State 3 = 500 := rfl

private theorem table1State_four : table1State 4 = 500 := rfl

private theorem table1State_five : table1State 5 = 1000 := rfl

/-- Concrete global forward well-posedness witness on the baseline Table 1 parameter configuration
with initial state `(1 / 3000 : ℝ) • table1State ∈ feasibleRegion table1Params`. -/
theorem table1State_div_globalForward :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6),
      x 0 = (1 / 3000 : ℝ) • table1State ∧
      (∀ t ≥ 0, x t ∈ feasibleRegion table1Params ∧
        HasDerivAt x (controlledField table1Params (x t)) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 6), y 0 = (1 / 3000 : ℝ) • table1State →
        (∀ t ≥ 0, HasDerivWithinAt y (controlledField table1Params (y t)) (Ici 0) t) →
        EqOn y x (Ici 0) := by
  have hx₀ : (1 / 3000 : ℝ) • table1State ∈ feasibleRegion table1Params := by
    rw [mem_feasibleRegion_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp only [Fin.reduceFinMk]
      · rw [table1State_zero]; norm_num
      · rw [table1State_one]; norm_num
      · rw [table1State_two]; norm_num
      · rw [table1State_three]; norm_num
      · rw [table1State_four]; norm_num
      · rw [table1State_five]; norm_num
    · rw [totalPop_eq_add]
      simp only [PiLp.smul_apply, smul_eq_mul, table1State_zero, table1State_one,
        table1State_two, table1State_three, table1State_four, table1State_five,
        table1_σ, table1_μ]
      norm_num
  exact existsUnique_globalForward_feasibleRegion table1Params_isBiological.nonnegContact hx₀

end FeasibleRegionAndGlobalWellPosedness

/-! ### 5. Exact Passive-Immune Trajectory, Waning Comparison, and `θ = 0` Convergence -/

section PassiveImmuneAndZeroContactConvergence

/-- **Closed-form passive-immune trajectory**: whenever `p.μ + p.υ ≠ 0`, any forward solution `x` on
`Ici 0` satisfies `x t 0 = dfeImmune p + (x 0 0 - dfeImmune p) * Real.exp (-(p.μ + p.υ) * t)`
for all `t ≥ 0`. -/
theorem immune_eq_explicit {p : GonorrhoeaParams} (hμυ : p.μ + p.υ ≠ 0)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t 0 = dfeImmune p + (x 0 0 - dfeImmune p) * Real.exp (-(p.μ + p.υ) * t) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · let r : ℝ := p.μ + p.υ
    let Q₀ : ℝ := dfeImmune p
    let w : ℝ → ℝ := fun s ↦ Real.exp (r * s) * (x s 0 - Q₀)
    have hx_cont : ContinuousOn x (Icc 0 t) :=
      ContinuousOn.mono (fun s hs ↦ (hx s hs).continuousWithinAt) Icc_subset_Ici_self
    have h0_cont : ContinuousOn (fun s ↦ x s 0 - Q₀) (Icc 0 t) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp_continuousOn hx_cont).sub
        continuousOn_const
    have hw_cont : ContinuousOn w (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul h0_cont
    have hw_deriv : ∀ s ∈ interior (Icc 0 t),
        HasDerivWithinAt w 0 (interior (Icc 0 t)) s := by
      intro s hs
      rw [interior_Icc] at hs
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (Real.exp (r * s) * r) s := by
        simpa using ((hasDerivAt_id' s).const_mul r).exp
      have hx0_d : HasDerivAt (fun u : ℝ ↦ x u 0 - Q₀) (controlledField p (x s) 0) s :=
        (hasDerivAt_coord ((hx s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)) 0).sub_const Q₀
      have hmul := hexp.mul hx0_d
      have hzero : Real.exp (r * s) * r * (x s 0 - Q₀) +
          Real.exp (r * s) * controlledField p (x s) 0 = 0 := by
        rw [controlledField_zero]
        have hQ₀ : Q₀ * r = p.f * p.σ := by
          dsimp [Q₀, r]
          rw [dfeImmune_def, div_mul_cancel₀ _ hμυ]
        calc Real.exp (r * s) * r * (x s 0 - Q₀) +
              Real.exp (r * s) * (p.f * p.σ - (p.υ + p.μ) * x s 0)
            = Real.exp (r * s) * (p.f * p.σ - Q₀ * r + (r - (p.υ + p.μ)) * x s 0) := by ring
          _ = 0 := by rw [hQ₀, sub_self, zero_add]; dsimp [r]; ring
      exact (hmul.congr_deriv hzero).hasDerivWithinAt
    have hmono : MonotoneOn w (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hw_cont hw_deriv fun _ _ ↦ le_rfl
    have hanti : AntitoneOn w (Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hw_cont hw_deriv fun _ _ ↦ le_rfl
    have hwt : w t = w 0 :=
      le_antisymm (hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht) (hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
    have hw0 : w 0 = x 0 0 - Q₀ := by simp [w]
    rw [hw0] at hwt
    have hexp_mul : Real.exp (-(r * t)) * w t = x t 0 - Q₀ := by
      dsimp [w]
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hsub : x t 0 - Q₀ = (x 0 0 - Q₀) * Real.exp (-r * t) := by
      calc x t 0 - Q₀
          = Real.exp (-(r * t)) * w t := hexp_mul.symm
        _ = Real.exp (-(r * t)) * (x 0 0 - Q₀) := by rw [hwt]
        _ = (x 0 0 - Q₀) * Real.exp (-r * t) := by rw [mul_comm, neg_mul]
    dsimp [Q₀, r] at hsub
    linarith

/-- Whenever `0 < p.μ + p.υ`, the passive-immune compartment `x t 0` converges to `dfeImmune p`
as `t → +∞`. -/
theorem tendsto_immune_atTop {p : GonorrhoeaParams} (hμυ : 0 < p.μ + p.υ)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t) :
    Tendsto (fun t ↦ x t 0) atTop (𝓝 (dfeImmune p)) := by
  have hev : (fun t ↦ x t 0) =ᶠ[atTop]
      (fun t ↦ dfeImmune p + (x 0 0 - dfeImmune p) * Real.exp (-(p.μ + p.υ) * t)) :=
    eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ immune_eq_explicit hμυ.ne' hx ht
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(p.μ + p.υ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμυ))
  have hlim : Tendsto
      (fun t : ℝ ↦ dfeImmune p + (x 0 0 - dfeImmune p) * Real.exp (-(p.μ + p.υ) * t))
      atTop (𝓝 (dfeImmune p)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp)
  exact hlim.congr' hev.symm

/-- When `dfeImmune p < x 0 0` and `0 < p.μ + p.υ`, the passive-immune compartment `t ↦ x t 0`
is strictly decreasing on `Ici 0`. -/
theorem immune_strictAnti_of_dfeImmune_lt {p : GonorrhoeaParams} (hμυ : 0 < p.μ + p.υ)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t)
    (hQ0 : dfeImmune p < x 0 0) :
    StrictAntiOn (fun t ↦ x t 0) (Ici 0) := by
  intro s hs t ht hst
  dsimp only
  rw [immune_eq_explicit hμυ.ne' hx hs, immune_eq_explicit hμυ.ne' hx ht]
  have hexp : Real.exp (-(p.μ + p.υ) * t) < Real.exp (-(p.μ + p.υ) * s) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hdiff : 0 < x 0 0 - dfeImmune p := sub_pos.mpr hQ0
  nlinarith

/-- **Waning-rate comparison for passive immunity (Figures 1–2)**: for two parameter
configurations sharing `σ, f, μ` with `0 < σ, f, μ, υ₁` and `υ₁ < υ₂`, if both solutions start at
`x₀` with `dfeImmune p₁ ≤ x₀ 0`, then `x₂ t 0 < x₁ t 0` for all `t > 0`. -/
theorem immune_lt_of_waning_lt {p₁ p₂ : GonorrhoeaParams}
    (hσ_eq : p₁.σ = p₂.σ) (hf_eq : p₁.f = p₂.f) (hμ_eq : p₁.μ = p₂.μ)
    (hσ : 0 < p₁.σ) (hf : 0 < p₁.f) (hμ : 0 < p₁.μ) (hυ₁ : 0 < p₁.υ) (hυ : p₁.υ < p₂.υ)
    {x₀ : EuclideanSpace ℝ (Fin 6)} (hx₀ : dfeImmune p₁ ≤ x₀ 0)
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx₁ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x₁ (controlledField p₁ (x₁ t)) (Ici 0) t)
    (hx₂ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x₂ (controlledField p₂ (x₂ t)) (Ici 0) t)
    (hx₁0 : x₁ 0 0 = x₀ 0) (hx₂0 : x₂ 0 0 = x₀ 0) :
    ∀ t > 0, x₂ t 0 < x₁ t 0 := by
  intro t ht
  have hμυ₁ : 0 < p₁.μ + p₁.υ := add_pos hμ hυ₁
  have hμυ₂ : 0 < p₂.μ + p₂.υ := by linarith
  rw [immune_eq_explicit hμυ₁.ne' hx₁ ht.le, immune_eq_explicit hμυ₂.ne' hx₂ ht.le, hx₁0, hx₂0]
  have hQ_lt : dfeImmune p₂ < dfeImmune p₁ := by
    rw [dfeImmune_def, dfeImmune_def, ← hσ_eq, ← hf_eq]
    exact div_lt_div_of_pos_left (mul_pos hf hσ) hμυ₁ (by linarith)
  let e₁ : ℝ := Real.exp (-(p₁.μ + p₁.υ) * t)
  let e₂ : ℝ := Real.exp (-(p₂.μ + p₂.υ) * t)
  have he₂_lt_e₁ : e₂ < e₁ := Real.exp_lt_exp.mpr (by nlinarith)
  have he₁_lt_one : e₁ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hterm1 : 0 < (dfeImmune p₁ - dfeImmune p₂) * (1 - e₁) :=
    mul_pos (sub_pos.mpr hQ_lt) (sub_pos.mpr he₁_lt_one)
  have hterm2 : 0 < (x₀ 0 - dfeImmune p₂) * (e₁ - e₂) :=
    mul_pos (by linarith) (sub_pos.mpr he₂_lt_e₁)
  have hid : (dfeImmune p₁ + (x₀ 0 - dfeImmune p₁) * e₁) -
      (dfeImmune p₂ + (x₀ 0 - dfeImmune p₂) * e₂) =
      (dfeImmune p₁ - dfeImmune p₂) * (1 - e₁) + (x₀ 0 - dfeImmune p₂) * (e₁ - e₂) := by ring
  dsimp [e₁, e₂] at hid
  linarith

private lemma tendsto_zero_of_hasDerivWithinAt_linear_driven {y g : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hy : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (-a * y t + g t) (Ici 0) t)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hg (a * ε / 2) (by positivity)
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right T₀ 0
  have hg_bound : ∀ s ∈ Ici T, |g s| ≤ a * ε / 2 := fun s hs ↦ by
    have hsT₀ : T₀ ≤ s := (le_max_left T₀ 0).trans hs
    simpa [Real.dist_eq] using (hT₀ s hsT₀).le
  have hy_cont : ContinuousOn y (Ici T) :=
    ContinuousOn.mono (fun s hs ↦ (hy s hs).continuousWithinAt) (Ici_subset_Ici.mpr hT_nonneg)
  have hy_deriv : ∀ s ∈ Ici T, HasDerivWithinAt y (-a * y s + g s) (Ici s) s :=
    fun s hs ↦ (hy s (hT_nonneg.trans hs)).mono (Ici_subset_Ici.mpr (hT_nonneg.trans hs))
  have hneg_deriv : ∀ s ∈ Ici T, HasDerivWithinAt (fun r ↦ -y r) (-a * (-y s) + -g s) (Ici s) s :=
    fun s hs ↦ ((hy_deriv s hs).neg).congr_deriv (by ring)
  have hup : ∀ t ≥ T, y t ≤ |y T| * Real.exp (-a * (t - T)) + ε / 2 := fun t ht ↦ by
    have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le ha hy_cont hy_deriv
      (c := a * ε / 2) (fun s hs ↦ by linarith [(abs_le.mp (hg_bound s hs)).2]) ht
    have hdiv : (a * ε / 2) / a = ε / 2 := by field_simp [ha.ne']
    have he_nonneg : 0 ≤ Real.exp (-a * (t - T)) := (Real.exp_pos _).le
    have he_le_one : Real.exp (-a * (t - T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    rw [hdiv] at haff
    nlinarith [le_abs_self (y T)]
  have hlo : ∀ t ≥ T, -y t ≤ |y T| * Real.exp (-a * (t - T)) + ε / 2 := fun t ht ↦ by
    have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le ha hy_cont.neg hneg_deriv
      (c := a * ε / 2)
      (fun s hs ↦ by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hg_bound s hs)).1]) ht
    have hdiv : (a * ε / 2) / a = ε / 2 := by field_simp [ha.ne']
    have he_nonneg : 0 ≤ Real.exp (-a * (t - T)) := (Real.exp_pos _).le
    have he_le_one : Real.exp (-a * (t - T)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    rw [hdiv] at haff
    simp only [Pi.neg_apply] at haff
    nlinarith [neg_le_abs (y T)]
  have hexp_lim : Tendsto (fun t : ℝ ↦ |y T| * Real.exp (-a * (t - T))) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ ↦ -(a * (t - T))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop ha)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-a * (t - T))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_atBot.comp harg
    simpa [mul_zero] using hexp.const_mul |y T|
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T T₁).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have hexp_lt : |y T| * Real.exp (-a * (t - T)) < ε / 2 := by
    have h1 := hT₁ t htT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)] at h1
    exact h1
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hlo t htT], by linarith [hup t htT]⟩

private lemma hasDerivWithinAt_coord_Ici {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    {v : EuclideanSpace ℝ (Fin 6)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (i : Fin 6) :
    HasDerivWithinAt (fun u ↦ x u i) (v i) s t := by
  change HasDerivWithinAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
    (EuclideanSpace.proj (𝕜 := ℝ) i v) s t
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hx

/-- **Global convergence to `diseaseFreeEquilibrium p` at vanishing direct contact rate
(Figure 5 / Section 3)**: if `IsNonnegContactParams p` and `p.θ = 0`, then every forward solution
`x` on `Ici 0` converges to `diseaseFreeEquilibrium p` as `t → +∞`. -/
theorem tendsto_dfe_of_contact_zero {p : GonorrhoeaParams}
    (hp : IsNonnegContactParams p) (hθ : p.θ = 0)
    {x : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (controlledField p (x t)) (Ici 0) t) :
    Tendsto x atTop (𝓝 (diseaseFreeEquilibrium p)) := by
  have hυ := nnc_υ hp
  have hμ := nnc_μ hp
  have hη := nnc_η hp
  have hγ := nnc_γ hp
  have hα := nnc_α hp
  have hβ := nnc_β hp
  have hω := nnc_ω hp
  have hδ := nnc_δ hp
  have hk₁ := nnc_k₁ hp
  have hk₂ := nnc_k₂0 hp
  have hlim0 : Tendsto (fun t ↦ x t 0) atTop (𝓝 (dfeImmune p)) :=
    tendsto_immune_atTop (add_pos hμ hυ) hx
  have hlim2 : Tendsto (fun t ↦ x t 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_linear_driven
      (a := p.β + p.μ + p.η * (1 + p.k₁)) (g := fun _ ↦ 0) (by positivity)
      (fun t ht ↦ ?_) tendsto_const_nhds
    have hd := hasDerivWithinAt_coord_Ici (hx t ht) 2
    rw [controlledField_two, hθ] at hd
    exact hd.congr_deriv (by ring)
  have hlim3 : Tendsto (fun t ↦ x t 3) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_linear_driven
      (a := p.μ + p.γ + p.α * (1 + p.k₂)) (g := fun t ↦ p.β * x t 2) (by positivity)
      (fun t ht ↦ ?_) (by simpa using tendsto_const_nhds.mul hlim2)
    have hd := hasDerivWithinAt_coord_Ici (hx t ht) 3
    rw [controlledField_three, hθ] at hd
    exact hd.congr_deriv (by ring)
  have hlim5 : Tendsto (fun t ↦ x t 5) atTop (𝓝 0) := by
    have hg5 : Tendsto (fun t ↦ p.η * (1 + p.k₁) * x t 2 + p.α * (1 + p.k₂) * x t 3)
        atTop (𝓝 0) := by
      simpa [mul_zero, add_zero] using
        (hlim2.const_mul (p.η * (1 + p.k₁))).add (hlim3.const_mul (p.α * (1 + p.k₂)))
    refine tendsto_zero_of_hasDerivWithinAt_linear_driven
      (a := p.μ + p.ω) (g := fun t ↦ p.η * (1 + p.k₁) * x t 2 + p.α * (1 + p.k₂) * x t 3)
      (by positivity) (fun t ht ↦ ?_) hg5
    have hd := hasDerivWithinAt_coord_Ici (hx t ht) 5
    rw [controlledField_five] at hd
    exact hd.congr_deriv (by ring)
  have hlim4 : Tendsto (fun t ↦ x t 4) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_linear_driven
      (a := p.μ + p.δ) (g := fun t ↦ p.ω * x t 5) (by positivity)
      (fun t ht ↦ ?_) (by simpa using tendsto_const_nhds.mul hlim5)
    have hd := hasDerivWithinAt_coord_Ici (hx t ht) 4
    rw [controlledField_four] at hd
    exact hd.congr_deriv (by ring)
  have hlim1 : Tendsto (fun t ↦ x t 1) atTop (𝓝 (dfeSusceptible p)) := by
    have hg1 : Tendsto (fun t ↦ p.υ * (x t 0 - dfeImmune p) + p.δ * x t 4) atTop (𝓝 0) := by
      have h0 : Tendsto (fun t ↦ p.υ * (x t 0 - dfeImmune p)) atTop (𝓝 0) := by
        simpa [mul_zero, sub_self] using (hlim0.sub_const (dfeImmune p)).const_mul p.υ
      have h4 : Tendsto (fun t ↦ p.δ * x t 4) atTop (𝓝 0) := by
        simpa [mul_zero] using hlim4.const_mul p.δ
      simpa [add_zero] using h0.add h4
    have hd_sub : Tendsto (fun t ↦ x t 1 - dfeSusceptible p) atTop (𝓝 0) := by
      refine tendsto_zero_of_hasDerivWithinAt_linear_driven
        (a := p.μ) (g := fun t ↦ p.υ * (x t 0 - dfeImmune p) + p.δ * x t 4) hμ
        (fun t ht ↦ ?_) hg1
      have hd := (hasDerivWithinAt_coord_Ici (hx t ht) 1).sub_const (dfeSusceptible p)
      rw [controlledField_one, hθ] at hd
      have hdfe_id : p.υ * dfeImmune p + (1 - p.f) * p.σ = p.μ * dfeSusceptible p := by
        rw [dfeImmune_def, dfeSusceptible_def]
        have hμυ : p.μ + p.υ ≠ 0 := (add_pos hμ hυ).ne'
        field_simp [hμ.ne', hμυ]
        ring
      have hderiv_eq : p.υ * x t 0 + (1 - p.f) * p.σ - 0 * x t 1 * (1 - p.k₂) + p.δ * x t 4 -
          p.μ * x t 1 - 0 * x t 1 * x t 3 =
          -p.μ * (x t 1 - dfeSusceptible p) +
            (p.υ * (x t 0 - dfeImmune p) + p.δ * x t 4) := by
        linarith
      exact hd.congr_deriv hderiv_eq
    simpa using hd_sub.add_const (dfeSusceptible p)
  have hpi : Tendsto (fun t i ↦ x t i) atTop (𝓝 (fun i ↦ diseaseFreeEquilibrium p i)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i <;> simp only [Fin.reduceFinMk]
    · simpa only [diseaseFreeEquilibrium_zero] using hlim0
    · simpa only [diseaseFreeEquilibrium_one] using hlim1
    · simpa only [diseaseFreeEquilibrium_two] using hlim2
    · simpa only [diseaseFreeEquilibrium_three] using hlim3
    · simpa only [diseaseFreeEquilibrium_four] using hlim4
    · simpa only [diseaseFreeEquilibrium_five] using hlim5
  have heq_x : x = (EuclideanSpace.equiv (Fin 6) ℝ).symm ∘ (fun t i ↦ x t i) := by
    ext t i; rfl
  have heq_dfe : diseaseFreeEquilibrium p =
      (EuclideanSpace.equiv (Fin 6) ℝ).symm (fun i ↦ diseaseFreeEquilibrium p i) := by
    ext i; rfl
  rw [heq_x, heq_dfe]
  exact (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous.continuousAt.tendsto.comp hpi

/-- Counterexample showing that solutions starting in `ODE.nonnegOrthant (Fin 6)` need not become
strictly positive in all six compartments: at `subthresholdDFEParams`, the constant trajectory at
`diseaseFreeEquilibrium subthresholdDFEParams` is a global forward solution in
`ODE.nonnegOrthant (Fin 6)` whose `L, I, R, T` coordinates remain `0` for all `t ≥ 0`. -/
theorem subthresholdDFEParams_const_sol_nonneg_not_all_pos :
    let x : ℝ → EuclideanSpace ℝ (Fin 6) := fun _ ↦ diseaseFreeEquilibrium subthresholdDFEParams
    x 0 ∈ ODE.nonnegOrthant (Fin 6) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (controlledField subthresholdDFEParams (x t)) (Ici 0) t) ∧
      ∀ t ≥ (0 : ℝ), x t 2 = 0 ∧ x t 3 = 0 ∧ x t 4 = 0 ∧ x t 5 = 0 := by
  refine ⟨(diseaseFreeEquilibrium_mem_feasibleRegion subthresholdDFEParams_isBiological).1,
    fun t _ ↦ ?_, fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩⟩
  exact (hasDerivWithinAt_const t (Ici (0 : ℝ))
    (diseaseFreeEquilibrium subthresholdDFEParams)).congr_deriv
    subthresholdDFEParams_dfe_eq.symm

/-- Counterexample showing that when `γ > 0`, a feasible solution with `0 < totalPop (x t) ≤ σ / μ`
need not converge to the carrying capacity `σ / μ`: the constant trajectory at the positive endemic
equilibrium of `table1Params` remains in `feasibleRegion table1Params` with strictly positive total
population, yet `totalPop (x t)` stays strictly below `table1Params.σ / table1Params.μ` and does not
tend to `table1Params.σ / table1Params.μ`. -/
theorem exists_table1_feasible_sol_totalPop_not_tendsto_capacity :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 6),
      (∀ t ≥ (0 : ℝ), x t ∈ feasibleRegion table1Params ∧ 0 < totalPop (x t) ∧
        HasDerivWithinAt x (controlledField table1Params (x t)) (Ici 0) t) ∧
      ¬ Tendsto (fun t ↦ totalPop (x t)) atTop (𝓝 (table1Params.σ / table1Params.μ)) := by
  obtain ⟨E_star, ⟨hE, hfeas⟩, _⟩ := table1Params_existsUnique_endemicEquilibrium
  refine ⟨fun _ ↦ E_star, fun t _ ↦ ⟨hfeas, ?_, ?_⟩, ?_⟩
  · rw [totalPop_eq_add]
    have h0 := hE.2 0
    have h1 := hE.2 1
    have h2 := hE.2 2
    have h3 := hE.2 3
    have h4 := hE.2 4
    have h5 := hE.2 5
    linarith
  · exact (hasDerivWithinAt_const t (Ici (0 : ℝ)) E_star).congr_deriv hE.1.symm
  · rw [tendsto_const_nhds_iff]
    exact (totalPop_endemicEquilibrium_lt table1Params_isBiological hE).ne

end PassiveImmuneAndZeroContactConvergence

end Papers.arxiv_2209_15419
end
