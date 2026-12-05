module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13910.PhaseFieldLagrangian
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# One-Dimensional Phase Field Adjoint Theory, Sigmoid Adjoint Counterexample, and 2D Non-Vacuity

Formalization of the one-dimensional phase field optimal control problem on `[a, b]` (`a < b`,
Section 3 and Section 5.1 of Wodecki et al., `PF-Adjoint1.tex`, `arXiv:2208.13910v1`), a classical
smooth PDE counterexample witnessing the discrepancy in ,
and a genuine two-dimensional intended-domain non-vacuity witness on the open unit disk:

1. **1D state system, Lagrangian, first variations, adjoint PDEs, and reduced gradient**:
   `IsPhaseFieldStateSolution1D`, `phaseFieldCost1D`, `phaseFieldLagrangian1D`,
   `phaseFieldLagrangianStateDeriv1D`, `phaseFieldLagrangianControlDeriv1D`,
   `phaseFieldLagrangianStateDeriv1D_eq_expanded`, backward and time-reversed forward adjoint
   systems (`IsGeneralBackwardAdjoint1D`, `IsLinearBackwardAdjoint1D`, `IsLinearForwardAdjoint1D`,
   `IsSigmoidBackwardAdjoint1D`, `IsSigmoidForwardAdjoint1D`, `IsPaperSigmoidBackwardAdjoint1D`,
   `IsAdjointBoundaryInitialVars1D`), adjoint annihilation theorems, and
   `terminalCostSensitivity1D_eq_neg_boundary_of_adjoint`.
2. **Smooth 1D PDE counterexample for **:
   explicit `C^∞` state `(y, ytilde) = (0, 1)` on `[0, 1] × [0, 1]` with physical Table 1/2
   parameters (`H = 1`, `γ = 1`, `β = 4`, `ξ = 1 / 4`, `y_mt = 1 / 2`, `ε₀ = 0`, `ε₁ = 1 / 5`)
   and exact smooth solution `(p₁, q₁)` of `IsPaperSigmoidBackwardAdjoint1D` for which the true
   Lagrangian state variation is strictly negative (`paperSigmoidAdjoint1D_counterexample`),
   whereas `IsSigmoidBackwardAdjoint1D` annihilates all `IsSpaceTimeC2OneDim` variations
   (`repairedSigmoidAdjoint1D_annihilates`).
3. **Genuine `n = 2` intended-domain non-vacuity witness on `unitBall2D`**:
   smooth bounded domain `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`, global `C^∞` defining
   function `unitBallDefiningFn`, non-constant `C^∞` phase field inhabiting solid and liquid
   subdomains, and `greenSecondIdentity_neg` instantiated on radial quadratics.

## Main declarations

* `Papers.arxiv_2208_13910.IsPhaseFieldStateSolution1D`,
  `Papers.arxiv_2208_13910.phaseFieldCost1D`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangian1D`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangian1D_eq_phaseFieldCost1D_of_solution`.
* `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv1D`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianControlDeriv1D`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv1D_eq_expanded`.
* `Papers.arxiv_2208_13910.IsGeneralBackwardAdjoint1D`,
  `Papers.arxiv_2208_13910.IsLinearBackwardAdjoint1D`,
  `Papers.arxiv_2208_13910.IsLinearForwardAdjoint1D`,
  `Papers.arxiv_2208_13910.IsSigmoidBackwardAdjoint1D`,
  `Papers.arxiv_2208_13910.IsSigmoidForwardAdjoint1D`,
  `Papers.arxiv_2208_13910.IsPaperSigmoidBackwardAdjoint1D`,
  `Papers.arxiv_2208_13910.IsAdjointBoundaryInitialVars1D`.
* `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv1D_eq_zero_of_generalBackwardAdjoint`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv1D_eq_zero_of_linearForwardAdjoint`,
  `Papers.arxiv_2208_13910.phaseFieldLagrangianStateDeriv1D_eq_zero_of_sigmoidForwardAdjoint`,
  `Papers.arxiv_2208_13910.terminalCostSensitivity1D_eq_neg_boundary_of_adjoint`.
* `Papers.arxiv_2208_13910.paperSigmoidAdjoint1D_counterexample`,
  `Papers.arxiv_2208_13910.repairedSigmoidAdjoint1D_annihilates`.
* `Papers.arxiv_2208_13910.unitBall2D`, `Papers.arxiv_2208_13910.unitBallDefiningFn`,
  `Papers.arxiv_2208_13910.unitBall2D_smooth_and_defining`,
  `Papers.arxiv_2208_13910.unitBall2D_nonvacuity_witness`.

## Source correspondence

* –, ,
  ,  (1D specialization):
  `IsPhaseFieldStateSolution1D`, `phaseFieldCost1D`, `phaseFieldLagrangian1D`,
  `phaseFieldLagrangian1D_eq_phaseFieldCost1D_of_solution`.
* – (1D):
  `phaseFieldLagrangianStateDeriv1D_eq_expanded`,
  `phaseFieldLagrangianStateDeriv1D_eq_zero_of_generalBackwardAdjoint`,
  `phaseFieldLagrangianStateDeriv1D_eq_zero_of_linearForwardAdjoint`,
  `phaseFieldLagrangianStateDeriv1D_eq_zero_of_sigmoidForwardAdjoint`,
  `terminalCostSensitivity1D_eq_neg_boundary_of_adjoint`.
* , :
  `IsPaperSigmoidBackwardAdjoint1D`, `IsSigmoidBackwardAdjoint1D`, `IsSigmoidForwardAdjoint1D`,
  `paperSigmoidAdjoint1D_counterexample`, `repairedSigmoidAdjoint1D_annihilates`.

## Formalization Notes

In `arXiv:2208.13910v1` (`PF-Adjoint1.tex`, Section 3, eq. ,
lines 669–676), the stated adjoint reaction coefficient omits a factor of `2` on the cubic double-
well derivative (`-3 ztilde² + 3 ztilde - 1/2` in place of `-6 ztilde² + 6 ztilde - 1`) and omits
the interface thickness factor `ξ` in `h(ztilde, z)`. Consequently, solving the printed adjoint
system does not annihilate the state derivative of the Lagrangian for `sigmoidReaction`:
`paperSigmoidAdjoint1D_counterexample` exhibits an explicit `C^∞` classical solution on `[0, 1]`
for which `L_{(y, ytilde)}[(0, q₁)] < 0`, while `repairedSigmoidAdjoint1D_annihilates` proves that
the repaired system `IsSigmoidBackwardAdjoint1D` annihilates every `C^{1,2}` variation.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace Papers.arxiv_2208_13910

section OneDimHelpers

private lemma intervalIntegral_eq_zero_of_forall_Ioo {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioo a b, g x = 0) : ∫ x in a..b, g x = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  have hne : ∀ᵐ x ∂volume, x ≠ b := by
    rw [ae_iff]
    have heq : {x : ℝ | ¬x ≠ b} = {b} := by ext x; simp
    rw [heq]; exact measure_singleton b
  filter_upwards [hne] with x hxne hx
  exact hg x ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  simp_rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hne : ∀ᵐ x ∂volume, x ≠ b := by
    rw [ae_iff]
    have heq : {x : ℝ | ¬x ≠ b} = {b} := by ext x; simp
    rw [heq]; exact measure_singleton b
  filter_upwards [hne] with x hxne hx
  exact hfg x ⟨hx.1, lt_of_le_of_ne hx.2 hxne⟩

private lemma intervalIntegrable_space_oneDim {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc a b)) :
    IntervalIntegrable (fun t ↦ ∫ x in a..b, f t x) volume 0 T := by
  have hsub : IntegrableOn (Function.uncurry f) (Ioc 0 T ×ˢ Ioc a b) (volume.prod volume) :=
    (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, ← Measure.prod_restrict] at hsub
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hsub.integral_prod_left

private lemma intervalIntegral_add_space_oneDim {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {f g : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc a b))
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc a b)) :
    (∫ t in (0 : ℝ)..T, ∫ x in a..b, (f t x + g t x)) =
      (∫ t in (0 : ℝ)..T, ∫ x in a..b, f t x) + ∫ t in (0 : ℝ)..T, ∫ x in a..b, g t x := by
  rw [intervalIntegral.integral_congr fun t ht ↦ intervalIntegral.integral_add
    ((continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hf).intervalIntegrable_of_Icc hab)
    ((continuousOn_fst_slice t (Set.uIcc_of_le hT ▸ ht) hg).intervalIntegrable_of_Icc hab)]
  exact intervalIntegral.integral_add (intervalIntegrable_space_oneDim hT hab hf)
    (intervalIntegrable_space_oneDim hT hab hg)

private lemma uncurry_add {f g : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hf : ContinuousOn (Function.uncurry f) S) (hg : ContinuousOn (Function.uncurry g) S) :
    ContinuousOn (Function.uncurry fun t x ↦ f t x + g t x) S :=
  (hf.add hg).congr fun _ _ ↦ rfl

private lemma uncurry_mul {f g : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hf : ContinuousOn (Function.uncurry f) S) (hg : ContinuousOn (Function.uncurry g) S) :
    ContinuousOn (Function.uncurry fun t x ↦ f t x * g t x) S :=
  (hf.mul hg).congr fun _ _ ↦ rfl

private lemma uncurry_neg {f : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hf : ContinuousOn (Function.uncurry f) S) :
    ContinuousOn (Function.uncurry fun t x ↦ -f t x) S :=
  hf.neg.congr fun _ _ ↦ rfl

private lemma uncurry_const_mul (c : ℝ) {f : ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hf : ContinuousOn (Function.uncurry f) S) :
    ContinuousOn (Function.uncurry fun t x ↦ c * f t x) S :=
  (continuousOn_const.mul hf).congr fun _ _ ↦ rfl

private lemma intervalIntegral_linear_comb4 {a b : ℝ} (hab : a ≤ b)
    {f₁ f₂ f₃ f₄ g : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b))
    (hf₃ : ContinuousOn f₃ (Icc a b)) (hf₄ : ContinuousOn f₄ (Icc a b))
    (hpt : ∀ x, f₁ x + f₂ x + f₃ x + f₄ x = g x) :
    (∫ x in a..b, f₁ x) + (∫ x in a..b, f₂ x) +
      (∫ x in a..b, f₃ x) + (∫ x in a..b, f₄ x) = ∫ x in a..b, g x := by
  have i1 : IntervalIntegrable f₁ volume a b := hf₁.intervalIntegrable_of_Icc hab
  have i2 : IntervalIntegrable f₂ volume a b := hf₂.intervalIntegrable_of_Icc hab
  have i3 : IntervalIntegrable f₃ volume a b := hf₃.intervalIntegrable_of_Icc hab
  have i4 : IntervalIntegrable f₄ volume a b := hf₄.intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_add (i1.add i2) i3,
    ← intervalIntegral.integral_add ((i1.add i2).add i3) i4]
  exact intervalIntegral.integral_congr fun x _ ↦ hpt x

private lemma spaceTime_linear_comb4 {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {f₁ f₂ f₃ f₄ g : ℝ → ℝ → ℝ}
    (hf₁ : ContinuousOn (Function.uncurry f₁) (Icc 0 T ×ˢ Icc a b))
    (hf₂ : ContinuousOn (Function.uncurry f₂) (Icc 0 T ×ˢ Icc a b))
    (hf₃ : ContinuousOn (Function.uncurry f₃) (Icc 0 T ×ˢ Icc a b))
    (hf₄ : ContinuousOn (Function.uncurry f₄) (Icc 0 T ×ˢ Icc a b))
    (hpt : ∀ t x, f₁ t x + f₂ t x + f₃ t x + f₄ t x = g t x) :
    (∫ t in (0 : ℝ)..T, ∫ x in a..b, f₁ t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in a..b, f₂ t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in a..b, f₃ t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in a..b, f₄ t x) =
      ∫ t in (0 : ℝ)..T, ∫ x in a..b, g t x := by
  rw [← intervalIntegral_add_space_oneDim hT hab hf₁ hf₂,
    ← intervalIntegral_add_space_oneDim hT hab (uncurry_add hf₁ hf₂) hf₃,
    ← intervalIntegral_add_space_oneDim hT hab (uncurry_add (uncurry_add hf₁ hf₂) hf₃) hf₄]
  exact intervalIntegral.integral_congr fun t _ ↦
    intervalIntegral.integral_congr fun x _ ↦ hpt t x

end OneDimHelpers

section OneDimLagrangianAndAdjoint

/-- Strong-form solution predicate for the 1D coupled heat and Allen–Cahn state PDEs, initial
conditions, and endpoint Dirichlet boundary conditions on `[0, T] × [a, b]`. -/
def IsPhaseFieldStateSolution1D (T a b H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (y_ini ytilde_ini ytilde_bc_a ytilde_bc_b u_a u_b : ℝ → ℝ)
    (y y_t y_xx ytilde ytilde_t ytilde_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, y_t t x - y_xx t x - H * ytilde_t t x = 0) ∧
    (∀ x ∈ Ioo a b, y 0 x - y_ini x = 0) ∧
    (∀ t ∈ Icc 0 T, y t a - u_a t = 0 ∧ y t b - u_b t = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      γ * ξ ^ 2 * ytilde_t t x - ξ ^ 2 * ytilde_xx t x - f₀ (y t x) (ytilde t x) = 0) ∧
    (∀ x ∈ Ioo a b, ytilde 0 x - ytilde_ini x = 0) ∧
    (∀ t ∈ Icc 0 T, ytilde t a - ytilde_bc_a t = 0 ∧ ytilde t b - ytilde_bc_b t = 0)

@[simp, grind =]
lemma isPhaseFieldStateSolution1D_iff (T a b H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (y_ini ytilde_ini ytilde_bc_a ytilde_bc_b u_a u_b : ℝ → ℝ)
    (y y_t y_xx ytilde ytilde_t ytilde_xx : ℝ → ℝ → ℝ) :
    IsPhaseFieldStateSolution1D T a b H γ ξ f₀ y_ini ytilde_ini ytilde_bc_a ytilde_bc_b u_a u_b
        y y_t y_xx ytilde ytilde_t ytilde_xx ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, y_t t x - y_xx t x - H * ytilde_t t x = 0) ∧
        (∀ x ∈ Ioo a b, y 0 x - y_ini x = 0) ∧
        (∀ t ∈ Icc 0 T, y t a - u_a t = 0 ∧ y t b - u_b t = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
          γ * ξ ^ 2 * ytilde_t t x - ξ ^ 2 * ytilde_xx t x - f₀ (y t x) (ytilde t x) = 0) ∧
        (∀ x ∈ Ioo a b, ytilde 0 x - ytilde_ini x = 0) ∧
        (∀ t ∈ Icc 0 T, ytilde t a - ytilde_bc_a t = 0 ∧ ytilde t b - ytilde_bc_b t = 0) :=
  Iff.rfl

/-- Characterization of `IsPhaseFieldStateSolution1D` directly as the six 1D strong-form PDE,
initial, and endpoint Dirichlet equations. -/
theorem isPhaseFieldStateSolution1D_iff_pdes (T a b H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (y_ini ytilde_ini ytilde_bc_a ytilde_bc_b u_a u_b : ℝ → ℝ)
    (y y_t y_xx ytilde ytilde_t ytilde_xx : ℝ → ℝ → ℝ) :
    IsPhaseFieldStateSolution1D T a b H γ ξ f₀ y_ini ytilde_ini ytilde_bc_a ytilde_bc_b u_a u_b
        y y_t y_xx ytilde ytilde_t ytilde_xx ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, y_t t x = y_xx t x + H * ytilde_t t x) ∧
        (∀ x ∈ Ioo a b, y 0 x = y_ini x) ∧
        (∀ t ∈ Icc 0 T, y t a = u_a t ∧ y t b = u_b t) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
          γ * ξ ^ 2 * ytilde_t t x = ξ ^ 2 * ytilde_xx t x + f₀ (y t x) (ytilde t x)) ∧
        (∀ x ∈ Ioo a b, ytilde 0 x = ytilde_ini x) ∧
        (∀ t ∈ Icc 0 T, ytilde t a = ytilde_bc_a t ∧ ytilde t b = ytilde_bc_b t) := by
  simp only [isPhaseFieldStateSolution1D_iff, sub_eq_zero]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;> refine ⟨?_, h2, h3, ?_, h5, h6⟩ <;>
    exact fun t ht x hx ↦ by linarith [h1 t ht x hx, h4 t ht x hx]

/-- One-dimensional phase field tracking cost functional on `[a, b]` with endpoint boundary
controls `u_a` and `u_b`:
`(1 / 2) ∫_a^b (ytilde(T, x) - ytilde_f(x))² dx + (α / 2) ∫_0^T (u_a(t)² + u_b(t)²) dt`. -/
def phaseFieldCost1D (T a b α : ℝ) (ytilde_f : ℝ → ℝ) (ytilde : ℝ → ℝ → ℝ)
    (u_a u_b : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in a..b, (ytilde T x - ytilde_f x) ^ 2) +
    (α / 2) * ∫ t in (0 : ℝ)..T, (u_a t ^ 2 + u_b t ^ 2)

lemma phaseFieldCost1D_def (T a b α : ℝ) (ytilde_f : ℝ → ℝ) :
    phaseFieldCost1D T a b α ytilde_f = fun ytilde u_a u_b ↦
      (1 / 2 : ℝ) * (∫ x in a..b, (ytilde T x - ytilde_f x) ^ 2) +
        (α / 2) * ∫ t in (0 : ℝ)..T, (u_a t ^ 2 + u_b t ^ 2) := by rfl

@[simp, grind =]
lemma phaseFieldCost1D_apply (T a b α : ℝ) (ytilde_f : ℝ → ℝ) (ytilde : ℝ → ℝ → ℝ)
    (u_a u_b : ℝ → ℝ) :
    phaseFieldCost1D T a b α ytilde_f ytilde u_a u_b =
      (1 / 2 : ℝ) * (∫ x in a..b, (ytilde T x - ytilde_f x) ^ 2) +
        (α / 2) * ∫ t in (0 : ℝ)..T, (u_a t ^ 2 + u_b t ^ 2) := by rfl

/-- Strong-form 1D phase field Lagrangian on `[0, T] × [a, b]` with interior multipliers `p₁, q₁`,
initial multipliers `p₂, q₂`, and endpoint boundary multipliers `p₃_a, p₃_b, q₃_a, q₃_b`. -/
def phaseFieldLagrangian1D (T a b α H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (y_ini ytilde_ini ytilde_f ytilde_bc_a ytilde_bc_b u_a u_b : ℝ → ℝ)
    (y y_t y_xx ytilde ytilde_t ytilde_xx p₁ : ℝ → ℝ → ℝ)
    (p₂ p₃_a p₃_b : ℝ → ℝ) (q₁ : ℝ → ℝ → ℝ) (q₂ q₃_a q₃_b : ℝ → ℝ) : ℝ :=
  phaseFieldCost1D T a b α ytilde_f ytilde u_a u_b +
    (∫ t in (0 : ℝ)..T, ∫ x in a..b, (y_t t x - y_xx t x - H * ytilde_t t x) * p₁ t x) +
    (∫ x in a..b, (y 0 x - y_ini x) * p₂ x) +
    (∫ t in (0 : ℝ)..T, ((y t a - u_a t) * p₃_a t + (y t b - u_b t) * p₃_b t)) +
    (∫ t in (0 : ℝ)..T, ∫ x in a..b,
      (γ * ξ ^ 2 * ytilde_t t x - ξ ^ 2 * ytilde_xx t x - f₀ (y t x) (ytilde t x)) * q₁ t x) +
    (∫ x in a..b, (ytilde 0 x - ytilde_ini x) * q₂ x) +
    (∫ t in (0 : ℝ)..T,
      ((ytilde t a - ytilde_bc_a t) * q₃_a t + (ytilde t b - ytilde_bc_b t) * q₃_b t))

lemma phaseFieldLagrangian1D_def (T a b α H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (y_ini ytilde_ini ytilde_f ytilde_bc_a ytilde_bc_b : ℝ → ℝ) :
    phaseFieldLagrangian1D T a b α H γ ξ f₀ y_ini ytilde_ini ytilde_f ytilde_bc_a ytilde_bc_b =
      fun u_a u_b y y_t y_xx ytilde ytilde_t ytilde_xx p₁ p₂ p₃_a p₃_b q₁ q₂ q₃_a q₃_b ↦
        phaseFieldCost1D T a b α ytilde_f ytilde u_a u_b +
          (∫ t in (0 : ℝ)..T, ∫ x in a..b, (y_t t x - y_xx t x - H * ytilde_t t x) * p₁ t x) +
          (∫ x in a..b, (y 0 x - y_ini x) * p₂ x) +
          (∫ t in (0 : ℝ)..T, ((y t a - u_a t) * p₃_a t + (y t b - u_b t) * p₃_b t)) +
          (∫ t in (0 : ℝ)..T, ∫ x in a..b,
            (γ * ξ ^ 2 * ytilde_t t x - ξ ^ 2 * ytilde_xx t x -
              f₀ (y t x) (ytilde t x)) * q₁ t x) +
          (∫ x in a..b, (ytilde 0 x - ytilde_ini x) * q₂ x) +
          (∫ t in (0 : ℝ)..T, ((ytilde t a - ytilde_bc_a t) * q₃_a t +
            (ytilde t b - ytilde_bc_b t) * q₃_b t)) := by rfl

@[simp, grind =]
lemma phaseFieldLagrangian1D_apply (T a b α H γ ξ : ℝ) (f₀ : ℝ → ℝ → ℝ)
    (y_ini ytilde_ini ytilde_f ytilde_bc_a ytilde_bc_b u_a u_b : ℝ → ℝ)
    (y y_t y_xx ytilde ytilde_t ytilde_xx p₁ : ℝ → ℝ → ℝ)
    (p₂ p₃_a p₃_b : ℝ → ℝ) (q₁ : ℝ → ℝ → ℝ) (q₂ q₃_a q₃_b : ℝ → ℝ) :
    phaseFieldLagrangian1D T a b α H γ ξ f₀ y_ini ytilde_ini ytilde_f ytilde_bc_a ytilde_bc_b
        u_a u_b y y_t y_xx ytilde ytilde_t ytilde_xx p₁ p₂ p₃_a p₃_b q₁ q₂ q₃_a q₃_b =
      phaseFieldCost1D T a b α ytilde_f ytilde u_a u_b +
        (∫ t in (0 : ℝ)..T, ∫ x in a..b, (y_t t x - y_xx t x - H * ytilde_t t x) * p₁ t x) +
        (∫ x in a..b, (y 0 x - y_ini x) * p₂ x) +
        (∫ t in (0 : ℝ)..T, ((y t a - u_a t) * p₃_a t + (y t b - u_b t) * p₃_b t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in a..b,
          (γ * ξ ^ 2 * ytilde_t t x - ξ ^ 2 * ytilde_xx t x -
            f₀ (y t x) (ytilde t x)) * q₁ t x) +
        (∫ x in a..b, (ytilde 0 x - ytilde_ini x) * q₂ x) +
        (∫ t in (0 : ℝ)..T, ((ytilde t a - ytilde_bc_a t) * q₃_a t +
          (ytilde t b - ytilde_bc_b t) * q₃_b t)) := by rfl

/-- On any strong-form 1D state solution (`IsPhaseFieldStateSolution1D`), `phaseFieldLagrangian1D`
reduces to `phaseFieldCost1D` for every multiplier tuple. -/
theorem phaseFieldLagrangian1D_eq_phaseFieldCost1D_of_solution {T a b : ℝ} (hT : 0 ≤ T)
    (hab : a ≤ b) {α H γ ξ : ℝ} {f₀ : ℝ → ℝ → ℝ}
    {y_ini ytilde_ini ytilde_f ytilde_bc_a ytilde_bc_b u_a u_b : ℝ → ℝ}
    {y y_t y_xx ytilde ytilde_t ytilde_xx : ℝ → ℝ → ℝ}
    (hsol : IsPhaseFieldStateSolution1D T a b H γ ξ f₀ y_ini ytilde_ini
      ytilde_bc_a ytilde_bc_b u_a u_b y y_t y_xx ytilde ytilde_t ytilde_xx)
    (p₁ : ℝ → ℝ → ℝ) (p₂ p₃_a p₃_b : ℝ → ℝ) (q₁ : ℝ → ℝ → ℝ) (q₂ q₃_a q₃_b : ℝ → ℝ) :
    phaseFieldLagrangian1D T a b α H γ ξ f₀ y_ini ytilde_ini ytilde_f ytilde_bc_a ytilde_bc_b
      u_a u_b y y_t y_xx ytilde ytilde_t ytilde_xx p₁ p₂ p₃_a p₃_b q₁ q₂ q₃_a q₃_b =
      phaseFieldCost1D T a b α ytilde_f ytilde u_a u_b := by
  obtain ⟨he1, he2, he3, he4, he5, he6⟩ := hsol
  rw [phaseFieldLagrangian1D_apply]
  rw [intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦
      intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ mul_eq_zero_of_left (he1 t ht x hx) _,
    intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ mul_eq_zero_of_left (he2 x hx) _,
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ by
      have ⟨ha, hb⟩ := he3 t (Ioo_subset_Icc_self ht); rw [ha, hb]; ring,
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦
      intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ mul_eq_zero_of_left (he4 t ht x hx) _,
    intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ mul_eq_zero_of_left (he5 x hx) _,
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ by
      have ⟨ha, hb⟩ := he6 t (Ioo_subset_Icc_self ht); rw [ha, hb]; ring]
  ring

/-- Directional state derivative `L_{(y, ytilde)}[(v, vhat)]` of the 1D phase field Lagrangian on
`[0, T] × [a, b]`, parameterized by the negated reaction partial derivatives `r_y = -∂_y f₀` and
`r_tilde = -∂_{ytilde} f₀`. -/
def phaseFieldLagrangianStateDeriv1D (T a b H γ ξ : ℝ) (ytilde_f : ℝ → ℝ)
    (ytilde r_y r_tilde p₁ : ℝ → ℝ → ℝ) (p₂ p₃_a p₃_b : ℝ → ℝ) (q₁ : ℝ → ℝ → ℝ)
    (q₂ q₃_a q₃_b : ℝ → ℝ) (v v_t v_xx vhat vhat_t vhat_xx : ℝ → ℝ → ℝ) : ℝ :=
  (∫ x in a..b, (ytilde T x - ytilde_f x) * vhat T x) +
    (∫ t in (0 : ℝ)..T, ∫ x in a..b, (v_t t x - v_xx t x - H * vhat_t t x) * p₁ t x) +
    (∫ x in a..b, v 0 x * p₂ x) +
    (∫ t in (0 : ℝ)..T, (v t a * p₃_a t + v t b * p₃_b t)) +
    (∫ t in (0 : ℝ)..T, ∫ x in a..b,
      (γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * vhat_xx t x +
        r_tilde t x * vhat t x + r_y t x * v t x) * q₁ t x) +
    (∫ x in a..b, vhat 0 x * q₂ x) +
    (∫ t in (0 : ℝ)..T, (vhat t a * q₃_a t + vhat t b * q₃_b t))

lemma phaseFieldLagrangianStateDeriv1D_def (T a b H γ ξ : ℝ) (ytilde_f : ℝ → ℝ)
    (ytilde r_y r_tilde p₁ : ℝ → ℝ → ℝ) (p₂ p₃_a p₃_b : ℝ → ℝ) (q₁ : ℝ → ℝ → ℝ)
    (q₂ q₃_a q₃_b : ℝ → ℝ) :
    phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₂ p₃_a p₃_b q₁ q₂ q₃_a q₃_b =
      fun v v_t v_xx vhat vhat_t vhat_xx ↦
        (∫ x in a..b, (ytilde T x - ytilde_f x) * vhat T x) +
          (∫ t in (0 : ℝ)..T, ∫ x in a..b, (v_t t x - v_xx t x - H * vhat_t t x) * p₁ t x) +
          (∫ x in a..b, v 0 x * p₂ x) +
          (∫ t in (0 : ℝ)..T, (v t a * p₃_a t + v t b * p₃_b t)) +
          (∫ t in (0 : ℝ)..T, ∫ x in a..b,
            (γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * vhat_xx t x +
              r_tilde t x * vhat t x + r_y t x * v t x) * q₁ t x) +
          (∫ x in a..b, vhat 0 x * q₂ x) +
          (∫ t in (0 : ℝ)..T, (vhat t a * q₃_a t + vhat t b * q₃_b t)) := by rfl

@[simp, grind =]
lemma phaseFieldLagrangianStateDeriv1D_apply (T a b H γ ξ : ℝ) (ytilde_f : ℝ → ℝ)
    (ytilde r_y r_tilde p₁ : ℝ → ℝ → ℝ) (p₂ p₃_a p₃_b : ℝ → ℝ) (q₁ : ℝ → ℝ → ℝ)
    (q₂ q₃_a q₃_b : ℝ → ℝ) (v v_t v_xx vhat vhat_t vhat_xx : ℝ → ℝ → ℝ) :
    phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₂ p₃_a p₃_b q₁ q₂ q₃_a q₃_b v v_t v_xx vhat vhat_t vhat_xx =
      (∫ x in a..b, (ytilde T x - ytilde_f x) * vhat T x) +
        (∫ t in (0 : ℝ)..T, ∫ x in a..b, (v_t t x - v_xx t x - H * vhat_t t x) * p₁ t x) +
        (∫ x in a..b, v 0 x * p₂ x) +
        (∫ t in (0 : ℝ)..T, (v t a * p₃_a t + v t b * p₃_b t)) +
        (∫ t in (0 : ℝ)..T, ∫ x in a..b,
          (γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * vhat_xx t x +
            r_tilde t x * vhat t x + r_y t x * v t x) * q₁ t x) +
        (∫ x in a..b, vhat 0 x * q₂ x) +
        (∫ t in (0 : ℝ)..T, (vhat t a * q₃_a t + vhat t b * q₃_b t)) := by rfl

/-- Directional control derivative `L_u[(s_a, s_b)]` of the 1D phase field Lagrangian:
`α ∫_0^T (u_a s_a + u_b s_b) dt - ∫_0^T (p₃_a s_a + p₃_b s_b) dt`. -/
def phaseFieldLagrangianControlDeriv1D (T α : ℝ) (u_a u_b p₃_a p₃_b s_a s_b : ℝ → ℝ) : ℝ :=
  α * (∫ t in (0 : ℝ)..T, (u_a t * s_a t + u_b t * s_b t)) -
    ∫ t in (0 : ℝ)..T, (p₃_a t * s_a t + p₃_b t * s_b t)

lemma phaseFieldLagrangianControlDeriv1D_def (T α : ℝ) (u_a u_b p₃_a p₃_b : ℝ → ℝ) :
    phaseFieldLagrangianControlDeriv1D T α u_a u_b p₃_a p₃_b = fun s_a s_b ↦
      α * (∫ t in (0 : ℝ)..T, (u_a t * s_a t + u_b t * s_b t)) -
        ∫ t in (0 : ℝ)..T, (p₃_a t * s_a t + p₃_b t * s_b t) := by rfl

@[simp, grind =]
lemma phaseFieldLagrangianControlDeriv1D_apply (T α : ℝ)
    (u_a u_b p₃_a p₃_b s_a s_b : ℝ → ℝ) :
    phaseFieldLagrangianControlDeriv1D T α u_a u_b p₃_a p₃_b s_a s_b =
      α * (∫ t in (0 : ℝ)..T, (u_a t * s_a t + u_b t * s_b t)) -
        ∫ t in (0 : ℝ)..T, (p₃_a t * s_a t + p₃_b t * s_b t) := by rfl

/-- Integration-by-parts expansion of `phaseFieldLagrangianStateDeriv1D` over `[0, T] × [a, b]`
into interior adjoint PDE residuals, initial conditions at `t = 0`, terminal conditions at
`t = T`, and endpoint boundary terms at `x = a` and `x = b`. -/
theorem phaseFieldLagrangianStateDeriv1D_eq_expanded {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b)
    {H γ ξ : ℝ} {ytilde_f : ℝ → ℝ}
    {ytilde r_y r_tilde p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx : ℝ → ℝ → ℝ}
    {p₂ p₃_a p₃_b q₂ q₃_a q₃_b : ℝ → ℝ}
    {v v_t v_x v_xx vhat vhat_t vhat_x vhat_xx : ℝ → ℝ → ℝ}
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ Icc a b))
    (hyt_f : ContinuousOn ytilde_f (Icc a b))
    (hr_y : ContinuousOn (Function.uncurry r_y) (Icc 0 T ×ˢ Icc a b))
    (hr_tilde : ContinuousOn (Function.uncurry r_tilde) (Icc 0 T ×ˢ Icc a b))
    (hv : IsSpaceTimeC2OneDim T a b v v_t v_x v_xx)
    (hvhat : IsSpaceTimeC2OneDim T a b vhat vhat_t vhat_x vhat_xx)
    (hp₁ : IsSpaceTimeC2OneDim T a b p₁ p₁_t p₁_x p₁_xx)
    (hq₁ : IsSpaceTimeC2OneDim T a b q₁ q₁_t q₁_x q₁_xx)
    (hp₂ : ContinuousOn p₂ (Icc a b)) (hq₂ : ContinuousOn q₂ (Icc a b))
    (hp₃_a : ContinuousOn p₃_a (Icc 0 T)) (hp₃_b : ContinuousOn p₃_b (Icc 0 T))
    (hq₃_a : ContinuousOn q₃_a (Icc 0 T)) (hq₃_b : ContinuousOn q₃_b (Icc 0 T)) :
    phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₂ p₃_a p₃_b q₁ q₂ q₃_a q₃_b v v_t v_xx vhat vhat_t vhat_xx =
      (∫ x in a..b, (ytilde T x - ytilde_f x - H * p₁ T x + γ * ξ ^ 2 * q₁ T x) * vhat T x) +
        (∫ t in (0 : ℝ)..T, ∫ x in a..b, (-p₁_t t x - p₁_xx t x + r_y t x * q₁ t x) * v t x) +
        (∫ x in a..b, (p₂ x - p₁ 0 x) * v 0 x) +
        (∫ t in (0 : ℝ)..T,
          (v t a * (-p₁_x t a + p₃_a t) + v t b * (p₁_x t b + p₃_b t))) -
        (∫ t in (0 : ℝ)..T, (p₁ t b * v_x t b - p₁ t a * v_x t a)) +
        (∫ x in a..b, p₁ T x * v T x) +
        (∫ t in (0 : ℝ)..T, ∫ x in a..b,
          (-γ * ξ ^ 2 * q₁_t t x - ξ ^ 2 * q₁_xx t x + H * p₁_t t x +
            r_tilde t x * q₁ t x) * vhat t x) +
        (∫ x in a..b, (H * p₁ 0 x - γ * ξ ^ 2 * q₁ 0 x + q₂ x) * vhat 0 x) -
        (∫ t in (0 : ℝ)..T, ξ ^ 2 * (q₁ t b * vhat_x t b - q₁ t a * vhat_x t a)) +
        (∫ t in (0 : ℝ)..T,
          (vhat t a * (q₃_a t - ξ ^ 2 * q₁_x t a) + vhat t b * (q₃_b t + ξ ^ 2 * q₁_x t b))) := by
  have hT_mem : T ∈ Icc (0 : ℝ) T := right_mem_Icc.mpr hT
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hI_split := spaceTime_linear_comb4 hT hab
    (uncurry_mul hv.continuousOn_dt hp₁.continuousOn_val)
    (uncurry_mul (uncurry_neg hv.continuousOn_dxx) hp₁.continuousOn_val)
    (uncurry_const_mul (-H) (uncurry_mul hvhat.continuousOn_dt hp₁.continuousOn_val))
    (continuousOn_const (c := (0 : ℝ)))
    (f₄ := fun _ _ ↦ (0 : ℝ))
    (g := fun t x ↦ (v_t t x - v_xx t x - H * vhat_t t x) * p₁ t x) fun _ _ ↦ by ring
  have hII_split := spaceTime_linear_comb4 hT hab
    (uncurry_const_mul (γ * ξ ^ 2) (uncurry_mul hvhat.continuousOn_dt hq₁.continuousOn_val))
    (uncurry_const_mul (ξ ^ 2)
      (uncurry_mul (uncurry_neg hvhat.continuousOn_dxx) hq₁.continuousOn_val))
    (uncurry_mul (uncurry_mul hr_tilde hq₁.continuousOn_val) hvhat.continuousOn_val)
    (uncurry_mul (uncurry_mul hr_y hq₁.continuousOn_val) hv.continuousOn_val)
    (g := fun t x ↦ (γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * vhat_xx t x +
      r_tilde t x * vhat t x + r_y t x * v t x) * q₁ t x) fun _ _ ↦ by ring
  have hT_grp := intervalIntegral_linear_comb4 hab
    (((continuousOn_fst_slice T hT_mem hyt).sub hyt_f).mul
      (continuousOn_fst_slice T hT_mem hvhat.continuousOn_val))
    (continuousOn_const.mul ((continuousOn_fst_slice T hT_mem hp₁.continuousOn_val).mul
      (continuousOn_fst_slice T hT_mem hvhat.continuousOn_val)))
    (continuousOn_const.mul ((continuousOn_fst_slice T hT_mem hq₁.continuousOn_val).mul
      (continuousOn_fst_slice T hT_mem hvhat.continuousOn_val)))
    continuousOn_const
    (f₁ := fun x ↦ (ytilde T x - ytilde_f x) * vhat T x)
    (f₂ := fun x ↦ (-H) * (p₁ T x * vhat T x))
    (f₃ := fun x ↦ (γ * ξ ^ 2) * (q₁ T x * vhat T x))
    (f₄ := fun _ ↦ (0 : ℝ))
    (g := fun x ↦ (ytilde T x - ytilde_f x - H * p₁ T x + γ * ξ ^ 2 * q₁ T x) * vhat T x)
    fun _ ↦ by ring
  have h0_grp := intervalIntegral_linear_comb4 hab
    (continuousOn_const.mul ((continuousOn_fst_slice 0 h0_mem hp₁.continuousOn_val).mul
      (continuousOn_fst_slice 0 h0_mem hvhat.continuousOn_val)))
    (continuousOn_const.mul ((continuousOn_fst_slice 0 h0_mem hq₁.continuousOn_val).mul
      (continuousOn_fst_slice 0 h0_mem hvhat.continuousOn_val)))
    ((continuousOn_fst_slice 0 h0_mem hvhat.continuousOn_val).mul hq₂)
    continuousOn_const
    (f₁ := fun x ↦ H * (p₁ 0 x * vhat 0 x))
    (f₂ := fun x ↦ (-(γ * ξ ^ 2)) * (q₁ 0 x * vhat 0 x))
    (f₃ := fun x ↦ vhat 0 x * q₂ x)
    (f₄ := fun _ ↦ (0 : ℝ))
    (g := fun x ↦ (H * p₁ 0 x - γ * ξ ^ 2 * q₁ 0 x + q₂ x) * vhat 0 x)
    fun _ ↦ by ring
  have hv0_eq : (∫ x in a..b, (p₂ x - p₁ 0 x) * v 0 x) =
      (∫ x in a..b, (p₁ T x * v T x - p₁ 0 x * v 0 x)) + (∫ x in a..b, v 0 x * p₂ x) -
        ∫ x in a..b, p₁ T x * v T x := by
    have i1 : IntervalIntegrable (fun x ↦ p₁ T x * v T x) volume a b :=
      ((continuousOn_fst_slice T hT_mem hp₁.continuousOn_val).mul
        (continuousOn_fst_slice T hT_mem hv.continuousOn_val)).intervalIntegrable_of_Icc hab
    have i2 : IntervalIntegrable (fun x ↦ p₁ 0 x * v 0 x) volume a b :=
      ((continuousOn_fst_slice 0 h0_mem hp₁.continuousOn_val).mul
        (continuousOn_fst_slice 0 h0_mem hv.continuousOn_val)).intervalIntegrable_of_Icc hab
    have i3 : IntervalIntegrable (fun x ↦ v 0 x * p₂ x) volume a b :=
      ((continuousOn_fst_slice 0 h0_mem hv.continuousOn_val).mul
        hp₂).intervalIntegrable_of_Icc hab
    have hs1 := intervalIntegral.integral_sub i1 i2
    have hs2 := intervalIntegral.integral_sub i3 i2
    have h0_eq : (∫ x in a..b, (v 0 x * p₂ x - p₁ 0 x * v 0 x)) =
        ∫ x in a..b, (p₂ x - p₁ 0 x) * v 0 x := intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith [hs1, hs2, h0_eq]
  have hv_bd_comb :
      (∫ t in (0 : ℝ)..T, (v t b * p₁_x t b - v t a * p₁_x t a)) +
        (∫ t in (0 : ℝ)..T, (v t a * p₃_a t + v t b * p₃_b t)) =
      ∫ t in (0 : ℝ)..T, (v t a * (-p₁_x t a + p₃_a t) + v t b * (p₁_x t b + p₃_b t)) := by
    have i1 : IntervalIntegrable (fun t ↦ v t b * p₁_x t b - v t a * p₁_x t a) volume 0 T :=
      (((continuousOn_snd_slice hb_mem hv.continuousOn_val).mul
        (continuousOn_snd_slice hb_mem hp₁.continuousOn_dx)).sub
        ((continuousOn_snd_slice ha_mem hv.continuousOn_val).mul
          (continuousOn_snd_slice ha_mem hp₁.continuousOn_dx))).intervalIntegrable_of_Icc hT
    have i2 : IntervalIntegrable (fun t ↦ v t a * p₃_a t + v t b * p₃_b t) volume 0 T :=
      (((continuousOn_snd_slice ha_mem hv.continuousOn_val).mul hp₃_a).add
        ((continuousOn_snd_slice hb_mem hv.continuousOn_val).mul
          hp₃_b)).intervalIntegrable_of_Icc hT
    rw [← intervalIntegral.integral_add i1 i2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hvhat_bd_comb :
      ξ ^ 2 * (∫ t in (0 : ℝ)..T, (vhat t b * q₁_x t b - vhat t a * q₁_x t a)) +
        (∫ t in (0 : ℝ)..T, (vhat t a * q₃_a t + vhat t b * q₃_b t)) =
      ∫ t in (0 : ℝ)..T,
        (vhat t a * (q₃_a t - ξ ^ 2 * q₁_x t a) + vhat t b * (q₃_b t + ξ ^ 2 * q₁_x t b)) := by
    have i1 : IntervalIntegrable (fun t ↦ vhat t b * q₁_x t b - vhat t a * q₁_x t a) volume 0 T :=
      (((continuousOn_snd_slice hb_mem hvhat.continuousOn_val).mul
        (continuousOn_snd_slice hb_mem hq₁.continuousOn_dx)).sub
        ((continuousOn_snd_slice ha_mem hvhat.continuousOn_val).mul
          (continuousOn_snd_slice ha_mem hq₁.continuousOn_dx))).intervalIntegrable_of_Icc hT
    have i2 : IntervalIntegrable (fun t ↦ vhat t a * q₃_a t + vhat t b * q₃_b t) volume 0 T :=
      (((continuousOn_snd_slice ha_mem hvhat.continuousOn_val).mul hq₃_a).add
        ((continuousOn_snd_slice hb_mem hvhat.continuousOn_val).mul
          hq₃_b)).intervalIntegrable_of_Icc hT
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (i1.const_mul _) i2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hv_int_comb := spaceTime_linear_comb4 hT hab
    (uncurry_neg (uncurry_mul hp₁.continuousOn_dt hv.continuousOn_val))
    (uncurry_neg (uncurry_mul hp₁.continuousOn_dxx hv.continuousOn_val))
    (uncurry_mul (uncurry_mul hr_y hq₁.continuousOn_val) hv.continuousOn_val)
    (continuousOn_const (c := (0 : ℝ)))
    (f₄ := fun _ _ ↦ (0 : ℝ))
    (g := fun t x ↦ (-p₁_t t x - p₁_xx t x + r_y t x * q₁ t x) * v t x) fun _ _ ↦ by ring
  have hvhat_int_comb := spaceTime_linear_comb4 hT hab
    (uncurry_const_mul H (uncurry_mul hp₁.continuousOn_dt hvhat.continuousOn_val))
    (uncurry_const_mul (-(γ * ξ ^ 2)) (uncurry_mul hq₁.continuousOn_dt hvhat.continuousOn_val))
    (uncurry_const_mul (-ξ ^ 2) (uncurry_mul hq₁.continuousOn_dxx hvhat.continuousOn_val))
    (uncurry_mul (uncurry_mul hr_tilde hq₁.continuousOn_val) hvhat.continuousOn_val)
    (g := fun t x ↦ (-γ * ξ ^ 2 * q₁_t t x - ξ ^ 2 * q₁_xx t x + H * p₁_t t x +
      r_tilde t x * q₁ t x) * vhat t x) fun _ _ ↦ by ring
  have i_p1vhat : IntervalIntegrable (fun x ↦ p₁ T x * vhat T x) volume a b :=
    ((continuousOn_fst_slice T hT_mem hp₁.continuousOn_val).mul
      (continuousOn_fst_slice T hT_mem hvhat.continuousOn_val)).intervalIntegrable_of_Icc hab
  have i_p1vhat0 : IntervalIntegrable (fun x ↦ p₁ 0 x * vhat 0 x) volume a b :=
    ((continuousOn_fst_slice 0 h0_mem hp₁.continuousOn_val).mul
      (continuousOn_fst_slice 0 h0_mem hvhat.continuousOn_val)).intervalIntegrable_of_Icc hab
  have i_q1vhat : IntervalIntegrable (fun x ↦ q₁ T x * vhat T x) volume a b :=
    ((continuousOn_fst_slice T hT_mem hq₁.continuousOn_val).mul
      (continuousOn_fst_slice T hT_mem hvhat.continuousOn_val)).intervalIntegrable_of_Icc hab
  have i_q1vhat0 : IntervalIntegrable (fun x ↦ q₁ 0 x * vhat 0 x) volume a b :=
    ((continuousOn_fst_slice 0 h0_mem hq₁.continuousOn_val).mul
      (continuousOn_fst_slice 0 h0_mem hvhat.continuousOn_val)).intervalIntegrable_of_Icc hab
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    intervalIntegral.integral_zero] at hI_split hII_split hT_grp h0_grp hv_int_comb hvhat_int_comb
  rw [phaseFieldLagrangianStateDeriv1D_apply, ← hI_split, ← hII_split,
    spaceTimeIBP_time_oneDim hT hab hv hp₁, spaceTimeIBP_space_oneDim hT hab hv hp₁,
    spaceTimeIBP_time_oneDim hT hab hvhat hp₁, spaceTimeIBP_time_oneDim hT hab hvhat hq₁,
    spaceTimeIBP_space_oneDim hT hab hvhat hq₁,
    intervalIntegral.integral_sub i_p1vhat i_p1vhat0,
    intervalIntegral.integral_sub i_q1vhat i_q1vhat0,
    ← hT_grp, ← hv_int_comb, hv0_eq, ← hv_bd_comb, ← hvhat_int_comb, ← h0_grp,
    ← hvhat_bd_comb, intervalIntegral.integral_const_mul]
  ring

/-- General 1D backward-in-time adjoint PDE system on `[0, T] × [a, b]` parameterized by reaction
sensitivities `r_y = -∂_y f₀` and `r_tilde = -∂_{ytilde} f₀`. -/
def IsGeneralBackwardAdjoint1D (T a b H γ ξ : ℝ) (ytilde_f : ℝ → ℝ)
    (ytilde r_y r_tilde p₁ p₁_t p₁_xx q₁ q₁_t q₁_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, p₁_t t x + p₁_xx t x = r_y t x * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, p₁ t a = 0 ∧ p₁ t b = 0) ∧
    (∀ x ∈ Ioo a b, p₁ T x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * q₁_xx t x = H * p₁_t t x + r_tilde t x * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, q₁ t a = 0 ∧ q₁ t b = 0) ∧
    (∀ x ∈ Ioo a b, q₁ T x = (1 / (γ * ξ ^ 2)) * (ytilde_f x - ytilde T x))

@[simp, grind =]
lemma isGeneralBackwardAdjoint1D_iff (T a b H γ ξ : ℝ) (ytilde_f : ℝ → ℝ)
    (ytilde r_y r_tilde p₁ p₁_t p₁_xx q₁ q₁_t q₁_xx : ℝ → ℝ → ℝ) :
    IsGeneralBackwardAdjoint1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₁_t p₁_xx q₁ q₁_t q₁_xx ↔
      (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, p₁_t t x + p₁_xx t x = r_y t x * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, p₁ t a = 0 ∧ p₁ t b = 0) ∧
        (∀ x ∈ Ioo a b, p₁ T x = 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
          γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * q₁_xx t x = H * p₁_t t x + r_tilde t x * q₁ t x) ∧
        (∀ t ∈ Icc 0 T, q₁ t a = 0 ∧ q₁ t b = 0) ∧
        (∀ x ∈ Ioo a b, q₁ T x = (1 / (γ * ξ ^ 2)) * (ytilde_f x - ytilde T x)) :=
  Iff.rfl

/-- Initial and endpoint boundary adjoint multiplier relations on `[a, b]` (with outward normal
`-1` at `x = a` and `+1` at `x = b`). -/
def IsAdjointBoundaryInitialVars1D (a b H γ ξ : ℝ) (p₁ p₁_x q₁ q₁_x : ℝ → ℝ → ℝ)
    (p₂ p₃_a p₃_b q₂ q₃_a q₃_b : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo a b, p₂ x = p₁ 0 x) ∧
    (∀ t : ℝ, p₃_a t = p₁_x t a) ∧
    (∀ t : ℝ, p₃_b t = -p₁_x t b) ∧
    (∀ x ∈ Ioo a b, q₂ x = γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x) ∧
    (∀ t : ℝ, q₃_a t = ξ ^ 2 * q₁_x t a) ∧
    (∀ t : ℝ, q₃_b t = -ξ ^ 2 * q₁_x t b)

@[simp, grind =]
lemma isAdjointBoundaryInitialVars1D_iff (a b H γ ξ : ℝ) (p₁ p₁_x q₁ q₁_x : ℝ → ℝ → ℝ)
    (p₂ p₃_a p₃_b q₂ q₃_a q₃_b : ℝ → ℝ) :
    IsAdjointBoundaryInitialVars1D a b H γ ξ p₁ p₁_x q₁ q₁_x p₂ p₃_a p₃_b q₂ q₃_a q₃_b ↔
      (∀ x ∈ Ioo a b, p₂ x = p₁ 0 x) ∧
        (∀ t : ℝ, p₃_a t = p₁_x t a) ∧
        (∀ t : ℝ, p₃_b t = -p₁_x t b) ∧
        (∀ x ∈ Ioo a b, q₂ x = γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x) ∧
        (∀ t : ℝ, q₃_a t = ξ ^ 2 * q₁_x t a) ∧
        (∀ t : ℝ, q₃_b t = -ξ ^ 2 * q₁_x t b) :=
  Iff.rfl

/-- **1D Adjoint Annihilation (General Backward System)**: whenever `(p₁, q₁)` solves
`IsGeneralBackwardAdjoint1D` and `(p₂, p₃_a, p₃_b, q₂, q₃_a, q₃_b)` satisfies
`IsAdjointBoundaryInitialVars1D` (with `γ ≠ 0`, `ξ ≠ 0`), the directional state derivative
`phaseFieldLagrangianStateDeriv1D` vanishes for every `C^{1,2}` variation `(v, vhat)`. -/
theorem phaseFieldLagrangianStateDeriv1D_eq_zero_of_generalBackwardAdjoint {T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) {H γ ξ : ℝ} (hγ : γ ≠ 0) (hξ : ξ ≠ 0)
    {ytilde_f : ℝ → ℝ}
    {ytilde r_y r_tilde p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx : ℝ → ℝ → ℝ}
    {p₂ p₃_a p₃_b q₂ q₃_a q₃_b : ℝ → ℝ}
    {v v_t v_x v_xx vhat vhat_t vhat_x vhat_xx : ℝ → ℝ → ℝ}
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ Icc a b))
    (hyt_f : ContinuousOn ytilde_f (Icc a b))
    (hr_y : ContinuousOn (Function.uncurry r_y) (Icc 0 T ×ˢ Icc a b))
    (hr_tilde : ContinuousOn (Function.uncurry r_tilde) (Icc 0 T ×ˢ Icc a b))
    (hv : IsSpaceTimeC2OneDim T a b v v_t v_x v_xx)
    (hvhat : IsSpaceTimeC2OneDim T a b vhat vhat_t vhat_x vhat_xx)
    (hp₁ : IsSpaceTimeC2OneDim T a b p₁ p₁_t p₁_x p₁_xx)
    (hq₁ : IsSpaceTimeC2OneDim T a b q₁ q₁_t q₁_x q₁_xx)
    (hadj : IsGeneralBackwardAdjoint1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
      p₁ p₁_t p₁_xx q₁ q₁_t q₁_xx)
    (hvars : IsAdjointBoundaryInitialVars1D a b H γ ξ p₁ p₁_x q₁ q₁_x
      p₂ p₃_a p₃_b q₂ q₃_a q₃_b) :
    phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
      p₁ p₂ p₃_a p₃_b q₁ q₂ q₃_a q₃_b v v_t v_xx vhat vhat_t vhat_xx = 0 := by
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT
  have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
  obtain ⟨hp_pde, hp_bc, hp_term, hq_pde, hq_bc, hq_term⟩ := hadj
  obtain ⟨hp2, hp3a, hp3b, hq2, hq3a, hq3b⟩ := hvars
  have hp2_congr : (∫ x in a..b, v 0 x * p₂ x) = ∫ x in a..b, v 0 x * p₁ 0 x :=
    intervalIntegral_congr_Ioo hab fun x hx ↦ by rw [hp2 x hx]
  have hq2_congr : (∫ x in a..b, vhat 0 x * q₂ x) =
      ∫ x in a..b, vhat 0 x * (γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x) :=
    intervalIntegral_congr_Ioo hab fun x hx ↦ by rw [hq2 x hx]
  have hp₂_c : ContinuousOn (fun x ↦ p₁ 0 x) (Icc a b) :=
    continuousOn_fst_slice 0 h0_mem hp₁.continuousOn_val
  have hq₂_c : ContinuousOn (fun x ↦ γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x) (Icc a b) :=
    (continuousOn_const.mul (continuousOn_fst_slice 0 h0_mem hq₁.continuousOn_val)).sub
      (continuousOn_const.mul hp₂_c)
  have hp3a_c : ContinuousOn p₃_a (Icc 0 T) :=
    (continuousOn_snd_slice ha_mem hp₁.continuousOn_dx).congr fun t _ ↦ hp3a t
  have hp3b_c : ContinuousOn p₃_b (Icc 0 T) :=
    (continuousOn_snd_slice hb_mem hp₁.continuousOn_dx).neg.congr fun t _ ↦ hp3b t
  have hq3a_c : ContinuousOn q₃_a (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_snd_slice ha_mem hq₁.continuousOn_dx)).congr
      fun t _ ↦ hq3a t
  have hq3b_c : ContinuousOn q₃_b (Icc 0 T) :=
    ((continuousOn_const (c := ξ ^ 2)).mul
      (continuousOn_snd_slice hb_mem hq₁.continuousOn_dx)).neg.congr
      fun t _ ↦ by dsimp only [Pi.neg_apply, Pi.mul_apply]; rw [hq3b t]; ring
  have hcongr_deriv : phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ p₂ p₃_a p₃_b q₁ q₂ q₃_a q₃_b v v_t v_xx vhat vhat_t vhat_xx =
      phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
        p₁ (fun x ↦ p₁ 0 x) p₃_a p₃_b q₁ (fun x ↦ γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x)
        q₃_a q₃_b v v_t v_xx vhat vhat_t vhat_xx := by
    simp only [phaseFieldLagrangianStateDeriv1D_apply, hp2_congr, hq2_congr]
  rw [hcongr_deriv, phaseFieldLagrangianStateDeriv1D_eq_expanded hT hab hyt hyt_f hr_y hr_tilde
    hv hvhat hp₁ hq₁ hp₂_c hq₂_c hp3a_c hp3b_c hq3a_c hq3b_c]
  have hgx : γ * ξ ^ 2 ≠ 0 := mul_ne_zero hγ (pow_ne_zero 2 hξ)
  have ht1 : (∫ x in a..b,
      (ytilde T x - ytilde_f x - H * p₁ T x + γ * ξ ^ 2 * q₁ T x) * vhat T x) = 0 :=
    intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ by
      rw [hp_term x hx, hq_term x hx]
      have hmul : γ * ξ ^ 2 * ((1 / (γ * ξ ^ 2)) * (ytilde_f x - ytilde T x)) =
          ytilde_f x - ytilde T x := by field_simp [hgx]
      rw [hmul]; ring
  have ht2 : (∫ t in (0 : ℝ)..T, ∫ x in a..b,
      (-p₁_t t x - p₁_xx t x + r_y t x * q₁ t x) * v t x) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦
      intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ by
        have hpde := hp_pde t ht x hx
        have hzero : -p₁_t t x - p₁_xx t x + r_y t x * q₁ t x = 0 := by linarith
        rw [hzero, zero_mul]
  have ht3 : (∫ x in a..b, (p₁ 0 x - p₁ 0 x) * v 0 x) = 0 := by simp
  have ht4 : (∫ t in (0 : ℝ)..T,
      (v t a * (-p₁_x t a + p₃_a t) + v t b * (p₁_x t b + p₃_b t))) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t _ ↦ by rw [hp3a t, hp3b t]; ring
  have ht5 : (∫ t in (0 : ℝ)..T, (p₁ t b * v_x t b - p₁ t a * v_x t a)) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ by
      have ⟨ha, hb⟩ := hp_bc t (Ioo_subset_Icc_self ht); rw [ha, hb]; ring
  have ht6 : (∫ x in a..b, p₁ T x * v T x) = 0 :=
    intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ by rw [hp_term x hx, zero_mul]
  have ht7 : (∫ t in (0 : ℝ)..T, ∫ x in a..b,
      (-γ * ξ ^ 2 * q₁_t t x - ξ ^ 2 * q₁_xx t x + H * p₁_t t x +
        r_tilde t x * q₁ t x) * vhat t x) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦
      intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ by
        have hpde := hq_pde t ht x hx
        have hzero : -γ * ξ ^ 2 * q₁_t t x - ξ ^ 2 * q₁_xx t x + H * p₁_t t x +
            r_tilde t x * q₁ t x = 0 := by linarith
        rw [hzero, zero_mul]
  have ht8 : (∫ x in a..b,
      (H * p₁ 0 x - γ * ξ ^ 2 * q₁ 0 x + (γ * ξ ^ 2 * q₁ 0 x - H * p₁ 0 x)) * vhat 0 x) = 0 :=
    intervalIntegral_eq_zero_of_forall_Ioo hab fun _ _ ↦ by ring
  have ht9 : (∫ t in (0 : ℝ)..T, ξ ^ 2 * (q₁ t b * vhat_x t b - q₁ t a * vhat_x t a)) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ by
      have ⟨ha, hb⟩ := hq_bc t (Ioo_subset_Icc_self ht); rw [ha, hb]; ring
  have ht10 : (∫ t in (0 : ℝ)..T,
      (vhat t a * (q₃_a t - ξ ^ 2 * q₁_x t a) + vhat t b * (q₃_b t + ξ ^ 2 * q₁_x t b))) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t _ ↦ by rw [hq3a t, hq3b t]; ring
  rw [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10]
  ring

/-- 1D backward-in-time adjoint system for `linearReaction β ξ y_mt`
(–). -/
def IsLinearBackwardAdjoint1D (T a b H γ β ξ : ℝ) (ytilde_f : ℝ → ℝ)
    (ytilde p₁ p₁_t p₁_xx q₁ q₁_t q₁_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, p₁_t t x + p₁_xx t x = β * ξ * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, p₁ t a = 0 ∧ p₁ t b = 0) ∧
    (∀ x ∈ Ioo a b, p₁ T x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * q₁_xx t x =
        H * p₁_t t x + (3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2) * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, q₁ t a = 0 ∧ q₁ t b = 0) ∧
    (∀ x ∈ Ioo a b, q₁ T x = (1 / (γ * ξ ^ 2)) * (ytilde_f x - ytilde T x))

/-- 1D forward-in-time transformed adjoint system for `linearReaction β ξ y_mt`
(–),
with `p(t, x) = p₁(T - t, x)`, `q(t, x) = q₁(T - t, x)`, and `ztilde(t, x) = ytilde(T - t, x)`. -/
def IsLinearForwardAdjoint1D (T a b H γ β ξ : ℝ) (ytilde_f : ℝ → ℝ)
    (ytilde p p_t p_xx q q_t q_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, p_t t x = p_xx t x - β * ξ * q t x) ∧
    (∀ t ∈ Icc 0 T, p t a = 0 ∧ p t b = 0) ∧
    (∀ x ∈ Ioo a b, p 0 x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      γ * ξ ^ 2 * q_t t x = ξ ^ 2 * q_xx t x + H * p_t t x -
        3 * ytilde (T - t) x ^ 2 * q t x + 3 * ytilde (T - t) x * q t x - (1 / 2) * q t x) ∧
    (∀ t ∈ Icc 0 T, q t a = 0 ∧ q t b = 0) ∧
    (∀ x ∈ Ioo a b, q 0 x = (1 / (γ * ξ ^ 2)) * (ytilde_f x - ytilde T x))

/-- Exact 1D backward-in-time adjoint system for `sigmoidReaction β ξ y_mt ε₀ ε₁`. -/
def IsSigmoidBackwardAdjoint1D (T a b H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : ℝ → ℝ)
    (y ytilde p₁ p₁_t p₁_xx q₁ q₁_t q₁_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      p₁_t t x + p₁_xx t x =
        β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x) * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, p₁ t a = 0 ∧ p₁ t b = 0) ∧
    (∀ x ∈ Ioo a b, p₁ T x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * q₁_xx t x =
        H * p₁_t t x + sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x) * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, q₁ t a = 0 ∧ q₁ t b = 0) ∧
    (∀ x ∈ Ioo a b, q₁ T x = (1 / (γ * ξ ^ 2)) * (ytilde_f x - ytilde T x))

/-- Exact 1D forward-in-time transformed adjoint system for `sigmoidReaction β ξ y_mt ε₀ ε₁`,
with `z(t, x) = y(T - t, x)` and `ztilde(t, x) = ytilde(T - t, x)`. -/
def IsSigmoidForwardAdjoint1D (T a b H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : ℝ → ℝ)
    (y ytilde p p_t p_xx q q_t q_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      p_t t x = p_xx t x -
        β * ξ * (ytilde (T - t) x - ytilde (T - t) x ^ 2) *
          sigmoidLimiter ε₀ ε₁ (ytilde (T - t) x) * q t x) ∧
    (∀ t ∈ Icc 0 T, p t a = 0 ∧ p t b = 0) ∧
    (∀ x ∈ Ioo a b, p 0 x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      γ * ξ ^ 2 * q_t t x = ξ ^ 2 * q_xx t x + H * p_t t x -
        sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y (T - t) x) (ytilde (T - t) x) * q t x) ∧
    (∀ t ∈ Icc 0 T, q t a = 0 ∧ q t b = 0) ∧
    (∀ x ∈ Ioo a b, q 0 x = (1 / (γ * ξ ^ 2)) * (ytilde_f x - ytilde T x))

/-- The paper's printed 1D backward-in-time sigmoid adjoint system
(– transformed back to
`t`), which uses the erroneous `ytilde`-coefficient
`(3 ztilde² - 3 ztilde + 1/2) + β (z - y_mt) (Σ + ztilde Σ' - 2 ztilde Σ - ztilde² Σ')`. -/
def IsPaperSigmoidBackwardAdjoint1D (T a b H γ β ξ y_mt ε₀ ε₁ : ℝ) (ytilde_f : ℝ → ℝ)
    (y ytilde p₁ p₁_t p₁_xx q₁ q₁_t q₁_xx : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      p₁_t t x + p₁_xx t x =
        β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x) * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, p₁ t a = 0 ∧ p₁ t b = 0) ∧
    (∀ x ∈ Ioo a b, p₁ T x = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      γ * ξ ^ 2 * q₁_t t x + ξ ^ 2 * q₁_xx t x =
        H * p₁_t t x +
          ((3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2) +
            β * (y t x - y_mt) *
              (sigmoidLimiter ε₀ ε₁ (ytilde t x) +
                ytilde t x * sigmoidLimiterDeriv ε₀ ε₁ (ytilde t x) -
                2 * ytilde t x * sigmoidLimiter ε₀ ε₁ (ytilde t x) -
                ytilde t x ^ 2 * sigmoidLimiterDeriv ε₀ ε₁ (ytilde t x))) * q₁ t x) ∧
    (∀ t ∈ Icc 0 T, q₁ t a = 0 ∧ q₁ t b = 0) ∧
    (∀ x ∈ Ioo a b, q₁ T x = (1 / (γ * ξ ^ 2)) * (ytilde_f x - ytilde T x))

/-- **1D Adjoint Annihilation (Linear Forward System)**: solving the forward-in-time transformed
linear adjoint system `IsLinearForwardAdjoint1D` and setting `p₁(t) = p(T - t)`, `q₁(t) = q(T - t)`
annihilates `phaseFieldLagrangianStateDeriv1D` for every `C^{1,2}` variation `(v, vhat)`. -/
theorem phaseFieldLagrangianStateDeriv1D_eq_zero_of_linearForwardAdjoint {T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) {H γ β ξ : ℝ} (hγ : γ ≠ 0) (hξ : ξ ≠ 0)
    {ytilde_f : ℝ → ℝ}
    {ytilde p p_t p_x p_xx q q_t q_x q_xx : ℝ → ℝ → ℝ}
    {p₂ p₃_a p₃_b q₂ q₃_a q₃_b : ℝ → ℝ}
    {v v_t v_x v_xx vhat vhat_t vhat_x vhat_xx : ℝ → ℝ → ℝ}
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ Icc a b))
    (hyt_f : ContinuousOn ytilde_f (Icc a b))
    (hv : IsSpaceTimeC2OneDim T a b v v_t v_x v_xx)
    (hvhat : IsSpaceTimeC2OneDim T a b vhat vhat_t vhat_x vhat_xx)
    (hp : IsSpaceTimeC2OneDim T a b p p_t p_x p_xx)
    (hq : IsSpaceTimeC2OneDim T a b q q_t q_x q_xx)
    (hadj : IsLinearForwardAdjoint1D T a b H γ β ξ ytilde_f ytilde p p_t p_xx q q_t q_xx)
    (hvars : IsAdjointBoundaryInitialVars1D a b H γ ξ
      (fun t x ↦ p (T - t) x) (fun t x ↦ p_x (T - t) x)
      (fun t x ↦ q (T - t) x) (fun t x ↦ q_x (T - t) x)
      p₂ p₃_a p₃_b q₂ q₃_a q₃_b) :
    phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde
      (fun _ _ ↦ β * ξ) (fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
      (fun t x ↦ p (T - t) x) p₂ p₃_a p₃_b (fun t x ↦ q (T - t) x) q₂ q₃_a q₃_b
      v v_t v_xx vhat vhat_t vhat_xx = 0 := by
  obtain ⟨hp_pde, hp_bc, hp_ic, hq_pde, hq_bc, hq_ic⟩ := hadj
  have hrev_Ioo : ∀ {t : ℝ}, t ∈ Ioo 0 T → T - t ∈ Ioo 0 T := fun ⟨ht0, htT⟩ ↦
    ⟨sub_pos.mpr htT, sub_lt_self T ht0⟩
  have hrev_Icc : ∀ {t : ℝ}, t ∈ Icc 0 T → T - t ∈ Icc 0 T := fun ⟨ht0, htT⟩ ↦
    ⟨sub_nonneg.mpr htT, sub_le_self T ht0⟩
  have hr_tilde_c : ContinuousOn
      (Function.uncurry fun t x ↦ 3 * ytilde t x ^ 2 - 3 * ytilde t x + 1 / 2)
      (Icc 0 T ×ˢ Icc a b) :=
    ((continuousOn_const.mul (hyt.pow 2)).sub (continuousOn_const.mul hyt)).add continuousOn_const
  refine phaseFieldLagrangianStateDeriv1D_eq_zero_of_generalBackwardAdjoint hT hab hγ hξ
    hyt hyt_f continuousOn_const hr_tilde_c hv hvhat hp.timeRev hq.timeRev
    ⟨fun t ht x hx ↦ ?_, fun t ht ↦ hp_bc (T - t) (hrev_Icc ht),
      fun x hx ↦ by simpa [sub_self] using hp_ic x hx,
      fun t ht x hx ↦ ?_, fun t ht ↦ hq_bc (T - t) (hrev_Icc ht),
      fun x hx ↦ by simpa [sub_self] using hq_ic x hx⟩ hvars
  · have h := hp_pde (T - t) (hrev_Ioo ht) x hx; linarith
  · have h := hq_pde (T - t) (hrev_Ioo ht) x hx; rw [sub_sub_cancel] at h; linarith

/-- **1D Adjoint Annihilation (Exact Sigmoid Forward System)**: solving the forward-in-time
exact sigmoid adjoint system `IsSigmoidForwardAdjoint1D` (with `ε₀ < ε₁`) and setting
`p₁(t) = p(T - t)`, `q₁(t) = q(T - t)` annihilates `phaseFieldLagrangianStateDeriv1D` for every
`C^{1,2}` variation `(v, vhat)`. -/
theorem phaseFieldLagrangianStateDeriv1D_eq_zero_of_sigmoidForwardAdjoint {T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) {H γ β ξ y_mt ε₀ ε₁ : ℝ}
    (hγ : γ ≠ 0) (hξ : ξ ≠ 0) (hε : ε₀ < ε₁)
    {ytilde_f : ℝ → ℝ}
    {y ytilde p p_t p_x p_xx q q_t q_x q_xx : ℝ → ℝ → ℝ}
    {p₂ p₃_a p₃_b q₂ q₃_a q₃_b : ℝ → ℝ}
    {v v_t v_x v_xx vhat vhat_t vhat_x vhat_xx : ℝ → ℝ → ℝ}
    (hy : ContinuousOn (Function.uncurry y) (Icc 0 T ×ˢ Icc a b))
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ Icc a b))
    (hyt_f : ContinuousOn ytilde_f (Icc a b))
    (hv : IsSpaceTimeC2OneDim T a b v v_t v_x v_xx)
    (hvhat : IsSpaceTimeC2OneDim T a b vhat vhat_t vhat_x vhat_xx)
    (hp : IsSpaceTimeC2OneDim T a b p p_t p_x p_xx)
    (hq : IsSpaceTimeC2OneDim T a b q q_t q_x q_xx)
    (hadj : IsSigmoidForwardAdjoint1D T a b H γ β ξ y_mt ε₀ ε₁ ytilde_f
      y ytilde p p_t p_xx q q_t q_xx)
    (hvars : IsAdjointBoundaryInitialVars1D a b H γ ξ
      (fun t x ↦ p (T - t) x) (fun t x ↦ p_x (T - t) x)
      (fun t x ↦ q (T - t) x) (fun t x ↦ q_x (T - t) x)
      p₂ p₃_a p₃_b q₂ q₃_a q₃_b) :
    phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde
      (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      (fun t x ↦ p (T - t) x) p₂ p₃_a p₃_b (fun t x ↦ q (T - t) x) q₂ q₃_a q₃_b
      v v_t v_xx vhat vhat_t vhat_xx = 0 := by
  obtain ⟨hp_pde, hp_bc, hp_ic, hq_pde, hq_bc, hq_ic⟩ := hadj
  have hrev_Ioo : ∀ {t : ℝ}, t ∈ Ioo 0 T → T - t ∈ Ioo 0 T := fun ⟨ht0, htT⟩ ↦
    ⟨sub_pos.mpr htT, sub_lt_self T ht0⟩
  have hrev_Icc : ∀ {t : ℝ}, t ∈ Icc 0 T → T - t ∈ Icc 0 T := fun ⟨ht0, htT⟩ ↦
    ⟨sub_nonneg.mpr htT, sub_le_self T ht0⟩
  have hsig_c : ContinuousOn (Function.uncurry fun t x ↦ sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (Icc 0 T ×ˢ Icc a b) :=
    (contDiff_one_sigmoidLimiter hε).continuous.continuousOn.comp hyt (mapsTo_univ _ _)
  have hdsig_c : ContinuousOn (Function.uncurry fun t x ↦ sigmoidLimiterDeriv ε₀ ε₁ (ytilde t x))
      (Icc 0 T ×ˢ Icc a b) :=
    (continuous_sigmoidLimiterDeriv ε₀ ε₁).continuousOn.comp hyt (mapsTo_univ _ _)
  have hr_y_c : ContinuousOn
      (Function.uncurry fun t x ↦
        β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (Icc 0 T ×ˢ Icc a b) :=
    (continuousOn_const.mul (hyt.sub (hyt.pow 2))).mul hsig_c
  have hr_tilde_c : ContinuousOn
      (Function.uncurry fun t x ↦
        sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      (Icc 0 T ×ˢ Icc a b) := by
    have heq : (Function.uncurry fun t x ↦
          sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x)) =
        Function.uncurry fun t x ↦ (6 * ytilde t x ^ 2 - 6 * ytilde t x + 1) +
          β * ξ * (y t x - y_mt) *
            (sigmoidLimiter ε₀ ε₁ (ytilde t x) +
              ytilde t x * sigmoidLimiterDeriv ε₀ ε₁ (ytilde t x) -
              2 * ytilde t x * sigmoidLimiter ε₀ ε₁ (ytilde t x) -
              ytilde t x ^ 2 * sigmoidLimiterDeriv ε₀ ε₁ (ytilde t x)) := by
      ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, sigmoidReactionTildeNegDeriv_apply]
    rw [heq]
    exact (((continuousOn_const.mul (hyt.pow 2)).sub (continuousOn_const.mul hyt)).add
      continuousOn_const).add
      ((continuousOn_const.mul (hy.sub continuousOn_const)).mul
        (((hsig_c.add (hyt.mul hdsig_c)).sub ((continuousOn_const.mul hyt).mul hsig_c)).sub
          ((hyt.pow 2).mul hdsig_c)))
  refine phaseFieldLagrangianStateDeriv1D_eq_zero_of_generalBackwardAdjoint hT hab hγ hξ
    hyt hyt_f hr_y_c hr_tilde_c hv hvhat hp.timeRev hq.timeRev
    ⟨fun t ht x hx ↦ ?_, fun t ht ↦ hp_bc (T - t) (hrev_Icc ht),
      fun x hx ↦ by simpa [sub_self] using hp_ic x hx,
      fun t ht x hx ↦ ?_, fun t ht ↦ hq_bc (T - t) (hrev_Icc ht),
      fun x hx ↦ by simpa [sub_self] using hq_ic x hx⟩ hvars
  · have h := hp_pde (T - t) (hrev_Ioo ht) x hx; rw [sub_sub_cancel] at h; linarith
  · have h := hq_pde (T - t) (hrev_Ioo ht) x hx; rw [sub_sub_cancel] at h; linarith

/-- **1D Reduced Gradient Identity**: if `(v, vhat)` solves the linearized state sensitivity
equations in control direction `(s_a, s_b)` and `(p₁, q₁, p₂, p₃_a, p₃_b, q₂, q₃_a, q₃_b)` solves
the backward adjoint system `IsGeneralBackwardAdjoint1D` + `IsAdjointBoundaryInitialVars1D`, then
the terminal tracking sensitivity equals `-∫_0^T (p₃_a(t) s_a(t) + p₃_b(t) s_b(t)) dt` (so the
full directional reduced gradient `Ĵ'(u)[(s_a, s_b)]` equals
`phaseFieldLagrangianControlDeriv1D T α u_a u_b p₃_a p₃_b s_a s_b`). -/
theorem terminalCostSensitivity1D_eq_neg_boundary_of_adjoint {T a b : ℝ}
    (hT : 0 ≤ T) (hab : a ≤ b) {H γ ξ : ℝ} (hγ : γ ≠ 0) (hξ : ξ ≠ 0)
    {ytilde_f s_a s_b : ℝ → ℝ}
    {ytilde r_y r_tilde p₁ p₁_t p₁_x p₁_xx q₁ q₁_t q₁_x q₁_xx : ℝ → ℝ → ℝ}
    {p₂ p₃_a p₃_b q₂ q₃_a q₃_b : ℝ → ℝ}
    {v v_t v_x v_xx vhat vhat_t vhat_x vhat_xx : ℝ → ℝ → ℝ}
    (hyt : ContinuousOn (Function.uncurry ytilde) (Icc 0 T ×ˢ Icc a b))
    (hyt_f : ContinuousOn ytilde_f (Icc a b))
    (hr_y : ContinuousOn (Function.uncurry r_y) (Icc 0 T ×ˢ Icc a b))
    (hr_tilde : ContinuousOn (Function.uncurry r_tilde) (Icc 0 T ×ˢ Icc a b))
    (hv : IsSpaceTimeC2OneDim T a b v v_t v_x v_xx)
    (hvhat : IsSpaceTimeC2OneDim T a b vhat vhat_t vhat_x vhat_xx)
    (hp₁ : IsSpaceTimeC2OneDim T a b p₁ p₁_t p₁_x p₁_xx)
    (hq₁ : IsSpaceTimeC2OneDim T a b q₁ q₁_t q₁_x q₁_xx)
    (hadj : IsGeneralBackwardAdjoint1D T a b H γ ξ ytilde_f ytilde r_y r_tilde
      p₁ p₁_t p₁_xx q₁ q₁_t q₁_xx)
    (hvars : IsAdjointBoundaryInitialVars1D a b H γ ξ p₁ p₁_x q₁ q₁_x
      p₂ p₃_a p₃_b q₂ q₃_a q₃_b)
    (hsens1 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b, v_t t x - v_xx t x - H * vhat_t t x = 0)
    (hsens2 : ∀ x ∈ Ioo a b, v 0 x = 0)
    (hsens3 : ∀ t ∈ Icc 0 T, v t a = s_a t ∧ v t b = s_b t)
    (hsens4 : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ioo a b,
      γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * vhat_xx t x +
        r_tilde t x * vhat t x + r_y t x * v t x = 0)
    (hsens5 : ∀ x ∈ Ioo a b, vhat 0 x = 0)
    (hsens6 : ∀ t ∈ Icc 0 T, vhat t a = 0 ∧ vhat t b = 0) :
    (∫ x in a..b, (ytilde T x - ytilde_f x) * vhat T x) =
      -∫ t in (0 : ℝ)..T, (p₃_a t * s_a t + p₃_b t * s_b t) := by
  have hann := phaseFieldLagrangianStateDeriv1D_eq_zero_of_generalBackwardAdjoint hT hab hγ hξ
    hyt hyt_f hr_y hr_tilde hv hvhat hp₁ hq₁ hadj hvars
  rw [phaseFieldLagrangianStateDeriv1D_apply] at hann
  have ht1 : (∫ t in (0 : ℝ)..T, ∫ x in a..b, (v_t t x - v_xx t x - H * vhat_t t x) * p₁ t x) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦
      intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦
        mul_eq_zero_of_left (hsens1 t ht x hx) _
  have ht2 : (∫ x in a..b, v 0 x * p₂ x) = 0 :=
    intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ mul_eq_zero_of_left (hsens2 x hx) _
  have ht3 : (∫ t in (0 : ℝ)..T, (v t a * p₃_a t + v t b * p₃_b t)) =
      ∫ t in (0 : ℝ)..T, (p₃_a t * s_a t + p₃_b t * s_b t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      have ⟨ha, hb⟩ := hsens3 t (Set.uIcc_of_le hT ▸ ht); rw [ha, hb]; ring
  have ht4 : (∫ t in (0 : ℝ)..T, ∫ x in a..b,
      (γ * ξ ^ 2 * vhat_t t x - ξ ^ 2 * vhat_xx t x +
        r_tilde t x * vhat t x + r_y t x * v t x) * q₁ t x) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦
      intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦
        mul_eq_zero_of_left (hsens4 t ht x hx) _
  have ht5 : (∫ x in a..b, vhat 0 x * q₂ x) = 0 :=
    intervalIntegral_eq_zero_of_forall_Ioo hab fun x hx ↦ mul_eq_zero_of_left (hsens5 x hx) _
  have ht6 : (∫ t in (0 : ℝ)..T, (vhat t a * q₃_a t + vhat t b * q₃_b t)) = 0 :=
    intervalIntegral_eq_zero_of_Ioo hT fun t ht ↦ by
      have ⟨ha, hb⟩ := hsens6 t (Ioo_subset_Icc_self ht); rw [ha, hb]; ring
  rw [ht1, ht2, ht3, ht4, ht5, ht6] at hann
  linarith

end OneDimLagrangianAndAdjoint

section SigmoidAdjointErratumCounterexample

private lemma isSpaceTimeC2OneDim_zero (T a b : ℝ) :
    IsSpaceTimeC2OneDim T a b (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  (isSpaceTimeC2OneDim_iff T a b _ _ _ _).mpr
    ⟨fun _ _ _ _ ↦ hasDerivAt_const _ _, fun _ _ _ _ ↦ hasDerivAt_const _ _,
      fun _ _ _ _ ↦ hasDerivAt_const _ _, continuousOn_const, continuousOn_const,
      continuousOn_const, continuousOn_const⟩

private lemma isSpaceTimeC2OneDim_expSinMode (μ : ℝ) :
    IsSpaceTimeC2OneDim 1 0 1
      (fun t x ↦ Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x))
      (fun t x ↦ μ * Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x))
      (fun t x ↦ Real.pi * Real.exp (μ * (t - 1)) * Real.cos (Real.pi * x))
      (fun t x ↦ -(Real.pi ^ 2) * Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x)) := by
  refine (isSpaceTimeC2OneDim_iff 1 0 1 _ _ _ _).mpr
    ⟨fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_, fun t _ x _ ↦ ?_, ?_, ?_, ?_, ?_⟩
  · exact (((Real.hasDerivAt_sin (Real.pi * x)).comp x
      ((hasDerivAt_id' x).const_mul Real.pi)).const_mul (Real.exp (μ * (t - 1)))).congr_deriv
      (by ring)
  · exact (((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id' x).const_mul Real.pi)).const_mul
      (Real.pi * Real.exp (μ * (t - 1)))).congr_deriv (by ring)
  · exact (((Real.hasDerivAt_exp (μ * (t - 1))).comp t
      (((hasDerivAt_id' t).sub_const 1).const_mul μ)).mul_const
      (Real.sin (Real.pi * x))).congr_deriv (by ring)
  · exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_const))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd))).continuousOn
  · exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_const))))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd))).continuousOn
  · exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_const))))).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_snd))).continuousOn
  · exact (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_fst.sub continuous_const))))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_snd))).continuousOn

private lemma expSinMode_vars_and_bcs (μ : ℝ) :
    let q₁ : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x)
    let q₁_x : ℝ → ℝ → ℝ := fun t x ↦ Real.pi * Real.exp (μ * (t - 1)) * Real.cos (Real.pi * x)
    (∀ t : ℝ, q₁ t 0 = 0 ∧ q₁ t 1 = 0) ∧
    (∀ x : ℝ, q₁ 1 x = (1 / (1 * (1 / 4 : ℝ) ^ 2)) *
      ((1 + (1 / 16 : ℝ) * Real.sin (Real.pi * x)) - 1)) ∧
    IsAdjointBoundaryInitialVars1D 0 1 1 1 (1 / 4) (fun _ _ ↦ 0) (fun _ _ ↦ 0) q₁ q₁_x
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun x ↦ (1 / 16 : ℝ) * q₁ 0 x)
      (fun t ↦ (1 / 16 : ℝ) * q₁_x t 0)
      (fun t ↦ -((1 / 16 : ℝ) * q₁_x t 1)) := by
  intro q₁ q₁_x
  refine ⟨fun t ↦ ⟨by dsimp only [q₁]; simp, by dsimp only [q₁]; simp⟩,
    fun x ↦ by
      dsimp only [q₁]; simp only [sub_self, mul_zero, Real.exp_zero, one_mul]; ring,
    ⟨fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by ring,
      fun _ _ ↦ by dsimp only; ring, fun _ ↦ by dsimp only; ring,
      fun _ ↦ by dsimp only; ring⟩⟩

private lemma integral_sin_pi_sq :
    (∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 2) = 1 / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * Real.pi * x) / (4 * Real.pi)
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (Real.pi * x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s) / (4 * Real.pi))
        ((Real.cos (2 * Real.pi * x) * (2 * Real.pi * 1)) / (4 * Real.pi)) x :=
      ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
        ((hasDerivAt_id' x).const_mul (2 * Real.pi))).div_const (4 * Real.pi)
    refine (h1.fun_sub h2).congr_deriv ?_
    have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      have hc2 := Real.cos_two_mul (Real.pi * x)
      have hs2 := Real.sin_sq_add_cos_sq (Real.pi * x)
      have harg : 2 * (Real.pi * x) = 2 * Real.pi * x := by ring
      rw [harg] at hc2; linarith
    rw [hcos]; field_simp [hpi]; ring
  have hcont : ContinuousOn (fun x ↦ Real.sin (Real.pi * x) ^ 2) (Set.uIcc 0 1) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  dsimp only [F]
  have hsin2 : Real.sin (2 * Real.pi * 1) = 0 := by simp
  rw [hsin2]; simp

private lemma integral_neg_expSinMode_sq {μ : ℝ} (hμ : μ ≠ 0) :
    (∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      -(Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x)) *
        (Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x))) =
      -((1 - Real.exp (-2 * μ)) / (4 * μ)) := by
  have hinner : ∀ t : ℝ, (∫ x in (0 : ℝ)..1,
      -(Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x)) *
        (Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x))) =
      -(Real.exp (2 * μ * (t - 1)) / 2) := fun t ↦ by
    have hcongr : (∫ x in (0 : ℝ)..1,
          -(Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x)) *
            (Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x))) =
        ∫ x in (0 : ℝ)..1, (-Real.exp (2 * μ * (t - 1))) * Real.sin (Real.pi * x) ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by
        have hexp : Real.exp (μ * (t - 1)) * Real.exp (μ * (t - 1)) =
            Real.exp (2 * μ * (t - 1)) := by rw [← Real.exp_add]; congr 1; ring
        calc -(Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x)) *
              (Real.exp (μ * (t - 1)) * Real.sin (Real.pi * x))
            = -(Real.exp (μ * (t - 1)) * Real.exp (μ * (t - 1))) * Real.sin (Real.pi * x) ^ 2 := by
              ring
          _ = (-Real.exp (2 * μ * (t - 1))) * Real.sin (Real.pi * x) ^ 2 := by rw [hexp]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin_pi_sq]; ring
  simp_rw [hinner]
  let G : ℝ → ℝ := fun t ↦ -(Real.exp (2 * μ * (t - 1)) / (4 * μ))
  have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (-(Real.exp (2 * μ * (t - 1)) / 2)) t := by
    intro t _
    have hexp := (Real.hasDerivAt_exp (2 * μ * (t - 1))).comp t
      (((hasDerivAt_id' t).sub_const 1).const_mul (2 * μ))
    refine ((hexp.div_const (4 * μ)).neg).congr_deriv ?_
    field_simp [hμ]; ring
  have hcont : ContinuousOn (fun t ↦ -(Real.exp (2 * μ * (t - 1)) / 2)) (Set.uIcc 0 1) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).div_const 2).neg.continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hcont.intervalIntegrable]
  dsimp only [G]
  have h1 : 2 * μ * ((1 : ℝ) - 1) = 0 := by ring
  have h0 : 2 * μ * ((0 : ℝ) - 1) = -2 * μ := by ring
  rw [h1, h0, Real.exp_zero]; ring

/-- **Smooth 1D PDE Counterexample to the Printed Sigmoid Adjoint System**: on `[0, 1] × [0, 1]`
with physical Table 1/2 parameters
`H = 1`, `γ = 1`, `β = 4`, `ξ = 1 / 4`, `y_mt = 1 / 2`, `ε₀ = 0`, `ε₁ = 1 / 5`, the constant
undercooled crystal `(y, ytilde) = (0, 1)` solves `IsPhaseFieldStateSolution1D` for
`sigmoidReaction`, and `p₁ = 0`, `q₁(t, x) = exp((π² + 40)(t - 1)) sin(π x)` is an exact `C^∞`
solution of the paper's printed backward adjoint system `IsPaperSigmoidBackwardAdjoint1D` for
target `ytilde_f(x) = 1 + (1 / 16) sin(π x)`; yet the true directional state derivative
`phaseFieldLagrangianStateDeriv1D` at `(v, vhat) = (0, q₁)` is strictly negative (`< 0`, hence
`≠ 0`). -/
theorem paperSigmoidAdjoint1D_counterexample :
    let T : ℝ := 1
    let a : ℝ := 0
    let b : ℝ := 1
    let H : ℝ := 1
    let γ : ℝ := 1
    let β : ℝ := 4
    let ξ : ℝ := 1 / 4
    let y_mt : ℝ := 1 / 2
    let ε₀ : ℝ := 0
    let ε₁ : ℝ := 1 / 5
    let y : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ytilde : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ytilde_f : ℝ → ℝ := fun x ↦ 1 + (1 / 16 : ℝ) * Real.sin (Real.pi * x)
    let p₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let q₁ : ℝ → ℝ → ℝ := fun t x ↦
      Real.exp ((Real.pi ^ 2 + 40) * (t - 1)) * Real.sin (Real.pi * x)
    let q₁_t : ℝ → ℝ → ℝ := fun t x ↦
      (Real.pi ^ 2 + 40) * Real.exp ((Real.pi ^ 2 + 40) * (t - 1)) * Real.sin (Real.pi * x)
    let q₁_x : ℝ → ℝ → ℝ := fun t x ↦
      Real.pi * Real.exp ((Real.pi ^ 2 + 40) * (t - 1)) * Real.cos (Real.pi * x)
    let q₁_xx : ℝ → ℝ → ℝ := fun t x ↦
      -(Real.pi ^ 2) * Real.exp ((Real.pi ^ 2 + 40) * (t - 1)) * Real.sin (Real.pi * x)
    let q₂ : ℝ → ℝ := fun x ↦ (1 / 16 : ℝ) * q₁ 0 x
    let q₃_a : ℝ → ℝ := fun t ↦ (1 / 16 : ℝ) * q₁_x t 0
    let q₃_b : ℝ → ℝ := fun t ↦ -((1 / 16 : ℝ) * q₁_x t 1)
    IsPhaseFieldStateSolution1D T a b H γ ξ (sigmoidReaction β ξ y_mt ε₀ ε₁)
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      y (fun _ _ ↦ 0) (fun _ _ ↦ 0) ytilde (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
    IsSpaceTimeC2OneDim T a b q₁ q₁_t q₁_x q₁_xx ∧
    IsPaperSigmoidBackwardAdjoint1D T a b H γ β ξ y_mt ε₀ ε₁ ytilde_f
      y ytilde p₁ (fun _ _ ↦ 0) (fun _ _ ↦ 0) q₁ q₁_t q₁_xx ∧
    IsAdjointBoundaryInitialVars1D a b H γ ξ p₁ (fun _ _ ↦ 0) q₁ q₁_x
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) q₂ q₃_a q₃_b ∧
    phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde
      (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      p₁ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) q₁ q₂ q₃_a q₃_b
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) q₁ q₁_t q₁_xx < 0 := by
  intro T a b H γ β ξ y_mt ε₀ ε₁ y ytilde ytilde_f p₁ q₁ q₁_t q₁_x q₁_xx q₂ q₃_a q₃_b
  have hsig1 : sigmoidLimiter ε₀ ε₁ 1 = 1 :=
    sigmoidLimiter_of_ge (by dsimp only [ε₀, ε₁]; norm_num) (by dsimp only [ε₁]; norm_num)
  have hdsig1 : sigmoidLimiterDeriv ε₀ ε₁ 1 = 0 :=
    sigmoidLimiterDeriv_of_ge (by dsimp only [ε₁]; norm_num)
  have hμ_pos : 0 < Real.pi ^ 2 + 40 := by positivity
  have hq₁_c2 : IsSpaceTimeC2OneDim T a b q₁ q₁_t q₁_x q₁_xx :=
    isSpaceTimeC2OneDim_expSinMode (Real.pi ^ 2 + 40)
  obtain ⟨hq_bc, hq_term, hvars⟩ := expSinMode_vars_and_bcs (Real.pi ^ 2 + 40)
  have hstate : IsPhaseFieldStateSolution1D T a b H γ ξ (sigmoidReaction β ξ y_mt ε₀ ε₁)
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      y (fun _ _ ↦ 0) (fun _ _ ↦ 0) ytilde (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
    ⟨fun _ _ _ _ ↦ by dsimp only [H]; ring, fun _ _ ↦ by ring,
      fun _ _ ↦ ⟨by ring, by ring⟩,
      fun _ _ _ _ ↦ by dsimp only [γ, ξ, y, ytilde]; rw [sigmoidReaction_one]; ring,
      fun _ _ ↦ by ring, fun _ _ ↦ ⟨by ring, by ring⟩⟩
  have hadj : IsPaperSigmoidBackwardAdjoint1D T a b H γ β ξ y_mt ε₀ ε₁ ytilde_f
      y ytilde p₁ (fun _ _ ↦ 0) (fun _ _ ↦ 0) q₁ q₁_t q₁_xx :=
    ⟨fun _ _ _ _ ↦ by dsimp only [β, ξ, ytilde, p₁]; ring,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl,
      fun _ _ _ _ ↦ by
        dsimp only [H, γ, β, ξ, y_mt, y, ytilde, p₁, q₁, q₁_t, q₁_xx]
        rw [hsig1, hdsig1]; ring,
      fun t _ ↦ hq_bc t, fun x _ ↦ hq_term x⟩
  have hderiv_val : phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde
      (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      p₁ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) q₁ q₂ q₃_a q₃_b
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) q₁ q₁_t q₁_xx =
      -((1 - Real.exp (-2 * (Real.pi ^ 2 + 40))) / (4 * (Real.pi ^ 2 + 40))) := by
    have hytf_c : ContinuousOn ytilde_f (Icc a b) :=
      (continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
    have hry_c : ContinuousOn
        (Function.uncurry fun t x ↦
          β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
        (Icc 0 T ×ˢ Icc a b) :=
      (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by
        rcases p with ⟨t, x⟩; dsimp only [Function.uncurry_apply_pair, ytilde]; ring
    have hrt_c : ContinuousOn
        (Function.uncurry fun t x ↦
          sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
        (Icc 0 T ×ˢ Icc a b) :=
      (continuousOn_const (c := (3 / 2 : ℝ))).congr fun p _ ↦ by
        rcases p with ⟨t, x⟩
        dsimp only [Function.uncurry_apply_pair, β, ξ, y_mt, y, ytilde]
        rw [sigmoidReactionTildeNegDeriv_apply, hsig1, hdsig1]; ring
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr zero_le_one
    have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr zero_le_one
    have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr zero_le_one
    have hq2_c : ContinuousOn q₂ (Icc a b) :=
      (continuousOn_const.mul (continuousOn_fst_slice 0 h0_mem hq₁_c2.continuousOn_val)).congr
        fun _ _ ↦ rfl
    have hq3a_c : ContinuousOn q₃_a (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_snd_slice ha_mem hq₁_c2.continuousOn_dx)).congr
        fun _ _ ↦ rfl
    have hq3b_c : ContinuousOn q₃_b (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_snd_slice hb_mem hq₁_c2.continuousOn_dx)).neg.congr
        fun _ _ ↦ rfl
    rw [phaseFieldLagrangianStateDeriv1D_eq_expanded (T := T) (a := a) (b := b)
      zero_le_one zero_le_one continuousOn_const hytf_c hry_c hrt_c
      (isSpaceTimeC2OneDim_zero T a b) hq₁_c2 (isSpaceTimeC2OneDim_zero T a b) hq₁_c2
      continuousOn_const hq2_c continuousOn_const continuousOn_const hq3a_c hq3b_c]
    have he1 : (∫ x in a..b,
        (ytilde T x - ytilde_f x - H * p₁ T x + γ * ξ ^ 2 * q₁ T x) * q₁ T x) = 0 :=
      intervalIntegral_eq_zero_of_forall_Ioo zero_le_one fun x _ ↦ by
        have hqt := hq_term x
        dsimp only [T, H, γ, ξ, ytilde, ytilde_f, p₁, q₁] at hqt ⊢
        rw [hqt]; ring
    have he2 : (∫ t in (0 : ℝ)..T, ∫ x in a..b,
        (-(0 : ℝ) - 0 +
          (β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x)) *
            q₁ t x) * 0) = 0 := by simp
    have he3 : (∫ x in a..b, ((0 : ℝ) - p₁ 0 x) * 0) = 0 := by simp
    have he4 : (∫ t in (0 : ℝ)..T,
        ((0 : ℝ) * (-(0 : ℝ) + 0) + 0 * ((0 : ℝ) + 0))) = 0 := by simp
    have he5 : (∫ t in (0 : ℝ)..T, (p₁ t b * 0 - p₁ t a * 0)) = 0 := by simp
    have he6 : (∫ x in a..b, p₁ T x * 0) = 0 := by simp
    have he8 : (∫ x in a..b, (H * p₁ 0 x - γ * ξ ^ 2 * q₁ 0 x + q₂ x) * q₁ 0 x) = 0 :=
      intervalIntegral_eq_zero_of_forall_Ioo zero_le_one fun x _ ↦ by
        dsimp only [H, γ, ξ, p₁, q₂]; ring
    have he9 : (∫ t in (0 : ℝ)..T, ξ ^ 2 * (q₁ t b * q₁_x t b - q₁ t a * q₁_x t a)) = 0 :=
      intervalIntegral_eq_zero_of_Ioo zero_le_one fun t _ ↦ by
        have hbc := hq_bc t
        dsimp only [a, b, q₁] at hbc ⊢
        rw [hbc.1, hbc.2]; ring
    have he10 : (∫ t in (0 : ℝ)..T,
        (q₁ t a * (q₃_a t - ξ ^ 2 * q₁_x t a) + q₁ t b * (q₃_b t + ξ ^ 2 * q₁_x t b))) = 0 :=
      intervalIntegral_eq_zero_of_Ioo zero_le_one fun t _ ↦ by
        dsimp only [ξ, q₃_a, q₃_b, a, b]; ring
    have he7 : (∫ t in (0 : ℝ)..T, ∫ x in a..b,
        (-γ * ξ ^ 2 * q₁_t t x - ξ ^ 2 * q₁_xx t x + H * 0 +
          sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x) * q₁ t x) *
          q₁ t x) =
        ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (-q₁ t x) * q₁ t x :=
      intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
        dsimp only [T, a, b, H, γ, β, ξ, y_mt, y, ytilde, q₁, q₁_t, q₁_xx]
        rw [sigmoidReactionTildeNegDeriv_apply, hsig1, hdsig1]; ring
    rw [he1, he2, he3, he4, he5, he6, he7, he8, he9, he10]
    have hsq := integral_neg_expSinMode_sq hμ_pos.ne'
    dsimp only [q₁] at hsq ⊢
    linarith [hsq]
  refine ⟨hstate, hq₁_c2, hadj, hvars, ?_⟩
  rw [hderiv_val]
  have hexp_lt : Real.exp (-2 * (Real.pi ^ 2 + 40)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hquot_pos : 0 < (1 - Real.exp (-2 * (Real.pi ^ 2 + 40))) / (4 * (Real.pi ^ 2 + 40)) :=
    div_pos (sub_pos.mpr hexp_lt) (by positivity)
  linarith

/-- **Repaired Sigmoid Adjoint Annihilation on the Counterexample Data**: replacing the erroneous
coefficient in  by the exact partial derivative
`sigmoidReactionTildeNegDeriv` (`λ_rate = π² + 24` instead of `π² + 40`) yields an exact `C^∞`
solution of `IsSigmoidBackwardAdjoint1D` for which `phaseFieldLagrangianStateDeriv1D` vanishes for
every `IsSpaceTimeC2OneDim` test variation `(v, vhat)`. -/
theorem repairedSigmoidAdjoint1D_annihilates
    {v v_t v_x v_xx vhat vhat_t vhat_x vhat_xx : ℝ → ℝ → ℝ}
    (hv : IsSpaceTimeC2OneDim 1 0 1 v v_t v_x v_xx)
    (hvhat : IsSpaceTimeC2OneDim 1 0 1 vhat vhat_t vhat_x vhat_xx) :
    let T : ℝ := 1
    let a : ℝ := 0
    let b : ℝ := 1
    let H : ℝ := 1
    let γ : ℝ := 1
    let β : ℝ := 4
    let ξ : ℝ := 1 / 4
    let y_mt : ℝ := 1 / 2
    let ε₀ : ℝ := 0
    let ε₁ : ℝ := 1 / 5
    let y : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ytilde : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ytilde_f : ℝ → ℝ := fun x ↦ 1 + (1 / 16 : ℝ) * Real.sin (Real.pi * x)
    let p₁ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let q₁ : ℝ → ℝ → ℝ := fun t x ↦
      Real.exp ((Real.pi ^ 2 + 24) * (t - 1)) * Real.sin (Real.pi * x)
    let q₁_t : ℝ → ℝ → ℝ := fun t x ↦
      (Real.pi ^ 2 + 24) * Real.exp ((Real.pi ^ 2 + 24) * (t - 1)) * Real.sin (Real.pi * x)
    let q₁_x : ℝ → ℝ → ℝ := fun t x ↦
      Real.pi * Real.exp ((Real.pi ^ 2 + 24) * (t - 1)) * Real.cos (Real.pi * x)
    let q₁_xx : ℝ → ℝ → ℝ := fun t x ↦
      -(Real.pi ^ 2) * Real.exp ((Real.pi ^ 2 + 24) * (t - 1)) * Real.sin (Real.pi * x)
    let q₂ : ℝ → ℝ := fun x ↦ (1 / 16 : ℝ) * q₁ 0 x
    let q₃_a : ℝ → ℝ := fun t ↦ (1 / 16 : ℝ) * q₁_x t 0
    let q₃_b : ℝ → ℝ := fun t ↦ -((1 / 16 : ℝ) * q₁_x t 1)
    IsSigmoidBackwardAdjoint1D T a b H γ β ξ y_mt ε₀ ε₁ ytilde_f
      y ytilde p₁ (fun _ _ ↦ 0) (fun _ _ ↦ 0) q₁ q₁_t q₁_xx ∧
    phaseFieldLagrangianStateDeriv1D T a b H γ ξ ytilde_f ytilde
      (fun t x ↦ β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (fun t x ↦ sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      p₁ (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) q₁ q₂ q₃_a q₃_b
      v v_t v_xx vhat vhat_t vhat_xx = 0 := by
  intro T a b H γ β ξ y_mt ε₀ ε₁ y ytilde ytilde_f p₁ q₁ q₁_t q₁_x q₁_xx q₂ q₃_a q₃_b
  have hsig1 : sigmoidLimiter ε₀ ε₁ 1 = 1 :=
    sigmoidLimiter_of_ge (by dsimp only [ε₀, ε₁]; norm_num) (by dsimp only [ε₁]; norm_num)
  have hdsig1 : sigmoidLimiterDeriv ε₀ ε₁ 1 = 0 :=
    sigmoidLimiterDeriv_of_ge (by dsimp only [ε₁]; norm_num)
  have hq₁_c2 : IsSpaceTimeC2OneDim T a b q₁ q₁_t q₁_x q₁_xx :=
    isSpaceTimeC2OneDim_expSinMode (Real.pi ^ 2 + 24)
  obtain ⟨hq_bc, hq_term, hvars⟩ := expSinMode_vars_and_bcs (Real.pi ^ 2 + 24)
  have hadj : IsSigmoidBackwardAdjoint1D T a b H γ β ξ y_mt ε₀ ε₁ ytilde_f
      y ytilde p₁ (fun _ _ ↦ 0) (fun _ _ ↦ 0) q₁ q₁_t q₁_xx :=
    ⟨fun _ _ _ _ ↦ by dsimp only [β, ξ, ytilde, p₁]; ring,
      fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl,
      fun _ _ _ _ ↦ by
        dsimp only [H, γ, β, ξ, y_mt, y, ytilde, p₁, q₁, q₁_t, q₁_xx]
        rw [sigmoidReactionTildeNegDeriv_apply, hsig1, hdsig1]; ring,
      fun t _ ↦ hq_bc t, fun x _ ↦ hq_term x⟩
  have hytf_c : ContinuousOn ytilde_f (Icc 0 1) :=
    (continuous_const.add (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
  have hry_c : ContinuousOn
      (Function.uncurry fun t x ↦
        β * ξ * (ytilde t x - ytilde t x ^ 2) * sigmoidLimiter ε₀ ε₁ (ytilde t x))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuousOn_const (c := (0 : ℝ))).congr fun p _ ↦ by
      rcases p with ⟨t, x⟩; dsimp only [Function.uncurry_apply_pair, ytilde]; ring
  have hrt_c : ContinuousOn
      (Function.uncurry fun t x ↦
        sigmoidReactionTildeNegDeriv β ξ y_mt ε₀ ε₁ (y t x) (ytilde t x))
      (Icc 0 1 ×ˢ Icc 0 1) :=
    (continuousOn_const (c := (3 / 2 : ℝ))).congr fun p _ ↦ by
      rcases p with ⟨t, x⟩
      dsimp only [Function.uncurry_apply_pair, β, ξ, y_mt, y, ytilde]
      rw [sigmoidReactionTildeNegDeriv_apply, hsig1, hdsig1]; ring
  refine ⟨hadj, ?_⟩
  exact phaseFieldLagrangianStateDeriv1D_eq_zero_of_generalBackwardAdjoint zero_le_one zero_le_one
    (by dsimp only [γ]; norm_num) (by dsimp only [ξ]; norm_num)
    continuousOn_const hytf_c hry_c hrt_c
    hv hvhat (isSpaceTimeC2OneDim_zero T a b) hq₁_c2 hadj hvars

end SigmoidAdjointErratumCounterexample

section TwoDimNonVacuityWitness

/-- Open unit disk `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1` in `ℝ²`. -/
def unitBall2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 1

lemma unitBall2D_def :
    unitBall2D = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rfl

/-- Global `C^∞` defining function `ρ(x) = (1 - ‖x‖²) / 2` for `unitBall2D`. -/
def unitBallDefiningFn (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - ‖x‖ ^ 2) / 2

lemma unitBallDefiningFn_def :
    unitBallDefiningFn = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖x‖ ^ 2) / 2 := by rfl

@[simp, grind =]
lemma unitBallDefiningFn_apply (x : EuclideanSpace ℝ (Fin 2)) :
    unitBallDefiningFn x = (1 - ‖x‖ ^ 2) / 2 := by rfl

/-- `unitBall2D` is a smooth bounded domain in `EuclideanSpace ℝ (Fin 2)`, and
`unitBallDefiningFn` is a global `C^∞` defining function positive on `unitBall2D`, vanishing on
`frontier unitBall2D`, and having unit gradient norm along `frontier unitBall2D`. -/
theorem unitBall2D_smooth_and_defining :
    TauCeti.PDE.IsSmoothBoundedDomain unitBall2D ∧
      ContDiff ℝ ∞ unitBallDefiningFn ∧
      (∀ x ∈ unitBall2D, 0 < unitBallDefiningFn x) ∧
      (∀ x ∈ frontier unitBall2D, unitBallDefiningFn x = 0) ∧
      (∀ x ∈ frontier unitBall2D, ‖gradient unitBallDefiningFn x‖ = 1) := by
  have hfront_norm : ∀ x ∈ frontier unitBall2D, ‖x‖ = 1 := by
    intro x hx
    have hcl : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Metric.closure_ball_subset_closedBall hx.1
    rw [Metric.mem_closedBall, dist_zero_right] at hcl
    have hnot : ¬ ‖x‖ < 1 := by
      simpa [unitBall2D, Metric.isOpen_ball.interior_eq, Metric.mem_ball,
        dist_zero_right] using hx.2
    linarith
  have hfn_eq : unitBallDefiningFn =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ) / 2 * ‖x‖ ^ 2 + 1 / 2 := by
    ext x; rw [unitBallDefiningFn_apply]; ring
  have hcd : ContDiff ℝ ∞ unitBallDefiningFn := by
    rw [hfn_eq]
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)).add contDiff_const
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient unitBallDefiningFn x = -x := fun x ↦ by
    rw [hfn_eq, TauCeti.gradient_mul_norm_sq_add, neg_one_smul]
  refine ⟨TauCeti.PDE.isSmoothBoundedDomain_ball 0 zero_lt_one, hcd, ?_, ?_, ?_⟩
  · intro x hx
    rw [unitBall2D_def, Metric.mem_ball, dist_zero_right] at hx
    rw [unitBallDefiningFn_apply]
    have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
    linarith
  · intro x hx
    rw [unitBallDefiningFn_apply, hfront_norm x hx]; norm_num
  · intro x hx
    rw [hgrad x, norm_neg, hfront_norm x hx]

/-- **Genuine `n = 2` Intended-Domain Non-Vacuity Witness**: on `unitBall2D`, the smooth
space-time phase field `ytilde(t, x) = (1 - ‖x‖²) * exp(-t)` satisfies `IsSpaceTimeC2 1 unitBall2D`
and simultaneously populates `solidSubdomain unitBall2D ytilde 0` and
`liquidSubdomain unitBall2D ytilde 0`, while `greenSecondIdentity_neg` holds on `unitBall2D` with
nontrivial left-hand side (`-4 ≠ 0`) for radial quadratic test functions `v(x) = ‖x‖²` and
`p₁(x) = 1`. -/
theorem unitBall2D_nonvacuity_witness :
    let ytilde : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x ↦ (1 - ‖x‖ ^ 2) * Real.exp (-t)
    (solidSubdomain unitBall2D ytilde 0).Nonempty ∧
      (liquidSubdomain unitBall2D ytilde 0).Nonempty ∧
      IsSpaceTimeC2 1 unitBall2D ytilde (fun t x ↦ deriv (fun s ↦ ytilde s x) t) ∧
      ((∫ x in unitBall2D,
          (-Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x) * (1 : ℝ)) =
        -(∫ x in unitBall2D,
          Laplacian.laplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x * ‖x‖ ^ 2) +
          (∫ x, ‖x‖ ^ 2 * ⟪gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) x,
            -gradient unitBallDefiningFn x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure unitBall2D)) -
          ∫ x, (1 : ℝ) * ⟪gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x,
            -gradient unitBallDefiningFn x⟫_ℝ ∂(TauCeti.PDE.surfaceMeasure unitBall2D)) ∧
      (∀ x ∈ unitBall2D,
        (-Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) x) * (1 : ℝ) ≠ 0) := by
  intro ytilde
  obtain ⟨hdom, hρ_cd, hρ_pos, hρ_zero, hρ_norm⟩ := unitBall2D_smooth_and_defining
  have hsolid : (solidSubdomain unitBall2D ytilde 0).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_solidSubdomain]
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    dsimp only [ytilde]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      neg_zero, Real.exp_zero, mul_one]
    norm_num
  have hliquid : (liquidSubdomain unitBall2D ytilde 0).Nonempty := by
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (3 / 4 : ℝ)
    have hp_norm : ‖p‖ = 3 / 4 := by simp [p]
    refine ⟨p, ?_⟩
    rw [mem_liquidSubdomain]
    refine ⟨?_, ?_⟩
    · rw [unitBall2D_def, Metric.mem_ball, dist_zero_right, hp_norm]; norm_num
    · dsimp only [ytilde]; rw [hp_norm]; simp only [neg_zero, Real.exp_zero, mul_one]; norm_num
  have hyt_cd : ContDiff ℝ 2 (Function.uncurry ytilde) := by
    have heq : Function.uncurry ytilde =
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (1 - ‖p.2‖ ^ 2) * Real.exp (-p.1) := rfl
    rw [heq]
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (contDiff_const.sub (contDiff_snd.inner ℝ contDiff_snd)).mul
      (Real.contDiff_exp.comp contDiff_fst.neg)
  have hv_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  refine ⟨hsolid, hliquid, isSpaceTimeC2_of_contDiff hyt_cd,
    greenSecondIdentity_neg le_rfl hdom hρ_cd hρ_pos hρ_zero hρ_norm hv_cd contDiff_const, ?_⟩
  intro x _
  rw [TauCeti.laplacian_norm_sq]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, mul_one]
  norm_num

end TwoDimNonVacuityWitness

end Papers.arxiv_2208_13910
