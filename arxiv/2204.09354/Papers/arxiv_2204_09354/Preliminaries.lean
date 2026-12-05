module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.FellerBoundary
public import PaperLib.Probability.MarkovProcess.FellerSemigroup
public import Papers.arxiv_2204_09354.ExitLaws
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.ProjIcc
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.LinearAlgebra.LinearPMap.Shift
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Preliminaries: Transport-Exit Process, Lifetime Exit Law, and Exponential Killing

Concrete examples and lifetime characterization from Sections 2–4 (`\ref{pofs}`, `\ref{owc}`,
`\ref{elae}`) of Bobrowski (arXiv:2204.09354, `konkusarchiv.tex` ll. 416–610):

1. **Example `\ref{ex0}` (`konkusarchiv.tex` ll. 544–553)**: `ex0Generator α` (`f'` with
   `f'(1) + α f(1) = 0`), Feller semigroup `ex0Semigroup α hα`, generator equality, explicit
   resolvent `\eqref{exa0:1}` (`ex0Resolvent`), `IsFellerSemigroupC.isConservative ↔ α = 0`,
   lifetime exit law `exp(λ (x - 1)) * (α / (λ + α))`, and `HasRegularFellerBoundary` for `α > 0`.
2. **Lifetime Proposition (`konkusarchiv.tex` ll. 556–562)**: `processLifetime` Laplace transform
   `lifetimeExitLaw_eq_integral_exp_processLifetime` and Markov witness `ex0_lifetime_witness`.
3. **Example `\ref{ex01}` (`konkusarchiv.tex` ll. 569–572)**: `IsConservativeGenerator`,
   `killedShiftGenerator A α := A - α I`, `killedShiftSemigroup`, `killedShiftResolvent`,
   non-conservativity on nonempty `S`, and lifetime exit law `(α / (lam + α)) • 1`.

## Formalization Notes

* `konkusarchiv.tex` (arXiv:2204.09354, , ll. 570–571): For a conservative Feller
  generator `A` and `α > 0`, the source writes `1_S - λ (λ + α - A)⁻¹ 1_S = (λ / (λ + α)) 1_S`
  as the Laplace transform of `Exp(α)`. By conservativity `(λ + α) (λ + α - A)⁻¹ 1_S = 1_S`, the
  exact identity is `(α / (λ + α)) 1_S` (`lifetimeExitLaw_killedShiftResolvent_of_isConservative`,
  `ex01_erratum_ne_of_ne`, `ex01_erratum_counterexample_boolFlip`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Semigroups
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Transport-exit process on `[0, 1]` -/

section Ex0

/-- The compact unit interval `[0, 1]`. -/
abbrev UnitI : Type := Set.Icc (0 : ℝ) 1

/-- The left endpoint `0` of `[0, 1]`. -/
def unitZero : UnitI := ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- The right endpoint `1` of `[0, 1]`. -/
def unitOne : UnitI := ⟨1, right_mem_Icc.mpr zero_le_one⟩

/-- Canonical continuous extension of `f : C(UnitI, ℝ)` to `ℝ` via interval clamping. -/
def unitIExtend (f : C(UnitI, ℝ)) (y : ℝ) : ℝ := f (Set.projIcc 0 1 zero_le_one y)

/-- Definitional unfolding of `unitIExtend`. -/
theorem unitIExtend_def (f : C(UnitI, ℝ)) (y : ℝ) :
    unitIExtend f y = f (Set.projIcc 0 1 zero_le_one y) := rfl

/-- Evaluation of `unitIExtend f` inside `[0, 1]`. -/
@[simp] theorem unitIExtend_of_mem (f : C(UnitI, ℝ)) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    unitIExtend f y = f ⟨y, hy⟩ := by rw [unitIExtend_def, Set.projIcc_of_mem zero_le_one hy]

/-- Evaluation of `unitIExtend f` at a point of `UnitI`. -/
theorem unitIExtend_coe (f : C(UnitI, ℝ)) (x : UnitI) :
    unitIExtend f (x : ℝ) = f x := unitIExtend_of_mem f x.2

/-- Continuity of `unitIExtend f` on `ℝ`. -/
theorem continuous_unitIExtend (f : C(UnitI, ℝ)) : Continuous (unitIExtend f) :=
  f.continuous.comp continuous_projIcc

/-- Additivity of `unitIExtend`. -/
@[simp] theorem unitIExtend_add (f g : C(UnitI, ℝ)) (y : ℝ) :
    unitIExtend (f + g) y = unitIExtend f y + unitIExtend g y := rfl

/-- Scalar homogeneity of `unitIExtend`. -/
@[simp] theorem unitIExtend_smul (c : ℝ) (f : C(UnitI, ℝ)) (y : ℝ) :
    unitIExtend (c • f) y = c * unitIExtend f y := rfl

/-- Supremum-norm bound for `unitIExtend f`. -/
theorem abs_unitIExtend_le (f : C(UnitI, ℝ)) (y : ℝ) : |unitIExtend f y| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs, unitIExtend_def] using
    f.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one y)

/-- Derivative within `[0, 1]` of a continuous function on `[0, 1]`. -/
def unitIDeriv (f : C(UnitI, ℝ)) (x : UnitI) : ℝ :=
  derivWithin (unitIExtend f) (Set.Icc (0 : ℝ) 1) (x : ℝ)

/-- Definitional unfolding of `unitIDeriv`. -/
theorem unitIDeriv_def (f : C(UnitI, ℝ)) (x : UnitI) :
    unitIDeriv f x = derivWithin (unitIExtend f) (Set.Icc (0 : ℝ) 1) (x : ℝ) := rfl

/-- Differentiation within `[0, 1]` depends only on the values of `f` on `[0, 1]`. -/
theorem hasDerivWithinAt_iff_unitIExtend {f : C(UnitI, ℝ)} {F : ℝ → ℝ}
    (hF : ∀ y (hy : y ∈ Set.Icc (0 : ℝ) 1), F y = f ⟨y, hy⟩) {d : ℝ} (x : UnitI) :
    HasDerivWithinAt F d (Set.Icc (0 : ℝ) 1) (x : ℝ) ↔
      HasDerivWithinAt (unitIExtend f) d (Set.Icc (0 : ℝ) 1) (x : ℝ) := by
  have hEq : Set.EqOn F (unitIExtend f) (Set.Icc (0 : ℝ) 1) := fun y hy ↦ by
    rw [hF y hy, unitIExtend_of_mem f hy]
  exact ⟨fun h ↦ h.congr hEq.symm (hEq x.2).symm, fun h ↦ h.congr hEq (hEq x.2)⟩

/-- If `unitIExtend f` has derivative `d` within `[0, 1]` at `x : UnitI`, then `unitIDeriv f x`
equals `d`. -/
theorem unitIDeriv_eq_of_hasDerivWithinAt {f : C(UnitI, ℝ)} {d : ℝ} {x : UnitI}
    (hg : HasDerivWithinAt (unitIExtend f) d (Set.Icc (0 : ℝ) 1) (x : ℝ)) :
    unitIDeriv f x = d := hg.derivWithin (uniqueDiffOn_Icc zero_lt_one (x : ℝ) x.2)

/-- Domain of the transport-exit generator on `[0, 1]` with boundary parameter `α`: continuously
differentiable functions `f` on `[0, 1]` satisfying `f'(1) + α * f(1) = 0`. -/
def ex0Domain (α : ℝ) : Submodule ℝ C(UnitI, ℝ) where
  carrier := { f : C(UnitI, ℝ) | ∃ g : C(UnitI, ℝ),
    (∀ x : UnitI, HasDerivWithinAt (unitIExtend f) (g x) (Set.Icc (0 : ℝ) 1) (x : ℝ)) ∧
      g unitOne + α * f unitOne = 0 }
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, hg₁, hbc₁⟩ ⟨g₂, hg₂, hbc₂⟩
    exact ⟨g₁ + g₂, fun x ↦ (hg₁ x).add (hg₂ x), by simp only [ContinuousMap.add_apply]; linarith⟩
  zero_mem' := ⟨0, fun x ↦ hasDerivWithinAt_const (x : ℝ) (Set.Icc (0 : ℝ) 1) (0 : ℝ), by simp⟩
  smul_mem' := by
    rintro c f ⟨g, hg, hbc⟩
    exact ⟨c • g, fun x ↦ (hg x).const_smul c, by
      simp only [ContinuousMap.smul_apply, smul_eq_mul]; linear_combination c * hbc⟩

/-- Definitional unfolding of `ex0Domain`. -/
theorem ex0Domain_def (α : ℝ) : (ex0Domain α : Set C(UnitI, ℝ)) = { f : C(UnitI, ℝ) |
    ∃ g : C(UnitI, ℝ),
      (∀ x : UnitI, HasDerivWithinAt (unitIExtend f) (g x) (Set.Icc (0 : ℝ) 1) (x : ℝ)) ∧
        g unitOne + α * f unitOne = 0 } := rfl

/-- Membership characterization for `ex0Domain`. -/
@[simp, grind =] theorem mem_ex0Domain_iff {α : ℝ} {f : C(UnitI, ℝ)} : f ∈ ex0Domain α ↔
    ∃ g : C(UnitI, ℝ),
      (∀ x : UnitI, HasDerivWithinAt (unitIExtend f) (g x) (Set.Icc (0 : ℝ) 1) (x : ℝ)) ∧
        g unitOne + α * f unitOne = 0 := Iff.rfl

/-- The transport-exit generator `A f = f'` on `C(UnitI, ℝ)` with domain `ex0Domain α`. -/
def ex0Generator (α : ℝ) : C(UnitI, ℝ) →ₗ.[ℝ] C(UnitI, ℝ) where
  domain := ex0Domain α
  toFun :=
    { toFun := fun f ↦ ⟨unitIDeriv (f : C(UnitI, ℝ)), by
        obtain ⟨g, hg, _⟩ := f.2
        rw [show unitIDeriv (f : C(UnitI, ℝ)) = g from
          funext fun x ↦ unitIDeriv_eq_of_hasDerivWithinAt (hg x)]
        exact g.continuous⟩
      map_add' := fun f₁ f₂ ↦ by
        obtain ⟨g₁, hg₁, _⟩ := f₁.2; obtain ⟨g₂, hg₂, _⟩ := f₂.2; ext x
        simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, Submodule.coe_add]
        have hsum : HasDerivWithinAt (unitIExtend ((f₁ : C(UnitI, ℝ)) + (f₂ : C(UnitI, ℝ))))
            (g₁ x + g₂ x) (Set.Icc (0 : ℝ) 1) (x : ℝ) := (hg₁ x).add (hg₂ x)
        rw [unitIDeriv_eq_of_hasDerivWithinAt hsum,
          unitIDeriv_eq_of_hasDerivWithinAt (hg₁ x), unitIDeriv_eq_of_hasDerivWithinAt (hg₂ x)]
      map_smul' := fun c f ↦ by
        obtain ⟨g, hg, _⟩ := f.2; ext x
        simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul, Submodule.coe_smul]
        have hmul : HasDerivWithinAt (unitIExtend (c • (f : C(UnitI, ℝ))))
            (c * g x) (Set.Icc (0 : ℝ) 1) (x : ℝ) := (hg x).const_smul c
        rw [unitIDeriv_eq_of_hasDerivWithinAt hmul, unitIDeriv_eq_of_hasDerivWithinAt (hg x)] }

/-- Domain of `ex0Generator α`. -/
@[simp] theorem ex0Generator_domain (α : ℝ) : (ex0Generator α).domain = ex0Domain α := rfl

/-- Pointwise evaluation of `ex0Generator α`. -/
@[simp] theorem ex0Generator_apply_apply (α : ℝ) (f : (ex0Generator α).domain) (x : UnitI) :
    ex0Generator α f x = unitIDeriv (f : C(UnitI, ℝ)) x := rfl

/-- Identifying `ex0Generator α f` from any continuous derivative `g` within `[0, 1]`. -/
theorem ex0Generator_apply_eq_of_hasDerivWithinAt {α : ℝ} (f : (ex0Generator α).domain)
    {g : C(UnitI, ℝ)} (hg : ∀ x : UnitI,
      HasDerivWithinAt (unitIExtend (f : C(UnitI, ℝ))) (g x) (Set.Icc (0 : ℝ) 1) (x : ℝ)) :
    ex0Generator α f = g := by ext x; exact unitIDeriv_eq_of_hasDerivWithinAt (hg x)

/-- Time-`t` bounded linear operator of the transport-exit semigroup on `C(UnitI, ℝ)`. -/
def ex0Op (α : ℝ) (hα : 0 ≤ α) (t : ℝ≥0) : C(UnitI, ℝ) →L[ℝ] C(UnitI, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x : UnitI ↦ Real.exp (-α * max 0 ((x : ℝ) + (t : ℝ) - 1)) *
        f (Set.projIcc 0 1 zero_le_one ((x : ℝ) + (t : ℝ))), by fun_prop⟩
      map_add' := fun f g ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]; ring
      map_smul' := fun c f ↦ by
        ext x; simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul]; ring } 1
    (fun f ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]; intro x; rw [Real.norm_eq_abs]
      change |Real.exp (-α * max 0 ((x : ℝ) + (t : ℝ) - 1)) *
          f (Set.projIcc 0 1 zero_le_one ((x : ℝ) + (t : ℝ)))| ≤ ‖f‖
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-α * max 0 ((x : ℝ) + (t : ℝ) - 1)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) (le_max_left _ _))
      exact (mul_le_mul hexp (f.norm_coe_le_norm _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _))

/-- Clamped-projection evaluation formula for `ex0Op`. -/
theorem ex0Op_apply_eq_projIcc (α : ℝ) (hα : 0 ≤ α) (t : ℝ≥0) (f : C(UnitI, ℝ)) (x : UnitI) :
    ex0Op α hα t f x = Real.exp (-α * max 0 ((x : ℝ) + (t : ℝ) - 1)) *
      f (Set.projIcc 0 1 zero_le_one ((x : ℝ) + (t : ℝ))) := rfl

/-- Pointwise piecewise evaluation formula for `ex0Op`. -/
@[simp] theorem ex0Op_apply (α : ℝ) (hα : 0 ≤ α) (t : ℝ≥0) (f : C(UnitI, ℝ)) (x : UnitI) :
    ex0Op α hα t f x = if h : (t : ℝ) ≤ 1 - (x : ℝ) then
        f ⟨(x : ℝ) + (t : ℝ), by linarith [x.2.1, t.coe_nonneg], by linarith⟩
      else Real.exp (-α * ((t : ℝ) - 1 + (x : ℝ))) * f unitOne := by
  rw [ex0Op_apply_eq_projIcc]; by_cases h : (t : ℝ) ≤ 1 - (x : ℝ)
  · rw [dite_eq_left h, max_eq_left (by linarith : (x : ℝ) + (t : ℝ) - 1 ≤ 0), mul_zero,
      Real.exp_zero, one_mul, Set.projIcc_of_mem zero_le_one
        ⟨by linarith [x.2.1, t.coe_nonneg], by linarith⟩]
  · rw [dite_eq_right h]; push Not at h
    rw [show max (0 : ℝ) ((x : ℝ) + (t : ℝ) - 1) = (t : ℝ) - 1 + (x : ℝ) by
        rw [max_eq_right (by linarith)]; ring, Set.projIcc_of_right_le zero_le_one (by linarith)]
    rfl

/-- Explicit Feller contraction semigroup on `C(UnitI, ℝ)` governing the transport-exit process
with boundary exit rate `α ≥ 0`. -/
def ex0Semigroup (α : ℝ) (hα : 0 ≤ α) : ContractionSemigroup C(UnitI, ℝ) where
  toStronglyContinuousSemigroup :=
    { toFun := ex0Op α hα
      map_zero' := by
        ext f x; rw [ex0Op_apply_eq_projIcc]
        simp only [NNReal.coe_zero, add_zero, ContinuousLinearMap.id_apply]
        rw [max_eq_left (by linarith [x.2.2] : (x : ℝ) - 1 ≤ 0), mul_zero, Real.exp_zero, one_mul,
          Set.projIcc_val]
      map_add' := fun s t ↦ by
        ext f x; simp only [ContinuousLinearMap.comp_apply, ex0Op_apply_eq_projIcc, NNReal.coe_add]
        by_cases hs : (x : ℝ) + (s : ℝ) ≤ 1
        · rw [max_eq_left (by linarith : (x : ℝ) + (s : ℝ) - 1 ≤ 0), mul_zero, Real.exp_zero,
            one_mul, Set.projIcc_of_mem zero_le_one ⟨by linarith [x.2.1, s.coe_nonneg], hs⟩,
            add_assoc]
        · push Not at hs
          rw [Set.projIcc_of_right_le zero_le_one hs.le, Set.projIcc_of_right_le zero_le_one
            (by linarith [t.coe_nonneg] : 1 ≤ (x : ℝ) + ((s : ℝ) + (t : ℝ)))]
          change Real.exp (-α * max 0 ((x : ℝ) + ((s : ℝ) + (t : ℝ)) - 1)) * f unitOne =
            Real.exp (-α * max 0 ((x : ℝ) + (s : ℝ) - 1)) *
              (Real.exp (-α * max 0 (1 + (t : ℝ) - 1)) *
                f (Set.projIcc 0 1 zero_le_one (1 + (t : ℝ))))
          rw [Set.projIcc_of_right_le zero_le_one (by linarith [t.coe_nonneg] : 1 ≤ 1 + (t : ℝ)),
            max_eq_right (by linarith : 0 ≤ (x : ℝ) + (s : ℝ) - 1),
            max_eq_right (by linarith [t.coe_nonneg] : 0 ≤ (1 : ℝ) + (t : ℝ) - 1),
            max_eq_right (by linarith [t.coe_nonneg] : 0 ≤ (x : ℝ) + ((s : ℝ) + (t : ℝ)) - 1),
            show Real.exp (-α * ((x : ℝ) + ((s : ℝ) + (t : ℝ)) - 1)) =
              Real.exp (-α * ((x : ℝ) + (s : ℝ) - 1)) * Real.exp (-α * (1 + (t : ℝ) - 1)) by
              rw [← Real.exp_add]; congr 1; ring, mul_assoc]; rfl
      continuousAt_zero' := fun f ↦ (ContinuousMap.continuous_of_continuous_uncurry _ (by
        rw [show (Function.uncurry fun t : ℝ≥0 ↦ ⇑(ex0Op α hα t f)) =
            fun p : ℝ≥0 × UnitI ↦ Real.exp (-α * max 0 ((p.2 : ℝ) + (p.1 : ℝ) - 1)) *
              f (Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) + (p.1 : ℝ))) from
          funext fun p ↦ ex0Op_apply_eq_projIcc α hα p.1 f p.2]; fun_prop)).continuousAt }
  contracting t := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Operator evaluation for `ex0Semigroup`. -/
@[simp] theorem ex0Semigroup_apply (α : ℝ) (hα : 0 ≤ α) (t : ℝ≥0) :
    ex0Semigroup α hα t = ex0Op α hα t := rfl

/-- Pointwise evaluation formula for `ex0Semigroup`. -/
theorem ex0Semigroup_apply_apply (α : ℝ) (hα : 0 ≤ α) (t : ℝ≥0) (f : C(UnitI, ℝ)) (x : UnitI) :
    ex0Semigroup α hα t f x = if h : (t : ℝ) ≤ 1 - (x : ℝ) then
        f ⟨(x : ℝ) + (t : ℝ), by linarith [x.2.1, t.coe_nonneg], by linarith⟩
      else Real.exp (-α * ((t : ℝ) - 1 + (x : ℝ))) * f unitOne := ex0Op_apply α hα t f x

/-- `ex0Semigroup α hα` is a Feller contraction semigroup on `C(UnitI, ℝ)`. -/
theorem isFellerSemigroupC_ex0Semigroup (α : ℝ) (hα : 0 ≤ α) :
    IsFellerSemigroupC (ex0Semigroup α hα) :=
  isFellerSemigroupC_iff.mpr fun t f hf ↦ by
    rw [ContinuousMap.zero_le_iff]; intro x
    rw [ex0Semigroup_apply, ex0Op_apply_eq_projIcc]
    exact mul_nonneg (Real.exp_nonneg _)
      (ContinuousMap.zero_le_iff.mp hf (Set.projIcc 0 1 zero_le_one ((x : ℝ) + (t : ℝ))))

/-- Explicit resolvent operator of the transport-exit process on `C(UnitI, ℝ)` for `lam > 0`. -/
def ex0Resolvent (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam) : C(UnitI, ℝ) →L[ℝ] C(UnitI, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦
        ⟨fun x : UnitI ↦ (∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g y) +
            Real.exp (lam * ((x : ℝ) - 1)) * (g unitOne / (lam + α)), by
          rw [show (fun x : UnitI ↦
              (∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g y) +
                Real.exp (lam * ((x : ℝ) - 1)) * (g unitOne / (lam + α))) =
              fun x : UnitI ↦ Real.exp (lam * (x : ℝ)) *
                ((∫ y in (x : ℝ)..1, Real.exp (-lam * y) * unitIExtend g y) +
                  Real.exp (-lam) * (g unitOne / (lam + α))) by
            ext x; rw [mul_add, ← intervalIntegral.integral_const_mul]; congr 1
            · refine intervalIntegral.integral_congr fun y _ ↦ ?_
              rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
            · rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]
          have hc : Continuous (fun y ↦ Real.exp (-lam * y) * unitIExtend g y) :=
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
              (continuous_unitIExtend g)
          exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
            ((continuous_iff_continuousAt.mpr fun z ↦
              ((intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable z 1)
                (hc.stronglyMeasurableAtFilter volume (𝓝 z))
                hc.continuousAt).add_const _).continuousAt).comp continuous_subtype_val)⟩
      map_add' := fun g₁ g₂ ↦ by
        ext x; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
        have hint (g : C(UnitI, ℝ)) : IntervalIntegrable
            (fun y ↦ Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g y) volume (x : ℝ) 1 :=
          ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_const.sub continuous_id))).mul
            (continuous_unitIExtend g)).intervalIntegrable _ _
        rw [show (fun y ↦ Real.exp (lam * ((x : ℝ) - y)) * unitIExtend (g₁ + g₂) y) =
            fun y ↦ Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g₁ y +
              Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g₂ y by ext y; simp [mul_add],
          intervalIntegral.integral_add (hint g₁) (hint g₂)]; ring
      map_smul' := fun c g ↦ by
        ext x; simp only [RingHom.id_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
          smul_eq_mul]
        rw [show (fun y ↦ Real.exp (lam * ((x : ℝ) - y)) * unitIExtend (c • g) y) =
            fun y ↦ c * (Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g y) by
            ext y; simp only [unitIExtend_smul]; ring, intervalIntegral.integral_const_mul]; ring }
    (1 + (lam + α)⁻¹)
    (fun g ↦ by
      rw [ContinuousMap.norm_le _
        (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (by linarith))) (norm_nonneg g))]
      intro x; rw [Real.norm_eq_abs]
      change |(∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g y) +
          Real.exp (lam * ((x : ℝ) - 1)) * (g unitOne / (lam + α))| ≤ (1 + (lam + α)⁻¹) * ‖g‖
      have hb1 : |∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g y| ≤ ‖g‖ := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (x : ℝ)) (b := 1)
          (C := ‖g‖) (f := fun y ↦ Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g y) fun y hy ↦ by
            rw [Set.uIoc_of_le x.2.2] at hy
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hexp : Real.exp (lam * ((x : ℝ) - y)) ≤ 1 := Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith [hy.1]))
            exact (mul_le_mul hexp (abs_unitIExtend_le g y) (abs_nonneg _) zero_le_one).trans_eq
              (one_mul _)
        rw [Real.norm_eq_abs] at h; exact h.trans (mul_le_of_le_one_right (norm_nonneg g)
          (by rw [abs_of_nonneg (sub_nonneg.mpr x.2.2)]; linarith [x.2.1]))
      have hexp1 : Real.exp (lam * ((x : ℝ) - 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith [x.2.2]))
      have hb2 : |Real.exp (lam * ((x : ℝ) - 1)) * (g unitOne / (lam + α))| ≤
          (lam + α)⁻¹ * ‖g‖ := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
          abs_of_pos (by linarith : 0 < lam + α), div_eq_mul_inv]
        calc Real.exp (lam * ((x : ℝ) - 1)) * (|g unitOne| * (lam + α)⁻¹)
            ≤ 1 * (‖g‖ * (lam + α)⁻¹) := by gcongr; exact g.norm_coe_le_norm unitOne
          _ = (lam + α)⁻¹ * ‖g‖ := by ring
      exact (abs_add_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by ring)))

/-- Pointwise integral formula for `ex0Resolvent`. -/
@[simp] theorem ex0Resolvent_apply (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam) (g : C(UnitI, ℝ))
    (x : UnitI) :
    ex0Resolvent α lam hα hlam g x =
      (∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) * unitIExtend g y) +
        Real.exp (lam * ((x : ℝ) - 1)) * (g unitOne / (lam + α)) := rfl

/-- Subtype-valued pointwise integral formula for `ex0Resolvent`. -/
theorem ex0Resolvent_apply_dite (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam) (g : C(UnitI, ℝ))
    (x : UnitI) :
    ex0Resolvent α lam hα hlam g x =
      (∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) *
          if h : y ∈ Set.Icc (0 : ℝ) 1 then g ⟨y, h⟩ else 0) +
        Real.exp (lam * ((x : ℝ) - 1)) * (g unitOne / (lam + α)) := by
  rw [ex0Resolvent_apply]; congr 1
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [Set.uIcc_of_le x.2.2] at hy
  have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans x.2.1 hy.1, hy.2⟩
  rw [unitIExtend_of_mem g hy01, dite_eq_left hy01]

private lemma hasDerivWithinAt_ex0Resolvent (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam)
    (g : C(UnitI, ℝ)) (x : UnitI) :
    HasDerivWithinAt (unitIExtend (ex0Resolvent α lam hα hlam g))
      ((lam • ex0Resolvent α lam hα hlam g - g) x) (Set.Icc (0 : ℝ) 1) (x : ℝ) := by
  let f := ex0Resolvent α lam hα hlam g
  let tail : ℝ → ℝ := fun z ↦ (∫ y in z..1, Real.exp (-lam * y) * unitIExtend g y) +
    Real.exp (-lam) * (g unitOne / (lam + α))
  let ext : ℝ → ℝ := fun z ↦ Real.exp (lam * z) * tail z
  have hc : Continuous (fun y ↦ Real.exp (-lam * y) * unitIExtend g y) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_unitIExtend g)
  have htail := (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable (x : ℝ) 1)
    (hc.stronglyMeasurableAtFilter volume (𝓝 (x : ℝ))) hc.continuousAt).add_const
    (Real.exp (-lam) * (g unitOne / (lam + α)))
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (lam * z))
      (lam * Real.exp (lam * (x : ℝ))) (x : ℝ) := by
    simpa [mul_comm] using ((hasDerivAt_id (x : ℝ)).const_mul lam).exp
  have hext_deriv : HasDerivAt ext (lam * ext (x : ℝ) - unitIExtend g (x : ℝ)) (x : ℝ) := by
    refine (hexp.mul htail).congr_deriv ?_
    calc lam * Real.exp (lam * (x : ℝ)) * tail (x : ℝ) +
          Real.exp (lam * (x : ℝ)) * -(Real.exp (-lam * (x : ℝ)) * unitIExtend g (x : ℝ))
        = lam * ext (x : ℝ) - (Real.exp (lam * (x : ℝ)) * Real.exp (-lam * (x : ℝ))) *
            unitIExtend g (x : ℝ) := by simp only [ext]; ring
      _ = lam * ext (x : ℝ) - unitIExtend g (x : ℝ) := by
          rw [← Real.exp_add, show lam * (x : ℝ) + -lam * (x : ℝ) = 0 by ring,
            Real.exp_zero, one_mul]
  have heqOn : Set.EqOn (unitIExtend f) ext (Set.Icc (0 : ℝ) 1) := fun y hy ↦ by
    rw [unitIExtend_of_mem f hy]; simp only [f, ex0Resolvent_apply, ext, tail, mul_add,
      ← intervalIntegral.integral_const_mul]
    congr 1
    · refine intervalIntegral.integral_congr fun z _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    · rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hwithin := (hext_deriv.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)).congr heqOn (heqOn x.2)
  rwa [show lam * ext (x : ℝ) - unitIExtend g (x : ℝ) = (lam • f - g) x by
    rw [← heqOn x.2, unitIExtend_coe, unitIExtend_coe]; simp] at hwithin

private lemma ex0Resolvent_mem_domain (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam)
    (g : C(UnitI, ℝ)) : ex0Resolvent α lam hα hlam g ∈ (ex0Generator α).domain := by
  refine ⟨lam • ex0Resolvent α lam hα hlam g - g,
    hasDerivWithinAt_ex0Resolvent α lam hα hlam g, ?_⟩
  have hf1 : ex0Resolvent α lam hα hlam g unitOne = g unitOne / (lam + α) := by
    rw [ex0Resolvent_apply]; simp [unitOne]
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hf1]
  field_simp [show lam + α ≠ 0 by linarith]; ring

/-- `ex0Resolvent α lam` inverts `lam • I - ex0Generator α` in the sense of
`LinearPMap.IsResolventAt`. -/
theorem isResolventAt_ex0Generator (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam) :
    LinearPMap.IsResolventAt (ex0Generator α) lam (ex0Resolvent α lam hα hlam) where
  mem_domain := ex0Resolvent_mem_domain α lam hα hlam
  smul_sub_apply g := by
    have hAf := ex0Generator_apply_eq_of_hasDerivWithinAt
      ⟨ex0Resolvent α lam hα hlam g, ex0Resolvent_mem_domain α lam hα hlam g⟩
      (hasDerivWithinAt_ex0Resolvent α lam hα hlam g)
    change lam • ex0Resolvent α lam hα hlam g - ex0Generator α _ = g; rw [hAf, sub_sub_cancel]
  apply_smul_sub f := by
    obtain ⟨g, hg, hbc⟩ := f.2; rw [ex0Generator_apply_eq_of_hasDerivWithinAt f hg]
    ext x; rw [ex0Resolvent_apply]
    have hpull : (∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) *
          unitIExtend (lam • (f : C(UnitI, ℝ)) - g) y) =
        Real.exp (lam * (x : ℝ)) * ∫ y in (x : ℝ)..1,
            Real.exp (-lam * y) * (lam * unitIExtend (f : C(UnitI, ℝ)) y - unitIExtend g y) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [show Real.exp (lam * ((x : ℝ) - y)) = Real.exp (lam * (x : ℝ)) * Real.exp (-lam * y) by
          rw [← Real.exp_add]; congr 1; ring,
        show unitIExtend (lam • (f : C(UnitI, ℝ)) - g) y =
          lam * unitIExtend (f : C(UnitI, ℝ)) y - unitIExtend g y by simp [unitIExtend_def],
        mul_assoc]
    have hu : ∀ y ∈ Set.uIcc (x : ℝ) 1,
        HasDerivWithinAt (fun z : ℝ ↦ -Real.exp (-lam * z)) (lam * Real.exp (-lam * y))
          (Set.uIcc (x : ℝ) 1) y := fun y _ ↦
      (((hasDerivAt_id y).const_mul (-lam)).exp.neg.congr_deriv
        (by simp [id_eq]; ring)).hasDerivWithinAt
    have hv : ∀ y ∈ Set.uIcc (x : ℝ) 1,
        HasDerivWithinAt (unitIExtend (f : C(UnitI, ℝ))) (unitIExtend g y)
          (Set.uIcc (x : ℝ) 1) y := fun y hy ↦ by
      rw [Set.uIcc_of_le x.2.2] at hy
      have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans x.2.1 hy.1, hy.2⟩
      simpa only [unitIExtend_of_mem g hy01] using (hg ⟨y, hy01⟩).mono
        (by rw [Set.uIcc_of_le x.2.2]; exact Set.Icc_subset_Icc x.2.1 le_rfl)
    have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivWithinAt hu hv
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      ((continuous_unitIExtend g).intervalIntegrable _ _)
    have hibp_eq :
        ∫ y in (x : ℝ)..1,
          Real.exp (-lam * y) * (lam * unitIExtend (f : C(UnitI, ℝ)) y - unitIExtend g y) =
        Real.exp (-lam * (x : ℝ)) * (f : C(UnitI, ℝ)) x -
          Real.exp (-lam) * (f : C(UnitI, ℝ)) unitOne := by
      rw [show (fun y ↦ Real.exp (-lam * y) *
            (lam * unitIExtend (f : C(UnitI, ℝ)) y - unitIExtend g y)) =
          fun y ↦ lam * Real.exp (-lam * y) * unitIExtend (f : C(UnitI, ℝ)) y +
            -Real.exp (-lam * y) * unitIExtend g y by ext y; ring, hibp]
      simp only [mul_one, unitIExtend_coe, unitOne]
      rw [unitIExtend_of_mem (f : C(UnitI, ℝ)) (right_mem_Icc.mpr zero_le_one)]; ring
    have hbd : ((lam • (f : C(UnitI, ℝ)) - g) unitOne) / (lam + α) =
        (f : C(UnitI, ℝ)) unitOne := by
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
      rw [show g unitOne = -α * (f : C(UnitI, ℝ)) unitOne by linarith]
      field_simp [show lam + α ≠ 0 by linarith]; ring
    change (∫ y in (x : ℝ)..1,
        Real.exp (lam * ((x : ℝ) - y)) * unitIExtend (lam • (f : C(UnitI, ℝ)) - g) y) +
      Real.exp (lam * ((x : ℝ) - 1)) * ((lam • (f : C(UnitI, ℝ)) - g) unitOne / (lam + α)) =
      (f : C(UnitI, ℝ)) x
    rw [hpull, hibp_eq, hbd, mul_sub,
      show Real.exp (lam * (x : ℝ)) * (Real.exp (-lam * (x : ℝ)) * (f : C(UnitI, ℝ)) x) =
        (f : C(UnitI, ℝ)) x by
        rw [← mul_assoc, ← Real.exp_add, show lam * (x : ℝ) + -lam * (x : ℝ) = 0 by ring,
          Real.exp_zero, one_mul],
      show Real.exp (lam * (x : ℝ)) * (Real.exp (-lam) * (f : C(UnitI, ℝ)) unitOne) =
        Real.exp (lam * ((x : ℝ) - 1)) * (f : C(UnitI, ℝ)) unitOne by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring]; ring

private lemma abs_exp_neg_mul_sub_one_add_le {α s t : ℝ} (hα : 0 ≤ α) (hs0 : 0 ≤ s) (hst : s ≤ t) :
    |Real.exp (-α * s) - 1 + α * s| ≤ α ^ 2 * t * s := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (-α * u) - 1 + α * u
  have hd : ∀ u ∈ Set.Icc (0 : ℝ) s,
      HasDerivWithinAt φ (α * (1 - Real.exp (-α * u))) (Set.Icc (0 : ℝ) s) u := fun u _ ↦ by
    have h1 := (((hasDerivAt_id u).const_mul (-α)).exp).congr_deriv
      (show Real.exp (-α * u) * (-α * 1) = -α * Real.exp (-α * u) by ring)
    have h2 : HasDerivAt (fun z : ℝ ↦ -1 + α * z) α u := by
      simpa using ((hasDerivAt_id u).const_mul α).const_add (-1 : ℝ)
    exact (by
      rw [show φ = fun z ↦ Real.exp (-α * z) + (-1 + α * z) by ext z; dsimp [φ]; ring]
      exact (h1.add h2).congr_deriv (by ring) :
      HasDerivAt φ (α * (1 - Real.exp (-α * u))) u).hasDerivWithinAt
  have hbd : ∀ u ∈ Set.Icc (0 : ℝ) s, ‖α * (1 - Real.exp (-α * u))‖ ≤ α ^ 2 * t := fun u hu ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hα, abs_of_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα) hu.1)))]
    have hlin : 1 - Real.exp (-α * u) ≤ α * u := by
      rw [show -α * u = -(α * u) by ring]; linarith [Real.add_one_le_exp (-(α * u))]
    calc α * (1 - Real.exp (-α * u)) ≤ α * (α * u) := mul_le_mul_of_nonneg_left hlin hα
      _ ≤ α * (α * t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu.2.trans hst) hα) hα
      _ = α ^ 2 * t := by ring
  simpa [φ, Real.norm_eq_abs, abs_of_nonneg hs0] using
    (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
      (left_mem_Icc.mpr hs0) (right_mem_Icc.mpr hs0)

private lemma abs_unitIExtend_sub_sub_mul_le {f g : C(UnitI, ℝ)}
    (hg : ∀ y : UnitI, HasDerivWithinAt (unitIExtend f) (g y) (Set.Icc (0 : ℝ) 1) (y : ℝ))
    {x a b : UnitI} (hx : a ≤ x ∧ x ≤ b) {η : ℝ}
    (hη : ∀ y : UnitI, a ≤ y → y ≤ b → |g y - g x| ≤ η) :
    |f b - f a - g x * ((b : ℝ) - (a : ℝ))| ≤ η * ((b : ℝ) - (a : ℝ)) := by
  let φ : ℝ → ℝ := fun z ↦ unitIExtend f z - g x * z
  have hab : (a : ℝ) ≤ (b : ℝ) := hx.1.trans hx.2
  have hd : ∀ z ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivWithinAt φ (unitIExtend g z - g x) (Set.Icc (a : ℝ) (b : ℝ)) z := fun z hz ↦ by
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨a.2.1.trans hz.1, hz.2.trans b.2.2⟩
    exact (by simpa only [unitIExtend_of_mem g hz01] using
      (hg ⟨z, hz01⟩).mono (Set.Icc_subset_Icc a.2.1 b.2.2) :
      HasDerivWithinAt (unitIExtend f) (unitIExtend g z) (Set.Icc (a : ℝ) (b : ℝ)) z).sub
      (by simpa using ((hasDerivAt_id z).const_mul (g x)).hasDerivWithinAt)
  have hbd : ∀ z ∈ Set.Icc (a : ℝ) (b : ℝ), ‖unitIExtend g z - g x‖ ≤ η := fun z hz ↦ by
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨a.2.1.trans hz.1, hz.2.trans b.2.2⟩
    rw [Real.norm_eq_abs, unitIExtend_of_mem g hz01]; exact hη ⟨z, hz01⟩ hz.1 hz.2
  have hmvt := (convex_Icc (a : ℝ) (b : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs, show φ (b : ℝ) - φ (a : ℝ) = f b - f a - g x * ((b : ℝ) - (a : ℝ)) by
    simp only [φ, unitIExtend_coe]; ring, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hab)] at hmvt
  exact hmvt

/-- `ex0Generator α` is a restriction of the generator of `ex0Semigroup α hα`. -/
theorem ex0Generator_le_generator_ex0Semigroup (α : ℝ) (hα : 0 ≤ α) :
    ex0Generator α ≤ (ex0Semigroup α hα).toStronglyContinuousSemigroup.generator := by
  refine (ex0Semigroup α hα).toStronglyContinuousSemigroup.le_generator_of_forall_tendsto
    fun f ↦ ?_
  obtain ⟨g, hg, hbc⟩ := f.2
  rw [ex0Generator_apply_eq_of_hasDerivWithinAt f hg, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε; let η : ℝ := ε / 3; have hη : 0 < η := show 0 < ε / 3 by linarith
  obtain ⟨δ₁, hδ₁, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) η hη
  let C : ℝ := α ^ 2 * ‖(f : C(UnitI, ℝ))‖ + 1; have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨min δ₁ (η / C), lt_min hδ₁ (div_pos hη hC), fun {t} ht0 htdist ↦ ?_⟩
  have ht : 0 < t := ht0; rw [Real.dist_0_eq_abs, abs_of_pos ht] at htdist
  have ht_δ₁ : t < δ₁ := htdist.trans_le (min_le_left _ _)
  have ht_C : t < η / C := htdist.trans_le (min_le_right _ _)
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]; intro x
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply, Real.toNNReal_of_nonneg ht.le,
    ex0Semigroup_apply_apply, smul_eq_mul]
  split_ifs with hxt <;> simp only [NNReal.coe_mk] at hxt ⊢
  · let b : UnitI := ⟨(x : ℝ) + t, by linarith [x.2.1, ht.le], by linarith⟩
    have hmvt := abs_unitIExtend_sub_sub_mul_le hg (a := x) (b := b)
      ⟨le_rfl, show (x : ℝ) ≤ (x : ℝ) + t by linarith⟩ fun y hy1 hy2 ↦ (hmod (by
        rw [Subtype.dist_eq, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hy1))]
        exact (show (y : ℝ) - (x : ℝ) ≤ t by
          have hyb : (y : ℝ) ≤ (b : ℝ) := hy2; dsimp [b] at hyb; linarith).trans_lt ht_δ₁)).le
    rw [show (f : C(UnitI, ℝ)) b - (f : C(UnitI, ℝ)) x - g x * ((b : ℝ) - (x : ℝ)) =
        (f : C(UnitI, ℝ)) b - (f : C(UnitI, ℝ)) x - t * g x by simp [b]; ring] at hmvt
    have hleη : |(f : C(UnitI, ℝ)) b - (f : C(UnitI, ℝ)) x - t * g x| / t ≤ η :=
      (div_le_iff₀ ht).mpr (by simpa [b] using hmvt)
    change |1 / t * ((f : C(UnitI, ℝ)) b - (f : C(UnitI, ℝ)) x) - g x| < ε
    rw [show 1 / t * ((f : C(UnitI, ℝ)) b - (f : C(UnitI, ℝ)) x) - g x =
        ((f : C(UnitI, ℝ)) b - (f : C(UnitI, ℝ)) x - t * g x) / t by field_simp,
      abs_div, abs_of_pos ht]; dsimp [η] at hleη; linarith
  · push Not at hxt
    let s : ℝ := t - (1 - (x : ℝ)); let r : ℝ := 1 - (x : ℝ)
    have hs0 : 0 < s := by dsimp [s]; linarith
    have hst : s ≤ t := by dsimp [s]; linarith [x.2.2]
    have hrt : r < t := by dsimp [r]; linarith
    have hexp_err : |(Real.exp (-α * s) - 1 + α * s) * (f : C(UnitI, ℝ)) unitOne| ≤
        (α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t) * s := by
      rw [abs_mul]
      calc |Real.exp (-α * s) - 1 + α * s| * |(f : C(UnitI, ℝ)) unitOne|
          ≤ (α ^ 2 * t * s) * ‖(f : C(UnitI, ℝ))‖ :=
            mul_le_mul (abs_exp_neg_mul_sub_one_add_le hα hs0.le hst)
              ((f : C(UnitI, ℝ)).norm_coe_le_norm unitOne) (abs_nonneg _) (by positivity)
        _ = (α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t) * s := by ring
    have hg1_err : |s * (g unitOne - g x)| ≤ η * s := by
      rw [abs_mul, abs_of_pos hs0]
      have hdist1 : dist unitOne x < δ₁ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        simpa [unitOne, abs_of_nonneg (show 0 ≤ r by dsimp [r]; linarith [x.2.2]), r] using
          hrt.trans ht_δ₁
      calc s * |g unitOne - g x| ≤ s * η := mul_le_mul_of_nonneg_left (hmod hdist1).le hs0.le
        _ = η * s := mul_comm _ _
    have hmvt : |(f : C(UnitI, ℝ)) unitOne - (f : C(UnitI, ℝ)) x -
        g x * ((unitOne : ℝ) - (x : ℝ))| ≤ η * r :=
      abs_unitIExtend_sub_sub_mul_le hg ⟨le_rfl, x.2.2⟩ (a := x) (b := unitOne)
        fun y hy1 hy2 ↦ (hmod (by
          rw [Subtype.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hy1))]
          exact (show (y : ℝ) - (x : ℝ) ≤ r by
            have hyu : (y : ℝ) ≤ (unitOne : ℝ) := hy2
            simpa [unitOne, r] using hyu).trans_lt (hrt.trans ht_δ₁))).le
    have htotal : |Real.exp (-α * (t - 1 + (x : ℝ))) * (f : C(UnitI, ℝ)) unitOne -
          (f : C(UnitI, ℝ)) x - t * g x| ≤ (α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t + η) * t := by
      have hg1 : g unitOne = -α * (f : C(UnitI, ℝ)) unitOne := by linarith
      rw [show Real.exp (-α * (t - 1 + (x : ℝ))) * (f : C(UnitI, ℝ)) unitOne -
          (f : C(UnitI, ℝ)) x - t * g x =
          ((Real.exp (-α * s) - 1 + α * s) * (f : C(UnitI, ℝ)) unitOne + s * (g unitOne - g x)) +
            ((f : C(UnitI, ℝ)) unitOne - (f : C(UnitI, ℝ)) x - g x * ((unitOne : ℝ) - (x : ℝ))) by
        rw [show t - 1 + (x : ℝ) = s by dsimp [s]; ring, hg1]; dsimp [s, unitOne]; ring]
      calc |((Real.exp (-α * s) - 1 + α * s) * (f : C(UnitI, ℝ)) unitOne + s * (g unitOne - g x)) +
            ((f : C(UnitI, ℝ)) unitOne - (f : C(UnitI, ℝ)) x - g x * ((unitOne : ℝ) - (x : ℝ)))|
          ≤ |(Real.exp (-α * s) - 1 + α * s) * (f : C(UnitI, ℝ)) unitOne| +
            |s * (g unitOne - g x)| +
            |(f : C(UnitI, ℝ)) unitOne - (f : C(UnitI, ℝ)) x - g x * ((unitOne : ℝ) - (x : ℝ))| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t) * s + η * s + η * r :=
            add_le_add (add_le_add hexp_err hg1_err) hmvt
        _ ≤ (α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t) * t + η * t := by
            have hsle : (α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t) * s ≤
                (α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t) * t :=
              mul_le_mul_of_nonneg_left hst (by positivity)
            have hrst : η * s + η * r = η * t := by rw [← mul_add]; dsimp [r, s]; ring
            linarith
        _ = (α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t + η) * t := by ring
    have hct : α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t < η := by
      have h1 : α ^ 2 * ‖(f : C(UnitI, ℝ))‖ < C := by dsimp [C]; linarith
      calc α ^ 2 * ‖(f : C(UnitI, ℝ))‖ * t ≤ C * t := mul_le_mul_of_nonneg_right h1.le ht.le
        _ < C * (η / C) := mul_lt_mul_of_pos_left ht_C hC
        _ = η := mul_div_cancel₀ η hC.ne'
    have hdiv_le := (div_le_iff₀ ht).mpr htotal
    rw [show 1 / t * (Real.exp (-α * (t - 1 + (x : ℝ))) * (f : C(UnitI, ℝ)) unitOne -
          (f : C(UnitI, ℝ)) x) - g x =
        (Real.exp (-α * (t - 1 + (x : ℝ))) * (f : C(UnitI, ℝ)) unitOne -
          (f : C(UnitI, ℝ)) x - t * g x) / t by field_simp,
      abs_div, abs_of_pos ht]; dsimp [η] at hct hdiv_le ⊢; linarith

/-- `ex0Generator α` is the exact infinitesimal generator of `ex0Semigroup α hα`. -/
theorem ex0Generator_eq_generator_ex0Semigroup (α : ℝ) (hα : 0 ≤ α) :
    ex0Generator α = (ex0Semigroup α hα).toStronglyContinuousSemigroup.generator :=
  LinearPMap.eq_of_le_of_mem_resolventSet
    (ex0Generator_le_generator_ex0Semigroup α hα)
    (isResolventAt_ex0Generator α 1 hα one_pos).mem_resolventSet
    ((ex0Semigroup α hα).toStronglyContinuousSemigroup.mem_resolventSet_generator
      (ex0Semigroup α hα).hasGrowthBound one_pos)

/-- `ex0Generator α` is a Feller generator on `C(UnitI, ℝ)` for every `α ≥ 0`. -/
theorem isFellerGeneratorC_ex0Generator (α : ℝ) (hα : 0 ≤ α) :
    IsFellerGeneratorC (ex0Generator α) := by
  rw [ex0Generator_eq_generator_ex0Semigroup α hα]
  exact (isFellerSemigroupC_ex0Semigroup α hα).isFellerGeneratorC_generator

/-- Explicit resolvent formula for `ex0Semigroup α hα`. -/
theorem resolventFun_ex0Semigroup (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam) :
    (ex0Semigroup α hα).resolventFun lam = ex0Resolvent α lam hα hlam := by
  rw [(ex0Semigroup α hα).resolventFun_of_pos hlam,
    ← (ex0Semigroup α hα).generator_resolvent_eq hlam,
    ← ex0Generator_eq_generator_ex0Semigroup α hα]
  exact LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_ex0Generator α lam hα hlam)

/-- Pointwise form of the explicit resolvent formula for `ex0Semigroup α hα`. -/
theorem resolventFun_ex0Semigroup_apply (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam)
    (f : C(UnitI, ℝ)) (x : UnitI) :
    (ex0Semigroup α hα).resolventFun lam f x =
      (∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) * unitIExtend f y) +
        Real.exp (lam * ((x : ℝ) - 1)) * (f unitOne / (lam + α)) := by
  rw [resolventFun_ex0Semigroup α lam hα hlam, ex0Resolvent_apply]

/-- `ex0Semigroup α hα` is conservative if and only if `α = 0`. -/
theorem isConservative_ex0Semigroup_iff (α : ℝ) (hα : 0 ≤ α) :
    IsFellerSemigroupC.isConservative (ex0Semigroup α hα) ↔ α = 0 := by
  constructor
  · intro hcons
    have h1 := congrArg (fun g : C(UnitI, ℝ) ↦ g unitOne)
      (IsFellerSemigroupC.isConservative_iff.mp hcons 1)
    rw [ex0Semigroup_apply_apply] at h1; split_ifs at h1 with hle
    · simp only [NNReal.coe_one, unitOne] at hle; exfalso; norm_num at hle
    · simp only [NNReal.coe_one, ContinuousMap.one_apply, mul_one, unitOne, sub_self,
        zero_add] at h1
      change Real.exp (-α) = 1 at h1; linarith [Real.exp_injective (h1.trans Real.exp_zero.symm)]
  · rintro rfl
    refine IsFellerSemigroupC.isConservative_iff.mpr fun t ↦ ?_
    ext x; rw [ex0Semigroup_apply, ex0Op_apply_eq_projIcc]; simp

/-- Explicit lifetime exit law formula for `ex0Semigroup α hα`. -/
theorem lifetimeExitLaw_ex0Semigroup_apply (α lam : ℝ) (hα : 0 ≤ α) (hlam : 0 < lam)
    (x : UnitI) : lifetimeExitLaw (ex0Semigroup α hα).resolventFun lam x =
      Real.exp (lam * ((x : ℝ) - 1)) * (α / (lam + α)) := by
  rw [lifetimeExitLaw_apply, resolventFun_ex0Semigroup_apply α lam hα hlam 1 x]
  have hint : ∫ y in (x : ℝ)..1, Real.exp (lam * ((x : ℝ) - y)) * unitIExtend (1 : C(UnitI, ℝ)) y =
      lam⁻¹ * (1 - Real.exp (lam * ((x : ℝ) - 1))) := by
    rw [show (fun y : ℝ ↦ Real.exp (lam * ((x : ℝ) - y)) * unitIExtend (1 : C(UnitI, ℝ)) y) =
        fun y ↦ Real.exp (lam * ((x : ℝ) - y)) by ext y; simp [unitIExtend_def]]
    have hd : ∀ y ∈ Set.uIcc (x : ℝ) 1,
        HasDerivAt (fun z : ℝ ↦ -lam⁻¹ * Real.exp (lam * ((x : ℝ) - z)))
          (Real.exp (lam * ((x : ℝ) - y))) y := fun y _ ↦ by
      have hex := (((hasDerivAt_id y).const_sub (x : ℝ)).const_mul lam).exp
      refine (hex.const_mul (-lam⁻¹)).congr_deriv ?_; simp only [id_eq]; field_simp [hlam.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _)]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; ring
  rw [hint]; simp only [ContinuousMap.one_apply]
  field_simp [hlam.ne', show lam + α ≠ 0 by linarith]; ring

/-- For `α > 0`, the transport-exit generator `ex0Generator α` has trivial kernel. -/
theorem ker_ex0Generator_eq_bot {α : ℝ} (hα : 0 < α) : (ex0Generator α).ker = ⊥ := by
  rw [LinearPMap.ker_eq_bot']; rintro f hAf; obtain ⟨g, hg, hbc⟩ := f.2
  have hg0 : g = 0 := by rw [← ex0Generator_apply_eq_of_hasDerivWithinAt f hg]; exact hAf
  have hf_const : ∀ x : UnitI, (f : C(UnitI, ℝ)) x = (f : C(UnitI, ℝ)) unitOne := fun x ↦ by
    have hmvt := abs_unitIExtend_sub_sub_mul_le hg ⟨le_rfl, x.2.2⟩ (a := x) (b := unitOne)
      (η := 0) fun y _ _ ↦ by simp [hg0]
    simp only [hg0, ContinuousMap.zero_apply, zero_mul, sub_zero, abs_nonpos_iff] at hmvt
    exact (sub_eq_zero.mp hmvt).symm
  have hf1 : (f : C(UnitI, ℝ)) unitOne = 0 := by
    have hg1 : g unitOne = 0 := by simp [hg0]
    rw [hg1, zero_add] at hbc; exact (mul_eq_zero.mp hbc).resolve_left hα.ne'
  ext x; exact (hf_const x).trans hf1

/-- For `α > 0`, the transport-exit process on `[0, 1]` has a regular Feller exit boundary with
`1` exit point. -/
theorem hasRegularFellerBoundary_ex0Semigroup {α : ℝ} (hα : 0 < α) :
    HasRegularFellerBoundary (ex0Semigroup α hα.le).resolventFun 1 := by
  have hR := IsFellerResolvent.of_semigroup (isFellerSemigroupC_ex0Semigroup α hα.le)
  have hker : ∀ f : C(UnitI, ℝ),
      (∃ lam : ℝ, 0 < lam ∧ lam • (ex0Semigroup α hα.le).resolventFun lam f = f) → f = 0 :=
    (fixedPoint_eq_zero_iff_ker_eq_bot (fun _ _ ↦ rfl)).mpr (by
      rw [← ex0Generator_eq_generator_ex0Semigroup α hα.le]; exact ker_ex0Generator_eq_bot hα)
  have hnt : (1 : ℝ) • (ex0Semigroup α hα.le).resolventFun 1 1 ≠ (1 : C(UnitI, ℝ)) := fun heq ↦ by
    have hval := congrArg (fun g : C(UnitI, ℝ) ↦ g unitOne) heq
    rw [one_smul, ContinuousMap.one_apply] at hval
    have hlife := lifetimeExitLaw_ex0Semigroup_apply α 1 hα.le one_pos unitOne
    rw [lifetimeExitLaw_apply, hval, mul_one, sub_self] at hlife
    simp only [unitOne, sub_self, mul_zero, Real.exp_zero, one_mul] at hlife
    linarith [div_pos hα (by linarith : (0 : ℝ) < 1 + α)]
  exact ⟨fun _ ↦ 1, hker, fun _ ↦ IsFellerResolvent.isExcessive_one hR,
    fun _ ↦ ⟨1, one_pos, hnt⟩, by simp⟩

end Ex0

/-! ### 2. Lifetime exit-law proposition and Markov realization witness -/

section LifetimeProposition

/-- Lifetime of an `Option S`-valued process absorbed at the cemetery state `none`, defined as the
hitting time of `none` in `ℝ≥0∞`. -/
def processLifetime {S Ω : Type*} (X : ℝ≥0 → Ω → Option S) (ω : Ω) : ℝ≥0∞ :=
  sInf { t : ℝ≥0∞ | ∃ r : ℝ≥0, t = (r : ℝ≥0∞) ∧ X r ω = none }

/-- Definitional unfolding of `processLifetime`. -/
theorem processLifetime_def {S Ω : Type*} (X : ℝ≥0 → Ω → Option S) (ω : Ω) :
    processLifetime X ω = sInf { t : ℝ≥0∞ | ∃ r : ℝ≥0, t = (r : ℝ≥0∞) ∧ X r ω = none } := rfl

private theorem exists_gt_isSome_of_continuousWithinAt {S : Type*} {X : ℝ≥0 → Option S}
    (hright : ∀ t : ℝ≥0, ContinuousWithinAt (fun u ↦ (X u).isSome) (Set.Ici t) t)
    {t : ℝ≥0} (ht : (X t).isSome = true) : ∃ r : ℝ≥0, t < r ∧ (X r).isSome = true := by
  have hopen : IsOpen ({true} : Set Bool) := isOpen_discrete _
  have hmem : ((fun u : ℝ≥0 ↦ (X u).isSome) ⁻¹' {true}) ∈ nhdsWithin t (Set.Ici t) :=
    (hright t).preimage_mem_nhdsWithin (hopen.mem_nhds (by simpa using ht))
  rw [Metric.mem_nhdsWithin_iff] at hmem; obtain ⟨δ, hδ, hball⟩ := hmem
  let step : ℝ≥0 := ⟨δ / 2, by positivity⟩
  have hstep_pos : (0 : ℝ≥0) < step :=
    NNReal.coe_lt_coe.mp (show (0 : ℝ) < (step : ℝ) from half_pos hδ)
  refine ⟨t + step, lt_add_of_pos_right t hstep_pos,
    hball ⟨?_, le_add_of_nonneg_right step.coe_nonneg⟩⟩
  rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left,
    show ((step : ℝ≥0) : ℝ) = δ / 2 from rfl, abs_of_pos (half_pos hδ)]; linarith

/-- Characterization of `t < processLifetime X ω` under absorption at `none` and right-continuity
of the non-cemetery indicator. -/
theorem lt_processLifetime_iff {S Ω : Type*} {X : ℝ≥0 → Ω → Option S}
    (habsorb : ∀ ⦃s t : ℝ≥0⦄ ⦃ω : Ω⦄, s ≤ t → X s ω = none → X t ω = none)
    (hright : ∀ (t : ℝ≥0) (ω : Ω),
      ContinuousWithinAt (fun u : ℝ≥0 ↦ (X u ω).isSome) (Set.Ici t) t)
    (t : ℝ≥0) (ω : Ω) : (t : ℝ≥0∞) < processLifetime X ω ↔ (X t ω).isSome = true := by
  constructor
  · intro hlt; by_contra hfalse
    have hnone : X t ω = none := by cases hX : X t ω <;> simp_all
    exact absurd hlt (not_lt.mpr (sInf_le ⟨t, rfl, hnone⟩))
  · intro hsome
    obtain ⟨r, htr, hrsome⟩ := exists_gt_isSome_of_continuousWithinAt (fun u ↦ hright u ω) hsome
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr htr) (le_sInf ?_)
    rintro _ ⟨u, rfl, hu⟩; rw [ENNReal.coe_le_coe]; by_contra hlt; push Not at hlt
    have hrnone : X r ω = none := habsorb hlt.le hu
    rw [hrnone] at hrsome; simp at hrsome

/-- Under absorption, right-continuity of `(X · ω).isSome`, and pointwise measurability of
`(X t ·).isSome`, the lifetime `processLifetime X` is measurable. -/
theorem measurable_processLifetime {S Ω : Type*} [MeasurableSpace Ω] {X : ℝ≥0 → Ω → Option S}
    (habsorb : ∀ ⦃s t : ℝ≥0⦄ ⦃ω : Ω⦄, s ≤ t → X s ω = none → X t ω = none)
    (hright : ∀ (t : ℝ≥0) (ω : Ω),
      ContinuousWithinAt (fun u : ℝ≥0 ↦ (X u ω).isSome) (Set.Ici t) t)
    (hmeas : ∀ t : ℝ≥0, Measurable (fun ω : Ω ↦ (X t ω).isSome)) :
    Measurable (processLifetime X) := by
  refine measurable_of_Ioi fun a ↦ ?_
  rcases eq_or_ne a ⊤ with rfl | hne
  · simp
  · lift a to ℝ≥0 using hne
    rw [show processLifetime X ⁻¹' Set.Ioi (a : ℝ≥0∞) =
        (fun ω : Ω ↦ (X a ω).isSome) ⁻¹' {true} by
      ext ω; simp [lt_processLifetime_iff habsorb hright a ω]]
    exact (hmeas a) (measurableSet_singleton true)

private theorem measurable_lt_processLifetime_prod {S Ω : Type*} [MeasurableSpace Ω]
    {X : ℝ≥0 → Ω → Option S}
    (habsorb : ∀ ⦃s t : ℝ≥0⦄ ⦃ω : Ω⦄, s ≤ t → X s ω = none → X t ω = none)
    (hright : ∀ (t : ℝ≥0) (ω : Ω),
      ContinuousWithinAt (fun u : ℝ≥0 ↦ (X u ω).isSome) (Set.Ici t) t)
    (hmeas : ∀ t : ℝ≥0, Measurable (fun ω : Ω ↦ (X t ω).isSome)) :
    MeasurableSet { p : ℝ × Ω | (p.1.toNNReal : ℝ≥0∞) < processLifetime X p.2 } := by
  have hτ : Measurable (processLifetime X) := measurable_processLifetime habsorb hright hmeas
  have hset : { p : ℝ × Ω | (p.1.toNNReal : ℝ≥0∞) < processLifetime X p.2 } =
      ⋃ q : { q : ℚ // 0 ≤ q },
        { t : ℝ | (t.toNNReal : ℝ) < (q : ℚ) } ×ˢ
          { ω : Ω | ENNReal.ofReal (q : ℝ) < processLifetime X ω } := by
    ext ⟨t, ω⟩; simp only [Set.mem_ofPred_eq, mem_iUnion, mem_prod]
    constructor
    · intro hlt; by_cases htop : processLifetime X ω = ⊤
      · refine ⟨⟨(Nat.floor t.toNNReal + 1 : ℕ), by positivity⟩, ?_, ?_⟩
        · simp only [Rat.cast_natCast]; exact_mod_cast Nat.lt_floor_add_one (t.toNNReal : ℝ)
        · rw [htop]; exact ENNReal.ofReal_lt_top
      · lift processLifetime X ω to ℝ≥0 using htop with a ha
        rw [ENNReal.coe_lt_coe] at hlt
        obtain ⟨q, hqt, hqa⟩ := exists_rat_btwn (show (t.toNNReal : ℝ) < (a : ℝ) from hlt)
        refine ⟨⟨q, by exact_mod_cast (t.toNNReal.2.trans hqt.le)⟩, hqt, ?_⟩
        rwa [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_ofReal_iff (by linarith [NNReal.coe_nonneg t.toNNReal])]
    · rintro ⟨⟨q, hq0⟩, hqt, hqa⟩
      have h1 : (t.toNNReal : ℝ≥0∞) ≤ ENNReal.ofReal (q : ℝ) := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hqt.le
      exact lt_of_le_of_lt h1 hqa
  rw [hset]
  refine MeasurableSet.iUnion fun ⟨q, hq0⟩ ↦ MeasurableSet.prod ?_ (hτ measurableSet_Ioi)
  exact (measurable_real_toNNReal.subtype_coe) (measurableSet_Iio : MeasurableSet (Set.Iio _))

private lemma lintegral_mul_exp_neg_Ioi {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (lam * Real.exp (-(lam * t))) = 1 := by
  have hint_fn : Integrable (fun t : ℝ ↦ lam * Real.exp (-(lam * t)))
      (volume.restrict (Set.Ioi 0)) :=
    ((exp_neg_integrableOn_Ioi 0 hlam).const_mul lam).congr
      (ae_of_all _ fun t ↦ by dsimp; rw [neg_mul])
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-(lam * u))) (lam * Real.exp (-(lam * t))) t :=
    fun t _ ↦ (((hasDerivAt_id t).const_mul lam).neg.exp.neg).congr_deriv (by simp [id_eq]; ring)
  have htend : Tendsto (fun u : ℝ ↦ -Real.exp (-(lam * u))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hlam)).neg
  have heval : ∫ t in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * t)) = 1 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      (by fun_prop : Continuous (fun u : ℝ ↦ -Real.exp (-(lam * u)))).continuousWithinAt
      hderiv hint_fn htend]; simp
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fn
    (ae_of_all _ fun t ↦ mul_nonneg hlam.le (Real.exp_nonneg _)), heval, ENNReal.ofReal_one]

private lemma lintegral_mul_exp_neg_Ioo {lam a : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
        (if t < a then ENNReal.ofReal (lam * Real.exp (-(lam * t))) else 0) =
      ENNReal.ofReal (1 - Real.exp (-lam * a)) := by
  rw [show (fun t : ℝ ↦ if t < a then ENNReal.ofReal (lam * Real.exp (-(lam * t))) else 0) =
      Set.indicator (Set.Iio a) (fun t : ℝ ↦ ENNReal.ofReal (lam * Real.exp (-(lam * t)))) by
      ext t; simp [Set.indicator],
    lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    show Set.Iio a ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 a by ext t; simp [and_comm],
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hint_fn : IntegrableOn (fun t : ℝ ↦ lam * Real.exp (-(lam * t))) (Set.Ioc 0 a) :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) a,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-(lam * u))) (lam * Real.exp (-(lam * t))) t :=
    fun t _ ↦ (((hasDerivAt_id t).const_mul lam).neg.exp.neg).congr_deriv (by simp [id_eq]; ring)
  have heval : ∫ t in Set.Ioc 0 a, lam * Real.exp (-(lam * t)) = 1 - Real.exp (-lam * a) := by
    rw [← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr hint_fn)]
    simp only [mul_zero, neg_zero, Real.exp_zero, neg_mul]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint_fn
    (ae_of_all _ fun t ↦ mul_nonneg hlam.le (Real.exp_nonneg _)), heval]

/-- For any Feller semigroup `T` on a compact space `S` associated with an `Option S`-valued
process `X` absorbed at `none` with right-continuous non-cemetery indicator and measurable
evaluations satisfying the marginal identity for `1_S`, the lifetime exit law equals the Laplace
transform of `processLifetime X`. -/
theorem lifetimeExitLaw_eq_integral_exp_processLifetime
    {S Ω : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace Ω] {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T)
    {P : S → Measure Ω} [∀ x : S, IsProbabilityMeasure (P x)] {X : ℝ≥0 → Ω → Option S}
    (habsorb : ∀ ⦃s t : ℝ≥0⦄ ⦃ω : Ω⦄, s ≤ t → X s ω = none → X t ω = none)
    (hright : ∀ (t : ℝ≥0) (ω : Ω),
      ContinuousWithinAt (fun u : ℝ≥0 ↦ (X u ω).isSome) (Set.Ici t) t)
    (hmeas : ∀ t : ℝ≥0, Measurable (fun ω : Ω ↦ (X t ω).isSome))
    (hsemigroup : ∀ (x : S) (t : ℝ≥0),
      ∫ ω, Option.elim (X t ω) (0 : ℝ) (fun _ ↦ 1) ∂(P x) = T t 1 x)
    {lam : ℝ} (hlam : 0 < lam) (x : S) :
    lifetimeExitLaw T.resolventFun lam x =
      ∫ ω, { ω' : Ω | processLifetime X ω' < ⊤ }.indicator
        (fun ω' ↦ Real.exp (-lam * (processLifetime X ω').toReal)) ω ∂(P x) := by
  let τ := processLifetime X
  have hτ : Measurable τ := measurable_processLifetime habsorb hright hmeas
  have hjoint : MeasurableSet { p : ℝ × Ω | (p.1.toNNReal : ℝ≥0∞) < τ p.2 } :=
    measurable_lt_processLifetime_prod habsorb hright hmeas
  let F : ℝ → Ω → ℝ≥0∞ := fun t ω ↦
    ENNReal.ofReal (lam * Real.exp (-(lam * t))) * if (t.toNNReal : ℝ≥0∞) < τ ω then 1 else 0
  have hF_meas : Measurable (Function.uncurry F) :=
    (((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).measurable.comp
      measurable_fst).ennreal_ofReal).mul
      (Measurable.ite hjoint measurable_const measurable_const)
  have hT1_nn : ∀ t : ℝ≥0, 0 ≤ T t 1 x := fun t ↦
    (hT.isNonnegativeOp t).apply_apply_nonneg (ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one) x
  have hres_eval : lam * T.resolventFun lam 1 x =
      ∫ t in Set.Ioi (0 : ℝ), lam * Real.exp (-(lam * t)) * T t.toNNReal 1 x := by
    rw [T.resolventFun_of_pos hlam, ContractionSemigroup.resolvent_apply]
    have heval := (ContinuousMap.evalCLM ℝ x).integral_comp_comm
      (T.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand T.hasGrowthBound lam hlam 1)
    rw [← ContinuousMap.evalCLM_apply ℝ x
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(lam * t)) • T.realOperator t 1), ← heval,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
      StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]; ring
  have hres_lint : ENNReal.ofReal (lam * T.resolventFun lam 1 x) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω, F t ω ∂(P x) := by
    have hint_on : IntegrableOn (fun t ↦ lam * Real.exp (-(lam * t)) * T t.toNNReal 1 x)
        (Set.Ioi 0) :=
      (((ContinuousMap.evalCLM ℝ x).integrable_comp
        (T.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
          T.hasGrowthBound lam hlam 1)).const_mul lam).congr (ae_of_all _ fun t ↦ by
        simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
          StronglyContinuousSemigroup.realOperator_def,
          ContractionSemigroup.toStronglyContinuousSemigroup_apply]; ring)
    rw [hres_eval, ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ fun t ↦
      mul_nonneg (mul_nonneg hlam.le (Real.exp_nonneg _)) (hT1_nn t.toNNReal))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have hset_meas : MeasurableSet { ω : Ω | (t.toNNReal : ℝ≥0∞) < τ ω } :=
      hjoint.preimage measurable_prodMk_left
    have hP_eval : ENNReal.ofReal (T t.toNNReal 1 x) =
        ∫⁻ ω, (if (t.toNNReal : ℝ≥0∞) < τ ω then (1 : ℝ≥0∞) else 0) ∂(P x) := by
      have hfn : ∀ ω, Option.elim (X t.toNNReal ω) (0 : ℝ) (fun _ ↦ 1) =
          if (t.toNNReal : ℝ≥0∞) < τ ω then (1 : ℝ) else 0 := fun ω ↦ by
        change Option.elim (X t.toNNReal ω) (0 : ℝ) (fun _ ↦ 1) =
          if (t.toNNReal : ℝ≥0∞) < processLifetime X ω then 1 else 0
        simp_rw [lt_processLifetime_iff habsorb hright t.toNNReal ω]; cases X t.toNNReal ω <;> simp
      have hint_ω : Integrable (fun ω ↦ Option.elim (X t.toNNReal ω) (0 : ℝ) (fun _ ↦ 1))
          (P x) := by
        rw [show (fun ω ↦ Option.elim (X t.toNNReal ω) (0 : ℝ) (fun _ ↦ 1)) =
            fun ω ↦ if (t.toNNReal : ℝ≥0∞) < τ ω then (1 : ℝ) else 0 from funext hfn]
        exact Integrable.of_bound
          (Measurable.ite hset_meas measurable_const measurable_const).aestronglyMeasurable
          1 (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
      rw [← hsemigroup x t.toNNReal, ofReal_integral_eq_lintegral_ofReal hint_ω
        (ae_of_all _ fun ω ↦ by rcases hX : X t.toNNReal ω with _ | _ <;> simp [hX])]
      refine lintegral_congr fun ω ↦ ?_; rw [hfn ω]; split_ifs <;> simp
    rw [ENNReal.ofReal_mul (mul_nonneg hlam.le (Real.exp_nonneg _)), hP_eval,
      ← lintegral_const_mul _ (Measurable.ite hset_meas measurable_const measurable_const)]
  let g : Ω → ℝ := fun ω ↦
    1 - { ω' : Ω | τ ω' < ⊤ }.indicator (fun ω' ↦ Real.exp (-lam * (τ ω').toReal)) ω
  have hg_nonneg : ∀ ω : Ω, 0 ≤ g ω := fun ω ↦ by
    dsimp [g]; by_cases hω : τ ω < ⊤
    · rw [Set.indicator_of_mem hω, sub_nonneg, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ENNReal.toReal_nonneg
    · rw [Set.indicator_of_notMem hω, sub_zero]; exact zero_le_one
  have hinner : ∀ ω : Ω, (∫⁻ t in Set.Ioi (0 : ℝ), F t ω) = ENNReal.ofReal (g ω) := fun ω ↦ by
    by_cases hω_lt : τ ω < ⊤
    · have hω_mem : ω ∈ { ω' : Ω | τ ω' < ⊤ } := hω_lt
      lift τ ω to ℝ≥0 using hω_lt.ne with a ha
      have hF_eq : Set.EqOn (fun t : ℝ ↦ F t ω)
          (fun t : ℝ ↦ if t < (a : ℝ) then ENNReal.ofReal (lam * Real.exp (-(lam * t))) else 0)
          (Set.Ioi 0) := fun t (ht : 0 < t) ↦ by
        dsimp [F]
        have hlt_iff : (t.toNNReal : ℝ≥0∞) < (a : ℝ≥0∞) ↔ t < (a : ℝ) := by
          rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le]
        simp_rw [← ha, hlt_iff]; split_ifs <;> simp
      rw [(setLIntegral_congr_fun measurableSet_Ioi hF_eq).trans
        (lintegral_mul_exp_neg_Ioo hlam a.2)]
      dsimp [g]; rw [Set.indicator_of_mem hω_mem, ← ha, ENNReal.coe_toReal]
    · have hF_eq : Set.EqOn (fun t : ℝ ↦ F t ω)
          (fun t : ℝ ↦ ENNReal.ofReal (lam * Real.exp (-(lam * t)))) (Set.Ioi 0) := fun t _ ↦ by
        dsimp [F]; simp [top_le_iff.mp (not_lt.mp hω_lt), ENNReal.coe_lt_top]
      rw [(setLIntegral_congr_fun measurableSet_Ioi hF_eq).trans (lintegral_mul_exp_neg_Ioi hlam)]
      dsimp [g]; rw [Set.indicator_of_notMem hω_lt, sub_zero, ENNReal.ofReal_one]
  have hg_int : Integrable g (P x) := (integrable_const (1 : ℝ)).sub (Integrable.of_bound
    (Measurable.indicator (Real.continuous_exp.measurable.comp
      (measurable_const.mul hτ.ennreal_toReal)) (hτ measurableSet_Iio)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; by_cases hω : τ ω < ⊤
      · rw [Set.indicator_of_mem hω, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ENNReal.toReal_nonneg
      · rw [Set.indicator_of_notMem hω, abs_zero]; exact zero_le_one))
  have heq_g : lam * T.resolventFun lam 1 x = ∫ ω, g ω ∂(P x) := by
    have hswap : (∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ ω, F t ω ∂(P x)) =
        ∫⁻ ω, ENNReal.ofReal (g ω) ∂(P x) := by
      rw [lintegral_lintegral_swap hF_meas.aemeasurable]; exact lintegral_congr hinner
    have htoReal := congrArg ENNReal.toReal (hres_lint.trans hswap)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hlam.le
        ((hT.isNonnegativeOp_resolventFun lam).apply_apply_nonneg
          (ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one) x)),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hg_nonneg)] at htoReal
  rw [lifetimeExitLaw_apply, heq_g, show (1 : ℝ) = ∫ _, (1 : ℝ) ∂(P x) by simp,
    ← integral_sub (integrable_const (1 : ℝ)) hg_int]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp [g]; ring

/-- Joint probability measure `δ_{x₀} ⊗ Exp(α)` on `UnitI × ℝ≥0` for realizing the
transport-exit process starting at `x₀ : UnitI`. -/
def ex0Measure (α : ℝ) (x₀ : UnitI) : Measure (UnitI × ℝ≥0) :=
  (Measure.dirac x₀).prod (TauCeti.Probability.nnrealExpMeasure α)

/-- Definitional unfolding of `ex0Measure`. -/
theorem ex0Measure_def (α : ℝ) (x₀ : UnitI) :
    ex0Measure α x₀ = (Measure.dirac x₀).prod (TauCeti.Probability.nnrealExpMeasure α) := rfl

/-- For `α > 0`, `ex0Measure α x₀` is a probability measure on `UnitI × ℝ≥0`. -/
theorem isProbabilityMeasure_ex0Measure {α : ℝ} (hα : 0 < α) (x₀ : UnitI) :
    IsProbabilityMeasure (ex0Measure α x₀) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hα
  rw [ex0Measure_def]; infer_instance

/-- Concrete `Option UnitI`-valued trajectory of the transport-exit process on `UnitI × ℝ≥0`. -/
def ex0Process (t : ℝ≥0) (ω : UnitI × ℝ≥0) : Option UnitI :=
  if (t : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ) then
    some (Set.projIcc 0 1 zero_le_one ((ω.1 : ℝ) + (t : ℝ)))
  else none

/-- Definitional unfolding of `ex0Process`. -/
theorem ex0Process_def (t : ℝ≥0) (ω : UnitI × ℝ≥0) : ex0Process t ω =
    if (t : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ) then
      some (Set.projIcc 0 1 zero_le_one ((ω.1 : ℝ) + (t : ℝ))) else none := rfl

/-- Non-cemetery indicator characterization for `ex0Process`. -/
@[simp] theorem ex0Process_isSome_iff (t : ℝ≥0) (ω : UnitI × ℝ≥0) :
    (ex0Process t ω).isSome = true ↔ (t : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ) := by
  rw [ex0Process_def]; split_ifs with h <;> simp [h]

/-- `ex0Process` is absorbed at the cemetery state `none`. -/
theorem ex0Process_absorb {s t : ℝ≥0} {ω : UnitI × ℝ≥0} (hst : s ≤ t)
    (hs : ex0Process s ω = none) : ex0Process t ω = none := by
  by_cases h1 : (s : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ)
  · simp [ex0Process_def, h1] at hs
  · exact (ex0Process_def t ω).trans (ite_eq_right_iff.mpr fun h ↦
      absurd h (not_lt.mpr ((not_lt.mp h1).trans hst)))

/-- The non-cemetery indicator `t ↦ (ex0Process t ω).isSome` is right-continuous. -/
theorem ex0Process_rightContinuous (t : ℝ≥0) (ω : UnitI × ℝ≥0) :
    ContinuousWithinAt (fun u : ℝ≥0 ↦ (ex0Process u ω).isSome) (Set.Ici t) t := by
  by_cases ht : (t : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ)
  · let mid : ℝ := ((t : ℝ) + ((1 - (ω.1 : ℝ)) + (ω.2 : ℝ))) / 2
    have hmid_pos : (t : ℝ) < mid := by dsimp [mid]; linarith
    have hmid_lt : mid < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ) := by dsimp [mid]; linarith
    refine continuousWithinAt_const.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds
        (by exact_mod_cast hmid_pos : t < ⟨mid, by linarith [t.coe_nonneg, hmid_pos]⟩))]
        with u hu
      rw [Bool.eq_iff_iff, ex0Process_isSome_iff, ex0Process_isSome_iff]
      exact ⟨fun _ ↦ ht, fun _ ↦ lt_trans hu hmid_lt⟩) rfl
  · refine continuousWithinAt_const.congr_of_eventuallyEq (by
      filter_upwards [self_mem_nhdsWithin] with u (hu : t ≤ u)
      have hu_not : ¬ ((u : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ)) := by
        have hu' : (t : ℝ) ≤ (u : ℝ) := hu; linarith
      rw [Bool.eq_iff_iff, ex0Process_isSome_iff, ex0Process_isSome_iff]
      exact ⟨fun h ↦ absurd h hu_not, fun h ↦ absurd h ht⟩) rfl

/-- For every `t : ℝ≥0`, `ω ↦ (ex0Process t ω).isSome` is measurable on `UnitI × ℝ≥0`. -/
theorem ex0Process_measurable_isSome (t : ℝ≥0) :
    Measurable (fun ω : UnitI × ℝ≥0 ↦ (ex0Process t ω).isSome) := by
  rw [show (fun ω : UnitI × ℝ≥0 ↦ (ex0Process t ω).isSome) =
      fun ω ↦ if (t : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ) then true else false by
    ext ω; rw [ex0Process_def]; split_ifs <;> simp]
  exact Measurable.ite (isOpen_lt continuous_const (by fun_prop :
    Continuous fun ω : UnitI × ℝ≥0 ↦ (1 - (ω.1 : ℝ)) + (ω.2 : ℝ))).measurableSet
    measurable_const measurable_const

/-- Exact hitting time of the cemetery state for `ex0Process`: `τ(x₀, e) = (1 - x₀) + e`. -/
theorem processLifetime_ex0Process (ω : UnitI × ℝ≥0) :
    processLifetime ex0Process ω = ENNReal.ofReal ((1 - (ω.1 : ℝ)) + (ω.2 : ℝ)) := by
  let T₀ : ℝ≥0 := ⟨(1 - (ω.1 : ℝ)) + (ω.2 : ℝ), by linarith [ω.1.2.2, ω.2.coe_nonneg]⟩
  rw [show ENNReal.ofReal ((1 - (ω.1 : ℝ)) + (ω.2 : ℝ)) = (T₀ : ℝ≥0∞) by
    rw [← ENNReal.ofReal_coe_nnreal]; rfl]
  apply le_antisymm
  · refine sInf_le ⟨T₀, rfl, ?_⟩
    rw [ex0Process_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by
      change ¬ ((1 - (ω.1 : ℝ)) + (ω.2 : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ)); exact lt_irrefl _)
  · refine le_sInf ?_; rintro _ ⟨r, rfl, hr⟩; rw [ENNReal.coe_le_coe]
    rw [ex0Process_def] at hr; by_contra hlt; push Not at hlt
    have hlt' : (r : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ) := hlt; simp [hlt'] at hr

/-- Full Markov-semigroup marginal identity for `ex0Process` on all `f : C(UnitI, ℝ)`. -/
theorem ex0Process_semigroup_apply {α : ℝ} (hα : 0 < α) (x₀ : UnitI) (t : ℝ≥0)
    (f : C(UnitI, ℝ)) :
    ∫ ω, Option.elim (ex0Process t ω) (0 : ℝ) f ∂(ex0Measure α x₀) =
      ex0Semigroup α hα.le t f x₀ := by
  have _ : IsProbabilityMeasure (ex0Measure α x₀) := isProbabilityMeasure_ex0Measure hα x₀
  have _ : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure α) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hα
  have _ : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have hF_meas : Measurable (fun ω : UnitI × ℝ≥0 ↦ Option.elim (ex0Process t ω) (0 : ℝ) f) := by
    rw [show (fun ω : UnitI × ℝ≥0 ↦ Option.elim (ex0Process t ω) (0 : ℝ) f) =
        fun ω ↦ if (t : ℝ) < (1 - (ω.1 : ℝ)) + (ω.2 : ℝ) then
          f (Set.projIcc 0 1 zero_le_one ((ω.1 : ℝ) + (t : ℝ))) else 0 by
      ext ω; rw [ex0Process_def]; split_ifs <;> rfl]
    exact Measurable.ite (isOpen_lt continuous_const (by fun_prop :
      Continuous fun ω : UnitI × ℝ≥0 ↦ (1 - (ω.1 : ℝ)) + (ω.2 : ℝ))).measurableSet
      (by fun_prop : Continuous fun ω : UnitI × ℝ≥0 ↦
        f (Set.projIcc 0 1 zero_le_one ((ω.1 : ℝ) + (t : ℝ)))).measurable measurable_const
  have hF_int : Integrable (fun ω : UnitI × ℝ≥0 ↦ Option.elim (ex0Process t ω) (0 : ℝ) f)
      (ex0Measure α x₀) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable ‖f‖ (ae_of_all _ fun ω ↦ by
      rw [ex0Process_def]; split_ifs
      · simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
      · simp [norm_nonneg])
  have hae : (fun y : ℝ ↦ Option.elim (ex0Process t (x₀, y.toNNReal)) (0 : ℝ) f) =ᵐ[expMeasure α]
      fun y : ℝ ↦ if (t : ℝ) - (1 - (x₀ : ℝ)) < y then
        f (Set.projIcc 0 1 zero_le_one ((x₀ : ℝ) + (t : ℝ))) else 0 := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure α] with y (hy : 0 < y)
    simp only [ex0Process_def, Real.coe_toNNReal y hy.le]
    by_cases hlt : (t : ℝ) < (1 - (x₀ : ℝ)) + y
    · rw [ite_eq_left hlt, ite_eq_left (by linarith : (t : ℝ) - (1 - (x₀ : ℝ)) < y)]; rfl
    · rw [ite_eq_right hlt, ite_eq_right (by linarith : ¬ ((t : ℝ) - (1 - (x₀ : ℝ)) < y))]; rfl
  rw [ex0Measure_def, MeasureTheory.integral_prod _ hF_int,
    MeasureTheory.integral_dirac' _ x₀ hF_meas.stronglyMeasurable.integral_prod_right,
    TauCeti.Probability.nnrealExpMeasure_def,
    MeasureTheory.integral_map (f := fun e : ℝ≥0 ↦ Option.elim (ex0Process t (x₀, e)) (0 : ℝ) f)
      continuous_real_toNNReal.aemeasurable
      (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable,
    integral_congr_ae hae, show (∫ y : ℝ, if (t : ℝ) - (1 - (x₀ : ℝ)) < y then
        f (Set.projIcc 0 1 zero_le_one ((x₀ : ℝ) + (t : ℝ))) else 0 ∂(expMeasure α)) =
      (∫ y : ℝ, Set.indicator (Set.Ioi ((t : ℝ) - (1 - (x₀ : ℝ)))) (fun _ ↦ (1 : ℝ)) y
        ∂(expMeasure α)) * f (Set.projIcc 0 1 zero_le_one ((x₀ : ℝ) + (t : ℝ))) by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [Set.indicator, Set.mem_Ioi]; split_ifs <;> ring),
    MeasureTheory.integral_indicator measurableSet_Ioi, MeasureTheory.setIntegral_const,
    smul_eq_mul, mul_one, TauCeti.Probability.measureReal_Ioi_expMeasure hα,
    ex0Semigroup_apply, ex0Op_apply_eq_projIcc]
  by_cases hxt : (t : ℝ) ≤ 1 - (x₀ : ℝ)
  · have hmax : max (0 : ℝ) ((x₀ : ℝ) + (t : ℝ) - 1) = 0 := max_eq_left (by linarith)
    rcases eq_or_lt_of_le (show (t : ℝ) - (1 - (x₀ : ℝ)) ≤ 0 by linarith) with h0 | hlt0
    · rw [h0, ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, hmax, mul_zero, Real.exp_zero]
    · rw [ite_eq_right (not_le.mpr hlt0), hmax, mul_zero, Real.exp_zero]
  · push Not at hxt
    have hmax : max (0 : ℝ) ((x₀ : ℝ) + (t : ℝ) - 1) = (t : ℝ) - (1 - (x₀ : ℝ)) := by
      rw [max_eq_right (by linarith)]; ring
    rw [ite_eq_left (by linarith : 0 ≤ (t : ℝ) - (1 - (x₀ : ℝ))), hmax]; ring_nf

/-- **Joint intended-domain non-vacuity witness for the Lifetime Proposition**: `ex0Process` and
`ex0Measure α` satisfy every hypothesis of `lifetimeExitLaw_eq_integral_exp_processLifetime` for
`ex0Semigroup α hα.le`, and both sides evaluate to `exp(lam * (x₀ - 1)) * (α / (lam + α))`. -/
theorem ex0_lifetime_witness {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (x₀ : UnitI) :
    (∀ ⦃s t : ℝ≥0⦄ ⦃ω : UnitI × ℝ≥0⦄, s ≤ t → ex0Process s ω = none → ex0Process t ω = none) ∧
      (∀ (t : ℝ≥0) (ω : UnitI × ℝ≥0),
        ContinuousWithinAt (fun u : ℝ≥0 ↦ (ex0Process u ω).isSome) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, Measurable (fun ω : UnitI × ℝ≥0 ↦ (ex0Process t ω).isSome)) ∧
      (∀ (x : UnitI) (t : ℝ≥0),
        ∫ ω, Option.elim (ex0Process t ω) (0 : ℝ) (fun _ ↦ 1) ∂(ex0Measure α x) =
          ex0Semigroup α hα.le t 1 x) ∧
      (∀ e : ℝ≥0, processLifetime ex0Process (x₀, e) =
        ENNReal.ofReal ((1 - (x₀ : ℝ)) + (e : ℝ))) ∧
      lifetimeExitLaw (ex0Semigroup α hα.le).resolventFun lam x₀ =
        ∫ ω, { ω' : UnitI × ℝ≥0 | processLifetime ex0Process ω' < ⊤ }.indicator
          (fun ω' ↦ Real.exp (-lam * (processLifetime ex0Process ω').toReal)) ω
          ∂(ex0Measure α x₀) ∧
      ∫ ω, { ω' : UnitI × ℝ≥0 | processLifetime ex0Process ω' < ⊤ }.indicator
        (fun ω' ↦ Real.exp (-lam * (processLifetime ex0Process ω').toReal)) ω
        ∂(ex0Measure α x₀) = Real.exp (lam * ((x₀ : ℝ) - 1)) * (α / (lam + α)) := by
  have _ := fun x : UnitI ↦ isProbabilityMeasure_ex0Measure hα x
  have h4 : ∀ (x : UnitI) (t : ℝ≥0),
      ∫ ω, Option.elim (ex0Process t ω) (0 : ℝ) (fun _ ↦ 1) ∂(ex0Measure α x) =
        ex0Semigroup α hα.le t 1 x := fun x t ↦ by
    rw [show (fun ω ↦ Option.elim (ex0Process t ω) (0 : ℝ) (fun _ ↦ 1)) =
        fun ω ↦ Option.elim (ex0Process t ω) (0 : ℝ) (1 : C(UnitI, ℝ)) by
      ext ω; cases ex0Process t ω <;> rfl]; exact ex0Process_semigroup_apply hα x t 1
  have h6 := lifetimeExitLaw_eq_integral_exp_processLifetime (P := ex0Measure α) (X := ex0Process)
    (isFellerSemigroupC_ex0Semigroup α hα.le) (fun _ _ _ ↦ ex0Process_absorb)
    ex0Process_rightContinuous ex0Process_measurable_isSome h4 hlam x₀
  refine ⟨fun _ _ _ ↦ ex0Process_absorb, ex0Process_rightContinuous, ex0Process_measurable_isSome,
    h4, fun e ↦ processLifetime_ex0Process (x₀, e), h6,
    by rw [← h6, lifetimeExitLaw_ex0Semigroup_apply α lam hα.le hlam x₀]⟩

end LifetimeProposition

/-! ### 3. Exponential killing `A - α I` of a conservative Feller generator -/

section Ex01

/-- A Feller generator `A` on `C(S, ℝ)` is **conservative** (honest) if the constant function `1`
belongs to `A.domain` and `A 1 = 0`. -/
def IsConservativeGenerator {S : Type*} [TopologicalSpace S] (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) : Prop :=
  ∃ h1 : (1 : C(S, ℝ)) ∈ A.domain, A ⟨1, h1⟩ = 0

/-- Definitional unfolding of `IsConservativeGenerator`. -/
theorem isConservativeGenerator_def {S : Type*} [TopologicalSpace S] (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) :
    IsConservativeGenerator A = (∃ h1 : (1 : C(S, ℝ)) ∈ A.domain, A ⟨1, h1⟩ = 0) := rfl

/-- Characterization of `IsConservativeGenerator`. -/
@[simp, grind =] theorem isConservativeGenerator_iff {S : Type*} [TopologicalSpace S]
    {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} :
    IsConservativeGenerator A ↔ ∃ h1 : (1 : C(S, ℝ)) ∈ A.domain, A ⟨1, h1⟩ = 0 := Iff.rfl

/-- A contraction semigroup on `C(S, ℝ)` (`S` compact) is conservative if and only if its
generator is conservative. -/
theorem isConservative_semigroup_iff_isConservativeGenerator {S : Type*} [TopologicalSpace S]
    [CompactSpace S] (T : ContractionSemigroup C(S, ℝ)) : IsFellerSemigroupC.isConservative T ↔
      IsConservativeGenerator T.toStronglyContinuousSemigroup.generator :=
  isConservative_iff_mem_domain_generator_eq_zero T

/-- The killed shift generator `A_α := A - α I` on `A.domain`. -/
def killedShiftGenerator {S : Type*} [TopologicalSpace S]
    (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) (α : ℝ) : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ) := LinearPMap.subScalar A α

/-- Definitional unfolding of `killedShiftGenerator`. -/
theorem killedShiftGenerator_def {S : Type*} [TopologicalSpace S]
    (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) (α : ℝ) :
    killedShiftGenerator A α = LinearPMap.subScalar A α := rfl

/-- The domain of `killedShiftGenerator A α` equals `A.domain`. -/
@[simp] theorem killedShiftGenerator_domain {S : Type*} [TopologicalSpace S]
    (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) (α : ℝ) : (killedShiftGenerator A α).domain = A.domain :=
  LinearPMap.subScalar_domain A α

/-- Evaluation of `killedShiftGenerator A α`. -/
@[simp] theorem killedShiftGenerator_apply {S : Type*} [TopologicalSpace S]
    (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) (α : ℝ) (f : (killedShiftGenerator A α).domain) :
    killedShiftGenerator A α f =
      A ⟨(f : C(S, ℝ)), (killedShiftGenerator_domain A α) ▸ f.2⟩ - α • (f : C(S, ℝ)) :=
  LinearPMap.subScalar_apply A α f

/-- The exponentially damped contraction semigroup `t ↦ exp(-α * t) • T t` for `0 ≤ α`. -/
def killedShiftSemigroup {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (T : ContractionSemigroup C(S, ℝ)) (α : ℝ) (hα : 0 ≤ α) : ContractionSemigroup C(S, ℝ) :=
  T.toStronglyContinuousSemigroup.expShiftContraction α (T.hasGrowthBound_of_nonneg_omega hα)

/-- Operator evaluation for `killedShiftSemigroup`. -/
@[simp] theorem killedShiftSemigroup_apply {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (T : ContractionSemigroup C(S, ℝ)) (α : ℝ) (hα : 0 ≤ α) (t : ℝ≥0) :
    killedShiftSemigroup T α hα t = Real.exp (-(α * (t : ℝ))) • T t :=
  T.toStronglyContinuousSemigroup.expShiftContraction_apply α
    (T.hasGrowthBound_of_nonneg_omega hα) t

/-- Pointwise evaluation for `killedShiftSemigroup`. -/
theorem killedShiftSemigroup_apply_apply {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (T : ContractionSemigroup C(S, ℝ)) (α : ℝ) (hα : 0 ≤ α) (t : ℝ≥0) (f : C(S, ℝ)) (x : S) :
    killedShiftSemigroup T α hα t f x = Real.exp (-(α * (t : ℝ))) * T t f x := by simp

/-- The shifted resolvent `lam ↦ R (lam + α)` (for `lam > 0`, extended by `0` on `lam ≤ 0`). -/
def killedShiftResolvent {S : Type*} [TopologicalSpace S]
    (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (α lam : ℝ) : C(S, ℝ) →L[ℝ] C(S, ℝ) :=
  if 0 < lam then R (lam + α) else 0

/-- Definitional unfolding of `killedShiftResolvent`. -/
theorem killedShiftResolvent_def {S : Type*} [TopologicalSpace S]
    (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (α lam : ℝ) :
    killedShiftResolvent R α lam = if 0 < lam then R (lam + α) else 0 := rfl

/-- Evaluation of `killedShiftResolvent` for `lam > 0`. -/
@[simp] theorem killedShiftResolvent_of_pos {S : Type*} [TopologicalSpace S]
    (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    killedShiftResolvent R α lam = R (lam + α) := ite_eq_left_iff.mpr fun h ↦ absurd hlam h

/-- Evaluation of `killedShiftResolvent` for `lam ≤ 0`. -/
@[simp] theorem killedShiftResolvent_of_nonpos {S : Type*} [TopologicalSpace S]
    (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (α : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    killedShiftResolvent R α lam = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hlam)

/-- Positive-parameter application of `killedShiftResolvent`. -/
theorem killedShiftResolvent_apply {S : Type*} [TopologicalSpace S]
    (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (f : C(S, ℝ)) :
    killedShiftResolvent R α lam f = R (lam + α) f := by rw [killedShiftResolvent_of_pos R α hlam]

/-- If `A` is a Feller generator on `C(S, ℝ)` and `α ≥ 0`, then `killedShiftGenerator A α` is
also a Feller generator. -/
theorem isFellerGeneratorC_killedShiftGenerator {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A) {α : ℝ} (hα : 0 ≤ α) :
    IsFellerGeneratorC (killedShiftGenerator A α) := by
  refine isFellerGeneratorC_iff.mpr
    ⟨by rw [killedShiftGenerator_domain]; exact hA.dense_domain, fun f x₀ hx₀ hmax ↦ ?_,
      fun lam hlam g ↦ ?_⟩
  · rw [killedShiftGenerator_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    linarith [hA.positiveMaximumPrinciple
      ⟨(f : C(S, ℝ)), (killedShiftGenerator_domain A α) ▸ f.2⟩ x₀ hx₀ hmax, mul_nonneg hα hx₀]
  · obtain ⟨f, hf⟩ := hA.smul_sub_surjective (by linarith : 0 < lam + α) g
    refine ⟨⟨(f : C(S, ℝ)), (killedShiftGenerator_domain A α).symm ▸ f.2⟩, ?_⟩
    change lam • (f : C(S, ℝ)) -
        killedShiftGenerator A α ⟨(f : C(S, ℝ)), (killedShiftGenerator_domain A α).symm ▸ f.2⟩ = g
    rw [killedShiftGenerator_apply]
    rwa [← show (lam + α) • (f : C(S, ℝ)) - A f =
      lam • (f : C(S, ℝ)) - (A f - α • (f : C(S, ℝ))) by rw [add_smul]; abel]

/-- If `T` is a Feller contraction semigroup on `C(S, ℝ)` and `α ≥ 0`, then
`killedShiftSemigroup T α hα` is a Feller contraction semigroup. -/
theorem isFellerSemigroupC_killedShiftSemigroup {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T) {α : ℝ} (hα : 0 ≤ α) :
    IsFellerSemigroupC (killedShiftSemigroup T α hα) :=
  isFellerSemigroupC_iff.mpr fun t f hf ↦ by
    rw [killedShiftSemigroup_apply, ContinuousMap.zero_le_iff]; intro x
    rw [FunLike.coe_smul, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_nonneg _) ((hT.isNonnegativeOp t).apply_apply_nonneg hf x)

/-- The infinitesimal generator of `killedShiftSemigroup T α hα` is
`killedShiftGenerator T.toStronglyContinuousSemigroup.generator α`. -/
theorem generator_killedShiftSemigroup {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (T : ContractionSemigroup C(S, ℝ)) (α : ℝ) (hα : 0 ≤ α) :
    (killedShiftSemigroup T α hα).toStronglyContinuousSemigroup.generator =
      killedShiftGenerator T.toStronglyContinuousSemigroup.generator α := by
  rw [killedShiftSemigroup,
    StronglyContinuousSemigroup.expShiftContraction_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.generator_expShift, killedShiftGenerator_def]

/-- The Laplace-transform resolvent of `killedShiftSemigroup T α hα` is
`killedShiftResolvent T.resolventFun α`. -/
theorem resolventFun_killedShiftSemigroup {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (T : ContractionSemigroup C(S, ℝ)) (α : ℝ) (hα : 0 ≤ α) :
    (killedShiftSemigroup T α hα).resolventFun = killedShiftResolvent T.resolventFun α := by
  ext lam f x; rcases le_or_gt lam 0 with hlam | hlam
  · rw [ContractionSemigroup.resolventFun_of_nonpos _ hlam, killedShiftResolvent_of_nonpos _ _ hlam]
  · have hpos : 0 < lam + α := by linarith
    rw [ContractionSemigroup.resolventFun_of_pos _ hlam,
      ← ContractionSemigroup.generator_resolvent_eq _ hlam,
      generator_killedShiftSemigroup T α hα, killedShiftGenerator_def,
      TauCeti.LinearPMap.resolvent_subScalar
        (T.toStronglyContinuousSemigroup.mem_resolventSet_generator T.hasGrowthBound hpos),
      T.toStronglyContinuousSemigroup.generator_resolvent_eq T.hasGrowthBound hpos,
      ← T.resolvent_eq_stronglyContinuousSemigroup_resolvent (lam + α) hpos,
      ← T.resolventFun_of_pos hpos, killedShiftResolvent_of_pos _ _ hlam]

/-- If `R` is a Feller resolvent and `α ≥ 0`, then `killedShiftResolvent R α` is a Feller
resolvent. -/
theorem isFellerResolvent_killedShiftResolvent {S : Type*} [TopologicalSpace S]
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {α : ℝ} (hα : 0 ≤ α) :
    IsFellerResolvent (killedShiftResolvent R α) := by
  refine ⟨fun lam hlam ↦ ?_, fun lam mu hlam hmu ↦ ?_, fun f ↦ ?_, fun lam hlam ↦ ?_⟩
  · rw [killedShiftResolvent_of_pos _ _ hlam]; exact hR.isNonnegativeOp (by linarith)
  · rw [killedShiftResolvent_of_pos _ _ hlam, killedShiftResolvent_of_pos _ _ hmu]
    have hid := hR.pseudoresolvent (by linarith : 0 < lam + α) (by linarith : 0 < mu + α)
    rwa [show lam + α - (mu + α) = lam - mu by ring] at hid
  · have hev : (fun lam : ℝ ↦ lam • killedShiftResolvent R α lam f) =ᶠ[atTop]
        fun lam : ℝ ↦ (lam / (lam + α)) • ((lam + α) • R (lam + α) f) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam (hlam : 0 < lam)
      rw [killedShiftResolvent_of_pos _ _ hlam, smul_smul,
        div_mul_cancel₀ _ (show lam + α ≠ 0 by linarith)]
    refine Tendsto.congr' hev.symm ?_
    have hadd : (fun lam : ℝ ↦ 1 - α / (lam + α)) =ᶠ[atTop] fun lam : ℝ ↦ lam / (lam + α) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam (hlam : 0 < lam)
      field_simp [show lam + α ≠ 0 by linarith]; ring
    have hcoeff : Tendsto (fun lam : ℝ ↦ lam / (lam + α)) atTop (𝓝 1) :=
      Tendsto.congr' hadd <| by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := α)).div_atTop
          ((tendsto_id (α := ℝ)).atTop_add tendsto_const_nhds))
    have hres : Tendsto (fun lam : ℝ ↦ (lam + α) • R (lam + α) f) atTop (𝓝 f) := by
      simpa only [Function.comp_def, id_eq] using
        (hR.tendsto_smul f).comp ((tendsto_id (α := ℝ)).atTop_add tendsto_const_nhds)
    simpa only [one_smul] using hcoeff.smul hres
  · rw [killedShiftResolvent_of_pos _ _ hlam, ContinuousMap.le_one_iff]; intro x
    have h1 : 0 ≤ R (lam + α) 1 x := (hR.isNonnegativeOp
      (by linarith : 0 < lam + α)).apply_apply_nonneg
      (ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one) x
    have h2 : (lam + α) * R (lam + α) 1 x ≤ 1 := by
      simpa only [ContinuousMap.smul_apply, smul_eq_mul] using
        ContinuousMap.le_one_iff.mp (hR.smul_apply_one_le (by linarith : 0 < lam + α)) x
    simp only [ContinuousMap.smul_apply, smul_eq_mul]; nlinarith

/-- On a nonempty space `S`, `killedShiftGenerator A α` is not conservative whenever `A` is
conservative and `α > 0`. -/
theorem not_isConservativeGenerator_killedShiftGenerator {S : Type*} [TopologicalSpace S]
    [Nonempty S] {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hcons : IsConservativeGenerator A)
    {α : ℝ} (hα : 0 < α) : ¬ IsConservativeGenerator (killedShiftGenerator A α) := by
  rintro ⟨h1', hA'⟩; obtain ⟨h1, hA1⟩ := hcons; rw [killedShiftGenerator_apply] at hA'
  rw [show A ⟨(1 : C(S, ℝ)), (killedShiftGenerator_domain A α) ▸ h1'⟩ = A ⟨1, h1⟩ from
      congrArg A (Subtype.ext rfl), hA1, zero_sub, neg_eq_zero] at hA'
  exact hα.ne' (by simpa using congrArg (fun g : C(S, ℝ) ↦ g (Classical.arbitrary S)) hA')

/-- On a nonempty compact space `S`, `killedShiftSemigroup T α hα.le` is not conservative whenever
`T` is conservative and `α > 0`. -/
theorem not_isConservative_killedShiftSemigroup {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [Nonempty S] {T : ContractionSemigroup C(S, ℝ)} (hcons : IsFellerSemigroupC.isConservative T)
    {α : ℝ} (hα : 0 < α) :
    ¬ IsFellerSemigroupC.isConservative (killedShiftSemigroup T α hα.le) := by
  rw [isConservative_semigroup_iff_isConservativeGenerator, generator_killedShiftSemigroup]
  exact not_isConservativeGenerator_killedShiftGenerator
    ((isConservative_semigroup_iff_isConservativeGenerator T).mp hcons) hα

/-- On a nonempty space `S`, `killedShiftResolvent R α` is not conservative whenever `R` is
conservative and `α > 0`. -/
theorem not_isConservative_killedShiftResolvent {S : Type*} [TopologicalSpace S] [Nonempty S]
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hcons : IsFellerResolvent.isConservative R)
    {α : ℝ} (hα : 0 < α) : ¬ IsFellerResolvent.isConservative (killedShiftResolvent R α) := by
  intro hcons'; have h1 := hcons' 1 one_pos; rw [killedShiftResolvent_of_pos _ _ one_pos] at h1
  have h2 := hcons (1 + α) (by linarith)
  rw [show R (1 + α) 1 = (1 : C(S, ℝ)) by simpa using h1] at h2
  have hval := congrArg (fun g : C(S, ℝ) ↦ g (Classical.arbitrary S)) h2
  simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] at hval
  linarith

/-- **Repaired lifetime exit law formula**: for a conservative Feller resolvent `R`, `α ≥ 0`, and
`lam > 0`, `lifetimeExitLaw (killedShiftResolvent R α) lam = (α / (lam + α)) • (1 : C(S, ℝ))`. -/
theorem lifetimeExitLaw_killedShiftResolvent_of_isConservative {S : Type*} [TopologicalSpace S]
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hcons : IsFellerResolvent.isConservative R)
    {α lam : ℝ} (hα : 0 ≤ α) (hlam : 0 < lam) :
    lifetimeExitLaw (killedShiftResolvent R α) lam = (α / (lam + α)) • (1 : C(S, ℝ)) := by
  have hpos : 0 < lam + α := by linarith
  have hR_one : R (lam + α) 1 = (lam + α)⁻¹ • (1 : C(S, ℝ)) := by
    rw [← inv_smul_smul₀ hpos.ne' (R (lam + α) 1), hcons (lam + α) hpos]
  rw [lifetimeExitLaw_def, killedShiftResolvent_of_pos _ _ hlam, hR_one, smul_smul]
  ext x; simp [smul_eq_mul]; field_simp [hpos.ne']; ring

/-- Complete generator-to-exit-law package for exponential killing `A - α I`: for a conservative
Feller generator `A` generating semigroup `T` with resolvent `R := T.resolventFun` and `α > 0`,
`killedShiftGenerator A α` is a non-conservative Feller generator whose semigroup
`killedShiftSemigroup T α hα.le` has resolvent `killedShiftResolvent R α`, whose lifetime exit law
equals `(α / (lam + α)) • 1`, and whose Bernstein exit measure at every `x : S` is
`TauCeti.Probability.nnrealExpMeasure α`. -/
theorem ex01_summary {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A) (hcons : IsConservativeGenerator A)
    {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T)
    (hTgen : T.toStronglyContinuousSemigroup.generator = A) {α : ℝ} (hα : 0 < α) :
    let Aα := killedShiftGenerator A α
    let Tα := killedShiftSemigroup T α hα.le
    let Rα := killedShiftResolvent T.resolventFun α
    IsFellerGeneratorC Aα ∧ IsFellerSemigroupC Tα ∧
      Tα.toStronglyContinuousSemigroup.generator = Aα ∧ Tα.resolventFun = Rα ∧
      IsFellerResolvent Rα ∧ ¬ IsConservativeGenerator Aα ∧
      ¬ IsFellerSemigroupC.isConservative Tα ∧ ¬ IsFellerResolvent.isConservative Rα ∧
      IsExitLaw Rα (lifetimeExitLaw Rα) ∧
      (∀ lam : ℝ, 0 < lam → lifetimeExitLaw Rα lam = (α / (lam + α)) • (1 : C(S, ℝ))) ∧
      ∀ x : S, exitMeasure (lifetimeExitLaw Rα) x = TauCeti.Probability.nnrealExpMeasure α := by
  intro Aα Tα Rα
  have hTcons := (isConservative_semigroup_iff_isConservativeGenerator T).mpr (hTgen ▸ hcons)
  have hRα := isFellerResolvent_killedShiftResolvent (IsFellerResolvent.of_semigroup hT) hα.le
  have hRcons := IsFellerResolvent.isConservative_of_semigroup hTcons
  have hExit := IsFellerResolvent.isExitLaw_lifetimeExitLaw hRα
    (not_isConservative_killedShiftResolvent hRcons hα)
  have hFormula : ∀ lam : ℝ, 0 < lam → lifetimeExitLaw Rα lam = (α / (lam + α)) • (1 : C(S, ℝ)) :=
    fun lam hlam ↦ lifetimeExitLaw_killedShiftResolvent_of_isConservative hRcons hα.le hlam
  have _ := TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hα
  have _ := isProbabilityMeasure_expMeasure hα
  refine ⟨isFellerGeneratorC_killedShiftGenerator hA hα.le,
    isFellerSemigroupC_killedShiftSemigroup hT hα.le,
    by rw [generator_killedShiftSemigroup T α hα.le, hTgen],
    resolventFun_killedShiftSemigroup T α hα.le, hRα,
    not_isConservativeGenerator_killedShiftGenerator hcons hα,
    not_isConservative_killedShiftSemigroup hTcons hα,
    not_isConservative_killedShiftResolvent hRcons hα, hExit, hFormula, fun x ↦ ?_⟩
  refine (hExit.eq_exitMeasure hRα x fun lam hlam ↦ ?_).symm
  rw [hFormula lam hlam, ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one,
    TauCeti.laplaceTransform_apply, TauCeti.Probability.nnrealExpMeasure_def,
    MeasureTheory.integral_map continuous_real_toNNReal.aemeasurable
      (by fun_prop : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(lam * (t : ℝ))))).aestronglyMeasurable]
  have hae : (fun y : ℝ ↦ Real.exp (-(lam * (y.toNNReal : ℝ)))) =ᵐ[expMeasure α]
      fun y : ℝ ↦ Real.exp ((-lam) * y) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure α] with y (hy : 0 < y)
    rw [Real.coe_toNNReal y hy.le]; congr 1; ring
  rw [integral_congr_ae hae]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hα (by linarith : -lam < α)
  simp only [mgf, id_eq] at hmgf; rw [hmgf, sub_neg_eq_add, add_comm]

/-- General erratum check for exponential killing: for any conservative Feller resolvent `R` on a
nonempty compact space `S`, `α > 0`, and `lam > 0` with `lam ≠ α`, the lifetime exit law
`(α / (lam + α)) • 1` differs from `(lam / (lam + α)) • 1`. -/
theorem ex01_erratum_ne_of_ne {S : Type*} [TopologicalSpace S] [Nonempty S]
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hcons : IsFellerResolvent.isConservative R)
    {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hne : lam ≠ α) :
    lifetimeExitLaw (killedShiftResolvent R α) lam ≠ (lam / (lam + α)) • (1 : C(S, ℝ)) := by
  rw [lifetimeExitLaw_killedShiftResolvent_of_isConservative hcons hα.le hlam]; intro heq
  have hval := congrArg (fun g : C(S, ℝ) ↦ g (Classical.arbitrary S)) heq
  simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one] at hval
  have hpos : lam + α ≠ 0 := by linarith
  exact hne (by nlinarith [(div_eq_div_iff hpos hpos).mp hval])

/-- Concrete counterexample on `Bool` using `boolFlipGenerator` at `α = 1`, `lam = 2`:
`lifetimeExitLaw (killedShiftResolvent R 1) 2 = (1 / 3) • 1 ≠ (2 / 3) • 1`. -/
theorem ex01_erratum_counterexample_boolFlip :
    ∃ T : ContractionSemigroup C(Bool, ℝ), let R := T.resolventFun
      IsFellerGeneratorC T.toStronglyContinuousSemigroup.generator ∧
      IsConservativeGenerator T.toStronglyContinuousSemigroup.generator ∧
      lifetimeExitLaw (killedShiftResolvent R 1) 2 = (1 / 3 : ℝ) • (1 : C(Bool, ℝ)) ∧
      lifetimeExitLaw (killedShiftResolvent R 1) 2 ≠ (2 / (2 + 1) : ℝ) • (1 : C(Bool, ℝ)) := by
  obtain ⟨T, hT, _, hcons, _⟩ := exists_boolFlip_conservative_fellerSemigroupC
  have hRcons := (isConservative_iff_isConservative_resolventFun T).mp hcons
  exact ⟨T, hT.isFellerGeneratorC_generator,
    (isConservative_semigroup_iff_isConservativeGenerator T).mp hcons,
    by rw [lifetimeExitLaw_killedShiftResolvent_of_isConservative hRcons zero_le_one (by norm_num)]
       norm_num,
    ex01_erratum_ne_of_ne hRcons one_pos (by norm_num) (by norm_num)⟩

end Ex01
end Papers.arxiv_2204_09354
end
