module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoxiao Cui, Yonghui Xia, "Second-order
   differential equation with indefinite and repulsive singularities", arXiv:2204.03908 (v2),
   https://arxiv.org/abs/2204.03908, DOI: https://doi.org/10.1007/s40840-023-01497-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.FunctionalSpaces.PeriodicC1
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Singular Periodic ODEs with Indefinite and Repulsive Singularities: Equations

This module formalizes the damped and undamped second-order periodic differential equations with
simultaneous indefinite and repulsive singularities, together with the regularizing power
substitution `x = y ^ α` (`α = 1 / (ρ₁ + 1)`), the equivalent first-order
`FunctionalSpaces.PeriodicC1`
system formulation, uniform continuity of the transformed nonlinearity on positive cone annuli,
and concrete constant-solution witnesses.

## Main declarations

- `Papers.arxiv_2204_03908.IsSol`, `Papers.arxiv_2204_03908.isSol_def`,
  `Papers.arxiv_2204_03908.isSol_iff`: positive `ω`-periodic `C²` solution predicate for the
  damped equation.
- `Papers.arxiv_2204_03908.IsUndampedSol`, `Papers.arxiv_2204_03908.isUndampedSol_def`,
  `Papers.arxiv_2204_03908.isUndampedSol_iff_isSol`,
  `Papers.arxiv_2204_03908.isUndampedSol_iff`:
  undamped (`p = 0`) specialization.
- `Papers.arxiv_2204_03908.transformExp`, `Papers.arxiv_2204_03908.transformExp_def`,
  `Papers.arxiv_2204_03908.transformExp_pos`, `Papers.arxiv_2204_03908.transformExp_lt_one`,
  `Papers.arxiv_2204_03908.one_sub_transformExp_pos`,
  `Papers.arxiv_2204_03908.one_sub_transformExp_sub_mul_pos_and_lt_one`,
  `Papers.arxiv_2204_03908.one_sub_transformExp_sub_mul_neg`,
  `Papers.arxiv_2204_03908.one_sub_transformExp_sub_mul_eq_zero`,
  `Papers.arxiv_2204_03908.transformExp_add_mul_pos`: transformation exponent `α = 1 / (ρ₁ + 1)`
  and the three exponent sign regimes `(i)` `ρ₂ < ρ₁`, `(ii)` `ρ₁ < ρ₂`, `(iii)` `ρ₁ = ρ₂`.
- `Papers.arxiv_2204_03908.IsTransformedSol`, `Papers.arxiv_2204_03908.isTransformedSol_def`,
  `Papers.arxiv_2204_03908.isTransformedSol_iff`,
  `Papers.arxiv_2204_03908.isSol_rpow_of_isTransformedSol`,
  `Papers.arxiv_2204_03908.isTransformedSol_rpow_of_isSol`,
  `Papers.arxiv_2204_03908.isSol_iff_isTransformedSol`,
  `Papers.arxiv_2204_03908.isTransformedSol_iff_isSol_rpow`,
  `Papers.arxiv_2204_03908.exists_isSol_iff_exists_isTransformedSol`: transformed equation and
  two-way change-of-variables equivalence under `0 < ρ₁`.
- `Papers.arxiv_2204_03908.rhsFun`, `Papers.arxiv_2204_03908.rhsFun_def`,
  `Papers.arxiv_2204_03908.rhsFun_apply`, `Papers.arxiv_2204_03908.continuous_rhsFun`,
  `Papers.arxiv_2204_03908.periodic_rhsFun`,
  `Papers.arxiv_2204_03908.isTransformedSol_iff_periodicC1_ode`,
  `Papers.arxiv_2204_03908.exists_isTransformedSol_iff_exists_periodicC1_ode`,
  `Papers.arxiv_2204_03908.uniformContinuous_rhsFun_coneAnnulus`: nonlinear forcing functional
  on `FunctionalSpaces.PeriodicC1 ω ℝ`, `PeriodicC1` ODE equivalence, and uniform continuity on
  positive cone annuli.
- `Papers.arxiv_2204_03908.const_one_isSol_witness`,
  `Papers.arxiv_2204_03908.const_one_isUndampedSol_witness`,
  `Papers.arxiv_2204_03908.const_one_isTransformedSol_witness`,
  `Papers.arxiv_2204_03908.const_two_isSol_witness`,
  `Papers.arxiv_2204_03908.const_eight_isTransformedSol_witness`,
  `Papers.arxiv_2204_03908.not_isSol_const_neg_one`: non-vacuity and sharpness witnesses.

## Source correspondence

- `indefinite-repulsive-2022-4-27.tex`:
  - Section 1 (equation `(1.8)`): `Papers.arxiv_2204_03908.IsSol`.
  - Section 1 (equation `(1.9)`): `Papers.arxiv_2204_03908.IsUndampedSol`.
  - Section 3, lines 203–215 (equation `(3.1)`, cases `(i)`–`(iii)`):
    `Papers.arxiv_2204_03908.transformExp`, `Papers.arxiv_2204_03908.IsTransformedSol`,
    exponent sign-regime lemmas, and the change-of-variables equivalence between `(1.8)` and
    `(3.1)`.
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2204_03908

open FunctionalSpaces

/-! ### 1. Equation Predicates and Transformation Exponent -/

/-- A positive `ω`-periodic `C²` solution `x : ℝ → ℝ` of the damped second-order ODE with
indefinite and repulsive singularities
`x''(t) + p(t) x'(t) + q(t) x(t) = b(t) / x(t)^ρ₁ + c(t) / x(t)^ρ₂ + e(t)`. -/
def IsSol (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (x : ℝ → ℝ) : Prop :=
  Function.Periodic x ω ∧ ContDiff ℝ 2 x ∧ (∀ t, 0 < x t) ∧
    ∀ t, iteratedDeriv 2 x t + p t * deriv x t + q t * x t =
      b t / (x t) ^ ρ₁ + c t / (x t) ^ ρ₂ + e t

/-- Definitional equality expanding `Papers.arxiv_2204_03908.IsSol`. -/
theorem isSol_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (x : ℝ → ℝ) :
    IsSol ω p q b c e ρ₁ ρ₂ x =
      (Function.Periodic x ω ∧ ContDiff ℝ 2 x ∧ (∀ t, 0 < x t) ∧
        ∀ t, iteratedDeriv 2 x t + p t * deriv x t + q t * x t =
          b t / (x t) ^ ρ₁ + c t / (x t) ^ ρ₂ + e t) := rfl

@[simp, grind =]
theorem isSol_iff {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {x : ℝ → ℝ} :
    IsSol ω p q b c e ρ₁ ρ₂ x ↔
      Function.Periodic x ω ∧ ContDiff ℝ 2 x ∧ (∀ t, 0 < x t) ∧
        ∀ t, iteratedDeriv 2 x t + p t * deriv x t + q t * x t =
          b t / (x t) ^ ρ₁ + c t / (x t) ^ ρ₂ + e t := Iff.rfl

/-- Positive `ω`-periodic `C²` solution predicate for the undamped equation (`p ≡ 0`)
`x''(t) + q(t) x(t) = b(t) / x(t)^ρ₁ + c(t) / x(t)^ρ₂ + e(t)`. -/
def IsUndampedSol (ω : ℝ) (q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (x : ℝ → ℝ) : Prop :=
  IsSol ω 0 q b c e ρ₁ ρ₂ x

/-- Definitional equality expanding `Papers.arxiv_2204_03908.IsUndampedSol` as `IsSol` with
`p = 0`. -/
theorem isUndampedSol_def (ω : ℝ) (q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (x : ℝ → ℝ) :
    IsUndampedSol ω q b c e ρ₁ ρ₂ x = IsSol ω 0 q b c e ρ₁ ρ₂ x := rfl

/-- Equivalence between `IsUndampedSol` and `IsSol` with zero damping `p = 0`. -/
theorem isUndampedSol_iff_isSol {ω : ℝ} {q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {x : ℝ → ℝ} :
    IsUndampedSol ω q b c e ρ₁ ρ₂ x ↔ IsSol ω 0 q b c e ρ₁ ρ₂ x := Iff.rfl

@[simp, grind =]
theorem isUndampedSol_iff {ω : ℝ} {q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {x : ℝ → ℝ} :
    IsUndampedSol ω q b c e ρ₁ ρ₂ x ↔
      Function.Periodic x ω ∧ ContDiff ℝ 2 x ∧ (∀ t, 0 < x t) ∧
        ∀ t, iteratedDeriv 2 x t + q t * x t =
          b t / (x t) ^ ρ₁ + c t / (x t) ^ ρ₂ + e t := by
  simp [IsUndampedSol]

/-- The change-of-variables exponent `α = 1 / (ρ₁ + 1)` used in `x = y ^ α`. -/
def transformExp (ρ₁ : ℝ) : ℝ := 1 / (ρ₁ + 1)

/-- Definitional equality expanding `Papers.arxiv_2204_03908.transformExp`. -/
theorem transformExp_def (ρ₁ : ℝ) : transformExp ρ₁ = 1 / (ρ₁ + 1) := rfl

/-- A positive `ω`-periodic `C²` solution `y : ℝ → ℝ` of the transformed equation obtained via
`x = y ^ α` with `α = transformExp ρ₁`. -/
def IsTransformedSol (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (y : ℝ → ℝ) : Prop :=
  let α := transformExp ρ₁
  Function.Periodic y ω ∧ ContDiff ℝ 2 y ∧ (∀ t, 0 < y t) ∧
    ∀ t, iteratedDeriv 2 y t + p t * deriv y t + (q t / α) * y t =
      (c t / α) * (y t) ^ (1 - α - α * ρ₂) + (e t / α) * (y t) ^ (1 - α) +
        (1 - α) * ((deriv y t) ^ 2 / y t) + b t / α

/-- Definitional equality expanding `Papers.arxiv_2204_03908.IsTransformedSol`. -/
theorem isTransformedSol_def (ω : ℝ) (p q b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (y : ℝ → ℝ) :
    IsTransformedSol ω p q b c e ρ₁ ρ₂ y =
      (let α := transformExp ρ₁
       Function.Periodic y ω ∧ ContDiff ℝ 2 y ∧ (∀ t, 0 < y t) ∧
         ∀ t, iteratedDeriv 2 y t + p t * deriv y t + (q t / α) * y t =
           (c t / α) * (y t) ^ (1 - α - α * ρ₂) + (e t / α) * (y t) ^ (1 - α) +
             (1 - α) * ((deriv y t) ^ 2 / y t) + b t / α) := rfl

@[simp, grind =]
theorem isTransformedSol_iff {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {y : ℝ → ℝ} :
    IsTransformedSol ω p q b c e ρ₁ ρ₂ y ↔
      Function.Periodic y ω ∧ ContDiff ℝ 2 y ∧ (∀ t, 0 < y t) ∧
        ∀ t, iteratedDeriv 2 y t + p t * deriv y t + (q t / transformExp ρ₁) * y t =
          (c t / transformExp ρ₁) * (y t) ^ (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) +
            (e t / transformExp ρ₁) * (y t) ^ (1 - transformExp ρ₁) +
            (1 - transformExp ρ₁) * ((deriv y t) ^ 2 / y t) + b t / transformExp ρ₁ :=
  Iff.rfl

/-! ### 2. Exponent Positivity and Sign Regimes -/

/-- Positivity `0 < transformExp ρ₁` whenever `0 < ρ₁`. -/
theorem transformExp_pos {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) : 0 < transformExp ρ₁ := by
  rw [transformExp_def]
  positivity

/-- Upper bound `transformExp ρ₁ < 1` whenever `0 < ρ₁`. -/
theorem transformExp_lt_one {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) : transformExp ρ₁ < 1 := by
  rw [transformExp_def, div_lt_one (by positivity)]
  linarith

/-- Positivity `0 < 1 - transformExp ρ₁` whenever `0 < ρ₁`. -/
theorem one_sub_transformExp_pos {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) : 0 < 1 - transformExp ρ₁ :=
  sub_pos.mpr (transformExp_lt_one hρ₁)

/-- Algebraic identity `1 - α - α * ρ₂ = (ρ₁ - ρ₂) / (ρ₁ + 1)` for `ρ₁ ≠ -1`. -/
private lemma one_sub_transformExp_sub_mul_eq_div {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ≠ -1) :
    1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂ = (ρ₁ - ρ₂) / (ρ₁ + 1) := by
  rw [transformExp_def]
  have hne : ρ₁ + 1 ≠ 0 := by intro h; apply hρ₁; linarith
  field_simp
  ring

/-- Exponent regime (i): when `0 < ρ₂ < ρ₁`, the transformed singularity exponent satisfies
`0 < 1 - α - α * ρ₂ < 1`. -/
theorem one_sub_transformExp_sub_mul_pos_and_lt_one {ρ₁ ρ₂ : ℝ} (h : ρ₂ < ρ₁)
    (hρ₂ : 0 < ρ₂) :
    0 < 1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂ ∧
      1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂ < 1 := by
  have hρ₁ : 0 < ρ₁ := hρ₂.trans h
  rw [one_sub_transformExp_sub_mul_eq_div (by linarith)]
  refine ⟨div_pos (sub_pos.mpr h) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Exponent regime (ii): when `0 < ρ₁ < ρ₂`, the transformed singularity exponent satisfies
`1 - α - α * ρ₂ < 0`. -/
theorem one_sub_transformExp_sub_mul_neg {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h : ρ₁ < ρ₂) :
    1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂ < 0 := by
  rw [one_sub_transformExp_sub_mul_eq_div (by linarith)]
  exact div_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity)

/-- Exponent regime (iii): when `0 < ρ₁` and `ρ₁ = ρ₂`, the transformed singularity exponent
vanishes (`1 - α - α * ρ₂ = 0`). -/
theorem one_sub_transformExp_sub_mul_eq_zero {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h : ρ₁ = ρ₂) :
    1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂ = 0 := by
  rw [one_sub_transformExp_sub_mul_eq_div (by linarith), h, sub_self, zero_div]

/-- Positivity `0 < α + α * ρ₂` whenever `0 < ρ₁` and `0 < ρ₂`. -/
theorem transformExp_add_mul_pos {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    0 < transformExp ρ₁ + transformExp ρ₁ * ρ₂ := by
  have hα := transformExp_pos hρ₁
  positivity

/-! ### 3. Change-of-Variables Equivalence (`x = y ^ α`, `0 < ρ₁`) -/

private lemma hasDerivAt_rpow_transformExp {ρ₁ : ℝ} {y : ℝ → ℝ}
    (hy_diff : ContDiff ℝ 2 y) (hy_pos : ∀ t, 0 < y t) (t : ℝ) :
    HasDerivAt (fun s ↦ (y s) ^ transformExp ρ₁)
      (transformExp ρ₁ * (y t) ^ (transformExp ρ₁ - 1) * deriv y t) t := by
  have hy1 : DifferentiableAt ℝ y t := (hy_diff.differentiable (by norm_num) t)
  have h := hy1.hasDerivAt.rpow_const (p := transformExp ρ₁) (Or.inl (hy_pos t).ne')
  convert h using 1
  ring

private lemma iteratedDeriv_two_rpow_transformExp {ρ₁ : ℝ} {y : ℝ → ℝ}
    (hy_diff : ContDiff ℝ 2 y) (hy_pos : ∀ t, 0 < y t) (t : ℝ) :
    iteratedDeriv 2 (fun s ↦ (y s) ^ transformExp ρ₁) t =
      transformExp ρ₁ * (transformExp ρ₁ - 1) * (y t) ^ (transformExp ρ₁ - 2) * (deriv y t) ^ 2 +
        transformExp ρ₁ * (y t) ^ (transformExp ρ₁ - 1) * iteratedDeriv 2 y t := by
  set α := transformExp ρ₁
  have hderiv_fun :
      deriv (fun s ↦ (y s) ^ α) = fun s ↦ α * (y s) ^ (α - 1) * deriv y s :=
    funext fun s ↦ (hasDerivAt_rpow_transformExp hy_diff hy_pos s).deriv
  have hy1 : HasDerivAt y (deriv y t) t := (hy_diff.differentiable (by norm_num) t).hasDerivAt
  have hy_pow : HasDerivAt (fun s ↦ (y s) ^ (α - 1))
      (deriv y t * (α - 1) * (y t) ^ (α - 1 - 1)) t :=
    hy1.rpow_const (Or.inl (hy_pos t).ne')
  have hy2 : HasDerivAt (deriv y) (iteratedDeriv 2 y t) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hy_diff.differentiable_deriv_two t).hasDerivAt
  have hprod :
      HasDerivAt (fun s ↦ α * (y s) ^ (α - 1) * deriv y s)
        ((α * (deriv y t * (α - 1) * (y t) ^ (α - 1 - 1))) * deriv y t +
          (α * (y t) ^ (α - 1)) * iteratedDeriv 2 y t) t :=
    (hy_pow.const_mul α).mul hy2
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun, hprod.deriv]
  have hsub : α - 1 - 1 = α - 2 := by ring
  rw [hsub]
  ring

private lemma ode_rpow_pointwise_iff {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    {y : ℝ → ℝ} (hy_diff : ContDiff ℝ 2 y) (hy_pos : ∀ t, 0 < y t) (t : ℝ) :
    (let x : ℝ → ℝ := fun s ↦ (y s) ^ transformExp ρ₁
     iteratedDeriv 2 x t + p t * deriv x t + q t * x t =
       b t / (x t) ^ ρ₁ + c t / (x t) ^ ρ₂ + e t) ↔
      (let α := transformExp ρ₁
       iteratedDeriv 2 y t + p t * deriv y t + (q t / α) * y t =
         (c t / α) * (y t) ^ (1 - α - α * ρ₂) + (e t / α) * (y t) ^ (1 - α) +
           (1 - α) * ((deriv y t) ^ 2 / y t) + b t / α) := by
  set α := transformExp ρ₁
  set u := y t
  have hu_pos : 0 < u := hy_pos t
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hα_pos : 0 < α := transformExp_pos hρ₁
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hfac_ne : α * u ^ (α - 1) ≠ 0 :=
    mul_ne_zero hα_ne (Real.rpow_pos_of_pos hu_pos (α - 1)).ne'
  have hα_mul_ρ₁ : α * ρ₁ = 1 - α := by
    rw [show α = 1 / (ρ₁ + 1) from rfl]
    have hne : ρ₁ + 1 ≠ 0 := by linarith
    field_simp
    ring
  have hx_deriv : deriv (fun s ↦ (y s) ^ α) t = α * u ^ (α - 1) * deriv y t :=
    (hasDerivAt_rpow_transformExp hy_diff hy_pos t).deriv
  have hx_deriv2 :
      iteratedDeriv 2 (fun s ↦ (y s) ^ α) t =
        α * (α - 1) * u ^ (α - 2) * (deriv y t) ^ 2 + α * u ^ (α - 1) * iteratedDeriv 2 y t :=
    iteratedDeriv_two_rpow_transformExp hy_diff hy_pos t
  have hu_sub2 : u ^ (α - 2) = u ^ (α - 1) / u := by
    rw [show α - 2 = (α - 1) - 1 by ring, Real.rpow_sub hu_pos, Real.rpow_one]
  have hu_α : u ^ α = u ^ (α - 1) * u := by
    conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hu_pos, Real.rpow_one]
  have hu_ρ₁ : (u ^ α) ^ ρ₁ = (u ^ (α - 1))⁻¹ := by
    rw [← Real.rpow_mul hu_pos.le, hα_mul_ρ₁, ← Real.rpow_neg hu_pos.le, neg_sub]
  have hu_ρ₂ : ((u ^ α) ^ ρ₂)⁻¹ = u ^ (α - 1) * u ^ (1 - α - α * ρ₂) := by
    rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_neg hu_pos.le, ← Real.rpow_add hu_pos]
    congr 1
    ring
  have hu_one : u ^ (α - 1) * u ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hu_pos, show (α - 1) + (1 - α) = 0 by ring, Real.rpow_zero]
  have hLHS :
      iteratedDeriv 2 (fun s ↦ (y s) ^ α) t + p t * deriv (fun s ↦ (y s) ^ α) t +
          q t * u ^ α =
        α * u ^ (α - 1) *
          (iteratedDeriv 2 y t + p t * deriv y t + (q t / α) * u -
            (1 - α) * ((deriv y t) ^ 2 / u)) := by
    rw [hx_deriv2, hx_deriv, hu_sub2, hu_α]
    field_simp [hα_ne, hu_ne]
    ring
  have hRHS :
      b t / (u ^ α) ^ ρ₁ + c t / (u ^ α) ^ ρ₂ + e t =
        α * u ^ (α - 1) *
          ((c t / α) * u ^ (1 - α - α * ρ₂) + (e t / α) * u ^ (1 - α) + b t / α) := by
    rw [div_eq_mul_inv, hu_ρ₁, inv_inv, div_eq_mul_inv (c t), hu_ρ₂]
    have he_mul : e t = α * u ^ (α - 1) * ((e t / α) * u ^ (1 - α)) := by
      calc e t = e t * 1 := (mul_one _).symm
        _ = e t * (u ^ (α - 1) * u ^ (1 - α)) := congrArg (e t * ·) hu_one.symm
        _ = α * u ^ (α - 1) * ((e t / α) * u ^ (1 - α)) := by field_simp [hα_ne]
    calc b t * u ^ (α - 1) + c t * (u ^ (α - 1) * u ^ (1 - α - α * ρ₂)) + e t
        = α * u ^ (α - 1) * (b t / α + (c t / α) * u ^ (1 - α - α * ρ₂)) +
            α * u ^ (α - 1) * ((e t / α) * u ^ (1 - α)) := by
          rw [← he_mul]; field_simp [hα_ne]
      _ = α * u ^ (α - 1) *
            ((c t / α) * u ^ (1 - α - α * ρ₂) + (e t / α) * u ^ (1 - α) + b t / α) := by ring
  dsimp only
  rw [hLHS, hRHS]
  constructor
  · intro h
    have hsub :
        α * u ^ (α - 1) *
          ((iteratedDeriv 2 y t + p t * deriv y t + (q t / α) * u -
              (1 - α) * ((deriv y t) ^ 2 / u)) -
            ((c t / α) * u ^ (1 - α - α * ρ₂) + (e t / α) * u ^ (1 - α) + b t / α)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hsub with h0 | h0
    · exact absurd h0 hfac_ne
    · linarith
  · intro h
    have hsub :
        iteratedDeriv 2 y t + p t * deriv y t + (q t / α) * u -
            (1 - α) * ((deriv y t) ^ 2 / u) =
          (c t / α) * u ^ (1 - α - α * ρ₂) + (e t / α) * u ^ (1 - α) + b t / α := by
      linarith
    rw [hsub]

/-- Forward change-of-variables implication: if `0 < ρ₁` and `y` solves the transformed
equation, then `x(t) = (y(t)) ^ (1 / (ρ₁ + 1))` solves the original equation. -/
theorem isSol_rpow_of_isTransformedSol {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) {y : ℝ → ℝ} (hy : IsTransformedSol ω p q b c e ρ₁ ρ₂ y) :
    IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  rcases hy with ⟨hy_per, hy_diff, hy_pos, hy_ode⟩
  refine ⟨fun t ↦ by dsimp only; rw [hy_per t],
    hy_diff.rpow_const_of_ne fun t ↦ (hy_pos t).ne',
    fun t ↦ Real.rpow_pos_of_pos (hy_pos t) _,
    fun t ↦ (ode_rpow_pointwise_iff hρ₁ hy_diff hy_pos t).mpr (hy_ode t)⟩

private lemma rpow_add_one_rpow_transformExp {ρ₁ u : ℝ} (hρ₁ : 0 < ρ₁) (hu : 0 < u) :
    (u ^ (ρ₁ + 1)) ^ transformExp ρ₁ = u := by
  rw [← Real.rpow_mul hu.le, transformExp_def]
  have hne : ρ₁ + 1 ≠ 0 := by linarith
  rw [mul_one_div_cancel hne, Real.rpow_one]

/-- Reverse change-of-variables implication: if `0 < ρ₁` and `x` solves the original equation,
then `y(t) = (x(t)) ^ (ρ₁ + 1)` solves the transformed equation. -/
theorem isTransformedSol_rpow_of_isSol {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) {x : ℝ → ℝ} (hx : IsSol ω p q b c e ρ₁ ρ₂ x) :
    IsTransformedSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (x t) ^ (ρ₁ + 1)) := by
  rcases hx with ⟨hx_per, hx_diff, hx_pos, hx_ode⟩
  let y : ℝ → ℝ := fun t ↦ (x t) ^ (ρ₁ + 1)
  have hy_per : Function.Periodic y ω := fun t ↦ by dsimp only [y]; rw [hx_per t]
  have hy_diff : ContDiff ℝ 2 y := hx_diff.rpow_const_of_ne fun t ↦ (hx_pos t).ne'
  have hy_pos : ∀ t, 0 < y t := fun t ↦ Real.rpow_pos_of_pos (hx_pos t) _
  have hxy_fun : (fun s ↦ (y s) ^ transformExp ρ₁) = x :=
    funext fun s ↦ rpow_add_one_rpow_transformExp hρ₁ (hx_pos s)
  refine ⟨hy_per, hy_diff, hy_pos, fun t ↦ ?_⟩
  refine (ode_rpow_pointwise_iff hρ₁ hy_diff hy_pos t).mp ?_
  dsimp only
  have hxy_pt : (y t) ^ transformExp ρ₁ = x t := congrFun hxy_fun t
  rw [hxy_fun, hxy_pt]
  exact hx_ode t

/-- Pointwise change-of-variables equivalence for positive functions `x` (`0 < ρ₁`). -/
theorem isSol_iff_isTransformedSol {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) {x : ℝ → ℝ} (hx_pos : ∀ t, 0 < x t) :
    IsSol ω p q b c e ρ₁ ρ₂ x ↔
      IsTransformedSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (x t) ^ (ρ₁ + 1)) := by
  refine ⟨isTransformedSol_rpow_of_isSol hρ₁, fun hy ↦ ?_⟩
  have hsol := isSol_rpow_of_isTransformedSol hρ₁ hy
  have hxy : (fun t ↦ ((x t) ^ (ρ₁ + 1)) ^ transformExp ρ₁) = x :=
    funext fun t ↦ rpow_add_one_rpow_transformExp hρ₁ (hx_pos t)
  rwa [hxy] at hsol

/-- Pointwise change-of-variables equivalence for positive functions `y` (`0 < ρ₁`). -/
theorem isTransformedSol_iff_isSol_rpow {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) {y : ℝ → ℝ} (hy_pos : ∀ t, 0 < y t) :
    IsTransformedSol ω p q b c e ρ₁ ρ₂ y ↔
      IsSol ω p q b c e ρ₁ ρ₂ (fun t ↦ (y t) ^ transformExp ρ₁) := by
  refine ⟨isSol_rpow_of_isTransformedSol hρ₁, fun hx ↦ ?_⟩
  have hsol := isTransformedSol_rpow_of_isSol hρ₁ hx
  have hyx : (fun t ↦ ((y t) ^ transformExp ρ₁) ^ (ρ₁ + 1)) = y := funext fun t ↦ by
    rw [← Real.rpow_mul (hy_pos t).le, transformExp_def]
    have hne : ρ₁ + 1 ≠ 0 := by linarith
    rw [one_div_mul_cancel hne, Real.rpow_one]
  rwa [hyx] at hsol

/-- Existence equivalence: the original equation admits a positive `ω`-periodic `C²` solution iff
the transformed equation does (`0 < ρ₁`). -/
theorem exists_isSol_iff_exists_isTransformedSol {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) :
    (∃ x, IsSol ω p q b c e ρ₁ ρ₂ x) ↔ (∃ y, IsTransformedSol ω p q b c e ρ₁ ρ₂ y) :=
  ⟨fun ⟨_, hx⟩ ↦ ⟨_, isTransformedSol_rpow_of_isSol hρ₁ hx⟩,
    fun ⟨_, hy⟩ ↦ ⟨_, isSol_rpow_of_isTransformedSol hρ₁ hy⟩⟩

/-! ### 4. Nonlinear Forcing Functional on `FunctionalSpaces.PeriodicC1` -/

/-- The transformed nonlinear forcing term evaluated on `y : FunctionalSpaces.PeriodicC1 ω ℝ`:
`(c t / α) * (y t)^(1 - α - α * ρ₂) + (e t / α) * (y t)^(1 - α) +`
`(1 - α) * ((y'(t))² / y t) + b t / α`. -/
def rhsFun {ω : ℝ} (b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (y : PeriodicC1 ω ℝ) (t : ℝ) : ℝ :=
  let α := transformExp ρ₁
  (c t / α) * (y t) ^ (1 - α - α * ρ₂) + (e t / α) * (y t) ^ (1 - α) +
    (1 - α) * ((y.derivFun t) ^ 2 / y t) + b t / α

/-- Definitional equality expanding `Papers.arxiv_2204_03908.rhsFun` as a function of `t`. -/
theorem rhsFun_def {ω : ℝ} (b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (y : PeriodicC1 ω ℝ) :
    rhsFun b c e ρ₁ ρ₂ y = fun t ↦
      let α := transformExp ρ₁
      (c t / α) * (y t) ^ (1 - α - α * ρ₂) + (e t / α) * (y t) ^ (1 - α) +
        (1 - α) * ((y.derivFun t) ^ 2 / y t) + b t / α := rfl

@[simp, grind =]
theorem rhsFun_apply {ω : ℝ} (b c e : ℝ → ℝ) (ρ₁ ρ₂ : ℝ) (y : PeriodicC1 ω ℝ)
    (t : ℝ) :
    rhsFun b c e ρ₁ ρ₂ y t =
      (c t / transformExp ρ₁) * (y t) ^ (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) +
        (e t / transformExp ρ₁) * (y t) ^ (1 - transformExp ρ₁) +
        (1 - transformExp ρ₁) * ((y.derivFun t) ^ 2 / y t) + b t / transformExp ρ₁ := rfl

/-- Continuity of `t ↦ rhsFun b c e ρ₁ ρ₂ y t` when `b, c, e` are continuous and `y` is
everywhere strictly positive. -/
theorem continuous_rhsFun {ω : ℝ} {b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {y : PeriodicC1 ω ℝ}
    (hb : Continuous b) (hc : Continuous c) (he : Continuous e) (hy : ∀ t, 0 < y t) :
    Continuous (rhsFun b c e ρ₁ ρ₂ y) := by
  have hy_ne : ∀ t, y t ≠ 0 := fun t ↦ (hy t).ne'
  have h1 : Continuous fun t ↦ (y t) ^ (1 - transformExp ρ₁ - transformExp ρ₁ * ρ₂) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (y.continuous.continuousAt.rpow_const (Or.inl (hy_ne t)))
  have h2 : Continuous fun t ↦ (y t) ^ (1 - transformExp ρ₁) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (y.continuous.continuousAt.rpow_const (Or.inl (hy_ne t)))
  have h3 : Continuous fun t ↦ (y.derivFun t) ^ 2 / y t :=
    ((y.continuous_derivFun.pow 2).div y.continuous hy_ne)
  exact ((((hc.div_const _).mul h1).add ((he.div_const _).mul h2)).add
    (continuous_const.mul h3)).add (hb.div_const _)

/-- Periodicity of `t ↦ rhsFun b c e ρ₁ ρ₂ y t` when `b, c, e` are `ω`-periodic. -/
theorem periodic_rhsFun {ω : ℝ} {b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ} {y : PeriodicC1 ω ℝ}
    (hb : Function.Periodic b ω) (hc : Function.Periodic c ω) (he : Function.Periodic e ω) :
    Function.Periodic (rhsFun b c e ρ₁ ρ₂ y) ω := fun t ↦ by
  simp only [rhsFun_apply, hb t, hc t, he t, y.apply_add_period t, y.derivFun_apply_add_period t]

/-- Equivalence between `IsTransformedSol` for `y : FunctionalSpaces.PeriodicC1 ω ℝ` and the
pointwise
second-order derivative relation on `y.derivFun` with forcing `rhsFun`. -/
theorem isTransformedSol_iff_periodicC1_ode {ω : ℝ} {p q b c e : ℝ → ℝ} {ρ₁ ρ₂ : ℝ}
    (hp : Continuous p) (hq : Continuous q) (hb : Continuous b) (hc : Continuous c)
    (he : Continuous e) (y : PeriodicC1 ω ℝ) :
    IsTransformedSol ω p q b c e ρ₁ ρ₂ y ↔
      (∀ t, 0 < y t) ∧
        ∀ t, HasDerivAt y.derivFun
          (-p t * y.derivFun t - (q t / transformExp ρ₁) * y t + rhsFun b c e ρ₁ ρ₂ y t) t := by
  constructor
  · rintro ⟨_, hy_diff, hy_pos, hy_ode⟩
    refine ⟨hy_pos, fun t ↦ ?_⟩
    have hdy_eq : deriv (y : ℝ → ℝ) = y.derivFun := funext y.deriv_eq
    have hdiff_d : DifferentiableAt ℝ (y.derivFun : ℝ → ℝ) t := by
      rw [← hdy_eq]
      exact hy_diff.differentiable_deriv_two t
    have hderiv_d : deriv (y.derivFun : ℝ → ℝ) t = iteratedDeriv 2 (y : ℝ → ℝ) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdy_eq]
    have hode_t := hy_ode t
    rw [y.deriv_eq t] at hode_t
    have hrhs :
        -p t * y.derivFun t - (q t / transformExp ρ₁) * y t + rhsFun b c e ρ₁ ρ₂ y t =
          iteratedDeriv 2 (y : ℝ → ℝ) t := by
      rw [rhsFun_apply]
      linarith
    rw [hrhs, ← hderiv_d]
    exact hdiff_d.hasDerivAt
  · rintro ⟨hy_pos, hderiv⟩
    have hdy_eq : deriv (y : ℝ → ℝ) = y.derivFun := funext y.deriv_eq
    have hderiv_fun :
        deriv (y.derivFun : ℝ → ℝ) = fun t ↦
          -p t * y.derivFun t - (q t / transformExp ρ₁) * y t + rhsFun b c e ρ₁ ρ₂ y t :=
      funext fun t ↦ (hderiv t).deriv
    have hcont_d2 : Continuous (deriv (y.derivFun : ℝ → ℝ)) := by
      rw [hderiv_fun]
      exact (((hp.neg.mul y.continuous_derivFun).sub
        ((hq.div_const _).mul y.continuous)).add (continuous_rhsFun hb hc he hy_pos))
    have hy_diff1 : ContDiff ℝ 1 (y : ℝ → ℝ) := by
      rw [contDiff_one_iff_deriv, hdy_eq]
      exact ⟨fun t ↦ (y.hasDerivAt t).differentiableAt, y.continuous_derivFun⟩
    have hy_diff2 : ContDiff ℝ 2 (y : ℝ → ℝ) := by
      refine (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1)).mpr ⟨hy_diff1, ?_⟩
      rw [iteratedDeriv_one, hdy_eq, contDiff_one_iff_deriv]
      exact ⟨fun t ↦ (hderiv t).differentiableAt, hcont_d2⟩
    refine ⟨y.periodic, hy_diff2, hy_pos, fun t ↦ ?_⟩
    have h2 : iteratedDeriv 2 (y : ℝ → ℝ) t =
        -p t * y.derivFun t - (q t / transformExp ρ₁) * y t + rhsFun b c e ρ₁ ρ₂ y t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hdy_eq, (hderiv t).deriv]
    rw [y.deriv_eq t, h2, rhsFun_apply]
    ring

/-- Existential equivalence between `IsTransformedSol` and a positive `FunctionalSpaces.PeriodicC1 ω
ℝ`
solution of the `y.derivFun` ODE (`ω ≠ 0`, continuous coefficients). -/
theorem exists_isTransformedSol_iff_exists_periodicC1_ode {ω : ℝ} {p q b c e : ℝ → ℝ}
    {ρ₁ ρ₂ : ℝ} (hω : ω ≠ 0) (hp : Continuous p) (hq : Continuous q) (hb : Continuous b)
    (hc : Continuous c) (he : Continuous e) :
    (∃ y : ℝ → ℝ, IsTransformedSol ω p q b c e ρ₁ ρ₂ y) ↔
      ∃ y : PeriodicC1 ω ℝ, (∀ t, 0 < y t) ∧
        ∀ t, HasDerivAt y.derivFun
          (-p t * y.derivFun t - (q t / transformExp ρ₁) * y t + rhsFun b c e ρ₁ ρ₂ y t) t := by
  constructor
  · rintro ⟨y, hy⟩
    let yC1 : PeriodicC1 ω ℝ :=
      PeriodicC1.ofContDiff (hy.2.1.of_le (by norm_num)) hy.1 hω
    exact ⟨yC1, (isTransformedSol_iff_periodicC1_ode hp hq hb hc he yC1).mp hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (isTransformedSol_iff_periodicC1_ode hp hq hb hc he y).mpr hy⟩

/-- Uniform continuity estimate for `rhsFun` on `coneAnnulus (FunctionalSpaces.posPeriodicCone ω σ
δ) r R`
over `t ∈ [0, ω]`, derived via Heine–Cantor on `[0, ω] × [σ * r, R] × [-R, R]`. -/
theorem uniformContinuous_rhsFun_coneAnnulus {ω σ δ r R ρ₁ ρ₂ : ℝ} {b c e : ℝ → ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hr : 0 < r)
    (hb : Continuous b) (hc : Continuous c) (he : Continuous e) :
    ∀ ε > 0, ∃ η > 0, ∀ u ∈ coneAnnulus (posPeriodicCone ω σ δ) r R,
      ∀ v ∈ coneAnnulus (posPeriodicCone ω σ δ) r R,
        ‖u - v‖ < η → ∀ t ∈ Icc 0 ω,
          |rhsFun b c e ρ₁ ρ₂ u t - rhsFun b c e ρ₁ ρ₂ v t| ≤ ε := by
  let α := transformExp ρ₁
  let F : ℝ × ℝ × ℝ → ℝ := fun q ↦
    (c q.1 / α) * q.2.1 ^ (1 - α - α * ρ₂) + (e q.1 / α) * q.2.1 ^ (1 - α) +
      (1 - α) * (q.2.2 ^ 2 / q.2.1) + b q.1 / α
  let K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 ω ×ˢ (Icc (σ * r) R ×ˢ Icc (-R) R)
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hF_cont : ContinuousOn F K₀ := by
    intro q hq
    have hq_pos : 0 < q.2.1 := lt_of_lt_of_le (mul_pos hσ hr) hq.2.1.1
    have hq_ne : q.2.1 ≠ 0 := hq_pos.ne'
    have h_t : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.1) q := continuousAt_fst
    have h_x : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) q :=
      continuousAt_fst.comp continuousAt_snd
    have h_v : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) q :=
      continuousAt_snd.comp continuousAt_snd
    have h_c : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ c p.1 / α) q :=
      (hc.continuousAt.comp h_t).div_const α
    have h_e : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ e p.1 / α) q :=
      (he.continuousAt.comp h_t).div_const α
    have h_b : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ b p.1 / α) q :=
      (hb.continuousAt.comp h_t).div_const α
    have h_p1 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ (1 - α - α * ρ₂)) q :=
      h_x.rpow_const (Or.inl hq_ne)
    have h_p2 : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1 ^ (1 - α)) q :=
      h_x.rpow_const (Or.inl hq_ne)
    have h_q : ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2 ^ 2 / p.2.1) q :=
      (h_v.pow 2).div h_x hq_ne
    exact ((((h_c.mul h_p1).add (h_e.mul h_p2)).add
      (continuousAt_const.mul h_q)).add h_b).continuousWithinAt
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK₀.uniformContinuousOn_of_continuous hF_cont)
  have hmemK₀ : ∀ u ∈ coneAnnulus (posPeriodicCone ω σ δ) r R,
      ∀ t ∈ Icc 0 ω, (t, u t, u.derivFun t) ∈ K₀ := by
    intro u hu t ht
    refine ⟨ht, ⟨?_, ?_⟩, ?_⟩
    · calc σ * r ≤ σ * ‖u‖ := mul_le_mul_of_nonneg_left hu.2.1 hσ.le
        _ ≤ u t := sigma_mul_norm_le_apply_of_mem_posPeriodicCone hω hu.1 t
    · exact ((le_abs_self (u t)).trans
        (Real.norm_eq_abs _ ▸ u.norm_apply_le t)).trans hu.2.2
    · have hderiv_le : |u.derivFun t| ≤ R :=
        (Real.norm_eq_abs _ ▸ u.norm_derivFun_apply_le t).trans hu.2.2
      exact abs_le.mp hderiv_le
  intro ε hε
  obtain ⟨η, hη, hdist⟩ := huc ε hε
  refine ⟨η, hη, fun u hu v hv huv t ht ↦ ?_⟩
  have hlt : dist (t, u t, u.derivFun t) (t, v t, v.derivFun t) < η := by
    have h1 : dist (u t) (v t) < η := by
      rw [Real.dist_eq, ← PeriodicC1.sub_apply, ← Real.norm_eq_abs]
      exact ((u - v).norm_apply_le t).trans_lt huv
    have h2 : dist (u.derivFun t) (v.derivFun t) < η := by
      rw [Real.dist_eq, ← Real.norm_eq_abs]
      exact ((u - v).norm_derivFun_apply_le t).trans_lt huv
    simpa [Prod.dist_eq, dist_self] using max_lt hη (max_lt h1 h2)
  have hF_lt := hdist (t, u t, u.derivFun t) (hmemK₀ u hu t ht)
    (t, v t, v.derivFun t) (hmemK₀ v hv t ht) hlt
  simpa only [F, Real.dist_eq, rhsFun_apply] using hF_lt.le

/-! ### 5. Concrete Constant-Solution and Sharpness Witnesses -/

/-- Constant-solution witness for `IsSol` and `IsUndampedSol` (`x ≡ 1`, `ω = 1`, `p ≡ 0`,
`q ≡ 1`, `b ≡ -1`, `c ≡ 1`, `e ≡ 1`, `ρ₁ = 2`, `ρ₂ = 1`). -/
theorem const_one_isSol_witness :
    IsSol 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 1) 2 1 (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ rfl, contDiff_const, fun _ ↦ one_pos, fun _ ↦ ?_⟩
  rw [iteratedDeriv_const, deriv_const']
  norm_num

/-- Constant-solution witness for `IsUndampedSol` (`x ≡ 1`, `ω = 1`, `q ≡ 1`, `b ≡ -1`, `c ≡ 1`,
`e ≡ 1`, `ρ₁ = 2`, `ρ₂ = 1`). -/
theorem const_one_isUndampedSol_witness :
    IsUndampedSol 1 (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 1) 2 1 (fun _ ↦ 1) :=
  const_one_isSol_witness

/-- Constant-solution witness for `IsTransformedSol` corresponding to `const_one_isSol_witness`
(`y ≡ 1`, `α = 1 / 3`). -/
theorem const_one_isTransformedSol_witness :
    IsTransformedSol 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 1) 2 1
      (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ rfl, contDiff_const, fun _ ↦ one_pos, fun _ ↦ ?_⟩
  rw [iteratedDeriv_const, deriv_const', transformExp_def]
  norm_num

/-- Non-unit constant-solution witness for `IsSol` (`x ≡ 2`, `ω = 1`, `p ≡ 0`, `q ≡ 1`,
`b ≡ -4`, `c ≡ 2`, `e ≡ 2`, `ρ₁ = 2`, `ρ₂ = 1`). -/
theorem const_two_isSol_witness :
    IsSol 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -4) (fun _ ↦ 2) (fun _ ↦ 2) 2 1 (fun _ ↦ 2) := by
  refine ⟨fun _ ↦ rfl, contDiff_const, fun _ ↦ by norm_num, fun _ ↦ ?_⟩
  rw [iteratedDeriv_const, deriv_const']
  norm_num

/-- Non-unit constant-solution witness for `IsTransformedSol` (`y ≡ 8 = 2 ^ 3`, `α = 1 / 3`),
derived from `const_two_isSol_witness` via `isTransformedSol_rpow_of_isSol`. -/
theorem const_eight_isTransformedSol_witness :
    IsTransformedSol 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ -4) (fun _ ↦ 2) (fun _ ↦ 2) 2 1
      (fun _ ↦ 8) := by
  have h := isTransformedSol_rpow_of_isSol (ρ₁ := 2) (by norm_num) const_two_isSol_witness
  have heq : (fun _ : ℝ ↦ (2 : ℝ) ^ ((2 : ℝ) + 1)) = fun _ ↦ (8 : ℝ) := by
    ext _; norm_num
  rwa [heq] at h

/-- Sharpness witness: the negative constant function `x ≡ -1` is not an `IsSol` even when
`x ^ (ρ₁ + 1) ≡ 1` satisfies `IsTransformedSol` (`ρ₁ = 1`), showing the positivity guard in
`isSol_iff_isTransformedSol` is essential. -/
theorem not_isSol_const_neg_one :
    ¬ IsSol 1 0 (fun _ ↦ 1) (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 1) 1 1 (fun _ ↦ -1) := by
  intro h
  have hpos := h.2.2.1 0
  norm_num at hpos

end Papers.arxiv_2204_03908
