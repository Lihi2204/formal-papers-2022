/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.HadamardIdeal.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2211_10610.PolynomialStructure
public import Papers.arxiv_2211_10610.SimilarityAndRG

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Deformed Hamilton–Jacobi Series, Scalings, and IR Expansions

Formalizes the formal IR Hamilton–Jacobi and effective potential power series, polynomial and
rational jet expressions, scaling and similarity covariance, `Φ`-jet expansions, and `N`-th order
approximate IR flow orbits of Calin Iuliu Lazaroiu, *On the slow roll expansion of one-field
cosmological models* (`arXiv:2211.10610v1`), proved under standard Lean axioms.

## Main declarations

* `SmoothFun`, `smoothDeriv`, `seriesDeriv`, `smoothPhi`, `smoothRecipTwoPhi`, `smoothU0`:
  smooth subalgebra `C^∞(ℝ)`, differentiation on `C^∞(ℝ)` and `C^∞(ℝ)⟦ε⟧`, and leading terms.
* `deformedHJRHS`, `IsFormalDeformedHJ`, `formalIRCoeff`, `formalIRFamily`,
  `formalDeformedHJ_existsUnique`, `formalDeformedHJ_sq_eq`, `formalEffPotFamily`:
  uniqueness of the formal IR HJ family (`prop:un`), low-order coefficients, and squared identity.
* `prop_unpoly`, `prop_uuprimeseries`: `Q_n` and `D(2n-1) Q_n` formulas on jets of `u₀`, `√(2Φ)`.
* `lemma_unscalings`, `formalIRHJTerm`, `formalIRHJPartialSum`, `formalIREffPotTerm`,
  `formalIREffPotPartialSum`, `prop_subs`, `cor_IRsim`: scalings, `H_IR = u|_{ε=1}`, covariance.
* `prop_ExpPhi`, `cor_IRexpansions`, `irHJApprox`, `irEffPotApprox`, `irSpeedApprox`,
  `irApproxOrbit`, `IsIRApproxCosmoCurve`, `irApproxTime`: `Φ`-jet expansions and IR orbits.

## Source correspondence

* `single.tex` (`sec:deformed`, `prop:un`, `prop:unpoly`,
  `prop:uuprimeseries`, `lemma:unscalings`, `prop:subs`, `prop:ExpPhi`, `cor:IRexpansions`).
-/

public section

namespace Papers.arxiv_2211_10610

open Finset MvPolynomial
open scoped ContDiff Interval Topology Papers.arxiv_2211_10610

/-! ### 1. Smooth subalgebra `C^∞(ℝ)`, derivatives on `C^∞(ℝ)⟦ε⟧`, and model functions -/

/-- The commutative `ℝ`-algebra `C^∞(ℝ)` of smooth univariate real functions. -/
abbrev SmoothFun : Type := ContDiff.smoothSubalgebra ℝ

/-- Construct an element of `SmoothFun` from a smooth function `ℝ → ℝ`. -/
def mkSmoothFun (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : SmoothFun := ⟨f, hf⟩

theorem mkSmoothFun_def (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    mkSmoothFun f hf = ⟨f, hf⟩ := by rfl

@[simp]
theorem mkSmoothFun_apply (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    ((mkSmoothFun f hf : SmoothFun) : ℝ → ℝ) x = f x := by rfl

theorem smoothFun_contDiff (f : SmoothFun) : ContDiff ℝ ∞ (f : ℝ → ℝ) := ContDiff.contDiff_coe f

private lemma coe_sum_smoothFun {ι : Type*} (s : Finset ι) (f : ι → SmoothFun) (x : ℝ) :
    ((∑ i ∈ s, f i : SmoothFun) : ℝ → ℝ) x = ∑ i ∈ s, (f i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s h _ => simp [Finset.sum_insert h]

private lemma coe_prod_smoothFun {ι : Type*} (s : Finset ι) (f : ι → SmoothFun) (x : ℝ) :
    ((∏ i ∈ s, f i : SmoothFun) : ℝ → ℝ) x = ∏ i ∈ s, (f i : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s h _ => simp [Finset.prod_insert h]

/-- Spatial differentiation `f ↦ f'` as an `ℝ`-linear map `SmoothFun →ₗ[ℝ] SmoothFun`. -/
noncomputable def smoothDeriv : SmoothFun →ₗ[ℝ] SmoothFun :=
  (ContDiff.lineDerivEnd (1 : ℝ)).toLinearMap

theorem smoothDeriv_def (f : SmoothFun) :
    smoothDeriv f = ContDiff.lineDerivEnd (1 : ℝ) f := by rfl

@[simp]
theorem smoothDeriv_apply (f : SmoothFun) (x : ℝ) :
    (smoothDeriv f : ℝ → ℝ) x = deriv (f : ℝ → ℝ) x := by
  rw [smoothDeriv_def, ContDiff.coe_lineDerivEnd_apply, fderiv_apply_one_eq_deriv]

theorem coe_smoothDeriv (f : SmoothFun) : (smoothDeriv f : ℝ → ℝ) = deriv (f : ℝ → ℝ) :=
  funext (smoothDeriv_apply f)

theorem smoothDeriv_mul (f g : SmoothFun) :
    smoothDeriv (f * g) = f * smoothDeriv g + g * smoothDeriv f := by
  simp only [smoothDeriv_def, Derivation.leibniz, smul_eq_mul]

theorem smoothDeriv_algebraMap (c : ℝ) : smoothDeriv (algebraMap ℝ SmoothFun c) = 0 := by
  rw [smoothDeriv_def, Derivation.map_algebraMap]

theorem smoothDeriv_one : smoothDeriv (1 : SmoothFun) = 0 := by
  rw [smoothDeriv_def, Derivation.map_one_eq_zero]

theorem iteratedDeriv_smoothFun_eq (f : SmoothFun) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (f : ℝ → ℝ) x = ((smoothDeriv^[k] f : SmoothFun) : ℝ → ℝ) x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← coe_smoothDeriv]; exact ih _

/-- Coefficientwise spatial differentiation `u ↦ u'` on `PowerSeries SmoothFun`. -/
noncomputable def seriesDeriv : PowerSeries SmoothFun →ₗ[ℝ] PowerSeries SmoothFun where
  toFun u := PowerSeries.mk fun n ↦ smoothDeriv (PowerSeries.coeff n u)
  map_add' _ _ := PowerSeries.ext fun _ ↦ by simp
  map_smul' _ _ := PowerSeries.ext fun _ ↦ by simp

theorem seriesDeriv_def (u : PowerSeries SmoothFun) :
    seriesDeriv u = PowerSeries.mk fun n ↦ smoothDeriv (PowerSeries.coeff n u) := by rfl

@[simp]
theorem coeff_seriesDeriv (n : ℕ) (u : PowerSeries SmoothFun) :
    PowerSeries.coeff n (seriesDeriv u) = smoothDeriv (PowerSeries.coeff n u) := by
  rw [seriesDeriv_def, PowerSeries.coeff_mk]

theorem seriesDeriv_C (f : SmoothFun) :
    seriesDeriv (PowerSeries.C f) = PowerSeries.C (smoothDeriv f) :=
  PowerSeries.ext fun n ↦ by cases n <;> simp

theorem seriesDeriv_C_algebraMap (c : ℝ) :
    seriesDeriv (PowerSeries.C (algebraMap ℝ SmoothFun c)) = 0 := by
  rw [seriesDeriv_C, smoothDeriv_algebraMap, map_zero]

theorem seriesDeriv_X : seriesDeriv (PowerSeries.X : PowerSeries SmoothFun) = 0 :=
  PowerSeries.ext fun n ↦ by
    rw [coeff_seriesDeriv, PowerSeries.coeff_X]; split_ifs <;> simp [smoothDeriv_one]

theorem seriesDeriv_mul (u v : PowerSeries SmoothFun) :
    seriesDeriv (u * v) = u * seriesDeriv v + v * seriesDeriv u := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [map_add, coeff_seriesDeriv, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, map_sum]
  simp_rw [coeff_seriesDeriv, smoothDeriv_mul, Finset.sum_add_distrib]; congr 1
  exact Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ Finset.mem_antidiagonal.mpr (add_comm p.1 p.2 ▸ Finset.mem_antidiagonal.mp hp))
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ ⟨(q.2, q.1), Finset.mem_antidiagonal.mpr
      (add_comm q.1 q.2 ▸ Finset.mem_antidiagonal.mp hq), rfl⟩) (fun _ _ ↦ rfl)

theorem seriesDeriv_X_pow_mul (k : ℕ) (u : PowerSeries SmoothFun) :
    seriesDeriv (PowerSeries.X ^ k * u) = PowerSeries.X ^ k * seriesDeriv u := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_seriesDeriv, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  split_ifs; exacts [(coeff_seriesDeriv _ _).symm, map_zero smoothDeriv]

/-- The potential `Φ` as an element of `SmoothFun`. -/
def smoothPhi (Φ : SmoothPosPotential) : SmoothFun := mkSmoothFun Φ.1 Φ.2.contDiff

theorem smoothPhi_def (Φ : SmoothPosPotential) :
    smoothPhi Φ = mkSmoothFun Φ.1 Φ.2.contDiff := by rfl

@[simp]
theorem smoothPhi_apply (Φ : SmoothPosPotential) (x : ℝ) :
    (smoothPhi Φ : ℝ → ℝ) x = Φ.1 x := by rfl

/-- The smooth reciprocal `(2Φ)⁻¹ ∈ SmoothFun`. -/
noncomputable def smoothRecipTwoPhi (Φ : SmoothPosPotential) : SmoothFun :=
  mkSmoothFun (fun x ↦ (2 * Φ.1 x)⁻¹)
    ((contDiff_const.mul Φ.2.contDiff).inv fun x ↦ by positivity [Φ.2.pos x])

theorem smoothRecipTwoPhi_def (Φ : SmoothPosPotential) :
    smoothRecipTwoPhi Φ = mkSmoothFun (fun x ↦ (2 * Φ.1 x)⁻¹)
      ((contDiff_const.mul Φ.2.contDiff).inv fun x ↦ by positivity [Φ.2.pos x]) := by rfl

@[simp]
theorem smoothRecipTwoPhi_apply (Φ : SmoothPosPotential) (x : ℝ) :
    (smoothRecipTwoPhi Φ : ℝ → ℝ) x = (2 * Φ.1 x)⁻¹ := by rfl

theorem two_mul_smoothPhi_mul_smoothRecipTwoPhi (Φ : SmoothPosPotential) :
    (2 : SmoothFun) * smoothPhi Φ * smoothRecipTwoPhi Φ = 1 := by
  apply Subtype.ext; ext x; change 2 * Φ.1 x * (2 * Φ.1 x)⁻¹ = 1
  exact mul_inv_cancel₀ (by positivity [Φ.2.pos x])

/-- Smoothness of `√(2Φ)` for any `Φ : SmoothPosPotential`. -/
theorem contDiff_sqrt_two_mul (Φ : SmoothPosPotential) :
    ContDiff ℝ ∞ (fun x ↦ Real.sqrt (2 * Φ.1 x)) :=
  contDiff_iff_contDiffAt.mpr fun x ↦ (Real.contDiffAt_sqrt (by positivity [Φ.2.pos x])).comp x
    (contDiff_const.mul Φ.2.contDiff).contDiffAt

/-- The leading formal coefficient `u₀ = √(2Φ) / M₀ ∈ SmoothFun`. -/
noncomputable def smoothU0 (M₀ : PosReal) (Φ : SmoothPosPotential) : SmoothFun :=
  mkSmoothFun (fun x ↦ Real.sqrt (2 * Φ.1 x) / (M₀.1 : ℝ))
    ((contDiff_sqrt_two_mul Φ).div_const (M₀.1 : ℝ))

theorem smoothU0_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    smoothU0 M₀ Φ = mkSmoothFun (fun x ↦ Real.sqrt (2 * Φ.1 x) / (M₀.1 : ℝ))
      ((contDiff_sqrt_two_mul Φ).div_const (M₀.1 : ℝ)) := by rfl

@[simp]
theorem smoothU0_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (smoothU0 M₀ Φ : ℝ → ℝ) x = Real.sqrt (2 * Φ.1 x) / (M₀.1 : ℝ) := by rfl

theorem smoothU0_pos (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    0 < (smoothU0 M₀ Φ : ℝ → ℝ) x := by
  rw [smoothU0_apply]; exact div_pos (Real.sqrt_pos.mpr (by linarith [Φ.2.pos x])) (posReal_pos M₀)

theorem smoothU0_ne_zero (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (smoothU0 M₀ Φ : ℝ → ℝ) x ≠ 0 := (smoothU0_pos M₀ Φ x).ne'

theorem smoothU0_eq_hjThreshold (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (smoothU0 M₀ Φ : ℝ → ℝ) x = hjThreshold (M₀.1 : ℝ) Φ.1 x := by
  rw [smoothU0_apply, hjThreshold_def]

theorem smoothU0_sq (M₀ : PosReal) (Φ : SmoothPosPotential) :
    smoothU0 M₀ Φ ^ 2 = algebraMap ℝ SmoothFun (2 / (M₀.1 : ℝ) ^ 2) * smoothPhi Φ := by
  apply Subtype.ext; ext x
  simp only [Subalgebra.coe_pow, Pi.pow_apply, smoothU0_apply, Subalgebra.coe_mul, Pi.mul_apply,
    ContDiff.coe_algebraMap_smoothSubalgebra_apply, smoothPhi_apply, div_pow]
  rw [Real.sq_sqrt (by positivity [Φ.2.pos x])]; ring

/-- The smooth inverse `u₀⁻¹ ∈ SmoothFun`. -/
noncomputable def smoothU0Inv (M₀ : PosReal) (Φ : SmoothPosPotential) : SmoothFun :=
  mkSmoothFun (fun x ↦ ((smoothU0 M₀ Φ : ℝ → ℝ) x)⁻¹)
    ((smoothFun_contDiff (smoothU0 M₀ Φ)).inv (smoothU0_ne_zero M₀ Φ))

theorem smoothU0Inv_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    smoothU0Inv M₀ Φ = mkSmoothFun (fun x ↦ ((smoothU0 M₀ Φ : ℝ → ℝ) x)⁻¹)
      ((smoothFun_contDiff (smoothU0 M₀ Φ)).inv (smoothU0_ne_zero M₀ Φ)) := by rfl

@[simp]
theorem smoothU0Inv_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (smoothU0Inv M₀ Φ : ℝ → ℝ) x = ((smoothU0 M₀ Φ : ℝ → ℝ) x)⁻¹ := by rfl

@[simp]
theorem smoothU0_mul_smoothU0Inv (M₀ : PosReal) (Φ : SmoothPosPotential) :
    smoothU0 M₀ Φ * smoothU0Inv M₀ Φ = 1 := by
  apply Subtype.ext; ext x; rw [Subalgebra.coe_mul, Pi.mul_apply, smoothU0Inv_apply]
  exact mul_inv_cancel₀ (smoothU0_ne_zero M₀ Φ x)

@[simp]
theorem smoothU0Inv_mul_smoothU0 (M₀ : PosReal) (Φ : SmoothPosPotential) :
    smoothU0Inv M₀ Φ * smoothU0 M₀ Φ = 1 := by rw [mul_comm, smoothU0_mul_smoothU0Inv]

theorem isUnit_smoothU0 (M₀ : PosReal) (Φ : SmoothPosPotential) : IsUnit (smoothU0 M₀ Φ) :=
  ⟨⟨_, _, smoothU0_mul_smoothU0Inv M₀ Φ, smoothU0Inv_mul_smoothU0 M₀ Φ⟩, rfl⟩

/-- Smoothness of `scaleFun ε f` for `ε : PosReal` and `f : SmoothFun`. -/
theorem contDiff_scaleFun (ε : PosReal) (f : SmoothFun) :
    ContDiff ℝ ∞ (scaleFun (ε.1 : ℝ) (f : ℝ → ℝ)) :=
  (show scaleFun (ε.1 : ℝ) (f : ℝ → ℝ) = fun x ↦ (f : ℝ → ℝ) (x / (ε.1 : ℝ)) from
    funext (scaleFun_apply (ε.1 : ℝ) _)) ▸
    (smoothFun_contDiff f).comp (contDiff_id.div_const (ε.1 : ℝ))

/-- The `ε`-scale transform `f_ε(x) = f(x / ε)` on `SmoothFun`. -/
noncomputable def scaleSmoothFun (ε : PosReal) (f : SmoothFun) : SmoothFun :=
  mkSmoothFun (scaleFun (ε.1 : ℝ) (f : ℝ → ℝ)) (contDiff_scaleFun ε f)

theorem scaleSmoothFun_def (ε : PosReal) (f : SmoothFun) :
    scaleSmoothFun ε f =
      mkSmoothFun (scaleFun (ε.1 : ℝ) (f : ℝ → ℝ)) (contDiff_scaleFun ε f) := by rfl

@[simp]
theorem scaleSmoothFun_apply (ε : PosReal) (f : SmoothFun) (x : ℝ) :
    (scaleSmoothFun ε f : ℝ → ℝ) x = scaleFun (ε.1 : ℝ) (f : ℝ → ℝ) x := by rfl

@[simp]
theorem scaleSmoothFun_one (f : SmoothFun) : scaleSmoothFun 1 f = f := by
  apply Subtype.ext; ext x; rw [scaleSmoothFun_apply, posReal_one_val, scaleFun_one]

theorem scaleSmoothFun_mul (ε₁ ε₂ : PosReal) (f : SmoothFun) :
    scaleSmoothFun (ε₁ * ε₂) f = scaleSmoothFun ε₁ (scaleSmoothFun ε₂ f) := by
  apply Subtype.ext; ext x
  simp [scaleFun_apply, div_div, mul_comm (ε₁.1 : ℝ) (ε₂.1 : ℝ)]

@[simp]
theorem scaleSmoothFun_smul (ε : PosReal) (c : ℝ) (f : SmoothFun) :
    scaleSmoothFun ε (c • f) = c • scaleSmoothFun ε f := by
  apply Subtype.ext; ext x; simp [scaleFun_apply]

/-! ### 2. Formal deformed Hamilton–Jacobi equation and `prop:un` -/

/-- Substitution argument `(M₀⁴ / (2Φ)) ε² (u')²` under the square root in `\eqref{HJexp}`. -/
noncomputable def deformedHJArg (M₀ : PosReal) (Φ : SmoothPosPotential)
    (u : PowerSeries SmoothFun) : PowerSeries SmoothFun :=
  PowerSeries.C (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 4) * smoothRecipTwoPhi Φ) *
    PowerSeries.X ^ 2 * seriesDeriv u ^ 2

theorem deformedHJArg_def (M₀ : PosReal) (Φ : SmoothPosPotential) (u : PowerSeries SmoothFun) :
    deformedHJArg M₀ Φ u = PowerSeries.C (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 4) *
      smoothRecipTwoPhi Φ) * PowerSeries.X ^ 2 * seriesDeriv u ^ 2 := by rfl

theorem constantCoeff_deformedHJArg (M₀ : PosReal) (Φ : SmoothPosPotential)
    (u : PowerSeries SmoothFun) : PowerSeries.constantCoeff (deformedHJArg M₀ Φ u) = 0 := by
  simp [deformedHJArg_def]

theorem hasSubst_deformedHJArg (M₀ : PosReal) (Φ : SmoothPosPotential)
    (u : PowerSeries SmoothFun) : PowerSeries.HasSubst (deformedHJArg M₀ Φ u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_deformedHJArg M₀ Φ u)

/-- Right-hand side of the formal deformed Hamilton–Jacobi equation `\eqref{HJexp}`. -/
noncomputable def deformedHJRHS (M₀ : PosReal) (Φ : SmoothPosPotential)
    (u : PowerSeries SmoothFun) : PowerSeries SmoothFun :=
  PowerSeries.C (smoothU0 M₀ Φ) *
    PowerSeries.subst (deformedHJArg M₀ Φ u) (PowerSeries.binomialSeries SmoothFun (1 / 2 : ℚ))

theorem deformedHJRHS_def (M₀ : PosReal) (Φ : SmoothPosPotential) (u : PowerSeries SmoothFun) :
    deformedHJRHS M₀ Φ u = PowerSeries.C (smoothU0 M₀ Φ) *
      PowerSeries.subst (deformedHJArg M₀ Φ u)
        (PowerSeries.binomialSeries SmoothFun (1 / 2 : ℚ)) := by rfl

/-- Predicate that `u ∈ C^∞(ℝ)⟦ε⟧` solves the formal deformed HJ equation `\eqref{HJexp}`. -/
def IsFormalDeformedHJ (M₀ : PosReal) (Φ : SmoothPosPotential)
    (u : PowerSeries SmoothFun) : Prop := u = deformedHJRHS M₀ Φ u

theorem isFormalDeformedHJ_def (M₀ : PosReal) (Φ : SmoothPosPotential)
    (u : PowerSeries SmoothFun) : IsFormalDeformedHJ M₀ Φ u ↔ u = deformedHJRHS M₀ Φ u := Iff.rfl

/-- Canonical recursive coefficients `u_n ∈ C^∞(ℝ)` of the formal IR Hamilton–Jacobi family. -/
noncomputable def formalIRCoeff (M₀ : PosReal) (Φ : SmoothPosPotential) : ℕ → SmoothFun
  | 0 => smoothU0 M₀ Φ
  | n + 1 =>
    ∑ k ∈ (Finset.Icc 1 (n + 1)).attach, (binomHalf k.1 : ℝ) •
      (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ (2 * k.1)) * smoothU0Inv M₀ Φ ^ (2 * k.1 - 1) *
        ∑ s ∈ (compTuples (2 * k.1) (n + 1 - k.1)).attach, ∏ i : Fin (2 * k.1),
          have _hlt : s.1 i < n + 1 := by
            have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
            have hle := compTuples_apply_le s.2 i; omega
          smoothDeriv (formalIRCoeff M₀ Φ (s.1 i)))

@[simp]
theorem formalIRCoeff_zero (M₀ : PosReal) (Φ : SmoothPosPotential) :
    formalIRCoeff M₀ Φ 0 = smoothU0 M₀ Φ := by rw [formalIRCoeff]

theorem formalIRCoeff_succ (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    formalIRCoeff M₀ Φ (n + 1) = ∑ k ∈ Finset.Icc 1 (n + 1), (binomHalf k : ℝ) •
      (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ (2 * k)) * smoothU0Inv M₀ Φ ^ (2 * k - 1) *
        ∑ s ∈ compTuples (2 * k) (n + 1 - k),
          ∏ i : Fin (2 * k), smoothDeriv (formalIRCoeff M₀ Φ (s i))) := by
  conv_lhs => rw [formalIRCoeff]
  rw [← Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦ (binomHalf k : ℝ) •
    (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ (2 * k)) * smoothU0Inv M₀ Φ ^ (2 * k - 1) *
      ∑ s ∈ compTuples (2 * k) (n + 1 - k),
        ∏ i : Fin (2 * k), smoothDeriv (formalIRCoeff M₀ Φ (s i)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
  exact Finset.sum_attach (compTuples (2 * k.1) (n + 1 - k.1))
    fun s ↦ ∏ i : Fin (2 * k.1), smoothDeriv (formalIRCoeff M₀ Φ (s i))

/-- Pointwise recursion `\eqref{unrec}` for `formalIRCoeff` at `n + 1`. -/
theorem formalIRCoeff_succ_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff M₀ Φ (n + 1) : ℝ → ℝ) x =
      ∑ k ∈ Finset.Icc 1 (n + 1), ∑ s ∈ compTuples (2 * k) (n + 1 - k),
        (binomHalf k : ℝ) * (M₀.1 : ℝ) ^ (2 * k) *
          (∏ i : Fin (2 * k), deriv (formalIRCoeff M₀ Φ (s i) : ℝ → ℝ) x) /
            (smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * k - 1) := by
  rw [formalIRCoeff_succ, coe_sum_smoothFun]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, Subalgebra.coe_mul, Pi.mul_apply,
    ContDiff.coe_algebraMap_smoothSubalgebra_apply, Subalgebra.coe_pow, Pi.pow_apply,
    smoothU0Inv_apply, coe_sum_smoothFun, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [coe_prod_smoothFun]; simp_rw [smoothDeriv_apply]; rw [inv_pow, div_eq_mul_inv]; ring

/-- Canonical formal IR Hamilton–Jacobi family `u = ∑_{n≥0} u_n ε^{2n} ∈ C^∞(ℝ)⟦ε⟧`. -/
noncomputable def formalIRFamily (M₀ : PosReal) (Φ : SmoothPosPotential) :
    PowerSeries SmoothFun :=
  PowerSeries.mk fun m ↦ if m % 2 = 0 then formalIRCoeff M₀ Φ (m / 2) else 0

theorem formalIRFamily_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    formalIRFamily M₀ Φ =
      PowerSeries.mk fun m ↦ if m % 2 = 0 then formalIRCoeff M₀ Φ (m / 2) else 0 := by rfl

@[simp]
theorem coeff_two_mul_formalIRFamily (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    PowerSeries.coeff (2 * n) (formalIRFamily M₀ Φ) = formalIRCoeff M₀ Φ n := by
  rw [formalIRFamily_def, PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ by omega)]; simp

@[simp]
theorem coeff_two_mul_add_one_formalIRFamily (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) (formalIRFamily M₀ Φ) = 0 := by
  rw [formalIRFamily_def, PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ by omega)]

theorem coeff_zero_formalIRFamily (M₀ : PosReal) (Φ : SmoothPosPotential) :
    PowerSeries.coeff 0 (formalIRFamily M₀ Φ) = smoothU0 M₀ Φ := by
  simpa using coeff_two_mul_formalIRFamily M₀ Φ 0

@[simp]
theorem constantCoeff_formalIRFamily (M₀ : PosReal) (Φ : SmoothPosPotential) :
    PowerSeries.constantCoeff (formalIRFamily M₀ Φ) = smoothU0 M₀ Φ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_formalIRFamily]

theorem coeff_formalIRFamily_of_odd (M₀ : PosReal) (Φ : SmoothPosPotential) {m : ℕ}
    (hm : m % 2 = 1) : PowerSeries.coeff m (formalIRFamily M₀ Φ) = 0 := by
  rw [formalIRFamily_def, PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma coeff_pow_eq_sum_compTuples {R : Type*} [CommSemiring R]
    (v : PowerSeries R) (m t : ℕ) :
    PowerSeries.coeff t (v ^ m) =
      ∑ s ∈ compTuples m t, ∏ i : Fin m, PowerSeries.coeff (s i) v := by
  induction m generalizing t with
  | zero =>
    rw [pow_zero]; cases t with
    | zero =>
      have h0 : compTuples 0 0 = {Fin.elim0} := by
        ext s; simp [mem_compTuples_iff, funext_iff]
      rw [h0, Finset.sum_singleton, PowerSeries.coeff_one]; simp
    | succ t =>
      have he : compTuples 0 (t + 1) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦ by simp [mem_compTuples_iff] at hs
      rw [he, Finset.sum_empty, PowerSeries.coeff_one]; simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]; simp_rw [ih, Finset.sum_mul, Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ Fin.snoc x.2 x.1.2) (fun ⟨⟨a, b⟩, s⟩ hx ↦ by
      rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_compTuples_iff] at hx
      simp [mem_compTuples_iff, Fin.sum_univ_castSucc, hx.2, hx.1])
      (fun ⟨⟨a₁, b₁⟩, s₁⟩ hx₁ ⟨⟨a₂, b₂⟩, s₂⟩ hx₂ h ↦ by
        have hb : b₁ = b₂ := by simpa using congrFun h (Fin.last m)
        have hs : s₁ = s₂ := funext fun i ↦ by simpa using congrFun h i.castSucc
        subst hb hs; have h1 := (Finset.mem_sigma.mp hx₁).2
        have h2 := (Finset.mem_sigma.mp hx₂).2; rw [mem_compTuples_iff] at h1 h2
        have ha : a₁ = a₂ := h1.symm.trans h2; subst ha; rfl)
      (fun s hs ↦ by
        rw [mem_compTuples_iff, Fin.sum_univ_castSucc] at hs
        exact ⟨⟨(∑ i : Fin m, s i.castSucc, s (Fin.last m)), fun i ↦ s i.castSucc⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hs, mem_compTuples_iff.mpr rfl⟩,
          funext (Fin.lastCases (by simp) fun j ↦ by simp)⟩)
      (fun x _ ↦ by rw [Fin.prod_univ_castSucc]; simp)

private lemma coeff_subst_deformedHJArg (M₀ : PosReal) (Φ : SmoothPosPotential)
    (u : PowerSeries SmoothFun) (m : ℕ) :
    PowerSeries.coeff m (deformedHJRHS M₀ Φ u) =
      if m = 0 then smoothU0 M₀ Φ
      else ∑ k ∈ Finset.Icc 1 (m / 2), (binomHalf k : ℝ) • (smoothU0 M₀ Φ *
        (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 4) * smoothRecipTwoPhi Φ) ^ k *
        ∑ s ∈ compTuples (2 * k) (m - 2 * k),
          ∏ i : Fin (2 * k), smoothDeriv (PowerSeries.coeff (s i) u)) := by
  let c : SmoothFun := algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 4) * smoothRecipTwoPhi Φ
  have harg : ∀ k : ℕ, PowerSeries.coeff m ((deformedHJArg M₀ Φ u) ^ k) =
      if 2 * k ≤ m then c ^ k * PowerSeries.coeff (m - 2 * k) ((seriesDeriv u) ^ (2 * k))
      else 0 := fun k ↦ by
    rw [deformedHJArg_def, mul_pow, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', mul_ite, mul_zero]
  rw [deformedHJRHS_def, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_subst' (hasSubst_deformedHJArg M₀ Φ u)]
  have hsupp : Function.support (fun k : ℕ ↦
      PowerSeries.coeff k (PowerSeries.binomialSeries SmoothFun (1 / 2 : ℚ)) •
        PowerSeries.coeff m ((deformedHJArg M₀ Φ u) ^ k)) ⊆ Finset.Iic (m / 2) := by
    intro k hk; rw [Function.mem_support] at hk; rw [Finset.coe_Iic, Set.mem_Iic]
    by_contra! hgt; exact hk (by rw [harg k, ite_eq_right_iff.mpr (by omega), smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  cases m with
  | zero =>
    rw [Nat.zero_div, show Finset.Iic 0 = {0} from rfl, Finset.sum_singleton,
      PowerSeries.binomialSeries_coeff]
    simp
  | succ n =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      show Finset.Iic ((n + 1) / 2) = insert 0 (Finset.Icc 1 ((n + 1) / 2)) from by
        ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), pow_zero, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), smul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [harg k, ite_eq_left (by have := (Finset.mem_Icc.mp hk).2; omega),
      PowerSeries.binomialSeries_coeff, smul_eq_mul, smul_mul_assoc, one_mul, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℚ ℝ SmoothFun, ← Algebra.smul_def, binomHalf_def,
      mul_smul_comm, coeff_pow_eq_sum_compTuples]
    simp_rw [coeff_seriesDeriv, ← mul_assoc]; rfl

private lemma smoothU0_mul_c_pow (M₀ : PosReal) (Φ : SmoothPosPotential) {k : ℕ} (hk : 1 ≤ k) :
    smoothU0 M₀ Φ * (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 4) * smoothRecipTwoPhi Φ) ^ k =
      algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ (2 * k)) * smoothU0Inv M₀ Φ ^ (2 * k - 1) := by
  apply Subtype.ext; ext x; simp only [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_pow,
    Pi.pow_apply, ContDiff.coe_algebraMap_smoothSubalgebra_apply, smoothRecipTwoPhi_apply,
    smoothU0Inv_apply, smoothU0_apply]
  have hphi := Φ.2.pos x; have hm0 := posReal_pos M₀
  have hsqrt : Real.sqrt (2 * Φ.1 x) ^ 2 = 2 * Φ.1 x := Real.sq_sqrt (by positivity)
  have hsqrt_ne : Real.sqrt (2 * Φ.1 x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  cases k with
  | zero => omega
  | succ m =>
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, mul_pow, inv_pow, inv_pow, div_pow, inv_div]
    have hpow : Real.sqrt (2 * Φ.1 x) ^ (2 * m + 2) = (2 * Φ.1 x) ^ (m + 1) := by
      rw [show (2 * m + 2 : ℕ) = 2 * (m + 1) by omega, pow_mul, hsqrt]
    field_simp; rw [show Real.sqrt (2 * Φ.1 x) * ((M₀.1 : ℝ) ^ 4) ^ (m + 1) *
      Real.sqrt (2 * Φ.1 x) ^ (2 * m + 1) = Real.sqrt (2 * Φ.1 x) ^ (2 * m + 2) *
      ((M₀.1 : ℝ) ^ 4) ^ (m + 1) by ring, hpow]; ring

private lemma sum_compTuples_even_double {m d : ℕ} {f : ℕ → SmoothFun}
    (hf : ∀ j : ℕ, f (2 * j + 1) = 0) :
    (∑ s ∈ compTuples m (2 * d), ∏ i : Fin m, f (s i)) =
      ∑ t ∈ compTuples m d, ∏ i : Fin m, f (2 * t i) := by
  let E : Finset (Fin m → ℕ) := (compTuples m (2 * d)).filter fun s ↦ ∀ i, s i % 2 = 0
  have hfilt : (∑ s ∈ compTuples m (2 * d), ∏ i : Fin m, f (s i)) =
      ∑ s ∈ E, ∏ i : Fin m, f (s i) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs with hs
    · rfl
    · push Not at hs; obtain ⟨i₀, hi₀⟩ := hs
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (by rw [show s i₀ = 2 * (s i₀ / 2) + 1 by omega]; exact hf _)
  rw [hfilt]; refine Finset.sum_bij (fun s _ i ↦ s i / 2) (fun s hs ↦ by
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp hs; rw [mem_compTuples_iff] at ht ⊢
    have h2 : 2 * ∑ i : Fin m, s i / 2 = 2 * d := by
      rw [Finset.mul_sum, ← ht]; exact Finset.sum_congr rfl fun i _ ↦ by have := he i; omega
    omega)
    (fun s₁ h₁ s₂ h₂ heq ↦ funext fun i ↦ by
      have := congrFun heq i; have := (Finset.mem_filter.mp h₁).2 i
      have := (Finset.mem_filter.mp h₂).2 i; omega)
    (fun t ht ↦ ⟨fun i ↦ 2 * t i, Finset.mem_filter.mpr
      ⟨mem_compTuples_iff.mpr (by rw [← Finset.mul_sum, mem_compTuples_iff.mp ht]),
        fun i ↦ Nat.mul_mod_right 2 (t i)⟩,
      funext fun i ↦ Nat.mul_div_cancel_left (t i) two_pos⟩)
    (fun s hs ↦ Finset.prod_congr rfl fun i _ ↦ by
      have := (Finset.mem_filter.mp hs).2 i; rw [show 2 * (s i / 2) = s i by omega])

/-- The formal IR family `formalIRFamily` satisfies `IsFormalDeformedHJ`. -/
theorem isFormalDeformedHJ_formalIRFamily (M₀ : PosReal) (Φ : SmoothPosPotential) :
    IsFormalDeformedHJ M₀ Φ (formalIRFamily M₀ Φ) := by
  rw [isFormalDeformedHJ_def]; refine PowerSeries.ext fun m ↦ ?_
  rw [coeff_subst_deformedHJArg M₀ Φ (formalIRFamily M₀ Φ) m]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · cases n with
    | zero => simp only [mul_zero, ↓reduceIte, coeff_zero_formalIRFamily]
    | succ n =>
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), coeff_two_mul_formalIRFamily,
        formalIRCoeff_succ, show (2 * (n + 1)) / 2 = n + 1 by omega]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [smoothU0_mul_c_pow M₀ Φ (Finset.mem_Icc.mp hk).1,
        show 2 * (n + 1) - 2 * k = 2 * (n + 1 - k) by omega,
        sum_compTuples_even_double
          (f := fun j ↦ smoothDeriv (PowerSeries.coeff j (formalIRFamily M₀ Φ)))
          fun j ↦ by rw [coeff_two_mul_add_one_formalIRFamily, map_zero] ]
      simp_rw [coeff_two_mul_formalIRFamily]
  · rw [ite_eq_right_iff.mpr (fun h ↦ by omega), coeff_two_mul_add_one_formalIRFamily]; symm
    refine Finset.sum_eq_zero fun k hk ↦ smul_eq_zero.mpr (Or.inr (mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun s hs ↦ ?_)))
    have hkle : 2 * k ≤ 2 * n + 1 := by have := (Finset.mem_Icc.mp hk).2; omega
    rw [mem_compTuples_iff] at hs
    have hex_odd : ∃ i : Fin (2 * k), s i % 2 = 1 := by
      by_contra! hall
      have hev : (∑ i : Fin (2 * k), s i) % 2 = 0 := by
        rw [Finset.sum_congr rfl fun i _ ↦ show s i = 2 * (s i / 2) by have := hall i; omega,
          ← Finset.mul_sum]; omega
      omega
    obtain ⟨i₀, hi₀⟩ := hex_odd
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [coeff_formalIRFamily_of_odd M₀ Φ hi₀, map_zero])

/-- Any solution of `IsFormalDeformedHJ M₀ Φ` equals `formalIRFamily M₀ Φ`. -/
theorem eq_formalIRFamily_of_isFormalDeformedHJ {M₀ : PosReal} {Φ : SmoothPosPotential}
    {u : PowerSeries SmoothFun} (hu : IsFormalDeformedHJ M₀ Φ u) : u = formalIRFamily M₀ Φ := by
  have hrhs := isFormalDeformedHJ_formalIRFamily M₀ Φ
  refine PowerSeries.ext fun m ↦ Nat.strong_induction_on m fun m ih ↦ ?_
  rw [show PowerSeries.coeff m u = PowerSeries.coeff m (deformedHJRHS M₀ Φ u) from by rw [← hu],
    show PowerSeries.coeff m (formalIRFamily M₀ Φ) =
      PowerSeries.coeff m (deformedHJRHS M₀ Φ (formalIRFamily M₀ Φ)) from by rw [← hrhs],
    coeff_subst_deformedHJArg, coeff_subst_deformedHJArg]
  split_ifs with hm
  · rfl
  · refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    congr 2; refine Finset.sum_congr rfl fun s hs ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ih (s i) (by have := compTuples_apply_le hs i; omega)]

/-- Existence and uniqueness of the formal IR Hamilton–Jacobi family (`prop:un`). -/
theorem formalDeformedHJ_existsUnique (M₀ : PosReal) (Φ : SmoothPosPotential) :
    ∃! u : PowerSeries SmoothFun, IsFormalDeformedHJ M₀ Φ u :=
  ⟨formalIRFamily M₀ Φ, isFormalDeformedHJ_formalIRFamily M₀ Φ,
    fun _ hu ↦ eq_formalIRFamily_of_isFormalDeformedHJ hu⟩

/-- Full statement of `prop:un`: unique formal IR solution, `u₀`, vanishing odd terms, and
recursion `\eqref{unrec}`. -/
theorem prop_un (M₀ : PosReal) (Φ : SmoothPosPotential) :
    (∃! u : PowerSeries SmoothFun, IsFormalDeformedHJ M₀ Φ u) ∧
      (PowerSeries.constantCoeff (formalIRFamily M₀ Φ) = smoothU0 M₀ Φ) ∧
      (∀ n : ℕ, PowerSeries.coeff (2 * n + 1) (formalIRFamily M₀ Φ) = 0) ∧
      (∀ n : ℕ, ∀ x : ℝ,
        ((PowerSeries.coeff (2 * (n + 1)) (formalIRFamily M₀ Φ) : SmoothFun) : ℝ → ℝ) x =
          ∑ k ∈ Finset.Icc 1 (n + 1), ∑ s ∈ compTuples (2 * k) (n + 1 - k),
            (binomHalf k : ℝ) * (M₀.1 : ℝ) ^ (2 * k) * (∏ i : Fin (2 * k),
              deriv ((PowerSeries.coeff (2 * s i) (formalIRFamily M₀ Φ) : SmoothFun) :
                ℝ → ℝ) x) / (smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * k - 1)) :=
  ⟨formalDeformedHJ_existsUnique M₀ Φ, constantCoeff_formalIRFamily M₀ Φ,
    coeff_two_mul_add_one_formalIRFamily M₀ Φ, fun n x ↦ by
      simp_rw [coeff_two_mul_formalIRFamily]; exact formalIRCoeff_succ_apply M₀ Φ n x⟩

/-- Squared formal deformed Hamilton–Jacobi identity (`\eqref{Phieps}` for formal series). -/
theorem formalDeformedHJ_sq_eq {M₀ : PosReal} {Φ : SmoothPosPotential}
    {u : PowerSeries SmoothFun} (hu : IsFormalDeformedHJ M₀ Φ u) :
    u ^ 2 - PowerSeries.C (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2)) *
        PowerSeries.X ^ 2 * seriesDeriv u ^ 2 =
      PowerSeries.C (algebraMap ℝ SmoothFun (2 / (M₀.1 : ℝ) ^ 2) * smoothPhi Φ) := by
  have hsubst := hasSubst_deformedHJArg M₀ Φ u
  have hu_sq : u ^ 2 = PowerSeries.C (smoothU0 M₀ Φ ^ 2) * (1 + deformedHJArg M₀ Φ u) := by
    conv_lhs => rw [hu, deformedHJRHS_def, mul_pow, ← map_pow, ← PowerSeries.subst_pow hsubst,
      binomialSeries_half_sq SmoothFun, PowerSeries.subst_add hsubst,
      PowerSeries.subst_X hsubst, ← PowerSeries.C.map_one, PowerSeries.subst_C]
    simp
  have hcross : smoothU0 M₀ Φ ^ 2 *
        (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 4) * smoothRecipTwoPhi Φ) =
      algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) := by
    apply Subtype.ext; ext x
    simp only [Subalgebra.coe_mul, Pi.mul_apply, Subalgebra.coe_pow, Pi.pow_apply, smoothU0_apply,
      ContDiff.coe_algebraMap_smoothSubalgebra_apply, smoothRecipTwoPhi_apply, div_pow]
    rw [Real.sq_sqrt (by positivity [Φ.2.pos x])]
    have hne := Φ.2.ne_zero x; have hm0 := (posReal_pos M₀).ne'; field_simp
  rw [hu_sq, mul_add, mul_one, show PowerSeries.C (smoothU0 M₀ Φ ^ 2) * deformedHJArg M₀ Φ u =
      PowerSeries.C (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2)) *
        PowerSeries.X ^ 2 * seriesDeriv u ^ 2
    from by rw [deformedHJArg_def, ← mul_assoc, ← mul_assoc, ← map_mul, hcross],
    smoothU0_sq, add_sub_cancel_right]

/-- Specialization of `formalDeformedHJ_sq_eq` to `formalIRFamily M₀ Φ`. -/
theorem formalIRFamily_sq_eq (M₀ : PosReal) (Φ : SmoothPosPotential) :
    formalIRFamily M₀ Φ ^ 2 - PowerSeries.C (algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2)) *
        PowerSeries.X ^ 2 * seriesDeriv (formalIRFamily M₀ Φ) ^ 2 =
      PowerSeries.C (algebraMap ℝ SmoothFun (2 / (M₀.1 : ℝ) ^ 2) * smoothPhi Φ) :=
  formalDeformedHJ_sq_eq (isFormalDeformedHJ_formalIRFamily M₀ Φ)

private lemma compTuples_zero (m : ℕ) : compTuples m 0 = {fun _ ↦ 0} := by
  ext s; rw [mem_compTuples_iff, Finset.mem_singleton]
  exact ⟨fun hs ↦ funext fun i ↦ Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hs.le),
    by rintro rfl; simp⟩

private lemma compTuples_two_one : compTuples 2 1 = {(fun i : Fin 2 ↦ if i.1 = 0 then 0 else 1),
      (fun i : Fin 2 ↦ if i.1 = 0 then 1 else 0)} := by
  ext s; rw [mem_compTuples_iff, Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two]
  refine ⟨fun hs ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rcases (by omega : (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; funext i; fin_cases i <;> simp [h0, h1]
  · right; funext i; fin_cases i <;> simp [h0, h1]

/-- Explicit formula for `u₁` (`\eqref{u12}`). -/
theorem formalIRCoeff_one_eq (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) x = (binomHalf 1 : ℝ) * (M₀.1 : ℝ) ^ 2 *
      deriv (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 2 / (smoothU0 M₀ Φ : ℝ → ℝ) x := by
  rw [formalIRCoeff_succ_apply, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton,
    compTuples_zero, Finset.sum_singleton, Fin.prod_univ_two]; simp [sq]

/-- Explicit derivative formula for `u₁'` (`\eqref{u12}`). -/
theorem deriv_formalIRCoeff_one_eq (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    deriv (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) x = (binomHalf 1 : ℝ) * (M₀.1 : ℝ) ^ 2 *
      (2 * (smoothU0 M₀ Φ : ℝ → ℝ) x * deriv (smoothU0 M₀ Φ : ℝ → ℝ) x *
          iteratedDeriv 2 (smoothU0 M₀ Φ : ℝ → ℝ) x -
        deriv (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 3) / (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 2 := by
  rw [show (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) = fun t ↦ (binomHalf 1 : ℝ) * (M₀.1 : ℝ) ^ 2 *
    deriv (smoothU0 M₀ Φ : ℝ → ℝ) t ^ 2 / (smoothU0 M₀ Φ : ℝ → ℝ) t from
    funext (formalIRCoeff_one_eq M₀ Φ)]
  have hs := smoothFun_contDiff (smoothU0 M₀ Φ)
  have hd1 : HasDerivAt (deriv (smoothU0 M₀ Φ : ℝ → ℝ))
      (iteratedDeriv 2 (smoothU0 M₀ Φ : ℝ → ℝ) x) x := by
    have hd := hs.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top 1)) x
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd.hasDerivAt
  have hpow2 : HasDerivAt (fun t ↦ deriv (smoothU0 M₀ Φ : ℝ → ℝ) t ^ 2)
      (2 * deriv (smoothU0 M₀ Φ : ℝ → ℝ) x * iteratedDeriv 2 (smoothU0 M₀ Φ : ℝ → ℝ) x) x := by
    simpa [pow_two, two_mul, add_mul, mul_add] using hd1.fun_pow 2
  have hdiv := (hpow2.const_mul ((binomHalf 1 : ℝ) * (M₀.1 : ℝ) ^ 2)).div
    (hs.differentiable (by simp) x).hasDerivAt (smoothU0_ne_zero M₀ Φ x)
  change deriv ((fun t ↦ (binomHalf 1 : ℝ) * (M₀.1 : ℝ) ^ 2 *
    deriv (smoothU0 M₀ Φ : ℝ → ℝ) t ^ 2) / (smoothU0 M₀ Φ : ℝ → ℝ)) x = _
  rw [hdiv.deriv]; have hne := smoothU0_ne_zero M₀ Φ x; field_simp

/-- First explicit formula for `u₂` in terms of `u₀'` and `u₁'` (`\eqref{u12}`). -/
theorem formalIRCoeff_two_eq (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) x = (binomHalf 2 : ℝ) * (M₀.1 : ℝ) ^ 4 *
        deriv (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 4 / (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 3 +
      2 * (binomHalf 1 : ℝ) * (M₀.1 : ℝ) ^ 2 * deriv (smoothU0 M₀ Φ : ℝ → ℝ) x *
        deriv (formalIRCoeff M₀ Φ 1 : ℝ → ℝ) x / (smoothU0 M₀ Φ : ℝ → ℝ) x := by
  rw [formalIRCoeff_succ_apply, show Finset.Icc 1 2 = {1, 2} from rfl,
    Finset.sum_pair (by decide), compTuples_two_one,
    Finset.sum_pair (fun h ↦ by have := congrFun h 0; simp at this), compTuples_zero,
    Finset.sum_singleton, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_four]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, formalIRCoeff_zero]; ring

/-- Second explicit formula for `u₂` purely in terms of `u₀`, `u₀'`, `u₀''` (`\eqref{u12}`). -/
theorem formalIRCoeff_two_eq' (M₀ : PosReal) (Φ : SmoothPosPotential) (x : ℝ) :
    (formalIRCoeff M₀ Φ 2 : ℝ → ℝ) x = ((binomHalf 2 : ℝ) - 2 * (binomHalf 1 : ℝ) ^ 2) *
        (M₀.1 : ℝ) ^ 4 * deriv (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 4 / (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 3 +
      4 * (binomHalf 1 : ℝ) ^ 2 * (M₀.1 : ℝ) ^ 4 * deriv (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 2 *
        iteratedDeriv 2 (smoothU0 M₀ Φ : ℝ → ℝ) x / (smoothU0 M₀ Φ : ℝ → ℝ) x ^ 2 := by
  rw [formalIRCoeff_two_eq, deriv_formalIRCoeff_one_eq]
  have hne := smoothU0_ne_zero M₀ Φ x; field_simp; ring

/-- Formal IR effective potential family `V_eff = M₀² u ∈ C^∞(ℝ)⟦ε⟧` (`\eqref{Veff}`). -/
noncomputable def formalEffPotFamily (M₀ : PosReal) (Φ : SmoothPosPotential) :
    PowerSeries SmoothFun := algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) • formalIRFamily M₀ Φ

theorem formalEffPotFamily_def (M₀ : PosReal) (Φ : SmoothPosPotential) :
    formalEffPotFamily M₀ Φ =
      algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) • formalIRFamily M₀ Φ := by rfl

@[simp]
theorem coeff_formalEffPotFamily (M₀ : PosReal) (Φ : SmoothPosPotential) (m : ℕ) :
    PowerSeries.coeff m (formalEffPotFamily M₀ Φ) =
      algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) * PowerSeries.coeff m (formalIRFamily M₀ Φ) := by
  rw [formalEffPotFamily_def, PowerSeries.coeff_smul, smul_eq_mul]

/-! ### 3. Polynomial and rational formulas (`prop:unpoly`, `prop:uuprimeseries`) -/

private lemma eval_bihomogeneous_const {p : MvPolynomial ℕ ℚ} {d w : ℕ}
    (hp : IsBihomogeneous p d w) (c : ℝ) (v : ℕ → ℝ) :
    MvPolynomial.eval (fun j ↦ c * v j) (MvPolynomial.map (algebraMap ℚ ℝ) p) =
      c ^ d * MvPolynomial.eval v (MvPolynomial.map (algebraMap ℚ ℝ) p) := by
  have hbi := (isBihomogeneous_iff _ d w).mp (hp.map (algebraMap ℚ ℝ))
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ j ∈ e.support, e j = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum, jetDegWeight_apply, smul_eq_mul] using
      hbi.1 (MvPolynomial.mem_support_iff.mp he)
  rw [show ∏ j ∈ e.support, (c * v j) ^ e j =
      (∏ j ∈ e.support, c ^ e j) * ∏ j ∈ e.support, v j ^ e j from by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ mul_pow _ _ _,
    Finset.prod_pow_eq_pow_sum, hdeg]; ring

private lemma evalJetQ_const_mul {p : MvPolynomial ℕ ℚ} {d w : ℕ}
    (hp : IsBihomogeneous p d w) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    evalJetQ p (fun t ↦ c * f t) x = c ^ d * evalJetQ p f x := by
  rw [evalJetQ_def, evalJetQ_def, evalJet_def, evalJet_def]
  simp_rw [iteratedDeriv_const_mul_field]; exact eval_bihomogeneous_const hp c _

private lemma deriv_evalJetQ_hjPoly (M₀ : PosReal) (Φ : SmoothPosPotential) (m : ℕ)
    (hm : ∀ y : ℝ, (formalIRCoeff M₀ Φ m : ℝ → ℝ) y =
      (M₀.1 : ℝ) ^ (2 * m) * evalJetQ (hjPoly m) (smoothU0 M₀ Φ) y /
        (smoothU0 M₀ Φ : ℝ → ℝ) y ^ ((2 : ℤ) * m - 1)) (t : ℝ) :
    deriv (formalIRCoeff M₀ Φ m : ℝ → ℝ) t =
      (M₀.1 : ℝ) ^ (2 * m) * evalJetQ (opD ℚ (2 * (m : ℤ) - 1) (hjPoly m)) (smoothU0 M₀ Φ) t /
        (smoothU0 M₀ Φ : ℝ → ℝ) t ^ (2 * m) := by
  have hd := (hasDerivAt_evalJet_div_zpow (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly m))
    (smoothFun_contDiff (smoothU0 M₀ Φ)) (smoothU0_ne_zero M₀ Φ t)
    ((2 : ℤ) * m - 1)).const_mul ((M₀.1 : ℝ) ^ (2 * m))
  rw [show (formalIRCoeff M₀ Φ m : ℝ → ℝ) = fun y ↦ (M₀.1 : ℝ) ^ (2 * m) *
    (evalJet (MvPolynomial.map (algebraMap ℚ ℝ) (hjPoly m)) (smoothU0 M₀ Φ : ℝ → ℝ) y /
      (smoothU0 M₀ Φ : ℝ → ℝ) y ^ ((2 : ℤ) * m - 1)) from
      funext fun y ↦ by rw [hm y, evalJetQ_def, mul_div_assoc],
    hd.deriv, opD_map, ← evalJetQ_def, mul_div_assoc,
    show (2 : ℤ) * m - 1 + 1 = ((2 * m : ℕ) : ℤ) by omega, zpow_natCast]

/-- Polynomial representation of `u_n` (`prop:unpoly`, `\eqref{ununprime}`, part 1). -/
theorem formalIRCoeff_eq_evalJetQ (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
      (M₀.1 : ℝ) ^ (2 * n) * evalJetQ (hjPoly n) (smoothU0 M₀ Φ) x /
        (smoothU0 M₀ Φ : ℝ → ℝ) x ^ ((2 : ℤ) * n - 1) := by
  revert x; refine Nat.strong_induction_on n fun n ih x ↦ ?_
  cases n with
  | zero => simp [formalIRCoeff_zero, hjPoly_zero, evalJetQ_one]
  | succ m =>
    rw [formalIRCoeff_succ_apply, hjPoly_succ, evalJetQ_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1; have hkm : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
    rw [evalJetQ_mul, evalJetQ_C, evalJetQ_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_sum : ∑ i : Fin (2 * k), s i = m + 1 - k := mem_compTuples_iff.mp hs
    simp_rw [fun i ↦ deriv_evalJetQ_hjPoly M₀ Φ (s i)
      (fun y ↦ ih (s i) (by have := compTuples_apply_le hs i; omega) y) x, div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, evalJetQ_prod, ← div_eq_mul_inv,
      show (2 : ℤ) * ((m + 1 : ℕ) : ℤ) - 1 = ((2 * (m + 1) - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    have hM : (∏ i : Fin (2 * k), (M₀.1 : ℝ) ^ (2 * s i)) * (M₀.1 : ℝ) ^ (2 * k) =
        (M₀.1 : ℝ) ^ (2 * (m + 1)) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hs_sum, ← pow_add]; congr 1; omega
    have hU : ((smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * k - 1))⁻¹ *
        (∏ i : Fin (2 * k), ((smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * s i))⁻¹) =
        ((smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * (m + 1) - 1))⁻¹ := by
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hs_sum,
        ← mul_inv, ← pow_add]; congr 2; omega
    rw [← hM, ← hU]; ring

/-- Rational jet formula for `u_n` (`prop:unpoly`, part 1). -/
theorem prop_unpoly_val (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
      fRatFn (M₀.1 : ℝ) n (fun k ↦ iteratedDeriv k (smoothU0 M₀ Φ : ℝ → ℝ) x) := by
  rw [formalIRCoeff_eq_evalJetQ, fRatFn_def, evalJetQ_def, evalJet_def, iteratedDeriv_zero,
    mul_div_assoc]

/-- Rational jet formula for `u_n'` (`prop:unpoly`, `\eqref{ununprime}`, part 2). -/
theorem prop_unpoly_deriv (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    deriv (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
      (M₀.1 : ℝ) ^ (2 * n) * evalJetQ (opD ℚ (2 * (n : ℤ) - 1) (hjPoly n)) (smoothU0 M₀ Φ) x /
        (smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * n) :=
  deriv_evalJetQ_hjPoly M₀ Φ n (formalIRCoeff_eq_evalJetQ M₀ Φ n) x

/-- Full statement of `prop:unpoly`. -/
theorem prop_unpoly (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
        fRatFn (M₀.1 : ℝ) n (fun k ↦ iteratedDeriv k (smoothU0 M₀ Φ : ℝ → ℝ) x) ∧
      deriv (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ (2 * n) *
            evalJetQ (opD ℚ (2 * (n : ℤ) - 1) (hjPoly n)) (smoothU0 M₀ Φ) x /
          (smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * n) :=
  ⟨prop_unpoly_val M₀ Φ n x, prop_unpoly_deriv M₀ Φ n x⟩

private lemma rpow_two_mul_half_sub {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Real.sqrt y ^ ((2 : ℤ) * n - 1) = y ^ ((n : ℝ) - 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast (y ^ (1 / 2 : ℝ)), ← Real.rpow_mul hy.le]
  congr 1; push_cast; ring

/-- Expression of `u_n` via `Q_n(j^n √(2Φ))` (`\eqref{uexpQ}`). -/
theorem formalIRCoeff_eq_sqrt_evalJetQ (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
      (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) * evalJetQ (hjPoly n) (fun t ↦ Real.sqrt (2 * Φ.1 t)) x /
        (2 * Φ.1 x) ^ ((n : ℝ) - 1 / 2) := by
  have hm_pow : (M₀.1 : ℝ) ^ (2 * n) * ((M₀.1 : ℝ)⁻¹) ^ (2 * n) /
        ((M₀.1 : ℝ)⁻¹) ^ ((2 : ℤ) * n - 1) =
      (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) := by
    rw [inv_pow, inv_zpow, ← zpow_natCast (M₀.1 : ℝ) (2 * n),
      mul_inv_cancel₀ (zpow_ne_zero _ (posReal_pos M₀).ne'), one_div, inv_inv]
  rw [formalIRCoeff_eq_evalJetQ,
    show (smoothU0 M₀ Φ : ℝ → ℝ) = fun t ↦ (M₀.1 : ℝ)⁻¹ * Real.sqrt (2 * Φ.1 t) from
      funext fun t ↦ by rw [smoothU0_apply, div_eq_inv_mul],
    evalJetQ_const_mul (isBihomogeneous_hjPoly n) (M₀.1 : ℝ)⁻¹
      (fun t ↦ Real.sqrt (2 * Φ.1 t)) x,
    mul_zpow, rpow_two_mul_half_sub (by positivity [Φ.2.pos x]) n, ← hm_pow]; ring

/-- Expression of `u_n'` via `(D(2n-1) Q_n)(j^{n+1} √(2Φ))` (`\eqref{uprimeexpQ}`). -/
theorem deriv_formalIRCoeff_eq_sqrt_evalJetQ (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ)
    (x : ℝ) :
    deriv (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
      (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) *
          evalJetQ (opD ℚ (2 * (n : ℤ) - 1) (hjPoly n)) (fun t ↦ Real.sqrt (2 * Φ.1 t)) x /
        (2 * Φ.1 x) ^ n := by
  have hm0 := (posReal_pos M₀).ne'
  have hm_pow : (M₀.1 : ℝ) ^ (2 * n) * ((M₀.1 : ℝ)⁻¹) ^ (2 * n + 1) /
        ((M₀.1 : ℝ)⁻¹) ^ (2 * n) =
      (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) := by
    rw [inv_pow, inv_pow, div_inv_eq_mul,
      show ((2 : ℤ) * n - 1 : ℤ) = ((2 * n : ℕ) : ℤ) - 1 by omega,
      zpow_sub₀ hm0, zpow_natCast, zpow_one, pow_succ]; field_simp
  rw [prop_unpoly_deriv,
    show (smoothU0 M₀ Φ : ℝ → ℝ) = fun t ↦ (M₀.1 : ℝ)⁻¹ * Real.sqrt (2 * Φ.1 t) from
      funext fun t ↦ by rw [smoothU0_apply, div_eq_inv_mul],
    evalJetQ_const_mul ((isBihomogeneous_hjPoly n).opD _) (M₀.1 : ℝ)⁻¹
      (fun t ↦ Real.sqrt (2 * Φ.1 t)) x,
    mul_pow, show Real.sqrt (2 * Φ.1 x) ^ (2 * n) = (Real.sqrt (2 * Φ.1 x) ^ 2) ^ n by ring,
    Real.sq_sqrt (by positivity [Φ.2.pos x]), ← hm_pow]; ring

/-- Statement of `prop:uuprimeseries` (`\eqref{uexpQ}`, `\eqref{uprimeexpQ}`) for `u` and `u'`. -/
theorem prop_uuprimeseries (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (((PowerSeries.coeff (2 * n) (formalIRFamily M₀ Φ) : SmoothFun) : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ (2 * n) * evalJetQ (hjPoly n) (smoothU0 M₀ Φ) x /
          (smoothU0 M₀ Φ : ℝ → ℝ) x ^ ((2 : ℤ) * n - 1) ∧
      ((PowerSeries.coeff (2 * n) (formalIRFamily M₀ Φ) : SmoothFun) : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) *
            evalJetQ (hjPoly n) (fun t ↦ Real.sqrt (2 * Φ.1 t)) x /
          (2 * Φ.1 x) ^ ((n : ℝ) - 1 / 2)) ∧
      (((PowerSeries.coeff (2 * n) (seriesDeriv (formalIRFamily M₀ Φ)) : SmoothFun) : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ (2 * n) *
            evalJetQ (opD ℚ (2 * (n : ℤ) - 1) (hjPoly n)) (smoothU0 M₀ Φ) x /
          (smoothU0 M₀ Φ : ℝ → ℝ) x ^ (2 * n) ∧
      ((PowerSeries.coeff (2 * n) (seriesDeriv (formalIRFamily M₀ Φ)) : SmoothFun) : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) *
            evalJetQ (opD ℚ (2 * (n : ℤ) - 1) (hjPoly n)) (fun t ↦ Real.sqrt (2 * Φ.1 t)) x /
          (2 * Φ.1 x) ^ n) := by
  rw [coeff_seriesDeriv, coeff_two_mul_formalIRFamily, smoothDeriv_apply]
  exact ⟨⟨formalIRCoeff_eq_evalJetQ M₀ Φ n x, formalIRCoeff_eq_sqrt_evalJetQ M₀ Φ n x⟩,
    ⟨prop_unpoly_deriv M₀ Φ n x, deriv_formalIRCoeff_eq_sqrt_evalJetQ M₀ Φ n x⟩⟩

/-! ### 4. Scalings, IR series, `prop:subs`, and similarity/RG covariance -/

/-- Homogeneity of `u_n` of degree `1 / 2` under `ξ • Φ` (`lemma:unscalings`). -/
theorem formalIRCoeff_smul_pot (ξ M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff M₀ (ξ • Φ) n : ℝ → ℝ) x =
      Real.sqrt (ξ.1 : ℝ) * (formalIRCoeff M₀ Φ n : ℝ → ℝ) x := by
  rw [prop_unpoly_val, prop_unpoly_val,
    show (smoothU0 M₀ (ξ • Φ) : ℝ → ℝ) =
        fun t ↦ Real.sqrt (ξ.1 : ℝ) * (smoothU0 M₀ Φ : ℝ → ℝ) t from
      funext fun t ↦ by
        rw [smoothU0_apply, posReal_smul_pot_apply, smoothU0_apply,
          show 2 * ((ξ.1 : ℝ) * Φ.1 t) = (ξ.1 : ℝ) * (2 * Φ.1 t) by ring,
          Real.sqrt_mul (posReal_pos ξ).le]; ring]
  simp_rw [fun k ↦
    show iteratedDeriv k (fun t ↦ Real.sqrt (ξ.1 : ℝ) * (smoothU0 M₀ Φ : ℝ → ℝ) t) x =
      Real.sqrt (ξ.1 : ℝ) * 1 ^ k * iteratedDeriv k (smoothU0 M₀ Φ : ℝ → ℝ) x from by
        rw [one_pow, mul_one]; exact iteratedDeriv_const_mul_field _ _]
  rw [fRatFn_bihomogeneous (M₀.1 : ℝ) n (Real.sqrt_pos.mpr (posReal_pos ξ)).ne' 1,
    one_pow, mul_one]

/-- Homogeneity of `u_n` of degree `2n - 1` under `ξ * M₀` (`lemma:unscalings`). -/
theorem formalIRCoeff_smul_mass (ξ M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff (ξ * M₀) Φ n : ℝ → ℝ) x =
      (ξ.1 : ℝ) ^ ((2 : ℤ) * n - 1) * (formalIRCoeff M₀ Φ n : ℝ → ℝ) x := by
  have hpow : (ξ.1 : ℝ) ^ ((2 : ℤ) * n - 1) = (ξ.1 : ℝ) ^ (2 * n) * (ξ.1 : ℝ)⁻¹ := by
    rw [show ((2 : ℤ) * n - 1 : ℤ) = ((2 * n : ℕ) : ℤ) - 1 by omega,
      zpow_sub₀ (posReal_pos ξ).ne', zpow_natCast, zpow_one, div_eq_mul_inv]
  rw [prop_unpoly_val, prop_unpoly_val,
    show (smoothU0 (ξ * M₀) Φ : ℝ → ℝ) = fun t ↦ (ξ.1 : ℝ)⁻¹ * (smoothU0 M₀ Φ : ℝ → ℝ) t from
      funext fun t ↦ by rw [smoothU0_apply, posReal_mul_val, smoothU0_apply]; ring]
  simp_rw [fun k ↦ show iteratedDeriv k (fun t ↦ (ξ.1 : ℝ)⁻¹ * (smoothU0 M₀ Φ : ℝ → ℝ) t) x =
    (ξ.1 : ℝ)⁻¹ * 1 ^ k * iteratedDeriv k (smoothU0 M₀ Φ : ℝ → ℝ) x from by
      rw [one_pow, mul_one]; exact iteratedDeriv_const_mul_field _ _]
  rw [fRatFn_bihomogeneous ((ξ * M₀).1 : ℝ) n (inv_pos.mpr (posReal_pos ξ)).ne' 1,
    one_pow, mul_one, fRatFn_def, fRatFn_def, posReal_mul_val, mul_pow, hpow]; ring

/-- Jet transformation `\eqref{ju0scaling}` of `u₀` under `scalePot ε Φ`. -/
theorem jet_smoothU0_scalePot (ε M₀ : PosReal) (Φ : SmoothPosPotential) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (smoothU0 M₀ (scalePot ε Φ) : ℝ → ℝ) x =
      weightedScaleSeq (ε.1 : ℝ)⁻¹
        (fun j ↦ iteratedDeriv j (smoothU0 M₀ Φ : ℝ → ℝ) (x / (ε.1 : ℝ))) k := by
  rw [show (smoothU0 M₀ (scalePot ε Φ) : ℝ → ℝ) =
        fun t ↦ (smoothU0 M₀ Φ : ℝ → ℝ) ((ε.1 : ℝ)⁻¹ * t) from
      funext fun t ↦ by simp [smoothU0_apply, scalePot_apply, div_eq_inv_mul, mul_comm],
    iteratedDeriv_comp_const_mul ((smoothFun_contDiff (smoothU0 M₀ Φ)).of_le (by simp))
      (ε.1 : ℝ)⁻¹,
    weightedScaleSeq_apply, div_eq_inv_mul]

/-- Behavior of `u_n` under `scalePot ε Φ` (`lemma:unscalings`). -/
theorem formalIRCoeff_scalePot (ε M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff M₀ (scalePot ε Φ) n : ℝ → ℝ) x =
      ((ε.1 : ℝ) ^ (2 * n))⁻¹ * scaleFun (ε.1 : ℝ) (formalIRCoeff M₀ Φ n : ℝ → ℝ) x := by
  have hjet : ∀ k : ℕ, iteratedDeriv k (smoothU0 M₀ (scalePot ε Φ) : ℝ → ℝ) x =
      1 * (ε.1 : ℝ)⁻¹ ^ k *
        iteratedDeriv k (smoothU0 M₀ Φ : ℝ → ℝ) (x / (ε.1 : ℝ)) := fun k ↦ by
    rw [jet_smoothU0_scalePot, weightedScaleSeq_apply, one_mul]
  rw [prop_unpoly_val, scaleFun_apply, prop_unpoly_val]; simp_rw [hjet]
  rw [fRatFn_bihomogeneous (M₀.1 : ℝ) n one_ne_zero (ε.1 : ℝ)⁻¹, one_mul, inv_pow]

/-- Recovery identity `(u_n^{Φ_ε})_{1/ε} = ε^{-2n} u_n^Φ` (`lemma:unscalings`). -/
theorem scaleFun_inv_formalIRCoeff_scalePot (ε M₀ : PosReal) (Φ : SmoothPosPotential)
    (n : ℕ) (x : ℝ) :
    scaleFun (ε.1 : ℝ)⁻¹ (formalIRCoeff M₀ (scalePot ε Φ) n : ℝ → ℝ) x =
      ((ε.1 : ℝ) ^ (2 * n))⁻¹ * (formalIRCoeff M₀ Φ n : ℝ → ℝ) x := by
  rw [scaleFun_apply, formalIRCoeff_scalePot, scaleFun_apply, div_inv_eq_mul,
    mul_div_cancel_right₀ _ (posReal_pos ε).ne']

/-- Full statement of `lemma:unscalings`. -/
theorem lemma_unscalings (ξ ε M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRCoeff M₀ (ξ • Φ) n : ℝ → ℝ) x =
        Real.sqrt (ξ.1 : ℝ) * (formalIRCoeff M₀ Φ n : ℝ → ℝ) x ∧
      (formalIRCoeff (ξ * M₀) Φ n : ℝ → ℝ) x =
        (ξ.1 : ℝ) ^ ((2 : ℤ) * n - 1) * (formalIRCoeff M₀ Φ n : ℝ → ℝ) x ∧
      (formalIRCoeff M₀ (scalePot ε Φ) n : ℝ → ℝ) x =
        ((ε.1 : ℝ) ^ (2 * n))⁻¹ * scaleFun (ε.1 : ℝ) (formalIRCoeff M₀ Φ n : ℝ → ℝ) x ∧
      scaleFun (ε.1 : ℝ)⁻¹ (formalIRCoeff M₀ (scalePot ε Φ) n : ℝ → ℝ) x =
        ((ε.1 : ℝ) ^ (2 * n))⁻¹ * (formalIRCoeff M₀ Φ n : ℝ → ℝ) x :=
  ⟨formalIRCoeff_smul_pot ξ M₀ Φ n x, formalIRCoeff_smul_mass ξ M₀ Φ n x,
    formalIRCoeff_scalePot ε M₀ Φ n x, scaleFun_inv_formalIRCoeff_scalePot ε M₀ Φ n x⟩

/-- The `n`-th term `ε^{2n} (u_n^{Φ_ε})_{1/ε}` of `(u^{Φ_ε})_{1/ε}` (`\eqref{fHIR}`). -/
noncomputable def formalIRHJScaledTerm (ε M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    SmoothFun :=
  ((ε.1 : ℝ) ^ (2 * n)) • scaleSmoothFun ε⁻¹ (formalIRCoeff M₀ (scalePot ε Φ) n)

theorem formalIRHJScaledTerm_def (ε M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    formalIRHJScaledTerm ε M₀ Φ n =
      ((ε.1 : ℝ) ^ (2 * n)) • scaleSmoothFun ε⁻¹ (formalIRCoeff M₀ (scalePot ε Φ) n) := by rfl

@[simp]
theorem formalIRHJScaledTerm_apply (ε M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRHJScaledTerm ε M₀ Φ n : ℝ → ℝ) x =
      (ε.1 : ℝ) ^ (2 * n) *
        scaleFun (ε.1 : ℝ)⁻¹ (formalIRCoeff M₀ (scalePot ε Φ) n : ℝ → ℝ) x := by
  rw [formalIRHJScaledTerm_def, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
    scaleSmoothFun_apply, posReal_inv_val]

/-- Invariance of `(u^{Φ_ε})_{1/ε}` in `ε`: its `n`-th term equals `u_n` for all `ε > 0`. -/
theorem formalIRHJScaledTerm_eq (ε M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    formalIRHJScaledTerm ε M₀ Φ n = formalIRCoeff M₀ Φ n := by
  apply Subtype.ext; ext x
  rw [formalIRHJScaledTerm_apply, scaleFun_inv_formalIRCoeff_scalePot,
    ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (2 * n) (posReal_pos ε).ne'), one_mul]

/-- The `n`-th term of the formal IR Hamilton–Jacobi function `H_IR` (`\eqref{fHIR}`). -/
noncomputable def formalIRHJTerm (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) : SmoothFun :=
  formalIRHJScaledTerm 1 M₀ Φ n

theorem formalIRHJTerm_def (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    formalIRHJTerm M₀ Φ n = formalIRHJScaledTerm 1 M₀ Φ n := by rfl

theorem formalIRHJTerm_eq_formalIRCoeff (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    formalIRHJTerm M₀ Φ n = formalIRCoeff M₀ Φ n := formalIRHJScaledTerm_eq 1 M₀ Φ n

@[simp]
theorem formalIRHJTerm_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIRHJTerm M₀ Φ n : ℝ → ℝ) x = (formalIRCoeff M₀ Φ n : ℝ → ℝ) x := by
  rw [formalIRHJTerm_eq_formalIRCoeff]

/-- The `N`-th partial sum `∑_{n=0}^N (H_IR)_n` of the formal IR Hamilton–Jacobi series. -/
noncomputable def formalIRHJPartialSum (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    SmoothFun := ∑ n ∈ Finset.range (N + 1), formalIRHJTerm M₀ Φ n

theorem formalIRHJPartialSum_def (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    formalIRHJPartialSum M₀ Φ N = ∑ n ∈ Finset.range (N + 1), formalIRHJTerm M₀ Φ n := by rfl

@[simp]
theorem formalIRHJPartialSum_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) (x : ℝ) :
    (formalIRHJPartialSum M₀ Φ N : ℝ → ℝ) x =
      ∑ n ∈ Finset.range (N + 1), (formalIRHJTerm M₀ Φ n : ℝ → ℝ) x := coe_sum_smoothFun _ _ x

/-- The `n`-th term `M₀² (H_IR)_n` of the formal IR effective potential `V_IR` (`\eqref{VIR}`). -/
noncomputable def formalIREffPotTerm (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    SmoothFun := ((M₀.1 : ℝ) ^ 2) • formalIRHJTerm M₀ Φ n

theorem formalIREffPotTerm_def (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) :
    formalIREffPotTerm M₀ Φ n = ((M₀.1 : ℝ) ^ 2) • formalIRHJTerm M₀ Φ n := by rfl

@[simp]
theorem formalIREffPotTerm_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    (formalIREffPotTerm M₀ Φ n : ℝ → ℝ) x =
      (M₀.1 : ℝ) ^ 2 * (formalIRHJTerm M₀ Φ n : ℝ → ℝ) x := by rfl

/-- The `N`-th partial sum `∑_{n=0}^N (V_IR)_n` of the formal IR effective potential. -/
noncomputable def formalIREffPotPartialSum (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    SmoothFun := ∑ n ∈ Finset.range (N + 1), formalIREffPotTerm M₀ Φ n

theorem formalIREffPotPartialSum_def (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    formalIREffPotPartialSum M₀ Φ N =
      ∑ n ∈ Finset.range (N + 1), formalIREffPotTerm M₀ Φ n := by rfl

@[simp]
theorem formalIREffPotPartialSum_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ)
    (x : ℝ) :
    (formalIREffPotPartialSum M₀ Φ N : ℝ → ℝ) x =
      ∑ n ∈ Finset.range (N + 1), (formalIREffPotTerm M₀ Φ n : ℝ → ℝ) x :=
  coe_sum_smoothFun _ _ x

theorem formalIREffPotPartialSum_eq_smul (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    formalIREffPotPartialSum M₀ Φ N = ((M₀.1 : ℝ) ^ 2) • formalIRHJPartialSum M₀ Φ N := by
  rw [formalIREffPotPartialSum_def, formalIRHJPartialSum_def, Finset.smul_sum]; rfl

/-- Substitution theorem `prop:subs`: `(u^{Φ_ε})_{1/ε} = u|_{ε=1}` (`\eqref{fHIRexp0}`,
`\eqref{VIRexp0}`). -/
theorem prop_subs (ε M₀ : PosReal) (Φ : SmoothPosPotential) (n N : ℕ) (x : ℝ) :
    (formalIRHJScaledTerm ε M₀ Φ n = PowerSeries.coeff (2 * n) (formalIRFamily M₀ Φ) ∧
      formalIRHJTerm M₀ Φ n = PowerSeries.coeff (2 * n) (formalIRFamily M₀ Φ) ∧
      (formalIRHJTerm M₀ Φ n : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ (2 * n) * evalJetQ (hjPoly n) (smoothU0 M₀ Φ) x /
          (smoothU0 M₀ Φ : ℝ → ℝ) x ^ ((2 : ℤ) * n - 1) ∧
      (formalIRHJTerm M₀ Φ n : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) *
            evalJetQ (hjPoly n) (fun t ↦ Real.sqrt (2 * Φ.1 t)) x /
          (2 * Φ.1 x) ^ ((n : ℝ) - 1 / 2) ∧
      (formalIREffPotTerm M₀ Φ n : ℝ → ℝ) x =
        (M₀.1 : ℝ) ^ (2 * n + 1) *
            evalJetQ (hjPoly n) (fun t ↦ Real.sqrt (2 * Φ.1 t)) x /
          (2 * Φ.1 x) ^ ((n : ℝ) - 1 / 2)) ∧
      (formalIRHJPartialSum M₀ Φ N =
        ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff (2 * k) (formalIRFamily M₀ Φ) ∧
      formalIREffPotPartialSum M₀ Φ N =
        ∑ k ∈ Finset.range (N + 1), PowerSeries.coeff (2 * k) (formalEffPotFamily M₀ Φ)) := by
  have hm_pow : (M₀.1 : ℝ) ^ 2 * (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) = (M₀.1 : ℝ) ^ (2 * n + 1) := by
    rw [← zpow_natCast (M₀.1 : ℝ) 2, ← zpow_add₀ (posReal_pos M₀).ne',
      show ((2 : ℕ) : ℤ) + (2 * (n : ℤ) - 1) = ((2 * n + 1 : ℕ) : ℤ) by omega, zpow_natCast]
  refine ⟨⟨by rw [formalIRHJScaledTerm_eq, coeff_two_mul_formalIRFamily],
    by rw [formalIRHJTerm_eq_formalIRCoeff, coeff_two_mul_formalIRFamily],
    by rw [formalIRHJTerm_apply, formalIRCoeff_eq_evalJetQ],
    by rw [formalIRHJTerm_apply, formalIRCoeff_eq_sqrt_evalJetQ],
    by rw [formalIREffPotTerm_apply, formalIRHJTerm_apply, formalIRCoeff_eq_sqrt_evalJetQ,
      ← hm_pow]; ring⟩,
    Finset.sum_congr rfl fun k _ ↦ by
      rw [formalIRHJTerm_eq_formalIRCoeff, coeff_two_mul_formalIRFamily],
    Finset.sum_congr rfl fun k _ ↦ by
      rw [formalIREffPotTerm_def, coeff_formalEffPotFamily, coeff_two_mul_formalIRFamily,
        formalIRHJTerm_eq_formalIRCoeff, Algebra.smul_def]⟩

/-- Canonical embedding of a global smooth function `f ∈ C^∞(ℝ)` into `SmoothCurve` on `Set.univ`.
-/
noncomputable def smoothFunCurve (f : SmoothFun) : SmoothCurve :=
  SmoothCurve.ofContDiffOn
    ((isNondegInterval_def Set.univ).mpr ⟨Set.ordConnected_univ, Set.nontrivial_univ⟩)
    (f : ℝ → ℝ) (smoothFun_contDiff f).contDiffOn

theorem smoothFunCurve_def (f : SmoothFun) : smoothFunCurve f = SmoothCurve.ofContDiffOn
    ((isNondegInterval_def Set.univ).mpr ⟨Set.ordConnected_univ, Set.nontrivial_univ⟩)
    (f : ℝ → ℝ) (smoothFun_contDiff f).contDiffOn := by rfl

@[simp]
theorem smoothFunCurve_interval (f : SmoothFun) : (smoothFunCurve f).interval = Set.univ := by
  rw [smoothFunCurve_def, SmoothCurve.ofContDiffOn_interval]

@[simp]
theorem smoothFunCurve_apply (f : SmoothFun) (x : ℝ) : smoothFunCurve f x = (f : ℝ → ℝ) x := by
  rw [smoothFunCurve_def]; exact SmoothCurve.ofContDiffOn_apply _ _ _ (Set.mem_univ x)

private lemma hjScaleAction_smoothFunCurve_interval (g : CosmoSimilarityGroup) (f : SmoothFun) :
    (hjScaleAction g (smoothFunCurve f)).interval = Set.univ := by
  rw [hjScaleAction_interval, smoothFunCurve_interval]
  exact Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨x / Real.sqrt (g.1.1 : ℝ), trivial,
    mul_div_cancel₀ x (Real.sqrt_pos.mpr (posReal_pos g.1)).ne'⟩⟩

private lemma hjRenScaleAction_smoothFunCurve_interval (ε : PosReal) (f : SmoothFun) :
    (hjRenScaleAction ε (smoothFunCurve f)).interval = Set.univ := by
  rw [hjRenScaleAction_interval, smoothFunCurve_interval]
  exact Set.ext fun x ↦ ⟨fun _ ↦ trivial,
    fun _ ↦ ⟨x / (ε.1 : ℝ), trivial, mul_div_cancel₀ x (posReal_pos ε).ne'⟩⟩

private lemma formalIRCoeff_rhoPar_apply (g : CosmoSimilarityGroup) (p : CosmoPar)
    (n : ℕ) (x : ℝ) :
    (formalIRCoeff (rhoPar g p).1 (rhoPar g p).2 n : ℝ → ℝ) x =
      (g.2.1 : ℝ)⁻¹ * scaleFun (Real.sqrt (g.1.1 : ℝ)) (formalIRCoeff p.1 p.2 n : ℝ → ℝ) x := by
  let c : PosReal := mkPosReal ((g.1.1 : ℝ) / (g.2.1 : ℝ) ^ 2)
    (div_pos (posReal_pos g.1) (sq_pos_of_pos (posReal_pos g.2)))
  have hsqrt_g1 := Real.sqrt_pos.mpr (posReal_pos g.1)
  have hfac : Real.sqrt (c.1 : ℝ) * (Real.sqrt (g.1.1 : ℝ) ^ (2 * n))⁻¹ *
      Real.sqrt (g.1.1 : ℝ) ^ ((2 : ℤ) * n - 1) = (g.2.1 : ℝ)⁻¹ := by
    dsimp only [c]; rw [mkPosReal_val]
    rw [Real.sqrt_div (posReal_pos g.1).le, Real.sqrt_sq (posReal_pos g.2).le,
      show ((2 : ℤ) * n - 1 : ℤ) = ((2 * n : ℕ) : ℤ) - 1 by omega,
      zpow_sub₀ hsqrt_g1.ne', zpow_natCast, zpow_one]
    have hpow_ne := pow_ne_zero (2 * n) hsqrt_g1.ne'
    field_simp [hsqrt_g1.ne', (posReal_pos g.2).ne']
  rw [rhoPar_fst, show (rhoPar g p).2 = c • scalePot (posRealSqrt g.1) p.2 from Subtype.ext <|
      funext fun y ↦ by
        rw [rhoPar_snd_apply, posReal_smul_pot_apply, scalePot_apply, posRealSqrt_val]
        dsimp only [c]; rw [mkPosReal_val],
    formalIRCoeff_smul_pot, formalIRCoeff_scalePot, scaleFun_apply, formalIRCoeff_smul_mass,
    scaleFun_apply, posRealSqrt_val, ← hfac]; ring

private lemma formalIRCoeff_rhoRenPar_apply (ε : PosReal) (p : CosmoPar) (n : ℕ) (x : ℝ) :
    (formalIRCoeff (rhoRenPar ε p).1 (rhoRenPar ε p).2 n : ℝ → ℝ) x =
      (ε.1 : ℝ)⁻¹ * scaleFun (ε.1 : ℝ) (formalIRCoeff p.1 p.2 n : ℝ → ℝ) x := by
  rw [rhoRenPar_eq, formalIRCoeff_scalePot, scaleFun_apply, formalIRCoeff_smul_mass,
    scaleFun_apply, show ((2 : ℤ) * n - 1 : ℤ) = ((2 * n : ℕ) : ℤ) - 1 by omega,
    zpow_sub₀ (posReal_pos ε).ne', zpow_natCast, zpow_one]
  have hpow_ne := pow_ne_zero (2 * n) (posReal_pos ε).ne'; field_simp

/-- Covariance of `H_IR` partial sums under the universal similarity action `rhoPar`. -/
theorem formalIRHJPartialSum_rhoPar (g : CosmoSimilarityGroup) (p : CosmoPar) (N : ℕ) (x : ℝ) :
    (formalIRHJPartialSum (rhoPar g p).1 (rhoPar g p).2 N : ℝ → ℝ) x = (g.2.1 : ℝ)⁻¹ *
      scaleFun (Real.sqrt (g.1.1 : ℝ)) (formalIRHJPartialSum p.1 p.2 N : ℝ → ℝ) x := by
  simp only [formalIRHJPartialSum_apply, formalIRHJTerm_apply, formalIRCoeff_rhoPar_apply,
    scaleFun_apply, Finset.mul_sum]

/-- Covariance of `V_IR` partial sums under `rhoPar`. -/
theorem formalIREffPotPartialSum_rhoPar (g : CosmoSimilarityGroup) (p : CosmoPar)
    (N : ℕ) (x : ℝ) :
    (formalIREffPotPartialSum (rhoPar g p).1 (rhoPar g p).2 N : ℝ → ℝ) x =
      ((g.1.1 : ℝ) / (g.2.1 : ℝ)) *
        scaleFun (Real.sqrt (g.1.1 : ℝ)) (formalIREffPotPartialSum p.1 p.2 N : ℝ → ℝ) x := by
  rw [formalIREffPotPartialSum_eq_smul, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
    formalIRHJPartialSum_rhoPar, formalIREffPotPartialSum_eq_smul]
  simp only [Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul, scaleFun_apply, rhoPar_fst,
    posReal_mul_val, posRealSqrt_val, mul_pow, Real.sq_sqrt (posReal_pos g.1).le]; ring

/-- Similarity and RG covariance corollary (`cor:IRsim`, `single.tex:2602–2618`) for partial sums
in both `scaleFun` and `hjScaleAction` / `hjRenScaleAction` forms. -/
theorem cor_IRsim (g : CosmoSimilarityGroup) (ε : PosReal) (p : CosmoPar) (N : ℕ) :
    (smoothFunCurve (formalIRHJPartialSum (rhoPar g p).1 (rhoPar g p).2 N) =
        hjScaleAction g (smoothFunCurve (formalIRHJPartialSum p.1 p.2 N))) ∧
      (∀ x : ℝ, (formalIREffPotPartialSum (rhoPar g p).1 (rhoPar g p).2 N : ℝ → ℝ) x =
        (g.1.1 : ℝ) *
          hjScaleAction g (smoothFunCurve (formalIREffPotPartialSum p.1 p.2 N)) x) ∧
      (smoothFunCurve (formalIRHJPartialSum (rhoRenPar ε p).1 (rhoRenPar ε p).2 N) =
        hjRenScaleAction ε (smoothFunCurve (formalIRHJPartialSum p.1 p.2 N))) ∧
      (∀ x : ℝ, (formalIREffPotPartialSum (rhoRenPar ε p).1 (rhoRenPar ε p).2 N : ℝ → ℝ) x =
        (ε.1 : ℝ) ^ 2 *
          hjRenScaleAction ε (smoothFunCurve (formalIREffPotPartialSum p.1 p.2 N)) x) := by
  have hren_hj : ∀ x : ℝ, (formalIRHJPartialSum (rhoRenPar ε p).1 (rhoRenPar ε p).2 N : ℝ → ℝ) x =
      (ε.1 : ℝ)⁻¹ * scaleFun (ε.1 : ℝ) (formalIRHJPartialSum p.1 p.2 N : ℝ → ℝ) x := fun x ↦ by
    simp only [formalIRHJPartialSum_apply, formalIRHJTerm_apply, formalIRCoeff_rhoRenPar_apply,
      scaleFun_apply, Finset.mul_sum]
  have hint1 : ∀ f x, x ∈ (hjScaleAction g (smoothFunCurve f)).interval := fun f _ ↦ by
    rw [hjScaleAction_smoothFunCurve_interval]; trivial
  have hint2 : ∀ f x, x ∈ (hjRenScaleAction ε (smoothFunCurve f)).interval := fun f _ ↦ by
    rw [hjRenScaleAction_smoothFunCurve_interval]; trivial
  refine ⟨SmoothCurve.ext (by rw [smoothFunCurve_interval, hjScaleAction_smoothFunCurve_interval])
      (funext fun x ↦ by rw [smoothFunCurve_apply, formalIRHJPartialSum_rhoPar, scaleFun_apply,
        hjScaleAction_apply g _ (hint1 _ x), smoothFunCurve_apply]),
    fun x ↦ by rw [formalIREffPotPartialSum_rhoPar, scaleFun_apply,
      hjScaleAction_apply g _ (hint1 _ x), smoothFunCurve_apply]; ring,
    SmoothCurve.ext (by rw [smoothFunCurve_interval, hjRenScaleAction_smoothFunCurve_interval])
      (funext fun x ↦ by rw [smoothFunCurve_apply, hren_hj x, scaleFun_apply,
        hjRenScaleAction_apply ε _ (hint2 _ x), smoothFunCurve_apply]),
    fun x ↦ by
      rw [formalIREffPotPartialSum_eq_smul, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
        hren_hj x, scaleFun_apply, hjRenScaleAction_apply ε _ (hint2 _ x), smoothFunCurve_apply,
        formalIREffPotPartialSum_eq_smul, Subalgebra.coe_smul, Pi.smul_apply, smul_eq_mul,
        rhoRenPar_eq, posReal_mul_val]; ring⟩

/-! ### 5. `Φ`-jet expansion (`prop:ExpPhi`, `cor:IRexpansions`) and `N`-th order IR orbits -/

/-- Expansion of `u_n` and `(V_eff)_{2n}` in `Φ`-jets via `v_n` and `S_n` (`prop:ExpPhi`,
`\eqref{uexpQPhi}`). -/
theorem prop_ExpPhi (M₀ : PosReal) (Φ : SmoothPosPotential) (n : ℕ) (x : ℝ) :
    ((formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
        hjThreshold (M₀.1 : ℝ) Φ.1 x * (M₀.1 : ℝ) ^ (2 * n) *
          vRatFn n (fun k ↦ iteratedDeriv k Φ.1 x)) ∧
      ((formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
        hjThreshold (M₀.1 : ℝ) Φ.1 x * (M₀.1 : ℝ) ^ (2 * n) *
          (evalJetQ (ratJetPoly n) Φ.1 x / Φ.1 x ^ (2 * n))) ∧
      (((PowerSeries.coeff (2 * n) (formalEffPotFamily M₀ Φ) : SmoothFun) : ℝ → ℝ) x =
        leadingEffPotential (M₀.1 : ℝ) Φ.1 x * (M₀.1 : ℝ) ^ (2 * n) *
          vRatFn n (fun k ↦ iteratedDeriv k Φ.1 x)) := by
  have hcor : ∀ k : ℕ, iteratedDeriv k (fun t ↦ Real.sqrt (2 * Φ.1 t)) x =
      Real.sqrt (2 * Φ.1 x) * gRatComp k (fun j ↦ iteratedDeriv j Φ.1 x) := fun k ↦ by
    rw [← gRatFn_apply k _ ⟨k, Nat.lt_succ_self k⟩]
    exact cor_jsqrt k Φ.2.contDiff Φ.2.pos x le_rfl
  have hsqrt_ne : Real.sqrt (2 * Φ.1 x) ≠ 0 := (Real.sqrt_pos.mpr (by positivity [Φ.2.pos x])).ne'
  have hQ_eval : evalJetQ (hjPoly n) (fun t ↦ Real.sqrt (2 * Φ.1 t)) x =
      Real.sqrt (2 * Φ.1 x) ^ (2 * n) * vRatFn n (fun k ↦ iteratedDeriv k Φ.1 x) := by
    rw [evalJetQ_def, evalJet_def]; simp_rw [hcor]
    rw [eval_bihomogeneous_const (isBihomogeneous_hjPoly n),
      vRatFn_eq_eval_hjPoly_gRat n (by rw [iteratedDeriv_zero]; exact Φ.2.ne_zero x)]
  have hpow_m : (M₀.1 : ℝ) ^ ((2 : ℤ) * n - 1) = (M₀.1 : ℝ)⁻¹ * (M₀.1 : ℝ) ^ (2 * n) := by
    rw [show ((2 : ℤ) * n - 1 : ℤ) = ((2 * n : ℕ) : ℤ) - 1 by omega,
      zpow_sub₀ (posReal_pos M₀).ne', zpow_natCast, zpow_one, div_eq_inv_mul]
  have hpow_s : Real.sqrt (2 * Φ.1 x) ^ (2 * n) =
      Real.sqrt (2 * Φ.1 x) * Real.sqrt (2 * Φ.1 x) ^ ((2 : ℤ) * n - 1) := by
    rw [← zpow_natCast (Real.sqrt (2 * Φ.1 x)) (2 * n), ← zpow_one_add₀ hsqrt_ne]; congr 1; omega
  have h1 : (formalIRCoeff M₀ Φ n : ℝ → ℝ) x =
      hjThreshold (M₀.1 : ℝ) Φ.1 x * (M₀.1 : ℝ) ^ (2 * n) *
        vRatFn n (fun k ↦ iteratedDeriv k Φ.1 x) := by
    rw [formalIRCoeff_eq_sqrt_evalJetQ, hQ_eval, hpow_s,
      ← rpow_two_mul_half_sub (by positivity [Φ.2.pos x]) n, hjThreshold_def, hpow_m]
    have hz : Real.sqrt (2 * Φ.1 x) ^ ((2 : ℤ) * n - 1) ≠ 0 := zpow_ne_zero _ hsqrt_ne
    field_simp
  refine ⟨h1, by rw [h1, vRatFn_def, evalJetQ_def, evalJet_def, iteratedDeriv_zero], ?_⟩
  rw [coeff_formalEffPotFamily, coeff_two_mul_formalIRFamily, Subalgebra.coe_mul, Pi.mul_apply,
    ContDiff.coe_algebraMap_smoothSubalgebra_apply, h1,
    leadingEffPotential_eq_mul_hjThreshold (posReal_pos M₀).ne']; ring

/-- Formal IR Hamilton–Jacobi and effective potential expansions (`cor:IRexpansions`,
`\eqref{fHIRexp}`, `\eqref{VIRexp}`). -/
theorem cor_IRexpansions (M₀ : PosReal) (Φ : SmoothPosPotential) (n N : ℕ) (x : ℝ) :
    ((formalIRHJTerm M₀ Φ n : ℝ → ℝ) x =
        hjThreshold (M₀.1 : ℝ) Φ.1 x * (M₀.1 : ℝ) ^ (2 * n) *
          vRatFn n (fun k ↦ iteratedDeriv k Φ.1 x)) ∧
      ((formalIREffPotTerm M₀ Φ n : ℝ → ℝ) x =
        leadingEffPotential (M₀.1 : ℝ) Φ.1 x * (M₀.1 : ℝ) ^ (2 * n) *
          vRatFn n (fun k ↦ iteratedDeriv k Φ.1 x)) ∧
      ((formalIRHJPartialSum M₀ Φ N : ℝ → ℝ) x = hjThreshold (M₀.1 : ℝ) Φ.1 x *
        ∑ k ∈ Finset.range (N + 1),
          (M₀.1 : ℝ) ^ (2 * k) * vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x)) ∧
      ((formalIREffPotPartialSum M₀ Φ N : ℝ → ℝ) x = leadingEffPotential (M₀.1 : ℝ) Φ.1 x *
        ∑ k ∈ Finset.range (N + 1), (M₀.1 : ℝ) ^ (2 * k) *
          vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x)) := by
  have h1 : ∀ k : ℕ, (formalIRHJTerm M₀ Φ k : ℝ → ℝ) x =
      hjThreshold (M₀.1 : ℝ) Φ.1 x * (M₀.1 : ℝ) ^ (2 * k) *
        vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x) :=
    fun k ↦ by rw [formalIRHJTerm_apply]; exact (prop_ExpPhi M₀ Φ k x).1
  have h2 : ∀ k : ℕ, (formalIREffPotTerm M₀ Φ k : ℝ → ℝ) x =
      leadingEffPotential (M₀.1 : ℝ) Φ.1 x * (M₀.1 : ℝ) ^ (2 * k) *
        vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x) := fun k ↦ by
    rw [formalIREffPotTerm_apply, h1 k, leadingEffPotential_eq_mul_hjThreshold (posReal_pos M₀).ne']
    ring
  refine ⟨h1 n, h2 n, ?_, ?_⟩
  · rw [formalIRHJPartialSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [h1 k, mul_assoc]
  · rw [formalIREffPotPartialSum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [h2 k, mul_assoc]

/-- The `N`-th order IR Hamilton–Jacobi function `H_IR^{(N)} ∈ C^∞(ℝ)`. -/
noncomputable def irHJApprox (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) : SmoothFun :=
  formalIRHJPartialSum M₀ Φ N

theorem irHJApprox_def (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    irHJApprox M₀ Φ N = formalIRHJPartialSum M₀ Φ N := by rfl

@[simp]
theorem irHJApprox_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) (x : ℝ) :
    (irHJApprox M₀ Φ N : ℝ → ℝ) x = hjThreshold (M₀.1 : ℝ) Φ.1 x *
      ∑ k ∈ Finset.range (N + 1),
        (M₀.1 : ℝ) ^ (2 * k) * vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x) :=
  (cor_IRexpansions M₀ Φ 0 N x).2.2.1

/-- The `N`-th order IR effective potential `V_IR^{(N)} ∈ C^∞(ℝ)`. -/
noncomputable def irEffPotApprox (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) : SmoothFun :=
  formalIREffPotPartialSum M₀ Φ N

theorem irEffPotApprox_def (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    irEffPotApprox M₀ Φ N = formalIREffPotPartialSum M₀ Φ N := by rfl

@[simp]
theorem irEffPotApprox_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) (x : ℝ) :
    (irEffPotApprox M₀ Φ N : ℝ → ℝ) x = leadingEffPotential (M₀.1 : ℝ) Φ.1 x *
      ∑ k ∈ Finset.range (N + 1),
        (M₀.1 : ℝ) ^ (2 * k) * vRatFn k (fun j ↦ iteratedDeriv j Φ.1 x) :=
  (cor_IRexpansions M₀ Φ 0 N x).2.2.2

theorem irEffPotApprox_eq_mul_irHJApprox (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    irEffPotApprox M₀ Φ N = algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) * irHJApprox M₀ Φ N := by
  rw [irEffPotApprox_def, irHJApprox_def, formalIREffPotPartialSum_eq_smul, Algebra.smul_def]

/-- The `N`-th order IR speed function `v_IR^{(N)} = -(V_IR^{(N)})' = -M₀² (H_IR^{(N)})'`. -/
noncomputable def irSpeedApprox (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) : SmoothFun :=
  -smoothDeriv (irEffPotApprox M₀ Φ N)

theorem irSpeedApprox_def (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    irSpeedApprox M₀ Φ N = -smoothDeriv (irEffPotApprox M₀ Φ N) := by rfl

@[simp]
theorem irSpeedApprox_apply (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) (x : ℝ) :
    (irSpeedApprox M₀ Φ N : ℝ → ℝ) x = -deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ) x := by
  rw [irSpeedApprox_def, Subalgebra.coe_neg, Pi.neg_apply, smoothDeriv_apply]

theorem irSpeedApprox_eq_neg_mul_smoothDeriv (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    irSpeedApprox M₀ Φ N =
      -(algebraMap ℝ SmoothFun ((M₀.1 : ℝ) ^ 2) * smoothDeriv (irHJApprox M₀ Φ N)) := by
  rw [irSpeedApprox_def, irEffPotApprox_eq_mul_irHJApprox, smoothDeriv_mul,
    smoothDeriv_algebraMap, mul_zero, add_zero]

theorem irSpeedApprox_eq_neg_mul_deriv_irHJApprox (M₀ : PosReal) (Φ : SmoothPosPotential)
    (N : ℕ) (x : ℝ) :
    (irSpeedApprox M₀ Φ N : ℝ → ℝ) x =
      -(M₀.1 : ℝ) ^ 2 * deriv (irHJApprox M₀ Φ N : ℝ → ℝ) x := by
  rw [irSpeedApprox_eq_neg_mul_smoothDeriv, Subalgebra.coe_neg, Pi.neg_apply, Subalgebra.coe_mul,
    Pi.mul_apply, ContDiff.coe_algebraMap_smoothSubalgebra_apply, smoothDeriv_apply]; ring

/-- The `N`-th order approximate IR flow orbit `O_IR^{(N)} = graph(v_IR^{(N)}) ⊂ ℝ²`. -/
def irApproxOrbit (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | p.2 = (irSpeedApprox M₀ Φ N : ℝ → ℝ) p.1 }

theorem irApproxOrbit_def (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) :
    irApproxOrbit M₀ Φ N = { p : ℝ × ℝ | p.2 = (irSpeedApprox M₀ Φ N : ℝ → ℝ) p.1 } := by rfl

@[simp]
theorem mem_irApproxOrbit_iff (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) (p : ℝ × ℝ) :
    p ∈ irApproxOrbit M₀ Φ N ↔ p.2 = (irSpeedApprox M₀ Φ N : ℝ → ℝ) p.1 := Iff.rfl

/-- An approximate IR cosmological curve `φ_IR^{(N)} : I → ℝ` satisfying the gradient flow ODE
`\eqref{speedN}`: `φ'(t) = v_IR^{(N)}(φ(t)) = -(V_IR^{(N)})'(φ(t))`. -/
def IsIRApproxCosmoCurve (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ)
    (I : Set ℝ) (φ : ℝ → ℝ) : Prop :=
  IsNondegInterval I ∧ ContDiffOn ℝ ∞ φ I ∧
    ∀ t ∈ I, derivWithin φ I t = (irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t)

theorem isIRApproxCosmoCurve_def (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ)
    (I : Set ℝ) (φ : ℝ → ℝ) :
    IsIRApproxCosmoCurve M₀ Φ N I φ ↔ IsNondegInterval I ∧ ContDiffOn ℝ ∞ φ I ∧
      ∀ t ∈ I, derivWithin φ I t = (irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t) := Iff.rfl

theorem isIRApproxCosmoCurve_iff_gradFlow (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ)
    (I : Set ℝ) (φ : ℝ → ℝ) :
    IsIRApproxCosmoCurve M₀ Φ N I φ ↔ IsNondegInterval I ∧ ContDiffOn ℝ ∞ φ I ∧
      ∀ t ∈ I, derivWithin φ I t = -deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ) (φ t) := by
  simp_rw [isIRApproxCosmoCurve_def, irSpeedApprox_apply]

/-- The `N`-th order approximate IR time integral
`t_IR^{(N)}(x) = C - ∫_{x₀}^x dy / (V_IR^{(N)})'(y)`. -/
noncomputable def irApproxTime (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ)
    (C x₀ x : ℝ) : ℝ :=
  C - ∫ y in x₀..x, (deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ) y)⁻¹

theorem irApproxTime_def (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) (C x₀ x : ℝ) :
    irApproxTime M₀ Φ N C x₀ x =
      C - ∫ y in x₀..x, (deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ) y)⁻¹ := by rfl

/-- Fundamental theorem of calculus for `irApproxTime` away from critical points of
`V_IR^{(N)}`. -/
theorem hasDerivAt_irApproxTime (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ) (C x₀ x : ℝ)
    (hne : ∀ y ∈ [[x₀, x]], deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ) y ≠ 0) :
    HasDerivAt (irApproxTime M₀ Φ N C x₀) ((irSpeedApprox M₀ Φ N : ℝ → ℝ) x)⁻¹ x := by
  have hc : Continuous (deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ)) := by
    rw [← coe_smoothDeriv]; exact (smoothFun_contDiff _).continuous
  have hftc := intervalIntegral.integral_hasDerivAt_right
    (hc.continuousOn.inv₀ hne).intervalIntegrable
    hc.measurable.inv.stronglyMeasurable.stronglyMeasurableAtFilter
    (hc.continuousAt.inv₀ (hne x Set.right_mem_uIcc))
  rw [show irApproxTime M₀ Φ N C x₀ = fun u ↦ C - ∫ y in x₀..u,
    (deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ) y)⁻¹ from funext (irApproxTime_def M₀ Φ N C x₀)]
  convert (hasDerivAt_const x C).sub hftc using 1
  rw [zero_sub, irSpeedApprox_apply, inv_neg, Pi.inv_apply]

/-- Any smooth curve `φ : I → ℝ` inverting `t_IR^{(N)}` on a noncritical interval solves the
gradient flow equation `\eqref{speedN}`. -/
theorem isIRApproxCosmoCurve_of_irApproxTime_inv (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ)
    (C x₀ : ℝ) {I J : Set ℝ} {φ : ℝ → ℝ} (hI : IsNondegInterval I) (hJ : Convex ℝ J)
    (hx₀ : x₀ ∈ J) (hφ_smooth : ContDiffOn ℝ ∞ φ I) (hmap : Set.MapsTo φ I J)
    (hne : ∀ y ∈ J, deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ) y ≠ 0)
    (hinv : ∀ t ∈ I, irApproxTime M₀ Φ N C x₀ (φ t) = t) :
    IsIRApproxCosmoCurve M₀ Φ N I φ := by
  refine ⟨hI, hφ_smooth, fun t ht ↦ ?_⟩
  have hdt := hasDerivAt_irApproxTime M₀ Φ N C x₀ (φ t) fun y hy ↦
    hne y (hJ.ordConnected.uIcc_subset hx₀ (hmap ht) hy)
  have hcomp : HasDerivWithinAt (fun s ↦ irApproxTime M₀ Φ N C x₀ (φ s))
      (((irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t))⁻¹ * derivWithin φ I t) I t :=
    hdt.comp_hasDerivWithinAt t (hφ_smooth.differentiableOn (by simp) t ht).hasDerivWithinAt
  have heq1 : ((irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t))⁻¹ * derivWithin φ I t = 1 := by
    rw [← hcomp.derivWithin (hI.uniqueDiffOn t ht), ((hasDerivAt_id t).hasDerivWithinAt.congr
      (fun s hs ↦ hinv s hs) (hinv t ht)).derivWithin (hI.uniqueDiffOn t ht)]
  have hsp_ne : (irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t) ≠ 0 := by
    rw [irSpeedApprox_apply]; exact neg_ne_zero.mpr (hne (φ t) (hmap ht))
  calc derivWithin φ I t = (irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t) *
        (((irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t))⁻¹ * derivWithin φ I t) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsp_ne, one_mul]
    _ = (irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t) := by rw [heq1, mul_one]

/-- Conversely, any solution `φ : I → ℝ` of `IsIRApproxCosmoCurve` with `φ(t₀) = x₀` inverts
`irApproxTime` (`\eqref{tHJ}` / `single.tex:3021`). -/
theorem irApproxTime_eq_of_isIRApproxCosmoCurve (M₀ : PosReal) (Φ : SmoothPosPotential) (N : ℕ)
    {I J : Set ℝ} {φ : ℝ → ℝ} (hφ : IsIRApproxCosmoCurve M₀ Φ N I φ) (hJ : Convex ℝ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hmap : Set.MapsTo φ I J)
    (hne : ∀ y ∈ J, deriv (irEffPotApprox M₀ Φ N : ℝ → ℝ) y ≠ 0) :
    ∀ t ∈ I, irApproxTime M₀ Φ N t₀ (φ t₀) (φ t) = t := by
  have hdiff : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ irApproxTime M₀ Φ N t₀ (φ t₀) (φ s) - s)
      (((irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t))⁻¹ * derivWithin φ I t - 1) I t := fun t ht ↦
    ((hasDerivAt_irApproxTime M₀ Φ N t₀ (φ t₀) (φ t) fun y hy ↦
      hne y (hJ.ordConnected.uIcc_subset (hmap ht₀) (hmap ht) hy)).comp_hasDerivWithinAt t
      (hφ.2.1.differentiableOn (by simp) t ht).hasDerivWithinAt).sub
      (hasDerivAt_id t).hasDerivWithinAt
  have hfderiv_zero : ∀ t ∈ I,
      fderivWithin ℝ (fun s ↦ irApproxTime M₀ Φ N t₀ (φ t₀) (φ s) - s) I t = 0 := fun t ht ↦ by
    have hsp_ne : (irSpeedApprox M₀ Φ N : ℝ → ℝ) (φ t) ≠ 0 := by
      rw [irSpeedApprox_apply]; exact neg_ne_zero.mpr (hne (φ t) (hmap ht))
    apply ContinuousLinearMap.ext_ring; rw [fderivWithin_derivWithin,
      (hdiff t ht).derivWithin (hφ.1.uniqueDiffOn t ht), hφ.2.2 t ht,
      inv_mul_cancel₀ hsp_ne, sub_self]; simp
  intro t ht
  have heq := hφ.1.convex.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hdiff s hs).differentiableWithinAt) hfderiv_zero ht₀ ht
  have h0 : irApproxTime M₀ Φ N t₀ (φ t₀) (φ t₀) - t₀ = 0 := by
    rw [irApproxTime_def, intervalIntegral.integral_same, sub_zero, sub_self]
  linarith

end Papers.arxiv_2211_10610
