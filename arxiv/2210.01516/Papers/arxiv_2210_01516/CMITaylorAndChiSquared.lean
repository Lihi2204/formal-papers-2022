module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v1),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2210_01516.CMIProjection
public import Papers.arxiv_2210_01516.CovarianceOrdering
public import Papers.arxiv_2210_01516.Preliminaries
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# CMI Taylor Expansion, Hessian-Covariance Matrix Equality, and Chi-Squared Quadratic Forms

Formalizes, under standard Lean axioms, three results used in Theorem 6 of `arXiv:2210.01516v1`:
1. CMI gradient `cmiGrad`, Hessian `cmiHessian`, Fréchet derivatives on `posOrthant`, exact
   second-order Taylor integral `\eqref{expandCMI}`, and ball remainder bounds.
2. Lemma 9: `H * (crCovMatrix p - cpCovMatrix p) = 0`, equality,
   idempotency, and trace `(|𝒳| - 1) * (|𝒴| - 1) * |𝒵|`.
3. Singular Gaussian quadratic-form $\chi^2$ law (`\eqref{equation_cmi_bootstrap_distribution}`).

## Source correspondence

In `arXiv.tex` (`arXiv:2210.01516v1`):
* Section 4, Theorem 6 proof (lines 348–385, `\eqref{eq_bootstrap_cmi_distribution_d}`,
  `\eqref{eq_bootstrap_cmi_distribution_h}`, `\eqref{expandCMI}`,
  `\eqref{equation_cmi_bootstrap_distribution}`).
* Appendix, Lemma 9 (`\label{matrix_equality}`, lines 803–858, `\eqref{eq_matrix_M_form_cr}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2210_01516

/-! ### 1. Positive Orthant, CMI Gradient, Hessian, and Taylor Remainder -/

section CMICalculus

variable {𝒳 𝒴 𝒵 : Type*}

private lemma sum_triple_z [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (f : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    (∑ w : 𝒳 × 𝒴 × 𝒵, f w) = ∑ z : 𝒵, ∑ u : 𝒳 × 𝒴, f (u.1, u.2, z) := by
  rw [Fintype.sum_equiv ⟨fun w ↦ (w.2.2, (w.1, w.2.1)), fun p ↦ (p.2.1, p.2.2, p.1),
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩ f (fun p ↦ f (p.2.1, p.2.2, p.1))
    fun ⟨_, _, _⟩ ↦ rfl, Fintype.sum_prod_type]

private lemma sum_triple_zyx [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (f : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    (∑ w : 𝒳 × 𝒴 × 𝒵, f w) = ∑ z : 𝒵, ∑ y : 𝒴, ∑ x : 𝒳, f (x, y, z) := by
  rw [sum_triple_z]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_prod_type, sum_comm]

private lemma sum_triple_xz [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (f : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    (∑ w : 𝒳 × 𝒴 × 𝒵, f w) = ∑ xz : 𝒳 × 𝒵, ∑ y : 𝒴, f (xz.1, y, xz.2) := by
  rw [Fintype.sum_equiv ⟨fun w ↦ ((w.1, w.2.2), w.2.1), fun p ↦ (p.1.1, p.2, p.1.2),
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩ f (fun p ↦ f (p.1.1, p.2, p.1.2))
    fun ⟨_, _, _⟩ ↦ rfl, Fintype.sum_prod_type]

private lemma sum_triple_yz [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] (f : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    (∑ w : 𝒳 × 𝒴 × 𝒵, f w) = ∑ yz : 𝒴 × 𝒵, ∑ x : 𝒳, f (x, yz.1, yz.2) := by
  rw [Fintype.sum_equiv ⟨fun w ↦ ((w.2.1, w.2.2), w.1), fun p ↦ (p.2, p.1.1, p.1.2),
    fun ⟨_, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩ f (fun p ↦ f (p.2, p.1.1, p.1.2))
    fun ⟨_, _, _⟩ ↦ rfl, Fintype.sum_prod_type]

/-- Strictly positive orthant `{q | ∀ w, 0 < q w}` in `EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)`. -/
def posOrthant : Set (EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) := {q | ∀ w, 0 < q w}

/-- Definitional unfolding of `posOrthant`. -/
theorem posOrthant_def :
    (posOrthant : Set (EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵))) = {q | ∀ w, 0 < q w} := by rfl

/-- Membership characterization for `posOrthant`. -/
@[simp, grind =]
theorem mem_posOrthant_iff {q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)} :
    q ∈ posOrthant ↔ ∀ w, 0 < q w := by rfl

/-- `posOrthant` is open in `EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)`. -/
theorem isOpen_posOrthant [Finite 𝒳] [Finite 𝒴] [Finite 𝒵] :
    IsOpen (posOrthant (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵)) := by
  rw [show (posOrthant : Set (EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵))) =
    ⋂ w : 𝒳 × 𝒴 × 𝒵, (fun q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ q w) ⁻¹' Set.Ioi 0 from by
      ext q; simp [posOrthant]]
  exact isOpen_iInter_of_finite fun w ↦ isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ w)

/-- `posOrthant` is convex in `EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)`. -/
theorem convex_posOrthant :
    Convex ℝ (posOrthant (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵)) := by
  intro x hx y hy a b ha hb hab w
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hy w
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx w)) (mul_nonneg hb (hy w).le)

/-- Under full support `∀ w, 0 < p w`, `ciProjectionVec p` belongs to `posOrthant`. -/
theorem ciProjectionVec_mem_posOrthant [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) : ciProjectionVec p ∈ posOrthant := fun ⟨x, y, z⟩ ↦ by
  rw [ciProjectionVec_apply]
  exact mul_pos (mul_pos (condProbXGivenZ_pos hp x z) (condProbYGivenZ_pos hp y z))
    (marginalZ_pos hp z)

/-- Under full support `∀ w, 0 < p w`, `jointProbVec p` belongs to `posOrthant`. -/
theorem jointProbVec_mem_posOrthant {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) :
    jointProbVec p ∈ posOrthant := fun ⟨x, y, z⟩ ↦ by
  rw [jointProbVec_apply]; exact jointProb_pos hp x y z

private lemma sum_xy_posOrthant [Fintype 𝒳] [Fintype 𝒴] {q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)}
    (hq : q ∈ posOrthant) (x : 𝒳) (y : 𝒴) (z : 𝒵) : 0 < ∑ u : 𝒳 × 𝒴, q (u.1, u.2, z) :=
  Finset.sum_pos (fun u _ ↦ hq (u.1, u.2, z)) ⟨(x, y), Finset.mem_univ _⟩

private lemma sum_y_posOrthant [Fintype 𝒴] {q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)}
    (hq : q ∈ posOrthant) (x : 𝒳) (y₀ : 𝒴) (z : 𝒵) : 0 < ∑ y : 𝒴, q (x, y, z) :=
  Finset.sum_pos (fun y _ ↦ hq (x, y, z)) ⟨y₀, Finset.mem_univ _⟩

private lemma sum_x_posOrthant [Fintype 𝒳] {q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)}
    (hq : q ∈ posOrthant) (x₀ : 𝒳) (y : 𝒴) (z : 𝒵) : 0 < ∑ x : 𝒳, q (x, y, z) :=
  Finset.sum_pos (fun x _ ↦ hq (x, y, z)) ⟨x₀, Finset.mem_univ _⟩

/-- Gradient vector $D_{\mathrm{CMI}}(q)$ (`\eqref{eq_bootstrap_cmi_distribution_d}`). -/
def cmiGrad [Fintype 𝒳] [Fintype 𝒴] (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) :
    EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
  WithLp.toLp 2 fun w ↦ Real.log (q w * (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) /
    ((∑ y : 𝒴, q (w.1, y, w.2.2)) * (∑ x : 𝒳, q (x, w.2.1, w.2.2))))

/-- Definitional unfolding of `cmiGrad`. -/
theorem cmiGrad_def [Fintype 𝒳] [Fintype 𝒴] (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) :
    cmiGrad q = WithLp.toLp 2 fun w ↦ Real.log (q w * (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) /
      ((∑ y : 𝒴, q (w.1, y, w.2.2)) * (∑ x : 𝒳, q (x, w.2.1, w.2.2)))) := by rfl

/-- Coordinatewise evaluation of `cmiGrad`. -/
@[simp, grind =]
theorem cmiGrad_apply [Fintype 𝒳] [Fintype 𝒴] (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵))
    (w : 𝒳 × 𝒴 × 𝒵) :
    cmiGrad q w = Real.log (q w * (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) /
      ((∑ y : 𝒴, q (w.1, y, w.2.2)) * (∑ x : 𝒳, q (x, w.2.1, w.2.2)))) := by rfl

private lemma sum_xy_ciProjectionVec [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) (z : 𝒵) :
    (∑ u : 𝒳 × 𝒴, ciProjectionVec p (u.1, u.2, z)) = marginalZ p z := by
  simp_rw [Fintype.sum_prod_type, ciProjectionVec_apply]
  by_cases hz : marginalZ p z = 0
  · simp [hz]
  · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_condProbYGivenZ_of_ne_zero hz, sum_condProbXGivenZ_of_ne_zero hz, one_mul]

private lemma sum_y_ciProjectionVec [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (x : 𝒳) (z : 𝒵) : (∑ y : 𝒴, ciProjectionVec p (x, y, z)) = marginalXZ p x z := by
  simp_rw [ciProjectionVec_apply]
  by_cases hz : marginalZ p z = 0
  · simp [hz, le_antisymm ((marginalXZ_le_marginalZ p x z).trans_eq hz) (marginalXZ_nonneg p x z)]
  · simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_condProbYGivenZ_of_ne_zero hz, one_mul, condProbXGivenZ_mul_marginalZ]

private lemma sum_x_ciProjectionVec [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (y : 𝒴) (z : 𝒵) : (∑ x : 𝒳, ciProjectionVec p (x, y, z)) = marginalYZ p y z := by
  simp_rw [ciProjectionVec_apply]
  by_cases hz : marginalZ p z = 0
  · simp [hz, le_antisymm ((marginalYZ_le_marginalZ p y z).trans_eq hz) (marginalYZ_nonneg p y z)]
  · simp_rw [← Finset.sum_mul, sum_condProbXGivenZ_of_ne_zero hz, one_mul,
      condProbYGivenZ_mul_marginalZ]

/-- At any conditional-independence projection `ciProjectionVec p`, the CMI gradient vanishes. -/
@[simp]
theorem cmiGrad_ciProjectionVec [Fintype 𝒳] [Fintype 𝒴] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    cmiGrad (ciProjectionVec p) = 0 := by
  ext ⟨x, y, z⟩
  rw [cmiGrad_apply, PiLp.zero_apply, sum_xy_ciProjectionVec, sum_y_ciProjectionVec,
    sum_x_ciProjectionVec]
  by_cases hxyz : ciProjectionVec p (x, y, z) = 0
  · rw [hxyz, zero_mul, zero_div, Real.log_zero]
  · have hz : marginalZ p z ≠ 0 := fun h ↦ hxyz (by simp [ciProjectionVec_apply, h])
    have heq : ciProjectionVec p (x, y, z) * marginalZ p z =
        marginalXZ p x z * marginalYZ p y z := by
      rw [ciProjectionVec_apply, condProbXGivenZ_def, condProbYGivenZ_def]; field_simp [hz]
    rw [heq, div_self (by rw [← heq]; exact mul_ne_zero hxyz hz), Real.log_one]

/-- Hessian matrix $H_{\mathrm{CMI}}(q)$ (`\eqref{eq_bootstrap_cmi_distribution_h}`). -/
def cmiHessian [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) : Matrix (𝒳 × 𝒴 × 𝒵) (𝒳 × 𝒴 × 𝒵) ℝ :=
  Matrix.of fun a b ↦ (if a = b then (q a)⁻¹ else 0) -
    (if a.1 = b.1 ∧ a.2.2 = b.2.2 then (∑ y : 𝒴, q (a.1, y, a.2.2))⁻¹ else 0) -
    (if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then (∑ x : 𝒳, q (x, a.2.1, a.2.2))⁻¹ else 0) +
    (if a.2.2 = b.2.2 then (∑ u : 𝒳 × 𝒴, q (u.1, u.2, a.2.2))⁻¹ else 0)

/-- Definitional unfolding of `cmiHessian`. -/
theorem cmiHessian_def [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) :
    cmiHessian q = Matrix.of fun a b ↦ (if a = b then (q a)⁻¹ else 0) -
      (if a.1 = b.1 ∧ a.2.2 = b.2.2 then (∑ y : 𝒴, q (a.1, y, a.2.2))⁻¹ else 0) -
      (if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then (∑ x : 𝒳, q (x, a.2.1, a.2.2))⁻¹ else 0) +
      (if a.2.2 = b.2.2 then (∑ u : 𝒳 × 𝒴, q (u.1, u.2, a.2.2))⁻¹ else 0) := by rfl

/-- Entrywise evaluation of `cmiHessian`. -/
@[simp, grind =]
theorem cmiHessian_apply [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) (a b : 𝒳 × 𝒴 × 𝒵) :
    cmiHessian q a b = (if a = b then (q a)⁻¹ else 0) -
      (if a.1 = b.1 ∧ a.2.2 = b.2.2 then (∑ y : 𝒴, q (a.1, y, a.2.2))⁻¹ else 0) -
      (if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then (∑ x : 𝒳, q (x, a.2.1, a.2.2))⁻¹ else 0) +
      (if a.2.2 = b.2.2 then (∑ u : 𝒳 × 𝒴, q (u.1, u.2, a.2.2))⁻¹ else 0) := by rfl

/-- `cmiHessian q` is symmetric for every `q`. -/
theorem isSymm_cmiHessian [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴]
    [DecidableEq 𝒵] (q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) : (cmiHessian q).IsSymm := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  rw [Matrix.transpose_apply, cmiHessian_apply, cmiHessian_apply]
  rcases eq_or_ne z z' with rfl | hz
  · rcases eq_or_ne x x' with rfl | hx <;> rcases eq_or_ne y y' with rfl | hy <;>
      simp [*, Ne.symm]
  · simp [hz, hz.symm]

private lemma continuousOn_ite_inv
    (P : Prop) [Decidable P] (f : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) → ℝ)
    (hc : Continuous f) (hp : ∀ q ∈ posOrthant, f q ≠ 0) :
    ContinuousOn (fun q ↦ if P then (f q)⁻¹ else 0) posOrthant := by
  by_cases h : P <;> simp only [h, ↓reduceIte]
  exacts [hc.continuousOn.inv₀ hp, continuousOn_const]

/-- `cmiHessian` is continuous on `posOrthant`. -/
theorem continuousOn_cmiHessian [Fintype 𝒳] [Fintype 𝒴]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵] :
    ContinuousOn (cmiHessian (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵)) posOrthant := by
  refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun b ↦ ?_
  simp_rw [cmiHessian_apply]
  refine (((continuousOn_ite_inv _ _ (PiLp.continuous_apply 2 _ a)
    fun q hq ↦ (hq a).ne').sub
    (continuousOn_ite_inv _ _
      (continuous_finsetSum _ fun y _ ↦ PiLp.continuous_apply 2 _ (a.1, y, a.2.2))
      fun q hq ↦ (sum_y_posOrthant hq a.1 a.2.1 a.2.2).ne')).sub
    (continuousOn_ite_inv _ _
      (continuous_finsetSum _ fun x _ ↦ PiLp.continuous_apply 2 _ (x, a.2.1, a.2.2))
      fun q hq ↦ (sum_x_posOrthant hq a.1 a.2.1 a.2.2).ne')).add
    (continuousOn_ite_inv _ _
      (continuous_finsetSum _ fun u _ ↦ PiLp.continuous_apply 2 _ (u.1, u.2, a.2.2))
      fun q hq ↦ (sum_xy_posOrthant hq a.1 a.2.1 a.2.2).ne')

private lemma log_cmiRatio_eq [Fintype 𝒳] [Fintype 𝒴] {q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)}
    (hq : q ∈ posOrthant) (x : 𝒳) (y : 𝒴) (z : 𝒵) :
    Real.log (q (x, y, z) * (∑ u : 𝒳 × 𝒴, q (u.1, u.2, z)) /
      ((∑ y' : 𝒴, q (x, y', z)) * (∑ x' : 𝒳, q (x', y, z)))) =
    Real.log (q (x, y, z)) + Real.log (∑ u : 𝒳 × 𝒴, q (u.1, u.2, z)) -
      Real.log (∑ y' : 𝒴, q (x, y', z)) - Real.log (∑ x' : 𝒳, q (x', y, z)) := by
  rw [Real.log_div (mul_ne_zero (hq (x, y, z)).ne' (sum_xy_posOrthant hq x y z).ne')
    (mul_ne_zero (sum_y_posOrthant hq x y z).ne' (sum_x_posOrthant hq x y z).ne'),
    Real.log_mul (hq (x, y, z)).ne' (sum_xy_posOrthant hq x y z).ne',
    Real.log_mul (sum_y_posOrthant hq x y z).ne' (sum_x_posOrthant hq x y z).ne']
  ring

/-- On `posOrthant`, `cmiFunctional q` splits into the four marginal entropy-like sums. -/
theorem cmiFunctional_eq_sum_x_log_x [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ posOrthant) :
    cmiFunctional q =
      (∑ w : 𝒳 × 𝒴 × 𝒵, q w * Real.log (q w)) +
        (∑ z : 𝒵, (∑ u : 𝒳 × 𝒴, q (u.1, u.2, z)) * Real.log (∑ u : 𝒳 × 𝒴, q (u.1, u.2, z))) -
        (∑ xz : 𝒳 × 𝒵, (∑ y : 𝒴, q (xz.1, y, xz.2)) * Real.log (∑ y : 𝒴, q (xz.1, y, xz.2))) -
        (∑ yz : 𝒴 × 𝒵, (∑ x : 𝒳, q (x, yz.1, yz.2)) * Real.log (∑ x : 𝒳, q (x, yz.1, yz.2))) := by
  rw [cmiFunctional_def]
  simp_rw [show ∀ w : 𝒳 × 𝒴 × 𝒵,
      q w * Real.log (q w * (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) /
        ((∑ y : 𝒴, q (w.1, y, w.2.2)) * (∑ x : 𝒳, q (x, w.2.1, w.2.2)))) =
      q w * Real.log (q w) + q w * Real.log (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) -
        q w * Real.log (∑ y : 𝒴, q (w.1, y, w.2.2)) -
        q w * Real.log (∑ x : 𝒳, q (x, w.2.1, w.2.2))
    from fun ⟨x, y, z⟩ ↦ by rw [log_cmiRatio_eq hq]; ring,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      rw [sum_triple_z]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [← Finset.sum_mul]
    · rw [sum_triple_xz]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [← Finset.sum_mul]
  · rw [sum_triple_yz]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; rw [← Finset.sum_mul]

private lemma hasFDerivAt_sum_mul_log {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] (L : ι → E →L[ℝ] ℝ) {q : E} (hpos : ∀ i, 0 < L i q) :
    HasFDerivAt (fun x ↦ ∑ i : ι, L i x * Real.log (L i x))
      (∑ i : ι, (Real.log (L i q) + 1) • L i) q :=
  HasFDerivAt.fun_sum fun i _ ↦
    (Real.hasDerivAt_mul_log (hpos i).ne').comp_hasFDerivAt q (L i).hasFDerivAt

private lemma hasFDerivAt_log_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {q : E} (hpos : 0 < L q) :
    HasFDerivAt (fun x ↦ Real.log (L x)) ((L q)⁻¹ • L) q := by
  simpa only [Function.comp_def] using
    (Real.hasDerivAt_log hpos.ne').comp_hasFDerivAt q L.hasFDerivAt

/-- On `posOrthant`, `cmiFunctional` has Fréchet derivative `innerSL ℝ (cmiGrad q)`. -/
theorem hasFDerivAt_cmiFunctional [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    {q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ posOrthant) :
    HasFDerivAt cmiFunctional (innerSL ℝ (cmiGrad q)) q := by
  by_cases hne : Nonempty 𝒳 ∧ Nonempty 𝒴
  · rcases hne with ⟨⟨x₀⟩, ⟨y₀⟩⟩
    let c : 𝒳 × 𝒴 × 𝒵 → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) →L[ℝ] ℝ := EuclideanSpace.proj
    let L₂ : 𝒵 → _ →L[ℝ] ℝ := fun z ↦ ∑ u : 𝒳 × 𝒴, c (u.1, u.2, z)
    let L₃ : 𝒳 × 𝒵 → _ →L[ℝ] ℝ := fun xz ↦ ∑ y : 𝒴, c (xz.1, y, xz.2)
    let L₄ : 𝒴 × 𝒵 → _ →L[ℝ] ℝ := fun yz ↦ ∑ x : 𝒳, c (x, yz.1, yz.2)
    let F : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) → ℝ := fun x ↦
      (∑ w, c w x * Real.log (c w x)) + (∑ z, L₂ z x * Real.log (L₂ z x)) -
        (∑ xz, L₃ xz x * Real.log (L₃ xz x)) - (∑ yz, L₄ yz x * Real.log (L₄ yz x))
    have hlogsum : HasFDerivAt F
        (((∑ w, (Real.log (c w q) + 1) • c w) + (∑ z, (Real.log (L₂ z q) + 1) • L₂ z)) -
          (∑ xz, (Real.log (L₃ xz q) + 1) • L₃ xz) - (∑ yz, (Real.log (L₄ yz q) + 1) • L₄ yz))
        q :=
      (((hasFDerivAt_sum_mul_log c hq).fun_add
        (hasFDerivAt_sum_mul_log L₂ fun z ↦ by
          simpa [L₂, c] using sum_xy_posOrthant hq x₀ y₀ z)).fun_sub
        (hasFDerivAt_sum_mul_log L₃ fun xz ↦ by
          simpa [L₃, c] using sum_y_posOrthant hq xz.1 y₀ xz.2)).fun_sub
        (hasFDerivAt_sum_mul_log L₄ fun yz ↦ by
          simpa [L₄, c] using sum_x_posOrthant hq x₀ yz.1 yz.2)
    have hev : cmiFunctional =ᶠ[𝓝 q] F := by
      filter_upwards [isOpen_posOrthant.mem_nhds hq] with q' hq'
      simpa [F, L₂, L₃, L₄, c] using cmiFunctional_eq_sum_x_log_x hq'
    convert hlogsum.congr_of_eventuallyEq hev using 1
    ext v
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      FunLike.coe_sub, FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.sub_apply,
      Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L₂, L₃, L₄, c, PiLp.proj_apply]
    rw [show (∑ z : 𝒵, (Real.log (∑ u : 𝒳 × 𝒴, q (u.1, u.2, z)) + 1) *
          ∑ u : 𝒳 × 𝒴, v (u.1, u.2, z)) =
        ∑ w : 𝒳 × 𝒴 × 𝒵, (Real.log (∑ u : 𝒳 × 𝒴, q (u.1, u.2, w.2.2)) + 1) * v w from by
        rw [sum_triple_z]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
      show (∑ xz : 𝒳 × 𝒵, (Real.log (∑ y : 𝒴, q (xz.1, y, xz.2)) + 1) *
          ∑ y : 𝒴, v (xz.1, y, xz.2)) =
        ∑ w : 𝒳 × 𝒴 × 𝒵, (Real.log (∑ y : 𝒴, q (w.1, y, w.2.2)) + 1) * v w from by
        rw [sum_triple_xz]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
      show (∑ yz : 𝒴 × 𝒵, (Real.log (∑ x : 𝒳, q (x, yz.1, yz.2)) + 1) *
          ∑ x : 𝒳, v (x, yz.1, yz.2)) =
        ∑ w : 𝒳 × 𝒴 × 𝒵, (Real.log (∑ x : 𝒳, q (x, w.2.1, w.2.2)) + 1) * v w from by
        rw [sum_triple_yz]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ⟨x, y, z⟩ _ ↦ by rw [cmiGrad_apply, log_cmiRatio_eq hq]; ring
  · have hemp : IsEmpty (𝒳 × 𝒴 × 𝒵) := ⟨fun ⟨x, y, _⟩ ↦ hne ⟨⟨x⟩, ⟨y⟩⟩⟩
    rw [show (cmiFunctional (𝒳 := 𝒳) (𝒴 := 𝒴) (𝒵 := 𝒵)) = fun _ ↦ 0 from by
        ext q'; rw [cmiFunctional_def]; exact Finset.sum_eq_zero fun w _ ↦ (hemp.false w).elim,
      show cmiGrad q = 0 from by ext w; exact (hemp.false w).elim, map_zero]
    exact hasFDerivAt_const 0 q

/-- On `posOrthant`, `cmiGrad` has Fréchet derivative
`Matrix.toEuclideanCLM (𝕜 := ℝ) (cmiHessian q)`. -/
theorem hasFDerivAt_cmiGrad [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    {q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)} (hq : q ∈ posOrthant) :
    HasFDerivAt cmiGrad (Matrix.toEuclideanCLM (𝕜 := ℝ) (cmiHessian q)) q := by
  by_cases hne : Nonempty 𝒳 ∧ Nonempty 𝒴
  · rcases hne with ⟨⟨x₀⟩, ⟨y₀⟩⟩
    let c : 𝒳 × 𝒴 × 𝒵 → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) →L[ℝ] ℝ := EuclideanSpace.proj
    let L₂ : 𝒵 → _ →L[ℝ] ℝ := fun z ↦ ∑ u : 𝒳 × 𝒴, c (u.1, u.2, z)
    let L₃ : 𝒳 × 𝒵 → _ →L[ℝ] ℝ := fun xz ↦ ∑ y : 𝒴, c (xz.1, y, xz.2)
    let L₄ : 𝒴 × 𝒵 → _ →L[ℝ] ℝ := fun yz ↦ ∑ x : 𝒳, c (x, yz.1, yz.2)
    let D : 𝒳 × 𝒴 × 𝒵 → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) →L[ℝ] ℝ := fun w ↦
      (c w q)⁻¹ • c w + (L₂ w.2.2 q)⁻¹ • L₂ w.2.2 -
        (L₃ (w.1, w.2.2) q)⁻¹ • L₃ (w.1, w.2.2) - (L₄ (w.2.1, w.2.2) q)⁻¹ • L₄ (w.2.1, w.2.2)
    have hcomp : ∀ w : 𝒳 × 𝒴 × 𝒵, HasFDerivAt (fun q' ↦ Real.log (c w q') +
        Real.log (L₂ w.2.2 q') - Real.log (L₃ (w.1, w.2.2) q') -
        Real.log (L₄ (w.2.1, w.2.2) q')) (D w) q := fun ⟨x, y, z⟩ ↦
      (((hasFDerivAt_log_clm (c (x, y, z)) (hq (x, y, z))).fun_add
        (hasFDerivAt_log_clm (L₂ z) (by simpa [L₂, c] using sum_xy_posOrthant hq x₀ y₀ z))).fun_sub
        (hasFDerivAt_log_clm (L₃ (x, z))
          (by simpa [L₃, c] using sum_y_posOrthant hq x y₀ z))).fun_sub
        (hasFDerivAt_log_clm (L₄ (y, z)) (by simpa [L₄, c] using sum_x_posOrthant hq x₀ y z))
    let E₀ := (EuclideanSpace.equiv (𝒳 × 𝒴 × 𝒵) ℝ).symm
    let G : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) :=
      E₀ ∘ fun q' w ↦ Real.log (c w q') + Real.log (L₂ w.2.2 q') -
        Real.log (L₃ (w.1, w.2.2) q') - Real.log (L₄ (w.2.1, w.2.2) q')
    have hgrad : HasFDerivAt G
        ((E₀ : ((𝒳 × 𝒴 × 𝒵) → ℝ) →L[ℝ] EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)).comp
          (ContinuousLinearMap.pi D)) q :=
      (E₀ : ((𝒳 × 𝒴 × 𝒵) → ℝ) →L[ℝ] EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)).hasFDerivAt.comp q
        (hasFDerivAt_pi.2 hcomp)
    have hev : cmiGrad =ᶠ[𝓝 q] G := by
      filter_upwards [isOpen_posOrthant.mem_nhds hq] with q' hq'
      ext ⟨x, y, z⟩; rw [cmiGrad_apply, log_cmiRatio_eq hq']
      change _ = Real.log (c (x, y, z) q') + Real.log (L₂ z q') -
        Real.log (L₃ (x, z) q') - Real.log (L₄ (y, z) q')
      simp only [L₂, L₃, L₄, c, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply]
    convert hgrad.congr_of_eventuallyEq hev using 1
    ext v ⟨x, y, z⟩; rw [Matrix.toEuclideanCLM_apply_apply]
    simp_rw [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply]
    change ∑ b : 𝒳 × 𝒴 × 𝒵, cmiHessian q (x, y, z) b * v b = D (x, y, z) v
    simp only [D, L₂, L₃, L₄, c, _root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply]
    simp_rw [cmiHessian_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [show (∑ b : 𝒳 × 𝒴 × 𝒵, (if (x, y, z) = b then (q (x, y, z))⁻¹ else 0) * v b) =
        (q (x, y, z))⁻¹ * v (x, y, z) from by simp [ite_mul],
      show (∑ b : 𝒳 × 𝒴 × 𝒵,
          (if x = b.1 ∧ z = b.2.2 then (∑ y' : 𝒴, q (x, y', z))⁻¹ else 0) * v b) =
        (∑ y' : 𝒴, q (x, y', z))⁻¹ * ∑ y' : 𝒴, v (x, y', z) from by
        rw [sum_triple_xz, Fintype.sum_prod_type]; simp [ite_mul, ite_and, Finset.mul_sum],
      show (∑ b : 𝒳 × 𝒴 × 𝒵,
          (if y = b.2.1 ∧ z = b.2.2 then (∑ x' : 𝒳, q (x', y, z))⁻¹ else 0) * v b) =
        (∑ x' : 𝒳, q (x', y, z))⁻¹ * ∑ x' : 𝒳, v (x', y, z) from by
        rw [sum_triple_yz, Fintype.sum_prod_type]; simp [ite_mul, ite_and, Finset.mul_sum],
      show (∑ b : 𝒳 × 𝒴 × 𝒵, (if z = b.2.2 then (∑ u : 𝒳 × 𝒴, q (u.1, u.2, z))⁻¹ else 0) * v b) =
        (∑ u : 𝒳 × 𝒴, q (u.1, u.2, z))⁻¹ * ∑ u : 𝒳 × 𝒴, v (u.1, u.2, z) from by
        rw [sum_triple_z, Finset.sum_eq_single z
          (fun z' _ hz' ↦ Finset.sum_eq_zero fun u _ ↦ by simp [hz'.symm])
          (fun h ↦ absurd (Finset.mem_univ z) h)]
        simp [Finset.mul_sum]]
    ring
  · have hemp : IsEmpty (𝒳 × 𝒴 × 𝒵) := ⟨fun ⟨x, y, _⟩ ↦ hne ⟨⟨x⟩, ⟨y⟩⟩⟩
    rw [show cmiGrad = fun _ ↦ 0 from by ext _ w; exact (hemp.false w).elim,
      show Matrix.toEuclideanCLM (𝕜 := ℝ) (cmiHessian q) = 0 from by
        ext _ w; exact (hemp.false w).elim]
    exact hasFDerivAt_const 0 q

private lemma intervalIntegrable_cmiHessian_quad [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵] {p₀ h : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p₀ + t • h ∈ posOrthant) :
    IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * ⟪h, (cmiHessian (p₀ + t • h)).toEuclideanLin h⟫) volume 0 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (cmiHessian (p₀ + t • h)).toEuclideanLin h)
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    simpa [Function.comp_def, Matrix.toEuclideanCLM_apply] using
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)) h).continuous.comp_continuousOn
        (Matrix.continuous_toEuclideanCLM.comp_continuousOn
          (continuousOn_cmiHessian.comp (by fun_prop) fun t ht ↦ hseg t ht))
  exact ((continuousOn_const.sub continuousOn_id).mul
    (continuousOn_const.inner hcont)).intervalIntegrable

/-- Exact second-order Taylor integral identity for `cmiFunctional` (`\eqref{expandCMI}`). -/
theorem cmiFunctional_secondOrder_integral [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    {p₀ p₁ : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p₀ + t • (p₁ - p₀) ∈ posOrthant) :
    cmiFunctional p₁ - cmiFunctional p₀ - ⟪cmiGrad p₀, p₁ - p₀⟫ =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        ⟪p₁ - p₀, (cmiHessian (p₀ + t • (p₁ - p₀))).toEuclideanLin (p₁ - p₀)⟫ := by
  let h := p₁ - p₀; let γ : ℝ → EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) := fun t ↦ p₀ + t • h
  let G : ℝ → ℝ := fun t ↦ cmiFunctional (γ t) + (1 - t) * ⟪cmiGrad (γ t), h⟫
  have hγ : ∀ t : ℝ, HasDerivAt γ h t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const h).const_add p₀
  have hG : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G ((1 - t) * ⟪h, (cmiHessian (γ t)).toEuclideanLin h⟫) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hf := (hasFDerivAt_cmiFunctional (hseg t ht)).comp_hasDerivAt t (hγ t)
    have hg := (hasFDerivAt_cmiGrad (hseg t ht)).comp_hasDerivAt t (hγ t)
    have hinner : HasDerivAt (fun s ↦ ⟪cmiGrad (γ s), h⟫)
        ⟪(cmiHessian (γ t)).toEuclideanLin h, h⟫ t := by
      simpa [Matrix.toEuclideanCLM_apply] using HasDerivAt.inner ℝ hg (hasDerivAt_const t h)
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hsum := hf.fun_add (hlin.fun_mul hinner)
    change HasDerivAt G _ t at hsum; convert hsum using 1
    rw [innerSL_apply_apply, real_inner_comm h ((cmiHessian (γ t)).toEuclideanLin h)]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (intervalIntegrable_cmiHessian_quad hseg)
  have hG1 : G 1 = cmiFunctional p₁ := by simp [G, γ, h]
  have hG0 : G 0 = cmiFunctional p₀ + ⟪cmiGrad p₀, h⟫ := by simp [G, γ]
  linarith

/-- Uniform second-order Taylor quadratic-form bound on balls in `posOrthant`. -/
theorem abs_two_mul_cmiFunctional_sub_quadForm_le [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    {q₀ p₀ p₁ : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)} {r ε : ℝ}
    (hball : Metric.ball q₀ r ⊆ posOrthant)
    (hhess : ∀ q ∈ Metric.ball q₀ r,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cmiHessian q - cmiHessian q₀)‖ ≤ ε)
    (hp₀ : p₀ ∈ Metric.ball q₀ r) (hp₁ : p₁ ∈ Metric.ball q₀ r)
    (hf₀ : cmiFunctional p₀ = 0) (hg₀ : cmiGrad p₀ = 0) :
    |2 * cmiFunctional p₁ - ⟪p₁ - p₀, (cmiHessian q₀).toEuclideanLin (p₁ - p₀)⟫| ≤
      ε * ‖p₁ - p₀‖ ^ 2 := by
  let h := p₁ - p₀
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, p₀ + t • h ∈ Metric.ball q₀ r := fun t ht ↦ by
    have hcomb : p₀ + t • h = (1 - t) • p₀ + t • p₁ := by
      simp only [h, sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]; exact convex_ball q₀ r hp₀ hp₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, p₀ + t • h ∈ posOrthant := fun t ht ↦ hball (hγ_ball t ht)
  have htay := cmiFunctional_secondOrder_integral hseg
  rw [hf₀, hg₀, inner_zero_left, sub_zero, sub_zero] at htay
  change cmiFunctional p₁ =
    ∫ t in (0 : ℝ)..1, (1 - t) * ⟪h, (cmiHessian (p₀ + t • h)).toEuclideanLin h⟫ at htay
  have hint_half : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  have hdiff_eq : 2 * cmiFunctional p₁ - ⟪h, (cmiHessian q₀).toEuclideanLin h⟫ =
      2 * ∫ t in (0 : ℝ)..1,
        (1 - t) * ⟪h, (cmiHessian (p₀ + t • h) - cmiHessian q₀).toEuclideanLin h⟫ := by
    have hsub := intervalIntegral.integral_sub (intervalIntegrable_cmiHessian_quad hseg)
      (Continuous.intervalIntegrable
        (by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * ⟪h, (cmiHessian q₀).toEuclideanLin h⟫)
        0 1)
    have hcongr : (∫ t in (0 : ℝ)..1, ((1 - t) * ⟪h, (cmiHessian (p₀ + t • h)).toEuclideanLin h⟫ -
          (1 - t) * ⟪h, (cmiHessian q₀).toEuclideanLin h⟫)) =
        ∫ t in (0 : ℝ)..1,
          (1 - t) * ⟪h, (cmiHessian (p₀ + t • h) - cmiHessian q₀).toEuclideanLin h⟫ :=
      intervalIntegral.integral_congr fun t _ ↦ by
        have hsub_lin : (cmiHessian (p₀ + t • h) - cmiHessian q₀).toEuclideanLin h =
            (cmiHessian (p₀ + t • h)).toEuclideanLin h - (cmiHessian q₀).toEuclideanLin h := by
          rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
            map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)), _root_.sub_apply,
            Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
        rw [hsub_lin, inner_sub_right, mul_sub]
    rw [htay, ← hcongr, hsub, intervalIntegral.integral_mul_const, hint_half]; ring
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) * ⟪h, (cmiHessian (p₀ + t • h) - cmiHessian q₀).toEuclideanLin h⟫‖ ≤
        (1 - t) * (ε * ‖h‖ ^ 2) := fun t ht ↦ by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hop : ‖(cmiHessian (p₀ + t • h) - cmiHessian q₀).toEuclideanLin h‖ ≤ ε * ‖h‖ := by
      let Δ := cmiHessian (p₀ + t • h) - cmiHessian q₀
      rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) Δ).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (hhess _ (hγ_ball t ⟨ht.1.le, ht.2⟩)) (norm_nonneg h))
    rw [norm_mul, Real.norm_of_nonneg h1t, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left hop (norm_nonneg h)).trans_eq (by ring))) h1t
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (Filter.Eventually.of_forall hbound)
    (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)
  have hg_val : (∫ t in (0 : ℝ)..1, (1 - t) * (ε * ‖h‖ ^ 2)) = (1 / 2) * (ε * ‖h‖ ^ 2) := by
    rw [intervalIntegral.integral_mul_const, hint_half]
  change |2 * cmiFunctional p₁ - ⟪h, (cmiHessian q₀).toEuclideanLin h⟫| ≤ ε * ‖h‖ ^ 2
  rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |∫ t in (0 : ℝ)..1,
          (1 - t) * ⟪h, (cmiHessian (p₀ + t • h) - cmiHessian q₀).toEuclideanLin h⟫|
    _ ≤ 2 * ((1 / 2) * (ε * ‖h‖ ^ 2)) := by
        gcongr; simpa [Real.norm_eq_abs, hg_val] using hnorm_le
    _ = ε * ‖h‖ ^ 2 := by ring

/-- Around any `q₀ ∈ posOrthant`, there is a ball in `posOrthant` with Hessian drift `≤ ε`. -/
theorem exists_ball_subset_posOrthant_cmiHessian_le [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    {q₀ : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵)} (hq₀ : q₀ ∈ posOrthant) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball q₀ δ ⊆ posOrthant ∧
      ∀ q ∈ Metric.ball q₀ δ,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cmiHessian q - cmiHessian q₀)‖ ≤ ε := by
  have hcont : ContinuousOn
      (fun q : EuclideanSpace ℝ (𝒳 × 𝒴 × 𝒵) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (cmiHessian q))
      posOrthant := Matrix.continuous_toEuclideanCLM.comp_continuousOn continuousOn_cmiHessian
  rcases Metric.continuousAt_iff.mp (hcont.continuousAt (isOpen_posOrthant.mem_nhds hq₀)) ε hε
    with ⟨δ₁, hδ₁, hdist⟩
  rcases Metric.isOpen_iff.mp isOpen_posOrthant q₀ hq₀ with ⟨δ₂, hδ₂, hball⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    (Metric.ball_subset_ball (min_le_right δ₁ δ₂)).trans hball, fun q hq ↦ ?_⟩
  have hclm := hdist ((Metric.mem_ball.mp hq).trans_le (min_le_left δ₁ δ₂))
  rw [dist_eq_norm, ← map_sub] at hclm; exact hclm.le

/-- Ball Hessian-drift bound specialized to `ciProjectionVec p`. -/
theorem exists_ball_ciProjectionVec_subset_posOrthant_cmiHessian_le
    [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, Metric.ball (ciProjectionVec p) δ ⊆ posOrthant ∧
      ∀ q ∈ Metric.ball (ciProjectionVec p) δ,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (cmiHessian q - cmiHessian (ciProjectionVec p))‖ ≤ ε :=
  exists_ball_subset_posOrthant_cmiHessian_le (ciProjectionVec_mem_posOrthant hp) hε

end CMICalculus

/-! ### 2. Hessian–Covariance Matrix Equality (Lemma 9) -/

section MatrixEquality

variable {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]

omit [DecidableEq 𝒳] [DecidableEq 𝒴] in
private lemma matrix_mul_block_diag_apply [Fintype 𝒵]
    (A B : Matrix (𝒳 × 𝒴 × 𝒵) (𝒳 × 𝒴 × 𝒵) ℝ)
    (hA : ∀ x x' y y' z z', z ≠ z' → A (x, y, z) (x', y', z') = 0)
    (hB : ∀ x' x'' y' y'' z' z'', z' ≠ z'' → B (x', y', z') (x'', y'', z'') = 0)
    (x x'' : 𝒳) (y y'' : 𝒴) (z z'' : 𝒵) :
    (A * B) (x, y, z) (x'', y'', z'') =
      if z = z'' then ∑ u : 𝒳 × 𝒴, A (x, y, z) (u.1, u.2, z) * B (u.1, u.2, z) (x'', y'', z)
      else 0 := by
  rw [Matrix.mul_apply, sum_triple_z]
  by_cases hzz : z = z''
  · subst hzz; simp only [↓reduceIte]
    exact Finset.sum_eq_single z
      (fun z' _ hz' ↦ Finset.sum_eq_zero fun u _ ↦ by rw [hA _ _ _ _ _ _ hz'.symm, zero_mul])
      fun h ↦ absurd (Finset.mem_univ z) h
  · simp only [hzz, ↓reduceIte]
    refine Finset.sum_eq_zero fun z' _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    rcases eq_or_ne z z' with rfl | hz
    · rw [hB _ _ _ _ _ _ hzz, mul_zero]
    · rw [hA _ _ _ _ _ _ hz, zero_mul]

/-- Entrywise factorization of `cmiHessian (ciProjectionVec p)` under full support. -/
theorem cmiHessian_ciProjectionVec_apply {p : PMF (𝒳 × 𝒴 × 𝒵)} (hp : ∀ w, 0 < p w)
    (x x' : 𝒳) (y y' : 𝒴) (z z' : 𝒵) :
    cmiHessian (ciProjectionVec p) (x, y, z) (x', y', z') =
      if z = z' then (marginalZ p z)⁻¹ *
        ((if x = x' then (condProbXGivenZ p x z)⁻¹ else 0) - 1) *
        ((if y = y' then (condProbYGivenZ p y z)⁻¹ else 0) - 1)
      else 0 := by
  rw [cmiHessian_apply, sum_xy_ciProjectionVec, sum_y_ciProjectionVec, sum_x_ciProjectionVec]
  by_cases hzz : z = z'
  · subst hzz
    have hpx : condProbXGivenZ p x z ≠ 0 := (condProbXGivenZ_pos hp x z).ne'
    have hpy : condProbYGivenZ p y z ≠ 0 := (condProbYGivenZ_pos hp y z).ne'
    have hpz : marginalZ p z ≠ 0 := (marginalZ_pos hp z).ne'
    rw [ciProjectionVec_apply, ← condProbXGivenZ_mul_marginalZ p x z,
      ← condProbYGivenZ_mul_marginalZ p y z]
    by_cases hxx : x = x' <;> by_cases hyy : y = y' <;>
      simp only [Prod.mk.injEq, hxx, hyy, and_self, and_true, and_false, ↓reduceIte] <;>
      field_simp [hpx, hpy, hpz] <;> ring
  · simp only [Prod.mk.injEq, hzz, and_false, ↓reduceIte]; ring

private lemma sum_sub_condProb_mul_multinomialCenteredCov {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → ℝ} (hβ_pos : ∀ a, 0 < β a) (hβ_sum : ∑ a : α, β a = 1) (a a'' : α) :
    ∑ a' : α, ((if a = a' then (β a)⁻¹ else 0) - 1) * multinomialCenteredCov β a' a'' =
      (if a = a'' then 1 else 0) - β a'' := by
  simp only [sub_mul, Finset.sum_sub_distrib, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  simp_rw [multinomialCenteredCov_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hβ_sum, one_mul]
  by_cases haa : a = a''
  · subst haa; simp only [↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, sub_self, sub_zero]; field_simp [(hβ_pos a).ne']
  · simp only [haa, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, sub_self, sub_zero, zero_sub]; field_simp [(hβ_pos a).ne']

/-- Closed-form entrywise formula for `cmiHessian (ciProjectionVec p) * crCovMatrix p`
(`\eqref{eq_matrix_M_form_cr}`). -/
theorem cmiHessian_mul_crCovMatrix_apply [Fintype 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) (x x'' : 𝒳) (y y'' : 𝒴) (z z'' : 𝒵) :
    (cmiHessian (ciProjectionVec p) * crCovMatrix p) (x, y, z) (x'', y'', z'') =
      if z = z'' then ((if x = x'' then 1 else 0) - condProbXGivenZ p x'' z) *
        ((if y = y'' then 1 else 0) - condProbYGivenZ p y'' z)
      else 0 := by
  rw [matrix_mul_block_diag_apply _ _
    (fun _ _ _ _ _ _ hz ↦ by
      rw [cmiHessian_ciProjectionVec_apply hp, ite_eq_right_iff.mpr fun h ↦ absurd h hz])
    (fun _ _ _ _ _ _ hz ↦ by rw [crCovMatrix_eq_block]; simp [hz])]
  by_cases hzz : z = z''
  · subst hzz; simp only [↓reduceIte, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    rw [Finset.sum_eq_single y'' (fun y' _ hy' ↦ Finset.sum_eq_zero fun x' _ ↦ by
        rw [crCovMatrix_eq_block, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hy', mul_zero])
      (fun h ↦ absurd (Finset.mem_univ y'') h)]
    simp_rw [show ∀ x' : 𝒳,
        cmiHessian (ciProjectionVec p) (x, y, z) (x', y'', z) *
          crCovMatrix p (x', y'', z) (x'', y'', z) =
        (((if y = y'' then (condProbYGivenZ p y z)⁻¹ else 0) - 1) * condProbYGivenZ p y'' z) *
          (((if x = x' then (condProbXGivenZ p x z)⁻¹ else 0) - 1) *
            multinomialCenteredCov (condProbXGivenZ p · z) x' x'') from fun x' ↦ by
      rw [cmiHessian_ciProjectionVec_apply hp, crCovMatrix_eq_block]
      simp only [↓reduceIte, and_self, ← condProbYGivenZ_mul_marginalZ p y'' z]
      field_simp [(marginalZ_pos hp z).ne'], ← Finset.mul_sum,
      sum_sub_condProb_mul_multinomialCenteredCov (fun a ↦ condProbXGivenZ_pos hp a z)
        (sum_condProbXGivenZ hp z)]
    rw [show ((if y = y'' then (condProbYGivenZ p y z)⁻¹ else 0) - 1) * condProbYGivenZ p y'' z =
        (if y = y'' then 1 else 0) - condProbYGivenZ p y'' z from by
      by_cases hy : y = y''
      · subst hy; simp only [↓reduceIte]; field_simp [(condProbYGivenZ_pos hp y z).ne']
      · simp only [hy, ↓reduceIte, zero_sub, neg_mul, one_mul], mul_comm]
  · simp [hzz]

/-- **Lemma 9**: `H * (crCovMatrix p - cpCovMatrix p) = 0`. -/
theorem cmiHessian_mul_crCovMatrix_sub_cpCovMatrix [Fintype 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) :
    cmiHessian (ciProjectionVec p) * (crCovMatrix p - cpCovMatrix p) = 0 := by
  ext ⟨x, y, z⟩ ⟨x'', y'', z''⟩
  rw [Matrix.zero_apply, matrix_mul_block_diag_apply _ _
    (fun _ _ _ _ _ _ hz ↦ by
      rw [cmiHessian_ciProjectionVec_apply hp, ite_eq_right_iff.mpr fun h ↦ absurd h hz])
    (fun _ _ _ _ _ _ hz ↦ by
      rw [crCovMatrix_sub_cpCovMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hz])]
  by_cases hzz : z = z''
  · subst hzz; simp only [↓reduceIte, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun x' _ ↦ ?_
    simp_rw [show ∀ y' : 𝒴, cmiHessian (ciProjectionVec p) (x, y, z) (x', y', z) *
          (crCovMatrix p - cpCovMatrix p) (x', y', z) (x'', y'', z) =
        (((marginalZ p z)⁻¹ * ((if x = x' then (condProbXGivenZ p x z)⁻¹ else 0) - 1)) *
          (marginalZ p z * condProbYGivenZ p y'' z *
            multinomialCenteredCov (condProbXGivenZ p · z) x' x'')) *
          (((if y = y' then (condProbYGivenZ p y z)⁻¹ else 0) - 1) *
            condProbYGivenZ p y' z) from fun y' ↦ by
      rw [cmiHessian_ciProjectionVec_apply hp, crCovMatrix_sub_cpCovMatrix_apply]
      simp only [↓reduceIte]; ring, ← Finset.mul_sum]
    simp only [sub_mul, Finset.sum_sub_distrib, one_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, inv_mul_cancel₀ (condProbYGivenZ_pos hp y z).ne',
      sum_condProbYGivenZ hp z, sub_self, mul_zero]
  · simp [hzz]

/-- **Lemma 9**: `H * cpCovMatrix p = H * crCovMatrix p`. -/
theorem cmiHessian_mul_cpCovMatrix_eq [Fintype 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) :
    cmiHessian (ciProjectionVec p) * cpCovMatrix p =
      cmiHessian (ciProjectionVec p) * crCovMatrix p := by
  have h0 := cmiHessian_mul_crCovMatrix_sub_cpCovMatrix hp
  rw [Matrix.mul_sub, sub_eq_zero] at h0; exact h0.symm

private lemma sum_ite_sub_condProb_mul {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → ℝ} (hβ_sum : ∑ a : α, β a = 1) (a a'' : α) :
    ∑ a' : α, ((if a = a' then 1 else 0) - β a') * ((if a' = a'' then 1 else 0) - β a'') =
      (if a = a'' then 1 else 0) - β a'' := by
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hβ_sum, one_mul, mul_ite, mul_one, mul_zero]
  simp

/-- **Lemma 9**: `H * crCovMatrix p` is idempotent. -/
theorem cmiHessian_mul_crCovMatrix_idemp [Fintype 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) :
    (cmiHessian (ciProjectionVec p) * crCovMatrix p) *
        (cmiHessian (ciProjectionVec p) * crCovMatrix p) =
      cmiHessian (ciProjectionVec p) * crCovMatrix p := by
  ext ⟨x, y, z⟩ ⟨x'', y'', z''⟩
  rw [matrix_mul_block_diag_apply _ _
    (fun _ _ _ _ _ _ hz ↦ by simp [cmiHessian_mul_crCovMatrix_apply hp, hz])
    (fun _ _ _ _ _ _ hz ↦ by simp [cmiHessian_mul_crCovMatrix_apply hp, hz])]
  by_cases hzz : z = z''
  · subst hzz; simp only [cmiHessian_mul_crCovMatrix_apply hp, ↓reduceIte, Fintype.sum_prod_type]
    rw [show (∑ x' : 𝒳, ∑ y' : 𝒴,
        (((if x = x' then 1 else 0) - condProbXGivenZ p x' z) *
          ((if y = y' then 1 else 0) - condProbYGivenZ p y' z)) *
        (((if x' = x'' then 1 else 0) - condProbXGivenZ p x'' z) *
          ((if y' = y'' then 1 else 0) - condProbYGivenZ p y'' z))) =
        (∑ x' : 𝒳, ((if x = x' then 1 else 0) - condProbXGivenZ p x' z) *
          ((if x' = x'' then 1 else 0) - condProbXGivenZ p x'' z)) *
        (∑ y' : 𝒴, ((if y = y' then 1 else 0) - condProbYGivenZ p y' z) *
          ((if y' = y'' then 1 else 0) - condProbYGivenZ p y'' z)) from by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y' _ ↦ by ring,
      sum_ite_sub_condProb_mul (sum_condProbXGivenZ hp z),
      sum_ite_sub_condProb_mul (sum_condProbYGivenZ hp z)]
  · simp [cmiHessian_mul_crCovMatrix_apply hp, hzz]

/-- **Lemma 9**: `H * cpCovMatrix p` is idempotent. -/
theorem cmiHessian_mul_cpCovMatrix_idemp [Fintype 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) :
    (cmiHessian (ciProjectionVec p) * cpCovMatrix p) *
        (cmiHessian (ciProjectionVec p) * cpCovMatrix p) =
      cmiHessian (ciProjectionVec p) * cpCovMatrix p := by
  rw [cmiHessian_mul_cpCovMatrix_eq hp]; exact cmiHessian_mul_crCovMatrix_idemp hp

/-- **Lemma 9**: trace of `H * crCovMatrix p` equals
`(|𝒳| - 1) * (|𝒴| - 1) * |𝒵|`. -/
theorem trace_cmiHessian_mul_crCovMatrix [Fintype 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) :
    (cmiHessian (ciProjectionVec p) * crCovMatrix p).trace =
      (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵 : ℕ) : ℝ) := by
  obtain ⟨w₀, _⟩ := p.support_nonempty
  have hx_pos : 1 ≤ Fintype.card 𝒳 := Fintype.card_pos_iff.mpr ⟨w₀.1⟩
  have hy_pos : 1 ≤ Fintype.card 𝒴 := Fintype.card_pos_iff.mpr ⟨w₀.2.1⟩
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [sum_triple_zyx]; simp only [cmiHessian_mul_crCovMatrix_apply hp, ↓reduceIte]
  rw [show (∑ z : 𝒵, ∑ y : 𝒴, ∑ x : 𝒳,
      (1 - condProbXGivenZ p x z) * (1 - condProbYGivenZ p y z)) =
      ∑ z : 𝒵, (∑ x : 𝒳, (1 - condProbXGivenZ p x z)) *
        (∑ y : 𝒴, (1 - condProbYGivenZ p y z)) from Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_mul, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sum_condProbXGivenZ hp, sum_condProbYGivenZ hp]
  push_cast [Nat.cast_sub hx_pos, Nat.cast_sub hy_pos]; ring

/-- **Lemma 9**: trace of `H * cpCovMatrix p` equals
`(|𝒳| - 1) * (|𝒴| - 1) * |𝒵|`. -/
theorem trace_cmiHessian_mul_cpCovMatrix [Fintype 𝒵] {p : PMF (𝒳 × 𝒴 × 𝒵)}
    (hp : ∀ w, 0 < p w) :
    (cmiHessian (ciProjectionVec p) * cpCovMatrix p).trace =
      (((Fintype.card 𝒳 - 1) * (Fintype.card 𝒴 - 1) * Fintype.card 𝒵 : ℕ) : ℝ) := by
  rw [cmiHessian_mul_cpCovMatrix_eq hp]; exact trace_cmiHessian_mul_crCovMatrix hp

end MatrixEquality

/-! ### 3. Singular Gaussian Quadratic-Form Chi-Squared Law -/

section QuadraticFormChiSquared

/-- Spectral weighted-sum-of-squares pushforward representation of a centred multivariate Gaussian
quadratic form (`\eqref{equation_cmi_bootstrap_distribution}`). -/
theorem map_inner_toEuclideanLin_multivariateGaussian_eq_pi_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} (S : Matrix ι ι ℝ)
    (hH : H.IsSymm) :
    let hB : (CFC.sqrt S * H * CFC.sqrt S).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt S ((Matrix.isHermitian_iff_isSymm (A := H)).mpr hH)
    (multivariateGaussian 0 S).map (fun x : EuclideanSpace ℝ ι ↦ ⟪x, H.toEuclideanLin x⟫) =
      (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map
        (fun c : ι → ℝ ↦ ∑ j : ι, hB.eigenvalues j * c j ^ 2) := by
  intro hB
  rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    Measure.map_map (by fun_prop) (by fun_prop),
    show (fun x : EuclideanSpace ℝ ι ↦ ⟪x, H.toEuclideanLin x⟫) ∘
        ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι) (CFC.sqrt S)) =
      fun y ↦ ⟪y, (CFC.sqrt S * H * CFC.sqrt S).toEuclideanLin y⟫ from
      funext (Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S H),
    stdGaussian_eq_map_pi_orthonormalBasis hB.eigenvectorBasis,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext c; rw [Function.comp_apply]
  change ⟪∑ j, c j • hB.eigenvectorBasis j,
    (CFC.sqrt S * H * CFC.sqrt S).toEuclideanLin (∑ j, c j • hB.eigenvectorBasis j)⟫ = _
  simpa only [Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq] using
    hB.inner_toEuclideanLin_sum_smul_eigenvectorBasis c

/-- Spectral weighted-chi-squared law of a centred multivariate Gaussian quadratic form
(`\eqref{equation_cmi_bootstrap_distribution}`). -/
theorem hasLaw_inner_toEuclideanLin_eq_sum_eigenvalues
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} {H S : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    let hB : (CFC.sqrt S * H * CFC.sqrt S).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt S ((Matrix.isHermitian_iff_isSymm (A := H)).mpr hH)
    HasLaw (fun ω ↦ ⟪Z ω, H.toEuclideanLin (Z ω)⟫)
      ((Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map
        (fun c : ι → ℝ ↦ ∑ j : ι, hB.eigenvalues j * c j ^ 2)) P := by
  intro hB
  simpa [Function.comp_def] using
    (⟨by fun_prop, map_inner_toEuclideanLin_multivariateGaussian_eq_pi_eigenvalues S hH⟩ :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪x, H.toEuclideanLin x⟫) _
        (multivariateGaussian 0 S)).comp hZ

/-- Singular Gaussian quadratic-form $\chi^2$ theorem: if `H.IsSymm`, `S.PosSemidef`,
`(H * S) * (H * S) = H * S`, and `Z` has law `multivariateGaussian 0 S`, then
`⟪Z, H.toEuclideanLin Z⟫` follows `chiSquaredMeasure k` for `k = (H * S).trace`. -/
theorem hasLaw_inner_toEuclideanLin_multivariateGaussian_of_idemp
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → EuclideanSpace ℝ ι} {H S : Matrix ι ι ℝ}
    (hH : H.IsSymm) (hS : S.PosSemidef) (hidemp : (H * S) * (H * S) = H * S)
    (hZ : HasLaw Z (multivariateGaussian 0 S) P) :
    ∃ k : ℕ, (k : ℝ) = (H * S).trace ∧
      HasLaw (fun ω ↦ ⟪Z ω, H.toEuclideanLin (Z ω)⟫) (chiSquaredMeasure (k : ℝ)) P := by
  let R := CFC.sqrt S; let B := R * H * R
  have hB : B.IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt S
    ((Matrix.isHermitian_iff_isSymm (A := H)).mpr hH)
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.nonneg
  have hB3 : B * B * B = B * B := by
    calc (R * H * R) * (R * H * R) * (R * H * R)
      _ = R * ((H * (R * R)) * (H * (R * R))) * H * R := by simp only [Matrix.mul_assoc]
      _ = R * ((H * S) * (H * S)) * H * R := by rw [hRR]
      _ = R * (H * S) * H * R := by rw [hidemp]
      _ = (R * H * R) * (R * H * R) := by rw [← hRR]; simp only [Matrix.mul_assoc]
  have heig : ∀ j : ι, hB.eigenvalues j = 0 ∨ hB.eigenvalues j = 1 := fun j ↦ by
    let v := hB.eigenvectorBasis j
    have hv1 : B.toEuclideanLin v = hB.eigenvalues j • v := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hB.toEuclideanLin_eigenvectorBasis j
    have hpow2 : (B * B).toEuclideanLin v = (hB.eigenvalues j ^ 2) • v := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change B.toEuclideanLin (B.toEuclideanLin v) = _
      simp only [hv1, map_smul, smul_smul]; congr 1; ring
    have hpow3 : (B * B * B).toEuclideanLin v = (hB.eigenvalues j ^ 3) • v := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change B.toEuclideanLin (B.toEuclideanLin (B.toEuclideanLin v)) = _
      simp only [hv1, map_smul, smul_smul]; congr 1; ring
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hn := hB.eigenvectorBasis.orthonormal.norm_eq_one j
      change ‖v‖ = 1 at hn
      rw [h0, norm_zero] at hn; norm_num at hn
    have hlam : hB.eigenvalues j ^ 3 = hB.eigenvalues j ^ 2 := smul_left_injective ℝ hv_ne
      (show (hB.eigenvalues j ^ 3) • v = (hB.eigenvalues j ^ 2) • v by rw [← hpow3, hB3, hpow2])
    rcases mul_eq_zero.mp (show hB.eigenvalues j * hB.eigenvalues j * (hB.eigenvalues j - 1) = 0
        by linarith) with hsq | h1
    · exact (mul_eq_zero.mp hsq).elim Or.inl Or.inl
    · exact Or.inr (sub_eq_zero.mp h1)
  let S₁ : Finset ι := Finset.univ.filter fun j ↦ hB.eigenvalues j = 1
  refine ⟨S₁.card, ?_, ?_⟩
  · have hsum_eig : (∑ j : ι, hB.eigenvalues j) = (S₁.card : ℝ) := by
      simp_rw [show ∀ j : ι, hB.eigenvalues j = if j ∈ S₁ then 1 else 0 from fun j ↦ by
        rcases heig j with hj | hj <;> simp [S₁, hj], Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have htr1 := hB.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at htr1
    rw [← hsum_eig, ← htr1]; exact hS.trace_sqrt_mul_mul_sqrt H
  · have hsum_eq : (fun c : ι → ℝ ↦ ∑ j : ι, hB.eigenvalues j * c j ^ 2) =
        fun c : ι → ℝ ↦ ∑ j : S₁, c j.1 ^ 2 := by
      ext c
      simp_rw [show ∀ j : ι, hB.eigenvalues j * c j ^ 2 = if j ∈ S₁ then c j ^ 2 else 0 from
        fun j ↦ by rcases heig j with hj | hj <;> simp [S₁, hj],
        ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact (Finset.sum_coe_sort S₁ (fun j ↦ c j ^ 2)).symm
    let Pπ : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
    have hchi := TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
      ((iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id).precomp
        Subtype.val_injective)
      (fun j : S₁ ↦ ⟨(measurable_pi_apply j.1).aemeasurable,
        (measurePreserving_eval (fun _ : ι ↦ gaussianReal (0 : ℝ) 1) j.1).map_eq⟩)
    rw [Fintype.card_coe] at hchi
    have hpi_map : Pπ.map (fun c : ι → ℝ ↦ ∑ j : ι, hB.eigenvalues j * c j ^ 2) =
        chiSquaredMeasure (S₁.card : ℝ) := by rw [hsum_eq]; exact hchi.map_eq
    have hbase := hasLaw_inner_toEuclideanLin_eq_sum_eigenvalues hH hZ
    change HasLaw (fun ω ↦ ⟪Z ω, H.toEuclideanLin (Z ω)⟫)
      (Pπ.map fun c : ι → ℝ ↦ ∑ j : ι, hB.eigenvalues j * c j ^ 2) P at hbase
    rwa [hpi_map] at hbase

end QuadraticFormChiSquared

end Papers.arxiv_2210_01516

end
