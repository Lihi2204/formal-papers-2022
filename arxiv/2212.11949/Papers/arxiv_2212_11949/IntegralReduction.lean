module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11949.IntegralFunctionals

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integration-by-Parts Reductions for Systems `(S₁)` and `(S₂)`

This module formalizes the real-axis integration-by-parts reductions (Situations 1a–1b and 2a–2b,
equations (4.6)–(4.16) and (4.21)–(4.27) of Douak–Maroni, `arXiv:2212.11949`) turning differential
equations for weights `(w₀, w₁)` on `ℝ`, piecewise `ℝ` split at `0`, and `Ioi 0` with Dirac
masses into distributional solutions of Systems `(S₁)` and `(S₂)`.

## Main declarations

* System `(S₁)` IBP reductions:
  `Papers.«arxiv-2212.11949».system1_of_smooth_univ_with_null`,
  `Papers.«arxiv-2212.11949».system1_of_smooth_univ`,
  `Papers.«arxiv-2212.11949».system1_of_split_zero_univ`, and
  `Papers.«arxiv-2212.11949».system1_of_Ioi_dirac`.
* Real System `(S₂)` IBP reductions:
  `Papers.«arxiv-2212.11949».system2_of_smooth_univ`,
  `Papers.«arxiv-2212.11949».system2_of_split_zero_univ`, and
  `Papers.«arxiv-2212.11949».system2_of_Ioi_dirac`.

## Source correspondence

* `main.tex`, Section 4 (lines 538–641):
  * Situation 1a with null-functional terms ((4.8)–(4.12)) and `ζ₀ = ζ₁ = 0`:
    `system1_of_smooth_univ_with_null`, `system1_of_smooth_univ`, `system1_of_split_zero_univ`.
  * Situation 2a ((4.23)–(4.25)): `system1_of_Ioi_dirac`.
  * Situation 1b ((4.13)–(4.16)): `system2_of_smooth_univ`, `system2_of_split_zero_univ`.
  * Situation 2b ((4.26)–(4.27)): `system2_of_Ioi_dirac`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Filter MeasureTheory Polynomial Set
open scoped Topology

private theorem derivative_derivative_eq_zero_of_natDegree_le_one {φ : ℝ[X]}
    (hφ : φ.natDegree ≤ 1) : φ.derivative.derivative = 0 := by
  have hd : φ.derivative.natDegree = 0 := by
    have hle := natDegree_derivative_le φ
    omega
  rw [eq_C_of_natDegree_eq_zero hd, derivative_C]

/-! ### 1. System `(S₁)` Integration-by-Parts Reductions -/

section System1IBP

private theorem hasDerivAt_system1_H
    {φ ϑ χ : ℝ[X]} (hφ_deg : φ.natDegree ≤ 1)
    {w₀ w₀' w₀'' : ℝ → ℝ} (f : ℝ[X])
    {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hw₀ : ∀ y ∈ s, HasDerivAt w₀ (w₀' y) y)
    (hw₀' : ∀ y ∈ s, HasDerivAt w₀' (w₀'' y) y)
    {rval : ℝ}
    (hode : φ.eval x * w₀'' x + (ϑ.eval x + 2 * φ.derivative.eval x) * w₀' x +
        (χ.eval x + ϑ.derivative.eval x) * w₀ x = rval) :
    HasDerivAt
      (fun t : ℝ ↦ φ.eval t * w₀ t * f.derivative.eval t -
        (φ.eval t * w₀' t + (φ.derivative.eval t + ϑ.eval t) * w₀ t) * f.eval t)
      ((FPoly φ ϑ χ f).eval x * w₀ x - rval * f.eval x) x := by
  have hdφ : HasDerivAt (fun t ↦ φ.eval t) (φ.derivative.eval x) x := φ.hasDerivAt x
  have hdφ' : HasDerivAt (fun t ↦ φ.derivative.eval t) 0 x := by
    have h := φ.derivative.hasDerivAt x
    rwa [derivative_derivative_eq_zero_of_natDegree_le_one hφ_deg, eval_zero] at h
  have hdϑ : HasDerivAt (fun t ↦ ϑ.eval t) (ϑ.derivative.eval x) x := ϑ.hasDerivAt x
  have hdw₀ : HasDerivAt w₀ (w₀' x) x := hw₀ x hx
  have hdw₀' : HasDerivAt w₀' (w₀'' x) x := hw₀' x hx
  have hdf : HasDerivAt (fun t ↦ f.eval t) (f.derivative.eval x) x := f.hasDerivAt x
  have hdf' : HasDerivAt (fun t ↦ f.derivative.eval t) ((derivative (derivative f)).eval x) x :=
    f.derivative.hasDerivAt x
  have ht1 : HasDerivAt (fun t ↦ φ.eval t * w₀ t * f.derivative.eval t)
      ((φ.derivative.eval x * w₀ x + φ.eval x * w₀' x) * f.derivative.eval x +
        φ.eval x * w₀ x * (derivative (derivative f)).eval x) x :=
    ((hdφ.mul hdw₀).mul hdf')
  have hJ : HasDerivAt (fun t ↦ φ.eval t * w₀' t + (φ.derivative.eval t + ϑ.eval t) * w₀ t)
      (φ.derivative.eval x * w₀' x + φ.eval x * w₀'' x +
        ((0 + ϑ.derivative.eval x) * w₀ x +
          (φ.derivative.eval x + ϑ.eval x) * w₀' x)) x :=
    (hdφ.mul hdw₀').add ((hdφ'.add hdϑ).mul hdw₀)
  have ht2 := hJ.mul hdf
  convert ht1.sub ht2 using 1
  rw [FPoly_eval]
  linear_combination f.eval x * hode

private theorem hasDerivAt_system1_Hrel
    {φ ϱ : ℝ[X]} {w₀ w₀' w₁ : ℝ → ℝ} {η : ℝ} (f : ℝ[X])
    {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hw₀ : ∀ y ∈ s, HasDerivAt w₀ (w₀' y) y)
    {rval : ℝ}
    (hrel : η * w₁ x = φ.eval x * w₀' x + (ϱ.eval x + φ.derivative.eval x) * w₀ x + rval) :
    HasDerivAt (fun t : ℝ ↦ φ.eval t * w₀ t * f.eval t)
      (η * (f.eval x * w₁ x) - (GPoly φ ϱ f).eval x * w₀ x - rval * f.eval x) x := by
  have hdφ : HasDerivAt (fun t ↦ φ.eval t) (φ.derivative.eval x) x := φ.hasDerivAt x
  have hdw₀ : HasDerivAt w₀ (w₀' x) x := hw₀ x hx
  have hdf : HasDerivAt (fun t ↦ f.eval t) (f.derivative.eval x) x := f.hasDerivAt x
  refine ((hdφ.mul hdw₀).mul hdf).congr_deriv ?_
  rw [GPoly_eval]
  dsimp only [Pi.mul_apply]
  linear_combination -(f.eval x * hrel)

private theorem system1_H_tendsto_zero {φ ϑ : ℝ[X]} {w₀ w₀' : ℝ → ℝ} (f : ℝ[X])
    {F : Filter ℝ}
    (hF₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) F (𝓝 0))
    (hF₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (φ.eval x * w₀' x)) F (𝓝 0)) :
    Tendsto
      (fun t : ℝ ↦ φ.eval t * w₀ t * f.derivative.eval t -
        (φ.eval t * w₀' t + (φ.derivative.eval t + ϑ.eval t) * w₀ t) * f.eval t)
      F (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (φ * f.derivative - (φ.derivative + ϑ) * f).eval t * w₀ t)
      F (𝓝 0) :=
    tendsto_eval_mul_zero_of_pow hF₀ _
  have h2 : Tendsto (fun t : ℝ ↦ f.eval t * (φ.eval t * w₀' t)) F (𝓝 0) :=
    tendsto_eval_mul_zero_of_pow hF₀' f
  have heq :
      (fun t : ℝ ↦ φ.eval t * w₀ t * f.derivative.eval t -
        (φ.eval t * w₀' t + (φ.derivative.eval t + ϑ.eval t) * w₀ t) * f.eval t) =
      fun t : ℝ ↦
        (φ * f.derivative - (φ.derivative + ϑ) * f).eval t * w₀ t -
          f.eval t * (φ.eval t * w₀' t) := by
    ext t
    simp only [eval_sub, eval_mul, eval_add]
    ring
  rw [heq]
  simpa using h1.sub h2

private theorem system1_Hrel_tendsto_zero {φ : ℝ[X]} {w₀ : ℝ → ℝ} (f : ℝ[X])
    {F : Filter ℝ} (hF₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) F (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ φ.eval t * w₀ t * f.eval t) F (𝓝 0) := by
  have h := tendsto_eval_mul_zero_of_pow hF₀ (φ * f)
  refine h.congr fun t ↦ ?_
  simp only [eval_mul]
  ring

/-- **Situation 1a (with null-functional representatives, equations (4.10)–(4.11)) on `ℝ`**:
If `w₀` is `C²` on `ℝ`, satisfies `φ w₀'' + (ϑ + 2 φ') w₀' + (χ + ϑ') w₀ = ζ₀ g₀` and
`η w₁ = φ w₀' + (ϱ + φ') w₀ + ζ₁ g₁` where `g₀, g₁` represent the null functional and
`deg φ ≤ 1`, then the weight functionals on `ℝ` satisfy System `(S₁)`. -/
theorem system1_of_smooth_univ_with_null
    {φ ϑ χ ϱ : ℝ[X]} (hφ_deg : φ.natDegree ≤ 1)
    {w₀ w₀' w₀'' w₁ g₀ g₁ : ℝ → ℝ} {η ζ₀ ζ₁ : ℝ}
    (hg₀ : IsNullFunctionalRep g₀) (hg₁ : IsNullFunctionalRep g₁)
    (hw₀ : ∀ x : ℝ, HasDerivAt w₀ (w₀' x) x)
    (hw₀' : ∀ x : ℝ, HasDerivAt w₀' (w₀'' x) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₀ x))
    (hint₁ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₁ x))
    (hbot₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (φ.eval x * w₀' x)) atBot (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (φ.eval x * w₀' x)) atTop (𝓝 0))
    (hode : ∀ x : ℝ,
      φ.eval x * w₀'' x + (ϑ.eval x + 2 * φ.derivative.eval x) * w₀' x +
        (χ.eval x + ϑ.derivative.eval x) * w₀ x = ζ₀ * g₀ x)
    (hrel : ∀ x : ℝ,
      η * w₁ x = φ.eval x * w₀' x + (ϱ.eval x + φ.derivative.eval x) * w₀ x + ζ₁ * g₁ x) :
    let u₀ := weightFunctional Set.univ w₀ (fun n ↦ (hint₀ n).integrableOn)
    let u₁ := weightFunctional Set.univ w₁ (fun n ↦ (hint₁ n).integrableOn)
    (distributionalDeriv (distributionalDeriv (leftMulFunctional φ u₀)) +
        distributionalDeriv (leftMulFunctional ϑ u₀) + leftMulFunctional χ u₀ = 0) ∧
      η • u₁ = distributionalDeriv (leftMulFunctional φ u₀) + leftMulFunctional ϱ u₀ := by
  intro u₀ u₁
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system1_diff_eq_eval, LinearMap.zero_apply]
    simp only [u₀, weightFunctional_apply, setIntegral_univ]
    have hintF : Integrable (fun x : ℝ ↦ (FPoly φ ϑ χ f).eval x * w₀ x) :=
      integrable_eval_mul hint₀ _
    have hintG : Integrable (fun x : ℝ ↦ (ζ₀ * g₀ x) * f.eval x) := by
      have heq : (fun x : ℝ ↦ (ζ₀ * g₀ x) * f.eval x) = fun x : ℝ ↦ ζ₀ * (f.eval x * g₀ x) := by
        ext x; ring
      rw [heq]
      exact (hg₀.integrable_eval_mul f).const_mul ζ₀
    have hI := integral_of_hasDerivAt_of_tendsto
      (fun x ↦ hasDerivAt_system1_H hφ_deg f (Set.mem_univ x)
        (fun y _ ↦ hw₀ y) (fun y _ ↦ hw₀' y) (hode x))
      (hintF.sub hintG)
      (system1_H_tendsto_zero f hbot₀ hbot₀')
      (system1_H_tendsto_zero f htop₀ htop₀')
    rw [sub_self, integral_sub hintF hintG] at hI
    have hnull : ∫ x : ℝ, (ζ₀ * g₀ x) * f.eval x = 0 := by
      have h0 : ∫ x : ℝ, f.eval x * g₀ x = 0 := hg₀.integral_eval_mul f
      rw [show (fun x : ℝ ↦ (ζ₀ * g₀ x) * f.eval x) = fun x : ℝ ↦ ζ₀ * (f.eval x * g₀ x) by
        ext x; ring, integral_const_mul, h0, mul_zero]
    linarith [hI, hnull]
  · rw [LinearMap.smul_apply, smul_eq_mul, system1_relation_eval]
    simp only [u₀, u₁, weightFunctional_apply, setIntegral_univ]
    have hint1 : Integrable (fun x : ℝ ↦ η * (f.eval x * w₁ x)) :=
      (integrable_eval_mul hint₁ f).const_mul η
    have hintG : Integrable (fun x : ℝ ↦ (GPoly φ ϱ f).eval x * w₀ x) :=
      integrable_eval_mul hint₀ _
    have hintN : Integrable (fun x : ℝ ↦ (ζ₁ * g₁ x) * f.eval x) := by
      have heq : (fun x : ℝ ↦ (ζ₁ * g₁ x) * f.eval x) = fun x : ℝ ↦ ζ₁ * (f.eval x * g₁ x) := by
        ext x; ring
      rw [heq]
      exact (hg₁.integrable_eval_mul f).const_mul ζ₁
    have hint1G : Integrable (fun x : ℝ ↦ η * (f.eval x * w₁ x) - (GPoly φ ϱ f).eval x * w₀ x) :=
      hint1.sub hintG
    have hintSub : Integrable
        (fun x : ℝ ↦
          η * (f.eval x * w₁ x) - (GPoly φ ϱ f).eval x * w₀ x - (ζ₁ * g₁ x) * f.eval x) :=
      hint1G.sub hintN
    have hI := integral_of_hasDerivAt_of_tendsto
      (fun x ↦ hasDerivAt_system1_Hrel f (Set.mem_univ x) (fun y _ ↦ hw₀ y) (hrel x))
      hintSub
      (system1_Hrel_tendsto_zero f hbot₀)
      (system1_Hrel_tendsto_zero f htop₀)
    rw [sub_self, integral_sub hint1G hintN, integral_sub hint1 hintG, integral_const_mul] at hI
    have hnull : ∫ x : ℝ, (ζ₁ * g₁ x) * f.eval x = 0 := by
      have h0 : ∫ x : ℝ, f.eval x * g₁ x = 0 := hg₁.integral_eval_mul f
      rw [show (fun x : ℝ ↦ (ζ₁ * g₁ x) * f.eval x) = fun x : ℝ ↦ ζ₁ * (f.eval x * g₁ x) by
        ext x; ring, integral_const_mul, h0, mul_zero]
    linarith [hI, hnull]

/-- **Situation 1a (`ζ₀ = ζ₁ = 0`) on `ℝ`**: specialization of
`system1_of_smooth_univ_with_null` when the null-functional terms vanish identically. -/
theorem system1_of_smooth_univ
    {φ ϑ χ ϱ : ℝ[X]} (hφ_deg : φ.natDegree ≤ 1)
    {w₀ w₀' w₀'' w₁ : ℝ → ℝ} {η : ℝ}
    (hw₀ : ∀ x : ℝ, HasDerivAt w₀ (w₀' x) x)
    (hw₀' : ∀ x : ℝ, HasDerivAt w₀' (w₀'' x) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₀ x))
    (hint₁ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₁ x))
    (hbot₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (φ.eval x * w₀' x)) atBot (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (φ.eval x * w₀' x)) atTop (𝓝 0))
    (hode : ∀ x : ℝ,
      φ.eval x * w₀'' x + (ϑ.eval x + 2 * φ.derivative.eval x) * w₀' x +
        (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0)
    (hrel : ∀ x : ℝ,
      η * w₁ x = φ.eval x * w₀' x + (ϱ.eval x + φ.derivative.eval x) * w₀ x) :
    let u₀ := weightFunctional Set.univ w₀ (fun n ↦ (hint₀ n).integrableOn)
    (distributionalDeriv (distributionalDeriv (leftMulFunctional φ u₀)) +
        distributionalDeriv (leftMulFunctional ϑ u₀) + leftMulFunctional χ u₀ = 0) ∧
      η • weightFunctional Set.univ w₁ (fun n ↦ (hint₁ n).integrableOn) =
        distributionalDeriv (leftMulFunctional φ u₀) + leftMulFunctional ϱ u₀ := by
  exact system1_of_smooth_univ_with_null (ζ₀ := 0) (ζ₁ := 0) hφ_deg
    isNullFunctionalRep_stieltjesNullFn isNullFunctionalRep_stieltjesNullFn hw₀ hw₀'
    hint₀ hint₁ hbot₀ htop₀ hbot₀' htop₀'
    (fun x ↦ by simpa using hode x) (fun x ↦ by simpa using hrel x)

/-- **Situation 1a on `ℝ` split at `0`**: piecewise `C²` weights `w₀, w₁` on `(-∞, 0)` and
`(0, ∞)` satisfy System `(S₁)` provided `φ w₀` and `φ w₀' + (φ' + ϑ) w₀` match limits at `0⁻`
and `0⁺`. -/
theorem system1_of_split_zero_univ
    {φ ϑ χ ϱ : ℝ[X]} (hφ_deg : φ.natDegree ≤ 1)
    {w₀ w₀' w₀'' w₁ : ℝ → ℝ} {η L₀ J₀ : ℝ}
    (hw₀_left : ∀ x ∈ Iio (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₀_right : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₀'_left : ∀ x ∈ Iio (0 : ℝ), HasDerivAt w₀' (w₀'' x) x)
    (hw₀'_right : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀' (w₀'' x) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₀ x))
    (hint₁ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₁ x))
    (hlim0_φ_left : Tendsto (fun x : ℝ ↦ φ.eval x * w₀ x) (𝓝[<] 0) (𝓝 L₀))
    (hlim0_φ_right : Tendsto (fun x : ℝ ↦ φ.eval x * w₀ x) (𝓝[>] 0) (𝓝 L₀))
    (hlim0_J_left :
      Tendsto (fun x : ℝ ↦ φ.eval x * w₀' x + (φ.derivative.eval x + ϑ.eval x) * w₀ x)
        (𝓝[<] 0) (𝓝 J₀))
    (hlim0_J_right :
      Tendsto (fun x : ℝ ↦ φ.eval x * w₀' x + (φ.derivative.eval x + ϑ.eval x) * w₀ x)
        (𝓝[>] 0) (𝓝 J₀))
    (hbot₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (φ.eval x * w₀' x)) atBot (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (φ.eval x * w₀' x)) atTop (𝓝 0))
    (hode_left : ∀ x ∈ Iio (0 : ℝ),
      φ.eval x * w₀'' x + (ϑ.eval x + 2 * φ.derivative.eval x) * w₀' x +
        (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0)
    (hode_right : ∀ x ∈ Ioi (0 : ℝ),
      φ.eval x * w₀'' x + (ϑ.eval x + 2 * φ.derivative.eval x) * w₀' x +
        (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0)
    (hrel_left : ∀ x ∈ Iio (0 : ℝ),
      η * w₁ x = φ.eval x * w₀' x + (ϱ.eval x + φ.derivative.eval x) * w₀ x)
    (hrel_right : ∀ x ∈ Ioi (0 : ℝ),
      η * w₁ x = φ.eval x * w₀' x + (ϱ.eval x + φ.derivative.eval x) * w₀ x) :
    let u₀ := weightFunctional Set.univ w₀ (fun n ↦ (hint₀ n).integrableOn)
    let u₁ := weightFunctional Set.univ w₁ (fun n ↦ (hint₁ n).integrableOn)
    (distributionalDeriv (distributionalDeriv (leftMulFunctional φ u₀)) +
        distributionalDeriv (leftMulFunctional ϑ u₀) + leftMulFunctional χ u₀ = 0) ∧
      η • u₁ = distributionalDeriv (leftMulFunctional φ u₀) + leftMulFunctional ϱ u₀ := by
  intro u₀ u₁
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system1_diff_eq_eval, LinearMap.zero_apply]
    simp only [u₀, weightFunctional_apply, setIntegral_univ]
    have hintF : Integrable (fun x : ℝ ↦ (FPoly φ ϑ χ f).eval x * w₀ x) :=
      integrable_eval_mul hint₀ _
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have hc_f' : ContinuousAt (fun x : ℝ ↦ f.derivative.eval x) 0 :=
      continuousAt_poly_eval f.derivative 0
    have h0L : Tendsto
        (fun t : ℝ ↦ φ.eval t * w₀ t * f.derivative.eval t -
          (φ.eval t * w₀' t + (φ.derivative.eval t + ϑ.eval t) * w₀ t) * f.eval t)
        (𝓝[<] 0) (𝓝 (L₀ * f.derivative.eval 0 - J₀ * f.eval 0)) :=
      (hlim0_φ_left.mul (hc_f'.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hlim0_J_left.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds))
    have h0R : Tendsto
        (fun t : ℝ ↦ φ.eval t * w₀ t * f.derivative.eval t -
          (φ.eval t * w₀' t + (φ.derivative.eval t + ϑ.eval t) * w₀ t) * f.eval t)
        (𝓝[>] 0) (𝓝 (L₀ * f.derivative.eval 0 - J₀ * f.eval 0)) :=
      (hlim0_φ_right.mul (hc_f'.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hlim0_J_right.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds))
    have hI := integral_univ_split_zero_of_hasDerivAt
      (fun x hx ↦ by
        simpa using hasDerivAt_system1_H hφ_deg f hx hw₀_left hw₀'_left (hode_left x hx))
      (fun x hx ↦ by
        simpa using hasDerivAt_system1_H hφ_deg f hx hw₀_right hw₀'_right (hode_right x hx))
      hintF h0L h0R (system1_H_tendsto_zero f hbot₀ hbot₀') (system1_H_tendsto_zero f htop₀ htop₀')
    simpa [sub_self] using hI
  · rw [LinearMap.smul_apply, smul_eq_mul, system1_relation_eval]
    simp only [u₀, u₁, weightFunctional_apply, setIntegral_univ]
    have hint1 : Integrable (fun x : ℝ ↦ η * (f.eval x * w₁ x)) :=
      (integrable_eval_mul hint₁ f).const_mul η
    have hintG : Integrable (fun x : ℝ ↦ (GPoly φ ϱ f).eval x * w₀ x) :=
      integrable_eval_mul hint₀ _
    have hintSub : Integrable (fun x : ℝ ↦ η * (f.eval x * w₁ x) - (GPoly φ ϱ f).eval x * w₀ x) :=
      hint1.sub hintG
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have h0L : Tendsto (fun t : ℝ ↦ φ.eval t * w₀ t * f.eval t) (𝓝[<] 0) (𝓝 (L₀ * f.eval 0)) :=
      hlim0_φ_left.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have h0R : Tendsto (fun t : ℝ ↦ φ.eval t * w₀ t * f.eval t) (𝓝[>] 0) (𝓝 (L₀ * f.eval 0)) :=
      hlim0_φ_right.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have hI := integral_univ_split_zero_of_hasDerivAt
      (fun x hx ↦ by
        simpa using
          hasDerivAt_system1_Hrel (rval := 0) f hx hw₀_left (by simpa using hrel_left x hx))
      (fun x hx ↦ by
        simpa using hasDerivAt_system1_Hrel (rval := 0) f hx hw₀_right
          (by simpa using hrel_right x hx))
      hintSub h0L h0R (system1_Hrel_tendsto_zero f hbot₀) (system1_Hrel_tendsto_zero f htop₀)
    rw [sub_self, integral_sub hint1 hintG, integral_const_mul] at hI
    exact sub_eq_zero.mp hI

/-- **Situation 2a (`Ioi 0` with Dirac masses `λ₀, λ₁`, equations (4.23)–(4.25))**:
integral-plus-Dirac functionals on `Ioi 0` satisfy System `(S₁)` under the ODE, relation, and
Dirac boundary conditions at `0⁺`. -/
theorem system1_of_Ioi_dirac
    {φ ϑ χ ϱ : ℝ[X]} (hφ_deg : φ.natDegree ≤ 1)
    {w₀ w₀' w₀'' w₁ : ℝ → ℝ} {η lam₀ lam₁ L₀ J₀ : ℝ}
    (hw₀ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₀' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀' (w₀'' x) x)
    (hint₀ : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w₀ x) (Ioi 0))
    (hint₁ : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w₁ x) (Ioi 0))
    (hlim0_φ : Tendsto (fun x : ℝ ↦ φ.eval x * w₀ x) (𝓝[>] 0) (𝓝 L₀))
    (hlim0_J :
      Tendsto (fun x : ℝ ↦ φ.eval x * w₀' x + (φ.derivative.eval x + ϑ.eval x) * w₀ x)
        (𝓝[>] 0) (𝓝 J₀))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * (φ.eval x * w₀' x)) atTop (𝓝 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ),
      φ.eval x * w₀'' x + (ϑ.eval x + 2 * φ.derivative.eval x) * w₀' x +
        (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0)
    (hrel : ∀ x ∈ Ioi (0 : ℝ),
      η * w₁ x = φ.eval x * w₀' x + (ϱ.eval x + φ.derivative.eval x) * w₀ x)
    (hlam0_φ : lam₀ * φ.eval 0 = 0)
    (hbc_deriv : L₀ + lam₀ * ϑ.eval 0 = 0)
    (hbc_val : J₀ + lam₀ * χ.eval 0 = 0)
    (hbc_rel : -L₀ + η * lam₁ - lam₀ * ϱ.eval 0 = 0) :
    let u₀ := diracIntegralFunctional (Ioi 0) w₀ hint₀ lam₀
    let u₁ := diracIntegralFunctional (Ioi 0) w₁ hint₁ lam₁
    (distributionalDeriv (distributionalDeriv (leftMulFunctional φ u₀)) +
        distributionalDeriv (leftMulFunctional ϑ u₀) + leftMulFunctional χ u₀ = 0) ∧
      η • u₁ = distributionalDeriv (leftMulFunctional φ u₀) + leftMulFunctional ϱ u₀ := by
  intro u₀ u₁
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system1_diff_eq_eval, LinearMap.zero_apply]
    simp only [u₀, diracIntegralFunctional_apply]
    have hintF : IntegrableOn (fun x : ℝ ↦ (FPoly φ ϑ χ f).eval x * w₀ x) (Ioi 0) :=
      integrableOn_eval_mul hint₀ _
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have hc_f' : ContinuousAt (fun x : ℝ ↦ f.derivative.eval x) 0 :=
      continuousAt_poly_eval f.derivative 0
    have h0R : Tendsto
        (fun t : ℝ ↦ φ.eval t * w₀ t * f.derivative.eval t -
          (φ.eval t * w₀' t + (φ.derivative.eval t + ϑ.eval t) * w₀ t) * f.eval t)
        (𝓝[>] 0) (𝓝 (L₀ * f.derivative.eval 0 - J₀ * f.eval 0)) :=
      (hlim0_φ.mul (hc_f'.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hlim0_J.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds))
    have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero
      (fun x hx ↦ by simpa using hasDerivAt_system1_H hφ_deg f hx hw₀ hw₀' (hode x hx))
      hintF h0R (system1_H_tendsto_zero f htop₀ htop₀')
    simp only [FPoly_eval] at hI ⊢
    linear_combination hI + (derivative (derivative f)).eval 0 * hlam0_φ -
      f.derivative.eval 0 * hbc_deriv + f.eval 0 * hbc_val
  · rw [LinearMap.smul_apply, smul_eq_mul, system1_relation_eval]
    simp only [u₀, u₁, diracIntegralFunctional_apply]
    have hint1 : IntegrableOn (fun x : ℝ ↦ η * (f.eval x * w₁ x)) (Ioi 0) :=
      (integrableOn_eval_mul hint₁ f).const_mul η
    have hintG : IntegrableOn (fun x : ℝ ↦ (GPoly φ ϱ f).eval x * w₀ x) (Ioi 0) :=
      integrableOn_eval_mul hint₀ _
    have hintSub : IntegrableOn
        (fun x : ℝ ↦ η * (f.eval x * w₁ x) - (GPoly φ ϱ f).eval x * w₀ x) (Ioi 0) :=
      hint1.sub hintG
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have h0R : Tendsto (fun t : ℝ ↦ φ.eval t * w₀ t * f.eval t) (𝓝[>] 0) (𝓝 (L₀ * f.eval 0)) :=
      hlim0_φ.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero
      (fun x hx ↦ by
        simpa using hasDerivAt_system1_Hrel (rval := 0) f hx hw₀ (by simpa using hrel x hx))
      hintSub h0R (system1_Hrel_tendsto_zero f htop₀)
    rw [integral_sub hint1 hintG, integral_const_mul] at hI
    simp only [GPoly_eval] at hI ⊢
    linear_combination hI + f.derivative.eval 0 * hlam0_φ + f.eval 0 * hbc_rel

end System1IBP

/-! ### 2. Real System `(S₂)` Integration-by-Parts Reductions -/

section System2IBP

private theorem hasDerivAt_system2_H
    {ϑ χ : ℝ[X]} {η : ℝ} {w₀ w₀' w₀'' : ℝ → ℝ} (f : ℝ[X])
    {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hw₀ : ∀ y ∈ s, HasDerivAt w₀ (w₀' y) y)
    (hw₀' : ∀ y ∈ s, HasDerivAt w₀' (w₀'' y) y)
    (hode : η * w₀'' x - ϑ.eval x * w₀' x - (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0) :
    HasDerivAt
      (fun t : ℝ ↦ η * w₀ t * f.derivative.eval t - (η * w₀' t - ϑ.eval t * w₀ t) * f.eval t)
      ((FPoly₂ η ϑ χ f).eval x * w₀ x) x := by
  have hdϑ : HasDerivAt (fun t ↦ ϑ.eval t) (ϑ.derivative.eval x) x := ϑ.hasDerivAt x
  have hdw₀ : HasDerivAt w₀ (w₀' x) x := hw₀ x hx
  have hdw₀' : HasDerivAt w₀' (w₀'' x) x := hw₀' x hx
  have hdf : HasDerivAt (fun t ↦ f.eval t) (f.derivative.eval x) x := f.hasDerivAt x
  have hdf' : HasDerivAt (fun t ↦ f.derivative.eval t) ((derivative (derivative f)).eval x) x :=
    f.derivative.hasDerivAt x
  have ht1 : HasDerivAt (fun t ↦ η * w₀ t * f.derivative.eval t)
      ((η * w₀' x) * f.derivative.eval x + η * w₀ x * (derivative (derivative f)).eval x) x :=
    (hdw₀.const_mul η).mul hdf'
  have hJ : HasDerivAt (fun t ↦ η * w₀' t - ϑ.eval t * w₀ t)
      (η * w₀'' x - (ϑ.derivative.eval x * w₀ x + ϑ.eval x * w₀' x)) x :=
    (hdw₀'.const_mul η).sub (hdϑ.mul hdw₀)
  convert ht1.sub (hJ.mul hdf) using 1
  rw [FPoly₂_eval]
  linear_combination f.eval x * hode

private theorem hasDerivAt_system2_Hrel
    {w₀ w₀' w₁ : ℝ → ℝ} (f : ℝ[X])
    {s : Set ℝ} {x : ℝ} (hx : x ∈ s)
    (hw₀ : ∀ y ∈ s, HasDerivAt w₀ (w₀' y) y)
    (hrel : w₁ x = -w₀' x) :
    HasDerivAt (fun t : ℝ ↦ w₀ t * f.eval t) (w₀ x * f.derivative.eval x - w₁ x * f.eval x) x := by
  have hdw₀ : HasDerivAt w₀ (w₀' x) x := hw₀ x hx
  have hdf : HasDerivAt (fun t ↦ f.eval t) (f.derivative.eval x) x := f.hasDerivAt x
  convert (hdw₀.mul hdf) using 1
  linear_combination -(f.eval x * hrel)

private theorem system2_H_tendsto_zero {ϑ : ℝ[X]} {η : ℝ} {w₀ w₀' : ℝ → ℝ} (f : ℝ[X])
    {F : Filter ℝ}
    (hF₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) F (𝓝 0))
    (hF₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀' x) F (𝓝 0)) :
    Tendsto
      (fun t : ℝ ↦ η * w₀ t * f.derivative.eval t - (η * w₀' t - ϑ.eval t * w₀ t) * f.eval t)
      F (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ (C η * f.derivative + ϑ * f).eval t * w₀ t) F (𝓝 0) :=
    tendsto_eval_mul_zero_of_pow hF₀ _
  have h2 : Tendsto (fun t : ℝ ↦ (C η * f).eval t * w₀' t) F (𝓝 0) :=
    tendsto_eval_mul_zero_of_pow hF₀' _
  have heq :
      (fun t : ℝ ↦ η * w₀ t * f.derivative.eval t - (η * w₀' t - ϑ.eval t * w₀ t) * f.eval t) =
      fun t : ℝ ↦ (C η * f.derivative + ϑ * f).eval t * w₀ t - (C η * f).eval t * w₀' t := by
    ext t
    simp only [eval_add, eval_mul, eval_C]
    ring
  rw [heq]
  simpa using h1.sub h2

/-- **Situation 1b (`ζ₀ = ζ₁ = 0`) on `ℝ`**: smooth `C²` weights `(w₀, w₁)` on `ℝ` satisfying
`η w₀'' - ϑ w₀' - (χ + ϑ') w₀ = 0` and `w₁ = -w₀'` yield a solution to System `(S₂)`. -/
theorem system2_of_smooth_univ
    {ϑ χ : ℝ[X]} {w₀ w₀' w₀'' w₁ : ℝ → ℝ} {η : ℝ}
    (hw₀ : ∀ x : ℝ, HasDerivAt w₀ (w₀' x) x)
    (hw₀' : ∀ x : ℝ, HasDerivAt w₀' (w₀'' x) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₀ x))
    (hint₁ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₁ x))
    (hbot₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀' x) atBot (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀' x) atTop (𝓝 0))
    (hode : ∀ x : ℝ,
      η * w₀'' x - ϑ.eval x * w₀' x - (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0)
    (hrel : ∀ x : ℝ, w₁ x = -w₀' x) :
    let u₀ := weightFunctional Set.univ w₀ (fun n ↦ (hint₀ n).integrableOn)
    let u₁ := weightFunctional Set.univ w₁ (fun n ↦ (hint₁ n).integrableOn)
    (η • distributionalDeriv (distributionalDeriv u₀) -
        distributionalDeriv (leftMulFunctional ϑ u₀) - leftMulFunctional χ u₀ = 0) ∧
      u₁ = -distributionalDeriv u₀ := by
  intro u₀ u₁
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system2_diff_eq_eval, LinearMap.zero_apply]
    simp only [u₀, weightFunctional_apply, setIntegral_univ]
    have hI := integral_of_hasDerivAt_of_tendsto
      (fun x ↦ hasDerivAt_system2_H f (Set.mem_univ x)
        (fun y _ ↦ hw₀ y) (fun y _ ↦ hw₀' y) (hode x))
      (integrable_eval_mul hint₀ _)
      (system2_H_tendsto_zero f hbot₀ hbot₀')
      (system2_H_tendsto_zero f htop₀ htop₀')
    simpa [sub_self] using hI
  · rw [LinearMap.neg_apply, distributionalDeriv_apply, neg_neg]
    simp only [u₀, u₁, weightFunctional_apply, setIntegral_univ]
    have hint_w₁ : Integrable (fun x : ℝ ↦ w₁ x * f.eval x) := by
      simpa [mul_comm] using integrable_eval_mul hint₁ f
    have hint_w₀f' : Integrable (fun x : ℝ ↦ w₀ x * f.derivative.eval x) := by
      simpa [mul_comm] using integrable_eval_mul hint₀ f.derivative
    have hI := integral_of_hasDerivAt_of_tendsto
      (fun x ↦ hasDerivAt_system2_Hrel f (Set.mem_univ x) (fun y _ ↦ hw₀ y) (hrel x))
      (hint_w₀f'.sub hint_w₁)
      (by simpa [mul_comm] using tendsto_eval_mul_zero_of_pow hbot₀ f)
      (by simpa [mul_comm] using tendsto_eval_mul_zero_of_pow htop₀ f)
    rw [sub_self, integral_sub hint_w₀f' hint_w₁] at hI
    rw [show ∫ x : ℝ, f.eval x * w₁ x = ∫ x : ℝ, w₁ x * f.eval x by
        congr 1; ext x; ring,
      show ∫ x : ℝ, f.derivative.eval x * w₀ x = ∫ x : ℝ, w₀ x * f.derivative.eval x by
        congr 1; ext x; ring]
    exact eq_of_sub_eq_zero (neg_eq_zero.mp (by linarith [hI]))

/-- **Situation 1b on `ℝ` split at `0`**: piecewise `C²` weights on `(-∞, 0)` and `(0, ∞)`
satisfying `(S₂)` ODE/relation solve System `(S₂)` if both `w₀` and `η w₀' - ϑ w₀` match limits
at `0⁻` and `0⁺`. -/
theorem system2_of_split_zero_univ
    {ϑ χ : ℝ[X]} {w₀ w₀' w₀'' w₁ : ℝ → ℝ} {η L₀ J₀ : ℝ}
    (hw₀_left : ∀ x ∈ Iio (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₀_right : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₀'_left : ∀ x ∈ Iio (0 : ℝ), HasDerivAt w₀' (w₀'' x) x)
    (hw₀'_right : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀' (w₀'' x) x)
    (hint₀ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₀ x))
    (hint₁ : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * w₁ x))
    (hlim0_left : Tendsto w₀ (𝓝[<] 0) (𝓝 L₀))
    (hlim0_right : Tendsto w₀ (𝓝[>] 0) (𝓝 L₀))
    (hlim0_J_left : Tendsto (fun x : ℝ ↦ η * w₀' x - ϑ.eval x * w₀ x) (𝓝[<] 0) (𝓝 J₀))
    (hlim0_J_right : Tendsto (fun x : ℝ ↦ η * w₀' x - ϑ.eval x * w₀ x) (𝓝[>] 0) (𝓝 J₀))
    (hbot₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atBot (𝓝 0))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (hbot₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀' x) atBot (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀' x) atTop (𝓝 0))
    (hode_left : ∀ x ∈ Iio (0 : ℝ),
      η * w₀'' x - ϑ.eval x * w₀' x - (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0)
    (hode_right : ∀ x ∈ Ioi (0 : ℝ),
      η * w₀'' x - ϑ.eval x * w₀' x - (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0)
    (hrel_left : ∀ x ∈ Iio (0 : ℝ), w₁ x = -w₀' x)
    (hrel_right : ∀ x ∈ Ioi (0 : ℝ), w₁ x = -w₀' x) :
    let u₀ := weightFunctional Set.univ w₀ (fun n ↦ (hint₀ n).integrableOn)
    let u₁ := weightFunctional Set.univ w₁ (fun n ↦ (hint₁ n).integrableOn)
    (η • distributionalDeriv (distributionalDeriv u₀) -
        distributionalDeriv (leftMulFunctional ϑ u₀) - leftMulFunctional χ u₀ = 0) ∧
      u₁ = -distributionalDeriv u₀ := by
  intro u₀ u₁
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system2_diff_eq_eval, LinearMap.zero_apply]
    simp only [u₀, weightFunctional_apply, setIntegral_univ]
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have hc_f' : ContinuousAt (fun x : ℝ ↦ f.derivative.eval x) 0 :=
      continuousAt_poly_eval f.derivative 0
    have h0L : Tendsto
        (fun t : ℝ ↦ η * w₀ t * f.derivative.eval t - (η * w₀' t - ϑ.eval t * w₀ t) * f.eval t)
        (𝓝[<] 0) (𝓝 (η * L₀ * f.derivative.eval 0 - J₀ * f.eval 0)) :=
      ((hlim0_left.const_mul η).mul (hc_f'.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hlim0_J_left.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds))
    have h0R : Tendsto
        (fun t : ℝ ↦ η * w₀ t * f.derivative.eval t - (η * w₀' t - ϑ.eval t * w₀ t) * f.eval t)
        (𝓝[>] 0) (𝓝 (η * L₀ * f.derivative.eval 0 - J₀ * f.eval 0)) :=
      ((hlim0_right.const_mul η).mul (hc_f'.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hlim0_J_right.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds))
    have hI := integral_univ_split_zero_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_system2_H f hx hw₀_left hw₀'_left (hode_left x hx))
      (fun x hx ↦ hasDerivAt_system2_H f hx hw₀_right hw₀'_right (hode_right x hx))
      (integrable_eval_mul hint₀ _) h0L h0R
      (system2_H_tendsto_zero f hbot₀ hbot₀') (system2_H_tendsto_zero f htop₀ htop₀')
    simpa [sub_self] using hI
  · rw [LinearMap.neg_apply, distributionalDeriv_apply, neg_neg]
    simp only [u₀, u₁, weightFunctional_apply, setIntegral_univ]
    have hint_w₁ : Integrable (fun x : ℝ ↦ w₁ x * f.eval x) := by
      simpa [mul_comm] using integrable_eval_mul hint₁ f
    have hint_w₀f' : Integrable (fun x : ℝ ↦ w₀ x * f.derivative.eval x) := by
      simpa [mul_comm] using integrable_eval_mul hint₀ f.derivative
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have h0L : Tendsto (fun t : ℝ ↦ w₀ t * f.eval t) (𝓝[<] 0) (𝓝 (L₀ * f.eval 0)) :=
      hlim0_left.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have h0R : Tendsto (fun t : ℝ ↦ w₀ t * f.eval t) (𝓝[>] 0) (𝓝 (L₀ * f.eval 0)) :=
      hlim0_right.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have hI := integral_univ_split_zero_of_hasDerivAt
      (fun x hx ↦ hasDerivAt_system2_Hrel f hx hw₀_left (hrel_left x hx))
      (fun x hx ↦ hasDerivAt_system2_Hrel f hx hw₀_right (hrel_right x hx))
      (hint_w₀f'.sub hint_w₁) h0L h0R
      (by simpa [mul_comm] using tendsto_eval_mul_zero_of_pow hbot₀ f)
      (by simpa [mul_comm] using tendsto_eval_mul_zero_of_pow htop₀ f)
    rw [sub_self, integral_sub hint_w₀f' hint_w₁] at hI
    rw [show ∫ x : ℝ, f.eval x * w₁ x = ∫ x : ℝ, w₁ x * f.eval x by
        congr 1; ext x; ring,
      show ∫ x : ℝ, f.derivative.eval x * w₀ x = ∫ x : ℝ, w₀ x * f.derivative.eval x by
        congr 1; ext x; ring]
    exact eq_of_sub_eq_zero (neg_eq_zero.mp (by linarith [hI]))

/-- **Situation 2b (`Ioi 0` with Dirac masses `λ₀, λ₁`, equations (4.26)–(4.27))**:
integral-plus-Dirac functionals on `Ioi 0` satisfy System `(S₂)` under the ODE, relation, and
Dirac boundary conditions at `0⁺`. -/
theorem system2_of_Ioi_dirac
    {ϑ χ : ℝ[X]} {w₀ w₀' w₀'' w₁ : ℝ → ℝ} {η lam₀ lam₁ L₀ J₀ : ℝ}
    (hw₀ : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀ (w₀' x) x)
    (hw₀' : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt w₀' (w₀'' x) x)
    (hint₀ : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w₀ x) (Ioi 0))
    (hint₁ : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ x ^ n * w₁ x) (Ioi 0))
    (hlim0 : Tendsto w₀ (𝓝[>] 0) (𝓝 L₀))
    (hlim0_J : Tendsto (fun x : ℝ ↦ η * w₀' x - ϑ.eval x * w₀ x) (𝓝[>] 0) (𝓝 J₀))
    (htop₀ : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀ x) atTop (𝓝 0))
    (htop₀' : ∀ n : ℕ, Tendsto (fun x : ℝ ↦ x ^ n * w₀' x) atTop (𝓝 0))
    (hode : ∀ x ∈ Ioi (0 : ℝ),
      η * w₀'' x - ϑ.eval x * w₀' x - (χ.eval x + ϑ.derivative.eval x) * w₀ x = 0)
    (hrel : ∀ x ∈ Ioi (0 : ℝ), w₁ x = -w₀' x)
    (hlam0_η : lam₀ * η = 0)
    (hbc_deriv : lam₀ * ϑ.eval 0 - η * L₀ = 0)
    (hbc_val : J₀ - lam₀ * χ.eval 0 = 0)
    (hbc_rel : L₀ + lam₁ = 0)
    (hbc_lam0 : lam₀ = 0) :
    let u₀ := diracIntegralFunctional (Ioi 0) w₀ hint₀ lam₀
    let u₁ := diracIntegralFunctional (Ioi 0) w₁ hint₁ lam₁
    (η • distributionalDeriv (distributionalDeriv u₀) -
        distributionalDeriv (leftMulFunctional ϑ u₀) - leftMulFunctional χ u₀ = 0) ∧
      u₁ = -distributionalDeriv u₀ := by
  intro u₀ u₁
  refine ⟨LinearMap.ext fun f ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · rw [system2_diff_eq_eval, LinearMap.zero_apply]
    simp only [u₀, diracIntegralFunctional_apply]
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have hc_f' : ContinuousAt (fun x : ℝ ↦ f.derivative.eval x) 0 :=
      continuousAt_poly_eval f.derivative 0
    have h0R : Tendsto
        (fun t : ℝ ↦ η * w₀ t * f.derivative.eval t - (η * w₀' t - ϑ.eval t * w₀ t) * f.eval t)
        (𝓝[>] 0) (𝓝 (η * L₀ * f.derivative.eval 0 - J₀ * f.eval 0)) :=
      ((hlim0.const_mul η).mul (hc_f'.tendsto.mono_left nhdsWithin_le_nhds)).sub
        (hlim0_J.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds))
    have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero
      (fun x hx ↦ hasDerivAt_system2_H f hx hw₀ hw₀' (hode x hx))
      (integrableOn_eval_mul hint₀ _) h0R (system2_H_tendsto_zero f htop₀ htop₀')
    simp only [FPoly₂_eval] at hI ⊢
    linear_combination hI + (derivative (derivative f)).eval 0 * hlam0_η +
      f.derivative.eval 0 * hbc_deriv + f.eval 0 * hbc_val
  · rw [LinearMap.neg_apply, distributionalDeriv_apply, neg_neg]
    simp only [u₀, u₁, diracIntegralFunctional_apply]
    have hint_w₁ : IntegrableOn (fun x : ℝ ↦ w₁ x * f.eval x) (Ioi 0) := by
      simpa [mul_comm] using integrableOn_eval_mul hint₁ f
    have hint_w₀f' : IntegrableOn (fun x : ℝ ↦ w₀ x * f.derivative.eval x) (Ioi 0) := by
      simpa [mul_comm] using integrableOn_eval_mul hint₀ f.derivative
    have hc_f : ContinuousAt (fun x : ℝ ↦ f.eval x) 0 := continuousAt_poly_eval f 0
    have h0R : Tendsto (fun t : ℝ ↦ w₀ t * f.eval t) (𝓝[>] 0) (𝓝 (L₀ * f.eval 0)) :=
      hlim0.mul (hc_f.tendsto.mono_left nhdsWithin_le_nhds)
    have hI := integral_Ioi_of_hasDerivAt_nhdsGT_zero
      (fun x hx ↦ hasDerivAt_system2_Hrel f hx hw₀ (hrel x hx))
      (hint_w₀f'.sub hint_w₁) h0R (by simpa [mul_comm] using tendsto_eval_mul_zero_of_pow htop₀ f)
    rw [integral_sub hint_w₀f' hint_w₁] at hI
    rw [show ∫ x in Ioi (0 : ℝ), f.eval x * w₁ x = ∫ x in Ioi (0 : ℝ), w₁ x * f.eval x by
        congr 1; ext x; ring,
      show ∫ x in Ioi (0 : ℝ), f.derivative.eval x * w₀ x =
          ∫ x in Ioi (0 : ℝ), w₀ x * f.derivative.eval x by
        congr 1; ext x; ring]
    linear_combination -hI + f.eval 0 * hbc_rel - f.derivative.eval 0 * hbc_lam0

end System2IBP

end Papers.arxiv_2212_11949

end
