module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patricia Díaz de Alba, Luisa Fermo,
   Federica Pes, Giuseppe Rodriguez, "Regularized minimal-norm solution of an overdetermined
   system of first kind integral equations", arXiv:2201.12054, https://arxiv.org/abs/2201.12054,
   DOI: https://doi.org/10.1007/s11075-022-01282-2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12054.MinimalNormMethod

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Collocation Examples and Section 5 Test Problem Setups

Formalization of Examples 3.2 and 3.3 and the Section 5
test-problem setups of *Regularized minimal-norm
solution of an overdetermined system of first kind integral equations* (P. Díaz de Alba, L. Fermo,
F. Pes, G. Rodriguez, `arXiv:2201.12054v1`).

## Main declarations

* Example 3.2 & Test Problem 1 (, `\eqref{ex1}`–`\eqref{eta2}`,
  ): `example1Kernel`, `example1ExactSol`, `example1Rhs`, `example1Eta1Deriv2`,
  `example1Eta2Deriv2`, `example1Eta1`, `example1Eta2`, `example1Fig1Nodes`, `test1Nodes`,
  `example1_integral_eq_zero`, `example1_integral_eq_one`, `example1_isContinuousSystemSolution`,
  `example1_homogenizer`, `example1_homogenizedExactSol`, `example1_homogenized_integral_zero`,
  `example1_homogenized_integral_one`, `blockRiesz_example1_zero_deriv2`,
  `blockRiesz_example1_zero_apply`, `blockRiesz_example1_one_deriv2`,
  `blockRiesz_example1_one_apply`, `posDef_blockGramMatrix_example1_singleNode`,
  `posDef_blockGramMatrix_example1_one`.
* Example 3.3 & Test Problem 2 (, `\eqref{sysbaart}`–`\eqref{eta2ex2}`,
  ): `baartKernel`, `baartExactSol`, `baartRhs`, `baartEta2Deriv2`, `baartEta2`,
  `test2Nodes`, `integrableOn_baartKernel`, `baart_integral_eq_zero`, `baart_integral_eq_one`,
  `baart_isContinuousSystemSolution`, `blockRiesz_baart_one_deriv2`, `blockRiesz_baart_one_apply`,
  `testProblems_isDiscreteSystemSolution`.

## Source correspondence & errata

Corresponds to  (lines 647–718),  (lines 720–752),
 (lines 1200–1223), and  (lines 1301–1314) of
`paperarxiv2.tex` (`arXiv:2201.12054v1`). Zero source discrepancies.
-/

public noncomputable section

open MeasureTheory Set Filter DirichletCurvature Real
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2201_12054

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {d d' z : ℝ} (hd : HasDerivAt g d z)
    (hfg : ∀ y, g y = f y) (hdd : d = d') : HasDerivAt f d' z :=
  (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (hfg y).symm)).congr_deriv hdd

private lemma eq_zero_of_hasDerivWithinAt_zero_Icc {a b : ℝ} (hab : a < b)
    {F F' : ℝ → ℝ} (hF0 : ∀ t ∈ Icc a b, F t = 0)
    (hF' : ∀ t ∈ Icc a b, HasDerivWithinAt F (F' t) (Icc a b) t) :
    ∀ t ∈ Icc a b, F' t = 0 := fun t ht ↦ by
  have h0 := (hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr (fun s hs ↦ hF0 s hs) (hF0 t ht)
  simpa using DFunLike.congr_fun ((uniqueDiffOn_Icc hab t ht).eq (hF' t ht) h0) 1

private lemma log_four_eq_two_mul_log_two : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num

/-! ### Section 3, Example 3.2 and Test Problem 1 -/

section Example1

/-- Two-equation kernel family `k_0(x, t) = x / (t + 1)` and `k_1(x, t) = cos(x t)` on `[0, 1]`
(`\eqref{ex1}`). -/
def example1Kernel : Fin 2 → ℝ → ℝ → ℝ
  | ⟨0, _⟩, x, t => x / (t + 1)
  | ⟨1, _⟩, x, t => Real.cos (x * t)

@[simp] theorem example1Kernel_zero (x t : ℝ) : example1Kernel 0 x t = x / (t + 1) := by rfl
@[simp] theorem example1Kernel_one (x t : ℝ) : example1Kernel 1 x t = Real.cos (x * t) := by rfl

/-- Exact solution `f(t) = t^2 + 1` of Example 3.2 (`\eqref{ex1}`, line 659). -/
def example1ExactSol (t : ℝ) : ℝ := t ^ 2 + 1
theorem example1ExactSol_def (t : ℝ) : example1ExactSol t = t ^ 2 + 1 := by rfl
@[simp] theorem example1ExactSol_apply (t : ℝ) : example1ExactSol t = t ^ 2 + 1 := by rfl

/-- Right-hand side family `g_0(x) = x (log 4 - 1 / 2)` and
`g_1(x) = (2 / x^3) (x cos x + (x^2 - 1) sin x)` of Example 3.2 (`\eqref{ex1}`). -/
def example1Rhs : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, x => x * (Real.log 4 - 1 / 2)
  | ⟨1, _⟩, x => (2 / x ^ 3) * (x * Real.cos x + (x ^ 2 - 1) * Real.sin x)

@[simp] theorem example1Rhs_zero (x : ℝ) : example1Rhs 0 x = x * (Real.log 4 - 1 / 2) := by rfl
@[simp] theorem example1Rhs_one (x : ℝ) :
    example1Rhs 1 x = (2 / x ^ 3) * (x * Real.cos x + (x ^ 2 - 1) * Real.sin x) := by rfl

/-- Closed-form second derivative `η_{1, i}''(z)` for the first equation (`\eqref{eta1S}`). -/
def example1Eta1Deriv2 (xi z : ℝ) : ℝ :=
  xi * ((1 - z) * Real.log (1 + z) - z * Real.log (4 / (1 + z) ^ 2))

theorem example1Eta1Deriv2_def (xi z : ℝ) :
    example1Eta1Deriv2 xi z =
      xi * ((1 - z) * Real.log (1 + z) - z * Real.log (4 / (1 + z) ^ 2)) := by rfl

/-- Closed-form second derivative `η_{2, i}''(z)` for the second equation (`\eqref{eta2S}`). -/
def example1Eta2Deriv2 (xi z : ℝ) : ℝ :=
  (1 / xi ^ 2) * (z * Real.cos xi - Real.cos (xi * z) - z + 1)

theorem example1Eta2Deriv2_def (xi z : ℝ) :
    example1Eta2Deriv2 xi z =
      (1 / xi ^ 2) * (z * Real.cos xi - Real.cos (xi * z) - z + 1) := by rfl

/-- Closed-form Riesz representer `η_{1, i}(y)` for the first equation (`\eqref{eta1}`). -/
def example1Eta1 (xi y : ℝ) : ℝ :=
  (xi / 36) * (6 * (1 + y) ^ 3 * Real.log (1 + y) -
    y * (y ^ 2 * (5 + 12 * Real.log 2) + 15 * y + 4 * (9 * Real.log 2 - 5)))

theorem example1Eta1_def (xi y : ℝ) :
    example1Eta1 xi y = (xi / 36) * (6 * (1 + y) ^ 3 * Real.log (1 + y) -
      y * (y ^ 2 * (5 + 12 * Real.log 2) + 15 * y + 4 * (9 * Real.log 2 - 5))) := by rfl

/-- Closed-form Riesz representer `η_{2, i}(y)` for the second equation (`\eqref{eta2}`). -/
def example1Eta2 (xi y : ℝ) : ℝ :=
  (y * (y - 1) / (6 * xi ^ 2)) * ((y + 1) * Real.cos xi - y + 2) +
    (1 / xi ^ 4) * (y * (1 - Real.cos xi) - 1 + Real.cos (xi * y))

theorem example1Eta2_def (xi y : ℝ) :
    example1Eta2 xi y = (y * (y - 1) / (6 * xi ^ 2)) * ((y + 1) * Real.cos xi - y + 2) +
      (1 / xi ^ 4) * (y * (1 - Real.cos xi) - 1 + Real.cos (xi * y)) := by rfl

/-- Five-node collocation grid `x_i = 0.1 + 0.2 i` (`0 ≤ i < 5`) plotted in Figure 1 (line 714). -/
def example1Fig1Nodes (_ℓ : Fin 2) (i : Fin 5) : ℝ := 0.1 + 0.2 * (i : ℝ)
@[simp] theorem example1Fig1Nodes_apply (ℓ : Fin 2) (i : Fin 5) :
    example1Fig1Nodes ℓ i = 0.1 + 0.2 * (i : ℝ) := by rfl

/-- Collocation node grid `x_{ℓ, i} = 0.1 + 0.9 i / (n - 1)` of Test Problem 1 (line 1205). -/
def test1Nodes (n : ℕ) (_ℓ : Fin 2) (i : Fin n) : ℝ := 0.1 + 0.9 * (i : ℝ) / ((n : ℝ) - 1)
@[simp] theorem test1Nodes_apply (n : ℕ) (ℓ : Fin 2) (i : Fin n) :
    test1Nodes n ℓ i = 0.1 + 0.9 * (i : ℝ) / ((n : ℝ) - 1) := by rfl

/-- Every Test Problem 1 node lies in `(0, 1]` when `2 ≤ n` (lines 1204–1205). -/
theorem test1Nodes_mem_Ioc {n : ℕ} (hn : 2 ≤ n) (ℓ : Fin 2) (i : Fin n) :
    test1Nodes n ℓ i ∈ Ioc 0 1 := by
  rw [test1Nodes_apply, mem_Ioc]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  have hi1 : (i : ℝ) ≤ (n : ℝ) - 1 := by
    linarith [show (i.val + 1 : ℝ) ≤ n by exact_mod_cast i.isLt]
  have hdiv0 := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.9) (Nat.cast_nonneg i)) hn1.le
  have hdiv1 : 0.9 * (i : ℝ) / ((n : ℝ) - 1) ≤ 0.9 := by rw [div_le_iff₀ hn1]; linarith
  exact ⟨by linarith, by linarith⟩

theorem test1Nodes_ne_zero {n : ℕ} (hn : 2 ≤ n) (ℓ : Fin 2) (i : Fin n) :
    test1Nodes n ℓ i ≠ 0 := (test1Nodes_mem_Ioc hn ℓ i).1.ne'

/-- Continuity of `example1Kernel ℓ x` on `[0, 1]`. -/
theorem continuousOn_example1Kernel (ℓ : Fin 2) (x : ℝ) :
    ContinuousOn (example1Kernel ℓ x) (Icc 0 1) := by
  fin_cases ℓ
  · change ContinuousOn (fun t ↦ x / (t + 1)) (Icc 0 1)
    exact continuousOn_const.div (by fun_prop) fun t ht ↦ by linarith [ht.1]
  · change ContinuousOn (fun t ↦ Real.cos (x * t)) (Icc 0 1); fun_prop

/-- Integrability of `example1Kernel ℓ (x ℓ i)` on `[0, 1]` for any node family `x`. -/
theorem integrableOn_example1Kernel {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (ℓ : Fin 2) (i : Fin (n ℓ)) : IntegrableOn (example1Kernel ℓ (x ℓ i)) (Icc 0 1) :=
  (continuousOn_example1Kernel ℓ (x ℓ i)).integrableOn_compact isCompact_Icc

/-- First exact integral identity of Example 3.2 (`\eqref{ex1}`). -/
theorem example1_integral_eq_zero (x : ℝ) :
    (∫ t in (0 : ℝ)..1, example1Kernel 0 x t * example1ExactSol t) = example1Rhs 0 x := by
  simp only [example1Kernel_zero, example1ExactSol_apply, example1Rhs_zero]
  let P : ℝ → ℝ := fun t ↦ x * (t ^ 2 / 2 - t + 2 * Real.log (t + 1))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt P (x / (t + 1) * (t ^ 2 + 1)) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    have hy := hasDerivAt_id' t
    exact hasDerivAt_of_eq (((((hy.pow 2).div_const 2).sub hy).add
      (((hy.add_const 1).log ht1).const_mul 2)).const_mul x) (fun _ ↦ rfl)
      (by dsimp; field_simp [ht1]; ring)
  have hint : IntervalIntegrable (fun t ↦ x / (t + 1) * (t ^ 2 + 1)) volume 0 1 :=
    ((continuousOn_const.div (by fun_prop) fun t (ht : t ∈ Icc (0 : ℝ) 1) ↦ by
      linarith [ht.1]).mul (by fun_prop)).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [P, zero_add, Real.log_one, log_four_eq_two_mul_log_two]; ring

/-- Second exact integral identity of Example 3.2 (`\eqref{ex1}`). -/
theorem example1_integral_eq_one {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (0 : ℝ)..1, example1Kernel 1 x t * example1ExactSol t) = example1Rhs 1 x := by
  simp only [example1Kernel_one, example1ExactSol_apply, example1Rhs_one]
  let P : ℝ → ℝ := fun t ↦ ((t ^ 2 + 1) * Real.sin (x * t)) / x +
    (2 * t * Real.cos (x * t)) / x ^ 2 - (2 * Real.sin (x * t)) / x ^ 3
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt P (Real.cos (x * t) * (t ^ 2 + 1)) t := by
    intro t _
    have hy := hasDerivAt_id' t
    have hxt := hy.const_mul x
    exact hasDerivAt_of_eq ((((((hy.pow 2).add_const 1).mul hxt.sin).div_const x).add
      (((hy.const_mul 2).mul hxt.cos).div_const (x ^ 2))).sub
      ((hxt.sin.const_mul 2).div_const (x ^ 3))) (fun _ ↦ rfl) (by dsimp; field_simp [hx]; ring)
  have hint : IntervalIntegrable (fun t ↦ Real.cos (x * t) * (t ^ 2 + 1)) volume 0 1 :=
    (by fun_prop : Continuous fun t ↦ Real.cos (x * t) * (t ^ 2 + 1)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [P, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]; field_simp [hx]; ring

/-- Combined exact integral identity of Example 3.2 for both equations (`x ≠ 0`). -/
theorem example1_integral_eq (ℓ : Fin 2) {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (0 : ℝ)..1, example1Kernel ℓ x t * example1ExactSol t) = example1Rhs ℓ x := by
  fin_cases ℓ
  · exact example1_integral_eq_zero x
  · exact example1_integral_eq_one hx

/-- `example1ExactSol` solves the continuous two-equation boundary-value system of Example 3.2 on
`[c, 1]` for every `c > 0` (`\eqref{ex1}`). -/
theorem example1_isContinuousSystemSolution {c : ℝ} (hc : 0 < c) :
    IsContinuousSystemSolution 0 1 1 2 (fun _ ↦ c) (fun _ ↦ 1)
      example1Kernel example1Rhs example1ExactSol := by
  rw [isContinuousSystemSolution_iff]
  exact ⟨by norm_num, by norm_num, fun ℓ _ hx ↦ example1_integral_eq ℓ (lt_of_lt_of_le hc hx.1).ne'⟩

/-- Affine homogenizer `γ(t) = t + 1` for Example 3.2 (line 662). -/
theorem example1_homogenizer (t : ℝ) : homogenizer 0 1 1 2 t = t + 1 := by
  rw [homogenizer_def]; ring

/-- Homogenized exact solution `ξ(t) = f(t) - γ(t) = t^2 - t` for Example 3.2 (line 675). -/
theorem example1_homogenizedExactSol (t : ℝ) :
    example1ExactSol t - homogenizer 0 1 1 2 t = t ^ 2 - t := by
  rw [example1ExactSol_apply, example1_homogenizer]; ring

/-- First homogenized integral identity and homogenized RHS of Example 3.2 (lines 668–669). -/
theorem example1_homogenized_integral_zero (x : ℝ) :
    (∫ t in (0 : ℝ)..1, example1Kernel 0 x t * (example1ExactSol t - homogenizer 0 1 1 2 t)) =
      x * (Real.log 4 - 3 / 2) ∧
    homogenizedRhs 0 1 1 2 (example1Kernel 0) (example1Rhs 0) x =
      x * (Real.log 4 - 3 / 2) := by
  have hγ : (∫ t in (0 : ℝ)..1, example1Kernel 0 x t * homogenizer 0 1 1 2 t) = x := by
    have hcongr : EqOn (fun t ↦ example1Kernel 0 x t * homogenizer 0 1 1 2 t)
        (fun _ ↦ x) (uIcc 0 1) := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; dsimp
      rw [example1Kernel_zero, example1_homogenizer, div_mul_cancel₀ x (by linarith [ht.1])]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]; simp
  have hkf : IntervalIntegrable (fun t ↦ example1Kernel 0 x t * example1ExactSol t) volume 0 1 := by
    change IntervalIntegrable (fun t ↦ example1Kernel 0 x t * (t ^ 2 + 1)) volume 0 1
    exact ((continuousOn_example1Kernel 0 x).mul (by fun_prop)).intervalIntegrable_of_Icc
      zero_le_one
  have hkγ : IntervalIntegrable (fun t ↦ example1Kernel 0 x t * homogenizer 0 1 1 2 t)
      volume 0 1 := by
    rw [show homogenizer 0 1 1 2 = fun s ↦ s + 1 from funext example1_homogenizer]
    exact ((continuousOn_example1Kernel 0 x).mul (by fun_prop)).intervalIntegrable_of_Icc
      zero_le_one
  have hrhs : homogenizedRhs 0 1 1 2 (example1Kernel 0) (example1Rhs 0) x =
      x * (Real.log 4 - 3 / 2) := by rw [homogenizedRhs_def, example1Rhs_zero, hγ]; ring
  exact ⟨(((integral_eq_iff_homogenized zero_lt_one 1 2 hkf hkγ).mp
    ⟨by norm_num, by norm_num, example1_integral_eq_zero x⟩).2.2).trans hrhs, hrhs⟩

/-- Second homogenized integral identity and homogenized RHS of Example 3.2 (lines 671–672). -/
theorem example1_homogenized_integral_one {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (0 : ℝ)..1, example1Kernel 1 x t * (example1ExactSol t - homogenizer 0 1 1 2 t)) =
      (1 / x ^ 2) * (Real.cos x + 1 - 2 * Real.sin x / x) ∧
    homogenizedRhs 0 1 1 2 (example1Kernel 1) (example1Rhs 1) x =
      (1 / x ^ 2) * (Real.cos x + 1 - 2 * Real.sin x / x) := by
  have hkγ : IntervalIntegrable (fun t ↦ example1Kernel 1 x t * homogenizer 0 1 1 2 t)
      volume 0 1 := by
    rw [show (fun t ↦ example1Kernel 1 x t * homogenizer 0 1 1 2 t) =
      fun t ↦ Real.cos (x * t) * (t + 1) by ext t; rw [example1Kernel_one, example1_homogenizer]]
    exact (by fun_prop : Continuous fun t ↦ Real.cos (x * t) * (t + 1)).intervalIntegrable 0 1
  have hγ : (∫ t in (0 : ℝ)..1, example1Kernel 1 x t * homogenizer 0 1 1 2 t) =
      2 * Real.sin x / x + (Real.cos x - 1) / x ^ 2 := by
    let Q : ℝ → ℝ := fun t ↦ ((t + 1) * Real.sin (x * t)) / x + Real.cos (x * t) / x ^ 2
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt Q (example1Kernel 1 x t * homogenizer 0 1 1 2 t) t := fun t _ ↦ by
      rw [example1Kernel_one, example1_homogenizer]
      have hy := hasDerivAt_id' t
      have hxt := hy.const_mul x
      exact hasDerivAt_of_eq ((((hy.add_const 1).mul hxt.sin).div_const x).add
        (hxt.cos.div_const (x ^ 2))) (fun _ ↦ rfl) (by field_simp [hx]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hkγ]
    simp only [Q, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]; field_simp [hx]; ring
  have hkf : IntervalIntegrable (fun t ↦ example1Kernel 1 x t * example1ExactSol t) volume 0 1 :=
    (by fun_prop : Continuous fun t ↦ Real.cos (x * t) * (t ^ 2 + 1)).intervalIntegrable 0 1
  have hrhs : homogenizedRhs 0 1 1 2 (example1Kernel 1) (example1Rhs 1) x =
      (1 / x ^ 2) * (Real.cos x + 1 - 2 * Real.sin x / x) := by
    rw [homogenizedRhs_def, example1Rhs_one, hγ]; field_simp [hx]; ring
  exact ⟨(((integral_eq_iff_homogenized zero_lt_one 1 2 hkf hkγ).mp
    ⟨by norm_num, by norm_num, example1_integral_eq_one hx⟩).2.2).trans hrhs, hrhs⟩

/-! #### Closed-form BVP derivatives and Riesz representers for Example 3.2 -/

private def example1Eta1Deriv1 (xi y : ℝ) : ℝ :=
  (xi / 36) * (18 * (1 + y) ^ 2 * Real.log (1 + y) -
    (9 + 36 * Real.log 2) * y ^ 2 - 18 * y + (26 - 36 * Real.log 2))

private def example1Eta1Deriv3 (xi z : ℝ) : ℝ := xi * (Real.log (1 + z) + 1 - 2 * Real.log 2)

private lemma example1Eta1Deriv2_eq_simplified {z : ℝ} (hz : 0 < 1 + z) (xi : ℝ) :
    example1Eta1Deriv2 xi z = xi * ((1 + z) * Real.log (1 + z) - 2 * Real.log 2 * z) := by
  rw [example1Eta1Deriv2_def, Real.log_div (by norm_num) (pow_ne_zero 2 hz.ne'),
    log_four_eq_two_mul_log_two, Real.log_pow]
  push_cast; ring

/-- Endpoint vanishing of `example1Eta1Deriv2` and `example1Eta1` at `0` and `1` (lines 701–705). -/
theorem example1Eta1_boundary (xi : ℝ) :
    example1Eta1Deriv2 xi 0 = 0 ∧ example1Eta1Deriv2 xi 1 = 0 ∧
      example1Eta1 xi 0 = 0 ∧ example1Eta1 xi 1 = 0 :=
  ⟨by rw [example1Eta1Deriv2_def]; simp,
    by rw [example1Eta1Deriv2_def, show (4 : ℝ) / (1 + 1) ^ 2 = 1 by norm_num, Real.log_one]; ring,
    by rw [example1Eta1_def]; simp,
    by rw [example1Eta1_def, show (1 : ℝ) + 1 = 2 by norm_num]; ring⟩

private lemma hasDerivWithinAt_example1_zero_chain (xi : ℝ) {z : ℝ} (hz : z ∈ Icc 0 1) :
    HasDerivWithinAt (example1Eta1 xi) (example1Eta1Deriv1 xi z) (Icc 0 1) z ∧
      HasDerivWithinAt (example1Eta1Deriv1 xi) (example1Eta1Deriv2 xi z) (Icc 0 1) z ∧
      HasDerivWithinAt (example1Eta1Deriv2 xi) (example1Eta1Deriv3 xi z) (Icc 0 1) z ∧
      HasDerivWithinAt (example1Eta1Deriv3 xi) (example1Kernel 0 xi z) (Icc 0 1) z := by
  have hz1 : 1 + z ≠ 0 := by linarith [hz.1]
  have hzpos : 0 < 1 + z := by linarith [hz.1]
  have hy := hasDerivAt_id' z
  have h1y := hy.const_add 1
  have hlog := h1y.log hz1
  have hd1 : HasDerivAt (example1Eta1 xi) (example1Eta1Deriv1 xi z) z :=
    hasDerivAt_of_eq (((((h1y.pow 3).const_mul 6).mul hlog).sub
      (hy.mul ((((hy.pow 2).mul_const (5 + 12 * Real.log 2)).add
        (hy.const_mul 15)).add_const (4 * (9 * Real.log 2 - 5))))).const_mul (xi / 36))
      (fun y ↦ (example1Eta1_def xi y).symm)
      (by simp only [example1Eta1Deriv1]; dsimp; field_simp [hz1]; ring)
  have hd2 : HasDerivAt (example1Eta1Deriv1 xi) (example1Eta1Deriv2 xi z) z :=
    hasDerivAt_of_eq ((((((h1y.pow 2).const_mul 18).mul hlog).sub
      ((hy.pow 2).const_mul (9 + 36 * Real.log 2))).sub
      (hy.const_mul 18) |>.add_const (26 - 36 * Real.log 2)).const_mul (xi / 36)) (fun _ ↦ rfl)
      (by rw [example1Eta1Deriv2_eq_simplified hzpos xi]; dsimp; field_simp [hz1]; ring)
  have hd3 : HasDerivWithinAt (example1Eta1Deriv2 xi) (example1Eta1Deriv3 xi z) (Icc 0 1) z := by
    have hS : HasDerivAt (fun y ↦ xi * ((1 + y) * Real.log (1 + y) - 2 * Real.log 2 * y))
        (example1Eta1Deriv3 xi z) z :=
      hasDerivAt_of_eq (((h1y.mul hlog).sub (hy.const_mul (2 * Real.log 2))).const_mul xi)
        (fun _ ↦ rfl) (by simp only [example1Eta1Deriv3]; field_simp [hz1])
    exact hS.hasDerivWithinAt.congr
      (fun _ hy' ↦ example1Eta1Deriv2_eq_simplified (by linarith [hy'.1]) xi)
      (example1Eta1Deriv2_eq_simplified hzpos xi)
  have hd4 : HasDerivAt (example1Eta1Deriv3 xi) (example1Kernel 0 xi z) z :=
    hasDerivAt_of_eq (((hlog.add_const 1).sub_const (2 * Real.log 2)).const_mul xi) (fun _ ↦ rfl)
      (by rw [example1Kernel_zero]; field_simp [hz1, show z + 1 ≠ 0 by linarith [hz.1]]; ring)
  exact ⟨hd1.hasDerivWithinAt, hd2.hasDerivWithinAt, hd3, hd4.hasDerivWithinAt⟩

private lemma blockRiesz_example1_zero_bvp {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (example1Kernel ℓ (x ℓ i)) (Icc 0 1))
    (i : Fin (n 0)) :
    (∀ z ∈ Icc 0 1, (blockRiesz 0 1 zero_lt_one example1Kernel x hk 0 i).deriv2 z =
      example1Eta1Deriv2 (x 0 i) z) ∧
    ∀ y : Icc 0 1, blockRiesz 0 1 zero_lt_one example1Kernel x hk 0 i y =
      example1Eta1 (x 0 i) y := by
  obtain ⟨hH0, hH1, hE0, hE1⟩ := example1Eta1_boundary (x 0 i)
  exact blockRiesz_deriv2_and_apply_eq_of_bvp zero_lt_one example1Kernel x hk 0 i hH0 hH1
    (fun _ ht ↦ (hasDerivWithinAt_example1_zero_chain (x 0 i) ht).2.2.1)
    (fun _ ht ↦ (hasDerivWithinAt_example1_zero_chain (x 0 i) ht).2.2.2)
    (continuousOn_example1Kernel 0 (x 0 i)) hE0 hE1
    (fun _ hy ↦ (hasDerivWithinAt_example1_zero_chain (x 0 i) hy).1)
    (fun _ hy ↦ (hasDerivWithinAt_example1_zero_chain (x 0 i) hy).2.1)

/-- Closed-form Riesz second derivative `η_{1, i}''(z)` for equation 1 (`\eqref{eta1S}`). -/
theorem blockRiesz_example1_zero_deriv2 {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (example1Kernel ℓ (x ℓ i)) (Icc 0 1))
    (i : Fin (n 0)) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (blockRiesz 0 1 zero_lt_one example1Kernel x hk 0 i).deriv2 z =
      example1Eta1Deriv2 (x 0 i) z := (blockRiesz_example1_zero_bvp x hk i).1 z hz

/-- Closed-form Riesz representer `η_{1, i}(y)` for equation 1 (`\eqref{eta1}`). -/
theorem blockRiesz_example1_zero_apply {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (example1Kernel ℓ (x ℓ i)) (Icc 0 1))
    (i : Fin (n 0)) (y : Icc 0 1) :
    blockRiesz 0 1 zero_lt_one example1Kernel x hk 0 i y = example1Eta1 (x 0 i) y :=
  (blockRiesz_example1_zero_bvp x hk i).2 y

private def example1Eta2Deriv1 (xi y : ℝ) : ℝ :=
  ((3 * y ^ 2 - 1) * Real.cos xi - 3 * y ^ 2 + 6 * y - 2) / (6 * xi ^ 2) +
    (1 - Real.cos xi - xi * Real.sin (xi * y)) / xi ^ 4

private def example1Eta2Deriv3 (xi z : ℝ) : ℝ :=
  (Real.cos xi + xi * Real.sin (xi * z) - 1) / xi ^ 2

/-- Endpoint vanishing of `example1Eta2Deriv2` and `example1Eta2` at `0` and `1` for `xi ≠ 0`
(lines 701–705). -/
theorem example1Eta2_boundary {xi : ℝ} (hxi : xi ≠ 0) :
    example1Eta2Deriv2 xi 0 = 0 ∧ example1Eta2Deriv2 xi 1 = 0 ∧
      example1Eta2 xi 0 = 0 ∧ example1Eta2 xi 1 = 0 :=
  ⟨by rw [example1Eta2Deriv2_def]; simp,
    by rw [example1Eta2Deriv2_def, mul_one]; field_simp [hxi]; ring,
    by rw [example1Eta2_def]; simp,
    by rw [example1Eta2_def, mul_one]; field_simp [hxi]; ring⟩

private lemma hasDerivAt_example1_one_chain {xi : ℝ} (hxi : xi ≠ 0) (z : ℝ) :
    HasDerivAt (example1Eta2 xi) (example1Eta2Deriv1 xi z) z ∧
      HasDerivAt (example1Eta2Deriv1 xi) (example1Eta2Deriv2 xi z) z ∧
      HasDerivAt (example1Eta2Deriv2 xi) (example1Eta2Deriv3 xi z) z ∧
      HasDerivAt (example1Eta2Deriv3 xi) (example1Kernel 1 xi z) z := by
  have hy := hasDerivAt_id' z
  have hlin := hy.const_mul xi
  have hd1 : HasDerivAt (example1Eta2 xi) (example1Eta2Deriv1 xi z) z :=
    hasDerivAt_of_eq ((((hy.mul (hy.sub_const 1)).div_const (6 * xi ^ 2)).mul
      (((hy.add_const 1).mul_const (Real.cos xi)).sub hy |>.add_const 2)).add
      ((((hy.mul_const (1 - Real.cos xi)).sub_const 1).add hlin.cos).const_mul (1 / xi ^ 4)))
      (fun y ↦ (example1Eta2_def xi y).symm)
      (by simp only [example1Eta2Deriv1]; dsimp; field_simp [hxi]; ring)
  have hd2 : HasDerivAt (example1Eta2Deriv1 xi) (example1Eta2Deriv2 xi z) z :=
    hasDerivAt_of_eq ((((((((hy.pow 2).const_mul 3).sub_const 1).mul_const (Real.cos xi)).sub
      ((hy.pow 2).const_mul 3)).add (hy.const_mul 6) |>.sub_const 2).div_const (6 * xi ^ 2)).add
      (((hasDerivAt_const z (1 - Real.cos xi)).sub (hlin.sin.const_mul xi)).div_const (xi ^ 4)))
      (fun _ ↦ rfl) (by rw [example1Eta2Deriv2_def]; dsimp; field_simp [hxi]; ring)
  have hd3 : HasDerivAt (example1Eta2Deriv2 xi) (example1Eta2Deriv3 xi z) z :=
    hasDerivAt_of_eq (((((hy.mul_const (Real.cos xi)).sub hlin.cos).sub hy |>.add_const
      1)).const_mul (1 / xi ^ 2)) (fun y ↦ (example1Eta2Deriv2_def xi y).symm)
      (by simp only [example1Eta2Deriv3]; field_simp [hxi]; ring)
  have hd4 : HasDerivAt (example1Eta2Deriv3 xi) (example1Kernel 1 xi z) z :=
    hasDerivAt_of_eq ((((hasDerivAt_const z (Real.cos xi)).add (hlin.sin.const_mul xi)).sub_const
      1).div_const (xi ^ 2)) (fun _ ↦ rfl) (by rw [example1Kernel_one]; field_simp [hxi]; ring)
  exact ⟨hd1, hd2, hd3, hd4⟩

private lemma blockRiesz_example1_one_bvp {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (example1Kernel ℓ (x ℓ i)) (Icc 0 1))
    (i : Fin (n 1)) (hxi : x 1 i ≠ 0) :
    (∀ z ∈ Icc 0 1, (blockRiesz 0 1 zero_lt_one example1Kernel x hk 1 i).deriv2 z =
      example1Eta2Deriv2 (x 1 i) z) ∧
    ∀ y : Icc 0 1, blockRiesz 0 1 zero_lt_one example1Kernel x hk 1 i y =
      example1Eta2 (x 1 i) y := by
  obtain ⟨hH0, hH1, hE0, hE1⟩ := example1Eta2_boundary hxi
  exact blockRiesz_deriv2_and_apply_eq_of_bvp zero_lt_one example1Kernel x hk 1 i hH0 hH1
    (fun t _ ↦ (hasDerivAt_example1_one_chain hxi t).2.2.1.hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_example1_one_chain hxi t).2.2.2.hasDerivWithinAt)
    (continuousOn_example1Kernel 1 (x 1 i)) hE0 hE1
    (fun y _ ↦ (hasDerivAt_example1_one_chain hxi y).1.hasDerivWithinAt)
    (fun y _ ↦ (hasDerivAt_example1_one_chain hxi y).2.1.hasDerivWithinAt)

/-- Closed-form Riesz second derivative `η_{2, i}''(z)` for equation 2 (`\eqref{eta2S}`). -/
theorem blockRiesz_example1_one_deriv2 {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (example1Kernel ℓ (x ℓ i)) (Icc 0 1))
    (i : Fin (n 1)) (hxi : x 1 i ≠ 0) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (blockRiesz 0 1 zero_lt_one example1Kernel x hk 1 i).deriv2 z =
      example1Eta2Deriv2 (x 1 i) z := (blockRiesz_example1_one_bvp x hk i hxi).1 z hz

/-- Closed-form Riesz representer `η_{2, i}(y)` for equation 2 (`\eqref{eta2}`). -/
theorem blockRiesz_example1_one_apply {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (example1Kernel ℓ (x ℓ i)) (Icc 0 1))
    (i : Fin (n 1)) (hxi : x 1 i ≠ 0) (y : Icc 0 1) :
    blockRiesz 0 1 zero_lt_one example1Kernel x hk 1 i y = example1Eta2 (x 1 i) y :=
  (blockRiesz_example1_one_bvp x hk i hxi).2 y

/-! #### Intended-domain positive-definite Gram matrix witness on `W([0, 1])` -/

/-- For any nonzero shared collocation node `x₀ ≠ 0` (`n = fun _ ↦ 1`), the `2 × 2` block Gram
matrix of Example 3.2 on `W([0, 1])` is strictly positive definite. -/
theorem posDef_blockGramMatrix_example1_singleNode {x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hk : ∀ (ℓ : Fin 2) (i : Fin 1),
      IntegrableOn (example1Kernel ℓ ((fun _ : Fin 2 ↦ fun _ : Fin 1 ↦ x₀) ℓ i)) (Icc 0 1)) :
    (blockGramMatrix 0 1 zero_lt_one example1Kernel
      (fun _ : Fin 2 ↦ fun _ : Fin 1 ↦ x₀) hk).PosDef := by
  let n : Fin 2 → ℕ := fun _ ↦ 1
  let x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ := fun _ _ ↦ x₀
  let K := blockIntegralOp 0 1 zero_lt_one example1Kernel x hk
  rw [blockGramMatrix_def, K.posDef_gramMatrix_iff_linearIndependent, Fintype.linearIndependent_iff]
  intro c hc
  let j₀ : Fin (totalCount n) := lexIndexEquiv n ⟨0, 0⟩
  let j₁ : Fin (totalCount n) := lexIndexEquiv n ⟨1, 0⟩
  have hsum : c j₀ • blockRiesz 0 1 zero_lt_one example1Kernel x hk 0 0 +
      c j₁ • blockRiesz 0 1 zero_lt_one example1Kernel x hk 1 0 = 0 := by
    rw [← hc, ← (lexIndexEquiv n).sum_comp, Fintype.sum_sigma, Fin.sum_univ_two,
      Fin.sum_univ_one, Fin.sum_univ_one, rieszRepresenter_blockIntegralOp,
      rieszRepresenter_blockIntegralOp]
  have hF0 : ∀ y ∈ Icc (0 : ℝ) 1, c j₀ * example1Eta1 x₀ y + c j₁ * example1Eta2 x₀ y = 0 := by
    intro y hy
    have heval := congrArg (fun f : DirichletCurvatureSpace 0 1 zero_lt_one ↦ f ⟨y, hy⟩) hsum
    simp only [RKHS.coe_add, RKHS.coe_smul, RKHS.coe_zero, Pi.add_apply, Pi.smul_apply,
      Pi.zero_apply, smul_eq_mul] at heval
    rwa [blockRiesz_example1_zero_apply x hk 0 ⟨y, hy⟩,
      blockRiesz_example1_one_apply x hk 0 hx₀ ⟨y, hy⟩] at heval
  have hF1 := eq_zero_of_hasDerivWithinAt_zero_Icc zero_lt_one hF0 fun y hy ↦
    ((hasDerivWithinAt_example1_zero_chain x₀ hy).1.const_mul (c j₀)).add
      ((hasDerivAt_example1_one_chain hx₀ y).1.hasDerivWithinAt.const_mul (c j₁))
  have hF2 := eq_zero_of_hasDerivWithinAt_zero_Icc zero_lt_one hF1 fun z hz ↦
    ((hasDerivWithinAt_example1_zero_chain x₀ hz).2.1.const_mul (c j₀)).add
      ((hasDerivAt_example1_one_chain hx₀ z).2.1.hasDerivWithinAt.const_mul (c j₁))
  have hF3 := eq_zero_of_hasDerivWithinAt_zero_Icc zero_lt_one hF2 fun z hz ↦
    ((hasDerivWithinAt_example1_zero_chain x₀ hz).2.2.1.const_mul (c j₀)).add
      ((hasDerivAt_example1_one_chain hx₀ z).2.2.1.hasDerivWithinAt.const_mul (c j₁))
  have hF4 := eq_zero_of_hasDerivWithinAt_zero_Icc zero_lt_one hF3 fun t ht ↦
    ((hasDerivWithinAt_example1_zero_chain x₀ ht).2.2.2.const_mul (c j₀)).add
      ((hasDerivAt_example1_one_chain hx₀ t).2.2.2.hasDerivWithinAt.const_mul (c j₁))
  have ht0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hat0 : c j₀ * x₀ + c j₁ = 0 := by
    simpa [example1Kernel_zero, example1Kernel_one] using hF4 0 ht0_mem
  have hd_ker : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ c j₀ * example1Kernel 0 x₀ s + c j₁ * example1Kernel 1 x₀ s)
        (c j₀ * (-x₀ / (t + 1) ^ 2) + c j₁ * (-Real.sin (x₀ * t) * x₀)) (Icc 0 1) t := by
    intro t ht
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    have hy := hasDerivAt_id' t
    have hk0 : HasDerivAt (example1Kernel 0 x₀) (-x₀ / (t + 1) ^ 2) t :=
      hasDerivAt_of_eq ((hasDerivAt_const t x₀).div (hy.add_const 1) ht1) (fun _ ↦ rfl) (by ring)
    have hk1 : HasDerivAt (example1Kernel 1 x₀) (-Real.sin (x₀ * t) * x₀) t :=
      hasDerivAt_of_eq (hy.const_mul x₀).cos (fun _ ↦ rfl) (by ring)
    exact ((hk0.const_mul (c j₀)).add (hk1.const_mul (c j₁))).hasDerivWithinAt
  have hF5 := eq_zero_of_hasDerivWithinAt_zero_Icc zero_lt_one hF4 hd_ker 0 ht0_mem
  have hmul : c j₀ * x₀ = 0 := by
    simp only [zero_add, one_pow, div_one, mul_zero, Real.sin_zero] at hF5; linarith
  have hcj0 : c j₀ = 0 := (mul_eq_zero.mp hmul).resolve_right hx₀
  have hcj1 : c j₁ = 0 := by linarith [hmul]
  intro j
  obtain ⟨⟨ℓ, i⟩, rfl⟩ := (lexIndexEquiv n).surjective j
  fin_cases ℓ <;> fin_cases i
  · exact hcj0
  · exact hcj1

/-- Specialization of `posDef_blockGramMatrix_example1_singleNode` to `x _ _ = 1 ∈ (0, 1]`. -/
theorem posDef_blockGramMatrix_example1_one
    (hk : ∀ (ℓ : Fin 2) (i : Fin 1),
      IntegrableOn (example1Kernel ℓ ((fun _ : Fin 2 ↦ fun _ : Fin 1 ↦ (1 : ℝ)) ℓ i))
        (Icc 0 1)) :
    (blockGramMatrix 0 1 zero_lt_one example1Kernel
      (fun _ : Fin 2 ↦ fun _ : Fin 1 ↦ (1 : ℝ)) hk).PosDef :=
  posDef_blockGramMatrix_example1_singleNode one_ne_zero hk

end Example1

/-! ### Section 3, Example 3.3 and Test Problem 2 -/

section ExampleBaart

/-- Two-equation Baart-coupled kernel family `k_0(x, t) = exp(x cos t)` and
`k_1(x, t) = x t + exp(x t)` on `[0, π]` (`\eqref{sysbaart}`). -/
def baartKernel : Fin 2 → ℝ → ℝ → ℝ
  | ⟨0, _⟩, x, t => Real.exp (x * Real.cos t)
  | ⟨1, _⟩, x, t => x * t + Real.exp (x * t)

@[simp] theorem baartKernel_zero (x t : ℝ) : baartKernel 0 x t = Real.exp (x * Real.cos t) := by
  rfl
@[simp] theorem baartKernel_one (x t : ℝ) : baartKernel 1 x t = x * t + Real.exp (x * t) := by rfl

/-- Exact solution `f(t) = sin t` of Example 3.3 (`\eqref{sysbaart}`, line 731). -/
def baartExactSol (t : ℝ) : ℝ := Real.sin t
theorem baartExactSol_def (t : ℝ) : baartExactSol t = Real.sin t := by rfl
@[simp] theorem baartExactSol_apply (t : ℝ) : baartExactSol t = Real.sin t := by rfl

/-- Homogeneous Dirichlet boundary values `f(0) = 0` and `f(π) = 0` of `baartExactSol`. -/
theorem baartExactSol_boundary : baartExactSol 0 = 0 ∧ baartExactSol Real.pi = 0 :=
  ⟨Real.sin_zero, Real.sin_pi⟩

/-- Right-hand side family `g_0(x) = 2 sinh x / x` and
`g_1(x) = π x + (1 + exp(π x)) / (1 + x^2)` of Example 3.3 (`\eqref{sysbaart}`). -/
def baartRhs : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, x => 2 * Real.sinh x / x
  | ⟨1, _⟩, x => Real.pi * x + (1 + Real.exp (Real.pi * x)) / (1 + x ^ 2)

@[simp] theorem baartRhs_zero (x : ℝ) : baartRhs 0 x = 2 * Real.sinh x / x := by rfl
@[simp] theorem baartRhs_one (x : ℝ) :
    baartRhs 1 x = Real.pi * x + (1 + Real.exp (Real.pi * x)) / (1 + x ^ 2) := by rfl

/-- Closed-form second derivative `η_{2, i}''(z)` for equation 2 (`\eqref{eta2Sex2}`). -/
def baartEta2Deriv2 (xi z : ℝ) : ℝ :=
  z * (1 - Real.exp (Real.pi * xi)) / (Real.pi * xi ^ 2) +
    xi * z * (z ^ 2 - Real.pi ^ 2) / 6 + (Real.exp (xi * z) - 1) / xi ^ 2

theorem baartEta2Deriv2_def (xi z : ℝ) :
    baartEta2Deriv2 xi z = z * (1 - Real.exp (Real.pi * xi)) / (Real.pi * xi ^ 2) +
      xi * z * (z ^ 2 - Real.pi ^ 2) / 6 + (Real.exp (xi * z) - 1) / xi ^ 2 := by rfl

/-- Closed-form Riesz representer `η_{2, i}(y)` for equation 2 (`\eqref{eta2ex2}`). -/
def baartEta2 (xi y : ℝ) : ℝ :=
  (Real.pi ^ 2 * xi * y / 36) * ((7 / 10) * Real.pi ^ 2 - y ^ 2) +
    (y / (6 * Real.pi * xi ^ 4)) * (1 - Real.exp (Real.pi * xi)) * (xi ^ 2 * y ^ 2 + 6) +
    (Real.pi * y / (6 * xi ^ 2)) * (Real.exp (Real.pi * xi) + 2) +
    (y ^ 2 / 2) * (xi * y ^ 3 / 60 - 1 / xi ^ 2) + (Real.exp (xi * y) - 1) / xi ^ 4

theorem baartEta2_def (xi y : ℝ) :
    baartEta2 xi y = (Real.pi ^ 2 * xi * y / 36) * ((7 / 10) * Real.pi ^ 2 - y ^ 2) +
      (y / (6 * Real.pi * xi ^ 4)) * (1 - Real.exp (Real.pi * xi)) * (xi ^ 2 * y ^ 2 + 6) +
      (Real.pi * y / (6 * xi ^ 2)) * (Real.exp (Real.pi * xi) + 2) +
      (y ^ 2 / 2) * (xi * y ^ 3 / 60 - 1 / xi ^ 2) + (Real.exp (xi * y) - 1) / xi ^ 4 := by rfl

/-- Collocation node grid `x_{ℓ, i} = 0.1 + (π / 2 - 0.1) i / (n - 1)` of Test Problem 2
(line 1307). -/
def test2Nodes (n : ℕ) (_ℓ : Fin 2) (i : Fin n) : ℝ :=
  0.1 + (Real.pi / 2 - 0.1) * (i : ℝ) / ((n : ℝ) - 1)

@[simp] theorem test2Nodes_apply (n : ℕ) (ℓ : Fin 2) (i : Fin n) :
    test2Nodes n ℓ i = 0.1 + (Real.pi / 2 - 0.1) * (i : ℝ) / ((n : ℝ) - 1) := by rfl

/-- Every Test Problem 2 node lies in `(0, π / 2]` when `2 ≤ n` (lines 1304–1308). -/
theorem test2Nodes_mem_Ioc {n : ℕ} (hn : 2 ≤ n) (ℓ : Fin 2) (i : Fin n) :
    test2Nodes n ℓ i ∈ Ioc 0 (Real.pi / 2) := by
  rw [test2Nodes_apply, mem_Ioc]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]
  have hi1 : (i : ℝ) ≤ (n : ℝ) - 1 := by
    linarith [show (i.val + 1 : ℝ) ≤ n by exact_mod_cast i.isLt]
  have hpi : (0 : ℝ) ≤ Real.pi / 2 - 0.1 := by linarith [Real.two_le_pi]
  have hdiv0 := div_nonneg (mul_nonneg hpi (Nat.cast_nonneg i)) hn1.le
  have hdiv1 : (Real.pi / 2 - 0.1) * (i : ℝ) / ((n : ℝ) - 1) ≤ Real.pi / 2 - 0.1 := by
    rw [div_le_iff₀ hn1]; nlinarith
  exact ⟨by linarith, by linarith⟩

theorem test2Nodes_ne_zero {n : ℕ} (hn : 2 ≤ n) (ℓ : Fin 2) (i : Fin n) :
    test2Nodes n ℓ i ≠ 0 := (test2Nodes_mem_Ioc hn ℓ i).1.ne'

/-- Continuity of `baartKernel ℓ x` on `ℝ`. -/
theorem continuous_baartKernel (ℓ : Fin 2) (x : ℝ) : Continuous (baartKernel ℓ x) := by
  fin_cases ℓ
  · change Continuous (fun t ↦ Real.exp (x * Real.cos t)); fun_prop
  · change Continuous (fun t ↦ x * t + Real.exp (x * t)); fun_prop

/-- Integrability of `baartKernel ℓ (x ℓ i)` on `[0, π]` for any node family `x` (line 750). -/
theorem integrableOn_baartKernel {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (ℓ : Fin 2) (i : Fin (n ℓ)) : IntegrableOn (baartKernel ℓ (x ℓ i)) (Icc 0 Real.pi) :=
  (continuous_baartKernel ℓ (x ℓ i)).continuousOn.integrableOn_compact isCompact_Icc

/-- First exact integral identity of Example 3.3 (`\eqref{sysbaart}`). -/
theorem baart_integral_eq_zero {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (0 : ℝ)..Real.pi, baartKernel 0 x t * baartExactSol t) = baartRhs 0 x := by
  simp only [baartKernel_zero, baartExactSol_apply, baartRhs_zero]
  let P : ℝ → ℝ := fun t ↦ -Real.exp (x * Real.cos t) / x
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt P (Real.exp (x * Real.cos t) * Real.sin t) t := fun t _ ↦
    hasDerivAt_of_eq (((((hasDerivAt_id' t).cos.const_mul x).exp).neg).div_const x)
      (fun _ ↦ rfl) (by field_simp [hx])
  have hint : IntervalIntegrable (fun t ↦ Real.exp (x * Real.cos t) * Real.sin t)
      volume 0 Real.pi :=
    (by fun_prop : Continuous fun t ↦ Real.exp (x * Real.cos t) * Real.sin t).intervalIntegrable
      0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [P, Real.cos_pi, Real.cos_zero, mul_neg, mul_one, Real.sinh_eq]
  field_simp [hx]; ring

/-- Second exact integral identity of Example 3.3 (`\eqref{sysbaart}`). -/
theorem baart_integral_eq_one (x : ℝ) :
    (∫ t in (0 : ℝ)..Real.pi, baartKernel 1 x t * baartExactSol t) = baartRhs 1 x := by
  simp only [baartKernel_one, baartExactSol_apply, baartRhs_one]
  have hx2 : 1 + x ^ 2 ≠ 0 := by positivity
  let P : ℝ → ℝ := fun t ↦ x * (Real.sin t - t * Real.cos t) +
    Real.exp (x * t) * (x * Real.sin t - Real.cos t) / (1 + x ^ 2)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt P ((x * t + Real.exp (x * t)) * Real.sin t) t := fun t _ ↦ by
    have hy := hasDerivAt_id' t
    exact hasDerivAt_of_eq (((hy.sin.sub (hy.mul hy.cos)).const_mul x).add
      ((((hy.const_mul x).exp).mul ((hy.sin.const_mul x).sub hy.cos)).div_const (1 + x ^ 2)))
      (fun _ ↦ rfl) (by dsimp; field_simp [hx2]; ring)
  have hint : IntervalIntegrable (fun t ↦ (x * t + Real.exp (x * t)) * Real.sin t)
      volume 0 Real.pi :=
    (by fun_prop : Continuous fun t ↦ (x * t + Real.exp (x * t)) * Real.sin t).intervalIntegrable
      0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [P, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, mul_zero, Real.exp_zero]
  rw [show x * Real.pi = Real.pi * x from mul_comm x Real.pi]; field_simp [hx2]; ring

/-- Combined exact integral identity of Example 3.3 for both equations (`x ≠ 0`). -/
theorem baart_integral_eq (ℓ : Fin 2) {x : ℝ} (hx : x ≠ 0) :
    (∫ t in (0 : ℝ)..Real.pi, baartKernel ℓ x t * baartExactSol t) = baartRhs ℓ x := by
  fin_cases ℓ
  · exact baart_integral_eq_zero hx
  · exact baart_integral_eq_one x

/-- `baartExactSol` solves the continuous two-equation boundary-value system of Example 3.3 on
`[c, π / 2]` for every `c > 0` (`\eqref{sysbaart}`). -/
theorem baart_isContinuousSystemSolution {c : ℝ} (hc : 0 < c) :
    IsContinuousSystemSolution 0 Real.pi 0 0 (fun _ ↦ c) (fun _ ↦ Real.pi / 2)
      baartKernel baartRhs baartExactSol := by
  rw [isContinuousSystemSolution_iff]
  exact ⟨baartExactSol_boundary.1, baartExactSol_boundary.2,
    fun ℓ _ hx ↦ baart_integral_eq ℓ (lt_of_lt_of_le hc hx.1).ne'⟩

/-! #### Closed-form BVP derivatives and Riesz representer for Equation 2 of Example 3.3 -/

private def baartEta2Deriv1 (xi y : ℝ) : ℝ :=
  (Real.pi ^ 2 * xi / 36) * ((7 / 10) * Real.pi ^ 2 - 3 * y ^ 2) +
    (1 - Real.exp (Real.pi * xi)) * (3 * xi ^ 2 * y ^ 2 + 6) / (6 * Real.pi * xi ^ 4) +
    (Real.pi / (6 * xi ^ 2)) * (Real.exp (Real.pi * xi) + 2) +
    (5 * xi * y ^ 4 / 120 - y / xi ^ 2) + Real.exp (xi * y) / xi ^ 3

private def baartEta2Deriv3 (xi z : ℝ) : ℝ :=
  (1 - Real.exp (Real.pi * xi)) / (Real.pi * xi ^ 2) +
    xi * (3 * z ^ 2 - Real.pi ^ 2) / 6 + Real.exp (xi * z) / xi

/-- Endpoint vanishing of `baartEta2Deriv2` and `baartEta2` at `0` and `π` for `xi ≠ 0`. -/
theorem baartEta2_boundary {xi : ℝ} (hxi : xi ≠ 0) :
    baartEta2Deriv2 xi 0 = 0 ∧ baartEta2Deriv2 xi Real.pi = 0 ∧
      baartEta2 xi 0 = 0 ∧ baartEta2 xi Real.pi = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨by rw [baartEta2Deriv2_def]; simp, ?_, by rw [baartEta2_def]; simp, ?_⟩
  · rw [baartEta2Deriv2_def, show xi * Real.pi = Real.pi * xi from mul_comm xi Real.pi]
    field_simp [hxi, hpi]; ring
  · rw [baartEta2_def, show xi * Real.pi = Real.pi * xi from mul_comm xi Real.pi]
    field_simp [hxi, hpi]; ring

private lemma hasDerivAt_baart_one_chain {xi : ℝ} (hxi : xi ≠ 0) (z : ℝ) :
    HasDerivAt (baartEta2 xi) (baartEta2Deriv1 xi z) z ∧
      HasDerivAt (baartEta2Deriv1 xi) (baartEta2Deriv2 xi z) z ∧
      HasDerivAt (baartEta2Deriv2 xi) (baartEta2Deriv3 xi z) z ∧
      HasDerivAt (baartEta2Deriv3 xi) (baartKernel 1 xi z) z := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hy := hasDerivAt_id' z
  have hexp := (hy.const_mul xi).exp
  have hd1 : HasDerivAt (baartEta2 xi) (baartEta2Deriv1 xi z) z :=
    hasDerivAt_of_eq ((((((hy.const_mul (Real.pi ^ 2 * xi)).div_const 36).mul
      ((hasDerivAt_const z ((7 / 10) * Real.pi ^ 2)).sub (hy.pow 2))).add
      (((hy.div_const (6 * Real.pi * xi ^ 4)).mul_const (1 - Real.exp (Real.pi * xi))).mul
        (((hy.pow 2).const_mul (xi ^ 2)).add_const 6))).add
      (((hy.const_mul Real.pi).div_const (6 * xi ^ 2)).mul_const
        (Real.exp (Real.pi * xi) + 2)) |>.add
      (((hy.pow 2).div_const 2).mul
        ((((hy.pow 3).const_mul xi).div_const 60).sub_const (1 / xi ^ 2)))).add
      ((hexp.sub_const 1).div_const (xi ^ 4))) (fun y ↦ (baartEta2_def xi y).symm)
      (by simp only [baartEta2Deriv1]; dsimp; field_simp [hxi, hpi]; ring)
  have hd2 : HasDerivAt (baartEta2Deriv1 xi) (baartEta2Deriv2 xi z) z :=
    hasDerivAt_of_eq (((((((hasDerivAt_const z ((7 / 10) * Real.pi ^ 2)).sub
      ((hy.pow 2).const_mul 3)).const_mul (Real.pi ^ 2 * xi / 36)).add
      (((((hy.pow 2).const_mul (3 * xi ^ 2)).add_const 6).const_mul
        (1 - Real.exp (Real.pi * xi))).div_const (6 * Real.pi * xi ^ 4))).add
      (hasDerivAt_const z ((Real.pi / (6 * xi ^ 2)) * (Real.exp (Real.pi * xi) + 2)))).add
      ((((hy.pow 4).const_mul (5 * xi)).div_const 120).sub (hy.div_const (xi ^ 2)))).add
      (hexp.div_const (xi ^ 3))) (fun _ ↦ rfl)
      (by rw [baartEta2Deriv2_def]; dsimp; field_simp [hxi, hpi]; ring)
  have hd3 : HasDerivAt (baartEta2Deriv2 xi) (baartEta2Deriv3 xi z) z :=
    hasDerivAt_of_eq (((((hy.mul_const (1 - Real.exp (Real.pi * xi))).div_const
      (Real.pi * xi ^ 2)).add
      (((hy.const_mul xi).mul ((hy.pow 2).sub_const (Real.pi ^ 2))).div_const 6))).add
      ((hexp.sub_const 1).div_const (xi ^ 2))) (fun y ↦ (baartEta2Deriv2_def xi y).symm)
      (by simp only [baartEta2Deriv3]; dsimp; field_simp [hxi, hpi]; ring)
  have hd4 : HasDerivAt (baartEta2Deriv3 xi) (baartKernel 1 xi z) z :=
    hasDerivAt_of_eq ((((hasDerivAt_const z
      ((1 - Real.exp (Real.pi * xi)) / (Real.pi * xi ^ 2))).add
      (((((hy.pow 2).const_mul 3).sub_const (Real.pi ^ 2)).const_mul xi).div_const 6))).add
      (hexp.div_const xi)) (fun _ ↦ rfl) (by rw [baartKernel_one]; field_simp [hxi]; ring)
  exact ⟨hd1, hd2, hd3, hd4⟩

private lemma blockRiesz_baart_one_bvp {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (baartKernel ℓ (x ℓ i)) (Icc 0 Real.pi))
    (i : Fin (n 1)) (hxi : x 1 i ≠ 0) :
    (∀ z ∈ Icc 0 Real.pi, (blockRiesz 0 Real.pi Real.pi_pos baartKernel x hk 1 i).deriv2 z =
      baartEta2Deriv2 (x 1 i) z) ∧
    ∀ y : Icc 0 Real.pi, blockRiesz 0 Real.pi Real.pi_pos baartKernel x hk 1 i y =
      baartEta2 (x 1 i) y := by
  obtain ⟨hH0, hHpi, hE0, hEpi⟩ := baartEta2_boundary hxi
  exact blockRiesz_deriv2_and_apply_eq_of_bvp Real.pi_pos baartKernel x hk 1 i hH0 hHpi
    (fun t _ ↦ (hasDerivAt_baart_one_chain hxi t).2.2.1.hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_baart_one_chain hxi t).2.2.2.hasDerivWithinAt)
    (continuous_baartKernel 1 (x 1 i)).continuousOn hE0 hEpi
    (fun y _ ↦ (hasDerivAt_baart_one_chain hxi y).1.hasDerivWithinAt)
    (fun y _ ↦ (hasDerivAt_baart_one_chain hxi y).2.1.hasDerivWithinAt)

/-- Closed-form Riesz second derivative `η_{2, i}''(z)` for equation 2 (`\eqref{eta2Sex2}`). -/
theorem blockRiesz_baart_one_deriv2 {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (baartKernel ℓ (x ℓ i)) (Icc 0 Real.pi))
    (i : Fin (n 1)) (hxi : x 1 i ≠ 0) {z : ℝ} (hz : z ∈ Icc 0 Real.pi) :
    (blockRiesz 0 Real.pi Real.pi_pos baartKernel x hk 1 i).deriv2 z =
      baartEta2Deriv2 (x 1 i) z := (blockRiesz_baart_one_bvp x hk i hxi).1 z hz

/-- Closed-form Riesz representer `η_{2, i}(y)` for equation 2 (`\eqref{eta2ex2}`). -/
theorem blockRiesz_baart_one_apply {n : Fin 2 → ℕ} (x : (ℓ : Fin 2) → Fin (n ℓ) → ℝ)
    (hk : ∀ (ℓ : Fin 2) (i : Fin (n ℓ)), IntegrableOn (baartKernel ℓ (x ℓ i)) (Icc 0 Real.pi))
    (i : Fin (n 1)) (hxi : x 1 i ≠ 0) (y : Icc 0 Real.pi) :
    blockRiesz 0 Real.pi Real.pi_pos baartKernel x hk 1 i y = baartEta2 (x 1 i) y :=
  (blockRiesz_baart_one_bvp x hk i hxi).2 y

/-- Discrete collocation satisfaction for Section 5 Test Problem 1 (`2 ≤ n`, line 1205) and Test
Problem 2 (`2 ≤ n`, line 1307). -/
theorem testProblems_isDiscreteSystemSolution {n : ℕ} (hn : 2 ≤ n) :
    IsDiscreteSystemSolution 0 1 1 2 example1Kernel (test1Nodes n)
        example1Rhs example1ExactSol ∧
      IsDiscreteSystemSolution 0 Real.pi 0 0 baartKernel (test2Nodes n)
        baartRhs baartExactSol := by
  rw [isDiscreteSystemSolution_iff, isDiscreteSystemSolution_iff]
  exact ⟨⟨by norm_num, by norm_num, fun ℓ i ↦ example1_integral_eq ℓ (test1Nodes_ne_zero hn ℓ i)⟩,
    ⟨baartExactSol_boundary.1, baartExactSol_boundary.2,
      fun ℓ i ↦ baart_integral_eq ℓ (test2Nodes_ne_zero hn ℓ i)⟩⟩

end ExampleBaart

end Papers.arxiv_2201_12054
