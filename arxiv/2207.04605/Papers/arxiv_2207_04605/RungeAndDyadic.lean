module

/- Source paper attribution (adapted work):
   Adapted from: Kyung Soo Rim, "Analytic Implicit Functions", arXiv:2207.04605 (v1),
   https://arxiv.org/abs/2207.04605.
   Copyright (c) 2022 Kyung Soo Rim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2207_04605.Defs
public import Papers.arxiv_2207_04605.PolynomialImplicit

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Papers.arxiv_2207_04605.IntegralRepresentation

/-!
# Dyadic Refinement, Runge-Histopolation Counterexample, and Section 4 Examples

Formalization of three components of Kyung Soo Rim's *Analytic Implicit Functions*
(`arXiv:2207.04605v1`):
1. **Remark (ii) (`\label{finer}`)**: dyadic block refinement and the cell-integral vanishing
   identity `∫_{R_{2^{m'}, α}} (\tilde g_{2^m} - g) dx = 0` for all `m' ≤ m`.
2. **Exact Runge-histopolation counterexample**: `g(x) = (1 - 100 x^2) / (1 + 100 x^2)^2` solving
   `(1 + 100 x^2)^2 y - (1 - 100 x^2) = 0` on `[-1, 1] × [-2, 2]` (and its origin-vanishing shift
   `rungeF0` on `[-1, 1] × [-3, 1]`), whose equispaced histopolation polynomials diverge
   exponentially at `x = 1` and fail to converge weak-star in `L^∞([-1, 1])` along both `N → ∞`
   and `N = 2 ^ k` by the Banach–Steinhaus theorem.
3. **Section 4 examples**: Example 4.1 (`\label{sphere_ex}`, sphere `x^2 + y^2 + z^2 - 1 = 0`,
   convergent bivariate power series on `[-3/5, 3/5]^2`, and exact `x^4 y^2` coefficient `-3 / 16`)
   and Example 4.2 (`\label{kepler's equation}`, Kepler's equation `E - ε sin E - M = 0`).

## Main declarations

* `dyadicSubindices`, `card_dyadicSubindices`, `gridBlock_dyadic_subset`,
  `iUnion_gridBlock_dyadic`, `sum_setIntegral_gridBlock_dyadic`, `remark_dyadic_zero_integral`.
* `rungeF`, `rungeG`, `rungeF0`, `rungeG0`, `rungeF_analyticOnNhd`, `rungeF_contDiff`,
  `rungeG_analyticOnNhd`, `rungeF0_analyticOnNhd`, `rungeG0_analyticOnNhd`, `rungeG_mem_Ioo`,
  `rungeF_hasSingleJumpOn`, `rungeF_jumpOrientation`, `rungeF_deriv_y`, `rungeF_root`,
  `rungeF0_hasSingleJumpOn`, `rungeF0_at_zero`, `runge_histo_eval_one`,
  `runge0_histo_eq_sub_one`, `runge_histo_eval_one_tendsto_atTop`,
  `abs_eval_one_le_norm_toDual_boxRect`, `runge_not_weakStar_tendsto`,
  `runge0_not_weakStar_tendsto`, `runge_dyadic_not_weakStar_tendsto`.
* `ex41Sphere`, `ex41SphereG`, `ex41SphereCoeff`, `ex41Sphere_at_base`,
  `ex41Sphere_hasSingleJumpOn`, `ex41Sphere_jumpOrientation`, `ex41Sphere_implicit`,
  `ex41Sphere_taylor_x4y2`, `ex41Sphere_taylor_x4y2_ne_typo`, `ex41SphereG_hasPowerSeries`.
* `ex42Kepler`, `ex42Kepler_fixes_pi`, `ex42Kepler_strictMono`, `ex42Kepler_hasSingleJumpOn`,
  `ex42Kepler_jumpOrientation`, `ex42Kepler_deriv_at_zero_eps_one`, `ex42Kepler_deriv_at_pi`.

## Source correspondence

Corresponds to `Implicit_function_theorem2022-v12_final.tex` (`arXiv:2207.04605v1`), lines
1049–1076, 1082–1257, 1268–1353, and 2164–2205. Witnesses the fixed-rectangle Runge counterexample
to Theorem 4.2, Corollary 4.2.1, and Remark (ii) (line 2199), as well as the `-1875` vs `-0.1875`
entry at line 1202 of Example 4.1.
-/

public section

open MeasureTheory Set Filter Polynomial
open scoped ENNReal Topology ContDiff

namespace Papers.arxiv_2207_04605

/-! ### Part 1: Dyadic Partition Refinement and Remark (ii) -/

section DyadicRefinement

variable {n : ℕ}

/-- Fine dyadic multi-indices of level `m` lying inside the coarse level-`m'` block `α`. -/
def dyadicSubindices (m' m : ℕ) (α : ∀ _ : Fin n, Fin (2 ^ m')) :
    Finset (∀ _ : Fin n, Fin (2 ^ m)) :=
  Finset.univ.filter fun β ↦ ∀ k, (β k : ℕ) / 2 ^ (m - m') = (α k : ℕ)

theorem dyadicSubindices_def (m' m : ℕ) (α : ∀ _ : Fin n, Fin (2 ^ m')) :
    dyadicSubindices m' m α =
      Finset.univ.filter fun β ↦ ∀ k, (β k : ℕ) / 2 ^ (m - m') = (α k : ℕ) := by
  unfold dyadicSubindices; rfl

@[simp]
theorem mem_dyadicSubindices {m' m : ℕ} {α : ∀ _ : Fin n, Fin (2 ^ m')}
    {β : ∀ _ : Fin n, Fin (2 ^ m)} :
    β ∈ dyadicSubindices m' m α ↔ ∀ k, (β k : ℕ) / 2 ^ (m - m') = (α k : ℕ) := by
  simp [dyadicSubindices_def]

private def dyadicEmbed {m' m : ℕ} (hm : m' ≤ m) (α : ∀ _ : Fin n, Fin (2 ^ m'))
    (γ : ∀ _ : Fin n, Fin (2 ^ (m - m'))) : ∀ _ : Fin n, Fin (2 ^ m) :=
  fun k ↦ ⟨(α k : ℕ) * 2 ^ (m - m') + (γ k : ℕ), by
    have hmul : 2 ^ m' * 2 ^ (m - m') = 2 ^ m := by rw [← pow_add, Nat.add_sub_of_le hm]
    have hle := Nat.mul_le_mul_right (2 ^ (m - m')) (Nat.succ_le_of_lt (α k).isLt)
    linarith [(γ k).isLt]⟩

private theorem dyadicEmbed_inj {m' m : ℕ} (hm : m' ≤ m) (α : ∀ _ : Fin n, Fin (2 ^ m')) :
    Function.Injective (dyadicEmbed hm α) := fun _ _ h ↦ funext fun k ↦
  Fin.ext (Nat.add_left_cancel (congrArg (fun f ↦ (f k : ℕ)) h))

private theorem dyadicSubindices_eq_image {m' m : ℕ} (hm : m' ≤ m)
    (α : ∀ _ : Fin n, Fin (2 ^ m')) :
    dyadicSubindices m' m α = Finset.univ.image (dyadicEmbed hm α) := by
  ext β; simp only [mem_dyadicSubindices, Finset.mem_image, Finset.mem_univ, true_and]
  have hq : 0 < 2 ^ (m - m') := by positivity
  refine ⟨fun hβ ↦ ⟨fun k ↦ ⟨(β k : ℕ) % 2 ^ (m - m'), Nat.mod_lt _ hq⟩, funext fun k ↦
      Fin.ext (by simp only [dyadicEmbed]; rw [← hβ k, mul_comm, Nat.div_add_mod])⟩, ?_⟩
  rintro ⟨γ, rfl⟩ k
  simp only [dyadicEmbed]; rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt (γ k).isLt, add_zero]

/-- Every coarse level-`m'` dyadic block splits into `2 ^ (n * (m - m'))` fine level-`m` blocks. -/
theorem card_dyadicSubindices {m' m : ℕ} (hm : m' ≤ m) (α : ∀ _ : Fin n, Fin (2 ^ m')) :
    (dyadicSubindices m' m α).card = 2 ^ (n * (m - m')) := by
  rw [dyadicSubindices_eq_image hm α, Finset.card_image_of_injective _ (dyadicEmbed_inj hm α)]
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
    ← pow_mul, mul_comm]

private theorem gridBlock_dyadicEmbed_eq {ξ η : Fin n → ℝ} {m' m : ℕ} (hm : m' ≤ m)
    (α : ∀ _ : Fin n, Fin (2 ^ m')) (γ : ∀ _ : Fin n, Fin (2 ^ (m - m'))) :
    gridBlock ξ η (fun _ ↦ 2 ^ m) (dyadicEmbed hm α γ) =
      gridBlock (fun k ↦ ξ k + (α k : ℝ) * gridStep ξ η (fun _ ↦ 2 ^ m') k)
        (fun k ↦ ξ k + ((α k : ℝ) + 1) * gridStep ξ η (fun _ ↦ 2 ^ m') k)
        (fun _ ↦ 2 ^ (m - m')) γ := by
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ m' * (2 : ℝ) ^ (m - m') := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have h1 : (2 : ℝ) ^ m' ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (m - m') ≠ 0 := by positivity
  rw [gridBlock_def, gridBlock_def]
  congr 1 <;> funext k <;>
    (simp only [dyadicEmbed, gridStep_def, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_mul, hpow]; field_simp [h1, h2]; ring)

/-- Each fine dyadic block `β ∈ dyadicSubindices m' m α` is contained in coarse block `α`. -/
theorem gridBlock_dyadic_subset {ξ η : Fin n → ℝ} {m' m : ℕ}
    (hξη : ∀ k, ξ k ≤ η k) (hm : m' ≤ m) (α : ∀ _ : Fin n, Fin (2 ^ m'))
    {β : ∀ _ : Fin n, Fin (2 ^ m)} (hβ : β ∈ dyadicSubindices m' m α) :
    gridBlock ξ η (fun _ ↦ 2 ^ m) β ⊆ gridBlock ξ η (fun _ ↦ 2 ^ m') α := by
  rw [dyadicSubindices_eq_image hm α, Finset.mem_image] at hβ
  obtain ⟨γ, _, rfl⟩ := hβ
  rw [gridBlock_dyadicEmbed_eq hm α γ, gridBlock_def]
  exact gridBlock_subset_boxRect
    (fun k ↦ by linarith [gridStep_nonneg hξη (fun _ ↦ 2 ^ m') k]) (fun _ ↦ by positivity) γ

/-- Dyadic refinement decomposition: the coarse block `α` equals the union of the
`2 ^ (n * (m - m'))` fine blocks `β ∈ dyadicSubindices m' m α`. -/
theorem iUnion_gridBlock_dyadic {ξ η : Fin n → ℝ} {m' m : ℕ}
    (hξη : ∀ k, ξ k ≤ η k) (hm : m' ≤ m) (α : ∀ _ : Fin n, Fin (2 ^ m')) :
    (⋃ β ∈ dyadicSubindices m' m α, gridBlock ξ η (fun _ ↦ 2 ^ m) β) =
      gridBlock ξ η (fun _ ↦ 2 ^ m') α := by
  ext x
  simp only [dyadicSubindices_eq_image hm α, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ,
    true_and, exists_prop, exists_exists_eq_and, gridBlock_dyadicEmbed_eq hm α]
  rw [← Set.mem_iUnion, iUnion_gridBlock
    (fun k ↦ by linarith [gridStep_nonneg hξη (fun _ ↦ 2 ^ m') k]) (fun _ ↦ by positivity),
    gridBlock_def]

/-- Integral additivity over a dyadic refinement of a coarse grid block. -/
theorem sum_setIntegral_gridBlock_dyadic {ξ η : Fin n → ℝ} {m' m : ℕ}
    {h : (Fin n → ℝ) → ℝ} (hξη : ∀ k, ξ k ≤ η k) (hm : m' ≤ m)
    (α : ∀ _ : Fin n, Fin (2 ^ m'))
    (hh : IntegrableOn h (gridBlock ξ η (fun _ ↦ 2 ^ m') α) volume) :
    ∑ β ∈ dyadicSubindices m' m α, (∫ x in gridBlock ξ η (fun _ ↦ 2 ^ m) β, h x) =
      ∫ x in gridBlock ξ η (fun _ ↦ 2 ^ m') α, h x := by
  rw [dyadicSubindices_eq_image hm α, Finset.sum_image fun _ _ _ _ heq ↦ dyadicEmbed_inj hm α heq]
  simp_rw [gridBlock_dyadicEmbed_eq hm α]
  rw [gridBlock_def] at hh ⊢
  exact sum_setIntegral_gridBlock
    (fun k ↦ by linarith [gridStep_nonneg hξη (fun _ ↦ 2 ^ m') k]) (fun _ ↦ by positivity) hh

/-- **Remark (ii), Equation `(\ref{finer})`**: for every `m' ≤ m` and every coarse dyadic block
`R_{2^{m'}, α}`, the integral of `\tilde g_{2^m} - g` over `R_{2^{m'}, α}` vanishes identically. -/
theorem remark_dyadic_zero_integral {f : (Fin n → ℝ) × ℝ → ℝ} {ξ η a : Fin n → ℝ}
    {c d : ℝ} {g : (Fin n → ℝ) → ℝ} {m' m : ℕ}
    (hξη : ∀ k, ξ k < η k) (hf : ContinuousOn f (boxRect ξ η ×ˢ Icc c d))
    (hroot : HasOrientedUniqueRootOn f (boxRect ξ η) c d)
    (hg : ∀ x ∈ boxRect ξ η, g x ∈ Icc c d ∧ f (x, g x) = 0)
    (hm : m' ≤ m) (α : ∀ _ : Fin n, Fin (2 ^ m')) :
    ∫ x in gridBlock ξ η (fun _ ↦ 2 ^ m') α,
        (evalGridPoly (fun _ ↦ 2 ^ m)
            (polyCoeffTensor f ξ η a c d (fun _ ↦ 2 ^ m)) a x - g x) = 0 := by
  have hξη_le : ∀ k, ξ k ≤ η k := fun k ↦ (hξη k).le
  obtain ⟨hcont_imp, _, huniq⟩ := implicitRootFun_spec hξη_le hf hroot
  have hg_int : IntegrableOn g (boxRect ξ η) volume :=
    (hcont_imp.congr fun x hx ↦ huniq x hx (g x) (hg x hx).1 (hg x hx).2).integrableOn_compact
      (isCompact_boxRect ξ η)
  set tilde_g := evalGridPoly (fun _ ↦ 2 ^ m) (polyCoeffTensor f ξ η a c d (fun _ ↦ 2 ^ m)) a
  have htilde_int : IntegrableOn tilde_g (boxRect ξ η) volume :=
    integrableOn_evalGridPoly_boxRect _ _ a ξ η
  have hdiff_int : IntegrableOn (fun x ↦ tilde_g x - g x)
      (gridBlock ξ η (fun _ ↦ 2 ^ m') α) volume :=
    (htilde_int.sub hg_int).mono_set (gridBlock_subset_boxRect hξη_le (fun _ ↦ by positivity) α)
  rw [← sum_setIntegral_gridBlock_dyadic hξη_le hm α hdiff_int]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  have hβ_sub := gridBlock_subset_boxRect hξη_le (fun _ ↦ by positivity) β
  rw [integral_sub (htilde_int.mono_set hβ_sub) (hg_int.mono_set hβ_sub),
    show ∫ x in gridBlock ξ η (fun _ ↦ 2 ^ m) β, tilde_g x =
        cellData f ξ η c d (fun _ ↦ 2 ^ m) β from by
      dsimp only [tilde_g]; rw [polyCoeffTensor_def]
      exact setIntegral_gridBlock_evalGridPoly_hadamardTensor_inv hξη (fun _ ↦ by positivity) _ β,
    cellData_eq_setIntegral_of_hasOrientedUniqueRootOn hξη_le (fun _ ↦ by positivity) hf hroot
      hg_int hg β, sub_self]

end DyadicRefinement

/-! ### Part 2: Exact Runge-Histopolation Counterexample -/

section RungeCounterexample

/-- Polynomial implicit equation on `ℝ^1 × ℝ` whose root is `d/dx (x / (1 + 100 x^2))`. -/
def rungeF (p : (Fin 1 → ℝ) × ℝ) : ℝ :=
  (1 + 100 * (p.1 0) ^ 2) ^ 2 * p.2 - (1 - 100 * (p.1 0) ^ 2)

theorem rungeF_def (p : (Fin 1 → ℝ) × ℝ) :
    rungeF p = (1 + 100 * (p.1 0) ^ 2) ^ 2 * p.2 - (1 - 100 * (p.1 0) ^ 2) := by
  unfold rungeF; rfl

/-- Globally real-analytic implicit function `g(x) = (1 - 100 x^2) / (1 + 100 x^2)^2`. -/
noncomputable def rungeG (x : Fin 1 → ℝ) : ℝ :=
  (1 - 100 * (x 0) ^ 2) / (1 + 100 * (x 0) ^ 2) ^ 2

theorem rungeG_def (x : Fin 1 → ℝ) :
    rungeG x = (1 - 100 * (x 0) ^ 2) / (1 + 100 * (x 0) ^ 2) ^ 2 := by unfold rungeG; rfl

/-- Origin-vanishing shift of `rungeF` for Corollary 4.2.1 (`rungeF0 (0, 0) = 0`). -/
def rungeF0 (p : (Fin 1 → ℝ) × ℝ) : ℝ := rungeF (p.1, p.2 + 1)

theorem rungeF0_def (p : (Fin 1 → ℝ) × ℝ) : rungeF0 p = rungeF (p.1, p.2 + 1) := by
  unfold rungeF0; rfl

/-- Origin-vanishing shift of `rungeG` (`rungeG0 0 = 0`). -/
noncomputable def rungeG0 (x : Fin 1 → ℝ) : ℝ := rungeG x - 1

theorem rungeG0_def (x : Fin 1 → ℝ) : rungeG0 x = rungeG x - 1 := by unfold rungeG0; rfl

/-- `rungeF` is real-analytic on all of `ℝ^1 × ℝ`. -/
theorem rungeF_analyticOnNhd : AnalyticOnNhd ℝ rungeF Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p : (Fin 1 → ℝ) × ℝ ↦ p.1 0) Set.univ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).analyticOnNhd _
  have h2 := (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).analyticOnNhd Set.univ
  exact (((analyticOnNhd_const.add (analyticOnNhd_const.mul (h1.pow 2))).pow 2).mul h2).sub
    (analyticOnNhd_const.sub (analyticOnNhd_const.mul (h1.pow 2)))

/-- `rungeF` is `C^ω` (and hence `C^∞`) on `ℝ^1 × ℝ`. -/
theorem rungeF_contDiff : ContDiff ℝ (⊤ : WithTop ℕ∞) rungeF := rungeF_analyticOnNhd.contDiff

/-- `rungeG` is real-analytic on all of `ℝ^1`. -/
theorem rungeG_analyticOnNhd : AnalyticOnNhd ℝ rungeG Set.univ := by
  have hx := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticOnNhd Set.univ
  exact (analyticOnNhd_const.sub (analyticOnNhd_const.mul (hx.pow 2))).div
    ((analyticOnNhd_const.add (analyticOnNhd_const.mul (hx.pow 2))).pow 2) fun _ _ ↦ by positivity

/-- `rungeF0` is real-analytic on all of `ℝ^1 × ℝ`. -/
theorem rungeF0_analyticOnNhd : AnalyticOnNhd ℝ rungeF0 Set.univ :=
  rungeF_analyticOnNhd.comp
    (((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ).analyticOnNhd _).prod
      (((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ).analyticOnNhd _).add analyticOnNhd_const))
    (mapsTo_univ _ _)

/-- `rungeG0` is real-analytic on all of `ℝ^1`. -/
theorem rungeG0_analyticOnNhd : AnalyticOnNhd ℝ rungeG0 Set.univ :=
  rungeG_analyticOnNhd.sub analyticOnNhd_const

/-- `|rungeG x| ≤ 1`, hence `rungeG x ∈ (-2, 2)` for every `x : Fin 1 → ℝ`. -/
theorem rungeG_mem_Ioo (x : Fin 1 → ℝ) : rungeG x ∈ Ioo (-2 : ℝ) 2 := by
  rw [rungeG_def]; set u := 100 * (x 0) ^ 2; have hu : 0 ≤ u := by positivity
  have habs : |(1 - u) / (1 + u) ^ 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + u) ^ 2), div_le_one (by positivity),
      abs_le]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨h1, h2⟩ := abs_le.mp habs; exact ⟨by linarith, by linarith⟩

private theorem rungeF_isOrientedCrossAt (x : Fin 1 → ℝ) :
    IsOrientedCrossAt rungeF (-2) 2 x 1 (rungeG x) := by
  have hden : 0 < (1 + 100 * (x 0) ^ 2) ^ 2 := by positivity
  have hval : ∀ y, rungeF (x, y) = (1 + 100 * (x 0) ^ 2) ^ 2 * (y - rungeG x) := fun y ↦ by
    rw [rungeF_def, rungeG_def]; field_simp [hden.ne']
  rw [isOrientedCrossAt_def]
  exact ⟨Or.inl rfl,
    fun y hy ↦ by rw [one_mul, hval]; exact mul_neg_of_pos_of_neg hden (sub_neg.mpr hy.2),
    by rw [hval, sub_self, mul_zero],
    fun y hy ↦ by rw [one_mul, hval]; exact mul_pos hden (sub_pos.mpr hy.1)⟩

/-- `rungeF` satisfies Assumption 1 (`HasSingleJumpOn`) on `[-1, 1] × [-2, 2]`. -/
theorem rungeF_hasSingleJumpOn : HasSingleJumpOn rungeF (boxRect ![-1] ![1]) (-2) 2 :=
  ⟨by norm_num, fun x _ ↦ ⟨rungeG x, rungeG_mem_Ioo x, 1, rungeF_isOrientedCrossAt x⟩⟩

/-- Jump orientation of `rungeF` on `[-1, 1] × [-2, 2]` equals `1`. -/
theorem rungeF_jumpOrientation : jumpOrientation rungeF ![-1] ![1] (-2) 2 = 1 :=
  pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
    (Ioo_subset_Icc_self (rungeG_mem_Ioo _)) (rungeF_isOrientedCrossAt _)

/-- Vertical partial derivative `∂_y rungeF (x, y) = (1 + 100 x^2)^2 ≥ 1`. -/
theorem rungeF_deriv_y (x : Fin 1 → ℝ) (y : ℝ) :
    deriv (fun z ↦ rungeF (x, z)) y = (1 + 100 * (x 0) ^ 2) ^ 2 := by
  have hd : HasDerivAt (fun z ↦ rungeF (x, z)) ((1 + 100 * (x 0) ^ 2) ^ 2 * 1) y := by
    simpa [rungeF_def] using
      (((hasDerivAt_id y).const_mul ((1 + 100 * (x 0) ^ 2) ^ 2)).sub_const (1 - 100 * (x 0) ^ 2))
  simpa using hd.deriv

/-- `rungeG` solves `rungeF (x, rungeG x) = 0` everywhere on `ℝ^1`. -/
theorem rungeF_root (x : Fin 1 → ℝ) : rungeF (x, rungeG x) = 0 :=
  (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp (rungeF_isOrientedCrossAt x)).2.2.1

/-- The origin-vanishing shift `rungeF0` satisfies `HasSingleJumpOn` on `[-1, 1] × [-3, 1]`. -/
theorem rungeF0_hasSingleJumpOn : HasSingleJumpOn rungeF0 (boxRect ![-1] ![1]) (-3) 1 := by
  refine ⟨by norm_num, fun x _ ↦ ⟨rungeG0 x,
    ⟨by rw [rungeG0_def]; linarith [(rungeG_mem_Ioo x).1],
     by rw [rungeG0_def]; linarith [(rungeG_mem_Ioo x).2]⟩, 1, ?_⟩⟩
  have hc := isOrientedCrossAt_def _ _ _ _ _ _ |>.mp (rungeF_isOrientedCrossAt x)
  rw [isOrientedCrossAt_def]
  exact ⟨Or.inl rfl,
    fun y hy ↦ hc.2.1 (y + 1) ⟨by linarith [hy.1], by rw [rungeG0_def] at hy; linarith [hy.2]⟩,
    by rw [rungeF0_def, rungeG0_def, sub_add_cancel]; exact hc.2.2.1,
    fun y hy ↦ hc.2.2.2 (y + 1) ⟨by rw [rungeG0_def] at hy; linarith [hy.1], by linarith [hy.2]⟩⟩

/-- At `(0, 0)`, `rungeF0 (0, 0) = 0` and `∂_y rungeF0 (0, 0) = 1`. -/
theorem rungeF0_at_zero : rungeF0 (0, 0) = 0 ∧ deriv (fun y ↦ rungeF0 (0, y)) 0 = 1 := by
  refine ⟨by simp [rungeF0_def, rungeF_def], ?_⟩
  rw [show (fun y : ℝ ↦ rungeF0 (0, y)) = id from funext fun y ↦ by simp [rungeF0_def, rungeF_def]]
  exact (hasDerivAt_id (0 : ℝ)).deriv

/-! #### Exact Algebraic Formula for the Even-Order Runge Histopolants -/

private noncomputable def rungeNodePoly (m : ℕ) : ℝ[X] :=
  X * ∏ k ∈ Finset.Icc 1 m, (X ^ 2 - C (((k : ℝ) / m) ^ 2))

private noncomputable def rungeDenom (m : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 m, (1 / 100 + ((k : ℝ) / m) ^ 2)

private theorem rungeDenom_pos (m : ℕ) : 0 < rungeDenom m :=
  Finset.prod_pos fun _ _ ↦ by positivity

private theorem prod_X_sq_sub_mod_quad (s : Finset ℕ) (a : ℕ → ℝ) :
    ∃ Q : ℝ[X], ∏ k ∈ s, (X ^ 2 - C (a k)) - C (∏ k ∈ s, (-1 / 100 - a k)) =
      (1 + C 100 * X ^ 2) * Q := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨Q, hQ⟩ := ih
    have hfac : X ^ 2 - C (a j) = C (-1 / 100 - a j) + (1 + C 100 * X ^ 2) * C (1 / 100) := by
      have h100 : (C (100 : ℝ) * C (1 / 100 : ℝ) : ℝ[X]) = 1 := by rw [← map_mul]; norm_num
      have hsub : (C (-1 / 100 - a j) + C (1 / 100) : ℝ[X]) = -C (a j) := by
        rw [← map_add]; ring_nf; rw [map_neg]
      linear_combination X ^ 2 * h100.symm - hsub
    refine ⟨C (-1 / 100 - a j) * Q + C (1 / 100) * ∏ k ∈ s, (X ^ 2 - C (a k)), ?_⟩
    rw [Finset.prod_insert hj, Finset.prod_insert hj, map_mul, hfac]
    linear_combination C (-1 / 100 - a j) * hQ

private theorem exists_rungeAntiderivPoly {m : ℕ} (hm : 1 ≤ m) :
    ∃ P : ℝ[X], (1 + C 100 * X ^ 2) * P =
      X + C ((-1 : ℝ) ^ (m + 1) / rungeDenom m) * rungeNodePoly m ∧ P.natDegree ≤ 2 * m - 1 := by
  obtain ⟨Q, hQ⟩ := prod_X_sq_sub_mod_quad (Finset.Icc 1 m) (fun k ↦ ((k : ℝ) / m) ^ 2)
  set B : ℝ := (-1 : ℝ) ^ (m + 1) / rungeDenom m
  have hprod_sign :
      ∏ k ∈ Finset.Icc 1 m, (-1 / 100 - ((k : ℝ) / m) ^ 2) = (-1 : ℝ) ^ m * rungeDenom m := by
    rw [rungeDenom, show (-1 : ℝ) ^ m = ∏ _k ∈ Finset.Icc 1 m, (-1 : ℝ) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hBmul : B * ((-1 : ℝ) ^ m * rungeDenom m) = -1 := by
    have hD : rungeDenom m ≠ 0 := (rungeDenom_pos m).ne'
    have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ m = -1 := by
      rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]; norm_num
    dsimp only [B]; field_simp [hD]; linarith [hsign]
  set P : ℝ[X] := C B * X * Q
  have heq : (1 + C 100 * X ^ 2) * P = X + C B * rungeNodePoly m := by
    rw [hprod_sign] at hQ; rw [rungeNodePoly, eq_add_of_sub_eq' hQ]
    have h1 : C B * C ((-1 : ℝ) ^ m * rungeDenom m) = (-1 : ℝ[X]) := by
      rw [← map_mul, hBmul, map_neg, map_one]
    linear_combination -X * h1
  refine ⟨P, heq, ?_⟩
  by_cases hP : P = 0
  · simp [hP]
  have hquad_ne : (1 + C 100 * X ^ 2 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0; norm_num at this
  have hquad_deg : (1 + C 100 * X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt] <;>
      simp [natDegree_C_mul (show (100 : ℝ) ≠ 0 by norm_num)]
  have hω_deg : (rungeNodePoly m).natDegree ≤ 2 * m + 1 := by
    have hp : (∏ k ∈ Finset.Icc 1 m, (X ^ 2 - C (((k : ℝ) / m) ^ 2))).natDegree ≤ 2 * m :=
      (natDegree_prod_le _ _).trans <|
        (Finset.sum_le_sum (g := fun _ ↦ 2) fun k _ ↦ (natDegree_sub_le _ _).trans (by simp)).trans
          (by simp [mul_comm])
    have := natDegree_mul_le (p := X) (q := ∏ k ∈ Finset.Icc 1 m, (X ^ 2 - C (((k : ℝ) / m) ^ 2)))
    rw [rungeNodePoly]; rw [natDegree_X] at this; omega
  have hrhs_deg : (X + C B * rungeNodePoly m).natDegree ≤ 2 * m + 1 :=
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_X]; omega)
      ((natDegree_C_mul_le B _).trans hω_deg))
  have hmul_deg := natDegree_mul hquad_ne hP
  rw [heq, hquad_deg] at hmul_deg; omega

private theorem rungeNodePoly_eval_grid {m : ℕ} (hm : 1 ≤ m) {j : ℕ} (hj : j ≤ 2 * m) :
    (rungeNodePoly m).eval (-1 + (j : ℝ) / (m : ℝ)) = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rungeNodePoly, eval_mul, eval_X, eval_prod]
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := m - j) (by rw [Finset.mem_Icc]; omega)
      ?_)
    simp only [eval_sub, eval_pow, eval_X, eval_C, Nat.cast_sub hlt.le]; field_simp [hm0]; ring
  · exact mul_eq_zero_of_left (by rw [div_self hm0]; ring) _
  · refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := j - m) (by rw [Finset.mem_Icc]; omega)
      ?_)
    simp only [eval_sub, eval_pow, eval_X, eval_C, Nat.cast_sub hgt.le]; field_simp [hm0]; ring

private theorem evalGridPoly_fin1_eq_poly_of_cellData {f : (Fin 1 → ℝ) × ℝ → ℝ}
    {c d : ℝ} {M : ℕ} (hM : 0 < M) {Q : ℝ[X]} (hdeg : Q.natDegree < M)
    (hcell : ∀ α : ∀ _ : Fin 1, Fin M,
      ∫ x in gridBlock ![-1] ![1] (fun _ ↦ M) α, Q.eval (x 0) =
        cellData f ![-1] ![1] c d (fun _ ↦ M) α) (t : ℝ) :
    evalGridPoly (fun _ ↦ M) (polyCoeffTensor f ![-1] ![1] 0 c d (fun _ ↦ M)) 0 ![t] =
      Q.eval t := by
  let cQ : (∀ _ : Fin 1, Fin M) → ℝ := fun β ↦ Q.coeff (β 0 : ℕ)
  have heval : ∀ x : Fin 1 → ℝ, evalGridPoly (fun _ ↦ M) cQ 0 x = Q.eval (x 0) := fun x ↦ by
    rw [evalGridPoly_def, show ∑ β : (∀ _ : Fin 1, Fin M),
        cQ β * ∏ k : Fin 1, (x k - (0 : Fin 1 → ℝ) k) ^ (β k : ℕ) =
        ∑ j : Fin M, Q.coeff (j : ℕ) * (x 0) ^ (j : ℕ) from
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin M)) _ _ fun β ↦ by simp [cQ],
      Fin.sum_univ_eq_sum_range (fun j ↦ Q.coeff j * (x 0) ^ j), ← eval_eq_sum_range' hdeg]
  have hcoeff : cQ = polyCoeffTensor f ![-1] ![1] 0 c d (fun _ ↦ M) := by
    rw [polyCoeffTensor_def]
    exact eq_hadamardTensor_inv_of_setIntegral_gridBlock_eq
      (fun k ↦ by fin_cases k; norm_num) (fun _ ↦ hM) fun α ↦ by simpa only [heval] using hcell α
  rw [← hcoeff, heval]; rfl

private theorem runge_poly_deriv_integral_eq {m : ℕ} (hm : 1 ≤ m) {P : ℝ[X]}
    (hP : (1 + C 100 * X ^ 2) * P =
      X + C ((-1 : ℝ) ^ (m + 1) / rungeDenom m) * rungeNodePoly m)
    (α : ∀ _ : Fin 1, Fin (2 * m)) :
    ∫ x in gridBlock ![-1] ![1] (fun _ ↦ 2 * m) α, P.derivative.eval (x 0) =
      ∫ x in gridBlock ![-1] ![1] (fun _ ↦ 2 * m) α, rungeG x := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hstep : gridStep ![-1] ![1] (fun _ ↦ 2 * m) 0 = 1 / (m : ℝ) := by
    rw [gridStep_def]; simp only [Matrix.cons_val_zero]; push_cast; field_simp [hm0]; ring
  set l : Fin 1 → ℝ := fun k ↦ ![-1] k + (α k : ℝ) * gridStep ![-1] ![1] (fun _ ↦ 2 * m) k
  set r : Fin 1 → ℝ := fun k ↦ ![-1] k + ((α k : ℝ) + 1) * gridStep ![-1] ![1] (fun _ ↦ 2 * m) k
  have hlr : l 0 ≤ r 0 := by
    dsimp only [l, r]; rw [hstep]; linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) m)]
  have hfin1 : ∀ h : ℝ → ℝ, ∫ x in boxRect l r, h (x 0) = ∫ s in (l 0)..(r 0), h s := fun h ↦ by
    have h1 := setIntegral_boxRect_prod l r (fun _ s ↦ h s); simp only [Fin.prod_univ_one] at h1
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlr]
  rw [gridBlock_def, hfin1 (fun s ↦ P.derivative.eval s),
    show (fun x : Fin 1 → ℝ ↦ rungeG x) = fun x ↦ rungeG ![x 0] from
      funext fun x ↦ by simp [rungeG_def], hfin1 (fun s ↦ rungeG ![s])]
  have hderivG : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ u / (1 + 100 * u ^ 2)) (rungeG ![s]) s := by
    intro s
    have hd : HasDerivAt (fun u : ℝ ↦ 1 + 100 * u ^ 2) (100 * (2 * s)) s := by
      simpa using ((hasDerivAt_pow 2 s).const_mul (100 : ℝ)).const_add (1 : ℝ)
    convert (hasDerivAt_id' s).fun_div hd (by positivity) using 1
    rw [rungeG_def]; simp only [Matrix.cons_val_zero]; ring
  have hcontG : Continuous (fun s : ℝ ↦ rungeG ![s]) :=
    (continuousOn_univ.mp rungeG_analyticOnNhd.continuousOn).comp
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
  have hP_grid : ∀ j ≤ 2 * m, P.eval (-1 + (j : ℝ) / (m : ℝ)) =
      (-1 + (j : ℝ) / (m : ℝ)) / (1 + 100 * (-1 + (j : ℝ) / (m : ℝ)) ^ 2) := fun j hj ↦ by
    have h1 := congrArg (fun q : ℝ[X] ↦ q.eval (-1 + (j : ℝ) / (m : ℝ))) hP
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_pow, eval_X,
      rungeNodePoly_eval_grid hm hj, mul_zero, add_zero] at h1
    exact eq_div_of_mul_eq (by positivity) (by linarith)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ P.hasDerivAt s)
      (P.derivative.continuous.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderivG s)
      (hcontG.intervalIntegrable _ _),
    show l 0 = -1 + ((α 0 : ℕ) : ℝ) / (m : ℝ) by
      dsimp only [l]; rw [hstep]; simp only [Matrix.cons_val_zero]; ring,
    show r 0 = -1 + (((α 0 : ℕ) + 1 : ℕ) : ℝ) / (m : ℝ) by
      dsimp only [r]; rw [hstep]; simp only [Matrix.cons_val_zero]; push_cast; ring,
    hP_grid (α 0 : ℕ) (le_of_lt (α 0).isLt), hP_grid ((α 0 : ℕ) + 1) (Nat.succ_le_of_lt (α 0).isLt)]

private theorem runge_histo_eq_poly_deriv {m : ℕ} (hm : 1 ≤ m) {P : ℝ[X]}
    (hP : (1 + C 100 * X ^ 2) * P =
      X + C ((-1 : ℝ) ^ (m + 1) / rungeDenom m) * rungeNodePoly m)
    (hdeg : P.natDegree ≤ 2 * m - 1) (t : ℝ) :
    evalGridPoly (fun _ ↦ 2 * m)
        (polyCoeffTensor rungeF ![-1] ![1] 0 (-2) 2 (fun _ ↦ 2 * m)) 0 ![t] =
      P.derivative.eval t :=
  evalGridPoly_fin1_eq_poly_of_cellData (by omega) ((natDegree_derivative_le P).trans_lt (by omega))
    (fun α ↦ by
      rw [cellData_eq_setIntegral_of_hasSingleJumpOn (fun k ↦ by fin_cases k; norm_num)
        (fun _ ↦ by omega) (rungeF_analyticOnNhd.continuousOn.mono (subset_univ _))
        rungeF_hasSingleJumpOn
        ((rungeG_analyticOnNhd.continuousOn.mono (subset_univ _)).integrableOn_compact
          (isCompact_boxRect _ _))
        (fun x _ ↦ ⟨Ioo_subset_Icc_self (rungeG_mem_Ioo x), rungeF_root x⟩) α]
      exact runge_poly_deriv_integral_eq hm hP α) t

private theorem factorial_mul_prod_Icc_add (a r : ℕ) :
    a.factorial * ∏ k ∈ Finset.Icc 1 r, (a + k) = (a + r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by ext; simp; omega,
      Finset.prod_insert (by simp), mul_left_comm, ih,
      show a + (r + 1) = (a + r) + 1 by omega, Nat.factorial_succ]

private theorem deriv_rungeNodePoly_one {m : ℕ} (hm : 1 ≤ m) :
    (rungeNodePoly m).derivative.eval 1 = ((2 * m).factorial : ℝ) / (m : ℝ) ^ (2 * m) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set H : ℝ[X] := X * (X + 1) * ∏ k ∈ Finset.Icc 1 (m - 1), (X ^ 2 - C (((k : ℝ) / m) ^ 2))
  have hfac : rungeNodePoly m = (X - 1) * H := by
    rw [rungeNodePoly, show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.prod_insert (by simp; omega), div_self hm0, one_pow, map_one]
    dsimp only [H]; ring
  have hderiv : (rungeNodePoly m).derivative.eval 1 =
      2 * ∏ k ∈ Finset.Icc 1 (m - 1), (1 - ((k : ℝ) / m) ^ 2) := by
    simp [hfac, derivative_mul, H, one_add_one_eq_two, eval_prod]
  have hprod_eq : ∏ k ∈ Finset.Icc 1 (m - 1), (1 - ((k : ℝ) / m) ^ 2) =
      (((∏ k ∈ Finset.Icc 1 (m - 1), (m - k)) * (∏ k ∈ Finset.Icc 1 (m - 1), (m + k)) : ℕ) : ℝ) /
        (m : ℝ) ^ (2 * (m - 1)) := by
    have hden_pow : (m : ℝ) ^ (2 * (m - 1)) = ∏ _k ∈ Finset.Icc 1 (m - 1), (m : ℝ) ^ 2 := by
      rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul, mul_comm]
    rw [hden_pow, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Nat.cast_sub (by omega : k ≤ m), Nat.cast_add]; field_simp [hm0]; ring
  have h1 : ∏ k ∈ Finset.Icc 1 (m - 1), (m - k) = (m - 1).factorial := by
    have hbij : ∏ k ∈ Finset.Icc 1 (m - 1), (m - k) = ∏ j ∈ Finset.Icc 1 (m - 1), (0 + j) :=
      Finset.prod_nbij' (fun k ↦ m - k) (fun j ↦ m - j)
        (fun _ hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; omega)
        (fun _ hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ by simp)
    have hfac := factorial_mul_prod_Icc_add 0 (m - 1)
    simpa [Nat.factorial_zero] using hbij.trans (by simpa using hfac)
  have hnat : (2 : ℝ) * (m : ℝ) ^ 2 *
      (((∏ k ∈ Finset.Icc 1 (m - 1), (m - k)) * (∏ k ∈ Finset.Icc 1 (m - 1), (m + k)) : ℕ) : ℝ) =
      ((2 * m).factorial : ℝ) := by
    have h2 : m.factorial * ∏ k ∈ Finset.Icc 1 (m - 1), (m + k) = (2 * m - 1).factorial := by
      simpa [show m + (m - 1) = 2 * m - 1 by omega] using factorial_mul_prod_Icc_add m (m - 1)
    have h3 : m * (m - 1).factorial = m.factorial := by
      cases m with | zero => omega | succ r => simp [Nat.factorial_succ]
    have h4 : 2 * m * (2 * m - 1).factorial = (2 * m).factorial := by
      have h2m : 2 * m - 1 + 1 = 2 * m := by omega
      conv_rhs => rw [← h2m, Nat.factorial_succ, h2m]
    exact_mod_cast (by
      calc 2 * m ^ 2 * ((∏ k ∈ Finset.Icc 1 (m - 1), (m - k)) *
              (∏ k ∈ Finset.Icc 1 (m - 1), (m + k)))
          = 2 * m * ((m * (m - 1).factorial) * ∏ k ∈ Finset.Icc 1 (m - 1), (m + k)) := by
              rw [h1]; ring
        _ = (2 * m).factorial := by rw [h3, h2, h4])
  rw [hderiv, hprod_eq, show (m : ℝ) ^ (2 * m) = (m : ℝ) ^ 2 * (m : ℝ) ^ (2 * (m - 1)) by
      rw [← pow_add]; congr 1; omega, ← hnat]
  field_simp [hm0]

/-- Exact closed-form evaluation at `x = ![1]` of the degree-`< 2m` histopolation polynomial for
`rungeF` on `[-1, 1] × [-2, 2]`. -/
theorem runge_histo_eval_one {m : ℕ} (hm : 1 ≤ m) :
    101 * evalGridPoly (fun _ ↦ 2 * m)
        (polyCoeffTensor rungeF ![-1] ![1] 0 (-2) 2 (fun _ ↦ 2 * m)) 0 ![1] =
      -99 / 101 +
        (-1 : ℝ) ^ (m + 1) * (((2 * m).factorial : ℝ) / (m : ℝ) ^ (2 * m)) /
          ∏ k ∈ Finset.Icc 1 m, (1 / 100 + ((k : ℝ) / m) ^ 2) := by
  obtain ⟨P, hP, hdeg⟩ := exists_rungeAntiderivPoly hm
  rw [runge_histo_eq_poly_deriv hm hP hdeg 1]
  have hP1 : P.eval 1 = 1 / 101 := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnode1 : (rungeNodePoly m).eval 1 = 0 := by
      have := rungeNodePoly_eval_grid hm (j := 2 * m) le_rfl
      rwa [show (-1 : ℝ) + ((2 * m : ℕ) : ℝ) / (m : ℝ) = 1 by push_cast; field_simp [hm0]; ring]
        at this
    have h1 := congrArg (fun q : ℝ[X] ↦ q.eval 1) hP
    simp only [eval_mul, eval_add, eval_one, eval_C, eval_pow, eval_X, hnode1, mul_zero,
      add_zero] at h1
    linarith
  have hd := congrArg (fun q : ℝ[X] ↦ q.derivative.eval 1) hP
  simp only [derivative_mul, derivative_add, derivative_one, derivative_C, derivative_X,
    derivative_pow, zero_add, Nat.cast_ofNat, mul_one, eval_add, eval_mul, eval_C, eval_pow,
    eval_X, eval_one, zero_mul, hP1, deriv_rungeNodePoly_one hm] at hd
  rw [← rungeDenom]; ring_nf at hd ⊢; linarith

/-- The even-order histopolation polynomial for the origin-vanishing shift `rungeF0` equals the
corresponding `rungeF` histopolant shifted down by `1`. -/
theorem runge0_histo_eq_sub_one {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    evalGridPoly (fun _ ↦ 2 * m)
        (polyCoeffTensor rungeF0 ![-1] ![1] 0 (-3) 1 (fun _ ↦ 2 * m)) 0 ![t] =
      evalGridPoly (fun _ ↦ 2 * m)
        (polyCoeffTensor rungeF ![-1] ![1] 0 (-2) 2 (fun _ ↦ 2 * m)) 0 ![t] - 1 := by
  obtain ⟨P, hP, hdeg⟩ := exists_rungeAntiderivPoly hm
  rw [runge_histo_eq_poly_deriv hm hP hdeg t]
  have hdegQ : (P.derivative - 1).natDegree < 2 * m :=
    (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_derivative_le P).trans_lt (by omega))
      (by simp; omega))
  simpa only [eval_sub, eval_one] using
    evalGridPoly_fin1_eq_poly_of_cellData (f := rungeF0) (c := -3) (d := 1) (by omega) hdegQ
      (fun α ↦ by
        rw [cellData_eq_setIntegral_of_hasSingleJumpOn (fun k ↦ by fin_cases k; norm_num)
          (fun _ ↦ by omega) (rungeF0_analyticOnNhd.continuousOn.mono (subset_univ _))
          rungeF0_hasSingleJumpOn
          ((rungeG0_analyticOnNhd.continuousOn.mono (subset_univ _)).integrableOn_compact
            (isCompact_boxRect _ _))
          (fun x _ ↦ ⟨⟨by rw [rungeG0_def]; linarith [(rungeG_mem_Ioo x).1],
            by rw [rungeG0_def]; linarith [(rungeG_mem_Ioo x).2]⟩,
            by rw [rungeF0_def, rungeG0_def, sub_add_cancel]; exact rungeF_root x⟩) α]
        have hvol_ne : volume (gridBlock ![-1] ![1] (fun _ ↦ 2 * m) α) ≠ ⊤ := by
          rw [gridBlock_def, volume_boxRect]; simp
        have hsub := gridBlock_subset_boxRect (ξ := ![-1]) (η := ![1])
          (fun k ↦ by fin_cases k; norm_num) (fun _ ↦ by omega) α
        have hp_int : IntegrableOn (fun x : Fin 1 → ℝ ↦ P.derivative.eval (x 0))
            (gridBlock ![-1] ![1] (fun _ ↦ 2 * m) α) volume :=
          (P.derivative.continuous.comp (continuous_apply 0)).continuousOn.integrableOn_compact
            (isCompact_boxRect _ _)
        simp_rw [eval_sub, eval_one, rungeG0_def]
        rw [integral_sub hp_int (integrableOn_const (hs := hvol_ne)),
          integral_sub
            (((rungeG_analyticOnNhd.continuousOn.mono (subset_univ _)).integrableOn_compact
              (isCompact_boxRect _ _)).mono_set hsub) (integrableOn_const (hs := hvol_ne)),
          runge_poly_deriv_integral_eq hm hP α]) t

/-! #### Exponential Divergence and Banach–Steinhaus Weak-Star Refutations -/

private theorem factorial_ratio_ge {m : ℕ} (hm : 1 ≤ m) :
    (8 / 15 : ℝ) ^ m ≤ ((2 * m).factorial : ℝ) / (m : ℝ) ^ (2 * m) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Real.exp 2 ≤ 15 / 2 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have h0 := Real.pow_div_factorial_le_exp (x := 2 * (m : ℝ)) (by positivity) (2 * m)
  rw [show 2 * (m : ℝ) = (m : ℝ) * 2 by ring, Real.exp_nat_mul, div_le_iff₀ (by positivity)] at h0
  have h1 : (4 : ℝ) ^ m * (m : ℝ) ^ (2 * m) ≤ (15 / 2 : ℝ) ^ m * ((2 * m).factorial : ℝ) := by
    calc (4 : ℝ) ^ m * (m : ℝ) ^ (2 * m) = ((m : ℝ) * 2) ^ (2 * m) := by
          rw [mul_pow, show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num, mul_comm]
      _ ≤ (Real.exp 2) ^ m * ((2 * m).factorial : ℝ) := h0
      _ ≤ (15 / 2 : ℝ) ^ m * ((2 * m).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hexp m) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (15 / 2 : ℝ) ^ m)
  calc (15 / 2 : ℝ) ^ m * ((8 / 15 : ℝ) ^ m * (m : ℝ) ^ (2 * m))
      = ((15 / 2 : ℝ) * (8 / 15 : ℝ)) ^ m * (m : ℝ) ^ (2 * m) := by rw [mul_pow]; ring
    _ = (4 : ℝ) ^ m * (m : ℝ) ^ (2 * m) := by norm_num
    _ ≤ (15 / 2 : ℝ) ^ m * ((2 * m).factorial : ℝ) := h1

private theorem rungeDenom_le {m : ℕ} (hm : 1 ≤ m) :
    rungeDenom m ≤ (101 / 52 : ℝ) * (13 / 25 : ℝ) ^ m := by
  set q := m / 2; set r := m % 2
  have hqr : 2 * q + r = m := Nat.div_add_mod m 2
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set s1 := Finset.Icc 1 q; set s2 := Finset.Icc (q + 1) m
  have hd12 : Disjoint s1 s2 := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    simp only [s1, s2, Finset.mem_Icc] at h1 h2; omega
  have hunion : Finset.Icc 1 m = s1 ∪ s2 := by
    ext k; simp only [Finset.mem_union, s1, s2, Finset.mem_Icc]; omega
  have hpiece : ∀ (s : Finset ℕ) (B : ℝ), (∀ k ∈ s, (k : ℝ) / (m : ℝ) ≤ B) →
      ∏ k ∈ s, (1 / 100 + ((k : ℝ) / m) ^ 2) ≤ (1 / 100 + B ^ 2) ^ s.card := fun s B hB ↦ by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun k hk ↦ ?_
    nlinarith [hB k hk, div_nonneg (Nat.cast_nonneg (α := ℝ) k) hm0.le]
  have hb1 : ∏ k ∈ s1, (1 / 100 + ((k : ℝ) / m) ^ 2) ≤ (26 / 100 : ℝ) ^ q := by
    have h := hpiece s1 (1 / 2) fun k hk ↦ by
      simp only [s1, Finset.mem_Icc] at hk
      rw [div_le_div_iff₀ hm0 (by norm_num)]; exact_mod_cast (by omega : k * 2 ≤ 1 * m)
    rw [show s1.card = q by simp [s1]] at h; exact h.trans_eq (by norm_num)
  have hb2 : ∏ k ∈ s2, (1 / 100 + ((k : ℝ) / m) ^ 2) ≤ (101 / 100 : ℝ) ^ (q + r) := by
    have h := hpiece s2 1 fun k hk ↦ by
      simp only [s2, Finset.mem_Icc] at hk; exact (div_le_one hm0).mpr (by exact_mod_cast hk.2)
    rw [show s2.card = q + r by simp [s2]; omega] at h; exact h.trans_eq (by norm_num)
  have hpow_r : (101 / 100 : ℝ) ^ r ≤ (101 / 52 : ℝ) * (13 / 25 : ℝ) ^ r := by
    rw [show (101 / 100 : ℝ) ^ r = (101 / 52 : ℝ) ^ r * (13 / 25 : ℝ) ^ r by
      rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 101 / 52) (by omega : r ≤ 1))
      (by positivity)
  rw [rungeDenom, hunion, Finset.prod_union hd12]
  calc _ ≤ (26 / 100 : ℝ) ^ q * (101 / 100 : ℝ) ^ (q + r) := by gcongr
    _ = ((26 / 100 : ℝ) * (101 / 100)) ^ q * (101 / 100 : ℝ) ^ r := by rw [pow_add, mul_pow]; ring
    _ ≤ ((13 / 25 : ℝ) ^ 2) ^ q * ((101 / 52 : ℝ) * (13 / 25 : ℝ) ^ r) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) q) hpow_r (by positivity)
          (by positivity)
    _ = (101 / 52 : ℝ) * (13 / 25 : ℝ) ^ m := by rw [← pow_mul, mul_left_comm, ← pow_add, hqr]

/-- Exponential divergence at `x = ![1]` of the even-order Runge histopolation polynomials. -/
theorem runge_histo_eval_one_tendsto_atTop :
    Tendsto
      (fun m : ℕ ↦ |evalGridPoly (fun _ ↦ 2 * m)
        (polyCoeffTensor rungeF ![-1] ![1] 0 (-2) 2 (fun _ ↦ 2 * m)) 0 ![1]|)
      atTop atTop := by
  have hgrow : Tendsto (fun m : ℕ ↦ (52 / 101 ^ 2 : ℝ) * (40 / 39 : ℝ) ^ m - 1) atTop atTop :=
    (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hgrow
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hden_pos : 0 < rungeDenom m := rungeDenom_pos m
  have hterm : (52 / 101 : ℝ) * (40 / 39 : ℝ) ^ m ≤
      (((2 * m).factorial : ℝ) / (m : ℝ) ^ (2 * m)) / rungeDenom m := by
    rw [le_div_iff₀ hden_pos]
    calc (52 / 101 : ℝ) * (40 / 39 : ℝ) ^ m * rungeDenom m
        ≤ (52 / 101 : ℝ) * (40 / 39 : ℝ) ^ m * ((101 / 52 : ℝ) * (13 / 25 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (rungeDenom_le hm) (by positivity)
      _ = (8 / 15 : ℝ) ^ m := by
          rw [show (52 / 101 : ℝ) * (40 / 39 : ℝ) ^ m * ((101 / 52 : ℝ) * (13 / 25 : ℝ) ^ m) =
              ((52 / 101 : ℝ) * (101 / 52)) * ((40 / 39 : ℝ) * (13 / 25)) ^ m by
            rw [mul_pow]; ring]
          norm_num
      _ ≤ ((2 * m).factorial : ℝ) / (m : ℝ) ^ (2 * m) := factorial_ratio_ge hm
  set val := evalGridPoly (fun _ ↦ 2 * m)
    (polyCoeffTensor rungeF ![-1] ![1] 0 (-2) 2 (fun _ ↦ 2 * m)) 0 ![1]
  set big := (-1 : ℝ) ^ (m + 1) * (((2 * m).factorial : ℝ) / (m : ℝ) ^ (2 * m)) / rungeDenom m
  have habs_big : |big| = (((2 * m).factorial : ℝ) / (m : ℝ) ^ (2 * m)) / rungeDenom m := by
    simp only [big, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * m).factorial : ℝ) / (m : ℝ) ^ (2 * m)),
      abs_of_pos hden_pos]
  have h101 : 101 * |val| = |-99 / 101 + big| := by
    conv_lhs =>
      rw [← abs_of_pos (a := (101 : ℝ)) (by norm_num), ← abs_mul, runge_histo_eval_one hm,
        ← rungeDenom]
  have htri : |big| - 99 / 101 ≤ |-99 / 101 + big| := by
    simpa [add_comm, show |(-99 / 101 : ℝ)| = 99 / 101 by norm_num] using
      abs_sub_abs_le_abs_add big (-99 / 101)
  linarith

/-- For any function `h` continuous on `boxRect ![-1] ![1]`, the dual operator norm of
`Lp.toDual ℝ (volume.restrict (boxRect ![-1] ![1])) ⊤ 1 (hh.toLp h)` bounds `|h ![1]|`. -/
theorem abs_eval_one_le_norm_toDual_boxRect {h : (Fin 1 → ℝ) → ℝ}
    (hcont : ContinuousOn h (boxRect ![-1] ![1]))
    (hh : MemLp h ⊤ (volume.restrict (boxRect ![-1] ![1]))) :
    |h ![1]| ≤
      ‖MeasureTheory.Lp.toDual ℝ (volume.restrict (boxRect ![-1] ![1])) ⊤ 1 (hh.toLp h)‖ := by
  set R : Set (Fin 1 → ℝ) := boxRect ![-1] ![1]
  set μ : Measure (Fin 1 → ℝ) := volume.restrict R
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_boxRect ![-1] ![1]
  set Λ := MeasureTheory.Lp.toDual ℝ μ ⊤ 1 (hh.toLp h)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousWithinAt_iff.mp
    (hcont ![1] (mem_boxRect.mpr fun k ↦ by fin_cases k; norm_num)) ε hε
  set δ : ℝ := min (1 : ℝ) (δ₀ / 2)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hδ₀)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_lt : δ < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  set S : Set (Fin 1 → ℝ) := boxRect ![1 - δ] ![1]
  have hS_sub : S ⊆ R := fun x hx ↦ mem_boxRect.mpr fun k ↦ by
    fin_cases k; have h0 := mem_boxRect.mp hx 0; simp only [Matrix.cons_val_zero] at h0
    change -1 ≤ x 0 ∧ x 0 ≤ 1; exact ⟨by linarith [h0.1], h0.2⟩
  have hS_meas : MeasurableSet S := measurableSet_boxRect _ _
  have hμS_eq : μ S = ENNReal.ofReal δ := by
    rw [Measure.restrict_apply hS_meas, inter_eq_self_of_subset_left hS_sub, volume_boxRect]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, sub_sub_cancel]
  have hμS_ne : μ S ≠ ⊤ := by rw [hμS_eq]; exact ENNReal.ofReal_ne_top
  set φ : Lp ℝ 1 μ := indicatorConstLp (1 : ℝ≥0∞) hS_meas hμS_ne (1 : ℝ)
  have hnorm_φ : ‖φ‖ = δ := by
    rw [norm_indicatorConstLp (by norm_num) ENNReal.one_ne_top, Measure.real, hμS_eq,
      ENNReal.toReal_ofReal hδ_pos.le]; norm_num
  have hΛφ : Λ φ = ∫ x in S, h x := by
    rw [MeasureTheory.Lp.toDual_indicatorConstLp, mul_one,
      Measure.restrict_restrict hS_meas, inter_eq_self_of_subset_left hS_sub]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hS_sub hh.coeFn_toLp)
  have hS_vol : volume.real S = δ := by
    rw [measureReal_boxRect fun k ↦ by fin_cases k; simp; linarith]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, sub_sub_cancel]
  have hS_ne : volume S ≠ ⊤ := by rw [volume_boxRect]; simp
  have hclose : |(∫ x in S, h x) - δ * h ![1]| ≤ δ * ε := by
    rw [← show ∫ x in S, (h x - h ![1]) = (∫ x in S, h x) - δ * h ![1] by
      rw [integral_sub ((hcont.mono hS_sub).integrableOn_compact (isCompact_boxRect _ _))
          (integrableOn_const (hs := hS_ne)), setIntegral_const, smul_eq_mul, hS_vol]]
    have hbound : ∀ x ∈ S, ‖h x - h ![1]‖ ≤ ε := fun x hx ↦ by
      have hdist : dist x ![1] < δ₀ := (dist_pi_lt_iff hδ₀).mpr fun k ↦ by
        fin_cases k; have h0 := mem_boxRect.mp hx 0; simp only [Matrix.cons_val_zero] at h0
        change |x 0 - 1| < δ₀; rw [abs_lt]; exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
      simpa [Real.dist_eq] using (hball (hS_sub hx) hdist).le
    have h := norm_setIntegral_le_of_norm_le_const hS_ne.lt_top hbound
    rw [Real.norm_eq_abs, hS_vol] at h; exact h.trans (le_of_eq (mul_comm _ _))
  have htri := abs_sub_abs_le_abs_sub (δ * h ![1]) (∫ x in S, h x)
  rw [abs_mul, abs_of_pos hδ_pos, abs_sub_comm] at htri
  have h2 : |∫ x in S, h x| ≤ ‖Λ‖ * δ := by
    rw [← hΛφ]; simpa [Real.norm_eq_abs, hnorm_φ] using Λ.le_opNorm φ
  exact le_of_mul_le_mul_left (by linarith) hδ_pos

private theorem not_weakStar_tendsto_of_unbounded_at_one {gSeq : ℕ → (Fin 1 → ℝ) → ℝ}
    {g : (Fin 1 → ℝ) → ℝ} (hcont : ∀ k, ContinuousOn (gSeq k) (boxRect ![-1] ![1]))
    (hg : MemLp g ⊤ (volume.restrict (boxRect ![-1] ![1])))
    (hunbdd : ∀ C : ℝ, ∃ k : ℕ, C < |gSeq k ![1]|) :
    ¬ Tendsto (fun k ↦ toWeakStarL1Dual (boxRect ![-1] ![1]) (gSeq k)
          (memLp_top_of_continuousOn_boxRect (hcont k)))
        atTop (𝓝 (toWeakStarL1Dual (boxRect ![-1] ![1]) g hg)) := by
  intro htend
  set μ : Measure (Fin 1 → ℝ) := volume.restrict (boxRect ![-1] ![1])
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_boxRect ![-1] ![1]
  let Λ : ℕ → Lp ℝ 1 μ →L[ℝ] ℝ := fun k ↦
    MeasureTheory.Lp.toDual ℝ μ ⊤ 1 ((memLp_top_of_continuousOn_boxRect (hcont k)).toLp (gSeq k))
  have hpt : ∀ φ : Lp ℝ 1 μ, ∃ C : ℝ, ∀ k : ℕ, ‖Λ k φ‖ ≤ C := fun φ ↦ by
    have hΛ_eq : ∀ k, Λ k φ = ∫ x in boxRect ![-1] ![1], gSeq k x * φ x := fun k ↦ by
      rw [MeasureTheory.Lp.toDual_apply]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_top_of_continuousOn_boxRect (hcont k)).coeFn_toLp] with x hx; rw [hx]
    have hconv : Tendsto (fun k ↦ Λ k φ) atTop (𝓝 (∫ x in boxRect ![-1] ![1], g x * φ x)) := by
      simpa only [hΛ_eq] using (tendsto_toWeakStarL1Dual_iff.mp htend) φ
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hconv).subset_closedBall 0
    exact ⟨C, fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨k, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  obtain ⟨k, hk⟩ := hunbdd C
  linarith [hC k, abs_eval_one_le_norm_toDual_boxRect (hcont k)
    (memLp_top_of_continuousOn_boxRect (hcont k))]

/-- **Counterexample to fixed-rectangle Theorem 4.2**: although `rungeG` is globally real-analytic
and `rungeF` satisfies `HasSingleJumpOn` on `[-1, 1] × [-2, 2]`, the equispaced histopolation
polynomials `\tilde g_N` do NOT converge weak-star to `rungeG` in `L^∞([-1, 1])`. -/
theorem runge_not_weakStar_tendsto :
    ¬ Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect ![-1] ![1])
          (evalGridPoly (fun _ ↦ N)
            (polyCoeffTensor rungeF ![-1] ![1] 0 (-2) 2 (fun _ ↦ N)) 0)
          (memLp_top_of_continuousOn_boxRect (continuous_evalGridPoly _ _ _).continuousOn))
        atTop (𝓝 (toWeakStarL1Dual (boxRect ![-1] ![1]) rungeG
          (memLp_top_of_continuousOn_boxRect
            (rungeG_analyticOnNhd.continuousOn.mono (subset_univ _))))) :=
  not_weakStar_tendsto_of_unbounded_at_one
    (fun _ ↦ (continuous_evalGridPoly _ _ _).continuousOn) _ fun C ↦
      let ⟨m, hm⟩ := (tendsto_atTop.mp runge_histo_eval_one_tendsto_atTop (C + 1)).exists
      ⟨2 * m, by linarith⟩

/-- **Counterexample to fixed-rectangle Corollary 4.2.1**: for the origin-vanishing shift `rungeF0`
with `rungeF0 (0, 0) = 0`, `∂_y rungeF0 (0, 0) = 1 ≠ 0`, and globally real-analytic root `rungeG0`,
the equispaced histopolation polynomials fail to converge weak-star to `rungeG0` on `[-1, 1]`. -/
theorem runge0_not_weakStar_tendsto :
    ¬ Tendsto
        (fun N : ℕ ↦ toWeakStarL1Dual (boxRect ![-1] ![1])
          (evalGridPoly (fun _ ↦ N)
            (polyCoeffTensor rungeF0 ![-1] ![1] 0 (-3) 1 (fun _ ↦ N)) 0)
          (memLp_top_of_continuousOn_boxRect (continuous_evalGridPoly _ _ _).continuousOn))
        atTop (𝓝 (toWeakStarL1Dual (boxRect ![-1] ![1]) rungeG0
          (memLp_top_of_continuousOn_boxRect
            (rungeG0_analyticOnNhd.continuousOn.mono (subset_univ _))))) :=
  not_weakStar_tendsto_of_unbounded_at_one
    (fun _ ↦ (continuous_evalGridPoly _ _ _).continuousOn) _ fun C ↦ by
      obtain ⟨m, hmC, hm1⟩ := ((tendsto_atTop.mp runge_histo_eval_one_tendsto_atTop (C + 2)).and
        (eventually_ge_atTop 1)).exists
      refine ⟨2 * m, ?_⟩
      rw [runge0_histo_eq_sub_one hm1 1]
      have h := abs_sub_abs_le_abs_sub (evalGridPoly (fun _ ↦ 2 * m)
        (polyCoeffTensor rungeF ![-1] ![1] 0 (-2) 2 (fun _ ↦ 2 * m)) 0 ![1]) 1
      simp only [abs_one] at h; linarith

/-- **Counterexample to the weak-star convergence claim in Remark (ii) (line 2199)**: even along
the dyadic subsequence `N = 2 ^ k` (where `remark_dyadic_zero_integral` holds identically), the
histopolation polynomials for `rungeF` fail to converge weak-star to `rungeG` in `L^∞([-1, 1])`. -/
theorem runge_dyadic_not_weakStar_tendsto :
    ¬ Tendsto
        (fun k : ℕ ↦ toWeakStarL1Dual (boxRect ![-1] ![1])
          (evalGridPoly (fun _ ↦ 2 ^ k)
            (polyCoeffTensor rungeF ![-1] ![1] 0 (-2) 2 (fun _ ↦ 2 ^ k)) 0)
          (memLp_top_of_continuousOn_boxRect (continuous_evalGridPoly _ _ _).continuousOn))
        atTop (𝓝 (toWeakStarL1Dual (boxRect ![-1] ![1]) rungeG
          (memLp_top_of_continuousOn_boxRect
            (rungeG_analyticOnNhd.continuousOn.mono (subset_univ _))))) :=
  not_weakStar_tendsto_of_unbounded_at_one
    (fun _ ↦ (continuous_evalGridPoly _ _ _).continuousOn) _ fun C ↦ by
      obtain ⟨M, hM⟩ := eventually_atTop.mp
        (tendsto_atTop.mp runge_histo_eval_one_tendsto_atTop (C + 1))
      refine ⟨M + 1, ?_⟩
      rw [show 2 ^ (M + 1) = 2 * 2 ^ M by ring]
      linarith [hM (2 ^ M) (Nat.le_of_lt Nat.lt_two_pow_self)]

end RungeCounterexample

/-! ### Part 3: Section 4 Examples (Sphere and Kepler's Equation) -/

section Section4Examples

/-! #### Example 4.1: Unit Sphere `x^2 + y^2 + z^2 - 1 = 0` -/

/-- Implicit surface `f(x, y, z) = x^2 + y^2 + z^2 - 1` from Example 4.1 (`\label{sphere_ex}`). -/
def ex41Sphere (p : (Fin 2 → ℝ) × ℝ) : ℝ := (p.1 0) ^ 2 + (p.1 1) ^ 2 + p.2 ^ 2 - 1

theorem ex41Sphere_def (p : (Fin 2 → ℝ) × ℝ) :
    ex41Sphere p = (p.1 0) ^ 2 + (p.1 1) ^ 2 + p.2 ^ 2 - 1 := by unfold ex41Sphere; rfl

/-- Upper hemisphere implicit function `z(x, y) = (1 - x^2 - y^2)^(1/2)` from Example 4.1. -/
noncomputable def ex41SphereG (x : Fin 2 → ℝ) : ℝ := Real.sqrt (1 - (x 0) ^ 2 - (x 1) ^ 2)

theorem ex41SphereG_def (x : Fin 2 → ℝ) :
    ex41SphereG x = Real.sqrt (1 - (x 0) ^ 2 - (x 1) ^ 2) := by unfold ex41SphereG; rfl

/-- Explicit bivariate Taylor coefficients of `(1 - x^2 - y^2)^(1/2)` centered at `(0, 0)`. -/
noncomputable def ex41SphereCoeff (β : Fin 2 → ℕ) : ℝ :=
  if β 0 % 2 = 0 ∧ β 1 % 2 = 0 then
    (-1 : ℝ) ^ (β 0 / 2 + β 1 / 2) * Ring.choose (1 / 2 : ℝ) (β 0 / 2 + β 1 / 2) *
      ((β 0 / 2 + β 1 / 2).choose (β 0 / 2) : ℝ)
  else 0

theorem ex41SphereCoeff_def (β : Fin 2 → ℕ) :
    ex41SphereCoeff β =
      if β 0 % 2 = 0 ∧ β 1 % 2 = 0 then
        (-1 : ℝ) ^ (β 0 / 2 + β 1 / 2) * Ring.choose (1 / 2 : ℝ) (β 0 / 2 + β 1 / 2) *
          ((β 0 / 2 + β 1 / 2).choose (β 0 / 2) : ℝ)
      else 0 := by unfold ex41SphereCoeff; rfl

/-- At `(0, 0, 1)`, `ex41Sphere (0, 1) = 0` and `∂_z ex41Sphere (0, 1) = 2`. -/
theorem ex41Sphere_at_base :
    ex41Sphere (0, 1) = 0 ∧ deriv (fun z ↦ ex41Sphere (0, z)) 1 = 2 := by
  refine ⟨by simp [ex41Sphere_def], ?_⟩
  rw [show (fun z : ℝ ↦ ex41Sphere (0, z)) = fun z ↦ z ^ 2 - 1 from
    funext fun z ↦ by simp [ex41Sphere_def], ((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).deriv]
  norm_num

private theorem ex41Sphere_isOrientedCrossAt {x : Fin 2 → ℝ}
    (hx : x ∈ boxRect ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2]) :
    ex41SphereG x ∈ Ioo (0 : ℝ) (3 / 2) ∧
      IsOrientedCrossAt ex41Sphere 0 (3 / 2) x 1 (ex41SphereG x) := by
  have hx0 : (x 0) ^ 2 ≤ 1 / 4 := by
    have h := mem_boxRect.mp hx 0; simp only [Matrix.cons_val_zero] at h; nlinarith
  have hx1 : (x 1) ^ 2 ≤ 1 / 4 := by
    have h := mem_boxRect.mp hx 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
    nlinarith
  have hrad_pos : 0 < 1 - (x 0) ^ 2 - (x 1) ^ 2 := by linarith
  have hg_pos : 0 < ex41SphereG x := Real.sqrt_pos.mpr hrad_pos
  have hg_lt : ex41SphereG x < 3 / 2 := by
    have : ex41SphereG x ≤ 1 := by
      rw [ex41SphereG_def]
      exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    linarith
  have hsq : (ex41SphereG x) ^ 2 = 1 - (x 0) ^ 2 - (x 1) ^ 2 := Real.sq_sqrt hrad_pos.le
  have hval : ∀ z : ℝ, ex41Sphere (x, z) = (z - ex41SphereG x) * (z + ex41SphereG x) := fun z ↦ by
    rw [ex41Sphere_def]; linarith
  refine ⟨⟨hg_pos, hg_lt⟩, ?_⟩
  rw [isOrientedCrossAt_def]
  exact ⟨Or.inl rfl,
    fun z hz ↦ by
      rw [one_mul, hval]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hz.2) (by linarith [hz.1]),
    by rw [hval, sub_self, zero_mul],
    fun z hz ↦ by rw [one_mul, hval]; exact mul_pos (sub_pos.mpr hz.1) (by linarith [hz.1])⟩

/-- `ex41Sphere` satisfies `HasSingleJumpOn` on `[-1/2, 1/2]^2 × [0, 3/2]`. -/
theorem ex41Sphere_hasSingleJumpOn :
    HasSingleJumpOn ex41Sphere (boxRect ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2]) 0 (3 / 2) :=
  ⟨by norm_num, fun _ hx ↦
    ⟨ex41SphereG _, (ex41Sphere_isOrientedCrossAt hx).1, 1, (ex41Sphere_isOrientedCrossAt hx).2⟩⟩

/-- Jump orientation of `ex41Sphere` on `[-1/2, 1/2]^2 × [0, 3/2]` equals `1`. -/
theorem ex41Sphere_jumpOrientation :
    jumpOrientation ex41Sphere ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2] 0 (3 / 2) = 1 :=
  have hmem : ![-1 / 2, -1 / 2] ∈ boxRect ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2] :=
    left_mem_boxRect fun k ↦ by fin_cases k <;> norm_num
  pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
    (Ioo_subset_Icc_self (ex41Sphere_isOrientedCrossAt hmem).1)
    (ex41Sphere_isOrientedCrossAt hmem).2

/-- On `[-1/2, 1/2]^2`, `ex41SphereG` maps into `(0, 3/2)` and solves `ex41Sphere (x, z) = 0`. -/
theorem ex41Sphere_implicit :
    ∀ x ∈ boxRect ![-1 / 2, -1 / 2] ![1 / 2, 1 / 2],
      ex41SphereG x ∈ Ioo (0 : ℝ) (3 / 2) ∧ ex41Sphere (x, ex41SphereG x) = 0 := fun _ hx ↦
  ⟨(ex41Sphere_isOrientedCrossAt hx).1,
    (isOrientedCrossAt_def _ _ _ _ _ _ |>.mp (ex41Sphere_isOrientedCrossAt hx).2).2.2.1⟩

/-- The `x^4 y^2` Taylor coefficient of `(1 - x^2 - y^2)^(1/2)` is `-3 / 16 = -0.1875`. -/
theorem ex41Sphere_taylor_x4y2 : ex41SphereCoeff ![4, 2] = -3 / 16 := by
  have hch3 : Ring.choose (1 / 2 : ℝ) 3 = 1 / 16 := by
    have h := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) 3
    simp only [descPochhammer_succ_right, descPochhammer_zero, one_mul, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, nsmul_eq_mul] at h
    norm_num [Nat.factorial] at h; linarith
  rw [ex41SphereCoeff_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceMod, and_self, ↓reduceIte,
    Nat.reduceDiv, Nat.reduceAdd, hch3]
  norm_num [Nat.choose]

/-- Witness to the printed `-1875` vs `-0.1875` entry in Example 4.1 (line 1202). -/
theorem ex41Sphere_taylor_x4y2_ne_typo : ex41SphereCoeff ![4, 2] ≠ (-1875 : ℝ) := by
  rw [ex41Sphere_taylor_x4y2]; norm_num

private theorem abs_ring_choose_half_le_one (k : ℕ) : |Ring.choose (1 / 2 : ℝ) k| ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : ((k + 1 : ℕ) : ℝ) * Ring.choose (1 / 2 : ℝ) (k + 1) =
        ((1 / 2 : ℝ) - k) * Ring.choose (1 / 2 : ℝ) k := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) (k + 1)
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast,
        Ring.descPochhammer_eq_factorial_smul_choose (1 / 2 : ℝ) k, Nat.factorial_succ] at h1
      simp only [nsmul_eq_mul, Nat.cast_mul, pow_one, pow_zero, mul_one] at h1
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (by linarith)
    have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have habs : ((k + 1 : ℕ) : ℝ) * |Ring.choose (1 / 2 : ℝ) (k + 1)| =
        |(1 / 2 : ℝ) - k| * |Ring.choose (1 / 2 : ℝ) k| := by
      rw [← abs_of_pos hpos, ← abs_mul, hrec, abs_mul]
    have hnum : |(1 / 2 : ℝ) - k| ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [abs_le]; push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    exact le_of_mul_le_mul_left
      (by linarith [mul_le_mul hnum ih (abs_nonneg _) hpos.le]) hpos

/-- Convergent bivariate power series representation and uniform coefficient bound for
`ex41SphereG` on the enlarged rectangle `[-1/2 - 1/10, 1/2 + 1/10]^2 = [-3/5, 3/5]^2`. -/
theorem ex41SphereG_hasPowerSeries :
    (∀ β : Fin 2 → ℕ, |ex41SphereCoeff β| * (1 / 2 + 1 / 10 : ℝ) ^ (∑ k : Fin 2, β k) ≤ 1) ∧
      ∀ x ∈ boxRect ![-1 / 2 - 1 / 10, -1 / 2 - 1 / 10] ![1 / 2 + 1 / 10, 1 / 2 + 1 / 10],
        HasSum (fun β : Fin 2 → ℕ ↦ ex41SphereCoeff β * ∏ k : Fin 2, (x k) ^ (β k))
          (ex41SphereG x) := by
  constructor
  · intro β; rw [ex41SphereCoeff_def]; split_ifs with hev
    · set m := β 0 / 2 + β 1 / 2
      have h1 : |(-1 : ℝ) ^ m * Ring.choose (1 / 2 : ℝ) m * (m.choose (β 0 / 2) : ℝ)| ≤ 2 ^ m := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (a := (m.choose (β 0 / 2) : ℝ)) (Nat.cast_nonneg _)]
        simpa using mul_le_mul (abs_ring_choose_half_le_one m)
          (by exact_mod_cast Nat.choose_le_two_pow m (β 0 / 2)) (Nat.cast_nonneg _) zero_le_one
      rw [show ∑ k : Fin 2, β k = 2 * m by simp [m, Fin.sum_univ_two]; omega, pow_mul]
      calc _ ≤ 2 ^ m * ((1 / 2 + 1 / 10 : ℝ) ^ 2) ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (18 / 25 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    · simp
  · intro x hx
    have hx0 : (x 0) ^ 2 ≤ 9 / 25 := by
      have h := mem_boxRect.mp hx 0; simp only [Matrix.cons_val_zero] at h; nlinarith
    have hx1 : (x 1) ^ 2 ≤ 9 / 25 := by
      have h := mem_boxRect.mp hx 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
      nlinarith
    set u : ℝ := (x 0) ^ 2 + (x 1) ^ 2
    have h1D : HasSum (fun k : ℕ ↦ Ring.choose (1 / 2 : ℝ) k * (-u) ^ k) (ex41SphereG x) := by
      have hball : -u ∈ Metric.eball (0 : ℝ) 1 := by
        rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_neg,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ u)]
        exact ENNReal.ofReal_lt_one.mpr (by linarith)
      have hs := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum hball
      simp only [zero_add, binomialSeries_apply, smul_eq_mul, List.ofFn_const, List.prod_replicate]
        at hs
      rwa [show (1 + -u) ^ (1 / 2 : ℝ) = ex41SphereG x by
        rw [ex41SphereG_def, Real.sqrt_eq_rpow]; congr 1; dsimp only [u]; ring] at hs
    let e : ((k : ℕ) × Fin (k + 1)) → (Fin 2 → ℕ) :=
      fun p ↦ ![2 * (p.2 : ℕ), 2 * (p.1 - (p.2 : ℕ))]
    have he_inj : Function.Injective e := by
      rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ heq
      have h0 := congrFun heq 0; have h1 := congrFun heq 1
      simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hi : (i₁ : ℕ) = (i₂ : ℕ) := by omega
      have hk : k₁ = k₂ := by have := i₁.isLt; have := i₂.isLt; omega
      subst hk; exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
    let term : (Fin 2 → ℕ) → ℝ := fun β ↦ ex41SphereCoeff β * ∏ k : Fin 2, (x k) ^ (β k)
    have houtside : ∀ β ∉ Set.range e, term β = 0 := fun β hβ ↦ by
      by_contra hne; simp only [term, ex41SphereCoeff_def] at hne
      have hev : β 0 % 2 = 0 ∧ β 1 % 2 = 0 := by by_contra h; simp [h] at hne
      refine hβ ⟨⟨β 0 / 2 + β 1 / 2, ⟨β 0 / 2, by omega⟩⟩, funext fun k ↦ ?_⟩
      fin_cases k
      · change 2 * (β 0 / 2) = β 0; omega
      · change 2 * (β 0 / 2 + β 1 / 2 - β 0 / 2) = β 1; omega
    rw [← he_inj.hasSum_iff houtside]
    have hbin : ∀ k : ℕ, ∑ i : Fin (k + 1),
        (k.choose (i : ℕ) : ℝ) * ((x 0) ^ 2) ^ (i : ℕ) * ((x 1) ^ 2) ^ (k - (i : ℕ)) = u ^ k := by
      intro k
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (k.choose i : ℝ) * ((x 0) ^ 2) ^ i *
        ((x 1) ^ 2) ^ (k - i)), add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm_e : ∀ (k : ℕ) (i : Fin (k + 1)), term (e ⟨k, i⟩) =
        (-1 : ℝ) ^ k * Ring.choose (1 / 2 : ℝ) k *
          ((k.choose (i : ℕ) : ℝ) * ((x 0) ^ 2) ^ (i : ℕ) * ((x 1) ^ 2) ^ (k - (i : ℕ))) := by
      intro k i; have hi : (i : ℕ) ≤ k := Nat.le_of_lt_succ i.isLt
      simp only [term, e, ex41SphereCoeff_def, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Nat.mul_mod_right, and_self, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2), Nat.add_sub_of_le hi, pow_mul]; ring
    have hsumm : Summable (fun p : (k : ℕ) × Fin (k + 1) ↦ term (e p)) := by
      refine Summable.of_norm ((summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, (summable_geometric_of_lt_one (r := (18 / 25 : ℝ))
          (by norm_num) (by norm_num)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
          fun k ↦ ?_⟩)
      rw [tsum_fintype]
      have hnorm : ∀ i : Fin (k + 1), ‖term (e ⟨k, i⟩)‖ = |Ring.choose (1 / 2 : ℝ) k| *
          ((k.choose (i : ℕ) : ℝ) * ((x 0) ^ 2) ^ (i : ℕ) * ((x 1) ^ 2) ^ (k - (i : ℕ))) := by
        intro i
        rw [hterm_e, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg (a := (k.choose (i : ℕ) : ℝ) * ((x 0) ^ 2) ^ (i : ℕ) *
            ((x 1) ^ 2) ^ (k - (i : ℕ))) (by positivity)]
      simp_rw [hnorm, ← Finset.mul_sum, hbin]
      simpa using mul_le_mul (abs_ring_choose_half_le_one k)
        (pow_le_pow_left₀ (by positivity) (by linarith : u ≤ 18 / 25) k) (by positivity) zero_le_one
    have htsum_eq : ∑' p : (k : ℕ) × Fin (k + 1), term (e p) = ex41SphereG x := by
      rw [hsumm.tsum_sigma]
      simp_rw [tsum_fintype, hterm_e, ← Finset.mul_sum, hbin,
        show ∀ k : ℕ, (-1 : ℝ) ^ k * Ring.choose (1 / 2 : ℝ) k * u ^ k =
          Ring.choose (1 / 2 : ℝ) k * (-u) ^ k from fun k ↦ by
            rw [show (-u) ^ k = (-1 : ℝ) ^ k * u ^ k by rw [← mul_pow]; simp]; ring]
      exact h1D.tsum_eq
    exact htsum_eq ▸ hsumm.hasSum

/-! #### Example 4.2: Kepler's Equation `E - ε sin E - M = 0` -/

/-- Kepler's equation `K(M, E) = E - ε sin E - M` from Example 4.2
(`\label{kepler's equation}`), with mean anomaly `M = p.1 0` and eccentric anomaly `E = p.2`. -/
noncomputable def ex42Kepler (ε : ℝ) (p : (Fin 1 → ℝ) × ℝ) : ℝ :=
  p.2 - ε * Real.sin p.2 - p.1 0

theorem ex42Kepler_def (ε : ℝ) (p : (Fin 1 → ℝ) × ℝ) :
    ex42Kepler ε p = p.2 - ε * Real.sin p.2 - p.1 0 := by unfold ex42Kepler; rfl

/-- Kepler's equation fixes `(π, π)` for every eccentricity `ε`. -/
theorem ex42Kepler_fixes_pi (ε : ℝ) : ex42Kepler ε (![Real.pi], Real.pi) = 0 := by
  simp [ex42Kepler_def, Real.sin_pi]

/-- For every `ε ∈ [0, 1]`, the Kepler map `E ↦ E - ε sin E` is strictly increasing on `ℝ`. -/
theorem ex42Kepler_strictMono {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    StrictMono (fun E : ℝ ↦ E - ε * Real.sin E) := by
  set φ : ℝ → ℝ := fun E ↦ E - ε * Real.sin E
  have hderiv : ∀ E : ℝ, HasDerivAt φ (1 - ε * Real.cos E) E := fun E ↦
    (hasDerivAt_id E).sub ((Real.hasDerivAt_sin E).const_mul ε)
  have hmono : Monotone φ :=
    monotone_of_deriv_nonneg (fun E ↦ (hderiv E).differentiableAt) fun E ↦ by
      rw [(hderiv E).deriv]
      by_cases hc : 0 ≤ Real.cos E
      · nlinarith [hε.2, Real.cos_le_one E]
      · nlinarith [hε.1]
  intro a b hab
  refine lt_of_le_of_ne (hmono hab.le) fun heq ↦ ?_
  have hd0 : ∀ {f : ℝ → ℝ} {c : ℝ}, (∀ t ∈ Ioo a b, f t = c) → ∀ t ∈ Ioo a b, deriv f t = 0 :=
    fun hf t ht ↦ by
      rw [(Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hf).deriv_eq, deriv_const]
  have hcos_one : ∀ t ∈ Ioo a b, Real.cos t = 1 := fun t ht ↦ by
    have h0 := hd0 (fun s hs ↦ le_antisymm (heq ▸ hmono hs.2.le) (hmono hs.1.le)) t ht
    rw [(hderiv t).deriv] at h0
    by_contra hne
    rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
    · norm_num at h0
    · linarith [(mul_lt_mul_of_pos_left (lt_of_le_of_ne (Real.cos_le_one t) hne) hε_pos).trans_le
        (by linarith [hε.2] : ε * 1 ≤ 1)]
  have hsin_zero : ∀ t ∈ Ioo a b, Real.sin t = 0 := fun t ht ↦ by
    have h0 := hd0 hcos_one t ht; rw [(Real.hasDerivAt_cos t).deriv] at h0; linarith
  have ht₀ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h0 := hd0 hsin_zero _ ht₀; rw [(Real.hasDerivAt_sin _).deriv] at h0
  linarith [hcos_one _ ht₀]

private theorem ex42Kepler_isOrientedCrossAt {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    {x : Fin 1 → ℝ} (hx : x ∈ boxRect ![0] ![2 * Real.pi]) :
    ∃ E₀ ∈ Ioo (-Real.pi) (3 * Real.pi),
      IsOrientedCrossAt (ex42Kepler ε) (-Real.pi) (3 * Real.pi) x 1 E₀ := by
  set φ : ℝ → ℝ := fun E ↦ E - ε * Real.sin E
  have hstrict : StrictMono φ := ex42Kepler_strictMono hε
  have hφ_left : φ (-Real.pi) = -Real.pi := by simp [φ, Real.sin_neg, Real.sin_pi]
  have hφ_right : φ (3 * Real.pi) = 3 * Real.pi := by
    simp [φ, show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring, Real.sin_add_two_pi,
      Real.sin_pi]
  have hx0 := mem_boxRect.mp hx 0; simp only [Matrix.cons_val_zero] at hx0
  obtain ⟨E₀, hE₀, hφE₀⟩ := intermediate_value_Ioo (by linarith [Real.pi_pos])
    (by fun_prop : Continuous φ).continuousOn
    (show x 0 ∈ Ioo (φ (-Real.pi)) (φ (3 * Real.pi)) by
      rw [hφ_left, hφ_right]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  refine ⟨E₀, hE₀, ?_⟩
  rw [isOrientedCrossAt_def]
  exact ⟨Or.inl rfl,
    fun E hE ↦ by rw [one_mul, ex42Kepler_def]; linarith [hstrict hE.2],
    by rw [ex42Kepler_def]; linarith,
    fun E hE ↦ by rw [one_mul, ex42Kepler_def]; linarith [hstrict hE.1]⟩

/-- For every `ε ∈ [0, 1]`, Kepler's equation satisfies `HasSingleJumpOn` on
`[0, 2π] × [-π, 3π]`. -/
theorem ex42Kepler_hasSingleJumpOn {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    HasSingleJumpOn (ex42Kepler ε) (boxRect ![0] ![2 * Real.pi]) (-Real.pi) (3 * Real.pi) :=
  ⟨by linarith [Real.pi_pos], fun _ hx ↦
    let ⟨E₀, hE₀, hc⟩ := ex42Kepler_isOrientedCrossAt hε hx
    ⟨E₀, hE₀, 1, hc⟩⟩

/-- Jump orientation of Kepler's equation on `[0, 2π] × [-π, 3π]` equals `1` for `ε ∈ [0, 1]`. -/
theorem ex42Kepler_jumpOrientation {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    jumpOrientation (ex42Kepler ε) ![0] ![2 * Real.pi] (-Real.pi) (3 * Real.pi) = 1 := by
  have h0_mem : (![0] : Fin 1 → ℝ) ∈ boxRect ![0] ![2 * Real.pi] :=
    left_mem_boxRect fun k ↦ by fin_cases k; simp; linarith [Real.pi_pos]
  obtain ⟨E₀, hE₀, hc⟩ := ex42Kepler_isOrientedCrossAt hε h0_mem
  exact pointwiseJumpSign_eq_of_isOrientedCrossAt (by linarith [Real.pi_pos])
    (Ioo_subset_Icc_self hE₀) hc

/-- Degeneracy of the vertical derivative at `M = 0`, `E = 0`, `ε = 1` (Example 4.2, line 1276). -/
theorem ex42Kepler_deriv_at_zero_eps_one :
    deriv (fun E ↦ ex42Kepler 1 (![0], E)) 0 = 0 := by
  have hd : HasDerivAt (fun E ↦ ex42Kepler 1 (![0], E)) (1 - 1 * Real.cos 0) 0 := by
    simpa [ex42Kepler_def] using
      (((hasDerivAt_id (0 : ℝ)).sub ((Real.hasDerivAt_sin 0).const_mul 1)).sub_const 0)
  simpa [Real.cos_zero] using hd.deriv

/-- Vertical derivative of Kepler's equation at `(π, π)` equals `1 + ε`. -/
theorem ex42Kepler_deriv_at_pi (ε : ℝ) :
    deriv (fun E ↦ ex42Kepler ε (![Real.pi], E)) Real.pi = 1 + ε := by
  have hd : HasDerivAt (fun E ↦ ex42Kepler ε (![Real.pi], E)) (1 - ε * Real.cos Real.pi)
      Real.pi := by
    simpa [ex42Kepler_def] using
      (((hasDerivAt_id Real.pi).sub ((Real.hasDerivAt_sin Real.pi).const_mul ε)).sub_const Real.pi)
  rw [hd.deriv, Real.cos_pi]; ring

end Section4Examples

end Papers.arxiv_2207_04605
