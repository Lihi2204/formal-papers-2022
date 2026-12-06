module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benshun Yin, Zhiyong Chen, Meixia Tao,
   "Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning",
   arXiv:2209.02428 (v1), https://arxiv.org/abs/2209.02428. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_02428.ConvergenceIteration

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence Theorem and Round Complexity of Hybrid Federated Split Learning

Formalizes Section 3.2 (`Theorem 1`), Section 3.3 (`Discussion`), and Appendix B of *Predictive
GAN-powered Multi-Objective Optimization for Hybrid Federated
Split Learning* (`arXiv:2209.02428v1`):

- **Strong convexity and Polyak–Łojasiewicz (PL) inequality (Appendix B, eq. `(42)`)**:
  `isMinOn_of_strongConvex_grad_eq_zero` and `two_mul_strongConvex_sub_le_norm_grad_sq`.
- **Error-accumulation weights (`α(n)`, `α̂`, `α̂_∞`)**: `alphaStep`, `alphaStepTight`,
  `alphaAccum`, `alphaAccumTight`, and `alphaInfiniteHorizon` with
  `alphaAccum_le_alphaInfiniteHorizon`.
- **One-step descent and Theorem 1 (repaired for homogeneous local steps `N k = Nmax`)**:
  `oneStep_pointwise_descent`, `theorem1_singleRound_tight`, `theorem1_convergence_bound_tight`,
  and `theorem1_convergence_bound`.
- **Round complexity (Section 3.3, eqs. `(28)`–`(29)`)**: `roundComplexity_iff` and
  `roundComplexity_sufficient_of_infiniteHorizon`.

## Main declarations

- `Papers.arxiv_2209_02428.isMinOn_of_strongConvex_grad_eq_zero`,
  `Papers.arxiv_2209_02428.two_mul_strongConvex_sub_le_norm_grad_sq`.
- `Papers.arxiv_2209_02428.alphaStep`, `Papers.arxiv_2209_02428.alphaStepTight`,
  `Papers.arxiv_2209_02428.alphaAccum`, `Papers.arxiv_2209_02428.alphaAccumTight`,
  `Papers.arxiv_2209_02428.alphaInfiniteHorizon`.
- `Papers.arxiv_2209_02428.oneStep_pointwise_descent`,
  `Papers.arxiv_2209_02428.theorem1_convergence_bound_tight`,
  `Papers.arxiv_2209_02428.theorem1_convergence_bound`.
- `Papers.arxiv_2209_02428.roundComplexity_iff`,
  `Papers.arxiv_2209_02428.roundComplexity_sufficient_of_infiniteHorizon`.

## Source correspondence

Formalized from `fed_split.tex` (`arXiv:2209.02428v1`),
Section 3 (`fed_split.tex:304–379`, Theorem 1, eq. `(27)`; Discussion, eqs. `(28)`–`(29)`) and
Appendix B (`fed_split.tex:678–740`, eqs. `(37)`–`(45)`).

## Formalization Notes

Theorem 1 assumes homogeneous local iteration counts `∀ k, N k = Nmax`, global `L`-Lipschitz
gradients (`TauCeti.HasLipschitzGrad`), and bounded gradient second moments along visited iterates
(`RoundIterGradSqBound`); Section 3.3 uses the geometric infinite-horizon upper bound
`alphaInfiniteHorizon < ε` to decouple `τ` from `α̂(τ)`.
-/

public section

namespace Papers.arxiv_2209_02428

open Finset MeasureTheory Real
open scoped RealInnerProductSpace

/-! ### Strong convexity, stationarity, and Polyak–Łojasiewicz inequality (eq. (42)) -/

section StrongConvexAndPL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a stationary point `g wStar = 0` of a `μ`-strongly convex function (`μ ≥ 0`), `wStar` is
a global minimizer over `Set.univ`. -/
theorem isMinOn_of_strongConvex_grad_eq_zero {μ : ℝ} {f : E → ℝ} {g : E → E} {wStar : E}
    (hconv : StrongConvexOn Set.univ μ f) (hμ : 0 ≤ μ)
    (hd : HasFDerivAt f (innerSL ℝ (g wStar)) wStar) (hgrad : g wStar = 0) :
    IsMinOn f Set.univ wStar := by
  intro y _
  have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt hd y
  rw [hgrad, inner_zero_left, add_zero] at hlow
  have hnn : 0 ≤ μ / 2 * ‖y - wStar‖ ^ 2 := by positivity
  exact le_trans (le_add_of_nonneg_right hnn) hlow

/-- Polyak–Łojasiewicz (PL) inequality for a `μ`-strongly convex differentiable function (`μ > 0`):
`2 * μ * (f w - f wStar) ≤ ‖g w‖ ^ 2` for all `w wStar : E` (Appendix B, eq. `(42)`). -/
theorem two_mul_strongConvex_sub_le_norm_grad_sq {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hconv : StrongConvexOn Set.univ μ f) (hμ : 0 < μ)
    (hd : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (w wStar : E) :
    2 * μ * (f w - f wStar) ≤ ‖g w‖ ^ 2 := by
  have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (hd w) wStar
  have hsq_nn : 0 ≤ μ / 2 * ‖(wStar - w) + μ⁻¹ • g w‖ ^ 2 := by positivity
  have hnorm : ‖(wStar - w) + μ⁻¹ • g w‖ ^ 2 =
      ‖wStar - w‖ ^ 2 + 2 * μ⁻¹ * ⟪g w, wStar - w⟫ + (μ⁻¹) ^ 2 * ‖g w‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm (wStar - w) (g w)]
    ring
  rw [hnorm] at hsq_nn
  have hexp : μ / 2 * (‖wStar - w‖ ^ 2 + 2 * μ⁻¹ * ⟪g w, wStar - w⟫ + (μ⁻¹) ^ 2 * ‖g w‖ ^ 2) =
      μ / 2 * ‖wStar - w‖ ^ 2 + ⟪g w, wStar - w⟫ + ‖g w‖ ^ 2 / (2 * μ) := by
    field_simp [hμ.ne']
  rw [hexp] at hsq_nn
  have hdiff : f w - f wStar ≤ ‖g w‖ ^ 2 / (2 * μ) := by linarith
  calc
    2 * μ * (f w - f wStar) = (f w - f wStar) * (2 * μ) := mul_comm _ _
    _ ≤ ‖g w‖ ^ 2 := (le_div_iff₀ (by positivity)).mp hdiff

end StrongConvexAndPL

/-! ### Error-accumulation terms and infinite-horizon geometric bound -/

section AlphaTerms

variable {ι : Type*} [Fintype ι]

/-- Per-step gradient-delay error term `α(n)` in Theorem 1:
`η^3 * G^2 * L^2 * ∑ k, (D_k / D) * (2 * I_k * (n - 1)^2 + (1 - I_k) * ((n - 1)^2 + (n - 2)^2))`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alphaStep (D I : ι → ℝ) (η G L : ℝ) (n : ℕ) : ℝ :=
  η ^ 3 * G ^ 2 * L ^ 2 * ∑ k : ι, workerWeight D k *
    (2 * I k * ((n : ℝ) - 1) ^ 2 +
      (1 - I k) * (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2))

/-- Definitional equality for `alphaStep`. -/
theorem alphaStep_def (D I : ι → ℝ) (η G L : ℝ) (n : ℕ) :
    alphaStep D I η G L n =
      η ^ 3 * G ^ 2 * L ^ 2 * ∑ k : ι, workerWeight D k *
        (2 * I k * ((n : ℝ) - 1) ^ 2 +
          (1 - I k) * (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) ^ 2)) := rfl

/-- Tighter `ℕ`-truncated per-step error term `α_tight(n)` matching Lemma 1 at step `n = 1`
(where the `(n - 2)` delayed index vanishes rather than contributing `(-1)^2 = 1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def alphaStepTight (D I : ι → ℝ) (η G L : ℝ) (n : ℕ) : ℝ :=
  η ^ 3 * G ^ 2 * L ^ 2 * ∑ k : ι, workerWeight D k *
    (2 * I k * (((n - 1 : ℕ) : ℝ) ^ 2) +
      (1 - I k) * ((((n - 1 : ℕ) : ℝ) ^ 2) + (((n - 2 : ℕ) : ℝ) ^ 2)))

/-- Definitional equality for `alphaStepTight`. -/
theorem alphaStepTight_def (D I : ι → ℝ) (η G L : ℝ) (n : ℕ) :
    alphaStepTight D I η G L n =
      η ^ 3 * G ^ 2 * L ^ 2 * ∑ k : ι, workerWeight D k *
        (2 * I k * (((n - 1 : ℕ) : ℝ) ^ 2) +
          (1 - I k) * ((((n - 1 : ℕ) : ℝ) ^ 2) + (((n - 2 : ℕ) : ℝ) ^ 2))) := rfl

/-- Nonnegativity of `alphaStep` under `D ≥ 0, totalData D > 0`, `I ∈ [0, 1]`, and `η ≥ 0`. -/
theorem alphaStep_nonneg {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1) {η : ℝ} (hη : 0 ≤ η) (G L : ℝ) (n : ℕ) :
    0 ≤ alphaStep D I η G L n := by
  rw [alphaStep_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
  refine mul_nonneg (workerWeight_nonneg hD hDpos k) ?_
  have h1 := hI0 k
  have h2 := sub_nonneg.mpr (hI1 k)
  positivity

/-- Nonnegativity of `alphaStepTight`. -/
theorem alphaStepTight_nonneg {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1) {η : ℝ} (hη : 0 ≤ η) (G L : ℝ) (n : ℕ) :
    0 ≤ alphaStepTight D I η G L n := by
  rw [alphaStepTight_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
  refine mul_nonneg (workerWeight_nonneg hD hDpos k) ?_
  have h1 := hI0 k
  have h2 := sub_nonneg.mpr (hI1 k)
  positivity

/-- Pointwise dominance `alphaStepTight D I η G L n ≤ alphaStep D I η G L n` (strict only at
`n = 1` where `ℕ`-truncated `1 - 2 = 0` avoids `(-1)^2 = 1`). -/
theorem alphaStepTight_le_alphaStep {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1) {η : ℝ} (hη : 0 ≤ η) (G L : ℝ) (n : ℕ) :
    alphaStepTight D I η G L n ≤ alphaStep D I η G L n := by
  rw [alphaStepTight_def, alphaStep_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (workerWeight_nonneg hD hDpos k)
  have h1 : (((n - 1 : ℕ) : ℝ) ^ 2) ≤ ((n : ℝ) - 1) ^ 2 := by
    cases n with
    | zero => norm_num
    | succ m => push_cast; simp
  have h2 : (((n - 2 : ℕ) : ℝ) ^ 2) ≤ ((n : ℝ) - 2) ^ 2 := by
    rcases n with _ | _ | m
    · norm_num
    · norm_num
    · push_cast; ring_nf; exact le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith [hI0 k]))
    (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (sub_nonneg.mpr (hI1 k)))

/-- Cumulative error offset `α̂(τ)` in Theorem 1 (eq. `(27)` / Appendix B, eq. `(45)`):
`∑ t ∈ range τ, (1 - μ * η)^(Nmax * t) * ∑ n ∈ range Nmax, (1 - μ * η)^n * alphaStep (Nmax - n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alphaAccum (D I : ι → ℝ) (μ η G L : ℝ) (Nmax τ : ℕ) : ℝ :=
  ∑ t ∈ Finset.range τ, (1 - μ * η) ^ (Nmax * t) *
    ∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStep D I η G L (Nmax - n)

/-- Definitional equality for `alphaAccum`. -/
theorem alphaAccum_def (D I : ι → ℝ) (μ η G L : ℝ) (Nmax τ : ℕ) :
    alphaAccum D I μ η G L Nmax τ =
      ∑ t ∈ Finset.range τ, (1 - μ * η) ^ (Nmax * t) *
        ∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStep D I η G L (Nmax - n) := rfl

/-- Tighter cumulative error offset using `alphaStepTight`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alphaAccumTight (D I : ι → ℝ) (μ η G L : ℝ) (Nmax τ : ℕ) : ℝ :=
  ∑ t ∈ Finset.range τ, (1 - μ * η) ^ (Nmax * t) *
    ∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStepTight D I η G L (Nmax - n)

/-- Definitional equality for `alphaAccumTight`. -/
theorem alphaAccumTight_def (D I : ι → ℝ) (μ η G L : ℝ) (Nmax τ : ℕ) :
    alphaAccumTight D I μ η G L Nmax τ =
      ∑ t ∈ Finset.range τ, (1 - μ * η) ^ (Nmax * t) *
        ∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStepTight D I η G L (Nmax - n) := rfl

/-- Zero-round specialization `alphaAccum D I μ η G L Nmax 0 = 0`. -/
@[simp]
theorem alphaAccum_zero (D I : ι → ℝ) (μ η G L : ℝ) (Nmax : ℕ) :
    alphaAccum D I μ η G L Nmax 0 = 0 := by
  rw [alphaAccum_def, Finset.range_zero, Finset.sum_empty]

/-- Zero-round specialization `alphaAccumTight D I μ η G L Nmax 0 = 0`. -/
@[simp]
theorem alphaAccumTight_zero (D I : ι → ℝ) (μ η G L : ℝ) (Nmax : ℕ) :
    alphaAccumTight D I μ η G L Nmax 0 = 0 := by
  rw [alphaAccumTight_def, Finset.range_zero, Finset.sum_empty]

/-- Nonnegativity of `alphaAccum` when `0 ≤ 1 - μ * η`. -/
theorem alphaAccum_nonneg {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1) {μ η : ℝ} (hη : 0 ≤ η) (hρη : 0 ≤ 1 - μ * η)
    (G L : ℝ) (Nmax τ : ℕ) : 0 ≤ alphaAccum D I μ η G L Nmax τ := by
  rw [alphaAccum_def]
  refine Finset.sum_nonneg fun t _ ↦ mul_nonneg (pow_nonneg hρη _) ?_
  exact Finset.sum_nonneg fun n _ ↦
    mul_nonneg (pow_nonneg hρη _) (alphaStep_nonneg hD hDpos hI0 hI1 hη G L (Nmax - n))

/-- Monotonicity comparison `alphaAccumTight ≤ alphaAccum` when `0 ≤ 1 - μ * η`. -/
theorem alphaAccumTight_le_alphaAccum {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1) {μ η : ℝ} (hη : 0 ≤ η) (hρη : 0 ≤ 1 - μ * η)
    (G L : ℝ) (Nmax τ : ℕ) :
    alphaAccumTight D I μ η G L Nmax τ ≤ alphaAccum D I μ η G L Nmax τ := by
  rw [alphaAccumTight_def, alphaAccum_def]
  refine Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (pow_nonneg hρη _)
  exact mul_le_mul_of_nonneg_left
    (alphaStepTight_le_alphaStep hD hDpos hI0 hI1 hη G L (Nmax - n)) (pow_nonneg hρη _)

/-- Infinite-horizon geometric upper bound `α̂_∞` for `alphaAccum D I μ η G L Nmax τ`, independent
of `τ`: `(∑ n ∈ range Nmax, ρ^n * alphaStep (Nmax - n)) / (1 - ρ^Nmax)` with `ρ = 1 - μ * η`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def alphaInfiniteHorizon (D I : ι → ℝ) (μ η G L : ℝ) (Nmax : ℕ) : ℝ :=
  (∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStep D I η G L (Nmax - n)) /
    (1 - (1 - μ * η) ^ Nmax)

/-- Definitional equality for `alphaInfiniteHorizon`. -/
theorem alphaInfiniteHorizon_def (D I : ι → ℝ) (μ η G L : ℝ) (Nmax : ℕ) :
    alphaInfiniteHorizon D I μ η G L Nmax =
      (∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStep D I η G L (Nmax - n)) /
        (1 - (1 - μ * η) ^ Nmax) := rfl

/-- Uniform geometric bound `alphaAccum ... τ ≤ alphaInfiniteHorizon` for all `τ` whenever
`0 ≤ 1 - μ * η < 1` and `0 < Nmax`. -/
theorem alphaAccum_le_alphaInfiniteHorizon {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k)
    (hDpos : 0 < totalData D) (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {μ η : ℝ} (hη : 0 ≤ η) (hρη0 : 0 ≤ 1 - μ * η) (hρη1 : 1 - μ * η < 1)
    (G L : ℝ) {Nmax : ℕ} (hNmax : 0 < Nmax) (τ : ℕ) :
    alphaAccum D I μ η G L Nmax τ ≤ alphaInfiniteHorizon D I μ η G L Nmax := by
  rw [alphaAccum_def, alphaInfiniteHorizon_def, ← Finset.sum_mul]
  set β := ∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStep D I η G L (Nmax - n)
  have hβ : 0 ≤ β := Finset.sum_nonneg fun n _ ↦
    mul_nonneg (pow_nonneg hρη0 _) (alphaStep_nonneg hD hDpos hI0 hI1 hη G L (Nmax - n))
  set q := (1 - μ * η) ^ Nmax
  have hq0 : 0 ≤ q := pow_nonneg hρη0 Nmax
  have hq1 : q < 1 := pow_lt_one₀ hρη0 hρη1 hNmax.ne'
  have hgeom : ∑ t ∈ Finset.range τ, (1 - μ * η) ^ (Nmax * t) = (1 - q ^ τ) / (1 - q) := by
    have hpow : ∑ t ∈ Finset.range τ, (1 - μ * η) ^ (Nmax * t) = ∑ t ∈ Finset.range τ, q ^ t := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [pow_mul]
    rw [hpow, geom_sum_eq hq1.ne τ]
    have hneg : (q ^ τ - 1) / (q - 1) = (1 - q ^ τ) / (1 - q) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    exact hneg
  rw [hgeom, mul_comm_div]
  have hqτ : 0 ≤ q ^ τ := pow_nonneg hq0 τ
  exact mul_le_of_le_one_left (div_nonneg hβ (sub_pos.mpr hq1).le) (by linarith)

end AlphaTerms

/-! ### Continuity and measurability of HFSL iterates -/

section IterContinuity

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuous_finset_sum_univ {κ X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset κ) {f : κ → X → M} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x ↦ ∑ k ∈ s, f k x) :=
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hsum_eq : (fun x ↦ ∑ k ∈ insert a s, f k x) = fun x ↦ f a x + ∑ k ∈ s, f k x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum_eq]
    exact hfa.add hfs

/-- Continuity of `nonSplitLocalStep grad η · n` with respect to the initial vector `w₀`. -/
theorem continuous_nonSplitLocalStep {grad : E → E} (hgrad : Continuous grad) (η : ℝ) (n : ℕ) :
    Continuous (fun w₀ ↦ nonSplitLocalStep grad η w₀ n) := by
  induction n with
  | zero =>
    simp_rw [nonSplitLocalStep_zero]
    exact continuous_id
  | succ n ih =>
    simp_rw [nonSplitLocalStep_succ]
    exact ih.sub (continuous_const.smul (hgrad.comp ih))

/-- Continuity of `delayedLocalStep grad η · n` and `delayedPrev grad η · n` in `w₀`. -/
theorem continuous_delayedLocalStep_and_prev {grad : E → E} (hgrad : Continuous grad) (η : ℝ)
    (n : ℕ) :
    Continuous (fun w₀ ↦ delayedLocalStep grad η w₀ n) ∧
      Continuous (fun w₀ ↦ delayedPrev grad η w₀ n) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp_rw [delayedLocalStep_zero]; exact continuous_id
    · simp_rw [delayedPrev_zero]; exact continuous_id
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · simp_rw [delayedLocalStep_succ]
      exact ih.1.sub (continuous_const.smul (hgrad.comp ih.2))
    · simp_rw [delayedPrev_succ]
      exact ih.1

/-- Continuity of `globalRoundSeq D gradF I N η · t` with respect to initialization `W₀`. -/
theorem continuous_globalRoundSeq (D : ι → ℝ) {gradF : ι → E → E}
    (hgrad : ∀ k, Continuous (gradF k)) (I : ι → ℝ) (N : ι → ℕ) (η : ℝ) (t : ℕ) :
    Continuous (fun w₀ ↦ globalRoundSeq D gradF I N η w₀ t) := by
  induction t with
  | zero =>
    simp_rw [globalRoundSeq_zero]
    exact continuous_id
  | succ t ih =>
    simp_rw [globalRoundSeq_succ]
    refine continuous_finset_sum_univ Finset.univ fun k _ ↦ ?_
    refine continuous_const.smul (Continuous.add ?_ ?_)
    · exact continuous_const.smul ((continuous_nonSplitLocalStep (hgrad k) η (N k)).comp ih)
    · exact continuous_const.smul
        (((continuous_delayedLocalStep_and_prev (hgrad k) η (N k)).1).comp ih)

/-- Continuity of `roundNonSplitIter D gradF I N η · t k n` with respect to `W₀`. -/
theorem continuous_roundNonSplitIter (D : ι → ℝ) {gradF : ι → E → E}
    (hgrad : ∀ k, Continuous (gradF k)) (I : ι → ℝ) (N : ι → ℕ) (η : ℝ) (t : ℕ) (k : ι)
    (n : ℕ) : Continuous (fun w₀ ↦ roundNonSplitIter D gradF I N η w₀ t k n) := by
  simp_rw [roundNonSplitIter_def]
  exact (continuous_nonSplitLocalStep (hgrad k) η (min n (N k))).comp
    (continuous_globalRoundSeq D hgrad I N η t)

/-- Continuity of `roundDelayedIter D gradF I N η · t k n` with respect to `W₀`. -/
theorem continuous_roundDelayedIter (D : ι → ℝ) {gradF : ι → E → E}
    (hgrad : ∀ k, Continuous (gradF k)) (I : ι → ℝ) (N : ι → ℕ) (η : ℝ) (t : ℕ) (k : ι)
    (n : ℕ) : Continuous (fun w₀ ↦ roundDelayedIter D gradF I N η w₀ t k n) := by
  simp_rw [roundDelayedIter_def]
  exact ((continuous_delayedLocalStep_and_prev (hgrad k) η (min n (N k))).1).comp
    (continuous_globalRoundSeq D hgrad I N η t)

/-- Continuity of `roundDelayedPrev D gradF I N η · t k n` with respect to `W₀`. -/
theorem continuous_roundDelayedPrev (D : ι → ℝ) {gradF : ι → E → E}
    (hgrad : ∀ k, Continuous (gradF k)) (I : ι → ℝ) (N : ι → ℕ) (η : ℝ) (t : ℕ) (k : ι)
    (n : ℕ) : Continuous (fun w₀ ↦ roundDelayedPrev D gradF I N η w₀ t k n) := by
  simp_rw [roundDelayedPrev_def]
  exact ((continuous_delayedLocalStep_and_prev (hgrad k) η (min n (N k + 1))).2).comp
    (continuous_globalRoundSeq D hgrad I N η t)

/-- Continuity of the virtual average trajectory `virtualAvg D gradF I N η · t n` in `W₀`. -/
theorem continuous_virtualAvg (D : ι → ℝ) {gradF : ι → E → E}
    (hgrad : ∀ k, Continuous (gradF k)) (I : ι → ℝ) (N : ι → ℕ) (η : ℝ) (t n : ℕ) :
    Continuous (fun w₀ ↦ virtualAvg D gradF I N η w₀ t n) := by
  simp_rw [virtualAvg_def]
  refine continuous_finset_sum_univ Finset.univ fun k _ ↦
    continuous_const.smul (Continuous.add ?_ ?_)
  · exact continuous_const.smul (continuous_roundNonSplitIter D hgrad I N η t k n)
  · exact continuous_const.smul (continuous_roundDelayedIter D hgrad I N η t k n)

end IterContinuity

/-! ### Pointwise one-step descent and repaired Theorem 1 (Appendix B) -/

section ConvergenceProof

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise one-step descent inequality (Appendix B, eqs. `(37)`–`(43)`):
for homogeneous local step counts `∀ k, N k = Nmax`, `0 ≤ η ≤ 1 / L` (`0 < L`), and
`n < Nmax`,
`F(w̄_{t+1}^{n+1}) - F(w*) ≤ (1 - μ * η) * (F(w̄_{t+1}^n) - F(w*)) + (η / 2) * L^2 * ...`,
giving the exact PL contraction plus local/delayed deviation penalty. -/
theorem oneStep_pointwise_descent {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L μ : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k)) (hLpos : 0 < L)
    (hconv : StrongConvexOn Set.univ μ (globalLoss D F)) (hμpos : 0 < μ)
    {N : ι → ℕ} {Nmax : ℕ} (hN : ∀ k, N k = Nmax) {η : ℝ} (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    (W₀ wStar : E) (t : ℕ) {n : ℕ} (hn : n < Nmax) :
    globalLoss D F (virtualAvg D gradF I N η W₀ t (n + 1)) - globalLoss D F wStar ≤
      (1 - μ * η) * (globalLoss D F (virtualAvg D gradF I N η W₀ t n) - globalLoss D F wStar) +
        (η / 2) * L ^ 2 * ∑ k : ι, workerWeight D k *
          (I k * ‖virtualAvg D gradF I N η W₀ t n -
              roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 +
           (1 - I k) * ‖virtualAvg D gradF I N η W₀ t n -
              roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2) := by
  let wPrev := virtualAvg D gradF I N η W₀ t n
  let wNext := virtualAvg D gradF I N η W₀ t (n + 1)
  let gBar : E := ∑ k : ι, workerWeight D k •
    (I k • gradF k (roundNonSplitIter D gradF I N η W₀ t k n) +
      (1 - I k) • gradF k (roundDelayedPrev D gradF I N η W₀ t k n))
  have hstep : wNext - wPrev = -η • gBar :=
    virtualAvg_succ_sub_of_homogeneous D gradF I N Nmax hN η W₀ t n hn
  have hLipG := hasLipschitzGrad_globalLoss hD hDpos hLip
  have hdesc := hLipG.apply_le_add_inner_add_div_norm_sq wPrev wNext
  rw [hstep] at hdesc
  have hinner_id : ⟪globalGrad D gradF wPrev, -η • gBar⟫ =
      (η / 2) * ‖globalGrad D gradF wPrev - gBar‖ ^ 2 -
        (η / 2) * ‖globalGrad D gradF wPrev‖ ^ 2 - (η / 2) * ‖gBar‖ ^ 2 := by
    rw [real_inner_smul_right, norm_sub_sq_real]
    ring
  have hquad_norm : L / 2 * ‖-η • gBar‖ ^ 2 = (L * η ^ 2 / 2) * ‖gBar‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    ring
  have hη_sq_le : L * η ^ 2 / 2 - η / 2 ≤ 0 := by
    have hLη : L * η ≤ 1 := (le_div_iff₀' hLpos).mp hηL
    nlinarith
  have hstep_comb : globalLoss D F wNext - globalLoss D F wStar ≤
      globalLoss D F wPrev - globalLoss D F wStar - (η / 2) * ‖globalGrad D gradF wPrev‖ ^ 2 +
        (η / 2) * ‖globalGrad D gradF wPrev - gBar‖ ^ 2 := by
    have hg_nonpos : (L * η ^ 2 / 2 - η / 2) * ‖gBar‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hη_sq_le (sq_nonneg _)
    linarith [hdesc, hinner_id, hquad_norm, hg_nonpos]
  have hpl := two_mul_strongConvex_sub_le_norm_grad_sq hconv hμpos hLipG.hasFDerivAt wPrev wStar
  have hpl_scaled :
      globalLoss D F wPrev - globalLoss D F wStar - (η / 2) * ‖globalGrad D gradF wPrev‖ ^ 2 ≤
        (1 - μ * η) * (globalLoss D F wPrev - globalLoss D F wStar) := by
    have hη_pl : (η / 2) * (2 * μ * (globalLoss D F wPrev - globalLoss D F wStar)) ≤
        (η / 2) * ‖globalGrad D gradF wPrev‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl (by positivity)
    linarith
  have hdiff_grad : globalGrad D gradF wPrev - gBar = ∑ k : ι, workerWeight D k •
      (I k • (gradF k wPrev - gradF k (roundNonSplitIter D gradF I N η W₀ t k n)) +
       (1 - I k) • (gradF k wPrev - gradF k (roundDelayedPrev D gradF I N η W₀ t k n))) := by
    rw [globalGrad_def]
    dsimp only [gBar]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← smul_sub]
    congr 1
    have hdecomp : gradF k wPrev = I k • gradF k wPrev + (1 - I k) • gradF k wPrev := by
      rw [← add_smul, add_sub_cancel, one_smul]
    nth_rw 1 [hdecomp]
    simp only [smul_sub]
    abel
  have hgrad_err : ‖globalGrad D gradF wPrev - gBar‖ ^ 2 ≤
      L ^ 2 * ∑ k : ι, workerWeight D k *
        (I k * ‖wPrev - roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 +
         (1 - I k) * ‖wPrev - roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2) := by
    rw [hdiff_grad]
    have hj1 := norm_weighted_sum_sq_le_sum_mul_norm_sq Finset.univ
      (fun k _ ↦ workerWeight_nonneg hD hDpos k) (sum_workerWeight_eq_one hDpos)
      (fun k ↦ I k • (gradF k wPrev - gradF k (roundNonSplitIter D gradF I N η W₀ t k n)) +
        (1 - I k) • (gradF k wPrev - gradF k (roundDelayedPrev D gradF I N η W₀ t k n)))
    have hcoord : ∀ k : ι,
        ‖I k • (gradF k wPrev - gradF k (roundNonSplitIter D gradF I N η W₀ t k n)) +
          (1 - I k) • (gradF k wPrev - gradF k (roundDelayedPrev D gradF I N η W₀ t k n))‖ ^ 2 ≤
        L ^ 2 * (I k * ‖wPrev - roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 +
          (1 - I k) * ‖wPrev - roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2) := by
      intro k
      have hj2 := norm_weighted_sum_sq_le_sum_mul_norm_sq (Finset.univ : Finset (Fin 2))
        (p := ![I k, 1 - I k])
        (fun s _ ↦ by fin_cases s <;> simp [hI0 k, sub_nonneg.mpr (hI1 k)])
        (by simp [Fin.sum_univ_two])
        (fun s ↦ if s = 0
          then gradF k wPrev - gradF k (roundNonSplitIter D gradF I N η W₀ t k n)
          else gradF k wPrev - gradF k (roundDelayedPrev D gradF I N η W₀ t k n))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ↓reduceIte, Fin.isValue] at hj2
      have ha : ‖gradF k wPrev - gradF k (roundNonSplitIter D gradF I N η W₀ t k n)‖ ^ 2 ≤
          L ^ 2 * ‖wPrev - roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 := by
        have h1 := (hLip k).lipschitz wPrev (roundNonSplitIter D gradF I N η W₀ t k n)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        simpa [mul_pow] using h2
      have hb : ‖gradF k wPrev - gradF k (roundDelayedPrev D gradF I N η W₀ t k n)‖ ^ 2 ≤
          L ^ 2 * ‖wPrev - roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2 := by
        have h1 := (hLip k).lipschitz wPrev (roundDelayedPrev D gradF I N η W₀ t k n)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        simpa [mul_pow] using h2
      have hcomb : I k * ‖gradF k wPrev - gradF k (roundNonSplitIter D gradF I N η W₀ t k n)‖ ^ 2 +
          (1 - I k) *
            ‖gradF k wPrev - gradF k (roundDelayedPrev D gradF I N η W₀ t k n)‖ ^ 2 ≤
          L ^ 2 * (I k * ‖wPrev - roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 +
            (1 - I k) * ‖wPrev - roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left ha (hI0 k),
          mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (hI1 k))]
      simpa using hj2.trans hcomb
    calc
      ‖∑ k : ι, workerWeight D k •
          (I k • (gradF k wPrev - gradF k (roundNonSplitIter D gradF I N η W₀ t k n)) +
           (1 - I k) •
            (gradF k wPrev - gradF k (roundDelayedPrev D gradF I N η W₀ t k n)))‖ ^ 2
          ≤ ∑ k : ι, workerWeight D k *
              ‖I k • (gradF k wPrev - gradF k (roundNonSplitIter D gradF I N η W₀ t k n)) +
               (1 - I k) •
                (gradF k wPrev - gradF k (roundDelayedPrev D gradF I N η W₀ t k n))‖ ^ 2 := hj1
      _ ≤ ∑ k : ι, workerWeight D k * (L ^ 2 *
            (I k * ‖wPrev - roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 +
             (1 - I k) * ‖wPrev - roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2)) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcoord k)
            (workerWeight_nonneg hD hDpos k)
      _ = L ^ 2 * ∑ k : ι, workerWeight D k *
            (I k * ‖wPrev - roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 +
             (1 - I k) * ‖wPrev - roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hscaled_err : (η / 2) * ‖globalGrad D gradF wPrev - gBar‖ ^ 2 ≤
      (η / 2) * L ^ 2 * ∑ k : ι, workerWeight D k *
        (I k * ‖wPrev - roundNonSplitIter D gradF I N η W₀ t k n‖ ^ 2 +
         (1 - I k) * ‖wPrev - roundDelayedPrev D gradF I N η W₀ t k n‖ ^ 2) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hgrad_err (by positivity)
  linarith

private theorem integrable_lemma1_nonSplit_sq {Ω : Type*} [MeasureSpace Ω] (ℙ : Measure Ω)
    [MeasurableSpace E] [BorelSpace E]
    {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k))
    (N : ι → ℕ) (η : ℝ) {W₀ : Ω → E} (hW₀ : Measurable W₀) (t n : ℕ) (k : ι)
    {G : ℝ} (hG : RoundIterGradSqBound ℙ (D := D) gradF I N η W₀ t n G) :
    Integrable (fun ω ↦ ‖virtualAvg D gradF I N η (W₀ ω) t n -
      roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2) ℙ := by
  have hcont_diff : Continuous (fun w₀ : E ↦
      ‖virtualAvg D gradF I N η w₀ t n - roundNonSplitIter D gradF I N η w₀ t k n‖ ^ 2) := by
    have havg := continuous_virtualAvg D (fun j ↦ (hLip j).continuous_grad) I N η t n
    have hloc := continuous_roundNonSplitIter D (fun j ↦ (hLip j).continuous_grad) I N η t k n
    exact (havg.sub hloc).norm.pow 2
  have haesm : AEStronglyMeasurable (fun ω ↦
      ‖virtualAvg D gradF I N η (W₀ ω) t n -
        roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2) ℙ :=
    (hcont_diff.measurable.comp hW₀).aestronglyMeasurable
  have hrhs : Integrable (fun ω ↦ 2 * η ^ 2 * (n : ℝ) * ∑ m ∈ Finset.range n,
      ((∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2)) +
      ‖gradF k (nonSplitLocalStep (gradF k) η
        (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N k)))‖ ^ 2)) ℙ := by
    refine (integrable_finsetSum (Finset.range n) fun m hm ↦ ?_).const_mul _
    rw [Finset.mem_range] at hm
    refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).add (hG m hm k).1
    exact (((hG m hm j).1.const_mul (I j)).add
      ((hG m hm j).2.1.const_mul (1 - I j))).const_mul (workerWeight D j)
  refine hrhs.mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact lemma1_nonSplit_pointwise hD hDpos hI0 hI1 gradF N η (W₀ ω) t n k

private theorem integrable_lemma1_delayed_sq {Ω : Type*} [MeasureSpace Ω] (ℙ : Measure Ω)
    [MeasurableSpace E] [BorelSpace E]
    {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k))
    (N : ι → ℕ) (η : ℝ) {W₀ : Ω → E} (hW₀ : Measurable W₀) (t n : ℕ) (k : ι)
    {G : ℝ} (hG : RoundIterGradSqBound ℙ (D := D) gradF I N η W₀ t n G) :
    Integrable (fun ω ↦ ‖virtualAvg D gradF I N η (W₀ ω) t n -
      roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2) ℙ := by
  have hcont_diff : Continuous (fun w₀ : E ↦
      ‖virtualAvg D gradF I N η w₀ t n - roundDelayedPrev D gradF I N η w₀ t k n‖ ^ 2) := by
    have havg := continuous_virtualAvg D (fun j ↦ (hLip j).continuous_grad) I N η t n
    have hloc := continuous_roundDelayedPrev D (fun j ↦ (hLip j).continuous_grad) I N η t k n
    exact (havg.sub hloc).norm.pow 2
  have haesm : AEStronglyMeasurable (fun ω ↦
      ‖virtualAvg D gradF I N η (W₀ ω) t n -
        roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2) ℙ :=
    (hcont_diff.measurable.comp hW₀).aestronglyMeasurable
  have hrhs : Integrable (fun ω ↦ 2 * η ^ 2 *
      ((n : ℝ) * ∑ m ∈ Finset.range n, ∑ j : ι, workerWeight D j *
        (I j * ‖gradF j (nonSplitLocalStep (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2 +
         (1 - I j) * ‖gradF j (delayedPrev (gradF j) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N j)))‖ ^ 2) +
       ((n - 1 : ℕ) : ℝ) * ∑ m ∈ Finset.range (n - 1),
        ‖gradF k (delayedPrev (gradF k) η
          (globalRoundSeq D gradF I N η (W₀ ω) t) (min m (N k)))‖ ^ 2)) ℙ := by
    refine ((integrable_finsetSum (Finset.range n) fun m hm ↦ ?_).const_mul _ |>.add
      ((integrable_finsetSum (Finset.range (n - 1)) fun m hm ↦ ?_).const_mul _)).const_mul _
    · rw [Finset.mem_range] at hm
      exact integrable_finsetSum Finset.univ fun j _ ↦
        (((hG m hm j).1.const_mul (I j)).add
          ((hG m hm j).2.1.const_mul (1 - I j))).const_mul (workerWeight D j)
    · rw [Finset.mem_range] at hm
      exact (hG m (lt_of_lt_of_le hm (Nat.sub_le n 1)) k).2.1
  refine hrhs.mono' haesm (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact lemma1_delayed_pointwise hD hDpos hI0 hI1 gradF N η (W₀ ω) t n k

private theorem singleRound_step_and_integrable {Ω : Type*} [MeasureSpace Ω] (ℙ : Measure Ω)
    [MeasurableSpace E] [BorelSpace E]
    {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L μ : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k)) (hLpos : 0 < L)
    (hconv : StrongConvexOn Set.univ μ (globalLoss D F)) (hμpos : 0 < μ)
    {N : ι → ℕ} {Nmax : ℕ} (hN : ∀ k, N k = Nmax) {η : ℝ} (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    (hμη : μ * η ≤ 1)
    {W₀ : Ω → E} (hW₀ : Measurable W₀) {wStar : E} (hgradStar : globalGrad D gradF wStar = 0)
    (t : ℕ) {G : ℝ} (hG : RoundIterGradSqBound ℙ (D := D) gradF I N η W₀ t Nmax G)
    (hint0 : Integrable (fun ω ↦
      globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t 0) - globalLoss D F wStar) ℙ)
    (n : ℕ) (hn : n ≤ Nmax) :
    Integrable (fun ω ↦
      globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t n) - globalLoss D F wStar) ℙ ∧
    ∫ ω, (globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t n) - globalLoss D F wStar) ∂ℙ ≤
      (1 - μ * η) ^ n * ∫ ω,
        (globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t 0) - globalLoss D F wStar) ∂ℙ +
        ∑ m ∈ Finset.range n, (1 - μ * η) ^ m * alphaStepTight D I η G L (n - m) := by
  have hLipG := hasLipschitzGrad_globalLoss hD hDpos hLip
  have hmin : IsMinOn (globalLoss D F) Set.univ wStar :=
    isMinOn_of_strongConvex_grad_eq_zero hconv hμpos.le (hLipG.hasFDerivAt wStar) hgradStar
  have hnonneg : ∀ (m : ℕ) (ω : Ω),
      0 ≤ globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t m) - globalLoss D F wStar :=
    fun m ω ↦ sub_nonneg.mpr (hmin (Set.mem_univ _))
  induction n with
  | zero =>
    refine ⟨hint0, ?_⟩
    simp [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
  | succ n ih =>
    have hn_lt : n < Nmax := Nat.lt_of_succ_le hn
    obtain ⟨hint_n, hdesc_n⟩ := ih hn_lt.le
    have hGn : RoundIterGradSqBound ℙ (D := D) gradF I N η W₀ t n G := hG.mono hn_lt.le
    have hint_ns : ∀ k : ι, Integrable (fun ω ↦ ‖virtualAvg D gradF I N η (W₀ ω) t n -
        roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2) ℙ :=
      fun k ↦ integrable_lemma1_nonSplit_sq ℙ hD hDpos hI0 hI1 hLip N η hW₀ t n k hGn
    have hint_del : ∀ k : ι, Integrable (fun ω ↦ ‖virtualAvg D gradF I N η (W₀ ω) t n -
        roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2) ℙ :=
      fun k ↦ integrable_lemma1_delayed_sq ℙ hD hDpos hI0 hI1 hLip N η hW₀ t n k hGn
    let term : ι → Ω → ℝ := fun k ω ↦ workerWeight D k *
      (I k * ‖virtualAvg D gradF I N η (W₀ ω) t n -
          roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2 +
       (1 - I k) * ‖virtualAvg D gradF I N η (W₀ ω) t n -
          roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2)
    have hterm_int : ∀ k : ι, Integrable (term k) ℙ := fun k ↦
      (((hint_ns k).const_mul (I k)).add
        ((hint_del k).const_mul (1 - I k))).const_mul (workerWeight D k)
    let errTerm : Ω → ℝ := fun ω ↦ (η / 2) * L ^ 2 * ∑ k : ι, term k ω
    have hint_err : Integrable errTerm ℙ :=
      (integrable_finsetSum Finset.univ fun k _ ↦ hterm_int k).const_mul _
    have hint_rhs : Integrable (fun ω ↦ (1 - μ * η) *
        (globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t n) - globalLoss D F wStar) +
        errTerm ω) ℙ := (hint_n.const_mul (1 - μ * η)).add hint_err
    have haesm_next : AEStronglyMeasurable (fun ω ↦
        globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t (n + 1)) - globalLoss D F wStar) ℙ := by
      have hcont : Continuous (fun w₀ : E ↦
          globalLoss D F (virtualAvg D gradF I N η w₀ t (n + 1)) - globalLoss D F wStar) :=
        ((hLipG.continuous.comp
          (continuous_virtualAvg D (fun j ↦ (hLip j).continuous_grad) I N η t (n + 1))).sub
          continuous_const)
      exact (hcont.measurable.comp hW₀).aestronglyMeasurable
    have hint_next : Integrable (fun ω ↦
        globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t (n + 1)) - globalLoss D F wStar) ℙ := by
      refine hint_rhs.mono' haesm_next (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hnonneg (n + 1) ω)]
      exact oneStep_pointwise_descent hD hDpos hI0 hI1 hLip hLpos hconv hμpos hN hη0 hηL
        (W₀ ω) wStar t hn_lt
    have hmono : ∫ ω, (globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t (n + 1)) -
        globalLoss D F wStar) ∂ℙ ≤
        ∫ ω, ((1 - μ * η) * (globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t n) -
          globalLoss D F wStar) + errTerm ω) ∂ℙ :=
      integral_mono hint_next hint_rhs fun ω ↦
        oneStep_pointwise_descent hD hDpos hI0 hI1 hLip hLpos hconv hμpos hN hη0 hηL
          (W₀ ω) wStar t hn_lt
    rw [integral_add (hint_n.const_mul (1 - μ * η)) hint_err, integral_const_mul] at hmono
    have herr_bd : ∫ ω, errTerm ω ∂ℙ ≤ alphaStepTight D I η G L (n + 1) := by
      have herr_eq : ∫ ω, errTerm ω ∂ℙ = (η / 2) * L ^ 2 * ∑ k : ι, workerWeight D k *
          (I k * ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
              roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂ℙ +
           (1 - I k) * ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
              roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂ℙ) := by
        dsimp only [errTerm]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hterm_int k]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [term]
        rw [integral_const_mul, integral_add ((hint_ns k).const_mul _) ((hint_del k).const_mul _),
          integral_const_mul, integral_const_mul]
      rw [herr_eq, alphaStepTight_def]
      have hsum_le : ∑ k : ι, workerWeight D k *
          (I k * ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
              roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂ℙ +
           (1 - I k) * ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
              roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂ℙ) ≤
          ∑ k : ι, workerWeight D k *
            (I k * (4 * η ^ 2 * (n : ℝ) ^ 2 * G ^ 2) +
             (1 - I k) * (2 * η ^ 2 * ((n : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ) ^ 2) * G ^ 2)) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (add_le_add ?_ ?_)
          (workerWeight_nonneg hD hDpos k)
        · exact mul_le_mul_of_nonneg_left (lemma1_nonSplit_expectation ℙ hD hDpos hI0 hI1
            gradF N η W₀ t n k hGn (hint_ns k)) (hI0 k)
        · exact mul_le_mul_of_nonneg_left (lemma1_delayed_expectation ℙ hD hDpos hI0 hI1
            gradF N η W₀ t n k hGn (hint_del k)) (sub_nonneg.mpr (hI1 k))
      calc
        (η / 2) * L ^ 2 * ∑ k : ι, workerWeight D k *
            (I k * ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
                roundNonSplitIter D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂ℙ +
             (1 - I k) * ∫ ω, ‖virtualAvg D gradF I N η (W₀ ω) t n -
                roundDelayedPrev D gradF I N η (W₀ ω) t k n‖ ^ 2 ∂ℙ)
            ≤ (η / 2) * L ^ 2 * ∑ k : ι, workerWeight D k *
                (I k * (4 * η ^ 2 * (n : ℝ) ^ 2 * G ^ 2) +
                 (1 - I k) * (2 * η ^ 2 * ((n : ℝ) ^ 2 + ((n - 1 : ℕ) : ℝ) ^ 2) * G ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = η ^ 3 * G ^ 2 * L ^ 2 * ∑ k : ι, workerWeight D k *
              (2 * I k * (((n + 1 - 1 : ℕ) : ℝ) ^ 2) +
               (1 - I k) * ((((n + 1 - 1 : ℕ) : ℝ) ^ 2) +
                 (((n + 1 - 2 : ℕ) : ℝ) ^ 2))) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hsub1 : n + 1 - 1 = n := rfl
              have hsub2 : n + 1 - 2 = n - 1 := rfl
              rw [hsub1, hsub2]
              ring
    have hρη : 0 ≤ 1 - μ * η := sub_nonneg.mpr hμη
    have hunroll : (1 - μ * η) * ∫ ω,
          (globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t n) - globalLoss D F wStar) ∂ℙ +
          alphaStepTight D I η G L (n + 1) ≤
        (1 - μ * η) ^ (n + 1) * ∫ ω,
          (globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t 0) - globalLoss D F wStar) ∂ℙ +
          ∑ m ∈ Finset.range (n + 1), (1 - μ * η) ^ m * alphaStepTight D I η G L (n + 1 - m) := by
      have hscaled := add_le_add (mul_le_mul_of_nonneg_left hdesc_n hρη)
        (le_refl (alphaStepTight D I η G L (n + 1)))
      refine hscaled.trans_eq ?_
      rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum, Finset.sum_range_succ',
        pow_zero, one_mul, Nat.sub_zero, add_assoc]
      congr 2
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← mul_assoc, ← pow_succ', Nat.succ_sub_succ_eq_sub]
    exact ⟨hint_next, hmono.trans ((add_le_add le_rfl herr_bd).trans hunroll)⟩

private theorem mul_step_le_one_of_strongConvex_lipschitzGrad [Nontrivial E]
    {D : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L μ η : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k)) (hLpos : 0 < L)
    (hconv : StrongConvexOn Set.univ μ (globalLoss D F))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) :
    μ * η ≤ 1 := by
  have hLipG := hasLipschitzGrad_globalLoss hD hDpos hLip
  have hμL : μ ≤ L := hconv.le_of_hasLipschitzGrad hLipG
  calc μ * η ≤ L * η := mul_le_mul_of_nonneg_right hμL hη0
    _ ≤ 1 := (le_div_iff₀' hLpos).mp hηL

/-- Single-round expectation convergence bound (Appendix B, eq. `(44)`) in the tighter
`alphaStepTight` form. -/
theorem theorem1_singleRound_tight {Ω : Type*} [MeasureSpace Ω] (ℙ : Measure Ω)
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L μ : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k)) (hLpos : 0 < L)
    (hconv : StrongConvexOn Set.univ μ (globalLoss D F)) (hμpos : 0 < μ)
    {N : ι → ℕ} {Nmax : ℕ} (hN : ∀ k, N k = Nmax) {η : ℝ} (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {W₀ : Ω → E} (hW₀ : Measurable W₀) {wStar : E} (hgradStar : globalGrad D gradF wStar = 0)
    (t : ℕ) {G : ℝ} (hG : RoundIterGradSqBound ℙ (D := D) gradF I N η W₀ t Nmax G)
    (hint : Integrable (fun ω ↦
      globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) t) - globalLoss D F wStar) ℙ) :
    Integrable (fun ω ↦
      globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) (t + 1)) - globalLoss D F wStar) ℙ ∧
    ∫ ω, (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) (t + 1)) - globalLoss D F wStar) ∂ℙ ≤
      (1 - μ * η) ^ Nmax * ∫ ω,
        (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) t) - globalLoss D F wStar) ∂ℙ +
        ∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStepTight D I η G L (Nmax - n) := by
  have hμη := mul_step_le_one_of_strongConvex_lipschitzGrad hD hDpos hLip hLpos hconv hη0 hηL
  have h0_eq : (fun ω ↦ globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t 0) -
      globalLoss D F wStar) =
      (fun ω ↦ globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) t) - globalLoss D F wStar) := by
    ext ω; rw [virtualAvg_zero D gradF I N η (W₀ ω) t hDpos]
  have hN_eq : (fun ω ↦ globalLoss D F (virtualAvg D gradF I N η (W₀ ω) t Nmax) -
      globalLoss D F wStar) =
      (fun ω ↦ globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) (t + 1)) -
        globalLoss D F wStar) := by
    ext ω; rw [virtualAvg_of_forall_le D gradF I N η (W₀ ω) t Nmax fun k ↦ (hN k).le]
  have res := singleRound_step_and_integrable ℙ hD hDpos hI0 hI1 hLip hLpos hconv hμpos hN hη0
    hηL hμη hW₀ hgradStar t hG (h0_eq ▸ hint) Nmax le_rfl
  rwa [h0_eq, hN_eq] at res

/-- **Theorem 1** (tighter `ℕ`-truncated form): after `τ` global rounds under homogeneous local
step counts `∀ k, N k = Nmax`, `L`-smoothness, `μ`-strong convexity, `0 ≤ η ≤ 1 / L`, and
visited-iterate bounded second moments `RoundIterGradSqBound`,
`𝔼[F(W_τ) - F(w*)] ≤ (1 - μ * η)^(Nmax * τ) * 𝔼[F(W₀) - F(w*)] + alphaAccumTight`. -/
theorem theorem1_convergence_bound_tight {Ω : Type*} [MeasureSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L μ : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k)) (hLpos : 0 < L)
    (hconv : StrongConvexOn Set.univ μ (globalLoss D F)) (hμpos : 0 < μ)
    {N : ι → ℕ} {Nmax : ℕ} (hN : ∀ k, N k = Nmax) {η : ℝ} (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {W₀ : Ω → E} (hW₀ : Measurable W₀) (hW₀_int : Integrable (fun ω ↦ globalLoss D F (W₀ ω)) ℙ)
    {wStar : E} (hgradStar : globalGrad D gradF wStar = 0)
    (τ : ℕ) {G : ℝ} (hG : ∀ t < τ, RoundIterGradSqBound ℙ (D := D) gradF I N η W₀ t Nmax G) :
    Integrable (fun ω ↦
      globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) τ) - globalLoss D F wStar) ℙ ∧
    ∫ ω, (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) τ) - globalLoss D F wStar) ∂ℙ ≤
      (1 - μ * η) ^ (Nmax * τ) *
          ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F wStar) ∂ℙ +
        alphaAccumTight D I μ η G L Nmax τ := by
  have hint0 : Integrable (fun ω ↦
      globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) 0) - globalLoss D F wStar) ℙ := by
    simp_rw [globalRoundSeq_zero]
    exact hW₀_int.sub (integrable_const (globalLoss D F wStar))
  have hμη := mul_step_le_one_of_strongConvex_lipschitzGrad hD hDpos hLip hLpos hconv hη0 hηL
  have hρη : 0 ≤ 1 - μ * η := sub_nonneg.mpr hμη
  induction τ with
  | zero =>
    refine ⟨hint0, ?_⟩
    simp [mul_zero, pow_zero, one_mul, globalRoundSeq_zero, alphaAccumTight_zero, add_zero]
  | succ τ ih =>
    obtain ⟨hint_τ, hbd_τ⟩ := ih fun t ht ↦ hG t (Nat.lt_succ_of_lt ht)
    obtain ⟨hint_next, hstep⟩ := theorem1_singleRound_tight ℙ hD hDpos hI0 hI1 hLip hLpos hconv
      hμpos hN hη0 hηL hW₀ hgradStar τ (hG τ (Nat.lt_succ_self τ)) hint_τ
    refine ⟨hint_next, hstep.trans ?_⟩
    have hq : 0 ≤ (1 - μ * η) ^ Nmax := pow_nonneg hρη Nmax
    let β := ∑ n ∈ Finset.range Nmax, (1 - μ * η) ^ n * alphaStepTight D I η G L (Nmax - n)
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hbd_τ hq) (le_refl β)
    refine hcomb.trans_eq ?_
    rw [mul_add, ← mul_assoc, ← pow_add, show Nmax + Nmax * τ = Nmax * (τ + 1) by ring]
    rw [alphaAccumTight_def, alphaAccumTight_def, Finset.mul_sum, Finset.sum_range_succ',
      mul_zero, pow_zero, one_mul, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_assoc, ← pow_add, show Nmax + Nmax * t = Nmax * (t + 1) by ring]

/-- **Theorem 1** (Section 3.2, eq. `(27)` / Appendix B, eq. `(45)` verbatim error offset
`alphaAccum`, repaired for homogeneous local step counts `∀ k, N k = Nmax` and visited-iterate
bounded gradients):
`𝔼[F(W_τ) - F(w*)] ≤ (1 - μ * η)^(Nmax * τ) * 𝔼[F(W₀) - F(w*)] + alphaAccum D I μ η G L Nmax τ`. -/
theorem theorem1_convergence_bound {Ω : Type*} [MeasureSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L μ : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k)) (hLpos : 0 < L)
    (hconv : StrongConvexOn Set.univ μ (globalLoss D F)) (hμpos : 0 < μ)
    {N : ι → ℕ} {Nmax : ℕ} (hN : ∀ k, N k = Nmax) {η : ℝ} (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {W₀ : Ω → E} (hW₀ : Measurable W₀) (hW₀_int : Integrable (fun ω ↦ globalLoss D F (W₀ ω)) ℙ)
    {wStar : E} (hgradStar : globalGrad D gradF wStar = 0)
    (τ : ℕ) {G : ℝ} (hG : ∀ t < τ, RoundIterGradSqBound ℙ (D := D) gradF I N η W₀ t Nmax G) :
    ∫ ω, (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) τ) - globalLoss D F wStar) ∂ℙ ≤
      (1 - μ * η) ^ (Nmax * τ) *
          ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F wStar) ∂ℙ +
        alphaAccum D I μ η G L Nmax τ := by
  have hμη := mul_step_le_one_of_strongConvex_lipschitzGrad hD hDpos hLip hLpos hconv hη0 hηL
  have hρη : 0 ≤ 1 - μ * η := sub_nonneg.mpr hμη
  have htight := (theorem1_convergence_bound_tight ℙ hD hDpos hI0 hI1 hLip hLpos hconv hμpos hN hη0
    hηL hW₀ hW₀_int hgradStar τ hG).2
  exact htight.trans (add_le_add le_rfl
    (alphaAccumTight_le_alphaAccum hD hDpos hI0 hI1 hη0 hρη G L Nmax τ))

end ConvergenceProof

/-! ### Round complexity analysis (Section 3.3, eqs. (28)–(29)) -/

section RoundComplexity

/-- Exact algebraic equivalence underlying Section 3.3 (eqs. `(28)`–`(29)`): for fixed
contraction factor `ρ ∈ (0, 1)`, positive initial suboptimality `E₀ > 0`, `Nmax > 0`, and
target excess margin `ε - αBound > 0`,
`ρ ^ (Nmax * τ) * E₀ + αBound ≤ ε ↔ Real.logb ρ ((ε - αBound) / E₀) / Nmax ≤ τ`. -/
theorem roundComplexity_iff {ρ E₀ αBound ε : ℝ} {Nmax τ : ℕ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hE₀ : 0 < E₀) (hε : αBound < ε) (hNmax : 0 < Nmax) :
    ρ ^ (Nmax * τ) * E₀ + αBound ≤ ε ↔
      Real.logb ρ ((ε - αBound) / E₀) / (Nmax : ℝ) ≤ (τ : ℝ) := by
  set φ := (ε - αBound) / E₀
  have hφ : 0 < φ := div_pos (sub_pos.mpr hε) hE₀
  have hlog_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hNpos : (0 : ℝ) < (Nmax : ℝ) := Nat.cast_pos.mpr hNmax
  have h1 : ρ ^ (Nmax * τ) * E₀ + αBound ≤ ε ↔ ρ ^ (Nmax * τ) ≤ φ := by
    rw [← le_sub_iff_add_le, le_div_iff₀ hE₀]
  have h2 : ρ ^ (Nmax * τ) ≤ φ ↔ Real.log (ρ ^ (Nmax * τ)) ≤ Real.log φ :=
    (Real.log_le_log_iff (pow_pos hρ0 _) hφ).symm
  have h3 : Real.log (ρ ^ (Nmax * τ)) ≤ Real.log φ ↔
      Real.log φ / Real.log ρ ≤ ((Nmax : ℝ) * (τ : ℝ)) := by
    rw [Real.log_pow, Nat.cast_mul, div_le_iff_of_neg hlog_neg, mul_comm ((Nmax : ℝ) * (τ : ℝ))]
  have h4 : Real.log φ / Real.log ρ ≤ ((Nmax : ℝ) * (τ : ℝ)) ↔
      Real.logb ρ φ / (Nmax : ℝ) ≤ (τ : ℝ) := by
    rw [Real.logb, div_le_iff₀' hNpos]
  exact h1.trans (h2.trans (h3.trans h4))

/-- Repaired Section 3.3 round-complexity sufficiency theorem: when `ρ = 1 - μ * η ∈ (0, 1)`,
`N k = Nmax > 0`, `α̂_∞ < ε`, and `τ ≥ log_ρ((ε - α̂_∞) / 𝔼[F(W₀) - F(w*)]) / Nmax`,
Theorem 1 guarantees `𝔼[F(W_τ) - F(w*)] ≤ ε`. -/
theorem roundComplexity_sufficient_of_infiniteHorizon {ι E Ω : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] [MeasureSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {D I : ι → ℝ} (hD : ∀ k, 0 ≤ D k) (hDpos : 0 < totalData D)
    (hI0 : ∀ k, 0 ≤ I k) (hI1 : ∀ k, I k ≤ 1)
    {F : ι → E → ℝ} {gradF : ι → E → E} {L μ : ℝ}
    (hLip : ∀ k, TauCeti.HasLipschitzGrad L (F k) (gradF k)) (hLpos : 0 < L)
    (hconv : StrongConvexOn Set.univ μ (globalLoss D F)) (hμpos : 0 < μ)
    {N : ι → ℕ} {Nmax : ℕ} (hN : ∀ k, N k = Nmax) (hNmax : 0 < Nmax)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / L) (hμη_lt : μ * η < 1)
    {W₀ : Ω → E} (hW₀ : Measurable W₀) (hW₀_int : Integrable (fun ω ↦ globalLoss D F (W₀ ω)) ℙ)
    {wStar : E} (hgradStar : globalGrad D gradF wStar = 0)
    {G ε : ℝ} (τ : ℕ) (hG : ∀ t < τ, RoundIterGradSqBound ℙ (D := D) gradF I N η W₀ t Nmax G)
    (hε : alphaInfiniteHorizon D I μ η G L Nmax < ε)
    (hE0_pos : 0 < ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F wStar) ∂ℙ)
    (hτ : Real.logb (1 - μ * η) ((ε - alphaInfiniteHorizon D I μ η G L Nmax) /
        ∫ ω, (globalLoss D F (W₀ ω) - globalLoss D F wStar) ∂ℙ) / (Nmax : ℝ) ≤ (τ : ℝ)) :
    ∫ ω, (globalLoss D F (globalRoundSeq D gradF I N η (W₀ ω) τ) - globalLoss D F wStar) ∂ℙ ≤
      ε := by
  have hρ0 : 0 < 1 - μ * η := sub_pos.mpr hμη_lt
  have hρ1 : 1 - μ * η < 1 := sub_lt_self 1 (mul_pos hμpos hη0)
  have hconv_bd := theorem1_convergence_bound ℙ hD hDpos hI0 hI1 hLip hLpos hconv hμpos hN hη0.le
    hηL hW₀ hW₀_int hgradStar τ hG
  have hα_le := alphaAccum_le_alphaInfiniteHorizon hD hDpos hI0 hI1 hη0.le hρ0.le hρ1 G L hNmax τ
  have htail := (roundComplexity_iff hρ0 hρ1 hE0_pos hε hNmax).mpr hτ
  linarith

end RoundComplexity

end Papers.arxiv_2209_02428
