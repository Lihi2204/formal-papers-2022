module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes O. Royset, "Consistent
   approximations in composite optimization", arXiv:2201.05250,
   https://arxiv.org/abs/2201.05250, DOI: https://doi.org/10.1007/s10107-022-01909-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05250.ExamplesPart1

import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Composite Approximation Examples: Min-Function Smoothing and Quadratic Penalty Methods

Continues Section 3 of Johannes O. Royset, *Consistent approximations in composite optimization*
(`arXiv:2201.05250`, lines 510–565) under standard Lean axioms, formalizing log-sum-exp smoothing
of finite coordinatewise min-functions and exterior quadratic penalty approximations for inequality
constraints, together with their combined outer/lower-bounding weak consistency guarantee.

## Main declarations

- Min-function smoothing: `minCoord`, `logSumExpMin`, `logSumExpWeight`, `minInnerMap`,
  `logSumExpInnerMap`, `logSumExpMin_error_bounds`, `contDiff_logSumExpMin`,
  `hasGradientAt_logSumExpMin`, `gradient_logSumExpMin`,
  `active_gradient_subset_convexHull_innerLimitingSubdiff_minCoord`,
  `convexHull_innerLimitingSubdiff_minCoord_eq`, `isCoordSubdiffStable_logSumExpMin`,
  `minFcn_isWeaklyConsistentApprox`.
- Penalty methods: `penFeasibleCone`, `penTargetOuter`, `penApproxOuter`,
  `inGamma0_penTargetOuter`, `inGamma0_penApproxOuter`, `penApproxOuter_mono`,
  `penApproxOuter_le_penTargetOuter`, `tendstoGamma_penApproxOuter`, `pen_isConsistentApprox`,
  `pen_isWeaklyConsistentApprox`, `pen_minFcn_isWeaklyConsistentApprox`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`
(`arXiv:2201.05250`):
- Example 3.5 (, `\eqref{eqn:smoothingerror}`, lines 510–546): `minCoord`,
  `logSumExpMin`, `logSumExpWeight`, `minInnerMap`, `logSumExpInnerMap`,
  `logSumExpMin_error_bounds`, `contDiff_logSumExpMin`, `hasGradientAt_logSumExpMin`,
  `gradient_logSumExpMin`, `active_gradient_subset_convexHull_innerLimitingSubdiff_minCoord`,
  `convexHull_innerLimitingSubdiff_minCoord_eq`, `isCoordSubdiffStable_logSumExpMin`,
  `minFcn_isWeaklyConsistentApprox`.
- Example 3.6 (, lines 551–565): `penFeasibleCone`, `penTargetOuter`,
  `penApproxOuter`, `inGamma0_penTargetOuter`, `inGamma0_penApproxOuter`,
  `penApproxOuter_mono`, `penApproxOuter_le_penTargetOuter`, `tendstoGamma_penApproxOuter`,
  `pen_isConsistentApprox`, `pen_isWeaklyConsistentApprox`, `pen_minFcn_isWeaklyConsistentApprox`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Min-Function Log-Sum-Exp Smoothing -/

section MinFunctions

variable {n m s : ℕ}

/-- Pointwise minimum `min_{k ∈ Fin s} g_k(x)` of a nonempty finite family (`1 ≤ s`) on `ℝ^n`. -/
def minCoord (hs : 1 ≤ s) (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Finset.univ : Finset (Fin s)).inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun k ↦ g k x)

/-- Definitional unfolding of `minCoord`. -/
theorem minCoord_def (hs : 1 ≤ s) (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ) :
    minCoord hs g = fun x ↦
      (Finset.univ : Finset (Fin s)).inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun k ↦ g k x) := by
  unfold minCoord; rfl

@[simp, grind =] theorem minCoord_apply (hs : 1 ≤ s) (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : minCoord hs g x =
      (Finset.univ : Finset (Fin s)).inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun k ↦ g k x) := by
  unfold minCoord; rfl

/-- Pointwise lower bound `minCoord hs g x ≤ g k x` for every branch `k : Fin s`. -/
theorem minCoord_le (hs : 1 ≤ s) (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin s) : minCoord hs g x ≤ g k x := by
  rw [minCoord_apply]; exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Existence of an active index `k : Fin s` attaining `g k x = minCoord hs g x`. -/
theorem exists_eq_minCoord (hs : 1 ≤ s) (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ∃ k : Fin s, g k x = minCoord hs g x := by
  rw [minCoord_apply]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hs⟩, Finset.mem_univ _⟩ (fun k ↦ g k x)
  exact ⟨k, hk.symm⟩

/-- Smooth lower log-sum-exp approximation `-(1 / θ) * ln (∑ k, exp (-θ * g_k(x)))`. -/
def logSumExpMin (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / θ) * Real.log (∑ k : Fin s, Real.exp (-θ * g k x))

/-- Definitional unfolding of `logSumExpMin`. -/
theorem logSumExpMin_def (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    logSumExpMin g θ = fun x ↦ -(1 / θ) * Real.log (∑ k : Fin s, Real.exp (-θ * g k x)) := by
  unfold logSumExpMin; rfl

@[simp, grind =] theorem logSumExpMin_apply (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logSumExpMin g θ x = -(1 / θ) * Real.log (∑ k : Fin s, Real.exp (-θ * g k x)) := by
  unfold logSumExpMin; rfl

/-- Gibbs weight `μ_k(x) = exp(-θ g_k(x)) / ∑ j, exp(-θ g_j(x))` of branch `k : Fin s`. -/
def logSumExpWeight (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) (k : Fin s)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-θ * g k x) / ∑ j : Fin s, Real.exp (-θ * g j x)

/-- Definitional unfolding of `logSumExpWeight`. -/
theorem logSumExpWeight_def (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) (k : Fin s) :
    logSumExpWeight g θ k =
      fun x ↦ Real.exp (-θ * g k x) / ∑ j : Fin s, Real.exp (-θ * g j x) := by
  unfold logSumExpWeight; rfl

@[simp, grind =] theorem logSumExpWeight_apply (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℝ) (k : Fin s) (x : EuclideanSpace ℝ (Fin n)) :
    logSumExpWeight g θ k x = Real.exp (-θ * g k x) / ∑ j : Fin s, Real.exp (-θ * g j x) := by
  unfold logSumExpWeight; rfl

/-- Shifted representation `μ_k(x) = exp(θ(minCoord - g_k)) / ∑ j, exp(θ(minCoord - g_j))`. -/
theorem logSumExpWeight_eq_shifted (hs : 1 ≤ s) (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : ℝ) (k : Fin s) (x : EuclideanSpace ℝ (Fin n)) :
    logSumExpWeight g θ k x = Real.exp (θ * (minCoord hs g x - g k x)) /
      ∑ j : Fin s, Real.exp (θ * (minCoord hs g x - g j x)) := by
  rw [logSumExpWeight_apply]
  have hshift : ∀ j : Fin s, Real.exp (θ * (minCoord hs g x - g j x)) =
      Real.exp (θ * minCoord hs g x) * Real.exp (-θ * g j x) := fun j ↦ by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hshift, ← Finset.mul_sum]; exact (mul_div_mul_left _ _ (Real.exp_pos _).ne').symm

/-- Positivity, bound `≤ 1`, and unit-sum simplex property of `logSumExpWeight` (`1 ≤ s`). -/
theorem logSumExpWeight_pos_and_sum_eq_one (hs : 1 ≤ s)
    (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (∀ k : Fin s, 0 < logSumExpWeight g θ k x ∧ logSumExpWeight g θ k x ≤ 1) ∧
      ∑ k : Fin s, logSumExpWeight g θ k x = 1 := by
  have hden_pos : 0 < ∑ j : Fin s, Real.exp (-θ * g j x) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  refine ⟨fun k ↦ ⟨div_pos (Real.exp_pos _) hden_pos, (div_le_one hden_pos).2
    (Finset.single_le_sum (f := fun j ↦ Real.exp (-θ * g j x))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k))⟩, ?_⟩
  simp_rw [logSumExpWeight_apply, ← Finset.sum_div]; exact div_self hden_pos.ne'

/-- Uniform two-sided smoothing error bound `0 ≤ minCoord hs g x - logSumExpMin g θ x ≤ ln s / θ`
for `1 ≤ s` and `0 < θ`. -/
theorem logSumExpMin_error_bounds (hs : 1 ≤ s) (g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ)
    {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ minCoord hs g x - logSumExpMin g θ x ∧
      minCoord hs g x - logSumExpMin g θ x ≤ Real.log (s : ℝ) / θ := by
  let μ : ℝ := minCoord hs g x; obtain ⟨k₀, hk₀⟩ := exists_eq_minCoord hs g x
  let S : ℝ := ∑ k : Fin s, Real.exp (θ * (μ - g k x))
  have hsum_eq : ∑ k : Fin s, Real.exp (-θ * g k x) = Real.exp (-θ * μ) * S := by
    dsimp [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.exp_add]; congr 1; ring
  have hS_ge_one : 1 ≤ S := by
    have hk₀_eq : Real.exp (θ * (μ - g k₀ x)) = 1 := by
      dsimp [μ]; rw [hk₀, sub_self, mul_zero]; simp
    exact hk₀_eq ▸ Finset.single_le_sum (f := fun k ↦ Real.exp (θ * (μ - g k x)))
      (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k₀)
  have hS_le_s : S ≤ (s : ℝ) :=
    (Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin s))) ↦
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hθ.le
        (sub_nonpos.2 (minCoord_le hs g x k)))).trans_eq (by simp)
  have hdiff : minCoord hs g x - logSumExpMin g θ x = Real.log S / θ := by
    change μ - logSumExpMin g θ x = Real.log S / θ
    rw [logSumExpMin_apply, hsum_eq, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
    field_simp [hθ.ne']; ring
  rw [hdiff]; exact ⟨div_nonneg (Real.log_nonneg hS_ge_one) hθ.le,
    div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hS_le_s) hθ.le⟩

/-- Smoothness (`ContDiff ℝ 1`) of `logSumExpMin g θ` when `1 ≤ s` and each `g k` is `C¹`. -/
theorem contDiff_logSumExpMin (hs : 1 ≤ s) {g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ k : Fin s, ContDiff ℝ 1 (g k)) (θ : ℝ) : ContDiff ℝ 1 (logSumExpMin g θ) := by
  rw [logSumExpMin_def]
  exact contDiff_const.mul ((ContDiff.sum fun k _ ↦ (contDiff_const.mul (hg k)).exp).log fun x ↦
    (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hs⟩, Finset.mem_univ _⟩).ne')

/-- Gibbs-weighted gradient derivative of `logSumExpMin g θ` when `1 ≤ s` and `θ ≠ 0`. -/
theorem hasGradientAt_logSumExpMin (hs : 1 ≤ s) {g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∀ k : Fin s, DifferentiableAt ℝ (g k) x)
    {θ : ℝ} (hθ : θ ≠ 0) :
    HasGradientAt (logSumExpMin g θ)
      (∑ k : Fin s, logSumExpWeight g θ k x • gradient (g k) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, logSumExpMin_def]
  let L : Fin s → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun k ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gradient (g k) x)
  have hexp : ∀ k : Fin s, HasFDerivAt (fun y ↦ Real.exp (-θ * g k y))
      (Real.exp (-θ * g k x) • ((-θ) • L k)) x := fun k ↦
    ((hasGradientAt_iff_hasFDerivAt.1 (hg k).hasGradientAt).const_mul (-θ)).exp
  let S : ℝ := ∑ j : Fin s, Real.exp (-θ * g j x)
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ ↦ Real.exp_pos _) ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hlog := (Real.hasDerivAt_log hS_pos.ne').comp_hasFDerivAt x
    (HasFDerivAt.fun_sum fun k _ ↦ hexp k)
  refine (hlog.const_mul (-(1 / θ))).congr_fderiv ?_
  ext v; rw [InnerProductSpace.toDual_apply_apply, sum_inner]
  simp only [L, smul_apply, sum_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    real_inner_smul_left, logSumExpWeight_apply]
  have hfac : (∑ k : Fin s, Real.exp (-θ * g k x) * (-θ * ⟪gradient (g k) x, v⟫_ℝ)) =
      (-θ) * ∑ k : Fin s, Real.exp (-θ * g k x) * ⟪gradient (g k) x, v⟫_ℝ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  change -(1 / θ) * (S⁻¹ * ∑ k : Fin s, Real.exp (-θ * g k x) * (-θ * ⟪gradient (g k) x, v⟫_ℝ)) =
    ∑ k : Fin s, (Real.exp (-θ * g k x) / S) * ⟪gradient (g k) x, v⟫_ℝ
  rw [hfac]
  have hrhs : (∑ k : Fin s, (Real.exp (-θ * g k x) / S) * ⟪gradient (g k) x, v⟫_ℝ) =
      S⁻¹ * ∑ k : Fin s, Real.exp (-θ * g k x) * ⟪gradient (g k) x, v⟫_ℝ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrhs]; field_simp [hθ]

/-- Explicit gradient formula `∇(logSumExpMin g θ)(x) = ∑ k, μ_k(x) • ∇(g k)(x)` for `θ ≠ 0`. -/
theorem gradient_logSumExpMin (hs : 1 ≤ s) {g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ∀ k : Fin s, DifferentiableAt ℝ (g k) x)
    {θ : ℝ} (hθ : θ ≠ 0) :
    gradient (logSumExpMin g θ) x = ∑ k : Fin s, logSumExpWeight g θ k x • gradient (g k) x :=
  (hasGradientAt_logSumExpMin hs hg hθ).gradient

private lemma locallyLipschitz_minCoord (hs : 1 ≤ s) {g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ k : Fin s, ContDiff ℝ 1 (g k)) : LocallyLipschitz (minCoord hs g) := by
  rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]; intro x
  choose K hK using fun k : Fin s ↦
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (hg k).locallyLipschitz x
  let U : Set (EuclideanSpace ℝ (Fin n)) := ⋂ k : Fin s, (hK k).2.choose
  let M : ℝ := ∑ k : Fin s, K k
  refine ⟨M, Finset.sum_nonneg fun k _ ↦ (hK k).1, U,
    Filter.iInter_mem.2 fun k ↦ (hK k).2.choose_spec.1, fun y hy z hz ↦ ?_⟩
  have hbound : ∀ u ∈ U, ∀ v ∈ U, minCoord hs g u - minCoord hs g v ≤ M * ‖u - v‖ :=
    fun u hu v hv ↦ by
      obtain ⟨k₀, hk₀⟩ := exists_eq_minCoord hs g v
      have h1 : minCoord hs g u - minCoord hs g v ≤ |g k₀ u - g k₀ v| := by
        rw [← hk₀]; exact (sub_le_sub_right (minCoord_le hs g u k₀) _).trans (le_abs_self _)
      have h2 : |g k₀ u - g k₀ v| ≤ K k₀ * ‖u - v‖ :=
        (hK k₀).2.choose_spec.2 u (mem_iInter.1 hu k₀) v (mem_iInter.1 hv k₀)
      have h3 : K k₀ ≤ M := Finset.single_le_sum (fun k _ ↦ (hK k).1) (Finset.mem_univ k₀)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  have hzy := hbound z hz y hy; rw [norm_sub_rev z y] at hzy
  exact abs_le.2 ⟨by linarith, hbound y hy z hz⟩

private lemma tendsto_gradient_of_contDiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) {x : EuclideanSpace ℝ (Fin n)}
    {u : ℕ → EuclideanSpace ℝ (Fin n)} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun j ↦ gradient f (u j)) atTop (𝓝 (gradient f x)) :=
  ((isCoordSubdiffStable_iff_tendsto_and_tendsto_gradient_of_contDiff (fun _ ↦ hf) hf).1
    (isCoordSubdiffStable_of_eq
      (fun y _ ↦ locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf.locallyLipschitz y)
      (fun _ ↦ rfl)) x (mem_univ x) u (fun _ ↦ mem_univ _) hu).2

/-- Active-branch gradients `{∇(g k)(x) | g_k(x) = minCoord hs g x}` lie in
`convexHull ℝ (innerLimitingSubdiff (minCoord hs g) x)` when all `g k` are `C¹`. -/
theorem active_gradient_subset_convexHull_innerLimitingSubdiff_minCoord (hs : 1 ≤ s)
    {g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ k : Fin s, ContDiff ℝ 1 (g k))
    (x : EuclideanSpace ℝ (Fin n)) :
    {v : EuclideanSpace ℝ (Fin n) | ∃ k : Fin s, g k x = minCoord hs g x ∧ v = gradient (g k) x} ⊆
      convexHull ℝ (innerLimitingSubdiff (fun y ↦ (minCoord hs g y : EReal)) x) := by
  rintro v ⟨k, hk_act, rfl⟩; let M : EuclideanSpace ℝ (Fin n) → ℝ := -minCoord hs g
  have hlip_f :=
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (locallyLipschitz_minCoord hs hg) x
  have hlip_M :=
    locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 (locallyLipschitz_minCoord hs hg).neg x
  have hfr : -gradient (g k) x ∈ innerFrechetSubdiff (fun y ↦ (M y : EReal)) x :=
    (mem_innerFrechetSubdiff_iff_exists_contDiff (f := fun y ↦ (M y : EReal))
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).2
      ⟨Set.univ, fun y ↦ -g k y, univ_mem, (hg k).neg, by simp [M, hk_act],
        hasGradientAt_iff_hasFDerivAt.2 (by
          rw [map_neg]
          exact (hasGradientAt_iff_hasFDerivAt.1
            ((hg k).differentiable one_ne_zero x).hasGradientAt).neg),
        fun y _ ↦ EReal.coe_le_coe_iff.2 (neg_le_neg (minCoord_le hs g y k))⟩
  have hcl_M : -gradient (g k) x ∈ clarkeGradSubdiff M x := by
    rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip_M]
    exact subset_convexHull ℝ _ (innerFrechetSubdiff_subset_innerLimitingSubdiff _ x hfr)
  rwa [show M = -minCoord hs g from rfl, clarkeGradSubdiff_neg, Set.mem_neg, neg_neg,
    clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip_f] at hcl_M

/-- Exact Clarke/convexified subdifferential formula for finite minimums of `C¹` functions:
`convexHull ℝ (∂(minCoord hs g)(x)) = convexHull ℝ {∇(g k)(x) | g_k(x) = minCoord hs g x}`. -/
theorem convexHull_innerLimitingSubdiff_minCoord_eq (hs : 1 ≤ s)
    {g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ k : Fin s, ContDiff ℝ 1 (g k))
    (x : EuclideanSpace ℝ (Fin n)) :
    convexHull ℝ (innerLimitingSubdiff (fun y ↦ (minCoord hs g y : EReal)) x) =
      convexHull ℝ {v : EuclideanSpace ℝ (Fin n) |
        ∃ k : Fin s, g k x = minCoord hs g x ∧ v = gradient (g k) x} := by
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min (active_gradient_subset_convexHull_innerLimitingSubdiff_minCoord hs hg x)
      (convex_convexHull ℝ _))
  intro d hd; rw [mem_innerLimitingSubdiff_iff_exists_seq] at hd
  rcases hd with ⟨_, _, u, dSeq, hd_fr, hu_lim, _, hd_lim⟩
  choose kSeq hkSeq using fun j ↦ exists_eq_minCoord hs g (u j)
  have hd_eq : ∀ j, dSeq j = gradient (g (kSeq j)) (u j) := fun j ↦ by
    have hfr_gk : dSeq j ∈ innerFrechetSubdiff (fun y ↦ (g (kSeq j) y : EReal)) (u j) := by
      rw [mem_innerFrechetSubdiff_iff_exists_pos]
      refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ := (mem_innerFrechetSubdiff_iff_exists_pos.1 (hd_fr j)).2.2 ε hε
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      have hb := hball y hy; simp only [EReal.toReal_coe, ← hkSeq j] at hb ⊢
      exact hb.trans (EReal.coe_le_coe_iff.2 (minCoord_le hs g y (kSeq j)))
    have hlim_gk := innerFrechetSubdiff_subset_innerLimitingSubdiff _ (u j) hfr_gk
    rwa [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt
      (hg (kSeq j)).contDiffAt, mem_singleton_iff] at hlim_gk
  have hex_k₀ : ∃ k₀ : Fin s, ∃ᶠ j in atTop, kSeq j = k₀ := by
    by_contra hnone; push Not at hnone
    obtain ⟨j, hj⟩ := ((Filter.eventually_all_finset Finset.univ).2 fun k _ ↦ hnone k).exists
    exact hj (kSeq j) (Finset.mem_univ _) rfl
  obtain ⟨k₀, hk₀_freq⟩ := hex_k₀
  obtain ⟨φ, hφ, hk_φ⟩ := extraction_of_frequently_atTop hk₀_freq
  have hk₀_act : g k₀ x = minCoord hs g x :=
    tendsto_nhds_unique (((hg k₀).continuous.tendsto x).comp (hu_lim.comp hφ.tendsto_atTop))
      ((((locallyLipschitz_minCoord hs hg).continuous.tendsto x).comp
        (hu_lim.comp hφ.tendsto_atTop)).congr fun l ↦ by
          dsimp only [Function.comp_apply]; rw [← hk_φ l, hkSeq (φ l)])
  have hd_k₀ : d = gradient (g k₀) x :=
    tendsto_nhds_unique (hd_lim.comp hφ.tendsto_atTop)
      ((tendsto_gradient_of_contDiff (hg k₀) (hu_lim.comp hφ.tendsto_atTop)).congr fun l ↦ by
        dsimp only [Function.comp_apply]; rw [← hk_φ l, ← hd_eq (φ l)])
  exact subset_convexHull ℝ _ ⟨k₀, hk₀_act, hd_k₀⟩

/-- Coordinate subdifferential stability (`IsCoordSubdiffStable`) of `logSumExpMin g (θSeq ν)`
toward `minCoord hs g` as `θSeq → ∞` when `1 ≤ s` and each `g k` is `C¹`. -/
theorem isCoordSubdiffStable_logSumExpMin (hs : 1 ≤ s)
    {g : Fin s → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ k : Fin s, ContDiff ℝ 1 (g k))
    {θSeq : ℕ → ℝ} (hθ_pos : ∀ ν, 0 < θSeq ν) (hθ : Tendsto θSeq atTop atTop)
    (XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))) (X : Set (EuclideanSpace ℝ (Fin n))) :
    IsCoordSubdiffStable XSeq X (fun ν ↦ logSumExpMin g (θSeq ν)) (minCoord hs g) := by
  rw [isCoordSubdiffStable_iff]; intro x _ xSeq _ hx_lim vSeq hv
  have hv_eq : ∀ ν, vSeq ν =
      ∑ k : Fin s, logSumExpWeight g (θSeq ν) k (xSeq ν) • gradient (g k) (xSeq ν) := fun ν ↦ by
    have hm := hv ν
    rw [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt
      (contDiff_logSumExpMin hs hg (θSeq ν)).contDiffAt, mem_singleton_iff] at hm
    exact hm.trans (gradient_logSumExpMin hs
      (fun k ↦ (hg k).differentiable one_ne_zero (xSeq ν)) (hθ_pos ν).ne')
  have hval : Tendsto (fun ν ↦ logSumExpMin g (θSeq ν) (xSeq ν)) atTop (𝓝 (minCoord hs g x)) := by
    have herr : Tendsto (fun ν ↦ minCoord hs g (xSeq ν) - logSumExpMin g (θSeq ν) (xSeq ν))
        atTop (𝓝 0) := squeeze_zero (fun ν ↦ (logSumExpMin_error_bounds hs g (hθ_pos ν) (xSeq ν)).1)
      (fun ν ↦ (logSumExpMin_error_bounds hs g (hθ_pos ν) (xSeq ν)).2)
      (by simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := Real.log (s : ℝ))).mul (tendsto_inv_atTop_zero.comp hθ))
    simpa using (((locallyLipschitz_minCoord hs hg).continuous.tendsto x).comp hx_lim).sub herr
  have hgrad_lim : ∀ k : Fin s, Tendsto (fun ν ↦ gradient (g k) (xSeq ν)) atTop
      (𝓝 (gradient (g k) x)) := fun k ↦ tendsto_gradient_of_contDiff (hg k) hx_lim
  choose R hR using fun k : Fin s ↦
    (Metric.isBounded_range_of_tendsto _ (hgrad_lim k)).subset_closedBall
      (0 : EuclideanSpace ℝ (Fin n))
  have hbdd : Bornology.IsBounded (Set.range vSeq) := by
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n)))
      (r := ∑ k : Fin s, max (R k) 0)).subset ?_
    rintro _ ⟨ν, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right, hv_eq ν]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    obtain ⟨hw_pos, hw_le⟩ := (logSumExpWeight_pos_and_sum_eq_one hs g (θSeq ν) (xSeq ν)).1 k
    rw [norm_smul, Real.norm_of_nonneg hw_pos.le]
    have hgk : ‖gradient (g k) (xSeq ν)‖ ≤ max (R k) 0 :=
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR k ⟨ν, rfl⟩ :
        ‖gradient (g k) (xSeq ν)‖ ≤ R k).trans (le_max_left _ _)
    exact (mul_le_mul hw_le hgk (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  refine ⟨hval, hbdd, fun φ vBar hφ hv_lim ↦ ?_⟩
  let μSeq : ℕ → Fin s → ℝ := fun l k ↦ logSumExpWeight g (θSeq (φ l)) k (xSeq (φ l))
  have hμ_inact : ∀ k : Fin s, g k x ≠ minCoord hs g x →
      Tendsto (fun l ↦ μSeq l k) atTop (𝓝 0) := fun k hne ↦ by
    have hgt : minCoord hs g x < g k x := lt_of_le_of_ne (minCoord_le hs g x k) hne.symm
    let δ : ℝ := (g k x - minCoord hs g x) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
    have hdiff_lim : Tendsto (fun l ↦ minCoord hs g (xSeq (φ l)) - g k (xSeq (φ l))) atTop
        (𝓝 (minCoord hs g x - g k x)) :=
      (((locallyLipschitz_minCoord hs hg).continuous.tendsto x).comp
        (hx_lim.comp hφ.tendsto_atTop)).sub
        (((hg k).continuous.tendsto x).comp (hx_lim.comp hφ.tendsto_atTop))
    have hatBot : Tendsto (fun l ↦ -δ * θSeq (φ l)) atTop atBot :=
      tendsto_atTop_atBot.2 fun B ↦ eventually_atTop.1
        (((hθ.comp hφ.tendsto_atTop).eventually_ge_atTop ((-B) / δ)).mono fun l hl ↦ by
          dsimp only [Function.comp_apply] at hl
          have hm := (div_le_iff₀ hδ).1 hl; linarith)
    refine squeeze_zero' (Eventually.of_forall fun l ↦
      ((logSumExpWeight_pos_and_sum_eq_one hs g (θSeq (φ l)) (xSeq (φ l))).1 k).1.le) ?_
      (Real.tendsto_exp_atBot.comp hatBot)
    filter_upwards [hdiff_lim.eventually (Iio_mem_nhds (show minCoord hs g x - g k x < -δ by
      dsimp [δ]; linarith))] with l hl
    dsimp only [μSeq]; rw [logSumExpWeight_eq_shifted hs]
    obtain ⟨j₀, hj₀⟩ := exists_eq_minCoord hs g (xSeq (φ l))
    have hden_ge : 1 ≤ ∑ j : Fin s,
        Real.exp (θSeq (φ l) * (minCoord hs g (xSeq (φ l)) - g j (xSeq (φ l)))) := by
      have hj₀_eq : Real.exp (θSeq (φ l) * (minCoord hs g (xSeq (φ l)) - g j₀ (xSeq (φ l)))) = 1 :=
        by rw [hj₀, sub_self, mul_zero, Real.exp_zero]
      exact hj₀_eq ▸ Finset.single_le_sum
        (f := fun j ↦ Real.exp (θSeq (φ l) * (minCoord hs g (xSeq (φ l)) - g j (xSeq (φ l)))))
        (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
    refine (div_le_self (Real.exp_pos _).le hden_ge).trans (Real.exp_le_exp.2 ?_)
    have hlt_l : minCoord hs g (xSeq (φ l)) - g k (xSeq (φ l)) < -δ := hl
    nlinarith [hθ_pos (φ l)]
  obtain ⟨μInf, hμInf_K, ψ, hψ, hμ_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin s ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
      (x := μSeq) fun l k _ ↦ by
        obtain ⟨hp, hle⟩ := (logSumExpWeight_pos_and_sum_eq_one hs g (θSeq (φ l)) (xSeq (φ l))).1 k
        exact ⟨hp.le, hle⟩
  have hμ_coord : ∀ k : Fin s, Tendsto (fun j ↦ μSeq (ψ j) k) atTop (𝓝 (μInf k)) :=
    tendsto_pi_nhds.1 hμ_lim
  have hμInf_sum : ∑ k : Fin s, μInf k = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun k _ ↦ hμ_coord k)
      (tendsto_const_nhds.congr fun j ↦
        ((logSumExpWeight_pos_and_sum_eq_one hs g (θSeq (φ (ψ j))) (xSeq (φ (ψ j)))).2).symm)
  have hμInf_zero : ∀ k : Fin s, g k x ≠ minCoord hs g x → μInf k = 0 := fun k hne ↦
    tendsto_nhds_unique (hμ_coord k) ((hμ_inact k hne).comp hψ.tendsto_atTop)
  have hvBar_eq : vBar = ∑ k : Fin s, μInf k • gradient (g k) x :=
    tendsto_nhds_unique (hv_lim.comp hψ.tendsto_atTop)
      ((tendsto_finsetSum Finset.univ fun k _ ↦
        (hμ_coord k).smul ((hgrad_lim k).comp (hφ.comp hψ).tendsto_atTop)).congr
          fun j ↦ (hv_eq (φ (ψ j))).symm)
  classical
  let act : Finset (Fin s) := Finset.univ.filter fun k ↦ g k x = minCoord hs g x
  have hsum_act : ∑ k ∈ act, μInf k = 1 := by
    rw [← hμInf_sum]
    exact Finset.sum_subset (Finset.subset_univ act) fun k _ hk ↦
      hμInf_zero k (by simpa [act] using hk)
  rw [hvBar_eq, ← Finset.sum_subset (Finset.subset_univ act) fun k _ hk ↦ by
    rw [hμInf_zero k (by simpa [act] using hk), zero_smul]]
  exact (convex_convexHull ℝ _).sum_mem (fun k _ ↦ (hμInf_K k (mem_univ k)).1) hsum_act fun k hk ↦
    active_gradient_subset_convexHull_innerLimitingSubdiff_minCoord hs hg x
      ⟨k, (Finset.mem_filter.1 hk).2, rfl⟩

/-- Vector inner mapping `F(x)_i = min_{k ∈ Fin (s i)} g_{ik}(x)` for `1 ≤ s_i`. -/
def minInnerMap {s : Fin m → ℕ} (hs : ∀ i, 1 ≤ s i)
    (g : (i : Fin m) → Fin (s i) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ minCoord (hs i) (g i) x

/-- Definitional unfolding of `minInnerMap`. -/
theorem minInnerMap_def {s : Fin m → ℕ} (hs : ∀ i, 1 ≤ s i)
    (g : (i : Fin m) → Fin (s i) → EuclideanSpace ℝ (Fin n) → ℝ) :
    minInnerMap hs g = fun x ↦ WithLp.toLp 2 fun i ↦ minCoord (hs i) (g i) x := by
  unfold minInnerMap; rfl

@[simp, grind =] theorem minInnerMap_ofLp {s : Fin m → ℕ} (hs : ∀ i, 1 ≤ s i)
    (g : (i : Fin m) → Fin (s i) → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (minInnerMap hs g x).ofLp i = minCoord (hs i) (g i) x := by
  unfold minInnerMap; rfl

/-- Vector smoothed inner mapping `F^ν(x)_i = logSumExpMin (g i) θ x`. -/
def logSumExpInnerMap {s : Fin m → ℕ}
    (g : (i : Fin m) → Fin (s i) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ logSumExpMin (g i) θ x

/-- Definitional unfolding of `logSumExpInnerMap`. -/
theorem logSumExpInnerMap_def {s : Fin m → ℕ}
    (g : (i : Fin m) → Fin (s i) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ) :
    logSumExpInnerMap g θ = fun x ↦ WithLp.toLp 2 fun i ↦ logSumExpMin (g i) θ x := by
  unfold logSumExpInnerMap; rfl

@[simp, grind =] theorem logSumExpInnerMap_ofLp {s : Fin m → ℕ}
    (g : (i : Fin m) → Fin (s i) → EuclideanSpace ℝ (Fin n) → ℝ) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (logSumExpInnerMap g θ x).ofLp i = logSumExpMin (g i) θ x := by
  unfold logSumExpInnerMap; rfl

private lemma locallyLipschitz_of_coord {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ i : Fin m, LocallyLipschitz (fun x ↦ (F x).ofLp i)) : LocallyLipschitz F := by
  intro x; choose K U hU using fun i ↦ hf i x
  refine ⟨∑ i : Fin m, K i, ⋂ i : Fin m, U i, Filter.iInter_mem.2 fun i ↦ (hU i).1,
    lipschitzOnWith_iff_dist_le_mul.2 fun y hy z hz ↦ ?_⟩
  simp only [dist_eq_norm, NNReal.coe_sum]
  have heq : F y - F z = ∑ i : Fin m, ((F y).ofLp i - (F z).ofLp i) • EuclideanSpace.single i 1 :=
    PiLp.ext fun i ↦ by simp [Pi.single_apply]
  have hsum : ‖F y - F z‖ ≤ ∑ i : Fin m, |(F y).ofLp i - (F z).ofLp i| := by
    rw [heq]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, show ‖(EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin m))‖ = 1 by simp, mul_one]
  refine hsum.trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.sum_mul _ _ _).symm)
  have hi :=
    (lipschitzOnWith_iff_dist_le_mul.1 (hU i).2) y (mem_iInter.1 hy i) z (mem_iInter.1 hz i)
  rwa [Real.dist_eq, dist_eq_norm] at hi

/-- Weak consistency (`IsWeaklyConsistentApprox`) of log-sum-exp min-function smoothing combined
with convex outer constraint approximations `X ⊆ XSeq ν`, `TendstoPK XSeq X`, and monotone
lower-approximating outer functions `hSeq ν ≤ h` with `TendstoGamma hSeq h`. -/
theorem minFcn_isWeaklyConsistentApprox {s : Fin m → ℕ} (hs : ∀ i, 1 ≤ s i)
    {g : (i : Fin m) → Fin (s i) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i k, ContDiff ℝ 1 (g i k))
    {θSeq : ℕ → ℝ} (hθ_pos : ∀ ν, 0 < θSeq ν) (hθ : Tendsto θSeq atTop atTop)
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_ne : X.Nonempty) (hXSeq_cl : ∀ ν, IsClosed (XSeq ν))
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hXSub : ∀ ν, X ⊆ XSeq ν) (hX : TopologicalSpace.TendstoPK XSeq X)
    {hSeq : ℕ → EuclideanSpace ℝ (Fin m) → EReal} {h : EuclideanSpace ℝ (Fin m) → EReal}
    (hhSeq : ∀ ν, InGamma0 (hSeq ν)) (hh : InGamma0 h)
    (hh_gamma : TauCeti.TendstoGamma hSeq h)
    (hMono : ∀ ν (z z' : EuclideanSpace ℝ (Fin m)),
      (∀ i, z.ofLp i ≤ z'.ofLp i) → hSeq ν z ≤ hSeq ν z')
    (hhLe : ∀ ν z, hSeq ν z ≤ h z) :
    IsWeaklyConsistentApprox
      (fun ν ↦ compositeObj (XSeq ν) (hSeq ν) (logSumExpInnerMap g (θSeq ν)))
      (fun ν ↦ compositeOptMap (XSeq ν) (hSeq ν) (logSumExpInnerMap g (θSeq ν)))
      (compositeObj X h (minInnerMap hs g))
      (compositeOptMap X h (minInnerMap hs g)) := by
  have hpSeq : ∀ ν, IsCompositeProblem (XSeq ν) (hSeq ν) (logSumExpInnerMap g (θSeq ν)) :=
    fun ν ↦ ⟨hX_ne.mono (hXSub ν), hXSeq_cl ν, hhSeq ν, locallyLipschitz_of_coord fun i ↦ by
      simp only [logSumExpInnerMap_ofLp]
      exact (contDiff_logSumExpMin (hs i) (hg i) (θSeq ν)).locallyLipschitz⟩
  have hp : IsCompositeProblem X h (minInnerMap hs g) :=
    ⟨hX_ne, hX.isClosed, hh, locallyLipschitz_of_coord fun i ↦ by
      simp only [minInnerMap_ofLp]; exact locallyLipschitz_minCoord (hs i) (hg i)⟩
  refine isWeaklyConsistentApprox_of_mono hpSeq hp hh_gamma hX hXSeq_conv hX_conv
    (fun i ↦ ?_) hMono hhLe hXSub fun ν x _ i ↦ ?_
  · simp only [logSumExpInnerMap_ofLp, minInnerMap_ofLp]
    exact isCoordSubdiffStable_logSumExpMin (hs i) (hg i) hθ_pos hθ XSeq X
  · simp only [logSumExpInnerMap_ofLp, minInnerMap_ofLp]
    linarith [(logSumExpMin_error_bounds (hs i) (g i) (hθ_pos ν) x).1]

end MinFunctions

/-! ### Quadratic Exterior Penalty Methods -/

section PenaltyMethods
variable {n m : ℕ}

/-- Inequality-constraint nonpositive tail cone `{z ∈ ℝ^m | ∀ i ≠ 0, z_i ≤ 0}` for `1 ≤ m`. -/
def penFeasibleCone (hm : 1 ≤ m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i : Fin m, i ≠ ⟨0, hm⟩ → z.ofLp i ≤ 0}

/-- Definitional unfolding of `penFeasibleCone`. -/
theorem penFeasibleCone_def (hm : 1 ≤ m) :
    penFeasibleCone hm = {z | ∀ i : Fin m, i ≠ ⟨0, hm⟩ → z.ofLp i ≤ 0} := by
  unfold penFeasibleCone; rfl

@[simp, grind =] theorem mem_penFeasibleCone_iff {hm : 1 ≤ m} {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ penFeasibleCone hm ↔ ∀ i : Fin m, i ≠ ⟨0, hm⟩ → z.ofLp i ≤ 0 := by
  unfold penFeasibleCone; rfl

/-- Exact inequality-constrained outer potential `h(z) = z_0 + δ_{ℝ × (-∞, 0]^{m-1}}(z)`. -/
def penTargetOuter (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) : EReal :=
  (z.ofLp ⟨0, hm⟩ : EReal) + charIndicator (penFeasibleCone hm) z

/-- Definitional unfolding of `penTargetOuter`. -/
theorem penTargetOuter_def (hm : 1 ≤ m) :
    penTargetOuter hm =
      fun z ↦ (z.ofLp ⟨0, hm⟩ : EReal) + charIndicator (penFeasibleCone hm) z := by
  unfold penTargetOuter; rfl

@[simp, grind =] theorem penTargetOuter_apply (hm : 1 ≤ m) (z : EuclideanSpace ℝ (Fin m)) :
    penTargetOuter hm z = (z.ofLp ⟨0, hm⟩ : EReal) + charIndicator (penFeasibleCone hm) z := by
  unfold penTargetOuter; rfl

/-- Quadratic exterior penalty outer potential
`h^ν(z) = z_0 + θ * ∑_{i ≠ 0} (max 0 z_i)^2` (`0 ≤ θ`). -/
def penApproxOuter (hm : 1 ≤ m) (θ : ℝ) (z : EuclideanSpace ℝ (Fin m)) : ℝ :=
  z.ofLp ⟨0, hm⟩ + θ * ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, max 0 (z.ofLp i) ^ 2

/-- Definitional unfolding of `penApproxOuter`. -/
theorem penApproxOuter_def (hm : 1 ≤ m) (θ : ℝ) :
    penApproxOuter hm θ = fun z ↦
      z.ofLp ⟨0, hm⟩ + θ * ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, max 0 (z.ofLp i) ^ 2 := by
  unfold penApproxOuter; rfl

@[simp, grind =] theorem penApproxOuter_apply (hm : 1 ≤ m) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin m)) :
    penApproxOuter hm θ z =
      z.ofLp ⟨0, hm⟩ + θ * ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, max 0 (z.ofLp i) ^ 2 := by
  unfold penApproxOuter; rfl

private lemma continuous_sum_pen {α : Type*} [TopologicalSpace α] (s : Finset (Fin m))
    {f : Fin m → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  revert hf
  exact s.induction_on (fun _ ↦ continuous_const) fun i t hit ih hf ↦ by
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `penTargetOuter hm` belongs to `InGamma0`. -/
theorem inGamma0_penTargetOuter (hm : 1 ≤ m) : InGamma0 (penTargetOuter hm) := by
  rw [penTargetOuter_def]
  refine inGamma0_coe_add_charIndicator (z₀ := (0 : EuclideanSpace ℝ (Fin m)))
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm⟩)
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩
    (by simp) ?_ fun z₁ hz₁ z₂ hz₂ a b ha hb _ ↦ ?_
  · have hcone : penFeasibleCone hm = ⋂ i ∈ Finset.univ.erase ⟨0, hm⟩, {z | z.ofLp i ≤ 0} := by
      ext z; simp
    rw [hcone]; exact isClosed_biInter fun i _ ↦
      isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i) continuous_const
  · simp only [mem_penFeasibleCone_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
    exact fun i hi ↦ add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hz₁ i hi))
      (mul_nonpos_of_nonneg_of_nonpos hb (hz₂ i hi))

/-- For `θ ≥ 0`, `penApproxOuter hm θ` coerces to a proper lower semicontinuous convex functional
in `InGamma0`. -/
theorem inGamma0_penApproxOuter (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    InGamma0 (fun z ↦ (penApproxOuter hm θ z : EReal)) := by
  have hcont : Continuous (penApproxOuter hm θ) := by
    rw [penApproxOuter_def]
    exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm⟩).add (continuous_const.mul
      (continuous_sum_pen _ fun i _ ↦
        (continuous_const.max (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i)).pow 2))
  have hconv : ConvexOn ℝ Set.univ (penApproxOuter hm θ) := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
    simp only [penApproxOuter_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hterm : ∀ i ∈ Finset.univ.erase (⟨0, hm⟩ : Fin m),
        max 0 (a * z₁.ofLp i + b * z₂.ofLp i) ^ 2 ≤
          a * max 0 (z₁.ofLp i) ^ 2 + b * max 0 (z₂.ofLp i) ^ 2 := fun i _ ↦ by
      let u := max 0 (z₁.ofLp i); let v := max 0 (z₂.ofLp i)
      have hmax : max 0 (a * z₁.ofLp i + b * z₂.ofLp i) ≤ a * u + b * v :=
        max_le (add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _)))
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb))
      have hsq2 : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
        have hid : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 =
            a * b * (u - v) ^ 2 + (1 - (a + b)) * (a * u ^ 2 + b * v ^ 2) := by ring
        rw [hab, sub_self, zero_mul, add_zero] at hid
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
      exact (pow_le_pow_left₀ (le_max_left 0 _) hmax 2).trans hsq2
    have hsum := Finset.sum_le_sum hterm
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith [mul_le_mul_of_nonneg_left hsum hθ]
  simpa using inGamma0_coe_add_charIndicator hcont hconv
    (mem_univ (0 : EuclideanSpace ℝ (Fin m))) isClosed_univ convex_univ

/-- Coordinatewise monotonicity `z ≤ z' → penApproxOuter hm θ z ≤ penApproxOuter hm θ z'` when
`θ ≥ 0`. -/
theorem penApproxOuter_mono (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ)
    {z z' : EuclideanSpace ℝ (Fin m)} (hzz' : ∀ i, z.ofLp i ≤ z'.ofLp i) :
    penApproxOuter hm θ z ≤ penApproxOuter hm θ z' := by
  simp only [penApproxOuter_apply]
  refine add_le_add (hzz' ⟨0, hm⟩) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hθ)
  exact pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 (hzz' i)) 2

/-- Global lower bound `(penApproxOuter hm θ z : EReal) ≤ penTargetOuter hm z` for all `θ : ℝ`. -/
theorem penApproxOuter_le_penTargetOuter (hm : 1 ≤ m) (θ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    (penApproxOuter hm θ z : EReal) ≤ penTargetOuter hm z := by
  by_cases hz : z ∈ penFeasibleCone hm
  · rw [penTargetOuter_apply, charIndicator_of_mem hz, add_zero, penApproxOuter_apply,
      Finset.sum_eq_zero fun i hi ↦ by
        rw [max_eq_left (hz i (Finset.mem_erase.1 hi).1), sq, mul_zero],
      mul_zero, add_zero]
  · rw [penTargetOuter_apply, charIndicator_of_notMem hz,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- Epi-convergence (`TauCeti.TendstoGamma`) of `penApproxOuter hm (θSeq ν)` to
`penTargetOuter hm` when `θSeq ν ≥ 0` and `θSeq → ∞`. -/
theorem tendstoGamma_penApproxOuter (hm : 1 ≤ m) {θSeq : ℕ → ℝ}
    (hθ_nn : ∀ ν, 0 ≤ θSeq ν) (hθ : Tendsto θSeq atTop atTop) :
    TauCeti.TendstoGamma (fun ν z ↦ (penApproxOuter hm (θSeq ν) z : EReal))
      (penTargetOuter hm) where
  le_liminf z zSeq hz := by
    by_cases hz_feas : z ∈ penFeasibleCone hm
    · rw [penTargetOuter_apply, charIndicator_of_mem hz_feas, add_zero]
      have hz0 : Tendsto (fun ν ↦ (((zSeq ν).ofLp ⟨0, hm⟩ : ℝ) : EReal)) atTop
          (𝓝 (z.ofLp ⟨0, hm⟩ : EReal)) :=
        EReal.tendsto_coe.2
          ((((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm⟩).tendsto z).comp hz).congr
            fun _ ↦ rfl)
      exact hz0.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun ν ↦
        EReal.coe_le_coe_iff.2 (by
          rw [penApproxOuter_apply]
          exact le_add_of_nonneg_right
            (mul_nonneg (hθ_nn ν) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))))
    · obtain ⟨iStar, hiStar, hpos⟩ : ∃ i ∈ Finset.univ.erase ⟨0, hm⟩, 0 < z.ofLp i := by
        rw [mem_penFeasibleCone_iff] at hz_feas; push Not at hz_feas
        obtain ⟨i, hi, hgt⟩ := hz_feas
        exact ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩, hgt⟩
      have hz_i := ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) iStar).tendsto z).comp hz
      have hz_0 := ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) ⟨0, hm⟩).tendsto z).comp hz
      let c : ℝ := z.ofLp iStar / 2; have hc : 0 < c := half_pos hpos
      have h_atTop : Tendsto (fun ν ↦ penApproxOuter hm (θSeq ν) (zSeq ν)) atTop atTop := by
        rw [tendsto_atTop_atTop]; intro K
        obtain ⟨N, hN⟩ := eventually_atTop.1
          ((hz_i.eventually (Ici_mem_nhds (half_lt_self hpos))).and
            ((hz_0.eventually (Ici_mem_nhds (sub_one_lt (z.ofLp ⟨0, hm⟩)))).and
              (hθ.eventually_ge_atTop ((K - (z.ofLp ⟨0, hm⟩ - 1)) / c ^ 2))))
        refine ⟨N, fun ν hν ↦ ?_⟩
        obtain ⟨hi_ge, h0_ge, hθ_ge⟩ := hN ν hν
        dsimp only [Function.comp_apply, mem_Ici] at hi_ge h0_ge
        have hsingle : c ^ 2 ≤ ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, max 0 ((zSeq ν).ofLp i) ^ 2 := by
          have hc_le : c ≤ max 0 ((zSeq ν).ofLp iStar) := hi_ge.trans (le_max_right 0 _)
          exact (pow_le_pow_left₀ hc.le hc_le 2).trans
            (Finset.single_le_sum (fun i _ ↦ sq_nonneg (max 0 ((zSeq ν).ofLp i))) hiStar)
        have hprod := (div_le_iff₀ (sq_pos_of_pos hc)).1 hθ_ge
        rw [penApproxOuter_apply]
        nlinarith [hθ_nn ν]
      rw [penTargetOuter_apply, charIndicator_of_notMem hz_feas,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top.trans_eq (EReal.tendsto_coe_atTop.comp h_atTop).liminf_eq.symm
  exists_tendsto_limsup_le z := ⟨fun _ ↦ z, tendsto_const_nhds,
    (limsup_le_limsup (Eventually.of_forall fun ν ↦
      penApproxOuter_le_penTargetOuter hm (θSeq ν) z)).trans_eq (limsup_const _)⟩

/-- Full consistency (`IsConsistentApprox`) of quadratic penalty approximations with fixed `X` and
`F` when `θSeq ν ≥ 0` and `θSeq → ∞`. -/
theorem pen_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hm : 1 ≤ m) {θSeq : ℕ → ℝ} (hθ_nn : ∀ ν, 0 ≤ θSeq ν) (hθ : Tendsto θSeq atTop atTop)
    (hp : IsCompositeProblem X (penTargetOuter hm) F) :
    IsConsistentApprox
      (fun ν ↦ compositeObj X (fun z ↦ (penApproxOuter hm (θSeq ν) z : EReal)) F)
      (fun ν ↦ compositeOptMap X (fun z ↦ (penApproxOuter hm (θSeq ν) z : EReal)) F)
      (compositeObj X (penTargetOuter hm) F)
      (compositeOptMap X (penTargetOuter hm) F) :=
  isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
    (fun ν ↦ ⟨hp.nonempty, hp.isClosed, inGamma0_penApproxOuter hm (hθ_nn ν), hp.locallyLipschitz⟩)
    hp (tendstoGamma_penApproxOuter hm hθ_nn hθ) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (.mono (fun ν _ _ hle ↦ EReal.coe_le_coe_iff.2 (penApproxOuter_mono hm (hθ_nn ν) hle))
      (fun ν z ↦ penApproxOuter_le_penTargetOuter hm (θSeq ν) z)
      (fun _ ↦ Subset.rfl) (fun _ _ _ _ ↦ le_rfl))

/-- Weak consistency (`IsWeaklyConsistentApprox`) of quadratic penalty approximations combined with
convex outer constraint approximations `X ⊆ XSeq ν`, `TendstoPK XSeq X`, and coordinatewise
lower-approximating `FSeq ν ≤ F` on `X`. -/
theorem pen_isWeaklyConsistentApprox {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {FSeq : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hm : 1 ≤ m) {θSeq : ℕ → ℝ} (hθ_nn : ∀ ν, 0 ≤ θSeq ν) (hθ : Tendsto θSeq atTop atTop)
    (hXSeq_cl : ∀ ν, IsClosed (XSeq ν)) (hFSeq_lip : ∀ ν, LocallyLipschitz (FSeq ν))
    (hp : IsCompositeProblem X (penTargetOuter hm) F)
    (hX : TopologicalSpace.TendstoPK XSeq X)
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hXSub : ∀ ν, X ⊆ XSeq ν)
    (hF : ∀ i : Fin m, IsCoordSubdiffStable XSeq X
      (fun ν y ↦ (FSeq ν y).ofLp i) (fun y ↦ (F y).ofLp i))
    (hFLe : ∀ ν, ∀ x ∈ X, ∀ i, (FSeq ν x).ofLp i ≤ (F x).ofLp i) :
    IsWeaklyConsistentApprox
      (fun ν ↦ compositeObj (XSeq ν) (fun z ↦ (penApproxOuter hm (θSeq ν) z : EReal)) (FSeq ν))
      (fun ν ↦ compositeOptMap (XSeq ν) (fun z ↦ (penApproxOuter hm (θSeq ν) z : EReal)) (FSeq ν))
      (compositeObj X (penTargetOuter hm) F)
      (compositeOptMap X (penTargetOuter hm) F) :=
  isWeaklyConsistentApprox_of_mono
    (fun ν ↦ ⟨hp.nonempty.mono (hXSub ν), hXSeq_cl ν, inGamma0_penApproxOuter hm (hθ_nn ν),
      hFSeq_lip ν⟩)
    hp (tendstoGamma_penApproxOuter hm hθ_nn hθ) hX hXSeq_conv hX_conv hF
    (fun ν _ _ hle ↦ EReal.coe_le_coe_iff.2 (penApproxOuter_mono hm (hθ_nn ν) hle))
    (fun ν z ↦ penApproxOuter_le_penTargetOuter hm (θSeq ν) z) hXSub hFLe

/-- Joint weak consistency of quadratic exterior penalty relaxations combined with log-sum-exp
min-function smoothing and convex outer constraint approximations. -/
theorem pen_minFcn_isWeaklyConsistentApprox (hm : 1 ≤ m) {s : Fin m → ℕ} (hs : ∀ i, 1 ≤ s i)
    {g : (i : Fin m) → Fin (s i) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ i k, ContDiff ℝ 1 (g i k))
    {θPen θSmooth : ℕ → ℝ} (hθPen_nn : ∀ ν, 0 ≤ θPen ν) (hθPen : Tendsto θPen atTop atTop)
    (hθSmooth_pos : ∀ ν, 0 < θSmooth ν) (hθSmooth : Tendsto θSmooth atTop atTop)
    {XSeq : ℕ → Set (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX_ne : X.Nonempty) (hXSeq_cl : ∀ ν, IsClosed (XSeq ν))
    (hXSeq_conv : ∀ ν, Convex ℝ (XSeq ν)) (hX_conv : Convex ℝ X)
    (hXSub : ∀ ν, X ⊆ XSeq ν) (hX : TopologicalSpace.TendstoPK XSeq X) :
    IsWeaklyConsistentApprox
      (fun ν ↦ compositeObj (XSeq ν) (fun z ↦ (penApproxOuter hm (θPen ν) z : EReal))
        (logSumExpInnerMap g (θSmooth ν)))
      (fun ν ↦ compositeOptMap (XSeq ν) (fun z ↦ (penApproxOuter hm (θPen ν) z : EReal))
        (logSumExpInnerMap g (θSmooth ν)))
      (compositeObj X (penTargetOuter hm) (minInnerMap hs g))
      (compositeOptMap X (penTargetOuter hm) (minInnerMap hs g)) :=
  minFcn_isWeaklyConsistentApprox hs hg hθSmooth_pos hθSmooth hX_ne hXSeq_cl hXSeq_conv hX_conv
    hXSub hX (fun ν ↦ inGamma0_penApproxOuter hm (hθPen_nn ν)) (inGamma0_penTargetOuter hm)
    (tendstoGamma_penApproxOuter hm hθPen_nn hθPen)
    (fun ν _ _ hle ↦ EReal.coe_le_coe_iff.2 (penApproxOuter_mono hm (hθPen_nn ν) hle))
    (fun ν z ↦ penApproxOuter_le_penTargetOuter hm (θPen ν) z)

end PenaltyMethods

end Papers.arxiv_2201_05250
