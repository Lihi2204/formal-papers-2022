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

public import Papers.arxiv_2201_05250.OptimalityRegularity
public import Papers.arxiv_2201_05250.QuantitativeExamples
public import Papers.arxiv_2201_05250.SufficientConditionsRefinements

import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Composite Approximation Examples: Goal Smoothing, Stochastic, DRO, and Augmented Lagrangian

Formalizes the first four composite optimization examples in Section 3 of Johannes O. Royset,
*Consistent approximations in composite optimization* (`arXiv:2201.05250`, lines 432–506) under
standard Lean axioms: entropic-softplus goal optimization, stochastic linear expectation,
distributionally robust optimization on the probability simplex, and augmented Lagrangian equality
relaxations (min-function log-sum-exp smoothing and quadratic penalty methods continue in
`Papers.arxiv_2201_05250.ExamplesPart1b`).

## Main declarations

- Goal optimization: `contDiff_smoothGoalOuter`, `tendsto_smoothGoalOuter`,
  `tendstoGamma_smoothGoalOuter`, `goalOpt_isConsistentApprox`, `hasGradientAt_smoothGoalOuter`,
  `gradient_smoothGoalOuter`, `mem_innerLimitingSubdiff_goalOuter_iff`,
  `zero_mem_compositeOptMap_smoothGoalOuter_iff`, `zero_mem_compositeOptMap_goalOuter_iff`,
  `smoothGoalOpt_necessary_of_isLocalMin`, `goalOpt_necessary_of_isLocalMin`.
- Stochastic optimization: `stochOuter`, `inGamma0_stochOuter`, `innerLimitingSubdiff_stochOuter`,
  `tendstoGamma_stochOuter`, `stochOpt_isConsistentApprox`,
  `zero_mem_compositeOptMap_stochOuter_iff`, `stochOpt_necessary_of_isLocalMin`,
  `stochOpt_convexHull_of_mem_stdSimplex`.
- Distributionally robust optimization: `isCompact_of_isClosed_subset_stdSimplex`,
  `tendsto_droOuter`, `tendstoGamma_droOuter`, `dro_isConsistentApprox`.
- Augmented Lagrangian methods: `tendstoGamma_augLagApproxOuter`, `augLag_isConsistentApprox`.

## Source correspondence

Read against `Royset_consistency_approx_rev.tex`
(`arXiv:2201.05250`):
- Example 3.1 (, lines 432–456): `contDiff_smoothGoalOuter`,
  `tendsto_smoothGoalOuter`, `tendstoGamma_smoothGoalOuter`, `goalOpt_isConsistentApprox`,
  `hasGradientAt_smoothGoalOuter`, `gradient_smoothGoalOuter`,
  `mem_innerLimitingSubdiff_goalOuter_iff`, `zero_mem_compositeOptMap_smoothGoalOuter_iff`,
  `zero_mem_compositeOptMap_goalOuter_iff`, `smoothGoalOpt_necessary_of_isLocalMin`,
  `goalOpt_necessary_of_isLocalMin`.
- Example 3.2 (, lines 459–467): `stochOuter`, `inGamma0_stochOuter`,
  `innerLimitingSubdiff_stochOuter`, `tendstoGamma_stochOuter`, `stochOpt_isConsistentApprox`,
  `zero_mem_compositeOptMap_stochOuter_iff`, `stochOpt_necessary_of_isLocalMin`,
  `stochOpt_convexHull_of_mem_stdSimplex`.
- Example 3.3 (, lines 469–485): `isCompact_of_isClosed_subset_stdSimplex`,
  `tendsto_droOuter`, `tendstoGamma_droOuter`, `dro_isConsistentApprox`.
- Example 3.4 (, lines 490–506): `tendstoGamma_augLagApproxOuter`,
  `augLag_isConsistentApprox`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_05250

open Filter Set Topology VariationalAnalysis
open scoped NNReal Pointwise InnerProductSpace

/-! ### Shared Continuity and Epi-Convergence Helpers -/

section SharedHelpers

variable {n m : ℕ}

private lemma continuous_coord_apply (i : Fin m) :
    Continuous (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) :=
  PiLp.continuous_apply 2 _ i

private lemma tendstoGamma_coe_of_tendsto_cont {α : Type*} [TopologicalSpace α]
    {gSeq : ℕ → α → ℝ} {g : α → ℝ}
    (hcont : ∀ x (u : ℕ → α), Tendsto u atTop (𝓝 x) →
      Tendsto (fun ν ↦ gSeq ν (u ν)) atTop (𝓝 (g x))) :
    TauCeti.TendstoGamma (fun ν x ↦ (gSeq ν x : EReal)) (fun x ↦ (g x : EReal)) := by
  have h0 : TauCeti.TendstoGamma (fun _ (_ : α) ↦ (0 : EReal)) (fun _ ↦ 0) :=
    lowerSemicontinuous_const.tendstoGamma_const
  simpa only [zero_add] using h0.add_tendsto fun x u hu ↦ hcont x u hu

private lemma zero_mem_compositeOptMap_smooth_inner_iff
    {X : Set (EuclideanSpace ℝ (Fin n))} {h : EuclideanSpace ℝ (Fin m) → EReal}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hX : IsClosed X) (hf : ∀ i : Fin m, ContDiff ℝ 1 (fun x' ↦ (F x').ofLp i))
    {x : EuclideanSpace ℝ (Fin n)} {y z : EuclideanSpace ℝ (Fin m)} :
    0 ∈ compositeOptMap X h F (x, y, z) ↔
      z = F x ∧ y ∈ innerLimitingSubdiff h z ∧
      -∑ i : Fin m, y.ofLp i • gradient (fun x' ↦ (F x').ofLp i) x ∈
        innerLimitingNormalCone X x := by
  rw [zero_mem_compositeOptMap_iff]
  have hsub : ∀ i : Fin m,
      convexHull ℝ (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) x) =
        {gradient (fun x' ↦ (F x').ofLp i) x} := fun i ↦ by
    rw [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt (hf i).contDiffAt,
      convexHull_singleton]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← innerLimitingSubdiff_charIndicator_eq_of_isClosed hX]
  constructor
  · rintro ⟨a, b, ha, hb, hsum⟩
    have ha_eq : ∀ i, a i = gradient (fun x' ↦ (F x').ofLp i) x := fun i ↦ by
      have hi := ha i; rwa [hsub i, mem_singleton_iff] at hi
    have hb_eq : b = -∑ i : Fin m, y.ofLp i • gradient (fun x' ↦ (F x').ofLp i) x := by
      have hs : ∑ i : Fin m, y.ofLp i • a i =
          ∑ i : Fin m, y.ofLp i • gradient (fun x' ↦ (F x').ofLp i) x :=
        Finset.sum_congr rfl fun i _ ↦ by rw [ha_eq i]
      rw [hs] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    exact hb_eq ▸ hb
  · intro hb
    exact ⟨fun i ↦ gradient (fun x' ↦ (F x').ofLp i) x,
      -∑ i : Fin m, y.ofLp i • gradient (fun x' ↦ (F x').ofLp i) x,
      fun i ↦ by rw [hsub i]; rfl, hb, add_neg_cancel _⟩

end SharedHelpers

/-! ### Goal Optimization Smoothing and Optimality -/

section GoalOptimization

variable {n m : ℕ}

/-- Smoothness (`C^k` for every order `k`) of `smoothGoalOuter α τ θ`. -/
theorem contDiff_smoothGoalOuter (α τ : Fin m → ℝ) (θ : ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (smoothGoalOuter α τ θ) := by
  have hcoord : ∀ i : Fin m, ContDiff ℝ k (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp i) :=
    fun i ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff
  have hterm : ∀ i : Fin m, ContDiff ℝ k
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        α i * (θ⁻¹ * Real.log (1 + Real.exp (θ * (z.ofLp i - τ i))))) := fun i ↦ by
    refine contDiff_const.mul (contDiff_const.mul ?_)
    have hexp : ContDiff ℝ k
        (fun z : EuclideanSpace ℝ (Fin m) ↦ 1 + Real.exp (θ * (z.ofLp i - τ i))) :=
      contDiff_const.add ((contDiff_const.mul ((hcoord i).sub contDiff_const)).exp)
    exact hexp.log fun z ↦ by positivity
  rw [show smoothGoalOuter α τ θ = fun z ↦
      ∑ i : Fin m, α i * (θ⁻¹ * Real.log (1 + Real.exp (θ * (z.ofLp i - τ i)))) from
    funext (smoothGoalOuter_def α τ θ)]
  exact ContDiff.sum fun i _ ↦ hterm i

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  revert hf
  exact s.induction_on (fun _ ↦ continuous_const) fun i t hit ih hf ↦ by
    simp_rw [Finset.sum_insert hit]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuous convergence `smoothGoalOuter α τ (θSeq ν) (zSeq ν) → goalOuter α τ z` as
`θSeq → ∞` along `zSeq → z` when `α_i ≥ 0` and `θSeq ν > 0`. -/
theorem tendsto_smoothGoalOuter {α τ : Fin m → ℝ} {θSeq : ℕ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ_pos : ∀ ν, 0 < θSeq ν) (hθ : Tendsto θSeq atTop atTop)
    {z : EuclideanSpace ℝ (Fin m)} {zSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hz : Tendsto zSeq atTop (𝓝 z)) :
    Tendsto (fun ν ↦ smoothGoalOuter α τ (θSeq ν) (zSeq ν)) atTop (𝓝 (goalOuter α τ z)) := by
  have hgoal_cont : Continuous (goalOuter α τ) := by
    rw [show goalOuter α τ = fun w ↦ ∑ i : Fin m, α i * max 0 (w.ofLp i - τ i) from
      funext (goalOuter_def α τ)]
    exact continuous_finset_sum_real Finset.univ fun i _ ↦
      continuous_const.mul (continuous_const.max ((continuous_coord_apply i).sub continuous_const))
  have herr : Tendsto (fun ν ↦ smoothGoalOuter α τ (θSeq ν) (zSeq ν) - goalOuter α τ (zSeq ν))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun ν ↦ by simpa [Real.norm_eq_abs] using
        abs_smoothGoalOuter_sub_goalOuter_le hα (hθ_pos ν) (zSeq ν)) ?_
    simpa [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := Real.log 2 * ∑ i, α i)).mul (tendsto_inv_atTop_zero.comp hθ)
  simpa using herr.add ((hgoal_cont.tendsto z).comp hz)

/-- Epi-convergence (`TauCeti.TendstoGamma`) of `smoothGoalOuter α τ (θSeq ν)` to `goalOuter α τ`
as `θSeq → ∞`. -/
theorem tendstoGamma_smoothGoalOuter {α τ : Fin m → ℝ} {θSeq : ℕ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ_pos : ∀ ν, 0 < θSeq ν) (hθ : Tendsto θSeq atTop atTop) :
    TauCeti.TendstoGamma (fun ν z ↦ (smoothGoalOuter α τ (θSeq ν) z : EReal))
      (fun z ↦ (goalOuter α τ z : EReal)) :=
  tendstoGamma_coe_of_tendsto_cont fun _ _ hu ↦ tendsto_smoothGoalOuter hα hθ_pos hθ hu

/-- Full consistency (`IsConsistentApprox`) of entropic-softplus goal optimization approximations
as `θSeq → ∞` with fixed constraint set `X` and inner mapping `F`. -/
theorem goalOpt_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {α τ : Fin m → ℝ} {θSeq : ℕ → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hθ_pos : ∀ ν, 0 < θSeq ν) (hθ : Tendsto θSeq atTop atTop)
    (hp : IsCompositeProblem X (fun z ↦ (goalOuter α τ z : EReal)) F) :
    IsConsistentApprox
      (fun ν ↦ compositeObj X (fun z ↦ (smoothGoalOuter α τ (θSeq ν) z : EReal)) F)
      (fun ν ↦ compositeOptMap X (fun z ↦ (smoothGoalOuter α τ (θSeq ν) z : EReal)) F)
      (compositeObj X (fun z ↦ (goalOuter α τ z : EReal)) F)
      (compositeOptMap X (fun z ↦ (goalOuter α τ z : EReal)) F) :=
  isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
    (fun ν ↦ ⟨hp.nonempty, hp.isClosed, inGamma0_smoothGoalOuter hα (hθ_pos ν),
      hp.locallyLipschitz⟩)
    hp (tendstoGamma_smoothGoalOuter hα hθ_pos hθ) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (.realValued fun _ ↦ EReal.coe_ne_top _)

/-- Explicit gradient formula for `smoothGoalOuter α τ θ` when `θ ≠ 0`:
`(∇(smoothGoalOuter α τ θ) z)_i = α_i exp(θ(z_i - τ_i)) / (1 + exp(θ(z_i - τ_i)))`. -/
theorem hasGradientAt_smoothGoalOuter (α τ : Fin m → ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (z : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (smoothGoalOuter α τ θ)
      (WithLp.toLp 2 fun i ↦
        α i * Real.exp (θ * (z.ofLp i - τ i)) / (1 + Real.exp (θ * (z.ofLp i - τ i)))) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : smoothGoalOuter α τ θ = fun w ↦ ∑ i : Fin m, α i * Real.rescaledSoftplus θ
      (w.ofLp i - τ i) := by
    ext w; simp [smoothGoalOuter_def, Real.rescaledSoftplus_def, Real.softplus_def]
  rw [hfun]
  let P : Fin m → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hcoord : ∀ i : Fin m, HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin m) ↦ α i * Real.rescaledSoftplus θ (w.ofLp i - τ i))
      ((α i * (Real.exp (θ * (z.ofLp i - τ i)) / (1 + Real.exp (θ * (z.ofLp i - τ i))))) •
        P i) z := fun i ↦ by
    have hproj : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp i - τ i) (P i) z :=
      (P i).hasFDerivAt.sub_const (τ i)
    have hsp := (Real.hasDerivAt_rescaledSoftplus hθ (z.ofLp i - τ i)).comp_hasFDerivAt z hproj
    simpa [smul_smul] using hsp.const_mul (α i)
  refine (HasFDerivAt.fun_sum fun i _ ↦ hcoord i).congr_fderiv ?_
  ext v; simp [P, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, mul_div_assoc, mul_comm]

/-- Coordinate evaluation of `gradient (smoothGoalOuter α τ θ) z` when `θ ≠ 0`. -/
theorem gradient_smoothGoalOuter (α τ : Fin m → ℝ) {θ : ℝ} (hθ : θ ≠ 0)
    (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (gradient (smoothGoalOuter α τ θ) z).ofLp i =
      α i * Real.exp (θ * (z.ofLp i - τ i)) / (1 + Real.exp (θ * (z.ofLp i - τ i))) := by
  rw [(hasGradientAt_smoothGoalOuter α τ hθ z).gradient]

/-- Coordinatewise box characterization of `innerLimitingSubdiff` for `goalOuter α τ` when
`α_i ≥ 0`: `y_i = 0` for `z_i < τ_i`, `y_i ∈ [0, α_i]` for `z_i = τ_i`, and `y_i = α_i` for
`z_i > τ_i`. -/
theorem mem_innerLimitingSubdiff_goalOuter_iff {α τ : Fin m → ℝ} (hα : ∀ i, 0 ≤ α i)
    {z y : EuclideanSpace ℝ (Fin m)} :
    y ∈ innerLimitingSubdiff (fun w ↦ (goalOuter α τ w : EReal)) z ↔
      ∀ i : Fin m, (z.ofLp i < τ i → y.ofLp i = 0) ∧
        (z.ofLp i = τ i → y.ofLp i ∈ Set.Icc 0 (α i)) ∧
        (τ i < z.ofLp i → y.ofLp i = α i) := by
  rw [mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_goalOuter hα)]
  constructor
  · rintro ⟨_, hle⟩ i
    have hcoord : ∀ t : ℝ,
        t * y.ofLp i ≤ α i * max 0 (z.ofLp i + t - τ i) - α i * max 0 (z.ofLp i - τ i) := fun t ↦ by
      let z' : EuclideanSpace ℝ (Fin m) := z + t • EuclideanSpace.single i 1
      have hi := hle z'
      rw [← EReal.coe_add, EReal.coe_le_coe_iff, goalOuter_def, goalOuter_def] at hi
      have h_in : ⟪y, z' - z⟫_ℝ = t * y.ofLp i := by
        dsimp [z']; rw [add_sub_cancel_left, inner_smul_right, EuclideanSpace.inner_single_right]
        simp
      have hdiff : (∑ j : Fin m, α j * max 0 (z'.ofLp j - τ j)) -
          ∑ j : Fin m, α j * max 0 (z.ofLp j - τ j) =
          α i * max 0 (z.ofLp i + t - τ i) - α i * max 0 (z.ofLp i - τ i) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
          (fun j _ hji ↦ by simp [z', hji]) (fun hnot ↦ absurd (Finset.mem_univ i) hnot)]
        simp [z']
      linarith
    refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
    · let t₁ : ℝ := (τ i - z.ofLp i) / 2
      have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith
      have h1 := hcoord t₁
      rw [max_eq_left (by dsimp [t₁]; linarith), max_eq_left (by linarith),
        mul_zero, sub_self] at h1
      have hy_le : y.ofLp i ≤ 0 := nonpos_of_mul_nonpos_right h1 ht₁
      have h2 := hcoord (-1)
      rw [max_eq_left (by linarith), max_eq_left (by linarith), mul_zero, sub_self] at h2
      linarith
    · have h1 := hcoord 1
      have h2 := hcoord (-1)
      rw [heq, add_sub_cancel_left, max_eq_right zero_le_one, sub_self, max_self, mul_zero] at h1
      rw [heq, show τ i + -1 - τ i = -1 by ring, max_eq_left (by linarith), sub_self, max_self,
        mul_zero] at h2
      exact ⟨by linarith, by linarith⟩
    · have h1 := hcoord 1
      rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h1
      let s : ℝ := (z.ofLp i - τ i) / 2
      have hs : 0 < s := by dsimp [s]; linarith
      have h2 := hcoord (-s)
      rw [max_eq_right (by dsimp [s]; linarith), max_eq_right (by linarith)] at h2
      have hmul : s * α i ≤ s * y.ofLp i := by linarith
      linarith [(mul_le_mul_iff_right₀ hs).1 hmul]
  · intro hcond
    refine ⟨EReal.coe_ne_top _, fun z' ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, goalOuter_def, goalOuter_def, PiLp.inner_apply]
    have hterm : ∀ i : Fin m, y.ofLp i * (z'.ofLp i - z.ofLp i) ≤
        α i * max 0 (z'.ofLp i - τ i) - α i * max 0 (z.ofLp i - τ i) := fun i ↦ by
      obtain ⟨hlt, heq, hgt⟩ := hcond i
      rcases lt_trichotomy (z.ofLp i) (τ i) with h | h | h
      · rw [hlt h, zero_mul, max_eq_left (sub_nonpos.2 h.le), mul_zero, sub_zero]
        exact mul_nonneg (hα i) (le_max_left 0 _)
      · obtain ⟨hy0, hyα⟩ := heq h
        rw [h, sub_self, max_self, mul_zero, sub_zero]
        rcases le_total (z'.ofLp i) (τ i) with hz' | hz'
        · have hnp : y.ofLp i * (z'.ofLp i - τ i) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hy0 (sub_nonpos.2 hz')
          exact hnp.trans (mul_nonneg (hα i) (le_max_left 0 _))
        · rw [max_eq_right (sub_nonneg.2 hz')]
          exact mul_le_mul_of_nonneg_right hyα (sub_nonneg.2 hz')
      · rw [hgt h, max_eq_right (sub_nonneg.2 h.le)]
        have hm := mul_le_mul_of_nonneg_left (le_max_right 0 (z'.ofLp i - τ i)) (hα i)
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_sub_distrib] at hsum
    have hin : (∑ i : Fin m, ⟪y.ofLp i, (z' - z).ofLp i⟫_ℝ) =
        ∑ i : Fin m, y.ofLp i * (z'.ofLp i - z.ofLp i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    linarith

/-- Smooth-coordinate optimality characterization for `smoothGoalOuter α τ θ` (`0 < θ`). -/
theorem zero_mem_compositeOptMap_smoothGoalOuter_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {α τ : Fin m → ℝ} {θ : ℝ}
    (hX : IsClosed X) (hθ : 0 < θ) (hf : ∀ i : Fin m, ContDiff ℝ 1 (fun x' ↦ (F x').ofLp i))
    {x : EuclideanSpace ℝ (Fin n)} {y z : EuclideanSpace ℝ (Fin m)} :
    0 ∈ compositeOptMap X (fun w ↦ (smoothGoalOuter α τ θ w : EReal)) F (x, y, z) ↔
      z = F x ∧
      (∀ i : Fin m, y.ofLp i =
        α i * Real.exp (θ * (z.ofLp i - τ i)) / (1 + Real.exp (θ * (z.ofLp i - τ i)))) ∧
      -∑ i : Fin m, y.ofLp i • gradient (fun x' ↦ (F x').ofLp i) x ∈
        innerLimitingNormalCone X x := by
  rw [zero_mem_compositeOptMap_smooth_inner_iff hX hf,
    innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt
      (contDiff_smoothGoalOuter α τ θ 1).contDiffAt,
    mem_singleton_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun hy i ↦ hy ▸ gradient_smoothGoalOuter α τ hθ.ne' z i,
    fun hy ↦ PiLp.ext fun i ↦ (hy i).trans (gradient_smoothGoalOuter α τ hθ.ne' z i).symm⟩

/-- Smooth-coordinate optimality characterization for `goalOuter α τ` (`α_i ≥ 0`). -/
theorem zero_mem_compositeOptMap_goalOuter_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {α τ : Fin m → ℝ}
    (hX : IsClosed X) (hα : ∀ i, 0 ≤ α i)
    (hf : ∀ i : Fin m, ContDiff ℝ 1 (fun x' ↦ (F x').ofLp i))
    {x : EuclideanSpace ℝ (Fin n)} {y z : EuclideanSpace ℝ (Fin m)} :
    0 ∈ compositeOptMap X (fun w ↦ (goalOuter α τ w : EReal)) F (x, y, z) ↔
      z = F x ∧
      (∀ i : Fin m, (z.ofLp i < τ i → y.ofLp i = 0) ∧
        (z.ofLp i = τ i → y.ofLp i ∈ Set.Icc 0 (α i)) ∧
        (τ i < z.ofLp i → y.ofLp i = α i)) ∧
      -∑ i : Fin m, y.ofLp i • gradient (fun x' ↦ (F x').ofLp i) x ∈
        innerLimitingNormalCone X x := by
  rw [zero_mem_compositeOptMap_smooth_inner_iff hX hf, mem_innerLimitingSubdiff_goalOuter_iff hα]

/-- Necessary optimality condition for local minimizers of the smoothed goal problem (`0 < θ`). -/
theorem smoothGoalOpt_necessary_of_isLocalMin {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {α τ : Fin m → ℝ} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hp : IsCompositeProblem X (fun w ↦ (smoothGoalOuter α τ θ w : EReal)) F)
    (hθ : 0 < θ) (hf : ∀ i : Fin m, ContDiff ℝ 1 (fun x' ↦ (F x').ofLp i))
    (hx : x ∈ X)
    (hmin : IsLocalMin (compositeObj X (fun w ↦ (smoothGoalOuter α τ θ w : EReal)) F) x) :
    0 ∈ compositeOptMap X (fun w ↦ (smoothGoalOuter α τ θ w : EReal)) F
        (x, gradient (smoothGoalOuter α τ θ) (F x), F x) ∧
      -∑ i : Fin m,
        (α i * Real.exp (θ * ((F x).ofLp i - τ i)) /
          (1 + Real.exp (θ * ((F x).ofLp i - τ i)))) •
          gradient (fun x' ↦ (F x').ofLp i) x ∈ innerLimitingNormalCone X x := by
  have hdom : compositeObj X (fun w ↦ (smoothGoalOuter α τ θ w : EReal)) F x < ⊤ := by
    rw [compositeObj_of_mem hx]; exact EReal.coe_lt_top _
  obtain ⟨y, z, h0⟩ := exists_zero_mem_compositeOptMap_of_isLocalMin hp
    (isCompositeQualifiedAt_of_forall_ne_top (fun _ ↦ EReal.coe_ne_top _) x) hdom hmin
  obtain ⟨rfl, hy_coord, hnorm⟩ :=
    (zero_mem_compositeOptMap_smoothGoalOuter_iff hp.isClosed hθ hf).1 h0
  have hy_eq : y = gradient (smoothGoalOuter α τ θ) (F x) :=
    PiLp.ext fun i ↦ (hy_coord i).trans (gradient_smoothGoalOuter α τ hθ.ne' (F x) i).symm
  subst hy_eq
  refine ⟨h0, ?_⟩
  convert hnorm using 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [gradient_smoothGoalOuter α τ hθ.ne' (F x) i]

/-- Necessary optimality condition for local minimizers of the exact goal problem (`α_i ≥ 0`). -/
theorem goalOpt_necessary_of_isLocalMin {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {α τ : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hp : IsCompositeProblem X (fun w ↦ (goalOuter α τ w : EReal)) F)
    (hα : ∀ i, 0 ≤ α i) (hf : ∀ i : Fin m, ContDiff ℝ 1 (fun x' ↦ (F x').ofLp i))
    (hx : x ∈ X) (hmin : IsLocalMin (compositeObj X (fun w ↦ (goalOuter α τ w : EReal)) F) x) :
    ∃ y : EuclideanSpace ℝ (Fin m),
      0 ∈ compositeOptMap X (fun w ↦ (goalOuter α τ w : EReal)) F (x, y, F x) ∧
      (∀ i : Fin m, ((F x).ofLp i < τ i → y.ofLp i = 0) ∧
        ((F x).ofLp i = τ i → y.ofLp i ∈ Set.Icc 0 (α i)) ∧
        (τ i < (F x).ofLp i → y.ofLp i = α i)) ∧
      -∑ i : Fin m, y.ofLp i • gradient (fun x' ↦ (F x').ofLp i) x ∈
        innerLimitingNormalCone X x := by
  have hdom : compositeObj X (fun w ↦ (goalOuter α τ w : EReal)) F x < ⊤ := by
    rw [compositeObj_of_mem hx]; exact EReal.coe_lt_top _
  obtain ⟨y, z, h0⟩ := exists_zero_mem_compositeOptMap_of_isLocalMin hp
    (isCompositeQualifiedAt_of_forall_ne_top (fun _ ↦ EReal.coe_ne_top _) x) hdom hmin
  obtain ⟨rfl, hy_coord, hnorm⟩ := (zero_mem_compositeOptMap_goalOuter_iff hp.isClosed hα hf).1 h0
  exact ⟨y, h0, hy_coord, hnorm⟩

end GoalOptimization

/-! ### Stochastic Optimization -/

section StochasticOptimization

variable {n m : ℕ}

/-- Linear expectation outer function `h(z) = ⟪p, z⟫_ℝ = ∑ i, p_i z_i` for weight vector `p`. -/
def stochOuter (p z : EuclideanSpace ℝ (Fin m)) : ℝ := ⟪p, z⟫_ℝ

/-- Definitional unfolding of `stochOuter`. -/
theorem stochOuter_def (p : EuclideanSpace ℝ (Fin m)) :
    stochOuter p = fun z ↦ ⟪p, z⟫_ℝ := by
  unfold stochOuter; rfl

@[simp, grind =] theorem stochOuter_apply (p z : EuclideanSpace ℝ (Fin m)) :
    stochOuter p z = ⟪p, z⟫_ℝ := by
  unfold stochOuter; rfl

/-- Coordinate sum representation `stochOuter p z = ∑ i, p_i z_i`. -/
theorem stochOuter_eq_sum (p z : EuclideanSpace ℝ (Fin m)) :
    stochOuter p z = ∑ i : Fin m, p.ofLp i * z.ofLp i := by
  rw [stochOuter_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- `stochOuter p` coerces to a proper lower semicontinuous convex functional in `InGamma0`. -/
theorem inGamma0_stochOuter (p : EuclideanSpace ℝ (Fin m)) :
    InGamma0 (fun z ↦ (stochOuter p z : EReal)) := by
  simpa [stochOuter_def] using inGamma0_coe_add_charIndicator
    (continuous_const.inner continuous_id)
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [inner_add_right, inner_smul_right, smul_eq_mul]⟩
    (mem_univ (0 : EuclideanSpace ℝ (Fin m))) isClosed_univ convex_univ

/-- The limiting subdifferential of `(stochOuter p · : EReal)` is the singleton `{p}` everywhere. -/
theorem innerLimitingSubdiff_stochOuter (p z : EuclideanSpace ℝ (Fin m)) :
    innerLimitingSubdiff (fun w ↦ (stochOuter p w : EReal)) z = {p} := by
  ext y
  rw [mem_innerLimitingSubdiff_iff_of_inGamma0 (inGamma0_stochOuter p), mem_singleton_iff]
  constructor
  · rintro ⟨_, hle⟩
    apply ext_inner_right ℝ; intro v
    have h1 := hle (z + v); have h2 := hle (z - v)
    simp only [stochOuter_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, add_sub_cancel_left,
      sub_sub_cancel_left, inner_add_right, inner_sub_right, inner_neg_right] at h1 h2
    linarith
  · rintro rfl
    refine ⟨EReal.coe_ne_top _, fun z' ↦ ?_⟩
    simp only [stochOuter_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_right]
    linarith

/-- Epi-convergence (`TauCeti.TendstoGamma`) of `stochOuter (pSeq ν)` to `stochOuter p` whenever
`pSeq → p`. -/
theorem tendstoGamma_stochOuter {pSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin m)} (hp : Tendsto pSeq atTop (𝓝 p)) :
    TauCeti.TendstoGamma (fun ν z ↦ (stochOuter (pSeq ν) z : EReal))
      (fun z ↦ (stochOuter p z : EReal)) :=
  tendstoGamma_coe_of_tendsto_cont fun _ _ hu ↦ hp.inner hu

/-- Full consistency (`IsConsistentApprox`) of stochastic optimization approximations as
`pSeq → p`. -/
theorem stochOpt_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {pSeq : ℕ → EuclideanSpace ℝ (Fin m)} {p : EuclideanSpace ℝ (Fin m)}
    (hp_lim : Tendsto pSeq atTop (𝓝 p))
    (hp : IsCompositeProblem X (fun z ↦ (stochOuter p z : EReal)) F) :
    IsConsistentApprox
      (fun ν ↦ compositeObj X (fun z ↦ (stochOuter (pSeq ν) z : EReal)) F)
      (fun ν ↦ compositeOptMap X (fun z ↦ (stochOuter (pSeq ν) z : EReal)) F)
      (compositeObj X (fun z ↦ (stochOuter p z : EReal)) F)
      (compositeOptMap X (fun z ↦ (stochOuter p z : EReal)) F) :=
  isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
    (fun ν ↦ ⟨hp.nonempty, hp.isClosed, inGamma0_stochOuter (pSeq ν), hp.locallyLipschitz⟩)
    hp (tendstoGamma_stochOuter hp_lim) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (.realValued fun _ ↦ EReal.coe_ne_top _)

/-- Simplification of `0 ∈ compositeOptMap X (stochOuter p) F (x, y, z)` to `z = F x`, `y = p`,
and `0 ∈ ∑ i, p_i conv ∂f_i(x) + N_X(x)`. -/
theorem zero_mem_compositeOptMap_stochOuter_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hX : IsClosed X)
    {p : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)} {y z : EuclideanSpace ℝ (Fin m)} :
    0 ∈ compositeOptMap X (fun w ↦ (stochOuter p w : EReal)) F (x, y, z) ↔
      z = F x ∧ y = p ∧
      ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
        (∀ i, a i ∈ convexHull ℝ
          (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) x)) ∧
        b ∈ innerLimitingNormalCone X x ∧
        ∑ i, p.ofLp i • a i + b = 0 := by
  rw [zero_mem_compositeOptMap_iff, innerLimitingSubdiff_stochOuter, mem_singleton_iff,
    innerLimitingSubdiff_charIndicator_eq_of_isClosed hX]
  refine and_congr_right fun _ ↦ and_congr_right fun hy ↦ ?_
  subst hy; rfl

/-- Necessary optimality condition for local minimizers of the stochastic composite problem. -/
theorem stochOpt_necessary_of_isLocalMin {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hp : IsCompositeProblem X (fun w ↦ (stochOuter p w : EReal)) F)
    (hx : x ∈ X) (hmin : IsLocalMin (compositeObj X (fun w ↦ (stochOuter p w : EReal)) F) x) :
    0 ∈ compositeOptMap X (fun w ↦ (stochOuter p w : EReal)) F (x, p, F x) ∧
    ∃ (a : Fin m → EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)),
      (∀ i, a i ∈ convexHull ℝ
        (innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) x)) ∧
      b ∈ innerLimitingNormalCone X x ∧
      ∑ i, p.ofLp i • a i + b = 0 := by
  have hdom : compositeObj X (fun w ↦ (stochOuter p w : EReal)) F x < ⊤ := by
    rw [compositeObj_of_mem hx]; exact EReal.coe_lt_top _
  obtain ⟨y, z, h0⟩ := exists_zero_mem_compositeOptMap_of_isLocalMin hp
    (isCompositeQualifiedAt_of_forall_ne_top (fun _ ↦ EReal.coe_ne_top _) x) hdom hmin
  obtain ⟨rfl, rfl, hex⟩ := (zero_mem_compositeOptMap_stochOuter_iff hp.isClosed).1 h0
  exact ⟨h0, hex⟩

/-- When `p ∈ Optimization.stdSimplex (Fin m)`, any local minimizer `x ∈ X` admits a convex-hull
subgradient `g ∈ convexHull ℝ (⋃ i, ∂f_i(x))` with `-g ∈ N_X(x)`. -/
theorem stochOpt_convexHull_of_mem_stdSimplex {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {p : EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    (hp_simp : p ∈ Optimization.stdSimplex (Fin m))
    (hp : IsCompositeProblem X (fun w ↦ (stochOuter p w : EReal)) F)
    (hx : x ∈ X) (hmin : IsLocalMin (compositeObj X (fun w ↦ (stochOuter p w : EReal)) F) x) :
    ∃ g ∈ convexHull ℝ
        (⋃ i : Fin m, innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) x),
      -g ∈ innerLimitingNormalCone X x := by
  obtain ⟨hnn, hsum1⟩ := Optimization.mem_stdSimplex_iff.1 hp_simp
  obtain ⟨_, a, b, ha, hb, hsum0⟩ := stochOpt_necessary_of_isLocalMin hp hx hmin
  let U : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ i : Fin m, innerLimitingSubdiff (fun x' ↦ ((F x').ofLp i : EReal)) x
  have haU : ∀ i : Fin m, a i ∈ convexHull ℝ U := fun i ↦
    convexHull_mono (subset_iUnion _ i) (ha i)
  refine ⟨∑ i : Fin m, p.ofLp i • a i,
    (convex_convexHull ℝ U).sum_mem (fun i _ ↦ hnn i) hsum1 (fun i _ ↦ haU i), ?_⟩
  rwa [show -(∑ i : Fin m, p.ofLp i • a i) = b from
    (eq_neg_of_add_eq_zero_right hsum0).symm]

end StochasticOptimization

/-! ### Distributionally Robust Optimization -/

section DistributionallyRobustOptimization
variable {n m : ℕ}

/-- Every closed ambiguity set `A ⊆ Optimization.stdSimplex (Fin m)` is compact. -/
theorem isCompact_of_isClosed_subset_stdSimplex {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_cl : IsClosed A) (hA_sub : A ⊆ Optimization.stdSimplex (Fin m)) : IsCompact A :=
  Optimization.isCompact_stdSimplex.of_isClosed_subset hA_cl hA_sub

private lemma dro_limit_props {ASeq : ℕ → Set (EuclideanSpace ℝ (Fin m))}
    {A : Set (EuclideanSpace ℝ (Fin m))} (hASeq_ne : ∀ ν, (ASeq ν).Nonempty)
    (hASeq_sub : ∀ ν, ASeq ν ⊆ Optimization.stdSimplex (Fin m))
    (hPK : TopologicalSpace.TendstoPK ASeq A) :
    A.Nonempty ∧ IsClosed A ∧ A ⊆ Optimization.stdSimplex (Fin m) := by
  choose u hu using hASeq_ne
  obtain ⟨p, _, φ, hφ, hp_lim⟩ :=
    Optimization.isCompact_stdSimplex.tendsto_subseq fun ν ↦ hASeq_sub ν (hu ν)
  have hA_ne : A.Nonempty := ⟨p, (TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1
    hPK).1 p φ (fun k ↦ u (φ k)) hφ hp_lim fun k ↦ hu (φ k)⟩
  refine ⟨hA_ne, hPK.isClosed, fun q hq ↦ ?_⟩
  obtain ⟨v, hv_lim, hv_ev⟩ :=
    (TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1 hPK).2 q hq
  exact Optimization.isCompact_stdSimplex.isClosed.mem_of_tendsto hv_lim
    (hv_ev.mono fun ν hm ↦ hASeq_sub ν hm)

/-- Continuous convergence `droOuter (ASeq ν) (zSeq ν) → droOuter A z` along `zSeq → z` under
Painlevé–Kuratowski convergence `TendstoPK ASeq A` on `Optimization.stdSimplex (Fin m)`. -/
theorem tendsto_droOuter {ASeq : ℕ → Set (EuclideanSpace ℝ (Fin m))}
    {A : Set (EuclideanSpace ℝ (Fin m))}
    (hASeq_ne : ∀ ν, (ASeq ν).Nonempty) (hASeq_cl : ∀ ν, IsClosed (ASeq ν))
    (hASeq_sub : ∀ ν, ASeq ν ⊆ Optimization.stdSimplex (Fin m))
    (hPK : TopologicalSpace.TendstoPK ASeq A)
    {z : EuclideanSpace ℝ (Fin m)} {zSeq : ℕ → EuclideanSpace ℝ (Fin m)}
    (hz : Tendsto zSeq atTop (𝓝 z)) :
    Tendsto (fun ν ↦ droOuter (ASeq ν) (zSeq ν)) atTop (𝓝 (droOuter A z)) := by
  obtain ⟨hA_ne, hA_cl, hA_sub⟩ := dro_limit_props hASeq_ne hASeq_sub hPK
  rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨pBar, hpBar, heq, _⟩ := exists_mem_droOuter_eq hA_ne hA_cl hA_sub z
    obtain ⟨pSeq, hp_lim, hp_ev⟩ :=
      (TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1 hPK).2 pBar hpBar
    filter_upwards [hp_ev, (heq ▸ hp_lim.inner hz).eventually (Ioi_mem_nhds hb)] with ν hν_m hν_gt
    obtain ⟨_, _, _, hle_ν⟩ :=
      exists_mem_droOuter_eq (hASeq_ne ν) (hASeq_cl ν) (hASeq_sub ν) (zSeq ν)
    exact lt_of_lt_of_le hν_gt (hle_ν (pSeq ν) hν_m)
  · by_contra hnot
    have hfreq : ∃ᶠ ν in atTop, b ≤ droOuter (ASeq ν) (zSeq ν) :=
      (Filter.not_eventually.1 hnot).mono fun _ h ↦ not_lt.1 h
    obtain ⟨φ, hφ, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
    choose q hq_mem hq_eq _ using fun k ↦
      exists_mem_droOuter_eq (hASeq_ne (φ k)) (hASeq_cl (φ k)) (hASeq_sub (φ k)) (zSeq (φ k))
    obtain ⟨qBar, _, ψ, hψ, hq_lim⟩ :=
      Optimization.isCompact_stdSimplex.tendsto_subseq fun k ↦ hASeq_sub (φ k) (hq_mem k)
    have hqBar_A : qBar ∈ A :=
      (TopologicalSpace.tendstoPK_iff_forall_subseq_and_exists_tendsto.1 hPK).1 qBar (φ ∘ ψ)
        (fun j ↦ q (ψ j)) (hφ.comp hψ) hq_lim fun j ↦ hq_mem (ψ j)
    have hin_sub : Tendsto (fun j ↦ ⟪q (ψ j), zSeq (φ (ψ j))⟫_ℝ) atTop (𝓝 ⟪qBar, z⟫_ℝ) :=
      hq_lim.inner (hz.comp (hφ.comp hψ).tendsto_atTop)
    have hge_lim : b ≤ ⟪qBar, z⟫_ℝ := ge_of_tendsto' hin_sub fun j ↦ (hq_eq (ψ j)) ▸ hφ_ge (ψ j)
    obtain ⟨_, _, _, hle_A⟩ := exists_mem_droOuter_eq hA_ne hA_cl hA_sub z
    linarith [hle_A qBar hqBar_A]

/-- Epi-convergence (`TauCeti.TendstoGamma`) of `droOuter (ASeq ν)` to `droOuter A` under
`TendstoPK ASeq A` on `Optimization.stdSimplex (Fin m)`. -/
theorem tendstoGamma_droOuter {ASeq : ℕ → Set (EuclideanSpace ℝ (Fin m))}
    {A : Set (EuclideanSpace ℝ (Fin m))}
    (hASeq_ne : ∀ ν, (ASeq ν).Nonempty) (hASeq_cl : ∀ ν, IsClosed (ASeq ν))
    (hASeq_sub : ∀ ν, ASeq ν ⊆ Optimization.stdSimplex (Fin m))
    (hPK : TopologicalSpace.TendstoPK ASeq A) :
    TauCeti.TendstoGamma (fun ν z ↦ (droOuter (ASeq ν) z : EReal))
      (fun z ↦ (droOuter A z : EReal)) :=
  tendstoGamma_coe_of_tendsto_cont fun _ _ hu ↦
    tendsto_droOuter hASeq_ne hASeq_cl hASeq_sub hPK hu

/-- Full consistency (`IsConsistentApprox`) of distributionally robust optimization approximations
under `TendstoPK ASeq A` on `Optimization.stdSimplex (Fin m)`. -/
theorem dro_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ASeq : ℕ → Set (EuclideanSpace ℝ (Fin m))} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hASeq_ne : ∀ ν, (ASeq ν).Nonempty) (hASeq_cl : ∀ ν, IsClosed (ASeq ν))
    (hASeq_sub : ∀ ν, ASeq ν ⊆ Optimization.stdSimplex (Fin m))
    (hPK : TopologicalSpace.TendstoPK ASeq A)
    (hp : IsCompositeProblem X (fun z ↦ (droOuter A z : EReal)) F) :
    IsConsistentApprox
      (fun ν ↦ compositeObj X (fun z ↦ (droOuter (ASeq ν) z : EReal)) F)
      (fun ν ↦ compositeOptMap X (fun z ↦ (droOuter (ASeq ν) z : EReal)) F)
      (compositeObj X (fun z ↦ (droOuter A z : EReal)) F)
      (compositeOptMap X (fun z ↦ (droOuter A z : EReal)) F) :=
  isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
    (fun ν ↦ ⟨hp.nonempty, hp.isClosed,
      inGamma0_droOuter (hASeq_ne ν) (hASeq_cl ν) (hASeq_sub ν), hp.locallyLipschitz⟩)
    hp (tendstoGamma_droOuter hASeq_ne hASeq_cl hASeq_sub hPK) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (.realValued fun _ ↦ EReal.coe_ne_top _)

end DistributionallyRobustOptimization

/-! ### Augmented Lagrangian Methods -/

section AugmentedLagrangian
variable {n m : ℕ}

private lemma augLagApproxOuter_eq_of_feasible {hm : 1 ≤ m} {z : EuclideanSpace ℝ (Fin m)}
    (hz : z ∈ augLagFeasibleSubspace hm) (yν : EuclideanSpace ℝ (Fin m)) (θ : ℝ) :
    (augLagApproxOuter hm yν θ z : EReal) = augLagTargetOuter hm z := by
  rw [augLagTargetOuter_def, charIndicator_of_mem hz, add_zero, augLagApproxOuter_def,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [augLagFeasibleSubspace_def] at hz; simp [hz i (Finset.mem_erase.1 hi).1], add_zero]

/-- Epi-convergence (`TauCeti.TendstoGamma`) of `augLagApproxOuter hm (ySeq ν) (θSeq ν)` to
`augLagTargetOuter hm` when `Set.range ySeq` is bounded, `θSeq ν ≥ 0`, and `θSeq → ∞`. -/
theorem tendstoGamma_augLagApproxOuter (hm : 1 ≤ m)
    {ySeq : ℕ → EuclideanSpace ℝ (Fin m)} {θSeq : ℕ → ℝ}
    (hy : Bornology.IsBounded (Set.range ySeq)) (hθ_nn : ∀ ν, 0 ≤ θSeq ν)
    (hθ : Tendsto θSeq atTop atTop) :
    TauCeti.TendstoGamma (fun ν z ↦ (augLagApproxOuter hm (ySeq ν) (θSeq ν) z : EReal))
      (augLagTargetOuter hm) where
  le_liminf z zSeq hz := by
    obtain ⟨M, hM_ball⟩ := hy.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
    let R : ℝ := max M 0; have hR0 : 0 ≤ R := le_max_right M 0
    have hy_norm : ∀ ν (i : Fin m), |(ySeq ν).ofLp i| ≤ R := fun ν i ↦ by
      have hm_b : ‖ySeq ν‖ ≤ M := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hM_ball ⟨ν, rfl⟩
      exact (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ySeq ν) i :
        |(ySeq ν).ofLp i| ≤ ‖ySeq ν‖).trans (hm_b.trans (le_max_left M 0))
    by_cases hz_feas : z ∈ augLagFeasibleSubspace hm
    · rw [augLagTargetOuter_def, charIndicator_of_mem hz_feas, add_zero]
      let lb : ℕ → ℝ := fun ν ↦ (zSeq ν).ofLp ⟨0, hm⟩ +
        ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, (ySeq ν).ofLp i * (zSeq ν).ofLp i
      have hlb_le : ∀ ν, lb ν ≤ augLagApproxOuter hm (ySeq ν) (θSeq ν) (zSeq ν) := fun ν ↦ by
        dsimp [lb]; rw [augLagApproxOuter_def]
        have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase ⟨0, hm⟩) ↦
          le_add_of_nonneg_right (a := (ySeq ν).ofLp i * (zSeq ν).ofLp i)
            (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (hθ_nn ν))
              (sq_nonneg ((zSeq ν).ofLp i)))
        linarith
      have hterm0 : ∀ i ∈ Finset.univ.erase ⟨0, hm⟩,
          Tendsto (fun ν ↦ (ySeq ν).ofLp i * (zSeq ν).ofLp i) atTop (𝓝 0) := fun i hi ↦ by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hzi0 : z.ofLp i = 0 := by
          rw [augLagFeasibleSubspace_def] at hz_feas; exact hz_feas i (Finset.mem_erase.1 hi).1
        have hzi_lim : Tendsto (fun ν ↦ |(zSeq ν).ofLp i|) atTop (𝓝 0) := by
          simpa [Function.comp_def, hzi0] using ((continuous_coord_apply i).abs.tendsto z).comp hz
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
          (by simpa [mul_zero] using hzi_lim.const_mul R)
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hy_norm ν i) (abs_nonneg _)
      have hlb_lim : Tendsto (fun ν ↦ (lb ν : EReal)) atTop (𝓝 (z.ofLp ⟨0, hm⟩ : EReal)) :=
        EReal.tendsto_coe.2 (by
          simpa [lb] using (((continuous_coord_apply ⟨0, hm⟩).tendsto z).comp hz).add
            (tendsto_finsetSum _ hterm0))
      exact hlb_lim.liminf_eq.symm.trans_le (liminf_le_liminf (Eventually.of_forall fun ν ↦
        EReal.coe_le_coe_iff.2 (hlb_le ν)))
    · obtain ⟨iStar, hiStar, hne0⟩ : ∃ i ∈ Finset.univ.erase ⟨0, hm⟩, z.ofLp i ≠ 0 := by
        rw [augLagFeasibleSubspace_def] at hz_feas; by_contra! h
        exact hz_feas fun i hi ↦ h i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      have hz_i := ((continuous_coord_apply iStar).abs.tendsto z).comp hz
      have hz_0 := ((continuous_coord_apply ⟨0, hm⟩).tendsto z).comp hz
      have hz_norm := (continuous_norm.tendsto z).comp hz
      let c : ℝ := |z.ofLp iStar| / 2; have hc : 0 < c := half_pos (abs_pos.2 hne0)
      let B : ℝ := (z.ofLp ⟨0, hm⟩ - 1) - (m : ℝ) * (R * (‖z‖ + 1))
      have h_atTop : Tendsto (fun ν ↦ augLagApproxOuter hm (ySeq ν) (θSeq ν) (zSeq ν))
          atTop atTop := by
        rw [tendsto_atTop_atTop]; intro K
        obtain ⟨N, hN⟩ := eventually_atTop.1
          ((hz_i.eventually (Ici_mem_nhds (half_lt_self (abs_pos.2 hne0)))).and
            ((hz_0.eventually (Ici_mem_nhds (sub_one_lt (z.ofLp ⟨0, hm⟩)))).and
              ((hz_norm.eventually (Iic_mem_nhds (lt_add_one ‖z‖))).and
                (hθ.eventually_ge_atTop ((K - B) / ((1 / 2 : ℝ) * c ^ 2))))))
        refine ⟨N, fun ν hν ↦ ?_⟩
        obtain ⟨hi_ge, h0_ge, hzn_le, hθ_ge⟩ := hN ν hν
        dsimp only [Function.comp_apply, mem_Ici, mem_Iic] at hi_ge h0_ge hzn_le
        have hlin_lb : -(m : ℝ) * (R * (‖z‖ + 1)) ≤
            ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, (ySeq ν).ofLp i * (zSeq ν).ofLp i := by
          have hcard : ((Finset.univ.erase (⟨0, hm⟩ : Fin m)).card : ℝ) ≤ m := by
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
          have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ.erase ⟨0, hm⟩) ↦
            neg_le_of_abs_le (show |(ySeq ν).ofLp i * (zSeq ν).ofLp i| ≤ R * (‖z‖ + 1) by
              rw [abs_mul]; exact mul_le_mul (hy_norm ν i)
                ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (zSeq ν) i :
                  |(zSeq ν).ofLp i| ≤ ‖zSeq ν‖).trans hzn_le) (abs_nonneg _) hR0)
          rw [Finset.sum_const, nsmul_eq_mul] at hs
          nlinarith [mul_nonneg hR0 (by positivity : (0 : ℝ) ≤ ‖z‖ + 1)]
        have hquad_lb : (1 / 2 : ℝ) * c ^ 2 * θSeq ν ≤
            ∑ i ∈ Finset.univ.erase ⟨0, hm⟩, (1 / 2 : ℝ) * θSeq ν * (zSeq ν).ofLp i ^ 2 := by
          have hsingle := Finset.single_le_sum
            (f := fun i ↦ (1 / 2 : ℝ) * θSeq ν * (zSeq ν).ofLp i ^ 2)
            (fun i _ ↦ mul_nonneg (mul_nonneg (by positivity) (hθ_nn ν)) (sq_nonneg _)) hiStar
          have hsq : c ^ 2 ≤ (zSeq ν).ofLp iStar ^ 2 :=
            (sq_abs ((zSeq ν).ofLp iStar)) ▸ pow_le_pow_left₀ hc.le hi_ge 2
          nlinarith [hθ_nn ν]
        have hprod := (div_le_iff₀ (show 0 < (1 / 2 : ℝ) * c ^ 2 by positivity)).1 hθ_ge
        rw [augLagApproxOuter_def, Finset.sum_add_distrib]; dsimp [B] at hprod; linarith
      rw [augLagTargetOuter_def, charIndicator_of_notMem hz_feas,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top.trans_eq (EReal.tendsto_coe_atTop.comp h_atTop).liminf_eq.symm
  exists_tendsto_limsup_le z := ⟨fun _ ↦ z, tendsto_const_nhds, by
    by_cases hz_feas : z ∈ augLagFeasibleSubspace hm
    · simp_rw [augLagApproxOuter_eq_of_feasible hz_feas]; rw [limsup_const]
    · rw [augLagTargetOuter_def, charIndicator_of_notMem hz_feas,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top⟩

/-- Full consistency (`IsConsistentApprox`) of augmented Lagrangian approximations when
`Set.range ySeq` is bounded, `θSeq ν ≥ 0`, and `θSeq → ∞`. -/
theorem augLag_isConsistentApprox {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hm : 1 ≤ m) {ySeq : ℕ → EuclideanSpace ℝ (Fin m)} {θSeq : ℕ → ℝ}
    (hy : Bornology.IsBounded (Set.range ySeq)) (hθ_nn : ∀ ν, 0 ≤ θSeq ν)
    (hθ : Tendsto θSeq atTop atTop) (hp : IsCompositeProblem X (augLagTargetOuter hm) F) :
    IsConsistentApprox
      (fun ν ↦ compositeObj X (fun z ↦ (augLagApproxOuter hm (ySeq ν) (θSeq ν) z : EReal)) F)
      (fun ν ↦ compositeOptMap X (fun z ↦ (augLagApproxOuter hm (ySeq ν) (θSeq ν) z : EReal)) F)
      (compositeObj X (augLagTargetOuter hm) F) (compositeOptMap X (augLagTargetOuter hm) F) := by
  refine isConsistentApprox_of_eq_set_of_eq_map (XSeq := fun _ ↦ X) (FSeq := fun _ ↦ F)
    (fun ν ↦ ⟨hp.nonempty, hp.isClosed, inGamma0_augLagApproxOuter hm (ySeq ν) (hθ_nn ν),
      hp.locallyLipschitz⟩)
    hp (tendstoGamma_augLagApproxOuter hm hy hθ_nn hθ) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (.relDomBdry (fun z hz ↦ ?_) (fun _ _ _ ↦ rfl) (fun _ ↦ Subset.rfl))
  have hz_feas : z ∈ augLagFeasibleSubspace hm := by
    by_contra hnot; have hlt := hz.1
    rw [mem_ofPred_eq, augLagTargetOuter_def, charIndicator_of_notMem hnot,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at hlt; exact not_top_lt hlt
  exact tendsto_const_nhds.congr fun ν ↦ (augLagApproxOuter_eq_of_feasible hz_feas _ _).symm

end AugmentedLagrangian

end Papers.arxiv_2201_05250
