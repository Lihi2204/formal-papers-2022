module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.DistanceAndGrowth

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Alberti's Autonomous Convex Example and Two-Endpoint Lavrentiev Phenomenon

This module formalizes the setup and Part a) of Alberti's autonomous state-and-velocity-constrained
example from Section 5 (Example 5.1) of Carlo Mariconda, *Avoidance of the Lavrentiev gap for
one-dimensional non autonomous functionals with state constraints* (`arXiv:2201.07222v1`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».IsAlbertiProfile`, `Papers.«arxiv-2201.07222».albertiTraj`,
  `Papers.«arxiv-2201.07222».albertiScalar`, `Papers.«arxiv-2201.07222».albertiCurve`,
  `Papers.«arxiv-2201.07222».isAlbertiProfile_albertiScalar`:
  general Alberti-class reference profiles on `[0, 1]` and the concrete square-root profile
  `1 - √(1 - s)`.
* `Papers.«arxiv-2201.07222».albertiSlope`, `Papers.«arxiv-2201.07222».albertiLagStrict`,
  `Papers.«arxiv-2201.07222».albertiLag`, `Papers.«arxiv-2201.07222».albertiPsi`,
  `Papers.«arxiv-2201.07222».not_lowerSemicontinuous_albertiLagStrict`,
  `Papers.«arxiv-2201.07222».lowerSemicontinuous_albertiLag`:
  the inverse-slope velocity barrier `q(z) = y'(y⁻¹(z))`, both the printed open-right-endpoint
  Lagrangian and its closed-domain lower-semicontinuous envelope, and the lower-semicontinuity
  analysis at `z = 1`.
* `Papers.«arxiv-2201.07222».factoredEnergy_albertiLag_eq_top_of_lipschitz`,
  `Papers.«arxiv-2201.07222».factoredEnergy_albertiLagStrict_eq_top_of_lipschitz`,
  `Papers.«arxiv-2201.07222».not_noLavrentievPhenomenon_albertiLag`,
  `Papers.«arxiv-2201.07222».not_noLavrentievGapAt_albertiLag`:
  infinite energy of every Lipschitz curve joining `0` to `1` and occurrence of the Lavrentiev
  phenomenon and gap under both endpoint constraints.

## Source correspondence

* Section 5, Example 5.1 (`\label{ex:alberti}`, `\label{fig:exalberti}`, `\eqref{tag:q1}`),
  through Part a): all declarations in this module.

## Formalization notes

In Section 5 (`\label{ex:alberti}`), `Λ(s, z, v)` is printed as `0` when `z ∈ [0, 1[` and
`v ≤ q(z)` and `+∞` otherwise, followed by the statement that `Λ` is lower semicontinuous on
`ℝ²` (matching the closed domain drawn in `\label{fig:exalberti}`). Because `q(z) → +∞` as
`z → 1⁻`, the strict `[0, 1[` domain (`albertiLagStrict`) is not closed at `(z, v) = (1, 0)` and
therefore fails lower semicontinuity along `(1 - 1 / (k + 2), 0) → (1, 0)`
(`not_lowerSemicontinuous_albertiLagStrict`). Closing the effective domain by adjoining `{z = 1}`
produces `albertiLag`, which is lower semicontinuous on `ℝ²` (`lowerSemicontinuous_albertiLag`).
All variational conclusions in Part a) are established here for both `albertiLag` and
`albertiLagStrict`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Alberti-Class Profiles and the Model Curve `1 - √(1 - s)` -/

section AlbertiProfile

private def singleZeroCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (EuclideanSpace.single 0 (1 : ℝ))

private def evalZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 fun _ : Fin 1 ↦ ℝ)

private lemma singleZeroCLM_apply (x : ℝ) : singleZeroCLM x = EuclideanSpace.single 0 x := by
  ext i; fin_cases i; simp [singleZeroCLM]

private lemma evalZeroCLM_apply (v : EuclideanSpace ℝ (Fin 1)) : evalZeroCLM v = v 0 := rfl

private lemma single_zero_eval_zero (v : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace.single 0 (v 0) = v := by
  ext i; fin_cases i; simp

private lemma single_zero_apply_zero (x : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) x) 0 = x := by
  simp

private lemma norm_fin1_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  conv_lhs => rw [← single_zero_eval_zero v]
  simp

private lemma deriv_single_zero (f : ℝ → ℝ) (s : ℝ) :
    deriv (fun t ↦ EuclideanSpace.single (0 : Fin 1) (f t)) s =
      EuclideanSpace.single 0 (deriv f s) := by
  have heq : (fun t ↦ EuclideanSpace.single (0 : Fin 1) (f t)) = singleZeroCLM ∘ f :=
    funext fun t ↦ (singleZeroCLM_apply (f t)).symm
  rw [heq]
  by_cases hf : DifferentiableAt ℝ f s
  · rw [(singleZeroCLM.hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv, singleZeroCLM_apply]
  · have hnf : ¬ DifferentiableAt ℝ (singleZeroCLM ∘ f) s := by
      intro h
      have hcomp : HasFDerivAt (evalZeroCLM ∘ singleZeroCLM ∘ f)
          (evalZeroCLM.comp (fderiv ℝ (singleZeroCLM ∘ f) s)) s :=
        evalZeroCLM.hasFDerivAt.comp s h.hasFDerivAt
      have heq_f : evalZeroCLM ∘ singleZeroCLM ∘ f = f :=
        funext fun t ↦ by simp [Function.comp_def, singleZeroCLM_apply, evalZeroCLM_apply]
      rw [heq_f] at hcomp
      exact hf hcomp.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf]
    ext i; fin_cases i; simp

private lemma deriv_eval_zero (z : ℝ → EuclideanSpace ℝ (Fin 1)) (s : ℝ) :
    deriv (fun t ↦ z t 0) s = deriv z s 0 := by
  have heq : z = fun t ↦ EuclideanSpace.single 0 (z t 0) :=
    funext fun t ↦ (single_zero_eval_zero (z t)).symm
  conv_rhs => rw [heq, deriv_single_zero]
  simp

/-- An Alberti-class scalar profile `y : ℝ → ℝ` on `[0, 1]` is absolutely continuous on `[0, 1]`,
`C¹` on `[0, 1)`, satisfies `y(0) = 0`, `y(1) = 1`, and `y' > 0` on `[0, 1)`, and has
`lim_{s → 1⁻} y'(s) = +∞`. -/
def IsAlbertiProfile (y : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval y 0 1 ∧
    ContDiffOn ℝ 1 y (Ico 0 1) ∧
    y 0 = 0 ∧ y 1 = 1 ∧
    (∀ s ∈ Ico 0 1, 0 < deriv y s) ∧
    Tendsto (deriv y) (𝓝[<] 1) atTop

theorem isAlbertiProfile_def (y : ℝ → ℝ) :
    IsAlbertiProfile y =
      (AbsolutelyContinuousOnInterval y 0 1 ∧ ContDiffOn ℝ 1 y (Ico 0 1) ∧ y 0 = 0 ∧ y 1 = 1 ∧
        (∀ s ∈ Ico 0 1, 0 < deriv y s) ∧ Tendsto (deriv y) (𝓝[<] 1) atTop) := by rfl

@[simp, grind =]
theorem isAlbertiProfile_iff {y : ℝ → ℝ} :
    IsAlbertiProfile y ↔
      AbsolutelyContinuousOnInterval y 0 1 ∧ ContDiffOn ℝ 1 y (Ico 0 1) ∧ y 0 = 0 ∧ y 1 = 1 ∧
        (∀ s ∈ Ico 0 1, 0 < deriv y s) ∧ Tendsto (deriv y) (𝓝[<] 1) atTop := by rfl

/-- Embedding of a scalar profile `y : ℝ → ℝ` as a trajectory in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def albertiTraj (y : ℝ → ℝ) (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (y s)

theorem albertiTraj_def (y : ℝ → ℝ) :
    albertiTraj y = fun s ↦ EuclideanSpace.single 0 (y s) := by rfl

@[simp, grind =]
theorem albertiTraj_apply (y : ℝ → ℝ) (s : ℝ) :
    albertiTraj y s = EuclideanSpace.single 0 (y s) := by rfl

/-- Every Alberti profile is continuous on `[0, 1]`. -/
theorem IsAlbertiProfile.continuousOn {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    ContinuousOn y (Icc 0 1) :=
  uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ (isAlbertiProfile_iff.mp hy).1.continuousOn

/-- Every Alberti profile is differentiable at every point of `[0, 1)`. -/
theorem IsAlbertiProfile.differentiableAt {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {s : ℝ}
    (hs : s ∈ Ico 0 1) : DifferentiableAt ℝ y s := by
  by_contra hnd
  have hpos := (isAlbertiProfile_iff.mp hy).2.2.2.2.1 s hs
  simp [deriv_zero_of_not_differentiableAt hnd] at hpos

/-- Every Alberti profile has continuous classical derivative on `[0, 1)`. -/
theorem IsAlbertiProfile.continuousOn_deriv {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    ContinuousOn (deriv y) (Ico 0 1) := by
  have hcont_within : ContinuousOn (derivWithin y (Ico 0 1)) (Ico 0 1) :=
    (isAlbertiProfile_iff.mp hy).2.1.continuousOn_derivWithin (uniqueDiffOn_Ico 0 1) le_rfl
  refine hcont_within.congr fun s hs ↦ ?_
  exact ((hy.differentiableAt hs).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ico 0 1 s hs)).symm

/-- Every Alberti profile is strictly increasing on `[0, 1]`. -/
theorem IsAlbertiProfile.strictMonoOn {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    StrictMonoOn y (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hy.continuousOn ?_
  rw [interior_Icc]
  exact fun s hs ↦ (isAlbertiProfile_iff.mp hy).2.2.2.2.1 s (Ioo_subset_Ico_self hs)

/-- Every Alberti profile maps `[0, 1]` onto `[0, 1]`. -/
theorem IsAlbertiProfile.image_Icc {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    y '' Icc 0 1 = Icc 0 1 := by
  rcases isAlbertiProfile_iff.mp hy with ⟨-, -, hy0, hy1, -, -⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨hy0 ▸ hy.strictMonoOn.monotoneOn (left_mem_Icc.mpr zero_le_one) hs hs.1,
      hy1 ▸ hy.strictMonoOn.monotoneOn hs (right_mem_Icc.mpr zero_le_one) hs.2⟩
  · have himg := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hy.continuousOn
    simpa [hy0, hy1] using himg

/-- Every Alberti profile maps `[0, 1)` onto `[0, 1)`. -/
theorem IsAlbertiProfile.image_Ico {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    y '' Ico 0 1 = Ico 0 1 := by
  rcases isAlbertiProfile_iff.mp hy with ⟨-, -, hy0, hy1, -, -⟩
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨hy0 ▸ hy.strictMonoOn.monotoneOn (left_mem_Icc.mpr zero_le_one)
      (Ico_subset_Icc_self hs) hs.1,
      hy1 ▸ hy.strictMonoOn (Ico_subset_Icc_self hs) (right_mem_Icc.mpr zero_le_one) hs.2⟩
  · intro hz
    have hz_mem : z ∈ y '' Icc 0 1 := by rw [hy.image_Icc]; exact Ico_subset_Icc_self hz
    rcases hz_mem with ⟨s, hs, rfl⟩
    refine ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 fun h1 ↦ ?_⟩, rfl⟩
    subst h1
    exact hz.2.ne hy1

/-- Every Alberti profile restricts to a bijection of `[0, 1]` onto `[0, 1]`. -/
theorem IsAlbertiProfile.bijOn_Icc {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    BijOn y (Icc 0 1) (Icc 0 1) :=
  ⟨fun _ hs ↦ hy.image_Icc ▸ mem_image_of_mem y hs, hy.strictMonoOn.injOn, hy.image_Icc.ge⟩

/-- Every Alberti profile has derivative bounded below on `[0, 1)` by a positive constant. -/
theorem IsAlbertiProfile.exists_pos_le_deriv {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ico 0 1, c ≤ deriv y s := by
  rcases isAlbertiProfile_iff.mp hy with ⟨-, -, -, -, hpos, htend⟩
  have hev : {s : ℝ | 1 ≤ deriv y s} ∈ 𝓝[<] (1 : ℝ) := htend.eventually_ge_atTop 1
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hev
  set b := max (1 / 2 : ℝ) (1 - δ / 2)
  have hb0 : 0 ≤ b := le_trans (by norm_num) (le_max_left _ _)
  have hb1 : b < 1 := max_lt (by norm_num) (by linarith)
  have hcont_b : ContinuousOn (deriv y) (Icc 0 b) :=
    hy.continuousOn_deriv.mono (Icc_subset_Ico_right hb1)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hb0) hcont_b
  have hc_pos : 0 < min (deriv y s₀) 1 :=
    lt_min (hpos s₀ ⟨hs₀.1, hs₀.2.trans_lt hb1⟩) zero_lt_one
  refine ⟨min (deriv y s₀) 1, hc_pos, fun s hs ↦ ?_⟩
  rcases le_or_gt s b with hsb | hbs
  · exact (min_le_left _ _).trans (hmin ⟨hs.1, hsb⟩)
  · refine (min_le_right _ _).trans (hsub ⟨?_, hs.2⟩)
    have hgt : 1 - δ / 2 < s := (le_max_right _ _).trans_lt hbs
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hs.2])]
    linarith

/-- Every Alberti trajectory belongs to `W^{1,1}([0, 1]; ℝ¹)`. -/
theorem IsAlbertiProfile.memW1pInterval {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    MemW1pInterval 1 0 1 (albertiTraj y) := by
  have hac_y : AbsolutelyContinuousOnInterval y 0 1 := (isAlbertiProfile_iff.mp hy).1
  have hac : AbsolutelyContinuousOnInterval (albertiTraj y) 0 1 := by
    have heq : albertiTraj y = singleZeroCLM ∘ y :=
      funext fun s ↦ (singleZeroCLM_apply (y s)).symm
    rw [heq]
    exact singleZeroCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hac_y
  rw [memW1pInterval_iff, ENNReal.ofReal_one]
  refine ⟨hac, memLp_one_iff_integrable.mpr ?_⟩
  have hint_ioc : IntegrableOn (deriv (albertiTraj y)) (Ioc 0 1) volume :=
    hac.integrableOn_deriv_Ioc
  simpa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc] using hint_ioc

/-- Endpoint values and image of `albertiTraj y` for any Alberti profile `y`. -/
theorem IsAlbertiProfile.albertiTraj_zero {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    albertiTraj y 0 = 0 := by
  simp [(isAlbertiProfile_iff.mp hy).2.2.1]

theorem IsAlbertiProfile.albertiTraj_one {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    albertiTraj y 1 = EuclideanSpace.single 0 1 := by
  simp [(isAlbertiProfile_iff.mp hy).2.2.2.1]

theorem IsAlbertiProfile.image_albertiTraj {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    albertiTraj y '' Icc 0 1 = {w : EuclideanSpace ℝ (Fin 1) | w 0 ∈ Icc 0 1} := by
  ext w
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Set.mem_ofPred_eq, ← hy.image_Icc]
    exact ⟨s, hs, by simp⟩
  · intro hw
    rw [Set.mem_ofPred_eq, ← hy.image_Icc] at hw
    rcases hw with ⟨s, hs, hys⟩
    refine ⟨s, hs, ?_⟩
    rw [albertiTraj_apply, hys, single_zero_eval_zero]

/-- No Alberti trajectory is Lipschitz on `[0, 1]`. -/
theorem IsAlbertiProfile.not_isLipschitzCurveOn {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    ¬ IsLipschitzCurveOn 0 1 (albertiTraj y) := by
  intro hlip
  obtain ⟨K, hK⟩ := isLipschitzCurveOn_iff.mp hlip
  have htend := (isAlbertiProfile_iff.mp hy).2.2.2.2.2
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), (K : ℝ) + 1 ≤ deriv y s :=
    htend.eventually_ge_atTop ((K : ℝ) + 1)
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨s, hs_big, hs_ioo⟩ := (hev.and hmem).exists
  have hle : ‖deriv (albertiTraj y) s‖ ≤ K :=
    norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs_ioo.1 hs_ioo.2) hK
  rw [albertiTraj_def, deriv_single_zero, norm_fin1_eq_abs, single_zero_apply_zero] at hle
  have hpos := (isAlbertiProfile_iff.mp hy).2.2.2.2.1 s (Ioo_subset_Ico_self hs_ioo)
  rw [abs_of_pos hpos] at hle
  linarith

/-- The model Alberti scalar profile `y₀(s) = 1 - √(1 - s)` for `s ≤ 1`, extended constantly by
`1` for `s > 1`. -/
noncomputable def albertiScalar (s : ℝ) : ℝ :=
  if s ≤ 1 then 1 - Real.sqrt (1 - s) else 1

theorem albertiScalar_def :
    albertiScalar = fun s ↦ if s ≤ 1 then 1 - Real.sqrt (1 - s) else 1 := by rfl

@[simp, grind =]
theorem albertiScalar_apply (s : ℝ) :
    albertiScalar s = if s ≤ 1 then 1 - Real.sqrt (1 - s) else 1 := by rfl

theorem albertiScalar_zero : albertiScalar 0 = 0 := by simp

theorem albertiScalar_one : albertiScalar 1 = 1 := by simp

/-- The model Alberti trajectory `s ↦ (1 - √(1 - s)) e₀` in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def albertiCurve (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (albertiScalar s)

theorem albertiCurve_def :
    albertiCurve = fun s ↦ EuclideanSpace.single 0 (albertiScalar s) := by rfl

@[simp, grind =]
theorem albertiCurve_apply (s : ℝ) :
    albertiCurve s = EuclideanSpace.single 0 (albertiScalar s) := by rfl

theorem albertiCurve_eq_albertiTraj : albertiCurve = albertiTraj albertiScalar := by rfl

theorem albertiCurve_zero : albertiCurve 0 = 0 := by simp

theorem albertiCurve_one : albertiCurve 1 = EuclideanSpace.single 0 1 := by simp

/-- For every `s < 1`, `albertiScalar` has derivative `1 / (2 * √(1 - s))` at `s`. -/
theorem hasDerivAt_albertiScalar_of_lt_one {s : ℝ} (hs : s < 1) :
    HasDerivAt albertiScalar (1 / (2 * Real.sqrt (1 - s))) s := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) s := (hasDerivAt_id' s).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (1 - τ)) (-1 / (2 * Real.sqrt (1 - s))) s :=
    h1.sqrt (sub_ne_zero.mpr hs.ne')
  have h3 : HasDerivAt (fun τ : ℝ ↦ 1 - Real.sqrt (1 - τ)) (1 / (2 * Real.sqrt (1 - s))) s := by
    have := h2.const_sub (1 : ℝ)
    have heq : -(-1 / (2 * Real.sqrt (1 - s))) = 1 / (2 * Real.sqrt (1 - s)) := by ring
    rwa [heq] at this
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hs] with τ hτ
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hτ.le).elim

/-- Closed form for `deriv albertiScalar s` on `(-∞, 1)`. -/
theorem deriv_albertiScalar_of_lt_one {s : ℝ} (hs : s < 1) :
    deriv albertiScalar s = 1 / (2 * Real.sqrt (1 - s)) :=
  (hasDerivAt_albertiScalar_of_lt_one hs).deriv

theorem deriv_albertiScalar_zero : deriv albertiScalar 0 = 1 / 2 := by
  rw [deriv_albertiScalar_of_lt_one zero_lt_one]
  norm_num

/-- `deriv albertiScalar` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_deriv_albertiScalar : StrictMonoOn (deriv albertiScalar) (Ico 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [deriv_albertiScalar_of_lt_one hs₁.2, deriv_albertiScalar_of_lt_one hs₂.2]
  have hpos₂ : 0 < 2 * Real.sqrt (1 - s₂) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hs₂.2))
  have hsqrt_lt : 2 * Real.sqrt (1 - s₂) < 2 * Real.sqrt (1 - s₁) :=
    mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (sub_pos.mpr hs₂.2).le (by linarith)) two_pos
  exact one_div_lt_one_div_of_lt hpos₂ hsqrt_lt

/-- The model curve `albertiScalar` satisfies `IsAlbertiProfile`. -/
theorem isAlbertiProfile_albertiScalar : IsAlbertiProfile albertiScalar := by
  rw [isAlbertiProfile_iff]
  refine ⟨?_, ?_, albertiScalar_zero, albertiScalar_one, ?_, ?_⟩
  · have hcont : ContinuousOn albertiScalar (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      refine ContinuousOn.congr (f := fun s ↦ 1 - Real.sqrt (1 - s)) ?_ fun s hs ↦ ?_
      · exact continuousOn_const.sub (Real.continuous_sqrt.comp (continuous_const.sub
          continuous_id)).continuousOn
      · exact ite_eq_left_iff.mpr fun h ↦ (h hs.2).elim
    have hint_rpow : IntervalIntegrable (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hint_sub : IntervalIntegrable (fun s : ℝ ↦ (1 - s) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      simpa using (hint_rpow.comp_sub_left 1).symm
    have hint : IntervalIntegrable (fun s : ℝ ↦ 1 / (2 * Real.sqrt (1 - s))) volume 0 1 := by
      refine (hint_sub.const_mul (1 / 2 : ℝ)).congr_ae ?_
      rw [Filter.EventuallyEq, uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        ae_restrict_iff' measurableSet_Ioc]
      have hne1 : ∀ᵐ s : ℝ, s ≠ 1 := ae_iff.mpr (by simp)
      filter_upwards [hne1] with s hs1 hs
      have hpos : 0 < 1 - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hs1)
      rw [Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
      ring
    exact hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      (fun s hs ↦ hasDerivAt_albertiScalar_of_lt_one (by simpa using hs.1.2)) hint
  · have hc1_open : ContDiffOn ℝ 1 (fun s : ℝ ↦ 1 - Real.sqrt (1 - s)) (Iio 1) := by
      refine contDiffOn_const.sub ?_
      intro s hs
      exact (ContDiffAt.sqrt (contDiffAt_const.sub contDiffAt_id)
        (sub_ne_zero.mpr (mem_Iio.mp hs).ne')).contDiffWithinAt
    refine (hc1_open.congr ?_).mono Ico_subset_Iio_self
    intro s hs
    exact ite_eq_left_iff.mpr fun h ↦ (h (mem_Iio.mp hs).le).elim
  · intro s hs
    rw [deriv_albertiScalar_of_lt_one hs.2]
    exact one_div_pos.mpr (mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hs.2)))
  · rw [Filter.tendsto_atTop]
    intro b
    rcases le_or_gt b 0 with hb | hb
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [deriv_albertiScalar_of_lt_one hs]
      exact hb.trans (one_div_pos.mpr
        (mul_pos two_pos (Real.sqrt_pos.mpr (sub_pos.mpr hs)))).le
    · have hδ : 0 < 1 / (4 * (b + 1) ^ 2) := by positivity
      filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - 1 / (4 * (b + 1) ^ 2) < 1)] with s hs
      have hs_lt : s < 1 := hs.2
      rw [deriv_albertiScalar_of_lt_one hs_lt]
      have hsub_pos : 0 < 1 - s := sub_pos.mpr hs_lt
      have hsub_lt : 1 - s < (1 / (2 * (b + 1))) ^ 2 := by
        have heq : (1 / (2 * (b + 1))) ^ 2 = 1 / (4 * (b + 1) ^ 2) := by field_simp; ring
        linarith [hs.1]
      have hsqrt_lt : Real.sqrt (1 - s) < 1 / (2 * (b + 1)) :=
        calc
          Real.sqrt (1 - s) < Real.sqrt ((1 / (2 * (b + 1))) ^ 2) :=
            Real.sqrt_lt_sqrt hsub_pos.le hsub_lt
          _ = 1 / (2 * (b + 1)) := Real.sqrt_sq (by positivity)
      have hden_lt : 2 * Real.sqrt (1 - s) < 1 / (b + 1) := by
        have : 2 * (1 / (2 * (b + 1))) = 1 / (b + 1) := by field_simp
        linarith
      have hden_pos : 0 < 2 * Real.sqrt (1 - s) :=
        mul_pos two_pos (Real.sqrt_pos.mpr hsub_pos)
      have hgt : b + 1 < 1 / (2 * Real.sqrt (1 - s)) := by
        have := one_div_lt_one_div_of_lt hden_pos hden_lt
        simpa [one_div_one_div] using this
      linarith

/-- `albertiCurve` belongs to `W^{1,1}([0, 1]; ℝ¹)`. -/
theorem memW1pInterval_albertiCurve : MemW1pInterval 1 0 1 albertiCurve :=
  albertiCurve_eq_albertiTraj ▸ isAlbertiProfile_albertiScalar.memW1pInterval

/-- `albertiCurve` is not Lipschitz on `[0, 1]`. -/
theorem not_isLipschitzCurveOn_albertiCurve : ¬ IsLipschitzCurveOn 0 1 albertiCurve :=
  albertiCurve_eq_albertiTraj ▸ isAlbertiProfile_albertiScalar.not_isLipschitzCurveOn

end AlbertiProfile

/-! ### 2. Inverse-Slope Barrier, Both Lagrangians, Semicontinuity, and Convexity -/

section AlbertiLagrangian

/-- For any Alberti profile `y`, `Function.invFunOn y (Icc 0 1)` is a two-sided inverse to `y` on
`[0, 1]`. -/
theorem IsAlbertiProfile.invOn_invFunOn {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    InvOn (Function.invFunOn y (Icc 0 1)) y (Icc 0 1) (Icc 0 1) :=
  hy.bijOn_Icc.invOn_invFunOn

theorem IsAlbertiProfile.invFunOn_mem_Icc {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {z : ℝ}
    (hz : z ∈ Icc 0 1) : Function.invFunOn y (Icc 0 1) z ∈ Icc 0 1 :=
  Function.invFunOn_mem (hy.bijOn_Icc.surjOn hz)

theorem IsAlbertiProfile.invFunOn_zero {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    Function.invFunOn y (Icc 0 1) 0 = 0 := by
  have h := hy.invOn_invFunOn.1 (left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  rwa [(isAlbertiProfile_iff.mp hy).2.2.1] at h

theorem IsAlbertiProfile.invFunOn_one {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    Function.invFunOn y (Icc 0 1) 1 = 1 := by
  have h := hy.invOn_invFunOn.1 (right_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1))
  rwa [(isAlbertiProfile_iff.mp hy).2.2.2.1] at h

theorem IsAlbertiProfile.strictMonoOn_invFunOn {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    StrictMonoOn (Function.invFunOn y (Icc 0 1)) (Icc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hlt
  have hs₁ := hy.invFunOn_mem_Icc hz₁
  have hs₂ := hy.invFunOn_mem_Icc hz₂
  by_contra! hge
  have hle_y : y (Function.invFunOn y (Icc 0 1) z₂) ≤ y (Function.invFunOn y (Icc 0 1) z₁) :=
    hy.strictMonoOn.monotoneOn hs₂ hs₁ hge
  rw [hy.invOn_invFunOn.2 hz₂, hy.invOn_invFunOn.2 hz₁] at hle_y
  linarith

theorem IsAlbertiProfile.invFunOn_mem_Ico {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {z : ℝ}
    (hz : z ∈ Ico 0 1) : Function.invFunOn y (Icc 0 1) z ∈ Ico 0 1 := by
  have hmem := hy.invFunOn_mem_Icc (Ico_subset_Icc_self hz)
  refine ⟨hmem.1, ?_⟩
  have hlt := hy.strictMonoOn_invFunOn (Ico_subset_Icc_self hz)
    (right_mem_Icc.mpr zero_le_one) hz.2
  rwa [hy.invFunOn_one] at hlt

theorem IsAlbertiProfile.invFunOn_mem_Ioo {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {z : ℝ}
    (hz : z ∈ Ioo 0 1) : Function.invFunOn y (Icc 0 1) z ∈ Ioo 0 1 := by
  refine ⟨?_, (hy.invFunOn_mem_Ico (Ioo_subset_Ico_self hz)).2⟩
  have hlt := hy.strictMonoOn_invFunOn (left_mem_Icc.mpr zero_le_one)
    (Ioo_subset_Icc_self hz) hz.1
  rwa [hy.invFunOn_zero] at hlt

theorem IsAlbertiProfile.continuousOn_invFunOn {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    ContinuousOn (Function.invFunOn y (Icc 0 1)) (Icc 0 1) := by
  let e : Icc (0 : ℝ) 1 ≃ Icc (0 : ℝ) 1 :=
    { toFun := fun x ↦ ⟨y x, hy.bijOn_Icc.mapsTo x.2⟩
      invFun := fun z ↦ ⟨Function.invFunOn y (Icc 0 1) z, hy.invFunOn_mem_Icc z.2⟩
      left_inv := fun x ↦ Subtype.ext (hy.invOn_invFunOn.1 x.2)
      right_inv := fun z ↦ Subtype.ext (hy.invOn_invFunOn.2 z.2) }
  have he_cont : Continuous e :=
    Continuous.subtype_mk (hy.continuousOn.comp_continuous continuous_subtype_val Subtype.prop) _
  have : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hsymm : Continuous e.symm := he_cont.homeoOfEquivCompactToT2.symm.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hsymm)

/-- The inverse-slope velocity barrier `q(z) = y'(y⁻¹(z))` associated with a profile `y`. -/
noncomputable def albertiSlope (y : ℝ → ℝ) (z : ℝ) : ℝ :=
  deriv y (Function.invFunOn y (Icc 0 1) z)

theorem albertiSlope_def (y : ℝ → ℝ) :
    albertiSlope y = fun z ↦ deriv y (Function.invFunOn y (Icc 0 1) z) := by
  rfl

@[simp, grind =]
theorem albertiSlope_apply (y : ℝ → ℝ) (z : ℝ) :
    albertiSlope y z = deriv y (Function.invFunOn y (Icc 0 1) z) := by
  rfl

theorem IsAlbertiProfile.albertiSlope_apply_eq {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {s : ℝ}
    (hs : s ∈ Icc 0 1) : albertiSlope y (y s) = deriv y s := by
  rw [albertiSlope_apply, hy.invOn_invFunOn.1 hs]

theorem IsAlbertiProfile.albertiSlope_zero {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    albertiSlope y 0 = deriv y 0 := by
  rw [albertiSlope_apply, hy.invFunOn_zero]

theorem IsAlbertiProfile.albertiSlope_pos {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {z : ℝ}
    (hz : z ∈ Ico 0 1) : 0 < albertiSlope y z :=
  (isAlbertiProfile_iff.mp hy).2.2.2.2.1 _ (hy.invFunOn_mem_Ico hz)

theorem IsAlbertiProfile.continuousOn_albertiSlope {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    ContinuousOn (albertiSlope y) (Ico 0 1) :=
  hy.continuousOn_deriv.comp (hy.continuousOn_invFunOn.mono Ico_subset_Icc_self)
    fun _ hz ↦ hy.invFunOn_mem_Ico hz

theorem IsAlbertiProfile.tendsto_albertiSlope {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    Tendsto (albertiSlope y) (𝓝[<] 1) atTop := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hcont1 : ContinuousWithinAt (Function.invFunOn y (Icc 0 1)) (Icc 0 1) 1 :=
    hy.continuousOn_invFunOn 1 h1
  have hnhds : Tendsto (Function.invFunOn y (Icc 0 1)) (𝓝[<] 1) (𝓝 1) := by
    have hsub : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with z hz
      exact Ioo_subset_Icc_self hz
    simpa [hy.invFunOn_one] using hcont1.tendsto.mono_left hsub
  have hlt1 : ∀ᶠ z in 𝓝[<] (1 : ℝ), Function.invFunOn y (Icc 0 1) z ∈ Iio (1 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with z hz
    exact (hy.invFunOn_mem_Ico (Ioo_subset_Ico_self hz)).2
  have htend_inv : Tendsto (Function.invFunOn y (Icc 0 1)) (𝓝[<] 1) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hnhds, hlt1⟩
  exact (isAlbertiProfile_iff.mp hy).2.2.2.2.2.comp htend_inv

/-- Explicit inverse of `albertiScalar` on `[0, 1]`. -/
theorem invFunOn_albertiScalar {z : ℝ} (hz : z ∈ Icc 0 1) :
    Function.invFunOn albertiScalar (Icc 0 1) z = 1 - (1 - z) ^ 2 := by
  have hs_mem : 1 - (1 - z) ^ 2 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by nlinarith [sq_nonneg (1 - z)]⟩
    have hle : (1 - z) ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    linarith
  have heval : albertiScalar (1 - (1 - z) ^ 2) = z := by
    rw [albertiScalar_apply, ite_eq_left_iff.mpr fun h ↦ (h hs_mem.2).elim]
    have hsub : 1 - (1 - (1 - z) ^ 2) = (1 - z) ^ 2 := by ring
    rw [hsub, Real.sqrt_sq (sub_nonneg.mpr hz.2)]
    ring
  conv_lhs => rw [← heval]
  exact isAlbertiProfile_albertiScalar.invOn_invFunOn.1 hs_mem

/-- Explicit closed form `q(z) = 1 / (2 (1 - z))` for `albertiSlope albertiScalar` on `[0, 1)`. -/
theorem albertiSlope_albertiScalar :
    ∀ z ∈ Ico 0 1, albertiSlope albertiScalar z = 1 / (2 * (1 - z)) := by
  intro z hz
  rw [albertiSlope_apply, invFunOn_albertiScalar (Ico_subset_Icc_self hz)]
  have hpos : 0 < 1 - z := sub_pos.mpr hz.2
  have hlt : 1 - (1 - z) ^ 2 < 1 := by nlinarith [sq_pos_of_pos hpos]
  rw [deriv_albertiScalar_of_lt_one hlt]
  have hsub : 1 - (1 - (1 - z) ^ 2) = (1 - z) ^ 2 := by ring
  rw [hsub, Real.sqrt_sq hpos.le]

/-- Printed open-right-endpoint Alberti Lagrangian factor: `0` when `z ∈ [0, 1)` and
`v ≤ q(z)`, and `⊤` otherwise. -/
noncomputable def albertiLagStrict (y : ℝ → ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  if ω.2.1 0 ∈ Ico 0 1 ∧ ω.2.2 0 ≤ albertiSlope y (ω.2.1 0) then 0 else ⊤

theorem albertiLagStrict_def (y : ℝ → ℝ) :
    albertiLagStrict y = fun ω ↦
      if ω.2.1 0 ∈ Ico 0 1 ∧ ω.2.2 0 ≤ albertiSlope y (ω.2.1 0) then 0 else ⊤ := by
  rfl

@[simp, grind =]
theorem albertiLagStrict_apply (y : ℝ → ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    albertiLagStrict y ω =
      if ω.2.1 0 ∈ Ico 0 1 ∧ ω.2.2 0 ≤ albertiSlope y (ω.2.1 0) then 0 else ⊤ := by
  rfl

/-- Closed-domain lower-semicontinuous Alberti Lagrangian factor: `0` when either `z ∈ [0, 1)`
with `v ≤ q(z)` or `z = 1`, and `⊤` otherwise. -/
noncomputable def albertiLag (y : ℝ → ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  if (ω.2.1 0 ∈ Ico 0 1 ∧ ω.2.2 0 ≤ albertiSlope y (ω.2.1 0)) ∨ ω.2.1 0 = 1 then 0 else ⊤

theorem albertiLag_def (y : ℝ → ℝ) :
    albertiLag y = fun ω ↦
      if (ω.2.1 0 ∈ Ico 0 1 ∧ ω.2.2 0 ≤ albertiSlope y (ω.2.1 0)) ∨ ω.2.1 0 = 1 then 0 else ⊤ := by
  rfl

@[simp, grind =]
theorem albertiLag_apply (y : ℝ → ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    albertiLag y ω =
      if (ω.2.1 0 ∈ Ico 0 1 ∧ ω.2.2 0 ≤ albertiSlope y (ω.2.1 0)) ∨ ω.2.1 0 = 1 then 0
      else ⊤ := by
  rfl

/-- Constant unit weight factor `Ψ ≡ 1` for Alberti's autonomous functional. -/
noncomputable def albertiPsi (_ : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ≥0∞ :=
  1

theorem albertiPsi_def : albertiPsi = fun _ ↦ (1 : ℝ≥0∞) := by
  rfl

@[simp, grind =]
theorem albertiPsi_apply (p : ℝ × EuclideanSpace ℝ (Fin 1)) : albertiPsi p = 1 := by
  rfl

/-- Pointwise dominance `albertiLag y ω ≤ albertiLagStrict y ω`. -/
theorem albertiLag_le_albertiLagStrict (y : ℝ → ℝ)
    (ω : ℝ × EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    albertiLag y ω ≤ albertiLagStrict y ω := by
  rw [albertiLag_apply, albertiLagStrict_apply]
  by_cases h : ω.2.1 0 ∈ Ico 0 1 ∧ ω.2.2 0 ≤ albertiSlope y (ω.2.1 0)
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inl h)).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    exact le_top

private lemma isClosed_stateVelDom_albertiLag {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    IsClosed {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      (p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)) ∨ p.1 0 = 1} := by
  refine IsSeqClosed.isClosed fun pSeq p hp_mem hp_tend ↦ ?_
  have hz_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.1 0) :=
    evalZeroCLM.continuous.comp continuous_fst
  have hv_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ q.2 0) :=
    evalZeroCLM.continuous.comp continuous_snd
  have hz_tend : Tendsto (fun k ↦ (pSeq k).1 0) atTop (𝓝 (p.1 0)) :=
    (hz_cont.tendsto p).comp hp_tend
  have hv_tend : Tendsto (fun k ↦ (pSeq k).2 0) atTop (𝓝 (p.2 0)) :=
    (hv_cont.tendsto p).comp hp_tend
  have hz_icc_seq : ∀ k, (pSeq k).1 0 ∈ Icc (0 : ℝ) 1 := by
    intro k
    rcases hp_mem k with ⟨hico, -⟩ | heq1
    · exact Ico_subset_Icc_self hico
    · simp [heq1]
  have hz_icc : p.1 0 ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hz_tend (Filter.Eventually.of_forall hz_icc_seq)
  rcases eq_or_lt_of_le hz_icc.2 with heq1 | hlt1
  · exact Or.inr heq1
  · have hp_ico : p.1 0 ∈ Ico (0 : ℝ) 1 := ⟨hz_icc.1, hlt1⟩
    refine Or.inl ⟨hp_ico, ?_⟩
    have hev_lt : ∀ᶠ k in atTop, (pSeq k).1 0 < 1 := hz_tend.eventually (Iio_mem_nhds hlt1)
    have hev_ico : ∀ᶠ k in atTop, (pSeq k).1 0 ∈ Ico (0 : ℝ) 1 := by
      filter_upwards [hev_lt] with k hk
      exact ⟨(hz_icc_seq k).1, hk⟩
    have hev_le : ∀ᶠ k in atTop, (pSeq k).2 0 ≤ albertiSlope y ((pSeq k).1 0) := by
      filter_upwards [hev_lt] with k hk
      rcases hp_mem k with ⟨-, hle⟩ | heq
      · exact hle
      · linarith
    have hq_tend : Tendsto (fun k ↦ albertiSlope y ((pSeq k).1 0)) atTop
        (𝓝 (albertiSlope y (p.1 0))) := by
      have hwithin : Tendsto (fun k ↦ (pSeq k).1 0) atTop (𝓝[Ico 0 1] (p.1 0)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hz_tend, hev_ico⟩
      exact (hy.continuousOn_albertiSlope (p.1 0) hp_ico).tendsto.comp hwithin
    exact le_of_tendsto_of_tendsto hv_tend hq_tend hev_le

/-- The state-velocity domain of `albertiLag y` is the closure in `ℝ¹ × ℝ¹` of the strict domain
of `albertiLagStrict y`. -/
theorem closure_stateVelDom_albertiLagStrict_eq {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    closure {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)} =
    {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      (p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)) ∨ p.1 0 = 1} := by
  refine Subset.antisymm
    (closure_minimal (fun _ hp ↦ Or.inl hp) (isClosed_stateVelDom_albertiLag hy)) ?_
  rintro ⟨z, v⟩ (h | hz1)
  · exact subset_closure h
  · rw [mem_closure_iff_seq_limit]
    let zSeq : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ EuclideanSpace.single 0 (1 - 1 / ((k : ℝ) + 2))
    have hz_tend_real : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    have hz_lt : ∀ k : ℕ, 1 - 1 / ((k : ℝ) + 2) ∈ Ico (0 : ℝ) 1 := fun k ↦ by
      have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
      have hdiv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
      exact ⟨by linarith, by linarith⟩
    have hwithin : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz_tend_real, Filter.Eventually.of_forall fun k ↦ (hz_lt k).2⟩
    have hq_top : Tendsto (fun k : ℕ ↦ albertiSlope y (1 - 1 / ((k : ℝ) + 2))) atTop atTop :=
      hy.tendsto_albertiSlope.comp hwithin
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hq_top.eventually_ge_atTop (v 0))
    refine ⟨fun k ↦ (zSeq (k + N), v), fun k ↦ ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, zSeq, single_zero_apply_zero]
      exact ⟨hz_lt (k + N), hN (k + N) (Nat.le_add_left N k)⟩
    · have hz_eq : z = singleZeroCLM 1 := by
        rw [singleZeroCLM_apply, ← single_zero_eval_zero z, hz1]
      have hfn_eq : (fun k ↦ zSeq (k + N)) =
          singleZeroCLM ∘ fun k : ℕ ↦ 1 - 1 / (((k + N : ℕ) : ℝ) + 2) :=
        funext fun k ↦ (singleZeroCLM_apply _).symm
      rw [hz_eq, Prod.tendsto_iff, hfn_eq]
      exact ⟨(singleZeroCLM.continuous.tendsto 1).comp
        (hz_tend_real.comp (tendsto_add_atTop_nat N)), tendsto_const_nhds⟩

/-- The printed strict Lagrangian `albertiLagStrict y (s, ·, ·)` is NOT lower semicontinuous on
`ℝ¹ × ℝ¹`: along `z_k = 1 - 1 / (k + 2) → 1` and `v_k = 0`, `albertiLagStrict = 0` while its value
at `(1, 0)` is `⊤`. -/
theorem not_lowerSemicontinuous_albertiLagStrict {y : ℝ → ℝ} (hy : IsAlbertiProfile y) (s : ℝ) :
    ¬ LowerSemicontinuous
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        albertiLagStrict y (s, p.1, p.2)) := by
  intro hlsc
  have hclosed := lowerSemicontinuous_iff_isClosed_preimage.mp hlsc 0
  have hsub : {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)} ⊆
      (fun p ↦ albertiLagStrict y (s, p.1, p.2)) ⁻¹' Iic 0 := fun p hp ↦ by
    change albertiLagStrict y (s, p.1, p.2) ≤ 0
    rw [albertiLagStrict_apply, ite_eq_left_iff.mpr fun hc ↦ (hc (by exact hp)).elim]
  have hmem : ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
      (0 : EuclideanSpace ℝ (Fin 1))) ∈
      closure {p | p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)} := by
    rw [closure_stateVelDom_albertiLagStrict_eq hy]
    exact Or.inr (by simp)
  have hlim := closure_minimal hsub hclosed hmem
  simp at hlim

/-- The closed-domain Lagrangian `albertiLag y (s, ·, ·)` is lower semicontinuous on `ℝ¹ × ℝ¹`. -/
theorem lowerSemicontinuous_albertiLag {y : ℝ → ℝ} (hy : IsAlbertiProfile y) (s : ℝ) :
    LowerSemicontinuous
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        albertiLag y (s, p.1, p.2)) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  rcases eq_or_ne a ⊤ with rfl | hne
  · simp [isClosed_univ]
  · have hpre :
        (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
          albertiLag y (s, p.1, p.2)) ⁻¹' Iic a =
        {p | (p.1 0 ∈ Ico 0 1 ∧ p.2 0 ≤ albertiSlope y (p.1 0)) ∨ p.1 0 = 1} := by
      ext p
      simp only [mem_preimage, mem_Iic, albertiLag_apply, Set.mem_ofPred_eq]
      split_ifs with h
      · exact iff_of_true zero_le h
      · exact iff_of_false (fun htop ↦ hne (top_unique htop)) h
    rw [hpre]
    exact isClosed_stateVelDom_albertiLag hy

/-- Convexity of `v ↦ albertiLag y (s, z, v)` on `ℝ¹`. -/
theorem convexOn_vel_albertiLag (y : ℝ → ℝ) (s : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ConvexOn ℝ≥0 univ (fun v ↦ albertiLag y (s, z, v)) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain rfl : b = 1 := by simpa using hab
    simp
  · rcases eq_or_ne b 0 with rfl | hb0
    · obtain rfl : a = 1 := by simpa using hab
      simp
    · by_cases hv₁ : (z 0 ∈ Ico 0 1 ∧ v₁ 0 ≤ albertiSlope y (z 0)) ∨ z 0 = 1
      · by_cases hv₂ : (z 0 ∈ Ico 0 1 ∧ v₂ 0 ≤ albertiSlope y (z 0)) ∨ z 0 = 1
        · have hcomb : (z 0 ∈ Ico 0 1 ∧ (a • v₁ + b • v₂) 0 ≤ albertiSlope y (z 0)) ∨
              z 0 = 1 := by
            rcases eq_or_ne (z 0) 1 with hz1 | hzne1
            · exact Or.inr hz1
            · rcases hv₁ with ⟨hz_ico, hle₁⟩ | hz1
              · rcases hv₂ with ⟨-, hle₂⟩ | hz1
                · refine Or.inl ⟨hz_ico, ?_⟩
                  have hval : (a • v₁ + b • v₂) 0 = (a : ℝ) * v₁ 0 + (b : ℝ) * v₂ 0 := by
                    simp [NNReal.smul_def]
                  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
                  have h1 : (a : ℝ) * v₁ 0 ≤ (a : ℝ) * albertiSlope y (z 0) :=
                    mul_le_mul_of_nonneg_left hle₁ a.coe_nonneg
                  have h2 : (b : ℝ) * v₂ 0 ≤ (b : ℝ) * albertiSlope y (z 0) :=
                    mul_le_mul_of_nonneg_left hle₂ b.coe_nonneg
                  have hsum : (a : ℝ) * albertiSlope y (z 0) + (b : ℝ) * albertiSlope y (z 0) =
                      albertiSlope y (z 0) := by
                    calc
                      (a : ℝ) * albertiSlope y (z 0) + (b : ℝ) * albertiSlope y (z 0)
                        = ((a : ℝ) + (b : ℝ)) * albertiSlope y (z 0) := by ring
                      _ = albertiSlope y (z 0) := by rw [hab_r, one_mul]
                  linarith
                · exact (hzne1 hz1).elim
              · exact (hzne1 hz1).elim
          change albertiLag y (s, z, a • v₁ + b • v₂) ≤
            a • albertiLag y (s, z, v₁) + b • albertiLag y (s, z, v₂)
          rw [albertiLag_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hcomb).elim]
          exact zero_le
        · have hv₂_top : albertiLag y (s, z, v₂) = ⊤ := by
            rw [albertiLag_apply, ite_eq_right_iff.mpr fun hc ↦ (hv₂ hc).elim]
          change albertiLag y (s, z, a • v₁ + b • v₂) ≤
            a • albertiLag y (s, z, v₁) + b • albertiLag y (s, z, v₂)
          rw [hv₂_top, ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul,
            ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb0), add_top]
          exact le_top
      · have hv₁_top : albertiLag y (s, z, v₁) = ⊤ := by
          rw [albertiLag_apply, ite_eq_right_iff.mpr fun hc ↦ (hv₁ hc).elim]
        change albertiLag y (s, z, a • v₁ + b • v₂) ≤
          a • albertiLag y (s, z, v₁) + b • albertiLag y (s, z, v₂)
        rw [hv₁_top, ENNReal.smul_def, smul_eq_mul,
          ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha0), top_add]
        exact le_top

/-- Convexity of `v ↦ albertiLagStrict y (s, z, v)` on `ℝ¹`. -/
theorem convexOn_vel_albertiLagStrict (y : ℝ → ℝ) (s : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ConvexOn ℝ≥0 univ (fun v ↦ albertiLagStrict y (s, z, v)) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b _ _ hab ↦ ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · obtain rfl : b = 1 := by simpa using hab
    simp
  · rcases eq_or_ne b 0 with rfl | hb0
    · obtain rfl : a = 1 := by simpa using hab
      simp
    · by_cases hv₁ : z 0 ∈ Ico 0 1 ∧ v₁ 0 ≤ albertiSlope y (z 0)
      · by_cases hv₂ : z 0 ∈ Ico 0 1 ∧ v₂ 0 ≤ albertiSlope y (z 0)
        · have hcomb : z 0 ∈ Ico 0 1 ∧ (a • v₁ + b • v₂) 0 ≤ albertiSlope y (z 0) := by
            refine ⟨hv₁.1, ?_⟩
            have hval : (a • v₁ + b • v₂) 0 = (a : ℝ) * v₁ 0 + (b : ℝ) * v₂ 0 := by
              simp [NNReal.smul_def]
            have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
            have h1 : (a : ℝ) * v₁ 0 ≤ (a : ℝ) * albertiSlope y (z 0) :=
              mul_le_mul_of_nonneg_left hv₁.2 a.coe_nonneg
            have h2 : (b : ℝ) * v₂ 0 ≤ (b : ℝ) * albertiSlope y (z 0) :=
              mul_le_mul_of_nonneg_left hv₂.2 b.coe_nonneg
            have hsum : (a : ℝ) * albertiSlope y (z 0) + (b : ℝ) * albertiSlope y (z 0) =
                albertiSlope y (z 0) := by
              calc
                (a : ℝ) * albertiSlope y (z 0) + (b : ℝ) * albertiSlope y (z 0)
                  = ((a : ℝ) + (b : ℝ)) * albertiSlope y (z 0) := by ring
                _ = albertiSlope y (z 0) := by rw [hab_r, one_mul]
            linarith
          change albertiLagStrict y (s, z, a • v₁ + b • v₂) ≤
            a • albertiLagStrict y (s, z, v₁) + b • albertiLagStrict y (s, z, v₂)
          rw [albertiLagStrict_apply, ite_eq_left_iff.mpr fun hc ↦ (hc hcomb).elim]
          exact zero_le
        · have hv₂_top : albertiLagStrict y (s, z, v₂) = ⊤ := by
            rw [albertiLagStrict_apply, ite_eq_right_iff.mpr fun hc ↦ (hv₂ hc).elim]
          change albertiLagStrict y (s, z, a • v₁ + b • v₂) ≤
            a • albertiLagStrict y (s, z, v₁) + b • albertiLagStrict y (s, z, v₂)
          rw [hv₂_top, ENNReal.smul_def, smul_eq_mul, ENNReal.smul_def, smul_eq_mul,
            ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hb0), add_top]
          exact le_top
      · have hv₁_top : albertiLagStrict y (s, z, v₁) = ⊤ := by
          rw [albertiLagStrict_apply, ite_eq_right_iff.mpr fun hc ↦ (hv₁ hc).elim]
        change albertiLagStrict y (s, z, a • v₁ + b • v₂) ≤
          a • albertiLagStrict y (s, z, v₁) + b • albertiLagStrict y (s, z, v₂)
        rw [hv₁_top, ENNReal.smul_def, smul_eq_mul,
          ENNReal.mul_top (ENNReal.coe_ne_zero.mpr ha0), top_add]
        exact le_top

/-- Every Alberti trajectory has zero energy under `albertiLagStrict y`. -/
theorem factoredEnergy_albertiLagStrict_albertiTraj {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    factoredEnergy 0 1 (albertiLagStrict y) albertiPsi (albertiTraj y) = 0 := by
  rw [factoredEnergy_apply, setLIntegral_congr Ico_ae_eq_Icc.symm]
  have hzero : ∀ s ∈ Ico (0 : ℝ) 1,
      albertiLagStrict y (s, albertiTraj y s, deriv (albertiTraj y) s) *
        albertiPsi (s, albertiTraj y s) = 0 := by
    intro s hs
    have hy_ico : y s ∈ Ico (0 : ℝ) 1 := hy.image_Ico ▸ mem_image_of_mem y hs
    have hslope : albertiSlope y (y s) = deriv y s :=
      hy.albertiSlope_apply_eq (Ico_subset_Icc_self hs)
    rw [albertiTraj_def, deriv_single_zero, albertiLagStrict_apply, albertiPsi_apply, mul_one,
      single_zero_apply_zero, single_zero_apply_zero, hslope]
    exact ite_eq_left_iff.mpr fun hc ↦ (hc ⟨hy_ico, le_rfl⟩).elim
  rw [setLIntegral_congr_fun measurableSet_Ico hzero, lintegral_zero]

/-- Every Alberti trajectory has zero energy under `albertiLag y`. -/
theorem factoredEnergy_albertiLag_albertiTraj {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    factoredEnergy 0 1 (albertiLag y) albertiPsi (albertiTraj y) = 0 := by
  refine le_antisymm ?_ zero_le
  rw [← factoredEnergy_albertiLagStrict_albertiTraj hy, factoredEnergy_apply, factoredEnergy_apply]
  refine lintegral_mono fun s ↦ ?_
  gcongr
  exact albertiLag_le_albertiLagStrict y _

theorem factoredEnergy_albertiLagStrict_albertiCurve :
    factoredEnergy 0 1 (albertiLagStrict albertiScalar) albertiPsi albertiCurve = 0 :=
  albertiCurve_eq_albertiTraj ▸
    factoredEnergy_albertiLagStrict_albertiTraj isAlbertiProfile_albertiScalar

theorem factoredEnergy_albertiLag_albertiCurve :
    factoredEnergy 0 1 (albertiLag albertiScalar) albertiPsi albertiCurve = 0 :=
  albertiCurve_eq_albertiTraj ▸
    factoredEnergy_albertiLag_albertiTraj isAlbertiProfile_albertiScalar

end AlbertiLagrangian

/-! ### 3. Part a) — Infinite Lipschitz Energy and Occurrence of the Lavrentiev Phenomenon -/

section LavrentievOccurrence

private lemma hasDerivAt_of_continuousAt_of_tendsto_deriv {f g : ℝ → ℝ} {x₀ L : ℝ}
    (hcont : ContinuousAt f x₀) (hdiff : ∀ᶠ x in 𝓝[≠] x₀, HasDerivAt f (g x) x)
    (htend : Tendsto g (𝓝[≠] x₀) (𝓝 L)) : HasDerivAt f L x₀ := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  obtain ⟨r, hr, hball_diff⟩ := Metric.mem_nhdsWithin_iff.mp hdiff
  intro ε hε
  obtain ⟨δ₁, hδ₁, hball_g⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp htend ε hε)
  have hcont_ball : ContinuousOn f (Metric.ball x₀ r) := fun x hx ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · exact hcont.continuousWithinAt
    · exact (hball_diff ⟨hx, hne⟩).continuousAt.continuousWithinAt
  have hsub_ball : ∀ {a b R : ℝ}, a ∈ Metric.ball x₀ R → b ∈ Metric.ball x₀ R →
      Icc a b ⊆ Metric.ball x₀ R := fun ha hb ↦ (convex_ball x₀ _).ordConnected.out ha hb
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff]
  refine ⟨min r δ₁, lt_min hr hδ₁, fun x ⟨hx_ball, hx_ne⟩ ↦ ?_⟩
  have hne : x ≠ x₀ := Set.mem_compl_singleton_iff.mp hx_ne
  have hx_r : x ∈ Metric.ball x₀ r := Metric.mem_ball.mpr (lt_of_lt_of_le hx_ball (min_le_left _ _))
  have hx_δ₁ : x ∈ Metric.ball x₀ δ₁ :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hx_ball (min_le_right _ _))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub_r : Icc x x₀ ⊆ Metric.ball x₀ r := hsub_ball hx_r (Metric.mem_ball_self hr)
    obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope f g hlt (hcont_ball.mono hsub_r)
      fun c hc ↦ hball_diff ⟨hsub_r (Ioo_subset_Icc_self hc), hc.2.ne⟩
    have hc_δ₁ : c ∈ Metric.ball x₀ δ₁ ∩ {x₀}ᶜ :=
      ⟨hsub_ball hx_δ₁ (Metric.mem_ball_self hδ₁) (Ioo_subset_Icc_self hc_ioo), hc_ioo.2.ne⟩
    have hslope_eq : slope f x₀ x = g c := by
      rw [slope_def_field, hc_eq]; have hne_sub : x₀ - x ≠ 0 := sub_ne_zero.mpr hne.symm
      field_simp; ring
    change dist (slope f x₀ x) L < ε
    exact hslope_eq ▸ hball_g hc_δ₁
  · have hsub_r : Icc x₀ x ⊆ Metric.ball x₀ r := hsub_ball (Metric.mem_ball_self hr) hx_r
    obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope f g hgt (hcont_ball.mono hsub_r)
      fun c hc ↦ hball_diff ⟨hsub_r (Ioo_subset_Icc_self hc), hc.1.ne'⟩
    have hc_δ₁ : c ∈ Metric.ball x₀ δ₁ ∩ {x₀}ᶜ :=
      ⟨hsub_ball (Metric.mem_ball_self hδ₁) hx_δ₁ (Ioo_subset_Icc_self hc_ioo), hc_ioo.1.ne'⟩
    change dist (slope f x₀ x) L < ε
    rw [slope_def_field, ← hc_eq]
    exact hball_g hc_δ₁

private noncomputable def albertiInvExt (y : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  if ζ < 0 then (deriv y 0)⁻¹ * ζ
  else if ζ ≤ 1 then Function.invFunOn y (Icc 0 1) ζ
  else 1

private noncomputable def albertiInvExtDeriv (y : ℝ → ℝ) (ζ : ℝ) : ℝ :=
  if ζ < 0 then (deriv y 0)⁻¹
  else if ζ < 1 then (albertiSlope y ζ)⁻¹
  else 0

private lemma continuous_albertiInvExt {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    Continuous (albertiInvExt y) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  rcases lt_trichotomy ζ 0 with hneg | rfl | hpos
  · refine ((continuous_const.mul continuous_id).continuousAt :
        ContinuousAt (fun w : ℝ ↦ (deriv y 0)⁻¹ * w) ζ).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with w hw
    simp [albertiInvExt, mem_Iio.mp hw]
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · refine ((continuous_const.mul continuous_id).continuousWithinAt :
          ContinuousWithinAt (fun w : ℝ ↦ (deriv y 0)⁻¹ * w) (Iic 0) 0).congr (fun w hw ↦ ?_)
        (by simp [albertiInvExt, hy.invFunOn_zero])
      rcases eq_or_lt_of_le (mem_Iic.mp hw) with rfl | hlt
      · simp [albertiInvExt, hy.invFunOn_zero]
      · simp [albertiInvExt, hlt]
    · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Ici 0] 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
          self_mem_nhdsWithin] with w hw1 hw0
        exact ⟨hw0, hw1⟩
      refine ((hy.continuousOn_invFunOn 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
        hmem).congr_of_eventuallyEq ?_ (by simp [albertiInvExt])
      filter_upwards [hmem] with w hw
      simp [albertiInvExt, not_lt.mpr hw.1, hw.2]
  · rcases lt_trichotomy ζ 1 with hlt1 | rfl | hgt1
    · refine ((hy.continuousOn_invFunOn ζ ⟨hpos.le, hlt1.le⟩).continuousAt
          (Icc_mem_nhds hpos hlt1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hpos hlt1] with w hw
      simp [albertiInvExt, not_lt.mpr hw.1.le, hw.2.le]
    · rw [continuousAt_iff_continuous_left_right]
      refine ⟨?_, ?_⟩
      · have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[Iic 1] 1 := by
          filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
            self_mem_nhdsWithin] with w hw0 hw1
          exact ⟨hw0, hw1⟩
        refine ((hy.continuousOn_invFunOn 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
          hmem).congr_of_eventuallyEq ?_ (by simp [albertiInvExt])
        filter_upwards [hmem] with w hw
        simp [albertiInvExt, not_lt.mpr hw.1, hw.2]
      · refine (continuousWithinAt_const :
            ContinuousWithinAt (fun _ : ℝ ↦ (1 : ℝ)) (Ici 1) 1).congr (fun w hw ↦ ?_)
          (by simp [albertiInvExt, hy.invFunOn_one])
        rcases eq_or_lt_of_le (mem_Ici.mp hw) with rfl | hgt
        · simp [albertiInvExt, hy.invFunOn_one]
        · simp [albertiInvExt, not_lt.mpr (zero_le_one.trans hgt.le), not_le.mpr hgt]
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (1 : ℝ)) ζ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with w hw
      simp [albertiInvExt, not_lt.mpr (zero_le_one.trans (mem_Ioi.mp hw).le),
        not_le.mpr (mem_Ioi.mp hw)]

private lemma continuous_albertiInvExtDeriv {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    Continuous (albertiInvExtDeriv y) := by
  rw [continuous_iff_continuousAt]
  intro ζ
  rcases lt_trichotomy ζ 0 with hneg | rfl | hpos
  · refine (continuousAt_const :
        ContinuousAt (fun _ : ℝ ↦ (deriv y 0)⁻¹) ζ).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with w hw
    simp [albertiInvExtDeriv, mem_Iio.mp hw]
  · rw [continuousAt_iff_continuous_left_right]
    refine ⟨?_, ?_⟩
    · refine (continuousWithinAt_const :
          ContinuousWithinAt (fun _ : ℝ ↦ (deriv y 0)⁻¹) (Iic 0) 0).congr (fun w hw ↦ ?_)
        (by simp [albertiInvExtDeriv, hy.invFunOn_zero])
      rcases eq_or_lt_of_le (mem_Iic.mp hw) with rfl | hlt
      · simp [albertiInvExtDeriv, hy.invFunOn_zero]
      · simp [albertiInvExtDeriv, hlt]
    · have hy0_ne : albertiSlope y 0 ≠ 0 :=
        (hy.albertiSlope_pos (left_mem_Ico.mpr zero_lt_one)).ne'
      have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[Ici 0] 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
          self_mem_nhdsWithin] with w hw1 hw0
        exact ⟨hw0, hw1⟩
      refine (((hy.continuousOn_albertiSlope 0 (left_mem_Ico.mpr zero_lt_one)).inv₀
        hy0_ne).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_ (by simp [albertiInvExtDeriv])
      filter_upwards [hmem] with w hw
      simp [albertiInvExtDeriv, not_lt.mpr hw.1, hw.2]
  · rcases lt_trichotomy ζ 1 with hlt1 | rfl | hgt1
    · refine (((hy.continuousOn_albertiSlope ζ ⟨hpos.le, hlt1⟩).inv₀
          (hy.albertiSlope_pos ⟨hpos.le, hlt1⟩).ne').continuousAt
          (Ico_mem_nhds hpos hlt1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hpos hlt1] with w hw
      simp [albertiInvExtDeriv, not_lt.mpr hw.1.le, hw.2]
    · rw [continuousAt_iff_continuous_left_right]
      refine ⟨?_, ?_⟩
      · have h_ins : Iic (1 : ℝ) = insert 1 (Iio 1) := by ext w; simp [le_iff_eq_or_lt]
        rw [h_ins, continuousWithinAt_insert_self, ContinuousWithinAt]
        have h1_val : albertiInvExtDeriv y 1 = 0 := by simp [albertiInvExtDeriv]
        rw [h1_val]
        refine (tendsto_inv_atTop_zero.comp hy.tendsto_albertiSlope).congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with w hw
        simp [albertiInvExtDeriv, not_lt.mpr hw.1.le, hw.2]
      · refine (continuousWithinAt_const :
            ContinuousWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (Ici 1) 1).congr (fun w hw ↦ ?_)
          (by simp [albertiInvExtDeriv])
        simp [albertiInvExtDeriv, not_lt.mpr (zero_le_one.trans (mem_Ici.mp hw)),
          not_lt.mpr (mem_Ici.mp hw)]
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) ζ).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with w hw
      simp [albertiInvExtDeriv, not_lt.mpr (zero_le_one.trans (mem_Ioi.mp hw).le),
        not_lt.mpr (mem_Ioi.mp hw).le]

private lemma hasDerivAt_albertiInvExt_of_ne {y : ℝ → ℝ} (hy : IsAlbertiProfile y) {ζ : ℝ}
    (h0 : ζ ≠ 0) (h1 : ζ ≠ 1) : HasDerivAt (albertiInvExt y) (albertiInvExtDeriv y ζ) ζ := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hlin : HasDerivAt (fun w : ℝ ↦ (deriv y 0)⁻¹ * w) (deriv y 0)⁻¹ ζ := by
      simpa using (hasDerivAt_id' ζ).const_mul (deriv y 0)⁻¹
    have hval : albertiInvExtDeriv y ζ = (deriv y 0)⁻¹ := by simp [albertiInvExtDeriv, hneg]
    rw [hval]
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hneg] with w hw
    simp [albertiInvExt, mem_Iio.mp hw]
  · rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · have hζ_ioo : ζ ∈ Ioo (0 : ℝ) 1 := ⟨hpos, hlt1⟩
      have hs_ioo : Function.invFunOn y (Icc 0 1) ζ ∈ Ioo (0 : ℝ) 1 := hy.invFunOn_mem_Ioo hζ_ioo
      have hcont_inv : ContinuousAt (Function.invFunOn y (Icc 0 1)) ζ :=
        (hy.continuousOn_invFunOn ζ (Ioo_subset_Icc_self hζ_ioo)).continuousAt
          (Icc_mem_nhds hpos hlt1)
      have hy_deriv : HasDerivAt y (albertiSlope y ζ) (Function.invFunOn y (Icc 0 1) ζ) :=
        (hy.differentiableAt (Ioo_subset_Ico_self hs_ioo)).hasDerivAt
      have hq_ne : albertiSlope y ζ ≠ 0 := (hy.albertiSlope_pos (Ioo_subset_Ico_self hζ_ioo)).ne'
      have hleft_inv : ∀ᶠ w in 𝓝 ζ, y (Function.invFunOn y (Icc 0 1) w) = w := by
        filter_upwards [Ioo_mem_nhds hpos hlt1] with w hw
        exact hy.invOn_invFunOn.2 (Ioo_subset_Icc_self hw)
      have hinv_deriv : HasDerivAt (Function.invFunOn y (Icc 0 1)) (albertiSlope y ζ)⁻¹ ζ :=
        HasDerivAt.of_local_left_inverse hcont_inv hy_deriv hq_ne hleft_inv
      have hval : albertiInvExtDeriv y ζ = (albertiSlope y ζ)⁻¹ := by
        simp [albertiInvExtDeriv, not_lt.mpr hpos.le, hlt1]
      rw [hval]
      refine hinv_deriv.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hpos hlt1] with w hw
      simp [albertiInvExt, not_lt.mpr hw.1.le, hw.2.le]
    · have hval : albertiInvExtDeriv y ζ = 0 := by
        simp [albertiInvExtDeriv, not_lt.mpr hpos.le, not_lt.mpr hgt1.le]
      rw [hval]
      refine (hasDerivAt_const ζ (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with w hw
      have hw_ge0 : ¬ w < 0 := by linarith [mem_Ioi.mp hw]
      have hw_gt1 : ¬ w ≤ 1 := not_le.mpr (mem_Ioi.mp hw)
      simp [albertiInvExt, hw_ge0, hw_gt1]

private lemma hasDerivAt_albertiInvExt {y : ℝ → ℝ} (hy : IsAlbertiProfile y) (ζ : ℝ) :
    HasDerivAt (albertiInvExt y) (albertiInvExtDeriv y ζ) ζ := by
  by_cases h0 : ζ = 0
  · subst h0
    refine hasDerivAt_of_continuousAt_of_tendsto_deriv
      (continuous_albertiInvExt hy).continuousAt ?_
      ((continuous_albertiInvExtDeriv hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with w hw hw0
    exact hasDerivAt_albertiInvExt_of_ne hy hw0 (mem_Iio.mp hw).ne
  · by_cases h1 : ζ = 1
    · subst h1
      refine hasDerivAt_of_continuousAt_of_tendsto_deriv
        (continuous_albertiInvExt hy).continuousAt ?_
        ((continuous_albertiInvExtDeriv hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with w hw hw1
      exact hasDerivAt_albertiInvExt_of_ne hy (mem_Ioi.mp hw).ne' hw1
    · exact hasDerivAt_albertiInvExt_of_ne hy h0 h1

private lemma contDiff_albertiInvExt {y : ℝ → ℝ} (hy : IsAlbertiProfile y) :
    ContDiff ℝ 1 (albertiInvExt y) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun ζ ↦ (hasDerivAt_albertiInvExt hy ζ).differentiableAt, ?_⟩
  have hderiv_eq : deriv (albertiInvExt y) = albertiInvExtDeriv y :=
    funext fun ζ ↦ (hasDerivAt_albertiInvExt hy ζ).deriv
  rw [hderiv_eq]
  exact continuous_albertiInvExtDeriv hy

/-- **Example 5.1, Part a)** (for `albertiLag`): for every Alberti profile `y` and every Lipschitz
curve `z` on `[0, 1]` satisfying `z(0) = 0` and `z(1) = e₀`, the energy
`factoredEnergy 0 1 (albertiLag y) albertiPsi z` is `⊤`. -/
theorem factoredEnergy_albertiLag_eq_top_of_lipschitz {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {z : ℝ → EuclideanSpace ℝ (Fin 1)} (hlip : IsLipschitzCurveOn 0 1 z)
    (hz0 : z 0 = 0) (hz1 : z 1 = EuclideanSpace.single 0 1) :
    factoredEnergy 0 1 (albertiLag y) albertiPsi z = ⊤ := by
  by_contra hne_top
  have hlt_top : factoredEnergy 0 1 (albertiLag y) albertiPsi z < ⊤ :=
    lt_top_iff_ne_top.mpr hne_top
  obtain ⟨L, hL⟩ := isLipschitzCurveOn_iff.mp hlip
  let u : ℝ → ℝ := fun s ↦ z s 0
  have hu_lip : LipschitzOnWith L u (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ ↦ by
      have hdist : dist (u s₁) (u s₂) = dist (z s₁) (z s₂) := by
        rw [Real.dist_eq, dist_eq_norm, norm_fin1_eq_abs]; rfl
      exact hdist ▸ hL.dist_le_mul s₁ hs₁ s₂ hs₂
  have hu_cont : ContinuousOn u (Icc 0 1) := hu_lip.continuousOn
  have hu0 : u 0 = 0 := by simp [u, hz0]
  have hu1 : u 1 = 1 := by simp [u, hz1]
  let A : Set ℝ := {s ∈ Icc 0 1 | u s = 1}
  have hA_nonempty : A.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, hu1⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
  have hA_closed : IsClosed A :=
    hu_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set s₁ := sInf A
  have hs₁_mem : s₁ ∈ A := hA_closed.csInf_mem hA_nonempty hA_bdd
  have hs₁_icc : s₁ ∈ Icc (0 : ℝ) 1 := hs₁_mem.1
  have hu_s₁ : u s₁ = 1 := hs₁_mem.2
  have hs₁_pos : 0 < s₁ := lt_of_le_of_ne hs₁_icc.1 fun h0 ↦ by
    rw [← h0, hu0] at hu_s₁
    norm_num at hu_s₁
  have hu_lt1 : ∀ s ∈ Ico 0 s₁, u s < 1 := by
    intro s hs
    have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hs₁_icc.2⟩
    have hne1 : u s ≠ 1 := fun heq ↦ hs.2.not_ge (csInf_le hA_bdd ⟨hs_icc, heq⟩)
    refine lt_of_le_of_ne ?_ hne1
    by_contra! hgt1
    have hmem1 : (1 : ℝ) ∈ Icc (u 0) (u s) := ⟨by linarith [hu0], hgt1.le⟩
    obtain ⟨τ, hτ_icc, hτ_eq⟩ := intermediate_value_Icc hs.1 (hu_cont.mono
      (Icc_subset_Icc_right hs_icc.2)) hmem1
    have hτ_A : τ ∈ A := ⟨⟨hτ_icc.1, hτ_icc.2.trans hs_icc.2⟩, hτ_eq⟩
    exact (hτ_icc.2.trans_lt hs.2).not_ge (csInf_le hA_bdd hτ_A)
  have hu_ico : ∀ s ∈ Ico 0 s₁, u s ∈ Ico (0 : ℝ) 1 := by
    intro s hs
    refine ⟨?_, hu_lt1 s hs⟩
    by_contra! hneg
    have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦ by rw [← h0, hu0] at hneg; linarith
    have hs_lt1 : s < 1 := hs.2.trans_le hs₁_icc.2
    have hu_contAt : ContinuousAt u s :=
      (hu_cont s ⟨hs.1, hs_lt1.le⟩).continuousAt (Icc_mem_nhds hs_pos hs_lt1)
    obtain ⟨η, hη, hball⟩ :=
      Metric.eventually_nhds_iff.mp (hu_contAt.eventually (Iio_mem_nhds hneg))
    set a := max 0 (s - η / 2)
    set b := min 1 (s + η / 2)
    have hab : a < b :=
      max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub_icc : Ioo a b ⊆ Icc 0 1 := fun τ hτ ↦
      ⟨(le_max_left _ _).trans hτ.1.le, hτ.2.le.trans (min_le_left _ _)⟩
    have htop_on : ∀ τ ∈ Ioo a b,
        albertiLag y (τ, z τ, deriv z τ) * albertiPsi (τ, z τ) = ⊤ := by
      intro τ hτ
      have hτ_dist : dist τ s < η := by
        have h1 : s - η / 2 < τ := (le_max_right _ _).trans_lt hτ.1
        have h2 : τ < s + η / 2 := hτ.2.trans_le (min_le_right _ _)
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hu_neg : u τ < 0 := hball hτ_dist
      rw [albertiLag_apply, albertiPsi_apply, mul_one]
      refine ite_eq_right_iff.mpr fun hcond ↦ ?_
      rcases hcond with ⟨hico, -⟩ | heq1
      · linarith [hico.1, hu_neg]
      · linarith [heq1, hu_neg]
    have hge_top : (⊤ : ℝ≥0∞) ≤ factoredEnergy 0 1 (albertiLag y) albertiPsi z := by
      have hvol : volume (Ioo a b) ≠ 0 := by
        rw [Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
      rw [factoredEnergy_apply, ← ENNReal.top_mul hvol, ← setLIntegral_const (Ioo a b) ⊤,
        ← setLIntegral_congr_fun measurableSet_Ioo htop_on]
      exact lintegral_mono_set hsub_icc
    exact hlt_top.not_ge hge_top
  have hu_ac : AbsolutelyContinuousOnInterval u 0 s₁ := by
    have hsub : uIcc 0 s₁ ⊆ Icc 0 1 := by
      rw [uIcc_of_le hs₁_pos.le]
      exact Icc_subset_Icc_right hs₁_icc.2
    exact (hu_lip.mono hsub).absolutelyContinuousOnInterval
  have hV_ae : ∀ᵐ τ, τ ∈ uIoc 0 s₁ → HasDerivAt u (deriv u τ) τ := by
    filter_upwards [hu_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with τ hτ hτ_mem
    exact (hτ (uIoc_subset_uIcc hτ_mem)).hasDerivAt
  have hchain := hu_ac.integral_fderiv_apply_eq_sub hV_ae (contDiff_albertiInvExt hy)
  have hchain_simp :
      ∫ τ in 0..s₁, deriv (albertiInvExt y) (u τ) * deriv u τ = 1 := by
    have hfderiv_eq : ∀ τ, fderiv ℝ (albertiInvExt y) (u τ) (deriv u τ) =
        deriv (albertiInvExt y) (u τ) * deriv u τ := fun τ ↦ by
      rw [(hasDerivAt_albertiInvExt hy (u τ)).differentiableAt.hasDerivAt.hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
    simp_rw [hfderiv_eq] at hchain
    have hH0 : albertiInvExt y 0 = 0 := by simp [albertiInvExt, hy.invFunOn_zero]
    have hH1 : albertiInvExt y 1 = 1 := by simp [albertiInvExt, hy.invFunOn_one]
    rw [hu0, hu_s₁, hH0, hH1, sub_zero] at hchain
    exact hchain
  have hderiv_ext_ico : ∀ ζ ∈ Ico (0 : ℝ) 1,
      deriv (albertiInvExt y) ζ = (albertiSlope y ζ)⁻¹ := by
    intro ζ hζ
    rw [(hasDerivAt_albertiInvExt hy ζ).deriv]
    simp [albertiInvExtDeriv, not_lt.mpr hζ.1, hζ.2]
  have hae_fin : ∀ᵐ τ ∂volume.restrict (Icc 0 1),
      albertiLag y (τ, z τ, deriv z τ) * albertiPsi (τ, z τ) < ⊤ := by
    have hmeas_z : AEMeasurable (fun τ ↦ (τ, z τ, deriv z τ)) (volume.restrict (Icc 0 1)) :=
      aemeasurable_id.prodMk
        ((hL.continuousOn.aestronglyMeasurable measurableSet_Icc).aemeasurable.prodMk
          (aestronglyMeasurable_deriv z _).aemeasurable)
    have hmeas_lag : Measurable (albertiLag y) :=
      Measurable.ite ((isClosed_stateVelDom_albertiLag hy).preimage continuous_snd).measurableSet
        measurable_const measurable_const
    rw [factoredEnergy_apply] at hlt_top
    exact ae_lt_top' (hmeas_lag.comp_aemeasurable hmeas_z |>.mul_const 1) hlt_top.ne
  have hae_le_one : ∀ᵐ τ, τ ∈ Ioo 0 s₁ →
      deriv (albertiInvExt y) (u τ) * deriv u τ ≤ 1 := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae_fin
    filter_upwards [hae_fin] with τ hτ hτ_ioo
    have hτ_icc : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ_ioo.1.le, hτ_ioo.2.le.trans hs₁_icc.2⟩
    have hfin := hτ hτ_icc
    have hu_mem : u τ ∈ Ico (0 : ℝ) 1 := hu_ico τ (Ioo_subset_Ico_self hτ_ioo)
    have hcond : z τ 0 ∈ Ico 0 1 ∧ deriv z τ 0 ≤ albertiSlope y (z τ 0) := by
      simp only [albertiLag_apply, albertiPsi_apply, mul_one] at hfin
      split_ifs at hfin with hor
      · rcases hor with h1 | h2
        · exact h1
        · exact (hu_mem.2.ne h2).elim
      · exact (lt_irrefl ⊤ hfin).elim
    have hdu_le : deriv u τ ≤ albertiSlope y (u τ) := by
      rw [deriv_eval_zero]
      exact hcond.2
    have hpos_q : 0 < albertiSlope y (u τ) := hy.albertiSlope_pos hu_mem
    rw [hderiv_ext_ico (u τ) hu_mem]
    calc
      (albertiSlope y (u τ))⁻¹ * deriv u τ
        ≤ (albertiSlope y (u τ))⁻¹ * albertiSlope y (u τ) :=
          mul_le_mul_of_nonneg_left hdu_le (inv_nonneg.mpr hpos_q.le)
      _ = 1 := inv_mul_cancel₀ hpos_q.ne'
  have hu_tend_s₁ : Tendsto u (𝓝[<] s₁) (𝓝[<] 1) := by
    have hcont_s₁ : ContinuousWithinAt u (Icc 0 1) s₁ := hu_cont s₁ hs₁_icc
    have hsub : 𝓝[<] s₁ ≤ 𝓝[Icc 0 1] s₁ := by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT hs₁_pos] with τ hτ
      exact ⟨hτ.1.le, hτ.2.le.trans hs₁_icc.2⟩
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [hu_s₁] using hcont_s₁.tendsto.mono_left hsub, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT hs₁_pos] with τ hτ
    exact (hu_ico τ (Ioo_subset_Ico_self hτ)).2
  have hq_tend_s₁ : Tendsto (fun τ ↦ albertiSlope y (u τ)) (𝓝[<] s₁) atTop :=
    hy.tendsto_albertiSlope.comp hu_tend_s₁
  obtain ⟨r_δ, hr_δ, hball_δ⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hq_tend_s₁.eventually_ge_atTop (2 * ((L : ℝ) + 1)))
  set δ := max (s₁ / 2) (s₁ - r_δ / 2)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (half_pos hs₁_pos) (le_max_left _ _)
  have hδ_lt : δ < s₁ := max_lt (half_lt_self hs₁_pos) (by linarith)
  have hle_half_on : ∀ τ ∈ Ioo δ s₁,
      deriv (albertiInvExt y) (u τ) * deriv u τ ≤ 1 / 2 := by
    intro τ hτ
    have hτ_ioo : τ ∈ Ioo 0 s₁ := ⟨hδ_pos.trans hτ.1, hτ.2⟩
    have hu_mem : u τ ∈ Ico (0 : ℝ) 1 := hu_ico τ (Ioo_subset_Ico_self hτ_ioo)
    have hτ_lt1 : τ < 1 := hτ.2.trans_le hs₁_icc.2
    have hdu_norm : ‖deriv u τ‖ ≤ L :=
      norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hτ_ioo.1 hτ_lt1) hu_lip
    have hdu_le : deriv u τ ≤ (L : ℝ) + 1 := by
      have := le_abs_self (deriv u τ)
      rw [Real.norm_eq_abs] at hdu_norm
      linarith
    have hq_ge : 2 * ((L : ℝ) + 1) ≤ albertiSlope y (u τ) := by
      refine hball_δ ⟨?_, hτ.2⟩
      have hgt : s₁ - r_δ / 2 < τ := (le_max_right _ _).trans_lt hτ.1
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hτ.2])]
      linarith
    have hpos_q : 0 < albertiSlope y (u τ) := hy.albertiSlope_pos hu_mem
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hinv_le : (albertiSlope y (u τ))⁻¹ ≤ (2 * ((L : ℝ) + 1))⁻¹ :=
      inv_anti₀ (by positivity) hq_ge
    rw [hderiv_ext_ico (u τ) hu_mem]
    calc
      (albertiSlope y (u τ))⁻¹ * deriv u τ
        ≤ (albertiSlope y (u τ))⁻¹ * ((L : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hdu_le (inv_nonneg.mpr hpos_q.le)
      _ ≤ (2 * ((L : ℝ) + 1))⁻¹ * ((L : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hinv_le hL1_pos.le
      _ = 1 / 2 := by field_simp
  have hint_sub : ∀ a b, a ∈ Icc 0 s₁ → b ∈ Icc 0 s₁ →
      IntervalIntegrable (fun τ ↦ deriv (albertiInvExt y) (u τ) * deriv u τ) volume a b := by
    intro a b ha hb
    have hsub_ab : uIcc a b ⊆ Icc 0 s₁ := uIcc_subset_Icc ha hb
    have hu_ac_ab : AbsolutelyContinuousOnInterval u a b :=
      (hu_lip.mono (hsub_ab.trans (Icc_subset_Icc_right hs₁_icc.2))).absolutelyContinuousOnInterval
    have hdu_int : IntervalIntegrable (deriv u) volume a b :=
      hu_ac_ab.intervalIntegrable_deriv_of_finiteDimensional
    have hcont_factor : ContinuousOn (fun τ ↦ deriv (albertiInvExt y) (u τ)) (uIcc a b) := by
      have hderiv_eq : deriv (albertiInvExt y) = albertiInvExtDeriv y :=
        funext fun ζ ↦ (hasDerivAt_albertiInvExt hy ζ).deriv
      rw [hderiv_eq]
      exact (continuous_albertiInvExtDeriv hy).comp_continuousOn
        (hu_cont.mono (hsub_ab.trans (Icc_subset_Icc_right hs₁_icc.2)))
    exact hdu_int.continuousOn_mul hcont_factor
  have h0_mem : (0 : ℝ) ∈ Icc 0 s₁ := left_mem_Icc.mpr hs₁_pos.le
  have hδ_mem : δ ∈ Icc 0 s₁ := ⟨hδ_pos.le, hδ_lt.le⟩
  have hs₁_mem' : s₁ ∈ Icc 0 s₁ := right_mem_Icc.mpr hs₁_pos.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub 0 δ h0_mem hδ_mem) (hint_sub δ s₁ hδ_mem hs₁_mem')
  have h_int1 : (∫ τ in 0..δ, deriv (albertiInvExt y) (u τ) * deriv u τ) ≤ δ := by
    refine (intervalIntegral.integral_mono_ae_restrict hδ_pos.le (hint_sub 0 δ h0_mem hδ_mem)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 δ)
      ?_).trans_eq (by simp)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ τ : ℝ, τ ≠ 0 := ae_iff.mpr (by simp)
    have hne_δ : ∀ᵐ τ : ℝ, τ ≠ δ := ae_iff.mpr (by simp)
    filter_upwards [hae_le_one, hne0, hne_δ] with τ hτ hne0 hne_δ hτ_icc
    exact hτ ⟨lt_of_le_of_ne hτ_icc.1 hne0.symm, (lt_of_le_of_ne hτ_icc.2 hne_δ).trans hδ_lt⟩
  have h_int2 : (∫ τ in δ..s₁, deriv (albertiInvExt y) (u τ) * deriv u τ) ≤
      (1 / 2) * (s₁ - δ) := by
    refine (intervalIntegral.integral_mono_ae_restrict hδ_lt.le (hint_sub δ s₁ hδ_mem hs₁_mem')
      intervalIntegrable_const (g := fun _ ↦ (1 / 2 : ℝ)) ?_).trans_eq (by simp [mul_comm])
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hne_δ : ∀ᵐ τ : ℝ, τ ≠ δ := ae_iff.mpr (by simp)
    have hne_s₁ : ∀ᵐ τ : ℝ, τ ≠ s₁ := ae_iff.mpr (by simp)
    filter_upwards [hne_δ, hne_s₁] with τ hne_δ hne_s₁ hτ_icc
    exact hle_half_on τ ⟨lt_of_le_of_ne hτ_icc.1 hne_δ.symm, lt_of_le_of_ne hτ_icc.2 hne_s₁⟩
  linarith [hchain_simp, hsplit, h_int1, h_int2, hδ_lt, hs₁_icc.2]

/-- **Example 5.1, Part a)** (for `albertiLagStrict`): for every Alberti profile `y` and every
Lipschitz curve `z` on `[0, 1]` satisfying `z(0) = 0` and `z(1) = e₀`, the energy
`factoredEnergy 0 1 (albertiLagStrict y) albertiPsi z` is `⊤`. -/
theorem factoredEnergy_albertiLagStrict_eq_top_of_lipschitz {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {z : ℝ → EuclideanSpace ℝ (Fin 1)} (hlip : IsLipschitzCurveOn 0 1 z)
    (hz0 : z 0 = 0) (hz1 : z 1 = EuclideanSpace.single 0 1) :
    factoredEnergy 0 1 (albertiLagStrict y) albertiPsi z = ⊤ := by
  refine top_unique ?_
  rw [← factoredEnergy_albertiLag_eq_top_of_lipschitz hy hlip hz0 hz1,
    factoredEnergy_apply, factoredEnergy_apply]
  refine lintegral_mono fun s ↦ ?_
  gcongr
  exact albertiLag_le_albertiLagStrict y _

/-- Occurrence of the Lavrentiev phenomenon for `albertiLag y` under both endpoint constraints
`z(0) = 0`, `z(1) = e₀`, for any state constraint `S` containing `[0, 1] e₀`. -/
theorem not_noLavrentievPhenomenon_albertiLag {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hS : {w : EuclideanSpace ℝ (Fin 1) | w 0 ∈ Icc 0 1} ⊆ S) :
    ¬ NoLavrentievPhenomenon 1 0 1 (albertiLag y) albertiPsi
        (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S) := by
  rw [noLavrentievPhenomenon_iff]
  have hy_mem : albertiTraj y ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S :=
    mem_twoEndpointTraj_iff.mpr
      ⟨hy.memW1pInterval, hy.albertiTraj_zero, hy.albertiTraj_one,
        hy.image_albertiTraj.le.trans hS⟩
  have hinf_w11 : sInf (factoredEnergy 0 1 (albertiLag y) albertiPsi ''
      {z | MemW1pInterval 1 0 1 z ∧
        z ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S}) = 0 :=
    le_antisymm ((factoredEnergy_albertiLag_albertiTraj hy).symm ▸
      sInf_le (mem_image_of_mem _ ⟨hy.memW1pInterval, hy_mem⟩)) zero_le
  have hinf_lip : sInf (factoredEnergy 0 1 (albertiLag y) albertiPsi ''
      {z | IsLipschitzCurveOn 0 1 z ∧
        z ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S}) = ⊤ :=
    top_unique (le_sInf fun _ ⟨z, ⟨hlip, hz_traj⟩, hfz⟩ ↦ by
      rcases mem_twoEndpointTraj_iff.mp hz_traj with ⟨-, hz0, hz1, -⟩
      exact hfz ▸ (factoredEnergy_albertiLag_eq_top_of_lipschitz hy hlip hz0 hz1).ge)
  rw [hinf_w11, hinf_lip]
  exact ENNReal.zero_ne_top

/-- Occurrence of the Lavrentiev phenomenon for `albertiLagStrict y` under both endpoint
constraints `z(0) = 0`, `z(1) = e₀`, for any state constraint `S` containing `[0, 1] e₀`. -/
theorem not_noLavrentievPhenomenon_albertiLagStrict {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {S : Set (EuclideanSpace ℝ (Fin 1))}
    (hS : {w : EuclideanSpace ℝ (Fin 1) | w 0 ∈ Icc 0 1} ⊆ S) :
    ¬ NoLavrentievPhenomenon 1 0 1 (albertiLagStrict y) albertiPsi
        (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S) := by
  rw [noLavrentievPhenomenon_iff]
  have hy_mem : albertiTraj y ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S :=
    mem_twoEndpointTraj_iff.mpr
      ⟨hy.memW1pInterval, hy.albertiTraj_zero, hy.albertiTraj_one,
        hy.image_albertiTraj.le.trans hS⟩
  have hinf_w11 : sInf (factoredEnergy 0 1 (albertiLagStrict y) albertiPsi ''
      {z | MemW1pInterval 1 0 1 z ∧
        z ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S}) = 0 :=
    le_antisymm ((factoredEnergy_albertiLagStrict_albertiTraj hy).symm ▸
      sInf_le (mem_image_of_mem _ ⟨hy.memW1pInterval, hy_mem⟩)) zero_le
  have hinf_lip : sInf (factoredEnergy 0 1 (albertiLagStrict y) albertiPsi ''
      {z | IsLipschitzCurveOn 0 1 z ∧
        z ∈ twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S}) = ⊤ :=
    top_unique (le_sInf fun _ ⟨z, ⟨hlip, hz_traj⟩, hfz⟩ ↦ by
      rcases mem_twoEndpointTraj_iff.mp hz_traj with ⟨-, hz0, hz1, -⟩
      exact hfz ▸ (factoredEnergy_albertiLagStrict_eq_top_of_lipschitz hy hlip hz0 hz1).ge)
  rw [hinf_w11, hinf_lip]
  exact ENNReal.zero_ne_top

/-- Occurrence of the Lavrentiev gap at `albertiTraj y` for `albertiLag y` under both endpoint
constraints `z(0) = 0`, `z(1) = e₀`. -/
theorem not_noLavrentievGapAt_albertiLag {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {S : Set (EuclideanSpace ℝ (Fin 1))} :
    ¬ NoLavrentievGapAt 1 0 1 (albertiLag y) albertiPsi
        (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S) (albertiTraj y) := by
  rw [noLavrentievGapAt_iff]
  rintro ⟨ySeq, hseq, hlimsup, -⟩
  have htop : ∀ h, factoredEnergy 0 1 (albertiLag y) albertiPsi (ySeq h) = ⊤ := fun h ↦ by
    rcases mem_twoEndpointTraj_iff.mp (hseq h).2 with ⟨-, hz0, hz1, -⟩
    exact factoredEnergy_albertiLag_eq_top_of_lipschitz hy (hseq h).1 hz0 hz1
  simp_rw [htop, factoredEnergy_albertiLag_albertiTraj hy, Filter.limsup_const] at hlimsup
  exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.mp hlimsup)

/-- Occurrence of the Lavrentiev gap at `albertiTraj y` for `albertiLagStrict y` under both
endpoint constraints `z(0) = 0`, `z(1) = e₀`. -/
theorem not_noLavrentievGapAt_albertiLagStrict {y : ℝ → ℝ} (hy : IsAlbertiProfile y)
    {S : Set (EuclideanSpace ℝ (Fin 1))} :
    ¬ NoLavrentievGapAt 1 0 1 (albertiLagStrict y) albertiPsi
        (twoEndpointTraj 1 0 1 0 (EuclideanSpace.single 0 1) S) (albertiTraj y) := by
  rw [noLavrentievGapAt_iff]
  rintro ⟨ySeq, hseq, hlimsup, -⟩
  have htop : ∀ h, factoredEnergy 0 1 (albertiLagStrict y) albertiPsi (ySeq h) = ⊤ := fun h ↦ by
    rcases mem_twoEndpointTraj_iff.mp (hseq h).2 with ⟨-, hz0, hz1, -⟩
    exact factoredEnergy_albertiLagStrict_eq_top_of_lipschitz hy (hseq h).1 hz0 hz1
  simp_rw [htop, factoredEnergy_albertiLagStrict_albertiTraj hy, Filter.limsup_const] at hlimsup
  exact ENNReal.top_ne_zero (nonpos_iff_eq_zero.mp hlimsup)

end LavrentievOccurrence

end Papers.arxiv_2201_07222
