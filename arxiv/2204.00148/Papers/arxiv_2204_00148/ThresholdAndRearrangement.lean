module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhang, Marcos M. Vasconcelos, "Robust
   remote estimation over the collision channel in the presence of an intelligent jammer",
   arXiv:2204.00148 (v1), https://arxiv.org/abs/2204.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.SymmetricRearrangement
public import Papers.arxiv_2204_00148.SystemModel

import PaperLib.MeasureTheory.Function.RieszRearrangement
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.SchwarzRearrangement

/-!
# Threshold Sensor Policies, Rearrangements, and Optimal Estimation (`arXiv:2204.00148v1`)

Formalization of the first half of Section III (Jamming without sensing the channel) of Xu Zhang
and Marcos M. Vasconcelos, *"Robust remote estimation over the collision channel in the presence of
an intelligent jammer"* (`arXiv:2204.00148v1`).

## Main declarations

- `Papers.arxiv_2204_00148.agnosticThresholdPolicy`,
  `Papers.arxiv_2204_00148.agnosticThresholdPolicyStrict`: optimal sensor threshold policies
  `γ⋆(x) = 1((1 - φ₀)(x - x̂₀)² ≥ c)` and its strict variant `> c`.
- `Papers.arxiv_2204_00148.agnosticThresholdPolicy_optimal`: Proposition 1 (`prop:threshold`),
  optimality of threshold transmission policies for fixed agnostic jamming probability `φ₀` and
  estimator `x̂`, together with the structural Remark and reduced objective `eq:new_objective`.
- `Papers.arxiv_2204_00148.symmSetRearr`, `Papers.arxiv_2204_00148.symmDecRearr`: symmetric set
  rearrangement `D*` and symmetric decreasing rearrangement `f↓` via `MeasureTheory.symmetrizedBall`
  and `TauCeti.schwarzRearrangement`.
- `Papers.arxiv_2204_00148.hardyLittlewood_integral`: Hardy–Littlewood rearrangement inequality
  (`Burchard:2009`), proved unconditionally from
  `TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul`.
- `Papers.arxiv_2204_00148.optimal_estimator_reduced`,
  `Papers.arxiv_2204_00148.optimal_estimator_joint`: Theorem 1 (`thm: optimal_estimator`),
  optimality of `η⋆(y) = E[X]` on `{∅, B}` for symmetric unimodal source densities.

## Source correspondence

- `main.tex:317-365` (`prop:threshold`): optimality of threshold policies.
- `main.tex:404-413`: Remark on threshold structure and reduced objective `eq:new_objective`.
- `main.tex:447-466`: symmetric rearrangement, symmetric decreasing rearrangement, and
  Hardy–Littlewood inequality (`Burchard:2009`).
- `main.tex:421-429`, `470-519` (`thm: optimal_estimator`): optimal estimator for symmetric
  unimodal densities.

## Formalization Notes

None in `main.tex:317-519`.
-/

public section

namespace Papers.arxiv_2204_00148

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Optimal Threshold Sensor Policies for Agnostic Jamming (`prop:threshold`) -/

/-- Threshold transmission policy `γ⋆(x) = 1((1 - φ₀)(x - x̂₀)² ≥ c)` for a fixed agnostic
jamming probability `φ₀` and idle representation symbol `x̂₀` (`prop:threshold`). -/
noncomputable def agnosticThresholdPolicy (c φ₀ xHat₀ : ℝ) : SensorPolicy where
  toFun := fun x ↦ if c ≤ (1 - φ₀) * (x - xHat₀) ^ 2 then 1 else 0
  measurable_toFun := by
    have hmeas : Measurable (fun x : ℝ ↦ (1 - φ₀) * (x - xHat₀) ^ 2) :=
      measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2)
    exact Measurable.ite (measurableSet_le measurable_const hmeas) measurable_const measurable_const
  mem_Icc := fun x ↦ by
    split_ifs <;> simp

/-- Strict threshold transmission policy `γ⋆(x) = 1((1 - φ₀)(x - x̂₀)² > c)` used in the
equilibrium statements (`eq:saddle_pt_11`, `eq:saddle_pt_21`). -/
noncomputable def agnosticThresholdPolicyStrict (c φ₀ xHat₀ : ℝ) : SensorPolicy where
  toFun := fun x ↦ if c < (1 - φ₀) * (x - xHat₀) ^ 2 then 1 else 0
  measurable_toFun := by
    have hmeas : Measurable (fun x : ℝ ↦ (1 - φ₀) * (x - xHat₀) ^ 2) :=
      measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2)
    exact Measurable.ite (measurableSet_lt measurable_const hmeas) measurable_const measurable_const
  mem_Icc := fun x ↦ by
    split_ifs <;> simp

@[simp]
lemma agnosticThresholdPolicy_apply (c φ₀ xHat₀ x : ℝ) :
    agnosticThresholdPolicy c φ₀ xHat₀ x =
      if c ≤ (1 - φ₀) * (x - xHat₀) ^ 2 then 1 else 0 := by
  unfold agnosticThresholdPolicy
  rfl

@[simp]
lemma agnosticThresholdPolicyStrict_apply (c φ₀ xHat₀ x : ℝ) :
    agnosticThresholdPolicyStrict c φ₀ xHat₀ x =
      if c < (1 - φ₀) * (x - xHat₀) ^ 2 then 1 else 0 := by
  unfold agnosticThresholdPolicyStrict
  rfl

private lemma integrable_sub_sq_of_sq {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (a : ℝ) :
    Integrable (fun x : ℝ ↦ (x - a) ^ 2) μX := by
  have hX1 : Integrable (fun x : ℝ ↦ x) μX := by
    have hdom : Integrable (fun x : ℝ ↦ 1 + x ^ 2) μX := (integrable_const (1 : ℝ)).add hX2
    refine hdom.mono' measurable_id.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg x, sq_abs x]
  exact (((hX2.add (hX1.const_mul (-2 * a))).add (integrable_const (a ^ 2))).congr
    (.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring))

private lemma integrable_agnostic_first_term {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (γ : SensorPolicy) (c φ₀ xHat₀ : ℝ) :
    Integrable (fun x : ℝ ↦ (1 - φ₀) * (x - xHat₀) ^ 2 * (1 - γ x) + c * γ x) μX := by
  have hsub := integrable_sub_sq_of_sq hX2 xHat₀
  have h1 : Integrable (fun x : ℝ ↦ (1 - φ₀) * (x - xHat₀) ^ 2 * (1 - γ x)) μX := by
    have hdom : Integrable (fun x : ℝ ↦ |1 - φ₀| * (x - xHat₀) ^ 2) μX :=
      hsub.const_mul |1 - φ₀|
    refine hdom.mono'
      (((measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2)).mul
        (measurable_const.sub γ.measurable)).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (x - xHat₀)),
      abs_of_nonneg (sub_nonneg.mpr (γ.le_one x))]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self 1 (γ.nonneg x))
  have h2 : Integrable (fun x : ℝ ↦ c * γ x) μX := by
    refine (integrable_const |c|).mono' (measurable_const.mul γ.measurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (γ.nonneg x)]
    exact mul_le_of_le_one_right (abs_nonneg c) (γ.le_one x)
  exact h1.add h2

private lemma min_le_convex_comb {A c γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    min A c ≤ A * (1 - γ) + c * γ := by
  have hminA : min A c ≤ A := min_le_left A c
  have hminC : min A c ≤ c := min_le_right A c
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr h1
  nlinarith

private lemma pointwise_min_agnosticThreshold {c φ₀ xHat₀ x : ℝ} :
    (1 - φ₀) * (x - xHat₀) ^ 2 * (1 - agnosticThresholdPolicy c φ₀ xHat₀ x) +
      c * agnosticThresholdPolicy c φ₀ xHat₀ x =
      min ((1 - φ₀) * (x - xHat₀) ^ 2) c := by
  rw [agnosticThresholdPolicy_apply]
  split_ifs with h
  · simp [min_eq_right h]
  · have hlt : (1 - φ₀) * (x - xHat₀) ^ 2 ≤ c := (not_le.mp h).le
    simp [min_eq_left hlt]

private lemma pointwise_min_agnosticThresholdStrict {c φ₀ xHat₀ x : ℝ} :
    (1 - φ₀) * (x - xHat₀) ^ 2 * (1 - agnosticThresholdPolicyStrict c φ₀ xHat₀ x) +
      c * agnosticThresholdPolicyStrict c φ₀ xHat₀ x =
      min ((1 - φ₀) * (x - xHat₀) ^ 2) c := by
  rw [agnosticThresholdPolicyStrict_apply]
  split_ifs with h
  · simp [min_eq_right h.le]
  · have hle : (1 - φ₀) * (x - xHat₀) ^ 2 ≤ c := not_lt.mp h
    simp [min_eq_left hle]

/-- Reduced objective formula for `agnosticThresholdPolicy` (`eq:new_objective`). -/
theorem objective_agnosticThreshold_eq {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (c d : ℝ) (xHat : ℝ × ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) :
    objective μX c d (agnosticThresholdPolicy c φ₀ xHat.1) (EstimatorPolicy xHat)
        (agnosticJammer φ₀ hφ) =
      ∫ x : ℝ, min ((1 - φ₀) * (x - xHat.1) ^ 2) c ∂μX +
        φ₀ * (∫ x : ℝ, (x - xHat.2) ^ 2 ∂μX - d) := by
  rw [objective_eq_integral_agnostic _ xHat hφ hX2]
  congr 1
  refine integral_congr_ae (.of_forall fun _ ↦ pointwise_min_agnosticThreshold)

/-- Reduced objective formula for `agnosticThresholdPolicyStrict` (`eq:new_objective`). -/
theorem objective_agnosticThresholdStrict_eq {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (c d : ℝ) (xHat : ℝ × ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) :
    objective μX c d (agnosticThresholdPolicyStrict c φ₀ xHat.1) (EstimatorPolicy xHat)
        (agnosticJammer φ₀ hφ) =
      ∫ x : ℝ, min ((1 - φ₀) * (x - xHat.1) ^ 2) c ∂μX +
        φ₀ * (∫ x : ℝ, (x - xHat.2) ^ 2 ∂μX - d) := by
  rw [objective_eq_integral_agnostic _ xHat hφ hX2]
  congr 1
  refine integral_congr_ae (.of_forall fun _ ↦ pointwise_min_agnosticThresholdStrict)

/-- **Proposition 1 (`prop:threshold`)**: For a fixed agnostic jammer `φ₀ ∈ [0, 1]` and fixed
estimator `x̂ ∈ ℝ²`, the threshold policy `agnosticThresholdPolicy c φ₀ x̂.1` minimizes
`objective`. -/
theorem agnosticThresholdPolicy_optimal {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (c d : ℝ) (γ : SensorPolicy) (xHat : ℝ × ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) :
    objective μX c d (agnosticThresholdPolicy c φ₀ xHat.1) (EstimatorPolicy xHat)
        (agnosticJammer φ₀ hφ) ≤
      objective μX c d γ (EstimatorPolicy xHat) (agnosticJammer φ₀ hφ) := by
  rw [objective_eq_integral_agnostic _ xHat hφ hX2, objective_eq_integral_agnostic _ xHat hφ hX2]
  refine add_le_add ?_ le_rfl
  refine integral_mono
    (integrable_agnostic_first_term hX2 (agnosticThresholdPolicy c φ₀ xHat.1) c φ₀ xHat.1)
    (integrable_agnostic_first_term hX2 γ c φ₀ xHat.1) fun x ↦ ?_
  rw [pointwise_min_agnosticThreshold]
  exact min_le_convex_comb (γ.nonneg x) (γ.le_one x)

/-- Strict-threshold counterpart of Proposition 1 (`prop:threshold`, Remark). -/
theorem agnosticThresholdPolicyStrict_optimal {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (c d : ℝ) (γ : SensorPolicy) (xHat : ℝ × ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) :
    objective μX c d (agnosticThresholdPolicyStrict c φ₀ xHat.1) (EstimatorPolicy xHat)
        (agnosticJammer φ₀ hφ) ≤
      objective μX c d γ (EstimatorPolicy xHat) (agnosticJammer φ₀ hφ) := by
  rw [objective_agnosticThresholdStrict_eq c d xHat hφ hX2,
    ← objective_agnosticThreshold_eq c d xHat hφ hX2]
  exact agnosticThresholdPolicy_optimal c d γ xHat hφ hX2

/-- General-estimator version of Proposition 1: pairing the threshold sensor with
`EstimatorPolicy (η.xHat₀, η.xHat₁)` achieves cost at most `objective μX c d γ η φ₀`. -/
theorem agnosticThresholdPolicy_optimal_general {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (c d : ℝ) (γ : SensorPolicy) (η : GeneralEstimator) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX)
    (hη2 : Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) μX) :
    objective μX c d (agnosticThresholdPolicy c φ₀ η.xHat₀)
        (EstimatorPolicy (η.xHat₀, η.xHat₁)) (agnosticJammer φ₀ hφ) ≤
      objective μX c d γ η (agnosticJammer φ₀ hφ) :=
  (agnosticThresholdPolicy_optimal c d γ (η.xHat₀, η.xHat₁) hφ hX2).trans
    (objective_estimatorPolicy_le_general γ η (agnosticJammer φ₀ hφ) hX2 hη2)

/-- Strict-threshold general-estimator counterpart of Proposition 1. -/
theorem agnosticThresholdPolicyStrict_optimal_general {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (c d : ℝ) (γ : SensorPolicy) (η : GeneralEstimator) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX)
    (hη2 : Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) μX) :
    objective μX c d (agnosticThresholdPolicyStrict c φ₀ η.xHat₀)
        (EstimatorPolicy (η.xHat₀, η.xHat₁)) (agnosticJammer φ₀ hφ) ≤
      objective μX c d γ η (agnosticJammer φ₀ hφ) :=
  (agnosticThresholdPolicyStrict_optimal c d γ (η.xHat₀, η.xHat₁) hφ hX2).trans
    (objective_estimatorPolicy_le_general γ η (agnosticJammer φ₀ hφ) hX2 hη2)

/-- Remark (`main.tex:404-406`): when `φ₀ = 1` and `0 < c`, the optimal threshold policy
degenerates to the "never transmit" policy `0`. -/
lemma agnosticThresholdPolicy_eq_zero_of_φ_eq_one {c xHat₀ : ℝ} (hc : 0 < c) (x : ℝ) :
    agnosticThresholdPolicy c 1 xHat₀ x = 0 := by
  rw [agnosticThresholdPolicy_apply]
  simp [hc.not_ge]

/-- Remark (`main.tex:404-406`): when `φ₀ = 1` and `0 ≤ c`, the strict threshold policy degenerates
to the "never transmit" policy `0`. -/
lemma agnosticThresholdPolicyStrict_eq_zero_of_φ_eq_one {c xHat₀ : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    agnosticThresholdPolicyStrict c 1 xHat₀ x = 0 := by
  rw [agnosticThresholdPolicyStrict_apply]
  simp [hc.not_gt]

/-- Remark (`main.tex:404-406`): for `φ₀ < 1` and `0 < c`, the silent region of
`agnosticThresholdPolicy` is the open interval `(x̂₀ - √(c/(1 - φ₀)), x̂₀ + √(c/(1 - φ₀)))`. -/
lemma agnosticThresholdPolicy_eq_zero_iff_mem_Ioo {c φ₀ xHat₀ x : ℝ}
    (hc : 0 < c) (hφ : φ₀ < 1) :
    agnosticThresholdPolicy c φ₀ xHat₀ x = 0 ↔
      x ∈ Ioo (xHat₀ - √(c / (1 - φ₀))) (xHat₀ + √(c / (1 - φ₀))) := by
  have h1φ : 0 < 1 - φ₀ := sub_pos.mpr hφ
  rw [agnosticThresholdPolicy_apply]
  constructor
  · intro h
    split_ifs at h with hle
    · norm_num at h
    · have hlt : (x - xHat₀) ^ 2 < c / (1 - φ₀) := by
        rw [lt_div_iff₀ h1φ]
        linarith
      have habs : |x - xHat₀| < √(c / (1 - φ₀)) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt
      rcases abs_lt.mp habs with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have habs : |x - xHat₀| < √(c / (1 - φ₀)) := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : (x - xHat₀) ^ 2 < c / (1 - φ₀) := by
      have := mul_self_lt_mul_self (abs_nonneg _) habs
      rwa [← sq, sq_abs, ← sq, Real.sq_sqrt (div_pos hc h1φ).le] at this
    have hnot : ¬ c ≤ (1 - φ₀) * (x - xHat₀) ^ 2 := by
      rw [not_le, ← lt_div_iff₀' h1φ]
      exact hsq
    simp [hnot]

/-- Remark (`main.tex:404-406`): for `φ₀ < 1` and `0 < c`, the threshold policy is symmetric around
`0` if and only if `x̂₀ = 0`. -/
theorem agnosticThresholdPolicy_symm_iff {c φ₀ xHat₀ : ℝ} (hc : 0 < c) (hφ : φ₀ < 1) :
    (∀ x : ℝ, agnosticThresholdPolicy c φ₀ xHat₀ (-x) = agnosticThresholdPolicy c φ₀ xHat₀ x) ↔
      xHat₀ = 0 := by
  constructor
  · intro hsymm
    by_contra hx0
    have h1φ : 0 < 1 - φ₀ := sub_pos.mpr hφ
    let r : ℝ := √(c / (1 - φ₀))
    have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hc h1φ)
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · let x : ℝ := -max r (-xHat₀)
      have hx_in : x ∈ Ioo (xHat₀ - r) (xHat₀ + r) := by
        dsimp only [x]
        rcases le_or_gt r (-xHat₀) with hrx | hrx
        · rw [max_eq_right hrx]
          constructor <;> linarith
        · rw [max_eq_left hrx.le]
          constructor <;> linarith
      have hmx_not : -x ∉ Ioo (xHat₀ - r) (xHat₀ + r) := by
        dsimp only [x]
        rw [neg_neg]
        rintro ⟨_, h2⟩
        have hle : r ≤ max r (-xHat₀) := le_max_left _ _
        linarith
      have h0 : agnosticThresholdPolicy c φ₀ xHat₀ x = 0 :=
        (agnosticThresholdPolicy_eq_zero_iff_mem_Ioo hc hφ).mpr hx_in
      have h1 : agnosticThresholdPolicy c φ₀ xHat₀ (-x) = 1 := by
        by_contra hne
        have h0' : agnosticThresholdPolicy c φ₀ xHat₀ (-x) = 0 := by
          rw [agnosticThresholdPolicy_apply] at hne ⊢
          split_ifs at hne ⊢
          · exfalso; exact hne rfl
          · rfl
        exact hmx_not ((agnosticThresholdPolicy_eq_zero_iff_mem_Ioo hc hφ).mp h0')
      have heq : (1 : ℝ) = 0 := h1.symm.trans ((hsymm x).trans h0)
      norm_num at heq
    · let x : ℝ := max r xHat₀
      have hx_in : x ∈ Ioo (xHat₀ - r) (xHat₀ + r) := by
        dsimp only [x]
        rcases le_or_gt r xHat₀ with hrx | hrx
        · rw [max_eq_right hrx]
          constructor <;> linarith
        · rw [max_eq_left hrx.le]
          constructor <;> linarith
      have hmx_not : -x ∉ Ioo (xHat₀ - r) (xHat₀ + r) := by
        dsimp only [x]
        rintro ⟨h1, _⟩
        have hle : r ≤ max r xHat₀ := le_max_left _ _
        linarith
      have h0 : agnosticThresholdPolicy c φ₀ xHat₀ x = 0 :=
        (agnosticThresholdPolicy_eq_zero_iff_mem_Ioo hc hφ).mpr hx_in
      have h1 : agnosticThresholdPolicy c φ₀ xHat₀ (-x) = 1 := by
        by_contra hne
        have h0' : agnosticThresholdPolicy c φ₀ xHat₀ (-x) = 0 := by
          rw [agnosticThresholdPolicy_apply] at hne ⊢
          split_ifs at hne ⊢
          · exfalso; exact hne rfl
          · rfl
        exact hmx_not ((agnosticThresholdPolicy_eq_zero_iff_mem_Ioo hc hφ).mp h0')
      have heq : (1 : ℝ) = 0 := h1.symm.trans ((hsymm x).trans h0)
      norm_num at heq
  · rintro rfl x
    simp [agnosticThresholdPolicy_apply]

/-! ### Symmetric Rearrangements and Hardy–Littlewood Inequality (`Burchard:2009`) -/

/-- Symmetric rearrangement `D*` of a subset `D ⊆ ℝ`: the open interval centered at `0` with the
same Lebesgue measure as `D`, realized canonically via `MeasureTheory.symmetrizedBall volume D`. -/
noncomputable def symmSetRearr (D : Set ℝ) : Set ℝ :=
  MeasureTheory.symmetrizedBall volume D

theorem symmSetRearr_def (D : Set ℝ) :
    symmSetRearr D = MeasureTheory.symmetrizedBall volume D := by
  unfold symmSetRearr
  rfl

lemma volume_symmSetRearr (D : Set ℝ) : volume (symmSetRearr D) = volume D := by
  rw [symmSetRearr_def, MeasureTheory.measure_symmetrizedBall]

lemma isOpen_symmSetRearr (D : Set ℝ) : IsOpen (symmSetRearr D) := by
  rw [symmSetRearr_def]
  exact MeasureTheory.isOpen_symmetrizedBall volume D

lemma symmSetRearr_eq_Ioo {D : Set ℝ} (hD : volume D ≠ ∞) :
    symmSetRearr D = Ioo (-(volume.real D / 2)) (volume.real D / 2) := by
  have hball : volume (Metric.ball (0 : ℝ) (volume.real D / 2)) = volume D := by
    rw [Real.volume_ball]
    have h2 : 2 * (volume.real D / 2) = volume.real D := by ring
    rw [h2, Measure.real_def, ENNReal.ofReal_toReal hD]
  rw [symmSetRearr_def, MeasureTheory.symmetrizedBall_eq_ball_of_measure_ball_eq volume hball,
    Real.ball_eq_Ioo]
  simp only [zero_sub, zero_add]

/-- Symmetric decreasing rearrangement `f↓` of `f : ℝ → ℝ`, defined by the layer-cake formula
`f↓(x) = ∫₀^∞ 1(x ∈ {ξ | f(ξ) > t}*) dt` (`main.tex:450-455`). -/
noncomputable def symmDecRearr (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (symmSetRearr {ξ : ℝ | t < g ξ}).indicator (1 : ℝ → ℝ) x

theorem symmDecRearr_def (g : ℝ → ℝ) (x : ℝ) :
    symmDecRearr g x =
      ∫ t in Ioi (0 : ℝ), (symmSetRearr {ξ : ℝ | t < g ξ}).indicator (1 : ℝ → ℝ) x := by
  unfold symmDecRearr
  rfl

/-- Exact bridge between the layer-cake definition `symmDecRearr` and `TauCeti.schwarzRearrangement`
for every function `g : ℝ → ℝ` and every `x : ℝ`. -/
theorem symmDecRearr_eq_toReal_schwarz (g : ℝ → ℝ) (x : ℝ) :
    symmDecRearr g x =
      (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x).toReal := by
  let S : ℝ≥0∞ := TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x
  have hmem : ∀ t : ℝ, 0 < t →
      (x ∈ symmSetRearr {ξ : ℝ | t < g ξ} ↔ ENNReal.ofReal t < S) := fun t ht ↦ by
    rw [symmSetRearr_def, MeasureTheory.mem_symmetrizedBall_iff]
    have hset : {ξ : ℝ | t < g ξ} = {ξ : ℝ | ENNReal.ofReal t < ENNReal.ofReal (g ξ)} := by
      ext ξ
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans h)).mpr h
      · intro h
        have hpos : 0 < ENNReal.ofReal (g ξ) := (ENNReal.ofReal_pos.mpr ht).trans h
        exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp hpos)).mp h
    rw [hset]
    exact (TauCeti.lt_schwarzRearrangement_iff volume).symm
  rw [symmDecRearr_def]
  change (∫ t in Ioi (0 : ℝ), (symmSetRearr {ξ : ℝ | t < g ξ}).indicator (1 : ℝ → ℝ) x) = S.toReal
  rcases eq_or_ne S ∞ with hS | hS
  · rw [hS, ENNReal.toReal_top]
    have hfun : EqOn (fun t : ℝ ↦ (symmSetRearr {ξ : ℝ | t < g ξ}).indicator (1 : ℝ → ℝ) x)
        (fun _ ↦ (1 : ℝ)) (Ioi 0) := fun t ht ↦ by
      have hm : x ∈ symmSetRearr {ξ : ℝ | t < g ξ} := by
        rw [hmem t ht, hS]
        exact ENNReal.ofReal_lt_top
      simp [hm]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun]
    have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi 0) volume := by
      rw [integrableOn_const_iff]
      simp
    exact integral_undef hnot
  · set a : ℝ := S.toReal
    have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
    have hfun : EqOn (fun t : ℝ ↦ (symmSetRearr {ξ : ℝ | t < g ξ}).indicator (1 : ℝ → ℝ) x)
        ((Ioo 0 a).indicator (1 : ℝ → ℝ)) (Ioi 0) := fun t ht ↦ by
      have hlt_iff : ENNReal.ofReal t < S ↔ t < a := by
        rw [← ENNReal.ofReal_toReal hS]
        change ENNReal.ofReal t < ENNReal.ofReal a ↔ t < a
        constructor
        · intro h
          by_contra hle
          push Not at hle
          exact h.not_ge (ENNReal.ofReal_le_ofReal hle)
        · intro h
          exact (ENNReal.ofReal_lt_ofReal_iff (ht.trans h)).mpr h
      by_cases hta : t < a
      · have hm : x ∈ symmSetRearr {ξ : ℝ | t < g ξ} := (hmem t ht).mpr (hlt_iff.mpr hta)
        have hioo : t ∈ Ioo 0 a := ⟨ht, hta⟩
        simp [hm, hioo]
      · have hm : x ∉ symmSetRearr {ξ : ℝ | t < g ξ} := by
          rw [hmem t ht, hlt_iff]
          exact hta
        have hioo : t ∉ Ioo 0 a := fun ⟨_, h⟩ ↦ hta h
        simp [hm, hioo]
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr Ioo_subset_Ioi_self]
    simp only [Pi.one_apply, setIntegral_const, Real.volume_real_Ioo_of_le ha_nn, sub_zero,
      smul_eq_mul, mul_one]

lemma symmDecRearr_nonneg (g : ℝ → ℝ) (x : ℝ) : 0 ≤ symmDecRearr g x := by
  rw [symmDecRearr_eq_toReal_schwarz]
  exact ENNReal.toReal_nonneg

lemma measurable_symmDecRearr (g : ℝ → ℝ) : Measurable (symmDecRearr g) := by
  have hfn : symmDecRearr g =
      fun x ↦ (TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x).toReal := by
    ext x
    exact symmDecRearr_eq_toReal_schwarz g x
  rw [hfn]
  exact (TauCeti.measurable_schwarzRearrangement volume _).ennreal_toReal

/-- If `g : ℝ → ℝ` is measurable and vanishes at infinity
(`∀ t > 0, volume {ξ | t < g ξ} ≠ ∞`), then its Schwarz rearrangement is finite almost
everywhere, so `ENNReal.ofReal (symmDecRearr g x)` matches
`TauCeti.schwarzRearrangement volume (ofReal ∘ g) x` almost everywhere. -/
lemma ofReal_symmDecRearr_ae_eq {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_van : ∀ t : ℝ, 0 < t → volume {ξ : ℝ | t < g ξ} ≠ ∞) :
    ∀ᵐ x ∂volume,
      ENNReal.ofReal (symmDecRearr g x) =
        TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x := by
  have hne : ∀ x : ℝ, x ≠ 0 →
      TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x ≠ ∞ := by
    intro x hx0
    have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hball_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : ℝ) ‖x‖) := by
      rw [Real.volume_ball, ENNReal.ofReal_pos]
      linarith
    let A : ℕ → Set ℝ := fun n ↦ {ξ : ℝ | ((n : ℝ) + 1) < g ξ}
    have hA_meas : ∀ n : ℕ, NullMeasurableSet (A n) volume := fun n ↦
      (measurableSet_lt measurable_const hg_meas).nullMeasurableSet
    have hA_anti : Antitone A := fun m n hmn ξ hξ ↦ by
      dsimp only [A, mem_ofPred_eq] at hξ ⊢
      have hmnR : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
      linarith
    have hA_fin : ∃ n : ℕ, volume (A n) ≠ ∞ :=
      ⟨0, by simpa [A] using hg_van 1 zero_lt_one⟩
    have hA_inter : (⋂ n : ℕ, A n) = ∅ := by
      ext ξ
      simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A, mem_ofPred_eq, not_lt]
      obtain ⟨n, hn⟩ := exists_nat_gt (g ξ)
      exact ⟨n, by linarith⟩
    have htend : Tendsto (fun n : ℕ ↦ volume (A n)) atTop (𝓝 0) := by
      have hlim := MeasureTheory.tendsto_measure_iInter_atTop hA_meas hA_anti hA_fin
      simpa [Function.comp_def, hA_inter, measure_empty] using hlim
    obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hball_pos)).exists
    have hle : TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x ≤
        ENNReal.ofReal ((n : ℝ) + 1) := by
      by_contra hgt
      rw [not_le, TauCeti.lt_schwarzRearrangement_iff] at hgt
      have hset : {y : ℝ | ENNReal.ofReal ((n : ℝ) + 1) < ENNReal.ofReal (g y)} = A n := by
        ext y
        simp only [mem_ofPred_eq, A]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        constructor
        · intro h
          have hpos : 0 < ENNReal.ofReal (g y) := (ENNReal.ofReal_pos.mpr hn1).trans h
          exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.mp hpos)).mp h
        · intro h
          exact (ENNReal.ofReal_lt_ofReal_iff (hn1.trans h)).mpr h
      rw [hset] at hgt
      exact lt_asymm hn hgt
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hae_ne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae_ne0] with x hx0
  rw [symmDecRearr_eq_toReal_schwarz, ENNReal.ofReal_toReal (hne x hx0)]

/-- Symmetric unimodal nonnegative continuous functions around `0` equal their own symmetric
decreasing rearrangement. -/
lemma symmDecRearr_eq_of_isSymmetricUnimodal {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ x : ℝ, 0 ≤ f x) (hsu : IsSymmetricUnimodal f 0) (x : ℝ) :
    symmDecRearr f x = f x := by
  rw [symmDecRearr_eq_toReal_schwarz]
  have hanti : ∀ u v : ℝ, ‖u‖ ≤ ‖v‖ → f v ≤ f u := fun u v huv ↦ by
    simpa [Real.norm_eq_abs] using hsu.antitone_abs_zero huv
  rw [MeasureTheory.schwarzRearrangement_eq_of_radial_antitone hf_cont hanti x,
    ENNReal.toReal_ofReal (hf_nn x)]

/-- Translation invariance of `symmDecRearr`. -/
lemma symmDecRearr_translate (g : ℝ → ℝ) (a x : ℝ) :
    symmDecRearr (fun z ↦ g (z - a)) x = symmDecRearr g x := by
  rw [symmDecRearr_def, symmDecRearr_def]
  congr 1
  ext t
  have hset : {ξ : ℝ | t < g (ξ - a)} = (fun ξ ↦ (-a) + ξ) ⁻¹' {ξ : ℝ | t < g ξ} := by
    ext ξ
    simp [sub_eq_add_neg, add_comm]
  have hvol : volume {ξ : ℝ | t < g (ξ - a)} = volume {ξ : ℝ | t < g ξ} := by
    rw [hset]
    exact MeasureTheory.measure_preimage_add volume (-a) {ξ : ℝ | t < g ξ}
  simp only [symmSetRearr_def, MeasureTheory.symmetrizedBall_def, hvol]

/-- **Hardy–Littlewood Inequality (`Burchard:2009`, `main.tex:460-466`)**: extended-real version
for measurable nonnegative functions vanishing at infinity. -/
theorem hardyLittlewood_lintegral {g h : ℝ → ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ x : ℝ, 0 ≤ g x)
    (hg_van : ∀ t : ℝ, 0 < t → volume {ξ : ℝ | t < g ξ} ≠ ∞)
    (hh_van : ∀ t : ℝ, 0 < t → volume {ξ : ℝ | t < h ξ} ≠ ∞) :
    ∫⁻ x : ℝ, ENNReal.ofReal (g x * h x) ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (symmDecRearr g x * symmDecRearr h x) := by
  have h1 : (∫⁻ x : ℝ, ENNReal.ofReal (g x * h x)) =
      ∫⁻ x : ℝ, ENNReal.ofReal (g x) * ENNReal.ofReal (h x) := by
    refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
    exact ENNReal.ofReal_mul (hg_nn x)
  have h2 : (∫⁻ x : ℝ, ENNReal.ofReal (g x) * ENNReal.ofReal (h x)) ≤
      ∫⁻ x : ℝ, TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x *
        TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (h z)) x :=
    TauCeti.lintegral_mul_le_lintegral_schwarzRearrangement_mul volume
      (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable
      (ENNReal.measurable_ofReal.comp hh_meas).aemeasurable
  have h3 : (∫⁻ x : ℝ, TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (g z)) x *
        TauCeti.schwarzRearrangement volume (fun z ↦ ENNReal.ofReal (h z)) x) =
      ∫⁻ x : ℝ, ENNReal.ofReal (symmDecRearr g x * symmDecRearr h x) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ofReal_symmDecRearr_ae_eq hg_meas hg_van,
      ofReal_symmDecRearr_ae_eq hh_meas hh_van] with x hgx hhx
    rw [← hgx, ← hhx, ← ENNReal.ofReal_mul (symmDecRearr_nonneg g x)]
  rw [h1]
  exact h2.trans_eq h3

/-- **Hardy–Littlewood Inequality (`Burchard:2009`, `main.tex:460-466`)**: real Bochner-integral
version for nonnegative measurable functions vanishing at infinity whose rearranged product is
integrable. -/
theorem hardyLittlewood_integral {g h : ℝ → ℝ}
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_nn : ∀ x : ℝ, 0 ≤ g x) (hh_nn : ∀ x : ℝ, 0 ≤ h x)
    (hg_van : ∀ t : ℝ, 0 < t → volume {ξ : ℝ | t < g ξ} ≠ ∞)
    (hh_van : ∀ t : ℝ, 0 < t → volume {ξ : ℝ | t < h ξ} ≠ ∞)
    (h_int : Integrable (fun x : ℝ ↦ symmDecRearr g x * symmDecRearr h x) volume) :
    Integrable (fun x : ℝ ↦ g x * h x) volume ∧
      ∫ x : ℝ, g x * h x ≤ ∫ x : ℝ, symmDecRearr g x * symmDecRearr h x := by
  have hlin := hardyLittlewood_lintegral hg_meas hh_meas hg_nn hg_van hh_van
  have hnn_rearr : ∀ x, 0 ≤ symmDecRearr g x * symmDecRearr h x :=
    fun x ↦ mul_nonneg (symmDecRearr_nonneg g x) (symmDecRearr_nonneg h x)
  have hrhs_lt : (∫⁻ x : ℝ, ENNReal.ofReal (symmDecRearr g x * symmDecRearr h x)) < ∞ := by
    have hfin : HasFiniteIntegral (fun x ↦ symmDecRearr g x * symmDecRearr h x) volume :=
      h_int.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hnn_rearr)] at hfin
    exact hfin
  have hlhs_lt : (∫⁻ x : ℝ, ENNReal.ofReal (g x * h x)) < ∞ := hlin.trans_lt hrhs_lt
  have hgh_int : Integrable (fun x : ℝ ↦ g x * h x) volume := by
    refine ⟨(hg_meas.mul hh_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x ↦ mul_nonneg (hg_nn x) (hh_nn x))]
    exact hlhs_lt
  refine ⟨hgh_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ mul_nonneg (hg_nn x) (hh_nn x))
      hgh_int.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hnn_rearr) h_int.aestronglyMeasurable]
  exact ENNReal.toReal_mono hrhs_lt.ne hlin

/-! ### Optimal Estimator for Symmetric Unimodal Densities (`thm: optimal_estimator`) -/

/-- Quadratic-loss decomposition around the mean `μ = E[X]`. -/
lemma integral_sub_sq_eq_add_sq {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (a : ℝ) :
    ∫ x : ℝ, (x - a) ^ 2 ∂μX =
      ∫ x : ℝ, (x - ∫ z : ℝ, z ∂μX) ^ 2 ∂μX + (a - ∫ z : ℝ, z ∂μX) ^ 2 := by
  set μ : ℝ := ∫ z : ℝ, z ∂μX
  have hX1 : Integrable (fun x : ℝ ↦ x) μX := by
    have hdom : Integrable (fun x : ℝ ↦ 1 + x ^ 2) μX := (integrable_const (1 : ℝ)).add hX2
    refine hdom.mono' measurable_id.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg x, sq_abs x]
  have hsub_sq : Integrable (fun x : ℝ ↦ (x - μ) ^ 2) μX := integrable_sub_sq_of_sq hX2 μ
  have hcross : Integrable (fun x : ℝ ↦ 2 * (μ - a) * (x - μ)) μX :=
    (hX1.sub (integrable_const μ)).const_mul (2 * (μ - a))
  have hconst : Integrable (fun _ : ℝ ↦ (a - μ) ^ 2) μX := integrable_const _
  have hident : (fun x : ℝ ↦ (x - a) ^ 2) =
      fun x ↦ (x - μ) ^ 2 + 2 * (μ - a) * (x - μ) + (a - μ) ^ 2 := by
    ext x
    ring
  have hadd1 := integral_add (hsub_sq.add hcross) hconst
  have hadd2 := integral_add hsub_sq hcross
  dsimp only [Pi.add_apply] at hadd1 hadd2
  rw [hident, hadd1, hadd2]
  have hzero : ∫ x : ℝ, 2 * (μ - a) * (x - μ) ∂μX = 0 := by
    rw [integral_const_mul, integral_sub hX1 (integrable_const μ), integral_const]
    simp [μ]
  rw [hzero, add_zero, integral_const]
  simp

private lemma integrable_vanish_at_top {u : ℝ → ℝ} (hu_meas : Measurable u)
    (hu_nn : ∀ x : ℝ, 0 ≤ u x) (hu_int : Integrable u volume) :
    ∀ t : ℝ, 0 < t → volume {ξ : ℝ | t < u ξ} ≠ ∞ := by
  intro t ht
  have hmul : ENNReal.ofReal t * volume {ξ : ℝ | ENNReal.ofReal t ≤ ENNReal.ofReal (u ξ)} ≤
      ∫⁻ ξ : ℝ, ENNReal.ofReal (u ξ) :=
    mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hu_meas).aemeasurable
      (ENNReal.ofReal t)
  have hsub : {ξ : ℝ | t < u ξ} ⊆ {ξ : ℝ | ENNReal.ofReal t ≤ ENNReal.ofReal (u ξ)} :=
    fun ξ hξ ↦ ENNReal.ofReal_le_ofReal hξ.le
  have hfin : (∫⁻ ξ : ℝ, ENNReal.ofReal (u ξ)) < ∞ := by
    have h0 := hu_int.hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_ofReal (.of_forall hu_nn)] at h0
  have hlt : ENNReal.ofReal t * volume {ξ : ℝ | t < u ξ} < ∞ := by
    have hm : ENNReal.ofReal t * volume {ξ : ℝ | t < u ξ} ≤
        ENNReal.ofReal t * volume {ξ : ℝ | ENNReal.ofReal t ≤ ENNReal.ofReal (u ξ)} := by
      gcongr
    exact (hm.trans hmul).trans_lt hfin
  have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  intro htop
  rw [htop, ENNReal.mul_top ht0] at hlt
  exact (lt_irrefl (∞ : ℝ≥0∞)) hlt

/-- Core Hardy–Littlewood bound (`neq: h_x_0` in `main.tex:486-488`): centering `x̂₀` at the mean
`μ = E[X]` minimizes `∫ min ((1 - φ₀)(x - x̂₀)², c) f(x) dx` when `f` is symmetric and unimodal
around `μ`. -/
lemma integral_min_sub_sq_ge_mean {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f (∫ x : ℝ, x ∂(sourceMeasure f)))
    {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1) (c xHat₀ : ℝ) :
    ∫ x : ℝ, min ((1 - φ₀) * (x - ∫ z : ℝ, z ∂(sourceMeasure f)) ^ 2) c ∂(sourceMeasure f) ≤
      ∫ x : ℝ, min ((1 - φ₀) * (x - xHat₀) ^ 2) c ∂(sourceMeasure f) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  rcases hφ.2.eq_or_lt with rfl | hφlt
  · simp
  have h1φ : 0 < 1 - φ₀ := sub_pos.mpr hφlt
  rcases le_or_gt c 0 with hc0 | hcpos
  · have heq : ∀ a : ℝ,
        (fun x : ℝ ↦ min ((1 - φ₀) * (x - a) ^ 2) c) = fun _ ↦ c := fun a ↦ by
      ext x
      exact min_eq_right (hc0.trans (mul_nonneg h1φ.le (sq_nonneg _)))
    rw [heq _, heq _]
  set μ : ℝ := ∫ z : ℝ, z ∂(sourceMeasure f)
  set M : ℝ := c / (1 - φ₀)
  have hM : 0 < M := div_pos hcpos h1φ
  let f₀ : ℝ → ℝ := fun z ↦ f (μ + z)
  have hf₀_cont : Continuous f₀ := hf.continuous.comp (continuous_const.add continuous_id)
  have hf₀_meas : Measurable f₀ := hf₀_cont.measurable
  have hf₀_nn : ∀ z : ℝ, 0 ≤ f₀ z := fun z ↦ hf.nonneg (μ + z)
  have hf₀_int : Integrable f₀ volume := by
    simpa [f₀, add_comm] using hf.integrable.comp_add_left μ
  have hf₀_su : IsSymmetricUnimodal f₀ 0 := by
    refine ⟨fun z ↦ ?_, fun u v huv hle ↦ ?_⟩
    · dsimp only [f₀]
      simpa [sub_eq_add_neg] using hsu.symm z
    · dsimp only [f₀]
      simpa [zero_add] using hsu.antitone_right u v huv hle
  let g : ℝ → ℝ → ℝ := fun a z ↦ max (M - (z - a) ^ 2) 0
  have hg_cont : ∀ a : ℝ, Continuous (g a) := fun a ↦ by
    dsimp only [g]
    fun_prop
  have hg_meas : ∀ a : ℝ, Measurable (g a) := fun a ↦ (hg_cont a).measurable
  have hg_nn : ∀ a z : ℝ, 0 ≤ g a z := fun a z ↦ le_max_right _ _
  have hg_le : ∀ a z : ℝ, g a z ≤ M := fun a z ↦
    max_le (sub_le_self M (sq_nonneg _)) hM.le
  have hg_van : ∀ a t : ℝ, 0 < t → volume {ξ : ℝ | t < g a ξ} ≠ ∞ := fun a t ht ↦ by
    have hsub : {ξ : ℝ | t < g a ξ} ⊆ Icc (a - √M) (a + √M) := by
      intro ξ hξ
      have hpos : t < M - (ξ - a) ^ 2 := by
        dsimp only [g, mem_ofPred_eq] at hξ
        exact (lt_max_iff.mp hξ).resolve_right (not_lt.mpr ht.le)
      have hsq : (ξ - a) ^ 2 ≤ M := by linarith
      have habs : |ξ - a| ≤ √M := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq
      rcases abs_le.mp habs with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    exact ne_top_of_le_ne_top (by simp : volume (Icc (a - √M) (a + √M)) ≠ ∞)
      (measure_mono hsub)
  have hf₀_rearr : ∀ z : ℝ, symmDecRearr f₀ z = f₀ z :=
    symmDecRearr_eq_of_isSymmetricUnimodal hf₀_cont hf₀_nn hf₀_su
  have hg0_su : IsSymmetricUnimodal (g 0) 0 := by
    refine ⟨fun z ↦ ?_, fun u v huv hle ↦ ?_⟩
    · dsimp only [g]
      simp [sub_zero, zero_sub]
    · dsimp only [g]
      simp only [zero_add, sub_zero]
      exact max_le_max_right 0 (sub_le_sub_left (by nlinarith) M)
  have hg0_rearr : ∀ z : ℝ, symmDecRearr (g 0) z = g 0 z :=
    symmDecRearr_eq_of_isSymmetricUnimodal (hg_cont 0) (hg_nn 0) hg0_su
  have hga_rearr : ∀ a z : ℝ, symmDecRearr (g a) z = g 0 z := fun a z ↦ by
    have htr : g a = fun y ↦ g 0 (y - a) := by
      ext y
      simp [g]
    rw [htr, symmDecRearr_translate, hg0_rearr]
  have hint_gf : ∀ a : ℝ, Integrable (fun z : ℝ ↦ g a z * f₀ z) volume := fun a ↦ by
    refine (hf₀_int.const_mul M).mono' ((hg_meas a).mul hf₀_meas).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn a z), abs_of_nonneg (hf₀_nn z)]
    exact mul_le_mul_of_nonneg_right (hg_le a z) (hf₀_nn z)
  have hrearr_int : Integrable (fun z : ℝ ↦ symmDecRearr (g (xHat₀ - μ)) z * symmDecRearr f₀ z)
      volume := by
    refine (hint_gf 0).congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [hga_rearr, hf₀_rearr]
  have hHL : ∫ z : ℝ, g (xHat₀ - μ) z * f₀ z ≤ ∫ z : ℝ, g 0 z * f₀ z := by
    simpa only [hga_rearr, hf₀_rearr] using
      (hardyLittlewood_integral (hg_meas (xHat₀ - μ)) hf₀_meas (hg_nn (xHat₀ - μ)) hf₀_nn
        (hg_van (xHat₀ - μ)) (integrable_vanish_at_top hf₀_meas hf₀_nn hf₀_int) hrearr_int).2
  have hrepr : ∀ a : ℝ,
      ∫ x : ℝ, min ((1 - φ₀) * (x - a) ^ 2) c ∂(sourceMeasure f) =
        c * (∫ z : ℝ, f₀ z) - (1 - φ₀) * ∫ z : ℝ, g (a - μ) z * f₀ z := fun a ↦ by
    rw [integral_sourceMeasure_real hf]
    have hshift : (∫ x : ℝ, min ((1 - φ₀) * (x - a) ^ 2) c * f x) =
        ∫ z : ℝ, min ((1 - φ₀) * (z - (a - μ)) ^ 2) c * f₀ z := by
      rw [← integral_add_left_eq_self (fun x ↦ min ((1 - φ₀) * (x - a) ^ 2) c * f x) μ]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have hlin : μ + z - a = z - (a - μ) := by ring
      dsimp only [f₀]
      rw [hlin]
    rw [hshift]
    have hpt : (fun z : ℝ ↦ min ((1 - φ₀) * (z - (a - μ)) ^ 2) c * f₀ z) =
        fun z ↦ c * f₀ z - (1 - φ₀) * (g (a - μ) z * f₀ z) := by
      ext z
      have hm : min ((1 - φ₀) * (z - (a - μ)) ^ 2) c = c - (1 - φ₀) * g (a - μ) z := by
        dsimp only [g]
        have hM1 : (1 - φ₀) * M = c := mul_div_cancel₀ c h1φ.ne'
        rcases le_total ((z - (a - μ)) ^ 2) M with hle | hge
        · rw [min_eq_left (by nlinarith), max_eq_left (sub_nonneg.mpr hle)]
          nlinarith
        · rw [min_eq_right (by nlinarith), max_eq_right (sub_nonpos.mpr hge)]
          ring
      rw [hm]
      ring
    have hsub_int := integral_sub (hf₀_int.const_mul c) ((hint_gf (a - μ)).const_mul (1 - φ₀))
    rw [hpt, hsub_int, integral_const_mul, integral_const_mul]
  rw [hrepr μ, hrepr xHat₀, sub_self]
  have hmul := mul_le_mul_of_nonneg_left hHL h1φ.le
  exact sub_le_sub_left hmul _

/-- **Theorem 1 (`thm: optimal_estimator`)**, reduced-objective form: for a symmetric unimodal PDF
around `E[X]`, `x̂⋆ = (E[X], E[X])` minimizes `eq:new_objective` over all `x̂ ∈ ℝ²`. -/
theorem optimal_estimator_reduced {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f (∫ x : ℝ, x ∂(sourceMeasure f)))
    (c d : ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1) (xHat : ℝ × ℝ) :
    let μ := ∫ x : ℝ, x ∂(sourceMeasure f)
    objective (sourceMeasure f) c d (agnosticThresholdPolicy c φ₀ μ) (EstimatorPolicy (μ, μ))
        (agnosticJammer φ₀ hφ) ≤
      objective (sourceMeasure f) c d (agnosticThresholdPolicy c φ₀ xHat.1) (EstimatorPolicy xHat)
        (agnosticJammer φ₀ hφ) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 : Integrable (fun x : ℝ ↦ x ^ 2) (sourceMeasure f) := integrable_sq_sourceMeasure hf
  dsimp only
  rw [objective_agnosticThreshold_eq c d (_, _) hφ hX2,
    objective_agnosticThreshold_eq c d xHat hφ hX2]
  refine add_le_add (integral_min_sub_sq_ge_mean hf hsu hφ c xHat.1) ?_
  refine mul_le_mul_of_nonneg_left ?_ hφ.1
  rw [integral_sub_sq_eq_add_sq hX2 xHat.2]
  linarith [sq_nonneg (xHat.2 - ∫ z : ℝ, z ∂(sourceMeasure f))]

/-- **Theorem 1 (`thm: optimal_estimator`)**, joint-optimality form over all sensor policies `γ`
and general estimators `η`. -/
theorem optimal_estimator_joint {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f (∫ x : ℝ, x ∂(sourceMeasure f)))
    (c d : ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (γ : SensorPolicy) (η : GeneralEstimator)
    (hη2 : Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) (sourceMeasure f)) :
    let μ := ∫ x : ℝ, x ∂(sourceMeasure f)
    objective (sourceMeasure f) c d (agnosticThresholdPolicy c φ₀ μ) (EstimatorPolicy (μ, μ))
        (agnosticJammer φ₀ hφ) ≤
      objective (sourceMeasure f) c d γ η (agnosticJammer φ₀ hφ) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 : Integrable (fun x : ℝ ↦ x ^ 2) (sourceMeasure f) := integrable_sq_sourceMeasure hf
  exact (optimal_estimator_reduced hf hsu c d hφ (η.xHat₀, η.xHat₁)).trans
    (agnosticThresholdPolicy_optimal_general c d γ η hφ hX2 hη2)

/-- Strict-threshold version of Theorem 1 (`thm: optimal_estimator`) used in Theorem 3. -/
theorem optimal_estimator_joint_strict {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f (∫ x : ℝ, x ∂(sourceMeasure f)))
    (c d : ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1)
    (γ : SensorPolicy) (η : GeneralEstimator)
    (hη2 : Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) (sourceMeasure f)) :
    let μ := ∫ x : ℝ, x ∂(sourceMeasure f)
    objective (sourceMeasure f) c d (agnosticThresholdPolicyStrict c φ₀ μ) (EstimatorPolicy (μ, μ))
        (agnosticJammer φ₀ hφ) ≤
      objective (sourceMeasure f) c d γ η (agnosticJammer φ₀ hφ) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 : Integrable (fun x : ℝ ↦ x ^ 2) (sourceMeasure f) := integrable_sq_sourceMeasure hf
  dsimp only
  rw [objective_agnosticThresholdStrict_eq c d (_, _) hφ hX2,
    ← objective_agnosticThreshold_eq c d (_, _) hφ hX2]
  exact optimal_estimator_joint hf hsu c d hφ γ η hη2

end Papers.arxiv_2204_00148
