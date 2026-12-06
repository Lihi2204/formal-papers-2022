/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1 (SPSA1-A-arxiv.tex), https://arxiv.org/abs/2203.03075. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_03075.Algorithm
public import Papers.arxiv_2203_03075.Bias
public import PaperLib.Probability.StochasticApproximation.AsymptoticNormality
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.MartingaleNoise
public import PaperLib.Probability.StochasticApproximation.Pseudotrajectory
public import PaperLib.Probability.StochasticApproximation.AttractorTrap
public import TauCeti.Analysis.ODE.Gronwall.TwoSided

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Statistics.Bayesian.MeanSquareError
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Monotone

/-!
# Strong Convergence of SPSA1-A (–, )

Formalization of Assumptions 1–5 (–), the noise second-moment and
Kushner–Clark tail-window bounds (`Eq. (p2)`), local-neighborhood Benaïm–Kushner–Clark ODE
tracking without global Lipschitz assumptions on `∇f`, and Proposition 1 (,
almost-sure convergence `x̂_k → x*`) from Shiru Li, Yong Xia, and Zi Xu, *Simultaneous perturbation
stochastic approximation: towards one-measurement per iteration* (arXiv:2203.03075v1, Section 2.2
and Appendix C).

## Main declarations

* `Papers.arxiv_2203_03075.IsSpsa1AGainSchedule`,
  `Papers.arxiv_2203_03075.HasBoundedSpsaNoise`,
  `Papers.arxiv_2203_03075.IsAsymptoticallyStableEquilibrium`,
  `Papers.arxiv_2203_03075.HasUniformThirdDerivAlongIterates`,
  `Papers.arxiv_2203_03075.IsBoundedAndVisitsBasinIO`: Assumptions 1–5 and Lemma 2 regularity.
* `Papers.arxiv_2203_03075.integral_norm_spsaNoise_sq_le`,
  `Papers.arxiv_2203_03075.ae_isKushnerClarkNoise_spsaNoise`: second-moment bound and almost-sure
  Kushner–Clark noise property (`Eq. (p2)`).
* `Papers.arxiv_2203_03075.ae_tendsto_spsaBias_zero`: almost-sure vanishing of `spsaBias`.
* `Papers.arxiv_2203_03075.spsa1A_tendsto_ae`: Proposition 1.

## Source correspondence

* – (`SPSA1-A-arxiv.tex`, L304–327) and  (L282–291).
*  (`SPSA1-A-arxiv.tex`, L330–335; proof and , L590–644).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2203_03075

/-! ### 1. Assumptions 1–5 (–) -/

/-- **Assumption 1** of Li, Xia, and Xu (arXiv:2203.03075v1): positive vanishing
step-size and perturbation schedules `a_k, c_k > 0` with `∑ a_k = ∞` and `∑ (a_k / c_k)² < ∞`. -/
@[expose] def IsSpsa1AGainSchedule (a c : ℕ → ℝ) : Prop :=
  (∀ k, 0 < a k) ∧ (∀ k, 0 < c k) ∧ Tendsto a atTop (𝓝 0) ∧ ¬ Summable a ∧
    Tendsto c atTop (𝓝 0) ∧ Summable (fun k ↦ (a k / c k) ^ 2)

/-- Characterization of `IsSpsa1AGainSchedule`. -/
@[simp] lemma isSpsa1AGainSchedule_iff {a c : ℕ → ℝ} :
    IsSpsa1AGainSchedule a c ↔
      (∀ k, 0 < a k) ∧ (∀ k, 0 < c k) ∧ Tendsto a atTop (𝓝 0) ∧ ¬ Summable a ∧
        Tendsto c atTop (𝓝 0) ∧ Summable (fun k ↦ (a k / c k) ^ 2) :=
  Iff.rfl

/-- Under `IsSpsa1AGainSchedule a c`, `∑ a_k² < ∞` since `c_k → 0` and `∑ (a_k / c_k)² < ∞`. -/
theorem IsSpsa1AGainSchedule.summable_sq {a c : ℕ → ℝ} (h : IsSpsa1AGainSchedule a c) :
    Summable (fun k ↦ a k ^ 2) := by
  rcases h with ⟨_, hc_pos, _, _, hc_zero, hsum_div⟩
  obtain ⟨K, hK⟩ := (hc_zero.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
  refine (summable_nat_add_iff K).mp (Summable.of_nonneg_of_le (fun m ↦ sq_nonneg _) (fun m ↦ ?_)
    ((summable_nat_add_iff K).mpr hsum_div))
  have hcK : 0 < c (m + K) := hc_pos (m + K)
  have hc1 : c (m + K) ≤ 1 := (hK (m + K) (Nat.le_add_left K m)).le
  calc a (m + K) ^ 2 = (a (m + K) / c (m + K)) ^ 2 * c (m + K) ^ 2 := by
        field_simp [hcK.ne']
    _ ≤ (a (m + K) / c (m + K)) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
    _ = (a (m + K) / c (m + K)) ^ 2 := mul_one _

/-- Every `IsSpsa1AGainSchedule a c` has `a` as a Robbins–Monro step-size sequence. -/
theorem IsSpsa1AGainSchedule.isRobbinsMonroStepSize {a c : ℕ → ℝ} (h : IsSpsa1AGainSchedule a c) :
    ProbabilityTheory.IsRobbinsMonroStepSize a :=
  ProbabilityTheory.isRobbinsMonroStepSize_iff.mpr ⟨fun k ↦ (h.1 k).le, h.2.2.2.1, h.summable_sq⟩

/-- **Assumption 2** of Li, Xia, and Xu (arXiv:2203.03075v1): uniform
second-moment bounds `E[(ε_k^±)²] ≤ α₀` and `E[f(x̂_k ± c_k ξ_k)²] ≤ α₁` across all `k : ℕ`. -/
@[expose] def HasBoundedSpsaNoise {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℕ → ℝ)
    (xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)) (εPlus εMinus : ℕ → Ω → ℝ) : Prop :=
  ∃ α₀ > 0, ∃ α₁ > 0, ∀ k,
    Integrable (fun ω ↦ εPlus k ω ^ 2) P ∧
    Integrable (fun ω ↦ εMinus k ω ^ 2) P ∧
    Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2) P ∧
    Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω) ^ 2) P ∧
    (∫ ω, εPlus k ω ^ 2 ∂P ≤ α₀) ∧
    (∫ ω, εMinus k ω ^ 2 ∂P ≤ α₀) ∧
    (∫ ω, f (xHat k ω + c k • ξ k ω) ^ 2 ∂P ≤ α₁) ∧
    (∫ ω, f (xHat k ω - c k • ξ k ω) ^ 2 ∂P ≤ α₁)

/-- Characterization of `HasBoundedSpsaNoise`. -/
@[simp] lemma hasBoundedSpsaNoise_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℕ → ℝ}
    {xHat ξ : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ} :
    HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus ↔
      ∃ α₀ > 0, ∃ α₁ > 0, ∀ k,
        Integrable (fun ω ↦ εPlus k ω ^ 2) P ∧
        Integrable (fun ω ↦ εMinus k ω ^ 2) P ∧
        Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2) P ∧
        Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω) ^ 2) P ∧
        (∫ ω, εPlus k ω ^ 2 ∂P ≤ α₀) ∧
        (∫ ω, εMinus k ω ^ 2 ∂P ≤ α₀) ∧
        (∫ ω, f (xHat k ω + c k • ξ k ω) ^ 2 ∂P ≤ α₁) ∧
        (∫ ω, f (xHat k ω - c k • ξ k ω) ^ 2 ∂P ≤ α₁) :=
  Iff.rfl

/-- **Assumption 4** of Li, Xia, and Xu (arXiv:2203.03075v1): `xStar` is a
Lyapunov-stable and locally attractive equilibrium of the negative-gradient ODE flow
`dφ(t)/dt = -∇f(φ(t))`. -/
@[expose] def IsAsymptoticallyStableEquilibrium {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (φ : Flow ℝ (EuclideanSpace ℝ (Fin n)))
    (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ y : EuclideanSpace ℝ (Fin n), ∀ s : ℝ, HasDerivAt (fun τ ↦ φ τ y) (-gradient f (φ s y)) s) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ y, dist y xStar < δ → ∀ t ≥ 0, dist (φ t y) xStar < ε) ∧
    (∃ δ₀ > 0, ∀ y, dist y xStar < δ₀ → Tendsto (fun t ↦ φ t y) atTop (𝓝 xStar))

/-- Characterization of `IsAsymptoticallyStableEquilibrium`. -/
@[simp] lemma isAsymptoticallyStableEquilibrium_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    {xStar : EuclideanSpace ℝ (Fin n)} :
    IsAsymptoticallyStableEquilibrium f φ xStar ↔
      (∀ y : EuclideanSpace ℝ (Fin n), ∀ s : ℝ,
        HasDerivAt (fun τ ↦ φ τ y) (-gradient f (φ s y)) s) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y, dist y xStar < δ → ∀ t ≥ 0, dist (φ t y) xStar < ε) ∧
      (∃ δ₀ > 0, ∀ y, dist y xStar < δ₀ → Tendsto (fun t ↦ φ t y) atTop (𝓝 xStar)) :=
  Iff.rfl

/-- **Lemma 2 uniform third-derivative regularity along iterates**: there exists
`r > 0` such that almost surely, for some `K : ℕ`, `f` is `C³` with uniformly bounded third
Fréchet derivative on `⋃ m ≥ K, Metric.ball (x̂_m) r`. -/
@[expose] def HasUniformThirdDerivAlongIterates {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ r > 0, ∀ᵐ ω ∂P, ∃ K : ℕ,
    ContDiffOn ℝ 3 f (⋃ m ≥ K, Metric.ball (xHat m ω) r) ∧
      ∃ M₃ : ℝ, 0 ≤ M₃ ∧
        ∀ x ∈ ⋃ m ≥ K, Metric.ball (xHat m ω) r, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃

/-- Characterization of `HasUniformThirdDerivAlongIterates`. -/
@[simp] lemma hasUniformThirdDerivAlongIterates_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} :
    HasUniformThirdDerivAlongIterates P f xHat ↔
      ∃ r > 0, ∀ᵐ ω ∂P, ∃ K : ℕ,
        ContDiffOn ℝ 3 f (⋃ m ≥ K, Metric.ball (xHat m ω) r) ∧
          ∃ M₃ : ℝ, 0 ≤ M₃ ∧
            ∀ x ∈ ⋃ m ≥ K, Metric.ball (xHat m ω) r, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M₃ :=
  Iff.rfl

/-- **Assumptions 3 & 5** of Li, Xia, and Xu (arXiv:2203.03075v1): almost surely,
`(x̂_k)` is bounded and visits a compact subset `S` of `basinOfAttraction φ {xStar}` infinitely
often. -/
@[expose] def IsBoundedAndVisitsBasinIO {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    {n : ℕ} (φ : Flow ℝ (EuclideanSpace ℝ (Fin n))) (xStar : EuclideanSpace ℝ (Fin n))
    (xHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᵐ ω ∂P, Bornology.IsBounded (Set.range (fun k ↦ xHat k ω)) ∧
    ∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧
      S ⊆ Dynamics.Semigroup.basinOfAttraction φ ({xStar} : Set _) ∧
      ∀ K : ℕ, ∃ k ≥ K, xHat k ω ∈ S

/-- Characterization of `IsBoundedAndVisitsBasinIO`. -/
@[simp] lemma isBoundedAndVisitsBasinIO_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {n : ℕ} {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {xHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} :
    IsBoundedAndVisitsBasinIO P φ xStar xHat ↔
      ∀ᵐ ω ∂P, Bornology.IsBounded (Set.range (fun k ↦ xHat k ω)) ∧
        ∃ S : Set (EuclideanSpace ℝ (Fin n)), IsCompact S ∧
          S ⊆ Dynamics.Semigroup.basinOfAttraction φ ({xStar} : Set _) ∧
          ∀ K : ℕ, ∃ k ≥ K, xHat k ω ∈ S :=
  Iff.rfl

/-! ### 2. Noise Second-Moment Bound & Kushner–Clark Condition (`Eq. (p2)`) -/

private lemma norm_spsa1ADir_le_of_mem_halfSpace {n : ℕ}
    {gHat ξHat : EuclideanSpace ℝ (Fin n)} (hξHat : ξHat.ofLp ∈ halfSpaceSigns n gHat) :
    ‖spsa1ADir gHat ξHat‖ ≤ ‖gHat‖ + Real.sqrt n := by
  have h1 : 1 ≤ 1 + spsa1ARhoK gHat := le_add_of_nonneg_right (spsa1ARhoK_nonneg gHat)
  have hnorm_ξ : ‖ξHat‖ = Real.sqrt n :=
    norm_toLp_signVectors (d := ξHat.ofLp) (mem_halfSpaceSigns_iff.mp hξHat).1
  rw [spsa1ADir_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)).trans
    ((norm_add_le gHat ξHat).trans_eq (by rw [hnorm_ξ]))

private lemma norm_spsaGradEst_le_of_mem_signVectors {n : ℕ} {fPlus fMinus εPlus εMinus c : ℝ}
    (hc : 0 < c) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ.ofLp ∈ signVectors n) :
    ‖spsaGradEst (fPlus + εPlus) (fMinus + εMinus) c ξ‖ ≤
      ((|fPlus - fMinus| + |εPlus| + |εMinus|) / (2 * c)) * Real.sqrt n := by
  rw [spsaGradEst_eq_smul _ _ c (mem_signVectors_iff.mp hξ), norm_smul, Real.norm_eq_abs,
    norm_toLp_signVectors (d := ξ.ofLp) hξ, abs_div, abs_of_pos (by positivity : 0 < 2 * c)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
    (Real.sqrt_nonneg _)
  rw [show (fPlus + εPlus) - (fMinus + εMinus) = (fPlus - fMinus) + (εPlus - εMinus) by ring]
  linarith [abs_add_le (fPlus - fMinus) (εPlus - εMinus), abs_sub εPlus εMinus]

private lemma memLp_two_and_integrable_of_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → ℝ} (hg_meas : Measurable g)
    (hg_sq : Integrable (fun ω ↦ g ω ^ 2) P) : MemLp g 2 P ∧ Integrable g P := by
  have hL2 : MemLp g 2 P := (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr hg_sq
  exact ⟨hL2, hL2.integrable one_le_two⟩

private lemma memLp_spsa1ADir_two_and_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k)
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    {α₀ α₁ : ℝ}
    (hbdd : ∀ k,
      Integrable (fun ω ↦ εPlus k ω ^ 2) P ∧ Integrable (fun ω ↦ εMinus k ω ^ 2) P ∧
      Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2) P ∧
      Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω) ^ 2) P ∧
      (∫ ω, εPlus k ω ^ 2 ∂P ≤ α₀) ∧ (∫ ω, εMinus k ω ^ 2 ∂P ≤ α₀) ∧
      (∫ ω, f (xHat k ω + c k • ξ k ω) ^ 2 ∂P ≤ α₁) ∧
      (∫ ω, f (xHat k ω - c k • ξ k ω) ^ 2 ∂P ≤ α₁)) (k : ℕ) :
    MemLp (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) 2 P ∧
      ∫ ω, ‖spsa1ADir (gHat k ω) (ξHat k ω)‖ ^ 2 ∂P ≤
        4 * (n : ℝ) * (α₀ + α₁) * (c k)⁻¹ ^ 2 + 2 * (n : ℝ) := by
  obtain ⟨hεp_int, hεm_int, hfp_int, hfm_int, hεp_le, hεm_le, hfp_le, hfm_le⟩ := hbdd k
  let dom : Ω → ℝ := fun ω ↦ 2 * (n : ℝ) * (c k)⁻¹ ^ 2 *
    (f (xHat k ω + c k • ξ k ω) ^ 2 + f (xHat k ω - c k • ξ k ω) ^ 2 +
      εPlus k ω ^ 2 + εMinus k ω ^ 2) + 2 * (n : ℝ)
  have hdom_int : Integrable dom P :=
    (((hfp_int.add hfm_int).add hεp_int).add hεm_int).const_mul _ |>.add (integrable_const _)
  have hae_le : ∀ᵐ ω ∂P, ‖spsa1ADir (gHat k ω) (ξHat k ω)‖ ^ 2 ≤ dom ω := by
    filter_upwards [ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k), hξHat_supp k]
      with ω hξ_mem hξHat_mem
    have hdir := norm_spsa1ADir_le_of_mem_halfSpace hξHat_mem
    have hg_le : ‖gHat k ω‖ ≤
        ((|f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)| +
          |εPlus k ω| + |εMinus k ω|) / (2 * c k)) * Real.sqrt n := by
      rw [hg_eq k ω]; exact norm_spsaGradEst_le_of_mem_signVectors (hc_pos k) hξ_mem
    have hsum_abs : |f (xHat k ω + c k • ξ k ω) - f (xHat k ω - c k • ξ k ω)| ≤
        |f (xHat k ω + c k • ξ k ω)| + |f (xHat k ω - c k • ξ k ω)| := abs_sub _ _
    set u₁ := |f (xHat k ω + c k • ξ k ω)|
    set u₂ := |f (xHat k ω - c k • ξ k ω)|
    set u₃ := |εPlus k ω|
    set u₄ := |εMinus k ω|
    have h4sq : (u₁ + u₂ + u₃ + u₄) ^ 2 ≤ 4 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) := by
      nlinarith [sq_nonneg (u₁ - u₂), sq_nonneg (u₁ - u₃), sq_nonneg (u₁ - u₄),
        sq_nonneg (u₂ - u₃), sq_nonneg (u₂ - u₄), sq_nonneg (u₃ - u₄)]
    have hg_sq : ‖gHat k ω‖ ^ 2 ≤
        (n : ℝ) * (c k)⁻¹ ^ 2 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) := by
      have hck : 0 < c k := hc_pos k
      have hg_le' : ‖gHat k ω‖ ≤ ((u₁ + u₂ + u₃ + u₄) / (2 * c k)) * Real.sqrt n :=
        hg_le.trans (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (by positivity)) (Real.sqrt_nonneg _))
      calc ‖gHat k ω‖ ^ 2 ≤ (((u₁ + u₂ + u₃ + u₄) / (2 * c k)) * Real.sqrt n) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hg_le' 2
        _ = (n : ℝ) * (c k)⁻¹ ^ 2 * ((u₁ + u₂ + u₃ + u₄) ^ 2 / 4) := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp [hck.ne']; ring
        _ ≤ (n : ℝ) * (c k)⁻¹ ^ 2 * (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hdir_sq : ‖spsa1ADir (gHat k ω) (ξHat k ω)‖ ^ 2 ≤ 2 * ‖gHat k ω‖ ^ 2 + 2 * (n : ℝ) := by
      have hsq2 : ‖spsa1ADir (gHat k ω) (ξHat k ω)‖ ^ 2 ≤ (‖gHat k ω‖ + Real.sqrt n) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdir 2
      have h2ab : (‖gHat k ω‖ + Real.sqrt n) ^ 2 ≤ 2 * ‖gHat k ω‖ ^ 2 + 2 * Real.sqrt n ^ 2 := by
        nlinarith [sq_nonneg (‖gHat k ω‖ - Real.sqrt n)]
      exact hsq2.trans (h2ab.trans_eq (by rw [Real.sq_sqrt (Nat.cast_nonneg n)]))
    dsimp only [dom]
    simp only [u₁, u₂, u₃, u₄, sq_abs] at hg_sq
    linarith
  have hD_sm : StronglyMeasurable (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) := by
    have hg_m : Measurable (gHat k) := ((hg_meas k).mono (ℱ.le (k + 1))).measurable
    have hnorm : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖v.ofLp‖) :=
      continuous_norm.comp (PiLp.continuous_ofLp 2 _)
    have hw : Measurable (fun ω ↦ (1 + spsa1ARhoK (gHat k ω))⁻¹) :=
      ((measurable_const.add (measurable_const.div hnorm.measurable)).inv).comp hg_m
    simp only [spsa1ADir_def]
    exact hw.stronglyMeasurable.smul
      (((hg_meas k).mono (ℱ.le (k + 1))).add ((hξHat_meas k).mono (ℱ.le (k + 1))))
  have hD_sq_int : Integrable (fun ω ↦ ‖spsa1ADir (gHat k ω) (ξHat k ω)‖ ^ 2) P :=
    hdom_int.mono (hD_sm.norm.pow 2).aestronglyMeasurable
      (hae_le.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (le_trans (sq_nonneg _) hω)]
        exact hω)
  have hD_L2 : MemLp (fun ω ↦ spsa1ADir (gHat k ω) (ξHat k ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm hD_sm.aestronglyMeasurable).mpr hD_sq_int
  refine ⟨hD_L2, (integral_mono_ae hD_sq_int hdom_int hae_le).trans ?_⟩
  have h12 : Integrable
      (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2 + f (xHat k ω - c k • ξ k ω) ^ 2) P :=
    hfp_int.add hfm_int
  have h123 : Integrable
      (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2 + f (xHat k ω - c k • ξ k ω) ^ 2 +
        εPlus k ω ^ 2) P :=
    h12.add hεp_int
  have h1234 : Integrable
      (fun ω ↦ f (xHat k ω + c k • ξ k ω) ^ 2 + f (xHat k ω - c k • ξ k ω) ^ 2 +
        εPlus k ω ^ 2 + εMinus k ω ^ 2) P :=
    h123.add hεm_int
  dsimp only [dom]
  rw [integral_add (h1234.const_mul _) (integrable_const _), integral_const_mul,
    integral_add h123 hεm_int, integral_add h12 hεp_int, integral_add hfp_int hfm_int,
    integral_const, probReal_univ, one_smul]
  have hsum4 : (∫ a, f (xHat k a + c k • ξ k a) ^ 2 ∂P) +
      (∫ a, f (xHat k a - c k • ξ k a) ^ 2 ∂P) +
      (∫ a, εPlus k a ^ 2 ∂P) + (∫ a, εMinus k a ^ 2 ∂P) ≤ 2 * (α₀ + α₁) := by linarith
  have hfac_nn : 0 ≤ 2 * (n : ℝ) * (c k)⁻¹ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsum4 hfac_nn]

/-- **Second-moment bound on `spsaNoise` (`Eq. (p2)` precursor, L627–632)**: under
`HasBoundedSpsaNoise`, there exists `C ≥ 0` such that
`∫ ω, ‖spsaNoise P xHat gHat ξHat k ω‖² ∂P ≤ C * (1 + (c k)⁻¹²)` for every `k : ℕ`. -/
theorem integral_norm_spsaNoise_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k)
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (h_noise : HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus) :
    (∀ k, MemLp (spsaNoise P xHat gHat ξHat k) 2 P) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ k, ∫ ω, ‖spsaNoise P xHat gHat ξHat k ω‖ ^ 2 ∂P ≤ C * (1 + (c k)⁻¹ ^ 2) := by
  obtain ⟨α₀, hα₀, α₁, hα₁, hbdd⟩ := h_noise
  have hD := fun k ↦ memLp_spsa1ADir_two_and_bound hc_pos hg_meas hξ_meas
    hξ_law hg_eq hξHat_meas hξHat_supp hbdd k
  refine ⟨fun k ↦ (hD k).1.sub ((hD k).1.condExp one_le_two),
    max (4 * (n : ℝ) * (α₀ + α₁)) (2 * (n : ℝ)), by positivity, fun k ↦ ?_⟩
  let mx := MeasurableSpace.comap (xHat k) inferInstance
  have hmx_le : mx ≤ mΩ := (((hx_meas k).mono (ℱ.le k)).measurable).comap_le
  have hcontr : ∫ ω, ‖spsaNoise P xHat gHat ξHat k ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖spsa1ADir (gHat k ω) (ξHat k ω)‖ ^ 2 ∂P := by
    simp only [spsaNoise_def]
    linarith [ProbabilityTheory.integral_norm_sub_condExp_sq hmx_le (hD k).1,
      integral_nonneg (μ := P) fun ω ↦
        sq_nonneg ‖P[fun ω' ↦ spsa1ADir (gHat k ω') (ξHat k ω') | mx] ω‖]
  let C := max (4 * (n : ℝ) * (α₀ + α₁)) (2 * (n : ℝ))
  have hC1 : 4 * (n : ℝ) * (α₀ + α₁) ≤ C := le_max_left _ _
  have hC2 : 2 * (n : ℝ) ≤ C := le_max_right _ _
  exact hcontr.trans ((hD k).2.trans (by
    nlinarith [mul_le_mul_of_nonneg_right hC1 (sq_nonneg (c k)⁻¹)]))

/-- **Almost-sure Kushner–Clark tail-window noise property (`Eq. (p2)`, L601–643)**: under
Assumptions 1–2 and the SPSA1-A conditional law, `spsaNoise` satisfies `IsKushnerClarkNoise a`
almost surely. -/
theorem ae_isKushnerClarkNoise_spsaNoise {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {a c : ℕ → ℝ} {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (hε_cond : ∀ k, P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ k, ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0)
    (h_gain : IsSpsa1AGainSchedule a c)
    (h_noise : HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus) :
    ∀ᵐ ω ∂P, ProbabilityTheory.IsKushnerClarkNoise a
      (fun k ↦ spsaNoise P xHat gHat ξHat k ω) := by
  have ⟨_, _, _, _, hbdd_raw⟩ := h_noise
  have hf_plus_int : ∀ k, Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P := fun k ↦
    (memLp_two_and_integrable_of_sq
      (hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.add ((hξ_meas k).const_smul (c k))))
      (hbdd_raw k).2.2.1).2
  have hf_minus_int : ∀ k, Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P := fun k ↦
    (memLp_two_and_integrable_of_sq
      (hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.sub ((hξ_meas k).const_smul (c k))))
      (hbdd_raw k).2.2.2.1).2
  have hε_plus_int : ∀ k, Integrable (εPlus k) P := fun k ↦
    (memLp_two_and_integrable_of_sq (hε_plus_meas k) (hbdd_raw k).1).2
  have hε_minus_int : ∀ k, Integrable (εMinus k) P := fun k ↦
    (memLp_two_and_integrable_of_sq (hε_minus_meas k) (hbdd_raw k).2.1).2
  have hmd := isMartingaleDifference_spsaNoise hf_meas hx_meas hg_meas hξ_meas hξ_indep hξ_law
    hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond
  obtain ⟨he_L2, C, hC_nn, he_int_le⟩ := integral_norm_spsaNoise_sq_le h_gain.2.1 hx_meas
    hg_meas hξ_meas hξ_law hg_eq hξHat_meas hξHat_supp h_noise
  let d := spsaNoise P xHat gHat ξHat
  let g : ℕ → Ω → ℝ := fun k ω ↦ a k ^ 2 * P[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω
  have hg_int : ∀ k, Integrable (g k) P := fun k ↦ integrable_condExp.const_mul (a k ^ 2)
  have hg_nn : ∀ k, 0 ≤ᵐ[P] g k := fun k ↦
    (condExp_nonneg (m := ℱ k) (ae_of_all _ fun ω' ↦ sq_nonneg ‖d k ω'‖)).mono
      fun _ hω ↦ mul_nonneg (sq_nonneg (a k)) hω
  have hsum_maj : Summable (fun k ↦ C * a k ^ 2 + C * (a k / c k) ^ 2) :=
    (h_gain.summable_sq.mul_left C).add (h_gain.2.2.2.2.2.mul_left C)
  have hsum_int : Summable (fun k ↦ ∫ ω, g k ω ∂P) :=
    Summable.of_nonneg_of_le (fun k ↦ integral_nonneg_of_ae (hg_nn k)) (fun k ↦ by
      dsimp only [g]
      rw [integral_const_mul, integral_condExp (ℱ.le k)]
      calc a k ^ 2 * ∫ ω, ‖d k ω‖ ^ 2 ∂P ≤ a k ^ 2 * (C * (1 + (c k)⁻¹ ^ 2)) :=
            mul_le_mul_of_nonneg_left (he_int_le k) (sq_nonneg (a k))
        _ = C * a k ^ 2 + C * (a k / c k) ^ 2 := by rw [div_eq_mul_inv]; ring) hsum_maj
  filter_upwards [ProbabilityTheory.ae_isKushnerClarkNoise_on_event hmd he_L2 a,
    MeasureTheory.ae_summable_of_nonneg_of_summable_integral hg_int hg_nn hsum_int]
    with _ hkc hsum using hkc hsum

/-! ### 3. Vanishing Bias & Local-Neighborhood ODE Tracking -/

/-- **Almost-sure vanishing of `spsaBias` (Step `i)` of Proposition 1, L595–598)**: under `c_k → 0`
(`c_k > 0`), `HasBoundedSpsaNoise`, and `HasUniformThirdDerivAlongIterates`, `b_k(x̂_k) → 0` a.s. -/
theorem ae_tendsto_spsaBias_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) (hc_zero : Tendsto c atTop (𝓝 0))
    {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (hε_cond : ∀ k, P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ k, ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0)
    (h_noise : HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus)
    (h_c3 : HasUniformThirdDerivAlongIterates P f xHat) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ spsaBias f P xHat gHat ξHat k ω) atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hbdd_raw⟩ := h_noise
  have hbias_ae : ∀ k, spsaBias f P xHat gHat ξHat k =ᵐ[P]
      fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω) := fun k ↦ by
    have hfp := (memLp_two_and_integrable_of_sq
      (hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.add ((hξ_meas k).const_smul (c k))))
      (hbdd_raw k).2.2.1).2
    have hfm := (memLp_two_and_integrable_of_sq
      (hf_meas.comp (((hx_meas k).mono (ℱ.le k)).measurable.sub ((hξ_meas k).const_smul (c k))))
      (hbdd_raw k).2.2.2.1).2
    have hεp := (memLp_two_and_integrable_of_sq (hε_plus_meas k) (hbdd_raw k).1).2
    have hεm := (memLp_two_and_integrable_of_sq (hε_minus_meas k) (hbdd_raw k).2.1).2
    have hg_m := ((hg_meas k).mono (ℱ.le (k + 1))).measurable
    have hg_int := integrable_spsaGradEst k hg_m
      (ae_mem_signVectors_of_map_eq (hξ_meas k) (hξ_law k)) hfp hfm hεp hεm (hg_eq k)
    exact spsaBias_ae_eq_detGradAvg hf_meas k (hx_meas k) hg_m hg_int (hξ_meas k) (hξ_indep k)
      (hξ_law k) hfp hfm hεp hεm (hε_cond k) (hg_eq k) ((hξHat_meas k).mono (ℱ.le (k + 1)))
      (hξHat_supp k) (hξHat_cond k)
  obtain ⟨r, hr_pos, hc3_ae⟩ := h_c3
  have hc_rad : ∀ᶠ k in atTop, c k * Real.sqrt n < r :=
    (hc_zero.mul_const (Real.sqrt n)).eventually (gt_mem_nhds (by simpa using hr_pos))
  filter_upwards [ae_all_iff.mpr hbias_ae, hc3_ae] with ω hω_eq ⟨K, hf_cd, M₃, _, hf_M3⟩
  have hmaj : Tendsto (fun k ↦ (M₃ * (Real.sqrt n) ^ 4 / 6) * c k ^ 2) atTop (𝓝 0) := by
    simpa using (hc_zero.pow 2).const_mul (M₃ * (Real.sqrt n) ^ 4 / 6)
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_ge_atTop K, hc_rad] with k hk hck
  rw [hω_eq k]
  have hsub : Metric.ball (xHat k ω) r ⊆ ⋃ m ≥ K, Metric.ball (xHat m ω) r :=
    fun z hz ↦ Set.mem_iUnion₂.mpr ⟨k, hk, hz⟩
  exact norm_spsaDetGradAvg_sub_gradient_le_ball_self (hf_cd.mono hsub)
    (fun z hz ↦ hf_M3 z (hsub hz)) (hc_pos k).ne' (by rwa [abs_of_pos (hc_pos k)])

private lemma exists_infDist_neighborhood_lipschitz {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x' : ℕ → EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hx'_bdd : Bornology.IsBounded (Set.range x'))
    (hf_cd : ContDiffOn ℝ 3 f (⋃ m : ℕ, Metric.ball (x' m) r)) :
    ∃ δ₁ > 0, ∃ M₀ ≥ 0, ∃ L ≥ 0,
      (∀ z, Metric.infDist z (closure (Set.range x')) ≤ δ₁ → ‖-gradient f z‖ ≤ M₀) ∧
      (∀ u v, Metric.infDist u (closure (Set.range x')) ≤ δ₁ →
        Metric.infDist v (closure (Set.range x')) ≤ δ₁ →
        ‖(-gradient f u) - (-gradient f v)‖ ≤ L * ‖u - v‖) := by
  let W := ⋃ m : ℕ, Metric.ball (x' m) r
  let X := closure (Set.range x')
  have hW_open : IsOpen W := isOpen_iUnion fun _ ↦ Metric.isOpen_ball
  have hX_comp : IsCompact X := hx'_bdd.isCompact_closure
  have hX_ne : X.Nonempty := ⟨x' 0, subset_closure (Set.mem_range_self 0)⟩
  have hXW : X ⊆ W := fun z hz ↦ by
    obtain ⟨_, ⟨m, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hz r hr
    exact Set.mem_iUnion.mpr ⟨m, Metric.mem_ball.mpr hdist⟩
  obtain ⟨δ_W, hδ_W, hcthick⟩ := hX_comp.exists_cthickening_subset_open hW_open hXW
  let δ₁ := δ_W / 3
  have hδ₁_pos : 0 < δ₁ := by positivity
  let K₂ := {z : EuclideanSpace ℝ (Fin n) | Metric.infDist z X ≤ 2 * δ₁}
  have hK₂_sub_W : K₂ ⊆ W := fun z hz ↦ hcthick (Metric.thickening_subset_cthickening δ_W X
    ((Metric.mem_thickening_iff_infDist_lt hX_ne).mpr (by
      have hle : Metric.infDist z X ≤ 2 * (δ_W / 3) := hz; linarith)))
  obtain ⟨R_X, hR_X⟩ := hX_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hK₂_bdd : Bornology.IsBounded K₂ := by
    refine isBounded_iff_forall_norm_le.mpr ⟨2 * δ₁ + 1 + max R_X 0, fun z hz ↦ ?_⟩
    obtain ⟨p, hpX, hzp⟩ := (Metric.infDist_lt_iff hX_ne).mp
      (lt_of_le_of_lt hz (by linarith : 2 * δ₁ < 2 * δ₁ + 1))
    have hp_norm : ‖p‖ ≤ max R_X 0 :=
      (mem_closedBall_zero_iff.mp (hR_X hpX)).trans (le_max_left _ _)
    have htri : ‖z‖ ≤ dist z p + ‖p‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (z - p) p
    linarith
  have hK₂_comp : IsCompact K₂ := Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_le (Metric.continuous_infDist_pt X) continuous_const, hK₂_bdd⟩
  have hK₂_ne : K₂.Nonempty :=
    ⟨x' 0, (Metric.infDist_zero_of_mem (subset_closure (Set.mem_range_self 0))).trans_le
      (by positivity)⟩
  let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ -gradient f z
  have hh_eq : ∀ z ∈ W, h z = -((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ f z)) := fun z _ ↦ rfl
  have hh_cd1 : ContDiffOn ℝ 1 h W := by
    have hfd_cd : ContDiffOn ℝ 2 (fderiv ℝ f) W := by
      have hsub := hf_cd.fderivWithin hW_open.uniqueDiffOn (m := 2) (by norm_num)
      exact hsub.congr fun z hz ↦ (fderivWithin_of_isOpen hW_open hz).symm
    exact (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.comp_contDiffOn
      (hfd_cd.of_le one_le_two)).neg).congr hh_eq
  have hh_cont : ContinuousOn h K₂ := hh_cd1.continuousOn.mono hK₂_sub_W
  have hh_fderiv_cont : ContinuousOn (fderiv ℝ h) K₂ :=
    (hh_cd1.continuousOn_fderiv_of_isOpen hW_open le_rfl).mono hK₂_sub_W
  obtain ⟨z₀, _, hz₀_max⟩ := hK₂_comp.exists_isMaxOn hK₂_ne hh_cont.norm
  obtain ⟨z₁, _, hz₁_max⟩ := hK₂_comp.exists_isMaxOn hK₂_ne hh_fderiv_cont.norm
  let M₀ := ‖h z₀‖
  let Md := ‖fderiv ℝ h z₁‖
  let L := max Md (2 * M₀ / δ₁)
  have hM₀_le : ∀ z ∈ K₂, ‖h z‖ ≤ M₀ := fun z hz ↦ hz₀_max hz
  have hMd_le : ∀ z ∈ K₂, ‖fderiv ℝ h z‖ ≤ Md := fun z hz ↦ hz₁_max hz
  refine ⟨δ₁, hδ₁_pos, M₀, norm_nonneg _, L, by positivity,
    fun z hz ↦ hM₀_le z (hz.trans (by linarith)),
    fun u v hu hv ↦ ?_⟩
  rcases le_or_gt ‖u - v‖ δ₁ with huv_le | huv_gt
  · have hcb_sub : Metric.closedBall u δ₁ ⊆ K₂ := fun z hz ↦
      (Metric.infDist_le_infDist_add_dist (y := u)).trans (by
        rw [Metric.mem_closedBall] at hz; linarith)
    have hdiff_cb : ∀ z ∈ Metric.closedBall u δ₁, DifferentiableAt ℝ h z := fun z hz ↦
      (hh_cd1.contDiffAt (hW_open.mem_nhds (hK₂_sub_W (hcb_sub hz)))).differentiableAt one_ne_zero
    have hmv := (convex_closedBall u δ₁).norm_image_sub_le_of_norm_fderiv_le hdiff_cb
      (fun z hz ↦ hMd_le z (hcb_sub hz))
      (Metric.mem_closedBall.mpr (by rw [dist_comm, dist_eq_norm]; exact huv_le))
      (Metric.mem_closedBall_self hδ₁_pos.le)
    exact hmv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have hu_le : ‖h u‖ ≤ M₀ := hM₀_le u (hu.trans (by linarith))
    have hv_le : ‖h v‖ ≤ M₀ := hM₀_le v (hv.trans (by linarith))
    calc ‖h u - h v‖ ≤ ‖h u‖ + ‖h v‖ := norm_sub_le _ _
      _ ≤ 2 * M₀ := by linarith
      _ = (2 * M₀ / δ₁) * δ₁ := by field_simp [hδ₁_pos.ne']
      _ ≤ (2 * M₀ / δ₁) * ‖u - v‖ :=
          mul_le_mul_of_nonneg_left huv_gt.le (div_nonneg (by positivity) hδ₁_pos.le)
      _ ≤ L * ‖u - v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private lemma infDist_le_of_exit_bootstrap {E : Type*} [MetricSpace E]
    {X : Set E} {γ₁ γ₂ : ℝ → E} {S δ : ℝ} (hδ : 0 < δ)
    (hγ₂_cont : Continuous γ₂)
    (hγ₁_in : ∀ s ∈ Set.Icc 0 S, Metric.infDist (γ₁ s) X ≤ δ / 2)
    (hγ₂_zero : Metric.infDist (γ₂ 0) X ≤ δ / 2)
    (htrack : ∀ u ∈ Set.Icc 0 S, (∀ s ∈ Set.Icc 0 u, Metric.infDist (γ₂ s) X ≤ δ) →
      dist (γ₁ u) (γ₂ u) < δ / 3) :
    ∀ s ∈ Set.Icc 0 S, Metric.infDist (γ₂ s) X ≤ 5 * δ / 6 := by
  let g : ℝ → ℝ := fun s ↦ Metric.infDist (γ₂ s) X
  have hg_cont : Continuous g := (Metric.continuous_infDist_pt X).comp hγ₂_cont
  by_contra! hbad
  obtain ⟨u₁, hu₁_mem, hu₁_gt⟩ := hbad
  let A : Set ℝ := Set.Icc 0 S ∩ {s : ℝ | 5 * δ / 6 ≤ g s}
  have hA_closed : IsClosed A := isClosed_Icc.inter (isClosed_le continuous_const hg_cont)
  have hA_ne : A.Nonempty := ⟨u₁, hu₁_mem, hu₁_gt.le⟩
  have hA_bdd : BddBelow A := ⟨0, fun s hs ↦ hs.1.1⟩
  let u₀ := sInf A
  have hu₀_mem : u₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have hu₀_ge : 5 * δ / 6 ≤ g u₀ := hu₀_mem.2
  have hu₀_pos : 0 < u₀ := lt_of_le_of_ne hu₀_mem.1.1 fun h0 ↦ by
    have : 5 * δ / 6 ≤ g 0 := h0 ▸ hu₀_ge
    linarith [hγ₂_zero]
  have hg_u₀_le : g u₀ ≤ δ := by
    by_contra hgt; push Not at hgt
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt
      (g u₀ - δ) (sub_pos.mpr hgt)
    let v := u₀ - min (u₀ / 2) (ρ / 2)
    have hv_lt : v < u₀ := sub_lt_self u₀ (lt_min (half_pos hu₀_pos) (half_pos hρ_pos))
    have hv_dist : dist v u₀ < ρ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv_lt), neg_sub]
      exact (sub_sub_cancel u₀ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ_pos))
    have hv_g : δ < g v := by
      have hd := hρ hv_dist; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).1]
    have hv_A : v ∈ A := ⟨⟨by dsimp [v]; linarith [min_le_left (u₀ / 2) (ρ / 2)],
      hv_lt.le.trans hu₀_mem.1.2⟩, by change 5 * δ / 6 ≤ g v; linarith [hv_g, hδ]⟩
    linarith [csInf_le hA_bdd hv_A]
  have hstay : ∀ s ∈ Set.Icc 0 u₀, g s ≤ δ := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hg_u₀_le
    · by_contra hgt; push Not at hgt
      have hsA : s ∈ A := ⟨⟨hs.1, hlt.le.trans hu₀_mem.1.2⟩,
        by change 5 * δ / 6 ≤ g s; linarith [hgt, hδ]⟩
      linarith [csInf_le hA_bdd hsA]
  have hdist := htrack u₀ hu₀_mem.1 hstay
  have hle_u₀ : g u₀ ≤ Metric.infDist (γ₁ u₀) X + dist (γ₂ u₀) (γ₁ u₀) :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm] at hle_u₀
  linarith [hγ₁_in u₀ hu₀_mem.1, hu₀_ge]

private lemma shifted_cell_index_spec {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    (ha_div : ¬ Summable a) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ k ≥ n, stepClock a n + s ∈ Set.Ico (stepClock a k) (stepClock a (k + 1)) := by
  have hmono := stepClock_strictMono ha_pos
  rcases le_or_gt (stepClock a n + s) 0 with hle | hgt
  · have hsc_nn : 0 ≤ stepClock a n := stepClock_nonneg (fun k ↦ (ha_pos k).le) n
    have hns0 : stepClock a n + s = 0 := le_antisymm hle (add_nonneg hsc_nn hs)
    have hn0 : n = 0 := hmono.injective (by rw [stepClock_zero]; linarith)
    subst hn0; rw [hns0]
    exact ⟨0, le_rfl, by rw [stepClock_zero], stepClock_zero a ▸ hmono zero_lt_one⟩
  · have hspec := stepClockIndex_spec ha_pos ha_div hgt
    exact ⟨stepClockIndex a (stepClock a n + s),
      Nat.lt_succ_iff.mp (hmono.lt_iff_lt.mp ((le_add_of_nonneg_right hs).trans_lt hspec.2)),
      hspec.1, hspec.2⟩

private lemma norm_interpolatedPath_sub_flow_le_on_window {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → E} {K : Set E} {L M₀ U η : ℝ}
    (hL : 0 ≤ L) (hM₀ : 0 ≤ M₀) (hη : 0 ≤ η)
    (hh_lip : ∀ u ∈ K, ∀ v ∈ K, ‖h u - h v‖ ≤ L * ‖u - v‖)
    {φ : Flow ℝ E} (hφ_deriv : ∀ y s, HasDerivAt (fun τ ↦ φ τ y) (h (φ s y)) s)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k) (ha_div : ¬ Summable a)
    {x ζ b : ℕ → E} (hrec : ∀ k, x (k + 1) = x k + a k • (h (x k) + ζ k + b k))
    (hx_mem : ∀ k, x k ∈ K) (hh_bdd : ∀ k, ‖h (x k)‖ ≤ M₀)
    {n : ℕ} (ha_small : ∀ k ≥ n, a k ≤ 1 ∧ a k * (M₀ + ‖b k‖) + ‖b k‖ ≤ η)
    (hζ_small : ∀ m ≥ n, stepClock a m ≤ stepClock a n + (U + 1) →
      ‖∑ j ∈ Finset.Ico n m, a j • ζ j‖ ≤ η)
    {u : ℝ} (hu_nn : 0 ≤ u) (hu_le : u ≤ U) (hφ_mem : ∀ s ∈ Set.Icc 0 u, φ s (x n) ∈ K) :
    ‖interpolatedPath a x (stepClock a n + u) - φ u (x n)‖ ≤
      ((2 * L + 1) * U * Real.exp (L * U) + 1) * η := by
  let W : ℕ → E := fun k ↦ if n ≤ k then ∑ j ∈ Finset.Ico n k, a j • ζ j else 0
  let Y : ℕ → E := fun k ↦ x k - W k
  have hx_split : ∀ v : ℝ, interpolatedPath a x v =
      interpolatedPath a Y v + interpolatedPath a W v := fun v ↦ by
    rw [show x = fun k ↦ Y k + W k from funext fun k ↦ (sub_add_cancel _ _).symm,
      interpolatedPath_add]
  have hY_inc : ∀ k ≥ n, Y (k + 1) - Y k = a k • (h (x k) + b k) := fun k hk ↦ by
    have hW_diff : W (k + 1) - W k = a k • ζ k := by
      dsimp only [W]; rw [ite_eq_left (hk.trans (Nat.le_succ k)), ite_eq_left hk,
        Finset.sum_Ico_succ_top hk, add_sub_cancel_left]
    rw [show Y (k + 1) - Y k = (x (k + 1) - x k) - (W (k + 1) - W k) by dsimp [Y]; abel,
      hrec k, add_sub_cancel_left, hW_diff, smul_add, smul_add, smul_add]; abel
  have hcell : ∀ s ∈ Set.Icc 0 u, ∃ k ≥ n,
      stepClock a n + s ∈ Set.Ico (stepClock a k) (stepClock a (k + 1)) ∧
      ‖interpolatedPath a W (stepClock a n + s)‖ ≤ η ∧
      ‖interpolatedPath a Y (stepClock a n + s) - x k‖ ≤ 2 * η := by
    intro s hs
    obtain ⟨k, hnk, hmem_Ico⟩ := shifted_cell_index_spec ha_pos ha_div n hs.1
    have hmem_Icc : stepClock a n + s ∈ Set.Icc (stepClock a k) (stepClock a (k + 1)) :=
      ⟨hmem_Ico.1, hmem_Ico.2.le⟩
    have hWk : ‖W k‖ ≤ η := by
      dsimp only [W]; rw [ite_eq_left hnk]
      exact hζ_small k hnk (by linarith [hmem_Ico.1, hs.2, hu_le])
    have hWk1 : ‖W (k + 1)‖ ≤ η := by
      dsimp only [W]; rw [ite_eq_left (hnk.trans (Nat.le_succ k))]
      exact hζ_small (k + 1) (hnk.trans (Nat.le_succ k))
        (by linarith [(ha_small k hnk).1, stepClock_succ a k, hmem_Ico.1, hs.2, hu_le])
    have hW_interp : ‖interpolatedPath a W (stepClock a n + s)‖ ≤ η := by
      let θ := (stepClock a n + s - stepClock a k) / a k
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hmem_Icc.1) (ha_pos k).le
      have hθ1 : θ ≤ 1 := (div_le_one (ha_pos k)).mpr (by linarith [hmem_Icc.2, stepClock_succ a k])
      rw [interpolatedPath_eq_on_Icc ha_pos W hmem_Icc,
        show W k + θ • (W (k + 1) - W k) = (1 - θ) • W k + θ • W (k + 1) by
          rw [sub_smul, smul_sub, one_smul]; abel]
      calc ‖(1 - θ) • W k + θ • W (k + 1)‖
          ≤ (1 - θ) * ‖W k‖ + θ * ‖W (k + 1)‖ := by
            simpa only [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
              Real.norm_of_nonneg hθ0] using norm_add_le ((1 - θ) • W k) (θ • W (k + 1))
        _ ≤ (1 - θ) * η + θ * η :=
            add_le_add (mul_le_mul_of_nonneg_left hWk (sub_nonneg.mpr hθ1))
              (mul_le_mul_of_nonneg_left hWk1 hθ0)
        _ = η := by ring
    have htri := (norm_add_le (h (x k)) (b k)).trans (add_le_add_left (hh_bdd k) _)
    have hY_sub : ‖interpolatedPath a Y (stepClock a n + s) - Y k‖ ≤ η :=
      (norm_interpolatedPath_sub_le ha_pos Y hmem_Icc).trans (by
        rw [hY_inc k hnk, norm_smul, Real.norm_of_nonneg (ha_pos k).le]
        linarith [mul_le_mul_of_nonneg_left htri (ha_pos k).le, norm_nonneg (b k),
          (ha_small k hnk).2])
    refine ⟨k, hnk, hmem_Ico, hW_interp, ?_⟩
    rw [show interpolatedPath a Y (stepClock a n + s) - x k =
      (interpolatedPath a Y (stepClock a n + s) - Y k) - W k by dsimp [Y]; abel]
    linarith [norm_sub_le (interpolatedPath a Y (stepClock a n + s) - Y k) (W k)]
  choose! kIdx hk_ge hk_Ico hW_le hY_le using hcell
  let g : ℝ → E := fun s ↦ interpolatedPath a Y (stepClock a n + s) - φ s (x n)
  have hg_cont : ContinuousOn g (Set.Icc 0 u) :=
    (((continuous_interpolatedPath ha_pos ha_div Y).comp
      (continuous_const.add continuous_id)).sub
      (φ.continuous continuous_id continuous_const)).continuousOn
  have hg0 : ‖g 0‖ ≤ 0 := by
    dsimp only [g]; rw [add_zero, interpolatedPath_stepClock ha_pos,
      show Y n = x n by simp [Y, W], φ.map_zero', sub_self, norm_zero]
  let g' : ℝ → E := fun s ↦ h (x (kIdx s)) + b (kIdx s) - h (φ s (x n))
  have hg_deriv : ∀ s ∈ Set.Ico 0 u, HasDerivWithinAt g (g' s) (Set.Ici s) s := fun s hs ↦ by
    have hs_Icc : s ∈ Set.Icc 0 u := ⟨hs.1, hs.2.le⟩
    have hcomp := (hasDerivWithinAt_interpolatedPath_Ici ha_pos Y (hk_Ico s hs_Icc)).scomp s
      ((hasDerivAt_id' s).const_add (stepClock a n)).hasDerivWithinAt
      (fun _ (hv : _ ∈ Set.Ici s) ↦
        Set.mem_Ici.mpr (add_le_add_right (Set.mem_Ici.mp hv) (stepClock a n)))
    rw [one_smul, hY_inc _ (hk_ge s hs_Icc), inv_smul_smul₀ (ha_pos _).ne'] at hcomp
    exact hcomp.sub (hφ_deriv (x n) s).hasDerivWithinAt
  have hg'_bound : ∀ s ∈ Set.Ico 0 u, ‖g' s‖ ≤ L * ‖g s‖ + (2 * L + 1) * η := fun s hs ↦ by
    have hs_Icc : s ∈ Set.Icc 0 u := ⟨hs.1, hs.2.le⟩
    let k := kIdx s
    have hbk_le : ‖b k‖ ≤ η := by
      linarith [mul_nonneg (ha_pos k).le (add_nonneg hM₀ (norm_nonneg (b k))),
        (ha_small k (hk_ge s hs_Icc)).2]
    have hxk_S : ‖x k - φ s (x n)‖ ≤ ‖g s‖ + 2 * η := by
      rw [show x k - φ s (x n) = g s - (interpolatedPath a Y (stepClock a n + s) - x k) by
        dsimp [g, k]; abel]
      linarith [norm_sub_le (g s) (interpolatedPath a Y (stepClock a n + s) - x k),
        hY_le s hs_Icc]
    calc ‖g' s‖ = ‖(h (x k) - h (φ s (x n))) + b k‖ := by dsimp [g', k]; congr 1; abel
      _ ≤ L * (‖g s‖ + 2 * η) + η := ((norm_add_le _ _).trans
          (add_le_add_left (hh_lip (x k) (hx_mem k) (φ s (x n)) (hφ_mem s hs_Icc)) _)).trans
          (add_le_add (mul_le_mul_of_nonneg_left hxk_S hL) hbk_le)
      _ = L * ‖g s‖ + (2 * L + 1) * η := by ring
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hg_cont hg_deriv hg0 hg'_bound
    u ⟨hu_nn, le_rfl⟩
  rw [sub_zero] at hgron
  have hε_nn : 0 ≤ (2 * L + 1) * η := by positivity
  have hgu_le := hgron.trans ((gronwallBound_mono le_rfl hε_nn hL hu_le).trans
    (TauCeti.gronwallBound_zero_le_mul_exp hL hε_nn))
  rw [show interpolatedPath a x (stepClock a n + u) - φ u (x n) =
    g u + interpolatedPath a W (stepClock a n + u) by rw [hx_split]; dsimp [g]; abel]
  linarith [norm_add_le (g u) (interpolatedPath a W (stepClock a n + u)),
    hW_le u ⟨hu_nn, le_rfl⟩]

private lemma norm_flow_sub_le_on_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → E} {K : Set E} {L : ℝ} (hh_lip : ∀ u ∈ K, ∀ v ∈ K, ‖h u - h v‖ ≤ L * ‖u - v‖)
    {φ : Flow ℝ E} (hφ_deriv : ∀ y s, HasDerivAt (fun τ ↦ φ τ y) (h (φ s y)) s)
    (y₁ y₂ : E) {s : ℝ} (hs : 0 ≤ s)
    (hy₁ : ∀ v ∈ Set.Icc 0 s, φ v y₁ ∈ K) (hy₂ : ∀ v ∈ Set.Icc 0 s, φ v y₂ ∈ K) :
    ‖φ s y₁ - φ s y₂‖ ≤ Real.exp (L * s) * ‖y₁ - y₂‖ := by
  have hg_deriv : ∀ v ∈ Set.Icc 0 s,
      HasDerivWithinAt (fun τ ↦ φ τ y₁ - φ τ y₂) (h (φ v y₁) - h (φ v y₂)) (Set.Icc 0 s) v :=
    fun v _ ↦ ((hφ_deriv y₁ v).sub (hφ_deriv y₂ v)).hasDerivWithinAt
  have hg_bound : ∀ v ∈ Set.Icc 0 s,
      ‖h (φ v y₁) - h (φ v y₂)‖ ≤ L * ‖φ v y₁ - φ v y₂‖ + 0 := fun v hv ↦ by
    simpa only [add_zero] using hh_lip _ (hy₁ v hv) _ (hy₂ v hv)
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le ⟨le_rfl, hs⟩ hg_deriv
    (by rw [φ.map_zero', φ.map_zero']) hg_bound s ⟨hs, le_rfl⟩
  rwa [sub_zero, abs_of_nonneg hs, gronwallBound_ε0, mul_comm] at hgron

private lemma isAsymptoticPseudotrajectory_of_open_c3 {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))}
    (hφ_deriv : ∀ y s, HasDerivAt (fun τ ↦ φ τ y) (-gradient f (φ s y)) s)
    {a' : ℕ → ℝ} (ha'_pos : ∀ m, 0 < a' m) (ha'_div : ¬ Summable a')
    (ha'_zero : Tendsto a' atTop (𝓝 0))
    {x' ζ' b' : ℕ → EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hrec : ∀ m, x' (m + 1) = x' m + a' m • (-gradient f (x' m) + ζ' m + b' m))
    (hx'_bdd : Bornology.IsBounded (Set.range x'))
    (hζ' : ProbabilityTheory.IsKushnerClarkNoise a' ζ')
    (hb' : Tendsto b' atTop (𝓝 0))
    (hf_cd : ContDiffOn ℝ 3 f (⋃ m : ℕ, Metric.ball (x' m) r)) :
    ProbabilityTheory.IsAsymptoticPseudotrajectory φ (interpolatedPath a' x') := by
  let X := closure (Set.range x')
  obtain ⟨δ₁, hδ₁_pos, M₀, hM₀_nn, L, hL_nn, hh_M₀, hh_lip_raw⟩ :=
    exists_infDist_neighborhood_lipschitz hr hx'_bdd hf_cd
  let K₁ := {z : EuclideanSpace ℝ (Fin n) | Metric.infDist z X ≤ δ₁}
  have hx'_X : ∀ k, x' k ∈ X := fun k ↦ subset_closure (Set.mem_range_self k)
  have hx'_K₁ : ∀ k, x' k ∈ K₁ := fun k ↦
    (Metric.infDist_zero_of_mem (hx'_X k)).trans_le hδ₁_pos.le
  have hh_bdd : ∀ k, ‖-gradient f (x' k)‖ ≤ M₀ := fun k ↦ hh_M₀ (x' k) (hx'_K₁ k)
  rw [isAsymptoticPseudotrajectory_iff]; intro T hT ε hε
  rw [isKushnerClarkNoise_iff] at hζ'
  let T' := T + 1
  let A_const := (2 * L + 1) * T' * Real.exp (L * T') + 1
  let C_tot := (1 + Real.exp (L * T)) * A_const
  have hC_tot_pos : 0 < C_tot := by positivity
  let η := min (ε / (2 * C_tot)) (δ₁ / (12 * C_tot))
  have hη_pos : 0 < η := lt_min (div_pos hε (by positivity)) (div_pos hδ₁_pos (by positivity))
  have hC_η_δ : C_tot * η < δ₁ / 6 := by
    calc C_tot * η ≤ C_tot * (δ₁ / (12 * C_tot)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hC_tot_pos.le
      _ = δ₁ / 12 := by field_simp [hC_tot_pos.ne']
      _ < δ₁ / 6 := by linarith
  have hA_pos : 0 < A_const := by positivity
  have hC_eq : C_tot = (1 + Real.exp (L * T)) * A_const := rfl
  have hA_le_C : A_const ≤ C_tot := by
    rw [hC_eq]; nlinarith [Real.exp_pos (L * T)]
  have hA_η_lt : A_const * η < δ₁ / 6 :=
    (mul_le_mul_of_nonneg_right hA_le_C hη_pos.le).trans_lt hC_η_δ
  have hb'_norm : Tendsto (fun j ↦ ‖b' j‖) atTop (𝓝 0) := by simpa only [norm_zero] using hb'.norm
  have hseq0 : Tendsto (fun j ↦ a' j * (M₀ + ‖b' j‖) + ‖b' j‖) atTop (𝓝 0) := by
    simpa using (ha'_zero.mul (tendsto_const_nhds.add hb'_norm)).add hb'_norm
  obtain ⟨N₁, hN₁⟩ := (((ha'_zero.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hj ↦ hj.le).and
    ((hseq0.eventually (gt_mem_nhds hη_pos)).mono fun _ hj ↦ hj.le)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := hζ' (T' + 1) (by positivity) η hη_pos
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    ((tendsto_stepClockIndex_atTop ha'_pos ha'_div).eventually_ge_atTop (max N₁ N₂))
  refine ⟨max 1 t₁, fun t ht s hs ↦ ?_⟩
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  let n := stepClockIndex a' t
  have hnN : max N₁ N₂ ≤ n := ht₁ t ((le_max_right _ _).trans ht)
  have hspec := stepClockIndex_spec ha'_pos ha'_div ht_pos
  let r₀ := t - stepClock a' n
  have hr0 : 0 ≤ r₀ := sub_nonneg.mpr hspec.1
  have hr1 : r₀ ≤ 1 := by
    linarith [(hN₁ n ((le_max_left _ _).trans hnN)).1, hspec.2, stepClock_succ a' n]
  have ha_small : ∀ k ≥ n, a' k ≤ 1 ∧ a' k * (M₀ + ‖b' k‖) + ‖b' k‖ ≤ η :=
    fun k hk ↦ hN₁ k ((le_max_left _ _).trans (hnN.trans hk))
  have hζ_small : ∀ m ≥ n, stepClock a' m ≤ stepClock a' n + (T' + 1) →
      ‖∑ j ∈ Finset.Ico n m, a' j • ζ' j‖ ≤ η :=
    fun m hm hmT ↦ (hN₂ n ((le_max_right _ _).trans hnN) m hm hmT).le
  have hinterp_infDist : ∀ u ∈ Set.Icc 0 T',
      Metric.infDist (interpolatedPath a' x' (stepClock a' n + u)) X ≤ (δ₁ / 2) / 2 := by
    intro u hu
    obtain ⟨k, hnk, hmem_Ico⟩ := shifted_cell_index_spec ha'_pos ha'_div n hu.1
    have htri := (norm_add_le (-gradient f (x' k)) (b' k)).trans (add_le_add_left (hh_bdd k) _)
    have h1 : ‖a' k • (-gradient f (x' k) + b' k)‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg (ha'_pos k).le]
      linarith [mul_le_mul_of_nonneg_left htri (ha'_pos k).le, norm_nonneg (b' k),
        (ha_small k hnk).2]
    have hk_single : a' k • ζ' k =
        (∑ j ∈ Finset.Ico n (k + 1), a' j • ζ' j) - ∑ j ∈ Finset.Ico n k, a' j • ζ' j := by
      rw [Finset.sum_Ico_succ_top hnk, add_sub_cancel_left]
    have h2 : ‖a' k • ζ' k‖ ≤ 2 * η := by
      rw [hk_single]
      linarith [norm_sub_le (∑ j ∈ Finset.Ico n (k + 1), a' j • ζ' j)
        (∑ j ∈ Finset.Ico n k, a' j • ζ' j),
        hζ_small (k + 1) (hnk.trans (Nat.le_succ k))
          (by linarith [(ha_small k hnk).1, stepClock_succ a' k, hmem_Ico.1, hu.2]),
        hζ_small k hnk (by linarith [hmem_Ico.1, hu.2])]
    have hstep_le : ‖x' (k + 1) - x' k‖ ≤ 3 * η := by
      rw [hrec k, add_sub_cancel_left, show -gradient f (x' k) + ζ' k + b' k =
        (-gradient f (x' k) + b' k) + ζ' k by abel, smul_add]
      linarith [norm_add_le (a' k • (-gradient f (x' k) + b' k)) (a' k • ζ' k)]
    have hd_xk : dist (interpolatedPath a' x' (stepClock a' n + u)) (x' k) ≤ 3 * η := by
      rw [dist_eq_norm]
      exact (norm_interpolatedPath_sub_le ha'_pos x' ⟨hmem_Ico.1, hmem_Ico.2.le⟩).trans hstep_le
    have hη_le : 3 * η ≤ (δ₁ / 2) / 2 := by
      have hA_ge1 : 1 ≤ A_const := by
        dsimp only [A_const]
        have : 0 ≤ (2 * L + 1) * T' * Real.exp (L * T') := by positivity
        linarith
      have hC_ge1 : 1 ≤ C_tot := hA_ge1.trans hA_le_C
      have hη_bound : η ≤ δ₁ / 12 := (min_le_right _ _).trans
        (div_le_div_of_nonneg_left hδ₁_pos.le (by positivity) (by linarith))
      linarith
    exact Metric.infDist_le_infDist_add_dist.trans
      (by rw [Metric.infDist_zero_of_mem (hx'_X k), zero_add]; linarith)
  have hA_η_lt12 : A_const * η < (δ₁ / 2) / 3 := by
    have h1 : A_const * η ≤ C_tot * η := mul_le_mul_of_nonneg_right hA_le_C hη_pos.le
    have h2 : C_tot * η ≤ δ₁ / 12 := by
      calc C_tot * η ≤ C_tot * (δ₁ / (12 * C_tot)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hC_tot_pos.le
        _ = δ₁ / 12 := by field_simp [hC_tot_pos.ne']
    linarith
  have hφ_cont_node : Continuous (fun τ : ℝ ↦ φ τ (x' n)) :=
    φ.continuous continuous_id continuous_const
  have hφ_node_in : ∀ u ∈ Set.Icc 0 T', Metric.infDist (φ u (x' n)) X ≤ δ₁ / 2 := by
    intro u hu
    refine (infDist_le_of_exit_bootstrap (half_pos hδ₁_pos)
      hφ_cont_node hinterp_infDist
      (by rw [φ.map_zero', Metric.infDist_zero_of_mem (hx'_X n)]; positivity)
      (fun w hw hstay ↦ ?_) u hu).trans (by linarith)
    have hle := norm_interpolatedPath_sub_flow_le_on_window (U := T') hL_nn hM₀_nn hη_pos.le
      (fun p hp q hq ↦ hh_lip_raw p q hp hq) hφ_deriv ha'_pos ha'_div hrec hx'_K₁ hh_bdd
      ha_small hζ_small hw.1 hw.2 (fun v hv ↦ (hstay v hv).trans (by linarith))
    rw [dist_eq_norm]; exact hle.trans_lt hA_η_lt12
  have h1 := norm_interpolatedPath_sub_flow_le_on_window (U := T') hL_nn hM₀_nn hη_pos.le
    (fun p hp q hq ↦ hh_lip_raw p q hp hq) hφ_deriv ha'_pos ha'_div hrec hx'_K₁ hh_bdd
    ha_small hζ_small (add_nonneg hr0 hs.1) (by linarith [hr1, hs.2, show T' = T + 1 from rfl])
    (fun v hv ↦ (hφ_node_in v ⟨hv.1, hv.2.trans
      (by linarith [hr1, hs.2, show T' = T + 1 from rfl])⟩).trans (by linarith))
  have h2 := norm_interpolatedPath_sub_flow_le_on_window (U := T') hL_nn hM₀_nn hη_pos.le
    (fun p hp q hq ↦ hh_lip_raw p q hp hq) hφ_deriv ha'_pos ha'_div hrec hx'_K₁ hh_bdd
    ha_small hζ_small hr0 (hr1.trans (by linarith [hT] : 1 ≤ T'))
    (fun v hv ↦ (hφ_node_in v ⟨hv.1, hv.2.trans (hr1.trans (by linarith [hT]))⟩).trans
      (by linarith))
  let y_r := interpolatedPath a' x' (stepClock a' n + r₀)
  have hφ_cont_yr : Continuous (fun τ : ℝ ↦ φ τ y_r) :=
    φ.continuous continuous_id continuous_const
  have hφ_yr_in : ∀ v ∈ Set.Icc 0 s, φ v y_r ∈ K₁ := by
    intro v hv
    refine (infDist_le_of_exit_bootstrap hδ₁_pos hφ_cont_yr
      (fun w hw ↦ hφ_node_in (r₀ + w)
        ⟨add_nonneg hr0 hw.1, by linarith [hr1, hw.2, hs.2, show T' = T + 1 from rfl]⟩)
      (by rw [φ.map_zero']; exact (hinterp_infDist r₀
        ⟨hr0, hr1.trans (by linarith [hT])⟩).trans (by linarith))
      (fun w hw hstay ↦ ?_) v hv).trans (by linarith)
    have hfl := norm_flow_sub_le_on_window (K := K₁)
      (fun p hp q hq ↦ hh_lip_raw p q hp hq) hφ_deriv (φ r₀ (x' n)) y_r hw.1
      (fun q hq ↦ (by
        rw [← φ.map_add, add_comm q r₀]
        have hq_in : Metric.infDist (φ (r₀ + q) (x' n)) X ≤ δ₁ / 2 := hφ_node_in (r₀ + q)
          ⟨add_nonneg hr0 hq.1, by linarith [hr1, hq.2, hw.2, hs.2, show T' = T + 1 from rfl]⟩
        exact hq_in.trans (by linarith)))
      (fun q hq ↦ hstay q hq)
    rw [← φ.map_add, add_comm w r₀, norm_sub_rev (φ r₀ (x' n))] at hfl
    have hexp_le : Real.exp (L * w) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw.2.trans hs.2) hL_nn)
    have hprod_le : Real.exp (L * w) * ‖y_r - φ r₀ (x' n)‖ ≤ Real.exp (L * T) * (A_const * η) :=
      mul_le_mul hexp_le h2 (norm_nonneg _) (Real.exp_pos _).le
    rw [dist_eq_norm]
    have hsum_le : Real.exp (L * T) * (A_const * η) ≤ C_tot * η := by
      have hexp_le_c : Real.exp (L * T) * A_const ≤ C_tot := by
        rw [hC_eq]; nlinarith [hA_pos]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hexp_le_c hη_pos.le
    linarith [hfl.trans hprod_le, hC_η_δ]
  have hS_lip := norm_flow_sub_le_on_window (K := K₁)
    (fun p hp q hq ↦ hh_lip_raw p q hp hq) hφ_deriv (φ r₀ (x' n)) y_r hs.1
    (fun v hv ↦ by
      rw [← φ.map_add, add_comm v r₀]
      have hv_in : Metric.infDist (φ (r₀ + v) (x' n)) X ≤ δ₁ / 2 := hφ_node_in (r₀ + v)
        ⟨add_nonneg hr0 hv.1, by linarith [hr1, hv.2, hs.2, show T' = T + 1 from rfl]⟩
      exact hv_in.trans (by linarith))
    hφ_yr_in
  rw [norm_sub_rev (φ r₀ (x' n))] at hS_lip
  have hS_bound := hS_lip.trans (mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL_nn))
    h2 (norm_nonneg _) (Real.exp_pos _).le)
  rw [dist_eq_norm, show t + s = stepClock a' n + (r₀ + s) by dsimp [r₀]; ring,
    show t = stepClock a' n + r₀ by dsimp [r₀]; ring,
    show interpolatedPath a' x' (stepClock a' n + (r₀ + s)) - φ s y_r =
      (interpolatedPath a' x' (stepClock a' n + (r₀ + s)) - φ (r₀ + s) (x' n)) +
      (φ s (φ r₀ (x' n)) - φ s y_r) by rw [← φ.map_add, add_comm s r₀]; abel]
  have hC_ε : C_tot * η ≤ ε / 2 := by
    calc C_tot * η ≤ C_tot * (ε / (2 * C_tot)) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hC_tot_pos.le
      _ = ε / 2 := by field_simp [hC_tot_pos.ne']
  have htot : A_const * η + Real.exp (L * T) * (A_const * η) = C_tot * η := by
    rw [hC_eq]; ring
  linarith [norm_add_le (interpolatedPath a' x' (stepClock a' n + (r₀ + s)) - φ (r₀ + s) (x' n))
    (φ s (φ r₀ (x' n)) - φ s y_r), half_lt_self hε]

private lemma isKushnerClarkNoise_neg_shift {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {a : ℕ → ℝ} {ζ : ℕ → E} (hζ : ProbabilityTheory.IsKushnerClarkNoise a ζ) (K : ℕ) :
    ProbabilityTheory.IsKushnerClarkNoise (fun m ↦ a (K + m)) (fun m ↦ -ζ (K + m)) := by
  rw [isKushnerClarkNoise_iff] at hζ ⊢
  intro T hT ε hε
  obtain ⟨N, hN⟩ := hζ T hT ε hε
  refine ⟨N, fun n hn m hnm hmT ↦ ?_⟩
  have hclock : ∀ p : ℕ, stepClock (fun j ↦ a (K + j)) p =
      stepClock a (K + p) - stepClock a K := fun p ↦ by
    induction p with
    | zero => simp
    | succ q ih => rw [stepClock_succ, ih, Nat.add_succ, stepClock_succ]; ring
  have hK_win : stepClock a (K + m) ≤ stepClock a (K + n) + T := by
    linarith [hmT, hclock m, hclock n]
  have hsum_eq : ∑ j ∈ Finset.Ico n m, a (K + j) • (-ζ (K + j)) =
      -(∑ l ∈ Finset.Ico (K + n) (K + m), a l • ζ l) := by
    rw [← Finset.sum_neg_distrib]
    have hshift := Finset.sum_Ico_add (fun l ↦ -(a l • ζ l)) n m K
    simpa only [smul_neg, Nat.add_comm K] using hshift
  rw [hsum_eq, norm_neg]
  exact hN (K + n) (hn.trans (Nat.le_add_left n K)) (K + m) (Nat.add_le_add_left hnm K) hK_win

/-- **Proposition 1** of Li, Xia, and Xu (arXiv:2203.03075v1): under
Assumptions 1–5 and the conditions of Lemma 2, the SPSA1-A iterates satisfy `x̂_k → xStar`
almost surely as `k → ∞`. -/
theorem spsa1A_tendsto_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
    {φ : Flow ℝ (EuclideanSpace ℝ (Fin n))} {xStar : EuclideanSpace ℝ (Fin n)}
    {a c : ℕ → ℝ} {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {εPlus εMinus : ℕ → Ω → ℝ}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k))
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (gHat k))
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
    (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
    (hε_plus_meas : ∀ k, Measurable (εPlus k))
    (hε_minus_meas : ∀ k, Measurable (εMinus k))
    (hε_cond : ∀ k, P[fun ω ↦ εPlus k ω - εMinus k ω |
      ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
    (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
      (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
      (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
    (hξHat_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ξHat k))
    (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
    (hξHat_cond : ∀ k, ∀ d ∈ signVectors n,
      P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
        ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
        fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
          ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0)
    (hx_step : ∀ k, ∀ᵐ ω ∂P, xHat (k + 1) ω = spsa1AStep (xHat k ω) (gHat k ω) (ξHat k ω) (a k))
    (h_gain : IsSpsa1AGainSchedule a c)
    (h_noise : HasBoundedSpsaNoise P f c xHat ξ εPlus εMinus)
    (h_c3 : HasUniformThirdDerivAlongIterates P f xHat)
    (h_stab : IsAsymptoticallyStableEquilibrium f φ xStar)
    (h_basin : IsBoundedAndVisitsBasinIO P φ xStar xHat) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ xHat k ω) atTop (𝓝 xStar) := by
  have hbias_zero := ae_tendsto_spsaBias_zero hf_meas h_gain.2.1 h_gain.2.2.2.2.1 hx_meas hg_meas
    hξ_meas hξ_indep hξ_law hε_plus_meas hε_minus_meas hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond h_noise h_c3
  have hkc_ae := ae_isKushnerClarkNoise_spsaNoise hf_meas hx_meas hg_meas hξ_meas hξ_indep hξ_law
    hε_plus_meas hε_minus_meas hε_cond hg_eq hξHat_meas hξHat_supp hξHat_cond h_gain h_noise
  obtain ⟨r, hr_pos, hc3_ae⟩ := h_c3
  obtain ⟨hφ_deriv, h_lyap, h_attr⟩ := h_stab
  obtain ⟨δ_attr, hδ_attr, hU_attr⟩ :=
    ProbabilityTheory.uniformlyAttracts_singleton_of_isAsymptoticallyStable φ xStar h_lyap h_attr
  filter_upwards [ae_all_iff.mpr hx_step, hbias_zero, hkc_ae, hc3_ae, h_basin]
    with ω hstep hbias hkc ⟨K, hf_cd, _⟩ ⟨hx_bdd, S, hS_comp, hS_basin, hS_io⟩
  let a' : ℕ → ℝ := fun m ↦ a (K + m)
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ xHat (K + m) ω
  let ζ' : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ -spsaNoise P xHat gHat ξHat (K + m) ω
  let b' : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ -spsaBias f P xHat gHat ξHat (K + m) ω
  have ha'_pos : ∀ m, 0 < a' m := fun m ↦ h_gain.1 (K + m)
  have ha'_div : ¬ Summable a' := fun hs ↦
    h_gain.2.2.2.1 ((summable_nat_add_iff K).mp (hs.congr fun m ↦ by dsimp [a']; rw [Nat.add_comm]))
  have ha'_zero : Tendsto a' atTop (𝓝 0) :=
    h_gain.2.2.1.comp (tendsto_add_atTop_nat K |>.congr fun m ↦ Nat.add_comm m K)
  have hrec' : ∀ m, x' (m + 1) = x' m + a' m • (-gradient f (x' m) + ζ' m + b' m) := fun m ↦ by
    change xHat (K + m + 1) ω = _
    rw [hstep (K + m), spsa1AStep_decomposition f P a xHat gHat ξHat (K + m) ω]
    dsimp [a', x', ζ', b']; rw [sub_eq_add_neg, ← smul_neg]; congr 2; abel
  have hx'_bdd : Bornology.IsBounded (Set.range x') :=
    hx_bdd.subset (by rintro _ ⟨m, rfl⟩; exact ⟨K + m, rfl⟩)
  have hζ' : ProbabilityTheory.IsKushnerClarkNoise a' ζ' := isKushnerClarkNoise_neg_shift hkc K
  have hb' : Tendsto b' atTop (𝓝 0) := by
    have h := (hbias.comp (tendsto_add_atTop_nat K |>.congr fun m ↦ Nat.add_comm m K)).neg
    rw [neg_zero] at h
    exact h.congr fun _ ↦ rfl
  have hW_eq : (⋃ m : ℕ, Metric.ball (x' m) r) = ⋃ k ≥ K, Metric.ball (xHat k ω) r := by
    ext z; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨K + m, Nat.le_add_right K m, hm⟩,
      fun ⟨k, hk, hzk⟩ ↦ ⟨k - K, by dsimp only [x']; rwa [Nat.add_sub_of_le hk]⟩⟩
  have hAPT := isAsymptoticPseudotrajectory_of_open_c3 hφ_deriv ha'_pos ha'_div ha'_zero hr_pos
    hrec' hx'_bdd hζ' hb' (hW_eq ▸ hf_cd)
  have hvisit' : ∀ M : ℕ, ∃ m ≥ M, x' m ∈ S := fun M ↦ by
    obtain ⟨k, hk, hxk⟩ := hS_io (K + M)
    exact ⟨k - K, by omega, by dsimp [x']; rwa [Nat.add_sub_of_le (le_trans (by omega) hk)]⟩
  let φ_sub : ℕ → ℕ := fun j ↦ Nat.recOn j (Classical.choose (hvisit' 0))
    fun _ prev ↦ Classical.choose (hvisit' (prev + 1))
  have hφ_mono : StrictMono φ_sub := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hvisit' (φ_sub j + 1))).1
  have hx'_mem : ∀ j, x' (φ_sub j) ∈ S := fun j ↦ by
    cases j with
    | zero => exact (Classical.choose_spec (hvisit' 0)).2
    | succ j => exact (Classical.choose_spec (hvisit' (φ_sub j + 1))).2
  have htend_clock : Tendsto (stepClock a') atTop atTop :=
    (tendsto_stepClock_atTop_iff_not_summable fun k ↦ (ha'_pos k).le).mpr ha'_div
  let τ : ℕ → ℝ := fun j ↦ stepClock a' (φ_sub j)
  have hτ_top : Tendsto τ atTop atTop := htend_clock.comp hφ_mono.tendsto_atTop
  have hτ_mem : ∀ j, interpolatedPath a' x' (τ j) ∈ S := fun j ↦ by
    simpa only [τ, interpolatedPath_stepClock ha'_pos] using hx'_mem j
  obtain ⟨_, htend_infDist, _⟩ := hAPT.tendsto_infDist_of_isCompact_subset_basin
    φ.isContinuousSemigroup isClosed_singleton hδ_attr hU_attr hS_comp hS_basin hτ_top hτ_mem
  have htend_path : Tendsto (interpolatedPath a' x') atTop (𝓝 xStar) :=
    tendsto_iff_dist_tendsto_zero.mpr (htend_infDist.congr fun t ↦ Metric.infDist_singleton)
  have htend_x' : Tendsto x' atTop (𝓝 xStar) :=
    (htend_path.comp htend_clock).congr fun m ↦ interpolatedPath_stepClock ha'_pos x' m
  exact (tendsto_add_atTop_iff_nat K).mp (htend_x'.congr fun m ↦ by dsimp [x']; rw [Nat.add_comm])

end Papers.arxiv_2203_03075

