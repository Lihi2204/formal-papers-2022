module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongda Hu, Arthur Charpentier, Mario
   Ghossoub, Alexander Schied, "Multiarmed Bandits Problem Under the Mean-Variance Setting",
   arXiv:2212.09192, https://arxiv.org/abs/2212.09192. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Multi-Armed Bandits Under the Mean-Variance Setting: Formulation and Bandit Model

This module establishes the probabilistic setup, sub-Gaussianity interface, mean-variance risk
criterion, empirical sample and policy statistics, causal learning policies, and martingale
orthogonality identities for the mean-variance multi-armed bandit problem.

## Main declarations

- Sub-Gaussianity: `IsSubGaussianWith`, `isSubGaussianWith_iff`, `optimalSubGaussianParam`,
  `isSubGaussianWith_optimalSubGaussianParam`.
- Bandit model and true arm statistics: `IsIIDBanditRewards`, `IsIndependentArms`,
  `iIndepFun_prod_of_isIIDBanditRewards_isIndependentArms`, `armMean`, `armVar`, `meanVar`,
  `mvTilde`, `armMeanVar`, `optMeanVar`, `optArms`, `armGap`, `maxMeanDiff`.
- Empirical sample statistics: `sampleMean`, `sampleVar`, `sampleMeanVar`,
  `sampleVar_eq_sq_sub_mean_sq`, `sampleVar_sub_add_sq`.
- Causal policies and empirical policy statistics: `CausalPolicy`, `armSeq`, `pullCount`,
  `obsReward`, `policyMean`, `policyVar`, `policyMeanVar`, `learningRegret`,
  `policyMean_eq_sum_sampleMean`, `policyVar_eq_sum_sampleVar_add`, `learningRegret_integrable`.
- Martingale orthogonality: `integral_obsReward_sub_armMean_eq_zero`,
  `integral_obsReward_sub_mul_obsReward_sub_eq_zero`,
  `integral_armMean_mul_obsReward_sub_eq_zero`, `integral_obsReward_sub_sq_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09192

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

section SubGaussian

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued random variable `X` on `(Ω, P)` is sub-Gaussian with parameter `θ` if `0 ≤ θ`
and `X - 𝔼[X]` has sub-Gaussian moment-generating function with variance proxy `θ ^ 2`. -/
def IsSubGaussianWith (X : Ω → ℝ) (θ : ℝ) (P : Measure Ω) : Prop :=
  0 ≤ θ ∧
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) ⟨θ ^ 2, sq_nonneg θ⟩ P

/-- Characterization of `IsSubGaussianWith` in terms of `HasSubgaussianMGF`. -/
theorem isSubGaussianWith_def (X : Ω → ℝ) (θ : ℝ) (P : Measure Ω) :
    IsSubGaussianWith X θ P ↔
      0 ≤ θ ∧ ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P)
        ⟨θ ^ 2, sq_nonneg θ⟩ P := Iff.rfl

/-- `simp` and `grind` normalization lemma for `IsSubGaussianWith`. -/
@[simp, grind =]
theorem isSubGaussianWith_iff (X : Ω → ℝ) (θ : ℝ) (P : Measure Ω) :
    IsSubGaussianWith X θ P ↔
      0 ≤ θ ∧ ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P)
        ⟨θ ^ 2, sq_nonneg θ⟩ P := Iff.rfl

/-- The sub-Gaussian parameter `θ` in `IsSubGaussianWith X θ P` is nonnegative. -/
theorem IsSubGaussianWith.nonneg {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω}
    (h : IsSubGaussianWith X θ P) : 0 ≤ θ := h.1

/-- Extract the centered `HasSubgaussianMGF` witness from `IsSubGaussianWith`. -/
theorem IsSubGaussianWith.hasSubgaussianMGF {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω}
    (h : IsSubGaussianWith X θ P) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ X ω - ∫ ω', X ω' ∂P) ⟨θ ^ 2, sq_nonneg θ⟩ P :=
  h.2

/-- A sub-Gaussian random variable is `AEStronglyMeasurable`. -/
theorem IsSubGaussianWith.aestronglyMeasurable {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω}
    (h : IsSubGaussianWith X θ P) : AEStronglyMeasurable X P :=
  (h.2.aestronglyMeasurable.add_const (∫ ω', X ω' ∂P)).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp)

/-- A sub-Gaussian random variable is `AEMeasurable`. -/
theorem IsSubGaussianWith.aemeasurable {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω}
    (h : IsSubGaussianWith X θ P) : AEMeasurable X P := h.aestronglyMeasurable.aemeasurable

/-- On a finite measure space, a sub-Gaussian random variable is integrable. -/
theorem IsSubGaussianWith.integrable {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsSubGaussianWith X θ P) : Integrable X P :=
  (h.2.integrable.add (integrable_const (∫ ω', X ω' ∂P))).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp [sub_add_cancel])

/-- On a finite measure space, a sub-Gaussian random variable belongs to `L^p`. -/
theorem IsSubGaussianWith.memLp {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsSubGaussianWith X θ P) (p : ℝ≥0) : MemLp X p P :=
  ((h.2.memLp p).add (memLp_const (∫ ω', X ω' ∂P))).ae_eq
    (Filter.Eventually.of_forall fun _ ↦ by simp [sub_add_cancel])

/-- On a finite measure space, a sub-Gaussian random variable belongs to `L^2`. -/
theorem IsSubGaussianWith.memLp_two {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : IsSubGaussianWith X θ P) : MemLp X 2 P := h.memLp 2

/-- The centered MGF bound of a sub-Gaussian random variable. -/
theorem IsSubGaussianWith.mgf_sub_integral_le {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω}
    (h : IsSubGaussianWith X θ P) (t : ℝ) :
    mgf (fun ω ↦ X ω - ∫ ω', X ω' ∂P) P t ≤ Real.exp (θ ^ 2 * t ^ 2 / 2) :=
  h.2.mgf_le t

/-- Monotonicity of `IsSubGaussianWith` in the parameter `θ`. -/
theorem IsSubGaussianWith.mono {X : Ω → ℝ} {θ θ' : ℝ} {P : Measure Ω}
    (h : IsSubGaussianWith X θ P) (hθ : θ ≤ θ') : IsSubGaussianWith X θ' P := by
  refine ⟨h.1.trans hθ, h.2.integrable_exp_mul, fun t ↦ (h.2.mgf_le t).trans ?_⟩
  refine Real.exp_le_exp.mpr ?_
  have hsq : θ ^ 2 ≤ θ' ^ 2 := by nlinarith [h.1]
  change (θ ^ 2 : ℝ) * t ^ 2 / 2 ≤ θ' ^ 2 * t ^ 2 / 2
  nlinarith [sq_nonneg t]

/-- Scaling a sub-Gaussian random variable by `r : ℝ` multiplies its parameter by `|r|`. -/
theorem IsSubGaussianWith.const_mul {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω}
    (h : IsSubGaussianWith X θ P) (r : ℝ) : IsSubGaussianWith (fun ω ↦ r * X ω) (|r| * θ) P := by
  have hfun' : ∀ ω, r * X ω - ∫ ω', r * X ω' ∂P = r * (X ω - ∫ ω', X ω' ∂P) := fun ω ↦ by
    rw [integral_const_mul, mul_sub]
  refine ⟨mul_nonneg (abs_nonneg r) h.1, fun t ↦ ?_, fun t ↦ ?_⟩
  · simp_rw [hfun', ← mul_assoc]; exact h.2.integrable_exp_mul (t * r)
  · have hfun : (fun ω ↦ r * X ω - ∫ ω', r * X ω' ∂P) =
        (fun ω ↦ r * (X ω - ∫ ω', X ω' ∂P)) := funext hfun'
    rw [hfun, mgf_const_mul, mul_comm]
    refine (h.2.mgf_le (t * r)).trans_eq ?_
    congr 1; change (θ ^ 2 : ℝ) * (t * r) ^ 2 / 2 = (|r| * θ) ^ 2 * t ^ 2 / 2
    rw [mul_pow, mul_pow, sq_abs]; ring

/-- Subtracting a constant preserves sub-Gaussianity on a probability space. -/
theorem IsSubGaussianWith.sub_const {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsSubGaussianWith X θ P) (c : ℝ) : IsSubGaussianWith (fun ω ↦ X ω - c) θ P := by
  refine ⟨h.1, ?_⟩
  have hint : (∫ ω', (X ω' - c) ∂P) = (∫ ω', X ω' ∂P) - c := by
    rw [integral_sub h.integrable (integrable_const c), integral_const, smul_eq_mul,
      probReal_univ, one_mul]
  have hfun : (fun ω ↦ (X ω - c) - ∫ ω', (X ω' - c) ∂P) = (fun ω ↦ X ω - ∫ ω', X ω' ∂P) := by
    ext ω; rw [hint]; ring
  rw [hfun]; exact h.2

/-- Adding a constant preserves sub-Gaussianity on a probability space. -/
theorem IsSubGaussianWith.add_const {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (h : IsSubGaussianWith X θ P) (c : ℝ) : IsSubGaussianWith (fun ω ↦ X ω + c) θ P := by
  simpa only [sub_neg_eq_add] using h.sub_const (-c)

/-- Negating a sub-Gaussian random variable preserves its parameter. -/
theorem IsSubGaussianWith.neg {X : Ω → ℝ} {θ : ℝ} {P : Measure Ω}
    (h : IsSubGaussianWith X θ P) : IsSubGaussianWith (fun ω ↦ -X ω) θ P := by
  refine ⟨h.1, ?_⟩
  have hfun : (fun ω ↦ -X ω - ∫ ω', -X ω' ∂P) = -(fun ω ↦ X ω - ∫ ω', X ω' ∂P) := by
    ext ω; rw [integral_neg]; simp only [Pi.neg_apply]; ring
  rw [hfun]; exact h.2.neg

/-- The sum of two (possibly dependent) sub-Gaussian random variables on a probability space is
sub-Gaussian with parameter `θ₁ + θ₂`. -/
theorem IsSubGaussianWith.add {X Y : Ω → ℝ} {θ₁ θ₂ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsSubGaussianWith X θ₁ P) (hY : IsSubGaussianWith Y θ₂ P) :
    IsSubGaussianWith (fun ω ↦ X ω + Y ω) (θ₁ + θ₂) P := by
  refine ⟨add_nonneg hX.1 hY.1, ?_⟩
  have hadd := hX.2.add hY.2
  have hs₁ : (⟨θ₁ ^ 2, sq_nonneg θ₁⟩ : ℝ≥0) = ⟨θ₁, hX.1⟩ ^ 2 := by
    apply NNReal.coe_injective; simp [sq]
  have hs₂ : (⟨θ₂ ^ 2, sq_nonneg θ₂⟩ : ℝ≥0) = ⟨θ₂, hY.1⟩ ^ 2 := by
    apply NNReal.coe_injective; simp [sq]
  have h1 : NNReal.sqrt ⟨θ₁ ^ 2, sq_nonneg θ₁⟩ = ⟨θ₁, hX.1⟩ :=
    (congrArg NNReal.sqrt hs₁).trans (NNReal.sqrt_sq _)
  have h2 : NNReal.sqrt ⟨θ₂ ^ 2, sq_nonneg θ₂⟩ = ⟨θ₂, hY.1⟩ :=
    (congrArg NNReal.sqrt hs₂).trans (NNReal.sqrt_sq _)
  have hparam : (NNReal.sqrt ⟨θ₁ ^ 2, sq_nonneg θ₁⟩ +
      NNReal.sqrt ⟨θ₂ ^ 2, sq_nonneg θ₂⟩) ^ 2 = ⟨(θ₁ + θ₂) ^ 2, sq_nonneg (θ₁ + θ₂)⟩ := by
    rw [h1, h2]; apply NNReal.coe_injective; simp [sq]; rfl
  have hfun : (fun ω ↦ (X ω - ∫ ω', X ω' ∂P) + (Y ω - ∫ ω', Y ω' ∂P)) =
      (fun ω ↦ (X ω + Y ω) - ∫ ω', (X ω' + Y ω') ∂P) := by
    ext ω; rw [integral_add hX.integrable hY.integrable]; ring
  rw [← hparam, ← hfun]; exact hadd

/-- Sub-Gaussianity is invariant under identical distributions. -/
theorem IsSubGaussianWith.identDistrib {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ} {θ : ℝ}
    (h : IsSubGaussianWith X θ P) (hXY : IdentDistrib X Y P P') : IsSubGaussianWith Y θ P' := by
  refine ⟨h.1, ?_⟩
  rw [← hXY.integral_eq]
  exact h.2.congr_identDistrib (hXY.comp (measurable_id.sub measurable_const))

/-- A bounded random variable taking values almost surely in `[a, b]` on a probability space is
sub-Gaussian with parameter `(b - a) / 2`. -/
theorem isSubGaussianWith_of_mem_Icc {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {a b : ℝ} (hm : AEMeasurable X P) (hb : ∀ᵐ ω ∂P, X ω ∈ Set.Icc a b) :
    IsSubGaussianWith X ((b - a) / 2) P := by
  obtain ⟨ω₀, hω₀⟩ := hb.exists
  have hab : a ≤ b := hω₀.1.trans hω₀.2
  have hnn : ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) = ⟨((b - a) / 2) ^ 2, sq_nonneg _⟩ := by
    ext; simp [Real.norm_of_nonneg (sub_nonneg.mpr hab)]; rfl
  refine ⟨by linarith, ?_⟩
  rw [← hnn]; exact hasSubgaussianMGF_of_mem_Icc hm hb

/-- The optimal common sub-Gaussianity parameter `θ*` across all `K` arms. -/
noncomputable def optimalSubGaussianParam {K : ℕ} (X : Fin K → Ω → ℝ) (P : Measure Ω) : ℝ :=
  sInf {θ : ℝ | ∀ i, IsSubGaussianWith (X i) θ P}

/-- Unfolding lemma for `optimalSubGaussianParam`. -/
theorem optimalSubGaussianParam_def {K : ℕ} (X : Fin K → Ω → ℝ) (P : Measure Ω) :
    optimalSubGaussianParam X P = sInf {θ : ℝ | ∀ i, IsSubGaussianWith (X i) θ P} := rfl

/-- For `K > 0`, the optimal sub-Gaussian parameter `θ*` is nonnegative. -/
theorem optimalSubGaussianParam_nonneg {K : ℕ} [NeZero K] (X : Fin K → Ω → ℝ) (P : Measure Ω) :
    0 ≤ optimalSubGaussianParam X P :=
  Real.sInf_nonneg fun _ hθ ↦ (hθ 0).nonneg

/-- Any common sub-Gaussian parameter bounds `optimalSubGaussianParam` from above. -/
theorem optimalSubGaussianParam_le {K : ℕ} [NeZero K] {X : Fin K → Ω → ℝ} {P : Measure Ω}
    {θ : ℝ} (h : ∀ i, IsSubGaussianWith (X i) θ P) : optimalSubGaussianParam X P ≤ θ :=
  csInf_le ⟨0, fun _ ht ↦ (ht 0).nonneg⟩ h

/-- Whenever a common sub-Gaussian parameter exists for `K > 0` arms, `optimalSubGaussianParam`
itself is a valid common sub-Gaussianity parameter for every arm. -/
theorem isSubGaussianWith_optimalSubGaussianParam {K : ℕ} [NeZero K] {X : Fin K → Ω → ℝ}
    {P : Measure Ω} (hex : ∃ θ : ℝ, ∀ i, IsSubGaussianWith (X i) θ P) (i : Fin K) :
    IsSubGaussianWith (X i) (optimalSubGaussianParam X P) P := by
  obtain ⟨θ₀, hθ₀⟩ := hex
  refine ⟨optimalSubGaussianParam_nonneg X P, (hθ₀ i).2.integrable_exp_mul, fun t ↦ ?_⟩
  have h_le_eps : ∀ n : ℕ, mgf (fun ω ↦ X i ω - ∫ ω', X i ω' ∂P) P t ≤
      Real.exp ((optimalSubGaussianParam X P + 1 / ((n : ℝ) + 1)) ^ 2 * t ^ 2 / 2) := by
    intro n
    have hlt : optimalSubGaussianParam X P < optimalSubGaussianParam X P + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨θ, hθS, hθlt⟩ := exists_lt_of_csInf_lt ⟨θ₀, hθ₀⟩ hlt
    refine ((hθS i).mgf_sub_integral_le t).trans (Real.exp_le_exp.mpr ?_)
    have hsq : θ ^ 2 ≤ (optimalSubGaussianParam X P + 1 / ((n : ℝ) + 1)) ^ 2 :=
      by nlinarith [(hθS i).nonneg, hθlt.le]
    nlinarith [sq_nonneg t]
  have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Filter.Tendsto (fun n : ℕ ↦ optimalSubGaussianParam X P + 1 / ((n : ℝ) + 1))
      Filter.atTop (nhds (optimalSubGaussianParam X P)) := by
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hcont : Continuous fun x : ℝ ↦ Real.exp (x ^ 2 * t ^ 2 / 2) := by fun_prop
  exact ge_of_tendsto (hcont.continuousAt.tendsto.comp h1) (Filter.Eventually.of_forall h_le_eps)

end SubGaussian

section BanditModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An i.i.d. multi-armed bandit reward process: each coordinate `X t i` is measurable, the
reward vectors `ω ↦ (X t · ω)` are mutually independent across `t : ℕ`, and each vector has
the same distribution as `ω ↦ (X 0 · ω)`. Arms at the same index `t` may be dependent. -/
def IsIIDBanditRewards {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ t i, Measurable (X t i)) ∧
    ProbabilityTheory.iIndepFun (fun t ω i ↦ X t i ω) P ∧
    ∀ t, ProbabilityTheory.IdentDistrib (fun ω i ↦ X t i ω) (fun ω i ↦ X 0 i ω) P P

/-- Unfolding lemma for `IsIIDBanditRewards`. -/
theorem isIIDBanditRewards_def {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) :
    IsIIDBanditRewards X P ↔ (∀ t i, Measurable (X t i)) ∧
      ProbabilityTheory.iIndepFun (fun t ω i ↦ X t i ω) P ∧
      ∀ t, ProbabilityTheory.IdentDistrib (fun ω i ↦ X t i ω) (fun ω i ↦ X 0 i ω) P P :=
  Iff.rfl

/-- Every coordinate `X t i` of an i.i.d. bandit reward process is measurable. -/
theorem IsIIDBanditRewards.measurable {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (h : IsIIDBanditRewards X P) (t : ℕ) (i : Fin K) : Measurable (X t i) := h.1 t i

/-- An i.i.d. bandit reward process lives on a probability space. -/
theorem IsIIDBanditRewards.isProbabilityMeasure {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (h : IsIIDBanditRewards X P) : IsProbabilityMeasure P := h.2.1.isProbabilityMeasure

/-- For any fixed arm `i`, `X t i` and `X 0 i` are identically distributed. -/
theorem IsIIDBanditRewards.identDistrib_arm {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (h : IsIIDBanditRewards X P) (t : ℕ) (i : Fin K) :
    ProbabilityTheory.IdentDistrib (X t i) (X 0 i) P P :=
  (h.2.2 t).comp (measurable_pi_apply i)

/-- For any fixed arm `i`, the sequence `t ↦ X t i` is mutually independent. -/
theorem IsIIDBanditRewards.iIndepFun_arm {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (h : IsIIDBanditRewards X P) (i : Fin K) : ProbabilityTheory.iIndepFun (fun t ω ↦ X t i ω) P :=
  h.2.1.comp (fun _ v ↦ v i) (fun _ ↦ measurable_pi_apply i)

/-- The expectation of `X t i` agrees with `X 0 i` for all `t`. -/
theorem IsIIDBanditRewards.integral_arm_eq {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (h : IsIIDBanditRewards X P) (t : ℕ) (i : Fin K) : ∫ ω, X t i ω ∂P = ∫ ω, X 0 i ω ∂P :=
  (h.identDistrib_arm t i).integral_eq

/-- The variance of `X t i` agrees with `X 0 i` for all `t`. -/
theorem IsIIDBanditRewards.variance_arm_eq {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (h : IsIIDBanditRewards X P) (t : ℕ) (i : Fin K) :
    ProbabilityTheory.variance (X t i) P = ProbabilityTheory.variance (X 0 i) P :=
  (h.identDistrib_arm t i).variance_eq

/-- `L^p` membership transfers from `X 0 i` to `X t i`. -/
theorem IsIIDBanditRewards.memLp_arm {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (h : IsIIDBanditRewards X P) {i : Fin K} {p : ℝ≥0∞} (hp : MemLp (X 0 i) p P) (t : ℕ) :
    MemLp (X t i) p P := (h.identDistrib_arm t i).symm.memLp_snd hp

/-- Sub-Gaussianity transfers from `X 0 i` to `X t i`. -/
theorem IsIIDBanditRewards.isSubGaussianWith_arm {K : ℕ} {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (h : IsIIDBanditRewards X P) {i : Fin K} {θ : ℝ} (hsg : IsSubGaussianWith (X 0 i) θ P)
    (t : ℕ) : IsSubGaussianWith (X t i) θ P :=
  hsg.identDistrib (h.identDistrib_arm t i).symm

/-- Arm independence at every index `t : ℕ`. -/
def IsIndependentArms {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ X t i ω) P

/-- Unfolding lemma for `IsIndependentArms`. -/
theorem isIndependentArms_def {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) :
    IsIndependentArms X P ↔ ∀ t, ProbabilityTheory.iIndepFun (fun i ω ↦ X t i ω) P := Iff.rfl

/-- Combining i.i.d. reward vectors with arm-wise independence yields joint mutual independence
over `ℕ × Fin K`. -/
theorem iIndepFun_prod_of_isIIDBanditRewards_isIndependentArms {K : ℕ}
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P) :
    ProbabilityTheory.iIndepFun (fun p : ℕ × Fin K ↦ X p.1 p.2) P :=
  ProbabilityTheory.iIndepFun_uncurry' hIID.1 hIID.2.1 hIndep

/-- True mean reward `μ_i` of arm `i`. -/
noncomputable def armMean {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (i : Fin K) : ℝ :=
  ∫ ω, X 0 i ω ∂P

/-- True variance `σ_i^2` of arm `i`. -/
noncomputable def armVar {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (i : Fin K) : ℝ :=
  ProbabilityTheory.variance (X 0 i) P

/-- Mean-variance objective `(1 - ρ) * v - ρ * μ`. -/
def meanVar (ρ μ v : ℝ) : ℝ := (1 - ρ) * v - ρ * μ

/-- Rescaled mean-variance objective `v - ρtilde * μ`. -/
def mvTilde (ρtilde μ v : ℝ) : ℝ := v - ρtilde * μ

/-- True mean-variance objective `MV^ρ_i` of arm `i`. -/
noncomputable def armMeanVar {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ)
    (i : Fin K) : ℝ := meanVar ρ (armMean X P i) (armVar X P i)

/-- Minimum true mean-variance value across all arms. -/
noncomputable def optMeanVar {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin K)).Nonempty then Finset.univ.inf' h (armMeanVar X P ρ)
  else 0

/-- Set of optimal arms minimizing `armMeanVar`. -/
def optArms {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ) : Set (Fin K) :=
  {i : Fin K | ∀ j : Fin K, armMeanVar X P ρ i ≤ armMeanVar X P ρ j}

/-- Mean-variance gap `Δ_i = MV^ρ_i - min_j MV^ρ_j`. -/
noncomputable def armGap {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ)
    (i : Fin K) : ℝ := armMeanVar X P ρ i - optMeanVar X P ρ

/-- Maximum absolute mean difference `Γ_{i, max} = max_h |μ_i - μ_h|`. -/
noncomputable def maxMeanDiff {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (i : Fin K) : ℝ :=
  Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun h ↦ |armMean X P i - armMean X P h|

/-- Unfolding lemma for `armMean`. -/
theorem armMean_def {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (i : Fin K) :
    armMean X P i = ∫ ω, X 0 i ω ∂P := rfl

/-- Unfolding lemma for `armVar`. -/
theorem armVar_def {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (i : Fin K) :
    armVar X P i = ProbabilityTheory.variance (X 0 i) P := rfl

/-- True arm variance is always nonnegative. -/
@[simp] theorem armVar_nonneg {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (i : Fin K) :
    0 ≤ armVar X P i := ProbabilityTheory.variance_nonneg _ _

/-- Unfolding lemma for `meanVar`. -/
theorem meanVar_def (ρ μ v : ℝ) : meanVar ρ μ v = (1 - ρ) * v - ρ * μ := rfl

/-- Unfolding lemma for `mvTilde`. -/
theorem mvTilde_def (ρtilde μ v : ℝ) : mvTilde ρtilde μ v = v - ρtilde * μ := rfl

/-- Unfolding lemma for `armMeanVar`. -/
theorem armMeanVar_def {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ) (i : Fin K) :
    armMeanVar X P ρ i = meanVar ρ (armMean X P i) (armVar X P i) := rfl

/-- Risk-neutral specialization `ρ = 1` reduces `meanVar` to `-μ`. -/
@[simp] theorem meanVar_one (μ v : ℝ) : meanVar 1 μ v = -μ := by simp [meanVar]

/-- Pure variance-minimization specialization `ρ = 0` reduces `meanVar` to `v`. -/
@[simp] theorem meanVar_zero (μ v : ℝ) : meanVar 0 μ v = v := by simp [meanVar]

/-- For `ρ ≠ 1`, `meanVar ρ μ v` equals `(1 - ρ) * mvTilde (ρ / (1 - ρ)) μ v`. -/
theorem meanVar_eq_mul_mvTilde {ρ : ℝ} (hρ : ρ ≠ 1) (μ v : ℝ) :
    meanVar ρ μ v = (1 - ρ) * mvTilde (ρ / (1 - ρ)) μ v := by
  have h1 : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [meanVar_def, mvTilde_def]; field_simp

/-- Explicit formula relating `meanVar` to the rescaled parameter `ρ / (1 - ρ)`. -/
theorem meanVar_eq_sub_div {ρ : ℝ} (hρ : ρ ≠ 1) (μ v : ℝ) :
    meanVar ρ μ v = (1 - ρ) * (v - (ρ / (1 - ρ)) * μ) := meanVar_eq_mul_mvTilde hρ μ v

/-- Difference of two arms' mean-variance objectives in terms of variance and mean differences. -/
theorem armMeanVar_sub_eq {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ)
    (i j : Fin K) :
    armMeanVar X P ρ i - armMeanVar X P ρ j =
      (1 - ρ) * (armVar X P i - armVar X P j) - ρ * (armMean X P i - armMean X P j) := by
  simp only [armMeanVar_def, meanVar_def]; ring

/-- Unfolding lemma for `optMeanVar` when `K > 0`. -/
@[simp] theorem optMeanVar_eq_inf' {K : ℕ} [NeZero K] (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω)
    (ρ : ℝ) : optMeanVar X P ρ = Finset.univ.inf' Finset.univ_nonempty (armMeanVar X P ρ) := by
  simp [optMeanVar]

/-- `optMeanVar` is a lower bound on every arm's mean-variance objective. -/
theorem optMeanVar_le {K : ℕ} [NeZero K] (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ)
    (i : Fin K) : optMeanVar X P ρ ≤ armMeanVar X P ρ i := by
  rw [optMeanVar_eq_inf']; exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Characterization of membership in `optArms`. -/
@[simp, grind =] theorem mem_optArms_iff {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ)
    (i : Fin K) : i ∈ optArms X P ρ ↔ ∀ j : Fin K, armMeanVar X P ρ i ≤ armMeanVar X P ρ j :=
  Iff.rfl

/-- An arm is optimal if and only if its mean-variance achieves `optMeanVar`. -/
theorem mem_optArms_iff_eq_optMeanVar {K : ℕ} [NeZero K] (X : ℕ → Fin K → Ω → ℝ)
    (P : Measure Ω) (ρ : ℝ) (i : Fin K) :
    i ∈ optArms X P ρ ↔ armMeanVar X P ρ i = optMeanVar X P ρ := by
  rw [mem_optArms_iff, optMeanVar_eq_inf']
  exact ⟨fun hi ↦ le_antisymm (Finset.le_inf' _ _ fun j _ ↦ hi j)
      (Finset.inf'_le _ (Finset.mem_univ i)),
    fun hi j ↦ hi ▸ Finset.inf'_le _ (Finset.mem_univ j)⟩

/-- For `K > 0`, the set of optimal arms is nonempty. -/
theorem optArms_nonempty {K : ℕ} [NeZero K] (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ) :
    (optArms X P ρ).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin K))
    (armMeanVar X P ρ)
  exact ⟨i, (mem_optArms_iff_eq_optMeanVar X P ρ i).mpr (by rw [optMeanVar_eq_inf', hi])⟩

/-- Unfolding lemma for `armGap`. -/
theorem armGap_def {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ) (i : Fin K) :
    armGap X P ρ i = armMeanVar X P ρ i - optMeanVar X P ρ := rfl

/-- Every arm gap is nonnegative. -/
@[simp] theorem armGap_nonneg {K : ℕ} [NeZero K] (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ)
    (i : Fin K) : 0 ≤ armGap X P ρ i := sub_nonneg.mpr (optMeanVar_le X P ρ i)

/-- An arm has zero gap if and only if it is optimal. -/
theorem armGap_eq_zero_iff {K : ℕ} [NeZero K] (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ)
    (i : Fin K) : armGap X P ρ i = 0 ↔ i ∈ optArms X P ρ := by
  rw [armGap_def, sub_eq_zero, mem_optArms_iff_eq_optMeanVar]

/-- An arm has positive gap if and only if it is suboptimal. -/
theorem armGap_pos_iff {K : ℕ} [NeZero K] (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ)
    (i : Fin K) : 0 < armGap X P ρ i ↔ i ∉ optArms X P ρ := by
  rw [← armGap_eq_zero_iff X P ρ i]
  exact lt_iff_le_and_ne.trans (by simp [armGap_nonneg X P ρ i, ne_comm])

/-- Expressing `armGap` relative to any optimal arm `i₀ ∈ optArms X P ρ`. -/
theorem armGap_eq_sub {K : ℕ} [NeZero K] {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ : ℝ}
    {i₀ : Fin K} (hi₀ : i₀ ∈ optArms X P ρ) (i : Fin K) :
    armGap X P ρ i = armMeanVar X P ρ i - armMeanVar X P ρ i₀ := by
  rw [armGap_def, (mem_optArms_iff_eq_optMeanVar X P ρ i₀).mp hi₀]

/-- `maxMeanDiff` is nonnegative. -/
@[simp] theorem maxMeanDiff_nonneg {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (i : Fin K) :
    0 ≤ maxMeanDiff X P i :=
  le_trans (abs_nonneg _) (Finset.le_sup' (f := fun h ↦ |armMean X P i - armMean X P h|)
    (Finset.mem_univ i))

/-- Pairwise mean difference is bounded by `maxMeanDiff`. -/
theorem abs_armMean_sub_le_maxMeanDiff {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω)
    (i h : Fin K) : |armMean X P i - armMean X P h| ≤ maxMeanDiff X P i :=
  Finset.le_sup' (f := fun h ↦ |armMean X P i - armMean X P h|) (Finset.mem_univ h)

/-- Upper bound characterization for `maxMeanDiff`. -/
theorem maxMeanDiff_le_iff {K : ℕ} (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (i : Fin K)
    {c : ℝ} : maxMeanDiff X P i ≤ c ↔ ∀ h : Fin K, |armMean X P i - armMean X P h| ≤ c :=
  ⟨fun h j ↦ le_trans (abs_armMean_sub_le_maxMeanDiff X P i j) h,
    fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩

end BanditModel

section SampleStats

variable {Ω : Type*}

/-- Empirical sample mean of the first `m` observations `Y 0, ..., Y (m - 1)`. -/
noncomputable def sampleMean (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (∑ s ∈ Finset.range m, Y s ω) / (m : ℝ)

/-- Empirical sample variance of the first `m` observations `Y 0, ..., Y (m - 1)`. -/
noncomputable def sampleVar (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (∑ s ∈ Finset.range m, (Y s ω - sampleMean Y m ω) ^ 2) / (m : ℝ)

/-- Empirical sample mean-variance objective of the first `m` observations. -/
noncomputable def sampleMeanVar (Y : ℕ → Ω → ℝ) (ρ : ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  meanVar ρ (sampleMean Y m ω) (sampleVar Y m ω)

/-- Unfolding lemma for `sampleMean`. -/
theorem sampleMean_def (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    sampleMean Y m ω = (∑ s ∈ Finset.range m, Y s ω) / (m : ℝ) := rfl

/-- Unfolding lemma for `sampleVar`. -/
theorem sampleVar_def (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    sampleVar Y m ω = (∑ s ∈ Finset.range m, (Y s ω - sampleMean Y m ω) ^ 2) / (m : ℝ) := rfl

/-- Unfolding lemma for `sampleMeanVar`. -/
theorem sampleMeanVar_def (Y : ℕ → Ω → ℝ) (ρ : ℝ) (m : ℕ) (ω : Ω) :
    sampleMeanVar Y ρ m ω = meanVar ρ (sampleMean Y m ω) (sampleVar Y m ω) := rfl

/-- Linear decomposition of empirical minus true mean-variance. -/
theorem sampleMeanVar_sub_eq (Y : ℕ → Ω → ℝ) (ρ : ℝ) (m : ℕ) (ω : Ω) (μ v : ℝ) :
    sampleMeanVar Y ρ m ω - meanVar ρ μ v =
      (1 - ρ) * (sampleVar Y m ω - v) - ρ * (sampleMean Y m ω - μ) := by
  simp only [sampleMeanVar_def, meanVar_def]; ring

/-- With zero samples, the sample mean is `0`. -/
@[simp] theorem sampleMean_zero (Y : ℕ → Ω → ℝ) (ω : Ω) : sampleMean Y 0 ω = 0 := by
  simp [sampleMean]

/-- With zero samples, the sample variance is `0`. -/
@[simp] theorem sampleVar_zero (Y : ℕ → Ω → ℝ) (ω : Ω) : sampleVar Y 0 ω = 0 := by
  simp [sampleVar]

/-- The empirical sample variance is nonnegative. -/
@[simp] theorem sampleVar_nonneg (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : 0 ≤ sampleVar Y m ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg m)

/-- The deviations around `sampleMean` sum to zero. -/
theorem sum_sub_sampleMean_eq_zero (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    ∑ s ∈ Finset.range m, (Y s ω - sampleMean Y m ω) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sampleMean_def]
    field_simp; ring

/-- Expansion of `∑_{s < m} (Y_s - c)^2` around the sample mean. -/
theorem sum_sq_sub_const_eq (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) (c : ℝ) :
    ∑ s ∈ Finset.range m, (Y s ω - c) ^ 2 =
      (m : ℝ) * sampleVar Y m ω + (m : ℝ) * (sampleMean Y m ω - c) ^ 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hexp : ∀ s ∈ Finset.range m, (Y s ω - c) ^ 2 =
      (Y s ω - sampleMean Y m ω) ^ 2 + 2 * (sampleMean Y m ω - c) * (Y s ω - sampleMean Y m ω) +
        (sampleMean Y m ω - c) ^ 2 := fun s _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_sub_sampleMean_eq_zero, mul_zero, add_zero, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, sampleVar_def]
  field_simp

/-- Algebraic identity expressing `sampleVar` as average square minus squared mean. -/
theorem sampleVar_eq_sq_sub_mean_sq (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    sampleVar Y m ω = (∑ s ∈ Finset.range m, Y s ω ^ 2) / (m : ℝ) - sampleMean Y m ω ^ 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have h := sum_sq_sub_const_eq Y m ω 0
  simp only [sub_zero] at h; rw [h]; field_simp; ring

/-- Algebraic identity decomposing centered empirical variance error into an average of
centered squared deviations minus `σ^2`, for `0 < m`. -/
theorem sampleVar_sub_add_sq (Y : ℕ → Ω → ℝ) {m : ℕ} (hm : 0 < m) (ω : Ω) (μ σ : ℝ) :
    sampleVar Y m ω - σ ^ 2 + (sampleMean Y m ω - μ) ^ 2 =
      (∑ s ∈ Finset.range m, ((Y s ω - μ) ^ 2 - σ ^ 2)) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sum_sq_sub_const_eq Y m ω μ]
  field_simp; ring

/-- Subtracting a constant shifts `sampleMean` when `0 < m`. -/
theorem sampleMean_sub_const (Y : ℕ → Ω → ℝ) {m : ℕ} (hm : 0 < m) (ω : Ω) (c : ℝ) :
    sampleMean (fun s ω' ↦ Y s ω' - c) m ω = sampleMean Y m ω - c := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [sampleMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    sampleMean_def]
  field_simp

/-- Subtracting a constant leaves `sampleVar` unchanged for all `m : ℕ`. -/
theorem sampleVar_sub_const (Y : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) (c : ℝ) :
    sampleVar (fun s ω' ↦ Y s ω' - c) m ω = sampleVar Y m ω := by
  by_cases hm : m = 0
  · subst hm; simp
  simp only [sampleVar_def, sampleMean_sub_const Y (Nat.pos_of_ne_zero hm) ω c]
  exact congrArg (· / (m : ℝ)) (Finset.sum_congr rfl fun s _ ↦ by ring)

/-- Measurability of `sampleMean`. -/
theorem measurable_sampleMean [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ s, Measurable (Y s)) (m : ℕ) : Measurable (sampleMean Y m) :=
  (Finset.measurable_sum _ fun s _ ↦ hY s).div_const _

/-- Measurability of `sampleVar`. -/
theorem measurable_sampleVar [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ s, Measurable (Y s)) (m : ℕ) : Measurable (sampleVar Y m) :=
  (Finset.measurable_sum _ fun s _ ↦ ((hY s).sub (measurable_sampleMean hY m)).pow_const
    2).div_const _

/-- Measurability of `sampleMeanVar`. -/
theorem measurable_sampleMeanVar [MeasurableSpace Ω] {Y : ℕ → Ω → ℝ}
    (hY : ∀ s, Measurable (Y s)) (ρ : ℝ) (m : ℕ) : Measurable (sampleMeanVar Y ρ m) :=
  (measurable_const.mul (measurable_sampleVar hY m)).sub
    (measurable_const.mul (measurable_sampleMean hY m))

end SampleStats

section CausalPolicy

/-- A causal (non-anticipating) learning policy for a `K`-armed bandit selects at each round `t`
a measurable arm in `Fin K` as a function of the prior `t` observed `(arm, reward)` pairs. -/
structure CausalPolicy (K : ℕ) where
  /-- Decision rule at round `t`, mapping prior observed `(arm, reward)` history to `Fin K`. -/
  choose : (t : ℕ) → (Fin t → Fin K × ℝ) → Fin K
  measurable_choose : ∀ t, Measurable (choose t)

/-- Constant causal policy that selects a fixed arm `i₀` at every round. -/
def CausalPolicy.const {K : ℕ} (i₀ : Fin K) : CausalPolicy K where
  choose _ _ := i₀
  measurable_choose _ := measurable_const

variable {K : ℕ} {Ω : Type*}

/-- History of `(arm, reward)` pairs observed before round `t` under causal policy `π` and
reward array `X` (per-pull observation convention). -/
def armHistory (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) :
    (t : ℕ) → Ω → (Fin t → Fin K × ℝ)
  | 0, _ => Fin.elim0
  | t + 1, ω =>
    let hist := armHistory π X t ω
    let arm := π.choose t hist
    let cnt := ∑ r : Fin t, if (hist r).1 = arm then 1 else 0
    Fin.snoc (α := fun _ ↦ Fin K × ℝ) hist (arm, X cnt arm ω)

/-- Arm selected by causal policy `π` at round `t` (`0`-indexed). -/
def armSeq (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (ω : Ω) : Fin K :=
  π.choose t (armHistory π X t ω)

/-- Number of times arm `i` has been pulled strictly before round `n` (rounds `0, ..., n - 1`). -/
def pullCount (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ r ∈ Finset.range n, if armSeq π X r ω = i then 1 else 0

/-- Observed reward at round `t` under the per-pull bandit convention. -/
def obsReward (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  X (pullCount π X (armSeq π X t ω) t ω) (armSeq π X t ω) ω

/-- The constant policy `CausalPolicy.const i₀` always selects arm `i₀`. -/
@[simp] theorem armSeq_const (i₀ : Fin K) (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (ω : Ω) :
    armSeq (CausalPolicy.const i₀) X t ω = i₀ := rfl

/-- Under `CausalPolicy.const i₀`, arm `i₀` is pulled `n` times in `n` rounds. -/
@[simp] theorem pullCount_const_self (i₀ : Fin K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) :
    pullCount (CausalPolicy.const i₀) X i₀ n ω = n := by simp [pullCount]

/-- `armHistory` at step `0` is `Fin.elim0`. -/
@[simp] theorem armHistory_zero (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (ω : Ω) :
    armHistory π X 0 ω = Fin.elim0 := rfl

/-- `pullCount` at step `0` is `0`. -/
@[simp] theorem pullCount_zero (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) (ω : Ω) :
    pullCount π X i 0 ω = 0 := by simp [pullCount]

/-- Recurrence relation for `pullCount` from round `n` to `n + 1`. -/
theorem pullCount_add_one (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) (n : ℕ)
    (ω : Ω) :
    pullCount π X i (n + 1) ω = pullCount π X i n ω + if armSeq π X n ω = i then 1 else 0 :=
  Finset.sum_range_succ _ n

/-- Monotonicity of `pullCount` in the round index. -/
theorem pullCount_mono (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) {m n : ℕ}
    (hmn : m ≤ n) (ω : Ω) : pullCount π X i m ω ≤ pullCount π X i n ω :=
  Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

/-- `pullCount` up to round `n` is at most `n`. -/
theorem pullCount_le (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) (n : ℕ) (ω : Ω) :
    pullCount π X i n ω ≤ n := by
  calc pullCount π X i n ω ≤ ∑ _r ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun r _ ↦ by split_ifs <;> decide
    _ = n := by simp

/-- The pull counts across all `K` arms sum to `n`. -/
theorem sum_pullCount_eq (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ i : Fin K, pullCount π X i n ω = n := by unfold pullCount; rw [Finset.sum_comm]; simp

/-- Unfolding lemma for `obsReward`. -/
theorem obsReward_eq (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (ω : Ω) :
    obsReward π X t ω = X (pullCount π X (armSeq π X t ω) t ω) (armSeq π X t ω) ω := rfl

/-- Every coordinate `r : Fin n` of `armHistory π X n ω` equals
`(armSeq π X r ω, obsReward π X r ω)`. -/
theorem armHistory_apply (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) :
    ∀ (n : ℕ) (ω : Ω) (r : Fin n), armHistory π X n ω r = (armSeq π X r.1 ω, obsReward π X r.1 ω)
  | 0, _, r => Fin.elim0 r
  | n + 1, ω, r => by
    refine Fin.lastCases ?_ ?_ r
    · simp only [Fin.val_last]
      change Fin.snoc (α := fun _ ↦ Fin K × ℝ) (armHistory π X n ω) _ (Fin.last n) =
        (armSeq π X n ω, obsReward π X n ω)
      rw [Fin.snoc_last]
      have hcnt : (∑ s : Fin n, if (armHistory π X n ω s).1 =
          π.choose n (armHistory π X n ω) then 1 else 0) =
          pullCount π X (armSeq π X n ω) n ω := by
        unfold pullCount
        rw [← Fin.sum_univ_eq_sum_range (fun s ↦ if armSeq π X s ω = armSeq π X n ω then 1 else 0)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [armHistory_apply π X n ω s]; rfl
      rw [hcnt]; rfl
    · intro r'
      change Fin.snoc (α := fun _ ↦ Fin K × ℝ) (armHistory π X n ω) _ (Fin.castSucc r') =
        (armSeq π X (Fin.castSucc r').1 ω, obsReward π X (Fin.castSucc r').1 ω)
      rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact armHistory_apply π X n ω r'

private lemma pullCount_eq_of_armHistory_eq (π : CausalPolicy K)
    {X Y : ℕ → Fin K → Ω → ℝ} {t : ℕ} {ω : Ω}
    (hhist : armHistory π Y t ω = armHistory π X t ω) (j : Fin K) :
    pullCount π Y j t ω = pullCount π X j t ω := by
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have ha : (armHistory π Y t ω ⟨r, Finset.mem_range.mp hr⟩).1 =
      (armHistory π X t ω ⟨r, Finset.mem_range.mp hr⟩).1 := by rw [hhist]
  rw [armHistory_apply, armHistory_apply] at ha
  dsimp at ha; rw [ha]

private lemma armHistory_comp {Ω' : Type*} (π : CausalPolicy K) (Y : ℕ → Fin K → Ω' → ℝ)
    (φ : Ω → Ω') :
    ∀ (n : ℕ) (ω : Ω), armHistory π (fun s j ω₀ ↦ Y s j (φ ω₀)) n ω = armHistory π Y n (φ ω)
  | 0, _ => rfl
  | n + 1, ω => by
    change Fin.snoc (α := fun _ ↦ Fin K × ℝ) (armHistory π _ n ω) _ =
      Fin.snoc (α := fun _ ↦ Fin K × ℝ) (armHistory π Y n (φ ω)) _
    rw [armHistory_comp π Y φ n ω]

private lemma armSeq_comp {Ω' : Type*} (π : CausalPolicy K) (Y : ℕ → Fin K → Ω' → ℝ)
    (φ : Ω → Ω') (t : ℕ) (ω : Ω) :
    armSeq π (fun s j ω₀ ↦ Y s j (φ ω₀)) t ω = armSeq π Y t (φ ω) := by
  unfold armSeq; rw [armHistory_comp]

private lemma pullCount_comp {Ω' : Type*} (π : CausalPolicy K) (Y : ℕ → Fin K → Ω' → ℝ)
    (φ : Ω → Ω') (i : Fin K) (n : ℕ) (ω : Ω) :
    pullCount π (fun s j ω₀ ↦ Y s j (φ ω₀)) i n ω = pullCount π Y i n (φ ω) := by
  unfold pullCount; simp_rw [armSeq_comp]

private lemma obsReward_comp {Ω' : Type*} (π : CausalPolicy K) (Y : ℕ → Fin K → Ω' → ℝ)
    (φ : Ω → Ω') (t : ℕ) (ω : Ω) :
    obsReward π (fun s j ω₀ ↦ Y s j (φ ω₀)) t ω = obsReward π Y t (φ ω) := by
  unfold obsReward; rw [armSeq_comp, pullCount_comp]

private lemma measurable_indexed_eval [MeasurableSpace Ω] {X : ℕ → Fin K → Ω → ℝ}
    (hX : ∀ s i, Measurable (X s i)) {f : Ω → ℕ} (hf : Measurable f)
    {g : Ω → Fin K} (hg : Measurable g) : Measurable (fun ω ↦ X (f ω) (g ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ X (f ω) (g ω) ω) ⁻¹' s =
      ⋃ (k : ℕ) (i : Fin K), ((f ⁻¹' {k} ∩ g ⁻¹' {i}) ∩ (X k i) ⁻¹' s) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun hω ↦ ⟨f ω, g ω, ⟨rfl, rfl⟩, hω⟩, ?_⟩
    rintro ⟨k, i, ⟨hk, hi⟩, hω⟩; rw [hk, hi]; exact hω
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun i ↦
    ((hf (measurableSet_singleton k)).inter (hg (measurableSet_singleton i))).inter (hX k i hs)

/-- Measurability of the policy history map `armHistory`. -/
theorem measurable_armHistory [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s i, Measurable (X s i)) :
    ∀ t : ℕ, Measurable (armHistory π X t)
  | 0 => measurable_pi_iff.mpr fun r ↦ Fin.elim0 r
  | t + 1 => by
    have ih := measurable_armHistory π hX t
    have harm : Measurable (fun ω ↦ π.choose t (armHistory π X t ω)) :=
      (π.measurable_choose t).comp ih
    have hcnt : Measurable (fun ω ↦ ∑ r : Fin t,
        if (armHistory π X t ω r).1 = π.choose t (armHistory π X t ω) then 1 else 0) :=
      Finset.measurable_sum _ fun r _ ↦ Measurable.ite
        (measurableSet_eq_fun (measurable_fst.comp ((measurable_pi_apply r).comp ih)) harm)
        measurable_const measurable_const
    have hrew := measurable_indexed_eval hX hcnt harm
    refine measurable_pi_iff.mpr (Fin.lastCases ?_ fun r ↦ ?_)
    · change Measurable (fun ω ↦ Fin.snoc (α := fun _ ↦ Fin K × ℝ) (armHistory π X t ω)
          (π.choose t (armHistory π X t ω), _) (Fin.last t))
      simp_rw [Fin.snoc_last]; exact harm.prodMk hrew
    · change Measurable (fun ω ↦ Fin.snoc (α := fun _ ↦ Fin K × ℝ) (armHistory π X t ω) _
          (Fin.castSucc r))
      simp_rw [Fin.snoc_castSucc]; exact (measurable_pi_apply r).comp ih

/-- Measurability of the selected arm `armSeq π X t`. -/
theorem measurable_armSeq [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s i, Measurable (X s i)) (t : ℕ) :
    Measurable (armSeq π X t) := (π.measurable_choose t).comp (measurable_armHistory π hX t)

/-- Measurability of the pull counter `pullCount π X i n`. -/
theorem measurable_pullCount [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s i, Measurable (X s i)) (i : Fin K) (n : ℕ) :
    Measurable (pullCount π X i n) :=
  Finset.measurable_sum _ fun r _ ↦ Measurable.ite
    (measurableSet_eq_fun (measurable_armSeq π hX r) measurable_const)
    measurable_const measurable_const

/-- Measurability of the observed reward `obsReward π X t`. -/
theorem measurable_obsReward [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s i, Measurable (X s i)) (t : ℕ) :
    Measurable (obsReward π X t) := by
  have harm := measurable_armSeq π hX t
  have hcnt : Measurable (fun ω ↦ pullCount π X (armSeq π X t ω) t ω) := by
    have hfun : (fun ω ↦ pullCount π X (armSeq π X t ω) t ω) =
        fun ω ↦ ∑ i : Fin K, if armSeq π X t ω = i then pullCount π X i t ω else 0 := by
      ext ω; simp
    rw [hfun]
    exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite
      (measurableSet_eq_fun harm measurable_const) (measurable_pullCount π hX i t) measurable_const
  exact measurable_indexed_eval hX hcnt harm

/-- Reindexing a sum over rounds `r < n` into a double sum over arms `i : Fin K` and pull
indices `s < pullCount π X i n ω`. -/
theorem sum_pullCount_apply (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (f : ℕ → Fin K → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    ∑ r ∈ Finset.range n, f (pullCount π X (armSeq π X r ω) r ω) (armSeq π X r ω) ω =
      ∑ i : Fin K, ∑ s ∈ Finset.range (pullCount π X i n ω), f s i ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    set a := armSeq π X n ω
    have hsplit : ∀ i : Fin K, (∑ s ∈ Finset.range (pullCount π X i (n + 1) ω), f s i ω) =
        (∑ s ∈ Finset.range (pullCount π X i n ω), f s i ω) +
          if i = a then f (pullCount π X a n ω) a ω else 0 := by
      intro i; rw [pullCount_add_one]
      by_cases hi : i = a
      · subst hi; simp [a, Finset.sum_range_succ]
      · have hne : armSeq π X n ω ≠ i := fun h ↦ hi h.symm
        simp [hi, hne]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Total collected reward over `n` rounds equals the sum over arms of per-arm pulls. -/
theorem sum_obsReward_eq (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ r ∈ Finset.range n, obsReward π X r ω =
      ∑ i : Fin K, ∑ s ∈ Finset.range (pullCount π X i n ω), X s i ω :=
  sum_pullCount_apply π X X n ω

/-- Empirical mean reward of policy `π` over `n` rounds. -/
noncomputable def policyMean (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ r ∈ Finset.range n, obsReward π X r ω) / (n : ℝ)

/-- Empirical variance of rewards collected by policy `π` over `n` rounds. -/
noncomputable def policyVar (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ r ∈ Finset.range n, (obsReward π X r ω - policyMean π X n ω) ^ 2) / (n : ℝ)

/-- Empirical mean-variance objective of policy `π` over `n` rounds. -/
noncomputable def policyMeanVar (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (ρ : ℝ) (n : ℕ)
    (ω : Ω) : ℝ := meanVar ρ (policyMean π X n ω) (policyVar π X n ω)

/-- Learning regret `R_n(π)` over `n` rounds. -/
noncomputable def learningRegret [MeasurableSpace Ω] (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (P : Measure Ω) (ρ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  policyMeanVar π X ρ n ω - optMeanVar X P ρ

/-- `policyMean` agrees with `sampleMean (obsReward π X)`. -/
theorem policyMean_eq_sampleMean (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ)
    (ω : Ω) : policyMean π X n ω = sampleMean (obsReward π X) n ω := rfl

/-- `policyVar` agrees with `sampleVar (obsReward π X)`. -/
theorem policyVar_eq_sampleVar (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) :
    policyVar π X n ω = sampleVar (obsReward π X) n ω := rfl

/-- `policyMeanVar` agrees with `sampleMeanVar (obsReward π X)`. -/
theorem policyMeanVar_eq_sampleMeanVar (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (ρ : ℝ)
    (n : ℕ) (ω : Ω) : policyMeanVar π X ρ n ω = sampleMeanVar (obsReward π X) ρ n ω := rfl

/-- Unfolding lemma for `learningRegret`. -/
theorem learningRegret_def [MeasurableSpace Ω] (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (P : Measure Ω) (ρ : ℝ) (n : ℕ) (ω : Ω) :
    learningRegret π X P ρ n ω = policyMeanVar π X ρ n ω - optMeanVar X P ρ := rfl

/-- `policyMean` written as a double sum over arms and per-arm pull counts. -/
theorem policyMean_eq_sum_arm (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) :
    policyMean π X n ω =
      (∑ i : Fin K, ∑ s ∈ Finset.range (pullCount π X i n ω), X s i ω) / (n : ℝ) := by
  rw [policyMean, sum_obsReward_eq]

/-- `policyVar` written as a double sum over arms and per-arm pull counts. -/
theorem policyVar_eq_sum_arm (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) :
    policyVar π X n ω =
      (∑ i : Fin K, ∑ s ∈ Finset.range (pullCount π X i n ω),
        (X s i ω - policyMean π X n ω) ^ 2) / (n : ℝ) := by
  rw [policyVar]
  exact congrArg (· / (n : ℝ))
    (sum_pullCount_apply π X (fun s i ω₀ ↦ (X s i ω₀ - policyMean π X n ω) ^ 2) n ω)

/-- `policyMean` as a pull-count-weighted average of per-arm sample means. -/
theorem policyMean_eq_sum_sampleMean (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ)
    (ω : Ω) :
    policyMean π X n ω =
      (∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        sampleMean (fun s ↦ X s i) (pullCount π X i n ω) ω) / (n : ℝ) := by
  rw [policyMean_eq_sum_arm]
  refine congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  by_cases hi : pullCount π X i n ω = 0
  · simp [hi]
  · rw [sampleMean_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hi)]

/-- Decomposition of `policyVar` into within-arm sample variances plus between-arm mean
dispersion around `policyMean`. -/
theorem policyVar_eq_sum_sampleVar_add (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (n : ℕ)
    (ω : Ω) :
    policyVar π X n ω =
      (∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        sampleVar (fun s ↦ X s i) (pullCount π X i n ω) ω) / (n : ℝ) +
      (∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        (sampleMean (fun s ↦ X s i) (pullCount π X i n ω) ω -
          policyMean π X n ω) ^ 2) / (n : ℝ) := by
  rw [policyVar_eq_sum_arm, ← add_div]
  refine congrArg (· / (n : ℝ)) ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    sum_sq_sub_const_eq (fun s ↦ X s i) (pullCount π X i n ω) ω (policyMean π X n ω)

/-- Decomposition of `policyVar` with the between-arm dispersion written in pairwise squared
differences. -/
theorem policyVar_eq_sum_sampleVar_add_pairwise (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    policyVar π X n ω =
      (∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        sampleVar (fun s ↦ X s i) (pullCount π X i n ω) ω) / (n : ℝ) +
      (∑ i : Fin K, ∑ h : Fin K, (pullCount π X i n ω : ℝ) * (pullCount π X h n ω : ℝ) *
        (sampleMean (fun s ↦ X s i) (pullCount π X i n ω) ω -
          sampleMean (fun s ↦ X s h) (pullCount π X h n ω) ω) ^ 2) / (2 * (n : ℝ) ^ 2) := by
  by_cases hn : n = 0
  · subst hn; rw [policyVar]; simp [pullCount]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [policyVar_eq_sum_sampleVar_add]
  congr 1
  set T : Fin K → ℝ := fun i ↦ (pullCount π X i n ω : ℝ)
  set m : Fin K → ℝ := fun i ↦ sampleMean (fun s ↦ X s i) (pullCount π X i n ω) ω
  set μ : ℝ := policyMean π X n ω
  have hsumT : ∑ i : Fin K, T i = (n : ℝ) := by dsimp [T]; exact_mod_cast sum_pullCount_eq π X n ω
  have hsumTm : ∑ i : Fin K, T i * m i = (n : ℝ) * μ := by
    dsimp [T, m, μ]; rw [policyMean_eq_sum_sampleMean, mul_div_cancel₀ _ hn_ne]
  have hpair : ∑ i : Fin K, ∑ h : Fin K, T i * T h * (m i - m h) ^ 2 =
      2 * (n : ℝ) * (∑ i : Fin K, T i * m i ^ 2) - 2 * ((n : ℝ) * μ) ^ 2 := by
    have h1 : ∀ i : Fin K, (∑ h : Fin K, T i * T h * (m i - m h) ^ 2) =
        (T i * m i ^ 2) * (n : ℝ) - (2 * (T i * m i)) * ((n : ℝ) * μ) +
          T i * (∑ h : Fin K, T h * m h ^ 2) := by
      intro i
      have hi : ∀ h : Fin K, T i * T h * (m i - m h) ^ 2 =
          (T i * m i ^ 2) * T h - (2 * (T i * m i)) * (T h * m h) + T i * (T h * m h ^ 2) :=
        fun h ↦ by ring
      simp_rw [hi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumT, hsumTm]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsumT, hsumTm]
    ring
  have hdisp : ∑ i : Fin K, T i * (m i - μ) ^ 2 =
      (∑ i : Fin K, T i * m i ^ 2) - (n : ℝ) * μ ^ 2 := by
    have hexp : ∀ i : Fin K, T i * (m i - μ) ^ 2 =
        T i * m i ^ 2 - 2 * μ * (T i * m i) + μ ^ 2 * T i := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumTm, hsumT]
    ring
  rw [hpair, hdisp]; field_simp

/-- Pairwise between-arm dispersion variant restricted to off-diagonal pairs `h ∈ erase univ i`. -/
theorem policyVar_eq_sum_sampleVar_add_pairwise_erase (π : CausalPolicy K)
    (X : ℕ → Fin K → Ω → ℝ) (n : ℕ) (ω : Ω) :
    policyVar π X n ω =
      (∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        sampleVar (fun s ↦ X s i) (pullCount π X i n ω) ω) / (n : ℝ) +
      (∑ i : Fin K, ∑ h ∈ Finset.univ.erase i,
        (pullCount π X i n ω : ℝ) * (pullCount π X h n ω : ℝ) *
        (sampleMean (fun s ↦ X s i) (pullCount π X i n ω) ω -
          sampleMean (fun s ↦ X s h) (pullCount π X h n ω) ω) ^ 2) / (2 * (n : ℝ) ^ 2) := by
  rw [policyVar_eq_sum_sampleVar_add_pairwise]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp

/-- Measurability of `policyMean`. -/
theorem measurable_policyMean [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s i, Measurable (X s i)) (n : ℕ) :
    Measurable (policyMean π X n) := measurable_sampleMean (measurable_obsReward π hX) n

/-- Measurability of `policyVar`. -/
theorem measurable_policyVar [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s i, Measurable (X s i)) (n : ℕ) :
    Measurable (policyVar π X n) := measurable_sampleVar (measurable_obsReward π hX) n

/-- Measurability of `policyMeanVar`. -/
theorem measurable_policyMeanVar [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s i, Measurable (X s i)) (ρ : ℝ) (n : ℕ) :
    Measurable (policyMeanVar π X ρ n) := measurable_sampleMeanVar (measurable_obsReward π hX) ρ n

/-- Measurability of `learningRegret`. -/
theorem measurable_learningRegret [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s i, Measurable (X s i)) (P : Measure Ω) (ρ : ℝ) (n : ℕ) :
    Measurable (learningRegret π X P ρ n) :=
  (measurable_policyMeanVar π hX ρ n).sub measurable_const

private lemma obsReward_eq_sum_indicator (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) :
    obsReward π X t = fun ω ↦ ∑ s ∈ Finset.range (t + 1), ∑ i : Fin K,
      Set.indicator {ω' | pullCount π X i t ω' = s ∧ armSeq π X t ω' = i} (X s i) ω := by
  ext ω
  have hlt : pullCount π X (armSeq π X t ω) t ω ∈ Finset.range (t + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le π X _ t ω))
  symm
  refine Finset.sum_eq_single_of_mem _ hlt
      (fun s _ hs ↦ Finset.sum_eq_zero fun i _ ↦ ?_) |>.trans ?_
  · rw [Set.indicator_of_notMem]
    rintro ⟨h1, h2⟩; exact hs (h1.symm.trans (congrArg (fun j ↦ pullCount π X j t ω) h2.symm))
  · refine Finset.sum_eq_single_of_mem (armSeq π X t ω) (Finset.mem_univ _) (fun i _ hi ↦ ?_)
      |>.trans ?_
    · rw [Set.indicator_of_notMem]; rintro ⟨_, h2⟩; exact hi h2.symm
    · rw [Set.indicator_of_mem (by simp), obsReward_eq]

private lemma measurableSet_pull_arm [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} (hX : ∀ s j, Measurable (X s j)) (i : Fin K) (s t : ℕ) :
    MeasurableSet {ω' | pullCount π X i t ω' = s ∧ armSeq π X t ω' = i} :=
  (measurable_pullCount π hX i t (measurableSet_singleton s)).inter
    (measurable_armSeq π hX t (measurableSet_singleton i))

/-- Each observed reward `obsReward π X t` belongs to `L^2`. -/
theorem memLp_obsReward [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hX : ∀ s i, Measurable (X s i))
    (hL2 : ∀ s i, MemLp (X s i) 2 P) (t : ℕ) : MemLp (obsReward π X t) 2 P := by
  rw [obsReward_eq_sum_indicator]
  exact memLp_finsetSum _ fun s _ ↦ memLp_finsetSum _ fun i _ ↦
    (hL2 s i).indicator (measurableSet_pull_arm π hX i s t).nullMeasurableSet

/-- Each observed reward `obsReward π X t` is integrable. -/
theorem integrable_obsReward [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hX : ∀ s i, Measurable (X s i))
    (hInt : ∀ s i, Integrable (X s i) P) (t : ℕ) : Integrable (obsReward π X t) P := by
  rw [obsReward_eq_sum_indicator]
  exact integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun i _ ↦
    (hInt s i).indicator (measurableSet_pull_arm π hX i s t)

/-- `policyMean π X n` belongs to `L^2`. -/
theorem memLp_policyMean [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hX : ∀ s i, Measurable (X s i))
    (hL2 : ∀ s i, MemLp (X s i) 2 P) (n : ℕ) : MemLp (policyMean π X n) 2 P := by
  unfold policyMean; simp_rw [div_eq_inv_mul]
  exact (memLp_finsetSum _ fun r _ ↦ memLp_obsReward π hX hL2 r).const_mul _

/-- `policyVar π X n` is integrable. -/
theorem integrable_policyVar [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hX : ∀ s i, Measurable (X s i))
    (hL2 : ∀ s i, MemLp (X s i) 2 P) (n : ℕ) : Integrable (policyVar π X n) P := by
  unfold policyVar
  refine Integrable.div_const (integrable_finsetSum _ fun r _ ↦ ?_) _
  exact ((memLp_obsReward π hX hL2 r).sub (memLp_policyMean π hX hL2 n)).integrable_sq

/-- `policyMeanVar π X ρ n` is integrable on a finite measure space. -/
theorem integrable_policyMeanVar [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ s i, Measurable (X s i)) (hL2 : ∀ s i, MemLp (X s i) 2 P) (ρ : ℝ) (n : ℕ) :
    Integrable (policyMeanVar π X ρ n) P := by
  unfold policyMeanVar meanVar
  exact ((integrable_policyVar π hX hL2 n).const_mul _).sub
    (((memLp_policyMean π hX hL2 n).integrable one_le_two).const_mul _)

/-- `learningRegret` is integrable under `L^2` reward assumptions on a finite measure space. -/
theorem learningRegret_integrable_of_memLp [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ s i, Measurable (X s i)) (hL2 : ∀ s i, MemLp (X s i) 2 P) (ρ : ℝ) (n : ℕ) :
    Integrable (learningRegret π X P ρ n) P :=
  (integrable_policyMeanVar π hX hL2 ρ n).sub (integrable_const _)

/-- `learningRegret` is integrable for i.i.d. bandit rewards with `L^2` arm distributions. -/
theorem learningRegret_integrable [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) (ρ : ℝ) (n : ℕ) :
    Integrable (learningRegret π X P ρ n) P :=
  have := hIID.isProbabilityMeasure
  learningRegret_integrable_of_memLp π hIID.1 (fun s i ↦ hIID.memLp_arm (hL2 i) s) ρ n

/-- `learningRegret` is integrable for i.i.d. sub-Gaussian bandit rewards. -/
theorem learningRegret_integrable_of_subGaussian [MeasurableSpace Ω] (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    {θ : ℝ} (hsg : ∀ i, IsSubGaussianWith (X 0 i) θ P) (ρ : ℝ) (n : ℕ) :
    Integrable (learningRegret π X P ρ n) P :=
  have := hIID.isProbabilityMeasure
  learningRegret_integrable π hIID (fun i ↦ (hsg i).memLp_two) ρ n

end CausalPolicy

section MartingaleOrthogonality

variable {K : ℕ} {Ω : Type*}

private def X_trunc (i : Fin K) (m : ℕ) (X : ℕ → Fin K → Ω → ℝ) : ℕ → Fin K → Ω → ℝ :=
  fun s j ω ↦ if j = i ∧ m ≤ s then 0 else X s j ω

private lemma armHistory_eq_of_agree_lt (π : CausalPolicy K)
    {X Y : ℕ → Fin K → Ω → ℝ} (i : Fin K) (m : ℕ) (ω : Ω)
    (hag : ∀ s j, ¬ (j = i ∧ m ≤ s) → Y s j ω = X s j ω) :
    ∀ n : ℕ, pullCount π Y i n ω ≤ m → armHistory π Y n ω = armHistory π X n ω
  | 0, _ => rfl
  | t + 1, h_le => by
    have ih := armHistory_eq_of_agree_lt π i m ω hag t
      ((pullCount_mono π Y i (Nat.le_succ t) ω).trans h_le)
    set hist := armHistory π Y t ω
    set arm := π.choose t hist
    set cnt := ∑ r : Fin t, if (hist r).1 = arm then 1 else 0
    have harm_eq : armSeq π Y t ω = arm := rfl
    have hnot : ¬ (arm = i ∧ m ≤ cnt) := by
      rintro ⟨rfl, hmc⟩
      have hcnt : cnt = pullCount π Y arm t ω := by
        unfold pullCount
        rw [← Fin.sum_univ_eq_sum_range (fun s ↦ if armSeq π Y s ω = arm then 1 else 0)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp [hist]; simp only [armHistory_apply π Y t ω s]
      have hinc : pullCount π Y arm (t + 1) ω = pullCount π Y arm t ω + 1 := by
        rw [pullCount_add_one, ite_eq_left harm_eq]
      omega
    change Fin.snoc (α := fun _ ↦ Fin K × ℝ) hist (arm, Y cnt arm ω) =
      Fin.snoc (α := fun _ ↦ Fin K × ℝ) (armHistory π X t ω) _
    rw [← ih, hag cnt arm hnot]

private lemma X_trunc_agree (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) (m : ℕ) (ω : Ω) :
    ∀ s j, ¬ (j = i ∧ m ≤ s) → X_trunc i m X s j ω = X s j ω := by
  intro s j h
  by_cases hc : j = i ∧ m ≤ s
  · exact absurd hc h
  · simp [X_trunc, hc]

private lemma pullCount_eq_trunc_iff (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (i : Fin K) (m t : ℕ) (ω : Ω) :
    pullCount π X i t ω = m ↔ pullCount π (X_trunc i m X) i t ω = m := by
  constructor
  · intro hm
    have hh := armHistory_eq_of_agree_lt π i m ω
      (fun s j h ↦ (X_trunc_agree X i m ω s j h).symm) t hm.le
    rw [← pullCount_eq_of_armHistory_eq π hh i, hm]
  · intro hm
    have hh := armHistory_eq_of_agree_lt π i m ω (X_trunc_agree X i m ω) t hm.le
    rw [← pullCount_eq_of_armHistory_eq π hh i, hm]

private lemma trunc_agrees_on_event (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (i : Fin K) (m t : ℕ) {ω : Ω} (hm : pullCount π X i t ω = m) :
    armSeq π (X_trunc i m X) t ω = armSeq π X t ω ∧
      (∀ s ≤ t, armSeq π (X_trunc i m X) s ω = armSeq π X s ω) ∧
      (∀ s < t, obsReward π (X_trunc i m X) s ω = obsReward π X s ω) := by
  have hh := (armHistory_eq_of_agree_lt π i m ω
    (fun s j h ↦ (X_trunc_agree X i m ω s j h).symm) t hm.le).symm
  refine ⟨by unfold armSeq; rw [hh], fun s hs ↦ ?_, fun s hlt ↦ ?_⟩
  · rcases hs.eq_or_lt with rfl | hlt
    · unfold armSeq; rw [hh]
    · simpa [armHistory_apply] using congrArg (fun f ↦ (f ⟨s, hlt⟩).1) hh
  · simpa [armHistory_apply] using congrArg (fun f ↦ (f ⟨s, hlt⟩).2) hh

private lemma trunc_event_mem_iff (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (i : Fin K) (m t : ℕ) (ω : Ω) :
    (armSeq π X t ω = i ∧ pullCount π X i t ω = m) ↔
      (armSeq π (X_trunc i m X) t ω = i ∧ pullCount π (X_trunc i m X) i t ω = m) := by
  constructor
  · rintro ⟨ha, hm⟩
    exact ⟨(trunc_agrees_on_event π X i m t hm).1.trans ha,
      (pullCount_eq_trunc_iff π X i m t ω).mp hm⟩
  · rintro ⟨ha, hm⟩
    have hm' := (pullCount_eq_trunc_iff π X i m t ω).mpr hm
    exact ⟨(trunc_agrees_on_event π X i m t hm').1.symm.trans ha, hm'⟩

private def truncIdx (i : Fin K) (m : ℕ) : Set (ℕ × Fin K) :=
  {p : ℕ × Fin K | ¬ (p.2 = i ∧ m ≤ p.1)}

private noncomputable def extendTrunc (i : Fin K) (m : ℕ) (g : truncIdx i m → ℝ) :
    ℕ → Fin K → ℝ := by
  classical
  exact fun s j ↦ if h : ¬ (j = i ∧ m ≤ s) then g ⟨(s, j), h⟩ else 0

private lemma measurable_extendTrunc (i : Fin K) (m : ℕ) (s : ℕ) (j : Fin K) :
    Measurable (fun g : truncIdx i m → ℝ ↦ extendTrunc i m g s j) := by
  by_cases h : ¬ (j = i ∧ m ≤ s)
  · have hfn : (fun g : truncIdx i m → ℝ ↦ extendTrunc i m g s j) =
        fun g ↦ g (⟨(s, j), h⟩ : truncIdx i m) := by ext g; simp [extendTrunc, h]
    rw [hfn]; exact measurable_pi_apply (⟨(s, j), h⟩ : truncIdx i m)
  · have hfn : (fun g : truncIdx i m → ℝ ↦ extendTrunc i m g s j) = fun _ ↦ 0 := by
      ext g; simp [extendTrunc, h]
    rw [hfn]; exact measurable_const

private lemma X_trunc_eq_extendTrunc (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) (m : ℕ) :
    X_trunc i m X = fun s j ω ↦ extendTrunc i m (fun p : truncIdx i m ↦ X p.1.1 p.1.2 ω) s j := by
  ext s j ω; simp only [X_trunc, extendTrunc]; split_ifs <;> simp_all

private lemma armSeq_extendTrunc (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (i : Fin K) (m t : ℕ) (ω : Ω) :
    armSeq π (fun s j (g : truncIdx i m → ℝ) ↦ extendTrunc i m g s j) t
      (fun p ↦ X p.1.1 p.1.2 ω) = armSeq π (X_trunc i m X) t ω := by
  rw [X_trunc_eq_extendTrunc]
  exact (armSeq_comp π (fun s j (g : truncIdx i m → ℝ) ↦ extendTrunc i m g s j)
    (fun ω' (p : truncIdx i m) ↦ X p.1.1 p.1.2 ω') t ω).symm

private lemma pullCount_extendTrunc (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (i j : Fin K) (m t : ℕ) (ω : Ω) :
    pullCount π (fun s k (g : truncIdx i m → ℝ) ↦ extendTrunc i m g s k) j t
      (fun p ↦ X p.1.1 p.1.2 ω) = pullCount π (X_trunc i m X) j t ω := by
  rw [X_trunc_eq_extendTrunc]
  exact (pullCount_comp π (fun s k (g : truncIdx i m → ℝ) ↦ extendTrunc i m g s k)
    (fun ω' (p : truncIdx i m) ↦ X p.1.1 p.1.2 ω') j t ω).symm

private lemma obsReward_extendTrunc (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ)
    (i : Fin K) (m t : ℕ) (ω : Ω) :
    obsReward π (fun s j (g : truncIdx i m → ℝ) ↦ extendTrunc i m g s j) t
      (fun p ↦ X p.1.1 p.1.2 ω) = obsReward π (X_trunc i m X) t ω := by
  rw [X_trunc_eq_extendTrunc]
  exact (obsReward_comp π (fun s j (g : truncIdx i m → ℝ) ↦ extendTrunc i m g s j)
    (fun ω' (p : truncIdx i m) ↦ X p.1.1 p.1.2 ω') t ω).symm

variable [MeasurableSpace Ω]

private lemma indepFun_X_trunc_coord {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P) (i : Fin K) (m : ℕ) :
    IndepFun (X m i) (fun ω (p : truncIdx i m) ↦ X p.1.1 p.1.2 ω) P := by
  have hProd := iIndepFun_prod_of_isIIDBanditRewards_isIndependentArms hIID hIndep
  have hdisj : Disjoint ({(m, i)} : Set (ℕ × Fin K)) (truncIdx i m) := by
    rw [Set.disjoint_left]; rintro ⟨s, j⟩ hp hT
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hp; exact hT ⟨hp.2, hp.1.symm.le⟩
  exact (hProd.indepFun_set {(m, i)} (truncIdx i m) hdisj fun p ↦ hIID.1 p.1 p.2).comp
    (measurable_pi_apply ⟨(m, i), rfl⟩) measurable_id

private lemma integral_decompose_arm_pull (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hX : ∀ s j, Measurable (X s j))
    (t : ℕ) {F : Ω → ℝ} (hF : Integrable F P) :
    ∫ ω, F ω ∂P = ∑ i : Fin K, ∑ m ∈ Finset.range (t + 1),
      ∫ ω, (if armSeq π X t ω = i ∧ pullCount π X i t ω = m then F ω else 0) ∂P := by
  have hpoint : ∀ ω, F ω = ∑ i : Fin K, ∑ m ∈ Finset.range (t + 1),
      (if armSeq π X t ω = i ∧ pullCount π X i t ω = m then F ω else 0) := by
    intro ω
    have hlt : pullCount π X (armSeq π X t ω) t ω ∈ Finset.range (t + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (pullCount_le π X _ t ω))
    symm
    refine Finset.sum_eq_single_of_mem (armSeq π X t ω) (Finset.mem_univ _)
      (fun i _ hi ↦ Finset.sum_eq_zero fun m _ ↦ ?_) |>.trans ?_
    · split_ifs with h
      · exact absurd h.1.symm hi
      · rfl
    · refine Finset.sum_eq_single_of_mem (pullCount π X (armSeq π X t ω) t ω) hlt
        (fun m _ hm ↦ ?_) |>.trans ?_
      · split_ifs with h
        · exact absurd h.2.symm hm
        · rfl
      · simp
  have hint_term : ∀ i : Fin K, ∀ m ∈ Finset.range (t + 1),
      Integrable (fun ω ↦ if armSeq π X t ω = i ∧ pullCount π X i t ω = m then F ω else 0) P := by
    intro i m _
    have hm : MeasurableSet {ω | armSeq π X t ω = i ∧ pullCount π X i t ω = m} :=
      (measurable_armSeq π hX t (measurableSet_singleton i)).inter
        (measurable_pullCount π hX i t (measurableSet_singleton m))
    convert hF.indicator hm using 1; ext ω; simp [Set.indicator_apply]
  conv_lhs => arg 2; ext ω; rw [hpoint ω]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ (hint_term i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (hint_term i)

private lemma integral_armMean_armSeq_mul_sub_zero (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hInt : ∀ i, Integrable (X 0 i) P) (t : ℕ) {F : Ω → ℝ} (hF : Integrable F P)
    (h_factor : ∀ (i : Fin K) (m : ℕ), ∃ (f : (truncIdx i m → ℝ) → ℝ), Measurable f ∧
      ∀ ω, (if armSeq π X t ω = i ∧ pullCount π X i t ω = m then F ω else 0) =
        f (fun p : truncIdx i m ↦ X p.1.1 p.1.2 ω) * (X m i ω - armMean X P i)) :
    ∫ ω, F ω ∂P = 0 := by
  have := hIID.isProbabilityMeasure
  rw [integral_decompose_arm_pull π hIID.1 t hF]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
  obtain ⟨f, hf_meas, h_eq⟩ := h_factor i m
  simp_rw [h_eq]
  let g : Ω → (truncIdx i m → ℝ) := fun ω p ↦ X p.1.1 p.1.2 ω
  have hg_meas : Measurable g := measurable_pi_iff.mpr fun p ↦ hIID.1 p.1.1 p.1.2
  have hind : IndepFun (fun ω ↦ f (g ω)) (fun ω ↦ X m i ω - armMean X P i) P :=
    (indepFun_X_trunc_coord hIID hIndep i m).symm.comp hf_meas (measurable_id.sub measurable_const)
  rw [hind.integral_fun_mul_eq_mul_integral (hf_meas.comp hg_meas).aestronglyMeasurable
    ((hIID.1 m i).sub measurable_const).aestronglyMeasurable]
  have hInt_mi : Integrable (X m i) P := (hIID.identDistrib_arm m i).symm.integrable_iff.mp (hInt i)
  have hz : ∫ ω, (X m i ω - armMean X P i) ∂P = 0 := by
    rw [integral_sub hInt_mi (integrable_const _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, hIID.integral_arm_eq m i, armMean_def, sub_self]
  rw [hz, mul_zero]

private lemma integrable_armMean_armSeq (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hX : ∀ s i, Measurable (X s i))
    [IsFiniteMeasure P] (t : ℕ) : Integrable (fun ω ↦ armMean X P (armSeq π X t ω)) P :=
  Integrable.of_bound
    (((measurable_of_countable (armMean X P)).comp
      (measurable_armSeq π hX t)).aestronglyMeasurable)
    (∑ i : Fin K, |armMean X P i|)
    (Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using Finset.single_le_sum (fun i _ ↦ abs_nonneg (armMean X P i))
        (Finset.mem_univ (armSeq π X t ω)))

private lemma memLp_obsReward_sub_armMean (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) (t : ℕ) :
    MemLp (fun ω ↦ obsReward π X t ω - armMean X P (armSeq π X t ω)) 2 P := by
  have := hIID.isProbabilityMeasure
  have hobs := memLp_obsReward π hIID.1 (fun s i ↦ hIID.memLp_arm (hL2 i) s) t
  have hmean : MemLp (fun ω ↦ armMean X P (armSeq π X t ω)) 2 P :=
    MemLp.of_bound (((measurable_of_countable (armMean X P)).comp
        (measurable_armSeq π hIID.1 t)).aestronglyMeasurable)
      (∑ i : Fin K, |armMean X P i|)
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using Finset.single_le_sum (fun i _ ↦ abs_nonneg (armMean X P i))
          (Finset.mem_univ (armSeq π X t ω)))
  exact hobs.sub hmean

/-- Martingale difference property: for an i.i.d. bandit with independent arms and integrable
rewards, the centered observed reward at any round `t` has expectation zero. -/
theorem integral_obsReward_sub_armMean_eq_zero (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hInt : ∀ i, Integrable (X 0 i) P) (t : ℕ) :
    ∫ ω, (obsReward π X t ω - armMean X P (armSeq π X t ω)) ∂P = 0 := by
  have := hIID.isProbabilityMeasure
  have hF : Integrable (fun ω ↦ obsReward π X t ω - armMean X P (armSeq π X t ω)) P :=
    (integrable_obsReward π hIID.1 (fun s i ↦ (hIID.identDistrib_arm s i).symm.integrable_iff.mp
      (hInt i)) t).sub (integrable_armMean_armSeq π hIID.1 t)
  refine integral_armMean_armSeq_mul_sub_zero π hIID hIndep hInt t hF fun i m ↦ ?_
  let Y : ℕ → Fin K → (truncIdx i m → ℝ) → ℝ := fun s j g ↦ extendTrunc i m g s j
  have hY : ∀ s j, Measurable (Y s j) := measurable_extendTrunc i m
  let f : (truncIdx i m → ℝ) → ℝ :=
    fun g ↦ if armSeq π Y t g = i ∧ pullCount π Y i t g = m then 1 else 0
  have hf : Measurable f :=
    Measurable.ite ((measurable_armSeq π hY t (measurableSet_singleton i)).inter
      (measurable_pullCount π hY i t (measurableSet_singleton m))) measurable_const measurable_const
  refine ⟨f, hf, fun ω ↦ ?_⟩
  have hf_eq : f (fun p : truncIdx i m ↦ X p.1.1 p.1.2 ω) =
      if armSeq π X t ω = i ∧ pullCount π X i t ω = m then 1 else 0 := by
    dsimp [f, Y]; rw [armSeq_extendTrunc, pullCount_extendTrunc]
    exact if_congr (trunc_event_mem_iff π X i m t ω).symm rfl rfl
  rw [hf_eq]
  split_ifs with h
  · rw [obsReward_eq π X t ω, h.1, h.2, one_mul]
  · rw [zero_mul]

/-- Martingale orthogonality across distinct rounds `s < t`: centered observed rewards at
rounds `s` and `t` are uncorrelated. -/
theorem integral_obsReward_sub_mul_obsReward_sub_eq_zero (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) {s t : ℕ} (hst : s < t) :
    ∫ ω, (obsReward π X s ω - armMean X P (armSeq π X s ω)) *
      (obsReward π X t ω - armMean X P (armSeq π X t ω)) ∂P = 0 := by
  have := hIID.isProbabilityMeasure
  have hF : Integrable (fun ω ↦ (obsReward π X s ω - armMean X P (armSeq π X s ω)) *
      (obsReward π X t ω - armMean X P (armSeq π X t ω))) P :=
    (memLp_obsReward_sub_armMean π hIID hL2 s).integrable_mul
      (memLp_obsReward_sub_armMean π hIID hL2 t)
  refine integral_armMean_armSeq_mul_sub_zero π hIID hIndep
    (fun i ↦ (hL2 i).integrable one_le_two) t hF fun i m ↦ ?_
  let Y : ℕ → Fin K → (truncIdx i m → ℝ) → ℝ := fun r j g ↦ extendTrunc i m g r j
  have hY : ∀ r j, Measurable (Y r j) := measurable_extendTrunc i m
  let f : (truncIdx i m → ℝ) → ℝ := fun g ↦
    if armSeq π Y t g = i ∧ pullCount π Y i t g = m then
      obsReward π Y s g - armMean X P (armSeq π Y s g) else 0
  have hf : Measurable f :=
    Measurable.ite ((measurable_armSeq π hY t (measurableSet_singleton i)).inter
      (measurable_pullCount π hY i t (measurableSet_singleton m)))
      ((measurable_obsReward π hY s).sub
        ((measurable_of_countable (armMean X P)).comp (measurable_armSeq π hY s)))
      measurable_const
  refine ⟨f, hf, fun ω ↦ ?_⟩
  have hf_eq : f (fun p : truncIdx i m ↦ X p.1.1 p.1.2 ω) =
      if armSeq π X t ω = i ∧ pullCount π X i t ω = m then
        obsReward π (X_trunc i m X) s ω - armMean X P (armSeq π (X_trunc i m X) s ω) else 0 := by
    dsimp [f, Y]
    rw [armSeq_extendTrunc, pullCount_extendTrunc, obsReward_extendTrunc, armSeq_extendTrunc]
    exact if_congr (trunc_event_mem_iff π X i m t ω).symm rfl rfl
  rw [hf_eq]
  split_ifs with h
  · have hag := trunc_agrees_on_event π X i m t h.2
    rw [hag.2.1 s hst.le, hag.2.2 s hst, obsReward_eq π X t ω, h.1, h.2]
  · rw [zero_mul]

/-- Orthogonality between past or current arm means `armMean (armSeq s)` (`s ≤ t`) and the
centered observed reward at round `t`. -/
theorem integral_armMean_mul_obsReward_sub_eq_zero (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hInt : ∀ i, Integrable (X 0 i) P) {s t : ℕ} (hst : s ≤ t) :
    ∫ ω, armMean X P (armSeq π X s ω) *
      (obsReward π X t ω - armMean X P (armSeq π X t ω)) ∂P = 0 := by
  have := hIID.isProbabilityMeasure
  have hobs_int : Integrable (fun ω ↦ obsReward π X t ω - armMean X P (armSeq π X t ω)) P :=
    (integrable_obsReward π hIID.1 (fun r i ↦ (hIID.identDistrib_arm r i).symm.integrable_iff.mp
      (hInt i)) t).sub (integrable_armMean_armSeq π hIID.1 t)
  have hF : Integrable (fun ω ↦ armMean X P (armSeq π X s ω) *
      (obsReward π X t ω - armMean X P (armSeq π X t ω))) P := by
    refine hobs_int.bdd_mul (c := ∑ i : Fin K, |armMean X P i|)
      (((measurable_of_countable (armMean X P)).comp
        (measurable_armSeq π hIID.1 s)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using Finset.single_le_sum (fun i _ ↦ abs_nonneg (armMean X P i))
      (Finset.mem_univ (armSeq π X s ω))
  refine integral_armMean_armSeq_mul_sub_zero π hIID hIndep hInt t hF fun i m ↦ ?_
  let Y : ℕ → Fin K → (truncIdx i m → ℝ) → ℝ := fun r j g ↦ extendTrunc i m g r j
  have hY : ∀ r j, Measurable (Y r j) := measurable_extendTrunc i m
  let f : (truncIdx i m → ℝ) → ℝ := fun g ↦
    if armSeq π Y t g = i ∧ pullCount π Y i t g = m then armMean X P (armSeq π Y s g) else 0
  have hf : Measurable f :=
    Measurable.ite ((measurable_armSeq π hY t (measurableSet_singleton i)).inter
      (measurable_pullCount π hY i t (measurableSet_singleton m)))
      ((measurable_of_countable (armMean X P)).comp (measurable_armSeq π hY s)) measurable_const
  refine ⟨f, hf, fun ω ↦ ?_⟩
  have hf_eq : f (fun p : truncIdx i m ↦ X p.1.1 p.1.2 ω) =
      if armSeq π X t ω = i ∧ pullCount π X i t ω = m then
        armMean X P (armSeq π (X_trunc i m X) s ω) else 0 := by
    dsimp [f, Y]; rw [armSeq_extendTrunc, pullCount_extendTrunc, armSeq_extendTrunc]
    exact if_congr (trunc_event_mem_iff π X i m t ω).symm rfl rfl
  rw [hf_eq]
  split_ifs with h
  · have hag := trunc_agrees_on_event π X i m t h.2
    rw [hag.2.1 s hst, obsReward_eq π X t ω, h.1, h.2]
  · rw [zero_mul]

/-- Second moment of the centered observed reward at round `t` equals the pull-probability
weighted sum of true arm variances. -/
theorem integral_obsReward_sub_sq_eq (π : CausalPolicy K)
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) (t : ℕ) :
    ∫ ω, (obsReward π X t ω - armMean X P (armSeq π X t ω)) ^ 2 ∂P =
      ∑ i : Fin K, P.real {ω | armSeq π X t ω = i} * armVar X P i := by
  have := hIID.isProbabilityMeasure
  have hF : Integrable (fun ω ↦ (obsReward π X t ω - armMean X P (armSeq π X t ω)) ^ 2) P :=
    (memLp_obsReward_sub_armMean π hIID hL2 t).integrable_sq
  rw [integral_decompose_arm_pull π hIID.1 t hF]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ m ∈ Finset.range (t + 1),
      ∫ ω, (if armSeq π X t ω = i ∧ pullCount π X i t ω = m then
          (obsReward π X t ω - armMean X P (armSeq π X t ω)) ^ 2 else 0) ∂P =
        P.real {ω | armSeq π X t ω = i ∧ pullCount π X i t ω = m} * armVar X P i := by
    intro m _
    let Y : ℕ → Fin K → (truncIdx i m → ℝ) → ℝ := fun r j g ↦ extendTrunc i m g r j
    have hY : ∀ r j, Measurable (Y r j) := measurable_extendTrunc i m
    let f : (truncIdx i m → ℝ) → ℝ :=
      fun g ↦ if armSeq π Y t g = i ∧ pullCount π Y i t g = m then 1 else 0
    have hf : Measurable f :=
      Measurable.ite ((measurable_armSeq π hY t (measurableSet_singleton i)).inter
        (measurable_pullCount π hY i t (measurableSet_singleton m)))
        measurable_const measurable_const
    let g : Ω → (truncIdx i m → ℝ) := fun ω p ↦ X p.1.1 p.1.2 ω
    have hg_meas : Measurable g := measurable_pi_iff.mpr fun p ↦ hIID.1 p.1.1 p.1.2
    have hf_eq : ∀ ω, f (g ω) =
        if armSeq π X t ω = i ∧ pullCount π X i t ω = m then 1 else 0 := by
      intro ω; dsimp [f, g, Y]; rw [armSeq_extendTrunc, pullCount_extendTrunc]
      exact if_congr (trunc_event_mem_iff π X i m t ω).symm rfl rfl
    have h_eq : ∀ ω, (if armSeq π X t ω = i ∧ pullCount π X i t ω = m then
          (obsReward π X t ω - armMean X P (armSeq π X t ω)) ^ 2 else 0) =
        f (g ω) * (X m i ω - armMean X P i) ^ 2 := by
      intro ω; rw [hf_eq]
      split_ifs with h
      · rw [obsReward_eq π X t ω, h.1, h.2, one_mul]
      · rw [zero_mul]
    simp_rw [h_eq]
    have hind : IndepFun (fun ω ↦ f (g ω)) (fun ω ↦ (X m i ω - armMean X P i) ^ 2) P :=
      (indepFun_X_trunc_coord hIID hIndep i m).symm.comp hf
        ((measurable_id.sub measurable_const).pow_const 2)
    rw [hind.integral_fun_mul_eq_mul_integral (hf.comp hg_meas).aestronglyMeasurable
      (((hIID.1 m i).sub measurable_const).pow_const 2).aestronglyMeasurable]
    have h_ind_eq : (fun ω ↦ f (g ω)) =
        Set.indicator {ω | armSeq π X t ω = i ∧ pullCount π X i t ω = m} 1 := by
      ext ω; simp [hf_eq, Set.indicator_apply]
    have hm_set : MeasurableSet {ω | armSeq π X t ω = i ∧ pullCount π X i t ω = m} :=
      (measurable_armSeq π hIID.1 t (measurableSet_singleton i)).inter
        (measurable_pullCount π hIID.1 i t (measurableSet_singleton m))
    have hfirst : ∫ ω, f (g ω) ∂P = P.real {ω | armSeq π X t ω = i ∧ pullCount π X i t ω = m} := by
      rw [h_ind_eq, integral_indicator_one hm_set]
    have hsecond : ∫ ω, (X m i ω - armMean X P i) ^ 2 ∂P = armVar X P i := by
      rw [armMean_def, ← hIID.integral_arm_eq m i, ← ProbabilityTheory.variance_eq_integral
        (hIID.1 m i).aemeasurable, hIID.variance_arm_eq m i, armVar_def]
    rw [hfirst, hsecond]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  have hpart : {ω | armSeq π X t ω = i} =
      ⋃ m ∈ Finset.range (t + 1), {ω | armSeq π X t ω = i ∧ pullCount π X i t ω = m} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ha ↦ ⟨pullCount π X i t ω, Nat.lt_succ_of_le (pullCount_le π X i t ω), ha, rfl⟩,
      fun ⟨_, _, ha, _⟩ ↦ ha⟩
  rw [hpart]
  refine (measureReal_biUnion_finset ?_ fun m _ ↦ ?_).symm
  · intro m₁ _ m₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
  · exact (measurable_armSeq π hIID.1 t (measurableSet_singleton i)).inter
      (measurable_pullCount π hIID.1 i t (measurableSet_singleton m))

end MartingaleOrthogonality

end Papers.arxiv_2212_09192
