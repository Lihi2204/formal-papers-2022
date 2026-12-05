module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gael Carranza, Sanath Kumar
   Krishnamurthy, Susan Athey, "Flexible and Efficient Contextual Bandits with Heterogeneous
   Treatment Effect Oracles", arXiv:2203.16668 (v1), https://arxiv.org/abs/2203.16668. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16668.RLossProperties
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.Disintegration.Integral

/-!
# Unknown Propensities: Approximate $R$-Loss Perturbation, Overlap, and Self-Bounding Rates

Formalizes Appendix C (`UNKNOWN PROPENSITIES`) of Carranza, Krishnamurthy, and Athey
(`arXiv:2203.16668v1`): approximate $R$-loss risk/excess risk under estimated propensities
$\hat{p}$, exact risk decomposition, Cauchy-Schwarz perturbation bounds, minimum-overlap error
control via propensity-aligned true models, nuisance moment domination, self-bounding excess risk
inequalities (Cases 1 & 2), cube-root overlap scaling $\eta = \Theta(\theta_n^{1/3})$, and source
errata counterexamples under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_16668.approxRLossRisk`, `Papers.arxiv_2203_16668.approxRLossMinRisk`,
  `Papers.arxiv_2203_16668.approxRLossExcessRisk`, `Papers.arxiv_2203_16668.kernelDiffInner`,
  `Papers.arxiv_2203_16668.kernelDiffSqNorm`, `Papers.arxiv_2203_16668.modelSqNorm`
- `Papers.arxiv_2203_16668.approxRLossRisk_eq_rLossRisk_add`,
  `Papers.arxiv_2203_16668.approxRLossRisk_sub_eq_excessRisk_add`
- `Papers.arxiv_2203_16668.propensityPerturbSharp`,
  `Papers.arxiv_2203_16668.propensityPerturbBound`,
  `Papers.arxiv_2203_16668.abs_approxRLossRisk_sub_sub_excessRisk_le_of_bound`,
  `Papers.arxiv_2203_16668.abs_approxRLossRisk_sub_sub_excessRisk_le_of_decomp`,
  `Papers.arxiv_2203_16668.excessRisk_le_approxExcessRisk_add_perturb`,
  `Papers.arxiv_2203_16668.excessRisk_le_approxExcessRisk_add_perturb_of_decomp`
- `Papers.arxiv_2203_16668.alignedTrueModel`,
  `Papers.arxiv_2203_16668.sum_mul_alignedTrueModel_eq`,
  `Papers.arxiv_2203_16668.isTreatmentEffectDecomp_alignedTrueModel`,
  `Papers.arxiv_2203_16668.integral_sqNorm_sub_alignedTrueModel_le`
- `Papers.arxiv_2203_16668.kernelDiffSqNorm_le_two`,
  `Papers.arxiv_2203_16668.integral_kernelDiffSqNorm_sq_le`,
  `Papers.arxiv_2203_16668.integral_muDiff_sq_mul_kernelDiffSqNorm_le`
- `Papers.arxiv_2203_16668.excessRisk_le_approxExcessRisk_add_sqrt_tight`,
  `Papers.arxiv_2203_16668.excessRisk_le_approxExcessRisk_add_sqrt_K_sq`,
  `Papers.arxiv_2203_16668.excessRisk_le_approxExcessRisk_add_sqrt_linear_K`,
  `Papers.arxiv_2203_16668.excessRisk_le_approxExcessRisk_add_sqrt_of_mse`,
  `Papers.arxiv_2203_16668.excessRisk_cases_K_sq`,
  `Papers.arxiv_2203_16668.excessRisk_cases_of_mse`,
  `Papers.arxiv_2203_16668.overlap_cube_root_scaling`,
  `Papers.arxiv_2203_16668.excessRisk_le_max_cube_root_overlap`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.16668v1`), Appendix C
(, lines 904–1015, Eqs. (16)–(17)).

## Formalization Notes

1. Line 941 omits $^{1/2}$ on $\mathbb{E}[\|p - \hat{p}\|^4]$ (restored on line 945): witnessed by
   `Papers.arxiv_2203_16668.erratum_appendix_c_missing_sqrt_exponent`.
2. Line 970 writes $f^* - g$ instead of $g - f^*$ in the aligned shift: witnessed by
   `Papers.arxiv_2203_16668.erratum_appendix_c_aligned_sign`.
3. Line 986 writes $64 K \theta_n$ instead of $64 K^2 \theta_n$ under $\le K\theta_n$ moment bounds
   (while $\|p - \hat{p}\|_2^2 \le 2$ with MSE $\le \theta_n$ restores linear $K$): witnessed by
   `Papers.arxiv_2203_16668.erratum_appendix_c_K_sq_factor`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2203_16668

section Helpers

private lemma integrable_of_bound_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC ω)

private lemma memLp_two_of_bound_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ ω, |f ω| ≤ C) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine integrable_of_bound_of_measurable μ (hf.pow_const 2) (C ^ 2) fun ω ↦ ?_
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (f ω), hC ω]) (hC ω)

private lemma integrable_mul_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C)
    (hg : Integrable g μ) : Integrable (fun ω ↦ f ω * g ω) μ :=
  (hg.norm.const_mul C).mono' (hf.mul hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg (g ω)))

private lemma integrable_reward_sub_condMeanReward_mul {X : Type*} [MeasurableSpace X]
    {A : Type*} [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (p : Kernel X A)
    {ψ : X × A × unitInterval → ℝ} (hψ : Integrable ψ (inducedDataDist D p)) :
    Integrable (fun z : X × A × unitInterval ↦
      ((z.2.2 : ℝ) - condMeanReward D z.1 z.2.1) * ψ z) (inducedDataDist D p) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hm_f : Measurable (fun z : X × A × unitInterval ↦ condMeanReward D z.1 z.2.1) := by
    rw [show (fun z : X × A × unitInterval ↦ condMeanReward D z.1 z.2.1) =
        fun z ↦ ∑ a : A, if z.2.1 = a then condMeanReward D z.1 a else 0 from
      funext fun _ ↦ by simp]
    exact Finset.measurable_sum Finset.univ fun a _ ↦
      Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton a))
        ((measurable_condMeanReward D a).comp measurable_fst) measurable_const
  have hm_r := (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).sub hm_f
  refine integrable_mul_of_bound hm_r.aestronglyMeasurable 1 (fun z ↦ ?_) hψ
  rw [abs_le]; constructor <;> linarith [unitInterval.nonneg z.2.2, unitInterval.le_one z.2.2,
    condMeanReward_nonneg D z.1 z.2.1, condMeanReward_le_one D z.1 z.2.1]

private lemma integrable_mul_of_sq {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {u v : Ω → ℝ} (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν) :
    Integrable (fun x ↦ u x * v x) ν :=
  (hu2.add hv2).mono' (hu.mul hv) (Filter.Eventually.of_forall fun x ↦ by
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x),
      mul_nonneg (abs_nonneg (u x)) (abs_nonneg (v x))])

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {u v : Ω → ℝ} (hu : AEStronglyMeasurable u ν) (hv : AEStronglyMeasurable v ν)
    (hu2 : Integrable (fun x ↦ u x ^ 2) ν) (hv2 : Integrable (fun x ↦ v x ^ 2) ν) :
    ∫ x, u x * v x ∂ν ≤ Real.sqrt (∫ x, u x ^ 2 ∂ν) * Real.sqrt (∫ x, v x ^ 2 ∂ν) := by
  have huv := integrable_mul_of_sq hu hv hu2 hv2
  let A := ∫ x, u x ^ 2 ∂ν; let B := ∫ x, v x ^ 2 ∂ν; let C := ∫ x, u x * v x ∂ν
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + B - 2 * t * C := fun t ↦ by
    have hnn : 0 ≤ ∫ x, ((t ^ 2 * u x ^ 2 + v x ^ 2) - (2 * t) * (u x * v x)) ∂ν := by
      rw [show (fun x ↦ (t ^ 2 * u x ^ 2 + v x ^ 2) - (2 * t) * (u x * v x)) =
          fun x ↦ (t * u x - v x) ^ 2 from funext fun _ ↦ by ring]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ t ^ 2 * u x ^ 2) ν := hu2.const_mul (t ^ 2)
    have h12 : Integrable (fun x ↦ t ^ 2 * u x ^ 2 + v x ^ 2) ν := h1.add hv2
    have h2t : Integrable (fun x ↦ (2 * t) * (u x * v x)) ν := huv.const_mul (2 * t)
    rw [integral_sub h12 h2t, integral_add h1 hv2, integral_const_mul, integral_const_mul] at hnn
    linarith
  have hsq : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
    · rw [← hA0, zero_mul]
      by_cases hC0 : C = 0
      · simp [hC0]
      · have ht := hquad ((B + 1) / (2 * C))
        rw [← hA0, mul_zero, zero_add, show 2 * ((B + 1) / (2 * C)) * C = B + 1 by field_simp] at ht
        linarith
    · have ht := mul_nonneg hA_pos.le (hquad (C / A))
      have hA_ne : A ≠ 0 := hA_pos.ne'
      have hexp : A * ((C / A) ^ 2 * A + B - 2 * (C / A) * C) = A * B - C ^ 2 := by field_simp; ring
      linarith
  exact (le_abs_self C).trans ((Real.sqrt_sq_eq_abs C).symm ▸
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_mul hA_nn B))

end Helpers

/-! ### 1. Approximate $R$-Loss Risk, Excess Risk, and Kernel-Difference Helpers -/

section ApproxRLossDefs

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]

section RiskDefs

variable (D : Measure (X × (A → unitInterval)))

/-- Approximate $R$-loss risk $\mathcal{R}_{p, \hat{p}}(g)$ under estimated propensities. -/
def approxRLossRisk (p phat : Kernel X A) (μhat : X → ℝ) (g : X → A → ℝ) : ℝ :=
  ∫ z, ((z.2.2 : ℝ) - μhat z.1 - centeredModel phat g z.1 z.2.1) ^ 2 ∂(inducedDataDist D p)

/-- Definitional unfolding of `approxRLossRisk`. -/
theorem approxRLossRisk_def (p phat : Kernel X A) (μhat : X → ℝ) (g : X → A → ℝ) :
    approxRLossRisk D p phat μhat g = ∫ z, ((z.2.2 : ℝ) - μhat z.1 -
      centeredModel phat g z.1 z.2.1) ^ 2 ∂(inducedDataDist D p) := by rfl

/-- `approxRLossRisk` is always nonnegative. -/
theorem approxRLossRisk_nonneg (p phat : Kernel X A) (μhat : X → ℝ) (g : X → A → ℝ) :
    0 ≤ approxRLossRisk D p phat μhat g := integral_nonneg fun _ ↦ sq_nonneg _

/-- Consistency at $\hat{p} = p$: $\mathcal{R}_{p, p}(g) = \mathcal{R}_p(g)$. -/
@[simp]
theorem approxRLossRisk_self (p : Kernel X A) (μhat : X → ℝ) (g : X → A → ℝ) :
    approxRLossRisk D p p μhat g = rLossRisk D p μhat g := by
  rw [approxRLossRisk_def, rLossRisk_def]

/-- Action-independent shifts leave `approxRLossRisk` unchanged under Markov kernel $\hat{p}$. -/
theorem approxRLossRisk_add_const (p phat : Kernel X A) [IsMarkovKernel phat]
    [MeasurableSingletonClass A] (μhat : X → ℝ) (g : X → A → ℝ) (h : X → ℝ) :
    approxRLossRisk D p phat μhat (fun x a ↦ g x a + h x) = approxRLossRisk D p phat μhat g := by
  simp_rw [approxRLossRisk_def, centeredModel_add_const]

/-- Any model $g^*$ in $f^* = g^* + h^*$ satisfies
$\mathcal{R}_{p, \hat{p}}(g^*) = \mathcal{R}_{p, \hat{p}}(f^*)$. -/
theorem approxRLossRisk_eq_of_isTreatmentEffectDecomp [IsProbabilityMeasure D]
    (p phat : Kernel X A) [IsMarkovKernel phat] [MeasurableSingletonClass A] (μhat : X → ℝ)
    {gStar : X → A → ℝ} {hStar : X → ℝ} (hDecomp : IsTreatmentEffectDecomp D gStar hStar) :
    approxRLossRisk D p phat μhat gStar = approxRLossRisk D p phat μhat (condMeanReward D) := by
  rw [show condMeanReward D = fun x a ↦ gStar x a + hStar x from
    funext fun x ↦ funext ((isTreatmentEffectDecomp_iff D gStar hStar).mp hDecomp x),
    approxRLossRisk_add_const]

/-- Minimum approximate $R$-loss risk $\inf_{g'} \mathcal{R}_{p, \hat{p}}(g')$. -/
def approxRLossMinRisk (p phat : Kernel X A) (μhat : X → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ g : X → A → ℝ, IsBoundedMeasurableModel g ∧ approxRLossRisk D p phat μhat g = v}

/-- Definitional unfolding of `approxRLossMinRisk`. -/
theorem approxRLossMinRisk_def (p phat : Kernel X A) (μhat : X → ℝ) :
    approxRLossMinRisk D p phat μhat = sInf {v : ℝ | ∃ g : X → A → ℝ,
      IsBoundedMeasurableModel g ∧ approxRLossRisk D p phat μhat g = v} := by rfl

/-- `approxRLossMinRisk` bounds `approxRLossRisk` from below on bounded measurable models. -/
theorem approxRLossMinRisk_le (p phat : Kernel X A) (μhat : X → ℝ) {g : X → A → ℝ}
    (hg : IsBoundedMeasurableModel g) :
    approxRLossMinRisk D p phat μhat ≤ approxRLossRisk D p phat μhat g :=
  csInf_le ⟨0, by rintro _ ⟨g', _, rfl⟩; exact approxRLossRisk_nonneg D p phat μhat g'⟩ ⟨g, hg, rfl⟩

/-- Consistency at $\hat{p} = p$: `approxRLossMinRisk D p p μhat = rLossMinRisk D p μhat`. -/
@[simp]
theorem approxRLossMinRisk_self (p : Kernel X A) (μhat : X → ℝ) :
    approxRLossMinRisk D p p μhat = rLossMinRisk D p μhat := by
  rw [approxRLossMinRisk_def, rLossMinRisk_def, iInf]
  refine congrArg sInf (Set.ext fun v ↦ ⟨?_, ?_⟩)
  · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g, hg⟩, (approxRLossRisk_self D p μhat g).symm⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩; exact ⟨g, hg, approxRLossRisk_self D p μhat g⟩

/-- Approximate $R$-loss excess risk $\mathcal{E}_{p, \hat{p}}(g) \coloneqq
\mathcal{R}_{p, \hat{p}}(g) - \inf_{g'} \mathcal{R}_{p, \hat{p}}(g')$. -/
def approxRLossExcessRisk (p phat : Kernel X A) (μhat : X → ℝ) (g : X → A → ℝ) : ℝ :=
  approxRLossRisk D p phat μhat g - approxRLossMinRisk D p phat μhat

/-- Definitional unfolding of `approxRLossExcessRisk`. -/
theorem approxRLossExcessRisk_def (p phat : Kernel X A) (μhat : X → ℝ) (g : X → A → ℝ) :
    approxRLossExcessRisk D p phat μhat g =
      approxRLossRisk D p phat μhat g - approxRLossMinRisk D p phat μhat := by rfl

/-- Consistency at $\hat{p} = p$: $\mathcal{E}_{p, p}(g) = \mathcal{E}_p(g)$. -/
@[simp]
theorem approxRLossExcessRisk_self (p : Kernel X A) (μhat : X → ℝ) (g : X → A → ℝ) :
    approxRLossExcessRisk D p p μhat g = rLossExcessRisk D p μhat g := by
  rw [approxRLossExcessRisk_def, rLossExcessRisk_def, approxRLossRisk_self, approxRLossMinRisk_self]

/-- Risk difference against any bounded measurable comparator is at most `approxRLossExcessRisk`. -/
theorem sub_approxRLossRisk_le_approxRLossExcessRisk (p phat : Kernel X A) (μhat : X → ℝ)
    (g : X → A → ℝ) {gStar : X → A → ℝ} (hgStar : IsBoundedMeasurableModel gStar) :
    approxRLossRisk D p phat μhat g - approxRLossRisk D p phat μhat gStar ≤
      approxRLossExcessRisk D p phat μhat g := by
  rw [approxRLossExcessRisk_def]; linarith [approxRLossMinRisk_le D p phat μhat hgStar]

end RiskDefs

/-- Action-space inner product $\langle p(x) - \hat{p}(x), g(x, \cdot) \rangle$. -/
def kernelDiffInner (p phat : Kernel X A) (g : X → A → ℝ) (x : X) : ℝ :=
  ∑ a : A, ((p x).real {a} - (phat x).real {a}) * g x a

/-- Definitional unfolding of `kernelDiffInner`. -/
theorem kernelDiffInner_def (p phat : Kernel X A) (g : X → A → ℝ) (x : X) :
    kernelDiffInner p phat g x = ∑ a : A, ((p x).real {a} - (phat x).real {a}) * g x a := by rfl

/-- Pointwise evaluation of `kernelDiffInner`. -/
@[simp, grind =]
theorem kernelDiffInner_apply (p phat : Kernel X A) (g : X → A → ℝ) (x : X) :
    kernelDiffInner p phat g x = ∑ a : A, ((p x).real {a} - (phat x).real {a}) * g x a := by rfl

/-- Decomposition $\langle e_a - \hat{p}, g \rangle = \langle e_a - p, g \rangle +
\langle p - \hat{p}, g \rangle$. -/
theorem centeredModel_eq_add_kernelDiffInner (p phat : Kernel X A) (g : X → A → ℝ) (x : X) (a : A) :
    centeredModel phat g x a = centeredModel p g x a + kernelDiffInner p phat g x := by
  simp_rw [centeredModel_apply, kernelDiffInner_apply, sub_mul, Finset.sum_sub_distrib]; ring

/-- Additivity of `kernelDiffInner` in the model argument. -/
theorem kernelDiffInner_add (p phat : Kernel X A) (g₁ g₂ : X → A → ℝ) (x : X) :
    kernelDiffInner p phat (g₁ + g₂) x =
      kernelDiffInner p phat g₁ x + kernelDiffInner p phat g₂ x := by
  simp_rw [kernelDiffInner_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Subtraction linearity of `kernelDiffInner` in the model argument. -/
theorem kernelDiffInner_sub (p phat : Kernel X A) (g₁ g₂ : X → A → ℝ) (x : X) :
    kernelDiffInner p phat (g₁ - g₂) x =
      kernelDiffInner p phat g₁ x - kernelDiffInner p phat g₂ x := by
  simp_rw [kernelDiffInner_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Shift invariance of `kernelDiffInner` under action-independent functions for Markov kernels. -/
theorem kernelDiffInner_add_const (p phat : Kernel X A) [IsMarkovKernel p] [IsMarkovKernel phat]
    [MeasurableSingletonClass A] (g : X → A → ℝ) (h : X → ℝ) (x : X) :
    kernelDiffInner p phat (fun x' a' ↦ g x' a' + h x') x = kernelDiffInner p phat g x := by
  simp_rw [kernelDiffInner_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_sub_distrib, sum_measureReal_singleton p x, sum_measureReal_singleton phat x,
    sub_self, zero_mul, add_zero]

/-- Squared Euclidean norm $\|p(x) - \hat{p}(x)\|_2^2 = \sum_a (p(a|x) - \hat{p}(a|x))^2$. -/
def kernelDiffSqNorm (p phat : Kernel X A) (x : X) : ℝ :=
  ∑ a : A, ((p x).real {a} - (phat x).real {a}) ^ 2

/-- Definitional unfolding of `kernelDiffSqNorm`. -/
theorem kernelDiffSqNorm_def (p phat : Kernel X A) (x : X) :
    kernelDiffSqNorm p phat x = ∑ a : A, ((p x).real {a} - (phat x).real {a}) ^ 2 := by rfl

/-- Pointwise evaluation of `kernelDiffSqNorm`. -/
@[simp, grind =]
theorem kernelDiffSqNorm_apply (p phat : Kernel X A) (x : X) :
    kernelDiffSqNorm p phat x = ∑ a : A, ((p x).real {a} - (phat x).real {a}) ^ 2 := by rfl

/-- `kernelDiffSqNorm` is always nonnegative. -/
theorem kernelDiffSqNorm_nonneg (p phat : Kernel X A) (x : X) : 0 ≤ kernelDiffSqNorm p phat x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [MeasurableSpace X] [MeasurableSpace A] in
/-- Squared Euclidean norm $\|g(x, \cdot)\|_2^2 = \sum_a g(x, a)^2$ across actions. -/
def modelSqNorm (g : X → A → ℝ) (x : X) : ℝ := ∑ a : A, (g x a) ^ 2

omit [MeasurableSpace X] [MeasurableSpace A] in
/-- Definitional unfolding of `modelSqNorm`. -/
theorem modelSqNorm_def (g : X → A → ℝ) (x : X) : modelSqNorm g x = ∑ a : A, (g x a) ^ 2 := by rfl

omit [MeasurableSpace X] [MeasurableSpace A] in
/-- Pointwise evaluation of `modelSqNorm`. -/
@[simp, grind =]
theorem modelSqNorm_apply (g : X → A → ℝ) (x : X) : modelSqNorm g x = ∑ a : A, (g x a) ^ 2 := by rfl

omit [MeasurableSpace X] [MeasurableSpace A] in
/-- `modelSqNorm` is always nonnegative. -/
theorem modelSqNorm_nonneg (g : X → A → ℝ) (x : X) : 0 ≤ modelSqNorm g x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Action-space Cauchy-Schwarz:
$|\langle p(x) - \hat{p}(x), g(x) \rangle| \le \|p(x) - \hat{p}(x)\|_2 \|g(x)\|_2$. -/
theorem abs_kernelDiffInner_le (p phat : Kernel X A) (g : X → A → ℝ) (x : X) :
    |kernelDiffInner p phat g x| ≤
      Real.sqrt (kernelDiffSqNorm p phat x) * Real.sqrt (modelSqNorm g x) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (kernelDiffSqNorm_nonneg p phat x)]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)

end ApproxRLossDefs

/-! ### 2. Exact Risk Decomposition under Estimated Propensities -/

section RiskDecomposition

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

private lemma measurable_kernelDiffInner (p phat : Kernel X A)
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) : Measurable (kernelDiffInner p phat g) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    (((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).sub
      ((phat.measurable_coe (measurableSet_singleton a)).ennreal_toReal)).mul (hg.measurable a)

private lemma abs_kernelDiffInner_le_const (p phat : Kernel X A)
    [IsMarkovKernel p] [IsMarkovKernel phat] (g : X → A → ℝ) (x : X) {M : ℝ}
    (hg : ∀ a, |g x a| ≤ M) : |kernelDiffInner p phat g x| ≤ 2 * max M 0 := calc
  |kernelDiffInner p phat g x| ≤ ∑ a : A, ((p x).real {a} + (phat x).real {a}) * max M 0 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
      rw [abs_mul]
      have hd : |(p x).real {a} - (phat x).real {a}| ≤ (p x).real {a} + (phat x).real {a} := by
        rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := p x) (s := {a}),
          measureReal_nonneg (μ := phat x) (s := {a})]
      exact mul_le_mul hd ((hg a).trans (le_max_left M 0)) (abs_nonneg _)
        (add_nonneg measureReal_nonneg measureReal_nonneg))
  _ = 2 * max M 0 := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_measureReal_singleton p x,
        sum_measureReal_singleton phat x]; ring

private lemma measurable_kernelDiffSqNorm (p phat : Kernel X A) :
    Measurable (kernelDiffSqNorm p phat) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    (((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).sub
      ((phat.measurable_coe (measurableSet_singleton a)).ennreal_toReal)).pow_const 2

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
private lemma measurable_modelSqNorm {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    Measurable (modelSqNorm g) :=
  Finset.measurable_sum Finset.univ fun a _ ↦ (hg.measurable a).pow_const 2

private lemma memLp_muDiff (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) :
    MemLp (fun x ↦ condRealizedReward D p x - μhat x) 2 (contextMarginal D) :=
  (memLp_two_of_bound_of_measurable (contextMarginal D) (measurable_condRealizedReward D p) 1
    (abs_condRealizedReward_le_one D p)).sub hμhat

/-- Every treatment effect model in $f^* = g^* + h^*$ has zero canonical $R$-loss excess risk. -/
theorem rLossExcessRiskCanonical_eq_zero_of_isTreatmentEffectDecomp
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] {gStar : X → A → ℝ} {hStar : X → ℝ}
    (hDecomp : IsTreatmentEffectDecomp D gStar hStar) :
    rLossExcessRiskCanonical D p gStar = 0 := by
  have hsub : gStar - condMeanReward D = fun x _ ↦ -hStar x := funext fun x ↦ funext fun a ↦ by
    simp [Pi.sub_apply, (isTreatmentEffectDecomp_iff D gStar hStar).mp hDecomp x a]
  simp_rw [rLossExcessRiskCanonical_def, hsub, centeredModel_const, sq, mul_zero, integral_zero]

section DecompTheorems

variable (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
  (p phat : Kernel X A) [IsMarkovKernel p] [IsMarkovKernel phat]

private lemma integrable_decomp_integrand {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    Integrable (fun x ↦ kernelDiffInner p phat g x ^ 2 -
      2 * (condRealizedReward D p x - μhat x) * kernelDiffInner p phat g x)
      (contextMarginal D) := by
  obtain ⟨M, hM⟩ := hg.exists_bound
  have hV_m := measurable_kernelDiffInner p phat hg
  refine (memLp_two_of_bound_of_measurable (contextMarginal D) hV_m (2 * max M 0)
    fun x ↦ abs_kernelDiffInner_le_const p phat g x (hM x)).integrable_sq.sub ?_
  rw [show (fun x ↦ 2 * (condRealizedReward D p x - μhat x) * kernelDiffInner p phat g x) =
      fun x ↦ kernelDiffInner p phat g x * (2 * (condRealizedReward D p x - μhat x)) from
    funext fun _ ↦ by ring]
  exact integrable_mul_of_bound hV_m.aestronglyMeasurable (2 * max M 0)
    (fun x ↦ abs_kernelDiffInner_le_const p phat g x (hM x))
    (((memLp_muDiff D p hμhat).integrable one_le_two).const_mul 2)

/-- Exact decomposition of approximate $R$-loss risk under estimated propensities (`Appendix C`,
lines 920–930). -/
theorem approxRLossRisk_eq_rLossRisk_add {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    approxRLossRisk D p phat μhat g = rLossRisk D p μhat g +
      ∫ x, (kernelDiffInner p phat g x ^ 2 -
        2 * (condRealizedReward D p x - μhat x) * kernelDiffInner p phat g x)
        ∂(contextMarginal D) := by
  let P := inducedDataDist D p; let fStar := condMeanReward D; let μ := condRealizedReward D p
  let V := kernelDiffInner p phat g; obtain ⟨M₀, hM₀⟩ := hg.exists_bound; let M := max M₀ 0
  have hV_m : Measurable V := measurable_kernelDiffInner p phat hg
  have hV_b : ∀ x, |V x| ≤ 2 * M := fun x ↦ abs_kernelDiffInner_le_const p phat g x (hM₀ x)
  have hV_lp := memLp_two_of_bound_of_measurable (contextMarginal D) hV_m (2 * M) hV_b
  have h_as : approxRLossRisk D p phat μhat g = rLossRisk D p (μhat + V) g := by
    rw [approxRLossRisk_def, rLossRisk_def]; congr 1; ext z
    simp only [Pi.add_apply, centeredModel_eq_add_kernelDiffInner p phat]; ring
  rw [h_as, rLossRisk_eq_add D p (hμhat.add hV_lp) hg, rLossRisk_eq_add D p hμhat hg]
  let A₀ : X × A × unitInterval → ℝ :=
    fun z ↦ (z.2.2 : ℝ) - μhat z.1 - centeredModel p fStar z.1 z.2.1
  have hA₀_lp : MemLp A₀ 2 P := by
    have hb_m : Measurable
        (fun z : X × A × unitInterval ↦ (z.2.2 : ℝ) - centeredModel p fStar z.1 z.2.1) :=
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).sub
        ((isBoundedMeasurableModel_condMeanReward D).measurable_centeredModel p)
    have hb := memLp_two_of_bound_of_measurable P hb_m 2 fun z ↦ by
      have hc := abs_centeredModel_le_one_of_mem_Icc p fStar z.1 z.2.1
        (condMeanReward_mem_Icc D z.1)
      rw [abs_le] at hc ⊢
      constructor <;> linarith [unitInterval.nonneg z.2.2, unitInterval.le_one z.2.2]
    rw [show A₀ = (fun z : X × A × unitInterval ↦ (z.2.2 : ℝ) - centeredModel p fStar z.1 z.2.1) -
      fun z ↦ μhat z.1 from funext fun _ ↦ by simp only [A₀, Pi.sub_apply]; ring]
    exact hb.sub (hμhat.comp_measurePreserving (measurePreserving_fst_inducedDataDist D p))
  have hint_fst : ∀ {f : X → ℝ}, Integrable f (contextMarginal D) →
      Integrable (fun z : X × A × unitInterval ↦ f z.1) P ∧
      ∫ z, f z.1 ∂P = ∫ x, f x ∂(contextMarginal D) := fun {f} hf ↦ by
    have hp := memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving
        (measurePreserving_fst_inducedDataDist D p))
    refine ⟨hp, (integral_inducedDataDist_fst_snd D p (g := fun x _ ↦ f x) hp).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [← Finset.sum_mul, sum_measureReal_singleton p x, one_mul]))⟩
  have hcross1 : Integrable (fun x ↦ (μ x - μhat x) * V x) (contextMarginal D) := by
    rw [show (fun x ↦ (μ x - μhat x) * V x) = fun x ↦ V x * (μ x - μhat x) from
      funext fun _ ↦ mul_comm _ _]
    exact integrable_mul_of_bound hV_m.aestronglyMeasurable (2 * M) hV_b
      ((memLp_muDiff D p hμhat).integrable one_le_two)
  obtain ⟨hV_P_sq, hV_DX⟩ := hint_fst hV_lp.integrable_sq
  obtain ⟨h3_int, h3_DX⟩ := hint_fst hcross1
  have hAV_int : Integrable (fun z ↦ A₀ z * V z.1) P := by
    rw [show (fun z ↦ A₀ z * V z.1) = fun z ↦ V z.1 * A₀ z from funext fun _ ↦ mul_comm _ _]
    exact integrable_mul_of_bound (hV_m.comp measurable_fst).aestronglyMeasurable (2 * M)
      (fun z ↦ hV_b z.1) (hA₀_lp.integrable one_le_two)
  have hV_P_int := (hint_fst (hV_lp.integrable one_le_two)).1
  have hAV_eq : ∫ z, A₀ z * V z.1 ∂P = ∫ x, (μ x - μhat x) * V x ∂(contextMarginal D) := by
    simp_rw [show ∀ z, A₀ z * V z.1 = ((z.2.2 : ℝ) - fStar z.1 z.2.1) * V z.1 +
      (μ z.1 - μhat z.1) * V z.1 from fun z ↦ by
        simp only [A₀, centeredModel_apply, μ, condRealizedReward_apply, fStar]; ring]
    rw [integral_add (integrable_reward_sub_condMeanReward_mul D p hV_P_int) h3_int,
      integral_inducedDataDist_sub_condMeanReward_mul D p (φ := fun x _ ↦ V x) hV_P_int, zero_add,
      h3_DX]
  have hf_diff : rLossRisk D p (μhat + V) fStar = rLossRisk D p μhat fStar +
      (∫ x, V x ^ 2 ∂(contextMarginal D)) - 2 * ∫ x, (μ x - μhat x) * V x ∂(contextMarginal D) := by
    rw [rLossRisk_def, rLossRisk_def]
    change ∫ z, ((z.2.2 : ℝ) - (μhat + V) z.1 - centeredModel p fStar z.1 z.2.1) ^ 2 ∂P =
      (∫ z, A₀ z ^ 2 ∂P) + (∫ x, V x ^ 2 ∂(contextMarginal D)) -
        2 * ∫ x, (μ x - μhat x) * V x ∂(contextMarginal D)
    simp_rw [show ∀ z : X × A × unitInterval,
      ((z.2.2 : ℝ) - (μhat + V) z.1 - centeredModel p fStar z.1 z.2.1) ^ 2 =
        (A₀ z ^ 2 + V z.1 ^ 2) - 2 * (A₀ z * V z.1) from fun z ↦ by
          simp only [A₀, Pi.add_apply]; ring]
    have h12 : Integrable (fun z ↦ A₀ z ^ 2 + V z.1 ^ 2) P := hA₀_lp.integrable_sq.add hV_P_sq
    have h2v : Integrable (fun z ↦ 2 * (A₀ z * V z.1)) P := hAV_int.const_mul 2
    rw [integral_sub h12 h2v, integral_add hA₀_lp.integrable_sq hV_P_sq, integral_const_mul,
      hV_DX, hAV_eq]
  have h2cross : Integrable (fun x ↦ 2 * (μ x - μhat x) * V x) (contextMarginal D) := by
    simpa [mul_assoc] using hcross1.const_mul 2
  have hrhs : ∫ x, (V x ^ 2 - 2 * (μ x - μhat x) * V x) ∂(contextMarginal D) =
      (∫ x, V x ^ 2 ∂(contextMarginal D)) - 2 * ∫ x, (μ x - μhat x) * V x ∂(contextMarginal D) := by
    rw [integral_sub hV_lp.integrable_sq h2cross]; congr 1
    simpa [mul_assoc] using integral_const_mul (2 : ℝ) (fun x ↦ (μ x - μhat x) * V x)
  linarith

/-- Exact approximate-risk difference decomposition (`Appendix C`, lines 932–934). -/
theorem approxRLossRisk_sub_eq_excessRisk_add {μhat : X → ℝ}
    (hμhat : MemLp μhat 2 (contextMarginal D)) {g gStar : X → A → ℝ}
    (hg : IsBoundedMeasurableModel g) (hgStar : IsBoundedMeasurableModel gStar)
    (hStar0 : rLossExcessRiskCanonical D p gStar = 0) :
    approxRLossRisk D p phat μhat g - approxRLossRisk D p phat μhat gStar =
      rLossExcessRisk D p μhat g +
        ∫ x, (kernelDiffInner p phat (g + gStar) x - 2 * (condRealizedReward D p x - μhat x)) *
          kernelDiffInner p phat (g - gStar) x ∂(contextMarginal D) := by
  rw [approxRLossRisk_eq_rLossRisk_add D p phat hμhat hg,
    approxRLossRisk_eq_rLossRisk_add D p phat hμhat hgStar]
  have hrisk : rLossRisk D p μhat g - rLossRisk D p μhat gStar = rLossExcessRisk D p μhat g := by
    rw [rLossRisk_eq_add D p hμhat hg, rLossRisk_eq_add D p hμhat hgStar, hStar0,
      rLossExcessRisk_eq_canonical D p hμhat hg]; ring
  have hint : (∫ x, (kernelDiffInner p phat g x ^ 2 -
        2 * (condRealizedReward D p x - μhat x) * kernelDiffInner p phat g x)
        ∂(contextMarginal D)) -
      (∫ x, (kernelDiffInner p phat gStar x ^ 2 -
        2 * (condRealizedReward D p x - μhat x) * kernelDiffInner p phat gStar x)
        ∂(contextMarginal D)) =
      ∫ x, (kernelDiffInner p phat (g + gStar) x - 2 * (condRealizedReward D p x - μhat x)) *
        kernelDiffInner p phat (g - gStar) x ∂(contextMarginal D) := by
    rw [← integral_sub (integrable_decomp_integrand D p phat hμhat hg)
      (integrable_decomp_integrand D p phat hμhat hgStar)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [kernelDiffInner_add, kernelDiffInner_sub]; ring)
  linarith

end DecompTheorems

end RiskDecomposition

/-! ### 3. Nuisance Moment Domination and Cauchy-Schwarz Perturbation Bound $\Delta(g, g^*)$ -/

section PerturbationAndDomination

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]

section PerturbDefs

variable (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
  (p phat : Kernel X A) (μhat : X → ℝ) (g gStar : X → A → ℝ)

/-- Sharp Cauchy-Schwarz perturbation functional (`Appendix C`, lines 941–943, repaired
$^{1/2}$). -/
def propensityPerturbSharp : ℝ :=
  Real.sqrt (∫ x, modelSqNorm (g - gStar) x ∂(contextMarginal D)) *
    (2 * Real.sqrt (Fintype.card A : ℝ) *
        Real.sqrt (∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D)) +
      2 * Real.sqrt (∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
        kernelDiffSqNorm p phat x ∂(contextMarginal D)))

/-- Definitional unfolding of `propensityPerturbSharp`. -/
theorem propensityPerturbSharp_def : propensityPerturbSharp D p phat μhat g gStar =
    Real.sqrt (∫ x, modelSqNorm (g - gStar) x ∂(contextMarginal D)) *
      (2 * Real.sqrt (Fintype.card A : ℝ) *
          Real.sqrt (∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D)) +
        2 * Real.sqrt (∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
          kernelDiffSqNorm p phat x ∂(contextMarginal D))) := by rfl

/-- Propensity perturbation bound $\Delta(g, g^*)$ (`Appendix C`, lines 945–956) with
$C_2 = 2(1 + \sqrt{K})$. -/
def propensityPerturbBound : ℝ :=
  2 * (1 + Real.sqrt (Fintype.card A : ℝ)) *
    Real.sqrt (∫ x, modelSqNorm (g - gStar) x ∂(contextMarginal D)) *
    (Real.sqrt (∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D)) +
      Real.sqrt (∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
        kernelDiffSqNorm p phat x ∂(contextMarginal D)))

/-- Definitional unfolding of `propensityPerturbBound`. -/
theorem propensityPerturbBound_def : propensityPerturbBound D p phat μhat g gStar =
    2 * (1 + Real.sqrt (Fintype.card A : ℝ)) *
      Real.sqrt (∫ x, modelSqNorm (g - gStar) x ∂(contextMarginal D)) *
      (Real.sqrt (∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D)) +
        Real.sqrt (∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
          kernelDiffSqNorm p phat x ∂(contextMarginal D))) := by rfl

/-- `propensityPerturbSharp` is bounded above by `propensityPerturbBound`. -/
theorem propensityPerturbSharp_le_bound :
    propensityPerturbSharp D p phat μhat g gStar ≤
      propensityPerturbBound D p phat μhat g gStar := by
  rw [propensityPerturbSharp_def, propensityPerturbBound_def]
  have h1 := Real.sqrt_nonneg (Fintype.card A : ℝ)
  have h2 := Real.sqrt_nonneg (∫ x, modelSqNorm (g - gStar) x ∂(contextMarginal D))
  have h3 := Real.sqrt_nonneg (∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D))
  have h4 := Real.sqrt_nonneg (∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
    kernelDiffSqNorm p phat x ∂(contextMarginal D))
  nlinarith [mul_nonneg h2 h3, mul_nonneg h1 (mul_nonneg h2 h4)]

end PerturbDefs

variable [MeasurableSingletonClass A]

/-- Sharp pointwise domination $\|p(x) - \hat{p}(x)\|_2^2 \le 2$ for Markov kernels $p, \hat{p}$. -/
theorem kernelDiffSqNorm_le_two (p phat : Kernel X A) [IsMarkovKernel p] [IsMarkovKernel phat]
    (x : X) : kernelDiffSqNorm p phat x ≤ 2 := calc
  kernelDiffSqNorm p phat x ≤ ∑ a : A, ((p x).real {a} + (phat x).real {a}) :=
    Finset.sum_le_sum fun a _ ↦ by
      nlinarith [measureReal_nonneg (μ := p x) (s := {a}), (by simp : (p x).real {a} ≤ 1),
        measureReal_nonneg (μ := phat x) (s := {a}), (by simp : (phat x).real {a} ≤ 1)]
  _ = 2 := by
    rw [Finset.sum_add_distrib, sum_measureReal_singleton p x, sum_measureReal_singleton phat x]
    norm_num

/-- Pointwise domination $\|p(x) - \hat{p}(x)\|_2^2 \le K$ for Markov kernels $p, \hat{p}$. -/
theorem kernelDiffSqNorm_le_card (p phat : Kernel X A) [IsMarkovKernel p] [IsMarkovKernel phat]
    (x : X) : kernelDiffSqNorm p phat x ≤ (Fintype.card A : ℝ) := by
  rcases lt_trichotomy (Fintype.card A) 1 with h0 | h1 | h2
  · have : IsEmpty A := Fintype.card_eq_zero_iff.mp (by omega)
    simp [kernelDiffSqNorm_apply]
  · obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.mp h1
    have huniv : (Finset.univ : Finset A) = {a₀} := by ext a; simp [ha₀ a]
    have hp := sum_measureReal_singleton p x; have hph := sum_measureReal_singleton phat x
    rw [huniv, Finset.sum_singleton] at hp hph
    rw [kernelDiffSqNorm_apply, huniv, Finset.sum_singleton, hp, hph, h1]; norm_num
  · exact (kernelDiffSqNorm_le_two p phat x).trans
      (by exact_mod_cast (show 2 ≤ Fintype.card A by omega))

private lemma integral_kernelDiffSqNorm_sq_le_of_bound
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p phat : Kernel X A) [IsMarkovKernel p] [IsMarkovKernel phat] {C : ℝ}
    (hC : ∀ x, kernelDiffSqNorm p phat x ≤ C) :
    ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤
      C * ∫ x, kernelDiffSqNorm p phat x ∂(contextMarginal D) := by
  have hint := integrable_of_bound_of_measurable (contextMarginal D)
    (measurable_kernelDiffSqNorm p phat) 2 fun x ↦
      (abs_of_nonneg (kernelDiffSqNorm_nonneg p phat x)).trans_le (kernelDiffSqNorm_le_two p phat x)
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hint.const_mul C) (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; nlinarith [kernelDiffSqNorm_nonneg p phat x, hC x])

private lemma integral_muDiff_sq_mul_le_of_bound
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p phat : Kernel X A) [IsMarkovKernel p]
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {C : ℝ}
    (hC : ∀ x, kernelDiffSqNorm p phat x ≤ C) :
    ∫ x, (condRealizedReward D p x - μhat x) ^ 2 * kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤
      C * ∫ x, (condRealizedReward D p x - μhat x) ^ 2 ∂(contextMarginal D) := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x ↦
      mul_nonneg (sq_nonneg _) (kernelDiffSqNorm_nonneg p phat x))
    ((memLp_muDiff D p hμhat).integrable_sq.const_mul C) (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; nlinarith [sq_nonneg (condRealizedReward D p x - μhat x), hC x])

omit [MeasurableSingletonClass A] in
private lemma abs_kernelDiffInner_le_of_sum_le_two (p phat : Kernel X A)
    {h : X → A → ℝ} (hBdd : ∀ x a, |h x a| ≤ 2) (x : X) :
    |kernelDiffInner p phat h x| ≤
      2 * Real.sqrt (Fintype.card A : ℝ) * Real.sqrt (kernelDiffSqNorm p phat x) := by
  have hsq : modelSqNorm h x ≤ (2 : ℝ) ^ 2 * (Fintype.card A : ℝ) := calc
    modelSqNorm h x ≤ ∑ _a : A, (2 : ℝ) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
      rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (h x a), hBdd x a]) (hBdd x a)
    _ = (2 : ℝ) ^ 2 * (Fintype.card A : ℝ) := by simp [mul_comm]
  have hsqrt : Real.sqrt (modelSqNorm h x) ≤ 2 * Real.sqrt (Fintype.card A : ℝ) :=
    (Real.sqrt_le_sqrt hsq).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)])
  exact (abs_kernelDiffInner_le p phat h x).trans
    ((mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)).trans_eq (by ring))

section MarkovPerturbation

variable (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
  (p phat : Kernel X A) [IsMarkovKernel p] [IsMarkovKernel phat]

/-- Sharp fourth-to-second propensity moment domination:
$\mathbb{E}[\|p - \hat{p}\|_2^4] \le 2 \mathbb{E}[\|p - \hat{p}\|_2^2]$. -/
theorem integral_kernelDiffSqNorm_sq_le_two :
    ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤
      2 * ∫ x, kernelDiffSqNorm p phat x ∂(contextMarginal D) :=
  integral_kernelDiffSqNorm_sq_le_of_bound D p phat (kernelDiffSqNorm_le_two p phat)

/-- Fourth-to-second propensity moment domination (`Appendix C`, line 981):
$\mathbb{E}[\|p - \hat{p}\|_2^4] \le K \mathbb{E}[\|p - \hat{p}\|_2^2]$. -/
theorem integral_kernelDiffSqNorm_sq_le :
    ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤
      (Fintype.card A : ℝ) * ∫ x, kernelDiffSqNorm p phat x ∂(contextMarginal D) :=
  integral_kernelDiffSqNorm_sq_le_of_bound D p phat (kernelDiffSqNorm_le_card p phat)

/-- Sharp cross-moment domination:
$\mathbb{E}[(\mu - \hat{\mu})^2 \|p - \hat{p}\|_2^2] \le 2 \mathbb{E}[(\mu - \hat{\mu})^2]$. -/
theorem integral_muDiff_sq_mul_kernelDiffSqNorm_le_two
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) :
    ∫ x, (condRealizedReward D p x - μhat x) ^ 2 * kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤
      2 * ∫ x, (condRealizedReward D p x - μhat x) ^ 2 ∂(contextMarginal D) :=
  integral_muDiff_sq_mul_le_of_bound D p phat hμhat (kernelDiffSqNorm_le_two p phat)

/-- Cross-moment domination (`Appendix C`, line 982):
$\mathbb{E}[(\mu - \hat{\mu})^2 \|p - \hat{p}\|_2^2] \le K \mathbb{E}[(\mu - \hat{\mu})^2]$. -/
theorem integral_muDiff_sq_mul_kernelDiffSqNorm_le
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) :
    ∫ x, (condRealizedReward D p x - μhat x) ^ 2 * kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤
      (Fintype.card A : ℝ) * ∫ x, (condRealizedReward D p x - μhat x) ^ 2 ∂(contextMarginal D) :=
  integral_muDiff_sq_mul_le_of_bound D p phat hμhat (kernelDiffSqNorm_le_card p phat)

private lemma abs_approxRLossRisk_sub_sub_excessRisk_le_aux
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g gStar : X → A → ℝ} (hg : IsBoundedMeasurableModel g)
    (hgStar : IsBoundedMeasurableModel gStar) (hStar0 : rLossExcessRiskCanonical D p gStar = 0)
    (hInner : ∀ x, |kernelDiffInner p phat (g + gStar) x| ≤
      2 * Real.sqrt (Fintype.card A : ℝ) * Real.sqrt (kernelDiffSqNorm p phat x)) :
    |approxRLossRisk D p phat μhat g - approxRLossRisk D p phat μhat gStar -
        rLossExcessRisk D p μhat g| ≤ propensityPerturbSharp D p phat μhat g gStar := by
  have hsub := approxRLossRisk_sub_eq_excessRisk_add D p phat hμhat hg hgStar hStar0
  let ν := contextMarginal D; let Np := kernelDiffSqNorm p phat; let Ng := modelSqNorm (g - gStar)
  let dμ := fun x ↦ condRealizedReward D p x - μhat x
  let F := fun x ↦ (kernelDiffInner p phat (g + gStar) x - 2 * dμ x) *
    kernelDiffInner p phat (g - gStar) x
  have hNp_m := measurable_kernelDiffSqNorm p phat
  have hNp_b : ∀ x, |Np x| ≤ 2 := fun x ↦
    (abs_of_nonneg (kernelDiffSqNorm_nonneg p phat x)).trans_le (kernelDiffSqNorm_le_two p phat x)
  have hNp_sq := (memLp_two_of_bound_of_measurable ν hNp_m 2 hNp_b).integrable_sq
  obtain ⟨Md, hMd⟩ := (hg.sub hgStar).exists_bound
  have hNg_m := measurable_modelSqNorm (hg.sub hgStar)
  have hNg_int : Integrable Ng ν :=
    integrable_of_bound_of_measurable ν hNg_m ((Fintype.card A : ℝ) * (max Md 0) ^ 2) fun x ↦ by
      rw [abs_of_nonneg (modelSqNorm_nonneg _ x)]
      calc
        Ng x ≤ ∑ _a : A, (max Md 0) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
          have hb : |(g - gStar) x a| ≤ max Md 0 := (hMd x a).trans (le_max_left Md 0)
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg ((g - gStar) x a), hb]) hb
        _ = (Fintype.card A : ℝ) * (max Md 0) ^ 2 := by simp
  have hv_sq : Integrable (fun x ↦ (Real.sqrt (Ng x)) ^ 2) ν :=
    hNg_int.congr (Filter.Eventually.of_forall fun x ↦ (Real.sq_sqrt (modelSqNorm_nonneg _ x)).symm)
  have hdμ_lp := memLp_muDiff D p hμhat
  have hu₂_ae : AEStronglyMeasurable (fun x ↦ |dμ x| * Real.sqrt (Np x)) ν :=
    hdμ_lp.aestronglyMeasurable.norm.mul hNp_m.sqrt.aestronglyMeasurable
  have hu₂_eq : (fun x ↦ (|dμ x| * Real.sqrt (Np x)) ^ 2) = fun x ↦ dμ x ^ 2 * Np x :=
    funext fun x ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt (kernelDiffSqNorm_nonneg p phat x)]
  have hu₂_sq : Integrable (fun x ↦ (|dμ x| * Real.sqrt (Np x)) ^ 2) ν := by
    rw [hu₂_eq, show (fun x ↦ dμ x ^ 2 * Np x) = fun x ↦ Np x * dμ x ^ 2 from
      funext fun _ ↦ mul_comm _ _]
    exact integrable_mul_of_bound hNp_m.aestronglyMeasurable 2 hNp_b hdμ_lp.integrable_sq
  let cK := 2 * Real.sqrt (Fintype.card A : ℝ)
  have hint1 := integrable_mul_of_sq hNp_m.aestronglyMeasurable hNg_m.sqrt.aestronglyMeasurable
    hNp_sq hv_sq
  have hint2 := integrable_mul_of_sq hu₂_ae hNg_m.sqrt.aestronglyMeasurable hu₂_sq hv_sq
  have hpt : ∀ x, |F x| ≤ cK * (Np x * Real.sqrt (Ng x)) +
      2 * ((|dμ x| * Real.sqrt (Np x)) * Real.sqrt (Ng x)) := fun x ↦ by
    have h1 : |kernelDiffInner p phat (g + gStar) x - 2 * dμ x| ≤
        cK * Real.sqrt (Np x) + 2 * |dμ x| :=
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; exact add_le_add (hInner x) le_rfl)
    calc
      |F x| ≤ (cK * Real.sqrt (Np x) + 2 * |dμ x|) * (Real.sqrt (Np x) * Real.sqrt (Ng x)) :=
          (abs_mul _ _).trans_le
            (mul_le_mul h1 (abs_kernelDiffInner_le p phat (g - gStar) x) (abs_nonneg _)
              (by positivity))
      _ = cK * ((Real.sqrt (Np x) * Real.sqrt (Np x)) * Real.sqrt (Ng x)) +
          2 * ((|dμ x| * Real.sqrt (Np x)) * Real.sqrt (Ng x)) := by ring
      _ = cK * (Np x * Real.sqrt (Ng x)) +
          2 * ((|dμ x| * Real.sqrt (Np x)) * Real.sqrt (Ng x)) := by
          rw [Real.mul_self_sqrt (kernelDiffSqNorm_nonneg p phat x)]
  have hv_eq : ∫ x, (Real.sqrt (Ng x)) ^ 2 ∂ν = ∫ x, Ng x ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ Real.sq_sqrt (modelSqNorm_nonneg _ x))
  have hcs1 := integral_mul_le_sqrt_mul_sqrt hNp_m.aestronglyMeasurable
    hNg_m.sqrt.aestronglyMeasurable hNp_sq hv_sq
  have hcs2 := integral_mul_le_sqrt_mul_sqrt hu₂_ae hNg_m.sqrt.aestronglyMeasurable hu₂_sq hv_sq
  rw [hv_eq] at hcs1 hcs2; rw [hu₂_eq] at hcs2
  rw [show approxRLossRisk D p phat μhat g - approxRLossRisk D p phat μhat gStar -
      rLossExcessRisk D p μhat g = ∫ x, F x ∂ν by linarith, propensityPerturbSharp_def]
  calc
    |∫ x, F x ∂ν| ≤ ∫ x, |F x| ∂ν := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm F
    _ ≤ ∫ x, (cK * (Np x * Real.sqrt (Ng x)) +
          2 * ((|dμ x| * Real.sqrt (Np x)) * Real.sqrt (Ng x))) ∂ν :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((hint1.const_mul cK).add (hint2.const_mul 2)) (Filter.Eventually.of_forall hpt)
    _ = cK * (∫ x, Np x * Real.sqrt (Ng x) ∂ν) +
          2 * ∫ x, (|dμ x| * Real.sqrt (Np x)) * Real.sqrt (Ng x) ∂ν := by
        rw [integral_add (hint1.const_mul cK) (hint2.const_mul 2),
          integral_const_mul, integral_const_mul]
    _ ≤ Real.sqrt (∫ x, Ng x ∂ν) *
          (cK * Real.sqrt (∫ x, Np x ^ 2 ∂ν) + 2 * Real.sqrt (∫ x, dμ x ^ 2 * Np x ∂ν)) :=
        (add_le_add (mul_le_mul_of_nonneg_left hcs1 (by positivity))
          (mul_le_mul_of_nonneg_left hcs2 (by norm_num))).trans_eq (by ring)

/-- Cauchy-Schwarz perturbation bound $\Delta(g, g^*)$ (`Appendix C`, lines 937–955) when
$|g(x, a) + g^*(x, a)| \le 2$ everywhere. -/
theorem abs_approxRLossRisk_sub_sub_excessRisk_le_of_bound
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g gStar : X → A → ℝ} (hg : IsBoundedMeasurableModel g)
    (hgStar : IsBoundedMeasurableModel gStar) (hStar0 : rLossExcessRiskCanonical D p gStar = 0)
    (hSumBdd : ∀ x a, |g x a + gStar x a| ≤ 2) :
    |approxRLossRisk D p phat μhat g - approxRLossRisk D p phat μhat gStar -
        rLossExcessRisk D p μhat g| ≤ propensityPerturbBound D p phat μhat g gStar :=
  (abs_approxRLossRisk_sub_sub_excessRisk_le_aux D p phat hμhat hg hgStar hStar0
    (abs_kernelDiffInner_le_of_sum_le_two p phat hSumBdd)).trans
    (propensityPerturbSharp_le_bound D p phat μhat g gStar)

/-- Sharp perturbation bound for any unit model $g$ and treatment effect model $g^*$ in
$f^* = g^* + h^*$, using $\langle p - \hat{p}, g + g^* \rangle =
\langle p - \hat{p}, g + f^* \rangle$. -/
theorem abs_approxRLossRisk_sub_sub_excessRisk_le_sharp_of_decomp
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g gStar : X → A → ℝ} {hStar : X → ℝ} (hg : IsUnitModel g)
    (hgStar : IsBoundedMeasurableModel gStar) (hDecomp : IsTreatmentEffectDecomp D gStar hStar) :
    |approxRLossRisk D p phat μhat g - approxRLossRisk D p phat μhat gStar -
        rLossExcessRisk D p μhat g| ≤ propensityPerturbSharp D p phat μhat g gStar := by
  refine abs_approxRLossRisk_sub_sub_excessRisk_le_aux D p phat hμhat hg.isBoundedMeasurableModel
    hgStar (rLossExcessRiskCanonical_eq_zero_of_isTreatmentEffectDecomp D p hDecomp) fun x ↦ ?_
  have hshift : g + gStar = fun x' a' ↦ (g x' a' + condMeanReward D x' a') + (-hStar x') := by
    ext x' a'; have hd := (isTreatmentEffectDecomp_iff D gStar hStar).mp hDecomp x' a'
    simp only [Pi.add_apply]; linarith
  rw [hshift, kernelDiffInner_add_const]
  refine abs_kernelDiffInner_le_of_sum_le_two p phat (fun x' a' ↦ ?_) x
  rw [abs_le]; constructor <;> linarith [(hg.mem_Icc x' a').1, (hg.mem_Icc x' a').2,
    condMeanReward_nonneg D x' a', condMeanReward_le_one D x' a']

/-- Perturbation bound $\Delta(g, g^*)$ for any unit model $g$ and decomposition model $g^*$. -/
theorem abs_approxRLossRisk_sub_sub_excessRisk_le_of_decomp
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g gStar : X → A → ℝ} {hStar : X → ℝ} (hg : IsUnitModel g)
    (hgStar : IsBoundedMeasurableModel gStar) (hDecomp : IsTreatmentEffectDecomp D gStar hStar) :
    |approxRLossRisk D p phat μhat g - approxRLossRisk D p phat μhat gStar -
        rLossExcessRisk D p μhat g| ≤ propensityPerturbBound D p phat μhat g gStar :=
  (abs_approxRLossRisk_sub_sub_excessRisk_le_sharp_of_decomp D p phat hμhat hg hgStar hDecomp).trans
    (propensityPerturbSharp_le_bound D p phat μhat g gStar)

/-- Unknown-propensity excess risk upper bound (`Appendix C`, Eq. (16),
):
$\mathcal{E}_p(g) \le \mathcal{E}_{p, \hat{p}}(g) + \Delta(g, g^*)$. -/
theorem excessRisk_le_approxExcessRisk_add_perturb
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g gStar : X → A → ℝ} (hg : IsBoundedMeasurableModel g)
    (hgStar : IsBoundedMeasurableModel gStar) (hStar0 : rLossExcessRiskCanonical D p gStar = 0)
    (hSumBdd : ∀ x a, |g x a + gStar x a| ≤ 2) :
    rLossExcessRisk D p μhat g ≤
      approxRLossExcessRisk D p phat μhat g + propensityPerturbBound D p phat μhat g gStar := by
  linarith [sub_approxRLossRisk_le_approxRLossExcessRisk D p phat μhat g hgStar,
    (abs_le.mp (abs_approxRLossRisk_sub_sub_excessRisk_le_of_bound D p phat hμhat hg hgStar hStar0
      hSumBdd)).1]

/-- Unknown-propensity excess risk upper bound (`Appendix C`, Eq. (16)) for any unit model $g$ and
treatment effect decomposition model $g^*$ (including shifted models outside $[0, 1]$). -/
theorem excessRisk_le_approxExcessRisk_add_perturb_of_decomp
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g gStar : X → A → ℝ} {hStar : X → ℝ} (hg : IsUnitModel g)
    (hgStar : IsBoundedMeasurableModel gStar) (hDecomp : IsTreatmentEffectDecomp D gStar hStar) :
    rLossExcessRisk D p μhat g ≤
      approxRLossExcessRisk D p phat μhat g + propensityPerturbBound D p phat μhat g gStar := by
  linarith [sub_approxRLossRisk_le_approxRLossExcessRisk D p phat μhat g hgStar,
    (abs_le.mp (abs_approxRLossRisk_sub_sub_excessRisk_le_of_decomp D p phat hμhat hg hgStar
      hDecomp)).1]

private lemma excessRisk_le_approxExcessRisk_add_perturb_sharp_of_decomp
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g gStar : X → A → ℝ} {hStar : X → ℝ} (hg : IsUnitModel g)
    (hgStar : IsBoundedMeasurableModel gStar) (hDecomp : IsTreatmentEffectDecomp D gStar hStar) :
    rLossExcessRisk D p μhat g ≤
      approxRLossExcessRisk D p phat μhat g + propensityPerturbSharp D p phat μhat g gStar := by
  linarith [sub_approxRLossRisk_le_approxRLossExcessRisk D p phat μhat g hgStar,
    (abs_le.mp (abs_approxRLossRisk_sub_sub_excessRisk_le_sharp_of_decomp D p phat hμhat hg hgStar
      hDecomp)).1]

end MarkovPerturbation

end PerturbationAndDomination

/-! ### 4. Minimum-Overlap Model-Error Bound -/

section MinimumOverlap

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]
  (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] (p : Kernel X A)

/-- Propensity-aligned true treatment effect model
$g^*(x, a) \coloneqq f^*(x, a) + \sum_{a'} p(a' \mid x)(g(x, a') - f^*(x, a'))$
(`Appendix C`, line 970 with repaired sign `g - f*`). -/
def alignedTrueModel (g : X → A → ℝ) (x : X) (a : A) : ℝ :=
  condMeanReward D x a + ∑ a' : A, (p x).real {a'} * (g x a' - condMeanReward D x a')

/-- Definitional unfolding of `alignedTrueModel`. -/
theorem alignedTrueModel_def (g : X → A → ℝ) (x : X) (a : A) : alignedTrueModel D p g x a =
    condMeanReward D x a + ∑ a' : A, (p x).real {a'} * (g x a' - condMeanReward D x a') := by rfl

/-- Pointwise evaluation of `alignedTrueModel`. -/
@[simp, grind =]
theorem alignedTrueModel_apply (g : X → A → ℝ) (x : X) (a : A) : alignedTrueModel D p g x a =
    condMeanReward D x a + ∑ a' : A, (p x).real {a'} * (g x a' - condMeanReward D x a') := by rfl

/-- `alignedTrueModel D p g` satisfies a treatment effect decomposition $f^* = g^* + h^*$. -/
theorem isTreatmentEffectDecomp_alignedTrueModel (g : X → A → ℝ) :
    IsTreatmentEffectDecomp D (alignedTrueModel D p g)
      (fun x ↦ -(∑ a' : A, (p x).real {a'} * (g x a' - condMeanReward D x a'))) := by
  rw [isTreatmentEffectDecomp_iff]; intro x a; rw [alignedTrueModel_apply]; ring

variable [MeasurableSingletonClass A] [IsMarkovKernel p]

/-- `alignedTrueModel D p g` is bounded and measurable whenever `g` is bounded and measurable. -/
theorem isBoundedMeasurableModel_alignedTrueModel
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) :
    IsBoundedMeasurableModel (alignedTrueModel D p g) := by
  obtain ⟨M, hM⟩ := (hg.sub (isBoundedMeasurableModel_condMeanReward D)).exists_bound
  have hshift : IsBoundedMeasurableModel
      (fun x (_ : A) ↦ ∑ a' : A, (p x).real {a'} * (g x a' - condMeanReward D x a')) := by
    refine (isBoundedMeasurableModel_iff _).mpr ⟨fun _ ↦ Finset.measurable_sum Finset.univ
      fun a' _ ↦ ((p.measurable_coe (measurableSet_singleton a')).ennreal_toReal).mul
        ((hg.measurable a').sub (measurable_condMeanReward D a')), max M 0, fun x _ ↦ ?_⟩
    calc
      |∑ a' : A, (p x).real {a'} * (g x a' - condMeanReward D x a')|
        ≤ ∑ a' : A, (p x).real {a'} * max M 0 := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun a' _ ↦ by
            rw [abs_mul, abs_of_nonneg measureReal_nonneg]
            exact mul_le_mul_of_nonneg_left ((hM x a').trans (le_max_left M 0)) measureReal_nonneg)
      _ = max M 0 := by rw [← Finset.sum_mul, sum_measureReal_singleton p x, one_mul]
  exact (isBoundedMeasurableModel_condMeanReward D).add hshift

/-- Propensity-expectation alignment (`Appendix C`, line 970):
$\sum_a p(a \mid x) g^*(x, a) = \sum_a p(a \mid x) g(x, a)$. -/
theorem sum_mul_alignedTrueModel_eq (g : X → A → ℝ) (x : X) :
    ∑ a : A, (p x).real {a} * alignedTrueModel D p g x a = ∑ a : A, (p x).real {a} * g x a := by
  simp_rw [alignedTrueModel_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_measureReal_singleton p x, one_mul, mul_sub, Finset.sum_sub_distrib]; ring

/-- `alignedTrueModel D p g` has zero canonical $R$-loss excess risk. -/
theorem rLossExcessRiskCanonical_alignedTrueModel_eq_zero (g : X → A → ℝ) :
    rLossExcessRiskCanonical D p (alignedTrueModel D p g) = 0 :=
  rLossExcessRiskCanonical_eq_zero_of_isTreatmentEffectDecomp D p
    (isTreatmentEffectDecomp_alignedTrueModel D p g)

/-- Minimum-overlap model-error bound (`Appendix C`, Eq. (17), ):
if $p(a \mid x) \ge \eta > 0$ everywhere, then
$\mathbb{E}_{x \sim D_{\mathcal{X}}}[\|g(x) - g^*_{\mathrm{aligned}}(x)\|_2^2] \le
\mathcal{E}_p(g) / \eta$. -/
theorem integral_sqNorm_sub_alignedTrueModel_le {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g)
    {η : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a}) :
    ∫ x, modelSqNorm (g - alignedTrueModel D p g) x ∂(contextMarginal D) ≤
      rLossExcessRiskCanonical D p g / η := by
  have hgf := hg.sub (isBoundedMeasurableModel_condMeanReward D)
  let B := 2 * hgf.exists_bound.choose
  have hc_bdd : ∀ x a, |centeredModel p (g - condMeanReward D) x a| ≤ B :=
    fun x a ↦ abs_centeredModel_le p (g - condMeanReward D) x a (hgf.exists_bound.choose_spec x)
  have hint_P := (memLp_two_of_bound_of_measurable (inducedDataDist D p)
    (hgf.measurable_centeredModel p) B fun z ↦ hc_bdd z.1 z.2.1).integrable_sq
  have hint_rhs : Integrable (fun x ↦ ∑ a : A, (p x).real {a} *
      (centeredModel p (g - condMeanReward D) x a) ^ 2) (contextMarginal D) :=
    integrable_finsetSum Finset.univ fun a _ ↦
      integrable_of_bound_of_measurable (contextMarginal D)
        (((p.measurable_coe (measurableSet_singleton a)).ennreal_toReal).mul
          ((hgf.measurable_centeredModel_apply p a).pow_const 2)) (B ^ 2) fun x ↦ by
        rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sq_nonneg _)]
        have hc := hc_bdd x a
        have hsq : (centeredModel p (g - condMeanReward D) x a) ^ 2 ≤ B ^ 2 := by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (centeredModel p (g - condMeanReward D) x a)]) hc
        exact (mul_le_mul (by simp : (p x).real {a} ≤ 1) hsq (sq_nonneg _) zero_le_one).trans_eq
          (one_mul _)
  rw [le_div_iff₀ hη_pos, mul_comm, ← integral_const_mul, rLossExcessRiskCanonical_def,
    integral_inducedDataDist_fst_snd D p
      (g := fun x a ↦ (centeredModel p (g - condMeanReward D) x a) ^ 2) hint_P]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg hη_pos.le (modelSqNorm_nonneg _ x)) hint_rhs
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [modelSqNorm_apply, Finset.mul_sum]; refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [show (g - alignedTrueModel D p g) x a = centeredModel p (g - condMeanReward D) x a by
    simp only [Pi.sub_apply, alignedTrueModel_apply, centeredModel_apply]; ring]
  exact mul_le_mul_of_nonneg_right (hOverlap x a) (sq_nonneg _)

end MinimumOverlap

/-! ### 5. Self-Bounding Inequality, Regime Cases 1 & 2, and Overlap Scaling -/

section SelfBoundingAndOverlapScaling

private lemma self_bounding_cases {E Eapprox M : ℝ}
    (hE : 0 ≤ E) (hM : 0 ≤ M) (hSelf : E ≤ Eapprox + Real.sqrt (M * E)) :
    (Real.sqrt M ≤ Real.sqrt E / 2 → E ≤ 2 * Eapprox) ∧
      (Real.sqrt E / 2 < Real.sqrt M → E < 4 * M) ∧ E ≤ max (2 * Eapprox) (4 * M) := by
  have hc1 : Real.sqrt M ≤ Real.sqrt E / 2 → E ≤ 2 * Eapprox := fun h1 ↦ by
    have hmul : Real.sqrt (M * E) ≤ E / 2 := (Real.sqrt_mul hM E).trans_le
      ((mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg E)).trans_eq
        (by rw [div_mul_eq_mul_div, Real.mul_self_sqrt hE]))
    linarith
  have hc2 : Real.sqrt E / 2 < Real.sqrt M → E < 4 * M := fun h2 ↦ by
    have hsq : (Real.sqrt E) ^ 2 < (2 * Real.sqrt M) ^ 2 := by
      nlinarith [Real.sqrt_nonneg E, Real.sqrt_nonneg M]
    rw [Real.sq_sqrt hE, mul_pow, Real.sq_sqrt hM] at hsq; linarith
  refine ⟨hc1, hc2, ?_⟩
  rcases le_or_gt (Real.sqrt M) (Real.sqrt E / 2) with h | h
  · exact (hc1 h).trans (le_max_left _ _)
  · exact (hc2 h).le.trans (le_max_right _ _)

/-- Cube-root overlap scaling (`Appendix C`, lines 1009–1012): when $\eta = c_\eta \theta^{1/3}$
($c_\eta, \theta > 0$), $256 K^2 \theta / \eta = (256 / c_\eta) K^2 \theta^{2/3}$ and
$256 K \theta / \eta = (256 / c_\eta) K \theta^{2/3}$. -/
theorem overlap_cube_root_scaling {K θ cη η : ℝ}
    (hθ_pos : 0 < θ) (hcη_pos : 0 < cη) (hη : η = cη * θ ^ ((1 : ℝ) / 3)) :
    256 * K ^ 2 * θ / η = (256 / cη) * K ^ 2 * θ ^ ((2 : ℝ) / 3) ∧
      256 * K * θ / η = (256 / cη) * K * θ ^ ((2 : ℝ) / 3) := by
  have hθ_split : θ ^ ((2 : ℝ) / 3) * θ ^ ((1 : ℝ) / 3) = θ := by
    rw [← Real.rpow_add hθ_pos]; norm_num
  have hη_ne : η ≠ 0 := hη ▸ mul_ne_zero hcη_pos.ne' (Real.rpow_pos_of_pos hθ_pos _).ne'
  have hcη_ne : cη ≠ 0 := hcη_pos.ne'
  have hgen : ∀ a : ℝ, 256 * a * θ / η = (256 / cη) * a * θ ^ ((2 : ℝ) / 3) := fun a ↦ by
    rw [div_eq_iff hη_ne, hη]
    calc
      256 * a * θ = (256 / cη * cη) * a * (θ ^ ((2 : ℝ) / 3) * θ ^ ((1 : ℝ) / 3)) := by
        rw [div_mul_cancel₀ _ hcη_ne, hθ_split]
      _ = 256 / cη * a * θ ^ ((2 : ℝ) / 3) * (cη * θ ^ ((1 : ℝ) / 3)) := by ring
  exact ⟨hgen (K ^ 2), hgen K⟩

section BanditSelfBounding

variable {X : Type*} [MeasurableSpace X] {A : Type*} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A]

private lemma rLossExcessRisk_nonneg_of_memLp
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D]
    (p : Kernel X A) [IsMarkovKernel p] {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D))
    {g : X → A → ℝ} (hg : IsBoundedMeasurableModel g) : 0 ≤ rLossExcessRisk D p μhat g :=
  (rLossExcessRisk_eq_canonical D p hμhat hg) ▸ rLossExcessRiskCanonical_nonneg D p g

private lemma perturbSharp_aligned_le_of_rates
    (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] [Nonempty A]
    (p phat : Kernel X A) [IsMarkovKernel p]
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {η R : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a}) (hR_nn : 0 ≤ R)
    (hp_rate : ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤ R)
    (hμ_rate : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
      kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ R) :
    propensityPerturbSharp D p phat μhat g (alignedTrueModel D p g) ≤
      Real.sqrt (16 * (Fintype.card A : ℝ) * R * rLossExcessRisk D p μhat g / η) := by
  let K : ℝ := Fintype.card A; let E : ℝ := rLossExcessRisk D p μhat g
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr (Fintype.card_pos (α := A))
  have hsqrtK : (1 : ℝ) ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hK1
  have hE_eq := rLossExcessRisk_eq_canonical D p hμhat hg.isBoundedMeasurableModel
  have hE_nn : 0 ≤ E := rLossExcessRisk_nonneg_of_memLp D p hμhat hg.isBoundedMeasurableModel
  have hs_g := Real.sqrt_le_sqrt (hE_eq ▸
    integral_sqNorm_sub_alignedTrueModel_le D p hg.isBoundedMeasurableModel hη_pos hOverlap)
  have hprod : propensityPerturbSharp D p phat μhat g (alignedTrueModel D p g) ≤
      Real.sqrt (E / η) * (4 * Real.sqrt K * Real.sqrt R) := by
    rw [propensityPerturbSharp_def]
    exact (mul_le_mul hs_g (add_le_add
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp_rate) (by positivity))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hμ_rate) (by norm_num)))
      (by positivity) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg R]) (Real.sqrt_nonneg _))
  refine hprod.trans_eq ((Real.sqrt_sq (by positivity)).symm.trans (congrArg Real.sqrt ?_))
  calc
    (Real.sqrt (E / η) * (4 * Real.sqrt K * Real.sqrt R)) ^ 2
      = 16 * (Real.sqrt K) ^ 2 * (Real.sqrt R) ^ 2 * (Real.sqrt (E / η)) ^ 2 := by ring
    _ = 16 * K * R * E / η := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hR_nn,
        Real.sq_sqrt (div_nonneg hE_nn hη_pos.le)]; ring

variable (D : Measure (X × (A → unitInterval))) [IsProbabilityMeasure D] [Nonempty A]
  (p phat : Kernel X A) [IsMarkovKernel p] [IsMarkovKernel phat]

private lemma excessRisk_le_approxExcessRisk_add_sqrt_of_rates
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {η R C : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a})
    (hCR : 16 * (Fintype.card A : ℝ) * R ≤ C)
    (hp_rate : ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤ R)
    (hμ_rate : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
      kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ R) :
    rLossExcessRisk D p μhat g ≤ approxRLossExcessRisk D p phat μhat g +
      Real.sqrt (C * rLossExcessRisk D p μhat g / η) := by
  have hR_nn : 0 ≤ R := (integral_nonneg fun _ ↦ sq_nonneg _).trans hp_rate
  have hE_nn := rLossExcessRisk_nonneg_of_memLp D p hμhat hg.isBoundedMeasurableModel
  refine (excessRisk_le_approxExcessRisk_add_perturb_sharp_of_decomp D p phat hμhat hg
    (isBoundedMeasurableModel_alignedTrueModel D p hg.isBoundedMeasurableModel)
    (isTreatmentEffectDecomp_alignedTrueModel D p g)).trans (add_le_add le_rfl
    ((perturbSharp_aligned_le_of_rates D p phat hμhat hg hη_pos hOverlap hR_nn hp_rate
      hμ_rate).trans (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCR hE_nn) hη_pos.le))))

/-- Tightened self-bounding inequality (`Appendix C`, lines 976–987 with sharp constant $16$ and
exact $K^2$ factor under $\le K\theta$ fourth/cross-moment bounds). -/
theorem excessRisk_le_approxExcessRisk_add_sqrt_tight
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {η θ : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a})
    (hp_rate : ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤ (Fintype.card A : ℝ) * θ)
    (hμ_rate : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
      kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ (Fintype.card A : ℝ) * θ) :
    rLossExcessRisk D p μhat g ≤ approxRLossExcessRisk D p phat μhat g +
      Real.sqrt (16 * (Fintype.card A : ℝ) ^ 2 * θ * rLossExcessRisk D p μhat g / η) :=
  excessRisk_le_approxExcessRisk_add_sqrt_of_rates D p phat hμhat hg hη_pos hOverlap
    (by linarith) hp_rate hμ_rate

/-- Self-bounding inequality with $C_3 = 64$ and exact $K^2$ factor (`Appendix C`, lines 976–988)
under fourth and cross-moment bounds $\le K\theta$. -/
theorem excessRisk_le_approxExcessRisk_add_sqrt_K_sq
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {η θ : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a})
    (hp_rate : ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤ (Fintype.card A : ℝ) * θ)
    (hμ_rate : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
      kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ (Fintype.card A : ℝ) * θ) :
    rLossExcessRisk D p μhat g ≤ approxRLossExcessRisk D p phat μhat g +
      Real.sqrt (64 * (Fintype.card A : ℝ) ^ 2 * θ * rLossExcessRisk D p μhat g / η) := by
  have hKθ : 0 ≤ (Fintype.card A : ℝ) * θ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hp_rate
  exact excessRisk_le_approxExcessRisk_add_sqrt_of_rates D p phat hμhat hg hη_pos hOverlap
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]) hp_rate hμ_rate

/-- Self-bounding inequality with linear $K$ and $C_3 = 64$ under $K$-free fourth and cross-moment
bounds $\le \theta$. -/
theorem excessRisk_le_approxExcessRisk_add_sqrt_linear_K
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {η θ : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a})
    (hp_rate : ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤ θ)
    (hμ_rate : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
      kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ θ) :
    rLossExcessRisk D p μhat g ≤ approxRLossExcessRisk D p phat μhat g +
      Real.sqrt (64 * (Fintype.card A : ℝ) * θ * rLossExcessRisk D p μhat g / η) := by
  have hθ : 0 ≤ θ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hp_rate
  exact excessRisk_le_approxExcessRisk_add_sqrt_of_rates D p phat hμhat hg hη_pos hOverlap
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]) hp_rate hμ_rate

/-- Self-bounding inequality with linear $K$ and $C_3 = 64$ directly from second-moment nuisance
MSE bounds $\mathbb{E}[\|p - \hat{p}\|_2^2] \le \theta$ and $\mathbb{E}[(\mu - \hat{\mu})^2] \le
\theta$ (via $\|p - \hat{p}\|_2^2 \le 2$). -/
theorem excessRisk_le_approxExcessRisk_add_sqrt_of_mse
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {η θ : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a})
    (hp_mse : ∫ x, kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ θ)
    (hμ_mse : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 ∂(contextMarginal D) ≤ θ) :
    rLossExcessRisk D p μhat g ≤ approxRLossExcessRisk D p phat μhat g +
      Real.sqrt (64 * (Fintype.card A : ℝ) * θ * rLossExcessRisk D p μhat g / η) := by
  have hθ : 0 ≤ θ := (integral_nonneg fun x ↦ kernelDiffSqNorm_nonneg p phat x).trans hp_mse
  exact excessRisk_le_approxExcessRisk_add_sqrt_of_rates (R := 2 * θ) D p phat hμhat hg hη_pos
    hOverlap (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)])
    ((integral_kernelDiffSqNorm_sq_le_two D p phat).trans (by linarith))
    ((integral_muDiff_sq_mul_kernelDiffSqNorm_le_two D p phat hμhat).trans (by linarith))

/-- Regime Cases 1 & 2 and unconditional excess risk bound (`Appendix C`, lines 990–1007) under
fourth and cross-moment nuisance bounds $\le K\theta$ ($C_3 = 64$, exact $K^2$ factor). -/
theorem excessRisk_cases_K_sq
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {η θ : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a})
    (hp_rate : ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) ≤ (Fintype.card A : ℝ) * θ)
    (hμ_rate : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
      kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ (Fintype.card A : ℝ) * θ) :
    (Real.sqrt (64 * (Fintype.card A : ℝ) ^ 2 * θ / η) ≤
        Real.sqrt (rLossExcessRisk D p μhat g) / 2 →
      rLossExcessRisk D p μhat g ≤ 2 * approxRLossExcessRisk D p phat μhat g) ∧
    (Real.sqrt (rLossExcessRisk D p μhat g) / 2 <
        Real.sqrt (64 * (Fintype.card A : ℝ) ^ 2 * θ / η) →
      rLossExcessRisk D p μhat g < 256 * (Fintype.card A : ℝ) ^ 2 * θ / η) ∧
    rLossExcessRisk D p μhat g ≤
      max (2 * approxRLossExcessRisk D p phat μhat g)
        (256 * (Fintype.card A : ℝ) ^ 2 * θ / η) := by
  have hKθ : 0 ≤ (Fintype.card A : ℝ) * θ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hp_rate
  have hM_nn : 0 ≤ 64 * (Fintype.card A : ℝ) ^ 2 * θ / η :=
    div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]) hη_pos.le
  have hE_nn := rLossExcessRisk_nonneg_of_memLp D p hμhat hg.isBoundedMeasurableModel
  have hself := excessRisk_le_approxExcessRisk_add_sqrt_K_sq D p phat hμhat hg hη_pos hOverlap
    hp_rate hμ_rate
  rw [show 64 * (Fintype.card A : ℝ) ^ 2 * θ * rLossExcessRisk D p μhat g / η =
    (64 * (Fintype.card A : ℝ) ^ 2 * θ / η) * rLossExcessRisk D p μhat g by ring] at hself
  have hcases := self_bounding_cases hE_nn hM_nn hself
  rwa [show 4 * (64 * (Fintype.card A : ℝ) ^ 2 * θ / η) =
    256 * (Fintype.card A : ℝ) ^ 2 * θ / η by ring] at hcases

/-- Regime Cases 1 & 2 and unconditional excess risk bound (`Appendix C`, lines 990–1007) with
linear $K$ ($C_3 = 64$) under second-moment nuisance MSE bounds $\le \theta$. -/
theorem excessRisk_cases_of_mse
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {η θ : ℝ} (hη_pos : 0 < η) (hOverlap : ∀ x a, η ≤ (p x).real {a})
    (hp_mse : ∫ x, kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ θ)
    (hμ_mse : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 ∂(contextMarginal D) ≤ θ) :
    (Real.sqrt (64 * (Fintype.card A : ℝ) * θ / η) ≤
        Real.sqrt (rLossExcessRisk D p μhat g) / 2 →
      rLossExcessRisk D p μhat g ≤ 2 * approxRLossExcessRisk D p phat μhat g) ∧
    (Real.sqrt (rLossExcessRisk D p μhat g) / 2 <
        Real.sqrt (64 * (Fintype.card A : ℝ) * θ / η) →
      rLossExcessRisk D p μhat g < 256 * (Fintype.card A : ℝ) * θ / η) ∧
    rLossExcessRisk D p μhat g ≤
      max (2 * approxRLossExcessRisk D p phat μhat g)
        (256 * (Fintype.card A : ℝ) * θ / η) := by
  have hθ : 0 ≤ θ := (integral_nonneg fun x ↦ kernelDiffSqNorm_nonneg p phat x).trans hp_mse
  have hM_nn : 0 ≤ 64 * (Fintype.card A : ℝ) * θ / η := by positivity
  have hE_nn := rLossExcessRisk_nonneg_of_memLp D p hμhat hg.isBoundedMeasurableModel
  have hself := excessRisk_le_approxExcessRisk_add_sqrt_of_mse D p phat hμhat hg hη_pos hOverlap
    hp_mse hμ_mse
  rw [show 64 * (Fintype.card A : ℝ) * θ * rLossExcessRisk D p μhat g / η =
    (64 * (Fintype.card A : ℝ) * θ / η) * rLossExcessRisk D p μhat g by ring] at hself
  have hcases := self_bounding_cases hE_nn hM_nn hself
  rwa [show 4 * (64 * (Fintype.card A : ℝ) * θ / η) =
    256 * (Fintype.card A : ℝ) * θ / η by ring] at hcases

/-- Excess risk bound under cube-root overlap $\eta = c_\eta \theta^{1/3}$ and second-moment
nuisance MSE bounds $\le \theta$, recovering $\mathcal{O}(K \theta^{2/3})$ (`Appendix C`, line
1011). -/
theorem excessRisk_le_max_cube_root_overlap
    {μhat : X → ℝ} (hμhat : MemLp μhat 2 (contextMarginal D)) {g : X → A → ℝ} (hg : IsUnitModel g)
    {θ cη η : ℝ} (hθ_pos : 0 < θ) (hcη_pos : 0 < cη) (hη : η = cη * θ ^ ((1 : ℝ) / 3))
    (hOverlap : ∀ x a, η ≤ (p x).real {a})
    (hp_mse : ∫ x, kernelDiffSqNorm p phat x ∂(contextMarginal D) ≤ θ)
    (hμ_mse : ∫ x, (condRealizedReward D p x - μhat x) ^ 2 ∂(contextMarginal D) ≤ θ) :
    rLossExcessRisk D p μhat g ≤
      max (2 * approxRLossExcessRisk D p phat μhat g)
        ((256 / cη) * (Fintype.card A : ℝ) * θ ^ ((2 : ℝ) / 3)) := by
  have hη_pos : 0 < η := hη ▸ mul_pos hcη_pos (Real.rpow_pos_of_pos hθ_pos _)
  have hm := (excessRisk_cases_of_mse D p phat hμhat hg hη_pos hOverlap hp_mse hμ_mse).2.2
  rwa [(overlap_cube_root_scaling hθ_pos hcη_pos hη).2] at hm

end BanditSelfBounding

end SelfBoundingAndOverlapScaling

/-! ### 6. Verified Appendix C Source Discrepancy Counterexamples -/

section AppendixCErrata

private lemma condMeanReward_dirac_zero (a : Bool) :
    condMeanReward (Measure.dirac ((), fun _ : Bool ↦ (0 : unitInterval))) () a = 0 := by
  let D : Measure (Unit × (Bool → unitInterval)) := Measure.dirac ((), fun _ ↦ 0)
  have hm : Measurable (fun xr : Unit × (Bool → unitInterval) ↦ (xr.2 a : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply a).comp measurable_snd)
  have hck := Measure.integral_condKernel (integrable_of_bound_of_measurable D hm 1 fun xr ↦
    (abs_of_nonneg (unitInterval.nonneg (xr.2 a))).trans_le (unitInterval.le_one (xr.2 a)))
  rw [show D.fst = Measure.dirac () from Measure.map_dirac' measurable_fst _,
    integral_dirac, integral_dirac] at hck
  simpa [condMeanReward_def, D] using hck

/-- Erratum witness for `Appendix C`, line 970 (`arXiv:2203.16668v1`): the reversed-sign shift
$f^* + \mathbb{E}_p[f^* - g]$ fails $\mathbb{E}_p[g^*] = \mathbb{E}_p[g]$, whereas
`alignedTrueModel` with $g - f^*$ succeeds. -/
theorem erratum_appendix_c_aligned_sign :
    ∃ (D : Measure (Unit × (Bool → unitInterval))) (_ : IsProbabilityMeasure D)
      (p : Kernel Unit Bool) (_ : IsMarkovKernel p) (g : Unit → Bool → ℝ),
      IsUnitModel g ∧
      (∑ a : Bool, (p ()).real {a} * (condMeanReward D () a +
          ∑ a' : Bool, (p ()).real {a'} * (condMeanReward D () a' - g () a')) ≠
        ∑ a : Bool, (p ()).real {a} * g () a) ∧
      (∑ a : Bool, (p ()).real {a} * alignedTrueModel D p g () a =
        ∑ a : Bool, (p ()).real {a} * g () a) := by
  let D : Measure (Unit × (Bool → unitInterval)) := Measure.dirac ((), fun _ ↦ 0)
  let p : Kernel Unit Bool := Kernel.const Unit (Measure.dirac true)
  let g : Unit → Bool → ℝ := fun _ _ ↦ 1
  refine ⟨D, inferInstance, p, inferInstance, g,
    (isUnitModel_iff g).mpr ⟨fun _ ↦ measurable_const, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩, ?_,
    sum_mul_alignedTrueModel_eq D p g ()⟩
  have hf : ∀ a : Bool, condMeanReward D () a = 0 := condMeanReward_dirac_zero
  have hp_t : (p ()).real {true} = 1 := by simp [p, Measure.real]
  have hp_f : (p ()).real {false} = 0 := by simp [p, Measure.real]
  simp only [Fintype.sum_bool, hf, g, hp_t, hp_f]; norm_num

/-- Erratum witness for `Appendix C`, line 941 (`arXiv:2203.16668v1`): omitting the $^{1/2}$
exponent on $\mathbb{E}[\|p(x) - \hat{p}(x)\|_2^4]$ violates the perturbation bound on a genuine
bandit instance. -/
theorem erratum_appendix_c_missing_sqrt_exponent :
    ∃ (D : Measure (Unit × (Bool → unitInterval))) (_ : IsProbabilityMeasure D)
      (p phat : Kernel Unit Bool) (_ : IsMarkovKernel p) (_ : IsMarkovKernel phat)
      (μhat : Unit → ℝ) (g gStar : Unit → Bool → ℝ),
      MemLp μhat 2 (contextMarginal D) ∧ IsUnitModel g ∧ gStar = condMeanReward D ∧
      2 * Real.sqrt (Fintype.card Bool : ℝ) *
          Real.sqrt (∫ x, modelSqNorm (g - gStar) x ∂(contextMarginal D)) *
          (∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D)) +
        2 * Real.sqrt (∫ x, modelSqNorm (g - gStar) x ∂(contextMarginal D)) *
          Real.sqrt (∫ x, (condRealizedReward D p x - μhat x) ^ 2 *
            kernelDiffSqNorm p phat x ∂(contextMarginal D)) <
        |approxRLossRisk D p phat μhat g - approxRLossRisk D p phat μhat gStar -
          rLossExcessRisk D p μhat g| := by
  let D : Measure (Unit × (Bool → unitInterval)) := Measure.dirac ((), fun _ ↦ 0)
  let ν : Measure Bool := ENNReal.ofReal (9 / 10 : ℝ) • Measure.dirac true +
    ENNReal.ofReal (1 / 10 : ℝ) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩; simp only [ν, add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let p : Kernel Unit Bool := Kernel.const Unit (Measure.dirac true)
  let phat : Kernel Unit Bool := Kernel.const Unit ν
  let g : Unit → Bool → ℝ := fun _ a ↦ Bool.rec 0 1 a
  have hg_unit : IsUnitModel g :=
    (isUnitModel_iff g).mpr ⟨fun _ ↦ measurable_const, fun _ a ↦ by cases a <;> simp [g]⟩
  refine ⟨D, inferInstance, p, phat, inferInstance, inferInstance, 0, g, condMeanReward D,
    MemLp.zero, hg_unit, rfl, ?_⟩
  have hcm : contextMarginal D = Measure.dirac () := by
    rw [contextMarginal_def]; exact Measure.map_dirac' measurable_fst _
  have hf : ∀ x a, condMeanReward D x a = 0 := fun x a ↦ by
    cases x; exact condMeanReward_dirac_zero a
  have hp_t : (p ()).real {true} = 1 := by simp [p, Measure.real]
  have hp_f : (p ()).real {false} = 0 := by simp [p, Measure.real]
  have hdir : ∀ b c : Bool, Measure.dirac b ({c} : Set Bool) = if c = b then 1 else 0 :=
    fun b c ↦ by cases b <;> cases c <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hph_t : (phat ()).real {true} = 9 / 10 := by
    simp only [phat, Kernel.const_apply, ν, Measure.real, add_apply, smul_apply, hdir, reduceIte,
      Bool.true_eq_false, smul_eq_mul, mul_one, mul_zero, add_zero]
    exact ENNReal.toReal_ofReal (by norm_num)
  have hph_f : (phat ()).real {false} = 1 / 10 := by
    simp only [phat, Kernel.const_apply, ν, Measure.real, add_apply, smul_apply, hdir, reduceIte,
      Bool.false_eq_true, smul_eq_mul, mul_one, mul_zero, zero_add]
    exact ENNReal.toReal_ofReal (by norm_num)
  have hsub := approxRLossRisk_sub_eq_excessRisk_add D p phat (μhat := 0) MemLp.zero
    hg_unit.isBoundedMeasurableModel (isBoundedMeasurableModel_condMeanReward D)
    (rLossExcessRiskCanonical_self D p)
  have hint_val : ∫ x, (kernelDiffInner p phat (g + condMeanReward D) x -
      2 * (condRealizedReward D p x - (0 : Unit → ℝ) x)) *
      kernelDiffInner p phat (g - condMeanReward D) x ∂(contextMarginal D) = 1 / 100 := by
    rw [hcm, integral_dirac]
    simp only [kernelDiffInner_apply, Fintype.sum_bool, condRealizedReward_apply,
      Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hf, hp_t, hp_f, hph_t, hph_f, g]; norm_num
  have hlhs : |approxRLossRisk D p phat 0 g - approxRLossRisk D p phat 0 (condMeanReward D) -
      rLossExcessRisk D p 0 g| = 1 / 100 := by
    rw [show approxRLossRisk D p phat 0 g - approxRLossRisk D p phat 0 (condMeanReward D) -
      rLossExcessRisk D p 0 g = 1 / 100 by linarith]; norm_num
  have hmsq : ∫ x, modelSqNorm (g - condMeanReward D) x ∂(contextMarginal D) = 1 := by
    rw [hcm, integral_dirac, modelSqNorm_apply, Fintype.sum_bool]; simp [g, hf]
  have hksq : ∫ x, kernelDiffSqNorm p phat x ^ 2 ∂(contextMarginal D) = 1 / 2500 := by
    rw [hcm, integral_dirac, kernelDiffSqNorm_apply, Fintype.sum_bool, hp_t, hp_f, hph_t, hph_f]
    norm_num
  have hμsq : ∫ x, (condRealizedReward D p x - (0 : Unit → ℝ) x) ^ 2 *
      kernelDiffSqNorm p phat x ∂(contextMarginal D) = 0 := by
    rw [hcm, integral_dirac, condRealizedReward_apply, Fintype.sum_bool]; simp [hf]
  rw [hlhs, hmsq, hksq, hμsq, show (Fintype.card Bool : ℝ) = 2 by norm_num, Real.sqrt_one,
    Real.sqrt_zero]
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Erratum witness for `Appendix C`, line 986 (`arXiv:2203.16668v1`): for $K \ge 2$ and
$\theta, \eta, E > 0$, substituting $4\sqrt{K}$ and $2\sqrt{K\theta}$ gives
$\sqrt{64 K^2 \theta E / \eta} > \sqrt{64 K \theta E / \eta}$. -/
theorem erratum_appendix_c_K_sq_factor {K : ℕ} (hK : 2 ≤ K) {θ η E : ℝ}
    (hθ : 0 < θ) (hη : 0 < η) (hE : 0 < E) :
    4 * Real.sqrt (K : ℝ) * Real.sqrt (E / η) *
        (Real.sqrt ((K : ℝ) * θ) + Real.sqrt ((K : ℝ) * θ)) =
      Real.sqrt (64 * (K : ℝ) ^ 2 * θ * E / η) ∧
      Real.sqrt (64 * (K : ℝ) * θ * E / η) < Real.sqrt (64 * (K : ℝ) ^ 2 * θ * E / η) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK_gt1 : (1 : ℝ) < (K : ℝ) := by exact_mod_cast (show 1 < K by omega)
  refine ⟨?_, Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right ?_ hη)⟩
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * Real.sqrt (K : ℝ) * Real.sqrt (E / η) *
      (Real.sqrt ((K : ℝ) * θ) + Real.sqrt ((K : ℝ) * θ)))]
    refine congrArg Real.sqrt ?_
    calc
      (4 * Real.sqrt (K : ℝ) * Real.sqrt (E / η) *
          (Real.sqrt ((K : ℝ) * θ) + Real.sqrt ((K : ℝ) * θ))) ^ 2
        = 64 * (Real.sqrt (K : ℝ)) ^ 2 * (Real.sqrt ((K : ℝ) * θ)) ^ 2 *
            (Real.sqrt (E / η)) ^ 2 := by ring
      _ = 64 * (K : ℝ) ^ 2 * θ * E / η := by
        rw [Real.sq_sqrt hK_pos.le, Real.sq_sqrt (mul_nonneg hK_pos.le hθ.le),
          Real.sq_sqrt (div_nonneg hE.le hη.le)]; ring
  · linarith [mul_lt_mul_of_pos_right hK_gt1 (by positivity : 0 < 64 * (K : ℝ) * θ * E)]

end AppendixCErrata

end Papers.arxiv_2203_16668
