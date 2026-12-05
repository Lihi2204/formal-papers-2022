module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cai, Zhuoran Yang, Zhaoran Wang,
   "Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable
   Sample Efficiency", arXiv:2204.09787 (v1), https://arxiv.org/abs/2204.09787. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09787.EstEq
public import Papers.arxiv_2204_09787.Projection
public import Papers.arxiv_2204_09787.LinearBridge
public import Papers.arxiv_2204_09787.HilbertPinelis

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Empirical Risk, Algorithm 1 Online Process, and RKHS Martingale Concentration

This module formalizes the empirical observation-triple distribution $\hat{\mathcal{D}}^k_{h,a,a'}$,
empirical minimax risk $L^k(\theta)$, confidence set $\Theta_k$, the online interaction carrier
`Algorithm1Run` for Algorithm 1, and the RKHS-valued martingale concentration proof
of `Lemma \ref{event-lemma}`, from Cai, Yang, and Wang (`arXiv:2204.09787v1`), under standard Lean
axioms.

## Main declarations

* `EpisodicPOMDP.empTripleMeasure`, `EpisodicPOMDP.empiricalRisk`, `EpisodicPOMDP.confidenceSet`:
  empirical triple distribution, minimax risk $L^k(\theta)$, and confidence set $\Theta_k$.
* `EpisodicPOMDP.empiricalRisk_le_of_projDensity`,
  `EpisodicPOMDP.l1_vOp_projDensity_sub_le_empiricalRisk`,
  `EpisodicPOMDP.empiricalRisk_thetaStar_le`: duality bounds and true-parameter risk bound.
* `EpisodicPOMDP.Algorithm1Run`, `EpisodicPOMDP.Algorithm1Run.mixingPi`,
  `EpisodicPOMDP.obsTripleMix_mixingPi_eq`: online run structure and uniform mixing density.
* `EpisodicPOMDP.rkhsMartingale`, `EpisodicPOMDP.martingale_rkhsMartingale`,
  `EpisodicPOMDP.norm_rkhsMartingale_step_le`, `EpisodicPOMDP.rkhs_concentration_single`,
  `EpisodicPOMDP.goodEvent`, `EpisodicPOMDP.lemma_event`: RKHS martingale and `event-lemma`.

## Source correspondence

* `body.tex` §3.3;
  `appendix.tex` §E.2 (`Lemma \ref{event-lemma}`, ) & §F.3.
* Note (`appendix.tex:1343-1358`): we index the RKHS martingale from $\mathcal{M}_0 = 0$ and
  apply Pinelis's inequality with deterministic step bounds
  $\|\mathcal{M}_{i+1} - \mathcal{M}_i\| \le 2/k$ (see `PinelisCounterexample.lean` for why
  pathwise quadratic variation is insufficient).
-/

public section

noncomputable section

open MeasureTheory Filter Finset Set Matrix
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2204_09787

namespace EpisodicPOMDP

/-! ### Empirical Observation-Triple Measure -/

section EmpiricalMeasure

variable {O A Ω : Type*} [MeasurableSpace O]

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_measure_aux {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (s : Finset ι) (μ : ι → Measure α) {f : α → E}
    (hf : ∀ i ∈ s, Integrable f (μ i)) : Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure_aux {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (μ : ι → Measure α)
    {f : α → E} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure_aux s μ fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Empirical distribution $\hat{\mathcal{D}}^k_{h, a, a'} = \frac{1}{k} \sum_{i=0}^{k-1}
\delta_{Y_{i, h, a, a'}}$ on $\mathcal{O}^3$. -/
def empTripleMeasure (sample : ℕ → ℕ → A → A → Ω → O × O × O)
    (k h : ℕ) (a a' : A) (ω : Ω) : Measure (O × O × O) :=
  (k : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range k, Measure.dirac (sample i h a a' ω)

/-- Definitional equation for `EpisodicPOMDP.empTripleMeasure`. -/
theorem empTripleMeasure_def (sample : ℕ → ℕ → A → A → Ω → O × O × O)
    (k h : ℕ) (a a' : A) (ω : Ω) :
    empTripleMeasure sample k h a a' ω =
      (k : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range k, Measure.dirac (sample i h a a' ω) := by rfl

/-- For `0 < k`, `empTripleMeasure` is a probability measure on `O × O × O`. -/
theorem isProbabilityMeasure_empTripleMeasure (sample : ℕ → ℕ → A → A → Ω → O × O × O)
    {k : ℕ} (hk : 0 < k) (h : ℕ) (a a' : A) (ω : Ω) :
    IsProbabilityMeasure (empTripleMeasure sample k h a a' ω) :=
  ⟨by
    rw [empTripleMeasure_def, smul_apply, smul_eq_mul, measure_finset_sum_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k)⟩

/-- For any `k : ℕ`, `empTripleMeasure` is a finite measure on `O × O × O`. -/
theorem isFiniteMeasure_empTripleMeasure (sample : ℕ → ℕ → A → A → Ω → O × O × O)
    (k h : ℕ) (a a' : A) (ω : Ω) :
    IsFiniteMeasure (empTripleMeasure sample k h a a' ω) := by
  cases k with
  | zero =>
    rw [show empTripleMeasure sample 0 h a a' ω = 0 by simp [empTripleMeasure_def]]; infer_instance
  | succ m =>
    have _ := isProbabilityMeasure_empTripleMeasure sample (Nat.succ_pos m) h a a' ω
    infer_instance

/-- Bochner integral of a strongly measurable function against `empTripleMeasure`. -/
theorem integral_empTripleMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (sample : ℕ → ℕ → A → A → Ω → O × O × O) (k h : ℕ) (a a' : A) (ω : Ω)
    {f : O × O × O → E} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂(empTripleMeasure sample k h a a' ω) =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, f (sample i h a a' ω) := by
  rw [empTripleMeasure_def, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finset_sum_measure_aux _ _ fun i _ ↦ integrable_dirac' hf eNorm_lt_top]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ integral_dirac' f (sample i h a a' ω) hf)

/-- Real-valued integral of a measurable function against `empTripleMeasure`. -/
theorem integral_empTripleMeasure_real (sample : ℕ → ℕ → A → A → Ω → O × O × O)
    (k h : ℕ) (a a' : A) (ω : Ω) {f : O × O × O → ℝ} (hf : Measurable f) :
    ∫ x, f x ∂(empTripleMeasure sample k h a a' ω) =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, f (sample i h a a' ω) := by
  simpa only [smul_eq_mul] using integral_empTripleMeasure sample k h a a' ω hf.stronglyMeasurable

end EmpiricalMeasure

/-! ### Empirical Risk $L^k(\theta)$ and Confidence Set $\Theta_k$ -/

section EmpiricalRisk

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  (M : EpisodicPOMDP S O A Θ) {ds do_ : ℕ}

private lemma integrable_mul_of_bdd {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  (hg.norm.const_mul |B|).mono' (hf.aestronglyMeasurable.mul hg.1) (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hB x).trans (le_abs_self B)) (abs_nonneg _))

private lemma measurable_fOp_aux {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {f : O × O × O → ℝ} (hf : Measurable f) : Measurable (M.fOp A2 θ h a f) := by
  rw [show M.fOp A2 θ h a f = fun x ↦ ∫ o₁, ∫ o₂, f (x.1, o₁, o₂) *
      M.bridgeKernelB A2 θ h a x.2.1 o₁ o₂ ∂M.μO ∂M.μO from funext (M.fOp_apply A2 θ h a f)]
  have h1 : Measurable (fun q : ((O × O × O) × O) × O ↦
      f (q.1.1.1, q.1.2, q.2) * M.bridgeKernelB A2 θ h a q.1.1.2.1 q.1.2 q.2) :=
    (hf.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      ((M.measurable_bridgeKernelB A2 θ h a).comp
        ((measurable_fst.comp (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable.stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma measurable_vOp_aux {A1 : M.HasLinearApprox ds do_}
    (A2 : M.HasInvertibleEmission A1) (θ : Θ) (h : ℕ) (a : A)
    {ρ : O × O × O → ℝ} (hρ : Measurable ρ) : Measurable (M.vOp A2 θ h a ρ) := by
  rw [show M.vOp A2 θ h a ρ = fun x ↦ ∫ o_h, ∫ o_next,
      M.bridgeKernelB A2 θ h a o_h x.2.1 x.2.2 * ρ (x.1, o_h, o_next) ∂M.μO ∂M.μO from
    funext (M.vOp_apply A2 θ h a ρ)]
  have h1 : Measurable (fun q : ((O × O × O) × O) × O ↦
      M.bridgeKernelB A2 θ h a q.1.2 q.1.1.2.1 q.1.1.2.2 * ρ (q.1.1.1, q.1.2, q.2)) :=
    ((M.measurable_bridgeKernelB A2 θ h a).comp
      ((measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))).mul
      (hρ.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  exact h1.stronglyMeasurable.integral_prod_right'.measurable.stronglyMeasurable
    |>.integral_prod_right'.measurable

private lemma continuous_sum_aux {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x from
      funext fun x ↦ Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

variable [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
  [OpensMeasurableSpace (O × O × O)]

private lemma integrable_projS (A1 : M.HasLinearApprox ds do_) (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] (f : O × O × O → ℝ) :
    Integrable (M.projS A1 A3 f) P := by
  have hcont : Continuous (M.projS A1 A3 f) := by
    rw [show M.projS A1 A3 f = fun x ↦ ∑ i, ∑ j, (M.gramG A1 A3.k)⁻¹ i j *
        ⟪M.embedK A3.k (A1.φ i),
          RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) x 1⟫_ℝ *
        (∫ y', A1.φ j y' * f y' ∂(M.μO.prod (M.μO.prod M.μO))) from funext fun x ↦ by
      rw [M.projS_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      rw [M.embedK_def, RKHS.inner_kernelMeanEmbed_kerFun (M.integrable_phi_smul_kerFun A1 A3 i) x]
      exact integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)]
    exact continuous_sum_aux Finset.univ _ fun i _ ↦ continuous_sum_aux Finset.univ _ fun j _ ↦
      (continuous_const.mul (continuous_const.inner (RKHS.continuous_kerFun_one A3.cont_k))).mul
        continuous_const
  let C : ℝ := ∑ i : Fin do_, ∑ j : Fin do_,
    |(M.gramG A1 A3.k)⁻¹ i j| * |∫ y', A1.φ j y' * f y' ∂(M.μO.prod (M.μO.prod M.μO))|
  refine (integrable_const C).mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, M.projS_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
  rw [abs_mul, abs_mul]
  have hphi := integrable_of_integral_eq_one (A1.φ_integral i)
  have hmul : Integrable (fun y ↦ A3.k x y * A1.φ i y) (M.μO.prod (M.μO.prod M.μO)) :=
    integrable_mul_of_bdd (A3.cont_k.comp (continuous_const.prodMk continuous_id)).measurable
      (A3.abs_k_le_one x) hphi
  have hk_le : |∫ y, A1.φ i y * A3.k x y ∂(M.μO.prod (M.μO.prod M.μO))| ≤ 1 := by
    rw [show (fun y ↦ A1.φ i y * A3.k x y) = fun y ↦ A3.k x y * A1.φ i y from
      funext fun y ↦ mul_comm _ _]
    calc |∫ y, A3.k x y * A1.φ i y ∂(M.μO.prod (M.μO.prod M.μO))|
        ≤ ∫ y, |A3.k x y * A1.φ i y| ∂(M.μO.prod (M.μO.prod M.μO)) := abs_integral_le_integral_abs
      _ ≤ ∫ y, A1.φ i y ∂(M.μO.prod (M.μO.prod M.μO)) := integral_mono hmul.abs hphi fun y ↦ by
          rw [abs_mul, abs_of_nonneg (A1.φ_nonneg i y)]
          exact mul_le_of_le_one_left (A1.φ_nonneg i y) (A3.abs_k_le_one x y)
      _ = 1 := A1.φ_integral i
  calc |(M.gramG A1 A3.k)⁻¹ i j| *
        |∫ y, A1.φ i y * A3.k x y ∂(M.μO.prod (M.μO.prod M.μO))| *
        |∫ y', A1.φ j y' * f y' ∂(M.μO.prod (M.μO.prod M.μO))|
      ≤ |(M.gramG A1 A3.k)⁻¹ i j| * 1 *
        |∫ y', A1.φ j y' * f y' ∂(M.μO.prod (M.μO.prod M.μO))| := by gcongr
    _ = _ := by ring

/-- Duality rewriting of the empirical minimax objective in terms of $\hat{\rho}$ and
$\mathbb{V}^\theta_{h, a'}$. -/
theorem integral_projS_fOp_sub_eq_vOp (A1 : M.HasLinearApprox ds do_)
    (A2 : M.HasInvertibleEmission A1) (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] (θ : Θ) (h : ℕ) (a' : A)
    {f : O × O × O → ℝ} (hf_meas : Measurable f) {B : ℝ} (hf_bdd : ∀ y, |f y| ≤ B) :
    ∫ x, (M.projS A1 A3 (M.fOp A2 θ h a' f) x - M.projS A1 A3 f x) ∂P =
      ∫ x, f x * (M.vOp A2 θ h a' (M.projDensity A1 A3 P) x -
        M.projDensity A1 A3 P x) ∂M.muO3 := by
  let ρhat := M.projDensity A1 A3 P
  have hρ_meas : Measurable ρhat := M.measurable_projDensity A1 A3 P
  have hρ_int : Integrable ρhat M.muO3 := by rw [M.muO3_def]; exact M.integrable_projDensity A1 A3 P
  have hv_int := (M.vOp_l1_norm_le A2 θ h a' hρ_meas hρ_int).1
  calc ∫ x, (M.projS A1 A3 (M.fOp A2 θ h a' f) x - M.projS A1 A3 f x) ∂P
      = ∫ x, M.projS A1 A3 (M.fOp A2 θ h a' f) x ∂P - ∫ x, M.projS A1 A3 f x ∂P :=
        integral_sub (M.integrable_projS A1 A3 P _) (M.integrable_projS A1 A3 P _)
    _ = ∫ x, M.fOp A2 θ h a' f x * ρhat x ∂M.muO3 - ∫ x, f x * ρhat x ∂M.muO3 := by
        rw [M.muO3_def, M.lemma_proj_conjugate A1 A3 P (M.measurable_fOp_aux A2 θ h a' hf_meas)
            (M.fOp_abs_le A2 θ h a' hf_meas hf_bdd),
          M.lemma_proj_conjugate A1 A3 P hf_meas hf_bdd]
    _ = ∫ x, f x * M.vOp A2 θ h a' ρhat x ∂M.muO3 - ∫ x, f x * ρhat x ∂M.muO3 := by
        rw [← M.integral_mul_vOp_eq_fOp A2 θ h a' hf_meas hf_bdd hρ_meas hρ_int]
    _ = ∫ x, f x * (M.vOp A2 θ h a' ρhat x - ρhat x) ∂M.muO3 := by
        rw [← integral_sub (integrable_mul_of_bdd hf_meas hf_bdd hv_int)
          (integrable_mul_of_bdd hf_meas hf_bdd hρ_int)]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

private lemma abs_integral_projS_fOp_sub_le (A1 : M.HasLinearApprox ds do_)
    (A2 : M.HasInvertibleEmission A1) (A3 : M.HasRKHSKernel A1)
    (P : Measure (O × O × O)) [IsFiniteMeasure P] (θ : Θ) (h : ℕ) (a' : A)
    {f : O × O × O → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ y, |f y| ≤ 1) :
    |∫ x, (M.projS A1 A3 (M.fOp A2 θ h a' f) x - M.projS A1 A3 f x) ∂P| ≤
      ∫ x, |M.vOp A2 θ h a' (M.projDensity A1 A3 P) x - M.projDensity A1 A3 P x| ∂M.muO3 := by
  let ρhat := M.projDensity A1 A3 P
  have hρ_int : Integrable ρhat M.muO3 := by rw [M.muO3_def]; exact M.integrable_projDensity A1 A3 P
  have hdiff_int :=
    (M.vOp_l1_norm_le A2 θ h a' (M.measurable_projDensity A1 A3 P) hρ_int).1.sub hρ_int
  rw [M.integral_projS_fOp_sub_eq_vOp A1 A2 A3 P θ h a' hf_meas hf_bdd]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (integrable_mul_of_bdd hf_meas hf_bdd hdiff_int).abs hdiff_int.abs fun x ↦ ?_)
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hf_bdd x)

/-- Empirical minimax risk $L(\theta)$ (`\eqref{risk}`). -/
def empiricalRisk (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1)
    (A3 : M.HasRKHSKernel A1) (Dhat : ℕ → A → A → Measure (O × O × O)) (θ : Θ) : ℝ :=
  ⨆ f : {f : O × O × O → ℝ // Measurable f ∧ ∀ y, |f y| ≤ 1},
    ⨆ h ∈ Finset.Icc 2 M.H, ⨆ a : A, ⨆ a' : A,
      ∫ x, (M.projS A1 A3 (M.fOp A2 θ h a' f.1) x - M.projS A1 A3 f.1 x) ∂(Dhat h a a')

/-- Definitional equation for `EpisodicPOMDP.empiricalRisk`. -/
theorem empiricalRisk_def (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1)
    (A3 : M.HasRKHSKernel A1) (Dhat : ℕ → A → A → Measure (O × O × O)) (θ : Θ) :
    M.empiricalRisk A1 A2 A3 Dhat θ =
      ⨆ f : {f : O × O × O → ℝ // Measurable f ∧ ∀ y, |f y| ≤ 1},
        ⨆ h ∈ Finset.Icc 2 M.H, ⨆ a : A, ⨆ a' : A,
          ∫ x, (M.projS A1 A3 (M.fOp A2 θ h a' f.1) x - M.projS A1 A3 f.1 x) ∂(Dhat h a a') := by
  rfl

/-- Confidence set $\Theta_k = \{\theta \in \Theta : L^k(\theta) \le \beta \cdot k^{-1/2}\}$
(`\eqref{csdef}`). -/
def confidenceSet (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1)
    (A3 : M.HasRKHSKernel A1) (Dhat : ℕ → A → A → Measure (O × O × O)) (β : ℝ) (k : ℕ) : Set Θ :=
  {θ : Θ | M.empiricalRisk A1 A2 A3 Dhat θ ≤ β * (k : ℝ) ^ (-(1 / 2 : ℝ))}

/-- Definitional equation for `EpisodicPOMDP.confidenceSet`. -/
theorem confidenceSet_def (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1)
    (A3 : M.HasRKHSKernel A1) (Dhat : ℕ → A → A → Measure (O × O × O)) (β : ℝ) (k : ℕ) :
    M.confidenceSet A1 A2 A3 Dhat β k =
      {θ : Θ | M.empiricalRisk A1 A2 A3 Dhat θ ≤ β * (k : ℝ) ^ (-(1 / 2 : ℝ))} := by rfl

@[simp, grind =]
theorem mem_confidenceSet_iff (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1)
    (A3 : M.HasRKHSKernel A1) (Dhat : ℕ → A → A → Measure (O × O × O))
    (β : ℝ) (k : ℕ) (θ : Θ) :
    θ ∈ M.confidenceSet A1 A2 A3 Dhat β k ↔
      M.empiricalRisk A1 A2 A3 Dhat θ ≤ β * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
  Iff.rfl

variable [Nonempty A]

/-- Upper bound on `empiricalRisk` from the $L^1$ residual
$\|\mathbb{V}^\theta_{h, a'} \hat{\rho}_{h, a, a'} - \hat{\rho}_{h, a, a'}\|_1$. -/
theorem empiricalRisk_le_of_projDensity (A1 : M.HasLinearApprox ds do_)
    (A2 : M.HasInvertibleEmission A1) (A3 : M.HasRKHSKernel A1)
    (Dhat : ℕ → A → A → Measure (O × O × O))
    (hfin : ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A, IsFiniteMeasure (Dhat h a a'))
    (θ : Θ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A,
      ∫ x, |M.vOp A2 θ h a' (M.projDensity A1 A3 (Dhat h a a')) x -
        M.projDensity A1 A3 (Dhat h a a') x| ∂M.muO3 ≤ c) :
    M.empiricalRisk A1 A2 A3 Dhat θ ≤ c := by
  rw [M.empiricalRisk_def]
  have : Nonempty {f : O × O × O → ℝ // Measurable f ∧ ∀ y, |f y| ≤ 1} :=
    ⟨⟨0, measurable_const, fun _ ↦ by simp⟩⟩
  refine ciSup_le fun f ↦ ciSup_le fun h ↦ ?_
  by_cases hh : h ∈ Finset.Icc 2 M.H
  · rw [ciSup_pos hh]; refine ciSup_le fun a ↦ ciSup_le fun a' ↦ ?_
    have := hfin h hh a a'
    exact (le_abs_self _).trans
      ((M.abs_integral_projS_fOp_sub_le A1 A2 A3 (Dhat h a a') θ h a' f.2.1 f.2.2).trans
        (hbound h hh a a'))
  · simp [hh, hc]

variable [Finite A]

/-- Lower bound on `empiricalRisk` by the $L^1$ residual
$\|\mathbb{V}^\theta_{h, a'} \hat{\rho}_{h, a, a'} - \hat{\rho}_{h, a, a'}\|_1$ at every
$(h, a, a') \in \{2, \dots, H\} \times \mathcal{A}^2$. -/
theorem l1_vOp_projDensity_sub_le_empiricalRisk (A1 : M.HasLinearApprox ds do_)
    (A2 : M.HasInvertibleEmission A1) (A3 : M.HasRKHSKernel A1)
    (Dhat : ℕ → A → A → Measure (O × O × O))
    (hfin : ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A, IsFiniteMeasure (Dhat h a a'))
    (θ : Θ) {h : ℕ} (hh : h ∈ Finset.Icc 2 M.H) (a a' : A) :
    ∫ x, |M.vOp A2 θ h a' (M.projDensity A1 A3 (Dhat h a a')) x -
      M.projDensity A1 A3 (Dhat h a a') x| ∂M.muO3 ≤ M.empiricalRisk A1 A2 A3 Dhat θ := by
  let _ := Fintype.ofFinite A
  let F (f : {f : O × O × O → ℝ // Measurable f ∧ ∀ y, |f y| ≤ 1}) (h' : ℕ) (a₁ a₂ : A) : ℝ :=
    ∫ x, (M.projS A1 A3 (M.fOp A2 θ h' a₂ f.1) x - M.projS A1 A3 f.1 x) ∂(Dhat h' a₁ a₂)
  let term (h' : ℕ) (a₁ a₂ : A) : ℝ :=
    ∫ x, |M.vOp A2 θ h' a₂ (M.projDensity A1 A3 (Dhat h' a₁ a₂)) x -
      M.projDensity A1 A3 (Dhat h' a₁ a₂) x| ∂M.muO3
  let B : ℝ := ∑ h' ∈ Finset.Icc 2 M.H, ∑ a₁ : A, ∑ a₂ : A, term h' a₁ a₂
  have hnn : ∀ h' a₁ a₂, 0 ≤ term h' a₁ a₂ := fun _ _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hnn _ _ _
  have hF_le : ∀ f h', (⨆ (_ : h' ∈ Finset.Icc 2 M.H), ⨆ a₁ : A, ⨆ a₂ : A, F f h' a₁ a₂) ≤ B := by
    intro f h'; by_cases hh' : h' ∈ Finset.Icc 2 M.H
    · rw [ciSup_pos hh']; refine ciSup_le fun a₁ ↦ ciSup_le fun a₂ ↦ ?_
      have := hfin h' hh' a₁ a₂
      refine (le_abs_self _).trans
        ((M.abs_integral_projS_fOp_sub_le A1 A2 A3 (Dhat h' a₁ a₂) θ h' a₂ f.2.1 f.2.2).trans ?_)
      exact ((Finset.single_le_sum (f := term h' a₁) (fun _ _ ↦ hnn _ _ _)
          (Finset.mem_univ a₂)).trans
        (Finset.single_le_sum (f := fun y ↦ ∑ x, term h' y x)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _ _) (Finset.mem_univ a₁))).trans
        (Finset.single_le_sum (f := fun h'' ↦ ∑ y, ∑ x, term h'' y x)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hnn _ _ _) hh')
    · simp [hh', hB_nn]
  have hbdd_f : BddAbove (Set.range fun f ↦ ⨆ h' ∈ Finset.Icc 2 M.H, ⨆ a₁, ⨆ a₂, F f h' a₁ a₂) :=
    ⟨B, by rintro _ ⟨f, rfl⟩; exact ciSup_le (hF_le f)⟩
  let diff : O × O × O → ℝ := fun x ↦
    M.vOp A2 θ h a' (M.projDensity A1 A3 (Dhat h a a')) x - M.projDensity A1 A3 (Dhat h a a') x
  let f₀ : {f : O × O × O → ℝ // Measurable f ∧ ∀ y, |f y| ≤ 1} :=
    ⟨fun x ↦ if 0 ≤ diff x then (1 : ℝ) else -1,
      Measurable.ite (measurableSet_le measurable_const
        ((M.measurable_vOp_aux A2 θ h a' (M.measurable_projDensity A1 A3 _)).sub
          (M.measurable_projDensity A1 A3 _))) measurable_const measurable_const,
      fun y ↦ by dsimp; split_ifs <;> norm_num⟩
  have := hfin h hh a a'
  have hval : term h a a' = F f₀ h a a' := by
    rw [show F f₀ h a a' = ∫ x, f₀.1 x * diff x ∂M.muO3 from
      M.integral_projS_fOp_sub_eq_vOp A1 A2 A3 (Dhat h a a') θ h a' f₀.2.1 f₀.2.2]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [f₀]; split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h0), neg_one_mul]
  have hle3 : (⨆ a₁, ⨆ a₂, F f₀ h a₁ a₂) ≤ ⨆ h' ∈ Finset.Icc 2 M.H, ⨆ a₁, ⨆ a₂, F f₀ h' a₁ a₂ := by
    rw [← ciSup_pos (f := fun _ : h ∈ Finset.Icc 2 M.H ↦ ⨆ a₁, ⨆ a₂, F f₀ h a₁ a₂) hh]
    exact le_ciSup ⟨B, by rintro _ ⟨h', rfl⟩; exact hF_le f₀ h'⟩ h
  rw [show (∫ x, |M.vOp A2 θ h a' (M.projDensity A1 A3 (Dhat h a a')) x -
        M.projDensity A1 A3 (Dhat h a a') x| ∂M.muO3) = term h a a' from rfl,
    hval, M.empiricalRisk_def]
  exact (((le_ciSup (Set.finite_range _).bddAbove a').trans
    (le_ciSup (f := fun a₁ ↦ ⨆ a₂, F f₀ h a₁ a₂) (Set.finite_range _).bddAbove a)).trans
    hle3).trans (le_ciSup hbdd_f f₀)

/-- True-parameter empirical risk bound (`appendix.tex:987-1025`): if each projected density
$\hat{\rho}_{h, a, a'}$ approximates $\rho^{\theta^*, \overline{\pi}}_{h, a, a'}$ within
$\varepsilon \ge 0$ in $L^1(\mu_{\mathcal{O}}^3)$, then
$L(\theta^*) \le (\gamma + 1)\varepsilon$. -/
theorem empiricalRisk_thetaStar_le [MeasurableSingletonClass A]
    (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1) (A3 : M.HasRKHSKernel A1)
    (Dhat : ℕ → A → A → Measure (O × O × O))
    (hfin : ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A, IsFiniteMeasure (Dhat h a a'))
    (πbar : MixingPolicy O A) {eps : ℝ} (heps : 0 ≤ eps)
    (hbound : ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A,
      ∫ x, |M.projDensity A1 A3 (Dhat h a a') x -
        M.obsTripleMix M.thetaStar πbar h a a' x| ∂M.muO3 ≤ eps) :
    M.empiricalRisk A1 A2 A3 Dhat M.thetaStar ≤ (A2.γ + 1) * eps := by
  rw [M.empiricalRisk_def]
  have hprod_nn : 0 ≤ (A2.γ + 1) * eps := mul_nonneg (add_nonneg A2.γ_pos.le zero_le_one) heps
  have : Nonempty {f : O × O × O → ℝ // Measurable f ∧ ∀ y, |f y| ≤ 1} :=
    ⟨⟨0, measurable_const, fun _ ↦ by simp⟩⟩
  refine ciSup_le fun f ↦ ciSup_le fun h ↦ ?_
  by_cases hh : h ∈ Finset.Icc 2 M.H
  · rw [ciSup_pos hh]; refine ciSup_le fun a ↦ ciSup_le fun a' ↦ ?_
    have := hfin h hh a a'
    obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hh
    let ρhat := M.projDensity A1 A3 (Dhat h a a')
    let ρ := M.obsTripleMix M.thetaStar πbar h a a'
    let g : O × O × O → ℝ := fun x ↦ M.fOp A2 M.thetaStar h a' f.1 x - f.1 x
    have hg_meas : Measurable g := (M.measurable_fOp_aux A2 M.thetaStar h a' f.2.1).sub f.2.1
    have hg_bdd : ∀ x, |g x| ≤ A2.γ + 1 := fun x ↦
      (abs_sub _ _).trans (add_le_add (M.fOp_abs_le A2 M.thetaStar h a' f.2.1 f.2.2 x) (f.2.2 x))
        |>.trans_eq (by ring)
    have hρhat_int : Integrable ρhat M.muO3 := by
      rw [M.muO3_def]; exact M.integrable_projDensity A1 A3 (Dhat h a a')
    have hρ_int : Integrable ρ M.muO3 := M.integrable_obsTripleMix A1 h2 hle a a' πbar
    have heq : ∫ x, (M.projS A1 A3 (M.fOp A2 M.thetaStar h a' f.1) x -
          M.projS A1 A3 f.1 x) ∂(Dhat h a a') = ∫ x, g x * (ρhat x - ρ x) ∂M.muO3 := by
      calc ∫ x, (M.projS A1 A3 (M.fOp A2 M.thetaStar h a' f.1) x -
              M.projS A1 A3 f.1 x) ∂(Dhat h a a')
          = ∫ x, M.projS A1 A3 (M.fOp A2 M.thetaStar h a' f.1) x ∂(Dhat h a a') -
              ∫ x, M.projS A1 A3 f.1 x ∂(Dhat h a a') :=
            integral_sub (M.integrable_projS A1 A3 _ _) (M.integrable_projS A1 A3 _ _)
        _ = ∫ x, M.fOp A2 M.thetaStar h a' f.1 x * ρhat x ∂M.muO3 -
              ∫ x, f.1 x * ρhat x ∂M.muO3 := by
            rw [M.muO3_def, M.lemma_proj_conjugate A1 A3 _
                (M.measurable_fOp_aux A2 M.thetaStar h a' f.2.1)
                (M.fOp_abs_le A2 M.thetaStar h a' f.2.1 f.2.2),
              M.lemma_proj_conjugate A1 A3 _ f.2.1 f.2.2]
        _ = ∫ x, g x * ρhat x ∂M.muO3 := by
            rw [← integral_sub
              (integrable_mul_of_bdd (M.measurable_fOp_aux A2 M.thetaStar h a' f.2.1)
                (M.fOp_abs_le A2 M.thetaStar h a' f.2.1 f.2.2) hρhat_int)
              (integrable_mul_of_bdd f.2.1 f.2.2 hρhat_int)]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [g]; ring)
        _ = ∫ x, g x * ρhat x ∂M.muO3 - ∫ x, g x * ρ x ∂M.muO3 := by
            rw [M.lemma_esteq_g A2 M.thetaStar h2 hle a a' πbar f.2.1 f.2.2, sub_zero]
        _ = ∫ x, g x * (ρhat x - ρ x) ∂M.muO3 := by
            rw [← integral_sub (integrable_mul_of_bdd hg_meas hg_bdd hρhat_int)
              (integrable_mul_of_bdd hg_meas hg_bdd hρ_int)]
            exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [heq]
    calc ∫ x, g x * (ρhat x - ρ x) ∂M.muO3
        ≤ ∫ x, (A2.γ + 1) * |ρhat x - ρ x| ∂M.muO3 :=
          integral_mono (integrable_mul_of_bdd hg_meas hg_bdd (hρhat_int.sub hρ_int))
            ((hρhat_int.sub hρ_int).abs.const_mul (A2.γ + 1)) fun x ↦ (le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg_bdd x) (abs_nonneg _))
      _ = (A2.γ + 1) * ∫ x, |ρhat x - ρ x| ∂M.muO3 := integral_const_mul _ _
      _ ≤ (A2.γ + 1) * eps :=
          mul_le_mul_of_nonneg_left (hbound h hh a a') (add_nonneg A2.γ_pos.le zero_le_one)
  · simp [hh, hprod_nn]

end EmpiricalRisk

/-! ### Online Exploration Process (`Algorithm 1`) and Mixing Policies -/

section MixingDensity

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

/-- Deterministic policy mixing density reduces to `obsTripleDet`. -/
theorem obsTripleMix_toMixing (M : EpisodicPOMDP S O A Θ) (θ : Θ) (π : DetPolicy O A)
    (h : ℕ) (a a' : A) (x : O × O × O) :
    M.obsTripleMix θ π.toMixing h a a' x = M.obsTripleDet θ π h a a' x := by
  classical
  rw [M.obsTripleMix_apply, DetPolicy.toMixing_def, tsum_eq_single π]
  · simp
  · intro π' hne; simp [PMF.pure_apply, hne]

/-- Density expansion for a uniform mixing policy $\mathrm{mixing}\{\pi_0, \dots, \pi_{k-1}\}$. -/
theorem obsTripleMix_uniformMixingPolicy (M : EpisodicPOMDP S O A Θ) (θ : Θ)
    {k : ℕ} (hk : 0 < k) (πs : Fin k → DetPolicy O A) (h : ℕ) (a a' : A) (x : O × O × O) :
    M.obsTripleMix θ (uniformMixingPolicy hk πs) h a a' x =
      (k : ℝ)⁻¹ * ∑ i : Fin k, M.obsTripleDet θ (πs i) h a a' x := by
  classical
  rw [M.obsTripleMix_apply]
  have hpmf : ∀ π : DetPolicy O A,
      (uniformMixingPolicy hk πs π).toReal =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ πs i = π), (k : ℝ)⁻¹ := fun π ↦ by
    rw [uniformMixingPolicy_def, PMF.map_apply, tsum_fintype]
    simp only [PMF.ofFintype_apply]
    have hsum_enn : (∑ b : Fin k, if π = πs b then (k : ℝ≥0∞)⁻¹ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ πs i = π), (k : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : πs i = π
      · simp [hi]
      · simp [hi, Ne.symm hi]
    rw [hsum_enn,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hk.ne'))]
    simp [ENNReal.toReal_inv]
  have hsupp : Function.support (fun π : DetPolicy O A ↦
      (uniformMixingPolicy hk πs π).toReal * M.obsTripleDet θ π h a a' x) ⊆
      (Finset.univ.image πs : Set (DetPolicy O A)) := by
    intro π hπ; by_contra hnot
    have hfilt : Finset.univ.filter (fun i : Fin k ↦ πs i = π) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ heq ↦
        hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩))
    have hzero : (uniformMixingPolicy hk πs π).toReal = 0 := by rw [hpmf, hfilt]; simp
    simp [hzero] at hπ
  rw [tsum_eq_sum (s := Finset.univ.image πs) (fun π hπ ↦ by
    by_contra hne; exact hπ (hsupp hne))]
  calc ∑ π ∈ Finset.univ.image πs,
        (uniformMixingPolicy hk πs π).toReal * M.obsTripleDet θ π h a a' x
      = ∑ π ∈ Finset.univ.image πs,
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ πs i = π),
            (k : ℝ)⁻¹ * M.obsTripleDet θ (πs i) h a a' x := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [hpmf, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i : Fin k, (k : ℝ)⁻¹ * M.obsTripleDet θ (πs i) h a a' x :=
        Finset.sum_fiberwise_of_maps_to
          (fun i _ ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) _
    _ = (k : ℝ)⁻¹ * ∑ i : Fin k, M.obsTripleDet θ (πs i) h a a' x := (Finset.mul_sum _ _ _).symm

end MixingDensity

section Algorithm1

variable {S O A Θ : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]

/-- Online run of **Algorithm 1** (, `body.tex:438-530`) over $K \ge 1$ iterations
with confidence level $\beta > 0$ on a filtered probability space $(\Omega, \mathcal{F},
\mathbb{P}, \{\mathcal{U}_j\}_{j \ge 0})$. -/
structure Algorithm1Run [Fintype A] [Nonempty A]
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)]
    (M : EpisodicPOMDP S O A Θ) {ds do_ : ℕ}
    (A1 : M.HasLinearApprox ds do_) (A2 : M.HasInvertibleEmission A1)
    (A3 : M.HasRKHSKernel A1) (Ω : Type*) [mΩ : MeasurableSpace Ω] where
  /-- Number of iterations $K \ge 1$. -/
  K : ℕ
  /-- Positivity $0 < K$. -/
  K_pos : 0 < K
  /-- Confidence radius constant $\beta > 0$. -/
  β : ℝ
  /-- Positivity $0 < \beta$. -/
  β_pos : 0 < β
  /-- Underlying probability measure $\mathbb{P}$ on $\Omega$. -/
  ℙ : Measure Ω
  /-- $\mathbb{P}$ is a probability measure. -/
  prob : IsProbabilityMeasure ℙ
  /-- Data filtration $\{\mathcal{U}_j\}_{j \ge 0}$. -/
  ℱ : Filtration ℕ mΩ
  /-- Observation triple $(o_{h-1}, o_h, o_{h+1})$ collected in round $i + 1$ for $(h, a, a')$. -/
  sample : ℕ → ℕ → A → A → Ω → O × O × O
  /-- Round-$(i + 1)$ samples are $\mathcal{U}_{i+1}$-measurable. -/
  measurable_sample : ∀ i h a a', Measurable[ℱ (i + 1)] (sample i h a a')
  /-- Exploration policies $\pi_0, \pi_1, \dots$ ($\pi_0$ fixed; $\pi_k$ chosen in round $k$). -/
  pi : ℕ → Ω → DetPolicy O A
  /-- Optimistic model parameter $\theta_k$ selected in round $k \ge 1$. -/
  theta : ℕ → Ω → Θ
  /-- Deterministic initialization $\pi_0$ is independent of $\omega$. -/
  pi_zero_const : ∀ ω₁ ω₂, pi 0 ω₁ = pi 0 ω₂
  /-- Adaptedness of conditional expectations under $\rho^{\theta^*, \pi_i}_{h, a, a'}$ to
  $\mathcal{U}_i$. -/
  obsTripleMeasure_adapted : ∀ i h a a', ∀ (g : O × O × O → ℝ),
    Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
    Measurable[ℱ i] (fun ω ↦
      ∫ y, g y ∂(M.obsTripleMeasure M.thetaStar (pi i ω).toMixing h a a'))
  /-- Exact conditional-law identity of Algorithm 1: conditioned on $\mathcal{U}_i$, the
  round-$(i + 1)$ sample follows $\rho^{\theta^*, \pi_i}_{h, a, a'}$. -/
  condLaw : ∀ i < K, ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A,
    ∀ (s : Set Ω), MeasurableSet[ℱ i] s →
    ∀ (g : O × O × O → ℝ), Measurable g → (∃ C, ∀ y, |g y| ≤ C) →
      ∫ ω in s, g (sample i h a a' ω) ∂ℙ =
        ∫ ω in s, (∫ y, g y ∂(M.obsTripleMeasure M.thetaStar (pi i ω).toMixing h a a')) ∂ℙ
  /-- Optimistic planning rule (`\eqref{pistar}`): whenever $\Theta_k \neq \emptyset$,
  $(\theta_k, \pi_k) \in \arg\max_{\theta \in \Theta_k, \pi \in \Pi} J(\theta, \pi)$. -/
  optimistic : ∀ k ∈ Finset.Icc 1 K, ∀ ω,
    (M.confidenceSet A1 A2 A3 (fun h a a' ↦ empTripleMeasure sample k h a a' ω) β k).Nonempty →
    theta k ω ∈
        M.confidenceSet A1 A2 A3 (fun h a a' ↦ empTripleMeasure sample k h a a' ω) β k ∧
      ∀ θ' ∈ M.confidenceSet A1 A2 A3 (fun h a a' ↦ empTripleMeasure sample k h a a' ω) β k,
        ∀ π' : DetPolicy O A,
          M.totalRewardValue θ' π' ≤ M.totalRewardValue (theta k ω) (pi k ω)

end Algorithm1

end EpisodicPOMDP

/-- Scoped probability-measure instance for `Algorithm1Run.ℙ`. -/
scoped instance instIsProbabilityMeasureAlgorithm1Run {S O A Θ Ω : Type*}
    [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A] [Fintype A] [Nonempty A]
    [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
    [OpensMeasurableSpace (O × O × O)] [MeasurableSpace Ω]
    {M : EpisodicPOMDP S O A Θ} {ds do_ : ℕ}
    {A1 : M.HasLinearApprox ds do_} {A2 : M.HasInvertibleEmission A1}
    {A3 : M.HasRKHSKernel A1} (run : M.Algorithm1Run A1 A2 A3 Ω) :
    IsProbabilityMeasure run.ℙ :=
  run.prob

namespace EpisodicPOMDP

section Algorithm1API

variable {S O A Θ Ω : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [TopologicalSpace O] [OpensMeasurableSpace O]
  [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)]
  [MeasurableSpace Ω] {M : EpisodicPOMDP S O A Θ} {ds do_ : ℕ}
  {A1 : M.HasLinearApprox ds do_} {A2 : M.HasInvertibleEmission A1}
  {A3 : M.HasRKHSKernel A1}

/-- Empirical observation-triple distribution $\hat{\mathcal{D}}^k_{h, a, a'}$ after round $k$. -/
def Algorithm1Run.empTripleMeasure (run : M.Algorithm1Run A1 A2 A3 Ω)
    (k h : ℕ) (a a' : A) (ω : Ω) : Measure (O × O × O) :=
  EpisodicPOMDP.empTripleMeasure run.sample k h a a' ω

/-- Definitional equation for `Algorithm1Run.empTripleMeasure`. -/
theorem Algorithm1Run.empTripleMeasure_def (run : M.Algorithm1Run A1 A2 A3 Ω)
    (k h : ℕ) (a a' : A) (ω : Ω) :
    run.empTripleMeasure k h a a' ω = EpisodicPOMDP.empTripleMeasure run.sample k h a a' ω := by
  rfl

/-- Confidence set $\Theta_k(\omega)$ constructed at the planning phase of round $k$. -/
def Algorithm1Run.confidenceSet (run : M.Algorithm1Run A1 A2 A3 Ω) (k : ℕ) (ω : Ω) : Set Θ :=
  M.confidenceSet A1 A2 A3 (fun h a a' ↦ run.empTripleMeasure k h a a' ω) run.β k

/-- Definitional equation for `Algorithm1Run.confidenceSet`. -/
theorem Algorithm1Run.confidenceSet_def (run : M.Algorithm1Run A1 A2 A3 Ω) (k : ℕ) (ω : Ω) :
    run.confidenceSet k ω =
      M.confidenceSet A1 A2 A3 (fun h a a' ↦ run.empTripleMeasure k h a a' ω) run.β k := by rfl

/-- Uniform mixing policy $\overline{\pi}_k = \mathrm{mixing}\{\pi_0, \dots, \pi_{k-1}\}$
for $k \ge 1$ (`\eqref{mixpolicy}`; defaults to $\pi_0$ at $k = 0$). -/
def Algorithm1Run.mixingPi (run : M.Algorithm1Run A1 A2 A3 Ω) (k : ℕ) (ω : Ω) :
    MixingPolicy O A :=
  if hk : 0 < k then uniformMixingPolicy hk (fun i : Fin k ↦ run.pi i.1 ω)
  else (run.pi 0 ω).toMixing

/-- Value of `Algorithm1Run.mixingPi` for `0 < k`. -/
theorem Algorithm1Run.mixingPi_of_pos (run : M.Algorithm1Run A1 A2 A3 Ω)
    {k : ℕ} (hk : 0 < k) (ω : Ω) :
    run.mixingPi k ω = uniformMixingPolicy hk (fun i : Fin k ↦ run.pi i.1 ω) := by
  simp [Algorithm1Run.mixingPi, hk]

/-- Density decomposition of $\rho^{\theta^*, \overline{\pi}_k}_{h, a, a'}$ as the empirical
average of $\rho^{\theta^*, \pi_i}_{h, a, a'}$ for $i = 0, \dots, k - 1$ (`\eqref{mixpolicy}`,
`appendix.tex:1379`). -/
theorem obsTripleMix_mixingPi_eq (run : M.Algorithm1Run A1 A2 A3 Ω)
    {k : ℕ} (hk : 0 < k) (h : ℕ) (a a' : A) (ω : Ω) (x : O × O × O) :
    M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a' x =
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, M.obsTripleDet M.thetaStar (run.pi i ω) h a a' x := by
  rw [run.mixingPi_of_pos hk ω, M.obsTripleMix_uniformMixingPolicy,
    Fin.sum_univ_eq_sum_range (fun i ↦ M.obsTripleDet M.thetaStar (run.pi i ω) h a a' x) k]

end Algorithm1API

/-! ### RKHS Martingale and `Lemma \ref{event-lemma}` -/

section RKHSHelpers

variable {S O A Θ Ω : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  [TopologicalSpace O] [OpensMeasurableSpace O] [TopologicalSpace.SeparableSpace O]
  [OpensMeasurableSpace (O × O × O)]

private lemma embedK_obsTripleDet_eq_embedKMeasure
    (M : EpisodicPOMDP S O A Θ) {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_)
    (A3 : M.HasRKHSKernel A1) {h : ℕ} (h2 : 2 ≤ h) (hle : h ≤ M.H)
    (a a' : A) (π : DetPolicy O A) :
    M.embedK A3.k (M.obsTripleDet M.thetaStar π h a a') =
      M.embedKMeasure A3.k (M.obsTripleMeasure M.thetaStar π.toMixing h a a') := by
  have heq_fn : M.obsTripleDet M.thetaStar π h a a' =
      M.obsTripleMix M.thetaStar π.toMixing h a a' :=
    funext fun x ↦ (M.obsTripleMix_toMixing M.thetaStar π h a a' x).symm
  have hdef : M.obsTripleMeasure M.thetaStar π.toMixing h a a' =
      (M.μO.prod (M.μO.prod M.μO)).withDensity
        (fun x ↦ ENNReal.ofReal (M.obsTripleMix M.thetaStar π.toMixing h a a' x)) := by
    rw [M.obsTripleMeasure_def, M.muO3_def]
  rw [heq_fn, M.embedK_def, M.embedKMeasure_def]
  exact RKHS.kernelMeanEmbed_eq_kernelMeanEmbedMeasure hdef
    (M.measurable_obsTripleMix A1 h2 hle a a' π.toMixing).aemeasurable
    (ae_of_all _ (M.obsTripleMix_nonneg M.thetaStar π.toMixing h a a'))

private lemma embedKMeasure_empTripleMeasure
    (M : EpisodicPOMDP S O A Θ) {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_}
    (A3 : M.HasRKHSKernel A1) (sample : ℕ → ℕ → A → A → Ω → O × O × O)
    (k h : ℕ) (a a' : A) (ω : Ω) :
    M.embedKMeasure A3.k (empTripleMeasure sample k h a a' ω) =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
        RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) (sample i h a a' ω) 1 := by
  have : TopologicalSpace.SeparableSpace (RKHS.OfKernel (RKHS.toOpKernel A3.k)) :=
    RKHS.separableSpace_ofKernel A3.cont_k
  rw [M.embedKMeasure_def, RKHS.kernelMeanEmbedMeasure_def]
  exact integral_empTripleMeasure sample k h a a' ω
    (RKHS.continuous_kerFun_one A3.cont_k).stronglyMeasurable

/-- Weak-to-strong measurability in the separable RKHS `RKHS.OfKernel (RKHS.toOpKernel A3.k)`. -/
private lemma stronglyMeasurable_of_inner_kerFun {M : EpisodicPOMDP S O A Θ}
    {ds do_ : ℕ} {A1 : M.HasLinearApprox ds do_} {A3 : M.HasRKHSKernel A1}
    {m : MeasurableSpace Ω} {X : Ω → RKHS.OfKernel (RKHS.toOpKernel A3.k)}
    (hinner : ∀ z : O × O × O, Measurable[m] (fun ω ↦
      ⟪X ω, RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) z 1⟫_ℝ)) :
    StronglyMeasurable[m] X := by
  let H := RKHS.OfKernel (RKHS.toOpKernel A3.k)
  have : TopologicalSpace.SeparableSpace H := RKHS.separableSpace_ofKernel A3.cont_k
  have hinner_span : ∀ v ∈ Submodule.span ℝ {RKHS.kerFun H z w | (z) (w)},
      Measurable[m] (fun ω ↦ ⟪X ω, v⟫_ℝ) := fun v hv ↦ by
    refine Submodule.span_induction ?_ (by simpa only [inner_zero_right] using measurable_const)
      (fun u₁ u₂ _ _ hu₁ hu₂ ↦ by
        rw [show (fun ω ↦ ⟪X ω, u₁ + u₂⟫_ℝ) = fun ω ↦ ⟪X ω, u₁⟫_ℝ + ⟪X ω, u₂⟫_ℝ from
          funext fun ω ↦ inner_add_right _ _ _]; exact hu₁.add hu₂)
      (fun c u _ hu ↦ by
        rw [show (fun ω ↦ ⟪X ω, c • u⟫_ℝ) = fun ω ↦ c * ⟪X ω, u⟫_ℝ from
          funext fun ω ↦ real_inner_smul_right _ _ _]; exact hu.const_mul c) hv
    rintro _ ⟨z, w, rfl⟩
    have hker : RKHS.kerFun H z w = w • RKHS.kerFun H z 1 := by
      simpa using (RKHS.kerFun H z).map_smul w (1 : ℝ)
    rw [show (fun ω ↦ ⟪X ω, RKHS.kerFun H z w⟫_ℝ) = fun ω ↦ w * ⟪X ω, RKHS.kerFun H z 1⟫_ℝ from
      funext fun ω ↦ by rw [hker, real_inner_smul_right]]
    exact (hinner z).const_mul w
  have hinner_all : ∀ v : H, Measurable[m] (fun ω ↦ ⟪X ω, v⟫_ℝ) := fun v ↦ by
    have hcl : v ∈ closure (Submodule.span ℝ {RKHS.kerFun H z w | (z) (w)} : Set H) := by
      change v ∈ (Submodule.span ℝ {RKHS.kerFun H z w | (z) (w)}).topologicalClosure
      rw [RKHS.kerFun_dense H]; exact Submodule.mem_top
    obtain ⟨u, hu_mem, hu_tendsto⟩ := mem_closure_iff_seq_limit.mp hcl
    refine measurable_of_tendsto_metrizable (fun n ↦ hinner_span (u n) (hu_mem n)) ?_
    rw [tendsto_pi_nhds]
    exact fun ω ↦ (continuous_const.inner continuous_id).continuousAt.tendsto.comp hu_tendsto
  obtain ⟨B, hB_count, hB_sub, hB_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Metric.closedBall (0 : H) 1)
  have : Countable B := hB_count.to_subtype
  have hnorm_meas : ∀ v₀ : H, Measurable[m] (fun ω ↦ ‖X ω - v₀‖) := fun v₀ ↦ by
    rw [show (fun ω ↦ ‖X ω - v₀‖) = fun ω ↦ ⨆ u : B, ⟪X ω - v₀, u.1⟫_ℝ from funext fun ω ↦ by
      have hle_all : ∀ u : B, ⟪X ω - v₀, u.1⟫_ℝ ≤ ‖X ω - v₀‖ := fun u ↦
        (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
          (by simpa [Metric.mem_closedBall] using hB_sub u.2))
      have hbdd : BddAbove (Set.range fun u : B ↦ ⟪X ω - v₀, u.1⟫_ℝ) :=
        ⟨‖X ω - v₀‖, by rintro _ ⟨u, rfl⟩; exact hle_all u⟩
      obtain ⟨u₀, hu₀⟩ := closure_nonempty_iff.mp
        ⟨0, hB_dense (Metric.mem_closedBall_self zero_le_one)⟩
      have : Nonempty B := ⟨⟨u₀, hu₀⟩⟩
      by_cases h0 : X ω - v₀ = 0
      · rw [h0, norm_zero]
        exact (ciSup_const (α := ℝ) (ι := B) (a := (0 : ℝ))).symm.trans
          (congrArg sSup (by ext r; simp [inner_zero_left]))
      · have hpos : 0 < ‖X ω - v₀‖ := norm_pos_iff.mpr h0
        let w₀ : H := (‖X ω - v₀‖)⁻¹ • (X ω - v₀)
        have hw₀_mem : w₀ ∈ closure B := hB_dense
          (by simp [Metric.mem_closedBall, w₀, norm_smul, inv_mul_cancel₀ hpos.ne'])
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (ciSup_le hle_all)
        obtain ⟨u, huB, hu_dist⟩ :=
          Metric.mem_closure_iff.mp hw₀_mem (ε / ‖X ω - v₀‖) (div_pos hε hpos)
        rw [dist_eq_norm] at hu_dist
        have h1 : ⟪X ω - v₀, w₀⟫_ℝ = ‖X ω - v₀‖ := by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [hpos.ne']
        have hdiff : ‖X ω - v₀‖ - ⟪X ω - v₀, u⟫_ℝ ≤ ε := by
          rw [← h1, ← inner_sub_right]
          exact (real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left hu_dist.le hpos.le).trans_eq (mul_div_cancel₀ ε hpos.ne'))
        linarith [le_ciSup hbdd ⟨u, huB⟩]]
    refine Measurable.iSup fun u : B ↦ ?_
    rw [show (fun ω ↦ ⟪X ω - v₀, u.1⟫_ℝ) = fun ω ↦ ⟪X ω, u.1⟫_ℝ - ⟪v₀, u.1⟫_ℝ from
      funext fun ω ↦ inner_sub_left _ _ _]
    exact (hinner_all u.1).sub measurable_const
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace Ω := m
  refine (measurable_of_isOpen fun U hU ↦ ?_).stronglyMeasurable
  have hU_eq : U = ⋃ v ∈ D, ⋃ (q : ℚ) (_ : Metric.ball v (q : ℝ) ⊆ U), Metric.ball v (q : ℝ) := by
    ext y; simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hy ↦ ?_, fun ⟨_, _, _, hsub, hmem⟩ ↦ hsub hmem⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy
    obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (half_pos hr)
    obtain ⟨v, hvD, hvy⟩ := Metric.mem_closure_iff.mp (hD_dense y) (q : ℝ) (by exact_mod_cast hq0)
    refine ⟨v, hvD, q, fun z hz ↦ hball ?_, Metric.mem_ball.mpr hvy⟩
    rw [Metric.mem_ball] at hz ⊢
    linarith [dist_triangle z v y, dist_comm v y]
  rw [hU_eq]; simp only [Set.preimage_iUnion]
  refine MeasurableSet.biUnion hD_count fun v _ ↦ MeasurableSet.iUnion fun q ↦
    MeasurableSet.iUnion fun _ ↦ ?_
  rw [show X ⁻¹' Metric.ball v (q : ℝ) = {ω | ‖X ω - v‖ < (q : ℝ)} from
    Set.ext fun ω ↦ by simp [Metric.mem_ball, dist_eq_norm]]
  exact measurableSet_lt (hnorm_meas v) measurable_const

private lemma stronglyMeasurable_comp_measurable_of {α β γ : Type*} {mα : MeasurableSpace α}
    [MeasurableSpace β] [TopologicalSpace γ] {f : β → γ} {g : α → β}
    (hf : StronglyMeasurable f) (hg : Measurable[mα] g) : StronglyMeasurable[mα] (f ∘ g) :=
  hf.comp_measurable hg

private lemma span_density_eq_gramG_inv_sum (M : EpisodicPOMDP S O A Θ)
    {ds do_ : ℕ} (A1 : M.HasLinearApprox ds do_) (A3 : M.HasRKHSKernel A1)
    {ρ : O × O × O → ℝ} (hρ : ρ ∈ Submodule.span ℝ (Set.range A1.φ)) (x : O × O × O) :
    ρ x = ∑ j : Fin do_, ((M.gramG A1 A3.k)⁻¹ *ᵥ
      fun i ↦ ⟪M.embedK A3.k (A1.φ i), M.embedK A3.k ρ⟫_ℝ) j * A1.φ j x := by
  obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hρ
  have hKρ : M.embedK A3.k ρ = ∑ j, w j • M.embedK A3.k (A1.φ j) := by
    rw [← hw, M.embedK_def]; simp_rw [M.embedK_def]
    exact RKHS.kernelMeanEmbed_sum_smul Finset.univ w A1.φ
      fun j _ ↦ M.integrable_phi_smul_kerFun A1 A3 j
  have hGw : M.gramG A1 A3.k *ᵥ w = fun i ↦ ⟪M.embedK A3.k (A1.φ i), M.embedK A3.k ρ⟫_ℝ := by
    ext i; rw [hKρ, inner_sum]
    simp only [Matrix.mulVec, dotProduct, gramG_apply, real_inner_smul_right, mul_comm]
  have hw_eq : (M.gramG A1 A3.k)⁻¹ *ᵥ
      (fun i ↦ ⟪M.embedK A3.k (A1.φ i), M.embedK A3.k ρ⟫_ℝ) = w := by
    rw [← hGw, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp A3.posDef_gramG.isUnit),
      Matrix.one_mulVec]
  rw [hw_eq, ← hw]; simp [Finset.sum_apply, smul_eq_mul]

end RKHSHelpers

section RKHSMartingale

variable {S O A Θ Ω : Type*} [MeasurableSpace S] [MeasurableSpace O] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [TopologicalSpace O] [OpensMeasurableSpace O]
  [TopologicalSpace.SeparableSpace O] [OpensMeasurableSpace (O × O × O)]
  [mΩ : MeasurableSpace Ω] {M : EpisodicPOMDP S O A Θ} {ds do_ : ℕ}
  {A1 : M.HasLinearApprox ds do_} {A2 : M.HasInvertibleEmission A1}
  {A3 : M.HasRKHSKernel A1}

/-- Stopped RKHS-valued martingale $\mathcal{M}_j$ (`appendix.tex:1344-1346`, indexed with
$\mathcal{M}_0 = 0$). -/
def rkhsMartingale (run : M.Algorithm1Run A1 A2 A3 Ω) (k h : ℕ) (a a' : A)
    (j : ℕ) (ω : Ω) : RKHS.OfKernel (RKHS.toOpKernel A3.k) :=
  (k : ℝ)⁻¹ • ∑ i ∈ Finset.range (min j k),
    (RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) (run.sample i h a a' ω) 1 -
      M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a'))

/-- Definitional equation for `EpisodicPOMDP.rkhsMartingale`. -/
theorem rkhsMartingale_def (run : M.Algorithm1Run A1 A2 A3 Ω) (k h : ℕ) (a a' : A)
    (j : ℕ) (ω : Ω) :
    rkhsMartingale run k h a a' j ω =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range (min j k),
        (RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) (run.sample i h a a' ω) 1 -
          M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a')) := by rfl

@[simp, grind =]
theorem rkhsMartingale_zero (run : M.Algorithm1Run A1 A2 A3 Ω) (k h : ℕ) (a a' : A) (ω : Ω) :
    rkhsMartingale run k h a a' 0 ω = 0 := by simp [rkhsMartingale_def]

private lemma embedK_obsTripleMix_mixingPi (run : M.Algorithm1Run A1 A2 A3 Ω)
    {k h : ℕ} (hk : 0 < k) (hh : h ∈ Finset.Icc 2 M.H) (a a' : A) (ω : Ω) :
    M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a') =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
        M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a') := by
  obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hh
  have hmix : M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a' =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, M.obsTripleDet M.thetaStar (run.pi i ω) h a a' := by
    ext x; rw [obsTripleMix_mixingPi_eq run hk h a a' ω x]; simp [Finset.sum_apply]
  rw [hmix, M.embedK_def, RKHS.kernelMeanEmbed_smul, RKHS.kernelMeanEmbed_sum]
  · simp_rw [M.embedK_def]
  · intro i _
    rw [show M.obsTripleDet M.thetaStar (run.pi i ω) h a a' =
        M.obsTripleMix M.thetaStar (run.pi i ω).toMixing h a a' from
      funext fun x ↦ (M.obsTripleMix_toMixing M.thetaStar (run.pi i ω) h a a' x).symm]
    refine RKHS.integrable_smul_kerFun_one_of_abs_le A3.cont_k ?_ A3.abs_k_le_one
    rw [← M.muO3_def]; exact M.integrable_obsTripleMix A1 h2 hle a a' (run.pi i ω).toMixing

/-- At stopping time $j = k$, the RKHS martingale equals $\mathbb{K}\hat{\mathcal{D}}^k_{h, a, a'}
- \mathbb{K}\rho^{\theta^*, \overline{\pi}_k}_{h, a, a'}$ (`\eqref{9121132}`). -/
theorem rkhsMartingale_eval_self (run : M.Algorithm1Run A1 A2 A3 Ω)
    {k h : ℕ} (hk : 0 < k) (hh : h ∈ Finset.Icc 2 M.H) (a a' : A) (ω : Ω) :
    rkhsMartingale run k h a a' k ω =
      M.embedKMeasure A3.k (run.empTripleMeasure k h a a' ω) -
        M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a') := by
  rw [rkhsMartingale_def, min_self, Finset.sum_sub_distrib, smul_sub,
    run.empTripleMeasure_def, embedKMeasure_empTripleMeasure M A3 run.sample k h a a' ω,
    embedK_obsTripleMix_mixingPi run hk hh a a' ω]

private lemma stronglyMeasurable_embedK_obsTripleDet (run : M.Algorithm1Run A1 A2 A3 Ω)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 M.H) (a a' : A) (i : ℕ) :
    StronglyMeasurable[run.ℱ i] (fun ω ↦
      M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a')) := by
  obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hh
  refine stronglyMeasurable_of_inner_kerFun fun z ↦ ?_
  rw [show (fun ω ↦ ⟪M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a'),
        RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) z 1⟫_ℝ) =
      fun ω ↦ ∫ y, A3.k z y ∂(M.obsTripleMeasure M.thetaStar (run.pi i ω).toMixing h a a') from
    funext fun ω ↦ by
      rw [embedK_obsTripleDet_eq_embedKMeasure M A1 A3 h2 hle a a' (run.pi i ω),
        M.embedKMeasure_def]
      have := M.isProbabilityMeasure_obsTripleMeasure A1 (θ := M.thetaStar) h2 hle a a'
        (run.pi i ω).toMixing
      exact RKHS.inner_kernelMeanEmbedMeasure_kerFun (M.integrable_kerFun_one_of_prob A3 _) z]
  exact run.obsTripleMeasure_adapted i h a a' (fun y ↦ A3.k z y)
    (A3.cont_k.comp (continuous_const.prodMk continuous_id)).measurable ⟨1, A3.abs_k_le_one z⟩

private lemma norm_rkhs_increment_le (run : M.Algorithm1Run A1 A2 A3 Ω)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 M.H) (a a' : A) (i : ℕ) (ω : Ω) :
    ‖RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k)) (run.sample i h a a' ω) 1 -
      M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a')‖ ≤ 2 := by
  obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hh
  have h1 : ‖RKHS.kerFun (RKHS.OfKernel (RKHS.toOpKernel A3.k))
      (run.sample i h a a' ω) 1‖ ≤ 1 := by
    simpa using RKHS.norm_kerFun_one_le (k := A3.k) (C := 1) (run.sample i h a a' ω)
      ((le_abs_self _).trans (A3.abs_k_le_one _ _))
  have h2_norm : ‖M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a')‖ ≤ 1 := by
    rw [embedK_obsTripleDet_eq_embedKMeasure M A1 A3 h2 hle a a' (run.pi i ω), M.embedKMeasure_def]
    have := M.isProbabilityMeasure_obsTripleMeasure A1 (θ := M.thetaStar) h2 hle a a'
      (run.pi i ω).toMixing
    exact RKHS.norm_kernelMeanEmbedMeasure_le_one fun z ↦
      (le_abs_self _).trans (A3.abs_k_le_one z z)
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2_norm).trans_eq (by norm_num))

/-- Step-wise deterministic norm bound on `rkhsMartingale` increments: for `j < k`,
`‖M (j + 1) ω - M j ω‖ ≤ 2 / (k : ℝ)` everywhere (`appendix.tex:1355-1365`). -/
theorem norm_rkhsMartingale_step_le (run : M.Algorithm1Run A1 A2 A3 Ω)
    {k h : ℕ} (hh : h ∈ Finset.Icc 2 M.H) (a a' : A) {j : ℕ} (hj : j < k) (ω : Ω) :
    ‖rkhsMartingale run k h a a' (j + 1) ω - rkhsMartingale run k h a a' j ω‖ ≤ 2 / (k : ℝ) := by
  rw [rkhsMartingale_def, rkhsMartingale_def, Nat.min_eq_left (Nat.succ_le_of_lt hj),
    Nat.min_eq_left hj.le, ← smul_sub, Finset.sum_range_succ, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k))]
  exact (mul_le_mul_of_nonneg_left (norm_rkhs_increment_le run hh a a' j ω)
    (inv_nonneg.mpr (Nat.cast_nonneg k))).trans_eq (by ring)

/-- The stopped RKHS process `rkhsMartingale run k h a a'` is a `Martingale` with respect to
`(run.ℱ, run.ℙ)` for `k ≤ run.K` and `h ∈ Finset.Icc 2 M.H`. -/
theorem martingale_rkhsMartingale (run : M.Algorithm1Run A1 A2 A3 Ω)
    {k h : ℕ} (hk : k ≤ run.K) (hh : h ∈ Finset.Icc 2 M.H) (a a' : A) :
    Martingale (rkhsMartingale run k h a a') run.ℱ run.ℙ := by
  let H := RKHS.OfKernel (RKHS.toOpKernel A3.k)
  have : TopologicalSpace.SeparableSpace H := RKHS.separableSpace_ofKernel A3.cont_k
  obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hh
  let D : ℕ → Ω → H := fun i ω ↦
    RKHS.kerFun H (run.sample i h a a' ω) 1 -
      M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a')
  have hD_sm : ∀ i, StronglyMeasurable[run.ℱ (i + 1)] (D i) := fun i ↦
    (stronglyMeasurable_comp_measurable_of (RKHS.continuous_kerFun_one A3.cont_k).stronglyMeasurable
      (run.measurable_sample i h a a')).sub
      ((stronglyMeasurable_embedK_obsTripleDet run hh a a' i).mono (run.ℱ.mono (Nat.le_succ i)))
  have hD_int : ∀ i, Integrable (D i) run.ℙ := fun i ↦
    (integrable_const (2 : ℝ)).mono' ((hD_sm i).mono (run.ℱ.le (i + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ norm_rkhs_increment_le run hh a a' i ω)
  have hadp : StronglyAdapted run.ℱ (rkhsMartingale run k h a a') := fun j ↦
    (Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
      (hD_sm i).mono (run.ℱ.mono (Nat.succ_le_of_lt
        ((Finset.mem_range.mp hi).trans_le (min_le_left j k))))).const_smul (k : ℝ)⁻¹
  have hint : ∀ j, Integrable (rkhsMartingale run k h a a' j) run.ℙ := fun j ↦
    (integrable_finsetSum _ fun i _ ↦ hD_int i).smul (k : ℝ)⁻¹
  refine martingale_of_setIntegral_eq_succ hadp hint fun j s hs ↦ ?_
  by_cases hj : j < k
  · simp_rw [show ∀ ω, rkhsMartingale run k h a a' (j + 1) ω =
        rkhsMartingale run k h a a' j ω + (k : ℝ)⁻¹ • D j ω from fun ω ↦ by
      rw [rkhsMartingale_def, rkhsMartingale_def, Nat.min_eq_left (Nat.succ_le_of_lt hj),
        Nat.min_eq_left hj.le, Finset.sum_range_succ, smul_add]]
    have hDj_smul : Integrable (fun ω ↦ (k : ℝ)⁻¹ • D j ω) run.ℙ := (hD_int j).smul (k : ℝ)⁻¹
    rw [integral_add (hint j).integrableOn hDj_smul.integrableOn, integral_smul]
    have hzero : ∫ ω in s, D j ω ∂run.ℙ = 0 := by
      ext x
      rw [show (∫ ω in s, D j ω ∂run.ℙ) x = (RKHS.eval H x) (∫ ω in s, D j ω ∂run.ℙ) from
          (RKHS.eval_apply x _).symm,
        ← ContinuousLinearMap.integral_comp_comm (RKHS.eval H x) (hD_int j).integrableOn,
        show (fun ω ↦ (RKHS.eval H x) (D j ω)) = fun ω ↦ A3.k x (run.sample j h a a' ω) -
            ∫ y, A3.k x y ∂(M.obsTripleMeasure M.thetaStar (run.pi j ω).toMixing h a a') from
          funext fun ω ↦ by
            dsimp [D]; rw [map_sub, RKHS.eval_apply, RKHS.eval_apply,
              embedK_obsTripleDet_eq_embedKMeasure M A1 A3 h2 hle a a' (run.pi j ω),
              M.embedKMeasure_def]
            have := M.isProbabilityMeasure_obsTripleMeasure A1 (θ := M.thetaStar) h2 hle a a'
              (run.pi j ω).toMixing
            rw [RKHS.kernelMeanEmbedMeasure_apply (M.integrable_kerFun_one_of_prob A3 _) x]
            simp [H]]
      have hm_k : Measurable (fun y : O × O × O ↦ A3.k x y) :=
        (A3.cont_k.comp (continuous_const.prodMk continuous_id)).measurable
      have hint1 : Integrable (fun ω ↦ A3.k x (run.sample j h a a' ω)) run.ℙ :=
        (integrable_const (1 : ℝ)).mono'
          (hm_k.comp ((run.measurable_sample j h a a').mono
            (run.ℱ.le (j + 1)) le_rfl)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact A3.abs_k_le_one x _)
      have hint2 : Integrable (fun ω ↦ ∫ y, A3.k x y
            ∂(M.obsTripleMeasure M.thetaStar (run.pi j ω).toMixing h a a')) run.ℙ :=
        (integrable_const (1 : ℝ)).mono'
          (((run.obsTripleMeasure_adapted j h a a' (fun y ↦ A3.k x y) hm_k
            ⟨1, A3.abs_k_le_one x⟩).mono (run.ℱ.le j) le_rfl).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by
            have := M.isProbabilityMeasure_obsTripleMeasure A1 (θ := M.thetaStar) h2 hle a a'
              (run.pi j ω).toMixing
            simpa only [probReal_univ, one_mul] using
              norm_integral_le_of_norm_le_const (C := (1 : ℝ))
                (μ := M.obsTripleMeasure M.thetaStar (run.pi j ω).toMixing h a a')
                (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact A3.abs_k_le_one x y))
      rw [integral_sub hint1.integrableOn hint2.integrableOn,
        run.condLaw j (hj.trans_le hk) h hh a a' s hs (fun y ↦ A3.k x y) hm_k
          ⟨1, A3.abs_k_le_one x⟩,
        sub_self]; simp
    rw [hzero, smul_zero, add_zero]
  · have hge : k ≤ j := not_lt.mp hj
    simp_rw [show ∀ ω, rkhsMartingale run k h a a' (j + 1) ω = rkhsMartingale run k h a a' j ω from
      fun ω ↦ by
        rw [rkhsMartingale_def, rkhsMartingale_def, Nat.min_eq_right (hge.trans (Nat.le_succ j)),
          Nat.min_eq_right hge]]

/-- Single-tuple RKHS concentration bound (`\eqref{9121132}`): for `0 < δ < 1`,
`k ∈ Icc 1 K`, `h ∈ Icc 2 M.H`, and `a, a' : A`. -/
theorem rkhs_concentration_single (run : M.Algorithm1Run A1 A2 A3 Ω)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    {k h : ℕ} (hk : k ∈ Finset.Icc 1 run.K) (hh : h ∈ Finset.Icc 2 M.H) (a a' : A) :
    run.ℙ.real {ω | √(8 * Real.log (2 * (run.K : ℝ) * (M.H : ℝ) *
          (Fintype.card A : ℝ) ^ 2 / δ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        ‖M.embedKMeasure A3.k (run.empTripleMeasure k h a a' ω) -
          M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a')‖} ≤
      δ / ((run.K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2) := by
  obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let N_tot : ℝ := (run.K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2
  have hA_ge : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
  have hN_ge : (1 : ℝ) ≤ N_tot :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast run.K_pos) (by exact_mod_cast M.H_pos))
      (by nlinarith)
  have hN_pos : 0 < N_tot := lt_of_lt_of_le zero_lt_one hN_ge
  have hlog_pos : 0 < Real.log (2 * N_tot / δ) :=
    Real.log_pos (by rw [one_lt_div hδ_pos]; linarith)
  let ε : ℝ := √(8 * Real.log (2 * N_tot / δ)) * (k : ℝ) ^ (-(1 / 2 : ℝ))
  have hsum_b : ∑ _j ∈ Finset.range k, (2 / (k : ℝ)) ^ 2 = 4 / (k : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk_rpos.ne']; norm_num
  have hb_star : 0 ≤ √(4 / (k : ℝ)) := Real.sqrt_nonneg _
  let M_mart := martingale_rkhsMartingale run hkK hh a a'
  have hpin := martingale_measureReal_exists_le_norm_ge_le M_mart
    (ae_of_all _ fun ω ↦ rkhsMartingale_zero run k h a a' ω) k
    (fun j hj ↦ ae_of_all _ fun ω ↦ norm_rkhsMartingale_step_le run hh a a' hj ω)
    hb_star (by rw [hsum_b, Real.sq_sqrt (by positivity)]) (by positivity : 0 ≤ ε)
  have hsub : {ω | ε ≤ ‖M.embedKMeasure A3.k (run.empTripleMeasure k h a a' ω) -
        M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a')‖} ⊆
      {ω | ∃ j ≤ k, ε ≤ ‖rkhsMartingale run k h a a' j ω‖} := fun ω hω ↦
    ⟨k, le_rfl, by rwa [rkhsMartingale_eval_self run hk_pos hh a a' ω]⟩
  have hε_sq : ε ^ 2 = 8 * Real.log (2 * N_tot / δ) / (k : ℝ) := by
    dsimp [ε]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hk_rpos.le]
    norm_num; rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  have hexp_eq : 2 * Real.exp (-ε ^ 2 / (2 * √(4 / (k : ℝ)) ^ 2)) = δ / N_tot := by
    rw [Real.sq_sqrt (by positivity), hε_sq,
      show -(8 * Real.log (2 * N_tot / δ) / (k : ℝ)) / (2 * (4 / (k : ℝ))) =
        -Real.log (2 * N_tot / δ) by field_simp [hk_rpos.ne']; ring,
      Real.exp_neg, Real.exp_log (by positivity)]
    field_simp [hN_pos.ne', hδ_pos.ne']
  simpa only [N_tot, ε, mul_assoc] using
    ((measureReal_mono hsub (measure_ne_top run.ℙ _)).trans hpin).trans_eq hexp_eq

/-- High-probability concentration event $\mathcal{G}(\delta)$ (`Lemma \ref{event-lemma}`,
`appendix.tex:938-946`). -/
def goodEvent (run : M.Algorithm1Run A1 A2 A3 Ω) (δ : ℝ) : Set Ω :=
  {ω | ∀ k ∈ Finset.Icc 1 run.K, ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A,
    ∫ x, |M.projDensity A1 A3 (run.empTripleMeasure k h a a' ω) x -
        M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a' x| ∂M.muO3 ≤
      ((do_ : ℝ) ^ (3 / 2 : ℝ) / A3.α) *
        √(8 * Real.log (2 * (run.K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 / δ)) *
        (k : ℝ) ^ (-(1 / 2 : ℝ))}

/-- Definitional equation for `EpisodicPOMDP.goodEvent`. -/
theorem goodEvent_def (run : M.Algorithm1Run A1 A2 A3 Ω) (δ : ℝ) :
    goodEvent run δ =
      {ω | ∀ k ∈ Finset.Icc 1 run.K, ∀ h ∈ Finset.Icc 2 M.H, ∀ a a' : A,
        ∫ x, |M.projDensity A1 A3 (run.empTripleMeasure k h a a' ω) x -
            M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a' x| ∂M.muO3 ≤
          ((do_ : ℝ) ^ (3 / 2 : ℝ) / A3.α) *
            √(8 * Real.log (2 * (run.K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 / δ)) *
            (k : ℝ) ^ (-(1 / 2 : ℝ))} := by rfl

/-- Measurability of the concentration event `goodEvent run δ`. -/
theorem measurableSet_goodEvent (run : M.Algorithm1Run A1 A2 A3 Ω) (δ : ℝ) :
    MeasurableSet (goodEvent run δ) := by
  let H := RKHS.OfKernel (RKHS.toOpKernel A3.k)
  have : TopologicalSpace.SeparableSpace H := RKHS.separableSpace_ofKernel A3.cont_k
  rw [show goodEvent run δ =
      ⋂ k ∈ Finset.Icc 1 run.K, ⋂ h ∈ Finset.Icc 2 M.H, ⋂ a : A, ⋂ a' : A,
        {ω | ∫ x, |M.projDensity A1 A3 (run.empTripleMeasure k h a a' ω) x -
            M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a' x| ∂M.muO3 ≤
          ((do_ : ℝ) ^ (3 / 2 : ℝ) / A3.α) *
            √(8 * Real.log (2 * (run.K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 / δ)) *
            (k : ℝ) ^ (-(1 / 2 : ℝ))} from by
    ext ω; simp only [goodEvent_def, Set.mem_iInter, Set.mem_ofPred_eq]]
  refine Finset.measurableSet_biInter _ fun k hk ↦ Finset.measurableSet_biInter _ fun h hh ↦
    MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun a' ↦ ?_
  obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
  obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hh
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hKemp_sm : StronglyMeasurable
      (fun ω ↦ M.embedKMeasure A3.k (run.empTripleMeasure k h a a' ω)) := by
    rw [show (fun ω ↦ M.embedKMeasure A3.k (run.empTripleMeasure k h a a' ω)) =
        fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, RKHS.kerFun H (run.sample i h a a' ω) 1 from
      funext fun ω ↦ by
        rw [run.empTripleMeasure_def]
        exact embedKMeasure_empTripleMeasure M A3 run.sample k h a a' ω]
    exact (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (RKHS.continuous_kerFun_one A3.cont_k).stronglyMeasurable.comp_measurable
        ((run.measurable_sample i h a a').mono (run.ℱ.le (i + 1)) le_rfl)).const_smul (k : ℝ)⁻¹
  have hKmix_sm : StronglyMeasurable
      (fun ω ↦ M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a')) := by
    rw [show (fun ω ↦ M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a')) =
        fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
          M.embedK A3.k (M.obsTripleDet M.thetaStar (run.pi i ω) h a a') from
      funext fun ω ↦ embedK_obsTripleMix_mixingPi run hk_pos hh a a' ω]
    exact (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (stronglyMeasurable_embedK_obsTripleDet run hh a a' i).mono (run.ℱ.le i)).const_smul (k : ℝ)⁻¹
  have hw_hat_meas : ∀ j : Fin do_,
      Measurable (fun ω ↦ M.projWeights A1 A3 (run.empTripleMeasure k h a a' ω) j) := fun j ↦ by
    rw [show (fun ω ↦ M.projWeights A1 A3 (run.empTripleMeasure k h a a' ω) j) =
        fun ω ↦ ∑ i : Fin do_, (M.gramG A1 A3.k)⁻¹ j i *
          ⟪M.embedK A3.k (A1.φ i), M.embedKMeasure A3.k (run.empTripleMeasure k h a a' ω)⟫_ℝ from
      funext fun ω ↦ by
        have : IsFiniteMeasure (run.empTripleMeasure k h a a' ω) :=
          isFiniteMeasure_empTripleMeasure run.sample k h a a' ω
        rw [M.projWeights_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
        rw [M.embedK_def, M.embedKMeasure_def,
          RKHS.inner_kernelMeanEmbed_kernelMeanEmbedMeasure (M.integrable_phi_smul_kerFun A1 A3 i)
            (M.integrable_kerFun_one_of_prob A3 _)]]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      ((continuous_const.inner continuous_id).comp_stronglyMeasurable hKemp_sm).measurable
  have hw_mix_meas : ∀ j : Fin do_,
      Measurable (fun ω ↦ ((M.gramG A1 A3.k)⁻¹ *ᵥ fun i ↦
        ⟪M.embedK A3.k (A1.φ i),
          M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a')⟫_ℝ) j) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      ((continuous_const.inner continuous_id).comp_stronglyMeasurable hKmix_sm).measurable
  have hjoint : Measurable (fun p : Ω × (O × O × O) ↦
      |M.projDensity A1 A3 (run.empTripleMeasure k h a a' p.1) p.2 -
        M.obsTripleMix M.thetaStar (run.mixingPi k p.1) h a a' p.2|) := by
    refine continuous_abs.measurable.comp ?_
    rw [show (fun p : Ω × (O × O × O) ↦
        M.projDensity A1 A3 (run.empTripleMeasure k h a a' p.1) p.2 -
          M.obsTripleMix M.thetaStar (run.mixingPi k p.1) h a a' p.2) =
        fun p ↦ ∑ j : Fin do_,
          (M.projWeights A1 A3 (run.empTripleMeasure k h a a' p.1) j -
            ((M.gramG A1 A3.k)⁻¹ *ᵥ fun i ↦
              ⟪M.embedK A3.k (A1.φ i),
                M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k p.1) h a a')⟫_ℝ) j) *
            A1.φ j p.2 from funext fun ⟨ω, x⟩ ↦ by
      rw [M.projDensity_apply,
        span_density_eq_gramG_inv_sum M A1 A3
          (M.obsTripleMix_mem_span A1 (θ := M.thetaStar) h2 hle a a' _) x,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (((hw_hat_meas j).sub (hw_mix_meas j)).comp measurable_fst).mul
        ((A1.measurable_φ j).comp measurable_snd)
  exact measurableSet_le hjoint.stronglyMeasurable.integral_prod_right'.measurable measurable_const

/-- **High-probability $L^1$ concentration event (`Lemma \ref{event-lemma}`,
`appendix.tex:938-946`)**:
for every $\delta > 0$, the event `goodEvent run δ` holds with probability at least $1 - \delta$. -/
theorem lemma_event (run : M.Algorithm1Run A1 A2 A3 Ω) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ run.ℙ.real (goodEvent run δ) := by
  by_cases hδ1 : 1 ≤ δ
  · exact (sub_nonpos.mpr hδ1).trans measureReal_nonneg
  · have hδ_lt : δ < 1 := lt_of_not_ge hδ1
    let N_tot : ℝ := (run.K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2
    let rad : ℕ → ℝ := fun k ↦
      √(8 * Real.log (2 * (run.K : ℝ) * (M.H : ℝ) * (Fintype.card A : ℝ) ^ 2 / δ)) *
        (k : ℝ) ^ (-(1 / 2 : ℝ))
    let bad : ℕ → ℕ → A → A → Set Ω := fun k h a a' ↦
      {ω | rad k ≤ ‖M.embedKMeasure A3.k (run.empTripleMeasure k h a a' ω) -
        M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a')‖}
    have hcompl_sub : (goodEvent run δ)ᶜ ⊆
        ⋃ k ∈ Finset.Icc 1 run.K, ⋃ h ∈ Finset.Icc 2 M.H, ⋃ a : A, ⋃ a' : A, bad k h a a' := by
      intro ω hω; by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      apply hω; intro k hk h hh a a'
      obtain ⟨h2, hle⟩ := Finset.mem_Icc.mp hh
      have : IsFiniteMeasure (run.empTripleMeasure k h a a' ω) :=
        isFiniteMeasure_empTripleMeasure run.sample k h a a' ω
      have hlt : ‖M.embedKMeasure A3.k (run.empTripleMeasure k h a a' ω) -
            M.embedK A3.k (M.obsTripleMix M.thetaStar (run.mixingPi k ω) h a a')‖ < rad k :=
        lt_of_not_ge (hnot k hk h hh a a')
      have hl1 := M.l1_projDensity_sub_le A1 A3 (run.empTripleMeasure k h a a' ω)
        (M.obsTripleMix_mem_span A1 (θ := M.thetaStar) h2 hle a a' (run.mixingPi k ω))
      rw [← M.muO3_def] at hl1
      exact (hl1.trans (mul_le_mul_of_nonneg_left hlt.le
        (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) A3.α_pos.le))).trans_eq
        (by dsimp [rad]; ring)
    have hcard_H : ((Finset.Icc 2 M.H).card : ℝ) ≤ (M.H : ℝ) := by
      have : (Finset.Icc 2 M.H).card ≤ M.H := by rw [Nat.card_Icc]; omega
      exact_mod_cast this
    have hcard_K : ((Finset.Icc 1 run.K).card : ℝ) = (run.K : ℝ) := by rw [Nat.card_Icc]; simp
    have hN_pos : 0 < N_tot := by
      have : (0 : ℝ) < run.K := Nat.cast_pos.mpr run.K_pos
      have : (0 : ℝ) < M.H := Nat.cast_pos.mpr M.H_pos
      have : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
      dsimp [N_tot]; positivity
    have hcompl_le : run.ℙ.real (goodEvent run δ)ᶜ ≤ δ := by
      calc run.ℙ.real (goodEvent run δ)ᶜ
          ≤ run.ℙ.real (⋃ k ∈ Finset.Icc 1 run.K, ⋃ h ∈ Finset.Icc 2 M.H,
              ⋃ a : A, ⋃ a' : A, bad k h a a') :=
            measureReal_mono hcompl_sub (measure_ne_top run.ℙ _)
        _ ≤ ∑ k ∈ Finset.Icc 1 run.K, run.ℙ.real
              (⋃ h ∈ Finset.Icc 2 M.H, ⋃ a : A, ⋃ a' : A, bad k h a a') :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 run.K, ∑ h ∈ Finset.Icc 2 M.H,
              run.ℙ.real (⋃ a : A, ⋃ a' : A, bad k h a a') :=
            Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 run.K, ∑ h ∈ Finset.Icc 2 M.H, ∑ a : A,
              run.ℙ.real (⋃ a' : A, bad k h a a') :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ measureReal_iUnion_fintype_le _
        _ ≤ ∑ k ∈ Finset.Icc 1 run.K, ∑ h ∈ Finset.Icc 2 M.H, ∑ a : A, ∑ a' : A,
              run.ℙ.real (bad k h a a') :=
            Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
              measureReal_iUnion_fintype_le _
        _ ≤ ∑ _k ∈ Finset.Icc 1 run.K, ∑ _h ∈ Finset.Icc 2 M.H, ∑ _a : A, ∑ _a' : A,
              (δ / N_tot) :=
            Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun h hh ↦
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun a' _ ↦
                rkhs_concentration_single run hδ hδ_lt hk hh a a'
        _ = ((Finset.Icc 2 M.H).card : ℝ) *
              ((run.K : ℝ) * (Fintype.card A : ℝ) ^ 2 * (δ / N_tot)) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_K]; ring
        _ ≤ (M.H : ℝ) * ((run.K : ℝ) * (Fintype.card A : ℝ) ^ 2 * (δ / N_tot)) :=
            mul_le_mul_of_nonneg_right hcard_H (by positivity)
        _ = N_tot * (δ / N_tot) := by dsimp [N_tot]; ring
        _ = δ := mul_div_cancel₀ δ hN_pos.ne'
    linarith [probReal_compl_eq_one_sub (μ := run.ℙ) (measurableSet_goodEvent run δ)]

end RKHSMartingale

end EpisodicPOMDP

end Papers.arxiv_2204_09787
