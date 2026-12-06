module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01256.WassersteinPDE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2209_01256.GaussianHeatExtrema

/-!
# Regret Lower Bounds via Smooth PDE Subsolutions and Balanced Strategies

Formalization of Section 5 (Lemma 5.1, Remark 5.1, and Proposition 5.1) of Bayraktar, Ekren,
and Zhang, *A PDE approach for regret bounds under partial monitoring* (`arXiv:2209.01256v1`,
`arXiv:2209.01256`), proved under standard Lean axioms.

## Main declarations

- `IsSimplePDESubsolution`, `simple_subsolution_linear_lift`: linear lifting of smooth Euclidean
  subsolutions driven by balanced adversary strategies $(a_t)_{t \in [0, 1]} \subset \mathcal{E}$
  to smooth Wasserstein PDE subsolutions via $\Phi(t, m) = \int \phi(t, x)\,dm(x)$ (Lemma 5.1).
- `subsolutionAdvStrategy`, `subsolutionAdvStrategy_regret_ge`,
  `subsolutionAdvStrategy_inf_regret_ge`, `tendsto_subsolutionAdvStrategy_lowerBound`,
  `lowerBound_of_simpleSubsolution`, `tendsto_lowerBound_of_simpleSubsolution`: open-loop balanced
  strategy $\alpha^*_n = a_{t_n}$ (Remark 5.1), direct non-asymptotic and asymptotic regret lower
  bounds for $\alpha^*$, and resulting minimax value lower bounds (Proposition 5.1).

## Source correspondence

- `BEZ_verification_sep1.tex` (`arXiv:2209.01256v1`):
  Sec. 5, Lemma 5.1 (L773–784); Remark 5.1 & Prop. 5.1 (L787–811).
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set intervalIntegral
open scoped Topology NNReal ENNReal InnerProductSpace BigOperators ContDiff

namespace Papers.arxiv_2209_01256

private abbrev E (K : ℕ) : Type := EuclideanSpace ℝ (Fin K)
private abbrev P₂ (K : ℕ) : Type := TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))
private abbrev Prob (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev Meas (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))
private abbrev Mat (K : ℕ) : Type := Matrix (Fin K) (Fin K) ℝ

private lemma integral_finsetSum_eq_lb {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Section 1: Linear Lifting of Smooth Subsolutions (Lemma 5.1) -/

section SubsolutionLift

/-- Smooth Euclidean subsolution condition driven by balanced adversary strategies
$(a_t)_{t \in [0, 1]} \subset \mathcal{E}$. -/
@[expose] def IsSimplePDESubsolution {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (a_strat : ℝ → AdvDist K) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) 1, IsBalancedAdv (a_strat t)) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, ContDiff ℝ 2 (φ t)) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
    DifferentiableAt ℝ (fun τ ↦ φ τ x) t) ∧
  (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin K)) (i : Fin K),
    0 ≤ deriv (fun τ ↦ φ τ x) t +
      (1 / 2 : ℝ) * Matrix.trace (hessianMatrix φ t x * stepSecondMoment i (a_strat t))) ∧
  (∀ x : EuclideanSpace ℝ (Fin K), φ 1 x ≤ maxCoord x) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin K)) (c : ℝ),
    φ t (x + c • onesVec K) = φ t x + c)

/-- Unfolding formula for `IsSimplePDESubsolution`. -/
lemma isSimplePDESubsolution_def {K : ℕ} (φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ)
    (a_strat : ℝ → AdvDist K) :
    IsSimplePDESubsolution φ a_strat =
      ((∀ t ∈ Set.Ico (0 : ℝ) 1, IsBalancedAdv (a_strat t)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ContDiff ℝ 2 (φ t)) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ (Fin K),
        DifferentiableAt ℝ (fun τ ↦ φ τ x) t) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin K)) (i : Fin K),
        0 ≤ deriv (fun τ ↦ φ τ x) t +
          (1 / 2 : ℝ) * Matrix.trace (hessianMatrix φ t x * stepSecondMoment i (a_strat t))) ∧
      (∀ x : EuclideanSpace ℝ (Fin K), φ 1 x ≤ maxCoord x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin K)) (c : ℝ),
        φ t (x + c • onesVec K) = φ t x + c)) := rfl

private lemma integrable_of_quad_growth_sub {K : ℕ} (m : P₂ K) {f : E K → ℝ}
    (hf_meas : AEStronglyMeasurable f ((m : Prob K) : Meas K)) {C : ℝ}
    (hbd : ∀ x, |f x| ≤ C * (1 + ‖x‖ ^ 2)) :
    Integrable f ((m : Prob K) : Meas K) := by
  have hsq : Integrable (fun x : E K ↦ ‖x‖ ^ 2) ((m : Prob K) : Meas K) := by
    simpa [Real.rpow_two] using
      m.hasFiniteMoment.memLp_id.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine ((integrable_const (1 : ℝ)).add hsq |>.const_mul C).mono' hf_meas
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbd x)

private lemma trace_expectMatrix_mul_stepSecondMoment_sub {K : ℕ}
    {H : E K → Mat K} {m : Prob K}
    (hH_int : ∀ p q, Integrable (fun x ↦ H x p q) (m : Meas K))
    (i : Fin K) (a : AdvDist K) :
    Matrix.trace (expectMatrix H m * stepSecondMoment i a) =
      ∫ x, Matrix.trace (H x * stepSecondMoment i a) ∂(m : Meas K) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, expectMatrix_apply]
  have hterm : ∀ p q : Fin K,
      Integrable (fun x ↦ H x p q * stepSecondMoment i a q p) (m : Meas K) :=
    fun p q ↦ (hH_int p q).mul_const _
  rw [integral_finsetSum_eq_lb Finset.univ _ fun p _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ hterm p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finsetSum_eq_lb Finset.univ _ fun q _ ↦ hterm p q]
  exact Finset.sum_congr rfl fun q _ ↦ (MeasureTheory.integral_mul_const _ _).symm

/-- Linear lifting of smooth balanced subsolutions: if $\phi$ and $(a_t)_{t \in [0, 1]}$ form a
smooth balanced subsolution with quadratic growth bounds, then $\Phi(t, m) = \int \phi(t, x)\,dm(x)$
is Wasserstein $C^2$ and satisfies the Wasserstein subsolution inequality for every forecaster
strategy $b \in \mathcal{P}([K])$. -/
theorem simple_subsolution_linear_lift {K : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {a_strat : ℝ → AdvDist K}
    (hsub : IsSimplePDESubsolution φ a_strat)
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (hgrowth : ∀ x, |φ t x| + ‖spatialGrad φ t x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (hhess_growth : ∀ x p q, |hessianMatrix φ t x p q| ≤ C * (1 + ‖x‖ ^ 2))
    (hdt_meas : ∀ m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)),
      AEStronglyMeasurable (fun x ↦ deriv (fun τ ↦ φ τ x) t)
        ((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K))))
    (hdt_growth : ∀ x, |deriv (fun τ ↦ φ τ x) t| ≤ C * (1 + ‖x‖ ^ 2)) :
    IsWassersteinC2 (fun m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) ↦
        ∫ x, φ t x ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
          Measure (EuclideanSpace ℝ (Fin K))))
      (fun _ x ↦ φ t x) (fun _ x ↦ spatialGrad φ t x) (fun _ _ _ _ ↦ 0)
      (fun _ x ↦ hessianMatrix φ t x) (fun _ _ _ ↦ 0) ∧
    ∀ (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))) (b : ForecasterDist K),
      firstOrderForm (expectVec (spatialGrad φ t)
        (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))) (a_strat t) b = 0 ∧
      0 ≤ (∫ x, deriv (fun τ ↦ φ τ x) t
            ∂((m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
              Measure (EuclideanSpace ℝ (Fin K)))) +
          ∑ i : Fin K, b.1 i *
            pdeGeneratorAt 0 (expectMatrix (hessianMatrix φ t)
              (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))) (a_strat t) i := by
  have hcd2 : ContDiff ℝ 2 (φ t) := hsub.2.1 t ht
  have h1 : Differentiable ℝ (φ t) := (hcd2.of_le one_le_two).differentiable one_ne_zero
  have hfderiv_diff : Differentiable ℝ (fderiv ℝ (φ t)) :=
    (hcd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hhess_cont : Continuous (hessianMatrix φ t) := continuous_matrix fun p q ↦ by
    simp only [hessianMatrix_apply]
    exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec K q)).comp
      (ContinuousLinearMap.apply ℝ (E K →L[ℝ] ℝ) (basisVec K p))).continuous.comp
      ((hcd2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
  have hφ_grad : ∀ x : E K, HasFDerivAt (φ t) (innerSL ℝ (spatialGrad φ t x)) x := fun x ↦ by
    rw [show innerSL ℝ (spatialGrad φ t x) = fderiv ℝ (φ t) x by
      ext v; simp only [innerSL_apply_apply, inner_spatialGrad_eq_fderiv]]
    exact (h1 x).hasFDerivAt
  have hgrad_hess : ∀ x : E K, HasFDerivAt (spatialGrad φ t)
      (Matrix.toEuclideanLin (hessianMatrix φ t x)).toContinuousLinearMap x := fun x ↦ by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm
    have hpi : HasFDerivAt (fun z : E K ↦ fun p : Fin K ↦ spatialGrad φ t z p)
        (ContinuousLinearMap.pi fun p : Fin K ↦
          (ContinuousLinearMap.apply ℝ ℝ (basisVec K p)).comp (fderiv ℝ (fderiv ℝ (φ t)) x)) x :=
      hasFDerivAt_pi.mpr fun p ↦ by
        simp_rw [spatialGrad_apply]
        exact (ContinuousLinearMap.apply ℝ ℝ (basisVec K p)).hasFDerivAt.comp x
          (hfderiv_diff x).hasFDerivAt
    refine (e.toContinuousLinearMap.hasFDerivAt.comp x hpi).congr_fderiv ?_
    ext w p
    simp only [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hessianMatrix_apply]
    conv_lhs => rw [show w = ∑ q : Fin K, w q • basisVec K q by ext k; simp [WithLp.ofLp_sum]]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, mul_comm,
        (hcd2.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq (basisVec K q) (basisVec K p)]
  refine ⟨isWassersteinC2_integral hφ_grad hgrad_hess hhess_cont hC hgrowth hhess_growth,
    fun m b ↦ ?_⟩
  let μ : Meas K := ((m : Prob K) : Meas K)
  have : IsProbabilityMeasure μ := (m : Prob K).prop
  have hdt_int : Integrable (fun x ↦ deriv (fun τ ↦ φ τ x) t) μ :=
    integrable_of_quad_growth_sub m (hdt_meas m) hdt_growth
  have hH_int : ∀ p q : Fin K, Integrable (fun x ↦ hessianMatrix φ t x p q) μ := fun p q ↦
    integrable_of_quad_growth_sub m
      ((continuous_apply_apply p q).comp hhess_cont).aestronglyMeasurable
      fun x ↦ hhess_growth x p q
  have hgrad_int : ∀ i : Fin K, Integrable (fun x ↦ spatialGrad φ t x i) μ := fun i ↦
    integrable_of_quad_growth_sub m
      ((EuclideanSpace.proj i).continuous.comp
        (continuous_iff_continuousAt.mpr fun x ↦ (hgrad_hess x).continuousAt)).aestronglyMeasurable
      fun x ↦ ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (spatialGrad φ t x) i)).trans
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (hgrowth x))
  have hg_sum : ∑ i : Fin K, expectVec (spatialGrad φ t) (m : Prob K) i = 1 := by
    simp_rw [expectVec_apply]
    rw [← integral_finsetSum_eq_lb Finset.univ _ fun i _ ↦ hgrad_int i]
    simp_rw [fun x ↦ sum_spatialGrad_eq_one_of_shift (h1 x) (hsub.2.2.2.2.2 t ⟨ht.1, ht.2.le⟩ x),
      MeasureTheory.integral_const, probReal_univ, smul_eq_mul, mul_one]
  refine ⟨balanced_firstOrder_vanishes hg_sum (hsub.1 t ht) b, ?_⟩
  rw [show (∫ x, deriv (fun τ ↦ φ τ x) t ∂μ) =
      ∑ i : Fin K, b.1 i * ∫ x, deriv (fun τ ↦ φ τ x) t ∂μ by
        rw [← Finset.sum_mul, b.2.2, one_mul], ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ by
    rw [← mul_add]; refine mul_nonneg (b.2.1 i) ?_
    rw [pdeGeneratorAt_def]
    simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero, zero_add]
    rw [trace_expectMatrix_mul_stepSecondMoment_sub hH_int i (a_strat t),
      ← MeasureTheory.integral_const_mul, ← integral_add hdt_int]
    · exact integral_nonneg fun x ↦ hsub.2.2.2.1 t ht x i
    · refine Integrable.const_mul ?_ _; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      exact integrable_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ (hH_int p q).mul_const _

end SubsolutionLift

/-! ### Section 2: Balanced Adversary Strategy and Regret Lower Bound (Proposition 5.1) -/

section SubsolutionLowerBound

/-- Open-loop balanced adversary strategy $\alpha^* = (\alpha^*_0, \dots, \alpha^*_{T-1})$ defined
by $\alpha^*_n := a_{t_n}$ with $t_n = n / T$. -/
@[expose] def subsolutionAdvStrategy {K : ℕ} (a_strat : ℝ → AdvDist K) (T : ℕ) : AdvStrategy K T :=
  fun s ↦ ⟨fun _ ↦ a_strat ((s.1 : ℝ) / (T : ℝ)), measurable_const⟩

/-- Evaluation formula for `subsolutionAdvStrategy`. -/
@[simp, grind =]
lemma subsolutionAdvStrategy_apply {K : ℕ} (a_strat : ℝ → AdvDist K) (T : ℕ)
    (s : Fin T) (h : History K s.1) :
    (subsolutionAdvStrategy a_strat T s).1 h = a_strat ((s.1 : ℝ) / (T : ℝ)) := rfl

private def offsetSubsolutionAdvStrategy {K : ℕ} (a_strat : ℝ → AdvDist K) (T n k : ℕ) :
    AdvStrategy K k :=
  fun s ↦ ⟨fun _ ↦ a_strat (((n + s.1 : ℕ) : ℝ) / (T : ℝ)), measurable_const⟩

private lemma tailAdv_offsetSubsolutionAdvStrategy {K : ℕ} (a_strat : ℝ → AdvDist K)
    (T n k : ℕ) (m : Prob K) (a₀ : AdvDist K) (y₀ : Signal K) :
    tailAdv m a₀ y₀ (offsetSubsolutionAdvStrategy a_strat T n (k + 1)) =
      offsetSubsolutionAdvStrategy a_strat T (n + 1) k := by
  ext s h j
  change (a_strat (((n + (s.succ : ℕ) : ℕ) : ℝ) / (T : ℝ))).1 j =
    (a_strat ((((n + 1) + (s : ℕ) : ℕ) : ℝ) / (T : ℝ))).1 j
  rw [show n + (s.succ : ℕ) = (n + 1) + (s : ℕ) by simp; omega]

private lemma integrable_norm_cube_shiftMeasure_sub {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K)) (v : E K) :
    Integrable (fun x : E K ↦ ‖x‖ ^ 3) (shiftMeasure m v : Meas K) := by
  have hcont : Continuous (fun x : E K ↦ ‖x‖ ^ 3) := by fun_prop
  rw [toMeasure_shiftMeasure, integrable_map_measure hcont.aestronglyMeasurable
    (continuous_add_const v).measurable.aemeasurable]
  refine (((integrable_const (‖v‖ ^ 3)).add hm).const_mul 4).mono'
    (hcont.comp (continuous_add_const v)).aestronglyMeasurable (.of_forall fun x ↦ by
      dsimp only [Function.comp_apply, Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x v) 3
      nlinarith [sq_nonneg (‖x‖ - ‖v‖), norm_nonneg x, norm_nonneg v])

private lemma integrable_norm_cube_scaleMeasure_sub {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K)) (r : ℝ) :
    Integrable (fun x : E K ↦ ‖x‖ ^ 3) (scaleMeasure m r : Meas K) := by
  rw [toMeasure_scaleMeasure, integrable_map_measure (by fun_prop :
      Continuous (fun x : E K ↦ ‖x‖ ^ 3)).aestronglyMeasurable
      (continuous_const_smul r).measurable.aemeasurable,
    show ((fun x : E K ↦ ‖x‖ ^ 3) ∘ fun x ↦ r • x) = fun x ↦ |r| ^ 3 * ‖x‖ ^ 3 from
      funext fun x ↦ by simp [norm_smul, Real.norm_eq_abs, mul_pow]]
  exact hm.const_mul (|r| ^ 3)

private lemma integrable_norm_cube_updateBelief_sub {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K)) (a : AdvDist K) (y : Signal K) :
    Integrable (fun x : E K ↦ ‖x‖ ^ 3) (updateBelief m a y : Meas K) := by
  by_cases h0 : hatAdv a y = 0
  · rw [toMeasure_updateBelief_eq_zero m h0]; exact integrable_dirac (by simp)
  · rw [toMeasure_updateBelief_of_ne_zero m h0]; exact integrable_finsetSum_measure.mpr fun j _ ↦
      (integrable_norm_cube_shiftMeasure_sub hm (stepVec y.1 j)).smul_measure ENNReal.ofReal_ne_top

private lemma integrable_norm_of_cube_sub {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K)) :
    Integrable (fun x : E K ↦ ‖x‖) (m : Meas K) :=
  ((integrable_const (1 : ℝ)).add hm).mono' continuous_norm.aestronglyMeasurable
    (.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
      rcases le_or_gt ‖x‖ 1 with h | h <;> nlinarith [pow_nonneg (norm_nonneg x) 3, sq_nonneg ‖x‖])

private lemma integrable_norm_sq_of_cube_sub {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K)) :
    Integrable (fun x : E K ↦ ‖x‖ ^ 2) (m : Meas K) :=
  ((integrable_const (1 : ℝ)).add hm).mono'
    (by fun_prop : Continuous (fun x : E K ↦ ‖x‖ ^ 2)).aestronglyMeasurable (.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rcases le_or_gt ‖x‖ 1 with h | h <;>
        nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg x) 3, sq_nonneg ‖x‖])

private lemma integrable_maxCoord_of_cube_sub {K : ℕ} {m : Prob K}
    (hm : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K)) :
    Integrable (maxCoord (K := K)) (m : Meas K) :=
  (integrable_norm_of_cube_sub hm).mono' (continuous_maxCoord K).aestronglyMeasurable
    (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; by_cases hK : 0 < K
      · obtain ⟨i, hi⟩ := exists_eq_maxCoord hK x
        rw [hi, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
      · simp [maxCoord_def, hK])

private lemma scaleMeasure_updateBelief_eq_rescaledUpdate_sub {K T : ℕ} (hT : 0 < T)
    (m : Prob K) (a : AdvDist K) (y : Signal K) :
    scaleMeasure (updateBelief m a y) ((Real.sqrt T)⁻¹) =
      rescaledUpdate (scaleMeasure m ((Real.sqrt T)⁻¹)) a y T := by
  rw [rescaledUpdate_def, scaleMeasure_mul,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)).ne', scaleMeasure_one]

private lemma contDiff_phi_space_three {K : ℕ} {φ : ℝ → E K → ℝ} {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ContDiff ℝ 3 (φ t) := by
  obtain ⟨_, _, ⟨ε, hε, hC3⟩, _⟩ := hgrowth
  exact contDiff_iff_contDiffAt.mpr fun x ↦ (hC3.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    ⟨⟨by linarith [ht.1], ht.2⟩, mem_univ x⟩)).comp x (contDiff_const.prodMk contDiff_id).contDiffAt

private lemma exists_norm_iteratedFDeriv_two_le_linear_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ M ≥ 0, ∀ x : E K, ‖iteratedFDeriv ℝ 2 (φ t) x‖ ≤ M * (1 + ‖x‖) := by
  have hd2 := (contDiff_phi_space_three hgrowth ht).differentiable_iteratedFDeriv (m := 2)
    (by norm_num)
  have hbound3 : ∀ z : E K, ‖fderiv ℝ (iteratedFDeriv ℝ 2 (φ t)) z‖ ≤ C * (1 - t)⁻¹ := fun z ↦ by
    rw [norm_fderiv_iteratedFDeriv]
    linarith [(hgrowth.2.2.2 t ht z).2, norm_nonneg (fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t)]
  refine ⟨max ‖iteratedFDeriv ℝ 2 (φ t) 0‖ (C * (1 - t)⁻¹),
    le_trans (norm_nonneg _) (le_max_left _ _), fun x ↦ ?_⟩
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hd2 z)
    (fun z _ ↦ hbound3 z) (mem_univ (0 : E K)) (mem_univ x)
  rw [sub_zero] at hmv
  have htri := norm_sub_norm_le (iteratedFDeriv ℝ 2 (φ t) x) (iteratedFDeriv ℝ 2 (φ t) 0)
  nlinarith [le_max_left ‖iteratedFDeriv ℝ 2 (φ t) 0‖ (C * (1 - t)⁻¹),
    le_max_right ‖iteratedFDeriv ℝ 2 (φ t) 0‖ (C * (1 - t)⁻¹), norm_nonneg x]

private lemma exists_abs_hessianMatrix_le_linear_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ M ≥ 0, ∀ (x : E K) (p q : Fin K), |hessianMatrix φ t x p q| ≤ M * (1 + ‖x‖) := by
  obtain ⟨M, hM, hbd⟩ := exists_norm_iteratedFDeriv_two_le_linear_sub hgrowth ht
  refine ⟨M, hM, fun x p q ↦ ?_⟩
  have hep : ∀ r : Fin K, ‖basisVec K r‖ = 1 := fun r ↦ by
    rw [basisVec_def, PiLp.norm_single, norm_one]
  rw [show hessianMatrix φ t x p q = iteratedFDeriv ℝ 2 (φ t) x ![basisVec K p, basisVec K q] by
      rw [iteratedFDeriv_two_apply, hessianMatrix_apply]; rfl, ← Real.norm_eq_abs]
  exact ((iteratedFDeriv ℝ 2 (φ t) x).le_opNorm _).trans
    (by simpa [Fin.prod_univ_two, hep] using hbd x)

private lemma exists_norm_fderiv_le_quad_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ M ≥ 0, ∀ x : E K, ‖fderiv ℝ (φ t) x‖ ≤ M * (1 + ‖x‖ ^ 2) := by
  have hd1 := (contDiff_phi_space_three hgrowth ht).differentiable_iteratedFDeriv (m := 1)
    (by norm_num)
  obtain ⟨M₂, hM₂, hbd₂⟩ := exists_norm_iteratedFDeriv_two_le_linear_sub hgrowth ht
  refine ⟨‖fderiv ℝ (φ t) 0‖ + 2 * M₂, by positivity, fun x ↦ ?_⟩
  have hseg : ∀ z ∈ segment ℝ (0 : E K) x,
      ‖fderiv ℝ (iteratedFDeriv ℝ 1 (φ t)) z‖ ≤ M₂ * (1 + ‖x‖) := fun z hz ↦ by
    obtain ⟨θ, hθ, rfl⟩ := segment_eq_image ℝ (0 : E K) x ▸ hz
    simp only [smul_zero, zero_add, norm_fderiv_iteratedFDeriv]
    have hnz : ‖θ • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ.1]; exact mul_le_of_le_one_left (norm_nonneg x) hθ.2
    exact (hbd₂ (θ • x)).trans (mul_le_mul_of_nonneg_left (by linarith) hM₂)
  have hmv := (convex_segment (0 : E K) x).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hd1 z) hseg (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  rw [sub_zero] at hmv
  have htri := norm_sub_norm_le (iteratedFDeriv ℝ 1 (φ t) x) (iteratedFDeriv ℝ 1 (φ t) 0)
  rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at htri
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg (fderiv ℝ (φ t) 0)]

private lemma exists_abs_spatialGrad_le_quad_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ M ≥ 0, ∀ (x : E K) (p : Fin K), |spatialGrad φ t x p| ≤ M * (1 + ‖x‖ ^ 2) := by
  obtain ⟨M, hM, hbd⟩ := exists_norm_fderiv_le_quad_sub hgrowth ht
  refine ⟨M, hM, fun x p ↦ ?_⟩
  rw [spatialGrad_apply, ← Real.norm_eq_abs]
  exact ((fderiv ℝ (φ t) x).le_opNorm _).trans
    (by rw [basisVec_def, PiLp.norm_single, norm_one, mul_one]; exact hbd x)

private lemma exists_abs_phi_zero_le_cube_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) :
    ∃ M ≥ 0, ∀ x : E K, |φ 0 x| ≤ M * (1 + ‖x‖ ^ 3) := by
  have ht0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hd0 := ((contDiff_phi_space_three hgrowth ht0).of_le (by norm_num)).differentiable
    one_ne_zero
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_norm_fderiv_le_quad_sub hgrowth ht0
  refine ⟨|φ 0 0| + 2 * M₁, by positivity, fun x ↦ ?_⟩
  have hseg : ∀ z ∈ segment ℝ (0 : E K) x, ‖fderiv ℝ (φ 0) z‖ ≤ M₁ * (1 + ‖x‖ ^ 2) := fun z hz ↦ by
    obtain ⟨θ, hθ, rfl⟩ := segment_eq_image ℝ (0 : E K) x ▸ hz
    simp only [smul_zero, zero_add]
    have hnz : ‖θ • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ.1]; exact mul_le_of_le_one_left (norm_nonneg x) hθ.2
    exact (hbd₁ (θ • x)).trans (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (θ • x)]) hM₁)
  have hmv := (convex_segment (0 : E K) x).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hd0 z) hseg (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  rw [sub_zero, Real.norm_eq_abs] at hmv
  have htri := abs_sub_abs_le_abs_sub (φ 0 x) (φ 0 0)
  have hcube : (1 + ‖x‖ ^ 2) * ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 3) := by
    rcases le_or_gt ‖x‖ 1 with h | h <;> nlinarith [norm_nonneg x, pow_nonneg (norm_nonneg x) 3]
  nlinarith [abs_nonneg (φ 0 0), pow_nonneg (norm_nonneg x) 3]

private lemma exists_abs_deriv_time_le_linear_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∃ M ≥ 0, ∀ x : E K, |deriv (fun τ ↦ φ τ x) t| ≤ M * (1 + ‖x‖) := by
  obtain ⟨hC0, _, ⟨ε, hε, hC3⟩, hbounds⟩ := hgrowth
  let F : ℝ × E K → ℝ := Function.uncurry φ
  have hopen : IsOpen (Set.Ioo (-ε) 1 ×ˢ (Set.univ : Set (E K))) := isOpen_Ioo.prod isOpen_univ
  have hmem : ∀ z : E K, (t, z) ∈ Set.Ioo (-ε) 1 ×ˢ (Set.univ : Set (E K)) := fun z ↦
    ⟨⟨by linarith [ht.1], ht.2⟩, mem_univ z⟩
  let g : E K → ℝ := fun z ↦ deriv (fun τ ↦ φ τ z) t
  have hg_eq : ∀ z : E K, g z = fderiv ℝ F (t, z) (1, 0) := fun z ↦ by
    have hd : DifferentiableAt ℝ F (t, z) :=
      ((hC3.contDiffAt (hopen.mem_nhds (hmem z))).of_le (by norm_num)).differentiableAt one_ne_zero
    exact (hd.hasFDerivAt.comp t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const z t))).hasDerivAt.deriv
  have hfd_F : ∀ z : E K, DifferentiableAt ℝ (fderiv ℝ F) (t, z) := fun z ↦
    (((hC3.contDiffAt (hopen.mem_nhds (hmem z))).fderiv_right (m := 1)
      (by norm_num)).of_le (by norm_num)).differentiableAt one_ne_zero
  have hg_fderiv : ∀ z : E K, HasFDerivAt g
      (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E K))).comp
        (fderiv ℝ (fderiv ℝ F) (t, z))).comp (ContinuousLinearMap.inr ℝ ℝ (E K))) z := fun z ↦
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E K))).hasFDerivAt.comp z
      ((hfd_F z).hasFDerivAt.comp z ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)))
      ).congr_of_eventuallyEq (.of_forall hg_eq)
  have hmix_eq : ∀ (z v : E K), fderiv ℝ (fderiv ℝ F) (t, z) (1, 0) (0, v) =
      fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t 1 v := fun z v ↦ by
    have hev_fd : (fun τ : ℝ ↦ fderiv ℝ (φ τ) z) =ᶠ[𝓝 t]
        fun τ ↦ (fderiv ℝ F (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ (E K)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith [ht.1], ht.2⟩) fun τ hτ ↦
        ((((hC3.contDiffAt (hopen.mem_nhds ⟨hτ, mem_univ z⟩)).of_le (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt.comp z
            ((hasFDerivAt_const τ z).prodMk (hasFDerivAt_id z))).fderiv
    let precomp : (ℝ × E K →L[ℝ] ℝ) →L[ℝ] (E K →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (E K) (ℝ × E K) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ (E K))
    have hcomp_t : HasFDerivAt (fun τ ↦ fderiv ℝ (φ τ) z)
        ((precomp.comp (fderiv ℝ (fderiv ℝ F) (t, z))).comp
          (ContinuousLinearMap.inl ℝ ℝ (E K))) t :=
      (precomp.hasFDerivAt.comp t
        ((hfd_F z).hasFDerivAt.comp t ((hasFDerivAt_id t).prodMk (hasFDerivAt_const z t)))
        ).congr_of_eventuallyEq hev_fd
    rw [hcomp_t.fderiv]; rfl
  have hnorm_g : ∀ z : E K, ‖fderiv ℝ g z‖ ≤ C * (1 - t)⁻¹ := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hC0.le (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))) fun v ↦ ?_
    rw [(hg_fderiv z).fderiv]; simp only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply]
    rw [((hC3.contDiffAt (hopen.mem_nhds (hmem z))).isSymmSndFDerivAt (by norm_num)).eq
      ((0 : ℝ), v) ((1 : ℝ), (0 : E K)), hmix_eq z v]
    have h1 : ‖fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t 1‖ ≤
        ‖fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t‖ := by
      simpa using (fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t).le_opNorm (1 : ℝ)
    have hbd_t : ‖fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t‖ ≤ C * (1 - t)⁻¹ := by
      linarith [(hbounds t ht z).2, norm_nonneg (iteratedFDeriv ℝ 3 (φ t) z)]
    exact ((fderiv ℝ (fun τ ↦ fderiv ℝ (φ τ) z) t 1).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (h1.trans hbd_t) (norm_nonneg v))
  refine ⟨max |g 0| (C * (1 - t)⁻¹), le_trans (abs_nonneg _) (le_max_left _ _), fun x ↦ ?_⟩
  have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hg_fderiv z).differentiableAt) (fun z _ ↦ hnorm_g z)
    (mem_univ (0 : E K)) (mem_univ x)
  rw [sub_zero, Real.norm_eq_abs] at hmv
  nlinarith [abs_sub_abs_le_abs_sub (g x) (g 0), le_max_left |g 0| (C * (1 - t)⁻¹),
    le_max_right |g 0| (C * (1 - t)⁻¹), norm_nonneg x]

private lemma integral_one_sub_rpow {s p : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (hp : p ≠ -1) :
    IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ p) volume 0 s ∧
    ∫ r in (0 : ℝ)..s, (1 - r) ^ p = (1 - (1 - s) ^ (p + 1)) / (p + 1) := by
  have hint : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ p) volume 0 s :=
    ContinuousOn.intervalIntegrable (uIcc_of_le hs0 ▸ ContinuousOn.rpow_const
      (continuousOn_const.sub continuousOn_id) fun r hr ↦ Or.inl (by linarith [hr.2]))
  refine ⟨hint, ?_⟩
  have hp1 : p + 1 ≠ 0 := by intro h; exact hp (by linarith)
  have hant : ∀ r ∈ Set.uIcc (0 : ℝ) s,
      HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ (p + 1)) / (p + 1)) ((1 - r) ^ p) r := fun r hr ↦ by
    have hpos : 0 < 1 - r := by linarith [(uIcc_of_le hs0 ▸ hr).2]
    refine ((((by simpa using (hasDerivAt_id r).const_sub (1 : ℝ) :
        HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) r).rpow_const (p := p + 1)
        (Or.inl hpos.ne')).neg).div_const (p + 1)).congr_deriv ?_
    rw [add_sub_cancel_right]; field_simp [hp1]
  have h := integral_eq_sub_of_hasDerivAt hant hint
  simp only [sub_zero, Real.one_rpow] at h; rw [h]; ring

private lemma exists_abs_phi_le_cube_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) :
    ∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : E K, |φ t x| ≤ M * (1 + ‖x‖ ^ 3) := by
  obtain ⟨M₀, hM₀, hbd₀⟩ := exists_abs_phi_zero_le_cube_sub hgrowth
  obtain ⟨Mdt, hMdt, hbd_dt⟩ := exists_abs_deriv_time_le_linear_sub hgrowth ⟨le_rfl, zero_lt_one⟩
  obtain ⟨hC0, hcont_on, ⟨ε, hε, hC3⟩, hbounds⟩ := hgrowth
  let M : ℝ := M₀ + 2 * Mdt + 4 * C
  have hico_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ x : E K, |φ t x| ≤ M * (1 + ‖x‖ ^ 3) := by
    intro t ht x
    let g : ℝ → ℝ := fun τ ↦ φ τ x
    have hg_c3 : ContDiffOn ℝ 3 g (Set.Ioo (-ε) 1) :=
      hC3.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun τ hτ ↦ ⟨hτ, mem_univ x⟩
    have hsub_t : Set.Icc (0 : ℝ) t ⊆ Set.Ioo (-ε) 1 := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
    have hc1 : ContDiffOn ℝ 2 (deriv g) (Set.Ioo (-ε) 1) :=
      (hg_c3.derivWithin isOpen_Ioo.uniqueDiffOn (by norm_num)).congr fun r hr ↦
        (derivWithin_of_isOpen isOpen_Ioo hr).symm
    have hd1 : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (deriv g s) s := fun s hs ↦
      (((hg_c3.contDiffAt (isOpen_Ioo.mem_nhds (hsub_t hs))).of_le (by norm_num)).differentiableAt
        one_ne_zero).hasDerivAt
    have hd2 : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt (deriv g) (iteratedDeriv 2 g s) s :=
      fun s hs ↦ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (((hc1.contDiffAt (isOpen_Ioo.mem_nhds (hsub_t hs))).of_le
          one_le_two).differentiableAt one_ne_zero).hasDerivAt
    have hc_d2 : ContinuousOn (iteratedDeriv 2 g) (Set.Icc (0 : ℝ) t) :=
      ((hg_c3.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn).congr
        (iteratedDerivWithin_of_isOpen isOpen_Ioo).symm).mono hsub_t
    have hderiv_bd : ∀ s ∈ Set.Icc (0 : ℝ) t,
        |deriv g s| ≤ |deriv g 0| + 2 * C * (1 - s) ^ (-(1 : ℝ) / 2) := fun s hs ↦ by
      obtain ⟨hint_pow, hval_pow⟩ :=
        integral_one_sub_rpow hs.1 (lt_of_le_of_lt hs.2 ht.2) (p := -(3 : ℝ) / 2) (by norm_num)
      have hdiff_bd : |deriv g s - deriv g 0| ≤ 2 * C * (1 - s) ^ (-(1 : ℝ) / 2) := by
        rw [← integral_eq_sub_of_hasDerivAt
          (fun r hr ↦ hd2 r ⟨(uIcc_of_le hs.1 ▸ hr).1, (uIcc_of_le hs.1 ▸ hr).2.trans hs.2⟩)
          (ContinuousOn.intervalIntegrable (uIcc_of_le hs.1 ▸ hc_d2.mono
            (Set.Icc_subset_Icc_right hs.2)))]
        calc |∫ r in (0 : ℝ)..s, iteratedDeriv 2 g r|
            ≤ ∫ r in (0 : ℝ)..s, |iteratedDeriv 2 g r| :=
              intervalIntegral.abs_integral_le_integral_abs hs.1
          _ ≤ ∫ r in (0 : ℝ)..s, C * (1 - r) ^ (-(3 : ℝ) / 2) :=
              intervalIntegral.integral_mono_on hs.1
                (ContinuousOn.intervalIntegrable (uIcc_of_le hs.1 ▸ (hc_d2.mono
                  (Set.Icc_subset_Icc_right hs.2)).abs)) (hint_pow.const_mul C)
                fun r hr ↦ (hbounds r ⟨hr.1, by linarith [hr.2, hs.2, ht.2]⟩ x).1
          _ = C * ((1 - (1 - s) ^ (-(1 : ℝ) / 2)) / (-(1 : ℝ) / 2)) := by
              rw [intervalIntegral.integral_const_mul, hval_pow,
                show -(3 : ℝ) / 2 + 1 = -(1 : ℝ) / 2 by ring]
          _ ≤ 2 * C * (1 - s) ^ (-(1 : ℝ) / 2) := by linarith
      linarith [abs_sub_abs_le_abs_sub (deriv g s) (deriv g 0)]
    have hc_d1 : ContinuousOn (deriv g) (Set.Icc (0 : ℝ) t) := fun s hs ↦
      (hd2 s hs).continuousAt.continuousWithinAt
    obtain ⟨hint_half, hval_half⟩ :=
      integral_one_sub_rpow ht.1 ht.2 (p := -(1 : ℝ) / 2) (by norm_num)
    have hgt_diff : |g t - g 0| ≤ |deriv g 0| + 4 * C := by
      rw [← integral_eq_sub_of_hasDerivAt (fun s hs ↦ hd1 s (uIcc_of_le ht.1 ▸ hs))
        (ContinuousOn.intervalIntegrable (uIcc_of_le ht.1 ▸ hc_d1))]
      calc |∫ s in (0 : ℝ)..t, deriv g s|
          ≤ ∫ s in (0 : ℝ)..t, |deriv g s| := intervalIntegral.abs_integral_le_integral_abs ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, (|deriv g 0| + 2 * C * (1 - s) ^ (-(1 : ℝ) / 2)) :=
            intervalIntegral.integral_mono_on ht.1
              (ContinuousOn.intervalIntegrable (uIcc_of_le ht.1 ▸ hc_d1.abs))
              (intervalIntegrable_const.add (hint_half.const_mul (2 * C))) hderiv_bd
        _ = t * |deriv g 0| + 2 * C * ((1 - (1 - t) ^ ((1 : ℝ) / 2)) / ((1 : ℝ) / 2)) := by
            rw [intervalIntegral.integral_add intervalIntegrable_const
                (hint_half.const_mul (2 * C)),
              intervalIntegral.integral_const, sub_zero, smul_eq_mul,
              intervalIntegral.integral_const_mul, hval_half,
              show -(1 : ℝ) / 2 + 1 = (1 : ℝ) / 2 by ring]
        _ ≤ |deriv g 0| + 4 * C := by
            nlinarith [Real.rpow_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ((1 : ℝ) / 2),
              abs_nonneg (deriv g 0), ht.2]
    have h1x : 1 + ‖x‖ ≤ 2 * (1 + ‖x‖ ^ 3) := by
      rcases le_or_gt ‖x‖ 1 with h | h <;> nlinarith [pow_nonneg (norm_nonneg x) 3, sq_nonneg ‖x‖]
    dsimp only [M, g] at hgt_diff ⊢
    nlinarith [abs_sub_abs_le_abs_sub (φ t x) (φ 0 x), hbd_dt x, hbd₀ x,
      pow_nonneg (norm_nonneg x) 3]
  refine ⟨M, by positivity, fun t ht x ↦ ?_⟩
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · exact hico_bound t ⟨ht.1, hlt⟩ x
  · have hc_abs : ContinuousOn (fun τ : ℝ ↦ |φ τ x|) (Set.Icc (0 : ℝ) 1) :=
      (hcont_on.comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ ↦ ⟨hτ, mem_univ x⟩).abs
    have : (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
    exact le_of_tendsto ((hc_abs 1 ⟨zero_le_one, le_rfl⟩).mono_left
      (nhdsWithin_mono 1 Set.Ico_subset_Icc_self))
      (eventually_nhdsWithin_of_forall fun τ hτ ↦ hico_bound τ hτ x)

private lemma integrable_phi_add_const_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {m : Prob K} (hm : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K)) (v : E K) :
    Integrable (fun x : E K ↦ φ t (x + v)) (m : Meas K) := by
  obtain ⟨M, hM, hbd⟩ := exists_abs_phi_le_cube_sub hgrowth
  have hcont : Continuous (fun x : E K ↦ φ t (x + v)) :=
    (hgrowth.2.1.comp_continuous (continuous_const.prodMk continuous_id)
      fun x ↦ ⟨ht, mem_univ x⟩).comp (continuous_add_const v)
  refine (((integrable_const (1 + 4 * ‖v‖ ^ 3)).add (hm.const_mul 4)).const_mul M).mono'
    hcont.aestronglyMeasurable (.of_forall fun x ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x v) 3
      exact (hbd t ht (x + v)).trans (mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (‖x‖ - ‖v‖), norm_nonneg x, norm_nonneg v]) hM))

private lemma integrable_phi_of_cube_sub {K : ℕ} {φ : ℝ → E K → ℝ}
    {C : ℝ} (hgrowth : HasDerivativeGrowth φ C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {m : Prob K} (hm : Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K)) :
    Integrable (φ t) (m : Meas K) := by simpa using integrable_phi_add_const_sub hgrowth ht hm 0

private lemma backward_inductive_lowerBound {K : ℕ} {φ : ℝ → E K → ℝ}
    {a_strat : ℝ → AdvDist K} (hsub : IsSimplePDESubsolution φ a_strat) {C : ℝ}
    (hgrowth : HasDerivativeGrowth φ C) {T : ℕ} (hT : 0 < T) :
    ∀ (k : ℕ), k ≤ T → ∀ (m : Prob K),
      Integrable (fun x : E K ↦ ‖x‖ ^ 3) (m : Meas K) →
      ∀ β : ForecasterStrategy K k,
        (∫ x, φ (((T - k : ℕ) : ℝ) / (T : ℝ)) x
            ∂(scaleMeasure m ((Real.sqrt T)⁻¹) : Meas K)) -
          ∑ r ∈ Finset.Ico (T - k) T,
            taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T r ≤
          (Real.sqrt T)⁻¹ *
            regret k m (offsetSubsolutionAdvStrategy a_strat T (T - k) k) β
  | 0, _, m, hm, β => by
      rw [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, sub_zero,
        div_self (Nat.cast_pos.mpr hT).ne', regret_zero]
      have hm_sc := integrable_norm_cube_scaleMeasure_sub hm ((Real.sqrt T)⁻¹)
      rw [show (Real.sqrt T)⁻¹ * ∫ x, maxCoord x ∂(m : Meas K) =
          ∫ x, maxCoord x ∂(scaleMeasure m ((Real.sqrt T)⁻¹) : Meas K) by
        rw [integral_scaleMeasure _ _ (continuous_maxCoord K).aestronglyMeasurable]
        simp_rw [maxCoord_smul_nonneg _ (inv_nonneg.mpr (Real.sqrt_nonneg T))]
        rw [MeasureTheory.integral_const_mul]]
      exact integral_mono (integrable_phi_of_cube_sub hgrowth ⟨zero_le_one, le_rfl⟩ hm_sc)
        (integrable_maxCoord_of_cube_sub hm_sc) fun x ↦ hsub.2.2.2.2.1 x
  | k + 1, hk, m, hm, β => by
      have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      set n : ℕ := T - (k + 1)
      have hn_lt : n < T := by omega
      have hn1_eq : T - k = n + 1 := by omega
      set tn : ℝ := (n : ℝ) / (T : ℝ); set tn1 : ℝ := ((n + 1 : ℕ) : ℝ) / (T : ℝ)
      have htn_ico : tn ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one hTR).mpr (by exact_mod_cast hn_lt)⟩
      have htn_icc : tn ∈ Set.Icc (0 : ℝ) 1 := ⟨htn_ico.1, htn_ico.2.le⟩
      have htn1_icc : tn1 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hTR).mpr (by exact_mod_cast Nat.succ_le_of_lt hn_lt)⟩
      let α_cur := offsetSubsolutionAdvStrategy a_strat T n (k + 1)
      let a_n : AdvDist K := a_strat tn; let b₀ : ForecasterDist K := (β 0).1 (initHistory m)
      let μtilde : Prob K := scaleMeasure m ((Real.sqrt T)⁻¹)
      have : IsProbabilityMeasure (μtilde : Meas K) := μtilde.prop
      have hμtilde_cube := integrable_norm_cube_scaleMeasure_sub hm ((Real.sqrt T)⁻¹)
      have hμtilde_norm := integrable_norm_of_cube_sub hμtilde_cube
      have hμtilde_sq := integrable_norm_sq_of_cube_sub hμtilde_cube
      rw [regret_succ m (integrable_maxCoord_of_cube_sub hm) α_cur β,
        show (α_cur 0).1 (initHistory m) = a_n by
        dsimp only [α_cur, offsetSubsolutionAdvStrategy, a_n, tn]; simp, Finset.mul_sum]
      set C' : ℝ := (1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C
      have hterm_ge : ∀ y : Signal K, b₀.1 y.1 * hatAdv a_n y *
          ((∫ z, φ tn1 z ∂(rescaledUpdate μtilde a_n y T : Meas K)) -
            ∑ r ∈ Finset.Ico (n + 1) T, taylorErrorTerm C' T r) ≤
          (Real.sqrt T)⁻¹ * (b₀.1 y.1 * hatAdv a_n y * regret k (updateBelief m a_n y)
            (tailAdv m a_n y α_cur) (tailForecaster m a_n y β)) := fun y ↦ by
        have ih := backward_inductive_lowerBound hsub hgrowth hT k (by omega)
          (updateBelief m a_n y) (integrable_norm_cube_updateBelief_sub hm a_n y)
          (tailForecaster m a_n y β)
        rw [hn1_eq, ← tailAdv_offsetSubsolutionAdvStrategy a_strat T n k m a_n y,
          scaleMeasure_updateBelief_eq_rescaledUpdate_sub hT m a_n y] at ih
        exact (mul_le_mul_of_nonneg_left ih
          (mul_nonneg (b₀.2.nonneg y.1) (hatAdv_nonneg a_n y))).trans_eq (by ring)
      have hsum_ba : ∑ y : Signal K, b₀.1 y.1 * hatAdv a_n y = 1 := by
        rw [sum_signal]; simp_rw [← mul_add, hatAdv_true, hatAdv_false,
          Finset.sum_filter_add_sum_filter_not, a_n.2.2, mul_one, b₀.2.2]
      have hsum_y : (∑ y : Signal K, b₀.1 y.1 * hatAdv a_n y *
          ((∫ z, φ tn1 z ∂(rescaledUpdate μtilde a_n y T : Meas K)) -
            ∑ r ∈ Finset.Ico (n + 1) T, taylorErrorTerm C' T r)) =
          (∑ i : Fin K, b₀.1 i * ∑ j : Finset (Fin K), a_n.1 j *
            ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K)) -
          ∑ r ∈ Finset.Ico (n + 1) T, taylorErrorTerm C' T r := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; congr 1
        · rw [sum_signal]
          have hφ_tn1_cont : Continuous (φ tn1) :=
            hgrowth.2.1.comp_continuous (continuous_const.prodMk continuous_id)
              fun x ↦ ⟨htn1_icc, mem_univ x⟩
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hbranch : ∀ b : Bool, hatAdv a_n (i, b) *
              (∫ z, φ tn1 z ∂(rescaledUpdate μtilde a_n (i, b) T : Meas K)) =
              ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, b)),
                a_n.1 j * ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K) :=
            fun b ↦ by
              by_cases hy0 : hatAdv a_n (i, b) = 0
              · rw [hy0, zero_mul]; refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
                rw [hatAdv_def] at hy0
                simp [le_antisymm ((Finset.single_le_sum (fun j' _ ↦ a_n.2.1 j') hj).trans_eq hy0)
                  (a_n.2.1 j)]
              · rw [toMeasure_rescaledUpdate_of_ne_zero hT μtilde a_n hy0,
                  integral_finsetSum_measure fun j _ ↦ (integrable_phi_of_cube_sub hgrowth htn1_icc
                    (integrable_norm_cube_shiftMeasure_sub hμtilde_cube _)).smul_measure
                    ENNReal.ofReal_ne_top, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by
                  rw [MeasureTheory.integral_smul_measure, smul_eq_mul,
                    ENNReal.toReal_ofReal (div_nonneg (a_n.2.nonneg j) (hatAdv_nonneg a_n (i, b))),
                    ← mul_assoc, mul_div_cancel₀ _ hy0,
                    integral_shiftMeasure μtilde ((Real.sqrt T)⁻¹ • stepVec i j)
                      hφ_tn1_cont.aestronglyMeasurable]
          dsimp only; rw [mul_assoc, mul_assoc, ← mul_add, hbranch true, hbranch false,
            show Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)) =
              Finset.univ.filter (fun j : Finset (Fin K) ↦ ¬signalOf i j = (i, true)) by
              ext j; simp [signalOf_def],
            Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ signalOf i j = (i, true))]
        · rw [← Finset.sum_mul, hsum_ba, one_mul]
      have hcd2 : ContDiff ℝ 2 (φ tn) := hsub.2.1 tn htn_ico
      have h1_tn : Differentiable ℝ (φ tn) := (hcd2.of_le one_le_two).differentiable one_ne_zero
      have hgrad_cont : Continuous (spatialGrad φ tn) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin K ↦ ℝ)).symm.continuous.comp
          (continuous_pi fun p ↦ ((ContinuousLinearMap.apply ℝ ℝ (basisVec K p)).continuous.comp
            (hcd2.continuous_fderiv two_ne_zero)).congr fun x ↦ (spatialGrad_apply φ tn x p).symm)
      have hhess_cont : Continuous (hessianMatrix φ tn) :=
        continuous_matrix fun p q ↦ by
          simp only [hessianMatrix_apply]
          exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec K q)).comp
            (ContinuousLinearMap.apply ℝ (E K →L[ℝ] ℝ) (basisVec K p))).continuous.comp
            ((hcd2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
      have hdt_cont : Continuous (fun x : E K ↦ deriv (fun τ ↦ φ τ x) tn) := by
        obtain ⟨ε, _, hC3⟩ := hgrowth.2.2.1
        have hopen : IsOpen (Set.Ioo (-ε) 1 ×ˢ (Set.univ : Set (E K))) :=
          isOpen_Ioo.prod isOpen_univ
        rw [show (fun x : E K ↦ deriv (fun τ ↦ φ τ x) tn) =
            fun x ↦ fderiv ℝ (Function.uncurry φ) (tn, x) (1, 0) from funext fun x ↦ by
          have hd : DifferentiableAt ℝ (Function.uncurry φ) (tn, x) :=
            ((hC3.contDiffAt (hopen.mem_nhds
              ⟨⟨by linarith [htn_ico.1], htn_ico.2⟩, mem_univ x⟩)).of_le
              (by norm_num)).differentiableAt one_ne_zero
          exact (hd.hasFDerivAt.comp tn
            ((hasFDerivAt_id tn).prodMk (hasFDerivAt_const x tn))).hasDerivAt.deriv]
        exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E K))).continuous.comp
          ((hC3.continuousOn_fderiv_of_isOpen hopen (by norm_num)).comp_continuous
            (continuous_const.prodMk continuous_id)
            fun x ↦ ⟨⟨by linarith [htn_ico.1], htn_ico.2⟩, mem_univ x⟩)
      have hφ_tn_int := integrable_phi_of_cube_sub hgrowth htn_icc hμtilde_cube
      obtain ⟨M_g, _, hg_quad⟩ := exists_abs_spatialGrad_le_quad_sub hgrowth htn_ico
      obtain ⟨M_dt, _, hdt_lin⟩ := exists_abs_deriv_time_le_linear_sub hgrowth htn_ico
      obtain ⟨M_H, _, hH_lin⟩ := exists_abs_hessianMatrix_le_linear_sub hgrowth htn_ico
      have hgrad_int : ∀ p : Fin K, Integrable (fun x : E K ↦ spatialGrad φ tn x p)
          (μtilde : Meas K) := fun p ↦
        (((integrable_const (1 : ℝ)).add hμtilde_sq).const_mul M_g).mono'
          ((EuclideanSpace.proj p).continuous.comp hgrad_cont).aestronglyMeasurable
          (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hg_quad x p)
      have hdt_int : Integrable (fun x : E K ↦ deriv (fun τ ↦ φ τ x) tn) (μtilde : Meas K) :=
        (((integrable_const (1 : ℝ)).add hμtilde_norm).const_mul M_dt).mono'
          hdt_cont.aestronglyMeasurable
          (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hdt_lin x)
      have hH_int : ∀ p q : Fin K, Integrable (fun x : E K ↦ hessianMatrix φ tn x p q)
          (μtilde : Meas K) := fun p q ↦
        (((integrable_const (1 : ℝ)).add hμtilde_norm).const_mul M_H).mono'
          ((continuous_apply_apply p q).comp hhess_cont).aestronglyMeasurable
          (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hH_lin x p q)
      set I_φ : ℝ := ∫ x, φ tn x ∂(μtilde : Meas K)
      set I_dt : ℝ := ∫ x, deriv (fun τ ↦ φ τ x) tn ∂(μtilde : Meas K)
      set err : ℝ := taylorErrorTerm C' T n
      set gvec : E K := expectVec (spatialGrad φ tn) μtilde
      set Hmat : Mat K := expectMatrix (hessianMatrix φ tn) μtilde
      have hstep_ij : ∀ (i : Fin K) (j : Finset (Fin K)),
          I_φ + (Real.sqrt T)⁻¹ * ⟪gvec, stepVec i j⟫_ℝ +
          (T : ℝ)⁻¹ * (I_dt + (1 / 2 : ℝ) *
            dotProduct (stepVec i j).ofLp (Hmat.mulVec (stepVec i j).ofLp)) - err ≤
            ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K) := fun i j ↦ by
        set v : E K := stepVec i j
        have hlin1 : Integrable (fun x : E K ↦ ⟪spatialGrad φ tn x, v⟫_ℝ) (μtilde : Meas K) := by
          simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          exact integrable_finsetSum Finset.univ fun p _ ↦ (hgrad_int p).const_mul _
        have hquad_v : ∀ x : E K, ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ =
            ∑ p : Fin K, ∑ q : Fin K, v p * (hessianMatrix φ tn x p q * v q) := fun x ↦ by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
            Matrix.mulVec, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        have hquad_int : Integrable (fun x : E K ↦
            ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) (μtilde : Meas K) := by
          simp_rw [hquad_v]; exact integrable_finsetSum Finset.univ fun p _ ↦
            integrable_finsetSum Finset.univ fun q _ ↦ ((hH_int p q).mul_const _).const_mul _
        have h1_int : Integrable (fun x : E K ↦
            φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ) (μtilde : Meas K) :=
          hφ_tn_int.add (hlin1.const_mul _)
        have h2_int : Integrable (fun x : E K ↦ (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
            (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ))
            (μtilde : Meas K) := (hdt_int.add (hquad_int.const_mul _)).const_mul _
        have h12_int : Integrable (fun x : E K ↦
            (φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ) + (T : ℝ)⁻¹ *
              (deriv (fun τ ↦ φ τ x) tn + (1 / 2 : ℝ) *
                ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ)) (μtilde : Meas K) :=
          h1_int.add h2_int
        have hmono : (∫ x, (φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ +
              (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
                (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) - err)
              ∂(μtilde : Meas K)) ≤
            ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • v) ∂(μtilde : Meas K) :=
          integral_mono (h12_int.sub (integrable_const err))
            (integrable_phi_add_const_sub hgrowth htn1_icc hμtilde_cube ((Real.sqrt T)⁻¹ • v))
            fun x ↦ by
              linarith [(abs_le.mp (abs_phi_step_taylor_sub_le hgrowth hT hn_lt x v
                (norm_stepVec_le i j))).1]
        have heval_lhs : (∫ x, (φ tn x + (Real.sqrt T)⁻¹ * ⟪spatialGrad φ tn x, v⟫_ℝ +
              (T : ℝ)⁻¹ * (deriv (fun τ ↦ φ τ x) tn +
                (1 / 2 : ℝ) * ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ) - err)
              ∂(μtilde : Meas K)) =
            I_φ + (Real.sqrt T)⁻¹ * ⟪gvec, v⟫_ℝ +
            (T : ℝ)⁻¹ * (I_dt + (1 / 2 : ℝ) * dotProduct v.ofLp (Hmat.mulVec v.ofLp)) - err := by
          rw [integral_sub h12_int (integrable_const err), integral_add h1_int h2_int,
            integral_add hφ_tn_int (hlin1.const_mul _), MeasureTheory.integral_const_mul,
            MeasureTheory.integral_const_mul, integral_add hdt_int (hquad_int.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ,
            smul_eq_mul, one_mul]
          have h_ip : (∫ x, ⟪spatialGrad φ tn x, v⟫_ℝ ∂(μtilde : Meas K)) = ⟪gvec, v⟫_ℝ := by
            simp only [gvec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, expectVec_apply]
            rw [integral_finsetSum_eq_lb Finset.univ (fun p x ↦ v p * spatialGrad φ tn x p)
              fun p _ ↦ (hgrad_int p).const_mul _]
            exact Finset.sum_congr rfl fun p _ ↦ MeasureTheory.integral_const_mul _ _
          have h_qd : (∫ x, ⟪v, Matrix.toEuclideanLin (hessianMatrix φ tn x) v⟫_ℝ
              ∂(μtilde : Meas K)) = dotProduct v.ofLp (Hmat.mulVec v.ofLp) := by
            simp_rw [hquad_v]; rw [integral_finsetSum_eq_lb Finset.univ _ fun p _ ↦
              integrable_finsetSum Finset.univ fun q _ ↦ ((hH_int p q).mul_const _).const_mul _]
            simp only [Hmat, dotProduct, Matrix.mulVec, expectMatrix_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [integral_finsetSum_eq_lb Finset.univ _ fun q _ ↦
              ((hH_int p q).mul_const _).const_mul _]
            exact Finset.sum_congr rfl fun q _ ↦ by
              rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const]
          rw [h_ip, h_qd]
        linarith
      have hfirst_vanish : ∑ i : Fin K, b₀.1 i * ∑ j : Finset (Fin K), a_n.1 j *
          ⟪gvec, stepVec i j⟫_ℝ = 0 := by
        have hg_sum : ∑ i : Fin K, gvec i = 1 := by
          simp_rw [gvec, expectVec_apply]
          rw [← integral_finsetSum_eq_lb Finset.univ _ fun i _ ↦ hgrad_int i]
          simp_rw [fun x ↦ sum_spatialGrad_eq_one_of_shift (h1_tn x)
            (hsub.2.2.2.2.2 tn htn_icc x), MeasureTheory.integral_const, probReal_univ,
            smul_eq_mul, mul_one]
        have heq_fof : (∑ i : Fin K, b₀.1 i * ∑ j : Finset (Fin K), a_n.1 j *
            ⟪gvec, stepVec i j⟫_ℝ) = firstOrderForm gvec a_n b₀ := by
          rw [firstOrderForm_def]
          refine Finset.sum_congr rfl fun i _ ↦ congrArg (b₀.1 i * ·) ?_
          have hneg : hatAdv a_n (i, false) • advMeanShiftNeg a_n i =
              ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
                a_n.1 j • subsetVec K j := by
            by_cases hy0 : hatAdv a_n (i, false) = 0
            · rw [hy0, zero_smul]; refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
              rw [hatAdv_false] at hy0
              simp [le_antisymm ((Finset.single_le_sum (fun k _ ↦ a_n.2.1 k) hj).trans_eq hy0)
                (a_n.2.1 j)]
            · exact hatAdv_smul_advMeanShiftNeg a_n i
                (lt_of_le_of_ne (hatAdv_nonneg a_n (i, false)) (Ne.symm hy0))
          have hpos : hatAdv a_n (i, true) • advMeanShiftPos a_n i =
              ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
                a_n.1 j • subsetVec K (Finset.univ \ j) := by
            by_cases hy0 : hatAdv a_n (i, true) = 0
            · rw [hy0, zero_smul]; refine (Finset.sum_eq_zero fun j hj ↦ ?_).symm
              rw [hatAdv_true] at hy0
              simp [le_antisymm ((Finset.single_le_sum (fun k _ ↦ a_n.2.1 k) hj).trans_eq hy0)
                (a_n.2.1 j)]
            · exact hatAdv_smul_advMeanShiftPos a_n i
                (lt_of_le_of_ne (hatAdv_nonneg a_n (i, true)) (Ne.symm hy0))
          rw [← real_inner_smul_left, ← real_inner_smul_left, hneg, hpos, sum_inner, sum_inner]
          simp_rw [real_inner_smul_left, real_inner_comm gvec]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Finset (Fin K) ↦ i ∈ j)]
          have h1 : ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
              a_n.1 j * ⟪gvec, stepVec i j⟫_ℝ = -(∑ j ∈ Finset.univ.filter
                (fun j : Finset (Fin K) ↦ i ∈ j),
                  a_n.1 j * ⟪gvec, subsetVec K (Finset.univ \ j)⟫_ℝ) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [stepVec_of_mem (Finset.mem_filter.mp hj).2, inner_neg_right,
              Finset.compl_eq_univ_sdiff, mul_neg]
          have h2 : ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
              a_n.1 j * ⟪gvec, stepVec i j⟫_ℝ = ∑ j ∈ Finset.univ.filter
                (fun j : Finset (Fin K) ↦ i ∉ j), a_n.1 j * ⟪gvec, subsetVec K j⟫_ℝ :=
            Finset.sum_congr rfl fun j hj ↦ by rw [stepVec_of_not_mem (Finset.mem_filter.mp hj).2]
          rw [h1, h2]; ring
        rw [heq_fof]; exact balanced_firstOrder_vanishes hg_sum (hsub.1 tn htn_ico) b₀
      have hsecond_nonneg : 0 ≤ ∑ i : Fin K, b₀.1 i *
          (I_dt + (1 / 2 : ℝ) * Matrix.trace (Hmat * stepSecondMoment i a_n)) := by
        refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (b₀.2.nonneg i) ?_
        rw [trace_expectMatrix_mul_stepSecondMoment_sub hH_int i a_n,
          ← MeasureTheory.integral_const_mul, ← integral_add hdt_int]
        · exact integral_nonneg fun x ↦ hsub.2.2.2.1 tn htn_ico x i
        · refine Integrable.const_mul ?_ _
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          exact integrable_finsetSum Finset.univ fun p _ ↦
            integrable_finsetSum Finset.univ fun q _ ↦ (hH_int p q).mul_const _
      have hmain_step : I_φ - err ≤
          ∑ i : Fin K, b₀.1 i * ∑ j : Finset (Fin K), a_n.1 j *
            ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K) := by
        let L : Fin K → Finset (Fin K) → ℝ := fun i j ↦ ⟪gvec, stepVec i j⟫_ℝ
        let Q : Fin K → Finset (Fin K) → ℝ := fun i j ↦
          dotProduct (stepVec i j).ofLp (Hmat.mulVec (stepVec i j).ofLp)
        have htr_eq : ∀ i : Fin K, Matrix.trace (Hmat * stepSecondMoment i a_n) =
            ∑ j : Finset (Fin K), a_n.1 j * Q i j := fun i ↦ by
          rw [trace_mul_stepSecondMoment]
          refine Finset.sum_congr rfl fun j _ ↦ congrArg (a_n.1 j * ·) ?_
          dsimp only [Q]; split_ifs with hij
          · rw [stepVec_of_mem hij, Finset.compl_eq_univ_sdiff]; simp [Matrix.mulVec_neg]
          · rw [stepVec_of_not_mem hij]
        have hinner : ∀ i : Fin K, (∑ j : Finset (Fin K), a_n.1 j *
              (I_φ + (Real.sqrt T)⁻¹ * L i j + (T : ℝ)⁻¹ * (I_dt + (1 / 2 : ℝ) * Q i j) - err)) =
            (I_φ - err) + (Real.sqrt T)⁻¹ * (∑ j : Finset (Fin K), a_n.1 j * L i j) +
              (T : ℝ)⁻¹ * (I_dt + (1 / 2 : ℝ) * Matrix.trace (Hmat * stepSecondMoment i a_n)) :=
          fun i ↦ by
            rw [htr_eq i, Finset.sum_congr rfl fun j _ ↦ show _ = a_n.1 j * (I_φ - err) +
              (Real.sqrt T)⁻¹ * (a_n.1 j * L i j) + (T : ℝ)⁻¹ * (a_n.1 j * I_dt) +
              ((T : ℝ)⁻¹ * (1 / 2 : ℝ)) * (a_n.1 j * Q i j) by ring]
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, a_n.2.2, one_mul]
            ring
        have havg_eq : (∑ i : Fin K, b₀.1 i * ∑ j : Finset (Fin K), a_n.1 j *
              (I_φ + (Real.sqrt T)⁻¹ * L i j + (T : ℝ)⁻¹ * (I_dt + (1 / 2 : ℝ) * Q i j) - err)) =
            (I_φ - err) + (Real.sqrt T)⁻¹ * (∑ i : Fin K, b₀.1 i *
                ∑ j : Finset (Fin K), a_n.1 j * L i j) +
              (T : ℝ)⁻¹ * (∑ i : Fin K, b₀.1 i *
                (I_dt + (1 / 2 : ℝ) * Matrix.trace (Hmat * stepSecondMoment i a_n))) := by
          simp_rw [hinner]
          rw [Finset.sum_congr rfl fun i _ ↦ show _ = b₀.1 i * (I_φ - err) +
            (Real.sqrt T)⁻¹ * (b₀.1 i * ∑ j : Finset (Fin K), a_n.1 j * L i j) +
            (T : ℝ)⁻¹ * (b₀.1 i * (I_dt + (1 / 2 : ℝ) *
              Matrix.trace (Hmat * stepSecondMoment i a_n))) by ring]
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, b₀.2.2, one_mul]
        calc I_φ - err
            ≤ (I_φ - err) + (Real.sqrt T)⁻¹ * (∑ i : Fin K, b₀.1 i *
                ∑ j : Finset (Fin K), a_n.1 j * L i j) + (T : ℝ)⁻¹ * (∑ i : Fin K, b₀.1 i *
                (I_dt + (1 / 2 : ℝ) * Matrix.trace (Hmat * stepSecondMoment i a_n))) := by
              rw [show (∑ i : Fin K, b₀.1 i * ∑ j : Finset (Fin K), a_n.1 j * L i j) = 0 from
                hfirst_vanish, mul_zero, add_zero]
              linarith [mul_nonneg (inv_nonneg.mpr hTR.le) hsecond_nonneg]
          _ = _ := havg_eq.symm
          _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hstep_ij i j) (a_n.2.1 j))
            (b₀.2.nonneg i)
      have hico_split : err + ∑ r ∈ Finset.Ico (n + 1) T, taylorErrorTerm C' T r =
          ∑ r ∈ Finset.Ico n T, taylorErrorTerm C' T r := by
        rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ n) (Nat.succ_le_of_lt hn_lt),
          Nat.Ico_succ_singleton, Finset.sum_singleton]
      calc I_φ - ∑ r ∈ Finset.Ico n T, taylorErrorTerm C' T r
          ≤ (∑ i : Fin K, b₀.1 i * ∑ j : Finset (Fin K), a_n.1 j *
              ∫ x, φ tn1 (x + (Real.sqrt T)⁻¹ • stepVec i j) ∂(μtilde : Meas K)) -
            ∑ r ∈ Finset.Ico (n + 1) T, taylorErrorTerm C' T r := by linarith
        _ = _ := hsum_y.symm
        _ ≤ _ := Finset.sum_le_sum fun y _ ↦ hterm_ge y

/-- Non-asymptotic per-forecaster regret lower bound for the open-loop balanced adversary strategy
$\alpha^*$ (Proposition 5.1): for every forecaster strategy
$\beta \in \mathcal{B}$,
$\int \phi(0, x)\,d\widetilde{m}_0(x) - \sum_{n=0}^{T-1} O(T, n) \le
T^{-1/2} \gamma_T(0, m_0, \alpha^*, \beta)$. -/
theorem subsolutionAdvStrategy_regret_ge {K : ℕ}
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {a_strat : ℝ → AdvDist K}
    (hsub : IsSimplePDESubsolution φ a_strat) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {T : ℕ} (hT : 0 < T) {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 3)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K))))
    (β : ForecasterStrategy K T) :
    (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
        Measure (EuclideanSpace ℝ (Fin K)))) -
      ∑ n ∈ Finset.range T,
        taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T n ≤
      (Real.sqrt T)⁻¹ * regret T m₀ (subsolutionAdvStrategy a_strat T) β := by
  have hα_eq : offsetSubsolutionAdvStrategy a_strat T (T - T) T =
      subsolutionAdvStrategy a_strat T := by
    ext s h j; simp [offsetSubsolutionAdvStrategy, subsolutionAdvStrategy]
  have hind := backward_inductive_lowerBound hsub hgrowth hT T le_rfl m₀ hm₀ β
  rwa [hα_eq, Nat.sub_self, Nat.cast_zero, zero_div, ← Finset.range_eq_Ico] at hind

/-- Non-asymptotic worst-case regret lower bound for the open-loop balanced adversary strategy
$\alpha^*$ (Proposition 5.1):
$\int \phi(0, x)\,d\widetilde{m}_0(x) - \sum_{n=0}^{T-1} O(T, n) \le
T^{-1/2} \inf_\beta \gamma_T(0, m_0, \alpha^*, \beta)$. -/
theorem subsolutionAdvStrategy_inf_regret_ge {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {a_strat : ℝ → AdvDist K}
    (hsub : IsSimplePDESubsolution φ a_strat) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {T : ℕ} (hT : 0 < T) {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 3)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K)))) :
    (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
        Measure (EuclideanSpace ℝ (Fin K)))) -
      ∑ n ∈ Finset.range T,
        taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T n ≤
      (Real.sqrt T)⁻¹ *
        sInf (Set.range fun β : ForecasterStrategy K T ↦
          regret T m₀ (subsolutionAdvStrategy a_strat T) β) := by
  have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  rw [le_inv_mul_iff₀ hsq_pos]
  refine le_csInf ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracForecaster ⟨0, hK⟩, measurable_const⟩, rfl⟩⟩ ?_
  rintro _ ⟨β, rfl⟩
  exact (le_inv_mul_iff₀ hsq_pos).mp
    (subsolutionAdvStrategy_regret_ge hsub hgrowth hT hm₀ β)

/-- Proposition 5.1: asymptotic regret lower bound directly for
the open-loop balanced adversary strategy $\alpha^*$,
$\liminf_{T \to \infty} (T^{-1/2} \inf_\beta \mathbb{E}^{\beta, \alpha^*}[f([m_T])] -
\int \phi(0, x)\,d\widetilde{m}_0(x)) \ge 0$. -/
theorem tendsto_subsolutionAdvStrategy_lowerBound {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {a_strat : ℝ → AdvDist K}
    (hsub : IsSimplePDESubsolution φ a_strat) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 3)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K)))) :
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
        Measure (EuclideanSpace ℝ (Fin K)))) - ε ≤
        (Real.sqrt T)⁻¹ *
          sInf (Set.range fun β : ForecasterStrategy K T ↦
            regret T m₀ (subsolutionAdvStrategy a_strat T) β) := by
  intro ε hε
  set C' : ℝ := (1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C
  have hev_err := (tendsto_order.mp (tendsto_sum_taylorErrorTerm_zero C')).2 ε hε
  filter_upwards [eventually_gt_atTop 0, hev_err] with T hT herr
  linarith [subsolutionAdvStrategy_inf_regret_ge hK hsub hgrowth hT hm₀]

/-- Non-asymptotic minimax value lower bound corollary (Proposition 5.1): for any smooth
balanced subsolution $\phi$ driven by
$(a_t)_{t \in [0, 1]}$ satisfying `HasDerivativeGrowth φ C`,
$\int \phi(0, x)\,d\widetilde{m}_0(x) - \sum_{n=0}^{T-1} O(T, n) \le T^{-1/2} v_T(m_0)$. -/
theorem lowerBound_of_simpleSubsolution {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {a_strat : ℝ → AdvDist K}
    (hsub : IsSimplePDESubsolution φ a_strat) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {T : ℕ} (hT : 0 < T) {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 3)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K)))) :
    (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
        Measure (EuclideanSpace ℝ (Fin K)))) -
      ∑ n ∈ Finset.range T,
        taylorErrorTerm ((1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C) T n ≤
      (Real.sqrt T)⁻¹ * valueFun T m₀ := by
  have hsq_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
  rw [le_inv_mul_iff₀ hsq_pos]
  refine le_csInf ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracForecaster ⟨0, hK⟩, measurable_const⟩, rfl⟩⟩ ?_
  rintro _ ⟨β, rfl⟩
  exact ((le_inv_mul_iff₀ hsq_pos).mp
    (subsolutionAdvStrategy_regret_ge hsub hgrowth hT hm₀ β)).trans
    (le_csSup (bddAbove_regret T m₀ (integrable_maxCoord_of_cube_sub hm₀) β)
      ⟨subsolutionAdvStrategy a_strat T, rfl⟩)

/-- Asymptotic minimax value lower bound corollary (Proposition 5.1): for any smooth balanced
subsolution $\phi$ satisfying
`HasDerivativeGrowth φ C` and initial belief $m_0$ with finite third moment,
$\int \phi(0, x)\,d\widetilde{m}_0(x) - \varepsilon \le T^{-1/2} v_T(m_0)$ eventually. -/
theorem tendsto_lowerBound_of_simpleSubsolution {K : ℕ} (hK : 0 < K)
    {φ : ℝ → EuclideanSpace ℝ (Fin K) → ℝ} {a_strat : ℝ → AdvDist K}
    (hsub : IsSimplePDESubsolution φ a_strat) {C : ℝ} (hgrowth : HasDerivativeGrowth φ C)
    {m₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm₀ : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖ ^ 3)
      (m₀ : Measure (EuclideanSpace ℝ (Fin K)))) :
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      (∫ x, φ 0 x ∂(scaleMeasure m₀ ((Real.sqrt T)⁻¹) :
        Measure (EuclideanSpace ℝ (Fin K)))) - ε ≤
        (Real.sqrt T)⁻¹ * valueFun T m₀ := by
  intro ε hε
  set C' : ℝ := (1 + Real.sqrt K + (K : ℝ) * Real.sqrt K) * C
  have hev_err := (tendsto_order.mp (tendsto_sum_taylorErrorTerm_zero C')).2 ε hε
  filter_upwards [eventually_gt_atTop 0, hev_err] with T hT herr
  linarith [lowerBound_of_simpleSubsolution hK hsub hgrowth hT hm₀]

end SubsolutionLowerBound

end Papers.arxiv_2209_01256
