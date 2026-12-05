module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Test Error Estimation in the Poisson Means Problem via Coupled
   Bootstrap Techniques", arXiv:2212.01943 (v1), https://arxiv.org/abs/2212.01943. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2212_01943.Basic
public import Papers.arxiv_2212_01943.HudsonAndUnbiased
public import Papers.arxiv_2212_01943.CoupledBootstrap
public import Papers.arxiv_2212_01943.SmoothnessAndLimit

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Statement Discrepancy Counterexamples and Non-Vacuity Witnesses

Counterexamples on genuine Poisson and Bregman carriers for statement discrepancies identified in
`arXiv:2212.01943v1` (`three_point_literal_counterexample`,
`cbEstimator_negEntropyPotential_literal_counterexample`, `ueEstimatorLit_ne_ueEstimator_nonSep`,
`ue_bregman_insufficient_integrability_exp_sq`,
`ue_bregman_insufficient_integrability_exp_linear`, `cb_bias_insufficient_second_moment`,
`cb_rvar_uniform_l1_insufficient`, `cb_rvar_cross_covariance_counterexample`,
`cb_ivar_misprint_counterexample`), plus joint intended-domain non-vacuity witnesses
(`nonvacuity_poisson_shrinkage_sqPotential`,
`nonvacuity_poisson_shrinkage_negEntropyPotential_padded`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2212_01943

private lemma measurableEmbedding_eval0 : MeasurableEmbedding (fun y : Fin 1 → ℕ ↦ y 0) :=
  ⟨fun _ _ h ↦ funext fun i ↦ by fin_cases i; exact h, .of_discrete, fun _ _ ↦ .of_discrete⟩
private lemma measurePreserving_eval0 (μ : Fin 1 → ℝ≥0) :
    MeasurePreserving (fun y : Fin 1 → ℕ ↦ y 0) (poissonVecMeasure μ) (poissonMeasure (μ 0)) := by
  rw [poissonVecMeasure_def]; exact measurePreserving_eval (fun i ↦ poissonMeasure (μ i)) 0
private lemma integrable_comp_eval0_iff {μ : Fin 1 → ℝ≥0} {h : ℕ → ℝ} :
    Integrable (fun y : Fin 1 → ℕ ↦ h (y 0)) (poissonVecMeasure μ) ↔
      Integrable h (poissonMeasure (μ 0)) :=
  (measurePreserving_eval0 μ).integrable_comp_emb measurableEmbedding_eval0
private lemma integral_comp_eval0 {μ : Fin 1 → ℝ≥0} {h : ℕ → ℝ} :
    ∫ y : Fin 1 → ℕ, h (y 0) ∂poissonVecMeasure μ = ∫ k : ℕ, h k ∂poissonMeasure (μ 0) :=
  (measurePreserving_eval0 μ).integral_comp measurableEmbedding_eval0 _
private lemma integrable_iff_summable_real_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (f : α → ℝ) :
    Integrable f P ↔ Summable fun x ↦ P.real {x} * |f x| := by
  conv_lhs => rw [← Measure.sum_smul_dirac P]
  simpa only [measureReal_def, Real.norm_eq_abs] using
    integrable_sum_dirac_iff (fun x ↦ measure_ne_top P {x}) (f := f)
private lemma not_summable_poisson1_inv {f : ℕ → ℝ}
    (heq : ∀ k : ℕ, Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ (k + 4) /
      (Nat.factorial (k + 4) : ℝ) * ‖f (k + 4)‖ = Real.exp (-1) * (1 / ((k + 4 : ℕ) : ℝ))) :
    ¬ Summable fun k : ℕ ↦
      Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ k / (Nat.factorial k : ℝ) * ‖f k‖ := by
  intro hsum; have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 4 : ℕ) : ℝ)) := by
    simpa [Real.exp_neg] using
      (((summable_nat_add_iff 4).mpr hsum).congr heq).mul_left (Real.exp 1)
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 4).mp hharm)
private lemma integrable_natCast_pow_poissonVecMeasure {n : ℕ} (ν : Fin n → ℝ≥0) (i : Fin n)
    (k : ℕ) : Integrable (fun y : Fin n → ℕ ↦ (y i : ℝ) ^ k) (poissonVecMeasure ν) := by
  rw [poissonVecMeasure_def]; refine (measurePreserving_eval (fun j ↦ poissonMeasure (ν j))
    i).hasLaw.integrable_comp (by simpa only [Real.rpow_natCast] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (ν i) (Nat.cast_nonneg k))
private lemma finset_sum_pow_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) :
    (∑ i ∈ s, f i) ^ k ≤ (s.card : ℝ) ^ k * ∑ i ∈ s, f i ^ k := by
  obtain ⟨m, hm, hmax⟩ := s.exists_mem_eq_sup' hs f
  exact (pow_le_pow_left₀ (Finset.sum_nonneg hf) ((Finset.sum_le_sum fun i hi ↦
      hmax ▸ Finset.le_sup' f hi).trans_eq (by simp)) k).trans ((mul_pow _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun i hi ↦ pow_nonneg (hf i hi) k) hm)
      (by positivity)))
private lemma integrable_of_poly_bound_fin2 {ν : Fin 2 → ℝ≥0} {F : (Fin 2 → ℕ) → ℝ}
    (C : ℝ) (k : ℕ) (hF : ∀ y : Fin 2 → ℕ, |F y| ≤ C * (1 + (y 0 : ℝ) + (y 1 : ℝ)) ^ k) :
    Integrable F (poissonVecMeasure ν) := by
  refine ((((integrable_const (1 : ℝ)).add (integrable_natCast_pow_poissonVecMeasure ν 0 k)).add
    (integrable_natCast_pow_poissonVecMeasure ν 1 k)).const_mul (max C 0 * (3 : ℝ) ^ k)).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs]; have hpow : (1 + (y 0 : ℝ) + (y 1 : ℝ)) ^ k ≤
      (3 : ℝ) ^ k * (1 + (y 0 : ℝ) ^ k + (y 1 : ℝ) ^ k) := by
    simpa [Fin.sum_univ_three, add_assoc] using finset_sum_pow_le Finset.univ
      (Finset.univ_nonempty (α := Fin 3)) (f := ![(1 : ℝ), (y 0 : ℝ), (y 1 : ℝ)])
      (fun i _ ↦ by fin_cases i <;> simp [Nat.cast_nonneg]) k
  exact (hF y).trans ((mul_le_mul (le_max_left _ _) hpow (by positivity)
    (le_max_right _ _)).trans_eq (by dsimp; ring))
private lemma integrable_of_poly_bound_prod_fin2 {ν₁ ν₂ : Fin 2 → ℝ≥0}
    {F : (Fin 2 → ℕ) × (Fin 2 → ℕ) → ℝ} (C : ℝ) (k : ℕ) (hF : ∀ q : (Fin 2 → ℕ) × (Fin 2 → ℕ),
      |F q| ≤ C * (1 + (q.1 0 : ℝ) + (q.1 1 : ℝ) + (q.2 0 : ℝ) + (q.2 1 : ℝ)) ^ k) :
    Integrable F ((poissonVecMeasure ν₁).prod (poissonVecMeasure ν₂)) := by
  set P1 := poissonVecMeasure ν₁; set P2 := poissonVecMeasure ν₂
  refine ((((((integrable_const (1 : ℝ)).add
      ((integrable_natCast_pow_poissonVecMeasure ν₁ 0 k).comp_fst P2)).add
      ((integrable_natCast_pow_poissonVecMeasure ν₁ 1 k).comp_fst P2)).add
      ((integrable_natCast_pow_poissonVecMeasure ν₂ 0 k).comp_snd P1)).add
      ((integrable_natCast_pow_poissonVecMeasure ν₂ 1 k).comp_snd P1)).const_mul
      (max C 0 * (5 : ℝ) ^ k)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs]; have hpow : (1 + (q.1 0 : ℝ) + (q.1 1 : ℝ) + (q.2 0 : ℝ) + (q.2 1 : ℝ)) ^
        k ≤ (5 : ℝ) ^ k *
      (1 + (q.1 0 : ℝ) ^ k + (q.1 1 : ℝ) ^ k + (q.2 0 : ℝ) ^ k + (q.2 1 : ℝ) ^ k) := by
    simpa [Fin.sum_univ_five, add_assoc] using finset_sum_pow_le Finset.univ
      (Finset.univ_nonempty (α := Fin 5))
      (f := ![(1 : ℝ), (q.1 0 : ℝ), (q.1 1 : ℝ), (q.2 0 : ℝ), (q.2 1 : ℝ)])
      (fun i _ ↦ by fin_cases i <;> simp [Nat.cast_nonneg]) k
  exact (hF q).trans ((mul_le_mul (le_max_left _ _) hpow (by positivity)
    (le_max_right _ _)).trans_eq (by dsimp; ring))
private lemma integrable_of_poly_bound_poissonBinomJoint (μ : Fin 2 → ℝ≥0) (p : unitInterval)
    {F : (Fin 2 → ℕ) × (Fin 2 → ℕ) → ℝ} (C : ℝ) (k : ℕ) (hF : ∀ u v : Fin 2 → ℕ,
      |F (u, v)| ≤ C * (1 + (u 0 : ℝ) + (u 1 : ℝ) + (v 0 : ℝ) + (v 1 : ℝ)) ^ k) :
    Integrable (fun q : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ F (thinTrainCount q, q.2))
      (poissonBinomJoint μ p) := by
  have hlaw : HasLaw (fun q : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (q.1 - q.2, q.2))
      ((poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)).prod
        (poissonVecMeasure (fun i ↦ unitIntervalToNNReal p * μ i)))
      (poissonBinomJoint μ p) := ⟨.of_discrete, poisson_binomial_thinning_map_eq μ p⟩
  simpa [Function.comp_def, thinTrainCount_def] using
    hlaw.integrable_comp (integrable_of_poly_bound_prod_fin2 C k fun q ↦ hF q.1 q.2)
private lemma integrable_of_singleton_support {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) [IsFiniteMeasure P] (x₀ : α) (f : α → ℝ)
    (hf : ∀ x ≠ x₀, f x = 0) : Integrable f P := by
  rw [show f = Set.indicator {x₀} (fun _ ↦ f x₀) from
    funext fun x ↦ by by_cases hx : x = x₀ <;> simp [hx, hf]]
  exact (integrable_const (f x₀)).indicator (measurableSet_singleton x₀)
private lemma integral_singleton_ite {α : Type*} [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (P : Measure α) (a : α) (c : ℝ) :
    ∫ x, (if x = a then c else 0) ∂P = P.real {a} * c := by
  rw [show (fun x ↦ if x = a then c else 0) = Set.indicator {a} (fun _ ↦ c) from
    funext fun x ↦ by by_cases hx : x = a <;> simp [hx],
    integral_indicator (measurableSet_singleton a), setIntegral_const, smul_eq_mul]
private lemma poissonVecMeasure_fin1_real_singleton (r : ℝ≥0) (k : ℕ) :
    (poissonVecMeasure (fun _ : Fin 1 ↦ r)).real {fun _ ↦ k} =
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) := by
  rw [poissonVecMeasure_real_singleton, Fin.prod_univ_one, poissonMeasure_real_singleton]
private lemma fin2_coord_le_sum (y : Fin 2 → ℕ) (i : Fin 2) :
    (y i : ℝ) ≤ (y 0 : ℝ) + (y 1 : ℝ) := by fin_cases i <;> simp [Nat.cast_nonneg]

/-! ### 1. Three-point identity and Poisson deviance CB expansion -/

/-- Counterexample to the literal gradient evaluation `⟨E[∇ φ(U)], E[W] - E[V]⟩` in
`prop:three_point` (`eq:three_point1`, `paper.tex:494–496`): all hypotheses hold while
`LHS = -4 ≠ 0 = RHS_lit`. -/
theorem three_point_literal_counterexample : let P : Measure Unit := Measure.dirac ()
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := sqPotential
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let U : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let V : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let W : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (2 : ℝ)
    IndepFun U V P ∧ IndepFun U W P ∧ ConvexOn ℝ univ φ ∧ Differentiable ℝ φ ∧ Measurable g ∧
      Integrable (fun ω ↦ φ (V ω)) P ∧ Integrable (fun ω ↦ φ (W ω)) P ∧
      Integrable (fun ω ↦ φ (g (U ω))) P ∧
      Integrable (fun ω ↦ ∑ i : Fin 1, partialDeriv φ i (g (U ω)) * (g (U ω)) i) P ∧
      (∀ i : Fin 1, Integrable (fun ω ↦ partialDeriv φ i (g (U ω))) P) ∧
      (∀ i : Fin 1, Integrable (fun ω ↦ partialDeriv φ i (U ω)) P) ∧
      Integrable U P ∧ Integrable V P ∧ Integrable W P ∧
      ((∫ ω, bregmanDivergence φ (V ω) (g (U ω)) ∂P) -
        (∫ ω, bregmanDivergence φ (W ω) (g (U ω)) ∂P) = -4) ∧
      ((∫ ω, φ (V ω) ∂P) - (∫ ω, φ (W ω) ∂P) +
        ∑ i : Fin 1, (∫ ω, partialDeriv φ i (U ω) ∂P) * ((∫ ω, (W ω) i ∂P) - (∫ ω, (V ω) i ∂P)) =
        0) ∧
      ((∫ ω, bregmanDivergence φ (V ω) (g (U ω)) ∂P) -
        (∫ ω, bregmanDivergence φ (W ω) (g (U ω)) ∂P) ≠ (∫ ω, φ (V ω) ∂P) - (∫ ω, φ (W ω) ∂P) +
          ∑ i : Fin 1, (∫ ω, partialDeriv φ i (U ω) ∂P) *
            ((∫ ω, (W ω) i ∂P) - (∫ ω, (V ω) i ∂P))) := by
  intro P φ g U V W
  have hLHS : (∫ ω, bregmanDivergence φ (V ω) (g (U ω)) ∂P) -
      (∫ ω, bregmanDivergence φ (W ω) (g (U ω)) ∂P) = -4 := by
    simp [P, φ, g, U, V, W, EuclideanSpace.single]; norm_num
  have hRHS : (∫ ω, φ (V ω) ∂P) - (∫ ω, φ (W ω) ∂P) +
      ∑ i : Fin 1, (∫ ω, partialDeriv φ i (U ω) ∂P) * ((∫ ω, (W ω) i ∂P) - (∫ ω, (V ω) i ∂P)) =
      0 := by simp [P, φ, U, V, W, sqPotential_def, EuclideanSpace.single]; norm_num
  exact ⟨indepFun_const_left _ _, indepFun_const_left _ _, convexOn_sqPotential,
    differentiable_sqPotential, measurable_const, by dsimp [φ, V]; exact integrable_const _,
    by dsimp [φ, W]; exact integrable_const _, by dsimp [φ, g]; exact integrable_const _,
    by dsimp [φ, g]; exact integrable_const _, fun _ ↦ by dsimp [g, U]; exact integrable_const _,
    fun _ ↦ by dsimp [U]; exact integrable_const _, integrable_const _, integrable_const _,
    integrable_const _, hLHS, hRHS, by rw [hLHS, hRHS]; norm_num⟩

/-- Counterexample showing the pointwise discrepancy between `cbEstimator B negEntropyPotential`
and the literal `eq:cb_dev` formula (`paper.tex:591–593`) with trailing `- Y^{†,b}_i`. -/
theorem cbEstimator_negEntropyPotential_literal_counterexample :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let z : (Fin 1 → ℕ) × (Fin 1 → Fin 1 → ℕ) := (fun _ ↦ 1, fun _ _ ↦ 1)
    (∀ y i, 0 < (g y) i) ∧ cbEstimator 1 negEntropyPotential g p z = 2 ∧
      ((2 : ℝ) * (1 : ℝ)⁻¹ * ∑ b : Fin 1, ∑ i : Fin 1,
        ((cbTrainCount b z i : ℝ) * Real.log (cbTrainCount b z i : ℝ) -
          cbTestEuclid p b z i * Real.log ((g (cbTrainCount b z)) i) +
          (g (cbTrainCount b z)) i - cbTestEuclid p b z i) = 0) ∧
      (cbEstimator 1 negEntropyPotential g p z ≠ (2 : ℝ) * (1 : ℝ)⁻¹ * ∑ b : Fin 1, ∑ i : Fin 1,
          ((cbTrainCount b z i : ℝ) * Real.log (cbTrainCount b z i : ℝ) -
            cbTestEuclid p b z i * Real.log ((g (cbTrainCount b z)) i) +
            (g (cbTrainCount b z)) i - cbTestEuclid p b z i)) := by
  intro p g z; have hg_pos : ∀ (y : Fin 1 → ℕ) (i : Fin 1), 0 < (g y) i :=
    fun y i ↦ by fin_cases i; simp [g, EuclideanSpace.single]
  have hcb : cbEstimator 1 negEntropyPotential g p z = 2 := by
    rw [cbEstimator_negEntropyPotential 1 hg_pos p z]
    simp [p, g, z, cbTrainCount_apply, cbTestEuclid_apply, EuclideanSpace.single]
  have hlit : (2 : ℝ) * (1 : ℝ)⁻¹ * ∑ b : Fin 1, ∑ i : Fin 1,
      ((cbTrainCount b z i : ℝ) * Real.log (cbTrainCount b z i : ℝ) -
        cbTestEuclid p b z i * Real.log ((g (cbTrainCount b z)) i) +
        (g (cbTrainCount b z)) i - cbTestEuclid p b z i) = 0 := by
    simp [p, g, z, cbTrainCount_apply, cbTestEuclid_apply, EuclideanSpace.single]; norm_num
  exact ⟨hg_pos, hcb, hlit, by rw [hcb, hlit]; norm_num⟩

/-! ### 2. Unbiased estimator (`prop:ue_bregman`) and noiseless limit (`thm:noiseless_limit`) -/

/-- Non-separable convex quadratic potential `φ(x) = (x_0 + x_1)^2 / 2` on `ℝ²`. -/
@[expose] def nonSepQuadPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 + x 1) ^ 2 / 2

/-- Definitional unfolding of `nonSepQuadPotential`. -/
theorem nonSepQuadPotential_def (x : EuclideanSpace ℝ (Fin 2)) :
    nonSepQuadPotential x = (x 0 + x 1) ^ 2 / 2 := rfl

private lemma hasFDerivAt_nonSepQuadPotential (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt nonSepQuadPotential
      ((x 0 + x 1) • ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hsq := (((p0 + p1).hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((p0 + p1) z) ^ 2) =
      nonSepQuadPotential := by ext z; simp [p0, p1, nonSepQuadPotential_def]; ring
  rw [heq] at hsq; convert hsq using 1; ext v; simp [p0, p1, smul_eq_mul]; ring

/-- `nonSepQuadPotential` is everywhere Fréchet differentiable. -/
theorem differentiable_nonSepQuadPotential : Differentiable ℝ nonSepQuadPotential :=
  fun x ↦ (hasFDerivAt_nonSepQuadPotential x).differentiableAt

/-- Both coordinate partial derivatives of `nonSepQuadPotential` at `x` equal `x 0 + x 1`. -/
@[simp] theorem partialDeriv_nonSepQuadPotential (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv nonSepQuadPotential i x = x 0 + x 1 := by
  rw [partialDeriv_def, (hasFDerivAt_nonSepQuadPotential x).fderiv]
  fin_cases i <;> simp [EuclideanSpace.single]

/-- `nonSepQuadPotential` is convex on `Set.univ`. -/
theorem convexOn_nonSepQuadPotential : ConvexOn ℝ univ nonSepQuadPotential := by
  rw [convexOn_univ_iff_bregmanDivergence_nonneg differentiable_nonSepQuadPotential]; intro a b
  rw [(hasFDerivAt_nonSepQuadPotential b).bregmanDivergence_eq, nonSepQuadPotential_def,
    nonSepQuadPotential_def]
  simp only [smul_apply, add_apply, PiLp.proj_apply, PiLp.sub_apply, smul_eq_mul]
  rw [show (a 0 + a 1) ^ 2 / 2 - (b 0 + b 1) ^ 2 / 2 - (b 0 + b 1) * (a 0 - b 0 + (a 1 - b 1)) =
    ((a 0 + a 1) - (b 0 + b 1)) ^ 2 / 2 by ring]; positivity

/-- Off-diagonal indicator algorithm `g(y) = e_1` when `y = (1, 1)` and `0` otherwise; note that
`g` vanishes identically whenever any coordinate of `y` is `0`. -/
@[expose] def offDiagIndicatorEstimator (y : Fin 2 → ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if y = (fun _ ↦ 1) then EuclideanSpace.single 1 (1 : ℝ) else 0

/-- Definitional unfolding of `offDiagIndicatorEstimator`. -/
theorem offDiagIndicatorEstimator_def (y : Fin 2 → ℕ) : offDiagIndicatorEstimator y =
    if y = (fun _ ↦ 1) then EuclideanSpace.single 1 (1 : ℝ) else 0 := rfl

private lemma offDiagIndicatorEstimator_diff_formula (y : Fin 2 → ℕ) :
    ueEstimatorLit nonSepQuadPotential offDiagIndicatorEstimator y -
        ueEstimator nonSepQuadPotential offDiagIndicatorEstimator y =
      (y 0 : ℝ) * (if shiftDownCount y 0 = (fun _ ↦ 1) then 1 else 0) -
        (y 0 : ℝ) * (if shiftDownCount y 1 = (fun _ ↦ 1) then 1 else 0) := by
  rw [ueEstimatorLit_def, ueEstimator_def]
  have hpd_g : ∀ (z : Fin 2 → ℕ) (i : Fin 2), partialDeriv nonSepQuadPotential i
      (offDiagIndicatorEstimator z) = if z = (fun _ ↦ 1) then 1 else 0 := fun z i ↦ by
    rw [partialDeriv_nonSepQuadPotential, offDiagIndicatorEstimator_def]
    split_ifs <;> simp [EuclideanSpace.single]
  have hpd_m : ∀ i : Fin 2, partialDeriv nonSepQuadPotential i
      (shiftedEstimatorMinus offDiagIndicatorEstimator y) =
        (if shiftDownCount y 1 = (fun _ ↦ 1) then 1 else 0) := fun i ↦ by
    rw [partialDeriv_nonSepQuadPotential, shiftedEstimatorMinus_apply,
      shiftedEstimatorMinus_apply, offDiagIndicatorEstimator_def, offDiagIndicatorEstimator_def]
    split_ifs <;> simp [EuclideanSpace.single]
  simp only [Fin.sum_univ_two, hpd_g, hpd_m]; ring

private lemma fin2_count_eq_ones_cases {y : Fin 2 → ℕ} :
    (shiftDownCount y 0 = (fun _ ↦ 1) ↔ y = fun i ↦ if i = 0 then 2 else 1) ∧
    (shiftDownCount y 1 = (fun _ ↦ 1) ↔ y = fun i ↦ if i = 0 then 1 else 2) := by
  refine ⟨⟨fun h ↦ ?_, ?_⟩, ⟨fun h ↦ ?_, ?_⟩⟩
  · have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [shiftDownCount_apply_self,
      shiftDownCount_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
    ext i; fin_cases i <;> [ (simp; omega); simp [h1] ]
  · rintro rfl; ext i; fin_cases i <;> simp [shiftDownCount_apply_self, shiftDownCount_apply_ne]
  · have h0 := congrArg (· 0) h; have h1 := congrArg (· 1) h
    simp only [shiftDownCount_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      shiftDownCount_apply_self] at h0 h1
    ext i; fin_cases i <;> [ simp [h0]; (simp; omega) ]
  · rintro rfl; ext i; fin_cases i <;> simp [shiftDownCount_apply_self, shiftDownCount_apply_ne]

/-- Counterexample for `prop:ue_bregman` (`eq:ue_bregman`) and `thm:noiseless_limit` on the
non-separable potential `φ(x) = (x_0 + x_1)^2 / 2` with boundary-vanishing `g`. -/
theorem ueEstimatorLit_ne_ueEstimator_nonSep : let μ : Fin 2 → ℝ≥0 := fun _ ↦ 1
    let φ := nonSepQuadPotential; let g := offDiagIndicatorEstimator
    let y₀ : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 1
    ConvexOn ℝ univ φ ∧ Differentiable ℝ φ ∧
      Integrable (fun y ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ) ∧
      Integrable (fun y ↦ φ (g y)) (poissonVecMeasure μ) ∧
      Integrable (fun y ↦ ∑ i : Fin 2, partialDeriv φ i (g y) * (g y) i) (poissonVecMeasure μ) ∧
      (∀ i : Fin 2, Integrable (fun y ↦ partialDeriv φ i (g y)) (poissonVecMeasure μ)) ∧
      (∀ i : Fin 2, Integrable (fun y ↦ (y i : ℝ) * partialDeriv φ i (g y))
        (poissonVecMeasure μ)) ∧
      (∀ (y : Fin 2 → ℕ) (i : Fin 2), y i = 0 → g y = 0 ∧ g (shiftDownCount y i) = 0) ∧
      ueEstimatorLit φ g y₀ - ueEstimator φ g y₀ = 2 ∧
      ueEstimatorLit φ g y₀ ≠ ueEstimator φ g y₀ ∧
      (¬ Tendsto (fun p : ℝ ↦ cbInfEstimator φ g (projIcc 0 1 zero_le_one p) y₀)
        (𝓝[>] (0 : ℝ)) (𝓝 (ueEstimatorLit φ g y₀))) ∧
      ((∫ y, ueEstimatorLit φ g y ∂poissonVecMeasure μ) - testError φ μ g =
        (1 / 2 : ℝ) * Real.exp (-2)) ∧
      (∫ y, ueEstimatorLit φ g y ∂poissonVecMeasure μ ≠ testError φ μ g) := by
  intro μ φ g y₀; have hφY : Integrable (fun y ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ) :=
    integrable_of_poly_bound_fin2 1 2 fun y ↦ by
      dsimp only [φ]; rw [nonSepQuadPotential_def, natVecToEuclid_apply, natVecToEuclid_apply,
        abs_of_nonneg (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)]
  have hsupp : ∀ F : (Fin 2 → ℕ) → ℝ, (∀ y ≠ (fun _ : Fin 2 ↦ 1), F y = 0) →
      Integrable F (poissonVecMeasure μ) := fun F hf ↦ integrable_of_singleton_support _ _ F hf
  have hφg : Integrable (fun y ↦ φ (g y)) (poissonVecMeasure μ) :=
    hsupp _ fun y hy ↦ by simp [φ, g, nonSepQuadPotential_def, offDiagIndicatorEstimator_def, hy]
  have hgg : Integrable (fun y ↦ ∑ i : Fin 2, partialDeriv φ i (g y) * (g y) i)
      (poissonVecMeasure μ) :=
    hsupp _ fun y hy ↦ by simp [φ, g, offDiagIndicatorEstimator_def, hy]
  have hgrad : ∀ i : Fin 2, Integrable (fun y ↦ partialDeriv φ i (g y)) (poissonVecMeasure μ) :=
    fun _ ↦ hsupp _ fun y hy ↦ by simp [φ, g, offDiagIndicatorEstimator_def, hy]
  have hgradY : ∀ i : Fin 2, Integrable (fun y ↦ (y i : ℝ) * partialDeriv φ i (g y))
      (poissonVecMeasure μ) :=
    fun _ ↦ hsupp _ fun y hy ↦ by simp [φ, g, offDiagIndicatorEstimator_def, hy]
  have hbd : ∀ (y : Fin 2 → ℕ) (i : Fin 2), y i = 0 → g y = 0 ∧ g (shiftDownCount y i) = 0 :=
    fun y i hyi ↦ ⟨ite_eq_right_iff.mpr fun h ↦ by simpa [hyi] using congrFun h i,
      ite_eq_right_iff.mpr fun h ↦ by
        have h' := congrFun h i; simp [shiftDownCount_apply_self, hyi] at h'⟩
  have hpt : ueEstimatorLit φ g y₀ - ueEstimator φ g y₀ = 2 := by
    rw [offDiagIndicatorEstimator_diff_formula]
    have h1 : shiftDownCount y₀ 0 = (fun _ ↦ 1) := fin2_count_eq_ones_cases.1.mpr rfl
    have h2 : shiftDownCount y₀ 1 ≠ (fun _ ↦ 1) := fun h ↦ by
      have h' := congrArg (· 0) (fin2_count_eq_ones_cases.2.mp h); simp [y₀] at h'
    simp [y₀, h1, h2]
  have hdiff_int : (∫ y, ueEstimatorLit φ g y ∂poissonVecMeasure μ) - testError φ μ g =
      (1 / 2 : ℝ) * Real.exp (-2) := by
    set y₁ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 2
    have h01 : y₀ ≠ y₁ := fun h ↦ by simpa [y₀, y₁] using congrArg (· 0) h
    have hdelta_eq : (fun y ↦ ueEstimatorLit φ g y - ueEstimator φ g y) =
        fun y ↦ (if y = y₀ then (2 : ℝ) else 0) - (if y = y₁ then (1 : ℝ) else 0) := by
      ext y; dsimp only [φ, g]; rw [offDiagIndicatorEstimator_diff_formula]
      simp only [fin2_count_eq_ones_cases]; by_cases hy0 : y = y₀
      · subst hy0; simp [y₀, y₁, h01]
      · by_cases hy1 : y = y₁
        · subst hy1; simp [hy0, y₀, y₁]
        · simp [y₀, y₁, hy0, hy1]
    have hsi : ∀ (a : Fin 2 → ℕ) (c : ℝ), Integrable (fun y ↦ if y = a then c else 0)
        (poissonVecMeasure μ) := fun a c ↦ integrable_of_singleton_support _ a _ fun y hy ↦ by
      simp [hy]
    have hint_delta : Integrable (fun y ↦ ueEstimatorLit φ g y - ueEstimator φ g y)
        (poissonVecMeasure μ) := by rw [hdelta_eq]; exact (hsi y₀ 2).sub (hsi y₁ 1)
    have hint_lit : Integrable (ueEstimatorLit φ g) (poissonVecMeasure μ) :=
      (hint_delta.add (integrable_ueEstimator hφY hφg hgg hgrad hgradY)).congr
        (ae_of_all _ fun y ↦ sub_add_cancel _ _)
    rw [← integral_ueEstimator hφY hφg hgg hgrad hgradY,
      ← integral_sub hint_lit (integrable_ueEstimator hφY hφg hgg hgrad hgradY),
      hdelta_eq, integral_sub (hsi y₀ 2) (hsi y₁ 1),
      integral_singleton_ite, integral_singleton_ite]
    have hm : ∀ a : Fin 2 → ℕ, (poissonVecMeasure μ).real {a} =
        Real.exp (-2) / ((Nat.factorial (a 0) * Nat.factorial (a 1) : ℕ) : ℝ) := fun a ↦ by
      rw [poissonVecMeasure_real_singleton, Fin.prod_univ_two, poissonMeasure_real_singleton,
        poissonMeasure_real_singleton]
      simp only [Fin.isValue, μ, NNReal.coe_one, one_pow, mul_one, Nat.cast_mul]
      rw [div_mul_div_comm, ← Real.exp_add]; ring_nf
    rw [hm y₀, hm y₁]; simp [y₀, y₁]; ring
  exact ⟨convexOn_nonSepQuadPotential, differentiable_nonSepQuadPotential, hφY, hφg, hgg, hgrad,
    hgradY, hbd, hpt, by linarith, fun hlim ↦ (by linarith :
      ueEstimatorLit φ g y₀ ≠ ueEstimator φ g y₀)
        (tendsto_nhds_unique hlim (tendsto_cbInfEstimator_noiseless φ g y₀)),
    hdiff_int, fun heq ↦ by rw [heq, sub_self] at hdiff_int; linarith [Real.exp_pos (-2 : ℝ)]⟩

/-- Counterexample showing that `E|φ(g(Y))| < ∞` and `E|∇_i φ(g(Y))| < ∞` in `prop:ue_bregman` do
not guarantee `E|φ(Y)| < ∞`, even for `g ≡ 0` and smooth convex `φ(x) = exp(x_0^2)`. -/
theorem ue_bregman_insufficient_integrability_exp_sq : let μ : Fin 1 → ℝ≥0 := fun _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (x 0 ^ 2)
    let g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    ConvexOn ℝ univ φ ∧ Differentiable ℝ φ ∧
      Integrable (fun y ↦ φ (g y)) (poissonVecMeasure μ) ∧
      (∀ i : Fin 1, Integrable (fun y ↦ partialDeriv φ i (g y)) (poissonVecMeasure μ)) ∧
      ¬ Integrable (fun y ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ) := by
  intro μ φ g; refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦
      (Real.exp_le_exp.mpr ((Even.convexOn_pow ⟨1, rfl⟩).2 (mem_univ _) (mem_univ _) ha hb hab)
        ).trans (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)⟩,
    fun _ ↦ (((PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt.pow 2).exp),
    by dsimp [φ, g]; exact integrable_const _, fun _ ↦ by dsimp [φ, g]; exact integrable_const _,
    ?_⟩
  rw [show (fun y : Fin 1 → ℕ ↦ φ (natVecToEuclid y)) =
      fun y ↦ Real.exp ((y 0 : ℝ) ^ 2) by ext y; simp [φ],
    integrable_comp_eval0_iff (h := fun k : ℕ ↦ Real.exp ((k : ℝ) ^ 2)),
    integrable_poissonMeasure_iff]; intro hsum
  have hlb : ∀ k : ℕ, Real.exp (-1) ≤ Real.exp (-((μ 0 : ℝ))) * (μ 0 : ℝ) ^ k /
      (Nat.factorial k : ℝ) * ‖Real.exp ((k : ℝ) ^ 2)‖ := fun k ↦ by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, NNReal.coe_one, one_pow, mul_one,
      div_mul_eq_mul_div, mul_div_assoc]
    have hpow_exp := (pow_le_pow_left₀ (Nat.cast_nonneg k)
        (by linarith [Real.add_one_le_exp (k : ℝ)]) k).trans_eq
        (show (Real.exp (k : ℝ)) ^ k = Real.exp ((k : ℝ) ^ 2) by rw [← Real.exp_nat_mul, sq])
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      ((one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr
        ((show (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k by
          exact_mod_cast Nat.factorial_le_pow k).trans hpow_exp)) (Real.exp_pos _).le
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hsum.tendsto_atTop_zero hlb,
    Real.exp_pos (-1 : ℝ)]

/-- Counterexample showing that even when `φ(Y)`, `φ(g(Y))`, and `∇_0 φ(g(Y))` are all integrable,
`Y_0 * ∇_0 φ(g(Y))` need not be integrable (`prop:ue_bregman`, `paper.tex:337–350`). -/
theorem ue_bregman_insufficient_integrability_exp_linear : let μ : Fin 1 → ℝ≥0 := fun _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (x 0)
    let g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) := fun y ↦ EuclideanSpace.single 0
      (if y 0 < 4 then 0 else Real.log (((Nat.factorial (y 0) : ℝ) / ((y 0 : ℝ) ^ 2))))
    ConvexOn ℝ univ φ ∧ Differentiable ℝ φ ∧
      Integrable (fun y ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ) ∧
      Integrable (fun y ↦ φ (g y)) (poissonVecMeasure μ) ∧
      (∀ i : Fin 1, Integrable (fun y ↦ partialDeriv φ i (g y)) (poissonVecMeasure μ)) ∧
      ¬ Integrable (fun y ↦ (y 0 : ℝ) * partialDeriv φ 0 (g y)) (poissonVecMeasure μ) := by
  intro μ φ g; have hderiv : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt φ
      (Real.exp (x 0) • (PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0 :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) x := fun x ↦ by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hd := (p0.hasFDerivAt (x := x)).exp
    rwa [show Real.exp (p0 x) • p0 = Real.exp (x 0) • p0 from rfl] at hd
  have hpd : ∀ x : EuclideanSpace ℝ (Fin 1), partialDeriv φ 0 x = φ x := fun x ↦ by
    rw [partialDeriv_def, (hderiv x).fderiv]; simp [EuclideanSpace.single, φ]
  have hφg_eq : ∀ y : Fin 1 → ℕ, φ (g y) =
      if y 0 < 4 then 1 else ((Nat.factorial (y 0) : ℝ) / ((y 0 : ℝ) ^ 2)) := fun y ↦ by
    simp only [φ, g, PiLp.single_apply, ↓reduceIte]; split_ifs with hlt
    · simp
    · rw [Real.exp_log (div_pos (by positivity)
        (pow_pos (by exact_mod_cast (by omega : 0 < y 0)) 2))]
  have hφg : Integrable (fun y ↦ φ (g y)) (poissonVecMeasure μ) := by
    rw [show (fun y ↦ φ (g y)) = fun y ↦
        if y 0 < 4 then 1 else ((Nat.factorial (y 0) : ℝ) / ((y 0 : ℝ) ^ 2)) from funext hφg_eq,
      integrable_comp_eval0_iff (h := fun k : ℕ ↦
        if k < 4 then 1 else ((Nat.factorial k : ℝ) / ((k : ℝ) ^ 2))),
      integrable_poissonMeasure_iff]
    have hinv2 := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (Real.exp (-1))
    rw [← summable_nat_add_iff 4] at hinv2 ⊢; refine Summable.of_norm_bounded hinv2 fun k ↦ ?_
    have hk_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 4) : ℝ) := by positivity
    simp only [show ¬ k + 4 < 4 by omega, ↓reduceIte,
      Real.norm_of_nonneg (div_nonneg hfac_pos.le (pow_nonneg hk_pos.le 2)),
      μ, NNReal.coe_one, one_pow, mul_one]
    rw [Real.norm_of_nonneg (by positivity)]; field_simp; norm_num
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simpa only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        convexOn_exp.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab⟩,
    fun x ↦ (hderiv x).differentiableAt, ?_, hφg, fun i ↦ by fin_cases i; exact
      (funext fun y ↦ hpd (g y) : (fun y ↦ partialDeriv φ 0 (g y)) = fun y ↦ φ (g y)) ▸ hφg, ?_⟩
  · rw [show (fun y : Fin 1 → ℕ ↦ φ (natVecToEuclid y)) = fun y ↦ Real.exp (y 0 : ℝ) by
        ext y; simp [φ], integrable_comp_eval0_iff (h := fun k : ℕ ↦ Real.exp (k : ℝ)),
      integrable_poissonMeasure_iff]
    exact (TauCeti.Probability.hasSum_pow_poissonMeasure (μ 0) (Real.exp 1)).summable.congr
      fun k ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul, mul_one]
  · rw [show (fun y : Fin 1 → ℕ ↦ (y 0 : ℝ) * partialDeriv φ 0 (g y)) =
        fun y ↦ (y 0 : ℝ) * (if y 0 < 4 then 1 else ((Nat.factorial (y 0) : ℝ) / ((y 0 : ℝ) ^ 2)))
        by ext y; rw [hpd]; exact congrArg ((y 0 : ℝ) * ·) (hφg_eq y),
      integrable_comp_eval0_iff (h := fun k : ℕ ↦
        (k : ℝ) * (if k < 4 then 1 else ((Nat.factorial k : ℝ) / ((k : ℝ) ^ 2)))),
      integrable_poissonMeasure_iff]; exact not_summable_poisson1_inv fun k ↦ by
      have hk_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 4) : ℝ) := by positivity
      simp only [show ¬ k + 4 < 4 by omega, ↓reduceIte, NNReal.coe_one, one_pow, mul_one,
        norm_mul, Real.norm_natCast,
        Real.norm_of_nonneg (div_nonneg hfac_pos.le (pow_nonneg hk_pos.le 2))]; field_simp

/-! ### 3. Coupled bootstrap bias (`prop:cb_bias`) -/

private lemma nat_pow6_le_factorial_add12 (k : ℕ) :
    (((k + 12 : ℕ) : ℝ) ^ 6) ≤ (Nat.factorial (k + 12) : ℝ) := by
  induction k with | zero => norm_num [Nat.factorial] | succ m ih =>
    have hm12 : (12 : ℝ) ≤ ((m + 12 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpow5 : ((m + 1 + 12 : ℕ) : ℝ) ^ 5 ≤ ((m + 12 : ℕ) : ℝ) ^ 6 :=
      calc ((m + 1 + 12 : ℕ) : ℝ) ^ 5 ≤ (13 / 12 * ((m + 12 : ℕ) : ℝ)) ^ 5 :=
            pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 5
        _ = (13 / 12 : ℝ) ^ 5 * ((m + 12 : ℕ) : ℝ) ^ 5 := mul_pow _ _ _
        _ ≤ ((m + 12 : ℕ) : ℝ) * ((m + 12 : ℕ) : ℝ) ^ 5 := mul_le_mul_of_nonneg_right
            ((by norm_num : (13 / 12 : ℝ) ^ 5 ≤ 12).trans hm12) (by positivity)
        _ = ((m + 12 : ℕ) : ℝ) ^ 6 := by ring
    rw [pow_succ', show (Nat.factorial (m + 1 + 12) : ℝ) =
        ((m + 1 + 12 : ℕ) : ℝ) * (Nat.factorial (m + 12) : ℝ) by
      rw [show m + 1 + 12 = (m + 12) + 1 by omega, Nat.factorial_succ]; push_cast; ring]
    exact mul_le_mul_of_nonneg_left (hpow5.trans ih) (by positivity)

/-- Counterexample for `prop:cb_bias` (`paper.tex:790–808`): integrability of
`D_φ(\tilde Y, g(Y)) * ⟨\tilde Y + Y, 1_n⟩` does not imply `D_φ(\tilde Y, g(Y)) ∈ L²`. -/
theorem cb_bias_insufficient_second_moment : let μ : Fin 1 → ℝ≥0 := fun _ ↦ 1
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := sqPotential
    let g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ EuclideanSpace.single 0 (if y 0 < 4 then 0 else
        Real.sqrt (((Nat.factorial (y 0) : ℝ) / ((y 0 : ℝ) ^ 3))))
    Integrable (fun q ↦ bregmanDivergence φ (natVecToEuclid q.2) (g q.1) * (totalCount q : ℝ))
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ)) ∧
    ¬ MemLp (fun q ↦ bregmanDivergence φ (natVecToEuclid q.2) (g q.1)) 2
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ)) := by
  intro μ φ g; set P := poissonVecMeasure μ; refine ⟨?_, ?_⟩
  · have hg2 : Integrable (fun y : Fin 1 → ℕ ↦ ((g y) 0) ^ 2 * (1 + (y 0 : ℝ))) P := by
      have heq : (fun y : Fin 1 → ℕ ↦ ((g y) 0) ^ 2 * (1 + (y 0 : ℝ))) = fun y ↦
          if y 0 < 4 then 0 else
            ((Nat.factorial (y 0) : ℝ) / ((y 0 : ℝ) ^ 3)) * (1 + (y 0 : ℝ)) := by
        ext y; simp only [g, PiLp.single_apply, ↓reduceIte]
        split_ifs with hlt <;> [simp; rw [Real.sq_sqrt (by positivity)]]
      rw [heq, integrable_comp_eval0_iff (h := fun k : ℕ ↦
          if k < 4 then 0 else ((Nat.factorial k : ℝ) / ((k : ℝ) ^ 3)) * (1 + (k : ℝ))),
        integrable_poissonMeasure_iff]
      have hinv2 :=
        (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (2 * Real.exp (-1))
      rw [← summable_nat_add_iff 4] at hinv2 ⊢; refine Summable.of_norm_bounded hinv2 fun k ↦ ?_
      have hk_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 4) : ℝ) := by positivity
      simp only [show ¬ k + 4 < 4 by omega, ↓reduceIte, μ, NNReal.coe_one, one_pow, mul_one,
        Real.norm_of_nonneg (by positivity : 0 ≤ (Nat.factorial (k + 4) : ℝ) /
          ((k + 4 : ℕ) : ℝ) ^ 3 * (1 + ((k + 4 : ℕ) : ℝ)))]
      rw [show Real.exp (-1) / (Nat.factorial (k + 4) : ℝ) *
          ((Nat.factorial (k + 4) : ℝ) / ((k + 4 : ℕ) : ℝ) ^ 3 * (1 + ((k + 4 : ℕ) : ℝ))) =
          Real.exp (-1) * (1 + ((k + 4 : ℕ) : ℝ)) / ((k + 4 : ℕ) : ℝ) ^ 3 by field_simp,
        Real.norm_of_nonneg (by positivity)]
      have hk1 : 1 + ((k + 4 : ℕ) : ℝ) ≤ 2 * ((k + 4 : ℕ) : ℝ) := by
        linarith [show (1 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ k + 4)]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk1 (Real.exp_pos _).le)
        (by positivity)).trans_eq (by field_simp)
    have hg2_0 : Integrable (fun y : Fin 1 → ℕ ↦ ((g y) 0) ^ 2) P :=
      hg2.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg ((g y) 0), Nat.cast_nonneg (α := ℝ) (y 0)])
    have hg2_y : Integrable (fun y : Fin 1 → ℕ ↦ ((g y) 0) ^ 2 * (y 0 : ℝ)) P :=
      hg2.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; nlinarith [sq_nonneg ((g y) 0)])
    have hy1 := integrable_natCast_pow_poissonVecMeasure μ 0 1
    have hy2 := integrable_natCast_pow_poissonVecMeasure μ 0 2
    have h21 : Integrable (fun q : (Fin 1 → ℕ) × (Fin 1 → ℕ) ↦ (q.2 0 : ℝ) ^ 2 * (q.1 0 : ℝ))
        (P.prod P) := (hy1.mul_prod hy2).congr (ae_of_all _ fun q ↦ by simp [mul_comm])
    have hg01 : Integrable (fun q : (Fin 1 → ℕ) × (Fin 1 → ℕ) ↦ ((g q.1) 0) ^ 2 * (q.2 0 : ℝ))
        (P.prod P) := (hg2_0.mul_prod hy1).congr (ae_of_all _ fun q ↦ by simp)
    refine ((((h21.add ((integrable_natCast_pow_poissonVecMeasure μ 0 3).comp_snd P)).add
      (hg2_y.comp_fst P)).add hg01).const_mul 2).mono'
      Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [show bregmanDivergence φ (natVecToEuclid q.2) (g q.1) = ((q.2 0 : ℝ) - (g q.1) 0) ^ 2 by
        rw [bregmanDivergence_sqPotential, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs],
      show (totalCount q : ℝ) = (q.1 0 : ℝ) + (q.2 0 : ℝ) by
        rw [totalCount_def]; simp [Nat.cast_add], Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg ((q.2 0 : ℝ) + (g q.1) 0)] :
        ((q.2 0 : ℝ) - (g q.1) 0) ^ 2 ≤ 2 * (q.2 0 : ℝ) ^ 2 + 2 * ((g q.1) 0) ^ 2)
      (by positivity : 0 ≤ (q.1 0 : ℝ) + (q.2 0 : ℝ)); dsimp only [Pi.add_apply]
    linarith [show (2 * (q.2 0 : ℝ) ^ 2 + 2 * ((g q.1) 0) ^ 2) * ((q.1 0 : ℝ) + (q.2 0 : ℝ)) =
      2 * ((q.2 0 : ℝ) ^ 2 * (q.1 0 : ℝ) + (q.2 0 : ℝ) ^ 3 +
        ((g q.1) 0) ^ 2 * (q.1 0 : ℝ) + ((g q.1) 0) ^ 2 * (q.2 0 : ℝ)) by ring]
  · intro hmem; have hsq := (integrable_iff_summable_real_singleton _ _).mp hmem.integrable_sq
    let emb : ℕ → (Fin 1 → ℕ) × (Fin 1 → ℕ) := fun k ↦ (fun _ ↦ k, fun _ ↦ 0)
    have hlim := (hsq.comp_injective fun a b (h : emb a = emb b) ↦ by
      simpa [emb] using congrArg (fun p : (Fin 1 → ℕ) × (Fin 1 → ℕ) ↦ p.1 0) h).tendsto_atTop_zero
    have hlb : ∀ k : ℕ, Real.exp (-2) ≤ (P.prod P).real {emb (k + 12)} *
        |bregmanDivergence φ (natVecToEuclid (emb (k + 12)).2) (g (emb (k + 12)).1) ^ 2| := by
      intro k; set m : ℕ := k + 12
      have hm_sing : (P.prod P).real {emb m} = Real.exp (-2) / (Nat.factorial m : ℝ) := by
        rw [poissonVecMeasure_prod_real_singleton]; dsimp only [P, μ, emb]
        rw [poissonVecMeasure_fin1_real_singleton, poissonVecMeasure_fin1_real_singleton]
        simp only [Nat.factorial, NNReal.coe_one, one_pow, mul_one, pow_zero, Nat.cast_one,
          div_one]; rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
      have hb_val : bregmanDivergence φ (natVecToEuclid (emb m).2) (g (emb m).1) =
          (Nat.factorial m : ℝ) / (m : ℝ) ^ 3 := by
        rw [bregmanDivergence_sqPotential, EuclideanSpace.norm_sq_eq]
        simp [emb, g, show ¬ m < 4 by omega, Real.norm_eq_abs, div_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (pow_nonneg (Nat.cast_nonneg _) 3)]
      rw [hm_sing, hb_val, abs_of_nonneg (sq_nonneg _)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hfac_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by positivity
      rw [show Real.exp (-2) / (Nat.factorial m : ℝ) * ((Nat.factorial m : ℝ) / (m : ℝ) ^ 3) ^ 2 =
          Real.exp (-2) * ((Nat.factorial m : ℝ) / (m : ℝ) ^ 6) by field_simp]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        ((one_le_div (by positivity)).mpr (by simpa [m] using nat_pow6_le_factorial_add12 k))
        (Real.exp_pos _).le
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds
      (hlim.comp (tendsto_add_atTop_nat 12)) hlb, Real.exp_pos (-2 : ℝ)]

/-! ### 4. Reducible variance (`prop:cb_rvar`, `app:cb_rvar`) -/

/-- Sequence of slopes at nonnegative integers for the uniform-`L¹` counterexample to
`prop:cb_rvar`: `a(k) = 0` for `k < 4` and `sqrt((k - 1)! / k^2)` for `k ≥ 4`. -/
@[expose] def piecewiseQuadSlopeSeq (k : ℕ) : ℝ :=
  if k < 4 then 0 else Real.sqrt ((Nat.factorial (k - 1) : ℝ) / (k : ℝ) ^ 2)

/-- Definitional unfolding of `piecewiseQuadSlopeSeq`. -/
theorem piecewiseQuadSlopeSeq_def (k : ℕ) : piecewiseQuadSlopeSeq k =
    if k < 4 then 0 else Real.sqrt ((Nat.factorial (k - 1) : ℝ) / (k : ℝ) ^ 2) := rfl

private lemma piecewiseQuadSlopeSeq_mono : Monotone piecewiseQuadSlopeSeq := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [piecewiseQuadSlopeSeq_def, piecewiseQuadSlopeSeq_def]
  by_cases hk3 : k + 1 < 4
  · simp [show k < 4 by omega, hk3]
  · by_cases hk4 : k < 4
    · simp only [hk4, hk3, ↓reduceIte]; positivity
    · simp only [hk4, hk3, ↓reduceIte]; refine Real.sqrt_le_sqrt ?_
      have hfac_eq : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Nat.add_sub_cancel, hfac_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
        exact_mod_cast (show (k + 1) ^ 2 ≤ k ^ 3 by nlinarith [show 4 ≤ k by omega])
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.factorial (k - 1))]

/-- Piecewise-linear monotone continuous extension of `piecewiseQuadSlopeSeq` to `ℝ`. -/
@[expose] def piecewiseQuadDeriv (t : ℝ) : ℝ := ∑ k ∈ Finset.range (Nat.floor (max t 0) + 1),
    (piecewiseQuadSlopeSeq (k + 1) - piecewiseQuadSlopeSeq k) * max 0 (min 1 (t - k))

/-- Definitional unfolding of `piecewiseQuadDeriv`. -/
theorem piecewiseQuadDeriv_def (t : ℝ) : piecewiseQuadDeriv t =
    ∑ k ∈ Finset.range (Nat.floor (max t 0) + 1),
      (piecewiseQuadSlopeSeq (k + 1) - piecewiseQuadSlopeSeq k) * max 0 (min 1 (t - k)) := rfl
private lemma piecewiseQuadDeriv_eq_sum_of_lt {M : ℕ} {t : ℝ} (ht : t < (M : ℝ)) :
    piecewiseQuadDeriv t = ∑ k ∈ Finset.range (max M 1),
      (piecewiseQuadSlopeSeq (k + 1) - piecewiseQuadSlopeSeq k) * max 0 (min 1 (t - k)) := by
  rw [piecewiseQuadDeriv_def]
  have hNM := Nat.succ_le_of_lt ((Nat.floor_lt (le_max_right _ _)).mpr
    (max_lt (lt_of_lt_of_le ht (by exact_mod_cast le_max_left M 1))
      (by exact_mod_cast le_max_right M 1)))
  rw [← Finset.sum_subset (Finset.range_mono hNM)]; intro k _ hkN
  have hk_gt : max t 0 < (k : ℝ) := (Nat.lt_floor_add_one (max t 0)).trans_le (by
    have : ¬ k < Nat.floor (max t 0) + 1 := by simpa [Finset.mem_range] using hkN
    exact_mod_cast (by omega : Nat.floor (max t 0) < k))
  have htk : t - (k : ℝ) ≤ 0 := by linarith [le_max_left t 0]
  rw [min_eq_right (htk.trans zero_le_one), max_eq_left htk, mul_zero]
private lemma piecewiseQuadDeriv_continuous : Continuous piecewiseQuadDeriv := by
  rw [continuous_iff_continuousAt]; intro t; set M := Nat.floor (max t 0) + 1
  have htM : t < (M : ℝ) := by
    simpa [M] using lt_of_le_of_lt (le_max_left t 0) (Nat.lt_floor_add_one (max t 0))
  refine ContinuousAt.congr ((continuous_finsetSum _ fun k _ ↦ continuous_const.mul
    (continuous_const.max (continuous_const.min
      (continuous_id.sub continuous_const)))).continuousAt)
    (Eventually.mono (Iio_mem_nhds htM) fun _ hs ↦ (piecewiseQuadDeriv_eq_sum_of_lt hs).symm)
private lemma piecewiseQuadDeriv_mono : Monotone piecewiseQuadDeriv := by
  intro a b hab; set M := Nat.floor (max b 0) + 1; have hbM : b < (M : ℝ) := by
    simpa [M] using lt_of_le_of_lt (le_max_left b 0) (Nat.lt_floor_add_one (max b 0))
  rw [piecewiseQuadDeriv_eq_sum_of_lt (lt_of_le_of_lt hab hbM),
    piecewiseQuadDeriv_eq_sum_of_lt hbM]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
    (max_le_max_left 0 (min_le_min_left 1 (sub_le_sub_right hab (k : ℝ))))
    (sub_nonneg.mpr (piecewiseQuadSlopeSeq_mono (Nat.le_succ k)))
private lemma piecewiseQuadDeriv_natCast (n : ℕ) :
    piecewiseQuadDeriv (n : ℝ) = piecewiseQuadSlopeSeq n := by
  rw [piecewiseQuadDeriv_eq_sum_of_lt (by exact_mod_cast Nat.lt_succ_self n : (n : ℝ) < ↑(n + 1)),
    max_eq_left (Nat.succ_pos n), Finset.sum_range_succ,
    show (piecewiseQuadSlopeSeq (n + 1) - piecewiseQuadSlopeSeq n) *
      max 0 (min 1 ((n : ℝ) - (n : ℝ))) = 0 by norm_num, add_zero]
  have hterms : ∀ k ∈ Finset.range n,
      (piecewiseQuadSlopeSeq (k + 1) - piecewiseQuadSlopeSeq k) * max 0 (min 1 ((n : ℝ) - k)) =
        piecewiseQuadSlopeSeq (k + 1) - piecewiseQuadSlopeSeq k := fun k hk ↦ by
    have : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    simp [min_eq_left (by linarith : (1 : ℝ) ≤ (n : ℝ) - (k : ℝ))]
  rw [Finset.sum_congr rfl hterms, Finset.sum_range_sub piecewiseQuadSlopeSeq n,
    show piecewiseQuadSlopeSeq 0 = 0 by simp [piecewiseQuadSlopeSeq_def], sub_zero]
/-- Convex differentiable potential `φ : EuclideanSpace ℝ (Fin 1) → ℝ` with derivative
`piecewiseQuadDeriv (x 0)`, used in the `prop:cb_rvar` counterexample. -/
@[expose] def piecewiseQuadPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ∫ s in (0 : ℝ)..(x 0), piecewiseQuadDeriv s
/-- Definitional unfolding of `piecewiseQuadPotential`. -/
theorem piecewiseQuadPotential_def (x : EuclideanSpace ℝ (Fin 1)) :
    piecewiseQuadPotential x = ∫ s in (0 : ℝ)..(x 0), piecewiseQuadDeriv s := rfl
private lemma hasDerivAt_piecewiseQuadAntideriv (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, piecewiseQuadDeriv s) (piecewiseQuadDeriv t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (piecewiseQuadDeriv_continuous.intervalIntegrable 0 t)
    (piecewiseQuadDeriv_continuous.stronglyMeasurableAtFilter _ _)
    piecewiseQuadDeriv_continuous.continuousAt
/-- `piecewiseQuadPotential` is everywhere Fréchet differentiable. -/
theorem differentiable_piecewiseQuadPotential :
    Differentiable ℝ piecewiseQuadPotential := fun x ↦ by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact ((hasDerivAt_piecewiseQuadAntideriv (x 0)).comp_hasFDerivAt x
    p0.hasFDerivAt).differentiableAt

/-- The partial derivative of `piecewiseQuadPotential` at `x` is `piecewiseQuadDeriv (x 0)`. -/
@[simp] theorem partialDeriv_piecewiseQuadPotential (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv piecewiseQuadPotential 0 x = piecewiseQuadDeriv (x 0) := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  rw [partialDeriv_def, show piecewiseQuadPotential =
      (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, piecewiseQuadDeriv s) ∘ p0 from rfl,
    ((hasDerivAt_piecewiseQuadAntideriv (x 0)).comp_hasFDerivAt x p0.hasFDerivAt).fderiv]
  simp [p0, EuclideanSpace.single]

/-- `piecewiseQuadPotential` is convex on `Set.univ`. -/
theorem convexOn_piecewiseQuadPotential : ConvexOn ℝ univ piecewiseQuadPotential := by
  let ψ : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, piecewiseQuadDeriv s
  have hdiff : Differentiable ℝ ψ :=
    fun u ↦ (hasDerivAt_piecewiseQuadAntideriv u).differentiableAt
  have hconv1 := MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn (by rw [show deriv ψ = piecewiseQuadDeriv from funext fun u ↦
      (hasDerivAt_piecewiseQuadAntideriv u).deriv]; exact piecewiseQuadDeriv_mono.monotoneOn _)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [piecewiseQuadPotential_def, ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hconv1.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab

/-- Counterexample for `prop:cb_rvar` (`paper.tex:828–845`). -/
theorem cb_rvar_uniform_l1_insufficient : let μ : Fin 1 → ℝ≥0 := fun _ ↦ 1
    let φ := piecewiseQuadPotential
    let g : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) := natVecToEuclid
    ConvexOn ℝ univ φ ∧ Differentiable ℝ φ ∧
      (∀ y : Fin 1 → ℕ, bregmanDivergence φ (natVecToEuclid y) (g y) = 0) ∧
      (∃ C > 0, ∀ p : unitInterval, let Pp := poissonVecMeasure (shrunkRate μ (p : ℝ))
        (∫ y, |partialDeriv φ 0 (g y)| ∂Pp ≤ C) ∧ (∫ y, (partialDeriv φ 0 (g y)) ^ 2 ∂Pp ≤ C) ∧
        (∫ y, |partialDeriv φ 0 (g y)| * (y 0 : ℝ) ∂Pp ≤ C) ∧
        (∫ y, (partialDeriv φ 0 (g y)) ^ 2 * (y 0 : ℝ) ∂Pp ≤ C) ∧
        (∫ y, |partialDeriv φ 0 (g y)| * (1 + (y 0 : ℝ)) ∂Pp ≤ C) ∧
        (∫ y, (partialDeriv φ 0 (g y)) ^ 2 * (1 + (y 0 : ℝ)) ∂Pp ≤ C)) ∧
      ¬ MemLp (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y) +
        (y 0 : ℝ) * partialDeriv φ 0 (g y)) 2 (poissonVecMeasure μ) := by
  intro μ φ g
  have hdiag : ∀ y : Fin 1 → ℕ, bregmanDivergence φ (natVecToEuclid y) (g y) = 0 :=
    fun y ↦ bregmanDivergence_self φ (natVecToEuclid y)
  have hpd_seq : ∀ y : Fin 1 → ℕ, partialDeriv φ 0 (g y) = piecewiseQuadSlopeSeq (y 0) :=
    fun y ↦ by dsimp only [φ, g]; simp [piecewiseQuadDeriv_natCast]
  refine ⟨convexOn_piecewiseQuadPotential, differentiable_piecewiseQuadPotential, hdiag,
    ⟨4, by norm_num, fun p ↦ ?_⟩, ?_⟩
  · dsimp only; set Pp := poissonVecMeasure (shrunkRate μ (p : ℝ))
    set r : ℝ≥0 := shrunkRate μ (p : ℝ) 0; have hr_le : (r : ℝ) ≤ 1 := by
      simp only [r, shrunkRate_apply, μ, mul_one, Real.coe_toNNReal _ (sub_nonneg.mpr p.2.2)]
      linarith [p.2.1]
    have hterm_le : ∀ k : ℕ, (poissonMeasure r).real {k} *
        (piecewiseQuadSlopeSeq k ^ 2 * (1 + (k : ℝ))) ≤
        if k < 4 then 0 else 2 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := fun k ↦ by
      by_cases hk4 : k < 4
      · simp [hk4, piecewiseQuadSlopeSeq_def]
      · simp only [hk4, ↓reduceIte, poissonMeasure_real_singleton, piecewiseQuadSlopeSeq_def]
        rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))]
        have hpr_le : Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
            1 / (Nat.factorial k : ℝ) := div_le_div_of_nonneg_right
          ((mul_le_of_le_one_left (pow_nonneg r.coe_nonneg k)
            (Real.exp_le_one_iff.mpr (by linarith [r.coe_nonneg]))).trans
            (pow_le_one₀ r.coe_nonneg hr_le)) (by positivity)
        have hfac_eq : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
        have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 4 ≤ k)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by push_cast [show 1 ≤ k by omega]; rfl
        have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        have h1 := (mul_le_mul_of_nonneg_right hpr_le (by positivity)).trans_eq
          (show 1 / (Nat.factorial k : ℝ) *
              ((Nat.factorial (k - 1) : ℝ) / (k : ℝ) ^ 2 * (1 + (k : ℝ))) =
              (1 + (k : ℝ)) / (k : ℝ) ^ 3 by rw [hfac_eq]; field_simp)
        have h2 : (1 + (k : ℝ)) / (k : ℝ) ^ 3 ≤ 2 / (k : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have h3 : 2 / (k : ℝ) ^ 2 ≤ 2 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
          rw [hkm1, show 2 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
            2 / (((k : ℝ) - 1) * (k : ℝ)) by field_simp; ring]; gcongr; nlinarith
        exact h1.trans (h2.trans h3)
    have htele_exact : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 4),
        (if k < 4 then (0 : ℝ) else 2 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
        2 * (1 / 3 - 1 / ((N + 3 : ℕ) : ℝ)) := fun N ↦ by
      induction N with | zero => simp [Finset.sum_range_succ] | succ m ih =>
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Finset.sum_range_succ, ih]
        simp only [show ¬ m + 4 < 4 by omega, ↓reduceIte,
          show m + 4 - 1 = m + 3 by omega, show m + 1 + 3 = m + 4 by omega]; ring
    have hnn : ∀ k : ℕ, 0 ≤ (poissonMeasure r).real {k} *
        (piecewiseQuadSlopeSeq k ^ 2 * (1 + (k : ℝ))) := fun _ ↦ by positivity
    have hpartial : ∀ s : Finset ℕ, ∑ k ∈ s, (poissonMeasure r).real {k} *
        (piecewiseQuadSlopeSeq k ^ 2 * (1 + (k : ℝ))) ≤ 2 / 3 := fun s ↦ by
      obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.range (N + 4) :=
        ⟨s.sup id + 1, fun k hk ↦ Finset.mem_range.mpr
          (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk) (by omega))⟩
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hN fun k _ _ ↦ hnn k
      have h2 := (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans_eq (htele_exact N)
      linarith [show 0 ≤ 1 / ((N + 3 : ℕ) : ℝ) by positivity]
    have hs := summable_of_sum_le hnn hpartial
    have hint1d : Integrable (fun k : ℕ ↦ piecewiseQuadSlopeSeq k ^ 2 * (1 + (k : ℝ)))
        (poissonMeasure r) := integrable_poissonMeasure_iff.mpr <| hs.congr fun k ↦ by
      rw [poissonMeasure_real_singleton, Real.norm_of_nonneg (by positivity)]
    have heq_f : (fun y : Fin 1 → ℕ ↦ (partialDeriv φ 0 (g y)) ^ 2 * (1 + (y 0 : ℝ))) =
        fun y ↦ piecewiseQuadSlopeSeq (y 0) ^ 2 * (1 + (y 0 : ℝ)) := by ext y; rw [hpd_seq]
    have hint_sq1 :
        Integrable (fun y : Fin 1 → ℕ ↦ (partialDeriv φ 0 (g y)) ^ 2 * (1 + (y 0 : ℝ))) Pp :=
      heq_f ▸ integrable_comp_eval0_iff.mpr hint1d
    have hint_sq1_le : ∫ y, (partialDeriv φ 0 (g y)) ^ 2 * (1 + (y 0 : ℝ)) ∂Pp ≤ 2 / 3 := by
      dsimp only [Pp]; rw [heq_f, integral_comp_eval0 (h := fun k : ℕ ↦
        piecewiseQuadSlopeSeq k ^ 2 * (1 + (k : ℝ))), integral_countable hint1d]
      simpa [smul_eq_mul] using hs.tsum_le_of_sum_le hpartial
    have hint1 : Integrable (fun y : Fin 1 → ℕ ↦ (y 0 : ℝ)) Pp :=
      integrable_coord_poissonVecMeasure (shrunkRate μ (p : ℝ)) 0
    have hint_1y : Integrable (fun y : Fin 1 → ℕ ↦ 1 + (y 0 : ℝ)) Pp :=
      (integrable_const (1 : ℝ)).add hint1
    have hint_1y_le : ∫ y : Fin 1 → ℕ, (1 + (y 0 : ℝ)) ∂Pp ≤ 2 := by
      rw [integral_add (integrable_const _) hint1, integral_const, probReal_univ, one_smul,
        integral_coord_poissonVecMeasure]; change 1 + (r : ℝ) ≤ 2; linarith
    have hdom : Integrable (fun y : Fin 1 → ℕ ↦
        (1 + (y 0 : ℝ)) + (partialDeriv φ 0 (g y)) ^ 2 * (1 + (y 0 : ℝ))) Pp :=
      hint_1y.add hint_sq1
    have hdom_int : ∫ y, ((1 + (y 0 : ℝ)) + (partialDeriv φ 0 (g y)) ^ 2 * (1 + (y 0 : ℝ))) ∂Pp ≤
        4 := by rw [integral_add hint_1y hint_sq1]; linarith
    have hle_dom : ∀ F : (Fin 1 → ℕ) → ℝ,
        (∀ y, 0 ≤ F y ∧ F y ≤ (1 + (y 0 : ℝ)) + (partialDeriv φ 0 (g y)) ^ 2 * (1 + (y 0 : ℝ))) →
        ∫ y, F y ∂Pp ≤ 4 := fun F hF ↦
      (integral_mono (hdom.mono' Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (hF y).1]; exact (hF y).2))
        hdom fun y ↦ (hF y).2).trans hdom_int
    have habs_le : ∀ x : ℝ, |x| ≤ 1 + x ^ 2 :=
      fun x ↦ by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    refine ⟨hle_dom _ fun y ↦ ⟨abs_nonneg _, ?_⟩, hle_dom _ fun y ↦ ⟨sq_nonneg _, ?_⟩,
      hle_dom _ fun y ↦ ⟨by positivity, ?_⟩, hle_dom _ fun y ↦ ⟨by positivity, ?_⟩,
      hle_dom _ fun y ↦ ⟨by positivity, ?_⟩, hle_dom _ fun y ↦ ⟨by positivity, ?_⟩⟩ <;>
      nlinarith [habs_le (partialDeriv φ 0 (g y)), sq_nonneg (partialDeriv φ 0 (g y)),
        Nat.cast_nonneg (α := ℝ) (y 0)]
  · intro hmem; have hsq := hmem.integrable_sq
    rw [show (fun y : Fin 1 → ℕ ↦ (bregmanDivergence φ (natVecToEuclid y) (g y) +
          (y 0 : ℝ) * partialDeriv φ 0 (g y)) ^ 2) =
        fun y ↦ ((y 0 : ℝ) * piecewiseQuadSlopeSeq (y 0)) ^ 2 from
          funext fun y ↦ by rw [hdiag, zero_add, hpd_seq],
      integrable_comp_eval0_iff (h := fun k : ℕ ↦ ((k : ℝ) * piecewiseQuadSlopeSeq k) ^ 2),
      integrable_poissonMeasure_iff] at hsq; exact not_summable_poisson1_inv (fun k ↦ by
      have hfac_eq : (Nat.factorial (k + 4) : ℝ) =
          ((k + 4 : ℕ) : ℝ) * (Nat.factorial (k + 4 - 1) : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : k + 4 ≠ 0)).symm
      rw [Real.norm_of_nonneg (sq_nonneg _), piecewiseQuadSlopeSeq_def]
      simp only [show ¬ k + 4 < 4 by omega, ↓reduceIte, NNReal.coe_one, one_pow, mul_one]
      rw [mul_pow, Real.sq_sqrt (by positivity), hfac_eq]
      have hk_pos : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := by positivity
      have hkm_pos : (0 : ℝ) < (Nat.factorial (k + 4 - 1) : ℝ) := by positivity
      field_simp) hsq
private lemma integral_prod_fin2_eval {ν : Fin 2 → ℝ≥0} {f₀ f₁ : ℕ → ℝ} :
    ∫ y : Fin 2 → ℕ, f₀ (y 0) * f₁ (y 1) ∂poissonVecMeasure ν =
      (∫ k : ℕ, f₀ k ∂poissonMeasure (ν 0)) * (∫ k : ℕ, f₁ k ∂poissonMeasure (ν 1)) := by
  let e : (Fin 2 → ℕ) ≃ᵐ (ℕ × ℕ) := ⟨⟨fun y ↦ (y 0, y 1), fun p i ↦ if i = 0 then p.1 else p.2,
    fun y ↦ funext fun i ↦ by fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩, .of_discrete, .of_discrete⟩
  have hmp : MeasurePreserving e (poissonVecMeasure ν)
      ((poissonMeasure (ν 0)).prod (poissonMeasure (ν 1))) := by
    refine ⟨e.measurable, Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_⟩
    rw [Measure.map_apply e.measurable (measurableSet_singleton _),
      show e ⁻¹' {(a, b)} = {e.symm (a, b)} by ext y; simp [← e.eq_symm_apply],
      poissonVecMeasure_def, Measure.pi_singleton, Fin.prod_univ_two,
      ← Set.singleton_prod_singleton, Measure.prod_prod]; simp [e]
  have hmap : ∫ y : Fin 2 → ℕ, f₀ (y 0) * f₁ (y 1) ∂poissonVecMeasure ν =
      ∫ p : ℕ × ℕ, f₀ p.1 * f₁ p.2 ∂((poissonMeasure (ν 0)).prod (poissonMeasure (ν 1))) := by
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]; rfl
  rw [hmap]; exact integral_prod_mul f₀ f₁

/-- Counterexample to the cross-covariance omission in `app:cb_rvar` (`paper.tex:1676`). -/
theorem cb_rvar_cross_covariance_counterexample : let μ : Fin 2 → ℝ≥0 := fun _ ↦ 1
    let φ := sqPotential (n := 2)
    let g : (Fin 2 → ℕ) → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 (fun _ ↦ (y 0 : ℝ))
    let Q := (poissonVecMeasure (shrunkRate μ (1 / 2))).prod
      (poissonVecMeasure (shrunkRate μ (1 / 2)))
    variance (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦
        ∑ i : Fin 2, (x.2 i : ℝ) * partialDeriv φ i (g x.1)) Q = 5 ∧
      (∑ i : Fin 2, variance (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦
        (x.2 i : ℝ) * partialDeriv φ i (g x.1)) Q = 4) ∧
      (variance (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦
        ∑ i : Fin 2, (x.2 i : ℝ) * partialDeriv φ i (g x.1)) Q ≠
      ∑ i : Fin 2, variance (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦
        (x.2 i : ℝ) * partialDeriv φ i (g x.1)) Q) := by
  intro μ φ g Q; set ν := shrunkRate μ (1 / 2); set P := poissonVecMeasure ν
  have hν : ∀ i : Fin 2, ν i = (1 / 2 : ℝ≥0) := fun i ↦ by
    apply NNReal.coe_injective; simp [ν, shrunkRate_apply, μ]; norm_num
  have hpd : ∀ y : Fin 2 → ℕ, ∀ i : Fin 2, partialDeriv φ i (g y) = 2 * (y 0 : ℝ) :=
    fun y i ↦ by dsimp only [φ, g]; simp
  have hint_c : ∀ i : Fin 2, ∫ y : Fin 2 → ℕ, (y i : ℝ) ∂P = 1 / 2 := fun i ↦ by
    rw [integral_coord_poissonVecMeasure, hν]; norm_num
  have hint_sq : ∀ i : Fin 2, ∫ y : Fin 2 → ℕ, (y i : ℝ) ^ 2 ∂P = 3 / 4 := fun i ↦ by
    have hmp := measurePreserving_eval (fun j ↦ poissonMeasure (ν j)) i
    have h1d : ∫ k : ℕ, (k : ℝ) ^ 2 ∂poissonMeasure (ν i) = ((ν i : ℝ) ^ 2 + (ν i : ℝ)) := by
      have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure (ν i)
      rwa [integral_map (by fun_prop) (by fun_prop)] at h
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable] at h1d
    simpa only [P, poissonVecMeasure_def, hν] using h1d.trans (by rw [hν]; norm_num)
  have hint_cross : ∫ y : Fin 2 → ℕ, (y 0 : ℝ) * (y 1 : ℝ) ∂P = 1 / 4 := by
    rw [integral_prod_fin2_eval, TauCeti.Probability.integral_natCast_poissonMeasure,
      TauCeti.Probability.integral_natCast_poissonMeasure, hν, hν]; norm_num
  have hvar_prod : ∀ (f : (Fin 2 → ℕ) → ℝ) (C : ℝ),
      (∀ y, |f y| ≤ C * (1 + (y 0 : ℝ) + (y 1 : ℝ))) →
      variance (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (2 * (x.1 0 : ℝ)) * f x.2) Q =
        3 * (∫ y, f y ^ 2 ∂P) - (∫ y, f y ∂P) ^ 2 := fun f C hf ↦ by
    have hm : MemLp (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (2 * (x.1 0 : ℝ)) * f x.2) 2 Q := by
      rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
      exact integrable_of_poly_bound_prod_fin2 (4 * C ^ 2) 4 fun q ↦ by
        set S := 1 + (q.1 0 : ℝ) + (q.1 1 : ℝ) + (q.2 0 : ℝ) + (q.2 1 : ℝ)
        rw [abs_pow, abs_mul, abs_of_nonneg (by positivity)]
        have h1 : 2 * (q.1 0 : ℝ) ≤ 2 * S := by
          dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) (q.1 1),
            Nat.cast_nonneg (α := ℝ) (q.2 0), Nat.cast_nonneg (α := ℝ) (q.2 1)]
        have h2 : |f q.2| ≤ max C 0 * S := (hf q.2).trans (mul_le_mul (le_max_left C 0)
          (by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) (q.1 0),
            Nat.cast_nonneg (α := ℝ) (q.1 1)]) (by positivity) (le_max_right C 0))
        have hmax : (max C 0) ^ 2 ≤ C ^ 2 := by
          rcases le_total C 0 with hC | hC <;> simp [hC, sq_nonneg]
        have hlin : (2 * (q.1 0 : ℝ)) * |f q.2| ≤ 2 * max C 0 * S ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (q.1 0), abs_nonneg (f q.2)]
        calc ((2 * (q.1 0 : ℝ)) * |f q.2|) ^ 2 ≤ (2 * max C 0 * S ^ 2) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hlin 2
          _ ≤ 4 * C ^ 2 * S ^ 4 := by nlinarith [sq_nonneg (S ^ 2)]
    dsimp only [Q]; rw [variance_eq_sub hm,
      integral_prod_mul (f := fun y : Fin 2 → ℕ ↦ 2 * (y 0 : ℝ)) (g := f)]
    simp only [Pi.pow_apply]
    rw [show (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ ((2 * (x.1 0 : ℝ)) * f x.2) ^ 2) =
        fun x ↦ (4 * (x.1 0 : ℝ) ^ 2) * f x.2 ^ 2 from funext fun x ↦ by ring,
      integral_prod_mul (f := fun y : Fin 2 → ℕ ↦ 4 * (y 0 : ℝ) ^ 2) (g := fun y ↦ f y ^ 2),
      integral_const_mul, integral_const_mul]
    change (4 * ∫ a : Fin 2 → ℕ, (a 0 : ℝ) ^ 2 ∂P) * (∫ y, f y ^ 2 ∂P) -
      ((2 * ∫ a : Fin 2 → ℕ, (a 0 : ℝ) ∂P) * (∫ y, f y ∂P)) ^ 2 = _
    rw [hint_c 0, hint_sq 0]; ring
  have hvar_i : ∀ i : Fin 2, variance (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦
      (x.2 i : ℝ) * partialDeriv φ i (g x.1)) Q = 2 := fun i ↦ by
    rw [show (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦ (x.2 i : ℝ) * partialDeriv φ i (g x.1)) =
        fun x ↦ (2 * (x.1 0 : ℝ)) * (x.2 i : ℝ) from funext fun x ↦ by rw [hpd]; ring,
      hvar_prod (fun y : Fin 2 → ℕ ↦ (y i : ℝ)) 1 fun y ↦ by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith [fin2_coord_le_sum y i],
      hint_c i, hint_sq i]; norm_num
  have hvar_sum : variance (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦
      ∑ i : Fin 2, (x.2 i : ℝ) * partialDeriv φ i (g x.1)) Q = 5 := by
    rw [show (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦
          ∑ i : Fin 2, (x.2 i : ℝ) * partialDeriv φ i (g x.1)) =
        fun x ↦ (2 * (x.1 0 : ℝ)) * ((x.2 0 : ℝ) + (x.2 1 : ℝ)) from
          funext fun x ↦ by simp only [Fin.sum_univ_two, hpd]; ring,
      hvar_prod (fun y : Fin 2 → ℕ ↦ (y 0 : ℝ) + (y 1 : ℝ)) 1 fun y ↦ by
        rw [abs_of_nonneg (by positivity)]; linarith]
    have hs0 := integrable_natCast_pow_poissonVecMeasure ν 0 2
    have hs1 := integrable_natCast_pow_poissonVecMeasure ν 1 2
    have hcr : Integrable (fun y : Fin 2 → ℕ ↦ (y 0 : ℝ) * (y 1 : ℝ)) (poissonVecMeasure ν) :=
      integrable_of_poly_bound_fin2 1 2 fun y ↦ by
        rw [abs_of_nonneg (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)]
    have hsum1 : ∫ y : Fin 2 → ℕ, ((y 0 : ℝ) + (y 1 : ℝ)) ∂P = 1 := by
      dsimp only [P]; rw [integral_add (integrable_coord_poissonVecMeasure ν 0)
        (integrable_coord_poissonVecMeasure ν 1), hint_c 0, hint_c 1]; norm_num
    have hsum2 : ∫ y : Fin 2 → ℕ, ((y 0 : ℝ) + (y 1 : ℝ)) ^ 2 ∂P = 2 := by
      have hs0_cr : Integrable (fun y : Fin 2 → ℕ ↦ (y 0 : ℝ) ^ 2 + 2 * ((y 0 : ℝ) * (y 1 : ℝ)))
          (poissonVecMeasure ν) := hs0.add (hcr.const_mul 2)
      dsimp only [P]; rw [show (fun y : Fin 2 → ℕ ↦ ((y 0 : ℝ) + (y 1 : ℝ)) ^ 2) =
          fun y ↦ ((y 0 : ℝ) ^ 2 + 2 * ((y 0 : ℝ) * (y 1 : ℝ))) + (y 1 : ℝ) ^ 2 from
          funext fun y ↦ by ring,
        integral_add hs0_cr hs1, integral_add hs0 (hcr.const_mul 2), integral_const_mul]
      change (∫ y : Fin 2 → ℕ, (y 0 : ℝ) ^ 2 ∂P) +
        2 * (∫ y : Fin 2 → ℕ, (y 0 : ℝ) * (y 1 : ℝ) ∂P) + (∫ y : Fin 2 → ℕ, (y 1 : ℝ) ^ 2 ∂P) = 2
      rw [hint_sq 0, hint_sq 1, hint_cross]; norm_num
    rw [hsum1, hsum2]; norm_num
  have hsum_eq : ∑ i : Fin 2, variance (fun x : (Fin 2 → ℕ) × (Fin 2 → ℕ) ↦
      (x.2 i : ℝ) * partialDeriv φ i (g x.1)) Q = 4 := by
    simp only [Fin.sum_univ_two, hvar_i]; norm_num
  exact ⟨hvar_sum, hsum_eq, by rw [hvar_sum, hsum_eq]; norm_num⟩

/-! ### 5. Irreducible variance (`prop:cb_ivar`, `eq:cb_ivar_bd`) -/

/-- Smooth convex one-sided quadratic potential `φ(x) = (min (x_0 - 1) 0)^2 / 2` on
`EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def huberNegPotential (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (min (x 0 - 1) 0) ^ 2 / 2

/-- Definitional unfolding of `huberNegPotential`. -/
theorem huberNegPotential_def (x : EuclideanSpace ℝ (Fin 1)) :
    huberNegPotential x = (min (x 0 - 1) 0) ^ 2 / 2 := rfl
private lemma hasDerivAt_huberNeg1d (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min (s - 1) 0) ^ 2 / 2) (min (t - 1) 0) t := by
  rcases lt_trichotomy t 1 with ht | rfl | ht
  · rw [min_eq_left (sub_nonpos.mpr ht.le)]
    exact (by convert ((((hasDerivAt_id' t).sub_const 1).pow 2).div_const 2) using 1; simp :
      HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2 / 2) (t - 1) t).congr_of_eventuallyEq
        (Eventually.mono (Iio_mem_nhds ht) fun s hs ↦ by
          dsimp only; rw [min_eq_left (sub_nonpos.mpr hs.le)])
  · rw [sub_self, min_self, hasDerivAt_iff_isLittleO_nhds_zero]
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h : ℝ ↦ ?_)).trans_isLittleO
      (by simpa using (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)))
    simp only [add_sub_cancel_left, sub_self, min_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, sub_zero, smul_zero, one_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (min h 0) ^ 2 / 2),
      Real.norm_of_nonneg (sq_nonneg h)]
    rcases le_total h 0 with hh | hh
    · rw [min_eq_left hh]; linarith [sq_nonneg h]
    · rw [min_eq_right hh, zero_pow (by norm_num)]; linarith [sq_nonneg h]
  · rw [min_eq_right (sub_nonneg.mpr ht.le)]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds ht)
      fun s hs ↦ by dsimp only; rw [min_eq_right (sub_nonneg.mpr hs.le)]; norm_num)

/-- `huberNegPotential` is everywhere Fréchet differentiable. -/
theorem differentiable_huberNegPotential : Differentiable ℝ huberNegPotential := fun x ↦ by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  exact ((hasDerivAt_huberNeg1d (x 0)).comp_hasFDerivAt x p0.hasFDerivAt).differentiableAt

/-- The partial derivative of `huberNegPotential` at `x` is `min (x 0 - 1) 0`. -/
@[simp] theorem partialDeriv_huberNegPotential (x : EuclideanSpace ℝ (Fin 1)) :
    partialDeriv huberNegPotential 0 x = min (x 0 - 1) 0 := by
  let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
  rw [partialDeriv_def, show huberNegPotential =
      (fun s : ℝ ↦ (min (s - 1) 0) ^ 2 / 2) ∘ p0 from rfl,
    ((hasDerivAt_huberNeg1d (x 0)).comp_hasFDerivAt x p0.hasFDerivAt).fderiv]
  simp [p0, EuclideanSpace.single]

/-- `huberNegPotential` is convex on `Set.univ`. -/
theorem convexOn_huberNegPotential : ConvexOn ℝ univ huberNegPotential := by
  let ψ : ℝ → ℝ := fun s ↦ (min (s - 1) 0) ^ 2 / 2
  have hdiff : Differentiable ℝ ψ := fun s ↦ (hasDerivAt_huberNeg1d s).differentiableAt
  have hconv1 := MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn (by rw [show deriv ψ = fun s ↦ min (s - 1) 0 from funext fun s ↦
      (hasDerivAt_huberNeg1d s).deriv]; exact fun _ _ _ _ hab ↦ min_le_min_right 0 (by linarith))
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [huberNegPotential_def, ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hconv1.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab

/-- Spike-at-one estimator `g(y) = 0` when `y 0 = 1` and `e_0` otherwise. -/
@[expose] def spikeZeroEstimator (y : Fin 1 → ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (if y 0 = 1 then 0 else 1)

/-- Definitional unfolding of `spikeZeroEstimator`. -/
theorem spikeZeroEstimator_def (y : Fin 1 → ℕ) :
    spikeZeroEstimator y = EuclideanSpace.single 0 (if y 0 = 1 then 0 else 1) := rfl

/-- Counterexample to the misprinted envelope `|∇_i φ(g(y))|` in `prop:cb_ivar` (`eq:cb_ivar_bd`,
`paper.tex:876–892`). -/
theorem cb_ivar_misprint_counterexample : let μ : Fin 1 → ℝ≥0 := fun _ ↦ 10
    let φ := huberNegPotential; let g := spikeZeroEstimator; let y₀ : Fin 1 → ℕ := fun _ ↦ 2
    let S : Finset (Fin 1 → ℕ) := Fintype.piFinset fun j : Fin 1 ↦ Finset.Iic (y₀ j)
    ConvexOn ℝ univ φ ∧ Differentiable ℝ φ ∧
      MemLp (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) 2 (poissonVecMeasure μ) ∧
      MemLp (fun y ↦ ∑ i : Fin 1, partialDeriv φ i (g y) * (y i : ℝ)) 2 (poissonVecMeasure μ) ∧
      (|partialDeriv φ 0 (g y₀)| <
        Finset.sup' S ⟨y₀, Fintype.mem_piFinset.mpr fun _j ↦ Finset.mem_Iic.mpr le_rfl⟩
          (fun z ↦ |partialDeriv φ 0 (g z)|)) ∧
      (2 * variance (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y) +
          ∑ i : Fin 1, partialDeriv φ i (g y) * (y i : ℝ)) (poissonVecMeasure μ) +
        2 * ∫ y, (∑ i : Fin 1, |partialDeriv φ i (g y)| * (y i : ℝ)) ^ 2
          ∂poissonVecMeasure μ < 100 * Real.exp (-10)) ∧
      (∀ᶠ p in 𝓝[>] (0 : ℝ), 100 * Real.exp (-10) <
        variance (cbInfEstimator φ g (projIcc 0 1 zero_le_one p)) (poissonVecMeasure μ)) := by
  intro μ φ g y₀ S; set P := poissonVecMeasure μ
  have hy_iff : ∀ (y : Fin 1 → ℕ) (k : ℕ), (y = fun _ ↦ k) ↔ y 0 = k := fun y k ↦
    ⟨fun h ↦ by simp [h], fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  have hpd_g : ∀ y : Fin 1 → ℕ, partialDeriv φ 0 (g y) = if y 0 = 1 then -1 else 0 := fun y ↦ by
    dsimp only [φ, g]; rw [partialDeriv_huberNegPotential, spikeZeroEstimator_def]
    by_cases hy1 : y 0 = 1 <;> simp [hy1, EuclideanSpace.single]
  have hb_g : ∀ y : Fin 1 → ℕ, bregmanDivergence φ (natVecToEuclid y) (g y) =
      if y 0 = 0 ∨ y 0 = 1 then 1 / 2 else 0 := fun y ↦ by
    dsimp only [φ, g]; rw [bregmanDivergence_eq_sum, Fin.sum_univ_one]
    have hpd' : partialDeriv huberNegPotential 0 (spikeZeroEstimator y) =
        if y 0 = 1 then -1 else 0 := hpd_g y
    rw [hpd', huberNegPotential_def, huberNegPotential_def, spikeZeroEstimator_def]
    rcases Nat.lt_trichotomy (y 0) 1 with hy0 | hy1 | hy2
    · simp [show y 0 = 0 by omega, EuclideanSpace.single]
    · simp [hy1, EuclideanSpace.single]; norm_num
    · have hy_ge : (0 : ℝ) ≤ (y 0 : ℝ) - 1 := by
        linarith [show (1 : ℝ) ≤ (y 0 : ℝ) by exact_mod_cast (by omega : 1 ≤ y 0)]
      simp [show y 0 ≠ 0 by omega, show y 0 ≠ 1 by omega,
        EuclideanSpace.single, min_eq_right hy_ge]
  have hgradY_g : ∀ y : Fin 1 → ℕ,
      (∑ i : Fin 1, partialDeriv φ i (g y) * (y i : ℝ)) = if y 0 = 1 then -1 else 0 := fun y ↦ by
    rw [Fin.sum_univ_one, hpd_g]; by_cases hy1 : y 0 = 1 <;> simp [hy1]
  have hmemD : MemLp (fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y)) 2 P :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by rw [hb_g]; split_ifs <;> norm_num)
  have hmemG : MemLp (fun y ↦ ∑ i : Fin 1, partialDeriv φ i (g y) * (y i : ℝ)) 2 P :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by rw [hgradY_g]; split_ifs <;> norm_num)
  have hsing : ∀ k : ℕ, P.real {fun _ ↦ k} =
      Real.exp (-10) * (10 : ℝ) ^ k / (Nat.factorial k : ℝ) := fun k ↦ by
    simpa [P, μ] using poissonVecMeasure_fin1_real_singleton 10 k
  have hsi : ∀ (a : Fin 1 → ℕ) (c : ℝ), Integrable (fun y ↦ if y = a then c else 0) P :=
    fun a c ↦ integrable_of_singleton_support _ a _ fun y hy ↦ by simp [hy]
  refine ⟨convexOn_huberNegPotential, differentiable_huberNegPotential, hmemD, hmemG, ?_, ?_, ?_⟩
  · have hle := Finset.le_sup' (f := fun z ↦ |partialDeriv φ 0 (g z)|)
      (Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Iic.mpr (by simp [y₀]) :
        (fun _ : Fin 1 ↦ 1) ∈ S)
    rw [hpd_g (fun _ ↦ 1)] at hle; rw [hpd_g y₀]; simp [y₀] at hle ⊢; linarith
  · let Z : (Fin 1 → ℕ) → ℝ := fun y ↦ bregmanDivergence φ (natVecToEuclid y) (g y) +
        ∑ i : Fin 1, partialDeriv φ i (g y) * (y i : ℝ)
    have hZ_sq : (fun y ↦ (Z y) ^ 2) = fun y ↦ (if y = (fun _ ↦ 0) then (1 / 4 : ℝ) else 0) +
        (if y = (fun _ ↦ 1) then (1 / 4 : ℝ) else 0) := by
      ext y; simp only [Z, hb_g, hgradY_g, hy_iff]
      rcases eq_or_ne (y 0) 0 with h0 | h0 <;> rcases eq_or_ne (y 0) 1 with h1 | h1
      · exact absurd (h0.symm.trans h1) (by decide)
      · simp [h0]; norm_num
      · simp [h1]; norm_num
      · simp [h0, h1]
    have hmemZ : MemLp Z 2 P := hmemD.add hmemG
    have hvar_le : variance Z P ≤ (11 / 4 : ℝ) * Real.exp (-10) := by
      rw [variance_eq_sub hmemZ, show P[Z ^ 2] = (11 / 4 : ℝ) * Real.exp (-10) by
        change (∫ y, (Z y) ^ 2 ∂P) = _; rw [hZ_sq, integral_add (hsi _ _) (hsi _ _),
          integral_singleton_ite, integral_singleton_ite, hsing 0, hsing 1]
        simp [Nat.factorial]; ring]; linarith [sq_nonneg P[Z]]
    have hH_int : (∫ y, (∑ i : Fin 1, |partialDeriv φ i (g y)| * (y i : ℝ)) ^ 2 ∂P) =
        10 * Real.exp (-10) := by
      rw [show (fun y : Fin 1 → ℕ ↦ (∑ i : Fin 1, |partialDeriv φ i (g y)| * (y i : ℝ)) ^ 2) =
          fun y ↦ if y = (fun _ ↦ 1) then (1 : ℝ) else 0 from funext fun y ↦ by
            simp only [Fin.sum_univ_one, hpd_g, hy_iff]; by_cases hy1 : y 0 = 1 <;> simp [hy1],
        integral_singleton_ite, hsing 1]; simp [Nat.factorial]; ring
    linarith [Real.exp_pos (-10 : ℝ)]
  · have hcb_bound : ∀ r : unitInterval, 0 < (r : ℝ) → ∀ y : Fin 1 → ℕ,
        |cbInfEstimator φ g r y| ≤ 1 / 2 + (y 0 : ℝ) := by
      intro r hr y; rw [cbInfEstimator_eq_bregman_split, Fin.sum_univ_one]
      set B := Measure.pi fun i : Fin 1 ↦ binomial (y i) r
      have h1_le : |∫ ω : Fin 1 → ℕ, (bregmanDivergence φ (natVecToEuclid (y - ω)) (g (y - ω)) +
          ∑ i : Fin 1, ((y - ω) i : ℝ) * partialDeriv φ i (g (y - ω))) ∂B| ≤ 1 / 2 := by
        rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ((integral_mono
          (integrable_pi_binomial y r _).norm (integrable_const (1 / 2 : ℝ)) fun ω ↦ ?_).trans_eq
            (by simp)); rw [Real.norm_eq_abs, Fin.sum_univ_one, hb_g, hpd_g]
        rcases eq_or_ne (y 0 - ω 0) 0 with h0 | h0
        · simp [h0]
        · rcases eq_or_ne (y 0 - ω 0) 1 with h1 | h1
          · simp [h1]; norm_num
          · simp [h0, h1]
      have hmean_bin : ∫ ω : Fin 1 → ℕ, (ω 0 : ℝ) ∂B = (r : ℝ) * (y 0 : ℝ) :=
        integral_of_hasLaw_binomial ⟨.of_discrete, by
          have hmp := measurePreserving_eval (fun i : Fin 1 ↦ binomial (y i) r) 0
          change B.map (Nat.cast ∘ Function.eval 0) = (binomial (y 0) r).map Nat.cast
          rw [← Measure.map_map .of_discrete hmp.measurable, hmp.map_eq]⟩
      have hcoeff_nn : 0 ≤ (1 - (r : ℝ)) / (r : ℝ) := div_nonneg (sub_nonneg.mpr r.2.2) hr.le
      have hint_abs : |∫ ω : Fin 1 → ℕ, (ω 0 : ℝ) * partialDeriv φ 0 (g (y - ω)) ∂B| ≤
          (r : ℝ) * (y 0 : ℝ) := by
        rw [← Real.norm_eq_abs]; refine (norm_integral_le_integral_norm _).trans ((integral_mono
          (integrable_pi_binomial y r _).norm (integrable_pi_binomial y r _) fun ω ↦ ?_).trans_eq
            hmean_bin); rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hpd_g]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by split_ifs <;> norm_num)
      have h2_le : |((1 - (r : ℝ)) / (r : ℝ)) *
          ∫ ω : Fin 1 → ℕ, (ω 0 : ℝ) * partialDeriv φ 0 (g (y - ω)) ∂B| ≤ (y 0 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hcoeff_nn]
        calc ((1 - (r : ℝ)) / (r : ℝ)) *
              |∫ ω : Fin 1 → ℕ, (ω 0 : ℝ) * partialDeriv φ 0 (g (y - ω)) ∂B| ≤
            ((1 - (r : ℝ)) / (r : ℝ)) * ((r : ℝ) * (y 0 : ℝ)) :=
              mul_le_mul_of_nonneg_left hint_abs hcoeff_nn
          _ = (1 - (r : ℝ)) * (y 0 : ℝ) := by field_simp [hr.ne']
          _ ≤ (y 0 : ℝ) := by nlinarith [r.2.1, Nat.cast_nonneg (α := ℝ) (y 0)]
      exact (abs_sub _ _).trans (add_le_add h1_le h2_le)
    have hue_eq : ∀ y : Fin 1 → ℕ, ueEstimator φ g y =
        (if y = (fun _ ↦ 0) then (1 / 2 : ℝ) else 0) -
          (if y = (fun _ ↦ 1) then (1 / 2 : ℝ) else 0) +
          (if y = (fun _ ↦ 2) then (2 : ℝ) else 0) := fun y ↦ by
      simp only [ueEstimator_def, Fin.sum_univ_one, hb_g, hpd_g, shiftDownCount_apply_self,
        hy_iff]
      rcases show y 0 = 0 ∨ y 0 = 1 ∨ y 0 = 2 ∨ 3 ≤ y 0 by omega with h | h | h | h
      · simp [h]
      · simp [h]; norm_num
      · simp [h]
      · simp [show y 0 ≠ 0 by omega, show y 0 ≠ 1 by omega, show y 0 ≠ 2 by omega,
          show y 0 - 1 ≠ 1 by omega]
    have hue_int_lt : ∫ y, ueEstimator φ g y ∂P < 1 / 100 := by
      have hsi01 : Integrable (fun y ↦ (if y = (fun _ ↦ 0) then (1 / 2 : ℝ) else 0) -
          (if y = (fun _ ↦ 1) then (1 / 2 : ℝ) else 0)) P :=
        (hsi (fun _ ↦ 0) (1 / 2)).sub (hsi (fun _ ↦ 1) (1 / 2))
      rw [show ueEstimator φ g = fun y ↦ ((if y = (fun _ ↦ 0) then (1 / 2 : ℝ) else 0) -
          (if y = (fun _ ↦ 1) then (1 / 2 : ℝ) else 0)) +
          (if y = (fun _ ↦ 2) then (2 : ℝ) else 0) from funext hue_eq,
        integral_add hsi01 (hsi _ _), integral_sub (hsi _ _) (hsi _ _),
        integral_singleton_ite, integral_singleton_ite, integral_singleton_ite, hsing 0, hsing 1,
        hsing 2]
      have hexp_inv : Real.exp (-10) < 1 / 20000 := by
        rw [Real.exp_neg, one_div]; refine (inv_lt_inv₀ (Real.exp_pos 10) (by norm_num)).mpr
          ((by norm_num : (20000 : ℝ) < (2.7 : ℝ) ^ 10).trans ?_)
        simpa only [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] using pow_lt_pow_left₀
          (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < Real.exp 1) (by norm_num)
          (by norm_num : 10 ≠ 0)
      rw [show Real.exp (-10) * 10 ^ 0 / (Nat.factorial 0 : ℝ) * (1 / 2) -
          Real.exp (-10) * 10 ^ 1 / (Nat.factorial 1 : ℝ) * (1 / 2) +
          Real.exp (-10) * 10 ^ 2 / (Nat.factorial 2 : ℝ) * 2 = (191 / 2 : ℝ) * Real.exp (-10) by
        simp [Nat.factorial]; ring]; linarith
    have hp_Ioo : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ), p ∈ Ioo (0 : ℝ) 1 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ)))
    have hp_pos : ∀ p ∈ Ioo (0 : ℝ) 1, 0 < ((projIcc 0 1 zero_le_one p : unitInterval) : ℝ) :=
      fun p hp ↦ (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hp) ▸ hp.1 :
        0 < ((projIcc 0 1 zero_le_one p : unitInterval) : ℝ))
    have hpt_ev : ∀ᶠ p : ℝ in 𝓝[>] (0 : ℝ),
        3 / 2 < cbInfEstimator φ g (projIcc 0 1 zero_le_one p) y₀ :=
      ((show ueEstimator φ g y₀ = 2 by simp only [hue_eq, hy_iff]; simp [y₀]) ▸
        tendsto_cbInfEstimator_noiseless φ g y₀).eventually (Ioi_mem_nhds (by norm_num))
    have hint_ev :=
      (tendsto_integral_filter_of_dominated_convergence (fun y : Fin 1 → ℕ ↦ 1 / 2 + (y 0 : ℝ))
        (Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
        (hp_Ioo.mono fun p hp ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs]; exact hcb_bound _ (hp_pos p hp) y)
        ((integrable_const _).add (integrable_coord_poissonVecMeasure μ 0))
        (ae_of_all _ fun y ↦ tendsto_cbInfEstimator_noiseless φ g y)).eventually
        (Iio_mem_nhds hue_int_lt)
    refine (hp_Ioo.and (hpt_ev.and hint_ev)).mono fun p ⟨hp, hpt, hint_p⟩ ↦ ?_
    set Fp := cbInfEstimator φ g (projIcc 0 1 zero_le_one p)
    have hmem_Fp : MemLp Fp 2 P :=
      ((memLp_const (1 / 2 : ℝ)).add (memLp_coord_poissonVecMeasure μ 0 2)).mono'
        Measurable.of_discrete.aestronglyMeasurable
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hcb_bound _ (hp_pos p hp) y)
    have hsq_int : Integrable (fun y : Fin 1 → ℕ ↦ (Fp y - ∫ z, Fp z ∂P) ^ 2) P :=
      (hmem_Fp.sub (memLp_const _)).integrable_sq
    have hsum : Summable (fun y : Fin 1 → ℕ ↦ P.real {y} • (Fp y - ∫ z, Fp z ∂P) ^ 2) :=
      ((integrable_iff_summable_real_singleton P _).mp hsq_int).congr fun y ↦ by
        rw [smul_eq_mul, abs_of_nonneg (sq_nonneg _)]
    have hle_atom : P.real {y₀} * (Fp y₀ - ∫ z, Fp z ∂P) ^ 2 ≤ variance Fp P := by
      rw [variance_eq_integral hmem_Fp.aemeasurable, integral_countable hsq_int]
      simpa only [smul_eq_mul] using Summable.le_tsum hsum y₀ fun y _ ↦ by positivity
    have hP_y0 : P.real {y₀} = 50 * Real.exp (-10) := by
      rw [show y₀ = fun _ ↦ 2 from rfl, hsing 2]; simp [Nat.factorial]; ring
    have hdiff_gt : (149 / 100 : ℝ) < Fp y₀ - ∫ z, Fp z ∂P := by linarith
    have hsq_gt : (21 / 10 : ℝ) < (Fp y₀ - ∫ z, Fp z ∂P) ^ 2 := by nlinarith
    exact ((by linarith [Real.exp_pos (-10 : ℝ)] :
      100 * Real.exp (-10) < (50 * Real.exp (-10)) * (21 / 10)).trans
      (mul_lt_mul_of_pos_left hsq_gt (by positivity))).trans_le (hP_y0 ▸ hle_atom)

/-! ### 6. Joint intended-domain non-vacuity witnesses -/

/-- Non-constant linear shrinkage estimator on `Fin 2 → ℕ`:
`g_i(y) = (4/5) y_i + (1/5) ((y_0 + y_1) / 2)`. -/
@[expose] def shrinkageEstimator (y : Fin 2 → ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ (4 / 5 : ℝ) * (y i : ℝ) + (1 / 5 : ℝ) * (((y 0 : ℝ) + (y 1 : ℝ)) / 2))

/-- Definitional unfolding of `shrinkageEstimator`. -/
theorem shrinkageEstimator_def (y : Fin 2 → ℕ) : shrinkageEstimator y =
    WithLp.toLp 2 (fun i ↦ (4 / 5 : ℝ) * (y i : ℝ) +
      (1 / 5 : ℝ) * (((y 0 : ℝ) + (y 1 : ℝ)) / 2)) := rfl

/-- Coordinate evaluation of `shrinkageEstimator`. -/
@[simp] theorem shrinkageEstimator_apply (y : Fin 2 → ℕ) (i : Fin 2) : shrinkageEstimator y i =
    (4 / 5 : ℝ) * (y i : ℝ) + (1 / 5 : ℝ) * (((y 0 : ℝ) + (y 1 : ℝ)) / 2) := rfl
private lemma shrinkageEstimator_bounds (y : Fin 2 → ℕ) (i : Fin 2) :
    0 ≤ shrinkageEstimator y i ∧ shrinkageEstimator y i ≤ (y 0 : ℝ) + (y 1 : ℝ) := by
  rw [shrinkageEstimator_apply]; refine ⟨by positivity, ?_⟩; fin_cases i <;> simp <;>
    linarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)]
private lemma paddedShrinkage_bounds (y : Fin 2 → ℕ) (i : Fin 2) :
    (1 / 10 : ℝ) ≤ paddedEstimator shrinkageEstimator (1 / 10) y i ∧
      paddedEstimator shrinkageEstimator (1 / 10) y i ≤ 1 / 10 + (y 0 : ℝ) + (y 1 : ℝ) := by
  rw [paddedEstimator_apply]; have ⟨_, hle⟩ := shrinkageEstimator_bounds y i; split_ifs with h0
  · exact ⟨le_rfl, by linarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)]⟩
  · have hsum1 : (1 : ℝ) ≤ (y 0 : ℝ) + (y 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hzero ↦ h0 (by
        fin_cases i <;> simp [shrinkageEstimator_apply, show y 0 = 0 by omega,
          show y 1 = 0 by omega]))
    exact ⟨by rw [shrinkageEstimator_apply]; linarith [Nat.cast_nonneg (α := ℝ) (y i)],
      by linarith⟩
private lemma abs_log_paddedShrinkage_le (y : Fin 2 → ℕ) (i : Fin 2) :
    |Real.log (paddedEstimator shrinkageEstimator (1 / 10) y i)| ≤
      Real.log 10 + (y 0 : ℝ) + (y 1 : ℝ) := by
  have ⟨hlb, hub⟩ := paddedShrinkage_bounds y i
  have h1 := (Real.log_inv (10 : ℝ) ▸ one_div (10 : ℝ) ▸
    Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 10) hlb :
      -Real.log 10 ≤ Real.log (paddedEstimator shrinkageEstimator (1 / 10) y i))
  have h2 := Real.log_le_sub_one_of_pos
    (by linarith : 0 < paddedEstimator shrinkageEstimator (1 / 10) y i)
  have hL : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)],
    by linarith⟩
private lemma abs_mul_log_le {t : ℝ} (ht : 0 ≤ t) : |t * Real.log t| ≤ 1 + t ^ 2 := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp
  · rcases le_or_gt t 1 with ht1 | ht1
    · rw [← abs_neg, abs_of_nonneg (by nlinarith [Real.log_nonpos ht ht1])]
      have hmul := mul_le_mul_of_nonneg_left
        ((Real.log_inv t).symm ▸ Real.log_le_sub_one_of_pos (inv_pos.mpr htpos)) ht
      rw [mul_sub, mul_inv_cancel₀ htpos.ne', mul_one] at hmul; nlinarith [sq_nonneg t]
    · rw [abs_of_nonneg (mul_nonneg ht (Real.log_pos ht1).le)]
      nlinarith [Real.log_le_sub_one_of_pos htpos]
private lemma poissonDeviance_paddedShrinkage_bound (a : EuclideanSpace ℝ (Fin 2))
    (u : Fin 2 → ℕ) (S : ℝ) (ha : ∀ i : Fin 2, 0 ≤ a i) (hS1 : 1 ≤ S)
    (haS : ∀ i : Fin 2, a i ≤ 3 * S) (huS : 1 + (u 0 : ℝ) + (u 1 : ℝ) ≤ S) :
    |bregmanDivergence (negEntropyPotential (n := 2)) a
        (paddedEstimator shrinkageEstimator (1 / 10) u)| ≤
      4 * (17 + 3 * Real.log 10) * S ^ 2 := by
  set g := paddedEstimator shrinkageEstimator (1 / 10)
  have hg_pos := paddedEstimator_pos (by norm_num : (0 : ℝ) < 1 / 10)
    fun z i ↦ (shrinkageEstimator_bounds z i).1
  rw [bregmanDivergence_negEntropyPotential ha (hg_pos u), poissonDeviance_def, Fin.sum_univ_two,
    abs_mul, abs_of_nonneg (by norm_num)]; have hterm : ∀ i : Fin 2,
      |a i * Real.log (a i / g u i) + g u i - a i| ≤ (17 + 3 * Real.log 10) * S ^ 2 := fun i ↦ by
    have ⟨_, hgu⟩ := paddedShrinkage_bounds u i; have hlog_g := abs_log_paddedShrinkage_le u i
    have hL : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have hgu_le : g u i ≤ S := by linarith
    have hlog_le : |Real.log (g u i)| ≤ (1 + Real.log 10) * S := by nlinarith
    have hprod_le :
        |a i * Real.log (a i / g u i)| ≤ 1 + (a i) ^ 2 + a i * |Real.log (g u i)| := by
      rcases eq_or_lt_of_le (ha i) with ha0 | hapos
      · rw [← ha0]; simp
      · rw [Real.log_div hapos.ne' (hg_pos u i).ne', mul_sub]; refine (abs_sub _ _).trans ?_
        rw [abs_mul (a i) (Real.log (g u i)), abs_of_nonneg hapos.le]
        linarith [abs_mul_log_le hapos.le]
    have h1 := abs_sub (a i * Real.log (a i / g u i) + g u i) (a i)
    have h2 := abs_add_le (a i * Real.log (a i / g u i)) (g u i)
    rw [abs_of_nonneg (ha i)] at h1; rw [abs_of_nonneg (hg_pos u i).le] at h2
    nlinarith [ha i, haS i, abs_nonneg (Real.log (g u i)),
      show (a i) ^ 2 ≤ 9 * S ^ 2 by nlinarith [ha i, haS i],
      show a i * |Real.log (g u i)| ≤ 3 * (1 + Real.log 10) * S ^ 2 by
        nlinarith [ha i, haS i, abs_nonneg (Real.log (g u i))]]
  linarith [(abs_add_le _ _).trans (add_le_add (hterm 0) (hterm 1))]

/-- Joint intended-domain non-vacuity witness predicate on `n = 2`, `μ = ![2, 3]`, `p = 1/4`,
`B = 4`. -/
abbrev PoissonShrinkageMomentProps (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : (Fin 2 → ℕ) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  let μ : Fin 2 → ℝ≥0 := ![2, 3]; let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let B : ℕ := 4; let μp : Fin 2 → ℝ≥0 := fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i
  Integrable (fun y ↦ φ (natVecToEuclid y)) (poissonVecMeasure μ) ∧
    Integrable (fun y ↦ φ (g y)) (poissonVecMeasure μ) ∧
    Integrable (fun y ↦ ∑ i : Fin 2, partialDeriv φ i (g y) * (g y) i) (poissonVecMeasure μ) ∧
    (∀ i : Fin 2, Integrable (fun y ↦ partialDeriv φ i (g y)) (poissonVecMeasure μ)) ∧
    (∀ i : Fin 2, Integrable (fun y ↦ (y i : ℝ) * partialDeriv φ i (g y))
      (poissonVecMeasure μ)) ∧
    (∫ y, ueEstimator φ g y ∂poissonVecMeasure μ = testError φ μ g) ∧
    Integrable (fun y ↦ φ (natVecToEuclid y)) (poissonVecMeasure μp) ∧
    Integrable (fun q ↦ φ (thinTestEuclid p q)) (poissonBinomJoint μ p) ∧
    Integrable (fun y ↦ φ (g y)) (poissonVecMeasure μp) ∧
    Integrable (fun y ↦ ∑ i : Fin 2, partialDeriv φ i (g y) * (g y) i) (poissonVecMeasure μp) ∧
    (∀ i : Fin 2, Integrable (fun y ↦ partialDeriv φ i (g y)) (poissonVecMeasure μp)) ∧
    Integrable (fun q ↦ bregmanDivergence φ (thinTestEuclid p q) (g (thinTrainCount q)))
      (poissonBinomJoint μ p) ∧
    (∫ z, cbEstimator B φ g p z ∂cbJointMeasure μ p = shrunkTestError φ μ p g) ∧
    (∀ m ≤ 2, Integrable (fun q ↦ bregmanDivergence φ (natVecToEuclid q.2) (g q.1) *
      (totalCount q : ℝ) ^ m) ((poissonVecMeasure μ).prod (poissonVecMeasure μ))) ∧
    ContDiffOn ℝ (2 : WithTop ℕ∞) (fun t : ℝ ↦ testError φ (shrunkRate μ t) g) (Ico (0 : ℝ) 1) ∧
    (∀ y : Fin 2 → ℕ, Tendsto (fun t : ℝ ↦ cbInfEstimator φ g (projIcc 0 1 zero_le_one t) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (ueEstimator φ g y)))
private lemma nonvacuity_fin2_of_poly_bounds
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (g : (Fin 2 → ℕ) → EuclideanSpace ℝ (Fin 2))
    (C1 C2 C3 C4 C6 : ℝ) (hC1 : 0 ≤ C1)
    (hφ_box : ∀ x : EuclideanSpace ℝ (Fin 2), (∀ i : Fin 2, 0 ≤ x i) →
      |φ x| ≤ C1 * (1 + x 0 + x 1) ^ 2)
    (h2 : ∀ y : Fin 2 → ℕ, |φ (g y)| ≤ C2 * (1 + (y 0 : ℝ) + (y 1 : ℝ)) ^ 2)
    (h3 : ∀ y : Fin 2 → ℕ, |∑ i : Fin 2, partialDeriv φ i (g y) * (g y) i| ≤
      C3 * (1 + (y 0 : ℝ) + (y 1 : ℝ)) ^ 2)
    (h4 : ∀ (i : Fin 2) (y : Fin 2 → ℕ),
      |partialDeriv φ i (g y)| ≤ C4 * (1 + (y 0 : ℝ) + (y 1 : ℝ)) ^ 1)
    (hdiv : ∀ (a : EuclideanSpace ℝ (Fin 2)) (u : Fin 2 → ℕ) (S : ℝ),
      (∀ i : Fin 2, 0 ≤ a i) → 1 ≤ S → (∀ i : Fin 2, a i ≤ 3 * S) →
      1 + (u 0 : ℝ) + (u 1 : ℝ) ≤ S → |bregmanDivergence φ a (g u)| ≤ C6 * S ^ 2) :
    PoissonShrinkageMomentProps φ g := by
  set μ : Fin 2 → ℝ≥0 := ![2, 3]; set p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  set μp : Fin 2 → ℝ≥0 := fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i
  have hp_val : (1 - (p : ℝ)) / (p : ℝ) = 3 := by simp [p]; norm_num
  have h1 : ∀ y : Fin 2 → ℕ, |φ (natVecToEuclid y)| ≤ C1 * (1 + (y 0 : ℝ) + (y 1 : ℝ)) ^ 2 :=
    fun y ↦ by
      simpa [natVecToEuclid_apply] using hφ_box (natVecToEuclid y) fun _ ↦ Nat.cast_nonneg _
  have hgradY : ∀ i : Fin 2,
      Integrable (fun y ↦ (y i : ℝ) * partialDeriv φ i (g y)) (poissonVecMeasure μ) := fun i ↦
    integrable_of_poly_bound_fin2 (max C4 0) 2 fun y ↦ by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hy : (y i : ℝ) ≤ 1 + (y 0 : ℝ) + (y 1 : ℝ) := by linarith [fin2_coord_le_sum y i]
      have hpd := (h4 i y).trans (mul_le_mul_of_nonneg_right (le_max_left C4 0) (by positivity))
      nlinarith [Nat.cast_nonneg (α := ℝ) (y i), abs_nonneg (partialDeriv φ i (g y)),
        pow_one (1 + (y 0 : ℝ) + (y 1 : ℝ))]
  have hφW : Integrable (fun q ↦ φ (thinTestEuclid p q)) (poissonBinomJoint μ p) := by
    have h1d := integrable_of_poly_bound_fin2 (ν := fun i ↦ unitIntervalToNNReal p * μ i)
      (F := fun v : Fin 2 → ℕ ↦ φ (WithLp.toLp 2 fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (v i : ℝ)))
      (9 * C1) 2 fun v ↦ by
        simp only [hp_val]; refine (hφ_box _ fun _ ↦ by positivity).trans ?_
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith : 1 + (3 : ℝ) * (v 0 : ℝ) + (3 : ℝ) * (v 1 : ℝ) ≤
            3 * (1 + (v 0 : ℝ) + (v 1 : ℝ))) 2) hC1).trans_eq (by ring)
    simpa [Function.comp_def, thinTestEuclid_def] using
      (poisson_binomial_thinning_hasLaw_noise μ p).integrable_comp h1d
  have hS_ge : ∀ u v : Fin 2 → ℕ, (1 : ℝ) ≤ 1 + (u 0 : ℝ) + (u 1 : ℝ) + (v 0 : ℝ) + (v 1 : ℝ) :=
    fun u v ↦ by linarith [Nat.cast_nonneg (α := ℝ) (u 0), Nat.cast_nonneg (α := ℝ) (u 1),
      Nat.cast_nonneg (α := ℝ) (v 0), Nat.cast_nonneg (α := ℝ) (v 1)]
  have hDW := integrable_of_poly_bound_poissonBinomJoint μ p (F := fun q ↦ bregmanDivergence φ
      (WithLp.toLp 2 fun i ↦ ((1 - (p : ℝ)) / (p : ℝ)) * (q.2 i : ℝ)) (g q.1)) C6 2 fun u v ↦ by
    simp only [hp_val]; refine hdiv _ u _ (fun _ ↦ by positivity) (hS_ge u v) (fun i ↦ ?_)
      (by linarith [Nat.cast_nonneg (α := ℝ) (v 0), Nat.cast_nonneg (α := ℝ) (v 1)])
    fin_cases i <;> simp <;> linarith [Nat.cast_nonneg (α := ℝ) (u 0),
      Nat.cast_nonneg (α := ℝ) (u 1), Nat.cast_nonneg (α := ℝ) (v 0),
      Nat.cast_nonneg (α := ℝ) (v 1)]
  have hm_smooth : ∀ m ≤ 2, Integrable (fun q ↦
      bregmanDivergence φ (natVecToEuclid q.2) (g q.1) * (totalCount q : ℝ) ^ m)
      ((poissonVecMeasure μ).prod (poissonVecMeasure μ)) := fun m hm ↦
    integrable_of_poly_bound_prod_fin2 (max C6 0) 4 fun q ↦ by
      set S := 1 + (q.1 0 : ℝ) + (q.1 1 : ℝ) + (q.2 0 : ℝ) + (q.2 1 : ℝ)
      have htc_S : (totalCount q : ℝ) ≤ S := by
        rw [totalCount_def]; dsimp [S]; push_cast; simp only [Fin.sum_univ_two]; linarith
      have hdiv_q := hdiv (natVecToEuclid q.2) q.1 S (fun _ ↦ Nat.cast_nonneg _) (hS_ge q.1 q.2)
        (fun i ↦ by fin_cases i <;> simp only [natVecToEuclid_apply] <;> dsimp [S] <;>
          linarith [Nat.cast_nonneg (α := ℝ) (q.1 0), Nat.cast_nonneg (α := ℝ) (q.1 1),
            Nat.cast_nonneg (α := ℝ) (q.2 0), Nat.cast_nonneg (α := ℝ) (q.2 1)])
        (by dsimp [S]; linarith [Nat.cast_nonneg (α := ℝ) (q.2 0),
          Nat.cast_nonneg (α := ℝ) (q.2 1)])
      rw [abs_mul, abs_of_nonneg (a := (totalCount q : ℝ) ^ m) (by positivity)]
      exact (mul_le_mul (hdiv_q.trans (mul_le_mul_of_nonneg_right (le_max_left C6 0)
        (by positivity))) ((pow_le_pow_left₀ (Nat.cast_nonneg _) htc_S m).trans
          (pow_le_pow_right₀ (hS_ge q.1 q.2) hm))
        (by positivity) (by positivity)).trans_eq (by ring)
  have h1i := fun ν ↦ integrable_of_poly_bound_fin2 (ν := ν) C1 2 h1
  have h2i := fun ν ↦ integrable_of_poly_bound_fin2 (ν := ν) C2 2 h2
  have h3i := fun ν ↦ integrable_of_poly_bound_fin2 (ν := ν)
    (F := fun y ↦ ∑ i : Fin 2, partialDeriv φ i (g y) * (g y) i) C3 2 h3
  have h4i := fun ν i ↦ integrable_of_poly_bound_fin2 (ν := ν) C4 1 (h4 i)
  exact ⟨h1i μ, h2i μ, h3i μ, h4i μ, hgradY,
    integral_ueEstimator (h1i μ) (h2i μ) (h3i μ) (h4i μ) hgradY,
    h1i μp, hφW, h2i μp, h3i μp, h4i μp, hDW,
    integral_cbEstimator (by norm_num : 0 < 4) (by norm_num : 0 < (p : ℝ))
      (h1i μp) hφW (h2i μp) (h3i μp) (h4i μp) hDW,
    hm_smooth, testError_shrunk_contDiffOn 2 hm_smooth,
    fun y ↦ tendsto_cbInfEstimator_noiseless φ g y⟩

/-- Joint intended-domain non-vacuity witness under `sqPotential` for a non-constant shrinkage
estimator on `n = 2`, `μ = ![2, 3]`, `p = 1/4`, `B = 4`. -/
theorem nonvacuity_poisson_shrinkage_sqPotential : let φ := sqPotential (n := 2)
    let g := shrinkageEstimator
    g (fun _ ↦ 0) ≠ g (fun _ ↦ 1) ∧ PoissonShrinkageMomentProps φ g := by
  intro φ g; refine ⟨fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [g] at h0; norm_num at h0,
    nonvacuity_fin2_of_poly_bounds φ g 1 2 4 2 20 zero_le_one ?_ ?_ ?_ ?_ ?_⟩
  · intro x hx; rw [show φ = sqPotential (n := 2) from rfl, sqPotential_def,
      EuclideanSpace.norm_sq_eq, abs_of_nonneg (by positivity)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]; nlinarith [hx 0, hx 1]
  · intro y; rw [show φ = sqPotential (n := 2) from rfl, sqPotential_def,
      EuclideanSpace.norm_sq_eq, abs_of_nonneg (by positivity)]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have ⟨_, h0u⟩ := shrinkageEstimator_bounds y 0; have ⟨_, h1u⟩ := shrinkageEstimator_bounds y 1
    nlinarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)]
  · intro y; dsimp only [φ, g]
    have ⟨_, h0u⟩ := shrinkageEstimator_bounds y 0; have ⟨_, h1u⟩ := shrinkageEstimator_bounds y 1
    rw [Fin.sum_univ_two, partialDeriv_sqPotential, partialDeriv_sqPotential,
      abs_of_nonneg (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)]
  · intro i y; dsimp only [φ, g]
    rw [partialDeriv_sqPotential, abs_of_nonneg (by linarith [(shrinkageEstimator_bounds y i).1])]
    linarith [(shrinkageEstimator_bounds y i).2]
  · intro a u S ha hS1 haS huS; dsimp only [φ, g]
    rw [bregmanDivergence_sqPotential, EuclideanSpace.norm_sq_eq, abs_of_nonneg (by positivity)]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have ⟨h0l, h0u⟩ := shrinkageEstimator_bounds u 0
    have ⟨h1l, h1u⟩ := shrinkageEstimator_bounds u 1; nlinarith [ha 0, haS 0, ha 1, haS 1]

/-- Joint intended-domain non-vacuity witness under `negEntropyPotential` for the padded
non-constant shrinkage estimator `paddedEstimator shrinkageEstimator (1 / 10)` on `n = 2`,
`μ = ![2, 3]`, `p = 1/4`, `B = 4`. -/
theorem nonvacuity_poisson_shrinkage_negEntropyPotential_padded :
    let φ := negEntropyPotential (n := 2); let g := paddedEstimator shrinkageEstimator (1 / 10)
    (∀ y i, 0 < (g y) i) ∧ g (fun _ ↦ 0) ≠ g (fun _ ↦ 1) ∧ PoissonShrinkageMomentProps φ g := by
  intro φ g; have hg_pos := paddedEstimator_pos (by norm_num : (0 : ℝ) < 1 / 10)
    fun y i ↦ (shrinkageEstimator_bounds y i).1
  set L10 : ℝ := Real.log 10; have hL10_nn : 0 ≤ L10 := Real.log_nonneg (by norm_num)
  have hlog_S : ∀ (y : Fin 2 → ℕ) (i : Fin 2),
      |Real.log (g y i)| ≤ (1 + L10) * (1 + (y 0 : ℝ) + (y 1 : ℝ)) := fun y i ↦ by
    have hlog := abs_log_paddedShrinkage_le y i
    nlinarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)]
  refine ⟨hg_pos, fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp [g, paddedEstimator_apply] at h0; norm_num at h0,
    nonvacuity_fin2_of_poly_bounds φ g 52 (4 * (1 + L10)) (4 * (1 + L10)) (2 * (1 + L10))
      (4 * (17 + 3 * L10)) (by norm_num) ?_ ?_ ?_ ?_ poissonDeviance_paddedShrinkage_bound⟩
  · intro x hx; dsimp only [φ]
    rw [negEntropyPotential_def, Fin.sum_univ_two, abs_mul, abs_of_nonneg (by norm_num)]
    have ht : ∀ i : Fin 2, |x i * (Real.log (x i) - 1)| ≤ 13 * (1 + x 0 + x 1) ^ 2 := fun i ↦ by
      have h1 := abs_mul_log_le (hx i); have hxi : x i ≤ 3 * (1 + x 0 + x 1) := by
        fin_cases i <;> simp <;> linarith [hx 0, hx 1]
      have h2 := (abs_sub (x i * Real.log (x i)) (x i)).trans_eq (by rw [abs_of_nonneg (hx i)])
      rw [mul_sub, mul_one]; nlinarith [hx 0, hx 1, hx i, sq_nonneg (x i)]
    linarith [(abs_add_le _ _).trans (add_le_add (ht 0) (ht 1))]
  · intro y; dsimp only [φ]
    rw [negEntropyPotential_def, Fin.sum_univ_two, abs_mul, abs_of_nonneg (by norm_num)]
    have ht : ∀ i : Fin 2, |g y i * (Real.log (g y i) - 1)| ≤
        (1 + L10) * (1 + (y 0 : ℝ) + (y 1 : ℝ)) ^ 2 := fun i ↦ by
      have ⟨_, hgu⟩ := paddedShrinkage_bounds y i; have hlog := abs_log_paddedShrinkage_le y i
      rw [abs_mul, abs_of_nonneg (hg_pos y i).le]
      have hgu' : (g y).ofLp i ≤ 1 + (y 0 : ℝ) + (y 1 : ℝ) := by dsimp only [g]; linarith
      have h2 : |Real.log (g y i) - 1| ≤ (1 + L10) * (1 + (y 0 : ℝ) + (y 1 : ℝ)) := by
        have := abs_sub (Real.log (g y i)) 1; rw [show |(1 : ℝ)| = 1 by norm_num] at this
        nlinarith [Nat.cast_nonneg (α := ℝ) (y 0), Nat.cast_nonneg (α := ℝ) (y 1)]
      exact (mul_le_mul hgu' h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    linarith [(abs_add_le _ _).trans (add_le_add (ht 0) (ht 1))]
  · intro y; dsimp only [φ]; rw [Fin.sum_univ_two, partialDeriv_negEntropyPotential (hg_pos y) 0,
      partialDeriv_negEntropyPotential (hg_pos y) 1]
    have ht : ∀ i : Fin 2, |2 * Real.log (g y i) * g y i| ≤
        2 * (1 + L10) * (1 + (y 0 : ℝ) + (y 1 : ℝ)) ^ 2 := fun i ↦ by
      have ⟨_, hgu⟩ := paddedShrinkage_bounds y i
      have hgu' : (g y).ofLp i ≤ 1 + (y 0 : ℝ) + (y 1 : ℝ) := by dsimp only [g]; linarith
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (hg_pos y i).le, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (hlog_S y i) hgu' (hg_pos y i).le
        (by positivity)) (by norm_num)).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith [ht 0, ht 1])
  · intro i y; dsimp only [φ]
    rw [partialDeriv_negEntropyPotential (hg_pos y) i, abs_mul, abs_of_nonneg (by norm_num)]
    linarith [hlog_S y i]

end Papers.arxiv_2212_01943
