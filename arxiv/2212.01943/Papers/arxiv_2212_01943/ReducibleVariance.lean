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

public import Papers.arxiv_2212_01943.Basic
public import Papers.arxiv_2212_01943.BiasAndVariance
public import Papers.arxiv_2212_01943.CoupledBootstrap
public import Papers.arxiv_2212_01943.SmoothnessAndLimit

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Reducible Variance Bound of the Coupled Bootstrap Estimator

Section 4.3 and Appendix C.2 of `arXiv:2212.01943v1` under standard Lean axioms: noiseless diagonal
score `cbNoiselessDiagScore`, non-asymptotic intermediate bound `cbRVar_le_shrunk`, and the exact
unconditional coordinatewise `O(p / B)` bound `cbRVar_bound` on `(0, q]` under `h_score ∈ L²`,
`h_score^2 * ⟨Y, 1_n⟩ ∈ L¹`, and `∇_i φ(g(Y)) ∈ L²`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology
namespace Papers.arxiv_2212_01943

/-- Noiseless diagonal score `h_score(y) = D_φ(y, g(y)) + ⟨y, ∇ φ(g(y))⟩`. -/
def cbNoiselessDiagScore {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (y : Fin n → ℕ) : ℝ :=
  bregmanDivergence φ (natVecToEuclid y) (g y) + ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y)
/-- Definitional unfolding of `cbNoiselessDiagScore`. -/
theorem cbNoiselessDiagScore_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (y : Fin n → ℕ) :
    cbNoiselessDiagScore φ g y = bregmanDivergence φ (natVecToEuclid y) (g y) +
      ∑ i : Fin n, (y i : ℝ) * partialDeriv φ i (g y) := rfl

/-- Exact algebraic decomposition of `cbSingleScore` into `cbNoiselessDiagScore (y - ω)` minus
the scaled gradient inner product with `ω`. -/
theorem cbSingleScore_eq_diag_sub_noise {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)) (p : unitInterval)
    (q : (Fin n → ℕ) × (Fin n → ℕ)) : cbSingleScore φ g p q = cbNoiselessDiagScore φ g
    (thinTrainCount q) - ((1 - (p : ℝ)) / (p : ℝ)) * ∑ i : Fin n, (q.2 i : ℝ) * partialDeriv φ i
    (g (thinTrainCount q)) := by
  rw [cbSingleScore_def, cbNoiselessDiagScore_def, bregmanDivergence_eq_sum,
    bregmanDivergence_eq_sum, Finset.mul_sum]
  simp only [thinTestEuclid_apply, natVecToEuclid_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin n, partialDeriv φ i (g (thinTrainCount q)) *
      (((1 - (p : ℝ)) / (p : ℝ)) * (q.2 i : ℝ))) = ∑ i : Fin n, ((1 - (p : ℝ)) / (p : ℝ)) *
        ((q.2 i : ℝ) * partialDeriv φ i (g (thinTrainCount q))) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin n, partialDeriv φ i (g (thinTrainCount q)) * (thinTrainCount q i : ℝ)) =
      ∑ i : Fin n, (thinTrainCount q i : ℝ) * partialDeriv φ i (g (thinTrainCount q)) :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [h1, h2]; ring

/-- Product variance identity for two independent square-integrable real random variables:
`Var[X₁ * X₂] = Var[X₁] * Var[X₂] + Var[X₁] * E[X₂]² + Var[X₂] * E[X₁]²`. -/
theorem variance_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ : Ω → ℝ} (hind : IndepFun X₁ X₂ P) (hX₁ : MemLp X₁ 2 P)
    (hX₂ : MemLp X₂ 2 P) : variance (fun ω ↦ X₁ ω * X₂ ω) P = variance X₁ P * variance X₂ P +
      variance X₁ P * (∫ ω, X₂ ω ∂P) ^ 2 + variance X₂ P * (∫ ω, X₁ ω ∂P) ^ 2 := by
  have hind_sq := hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hsq_eq : (fun ω ↦ (X₁ ω * X₂ ω) ^ 2) = fun ω ↦ X₁ ω ^ 2 * X₂ ω ^ 2 := funext fun _ ↦ by ring
  have hprod_Lp : MemLp (fun ω ↦ X₁ ω * X₂ ω) 2 P :=
    (memLp_two_iff_integrable_sq (hX₁.aestronglyMeasurable.mul hX₂.aestronglyMeasurable)).mpr
      (hsq_eq ▸ hind_sq.integrable_mul hX₁.integrable_sq hX₂.integrable_sq)
  have hE2 : ∫ ω, (X₁ ω * X₂ ω) ^ 2 ∂P = (∫ ω, X₁ ω ^ 2 ∂P) * (∫ ω, X₂ ω ^ 2 ∂P) :=
    hsq_eq ▸ hind_sq.integral_mul_eq_mul_integral hX₁.integrable_sq.aestronglyMeasurable
      hX₂.integrable_sq.aestronglyMeasurable
  have hE1 := hind.integral_mul_eq_mul_integral hX₁.aestronglyMeasurable hX₂.aestronglyMeasurable
  rw [variance_eq_sub hprod_Lp, variance_eq_sub hX₁, variance_eq_sub hX₂]
  simp only [Pi.mul_apply, Pi.pow_apply] at hE1 ⊢; rw [hE2, hE1]; ring

private lemma integrable_and_integral_variance_binomVecLaw_le {n : ℕ} (μ : Fin n → ℝ≥0)
    (p : unitInterval) {F : (Fin n → ℕ) × (Fin n → ℕ) → ℝ}
    (hF : MemLp F 2 (poissonBinomJoint μ p)) :
    Integrable (fun y ↦ variance (fun ω ↦ F (y, ω)) (binomVecLaw y p)) (poissonVecMeasure μ) ∧
    (∫ y, variance (fun ω ↦ F (y, ω)) (binomVecLaw y p) ∂poissonVecMeasure μ) ≤
      variance F (poissonBinomJoint μ p) := by
  set c := ∫ q, F q ∂poissonBinomJoint μ p
  have hsq_int : Integrable (fun q ↦ (F q - c) ^ 2) (poissonBinomJoint μ p) :=
    (hF.sub (memLp_const c)).integrable_sq
  have houter : Integrable (fun y ↦ ∫ ω, (F (y, ω) - c) ^ 2 ∂binomVecLaw y p)
      (poissonVecMeasure μ) := by
    simpa [poissonBinomJoint_def, Kernel.prodMkLeft_apply, Kernel.const_apply] using
      hsq_int.integral_compProd
  have hpt : ∀ y, variance (fun ω ↦ F (y, ω)) (binomVecLaw y p) ≤
      ∫ ω, (F (y, ω) - c) ^ 2 ∂binomVecLaw y p := fun y ↦ by
    rw [integral_sub_const_sq_eq_sq_add_variance (memLp_binomVecLaw y p _) c]
    linarith [sq_nonneg ((∫ ω, F (y, ω) ∂binomVecLaw y p) - c)]
  have hvar_int := houter.mono' Measurable.of_discrete.aestronglyMeasurable
    (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (variance_nonneg _ _)]; exact hpt y)
  have hcomp : ∫ q, (F q - c) ^ 2 ∂poissonBinomJoint μ p =
      ∫ y, ∫ ω, (F (y, ω) - c) ^ 2 ∂binomVecLaw y p ∂poissonVecMeasure μ := by
    rw [poissonBinomJoint_def, Measure.integral_compProd hsq_int]; simp only [binomVecKernel_apply]
  refine ⟨hvar_int, (integral_mono hvar_int houter hpt).trans_eq ?_⟩
  rw [← hcomp, ← variance_eq_integral hF.aemeasurable]

/-- Pullback of `L²` membership along `thinTrainCount : (Fin n → ℕ) × (Fin n → ℕ) → Fin n → ℕ`. -/
theorem memLp_comp_thinTrainCount {n : ℕ} {μ : Fin n → ℝ≥0} {p : unitInterval}
    {f : (Fin n → ℕ) → ℝ} (hf : MemLp f 2
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i))) :
    MemLp (fun q ↦ f (thinTrainCount q)) 2 (poissonBinomJoint μ p) :=
  (memLp_map_measure_iff Measurable.of_discrete.aestronglyMeasurable
    (poisson_binomial_thinning_hasLaw_train μ p).aemeasurable).mp
    (by rwa [(poisson_binomial_thinning_hasLaw_train μ p).map_eq])

/-- `L²` membership of `cbSingleScore` implies `L²` membership of `cbEstimator`. -/
theorem memLp_cbEstimator_of_memLp_singleScore {n B : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {p : unitInterval} {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hSingle : MemLp (cbSingleScore φ g p) 2 (poissonBinomJoint μ p)) :
    MemLp (cbEstimator B φ g p) 2 (cbJointMeasure μ p) := by
  have heq : cbEstimator B φ g p = fun z ↦ (B : ℝ)⁻¹ *
      (∑ b : Fin B, fun z' ↦ cbSingleScore φ g p (z'.1, z'.2 b)) z := by
    ext z; simp [cbEstimator_eq_avg_singleScore]
  have hterm : ∀ b : Fin B, MemLp (fun z ↦ cbSingleScore φ g p (z.1, z.2 b))
      2 (cbJointMeasure μ p) := fun b ↦ by
    have hlaw : HasLaw (fun z ↦ (z.1, z.2 b)) (poissonBinomJoint μ p) (cbJointMeasure μ p) :=
      ⟨Measurable.of_discrete.aemeasurable, map_cbJointMeasure_coord μ p b⟩
    exact (memLp_map_measure_iff Measurable.of_discrete.aestronglyMeasurable
      hlaw.aemeasurable).mp (by rwa [hlaw.map_eq])
  rw [heq]; exact (memLp_finsetSum' (Finset.univ : Finset (Fin B)) fun b _ ↦ hterm b).const_mul _

private lemma cov_thin_coord_grad {n : ℕ} (ν₁ ν₂ : Fin n → ℝ≥0) (D : Fin n → (Fin n → ℕ) → ℝ)
    (hD : ∀ i, MemLp (D i) 2 (poissonVecMeasure ν₁)) (i j : Fin n) :
    cov[fun r ↦ (r.2 i : ℝ) * D i r.1, fun r ↦ (r.2 j : ℝ) * D j r.1;
      (poissonVecMeasure ν₁).prod (poissonVecMeasure ν₂)] =
    (if i = j then (ν₂ i : ℝ) * ∫ y, D i y ^ 2 ∂poissonVecMeasure ν₁ else 0) +
      (ν₂ i : ℝ) * (ν₂ j : ℝ) * cov[D i, D j; poissonVecMeasure ν₁] := by
  set P1 := poissonVecMeasure ν₁; set P2 := poissonVecMeasure ν₂
  let W : Fin n → (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun k r ↦ (r.2 k : ℝ) * D k r.1
  have hW : ∀ k, MemLp (W k) 2 (P1.prod P2) := fun k ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr (by
      rw [show (fun r ↦ W k r ^ 2) = fun r ↦ D k r.1 ^ 2 * (r.2 k : ℝ) ^ 2 by ext r; simp [W]; ring]
      exact (hD k).integrable_sq.mul_prod (memLp_coord_poissonVecMeasure _ k 2).integrable_sq)
  have hmean : ∀ k, ∫ r, W k r ∂(P1.prod P2) = (ν₂ k : ℝ) * ∫ y, D k y ∂P1 := fun k ↦ by
    rw [show W k = fun r ↦ D k r.1 * (r.2 k : ℝ) by ext r; simp [W]; ring,
      integral_prod_mul (D k) (fun ω : Fin n → ℕ ↦ (ω k : ℝ)), integral_coord_poissonVecMeasure,
      mul_comm]
  have hprod2 : ∫ ω : Fin n → ℕ, (ω i : ℝ) * (ω j : ℝ) ∂P2 =
      (if i = j then (ν₂ i : ℝ) else 0) + (ν₂ i : ℝ) * (ν₂ j : ℝ) := by
    by_cases hij : i = j
    · subst hij
      have hc : MeasurePreserving (Nat.cast ∘ Function.eval i : (Fin n → ℕ) → ℝ)
          (Measure.pi fun k ↦ poissonMeasure (ν₂ k)) Po(ℝ, ν₂ i) :=
        (⟨Measurable.of_discrete, rfl⟩ : MeasurePreserving Nat.cast _ _).comp
          (measurePreserving_eval (fun k : Fin n ↦ poissonMeasure (ν₂ k)) i)
      have hcomp : ∫ x : Fin n → ℕ, ((Nat.cast ∘ Function.eval i) x) ^ 2
          ∂(Measure.pi fun k ↦ poissonMeasure (ν₂ k)) = ∫ y : ℝ, y ^ 2 ∂Po(ℝ, ν₂ i) := by
        rw [← hc.map_eq,
          integral_map hc.measurable.aemeasurable (continuous_pow 2).aestronglyMeasurable]
      dsimp only [Function.comp_def, Function.eval] at hcomp
      simp only [P2, poissonVecMeasure_def, reduceIte] at hcomp ⊢; simp_rw [← pow_two]
      rw [hcomp, TauCeti.Probability.integral_sq_map_cast_poissonMeasure]; ring
    · have hind : (fun ω ↦ (ω i : ℝ)) ⟂ᵢ[P2] (fun ω ↦ (ω j : ℝ)) :=
        ((iIndepFun_pi (μ := fun k ↦ poissonMeasure (ν₂ k)) fun _ ↦ aemeasurable_id).indepFun
          hij).comp Measurable.of_discrete Measurable.of_discrete
      have hmul := hind.integral_mul_eq_mul_integral Measurable.of_discrete.aestronglyMeasurable
        Measurable.of_discrete.aestronglyMeasurable
      simp only [Pi.mul_apply] at hmul; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, hmul,
        integral_coord_poissonVecMeasure, integral_coord_poissonVecMeasure, zero_add]
  rw [covariance_eq_sub (hW i) (hW j), hmean i, hmean j]
  change (∫ r, (W i * W j) r ∂(P1.prod P2)) - _ = _
  rw [show (W i * W j) = fun r ↦ (D i r.1 * D j r.1) * ((r.2 i : ℝ) * (r.2 j : ℝ)) by
      ext r; simp [W]; ring,
    integral_prod_mul (fun y ↦ D i y * D j y) (fun ω : Fin n → ℕ ↦ (ω i : ℝ) * (ω j : ℝ)),
    hprod2, covariance_eq_sub (hD i) (hD j)]; simp only [Pi.mul_apply]
  split_ifs with hij
  · subst hij; simp_rw [← pow_two]; ring
  · ring

private lemma variance_sub_le_cs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    variance (fun ω ↦ A ω - B ω) P ≤
      variance A P + variance B P + 2 * √(variance A P * variance B P) := by
  have hsub := variance_fun_sub hA hB; have hcs := abs_covariance_le_sqrt_variance_mul hA hB
  rw [Real.sqrt_mul (variance_nonneg A P)]; linarith [neg_abs_le (cov[A, B; P])]

private lemma cbRVar_le_shrunk_cs {n B : ℕ} (hB : 0 < B) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {p : unitInterval} (hp : 0 < (p : ℝ))
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hScore : MemLp (cbNoiselessDiagScore φ g) 2
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hGrad : ∀ i : Fin n, MemLp (fun y ↦ partialDeriv φ i (g y)) 2
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i))) :
    let Pp := poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)
    let U0 := variance (cbNoiselessDiagScore φ g) Pp
    let V0 := (p : ℝ)⁻¹ * ∑ i : Fin n, (μ i : ℝ) * ∫ y, (partialDeriv φ i (g y)) ^ 2 ∂Pp +
      variance (fun y ↦ ∑ i : Fin n, (μ i : ℝ) * partialDeriv φ i (g y)) Pp
    cbRVar B φ μ p g ≤ (B : ℝ)⁻¹ * (U0 + V0 + 2 * √(U0 * V0)) := by
  intro Pp U0 V0
  let ν₁ : Fin n → ℝ≥0 := fun j ↦ unitIntervalToNNReal (unitInterval.symm p) * μ j
  let ν₂ : Fin n → ℝ≥0 := fun j ↦ unitIntervalToNNReal p * μ j
  set Qp := poissonVecMeasure ν₂
  let D : Fin n → (Fin n → ℕ) → ℝ := fun i y ↦ partialDeriv φ i (g y)
  have hpair : HasLaw (fun q ↦ (thinTrainCount q, q.2)) (Pp.prod Qp) (poissonBinomJoint μ p) :=
    ⟨Measurable.of_discrete.aemeasurable, poisson_binomial_thinning_map_eq μ p⟩
  have hW_Lp : ∀ i : Fin n, MemLp (fun r ↦ (r.2 i : ℝ) * D i r.1) 2 (Pp.prod Qp) := fun i ↦
    (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr (by
      rw [show (fun r : (Fin n → ℕ) × (Fin n → ℕ) ↦ ((r.2 i : ℝ) * D i r.1) ^ 2) =
        fun r ↦ D i r.1 ^ 2 * (r.2 i : ℝ) ^ 2 by ext r; ring]
      exact (hGrad i).integrable_sq.mul_prod (memLp_coord_poissonVecMeasure _ i 2).integrable_sq)
  have hsum_Lp : MemLp (fun q ↦ ∑ i : Fin n, (q.2 i : ℝ) * D i (thinTrainCount q)) 2
      (poissonBinomJoint μ p) := by
    have hti : ∀ i : Fin n, MemLp (fun q ↦ (q.2 i : ℝ) * D i (thinTrainCount q)) 2
        (poissonBinomJoint μ p) := fun i ↦
      (memLp_map_measure_iff (g := fun r : (Fin n → ℕ) × (Fin n → ℕ) ↦ (r.2 i : ℝ) * D i r.1)
        Measurable.of_discrete.aestronglyMeasurable hpair.aemeasurable).mp
        (by rw [hpair.map_eq]; exact hW_Lp i)
    simpa [Finset.sum_fn] using memLp_finsetSum' (Finset.univ : Finset (Fin n)) fun i _ ↦ hti i
  let U : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun q ↦ cbNoiselessDiagScore φ g (thinTrainCount q)
  let V : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun q ↦ ((1 - (p : ℝ)) / (p : ℝ)) *
      ∑ i : Fin n, (q.2 i : ℝ) * D i (thinTrainCount q)
  have hU_Lp : MemLp U 2 (poissonBinomJoint μ p) := memLp_comp_thinTrainCount hScore
  have hV_Lp : MemLp V 2 (poissonBinomJoint μ p) := hsum_Lp.const_mul _
  have hSingle_eq : cbSingleScore φ g p = fun q ↦ U q - V q :=
    funext (cbSingleScore_eq_diag_sub_noise φ g p)
  have hSingle : MemLp (cbSingleScore φ g p) 2 (poissonBinomJoint μ p) :=
    hSingle_eq.symm ▸ hU_Lp.sub hV_Lp
  have hU_var : variance U (poissonBinomJoint μ p) = U0 :=
    ((poisson_binomial_thinning_hasLaw_train μ p).measurePreserving
      Measurable.of_discrete).variance_fun_comp Measurable.of_discrete.aemeasurable
  have hnoise_var : variance (fun q ↦ ∑ i : Fin n, (q.2 i : ℝ) * D i (thinTrainCount q))
      (poissonBinomJoint μ p) = (p : ℝ) * ∑ i : Fin n, (μ i : ℝ) * ∫ y, D i y ^ 2 ∂Pp +
        (p : ℝ) ^ 2 * variance (fun y ↦ ∑ i : Fin n, (μ i : ℝ) * D i y) Pp := by
    have hvc : variance (fun q ↦ ∑ i : Fin n, (q.2 i : ℝ) * D i (thinTrainCount q))
        (poissonBinomJoint μ p) = variance (fun r : (Fin n → ℕ) × (Fin n → ℕ) ↦
          ∑ i : Fin n, (r.2 i : ℝ) * D i r.1) (Pp.prod Qp) :=
      (hpair.measurePreserving Measurable.of_discrete).variance_fun_comp
        (f := fun r : (Fin n → ℕ) × (Fin n → ℕ) ↦ ∑ i : Fin n, (r.2 i : ℝ) * D i r.1)
        Measurable.of_discrete.aemeasurable
    rw [hvc, variance_fun_sum hW_Lp, variance_fun_sum fun i ↦ (hGrad i).const_mul (μ i : ℝ)]
    have hcov_sum : (∑ i : Fin n, ∑ j : Fin n, cov[fun r ↦ (r.2 i : ℝ) * D i r.1,
        fun r ↦ (r.2 j : ℝ) * D j r.1; Pp.prod Qp]) =
        (∑ i : Fin n, (ν₂ i : ℝ) * ∫ y, D i y ^ 2 ∂Pp) +
          ∑ i : Fin n, ∑ j : Fin n, (ν₂ i : ℝ) * (ν₂ j : ℝ) * cov[D i, D j; Pp] := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun j _ ↦ cov_thin_coord_grad ν₁ ν₂ D hGrad i j,
        Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i]; simp; rfl
    have hs1 : (∑ i : Fin n, (ν₂ i : ℝ) * ∫ y, D i y ^ 2 ∂Pp) =
        (p : ℝ) * ∑ i : Fin n, (μ i : ℝ) * ∫ y, D i y ^ 2 ∂Pp := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [ν₂, mul_assoc]
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, (ν₂ i : ℝ) * (ν₂ j : ℝ) * cov[D i, D j; Pp]) =
        (p : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          cov[fun y ↦ (μ i : ℝ) * D i y, fun y ↦ (μ j : ℝ) * D j y; Pp] := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [covariance_const_mul_left, covariance_const_mul_right]; simp [ν₂]; ring
    rw [hcov_sum, hs1, hs2]
  have hp1_sq : (1 - (p : ℝ)) ^ 2 ≤ 1 := by
    have := unitInterval.one_sub_nonneg p; have := sub_le_self 1 (unitInterval.nonneg p); nlinarith
  have hsum_nn : 0 ≤ ∑ i : Fin n, (μ i : ℝ) * ∫ y, D i y ^ 2 ∂Pp :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (μ i).coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  have hc1 : ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 * (p : ℝ) ≤ (p : ℝ)⁻¹ := by
    rw [show ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 * (p : ℝ) = (1 - (p : ℝ)) ^ 2 * (p : ℝ)⁻¹ by
      field_simp [hp.ne']]; exact mul_le_of_le_one_left (inv_nonneg.mpr hp.le) hp1_sq
  have hc2 : ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 * (p : ℝ) ^ 2 ≤ 1 := by
    rw [show ((1 - (p : ℝ)) / (p : ℝ)) ^ 2 * (p : ℝ) ^ 2 = (1 - (p : ℝ)) ^ 2 by field_simp [hp.ne']]
    exact hp1_sq
  have hV_bound : variance V (poissonBinomJoint μ p) ≤ V0 := by
    dsimp only [V, V0]; rw [variance_const_mul, hnoise_var, mul_add, ← mul_assoc, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right hc1 hsum_nn)
      (mul_le_of_le_one_left (variance_nonneg _ _) hc2)
  rw [cbRVar_eq_inv_mul_integral_variance hB (memLp_cbEstimator_of_memLp_singleScore hSingle)]
  have h1 : (∫ y, variance (fun ω ↦ cbSingleScore φ g p (y, ω)) (binomVecLaw y p)
      ∂poissonVecMeasure μ) ≤ variance (fun q ↦ U q - V q) (poissonBinomJoint μ p) := by
    simpa only [hSingle_eq] using (integrable_and_integral_variance_binomVecLaw_le μ p hSingle).2
  have h2 : (∫ y, variance (fun ω ↦ cbSingleScore φ g p (y, ω)) (binomVecLaw y p)
      ∂poissonVecMeasure μ) ≤ U0 + V0 + 2 * √(U0 * V0) :=
    (h1.trans (variance_sub_le_cs hU_Lp hV_Lp)).trans (by
      rw [hU_var]; have hvarU : 0 ≤ U0 := variance_nonneg _ _; gcongr)
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (Nat.cast_nonneg B))

/-- Non-asymptotic conditional-variance factorization valid for all `0 < B` and `0 < (p : ℝ)`:
`RVar(CB_p(g)) ≤ (2 / B) * Var[h_score; P_p] + (2 / (Bp)) * ∑ μ_i E[(∇_i φ(g(Y_p)))²]`
`+ (2 / B) * Var[∑ μ_i ∇_i φ(g(Y_p))]`. -/
theorem cbRVar_le_shrunk {n B : ℕ} (hB : 0 < B) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {μ : Fin n → ℝ≥0} {p : unitInterval} (hp : 0 < (p : ℝ))
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)}
    (hScore : MemLp (cbNoiselessDiagScore φ g) 2
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)))
    (hGrad : ∀ i : Fin n, MemLp (fun y ↦ partialDeriv φ i (g y)) 2
      (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i))) :
    cbRVar B φ μ p g ≤ (2 / (B : ℝ)) * variance (cbNoiselessDiagScore φ g)
        (poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)) +
      (2 / ((B : ℝ) * (p : ℝ))) * ∑ i : Fin n, (μ i : ℝ) * ∫ y, (partialDeriv φ i (g y)) ^ 2
        ∂poissonVecMeasure (fun j ↦ unitIntervalToNNReal (unitInterval.symm p) * μ j) +
      (2 / (B : ℝ)) * variance (fun y ↦ ∑ i : Fin n, (μ i : ℝ) * partialDeriv φ i (g y))
        (poissonVecMeasure (fun j ↦ unitIntervalToNNReal (unitInterval.symm p) * μ j)) := by
  have hcs := cbRVar_le_shrunk_cs hB hp hScore hGrad
  set Pp := poissonVecMeasure (fun i ↦ unitIntervalToNNReal (unitInterval.symm p) * μ i)
  set U0 := variance (cbNoiselessDiagScore φ g) Pp
  set V0 := (p : ℝ)⁻¹ * ∑ i : Fin n, (μ i : ℝ) * ∫ y, (partialDeriv φ i (g y)) ^ 2 ∂Pp +
    variance (fun y ↦ ∑ i : Fin n, (μ i : ℝ) * partialDeriv φ i (g y)) Pp
  have hU0 : 0 ≤ U0 := variance_nonneg _ _
  have hV0 : 0 ≤ V0 := add_nonneg (mul_nonneg (inv_nonneg.mpr hp.le)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (μ i).coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)))
    (variance_nonneg _ _)
  have h2ab : 2 * √(U0 * V0) ≤ U0 + V0 := by
    rw [Real.sqrt_mul hU0]; nlinarith [Real.sq_sqrt hU0, Real.sq_sqrt hV0, sq_nonneg (√U0 - √V0)]
  have hmul := mul_le_mul_of_nonneg_left (by linarith [h2ab] : U0 + V0 + 2 * √(U0 * V0) ≤
    2 * U0 + 2 * V0) (inv_nonneg.mpr (Nat.cast_nonneg B))
  refine (hcs.trans hmul).trans_eq ?_
  dsimp only [U0, V0]; field_simp [Nat.cast_ne_zero.mpr hB.ne', hp.ne']; ring

private lemma poissonVecMeasure_real_singleton_shrunk {n : ℕ} (μ : Fin n → ℝ≥0) {t : ℝ}
    (ht : t ≤ 1) (y : Fin n → ℕ) :
    (poissonVecMeasure (shrunkRate μ t)).real {y} =
      Real.exp (t * muSum μ) * (1 - t) ^ (∑ i : Fin n, y i) * (poissonVecMeasure μ).real {y} := by
  rw [poissonVecMeasure_real_singleton, poissonVecMeasure_real_singleton]
  have hcoord : ∀ i : Fin n, (poissonMeasure (shrunkRate μ t i)).real {y i} =
      Real.exp (t * (μ i : ℝ)) * (1 - t) ^ (y i) * (poissonMeasure (μ i)).real {y i} := fun i ↦ by
    rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, coe_shrunkRate_of_le_one μ ht,
      mul_pow]
    have hexp : Real.exp (-((1 - t) * (μ i : ℝ))) =
        Real.exp (t * (μ i : ℝ)) * Real.exp (-(μ i : ℝ)) := by rw [← Real.exp_add]; ring_nf
    rw [hexp]; ring
  simp_rw [hcoord, Finset.prod_mul_distrib]
  rw [← Real.exp_sum, ← Finset.mul_sum, ← muSum_def, Finset.prod_pow_eq_pow_sum]

private lemma integral_eq_zero_shrunk_iff {n : ℕ} (μ : Fin n → ℝ≥0)
    {f : (Fin n → ℕ) → ℝ} (hf_nn : 0 ≤ f) (hf_int : Integrable f (poissonVecMeasure μ))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∫ y, f y ∂poissonVecMeasure (shrunkRate μ t) = 0 ↔ ∫ y, f y ∂poissonVecMeasure μ = 0 := by
  set P := poissonVecMeasure μ; set Pt := poissonVecMeasure (shrunkRate μ t)
  have hf_int_t : Integrable f Pt := by
    simpa using (integrable_shrunk_of_integrable (hf_int.comp_fst P)
      ⟨ht.1, ht.2.le⟩).integral_prod_left
  have hnull : Pt {y : Fin n → ℕ | f y ≠ 0} = 0 ↔ P {y : Fin n → ℕ | f y ≠ 0} = 0 := by
    have hunion : {y : Fin n → ℕ | f y ≠ 0} =
        ⋃ y ∈ {y : Fin n → ℕ | f y ≠ 0}, ({y} : Set (Fin n → ℕ)) :=
      (Set.biUnion_of_singleton _).symm
    rw [hunion, measure_biUnion_null_iff (Set.to_countable _),
      measure_biUnion_null_iff (Set.to_countable _)]
    refine forall₂_congr fun y _ ↦ ?_
    have hsing : ∀ (Q : Measure (Fin n → ℕ)) [IsFiniteMeasure Q], Q {y} = 0 ↔ Q.real {y} = 0 :=
      fun Q _ ↦ by rw [measureReal_def, ENNReal.toReal_eq_zero_iff,
        or_iff_left (measure_ne_top Q {y})]
    rw [hsing Pt, hsing P, poissonVecMeasure_real_singleton_shrunk μ ht.2.le y]
    have hc_pos : 0 < Real.exp (t * muSum μ) * (1 - t) ^ (∑ i : Fin n, y i) :=
      mul_pos (Real.exp_pos _) (pow_pos (sub_pos.mpr ht.2) _)
    exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hc_pos.ne',
      fun h ↦ by change _ * P.real {y} = 0; rw [h, mul_zero]⟩
  rw [integral_eq_zero_iff_of_nonneg hf_nn hf_int_t,
    integral_eq_zero_iff_of_nonneg hf_nn hf_int, EventuallyEq, EventuallyEq, ae_iff, ae_iff]
  simpa only [Pi.zero_apply] using hnull

/-- Expresses `variance h (poissonVecMeasure (shrunkRate μ s))` as product-measure moments of the
first coordinate `r ↦ h r.1`. -/
theorem variance_shrunk_eq_moments {n : ℕ} (μ : Fin n → ℝ≥0) {h : (Fin n → ℕ) → ℝ}
    (hScore : MemLp h 2 (poissonVecMeasure μ)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ r : (Fin n → ℕ) × (Fin n → ℕ), (h r.1) ^ 2
        ∂((poissonVecMeasure (shrunkRate μ s)).prod (poissonVecMeasure (shrunkRate μ s)))) -
      (∫ r : (Fin n → ℕ) × (Fin n → ℕ), h r.1
        ∂((poissonVecMeasure (shrunkRate μ s)).prod (poissonVecMeasure (shrunkRate μ s)))) ^ 2 =
      variance h (poissonVecMeasure (shrunkRate μ s)) := by
  rw [variance_eq_sub (memLp_shrunk_poissonVecMeasure hScore hs),
    integral_fun_fst (fun y ↦ (h y) ^ 2), integral_fun_fst (fun y ↦ h y)]
  simp only [probReal_univ, one_smul, Pi.pow_apply]

/-- **Reducible variance bound** (`prop:cb_rvar`, `eq:cb_rvar_bd`): for `q ∈ (0, 1)`, under
second-moment integrability of `h_score`, `h_score^2 * ⟨Y, 1_n⟩ ∈ L¹`, and `∇_i φ(g(Y)) ∈ L²`,
there exists `C ≥ 0` giving the exact coordinatewise `O(p / B)` bound for all `B > 0` and
`0 < p ≤ q`. -/
theorem cbRVar_bound {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Fin n → ℝ≥0}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n)} {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hScore : MemLp (cbNoiselessDiagScore φ g) 2 (poissonVecMeasure μ))
    (hScoreCount : Integrable (fun y ↦ (cbNoiselessDiagScore φ g y) ^ 2 * ∑ i : Fin n, (y i : ℝ))
      (poissonVecMeasure μ))
    (hGrad : ∀ i : Fin n, MemLp (fun y ↦ partialDeriv φ i (g y)) 2 (poissonVecMeasure μ)) :
    ∃ C ≥ (0 : ℝ), ∀ (B : ℕ) (p : unitInterval), 0 < B → 0 < (p : ℝ) → (p : ℝ) ≤ q →
      cbRVar B φ μ p g ≤ (2 / (B : ℝ)) * variance (cbNoiselessDiagScore φ g) (poissonVecMeasure μ) +
        (2 / ((B : ℝ) * (p : ℝ))) * ∑ i : Fin n, (μ i : ℝ) * ∫ y, (partialDeriv φ i (g y)) ^ 2
          ∂poissonVecMeasure (fun j ↦ unitIntervalToNNReal (unitInterval.symm p) * μ j) +
        (2 / (B : ℝ)) * ∑ i : Fin n, (μ i : ℝ) ^ 2 * variance (fun y ↦ partialDeriv φ i (g y))
          (poissonVecMeasure (fun j ↦ unitIntervalToNNReal (unitInterval.symm p) * μ j)) +
        C * ((p : ℝ) / (B : ℝ)) := by
  set P := poissonVecMeasure μ; set P2 := P.prod P; let h := cbNoiselessDiagScore φ g
  let D : Fin n → (Fin n → ℕ) → ℝ := fun i y ↦ partialDeriv φ i (g y)
  let Pt : ℝ → Measure (Fin n → ℕ) := fun t ↦ poissonVecMeasure (shrunkRate μ t)
  have hsum_Lp := memLp_sum_coord_poissonVecMeasure μ
  have hF1_1 : Integrable (fun r ↦ h r.1 * (totalCount r : ℝ)) P2 := by
    rw [show (fun r ↦ h r.1 * (totalCount r : ℝ)) =
        fun r ↦ (h r.1 * ∑ i : Fin n, (r.1 i : ℝ)) + (h r.1 * ∑ i : Fin n, (r.2 i : ℝ)) by
      ext r; simp only [totalCount_def, Nat.cast_add, Nat.cast_sum]; ring]
    exact ((hScore.integrable_mul hsum_Lp).comp_fst P).add
      ((hScore.integrable one_le_two).mul_prod (hsum_Lp.integrable one_le_two))
  have hF2_1 : Integrable (fun r ↦ (h r.1) ^ 2 * (totalCount r : ℝ)) P2 := by
    rw [show (fun r ↦ (h r.1) ^ 2 * (totalCount r : ℝ)) = fun r ↦
        ((h r.1) ^ 2 * ∑ i : Fin n, (r.1 i : ℝ)) + ((h r.1) ^ 2 * ∑ i : Fin n, (r.2 i : ℝ)) by
      ext r; simp only [totalCount_def, Nat.cast_add, Nat.cast_sum]; ring]
    exact (hScoreCount.comp_fst P).add
      (hScore.integrable_sq.mul_prod (hsum_Lp.integrable one_le_two))
  let v : ℝ → ℝ := fun t ↦ variance h (Pt t)
  have hv_cd : ContDiffOn ℝ 1 v (Ico (0 : ℝ) 1) := by
    have hm1 : ContDiffOn ℝ ((0 : ℕ) + 1 : ℕ) (fun t ↦ ∫ r, h r.1 ∂((Pt t).prod (Pt t)))
        (Ico (0 : ℝ) 1) := contDiffOn_testError_shrunk_Ico 1 fun m hm ↦ by
      rcases Nat.le_succ_iff.mp hm with hm0 | rfl
      · obtain rfl := Nat.le_zero.mp hm0
        simpa only [pow_zero, mul_one] using (hScore.integrable one_le_two).comp_fst P
      · simpa only [pow_one] using hF1_1
    have hm2 : ContDiffOn ℝ ((0 : ℕ) + 1 : ℕ) (fun t ↦ ∫ r, (h r.1) ^ 2 ∂((Pt t).prod (Pt t)))
        (Ico (0 : ℝ) 1) := contDiffOn_testError_shrunk_Ico 1 fun m hm ↦ by
      rcases Nat.le_succ_iff.mp hm with hm0 | rfl
      · obtain rfl := Nat.le_zero.mp hm0
        simpa only [pow_zero, mul_one] using hScore.integrable_sq.comp_fst P
      · simpa only [pow_one] using hF2_1
    exact (hm2.sub (hm1.pow 2)).congr fun s hs ↦
      (variance_shrunk_eq_moments μ hScore ⟨hs.1, hs.2.le⟩).symm
  have h1 := (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ∞)) (uniqueDiffOn_Ico (0 : ℝ) 1)).mp
    (by simpa using hv_cd)
  have hderiv_cont : ContinuousOn (derivWithin v (Ico (0 : ℝ) 1)) (Ico (0 : ℝ) 1) :=
    (contDiffOn_zero (𝕜 := ℝ)).mp (by simpa using h1.2.2)
  have hsub : Icc (0 : ℝ) q ⊆ Ico (0 : ℝ) 1 := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hq.2⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hderiv_cont.mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hq.1.le⟩)
  let S : ℝ → ℝ := fun t ↦ ∑ i : Fin n, (μ i : ℝ) * ∫ y, (D i y) ^ 2 ∂(Pt t)
  let G : (Fin n → ℕ) → ℝ := fun y ↦ ∑ i : Fin n, (μ i : ℝ) * D i y
  let W : ℝ → ℝ := fun t ↦ variance G (Pt t)
  have hS_nn : ∀ t, 0 ≤ S t := fun t ↦
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (μ i).coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  have hG_Lp : MemLp G 2 P := by
    simpa [G, Finset.sum_fn] using memLp_finsetSum' (Finset.univ : Finset (Fin n))
      fun i _ ↦ (hGrad i).const_mul (μ i : ℝ)
  have hmvt_of : ∀ p : unitInterval, (p : ℝ) ≤ q → v (p : ℝ) ≤ v 0 + M * (p : ℝ) := fun p hpq ↦ by
    have hmvt := (convex_Icc (0 : ℝ) q).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ ((h1.1 s (hsub hs)).hasDerivWithinAt).mono hsub) hM ⟨le_rfl, hq.1.le⟩
      ⟨unitInterval.nonneg p, hpq⟩
    simp only [Real.norm_eq_abs, sub_zero, abs_of_nonneg (unitInterval.nonneg p)] at hmvt
    linarith [(abs_le.mp hmvt).2]
  by_cases hS0 : S 0 = 0
  · refine ⟨M, hM0, fun B p hB hp hpq ↦ ?_⟩
    have hp_Ico : (p : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨hp.le, hpq.trans_lt hq.2⟩
    have hp_Icc : (p : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨hp.le, unitInterval.le_one p⟩
    have hScore_p : MemLp h 2 (Pt (p : ℝ)) := memLp_shrunk_poissonVecMeasure hScore hp_Icc
    have hGrad_p : ∀ i : Fin n, MemLp (D i) 2 (Pt (p : ℝ)) :=
      fun i ↦ memLp_shrunk_poissonVecMeasure (hGrad i) hp_Icc
    have hterm0 : ∀ i : Fin n, (μ i : ℝ) * ∫ y, (D i y) ^ 2 ∂(Pt (p : ℝ)) = 0 ∧
        (μ i : ℝ) ^ 2 * ∫ y, (D i y) ^ 2 ∂(Pt (p : ℝ)) = 0 := fun i ↦ by
      have h0i : (μ i : ℝ) * ∫ y, (D i y) ^ 2 ∂P = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (μ j).coe_nonneg
          (integral_nonneg fun _ ↦ sq_nonneg _)).mp (by simpa [S, Pt, P] using hS0)
          i (Finset.mem_univ i)
      rcases mul_eq_zero.mp h0i with hμ | hI
      · simp [hμ]
      · have hIp : ∫ y, (D i y) ^ 2 ∂(Pt (p : ℝ)) = 0 :=
          (integral_eq_zero_shrunk_iff μ (fun _ ↦ sq_nonneg _)
            (hGrad i).integrable_sq hp_Ico).mpr hI
        simp [hIp]
    have hSp0 : S (p : ℝ) = 0 := Finset.sum_eq_zero fun i _ ↦ (hterm0 i).1
    have hWp0 : W (p : ℝ) = 0 := by
      have hG_p : MemLp G 2 (Pt (p : ℝ)) := memLp_shrunk_poissonVecMeasure hG_Lp hp_Icc
      have hint_i : ∀ i : Fin n, Integrable (fun y ↦ ((μ i : ℝ) * D i y) ^ 2) (Pt (p : ℝ)) :=
        fun i ↦ ((hGrad_p i).const_mul (μ i : ℝ)).integrable_sq
      have hmono := integral_mono hG_p.integrable_sq
        ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul (n : ℝ)) fun y ↦ by
          simpa [G] using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
            (f := fun i ↦ (μ i : ℝ) * D i y))
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i] at hmono
      have hsum0 : ∑ i : Fin n, ∫ y, ((μ i : ℝ) * D i y) ^ 2 ∂(Pt (p : ℝ)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rw [show (fun y ↦ ((μ i : ℝ) * D i y) ^ 2) = fun y ↦ (μ i : ℝ) ^ 2 * (D i y) ^ 2 by
            ext y; ring, integral_const_mul]; exact (hterm0 i).2
      rw [hsum0, mul_zero] at hmono
      exact le_antisymm ((variance_le_expectation_sq hG_p.aestronglyMeasurable).trans hmono)
        (variance_nonneg _ _)
    have hcs := cbRVar_le_shrunk_cs hB hp
      (by rw [← shrunkRate_coe_unitInterval]; exact hScore_p)
      (fun i ↦ by rw [← shrunkRate_coe_unitInterval]; exact hGrad_p i)
    simp_rw [← shrunkRate_coe_unitInterval] at hcs ⊢
    change cbRVar B φ μ p g ≤ (B : ℝ)⁻¹ * (v (p : ℝ) + ((p : ℝ)⁻¹ * S (p : ℝ) + W (p : ℝ)) +
      2 * √(v (p : ℝ) * ((p : ℝ)⁻¹ * S (p : ℝ) + W (p : ℝ)))) at hcs
    rw [hSp0, hWp0, mul_zero, add_zero, add_zero, mul_zero, Real.sqrt_zero, mul_zero,
      add_zero] at hcs
    have hB_nn : 0 ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg B)
    have hmv : cbRVar B φ μ p g ≤ (B : ℝ)⁻¹ * v 0 + (B : ℝ)⁻¹ * (M * (p : ℝ)) := by
      simpa only [mul_add] using hcs.trans (mul_le_mul_of_nonneg_left (hmvt_of p hpq) hB_nn)
    have hv0 : 0 ≤ v 0 := variance_nonneg _ _
    have hB_inv : 0 ≤ (B : ℝ)⁻¹ * v 0 := mul_nonneg hB_nn hv0
    have hadd : (B : ℝ)⁻¹ * v 0 + (B : ℝ)⁻¹ * (M * (p : ℝ)) ≤
        (2 / (B : ℝ)) * v 0 + M * ((p : ℝ) / (B : ℝ)) := by
      rw [show (B : ℝ)⁻¹ * (M * (p : ℝ)) = M * ((p : ℝ) / (B : ℝ)) by ring,
        show (2 / (B : ℝ)) * v 0 = 2 * ((B : ℝ)⁻¹ * v 0) by ring]; linarith
    have hv_zero : v 0 = variance (cbNoiselessDiagScore φ g) P := by
      dsimp only [v, Pt, P, h]; rw [shrunkRate_zero]
    rw [← hv_zero]
    have hS_term_nn : 0 ≤ (2 / ((B : ℝ) * (p : ℝ))) *
        ∑ i : Fin n, (μ i : ℝ) * ∫ y, (D i y) ^ 2 ∂(Pt (p : ℝ)) :=
      mul_nonneg (by positivity) (hS_nn _)
    have hV_term_nn : 0 ≤ (2 / (B : ℝ)) * ∑ i : Fin n, (μ i : ℝ) ^ 2 *
        variance (D i) (Pt (p : ℝ)) :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (variance_nonneg _ _))
    have hrhs : (2 / (B : ℝ)) * v 0 + M * ((p : ℝ) / (B : ℝ)) ≤ (2 / (B : ℝ)) * v 0 +
        (2 / ((B : ℝ) * (p : ℝ))) * ∑ i : Fin n, (μ i : ℝ) * ∫ y, (D i y) ^ 2 ∂(Pt (p : ℝ)) +
        (2 / (B : ℝ)) * ∑ i : Fin n, (μ i : ℝ) ^ 2 * variance (D i) (Pt (p : ℝ)) +
        M * ((p : ℝ) / (B : ℝ)) := by linarith
    exact (hmv.trans hadd).trans hrhs
  · have hS_pos : 0 < S 0 := (hS_nn 0).lt_of_ne' hS0
    have hS_pos_on : ∀ t ∈ Ico (0 : ℝ) 1, 0 < S t := fun t ht ↦ by
      have hex : ¬ ∀ i : Fin n, (μ i : ℝ) * ∫ y, (D i y) ^ 2 ∂P ≤ 0 := fun hall ↦
        hS_pos.not_ge (Finset.sum_nonpos fun i _ ↦ by simpa [Pt, P] using hall i)
      push Not at hex; obtain ⟨i₀, hi₀⟩ := hex
      have hμ_pos : 0 < (μ i₀ : ℝ) := lt_of_le_of_ne (μ i₀).coe_nonneg
        fun h0 ↦ by simp [← h0] at hi₀
      have hI_pos : 0 < ∫ y, (D i₀ y) ^ 2 ∂P := pos_of_mul_pos_right hi₀ (μ i₀).coe_nonneg
      have hIt_pos : 0 < ∫ y, (D i₀ y) ^ 2 ∂(Pt t) :=
        (integral_nonneg fun _ ↦ sq_nonneg _).lt_of_ne' (mt (integral_eq_zero_shrunk_iff μ
          (fun _ ↦ sq_nonneg _) (hGrad i₀).integrable_sq ht).mp hI_pos.ne')
      exact lt_of_lt_of_le (mul_pos hμ_pos hIt_pos) (Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (μ i).coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.mem_univ i₀))
    have hcont_vec : ∀ {f : (Fin n → ℕ) → ℝ}, Integrable f P →
        ContinuousOn (fun t : ℝ ↦ ∫ y, f y ∂(Pt t)) (Ico (0 : ℝ) 1) := fun {f} hf ↦
      (continuousOn_expect_shrunk (hf.comp_fst P)).congr fun t _ ↦ by
        dsimp only; rw [integral_fun_fst, probReal_univ, one_smul]
    have hS_cont : ContinuousOn S (Ico (0 : ℝ) 1) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_const.mul (hcont_vec (hGrad i).integrable_sq)
    have hW_cont : ContinuousOn W (Ico (0 : ℝ) 1) := ((hcont_vec hG_Lp.integrable_sq).sub
      ((hcont_vec (hG_Lp.integrable one_le_two)).pow 2)).congr fun t ht ↦ by
        dsimp only [W, Pt]; simpa [Pi.pow_apply] using
          variance_eq_sub (memLp_shrunk_poissonVecMeasure hG_Lp ⟨ht.1, ht.2.le⟩)
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) q := ⟨le_rfl, hq.1.le⟩
    obtain ⟨U_max, hU_max⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hv_cd.continuousOn.mono hsub)
    obtain ⟨S_max, hS_max⟩ := isCompact_Icc.exists_bound_of_continuousOn (hS_cont.mono hsub)
    obtain ⟨W_max, hW_max⟩ := isCompact_Icc.exists_bound_of_continuousOn (hW_cont.mono hsub)
    obtain ⟨t_min, ht_min, hS_min_on⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩
      (hS_cont.mono hsub)
    set S_min := S t_min
    have hS_min_pos : 0 < S_min := hS_pos_on t_min (hsub ht_min)
    have hU_nn : 0 ≤ U_max := (norm_nonneg _).trans (hU_max 0 h0_mem)
    have hS_max_nn : 0 ≤ S_max := (norm_nonneg _).trans (hS_max 0 h0_mem)
    have hW_nn : 0 ≤ W_max := (norm_nonneg _).trans (hW_max 0 h0_mem)
    have hU_le : ∀ t ∈ Icc (0 : ℝ) q, v t ≤ U_max :=
      fun t ht ↦ (le_abs_self (v t)).trans (Real.norm_eq_abs (v t) ▸ hU_max t ht)
    have hS_le : ∀ t ∈ Icc (0 : ℝ) q, S t ≤ S_max :=
      fun t ht ↦ (le_abs_self (S t)).trans (Real.norm_eq_abs (S t) ▸ hS_max t ht)
    have hW_le : ∀ t ∈ Icc (0 : ℝ) q, W t ≤ W_max :=
      fun t ht ↦ (le_abs_self (W t)).trans (Real.norm_eq_abs (W t) ▸ hW_max t ht)
    let A : ℝ := W_max + 2 * √(U_max * W_max); let K : ℝ := 2 * √(U_max * S_max)
    have hK_nn : 0 ≤ K := by positivity
    let p₀ : ℝ := min q (min (S_min / (2 * (A + 1))) ((S_min / (2 * (K + 1))) ^ 2))
    have hp₀_pos : 0 < p₀ := lt_min hq.1 (lt_min (by positivity) (by positivity))
    let C : ℝ := M + (A + K / √p₀) / p₀
    refine ⟨C, by positivity, fun B p hB hp hpq ↦ ?_⟩
    set pr : ℝ := (p : ℝ); have hpr_Icc : pr ∈ Icc (0 : ℝ) q := ⟨hp.le, hpq⟩
    have hcs := cbRVar_le_shrunk_cs hB hp
      (by rw [← shrunkRate_coe_unitInterval]
          exact memLp_shrunk_poissonVecMeasure hScore ⟨hp.le, unitInterval.le_one p⟩)
      (fun i ↦ by
        rw [← shrunkRate_coe_unitInterval]
        exact memLp_shrunk_poissonVecMeasure (hGrad i) ⟨hp.le, unitInterval.le_one p⟩)
    simp_rw [← shrunkRate_coe_unitInterval] at hcs ⊢
    change cbRVar B φ μ p g ≤ (B : ℝ)⁻¹ * (v pr + (pr⁻¹ * S pr + W pr) +
      2 * √(v pr * (pr⁻¹ * S pr + W pr))) at hcs
    have hcross : W pr + 2 * √(v pr * (pr⁻¹ * S pr + W pr)) ≤ A + K / √pr := by
      have hprod_le : v pr * (pr⁻¹ * S pr + W pr) ≤ U_max * S_max * pr⁻¹ + U_max * W_max := by
        have h1 : pr⁻¹ * S pr + W pr ≤ pr⁻¹ * S_max + W_max :=
          add_le_add (mul_le_mul_of_nonneg_left (hS_le pr hpr_Icc) (inv_nonneg.mpr hp.le))
            (hW_le pr hpr_Icc)
        linarith [mul_le_mul (hU_le pr hpr_Icc) h1 (add_nonneg (mul_nonneg (inv_nonneg.mpr hp.le)
          (hS_nn pr)) (variance_nonneg _ _)) hU_nn]
      have hsq_add : √(U_max * S_max * pr⁻¹ + U_max * W_max) ≤
          √(U_max * S_max) / √pr + √(U_max * W_max) := by
        have hrhs_eq : √(U_max * S_max * pr⁻¹) = √(U_max * S_max) / √pr := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, div_eq_mul_inv]
        rw [← hrhs_eq]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith [mul_nonneg (Real.sqrt_nonneg (U_max * S_max * pr⁻¹))
          (Real.sqrt_nonneg (U_max * W_max))]
      have hs1 := (Real.sqrt_le_sqrt hprod_le).trans hsq_add
      have hW_pr := hW_le pr hpr_Icc; dsimp only [A, K]
      linarith [show 2 * (√(U_max * S_max) / √pr) = (2 * √(U_max * S_max)) / √pr by ring]
    have hmain : v pr + (pr⁻¹ * S pr + W pr) + 2 * √(v pr * (pr⁻¹ * S pr + W pr)) ≤
        2 * v 0 + 2 * (pr⁻¹ * S pr) +
          2 * ∑ i : Fin n, (μ i : ℝ) ^ 2 * variance (D i) (Pt pr) + C * pr := by
      have hv_pr := hmvt_of p hpq; have hv0 : 0 ≤ v 0 := variance_nonneg _ _
      have hVs_nn : 0 ≤ ∑ i : Fin n, (μ i : ℝ) ^ 2 * variance (D i) (Pt pr) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (variance_nonneg _ _)
      rcases le_or_gt pr p₀ with hle | hgt
      · have hp1 : pr ≤ S_min / (2 * (A + 1)) :=
          hle.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hp2 : pr ≤ (S_min / (2 * (K + 1))) ^ 2 :=
          hle.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hA_pr : A * pr ≤ S_min / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (A + 1))).mp hp1; nlinarith
        have hK_pr : K * √pr ≤ S_min / 2 := by
          have hsq := Real.sqrt_le_iff.mpr ⟨by positivity, hp2⟩
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))).mp hsq
          nlinarith [Real.sqrt_nonneg pr]
        have hAK_le : A + K / √pr ≤ pr⁻¹ * S pr := by
          have h1 : pr⁻¹ * (A * pr) = A := by field_simp [hp.ne']
          have h2 : pr⁻¹ * (K * √pr) = K / √pr := by
            have hsq : √pr * √pr = pr := Real.mul_self_sqrt hp.le
            calc pr⁻¹ * (K * √pr) = (√pr * √pr)⁻¹ * (K * √pr) := by rw [hsq]
              _ = K / √pr := by field_simp [(Real.sqrt_pos.mpr hp).ne']
          have hS_min : S_min ≤ S pr := hS_min_on hpr_Icc
          rw [← h1, ← h2, ← mul_add]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hp.le)
        have h_nn : 0 ≤ (A + K / √p₀) / p₀ := by positivity
        have hMC : M * pr ≤ C * pr :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hp.le
        linarith
      · have hK_div : K / √pr ≤ K / √p₀ := div_le_div_of_nonneg_left hK_nn
          (Real.sqrt_pos.mpr hp₀_pos) (Real.sqrt_le_sqrt hgt.le)
        have hAK_le : A + K / √pr ≤ ((A + K / √p₀) / p₀) * pr := by
          have h1 : A + K / √pr ≤ ((A + K / √p₀) / p₀) * p₀ := by
            rw [div_mul_cancel₀ _ hp₀_pos.ne']; linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hgt.le (by positivity))
        have hS_pr_nn : 0 ≤ pr⁻¹ * S pr := mul_nonneg (inv_nonneg.mpr hp.le) (hS_nn pr)
        have hC_eq : C * pr = M * pr + ((A + K / √p₀) / p₀) * pr := by dsimp only [C]; ring
        linarith
    have hv_zero : v 0 = variance (cbNoiselessDiagScore φ g) P := by
      dsimp only [v, Pt, P, h]; rw [shrunkRate_zero]
    rw [← hv_zero]
    refine (hcs.trans (mul_le_mul_of_nonneg_left hmain
      (inv_nonneg.mpr (Nat.cast_nonneg B)))).trans_eq ?_
    dsimp only [S, D, Pt, pr]
    field_simp [Nat.cast_ne_zero.mpr hB.ne', hp.ne']

end Papers.arxiv_2212_01943
