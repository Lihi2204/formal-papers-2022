module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v1), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.MomentumTracking

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expectation-Form Descent, Tracking, and Iterate Bounds (`arXiv:2212.02376v1`)

Expectation-form intermediate lemmas obtained by integrating the deterministic pointwise descent
and iterate-contraction bounds over the finite-horizon product probability measure
`algMeasure T π_f π_g K`, together with the unified four-part iterate contraction statement, for
`arXiv:2212.02376v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.lemma_upper_level`: expected per-iteration upper-level objective
  descent bound.
* `Papers.arxiv_2212_02376.lemma_err_y`: expected per-agent lower-level optimality gap
  recursion.
* `Papers.arxiv_2212_02376.lemma_iterates_x`, `Papers.arxiv_2212_02376.lemma_iterates_u`,
  `Papers.arxiv_2212_02376.lemma_iterates_xdiff`: expectation-form consensus and iterate
  difference bounds.
* `Papers.arxiv_2212_02376.lemma_iterates`: unified four-conjunct iterate contraction and
  gradient-difference bound.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec5_ConvergenceAnalysis.tex:182-193`: `lemma_upper_level`.
* `Sec5_ConvergenceAnalysis.tex:206-215`: `lemma_err_y`.
* `Sec5_ConvergenceAnalysis.tex:258-277`:
  `lemma_iterates_x`, `lemma_iterates_u`, `lemma_iterates_xdiff`, `lemma_iterates`.

## Formalization Notes

* `Sec5_ConvergenceAnalysis.tex:271-274`: uses the squared mean-square
  smoothness constant `L_K² = pm.L_K_sq K`.
-/

public section

open Filter MeasureTheory Optimization.Bilevel
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

private lemma integrable_finset_sum_fun {α ι G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] {s : Finset ι} {f : ι → α → G}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section ExpectationLemmas

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]
  {P : DecentralizedBilevelProblem ι E F}
  (net : ConsensusNetwork ι)
  {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
  {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
  {pm : BilevelParams} {K : ℕ} [NeZero K] (sched : DiamondSchedule) (init : DiamondInit ι E F)

/-- Expected per-iteration upper-level descent bound integrated over `algMeasure T π_f π_g K`. -/
theorem lemma_upper_level [Nonempty ι]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t < T) (hα : 0 ≤ sched.α t) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, (P.globalUpperObj (Matrix.consensusMean (stNext ω).x) -
        P.globalUpperObj (Matrix.consensusMean (st ω).x)) ∂algMeasure T π_f π_g K) ≤
      ∫ ω, (-(sched.α t / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean (st ω).x)‖ ^ 2 +
        (2 * sched.α t / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K (st ω) i‖ ^ 2 -
        (sched.α t / 2 - pm.L_l * sched.α t ^ 2 / 2) * ‖Matrix.consensusMean (st ω).u‖ ^ 2 +
        (2 * pm.L_l ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ‖Matrix.consensusMean (st ω).x - (st ω).x i‖ ^ 2 +
        (2 * pm.L_f ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ‖P.yStar i ((st ω).x i) - (st ω).y i‖ ^ 2 +
        (2 * sched.α t / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
            ((st ω).x i) ((st ω).y i)‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have hF : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      P.globalUpperObj (Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x) -
      P.globalUpperObj (Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x))
      (algMeasure T π_f π_g K) :=
    (integrable_globalUpperObj_mean net sched init hup hlo hμL horacle hsf hsg ht).sub
      (integrable_globalUpperObj_mean net sched init hup hlo hμL horacle hsf hsg ht_le)
  have hx_sum : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      ∑ i : ι, ‖Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2)
      (algMeasure T π_f π_g K) := by
    refine (integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, Matrix.consensusBroadcast_apply, norm_sub_rev]
  have hy_sum : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      ∑ i : ι, ‖P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i) -
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    integrable_finset_sum_fun fun i _ ↦
      (integrable_norm_y_sub_yStar_apply_sq net sched init hlo hμL horacle hsf hsg
        ht_le i).congr (Eventually.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])
  have hef_sum : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    integrable_finset_sum_fun fun i _ ↦
      integrable_norm_errF_apply_sq net sched init hup hlo hμL horacle hsf hsg ht_le i
  have hbias_sum : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
        ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    integrable_finset_sum_fun fun i _ ↦
      integrable_norm_biasVec_sq net sched init hup hlo hμL horacle hsf hsg ht_le i
  have h1 := (integrable_norm_grad_globalUpperObj_sq net sched init hup hlo hμL horacle hsf hsg
    ht_le).const_mul (-(sched.α t / 2))
  have h2 := hef_sum.const_mul (2 * sched.α t / (Fintype.card ι : ℝ))
  have h3 := (integrable_norm_consensusMean_u_sq net sched init hlo hμL horacle hsf hsg
    ht_le).const_mul (sched.α t / 2 - pm.L_l * sched.α t ^ 2 / 2)
  have h4 := hx_sum.const_mul (2 * pm.L_l ^ 2 * sched.α t / (Fintype.card ι : ℝ))
  have h5 := hy_sum.const_mul (2 * pm.L_f ^ 2 * sched.α t / (Fintype.card ι : ℝ))
  have h6 := hbias_sum.const_mul (2 * sched.α t / (Fintype.card ι : ℝ))
  have hG : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      -(sched.α t / 2) * ‖gradient P.globalUpperObj (Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      (2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 -
      (sched.α t / 2 - pm.L_l * sched.α t ^ 2 / 2) * ‖Matrix.consensusMean
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2 +
      (2 * pm.L_l ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2 +
      (2 * pm.L_f ^ 2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i) -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i‖ ^ 2 +
      (2 * sched.α t / (Fintype.card ι : ℝ)) *
        ∑ i : ι, ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    ((((h1.add h2).sub h3).add h4).add h5).add h6
  exact integral_mono hF hG fun ω ↦
    lemma_upper_level_pointwise net π_f π_g fStoch gStoch K sched init ω t hup hlo hα

/-- Expected per-agent lower-level optimality gap recursion integrated over
`algMeasure T π_f π_g K`. -/
theorem lemma_err_y
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t < T) (i : ι) (hβ : 0 ≤ sched.β t)
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖(stNext ω).y i - P.yStar i ((stNext ω).x i)‖ ^ 2 ∂algMeasure T π_f π_g K) ≤
      ∫ ω, ((1 + 1 / c₁) * pm.L_y ^ 2 * ‖(stNext ω).x i - (st ω).x i‖ ^ 2 +
        (1 + c₁) * (1 + c₀) * (1 - 2 * sched.β t * pm.L_mu_g) *
          ‖(st ω).y i - P.yStar i ((st ω).x i)‖ ^ 2 +
        (1 + c₁) * (1 + c₀) * (sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g)) *
          ‖partialGradY (P.g i) ((st ω).x i) ((st ω).y i)‖ ^ 2 +
        (1 + c₁) * (1 + 1 / c₀) * sched.β t ^ 2 * ‖errG P (st ω) i‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have hF := integrable_norm_y_sub_yStar_apply_sq net sched init hlo hμL horacle hsf hsg ht i
  have h1 := (integrable_norm_x_apply_sub_sq net sched init hlo hμL horacle hsf hsg ht i).const_mul
    ((1 + 1 / c₁) * pm.L_y ^ 2)
  have h2 := (integrable_norm_y_sub_yStar_apply_sq net sched init hlo hμL horacle hsf hsg
    ht_le i).const_mul ((1 + c₁) * (1 + c₀) * (1 - 2 * sched.β t * pm.L_mu_g))
  have h3 := (integrable_norm_partialGradY_sq net sched init hlo hμL horacle hsf hsg
    ht_le i).const_mul
    ((1 + c₁) * (1 + c₀) * (sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g)))
  have h4 := (integrable_norm_errG_apply_sq net sched init hlo hμL horacle hsf hsg
    ht_le i).const_mul ((1 + c₁) * (1 + 1 / c₀) * sched.β t ^ 2)
  have hG : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 + 1 / c₁) * pm.L_y ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x i -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2 +
      (1 + c₁) * (1 + c₀) * (1 - 2 * sched.β t * pm.L_mu_g) *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i -
          P.yStar i ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)‖ ^ 2 +
      (1 + c₁) * (1 + c₀) * (sched.β t ^ 2 - 2 * sched.β t / (pm.μ_g + pm.L_g)) *
        ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 +
      (1 + c₁) * (1 + 1 / c₀) * sched.β t ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    ((h1.add h2).add h3).add h4
  exact integral_mono hF hG fun ω ↦
    lemma_err_y_pointwise net fStoch gStoch K sched init ω hlo hμL.le i t hβ hc₀ hc₁

/-- Expectation-form upper-level consensus error bound over `algMeasure T π_f π_g K`. -/
theorem lemma_iterates_x
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t < T) {c₂ : ℝ} (hc₂ : 0 < c₂) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖(stNext ω).x -
        Matrix.consensusBroadcast (Matrix.consensusMean (stNext ω).x)‖ ^ 2
        ∂algMeasure T π_f π_g K) ≤
      ∫ ω, ((1 + c₂) * net.lam ^ 2 *
          ‖(st ω).x - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).x)‖ ^ 2 +
        (1 + 1 / c₂) * sched.α t ^ 2 *
          ‖(st ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).u)‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have hF := integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht
  have hG : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 + c₂) * net.lam ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      (1 + 1 / c₂) * sched.α t ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    ((integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le).const_mul _).add
      ((integrable_norm_u_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le).const_mul _)
  exact integral_mono hF hG fun ω ↦
    lemma_iterates_x_pointwise net fStoch gStoch pm.L_g K sched init ω t hc₂

/-- Expectation-form gradient-tracking consensus error bound over `algMeasure T π_f π_g K`. -/
theorem lemma_iterates_u
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t < T) {c₃ : ℝ} (hc₃ : 0 < c₃) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖(stNext ω).u -
        Matrix.consensusBroadcast (Matrix.consensusMean (stNext ω).u)‖ ^ 2
        ∂algMeasure T π_f π_g K) ≤
      ∫ ω, ((1 + c₃) * net.lam ^ 2 *
          ‖(st ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).u)‖ ^ 2 +
        (1 + 1 / c₃) * ‖(stNext ω).p - (st ω).p‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have hF := integrable_norm_u_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht
  have hG : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 + c₃) * net.lam ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
      (1 + 1 / c₃) *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).p -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).p‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    ((integrable_norm_u_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le).const_mul _).add
      ((integrable_norm_p_sub_sq net sched init hlo hμL horacle hsf hsg ht).const_mul _)
  exact integral_mono hF hG fun ω ↦
    lemma_iterates_u_pointwise net fStoch gStoch pm.L_g K sched init ω t hc₃

/-- Expectation-form one-step stacked iterate difference bound over `algMeasure T π_f π_g K`. -/
theorem lemma_iterates_xdiff
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t < T) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖(stNext ω).x - (st ω).x‖ ^ 2 ∂algMeasure T π_f π_g K) ≤
      ∫ ω, (8 * ‖(st ω).x - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).x)‖ ^ 2 +
        4 * sched.α t ^ 2 *
          ‖(st ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).u)‖ ^ 2 +
        4 * sched.α t ^ 2 * (Fintype.card ι : ℝ) * ‖Matrix.consensusMean (st ω).u‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have hF := integrable_norm_x_sub_sq net sched init hlo hμL horacle hsf hsg ht
  have hG : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      8 * ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
        Matrix.consensusBroadcast (Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      4 * sched.α t ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
      4 * sched.α t ^ 2 * (Fintype.card ι : ℝ) *
        ‖Matrix.consensusMean (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    (((integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le).const_mul _).add
      ((integrable_norm_u_sub_mean_sq net sched init hlo hμL horacle hsf hsg
        ht_le).const_mul _)).add
      ((integrable_norm_consensusMean_u_sq net sched init hlo hμL horacle hsf hsg
        ht_le).const_mul _)
  exact integral_mono hF hG fun ω ↦
    lemma_iterates_xdiff_pointwise net fStoch gStoch pm.L_g K sched init ω t

/-- Unified iterate contraction and stochastic gradient-difference bounds combining the three
sample-path iterate inequalities with the expected hypergradient-difference bound. -/
theorem lemma_iterates
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hup : UpperLevelAssumption P.f pm)
    {T t : ℕ} (ht : t < T) {c₂ c₃ : ℝ} (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∀ ω : AlgSample T ι Ξ Ζ K,
      ‖(stNext ω).x - Matrix.consensusBroadcast (Matrix.consensusMean (stNext ω).x)‖ ^ 2 ≤
        (1 + c₂) * net.lam ^ 2 *
          ‖(st ω).x - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).x)‖ ^ 2 +
        (1 + 1 / c₂) * sched.α t ^ 2 *
          ‖(st ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).u)‖ ^ 2) ∧
    (∀ ω : AlgSample T ι Ξ Ζ K,
      ‖(stNext ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (stNext ω).u)‖ ^ 2 ≤
        (1 + c₃) * net.lam ^ 2 *
          ‖(st ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).u)‖ ^ 2 +
        (1 + 1 / c₃) * ‖(stNext ω).p - (st ω).p‖ ^ 2) ∧
    (∀ ω : AlgSample T ι Ξ Ζ K,
      ‖(stNext ω).x - (st ω).x‖ ^ 2 ≤
        8 * ‖(st ω).x - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).x)‖ ^ 2 +
        4 * sched.α t ^ 2 *
          ‖(st ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).u)‖ ^ 2 +
        4 * sched.α t ^ 2 * (Fintype.card ι : ℝ) * ‖Matrix.consensusMean (st ω).u‖ ^ 2) ∧
    ((∫ ω, ‖(stNext ω).p - (st ω).p‖ ^ 2 ∂algMeasure T π_f π_g K) ≤
      ∫ ω, (3 * sched.η (t + 1) ^ 2 *
          ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K (st ω) i‖ ^ 2 +
        24 * pm.L_K_sq K * (Fintype.card ι : ℝ) * sched.α t ^ 2 *
          ‖Matrix.consensusMean (st ω).u‖ ^ 2 +
        12 * pm.L_K_sq K * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i) ((st ω).x i) ((st ω).y i)‖ ^ 2 +
        48 * pm.L_K_sq K *
          ‖(st ω).x - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).x)‖ ^ 2 +
        24 * pm.L_K_sq K * sched.α t ^ 2 *
          ‖(st ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).u)‖ ^ 2 +
        12 * pm.L_K_sq K * sched.β t ^ 2 * ∑ i : ι, ‖errG P (st ω) i‖ ^ 2 +
        3 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 * (Fintype.card ι : ℝ))
        ∂algMeasure T π_f π_g K) :=
  ⟨fun ω ↦ lemma_iterates_x_pointwise net fStoch gStoch pm.L_g K sched init ω t hc₂,
   fun ω ↦ lemma_iterates_u_pointwise net fStoch gStoch pm.L_g K sched init ω t hc₃,
   fun ω ↦ lemma_iterates_xdiff_pointwise net fStoch gStoch pm.L_g K sched init ω t,
   lemma_iterates_p_diff net sched init hlo hμL horacle hsf hsg hup ht⟩

end ExpectationLemmas

end Papers.arxiv_2212_02376
