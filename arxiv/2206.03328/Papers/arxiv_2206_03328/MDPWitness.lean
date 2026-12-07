module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaan Ul Haque, Vivek Borkar,
   "Concentration bounds for SSP Q-learning for average cost MDPs", arXiv:2206.03328 (v2),
   https://arxiv.org/abs/2206.03328. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2206_03328.SSPQlearning

/-!
# Concrete Two-State, Two-Action Proper Unichain MDP Witness

Constructs a genuine, non-degenerate concrete proper unichain MDP `(witnessMDP, witnessCost)` on
`Fin 2 × Bool` with reference state `0 : Fin 2`, instantiating `SSPBellman` and `SSPQlearning`
from `arXiv:2206.03328v2` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2206.03328».witnessMDP`, `Papers.«arxiv-2206.03328».witnessCost`: concrete
  two-state, two-action transition kernel and stage cost matrix.
* `Papers.«arxiv-2206.03328».isProperUnichainMDP_witnessMDP`: proof that every deterministic
  policy induces a unichain Markov chain assigning positive stationary mass to `0 : Fin 2`.
* `Papers.«arxiv-2206.03328».witness_ssp_contraction_in_open_unit`: strict open-unit SSP
  contraction modulus `0 < sspContractionFactor < 1`.
* `Papers.«arxiv-2206.03328».witness_ssp_and_rvi_instantiation`: joint instantiation of
  average-cost Bellman/Q-factor optimality, action separation at state `0`, strict contraction and
  unique fixed point of uniform asynchronous SSP Q-learning, and RVI Q-learning gain recovery.

## Source correspondence

* `main.tex` (`arXiv:2206.03328v2`):
  * Sections 2.1–2.2, 3, and 5.1 (`witnessMDP`, `witnessCost`, `witness_ssp_and_rvi_instantiation`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2206_03328

section MDPWitness

/-- Concrete two-state, two-action transition kernel on `Fin 2 × Bool`: action `false` transitions
with probabilities `(1/2, 1/2)` and action `true` transitions with probabilities `(3/4, 1/4)`. -/
@[expose] noncomputable def witnessMDP : Fin 2 → Bool → Fin 2 → ℝ
  | _, false => ![1 / 2, 1 / 2]
  | _, true => ![3 / 4, 1 / 4]

lemma witnessMDP_def :
    witnessMDP = fun (_ : Fin 2) a ↦ match a with
      | false => ![1 / 2, 1 / 2]
      | true => ![3 / 4, 1 / 4] := by
  ext s a s'
  cases a <;> rfl

@[simp, grind =]
lemma witnessMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    witnessMDP s a s' = match a with
      | false => (![1 / 2, 1 / 2] : Fin 2 → ℝ) s'
      | true => (![3 / 4, 1 / 4] : Fin 2 → ℝ) s' := by
  cases a <;> rfl

/-- Stage cost matrix `witnessCost : Fin 2 → Bool → ℝ` with values `(1, 2)` at state `0` and
`(2, 1)` at state `1`. -/
@[expose] def witnessCost : Fin 2 → Bool → ℝ
  | 0, false => 1
  | 0, true => 2
  | 1, false => 2
  | 1, true => 1

lemma witnessCost_def :
    witnessCost = fun s a ↦ match s, a with
      | 0, false => 1
      | 0, true => 2
      | 1, false => 2
      | 1, true => 1 := by
  ext s a
  fin_cases s <;> cases a <;> rfl

@[simp, grind =]
lemma witnessCost_apply (s : Fin 2) (a : Bool) :
    witnessCost s a = match s, a with
      | 0, false => 1
      | 0, true => 2
      | 1, false => 2
      | 1, true => 1 := by
  fin_cases s <;> cases a <;> rfl

private lemma isMDPTransitionKernel_witnessMDP : IsMDPTransitionKernel witnessMDP := by
  rw [isMDPTransitionKernel_iff]
  refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · fin_cases s <;> cases a <;> fin_cases s' <;> norm_num
  · fin_cases s <;> cases a <;> norm_num [Fin.sum_univ_two]

private lemma isUnichainMDP_witnessMDP : IsUnichainMDP witnessMDP := by
  refine ⟨isMDPTransitionKernel_witnessMDP, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix isMDPTransitionKernel_witnessMDP
    (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨0, fun s ↦ ⟨1, ?_⟩⟩
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  fin_cases s <;> cases hd : d _ <;> norm_num [hd]

/-- Every deterministic policy on `witnessMDP` induces a unichain chain assigning strictly
positive stationary probability to reference state `0 : Fin 2`. -/
theorem isProperUnichainMDP_witnessMDP : IsProperUnichainMDP witnessMDP 0 := by
  rw [isProperUnichainMDP_iff]
  refine ⟨isUnichainMDP_witnessMDP, fun d ↦ ?_⟩
  let hPd := isUnichainMDP_witnessMDP.isUnichain_deterministic d
  have hstat := congrFun hPd.isStationaryMeasure_stationary 0
  change (hPd.stationary ᵥ*
    mdpPolicyTransitionMatrix witnessMDP (deterministicPolicyMatrix d)) 0 =
    hPd.stationary 0 at hstat
  rw [Matrix.vecMul, dotProduct] at hstat
  have hge : (1 / 4 : ℝ) ≤ ∑ s : Fin 2,
      hPd.stationary s *
        mdpPolicyTransitionMatrix witnessMDP (deterministicPolicyMatrix d) s 0 := by
    calc (1 / 4 : ℝ)
        = ∑ s : Fin 2, hPd.stationary s * (1 / 4 : ℝ) := by
          rw [← Finset.sum_mul, hPd.isProbDist_stationary.sum_eq_one, one_mul]
      _ ≤ ∑ s : Fin 2, hPd.stationary s *
            mdpPolicyTransitionMatrix witnessMDP (deterministicPolicyMatrix d) s 0 := by
          refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_
            (hPd.isProbDist_stationary.nonneg s)
          rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
          fin_cases s <;> cases d _ <;> norm_num
  change 0 < hPd.stationary 0
  linarith

/-- Strict open-unit contraction modulus `0 < sspContractionFactor < 1` for `witnessMDP`. -/
theorem witness_ssp_contraction_in_open_unit :
    0 < sspContractionFactor isProperUnichainMDP_witnessMDP ∧
      sspContractionFactor isProperUnichainMDP_witnessMDP < 1 := by
  refine ⟨?_, sspContractionFactor_lt_one isProperUnichainMDP_witnessMDP⟩
  let w := sspStateWeight isProperUnichainMDP_witnessMDP
  have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  have hlyap := one_add_sum_erase_mul_sspStateWeight_le isProperUnichainMDP_witnessMDP 1 false
  change 1 + ∑ j ∈ Finset.univ.erase (0 : Fin 2), witnessMDP 1 false j * w j ≤ w 1 at hlyap
  rw [herase, Finset.sum_singleton] at hlyap
  have h1_le_w1 : 1 ≤ w 1 := one_le_sspStateWeight isProperUnichainMDP_witnessMDP 1
  have hw1_ge : (3 / 2 : ℝ) ≤ w 1 := by
    have hP : witnessMDP 1 false 1 = 1 / 2 := by norm_num
    rw [hP] at hlyap
    linarith
  have hmax_ge : (3 / 2 : ℝ) ≤ CoupledMarkovSA.maxWeight w :=
    hw1_ge.trans (CoupledMarkovSA.weight_le_maxWeight w 1)
  have hdiv_lt : 1 / CoupledMarkovSA.maxWeight w < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  rw [sspContractionFactor_def]
  linarith

private lemma inf'_univ_bool_witness (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f false) (f true) := by
  have huniv : (Finset.univ : Finset Bool) = insert true {false} := by decide
  simp only [huniv, Finset.inf'_insert (Finset.singleton_nonempty false), Finset.inf'_singleton]
  exact min_comm _ _

private lemma optimalAverageCost_witnessMDP :
    optimalAverageCost isProperUnichainMDP_witnessMDP.isUnichainMDP witnessCost = 1 := by
  have hsol : IsAvgBellmanSol witnessMDP witnessCost 1 (fun _ ↦ 0) := by
    rw [isAvgBellmanSol_iff]
    intro s
    rw [inf'_univ_bool_witness]
    fin_cases s <;> norm_num [Fin.sum_univ_two]
  exact (eq_optimalAverageCost_of_isAvgBellmanSol
    isProperUnichainMDP_witnessMDP.isUnichainMDP hsol).symm

/-- End-to-end instantiation of `SSPBellman` and `SSPQlearning` on `(witnessMDP, witnessCost)`:
optimal value vanishes at `0`, average-cost Bellman and Q-factor optimality hold, `Q_β^*` separates
actions at state `0`, uniform asynchronous SSP drift is a strict contraction with unique fixed point
`Q_β^*`, and RVI Q-learning admits a fixed point recovering the optimal average cost. -/
theorem witness_ssp_and_rvi_instantiation :
    let hProp := isProperUnichainMDP_witnessMDP
    let lam := optimalAverageCost hProp.isUnichainMDP witnessCost
    let π_unif : Fin 2 × Bool → ℝ := fun _ ↦ 1 / 4
    sspVStar hProp witnessCost lam 0 = 0 ∧
      IsAvgBellmanSol witnessMDP witnessCost lam (sspVStar hProp witnessCost lam) ∧
      IsAvgQFactorSol witnessMDP witnessCost lam (sspQStar hProp witnessCost lam) ∧
      sspSlowDrift 0 (sspQStar hProp witnessCost lam) = 0 ∧
      sspQStar hProp witnessCost lam (0, false) ≠ sspQStar hProp witnessCost lam (0, true) ∧
      (∃ α_π : ℝ, 0 < α_π ∧ α_π < 1 ∧
        (∀ Q₁ Q₂ : WeightedSupFun (Fin 2 × Bool) (sspQWeight hProp),
          ‖(∑ y : Fin 2 × Bool, π_unif y • sspAsyncDrift hProp witnessCost Q₁ y lam) -
              (∑ y : Fin 2 × Bool, π_unif y • sspAsyncDrift hProp witnessCost Q₂ y lam)‖ ≤
            α_π * ‖Q₁ - Q₂‖) ∧
        (∀ Q : WeightedSupFun (Fin 2 × Bool) (sspQWeight hProp),
          (∑ y : Fin 2 × Bool, π_unif y • sspAsyncDrift hProp witnessCost Q y lam) = Q ↔
            Q = sspQStar hProp witnessCost lam)) ∧
      (∃ Q_rvi : Fin 2 × Bool → ℝ,
        rviQOp witnessMDP witnessCost 0 false Q_rvi = Q_rvi ∧ Q_rvi (0, false) = lam) := by
  dsimp only
  let hProp := isProperUnichainMDP_witnessMDP
  let lam := optimalAverageCost hProp.isUnichainMDP witnessCost
  let π_unif : Fin 2 × Bool → ℝ := fun _ ↦ 1 / 4
  have hlam : lam = 1 := optimalAverageCost_witnessMDP
  have hV_zero : sspVStar hProp witnessCost lam = 0 := by
    symm
    refine eq_sspVStar_of_fixedPt hProp witnessCost lam ?_
    ext i
    rw [sspValueOp_apply, hlam]
    change Finset.univ.inf' Finset.univ_nonempty (fun u : Bool ↦
      witnessCost i u + (∑ j ∈ Finset.univ.erase (0 : Fin 2),
        witnessMDP i u j * (0 : ℝ)) - 1) = 0
    simp only [mul_zero, Finset.sum_const_zero, add_zero]
    rw [inf'_univ_bool_witness]
    fin_cases i <;> norm_num
  have hQ_distinct :
      sspQStar hProp witnessCost lam (0, false) ≠ sspQStar hProp witnessCost lam (0, true) := by
    rw [sspQStar_eq_of_sspVStar, sspQStar_eq_of_sspVStar, hV_zero, hlam]
    norm_num
  have hπ_pos : ∀ p : Fin 2 × Bool, 0 < π_unif p := fun _ ↦ by norm_num [π_unif]
  have hπ_sum : ∑ p : Fin 2 × Bool, π_unif p = 1 := by
    simp only [π_unif, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    norm_num
  let π_min := Finset.univ.inf' Finset.univ_nonempty π_unif
  let α_π := 1 - (1 - sspContractionFactor hProp) * π_min
  have hα_pos : 0 < α_π := by
    have hπ_min_eq : π_min = 1 / 4 := by
      refine le_antisymm (Finset.inf'_le π_unif (Finset.mem_univ (0, false))) ?_
      exact Finset.le_inf' Finset.univ_nonempty π_unif fun _ _ ↦ le_rfl
    have hγ0 : 0 ≤ sspContractionFactor hProp := sspContractionFactor_nonneg hProp
    have hγ1 : sspContractionFactor hProp < 1 := sspContractionFactor_lt_one hProp
    dsimp only [α_π]
    rw [hπ_min_eq]
    linarith
  have hcontr_pack := fun Q₁ Q₂ ↦
    norm_sum_smul_sspAsyncDrift_sub_le hProp witnessCost hπ_pos hπ_sum lam Q₁ Q₂
  have hα_lt : α_π < 1 := (hcontr_pack 0 0).2.1
  have hcontr : ∀ Q₁ Q₂,
      ‖(∑ y : Fin 2 × Bool, π_unif y • sspAsyncDrift hProp witnessCost Q₁ y lam) -
          (∑ y : Fin 2 × Bool, π_unif y • sspAsyncDrift hProp witnessCost Q₂ y lam)‖ ≤
        α_π * ‖Q₁ - Q₂‖ := fun Q₁ Q₂ ↦ (hcontr_pack Q₁ Q₂).2.2
  have huniq : ∀ Q : WeightedSupFun (Fin 2 × Bool) (sspQWeight hProp),
      (∑ y : Fin 2 × Bool, π_unif y • sspAsyncDrift hProp witnessCost Q y lam) = Q ↔
        Q = sspQStar hProp witnessCost lam := fun Q ↦
    sum_smul_sspAsyncDrift_eq_self_iff hProp witnessCost hπ_pos hπ_sum lam Q
  refine ⟨sspVStar_optimalAverageCost_i₀ hProp witnessCost,
    isAvgBellmanSol_sspVStar_optimalAverageCost hProp witnessCost,
    isAvgQFactorSol_sspQStar_optimalAverageCost hProp witnessCost,
    sspSlowDrift_sspQStar_optimalAverageCost hProp witnessCost,
    hQ_distinct, ⟨α_π, hα_pos, hα_lt, hcontr, huniq⟩,
    exists_rviQOp_fixedPoint hProp.isUnichainMDP witnessCost 0 false⟩

end MDPWitness

end Papers.arxiv_2206_03328
