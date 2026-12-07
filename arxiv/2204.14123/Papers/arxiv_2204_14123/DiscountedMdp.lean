module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v2), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2204_14123.BernoulliArrivals
public import Papers.arxiv_2204_14123.ModelAndGuidelines
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Request-Epoch Discounted MDP and Value-Function Monotonicity

This module formalizes the request-epoch Markov decision process (MDP) under
$\mathrm{Bernoulli}(\lambda)$ arrivals ($\lambda \in (0, 1]$) and the $\alpha$-discounted
analysis from Section V and Appendix C of `arXiv:2204.14123v2`. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.isAdmissibleAction`,
  `Papers.arxiv_2204_14123.epochCost`,
  `Papers.arxiv_2204_14123.mdpTransProb`,
  `Papers.arxiv_2204_14123.mdpStepExpect`: request-epoch MDP admissible action space
  $\mathcal{A}_s$, epoch cost $c(s, a)$, transition probabilities $p(z \mid s, a)$, and one-step
  expectation operator.
* `Papers.arxiv_2204_14123.mdpPolicyKernel`,
  `Papers.arxiv_2204_14123.discountedPolicyValue`,
  `Papers.arxiv_2204_14123.hasSum_discountedPolicyValue`: stationary Markov chain transition
  kernel on `TauCeti.Probability.markovChainLaw` and infinite-horizon discounted value
  $C_\alpha^\pi(s)$ (Eq. (10)).
* `Papers.arxiv_2204_14123.discountedBellmanOp`,
  `Papers.arxiv_2204_14123.discountedValueFn`,
  `Papers.arxiv_2204_14123.discountedValueFn_bellman`,
  `Papers.arxiv_2204_14123.exists_greedy_discountedPolicyValue_eq`: optimal $\alpha$-discounted
  Bellman contraction on `ℕ →ᵇ ℝ`, optimal value function $C_\alpha(s)$ (Eqs. (11)–(12)).
* `Papers.arxiv_2204_14123.finiteStageValue`,
  `Papers.arxiv_2204_14123.finiteStageValue_monotone`,
  `Papers.arxiv_2204_14123.discountedValueFn_monotone`: $n$-stage value iteration
  $C_{\alpha, n}(s)$ and Lemma 3 (`lemma:non-decreasing`), proving $C_\alpha(s)$ is
  non-decreasing in $s$.

## Source correspondence

* Section V (`sec:monotone_optimal_policies`), MDP components: `isAdmissibleAction`, `epochCost`,
  `mdpTransProb`, `mdpPolicyKernel`.
* Appendix C (`appendix:theorem_1`), Eqs. (10)–(12): `discountedPolicyValue`,
  `hasSum_discountedPolicyValue`, `discountedValueFn`, `discountedValueFn_bellman`,
  `exists_greedy_discountedPolicyValue_eq`.
* Appendix C, Lemma 3 (`lemma:non-decreasing`): `finiteStageValue`,
  `finiteStageValue_monotone`, `tendsto_finiteStageValue`, `discountedValueFn_monotone`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

open BoundedContinuousFunction MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

/-! ### Request-Epoch MDP Actions, Costs, and Transitions -/

/-- Action `a : Bool` (`true` = update, `false` = wait) is admissible at AoI state `s` under a
capped reactive policy iff `a = true` or `f s < p`. -/
def isAdmissibleAction (f : ℕ → ℝ) (p : ℝ) (s : ℕ) (a : Bool) : Prop :=
  a = true ∨ f s < p

@[simp]
theorem isAdmissibleAction_iff (f : ℕ → ℝ) (p : ℝ) (s : ℕ) (a : Bool) :
    isAdmissibleAction f p s a ↔ a = true ∨ f s < p := by rfl

theorem isAdmissibleAction_true (f : ℕ → ℝ) (p : ℝ) (s : ℕ) :
    isAdmissibleAction f p s true := by
  simp [isAdmissibleAction]

/-- Decision-epoch cost `c(s, a)`: update cost `p` if `a = true`, staleness cost `f s` if
`a = false`. -/
def epochCost (f : ℕ → ℝ) (p : ℝ) (s : ℕ) (a : Bool) : ℝ :=
  if a then p else f s

@[simp]
theorem epochCost_true (f : ℕ → ℝ) (p : ℝ) (s : ℕ) : epochCost f p s true = p := by
  simp [epochCost]

@[simp]
theorem epochCost_false (f : ℕ → ℝ) (p : ℝ) (s : ℕ) : epochCost f p s false = f s := by
  simp [epochCost]

theorem epochCost_nonneg {f : ℕ → ℝ} (hf_nn : ∀ d, 0 ≤ f d) {p : ℝ} (hp : 0 ≤ p)
    (s : ℕ) (a : Bool) :
    0 ≤ epochCost f p s a := by
  cases a <;> simp [hp, hf_nn s]

theorem epochCost_le_p_of_admissible {f : ℕ → ℝ} {p : ℝ} {s : ℕ} {a : Bool}
    (ha : isAdmissibleAction f p s a) :
    epochCost f p s a ≤ p := by
  cases a
  · simp only [isAdmissibleAction_iff, Bool.false_eq_true, false_or] at ha
    simpa using ha.le
  · simp

/-- Request-epoch MDP transition probability `p(z ∣ s, a)` under `Bernoulli(lam)` arrivals. -/
noncomputable def mdpTransProb (f : ℕ → ℝ) (p lam : ℝ) (s : ℕ) (a : Bool) (z : ℕ) : ℝ :=
  if a then
    if 1 ≤ z then (1 - lam) ^ (z - 1) * lam else 0
  else
    if f s < p ∧ s < z then (1 - lam) ^ (z - s - 1) * lam else 0

theorem mdpTransProb_def (f : ℕ → ℝ) (p lam : ℝ) (s : ℕ) (a : Bool) (z : ℕ) :
    mdpTransProb f p lam s a z =
      if a then
        if 1 ≤ z then (1 - lam) ^ (z - 1) * lam else 0
      else
        if f s < p ∧ s < z then (1 - lam) ^ (z - s - 1) * lam else 0 := by rfl

theorem mdpTransProb_nonneg {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (s : ℕ) (a : Bool) (z : ℕ) :
    0 ≤ mdpTransProb f p lam s a z := by
  rw [mdpTransProb_def]
  split_ifs
  · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) _) h0
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) _) h0
  · exact le_rfl

/-- One-step expected next-state continuation value `∑' k, (1 - lam) ^ k * lam * V ((if a then 0
else s) + k + 1)` for a bounded function `V : ℕ →ᵇ ℝ`. -/
noncomputable def mdpStepExpect (lam : ℝ) (V : ℕ →ᵇ ℝ) (s : ℕ) (a : Bool) : ℝ :=
  ∑' k : ℕ, (1 - lam) ^ k * lam * V ((if a then 0 else s) + k + 1)

theorem mdpStepExpect_def (lam : ℝ) (V : ℕ →ᵇ ℝ) (s : ℕ) (a : Bool) :
    mdpStepExpect lam V s a =
      ∑' k : ℕ, (1 - lam) ^ k * lam * V ((if a then 0 else s) + k + 1) := by rfl

private theorem hasSum_geomWeight {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    HasSum (fun k : ℕ ↦ (1 - lam) ^ k * lam) 1 := by
  have hlt : 1 - lam < 1 := sub_lt_self 1 h0
  have hnn : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  convert (hasSum_geometric_of_lt_one hnn hlt).mul_right lam using 1
  simp [sub_sub_cancel, inv_mul_cancel₀ h0.ne']

private theorem tsum_geomWeight {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ∑' k : ℕ, (1 - lam) ^ k * lam = 1 :=
  (hasSum_geomWeight h0 h1).tsum_eq

theorem summable_geomWeight_mul {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (V : ℕ →ᵇ ℝ) (g : ℕ → ℕ) :
    Summable (fun k : ℕ ↦ (1 - lam) ^ k * lam * V (g k)) := by
  refine Summable.of_norm_bounded ((hasSum_geomWeight h0 h1).summable.mul_right ‖V‖) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)]
  exact mul_le_mul_of_nonneg_left (V.norm_coe_le_norm (g k))
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)

theorem abs_tsum_geomWeight_mul_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (V : ℕ →ᵇ ℝ) (g : ℕ → ℕ) :
    |∑' k : ℕ, (1 - lam) ^ k * lam * V (g k)| ≤ ‖V‖ := by
  have hs := summable_geomWeight_mul h0 h1 V g
  have hbound : Summable (fun k : ℕ ↦ (1 - lam) ^ k * lam * ‖V‖) :=
    (hasSum_geomWeight h0 h1).summable.mul_right ‖V‖
  calc
    |∑' k : ℕ, (1 - lam) ^ k * lam * V (g k)|
        = ‖∑' k : ℕ, (1 - lam) ^ k * lam * V (g k)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖(1 - lam) ^ k * lam * V (g k)‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' k : ℕ, (1 - lam) ^ k * lam * ‖V‖ := by
        apply hs.norm.tsum_le_tsum _ hbound
        intro k
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)]
        exact mul_le_mul_of_nonneg_left (V.norm_coe_le_norm (g k))
          (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)
    _ = (∑' k : ℕ, (1 - lam) ^ k * lam) * ‖V‖ := tsum_mul_right
    _ = ‖V‖ := by rw [tsum_geomWeight h0 h1, one_mul]

theorem mdpStepExpect_eq_tsum_mdpTransProb {f : ℕ → ℝ} {p lam : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) (V : ℕ →ᵇ ℝ) {s : ℕ} {a : Bool}
    (ha : isAdmissibleAction f p s a) :
    mdpStepExpect lam V s a = ∑' z : ℕ, mdpTransProb f p lam s a z * V z := by
  rw [mdpStepExpect_def]
  cases a
  · have hfs : f s < p := by simpa [isAdmissibleAction] using ha
    have hterm (k : ℕ) :
        mdpTransProb f p lam s false (k + (s + 1)) * V (k + (s + 1)) =
          (1 - lam) ^ k * lam * V (s + k + 1) := by
      have hk : f s < p ∧ s < k + (s + 1) := ⟨hfs, by omega⟩
      have heq : k + (s + 1) - s - 1 = k := by omega
      have harg : k + (s + 1) = s + k + 1 := by omega
      rw [mdpTransProb_def, ite_eq_right Bool.false_ne_true, ite_eq_left hk, heq, harg]
    have hzero (z : ℕ) (hz : z < s + 1) : mdpTransProb f p lam s false z * V z = 0 := by
      have hnot : ¬ (f s < p ∧ s < z) := by omega
      rw [mdpTransProb_def, ite_eq_right Bool.false_ne_true, ite_eq_right hnot, zero_mul]
    have hs_tail :
        Summable (fun k : ℕ ↦ mdpTransProb f p lam s false (k + (s + 1)) * V (k + (s + 1))) :=
      (summable_geomWeight_mul h0 h1 V (fun k ↦ s + k + 1)).congr (fun k ↦ (hterm k).symm)
    have hadd :=
      (summable_nat_add_iff (f := fun z ↦ mdpTransProb f p lam s false z * V z) (s + 1)).1 hs_tail
    rw [← hadd.sum_add_tsum_nat_add (s + 1)]
    have hpref : ∑ z ∈ Finset.range (s + 1), mdpTransProb f p lam s false z * V z = 0 :=
      Finset.sum_eq_zero (fun z hz ↦ hzero z (Finset.mem_range.1 hz))
    rw [hpref, zero_add]
    exact tsum_congr (fun k ↦ (hterm k).symm)
  · have hterm (k : ℕ) :
        mdpTransProb f p lam s true (k + 1) * V (k + 1) =
          (1 - lam) ^ k * lam * V (0 + k + 1) := by
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have heq : k + 1 - 1 = k := by omega
      have harg : k + 1 = 0 + k + 1 := by omega
      rw [mdpTransProb_def, ite_eq_left rfl, ite_eq_left hk1, heq, harg]
    have hzero (z : ℕ) (hz : z < 1) : mdpTransProb f p lam s true z * V z = 0 := by
      have hz0 : z = 0 := by omega
      subst hz0
      simp [mdpTransProb_def]
    have hs_tail :
        Summable (fun k : ℕ ↦ mdpTransProb f p lam s true (k + 1) * V (k + 1)) :=
      (summable_geomWeight_mul h0 h1 V (fun k ↦ 0 + k + 1)).congr (fun k ↦ (hterm k).symm)
    have hadd :=
      (summable_nat_add_iff (f := fun z ↦ mdpTransProb f p lam s true z * V z) 1).1 hs_tail
    rw [← hadd.sum_add_tsum_nat_add 1]
    have hpref : ∑ z ∈ Finset.range 1, mdpTransProb f p lam s true z * V z = 0 :=
      Finset.sum_eq_zero (fun z hz ↦ hzero z (Finset.mem_range.1 hz))
    rw [hpref, zero_add]
    exact tsum_congr (fun k ↦ (hterm k).symm)

theorem mdpStepExpect_mono {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    {V W : ℕ →ᵇ ℝ} (hVW : ∀ z, V z ≤ W z) (s : ℕ) (a : Bool) :
    mdpStepExpect lam V s a ≤ mdpStepExpect lam W s a := by
  rw [mdpStepExpect_def, mdpStepExpect_def]
  refine (summable_geomWeight_mul h0 h1 V _).tsum_le_tsum (fun k ↦ ?_)
    (summable_geomWeight_mul h0 h1 W _)
  exact mul_le_mul_of_nonneg_left (hVW _)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)

theorem mdpStepExpect_state_mono {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    {V : ℕ →ᵇ ℝ} (hV : Monotone V) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (a : Bool) :
    mdpStepExpect lam V s₁ a ≤ mdpStepExpect lam V s₂ a := by
  rw [mdpStepExpect_def, mdpStepExpect_def]
  refine (summable_geomWeight_mul h0 h1 V _).tsum_le_tsum (fun k ↦ ?_)
    (summable_geomWeight_mul h0 h1 V _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)
  cases a
  · exact hV (by simp; omega)
  · simp

theorem abs_mdpStepExpect_sub_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (V W : ℕ →ᵇ ℝ) (s : ℕ) (a : Bool) :
    |mdpStepExpect lam V s a - mdpStepExpect lam W s a| ≤ ‖V - W‖ := by
  have hsV := summable_geomWeight_mul h0 h1 V (fun k ↦ (if a then 0 else s) + k + 1)
  have hsW := summable_geomWeight_mul h0 h1 W (fun k ↦ (if a then 0 else s) + k + 1)
  rw [mdpStepExpect_def, mdpStepExpect_def, ← hsV.tsum_sub hsW]
  have heq :
      (fun k : ℕ ↦ (1 - lam) ^ k * lam * V ((if a then 0 else s) + k + 1) -
          (1 - lam) ^ k * lam * W ((if a then 0 else s) + k + 1)) =
        fun k : ℕ ↦ (1 - lam) ^ k * lam * (V - W) ((if a then 0 else s) + k + 1) := by
    funext k
    simp [mul_sub]
  rw [heq]
  exact abs_tsum_geomWeight_mul_le h0 h1 (V - W) _

theorem abs_mdpStepExpect_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (V : ℕ →ᵇ ℝ) (s : ℕ) (a : Bool) :
    |mdpStepExpect lam V s a| ≤ ‖V‖ := by
  have h0exp : mdpStepExpect lam 0 s a = 0 := by simp [mdpStepExpect_def]
  simpa [h0exp] using abs_mdpStepExpect_sub_le h0 h1 V 0 s a

theorem mdpStepExpect_nonneg {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    {V : ℕ →ᵇ ℝ} (hV : ∀ z, 0 ≤ V z) (s : ℕ) (a : Bool) :
    0 ≤ mdpStepExpect lam V s a := by
  rw [mdpStepExpect_def]
  exact tsum_nonneg (fun k ↦ mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)
    (hV _))

private theorem tendsto_eval_at {F : ℕ → ℕ →ᵇ ℝ} {V : ℕ →ᵇ ℝ}
    (h : Tendsto F atTop (nhds V)) (s : ℕ) :
    Tendsto (fun n ↦ F n s) atTop (nhds (V s)) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ BoundedContinuousFunction.dist_coe_le_dist s) h

/-! ### Stationary Markov Policies and Discounted Cost $C_\alpha^\pi(s)$ (Eq. (10)) -/

/-- Transition kernel on `ℕ` induced by a stationary action rule `d : ℕ → Bool` under
`Bernoulli(lam)` arrivals. -/
noncomputable def mdpPolicyKernel (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (d : ℕ → Bool) : Kernel ℕ ℕ where
  toFun s := (ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0 h1)).map
    (fun k ↦ (if d s then 0 else s) + k + 1)
  measurable' := Measurable.of_discrete

@[simp]
theorem mdpPolicyKernel_apply (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (d : ℕ → Bool) (s : ℕ) :
    mdpPolicyKernel lam h0 h1 d s =
      (ProbabilityTheory.geometricMeasure (rateUnitInterval lam h0 h1)).map
        (fun k ↦ (if d s then 0 else s) + k + 1) := by rfl

noncomputable instance instIsMarkovKernelMdpPolicyKernel
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (d : ℕ → Bool) :
    IsMarkovKernel (mdpPolicyKernel lam h0 h1 d) :=
  ⟨fun s ↦ by
    dsimp [mdpPolicyKernel]
    exact (Measure.isProbabilityMeasure_map_iff
      Measurable.of_discrete.aemeasurable).2 inferInstance⟩

theorem integral_mdpPolicyKernel {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (d : ℕ → Bool) (V : ℕ →ᵇ ℝ) (s : ℕ) :
    ∫ z, V z ∂(mdpPolicyKernel lam h0.le h1 d s) = mdpStepExpect lam V s (d s) := by
  dsimp [mdpPolicyKernel]
  rw [integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
    ProbabilityTheory.integral_geometricMeasure (rateUnitInterval_ne_zero h0 h1)]
  simp only [coe_rateUnitInterval, smul_eq_mul]
  rfl

/-- Bellman operator `T_\alpha^d` on `ℕ →ᵇ ℝ` for stationary action rule `d : ℕ → Bool`. -/
noncomputable def policyDiscountedOp (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (d : ℕ → Bool) (hd : ∀ s, isAdmissibleAction f p s (d s))
    (V : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s ↦ epochCost f p s (d s) + alpha * mdpStepExpect lam V s (d s))
    continuous_of_discreteTopology
    (p + alpha * ‖V‖)
    (fun s ↦ by
      have h0c := epochCost_nonneg hf_nn hp s (d s)
      have hpc := epochCost_le_p_of_admissible (hd s)
      have hv := abs_le.1 (abs_mdpStepExpect_le h0 h1 V s (d s))
      have hlo : -(alpha * ‖V‖) ≤ alpha * mdpStepExpect lam V s (d s) := by nlinarith
      have hhi : alpha * mdpStepExpect lam V s (d s) ≤ alpha * ‖V‖ :=
        mul_le_mul_of_nonneg_left hv.2 halpha0
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith)

@[simp]
theorem policyDiscountedOp_apply (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (d : ℕ → Bool) (hd : ∀ s, isAdmissibleAction f p s (d s))
    (V : ℕ →ᵇ ℝ) (s : ℕ) :
    policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0 d hd V s =
      epochCost f p s (d s) + alpha * mdpStepExpect lam V s (d s) := by rfl

theorem contractingWith_policyDiscountedOp (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (d : ℕ → Bool)
    (hd : ∀ s, isAdmissibleAction f p s (d s)) :
    ContractingWith (NNReal.mk alpha halpha0)
      (policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0 d hd) := by
  refine ⟨NNReal.coe_lt_one.1 ((NNReal.coe_mk alpha halpha0).symm ▸ halpha1), ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro V W
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  rw [BoundedContinuousFunction.norm_le (mul_nonneg halpha0 (norm_nonneg _))]
  intro s
  change |policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0 d hd V s -
      policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0 d hd W s| ≤ alpha * ‖V - W‖
  rw [policyDiscountedOp_apply, policyDiscountedOp_apply]
  have hsub :
      (epochCost f p s (d s) + alpha * mdpStepExpect lam V s (d s)) -
        (epochCost f p s (d s) + alpha * mdpStepExpect lam W s (d s)) =
        alpha * (mdpStepExpect lam V s (d s) - mdpStepExpect lam W s (d s)) := by ring
  rw [hsub, abs_mul, abs_of_nonneg halpha0]
  exact mul_le_mul_of_nonneg_left (abs_mdpStepExpect_sub_le h0 h1 V W s (d s)) halpha0

/-- Discounted value function `C_\alpha^d(s)` of stationary policy `d` as the unique fixed point
of `policyDiscountedOp`. -/
noncomputable def discountedPolicyValue (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (d : ℕ → Bool)
    (hd : ∀ s, isAdmissibleAction f p s (d s)) : ℕ →ᵇ ℝ :=
  (contractingWith_policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd).fixedPoint
    _

theorem discountedPolicyValue_eq (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (d : ℕ → Bool)
    (hd : ∀ s, isAdmissibleAction f p s (d s)) (s : ℕ) :
    discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd s =
      epochCost f p s (d s) +
        alpha * mdpStepExpect lam
          (discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd) s (d s) := by
  have hfp := (contractingWith_policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d
    hd).fixedPoint_isFixedPt
  rw [← policyDiscountedOp_apply f p lam alpha h0 h1 hf_nn hp halpha0 d hd _ s]
  exact (congrArg (fun V : ℕ →ᵇ ℝ ↦ V s) hfp).symm

/-- Infinite-horizon representation of `C_\alpha^d(s)` (Eq. (10)) along `markovChainLaw`. -/
theorem hasSum_discountedPolicyValue (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (d : ℕ → Bool)
    (hd : ∀ s, isAdmissibleAction f p s (d s)) (s₀ : ℕ) :
    HasSum (fun n : ℕ ↦
        alpha ^ n * ∫ X, epochCost f p (X n) (d (X n))
          ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
              (mdpPolicyKernel lam h0.le h1 d)))
      (discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd s₀) := by
  let V := discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd
  let κ := mdpPolicyKernel lam h0.le h1 d
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
  have h0int : ∫ X, V (X 0) ∂μ = V s₀ := by
    have hmap := TauCeti.Probability.markovChainLaw_map_eval_zero (Measure.dirac s₀) κ
    calc
      ∫ X, V (X 0) ∂μ = ∫ z, V z ∂(μ.map (fun X ↦ X 0)) :=
        (integral_map (measurable_pi_apply 0).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable).symm
      _ = ∫ z, V z ∂(Measure.dirac s₀) := by rw [hmap]
      _ = V s₀ := integral_dirac (fun z ↦ V z) s₀
  have hstep (n : ℕ) :
      ∫ X, V (X (n + 1)) ∂μ = ∫ X, mdpStepExpect lam V (X n) (d (X n)) ∂μ := by
    have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac s₀) κ n
    have hmeas_pair : Measurable (fun X : ℕ → ℕ ↦ (X n, X (n + 1))) :=
      (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
    have hmeas_n : Measurable (fun X : ℕ → ℕ ↦ X n) := measurable_pi_apply n
    have _ : IsProbabilityMeasure (μ.map (fun X : ℕ → ℕ ↦ X n)) :=
      (Measure.isProbabilityMeasure_map_iff hmeas_n.aemeasurable).2 inferInstance
    have hcomp_int : Integrable (fun z : ℕ × ℕ ↦ V z.2) ((μ.map (fun X : ℕ → ℕ ↦ X n)) ⊗ₘ κ) := by
      refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ‖V‖ ?_
      filter_upwards with z
      exact V.norm_coe_le_norm z.2
    calc
      ∫ X, V (X (n + 1)) ∂μ
          = ∫ X, (fun z : ℕ × ℕ ↦ V z.2) (X n, X (n + 1)) ∂μ := rfl
      _ = ∫ z : ℕ × ℕ, V z.2 ∂(μ.map (fun X : ℕ → ℕ ↦ (X n, X (n + 1)))) :=
        (integral_map hmeas_pair.aemeasurable
          (Measurable.of_discrete (f := fun z : ℕ × ℕ ↦ V z.2)).aestronglyMeasurable).symm
      _ = ∫ z : ℕ × ℕ, V z.2 ∂((μ.map (fun X : ℕ → ℕ ↦ X n)) ⊗ₘ κ) := by
        rw [hpair]
      _ = ∫ x, (∫ y, V y ∂(κ x)) ∂(μ.map (fun X : ℕ → ℕ ↦ X n)) :=
        Measure.integral_compProd hcomp_int
      _ = ∫ x, mdpStepExpect lam V x (d x) ∂(μ.map (fun X : ℕ → ℕ ↦ X n)) := by
        congr 1
        funext x
        exact integral_mdpPolicyKernel h0 h1 d V x
      _ = ∫ X, mdpStepExpect lam V (X n) (d (X n)) ∂μ :=
        integral_map hmeas_n.aemeasurable
          (Measurable.of_discrete
            (f := fun x : ℕ ↦ mdpStepExpect lam V x (d x))).aestronglyMeasurable
  have htele (n : ℕ) :
      alpha ^ n * ∫ X, epochCost f p (X n) (d (X n)) ∂μ =
        alpha ^ n * ∫ X, V (X n) ∂μ - alpha ^ (n + 1) * ∫ X, V (X (n + 1)) ∂μ := by
    have hV_eq : (fun X : ℕ → ℕ ↦ V (X n)) =
        fun X ↦ epochCost f p (X n) (d (X n)) + alpha * mdpStepExpect lam V (X n) (d (X n)) := by
      funext X
      exact discountedPolicyValue_eq f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd (X n)
    have hmeas_n : Measurable (fun X : ℕ → ℕ ↦ X n) := measurable_pi_apply n
    have hint1 : Integrable (fun X : ℕ → ℕ ↦ epochCost f p (X n) (d (X n))) μ := by
      refine Integrable.of_bound
        ((Measurable.of_discrete (f := fun s : ℕ ↦ epochCost f p s (d s))).comp
          hmeas_n).aestronglyMeasurable p ?_
      filter_upwards with X
      rw [Real.norm_of_nonneg (epochCost_nonneg hf_nn hp _ _)]
      exact epochCost_le_p_of_admissible (hd (X n))
    have hint2 : Integrable (fun X : ℕ → ℕ ↦ alpha * mdpStepExpect lam V (X n) (d (X n))) μ := by
      refine Integrable.of_bound
        ((Measurable.of_discrete (f := fun s : ℕ ↦ alpha * mdpStepExpect lam V s (d s))).comp
          hmeas_n).aestronglyMeasurable (alpha * ‖V‖) ?_
      filter_upwards with X
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg halpha0]
      exact mul_le_mul_of_nonneg_left (abs_mdpStepExpect_le h0 h1 V _ _) halpha0
    rw [hV_eq, integral_add hint1 hint2, integral_const_mul, ← hstep n]
    ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ mul_nonneg (pow_nonneg halpha0 n)
    (integral_nonneg (fun X ↦ epochCost_nonneg hf_nn hp _ _)))]
  have hpartial (N : ℕ) :
      (∑ n ∈ Finset.range N, alpha ^ n * ∫ X, epochCost f p (X n) (d (X n)) ∂μ) =
        V s₀ - alpha ^ N * ∫ X, V (X N) ∂μ := by
    simp_rw [htele]
    rw [Finset.sum_range_sub' (fun n ↦ alpha ^ n * ∫ X, V (X n) ∂μ) N, pow_zero, one_mul, h0int]
  change Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      alpha ^ n * ∫ X, epochCost f p (X n) (d (X n)) ∂μ) atTop (nhds (V s₀))
  rw [funext hpartial]
  have hrem : Tendsto (fun N : ℕ ↦ alpha ^ N * ∫ X, V (X N) ∂μ) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun N ↦ alpha ^ N * ‖V‖) ?_ ?_
    · intro N
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg halpha0 N)]
      have hintV : Integrable (fun X : ℕ → ℕ ↦ V (X N)) μ :=
        Integrable.of_bound
          ((Measurable.of_discrete (f := fun s : ℕ ↦ V s)).comp
            (measurable_pi_apply N)).aestronglyMeasurable ‖V‖
          (Filter.Eventually.of_forall (fun X ↦ V.norm_coe_le_norm (X N)))
      have hnorm : ‖∫ X, V (X N) ∂μ‖ ≤ ‖V‖ := by
        calc
          ‖∫ X, V (X N) ∂μ‖ ≤ ∫ X, ‖V (X N)‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _X : ℕ → ℕ, ‖V‖ ∂μ :=
            integral_mono hintV.norm (integrable_const _) (fun X ↦ V.norm_coe_le_norm (X N))
          _ = ‖V‖ := by rw [integral_const, probReal_univ, one_smul]
      rw [Real.norm_eq_abs] at hnorm
      exact mul_le_mul_of_nonneg_left hnorm (pow_nonneg halpha0 N)
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one halpha0 halpha1).mul_const ‖V‖
  simpa using tendsto_const_nhds.sub hrem

/-! ### Optimal Discounted Bellman Operator, Value Function $C_\alpha(s)$, and Lemma 3 -/

/-- One-step optimal discounted Bellman expression on `ℕ → ℝ`. -/
noncomputable def discountedBellmanStep (f : ℕ → ℝ) (p lam alpha : ℝ)
    (V : ℕ →ᵇ ℝ) (s : ℕ) : ℝ :=
  if p ≤ f s then
    p + alpha * mdpStepExpect lam V s true
  else
    min (p + alpha * mdpStepExpect lam V s true)
      (f s + alpha * mdpStepExpect lam V s false)

theorem discountedBellmanStep_def (f : ℕ → ℝ) (p lam alpha : ℝ) (V : ℕ →ᵇ ℝ) (s : ℕ) :
    discountedBellmanStep f p lam alpha V s =
      if p ≤ f s then
        p + alpha * mdpStepExpect lam V s true
      else
        min (p + alpha * mdpStepExpect lam V s true)
          (f s + alpha * mdpStepExpect lam V s false) := by rfl

theorem discountedBellmanStep_le_of_admissible {f : ℕ → ℝ} {p lam alpha : ℝ}
    (V : ℕ →ᵇ ℝ) {s : ℕ} {a : Bool} (ha : isAdmissibleAction f p s a) :
    discountedBellmanStep f p lam alpha V s ≤
      epochCost f p s a + alpha * mdpStepExpect lam V s a := by
  rw [discountedBellmanStep_def]
  by_cases hpf : p ≤ f s
  · have hat : a = true := by
      rcases ha with rfl | hlt
      · rfl
      · linarith
    subst hat
    simp [hpf]
  · simp only [hpf, ↓reduceIte]
    cases a
    · exact min_le_right _ _
    · exact min_le_left _ _

/-- Optimal discounted Bellman operator `T_\alpha` on `ℕ →ᵇ ℝ`. -/
noncomputable def discountedBellmanOp (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (V : ℕ →ᵇ ℝ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (discountedBellmanStep f p lam alpha V)
    continuous_of_discreteTopology
    (p + alpha * ‖V‖)
    (fun s ↦ by
      have hv_t := abs_le.1 (abs_mdpStepExpect_le h0 h1 V s true)
      have hv_f := abs_le.1 (abs_mdpStepExpect_le h0 h1 V s false)
      have h1_lo : -(alpha * ‖V‖) ≤ p + alpha * mdpStepExpect lam V s true := by
        nlinarith
      have h1_hi : p + alpha * mdpStepExpect lam V s true ≤ p + alpha * ‖V‖ := by
        nlinarith
      have h2_lo : -(alpha * ‖V‖) ≤ f s + alpha * mdpStepExpect lam V s false := by
        have := hf_nn s
        nlinarith
      rw [Real.norm_eq_abs, abs_le, discountedBellmanStep_def]
      split_ifs with hpf
      · exact ⟨by linarith, h1_hi⟩
      · exact ⟨le_min (by linarith) (by linarith), (min_le_left _ _).trans h1_hi⟩)

@[simp]
theorem discountedBellmanOp_apply (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (V : ℕ →ᵇ ℝ) (s : ℕ) :
    discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0 V s =
      discountedBellmanStep f p lam alpha V s := by rfl

theorem discountedBellmanOp_mono {f : ℕ → ℝ} {p lam alpha : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) {V W : ℕ →ᵇ ℝ} (hVW : ∀ s, V s ≤ W s) (s : ℕ) :
    discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0 V s ≤
      discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0 W s := by
  rw [discountedBellmanOp_apply, discountedBellmanOp_apply,
    discountedBellmanStep_def, discountedBellmanStep_def]
  have ht : mdpStepExpect lam V s true ≤ mdpStepExpect lam W s true :=
    mdpStepExpect_mono h0 h1 hVW s true
  have hf' : mdpStepExpect lam V s false ≤ mdpStepExpect lam W s false :=
    mdpStepExpect_mono h0 h1 hVW s false
  split_ifs
  · nlinarith
  · exact min_le_min (by nlinarith) (by nlinarith)

theorem contractingWith_discountedBellmanOp (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) :
    ContractingWith (NNReal.mk alpha halpha0)
      (discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0) := by
  refine ⟨NNReal.coe_lt_one.1 ((NNReal.coe_mk alpha halpha0).symm ▸ halpha1), ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro V W
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk]
  rw [BoundedContinuousFunction.norm_le (mul_nonneg halpha0 (norm_nonneg _))]
  intro s
  change |discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0 V s -
      discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0 W s| ≤ alpha * ‖V - W‖
  rw [discountedBellmanOp_apply, discountedBellmanOp_apply,
    discountedBellmanStep_def, discountedBellmanStep_def]
  have dt := abs_mdpStepExpect_sub_le h0 h1 V W s true
  have df := abs_mdpStepExpect_sub_le h0 h1 V W s false
  split_ifs
  · have hsub :
        (p + alpha * mdpStepExpect lam V s true) - (p + alpha * mdpStepExpect lam W s true) =
          alpha * (mdpStepExpect lam V s true - mdpStepExpect lam W s true) := by ring
    rw [hsub, abs_mul, abs_of_nonneg halpha0]
    exact mul_le_mul_of_nonneg_left dt halpha0
  · rw [abs_le]
    have hdt := abs_le.1 dt
    have hdf := abs_le.1 df
    constructor
    · have hlt : p + alpha * mdpStepExpect lam W s true - alpha * ‖V - W‖ ≤
          p + alpha * mdpStepExpect lam V s true := by nlinarith
      have hlf : f s + alpha * mdpStepExpect lam W s false - alpha * ‖V - W‖ ≤
          f s + alpha * mdpStepExpect lam V s false := by nlinarith
      linarith [le_min ((sub_le_sub_right (min_le_left _ _) (alpha * ‖V - W‖)).trans hlt)
        ((sub_le_sub_right (min_le_right _ _) (alpha * ‖V - W‖)).trans hlf)]
    · have hrt : p + alpha * mdpStepExpect lam V s true ≤
          p + alpha * mdpStepExpect lam W s true + alpha * ‖V - W‖ := by nlinarith
      have hrf : f s + alpha * mdpStepExpect lam V s false ≤
          f s + alpha * mdpStepExpect lam W s false + alpha * ‖V - W‖ := by nlinarith
      linarith [min_le_min hrt hrf, min_add_add_right
        (p + alpha * mdpStepExpect lam W s true) (f s + alpha * mdpStepExpect lam W s false)
        (alpha * ‖V - W‖)]

/-- Optimal $\alpha$-discounted value function $C_\alpha(s)$ (Eqs. (11)–(12)). -/
noncomputable def discountedValueFn (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) : ℕ →ᵇ ℝ :=
  (contractingWith_discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0 halpha1).fixedPoint _

/-- Discounted Bellman optimality equation for $C_\alpha(s)$ (Eq. (12)). -/
theorem discountedValueFn_bellman (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s =
      discountedBellmanStep f p lam alpha
        (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1) s := by
  have hfp := (contractingWith_discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0
    halpha1).fixedPoint_isFixedPt
  rw [← discountedBellmanOp_apply f p lam alpha h0 h1 hf_nn hp halpha0 _ s]
  exact (congrArg (fun V : ℕ →ᵇ ℝ ↦ V s) hfp).symm

/-- Greedy stationary capped reactive policy achieving the minimum in Eq. (12). -/
noncomputable def greedyDiscountedPolicy (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) : Bool := by
  classical
  let V := discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1
  exact decide (p ≤ f s ∨ p + alpha * mdpStepExpect lam V s true ≤
    f s + alpha * mdpStepExpect lam V s false)

theorem isAdmissibleAction_greedyDiscountedPolicy (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    isAdmissibleAction f p s
      (greedyDiscountedPolicy f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s) := by
  classical
  dsimp [greedyDiscountedPolicy, isAdmissibleAction]
  by_cases hpf : p ≤ f s
  · left; simp [hpf]
  · right; exact lt_of_not_ge hpf

theorem discountedValueFn_le_discountedPolicyValue (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (d : ℕ → Bool)
    (hd : ∀ s, isAdmissibleAction f p s (d s)) (s : ℕ) :
    discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s ≤
      discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd s := by
  let V := discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1
  let W := discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd
  let Td := policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0 d hd
  have hle_step (n : ℕ) : ∀ z, (discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0)^[n] 0 z ≤
      Td^[n] 0 z := by
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h1' : discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0
          ((discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0)^[n] 0) z ≤
          discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0 (Td^[n] 0) z :=
        discountedBellmanOp_mono h0 h1 hf_nn hp halpha0 ih z
      have h2' : discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0 (Td^[n] 0) z ≤
          Td (Td^[n] 0) z := by
        rw [discountedBellmanOp_apply, policyDiscountedOp_apply]
        exact discountedBellmanStep_le_of_admissible (Td^[n] 0) (hd z)
      exact h1'.trans h2'
  have ht1 : Tendsto (fun n ↦ (discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0)^[n] 0 s)
      atTop (nhds (V s)) :=
    tendsto_eval_at ((contractingWith_discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0
      halpha1).tendsto_iterate_fixedPoint 0) s
  have ht2 : Tendsto (fun n ↦ Td^[n] 0 s) atTop (nhds (W s)) :=
    tendsto_eval_at ((contractingWith_policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0
      halpha1 d hd).tendsto_iterate_fixedPoint 0) s
  exact le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall (fun n ↦ hle_step n s))

theorem exists_greedy_discountedPolicyValue_eq (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) :
    ∃ (d : ℕ → Bool) (hd : ∀ s, isAdmissibleAction f p s (d s)),
      discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d hd =
        discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 := by
  let d := greedyDiscountedPolicy f p lam alpha h0 h1 hf_nn hp halpha0 halpha1
  let hd := isAdmissibleAction_greedyDiscountedPolicy f p lam alpha h0 h1 hf_nn hp halpha0 halpha1
  refine ⟨d, hd, ?_⟩
  symm
  apply (contractingWith_policyDiscountedOp f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 d
    hd).fixedPoint_unique
  ext s
  rw [policyDiscountedOp_apply]
  have hbell := (discountedValueFn_bellman f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s).symm
  rw [discountedBellmanStep_def] at hbell
  classical
  dsimp [d, greedyDiscountedPolicy]
  by_cases hpf : p ≤ f s
  · simp only [hpf, true_or, decide_true, epochCost_true]
    simpa [hpf] using hbell
  · by_cases hle :
        p + alpha * mdpStepExpect lam
          (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1) s true ≤
        f s + alpha * mdpStepExpect lam
          (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1) s false
    · simp only [hpf, hle, or_true, decide_true, epochCost_true]
      simpa [hpf, min_eq_left hle] using hbell
    · have hnot : ¬ (p ≤ f s ∨
          p + alpha * mdpStepExpect lam
            (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1) s true ≤
          f s + alpha * mdpStepExpect lam
            (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1) s false) := by
        tauto
      simp only [hnot, decide_false, epochCost_false]
      have hgt :
          f s + alpha * mdpStepExpect lam
            (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1) s false ≤
          p + alpha * mdpStepExpect lam
            (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1) s true :=
        (lt_of_not_ge hle).le
      simpa [hpf, min_eq_right hgt] using hbell

/-- $n$-stage optimal $\alpha$-discounted value function $C_{\alpha, n}(s)$ (Eq. (13)). -/
noncomputable def finiteStageValue (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (n : ℕ) : ℕ →ᵇ ℝ :=
  (discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0)^[n] 0

theorem finiteStageValue_zero (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) :
    finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 0 = 0 := by
  simp [finiteStageValue]

theorem finiteStageValue_one (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (s : ℕ) :
    finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 1 s = min p (f s) := by
  simp only [finiteStageValue, Function.iterate_one, discountedBellmanOp_apply,
    discountedBellmanStep_def]
  have h0t : mdpStepExpect lam 0 s true = 0 := by simp [mdpStepExpect_def]
  have h0f : mdpStepExpect lam 0 s false = 0 := by simp [mdpStepExpect_def]
  rw [h0t, h0f]
  split_ifs with hpf
  · simp [min_eq_left hpf]
  · simp

theorem finiteStageValue_succ (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (n s : ℕ) :
    finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 (n + 1) s =
      discountedBellmanStep f p lam alpha
        (finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 n) s := by
  simp [finiteStageValue, Function.iterate_succ_apply']

/-- Finite-stage value functions $C_{\alpha, n}(s)$ are non-decreasing in $s$ for every $n$. -/
theorem finiteStageValue_monotone (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hf_mono : Monotone f)
    (hp : 0 ≤ p) (halpha0 : 0 ≤ alpha) (n : ℕ) :
    Monotone (finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 n) := by
  induction n with
  | zero =>
    intro s₁ s₂ _
    simp [finiteStageValue]
  | succ n ih =>
    intro s₁ s₂ hs
    rw [finiteStageValue_succ, finiteStageValue_succ,
      discountedBellmanStep_def, discountedBellmanStep_def]
    let V := finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 n
    change (if p ≤ f s₁ then p + alpha * mdpStepExpect lam V s₁ true else _) ≤
      if p ≤ f s₂ then p + alpha * mdpStepExpect lam V s₂ true else _
    have hconst : mdpStepExpect lam V s₁ true = mdpStepExpect lam V s₂ true := by
      simp [mdpStepExpect_def]
    have hwait : mdpStepExpect lam V s₁ false ≤ mdpStepExpect lam V s₂ false :=
      mdpStepExpect_state_mono h0 h1 ih hs false
    by_cases h1pf : p ≤ f s₁
    · have h2pf : p ≤ f s₂ := h1pf.trans (hf_mono hs)
      rw [ite_eq_left h1pf, ite_eq_left h2pf, hconst]
    · by_cases h2pf : p ≤ f s₂
      · rw [ite_eq_right h1pf, ite_eq_left h2pf, hconst]
        exact min_le_left _ _
      · rw [ite_eq_right h1pf, ite_eq_right h2pf, hconst]
        exact min_le_min le_rfl (add_le_add (hf_mono hs) (mul_le_mul_of_nonneg_left hwait halpha0))

theorem tendsto_finiteStageValue (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    Tendsto (fun n : ℕ ↦ finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 n s)
      atTop (nhds (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s)) :=
  tendsto_eval_at ((contractingWith_discountedBellmanOp f p lam alpha h0 h1 hf_nn hp halpha0
    halpha1).tendsto_iterate_fixedPoint 0) s

/-- **Lemma 3 (`lemma:non-decreasing`)**: The optimal $\alpha$-discounted value function
$C_\alpha(s)$ is non-decreasing in the initial AoI state $s \in \mathbb{N}$. -/
theorem discountedValueFn_monotone (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hf_mono : Monotone f)
    (hp : 0 ≤ p) (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) :
    Monotone (discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1) := by
  intro s₁ s₂ hs
  exact le_of_tendsto_of_tendsto
    (tendsto_finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s₁)
    (tendsto_finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s₂)
    (Filter.Eventually.of_forall (fun n ↦
      finiteStageValue_monotone f p lam alpha h0 h1 hf_nn hf_mono hp halpha0 n hs))

theorem discountedValueFn_nonneg (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    0 ≤ discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s := by
  have hstage : ∀ n, ∀ z, 0 ≤ finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 n z := by
    intro n
    induction n with
    | zero => intro z; simp [finiteStageValue_zero]
    | succ n ih =>
      intro z
      rw [finiteStageValue_succ, discountedBellmanStep_def]
      have ht := mdpStepExpect_nonneg h0 h1 ih z true
      have hf' := mdpStepExpect_nonneg h0 h1 ih z false
      split_ifs
      · positivity
      · exact le_min (by positivity) (add_nonneg (hf_nn z) (mul_nonneg halpha0 hf'))
  exact ge_of_tendsto (tendsto_finiteStageValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s)
    (Filter.Eventually.of_forall (fun n ↦ hstage n s))

theorem discountedValueFn_le_div (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s ≤ p / (1 - alpha) := by
  let dConst : ℕ → Bool := fun _ ↦ true
  have hd : ∀ z, isAdmissibleAction f p z (dConst z) := fun z ↦ isAdmissibleAction_true f p z
  have hle := discountedValueFn_le_discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0
    halpha1 dConst hd s
  have hsum := hasSum_discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 dConst hd s
  have hgeom : HasSum (fun n : ℕ ↦ alpha ^ n * p) (p / (1 - alpha)) := by
    convert (hasSum_geometric_of_lt_one halpha0 halpha1).mul_right p using 1
    ring
  have hle_sum : discountedPolicyValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 dConst hd s ≤
      p / (1 - alpha) := by
    refine hsum.tsum_eq.symm ▸ (hgeom.tsum_eq.symm ▸ hsum.summable.tsum_le_tsum ?_ hgeom.summable)
    intro n
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg halpha0 n)
    have hconst : ∀ X : ℕ → ℕ, epochCost f p (X n) (dConst (X n)) = p :=
      fun _ ↦ epochCost_true f p _
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
    exact le_rfl
  exact hle.trans hle_sum

end Papers.arxiv_2204_14123
