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

public import Papers.arxiv_2204_14123.DiscountedMdp
public import Papers.arxiv_2204_14123.ThresholdDefs
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Average-Cost Bellman Equation and Greedy Threshold Structure

This module formalizes the vanishing-discount average-cost Bellman equation and threshold structure
of greedy policies for the request-epoch MDP under $\mathrm{Bernoulli}(\lambda)$ arrivals
($\lambda \in (0, 1]$) from Section V and Appendices C and E of `arXiv:2204.14123v2`. All results
are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.relDiscountedValue`,
  `Papers.arxiv_2204_14123.relDiscountedValue_nonneg`,
  `Papers.arxiv_2204_14123.relDiscountedValue_le_p`,
  `Papers.arxiv_2204_14123.abs_relDiscountedValue_le_p`: relative discounted value function
  $h_\alpha(s) = C_\alpha(s) - C_\alpha(1)$ and its uniform bound $0 \le h_\alpha(s) \le p$
  ($s \ge 1$) from Appendix C.
* `Papers.arxiv_2204_14123.AvgBellmanEq`,
  `Papers.arxiv_2204_14123.exists_avgBellmanEq_subseq`,
  `Papers.arxiv_2204_14123.exists_avgBellmanEq`,
  `Papers.arxiv_2204_14123.avgOptGain`, `Papers.arxiv_2204_14123.avgRelValue`:
  Lemma 4 (`lemma:bellman_avg`, Eq. (12) / Eq. (20) and Appendix E), extracting the optimal
  average cost $g^*$ and relative value function $h(s)$ via an explicit subsequential limit as
  $\alpha \uparrow 1$.
* `Papers.arxiv_2204_14123.avgGreedyAction`, `Papers.arxiv_2204_14123.avgOptThreshold`,
  `Papers.arxiv_2204_14123.avgGreedyAction_eq_extendedThreshold`,
  `Papers.arxiv_2204_14123.avgOptThreshold_eq_some_of_p_le_f`,
  `Papers.arxiv_2204_14123.isCappedReactivePolicy_extendedThreshold_avgOptThreshold`:
  threshold structure of greedy average-cost actions and capped-reactive membership.

## Source correspondence

* Appendix C (`proof:Bellman_Avg_Cost`), Lemma 4 (`lemma:bellman_avg`, Eq. (20)), and Appendix E:
  `relDiscountedValue`, `relDiscountedValue_nonneg`, `relDiscountedValue_le_p`, `AvgBellmanEq`,
  `exists_avgBellmanEq_subseq`, `exists_avgBellmanEq`.
* Section V (`sec:monotone_optimal_policies`), Theorem 1 (`thm:exi_opt_avg_mdp`, Eq. (22)):
  `avgGreedyAction`, `avgOptThreshold`, `avgGreedyAction_eq_extendedThreshold`,
  `avgOptThreshold_eq_some_of_p_le_f`,
  `isCappedReactivePolicy_extendedThreshold_avgOptThreshold`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_14123

open BoundedContinuousFunction Filter
open scoped BigOperators

/-! ### Appendix C: Uniform Bounds on Relative Discounted Value Functions -/

/-- Relative discounted value function $h_\alpha(s) = C_\alpha(s) - C_\alpha(1)$
(Appendix C of `arXiv:2204.14123v2`). -/
noncomputable def relDiscountedValue (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) : ℝ :=
  discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s -
    discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 1

theorem relDiscountedValue_def (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s =
      discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s -
        discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 1 := by rfl

@[simp]
theorem relDiscountedValue_one (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) :
    relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 1 = 0 := by
  rw [relDiscountedValue_def, sub_self]

theorem relDiscountedValue_nonneg (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hf_mono : Monotone f)
    (hp : 0 ≤ p) (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) {s : ℕ} (hs : 1 ≤ s) :
    0 ≤ relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s := by
  rw [relDiscountedValue_def]
  exact sub_nonneg.mpr
    (discountedValueFn_monotone f p lam alpha h0 h1 hf_nn hf_mono hp halpha0 halpha1 hs)

private theorem relDiscountedValue_le_p_all (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hf_mono : Monotone f)
    (hp : 0 ≤ p) (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s ≤ p := by
  let V := discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1
  have hV_mono : Monotone V :=
    discountedValueFn_monotone f p lam alpha h0 h1 hf_nn hf_mono hp halpha0 halpha1
  have hEt : ∀ z, mdpStepExpect lam V z true = mdpStepExpect lam V 1 true := fun z ↦ by
    simp only [mdpStepExpect_def, ↓reduceIte]
  have hE1 : mdpStepExpect lam V 1 true ≤ mdpStepExpect lam V 1 false := by
    rw [mdpStepExpect_def, mdpStepExpect_def]
    refine (summable_geomWeight_mul h0 h1 V _).tsum_le_tsum (fun k ↦ ?_)
      (summable_geomWeight_mul h0 h1 V _)
    refine mul_le_mul_of_nonneg_left (hV_mono ?_)
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)
    simp only [↓reduceIte, Bool.false_eq_true]
    omega
  have hV1_ge : alpha * mdpStepExpect lam V 1 true ≤ V 1 := by
    have hbell := discountedValueFn_bellman f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 1
    rw [discountedBellmanStep_def] at hbell
    split_ifs at hbell with hpf
    · linarith
    · have h1' :
          alpha * mdpStepExpect lam V 1 true ≤ p + alpha * mdpStepExpect lam V 1 true := by
        linarith
      have h2' :
          alpha * mdpStepExpect lam V 1 true ≤ f 1 + alpha * mdpStepExpect lam V 1 false := by
        have := hf_nn 1
        have := mul_le_mul_of_nonneg_left hE1 halpha0
        linarith
      rw [hbell]
      exact le_min h1' h2'
  have hVs_le : V s ≤ p + alpha * mdpStepExpect lam V 1 true := by
    have hbell := discountedValueFn_bellman f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s
    rw [discountedBellmanStep_def, hEt s] at hbell
    split_ifs at hbell
    · linarith
    · rw [hbell]
      exact min_le_left _ _
  rw [relDiscountedValue_def]
  change V s - V 1 ≤ p
  linarith

theorem relDiscountedValue_le_p (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (_hf0 : f 0 = 0) (hf_nn : ∀ d, 0 ≤ f d)
    (hf_mono : Monotone f) (hp : 0 ≤ p) (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1)
    {s : ℕ} (_hs : 1 ≤ s) :
    relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s ≤ p :=
  relDiscountedValue_le_p_all f p lam alpha h0 h1 hf_nn hf_mono hp halpha0 halpha1 s

theorem abs_relDiscountedValue_le_p (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_nn : ∀ d, 0 ≤ f d)
    (hf_mono : Monotone f) (hp : 0 ≤ p) (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    |relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s| ≤ p := by
  refine abs_le.mpr ⟨?_, relDiscountedValue_le_p_all f p lam alpha h0 h1 hf_nn hf_mono hp halpha0
    halpha1 s⟩
  cases s with
  | zero =>
    let V := discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1
    have hEt0 : mdpStepExpect lam V 0 true = mdpStepExpect lam V 1 true := by
      simp only [mdpStepExpect_def, ↓reduceIte]
    have hEf0 : mdpStepExpect lam V 0 false = mdpStepExpect lam V 1 true := by
      simp only [mdpStepExpect_def, ↓reduceIte, Bool.false_eq_true]
    have hbell0 := discountedValueFn_bellman f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 0
    rw [discountedBellmanStep_def, hEt0, hEf0, hf0, zero_add] at hbell0
    have hV0_eq : V 0 = alpha * mdpStepExpect lam V 1 true := by
      split_ifs at hbell0 with hp0
      · have hpz : p = 0 := le_antisymm hp0 hp
        linarith
      · rw [hbell0]
        exact min_eq_right (by linarith)
    have hbell1 := discountedValueFn_bellman f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 1
    rw [discountedBellmanStep_def] at hbell1
    have hV1_le : V 1 ≤ p + alpha * mdpStepExpect lam V 1 true := by
      split_ifs at hbell1
      · linarith
      · rw [hbell1]
        exact min_le_left _ _
    rw [relDiscountedValue_def]
    change -p ≤ V 0 - V 1
    linarith
  | succ s =>
    have hnn := relDiscountedValue_nonneg f p lam alpha h0 h1 hf_nn hf_mono hp halpha0 halpha1
      (Nat.succ_pos s)
    linarith

theorem one_sub_alpha_mul_discountedValueFn_mem_Icc (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    (1 - alpha) * discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s ∈
      Set.Icc 0 p := by
  have h1a : 0 < 1 - alpha := sub_pos.mpr halpha1
  have hnn := discountedValueFn_nonneg f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s
  have hle := discountedValueFn_le_div f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s
  refine ⟨mul_nonneg h1a.le hnn, ?_⟩
  calc
    (1 - alpha) * discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s
        ≤ (1 - alpha) * (p / (1 - alpha)) := mul_le_mul_of_nonneg_left hle h1a.le
    _ = p := mul_div_cancel₀ p h1a.ne'

/-! ### Appendix C: Average-Cost Bellman Equation (Lemma 4) -/

/-- Average-cost Bellman optimality equation (Eq. (20) / Eq. (29) of `arXiv:2204.14123v2`) for
optimal gain `g : ℝ` and relative value function `h : ℕ → ℝ`. -/
def AvgBellmanEq (f : ℕ → ℝ) (p lam g : ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ s : ℕ,
    g + h s =
      if p ≤ f s then
        p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
      else
        min (p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1))
          (f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1))

theorem avgBellmanEq_iff (f : ℕ → ℝ) (p lam g : ℝ) (h : ℕ → ℝ) :
    AvgBellmanEq f p lam g h ↔
      ∀ s : ℕ,
        g + h s =
          if p ≤ f s then
            p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
          else
            min (p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1))
              (f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)) := by rfl

/-- Bounded continuous function on `ℕ` induced by a pointwise bound `∀ z, |h z| ≤ C`. -/
noncomputable def bddOfBound (h : ℕ → ℝ) (C : ℝ) (hbdd : ∀ z, |h z| ≤ C) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup h continuous_of_discreteTopology C
    (fun z ↦ by simpa [Real.norm_eq_abs] using hbdd z)

@[simp]
theorem bddOfBound_apply (h : ℕ → ℝ) (C : ℝ) (hbdd : ∀ z, |h z| ≤ C) (z : ℕ) :
    bddOfBound h C hbdd z = h z := by rfl

theorem avgBellmanEq_eq_mdpTransProb {f : ℕ → ℝ} {p lam g : ℝ} {h : ℕ → ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) :
    AvgBellmanEq f p lam g h ↔
      ∀ s : ℕ,
        g + h s =
          if p ≤ f s then
            p + ∑' z : ℕ, mdpTransProb f p lam s true z * h z
          else
            min (p + ∑' z : ℕ, mdpTransProb f p lam s true z * h z)
              (f s + ∑' z : ℕ, mdpTransProb f p lam s false z * h z) := by
  obtain ⟨C, hC⟩ := hbdd
  let hBdd := bddOfBound h C hC
  have htrue (s : ℕ) :
      (∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)) =
        ∑' z : ℕ, mdpTransProb f p lam s true z * h z := by
    have h1' := mdpStepExpect_eq_tsum_mdpTransProb (f := f) (p := p) h0 h1 hBdd
      (isAdmissibleAction_true f p s)
    rw [mdpStepExpect_def] at h1'
    simpa [hBdd] using h1'
  have hfalse (s : ℕ) (hfs : f s < p) :
      (∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)) =
        ∑' z : ℕ, mdpTransProb f p lam s false z * h z := by
    have h1' := mdpStepExpect_eq_tsum_mdpTransProb (f := f) (p := p) h0 h1 hBdd
      ((isAdmissibleAction_iff f p s false).2 (Or.inr hfs))
    rw [mdpStepExpect_def] at h1'
    simpa [hBdd] using h1'
  rw [avgBellmanEq_iff]
  refine forall_congr' (fun s ↦ ?_)
  by_cases hpf : p ≤ f s
  · simp [hpf, htrue s]
  · simp [hpf, htrue s, hfalse s (lt_of_not_ge hpf)]

private theorem mdpStepExpect_eq_tsum_sub_add {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (V : ℕ →ᵇ ℝ) (c : ℝ) (s : ℕ) (a : Bool) :
    mdpStepExpect lam V s a =
      (∑' k : ℕ, (1 - lam) ^ k * lam * (V ((if a then 0 else s) + k + 1) - c)) + c := by
  let gIdx : ℕ → ℕ := fun k ↦ (if a then 0 else s) + k + 1
  let W : ℕ →ᵇ ℝ := V - BoundedContinuousFunction.const ℕ c
  have hs1 : Summable (fun k : ℕ ↦ (1 - lam) ^ k * lam * (V (gIdx k) - c)) :=
    summable_geomWeight_mul h0 h1 W gIdx
  have hs2 : Summable (fun k : ℕ ↦ (1 - lam) ^ k * lam * c) :=
    summable_geomWeight_mul h0 h1 (BoundedContinuousFunction.const ℕ c) gIdx
  have hsum1 : ∑' k : ℕ, (1 - lam) ^ k * lam = 1 := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one (sub_nonneg.mpr h1) (sub_lt_self 1 h0),
      sub_sub_cancel, inv_mul_cancel₀ h0.ne']
  have hsum2 : (∑' k : ℕ, (1 - lam) ^ k * lam * c) = c := by
    rw [tsum_mul_right, hsum1, one_mul]
  have hadd := hs1.tsum_add hs2
  rw [hsum2] at hadd
  rw [mdpStepExpect_def, ← hadd]
  exact tsum_congr (fun k ↦ by dsimp [gIdx]; ring)

private theorem one_sub_alpha_add_relDiscountedValue_eq (f : ℕ → ℝ) (p lam alpha : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf_nn : ∀ d, 0 ≤ f d) (hp : 0 ≤ p)
    (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1) (s : ℕ) :
    (1 - alpha) * discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 1 +
        relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s =
      if p ≤ f s then
        p + alpha * ∑' k : ℕ, (1 - lam) ^ k * lam *
          relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 (k + 1)
      else
        min
          (p + alpha * ∑' k : ℕ, (1 - lam) ^ k * lam *
            relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 (k + 1))
          (f s + alpha * ∑' k : ℕ, (1 - lam) ^ k * lam *
            relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 (s + k + 1)) := by
  let V := discountedValueFn f p lam alpha h0 h1 hf_nn hp halpha0 halpha1
  have hbell := discountedValueFn_bellman f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s
  rw [discountedBellmanStep_def, mdpStepExpect_eq_tsum_sub_add h0 h1 V (V 1) s true,
    mdpStepExpect_eq_tsum_sub_add h0 h1 V (V 1) s false] at hbell
  have hlhs :
      (1 - alpha) * V 1 +
          relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 s =
        V s - alpha * V 1 := by
    rw [relDiscountedValue_def]
    change (1 - alpha) * V 1 + (V s - V 1) = V s - alpha * V 1
    ring
  rw [hlhs]
  by_cases hpf : p ≤ f s
  · simp only [hpf, ↓reduceIte] at hbell ⊢
    rw [hbell]
    simp only [relDiscountedValue_def, zero_add]
    ring
  · simp only [hpf, ↓reduceIte] at hbell ⊢
    have h1' :
        p + alpha * ((∑' k : ℕ, (1 - lam) ^ k * lam * (V (0 + k + 1) - V 1)) + V 1) =
          (p + alpha * ∑' k : ℕ, (1 - lam) ^ k * lam *
            relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 (k + 1)) +
          alpha * V 1 := by
      simp only [relDiscountedValue_def, zero_add]
      ring
    have h2' :
        f s + alpha * ((∑' k : ℕ, (1 - lam) ^ k * lam *
            (V ((if false = true then 0 else s) + k + 1) - V 1)) + V 1) =
          (f s + alpha * ∑' k : ℕ, (1 - lam) ^ k * lam *
            relDiscountedValue f p lam alpha h0 h1 hf_nn hp halpha0 halpha1 (s + k + 1)) +
          alpha * V 1 := by
      simp only [relDiscountedValue_def, Bool.false_eq_true, ↓reduceIte]
      ring
    rw [hbell, h1', h2', min_add_add_right, add_sub_cancel_right]

private theorem one_sub_inv_add_two_nonneg (n : ℕ) : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
  have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
  linarith

private theorem one_sub_inv_add_two_lt_one (n : ℕ) : 1 - 1 / ((n : ℝ) + 2) < 1 := by
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

/-- **Lemma 4 (`lemma:bellman_avg`, Appendix E explicit subsequence)**: Extraction of an optimal
average cost `gStar ∈ [0, p]`, bounded non-decreasing relative value function `h : ℕ → ℝ`, and
explicit discount-factor subsequence `α : ℕ → ℝ` (`0 ≤ α m < 1`, `α m → 1`) realizing `gStar`
and `h` as limits of `(1 - α m) * C_{α m}(1)` and `h_{α m}(s)` and satisfying
`AvgBellmanEq f p lam gStar h`. -/
theorem exists_avgBellmanEq_subseq (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    ∃ (gStar : ℝ) (h : ℕ → ℝ) (α : ℕ → ℝ) (hα : ∀ m, 0 ≤ α m ∧ α m < 1),
      gStar ∈ Set.Icc 0 p ∧
      h 1 = 0 ∧
      (∀ s, |h s| ≤ p) ∧
      (∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p) ∧
      Monotone h ∧
      Tendsto α atTop (nhds 1) ∧
      Tendsto (fun m ↦ (1 - α m) *
          discountedValueFn f p lam (α m) h0 h1
            (fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)) hp (hα m).1 (hα m).2 1)
        atTop (nhds gStar) ∧
      (∀ s, Tendsto (fun m ↦
          relDiscountedValue f p lam (α m) h0 h1
            (fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)) hp (hα m).1 (hα m).2 s)
        atTop (nhds (h s))) ∧
      AvgBellmanEq f p lam gStar h := by
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)
  let α₀ : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hα₀0 : ∀ n, 0 ≤ α₀ n := one_sub_inv_add_two_nonneg
  have hα₀1 : ∀ n, α₀ n < 1 := one_sub_inv_add_two_lt_one
  have hc1 : CompactSpace (Set.Icc (0 : ℝ) p) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc2 : CompactSpace (Set.Icc (-p) p) := isCompact_iff_compactSpace.mp isCompact_Icc
  let seq : ℕ → Set.Icc (0 : ℝ) p × (ℕ → Set.Icc (-p) p) := fun n ↦
    (⟨(1 - α₀ n) * discountedValueFn f p lam (α₀ n) h0 h1 hf_nn hp (hα₀0 n) (hα₀1 n) 1,
        one_sub_alpha_mul_discountedValueFn_mem_Icc f p lam (α₀ n) h0 h1 hf_nn hp
          (hα₀0 n) (hα₀1 n) 1⟩,
     fun s ↦ ⟨relDiscountedValue f p lam (α₀ n) h0 h1 hf_nn hp (hα₀0 n) (hα₀1 n) s,
        abs_le.mp (abs_relDiscountedValue_le_p f p lam (α₀ n) h0 h1 hf0 hf_nn hf_mono hp
          (hα₀0 n) (hα₀1 n) s)⟩)
  obtain ⟨⟨gSub, hSub⟩, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq seq
  let gStar : ℝ := gSub.1
  let h : ℕ → ℝ := fun s ↦ (hSub s).1
  let α : ℕ → ℝ := fun m ↦ α₀ (φ m)
  have hα : ∀ m, 0 ≤ α m ∧ α m < 1 := fun m ↦ ⟨hα₀0 (φ m), hα₀1 (φ m)⟩
  have hg_lim :
      Tendsto (fun m ↦ (1 - α m) *
          discountedValueFn f p lam (α m) h0 h1 hf_nn hp (hα m).1 (hα m).2 1)
        atTop (nhds gStar) :=
    (continuous_subtype_val.comp continuous_fst).tendsto (gSub, hSub) |>.comp hφ_lim
  have hh_lim :
      ∀ s, Tendsto (fun m ↦
          relDiscountedValue f p lam (α m) h0 h1 hf_nn hp (hα m).1 (hα m).2 s)
        atTop (nhds (h s)) := fun s ↦ by
    have hcont :
        Continuous (fun x : Set.Icc (0 : ℝ) p × (ℕ → Set.Icc (-p) p) ↦ (x.2 s).1) :=
      continuous_subtype_val.comp ((continuous_apply s).comp continuous_snd)
    exact (hcont.tendsto (gSub, hSub)).comp hφ_lim
  have hh_abs : ∀ s, |h s| ≤ p := fun s ↦ abs_le.mpr (hSub s).2
  have hh_one : h 1 = 0 := by
    have hconst :
        (fun m ↦ relDiscountedValue f p lam (α m) h0 h1 hf_nn hp
          (hα m).1 (hα m).2 1) = fun _ ↦ 0 :=
      funext (fun m ↦ relDiscountedValue_one f p lam (α m) h0 h1 hf_nn hp
        (hα m).1 (hα m).2)
    have h1' := hh_lim 1
    rw [hconst] at h1'
    exact tendsto_nhds_unique h1' tendsto_const_nhds
  have hh_mono : Monotone h := by
    intro s₁ s₂ hs
    refine le_of_tendsto_of_tendsto (hh_lim s₁) (hh_lim s₂)
      (Filter.Eventually.of_forall (fun m ↦ ?_))
    dsimp only
    rw [relDiscountedValue_def, relDiscountedValue_def]
    exact sub_le_sub_right
      (discountedValueFn_monotone f p lam (α m) h0 h1 hf_nn hf_mono hp
        (hα m).1 (hα m).2 hs) _
  have hh_pos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p := fun s hs ↦
    ⟨hh_one ▸ hh_mono hs, (abs_le.mp (hh_abs s)).2⟩
  have hα_lim : Tendsto α atTop (nhds 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hadd
    have h1' : Tendsto α₀ atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hinv
    rw [sub_zero] at h1'
    exact h1'.comp hφ_mono.tendsto_atTop
  have htsum_lim : ∀ gIdx : ℕ → ℕ,
      Tendsto (fun m ↦ ∑' k : ℕ, (1 - lam) ^ k * lam *
          relDiscountedValue f p lam (α m) h0 h1 hf_nn hp (hα m).1 (hα m).2 (gIdx k))
        atTop (nhds (∑' k : ℕ, (1 - lam) ^ k * lam * h (gIdx k))) := by
    intro gIdx
    refine tendsto_tsum_of_dominated_convergence
      ((summable_geomWeight_mul h0 h1 (BoundedContinuousFunction.const ℕ p) gIdx).norm)
      (fun k ↦ tendsto_const_nhds.mul (hh_lim (gIdx k)))
      (Filter.Eventually.of_forall (fun m k ↦ ?_))
    have hw : 0 ≤ (1 - lam) ^ k * lam := mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    conv_rhs => rw [abs_mul, abs_of_nonneg hw, BoundedContinuousFunction.const_apply]
    exact mul_le_mul_of_nonneg_left
      ((abs_relDiscountedValue_le_p f p lam (α m) h0 h1 hf0 hf_nn hf_mono hp
        (hα m).1 (hα m).2 (gIdx k)).trans (le_abs_self p)) hw
  refine ⟨gStar, h, α, hα, gSub.2, hh_one, hh_abs, hh_pos, hh_mono, hα_lim, hg_lim, hh_lim, ?_⟩
  rw [avgBellmanEq_iff]
  intro s
  have hlhs :
      Tendsto (fun m ↦
          (1 - α m) * discountedValueFn f p lam (α m) h0 h1 hf_nn hp
            (hα m).1 (hα m).2 1 +
          relDiscountedValue f p lam (α m) h0 h1 hf_nn hp (hα m).1 (hα m).2 s)
        atTop (nhds (gStar + h s)) :=
    hg_lim.add (hh_lim s)
  have htrue :
      Tendsto (fun m ↦
          p + α m * ∑' k : ℕ, (1 - lam) ^ k * lam *
            relDiscountedValue f p lam (α m) h0 h1 hf_nn hp (hα m).1 (hα m).2 (k + 1))
        atTop (nhds (p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1))) := by
    have h' := (tendsto_const_nhds (x := p)).add (hα_lim.mul (htsum_lim (fun k ↦ k + 1)))
    simpa only [one_mul] using h'
  have hfalse :
      Tendsto (fun m ↦
          f s + α m * ∑' k : ℕ, (1 - lam) ^ k * lam *
            relDiscountedValue f p lam (α m) h0 h1 hf_nn hp
              (hα m).1 (hα m).2 (s + k + 1))
        atTop (nhds (f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1))) := by
    have h' := (tendsto_const_nhds (x := f s)).add (hα_lim.mul (htsum_lim (fun k ↦ s + k + 1)))
    simpa only [one_mul] using h'
  have heq :
      (fun m ↦
        (1 - α m) * discountedValueFn f p lam (α m) h0 h1 hf_nn hp
          (hα m).1 (hα m).2 1 +
        relDiscountedValue f p lam (α m) h0 h1 hf_nn hp (hα m).1 (hα m).2 s) =
      fun m ↦
        if p ≤ f s then
          p + α m * ∑' k : ℕ, (1 - lam) ^ k * lam *
            relDiscountedValue f p lam (α m) h0 h1 hf_nn hp (hα m).1 (hα m).2 (k + 1)
        else
          min
            (p + α m * ∑' k : ℕ, (1 - lam) ^ k * lam *
              relDiscountedValue f p lam (α m) h0 h1 hf_nn hp (hα m).1 (hα m).2 (k + 1))
            (f s + α m * ∑' k : ℕ, (1 - lam) ^ k * lam *
              relDiscountedValue f p lam (α m) h0 h1 hf_nn hp
                (hα m).1 (hα m).2 (s + k + 1)) :=
    funext (fun m ↦ one_sub_alpha_add_relDiscountedValue_eq f p lam (α m) h0 h1 hf_nn hp
      (hα m).1 (hα m).2 s)
  rw [heq] at hlhs
  by_cases hpf : p ≤ f s
  · simp only [hpf, ↓reduceIte] at hlhs ⊢
    exact tendsto_nhds_unique hlhs htrue
  · simp only [hpf, ↓reduceIte] at hlhs ⊢
    exact tendsto_nhds_unique hlhs (htrue.min hfalse)

/-- **Lemma 4 (`lemma:bellman_avg`, Eq. (12) / Eq. (20))**: Extraction of an optimal average cost
$g^* \in [0, p]$ and bounded non-decreasing relative value function $h : \mathbb{N} \to \mathbb{R}$
satisfying `AvgBellmanEq f p lam gStar h` via a subsequential limit as $\alpha \uparrow 1$. -/
theorem exists_avgBellmanEq (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    ∃ (gStar : ℝ) (h : ℕ → ℝ),
      gStar ∈ Set.Icc 0 p ∧
      h 1 = 0 ∧
      (∀ s, |h s| ≤ p) ∧
      (∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p) ∧
      Monotone h ∧
      AvgBellmanEq f p lam gStar h := by
  obtain ⟨gStar, h, _, _, hg, hh1, hhabs, hhpos, hhmono, _, _, _, hbell⟩ :=
    exists_avgBellmanEq_subseq f p lam h0 h1 hf0 hf_mono hp
  exact ⟨gStar, h, hg, hh1, hhabs, hhpos, hhmono, hbell⟩

/-- Canonical optimal long-term average cost $g^*$ extracted from Lemma 4
(`exists_avgBellmanEq`). -/
noncomputable def avgOptGain (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) : ℝ :=
  Classical.choose (exists_avgBellmanEq f p lam h0 h1 hf0 hf_mono hp)

/-- Canonical average-cost relative value function $h : \mathbb{N} \to \mathbb{R}$ extracted from
Lemma 4 (`exists_avgBellmanEq`). -/
noncomputable def avgRelValue (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) : ℕ → ℝ :=
  Classical.choose (Classical.choose_spec (exists_avgBellmanEq f p lam h0 h1 hf0 hf_mono hp))

theorem avgOptGain_mem_Icc (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    avgOptGain f p lam h0 h1 hf0 hf_mono hp ∈ Set.Icc 0 p :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_avgBellmanEq f p lam h0 h1 hf0 hf_mono hp))).1

theorem avgRelValue_one (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    avgRelValue f p lam h0 h1 hf0 hf_mono hp 1 = 0 :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_avgBellmanEq f p lam h0 h1 hf0 hf_mono hp))).2.1

theorem abs_avgRelValue_le_p (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) (s : ℕ) :
    |avgRelValue f p lam h0 h1 hf0 hf_mono hp s| ≤ p :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_avgBellmanEq f p lam h0 h1 hf0 hf_mono hp))).2.2.1 s

theorem avgRelValue_mem_Icc (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    {s : ℕ} (hs : 1 ≤ s) :
    avgRelValue f p lam h0 h1 hf0 hf_mono hp s ∈ Set.Icc 0 p :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_avgBellmanEq f p lam h0 h1 hf0 hf_mono hp))).2.2.2.1 s hs

theorem avgRelValue_monotone (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    Monotone (avgRelValue f p lam h0 h1 hf0 hf_mono hp) :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_avgBellmanEq f p lam h0 h1 hf0 hf_mono hp))).2.2.2.2.1

theorem avgBellmanEq_avgOptGain_avgRelValue (f : ℕ → ℝ) (p lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    AvgBellmanEq f p lam
      (avgOptGain f p lam h0 h1 hf0 hf_mono hp)
      (avgRelValue f p lam h0 h1 hf0 hf_mono hp) :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_avgBellmanEq f p lam h0 h1 hf0 hf_mono hp))).2.2.2.2.2

/-! ### Section V: Threshold Structure of Average-Cost Greedy Policies -/

/-- Greedy stationary action at AoI state `s` for average-cost relative value function `h`. -/
noncomputable def avgGreedyAction (f : ℕ → ℝ) (p lam : ℝ) (h : ℕ → ℝ) (s : ℕ) : Bool := by
  classical
  exact decide
    (p ≤ f s ∨
      p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1) ≤
        f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1))

theorem isAdmissibleAction_avgGreedyAction (f : ℕ → ℝ) (p lam : ℝ) (h : ℕ → ℝ) (s : ℕ) :
    isAdmissibleAction f p s (avgGreedyAction f p lam h s) := by
  classical
  rw [isAdmissibleAction_iff]
  by_cases hpf : p ≤ f s
  · left
    simp [avgGreedyAction, hpf]
  · right
    exact lt_of_not_ge hpf

private theorem tsum_geomWeight_true_le_false {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    {h : ℕ → ℝ} (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) (hmono : Monotone h) (s : ℕ) :
    (∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)) ≤
      ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1) := by
  obtain ⟨C, hC⟩ := hbdd
  let hBdd := bddOfBound h C hC
  refine (summable_geomWeight_mul h0 h1 hBdd (fun k ↦ k + 1)).tsum_le_tsum (fun k ↦ ?_)
    (summable_geomWeight_mul h0 h1 hBdd (fun k ↦ s + k + 1))
  exact mul_le_mul_of_nonneg_left (hmono (by omega))
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)

private theorem tsum_geomWeight_false_mono {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    {h : ℕ → ℝ} (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) (hmono : Monotone h) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    (∑' k : ℕ, (1 - lam) ^ k * lam * h (s₁ + k + 1)) ≤
      ∑' k : ℕ, (1 - lam) ^ k * lam * h (s₂ + k + 1) := by
  obtain ⟨C, hC⟩ := hbdd
  let hBdd := bddOfBound h C hC
  refine (summable_geomWeight_mul h0 h1 hBdd (fun k ↦ s₁ + k + 1)).tsum_le_tsum (fun k ↦ ?_)
    (summable_geomWeight_mul h0 h1 hBdd (fun k ↦ s₂ + k + 1))
  exact mul_le_mul_of_nonneg_left (hmono (by omega))
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr h1) k) h0.le)

theorem avgGreedyAction_eq_true_iff {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    {h : ℕ → ℝ} (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) (hmono : Monotone h) (s : ℕ) :
    avgGreedyAction f p lam h s = true ↔
      p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1) ≤
        f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1) := by
  classical
  simp only [avgGreedyAction, decide_eq_true_eq]
  constructor
  · rintro (hpf | hle)
    · exact add_le_add hpf (tsum_geomWeight_true_le_false h0 h1 hbdd hmono s)
    · exact hle
  · exact Or.inr

theorem avgBellmanEq_le_of_admissible {f : ℕ → ℝ} {p lam gStar : ℝ} {h : ℕ → ℝ}
    (hbell : AvgBellmanEq f p lam gStar h) (s : ℕ) {a : Bool}
    (ha : isAdmissibleAction f p s a) :
    gStar + h s ≤
      epochCost f p s a +
        (if a then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
         else ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)) := by
  have hs := (avgBellmanEq_iff f p lam gStar h).1 hbell s
  rw [hs]
  cases a
  · have hfs : f s < p := by simpa [isAdmissibleAction_iff] using ha
    have hnot : ¬ (p ≤ f s) := not_le_of_gt hfs
    simp only [hnot, ↓reduceIte, epochCost_false, Bool.false_eq_true]
    exact min_le_right _ _
  · simp only [epochCost_true, ↓reduceIte]
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _

theorem avgBellmanEq_eq_avgGreedyAction {f : ℕ → ℝ} {p lam gStar : ℝ} {h : ℕ → ℝ}
    (hbell : AvgBellmanEq f p lam gStar h) (s : ℕ) :
    gStar + h s =
      epochCost f p s (avgGreedyAction f p lam h s) +
        (if avgGreedyAction f p lam h s then ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)
         else ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)) := by
  classical
  have hs := (avgBellmanEq_iff f p lam gStar h).1 hbell s
  rw [hs]
  by_cases hpf : p ≤ f s
  · have ha : avgGreedyAction f p lam h s = true := by simp [avgGreedyAction, hpf]
    simp [hpf, ha]
  · by_cases hle :
        p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1) ≤
          f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1)
    · have ha : avgGreedyAction f p lam h s = true := by simp [avgGreedyAction, hle]
      simp [hpf, ha, min_eq_left hle]
    · have ha : avgGreedyAction f p lam h s = false := by
        simp only [avgGreedyAction, decide_eq_false_iff_not, not_or]
        exact ⟨hpf, hle⟩
      have hgt :
          f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1) ≤
            p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1) :=
        (lt_of_not_ge hle).le
      simp [hpf, ha, min_eq_right hgt]

/-- Optimal extended threshold `Option ℕ` extracted from average-cost relative value function `h`
(`some tau` with `1 ≤ tau`, or `none` when waiting is strictly optimal at all `s ≥ 1`). -/
noncomputable def avgOptThreshold (f : ℕ → ℝ) (p lam : ℝ) (h : ℕ → ℝ) : Option ℕ := by
  classical
  exact if hEx : ∃ s : ℕ, 1 ≤ s ∧
      p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1) ≤
        f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1) then
    some (Nat.find hEx)
  else
    none

theorem avgOptThreshold_pos (f : ℕ → ℝ) (p lam : ℝ) (h : ℕ → ℝ)
    {k : ℕ} (hk : avgOptThreshold f p lam h = some k) : 1 ≤ k := by
  classical
  rw [avgOptThreshold] at hk
  split_ifs at hk with hEx
  · cases hk
    exact (Nat.find_spec hEx).1

theorem avgGreedyAction_eq_extendedThreshold {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf_mono : Monotone f) {h : ℕ → ℝ} (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) (hmono : Monotone h)
    {s : ℕ} (hs : 1 ≤ s) :
    avgGreedyAction f p lam h s =
      match avgOptThreshold f p lam h with
      | some tau => decide (tau ≤ s)
      | none => false := by
  classical
  rw [avgOptThreshold]
  split_ifs with hEx
  · apply Bool.eq_iff_iff.2
    rw [avgGreedyAction_eq_true_iff h0 h1 hbdd hmono s, decide_eq_true_eq]
    constructor
    · intro hle
      exact Nat.find_le ⟨hs, hle⟩
    · intro htau
      have hspec := (Nat.find_spec hEx).2
      have hf' := hf_mono htau
      have hts := tsum_geomWeight_false_mono h0 h1 hbdd hmono htau
      linarith
  · rw [Bool.eq_false_iff, ne_eq, avgGreedyAction_eq_true_iff h0 h1 hbdd hmono s]
    intro hle
    exact hEx ⟨s, hs, hle⟩

theorem avgOptThreshold_eq_some_of_p_le_f {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf_mono : Monotone f) {h : ℕ → ℝ} (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) (hmono : Monotone h)
    (h_reach : ∃ d : ℕ, p ≤ f d) :
    ∃ tau : ℕ,
      avgOptThreshold f p lam h = some tau ∧
      1 ≤ tau ∧
      tau ≤ max 1 (deltaStar f p h_reach) := by
  classical
  let d₀ := max 1 (deltaStar f p h_reach)
  have hd1 : 1 ≤ d₀ := le_max_left _ _
  have hdp : p ≤ f d₀ := (p_le_f_deltaStar f p h_reach).trans (hf_mono (le_max_right _ _))
  have hts :
      (∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1)) ≤
        ∑' k : ℕ, (1 - lam) ^ k * lam * h (d₀ + k + 1) :=
    tsum_geomWeight_true_le_false h0 h1 hbdd hmono d₀
  have hEx : ∃ s : ℕ, 1 ≤ s ∧
      p + ∑' k : ℕ, (1 - lam) ^ k * lam * h (k + 1) ≤
        f s + ∑' k : ℕ, (1 - lam) ^ k * lam * h (s + k + 1) :=
    ⟨d₀, hd1, add_le_add hdp hts⟩
  refine ⟨Nat.find hEx, ?_, (Nat.find_spec hEx).1, Nat.find_le ⟨hd1, add_le_add hdp hts⟩⟩
  rw [avgOptThreshold, dite_eq_left hEx]

/-- Pre-decision AoI at any request epoch `r j` (`j ≥ 1`) is at least `1`. -/
theorem one_le_preAoi_r (u : ℕ → Bool) (req : RequestStream) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ preAoi u (req.r j) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (req.one_le_r hj)
  rw [ht]
  exact preAoi_pos u t

theorem isCappedReactivePolicy_extendedThreshold_avgOptThreshold
    {f : ℕ → ℝ} {p lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p)
    {h : ℕ → ℝ} (hbdd : ∃ C : ℝ, ∀ z, |h z| ≤ C) (hmono : Monotone h) :
    IsCappedReactivePolicy f p (extendedThresholdPolicy (avgOptThreshold f p lam h)) := by
  classical
  rw [avgOptThreshold]
  split_ifs with hEx
  · rw [isCappedReactivePolicy_iff]
    intro req
    rw [extendedThresholdPolicy_apply, extendedThresholdSchedule_some]
    by_cases hp0 : p = 0
    · subst hp0
      have hts := tsum_geomWeight_true_le_false h0 h1 hbdd hmono 1
      have hf1 : 0 ≤ f 1 := hf0 ▸ hf_mono (Nat.zero_le 1)
      have hle1 : Nat.find hEx ≤ 1 := Nat.find_le ⟨le_rfl, by linarith⟩
      have hge1 : 1 ≤ Nat.find hEx := (Nat.find_spec hEx).1
      have heq1 : Nat.find hEx = 1 := by omega
      rw [heq1, isCappedReactiveSchedule_iff]
      refine ⟨isReactiveSchedule_thresholdSchedule 1 req, fun j hj _ ↦ ?_⟩
      rw [thresholdSchedule_r req hj, decide_eq_true_eq]
      exact one_le_preAoi_r _ req hj
    · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      refine isCappedReactiveSchedule_thresholdSchedule_of_imp (fun d hdp ↦ ?_) req
      rcases Nat.eq_zero_or_pos d with rfl | hd1
      · linarith
      · have hts := tsum_geomWeight_true_le_false h0 h1 hbdd hmono d
        exact Nat.find_le ⟨hd1, add_le_add hdp hts⟩
  · refine isCappedReactivePolicy_extendedThresholdPolicy_none (fun d ↦ ?_)
    rcases Nat.eq_zero_or_pos d with rfl | hd1
    · rw [hf0]
      by_contra hp0
      have hpz : p = 0 := le_antisymm (le_of_not_gt hp0) hp
      have hts := tsum_geomWeight_true_le_false h0 h1 hbdd hmono 1
      have hf1 : 0 ≤ f 1 := hf0 ▸ hf_mono (Nat.zero_le 1)
      exact hEx ⟨1, le_rfl, by linarith⟩
    · by_contra hge
      have hdp : p ≤ f d := le_of_not_gt hge
      have hts := tsum_geomWeight_true_le_false h0 h1 hbdd hmono d
      exact hEx ⟨d, hd1, add_le_add hdp hts⟩

end Papers.arxiv_2204_14123
