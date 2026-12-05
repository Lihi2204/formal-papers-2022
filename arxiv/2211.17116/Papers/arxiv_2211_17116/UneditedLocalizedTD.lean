module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng
   Lin, Zaiwei Chen, Adam Wierman, "Global Convergence of Localized Policy Iteration in
   Networked Multi-Agent Reinforcement Learning", arXiv:2211.17116 (v1),
   https://arxiv.org/abs/2211.17116. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17116.SampleComplexity

import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Unedited TD(0) Update and Prefix-Expectation Recurrence Infrastructure

This module formalizes the unedited $\beta$-hop Localized TD(0) update from Line 4 of
 (`0-main.tex:665`, where $\hat{r}_i(t)$ is indexed by the destination
state rather than $t - 1$), together with i.i.d. finite-prefix expectation decoupling identities
for constant-kernel `markovChainLaw`s and the $O(1 / (t + t_0))$ polynomial step-size recurrence
used by the genuine-carrier TD(0) and sample-complexity counterexamples in
`README.md#formalization-notes`, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.bernBoolPMF`, `Papers.arxiv_2211_17116.connected_top_fin2`,
  `Papers.arxiv_2211_17116.hasExplorativeBasePolicy_of_uniform_trans`: Boolean Bernoulli PMF
  and uniform-transition primitivity witness on `Fin 2`.
* `Papers.arxiv_2211_17116.iidPrefixWeight`, `Papers.arxiv_2211_17116.iidPrefixExpect`,
  `Papers.arxiv_2211_17116.iidPrefixExpect_mul_of_indep`,
  `Papers.arxiv_2211_17116.iidPrefixExpect_eval_eq_sum`,
  `Papers.arxiv_2211_17116.markovChainLaw_real_prefix_set_eq_iid`: exact prefix-expectation
  and Markov-chain law bridge for constant-kernel finite Markov chains.
* `Papers.arxiv_2211_17116.td_seq_le_div_of_rec`: $O(1 / (t + t_0))$ contraction recurrence.
* `Papers.arxiv_2211_17116.NetworkMDP.uneditedBetaHopTDStep`,
  `Papers.arxiv_2211_17116.NetworkMDP.uneditedBetaHopTDValueIter`,
  `Papers.arxiv_2211_17116.NetworkMDP.uneditedBetaHopTD`: the unedited TD(0) iteration
  matching `0-main.tex:665`.
-/

public section

namespace Papers.arxiv_2211_17116

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

section BernoulliAndUniformHelpers

/-- Bernoulli `PMF Bool` with probability `p ∈ [0, 1]` on `true`. -/
noncomputable def bernBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  (show IsProbDist (fun b : Bool ↦ if b then p else 1 - p) from
    ⟨fun b ↦ by cases b <;> simp <;> linarith, by simp⟩).toPMF

@[simp]
lemma bernBoolPMF_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    (bernBoolPMF p hp0 hp1 b).toReal = if b then p else 1 - p :=
  IsProbDist.toReal_toPMF_apply _ b

lemma pmfShannonEntropyReal_uniform_bool :
    pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log 2 := by
  have h := (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl
  simpa using h

lemma toReal_uniformFintype_bool (b : Bool) :
    (PMF.uniformFintype Bool b).toReal = 1 / 2 := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool]
  norm_num

lemma connected_top_fin2 : (⊤ : SimpleGraph (Fin 2)).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w ↦ ?_⟩
  fin_cases w
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by simp)

/-- Any 2-agent Boolean `NetworkMDP` with uniform transition kernel satisfies `as:MC`. -/
lemma hasExplorativeBasePolicy_of_uniform_trans {G : SimpleGraph (Fin 2)}
    (M : NetworkMDP (Fin 2) G (fun _ ↦ Bool) (fun _ ↦ Bool))
    (htrans : ∀ (i : Fin 2) (s : Fin 2 → Bool) (a : Bool),
      M.trans i s a = PMF.uniformFintype Bool) :
    HasExplorativeBasePolicy M := by
  classical
  let ζb := uniformPolicy (Fin 2) (fun _ ↦ Bool) (fun _ ↦ Bool)
  refine ⟨ζb, (M.isStochasticMatrix_inducedTransMat ζb).nonneg, 1, Nat.one_pos, fun s s' ↦ ?_⟩
  rw [pow_one, M.inducedTransMat_apply_eq_sum ζb s s']
  have hterm : ∀ a : JointAction (fun _ : Fin 2 ↦ Bool),
      (jointPolicyDist ζb s a).toReal * (M.globalTrans s a s').toReal = 1 / 16 := fun a ↦ by
    rw [toReal_jointPolicyDist_apply, Fin.prod_univ_two, M.toReal_globalTrans_apply,
      Fin.prod_univ_two]
    dsimp only [ζb]
    simp only [uniformPolicy_apply, toReal_uniformFintype_bool, htrans]
    norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  norm_num

end BernoulliAndUniformHelpers

section IIDPrefixExpectation

/-- Product probability weight of a finite prefix `w : Fin (T + 1) → Z` under i.i.d. draws `q`. -/
noncomputable def iidPrefixWeight {Z : Type*} (q : PMF Z) {T : ℕ}
    (w : Fin (T + 1) → Z) : ℝ :=
  ∏ t : Fin (T + 1), (q (w t)).toReal

lemma iidPrefixWeight_def {Z : Type*} (q : PMF Z) {T : ℕ}
    (w : Fin (T + 1) → Z) :
    iidPrefixWeight q w = ∏ t : Fin (T + 1), (q (w t)).toReal := by rfl

lemma iidPrefixWeight_nonneg {Z : Type*} (q : PMF Z) {T : ℕ}
    (w : Fin (T + 1) → Z) : 0 ≤ iidPrefixWeight q w :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

private lemma iidPrefixWeight_insertNth {Z : Type*} (q : PMF Z) {T : ℕ}
    (t : Fin (T + 1)) (z : Z) (w' : Fin T → Z) :
    iidPrefixWeight q (Fin.insertNth t z w') = (q z).toReal * ∏ s : Fin T, (q (w' s)).toReal := by
  rw [iidPrefixWeight_def]
  have hprod := Fin.prod_univ_succAbove
    (fun i : Fin (T + 1) ↦ (q (Fin.insertNth (α := fun _ ↦ Z) t z w' i)).toReal) t
  simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hprod

lemma sum_iidPrefixWeight_eq_one {Z : Type*} [Fintype Z] (q : PMF Z) (T : ℕ) :
    ∑ w : Fin (T + 1) → Z, iidPrefixWeight q w = 1 := by
  induction T with
  | zero =>
    have heq : (∑ w : Fin 1 → Z, iidPrefixWeight q w) = ∑ z : Z, (q z).toReal :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Z) _ _ fun w ↦ by
        rw [iidPrefixWeight_def, Fin.prod_univ_one]
        rfl
    rw [heq, PMF.sum_toReal_eq_one]
  | succ T ih =>
    have heq : (∑ w : Fin (T + 2) → Z, iidPrefixWeight q w) =
        ∑ p : Z × (Fin (T + 1) → Z), (q p.1).toReal * iidPrefixWeight q p.2 :=
      (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin (T + 2) ↦ Z) 0) _ _ fun p ↦ by
        rw [Fin.insertNthEquiv_apply, iidPrefixWeight_insertNth]
        rfl).symm
    rw [heq, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ih, mul_one, PMF.sum_toReal_eq_one]

/-- Expectation of `f` over i.i.d. `(T + 1)`-step prefixes drawn from `q`. -/
noncomputable def iidPrefixExpect {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ}
    (f : (Fin (T + 1) → Z) → ℝ) : ℝ :=
  ∑ w : Fin (T + 1) → Z, iidPrefixWeight q w * f w

lemma iidPrefixExpect_def {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ}
    (f : (Fin (T + 1) → Z) → ℝ) :
    iidPrefixExpect q f = ∑ w : Fin (T + 1) → Z, iidPrefixWeight q w * f w := by rfl

lemma iidPrefixExpect_const {Z : Type*} [Fintype Z] (q : PMF Z) (T : ℕ) (c : ℝ) :
    iidPrefixExpect q (fun _ : Fin (T + 1) → Z ↦ c) = c := by
  rw [iidPrefixExpect_def, ← Finset.sum_mul, sum_iidPrefixWeight_eq_one, one_mul]

lemma iidPrefixExpect_add {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ}
    (f g : (Fin (T + 1) → Z) → ℝ) :
    iidPrefixExpect q (fun w ↦ f w + g w) = iidPrefixExpect q f + iidPrefixExpect q g := by
  simp only [iidPrefixExpect_def, mul_add, Finset.sum_add_distrib]

lemma iidPrefixExpect_sub {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ}
    (f g : (Fin (T + 1) → Z) → ℝ) :
    iidPrefixExpect q (fun w ↦ f w - g w) = iidPrefixExpect q f - iidPrefixExpect q g := by
  simp only [iidPrefixExpect_def, mul_sub, Finset.sum_sub_distrib]

lemma iidPrefixExpect_smul {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ} (c : ℝ)
    (f : (Fin (T + 1) → Z) → ℝ) :
    iidPrefixExpect q (fun w ↦ c * f w) = c * iidPrefixExpect q f := by
  simp only [iidPrefixExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma iidPrefixExpect_sum {Z ι : Type*} [Fintype Z] (q : PMF Z) {T : ℕ} (s : Finset ι)
    (f : ι → (Fin (T + 1) → Z) → ℝ) :
    iidPrefixExpect q (fun w ↦ ∑ x ∈ s, f x w) = ∑ x ∈ s, iidPrefixExpect q (f x) := by
  simp only [iidPrefixExpect_def, Finset.mul_sum]
  exact Finset.sum_comm

lemma iidPrefixExpect_nonneg {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ}
    {f : (Fin (T + 1) → Z) → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ iidPrefixExpect q f :=
  Finset.sum_nonneg fun w _ ↦ mul_nonneg (iidPrefixWeight_nonneg q w) (hf w)

lemma iidPrefixExpect_le {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ}
    {f g : (Fin (T + 1) → Z) → ℝ} (hfg : ∀ w, f w ≤ g w) :
    iidPrefixExpect q f ≤ iidPrefixExpect q g :=
  Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hfg w) (iidPrefixWeight_nonneg q w)

/-- Product expectation factorization when `g` does not depend on coordinate `t`. -/
theorem iidPrefixExpect_mul_of_indep {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ}
    (t : Fin (T + 1)) (h : Z → ℝ) (g : (Fin (T + 1) → Z) → ℝ)
    (hg : ∀ w₁ w₂ : Fin (T + 1) → Z, (∀ k : Fin (T + 1), k ≠ t → w₁ k = w₂ k) → g w₁ = g w₂) :
    iidPrefixExpect q (fun w ↦ h (w t) * g w) =
      (∑ z : Z, (q z).toReal * h z) * iidPrefixExpect q g := by
  have : Nonempty Z := q.support_nonempty.nonempty
  let z₀ : Z := Classical.arbitrary Z
  have hg_indep : ∀ (z : Z) (w' : Fin T → Z),
      g (Fin.insertNth t z w') = g (Fin.insertNth t z₀ w') :=
    fun z w' ↦ hg _ _ fun k hk ↦ by
      obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hk
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have h1 : iidPrefixExpect q (fun w ↦ h (w t) * g w) =
      ∑ p : Z × (Fin T → Z),
        (q p.1).toReal * (∏ s : Fin T, (q (p.2 s)).toReal) *
          (h p.1 * g (Fin.insertNth t z₀ p.2)) := by
    rw [iidPrefixExpect_def]
    exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin (T + 1) ↦ Z) t) _ _ fun p ↦ by
      rw [Fin.insertNthEquiv_apply, iidPrefixWeight_insertNth, Fin.insertNth_apply_same,
        hg_indep p.1 p.2]).symm
  have h2 : iidPrefixExpect q g =
      ∑ p : Z × (Fin T → Z),
        (q p.1).toReal * (∏ s : Fin T, (q (p.2 s)).toReal) * g (Fin.insertNth t z₀ p.2) := by
    rw [iidPrefixExpect_def]
    exact (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ : Fin (T + 1) ↦ Z) t) _ _ fun p ↦ by
      rw [Fin.insertNthEquiv_apply, iidPrefixWeight_insertNth, hg_indep p.1 p.2]).symm
  rw [h1, h2, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hlhs : (∑ z : Z, ∑ w' : Fin T → Z,
        (q z).toReal * (∏ s : Fin T, (q (w' s)).toReal) * (h z * g (Fin.insertNth t z₀ w'))) =
      (∑ z : Z, (q z).toReal * h z) *
        ∑ w' : Fin T → Z, (∏ s : Fin T, (q (w' s)).toReal) * g (Fin.insertNth t z₀ w') := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w' _ ↦ by ring
  have hrhs : (∑ z : Z, ∑ w' : Fin T → Z,
        (q z).toReal * (∏ s : Fin T, (q (w' s)).toReal) * g (Fin.insertNth t z₀ w')) =
      (∑ w' : Fin T → Z, (∏ s : Fin T, (q (w' s)).toReal) * g (Fin.insertNth t z₀ w')) := by
    calc (∑ z : Z, ∑ w' : Fin T → Z,
          (q z).toReal * (∏ s : Fin T, (q (w' s)).toReal) * g (Fin.insertNth t z₀ w'))
        = ∑ z : Z, (q z).toReal *
            ∑ w' : Fin T → Z, (∏ s : Fin T, (q (w' s)).toReal) * g (Fin.insertNth t z₀ w') := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun w' _ ↦ by ring
      _ = (∑ z : Z, (q z).toReal) *
            ∑ w' : Fin T → Z, (∏ s : Fin T, (q (w' s)).toReal) * g (Fin.insertNth t z₀ w') := by
          rw [← Finset.sum_mul]
      _ = ∑ w' : Fin T → Z, (∏ s : Fin T, (q (w' s)).toReal) * g (Fin.insertNth t z₀ w') := by
          rw [PMF.sum_toReal_eq_one, one_mul]
  rw [hlhs, hrhs]

/-- Marginalization over coordinate `t` when `F` is independent of `w t`. -/
theorem iidPrefixExpect_eval_eq_sum {Z : Type*} [Fintype Z] (q : PMF Z) {T : ℕ}
    (t : Fin (T + 1)) (F : Z → (Fin (T + 1) → Z) → ℝ)
    (hF : ∀ z w₁ w₂, (∀ k : Fin (T + 1), k ≠ t → w₁ k = w₂ k) → F z w₁ = F z w₂) :
    iidPrefixExpect q (fun w ↦ F (w t) w) = ∑ z : Z, (q z).toReal * iidPrefixExpect q (F z) := by
  classical
  have hrew : (fun w : Fin (T + 1) → Z ↦ F (w t) w) =
      fun w ↦ ∑ z : Z, (if w t = z then (1 : ℝ) else 0) * F z w := by
    ext w
    rw [Finset.sum_eq_single (w t)]
    · simp
    · intro z _ hz
      simp [hz.symm]
    · intro hmem
      exact absurd (Finset.mem_univ (w t)) hmem
  rw [hrew, iidPrefixExpect_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [iidPrefixExpect_mul_of_indep q t (fun y ↦ if y = z then 1 else 0) (F z) (hF z)]
  congr 1
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hmem
    exact absurd (Finset.mem_univ z) hmem

/-- Exact equivalence between `markovChainLaw` on prefix events and `iidPrefixWeight` sums when
the Markov kernel `R` has constant rows equal to `q`. -/
theorem markovChainLaw_real_prefix_set_eq_iid {Z : Type*} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (q : PMF Z) (R : Matrix.rowStochastic ℝ≥0 Z)
    (hR : ∀ z z' : Z, ((R.val z z' : ℝ≥0) : ℝ) = (q z').toReal) (T : ℕ)
    (P : (Fin (T + 1) → Z) → Prop) [DecidablePred P] :
    (markovChainLaw q.toMeasure (Matrix.rowStochastic.toKernel R)).real
        {x : ℕ → Z | P (fun t : Fin (T + 1) ↦ x t)} =
      ∑ w ∈ Finset.univ.filter P, iidPrefixWeight q w := by
  classical
  let μlaw := markovChainLaw q.toMeasure (Matrix.rowStochastic.toKernel R)
  let proj : (ℕ → Z) → (Fin (T + 1) → Z) := fun x t ↦ x t.1
  have hproj : Measurable proj := Measurable.of_eval fun t ↦ measurable_pi_apply t.1
  have hmeas_pre : ∀ w : Fin (T + 1) → Z, MeasurableSet (proj ⁻¹' {w}) := fun w ↦
    hproj (measurableSet_singleton w)
  have hbiU : {x : ℕ → Z | P (proj x)} = ⋃ w ∈ Finset.univ.filter P, proj ⁻¹' {w} := by
    ext x
    simp
  rw [show {x : ℕ → Z | P (fun t : Fin (T + 1) ↦ x t)} = {x : ℕ → Z | P (proj x)} from rfl,
    hbiU, measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [measureReal_def, ← Measure.map_apply hproj (measurableSet_singleton w),
      TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton q.toMeasure
        (Matrix.rowStochastic.toKernel R) T w,
      PMF.toMeasure_apply_singleton q (w 0) (measurableSet_singleton (w 0)),
      ENNReal.toReal_mul, ENNReal.toReal_prod, iidPrefixWeight_def, Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.rowStochastic.toKernel_apply_singleton]
    exact hR (w i.castSucc) (w i.succ)
  · intro w₁ _ w₂ _ hne
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne (Eq.symm hx₁ |>.trans hx₂)
  · intro w _
    exact hmeas_pre w

/-- Markov inequality on finite prefixes for a constant-kernel `markovChainLaw`. -/
theorem markovChainLaw_real_le_iidPrefixExpect_div {Z : Type*} [Fintype Z] [DecidableEq Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] (q : PMF Z) (R : Matrix.rowStochastic ℝ≥0 Z)
    (hR : ∀ z z' : Z, ((R.val z z' : ℝ≥0) : ℝ) = (q z').toReal) (T : ℕ)
    (f : (Fin (T + 1) → Z) → ℝ) (hf : ∀ w, 0 ≤ f w) {c : ℝ} (hc : 0 < c) :
    (markovChainLaw q.toMeasure (Matrix.rowStochastic.toKernel R)).real
        {x : ℕ → Z | c ≤ f (fun t : Fin (T + 1) ↦ x t)} ≤
      iidPrefixExpect q f / c := by
  classical
  rw [markovChainLaw_real_prefix_set_eq_iid q R hR T (fun w ↦ c ≤ f w), le_div_iff₀ hc,
    Finset.sum_mul, iidPrefixExpect_def]
  have h1 : (∑ w ∈ Finset.univ.filter (fun w ↦ c ≤ f w), iidPrefixWeight q w * c) ≤
      ∑ w ∈ Finset.univ.filter (fun w ↦ c ≤ f w), iidPrefixWeight q w * f w :=
    Finset.sum_le_sum fun w hw ↦
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 (iidPrefixWeight_nonneg q w)
  have h2 : (∑ w ∈ Finset.univ.filter (fun w ↦ c ≤ f w), iidPrefixWeight q w * f w) ≤
      ∑ w : Fin (T + 1) → Z, iidPrefixWeight q w * f w :=
    Finset.sum_le_univ_sum_of_nonneg fun w ↦ mul_nonneg (iidPrefixWeight_nonneg q w) (hf w)
  exact h1.trans h2

end IIDPrefixExpectation

section PolynomialRecurrence

/-- Deterministic contraction bound for sequences satisfying
`e (t + 1) ≤ (1 - 2 / (t + t₀)) * e t + K / (t + t₀) ^ 2` (`t ≥ 1`). -/
theorem td_seq_le_div_of_rec {e : ℕ → ℝ} {t₀ B K : ℝ} (ht₀ : 4 ≤ t₀) (hK : 0 ≤ K)
    (he_bd : ∀ t : ℕ, 1 ≤ t → e t ≤ B)
    (hrec : ∀ t : ℕ, 1 ≤ t →
      e (t + 1) ≤ (1 - 2 / ((t : ℝ) + t₀)) * e t + K / ((t : ℝ) + t₀) ^ 2)
    {t : ℕ} (ht : 1 ≤ t) :
    e t ≤ max ((1 + t₀) * B) K / ((t : ℝ) + t₀) := by
  set C : ℝ := max ((1 + t₀) * B) K
  have hC_nn : 0 ≤ C := hK.trans (le_max_right _ _)
  have hC1 : (1 + t₀) * B ≤ C := le_max_left _ _
  have hCK : K ≤ C := le_max_right _ _
  induction t, ht using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, le_div_iff₀ (by linarith)]
    have hmul : B * (1 + t₀) = (1 + t₀) * B := mul_comm _ _
    exact (mul_le_mul_of_nonneg_right (he_bd 1 le_rfl) (by linarith)).trans
      (by linarith [hC1, hmul])
  | succ t ht ih =>
    have hm_pos : 0 < (t : ℝ) + t₀ := by positivity
    have hm1_pos : 0 < ((t + 1 : ℕ) : ℝ) + t₀ := by positivity
    have hcoeff_nn : 0 ≤ 1 - 2 / ((t : ℝ) + t₀) := by
      rw [sub_nonneg, div_le_one hm_pos]
      linarith [show (1 : ℝ) ≤ (t : ℝ) from by exact_mod_cast ht]
    have hstep1 : (1 - 2 / ((t : ℝ) + t₀)) * e t ≤
        (1 - 2 / ((t : ℝ) + t₀)) * (C / ((t : ℝ) + t₀)) :=
      mul_le_mul_of_nonneg_left ih hcoeff_nn
    have hstep2 : K / ((t : ℝ) + t₀) ^ 2 ≤ C / ((t : ℝ) + t₀) ^ 2 :=
      div_le_div_of_nonneg_right hCK (sq_nonneg _)
    have hcomb : (1 - 2 / ((t : ℝ) + t₀)) * (C / ((t : ℝ) + t₀)) + C / ((t : ℝ) + t₀) ^ 2 =
        C * (((t : ℝ) + t₀) - 1) / ((t : ℝ) + t₀) ^ 2 := by
      field_simp [hm_pos.ne']
      ring
    have halg : C * (((t : ℝ) + t₀) - 1) / ((t : ℝ) + t₀) ^ 2 ≤
        C / (((t + 1 : ℕ) : ℝ) + t₀) := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 2) hm1_pos]
      push_cast
      have hsq : (((t : ℝ) + t₀) - 1) * ((t : ℝ) + 1 + t₀) = ((t : ℝ) + t₀) ^ 2 - 1 := by ring
      rw [mul_assoc, hsq]
      nlinarith only [hC_nn]
    exact (hrec t ht).trans ((add_le_add hstep1 hstep2).trans (hcomb ▸ halg))

lemma real_log_sq_nat_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k * k : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcast : ((k * k : ℕ) : ℝ) = (k : ℝ) * (k : ℝ) := by push_cast; ring
  rw [hcast, Real.log_mul hk_pos.ne' hk_pos.ne']
  have hle := (Real.log_le_sub_one_of_pos hk_pos).trans (sub_le_self (k : ℝ) zero_le_one)
  linarith

end PolynomialRecurrence

section UneditedBetaHopTD

namespace NetworkMDP
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S A : V → Type*}
  [∀ k, Nonempty (S k)] [∀ k, Fintype (A k)] (M : NetworkMDP V G S A)

/-- Single asynchronous TD(0) update step from `0-main.tex:665` using destination reward
$\hat{r}_i(t)$ (`z1`) instead of source reward $\hat{r}_i(t - 1)$ (`z0`). -/
noncomputable def uneditedBetaHopTDStep (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℝ)
    (z0 z1 : BetaHopState G S β i × BetaHopAction G A β i)
    (U : (BetaHopState G S β i × BetaHopAction G A β i) → ℝ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) : ℝ :=
  @ite _ (z_loc = z0) (Classical.propDecidable _)
    ((1 - α) * U z0 + α * (M.tdEffReward β i τ ζ z1 + M.γ * U z1)) (U z_loc)

lemma uneditedBetaHopTDStep_def (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℝ)
    (z0 z1 : BetaHopState G S β i × BetaHopAction G A β i)
    (U : (BetaHopState G S β i × BetaHopAction G A β i) → ℝ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.uneditedBetaHopTDStep β i τ ζ α z0 z1 U z_loc =
      @ite _ (z_loc = z0) (Classical.propDecidable _)
        ((1 - α) * U z0 + α * (M.tdEffReward β i τ ζ z1 + M.γ * U z1)) (U z_loc) := by rfl

/-- Unedited TD(0) value iteration sequence (`0-main.tex:665`). -/
noncomputable def uneditedBetaHopTDValueIter (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) :
    ℕ → (BetaHopState G S β i × BetaHopAction G A β i) → ℝ
  | 0 => 0
  | t + 1 => M.uneditedBetaHopTDStep β i τ ζ (α t) (betaHopProj G S A β i (x t))
      (betaHopProj G S A β i (x (t + 1))) (uneditedBetaHopTDValueIter β i τ ζ α x t)

@[simp, grind =]
lemma uneditedBetaHopTDValueIter_zero (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ)
    (x : ℕ → JointState S × JointAction A) :
    M.uneditedBetaHopTDValueIter β i τ ζ α x 0 = 0 := by rfl

lemma uneditedBetaHopTDValueIter_succ (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A)
    (α : ℕ → ℝ) (x : ℕ → JointState S × JointAction A) (t : ℕ) :
    M.uneditedBetaHopTDValueIter β i τ ζ α x (t + 1) = M.uneditedBetaHopTDStep β i τ ζ (α t)
      (betaHopProj G S A β i (x t)) (betaHopProj G S A β i (x (t + 1)))
      (M.uneditedBetaHopTDValueIter β i τ ζ α x t) := by rfl

/-- Unedited $\beta$-hop Localized TD(0) output matching
(`0-main.tex:665`). -/
noncomputable def uneditedBetaHopTD (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ)
    (x : ℕ → JointState S × JointAction A) (T : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) : ℝ :=
  M.uneditedBetaHopTDValueIter β i τ ζ α x T z_loc -
    (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (betaHopLocPolicy G β i ζ z_loc.1)

lemma uneditedBetaHopTD_def (β : ℕ) (i : V) (τ : ℝ) (ζ : Policy V S A) (α : ℕ → ℝ)
    (x : ℕ → JointState S × JointAction A) (T : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.uneditedBetaHopTD β i τ ζ α x T z_loc =
      M.uneditedBetaHopTDValueIter β i τ ζ α x T z_loc -
        (Fintype.card V : ℝ) * τ * pmfShannonEntropyReal (betaHopLocPolicy G β i ζ z_loc.1) := by
  rfl

lemma uneditedBetaHopTDValueIter_nonneg {β : ℕ} {i : V} {τ : ℝ} (hτ : 0 ≤ τ) (ζ : Policy V S A)
    {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) (x : ℕ → JointState S × JointAction A)
    (t : ℕ) (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    0 ≤ M.uneditedBetaHopTDValueIter β i τ ζ α x t z_loc := by
  classical
  induction t generalizing z_loc with
  | zero => simp
  | succ t ih =>
    rw [M.uneditedBetaHopTDValueIter_succ, M.uneditedBetaHopTDStep_def]; split_ifs
    · obtain ⟨hα0, hα1⟩ := hα t
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (ih _))
        (mul_nonneg hα0 (add_nonneg (M.tdEffReward_nonneg hτ ζ _) (mul_nonneg M.γ_nonneg (ih _))))
    · exact ih z_loc

lemma uneditedBetaHopTDValueIter_le [Nonempty V] [∀ k, Nonempty (A k)] {β : ℕ} {i : V}
    {τ : ℝ} (hτ : 0 ≤ τ) (ζ : Policy V S A) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1)
    (x : ℕ → JointState S × JointAction A) (t : ℕ)
    (z_loc : BetaHopState G S β i × BetaHopAction G A β i) :
    M.uneditedBetaHopTDValueIter β i τ ζ α x t z_loc ≤ M.tdEffRewardBound τ / (1 - M.γ) := by
  classical
  set B : ℝ := M.tdEffRewardBound τ / (1 - M.γ)
  have h1mg : 0 < 1 - M.γ := sub_pos.mpr M.γ_lt_one
  have hB_nn : 0 ≤ B := div_nonneg (M.tdEffRewardBound_nonneg hτ) h1mg.le
  induction t generalizing z_loc with
  | zero => simp [hB_nn]
  | succ t ih =>
    rw [M.uneditedBetaHopTDValueIter_succ, M.uneditedBetaHopTDStep_def]; split_ifs
    · have hbell : M.tdEffReward β i τ ζ (betaHopProj G S A β i (x (t + 1))) + M.γ *
          M.uneditedBetaHopTDValueIter β i τ ζ α x t (betaHopProj G S A β i (x (t + 1))) ≤ B :=
        (add_le_add (M.tdEffReward_le hτ ζ _)
          (mul_le_mul_of_nonneg_left (ih _) M.γ_nonneg)).trans_eq
          (by dsimp only [B]; field_simp [h1mg.ne']; ring)
      obtain ⟨hα0, hα1⟩ := hα t
      exact (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hα1))
        (mul_le_mul_of_nonneg_left hbell hα0)).trans_eq (by ring)
    · exact ih z_loc

lemma uneditedBetaHopTDValueIter_congr_le {β : ℕ} {i : V} {τ : ℝ} (ζ : Policy V S A)
    (α : ℕ → ℝ) {x y : ℕ → JointState S × JointAction A} {t : ℕ}
    (hxy : ∀ k ≤ t, x k = y k) :
    M.uneditedBetaHopTDValueIter β i τ ζ α x t = M.uneditedBetaHopTDValueIter β i τ ζ α y t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih fun k hk ↦ hxy k (Nat.le_succ_of_le hk)
    ext z_loc
    rw [M.uneditedBetaHopTDValueIter_succ, M.uneditedBetaHopTDValueIter_succ,
      hxy t (Nat.le_succ t), hxy (t + 1) le_rfl, ih']

end NetworkMDP

end UneditedBetaHopTD

end Papers.arxiv_2211_17116
