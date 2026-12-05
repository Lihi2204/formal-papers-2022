module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongdong Liu, Bin Li, Zizhan Zheng, Y.
   Thomas Hou, Bo Ji, "Towards Optimal Tradeoff Between Data Freshness and Update Cost in
   Information-update Systems", arXiv:2204.14123 (v1), https://arxiv.org/abs/2204.14123, DOI:
   https://doi.org/10.1109/JIOT.2023.3234872. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14123.AverageCostMdp
import Mathlib.Tactic

/-!
# Stationary Markov-Chain Optimality and Bounded Staleness Counterexample

This module formalizes the stationary Markov-chain optimality statement of Theorem 1
(`thm:exi_opt_avg_mdp`, Eq. (9) `eq:obj_ini` on `TauCeti.Probability.markovChainLaw`) from Section V
of `arXiv:2204.14123v1`, together with a counterexample showing that a finite optimal threshold need
not exist when the staleness cost is uniformly bounded below the update cost ($\sup_\Delta f(\Delta)
< p$). All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_14123.thm_exi_opt_avg_mdp_markovChain`: Theorem 1
  (`thm:exi_opt_avg_mdp`, Eq. (9) `eq:obj_ini` on `TauCeti.Probability.markovChainLaw`), proving
  that `avgGreedyAction` achieves `avgOptGain` from every initial state $s_0 \ge 1$ and minimizes
  long-term average expected cost among all admissible stationary rules $d : \mathbb{N} \to
  \mathrm{Bool}$.
* `Papers.arxiv_2204_14123.counterexample_bounded_f_no_finite_threshold_opt`: Case-1
  counterexample for bounded staleness cost ($\sup_\Delta f(\Delta) < p$) showing that
  `extendedThresholdPolicy none` ($\tau = \infty$) achieves optimal average cost $1$ while every
  finite threshold $\tau \ge 1$ incurs strictly larger cost.

## Source correspondence

* Section V (`sec:monotone_optimal_policies`), Theorem 1 (`thm:exi_opt_avg_mdp`, Eq. (9)):
  `thm_exi_opt_avg_mdp_markovChain`.
* Section V, Theorem 1 (`thm:exi_opt_avg_mdp`, bounded $f$ remark):
  `counterexample_bounded_f_no_finite_threshold_opt`.

## Formalization notes

* In Theorem 1 (`thm:exi_opt_avg_mdp`), existence of a *finite* optimal threshold $\tau^* \in
  \{1, 2, \dots\}$ requires $\sup_\Delta f(\Delta) \ge p$ (so $\Delta^* < \infty$); when
  $\sup_\Delta f(\Delta) < p$, the optimal policy is the never-updating limit $\tau^* = \infty$
  (`extendedThresholdPolicy none`), as witnessed by
  `counterexample_bounded_f_no_finite_threshold_opt`.
-/

public section

namespace Papers.arxiv_2204_14123

open BoundedContinuousFunction MeasureTheory ProbabilityTheory Filter
open scoped BigOperators

/-! ### Section V: Stationary Markov-Chain Optimality (`markovChainLaw`) -/

private theorem ae_one_le_markovChainLaw
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) (d : ℕ → Bool) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (n : ℕ) :
    ∀ᵐ X ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
        (mdpPolicyKernel lam h0.le h1 d)),
      1 ≤ X n := by
  let κ := mdpPolicyKernel lam h0.le h1 d
  have hms : MeasurableSet (Set.Ici (1 : ℕ)) := MeasurableSet.of_discrete
  cases n with
  | zero =>
    refine (ae_map_iff (measurable_pi_apply 0).aemeasurable hms).1 ?_
    rw [TauCeti.Probability.markovChainLaw_map_eval_zero, ae_dirac_iff hms]
    exact hs₀
  | succ n =>
    refine (ae_map_iff (measurable_pi_apply (n + 1)).aemeasurable hms).1 ?_
    rw [TauCeti.Probability.markovChainLaw_map_eval_succ, ae_iff]
    change (κ ∘ₘ ((TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ).map
      (fun x ↦ x n))) (Set.Ici (1 : ℕ))ᶜ = 0
    rw [Measure.bind_apply hms.compl Measurable.of_discrete.aemeasurable]
    let V₀ : ℕ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun z : ℕ ↦ if z = 0 then (1 : ℝ) else 0) continuous_of_discreteTopology 1
      (fun z ↦ by split_ifs <;> norm_num)
    have hzero : ∀ s : ℕ, κ s (Set.Ici (1 : ℕ))ᶜ = 0 := fun s ↦ by
      have hint0 : ∫ z, V₀ z ∂(κ s) = 0 := by
        rw [integral_mdpPolicyKernel h0 h1 d V₀ s, mdpStepExpect_def]
        have hterm : ∀ k : ℕ,
            (1 - lam) ^ k * lam * V₀ ((if d s then 0 else s) + k + 1) = 0 := fun k ↦ by
          have hne : (if d s then 0 else s) + k + 1 ≠ 0 := by omega
          simp [V₀]
        simp [hterm]
      have hind : (fun z : ℕ ↦ V₀ z) = Set.indicator {0} (fun _ ↦ (1 : ℝ)) := by
        ext z
        simp [V₀, Set.indicator_apply]
      have hcompl : (Set.Ici (1 : ℕ))ᶜ = ({0} : Set ℕ) := by
        ext z
        simp only [Set.mem_compl_iff, Set.mem_Ici, Set.mem_singleton_iff]
        omega
      rw [hind, integral_indicator (MeasurableSet.singleton 0), setIntegral_const,
        smul_eq_mul, mul_one] at hint0
      have hne_top : κ s {0} ≠ ⊤ := measure_ne_top (κ s) {0}
      rw [hcompl]
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hint0
      exact hint0.resolve_right hne_top
    simp only [hzero, lintegral_zero]

private theorem markovChain_integral_h_succ_eq
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) {p : ℝ} {h : ℕ → ℝ} (hbdd : ∀ z, |h z| ≤ p)
    (d : ℕ → Bool) (s₀ n : ℕ) :
    let κ := mdpPolicyKernel lam h0.le h1 d
    let μ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
    ∫ X, h (X (n + 1)) ∂μ =
      ∫ X, mdpStepExpect lam (bddOfBound h p hbdd) (X n) (d (X n)) ∂μ := by
  let V := bddOfBound h p hbdd
  let κ := mdpPolicyKernel lam h0.le h1 d
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀) κ
  have hmp : Measurable (fun X : ℕ → ℕ ↦ (X n, X (n + 1))) :=
    (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
  have hmn : Measurable (fun X : ℕ → ℕ ↦ X n) := measurable_pi_apply n
  have _ : IsProbabilityMeasure (μ.map (fun X : ℕ → ℕ ↦ X n)) :=
    (Measure.isProbabilityMeasure_map_iff hmn.aemeasurable).2 inferInstance
  have hci : Integrable (fun z : ℕ × ℕ ↦ V z.2) ((μ.map (fun X : ℕ → ℕ ↦ X n)) ⊗ₘ κ) :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable ‖V‖
      (Filter.Eventually.of_forall (fun z ↦ V.norm_coe_le_norm z.2))
  have hV : (fun X : ℕ → ℕ ↦ h (X (n + 1))) = fun X ↦ V (X (n + 1)) :=
    funext (fun X ↦ (bddOfBound_apply h p hbdd (X (n + 1))).symm)
  rw [hV]
  calc
    ∫ X, V (X (n + 1)) ∂μ
        = ∫ z : ℕ × ℕ, V z.2 ∂(μ.map (fun X : ℕ → ℕ ↦ (X n, X (n + 1)))) :=
      (integral_map hmp.aemeasurable
        (Measurable.of_discrete (f := fun z : ℕ × ℕ ↦ V z.2)).aestronglyMeasurable).symm
    _ = ∫ z : ℕ × ℕ, V z.2 ∂((μ.map (fun X : ℕ → ℕ ↦ X n)) ⊗ₘ κ) := by
      rw [TauCeti.Probability.markovChainLaw_map_pair_succ]
    _ = ∫ x, (∫ y, V y ∂(κ x)) ∂(μ.map (fun X : ℕ → ℕ ↦ X n)) := Measure.integral_compProd hci
    _ = ∫ x, mdpStepExpect lam V x (d x) ∂(μ.map (fun X : ℕ → ℕ ↦ X n)) := by
      congr 1; funext x; exact integral_mdpPolicyKernel h0 h1 d V x
    _ = ∫ X, mdpStepExpect lam V (X n) (d (X n)) ∂μ :=
      integral_map hmn.aemeasurable
        (Measurable.of_discrete (f := fun x : ℕ ↦ mdpStepExpect lam V x (d x))).aestronglyMeasurable

private theorem markovChain_integral_h_mem_Icc
    (lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1) {p : ℝ} {h : ℕ → ℝ}
    (hbdd : ∀ z, |h z| ≤ p) (hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p)
    (d : ℕ → Bool) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (n : ℕ) :
    ∫ X, h (X n) ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
        (mdpPolicyKernel lam h0.le h1 d)) ∈ Set.Icc 0 p := by
  let μ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (mdpPolicyKernel lam h0.le h1 d)
  have hint : Integrable (fun X : ℕ → ℕ ↦ h (X n)) μ :=
    Integrable.of_bound
      (Measurable.of_discrete.comp (measurable_pi_apply n)).aestronglyMeasurable p
      (Filter.Eventually.of_forall (fun X ↦ by rw [Real.norm_eq_abs]; exact hbdd (X n)))
  have hae := ae_one_le_markovChainLaw lam h0 h1 d hs₀ n
  exact ⟨integral_nonneg_of_ae (hae.mono (fun X hX ↦ (hpos (X n) hX).1)),
    (integral_mono_ae hint (integrable_const p)
      (hae.mono (fun X hX ↦ (hpos (X n) hX).2))).trans (by simp [probReal_univ])⟩

/-- **Theorem 1 (`thm:exi_opt_avg_mdp`, Eq. (9) `eq:obj_ini` on `markovChainLaw`)**: for any
initial state `s₀ ≥ 1`, `dStar := avgGreedyAction f p lam h` achieves long-term average expected
cost `gStar` along `TauCeti.Probability.markovChainLaw`, while every admissible `d` has limiting
average cost at least `gStar`. -/
theorem thm_exi_opt_avg_mdp_markovChain
    (f : ℕ → ℝ) (p lam : ℝ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hf0 : f 0 = 0) (hf_mono : Monotone f) (hp : 0 ≤ p) :
    let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
    let h := avgRelValue f p lam h0 h1 hf0 hf_mono hp
    let dStar := avgGreedyAction f p lam h
    (∀ s, isAdmissibleAction f p s (dStar s)) ∧
    (∀ s ≥ 1, dStar s =
      match avgOptThreshold f p lam h with
      | some tau => decide (tau ≤ s)
      | none => false) ∧
    (∀ s₀ ≥ 1,
      Tendsto
        (fun N : ℕ ↦ (1 / (N : ℝ)) *
          ∑ n ∈ Finset.range N,
            ∫ X, epochCost f p (X n) (dStar (X n))
              ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
                  (mdpPolicyKernel lam h0.le h1 dStar)))
        atTop (nhds gStar)) ∧
    (∀ (d : ℕ → Bool), (∀ s, isAdmissibleAction f p s (d s)) →
      ∀ s₀ ≥ 1, ∀ (c : ℝ),
        Tendsto
          (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ n ∈ Finset.range N,
              ∫ X, epochCost f p (X n) (d (X n))
                ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
                    (mdpPolicyKernel lam h0.le h1 d)))
          atTop (nhds c) →
        gStar ≤ c) := by
  have hf_nn : ∀ d, 0 ≤ f d := fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)
  let gStar := avgOptGain f p lam h0 h1 hf0 hf_mono hp
  let h := avgRelValue f p lam h0 h1 hf0 hf_mono hp
  let dStar := avgGreedyAction f p lam h
  have hbdd := abs_avgRelValue_le_p f p lam h0 h1 hf0 hf_mono hp
  have hpos : ∀ s, 1 ≤ s → h s ∈ Set.Icc 0 p :=
    fun s hs ↦ avgRelValue_mem_Icc f p lam h0 h1 hf0 hf_mono hp hs
  have hbell := avgBellmanEq_avgOptGain_avgRelValue f p lam h0 h1 hf0 hf_mono hp
  let hBdd := bddOfBound h p hbdd
  have hnorm_h : ‖hBdd‖ ≤ p := (BoundedContinuousFunction.norm_le hp).2 (fun z ↦ by
    simpa [hBdd, Real.norm_eq_abs] using hbdd z)
  have hint_step (d : ℕ → Bool) (hadm : ∀ s, isAdmissibleAction f p s (d s)) (s₀ n : ℕ) :
      let μ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
        (mdpPolicyKernel lam h0.le h1 d)
      Integrable (fun X : ℕ → ℕ ↦ h (X n)) μ ∧
      Integrable (fun X : ℕ → ℕ ↦ epochCost f p (X n) (d (X n))) μ ∧
      Integrable (fun X : ℕ → ℕ ↦ mdpStepExpect lam hBdd (X n) (d (X n))) μ := by
    let μ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
      (mdpPolicyKernel lam h0.le h1 d)
    have hm := measurable_pi_apply (X := fun _ : ℕ ↦ ℕ) n
    refine ⟨Integrable.of_bound
        ((Measurable.of_discrete (f := fun s : ℕ ↦ h s)).comp hm).aestronglyMeasurable p
        (Filter.Eventually.of_forall (fun X ↦ by rw [Real.norm_eq_abs]; exact hbdd (X n))),
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun s : ℕ ↦ epochCost f p s (d s))).comp
          hm).aestronglyMeasurable p
        (Filter.Eventually.of_forall (fun X ↦ by
          rw [Real.norm_of_nonneg (epochCost_nonneg hf_nn hp _ _)]
          exact epochCost_le_p_of_admissible (hadm (X n)))),
      Integrable.of_bound
        ((Measurable.of_discrete (f := fun s : ℕ ↦ mdpStepExpect lam hBdd s (d s))).comp
          hm).aestronglyMeasurable p
        (Filter.Eventually.of_forall (fun X ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_mdpStepExpect_le h0 h1 hBdd (X n) (d (X n))).trans hnorm_h))⟩
  have hlb (d : ℕ → Bool) (hadm : ∀ s, isAdmissibleAction f p s (d s))
      {s₀ : ℕ} (hs₀ : 1 ≤ s₀) {N : ℕ} (hN : 1 ≤ N) :
      gStar - p / (N : ℝ) ≤
        (1 / (N : ℝ)) * ∑ n ∈ Finset.range N,
          ∫ X, epochCost f p (X n) (d (X n))
            ∂(TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
                (mdpPolicyKernel lam h0.le h1 d)) := by
    let μ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
      (mdpPolicyKernel lam h0.le h1 d)
    have h1step (n : ℕ) :
        gStar + ∫ X, h (X n) ∂μ ≤
          (∫ X, epochCost f p (X n) (d (X n)) ∂μ) + ∫ X, h (X (n + 1)) ∂μ := by
      obtain ⟨ih1, ih2, ih3⟩ := hint_step d hadm s₀ n
      have him : ∫ X, (gStar + h (X n)) ∂μ ≤
          ∫ X, (epochCost f p (X n) (d (X n)) + mdpStepExpect lam hBdd (X n) (d (X n))) ∂μ :=
        integral_mono ((integrable_const gStar).add ih1) (ih2.add ih3) (fun X ↦ by
          have hle := avgBellmanEq_le_of_admissible hbell (X n) (hadm (X n))
          dsimp only [gStar, h] at hle ⊢
          cases hdx : d (X n)
          · simp only [hdx, epochCost_false, Bool.false_eq_true, ↓reduceIte] at hle ⊢
            simpa [mdpStepExpect_def, hBdd] using hle
          · simp only [hdx, epochCost_true, ↓reduceIte] at hle ⊢
            simpa [mdpStepExpect_def, hBdd] using hle)
      rw [integral_add (integrable_const gStar) ih1, integral_const, probReal_univ, one_smul,
        integral_add ih2 ih3, ← markovChain_integral_h_succ_eq h0 h1 hbdd d s₀ n] at him
      exact him
    have htele := Finset.sum_range_sub (fun n ↦ ∫ X, h (X n) ∂μ) N
    have hle_sum : ∑ _n ∈ Finset.range N, gStar ≤
        ∑ n ∈ Finset.range N, (∫ X, epochCost f p (X n) (d (X n)) ∂μ +
          (∫ X, h (X (n + 1)) ∂μ - ∫ X, h (X n) ∂μ)) :=
      Finset.sum_le_sum (fun n _ ↦ by linarith [h1step n])
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hle_sum
    have h0m := markovChain_integral_h_mem_Icc lam h0 h1 hbdd hpos d hs₀ 0
    have hNm := markovChain_integral_h_mem_Icc lam h0 h1 hbdd hpos d hs₀ N
    have htot : (N : ℝ) * gStar - p ≤
        ∑ n ∈ Finset.range N, ∫ X, epochCost f p (X n) (d (X n)) ∂μ := by
      linarith [h0m.1, hNm.2, htele]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc
      gStar - p / (N : ℝ) = (1 / (N : ℝ)) * ((N : ℝ) * gStar - p) := by
        rw [one_div, inv_mul_eq_div, sub_div, mul_div_cancel_left₀ gStar hNpos.ne']
      _ ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∫ X, epochCost f p (X n) (d (X n)) ∂μ :=
        mul_le_mul_of_nonneg_left htot (by positivity)
  have hd_adm := isAdmissibleAction_avgGreedyAction f p lam h
  have hdiv0 : Tendsto (fun N : ℕ ↦ p / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo : Tendsto (fun N : ℕ ↦ gStar - p / (N : ℝ)) atTop (nhds gStar) := by
    simpa using tendsto_const_nhds.sub hdiv0
  have hhi : Tendsto (fun N : ℕ ↦ gStar + p / (N : ℝ)) atTop (nhds gStar) := by
    simpa using tendsto_const_nhds.add hdiv0
  refine ⟨hd_adm, fun s hs ↦ avgGreedyAction_eq_extendedThreshold h0 h1 hf_mono ⟨p, hbdd⟩
    (avgRelValue_monotone f p lam h0 h1 hf0 hf_mono hp) hs, ?_, ?_⟩
  · intro s₀ hs₀
    let μ := TauCeti.Probability.markovChainLaw (Measure.dirac s₀)
      (mdpPolicyKernel lam h0.le h1 dStar)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ hlb dStar hd_adm hs₀ hN⟩)
      (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩)
    have h1step (n : ℕ) :
        (∫ X, epochCost f p (X n) (dStar (X n)) ∂μ) + ∫ X, h (X (n + 1)) ∂μ ≤
          gStar + ∫ X, h (X n) ∂μ := by
      obtain ⟨ih1, ih2, ih3⟩ := hint_step dStar hd_adm s₀ n
      have him : ∫ X, (epochCost f p (X n) (dStar (X n)) +
            mdpStepExpect lam hBdd (X n) (dStar (X n))) ∂μ ≤
          ∫ X, (gStar + h (X n)) ∂μ :=
        integral_mono (ih2.add ih3) ((integrable_const gStar).add ih1) (fun X ↦ by
          have heq := avgBellmanEq_eq_avgGreedyAction hbell (X n)
          dsimp only [gStar, h, dStar] at heq ⊢
          cases hdx : avgGreedyAction f p lam (avgRelValue f p lam h0 h1 hf0 hf_mono hp) (X n)
          · simp only [hdx, epochCost_false, Bool.false_eq_true, ↓reduceIte] at heq ⊢
            simpa [mdpStepExpect_def, hBdd] using heq.symm.le
          · simp only [hdx, epochCost_true, ↓reduceIte] at heq ⊢
            simpa [mdpStepExpect_def, hBdd] using heq.symm.le)
      rw [integral_add (integrable_const gStar) ih1, integral_const, probReal_univ, one_smul,
        integral_add ih2 ih3, ← markovChain_integral_h_succ_eq h0 h1 hbdd dStar s₀ n] at him
      exact him
    have htele := Finset.sum_range_sub (fun n ↦ ∫ X, h (X n) ∂μ) N
    have hle_sum : ∑ n ∈ Finset.range N, (∫ X, epochCost f p (X n) (dStar (X n)) ∂μ +
          (∫ X, h (X (n + 1)) ∂μ - ∫ X, h (X n) ∂μ)) ≤ ∑ _n ∈ Finset.range N, gStar :=
      Finset.sum_le_sum (fun n _ ↦ by linarith [h1step n])
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hle_sum
    have h0m := markovChain_integral_h_mem_Icc lam h0 h1 hbdd hpos dStar hs₀ 0
    have hNm := markovChain_integral_h_mem_Icc lam h0 h1 hbdd hpos dStar hs₀ N
    have htot : ∑ n ∈ Finset.range N, ∫ X, epochCost f p (X n) (dStar (X n)) ∂μ ≤
        (N : ℝ) * gStar + p := by
      linarith [h0m.2, hNm.1, htele]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, ∫ X, epochCost f p (X n) (dStar (X n)) ∂μ
          ≤ (1 / (N : ℝ)) * ((N : ℝ) * gStar + p) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
      _ = gStar + p / (N : ℝ) := by
        rw [one_div, inv_mul_eq_div, add_div, mul_div_cancel_left₀ gStar hNpos.ne']
  · intro d hadm s₀ hs₀ c hc
    exact le_of_tendsto_of_tendsto hlo hc
      (Filter.eventually_atTop.2 ⟨1, fun N hN ↦ hlb d hadm hs₀ hN⟩)

/-! ### Case-1 Counterexample: Bounded Staleness Cost (`sup_Δ f(Δ) < p`) -/

/-- **Case-1 Counterexample (`thm:exi_opt_avg_mdp`)**: for bounded staleness cost
`f Δ = if Δ = 0 then 0 else 1`, update cost `p = 2`, and arrival rate `lam = 1 / 2`, we have
`∀ Δ, f Δ < p` (so $\Delta^* = \infty$), the never-updating policy `extendedThresholdPolicy none`
($\tau = \infty$) achieves optimal long-term average cost `1`, while every finite threshold
`τ ≥ 1` incurs strictly larger cost `> 1`. -/
theorem counterexample_bounded_f_no_finite_threshold_opt :
    let f : ℕ → ℝ := fun d ↦ if d = 0 then 0 else 1
    f 0 = 0 ∧
    Monotone f ∧
    (∀ d, f d < 2) ∧
    HasBernoulliLongTermAvgCost (1 / 2) (by norm_num) (by norm_num) f 2
      (extendedThresholdPolicy none) 1 ∧
    (∀ tau ≥ 1, 1 < thresholdAvgCostFormula f 2 (1 / 2) tau) ∧
    (∀ tau ≥ 1, ∀ c : ℝ,
      HasBernoulliLongTermAvgCost (1 / 2) (by norm_num) (by norm_num) f 2
        (thresholdPolicy tau) c → 1 < c) := by
  let f : ℕ → ℝ := fun d ↦ if d = 0 then 0 else 1
  have hf0 : f 0 = 0 := by simp [f]
  have hf_mono : Monotone f := by
    intro a b hab
    dsimp [f]
    split_ifs with ha hb
    · exact le_rfl
    · exact zero_le_one
    · omega
    · exact le_rfl
  have hlt2 : ∀ d, f d < 2 := fun d ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_pos : ∀ {d : ℕ}, 1 ≤ d → f d = 1 := by
    intro d hd
    dsimp [f]
    split_ifs with h0
    · omega
    · rfl
  refine ⟨hf0, hf_mono, hlt2, ?_, ?_, ?_⟩
  · rw [hasBernoulliLongTermAvgCost_iff]
    refine ⟨fun N ↦ integrable_totalCost_of_isOnline_isCappedReactive (1 / 2) (by norm_num)
        (by norm_num) hf0 (fun d ↦ hf0 ▸ hf_mono (Nat.zero_le d)) (by norm_num)
        (isOnlinePolicy_extendedThresholdPolicy none)
        (isCappedReactivePolicy_extendedThresholdPolicy_none hlt2) N, ?_⟩
    have hev : ∀ᶠ N : ℕ in atTop,
        bernoulliExpectedAvgCostN (1 / 2) (by norm_num) (by norm_num) f 2
          (extendedThresholdPolicy none) N = 1 := by
      refine Filter.eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩
      have htot : ∀ req, totalCost f 2 (extendedThresholdPolicy none req) req N = (N : ℝ) := by
        intro req
        rw [totalCost_eq_sum_requests_of_isReactiveSchedule hf0 2
          ((isReactivePolicy_extendedThresholdPolicy none).schedule req) N]
        have hsum :
            ∑ j ∈ Finset.Icc 1 N,
                (if extendedThresholdPolicy none req (req.r j) then (2 : ℝ)
                 else f (preAoi (extendedThresholdPolicy none req) (req.r j))) =
              ∑ _j ∈ Finset.Icc 1 N, (1 : ℝ) :=
          Finset.sum_congr rfl (fun j hj ↦ by
            simp only [extendedThresholdPolicy_apply, extendedThresholdSchedule_none,
              Bool.false_eq_true, ↓reduceIte]
            exact hf_pos (one_le_preAoi_r _ req (Finset.mem_Icc.1 hj).1))
        rw [hsum, Finset.sum_const, Nat.card_Icc]; simp
      simp_rw [bernoulliExpectedAvgCostN_def, bernoulliExpectedTotalCost_def, htot]
      rw [integral_const, probReal_univ, one_smul]
      exact div_self (Nat.cast_ne_zero.mpr (by omega))
    exact tendsto_const_nhds.congr' (hev.mono (fun _ h ↦ h.symm))
  · intro tau htau
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' htau
    rw [thresholdAvgCostFormula_def]
    have hsum : ∑ t ∈ Finset.Icc 1 ((m + 1) - 1), f t = (m : ℝ) := by
      have hcongr : ∑ t ∈ Finset.Icc 1 ((m + 1) - 1), f t =
          ∑ _t ∈ Finset.Icc 1 ((m + 1) - 1), (1 : ℝ) :=
        Finset.sum_congr rfl (fun t ht ↦ hf_pos (Finset.mem_Icc.1 ht).1)
      rw [hcongr, Finset.sum_const, Nat.card_Icc]; simp
    rw [hsum]; push_cast
    rw [one_lt_div (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)]
    linarith
  · intro tau htau c hc
    rw [hasBernoulliLongTermAvgCost_iff] at hc
    have hblock (req : RequestStream) (a : ℕ) :
        ∃ j ∈ Finset.Icc (a + 1) (a + tau), thresholdSchedule tau req (req.r j) = true := by
      by_contra hno
      push Not at hno
      have hno' : ∀ j ∈ Finset.Icc (a + 1) (a + tau),
          thresholdSchedule tau req (req.r j) = false :=
        fun j hj ↦ Bool.eq_false_iff.2 (hno j hj)
      have hgrow : ∀ k, 1 ≤ k → k ≤ tau →
          k ≤ preAoi (thresholdSchedule tau req) (req.r (a + k)) := by
        intro k hk1 hktau
        induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · exact one_le_preAoi_r _ req (by omega)
          · have ih' := ih hk_pos (by omega)
            have huf : thresholdSchedule tau req (req.r (a + k)) = false :=
              hno' (a + k) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' (req.one_le_r (by omega : 1 ≤ a + (k + 1)))
            have hrlt : req.r (a + k) < req.r (a + (k + 1)) := req.r_lt_iff.2 (by omega)
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : req.r (a + k) ≤ t)
            have hno_slot : ∀ m, 1 ≤ m → m ≤ d →
                thresholdSchedule tau req (req.r (a + k) + m) = false := by
              intro m hm1 hmd
              by_contra hut
              obtain ⟨i, _, hi⟩ := (isReactiveSchedule_thresholdSchedule tau req).arrival
                (by omega) (Bool.eq_true_of_not_eq_false hut)
              have h1' : req.r (a + k) < req.r i := by omega
              have h2' : req.r i < req.r (a + (k + 1)) := by omega
              rw [req.r_lt_iff] at h1' h2'; omega
            rw [ht, preAoi_succ, hd, aoi_add_eq_of_no_update hno_slot,
              aoi_pos_eq_preAoi_of_not_update huf]
            omega
      have hupd : thresholdSchedule tau req (req.r (a + tau)) = true := by
        rw [thresholdSchedule_r req (by omega), decide_eq_true_eq]
        exact hgrow tau htau le_rfl
      have hnot := hno' (a + tau) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
      rw [hupd] at hnot; cases hnot
    have hcost_mul (req : RequestStream) (q : ℕ) :
        (q : ℝ) * ((tau : ℝ) + 1) ≤ totalCost f 2 (thresholdPolicy tau req) req (q * tau) := by
      rw [thresholdPolicy_apply, totalCost_eq_sum_requests_of_isReactiveSchedule hf0 2
        (isReactiveSchedule_thresholdSchedule tau req) (q * tau)]
      have hpart : Finset.Icc 1 (q * tau) =
          (Finset.range q).biUnion (fun m ↦ Finset.Icc (m * tau + 1) ((m + 1) * tau)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨hj1, hjq⟩
          have hlt : j - 1 < tau * q := by nlinarith [Nat.sub_add_cancel hj1]
          refine ⟨(j - 1) / tau, Nat.div_lt_of_lt_mul hlt, ?_, ?_⟩
          · have h1 := Nat.div_mul_le_self (j - 1) tau
            have h2 : (j - 1) / tau * tau ≤ j - 1 := by simpa [Nat.mul_comm] using h1
            omega
          · have h1 := Nat.lt_div_mul_add (a := j - 1) htau
            have h2 : j - 1 < ((j - 1) / tau + 1) * tau := by nlinarith
            omega
        · rintro ⟨m, hmq, hm1, hm2⟩
          have : (m + 1) * tau ≤ q * tau := Nat.mul_le_mul_right tau hmq
          exact ⟨by omega, by omega⟩
      have hdisj : ((Finset.range q : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun m ↦ Finset.Icc (m * tau + 1) ((m + 1) * tau)) := by
        intro m₁ _ m₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro j hj1 hj2
        rw [Finset.mem_Icc] at hj1 hj2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : (m₁ + 1) * tau ≤ m₂ * tau := Nat.mul_le_mul_right tau hlt; omega
        · have : (m₂ + 1) * tau ≤ m₁ * tau := Nat.mul_le_mul_right tau hgt; omega
      rw [hpart, Finset.sum_biUnion hdisj]
      calc
        (q : ℝ) * ((tau : ℝ) + 1) = ∑ _m ∈ Finset.range q, ((tau : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range q, ∑ j ∈ Finset.Icc (m * tau + 1) ((m + 1) * tau),
              (if thresholdSchedule tau req (req.r j) then (2 : ℝ)
               else f (preAoi (thresholdSchedule tau req) (req.r j))) := by
          refine Finset.sum_le_sum (fun m _ ↦ ?_)
          have hrew :
              ∑ j ∈ Finset.Icc (m * tau + 1) ((m + 1) * tau),
                  (if thresholdSchedule tau req (req.r j) then (2 : ℝ)
                   else f (preAoi (thresholdSchedule tau req) (req.r j))) =
                ∑ j ∈ Finset.Icc (m * tau + 1) ((m + 1) * tau),
                  ((1 : ℝ) + if thresholdSchedule tau req (req.r j) then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun j hj ↦ by
              have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.1 hj).1; omega
              have hfp := hf_pos (one_le_preAoi_r (thresholdSchedule tau req) req hj1)
              rw [hfp]
              cases thresholdSchedule tau req (req.r j) <;> norm_num)
          rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]
          have hsm : (m + 1) * tau = m * tau + tau := Nat.succ_mul m tau
          have hcard : (m + 1) * tau + 1 - (m * tau + 1) = tau := by rw [hsm]; omega
          rw [hcard, nsmul_eq_mul, mul_one]
          obtain ⟨j₀, hj₀, hupd₀⟩ := hblock req (m * tau)
          have hj₀' : j₀ ∈ Finset.Icc (m * tau + 1) ((m + 1) * tau) := by
            rw [Finset.mem_Icc] at hj₀ ⊢; rw [hsm]; omega
          have h1_le : (1 : ℝ) ≤ ∑ j ∈ Finset.Icc (m * tau + 1) ((m + 1) * tau),
              if thresholdSchedule tau req (req.r j) then (1 : ℝ) else 0 :=
            (by simp [hupd₀] : (1 : ℝ) =
              if thresholdSchedule tau req (req.r j₀) then 1 else 0).trans_le
              (Finset.single_le_sum
                (f := fun j ↦ if thresholdSchedule tau req (req.r j) then (1 : ℝ) else 0)
                (fun j _ ↦ by split_ifs <;> norm_num) hj₀')
          linarith
    have htau_pos : (0 : ℝ) < tau := Nat.cast_pos.mpr htau
    have htend : Tendsto (fun q : ℕ ↦ q * tau) atTop atTop :=
      tendsto_atTop_atTop.2 (fun b ↦ ⟨b, fun q hq ↦ le_trans hq (Nat.le_mul_of_pos_right q htau)⟩)
    have hle : 1 + 1 / (tau : ℝ) ≤ c := by
      refine le_of_tendsto_of_tendsto tendsto_const_nhds (hc.2.comp htend)
        (Filter.eventually_atTop.2 ⟨1, fun q hq ↦ ?_⟩)
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      have hint := integral_mono (integrable_const ((q : ℝ) * ((tau : ℝ) + 1))) (hc.1 (q * tau))
        (fun ξ ↦ hcost_mul (geometricInterarrivalStream ξ) q)
      rw [integral_const, probReal_univ, one_smul] at hint
      dsimp only [Function.comp_apply]
      rw [bernoulliExpectedAvgCostN_def, bernoulliExpectedTotalCost_def, Nat.cast_mul]
      calc
        1 + 1 / (tau : ℝ) = ((q : ℝ) * ((tau : ℝ) + 1)) / ((q : ℝ) * (tau : ℝ)) := by
          field_simp
        _ ≤ (∫ ξ, totalCost f 2 (thresholdPolicy tau (geometricInterarrivalStream ξ))
                (geometricInterarrivalStream ξ) (q * tau)
              ∂(bernoulliArrivalMeasure (1 / 2) (by norm_num) (by norm_num))) /
              ((q : ℝ) * (tau : ℝ)) :=
          div_le_div_of_nonneg_right hint (by positivity)
    have : 0 < 1 / (tau : ℝ) := one_div_pos.mpr htau_pos
    linarith

end Papers.arxiv_2204_14123
