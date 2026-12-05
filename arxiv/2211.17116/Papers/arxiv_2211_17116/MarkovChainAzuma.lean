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

public import Papers.arxiv_2211_17116.ExplorationMixing
public import PaperLib.Probability.Martingale.VanRyzin
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Markov Chain Transition-Pair Conditioning and Delayed-Mixing Azuma–Hoeffding

This module develops finite-state homogeneous Markov chain transition-pair probabilities,
$m$-delayed conditional expectation mixing bounds with respect to the natural path filtration
`Filtration.piLE`, residue-class Azuma–Hoeffding concentration inequalities for adapted pair
functionals with zero stationary pair expectation, and a specialization to the $\sigma$-regular
state-action Markov chain of a `NetworkMDP` under `HasExplorativeBasePolicy` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_17116.stationaryPairExpect`,
  `Papers.arxiv_2211_17116.markovChainLaw_dirac_pair_real`: stationary transition-pair
  expectation $\sum_{z, z'} d(z)\,P(z, z')\,g(z, z')$ and exact $m$-step transition-pair path
  mass formula under `markovChainLaw (Measure.dirac z₀) κ`.
* `Papers.arxiv_2211_17116.tvDistVec_le_of_forall_abs_sum_sub_le`,
  `Papers.arxiv_2211_17116.condExp_pair_shift_markovChainLaw`,
  `Papers.arxiv_2211_17116.ae_abs_condExp_pair_markovChainLaw_le`: $m$-delayed Markov
  conditioning formula and $2 M_0 \varepsilon_{\mathrm{mix}}$ almost-sure mixing bound.
* `Papers.arxiv_2211_17116.markovChainLaw_abs_sum_Icc_ge_le`,
  `Papers.arxiv_2211_17116.markovChainLaw_abs_sum_Icc_ge_le_of_stationaryPairExpect_eq_zero`,
  `Papers.arxiv_2211_17116.NetworkMDP.stateAction_azuma_Icc_ge_le`: residue-class
  Azuma–Hoeffding concentration inequalities for path-dependent and deterministic pair sums on
  `Finset.Icc a b` and for $\sigma$-regular `NetworkMDP` state-action trajectories.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 4.2: geometric mixing input
   and the Markov-chain Azuma concentration step
  supporting .

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2211_17116

section StationaryPairAndTransitionMass

/-- Stationary transition-pair expectation
$\mathbb{E}_{z \sim d,\, z' \sim P(z, \cdot)}[g(z, z')] = \sum_{z, z'} d(z)\,P(z, z')\,g(z, z')$.
-/
def stationaryPairExpect {α : Type*} [Fintype α] (P : Matrix α α ℝ) (d : α → ℝ)
    (g : α × α → ℝ) : ℝ :=
  ∑ z : α, ∑ z' : α, d z * P z z' * g (z, z')

lemma stationaryPairExpect_def {α : Type*} [Fintype α] (P : Matrix α α ℝ) (d : α → ℝ)
    (g : α × α → ℝ) :
    stationaryPairExpect P d g = ∑ z : α, ∑ z' : α, d z * P z z' * g (z, z') :=
  rfl

@[simp, grind =]
lemma stationaryPairExpect_zero {α : Type*} [Fintype α] (P : Matrix α α ℝ) (d : α → ℝ) :
    stationaryPairExpect P d 0 = 0 := by
  simp [stationaryPairExpect_def]

lemma stationaryPairExpect_add {α : Type*} [Fintype α] (P : Matrix α α ℝ) (d : α → ℝ)
    (g₁ g₂ : α × α → ℝ) :
    stationaryPairExpect P d (g₁ + g₂) =
      stationaryPairExpect P d g₁ + stationaryPairExpect P d g₂ := by
  simp only [stationaryPairExpect_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma stationaryPairExpect_smul {α : Type*} [Fintype α] (P : Matrix α α ℝ) (d : α → ℝ)
    (c : ℝ) (g : α × α → ℝ) :
    stationaryPairExpect P d (c • g) = c * stationaryPairExpect P d g := by
  simp only [stationaryPairExpect_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

lemma abs_stationaryPairExpect_le {α : Type*} [Fintype α] {P : Matrix α α ℝ} {d : α → ℝ}
    (hP : IsStochasticMatrix P) (hd : IsProbDist d) {g : α × α → ℝ} {M₀ : ℝ}
    (hg : ∀ p : α × α, |g p| ≤ M₀) :
    |stationaryPairExpect P d g| ≤ M₀ := by
  rw [stationaryPairExpect_def]
  calc |∑ z : α, ∑ z' : α, d z * P z z' * g (z, z')|
      ≤ ∑ z : α, |∑ z' : α, d z * P z z' * g (z, z')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : α, ∑ z' : α, |d z * P z z' * g (z, z')| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : α, ∑ z' : α, d z * P z z' * M₀ := by
        refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun z' _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hd.nonneg z), abs_of_nonneg (hP.nonneg z z')]
        exact mul_le_mul_of_nonneg_left (hg (z, z')) (mul_nonneg (hd.nonneg z) (hP.nonneg z z'))
    _ = ∑ z : α, d z * (∑ z' : α, P z z') * M₀ :=
        Finset.sum_congr rfl fun z _ ↦ by
          simp only [Finset.mul_sum, Finset.sum_mul]
    _ = M₀ := by
        simp_rw [hP.row_sum, mul_one, ← Finset.sum_mul, hd.sum_eq_one, one_mul]

lemma isStochasticMatrix_of_rowStochastic_map {α : Type*} [Fintype α] [DecidableEq α]
    (R : Matrix.rowStochastic ℝ≥0 α) {P : Matrix α α ℝ} (hRP : R.val.map NNReal.toRealHom = P) :
    IsStochasticMatrix P := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [← hRP, Matrix.map_apply]
    exact NNReal.coe_nonneg (R.val i j)
  · rw [← hRP]
    have hsum : ∑ j : α, R.val i j = 1 := Matrix.sum_row_of_mem_rowStochastic R.property i
    change ∑ j : α, ((R.val i j : ℝ≥0) : ℝ) = 1
    exact_mod_cast hsum

lemma isProbDist_matrix_pow_row {α : Type*} [Fintype α] [DecidableEq α] {P : Matrix α α ℝ}
    (hP : IsStochasticMatrix P) (z₀ : α) (m : ℕ) :
    IsProbDist ((P ^ m) z₀) := by
  have heq : Pi.single z₀ (1 : ℝ) ᵥ* (P ^ m) = (P ^ m) z₀ := by
    ext y
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  exact heq ▸ (hP.pow m).vecMul_isProbDist (isProbDist_pi_single z₀)

/-- Bounding `tvDistVec p q` from event-sum discrepancies over all `Finset α` subsets. -/
lemma tvDistVec_le_of_forall_abs_sum_sub_le {α : Type*} [Fintype α]
    {p q : α → ℝ} (heq : ∑ z : α, p z = ∑ z : α, q z) {ε : ℝ}
    (h : ∀ K : Finset α, |∑ z ∈ K, (q z - p z)| ≤ ε) :
    tvDistVec p q ≤ ε := by
  rw [tvDistVec_comm, tvDistVec_eq_sup' heq.symm]
  exact Finset.sup'_le Finset.univ_nonempty _ fun K _ ↦ h K

/-- Bounding `tvDistVec ((P ^ m) z₀) d` from event-sum discrepancies against a distribution `d`.
-/
lemma tvDistVec_pow_le_of_forall_abs_sum_sub_le {α : Type*} [Fintype α] [DecidableEq α]
    {P : Matrix α α ℝ} (hP : IsStochasticMatrix P) {d : α → ℝ} (hd : IsProbDist d)
    (m : ℕ) (z₀ : α) {ε : ℝ} (h : ∀ K : Finset α, |∑ z ∈ K, (d z - (P ^ m) z₀ z)| ≤ ε) :
    tvDistVec ((P ^ m) z₀) d ≤ ε :=
  tvDistVec_le_of_forall_abs_sum_sub_le
    ((isProbDist_matrix_pow_row hP z₀ m).sum_eq_one.trans hd.sum_eq_one.symm) h

/-- Expectation difference bound for `IsProbDist` vectors via global oscillation and `tvDistVec`.
-/
lemma abs_expect_sub_le_tvDistVec_of_osc {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {f : α → ℝ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hf : ∀ x y : α, |f x - f y| ≤ Δ) :
    |∑ x : α, p x * f x - ∑ x : α, q x * f x| ≤ Δ * tvDistVec p q := by
  have hpt_p : ∀ x : α, (hp.toPMF x).toReal = p x := fun x ↦ by
    rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]
  have hpt_q : ∀ x : α, (hq.toPMF x).toReal = q x := fun x ↦ by
    rw [IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hq.nonneg x)]
  have htv : pmfTvDist hp.toPMF hq.toPMF = tvDistVec p q := by
    rw [pmfTvDist_def]
    simp_rw [hpt_p, hpt_q]
  have hosc := abs_expect_sub_le_pmfTvDist_of_osc hp.toPMF hq.toPMF hΔ hf
  simp_rw [hpt_p, hpt_q, htv] at hosc
  exact hosc

/-- Exact $m$-step transition-pair probability under the Dirac-started path law
`markovChainLaw (Measure.dirac z₀) (Matrix.rowStochastic.toKernel R)`. -/
theorem markovChainLaw_dirac_pair_real {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (R : Matrix.rowStochastic ℝ≥0 α) (P : Matrix α α ℝ)
    (hRP : R.val.map NNReal.toRealHom = P) (z₀ z z' : α) (m : ℕ) :
    (markovChainLaw (Measure.dirac z₀) (Matrix.rowStochastic.toKernel R)).real
        {y : ℕ → α | (y m, y (m + 1)) = (z, z')} =
      (P ^ m) z₀ z * P z z' := by
  set κ : Kernel α α := Matrix.rowStochastic.toKernel R
  have hpre : {y : ℕ → α | (y m, y (m + 1)) = (z, z')} =
      (fun y : ℕ → α ↦ (y m, y (m + 1))) ⁻¹' ({z} ×ˢ {z'}) := by
    ext y
    simp [Prod.ext_iff]
  have hmeas_pair : Measurable (fun y : ℕ → α ↦ (y m, y (m + 1))) :=
    (measurable_pi_apply m).prodMk (measurable_pi_apply (m + 1))
  have hmass : markovChainLaw (Measure.dirac z₀) κ {y : ℕ → α | (y m, y (m + 1)) = (z, z')} =
      (((R ^ m).val z₀ z : ℝ≥0) : ℝ≥0∞) * ((R.val z z' : ℝ≥0) : ℝ≥0∞) := by
    rw [hpre, ← Measure.map_apply hmeas_pair
        ((measurableSet_singleton z).prod (measurableSet_singleton z')),
      markovChainLaw_map_pair_succ, Measure.markovChainLaw_map_eval,
      Measure.compProd_apply_prod (measurableSet_singleton z) (measurableSet_singleton z'),
      lintegral_singleton, mul_comm, ← Matrix.rowStochastic.toKernel_pow,
      Matrix.rowStochastic.toKernel_apply_singleton,
      Measure.bind_apply (measurableSet_singleton z)
        (Matrix.rowStochastic.toKernel (R ^ m)).aemeasurable,
      lintegral_dirac' _ ((Matrix.rowStochastic.toKernel (R ^ m)).measurable_coe
        (measurableSet_singleton z)),
      Matrix.rowStochastic.toKernel_apply_singleton]
  have hpow : (R ^ m).val.map NNReal.toRealHom = P ^ m := by
    rw [SubmonoidClass.coe_pow, Matrix.map_pow, hRP]
  have hz₀ : (((R ^ m).val z₀ z : ℝ≥0) : ℝ) = (P ^ m) z₀ z :=
    congrArg (fun M : Matrix α α ℝ ↦ M z₀ z) hpow
  have hzz' : ((R.val z z' : ℝ≥0) : ℝ) = P z z' :=
    congrArg (fun M : Matrix α α ℝ ↦ M z z') hRP
  rw [measureReal_def, hmass, ENNReal.toReal_mul]
  change (((R ^ m).val z₀ z : ℝ≥0) : ℝ) * ((R.val z z' : ℝ≥0) : ℝ) = (P ^ m) z₀ z * P z z'
  rw [hz₀, hzz']

end StationaryPairAndTransitionMass

section DelayedConditionalMixing

private lemma measurableSet_pair_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (m : ℕ) (p : α × α) :
    MeasurableSet {y : ℕ → α | (y m, y (m + 1)) = p} := by
  have heq : {y : ℕ → α | (y m, y (m + 1)) = p} =
      (fun y : ℕ → α ↦ y m) ⁻¹' {p.1} ∩ (fun y : ℕ → α ↦ y (m + 1)) ⁻¹' {p.2} := by
    ext y
    simp [Prod.ext_iff]
  rw [heq]
  exact ((measurable_pi_apply m) (measurableSet_singleton p.1)).inter
    ((measurable_pi_apply (m + 1)) (measurableSet_singleton p.2))

private lemma measurableSet_piLE_preimage_shift_pair {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (m t : ℕ) (hmt : m + 1 ≤ t) (p : α × α) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ α) t]
      ((shift α)^[t - 1 - m] ⁻¹' {y : ℕ → α | (y m, y (m + 1)) = p}) := by
  have hpre : (shift α)^[t - 1 - m] ⁻¹' {y : ℕ → α | (y m, y (m + 1)) = p} =
      (fun x : ℕ → α ↦ x (t - 1)) ⁻¹' {p.1} ∩ (fun x : ℕ → α ↦ x t) ⁻¹' {p.2} := by
    ext x
    have hm1 : m + (t - 1 - m) = t - 1 := by omega
    have hm2 : m + 1 + (t - 1 - m) = t := by omega
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_singleton_iff,
      shift_iterate_apply, hm1, hm2, Prod.ext_iff]
  rw [hpre]
  have hm_prev : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) t]
      (fun x : ℕ → α ↦ x (t - 1)) :=
    (Filtration.adapted_piLE (X := fun _ : ℕ ↦ α) (t - 1)).mono
      ((Filtration.piLE (X := fun _ : ℕ ↦ α)).mono (Nat.sub_le t 1)) le_rfl
  have hm_curr : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) t]
      (fun x : ℕ → α ↦ x t) :=
    Filtration.adapted_piLE (X := fun _ : ℕ ↦ α) t
  exact (hm_prev (measurableSet_singleton p.1)).inter (hm_curr (measurableSet_singleton p.2))

private lemma pair_eval_eq_sum {α : Type*} [Fintype α] (m t : ℕ) (hmt : m + 1 ≤ t)
    (G : (ℕ → α) → α × α → ℝ) :
    (fun x : ℕ → α ↦ G x (x (t - 1), x t)) =
      ∑ p : α × α, fun x : ℕ → α ↦ G x p *
        ((shift α)^[t - 1 - m] ⁻¹' {y : ℕ → α | (y m, y (m + 1)) = p}).indicator
          (1 : (ℕ → α) → ℝ) x := by
  classical
  ext x
  rw [Finset.sum_apply]
  have hm1 : m + (t - 1 - m) = t - 1 := by omega
  have hm2 : m + 1 + (t - 1 - m) = t := by omega
  have hterm : ∀ p : α × α,
      G x p * ((shift α)^[t - 1 - m] ⁻¹' {y : ℕ → α | (y m, y (m + 1)) = p}).indicator
        (1 : (ℕ → α) → ℝ) x =
      if (x (t - 1), x t) = p then G x p else 0 := fun p ↦ by
    by_cases hp : (x (t - 1), x t) = p
    · have hx : x ∈ (shift α)^[t - 1 - m] ⁻¹' {y : ℕ → α | (y m, y (m + 1)) = p} := by
        rw [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply, shift_iterate_apply,
          hm1, hm2]
        exact hp
      rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hp h).symm
    · have hx : x ∉ (shift α)^[t - 1 - m] ⁻¹' {y : ℕ → α | (y m, y (m + 1)) = p} := by
        rw [Set.mem_preimage, Set.mem_ofPred_eq, shift_iterate_apply, shift_iterate_apply,
          hm1, hm2]
        exact hp
      rw [Set.indicator_of_notMem hx, mul_zero]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hp).symm
  simp_rw [hterm, Finset.sum_ite_eq]
  exact (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h).symm

lemma stronglyMeasurable_piLE_pair_eval {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (m t : ℕ) (hmt : m + 1 ≤ t) (G : (ℕ → α) → α × α → ℝ)
    (hG_meas : ∀ p : α × α,
      StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ α) (t - 1 - m)] (fun x ↦ G x p)) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ α) t]
      (fun x : ℕ → α ↦ G x (x (t - 1), x t)) := by
  let _ := Fintype.ofFinite α
  rw [pair_eval_eq_sum m t hmt G]
  refine Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦ ?_
  have h1 : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ α) t] (fun x ↦ G x p) :=
    (hG_meas p).mono ((Filtration.piLE (X := fun _ : ℕ ↦ α)).mono (by omega))
  have h2 : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ α) t]
      (((shift α)^[t - 1 - m] ⁻¹' {y : ℕ → α | (y m, y (m + 1)) = p}).indicator
        (1 : (ℕ → α) → ℝ)) :=
    StronglyMeasurable.indicator stronglyMeasurable_const
      (measurableSet_piLE_preimage_shift_pair m t hmt p)
  exact h1.mul h2

/-- $m$-delayed conditional expectation formula for adapted transition-pair functionals under a
finite-state homogeneous Markov chain. -/
theorem condExp_pair_shift_markovChainLaw {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (R : Matrix.rowStochastic ℝ≥0 α) (P : Matrix α α ℝ)
    (hRP : R.val.map NNReal.toRealHom = P)
    (ν : Measure α) [IsProbabilityMeasure ν] (m t : ℕ) (hmt : m + 1 ≤ t)
    (G : (ℕ → α) → α × α → ℝ)
    (hG_meas : ∀ p : α × α, StronglyMeasurable[Filtration.piLE (t - 1 - m)] (fun x ↦ G x p))
    {M₀ : ℝ} (hG_bdd : ∀ x p, |G x p| ≤ M₀) :
    (markovChainLaw ν (Matrix.rowStochastic.toKernel R))[
        fun x ↦ G x (x (t - 1), x t) | Filtration.piLE (t - 1 - m)] =ᵐ[
        markovChainLaw ν (Matrix.rowStochastic.toKernel R)]
      fun x ↦ ∑ z : α, ∑ z' : α, (P ^ m) (x (t - 1 - m)) z * P z z' * G x (z, z') := by
  set κ : Kernel α α := Matrix.rowStochastic.toKernel R
  set μ : Measure (ℕ → α) := markovChainLaw ν κ
  set k : ℕ := t - 1 - m
  let B : α × α → Set (ℕ → α) := fun p ↦ {y : ℕ → α | (y m, y (m + 1)) = p}
  let ind : α × α → (ℕ → α) → ℝ := fun p ↦ ((shift α)^[k] ⁻¹' B p).indicator (1 : (ℕ → α) → ℝ)
  have hB : ∀ p : α × α, MeasurableSet (B p) := fun p ↦ measurableSet_pair_eq m p
  have hS : ∀ p : α × α, MeasurableSet ((shift α)^[k] ⁻¹' B p) :=
    fun p ↦ (hB p).preimage (measurable_shift_iterate k)
  have hind_sm : ∀ p : α × α, StronglyMeasurable (ind p) :=
    fun p ↦ StronglyMeasurable.indicator stronglyMeasurable_const (hS p)
  have hind_int : ∀ p : α × α, Integrable (ind p) μ := fun p ↦
    Integrable.of_bound (hind_sm p).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      by_cases hx : x ∈ (shift α)^[k] ⁻¹' B p <;> simp [ind, hx])
  have hterm_int : ∀ p ∈ (Finset.univ : Finset (α × α)),
      Integrable (fun x ↦ G x p * ind p x) μ := fun p _ ↦ by
    have hsm : StronglyMeasurable (fun x ↦ G x p * ind p x) :=
      ((hG_meas p).mono (Filtration.le _ k)).mul (hind_sm p)
    refine Integrable.of_bound hsm.aestronglyMeasurable M₀ (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hind_abs : |ind p x| ≤ 1 := by
      by_cases hx : x ∈ (shift α)^[k] ⁻¹' B p <;> simp [ind, hx]
    calc |G x p| * |ind p x| ≤ M₀ * 1 :=
          mul_le_mul (hG_bdd x p) hind_abs (abs_nonneg _)
            ((abs_nonneg (G x p)).trans (hG_bdd x p))
      _ = M₀ := mul_one M₀
  have hsum_ce := condExp_finsetSum (μ := μ) hterm_int (Filtration.piLE k)
  have hterm_ce : ∀ p : α × α,
      μ[fun x ↦ G x p * ind p x | Filtration.piLE k] =ᵐ[μ]
        fun x ↦ G x p * ((P ^ m) (x k) p.1 * P p.1 p.2) := fun p ↦ by
    have hpull : μ[(fun x ↦ G x p) * ind p | Filtration.piLE k] =ᵐ[μ]
        (fun x ↦ G x p) * μ[ind p | Filtration.piLE k] :=
      condExp_mul_of_stronglyMeasurable_left (hG_meas p) (hterm_int p (Finset.mem_univ p))
        (hind_int p)
    have hmarkov := Measure.condExp_indicator_shift_iterate_markovChainLaw ν κ k (hB p)
    filter_upwards [hpull, hmarkov] with x hx1 hx2
    change μ[(fun x ↦ G x p) * ind p | Filtration.piLE k] x =
      G x p * ((P ^ m) (x k) p.1 * P p.1 p.2)
    rw [hx1, Pi.mul_apply]
    change G x p * (markovChainLaw ν κ)[((shift α)^[k] ⁻¹' B p).indicator 1 |
        Filtration.piLE k] x =
      G x p * ((P ^ m) (x k) p.1 * P p.1 p.2)
    rw [hx2]
    have hpair := markovChainLaw_dirac_pair_real R P hRP (x k) p.1 p.2 m
    simp only [Prod.mk.eta] at hpair
    change G x p * (markovChainLaw (Measure.dirac (x k))
        (Matrix.rowStochastic.toKernel R)).real {y : ℕ → α | (y m, y (m + 1)) = p} =
      G x p * ((P ^ m) (x k) p.1 * P p.1 p.2)
    rw [hpair]
  have hall : ∀ᵐ x ∂μ, ∀ p : α × α,
      μ[fun x ↦ G x p * ind p x | Filtration.piLE k] x =
        G x p * ((P ^ m) (x k) p.1 * P p.1 p.2) :=
    ae_all_iff.mpr hterm_ce
  rw [pair_eval_eq_sum m t hmt G]
  filter_upwards [hsum_ce, hall] with x hx_sum hx_term
  rw [hx_sum, Finset.sum_apply]
  calc ∑ p : α × α, μ[fun x ↦ G x p * ind p x | Filtration.piLE k] x
      = ∑ p : α × α, G x p * ((P ^ m) (x k) p.1 * P p.1 p.2) :=
        Finset.sum_congr rfl fun p _ ↦ hx_term p
    _ = ∑ z : α, ∑ z' : α, (P ^ m) (x k) z * P z z' * G x (z, z') := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun z' _ ↦ by ring

/-- Almost-sure $m$-delayed conditional expectation bound: if `stationaryPairExpect P d (G x) = 0`
and row $z_0$ of $P^m$ is within `ε_mix` of `d` in total variation, then
`|(markovChainLaw ν κ)[fun x ↦ G x (x (t - 1), x t) | Filtration.piLE (t - 1 - m)] x| ≤
2 * M₀ * ε_mix` almost surely. -/
theorem ae_abs_condExp_pair_markovChainLaw_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (R : Matrix.rowStochastic ℝ≥0 α) (P : Matrix α α ℝ)
    (hRP : R.val.map NNReal.toRealHom = P)
    (ν : Measure α) [IsProbabilityMeasure ν] {d : α → ℝ} (hd : IsProbDist d)
    (m t : ℕ) (hmt : m + 1 ≤ t) (G : (ℕ → α) → α × α → ℝ)
    (hG_meas : ∀ p : α × α, StronglyMeasurable[Filtration.piLE (t - 1 - m)] (fun x ↦ G x p))
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hG_bdd : ∀ x p, |G x p| ≤ M₀)
    (hG_stat : ∀ x, stationaryPairExpect P d (G x) = 0)
    {ε_mix : ℝ} (hmix : ∀ z₀ : α, tvDistVec ((P ^ m) z₀) d ≤ ε_mix) :
    ∀ᵐ x ∂(markovChainLaw ν (Matrix.rowStochastic.toKernel R)),
      |(markovChainLaw ν (Matrix.rowStochastic.toKernel R))[
          fun x ↦ G x (x (t - 1), x t) | Filtration.piLE (t - 1 - m)] x| ≤
        2 * M₀ * ε_mix := by
  have hP := isStochasticMatrix_of_rowStochastic_map R hRP
  filter_upwards [condExp_pair_shift_markovChainLaw R P hRP ν m t hmt G hG_meas hG_bdd]
    with x hx
  rw [hx]
  let h : α → ℝ := fun z ↦ ∑ z' : α, P z z' * G x (z, z')
  have h_le : ∀ z : α, |h z| ≤ M₀ := fun z ↦ calc
    |∑ z' : α, P z z' * G x (z, z')|
        ≤ ∑ z' : α, |P z z' * G x (z, z')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z' : α, P z z' * M₀ := Finset.sum_le_sum fun z' _ ↦ by
        rw [abs_mul, abs_of_nonneg (hP.nonneg z z')]
        exact mul_le_mul_of_nonneg_left (hG_bdd x (z, z')) (hP.nonneg z z')
    _ = M₀ := by rw [← Finset.sum_mul, hP.row_sum z, one_mul]
  have h_osc : ∀ z₁ z₂ : α, |h z₁ - h z₂| ≤ 2 * M₀ := fun z₁ z₂ ↦
    (abs_sub (h z₁) (h z₂)).trans (by linarith [h_le z₁, h_le z₂])
  have hsum_stat : ∑ z : α, d z * h z = 0 := by
    have hs := hG_stat x
    rw [stationaryPairExpect_def] at hs
    simpa only [h, Finset.mul_sum, mul_assoc] using hs
  have hsum_cur : ∑ z : α, ∑ z' : α, (P ^ m) (x (t - 1 - m)) z * P z z' * G x (z, z') =
      ∑ z : α, (P ^ m) (x (t - 1 - m)) z * h z := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [h, Finset.mul_sum, mul_assoc]
  rw [hsum_cur, ← sub_zero (∑ z : α, (P ^ m) (x (t - 1 - m)) z * h z), ← hsum_stat]
  have hprob_row := isProbDist_matrix_pow_row hP (x (t - 1 - m)) m
  exact (abs_expect_sub_le_tvDistVec_of_osc hprob_row hd
    (mul_nonneg zero_le_two hM₀) h_osc).trans
    (mul_le_mul_of_nonneg_left (hmix (x (t - 1 - m))) (mul_nonneg zero_le_two hM₀))

end DelayedConditionalMixing

section ResidueClassAzumaHoeffding

private def resCount (a b m r : ℕ) : ℕ :=
  if a + r ≤ b then (b - (a + r)) / (m + 1) + 1 else 0

private def resTime (a m r j : ℕ) : ℕ :=
  a + r + j * (m + 1)

private lemma lt_resCount_iff (a b m r j : ℕ) :
    j < resCount a b m r ↔ resTime a m r j ≤ b := by
  by_cases h : a + r ≤ b
  · simp only [resCount, resTime, h, ↓reduceIte, Nat.lt_succ_iff,
      Nat.le_div_iff_mul_le (Nat.succ_pos m), Nat.succ_eq_add_one]
    omega
  · simp only [resCount, resTime, h, ↓reduceIte, Nat.not_lt_zero, false_iff]
    omega

private lemma sum_Icc_eq_sum_range_resCount {β : Type*} [AddCommMonoid β] (a b m : ℕ)
    (f : ℕ → β) :
    ∑ t ∈ Finset.Icc a b, f t =
      ∑ r ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (resCount a b m r),
        f (resTime a m r j) := by
  refine Eq.trans ?_ (Finset.sum_sigma' (Finset.range (m + 1))
    (fun r ↦ Finset.range (resCount a b m r)) (fun r j ↦ f (resTime a m r j))).symm
  refine (Finset.sum_bij'
    (fun (p : Σ _ : ℕ, ℕ) _ ↦ resTime a m p.1 p.2)
    (fun (t : ℕ) _ ↦ (⟨(t - a) % (m + 1), (t - a) / (m + 1)⟩ : Σ _ : ℕ, ℕ))
    (fun p hp ↦ ?_) (fun t ht ↦ ?_) (fun p hp ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)).symm
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range, lt_resCount_iff] at hp
    exact Finset.mem_Icc.mpr ⟨by simp only [resTime]; omega, hp.2⟩
  · obtain ⟨hat, htb⟩ := Finset.mem_Icc.mp ht
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range, lt_resCount_iff]
    refine ⟨Nat.mod_lt _ (Nat.succ_pos m), ?_⟩
    have hdiv : (t - a) % (m + 1) + (t - a) / (m + 1) * (m + 1) = t - a := by
      rw [mul_comm, Nat.mod_add_div]
    simp only [resTime]
    omega
  · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
    have hmod : (resTime a m p.1 p.2 - a) % (m + 1) = p.1 := by
      simp only [resTime]
      rw [show a + p.1 + p.2 * (m + 1) - a = p.1 + p.2 * (m + 1) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1]
    have hquot : (resTime a m p.1 p.2 - a) / (m + 1) = p.2 := by
      simp only [resTime]
      rw [show a + p.1 + p.2 * (m + 1) - a = p.1 + p.2 * (m + 1) by omega,
        Nat.add_mul_div_right _ _ (Nat.succ_pos m), Nat.div_eq_of_lt hp.1, zero_add]
    exact Sigma.ext hmod (heq_of_eq hquot)
  · obtain ⟨hat, _⟩ := Finset.mem_Icc.mp ht
    have hdiv : (t - a) % (m + 1) + (t - a) / (m + 1) * (m + 1) = t - a := by
      rw [mul_comm, Nat.mod_add_div]
    simp only [resTime]
    omega

private def resFiltrationIdx (a m r : ℕ) : ℕ → ℕ
  | 0 => a + r - 1 - m
  | j + 1 => a + r + j * (m + 1)

private lemma resFiltrationIdx_mono (a m r : ℕ) : Monotone (resFiltrationIdx a m r) := by
  refine monotone_nat_of_le_succ fun j ↦ ?_
  cases j with
  | zero =>
    simp only [resFiltrationIdx, zero_mul, add_zero]
    omega
  | succ k =>
    simp only [resFiltrationIdx]
    nlinarith

private lemma resTime_sub_one_sub_eq (a m r j : ℕ) :
    resTime a m r j - 1 - m = resFiltrationIdx a m r j := by
  cases j with
  | zero => simp [resTime, resFiltrationIdx]
  | succ k =>
    simp only [resTime, resFiltrationIdx, Nat.add_mul, one_mul]
    omega

private noncomputable def resFiltration (α : Type*) [MeasurableSpace α] (a m r : ℕ) :
    Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ ↦ α)) where
  seq j := Filtration.piLE (X := fun _ : ℕ ↦ α) (resFiltrationIdx a m r j)
  mono' _ _ hij := (Filtration.piLE (X := fun _ : ℕ ↦ α)).mono (resFiltrationIdx_mono a m r hij)
  le' j := (Filtration.piLE (X := fun _ : ℕ ↦ α)).le (resFiltrationIdx a m r j)

private lemma ae_abs_condExp_le_bound {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsFiniteMeasure P] (hm : m ≤ m₀) {f : Ω → ℝ}
    (hf_int : Integrable f P) {M : ℝ} (hf_bdd : ∀ x, |f x| ≤ M) :
    ∀ᵐ x ∂P, |(P[f | m]) x| ≤ M := by
  have h1 := condExp_mono (m := m) (integrable_const (-M)) hf_int
    (ae_of_all _ fun x ↦ (abs_le.mp (hf_bdd x)).1)
  have h2 := condExp_mono (m := m) hf_int (integrable_const M)
    (ae_of_all _ fun x ↦ (abs_le.mp (hf_bdd x)).2)
  rw [condExp_const hm (-M)] at h1
  rw [condExp_const hm M] at h2
  filter_upwards [h1, h2] with x hlo hhi
  exact abs_le.mpr ⟨hlo, hhi⟩

private lemma resClass_azuma_abs_ge_le {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ]
    (m a b r : ℕ) (hma : m + 1 ≤ a) (G : ℕ → (ℕ → α) → α × α → ℝ) (B : ℕ → ℝ)
    (hB : ∀ t, 0 ≤ B t)
    (hG_meas : ∀ t ∈ Finset.Icc a b, ∀ p : α × α,
      StronglyMeasurable[Filtration.piLE (t - 1 - m)] (fun x ↦ G t x p))
    (hG_bdd : ∀ t ∈ Finset.Icc a b, ∀ x p, |G t x p| ≤ B t) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {x : ℕ → α | ε ≤ |∑ j ∈ Finset.range (resCount a b m r),
        (G (resTime a m r j) x (x (resTime a m r j - 1), x (resTime a m r j)) -
          (μ[fun y ↦ G (resTime a m r j) y (y (resTime a m r j - 1), y (resTime a m r j)) |
            Filtration.piLE (resTime a m r j - 1 - m)]) x)|} ≤
      2 * Real.exp (-ε ^ 2 /
        (8 * ∑ j ∈ Finset.range (resCount a b m r), (B (resTime a m r j)) ^ 2)) := by
  let n : ℕ := resCount a b m r
  let ℱ : Filtration ℕ (MeasurableSpace.pi (X := fun _ : ℕ ↦ α)) := resFiltration α a m r
  let X : ℕ → (ℕ → α) → ℝ := fun j y ↦
    if j < n then G (resTime a m r j) y (y (resTime a m r j - 1), y (resTime a m r j)) else 0
  let D : ℕ → (ℕ → α) → ℝ := fun j x ↦ X j x - (μ[X j | ℱ j]) x
  let c : ℕ → ℝ := fun j ↦ if j < n then 2 * B (resTime a m r j) else 0
  have hmem : ∀ j (hj : j < n), resTime a m r j ∈ Finset.Icc a b := fun j hj ↦
    Finset.mem_Icc.mpr ⟨by simp only [resTime]; omega, (lt_resCount_iff a b m r j).mp hj⟩
  have hX_meas : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j) := fun j ↦ by
    by_cases hj : j < n
    · simp only [X, hj, ↓reduceIte]
      change StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ α) (resTime a m r j)] _
      exact stronglyMeasurable_piLE_pair_eval m (resTime a m r j)
        (by simp only [resTime]; omega) (G (resTime a m r j)) (hG_meas _ (hmem j hj))
    · simp only [X, hj, ↓reduceIte]
      exact stronglyMeasurable_const
  have hX_int : ∀ j, Integrable (X j) μ := fun j ↦ by
    by_cases hj : j < n
    · exact Integrable.of_bound
        ((hX_meas j).mono (ℱ.le (j + 1))).aestronglyMeasurable (B (resTime a m r j))
        (ae_of_all _ fun x ↦ by
          simpa [X, hj, Real.norm_eq_abs] using
            hG_bdd _ (hmem j hj) x (x (resTime a m r j - 1), x (resTime a m r j)))
    · have h0 : X j = 0 := funext fun x ↦ by simp [X, hj]
      rw [h0]
      exact integrable_zero _ _ _
  have hD_adap : ∀ j, StronglyMeasurable[ℱ (j + 1)] (D j) := fun j ↦
    (hX_meas j).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ j)))
  have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ by
    by_cases hj : j < n <;> simp [c, hj, hB]
  have hD_bdd : ∀ j, ∀ᵐ x ∂μ, |D j x| ≤ c j := fun j ↦ by
    by_cases hj : j < n
    · have hX_bdd : ∀ x, |X j x| ≤ B (resTime a m r j) := fun x ↦ by
        simpa [X, hj] using hG_bdd _ (hmem j hj) x (x (resTime a m r j - 1), x (resTime a m r j))
      have hce := ae_abs_condExp_le_bound (ℱ.le j) (hX_int j) hX_bdd
      filter_upwards [hce] with x hx
      simpa only [c, hj, ↓reduceIte, D] using (abs_sub (X j x) ((μ[X j | ℱ j]) x)).trans
        (by linarith [hX_bdd x])
    · exact ae_of_all _ fun x ↦ by simp [D, X, hj, c]
  have hD_mart : ∀ j, μ[D j | ℱ j] =ᵐ[μ] 0 := fun j ↦ by
    have hce : μ[μ[X j | ℱ j] | ℱ j] = μ[X j | ℱ j] :=
      condExp_of_stronglyMeasurable (ℱ.le j) stronglyMeasurable_condExp integrable_condExp
    refine (condExp_sub (hX_int j) integrable_condExp _).trans ?_
    rw [hce]
    exact ae_of_all _ fun x ↦ by simp
  have haz := azuma_hoeffding_abs_ge_le hD_adap hc_nn hD_bdd hD_mart n hε
  have hsum_c : 2 * ∑ j ∈ Finset.range n, c j ^ 2 =
      8 * ∑ j ∈ Finset.range n, (B (resTime a m r j)) ^ 2 := by
    calc 2 * ∑ j ∈ Finset.range n, c j ^ 2
        = 2 * ∑ j ∈ Finset.range n, 4 * (B (resTime a m r j)) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjn : j < n := Finset.mem_range.mp hj
          simp only [c, hjn, ↓reduceIte]
          ring
      _ = 8 * ∑ j ∈ Finset.range n, (B (resTime a m r j)) ^ 2 := by
          rw [← Finset.mul_sum]; ring
  rw [hsum_c] at haz
  refine le_of_eq_of_le ?_ haz
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  suffices hsum : ∑ j ∈ Finset.range n, D j x =
      ∑ j ∈ Finset.range n,
        (G (resTime a m r j) x (x (resTime a m r j - 1), x (resTime a m r j)) -
          (μ[fun y ↦ G (resTime a m r j) y (y (resTime a m r j - 1), y (resTime a m r j)) |
            Filtration.piLE (resTime a m r j - 1 - m)]) x) by
    rw [hsum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hX_eq : X j = fun y ↦ G (resTime a m r j) y (y (resTime a m r j - 1), y (resTime a m r j)) :=
    funext fun y ↦ ite_eq_left_iff.mpr fun h ↦ absurd hjn h
  have hF_eq : ℱ j = Filtration.piLE (resTime a m r j - 1 - m) := by
    simp only [ℱ, resFiltration, resTime_sub_one_sub_eq]
  simp only [D, hX_eq, hF_eq]

private lemma sum_exp_split_le_cauchy_schwarz (m : ℕ) {S : Finset ℕ} (hSne : S.Nonempty)
    (hS_sub : S ⊆ Finset.range (m + 1)) {V : ℕ → ℝ} (hV : ∀ r ∈ S, 0 < V r)
    {V_tot η : ℝ} (hV_tot : ∑ r ∈ S, V r ≤ V_tot) (hη : 0 < η) :
    (∑ r ∈ S, 2 * Real.exp (-(η * √(V r) / ∑ r' ∈ S, √(V r')) ^ 2 / (8 * V r))) ≤
      2 * ((m : ℝ) + 1) * Real.exp (-η ^ 2 / (8 * ((m : ℝ) + 1) * V_tot)) := by
  set S_sqrt : ℝ := ∑ r' ∈ S, √(V r')
  have hS_pos : 0 < S_sqrt := Finset.sum_pos (fun r hr ↦ Real.sqrt_pos.mpr (hV r hr)) hSne
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun r ↦ √(V r))
  have h1 : (∑ r ∈ S, (1 : ℝ) * √(V r)) = S_sqrt := by simp [S_sqrt]
  have h2 : (∑ _r ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
  have h3 : (∑ r ∈ S, (√(V r)) ^ 2) = ∑ r ∈ S, V r :=
    Finset.sum_congr rfl fun r hr ↦ Real.sq_sqrt (hV r hr).le
  rw [h1, h2, h3] at hcs
  have hcard : (S.card : ℝ) ≤ (m : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card hS_sub).trans_eq (Finset.card_range (m + 1))
  have hV_sum_nn : 0 ≤ ∑ r ∈ S, V r := Finset.sum_nonneg fun r hr ↦ (hV r hr).le
  have hV_tot_nn : 0 ≤ V_tot := hV_sum_nn.trans hV_tot
  have hS_sq_le : S_sqrt ^ 2 ≤ ((m : ℝ) + 1) * V_tot :=
    hcs.trans (mul_le_mul hcard hV_tot hV_sum_nn (by positivity))
  have hexp : ∀ r ∈ S,
      Real.exp (-(η * √(V r) / S_sqrt) ^ 2 / (8 * V r)) ≤
        Real.exp (-η ^ 2 / (8 * ((m : ℝ) + 1) * V_tot)) := fun r hr ↦ by
    have hVr := hV r hr
    have heq : (η * √(V r) / S_sqrt) ^ 2 / (8 * V r) = η ^ 2 / (8 * S_sqrt ^ 2) := by
      have hsq : (√(V r)) ^ 2 = V r := Real.sq_sqrt hVr.le
      calc (η * √(V r) / S_sqrt) ^ 2 / (8 * V r)
          = (η ^ 2 * (√(V r)) ^ 2) / (8 * S_sqrt ^ 2 * V r) := by ring
        _ = (η ^ 2 * V r) / (8 * S_sqrt ^ 2 * V r) := by rw [hsq]
        _ = η ^ 2 / (8 * S_sqrt ^ 2) := by
            field_simp [hVr.ne', hS_pos.ne']
    rw [neg_div, neg_div, heq]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (sq_nonneg η) (by positivity)
      (by nlinarith [hS_sq_le, hV_tot_nn])
  calc ∑ r ∈ S, 2 * Real.exp (-(η * √(V r) / S_sqrt) ^ 2 / (8 * V r))
      ≤ ∑ _r ∈ S, 2 * Real.exp (-η ^ 2 / (8 * ((m : ℝ) + 1) * V_tot)) :=
        Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hexp r hr) zero_le_two
    _ = (S.card : ℝ) * (2 * Real.exp (-η ^ 2 / (8 * ((m : ℝ) + 1) * V_tot))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) * (2 * Real.exp (-η ^ 2 / (8 * ((m : ℝ) + 1) * V_tot))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * ((m : ℝ) + 1) * Real.exp (-η ^ 2 / (8 * ((m : ℝ) + 1) * V_tot)) := by ring

/-- **Residue-class Azuma–Hoeffding concentration inequality** for $m$-delayed adapted
transition-pair functionals `G t x (x (t - 1), x t)` with zero stationary pair expectation on
`Finset.Icc a b`. -/
theorem markovChainLaw_abs_sum_Icc_ge_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (R : Matrix.rowStochastic ℝ≥0 α) (P : Matrix α α ℝ)
    (hRP : R.val.map NNReal.toRealHom = P)
    (ν : Measure α) [IsProbabilityMeasure ν] {d : α → ℝ} (hd : IsProbDist d)
    (m a b : ℕ) (hma : m + 1 ≤ a)
    (G : ℕ → (ℕ → α) → α × α → ℝ) (B : ℕ → ℝ) (hB : ∀ t, 0 ≤ B t)
    (hG_meas : ∀ t ∈ Finset.Icc a b, ∀ p : α × α,
      StronglyMeasurable[Filtration.piLE (t - 1 - m)] (fun x ↦ G t x p))
    (hG_bdd : ∀ t ∈ Finset.Icc a b, ∀ x p, |G t x p| ≤ B t)
    (hG_stat : ∀ t ∈ Finset.Icc a b, ∀ x, stationaryPairExpect P d (G t x) = 0)
    {ε_mix : ℝ} (hmix : ∀ z₀ : α, tvDistVec ((P ^ m) z₀) d ≤ ε_mix)
    {η : ℝ} (hη : 0 < η) :
    (markovChainLaw ν (Matrix.rowStochastic.toKernel R)).real
        {x : ℕ → α | η + 2 * ε_mix * ∑ t ∈ Finset.Icc a b, B t ≤
          |∑ t ∈ Finset.Icc a b, G t x (x (t - 1), x t)|} ≤
      2 * ((m : ℝ) + 1) *
        Real.exp (-η ^ 2 / (8 * ((m : ℝ) + 1) * ∑ t ∈ Finset.Icc a b, (B t) ^ 2)) := by
  classical
  set κ : Kernel α α := Matrix.rowStochastic.toKernel R
  set μ : Measure (ℕ → α) := markovChainLaw ν κ
  set V_tot : ℝ := ∑ t ∈ Finset.Icc a b, (B t) ^ 2
  have hV_tot_nn : 0 ≤ V_tot := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hV_tot_nn with hV0 | hV_pos
  · have hBt0 : ∀ t ∈ Finset.Icc a b, B t = 0 := fun t ht ↦ by
      have hsq : (B t) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hV0.symm t ht
      exact sq_eq_zero_iff.mp hsq
    have hG0 : ∀ t ∈ Finset.Icc a b, ∀ x p, G t x p = 0 := fun t ht x p ↦
      abs_nonpos_iff.mp ((hG_bdd t ht x p).trans_eq (hBt0 t ht))
    have hBsum0 : ∑ t ∈ Finset.Icc a b, B t = 0 := Finset.sum_eq_zero hBt0
    have hempty : {x : ℕ → α | η + 2 * ε_mix * ∑ t ∈ Finset.Icc a b, B t ≤
        |∑ t ∈ Finset.Icc a b, G t x (x (t - 1), x t)|} = ∅ := by
      ext x
      have hGsum0 : ∑ t ∈ Finset.Icc a b, G t x (x (t - 1), x t) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ hG0 t ht x _
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, hBsum0, mul_zero,
        add_zero, hGsum0, abs_zero]
      exact hη
    rw [hempty, measureReal_empty]
    positivity
  · let V : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.range (resCount a b m r), (B (resTime a m r j)) ^ 2
    have hV_sum : ∑ r ∈ Finset.range (m + 1), V r = V_tot :=
      (sum_Icc_eq_sum_range_resCount a b m (fun t ↦ (B t) ^ 2)).symm
    let R_pos : Finset ℕ := (Finset.range (m + 1)).filter (fun r ↦ 0 < V r)
    have hR_pos_ne : R_pos.Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      have h0 : ∀ r ∈ Finset.range (m + 1), V r = 0 := fun r hr ↦ by
        have hVnn : 0 ≤ V r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        by_contra hne
        have hpos : 0 < V r := lt_of_le_of_ne hVnn (Ne.symm hne)
        have hmem : r ∈ R_pos := Finset.mem_filter.mpr ⟨hr, hpos⟩
        rw [hE] at hmem
        exact Finset.notMem_empty r hmem
      have hzero : V_tot = 0 := hV_sum.symm.trans (Finset.sum_eq_zero h0)
      linarith
    let S_sqrt : ℝ := ∑ r ∈ R_pos, √(V r)
    let η_r : ℕ → ℝ := fun r ↦ η * √(V r) / S_sqrt
    have hS_pos : 0 < S_sqrt := Finset.sum_pos (fun r hr ↦
      Real.sqrt_pos.mpr (Finset.mem_filter.mp hr).2) hR_pos_ne
    have hη_sum : ∑ r ∈ R_pos, η_r r = η := by
      simp only [η_r, ← Finset.sum_div, ← Finset.mul_sum]
      change η * S_sqrt / S_sqrt = η
      exact mul_div_cancel_right₀ η hS_pos.ne'
    let D : ℕ → (ℕ → α) → ℝ := fun t x ↦
      G t x (x (t - 1), x t) -
        (μ[fun y ↦ G t y (y (t - 1), y t) | Filtration.piLE (t - 1 - m)]) x
    let C : ℕ → (ℕ → α) → ℝ := fun t x ↦
      (μ[fun y ↦ G t y (y (t - 1), y t) | Filtration.piLE (t - 1 - m)]) x
    have hC_ae : ∀ t ∈ Finset.Icc a b, ∀ᵐ x ∂μ, |C t x| ≤ 2 * B t * ε_mix := fun t ht ↦
      ae_abs_condExp_pair_markovChainLaw_le R P hRP ν hd m t
        (hma.trans (Finset.mem_Icc.mp ht).1) (G t) (hG_meas t ht) (hB t) (hG_bdd t ht)
        (hG_stat t ht) hmix
    have hC_all : ∀ᵐ x ∂μ, ∀ t ∈ Finset.Icc a b, |C t x| ≤ 2 * B t * ε_mix :=
      (ae_ball_iff (Finset.Icc a b).countable_toSet).mpr hC_ae
    have hV0_ae : ∀ r ∈ Finset.range (m + 1), r ∉ R_pos →
        ∀ᵐ x ∂μ, ∑ j ∈ Finset.range (resCount a b m r), D (resTime a m r j) x = 0 :=
      fun r hr hr_not ↦ by
        have hVr_le : V r ≤ 0 := by
          have := Finset.mem_filter.not.mp hr_not
          push Not at this
          exact this hr
        have hVr0 : V r = 0 := le_antisymm hVr_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hBj0 : ∀ j ∈ Finset.range (resCount a b m r), B (resTime a m r j) = 0 := fun j hj ↦
          sq_eq_zero_iff.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hVr0 j hj)
        have hDj_ae : ∀ j ∈ Finset.range (resCount a b m r),
            ∀ᵐ x ∂μ, D (resTime a m r j) x = 0 := fun j hj ↦ by
          have ht_mem : resTime a m r j ∈ Finset.Icc a b := Finset.mem_Icc.mpr
            ⟨by simp only [resTime]; omega, (lt_resCount_iff a b m r j).mp (Finset.mem_range.mp hj)⟩
          have hG0 : (fun y : ℕ → α ↦ G (resTime a m r j) y
              (y (resTime a m r j - 1), y (resTime a m r j))) = 0 := funext fun y ↦
            abs_nonpos_iff.mp ((hG_bdd _ ht_mem y _).trans_eq (hBj0 j hj))
          have hce : μ[fun y ↦ G (resTime a m r j) y
              (y (resTime a m r j - 1), y (resTime a m r j)) |
              Filtration.piLE (resTime a m r j - 1 - m)] = 0 := by
            rw [hG0, condExp_zero]
          exact ae_of_all _ fun x ↦ by
            dsimp only [D]
            rw [congrFun hG0 x, hce, Pi.zero_apply, sub_zero]
        filter_upwards [(ae_ball_iff (Finset.range (resCount a b m r)).countable_toSet).mpr hDj_ae]
          with x hx
        exact Finset.sum_eq_zero hx
    have hV0_all : ∀ᵐ x ∂μ, ∀ r ∈ Finset.range (m + 1), r ∉ R_pos →
        ∑ j ∈ Finset.range (resCount a b m r), D (resTime a m r j) x = 0 := by
      refine (ae_ball_iff (Finset.range (m + 1)).countable_toSet).mpr fun r hr ↦ ?_
      by_cases hmem : r ∈ R_pos
      · exact ae_of_all _ fun _ hnot ↦ absurd hmem hnot
      · exact (hV0_ae r hr hmem).mono fun _ hx _ ↦ hx
    let E_bad : Set (ℕ → α) :=
      ⋃ r ∈ R_pos, {x : ℕ → α | η_r r ≤ |∑ j ∈ Finset.range (resCount a b m r),
        D (resTime a m r j) x|}
    have hsub_ae : ∀ᵐ x ∂μ,
        x ∈ {x : ℕ → α | η + 2 * ε_mix * ∑ t ∈ Finset.Icc a b, B t ≤
          |∑ t ∈ Finset.Icc a b, G t x (x (t - 1), x t)|} → x ∈ E_bad := by
      filter_upwards [hC_all, hV0_all] with x hxC hx0 hx_lhs
      change η + 2 * ε_mix * ∑ t ∈ Finset.Icc a b, B t ≤
        |∑ t ∈ Finset.Icc a b, G t x (x (t - 1), x t)| at hx_lhs
      have hsplit : ∑ t ∈ Finset.Icc a b, G t x (x (t - 1), x t) =
          ∑ t ∈ Finset.Icc a b, D t x + ∑ t ∈ Finset.Icc a b, C t x := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by simp [D, C]
      have hC_bd : |∑ t ∈ Finset.Icc a b, C t x| ≤ 2 * ε_mix * ∑ t ∈ Finset.Icc a b, B t := by
        calc |∑ t ∈ Finset.Icc a b, C t x|
            ≤ ∑ t ∈ Finset.Icc a b, |C t x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.Icc a b, 2 * B t * ε_mix := Finset.sum_le_sum fun t ht ↦ hxC t ht
          _ = 2 * ε_mix * ∑ t ∈ Finset.Icc a b, B t := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hD_ge : η ≤ |∑ t ∈ Finset.Icc a b, D t x| := by
        have htri := abs_add_le (∑ t ∈ Finset.Icc a b, D t x) (∑ t ∈ Finset.Icc a b, C t x)
        rw [← hsplit] at htri
        linarith
      have hres_le : |∑ t ∈ Finset.Icc a b, D t x| ≤
          ∑ r ∈ R_pos, |∑ j ∈ Finset.range (resCount a b m r), D (resTime a m r j) x| := by
        rw [sum_Icc_eq_sum_range_resCount a b m (fun t ↦ D t x)]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        have hfilt : R_pos ⊆ Finset.range (m + 1) := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hfilt]
        have h0s : ∑ r ∈ Finset.range (m + 1) \ R_pos,
            |∑ j ∈ Finset.range (resCount a b m r), D (resTime a m r j) x| = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            rw [Finset.mem_sdiff] at hr
            rw [hx0 r hr.1 hr.2, abs_zero]
        rw [h0s, zero_add]
      have hexists : ∃ r ∈ R_pos,
          η_r r ≤ |∑ j ∈ Finset.range (resCount a b m r), D (resTime a m r j) x| := by
        by_contra hno
        push Not at hno
        have hlt := Finset.sum_lt_sum_of_nonempty hR_pos_ne hno
        rw [hη_sum] at hlt
        linarith
      rcases hexists with ⟨r, hr, hr_le⟩
      exact Set.mem_iUnion₂.mpr ⟨r, hr, hr_le⟩
    have hmeas_le : μ.real {x : ℕ → α | η + 2 * ε_mix * ∑ t ∈ Finset.Icc a b, B t ≤
          |∑ t ∈ Finset.Icc a b, G t x (x (t - 1), x t)|} ≤ μ.real E_bad :=
      ENNReal.toReal_mono (measure_ne_top μ E_bad) (measure_mono_ae hsub_ae)
    have hunion : μ.real E_bad ≤ ∑ r ∈ R_pos, μ.real {x : ℕ → α |
        η_r r ≤ |∑ j ∈ Finset.range (resCount a b m r), D (resTime a m r j) x|} :=
      measureReal_biUnion_finset_le R_pos _
    have hres_az : ∑ r ∈ R_pos, μ.real {x : ℕ → α |
          η_r r ≤ |∑ j ∈ Finset.range (resCount a b m r), D (resTime a m r j) x|} ≤
        ∑ r ∈ R_pos, 2 * Real.exp (-(η_r r) ^ 2 / (8 * V r)) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hηr_nn : 0 ≤ η_r r := div_nonneg (mul_nonneg hη.le (Real.sqrt_nonneg _)) hS_pos.le
      exact resClass_azuma_abs_ge_le μ m a b r hma G B hB hG_meas hG_bdd hηr_nn
    have hcs := sum_exp_split_le_cauchy_schwarz m hR_pos_ne (Finset.filter_subset _ _)
      (fun r hr ↦ (Finset.mem_filter.mp hr).2)
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans_eq hV_sum) hη
    exact hmeas_le.trans (hunion.trans (hres_az.trans hcs))

/-- Deterministic-weight specialization of `markovChainLaw_abs_sum_Icc_ge_le` for functions
`g : ℕ → α × α → ℝ` depending only on the transition pair `(x (t - 1), x t)`. -/
theorem markovChainLaw_abs_sum_Icc_ge_le_of_stationaryPairExpect_eq_zero
    {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (R : Matrix.rowStochastic ℝ≥0 α) (P : Matrix α α ℝ)
    (hRP : R.val.map NNReal.toRealHom = P)
    (ν : Measure α) [IsProbabilityMeasure ν] {d : α → ℝ} (hd : IsProbDist d)
    (m a b : ℕ) (hma : m + 1 ≤ a)
    (g : ℕ → α × α → ℝ) (B : ℕ → ℝ) (hB : ∀ t, 0 ≤ B t)
    (hg_bdd : ∀ t ∈ Finset.Icc a b, ∀ p : α × α, |g t p| ≤ B t)
    (hg_stat : ∀ t ∈ Finset.Icc a b, stationaryPairExpect P d (g t) = 0)
    {ε_mix : ℝ} (hmix : ∀ z₀ : α, tvDistVec ((P ^ m) z₀) d ≤ ε_mix)
    {η : ℝ} (hη : 0 < η) :
    (markovChainLaw ν (Matrix.rowStochastic.toKernel R)).real
        {x : ℕ → α | η + 2 * ε_mix * ∑ t ∈ Finset.Icc a b, B t ≤
          |∑ t ∈ Finset.Icc a b, g t (x (t - 1), x t)|} ≤
      2 * ((m : ℝ) + 1) *
        Real.exp (-η ^ 2 / (8 * ((m : ℝ) + 1) * ∑ t ∈ Finset.Icc a b, (B t) ^ 2)) :=
  markovChainLaw_abs_sum_Icc_ge_le R P hRP ν hd m a b hma (fun t _ p ↦ g t p) B hB
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun t ht _ p ↦ hg_bdd t ht p)
    (fun t ht _ ↦ hg_stat t ht) hmix hη

private lemma NetworkMDP.stateActionRowStochastic_val_map {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [DecidableEq (JointState S × JointAction A)] (M : NetworkMDP V G S A) (ζ : Policy V S A) :
    (M.stateActionRowStochastic ζ).val.map NNReal.toRealHom = M.stateActionTransMat ζ := by
  ext z z'
  rfl

/-- State-action Markov-chain Azuma–Hoeffding concentration inequality for any $\sigma$-regular
policy $\zeta$ of a `NetworkMDP` under `HasExplorativeBasePolicy M`, directly consuming the
geometric mixing constants $K_1, K_2$ from `NetworkMDP.stateAction_geometric_mixing`. -/
theorem NetworkMDP.stateAction_azuma_Icc_ge_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq (JointState S)] [DecidableEq (JointAction A)]
    [MeasurableSpace (JointState S × JointAction A)]
    [MeasurableSingletonClass (JointState S × JointAction A)]
    (M : NetworkMDP V G S A) (hMC : HasExplorativeBasePolicy M)
    {σ : ℝ} {ζ : Policy V S A} (hζ : IsPolicySigmaRegular σ ζ)
    {K₁ K₂ : ℝ}
    (hmix : ∀ (z' : JointState S × JointAction A) (t : ℕ),
      tvDistVec (((M.stateActionTransMat ζ) ^ t) z') (M.stateActionStationary ζ) ≤
        K₁ * Real.exp (-(t : ℝ) / K₂))
    (ν : Measure (JointState S × JointAction A)) [IsProbabilityMeasure ν]
    (m a b : ℕ) (hma : m + 1 ≤ a)
    (G_fn : ℕ → (ℕ → JointState S × JointAction A) →
      (JointState S × JointAction A) × (JointState S × JointAction A) → ℝ)
    (B : ℕ → ℝ) (hB : ∀ t, 0 ≤ B t)
    (hG_meas : ∀ t ∈ Finset.Icc a b, ∀ p,
      StronglyMeasurable[Filtration.piLE (t - 1 - m)] (fun x ↦ G_fn t x p))
    (hG_bdd : ∀ t ∈ Finset.Icc a b, ∀ x p, |G_fn t x p| ≤ B t)
    (hG_stat : ∀ t ∈ Finset.Icc a b, ∀ x,
      stationaryPairExpect (M.stateActionTransMat ζ) (M.stateActionStationary ζ) (G_fn t x) = 0)
    {η : ℝ} (hη : 0 < η) :
    (markovChainLaw ν (Matrix.rowStochastic.toKernel (M.stateActionRowStochastic ζ))).real
        {x | η + 2 * (K₁ * Real.exp (-(m : ℝ) / K₂)) * ∑ t ∈ Finset.Icc a b, B t ≤
          |∑ t ∈ Finset.Icc a b, G_fn t x (x (t - 1), x t)|} ≤
      2 * ((m : ℝ) + 1) * Real.exp
        (-η ^ 2 / (8 * ((m : ℝ) + 1) * ∑ t ∈ Finset.Icc a b, (B t) ^ 2)) := by
  set δ : ℝ := (Real.exp ((Fintype.card V : ℝ) * σ) * ∏ i : V, (Fintype.card (A i) : ℝ))⁻¹
  have hδ : 0 < δ := inv_exp_card_mul_prod_card_pos A σ
  have hpi : ζ ∈ PiDelta S A δ := mem_piDelta_of_isPolicySigmaRegular hζ
  have hd : IsProbDist (M.stateActionStationary ζ) :=
    M.isProbDist_stateActionStationary hMC hδ hpi
  exact markovChainLaw_abs_sum_Icc_ge_le (M.stateActionRowStochastic ζ)
    (M.stateActionTransMat ζ) (M.stateActionRowStochastic_val_map ζ) ν hd m a b hma G_fn B hB
    hG_meas hG_bdd hG_stat (fun z₀ ↦ hmix z₀ m) hη

end ResidueClassAzumaHoeffding

end Papers.arxiv_2211_17116
