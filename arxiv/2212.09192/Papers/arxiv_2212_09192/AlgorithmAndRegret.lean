module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongda Hu, Arthur Charpentier, Mario
   Ghossoub, Alexander Schied, "Multiarmed Bandits Problem Under the Mean-Variance Setting",
   arXiv:2212.09192, https://arxiv.org/abs/2212.09192. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09192.Concentration

/-!
# Multi-Armed Bandits Under the Mean-Variance Setting: Algorithms and Regret Bounds

This module formalizes the Risk-Aware Lower Confidence Bound (RALCB) algorithm, the benchmark
Mean-Variance Lower Confidence Bound (MVLCB) algorithm, deterministic and expected regret
decompositions, expected and high-probability bounds on suboptimal arm pulls, and the main
expected-regret, consistency, and high-probability regret theorems.

## Main declarations

- History statistics and deterministic argmin: `histPullCount`, `histSampleMean`, `histSampleVar`,
  `histSampleMeanVar`, `finArgminPrefix`, `finArgmin`, `suboptArms`.
- Algorithms: `ralcbScore`, `ralcbScore_one`, `ralcbScore_zero`, `ralcbPolicy`,
  `measurable_ralcbPolicy`, `armSeq_ralcbPolicy_lt`, `pullCount_ralcbPolicy_ge_one`,
  `ralcbIndex_le_of_armSeq_eq`, `mvlcbScore`, `mvlcbPolicy`, `measurable_mvlcbPolicy`.
- Regret decompositions: `eq7_regret_decomposition`, `eq10_expected_regret_bound`,
  `expected_learningRegret_ge`.
- Suboptimal pull bounds: `lem4_expected_pulls_bound`, `lem4_pullCount_tail_bound`.
- Main regret and consistency theorems: `thm1_expected_regret_bound`,
  `thm1_expected_regret_mono_theta`, `thm1_tendsto_expected_regret_zero`,
  `thm1_tendsto_expected_policyMeanVar`, `thm2_goodEvent_regret_bound`,
  `thm2_goodEvent_regret_bound_ralcb`, `thm2_repaired_high_prob_regret_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09192

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

section HistoryStatistics

/-- Number of times arm `i` appears in a finite `(arm, reward)` history `h`. -/
def histPullCount {K t : ℕ} (h : Fin t → Fin K × ℝ) (i : Fin K) : ℕ :=
  ∑ r : Fin t, if (h r).1 = i then 1 else 0

/-- Unfolding lemma for `histPullCount`. -/
theorem histPullCount_def {K t : ℕ} (h : Fin t → Fin K × ℝ) (i : Fin K) :
    histPullCount h i = ∑ r : Fin t, if (h r).1 = i then 1 else 0 := rfl

/-- Empirical sample mean of rewards for arm `i` computed from history `h`. -/
noncomputable def histSampleMean {K t : ℕ} (h : Fin t → Fin K × ℝ) (i : Fin K) : ℝ :=
  (∑ r : Fin t, if (h r).1 = i then (h r).2 else 0) / (histPullCount h i : ℝ)

/-- Unfolding lemma for `histSampleMean`. -/
theorem histSampleMean_def {K t : ℕ} (h : Fin t → Fin K × ℝ) (i : Fin K) :
    histSampleMean h i =
      (∑ r : Fin t, if (h r).1 = i then (h r).2 else 0) / (histPullCount h i : ℝ) := rfl

/-- Empirical sample variance of rewards for arm `i` computed from history `h`. -/
noncomputable def histSampleVar {K t : ℕ} (h : Fin t → Fin K × ℝ) (i : Fin K) : ℝ :=
  (∑ r : Fin t, if (h r).1 = i then ((h r).2 - histSampleMean h i) ^ 2 else 0) /
    (histPullCount h i : ℝ)

/-- Unfolding lemma for `histSampleVar`. -/
theorem histSampleVar_def {K t : ℕ} (h : Fin t → Fin K × ℝ) (i : Fin K) :
    histSampleVar h i =
      (∑ r : Fin t, if (h r).1 = i then ((h r).2 - histSampleMean h i) ^ 2 else 0) /
        (histPullCount h i : ℝ) := rfl

/-- Empirical sample mean-variance objective of arm `i` computed from history `h`. -/
noncomputable def histSampleMeanVar {K t : ℕ} (h : Fin t → Fin K × ℝ) (ρ : ℝ) (i : Fin K) : ℝ :=
  meanVar ρ (histSampleMean h i) (histSampleVar h i)

/-- Unfolding lemma for `histSampleMeanVar`. -/
theorem histSampleMeanVar_def {K t : ℕ} (h : Fin t → Fin K × ℝ) (ρ : ℝ) (i : Fin K) :
    histSampleMeanVar h ρ i = meanVar ρ (histSampleMean h i) (histSampleVar h i) := rfl

/-- Measurability of `histPullCount` as a function of the history `h`. -/
theorem measurable_histPullCount (K t : ℕ) (i : Fin K) :
    Measurable (fun h : Fin t → Fin K × ℝ ↦ histPullCount h i) :=
  Finset.measurable_sum _ fun r _ ↦ Measurable.ite
    (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply r)) measurable_const)
    measurable_const measurable_const

/-- Measurability of `histSampleMean` as a function of the history `h`. -/
theorem measurable_histSampleMean (K t : ℕ) (i : Fin K) :
    Measurable (fun h : Fin t → Fin K × ℝ ↦ histSampleMean h i) :=
  (Finset.measurable_sum _ fun r _ ↦ Measurable.ite
    (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply r)) measurable_const)
    (measurable_snd.comp (measurable_pi_apply r)) measurable_const).div
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_histPullCount K t i))

/-- Measurability of `histSampleVar` as a function of the history `h`. -/
theorem measurable_histSampleVar (K t : ℕ) (i : Fin K) :
    Measurable (fun h : Fin t → Fin K × ℝ ↦ histSampleVar h i) :=
  (Finset.measurable_sum _ fun r _ ↦ Measurable.ite
    (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply r)) measurable_const)
    (((measurable_snd.comp (measurable_pi_apply r)).sub
      (measurable_histSampleMean K t i)).pow_const 2) measurable_const).div
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_histPullCount K t i))

/-- Measurability of `histSampleMeanVar` as a function of the history `h`. -/
theorem measurable_histSampleMeanVar (K t : ℕ) (ρ : ℝ) (i : Fin K) :
    Measurable (fun h : Fin t → Fin K × ℝ ↦ histSampleMeanVar h ρ i) :=
  (measurable_const.mul (measurable_histSampleVar K t i)).sub
    (measurable_const.mul (measurable_histSampleMean K t i))

private lemma pullCount_eq_sum_local {K : ℕ} {Ω : Type*} (π : CausalPolicy K)
    (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) (n : ℕ) (ω : Ω) :
    pullCount π X i n ω = ∑ r ∈ Finset.range n, if armSeq π X r ω = i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ m ih => rw [pullCount_add_one, Finset.sum_range_succ, ih]

/-- `histPullCount` evaluated on `armHistory π X t ω` agrees with `pullCount π X i t ω`. -/
theorem histPullCount_armHistory {K : ℕ} {Ω : Type*} (π : CausalPolicy K)
    (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (ω : Ω) (i : Fin K) :
    histPullCount (armHistory π X t ω) i = pullCount π X i t ω := by
  rw [histPullCount_def, pullCount_eq_sum_local,
    ← Fin.sum_univ_eq_sum_range (fun r ↦ if armSeq π X r ω = i then 1 else 0)]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [armHistory_apply]

private lemma sum_armHistory_reward_eq {K : ℕ} {Ω : Type*} (π : CausalPolicy K)
    (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (ω : Ω) (i : Fin K) (g : ℝ → ℝ) :
    (∑ r : Fin t, if (armHistory π X t ω r).1 = i then g (armHistory π X t ω r).2 else 0) =
      ∑ s ∈ Finset.range (pullCount π X i t ω), g (X s i ω) := by
  have h1 : (∑ r : Fin t,
      if (armHistory π X t ω r).1 = i then g (armHistory π X t ω r).2 else 0) =
      ∑ r ∈ Finset.range t, if armSeq π X r ω = i then g (obsReward π X r ω) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun r ↦ if armSeq π X r ω = i then g (obsReward π X r ω) else 0)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [armHistory_apply]
  rw [h1, show (∑ r ∈ Finset.range t, if armSeq π X r ω = i then g (obsReward π X r ω) else 0) =
      ∑ r ∈ Finset.range t, if armSeq π X r ω = i then
        g (X (pullCount π X (armSeq π X r ω) r ω) (armSeq π X r ω) ω) else 0 from rfl,
    sum_pullCount_apply π X (fun s j ω₀ ↦ if j = i then g (X s j ω₀) else 0) t ω]
  exact (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hji ↦ by simp [hji]).trans
    (by simp)

/-- `histSampleMean` evaluated on `armHistory π X t ω` agrees with `sampleMean`. -/
theorem histSampleMean_armHistory {K : ℕ} {Ω : Type*} (π : CausalPolicy K)
    (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (ω : Ω) (i : Fin K) :
    histSampleMean (armHistory π X t ω) i = sampleMean (fun r ↦ X r i) (pullCount π X i t ω) ω := by
  rw [histSampleMean_def, sampleMean_def, histPullCount_armHistory]
  simpa using congrArg (· / (pullCount π X i t ω : ℝ)) (sum_armHistory_reward_eq π X t ω i id)

/-- `histSampleVar` evaluated on `armHistory π X t ω` agrees with `sampleVar`. -/
theorem histSampleVar_armHistory {K : ℕ} {Ω : Type*} (π : CausalPolicy K)
    (X : ℕ → Fin K → Ω → ℝ) (t : ℕ) (ω : Ω) (i : Fin K) :
    histSampleVar (armHistory π X t ω) i = sampleVar (fun r ↦ X r i) (pullCount π X i t ω) ω := by
  rw [histSampleVar_def, sampleVar_def, histPullCount_armHistory, histSampleMean_armHistory,
    sum_armHistory_reward_eq π X t ω i
      (fun y ↦ (y - sampleMean (fun r ↦ X r i) (pullCount π X i t ω) ω) ^ 2)]

/-- `histSampleMeanVar` evaluated on `armHistory π X t ω` agrees with `sampleMeanVar`. -/
theorem histSampleMeanVar_armHistory {K : ℕ} {Ω : Type*} (π : CausalPolicy K)
    (X : ℕ → Fin K → Ω → ℝ) (ρ : ℝ) (t : ℕ) (ω : Ω) (i : Fin K) :
    histSampleMeanVar (armHistory π X t ω) ρ i =
      sampleMeanVar (fun r ↦ X r i) ρ (pullCount π X i t ω) ω := by
  rw [histSampleMeanVar_def, sampleMeanVar_def, histSampleMean_armHistory, histSampleVar_armHistory]

/-- Prefix tie-breaking minimizer of `f : Fin K → ℝ` over indices `0, ..., min m (K - 1)`. -/
noncomputable def finArgminPrefix {K : ℕ} [NeZero K] (f : Fin K → ℝ) : ℕ → Fin K
  | 0 => 0
  | m + 1 =>
    let best := finArgminPrefix f m
    if h : m + 1 < K then if f ⟨m + 1, h⟩ < f best then ⟨m + 1, h⟩ else best else best

/-- Deterministic tie-breaking minimizer over `Fin K`, returning the smallest index achieving the
minimum value of `f : Fin K → ℝ`. -/
noncomputable def finArgmin {K : ℕ} [NeZero K] (f : Fin K → ℝ) : Fin K :=
  finArgminPrefix f (K - 1)

private lemma finArgminPrefix_le {K : ℕ} [NeZero K] (f : Fin K → ℝ) (m : ℕ) :
    ∀ j : Fin K, j.1 ≤ m → f (finArgminPrefix f m) ≤ f j := by
  induction m with
  | zero => intro j hj; have : j = 0 := Fin.ext (Nat.le_zero.mp hj); subst this; exact le_rfl
  | succ m ih =>
    intro j hj; dsimp [finArgminPrefix]; split_ifs with hk hlt
    · rcases hj.eq_or_lt with heq | hlt'
      · have : j = ⟨m + 1, hk⟩ := Fin.ext heq; subst this; exact le_rfl
      · exact hlt.le.trans (ih j (Nat.lt_succ_iff.mp hlt'))
    · rcases hj.eq_or_lt with heq | hlt'
      · have : j = ⟨m + 1, hk⟩ := Fin.ext heq; subst this; exact not_lt.mp hlt
      · exact ih j (Nat.lt_succ_iff.mp hlt')
    · exact ih j (Nat.lt_succ_iff.mp (lt_of_lt_of_le j.2 (not_lt.mp hk)))

/-- `finArgmin f` attains the minimum value of `f` across `Fin K`. -/
theorem finArgmin_le {K : ℕ} [NeZero K] (f : Fin K → ℝ) (j : Fin K) : f (finArgmin f) ≤ f j :=
  finArgminPrefix_le f (K - 1) j (by have := j.2; omega)

private lemma measurable_indexed_eval_fin {K : ℕ} {α : Type*} [MeasurableSpace α]
    {F : Fin K → α → ℝ} (hF : ∀ i, Measurable (F i)) {g : α → Fin K} (hg : Measurable g) :
    Measurable (fun x ↦ F (g x) x) := fun s hs ↦ by
  have hpre : (fun x ↦ F (g x) x) ⁻¹' s = ⋃ i : Fin K, (g ⁻¹' {i} ∩ (F i) ⁻¹' s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨g x, rfl, hx⟩, fun ⟨i, hi, hx⟩ ↦ hi ▸ hx⟩
  rw [hpre]; exact MeasurableSet.iUnion fun i ↦ (hg (measurableSet_singleton i)).inter (hF i hs)

/-- Measurability of `finArgmin` when each coordinate function `F i` is measurable. -/
theorem measurable_finArgmin {α : Type*} [MeasurableSpace α] {K : ℕ} [NeZero K]
    {F : Fin K → α → ℝ} (hF : ∀ i, Measurable (F i)) :
    Measurable (fun x ↦ finArgmin (fun i ↦ F i x)) := by
  have hrec : ∀ m : ℕ, Measurable (fun x ↦ finArgminPrefix (fun i ↦ F i x) m) := fun m ↦ by
    induction m with
    | zero => exact measurable_const
    | succ m ih =>
      dsimp only [finArgminPrefix]; by_cases hk : m + 1 < K <;> simp only [hk, ↓reduceDIte]
      · exact Measurable.ite
          (measurableSet_lt (hF ⟨m + 1, hk⟩) (measurable_indexed_eval_fin hF ih))
          measurable_const ih
      · exact ih
  exact hrec (K - 1)

/-- Finset of suboptimal arms (arms not belonging to `optArms X P ρ`). -/
noncomputable def suboptArms {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ) : Finset (Fin K) := by
  classical
  exact Finset.univ.filter (· ∉ optArms X P ρ)

/-- Unfolding lemma characterizing membership in `suboptArms`. -/
@[simp, grind =] theorem mem_suboptArms_iff {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ : ℝ} {i : Fin K} :
    i ∈ suboptArms X P ρ ↔ i ∉ optArms X P ρ := by
  classical
  simp [suboptArms]

/-- `suboptArms` agrees with `Finset.univ.filter (· ∉ optArms X P ρ)` for any decidable
instance. -/
theorem suboptArms_eq_filter {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) (ρ : ℝ) [DecidablePred (· ∈ optArms X P ρ)] :
    suboptArms X P ρ = Finset.univ.filter (· ∉ optArms X P ρ) := by ext i; simp

end HistoryStatistics

section Algorithms

/-- RALCB lower confidence bound score for an arm with empirical mean-variance `mv` pulled
`count` times prior to 1-indexed round `roundPlusOne`. -/
noncomputable def ralcbScore (ρ θ : ℝ) (roundPlusOne count : ℕ) (mv : ℝ) : ℝ :=
  mv - phi ρ θ (8 * Real.log (roundPlusOne : ℝ) / (count : ℝ))

/-- Unfolding lemma for `ralcbScore`. -/
theorem ralcbScore_def (ρ θ : ℝ) (roundPlusOne count : ℕ) (mv : ℝ) :
    ralcbScore ρ θ roundPlusOne count mv =
      mv - phi ρ θ (8 * Real.log (roundPlusOne : ℝ) / (count : ℝ)) := rfl

/-- Specialization of `ralcbScore` to the risk-neutral case `ρ = 1`. -/
theorem ralcbScore_one (θ : ℝ) (roundPlusOne count : ℕ) (mu v : ℝ) :
    ralcbScore 1 θ roundPlusOne count (meanVar 1 mu v) =
      -mu - θ * Real.sqrt (8 * Real.log (roundPlusOne : ℝ) / (count : ℝ)) := by
  simp [ralcbScore, meanVar_one, phi_one]

/-- Specialization of `ralcbScore` to the pure variance-minimization case `ρ = 0`. -/
theorem ralcbScore_zero (θ : ℝ) (roundPlusOne count : ℕ) (mu v : ℝ) :
    ralcbScore 0 θ roundPlusOne count (meanVar 0 mu v) = v -
      32 * θ ^ 2 * max (Real.sqrt (4 * Real.log (roundPlusOne : ℝ) / (count : ℝ)))
        (8 * Real.log (roundPlusOne : ℝ) / (count : ℝ)) -
      θ ^ 2 * (8 * Real.log (roundPlusOne : ℝ) / (count : ℝ)) := by
  rw [ralcbScore_def, meanVar_zero, phi_zero_rho, show (8 * Real.log (roundPlusOne : ℝ) /
    (count : ℝ)) / 2 = 4 * Real.log (roundPlusOne : ℝ) / (count : ℝ) by ring]; ring

private lemma measurable_ralcbScore_hist (K : ℕ) (ρ θ : ℝ) (t : ℕ) (i : Fin K) :
    Measurable (fun h : Fin t → Fin K × ℝ ↦
      ralcbScore ρ θ (t + 1) (histPullCount h i) (histSampleMeanVar h ρ i)) :=
  (measurable_histSampleMeanVar K t ρ i).sub ((measurable_of_countable
    (fun c : ℕ ↦ phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) / (c : ℝ)))).comp
    (measurable_histPullCount K t i))

/-- Risk-Aware Lower Confidence Bound (RALCB) causal learning policy. -/
noncomputable def ralcbPolicy (K : ℕ) [NeZero K] (ρ θ : ℝ) : CausalPolicy K where
  choose t h := if ht : t < K then ⟨t, ht⟩ else
    finArgmin (fun i ↦ ralcbScore ρ θ (t + 1) (histPullCount h i) (histSampleMeanVar h ρ i))
  measurable_choose t := by
    by_cases ht : t < K <;> simp only [ht, ↓reduceDIte]
    · exact measurable_const
    · exact measurable_finArgmin fun i ↦ measurable_ralcbScore_hist K ρ θ t i

/-- Measurability of the RALCB decision rule at any round `t`. -/
theorem measurable_ralcbPolicy (K : ℕ) [NeZero K] (ρ θ : ℝ) (t : ℕ) :
    Measurable ((ralcbPolicy K ρ θ).choose t) := (ralcbPolicy K ρ θ).measurable_choose t

/-- During the initialization rounds `t < K`, RALCB pulls arm `⟨t, ht⟩`. -/
theorem armSeq_ralcbPolicy_lt {K : ℕ} [NeZero K] (ρ θ : ℝ) {Ω : Type*}
    (X : ℕ → Fin K → Ω → ℝ) {t : ℕ} (ht : t < K) (ω : Ω) :
    armSeq (ralcbPolicy K ρ θ) X t ω = ⟨t, ht⟩ := by
  change (ralcbPolicy K ρ θ).choose t (armHistory (ralcbPolicy K ρ θ) X t ω) = ⟨t, ht⟩
  simp [ralcbPolicy, ht]

/-- After the `K` initialization rounds (`K ≤ t`), every arm has been pulled at least once under
RALCB. -/
theorem pullCount_ralcbPolicy_ge_one {K : ℕ} [NeZero K] (ρ θ : ℝ) {Ω : Type*}
    (X : ℕ → Fin K → Ω → ℝ) {t : ℕ} (ht : K ≤ t) (i : Fin K) (ω : Ω) :
    1 ≤ pullCount (ralcbPolicy K ρ θ) X i t ω := by
  rw [pullCount_eq_sum_local]
  have hle := Finset.single_le_sum (f := fun r ↦ if armSeq (ralcbPolicy K ρ θ) X r ω = i
    then 1 else 0) (fun r _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (lt_of_lt_of_le i.2 ht))
  simpa [armSeq_ralcbPolicy_lt ρ θ X i.2 ω] using hle

/-- At any round `t ≥ K`, the RALCB index of the chosen arm `i = armSeq (ralcbPolicy K ρ θ) X t ω`
is no larger than that of any other arm `j`. -/
theorem ralcbIndex_le_of_armSeq_eq {K : ℕ} [NeZero K] {ρ θ : ℝ} {Ω : Type*}
    {X : ℕ → Fin K → Ω → ℝ} {t : ℕ} (ht : K ≤ t) {i : Fin K} {ω : Ω}
    (hseq : armSeq (ralcbPolicy K ρ θ) X t ω = i) (j : Fin K) :
    sampleMeanVar (fun r ↦ X r i) ρ (pullCount (ralcbPolicy K ρ θ) X i t ω) ω -
        phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) /
          (pullCount (ralcbPolicy K ρ θ) X i t ω : ℝ)) ≤
      sampleMeanVar (fun r ↦ X r j) ρ (pullCount (ralcbPolicy K ρ θ) X j t ω) ω -
        phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) /
          (pullCount (ralcbPolicy K ρ θ) X j t ω : ℝ)) := by
  have hseq' : (ralcbPolicy K ρ θ).choose t (armHistory (ralcbPolicy K ρ θ) X t ω) = i := hseq
  have harg : finArgmin (fun k ↦ ralcbScore ρ θ (t + 1)
      (histPullCount (armHistory (ralcbPolicy K ρ θ) X t ω) k)
      (histSampleMeanVar (armHistory (ralcbPolicy K ρ θ) X t ω) ρ k)) = i := by
    simpa [ralcbPolicy, not_lt.mpr ht] using hseq'
  have hle := finArgmin_le (fun k ↦ ralcbScore ρ θ (t + 1)
    (histPullCount (armHistory (ralcbPolicy K ρ θ) X t ω) k)
    (histSampleMeanVar (armHistory (ralcbPolicy K ρ θ) X t ω) ρ k)) j
  rw [harg] at hle
  simpa only [ralcbScore_def, histPullCount_armHistory, histSampleMeanVar_armHistory] using hle

/-- MVLCB lower confidence bound score with fixed horizon `horizon` and rescaled tolerance
`rhoTilde`. -/
noncomputable def mvlcbScore (rhoTilde : ℝ) (horizon count : ℕ) (mv : ℝ) : ℝ :=
  mv - (5 + rhoTilde) * Real.sqrt (8 * Real.log (horizon : ℝ) / (count : ℝ))

/-- Unfolding lemma for `mvlcbScore`. -/
theorem mvlcbScore_def (rhoTilde : ℝ) (horizon count : ℕ) (mv : ℝ) :
    mvlcbScore rhoTilde horizon count mv =
      mv - (5 + rhoTilde) * Real.sqrt (8 * Real.log (horizon : ℝ) / (count : ℝ)) := rfl

private lemma measurable_mvlcbScore_hist (K n : ℕ) (rhoTilde : ℝ) (t : ℕ) (i : Fin K) :
    Measurable (fun h : Fin t → Fin K × ℝ ↦ mvlcbScore rhoTilde n (histPullCount h i)
        (mvTilde rhoTilde (histSampleMean h i) (histSampleVar h i))) :=
  ((measurable_histSampleVar K t i).sub
    (measurable_const.mul (measurable_histSampleMean K t i))).sub
    ((measurable_of_countable (fun c : ℕ ↦ (5 + rhoTilde) *
      Real.sqrt (8 * Real.log (n : ℝ) / (c : ℝ)))).comp (measurable_histPullCount K t i))

/-- Benchmark Mean-Variance Lower Confidence Bound (MVLCB) causal learning policy. -/
noncomputable def mvlcbPolicy (K : ℕ) [NeZero K] (n : ℕ) (rhoTilde : ℝ) : CausalPolicy K where
  choose t h := if ht : t < K then ⟨t, ht⟩ else finArgmin (fun i ↦
    mvlcbScore rhoTilde n (histPullCount h i)
      (mvTilde rhoTilde (histSampleMean h i) (histSampleVar h i)))
  measurable_choose t := by
    by_cases ht : t < K <;> simp only [ht, ↓reduceDIte]
    · exact measurable_const
    · exact measurable_finArgmin fun i ↦ measurable_mvlcbScore_hist K n rhoTilde t i

/-- Measurability of the MVLCB decision rule at any round `t`. -/
theorem measurable_mvlcbPolicy (K : ℕ) [NeZero K] (n : ℕ) (rhoTilde : ℝ) (t : ℕ) :
    Measurable ((mvlcbPolicy K n rhoTilde).choose t) :=
  (mvlcbPolicy K n rhoTilde).measurable_choose t

end Algorithms

section RegretDecompositions

private lemma sum_eq_sum_suboptArms_of_opt_zero {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ : ℝ} (w f : Fin K → ℝ)
    (hf : ∀ i ∈ optArms X P ρ, f i = 0) :
    ∑ i : Fin K, w i * f i = ∑ i ∈ suboptArms X P ρ, w i * f i := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (suboptArms X P ρ)),
    Finset.sum_eq_zero fun i hi ↦ by rw [hf i (by simpa [Finset.mem_sdiff] using hi), mul_zero],
    zero_add]

private lemma sum_armMean_sub_sq_le {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ : ℝ} {i₀ : Fin K}
    (hOptMean : ∀ i ∈ optArms X P ρ, armMean X P i = armMean X P i₀)
    (w : Fin K → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∑ i : Fin K, w i * (armMean X P i - armMean X P i₀) ^ 2 ≤
      ∑ i ∈ suboptArms X P ρ, w i * maxMeanDiff X P i ^ 2 := by
  rw [sum_eq_sum_suboptArms_of_opt_zero w (fun i ↦ (armMean X P i - armMean X P i₀) ^ 2)
    fun i hi ↦ by rw [hOptMean i hi, sub_self, sq, zero_mul]]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hw i)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_armMean_sub_le_maxMeanDiff X P i i₀) 2

private lemma integrable_armMean_comp {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ s i, Measurable (X s i)) (g : Fin K → ℝ) (t : ℕ) :
    Integrable (fun ω ↦ g (armSeq π X t ω)) P :=
  Integrable.of_bound (((measurable_of_countable g).comp
    (measurable_armSeq π hX t)).aestronglyMeasurable) (∑ i : Fin K, |g i|)
    (Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using Finset.single_le_sum
        (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_univ (armSeq π X t ω)))

private lemma learningRegret_eq_pairwise_decompose {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) {ρ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) {i₀ : Fin K} (hi₀ : i₀ ∈ optArms X P ρ) (ω : Ω) :
    learningRegret π X P ρ n ω =
      (∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        (sampleMeanVar (fun r ↦ X r i) ρ (pullCount π X i n ω) ω - armMeanVar X P ρ i₀)) /
        (n : ℝ) +
      ((1 - ρ) / 2) *
        (∑ i : Fin K, ∑ h ∈ Finset.univ.erase i,
          (pullCount π X i n ω : ℝ) * (pullCount π X h n ω : ℝ) *
          (sampleMean (fun r ↦ X r i) (pullCount π X i n ω) ω -
            sampleMean (fun r ↦ X r h) (pullCount π X h n ω) ω) ^ 2) / (n : ℝ) ^ 2 := by
  have : NeZero K := ⟨(Fin.pos i₀).ne'⟩
  have hopt : optMeanVar X P ρ = armMeanVar X P ρ i₀ :=
    ((mem_optArms_iff_eq_optMeanVar X P ρ i₀).mp hi₀).symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsumT : ∑ i : Fin K, (pullCount π X i n ω : ℝ) = (n : ℝ) := by
    exact_mod_cast sum_pullCount_eq π X n ω
  rw [learningRegret_def, policyMeanVar_eq_sampleMeanVar, sampleMeanVar_def, meanVar_def,
    ← policyMean_eq_sampleMean, ← policyVar_eq_sampleVar, policyMean_eq_sum_sampleMean,
    policyVar_eq_sum_sampleVar_add_pairwise_erase, hopt]
  have hfirst : (1 - ρ) * ((∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        sampleVar (fun r ↦ X r i) (pullCount π X i n ω) ω) / (n : ℝ)) -
      ρ * ((∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        sampleMean (fun r ↦ X r i) (pullCount π X i n ω) ω) / (n : ℝ)) -
      armMeanVar X P ρ i₀ = (∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        (sampleMeanVar (fun r ↦ X r i) ρ (pullCount π X i n ω) ω -
          armMeanVar X P ρ i₀)) / (n : ℝ) := by
    have hopt_avg : armMeanVar X P ρ i₀ =
        (∑ i : Fin K, (pullCount π X i n ω : ℝ) * armMeanVar X P ρ i₀) / (n : ℝ) := by
      rw [← Finset.sum_mul, hsumT, mul_comm, mul_div_cancel_right₀ _ hn_pos.ne']
    conv_lhs => rw [hopt_avg]
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, ← sub_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine congrArg (· / (n : ℝ)) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [sampleMeanVar_def, meanVar_def]; ring
  have hsecond : (1 - ρ) * ((∑ i : Fin K, ∑ h ∈ Finset.univ.erase i,
      (pullCount π X i n ω : ℝ) * (pullCount π X h n ω : ℝ) *
      (sampleMean (fun r ↦ X r i) (pullCount π X i n ω) ω -
        sampleMean (fun r ↦ X r h) (pullCount π X h n ω) ω) ^ 2) / (2 * (n : ℝ) ^ 2)) =
      ((1 - ρ) / 2) * (∑ i : Fin K, ∑ h ∈ Finset.univ.erase i, (pullCount π X i n ω : ℝ) *
        (pullCount π X h n ω : ℝ) * (sampleMean (fun r ↦ X r i) (pullCount π X i n ω) ω -
          sampleMean (fun r ↦ X r h) (pullCount π X h n ω) ω) ^ 2) / (n : ℝ) ^ 2 := by ring
  rw [mul_add, hsecond]; linarith

/-- Deterministic pathwise upper bound on the learning regret valid for every causal policy. -/
theorem eq7_regret_decomposition {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (π : CausalPolicy K)
    (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) {n : ℕ}
    (hn : 1 ≤ n) {i₀ : Fin K} (hi₀ : i₀ ∈ optArms X P ρ) (ω : Ω) :
    learningRegret π X P ρ n ω ≤
      (∑ i : Fin K, (pullCount π X i n ω : ℝ) *
        (sampleMeanVar (fun r ↦ X r i) ρ (pullCount π X i n ω) ω - armMeanVar X P ρ i₀)) /
        (n : ℝ) +
      (∑ i : Fin K, ∑ h ∈ Finset.univ.erase i,
        (pullCount π X i n ω : ℝ) * (pullCount π X h n ω : ℝ) *
        (sampleMean (fun r ↦ X r i) (pullCount π X i n ω) ω -
          sampleMean (fun r ↦ X r h) (pullCount π X h n ω) ω) ^ 2) / (n : ℝ) ^ 2 := by
  rw [learningRegret_eq_pairwise_decompose π X P hn hi₀ ω]
  set S₂ : ℝ := (∑ i : Fin K, ∑ h ∈ Finset.univ.erase i,
      (pullCount π X i n ω : ℝ) * (pullCount π X h n ω : ℝ) *
      (sampleMean (fun r ↦ X r i) (pullCount π X i n ω) ω -
        sampleMean (fun r ↦ X r h) (pullCount π X h n ω) ω) ^ 2) / (n : ℝ) ^ 2
  have hmul : ((1 - ρ) / 2) * S₂ ≤ 1 * S₂ := mul_le_mul_of_nonneg_right (by linarith [hρ.1])
    (div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun h _ ↦ by positivity)
      (sq_nonneg _))
  rw [mul_div_assoc]; linarith

private lemma integrable_pullCount {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ s i, Measurable (X s i)) (i : Fin K) (n : ℕ) :
    Integrable (fun ω ↦ (pullCount π X i n ω : ℝ)) P :=
  Integrable.of_bound ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_pullCount π hX i n)).aestronglyMeasurable (n : ℝ)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast pullCount_le π X i n ω)

private lemma integral_pullCount_eq_sum_prob {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : ∀ s i, Measurable (X s i)) (i : Fin K) (n : ℕ) :
    ∫ ω, (pullCount π X i n ω : ℝ) ∂P =
      ∑ t ∈ Finset.range n, P.real {ω | armSeq π X t ω = i} := by
  have hfun : (fun ω ↦ (pullCount π X i n ω : ℝ)) =
      fun ω ↦ ∑ t ∈ Finset.range n, (armSeq π X t ⁻¹' {i}).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; rw [pullCount_eq_sum_local, Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by by_cases h : armSeq π X t ω = i <;> simp [h]
  rw [hfun, integral_finsetSum _ fun t _ ↦
      (integrable_const (1 : ℝ)).indicator (measurable_armSeq π hX t (measurableSet_singleton i))]
  exact Finset.sum_congr rfl fun t _ ↦
    integral_indicator_one (measurable_armSeq π hX t (measurableSet_singleton i))

private lemma integral_policyMean_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hInt : ∀ i, Integrable (X 0 i) P) (n : ℕ) :
    ∫ ω, policyMean π X n ω ∂P =
      (∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armMean X P i) / (n : ℝ) := by
  have := hIID.isProbabilityMeasure
  have hobsInt : ∀ t, Integrable (obsReward π X t) P := fun t ↦ integrable_obsReward π hIID.1
    (fun s i ↦ (hIID.identDistrib_arm s i).symm.integrable_iff.mp (hInt i)) t
  have hsubInt : ∀ t, Integrable
      (fun ω ↦ obsReward π X t ω - armMean X P (armSeq π X t ω)) P := fun t ↦
    (hobsInt t).sub (integrable_armMean_comp π hIID.1 (armMean X P) t)
  have hZs : Integrable (fun ω ↦
      ∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P (armSeq π X t ω))) P :=
    integrable_finsetSum _ fun t _ ↦ hsubInt t
  have hMs : Integrable (fun ω ↦ ∑ i : Fin K, (pullCount π X i n ω : ℝ) * armMean X P i) P :=
    integrable_finsetSum _ fun i _ ↦ (integrable_pullCount π hIID.1 i n).mul_const _
  have hdecomp : policyMean π X n = fun ω ↦
      ((∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P (armSeq π X t ω))) +
        ∑ i : Fin K, (pullCount π X i n ω : ℝ) * armMean X P i) / (n : ℝ) := by
    ext ω
    have hM : ∑ t ∈ Finset.range n, armMean X P (armSeq π X t ω) =
        ∑ i : Fin K, (pullCount π X i n ω : ℝ) * armMean X P i := by
      rw [sum_pullCount_apply π X (fun _ i _ ↦ armMean X P i) n ω]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [policyMean_eq_sampleMean, sampleMean_def]; congr 1
    rw [Finset.sum_sub_distrib, hM, sub_add_cancel]
  rw [hdecomp, integral_div, integral_add hZs hMs, integral_finsetSum _ fun t _ ↦ hsubInt t,
    integral_finsetSum _ fun i _ ↦ (integrable_pullCount π hIID.1 i n).mul_const _,
    Finset.sum_eq_zero fun t _ ↦ integral_obsReward_sub_armMean_eq_zero π hIID hIndep hInt t,
    zero_add]
  simp_rw [integral_mul_const]

private lemma memLp_obsReward_sub_const {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hL2 : ∀ i, MemLp (X 0 i) 2 P) (t : ℕ) (c : ℝ) :
    MemLp (fun ω ↦ obsReward π X t ω - c) 2 P :=
  have := hIID.isProbabilityMeasure
  (memLp_obsReward π hIID.1 (fun s i ↦ hIID.memLp_arm (hL2 i) s) t).sub (memLp_const c)

private lemma memLp_obsReward_sub_armMean_local {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hL2 : ∀ i, MemLp (X 0 i) 2 P) (t : ℕ) :
    MemLp (fun ω ↦ obsReward π X t ω - armMean X P (armSeq π X t ω)) 2 P := by
  have := hIID.isProbabilityMeasure
  refine (memLp_obsReward π hIID.1 (fun s i ↦ hIID.memLp_arm (hL2 i) s) t).sub
    (MemLp.of_bound (((measurable_of_countable (armMean X P)).comp
      (measurable_armSeq π hIID.1 t)).aestronglyMeasurable) (∑ i : Fin K, |armMean X P i|)
      (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using Finset.single_le_sum
          (fun i _ ↦ abs_nonneg (armMean X P i)) (Finset.mem_univ (armSeq π X t ω))))

private lemma integral_sum_obsReward_sub_const_sq_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) (n : ℕ) (i₀ : Fin K) :
    ∫ ω, (∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P i₀) ^ 2) ∂P =
      ∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armVar X P i +
      ∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
        (armMean X P i - armMean X P i₀) ^ 2 := by
  have := hIID.isProbabilityMeasure
  have hInt : ∀ i, Integrable (X 0 i) P := fun i ↦ (hL2 i).integrable one_le_two
  have hD_int : ∀ t, Integrable
      (fun ω ↦ (armMean X P (armSeq π X t ω) - armMean X P i₀) ^ 2) P := fun t ↦
    integrable_armMean_comp π hIID.1 (fun i ↦ (armMean X P i - armMean X P i₀) ^ 2) t
  have h_each : ∀ t ∈ Finset.range n,
      ∫ ω, (obsReward π X t ω - armMean X P i₀) ^ 2 ∂P =
        ∫ ω, (obsReward π X t ω - armMean X P (armSeq π X t ω)) ^ 2 ∂P +
          ∫ ω, (armMean X P (armSeq π X t ω) - armMean X P i₀) ^ 2 ∂P := fun t _ ↦ by
    let Z : Ω → ℝ := fun ω ↦ obsReward π X t ω - armMean X P (armSeq π X t ω)
    have hZ_sq : Integrable (fun ω ↦ Z ω ^ 2) P :=
      (memLp_obsReward_sub_armMean_local π hIID hL2 t).integrable_sq
    have hMZ_int : Integrable (fun ω ↦ armMean X P (armSeq π X t ω) * Z ω) P :=
      ((memLp_obsReward_sub_armMean_local π hIID hL2 t).integrable one_le_two).bdd_mul
        (c := ∑ i : Fin K, |armMean X P i|) (((measurable_of_countable (armMean X P)).comp
          (measurable_armSeq π hIID.1 t)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using Finset.single_le_sum
            (fun i _ ↦ abs_nonneg (armMean X P i)) (Finset.mem_univ (armSeq π X t ω)))
    have hZ_int := (memLp_obsReward_sub_armMean_local π hIID hL2 t).integrable one_le_two
    have hmid_int : Integrable (fun ω ↦
        2 * (armMean X P (armSeq π X t ω) * Z ω) - 2 * armMean X P i₀ * Z ω) P :=
      (hMZ_int.const_mul 2).sub (hZ_int.const_mul _)
    have hsum1_int : Integrable (fun ω ↦
        Z ω ^ 2 + (2 * (armMean X P (armSeq π X t ω) * Z ω) - 2 * armMean X P i₀ * Z ω)) P :=
      hZ_sq.add hmid_int
    have hfn : (fun ω ↦ (obsReward π X t ω - armMean X P i₀) ^ 2) = fun ω ↦
        (Z ω ^ 2 + (2 * (armMean X P (armSeq π X t ω) * Z ω) - 2 * armMean X P i₀ * Z ω)) +
          (armMean X P (armSeq π X t ω) - armMean X P i₀) ^ 2 := by ext ω; dsimp [Z]; ring
    rw [hfn, integral_add hsum1_int (hD_int t), integral_add hZ_sq hmid_int,
      integral_sub (hMZ_int.const_mul 2) (hZ_int.const_mul _), integral_const_mul,
      integral_const_mul, integral_armMean_mul_obsReward_sub_eq_zero π hIID hIndep hInt le_rfl,
      integral_obsReward_sub_armMean_eq_zero π hIID hIndep hInt t]; ring
  rw [integral_finsetSum _ fun t _ ↦
      (memLp_obsReward_sub_const π hIID hL2 t (armMean X P i₀)).integrable_sq,
    Finset.sum_congr rfl h_each, Finset.sum_add_distrib]
  congr 1
  · simp_rw [integral_obsReward_sub_sq_eq π hIID hIndep hL2]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_mul, integral_pullCount_eq_sum_prob π hIID.1 i n]
  · have hD_sum : ∀ ω, ∑ t ∈ Finset.range n,
        (armMean X P (armSeq π X t ω) - armMean X P i₀) ^ 2 =
        ∑ i : Fin K, (pullCount π X i n ω : ℝ) * (armMean X P i - armMean X P i₀) ^ 2 := fun ω ↦ by
      rw [sum_pullCount_apply π X (fun _ i _ ↦ (armMean X P i - armMean X P i₀) ^ 2) n ω]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [← integral_finsetSum _ fun t _ ↦ hD_int t]; simp_rw [hD_sum]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_pullCount π hIID.1 i n).mul_const _]
    simp_rw [integral_mul_const]

private lemma integral_sum_centered_sq_eq {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) (n : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range n,
        (obsReward π X t ω - armMean X P (armSeq π X t ω))) ^ 2 ∂P =
      ∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armVar X P i := by
  have := hIID.isProbabilityMeasure
  let Z : ℕ → Ω → ℝ := fun t ω ↦ obsReward π X t ω - armMean X P (armSeq π X t ω)
  have hZ : ∀ t, MemLp (Z t) 2 P := memLp_obsReward_sub_armMean_local π hIID hL2
  have hmulInt : ∀ t s : ℕ, Integrable (fun ω ↦ Z t ω * Z s ω) P := fun t s ↦
    (hZ t).integrable_mul (hZ s)
  have hfn : (fun ω ↦ (∑ t ∈ Finset.range n, Z t ω) ^ 2) =
      fun ω ↦ ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, Z t ω * Z s ω := by
    ext ω; rw [sq, Finset.sum_mul_sum]
  rw [show ∫ ω, (∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P (armSeq π X t ω))) ^ 2 ∂P =
      ∫ ω, ∑ t ∈ Finset.range n, ∑ s ∈ Finset.range n, Z t ω * Z s ω ∂P from congrArg _ hfn,
    integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun s _ ↦ hmulInt t s]
  have hdiag : ∀ t ∈ Finset.range n,
      (∫ ω, ∑ s ∈ Finset.range n, Z t ω * Z s ω ∂P) = ∫ ω, Z t ω ^ 2 ∂P := fun t ht ↦ by
    rw [integral_finsetSum _ fun s _ ↦ hmulInt t s]
    refine (Finset.sum_eq_single_of_mem t ht fun s _ hst ↦ ?_).trans (by simp_rw [sq])
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · simp_rw [mul_comm (Z t _) (Z s _)]
      exact integral_obsReward_sub_mul_obsReward_sub_eq_zero π hIID hIndep hL2 hlt
    · exact absurd rfl hst
    · exact integral_obsReward_sub_mul_obsReward_sub_eq_zero π hIID hIndep hL2 hgt
  rw [Finset.sum_congr rfl hdiag]; simp_rw [Z, integral_obsReward_sub_sq_eq π hIID hIndep hL2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_mul, integral_pullCount_eq_sum_prob π hIID.1 i n]

private lemma integral_learningRegret_eq {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) {ρ : ℝ} {n : ℕ} (hn : 1 ≤ n) {i₀ : Fin K}
    (hi₀ : i₀ ∈ optArms X P ρ) :
    ∫ ω, learningRegret π X P ρ n ω ∂P =
      (1 - ρ) * (∫ ω, policyVar π X n ω ∂P) -
      ρ * ((∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armMean X P i) / (n : ℝ)) -
      (∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armMeanVar X P ρ i₀) / (n : ℝ) := by
  have := hIID.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpolVar : Integrable (policyVar π X n) P :=
    integrable_policyVar π hIID.1 (fun s i ↦ hIID.memLp_arm (hL2 i) s) n
  have hpolMean : Integrable (policyMean π X n) P :=
    (memLp_policyMean π hIID.1 (fun s i ↦ hIID.memLp_arm (hL2 i) s) n).integrable one_le_two
  have hpolMV : Integrable (policyMeanVar π X ρ n) P :=
    (hpolVar.const_mul (1 - ρ)).sub (hpolMean.const_mul ρ)
  have hsumET : ∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) = (n : ℝ) := by
    rw [← integral_finsetSum _ fun i _ ↦ integrable_pullCount π hIID.1 i n]
    have hpt : (fun ω ↦ ∑ i : Fin K, (pullCount π X i n ω : ℝ)) = fun _ ↦ (n : ℝ) := by
      ext ω; exact_mod_cast sum_pullCount_eq π X n ω
    rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hopt_eq : optMeanVar X P ρ =
      (∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armMeanVar X P ρ i₀) / (n : ℝ) := by
    rw [← Finset.sum_mul, hsumET, mul_comm, mul_div_cancel_right₀ _ hn_pos.ne',
      (mem_optArms_iff_eq_optMeanVar X P ρ i₀).mp hi₀]
  rw [← integral_policyMean_eq π hIID hIndep (fun i ↦ (hL2 i).integrable one_le_two) n, ← hopt_eq]
  change ∫ ω, (policyMeanVar π X ρ n ω - optMeanVar X P ρ) ∂P = _
  rw [integral_sub hpolMV (integrable_const _), integral_const, smul_eq_mul, probReal_univ, one_mul]
  congr 1; change ∫ ω, ((1 - ρ) * policyVar π X n ω - ρ * policyMean π X n ω) ∂P = _
  rw [integral_sub (hpolVar.const_mul _) (hpolMean.const_mul _),
    integral_const_mul, integral_const_mul]

private lemma expected_armMeanVar_diff_eq {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ : ℝ} (n : ℕ)
    {i₀ : Fin K} (hi₀ : i₀ ∈ optArms X P ρ) :
    (1 - ρ) * ((∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armVar X P i) / (n : ℝ)) -
      ρ * ((∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armMean X P i) / (n : ℝ)) -
      (∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armMeanVar X P ρ i₀) / (n : ℝ) =
      (∑ i ∈ suboptArms X P ρ, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armGap X P ρ i) /
        (n : ℝ) := by
  have hlhs : (1 - ρ) * ((∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armVar X P i) /
        (n : ℝ)) -
      ρ * ((∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armMean X P i) / (n : ℝ)) -
      (∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armMeanVar X P ρ i₀) / (n : ℝ) =
      (∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
        (armMeanVar X P ρ i - armMeanVar X P ρ i₀)) / (n : ℝ) := by
    simp_rw [armMeanVar_def, meanVar_def, mul_div_assoc', Finset.mul_sum, ← sub_div,
      ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlhs, sum_eq_sum_suboptArms_of_opt_zero (fun i ↦ ∫ ω, (pullCount π X i n ω : ℝ) ∂P)
    (fun i ↦ armMeanVar X P ρ i - armMeanVar X P ρ i₀) fun i hi ↦ by
      rw [(mem_optArms_iff_eq_optMeanVar X P ρ i).mp hi,
        (mem_optArms_iff_eq_optMeanVar X P ρ i₀).mp hi₀, sub_self]]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [armGap_eq_sub hi₀ i]

/-- Expected regret upper bound for any causal policy under i.i.d. rewards and independent arms,
assuming all optimal arms share the same true mean. -/
theorem eq10_expected_regret_bound {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n)
    {i₀ : Fin K} (hi₀ : i₀ ∈ optArms X P ρ)
    (hOptMean : ∀ i ∈ optArms X P ρ, armMean X P i = armMean X P i₀) :
    ∫ ω, learningRegret π X P ρ n ω ∂P ≤
      (∑ i ∈ suboptArms X P ρ, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
          (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
        (5 / (n : ℝ)) * ∑ i : Fin K, armVar X P i := by
  have := hIID.isProbabilityMeasure; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar_point : ∀ ω, policyVar π X n ω ≤
      (∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P i₀) ^ 2) / (n : ℝ) := fun ω ↦ by
    have hsq := sum_sq_sub_const_eq (obsReward π X) n ω (armMean X P i₀)
    have hnn := mul_nonneg hn_pos.le (sq_nonneg (sampleMean (obsReward π X) n ω - armMean X P i₀))
    have hle : (n : ℝ) * policyVar π X n ω ≤
        ∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P i₀) ^ 2 := by
      change (n : ℝ) * sampleVar (obsReward π X) n ω ≤ _; linarith
    rwa [le_div_iff₀ hn_pos, mul_comm]
  have hvar_int_le : ∫ ω, policyVar π X n ω ∂P ≤
      (∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armVar X P i +
        ∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
          (armMean X P i - armMean X P i₀) ^ 2) / (n : ℝ) := by
    refine (integral_mono (integrable_policyVar π hIID.1 (fun s i ↦ hIID.memLp_arm (hL2 i) s) n)
      ((integrable_finsetSum _ fun t _ ↦
        (memLp_obsReward_sub_const π hIID hL2 t (armMean X P i₀)).integrable_sq).div_const _)
      hvar_point).trans_eq ?_
    rw [integral_div, integral_sum_obsReward_sub_const_sq_eq π hIID hIndep hL2 n i₀]
  have hD_bd : (1 - ρ) * ((∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
      (armMean X P i - armMean X P i₀) ^ 2) / (n : ℝ)) ≤
      (∑ i ∈ suboptArms X P ρ, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
        (2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) := by
    have h1 := sum_armMean_sub_sq_le hOptMean (fun i ↦ ∫ ω, (pullCount π X i n ω : ℝ) ∂P)
      fun i ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
    have hnn : 0 ≤ (∑ i : Fin K, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
        (armMean X P i - armMean X P i₀) ^ 2) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (sq_nonneg _)) hn_pos.le
    have h2 : ∑ i ∈ suboptArms X P ρ, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
        maxMeanDiff X P i ^ 2 ≤
        ∑ i ∈ suboptArms X P ρ, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
          (2 * maxMeanDiff X P i ^ 2) := Finset.sum_le_sum fun i _ ↦ by
      have hET : 0 ≤ ∫ ω, (pullCount π X i n ω : ℝ) ∂P := integral_nonneg fun _ ↦ Nat.cast_nonneg _
      nlinarith [sq_nonneg (maxMeanDiff X P i)]
    exact (mul_le_of_le_one_left hnn (by linarith [hρ.1])).trans
      (div_le_div_of_nonneg_right (h1.trans h2) hn_pos.le)
  rw [integral_learningRegret_eq π hIID hIndep hL2 hn hi₀]
  have hmul := mul_le_mul_of_nonneg_left hvar_int_le (sub_nonneg.mpr hρ.2)
  rw [add_div, mul_add] at hmul
  have hextra : 0 ≤ (5 / (n : ℝ)) * ∑ i : Fin K, armVar X P i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ armVar_nonneg X P i)
  have hmerge : (∑ i ∈ suboptArms X P ρ, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * armGap X P ρ i) /
        (n : ℝ) + (∑ i ∈ suboptArms X P ρ, (∫ ω, (pullCount π X i n ω : ℝ) ∂P) *
        (2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) = (∑ i ∈ suboptArms X P ρ,
        (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) /
        (n : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [expected_armMeanVar_diff_eq π n hi₀, hmul, hD_bd, hextra, hmerge]

/-- Expected regret lower bound for any causal policy under i.i.d. rewards and independent arms,
assuming all optimal arms share the same true mean. -/
theorem expected_learningRegret_ge {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω}
    (hIID : IsIIDBanditRewards X P) (hIndep : IsIndependentArms X P)
    (hL2 : ∀ i, MemLp (X 0 i) 2 P) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n)
    {i₀ : Fin K} (hi₀ : i₀ ∈ optArms X P ρ)
    (hOptMean : ∀ i ∈ optArms X P ρ, armMean X P i = armMean X P i₀) :
    -(∑ i ∈ suboptArms X P ρ,
        (∫ ω, (pullCount π X i n ω : ℝ) ∂P) * maxMeanDiff X P i ^ 2) / (n : ℝ) -
        (2 / (n : ℝ)) * ∑ i : Fin K, armVar X P i ≤
      ∫ ω, learningRegret π X P ρ n ω ∂P := by
  have := hIID.isProbabilityMeasure; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2; have h1ρ_le : 1 - ρ ≤ 1 := by linarith [hρ.1]
  let ET : Fin K → ℝ := fun i ↦ ∫ ω, (pullCount π X i n ω : ℝ) ∂P
  let sumR2 : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P i₀) ^ 2
  let sumZ2 : Ω → ℝ := fun ω ↦
    (∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P (armSeq π X t ω))) ^ 2
  let sumD2 : Ω → ℝ := fun ω ↦
    ∑ i : Fin K, (pullCount π X i n ω : ℝ) * (armMean X P i - armMean X P i₀) ^ 2
  have hsumR2 : Integrable sumR2 P := integrable_finsetSum _ fun t _ ↦
    (memLp_obsReward_sub_const π hIID hL2 t (armMean X P i₀)).integrable_sq
  have hsumZ2 : Integrable sumZ2 P :=
    (memLp_finsetSum _ fun t _ ↦ memLp_obsReward_sub_armMean_local π hIID hL2 t).integrable_sq
  have hsumD2 : Integrable sumD2 P :=
    integrable_finsetSum _ fun i _ ↦ (integrable_pullCount π hIID.1 i n).mul_const _
  have h2Z : Integrable (fun ω ↦ (2 / (n : ℝ)) * sumZ2 ω) P := hsumZ2.const_mul _
  have h2D : Integrable (fun ω ↦ 2 * sumD2 ω) P := hsumD2.const_mul _
  have h12_int : Integrable (fun ω ↦ sumR2 ω - (2 / (n : ℝ)) * sumZ2 ω) P := hsumR2.sub h2Z
  have hvar_point : ∀ ω, (sumR2 ω - (2 / (n : ℝ)) * sumZ2 ω - 2 * sumD2 ω) / (n : ℝ) ≤
      policyVar π X n ω := fun ω ↦ by
    have hsq := sum_sq_sub_const_eq (obsReward π X) n ω (armMean X P i₀)
    have hsumR : ∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P i₀) =
        (∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P (armSeq π X t ω))) +
          ∑ t ∈ Finset.range n, (armMean X P (armSeq π X t ω) - armMean X P i₀) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    have hD_pull : ∑ t ∈ Finset.range n, (armMean X P (armSeq π X t ω) - armMean X P i₀) ^ 2 =
        sumD2 ω := by
      rw [sum_pullCount_apply π X (fun _ i _ ↦ (armMean X P i - armMean X P i₀) ^ 2) n ω]
      simp [sumD2, Finset.sum_const, nsmul_eq_mul]
    have hcs : (∑ t ∈ Finset.range n, (armMean X P (armSeq π X t ω) - armMean X P i₀)) ^ 2 ≤
        (n : ℝ) * sumD2 ω := by
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hD_pull] using
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ ↦ (1 : ℝ))
          (fun t ↦ armMean X P (armSeq π X t ω) - armMean X P i₀)
    have hm : sampleMean (obsReward π X) n ω - armMean X P i₀ =
        (∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P i₀)) / (n : ℝ) := by
      rw [sampleMean_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hn_pos.ne']
    have h2ab : (∑ t ∈ Finset.range n, (obsReward π X t ω - armMean X P i₀)) ^ 2 ≤
        2 * sumZ2 ω + 2 * ((n : ℝ) * sumD2 ω) := by
      have hsq2 := sq_nonneg ((∑ t ∈ Finset.range n, (obsReward π X t ω -
        armMean X P (armSeq π X t ω))) -
        ∑ t ∈ Finset.range n, (armMean X P (armSeq π X t ω) - armMean X P i₀))
      rw [hsumR]; nlinarith [hcs, hsq2]
    have hm_bd : (n : ℝ) * (sampleMean (obsReward π X) n ω - armMean X P i₀) ^ 2 ≤
        (2 / (n : ℝ)) * sumZ2 ω + 2 * sumD2 ω := by
      rw [hm, div_pow, show (n : ℝ) * ((∑ t ∈ Finset.range n, (obsReward π X t ω -
        armMean X P i₀)) ^ 2 / (n : ℝ) ^ 2) = (∑ t ∈ Finset.range n, (obsReward π X t ω -
        armMean X P i₀)) ^ 2 / (n : ℝ) by field_simp, div_le_iff₀ hn_pos]
      linarith [show ((2 / (n : ℝ)) * sumZ2 ω + 2 * sumD2 ω) * (n : ℝ) =
        2 * sumZ2 ω + 2 * ((n : ℝ) * sumD2 ω) by field_simp]
    rw [div_le_iff₀ hn_pos, mul_comm (policyVar π X n ω) (n : ℝ)]
    change _ ≤ (n : ℝ) * sampleVar (obsReward π X) n ω; linarith [hsq, hm_bd]
  have h123 : Integrable (fun ω ↦ (sumR2 ω - (2 / (n : ℝ)) * sumZ2 ω - 2 * sumD2 ω) / (n : ℝ)) P :=
    (h12_int.sub h2D).div_const _
  have hvar_ge : ((∑ i : Fin K, ET i * armVar X P i) -
        (2 / (n : ℝ)) * ∑ i : Fin K, ET i * armVar X P i -
        ∑ i : Fin K, ET i * (armMean X P i - armMean X P i₀) ^ 2) / (n : ℝ) ≤
      ∫ ω, policyVar π X n ω ∂P := by
    have hmono := integral_mono h123
      (integrable_policyVar π hIID.1 (fun s i ↦ hIID.memLp_arm (hL2 i) s) n) hvar_point
    have hD_eval : ∫ ω, sumD2 ω ∂P = ∑ i : Fin K, ET i * (armMean X P i - armMean X P i₀) ^ 2 := by
      dsimp [sumD2, ET]
      rw [integral_finsetSum _ fun i _ ↦ (integrable_pullCount π hIID.1 i n).mul_const _]
      exact Finset.sum_congr rfl fun i _ ↦ integral_mul_const _ _
    have hlhs : ∫ ω, (sumR2 ω - (2 / (n : ℝ)) * sumZ2 ω - 2 * sumD2 ω) / (n : ℝ) ∂P =
        ((∑ i : Fin K, ET i * armVar X P i) - (2 / (n : ℝ)) * ∑ i : Fin K, ET i * armVar X P i -
          ∑ i : Fin K, ET i * (armMean X P i - armMean X P i₀) ^ 2) / (n : ℝ) := by
      rw [integral_div, integral_sub h12_int h2D, integral_sub hsumR2 h2Z, integral_const_mul,
        integral_const_mul, hD_eval, integral_sum_obsReward_sub_const_sq_eq π hIID hIndep hL2 n i₀,
        integral_sum_centered_sq_eq π hIID hIndep hL2 n]; ring
    exact hlhs ▸ hmono
  have hZ_var_bd : (2 / (n : ℝ)) * ∑ i : Fin K, ET i * armVar X P i ≤
      2 * ∑ i : Fin K, armVar X P i := by
    have hle : ∑ i : Fin K, ET i * armVar X P i ≤ (n : ℝ) * ∑ i : Fin K, armVar X P i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
        (armVar_nonneg X P i)
      have h : ∫ ω, (pullCount π X i n ω : ℝ) ∂P ≤ ∫ _, (n : ℝ) ∂P :=
        integral_mono (integrable_pullCount π hIID.1 i n) (integrable_const (n : ℝ))
          (fun ω ↦ by exact_mod_cast pullCount_le π X i n ω)
      simpa [ET, integral_const, probReal_univ] using h
    calc (2 / (n : ℝ)) * ∑ i : Fin K, ET i * armVar X P i
        ≤ (2 / (n : ℝ)) * ((n : ℝ) * ∑ i : Fin K, armVar X P i) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * ∑ i : Fin K, armVar X P i := by field_simp
  have hD_bd := sum_armMean_sub_sq_le hOptMean ET fun i ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hgap_nn : 0 ≤ (∑ i ∈ suboptArms X P ρ, ET i * armGap X P ρ i) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
      (armGap_nonneg X P ρ i)) hn_pos.le
  have hpen1 : (1 - ρ) * ((∑ i : Fin K, ET i * (armMean X P i - armMean X P i₀) ^ 2) / (n : ℝ)) ≤
      (∑ i ∈ suboptArms X P ρ, ET i * maxMeanDiff X P i ^ 2) / (n : ℝ) :=
    (mul_le_of_le_one_left (div_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (sq_nonneg _)) hn_pos.le)
      h1ρ_le).trans (div_le_div_of_nonneg_right hD_bd hn_pos.le)
  have hpen2 : (1 - ρ) * (((2 / (n : ℝ)) * ∑ i : Fin K, ET i * armVar X P i) / (n : ℝ)) ≤
      (2 / (n : ℝ)) * ∑ i : Fin K, armVar X P i :=
    (mul_le_of_le_one_left (div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (armVar_nonneg X P i)))
      hn_pos.le) h1ρ_le).trans ((div_le_div_of_nonneg_right hZ_var_bd hn_pos.le).trans_eq (by ring))
  rw [integral_learningRegret_eq π hIID hIndep hL2 hn hi₀, neg_div]
  have hmul := mul_le_mul_of_nonneg_left hvar_ge h1ρ
  rw [sub_div, sub_div, mul_sub, mul_sub] at hmul
  change _ ≤ _
  linarith [expected_armMeanVar_diff_eq π n hi₀, hmul, hgap_nn, hpen1, hpen2]

end RegretDecompositions

section ExpectedPullsAndTail

private lemma pullCount_ralcbPolicy_le_one_of_le {K : ℕ} [NeZero K] (ρ θ : ℝ) {Ω : Type*}
    (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) {m : ℕ} (hm : m ≤ K) (ω : Ω) :
    pullCount (ralcbPolicy K ρ θ) X i m ω ≤ 1 := by
  have h1 : pullCount (ralcbPolicy K ρ θ) X i m ω =
      ∑ r ∈ Finset.range m, if r = i.1 then 1 else 0 := Finset.sum_congr rfl fun r hr ↦ by
    rw [armSeq_ralcbPolicy_lt ρ θ X (lt_of_lt_of_le (Finset.mem_range.mp hr) hm) ω]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl
  rw [h1]; exact (Finset.sum_le_sum_of_subset (Finset.range_mono hm)).trans_eq
    (by simp [Finset.sum_ite_eq', Finset.mem_range, i.2])

private lemma pullCount_ralcbPolicy_le_add_sum {K : ℕ} [NeZero K] (ρ θ : ℝ) {Ω : Type*}
    (X : ℕ → Fin K → Ω → ℝ) (i : Fin K) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) (ω : Ω) :
    pullCount (ralcbPolicy K ρ θ) X i n ω ≤ ℓ + ∑ t ∈ Finset.Ico K n,
      if armSeq (ralcbPolicy K ρ θ) X t ω = i ∧ ℓ ≤ pullCount (ralcbPolicy K ρ θ) X i t ω
      then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hnK : n < K
    · rw [Finset.Ico_eq_empty (not_lt.mpr hnK), Finset.sum_empty, add_zero]
      exact (pullCount_ralcbPolicy_le_one_of_le ρ θ X i hnK ω).trans hℓ
    · have hico : Finset.Ico K (n + 1) = insert n (Finset.Ico K n) := by
        ext t; simp [Finset.mem_Ico]; omega
      rw [pullCount_add_one, hico, Finset.sum_insert (by simp)]
      by_cases harm : armSeq (ralcbPolicy K ρ θ) X n ω = i
      · by_cases hcnt : ℓ ≤ pullCount (ralcbPolicy K ρ θ) X i n ω <;>
          simp only [harm, hcnt, and_self, and_false, ite_true, ite_false] <;> omega
      · simp only [harm, false_and, ite_false, add_zero, zero_add]; exact ih

private lemma div_add_one_pow_four_le {t : ℕ} (ht : 1 ≤ t) :
    8 * (t : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 4 ≤ 4 * (1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ)) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht1_pos : (0 : ℝ) < (t + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos t)
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; rfl
  rw [show 4 * (1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ)) = 4 / ((t : ℝ) * ((t + 1 : ℕ) : ℝ)) by
    field_simp; rw [hcast]; ring,
    div_le_div_iff₀ (pow_pos ht1_pos 4) (mul_pos ht_pos ht1_pos), hcast]
  nlinarith [sq_nonneg (t : ℝ)]

private lemma sum_Ico_div_sub_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ)) = 1 / (a : ℝ) - 1 / (b : ℝ) := by
  induction b with
  | zero => have : a = 0 := Nat.le_zero.mp hab; omega
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · rw [show Finset.Ico a (b + 1) = insert b (Finset.Ico a b) by
          ext t; simp [Finset.mem_Ico]; omega,
        Finset.sum_insert (by simp), ih (Nat.lt_succ_iff.mp hlt)]
      have : ((b + 1 : ℕ) : ℝ) = (b : ℝ) + 1 := by push_cast; rfl
      ring

private def ralcbBadEvent {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Fin K → Ω → ℝ)
    (P : Measure Ω) (ρ θ : ℝ) (i i₀ : Fin K) (ℓ t : ℕ) : Set Ω :=
  (⋃ m ∈ Finset.Icc ℓ t, {ω | phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
    |sampleMeanVar (fun r ↦ X r i) ρ m ω - armMeanVar X P ρ i|}) ∪
  (⋃ h ∈ Finset.Icc 1 t, {ω | phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) / (h : ℝ)) ≤
    |sampleMeanVar (fun r ↦ X r i₀) ρ h ω - armMeanVar X P ρ i₀|})

private lemma ralcb_event_subset_bad {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ θ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) (hθ : 0 < θ)
    {n t ℓ : ℕ} (htK : K ≤ t) (htn : t < n) (hℓ1 : 1 ≤ ℓ)
    {i i₀ : Fin K} (hi : i ∉ optArms X P ρ) (hi₀ : i₀ ∈ optArms X P ρ)
    (hℓ_bound : 8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) ≤ (ℓ : ℝ)) :
    {ω | armSeq (ralcbPolicy K ρ θ) X t ω = i ∧
      ℓ ≤ pullCount (ralcbPolicy K ρ θ) X i t ω} ⊆
      ralcbBadEvent X P ρ θ i i₀ ℓ t := by
  intro ω hω
  set m := pullCount (ralcbPolicy K ρ θ) X i t ω
  set h := pullCount (ralcbPolicy K ρ θ) X i₀ t ω
  have hm_mem : m ∈ Finset.Icc ℓ t := Finset.mem_Icc.mpr ⟨hω.2, pullCount_le _ _ _ _ _⟩
  have hh_mem : h ∈ Finset.Icc 1 t :=
    Finset.mem_Icc.mpr ⟨pullCount_ralcbPolicy_ge_one ρ θ X htK i₀ ω, pullCount_le _ _ _ _ _⟩
  have hidx := ralcbIndex_le_of_armSeq_eq htK hω.1 i₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le hℓ1 hω.2)
  have hgap_pos : 0 < armGap X P ρ i := (armGap_pos_iff X P ρ i).mpr hi
  have hphiInv_pos : 0 < phiInv ρ θ (armGap X P ρ i / 2) :=
    phiInv_pos hρ hθ (div_pos hgap_pos two_pos)
  have harg_le : 8 * Real.log ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤
      phiInv ρ θ (armGap X P ρ i / 2) := by
    have hm_ge : 8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) ≤ (m : ℝ) :=
      hℓ_bound.trans (by exact_mod_cast hω.2)
    have hlog_le : Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos t)) (by exact_mod_cast Nat.succ_le_of_lt htn)
    have hdiv_le : 8 * Real.log (n : ℝ) / (m : ℝ) ≤ phiInv ρ θ (armGap X P ρ i / 2) :=
      (div_le_iff₀ hm_pos).mpr (by have := (div_le_iff₀ hphiInv_pos).mp hm_ge; linarith)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by norm_num))
      hm_pos.le).trans hdiv_le
  have hphi_le : phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ armGap X P ρ i / 2 :=
    (phi_mono_left hρ hθ.le harg_le).trans_eq (phi_phiInv hρ hθ (div_pos hgap_pos two_pos).le)
  have hgap_eq : armGap X P ρ i = armMeanVar X P ρ i - armMeanVar X P ρ i₀ := armGap_eq_sub hi₀ i
  simp only [ralcbBadEvent, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  by_cases h1 : phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
      armMeanVar X P ρ i - sampleMeanVar (fun r ↦ X r i) ρ m ω
  · left; exact ⟨m, hm_mem, (h1.trans (le_abs_self _)).trans_eq (abs_sub_comm _ _)⟩
  · right; exact ⟨h, hh_mem, (show phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) / (h : ℝ)) ≤
      sampleMeanVar (fun r ↦ X r i₀) ρ h ω - armMeanVar X P ρ i₀ by linarith).trans
      (le_abs_self _)⟩

private lemma measureReal_ralcbBadEvent_le {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    {ρ θ : ℝ} (hsg : ∀ j, IsSubGaussianWith (X 0 j) θ P) (hθ : 0 < θ)
    (hρ : ρ ∈ Set.Icc 0 1) {i i₀ : Fin K} {ℓ t : ℕ} (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) :
    P.real (ralcbBadEvent X P ρ θ i i₀ ℓ t) ≤ 8 * (t : ℝ) / ((t + 1 : ℕ) : ℝ) ^ 4 := by
  have := hIID.isProbabilityMeasure; let δ : ℝ := 2 / ((t + 1 : ℕ) : ℝ) ^ 4
  have ht1_ge2 : (2 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ ht
  have hpow_ge : (16 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 4 := by
    have h2 : (4 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨by dsimp [δ]; positivity, by
    dsimp [δ]; rw [div_lt_one (by positivity)]; linarith⟩
  have hlog_eq : 2 * Real.log (2 / δ) = 8 * Real.log ((t + 1 : ℕ) : ℝ) := by
    have h2div : 2 / δ = ((t + 1 : ℕ) : ℝ) ^ 4 := by dsimp [δ]; field_simp
    rw [h2div, Real.log_pow]; ring
  have harm : ∀ (k : Fin K) (a : ℕ), 1 ≤ a →
      P.real (⋃ m ∈ Finset.Icc a t,
        {ω | phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
          |sampleMeanVar (fun r ↦ X r k) ρ m ω - armMeanVar X P ρ k|}) ≤
        (t : ℝ) * (4 / ((t + 1 : ℕ) : ℝ) ^ 4) := fun k a ha ↦ by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hterm : ∑ m ∈ Finset.Icc a t,
        P.real {ω | phi ρ θ (8 * Real.log ((t + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
          |sampleMeanVar (fun r ↦ X r k) ρ m ω - armMeanVar X P ρ k|} ≤
        ∑ _m ∈ Finset.Icc a t, (4 / ((t + 1 : ℕ) : ℝ) ^ 4) := Finset.sum_le_sum fun m hm ↦ by
      rw [← hlog_eq]
      exact (lem11_sampleMeanVar_concentration (hIID.iIndepFun_arm k)
        (fun r _ ↦ hIID.identDistrib_arm r k) (hsg k) hθ hρ
        (ha.trans (Finset.mem_Icc.mp hm).1) hδ).trans_eq (by dsimp [δ]; ring)
    rw [Finset.sum_const, nsmul_eq_mul] at hterm
    exact hterm.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc a t).card ≤ t)) (by positivity))
  exact (measureReal_union_le _ _).trans
    ((add_le_add (harm i ℓ hℓ) (harm i₀ 1 le_rfl)).trans_eq (by ring))

private lemma sum_Ico_ralcbBadEvent_le {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    {ρ θ : ℝ} (hsg : ∀ j, IsSubGaussianWith (X 0 j) θ P) (hθ : 0 < θ)
    (hρ : ρ ∈ Set.Icc 0 1) {i i₀ : Fin K} {ℓ a n : ℕ} (hℓ : 1 ≤ ℓ) (ha : 1 ≤ a) :
    ∑ t ∈ Finset.Ico a n, P.real (ralcbBadEvent X P ρ θ i i₀ ℓ t) ≤ 4 / (a : ℝ) := by
  refine (Finset.sum_le_sum fun t ht ↦ (measureReal_ralcbBadEvent_le hIID hsg hθ hρ hℓ
    (ha.trans (Finset.mem_Ico.mp ht).1)).trans
    (div_add_one_pow_four_le (ha.trans (Finset.mem_Ico.mp ht).1))).trans ?_
  rw [← Finset.mul_sum]; by_cases han : a ≤ n
  · rw [sum_Ico_div_sub_div ha han]
    exact (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity] :
      4 * (1 / (a : ℝ) - 1 / (n : ℝ)) ≤ 4 * (1 / (a : ℝ))).trans_eq (by ring)
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]; positivity

/-- Upper bound on the expected number of pulls of any suboptimal arm under RALCB (without
requiring independence between arms). -/
theorem lem4_expected_pulls_bound {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    {θ : ℝ} (hsg : ∀ j, IsSubGaussianWith (X 0 j) θ P) (hθ : 0 < θ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n) {i : Fin K} (hi : i ∉ optArms X P ρ) :
    ∫ ω, (pullCount (ralcbPolicy K ρ θ) X i n ω : ℝ) ∂P ≤
      8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) + 5 := by
  have := hIID.isProbabilityMeasure
  obtain ⟨i₀, hi₀⟩ := optArms_nonempty X P ρ
  have hphiInv_pos : 0 < phiInv ρ θ (armGap X P ρ i / 2) :=
    phiInv_pos hρ hθ (div_pos ((armGap_pos_iff X P ρ i).mpr hi) two_pos)
  set x : ℝ := 8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2)
  have hx_nn : 0 ≤ x :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn))) hphiInv_pos.le
  set ℓ : ℕ := max 1 ⌈x⌉₊
  have hℓ1 : 1 ≤ ℓ := le_max_left 1 _
  have hℓ_bound : x ≤ (ℓ : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast le_max_right 1 ⌈x⌉₊)
  have hℓ_upper : (ℓ : ℝ) ≤ x + 1 := by
    rcases Nat.eq_zero_or_pos ⌈x⌉₊ with h0 | hpos
    · have h1 : ℓ = 1 := by simp [ℓ, h0]
      rw [h1]; norm_num; exact hx_nn
    · rw [show ℓ = ⌈x⌉₊ from max_eq_right (Nat.succ_le_of_lt hpos)]
      exact (Nat.ceil_lt_add_one hx_nn).le
  let S_t : ℕ → Set Ω := fun t ↦ {ω' | armSeq (ralcbPolicy K ρ θ) X t ω' = i ∧
      ℓ ≤ pullCount (ralcbPolicy K ρ θ) X i t ω'}
  have hm_set : ∀ t : ℕ, MeasurableSet (S_t t) := fun t ↦ (measurable_armSeq _ hIID.1 t
    (measurableSet_singleton i)).inter (measurable_pullCount _ hIID.1 i t measurableSet_Ici)
  have hindInt : ∀ t : ℕ, Integrable (fun ω ↦ (S_t t).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    fun t ↦ (integrable_const (1 : ℝ)).indicator (hm_set t)
  have hsumInt : Integrable (fun ω ↦
      ∑ t ∈ Finset.Ico K n, (S_t t).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    integrable_finsetSum _ fun t _ ↦ hindInt t
  have hpoint : ∀ ω, (pullCount (ralcbPolicy K ρ θ) X i n ω : ℝ) ≤
      (ℓ : ℝ) + ∑ t ∈ Finset.Ico K n, (S_t t).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    refine (by exact_mod_cast pullCount_ralcbPolicy_le_add_sum ρ θ X i hℓ1 n ω :
      (pullCount _ _ _ _ _ : ℝ) ≤ (ℓ : ℝ) + ∑ t ∈ Finset.Ico K n,
        (if armSeq (ralcbPolicy K ρ θ) X t ω = i ∧
          ℓ ≤ pullCount (ralcbPolicy K ρ θ) X i t ω then (1 : ℝ) else 0)).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by simp [S_t, Set.indicator_apply]
  have hrhsInt : Integrable (fun ω ↦
      (ℓ : ℝ) + ∑ t ∈ Finset.Ico K n, (S_t t).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const _).add hsumInt
  have hint_le : ∫ ω, (pullCount (ralcbPolicy K ρ θ) X i n ω : ℝ) ∂P ≤
      (ℓ : ℝ) + ∑ t ∈ Finset.Ico K n, P.real (S_t t) := by
    refine (integral_mono (integrable_pullCount _ hIID.1 i n) hrhsInt hpoint).trans_eq ?_
    rw [integral_add (integrable_const _) hsumInt, integral_const, smul_eq_mul, probReal_univ,
      one_mul, integral_finsetSum _ fun t _ ↦ hindInt t]
    exact congrArg ((ℓ : ℝ) + ·) (Finset.sum_congr rfl fun t _ ↦ integral_indicator_one (hm_set t))
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hsum_prob : ∑ t ∈ Finset.Ico K n, P.real (S_t t) ≤ 4 :=
    (Finset.sum_le_sum fun t ht ↦ measureReal_mono (ralcb_event_subset_bad hρ hθ
      (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2 hℓ1 hi hi₀ hℓ_bound)).trans
      ((sum_Ico_ralcbBadEvent_le hIID hsg hθ hρ hℓ1 hK1).trans
        (div_le_self (by norm_num) (by exact_mod_cast hK1)))
  linarith

/-- High-probability upper tail bound on the number of pulls of any suboptimal arm under RALCB
(without requiring independence between arms). -/
theorem lem4_pullCount_tail_bound {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    {θ : ℝ} (hsg : ∀ j, IsSubGaussianWith (X 0 j) θ P) (hθ : 0 < θ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) {n t₀ : ℕ} (ht₀ : 1 ≤ t₀) {i : Fin K} (hi : i ∉ optArms X P ρ) :
    P.real {ω | max t₀ ⌈8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2)⌉₊ <
        pullCount (ralcbPolicy K ρ θ) X i n ω} ≤ 8 / (t₀ : ℝ) := by
  have := hIID.isProbabilityMeasure; obtain ⟨i₀, hi₀⟩ := optArms_nonempty X P ρ
  set ℓ : ℕ := max t₀ ⌈8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2)⌉₊
  have hℓ1 : 1 ≤ ℓ := ht₀.trans (le_max_left t₀ _)
  have hℓ_bound : 8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) ≤ (ℓ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right t₀ _)
  have hsub : {ω | ℓ < pullCount (ralcbPolicy K ρ θ) X i n ω} ⊆
      ⋃ t ∈ Finset.Ico (max K t₀) n, ralcbBadEvent X P ρ θ i i₀ ℓ t := by
    intro ω hω; change ℓ < pullCount (ralcbPolicy K ρ θ) X i n ω at hω
    have hnat := pullCount_ralcbPolicy_le_add_sum ρ θ X i hℓ1 n ω
    have hsum_pos : 0 < ∑ t ∈ Finset.Ico K n, if armSeq (ralcbPolicy K ρ θ) X t ω = i ∧
        ℓ ≤ pullCount (ralcbPolicy K ρ θ) X i t ω then 1 else 0 := by omega
    obtain ⟨t, ht_mem, ht_pos⟩ := Finset.sum_pos_iff.mp hsum_pos
    split_ifs at ht_pos with hcond
    · exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨max_le (Finset.mem_Ico.mp ht_mem).1
        ((le_max_left t₀ _).trans (hcond.2.trans (pullCount_le _ _ _ _ _))),
        (Finset.mem_Ico.mp ht_mem).2⟩) (ralcb_event_subset_bad hρ hθ
          (Finset.mem_Ico.mp ht_mem).1 (Finset.mem_Ico.mp ht_mem).2 hℓ1 hi hi₀ hℓ_bound hcond)
    · omega
  have ht₀_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_biUnion_finset_le (Finset.Ico (max K t₀) n) _).trans
      ((sum_Ico_ralcbBadEvent_le (X := X) (P := P) hIID hsg hθ hρ (i := i) (i₀ := i₀)
        (n := n) hℓ1 (ht₀.trans (le_max_right K t₀))).trans
        ((div_le_div_of_nonneg_left (by norm_num) ht₀_pos
          (by exact_mod_cast le_max_right K t₀)).trans
          (div_le_div_of_nonneg_right (by norm_num) ht₀_pos.le))))

end ExpectedPullsAndTail

section MainTheorems

/-- Finite-time expected learning regret upper bound for RALCB under i.i.d. sub-Gaussian rewards
and independent arms, assuming all optimal arms share the same true mean. -/
theorem thm1_expected_regret_bound {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    (hIndep : IsIndependentArms X P) {θ : ℝ} (hsg : ∀ j, IsSubGaussianWith (X 0 j) θ P)
    (hθ : 0 < θ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1) {n : ℕ} (hn : 1 ≤ n)
    (hOptMean : ∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j) :
    ∫ ω, learningRegret (ralcbPolicy K ρ θ) X P ρ n ω ∂P ≤
      (∑ i ∈ suboptArms X P ρ,
        (8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) + 5) *
          (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
        (5 / (n : ℝ)) * ∑ i : Fin K, armVar X P i := by
  have := hIID.isProbabilityMeasure
  obtain ⟨i₀, hi₀⟩ := optArms_nonempty X P ρ
  refine (eq10_expected_regret_bound (ralcbPolicy K ρ θ) hIID hIndep
    (fun i ↦ (hsg i).memLp_two) hρ hn hi₀ (fun i hi ↦ hOptMean i hi i₀ hi₀)).trans
    (add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right
        (lem4_expected_pulls_bound hIID hsg hθ hρ hn (mem_suboptArms_iff.mp hi))
        (add_nonneg (armGap_nonneg X P ρ i) (mul_nonneg two_pos.le (sq_nonneg _))))
      (Nat.cast_nonneg n)) le_rfl)

/-- Monotonicity of the expected regret upper bound in the sub-Gaussian parameter `θ`: a tighter
bound `θtilde ≤ θ` yields a tighter regret upper bound. -/
theorem thm1_expected_regret_mono_theta {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Fin K → Ω → ℝ) (P : Measure Ω) {ρ θtilde θ : ℝ} {n : ℕ}
    (hρ : ρ ∈ Set.Icc 0 1) (hθt : 0 < θtilde) (hle : θtilde ≤ θ) (hn : 1 ≤ n) :
    (∑ i ∈ suboptArms X P ρ,
      (8 * Real.log (n : ℝ) / phiInv ρ θtilde (armGap X P ρ i / 2) + 5) *
        (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
      (5 / (n : ℝ)) * ∑ i : Fin K, armVar X P i ≤
    (∑ i ∈ suboptArms X P ρ,
      (8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) + 5) *
        (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
      (5 / (n : ℝ)) * ∑ i : Fin K, armVar X P i := by
  refine add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_)
    (Nat.cast_nonneg n)) le_rfl
  have hgap_pos : 0 < armGap X P ρ i := (armGap_pos_iff X P ρ i).mpr (mem_suboptArms_iff.mp hi)
  have hphi_pos : 0 < phiInv ρ θ (armGap X P ρ i / 2) :=
    phiInv_pos hρ (hθt.trans_le hle) (div_pos hgap_pos two_pos)
  have hdiv : 8 * Real.log (n : ℝ) / phiInv ρ θtilde (armGap X P ρ i / 2) ≤
      8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
      hphi_pos (phiInv_antitone_theta hρ hθt hle (div_pos hgap_pos two_pos).le)
  exact mul_le_mul_of_nonneg_right (by linarith)
    (add_nonneg (armGap_nonneg X P ρ i) (mul_nonneg two_pos.le (sq_nonneg _)))

/-- Asymptotic consistency of RALCB: the expected learning regret converges to `0` as the horizon
`n → ∞`. -/
theorem thm1_tendsto_expected_regret_zero {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    (hIndep : IsIndependentArms X P) {θ : ℝ} (hsg : ∀ j, IsSubGaussianWith (X 0 j) θ P)
    (hθ : 0 < θ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hOptMean : ∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j) :
    Filter.Tendsto (fun n ↦ ∫ ω, learningRegret (ralcbPolicy K ρ θ) X P ρ n ω ∂P)
      Filter.atTop (nhds 0) := by
  have := hIID.isProbabilityMeasure; obtain ⟨i₀, hi₀⟩ := optArms_nonempty X P ρ
  set S := suboptArms X P ρ
  set C₁ : ℝ := ∑ i ∈ S, 8 * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2) /
    phiInv ρ θ (armGap X P ρ i / 2)
  set C₂ : ℝ := (∑ i ∈ S, 5 * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) +
    5 * ∑ i : Fin K, armVar X P i
  set D₁ : ℝ := ∑ i ∈ S, 8 * maxMeanDiff X P i ^ 2 / phiInv ρ θ (armGap X P ρ i / 2)
  set D₂ : ℝ := (∑ i ∈ S, 5 * maxMeanDiff X P i ^ 2) + 2 * ∑ i : Fin K, armVar X P i
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using ((hlog.const_mul D₁).add (hinv.const_mul D₂)).neg)
    (by simpa using (hlog.const_mul C₁).add (hinv.const_mul C₂)) ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hge := expected_learningRegret_ge (ralcbPolicy K ρ θ) hIID hIndep
      (fun i ↦ (hsg i).memLp_two) hρ hn hi₀ (fun i hi ↦ hOptMean i hi i₀ hi₀)
    have hp_sum : ∑ i ∈ S, (∫ ω, (pullCount (ralcbPolicy K ρ θ) X i n ω : ℝ) ∂P) *
        maxMeanDiff X P i ^ 2 ≤ ∑ i ∈ S, (8 * Real.log (n : ℝ) /
          phiInv ρ θ (armGap X P ρ i / 2) + 5) * maxMeanDiff X P i ^ 2 :=
      Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
        (lem4_expected_pulls_bound hIID hsg hθ hρ hn (mem_suboptArms_iff.mp hi)) (sq_nonneg _)
    have hlo_eq : -(∑ i ∈ S, (8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) + 5) *
          maxMeanDiff X P i ^ 2) / (n : ℝ) - (2 / (n : ℝ)) * ∑ i : Fin K, armVar X P i =
        -(D₂ * (n : ℝ)⁻¹) + -(D₁ * (Real.log (n : ℝ) / (n : ℝ))) := by
      rw [Finset.sum_congr rfl fun i _ ↦ show (8 * Real.log (n : ℝ) /
        phiInv ρ θ (armGap X P ρ i / 2) + 5) * maxMeanDiff X P i ^ 2 = (8 * maxMeanDiff X P i ^ 2 /
          phiInv ρ θ (armGap X P ρ i / 2)) * Real.log (n : ℝ) + 5 * maxMeanDiff X P i ^ 2 by ring,
        Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp [D₁, D₂]; ring
    exact (hlo_eq ▸ sub_le_sub_right (div_le_div_of_nonneg_right (neg_le_neg hp_sum)
      (Nat.cast_nonneg n)) ((2 / (n : ℝ)) * ∑ i : Fin K, armVar X P i)).trans hge
  · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    refine (thm1_expected_regret_bound hIID hIndep hsg hθ hρ hn hOptMean).trans_eq ?_
    rw [Finset.sum_congr rfl fun i _ ↦ show (8 * Real.log (n : ℝ) /
      phiInv ρ θ (armGap X P ρ i / 2) + 5) * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2) =
      (8 * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2) / phiInv ρ θ (armGap X P ρ i / 2)) *
        Real.log (n : ℝ) + 5 * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2) by ring,
      Finset.sum_add_distrib, ← Finset.sum_mul]; dsimp [C₁, C₂]; ring

/-- Asymptotic optimality of RALCB's expected empirical mean-variance: as `n → ∞`, the expected
policy mean-variance converges to `optMeanVar X P ρ`. -/
theorem thm1_tendsto_expected_policyMeanVar {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    (hIndep : IsIndependentArms X P) {θ : ℝ} (hsg : ∀ j, IsSubGaussianWith (X 0 j) θ P)
    (hθ : 0 < θ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc 0 1)
    (hOptMean : ∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j) :
    Filter.Tendsto (fun n ↦ ∫ ω, policyMeanVar (ralcbPolicy K ρ θ) X ρ n ω ∂P)
      Filter.atTop (nhds (optMeanVar X P ρ)) := by
  have := hIID.isProbabilityMeasure
  have hrew : (fun n ↦ ∫ ω, policyMeanVar (ralcbPolicy K ρ θ) X ρ n ω ∂P) =
      fun n ↦ (∫ ω, learningRegret (ralcbPolicy K ρ θ) X P ρ n ω ∂P) + optMeanVar X P ρ := by
    ext n; have hint := integrable_policyMeanVar (ralcbPolicy K ρ θ) hIID.1
      (fun s i ↦ hIID.memLp_arm ((hsg i).memLp_two) s) ρ n
    change _ = (∫ ω, (policyMeanVar (ralcbPolicy K ρ θ) X ρ n ω - optMeanVar X P ρ) ∂P) +
      optMeanVar X P ρ
    rw [integral_sub hint (integrable_const _), integral_const, smul_eq_mul, probReal_univ,
      one_mul, sub_add_cancel]
  rw [hrew]
  simpa using (thm1_tendsto_expected_regret_zero hIID hIndep hsg hθ hρ hOptMean).add_const
    (optMeanVar X P ρ)

private lemma thm2_pairwise_term_le {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ θ : ℝ} {n : ℕ} {ω : Ω}
    (hρ : ρ ∈ Set.Icc 0 1) (hn : 2 ≤ n) (hPull : ∀ i : Fin K, 1 ≤ pullCount π X i n ω)
    (hGood : ω ∈ goodEvent X P θ n)
    (hOptMean : ∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j) :
    ((1 - ρ) / 2) *
      (∑ i : Fin K, ∑ h ∈ Finset.univ.erase i,
        (pullCount π X i n ω : ℝ) * (pullCount π X h n ω : ℝ) *
        (sampleMean (fun r ↦ X r i) (pullCount π X i n ω) ω -
          sampleMean (fun r ↦ X r h) (pullCount π X h n ω) ω) ^ 2) / (n : ℝ) ^ 2 ≤
      (∑ i ∈ suboptArms X P ρ,
        (pullCount π X i n ω : ℝ) * (2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
        64 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let T : Fin K → ℝ := fun k ↦ (pullCount π X k n ω : ℝ)
  let μbar : Fin K → ℝ := fun k ↦ sampleMean (fun r ↦ X r k) (pullCount π X k n ω) ω
  have hT_nn : ∀ k, 0 ≤ T k := fun k ↦ Nat.cast_nonneg _
  have hT_pos : ∀ k, T k ≠ 0 := fun k ↦ by
    dsimp [T]; exact_mod_cast Nat.one_le_iff_ne_zero.mp (hPull k)
  have hsumT : ∑ i : Fin K, T i = (n : ℝ) := by dsimp [T]; exact_mod_cast sum_pullCount_eq π X n ω
  have hpair_sq : ∀ i h : Fin K, (μbar i - μbar h) ^ 2 ≤ 2 * (armMean X P i - armMean X P h) ^ 2 +
      32 * θ ^ 2 * Real.log (n : ℝ) / T i + 32 * θ ^ 2 * Real.log (n : ℝ) / T h := fun i h ↦ by
    have hsq : ∀ k : Fin K, (μbar k - armMean X P k) ^ 2 ≤ 8 * θ ^ 2 * Real.log (n : ℝ) / T k :=
      fun k ↦ by
        have hbd := pow_le_pow_left₀ (abs_nonneg _) (goodEvent_abs_sampleMean_sub_le hGood k
          (Finset.mem_Icc.mpr ⟨hPull k, pullCount_le π X k n ω⟩)) 2
        rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hbd
        exact hbd.trans_eq (by ring)
    have halg : (μbar i - μbar h) ^ 2 ≤ 2 * (armMean X P i - armMean X P h) ^ 2 +
        4 * (μbar i - armMean X P i) ^ 2 + 4 * (μbar h - armMean X P h) ^ 2 := by
      rw [show μbar i - μbar h = (armMean X P i - armMean X P h) +
        ((μbar i - armMean X P i) - (μbar h - armMean X P h)) by ring]
      nlinarith [sq_nonneg ((armMean X P i - armMean X P h) -
        ((μbar i - armMean X P i) - (μbar h - armMean X P h))),
        sq_nonneg ((μbar i - armMean X P i) + (μbar h - armMean X P h))]
    have hi4 : 4 * (μbar i - armMean X P i) ^ 2 ≤ 32 * θ ^ 2 * Real.log (n : ℝ) / T i :=
      (mul_le_mul_of_nonneg_left (hsq i) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
    have hh4 : 4 * (μbar h - armMean X P h) ^ 2 ≤ 32 * θ ^ 2 * Real.log (n : ℝ) / T h :=
      (mul_le_mul_of_nonneg_left (hsq h) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
    linarith
  let d : Fin K → ℝ := fun i ↦ if i ∈ suboptArms X P ρ then maxMeanDiff X P i ^ 2 else 0
  have hsum_mean : ∑ i : Fin K, ∑ h : Fin K, T i * T h * (armMean X P i - armMean X P h) ^ 2 ≤
      2 * (n : ℝ) * ∑ i ∈ suboptArms X P ρ, T i * maxMeanDiff X P i ^ 2 := by
    have hsplit : ∀ i h : Fin K, (armMean X P i - armMean X P h) ^ 2 ≤ d i + d h := fun i h ↦ by
      by_cases hi : i ∈ optArms X P ρ <;> by_cases hh : h ∈ optArms X P ρ
      · simp only [d, mem_suboptArms_iff, hi, hh, not_true_eq_false, ↓reduceIte,
          hOptMean i hi h hh, sub_self, sq, mul_zero, add_zero, le_refl]
      · have hbd := pow_le_pow_left₀ (abs_nonneg _) (abs_armMean_sub_le_maxMeanDiff X P h i) 2
        rw [sq_abs] at hbd
        rw [show (armMean X P i - armMean X P h) ^ 2 = (armMean X P h - armMean X P i) ^ 2 by ring]
        simp only [d, mem_suboptArms_iff, hi, hh, not_true_eq_false, ↓reduceIte,
          not_false_eq_true, zero_add]; exact hbd
      · have hbd := pow_le_pow_left₀ (abs_nonneg _) (abs_armMean_sub_le_maxMeanDiff X P i h) 2
        rw [sq_abs] at hbd; simp only [d, mem_suboptArms_iff, hi, hh, not_false_eq_true,
          ↓reduceIte, not_true_eq_false, add_zero]; exact hbd
      · have hbd := pow_le_pow_left₀ (abs_nonneg _) (abs_armMean_sub_le_maxMeanDiff X P i h) 2
        rw [sq_abs] at hbd; simp only [d, mem_suboptArms_iff, hi, hh, not_false_eq_true, ↓reduceIte]
        linarith [sq_nonneg (maxMeanDiff X P h)]
    have hle : ∑ i : Fin K, ∑ h : Fin K, T i * T h * (armMean X P i - armMean X P h) ^ 2 ≤
        ∑ i : Fin K, ∑ h : Fin K, (T i * T h * d i + T i * T h * d h) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun h _ ↦ by
        have := mul_le_mul_of_nonneg_left (hsplit i h) (mul_nonneg (hT_nn i) (hT_nn h)); linarith
    have hd_sub : ∑ i : Fin K, T i * d i =
        ∑ i ∈ suboptArms X P ρ, T i * maxMeanDiff X P i ^ 2 := by
      rw [sum_eq_sum_suboptArms_of_opt_zero (X := X) (P := P) (ρ := ρ) T d fun i hi ↦ by
        simp only [d, mem_suboptArms_iff, hi, not_true_eq_false, ↓reduceIte]]
      exact Finset.sum_congr rfl fun i hi ↦ by simp only [d, hi, ↓reduceIte]
    have hs1 : ∑ i : Fin K, ∑ h : Fin K, T i * T h * d i =
        (n : ℝ) * ∑ i ∈ suboptArms X P ρ, T i * maxMeanDiff X P i ^ 2 := by
      rw [← hd_sub, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [show ∀ h : Fin K, T i * T h * d i = T h * (T i * d i) from fun h ↦ by ring,
        ← Finset.sum_mul, hsumT]
    have hs2 : ∑ i : Fin K, ∑ h : Fin K, T i * T h * d h =
        (n : ℝ) * ∑ i ∈ suboptArms X P ρ, T i * maxMeanDiff X P i ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ h i : Fin K, T i * T h * d h = T h * T i * d h from fun h i ↦ by ring]
      exact hs1
    simp_rw [Finset.sum_add_distrib] at hle; rw [hs1, hs2] at hle; linarith
  have hsum_err : ∑ i : Fin K, ∑ h : Fin K, T i * T h *
      (32 * θ ^ 2 * Real.log (n : ℝ) / T i + 32 * θ ^ 2 * Real.log (n : ℝ) / T h) =
      64 * (K : ℝ) * (n : ℝ) * θ ^ 2 * Real.log (n : ℝ) := by
    have hterm : ∀ i h : Fin K, T i * T h * (32 * θ ^ 2 * Real.log (n : ℝ) / T i +
          32 * θ ^ 2 * Real.log (n : ℝ) / T h) =
        32 * θ ^ 2 * Real.log (n : ℝ) * T h + 32 * θ ^ 2 * Real.log (n : ℝ) * T i := fun i h ↦ by
      have hi := hT_pos i; have hh := hT_pos h; field_simp
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsumT, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [← Finset.mul_sum, hsumT]; ring
  have hdrop_pair : ∑ i : Fin K, ∑ h ∈ Finset.univ.erase i, T i * T h * (μbar i - μbar h) ^ 2 ≤
      4 * (n : ℝ) * ∑ i ∈ suboptArms X P ρ, T i * maxMeanDiff X P i ^ 2 +
        64 * (K : ℝ) * (n : ℝ) * θ ^ 2 * Real.log (n : ℝ) := by
    have hdrop : ∑ i : Fin K, ∑ h ∈ Finset.univ.erase i, T i * T h * (μbar i - μbar h) ^ 2 ≤
        ∑ i : Fin K, ∑ h : Fin K, T i * T h * (μbar i - μbar h) ^ 2 := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
    have h1 : ∑ i : Fin K, ∑ h : Fin K, T i * T h * (μbar i - μbar h) ^ 2 ≤
        2 * (∑ i : Fin K, ∑ h : Fin K, T i * T h * (armMean X P i - armMean X P h) ^ 2) +
          ∑ i : Fin K, ∑ h : Fin K, T i * T h * (32 * θ ^ 2 * Real.log (n : ℝ) / T i +
            32 * θ ^ 2 * Real.log (n : ℝ) / T h) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun h _ ↦ ?_
      linarith [mul_le_mul_of_nonneg_left (hpair_sq i h) (mul_nonneg (hT_nn i) (hT_nn h))]
    linarith [hdrop, h1]
  have hdiv_eq : (1 / 2 : ℝ) * (4 * (n : ℝ) * ∑ i ∈ suboptArms X P ρ, T i * maxMeanDiff X P i ^ 2 +
      64 * (K : ℝ) * (n : ℝ) * θ ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ^ 2 =
      (∑ i ∈ suboptArms X P ρ, T i * (2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
        32 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by
    rw [Finset.sum_congr rfl fun i _ ↦ show T i * (2 * maxMeanDiff X P i ^ 2) =
      2 * (T i * maxMeanDiff X P i ^ 2) by ring, ← Finset.mul_sum]; field_simp; ring
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hpos3 : 0 ≤ (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) := by positivity
  have hcoef : (1 - ρ) / 2 ≤ 1 / 2 := by linarith [hρ.1]
  have hsum_nn : 0 ≤ ∑ i : Fin K, ∑ h ∈ Finset.univ.erase i, T i * T h * (μbar i - μbar h) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun h _ ↦ by positivity
  change ((1 - ρ) / 2) * (∑ i : Fin K, ∑ h ∈ Finset.univ.erase i,
      T i * T h * (μbar i - μbar h) ^ 2) / (n : ℝ) ^ 2 ≤
    (∑ i ∈ suboptArms X P ρ, T i * (2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
      64 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ)
  calc ((1 - ρ) / 2) * (∑ i : Fin K, ∑ h ∈ Finset.univ.erase i,
          T i * T h * (μbar i - μbar h) ^ 2) / (n : ℝ) ^ 2
      ≤ (1 / 2 : ℝ) * (4 * (n : ℝ) * ∑ i ∈ suboptArms X P ρ, T i * maxMeanDiff X P i ^ 2 +
          64 * (K : ℝ) * (n : ℝ) * θ ^ 2 * Real.log (n : ℝ)) / (n : ℝ) ^ 2 := by gcongr
    _ = (∑ i ∈ suboptArms X P ρ, T i * (2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
          32 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ) := hdiv_eq
    _ ≤ (∑ i ∈ suboptArms X P ρ, T i * (2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
          64 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) hn_pos.le)

/-- Pathwise regret bound on `goodEvent X P θ n` for any causal policy that has pulled every arm
at least once by round `n`. -/
theorem thm2_goodEvent_regret_bound {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    (π : CausalPolicy K) {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ θ : ℝ} {n : ℕ} {ω : Ω}
    (hθ : 0 ≤ θ) (hρ : ρ ∈ Set.Icc 0 1) (hn : 2 ≤ n)
    (hPull : ∀ i : Fin K, 1 ≤ pullCount π X i n ω) (hGood : ω ∈ goodEvent X P θ n)
    (hOptMean : ∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j) :
    learningRegret π X P ρ n ω ≤
      (∑ i ∈ suboptArms X P ρ,
        (pullCount π X i n ω : ℝ) * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
        phiConcaveBound ρ θ (8 * (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
        64 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := optArms_nonempty X P ρ
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let T : Fin K → ℝ := fun i ↦ (pullCount π X i n ω : ℝ)
  have hsumT : ∑ i : Fin K, T i = (n : ℝ) := by dsimp [T]; exact_mod_cast sum_pullCount_eq π X n ω
  rw [learningRegret_eq_pairwise_decompose π X P hn1 hi₀ ω]
  have hpt : ∀ i : Fin K, T i * (sampleMeanVar (fun r ↦ X r i) ρ (pullCount π X i n ω) ω -
      armMeanVar X P ρ i₀) ≤ T i * (armMeanVar X P ρ i - armMeanVar X P ρ i₀) +
      T i * phiConcaveBound ρ θ (8 * Real.log (n : ℝ) / T i) := fun i ↦ by
    have hmv := (le_abs_self _).trans (goodEvent_abs_sampleMeanVar_sub_le hGood hρ hn1 i
      (Finset.mem_Icc.mpr ⟨hPull i, pullCount_le π X i n ω⟩))
    have hcb := phi_le_phiConcaveBound (θ := θ) hρ.2 (by positivity :
      (0 : ℝ) ≤ 8 * Real.log (n : ℝ) / T i)
    have hmul := mul_le_mul_of_nonneg_left (show sampleMeanVar (fun r ↦ X r i) ρ
        (pullCount π X i n ω) ω - armMeanVar X P ρ i₀ ≤ (armMeanVar X P ρ i -
        armMeanVar X P ρ i₀) + phiConcaveBound ρ θ (8 * Real.log (n : ℝ) / T i) by linarith)
      (Nat.cast_nonneg (α := ℝ) (pullCount π X i n ω))
    linarith
  have hsum_split : (∑ i : Fin K, T i * (armMeanVar X P ρ i - armMeanVar X P ρ i₀)) =
      ∑ i ∈ suboptArms X P ρ, T i * armGap X P ρ i := by
    rw [sum_eq_sum_suboptArms_of_opt_zero T (fun i ↦ armMeanVar X P ρ i - armMeanVar X P ρ i₀)
      fun i hi ↦ by rw [(mem_optArms_iff_eq_optMeanVar X P ρ i).mp hi,
        (mem_optArms_iff_eq_optMeanVar X P ρ i₀).mp hi₀, sub_self]]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [armGap_eq_sub hi₀ i]
  have hconc := sum_mul_phiConcaveBound_div_le (K := K) (ρ := ρ) (θ := θ)
    (c := 8 * Real.log (n : ℝ)) (t := (n : ℝ)) hρ hθ
    (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn1)))
    hn_pos (fun i ↦ Nat.cast_nonneg _) hsumT
  rw [show (K : ℝ) * (8 * Real.log (n : ℝ)) / (n : ℝ) =
    8 * (K : ℝ) * Real.log (n : ℝ) / (n : ℝ) by ring] at hconc
  have hfirst_term : (∑ i : Fin K, T i * (sampleMeanVar (fun r ↦ X r i) ρ
      (pullCount π X i n ω) ω - armMeanVar X P ρ i₀)) / (n : ℝ) ≤
      (∑ i ∈ suboptArms X P ρ, T i * armGap X P ρ i) / (n : ℝ) +
      phiConcaveBound ρ θ (8 * (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hpt i) hn_pos.le).trans
      (by rw [Finset.sum_add_distrib, add_div, hsum_split]; exact add_le_add le_rfl hconc)
  have hsecond_term := thm2_pairwise_term_le π hρ hn hPull hGood hOptMean
  have hsum_merge : (∑ i ∈ suboptArms X P ρ, T i * armGap X P ρ i) / (n : ℝ) +
      (∑ i ∈ suboptArms X P ρ, T i * (2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) =
      (∑ i ∈ suboptArms X P ρ, T i * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  change _ ≤ (∑ i ∈ suboptArms X P ρ, T i * (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) /
    (n : ℝ) + phiConcaveBound ρ θ (8 * (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
    64 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ)
  linarith [hfirst_term, hsecond_term, hsum_merge]

/-- Pathwise regret bound on `goodEvent X P θ n` specialized to the RALCB policy for `K ≤ n`. -/
theorem thm2_goodEvent_regret_bound_ralcb {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} {ρ θ : ℝ} {n : ℕ} {ω : Ω}
    (hθ : 0 ≤ θ) (hρ : ρ ∈ Set.Icc 0 1) (hn : 2 ≤ n) (hKn : K ≤ n)
    (hGood : ω ∈ goodEvent X P θ n)
    (hOptMean : ∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j) :
    learningRegret (ralcbPolicy K ρ θ) X P ρ n ω ≤
      (∑ i ∈ suboptArms X P ρ,
        (pullCount (ralcbPolicy K ρ θ) X i n ω : ℝ) *
          (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
        phiConcaveBound ρ θ (8 * (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
        64 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ) :=
  thm2_goodEvent_regret_bound (ralcbPolicy K ρ θ) hθ hρ hn
    (fun i ↦ pullCount_ralcbPolicy_ge_one ρ θ X hKn i ω) hGood hOptMean

/-- High-probability finite-time regret bound for RALCB (without requiring independence between
arms), combining the uniform empirical mean-variance concentration event with the suboptimal arm
pull-count tail bound. -/
theorem thm2_repaired_high_prob_regret_bound {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Fin K → Ω → ℝ} {P : Measure Ω} (hIID : IsIIDBanditRewards X P)
    {θ : ℝ} (hsg : ∀ j, IsSubGaussianWith (X 0 j) θ P) (hθ : 0 < θ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc 0 1) {n t₀ : ℕ} (hn : 2 ≤ n) (hKn : K ≤ n) (ht₀ : 1 ≤ t₀)
    (hOptMean : ∀ i ∈ optArms X P ρ, ∀ j ∈ optArms X P ρ, armMean X P i = armMean X P j) :
    1 - 4 * (K : ℝ) / (n : ℝ) ^ 3 - 8 * ((suboptArms X P ρ).card : ℝ) / (t₀ : ℝ) ≤
      P.real {ω | learningRegret (ralcbPolicy K ρ θ) X P ρ n ω ≤
        (∑ i ∈ suboptArms X P ρ,
          (8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) + (t₀ : ℝ) + 1) *
            (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
          phiConcaveBound ρ θ (8 * (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
          64 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ)} := by
  have := hIID.isProbabilityMeasure; set S : Finset (Fin K) := suboptArms X P ρ
  let ℓ : Fin K → ℕ := fun i ↦ max t₀ ⌈8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2)⌉₊
  let G : Set Ω := goodEvent X P θ n ∩ ⋂ i ∈ S, {ω | pullCount (ralcbPolicy K ρ θ) X i n ω ≤ ℓ i}
  have hG_meas : MeasurableSet G := (measurableSet_goodEvent hIID.1 P θ n).inter
    (MeasurableSet.biInter S.countable_toSet fun i _ ↦
      measurable_pullCount (ralcbPolicy K ρ θ) hIID.1 i n measurableSet_Iic)
  have hG_sub : G ⊆ {ω | learningRegret (ralcbPolicy K ρ θ) X P ρ n ω ≤
      (∑ i ∈ S, (8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) + (t₀ : ℝ) + 1) *
        (armGap X P ρ i + 2 * maxMeanDiff X P i ^ 2)) / (n : ℝ) +
      phiConcaveBound ρ θ (8 * (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
      64 * (K : ℝ) * θ ^ 2 * Real.log (n : ℝ) / (n : ℝ)} := by
    intro ω ⟨hGood, hPulls⟩; simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hPulls
    refine (thm2_goodEvent_regret_bound_ralcb hθ.le hρ hn hKn hGood hOptMean).trans ?_
    refine add_le_add (add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_)
      (Nat.cast_nonneg n)) le_rfl) le_rfl
    have hphiInv_pos : 0 < phiInv ρ θ (armGap X P ρ i / 2) :=
      phiInv_pos hρ hθ (div_pos ((armGap_pos_iff X P ρ i).mpr (mem_suboptArms_iff.mp hi)) two_pos)
    have hceil_lt : (⌈8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2)⌉₊ : ℝ) <
        8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num)
        (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))) hphiInv_pos.le)
    have hℓ_le : (ℓ i : ℝ) ≤
        8 * Real.log (n : ℝ) / phiInv ρ θ (armGap X P ρ i / 2) + (t₀ : ℝ) + 1 := by
      dsimp [ℓ]; rw [Nat.cast_max]
      exact max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) t₀])
    exact mul_le_mul_of_nonneg_right ((by exact_mod_cast hPulls i hi :
      (pullCount _ _ _ _ _ : ℝ) ≤ (ℓ i : ℝ)).trans hℓ_le)
      (add_nonneg (armGap_nonneg X P ρ i) (mul_nonneg two_pos.le (sq_nonneg _)))
  have hcompl_eq : Gᶜ = (goodEvent X P θ n)ᶜ ∪
      ⋃ i ∈ S, {ω | ℓ i < pullCount (ralcbPolicy K ρ θ) X i n ω} := by ext ω; simp [G, not_le]
  have hbad_le : P.real Gᶜ ≤ 4 * (K : ℝ) / (n : ℝ) ^ 3 + 8 * (S.card : ℝ) / (t₀ : ℝ) := by
    rw [hcompl_eq]
    have h2 : P.real (⋃ i ∈ S, {ω | ℓ i < pullCount (ralcbPolicy K ρ θ) X i n ω}) ≤
        8 * (S.card : ℝ) / (t₀ : ℝ) :=
      (measureReal_biUnion_finset_le S _).trans
        ((Finset.sum_le_sum fun i hi ↦ lem4_pullCount_tail_bound hIID hsg hθ hρ ht₀
          (mem_suboptArms_iff.mp hi)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring))
    exact (measureReal_union_le _ _).trans
      (add_le_add (measureReal_compl_goodEvent_le hIID hsg hn) h2)
  have hadd := measureReal_add_measureReal_compl (μ := P) hG_meas; rw [probReal_univ] at hadd
  exact (by linarith : 1 - 4 * (K : ℝ) / (n : ℝ) ^ 3 - 8 * (S.card : ℝ) / (t₀ : ℝ) ≤
    P.real G).trans (measureReal_mono hG_sub (measure_ne_top P _))

end MainTheorems

end Papers.arxiv_2212_09192
