module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Probability.FunctionalLimit.PoissonLimit
public import Papers.arxiv_2211_01828.WalkRepresentation

import PaperLib.Probability.SkorokhodSpace.Convergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Hitting-Time Fluctuation CLT at the Connectedness Threshold (`eq:tau-1n`)

This module introduces the connectedness-threshold edge probability `connThresholdProb`, the first
hitting time `hitNegOne` (`τ_{-1}^{(n)}`) of `-1` by the Lukasiewicz exploration walk, and proves
the fluctuation central limit theorem (`eq:tau-1n`, line 293 of `PoissonER.tex`) from Section 3 of
Nicolas Curien's *Erdős–Rényi Poissonized* (`arXiv:2211.01828`):

- `connThresholdProb`, `eventually_coe_connThresholdProb`: clamped edge probability
  `p_n = (log n + c) / n` in `[0, 1]`.
- `hitNegOne`, `measurable_hitNegOne`: first hitting time of `-1` by `lukasiewiczWalk`.
- `tendstoInDistribution_hitNegOne_general`, `eq_tau_neg_one_clt`:
  `(hitNegOne - α_n) / √n → B_1` in distribution whenever `|α_n - n| ≤ 2 n^{7/12}`, and in
  particular for `α_n = n`.

The Markov stopping expectation, Poissonized connectedness limit, finite-`n` quasi-monotonicity,
and fixed-size Erdős–Rényi connectedness threshold follow in `Connectedness`.

## Source correspondence

`PoissonER.tex` (lines 287–293):
- Threshold edge probability and hitting time: `connThresholdProb`, `hitNegOne`,
  `measurable_hitNegOne`.
- Equation `\label{eq:tau-1n}` (line 293): `tendstoInDistribution_hitNegOne_general`,
  `eq_tau_neg_one_clt`.
-/

@[expose] public section

namespace Papers.arxiv_2211_01828

open MeasureTheory ProbabilityTheory SimpleGraph Filter Set
open scoped ENNReal NNReal Finset Topology

/-! ### 1. Threshold Edge Probability, Hitting Time, and Measurability -/

/-- Edge probability `p_n = (log n + c) / n` clamped to `[0, 1]`. -/
noncomputable def connThresholdProb (c : ℝ) (n : ℕ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((Real.log (n : ℝ) + c) / (n : ℝ))

/-- Definitional unfolding of `connThresholdProb`. -/
theorem connThresholdProb_def (c : ℝ) (n : ℕ) :
    connThresholdProb c n =
      Set.projIcc (0 : ℝ) 1 zero_le_one ((Real.log (n : ℝ) + c) / (n : ℝ)) := rfl

/-- First hitting time `τ_{-1}` of `-1` by the Lukasiewicz exploration walk `lukasiewiczWalk g`. -/
noncomputable def hitNegOne (g : PoissonERGraph) : ℕ :=
  firstHitBelow (lukasiewiczWalk g) 0 (-1)

/-- Definitional unfolding of `hitNegOne`. -/
theorem hitNegOne_def (g : PoissonERGraph) :
    hitNegOne g = firstHitBelow (lukasiewiczWalk g) 0 (-1) := rfl

private lemma tendsto_log_div_rpow_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (2 / r) * (n : ℝ) ^ (-(r / 2))) atTop (𝓝 0) := by
    have hpow := (tendsto_rpow_neg_atTop (half_pos hr)).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using hpow.const_mul (2 / r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn)) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog : (r / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (r / 2) := by
      rw [← Real.log_rpow hn_pos]
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (r / 2))]
    have hlog' : Real.log (n : ℝ) ≤ (2 / r) * (n : ℝ) ^ (r / 2) := by
      have := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 2 / r by positivity)
      have hcancel : (2 / r) * ((r / 2) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
        field_simp [hr.ne']
      linarith
    calc Real.log (n : ℝ) / (n : ℝ) ^ r
      _ ≤ ((2 / r) * (n : ℝ) ^ (r / 2)) / (n : ℝ) ^ r :=
        div_le_div_of_nonneg_right hlog' (by positivity)
      _ = (2 / r) * ((n : ℝ) ^ (r / 2) * ((n : ℝ) ^ r)⁻¹) := by rw [div_eq_mul_inv, mul_assoc]
      _ = (2 / r) * (n : ℝ) ^ (-(r / 2)) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 2; ring

private lemma tendsto_log_add_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) + c) / (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using tendsto_log_div_rpow_nat one_pos
  have h2 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat c
  simpa [add_div, add_zero] using h1.add h2

/-- Eventually `(connThresholdProb c n : ℝ) = (Real.log n + c) / n`. -/
theorem eventually_coe_connThresholdProb (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, (connThresholdProb c n : ℝ) = (Real.log (n : ℝ) + c) / (n : ℝ) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) + c) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop 0,
    (tendsto_log_add_div_nat c).eventually (Iio_mem_nhds one_pos)] with n hn hpos hlt
  have hmem : (Real.log (n : ℝ) + c) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hpos (Nat.cast_nonneg n), hlt.le⟩
  simp [connThresholdProb, Set.projIcc_of_mem zero_le_one hmem]

/-- Eventually `(connThresholdProb c n : ℝ) = (Real.log n + c) / n` and lies in `(0, 1 / 2]`. -/
theorem eventually_connThresholdProb_bounds (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      (connThresholdProb c n : ℝ) = (Real.log (n : ℝ) + c) / (n : ℝ) ∧
        0 < (connThresholdProb c n : ℝ) ∧ (connThresholdProb c n : ℝ) ≤ 1 / 2 := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) + c) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  filter_upwards [eventually_ge_atTop 1, eventually_coe_connThresholdProb c,
    hlog.eventually_gt_atTop 0,
    (tendsto_log_add_div_nat c).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with n hn hcoe hpos hhalf
  refine ⟨hcoe, ?_, ?_⟩
  · rw [hcoe]; exact div_pos hpos (Nat.cast_pos.mpr (by omega))
  · rw [hcoe]; exact hhalf.le

private noncomputable def hitNegOneOfWalk (S : ℕ → ℤ) : ℕ := by
  classical
  exact if h : ∃ i, S i = -1 then Nat.find h else 0

private lemma firstHitBelow_zero_eq_hitNegOneOfWalk (S : ℕ → ℤ) :
    firstHitBelow S 0 (-1) = hitNegOneOfWalk S := by
  classical
  by_cases hex : ∃ i ≥ 0, S i = -1
  · have hex' : ∃ i, S i = -1 := let ⟨i, _, hi⟩ := hex; ⟨i, hi⟩
    have hdef : hitNegOneOfWalk S = Nat.find hex' := by
      simp only [hitNegOneOfWalk, hex', ↓reduceDIte]
    rw [hdef]
    exact le_antisymm
      (firstHitBelow_le (Nat.zero_le _) (Nat.find_spec hex'))
      (Nat.find_min' hex' (firstHitBelow_eq hex))
  · have hnot' : ¬ ∃ i, S i = -1 := fun ⟨i, hi⟩ ↦ hex ⟨i, Nat.zero_le i, hi⟩
    rw [firstHitBelow_of_not_exists hex]
    simp only [hitNegOneOfWalk, hnot', ↓reduceDIte]

private lemma measurable_hitNegOneOfWalk : Measurable hitNegOneOfWalk := by
  intro s _
  have hbi : hitNegOneOfWalk ⁻¹' s = ⋃ k ∈ s, hitNegOneOfWalk ⁻¹' {k} := by
    ext S; simp
  rw [hbi]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hset : hitNegOneOfWalk ⁻¹' {0} =
        {S : ℕ → ℤ | S 0 = -1} ∪ ⋂ i : ℕ, {S : ℕ → ℤ | S i ≠ -1} := by
      classical
      ext S
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_ofPred_eq, hitNegOneOfWalk]
      by_cases hex : ∃ i, S i = -1
      · simp only [hex, ↓reduceDIte, Nat.find_eq_zero]
        exact ⟨Or.inl, fun h ↦ h.elim id fun hall ↦ let ⟨i, hi⟩ := hex; absurd hi (hall i)⟩
      · simp only [hex, ↓reduceDIte]
        exact ⟨fun _ ↦ Or.inr fun i hi ↦ hex ⟨i, hi⟩, fun _ ↦ trivial⟩
    rw [hset]
    exact ((measurable_pi_apply 0) (measurableSet_singleton (-1))).union
      (MeasurableSet.iInter fun i ↦ ((measurable_pi_apply i) (measurableSet_singleton (-1))).compl)
  · have hset : hitNegOneOfWalk ⁻¹' {k} =
        {S : ℕ → ℤ | S k = -1} ∩ ⋂ j ∈ Finset.range k, {S : ℕ → ℤ | S j ≠ -1} := by
      classical
      ext S
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_ofPred_eq, hitNegOneOfWalk]
      by_cases hex : ∃ i, S i = -1
      · simp only [hex, ↓reduceDIte, Nat.find_eq_iff]
      · simp only [hex, ↓reduceDIte]
        exact ⟨fun h0 ↦ absurd h0.symm hk, fun ⟨hSk, _⟩ ↦ absurd ⟨k, hSk⟩ hex⟩
    rw [hset]
    exact ((measurable_pi_apply k) (measurableSet_singleton (-1))).inter
      (Finset.measurableSet_biInter (Finset.range k) fun j _ ↦
        ((measurable_pi_apply j) (measurableSet_singleton (-1))).compl)

private lemma measurable_firstHitBelow_zero_neg_one :
    Measurable fun S : ℕ → ℤ ↦ firstHitBelow S 0 (-1) := by
  have heq : (fun S : ℕ → ℤ ↦ firstHitBelow S 0 (-1)) = hitNegOneOfWalk :=
    funext firstHitBelow_zero_eq_hitNegOneOfWalk
  rw [heq]; exact measurable_hitNegOneOfWalk

/-- Measurability of the first hitting time `hitNegOne : PoissonERGraph → ℕ`. -/
@[fun_prop]
theorem measurable_hitNegOne : Measurable hitNegOne := by
  have heq : hitNegOne = fun g ↦ firstHitBelow (lukasiewiczWalk g) 0 (-1) :=
    funext hitNegOne_def
  rw [heq]
  exact measurable_firstHitBelow_zero_neg_one.comp
    (measurable_pi_iff.mpr measurable_lukasiewiczWalk)

/-! ### 2. Analytic, Tail, and Tightness Estimates for `eq:tau-1n` -/

private lemma exists_eq_of_neg_one_le_step' {S : ℕ → ℤ}
    (hstep : ∀ i, -1 ≤ S (i + 1) - S i) {a b : ℕ} (hab : a ≤ b) {m : ℤ}
    (ha : m ≤ S a) (hb : S b ≤ m) : ∃ i, a ≤ i ∧ i ≤ b ∧ S i = m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => exact ⟨a, le_rfl, le_rfl, le_antisymm (by simpa using hb) ha⟩
  | succ d ih =>
    by_cases hhit : S (a + (d + 1)) = m
    · exact ⟨a + (d + 1), Nat.le_add_right a (d + 1), le_rfl, hhit⟩
    · have hlt : S (a + (d + 1)) < m := lt_of_le_of_ne hb hhit
      have hprev : S (a + d) ≤ m := by
        have hs := hstep (a + d)
        rw [show a + d + 1 = a + (d + 1) by ring] at hs
        omega
      obtain ⟨i, hai, hid, hi⟩ := ih hprev
      exact ⟨i, hai, hid.trans (Nat.le_succ _), hi⟩

private lemma discrete_concave_min_le {f : ℕ → ℝ}
    (hanti : ∀ i j, i ≤ j → f (j + 1) - f j ≤ f (i + 1) - f i)
    {a k b : ℕ} (hak : a ≤ k) (hkb : k ≤ b) :
    min (f a) (f b) ≤ f k := by
  by_contra! hlt
  have hfa : f k < f a := hlt.trans_le (min_le_left _ _)
  have hfb : f k < f b := hlt.trans_le (min_le_right _ _)
  have hex_i : ∃ i ∈ Finset.Ico a k, f (i + 1) - f i < 0 := by
    by_contra! hall
    have hsum : 0 ≤ ∑ i ∈ Finset.Ico a k, (f (i + 1) - f i) := Finset.sum_nonneg hall
    have htel : ∑ i ∈ Finset.Ico a k, (f (i + 1) - f i) = f k - f a :=
      Finset.sum_Ico_sub f hak
    linarith
  have hex_j : ∃ j ∈ Finset.Ico k b, 0 < f (j + 1) - f j := by
    by_contra! hall
    have hsum : ∑ j ∈ Finset.Ico k b, (f (j + 1) - f j) ≤ 0 := Finset.sum_nonpos hall
    have htel : ∑ j ∈ Finset.Ico k b, (f (j + 1) - f j) = f b - f k :=
      Finset.sum_Ico_sub f hkb
    linarith
  obtain ⟨i, hi, hfi⟩ := hex_i
  obtain ⟨j, hj, hfj⟩ := hex_j
  have hij : i ≤ j := le_trans (Finset.mem_Ico.mp hi).2.le (Finset.mem_Ico.mp hj).1
  linarith [hanti i j hij]

private lemma one_sub_pow_ge_div_one_add {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    ((k : ℝ) * p) / (1 + (k : ℝ) * p) ≤ 1 - (1 - p) ^ k := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have hpow : (1 - p) ^ k ≤ Real.exp (-((k : ℝ) * p)) := by
    calc (1 - p) ^ k ≤ (Real.exp (-p)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp (-((k : ℝ) * p)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hku : 0 ≤ (k : ℝ) * p := mul_nonneg (Nat.cast_nonneg k) hp0
  have hexp : 1 + (k : ℝ) * p ≤ Real.exp ((k : ℝ) * p) := by
    linarith [Real.add_one_le_exp ((k : ℝ) * p)]
  have hinv : Real.exp (-((k : ℝ) * p)) ≤ (1 + (k : ℝ) * p)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) hexp
  have hsub : 1 - (1 + (k : ℝ) * p)⁻¹ = ((k : ℝ) * p) / (1 + (k : ℝ) * p) := by
    field_simp [show (1 + (k : ℝ) * p) ≠ 0 by positivity]; ring
  linarith

private lemma poisson_lower_tail_chernoff (r : ℝ≥0) (k : ℕ) :
    (poissonMeasure r).real {m : ℕ | m ≤ k} ≤ Real.exp ((k : ℝ) - (r : ℝ) / 2) := by
  let ν : Measure ℝ := (poissonMeasure r).map (Nat.cast : ℕ → ℝ)
  have hmeas_nat : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hset : (poissonMeasure r).real {m : ℕ | m ≤ k} = ν.real (Set.Iic (k : ℝ)) := by
    rw [measureReal_def, measureReal_def, Measure.map_apply hmeas_nat measurableSet_Iic]
    congr 2; ext m; simp
  rw [hset]
  have hmgf := measure_le_le_exp_mul_mgf (μ := ν) (X := id) (t := -1) (ε := (k : ℝ))
    (by norm_num) (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r (-1))
  have hval : mgf id ν (-1) = Real.exp ((r : ℝ) * (Real.exp (-1) - 1)) :=
    congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure r) (-1)
  rw [hval] at hmgf
  refine hmgf.trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_inv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ zero_lt_two he1
  nlinarith [r.coe_nonneg]

private lemma tendstoInDistribution_stdPoissonScaledCadlag_eval_one :
    TendstoInDistribution (fun (n : ℕ) ω ↦ stdPoissonScaledCadlag (n : ℝ) ω 1) atTop
      (fun ω ↦ gluedWienerPath ω 1) (fun _ ↦ stdExpSpace) stdWienerInfinitePi := by
  have hD := tendstoInDistribution_stdPoissonScaledCadlag tendsto_natCast_atTop_atTop
  have h := hD.comp_seq_eval
    (Φn := fun _ (x : SkorokhodSpace ℝ) ↦ x 1) (Φ := fun x : SkorokhodSpace ℝ ↦ x 1)
    (C := {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)})
    (fun _ ↦ SkorokhodSpace.measurable_eval 1) (SkorokhodSpace.measurable_eval 1)
    SkorokhodSpace.measurableSet_continuous (.of_forall fun ω ↦ (gluedWienerPath ω).continuous)
    fun x hx u hu ↦
      ((SkorokhodSpace.continuousAt_eval_of_continuousAt (t := (1 : ℝ≥0))
        hx.continuousAt).tendsto).comp hu
  simpa only [Function.comp_def, SkorokhodSpace.ofContinuous_apply] using h

private lemma tendstoInDistribution_stdPoissonScaledCadlag_supNormAt_two :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ SkorokhodSpace.supNormAt 2 (stdPoissonScaledCadlag (n : ℝ) ω)) atTop
      (fun ω ↦ SkorokhodSpace.supNormAt 2 (SkorokhodSpace.ofContinuous (gluedWienerPath ω)))
      (fun _ ↦ stdExpSpace) stdWienerInfinitePi := by
  have hD := tendstoInDistribution_stdPoissonScaledCadlag tendsto_natCast_atTop_atTop
  have h := hD.comp_seq_eval
    (Φn := fun _ ↦ SkorokhodSpace.supNormAt (2 : ℝ≥0))
    (Φ := SkorokhodSpace.supNormAt (2 : ℝ≥0))
    (C := {x : SkorokhodSpace ℝ | Continuous (x : ℝ≥0 → ℝ)})
    (fun _ ↦ SkorokhodSpace.measurable_supNormAt 2) (SkorokhodSpace.measurable_supNormAt 2)
    SkorokhodSpace.measurableSet_continuous (.of_forall fun ω ↦ (gluedWienerPath ω).continuous)
    fun x hx u hu ↦
      ((SkorokhodSpace.continuousAt_supNormAt_of_continuous (2 : ℝ≥0) hx).tendsto).comp hu
  simpa only [Function.comp_def] using h

private lemma exists_tight_bound_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}
    (hX : TendstoInDistribution X atTop Z P P') {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop, P n {ω | M ≤ |X n ω|} < δ := by
  let A (m : ℕ) : Set ℝ := {x : ℝ | (m : ℝ) ≤ |x|}
  have hA_closed (m : ℕ) : IsClosed (A m) :=
    isClosed_le continuous_const continuous_abs
  have hA_anti : Antitone A := fun m₁ m₂ hm x hx ↦ by
    dsimp only [A, Set.mem_ofPred_eq] at hx ⊢
    exact (Nat.cast_le.mpr hm).trans hx
  have hA_inter : ⋂ m : ℕ, A m = ∅ := by
    ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
      Set.mem_ofPred_eq, not_le]
    exact exists_nat_gt |x|
  have hZ_lim : Tendsto (fun m : ℕ ↦ (P'.map Z) (A m)) atTop (𝓝 0) := by
    have h0 : (P'.map Z) (⋂ m : ℕ, A m) = 0 := by rw [hA_inter, measure_empty]
    simpa only [Function.comp_def, h0] using
      tendsto_measure_iInter_atTop (fun m ↦ (hA_closed m).measurableSet.nullMeasurableSet)
        hA_anti ⟨0, measure_ne_top (P'.map Z) (A 0)⟩
  obtain ⟨m, hm⟩ := (hZ_lim.eventually (Iio_mem_nhds hδ)).exists
  let M : ℝ := max (m : ℝ) 1
  have hM_ge : (m : ℝ) ≤ M := le_max_left _ _
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto (hA_closed m)
  have hlt : limsup (fun n ↦ (P n).map (X n) (A m)) atTop < δ := hlim.trans_lt hm
  refine ⟨M, le_max_right _ _, ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  have hsub : {ω | M ≤ |X n ω|} ⊆ X n ⁻¹' A m := fun ω hω ↦ hM_ge.trans hω
  calc P n {ω | M ≤ |X n ω|}
    _ ≤ P n (X n ⁻¹' A m) := measure_mono hsub
    _ = ((P n).map (X n)) (A m) :=
      (Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n)
        (hA_closed m).measurableSet).symm
    _ < δ := hn

private lemma tendsto_small_k_poisson_bad (c : ℝ) {α : ℕ → ℝ≥0}
    (hα : ∀ᶠ n : ℕ in atTop, |(α n : ℝ) - (n : ℝ)| ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12)) :
    Tendsto (fun n : ℕ ↦
      stdExpSpace {ω | ∃ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊,
        (stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k) ω : ℤ) - (k : ℤ) < 0})
      atTop (𝓝 0) := by
  have hr_lim : Tendsto (fun n : ℕ ↦ Real.exp (-((1 : ℝ) / 16) * Real.log (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp <|
      (Filter.tendsto_const_mul_atBot_of_neg (by norm_num : -((1 : ℝ) / 16) < 0)).mpr
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound_lim : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (2 * Real.exp (-((1 : ℝ) / 16) * Real.log (n : ℝ))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa [mul_zero] using hr_lim.const_mul 2)
  have hα_frac : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 12 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [neg_div, mul_zero] using h.const_mul 2
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_lim
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop 3, hα, eventually_connThresholdProb_bounds c,
    hα_frac.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
    hlog_top.eventually_ge_atTop (max (4 * |c|) 32),
    hr_lim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with n hn hαn ⟨hp_eq, hp_pos, hp_half⟩ hfrac hlog hr_half
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hlog)
  have hα_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (α n : ℝ) := by
    have hpow : (n : ℝ) ^ ((7 : ℝ) / 12) = (n : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12) := by
      rw [← Real.rpow_one_add' hn_pos.le (by norm_num)]; congr 1; norm_num
    have hdiff : (n : ℝ) - (α n : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) := by
      calc (n : ℝ) - (α n : ℝ) ≤ |(α n : ℝ) - (n : ℝ)| := by
            rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12) := hαn
        _ = (2 * (n : ℝ) ^ (-(5 : ℝ) / 12)) * (n : ℝ) := by rw [hpow]; ring
        _ ≤ (1 / 4 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hfrac.le hn_pos.le
    linarith
  have hlog_c_ge : (3 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) + c := by
    have hc : |c| ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
      linarith [(le_max_left (4 * |c|) 32).trans hlog]
    linarith [(abs_le.mp hc).1]
  have hlog_c_le : Real.log (n : ℝ) + c ≤ 2 * Real.log (n : ℝ) := by
    have hc : |c| ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
      linarith [(le_max_left (4 * |c|) 32).trans hlog]
    linarith [(abs_le.mp hc).2]
  let r : ℝ := Real.exp (-((1 : ℝ) / 16) * Real.log (n : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hsub_union : {ω | ∃ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊,
      (stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k) ω : ℤ) - (k : ℤ) < 0} ⊆
      ⋃ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊,
        {ω | stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k) ω ≤ k} := by
    rintro ω ⟨k, hk, hlt⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨k, hk, by omega⟩
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊) :
      stdExpSpace {ω | stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k) ω ≤ k} ≤
        ENNReal.ofReal (r ^ k) := by
    have hk_le : (k : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by positivity))
    have hkp_le : (k : ℝ) * (connThresholdProb c n : ℝ) ≤ 2 := by
      have hpos' : 0 ≤ (Real.log (n : ℝ) + c) / (n : ℝ) := hp_eq ▸ hp_pos.le
      rw [hp_eq]
      calc (k : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ))
        _ ≤ ((n : ℝ) / Real.log (n : ℝ)) * ((2 * Real.log (n : ℝ)) / (n : ℝ)) := by gcongr
        _ = 2 := by field_simp [hn_pos.ne', hlog_pos.ne']
    have hrate_ge : (3 / 16 : ℝ) * (k : ℝ) * Real.log (n : ℝ) ≤
        (lukaRate (α n) (connThresholdProb c n) k : ℝ) := by
      rw [coe_lukaRate]
      have h1p := one_sub_pow_ge_div_one_add hp_pos.le (hp_half.trans (by norm_num)) k
      have hdiv : ((k : ℝ) * (connThresholdProb c n : ℝ)) / 3 ≤
          ((k : ℝ) * (connThresholdProb c n : ℝ)) / (1 + (k : ℝ) * (connThresholdProb c n : ℝ)) :=
        div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) hp_pos.le) (by positivity)
          (by linarith)
      have hkp_ge : (3 / 4 : ℝ) * (k : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤
          (k : ℝ) * (connThresholdProb c n : ℝ) := by
        rw [hp_eq]
        have := mul_le_mul_of_nonneg_left hlog_c_ge (Nat.cast_nonneg k)
        calc (3 / 4 : ℝ) * (k : ℝ) * Real.log (n : ℝ) / (n : ℝ)
          _ = (k : ℝ) * ((3 / 4 : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by ring
          _ ≤ (k : ℝ) * (Real.log (n : ℝ) + c) / (n : ℝ) :=
            div_le_div_of_nonneg_right this hn_pos.le
          _ = (k : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := by ring
      calc (3 / 16 : ℝ) * (k : ℝ) * Real.log (n : ℝ)
        _ = ((3 / 4 : ℝ) * (n : ℝ)) *
            (((3 / 4 : ℝ) * (k : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / 3) := by
          field_simp [hn_pos.ne']; ring
        _ ≤ (α n : ℝ) * (((k : ℝ) * (connThresholdProb c n : ℝ)) / 3) := by gcongr
        _ ≤ (α n : ℝ) * (1 - (1 - (connThresholdProb c n : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left (hdiv.trans h1p) (α n).coe_nonneg
    have hlaw := hasLaw_stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k)
    have hpre : {ω | stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k) ω ≤ k} =
        (stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k)) ⁻¹' {m : ℕ | m ≤ k} := rfl
    rw [hpre, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable .of_discrete, hlaw.map_eq,
      ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((poisson_lower_tail_chernoff _ k).trans ?_)
    have hrpow : r ^ k = Real.exp ((k : ℝ) * (-((1 : ℝ) / 16) * Real.log (n : ℝ))) := by
      dsimp only [r]; rw [← Real.exp_nat_mul]
    rw [hrpow]
    refine Real.exp_le_exp.mpr ?_
    have hlog32 : (32 : ℝ) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlog
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  have hsum_le : ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊, r ^ k ≤ 2 * r := by
    have hle1 : ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊, r ^ k ≤
        ∑' k : ℕ, r ^ (k + 1) := by
      have hsumm : Summable (fun k : ℕ ↦ r ^ (k + 1)) :=
        (summable_geometric_of_lt_one hr_pos.le (hr_half.trans (by norm_num))).comp_injective
          Nat.succ_injective
      have hfin : ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊, r ^ k =
          ∑ m ∈ Finset.range ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊, r ^ (m + 1) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
      rw [hfin]
      exact hsumm.sum_le_tsum _ (fun m _ ↦ pow_nonneg hr_pos.le _)
    have htsum : ∑' k : ℕ, r ^ (k + 1) = r / (1 - r) := by
      have hshift : (fun k : ℕ ↦ r ^ (k + 1)) = fun k ↦ r * r ^ k := by
        funext k; rw [pow_succ']
      rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le (hr_half.trans (by norm_num)),
        div_eq_mul_inv]
    have h2r : r / (1 - r) ≤ 2 * r := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - r)]; nlinarith
    exact hle1.trans (htsum ▸ h2r)
  calc stdExpSpace {ω | ∃ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊,
        (stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k) ω : ℤ) - (k : ℤ) < 0}
    _ ≤ stdExpSpace (⋃ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊,
        {ω | stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k) ω ≤ k}) :=
      measure_mono hsub_union
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊,
        stdExpSpace {ω | stdPoissonProcess (lukaRate (α n) (connThresholdProb c n) k) ω ≤ k} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊, ENNReal.ofReal (r ^ k) :=
      Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊, r ^ k) :=
      (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ pow_nonneg hr_pos.le k).symm
    _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal hsum_le

private lemma tendsto_window_poisson_osc (c : ℝ) {α : ℕ → ℝ≥0}
    (hα : ∀ᶠ n : ℕ in atTop, |(α n : ℝ) - (n : ℝ)| ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12))
    (A : ℝ) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦
      stdExpSpace {ω | ∃ k ∈ Finset.Icc ⌊(α n : ℝ) - A * √(n : ℝ)⌋₊
          ⌊(α n : ℝ) + A * √(n : ℝ)⌋₊,
        η ≤ |stdPoissonScaledCadlag (n : ℝ) ω
            (lukaRate (α n) (connThresholdProb c n) k / (n : ℝ≥0)) -
          stdPoissonScaledCadlag (n : ℝ) ω 1|}) atTop (𝓝 0) := by
  classical
  let k₂ (n : ℕ) : ℕ := ⌊(α n : ℝ) - A * √(n : ℝ)⌋₊
  let k₃ (n : ℕ) : ℕ := ⌊(α n : ℝ) + A * √(n : ℝ)⌋₊
  let tval (n k : ℕ) : ℝ≥0 := lukaRate (α n) (connThresholdProb c n) k / (n : ℝ≥0)
  let bad (n : ℕ) (ω : ℕ → ℝ) : Prop :=
    ∃ k ∈ Finset.Icc (k₂ n) (k₃ n),
      η ≤ |stdPoissonScaledCadlag (n : ℝ) ω (tval n k) - stdPoissonScaledCadlag (n : ℝ) ω 1|
  let τn (n : ℕ) (ω : ℕ → ℝ) (t : ℝ≥0) : ℝ≥0 :=
    if h : t = 1 ∧ bad n ω then tval n (Classical.choose h.2) else t
  have hτ : ∀ (T : ℝ≥0) (r : ℝ), 0 < r →
      Tendsto (fun n ↦ stdExpSpace {ω | ∃ t ≤ T, r ≤ |(τn n ω t : ℝ) - (t : ℝ)|})
        atTop (𝓝 0) := by
    intro T r hr
    have hdev : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.Icc (k₂ n) (k₃ n),
        |(tval n k : ℝ) - 1| < r := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 12 by norm_num)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, mul_zero] using h.const_mul 2
      have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * Real.exp (-(3 / 4 : ℝ) * c) *
          (n : ℝ) ^ (-(3 : ℝ) / 4)) atTop (𝓝 0) := by
        have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp
          tendsto_natCast_atTop_atTop
        simpa [neg_div, mul_zero] using h.const_mul (2 * Real.exp (-(3 / 4 : ℝ) * c))
      have h3 : Tendsto (fun n : ℕ ↦ (A * √(n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have ha : Tendsto (fun n : ℕ ↦ A * (n : ℝ) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
          have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
            tendsto_natCast_atTop_atTop
          simpa [neg_div, mul_zero] using h.const_mul A
        have hb : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_div_atTop_nhds_zero_nat 1
        have hsum : Tendsto (fun n : ℕ ↦ A * (n : ℝ) ^ (-(1 : ℝ) / 2) + (1 : ℝ) / (n : ℝ))
            atTop (𝓝 0) := by simpa [add_zero] using ha.add hb
        refine hsum.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hsqrt_div : (n : ℝ) ^ (-(1 : ℝ) / 2) = √(n : ℝ) / (n : ℝ) := by
          rw [neg_div, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]
          have hsq := Real.mul_self_sqrt hn_pos.le
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
          linarith
        rw [add_div, hsqrt_div]; ring
      filter_upwards [eventually_ge_atTop 2, hα, eventually_connThresholdProb_bounds c,
        h1.eventually (Iio_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (half_pos hr))),
        h2.eventually (Iio_mem_nhds (half_pos hr)),
        h3.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))]
        with n hn hαn ⟨hp_eq, hp_pos, hp_half⟩ h1n h2n h3n k hk
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1_8 : (2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12) < 1 / 8 :=
        h1n.trans_le (min_le_left _ _)
      have h1_r : (2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12) < r / 2 :=
        h1n.trans_le (min_le_right _ _)
      have hα_div : |(α n : ℝ) / (n : ℝ) - 1| ≤ (2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12) := by
        rw [show (α n : ℝ) / (n : ℝ) - 1 = ((α n : ℝ) - (n : ℝ)) / (n : ℝ) by
          field_simp [hn_pos.ne']]
        rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
        have hpow : (n : ℝ) ^ ((7 : ℝ) / 12) = (n : ℝ) ^ (-(5 : ℝ) / 12) * (n : ℝ) := by
          rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
        linarith
      have hα_le_2n : (α n : ℝ) ≤ 2 * (n : ℝ) := by
        have := (abs_le.mp (hα_div.trans h1_8.le)).2
        rw [sub_le_iff_le_add, div_le_iff₀ hn_pos] at this; linarith
      have hk_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (k : ℝ) := by
        have hk2 : (α n : ℝ) - A * √(n : ℝ) - 1 < (k₂ n : ℝ) :=
          sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
        have hk_ge_k2 : (k₂ n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1
        have hα_ge : (7 / 8 : ℝ) * (n : ℝ) ≤ (α n : ℝ) := by
          have := (abs_le.mp (hα_div.trans h1_8.le)).1
          rw [le_sub_iff_add_le, le_div_iff₀ hn_pos] at this; linarith
        have hA_le : A * √(n : ℝ) + 1 ≤ (1 / 8 : ℝ) * (n : ℝ) :=
          (div_lt_iff₀ hn_pos).mp h3n |>.le
        linarith
      have htail : (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ) ≤
          2 * Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
        have h1p : (1 - (connThresholdProb c n : ℝ)) ^ k ≤
            Real.exp (-((k : ℝ) * (connThresholdProb c n : ℝ))) := by
          calc (1 - (connThresholdProb c n : ℝ)) ^ k
            _ ≤ (Real.exp (-(connThresholdProb c n : ℝ))) ^ k :=
              pow_le_pow_left₀ (by linarith)
                (by linarith [Real.add_one_le_exp (-(connThresholdProb c n : ℝ))]) k
            _ = Real.exp (-((k : ℝ) * (connThresholdProb c n : ℝ))) := by
              rw [← Real.exp_nat_mul]; ring_nf
        have hkp : (3 / 4 : ℝ) * (Real.log (n : ℝ) + c) ≤
            (k : ℝ) * (connThresholdProb c n : ℝ) := by
          rw [hp_eq]
          have hpos' : 0 ≤ (Real.log (n : ℝ) + c) / (n : ℝ) := hp_eq ▸ hp_pos.le
          have := mul_le_mul_of_nonneg_right hk_ge hpos'
          calc (3 / 4 : ℝ) * (Real.log (n : ℝ) + c)
            _ = ((3 / 4 : ℝ) * (n : ℝ)) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := by
              field_simp [hn_pos.ne']
            _ ≤ (k : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := this
        have hexp_eq : Real.exp (-((3 / 4 : ℝ) * (Real.log (n : ℝ) + c))) =
            Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
          rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring
        have hexp_le : (1 - (connThresholdProb c n : ℝ)) ^ k ≤
            Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4) :=
          h1p.trans ((Real.exp_le_exp.mpr (neg_le_neg hkp)).trans_eq hexp_eq)
        have h1p_nn : 0 ≤ (1 - (connThresholdProb c n : ℝ)) ^ k := pow_nonneg (by linarith) k
        calc (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ)
          _ ≤ (2 * (n : ℝ)) *
              (Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4)) / (n : ℝ) := by
            gcongr
          _ = 2 * Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
            field_simp [hn_pos.ne']
      have ht_eq : (tval n k : ℝ) = (α n : ℝ) / (n : ℝ) -
          (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ) := by
        simp only [tval, NNReal.coe_div, coe_lukaRate, NNReal.coe_natCast]
        ring
      rw [ht_eq]
      have htri : |(α n : ℝ) / (n : ℝ) -
          (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ) - 1| ≤
          |(α n : ℝ) / (n : ℝ) - 1| +
            (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ) := by
        have hnn : 0 ≤ (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ) :=
          div_nonneg (mul_nonneg (α n).coe_nonneg (pow_nonneg (by linarith) k)) hn_pos.le
        calc |(α n : ℝ) / (n : ℝ) -
              (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ) - 1|
          _ = |((α n : ℝ) / (n : ℝ) - 1) -
              (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ)| := by ring_nf
          _ ≤ |(α n : ℝ) / (n : ℝ) - 1| +
              |(α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ)| := abs_sub _ _
          _ = |(α n : ℝ) / (n : ℝ) - 1| +
              (α n : ℝ) * (1 - (connThresholdProb c n : ℝ)) ^ k / (n : ℝ) := by
            rw [abs_of_nonneg hnn]
      linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hdev] with n hn
    symm
    have hempty : {ω | ∃ t ≤ T, r ≤ |(τn n ω t : ℝ) - (t : ℝ)|} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_le]
      intro t _
      dsimp only [τn]
      split_ifs with h
      · rcases h with ⟨rfl, hbad⟩
        have hmem := (Classical.choose_spec hbad).1
        simpa using hn _ hmem
      · simpa using hr
    rw [hempty, measure_empty]
  have hmod := SkorokhodSpace.tendstoInMeasure_sup_abs_compTimeChange_sub
    (tendstoInDistribution_stdPoissonScaledCadlag tendsto_natCast_atTop_atTop) hτ (1 : ℝ≥0) hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmod (fun _ ↦ bot_le) ?_
  intro n
  refine measure_mono fun ω hω ↦ ⟨1, le_rfl, ?_⟩
  have hcond : (1 : ℝ≥0) = 1 ∧ bad n ω := ⟨rfl, hω⟩
  have hτ1 : τn n ω 1 = tval n (Classical.choose hω) := by
    dsimp only [τn]; split_ifs; rfl
  rw [hτ1]
  exact (Classical.choose_spec hω).2

/-! ### 3. Main Hitting-Time CLT (`eq:tau-1n`) -/

/-- **General CLT for the first hitting time `hitNegOne` (`eq:tau-1n`)**: for any `c : ℝ` and any
Poisson intensity sequence `α` with `|(α n : ℝ) - n| ≤ 2 n^(7/12)` eventually,
`((hitNegOne g : ℝ) - α n) / √n` converges in distribution to `B_1 = gluedWienerPath · 1`. -/
theorem tendstoInDistribution_hitNegOne_general (c : ℝ) {α : ℕ → ℝ≥0}
    (hα : ∀ᶠ n : ℕ in atTop, |(α n : ℝ) - (n : ℝ)| ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12)) :
    TendstoInDistribution (fun n g ↦ ((hitNegOne g : ℝ) - (α n : ℝ)) / √(n : ℝ)) atTop
      (fun ω ↦ gluedWienerPath ω 1)
      (fun n ↦ poissonErdosRenyi (α n) (connThresholdProb c n)) stdWienerInfinitePi := by
  let p (n : ℕ) : unitInterval := connThresholdProb c n
  let W (n : ℕ) (ω : ℕ → ℝ) (k : ℕ) : ℤ :=
    (stdPoissonProcess (lukaRate (α n) (p n) k) ω : ℤ) - (k : ℤ)
  let τ (n : ℕ) (ω : ℕ → ℝ) : ℕ := firstHitBelow (W n ω) 0 (-1)
  let X (n : ℕ) (ω : ℕ → ℝ) : ℝ := ((τ n ω : ℝ) - (α n : ℝ)) / √(n : ℝ)
  let Y (n : ℕ) (ω : ℕ → ℝ) : ℝ := stdPoissonScaledCadlag (n : ℝ) ω 1
  have hW_meas (n : ℕ) : Measurable (W n) :=
    measurable_pi_iff.mpr fun k ↦
      (measurable_of_countable (fun m : ℕ ↦ (m : ℤ) - (k : ℤ))).comp
        (measurable_stdPoissonProcess (lukaRate (α n) (p n) k))
  have hX_meas (n : ℕ) : Measurable (X n) :=
    (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_firstHitBelow_zero_neg_one.comp (hW_meas n))).sub measurable_const).div_const _
  have hY_dist : TendstoInDistribution Y atTop (fun ω ↦ gluedWienerPath ω 1)
      (fun _ ↦ stdExpSpace) stdWienerInfinitePi :=
    tendstoInDistribution_stdPoissonScaledCadlag_eval_one
  have hXY_sub : TendstoInMeasure stdExpSpace (X - Y) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_atTop_zero]
    intro δ hδ
    let δ' : ℝ≥0∞ := min δ 1
    have hδ' : 0 < δ' := lt_min hδ zero_lt_one
    let ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    obtain ⟨M₀, hM₀_one, hS_tight⟩ :=
      exists_tight_bound_of_tendstoInDistribution
        tendstoInDistribution_stdPoissonScaledCadlag_supNormAt_two (ENNReal.half_pos hδ'.ne')
    let M : ℝ := max M₀ (1 + ε')
    have hM_ge_M₀ : M₀ ≤ M := le_max_left _ _
    have hM_ge_eps : 1 + ε' ≤ M := le_max_right _ _
    have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) hM_ge_eps
    let A : ℝ := 4 * M
    have hA_pos : 0 < A := by positivity
    have hsmall := (tendsto_small_k_poisson_bad c hα).eventually
      (Iio_mem_nhds (ENNReal.half_pos (ENNReal.half_pos hδ'.ne').ne'))
    have hosc := (tendsto_window_poisson_osc c hα A (show 0 < ε' / 4 by positivity)).eventually
      (Iio_mem_nhds (ENNReal.half_pos (ENNReal.half_pos hδ'.ne').ne'))
    have hα_frac : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (n : ℝ) ^ (-(5 : ℝ) / 12)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 5 / 12 by norm_num)).comp
        tendsto_natCast_atTop_atTop
      simpa [neg_div, mul_zero] using h.const_mul 2
    have htail_rt : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(3 / 4 : ℝ) * c) *
        (n : ℝ) ^ (-(1 : ℝ) / 4)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp
        tendsto_natCast_atTop_atTop
      simpa [neg_div, mul_zero] using h.const_mul (2 * Real.exp (-(3 / 4 : ℝ) * c))
    have hsqrt_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp tendsto_natCast_atTop_atTop
        |>.congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm
    have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hn_div_log : Tendsto (fun n : ℕ ↦ (n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
      have hinv : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [Real.rpow_one] using tendsto_log_div_rpow_nat one_pos
      have hpos_ev : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        exact div_pos (Real.log_pos (Nat.one_lt_cast.mpr (by omega)))
          (Nat.cast_pos.mpr (by omega))
      exact (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv hpos_ev)).congr fun n ↦
        by simp [inv_div]
    rw [← eventually_atTop]
    filter_upwards [eventually_ge_atTop 4, hα, eventually_connThresholdProb_bounds c,
      hS_tight, hsmall, hosc,
      hα_frac.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
      htail_rt.eventually (Iio_mem_nhds (lt_min (half_pos hA_pos) (show 0 < ε' / 4 by positivity))),
      hsqrt_top.eventually_ge_atTop (max (16 * A) (8 / ε')),
      hlog_top.eventually_ge_atTop (max (4 * |c|) 32),
      hn_div_log.eventually_ge_atTop 4]
      with n hn hαn ⟨hp_eq, hp_pos, hp_half⟩ hSn hsm hos hfrac htl hrt hlog hndlog
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hlog)
    have hα_band : |(α n : ℝ) - (n : ℝ)| ≤ (1 / 8 : ℝ) * (n : ℝ) := by
      have hpow : (n : ℝ) ^ ((7 : ℝ) / 12) = (n : ℝ) ^ (-(5 : ℝ) / 12) * (n : ℝ) := by
        rw [← Real.rpow_add_one hn_pos.ne']; congr 1; norm_num
      calc |(α n : ℝ) - (n : ℝ)| ≤ 2 * (n : ℝ) ^ ((7 : ℝ) / 12) := hαn
        _ = (2 * (n : ℝ) ^ (-(5 : ℝ) / 12)) * (n : ℝ) := by rw [hpow]; ring
        _ ≤ (1 / 8 : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hfrac.le hn_pos.le
    have hα_ge : (7 / 8 : ℝ) * (n : ℝ) ≤ (α n : ℝ) := by linarith only [(abs_le.mp hα_band).1]
    have hα_le : (α n : ℝ) ≤ (9 / 8 : ℝ) * (n : ℝ) := by linarith only [(abs_le.mp hα_band).2]
    have hA_rt_le : A * √(n : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) := by
      have h16 : 16 * A ≤ √(n : ℝ) := (le_max_left _ _).trans hrt
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      nlinarith only [h16, hsq, hrt_pos]
    have h1_le_rt : 1 ≤ √(n : ℝ) := by
      have h16 : 16 * A ≤ √(n : ℝ) := (le_max_left _ _).trans hrt
      linarith only [h16, hM_ge_eps, hε', show A = 4 * M from rfl]
    let k₁ : ℕ := ⌊(n : ℝ) / Real.log (n : ℝ)⌋₊
    let k₂ : ℕ := ⌊(α n : ℝ) - A * √(n : ℝ)⌋₊
    let k₃ : ℕ := ⌊(α n : ℝ) + A * √(n : ℝ)⌋₊
    have hk₁_ge : (1 / 2 : ℝ) * ((n : ℝ) / Real.log (n : ℝ)) ≤ (k₁ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((n : ℝ) / Real.log (n : ℝ))
      linarith only [hfl, hndlog]
    have hk₁_pos : 1 ≤ k₁ := Nat.le_floor (by linarith only [hndlog])
    have hk₂_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (k₂ : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((α n : ℝ) - A * √(n : ℝ))
      have h1 : (1 : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) := by
        have h16 : 16 * A ≤ √(n : ℝ) := (le_max_left _ _).trans hrt
        have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hA1 : 1 ≤ A := by linarith only [hM_ge_eps, hε', show A = 4 * M from rfl]
        nlinarith only [h16, hsq, hA1, hrt_pos]
      linarith only [hfl, hα_ge, hA_rt_le, h1]
    have hk₁_le_k₂ : k₁ ≤ k₂ := by
      rw [← Nat.cast_le (α := ℝ)]
      have hk₁_ub : (k₁ : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le (by positivity)
      have hdiv_le : (n : ℝ) / Real.log (n : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
        rw [div_le_iff₀ hlog_pos]
        have hlog32 : (32 : ℝ) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlog
        nlinarith only [hlog32, hn_pos]
      exact hk₁_ub.trans (hdiv_le.trans hk₂_ge)
    have htail_ge_k₂ : ∀ k ≥ k₂,
        (α n : ℝ) * (1 - (p n : ℝ)) ^ k ≤ min (A / 2) (ε' / 4) * √(n : ℝ) := by
      intro k hk
      have hk_real : (3 / 4 : ℝ) * (n : ℝ) ≤ (k : ℝ) := hk₂_ge.trans (Nat.cast_le.mpr hk)
      have h1p_nn : 0 ≤ (1 - (p n : ℝ)) ^ k := pow_nonneg (by linarith only [hp_half]) k
      have h1p : (1 - (p n : ℝ)) ^ k ≤ Real.exp (-((k : ℝ) * (p n : ℝ))) := by
        calc (1 - (p n : ℝ)) ^ k
          _ ≤ (Real.exp (-(p n : ℝ))) ^ k :=
            pow_le_pow_left₀ (by linarith only [hp_half])
              (by linarith only [Real.add_one_le_exp (-(p n : ℝ))]) k
          _ = Real.exp (-((k : ℝ) * (p n : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
      have hkp : (3 / 4 : ℝ) * (Real.log (n : ℝ) + c) ≤ (k : ℝ) * (p n : ℝ) := by
        have hpos' : 0 ≤ (Real.log (n : ℝ) + c) / (n : ℝ) := hp_eq ▸ hp_pos.le
        have := mul_le_mul_of_nonneg_right hk_real hpos'
        calc (3 / 4 : ℝ) * (Real.log (n : ℝ) + c)
          _ = ((3 / 4 : ℝ) * (n : ℝ)) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := by
            field_simp [hn_pos.ne']
          _ ≤ (k : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := this
          _ = (k : ℝ) * (p n : ℝ) := by rw [← hp_eq]
      have hexp_eq : Real.exp (-((3 / 4 : ℝ) * (Real.log (n : ℝ) + c))) =
          Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring
      have hpow_rt : (n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 4) =
          (n : ℝ) ^ (-(1 : ℝ) / 4) * √(n : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn_pos.le (by norm_num),
          ← Real.rpow_add hn_pos]; congr 1; norm_num
      have hα_le_2n : (α n : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hα_le, hn_pos]
      have hexp_le : (1 - (p n : ℝ)) ^ k ≤
          Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4) :=
        h1p.trans ((Real.exp_le_exp.mpr (neg_le_neg hkp)).trans_eq hexp_eq)
      calc (α n : ℝ) * (1 - (p n : ℝ)) ^ k
        _ ≤ (2 * (n : ℝ)) * (Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(3 : ℝ) / 4)) := by
          gcongr
        _ = 2 * Real.exp (-(3 / 4 : ℝ) * c) * ((n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 4)) := by ring
        _ = (2 * Real.exp (-(3 / 4 : ℝ) * c) * (n : ℝ) ^ (-(1 : ℝ) / 4)) * √(n : ℝ) := by
          rw [hpow_rt]; ring
        _ ≤ min (A / 2) (ε' / 4) * √(n : ℝ) :=
          mul_le_mul_of_nonneg_right htl.le hrt_pos.le
    have hdrift_mid : ∀ k ∈ Finset.Icc k₁ k₂,
        (A / 2) * √(n : ℝ) ≤ (lukaRate (α n) (p n) k : ℝ) - (k : ℝ) := by
      let f (k : ℕ) : ℝ := (lukaRate (α n) (p n) k : ℝ) - (k : ℝ)
      have hanti : ∀ i j, i ≤ j → f (j + 1) - f j ≤ f (i + 1) - f i := by
        intro i j hij
        have hstep (m : ℕ) : f (m + 1) - f m =
            (α n : ℝ) * (p n : ℝ) * (1 - (p n : ℝ)) ^ m - 1 := by
          dsimp only [f]
          have hsub := congrArg NNReal.toReal (lukaRate_succ_sub (α n) (p n) m)
          rw [NNReal.coe_sub (monotone_lukaRate (α n) (p n) (Nat.le_succ m)),
            NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow,
            unitInterval.coe_toNNReal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at hsub
          push_cast; linarith only [hsub]
        rw [hstep j, hstep i]
        have hpow : (1 - (p n : ℝ)) ^ j ≤ (1 - (p n : ℝ)) ^ i :=
          pow_le_pow_of_le_one (by linarith only [hp_half]) (by linarith only [hp_pos]) hij
        have hαp : 0 ≤ (α n : ℝ) * (p n : ℝ) := mul_nonneg (α n).coe_nonneg hp_pos.le
        nlinarith only [hpow, hαp]
      have hfk₁ : (A / 2) * √(n : ℝ) ≤ f k₁ := by
        have hk₁_ub : (k₁ : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := Nat.floor_le (by positivity)
        have hc_le : |c| ≤ (1 / 4 : ℝ) * Real.log (n : ℝ) := by
          linarith only [(le_max_left (4 * |c|) 32).trans hlog]
        have hlog_c_ge : (3 / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) + c := by
          linarith only [(abs_le.mp hc_le).1]
        have hlog_c_le : Real.log (n : ℝ) + c ≤ 2 * Real.log (n : ℝ) := by
          linarith only [(abs_le.mp hc_le).2, hlog_pos]
        have hkp_le : (k₁ : ℝ) * (p n : ℝ) ≤ 2 := by
          have hpos' : 0 ≤ (Real.log (n : ℝ) + c) / (n : ℝ) := hp_eq ▸ hp_pos.le
          rw [show (p n : ℝ) = (Real.log (n : ℝ) + c) / (n : ℝ) from hp_eq]
          calc (k₁ : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ))
            _ ≤ ((n : ℝ) / Real.log (n : ℝ)) * ((2 * Real.log (n : ℝ)) / (n : ℝ)) := by gcongr
            _ = 2 := by field_simp [hn_pos.ne', hlog_pos.ne']
        have h1p := one_sub_pow_ge_div_one_add hp_pos.le (hp_half.trans (by norm_num)) k₁
        have hdiv : ((k₁ : ℝ) * (p n : ℝ)) / 3 ≤
            ((k₁ : ℝ) * (p n : ℝ)) / (1 + (k₁ : ℝ) * (p n : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k₁) hp_pos.le) (by positivity)
            (by linarith only [hkp_le])
        have hkp_ge : (3 / 4 : ℝ) * (k₁ : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤
            (k₁ : ℝ) * (p n : ℝ) := by
          rw [show (p n : ℝ) = (Real.log (n : ℝ) + c) / (n : ℝ) from hp_eq]
          have hmul := mul_le_mul_of_nonneg_left hlog_c_ge (Nat.cast_nonneg k₁)
          calc (3 / 4 : ℝ) * (k₁ : ℝ) * Real.log (n : ℝ) / (n : ℝ)
            _ = (k₁ : ℝ) * ((3 / 4 : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by ring
            _ ≤ (k₁ : ℝ) * (Real.log (n : ℝ) + c) / (n : ℝ) :=
              div_le_div_of_nonneg_right hmul hn_pos.le
            _ = (k₁ : ℝ) * ((Real.log (n : ℝ) + c) / (n : ℝ)) := by ring
        have hrate : (3 / 16 : ℝ) * (k₁ : ℝ) * Real.log (n : ℝ) ≤
            (lukaRate (α n) (p n) k₁ : ℝ) := by
          rw [coe_lukaRate]
          have hα_ge' : (3 / 4 : ℝ) * (n : ℝ) ≤ (α n : ℝ) := by linarith only [hα_ge, hn_pos]
          calc (3 / 16 : ℝ) * (k₁ : ℝ) * Real.log (n : ℝ)
            _ = ((3 / 4 : ℝ) * (n : ℝ)) *
                (((3 / 4 : ℝ) * (k₁ : ℝ) * Real.log (n : ℝ) / (n : ℝ)) / 3) := by
              field_simp [hn_pos.ne']; ring
            _ ≤ (α n : ℝ) * (((k₁ : ℝ) * (p n : ℝ)) / 3) := by gcongr
            _ ≤ (α n : ℝ) * (1 - (1 - (p n : ℝ)) ^ k₁) :=
              mul_le_mul_of_nonneg_left (hdiv.trans h1p) (α n).coe_nonneg
        have hlog32 : (32 : ℝ) ≤ Real.log (n : ℝ) := (le_max_right _ _).trans hlog
        have hklog : (1 / 2 : ℝ) * (n : ℝ) ≤ (k₁ : ℝ) * Real.log (n : ℝ) := by
          have := mul_le_mul_of_nonneg_right hk₁_ge hlog_pos.le
          rwa [mul_assoc, div_mul_cancel₀ _ hlog_pos.ne'] at this
        have hk1_le : (k₁ : ℝ) ≤ (1 / 32 : ℝ) * ((k₁ : ℝ) * Real.log (n : ℝ)) := by
          calc (k₁ : ℝ) = (k₁ : ℝ) * ((1 / 32 : ℝ) * 32) := by ring
            _ ≤ (k₁ : ℝ) * ((1 / 32 : ℝ) * Real.log (n : ℝ)) := by gcongr
            _ = (1 / 32 : ℝ) * ((k₁ : ℝ) * Real.log (n : ℝ)) := by ring
        have hfk₁_ge : (1 / 16 : ℝ) * (n : ℝ) ≤ f k₁ := by
          dsimp only [f]; linarith only [hrate, hklog, hk1_le]
        linarith only [hfk₁_ge, hA_rt_le]
      have hfk₂ : (A / 2) * √(n : ℝ) ≤ f k₂ := by
        dsimp only [f]
        rw [coe_lukaRate]
        have hk₂_ub : (k₂ : ℝ) ≤ (α n : ℝ) - A * √(n : ℝ) :=
          Nat.floor_le (by linarith only [hα_ge, hA_rt_le, hn_pos])
        have htail2 := (htail_ge_k₂ k₂ le_rfl).trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hrt_pos.le)
        linarith only [hk₂_ub, htail2]
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨h1, h2⟩
      exact (le_min hfk₁ hfk₂).trans (discrete_concave_min_le hanti h1 h2)
    have hsub : {ω | ε ≤ ‖(X - Y) n ω - 0‖} ⊆
        {ω | M₀ ≤ |SkorokhodSpace.supNormAt 2 (stdPoissonScaledCadlag (n : ℝ) ω)|} ∪
        ({ω | ∃ k ∈ Finset.Icc 1 k₁, W n ω k < 0} ∪
          {ω | ∃ k ∈ Finset.Icc k₂ k₃,
            ε' / 4 ≤ |stdPoissonScaledCadlag (n : ℝ) ω (lukaRate (α n) (p n) k / (n : ℝ≥0)) -
              Y n ω|}) := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and] at hnot
      rcases hnot with ⟨hS_lt, hE1, hE3⟩
      have hS_lt_M : SkorokhodSpace.supNormAt 2 (stdPoissonScaledCadlag (n : ℝ) ω) < M := by
        rw [abs_of_nonneg (SkorokhodSpace.supNormAt_nonneg 2 _)] at hS_lt
        exact hS_lt.trans_le hM_ge_M₀
      have hY_abs : |Y n ω| < M := by
        have hle : |Y n ω| ≤ SkorokhodSpace.supNormAt 2 (stdPoissonScaledCadlag (n : ℝ) ω) := by
          dsimp only [Y]; rw [← Real.norm_eq_abs]
          exact SkorokhodSpace.norm_le_supNormAt (show (1 : ℝ≥0) ≤ 2 by norm_num)
            (stdPoissonScaledCadlag (n : ℝ) ω)
        exact hle.trans_lt hS_lt_M
      have hW_step : ∀ i, -1 ≤ W n ω (i + 1) - W n ω i := fun i ↦ by
        dsimp only [W]
        have hmono : stdPoissonProcess (lukaRate (α n) (p n) i) ω ≤
            stdPoissonProcess (lukaRate (α n) (p n) (i + 1)) ω :=
          monotone_stdPoissonProcess ω (monotone_lukaRate (α n) (p n) (Nat.le_succ i))
        omega
      have hW_hits : ∃ i ≥ 0, W n ω i = -1 := by
        let b : ℕ := stdPoissonProcess (α n) ω + 1
        have hb : W n ω b ≤ -1 := by
          dsimp only [W]
          have hle_α : lukaRate (α n) (p n) b ≤ α n := by
            rw [← NNReal.coe_le_coe, coe_lukaRate]
            have h1p : 0 ≤ (1 - (p n : ℝ)) ^ b := pow_nonneg (by linarith only [hp_half]) b
            nlinarith only [h1p, (α n).coe_nonneg]
          have hmono : stdPoissonProcess (lukaRate (α n) (p n) b) ω ≤
              stdPoissonProcess (α n) ω := monotone_stdPoissonProcess ω hle_α
          omega
        obtain ⟨i, hi0, _, hi⟩ := exists_eq_of_neg_one_le_step' hW_step (Nat.zero_le b)
          (by simp [W]) hb
        exact ⟨i, hi0, hi⟩
      have hW_eq_scaled (k : ℕ) : (W n ω k : ℝ) =
          stdPoissonScaledCadlag (n : ℝ) ω (lukaRate (α n) (p n) k / (n : ℝ≥0)) * √(n : ℝ) +
            ((lukaRate (α n) (p n) k : ℝ) - (k : ℝ)) := by
        have hmul : (n : ℝ) * ((lukaRate (α n) (p n) k / (n : ℝ≥0) : ℝ≥0) : ℝ) =
            (lukaRate (α n) (p n) k : ℝ) := by
          rw [NNReal.coe_div, NNReal.coe_natCast, mul_div_cancel₀ _ hn_pos.ne']
        simp only [W, stdPoissonScaledCadlag_apply, hmul, Real.toNNReal_coe, Int.cast_sub,
          Int.cast_natCast]
        field_simp [hrt_pos.ne']
        ring
      let b₁ : ℕ := ⌊(α n : ℝ) + (Y n ω - ε') * √(n : ℝ)⌋₊
      let b₂ : ℕ := ⌊(α n : ℝ) + (Y n ω + ε') * √(n : ℝ)⌋₊
      have hY_lo : -A ≤ Y n ω - ε' := by
        linarith only [(abs_lt.mp hY_abs).1, hM_ge_eps, hM_pos, show A = 4 * M from rfl]
      have hY_hi : Y n ω + ε' ≤ A := by
        linarith only [(abs_lt.mp hY_abs).2, hM_ge_eps, hM_pos, show A = 4 * M from rfl]
      have hk₂_le_b₁ : k₂ ≤ b₁ := Nat.floor_mono (by nlinarith only [hY_lo, hrt_pos])
      have hb₁_le_b₂ : b₁ ≤ b₂ := Nat.floor_mono (by nlinarith only [hε', hrt_pos])
      have hb₂_le_k₃ : b₂ ≤ k₃ := Nat.floor_mono (by nlinarith only [hY_hi, hrt_pos])
      have hW_nonneg_le_b₁ : ∀ k ≤ b₁, 0 ≤ W n ω k := by
        intro k hk
        by_cases hk0 : k = 0
        · subst hk0; simp [W]
        · by_cases h1 : k ≤ k₁
          · exact not_lt.mp (hE1 k (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, h1⟩))
          · by_cases h2 : k ≤ k₂
            · have hk_mid : k ∈ Finset.Icc k₁ k₂ := Finset.mem_Icc.mpr ⟨by omega, h2⟩
              have ht_le : lukaRate (α n) (p n) k / (n : ℝ≥0) ≤ 2 := by
                rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_ofNat,
                  div_le_iff₀ hn_pos, coe_lukaRate]
                have h1p : 0 ≤ (1 - (p n : ℝ)) ^ k := pow_nonneg (by linarith only [hp_half]) k
                nlinarith only [h1p, (α n).coe_nonneg, hα_le, hn_pos]
              have hfluct_le :
                  |stdPoissonScaledCadlag (n : ℝ) ω (lukaRate (α n) (p n) k / (n : ℝ≥0))| ≤
                    SkorokhodSpace.supNormAt 2 (stdPoissonScaledCadlag (n : ℝ) ω) := by
                rw [← Real.norm_eq_abs]
                exact SkorokhodSpace.norm_le_supNormAt ht_le (stdPoissonScaledCadlag (n : ℝ) ω)
              have hfluct := hfluct_le.trans_lt hS_lt_M
              have hpos : (0 : ℝ) < (W n ω k : ℝ) := by
                rw [hW_eq_scaled k]
                have hd := hdrift_mid k hk_mid
                have hfl := (abs_lt.mp hfluct).1
                nlinarith only [hd, hfl, hrt_pos, hM_pos, show A = 4 * M from rfl]
              exact_mod_cast hpos.le
            · have hk_win : k ∈ Finset.Icc k₂ k₃ :=
                Finset.mem_Icc.mpr ⟨by omega, hk.trans (hb₁_le_b₂.trans hb₂_le_k₃)⟩
              have hosc_k := (abs_lt.mp (hE3 k hk_win)).1
              have hk_ub : (k : ℝ) ≤ (α n : ℝ) + (Y n ω - ε') * √(n : ℝ) :=
                (Nat.cast_le.mpr hk).trans
                  (Nat.floor_le (by nlinarith only [hY_lo, hrt_pos, hα_ge, hA_rt_le, hn_pos]))
              have htail_k := (htail_ge_k₂ k (by omega)).trans
                (mul_le_mul_of_nonneg_right (min_le_right _ _) hrt_pos.le)
              have hpos : (0 : ℝ) < (W n ω k : ℝ) := by
                rw [hW_eq_scaled k, coe_lukaRate]
                nlinarith only [hosc_k, hk_ub, htail_k, hrt_pos, hε']
              exact_mod_cast hpos.le
      have hτ_gt_b₁ : b₁ < τ n ω := by
        by_contra! hle
        have hnn := hW_nonneg_le_b₁ (τ n ω) hle
        have hhit : W n ω (τ n ω) = -1 := firstHitBelow_eq hW_hits
        omega
      have hX_gt : Y n ω - ε' < X n ω := by
        have hfl := Nat.lt_floor_add_one ((α n : ℝ) + (Y n ω - ε') * √(n : ℝ))
        have hcast : (b₁ : ℝ) + 1 ≤ (τ n ω : ℝ) := by exact_mod_cast hτ_gt_b₁
        dsimp only [X]
        rw [lt_div_iff₀ hrt_pos]
        linarith only [hfl, hcast]
      have hWb₂_le : W n ω b₂ ≤ -1 := by
        have hb₂_win : b₂ ∈ Finset.Icc k₂ k₃ :=
          Finset.mem_Icc.mpr ⟨hk₂_le_b₁.trans hb₁_le_b₂, hb₂_le_k₃⟩
        have hosc_b₂ := (abs_lt.mp (hE3 b₂ hb₂_win)).2
        have hb₂_lb : (α n : ℝ) + (Y n ω + ε') * √(n : ℝ) - 1 < (b₂ : ℝ) :=
          sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
        have hrt_eps : 8 ≤ ε' * √(n : ℝ) := by
          have := (le_max_right (16 * A) (8 / ε')).trans hrt
          rw [mul_comm]; exact (div_le_iff₀ hε').mp this
        have hle_real : (W n ω b₂ : ℝ) ≤ -1 := by
          rw [hW_eq_scaled b₂, coe_lukaRate]
          have h1p : 0 ≤ (1 - (p n : ℝ)) ^ b₂ := pow_nonneg (by linarith only [hp_half]) b₂
          nlinarith only [hosc_b₂, hb₂_lb, hrt_eps, hrt_pos, h1p, (α n).coe_nonneg]
        exact_mod_cast hle_real
      have hτ_le_b₂ : τ n ω ≤ b₂ := by
        obtain ⟨i, hi0, hib, hi⟩ := exists_eq_of_neg_one_le_step' hW_step (Nat.zero_le b₂)
          (by simp [W]) hWb₂_le
        exact (firstHitBelow_le hi0 hi).trans hib
      have hX_le : X n ω ≤ Y n ω + ε' := by
        have hb₂_ub : (b₂ : ℝ) ≤ (α n : ℝ) + (Y n ω + ε') * √(n : ℝ) :=
          Nat.floor_le (by nlinarith only [hY_lo, hε', hrt_pos, hα_ge, hA_rt_le, hn_pos])
        have hcast : (τ n ω : ℝ) ≤ (b₂ : ℝ) := Nat.cast_le.mpr hτ_le_b₂
        dsimp only [X]
        rw [div_le_iff₀ hrt_pos]
        linarith only [hb₂_ub, hcast]
      have hdist : ‖(X - Y) n ω - 0‖ ≤ ε' := by
        simp only [Pi.sub_apply, sub_zero, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith only [hX_gt], by linarith only [hX_le]⟩
      have hge : ε ≤ ‖(X - Y) n ω - 0‖ := hω
      linarith only [hdist, hge, show ε' = ε / 2 from rfl, hε]
    calc stdExpSpace {ω | ε ≤ ‖(X - Y) n ω - 0‖}
      _ ≤ stdExpSpace
          ({ω | M₀ ≤ |SkorokhodSpace.supNormAt 2 (stdPoissonScaledCadlag (n : ℝ) ω)|} ∪
            ({ω | ∃ k ∈ Finset.Icc 1 k₁, W n ω k < 0} ∪
              {ω | ∃ k ∈ Finset.Icc k₂ k₃,
                ε' / 4 ≤ |stdPoissonScaledCadlag (n : ℝ) ω (lukaRate (α n) (p n) k / (n : ℝ≥0)) -
                  Y n ω|})) := measure_mono hsub
      _ ≤ stdExpSpace {ω | M₀ ≤ |SkorokhodSpace.supNormAt 2 (stdPoissonScaledCadlag (n : ℝ) ω)|} +
          (stdExpSpace {ω | ∃ k ∈ Finset.Icc 1 k₁, W n ω k < 0} +
            stdExpSpace {ω | ∃ k ∈ Finset.Icc k₂ k₃,
              ε' / 4 ≤ |stdPoissonScaledCadlag (n : ℝ) ω (lukaRate (α n) (p n) k / (n : ℝ≥0)) -
                Y n ω|}) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ δ' / 2 + (δ' / 2 / 2 + δ' / 2 / 2) :=
        add_le_add hSn.le (add_le_add hsm.le hos.le)
      _ = δ' := by rw [ENNReal.add_halves, ENNReal.add_halves]
      _ ≤ δ := min_le_left δ 1
  have hX_dist : TendstoInDistribution X atTop (fun ω ↦ gluedWienerPath ω 1)
      (fun _ ↦ stdExpSpace) stdWienerInfinitePi :=
    tendstoInDistribution_of_tendstoInMeasure_sub X (fun ω ↦ gluedWienerPath ω 1) hY_dist hXY_sub
      fun n ↦ (hX_meas n).aemeasurable
  have hident (n : ℕ) :
      IdentDistrib (fun g ↦ ((hitNegOne g : ℝ) - (α n : ℝ)) / √(n : ℝ)) (X n)
        (poissonErdosRenyi (α n) (p n)) stdExpSpace := by
    have hwalk := identDistrib_lukasiewiczWalk_of_poissonProcess
      measurable_stdPoissonProcess hasIndepIncrements_stdPoissonProcess
      (fun _ _ hst ↦ hasLaw_sub_stdPoissonProcess hst)
      (funext stdPoissonProcess_zero) monotone_stdPoissonProcess (α n) (p n)
    let ψ : (ℕ → ℤ) → ℝ := fun S ↦ ((firstHitBelow S 0 (-1) : ℝ) - (α n : ℝ)) / √(n : ℝ)
    have hψ : Measurable ψ :=
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        measurable_firstHitBelow_zero_neg_one).sub measurable_const).div_const _
    exact hwalk.comp hψ
  refine ⟨fun n ↦ (hident n).aemeasurable_fst, hX_dist.aemeasurable_limit, ?_⟩
  refine hX_dist.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  simpa using (hident n).map_eq.symm

/-- **Equation `eq:tau-1n`** (line 293 of `PoissonER.tex`): under `G_{Poi}(n, (log n + c) / n)`,
`((hitNegOne g : ℝ) - n) / √n` converges in distribution to `B_1 = gluedWienerPath · 1`. -/
theorem eq_tau_neg_one_clt (c : ℝ) :
    TendstoInDistribution (fun (n : ℕ) g ↦ ((hitNegOne g : ℝ) - (n : ℝ)) / √(n : ℝ)) atTop
      (fun ω ↦ gluedWienerPath ω 1)
      (fun (n : ℕ) ↦ poissonErdosRenyi (n : ℝ≥0) (connThresholdProb c n)) stdWienerInfinitePi := by
  have h := tendstoInDistribution_hitNegOne_general c (α := fun n : ℕ ↦ (n : ℝ≥0))
    (.of_forall fun n ↦ by simp only [NNReal.coe_natCast, sub_self, abs_zero]; positivity)
  simpa only [NNReal.coe_natCast] using h

end Papers.arxiv_2211_01828
