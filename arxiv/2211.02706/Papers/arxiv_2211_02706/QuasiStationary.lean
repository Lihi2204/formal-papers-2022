module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Champagnat, Denis Villemonais,
   "Quasi-limiting estimates for periodic absorbed Markov chains", arXiv:2211.02706,
   https://arxiv.org/abs/2211.02706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import Papers.arxiv_2211_02706.Defs

/-!
# Quasi-Stationary Distributions for Periodic Absorbed Markov Chains

This module formalizes the general quasi-stationary distribution (QSD) properties from Section 1
(lines 198–206) and the periodic QSD correspondence theorems from Section 2 (Propositions 2.1 and
2.2, lines 261–339) of Nicolas Champagnat and Denis Villemonais, *Quasi-limiting estimates for
periodic absorbed Markov chains* (`arXiv:2211.02706`):

1. **Multi-step periodic support and measure partition decomposition**:
   Under `IsPeriodicSubMarkov P t A`, any measure `μ : Measure E` decomposes across the cyclic
   partition as `μ = ∑ i : Fin t, μ.restrict (A i)`. Multi-step transitions `(P ^ k) x` starting
   from `x ∈ A i` are concentrated on `A (cyclicIndex hP (i.1 + k))`, and for every `i : Fin t`,
   `(measureAct P i.1 μ).restrict (A i) = measureAct P i.1 (μ.restrict (A ⟨0, hP.period_pos⟩))`.
2. **One-step and trajectory characterizations of QSDs (`isQSD_iff_one_step`,
   `isQSDOnA0_iff_one_step`, `IsQSD.cond_measureAct_real`, `IsQSD.probMeasure_lt_tauPartial`)**:
   A probability measure `ν` is a QSD with rate `θ > 0` iff `measureAct P 1 ν = ofReal θ • ν`,
   in which case `(measureAct P n ν).real B / (measureAct P n ν).real Set.univ = ν.real B` and
   `probMeasure P hP ν {ω | (n : ℕ∞) < tauPartial ω} = ENNReal.ofReal (θ ^ n)`.
3. **Proposition 2.1 (`prop_one_to_one_QSD_forward`, `prop_one_to_one_QSD_converse`)**:
   One-to-one correspondence between QSDs `ν_QS` for `P` (with rate `θ`) and QSDs `ν` for
   `Q_k = P_{k t}` on `A_0` (with rate `θ ^ t`), via normalized restriction `qsdRestrictA0` and
   periodic reconstruction `periodicQSD` (`\eqref{eq:QSD-periodic}`).
4. **Proposition 2.2 (`isQSD_pushedQSD`, `isQSD_convexCombQSD`, `prop_non_uniqueness_QSD`)**:
   For any QSD `ν` of `(Q_k)_{k ∈ ℕ}` on `A_0`, all convex combinations `convexCombQSD P t ν w` of
   the normalized pushforwards `pushedQSD P ν i` (`\eqref{eq:QSDs}`) are QSDs for `P ^ t` with rate
   `θ`, and `periodicQSD P t ν θ` is the unique one among them that is a QSD for `P`.
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

/-! ### Part 1: Multi-Step Periodic Support and Measure Partition Helpers -/

private theorem measure_finset_sum_apply {ι : Type*} (s : Finset ι) (μ : ι → Measure E)
    (B : Set E) : (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- The left-action `measureAct P n` distributes over finite sums of measures. -/
theorem measureAct_sum_measure {ι : Type*} (P : Kernel E E) (n : ℕ) (s : Finset ι)
    (μ : ι → Measure E) : measureAct P n (∑ i ∈ s, μ i) = ∑ i ∈ s, measureAct P n (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measureAct_def]
  | @insert a s ha ih => rw [Finset.sum_insert ha, measureAct_add_measure, ih, Finset.sum_insert ha]

/-- For a sub-Markov kernel `P`, `measureAct P n μ Set.univ ≤ μ Set.univ`. -/
theorem IsSubMarkovKernel.measureAct_univ_le {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (n : ℕ) (μ : Measure E) : (measureAct P n μ) Set.univ ≤ μ Set.univ := by
  rw [measureAct_apply P n μ MeasurableSet.univ]
  exact (lintegral_mono fun x ↦ (isSubMarkovKernel_iff _).mp (hP.pow n) x).trans (by simp)

/-- For a sub-Markov kernel `P` and a finite measure `μ`, `measureAct P n μ` is a finite measure. -/
theorem IsSubMarkovKernel.isFiniteMeasure_measureAct {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (n : ℕ) (μ : Measure E) [IsFiniteMeasure μ] : IsFiniteMeasure (measureAct P n μ) :=
  ⟨(hP.measureAct_univ_le n μ).trans_lt (measure_lt_top μ Set.univ)⟩

/-- Partition decomposition of any measure `μ : Measure E` across the cyclic classes `A i`. -/
theorem IsPeriodicSubMarkov.sum_restrict_eq {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (μ : Measure E) : (∑ i : Fin t, μ.restrict (A i)) = μ := by
  calc
    (∑ i : Fin t, μ.restrict (A i)) = Measure.sum (fun i : Fin t ↦ μ.restrict (A i)) :=
      (Measure.sum_fintype _).symm
    _ = μ.restrict (⋃ i : Fin t, A i) :=
      (Measure.restrict_iUnion hP.pairwise_disjoint hP.measurableSet_part).symm
    _ = μ := by rw [hP.iUnion_eq_univ, Measure.restrict_univ]

/-- Evaluation of any measure `μ : Measure E` decomposed across the cyclic partition `A`. -/
theorem IsPeriodicSubMarkov.measure_apply_eq_sum {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (μ : Measure E) (s : Set E) :
    μ s = ∑ i : Fin t, μ (s ∩ A i) := by
  conv_lhs => rw [← hP.sum_restrict_eq μ]
  rw [measure_finset_sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Measure.restrict_apply' (hP.measurableSet_part i)

private theorem apply_compl_cyclicIndex_succ_aux {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (i : Fin t) {x : E} (hx : x ∈ A i) :
    P x (A (cyclicIndex hP (i.1 + 1)))ᶜ = 0 := by
  let j := cyclicIndex hP (i.1 + 1)
  have : IsFiniteMeasure (P x) := hP.subMarkov.isFiniteMeasure_apply x
  have hj : P x (A j) = P x Set.univ := by
    simpa [j, val_cyclicIndex] using hP.step_periodic i j x hx
  rw [measure_compl (hP.measurableSet_part j) (measure_ne_top (P x) (A j)), hj, tsub_self]

private theorem pow_apply_compl_cyclicIndex_aux {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i : Fin t) {x : E} (hx : x ∈ A i) :
    ((P ^ k) x) (A (cyclicIndex hP (i.1 + k)))ᶜ = 0 := by
  induction k with
  | zero =>
    have h0 : cyclicIndex hP (i.1 + 0) = i := by rw [Nat.add_zero, cyclicIndex_coe]
    rw [h0, pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' x (hP.measurableSet_part i).compl]
    simp [hx]
  | succ k ih =>
    let j := cyclicIndex hP (i.1 + k)
    let j' := cyclicIndex hP (i.1 + (k + 1))
    have hpow : (P ^ (k + 1) : Kernel E E) = P ∘ₖ (P ^ k) := by
      rw [Nat.add_comm k 1, pow_add, pow_one]; rfl
    have hjj' : cyclicIndex hP (j.1 + 1) = j' := by
      ext
      simp [j, j', val_cyclicIndex, Nat.add_assoc]
    rw [hpow, Kernel.comp_apply' _ _ _ (hP.measurableSet_part j').compl]
    have hae : (fun y : E ↦ P y (A j')ᶜ) =ᵐ[(P ^ k) x] 0 := by
      change ∀ᵐ y ∂((P ^ k) x), P y (A j')ᶜ = 0
      rw [ae_iff]
      have hsub : {y : E | ¬P y (A j')ᶜ = 0} ⊆ (A j)ᶜ := fun y hy hyA ↦
        hy (hjj' ▸ apply_compl_cyclicIndex_succ_aux hP j hyA)
      exact measure_mono_null hsub ih
    exact (lintegral_eq_zero_iff'
      (P.measurable_coe (hP.measurableSet_part j').compl).aemeasurable).mpr hae

/-- Multi-step periodic transition law: for `x ∈ A i`, `((P ^ k) x) (A j)` equals
`((P ^ k) x) Set.univ` when `j.1 = (i.1 + k) % t` and `0` otherwise. -/
theorem IsPeriodicSubMarkov.pow_apply_part {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i j : Fin t) {x : E} (hx : x ∈ A i) :
    ((P ^ k) x) (A j) = if j.1 = (i.1 + k) % t then ((P ^ k) x) Set.univ else 0 := by
  let m := cyclicIndex hP (i.1 + k)
  have hcompl : ((P ^ k) x) (A m)ᶜ = 0 := pow_apply_compl_cyclicIndex_aux hP k i hx
  split_ifs with hjm
  · rw [show j = m from Fin.ext hjm,
      ← measure_add_measure_compl (μ := (P ^ k) x) (hP.measurableSet_part m), hcompl, add_zero]
  · exact measure_mono_null
      (hP.pairwise_disjoint (fun h ↦ hjm (congrArg Fin.val h))).subset_compl_right hcompl

private theorem measureAct_compl_cyclicIndex_aux {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i : Fin t) {μ : Measure E}
    (hμ : μ (A i)ᶜ = 0) : (measureAct P k μ) (A (cyclicIndex hP (i.1 + k)))ᶜ = 0 := by
  let m := cyclicIndex hP (i.1 + k)
  rw [measureAct_apply P k μ (hP.measurableSet_part m).compl]
  have hae : (fun x : E ↦ (P ^ k) x (A m)ᶜ) =ᵐ[μ] 0 := by
    change ∀ᵐ x ∂μ, (P ^ k) x (A m)ᶜ = 0
    rw [ae_iff]
    have hsub : {x : E | ¬(P ^ k) x (A m)ᶜ = 0} ⊆ (A i)ᶜ :=
      fun x hx hxA ↦ hx (pow_apply_compl_cyclicIndex_aux hP k i hxA)
    exact measure_mono_null hsub hμ
  exact (lintegral_eq_zero_iff'
    ((P ^ k).measurable_coe (hP.measurableSet_part m).compl).aemeasurable).mpr hae

/-- If `μ` is concentrated on `A i`, then `measureAct P k μ` assigns mass `0` to `A j` whenever
`j.1 ≠ (i.1 + k) % t`. -/
theorem IsPeriodicSubMarkov.measureAct_apply_part_eq_zero_of_ne {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i j : Fin t) {μ : Measure E}
    (hμ : μ (A i)ᶜ = 0) (hj : j.1 ≠ (i.1 + k) % t) : (measureAct P k μ) (A j) = 0 := by
  let m := cyclicIndex hP (i.1 + k)
  exact measure_mono_null
    (hP.pairwise_disjoint (fun h ↦ hj (congrArg Fin.val h))).subset_compl_right
    (measureAct_compl_cyclicIndex_aux hP k i hμ)

/-- If `μ` is concentrated on `A i`, then `measureAct P k μ` equals its restriction to
`A (cyclicIndex hP (i.1 + k))`. -/
theorem IsPeriodicSubMarkov.measureAct_restrict_cyclicIndex {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (k : ℕ) (i : Fin t) {μ : Measure E}
    (hμ : μ (A i)ᶜ = 0) :
    (measureAct P k μ).restrict (A (cyclicIndex hP (i.1 + k))) = measureAct P k μ := by
  let m := cyclicIndex hP (i.1 + k)
  have hcompl : (measureAct P k μ) (A m)ᶜ = 0 := measureAct_compl_cyclicIndex_aux hP k i hμ
  ext s hs
  rw [Measure.restrict_apply hs]
  have hdiff : (measureAct P k μ) (s \ A m) = 0 := measure_mono_null (fun _ hx ↦ hx.2) hcompl
  rw [← measure_inter_add_sdiff s (hP.measurableSet_part m), hdiff, add_zero]

private theorem measureAct_restrict_cyclicIndex_eq_restrict_A0 {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (μ : Measure E) (k : ℕ) :
    (measureAct P k μ).restrict (A (cyclicIndex hP k)) =
      measureAct P k (μ.restrict (A ⟨0, hP.period_pos⟩)) := by
  let i0 : Fin t := ⟨0, hP.period_pos⟩
  let ik : Fin t := cyclicIndex hP k
  have hdecomp : measureAct P k μ = ∑ r : Fin t, measureAct P k (μ.restrict (A r)) := by
    conv_lhs => rw [← hP.sum_restrict_eq μ]
    exact measureAct_sum_measure P k Finset.univ (fun r ↦ μ.restrict (A r))
  ext s hs
  rw [Measure.restrict_apply hs, hdecomp, measure_finset_sum_apply, Finset.sum_eq_single i0]
  · have hsupp0 : (μ.restrict (A i0)) (A i0)ᶜ = 0 := by
      rw [Measure.restrict_apply (hP.measurableSet_part i0).compl, Set.compl_inter_self,
        measure_empty]
    have hcyc : cyclicIndex hP (i0.1 + k) = ik := by change cyclicIndex hP (0 + k) = ik; simp [ik]
    have hrestr := hP.measureAct_restrict_cyclicIndex k i0 hsupp0
    rw [hcyc] at hrestr; rw [← Measure.restrict_apply hs, hrestr]
  · intro r _ hr0
    have hsuppr : (μ.restrict (A r)) (A r)ᶜ = 0 := by
      rw [Measure.restrict_apply (hP.measurableSet_part r).compl, Set.compl_inter_self,
        measure_empty]
    have hne : ik.1 ≠ (r.1 + k) % t := by
      change k % t ≠ (r.1 + k) % t
      intro hEq
      have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h)
      have := r.2; have := Nat.mod_lt k hP.period_pos
      have hmod : (r.1 + k) % t = (r.1 + k % t) % t := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt r.2]
      rw [hmod] at hEq
      by_cases hlt : r.1 + k % t < t
      · have h1 : (r.1 + k % t) % t = r.1 + k % t := Nat.mod_eq_of_lt hlt
        omega
      · have h1 : (r.1 + k % t) % t = r.1 + k % t - t := by
          rw [Nat.mod_eq_sub_mod (not_lt.mp hlt)]
          exact Nat.mod_eq_of_lt (by omega)
        omega
    exact measure_mono_null Set.inter_subset_right
      (hP.measureAct_apply_part_eq_zero_of_ne k r ik hsuppr hne)
  · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim

/-- For any measure `μ : Measure E` and `i : Fin t`, the restriction of `measureAct P i.1 μ` to
`A i` comes entirely from the `A_0`-component of `μ`:
`(measureAct P i.1 μ).restrict (A i) = measureAct P i.1 (μ.restrict (A ⟨0, hP.period_pos⟩))`. -/
theorem IsPeriodicSubMarkov.measureAct_restrict_eq_restrict_A0 {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (μ : Measure E) (i : Fin t) :
    (measureAct P i.1 μ).restrict (A i) =
      measureAct P i.1 (μ.restrict (A ⟨0, hP.period_pos⟩)) := by
  simpa [cyclicIndex_coe] using measureAct_restrict_cyclicIndex_eq_restrict_A0 hP μ i.1

/-! ### Part 2: Characterizations of `IsQSD` and `IsQSDOnA0` -/

/-- One-step characterization of a quasi-stationary distribution for `P`: `IsQSD P ν θ` holds if
and only if `ν` is a probability measure, `0 < θ`, and `measureAct P 1 ν = ENNReal.ofReal θ • ν`. -/
theorem isQSD_iff_one_step {P : Kernel E E} {ν : Measure E} {θ : ℝ} :
    IsQSD P ν θ ↔
      IsProbabilityMeasure ν ∧ 0 < θ ∧ measureAct P 1 ν = ENNReal.ofReal θ • ν := by
  refine ⟨fun h ↦ ⟨h.isProb, h.rate_pos, by simpa using h.measureAct_eq 1⟩, ?_⟩
  rintro ⟨hprob, hθ, h1⟩
  refine ⟨hprob, hθ, fun n ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← measureAct_add P n 1 ν, ih, measureAct_smul, h1, smul_smul,
      ← ENNReal.ofReal_mul (pow_nonneg hθ.le n), pow_succ]

/-- For a sub-Markov kernel `P`, the absorption rate `θ` of any QSD `ν` satisfies `θ ≤ 1`. -/
theorem IsQSD.rate_le_one {P : Kernel E E} {ν : Measure E} {θ : ℝ}
    (hP : IsSubMarkovKernel P) (h : IsQSD P ν θ) : θ ≤ 1 := by
  have := h.isProb
  refine ENNReal.ofReal_le_one.mp ?_
  calc
    ENNReal.ofReal θ = (ENNReal.ofReal (θ ^ 1) • ν) Set.univ := by simp
    _ = (measureAct P 1 ν) Set.univ := by rw [← h.measureAct_eq 1]
    _ ≤ ν Set.univ := hP.measureAct_univ_le 1 ν
    _ = 1 := measure_univ

/-- Under `IsQSD P ν θ`, `(measureAct P n ν) B = ENNReal.ofReal (θ ^ n) * ν B`. -/
theorem IsQSD.measureAct_apply {P : Kernel E E} {ν : Measure E} {θ : ℝ}
    (h : IsQSD P ν θ) (n : ℕ) (B : Set E) :
    (measureAct P n ν) B = ENNReal.ofReal (θ ^ n) * ν B := by
  rw [h.measureAct_eq n, smul_apply, smul_eq_mul]

/-- Under `IsQSD P ν θ`, `(measureAct P n ν) Set.univ = ENNReal.ofReal (θ ^ n)`. -/
theorem IsQSD.measureAct_univ {P : Kernel E E} {ν : Measure E} {θ : ℝ}
    (h : IsQSD P ν θ) (n : ℕ) : (measureAct P n ν) Set.univ = ENNReal.ofReal (θ ^ n) := by
  have := h.isProb; rw [h.measureAct_apply n Set.univ, measure_univ, mul_one]

/-- Under `IsQSD P ν θ`, `(measureAct P n ν).real B = θ ^ n * ν.real B`. -/
theorem IsQSD.measureAct_real_apply {P : Kernel E E} {ν : Measure E} {θ : ℝ}
    (h : IsQSD P ν θ) (n : ℕ) (B : Set E) : (measureAct P n ν).real B = θ ^ n * ν.real B := by
  rw [measureReal_def, h.measureAct_apply n B, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg h.rate_pos.le n), ← measureReal_def]

/-- Under `IsQSD P ν θ`, `(measureAct P n ν).real Set.univ = θ ^ n`. -/
theorem IsQSD.measureAct_real_univ {P : Kernel E E} {ν : Measure E} {θ : ℝ}
    (h : IsQSD P ν θ) (n : ℕ) : (measureAct P n ν).real Set.univ = θ ^ n := by
  have := h.isProb; rw [h.measureAct_real_apply n Set.univ, probReal_univ, mul_one]

/-- Conditional distribution property of a QSD (Section 1, p. 2, lines 199–202):
`(measureAct P n ν).real B / (measureAct P n ν).real Set.univ = ν.real B`. -/
theorem IsQSD.cond_measureAct_real {P : Kernel E E} {ν : Measure E} {θ : ℝ}
    (h : IsQSD P ν θ) (n : ℕ) (B : Set E) :
    (measureAct P n ν).real B / (measureAct P n ν).real Set.univ = ν.real B := by
  rw [h.measureAct_real_apply n B, h.measureAct_real_univ n,
    mul_div_cancel_left₀ _ (pow_ne_zero n h.rate_pos.ne')]

/-- Evaluating `extMeasure ρ` on `Option.some '' B` recovers `ρ B`. -/
theorem extMeasure_image_some (ρ : Measure E) {B : Set E} (hB : MeasurableSet B) :
    extMeasure ρ (Option.some '' B) = ρ B := by
  have himg : MeasurableSet (Option.some '' B) :=
    Option.measurableEmbedding_some.measurableSet_image.mpr hB
  rw [extMeasure_def, add_apply, smul_apply, Measure.map_apply Option.measurable_some himg,
    Measure.dirac_apply' none himg, Set.preimage_image_eq B (Option.some_injective E),
    Set.indicator_of_notMem (by simp), smul_zero, add_zero]

/-- On the trajectory space `PathSpace E`, the law of `X_n(ω) = ω n` restricted to the survival
event `{ω | (n : ℕ∞) < tauPartial ω}` under `probMeasure P hP μ` equals
`(measureAct P n μ).map Option.some`. -/
theorem probMeasure_restrict_lt_tauPartial_map_eval {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    ((probMeasure P hP μ).restrict {ω : PathSpace E | (n : ℕ∞) < tauPartial ω}).map
      (fun ω ↦ ω n) = (measureAct P n μ).map Option.some := by
  have : IsMarkovKernel (extKernel P) := hP.isMarkovKernel_extKernel
  have h_eval_meas : ∀ k : ℕ, Measurable (fun ω : PathSpace E ↦ ω k) := measurable_pi_apply
  induction n with
  | zero =>
    ext S hS
    rw [Measure.map_apply (h_eval_meas 0) hS, Measure.restrict_apply ((h_eval_meas 0) hS),
      Measure.map_apply Option.measurable_some hS, measureAct_zero]
    have hset : (fun ω : PathSpace E ↦ ω 0) ⁻¹' S ∩
        {ω : PathSpace E | ((0 : ℕ) : ℕ∞) < tauPartial ω} =
        (fun ω : PathSpace E ↦ ω 0) ⁻¹' (Option.some '' (Option.some ⁻¹' S)) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image]
      rw [lt_tauPartial_iff ω 0]
      refine ⟨fun ⟨hωS, hne⟩ ↦ ?_, fun ⟨x, hxS, h0⟩ ↦ ⟨h0 ▸ hxS, fun k hk ↦ ?_⟩⟩
      · rcases h0 : ω 0 with _ | x
        · exact (hne 0 le_rfl h0).elim
        · exact ⟨x, h0 ▸ hωS, rfl⟩
      · obtain rfl : k = 0 := Nat.le_zero.mp hk
        rw [← h0]; exact Option.some_ne_none x
    have himg : MeasurableSet (Option.some '' (Option.some ⁻¹' S)) :=
      Option.measurableEmbedding_some.measurableSet_image.mpr (Option.measurable_some hS)
    rw [hset, probMeasure_def, ← Measure.map_apply (h_eval_meas 0) himg,
      markovChainLaw_map_eval_zero, Measure.map_apply Option.measurable_some himg,
      Set.preimage_image_eq _ (Option.some_injective E)]
  | succ n ih =>
    ext S hS
    let B : Set E := Option.some ⁻¹' S
    have hB : MeasurableSet B := Option.measurable_some hS
    have himg : MeasurableSet (Option.some '' B) :=
      Option.measurableEmbedding_some.measurableSet_image.mpr hB
    rw [Measure.map_apply (h_eval_meas (n + 1)) hS,
      Measure.restrict_apply ((h_eval_meas (n + 1)) hS),
      Measure.map_apply Option.measurable_some hS]
    have hset : (fun ω : PathSpace E ↦ ω (n + 1)) ⁻¹' S ∩
        {ω : PathSpace E | ((n + 1 : ℕ) : ℕ∞) < tauPartial ω} =
        {ω : PathSpace E | (n : ℕ∞) < tauPartial ω} ∩
          (fun ω : PathSpace E ↦ ω (n + 1)) ⁻¹' (Option.some '' B) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image, B]
      rw [lt_tauPartial_iff ω (n + 1), lt_tauPartial_iff ω n]
      refine ⟨fun ⟨hωS, hlt⟩ ↦ ⟨fun k hk ↦ hlt k (Nat.le_succ_of_le hk), ?_⟩,
        fun ⟨hlt, x, hxS, h1⟩ ↦ ⟨h1 ▸ hxS, fun k hk ↦ ?_⟩⟩
      · rcases h1 : ω (n + 1) with _ | x
        · exact (hlt (n + 1) le_rfl h1).elim
        · exact ⟨x, h1 ▸ hωS, rfl⟩
      · rcases Nat.of_le_succ hk with hkn | rfl
        · exact hlt k hkn
        · rw [← h1]; exact Option.some_ne_none x
    rw [hset, probMeasure_def,
      Measure.markovChainLaw_inter_preimage_eval_succ (μ.map Option.some) (extKernel P) n
        (measurableSet_lt_tauPartial_piLE n) himg]
    have hmeas_g : Measurable (fun z : Option E ↦ extKernel P z (Option.some '' B)) :=
      (extKernel P).measurable_coe himg
    rw [← probMeasure_def P hP μ,
      ← lintegral_map hmeas_g (h_eval_meas n) (μ := (probMeasure P hP μ).restrict
        {ω : PathSpace E | (n : ℕ∞) < tauPartial ω}),
      ih, lintegral_map hmeas_g Option.measurable_some]
    have hstep : (fun x : E ↦ extKernel P (some x) (Option.some '' B)) =
        fun x : E ↦ (P ^ 1) x B := by
      ext x; rw [pow_one, extKernel_apply_some, extMeasure_image_some (P x) hB]
    change ∫⁻ x, extKernel P (some x) (Option.some '' B) ∂measureAct P n μ =
      (measureAct P (n + 1) μ) B
    rw [hstep, ← measureAct_apply P 1 (measureAct P n μ) hB, measureAct_add]

/-- The survival probability `probMeasure P hP μ {ω | (n : ℕ∞) < tauPartial ω}` equals the total
mass `(measureAct P n μ) Set.univ`. -/
theorem probMeasure_lt_tauPartial {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    probMeasure P hP μ {ω : PathSpace E | (n : ℕ∞) < tauPartial ω} =
      (measureAct P n μ) Set.univ := by
  have h := congrArg (fun ρ : Measure (Option E) ↦ ρ Set.univ)
    (probMeasure_restrict_lt_tauPartial_map_eval hP μ n)
  simpa [Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ,
    Measure.map_apply Option.measurable_some MeasurableSet.univ] using h

/-- For a QSD `ν` with rate `θ`, `\mathbb{P}_ν(n < τ_∂) = θ^n` (Section 1, p. 2, line 203). -/
theorem IsQSD.probMeasure_lt_tauPartial {P : Kernel E E} {ν : Measure E} {θ : ℝ}
    (hP : IsSubMarkovKernel P) (h : IsQSD P ν θ) (n : ℕ) :
    probMeasure P hP ν {ω : PathSpace E | (n : ℕ∞) < tauPartial ω} =
      ENNReal.ofReal (θ ^ n) := by
  have := h.isProb
  rw [Papers.arxiv_2211_02706.probMeasure_lt_tauPartial hP ν n, h.measureAct_univ n]

/-- Compatibility of `measureAct` with kernel powers:
`measureAct (P ^ t) k μ = measureAct P (k * t) μ`. -/
theorem measureAct_pow (P : Kernel E E) (t k : ℕ) (μ : Measure E) :
    measureAct (P ^ t) k μ = measureAct P (k * t) μ := by
  rw [measureAct_def, measureAct_def, ← pow_mul, Nat.mul_comm]

/-- A probability measure `ν` is a QSD on `A_0` for `Q_k = P_{k t}` if and only if `t > 0`,
`ν (A_0)ᶜ = 0`, and `IsQSD (P ^ t) ν θ`. -/
theorem isQSDOnA0_iff_isQSD_pow {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {ν : Measure E} {θ : ℝ} :
    IsQSDOnA0 P t A ν θ ↔ ∃ ht : 0 < t, ν (A ⟨0, ht⟩)ᶜ = 0 ∧ IsQSD (P ^ t) ν θ := by
  refine ⟨fun h ↦ ⟨h.period_pos, h.support_A0, h.isProb, h.rate_pos, fun k ↦ ?_⟩,
    fun ⟨ht, hsupp, hqsd⟩ ↦ ⟨ht, hqsd.isProb, hsupp, hqsd.rate_pos, fun k ↦ ?_⟩⟩
  · rw [measureAct_pow, h.measureAct_mul_eq k]
  · rw [← measureAct_pow, hqsd.measureAct_eq k]

/-- Every `IsQSDOnA0 P t A ν θ` is in particular a QSD for the `t`-step kernel `P ^ t`. -/
theorem IsQSDOnA0.isQSD_pow {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {ν : Measure E} {θ : ℝ} (h : IsQSDOnA0 P t A ν θ) : IsQSD (P ^ t) ν θ :=
  (isQSDOnA0_iff_isQSD_pow.mp h).2.2

/-- One-period characterization of `IsQSDOnA0 P t A ν θ`. -/
theorem isQSDOnA0_iff_one_step {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {ν : Measure E} {θ : ℝ} :
    IsQSDOnA0 P t A ν θ ↔
      ∃ ht : 0 < t, IsProbabilityMeasure ν ∧ ν (A ⟨0, ht⟩)ᶜ = 0 ∧
        0 < θ ∧ measureAct P t ν = ENNReal.ofReal θ • ν := by
  rw [isQSDOnA0_iff_isQSD_pow]
  refine exists_congr fun ht ↦ ?_
  rw [isQSD_iff_one_step, measureAct_pow, Nat.one_mul]; tauto

/-! ### Part 3: Proposition 2.1 (One-to-One Correspondence of QSDs for `P` and `Q`) -/

/-- The normalized restriction `\nu := \nu_{\text{QS}}(\cdot \cap A_0) / \nu_{\text{QS}}(A_0)` of a
measure `\nu_{\text{QS}}` to `A_0` (Section 2, Proposition 2.1, p. 3, line 288). -/
noncomputable def qsdRestrictA0 {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (νQS : Measure E) : Measure E :=
  (νQS (A ⟨0, hP.period_pos⟩))⁻¹ • νQS.restrict (A ⟨0, hP.period_pos⟩)

/-- Definitional equality for `qsdRestrictA0`. -/
theorem qsdRestrictA0_def {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (νQS : Measure E) :
    qsdRestrictA0 hP νQS =
      (νQS (A ⟨0, hP.period_pos⟩))⁻¹ • νQS.restrict (A ⟨0, hP.period_pos⟩) := by
  rfl

/-- For any QSD `νQS` of a `t`-periodic sub-Markov kernel `P`, every component `νQS.restrict (A i)`
satisfies `ENNReal.ofReal (θ ^ i.1) • νQS.restrict (A i) = measureAct P i.1 (νQS.restrict (A 0))`
(Section 2, Proof of Proposition 2.1, line 310). -/
theorem IsQSD.restrict_part_eq_measureAct_restrict_A0 {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) {νQS : Measure E} {θ : ℝ}
    (hνQS : IsQSD P νQS θ) (i : Fin t) :
    ENNReal.ofReal (θ ^ i.1) • νQS.restrict (A i) =
      measureAct P i.1 (νQS.restrict (A ⟨0, hP.period_pos⟩)) := by
  rw [← Measure.restrict_smul, ← hνQS.measureAct_eq i.1,
    hP.measureAct_restrict_eq_restrict_A0 νQS i]

/-- If `νQS` is a QSD for a `t`-periodic sub-Markov kernel `P`, then `νQS (A_0) > 0`
(Section 2, Proof of Proposition 2.1, line 303). -/
theorem IsQSD.measure_A0_pos {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {νQS : Measure E} {θ : ℝ} (hνQS : IsQSD P νQS θ) :
    0 < νQS (A ⟨0, hP.period_pos⟩) := by
  have := hνQS.isProb
  let i0 : Fin t := ⟨0, hP.period_pos⟩
  by_contra h0
  have hzero0 : νQS (A i0) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
  have hall : ∀ i : Fin t, νQS (A i) = 0 := fun i ↦ by
    have hle : ENNReal.ofReal (θ ^ i.1) * νQS (A i) ≤ νQS (A i0) := by
      calc
        ENNReal.ofReal (θ ^ i.1) * νQS (A i) =
            (ENNReal.ofReal (θ ^ i.1) • νQS.restrict (A i)) Set.univ := by
          rw [smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
        _ = (measureAct P i.1 (νQS.restrict (A i0))) Set.univ := by
          rw [hνQS.restrict_part_eq_measureAct_restrict_A0 hP i]
        _ ≤ (νQS.restrict (A i0)) Set.univ :=
          hP.subMarkov.measureAct_univ_le i.1 (νQS.restrict (A i0))
        _ = νQS (A i0) := Measure.restrict_apply_univ _
    rw [hzero0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hνQS.rate_pos i.1))
  have huniv : νQS Set.univ = 0 := by
    rw [hP.measure_apply_eq_sum νQS Set.univ]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Set.univ_inter, hall i]
  exact one_ne_zero (measure_univ.symm.trans huniv)

/-- If `νQS` is a QSD for a `t`-periodic sub-Markov kernel `P`, then `0 < νQS.real (A_0)`. -/
theorem IsQSD.measureReal_A0_pos {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {νQS : Measure E} {θ : ℝ} (hνQS : IsQSD P νQS θ) :
    0 < νQS.real (A ⟨0, hP.period_pos⟩) := by
  have := hνQS.isProb
  exact ENNReal.toReal_pos (hνQS.measure_A0_pos hP).ne' (measure_ne_top νQS _)

/-- **Proposition 2.1, Forward Direction** (`\label{prop:one-to-one-QSD}`, lines 288–289):
If `νQS` is a QSD for `P` with absorption rate `θ > 0`, then its normalized restriction
`qsdRestrictA0 hP νQS` to `A_0` is a QSD for `Q = (P_{k t})_{k ∈ ℕ}` on `A_0` with absorption rate
`θ ^ t`. -/
theorem prop_one_to_one_QSD_forward {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {νQS : Measure E} {θ : ℝ} (hνQS : IsQSD P νQS θ) :
    IsQSDOnA0 P t A (qsdRestrictA0 hP νQS) (θ ^ t) := by
  have := hνQS.isProb
  let i0 : Fin t := ⟨0, hP.period_pos⟩
  have hpos : 0 < νQS (A i0) := hνQS.measure_A0_pos hP
  have htop : νQS (A i0) ≠ ⊤ := measure_ne_top νQS (A i0)
  rw [isQSDOnA0_iff_one_step]
  refine ⟨hP.period_pos, ⟨?_⟩, ?_, pow_pos hνQS.rate_pos t, ?_⟩
  · rw [qsdRestrictA0_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' htop
  · rw [qsdRestrictA0_def, smul_apply, Measure.restrict_apply (hP.measurableSet_part i0).compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  · rw [qsdRestrictA0_def, measureAct_smul, smul_comm]; congr 1
    have hcyc : cyclicIndex hP t = i0 := by ext; simp [i0, val_cyclicIndex]
    have hrestr := measureAct_restrict_cyclicIndex_eq_restrict_A0 hP νQS t
    rw [hcyc, hνQS.measureAct_eq t, Measure.restrict_smul] at hrestr
    exact hrestr.symm

/-- The normalization constant `\sum_{i = 0}^{t - 1} \theta^{-i / t} \nu P_i \mathbbm{1}_E` in
`\eqref{eq:QSD-periodic}` (Section 2, Proposition 2.1, p. 3, line 296). -/
noncomputable def periodicQSDNorm (P : Kernel E E) (t : ℕ) (ν : Measure E) (θ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range t, (θ ^ (-(i : ℝ) / (t : ℝ))) * (measureAct P i ν).real Set.univ

/-- Definitional equality for `periodicQSDNorm`. -/
theorem periodicQSDNorm_def (P : Kernel E E) (t : ℕ) (ν : Measure E) (θ : ℝ) :
    periodicQSDNorm P t ν θ =
      ∑ i ∈ Finset.range t, (θ ^ (-(i : ℝ) / (t : ℝ))) * (measureAct P i ν).real Set.univ := by
  rfl

/-- The periodic QSD `\nu_{\text{QS}}` reconstructed from a QSD `\nu` on `A_0` via formula
`\eqref{eq:QSD-periodic}` (Section 2, Proposition 2.1, p. 3, lines 294–297). -/
noncomputable def periodicQSD (P : Kernel E E) (t : ℕ) (ν : Measure E) (θ : ℝ) : Measure E :=
  ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ •
    ∑ i ∈ Finset.range t, ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν

/-- Definitional equality for `periodicQSD`. -/
theorem periodicQSD_def (P : Kernel E E) (t : ℕ) (ν : Measure E) (θ : ℝ) :
    periodicQSD P t ν θ =
      ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ •
        ∑ i ∈ Finset.range t, ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν := by
  rfl

/-- Under `IsQSDOnA0 P t A ν θ`, `1 ≤ periodicQSDNorm P t ν θ` (from the `i = 0` term). -/
theorem one_le_periodicQSDNorm {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ) : 1 ≤ periodicQSDNorm P t ν θ := by
  have := hν.isProb
  let f : ℕ → ℝ := fun i ↦ (θ ^ (-(i : ℝ) / (t : ℝ))) * (measureAct P i ν).real Set.univ
  have hf0 : f 0 = 1 := by simp [f]
  rw [periodicQSDNorm_def, ← hf0]
  exact Finset.single_le_sum (f := f)
    (fun i _ ↦ mul_nonneg (Real.rpow_nonneg hν.rate_pos.le _) measureReal_nonneg)
    (Finset.mem_range.mpr hν.period_pos)

/-- Under `IsQSDOnA0 P t A ν θ`, `0 < periodicQSDNorm P t ν θ`. -/
theorem periodicQSDNorm_pos {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ) : 0 < periodicQSDNorm P t ν θ :=
  zero_lt_one.trans_le (one_le_periodicQSDNorm hν)

private theorem periodicQSD_unnorm_univ {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ) :
    (∑ i ∈ Finset.range t,
      ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν) Set.univ =
      ENNReal.ofReal (periodicQSDNorm P t ν θ) := by
  have := hν.isProb
  rw [measure_finset_sum_apply, periodicQSDNorm_def,
    ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
      mul_nonneg (Real.rpow_nonneg hν.rate_pos.le _) measureReal_nonneg)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : IsFiniteMeasure (measureAct P i ν) := hP.subMarkov.isFiniteMeasure_measureAct i ν
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul (Real.rpow_nonneg hν.rate_pos.le _),
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The reconstructed measure `periodicQSD P t ν θ` in `\eqref{eq:QSD-periodic}` is a QSD for `P`
with absorption rate `θ ^ ((t : ℝ)⁻¹)` (Proposition 2.1, lines 290–299). -/
theorem isQSD_periodicQSD {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ) :
    IsQSD P (periodicQSD P t ν θ) (θ ^ ((t : ℝ)⁻¹)) := by
  have := hν.isProb
  have hnorm_pos : 0 < periodicQSDNorm P t ν θ := periodicQSDNorm_pos hν
  let S : Measure E :=
    ∑ i ∈ Finset.range t, ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν
  have hS_univ : S Set.univ = ENNReal.ofReal (periodicQSDNorm P t ν θ) :=
    periodicQSD_unnorm_univ hP hν
  rw [isQSD_iff_one_step]
  refine ⟨⟨?_⟩, Real.rpow_pos_of_pos hν.rate_pos _, ?_⟩
  · change (ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ • S) Set.univ = 1
    rw [smul_apply, hS_univ, smul_eq_mul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne', ENNReal.ofReal_one]
  · change measureAct P 1 (ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ • S) =
      ENNReal.ofReal (θ ^ ((t : ℝ)⁻¹)) • (ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ • S)
    rw [measureAct_smul, smul_comm]; congr 1
    have ht_sub : t - 1 + 1 = t := Nat.sub_add_cancel hP.period_pos
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.period_pos.ne'
    have hS_shift : S =
        (∑ i ∈ Finset.range (t - 1),
          ENNReal.ofReal (θ ^ (-((i + 1 : ℕ) : ℝ) / (t : ℝ))) • measureAct P (i + 1) ν) +
        ENNReal.ofReal (θ ^ (-(0 : ℕ) / (t : ℝ))) • measureAct P 0 ν := by
      have h1 := Finset.sum_range_succ'
        (fun i : ℕ ↦ ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν) (t - 1)
      simpa only [ht_sub] using h1
    calc
      measureAct P 1 S =
          ∑ i ∈ Finset.range t,
            ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P (i + 1) ν := by
        simp only [S, measureAct_sum_measure, measureAct_smul, measureAct_add]
      _ = (∑ i ∈ Finset.range (t - 1),
            ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P (i + 1) ν) +
          ENNReal.ofReal (θ ^ (-((t - 1 : ℕ) : ℝ) / (t : ℝ))) • measureAct P t ν := by
        have hsplit := Finset.sum_range_succ
          (fun i : ℕ ↦ ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P (i + 1) ν)
          (t - 1)
        simpa only [ht_sub] using hsplit
      _ = (∑ i ∈ Finset.range (t - 1),
            ENNReal.ofReal (θ ^ ((t : ℝ)⁻¹)) •
              (ENNReal.ofReal (θ ^ (-((i + 1 : ℕ) : ℝ) / (t : ℝ))) • measureAct P (i + 1) ν)) +
          ENNReal.ofReal (θ ^ ((t : ℝ)⁻¹)) •
            (ENNReal.ofReal (θ ^ (-(0 : ℕ) / (t : ℝ))) • measureAct P 0 ν) := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hν.rate_pos.le _),
            ← Real.rpow_add hν.rate_pos]
          have hexp : -(i : ℝ) / (t : ℝ) = (t : ℝ)⁻¹ + -((i + 1 : ℕ) : ℝ) / (t : ℝ) := by
            push_cast; ring
          rw [hexp]
        · have h1t : measureAct P t ν = ENNReal.ofReal θ • measureAct P 0 ν := by
            simpa using hν.measureAct_mul_eq 1
          rw [h1t, smul_smul, smul_smul,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hν.rate_pos.le _),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hν.rate_pos.le _)]
          congr 2
          calc
            θ ^ (-((t - 1 : ℕ) : ℝ) / (t : ℝ)) * θ =
                θ ^ (-((t - 1 : ℕ) : ℝ) / (t : ℝ)) * θ ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = θ ^ (-((t - 1 : ℕ) : ℝ) / (t : ℝ) + 1) := (Real.rpow_add hν.rate_pos _ _).symm
            _ = θ ^ ((t : ℝ)⁻¹ + -(0 : ℕ) / (t : ℝ)) := by
              congr 1; rw [Nat.cast_sub hP.period_pos, Nat.cast_one]; field_simp [ht_ne]; ring
            _ = θ ^ ((t : ℝ)⁻¹) * θ ^ (-(0 : ℕ) / (t : ℝ)) := Real.rpow_add hν.rate_pos _ _
      _ = ENNReal.ofReal (θ ^ ((t : ℝ)⁻¹)) • S := by rw [hS_shift, smul_add, Finset.smul_sum]

private theorem restrict_A0_sum_measureAct {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} (hν : ν (A ⟨0, hP.period_pos⟩)ᶜ = 0)
    (c : ℕ → ℝ≥0∞) :
    (∑ i ∈ Finset.range t, c i • measureAct P i ν).restrict (A ⟨0, hP.period_pos⟩) = c 0 • ν := by
  let i0 : Fin t := ⟨0, hP.period_pos⟩
  ext s hs
  rw [Measure.restrict_apply hs, measure_finset_sum_apply, Finset.sum_eq_single 0]
  · rw [smul_apply, measureAct_zero]
    have hrestr : ν.restrict (A i0) = ν := by
      simpa using hP.measureAct_restrict_cyclicIndex 0 i0 hν
    rw [← Measure.restrict_apply hs, hrestr, smul_apply]
  · intro i hi hi0
    rw [smul_apply, smul_eq_mul]
    have hne : i0.1 ≠ (i0.1 + i) % t := by
      change 0 ≠ (0 + i) % t
      rw [Nat.zero_add, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]; exact hi0.symm
    rw [measure_mono_null Set.inter_subset_right
      (hP.measureAct_apply_part_eq_zero_of_ne i i0 i0 hν hne), mul_zero]
  · intro h0; exact (h0 (Finset.mem_range.mpr hP.period_pos)).elim

/-- Restricting `periodicQSD P t ν θ` to `A_0` yields
`ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ • ν`. -/
theorem restrict_A0_periodicQSD {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ) :
    (periodicQSD P t ν θ).restrict (A ⟨0, hP.period_pos⟩) =
      ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ • ν := by
  rw [periodicQSD_def, Measure.restrict_smul,
    restrict_A0_sum_measureAct hP hν.support_A0 (fun i ↦ ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))))]
  simp

/-- The normalized restriction `qsdRestrictA0 hP (periodicQSD P t ν θ)` recovers `ν`
(Proposition 2.1, line 299). -/
theorem qsdRestrictA0_periodicQSD {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ) :
    qsdRestrictA0 hP (periodicQSD P t ν θ) = ν := by
  have := hν.isProb
  let i0 : Fin t := ⟨0, hP.period_pos⟩
  have hnorm_pos : 0 < periodicQSDNorm P t ν θ := periodicQSDNorm_pos hν
  have hrestr := restrict_A0_periodicQSD hP hν
  have hval : (periodicQSD P t ν θ) (A i0) = ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ := by
    rw [← Measure.restrict_apply_univ, hrestr]; simp
  rw [qsdRestrictA0_def, hval, hrestr, smul_smul,
    ENNReal.inv_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hnorm_pos)) ENNReal.ofReal_ne_top,
    one_smul]

/-- **Uniqueness in Proposition 2.1** (lines 299 & 306–317):
If `μ` is any QSD for `P` with rate `θ_μ` and `qsdRestrictA0 hP μ = ν`, then
`θ_μ = θ ^ ((t : ℝ)⁻¹)` and `μ = periodicQSD P t ν θ`. -/
theorem periodicQSD_unique {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ)
    {μ : Measure E} {θ_μ : ℝ} (hμ : IsQSD P μ θ_μ) (h_restr : qsdRestrictA0 hP μ = ν) :
    θ_μ = θ ^ ((t : ℝ)⁻¹) ∧ μ = periodicQSD P t ν θ := by
  have := hμ.isProb; have := hν.isProb
  let i0 : Fin t := ⟨0, hP.period_pos⟩
  have hμA0_pos : 0 < μ (A i0) := hμ.measure_A0_pos hP
  have hμA0_top : μ (A i0) ≠ ⊤ := measure_ne_top μ (A i0)
  have hfwd : IsQSDOnA0 P t A ν (θ_μ ^ t) := h_restr ▸ prop_one_to_one_QSD_forward hP hμ
  have hpow_eq : θ_μ ^ t = θ := by
    have h1 := hfwd.isQSD_pow.measureAct_real_univ 1
    have h2 := hν.isQSD_pow.measureAct_real_univ 1
    simpa using h1.symm.trans h2
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.period_pos.ne'
  have hrate : θ_μ = θ ^ ((t : ℝ)⁻¹) := by
    calc
      θ_μ = θ_μ ^ ((t : ℝ) * (t : ℝ)⁻¹) := by rw [mul_inv_cancel₀ ht_ne, Real.rpow_one]
      _ = (θ_μ ^ t) ^ ((t : ℝ)⁻¹) := by rw [Real.rpow_mul hμ.rate_pos.le, Real.rpow_natCast]
      _ = θ ^ ((t : ℝ)⁻¹) := by rw [hpow_eq]
  refine ⟨hrate, ?_⟩
  have hrestr_μ : μ.restrict (A i0) = μ (A i0) • ν := by
    rw [← h_restr, qsdRestrictA0_def, smul_smul,
      ENNReal.mul_inv_cancel hμA0_pos.ne' hμA0_top, one_smul]
  have hpart : ∀ i : Fin t,
      μ.restrict (A i) =
        μ (A i0) • (ENNReal.ofReal (θ ^ (-(i.1 : ℝ) / (t : ℝ))) • measureAct P i.1 ν) := fun i ↦ by
    have hrel := hμ.restrict_part_eq_measureAct_restrict_A0 hP i
    rw [hrestr_μ, measureAct_smul] at hrel
    have hexp : (θ ^ (-(i.1 : ℝ) / (t : ℝ))) * (θ_μ ^ i.1) = 1 := by
      rw [hrate, ← Real.rpow_natCast, ← Real.rpow_mul hν.rate_pos.le, ← Real.rpow_add hν.rate_pos]
      have h0 : -(i.1 : ℝ) / (t : ℝ) + (t : ℝ)⁻¹ * (i.1 : ℝ) = 0 := by ring
      rw [h0, Real.rpow_zero]
    calc
      μ.restrict (A i) =
          (ENNReal.ofReal (θ ^ (-(i.1 : ℝ) / (t : ℝ))) * ENNReal.ofReal (θ_μ ^ i.1)) •
            μ.restrict (A i) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hν.rate_pos.le _), hexp,
          ENNReal.ofReal_one, one_smul]
      _ = ENNReal.ofReal (θ ^ (-(i.1 : ℝ) / (t : ℝ))) •
            (ENNReal.ofReal (θ_μ ^ i.1) • μ.restrict (A i)) := (smul_smul _ _ _).symm
      _ = μ (A i0) • (ENNReal.ofReal (θ ^ (-(i.1 : ℝ) / (t : ℝ))) • measureAct P i.1 ν) := by
        rw [hrel, smul_comm]
  let S : Measure E :=
    ∑ i ∈ Finset.range t, ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν
  have hμ_eq_S : μ = μ (A i0) • S := by
    conv_lhs => rw [← hP.sum_restrict_eq μ]
    simp_rw [hpart, ← Finset.smul_sum]; congr 1
    exact Fin.sum_univ_eq_sum_range
      (fun i : ℕ ↦ ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν) t
  have hS_univ : S Set.univ = ENNReal.ofReal (periodicQSDNorm P t ν θ) :=
    periodicQSD_unnorm_univ hP hν
  have hμA0_val : μ (A i0) = ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ := by
    have huniv : μ (A i0) * ENNReal.ofReal (periodicQSDNorm P t ν θ) = 1 := by
      rw [← smul_eq_mul, ← hS_univ, ← smul_apply, ← hμ_eq_S, measure_univ]
    have hnorm_pos : 0 < periodicQSDNorm P t ν θ := periodicQSDNorm_pos hν
    calc
      μ (A i0) = μ (A i0) * (ENNReal.ofReal (periodicQSDNorm P t ν θ) *
          ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹) := by
        rw [← ENNReal.ofReal_mul hnorm_pos.le, mul_inv_cancel₀ hnorm_pos.ne',
          ENNReal.ofReal_one, mul_one]
      _ = ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ := by rw [← mul_assoc, huniv, one_mul]
  rw [periodicQSD_def, ← hμA0_val, ← hμ_eq_S]

/-- **Proposition 2.1, Converse and Uniqueness** (`\label{prop:one-to-one-QSD}`, lines 290–299):
If `ν` is a QSD on `A_0` for `Q` with absorption rate `θ`, then `periodicQSD P t ν θ` is the unique
QSD for `P` whose normalized restriction to `A_0` equals `ν`, and its absorption rate is
`θ ^ ((t : ℝ)⁻¹)`. -/
theorem prop_one_to_one_QSD_converse {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ) :
    IsQSD P (periodicQSD P t ν θ) (θ ^ ((t : ℝ)⁻¹)) ∧
      qsdRestrictA0 hP (periodicQSD P t ν θ) = ν ∧
      ∀ (μ : Measure E) (θ_μ : ℝ),
        IsQSD P μ θ_μ → qsdRestrictA0 hP μ = ν →
          θ_μ = θ ^ ((t : ℝ)⁻¹) ∧ μ = periodicQSD P t ν θ :=
  ⟨isQSD_periodicQSD hP hν, qsdRestrictA0_periodicQSD hP hν,
    fun _ _ hμ h_restr ↦ periodicQSD_unique hP hν hμ h_restr⟩

/-! ### Part 4: Proposition 2.2 (Non-Uniqueness of QSDs for `(P_{k t})_{k ∈ ℕ}`) -/

/-- The normalized pushforward measure `\frac{\nu P_i}{\nu P_i \mathbbm{1}_E}` from
`\eqref{eq:QSDs}` (Section 2, Proposition 2.2, p. 4, line 329). -/
noncomputable def pushedQSD (P : Kernel E E) (ν : Measure E) (i : ℕ) : Measure E :=
  ((measureAct P i ν) Set.univ)⁻¹ • measureAct P i ν

/-- Definitional equality for `pushedQSD`. -/
theorem pushedQSD_def (P : Kernel E E) (ν : Measure E) (i : ℕ) :
    pushedQSD P ν i = ((measureAct P i ν) Set.univ)⁻¹ • measureAct P i ν := by
  rfl

/-- At `i = 0`, `pushedQSD P ν 0 = ν` for any probability measure `ν`. -/
@[simp, grind =]
theorem pushedQSD_zero (P : Kernel E E) (ν : Measure E) [IsProbabilityMeasure ν] :
    pushedQSD P ν 0 = ν := by
  rw [pushedQSD_def, measureAct_zero, measure_univ, inv_one, one_smul]

/-- For `i ≤ t` and a QSD `ν` on `A_0` with rate `θ`,
`ENNReal.ofReal θ ≤ (measureAct P i ν) Set.univ`. -/
theorem IsQSDOnA0.ofReal_rate_le_measureAct_univ {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {ν : Measure E} {θ : ℝ} (hP : IsPeriodicSubMarkov P t A) (hν : IsQSDOnA0 P t A ν θ)
    {i : ℕ} (hi : i ≤ t) : ENNReal.ofReal θ ≤ (measureAct P i ν) Set.univ := by
  have := hν.isProb
  calc
    ENNReal.ofReal θ = (measureAct P t ν) Set.univ := by
      have h1 := hν.measureAct_mul_eq 1; rw [Nat.one_mul] at h1
      rw [h1, smul_apply, measure_univ, smul_eq_mul, mul_one, pow_one]
    _ = (measureAct P (t - i) (measureAct P i ν)) Set.univ := by
      rw [measureAct_add, Nat.add_sub_of_le hi]
    _ ≤ (measureAct P i ν) Set.univ := hP.subMarkov.measureAct_univ_le (t - i) (measureAct P i ν)

/-- For `i ≤ t` and a QSD `ν` on `A_0`, `0 < (measureAct P i ν).real Set.univ`. -/
theorem IsQSDOnA0.measureAct_real_univ_pos {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {ν : Measure E} {θ : ℝ} (hP : IsPeriodicSubMarkov P t A) (hν : IsQSDOnA0 P t A ν θ)
    {i : ℕ} (hi : i ≤ t) : 0 < (measureAct P i ν).real Set.univ := by
  have := hν.isProb
  have : IsFiniteMeasure (measureAct P i ν) := hP.subMarkov.isFiniteMeasure_measureAct i ν
  have hpos : 0 < (measureAct P i ν) Set.univ :=
    (ENNReal.ofReal_pos.mpr hν.rate_pos).trans_le (hν.ofReal_rate_le_measureAct_univ hP hi)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

/-- Each normalized pushforward `pushedQSD P ν i` (`i ≤ t`) is a QSD for the `t`-step kernel
`P ^ t` with absorption rate `θ` (Proposition 2.2, lines 328–335). -/
theorem isQSD_pushedQSD {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ)
    {i : ℕ} (hi : i ≤ t) : IsQSD (P ^ t) (pushedQSD P ν i) θ := by
  have := hν.isProb
  have : IsFiniteMeasure (measureAct P i ν) := hP.subMarkov.isFiniteMeasure_measureAct i ν
  have hpos : 0 < (measureAct P i ν) Set.univ :=
    (ENNReal.ofReal_pos.mpr hν.rate_pos).trans_le (hν.ofReal_rate_le_measureAct_univ hP hi)
  rw [isQSD_iff_one_step]
  refine ⟨⟨?_⟩, hν.rate_pos, ?_⟩
  · rw [pushedQSD_def, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hpos.ne' (measure_ne_top _ _)]
  · rw [measureAct_pow, Nat.one_mul, pushedQSD_def, measureAct_smul, measureAct_add,
      Nat.add_comm i t, ← measureAct_add,
      show measureAct P t ν = ENNReal.ofReal θ • ν by simpa using hν.measureAct_mul_eq 1,
      measureAct_smul, smul_comm]

/-- A convex combination `\sum_{i = 0}^{t - 1} w_i \frac{\nu P_i}{\nu P_i \mathbbm{1}_E}` of the
normalized pushforward measures in `\eqref{eq:QSDs}` (Section 2, Proposition 2.2, lines 326–331). -/
noncomputable def convexCombQSD (P : Kernel E E) (t : ℕ) (ν : Measure E)
    (w : Fin t → ℝ) : Measure E :=
  ∑ i : Fin t, ENNReal.ofReal (w i) • pushedQSD P ν i.1

/-- Definitional equality for `convexCombQSD`. -/
theorem convexCombQSD_def (P : Kernel E E) (t : ℕ) (ν : Measure E) (w : Fin t → ℝ) :
    convexCombQSD P t ν w = ∑ i : Fin t, ENNReal.ofReal (w i) • pushedQSD P ν i.1 := by
  rfl

/-- Every convex combination `convexCombQSD P t ν w` (with `w i ≥ 0` and `∑ i, w i = 1`) is a QSD
for the `t`-step kernel `P ^ t` with absorption rate `θ` (Proposition 2.2, lines 326–336). -/
theorem isQSD_convexCombQSD {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ)
    {w : Fin t → ℝ} (hw_nonneg : ∀ i : Fin t, 0 ≤ w i) (hw_sum : ∑ i : Fin t, w i = 1) :
    IsQSD (P ^ t) (convexCombQSD P t ν w) θ := by
  rw [isQSD_iff_one_step]
  have h_each : ∀ i : Fin t, IsQSD (P ^ t) (pushedQSD P ν i.1) θ :=
    fun i ↦ isQSD_pushedQSD hP hν i.2.le
  refine ⟨⟨?_⟩, hν.rate_pos, ?_⟩
  · rw [convexCombQSD_def, measure_finset_sum_apply]
    have h1 : ∀ i : Fin t, (ENNReal.ofReal (w i) • pushedQSD P ν i.1) Set.univ =
        ENNReal.ofReal (w i) := fun i ↦ by
      have := (h_each i).isProb; rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nonneg i), hw_sum, ENNReal.ofReal_one]
  · rw [convexCombQSD_def, measureAct_sum_measure, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [measureAct_smul, (isQSD_iff_one_step.mp (h_each i)).2.2, smul_comm]

/-- The convex-combination weights giving `periodicQSD P t ν θ` as a convex combination of
`pushedQSD P ν i.1`. -/
noncomputable def periodicQSDWeight (P : Kernel E E) (t : ℕ) (ν : Measure E) (θ : ℝ)
    (i : Fin t) : ℝ :=
  (periodicQSDNorm P t ν θ)⁻¹ *
    ((θ ^ (-(i.1 : ℝ) / (t : ℝ))) * (measureAct P i.1 ν).real Set.univ)

/-- **Proposition 2.2** (`\label{prop:non-uniqueness-QSD}`, lines 324–338):
If `ν` is a QSD on `A_0` for `(Q_k)_{k ∈ ℕ}`, then every convex combination `convexCombQSD P t ν w`
of the measures `\eqref{eq:QSDs}` is a QSD for `(P_{k t})_{k ∈ ℕ}` with rate `θ`, and among all such
convex combinations there is a unique one that is a QSD for `P` (namely `periodicQSD P t ν θ`). -/
theorem prop_non_uniqueness_QSD {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) {ν : Measure E} {θ : ℝ} (hν : IsQSDOnA0 P t A ν θ) :
    (∀ w : Fin t → ℝ, (∀ i, 0 ≤ w i) → (∑ i, w i = 1) →
      IsQSD (P ^ t) (convexCombQSD P t ν w) θ) ∧
    ∃! μ : Measure E,
      (∃ w : Fin t → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ μ = convexCombQSD P t ν w) ∧
      ∃ θ_P : ℝ, IsQSD P μ θ_P := by
  have := hν.isProb
  refine ⟨fun w hw1 hw2 ↦ isQSD_convexCombQSD hP hν hw1 hw2, ?_⟩
  refine ⟨periodicQSD P t ν θ, ⟨?_, θ ^ ((t : ℝ)⁻¹), isQSD_periodicQSD hP hν⟩, ?_⟩
  · refine ⟨periodicQSDWeight P t ν θ,
      fun i ↦ mul_nonneg (inv_nonneg.mpr (periodicQSDNorm_pos hν).le)
        (mul_nonneg (Real.rpow_nonneg hν.rate_pos.le _) measureReal_nonneg), ?_, ?_⟩
    · simp only [periodicQSDWeight, ← Finset.mul_sum]
      have hsum : (∑ i : Fin t,
          (θ ^ (-(i.1 : ℝ) / (t : ℝ))) * (measureAct P i.1 ν).real Set.univ) =
          periodicQSDNorm P t ν θ := by
        rw [periodicQSDNorm_def]
        exact Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ (θ ^ (-(i : ℝ) / (t : ℝ))) * (measureAct P i ν).real Set.univ) t
      rw [hsum, inv_mul_cancel₀ (periodicQSDNorm_pos hν).ne']
    · rw [periodicQSD_def, convexCombQSD_def,
        ← Fin.sum_univ_eq_sum_range
          (fun i : ℕ ↦ ENNReal.ofReal (θ ^ (-(i : ℝ) / (t : ℝ))) • measureAct P i ν) t,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : IsFiniteMeasure (measureAct P i.1 ν) :=
        hP.subMarkov.isFiniteMeasure_measureAct i.1 ν
      have hpos : 0 < (measureAct P i.1 ν) Set.univ :=
        (ENNReal.ofReal_pos.mpr hν.rate_pos).trans_le
          (hν.ofReal_rate_le_measureAct_univ hP i.2.le)
      have h_coeff : ENNReal.ofReal (periodicQSDWeight P t ν θ i) *
          ((measureAct P i.1 ν) Set.univ)⁻¹ =
          ENNReal.ofReal (periodicQSDNorm P t ν θ)⁻¹ *
            ENNReal.ofReal (θ ^ (-(i.1 : ℝ) / (t : ℝ))) := by
        rw [periodicQSDWeight,
          ENNReal.ofReal_mul (inv_nonneg.mpr (periodicQSDNorm_pos hν).le),
          ENNReal.ofReal_mul (Real.rpow_nonneg hν.rate_pos.le _),
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
          mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hpos.ne' (measure_ne_top _ _), mul_one]
      rw [pushedQSD_def, smul_smul, smul_smul, h_coeff]
  · rintro μ ⟨⟨w, _hw_nonneg, _hw_sum, rfl⟩, θ_P, hμ⟩
    let i0 : Fin t := ⟨0, hP.period_pos⟩
    have hrestr_w : (convexCombQSD P t ν w).restrict (A i0) = ENNReal.ofReal (w i0) • ν := by
      ext s hs
      rw [Measure.restrict_apply hs, convexCombQSD_def, measure_finset_sum_apply,
        Finset.sum_eq_single i0]
      · rw [smul_apply, pushedQSD_def, show i0.1 = 0 from rfl,
          measureAct_zero, measure_univ, inv_one, one_smul]
        have hrestr0 : ν.restrict (A i0) = ν := by
          simpa using hP.measureAct_restrict_cyclicIndex 0 i0 hν.support_A0
        rw [← Measure.restrict_apply hs, hrestr0, smul_apply]
      · intro i _ hi0
        rw [smul_apply, pushedQSD_def, smul_apply, smul_eq_mul, smul_eq_mul]
        have hne : i0.1 ≠ (i0.1 + i.1) % t := by
          change 0 ≠ (0 + i.1) % t
          rw [Nat.zero_add, Nat.mod_eq_of_lt i.2]; exact fun h ↦ hi0 (Fin.ext h.symm)
        rw [measure_mono_null Set.inter_subset_right
          (hP.measureAct_apply_part_eq_zero_of_ne i.1 i0 i0 hν.support_A0 hne), mul_zero, mul_zero]
      · intro hi0; exact (hi0 (Finset.mem_univ i0)).elim
    have hval_w : (convexCombQSD P t ν w) (A i0) = ENNReal.ofReal (w i0) := by
      rw [← Measure.restrict_apply_univ, hrestr_w]; simp
    have hw0_pos : 0 < ENNReal.ofReal (w i0) := hval_w ▸ hμ.measure_A0_pos hP
    have h_qsd_restr : qsdRestrictA0 hP (convexCombQSD P t ν w) = ν := by
      rw [qsdRestrictA0_def, hval_w, hrestr_w, smul_smul,
        ENNReal.inv_mul_cancel hw0_pos.ne' ENNReal.ofReal_ne_top, one_smul]
    exact (periodicQSD_unique hP hν hμ h_qsd_restr).2

end Papers.arxiv_2211_02706
