module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zheng, Alex Infanger, and
   Peter W. Glynn, "A Short Proof of a Convex Representation for Stationary Distributions of Markov
   Chains with an Application to State Space Truncation", arXiv:2208.03446v1 (2022-08-06),
   https://arxiv.org/abs/2208.03446. Original paper copyright (c) 2022 Zeyu Zheng, Alex Infanger,
   and Peter W. Glynn, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_03446.ConvexRep
public import TauCeti.Probability.MarkovChain.Stationary
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

import Mathlib.Dynamics.Ergodic.Conservative

/-!
# Poincaré Recurrence and Embedded Markov Chains on Measurable Subsets

This module formalizes the Poincaré recurrence and embedded Markov chain construction from the
first half of Section 3 of Zeyu Zheng, Alex Infanger, and Peter W. Glynn, *"A Short Proof of a
Convex Representation for Stationary Distributions of Markov Chains with an Application to State
Space Truncation"* (`arXiv:2208.03446v1`), on an arbitrary measurable state space `Sstar` without
countability, finiteness, or topological assumptions.

## Main declarations

* `Papers.«arxiv-2208.03446».condMeasureOnSubset`, `Papers.«arxiv-2208.03446».condProbOnSubset`,
  and `Papers.«arxiv-2208.03446».condMeasureOnSubset_eq_comap_cond`: the conditional stationary
  distribution `π(dx) = π*(dx) / π*(S)` on `↥S` and its pullback characterization via `π*[|S]`.
* `Papers.«arxiv-2208.03446».ae_frequently_mem_of_invariant`,
  `Papers.«arxiv-2208.03446».ae_frequently_mem_cond_of_invariant`,
  `Papers.«arxiv-2208.03446».ae_infinite_mem_cond_of_invariant`, and
  `Papers.«arxiv-2208.03446».ae_infinite_mem_of_hasLaw`: Poincaré recurrence of the chain `Y` to
  `S` from stationarity (both on canonical path space and on an arbitrary probability space).
* `Papers.«arxiv-2208.03446».returnVisitTime`, `Papers.«arxiv-2208.03446».embeddedChain`,
  `Papers.«arxiv-2208.03446».stoppedAtReturnOneSubKernel`,
  `Papers.«arxiv-2208.03446».returnSubKernel`, and `Papers.«arxiv-2208.03446».inducedMarkovKernel`:
  the successive return times `T_m` to `S`, the embedded chain `X_m = Y_{T_m}`, its first-return
  subkernel, and Markov extensions agreeing with `returnSubKernel` `π`-a.e.
* `Papers.«arxiv-2208.03446».returnSubKernel_comp_condProbOnSubset`,
  `Papers.«arxiv-2208.03446».ae_returnSubKernel_apply_univ_eq_one`,
  `Papers.«arxiv-2208.03446».ae_agrees_returnSubKernel_of_eq_on_full_return`,
  `Papers.«arxiv-2208.03446».invariant_condProbOnSubset_of_agrees`,
  `Papers.«arxiv-2208.03446».hasLaw_embeddedChain_of_agrees`, and
  `Papers.«arxiv-2208.03446».hasLaw_embeddedChain_of_hasLaw`: invariance of `π` and the Markov
  property (`HasLaw`) of the embedded chain on canonical and arbitrary probability spaces.

## Source correspondence

* `elsarticle-template.tex` (arXiv:2208.03446v1, lines 244–255):
  conditional stationary distribution `π = π*[|S]`, Poincaré recurrence to `S`, successive return
  times `T_m`, and the embedded Markov chain `X_m = Y_{T_m}` on `↥S` with transition kernel `P`
  and stationary distribution `π`.

## Formalization notes

None (the arbitrary null-set completion of `P` in lines 253–254 leaves `invariant` and `HasLaw`
unchanged; its interaction with `P ≥ G` is recorded in `StateTruncation.lean` and
`ErrataCounterexamples.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2208_03446

open MeasureTheory Filter ProbabilityTheory ProbabilityTheory.Kernel TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

section CondSubset

variable {Sstar : Type*} [MeasurableSpace Sstar]

/-- Conditional measure `μ(· ∩ S) / μ(S)` restricted and pulled back to the subtype `↥S`. -/
noncomputable def condMeasureOnSubset (μ : Measure Sstar) (S : Set Sstar) : Measure S :=
  (μ S)⁻¹ • μ.comap (Subtype.val : S → Sstar)

/-- Unfolding formula for `condMeasureOnSubset`. -/
theorem condMeasureOnSubset_def (μ : Measure Sstar) (S : Set Sstar) :
    condMeasureOnSubset μ S = (μ S)⁻¹ • μ.comap (Subtype.val : S → Sstar) := rfl

/-- Evaluation of `condMeasureOnSubset` on any subset `B` of `S`. -/
theorem condMeasureOnSubset_apply {S : Set Sstar} (hS : MeasurableSet S) (μ : Measure Sstar)
    (B : Set S) :
    condMeasureOnSubset μ S B = (μ S)⁻¹ * μ (Subtype.val '' B) := by
  rw [condMeasureOnSubset_def, smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe hS).comap_apply]

/-- Pushing `condMeasureOnSubset μ S` forward along `Subtype.val` yields `μ[|S]`. -/
theorem map_coe_condMeasureOnSubset {S : Set Sstar} (hS : MeasurableSet S) (μ : Measure Sstar) :
    (condMeasureOnSubset μ S).map Subtype.val = μ[|S] := by
  ext B hB
  rw [Measure.map_apply measurable_subtype_coe hB, condMeasureOnSubset_apply hS,
    ProbabilityTheory.cond_apply hS]
  congr 2; ext x; simp

/-- On a measurable subset of positive finite measure, `condMeasureOnSubset` is a probability
measure. -/
theorem isProbabilityMeasure_condMeasureOnSubset {μ : Measure Sstar} {S : Set Sstar}
    (hS : MeasurableSet S) (hμS : 0 < μ S) (hμS_top : μ S ≠ ⊤) :
    IsProbabilityMeasure (condMeasureOnSubset μ S) :=
  ⟨by rw [condMeasureOnSubset_apply hS, Set.image_univ, Subtype.range_coe,
    ENNReal.inv_mul_cancel hμS.ne' hμS_top]⟩

/-- Conditional stationary distribution `π = μ[|S]` bundled as a `ProbabilityMeasure` on `↥S`. -/
noncomputable def condProbOnSubset (μ : ProbabilityMeasure Sstar) {S : Set Sstar}
    (hS : MeasurableSet S) (hμS : 0 < (μ : Measure Sstar) S) : ProbabilityMeasure S :=
  ⟨condMeasureOnSubset (μ : Measure Sstar) S,
    isProbabilityMeasure_condMeasureOnSubset hS hμS (measure_ne_top _ _)⟩

/-- Underlying measure of `condProbOnSubset`. -/
@[simp, grind =]
theorem coe_condProbOnSubset (μ : ProbabilityMeasure Sstar) {S : Set Sstar}
    (hS : MeasurableSet S) (hμS : 0 < (μ : Measure Sstar) S) :
    (condProbOnSubset μ hS hμS : Measure S) = condMeasureOnSubset (μ : Measure Sstar) S := rfl

/-- Pushing `condProbOnSubset μ hS hμS` forward to `Sstar` gives `(μ : Measure Sstar)[|S]`. -/
theorem map_coe_condProbOnSubset (μ : ProbabilityMeasure Sstar) {S : Set Sstar}
    (hS : MeasurableSet S) (hμS : 0 < (μ : Measure Sstar) S) :
    (condProbOnSubset μ hS hμS : Measure S).map Subtype.val = (μ : Measure Sstar)[|S] := by
  rw [coe_condProbOnSubset, map_coe_condMeasureOnSubset hS]

/-- `condMeasureOnSubset μ S` is the pullback of Mathlib's conditional measure `μ[|S]` along
`Subtype.val`. -/
theorem condMeasureOnSubset_eq_comap_cond (μ : Measure Sstar) (S : Set Sstar) :
    condMeasureOnSubset μ S = (μ[|S]).comap (Subtype.val : S → Sstar) := by
  rw [condMeasureOnSubset_def, ProbabilityTheory.cond, Measure.comap_smul]
  congr 1
  have h_iff :
      (∀ B : Set S, MeasurableSet B → NullMeasurableSet (Subtype.val '' B) μ) ↔
        (∀ B : Set S, MeasurableSet B → NullMeasurableSet (Subtype.val '' B) (μ.restrict S)) := by
    refine ⟨fun h B hB ↦ (h B hB).mono_ac Measure.restrict_le_self.absolutelyContinuous,
      fun h B hB ↦ ?_⟩
    have hS_res : NullMeasurableSet S (μ.restrict S) := by
      simpa [Set.image_univ, Subtype.range_coe] using h Set.univ .univ
    obtain ⟨T, hT, hST⟩ := hS_res
    have hdiff_ST : (μ.restrict S) (S \ T) = 0 :=
      (ae_eq_set.mp hST).1
    have hdiff_TS : (μ.restrict S) (T \ S) = 0 :=
      (ae_eq_set.mp hST).2
    let U : Set Sstar := toMeasurable (μ.restrict S) (T \ S)
    have hU_meas : MeasurableSet U := measurableSet_toMeasurable _ _
    have hU_sub : T \ S ⊆ U := subset_toMeasurable _ _
    have hU_zero : μ (U ∩ S) = 0 := by
      rw [← Measure.restrict_apply hU_meas, measure_toMeasurable, hdiff_TS]
    have hST_zero : μ (S \ T) = 0 := by
      rw [← Measure.restrict_eq_self μ Set.sdiff_subset, hdiff_ST]
    have hS_null : NullMeasurableSet S μ := by
      refine ⟨T \ U, hT.diff hU_meas, ae_eq_set.mpr ⟨?_, ?_⟩⟩
      · refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hST_zero hU_zero)
        by_cases hxT : x ∈ T
        · have hxU : x ∈ U := by
            by_contra hxU
            exact hx.2 ⟨hxT, hxU⟩
          exact Or.inr ⟨hxU, hx.1⟩
        · exact Or.inl ⟨hx.1, hxT⟩
      · refine measure_mono_null (fun x hx ↦ ?_) measure_empty
        exact (hx.1.2 (hU_sub ⟨hx.1.1, hx.2⟩)).elim
    obtain ⟨V, hV, rfl⟩ := hB
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact hV.nullMeasurableSet.inter hS_null
  by_cases hcond : ∀ B : Set S, MeasurableSet B → NullMeasurableSet (Subtype.val '' B) μ
  · ext B hB
    rw [Measure.comap_apply₀ Subtype.val μ Subtype.val_injective hcond hB.nullMeasurableSet,
      Measure.comap_apply₀ Subtype.val (μ.restrict S) Subtype.val_injective (h_iff.mp hcond)
        hB.nullMeasurableSet,
      Measure.restrict_eq_self μ (Subtype.coe_image_subset S B)]
  · have hcond' : ¬ ∀ B : Set S, MeasurableSet B →
        NullMeasurableSet (Subtype.val '' B) (μ.restrict S) := mt h_iff.mpr hcond
    simp [Measure.comap, hcond, hcond']

end CondSubset

section PoincareRecurrence

variable {Sstar : Type*} [MeasurableSpace Sstar]

private theorem markovChainLaw_dirac_mem_zero_eq_indicator
    (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar] {S : Set Sstar} (hS : MeasurableSet S)
    (x : Sstar) :
    markovChainLaw (Measure.dirac x) Pstar {ω : ℕ → Sstar | ω 0 ∈ S} = S.indicator 1 x := by
  have hmap := congrArg (fun m : Measure Sstar ↦ m S)
    (markovChainLaw_map_eval_zero (Measure.dirac x) Pstar)
  rw [Measure.map_apply (measurable_pi_apply 0) hS] at hmap
  simpa [Set.preimage, Measure.dirac_apply' x hS] using hmap

/-- Restricting the initial law to a measurable set `S` restricts the Markov path law to paths
starting in `S`. -/
theorem markovChainLaw_restrict_subset (ν : Measure Sstar) (Pstar : Kernel Sstar Sstar)
    [IsMarkovKernel Pstar] {S : Set Sstar} (hS : MeasurableSet S) :
    markovChainLaw (ν.restrict S) Pstar =
      (markovChainLaw ν Pstar).restrict {ω : ℕ → Sstar | ω 0 ∈ S} := by
  have hE : MeasurableSet {ω : ℕ → Sstar | ω 0 ∈ S} := (measurable_pi_apply 0) hS
  ext B hB
  rw [Measure.restrict_apply hB, Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply (hB.inter hE) (Kernel.aemeasurable _), ← lintegral_indicator hS]
  refine lintegral_congr fun x ↦ ?_
  simp_rw [Kernel.markovChainKernel_apply]
  have hzero := markovChainLaw_dirac_mem_zero_eq_indicator Pstar hS x
  by_cases hx : x ∈ S
  · simp only [Set.indicator_of_mem hx, Pi.one_apply] at hzero ⊢
    exact (measure_inter_conull (by
      rw [prob_compl_eq_one_sub (μ := markovChainLaw (Measure.dirac x) Pstar) hE,
        hzero, tsub_self])).symm
  · simp only [Set.indicator_of_notMem hx] at hzero ⊢
    exact le_antisymm zero_le
      ((measure_mono (Set.inter_subset_right (s := B) (t := {ω | ω 0 ∈ S}))).trans hzero.le)

/-- Conditioning the initial law on a measurable set `S` conditions the Markov path law on
starting in `S`. -/
theorem markovChainLaw_cond (ν : Measure Sstar) (Pstar : Kernel Sstar Sstar)
    [IsMarkovKernel Pstar] {S : Set Sstar} (hS : MeasurableSet S) :
    markovChainLaw (ν[|S]) Pstar =
      (markovChainLaw ν Pstar)[|{ω : ℕ → Sstar | ω 0 ∈ S}] := by
  have hE : MeasurableSet {ω : ℕ → Sstar | ω 0 ∈ S} := (measurable_pi_apply 0) hS
  have hmass : markovChainLaw ν Pstar {ω : ℕ → Sstar | ω 0 ∈ S} = ν S := by
    have hmap := congrArg (fun m : Measure Sstar ↦ m S) (markovChainLaw_map_eval_zero ν Pstar)
    rwa [Measure.map_apply (measurable_pi_apply 0) hS] at hmap
  have hm_eq : ν[|S] = (ν S)⁻¹ • ν.restrict S := Measure.ext fun T _ ↦ by
    rw [ProbabilityTheory.cond_apply hS, smul_apply, smul_eq_mul, Measure.restrict_apply' hS,
      Set.inter_comm]
  ext B hB
  rw [ProbabilityTheory.cond_apply hE, hmass, Set.inter_comm, ← Measure.restrict_apply hB,
    ← markovChainLaw_restrict_subset ν Pstar hS, hm_eq, Measure.markovChainLaw_eq_comp,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hB (Kernel.aemeasurable _),
    Measure.bind_apply hB (Kernel.aemeasurable _), lintegral_smul_measure, smul_eq_mul]

/-- **Poincaré recurrence on invariant path space**: almost every path starting in `S` under
`markovChainLaw πstar Pstar` visits `S` infinitely often. -/
theorem ae_frequently_mem_of_invariant {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂markovChainLaw (πstar : Measure Sstar) Pstar,
      ω 0 ∈ S → ∃ᶠ n in Filter.atTop, ω n ∈ S := by
  have hcons := hinv.measurePreserving_shift_markovChainLaw.conservative
  have hE : MeasurableSet {ω : ℕ → Sstar | ω 0 ∈ S} := (measurable_pi_apply 0) hS
  filter_upwards [hcons.ae_mem_imp_frequently_image_mem hE.nullMeasurableSet] with ω hω h0
  refine (hω h0).mono fun n hn ↦ ?_
  simpa [shift_iterate_apply] using hn

/-- Starting from `πstar[|S]`, almost every path visits `S` frequently as `n → ∞`. -/
theorem ae_frequently_mem_cond_of_invariant {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar,
      ∃ᶠ n in Filter.atTop, ω n ∈ S := by
  rw [markovChainLaw_cond _ Pstar hS]
  have h0 : ∀ᵐ ω ∂(markovChainLaw (πstar : Measure Sstar) Pstar)[|{ω : ℕ → Sstar | ω 0 ∈ S}],
      ω 0 ∈ S := ae_cond_mem ((measurable_pi_apply 0) hS)
  filter_upwards [cond_absolutelyContinuous (ae_frequently_mem_of_invariant hinv hS), h0] with
    ω hω hω0
  exact hω hω0

/-- Starting from `πstar[|S]`, almost every path visits `S` at infinitely many times `n`. -/
theorem ae_infinite_mem_cond_of_invariant {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar,
      {n : ℕ | ω n ∈ S}.Infinite := by
  filter_upwards [ae_frequently_mem_cond_of_invariant hinv hS] with ω hω
  exact Nat.frequently_atTop_iff_infinite.mp hω

/-- Starting from the pushforward of `condProbOnSubset πstar hS hπS`, almost every path visits
`S` at infinitely many times. -/
theorem ae_infinite_mem_map_coe_condProbOnSubset {Pstar : Kernel Sstar Sstar}
    [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar)) {S : Set Sstar} (hS : MeasurableSet S)
    (hπS : 0 < (πstar : Measure Sstar) S) :
    ∀ᵐ ω ∂markovChainLaw ((condProbOnSubset πstar hS hπS : Measure S).map Subtype.val) Pstar,
      {n : ℕ | ω n ∈ S}.Infinite := by
  rw [map_coe_condProbOnSubset πstar hS hπS]
  exact ae_infinite_mem_cond_of_invariant hinv hS

end PoincareRecurrence

section ReturnTimesAndEmbeddedChain

variable {Sstar : Type*}

/-- Successive return times `T_m` of a path `ω : ℕ → Sstar` to a set `S`, with `T₀ = 0` and
`T_{m+1} = inf {n > T_m : ω n ∈ S}` (taking `⊤` if no further visit exists). -/
noncomputable def returnVisitTime (S : Set Sstar) : ℕ → (ℕ → Sstar) → WithTop ℕ
  | 0, _ => 0
  | m + 1, ω =>
    match returnVisitTime S m ω with
    | ⊤ => ⊤
    | (k : ℕ) => hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S (k + 1) ω

/-- At step `0`, `returnVisitTime S 0 ω = 0`. -/
@[simp]
theorem returnVisitTime_zero (S : Set Sstar) (ω : ℕ → Sstar) :
    returnVisitTime S 0 ω = 0 := rfl

/-- At step `1`, `returnVisitTime S 1 ω` is the first hitting time of `S` from time `1`. -/
@[simp]
theorem returnVisitTime_one (S : Set Sstar) (ω : ℕ → Sstar) :
    returnVisitTime S 1 ω = hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S 1 ω := rfl

/-- Unfolding `returnVisitTime S (m + 1)` when `returnVisitTime S m ω = k`. -/
theorem returnVisitTime_succ_of_eq_coe (S : Set Sstar) {m k : ℕ} {ω : ℕ → Sstar}
    (h : returnVisitTime S m ω = k) :
    returnVisitTime S (m + 1) ω = hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S (k + 1) ω := by
  change (match returnVisitTime S m ω with
    | ⊤ => ⊤
    | (j : ℕ) => hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S (j + 1) ω) = _
  rw [h]; rfl

/-- Unfolding `returnVisitTime S (m + 1)` when `returnVisitTime S m ω ≠ ⊤`. -/
theorem returnVisitTime_succ_of_ne_top (S : Set Sstar) {m : ℕ} {ω : ℕ → Sstar}
    (h : returnVisitTime S m ω ≠ ⊤) :
    returnVisitTime S (m + 1) ω =
      hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S ((returnVisitTime S m ω).untopA + 1) ω := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
  have h1 : returnVisitTime S m ω = k := hk.symm
  rw [returnVisitTime_succ_of_eq_coe S h1, h1]; rfl

/-- When `returnVisitTime S m ω = ⊤`, all subsequent return times are also `⊤`. -/
@[simp]
theorem returnVisitTime_succ_of_eq_top (S : Set Sstar) {m : ℕ} {ω : ℕ → Sstar}
    (h : returnVisitTime S m ω = ⊤) :
    returnVisitTime S (m + 1) ω = ⊤ := by
  change (match returnVisitTime S m ω with
    | ⊤ => ⊤
    | (j : ℕ) => hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S (j + 1) ω) = ⊤
  rw [h]

/-- If `T_m ω < ⊤`, then `T_m ω < T_{m+1} ω`. -/
theorem returnVisitTime_lt_succ (S : Set Sstar) {m : ℕ} {ω : ℕ → Sstar}
    (h : returnVisitTime S m ω ≠ ⊤) :
    returnVisitTime S m ω < returnVisitTime S (m + 1) ω := by
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
  have h1 : returnVisitTime S m ω = k := hk.symm
  rw [returnVisitTime_succ_of_eq_coe S h1, h1]
  have hle : ((k + 1 : ℕ) : WithTop ℕ) ≤
      hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S (k + 1) ω := le_hittingAfter ω
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) hle

/-- Successive return times are monotone in the visit index `m`. -/
theorem returnVisitTime_mono (S : Set Sstar) (ω : ℕ → Sstar) :
    Monotone (fun m ↦ returnVisitTime S m ω) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  by_cases h : returnVisitTime S m ω = ⊤
  · rw [returnVisitTime_succ_of_eq_top S h, h]
  · exact (returnVisitTime_lt_succ S h).le

/-- When `T_{m+1} ω < ⊤`, the chain lies in `S` at time `T_{m+1} ω`. -/
theorem returnVisitTime_succ_mem_of_ne_top (S : Set Sstar) {m : ℕ} {ω : ℕ → Sstar}
    (h : returnVisitTime S (m + 1) ω ≠ ⊤) :
    ω ((returnVisitTime S (m + 1) ω).untopA) ∈ S := by
  have hm : returnVisitTime S m ω ≠ ⊤ := fun ht ↦ h (returnVisitTime_succ_of_eq_top S ht)
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hm
  have heq := returnVisitTime_succ_of_eq_coe S hk.symm
  rw [heq] at h ⊢
  exact hittingAfter_mem_set_of_ne_top h

/-- If `ω 0 ∈ S` and `T_m ω < ⊤`, then `ω (T_m ω) ∈ S`. -/
theorem returnVisitTime_mem_of_ne_top (S : Set Sstar) {m : ℕ} {ω : ℕ → Sstar}
    (h0 : ω 0 ∈ S) (h : returnVisitTime S m ω ≠ ⊤) :
    ω ((returnVisitTime S m ω).untopA) ∈ S := by
  cases m with
  | zero => simpa using h0
  | succ m => exact returnVisitTime_succ_mem_of_ne_top S h

/-- A path returning to `S` frequently has all successive return times finite. -/
theorem returnVisitTime_ne_top_of_frequently (S : Set Sstar) {ω : ℕ → Sstar}
    (h : ∃ᶠ n in Filter.atTop, ω n ∈ S) (m : ℕ) :
    returnVisitTime S m ω ≠ ⊤ := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp ih
    rw [returnVisitTime_succ_of_eq_coe S hk.symm]
    obtain ⟨n, hn, hns⟩ := (Filter.frequently_atTop.mp h) (k + 1)
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (hittingAfter_le_of_mem hn hns)

/-- The embedded process `X_m(ω) = Y_{T_m}(ω)` on `↥S`, taking a fallback value `x₀ : S` on the
null event where `T_m = ∞` or the stopped state falls outside `S`. -/
noncomputable def embeddedChain (S : Set Sstar) (x₀ : S) (m : ℕ) (ω : ℕ → Sstar) : S :=
  let t := returnVisitTime S m ω
  @dite _ (t ≠ ⊤ ∧ ω t.untopA ∈ S) (Classical.propDecidable _)
    (fun h ↦ ⟨ω t.untopA, h.2⟩) (fun _ ↦ x₀)

/-- Coercing `embeddedChain` to `Sstar` gives `ω (T_m ω)` whenever `T_m ω ≠ ⊤` and
`ω (T_m ω) ∈ S`. -/
theorem coe_embeddedChain_of_mem {S : Set Sstar} (x₀ : S) {m : ℕ} {ω : ℕ → Sstar}
    (ht : returnVisitTime S m ω ≠ ⊤) (hmem : ω ((returnVisitTime S m ω).untopA) ∈ S) :
    (embeddedChain S x₀ m ω : Sstar) = ω ((returnVisitTime S m ω).untopA) := by
  simp [embeddedChain, ht, hmem]

/-- When `T_m ω ≠ ⊤` and `ω 0 ∈ S`, `embeddedChain S x₀ m ω` equals `ω (T_m ω)`. -/
theorem coe_embeddedChain_of_ne_top {S : Set Sstar} (x₀ : S) {m : ℕ} {ω : ℕ → Sstar}
    (h0 : ω 0 ∈ S) (ht : returnVisitTime S m ω ≠ ⊤) :
    (embeddedChain S x₀ m ω : Sstar) = ω ((returnVisitTime S m ω).untopA) :=
  coe_embeddedChain_of_mem x₀ ht (returnVisitTime_mem_of_ne_top S h0 ht)

section MeasurabilityAndStopping

variable [MeasurableSpace Sstar]

/-- Every successive return time `T_m` is a stopping time of the natural filtration
`Filtration.piLE`. -/
theorem isStoppingTime_returnVisitTime {S : Set Sstar} (hS : MeasurableSet S) (m : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Sstar)) (returnVisitTime S m) := by
  induction m with
  | zero => exact isStoppingTime_const _ 0
  | succ m ih =>
    intro i
    have hset :
        {ω : ℕ → Sstar | returnVisitTime S (m + 1) ω ≤ (i : WithTop ℕ)} =
          ⋃ k < i,
            {ω | returnVisitTime S m ω = k} ∩
              {ω | hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S (k + 1) ω ≤ (i : WithTop ℕ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
      constructor
      · intro hle
        have htop0 : returnVisitTime S m ω ≠ ⊤ := fun ht ↦
          ne_top_of_le_ne_top WithTop.coe_ne_top hle (returnVisitTime_succ_of_eq_top S ht)
        obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop0
        have hk' : returnVisitTime S m ω = k := hk.symm
        rw [returnVisitTime_succ_of_eq_coe S hk'] at hle
        have hki : ((k + 1 : ℕ) : WithTop ℕ) ≤ WithTop.some i :=
          (le_hittingAfter ω).trans (by rw [← Nat.cast_withTop]; exact hle)
        exact ⟨k, WithTop.coe_le_coe.mp hki, hk', hle⟩
      · rintro ⟨k, _, hk, hle⟩
        rw [returnVisitTime_succ_of_eq_coe S hk]
        exact hle
    change MeasurableSet[Filtration.piLE i]
      {ω : ℕ → Sstar | returnVisitTime S (m + 1) ω ≤ (i : WithTop ℕ)}
    rw [hset]
    refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun hk ↦ ?_
    have hhit :
        IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Sstar))
          (hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S (k + 1)) :=
      Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := k + 1) hS
    exact (Filtration.piLE.mono hk.le _ (ih.measurableSet_eq_of_countable k)).inter (hhit i)

/-- Every successive return time `T_m` is measurable on path space. -/
@[fun_prop]
theorem measurable_returnVisitTime {S : Set Sstar} (hS : MeasurableSet S) (m : ℕ) :
    Measurable (returnVisitTime S m) :=
  (isStoppingTime_returnVisitTime hS m).measurable'

/-- Under `markovChainLaw (πstar[|S]) Pstar`, almost every path has all return times `T_m`
finite. -/
theorem ae_returnVisitTime_ne_top {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) :
    ∀ᵐ ω ∂markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar,
      ∀ m : ℕ, returnVisitTime S m ω ≠ ⊤ := by
  filter_upwards [ae_frequently_mem_cond_of_invariant hinv hS] with ω hω m
  exact returnVisitTime_ne_top_of_frequently S hω m

end MeasurabilityAndStopping

section EmbeddedAndKernels

variable [MeasurableSpace Sstar]

private lemma measurable_embeddedChain_stoppingSpace {S : Set Sstar} (hS : MeasurableSet S)
    (x₀ : S) (m : ℕ) :
    Measurable[(isStoppingTime_returnVisitTime hS m).measurableSpace] (embeddedChain S x₀ m) := by
  classical
  let τ := returnVisitTime S m
  let hτ := isStoppingTime_returnVisitTime hS m
  let Yτ := stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) τ
  have hYτ : Measurable[hτ.measurableSpace] Yτ := Filtration.adapted_piLE.measurable_stoppedValue hτ
  have hE : MeasurableSet[hτ.measurableSpace]
      {ω : ℕ → Sstar | τ ω ≠ ⊤ ∧ ω (τ ω).untopA ∈ S} :=
    (((measurableSet_singleton ⊤).preimage hτ.measurable).compl).inter (hS.preimage hYτ)
  have h_val :
      Measurable[hτ.measurableSpace] (fun ω : ℕ → Sstar ↦ (embeddedChain S x₀ m ω : Sstar)) := by
    intro T hT
    have heq :
        (fun ω : ℕ → Sstar ↦ (embeddedChain S x₀ m ω : Sstar)) ⁻¹' T =
          ({ω : ℕ → Sstar | τ ω ≠ ⊤ ∧ ω (τ ω).untopA ∈ S} ∩ Yτ ⁻¹' T) ∪
            (if (x₀ : Sstar) ∈ T then {ω : ℕ → Sstar | τ ω ≠ ⊤ ∧ ω (τ ω).untopA ∈ S}ᶜ
              else ∅) := by
      ext ω
      by_cases hω : τ ω ≠ ⊤ ∧ ω (τ ω).untopA ∈ S <;> by_cases hx : (x₀ : Sstar) ∈ T <;>
        simp [embeddedChain, τ, Yτ, stoppedValue, hω, hx]
    rw [heq]
    refine (hE.inter (hT.preimage hYτ)).union ?_
    split_ifs
    · exact hE.compl
    · exact @MeasurableSet.empty _ hτ.measurableSpace
  intro T ⟨U, hU, hUT⟩
  rw [← hUT]
  exact h_val hU

/-- For every `m`, `embeddedChain S x₀ m` is measurable into `↥S`. -/
@[fun_prop]
theorem measurable_embeddedChain {S : Set Sstar} (hS : MeasurableSet S) (x₀ : S) (m : ℕ) :
    Measurable (embeddedChain S x₀ m) :=
  (measurable_embeddedChain_stoppingSpace hS x₀ m).mono
    (isStoppingTime_returnVisitTime hS m).measurableSpace_le le_rfl

/-- Subkernel on `↥S` obtained by stopping at `returnVisitTime S 1` restricted to a measurable
path event `E`. -/
noncomputable def stoppedAtReturnOneSubKernel (Pstar : Kernel Sstar Sstar)
    [IsMarkovKernel Pstar] {S : Set Sstar} (hS : MeasurableSet S)
    {E : Set (ℕ → Sstar)} (hE : MeasurableSet E) : Kernel S S where
  toFun x :=
    (((markovChainLaw (Measure.dirac (x : Sstar)) Pstar).restrict E).map
      (stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1))).comap
      (Subtype.val : S → Sstar)
  measurable' := by
    have hstop : Measurable (stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1)) :=
      measurable_stoppedValue_of_countable (fun n ↦ measurable_pi_apply n)
        (measurable_returnVisitTime hS 1)
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    have hBimg : MeasurableSet (Subtype.val '' B) :=
      (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB
    have hfn :
        (fun x : S ↦
          ((((markovChainLaw (Measure.dirac (x : Sstar)) Pstar).restrict E).map
              (stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1))).comap
            (Subtype.val : S → Sstar)) B) =
          fun x : S ↦
            Pstar.markovChainKernel (x : Sstar)
              ((stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1)) ⁻¹'
                (Subtype.val '' B) ∩ E) := by
      funext x
      rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, Measure.map_apply hstop hBimg,
        Measure.restrict_apply (hBimg.preimage hstop), Kernel.markovChainKernel_apply]
    rw [hfn]
    exact (Pstar.markovChainKernel.measurable_coe ((hBimg.preimage hstop).inter hE)).comp
      measurable_subtype_coe

/-- Measurable-set evaluation of `stoppedAtReturnOneSubKernel`. -/
theorem stoppedAtReturnOneSubKernel_apply (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) {E : Set (ℕ → Sstar)} (hE : MeasurableSet E)
    (x : S) {B : Set S} (hB : MeasurableSet B) :
    stoppedAtReturnOneSubKernel Pstar hS hE x B =
      markovChainLaw (Measure.dirac (x : Sstar)) Pstar
        {ω : ℕ → Sstar | ω ∈ E ∧ ω ((returnVisitTime S 1 ω).untopA) ∈ Subtype.val '' B} := by
  have hstop : Measurable (stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1)) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_pi_apply n)
      (measurable_returnVisitTime hS 1)
  have hBimg : MeasurableSet (Subtype.val '' B) :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB
  change ((((markovChainLaw (Measure.dirac (x : Sstar)) Pstar).restrict E).map
    (stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1))).comap
    (Subtype.val : S → Sstar)) B = _
  rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, Measure.map_apply hstop hBimg,
    Measure.restrict_apply (hBimg.preimage hstop)]
  congr 1; ext ω; simp [stoppedValue, and_comm]

/-- Monotonicity of `stoppedAtReturnOneSubKernel` in the restricting path event `E`. -/
theorem stoppedAtReturnOneSubKernel_mono (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) {E₁ E₂ : Set (ℕ → Sstar)}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hsub : E₁ ⊆ E₂) :
    stoppedAtReturnOneSubKernel Pstar hS hE₁ ≤ stoppedAtReturnOneSubKernel Pstar hS hE₂ := by
  have hstop : Measurable (stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1)) :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_pi_apply n)
      (measurable_returnVisitTime hS 1)
  intro x B
  change ((((markovChainLaw (Measure.dirac (x : Sstar)) Pstar).restrict E₁).map
      (stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1))).comap
    (Subtype.val : S → Sstar)) B ≤
    ((((markovChainLaw (Measure.dirac (x : Sstar)) Pstar).restrict E₂).map
      (stoppedValue (fun n (ω : ℕ → Sstar) ↦ ω n) (returnVisitTime S 1))).comap
    (Subtype.val : S → Sstar)) B
  simp_rw [(MeasurableEmbedding.subtype_coe hS).comap_apply]
  exact Measure.map_mono
    (Measure.restrict_mono hsub (le_refl (markovChainLaw (Measure.dirac (x : Sstar)) Pstar)))
    hstop (Subtype.val '' B)

/-- The first-return subkernel `Q(x, B) = ℙ_x(T₁ < ∞, Y_{T₁} ∈ B)` on `↥S`. -/
noncomputable def returnSubKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) : Kernel S S :=
  stoppedAtReturnOneSubKernel Pstar hS
    ((measurableSet_singleton ⊤).compl.preimage (measurable_returnVisitTime hS 1))

/-- Measurable-set evaluation of `returnSubKernel`. -/
theorem returnSubKernel_apply (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) (x : S) {B : Set S} (hB : MeasurableSet B) :
    returnSubKernel Pstar hS x B =
      markovChainLaw (Measure.dirac (x : Sstar)) Pstar
        {ω : ℕ → Sstar |
          returnVisitTime S 1 ω ≠ ⊤ ∧ ω ((returnVisitTime S 1 ω).untopA) ∈ Subtype.val '' B} :=
  stoppedAtReturnOneSubKernel_apply Pstar hS
    ((measurableSet_singleton ⊤).compl.preimage (measurable_returnVisitTime hS 1)) x hB

/-- Total row mass of `returnSubKernel` is the return probability `ℙ_x(T₁ < ∞)`. -/
theorem returnSubKernel_apply_univ (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) (x : S) :
    returnSubKernel Pstar hS x Set.univ =
      markovChainLaw (Measure.dirac (x : Sstar)) Pstar
        {ω : ℕ → Sstar | returnVisitTime S 1 ω ≠ ⊤} := by
  rw [returnSubKernel_apply Pstar hS x .univ]
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Set.image_univ, Subtype.range_coe, and_iff_left_iff_imp]
  exact fun h ↦ returnVisitTime_succ_mem_of_ne_top S h

/-- The first-return kernel `returnSubKernel` is substochastic. -/
theorem isSubMarkov_returnSubKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) :
    IsSubMarkov (returnSubKernel Pstar hS) := fun x ↦ by
  rw [returnSubKernel_apply_univ]; exact prob_le_one

/-- Completion of `returnSubKernel` into a Markov kernel on `S` using a fallback probability
measure `ρ` on rows where `Q(x, S) < 1`. -/
noncomputable def inducedMarkovKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) (ρ : ProbabilityMeasure S) : Kernel S S where
  toFun x :=
    returnSubKernel Pstar hS x + (1 - returnSubKernel Pstar hS x Set.univ) • (ρ : Measure S)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp_rw [add_apply, smul_apply, smul_eq_mul]
    exact ((returnSubKernel Pstar hS).measurable_coe hB).add
      ((measurable_const.sub ((returnSubKernel Pstar hS).measurable_coe .univ)).mul
        measurable_const)

/-- Evaluation of `inducedMarkovKernel` on a row `x`. -/
theorem inducedMarkovKernel_apply (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) (ρ : ProbabilityMeasure S) (x : S) :
    inducedMarkovKernel Pstar hS ρ x =
      returnSubKernel Pstar hS x + (1 - returnSubKernel Pstar hS x Set.univ) • (ρ : Measure S) :=
  rfl

/-- `inducedMarkovKernel` is a Markov kernel on `S`. -/
instance isMarkovKernel_inducedMarkovKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) (ρ : ProbabilityMeasure S) :
    IsMarkovKernel (inducedMarkovKernel Pstar hS ρ) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [inducedMarkovKernel_apply, add_apply, smul_apply, smul_eq_mul,
    measure_univ (μ := (ρ : Measure S)), mul_one]
  exact add_tsub_cancel_of_le (isSubMarkov_returnSubKernel Pstar hS x)

/-- `inducedMarkovKernel` dominates `returnSubKernel`. -/
theorem returnSubKernel_le_inducedMarkovKernel (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) (ρ : ProbabilityMeasure S) :
    returnSubKernel Pstar hS ≤ inducedMarkovKernel Pstar hS ρ :=
  fun _ _ ↦ le_self_add

/-- Wherever `returnSubKernel` has mass `1`, `inducedMarkovKernel` agrees with it. -/
theorem inducedMarkovKernel_apply_of_eq_one (Pstar : Kernel Sstar Sstar) [IsMarkovKernel Pstar]
    {S : Set Sstar} (hS : MeasurableSet S) (ρ : ProbabilityMeasure S) {x : S}
    (hx : returnSubKernel Pstar hS x Set.univ = 1) :
    inducedMarkovKernel Pstar hS ρ x = returnSubKernel Pstar hS x := by
  rw [inducedMarkovKernel_apply, hx, tsub_self, zero_smul, add_zero]

omit [MeasurableSpace Sstar] in
private theorem returnVisitTime_one_eq_coe_succ_iff {S : Set Sstar} {k : ℕ} {ω : ℕ → Sstar} :
    returnVisitTime S 1 ω = ((k + 1 : ℕ) : WithTop ℕ) ↔
      (∀ j, 1 ≤ j → j ≤ k → ω j ∉ S) ∧ ω (k + 1) ∈ S := by
  rw [returnVisitTime_one]
  constructor
  · intro h
    refine ⟨fun j hj1 hjk ↦ ?_, ?_⟩
    · refine notMem_of_lt_hittingAfter (u := fun n (x : ℕ → Sstar) ↦ x n) (n := 1) ?_ hj1
      rw [h]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_of_le hjk)
    · have hne : hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S 1 ω ≠ ⊤ := by simp [h]
      have huntop : (hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S 1 ω).untopA = k + 1 := by
        rw [h]; rfl
      simpa [huntop] using hittingAfter_mem_set_of_ne_top hne
  · rintro ⟨hnot, hmem⟩
    refine le_antisymm (hittingAfter_le_of_mem (Nat.le_add_left 1 k) hmem) ?_
    by_contra hlt
    rw [not_le, Nat.cast_withTop, hittingAfter_lt_iff] at hlt
    obtain ⟨j, ⟨hj1, hjk⟩, hjs⟩ := hlt
    exact hnot j hj1 (Nat.lt_succ_iff.mp hjk) hjs

/-- The conditional distribution `π = π*[|S]` is left invariant by `returnSubKernel`. -/
theorem returnSubKernel_comp_condProbOnSubset {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) (hπS : 0 < (πstar : Measure Sstar) S) :
    (returnSubKernel Pstar hS) ∘ₘ (condProbOnSubset πstar hS hπS : Measure S) =
      (condProbOnSubset πstar hS hπS : Measure S) := by
  classical
  let π : Measure S := (condProbOnSubset πstar hS hπS : Measure S)
  let μ : Measure (ℕ → Sstar) := markovChainLaw (πstar : Measure Sstar) Pstar
  have hmp : MeasurePreserving (shift Sstar) μ μ :=
    hinv.measurePreserving_shift_markovChainLaw
  ext B hB
  let B' : Set Sstar := Subtype.val '' B
  have hB' : MeasurableSet B' :=
    (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB
  have hB'S : B' ⊆ S := Subtype.coe_image_subset S B
  let E : ℕ → Set (ℕ → Sstar) := fun k ↦
    {ω : ℕ → Sstar | (∀ j, 1 ≤ j → j ≤ k → ω j ∉ S) ∧ ω (k + 1) ∈ B'}
  have hE_meas : ∀ k : ℕ, MeasurableSet (E k) := fun k ↦ by
    have h1 : MeasurableSet {ω : ℕ → Sstar | ∀ j, 1 ≤ j → j ≤ k → ω j ∉ S} := by
      have : {ω : ℕ → Sstar | ∀ j, 1 ≤ j → j ≤ k → ω j ∉ S} =
          ⋂ j ∈ Finset.Icc 1 k, (fun ω : ℕ → Sstar ↦ ω j) ⁻¹' Sᶜ := by ext ω; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ ↦ hS.compl.preimage (measurable_pi_apply j)
    exact h1.inter (hB'.preimage (measurable_pi_apply (k + 1)))
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact Set.disjoint_left.mpr fun ω hm hn ↦ hn.1 (m + 1) (Nat.le_add_left 1 m) hlt (hB'S hm.2)
    · exact (hmn rfl).elim
    · exact Set.disjoint_left.mpr fun ω hm hn ↦ hm.1 (n + 1) (Nat.le_add_left 1 n) hlt (hB'S hn.2)
  have hU_eq :
      {ω : ℕ → Sstar |
          returnVisitTime S 1 ω ≠ ⊤ ∧ ω ((returnVisitTime S 1 ω).untopA) ∈ B'} =
        ⋃ k : ℕ, E k := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, E]
    constructor
    · rintro ⟨hne, hmem⟩
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
      have hr1 : 1 ≤ r :=
        WithTop.coe_le_coe.mp (hr ▸ le_hittingAfter (u := fun n (x : ℕ → Sstar) ↦ x n) (s := S)
          (n := 1) ω)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr1
      have hT : returnVisitTime S 1 ω = ((k + 1 : ℕ) : WithTop ℕ) := hr.symm
      have huntop : (returnVisitTime S 1 ω).untopA = k + 1 := by rw [hT]; rfl
      rw [huntop] at hmem
      exact ⟨k, (returnVisitTime_one_eq_coe_succ_iff.mp hT).1, hmem⟩
    · rintro ⟨k, hnot, hmem⟩
      have hT : returnVisitTime S 1 ω = ((k + 1 : ℕ) : WithTop ℕ) :=
        returnVisitTime_one_eq_coe_succ_iff.mpr ⟨hnot, hB'S hmem⟩
      have huntop : (returnVisitTime S 1 ω).untopA = k + 1 := by rw [hT]; rfl
      refine ⟨?_, by rwa [huntop]⟩
      intro ht; rw [hT] at ht; exact WithTop.natCast_ne_top _ ht
  have h_comp_eq :
      ((returnSubKernel Pstar hS) ∘ₘ π) B =
        ∑' k : ℕ, markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar (E k) := by
    rw [Measure.bind_apply hB (Kernel.aemeasurable _)]
    have h_row : ∀ x : S,
        returnSubKernel Pstar hS x B =
          ∑' k : ℕ, Pstar.markovChainKernel (x : Sstar) (E k) := fun x ↦ by
      simp_rw [Kernel.markovChainKernel_apply]
      rw [returnSubKernel_apply Pstar hS x hB, hU_eq, measure_iUnion hE_disj hE_meas]
    rw [lintegral_congr h_row,
      lintegral_tsum (f := fun k (a : S) ↦ Pstar.markovChainKernel (a : Sstar) (E k)) (fun k ↦
        ((Pstar.markovChainKernel.measurable_coe (hE_meas k)).comp
          measurable_subtype_coe).aemeasurable)]
    congr 1; funext k
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply (hE_meas k) (Kernel.aemeasurable _),
      ← map_coe_condProbOnSubset πstar hS hπS,
      MeasureTheory.lintegral_map (Pstar.markovChainKernel.measurable_coe (hE_meas k))
        measurable_subtype_coe]
  let C : ℕ → Set (ℕ → Sstar) := fun k ↦ {ω : ℕ → Sstar | ω 0 ∈ S} ∩ E k
  let D : ℕ → Set (ℕ → Sstar) := fun k ↦ {ω : ℕ → Sstar | (∀ j ≤ k, ω j ∉ S) ∧ ω (k + 1) ∈ B'}
  have hD_meas : ∀ k, MeasurableSet (D k) := fun k ↦ by
    have h1 : MeasurableSet {ω : ℕ → Sstar | ∀ j ≤ k, ω j ∉ S} := by
      have : {ω : ℕ → Sstar | ∀ j ≤ k, ω j ∉ S} =
          ⋂ j ∈ Finset.range (k + 1), (fun ω : ℕ → Sstar ↦ ω j) ⁻¹' Sᶜ := by ext ω; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun j _ ↦ hS.compl.preimage (measurable_pi_apply j)
    exact h1.inter (hB'.preimage (measurable_pi_apply (k + 1)))
  have hD_disj : Pairwise (Function.onFun Disjoint D) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · exact Set.disjoint_left.mpr fun ω hm hn ↦ hn.1 (m + 1) hlt (hB'S hm.2)
    · exact (hmn rfl).elim
    · exact Set.disjoint_left.mpr fun ω hm hn ↦ hm.1 (n + 1) hlt (hB'S hn.2)
  have hshift_D : ∀ k : ℕ, shift Sstar ⁻¹' D k = C (k + 1) ∪ D (k + 1) := fun k ↦ by
    ext ω
    simp only [Set.mem_preimage, shift_apply, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, C, D, E]
    by_cases h0 : ω 0 ∈ S
    · constructor
      · rintro ⟨hnot, hmem⟩
        refine Or.inl ⟨h0, fun j hj1 hjk ↦ ?_, hmem⟩
        obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj1
        simpa [Nat.add_comm] using hnot j' (Nat.succ_le_succ_iff.mp hjk)
      · rintro (⟨_, hnot, hmem⟩ | ⟨hnot, _⟩)
        · exact ⟨fun j hj ↦ hnot (j + 1) (Nat.le_add_left 1 j) (Nat.succ_le_succ hj), hmem⟩
        · exact absurd h0 (hnot 0 (Nat.zero_le _))
    · constructor
      · rintro ⟨hnot, hmem⟩
        refine Or.inr ⟨fun j hj ↦ ?_, hmem⟩
        cases j with
        | zero => exact h0
        | succ j' => exact hnot j' (Nat.succ_le_succ_iff.mp hj)
      · rintro (⟨h0', _⟩ | ⟨hnot, hmem⟩)
        · exact absurd h0' h0
        · exact ⟨fun j hj ↦ hnot (j + 1) (Nat.succ_le_succ hj), hmem⟩
  have hD_step : ∀ k : ℕ, μ (D k) = μ (C (k + 1)) + μ (D (k + 1)) := fun k ↦ by
    have hCD : Disjoint (C (k + 1)) (D (k + 1)) :=
      Set.disjoint_left.mpr fun ω hC hD ↦ hD.1 0 (Nat.zero_le _) hC.1
    rw [← hmp.measure_preimage (hD_meas k).nullMeasurableSet, hshift_D k,
      measure_union hCD (hD_meas (k + 1))]
  have h0_step : μ (C 0) + μ (D 0) = (πstar : Measure Sstar) B' := by
    have hU0 : C 0 ∪ D 0 = shift Sstar ⁻¹' ((fun ω : ℕ → Sstar ↦ ω 0) ⁻¹' B') := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
        shift_apply, C, D, E]
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases h0 : ω 0 ∈ S
        · exact Or.inl ⟨h0, fun j hj1 hj0 ↦ by omega, h⟩
        · exact Or.inr ⟨fun j hj ↦ by obtain rfl : j = 0 := Nat.le_zero.mp hj; exact h0, h⟩
    have hCD0 : Disjoint (C 0) (D 0) :=
      Set.disjoint_left.mpr fun ω hC hD ↦ hD.1 0 (Nat.zero_le _) hC.1
    rw [← measure_union hCD0 (hD_meas 0), hU0,
      hmp.measure_preimage ((measurable_pi_apply 0) hB').nullMeasurableSet,
      ← Measure.map_apply (measurable_pi_apply 0) hB', markovChainLaw_map_eval_zero]
  have h_tel : ∀ N : ℕ,
      (∑ k ∈ Finset.range (N + 1), μ (C k)) + μ (D N) = (πstar : Measure Sstar) B' := by
    intro N; induction N with
    | zero => simpa using h0_step
    | succ N ih => rw [Finset.sum_range_succ, add_assoc, ← hD_step N, ih]
  have hD_tsum : ∑' N : ℕ, μ (D N) < ⊤ := by
    rw [← measure_iUnion hD_disj hD_meas]; exact measure_lt_top _ _
  have hC_sum : ∑' k : ℕ, μ (C k) = (πstar : Measure Sstar) B' := by
    have hlim := ((ENNReal.tendsto_nat_tsum (fun k ↦ μ (C k))).comp
      (tendsto_add_atTop_nat 1)).add (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hD_tsum.ne)
    have hlim' : Tendsto (fun _ : ℕ ↦ (πstar : Measure Sstar) B') atTop
        (𝓝 ((∑' k : ℕ, μ (C k)) + 0)) :=
      hlim.congr fun N ↦ by simpa [Function.comp_apply] using h_tel N
    rw [add_zero] at hlim'
    exact tendsto_nhds_unique hlim' tendsto_const_nhds
  have hS_ne_zero : (πstar : Measure Sstar) S ≠ 0 := hπS.ne'
  have hS_ne_top : (πstar : Measure Sstar) S ≠ ⊤ := measure_ne_top _ _
  have h_mul : (πstar : Measure Sstar) S * ((returnSubKernel Pstar hS) ∘ₘ π) B =
      (πstar : Measure Sstar) S * π B := by
    rw [h_comp_eq, ← ENNReal.tsum_mul_left]
    have hC_term : ∀ k : ℕ,
        (πstar : Measure Sstar) S * markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar (E k) =
          μ (C k) := fun k ↦ by
      have h0_eq : {ω : ℕ → Sstar | ω 0 ∈ S} = (fun ω : ℕ → Sstar ↦ ω 0) ⁻¹' S := rfl
      rw [markovChainLaw_cond _ Pstar hS, h0_eq,
        ProbabilityTheory.cond_apply ((measurable_pi_apply 0) hS) μ (E k)]
      have hμS : μ ((fun ω : ℕ → Sstar ↦ ω 0) ⁻¹' S) = (πstar : Measure Sstar) S := by
        have hmap := congrArg (fun m : Measure Sstar ↦ m S)
          (markovChainLaw_map_eval_zero (πstar : Measure Sstar) Pstar)
        rwa [Measure.map_apply (measurable_pi_apply 0) hS] at hmap
      rw [hμS, ← mul_assoc, ENNReal.mul_inv_cancel hS_ne_zero hS_ne_top, one_mul]
      rfl
    simp_rw [hC_term, hC_sum]
    dsimp only [π]
    rw [coe_condProbOnSubset, condMeasureOnSubset_apply hS, ← mul_assoc,
      ENNReal.mul_inv_cancel hS_ne_zero hS_ne_top, one_mul]
  exact (ENNReal.mul_right_inj hS_ne_zero hS_ne_top).mp h_mul

/-- Under `π = condProbOnSubset πstar hS hπS`, the return subkernel has row mass `1`
`π`-almost everywhere. -/
theorem ae_returnSubKernel_apply_univ_eq_one {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) (hπS : 0 < (πstar : Measure Sstar) S) :
    ∀ᵐ x ∂(condProbOnSubset πstar hS hπS : Measure S),
      returnSubKernel Pstar hS x Set.univ = 1 := by
  let π : Measure S := (condProbOnSubset πstar hS hπS : Measure S)
  have h1 : ∫⁻ x, returnSubKernel Pstar hS x Set.univ ∂π = 1 := by
    rw [← Measure.bind_apply .univ (Kernel.aemeasurable _),
      returnSubKernel_comp_condProbOnSubset hinv hS hπS, measure_univ]
  have hle : (fun x : S ↦ returnSubKernel Pstar hS x Set.univ) ≤ fun _ ↦ (1 : ℝ≥0∞) :=
    isSubMarkov_returnSubKernel Pstar hS
  have hsub : ∫⁻ x, (1 - returnSubKernel Pstar hS x Set.univ) ∂π = 0 := by
    rw [lintegral_sub ((returnSubKernel Pstar hS).measurable_coe .univ)
      (by rw [h1]; exact ENNReal.one_ne_top) (ae_of_all _ hle), lintegral_one, h1,
      measure_univ, tsub_self]
  have hae : (fun x : S ↦ 1 - returnSubKernel Pstar hS x Set.univ) =ᵐ[π] 0 :=
    (lintegral_eq_zero_iff
      (measurable_const.sub ((returnSubKernel Pstar hS).measurable_coe .univ))).1 hsub
  filter_upwards [hae] with x hx
  exact le_antisymm (hle x) (tsub_eq_zero_iff_le.mp hx)

/-- Any kernel `P : Kernel S S` agreeing with `returnSubKernel Pstar hS` wherever the return
probability equals `1` agrees with `returnSubKernel Pstar hS` `π`-almost everywhere. -/
theorem ae_agrees_returnSubKernel_of_eq_on_full_return {Pstar : Kernel Sstar Sstar}
    [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar)) {S : Set Sstar} (hS : MeasurableSet S)
    (hπS : 0 < (πstar : Measure Sstar) S) {P : Kernel S S}
    (hP : ∀ x : S, returnSubKernel Pstar hS x Set.univ = 1 →
      P x = returnSubKernel Pstar hS x) :
    ∀ᵐ x ∂(condProbOnSubset πstar hS hπS : Measure S),
      P x = returnSubKernel Pstar hS x :=
  (ae_returnSubKernel_apply_univ_eq_one hinv hS hπS).mono hP

/-- Any Markov kernel `P : Kernel S S` agreeing `π`-a.e. with `returnSubKernel Pstar hS`
leaves `π` invariant. -/
theorem invariant_condProbOnSubset_of_agrees {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) (hπS : 0 < (πstar : Measure Sstar) S)
    {P : Kernel S S}
    (hP_eq : ∀ᵐ x ∂(condProbOnSubset πstar hS hπS : Measure S),
      P x = returnSubKernel Pstar hS x) :
    P.Invariant (condProbOnSubset πstar hS hπS : Measure S) := by
  change P ∘ₘ (condProbOnSubset πstar hS hπS : Measure S) =
    (condProbOnSubset πstar hS hπS : Measure S)
  ext B hB
  rw [Measure.bind_apply hB P.aemeasurable,
    lintegral_congr_ae (hP_eq.mono fun x hx ↦ by rw [hx]),
    ← Measure.bind_apply hB (Kernel.aemeasurable _),
    returnSubKernel_comp_condProbOnSubset hinv hS hπS]

/-- In particular, `inducedMarkovKernel` leaves `π` invariant. -/
theorem invariant_condProbOnSubset_inducedMarkovKernel {Pstar : Kernel Sstar Sstar}
    [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar)) {S : Set Sstar} (hS : MeasurableSet S)
    (hπS : 0 < (πstar : Measure Sstar) S) (ρ : ProbabilityMeasure S) :
    (inducedMarkovKernel Pstar hS ρ).Invariant (condProbOnSubset πstar hS hπS : Measure S) :=
  invariant_condProbOnSubset_of_agrees hinv hS hπS
    ((ae_returnSubKernel_apply_univ_eq_one hinv hS hπS).mono fun _ hx ↦
      inducedMarkovKernel_apply_of_eq_one Pstar hS ρ hx)

omit [MeasurableSpace Sstar] in
private lemma returnVisitTime_succ_eq_add_hittingAfter_shift {S : Set Sstar} {m k : ℕ}
    {ω : ℕ → Sstar} (hk : returnVisitTime S m ω = k) :
    returnVisitTime S (m + 1) ω =
      (k : WithTop ℕ) + hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S 1 ((shift Sstar)^[k] ω) := by
  rw [returnVisitTime_succ_of_eq_coe S hk]
  apply WithTop.eq_of_forall_le_coe_iff
  intro n
  rw [Nat.cast_withTop, hittingAfter_le_iff]
  constructor
  · rintro ⟨j, ⟨hj1, hjn⟩, hjs⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    have hhit : hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S 1 ((shift Sstar)^[k] ω) ≤
        ((n - k : ℕ) : WithTop ℕ) := by
      rw [Nat.cast_withTop, hittingAfter_le_iff]
      refine ⟨r + 1, ⟨Nat.le_add_left 1 r, by omega⟩, ?_⟩
      simpa [shift_iterate_apply, Nat.add_assoc, Nat.add_comm k 1] using hjs
    have hk_le : (k : WithTop ℕ) + ((n - k : ℕ) : WithTop ℕ) = (n : WithTop ℕ) := by
      norm_cast; omega
    exact (add_le_add_right hhit _).trans_eq hk_le
  · intro h
    cases ht : hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S 1 ((shift Sstar)^[k] ω) with
    | top =>
      rw [ht, WithTop.add_top] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top n))
    | coe t =>
      have hkt : k + t ≤ n := by
        rw [ht] at h
        exact WithTop.coe_le_coe.mp (by simpa [← WithTop.coe_add] using h)
      have hle : hittingAfter (fun n (x : ℕ → Sstar) ↦ x n) S 1 ((shift Sstar)^[k] ω) ≤
          WithTop.some t := le_of_eq ht
      rw [hittingAfter_le_iff] at hle
      obtain ⟨r, ⟨hr1, hrt⟩, hrs⟩ := hle
      refine ⟨r + k, ⟨by omega, by omega⟩, ?_⟩
      simpa [shift_iterate_apply] using hrs

omit [MeasurableSpace Sstar] in
private lemma embeddedChain_succ_eq_one_shift {S : Set Sstar} (x₀ : S) {m k : ℕ} {ω : ℕ → Sstar}
    (hk : returnVisitTime S m ω = k) :
    embeddedChain S x₀ (m + 1) ω = embeddedChain S x₀ 1 ((shift Sstar)^[k] ω) := by
  have hTnext := returnVisitTime_succ_eq_add_hittingAfter_shift hk
  by_cases h1 : returnVisitTime S 1 ((shift Sstar)^[k] ω) = ⊤
  · have h2 : returnVisitTime S (m + 1) ω = ⊤ := by
      rw [hTnext, ← returnVisitTime_one, h1, WithTop.add_top]
    simp [embeddedChain, h1, h2]
  · have h2 : returnVisitTime S (m + 1) ω ≠ ⊤ := by
      rw [hTnext, ← returnVisitTime_one]
      exact WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, h1⟩
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp h1
    have h2' : returnVisitTime S (m + 1) ω = WithTop.some (k + r) := by
      rw [hTnext, ← returnVisitTime_one, ← hr]; rfl
    have huntop :
        (returnVisitTime S (m + 1) ω).untopA =
          k + (returnVisitTime S 1 ((shift Sstar)^[k] ω)).untopA := by
      rw [h2', ← hr]; rfl
    apply Subtype.ext
    rw [coe_embeddedChain_of_mem x₀ h2 (returnVisitTime_succ_mem_of_ne_top S h2),
      coe_embeddedChain_of_mem x₀ h1 (returnVisitTime_succ_mem_of_ne_top S h1),
      huntop, shift_iterate_apply, Nat.add_comm]

private lemma hasLaw_embeddedChain_step {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) (hπS : 0 < (πstar : Measure Sstar) S)
    (x₀ : S) {P : Kernel S S} [IsMarkovKernel P]
    (hP_eq : ∀ᵐ x ∂(condProbOnSubset πstar hS hπS : Measure S),
      P x = returnSubKernel Pstar hS x)
    (m : ℕ)
    (hm_law :
      (markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar).map (embeddedChain S x₀ m) =
        (condProbOnSubset πstar hS hπS : Measure S)) :
    (markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar).map
        (fun ω ↦ ((fun i : Fin (m + 1) ↦ embeddedChain S x₀ i.1 ω),
          embeddedChain S x₀ (m + 1) ω)) =
      prefixLaw (markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar)
          (embeddedChain S x₀) (m + 1) ⊗ₘ
        P.comap (fun w : Fin (m + 1) → S ↦ w (Fin.last m))
          (measurable_pi_apply (Fin.last m)) := by
  let μ : Measure (ℕ → Sstar) := markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar
  let X : ℕ → (ℕ → Sstar) → S := fun k ω ↦ embeddedChain S x₀ k ω
  have : IsProbabilityMeasure ((πstar : Measure Sstar)[|S]) := cond_isProbabilityMeasure hπS.ne'
  have hXm : ∀ k, Measurable (X k) := fun k ↦ measurable_embeddedChain hS x₀ k
  have h0_mem : ∀ᵐ ω ∂μ, ω 0 ∈ S := by
    rw [show μ = (markovChainLaw (πstar : Measure Sstar) Pstar)[|{ω : ℕ → Sstar | ω 0 ∈ S}] from
      markovChainLaw_cond _ Pstar hS]
    exact ae_cond_mem ((measurable_pi_apply 0) hS)
  have hT_fin : ∀ᵐ ω ∂μ, ∀ k : ℕ, returnVisitTime S k ω ≠ ⊤ :=
    ae_returnVisitTime_ne_top hinv hS
  refine Measure.ext_prod fun {A C} hA hC ↦ ?_
  rw [prefixLaw_compProd_apply_prod P hXm m hA hC]
  have hpre : Measurable (fun ω (i : Fin (m + 1)) ↦ X i.1 ω) :=
    measurable_pi_iff.2 fun i ↦ hXm i.1
  rw [Measure.map_apply (hpre.prodMk (hXm (m + 1))) (hA.prod hC)]
  let τ := returnVisitTime S m
  have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ Sstar)) τ :=
    isStoppingTime_returnVisitTime hS m
  let E_A : Set (ℕ → Sstar) := (fun ω (i : Fin (m + 1)) ↦ X i.1 ω) ⁻¹' A
  have hE_A : MeasurableSet[hτ.measurableSpace] E_A := by
    have hcomp : Measurable[hτ.measurableSpace] (fun ω (i : Fin (m + 1)) ↦ X i.1 ω) :=
      @measurable_pi_iff _ _ _ hτ.measurableSpace _ _ |>.2 fun i ↦
        (measurable_embeddedChain_stoppingSpace hS x₀ i.1).mono
          (IsStoppingTime.measurableSpace_mono (isStoppingTime_returnVisitTime hS i.1) hτ
            (fun ω ↦ returnVisitTime_mono S ω (Nat.lt_succ_iff.mp i.2))) le_rfl
    exact hA.preimage hcomp
  change μ (E_A ∩ X (m + 1) ⁻¹' C) = _
  have hae_set : E_A ∩ X (m + 1) ⁻¹' C =ᵐ[μ]
      E_A ∩ {ω | τ ω ≠ ⊤} ∩
        stoppedValue (fun n ↦ (shift Sstar)^[n]) τ ⁻¹' (X 1 ⁻¹' C) := by
    filter_upwards [hT_fin] with ω hω
    have hτm : τ ω ≠ ⊤ := hω m
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hτm
    have hk' : τ ω = k := hk.symm
    have huntop : (τ ω).untopA = k := by rw [hk']; rfl
    have hshift_eq : stoppedValue (fun n ↦ (shift Sstar)^[n]) τ ω = (shift Sstar)^[k] ω := by
      simp [stoppedValue, huntop]
    have hX_eq : X (m + 1) ω = X 1 (stoppedValue (fun n ↦ (shift Sstar)^[n]) τ ω) := by
      rw [hshift_eq]; exact embeddedChain_succ_eq_one_shift x₀ hk'
    simp [hτm, hX_eq]
  rw [measure_congr hae_set,
    Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate _ Pstar hτ hE_A ((hXm 1) hC)]
  have hae_Xm : ∀ᵐ ω ∂μ,
      returnSubKernel Pstar hS (X m ω) Set.univ = 1 ∧
        P (X m ω) = returnSubKernel Pstar hS (X m ω) := by
    have hae_row := (ae_returnSubKernel_apply_univ_eq_one hinv hS hπS).and hP_eq
    rw [← hm_law] at hae_row
    exact ae_of_ae_map (hXm m).aemeasurable hae_row
  have h_integrand :
      (fun ω ↦
        markovChainLaw (Measure.dirac (stoppedValue (fun n x ↦ x n) τ ω)) Pstar (X 1 ⁻¹' C))
        =ᵐ[μ] fun ω ↦ P (X m ω) C := by
    filter_upwards [h0_mem, hT_fin, hae_Xm] with ω hω0 hωT ⟨hQ1, hPQ⟩
    have hstopm : stoppedValue (fun n x ↦ x n) τ ω = (X m ω : Sstar) := by
      have hcoe := coe_embeddedChain_of_ne_top x₀ hω0 (hωT m)
      simpa [τ, stoppedValue, X] using hcoe.symm
    rw [hstopm, hPQ]
    have hnull :
        markovChainLaw (Measure.dirac (X m ω : Sstar)) Pstar
          {z : ℕ → Sstar | returnVisitTime S 1 z = ⊤} = 0 := by
      rw [returnSubKernel_apply_univ] at hQ1
      have hset : (returnVisitTime S 1 ⁻¹' {⊤}ᶜ) = {ω : ℕ → Sstar | returnVisitTime S 1 ω ≠ ⊤} :=
        rfl
      have hcompl := prob_compl_eq_one_sub
        (μ := markovChainLaw (Measure.dirac (X m ω : Sstar)) Pstar)
        ((measurableSet_singleton ⊤).compl.preimage (measurable_returnVisitTime hS 1))
      rw [hset, hQ1, tsub_self] at hcompl
      have hc_eq : {z : ℕ → Sstar | returnVisitTime S 1 z = ⊤} =
          {ω : ℕ → Sstar | returnVisitTime S 1 ω ≠ ⊤}ᶜ := by
        ext z; simp
      rwa [hc_eq]
    have hae_z : (X 1 ⁻¹' C : Set (ℕ → Sstar)) =ᵐ[
        markovChainLaw (Measure.dirac (X m ω : Sstar)) Pstar]
        {z : ℕ → Sstar |
          returnVisitTime S 1 z ≠ ⊤ ∧
            z ((returnVisitTime S 1 z).untopA) ∈ Subtype.val '' C} := by
      have hz_ne : ∀ᵐ z ∂markovChainLaw (Measure.dirac (X m ω : Sstar)) Pstar,
          returnVisitTime S 1 z ≠ ⊤ := by simpa [ae_iff] using hnull
      filter_upwards [hz_ne] with z hz
      have hcoe := coe_embeddedChain_of_mem x₀ hz (returnVisitTime_succ_mem_of_ne_top S hz)
      change (embeddedChain S x₀ 1 z ∈ C) ↔
        (returnVisitTime S 1 z ≠ ⊤ ∧ z ((returnVisitTime S 1 z).untopA) ∈ Subtype.val '' C)
      refine ⟨fun hC' ↦ ⟨hz, embeddedChain S x₀ 1 z, hC', hcoe⟩, ?_⟩
      rintro ⟨_, y, hyC, hy⟩
      rwa [show embeddedChain S x₀ 1 z = y from Subtype.ext (hcoe.trans hy.symm)]
    rw [measure_congr hae_z, returnSubKernel_apply Pstar hS (X m ω) hC]
  have hset_ae : (E_A ∩ {ω | τ ω ≠ ⊤} : Set (ℕ → Sstar)) =ᵐ[μ] E_A :=
    inter_eventuallyEqSet_left.2 (hT_fin.mono fun ω hω _ ↦ hω m)
  rw [setLIntegral_congr hset_ae]
  exact setLIntegral_congr_fun_ae (hpre hA) (h_integrand.mono fun ω hω _ ↦ hω)

/-- **Embedded Markov chain theorem**: started from `Y_0 ~ π = π*[|S]`, the embedded process
`X_m = Y_{T_m}` is a Markov chain on `↥S` with initial distribution `π` and transition kernel `P`
for any Markov kernel `P` agreeing `π`-a.e. with `returnSubKernel Pstar hS`. -/
theorem hasLaw_embeddedChain_of_agrees {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar]
    {πstar : ProbabilityMeasure Sstar} (hinv : Pstar.Invariant (πstar : Measure Sstar))
    {S : Set Sstar} (hS : MeasurableSet S) (hπS : 0 < (πstar : Measure Sstar) S)
    (x₀ : S) {P : Kernel S S} [IsMarkovKernel P]
    (hP_eq : ∀ᵐ x ∂(condProbOnSubset πstar hS hπS : Measure S),
      P x = returnSubKernel Pstar hS x) :
    HasLaw (fun ω m ↦ embeddedChain S x₀ m ω)
      (markovChainLaw (condProbOnSubset πstar hS hπS : Measure S) P)
      (markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar) := by
  let π : Measure S := (condProbOnSubset πstar hS hπS : Measure S)
  let μ : Measure (ℕ → Sstar) := markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar
  let X : ℕ → (ℕ → Sstar) → S := fun m ω ↦ embeddedChain S x₀ m ω
  have hXm : ∀ m, Measurable (X m) := fun m ↦ measurable_embeddedChain hS x₀ m
  have h0_mem : ∀ᵐ ω ∂μ, ω 0 ∈ S := by
    rw [show μ = (markovChainLaw (πstar : Measure Sstar) Pstar)[|{ω : ℕ → Sstar | ω 0 ∈ S}] from
      markovChainLaw_cond _ Pstar hS]
    exact ae_cond_mem ((measurable_pi_apply 0) hS)
  have hmap0 : μ.map (X 0) = π := by
    ext B hB
    rw [Measure.map_apply (hXm 0) hB]
    have hB' : MeasurableSet (Subtype.val '' B) :=
      (MeasurableEmbedding.subtype_coe hS).measurableSet_image.mpr hB
    have hae : X 0 ⁻¹' B =ᵐ[μ] {ω : ℕ → Sstar | ω 0 ∈ Subtype.val '' B} := by
      filter_upwards [h0_mem] with ω hω
      have hcoe : (embeddedChain S x₀ 0 ω : Sstar) = ω 0 := by
        simpa using coe_embeddedChain_of_ne_top x₀ hω (by simp : returnVisitTime S 0 ω ≠ ⊤)
      change (embeddedChain S x₀ 0 ω ∈ B) ↔ (ω 0 ∈ Subtype.val '' B)
      refine ⟨fun hxB ↦ ⟨embeddedChain S x₀ 0 ω, hxB, hcoe⟩, ?_⟩
      rintro ⟨y, hyB, hy⟩
      rwa [show embeddedChain S x₀ 0 ω = y from Subtype.ext (hcoe.trans hy.symm)]
    rw [measure_congr hae]
    have hmap_eval := congrArg (fun m : Measure Sstar ↦ m (Subtype.val '' B))
      (markovChainLaw_map_eval_zero ((πstar : Measure Sstar)[|S]) Pstar)
    rw [Measure.map_apply (measurable_pi_apply 0) hB', ProbabilityTheory.cond_apply hS,
      Set.inter_eq_right.mpr (Subtype.coe_image_subset S B)] at hmap_eval
    rw [show {ω : ℕ → Sstar | ω 0 ∈ Subtype.val '' B} =
      (fun ω : ℕ → Sstar ↦ ω 0) ⁻¹' (Subtype.val '' B) from rfl, hmap_eval]
    exact (condMeasureOnSubset_apply hS _ B).symm
  have h_ind : ∀ m : ℕ,
      μ.map (X m) = π ∧
        μ.map (fun ω ↦ ((fun i : Fin (m + 1) ↦ X i.1 ω), X (m + 1) ω)) =
          prefixLaw μ X (m + 1) ⊗ₘ
            P.comap (fun w : Fin (m + 1) → S ↦ w (Fin.last m))
              (measurable_pi_apply (Fin.last m)) := by
    intro m; induction m with
    | zero => exact ⟨hmap0, hasLaw_embeddedChain_step hinv hS hπS x₀ hP_eq 0 hmap0⟩
    | succ m ih =>
      have hm_law : μ.map (X (m + 1)) = π := by
        ext C hC
        rw [Measure.map_apply (hXm (m + 1)) hC]
        have hpair := congrArg (fun ρ : Measure ((Fin (m + 1) → S) × S) ↦ ρ (Set.univ ×ˢ C)) ih.2
        rw [Measure.map_apply ((measurable_pi_iff.2 fun i : Fin (m + 1) ↦ hXm i.1).prodMk
              (hXm (m + 1))) (MeasurableSet.univ.prod hC),
          prefixLaw_compProd_apply_prod P hXm m .univ hC] at hpair
        have h_lhs : (fun ω ↦ ((fun i : Fin (m + 1) ↦ X i.1 ω), X (m + 1) ω)) ⁻¹'
            (Set.univ ×ˢ C) = X (m + 1) ⁻¹' C := by ext ω; simp
        have h_rhs : (fun ω (i : Fin (m + 1)) ↦ X i.1 ω) ⁻¹' Set.univ = Set.univ := by
          ext ω; simp
        rw [h_lhs, h_rhs, Measure.restrict_univ] at hpair
        rw [hpair, ← MeasureTheory.lintegral_map (P.measurable_coe hC) (hXm m), ih.1,
          ← Measure.bind_apply hC P.aemeasurable]
        exact congrArg (fun ν : Measure S ↦ ν C)
          (invariant_condProbOnSubset_of_agrees hinv hS hπS hP_eq).def
      exact ⟨hm_law, hasLaw_embeddedChain_step hinv hS hπS x₀ hP_eq (m + 1) hm_law⟩
  exact (hasLaw_markovChainLaw_iff π P (X := X) (fun m ↦ (hXm m).aemeasurable)).2
    ⟨hmap0, fun m ↦ (h_ind m).2⟩

/-- Specialization of `hasLaw_embeddedChain_of_agrees` to `inducedMarkovKernel Pstar hS ρ`. -/
theorem hasLaw_embeddedChain_inducedMarkovKernel {Pstar : Kernel Sstar Sstar}
    [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar)) {S : Set Sstar} (hS : MeasurableSet S)
    (hπS : 0 < (πstar : Measure Sstar) S) (x₀ : S) (ρ : ProbabilityMeasure S) :
    HasLaw (fun ω m ↦ embeddedChain S x₀ m ω)
      (markovChainLaw (condProbOnSubset πstar hS hπS : Measure S)
        (inducedMarkovKernel Pstar hS ρ))
      (markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar) :=
  hasLaw_embeddedChain_of_agrees hinv hS hπS x₀
    ((ae_returnSubKernel_apply_univ_eq_one hinv hS hπS).mono fun _ hx ↦
      inducedMarkovKernel_apply_of_eq_one Pstar hS ρ hx)

/-- Poincaré recurrence on an arbitrary probability space `(Ω, μ)` for a process `Y` with the
Markov chain law started from `πstar[|S]`. -/
theorem ae_infinite_mem_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar)) {S : Set Sstar} (hS : MeasurableSet S)
    {Y : ℕ → Ω → Sstar}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar) μ) :
    ∀ᵐ ω ∂μ, {n : ℕ | Y n ω ∈ S}.Infinite := by
  have hae := ae_infinite_mem_cond_of_invariant hinv hS
  rw [← hY.map_eq] at hae
  exact ae_of_ae_map hY.aemeasurable hae

/-- Embedded Markov chain theorem on an arbitrary probability space `(Ω, μ)` for a process `Y`
with the Markov chain law started from `πstar[|S]`. -/
theorem hasLaw_embeddedChain_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Pstar : Kernel Sstar Sstar} [IsMarkovKernel Pstar] {πstar : ProbabilityMeasure Sstar}
    (hinv : Pstar.Invariant (πstar : Measure Sstar)) {S : Set Sstar} (hS : MeasurableSet S)
    (hπS : 0 < (πstar : Measure Sstar) S) (x₀ : S) {P : Kernel S S} [IsMarkovKernel P]
    (hP_eq : ∀ᵐ x ∂(condProbOnSubset πstar hS hπS : Measure S),
      P x = returnSubKernel Pstar hS x)
    {Y : ℕ → Ω → Sstar}
    (hY : HasLaw (fun ω n ↦ Y n ω)
      (markovChainLaw ((πstar : Measure Sstar)[|S]) Pstar) μ) :
    HasLaw (fun ω m ↦ embeddedChain S x₀ m (fun n ↦ Y n ω))
      (markovChainLaw (condProbOnSubset πstar hS hπS : Measure S) P) μ :=
  (hasLaw_embeddedChain_of_agrees hinv hS hπS x₀ hP_eq).comp hY

end EmbeddedAndKernels

end ReturnTimesAndEmbeddedChain

end Papers.arxiv_2208_03446
