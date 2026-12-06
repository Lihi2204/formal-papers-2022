module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Tight relative estimation in
   the mean of Bernoulli random variables", arXiv:2210.12861 (v1),
   https://arxiv.org/abs/2210.12861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12861.TwoStageDKLR

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Bernoulli-Stream Stopping Times, Filtrations, and Expected Sample Complexity

Formalizes the full sequential Bernoulli-stream model of `GBAS` (§1, Theorem 1.1) and
`two_stage_dklr` (§2, Theorem 2.2) in Mark Huber, *Tight relative estimation in the mean of
Bernoulli random variables* (`arXiv:2210.12861v1`): natural stream filtration `streamFiltration`,
stopping-time verification, `ℱ_τ`-measurability (`pHat = pHat(B_1, ..., B_T)`), full
`IsStoppingTimeRas` guarantees, exact and upper-bounded expected sample complexity, and a
product-space non-vacuity witness.

## Main declarations

* `Papers.arxiv_2210_12861.iIndepFun_prod_stream`: pairing independent iid streams `B` and `A` into
  an iid paired stream.
* `Papers.arxiv_2210_12861.gbasStreamSum_hasLaw_gammaMeasure`: inductive Theorem 1.1 proof that
  `gbasStreamSum B A k ~ Gamma(k, p)` for `k ≥ 1`.
* `Papers.arxiv_2210_12861.gbas_stream_isStoppingTimeRas`: full `IsStoppingTimeRas` guarantee for
  sequential `GBAS`.
* `Papers.arxiv_2210_12861.isStoppingTime_twoStageStoppingTime`,
  `Papers.arxiv_2210_12861.twoStageDklr_stream_isStoppingTimeRas`: stopping-time verification,
  `ℱ_τ`-measurability, integrability, and full `IsStoppingTimeRas` guarantee for `two_stage_dklr`.
* `Papers.arxiv_2210_12861.integral_twoStageStoppingTime_eq`,
  `Papers.arxiv_2210_12861.integral_twoStageStoppingTime_le`: exact conditional expectation formula
  and uniform upper bound `(k₁ + twoStageSampleSizeBound ε δ) / p` for the total Bernoulli sample
  count `𝔼[T₁ + T₂]`.
* `Papers.arxiv_2210_12861.exists_twoStageDklr_stream_witness`: product-space non-vacuity witness
  for `twoStageDklr_stream_isStoppingTimeRas` and `integral_twoStageStoppingTime_le`.

## Source correspondence

* Section 1 (`arXiv:2210.12861v1`, eqs. (1)–(2), Theorem 1.1 & `GBAS`):
  `gbasStreamSum_hasLaw_gammaMeasure`, `gbas_stream_isStoppingTimeRas`.
* Section 2 (`arXiv:2210.12861v1`, `two_stage_dklr` & Theorem 2.2):
  `isStoppingTime_twoStageStoppingTime`, `twoStageDklr_stream_isStoppingTimeRas`,
  `integral_twoStageStoppingTime_eq`, `integral_twoStageStoppingTime_le`,
  `exists_twoStageDklr_stream_witness`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the Stage-1 lower bound `a = p̂₁ / (1 + √ε)`
(`twoStageLowerBound`) and adaptive Stage-2 step-width / joint-minimization repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators

/-! ### Paired Stream Independence and Strong Markov Splitting -/

private lemma infinitePi_prod_stream_eq {μB : Measure ℕ} {μA : Measure ℝ}
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μA] :
    ((Measure.infinitePi fun _ : ℕ ↦ μB).prod (Measure.infinitePi fun _ : ℕ ↦ μA)).map
        (fun (xy : (ℕ → ℕ) × (ℕ → ℝ)) i ↦ (xy.1 i, xy.2 i)) =
      Measure.infinitePi fun _ : ℕ ↦ μB.prod μA := by
  let φ : (ℕ → ℕ) × (ℕ → ℝ) → (ℕ → ℕ × ℝ) := fun xy i ↦ (xy.1 i, xy.2 i)
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine Measure.eq_infinitePi (fun _ ↦ μB.prod μA) fun s C hC ↦ ?_
  have hS_pi : MeasurableSet (Set.pi (s : Set ℕ) C) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ hC i
  rw [Measure.map_apply hφ_meas hS_pi]
  have hpre : φ ⁻¹' Set.pi (s : Set ℕ) C =
      {xy : (ℕ → ℕ) × (ℕ → ℝ) | ∀ i ∈ s, (xy.1 i, xy.2 i) ∈ C i} := by
    ext xy
    simp [φ, Set.mem_pi]
  have hpre_meas : MeasurableSet {xy : (ℕ → ℕ) × (ℕ → ℝ) | ∀ i ∈ s, (xy.1 i, xy.2 i) ∈ C i} :=
    hpre ▸ hφ_meas hS_pi
  rw [hpre, Measure.prod_apply hpre_meas]
  have hsec (x : ℕ → ℕ) :
      (Measure.infinitePi fun _ : ℕ ↦ μA)
        (Prod.mk x ⁻¹' {xy : (ℕ → ℕ) × (ℕ → ℝ) | ∀ i ∈ s, (xy.1 i, xy.2 i) ∈ C i}) =
      ∏ i ∈ s, μA (Prod.mk (x i) ⁻¹' C i) := by
    have heq : Prod.mk x ⁻¹' {xy : (ℕ → ℕ) × (ℕ → ℝ) | ∀ i ∈ s, (xy.1 i, xy.2 i) ∈ C i} =
        Set.pi (s : Set ℕ) (fun i ↦ Prod.mk (x i) ⁻¹' C i) := by
      ext y
      simp [Set.mem_pi]
    rw [heq, Measure.infinitePi_pi _ fun i _ ↦ measurable_prodMk_left (hC i)]
  simp_rw [hsec]
  let f : ℕ → (ℕ → ℕ) → ℝ≥0∞ := fun i x ↦ μA (Prod.mk (x i) ⁻¹' C i)
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦
    (measurable_measure_prodMk_left (hC i)).comp (measurable_pi_apply i)
  have hf_indep : iIndepFun f (Measure.infinitePi fun _ : ℕ ↦ μB) :=
    (iIndepFun_infinitePi fun _ ↦ measurable_id).comp
      (fun i a ↦ μA (Prod.mk a ⁻¹' C i))
      (fun i ↦ measurable_measure_prodMk_left (hC i))
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s f hf_indep hf_meas]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have heval := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μB) i).lintegral_comp
    ((measurable_measure_prodMk_left (hC i) :
      Measurable (fun a : ℕ ↦ μA (Prod.mk a ⁻¹' C i))))
  simpa [f] using heval.trans (Measure.prod_apply (μ := μB) (ν := μA) (hC i)).symm

private lemma split_prod_stream {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℕ → ℕ × ℝ} {μB : Measure ℕ} {μA : Measure ℝ}
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μA]
    (hY_meas : Measurable Y) (hY_law : HasLaw Y (Measure.infinitePi fun _ ↦ μB.prod μA) P) :
    let B' : ℕ → Ω → ℕ := fun j ω ↦ (Y ω j).1
    let A' : ℕ → Ω → ℝ := fun j ω ↦ (Y ω j).2
    (∀ j, Measurable (B' j)) ∧ iIndepFun B' P ∧ (∀ j, HasLaw (B' j) μB P) ∧
      (∀ j, Measurable (A' j)) ∧ iIndepFun A' P ∧ (∀ j, HasLaw (A' j) μA P) ∧
      IndepFun (fun ω j ↦ B' j ω) (fun ω j ↦ A' j ω) P := by
  intro B' A'
  have hB_meas : ∀ j, Measurable (B' j) := fun j ↦
    measurable_fst.comp ((measurable_pi_apply j).comp hY_meas)
  have hA_meas : ∀ j, Measurable (A' j) := fun j ↦
    measurable_snd.comp ((measurable_pi_apply j).comp hY_meas)
  let φ : (ℕ → ℕ) × (ℕ → ℝ) → (ℕ → ℕ × ℝ) := fun xy i ↦ (xy.1 i, xy.2 i)
  let ψ : (ℕ → ℕ × ℝ) → (ℕ → ℕ) × (ℕ → ℝ) := fun z ↦ (fun j ↦ (z j).1, fun j ↦ (z j).2)
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hψ_meas : Measurable ψ :=
    (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_snd.comp (measurable_pi_apply j))
  have hψ_map : (Measure.infinitePi fun _ ↦ μB.prod μA).map ψ =
      (Measure.infinitePi fun _ : ℕ ↦ μB).prod (Measure.infinitePi fun _ : ℕ ↦ μA) := by
    rw [← infinitePi_prod_stream_eq (μB := μB) (μA := μA),
      Measure.map_map hψ_meas hφ_meas]
    have hcomp : ψ ∘ φ = id := by
      ext xy <;> rfl
    rw [hcomp, Measure.map_id]
  have hprod : P.map (fun ω ↦ (fun j ↦ B' j ω, fun j ↦ A' j ω)) =
      (Measure.infinitePi fun _ : ℕ ↦ μB).prod (Measure.infinitePi fun _ : ℕ ↦ μA) := by
    change Measure.map (ψ ∘ Y) P = _
    rw [← Measure.map_map hψ_meas hY_meas, hY_law.map_eq, hψ_map]
  have hPiB : HasLaw (fun ω j ↦ B' j ω) (Measure.infinitePi fun _ : ℕ ↦ μB) P := by
    refine ⟨(measurable_pi_iff.mpr hB_meas).aemeasurable, ?_⟩
    change Measure.map (Prod.fst ∘ fun ω ↦ (fun j ↦ B' j ω, fun j ↦ A' j ω)) P = _
    rw [← Measure.map_map measurable_fst
        ((measurable_pi_iff.mpr hB_meas).prodMk (measurable_pi_iff.mpr hA_meas)),
      hprod, Measure.map_fst_prod]
    simp [measure_univ]
  have hPiA : HasLaw (fun ω j ↦ A' j ω) (Measure.infinitePi fun _ : ℕ ↦ μA) P := by
    refine ⟨(measurable_pi_iff.mpr hA_meas).aemeasurable, ?_⟩
    change Measure.map (Prod.snd ∘ fun ω ↦ (fun j ↦ B' j ω, fun j ↦ A' j ω)) P = _
    rw [← Measure.map_map measurable_snd
        ((measurable_pi_iff.mpr hB_meas).prodMk (measurable_pi_iff.mpr hA_meas)),
      hprod, Measure.map_snd_prod]
    simp [measure_univ]
  have hB_law : ∀ j, HasLaw (B' j) μB P := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ ↦ μB) j).hasLaw.comp hPiB
  have hA_law : ∀ j, HasLaw (A' j) μA P := fun j ↦
    (measurePreserving_eval_infinitePi (fun _ ↦ μA) j).hasLaw.comp hPiA
  have hB_indep : iIndepFun B' P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hB_law (measurable_pi_iff.mpr hB_meas).aemeasurable).mpr
      hPiB
  have hA_indep : iIndepFun A' P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hA_law (measurable_pi_iff.mpr hA_meas).aemeasurable).mpr
      hPiA
  have hBA : IndepFun (fun ω j ↦ B' j ω) (fun ω j ↦ A' j ω) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
        (measurable_pi_iff.mpr hB_meas).aemeasurable
        (measurable_pi_iff.mpr hA_meas).aemeasurable,
      hPiB.map_eq, hPiA.map_eq]
    exact hprod
  exact ⟨hB_meas, hB_indep, hB_law, hA_meas, hA_indep, hA_law, hBA⟩

/-- Pairing two independent iid streams `B : ℕ → Ω → ℕ` and `A : ℕ → Ω → ℝ` yields an iid
stream `i ↦ (B i, A i)` with marginal law `μB.prod μA`. -/
theorem iIndepFun_prod_stream {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} {μB : Measure ℕ} {μA : Measure ℝ}
    [IsProbabilityMeasure μB] [IsProbabilityMeasure μA]
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B P) (hB_law : ∀ i, HasLaw (B i) μB P)
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A P) (hA_law : ∀ i, HasLaw (A i) μA P)
    (hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P) :
    iIndepFun (fun i ω ↦ (B i ω, A i ω)) P ∧
      ∀ i, HasLaw (fun ω ↦ (B i ω, A i ω)) (μB.prod μA) P := by
  have hX_meas : ∀ i, Measurable (fun ω ↦ (B i ω, A i ω)) := fun i ↦
    (hB_meas i).prodMk (hA_meas i)
  have hX_law : ∀ i, HasLaw (fun ω ↦ (B i ω, A i ω)) (μB.prod μA) P := by
    intro i
    have hBA_i : IndepFun (B i) (A i) P :=
      hBA_indep.comp (measurable_pi_apply i) (measurable_pi_apply i)
    refine ⟨(hX_meas i).aemeasurable, ?_⟩
    rw [hBA_i.map_prod_eq_prod_map_map (hB_meas i).aemeasurable (hA_meas i).aemeasurable,
      (hB_law i).map_eq, (hA_law i).map_eq]
  have hPi_B : HasLaw (fun ω i ↦ B i ω) (Measure.infinitePi fun _ : ℕ ↦ μB) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hB_law (measurable_pi_iff.mpr hB_meas).aemeasurable).mp
      hB_indep
  have hPi_A : HasLaw (fun ω i ↦ A i ω) (Measure.infinitePi fun _ : ℕ ↦ μA) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hA_law (measurable_pi_iff.mpr hA_meas).aemeasurable).mp
      hA_indep
  let φ : (ℕ → ℕ) × (ℕ → ℝ) → (ℕ → ℕ × ℝ) := fun xy i ↦ (xy.1 i, xy.2 i)
  have hφ_meas : Measurable φ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hPi_X_eq : P.map (fun ω i ↦ (B i ω, A i ω)) =
      Measure.infinitePi fun _ : ℕ ↦ μB.prod μA := by
    have hcomp : (fun ω i ↦ (B i ω, A i ω)) =
        φ ∘ fun ω ↦ (fun i ↦ B i ω, fun i ↦ A i ω) := rfl
    rw [hcomp, ← Measure.map_map hφ_meas
        ((measurable_pi_iff.mpr hB_meas).prodMk (measurable_pi_iff.mpr hA_meas)),
      hBA_indep.map_prod_eq_prod_map_map
        (measurable_pi_iff.mpr hB_meas).aemeasurable
        (measurable_pi_iff.mpr hA_meas).aemeasurable,
      hPi_B.map_eq, hPi_A.map_eq, infinitePi_prod_stream_eq]
  have hPi_X : HasLaw (fun ω i ↦ (B i ω, A i ω))
      (Measure.infinitePi fun _ : ℕ ↦ μB.prod μA) P :=
    ⟨(measurable_pi_iff.mpr hX_meas).aemeasurable, hPi_X_eq⟩
  exact ⟨(iIndepFun_iff_hasLaw_Pi_infinitePi hX_law
    (measurable_pi_iff.mpr hX_meas).aemeasurable).mpr hPi_X, hX_law⟩

/-! ### Stopping-Time and Measurability Helpers -/

private lemma measurable_finset_sum_with {Ω β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace β] [AddCommMonoid β] [MeasurableAdd₂ β]
    (s : Finset ℕ) (f : ℕ → Ω → β) (hf : ∀ i ∈ s, Measurable[m] (f i)) :
    Measurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) :=
  Finset.measurable_sum s hf

private lemma measurable_ite_with {Ω β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace β] {p : Ω → Prop} [DecidablePred p]
    (hp : MeasurableSet[m] {ω | p ω}) {f g : Ω → β}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ if p ω then f ω else g ω) :=
  Measurable.ite hp hf hg

private lemma measurableSet_iUnion_with {Ω : Type*} {m : MeasurableSpace Ω}
    (s : ℕ → Set Ω) (hs : ∀ k, MeasurableSet[m] (s k)) :
    MeasurableSet[m] (⋃ k, s k) :=
  MeasurableSet.iUnion hs

private lemma measurable_prodMk_with {Ω α β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace β] {f : Ω → α} {g : Ω → β}
    (hf : Measurable[m] f) (hg : Measurable[m] g) :
    Measurable[m] (fun ω ↦ (f ω, g ω)) :=
  hf.prodMk hg

private lemma measurable_dklr_div_with {Ω : Type*} {m : MeasurableSpace Ω}
    {K : Ω → ℕ} {D : Ω → ℝ} (hK : Measurable[m] K) (hD : Measurable[m] D) :
    Measurable[m] (fun ω ↦ dklrEstimator (K ω) (D ω)) := by
  simp only [dklrEstimator_def]
  exact ((measurable_from_nat.comp hK).sub measurable_const).div hD

private lemma isStoppingTime_bernoulliHittingTimeTop_pair {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} (hB_meas : ∀ i, Measurable (B i))
    (hA_meas : ∀ i, Measurable (A i)) (k : ℕ) :
    IsStoppingTime (streamFiltration (fun i ω ↦ (B i ω, A i ω))
      fun i ↦ (hB_meas i).prodMk (hA_meas i)) (bernoulliHittingTimeTop B k) := by
  let X : ℕ → Ω → ℕ × ℝ := fun i ω ↦ (B i ω, A i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hB_meas i).prodMk (hA_meas i)
  intro t
  have hle_fil : streamFiltration B hB_meas t ≤ streamFiltration X hX_meas t := by
    rw [streamFiltration_apply, streamFiltration_apply]
    refine iSup₂_mono' fun i hi ↦ ⟨i, hi, ?_⟩
    exact MeasurableSpace.comap_le_iff_le_map.mpr
      (measurable_fst.comp (Measurable.of_comap_le le_rfl))
  exact hle_fil _ (isStoppingTime_bernoulliHittingTimeTop hB_meas k t)

private lemma bernoulliHittingTimeTop_mono {Ω : Type*} (B : ℕ → Ω → ℕ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (ω : Ω) :
    bernoulliHittingTimeTop B k₁ ω ≤ bernoulliHittingTimeTop B k₂ ω := by
  by_cases htop : bernoulliHittingTimeTop B k₂ ω = ⊤
  · simp [htop]
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
    have hcnt : k₂ ≤ bernoulliCount B t ω :=
      (bernoulliHittingTimeTop_le_iff B k₂ t ω).mp (ht ▸ le_rfl)
    exact (bernoulliHittingTimeTop_le_iff B k₁ t ω).mpr (hk.trans hcnt) |>.trans ht.le

private lemma measurable_gbasStreamSum_on_le {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} (hB_meas : ∀ i, Measurable (B i))
    (hA_meas : ∀ i, Measurable (A i)) (k t : ℕ) :
    let X : ℕ → Ω → ℕ × ℝ := fun i ω ↦ (B i ω, A i ω)
    let hX : ∀ i, Measurable (X i) := fun i ↦ (hB_meas i).prodMk (hA_meas i)
    ∃ g : Ω → ℝ, Measurable[streamFiltration X hX t] g ∧
      ∀ ω, bernoulliHittingTimeTop B k ω ≤ (t : WithTop ℕ) → gbasStreamSum B A k ω = g ω := by
  intro X hX
  let hτ := isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas k
  refine ⟨fun ω ↦ ∑ i ∈ Finset.range t,
      if bernoulliHittingTimeTop B k ω ≤ (i : WithTop ℕ) then 0 else A i ω, ?_, ?_⟩
  · have hA_t : ∀ i < t, Measurable[streamFiltration X hX t] (A i) := fun i hi ↦
      measurable_snd.comp (measurable_streamFiltration_of_lt hX hi)
    refine measurable_finset_sum_with (Finset.range t) _ fun i hi ↦ ?_
    have hit : i < t := Finset.mem_range.mp hi
    have hs : MeasurableSet[streamFiltration X hX t]
        {ω | bernoulliHittingTimeTop B k ω ≤ (i : WithTop ℕ)} :=
      (streamFiltration X hX).mono hit.le _ (hτ i)
    exact measurable_ite_with hs measurable_const (hA_t i hit)
  · intro ω hω
    have hne : bernoulliHittingTimeTop B k ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hnt : n ≤ t := WithTop.coe_le_coe.mp (hn ▸ hω)
    have hun : bernoulliHittingTime B k ω = n := by
      rw [bernoulliHittingTime_def, ← hn]
      rfl
    rw [gbasStreamSum_def, hun]
    dsimp only
    have hsplit : ∑ i ∈ Finset.range t,
        (if bernoulliHittingTimeTop B k ω ≤ (i : WithTop ℕ) then (0 : ℝ) else A i ω) =
        ∑ i ∈ Finset.range t, if i < n then A i ω else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hn]
      by_cases hni : n ≤ i
      · simp [hni, not_lt.mpr hni]
      · simp [hni, lt_of_not_ge hni]
    rw [hsplit]
    obtain ⟨d, htd⟩ := Nat.exists_eq_add_of_le hnt
    rw [htd, Finset.sum_range_add]
    have h1 : (∑ x ∈ Finset.range n, if x < n then A x ω else 0) =
        ∑ x ∈ Finset.range n, A x ω :=
      Finset.sum_congr rfl fun x hx ↦ by simp [Finset.mem_range.mp hx]
    have h2 : (∑ x ∈ Finset.range d, if n + x < n then A (n + x) ω else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [show ¬ n + x < n by omega]
    rw [h1, h2, add_zero]

private lemma measurable_gbasStreamSum_stopped {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} (hB_meas : ∀ i, Measurable (B i))
    (hA_meas : ∀ i, Measurable (A i)) (k : ℕ) :
    @Measurable Ω ℝ (isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas k).measurableSpace
      _ (gbasStreamSum B A k) :=
  measurable_stopped_of_eqOn (isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas k)
    (measurable_gbasStreamSum_on_le hB_meas hA_meas k)
    ⟨0, fun ω h ↦ by simp [gbasStreamSum_def, bernoulliHittingTime_def, h]⟩

private lemma measurable_gbasStreamSum_sup {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} (hB_meas : ∀ i, Measurable (B i))
    (hA_meas : ∀ i, Measurable (A i)) (k : ℕ) :
    @Measurable Ω ℝ
      (⨆ t, streamFiltration (fun i ω ↦ (B i ω, A i ω))
        (fun i ↦ (hB_meas i).prodMk (hA_meas i)) t) _ (gbasStreamSum B A k) := by
  have hm := measurable_gbasStreamSum_stopped hB_meas hA_meas k
  intro s hs
  exact (hm hs).1

private lemma measurable_bernoulliHittingTime_on_le {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} (hB_meas : ∀ i, Measurable (B i))
    (hA_meas : ∀ i, Measurable (A i)) (k t : ℕ) :
    let X : ℕ → Ω → ℕ × ℝ := fun i ω ↦ (B i ω, A i ω)
    let hX : ∀ i, Measurable (X i) := fun i ↦ (hB_meas i).prodMk (hA_meas i)
    ∃ T : Ω → ℕ, Measurable[streamFiltration X hX t] T ∧
      ∀ ω, bernoulliHittingTimeTop B k ω ≤ (t : WithTop ℕ) →
        bernoulliHittingTime B k ω = T ω := by
  intro X hX
  let hτ := isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas k
  refine ⟨fun ω ↦ ∑ s ∈ Finset.range (t + 1),
      if bernoulliHittingTimeTop B k ω ≤ (s : WithTop ℕ) then 0 else 1, ?_, ?_⟩
  · refine measurable_finset_sum_with (Finset.range (t + 1)) _ fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hs_meas : MeasurableSet[streamFiltration X hX t]
        {ω | bernoulliHittingTimeTop B k ω ≤ (s : WithTop ℕ)} :=
      (streamFiltration X hX).mono hst _ (hτ s)
    exact measurable_ite_with hs_meas measurable_const measurable_const
  · intro ω hω
    have hne : bernoulliHittingTimeTop B k ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    have hnt : n ≤ t := WithTop.coe_le_coe.mp (hn ▸ hω)
    have hun : bernoulliHittingTime B k ω = n := by
      rw [bernoulliHittingTime_def, ← hn]
      rfl
    have hsum : (∑ s ∈ Finset.range (t + 1),
        if bernoulliHittingTimeTop B k ω ≤ (s : WithTop ℕ) then (0 : ℕ) else 1) =
        ∑ s ∈ Finset.range (t + 1), if s < n then 1 else 0 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← hn]
      by_cases hns : n ≤ s
      · simp [hns, not_lt.mpr hns]
      · simp [hns, lt_of_not_ge hns]
    rw [hun]
    dsimp only
    rw [hsum, ← Finset.card_filter]
    have hfilt : (Finset.range (t + 1)).filter (· < n) = Finset.range n := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
    rw [hfilt, Finset.card_range]

private lemma measurable_bernoulliHittingTime_sup {Ω : Type*} [MeasurableSpace Ω]
    {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} (hB_meas : ∀ i, Measurable (B i))
    (hA_meas : ∀ i, Measurable (A i)) (k : ℕ) :
    @Measurable Ω ℕ
      (⨆ t, streamFiltration (fun i ω ↦ (B i ω, A i ω))
        (fun i ↦ (hB_meas i).prodMk (hA_meas i)) t) _ (bernoulliHittingTime B k) := by
  have hm :=
    measurable_untopD_stopped (isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas k)
  have heq : bernoulliHittingTime B k = fun ω ↦ (bernoulliHittingTimeTop B k ω).untopD 0 :=
    funext (bernoulliHittingTime_def B k)
  rw [heq]
  intro s hs
  exact (hm hs).1

private lemma ae_zero_or_one_bernoulliStream {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P) :
    ∀ᵐ ω ∂P, ∀ i, B i ω = 0 ∨ B i ω = 1 := by
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have hpre : {ω | ¬ (B i ω = 0 ∨ B i ω = 1)} = B i ⁻¹' ({0, 1} : Set ℕ)ᶜ := by
    ext ω
    simp [not_or]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hB i).aemeasurable
      (MeasurableSet.compl (by measurability)), (hB i).map_eq]
  exact ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _
    (MeasurableSet.compl (by measurability)) (by simp) (by simp)

private lemma bernoulliHittingTime_add_of_zero_or_one {Ω : Type*} {B : ℕ → Ω → ℕ} {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (_hk₂ : 1 ≤ k₂) {ω : Ω}
    (h01 : ∀ i, B i ω = 0 ∨ B i ω = 1)
    (hfin1 : bernoulliHittingTimeTop B k₁ ω ≠ ⊤)
    (hfin2 : bernoulliHittingTimeTop B (k₁ + k₂) ω ≠ ⊤) :
    let T₁ := bernoulliHittingTime B k₁ ω
    let B_post : ℕ → Ω → ℕ := fun j ω' ↦ B (bernoulliHittingTime B k₁ ω' + j) ω'
    bernoulliHittingTime B (k₁ + k₂) ω = T₁ + bernoulliHittingTime B_post k₂ ω ∧
      T₁ ≤ bernoulliHittingTime B (k₁ + k₂) ω := by
  intro T₁ B_post
  obtain ⟨t₁, ht₁⟩ := WithTop.ne_top_iff_exists.mp hfin1
  have hT₁_eq : T₁ = t₁ := by
    dsimp only [T₁]
    rw [bernoulliHittingTime_def, ← ht₁]
    rfl
  have ht₁_pos : 1 ≤ t₁ := by
    by_contra h0
    have hz : t₁ = 0 := by omega
    have hle : bernoulliHittingTimeTop B k₁ ω ≤ (0 : WithTop ℕ) := ht₁.symm ▸ hz ▸ le_rfl
    have := (bernoulliHittingTimeTop_le_iff B k₁ 0 ω).mp hle
    simp at this
    omega
  have hprev : bernoulliCount B (t₁ - 1) ω < k₁ := by
    by_contra hge
    push Not at hge
    have hle : bernoulliHittingTimeTop B k₁ ω ≤ ((t₁ - 1 : ℕ) : WithTop ℕ) :=
      (bernoulliHittingTimeTop_le_iff B k₁ (t₁ - 1) ω).mpr hge
    have : t₁ ≤ t₁ - 1 := WithTop.coe_le_coe.mp (ht₁.symm ▸ hle)
    omega
  have hge1 : k₁ ≤ bernoulliCount B t₁ ω :=
    (bernoulliHittingTimeTop_le_iff B k₁ t₁ ω).mp (ht₁ ▸ le_rfl)
  have hsucc : bernoulliCount B t₁ ω = bernoulliCount B (t₁ - 1) ω + B (t₁ - 1) ω := by
    have := bernoulliCount_succ B (t₁ - 1) ω
    rwa [Nat.sub_add_cancel ht₁_pos] at this
  have hB1 : B (t₁ - 1) ω ≤ 1 := by rcases h01 (t₁ - 1) with h | h <;> omega
  have hcnt_t₁ : bernoulliCount B T₁ ω = k₁ := by rw [hT₁_eq]; omega
  have hcnt_add (s : ℕ) : bernoulliCount B (T₁ + s) ω = k₁ + bernoulliCount B_post s ω := by
    simp only [bernoulliCount_def, Finset.sum_range_add, B_post]
    have heq1 : ∑ x ∈ Finset.range T₁, B x ω = k₁ := by simpa [bernoulliCount_def] using hcnt_t₁
    rw [heq1]
  obtain ⟨t₁₂, ht₁₂⟩ := WithTop.ne_top_iff_exists.mp hfin2
  have hT₁₂_eq : bernoulliHittingTime B (k₁ + k₂) ω = t₁₂ := by
    rw [bernoulliHittingTime_def, ← ht₁₂]
    rfl
  have hle_t : T₁ ≤ t₁₂ := by
    have hmono := bernoulliHittingTimeTop_mono B (Nat.le_add_right k₁ k₂) ω
    rw [← ht₁, ← ht₁₂, WithTop.coe_le_coe] at hmono
    exact hT₁_eq ▸ hmono
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_t
  have hge2 : k₁ + k₂ ≤ bernoulliCount B (T₁ + d) ω := by
    have : bernoulliHittingTimeTop B (k₁ + k₂) ω ≤ ((T₁ + d : ℕ) : WithTop ℕ) :=
      hd ▸ ht₁₂ ▸ le_rfl
    exact (bernoulliHittingTimeTop_le_iff B (k₁ + k₂) (T₁ + d) ω).mp this
  rw [hcnt_add d] at hge2
  have hpost_le : bernoulliHittingTimeTop B_post k₂ ω ≤ (d : WithTop ℕ) :=
    (bernoulliHittingTimeTop_le_iff B_post k₂ d ω).mpr (by omega)
  have hpost_ne_top : bernoulliHittingTimeTop B_post k₂ ω ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top hpost_le
  obtain ⟨d', hd'⟩ := WithTop.ne_top_iff_exists.mp hpost_ne_top
  have hTpost_eq : bernoulliHittingTime B_post k₂ ω = d' := by
    rw [bernoulliHittingTime_def, ← hd']
    rfl
  have hk₂_ge : k₂ ≤ bernoulliCount B_post d' ω :=
    (bernoulliHittingTimeTop_le_iff B_post k₂ d' ω).mp (hd' ▸ le_rfl)
  have hle_sum : bernoulliHittingTimeTop B (k₁ + k₂) ω ≤ ((T₁ + d' : ℕ) : WithTop ℕ) :=
    (bernoulliHittingTimeTop_le_iff B (k₁ + k₂) (T₁ + d') ω).mpr (by rw [hcnt_add d']; omega)
  have ht₁₂_le : t₁₂ ≤ T₁ + d' := WithTop.coe_le_coe.mp (ht₁₂ ▸ hle_sum)
  have hd'_le : d' ≤ d := WithTop.coe_le_coe.mp (hd' ▸ hpost_le)
  refine ⟨?_, by omega⟩
  rw [hT₁₂_eq, hTpost_eq, hd, show d' = d by omega]

private lemma measurable_indexed_sum {G : (ℕ → ℕ × ℝ) → ℕ} (hG : Measurable G) :
    Measurable fun z : ℕ → ℕ × ℝ ↦ ∑ i ∈ Finset.range (G z), (z i).2 := by
  refine measurable_of_Iic fun x ↦ ?_
  have hpre : (fun z : ℕ → ℕ × ℝ ↦ ∑ i ∈ Finset.range (G z), (z i).2) ⁻¹' Iic x =
      ⋃ n : ℕ, ({z | G z = n} ∩ {z | ∑ i ∈ Finset.range n, (z i).2 ≤ x}) := by
    ext z
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨G z, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun n ↦ (hG (measurableSet_singleton n)).inter
    ((Finset.measurable_sum _ fun i _ ↦
      measurable_snd.comp (measurable_pi_apply i)) measurableSet_Iic)

/-! ### Sequential GBAS Law and Stopping-Time Guarantee -/

private lemma gbasStreamSum_one_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A P)
    (hA : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P)
    (hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P) :
    HasLaw (gbasStreamSum B A 1) (ProbabilityTheory.gammaMeasure 1 p) P := by
  have hT_law : HasLaw (bernoulliHittingTime B 1) (shiftedGeoMeasure p) P := by
    rw [← shiftedNegBinMeasure_one]
    exact hasLaw_bernoulliHittingTime_shiftedNegBin hp hp1 hB_meas hB_indep hB le_rfl
  obtain ⟨f, hf_meas, hT_eq⟩ := exists_measurable_bernoulliHittingTime_comp B 1
  have hT_meas : Measurable (bernoulliHittingTime B 1) := by
    rw [hT_eq]
    exact hf_meas.comp (measurable_pi_iff.mpr hB_meas)
  have hTA_indep : IndepFun (bernoulliHittingTime B 1) (fun ω i ↦ A i ω) P := by
    rw [hT_eq]
    exact hBA_indep.comp hf_meas measurable_id
  have hgeo := hasLaw_geometricSum_expMeasure hp hp1 hT_meas hA_meas hT_law hA_indep hA hTA_indep
  have heq : gbasStreamSum B A 1 = fun ω ↦ ∑ i ∈ Finset.range (bernoulliHittingTime B 1 ω), A i ω :=
    funext (gbasStreamSum_def B A 1)
  rw [heq, ← expMeasure_eq_gammaMeasure_one]
  exact hgeo

/-- Under an iid `Bernoulli(p)` stream `B` (`0 < p ≤ 1`) and independent iid `Exp(1)` stream `A`,
for any `k ≥ 1`, `gbasStreamSum B A k` has law `Gamma(k, p)` (`arXiv:2210.12861v1`, §1, Theorem
1.1). -/
theorem gbasStreamSum_hasLaw_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A P)
    (hA : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P)
    (hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (gbasStreamSum B A k) (ProbabilityTheory.gammaMeasure (k : ℝ) p) P := by
  induction k, hk using Nat.le_induction with
  | base =>
    simpa only [Nat.cast_one] using
      gbasStreamSum_one_hasLaw hp hp1 hB_meas hB_indep hB hA_meas hA_indep hA hBA_indep
  | succ m hm ih =>
    let X : ℕ → Ω → ℕ × ℝ := fun i ω ↦ (B i ω, A i ω)
    have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hB_meas i).prodMk (hA_meas i)
    let μp := ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩
    let μE := ProbabilityTheory.expMeasure (1 : ℝ)
    have : IsProbabilityMeasure μp := inferInstance
    have : IsProbabilityMeasure μE := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
    obtain ⟨hX_indep, hX_law⟩ :=
      iIndepFun_prod_stream hB_meas hB_indep hB hA_meas hA_indep hA hBA_indep
    have hτ := isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas m
    have hfin_m : ∀ᵐ ω ∂P, bernoulliHittingTimeTop B m ω ≠ ⊤ :=
      ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hB_indep hB m
    have hfin_s : ∀ᵐ ω ∂P, bernoulliHittingTimeTop B (m + 1) ω ≠ ⊤ :=
      ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hB_indep hB (m + 1)
    have hsm := strongMarkov_shiftedStream (β := ℝ) hX_meas hX_indep hX_law hτ hfin_m
    let Y : Ω → ℕ → ℕ × ℝ := fun ω j ↦ X ((bernoulliHittingTimeTop B m ω).untopD 0 + j) ω
    have hY_meas : Measurable Y := measurable_shiftedStream hX_meas hτ.measurable'
    obtain ⟨hBp_meas, hBp_indep, hBp_law, hAp_meas, hAp_indep, hAp_law, hBAp_indep⟩ :=
      split_prod_stream hY_meas hsm.1
    let B_post : ℕ → Ω → ℕ := fun j ω ↦ (Y ω j).1
    let A_post : ℕ → Ω → ℝ := fun j ω ↦ (Y ω j).2
    have h1 :
        HasLaw (gbasStreamSum B_post A_post 1) (ProbabilityTheory.gammaMeasure 1 p) P :=
      gbasStreamSum_one_hasLaw hp hp1 hBp_meas hBp_indep hBp_law
        hAp_meas hAp_indep hAp_law hBAp_indep
    have hsum_ae : gbasStreamSum B A (m + 1) =ᵐ[P]
        fun ω ↦ gbasStreamSum B A m ω + gbasStreamSum B_post A_post 1 ω := by
      filter_upwards [ae_zero_or_one_bernoulliStream hp hp1 hB, hfin_m, hfin_s] with
        ω h01 hm_fin hs_fin
      obtain ⟨hadd, _⟩ :=
        bernoulliHittingTime_add_of_zero_or_one hm Nat.one_pos h01 hm_fin hs_fin
      have hBpost_eq : (fun j ω' ↦ B (bernoulliHittingTime B m ω' + j) ω') = B_post := by
        ext j ω'
        simp [B_post, Y, X, bernoulliHittingTime_def]
      rw [hBpost_eq] at hadd
      simp only [gbasStreamSum_def]
      rw [hadd, Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [A_post, Y, X, bernoulliHittingTime_def]
    obtain ⟨f, hf_meas, hf_eq⟩ := exists_measurable_bernoulliHittingTime_comp B_post 1
    let G : (ℕ → ℕ × ℝ) → ℕ := fun z ↦ f fun j ↦ (z j).1
    have hG_meas : Measurable G := hf_meas.comp
      (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
    let gpost : (ℕ → ℕ × ℝ) → ℝ := fun z ↦ ∑ i ∈ Finset.range (G z), (z i).2
    have hgpost_eq : gbasStreamSum B_post A_post 1 = gpost ∘ Y := by
      ext ω
      simp only [gbasStreamSum_def, gpost, Function.comp_apply, G]
      have hT_eq : bernoulliHittingTime B_post 1 ω = f fun j ↦ (Y ω j).1 := by
        simpa [B_post] using congrFun hf_eq ω
      rw [hT_eq]
    have hind_sum : IndepFun (gbasStreamSum B A m) (gbasStreamSum B_post A_post 1) P := by
      rw [hgpost_eq]
      exact (hsm.2 (measurable_gbasStreamSum_stopped hB_meas hA_meas m)).comp
        measurable_id (measurable_indexed_sum hG_meas)
    have hconv := hind_sum.hasLaw_add ih h1
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (m : ℝ) p) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm) hp
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 1 p) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure one_pos hp
    rw [TauCeti.Probability.gammaMeasure_conv_gammaMeasure (Nat.cast_pos.mpr hm) one_pos hp]
      at hconv
    have heq_law := (ProbabilityTheory.hasLaw_congr hsum_ae).mpr hconv
    simpa [Nat.cast_add, Nat.cast_one] using heq_law

/-- Full stopping-time `(ε, δ)`-ras guarantee for sequential `GBAS` on an iid `Bernoulli(p)` stream
`B` and independent `Exp(1)` stream `A` (`arXiv:2210.12861v1`, §1, eqs. (1)–(2) & Theorem 1.1). -/
theorem gbas_stream_isStoppingTimeRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} {p ε δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1)
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A P)
    (hA : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P)
    (hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P)
    {k : ℕ} (hk : 2 ≤ k) (hgbas : gbasRelativeErrorProb k ε ≤ δ) :
    IsStoppingTimeRas (streamFiltration (fun i ω ↦ (B i ω, A i ω))
        fun i ↦ (hB_meas i).prodMk (hA_meas i))
      p ε δ P (bernoulliHittingTimeTop B k)
      (fun ω ↦ gbasEstimator k (gbasStreamSum B A k ω)) := by
  have hτ := isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas k
  have hfin := ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hB_indep hB k
  have hint : Integrable (fun ω ↦ (((bernoulliHittingTimeTop B k ω).untopD 0 : ℕ) : ℝ)) P := by
    simpa only [← bernoulliHittingTime_def] using
      integrable_bernoulliHittingTime hp hp1 hB_meas hB_indep hB k
  have hsum_meas := measurable_gbasStreamSum_stopped hB_meas hA_meas k
  have hm_stopped : @Measurable Ω ℝ hτ.measurableSpace _
      (fun ω ↦ gbasEstimator k (gbasStreamSum B A k ω)) := by
    have heq : (fun ω ↦ gbasEstimator k (gbasStreamSum B A k ω)) =
        (fun x : ℝ ↦ ((k : ℝ) - 1) / x) ∘ gbasStreamSum B A k := by
      ext ω
      simp [gbasEstimator_def]
    rw [heq]
    exact @Measurable.comp Ω ℝ ℝ hτ.measurableSpace _ _ _ _
      (measurable_const.div measurable_id) hsum_meas
  have hsum_law := gbasStreamSum_hasLaw_gammaMeasure hp hp1 hB_meas hB_indep hB hA_meas hA_indep
    hA hBA_indep (by omega : 1 ≤ k)
  exact IsStoppingTimeRas.mk hτ hfin hint hm_stopped (gbas_isRas hk hp hsum_law hgbas)

/-! ### Stopping-Time Verification and Sample Complexity of `two_stage_dklr` -/

private lemma measurable_twoStageLowerBound_gbas {Ω : Type*} {m : MeasurableSpace Ω}
    (ε : ℝ) (k₁ : ℕ) {g : Ω → ℝ} (hg : @Measurable Ω ℝ m _ g) :
    @Measurable Ω ℝ m _ (fun ω ↦ twoStageLowerBound ε (gbasEstimator k₁ (g ω))) := by
  have heq : (fun ω ↦ twoStageLowerBound ε (gbasEstimator k₁ (g ω))) =
      (fun x : ℝ ↦ ((k₁ : ℝ) - 1) / x / (1 + Real.sqrt ε)) ∘ g := by
    ext ω
    simp [twoStageLowerBound_def, gbasEstimator_def]
  rw [heq]
  exact @Measurable.comp Ω ℝ ℝ m _ _ _ _
    ((measurable_const.div measurable_id).div_const _) hg

/-- `twoStageStoppingTime ε δ k₁ B A` is a stopping time with respect to the joint stream
filtration `streamFiltration (fun i ω ↦ (B i ω, A i ω))`. -/
theorem isStoppingTime_twoStageStoppingTime {Ω : Type*} [MeasurableSpace Ω] (ε δ : ℝ) (k₁ : ℕ)
    {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ}
    (hB_meas : ∀ i, Measurable (B i)) (hA_meas : ∀ i, Measurable (A i)) :
    IsStoppingTime (streamFiltration (fun i ω ↦ (B i ω, A i ω))
      fun i ↦ (hB_meas i).prodMk (hA_meas i)) (twoStageStoppingTime ε δ k₁ B A) := by
  let X : ℕ → Ω → ℕ × ℝ := fun i ω ↦ (B i ω, A i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hB_meas i).prodMk (hA_meas i)
  let ℱ := streamFiltration X hX_meas
  intro t
  obtain ⟨g₁, hg₁_meas, hg₁_eq⟩ := measurable_gbasStreamSum_on_le hB_meas hA_meas k₁ t
  let a_g : Ω → ℝ := fun ω ↦ twoStageLowerBound ε (gbasEstimator k₁ (g₁ ω))
  let K_g : Ω → ℕ := fun ω ↦ twoStageSampleSize ε δ (a_g ω)
  have ha_meas : Measurable[ℱ t] a_g := measurable_twoStageLowerBound_gbas ε k₁ hg₁_meas
  have hK_meas : Measurable[ℱ t] K_g :=
    @Measurable.comp Ω ℝ ℕ (ℱ t) _ _ _ _ (measurable_twoStageSampleSize ε δ) ha_meas
  have heq : {ω | twoStageStoppingTime ε δ k₁ B A ω ≤ (t : WithTop ℕ)} =
      {ω | bernoulliHittingTimeTop B k₁ ω ≤ (t : WithTop ℕ)} ∩
        ({ω | 1 ≤ a_g ω} ∪
          ({ω | ¬ 1 ≤ a_g ω} ∩ ⋃ k₂ : ℕ, ({ω | K_g ω = k₂} ∩
            {ω | bernoulliHittingTimeTop B (k₁ + k₂) ω ≤ (t : WithTop ℕ)}))) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_union, mem_iUnion]
    constructor
    · intro hle
      rw [twoStageStoppingTime_def] at hle
      dsimp only at hle
      split_ifs at hle with htop ha
      · simp at hle
      · have hg1 : g₁ ω = gbasStreamSum B A k₁ ω := (hg₁_eq ω hle).symm
        have ha_eq : a_g ω = twoStageLowerBound ε (gbasEstimator k₁ (gbasStreamSum B A k₁ ω)) := by
          simp [a_g, hg1]
        exact ⟨hle, Or.inl (ha_eq ▸ ha)⟩
      · have hτ₁_le : bernoulliHittingTimeTop B k₁ ω ≤ (t : WithTop ℕ) :=
          (bernoulliHittingTimeTop_mono B (Nat.le_add_right k₁ _) ω).trans hle
        have hg1 : g₁ ω = gbasStreamSum B A k₁ ω := (hg₁_eq ω hτ₁_le).symm
        have ha_eq : a_g ω = twoStageLowerBound ε (gbasEstimator k₁ (gbasStreamSum B A k₁ ω)) := by
          simp [a_g, hg1]
        refine ⟨hτ₁_le, Or.inr ⟨ha_eq ▸ ha, twoStageSampleSize ε δ (a_g ω), rfl, ?_⟩⟩
        rwa [ha_eq]
    · rintro ⟨hτ₁_le, hbranch⟩
      have htop : bernoulliHittingTimeTop B k₁ ω ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hτ₁_le
      have hg1 : g₁ ω = gbasStreamSum B A k₁ ω := (hg₁_eq ω hτ₁_le).symm
      have ha_eq : a_g ω = twoStageLowerBound ε (gbasEstimator k₁ (gbasStreamSum B A k₁ ω)) := by
        simp [a_g, hg1]
      rw [twoStageStoppingTime_def]
      dsimp only
      rw [ite_eq_right (fun h ↦ False.elim (htop h))]
      rcases hbranch with ha | ⟨hna, k₂, hk₂, hle₂⟩
      · rw [ite_eq_left (ha_eq ▸ ha)]
        exact hτ₁_le
      · rw [ite_eq_right (ha_eq ▸ hna)]
        rw [← ha_eq]
        change bernoulliHittingTimeTop B (k₁ + K_g ω) ω ≤ (t : WithTop ℕ)
        rwa [hk₂]
  change MeasurableSet[ℱ t] {ω | twoStageStoppingTime ε δ k₁ B A ω ≤ (t : WithTop ℕ)}
  rw [heq]
  refine (isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas k₁ t).inter ?_
  refine (ha_meas measurableSet_Ici).union ((ha_meas measurableSet_Ici).compl.inter ?_)
  exact measurableSet_iUnion_with _ fun k₂ ↦
    (hK_meas (measurableSet_singleton k₂)).inter
      (isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas (k₁ + k₂) t)

private lemma twoStage_stage1_strongMarkov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} {p ε δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A P)
    (hA : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P)
    (hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P) :
    let k₁ := gbasSampleSize (Real.sqrt ε) (δ / 2)
    let B_post : ℕ → Ω → ℕ := fun j ω ↦ B (bernoulliHittingTime B k₁ ω + j) ω
    let pHat₁ : Ω → ℝ := fun ω ↦ gbasEstimator k₁ (gbasStreamSum B A k₁ ω)
    (∀ j, Measurable (B_post j)) ∧ iIndepFun B_post P ∧
      (∀ j, HasLaw (B_post j) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P) ∧
      Measurable pHat₁ ∧ (∀ᵐ ω ∂P, 0 < pHat₁ ω) ∧
      IsRas p (Real.sqrt ε) (δ / 2) P pHat₁ ∧
      IndepFun pHat₁ (fun ω k ↦ bernoulliHittingTime B_post k ω) P := by
  intro k₁ B_post pHat₁
  let X : ℕ → Ω → ℕ × ℝ := fun i ω ↦ (B i ω, A i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hB_meas i).prodMk (hA_meas i)
  let μp := ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩
  let μE := ProbabilityTheory.expMeasure (1 : ℝ)
  have : IsProbabilityMeasure μp := inferInstance
  have : IsProbabilityMeasure μE := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  obtain ⟨hX_indep, hX_law⟩ :=
    iIndepFun_prod_stream hB_meas hB_indep hB hA_meas hA_indep hA hBA_indep
  have hτ₁ := isStoppingTime_bernoulliHittingTimeTop_pair hB_meas hA_meas k₁
  have hfin₁ : ∀ᵐ ω ∂P, bernoulliHittingTimeTop B k₁ ω ≠ ⊤ :=
    ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hB_indep hB k₁
  have hsm := strongMarkov_shiftedStream (β := ℝ) hX_meas hX_indep hX_law hτ₁ hfin₁
  let Y : Ω → ℕ → ℕ × ℝ := fun ω j ↦ X ((bernoulliHittingTimeTop B k₁ ω).untopD 0 + j) ω
  have hY_meas : Measurable Y := measurable_shiftedStream hX_meas hτ₁.measurable'
  obtain ⟨hBp_meas, hBp_indep, hBp_law, _, _, _, _⟩ := split_prod_stream hY_meas hsm.1
  have hBp_eq : (fun j ω ↦ (Y ω j).1) = B_post := by
    ext j ω
    simp [Y, X, B_post, bernoulliHittingTime_def]
  rw [hBp_eq] at hBp_meas hBp_indep hBp_law
  have hk₁_spec := gbasSampleSize_spec (Real.sqrt_pos.mpr hε0) (half_pos hδ0)
  have hsum_law := gbasStreamSum_hasLaw_gammaMeasure hp hp1 hB_meas hB_indep hB hA_meas hA_indep
    hA hBA_indep (by omega : 1 ≤ k₁)
  have hpHat₁_stopped : @Measurable Ω ℝ hτ₁.measurableSpace _ pHat₁ := by
    have heq : pHat₁ = (fun x : ℝ ↦ ((k₁ : ℝ) - 1) / x) ∘ gbasStreamSum B A k₁ := by
      ext ω
      simp [pHat₁, gbasEstimator_def]
    rw [heq]
    exact @Measurable.comp Ω ℝ ℝ hτ₁.measurableSpace _ _ _ _
      (measurable_const.div measurable_id) (measurable_gbasStreamSum_stopped hB_meas hA_meas k₁)
  have hpHat₁_meas : Measurable pHat₁ :=
    hpHat₁_stopped.mono (fun s hs ↦ (iSup_le fun t ↦ (streamFiltration X hX_meas).le t) s hs.1)
      le_rfl
  have hpHat₁_pos : ∀ᵐ ω ∂P, 0 < pHat₁ ω := by
    have hk₁_sub_pos : 0 < (k₁ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₁_spec.1
      linarith
    filter_upwards [ae_of_ae_map hsum_law.aemeasurable
      (hsum_law.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure (k₁ : ℝ) p)] with ω hM
    simp only [pHat₁, gbasEstimator_def]
    exact div_pos hk₁_sub_pos hM
  have hStage1 : IsRas p (Real.sqrt ε) (δ / 2) P pHat₁ :=
    gbasSampleSize_isRas hp (Real.sqrt_pos.mpr hε0) (half_pos hδ0) hsum_law
  have hIndep_Y : IndepFun pHat₁ Y P := hsm.2 hpHat₁_stopped
  choose f hf_meas hf_eq using fun k ↦ exists_measurable_bernoulliHittingTime_comp B_post k
  let gT : (ℕ → ℕ × ℝ) → (ℕ → ℕ) := fun z k ↦ f k fun j ↦ (z j).1
  have hgT_meas : Measurable gT := measurable_pi_iff.mpr fun k ↦
    (hf_meas k).comp (measurable_pi_iff.mpr fun j ↦ measurable_fst.comp (measurable_pi_apply j))
  have hgT_eq : (fun ω k ↦ bernoulliHittingTime B_post k ω) = gT ∘ Y := by
    ext ω k
    simp only [gT, Function.comp_apply]
    have h1 := congrFun (hf_eq k) ω
    simpa [B_post, Y, X, bernoulliHittingTime_def] using h1
  have hIndep_T : IndepFun pHat₁ (fun ω k ↦ bernoulliHittingTime B_post k ω) P := by
    rw [hgT_eq]
    exact hIndep_Y.comp measurable_id hgT_meas
  exact ⟨hBp_meas, hBp_indep, hBp_law, hpHat₁_meas, hpHat₁_pos, hStage1, hIndep_T⟩

/-- **Theorem 2.2 (`thm:unnamed-chunk-2`, `arXiv:2210.12861v1`) in the full stopping-time
filtration model**: running `GBAS` for Stage 1 and `DKLR` for Stage 2 on a single iid `Bernoulli(p)`
stream `B` with independent auxiliary `Exp(1)` stream `A` defines an a.e.-finite, integrable
stopping time `twoStageStoppingTime`, an `ℱ_τ`-measurable estimator `twoStageStreamEstimator`, and
an `(ε, δ)`-ras guarantee. -/
theorem twoStageDklr_stream_isStoppingTimeRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} {p ε δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A P)
    (hA : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P)
    (hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P) :
    let k₁ := gbasSampleSize (Real.sqrt ε) (δ / 2)
    IsStoppingTimeRas (streamFiltration (fun i ω ↦ (B i ω, A i ω))
        fun i ↦ (hB_meas i).prodMk (hA_meas i))
      p ε δ P (twoStageStoppingTime ε δ k₁ B A) (twoStageStreamEstimator ε δ k₁ B A) := by
  intro k₁
  let X : ℕ → Ω → ℕ × ℝ := fun i ω ↦ (B i ω, A i ω)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (hB_meas i).prodMk (hA_meas i)
  let ℱ := streamFiltration X hX_meas
  let B_post : ℕ → Ω → ℕ := fun j ω ↦ B (bernoulliHittingTime B k₁ ω + j) ω
  let pHat₁ : Ω → ℝ := fun ω ↦ gbasEstimator k₁ (gbasStreamSum B A k₁ ω)
  let a : Ω → ℝ := fun ω ↦ twoStageLowerBound ε (pHat₁ ω)
  let K : Ω → ℕ := fun ω ↦ twoStageSampleSize ε δ (a ω)
  let K_bound := twoStageSampleSizeBound ε δ
  obtain ⟨hBp_meas, hBp_indep, hBp_law, hpHat₁_meas, hpHat₁_pos, hStage1, hIndep⟩ :=
    twoStage_stage1_strongMarkov hp hp1 hε0 hδ0 hB_meas hB_indep hB hA_meas hA_indep hA hBA_indep
  have h1sq_pos : 0 < 1 + Real.sqrt ε := by positivity
  have hk₁_spec := gbasSampleSize_spec (Real.sqrt_pos.mpr hε0) (half_pos hδ0)
  have hτ : IsStoppingTime ℱ (twoStageStoppingTime ε δ k₁ B A) :=
    isStoppingTime_twoStageStoppingTime ε δ k₁ hB_meas hA_meas
  have hfin₁ := ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hB_indep hB k₁
  have hfin_bnd := ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hB_indep hB (k₁ + K_bound)
  have hfin : ∀ᵐ ω ∂P, twoStageStoppingTime ε δ k₁ B A ω ≠ ⊤ := by
    filter_upwards [hfin₁, hfin_bnd, hpHat₁_pos] with ω h1 hBnd hpos
    rw [twoStageStoppingTime_def]
    dsimp only
    rw [ite_eq_right (fun h ↦ False.elim (h1 h))]
    split_ifs with ha1
    · exact h1
    · have ha_pos : 0 < a ω := by
        simpa only [a, twoStageLowerBound_def] using div_pos hpos h1sq_pos
      have hK_le : K ω ≤ K_bound :=
        twoStageSampleSize_le_bound hε0 hε1 ha_pos (lt_of_not_ge ha1) hδ0
      have hmono := bernoulliHittingTimeTop_mono B (Nat.add_le_add_left hK_le k₁) ω
      exact ne_top_of_le_ne_top hBnd hmono
  have hT_stopped_meas : @Measurable Ω ℕ hτ.measurableSpace _
      (fun ω ↦ (twoStageStoppingTime ε δ k₁ B A ω).untopD 0) := measurable_untopD_stopped hτ
  have hT_meas : Measurable
      (fun ω ↦ (((twoStageStoppingTime ε δ k₁ B A ω).untopD 0 : ℕ) : ℝ)) :=
    measurable_from_nat.comp
      (hT_stopped_meas.mono (fun s hs ↦ (iSup_le fun t ↦ ℱ.le t) s hs.1) le_rfl)
  have hint_bnd := integrable_bernoulliHittingTime hp hp1 hB_meas hB_indep hB (k₁ + K_bound)
  have hint : Integrable (fun ω ↦ (((twoStageStoppingTime ε δ k₁ B A ω).untopD 0 : ℕ) : ℝ)) P := by
    refine Integrable.mono' hint_bnd hT_meas.aestronglyMeasurable ?_
    filter_upwards [hfin₁, hfin_bnd, hpHat₁_pos] with ω h1 hBnd hpos
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), twoStageStoppingTime_def]
    dsimp only
    rw [ite_eq_right (fun h ↦ False.elim (h1 h))]
    have hle_top : (if 1 ≤ a ω then bernoulliHittingTimeTop B k₁ ω
        else bernoulliHittingTimeTop B (k₁ + K ω) ω) ≤
        bernoulliHittingTimeTop B (k₁ + K_bound) ω := by
      split_ifs with ha1
      · exact bernoulliHittingTimeTop_mono B (Nat.le_add_right k₁ K_bound) ω
      · have ha_pos : 0 < a ω := by
          simpa only [a, twoStageLowerBound_def] using div_pos hpos h1sq_pos
        exact bernoulliHittingTimeTop_mono B
          (Nat.add_le_add_left (twoStageSampleSize_le_bound hε0 hε1 ha_pos (lt_of_not_ge ha1) hδ0)
            k₁) ω
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hBnd
    have hne_lhs : (if 1 ≤ a ω then bernoulliHittingTimeTop B k₁ ω
        else bernoulliHittingTimeTop B (k₁ + K ω) ω) ≠ ⊤ := ne_top_of_le_ne_top hBnd hle_top
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne_lhs
    have hmn : m ≤ n := WithTop.coe_le_coe.mp (hm ▸ hn ▸ hle_top)
    have hun1 : (if 1 ≤ a ω then bernoulliHittingTimeTop B k₁ ω
        else bernoulliHittingTimeTop B (k₁ + K ω) ω).untopD 0 = m := by rw [← hm]; rfl
    have hun2 : bernoulliHittingTime B (k₁ + K_bound) ω = n := by
      rw [bernoulliHittingTime_def, ← hn]; rfl
    rw [hun1, hun2]
    exact_mod_cast hmn
  have hsup_meas : @Measurable Ω ℝ (⨆ t, ℱ t) _ (twoStageStreamEstimator ε δ k₁ B A) := by
    have ha_sup : @Measurable Ω ℝ (⨆ t, ℱ t) _ a :=
      measurable_twoStageLowerBound_gbas ε k₁ (measurable_gbasStreamSum_sup hB_meas hA_meas k₁)
    have hK_sup : @Measurable Ω ℕ (⨆ t, ℱ t) _ K :=
      @Measurable.comp Ω ℝ ℕ (⨆ t, ℱ t) _ _ _ _ (measurable_twoStageSampleSize ε δ) ha_sup
    have hT_sup : ∀ m, @Measurable Ω ℕ (⨆ t, ℱ t) _ (bernoulliHittingTime B m) := fun m ↦
      measurable_bernoulliHittingTime_sup hB_meas hA_meas m
    have hTK_sup : @Measurable Ω ℕ (⨆ t, ℱ t) _ (fun ω ↦ bernoulliHittingTime B (k₁ + K ω) ω) := by
      intro s hs
      have hpre : (fun ω ↦ bernoulliHittingTime B (k₁ + K ω) ω) ⁻¹' s =
          ⋃ k₂ : ℕ, ({ω | K ω = k₂} ∩ bernoulliHittingTime B (k₁ + k₂) ⁻¹' s) := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨K ω, rfl, h⟩, fun ⟨k₂, hk₂, h⟩ ↦ hk₂ ▸ h⟩
      rw [hpre]
      exact measurableSet_iUnion_with _ fun k₂ ↦
        (hK_sup (measurableSet_singleton k₂)).inter (hT_sup (k₁ + k₂) hs)
    have hsub_meas : Measurable (fun q : ℕ × ℕ ↦ ((q.1 - q.2 : ℕ) : ℝ)) :=
      measurable_from_nat.comp (measurable_of_countable _)
    have hdiff_sup : @Measurable Ω ℝ (⨆ t, ℱ t) _
        (fun ω ↦ ((bernoulliHittingTime B (k₁ + K ω) ω -
          bernoulliHittingTime B k₁ ω : ℕ) : ℝ)) :=
      @Measurable.comp Ω (ℕ × ℕ) ℝ (⨆ t, ℱ t) _ _ _ _ hsub_meas
        (measurable_prodMk_with hTK_sup (hT_sup k₁))
    have hdiv_sup := measurable_dklr_div_with hK_sup hdiff_sup
    have heq_est : twoStageStreamEstimator ε δ k₁ B A = fun ω ↦
        if 1 ≤ a ω then 1
        else dklrEstimator (K ω) ((bernoulliHittingTime B (k₁ + K ω) ω -
          bernoulliHittingTime B k₁ ω : ℕ) : ℝ) := by
      ext ω
      simp [twoStageStreamEstimator_def, a, pHat₁, K]
    rw [heq_est]
    exact measurable_ite_with (ha_sup (measurableSet_Ici (a := (1 : ℝ)))) measurable_const hdiv_sup
  have hm_stopped : @Measurable Ω ℝ hτ.measurableSpace _ (twoStageStreamEstimator ε δ k₁ B A) := by
    refine measurable_stopped_of_measurable_of_eqOn hτ hsup_meas fun t ↦ ?_
    obtain ⟨g₁, hg₁_meas, hg₁_eq⟩ := measurable_gbasStreamSum_on_le hB_meas hA_meas k₁ t
    choose T_t hT_t_meas hT_t_eq using fun m ↦
      measurable_bernoulliHittingTime_on_le hB_meas hA_meas m t
    let a_g : Ω → ℝ := fun ω ↦ twoStageLowerBound ε (gbasEstimator k₁ (g₁ ω))
    let K_g : Ω → ℕ := fun ω ↦ twoStageSampleSize ε δ (a_g ω)
    have ha_g : Measurable[ℱ t] a_g := measurable_twoStageLowerBound_gbas ε k₁ hg₁_meas
    have hK_g : Measurable[ℱ t] K_g :=
      @Measurable.comp Ω ℝ ℕ (ℱ t) _ _ _ _ (measurable_twoStageSampleSize ε δ) ha_g
    have hTK_g : Measurable[ℱ t] (fun ω ↦ T_t (k₁ + K_g ω) ω) := by
      intro s hs
      have hpre : (fun ω ↦ T_t (k₁ + K_g ω) ω) ⁻¹' s =
          ⋃ k₂ : ℕ, ({ω | K_g ω = k₂} ∩ T_t (k₁ + k₂) ⁻¹' s) := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨K_g ω, rfl, h⟩, fun ⟨k₂, hk₂, h⟩ ↦ hk₂ ▸ h⟩
      rw [hpre]
      exact measurableSet_iUnion_with _ fun k₂ ↦
        (hK_g (measurableSet_singleton k₂)).inter (hT_t_meas (k₁ + k₂) hs)
    have hsub_meas : Measurable (fun q : ℕ × ℕ ↦ ((q.1 - q.2 : ℕ) : ℝ)) :=
      measurable_from_nat.comp (measurable_of_countable _)
    have hdiff_g : Measurable[ℱ t] (fun ω ↦ ((T_t (k₁ + K_g ω) ω - T_t k₁ ω : ℕ) : ℝ)) :=
      @Measurable.comp Ω (ℕ × ℕ) ℝ (ℱ t) _ _ _ _ hsub_meas
        (measurable_prodMk_with hTK_g (hT_t_meas k₁))
    have hdiv_g := measurable_dklr_div_with hK_g hdiff_g
    refine ⟨fun ω ↦ if 1 ≤ a_g ω then 1 else
        dklrEstimator (K_g ω) ((T_t (k₁ + K_g ω) ω - T_t k₁ ω : ℕ) : ℝ),
      measurable_ite_with (ha_g (measurableSet_Ici (a := (1 : ℝ)))) measurable_const hdiv_g,
      fun ω hω ↦ ?_⟩
    have hτ₁_le : bernoulliHittingTimeTop B k₁ ω ≤ (t : WithTop ℕ) := by
      rw [twoStageStoppingTime_def] at hω
      dsimp only at hω
      split_ifs at hω with htop ha1
      · simp at hω
      · exact hω
      · exact (bernoulliHittingTimeTop_mono B (Nat.le_add_right k₁ _) ω).trans hω
    have htop1 : bernoulliHittingTimeTop B k₁ ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hτ₁_le
    have hg1 : g₁ ω = gbasStreamSum B A k₁ ω := (hg₁_eq ω hτ₁_le).symm
    have ha_eq : a_g ω = a ω := by simp [a_g, a, pHat₁, hg1]
    have hK_eq : K_g ω = K ω := by simp [K_g, K, ha_eq]
    rw [twoStageStreamEstimator_def]
    change (if 1 ≤ a ω then 1
        else dklrEstimator (K ω) ((bernoulliHittingTime B (k₁ + K ω) ω -
          bernoulliHittingTime B k₁ ω : ℕ) : ℝ)) = _
    rw [← ha_eq]
    split_ifs with ha1
    · simp [ha1]
    · have hτ₁₂_le : bernoulliHittingTimeTop B (k₁ + K ω) ω ≤ (t : WithTop ℕ) := by
        rw [twoStageStoppingTime_def] at hω
        dsimp only at hω
        rw [ite_eq_right (fun h ↦ False.elim (htop1 h)),
          ite_eq_right (fun h ↦ ha1 (ha_eq.symm ▸ h))] at hω
        exact hω
      have hT1 : bernoulliHittingTime B k₁ ω = T_t k₁ ω := hT_t_eq k₁ ω hτ₁_le
      have hT12 : bernoulliHittingTime B (k₁ + K ω) ω = T_t (k₁ + K_g ω) ω :=
        hK_eq ▸ hT_t_eq (k₁ + K ω) ω hτ₁₂_le
      simp [ha1, hK_eq, hT1, hT12]
  have hS₂_law : ∀ k, 1 ≤ k →
      HasLaw (fun ω ↦ bernoulliHittingTime B_post k ω) (shiftedNegBinMeasure k p) P :=
    fun k hk ↦ hasLaw_bernoulliHittingTime_shiftedNegBin hp hp1 hBp_meas hBp_indep hBp_law hk
  have hras_model := twoStageDklr_negBin_isRas hp hp1 hε0 hε1 hδ0 hpHat₁_meas hpHat₁_pos hStage1
    hS₂_law hIndep
  have hae_est : twoStageStreamEstimator ε δ k₁ B A =ᵐ[P] fun ω ↦
      if 1 ≤ twoStageLowerBound ε (pHat₁ ω) then 1
      else
        let k := twoStageSampleSize ε δ (twoStageLowerBound ε (pHat₁ ω))
        dklrEstimator k (bernoulliHittingTime B_post k ω : ℝ) := by
    filter_upwards [ae_zero_or_one_bernoulliStream hp hp1 hB, hfin₁, hfin_bnd, hpHat₁_pos] with
      ω h01 h1 hBnd hpos
    rw [twoStageStreamEstimator_def]
    dsimp only
    split_ifs with ha1
    · rfl
    · have ha_pos : 0 < a ω := by
        simpa only [a, twoStageLowerBound_def] using div_pos hpos h1sq_pos
      have ha_lt1 : a ω < 1 := lt_of_not_ge ha1
      have hK_spec := twoStageSampleSize_spec hε0 hε1 ha_pos ha_lt1 hδ0
      have hK_le : K ω ≤ K_bound := twoStageSampleSize_le_bound hε0 hε1 ha_pos ha_lt1 hδ0
      have hfin2 : bernoulliHittingTimeTop B (k₁ + K ω) ω ≠ ⊤ :=
        ne_top_of_le_ne_top hBnd
          (bernoulliHittingTimeTop_mono B (Nat.add_le_add_left hK_le k₁) ω)
      obtain ⟨hadd, _⟩ := bernoulliHittingTime_add_of_zero_or_one
        (Nat.le_trans (by decide : 1 ≤ 2) hk₁_spec.1)
        (Nat.le_trans (by decide : 1 ≤ 2) hK_spec.1) h01 h1 hfin2
      have hsub : bernoulliHittingTime B (k₁ + K ω) ω - bernoulliHittingTime B k₁ ω =
          bernoulliHittingTime B_post (K ω) ω := by
        dsimp only [B_post]
        rw [hadd, Nat.add_sub_cancel_left]
      rw [hsub]
  have hras : IsRas p ε δ P (twoStageStreamEstimator ε δ k₁ B A) := by
    rw [isRas_iff] at hras_model ⊢
    have hset_ae : {ω | |twoStageStreamEstimator ε δ k₁ B A ω / p - 1| > ε} =ᵐ[P]
        {ω | |(if 1 ≤ twoStageLowerBound ε (pHat₁ ω) then 1
          else
            let k := twoStageSampleSize ε δ (twoStageLowerBound ε (pHat₁ ω))
            dklrEstimator k (bernoulliHittingTime B_post k ω : ℝ)) / p - 1| > ε} := by
      filter_upwards [hae_est] with ω hω
      simp [hω]
    rwa [Measure.real, measure_congr hset_ae, ← Measure.real]
  exact IsStoppingTimeRas.mk hτ hfin hint hm_stopped hras

/-- Exact expected sample complexity of `two_stage_dklr` in the Bernoulli-stream model
(`arXiv:2210.12861v1`, §2): `𝔼[T₁ + T₂] = k₁ / p + 𝔼[𝟏(a < 1) · K(a)] / p`, where
`a = gbasEstimator k₁ (gbasStreamSum B A k₁) / (1 + √ε)`. -/
theorem integral_twoStageStoppingTime_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} {p ε δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A P)
    (hA : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P)
    (hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P) :
    let k₁ := gbasSampleSize (Real.sqrt ε) (δ / 2)
    let a : Ω → ℝ := fun ω ↦
      twoStageLowerBound ε (gbasEstimator k₁ (gbasStreamSum B A k₁ ω))
    ∫ ω, (((twoStageStoppingTime ε δ k₁ B A ω).untopD 0 : ℕ) : ℝ) ∂P =
      (k₁ : ℝ) / p +
        (∫ ω, (if a ω < 1 then (twoStageSampleSize ε δ (a ω) : ℝ) else 0) ∂P) / p := by
  intro k₁ a
  let B_post : ℕ → Ω → ℕ := fun j ω ↦ B (bernoulliHittingTime B k₁ ω + j) ω
  let pHat₁ : Ω → ℝ := fun ω ↦ gbasEstimator k₁ (gbasStreamSum B A k₁ ω)
  let K : Ω → ℕ := fun ω ↦ twoStageSampleSize ε δ (a ω)
  let K_bound := twoStageSampleSizeBound ε δ
  obtain ⟨hBp_meas, hBp_indep, hBp_law, hpHat₁_meas, hpHat₁_pos, _, hIndep⟩ :=
    twoStage_stage1_strongMarkov hp hp1 hε0 hδ0 hB_meas hB_indep hB hA_meas hA_indep hA hBA_indep
  have h1sq_pos : 0 < 1 + Real.sqrt ε := by positivity
  have hk₁_spec := gbasSampleSize_spec (Real.sqrt_pos.mpr hε0) (half_pos hδ0)
  have hlb_meas : Measurable (twoStageLowerBound ε) := by
    have hfun : twoStageLowerBound ε = fun x : ℝ ↦ x / (1 + Real.sqrt ε) :=
      funext (twoStageLowerBound_def ε)
    rw [hfun]
    exact measurable_id.div_const _
  have ha_meas : Measurable a := hlb_meas.comp hpHat₁_meas
  have hK_meas : Measurable K := (measurable_twoStageSampleSize ε δ).comp ha_meas
  have hIndep_a : IndepFun a (fun ω k ↦ bernoulliHittingTime B_post k ω) P :=
    hIndep.comp hlb_meas measurable_id
  let u : ℕ → Ω → ℝ := fun k₂ ω ↦ if a ω < 1 ∧ K ω = k₂ then 1 else 0
  let v : ℕ → Ω → ℝ := fun k₂ ω ↦ (bernoulliHittingTime B_post k₂ ω : ℝ)
  have hu_meas (k₂ : ℕ) : Measurable (u k₂) :=
    Measurable.ite ((ha_meas measurableSet_Iio).inter (hK_meas (measurableSet_singleton k₂)))
      measurable_const measurable_const
  have hu_int (k₂ : ℕ) : Integrable (u k₂) P :=
    Integrable.of_bound (hu_meas k₂).aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      dsimp only [u]
      split_ifs <;> norm_num)
  have hv_meas (k₂ : ℕ) : Measurable (v k₂) := by
    obtain ⟨f, hf_meas, hf_eq⟩ := exists_measurable_bernoulliHittingTime_comp B_post k₂
    change Measurable (fun ω ↦ (bernoulliHittingTime B_post k₂ ω : ℝ))
    rw [hf_eq]
    exact measurable_from_nat.comp (hf_meas.comp (measurable_pi_iff.mpr hBp_meas))
  have hv_int (k₂ : ℕ) : Integrable (v k₂) P :=
    integrable_bernoulliHittingTime hp hp1 hBp_meas hBp_indep hBp_law k₂
  have huv_indep (k₂ : ℕ) : IndepFun (u k₂) (v k₂) P := by
    let g_u : ℝ → ℝ := fun r ↦ if r < 1 ∧ twoStageSampleSize ε δ r = k₂ then 1 else 0
    let g_v : (ℕ → ℕ) → ℝ := fun s ↦ (s k₂ : ℝ)
    have hgu : Measurable g_u := Measurable.ite
      (measurableSet_Iio.inter ((measurable_twoStageSampleSize ε δ) (measurableSet_singleton k₂)))
      measurable_const measurable_const
    have hgv : Measurable g_v := measurable_from_nat.comp (measurable_pi_apply k₂)
    exact hIndep_a.comp hgu hgv
  have huv_int (k₂ : ℕ) : Integrable (fun ω ↦ u k₂ ω * v k₂ ω) P := by
    simpa [Pi.mul_def] using (huv_indep k₂).integrable_mul (hu_int k₂) (hv_int k₂)
  have hfin₁ := ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hB_indep hB k₁
  have hfin_bnd := ae_ne_top_bernoulliHittingTimeTop hp hp1 hB_meas hB_indep hB (k₁ + K_bound)
  have hae_T : (fun ω ↦ (((twoStageStoppingTime ε δ k₁ B A ω).untopD 0 : ℕ) : ℝ)) =ᵐ[P]
      fun ω ↦ (bernoulliHittingTime B k₁ ω : ℝ) +
        ∑ k₂ ∈ Finset.range (K_bound + 1), u k₂ ω * v k₂ ω := by
    filter_upwards [ae_zero_or_one_bernoulliStream hp hp1 hB, hfin₁, hfin_bnd, hpHat₁_pos] with
      ω h01 h1 hBnd hpos
    rw [twoStageStoppingTime_def]
    dsimp only
    rw [ite_eq_right (fun h ↦ False.elim (h1 h))]
    split_ifs with ha1
    · have hun : (bernoulliHittingTimeTop B k₁ ω).untopD 0 = bernoulliHittingTime B k₁ ω := by
        rw [bernoulliHittingTime_def]
      have hna : ¬ a ω < 1 := not_lt.mpr ha1
      have hsum0 : (∑ k₂ ∈ Finset.range (K_bound + 1), u k₂ ω * v k₂ ω) = 0 :=
        Finset.sum_eq_zero fun k₂ _ ↦ by simp [u, hna]
      rw [hun, hsum0, add_zero]
    · have ha_pos : 0 < a ω := by
        simpa only [a, twoStageLowerBound_def] using div_pos hpos h1sq_pos
      have ha_lt1 : a ω < 1 := lt_of_not_ge ha1
      have hK_spec := twoStageSampleSize_spec hε0 hε1 ha_pos ha_lt1 hδ0
      have hK_le : K ω ≤ K_bound := twoStageSampleSize_le_bound hε0 hε1 ha_pos ha_lt1 hδ0
      have hfin2 : bernoulliHittingTimeTop B (k₁ + K ω) ω ≠ ⊤ :=
        ne_top_of_le_ne_top hBnd
          (bernoulliHittingTimeTop_mono B (Nat.add_le_add_left hK_le k₁) ω)
      obtain ⟨hadd, _⟩ := bernoulliHittingTime_add_of_zero_or_one
        (Nat.le_trans (by decide : 1 ≤ 2) hk₁_spec.1)
        (Nat.le_trans (by decide : 1 ≤ 2) hK_spec.1) h01 h1 hfin2
      have hun : (bernoulliHittingTimeTop B (k₁ + K ω) ω).untopD 0 =
          bernoulliHittingTime B (k₁ + K ω) ω := by rw [bernoulliHittingTime_def]
      have hsum_K : (∑ k₂ ∈ Finset.range (K_bound + 1), u k₂ ω * v k₂ ω) = v (K ω) ω := by
        have hmem : K ω ∈ Finset.range (K_bound + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le)
        rw [Finset.sum_eq_single (K ω)]
        · simp [u, ha_lt1]
        · intro k₂ _ hk₂
          simp [u, hk₂.symm]
        · intro hnot
          exact False.elim (hnot hmem)
      rw [hun, hadd, hsum_K]
      simp only [v, Nat.cast_add]
      rfl
  have hT₁_int : Integrable (fun ω ↦ (bernoulliHittingTime B k₁ ω : ℝ)) P :=
    integrable_bernoulliHittingTime hp hp1 hB_meas hB_indep hB k₁
  have hT₁_exp : ∫ ω, (bernoulliHittingTime B k₁ ω : ℝ) ∂P = (k₁ : ℝ) / p :=
    integral_bernoulliHittingTime_eq hp hp1 hB_meas hB_indep hB k₁
  have hterm_exp (k₂ : ℕ) :
      ∫ ω, u k₂ ω * v k₂ ω ∂P = (∫ ω, u k₂ ω * (k₂ : ℝ) ∂P) / p := by
    have hmul := (huv_indep k₂).integral_fun_mul_eq_mul_integral
      (hu_meas k₂).aestronglyMeasurable (hv_meas k₂).aestronglyMeasurable
    have hv_exp : ∫ ω, v k₂ ω ∂P = (k₂ : ℝ) / p :=
      integral_bernoulliHittingTime_eq hp hp1 hBp_meas hBp_indep hBp_law k₂
    change ∫ ω, u k₂ ω * v k₂ ω ∂P = (∫ ω, u k₂ ω ∂P) * ∫ ω, v k₂ ω ∂P at hmul
    rw [hmul, hv_exp, integral_mul_const]
    ring
  have hae_K : (fun ω ↦ ∑ k₂ ∈ Finset.range (K_bound + 1), u k₂ ω * (k₂ : ℝ)) =ᵐ[P]
      fun ω ↦ if a ω < 1 then (K ω : ℝ) else 0 := by
    filter_upwards [hpHat₁_pos] with ω hpos
    by_cases ha1 : a ω < 1
    · have ha_pos : 0 < a ω := by
        simpa only [a, twoStageLowerBound_def] using div_pos hpos h1sq_pos
      have hK_le : K ω ≤ K_bound := twoStageSampleSize_le_bound hε0 hε1 ha_pos ha1 hδ0
      have hmem : K ω ∈ Finset.range (K_bound + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hK_le)
      rw [ite_eq_left ha1, Finset.sum_eq_single (K ω)]
      · simp [u, ha1]
      · intro k₂ _ hk₂
        simp [u, hk₂.symm]
      · intro hnot
        exact False.elim (hnot hmem)
    · rw [ite_eq_right (fun h ↦ False.elim (ha1 h))]
      exact Finset.sum_eq_zero fun k₂ _ ↦ by simp [u, ha1]
  rw [integral_congr_ae hae_T,
    integral_add hT₁_int (integrable_finsetSum _ fun k₂ _ ↦ huv_int k₂),
    hT₁_exp, integral_finsetSum _ fun k₂ _ ↦ huv_int k₂]
  simp_rw [hterm_exp, ← Finset.sum_div,
    ← integral_finsetSum _ fun k₂ _ ↦ (hu_int k₂).mul_const (k₂ : ℝ),
    integral_congr_ae hae_K]
  rfl

/-- Uniform expected sample complexity upper bound for `two_stage_dklr` (`arXiv:2210.12861v1`, §2):
`𝔼[T₁ + T₂] ≤ (k₁ + twoStageSampleSizeBound ε δ) / p`. -/
theorem integral_twoStageStoppingTime_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℕ} {A : ℕ → Ω → ℝ} {p ε δ : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hB_meas : ∀ i, Measurable (B i)) (hB_indep : iIndepFun B P)
    (hB : ∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P)
    (hA_meas : ∀ i, Measurable (A i)) (hA_indep : iIndepFun A P)
    (hA : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P)
    (hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P) :
    let k₁ := gbasSampleSize (Real.sqrt ε) (δ / 2)
    ∫ ω, (((twoStageStoppingTime ε δ k₁ B A ω).untopD 0 : ℕ) : ℝ) ∂P ≤
      ((k₁ : ℝ) + (twoStageSampleSizeBound ε δ : ℝ)) / p := by
  intro k₁
  let pHat₁ : Ω → ℝ := fun ω ↦ gbasEstimator k₁ (gbasStreamSum B A k₁ ω)
  let a : Ω → ℝ := fun ω ↦ twoStageLowerBound ε (pHat₁ ω)
  obtain ⟨_, _, _, hpHat₁_meas, hpHat₁_pos, _, _⟩ :=
    twoStage_stage1_strongMarkov hp hp1 hε0 hδ0 hB_meas hB_indep hB hA_meas hA_indep hA hBA_indep
  have h1sq_pos : 0 < 1 + Real.sqrt ε := by positivity
  have hlb_meas : Measurable (twoStageLowerBound ε) := by
    have hfun : twoStageLowerBound ε = fun x : ℝ ↦ x / (1 + Real.sqrt ε) :=
      funext (twoStageLowerBound_def ε)
    rw [hfun]
    exact measurable_id.div_const _
  have ha_meas : Measurable a := hlb_meas.comp hpHat₁_meas
  have hK_meas : Measurable (fun ω ↦ twoStageSampleSize ε δ (a ω)) :=
    (measurable_twoStageSampleSize ε δ).comp ha_meas
  have hf_meas : Measurable fun ω ↦
      if a ω < 1 then (twoStageSampleSize ε δ (a ω) : ℝ) else 0 :=
    Measurable.ite (ha_meas measurableSet_Iio) (measurable_from_nat.comp hK_meas) measurable_const
  have hae_le : (fun ω ↦ if a ω < 1 then (twoStageSampleSize ε δ (a ω) : ℝ) else 0) ≤ᵐ[P]
      fun _ ↦ (twoStageSampleSizeBound ε δ : ℝ) := by
    filter_upwards [hpHat₁_pos] with ω hpos
    split_ifs with ha1
    · have ha_pos : 0 < pHat₁ ω / (1 + Real.sqrt ε) := div_pos hpos h1sq_pos
      have ha1' : pHat₁ ω / (1 + Real.sqrt ε) < 1 := by
        simpa only [a, twoStageLowerBound_def] using ha1
      simpa only [a, twoStageLowerBound_def] using
        Nat.cast_le.mpr (twoStageSampleSize_le_bound hε0 hε1 ha_pos ha1' hδ0)
    · exact Nat.cast_nonneg _
  have hf_int : Integrable
      (fun ω ↦ if a ω < 1 then (twoStageSampleSize ε δ (a ω) : ℝ) else 0) P :=
    Integrable.mono' (integrable_const (twoStageSampleSizeBound ε δ : ℝ))
      hf_meas.aestronglyMeasurable (by
        filter_upwards [hae_le] with ω hle
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
        exact hle)
  have hint_le : ∫ ω, (if a ω < 1 then (twoStageSampleSize ε δ (a ω) : ℝ) else 0) ∂P ≤
      (twoStageSampleSizeBound ε δ : ℝ) := by
    have hmono := integral_mono_ae hf_int (integrable_const _) hae_le
    simpa [integral_const, Measure.real, measure_univ] using hmono
  rw [integral_twoStageStoppingTime_eq hp hp1 hε0 hε1 hδ0 hB_meas hB_indep hB hA_meas hA_indep hA
    hBA_indep, add_div]
  exact add_le_add_right (div_le_div_of_nonneg_right hint_le hp.le) _

/-- Non-vacuity witness for `twoStageDklr_stream_isStoppingTimeRas` and
`integral_twoStageStoppingTime_le` on the product space `(ℕ → ℕ) × (ℕ → ℝ)` equipped with
`Bernoulli(p)^ℕ × Exp(1)^ℕ`. -/
theorem exists_twoStageDklr_stream_witness {p ε δ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) :
    let k₁ := gbasSampleSize (Real.sqrt ε) (δ / 2)
    let P : Measure ((ℕ → ℕ) × (ℕ → ℝ)) :=
      (Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩).prod
        (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)
    ∃ (B : ℕ → (ℕ → ℕ) × (ℕ → ℝ) → ℕ) (A : ℕ → (ℕ → ℕ) × (ℕ → ℝ) → ℝ)
      (hB_meas : ∀ i, Measurable (B i)) (hA_meas : ∀ i, Measurable (A i)),
      IsProbabilityMeasure P ∧ iIndepFun B P ∧
        (∀ i, HasLaw (B i) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩) P) ∧
        iIndepFun A P ∧ (∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P) ∧
        IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P ∧
        IsStoppingTimeRas (streamFiltration (fun i ω ↦ (B i ω, A i ω))
            fun i ↦ (hB_meas i).prodMk (hA_meas i))
          p ε δ P (twoStageStoppingTime ε δ k₁ B A) (twoStageStreamEstimator ε δ k₁ B A) ∧
        ∫ ω, (((twoStageStoppingTime ε δ k₁ B A ω).untopD 0 : ℕ) : ℝ) ∂P ≤
          ((k₁ : ℝ) + (twoStageSampleSizeBound ε δ : ℝ)) / p := by
  intro k₁ P
  let μp := ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 ⟨p, hp.le, hp1⟩
  let μE := ProbabilityTheory.expMeasure (1 : ℝ)
  have : IsProbabilityMeasure μp := inferInstance
  have : IsProbabilityMeasure μE := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ μp) := inferInstance
  have : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ μE) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  let B : ℕ → (ℕ → ℕ) × (ℕ → ℝ) → ℕ := fun i ω ↦ ω.1 i
  let A : ℕ → (ℕ → ℕ) × (ℕ → ℝ) → ℝ := fun i ω ↦ ω.2 i
  have hB_meas : ∀ i, Measurable (B i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hA_meas : ∀ i, Measurable (A i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hB_law : ∀ i, HasLaw (B i) μp P := fun i ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μp) i).comp measurePreserving_fst).hasLaw
  have hA_law : ∀ i, HasLaw (A i) μE P := fun i ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μE) i).comp measurePreserving_snd).hasLaw
  have hB_indep : iIndepFun B P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hB_law (measurable_pi_iff.mpr hB_meas).aemeasurable).mpr
      measurePreserving_fst.hasLaw
  have hA_indep : iIndepFun A P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hA_law (measurable_pi_iff.mpr hA_meas).aemeasurable).mpr
      measurePreserving_snd.hasLaw
  have hBA_indep : IndepFun (fun ω i ↦ B i ω) (fun ω i ↦ A i ω) P := by
    change IndepFun (fun ω : (ℕ → ℕ) × (ℕ → ℝ) ↦ id ω.1) (fun ω ↦ id ω.2) P
    exact ProbabilityTheory.indepFun_prod measurable_id measurable_id
  exact ⟨B, A, hB_meas, hA_meas, inferInstance, hB_indep, hB_law, hA_indep, hA_law, hBA_indep,
    twoStageDklr_stream_isStoppingTimeRas hp hp1 hε0 hε1 hδ0 hB_meas hB_indep hB_law hA_meas
      hA_indep hA_law hBA_indep,
    integral_twoStageStoppingTime_le hp hp1 hε0 hε1 hδ0 hB_meas hB_indep hB_law hA_meas
      hA_indep hA_law hBA_indep⟩

end Papers.arxiv_2210_12861

end
