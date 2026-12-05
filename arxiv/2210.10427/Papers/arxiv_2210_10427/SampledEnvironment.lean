module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10427.ContinuousWalkDefs

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Count
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Sampled Discrete Environment at Poisson Clock Times: Stationarity and Reversibility

This module proves part (1) of Lemma 3 of `arxiv-2210.10427` (L247, L257): when `η`
is a right-continuous, pointwise-measurable continuous-time Boolean spin environment independent of
a unit-rate Poisson point process `M = (T_n)_{n ∈ ℕ}`, the sampled process
`\sigma_n = \eta_{T_n}` inherits both space-time stationarity and time reversibility.

## Main declarations

- `Papers.«arxiv-2210.10427».isStationaryDiscreteEnv_sigmaEnv`: space-time stationarity of
  `\sigma_n = \eta_{T_n}` (Lemma 3(1)).
- `Papers.«arxiv-2210.10427».isReversibleDiscreteEnv_sigmaEnv`: time-reversibility of
  `\sigma_n = \eta_{T_n}` (Lemma 3(1)).

## Source correspondence

- `antisymmetry.tex`:
  - Section 4, Lemma 3(1) (L247, L257): `isStationaryDiscreteEnv_sigmaEnv`,
    `isReversibleDiscreteEnv_sigmaEnv`.
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### Stationarity and reversibility of the sampled environment `\sigma_n = \eta_{T_n}` -/

section SampledEnvironment

private lemma isPoissonRandomMeasure_rate_one' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure ℝ≥0} (hM : IsPoissonRandomMeasure P M nnvolume) :
    IsPoissonRandomMeasure P M (ENNReal.ofReal 1 • nnvolume) := by
  simpa using hM

private lemma measure_evalDyadicLim_shift_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℤ → Bool} (hη_meas : ∀ t, Measurable (η t))
    (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hη_stat : IsStationaryContEnv P η) (r : ℝ≥0) (x : ℤ) (t_fn : ℕ → ℝ≥0)
    {B : Set (ℕ → ℤ → Bool)} (hB : MeasurableSet B) :
    (P.map (fun ω q ↦ η (dyadicGrid q) ω))
        {g | (fun s ↦ shiftConfig x (evalDyadicLim g (r + t_fn s))) ∈ B} =
      (P.map (fun ω q ↦ η (dyadicGrid q) ω))
        {g | (fun s ↦ evalDyadicLim g (t_fn s)) ∈ B} := by
  let g_dyadic : Ω → (ℕ × ℕ) → ℤ → Bool := fun ω q ↦ η (dyadicGrid q) ω
  have hg_dyad : Measurable g_dyadic := measurable_pi_iff.mpr fun q ↦ hη_meas (dyadicGrid q)
  let pick : (ℝ≥0 → ℤ → Bool) → (ℕ → ℤ → Bool) := fun ζ s ↦ ζ (t_fn s)
  have hpick : Measurable pick := measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (t_fn s)
  have hid := (hη_stat r x).comp hpick
  let mapL : ((ℕ × ℕ) → ℤ → Bool) → (ℕ → ℤ → Bool) :=
    fun g s ↦ shiftConfig x (evalDyadicLim g (r + t_fn s))
  let mapR : ((ℕ × ℕ) → ℤ → Bool) → (ℕ → ℤ → Bool) :=
    fun g s ↦ evalDyadicLim g (t_fn s)
  change (P.map g_dyadic) (mapL ⁻¹' B) = (P.map g_dyadic) (mapR ⁻¹' B)
  have hmapL : Measurable mapL := measurable_pi_iff.mpr fun s ↦
    (measurable_shiftConfig x).comp
      (measurable_evalDyadicLim.comp (measurable_id.prodMk measurable_const))
  have hmapR : Measurable mapR := measurable_pi_iff.mpr fun s ↦
    measurable_evalDyadicLim.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hg_dyad (hmapL hB), Measure.map_apply hg_dyad (hmapR hB),
    ← Set.preimage_comp, ← Set.preimage_comp]
  have hcompL : mapL ∘ g_dyadic = pick ∘ fun ω ↦ contEnvShift r x (fun s ↦ η s ω) := by
    ext ω s z
    simp only [mapL, g_dyadic, Function.comp_apply, pick, contEnvShift_apply]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  have hcompR : mapR ∘ g_dyadic = pick ∘ fun ω s ↦ η s ω := by
    ext ω s z
    simp only [mapR, g_dyadic, Function.comp_apply, pick]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  rw [hcompL, hcompR]
  exact hid.measure_mem_eq hB

private lemma measure_evalDyadicLim_rev_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℤ → Bool} (hη_meas : ∀ t, Measurable (η t))
    (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hη_rev : IsReversibleContEnv P η) {τ : ℝ≥0} (hτ : 0 < τ)
    {N : ℕ} {t_fn : Set.Icc (0 : ℕ) N → ℝ≥0} (ht_le : ∀ t, t_fn t ≤ τ)
    {B : Set (Set.Icc (0 : ℕ) N → ℤ → Bool)} (hB : MeasurableSet B) :
    (P.map (fun ω q ↦ η (dyadicGrid q) ω))
        {g | (fun t ↦ evalDyadicLim g (τ - t_fn t)) ∈ B} =
      (P.map (fun ω q ↦ η (dyadicGrid q) ω))
        {g | (fun t ↦ evalDyadicLim g (t_fn t)) ∈ B} := by
  let g_dyadic : Ω → (ℕ × ℕ) → ℤ → Bool := fun ω q ↦ η (dyadicGrid q) ω
  have hg_dyad : Measurable g_dyadic := measurable_pi_iff.mpr fun q ↦ hη_meas (dyadicGrid q)
  let pick : (Set.Icc (0 : ℝ≥0) τ → ℤ → Bool) → (Set.Icc (0 : ℕ) N → ℤ → Bool) :=
    fun ζ t ↦ ζ ⟨t_fn t, bot_le, ht_le t⟩
  have hpick : Measurable pick :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (⟨t_fn t, bot_le, ht_le t⟩ : Set.Icc 0 τ)
  have hid := (hη_rev τ hτ).comp hpick
  let mapL : ((ℕ × ℕ) → ℤ → Bool) → (Set.Icc (0 : ℕ) N → ℤ → Bool) :=
    fun g t ↦ evalDyadicLim g (τ - t_fn t)
  let mapR : ((ℕ × ℕ) → ℤ → Bool) → (Set.Icc (0 : ℕ) N → ℤ → Bool) :=
    fun g t ↦ evalDyadicLim g (t_fn t)
  change (P.map g_dyadic) (mapL ⁻¹' B) = (P.map g_dyadic) (mapR ⁻¹' B)
  have hmapL : Measurable mapL := measurable_pi_iff.mpr fun t ↦
    measurable_evalDyadicLim.comp (measurable_id.prodMk measurable_const)
  have hmapR : Measurable mapR := measurable_pi_iff.mpr fun t ↦
    measurable_evalDyadicLim.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hg_dyad (hmapL hB), Measure.map_apply hg_dyad (hmapR hB),
    ← Set.preimage_comp, ← Set.preimage_comp]
  have hcompL : mapL ∘ g_dyadic = pick ∘ fun ω ↦ contEnvRev τ (fun s ↦ η s ω) := by
    ext ω t z
    simp only [mapL, g_dyadic, Function.comp_apply, pick, contEnvRev_apply]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  have hcompR : mapR ∘ g_dyadic = pick ∘ fun ω ↦ contEnvRestrict τ (fun s ↦ η s ω) := by
    ext ω t z
    simp only [mapR, g_dyadic, Function.comp_apply, pick, contEnvRestrict_apply]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  rw [hcompL, hcompR]
  exact hid.measure_mem_eq hB

private lemma isProbabilityMeasure_map_real_toNNReal :
    IsProbabilityMeasure ((expMeasure (1 : ℝ)).map Real.toNNReal) := by
  have := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
  infer_instance

/-- **Stationarity of the sampled environment**: if `η` is a space-time stationary,
right-continuous dynamic Boolean environment independent of a unit-rate Poisson process `M`, then
`\sigma_n = \eta_{T_n}` is a space-time stationary discrete-time environment. -/
theorem isStationaryDiscreteEnv_sigmaEnv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℤ → Bool} {M : Ω → Measure ℝ≥0}
    (hη_meas : ∀ t, Measurable (η t))
    (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hη_stat : IsStationaryContEnv P η)
    (hM : IsPoissonRandomMeasure P M nnvolume)
    (hMη_indep : IndepFun M (fun ω t ↦ η t ω) P) :
    IsStationaryDiscreteEnv P (sigmaEnv η M) := by
  have := hM.isProbabilityMeasure
  have := isProbabilityMeasure_map_real_toNNReal
  have hM1 := isPoissonRandomMeasure_rate_one' hM
  have hmapΔ := hM1.map_interarrivalTime_eq_infinitePi zero_lt_one
  let g_dyadic : Ω → (ℕ × ℕ) → ℤ → Bool := fun ω q ↦ η (dyadicGrid q) ω
  have hg_dyad : Measurable g_dyadic := measurable_pi_iff.mpr fun q ↦ hη_meas (dyadicGrid q)
  let pickG : (ℝ≥0 → ℤ → Bool) → ((ℕ × ℕ) → ℤ → Bool) := fun ζ q ↦ ζ (dyadicGrid q)
  have hpickG : Measurable pickG := measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (dyadicGrid q)
  let Δ : Ω → ℕ → ℝ≥0 := fun ω n ↦ (M ω).interarrivalTime n
  have hΔ : Measurable Δ := Measure.measurable_interarrivalTime_pi.comp hM.measurable
  have hΔg_law : P.map (fun ω ↦ (Δ ω, g_dyadic ω)) = (P.map Δ).prod (P.map g_dyadic) :=
    (hMη_indep.comp Measure.measurable_interarrivalTime_pi hpickG).map_prod_eq_prod_map_map
      hΔ.aemeasurable hg_dyad.aemeasurable
  intro k x
  let splitΔ : (ℕ → ℝ≥0) → ℝ≥0 × (ℕ → ℝ≥0) := fun w ↦ (∑ i : Fin k, w i.1, fun i ↦ w (k + i))
  have hsplitΔ : Measurable splitΔ :=
    (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k + i))
  let Rω : Ω → ℝ≥0 := fun ω ↦ ∑ i : Fin k, Δ ω i.1
  have hRω : Measurable Rω := Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i.1).comp hΔ
  let tailω : Ω → ℕ → ℝ≥0 := fun ω i ↦ Δ ω (k + i)
  have htailω : Measurable tailω :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (k + i)).comp hΔ
  have htriple_law :
      P.map (fun ω ↦ (Rω ω, (tailω ω, g_dyadic ω))) =
        (P.map Rω).prod ((P.map Δ).prod (P.map g_dyadic)) := by
    have h1 : P.map (fun ω ↦ (splitΔ (Δ ω), g_dyadic ω)) =
        ((P.map Rω).prod (P.map Δ)).prod (P.map g_dyadic) := by
      have hind1 : IndepFun (fun ω ↦ splitΔ (Δ ω)) g_dyadic P :=
        hMη_indep.comp (hsplitΔ.comp Measure.measurable_interarrivalTime_pi) hpickG
      have hmp := hind1.map_prod_eq_prod_map_map
        (hsplitΔ.comp hΔ).aemeasurable hg_dyad.aemeasurable
      change P.map (fun ω ↦ (splitΔ (Δ ω), g_dyadic ω)) =
        (P.map fun ω ↦ splitΔ (Δ ω)).prod (P.map g_dyadic) at hmp
      rw [hmp]
      congr 1
      have hmap_split : P.map (fun ω ↦ splitΔ (Δ ω)) = (P.map Δ).map splitΔ :=
        (Measure.map_map hsplitΔ hΔ).symm
      rw [hmap_split, hmapΔ]
      have hdisj : Disjoint (Set.range (Fin.val : Fin k → ℕ)) (Set.range (k + ·)) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
        dsimp at hj
        have hi : i.1 < k := i.isLt
        omega
      let νExp := (expMeasure (1 : ℝ)).map Real.toNNReal
      have hsplit_pair :=
        infinitePi_map_pair_comp (fun _ : ℕ ↦ νExp) (add_right_injective k) hdisj
      let sumFin : ((Fin k → ℝ≥0) × (ℕ → ℝ≥0)) → ℝ≥0 × (ℕ → ℝ≥0) :=
        fun p ↦ (∑ i : Fin k, p.1 i, p.2)
      have hsumFin : Measurable sumFin :=
        (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst).prodMk
          measurable_snd
      let pairW : (ℕ → ℝ≥0) → (Fin k → ℝ≥0) × (ℕ → ℝ≥0) :=
        fun w ↦ (fun i : Fin k ↦ w i.1, fun i ↦ w (k + i))
      have hpairW : Measurable pairW :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k + i))
      have hcomp_sum :
          (Measure.infinitePi fun _ : ℕ ↦ νExp).map splitΔ =
            ((Measure.infinitePi fun _ : ℕ ↦ νExp).map fun w ↦ ∑ i : Fin k, w i.1).prod
              (Measure.infinitePi fun _ : ℕ ↦ νExp) := by
        have hseq : splitΔ = sumFin ∘ pairW := rfl
        rw [hseq, ← Measure.map_map hsumFin hpairW, hsplit_pair]
        let sumV : (Fin k → ℝ≥0) → ℝ≥0 := fun v ↦ ∑ i : Fin k, v i
        have hsumV : Measurable sumV := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
        let projK : (ℕ → ℝ≥0) → Fin k → ℝ≥0 := fun w i ↦ w i.1
        have hprojK : Measurable projK := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
        have hsum_eq : sumFin = Prod.map sumV id := rfl
        have hmm := (Measure.map_map (μ := Measure.infinitePi fun _ : ℕ ↦ νExp) hsumV hprojK).symm
        change (Measure.infinitePi fun _ : ℕ ↦ νExp).map (fun w ↦ ∑ i : Fin k, w i.1) =
          ((Measure.infinitePi fun _ : ℕ ↦ νExp).map projK).map sumV at hmm
        rw [hsum_eq, ← Measure.map_prod_map _ _ hsumV measurable_id, Measure.map_id, ← hmm]
      have hsumR := Measure.map_map (μ := P)
        (g := fun w : ℕ → ℝ≥0 ↦ ∑ i : Fin k, w i.1)
        (f := fun ω n ↦ (M ω).interarrivalTime n)
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i.1)
        (Measure.measurable_interarrivalTime_pi.comp hM.measurable)
      rw [hcomp_sum, ← hmapΔ, hsumR]
      rfl
    have heq : (fun ω ↦ (Rω ω, (tailω ω, g_dyadic ω))) =
        MeasurableEquiv.prodAssoc ∘ fun ω ↦ (splitΔ (Δ ω), g_dyadic ω) := rfl
    have hmap_assoc := Measure.map_map (μ := P) MeasurableEquiv.prodAssoc.measurable
      ((hsplitΔ.comp hΔ).prodMk hg_dyad)
    change (P.map (fun ω ↦ (splitΔ (Δ ω), g_dyadic ω))).map MeasurableEquiv.prodAssoc =
      P.map (MeasurableEquiv.prodAssoc ∘ fun ω ↦ (splitΔ (Δ ω), g_dyadic ω)) at hmap_assoc
    rw [heq, ← hmap_assoc, h1, Measure.prodAssoc_prod]
  let evalL : ℝ≥0 × ((ℕ → ℝ≥0) × ((ℕ × ℕ) → ℤ → Bool)) → (ℕ → ℤ → Bool) :=
    fun p s ↦ shiftConfig x (evalDyadicLim p.2.2 (p.1 + arrival (fun i w ↦ w i) (s + 1) p.2.1))
  let evalR : ((ℕ → ℝ≥0) × ((ℕ × ℕ) → ℤ → Bool)) → (ℕ → ℤ → Bool) :=
    fun p s ↦ evalDyadicLim p.2 (arrival (fun i w ↦ w i) (s + 1) p.1)
  have hevalL : Measurable evalL := measurable_pi_iff.mpr fun s ↦
    (measurable_shiftConfig x).comp (measurable_evalDyadicLim.comp
      ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.add ((measurable_arrival (fun i ↦ measurable_pi_apply i) (s + 1)).comp
          (measurable_fst.comp measurable_snd)))))
  have hevalR : Measurable evalR := measurable_pi_iff.mpr fun s ↦
    measurable_evalDyadicLim.comp (measurable_snd.prodMk
      ((measurable_arrival (fun i ↦ measurable_pi_apply i) (s + 1)).comp measurable_fst))
  have hmeas_lhs : Measurable fun ω ↦ discreteEnvShift k x (fun s ↦ sigmaEnv η M s ω) :=
    (measurable_discreteEnvShift k x).comp
      (measurable_pi_iff.mpr fun s ↦ measurable_sigmaEnv hη_meas hη_rc hM.measurable s)
  have hmeas_rhs : Measurable fun ω s ↦ sigmaEnv η M s ω :=
    measurable_pi_iff.mpr fun s ↦ measurable_sigmaEnv hη_meas hη_rc hM.measurable s
  refine ⟨hmeas_lhs.aemeasurable, hmeas_rhs.aemeasurable, ?_⟩
  have haeL : (evalL ∘ fun ω ↦ (Rω ω, (tailω ω, g_dyadic ω))) =ᵐ[P]
      fun ω ↦ discreteEnvShift k x (fun s ↦ sigmaEnv η M s ω) := by
    filter_upwards [ae_poisson_renewal_bridge hM] with ω ⟨_, _, hocc, _⟩
    ext s z
    have harr : Rω ω = arrival (fun i ω' ↦ (M ω').interarrivalTime i) k ω := by
      simp [Rω, Δ, arrival_def, Fin.sum_univ_eq_sum_range]
    have harr_tail : arrival (fun i (w : ℕ → ℝ≥0) ↦ w i) (s + 1) (tailω ω) =
        arrival (fun i ω' ↦ (M ω').interarrivalTime (k + i)) (s + 1) ω := by
      simp [arrival_def, tailω, Δ]
    have harr_add : Rω ω + arrival (fun i (w : ℕ → ℝ≥0) ↦ w i) (s + 1) (tailω ω) =
        poissonOccTime M (k + s) ω := by
      rw [harr, harr_tail, hocc (k + s), show k + s + 1 = k + (s + 1) by omega,
        arrival_add (fun i ω' ↦ (M ω').interarrivalTime i) k (s + 1) ω]
    simp only [evalL, Function.comp_apply, harr_add, discreteEnvShift_apply, sigmaEnv_def, g_dyadic]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  have haeR : (evalR ∘ fun ω ↦ (Δ ω, g_dyadic ω)) =ᵐ[P] fun ω s ↦ sigmaEnv η M s ω := by
    filter_upwards [ae_poisson_renewal_bridge hM] with ω ⟨_, _, hocc, _⟩
    ext s z
    have harr : arrival (fun i (w : ℕ → ℝ≥0) ↦ w i) (s + 1) (Δ ω) = poissonOccTime M s ω := by
      rw [hocc s]
      simp [arrival_def, Δ]
    simp only [evalR, Function.comp_apply, harr, sigmaEnv_def, g_dyadic]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  rw [← Measure.map_congr haeL, ← Measure.map_congr haeR,
    ← Measure.map_map hevalL (hRω.prodMk (htailω.prodMk hg_dyad)),
    ← Measure.map_map hevalR (hΔ.prodMk hg_dyad), htriple_law, hΔg_law]
  ext B hB
  rw [Measure.map_apply hevalL hB, Measure.map_apply hevalR hB,
    Measure.prod_apply (hevalL hB)]
  have hinner (r : ℝ≥0) :
      ((P.map Δ).prod (P.map g_dyadic)) (Prod.mk r ⁻¹' (evalL ⁻¹' B)) =
        ((P.map Δ).prod (P.map g_dyadic)) (evalR ⁻¹' B) := by
    have hpre_meas : MeasurableSet (Prod.mk r ⁻¹' (evalL ⁻¹' B)) :=
      measurable_prodMk_left (hevalL hB)
    rw [Measure.prod_apply hpre_meas, Measure.prod_apply (hevalR hB)]
    refine lintegral_congr fun w ↦ ?_
    exact measure_evalDyadicLim_shift_eq hη_meas hη_rc hη_stat r x
      (fun s ↦ arrival (fun i (w' : ℕ → ℝ≥0) ↦ w' i) (s + 1) w) hB
  simp_rw [hinner]
  rw [lintegral_const, Measure.map_apply hRω MeasurableSet.univ, Set.preimage_univ, measure_univ,
    mul_one]

/-- **Reversibility of the sampled environment**: if `η` is a right-continuous, time-reversible
dynamic Boolean environment independent of a unit-rate Poisson process `M`, then
`\sigma_n = \eta_{T_n}` is a time-reversible discrete-time environment. -/
theorem isReversibleDiscreteEnv_sigmaEnv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η : ℝ≥0 → Ω → ℤ → Bool} {M : Ω → Measure ℝ≥0}
    (hη_meas : ∀ t, Measurable (η t))
    (hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω))
    (hη_rev : IsReversibleContEnv P η)
    (hM : IsPoissonRandomMeasure P M nnvolume)
    (hMη_indep : IndepFun M (fun ω t ↦ η t ω) P) :
    IsReversibleDiscreteEnv P (sigmaEnv η M) := by
  have := hM.isProbabilityMeasure
  have := isProbabilityMeasure_map_real_toNNReal
  have hM1 := isPoissonRandomMeasure_rate_one' hM
  have hmapΔ := hM1.map_interarrivalTime_eq_infinitePi zero_lt_one
  let g_dyadic : Ω → (ℕ × ℕ) → ℤ → Bool := fun ω q ↦ η (dyadicGrid q) ω
  have hg_dyad : Measurable g_dyadic := measurable_pi_iff.mpr fun q ↦ hη_meas (dyadicGrid q)
  let pickG : (ℝ≥0 → ℤ → Bool) → ((ℕ × ℕ) → ℤ → Bool) := fun ζ q ↦ ζ (dyadicGrid q)
  have hpickG : Measurable pickG := measurable_pi_iff.mpr fun q ↦ measurable_pi_apply (dyadicGrid q)
  intro N hN
  let νExp := (expMeasure (1 : ℝ)).map Real.toNNReal
  let dMap : Ω → Fin (N + 2) → ℝ≥0 := fun ω i ↦ (M ω).interarrivalTime i.1
  have hdMap : Measurable dMap := measurable_pi_iff.mpr fun i ↦
    (Measure.measurable_interarrivalTime i.1).comp hM.measurable
  have hd_law : P.map dMap = Measure.infinitePi fun _ : Fin (N + 2) ↦ νExp := by
    let pickN : (ℕ → ℝ≥0) → Fin (N + 2) → ℝ≥0 := fun w i ↦ w i.1
    have hpickN : Measurable pickN := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hmΔ : Measurable fun ω n ↦ (M ω).interarrivalTime n :=
      Measure.measurable_interarrivalTime_pi.comp hM.measurable
    have heq : dMap = pickN ∘ fun ω n ↦ (M ω).interarrivalTime n := rfl
    have hmp := (Measure.map_map (μ := P) hpickN hmΔ).symm
    change P.map (pickN ∘ fun ω n ↦ (M ω).interarrivalTime n) =
      (P.map fun ω n ↦ (M ω).interarrivalTime n).map pickN at hmp
    rw [heq, hmp, hmapΔ, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective]
  have hd_pair : P.map (fun ω ↦ (dMap ω, g_dyadic ω)) =
      (Measure.infinitePi fun _ : Fin (N + 2) ↦ νExp).prod (P.map g_dyadic) := by
    have hind : IndepFun dMap g_dyadic P :=
      hMη_indep.comp (measurable_pi_iff.mpr fun (i : Fin (N + 2)) ↦
        Measure.measurable_interarrivalTime i.1) hpickG
    rw [hind.map_prod_eq_prod_map_map hdMap.aemeasurable hg_dyad.aemeasurable, hd_law]
  let τ : (Fin (N + 2) → ℝ≥0) → ℝ≥0 := fun d ↦ ∑ i : Fin (N + 2), d i
  let occOf : (Fin (N + 2) → ℝ≥0) → ℕ → ℝ≥0 :=
    fun d m ↦ ∑ i : Fin (N + 2), if i.1 ≤ m then d i else 0
  have hocc_le_τ (d : Fin (N + 2) → ℝ≥0) (m : ℕ) : occOf d m ≤ τ d := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs <;> simp
  have hocc_rev_add (d : Fin (N + 2) → ℝ≥0) (t : Set.Icc (0 : ℕ) N) :
      occOf (fun i ↦ d i.rev) (N - t.1) = τ d - occOf d t.1 := by
    have htN : t.1 ≤ N := t.2.2
    have hsum1 : occOf (fun i ↦ d i.rev) (N - t.1) =
        ∑ i : Fin (N + 2), if ¬ i.1 ≤ t.1 then d i else 0 := by
      dsimp only [occOf]
      rw [← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if i.rev.1 ≤ N - t.1 then d i.rev.rev else 0) = if ¬ i.1 ≤ t.1 then d i else 0
      have hcond : i.rev.1 ≤ N - t.1 ↔ ¬ i.1 ≤ t.1 := by
        rw [Fin.val_rev]
        omega
      rw [Fin.rev_rev]
      simp only [hcond]
    have hsplit : occOf d t.1 + occOf (fun i ↦ d i.rev) (N - t.1) = τ d := by
      rw [hsum1]
      dsimp only [occOf, τ]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.1 ≤ t.1 <;> simp [hi]
    exact eq_tsub_of_add_eq
      (add_comm (occOf d t.1) (occOf (fun i ↦ d i.rev) (N - t.1)) ▸ hsplit)
  have hτ_pos_ae : ∀ᵐ d ∂Measure.infinitePi fun _ : Fin (N + 2) ↦ νExp, 0 < τ d := by
    have hae0 : ∀ᵐ d ∂Measure.infinitePi fun _ : Fin (N + 2) ↦ νExp, 0 < d 0 := by
      have hm : Measurable fun d : Fin (N + 2) → ℝ≥0 ↦ d 0 := measurable_pi_apply 0
      rw [← ae_map_iff hm.aemeasurable measurableSet_Ioi,
        Measure.infinitePi_map_eval]
      have hhl : HasLaw (NNReal.toReal) (expMeasure (1 : ℝ)) νExp := by
        have := isProbabilityMeasure_expMeasure (r := (1 : ℝ)) zero_lt_one
        exact ⟨measurable_coe_nnreal_real.aemeasurable, by
          rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
          refine (Measure.map_congr ?_).trans Measure.map_id
          filter_upwards [ae_pos_expMeasure (1 : ℝ)] with x hx
          exact Real.coe_toNNReal x hx.le⟩
      filter_upwards [ae_pos_of_hasLaw_expMeasure hhl] with x hx
      exact_mod_cast hx
    filter_upwards [hae0] with d hd0
    exact lt_of_lt_of_le hd0
      (Finset.single_le_sum (fun i _ ↦ bot_le) (Finset.mem_univ (0 : Fin (N + 2))))
  let evalL : (Fin (N + 2) → ℝ≥0) × ((ℕ × ℕ) → ℤ → Bool) → Set.Icc (0 : ℕ) N → ℤ → Bool :=
    fun p t ↦ evalDyadicLim p.2 (occOf p.1 (N - t.1))
  let evalR : (Fin (N + 2) → ℝ≥0) × ((ℕ × ℕ) → ℤ → Bool) → Set.Icc (0 : ℕ) N → ℤ → Bool :=
    fun p t ↦ evalDyadicLim p.2 (occOf p.1 t.1)
  have hevalL : Measurable evalL := measurable_pi_iff.mpr fun t ↦
    measurable_evalDyadicLim.comp (measurable_snd.prodMk
      ((Finset.measurable_sum _ fun i _ ↦ by
        by_cases h : i.1 ≤ N - t.1
        · simp only [h, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_fst
        · simp only [h, ↓reduceIte]; exact measurable_const)))
  have hevalR : Measurable evalR := measurable_pi_iff.mpr fun t ↦
    measurable_evalDyadicLim.comp (measurable_snd.prodMk
      ((Finset.measurable_sum _ fun i _ ↦ by
        by_cases h : i.1 ≤ t.1
        · simp only [h, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_fst
        · simp only [h, ↓reduceIte]; exact measurable_const)))
  have hmeas_lhs : Measurable fun ω ↦ discreteEnvRev N (fun s ↦ sigmaEnv η M s ω) :=
    (measurable_discreteEnvRev N).comp
      (measurable_pi_iff.mpr fun s ↦ measurable_sigmaEnv hη_meas hη_rc hM.measurable s)
  have hmeas_rhs : Measurable fun ω ↦ discreteEnvRestrict N (fun s ↦ sigmaEnv η M s ω) :=
    (measurable_discreteEnvRestrict N).comp
      (measurable_pi_iff.mpr fun s ↦ measurable_sigmaEnv hη_meas hη_rc hM.measurable s)
  refine ⟨hmeas_lhs.aemeasurable, hmeas_rhs.aemeasurable, ?_⟩
  have hocc_eq : ∀ ω, (∀ n, poissonOccTime M n ω =
      arrival (fun k ω' ↦ (M ω').interarrivalTime k) (n + 1) ω) →
      ∀ m ≤ N, poissonOccTime M m ω = occOf (dMap ω) m := by
    intro ω hocc m hm
    rw [hocc m, arrival_def]
    have hite : (∑ i : Fin (N + 2), if i.1 ≤ m then dMap ω i else 0) =
        ∑ k ∈ Finset.range (N + 2), if k ≤ m then (M ω).interarrivalTime k else 0 :=
      Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ m then (M ω).interarrivalTime k else 0) (N + 2)
    change _ = ∑ i : Fin (N + 2), if i.1 ≤ m then dMap ω i else 0
    rw [hite, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have haeL : (evalL ∘ fun ω ↦ (dMap ω, g_dyadic ω)) =ᵐ[P]
      fun ω ↦ discreteEnvRev N (fun s ↦ sigmaEnv η M s ω) := by
    filter_upwards [ae_poisson_renewal_bridge hM] with ω ⟨_, _, hocc, _⟩
    ext t z
    have hmt := hocc_eq ω hocc (N - t.1) (Nat.sub_le N t.1)
    simp only [evalL, Function.comp_apply, ← hmt, discreteEnvRev_apply, sigmaEnv_def, g_dyadic]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  have haeR : (evalR ∘ fun ω ↦ (dMap ω, g_dyadic ω)) =ᵐ[P]
      fun ω ↦ discreteEnvRestrict N (fun s ↦ sigmaEnv η M s ω) := by
    filter_upwards [ae_poisson_renewal_bridge hM] with ω ⟨_, _, hocc, _⟩
    ext t z
    have hmt := hocc_eq ω hocc t.1 t.2.2
    simp only [evalR, Function.comp_apply, ← hmt, discreteEnvRestrict_apply, sigmaEnv_def, g_dyadic]
    rw [evalDyadicLim_dyadicGrid_of_isRightContinuous (hη_rc ω)]
  rw [← Measure.map_congr haeL, ← Measure.map_congr haeR,
    ← Measure.map_map hevalL (hdMap.prodMk hg_dyad),
    ← Measure.map_map hevalR (hdMap.prodMk hg_dyad), hd_pair]
  let revD : (Fin (N + 2) → ℝ≥0) → (Fin (N + 2) → ℝ≥0) := fun d i ↦ d i.rev
  have hrevD : Measurable revD := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.rev
  have hrev_pi :
      (Measure.infinitePi fun _ : Fin (N + 2) ↦ νExp).map revD =
        Measure.infinitePi fun _ : Fin (N + 2) ↦ νExp :=
    Measure.map_infinitePi_infinitePi_of_inj Fin.rev_injective
  have hrev_prod :
      ((Measure.infinitePi fun _ : Fin (N + 2) ↦ νExp).prod (P.map g_dyadic)).map
          (Prod.map revD id) =
        (Measure.infinitePi fun _ : Fin (N + 2) ↦ νExp).prod (P.map g_dyadic) := by
    rw [← Measure.map_prod_map _ _ hrevD measurable_id, hrev_pi, Measure.map_id]
  ext B hB
  rw [Measure.map_apply hevalL hB, Measure.map_apply hevalR hB]
  nth_rw 1 [← hrev_prod]
  rw [Measure.map_apply (hrevD.prodMap measurable_id) (hevalL hB)]
  have hpre_eq : Prod.map revD id ⁻¹' (evalL ⁻¹' B) =
      {(d, g) | (fun t : Set.Icc (0 : ℕ) N ↦ evalDyadicLim g (τ d - occOf d t.1)) ∈ B} := by
    ext ⟨d, g⟩
    simp only [Set.mem_preimage, Prod.map_apply, id_eq, evalL, Set.mem_ofPred_eq]
    have hadd : ∀ t : Set.Icc (0 : ℕ) N, occOf (revD d) (N - t.1) = τ d - occOf d t.1 :=
      fun t ↦ hocc_rev_add d t
    simp_rw [hadd]
  have hpre_meas : MeasurableSet (Prod.map revD id ⁻¹' (evalL ⁻¹' B)) :=
    (hrevD.prodMap measurable_id) (hevalL hB)
  rw [Measure.prod_apply hpre_meas, Measure.prod_apply (hevalR hB)]
  refine lintegral_congr_ae ?_
  filter_upwards [hτ_pos_ae] with d hd
  have hslice_eq : Prod.mk d ⁻¹' (Prod.map revD id ⁻¹' (evalL ⁻¹' B)) =
      {g | (fun t : Set.Icc (0 : ℕ) N ↦ evalDyadicLim g (τ d - occOf d t.1)) ∈ B} := by
    rw [hpre_eq]
    rfl
  rw [hslice_eq]
  exact measure_evalDyadicLim_rev_eq hη_meas hη_rc hη_rev hd (fun t ↦ hocc_le_τ d t.1) hB

end SampledEnvironment

end Papers.arxiv_2210_10427
