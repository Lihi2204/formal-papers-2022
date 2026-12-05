module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Predictable
public import Papers.arxiv_2209_01972.VanishingPoisson

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Pseudo-Chaotic Coefficients and Helper Lemmas

Formalizes the pseudo-chaotic coefficient kernels $c_k$ from Section 3.2–3.3 (`\label{eq:ck}`,
`\label{lemma:technicalsumderivatives}`) of Hillairet and Réveillac, *On the chaotic expansion for
counting processes* (`arXiv:2209.01972`), under standard Lean axioms:

- Pseudo-chaotic coefficient kernels $c_k(x) = \mathbb{E}[L^{T,M} D^k_x F]$ (`pseudoChaosCoeffTM`),
  symmetry (`isSymmetricFun_pseudoChaosCoeffTM`), measurability (`measurable_pseudoChaosCoeffTM`),
  $L^2(\mathbb{P}) \to L^2(([0, T] \times [0, M])^k)$ boundedness and continuity
  (`integral_sq_pseudoChaosCoeffTM_le`, `memLp_pseudoChaosCoeffTM_two`,
  `tendsto_eLpNorm_pseudoChaosCoeffTM`).
- Chaos-kernel convergence under `MemL2TM` (`tendsto_eLpNorm_chaosKernel_of_memL2TM`) and the
  vanishing-density product identity (`vanishingDensity_mul_wienerItoIntTM_eq`).

## Main declarations

- `Papers.«arxiv-2209.01972».pseudoChaosCoeffTM`,
  `Papers.«arxiv-2209.01972».pseudoChaosCoeffTM_eq_integral_vanishingMeasure`,
  `Papers.«arxiv-2209.01972».isSymmetricFun_pseudoChaosCoeffTM`,
  `Papers.«arxiv-2209.01972».measurable_pseudoChaosCoeffTM`,
  `Papers.«arxiv-2209.01972».integral_sq_pseudoChaosCoeffTM_le`,
  `Papers.«arxiv-2209.01972».memLp_pseudoChaosCoeffTM_two`,
  `Papers.«arxiv-2209.01972».tendsto_eLpNorm_pseudoChaosCoeffTM`.
- `Papers.«arxiv-2209.01972».tendsto_eLpNorm_chaosKernel_of_memL2TM`,
  `Papers.«arxiv-2209.01972».vanishingDensity_mul_wienerItoIntTM_eq`.

## Source correspondence

- `main.tex` (`\label{section:pseudochaotic}`):
  - `\label{eq:ck}` (`main.tex:634-637`): `pseudoChaosCoeffTM`,
    `pseudoChaosCoeffTM_eq_integral_vanishingMeasure`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Pseudo-Chaotic Coefficients and Lemma 3.12 -/

/-- Pseudo-chaotic coefficient kernel
$c_k(x_1, \dots, x_k) := \mathbb{E}[L^{T,M} D^k_{(x_1,\dots,x_k)} F]$. -/
def pseudoChaosCoeffTM (T M : ℝ≥0) (k : ℕ) (F : ConfigX → ℝ) (x : Fin k → SpaceX) : ℝ :=
  ∫ ω, vanishingDensity T M ω * iterDiff x F ω ∂poissonP

/-- Definitional unfolding of `pseudoChaosCoeffTM`. -/
lemma pseudoChaosCoeffTM_def (T M : ℝ≥0) (k : ℕ) (F : ConfigX → ℝ) :
    pseudoChaosCoeffTM T M k F =
      fun x ↦ ∫ ω, vanishingDensity T M ω * iterDiff x F ω ∂poissonP := (rfl)

@[simp, grind =] theorem pseudoChaosCoeffTM_apply (T M : ℝ≥0) (k : ℕ) (F : ConfigX → ℝ)
    (x : Fin k → SpaceX) :
    pseudoChaosCoeffTM T M k F x =
      ∫ ω, vanishingDensity T M ω * iterDiff x F ω ∂poissonP := (rfl)

/-- Representation of `pseudoChaosCoeffTM` as expectation under $\mathbb{Q}^{T,M}$:
$c_k(x) = \mathbb{E}^{\mathbb{Q}^{T,M}}[D^k_x F]$. -/
theorem pseudoChaosCoeffTM_eq_integral_vanishingMeasure (T M : ℝ≥0) (k : ℕ) (F : ConfigX → ℝ)
    (x : Fin k → SpaceX) :
    pseudoChaosCoeffTM T M k F x = ∫ ω, iterDiff x F ω ∂vanishingMeasure T M :=
  (integral_vanishingMeasure_eq T M (iterDiff x F)).symm

/-- `pseudoChaosCoeffTM T M k F` is symmetric in `(x_1, ..., x_k)`. -/
theorem isSymmetricFun_pseudoChaosCoeffTM (T M : ℝ≥0) (k : ℕ) (F : ConfigX → ℝ) :
    IsSymmetricFun (pseudoChaosCoeffTM T M k F) := by
  rw [isSymmetricFun_iff]; intro σ x; simp only [pseudoChaosCoeffTM_apply, iterDiff_comp_equiv]

private lemma measurable_addFinset_pair_pc {n : ℕ} (J : Finset (Fin n)) :
    Measurable fun p : (Fin n → SpaceX) × ConfigX ↦ addFinset p.1 J p.2 := by
  have heq : (fun p : (Fin n → SpaceX) × ConfigX ↦ addFinset p.1 J p.2) =
      fun p ↦ addPoints (fun i : Fin J.card ↦ p.1 (J.orderEmbOfFin rfl i)) p.2 := by
    funext ⟨x, ω⟩; ext z
    simp only [addFinset_def, addPoints_def, PointConfig.pts_union, Set.mem_union,
      Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_range]
    refine or_congr_right ⟨fun ⟨k, hk, h⟩ ↦ ?_,
      fun ⟨i, h⟩ ↦ ⟨J.orderEmbOfFin rfl i, J.orderEmbOfFin_mem rfl i, h⟩⟩
    obtain ⟨i, hi⟩ := (J.orderIsoOfFin rfl).surjective ⟨k, hk⟩
    exact ⟨i, (congrArg (fun w : J ↦ x w.1) hi).trans h⟩
  have hm_proj : Measurable fun p : (Fin n → SpaceX) × ConfigX ↦
      (fun i : Fin J.card ↦ p.1 (J.orderEmbOfFin rfl i)) :=
    Measurable.of_eval fun i ↦ (measurable_pi_apply (J.orderEmbOfFin rfl i)).comp measurable_fst
  rw [heq]; exact (measurable_addPoints_pair J.card).comp (hm_proj.prodMk measurable_snd)

private lemma measurable_iterDiff_pair (k : ℕ) {F : ConfigX → ℝ} (hF : Measurable F) :
    Measurable fun p : (Fin k → SpaceX) × ConfigX ↦ iterDiff p.1 F p.2 := by
  rw [show (fun p : (Fin k → SpaceX) × ConfigX ↦ iterDiff p.1 F p.2) = fun p ↦
      ∑ J : Finset (Fin k), (-1 : ℝ) ^ (k - J.card) * F (addFinset p.1 J p.2) from
      funext fun ⟨x, ω⟩ ↦ iterDiff_eq_sum_powerset x F ω]
  exact Finset.measurable_sum Finset.univ fun J _ ↦
    measurable_const.mul (hF.comp (measurable_addFinset_pair_pc J))

/-- Measurability of `pseudoChaosCoeffTM T M k F` when `F` is measurable. -/
@[fun_prop] theorem measurable_pseudoChaosCoeffTM (T M : ℝ≥0) (k : ℕ) {F : ConfigX → ℝ}
    (hF : Measurable F) : Measurable (pseudoChaosCoeffTM T M k F) := by
  have hm_pair : Measurable fun p : (Fin k → SpaceX) × ConfigX ↦
      vanishingDensity T M p.2 * iterDiff p.1 F p.2 :=
    ((measurable_vanishingDensity T M).comp measurable_snd).mul (measurable_iterDiff_pair k hF)
  rw [pseudoChaosCoeffTM_def]; exact hm_pair.stronglyMeasurable.integral_prod_right'.measurable

private lemma lintegral_vanishingDensity_mul_iterDiff_sq_le (T M : ℝ≥0) (k : ℕ)
    {H : ConfigX → ℝ} (hH : Measurable H) :
    (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (vanishingDensity T M ω * (iterDiff x H ω) ^ 2)
        ∂poissonP ∂rectMeasureTM T M k) ≤
      ENNReal.ofReal (Real.exp ((T : ℝ) * (M : ℝ)) * (2 : ℝ) ^ k *
        ∑ J : Finset (Fin k), ((J.card ^ J.card : ℕ) : ℝ) *
          ((T : ℝ) * (M : ℝ)) ^ (k - J.card)) *
        ∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂poissonP := by
  let R : Set SpaceX := rectTM T M
  let E : ℝ := Real.exp ((T : ℝ) * (M : ℝ))
  have hE_pos : 0 < E := Real.exp_pos _
  have h_pw : ∀ (x : Fin k → SpaceX) (ω : ConfigX),
      ENNReal.ofReal (vanishingDensity T M ω * (iterDiff x H ω) ^ 2) ≤
        ENNReal.ofReal (E * (2 : ℝ) ^ k) *
          ∑ J : Finset (Fin k),
            ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω := by
    intro x ω
    by_cases h0 : canonN ω R = 0
    · have hdisj : ω.pts ∩ R = ∅ := by
        rwa [canonN_def, ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero,
          Set.encard_eq_zero] at h0
      have hL_le : vanishingDensity T M ω ≤ E := vanishingDensity_le T M ω
      have hsq_le : (iterDiff x H ω) ^ 2 ≤
          (2 : ℝ) ^ k * ∑ J : Finset (Fin k), (H (addFinset x J ω)) ^ 2 := by
        rw [iterDiff_eq_sum_powerset]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Finset (Fin k) ↦ (1 : ℝ))
          (fun J : Finset (Fin k) ↦ (-1 : ℝ) ^ (k - J.card) * H (addFinset x J ω))
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, mul_pow] at hcs
        have hsq1 : ∀ J : Finset (Fin k), ((-1 : ℝ) ^ (k - J.card)) ^ 2 = 1 := fun J ↦ by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        simp_rw [hsq1, one_mul] at hcs
        simpa [Nat.cast_pow] using hcs
      have hmul_le : vanishingDensity T M ω * (iterDiff x H ω) ^ 2 ≤
          (E * (2 : ℝ) ^ k) * ∑ J : Finset (Fin k), (H (addFinset x J ω)) ^ 2 := by
        calc vanishingDensity T M ω * (iterDiff x H ω) ^ 2
            ≤ E * ((2 : ℝ) ^ k * ∑ J : Finset (Fin k), (H (addFinset x J ω)) ^ 2) :=
              mul_le_mul hL_le hsq_le (sq_nonneg _) hE_pos.le
          _ = (E * (2 : ℝ) ^ k) * ∑ J : Finset (Fin k), (H (addFinset x J ω)) ^ 2 := by ring
      refine (ENNReal.ofReal_le_ofReal hmul_le).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      congr 1; refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [Set.indicator_of_mem hdisj, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    · rw [vanishingDensity_eq_zero_of_ne_zero h0, zero_mul, ENNReal.ofReal_zero]; exact bot_le
  have hm_term : ∀ J : Finset (Fin k), Measurable fun p : (Fin k → SpaceX) × ConfigX ↦
      ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator (fun ω ↦ ‖H (addFinset p.1 J ω)‖ₑ ^ 2) p.2 := by
    intro J
    have hSm : MeasurableSet {ω : ConfigX | ω.pts ∩ R = ∅} := by
      have heq : {ω : ConfigX | ω.pts ∩ R = ∅} = {ω : ConfigX | canonN ω R = 0} := by
        ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, canonN_def,
          ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero, Set.encard_eq_zero]
      rw [heq]; exact measurableSet_eq_fun
        ((Measure.measurable_coe (measurableSet_rectTM T M)).comp measurable_canonN)
        measurable_const
    have hind : (fun p : (Fin k → SpaceX) × ConfigX ↦
        ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator (fun ω ↦ ‖H (addFinset p.1 J ω)‖ₑ ^ 2) p.2) =
        (Set.univ ×ˢ {ω : ConfigX | ω.pts ∩ R = ∅}).indicator
          (fun p ↦ ‖H (addFinset p.1 J p.2)‖ₑ ^ 2) := by
      ext ⟨x, ω⟩; by_cases hω : ω.pts ∩ R = ∅ <;> simp [hω]
    rw [hind]
    exact ((hH.comp (measurable_addFinset_pair_pc J)).eNorm.pow_const 2).indicator
      (MeasurableSet.univ.prod hSm)
  have hmecke_J : ∀ J : Finset (Fin k),
      (∫⁻ x, ∫⁻ ω,
          ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω
          ∂poissonP ∂rectMeasureTM T M k) ≤
        ENNReal.ofReal (((J.card ^ J.card : ℕ) : ℝ) * ((T : ℝ) * (M : ℝ)) ^ (k - J.card)) *
          ∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂poissonP := by
    intro J
    let m : ℕ := J.card
    let Φ : (Fin m → SpaceX) → ℝ≥0∞ := fun u ↦
      ∫⁻ ω, ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator (fun ω ↦ ‖H (addPoints u ω)‖ₑ ^ 2) ω
        ∂poissonP
    have hSm : MeasurableSet {ω : ConfigX | ω.pts ∩ R = ∅} := by
      have heq : {ω : ConfigX | ω.pts ∩ R = ∅} = {ω : ConfigX | canonN ω R = 0} := by
        ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, canonN_def,
          ω.toMeasure_apply (measurableSet_rectTM T M), ENat.toENNReal_eq_zero, Set.encard_eq_zero]
      rw [heq]; exact measurableSet_eq_fun
        ((Measure.measurable_coe (measurableSet_rectTM T M)).comp measurable_canonN)
        measurable_const
    have hΦ_meas : Measurable Φ := by
      have hind : (fun p : (Fin m → SpaceX) × ConfigX ↦
          ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator (fun ω ↦ ‖H (addPoints p.1 ω)‖ₑ ^ 2) p.2) =
          (Set.univ ×ˢ {ω : ConfigX | ω.pts ∩ R = ∅}).indicator
            (fun p ↦ ‖H (addPoints p.1 p.2)‖ₑ ^ 2) := by
        ext ⟨u, ω⟩; by_cases hω : ω.pts ∩ R = ∅ <;> simp [hω]
      exact (hind ▸ ((hH.comp (measurable_addPoints_pair m)).eNorm.pow_const 2).indicator
        (MeasurableSet.univ.prod hSm)).lintegral_prod_right'
    have hmp := (mergeTuple_measurePreserving T M J).lintegral_comp
      (f := fun x : Fin k → SpaceX ↦ ∫⁻ ω, ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator
        (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω ∂poissonP)
      (hm_term J).lintegral_prod_right'
    have hdecomp : (∫⁻ x, ∫⁻ ω,
          ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω
          ∂poissonP ∂rectMeasureTM T M k) =
        rectMeasureTM T M (k - m) Set.univ * ∫⁻ u, Φ u ∂rectMeasureTM T M m := by
      have heq_f : (fun p : (Fin m → SpaceX) × (Fin (k - m) → SpaceX) ↦
          ∫⁻ ω, ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator
            (fun ω ↦ ‖H (addFinset (mergeMeasurableEquiv J p) J ω)‖ₑ ^ 2) ω ∂poissonP) =
          fun p ↦ Φ p.1 := funext fun ⟨u, v⟩ ↦ by
        simp_rw [mergeMeasurableEquiv_apply, ← addPoints_mergeTuple_left]; rfl
      rw [← hmp]
      rw [show (fun p : (Fin m → SpaceX) × (Fin (k - m) → SpaceX) ↦
          ∫⁻ ω, ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator
            (fun ω ↦ ‖H (addFinset (mergeMeasurableEquiv J p) J ω)‖ₑ ^ 2) ω ∂poissonP) =
          fun p ↦ Φ p.1 from heq_f]
      rw [lintegral_prod_symm (fun p : (Fin m → SpaceX) × (Fin (k - m) → SpaceX) ↦ Φ p.1)
        (hΦ_meas.comp measurable_fst).aemeasurable]
      simp_rw [lintegral_const _]; rw [mul_comm]
    let G : (Fin m → SpaceX) × ConfigX → ℝ≥0∞ := fun p ↦
      ({η : ConfigX | (η.pts ∩ R).ncard = m}).indicator (fun η ↦ ‖H η‖ₑ ^ 2) p.2
    have hGm : Measurable G := by
      have hind : G = (Set.univ ×ˢ {η : ConfigX | (η.pts ∩ R).ncard = m}).indicator
          (fun p : (Fin m → SpaceX) × ConfigX ↦ ‖H p.2‖ₑ ^ 2) := by
        ext ⟨u, η⟩; by_cases hη : (η.pts ∩ R).ncard = m <;> simp [G, hη]
      rw [hind]
      exact ((hH.comp measurable_snd).eNorm.pow_const 2).indicator
        (MeasurableSet.univ.prod ((measurableSet_singleton m).preimage
          (measurable_ncard_inter_of_isBounded (isBounded_rectTM T M) (measurableSet_rectTM T M))))
    have hΦ_le : ∫⁻ u, Φ u ∂rectMeasureTM T M m ≤
        ∫⁻ u, (∫⁻ ω, G (u, addPoints u ω) ∂poissonP) ∂rectMeasureTM T M m := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_rectMeasureTM_injective_and_mem T M m] with u ⟨hu_inj, huR⟩
      refine lintegral_mono fun ω ↦ ?_
      by_cases hω : ω.pts ∩ R = ∅
      · rw [Set.indicator_of_mem hω]
        have hpts_eq : (addPoints u ω).pts ∩ R = Set.range u := by
          ext z; simp only [addPoints_def, PointConfig.pts_union, Set.mem_inter_iff,
            Set.mem_union, Set.mem_range]
          refine ⟨fun ⟨hz, hzR⟩ ↦ hz.elim (fun h ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp
            hω z ⟨h, hzR⟩)) id, fun ⟨a, ha⟩ ↦ ⟨Or.inr ⟨a, ha⟩, ha ▸ huR a⟩⟩
        have hncard : ((addPoints u ω).pts ∩ R).ncard = m := by
          rw [hpts_eq, Set.ncard_range_of_injective hu_inj, Nat.card_fin]
        dsimp only [G]; rw [Set.indicator_of_mem hncard]
      · rw [Set.indicator_of_notMem hω]; exact bot_le
    have hmecke : (∫⁻ η, ∑' u : distinctTuples m (η.pts ∩ R), G (u.1, η) ∂poissonP) =
        ∫⁻ u, (∫⁻ ω, G (u, addPoints u ω) ∂poissonP) ∂rectMeasureTM T M m := by
      let indRect : (Fin m → SpaceX) → ℝ≥0∞ :=
        fun u ↦ ∏ a : Fin m, R.indicator (1 : SpaceX → ℝ≥0∞) (u a)
      have hind_meas : Measurable indRect := Finset.measurable_prod Finset.univ fun a _ ↦
        (measurable_one.indicator (measurableSet_rectTM T M)).comp (measurable_pi_apply a)
      have hm_pi : Measurable (fun u : Fin m → SpaceX ↦ ∫⁻ ω, G (u, addPoints u ω) ∂poissonP) :=
        (hGm.comp (measurable_fst.prodMk (measurable_addPoints_pair m))).lintegral_prod_right'
      have hm_rect : rectMeasureTM T M m = (Measure.pi fun _ : Fin m ↦ lebesgueX).withDensity
          indRect := by
        have hind : lebesgueX.withDensity (R.indicator (1 : SpaceX → ℝ≥0∞)) =
            lebesgueX.restrict R := by
          rw [withDensity_indicator (measurableSet_rectTM T M), withDensity_one]
        have hm1 : Measurable (R.indicator (1 : SpaceX → ℝ≥0∞)) :=
          measurable_one.indicator (measurableSet_rectTM T M)
        have _ : IsFiniteMeasure (lebesgueX.withDensity (R.indicator (1 : SpaceX → ℝ≥0∞))) :=
          hind ▸ instIsFiniteMeasureRectRestrict T M
        rw [rectMeasureTM_def, ← funext (fun _ : Fin m ↦ hind)]
        exact TauCeti.pi_withDensity (fun _ : Fin m ↦ lebesgueX) (fun _ ↦ hm1)
      have htsum_eq : ∀ η : ConfigX,
          (∑' u : distinctTuples m (η.pts ∩ R), G (u.1, η)) =
            ∑' u : distinctTuples m η.pts, indRect u.1 * G (u.1, η) := fun η ↦ by
        let inc : distinctTuples m (η.pts ∩ R) → distinctTuples m η.pts := fun u ↦
          ⟨u.1, mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1,
            fun z hz ↦ ((mem_distinctTuples_iff.mp u.2).2 hz).1⟩⟩
        have hinc_inj : Function.Injective inc := fun u v h ↦
          Subtype.ext (congrArg (fun w : distinctTuples m η.pts ↦ w.1) h)
        have hzero : ∀ u ∉ Set.range inc, indRect u.1 * G (u.1, η) = 0 := fun u hu ↦ by
          have hnot : ¬ ∀ a : Fin m, u.1 a ∈ R := fun hall ↦ hu ⟨⟨u.1,
            mem_distinctTuples_iff.mpr ⟨(mem_distinctTuples_iff.mp u.2).1,
              by rintro z ⟨a, rfl⟩; exact ⟨(mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩, hall a⟩⟩⟩,
            Subtype.ext rfl⟩
          push Not at hnot; obtain ⟨a₀, ha₀⟩ := hnot
          have ha_zero : R.indicator (1 : SpaceX → ℝ≥0∞) (u.1 a₀) = 0 :=
            Set.indicator_of_notMem ha₀ 1
          exact mul_eq_zero_of_left
            (Finset.prod_eq_zero (Finset.mem_univ a₀) ha_zero) _
        rw [(hinc_inj.tsum_eq (f := fun u : distinctTuples m η.pts ↦ indRect u.1 * G (u.1, η))
          fun u hu ↦ by by_contra hnot; exact hu (hzero u hnot)).symm]
        refine tsum_congr fun u ↦ ?_
        have hprod : indRect u.1 = 1 := Finset.prod_eq_one fun a _ ↦
          Set.indicator_of_mem ((mem_distinctTuples_iff.mp u.2).2 ⟨a, rfl⟩).2 _
        simp [inc, hprod]
      have hmk := lintegral_tsum_distinctTuples_unreduced_poissonConfigMeasure
        (1 : ℝ≥0) lebesgueX m (F := fun p ↦ indRect p.1 * G p)
        ((hind_meas.comp measurable_fst).mul hGm)
      simp only [ENNReal.coe_one, one_pow, one_mul, ← poissonP_def] at hmk
      rw [lintegral_congr htsum_eq, hmk]
      simp_rw [show ∀ u : Fin m → SpaceX,
          (∫⁻ ω, indRect u * G (u, ω.union ⟨Set.range u, IsLocallyFiniteSet.of_finite
            (Set.finite_range u)⟩) ∂poissonP) = indRect u * ∫⁻ ω, G (u, addPoints u ω) ∂poissonP
          from fun u ↦ by
        simp_rw [← addPoints_def]
        exact lintegral_const_mul _ (hGm.comp (measurable_const.prodMk (measurable_addPoints u)))]
      rw [hm_rect, lintegral_withDensity_eq_lintegral_mul
        (Measure.pi fun _ : Fin m ↦ lebesgueX) hind_meas hm_pi]
      rfl
    have hsum_le : ∀ η : ConfigX,
        (∑' u : distinctTuples m (η.pts ∩ R), G (u.1, η)) ≤
          ENNReal.ofReal ((m ^ m : ℕ) : ℝ) * ‖H η‖ₑ ^ 2 := fun η ↦ by
      classical
      have := (finite_distinctTuples_rectTM T M m η).to_subtype
      have := Fintype.ofFinite (distinctTuples m (η.pts ∩ R))
      by_cases hcard : (η.pts ∩ R).ncard = m
      · have hfin := η.finite_inter (isBounded_rectTM T M)
        have := hfin.to_subtype
        let fS : distinctTuples m (η.pts ∩ R) → (Fin m → hfin.toFinset) := fun u i ↦
          ⟨u.1 i, hfin.mem_toFinset.mpr ((mem_distinctTuples_iff.mp u.2).2 ⟨i, rfl⟩)⟩
        have hle := Fintype.card_le_of_injective fS fun _ _ h ↦
          Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
        simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hle
        rw [← Set.ncard_eq_toFinset_card _ hfin, hcard] at hle
        rw [tsum_fintype]
        simp only [G, Set.mem_ofPred_eq, hcard, Set.indicator_of_mem, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        gcongr; exact_mod_cast hle
      · rw [tsum_eq_zero_iff.mpr fun u ↦ by
          dsimp only [G]; rw [Set.indicator_of_notMem hcard]]
        exact bot_le
    have hrect_mass : rectMeasureTM T M (k - m) Set.univ =
        ENNReal.ofReal (((T : ℝ) * (M : ℝ)) ^ (k - m)) := by
      have h1 : (∫ x : Fin (k - m) → SpaceX, (1 : ℝ) ∂rectMeasureTM T M (k - m)) =
          ((T : ℝ) * (M : ℝ)) ^ (k - m) := by
        rw [show (∫ x : Fin (k - m) → SpaceX, (1 : ℝ) ∂rectMeasureTM T M (k - m)) =
            ∫ x, ∏ _ : Fin (k - m), (1 : ℝ) ∂rectMeasureTM T M (k - m) by simp,
          integral_rectMeasureTM_prod T M (k - m) (fun _ ↦ (1 : ℝ)), setIntegral_const,
          smul_eq_mul, mul_one, measureReal_def, lebesgueX_rectTM T M, ENNReal.toReal_mul,
          ENNReal.coe_toReal, ENNReal.coe_toReal]
      rw [← h1, integral_const, smul_eq_mul, mul_one, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hdecomp]
    calc rectMeasureTM T M (k - m) Set.univ * ∫⁻ u, Φ u ∂rectMeasureTM T M m
        ≤ ENNReal.ofReal (((T : ℝ) * (M : ℝ)) ^ (k - m)) *
            ∫⁻ η, ∑' u : distinctTuples m (η.pts ∩ R), G (u.1, η) ∂poissonP := by
          rw [hrect_mass]; gcongr; exact hΦ_le.trans_eq hmecke.symm
      _ ≤ ENNReal.ofReal (((T : ℝ) * (M : ℝ)) ^ (k - m)) *
            (ENNReal.ofReal ((m ^ m : ℕ) : ℝ) * ∫⁻ η, ‖H η‖ₑ ^ 2 ∂poissonP) := by
          gcongr; refine (lintegral_mono hsum_le).trans_eq ?_
          exact lintegral_const_mul _ (hH.eNorm.pow_const 2)
      _ = ENNReal.ofReal (((m ^ m : ℕ) : ℝ) * ((T : ℝ) * (M : ℝ)) ^ (k - m)) *
            ∫⁻ η, ‖H η‖ₑ ^ 2 ∂poissonP := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            mul_comm (((T : ℝ) * (M : ℝ)) ^ (k - m))]
  calc (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (vanishingDensity T M ω * (iterDiff x H ω) ^ 2)
          ∂poissonP ∂rectMeasureTM T M k)
      ≤ ∫⁻ x, ENNReal.ofReal (E * (2 : ℝ) ^ k) *
          ∑ J : Finset (Fin k),
            ∫⁻ ω, ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator
              (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω ∂poissonP ∂rectMeasureTM T M k := by
        refine lintegral_mono fun x ↦ ?_
        refine (lintegral_mono (h_pw x)).trans_eq ?_
        have hm_sum : Measurable fun ω ↦ ∑ J : Finset (Fin k),
            ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator
              (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω :=
          Finset.measurable_sum Finset.univ fun J _ ↦
            (hm_term J).comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hm_sum,
          lintegral_finsetSum (s := Finset.univ)
            (f := fun J ω ↦ ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator
              (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω)
            (fun J _ ↦ (hm_term J).comp (measurable_const.prodMk measurable_id))]
    _ = ENNReal.ofReal (E * (2 : ℝ) ^ k) *
          ∑ J : Finset (Fin k),
            ∫⁻ x, ∫⁻ ω, ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator
              (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω ∂poissonP ∂rectMeasureTM T M k := by
        rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun J _ ↦
          (hm_term J).lintegral_prod_right'),
          lintegral_finsetSum (s := Finset.univ)
            (f := fun J x ↦ ∫⁻ ω, ({ω : ConfigX | ω.pts ∩ R = ∅}).indicator
              (fun ω ↦ ‖H (addFinset x J ω)‖ₑ ^ 2) ω ∂poissonP)
            (fun J _ ↦ (hm_term J).lintegral_prod_right')]
    _ ≤ ENNReal.ofReal (E * (2 : ℝ) ^ k) *
          ∑ J : Finset (Fin k),
            ENNReal.ofReal (((J.card ^ J.card : ℕ) : ℝ) * ((T : ℝ) * (M : ℝ)) ^ (k - J.card)) *
              ∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂poissonP := by
        gcongr with J; exact hmecke_J J
    _ = ENNReal.ofReal (E * (2 : ℝ) ^ k *
          ∑ J : Finset (Fin k), ((J.card ^ J.card : ℕ) : ℝ) *
            ((T : ℝ) * (M : ℝ)) ^ (k - J.card)) *
          ∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂poissonP := by
        rw [← Finset.sum_mul, ← mul_assoc,
          ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-- $L^2(\mathbb{P}) \to L^2(([0, T] \times [0, M])^k)$ norm bound for `pseudoChaosCoeffTM`. -/
theorem integral_sq_pseudoChaosCoeffTM_le (T M : ℝ≥0) (k : ℕ) {H : ConfigX → ℝ}
    (hH : Measurable H) (hH2 : MemLp H 2 poissonP) :
    MemLp (pseudoChaosCoeffTM T M k H) 2 (rectMeasureTM T M k) ∧
      (∫ x, (pseudoChaosCoeffTM T M k H x) ^ 2 ∂rectMeasureTM T M k) ≤
        (Real.exp ((T : ℝ) * (M : ℝ)) * (2 : ℝ) ^ k *
          ∑ J : Finset (Fin k), ((J.card ^ J.card : ℕ) : ℝ) *
            ((T : ℝ) * (M : ℝ)) ^ (k - J.card)) *
          ∫ ω, (H ω) ^ 2 ∂poissonP := by
  let C : ℝ := Real.exp ((T : ℝ) * (M : ℝ)) * (2 : ℝ) ^ k *
    ∑ J : Finset (Fin k), ((J.card ^ J.card : ℕ) : ℝ) * ((T : ℝ) * (M : ℝ)) ^ (k - J.card)
  have hC_nn : 0 ≤ C := by positivity
  have hH_enn : (∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂poissonP) = ENNReal.ofReal (∫ ω, (H ω) ^ 2 ∂poissonP) := by
    rw [ofReal_integral_eq_lintegral_ofReal hH2.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hH_lt : (∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂poissonP) < ⊤ := by
    rw [hH_enn]; exact ENNReal.ofReal_lt_top
  have hbound_enn := lintegral_vanishingDensity_mul_iterDiff_sq_le T M k hH
  have hfin_outer : (∫⁻ x, ∫⁻ ω, ENNReal.ofReal (vanishingDensity T M ω * (iterDiff x H ω) ^ 2)
      ∂poissonP ∂rectMeasureTM T M k) < ⊤ :=
    hbound_enn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH_lt)
  have hm_outer : Measurable fun x : Fin k → SpaceX ↦
      ∫⁻ ω, ENNReal.ofReal (vanishingDensity T M ω * (iterDiff x H ω) ^ 2) ∂poissonP :=
    (ENNReal.measurable_ofReal.comp (((measurable_vanishingDensity T M).comp measurable_snd).mul
      ((measurable_iterDiff_pair k hH).pow_const 2))).lintegral_prod_right'
  have hae_fin : ∀ᵐ x ∂rectMeasureTM T M k,
      (∫⁻ ω, ENNReal.ofReal (vanishingDensity T M ω * (iterDiff x H ω) ^ 2) ∂poissonP) < ⊤ :=
    ae_lt_top hm_outer hfin_outer.ne
  have hae_cs : ∀ᵐ x ∂rectMeasureTM T M k,
      ENNReal.ofReal ((pseudoChaosCoeffTM T M k H x) ^ 2) ≤
        ∫⁻ ω, ENNReal.ofReal (vanishingDensity T M ω * (iterDiff x H ω) ^ 2) ∂poissonP := by
    filter_upwards [hae_fin] with x hx
    have hnn : ∀ ω, 0 ≤ vanishingDensity T M ω * (iterDiff x H ω) ^ 2 := fun ω ↦
      mul_nonneg (vanishingDensity_nonneg T M ω) (sq_nonneg _)
    have hm_sq : Measurable fun ω ↦ vanishingDensity T M ω * (iterDiff x H ω) ^ 2 :=
      (measurable_vanishingDensity T M).mul ((measurable_iterDiff x hH).pow_const 2)
    have hint_sq : Integrable (fun ω ↦ vanishingDensity T M ω * (iterDiff x H ω) ^ 2) poissonP := by
      refine ⟨hm_sq.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]; simpa only [Real.eNorm_eq_ofReal (hnn _)] using hx
    let f₁ : ConfigX → ℝ := fun ω ↦ Real.sqrt (vanishingDensity T M ω)
    let f₂ : ConfigX → ℝ := fun ω ↦ Real.sqrt (vanishingDensity T M ω) * iterDiff x H ω
    have hf₁_lp : MemLp f₁ 2 poissonP := by
      rw [memLp_two_iff_integrable_sq
        (measurable_vanishingDensity T M).sqrt.aestronglyMeasurable]
      exact ((memLp_vanishingDensity_two T M).integrable one_le_two).congr
        (Filter.Eventually.of_forall fun ω ↦
          (Real.sq_sqrt (vanishingDensity_nonneg T M ω)).symm)
    have hf₂_lp : MemLp f₂ 2 poissonP := by
      have hm2 : Measurable f₂ :=
        (measurable_vanishingDensity T M).sqrt.mul (measurable_iterDiff x hH)
      rw [memLp_two_iff_integrable_sq hm2.aestronglyMeasurable]
      exact hint_sq.congr (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [f₂]; rw [mul_pow, Real.sq_sqrt (vanishingDensity_nonneg T M ω)])
    let u₁ := hf₁_lp.toLp f₁
    let u₂ := hf₂_lp.toLp f₂
    have hinner : pseudoChaosCoeffTM T M k H x = ⟪u₁, u₂⟫_ℝ := by
      rw [pseudoChaosCoeffTM_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf₁_lp.coeFn_toLp, hf₂_lp.coeFn_toLp] with ω h1 h2
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
      dsimp only [f₁, f₂]
      calc vanishingDensity T M ω * iterDiff x H ω
          = (Real.sqrt (vanishingDensity T M ω) * Real.sqrt (vanishingDensity T M ω)) *
              iterDiff x H ω := by
            rw [Real.mul_self_sqrt (vanishingDensity_nonneg T M ω)]
        _ = (Real.sqrt (vanishingDensity T M ω) * iterDiff x H ω) *
              Real.sqrt (vanishingDensity T M ω) := by ring
    have hu₁_norm : ‖u₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_vanishingDensity T M]
      refine integral_congr_ae ?_
      filter_upwards [hf₁_lp.coeFn_toLp] with ω h1
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1]
      exact Real.mul_self_sqrt (vanishingDensity_nonneg T M ω)
    have hu₂_norm : ‖u₂‖ ^ 2 = ∫ ω, vanishingDensity T M ω * (iterDiff x H ω) ^ 2 ∂poissonP := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf₂_lp.coeFn_toLp] with ω h2
      simp only [RCLike.inner_apply, conj_trivial]; rw [h2]
      dsimp only [f₂]
      calc (Real.sqrt (vanishingDensity T M ω) * iterDiff x H ω) *
              (Real.sqrt (vanishingDensity T M ω) * iterDiff x H ω)
          = (Real.sqrt (vanishingDensity T M ω) * Real.sqrt (vanishingDensity T M ω)) *
              (iterDiff x H ω) ^ 2 := by ring
        _ = vanishingDensity T M ω * (iterDiff x H ω) ^ 2 := by
            rw [Real.mul_self_sqrt (vanishingDensity_nonneg T M ω)]
    have hcs_sq : (pseudoChaosCoeffTM T M k H x) ^ 2 ≤
        ∫ ω, vanishingDensity T M ω * (iterDiff x H ω) ^ 2 ∂poissonP := by
      calc (pseudoChaosCoeffTM T M k H x) ^ 2
          = |⟪u₁, u₂⟫_ℝ| ^ 2 := by rw [hinner, sq_abs]
        _ ≤ (‖u₁‖ * ‖u₂‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u₁ u₂) 2
        _ = ‖u₁‖ ^ 2 * ‖u₂‖ ^ 2 := mul_pow _ _ 2
        _ = ∫ ω, vanishingDensity T M ω * (iterDiff x H ω) ^ 2 ∂poissonP := by
            rw [hu₁_norm, one_mul, hu₂_norm]
    exact (ENNReal.ofReal_le_ofReal hcs_sq).trans_eq
      (ofReal_integral_eq_lintegral_ofReal hint_sq (Filter.Eventually.of_forall hnn))
  have hcoeff_enn_le :
      (∫⁻ x, ENNReal.ofReal ((pseudoChaosCoeffTM T M k H x) ^ 2) ∂rectMeasureTM T M k) ≤
        ENNReal.ofReal (C * ∫ ω, (H ω) ^ 2 ∂poissonP) := by
    calc (∫⁻ x, ENNReal.ofReal ((pseudoChaosCoeffTM T M k H x) ^ 2) ∂rectMeasureTM T M k)
        ≤ ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (vanishingDensity T M ω * (iterDiff x H ω) ^ 2)
            ∂poissonP ∂rectMeasureTM T M k := lintegral_mono_ae hae_cs
      _ ≤ ENNReal.ofReal C * ∫⁻ ω, ‖H ω‖ₑ ^ 2 ∂poissonP := hbound_enn
      _ = ENNReal.ofReal (C * ∫ ω, (H ω) ^ 2 ∂poissonP) := by
          rw [hH_enn, ← ENNReal.ofReal_mul hC_nn]
  have hcoeff_lp : MemLp (pseudoChaosCoeffTM T M k H) 2 (rectMeasureTM T M k) := by
    rw [memLp_two_iff_integrable_sq (measurable_pseudoChaosCoeffTM T M k hH).aestronglyMeasurable]
    refine ⟨((measurable_pseudoChaosCoeffTM T M k hH).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact hcoeff_enn_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hcoeff_lp, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (integral_nonneg fun _ ↦ sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hcoeff_lp.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact hcoeff_enn_le

/-- $L^2(([0, T] \times [0, M])^k)$-integrability of `pseudoChaosCoeffTM T M k F` for all
$F \in L^2(\mathbb{P})$. -/
theorem memLp_pseudoChaosCoeffTM_two (T M : ℝ≥0) (k : ℕ) {F : ConfigX → ℝ}
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP) :
    MemLp (pseudoChaosCoeffTM T M k F) 2 (rectMeasureTM T M k) :=
  (integral_sq_pseudoChaosCoeffTM_le T M k hF hF2).1

/-- Continuity of `pseudoChaosCoeffTM T M k` from $L^2(\mathbb{P})$ to
$L^2(([0, T] \times [0, M])^k)$. -/
theorem tendsto_eLpNorm_pseudoChaosCoeffTM (T M : ℝ≥0) (k : ℕ) {S : ℕ → ConfigX → ℝ}
    {F : ConfigX → ℝ} (hS : ∀ N, Measurable (S N)) (hS2 : ∀ N, MemLp (S N) 2 poissonP)
    (hF : Measurable F) (hF2 : MemLp F 2 poissonP)
    (hconv : Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ S N ω - F ω) 2 poissonP) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun x ↦ pseudoChaosCoeffTM T M k (S N) x -
      pseudoChaosCoeffTM T M k F x) 2 (rectMeasureTM T M k)) atTop (𝓝 0) := by
  let C : ℝ := Real.exp ((T : ℝ) * (M : ℝ)) * (2 : ℝ) ^ k *
    ∑ J : Finset (Fin k), ((J.card ^ J.card : ℕ) : ℝ) * ((T : ℝ) * (M : ℝ)) ^ (k - J.card)
  have hC_nn : 0 ≤ C := by positivity
  have hint_ae : ∀ H : ConfigX → ℝ, Measurable H → MemLp H 2 poissonP →
      ∀ᵐ x ∂rectMeasureTM T M k,
        Integrable (fun ω ↦ vanishingDensity T M ω * iterDiff x H ω) poissonP := by
    intro H hHm hH2
    have hint_prod := (integrable_mul_iterDiff T M k (g := fun _ ↦ (1 : ℝ)) measurable_const
      (memLp_const 1) hHm hH2).bdd_mul
      ((measurable_vanishingDensity T M).comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        change ‖vanishingDensity T M p.2‖ ≤ Real.exp ((T : ℝ) * (M : ℝ))
        rw [Real.norm_of_nonneg (vanishingDensity_nonneg T M p.2)]
        exact vanishingDensity_le T M p.2)
    filter_upwards [hint_prod.prod_right_ae] with x hx
    exact hx.congr (Filter.Eventually.of_forall fun ω ↦ by
      change (vanishingDensity T M ω) * (1 * iterDiff x H ω) = _
      ring)
  have hae_sub : ∀ N : ℕ, (fun x ↦ pseudoChaosCoeffTM T M k (S N) x -
      pseudoChaosCoeffTM T M k F x) =ᵐ[rectMeasureTM T M k]
      pseudoChaosCoeffTM T M k (fun ω ↦ S N ω - F ω) := fun N ↦ by
    filter_upwards [hint_ae (S N) (hS N) (hS2 N), hint_ae F hF hF2] with x hxS hxF
    rw [pseudoChaosCoeffTM_apply, pseudoChaosCoeffTM_apply, pseudoChaosCoeffTM_apply,
      ← integral_sub hxS hxF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hdiff : iterDiff x (fun η ↦ S N η - F η) ω = iterDiff x (S N) ω - iterDiff x F ω := by
      rw [show (fun η ↦ S N η - F η) = fun η ↦ S N η + (-1 : ℝ) * F η from
        funext fun _ ↦ by ring, iterDiff_add, iterDiff_const_mul]; ring
    dsimp only; rw [hdiff]; ring
  have hnorm_le : ∀ N : ℕ,
      eLpNorm (fun x ↦ pseudoChaosCoeffTM T M k (S N) x - pseudoChaosCoeffTM T M k F x) 2
        (rectMeasureTM T M k) ≤
      ENNReal.ofReal C ^ (1 / 2 : ℝ) * eLpNorm (fun ω ↦ S N ω - F ω) 2 poissonP := fun N ↦ by
    have hlp_sub : MemLp (fun ω ↦ S N ω - F ω) 2 poissonP := (hS2 N).sub hF2
    have hbd := integral_sq_pseudoChaosCoeffTM_le T M k ((hS N).sub hF) hlp_sub
    have hbd1 : MemLp (pseudoChaosCoeffTM T M k (fun ω ↦ S N ω - F ω)) 2 (rectMeasureTM T M k) :=
      hbd.1
    have hbd2 : (∫ x, (pseudoChaosCoeffTM T M k (fun ω ↦ S N ω - F ω) x) ^ 2
        ∂rectMeasureTM T M k) ≤
        C * ∫ ω, (S N ω - F ω) ^ 2 ∂poissonP := hbd.2
    rw [eLpNorm_congr_ae (hae_sub N),
      eLpNorm_two_sq_eq_integral_sq
        (measurable_pseudoChaosCoeffTM T M k
          (show Measurable fun ω ↦ S N ω - F ω from (hS N).sub hF)).aestronglyMeasurable hbd1,
      eLpNorm_two_sq_eq_integral_sq
        (show Measurable fun ω ↦ S N ω - F ω from (hS N).sub hF).aestronglyMeasurable
        (show MemLp (fun ω ↦ S N ω - F ω) 2 poissonP from hlp_sub)]
    calc ENNReal.ofReal (∫ x, (pseudoChaosCoeffTM T M k (fun ω ↦ S N ω - F ω) x) ^ 2
            ∂rectMeasureTM T M k) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (C * ∫ ω, (S N ω - F ω) ^ 2 ∂poissonP) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hbd2) (by norm_num)
      _ = ENNReal.ofReal C ^ (1 / 2 : ℝ) *
            ENNReal.ofReal (∫ ω, (S N ω - F ω) ^ 2 ∂poissonP) ^ (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_mul hC_nn, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have ht_mul : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal C ^ (1 / 2 : ℝ) * eLpNorm (fun ω ↦ S N ω - F ω) 2 poissonP) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hconv
      (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top).ne)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_mul
    (fun _ ↦ bot_le) hnorm_le

theorem tendsto_eLpNorm_chaosKernel_of_memL2TM (T M : ℝ≥0) {F : ConfigX → ℝ}
    (hF_mem : MemL2TM T M F) :
    Tendsto (fun N : ℕ ↦ eLpNorm (fun ω ↦ F ω - ((∫ η, F η ∂poissonP) +
      ∑ j ∈ Finset.Icc 1 N, (1 / (j.factorial : ℝ)) *
        wienerItoIntTM T M j (chaosKernel j F) ω)) 2 poissonP) atTop (𝓝 0) := by
  rw [MemL2TM_def] at hF_mem
  rcases hF_mem with ⟨hF, hF2, f, hf_prop, hconv⟩
  have hae_j : ∀ j : ℕ, 1 ≤ j →
      wienerItoIntTM T M j (f j) =ᵐ[poissonP] wienerItoIntTM T M j (chaosKernel j F) := by
    intro j hj
    have hfk_ae := ae_eq_chaosKernel_of_memL2TM hF hF2 hf_prop hconv hj
    have hdiff_lp : MemLp (fun x ↦ f j x - chaosKernel j F x) 2 (rectMeasureTM T M j) :=
      (hf_prop j hj).2.2.sub
        (memLp_rectMeasureTM_of_spaceMeasure T M j (memLp_chaosKernel_two j hF hF2))
    have hdiff_symm : IsSymmetricFun (fun x ↦ f j x - chaosKernel j F x) := by
      rw [isSymmetricFun_iff]; intro σ x
      rw [(isSymmetricFun_iff.mp (hf_prop j hj).1) σ x,
        (isSymmetricFun_iff.mp (isSymmetricFun_chaosKernel j F)) σ x]
    have hdiff_meas : Measurable (fun x ↦ f j x - chaosKernel j F x) :=
      (hf_prop j hj).2.1.sub (measurable_chaosKernel j hF)
    have hsq0 : (∫ ω, (wienerItoIntTM T M j (fun x ↦ f j x - chaosKernel j F x) ω) ^ 2
        ∂poissonP) = 0 := by
      rw [integral_sq_wienerItoIntTM T M j hdiff_symm hdiff_meas hdiff_lp,
        show (∫ x, (f j x - chaosKernel j F x) ^ 2 ∂rectMeasureTM T M j) = 0 from
          integral_eq_zero_of_ae (hfk_ae.mono fun x hx ↦ by simp [hx]), mul_zero]
    have h0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (memLp_wienerItoIntTM_two T M j hdiff_meas hdiff_lp).integrable_sq).mp hsq0
    filter_upwards [wienerItoIntTM_sub_ae T M j ((hf_prop j hj).2.2.integrable one_le_two)
      ((memLp_rectMeasureTM_of_spaceMeasure T M j
        (memLp_chaosKernel_two j hF hF2)).integrable one_le_two), h0] with ω hsub hzero
    exact sub_eq_zero.mp (hsub.symm.trans (sq_eq_zero_iff.mp hzero))
  have hae_all : ∀ᵐ ω ∂poissonP, ∀ j : ℕ, 1 ≤ j →
      wienerItoIntTM T M j (f j) ω = wienerItoIntTM T M j (chaosKernel j F) ω := by
    rw [ae_all_iff]; intro j
    by_cases hj : 1 ≤ j
    · filter_upwards [hae_j j hj] with ω hω _; exact hω
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hj
  refine hconv.congr fun N ↦ eLpNorm_congr_ae ?_
  filter_upwards [hae_all] with ω hω
  congr 1; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hω j (Finset.mem_Icc.mp hj).1]

private lemma integral_mergeTuple_empty (T M : ℝ≥0) (m : ℕ) (φ : (Fin m → SpaceX) → ℝ) :
    (∫ y : Fin (m - (∅ : Finset (Fin m)).card) → SpaceX,
        φ (mergeTuple (∅ : Finset (Fin m)) Fin.elim0 y)
        ∂rectMeasureTM T M (m - (∅ : Finset (Fin m)).card)) =
      ∫ y : Fin m → SpaceX, φ y ∂rectMeasureTM T M m := by
  have hsub0 : ∀ u : Fin 0 → SpaceX, u = Fin.elim0 := fun u ↦ funext fun i ↦ Fin.elim0 i
  have h0 : rectMeasureTM T M 0 = Measure.dirac Fin.elim0 := by
    simpa [rectMeasureTM_def, MeasurableEquiv.map_map_symm,
      Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm.measurable,
      Subsingleton.elim ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → SpaceX) Unit).symm ())
        Fin.elim0]
      using congrArg (fun ν ↦ ν.map (MeasurableEquiv.ofUniqueOfUnique
        (Fin 0 → SpaceX) Unit).symm)
        (measurePreserving_pi_empty (fun _ : Fin 0 ↦ lebesgueX.restrict (rectTM T M))).map_eq
  let eP : (Fin 0 → SpaceX) × (Fin m → SpaceX) ≃ᵐ (Fin m → SpaceX) :=
    { toEquiv :=
        { toFun := fun z ↦ z.2
          invFun := fun y ↦ (Fin.elim0, y)
          left_inv := fun ⟨u, y⟩ ↦ Prod.ext (hsub0 u).symm rfl
          right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_snd
      measurable_invFun := measurable_const.prodMk measurable_id }
  have hmp_prod : MeasurePreserving eP.symm (rectMeasureTM T M m)
      ((rectMeasureTM T M 0).prod (rectMeasureTM T M m)) := by
    refine ⟨eP.symm.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply eP.symm.measurable hs, h0, Measure.prod_apply hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]
    congr 1
  have hmp_tot : MeasurePreserving (eP.symm.trans (mergeMeasurableEquiv (∅ : Finset (Fin m))))
      (rectMeasureTM T M m) (rectMeasureTM T M m) :=
    (mergeTuple_measurePreserving T M ∅).comp hmp_prod
  have hint := hmp_tot.integral_comp' (g := φ)
  refine Eq.trans ?_ hint
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  change φ (mergeTuple ∅ Fin.elim0 y) = φ (mergeMeasurableEquiv ∅ (Fin.elim0, y))
  rw [mergeMeasurableEquiv_apply]

theorem vanishingDensity_mul_wienerItoIntTM_eq (T M : ℝ≥0) (m : ℕ)
    (φ : (Fin m → SpaceX) → ℝ) (ω : ConfigX) :
    vanishingDensity T M ω * wienerItoIntTM T M m φ ω =
      vanishingDensity T M ω * ((-1 : ℝ) ^ m * ∫ y, φ y ∂rectMeasureTM T M m) := by
  rw [wienerItoIntTM_def, Finset.mul_sum, Finset.sum_eq_single ∅]
  · have hstep : ∀ {q : ℕ} (hq : q = 0) (ψ : (Fin q → SpaceX) → ℝ),
        vanishingDensity T M ω * ((-1 : ℝ) ^ (m - q) * factorialIntTM T M q ψ ω) =
        vanishingDensity T M ω * ((-1 : ℝ) ^ m * ψ (Fin.elim0 ∘ Fin.cast hq)) := by
      intro q hq ψ; subst hq; rw [Nat.sub_zero, factorialIntTM_zero]; rfl
    rw [hstep Finset.card_empty]
    have hcomp0 : (fun y : Fin (m - (∅ : Finset (Fin m)).card) → SpaceX ↦
        φ (mergeTuple ∅ (Fin.elim0 ∘ Fin.cast Finset.card_empty) y)) =
        fun y ↦ φ (mergeTuple ∅ Fin.elim0 y) := rfl
    rw [hcomp0, integral_mergeTuple_empty T M m φ]
  · intro J _ hJ
    have hJ_pos : 1 ≤ J.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
    rw [← mul_assoc, mul_comm (vanishingDensity T M ω), mul_assoc,
      vanishingDensity_mul_factorialIntTM_eq_zero T M hJ_pos _ ω, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ ∅))

end Papers.arxiv_2209_01972
