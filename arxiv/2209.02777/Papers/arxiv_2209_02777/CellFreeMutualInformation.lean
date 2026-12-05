module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Anand, Chandra R. Murthy, Ribhu
   Chopra, "Impact of Mobility on Downlink Cell-Free Massive MIMO Systems", arXiv:2209.02777
   (v1), https://arxiv.org/abs/2209.02777. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02777.CellFreeSpectralEfficiency
public import Papers.arxiv_2209_02777.ChannelCapacity

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalExpectation

/-!
# Shannon Mutual-Information Lower Bounds in Cell-Free Massive MIMO

This module formalizes the information-theoretic derivations in Appendices A and C of
Anand–Murthy–Chopra (`arXiv:2209.02777v1`) on the canonical Gaussian probability space
`cellFreeMeasure`:

1. **Appendix A conditional-expectation noise orthogonality (Equations `(30)`–`(31)`)**:
   for the effective non-Gaussian noise
   `w̃_{d, k}[n] = √(E_d) ∑_{k' ≠ k} d_{kk'}[n] q_{k'}[n] + w_{d, k}[n]` (`dlEffectiveNoise`),
   the conditional expectations given `d̂_{kk}` satisfy
   `𝔼[w̃_{d, k}[n] | d̂_{kk}] = 𝔼[q_k^*[n] w̃_{d, k}[n] | d̂_{kk}] =`
   `𝔼[d_{kk}^*[n] q_k^*[n] w̃_{d, k}[n] | d̂_{kk}] = 0` a.e.
2. **Appendix A side-information capacity lower bound (Eq. `(32)` / )**:
   `condExp_norm_sq_dlDataRx` expands `𝔼[‖r_{d, k}[n]‖² | d̂_{kk}]`, and
   `sideInfo_rate_le_mutualInfo_dlDataRx` proves the unconditional Shannon mutual-information lower
   bound on `I(q_k[n]; (r_{d, k}[n], d̂_{kk})) / ln 2` with zero callback hypotheses.
3. **Section III-B & Appendix C statistical-CSI capacity bound (Equations `(22)`–`(23)`)**:
   `cfSinrCSI_eq_moments` and `cfSeCSI_le_mutualInfo`, establishing that `SE_k^{CF, CSI}[n]` is an
   exact unconditional lower bound on `I(q_k[n]; r_{d, k}[n]) / ln 2`.

## Main declarations

- **Effective non-Gaussian downlink noise & Appendix A conditional expectations**:
  `CellFreeNetwork.dlEffectiveNoise`, `CellFreeNetwork.dlEffectiveNoise_def`,
  `CellFreeNetwork.dlDataRx_eq_signal_add_dlEffectiveNoise`,
  `CellFreeNetwork.condExp_dlEffectiveNoise_eq_zero`,
  `CellFreeNetwork.condExp_conj_dataSym_mul_dlEffectiveNoise_eq_zero`,
  `CellFreeNetwork.condExp_conj_effChannelAt_mul_conj_dataSym_mul_dlEffectiveNoise_eq_zero`,
  `CellFreeNetwork.condExp_norm_sq_dlDataRx`,
  `CellFreeNetwork.sideInfo_rate_le_mutualInfo_dlDataRx`.
- **Statistical CSI unconditional mutual-information lower bound (Section III-B & Appendix C)**:
  `CellFreeNetwork.cfSinrCSI_eq_moments`, `CellFreeNetwork.cfSeCSI_le_mutualInfo`.

## Source correspondence

- `main.tex`:
  - Appendix A (, Equations `(30)`–`(32)`, ):
    effective noise `w̃_{d, k}[n]`, conditional orthogonality given `d̂_{kk}`, conditional second
    moment, and side-information achievable rate lower bound.
  - Section III-B (, , Equations `(22)`–`(23)`) &
    Appendix C: channel-hardening achievable SE lower bound
    under statistical CSI.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2209_02777

/-! ### 1. $L^2$ Variance Decomposition, Orthogonal Sums, and Conditional Zero Helpers -/

private lemma memLp_conj' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : MemLp f 2 P) : MemLp (fun ω ↦ starRingEnd ℂ (f ω)) 2 P :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hf

private lemma integrable_conj' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (hf : Integrable f P) : Integrable (fun ω ↦ starRingEnd ℂ (f ω)) P :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hf

private lemma norm_sq_add_two' (u v : ℂ) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u * starRingEnd ℂ v).re + ‖v‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma isPoly2Mode_memLp_two {M L K τUp τDp τDd : ℕ}
    {F : CellFreeSampleSpace M L K τUp τDp τDd → ℂ} (hF : IsPoly2Mode F) :
    MemLp F 2 (cellFreeMeasure M L K τUp τDp τDd) := by
  rw [memLp_two_iff_integrable_sq_norm hF.integrable.aestronglyMeasurable]
  have h1 : (fun ω ↦ ‖F ω‖ ^ 2) = fun ω ↦ (F ω * starRingEnd ℂ (F ω)).re := by
    ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  rw [h1]
  exact (hF.integrable_mul hF.conj).re

private lemma integrable_stdMode {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable (stdMode idx) (cellFreeMeasure M L K τUp τDp τDd) := by
  simpa only [Fin.prod_univ_one, Finset.univ_eq_empty, Finset.prod_empty, mul_one] using
    integrable_prod_stdMode_mul_prod_conj (p := 1) (q := 0) (fun _ ↦ idx) Fin.elim0

private lemma integrable_normSq_stdMode {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Integrable (fun ω ↦ ‖stdMode idx ω‖ ^ 2) (cellFreeMeasure M L K τUp τDp τDd) := by
  have h1 : (fun ω ↦ ‖stdMode idx ω‖ ^ 2) =
      fun ω ↦ (stdMode idx ω * starRingEnd ℂ (stdMode idx ω)).re := by
    ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
  rw [h1]
  exact ((integrable_prod_stdMode_mul_prod_conj (p := 1) (q := 1)
    (fun _ ↦ idx) (fun _ ↦ idx)).congr (ae_of_all _ fun ω ↦ by
      simp only [Fin.prod_univ_one])).re

private lemma integral_normSq_stdMode {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd) :
    ∫ ω, ‖stdMode idx ω‖ ^ 2 ∂(cellFreeMeasure M L K τUp τDp τDd) = 1 := by
  have h1 : (fun ω ↦ ‖stdMode idx ω‖ ^ 2) =
      fun ω ↦ Complex.reCLM (stdMode idx ω * starRingEnd ℂ (stdMode idx ω)) := by
    ext ω; rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]; rfl
  have hint : Integrable (fun ω ↦ stdMode idx ω * starRingEnd ℂ (stdMode idx ω))
      (cellFreeMeasure M L K τUp τDp τDd) :=
    (integrable_prod_stdMode_mul_prod_conj (p := 1) (q := 1)
      (fun _ ↦ idx) (fun _ ↦ idx)).congr (ae_of_all _ fun ω ↦ by simp only [Fin.prod_univ_one])
  rw [h1, Complex.reCLM.integral_comp_comm hint, integral_stdMode_mul_conj idx idx,
    ite_eq_left rfl]
  rfl

private lemma integral_normSq_sub_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℂ} (hG : MemLp G 2 P) :
    ∫ ω, ‖G ω - ∫ ω', G ω' ∂P‖ ^ 2 ∂P =
      (∫ ω, Complex.normSq (G ω) ∂P) - ‖∫ ω, G ω ∂P‖ ^ 2 := by
  let gMean : ℂ := ∫ ω, G ω ∂P
  let dG : Ω → ℂ := fun ω ↦ G ω - gMean
  have hdG : MemLp dG 2 P := hG.sub (memLp_const gMean)
  have hI : Integrable (fun ω ↦ 2 * (gMean * starRingEnd ℂ (dG ω)).re) P :=
    (integrable_conj' (hdG.integrable one_le_two) |>.const_mul gMean).re.const_mul 2
  have hcross : ∫ ω, (gMean * starRingEnd ℂ (dG ω)).re ∂P = 0 := by
    have hint : Integrable (fun ω ↦ gMean * starRingEnd ℂ (dG ω)) P :=
      (integrable_conj' (hdG.integrable one_le_two)).const_mul gMean
    have hre : (fun ω ↦ (gMean * starRingEnd ℂ (dG ω)).re) =
        fun ω ↦ Complex.reCLM (gMean * starRingEnd ℂ (dG ω)) := rfl
    rw [hre, Complex.reCLM.integral_comp_comm hint, integral_const_mul,
      integral_conj, integral_sub (hG.integrable one_le_two) (integrable_const gMean)]
    simp [gMean]
  have h1 := integral_add ((integrable_const (‖gMean‖ ^ 2)).add hI) hdG.norm.integrable_sq
  have h2 := integral_add (integrable_const (‖gMean‖ ^ 2)) hI
  dsimp only [Pi.add_apply] at h1 h2
  have hG_eq : ∫ ω, ‖G ω‖ ^ 2 ∂P =
      ∫ ω, (‖gMean‖ ^ 2 + 2 * (gMean * starRingEnd ℂ (dG ω)).re) + ‖dG ω‖ ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ by
      change ‖G ω‖ ^ 2 = (‖gMean‖ ^ 2 + 2 * (gMean * starRingEnd ℂ (dG ω)).re) + ‖dG ω‖ ^ 2
      have hGω : G ω = gMean + dG ω := by simp [dG]
      rw [hGω, norm_sq_add_two'])
  have hnsq : (∫ ω, Complex.normSq (G ω) ∂P) = ∫ ω, ‖G ω‖ ^ 2 ∂P :=
    integral_congr_ae (ae_of_all _ fun ω ↦ Complex.normSq_eq_norm_sq (G ω))
  rw [hnsq, hG_eq, h1, h2, integral_const_mul, hcross, mul_zero, add_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

private lemma integral_normSq_finsetSum_of_uncorr {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, f i ω * starRingEnd ℂ (f j ω) ∂P = 0) :
    ∫ ω, ‖∑ i ∈ s, f i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖f i ω‖ ^ 2 ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have ha2 : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a t)
    have ht2 : ∀ i ∈ t, MemLp (f i) 2 P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum2 : MemLp (fun ω ↦ ∑ i ∈ t, f i ω) 2 P := by
      clear ih horth hf ha
      induction t using Finset.induction with
      | empty => exact memLp_const (0 : ℂ)
      | insert b u hb ihu =>
        have hb2 := ht2 b (Finset.mem_insert_self b u)
        have hu2 := ihu fun i hi ↦ ht2 i (Finset.mem_insert_of_mem hi)
        have h1 : (fun ω ↦ ∑ i ∈ insert b u, f i ω) =
            (fun ω ↦ f b ω) + (fun ω ↦ ∑ i ∈ u, f i ω) := by
          ext ω; simp [Finset.sum_insert hb]
        rw [h1]
        exact hb2.add hu2
    have hsum_conj : MemLp (fun ω ↦ starRingEnd ℂ (∑ i ∈ t, f i ω)) 2 P :=
      memLp_conj' hsum2
    have hI : Integrable (fun ω ↦ 2 * (f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω)).re) P :=
      ((ha2.integrable_mul hsum_conj).re.const_mul 2)
    have hcross : ∫ ω, (f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω)).re ∂P = 0 := by
      have hint : Integrable (fun ω ↦ f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω)) P :=
        ha2.integrable_mul hsum_conj
      have hre : (fun ω ↦ (f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω)).re) =
          fun ω ↦ Complex.reCLM (f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω)) := rfl
      have hcongr_sum : ∫ ω, f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω) ∂P =
          ∫ ω, ∑ i ∈ t, f a ω * starRingEnd ℂ (f i ω) ∂P :=
        integral_congr_ae (ae_of_all _ fun ω ↦ by simp only [map_sum, Finset.mul_sum])
      have hint_sum' : ∫ ω, ∑ i ∈ t, f a ω * starRingEnd ℂ (f i ω) ∂P =
          ∑ i ∈ t, ∫ ω, f a ω * starRingEnd ℂ (f i ω) ∂P :=
        integral_finsetSum t fun i hi ↦ ha2.integrable_mul (memLp_conj' (ht2 i hi))
      rw [hre, Complex.reCLM.integral_comp_comm hint, hcongr_sum, hint_sum',
        Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a t) i
          (Finset.mem_insert_of_mem hi) (fun eq ↦ ha (eq ▸ hi)),
        map_zero]
    have h1 := integral_add (ha2.norm.integrable_sq.add hI) hsum2.norm.integrable_sq
    have h2 := integral_add ha2.norm.integrable_sq hI
    dsimp only [Pi.add_apply] at h1 h2
    have hsum_eq : ∫ ω, ‖∑ i ∈ insert a t, f i ω‖ ^ 2 ∂P =
        ∫ ω, (‖f a ω‖ ^ 2 + 2 * (f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω)).re) +
          ‖∑ i ∈ t, f i ω‖ ^ 2 ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ by
        simp only [Finset.sum_insert ha, norm_sq_add_two'])
    rw [Finset.sum_insert ha, hsum_eq, h1, h2, integral_const_mul, hcross, mul_zero, add_zero,
      ih ht2 fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij]

/-- If `U` has zero mean and is independent of `(V, Z)` under `P`, then the conditional expectation
`P[fun ω ↦ U ω * V ω | comap Z]` vanishes almost everywhere. -/
private lemma condExp_mul_eq_zero_of_indep_pair {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U V : Ω → ℂ} {Z : Ω → γ}
    (hZ : Measurable Z) (hU_meas : Measurable U) (hV_meas : Measurable V)
    (hU_int : Integrable U P) (hV_int : Integrable V P)
    (hU_zero : ∫ ω, U ω ∂P = 0)
    (hind : IndepFun U (fun ω ↦ (V ω, Z ω)) P) :
    P[fun ω ↦ U ω * V ω | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
  have hindUV : IndepFun U V P := hind.comp measurable_id measurable_fst
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le
    (hindUV.integrable_mul hU_int hV_int)
    (fun _ _ _ ↦ integrableOn_zero)
    (fun s hs _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable
  simp only [Pi.zero_apply, integral_zero]
  obtain ⟨B, hB, rfl⟩ := hs
  let indB : γ → ℂ := Set.indicator B (fun _ ↦ 1)
  have hindB_meas : Measurable indB := measurable_const.indicator hB
  have hprod_indep : IndepFun U (fun ω ↦ V ω * indB (Z ω)) P :=
    hind.comp measurable_id (measurable_fst.mul (hindB_meas.comp measurable_snd))
  have hV_ind_int : Integrable (fun ω ↦ V ω * indB (Z ω)) P := by
    refine hV_int.mono (hV_meas.mul (hindB_meas.comp hZ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hz : Z ω ∈ B <;> simp [indB, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  have hind_eq : Set.indicator (Z ⁻¹' B) (fun ω ↦ U ω * V ω) =
      fun ω ↦ U ω * (V ω * indB (Z ω)) := by
    ext ω
    by_cases hz : Z ω ∈ B <;>
      simp [indB, Set.mem_preimage, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  rw [← integral_indicator (hZ hB), hind_eq,
    hprod_indep.integral_fun_mul_eq_mul_integral hU_meas.aestronglyMeasurable
      hV_ind_int.aestronglyMeasurable,
    hU_zero, zero_mul]

private lemma condExp_finsetSum_eq_zero {Ω ι : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℂ}
    (hf_int : ∀ i ∈ s, Integrable (f i) P)
    (hf_zero : ∀ i ∈ s, P[f i | m] =ᵐ[P] 0) :
    P[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[P] 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (condExp_zero (μ := P) (m := m) (E := ℂ)).eventuallyEq
  | insert a t ha ih =>
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) P :=
      integrable_finsetSum t fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi)
    have h1 : (fun ω ↦ ∑ i ∈ insert a t, f i ω) =
        (f a) + (fun ω ↦ ∑ i ∈ t, f i ω) := by
      ext ω; simp [Finset.sum_insert ha]
    rw [h1]
    filter_upwards [condExp_add (hf_int a (Finset.mem_insert_self a t)) hsum_int m,
      hf_zero a (Finset.mem_insert_self a t),
      ih (fun i hi ↦ hf_int i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_zero i (Finset.mem_insert_of_mem hi))] with ω hadd ha0 ht0
    simp only [Pi.add_apply, Pi.zero_apply] at hadd ha0 ht0 ⊢
    rw [hadd, ha0, ht0, add_zero]

/-- If `U : Ω → ℝ` is nonnegative, integrates to `1`, and is independent of `(W, Z)` under `P`,
then `P[fun ω ↦ U ω * W ω | comap Z] =ᵐ[P] P[W | comap Z]`. -/
private lemma condExp_real_mul_eq_condExp_of_indep_one {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {U W : Ω → ℝ} {Z : Ω → γ}
    (hZ : Measurable Z) (hU_meas : Measurable U) (hW_meas : Measurable W)
    (hU_int : Integrable U P) (hW_int : Integrable W P)
    (hU_one : ∫ ω, U ω ∂P = 1)
    (hind : IndepFun U (fun ω ↦ (W ω, Z ω)) P) :
    P[fun ω ↦ U ω * W ω | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      P[W | MeasurableSpace.comap Z inferInstance] := by
  have hindUW : IndepFun U W P := hind.comp measurable_id measurable_fst
  have hprod_int : Integrable (fun ω ↦ U ω * W ω) P := hindUW.integrable_mul hU_int hW_int
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hZ.comap_le hprod_int
    (fun s _ _ ↦ integrable_condExp.integrableOn)
    (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hZ.comap_le hW_int hs]
  obtain ⟨B, hB, rfl⟩ := hs
  let indB : γ → ℝ := Set.indicator B (fun _ ↦ 1)
  have hindB_meas : Measurable indB := measurable_const.indicator hB
  have hprod_indep : IndepFun U (fun ω ↦ W ω * indB (Z ω)) P :=
    hind.comp measurable_id (measurable_fst.mul (hindB_meas.comp measurable_snd))
  have hW_ind_int : Integrable (fun ω ↦ W ω * indB (Z ω)) P := by
    refine hW_int.mono (hW_meas.mul (hindB_meas.comp hZ)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hz : Z ω ∈ B <;> simp [indB, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  have hind_lhs : Set.indicator (Z ⁻¹' B) (fun ω ↦ U ω * W ω) =
      fun ω ↦ U ω * (W ω * indB (Z ω)) := by
    ext ω
    by_cases hz : Z ω ∈ B <;>
      simp [indB, Set.mem_preimage, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  have hind_rhs : Set.indicator (Z ⁻¹' B) W = fun ω ↦ W ω * indB (Z ω) := by
    ext ω
    by_cases hz : Z ω ∈ B <;>
      simp [indB, Set.mem_preimage, Set.indicator_of_mem, Set.indicator_of_notMem, hz]
  rw [← integral_indicator (hZ hB), ← integral_indicator (hZ hB), hind_lhs, hind_rhs,
    hprod_indep.integral_fun_mul_eq_mul_integral hU_meas.aestronglyMeasurable
      hW_ind_int.aestronglyMeasurable,
    hU_one, one_mul]

private lemma condExp_two_re_eq_zero {Ω : Type*} (m : MeasurableSpace Ω) [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℂ} (hf_int : Integrable f P)
    (hf_ce : P[f | m] =ᵐ[P] 0) :
    P[fun ω ↦ 2 * (f ω).re | m] =ᵐ[P] 0 := by
  have hre_fn : (fun ω ↦ (f ω).re) = ⇑Complex.reCLM ∘ f := rfl
  have hre_comm := Complex.reCLM.comp_condExp_comm (μ := P) (m := m) hf_int
  have hre_ce : P[fun ω ↦ (f ω).re | m] =ᵐ[P] 0 := by
    rw [hre_fn]
    filter_upwards [hre_comm.symm, hf_ce] with ω h1 h2
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, map_zero]
  have hsmul_fn : (fun ω ↦ 2 * (f ω).re) = (2 : ℝ) • fun ω ↦ (f ω).re := by
    ext ω; simp [smul_eq_mul]
  rw [hsmul_fn]
  filter_upwards [condExp_smul (2 : ℝ) (fun ω ↦ (f ω).re) m, hre_ce] with ω h1 h2
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
  rw [h1, h2, mul_zero]

private lemma condExp_normSq_add_of_cond_orth {Ω : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] {P : Measure Ω} {u v : Ω → ℂ}
    (hu : MemLp u 2 P) (hv : MemLp v 2 P)
    (horth : P[fun ω ↦ u ω * starRingEnd ℂ (v ω) | m] =ᵐ[P] 0) :
    P[fun ω ↦ ‖u ω + v ω‖ ^ 2 | m] =ᵐ[P]
      P[fun ω ↦ ‖u ω‖ ^ 2 | m] + P[fun ω ↦ ‖v ω‖ ^ 2 | m] := by
  have huv_int : Integrable (fun ω ↦ u ω * starRingEnd ℂ (v ω)) P :=
    hu.integrable_mul (memLp_conj' hv)
  have hcross_int : Integrable (fun ω ↦ 2 * (u ω * starRingEnd ℂ (v ω)).re) P :=
    huv_int.re.const_mul 2
  have hcross_ce := condExp_two_re_eq_zero m huv_int horth
  have hsplit : (fun ω ↦ ‖u ω + v ω‖ ^ 2) =
      ((fun ω ↦ ‖u ω‖ ^ 2) + fun ω ↦ 2 * (u ω * starRingEnd ℂ (v ω)).re) +
        fun ω ↦ ‖v ω‖ ^ 2 := by
    ext ω; exact norm_sq_add_two' (u ω) (v ω)
  rw [hsplit]
  filter_upwards [condExp_add (hu.norm.integrable_sq.add hcross_int) hv.norm.integrable_sq m,
    condExp_add hu.norm.integrable_sq hcross_int m, hcross_ce] with ω h1 h2 hc
  simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 hc ⊢
  rw [h1, h2, hc, add_zero]

private lemma condExp_normSq_finsetSum_of_cond_orth {Ω ι : Type*} (m : MeasurableSpace Ω)
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      P[fun ω ↦ f i ω * starRingEnd ℂ (f j ω) | m] =ᵐ[P] 0) :
    P[fun ω ↦ ‖∑ i ∈ s, f i ω‖ ^ 2 | m] =ᵐ[P]
      ∑ i ∈ s, P[fun ω ↦ ‖f i ω‖ ^ 2 | m] := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact (condExp_zero (μ := P) (m := m) (E := ℝ)).eventuallyEq
  | insert a t ha ih =>
    have ha2 : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a t)
    have ht2 : ∀ i ∈ t, MemLp (f i) 2 P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum2 : MemLp (fun ω ↦ ∑ i ∈ t, f i ω) 2 P := by
      clear ih horth hf ha
      induction t using Finset.induction with
      | empty => exact memLp_const (0 : ℂ)
      | insert b u hb ihu =>
        have hb2 := ht2 b (Finset.mem_insert_self b u)
        have hu2 := ihu fun i hi ↦ ht2 i (Finset.mem_insert_of_mem hi)
        have h1 : (fun ω ↦ ∑ i ∈ insert b u, f i ω) =
            (fun ω ↦ f b ω) + (fun ω ↦ ∑ i ∈ u, f i ω) := by
          ext ω; simp [Finset.sum_insert hb]
        rw [h1]; exact hb2.add hu2
    have hcross_eq : (fun ω ↦ f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω)) =
        fun ω ↦ ∑ i ∈ t, f a ω * starRingEnd ℂ (f i ω) := by
      ext ω; simp only [map_sum, Finset.mul_sum]
    have horth_sum : P[fun ω ↦ f a ω * starRingEnd ℂ (∑ i ∈ t, f i ω) | m] =ᵐ[P] 0 := by
      rw [hcross_eq]
      exact condExp_finsetSum_eq_zero m P t
        (fun i hi ↦ ha2.integrable_mul (memLp_conj' (ht2 i hi)))
        (fun i hi ↦ horth a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi)))
    have hins : (fun ω ↦ ‖∑ i ∈ insert a t, f i ω‖ ^ 2) =
        fun ω ↦ ‖f a ω + ∑ i ∈ t, f i ω‖ ^ 2 := by
      ext ω; simp only [Finset.sum_insert ha]
    rw [hins, Finset.sum_insert ha]
    filter_upwards [condExp_normSq_add_of_cond_orth m ha2 hsum2 horth_sum,
      ih ht2 fun i hi j hj hij ↦
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij] with ω h1 h2
    simp only [Pi.add_apply] at h1 ⊢
    rw [h1, h2]

namespace CellFreeNetwork

/-! ### 2. Measurability and Mode-Support Helpers for Cell-Free Signals -/

private lemma dataSym_eq_stdMode {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    net.dataSym k n = stdMode (CellFreeNoiseIdx.dataSym k ⟨n, hn⟩) := by
  ext ω; rw [dataSym_def, dite_eq_left hn]

private lemma dlDataNoise_eq_stdMode {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    net.dlDataNoise k n = stdMode (CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩) := by
  ext ω; rw [dlDataNoise_def, dite_eq_left hn]

private lemma channelVec_eq_modes {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) (l : Fin L) (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.channelVec m k n ω l =
      (net.jakesCorr k n : ℂ) * ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
          stdMode (CellFreeNoiseIdx.initChannel m k l) ω +
        (net.jakesInnov k n : ℂ) * ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
          stdMode (CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩) ω := by
  rw [channelVec_apply, channelVecZero_apply, smallScaleChannel_apply, innovVec_apply,
    dite_eq_left hn]
  ring

private lemma channelVec_eq_modes_ge {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) {n : ℕ}
    (hn : ¬ n < τUp + τDp + τDd) (l : Fin L) (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.channelVec m k n ω l =
      (net.jakesCorr k n : ℂ) * ((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
        stdMode (CellFreeNoiseIdx.initChannel m k l) ω := by
  rw [channelVec_apply, channelVecZero_apply, smallScaleChannel_apply, innovVec_apply,
    dite_eq_right hn]
  ring

private lemma channelEstUp_eq_modes {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (l : Fin L)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.channelEstUp m k ω l =
      (net.mmseCoeffUp m k : ℂ) * ∑ t : Fin τUp,
        (((Real.sqrt (τUp * net.snrUp) : ℝ) : ℂ) *
          (∑ k' : Fin K, ((Real.sqrt (net.largeScaleFading m k') : ℝ) : ℂ) *
            stdMode (CellFreeNoiseIdx.initChannel m k' l) ω *
            starRingEnd ℂ (net.pilotUp k' t)) +
          stdMode (CellFreeNoiseIdx.ulNoise m l t) ω) * net.pilotUp k t := rfl

private lemma measurable_channelEstUp {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (m : Fin M) (k : Fin K) (l : Fin L) :
    Measurable (fun ω ↦ net.channelEstUp m k ω l) := by
  simp_rw [net.channelEstUp_eq_modes m k l]
  refine Measurable.const_mul (Finset.measurable_sum _ fun t _ ↦ Measurable.mul
    (Measurable.add ((Finset.measurable_sum _ fun k' _ ↦
      ((measurable_stdMode _).const_mul _).mul_const _).const_mul _)
      (measurable_stdMode _)) measurable_const) _

private lemma measurable_effChannel {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) :
    Measurable (net.effChannel k k') := by
  change Measurable (fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
    ∑ l : Fin L, (((Real.sqrt (net.largeScaleFading m k) : ℝ) : ℂ) *
      stdMode (CellFreeNoiseIdx.initChannel m k l) ω) *
      starRingEnd ℂ (net.channelEstUp m k' ω l))
  exact Finset.measurable_sum _ fun m _ ↦ Measurable.const_mul
    (Finset.measurable_sum _ fun l _ ↦
      (((measurable_stdMode _).const_mul _).mul
        (Complex.continuous_conj.measurable.comp (net.measurable_channelEstUp m k' l)))) _

private lemma measurable_dlPilotProcessed {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    Measurable (net.dlPilotProcessed k) := by
  rw [net.dlPilotProcessed_eq_sum k]
  refine Measurable.add
    (Measurable.const_mul (Finset.measurable_sum _ fun k' _ ↦
      (net.measurable_effChannel k k').const_mul _) _)
    (Finset.measurable_sum _ fun t _ ↦
      (measurable_stdMode (CellFreeNoiseIdx.dlNoise k t)).const_mul _)

/-- Measurability of the downlink MMSE channel estimate `d̂_{kk}`. -/
lemma measurable_effChannelEst {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    Measurable (net.effChannelEst k) := by
  have heq : net.effChannelEst k = fun ω ↦
      ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) +
      ((Real.sqrt (τDp * net.snrDp) *
        (∑ m : Fin M, (L : ℝ) * net.powerControl m k * net.estVarUp m k *
          net.largeScaleFading m k) /
        (1 + τDp * net.snrDp * ∑ m : Fin M, ∑ k' : Fin K,
          (L : ℝ) * net.powerControl m k' * net.estVarUp m k' * net.largeScaleFading m k *
            Complex.normSq (pilotInner (net.pilotDp k') (net.pilotDp k))) : ℝ) : ℂ) *
      (net.dlPilotProcessed k ω -
        ((Real.sqrt (τDp * net.snrDp) : ℝ) : ℂ) *
          ((∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) :
            ℂ)) :=
    funext (net.effChannelEst_def k)
  rw [heq]
  exact measurable_const.add
    (((net.measurable_dlPilotProcessed k).sub measurable_const).const_mul _)

private lemma measurable_effChannelAt {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) (n : ℕ) :
    Measurable (net.effChannelAt k k' n) := by
  change Measurable (fun ω ↦ ∑ m : Fin M, ((Real.sqrt (net.powerControl m k') : ℝ) : ℂ) *
    ∑ l : Fin L, net.channelVec m k n ω l * starRingEnd ℂ (net.channelEstUp m k' ω l))
  have hm_cv : ∀ m l, Measurable (fun ω ↦ net.channelVec m k n ω l) := fun m l ↦ by
    by_cases hn : n < τUp + τDp + τDd
    · simp_rw [net.channelVec_eq_modes m k hn l]
      exact ((measurable_stdMode _).const_mul _).add ((measurable_stdMode _).const_mul _)
    · simp_rw [net.channelVec_eq_modes_ge m k hn l]
      exact (measurable_stdMode _).const_mul _
  exact Finset.measurable_sum _ fun m _ ↦ Measurable.const_mul
    (Finset.measurable_sum _ fun l _ ↦
      (hm_cv m l).mul
        (Complex.continuous_conj.measurable.comp (net.measurable_channelEstUp m k' l))) _

private lemma measurable_dataSym {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    Measurable (net.dataSym k n) := by
  rw [net.dataSym_eq_stdMode k hn]; exact measurable_stdMode _

private lemma effChannel_eq_of_eq_on_nonData {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K)
    {S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)}
    (hinit : ∀ m j l, CellFreeNoiseIdx.initChannel m j l ∈ S)
    (hul : ∀ m l t, CellFreeNoiseIdx.ulNoise m l t ∈ S)
    {ω₁ ω₂ : CellFreeSampleSpace M L K τUp τDp τDd}
    (hω : ∀ j ∈ S, stdMode j ω₁ = stdMode j ω₂) :
    net.effChannel k k' ω₁ = net.effChannel k k' ω₂ := by
  simp only [effChannel_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
  have h1 : net.channelVecZero m k ω₁ l = net.channelVecZero m k ω₂ l := by
    simp only [channelVecZero_apply, smallScaleChannel_apply, hω _ (hinit m k l)]
  have h2 : net.channelEstUp m k' ω₁ l = net.channelEstUp m k' ω₂ l := by
    rw [net.channelEstUp_eq_modes m k' l, net.channelEstUp_eq_modes m k' l]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦
      congrArg (· * net.pilotUp k' t) (congrArg₂ (· + ·) ?_ ?_)
    · exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [hω _ (hinit m j l)])
    · exact hω _ (hul m l t)
  rw [h1, h2]

private lemma effChannelEst_eq_of_eq_on_nonData {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K)
    {S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)}
    (hinit : ∀ m j l, CellFreeNoiseIdx.initChannel m j l ∈ S)
    (hul : ∀ m l t, CellFreeNoiseIdx.ulNoise m l t ∈ S)
    (hdl : ∀ t, CellFreeNoiseIdx.dlNoise k t ∈ S)
    {ω₁ ω₂ : CellFreeSampleSpace M L K τUp τDp τDd}
    (hω : ∀ j ∈ S, stdMode j ω₁ = stdMode j ω₂) :
    net.effChannelEst k ω₁ = net.effChannelEst k ω₂ := by
  have hdp : net.dlPilotProcessed k ω₁ = net.dlPilotProcessed k ω₂ := by
    rw [congrFun (net.dlPilotProcessed_eq_sum k) ω₁, congrFun (net.dlPilotProcessed_eq_sum k) ω₂]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k' _ ↦
        congrArg _ (net.effChannel_eq_of_eq_on_nonData k k' hinit hul hω)
    · exact Finset.sum_congr rfl fun t _ ↦ congrArg _ (hω _ (hdl t))
  rw [effChannelEst_def, effChannelEst_def, hdp]

private lemma effChannelAt_eq_of_eq_on_nonData {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd)
    {S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)}
    (hinit : ∀ m j l, CellFreeNoiseIdx.initChannel m j l ∈ S)
    (haging : ∀ m l, CellFreeNoiseIdx.agingInnov m k l ⟨n, hn⟩ ∈ S)
    (hul : ∀ m l t, CellFreeNoiseIdx.ulNoise m l t ∈ S)
    {ω₁ ω₂ : CellFreeSampleSpace M L K τUp τDp τDd}
    (hω : ∀ j ∈ S, stdMode j ω₁ = stdMode j ω₂) :
    net.effChannelAt k k' n ω₁ = net.effChannelAt k k' n ω₂ := by
  simp only [effChannelAt_def]
  refine Finset.sum_congr rfl fun m _ ↦ congrArg _ (Finset.sum_congr rfl fun l _ ↦ ?_)
  have h1 : net.channelVec m k n ω₁ l = net.channelVec m k n ω₂ l := by
    rw [net.channelVec_eq_modes m k hn l, net.channelVec_eq_modes m k hn l,
      hω _ (hinit m k l), hω _ (haging m l)]
  have h2 : net.channelEstUp m k' ω₁ l = net.channelEstUp m k' ω₂ l := by
    rw [net.channelEstUp_eq_modes m k' l, net.channelEstUp_eq_modes m k' l]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ congrArg (· * net.pilotUp k' t) (congrArg₂ (· + ·) ?_ ?_)
    · exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [hω _ (hinit m j l)])
    · exact hω _ (hul m l t)
  rw [h1, h2]

private lemma effChannelAt_indep_dataSym {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    IndepFun (stdMode (CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩))
      (net.effChannelAt k k' n) (cellFreeMeasure M L K τUp τDp τDd) := by
  let S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd) :=
    Finset.univ.filter fun idx ↦ idx ≠ CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩
  refine indepFun_stdMode_of_support (CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩) S (by simp [S])
    (net.measurable_effChannelAt k k' n) fun ω₁ ω₂ hω ↦ ?_
  exact net.effChannelAt_eq_of_eq_on_nonData k k' hn
    (fun _ _ _ ↦ by simp [S]) (fun _ _ ↦ by simp [S]) (fun _ _ _ ↦ by simp [S]) hω

private lemma memLp_effChannelAt_mul_dataSym {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    MemLp (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
      net.effChannelAt k k' n ω * net.dataSym k' n ω) 2
      (cellFreeMeasure M L K τUp τDp τDd) := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  let idx := CellFreeNoiseIdx.dataSym (M := M) (L := L) (K := K) (τUp := τUp)
    (τDp := τDp) (τDd := τDd) k' ⟨n, hn⟩
  have hnsq : (fun ω ↦ ‖net.effChannelAt k k' n ω * stdMode idx ω‖ ^ 2) =
      fun ω ↦ ‖net.effChannelAt k k' n ω‖ ^ 2 * ‖stdMode idx ω‖ ^ 2 := by
    ext ω; rw [norm_mul, mul_pow]
  have hind_nsq : IndepFun (fun ω ↦ ‖net.effChannelAt k k' n ω‖ ^ 2)
      (fun ω ↦ ‖stdMode idx ω‖ ^ 2) P :=
    (net.effChannelAt_indep_dataSym k k' hn).symm.comp
      (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) (by fun_prop)
  have hint_sq : Integrable (fun ω ↦ ‖net.effChannelAt k k' n ω * stdMode idx ω‖ ^ 2) P := by
    rw [hnsq]
    exact hind_nsq.integrable_mul
      (isPoly2Mode_memLp_two (net.isPoly2Mode_effChannelAt k k' n)).norm.integrable_sq
      (integrable_normSq_stdMode idx)
  have hprod_mem : MemLp (fun ω ↦ net.effChannelAt k k' n ω * stdMode idx ω) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      ((net.measurable_effChannelAt k k' n).mul (measurable_stdMode idx)).aestronglyMeasurable).2
      hint_sq
  have h1 : (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
      net.effChannelAt k k' n ω * net.dataSym k' n ω) =
      fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) * (net.effChannelAt k k' n ω * stdMode idx ω) := by
    ext ω; rw [congrFun (net.dataSym_eq_stdMode k' hn) ω, mul_assoc]
  rw [h1]
  exact hprod_mem.const_mul ((Real.sqrt net.snrData : ℝ) : ℂ)

private lemma muiInterference_eq_sum {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
      ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω) =
      fun ω ↦ ∑ k' ∈ Finset.univ.erase k,
        ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k' n ω * net.dataSym k' n ω := by
  ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ (mul_assoc _ _ _).symm

private lemma memLp_muiInterference {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    MemLp (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
      ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω) 2
      (cellFreeMeasure M L K τUp τDp τDd) := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  have hsum_mem : ∀ s : Finset (Fin K),
      (∀ k' ∈ s, MemLp (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
        net.effChannelAt k k' n ω * net.dataSym k' n ω) 2 P) →
      MemLp (fun ω ↦ ∑ k' ∈ s, ((Real.sqrt net.snrData : ℝ) : ℂ) *
        net.effChannelAt k k' n ω * net.dataSym k' n ω) 2 P := by
    intro s hs
    induction s using Finset.induction with
    | empty => exact memLp_const (0 : ℂ)
    | insert a t ha ih =>
      have ha2 := hs a (Finset.mem_insert_self a t)
      have ht2 := ih fun k' hk' ↦ hs k' (Finset.mem_insert_of_mem hk')
      have h1 : (fun ω ↦ ∑ k' ∈ insert a t, ((Real.sqrt net.snrData : ℝ) : ℂ) *
          net.effChannelAt k k' n ω * net.dataSym k' n ω) =
          (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
            net.effChannelAt k a n ω * net.dataSym a n ω) +
          (fun ω ↦ ∑ k' ∈ t, ((Real.sqrt net.snrData : ℝ) : ℂ) *
            net.effChannelAt k k' n ω * net.dataSym k' n ω) := by
        ext ω; simp [Finset.sum_insert ha]
      rw [h1]
      exact ha2.add ht2
  rw [net.muiInterference_eq_sum k n]
  exact hsum_mem _ fun k' _ ↦ net.memLp_effChannelAt_mul_dataSym k k' hn

private lemma integral_muiInterference {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    ∫ ω, ((Real.sqrt net.snrData : ℝ) : ℂ) *
      ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω
      ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
  rw [net.muiInterference_eq_sum k n, integral_finsetSum (Finset.univ.erase k) fun k' _ ↦
    (net.memLp_effChannelAt_mul_dataSym k k' hn).integrable one_le_two]
  refine Finset.sum_eq_zero fun k' _ ↦ ?_
  let idx := CellFreeNoiseIdx.dataSym (M := M) (L := L) (K := K) (τUp := τUp)
    (τDp := τDp) (τDd := τDd) k' ⟨n, hn⟩
  have hind : IndepFun (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k' n ω)
      (stdMode idx) (cellFreeMeasure M L K τUp τDp τDd) :=
    (net.effChannelAt_indep_dataSym k k' hn).symm.comp
      (φ := fun z : ℂ ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) * z) (ψ := id)
      (by fun_prop) measurable_id
  have h1 : (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k' n ω *
      net.dataSym k' n ω) =
      fun ω ↦ (((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k' n ω) *
        stdMode idx ω := by
    ext ω; rw [congrFun (net.dataSym_eq_stdMode k' hn) ω]
  rw [h1, hind.integral_fun_mul_eq_mul_integral
    ((net.isPoly2Mode_effChannelAt k k' n).integrable.const_mul _).aestronglyMeasurable
    (measurable_stdMode idx).aestronglyMeasurable, integral_stdMode, mul_zero]

/-! ### 3. Appendix A: Effective Noise Conditional Expectations & Side-Information Bound -/

/-- Effective non-Gaussian downlink noise `w̃_{d, k}[n]` at UE `k` and symbol instant `n`
(Appendix A, `main.tex` line 835):
`w̃_{d, k}[n] = √(E_d) ∑_{k' ≠ k} d_{kk'}[n] q_{k'}[n] + w_{d, k}[n]`. -/
def dlEffectiveNoise {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) : ℂ :=
  ((Real.sqrt net.snrData : ℝ) : ℂ) *
    (∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω) +
    net.dlDataNoise k n ω

theorem dlEffectiveNoise_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlEffectiveNoise k n ω =
      ((Real.sqrt net.snrData : ℝ) : ℂ) *
        (∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω) +
        net.dlDataNoise k n ω := rfl

/-- Appendix A (`main.tex` line 833): decomposition of the received downlink signal `r_{d, k}[n]`
into desired signal plus effective non-Gaussian noise:
`r_{d, k}[n] = √(E_d) d_{kk}[n] q_k[n] + w̃_{d, k}[n]`. -/
theorem dlDataRx_eq_signal_add_dlEffectiveNoise {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (ω : CellFreeSampleSpace M L K τUp τDp τDd) :
    net.dlDataRx k n ω =
      ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k n ω * net.dataSym k n ω +
        net.dlEffectiveNoise k n ω := by
  rw [net.dlDataRx_eq_effChannelAt k n ω, dlEffectiveNoise_def, mul_assoc, add_assoc]

/-- Appendix A (`main.tex` line 837, first equality): the effective non-Gaussian downlink noise
`w̃_{d, k}[n]` has zero conditional expectation given the downlink MMSE estimate `d̂_{kk}`:
`𝔼[w̃_{d, k}[n] | d̂_{kk}] = 0` almost everywhere under `cellFreeMeasure`. -/
theorem condExp_dlEffectiveNoise_eq_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    (cellFreeMeasure M L K τUp τDp τDd)[net.dlEffectiveNoise k n |
      MeasurableSpace.comap (net.effChannelEst k) inferInstance]
      =ᵐ[cellFreeMeasure M L K τUp τDp τDd] 0 := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  let Z := net.effChannelEst k
  have hZ : Measurable Z := net.measurable_effChannelEst k
  let fInt : Fin K → CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun k' ω ↦
    net.dataSym k' n ω * (((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k' n ω)
  have hfInt_eq : (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
      ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω) =
      fun ω ↦ ∑ k' ∈ Finset.univ.erase k, fInt k' ω := by
    ext ω; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by simp only [fInt]; ring
  have hfInt_int : ∀ k' ∈ Finset.univ.erase k, Integrable (fInt k') P := fun k' _ ↦
    ((net.memLp_effChannelAt_mul_dataSym k k' hn).integrable one_le_two).congr
      (ae_of_all _ fun ω ↦ by simp only [fInt]; ring)
  have hfInt_ce : ∀ k' ∈ Finset.univ.erase k,
      P[fInt k' | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := fun k' _ ↦ by
    let S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd) :=
      Finset.univ.filter fun j ↦ j ≠ CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩
    have hmemS : ∀ j : CellFreeNoiseIdx M L K τUp τDp τDd,
        j ≠ CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩ → j ∈ S :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    have hind : IndepFun (net.dataSym k' n)
        (fun ω ↦ (((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k' n ω, Z ω)) P := by
      rw [net.dataSym_eq_stdMode k' hn]
      refine indepFun_stdMode_of_support _ S (fun h ↦ (Finset.mem_filter.mp h).2 rfl)
        (((net.measurable_effChannelAt k k' n).const_mul _).prodMk hZ) fun ω₁ ω₂ hω ↦ ?_
      have he := net.effChannelAt_eq_of_eq_on_nonData k k' hn
        (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h)
        (fun _ _ ↦ hmemS _ fun h ↦ by cases h)
        (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h) hω
      have hz := net.effChannelEst_eq_of_eq_on_nonData k
        (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h)
        (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h)
        (fun _ ↦ hmemS _ fun h ↦ by cases h) hω
      exact Prod.ext (congrArg (((Real.sqrt net.snrData : ℝ) : ℂ) * ·) he) hz
    have hq_zero : ∫ ω, net.dataSym k' n ω ∂P = 0 := by
      simp_rw [congrFun (net.dataSym_eq_stdMode k' hn)]; exact integral_stdMode _
    have hq_int : Integrable (net.dataSym k' n) P := by
      rw [net.dataSym_eq_stdMode k' hn]; exact integrable_stdMode _
    exact condExp_mul_eq_zero_of_indep_pair hZ (net.measurable_dataSym k' hn)
      ((net.measurable_effChannelAt k k' n).const_mul _) hq_int
      ((net.isPoly2Mode_effChannelAt k k' n).integrable.const_mul _) hq_zero hind
  have hsum_ce := condExp_finsetSum_eq_zero (MeasurableSpace.comap Z inferInstance) P
    (Finset.univ.erase k) hfInt_int hfInt_ce
  let SW : Finset (CellFreeNoiseIdx M L K τUp τDp τDd) :=
    Finset.univ.filter fun j ↦ j ≠ CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩
  have hmemSW : ∀ j : CellFreeNoiseIdx M L K τUp τDp τDd,
      j ≠ CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩ → j ∈ SW :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hW_indep : IndepFun (net.dlDataNoise k n) (fun ω ↦ ((1 : ℂ), Z ω)) P := by
    rw [net.dlDataNoise_eq_stdMode k hn]
    refine indepFun_stdMode_of_support _ SW (fun h ↦ (Finset.mem_filter.mp h).2 rfl)
      (measurable_const.prodMk hZ) fun ω₁ ω₂ hω ↦ Prod.ext rfl ?_
    exact net.effChannelEst_eq_of_eq_on_nonData k
      (fun _ _ _ ↦ hmemSW _ fun h ↦ by cases h)
      (fun _ _ _ ↦ hmemSW _ fun h ↦ by cases h)
      (fun _ ↦ hmemSW _ fun h ↦ by cases h) hω
  have hW_int : Integrable (net.dlDataNoise k n) P := by
    rw [net.dlDataNoise_eq_stdMode k hn]; exact integrable_stdMode _
  have hW_meas : Measurable (net.dlDataNoise k n) := by
    rw [net.dlDataNoise_eq_stdMode k hn]; exact measurable_stdMode _
  have hW_zero : ∫ ω, net.dlDataNoise k n ω ∂P = 0 := by
    simp_rw [congrFun (net.dlDataNoise_eq_stdMode k hn)]; exact integral_stdMode _
  have hW_ce : P[net.dlDataNoise k n | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
    simpa only [mul_one] using condExp_mul_eq_zero_of_indep_pair hZ hW_meas measurable_const
      hW_int (integrable_const 1) hW_zero hW_indep
  have hnoise_eq : net.dlEffectiveNoise k n =
      (fun ω ↦ ∑ k' ∈ Finset.univ.erase k, fInt k' ω) + net.dlDataNoise k n := by
    ext ω; simp only [dlEffectiveNoise_def, Pi.add_apply, ← congrFun hfInt_eq ω]
  rw [hnoise_eq]
  filter_upwards [condExp_add (integrable_finsetSum _ hfInt_int) hW_int
    (MeasurableSpace.comap Z inferInstance), hsum_ce, hW_ce] with ω hadd hs hw
  simp only [Pi.add_apply, Pi.zero_apply] at hadd hs hw ⊢
  rw [hadd, hs, hw, add_zero]

private abbrev estComap {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    MeasurableSpace (CellFreeSampleSpace M L K τUp τDp τDd) :=
  MeasurableSpace.comap (net.effChannelEst k) inferInstance

private lemma indepFun_dataSym_all {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    IndepFun (net.dataSym k n)
      (fun ω ↦ (net.effChannelAt k k n ω,
        ((Real.sqrt net.snrData : ℝ) : ℂ) *
          (∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω),
        net.dlDataNoise k n ω, net.effChannelEst k ω))
      (cellFreeMeasure M L K τUp τDp τDd) := by
  let S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd) :=
    Finset.univ.filter fun j ↦ j ≠ CellFreeNoiseIdx.dataSym k ⟨n, hn⟩
  have hmemS : ∀ j : CellFreeNoiseIdx M L K τUp τDp τDd,
      j ≠ CellFreeNoiseIdx.dataSym k ⟨n, hn⟩ → j ∈ S :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have hWint_meas : Measurable (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
      ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω) :=
    (Finset.measurable_sum _ fun k' _ ↦
      (net.measurable_effChannelAt k k' n).mul (net.measurable_dataSym k' hn)).const_mul _
  have hW0_meas : Measurable (net.dlDataNoise k n) := by
    rw [net.dlDataNoise_eq_stdMode k hn]; exact measurable_stdMode _
  rw [net.dataSym_eq_stdMode k hn]
  refine indepFun_stdMode_of_support _ S (fun h ↦ (Finset.mem_filter.mp h).2 rfl)
    ((net.measurable_effChannelAt k k n).prodMk
      (hWint_meas.prodMk (hW0_meas.prodMk (net.measurable_effChannelEst k)))) fun ω₁ ω₂ hω ↦ ?_
  have hG12 := net.effChannelAt_eq_of_eq_on_nonData k k hn
    (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h)
    (fun _ _ ↦ hmemS _ fun h ↦ by cases h)
    (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h) hω
  have hW12 : ((Real.sqrt net.snrData : ℝ) : ℂ) *
        (∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω₁ * net.dataSym k' n ω₁) =
      ((Real.sqrt net.snrData : ℝ) : ℂ) *
        (∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω₂ * net.dataSym k' n ω₂) := by
    congr 1
    refine Finset.sum_congr rfl fun k' hk' ↦ ?_
    have hk'_ne : k' ≠ k := (Finset.mem_erase.mp hk').1
    have he := net.effChannelAt_eq_of_eq_on_nonData k k' hn
      (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h)
      (fun _ _ ↦ hmemS _ fun h ↦ by cases h)
      (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h) hω
    have hq : net.dataSym k' n ω₁ = net.dataSym k' n ω₂ := by
      rw [congrFun (net.dataSym_eq_stdMode k' hn) ω₁, congrFun (net.dataSym_eq_stdMode k' hn) ω₂]
      exact hω _ (hmemS _ fun h ↦ hk'_ne (CellFreeNoiseIdx.dataSym.inj h).1)
    rw [he, hq]
  have hN12 : net.dlDataNoise k n ω₁ = net.dlDataNoise k n ω₂ := by
    rw [congrFun (net.dlDataNoise_eq_stdMode k hn) ω₁,
      congrFun (net.dlDataNoise_eq_stdMode k hn) ω₂]
    exact hω _ (hmemS _ fun h ↦ by cases h)
  have hZ12 := net.effChannelEst_eq_of_eq_on_nonData k
    (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h)
    (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h)
    (fun _ ↦ hmemS _ fun h ↦ by cases h) hω
  exact Prod.ext hG12 (Prod.ext hW12 (Prod.ext hN12 hZ12))

private lemma indepFun_dataSym_joint {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    IndepFun (net.dataSym k n)
      (fun ω ↦ (net.effChannelAt k k n ω,
        ((Real.sqrt net.snrData : ℝ) : ℂ) *
          ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω,
        net.effChannelEst k ω)) (cellFreeMeasure M L K τUp τDp τDd) :=
  (net.indepFun_dataSym_all k hn).comp measurable_id
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd))

/-- Appendix A (`main.tex` line 837, second equality, Eq. `(31)`):
`𝔼[q_k^*[n] w̃_{d, k}[n] | d̂_{kk}] = 0` almost everywhere under `cellFreeMeasure`. -/
theorem condExp_conj_dataSym_mul_dlEffectiveNoise_eq_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    (cellFreeMeasure M L K τUp τDp τDd)[
      fun ω ↦ starRingEnd ℂ (net.dataSym k n ω) * net.dlEffectiveNoise k n ω |
      MeasurableSpace.comap (net.effChannelEst k) inferInstance]
      =ᵐ[cellFreeMeasure M L K τUp τDp τDd] 0 := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  have hW_meas : Measurable (net.dlEffectiveNoise k n) := by
    refine Measurable.add ((Finset.measurable_sum _ fun k' _ ↦
      (net.measurable_effChannelAt k k' n).mul (net.measurable_dataSym k' hn)).const_mul _) ?_
    rw [net.dlDataNoise_eq_stdMode k hn]; exact measurable_stdMode _
  have hW_int : Integrable (net.dlEffectiveNoise k n) P := by
    refine Integrable.add ((net.memLp_muiInterference k hn).integrable one_le_two) ?_
    rw [net.dlDataNoise_eq_stdMode k hn]; exact integrable_stdMode _
  have hU_int : Integrable (fun ω ↦ starRingEnd ℂ (net.dataSym k n ω)) P := by
    simp_rw [congrFun (net.dataSym_eq_stdMode k hn)]; exact integrable_conj' (integrable_stdMode _)
  have hU_zero : ∫ ω, starRingEnd ℂ (net.dataSym k n ω) ∂P = 0 := by
    rw [integral_conj]; simp_rw [congrFun (net.dataSym_eq_stdMode k hn)]
    rw [integral_stdMode, map_zero]
  have hind : IndepFun (fun ω ↦ starRingEnd ℂ (net.dataSym k n ω))
      (fun ω ↦ (net.dlEffectiveNoise k n ω, net.effChannelEst k ω)) P :=
    (net.indepFun_dataSym_all k hn).comp Complex.continuous_conj.measurable
      ((measurable_snd.fst.add measurable_snd.snd.fst).prodMk measurable_snd.snd.snd)
  exact condExp_mul_eq_zero_of_indep_pair (net.measurable_effChannelEst k)
    (Complex.continuous_conj.measurable.comp (net.measurable_dataSym k hn)) hW_meas
    hU_int hW_int hU_zero hind

/-- Appendix A (`main.tex` line 837, third equality, Eq. `(31)`):
`𝔼[d_{kk}^*[n] q_k^*[n] w̃_{d, k}[n] | d̂_{kk}] = 0` almost everywhere under `cellFreeMeasure`. -/
theorem condExp_conj_effChannelAt_mul_conj_dataSym_mul_dlEffectiveNoise_eq_zero
    {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    (cellFreeMeasure M L K τUp τDp τDd)[
      fun ω ↦ starRingEnd ℂ (net.effChannelAt k k n ω) *
        starRingEnd ℂ (net.dataSym k n ω) * net.dlEffectiveNoise k n ω |
      MeasurableSpace.comap (net.effChannelEst k) inferInstance]
      =ᵐ[cellFreeMeasure M L K τUp τDp τDd] 0 := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  let V : CellFreeSampleSpace M L K τUp τDp τDd → ℂ :=
    fun ω ↦ starRingEnd ℂ (net.effChannelAt k k n ω) * net.dlEffectiveNoise k n ω
  have hW_meas : Measurable (net.dlEffectiveNoise k n) := by
    refine Measurable.add ((Finset.measurable_sum _ fun k' _ ↦
      (net.measurable_effChannelAt k k' n).mul (net.measurable_dataSym k' hn)).const_mul _) ?_
    rw [net.dlDataNoise_eq_stdMode k hn]; exact measurable_stdMode _
  have hV_meas : Measurable V :=
    (Complex.continuous_conj.measurable.comp (net.measurable_effChannelAt k k n)).mul hW_meas
  have hW_mem2 : MemLp (net.dlEffectiveNoise k n) 2 P := by
    refine (net.memLp_muiInterference k hn).add ?_
    rw [net.dlDataNoise_eq_stdMode k hn]
    exact (memLp_two_iff_integrable_sq_norm (measurable_stdMode _).aestronglyMeasurable).2
      (integrable_normSq_stdMode _)
  have hV_int : Integrable V P :=
    (memLp_conj' (isPoly2Mode_memLp_two (net.isPoly2Mode_effChannelAt k k n))).integrable_mul
      hW_mem2
  have hU_int : Integrable (fun ω ↦ starRingEnd ℂ (net.dataSym k n ω)) P := by
    simp_rw [congrFun (net.dataSym_eq_stdMode k hn)]; exact integrable_conj' (integrable_stdMode _)
  have hU_zero : ∫ ω, starRingEnd ℂ (net.dataSym k n ω) ∂P = 0 := by
    rw [integral_conj]; simp_rw [congrFun (net.dataSym_eq_stdMode k hn)]
    rw [integral_stdMode, map_zero]
  have hind : IndepFun (fun ω ↦ starRingEnd ℂ (net.dataSym k n ω))
      (fun ω ↦ (V ω, net.effChannelEst k ω)) P :=
    (net.indepFun_dataSym_all k hn).comp Complex.continuous_conj.measurable
      (((Complex.continuous_conj.measurable.comp measurable_fst).mul
        (measurable_snd.fst.add measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd)
  have hrew : (fun ω ↦ starRingEnd ℂ (net.effChannelAt k k n ω) *
      starRingEnd ℂ (net.dataSym k n ω) * net.dlEffectiveNoise k n ω) =
      fun ω ↦ starRingEnd ℂ (net.dataSym k n ω) * V ω := by ext ω; simp only [V]; ring
  rw [hrew]
  exact condExp_mul_eq_zero_of_indep_pair (net.measurable_effChannelEst k)
    (Complex.continuous_conj.measurable.comp (net.measurable_dataSym k hn)) hV_meas
    hU_int hV_int hU_zero hind

private lemma indepFun_dlDataNoise_joint {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    IndepFun (net.dlDataNoise k n)
      (fun ω ↦ (net.dataSym k n ω, net.effChannelAt k k n ω,
        ((Real.sqrt net.snrData : ℝ) : ℂ) *
          ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω,
        net.effChannelEst k ω)) (cellFreeMeasure M L K τUp τDp τDd) := by
  let SW0 : Finset (CellFreeNoiseIdx M L K τUp τDp τDd) :=
    Finset.univ.filter fun idx ↦ idx ≠ CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩
  have hmemSW0 : ∀ z : CellFreeNoiseIdx M L K τUp τDp τDd,
      z ≠ CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩ → z ∈ SW0 :=
    fun z h1 ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
  have hWint_meas : Measurable (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
      ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω) :=
    (Finset.measurable_sum _ fun k' _ ↦
      (net.measurable_effChannelAt k k' n).mul (net.measurable_dataSym k' hn)).const_mul _
  rw [net.dlDataNoise_eq_stdMode k hn]
  refine indepFun_stdMode_of_support _ SW0 (fun h ↦ (Finset.mem_filter.mp h).2 rfl)
    ((net.measurable_dataSym k hn).prodMk ((net.measurable_effChannelAt k k n).prodMk
      (hWint_meas.prodMk (net.measurable_effChannelEst k)))) fun ω₁ ω₂ hω ↦ ?_
  have hQ12 : net.dataSym k n ω₁ = net.dataSym k n ω₂ := by
    rw [congrFun (net.dataSym_eq_stdMode k hn) ω₁, congrFun (net.dataSym_eq_stdMode k hn) ω₂]
    exact hω _ (hmemSW0 _ fun h ↦ by cases h)
  have hG12 := net.effChannelAt_eq_of_eq_on_nonData k k hn
    (fun _ _ _ ↦ hmemSW0 _ fun h ↦ by cases h) (fun _ _ ↦ hmemSW0 _ fun h ↦ by cases h)
    (fun _ _ _ ↦ hmemSW0 _ fun h ↦ by cases h) hω
  have hW12 : ((Real.sqrt net.snrData : ℝ) : ℂ) *
        (∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω₁ * net.dataSym k' n ω₁) =
      ((Real.sqrt net.snrData : ℝ) : ℂ) *
        (∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω₂ * net.dataSym k' n ω₂) := by
    congr 1; refine Finset.sum_congr rfl fun k' _ ↦ ?_
    have he := net.effChannelAt_eq_of_eq_on_nonData k k' hn
      (fun _ _ _ ↦ hmemSW0 _ fun h ↦ by cases h) (fun _ _ ↦ hmemSW0 _ fun h ↦ by cases h)
      (fun _ _ _ ↦ hmemSW0 _ fun h ↦ by cases h) hω
    have hq : net.dataSym k' n ω₁ = net.dataSym k' n ω₂ := by
      rw [congrFun (net.dataSym_eq_stdMode k' hn) ω₁, congrFun (net.dataSym_eq_stdMode k' hn) ω₂]
      exact hω _ (hmemSW0 _ fun h ↦ by cases h)
    rw [he, hq]
  have hZ12 := net.effChannelEst_eq_of_eq_on_nonData k
    (fun _ _ _ ↦ hmemSW0 _ fun h ↦ by cases h) (fun _ _ _ ↦ hmemSW0 _ fun h ↦ by cases h)
    (fun _ ↦ hmemSW0 _ fun h ↦ by cases h) hω
  exact Prod.ext hQ12 (Prod.ext hG12 (Prod.ext hW12 hZ12))

private lemma condExp_effChannelAt_dataSym_orth {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) {k₁ k₂ : Fin K} (h12 : k₁ ≠ k₂) :
    (cellFreeMeasure M L K τUp τDp τDd)[fun ω ↦
      (((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k₁ n ω * net.dataSym k₁ n ω) *
        starRingEnd ℂ (((Real.sqrt net.snrData : ℝ) : ℂ) *
          net.effChannelAt k k₂ n ω * net.dataSym k₂ n ω) |
      net.estComap k] =ᵐ[cellFreeMeasure M L K τUp τDp τDd] 0 := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  let S₁ : Finset (CellFreeNoiseIdx M L K τUp τDp τDd) :=
    Finset.univ.filter fun j ↦ j ≠ CellFreeNoiseIdx.dataSym k₁ ⟨n, hn⟩
  have hmem₁ : ∀ j : CellFreeNoiseIdx M L K τUp τDp τDd,
      j ≠ CellFreeNoiseIdx.dataSym k₁ ⟨n, hn⟩ → j ∈ S₁ :=
    fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  let rest : CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun ω ↦
    ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k₁ n ω *
      starRingEnd ℂ (((Real.sqrt net.snrData : ℝ) : ℂ) *
        net.effChannelAt k k₂ n ω * net.dataSym k₂ n ω)
  have hrest_meas : Measurable rest :=
    ((net.measurable_effChannelAt k k₁ n).const_mul _).mul
      (Complex.continuous_conj.measurable.comp
        (((net.measurable_effChannelAt k k₂ n).const_mul _).mul (net.measurable_dataSym k₂ hn)))
  have hrest_int : Integrable rest P :=
    ((isPoly2Mode_memLp_two (net.isPoly2Mode_effChannelAt k k₁ n)).const_mul _).integrable_mul
      (memLp_conj' (net.memLp_effChannelAt_mul_dataSym k k₂ hn))
  have hind₁ : IndepFun
      (stdMode (CellFreeNoiseIdx.dataSym (M := M) (L := L) (K := K) (τUp := τUp)
        (τDp := τDp) (τDd := τDd) k₁ ⟨n, hn⟩))
      (fun ω ↦ (rest ω, net.effChannelEst k ω)) P := by
    refine indepFun_stdMode_of_support _ S₁ (fun h ↦ (Finset.mem_filter.mp h).2 rfl)
      (hrest_meas.prodMk (net.measurable_effChannelEst k)) fun ω₁ ω₂ hω ↦ ?_
    have he1 := net.effChannelAt_eq_of_eq_on_nonData k k₁ hn
      (fun _ _ _ ↦ hmem₁ _ fun h ↦ by cases h) (fun _ _ ↦ hmem₁ _ fun h ↦ by cases h)
      (fun _ _ _ ↦ hmem₁ _ fun h ↦ by cases h) hω
    have he2 := net.effChannelAt_eq_of_eq_on_nonData k k₂ hn
      (fun _ _ _ ↦ hmem₁ _ fun h ↦ by cases h) (fun _ _ ↦ hmem₁ _ fun h ↦ by cases h)
      (fun _ _ _ ↦ hmem₁ _ fun h ↦ by cases h) hω
    have hq2 : net.dataSym k₂ n ω₁ = net.dataSym k₂ n ω₂ := by
      rw [congrFun (net.dataSym_eq_stdMode k₂ hn) ω₁, congrFun (net.dataSym_eq_stdMode k₂ hn) ω₂]
      exact hω _ (hmem₁ (CellFreeNoiseIdx.dataSym k₂ ⟨n, hn⟩)
        fun h ↦ h12.symm (CellFreeNoiseIdx.dataSym.inj h).1)
    have hz := net.effChannelEst_eq_of_eq_on_nonData k
      (fun _ _ _ ↦ hmem₁ _ fun h ↦ by cases h) (fun _ _ _ ↦ hmem₁ _ fun h ↦ by cases h)
      (fun _ ↦ hmem₁ _ fun h ↦ by cases h) hω
    exact Prod.ext (by simp only [rest, he1, he2, hq2]) hz
  have hfn : (fun ω ↦ (((Real.sqrt net.snrData : ℝ) : ℂ) *
      net.effChannelAt k k₁ n ω * net.dataSym k₁ n ω) *
      starRingEnd ℂ (((Real.sqrt net.snrData : ℝ) : ℂ) *
        net.effChannelAt k k₂ n ω * net.dataSym k₂ n ω)) =
      fun ω ↦ stdMode (CellFreeNoiseIdx.dataSym k₁ ⟨n, hn⟩) ω * rest ω := by
    ext ω; simp only [rest, congrFun (net.dataSym_eq_stdMode k₁ hn) ω]; ring
  rw [hfn]
  exact condExp_mul_eq_zero_of_indep_pair (net.measurable_effChannelEst k)
    (measurable_stdMode _) hrest_meas (integrable_stdMode _) hrest_int (integral_stdMode _) hind₁

/-- Conditional second moment of the received downlink signal `r_{d, k}[n]` given `d̂_{kk}`
(Appendix A, Eq. `(32)` / ):
`𝔼[‖r_{d, k}[n]‖² | d̂_{kk}] = E_d ∑_{k'} 𝔼[‖d_{kk'}[n]‖² | d̂_{kk}] + 1` almost everywhere. -/
theorem condExp_norm_sq_dlDataRx {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    (cellFreeMeasure M L K τUp τDp τDd)[fun ω ↦ ‖net.dlDataRx k n ω‖ ^ 2 |
      MeasurableSpace.comap (net.effChannelEst k) inferInstance]
      =ᵐ[cellFreeMeasure M L K τUp τDp τDd]
      fun ω ↦ net.snrData *
        (∑ k' : Fin K, (cellFreeMeasure M L K τUp τDp τDd)[
          fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 |
          MeasurableSpace.comap (net.effChannelEst k) inferInstance] ω) + 1 := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  let Z := net.effChannelEst k
  have hZ : Measurable Z := net.measurable_effChannelEst k
  let sig : CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun ω ↦
    ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k n ω * net.dataSym k n ω
  have hsig_mem : MemLp sig 2 P := net.memLp_effChannelAt_mul_dataSym k k hn
  have hW0_mem : MemLp (net.dlDataNoise k n) 2 P := by
    rw [net.dlDataNoise_eq_stdMode k hn]
    exact (memLp_two_iff_integrable_sq_norm (measurable_stdMode _).aestronglyMeasurable).2
      (integrable_normSq_stdMode _)
  have hW_mem : MemLp (net.dlEffectiveNoise k n) 2 P :=
    (net.memLp_muiInterference k hn).add hW0_mem
  have hsig_W_orth :
      P[fun ω ↦ sig ω * starRingEnd ℂ (net.dlEffectiveNoise k n ω) | net.estComap k] =ᵐ[P] 0 := by
    let innerFn : CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun ω ↦
      starRingEnd ℂ (net.effChannelAt k k n ω) *
        starRingEnd ℂ (net.dataSym k n ω) * net.dlEffectiveNoise k n ω
    have hconj_fn : (fun ω ↦ sig ω * starRingEnd ℂ (net.dlEffectiveNoise k n ω)) =
        ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ fun ω ↦
          ((Real.sqrt net.snrData : ℝ) : ℂ) * innerFn ω := by
      ext ω
      change sig ω * starRingEnd ℂ (net.dlEffectiveNoise k n ω) =
        starRingEnd ℂ (((Real.sqrt net.snrData : ℝ) : ℂ) * innerFn ω)
      simp only [sig, innerFn, map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
    have hinner_int : Integrable innerFn P := by
      have h1 : innerFn = fun ω ↦ starRingEnd ℂ (net.effChannelAt k k n ω * net.dataSym k n ω) *
          net.dlEffectiveNoise k n ω := by ext ω; simp only [innerFn, map_mul]
      rw [h1]
      have hprod2 : MemLp (fun ω ↦ net.effChannelAt k k n ω * net.dataSym k n ω) 2 P := by
        have hsm := hsig_mem.const_mul (((Real.sqrt net.snrData : ℝ) : ℂ)⁻¹)
        have hne : (((Real.sqrt net.snrData : ℝ) : ℂ)) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr net.snrData_pos).ne'
        exact hsm.ae_eq (ae_of_all _ fun ω ↦ by simp only [sig]; field_simp [hne])
      exact (memLp_conj' hprod2).integrable_mul hW_mem
    have hscaled_fn : (fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) * innerFn ω) =
        (((Real.sqrt net.snrData : ℝ) : ℂ)) • innerFn := by ext ω; simp [smul_eq_mul]
    have hscaled_ce :
        P[fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) * innerFn ω | net.estComap k] =ᵐ[P] 0 := by
      rw [hscaled_fn]
      filter_upwards [condExp_smul (((Real.sqrt net.snrData : ℝ) : ℂ)) innerFn (net.estComap k),
        net.condExp_conj_effChannelAt_mul_conj_dataSym_mul_dlEffectiveNoise_eq_zero k hn]
        with ω h1 h2
      simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2, mul_zero]
    have hconj_comm := (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_condExp_comm (μ := P)
      (m := net.estComap k) (hinner_int.const_mul (((Real.sqrt net.snrData : ℝ) : ℂ)))
    rw [hconj_fn]
    filter_upwards [hconj_comm.symm, hscaled_ce] with ω h1 h2
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2 ⊢; rw [h1, h2, map_zero]
  have hrx_eq : (fun ω ↦ ‖net.dlDataRx k n ω‖ ^ 2) =
      fun ω ↦ ‖sig ω + net.dlEffectiveNoise k n ω‖ ^ 2 := by
    ext ω; rw [net.dlDataRx_eq_signal_add_dlEffectiveNoise k n ω]
  have hstep1 : P[fun ω ↦ ‖net.dlDataRx k n ω‖ ^ 2 | net.estComap k] =ᵐ[P]
      P[fun ω ↦ ‖sig ω‖ ^ 2 | net.estComap k] +
        P[fun ω ↦ ‖net.dlEffectiveNoise k n ω‖ ^ 2 | net.estComap k] := by
    rw [hrx_eq]; exact condExp_normSq_add_of_cond_orth (net.estComap k) hsig_mem hW_mem hsig_W_orth
  let mui : CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun ω ↦
    ((Real.sqrt net.snrData : ℝ) : ℂ) *
      ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω
  have hmui_mem : MemLp mui 2 P := net.memLp_muiInterference k hn
  have hmui_meas : Measurable mui :=
    (Finset.measurable_sum _ fun k' _ ↦
      (net.measurable_effChannelAt k k' n).mul (net.measurable_dataSym k' hn)).const_mul _
  have hW0_mui_indep : IndepFun (net.dlDataNoise k n) (fun ω ↦ (mui ω, Z ω)) P :=
    (net.indepFun_dlDataNoise_joint k hn).comp measurable_id
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd)
  have hmui_W0_orth :
      P[fun ω ↦ mui ω * starRingEnd ℂ (net.dlDataNoise k n ω) | net.estComap k] =ᵐ[P] 0 := by
    have hfn : (fun ω ↦ mui ω * starRingEnd ℂ (net.dlDataNoise k n ω)) =
        fun ω ↦ starRingEnd ℂ (net.dlDataNoise k n ω) * mui ω := by ext ω; ring
    rw [hfn]
    have hW0_meas : Measurable (net.dlDataNoise k n) := by
      rw [net.dlDataNoise_eq_stdMode k hn]; exact measurable_stdMode _
    have hzero : ∫ ω, starRingEnd ℂ (net.dlDataNoise k n ω) ∂P = 0 := by
      simp_rw [congrFun (net.dlDataNoise_eq_stdMode k hn)]
      rw [integral_conj, integral_stdMode, map_zero]
    exact condExp_mul_eq_zero_of_indep_pair hZ
      (Complex.continuous_conj.measurable.comp hW0_meas) hmui_meas
      (integrable_conj' (hW0_mem.integrable one_le_two)) (hmui_mem.integrable one_le_two) hzero
      (hW0_mui_indep.comp Complex.continuous_conj.measurable measurable_id)
  have hstep2 : P[fun ω ↦ ‖net.dlEffectiveNoise k n ω‖ ^ 2 | net.estComap k] =ᵐ[P]
      P[fun ω ↦ ‖mui ω‖ ^ 2 | net.estComap k] +
        P[fun ω ↦ ‖net.dlDataNoise k n ω‖ ^ 2 | net.estComap k] :=
    condExp_normSq_add_of_cond_orth (net.estComap k) hmui_mem hW0_mem hmui_W0_orth
  have hW0_ce_one : P[fun ω ↦ ‖net.dlDataNoise k n ω‖ ^ 2 | net.estComap k] =ᵐ[P] fun _ ↦ 1 := by
    have hfn : (fun ω ↦ ‖net.dlDataNoise k n ω‖ ^ 2) =
        fun ω ↦ ‖stdMode (CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩) ω‖ ^ 2 * (1 : ℝ) := by
      ext ω; rw [congrFun (net.dlDataNoise_eq_stdMode k hn) ω, mul_one]
    have hind1 : IndepFun (fun ω ↦ ‖stdMode (CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩) ω‖ ^ 2)
        (fun ω ↦ ((1 : ℝ), Z ω)) P := by
      have h0 : IndepFun (stdMode (CellFreeNoiseIdx.dataNoise k ⟨n, hn⟩))
          (fun ω ↦ (mui ω, Z ω)) P := by
        simpa only [← net.dlDataNoise_eq_stdMode k hn] using hW0_mui_indep
      exact h0.comp (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2)
        ((measurable_const : Measurable fun _ : ℂ × ℂ ↦ (1 : ℝ)).prodMk measurable_snd)
    rw [hfn]
    refine (condExp_real_mul_eq_condExp_of_indep_one hZ ((measurable_stdMode _).norm.pow_const 2)
      measurable_const (integrable_normSq_stdMode _) (integrable_const 1)
      (integral_normSq_stdMode _) hind1).trans
      (Filter.EventuallyEq.of_eq (condExp_const hZ.comap_le (1 : ℝ)))
  let term : Fin K → CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun k' ω ↦
    ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k' n ω * net.dataSym k' n ω
  have hterm_ce : ∀ k' : Fin K,
      P[fun ω ↦ ‖term k' ω‖ ^ 2 | net.estComap k] =ᵐ[P]
        (net.snrData : ℝ) • P[fun ω ↦ ‖net.effChannelAt k k' n ω‖ ^ 2 | net.estComap k] :=
    fun k' ↦ by
      let S' : Finset (CellFreeNoiseIdx M L K τUp τDp τDd) :=
        Finset.univ.filter fun j ↦ j ≠ CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩
      have hmemS' : ∀ j : CellFreeNoiseIdx M L K τUp τDp τDd,
          j ≠ CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩ → j ∈ S' :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hind_q : IndepFun
          (fun ω ↦ ‖stdMode (CellFreeNoiseIdx.dataSym (M := M) (L := L) (K := K) (τUp := τUp)
            (τDp := τDp) (τDd := τDd) k' ⟨n, hn⟩) ω‖ ^ 2)
          (fun ω ↦ (net.snrData * ‖net.effChannelAt k k' n ω‖ ^ 2, Z ω)) P := by
        have h0 : IndepFun
            (stdMode (CellFreeNoiseIdx.dataSym (M := M) (L := L) (K := K) (τUp := τUp)
              (τDp := τDp) (τDd := τDd) k' ⟨n, hn⟩))
            (fun ω ↦ (net.snrData * ‖net.effChannelAt k k' n ω‖ ^ 2, Z ω)) P := by
          refine indepFun_stdMode_of_support _ S' (fun h ↦ (Finset.mem_filter.mp h).2 rfl)
            ((measurable_const.mul
              ((net.measurable_effChannelAt k k' n).norm.pow_const 2)).prodMk hZ)
            fun ω₁ ω₂ hω ↦ ?_
          have he := net.effChannelAt_eq_of_eq_on_nonData k k' hn
            (fun _ _ _ ↦ hmemS' _ fun h ↦ by cases h) (fun _ _ ↦ hmemS' _ fun h ↦ by cases h)
            (fun _ _ _ ↦ hmemS' _ fun h ↦ by cases h) hω
          have hz := net.effChannelEst_eq_of_eq_on_nonData k
            (fun _ _ _ ↦ hmemS' _ fun h ↦ by cases h) (fun _ _ _ ↦ hmemS' _ fun h ↦ by cases h)
            (fun _ ↦ hmemS' _ fun h ↦ by cases h) hω
          exact Prod.ext (by rw [he]) hz
        exact h0.comp (by fun_prop : Measurable fun z : ℂ ↦ ‖z‖ ^ 2) measurable_id
      have hfn : (fun ω ↦ ‖term k' ω‖ ^ 2) =
          fun ω ↦ ‖stdMode (CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩) ω‖ ^ 2 *
            ((net.snrData : ℝ) • (fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2) ω) := by
        ext ω
        simp only [term, congrFun (net.dataSym_eq_stdMode k' hn) ω, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt net.snrData_pos.le,
          smul_eq_mul]; ring
      rw [hfn]
      exact (condExp_real_mul_eq_condExp_of_indep_one hZ
        ((measurable_stdMode _).norm.pow_const 2)
        (measurable_const.mul ((net.measurable_effChannelAt k k' n).norm.pow_const 2))
        (integrable_normSq_stdMode _)
        ((isPoly2Mode_memLp_two
          (net.isPoly2Mode_effChannelAt k k' n)).norm.integrable_sq.const_mul _)
        (integral_normSq_stdMode _) hind_q).trans
        (condExp_smul (net.snrData : ℝ) (fun ω ↦ ‖net.effChannelAt k k' n ω‖ ^ 2) (net.estComap k))
  have hmui_ce : P[fun ω ↦ ‖mui ω‖ ^ 2 | net.estComap k] =ᵐ[P]
      ∑ k' ∈ Finset.univ.erase k, P[fun ω ↦ ‖term k' ω‖ ^ 2 | net.estComap k] := by
    simp_rw [show ∀ ω, mui ω = ∑ k' ∈ Finset.univ.erase k, term k' ω from
      congrFun (net.muiInterference_eq_sum k n)]
    exact condExp_normSq_finsetSum_of_cond_orth (net.estComap k) (Finset.univ.erase k)
      (fun k' _ ↦ net.memLp_effChannelAt_mul_dataSym k k' hn)
      (fun _ _ _ _ h12 ↦ net.condExp_effChannelAt_dataSym_orth k hn h12)
  have hsum_terms : (∑ k' ∈ Finset.univ.erase k, P[fun ω ↦ ‖term k' ω‖ ^ 2 | net.estComap k]) =ᵐ[P]
      fun ω ↦ ∑ k' ∈ Finset.univ.erase k,
        net.snrData * P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k] ω := by
    have hall : ∀ᵐ ω ∂P, ∀ k' : Fin K,
        P[fun ω' ↦ ‖term k' ω'‖ ^ 2 | net.estComap k] ω =
          net.snrData * P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k] ω :=
      ae_all_iff.mpr fun k' ↦ (hterm_ce k').mono fun _ h ↦
        by simpa [Pi.smul_apply, smul_eq_mul] using h
    filter_upwards [hall] with ω hω
    simp only [Finset.sum_apply]; exact Finset.sum_congr rfl fun k' _ ↦ hω k'
  filter_upwards [hstep1, hstep2, hW0_ce_one, hterm_ce k, hmui_ce, hsum_terms]
    with ω hs1 hs2 hw0 htk hmui_eq hsum_eq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs1 hs2 htk ⊢
  have hsig_term : sig = term k := rfl
  rw [hs1, hs2, hw0, hmui_eq, hsum_eq]; rw [hsig_term] at *; rw [htk]
  have hmerge : net.snrData * P[fun ω' ↦ ‖net.effChannelAt k k n ω'‖ ^ 2 | net.estComap k] ω +
      (∑ k' ∈ Finset.univ.erase k,
        net.snrData * P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k] ω) =
      net.snrData * ∑ k' : Fin K,
        P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k] ω := by
    rw [← Finset.mul_sum, ← mul_add, Finset.add_sum_erase Finset.univ
      (fun k' ↦ P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k] ω)
      (Finset.mem_univ k)]
  linarith [hmerge]

/-- **Appendix A Side-Information Capacity Lower Bound (Eq. `(32)` /  of
`arXiv:2209.02777v1`)**:
When UE `k` has access to its downlink MMSE effective channel estimate `d̂_{kk}` alongside the
received downlink signal `r_{d, k}[n]`, the achievable downlink spectral efficiency per channel use
satisfies the unconditional Shannon mutual-information lower bound
`𝔼[log₂(1 + E_d |𝔼[d_{kk}[n] | d̂_{kk}]|^2 /`
`(E_d ∑_{k'=1}^K 𝔼[|d_{kk'}[n]|^2 | d̂_{kk}] - E_d |𝔼[d_{kk}[n] | d̂_{kk}]|^2 + 1))] ≤`
`I(q_k[n]; (r_{d, k}[n], d̂_{kk})) / ln 2`. -/
theorem sideInfo_rate_le_mutualInfo_dlDataRx {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    ∫ ω, Real.logb 2 (1 +
        net.snrData *
          ‖(cellFreeMeasure M L K τUp τDp τDd)[net.effChannelAt k k n |
            MeasurableSpace.comap (net.effChannelEst k) inferInstance] ω‖ ^ 2 /
        (net.snrData *
          (∑ k' : Fin K, (cellFreeMeasure M L K τUp τDp τDd)[
            fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 |
            MeasurableSpace.comap (net.effChannelEst k) inferInstance] ω) -
          net.snrData *
            ‖(cellFreeMeasure M L K τUp τDp τDd)[net.effChannelAt k k n |
              MeasurableSpace.comap (net.effChannelEst k) inferInstance] ω‖ ^ 2 + 1))
      ∂(cellFreeMeasure M L K τUp τDp τDd) ≤
      (InformationTheory.mutualInfoRV (net.dataSym k n)
        (fun ω ↦ (net.dlDataRx k n ω, net.effChannelEst k ω))
        (cellFreeMeasure M L K τUp τDp τDd)).toReal / Real.log 2 := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  have hQ_law : HasLaw (net.dataSym k n) stdComplexNormal P := by
    rw [net.dataSym_eq_stdMode k hn]; exact hasLaw_stdMode _
  have hW0_law : HasLaw (net.dlDataNoise k n) stdComplexNormal P := by
    rw [net.dlDataNoise_eq_stdMode k hn]; exact hasLaw_stdMode _
  have hY : net.dlDataRx k n = fun ω ↦
      ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k n ω * net.dataSym k n ω +
        (((Real.sqrt net.snrData : ℝ) : ℂ) *
          ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω) +
        net.dlDataNoise k n ω := by
    ext ω; simp only [net.dlDataRx_eq_effChannelAt k n ω, mul_assoc]
  have hsum_sm : StronglyMeasurable[net.estComap k]
      (fun ω ↦ ∑ k' : Fin K, P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k] ω) := by
    have h0 := Finset.stronglyMeasurable_sum Finset.univ fun k' (_ : k' ∈ Finset.univ) ↦
      stronglyMeasurable_condExp (μ := P) (m := net.estComap k)
        (f := fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2)
    have hfn : (∑ k' : Fin K, P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k]) =
        fun ω ↦ ∑ k' : Fin K, P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k] ω := by
      ext ω; exact Finset.sum_apply ω _ _
    rwa [hfn] at h0
  have hV_sm : StronglyMeasurable[net.estComap k]
      (fun ω ↦ net.snrData *
        (∑ k' : Fin K, P[fun ω' ↦ ‖net.effChannelAt k k' n ω'‖ ^ 2 | net.estComap k] ω) + 1) :=
    (hsum_sm.const_mul net.snrData).add (stronglyMeasurable_const (b := (1 : ℝ)))
  have hbound := mutualInfoRV_additive_noise_sideInfo_condExp_lower_bound net.snrData_pos.le
    (net.measurable_effChannelEst k) hQ_law hW0_law (net.indepFun_dataSym_joint k hn)
    (net.indepFun_dlDataNoise_joint k hn)
    (isPoly2Mode_memLp_two (net.isPoly2Mode_effChannelAt k k n))
    (net.memLp_muiInterference k hn) hY hV_sm (net.condExp_norm_sq_dlDataRx k hn)
  refine le_trans (le_of_eq ?_) hbound
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [P, estComap]; ring_nf

/-! ### 4. Unconditional Shannon Mutual-Information Lower Bound for Statistical CSI -/

private lemma indepFun_conj_dataSym_effChannelAt_prod {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k k' : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    IndepFun (fun ω ↦ starRingEnd ℂ (stdMode (CellFreeNoiseIdx.dataSym (M := M) (L := L)
      (K := K) (τUp := τUp) (τDp := τDp) (τDd := τDd) k' ⟨n, hn⟩) ω))
      (fun ω ↦ net.effChannelAt k k n ω * starRingEnd ℂ (((Real.sqrt net.snrData : ℝ) : ℂ) *
        net.effChannelAt k k' n ω)) (cellFreeMeasure M L K τUp τDp τDd) := by
  let S := (Finset.univ : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)).filter
    (fun x ↦ x ≠ CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩)
  have hmemS : ∀ z : CellFreeNoiseIdx M L K τUp τDp τDd,
      z ≠ CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩ → z ∈ S :=
    fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  have h0 : IndepFun
      (stdMode (CellFreeNoiseIdx.dataSym (M := M) (L := L) (K := K)
        (τUp := τUp) (τDp := τDp) (τDd := τDd) k' ⟨n, hn⟩))
      (fun ω ↦ net.effChannelAt k k n ω * starRingEnd ℂ (((Real.sqrt net.snrData : ℝ) : ℂ) *
        net.effChannelAt k k' n ω)) (cellFreeMeasure M L K τUp τDp τDd) := by
    refine indepFun_stdMode_of_support _ S (fun h ↦ (Finset.mem_filter.mp h).2 rfl)
      ((net.measurable_effChannelAt k k n).mul (Complex.continuous_conj.measurable.comp
        ((net.measurable_effChannelAt k k' n).const_mul _))) fun ω₁ ω₂ hω ↦ ?_
    have hG12 := net.effChannelAt_eq_of_eq_on_nonData k k hn
      (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h) (fun _ _ ↦ hmemS _ fun h ↦ by cases h)
      (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h) hω
    have he12 := net.effChannelAt_eq_of_eq_on_nonData k k' hn
      (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h) (fun _ _ ↦ hmemS _ fun h ↦ by cases h)
      (fun _ _ _ ↦ hmemS _ fun h ↦ by cases h) hω
    rw [hG12, he12]
  exact h0.comp Complex.continuous_conj.measurable measurable_id

/-- **Equation `(23)` SINR identity for statistical CSI**:
The channel-hardening effective SINR
`E_d |𝔼[d_{kk}[n]]|^2 / (E_d Var(d_{kk}[n]) + 𝔼[|W_{int}|^2] + 1)`
equals `net.cfSinrCSI k n`. -/
theorem cfSinrCSI_eq_moments {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    let G := net.effChannelAt k k n
    let Wint : CellFreeSampleSpace M L K τUp τDp τDd → ℂ :=
      fun ω ↦ ((Real.sqrt net.snrData : ℝ) : ℂ) *
        ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω
    net.snrData * ‖∫ ω, G ω ∂(cellFreeMeasure M L K τUp τDp τDd)‖ ^ 2 /
      (net.snrData * ∫ ω, ‖G ω - ∫ ω', G ω' ∂(cellFreeMeasure M L K τUp τDp τDd)‖ ^ 2
          ∂(cellFreeMeasure M L K τUp τDp τDd) +
        ∫ ω, ‖Wint ω‖ ^ 2 ∂(cellFreeMeasure M L K τUp τDp τDd) + 1) =
      net.cfSinrCSI k n := by
  intro G Wint
  have hG_mean : ∫ ω, G ω ∂(cellFreeMeasure M L K τUp τDp τDd) =
      ((net.jakesCorr k n *
        ∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k : ℝ) : ℂ) := by
    have h1 : G = fun ω ↦ (net.jakesCorr k n : ℂ) * net.effChannel k k ω +
        (net.jakesInnov k n : ℂ) * net.agingInnovEff k k n ω :=
      funext (net.effChannelAt_eq_decomp k k n)
    rw [h1, integral_add
        ((net.isPoly2Mode_effChannel k k).integrable.const_mul _)
        ((net.isPoly2Mode_agingInnovEff k k n).integrable.const_mul _),
      integral_const_mul, integral_const_mul, net.integral_effChannel_self k,
      net.integral_agingInnovEff k k n, mul_zero, add_zero]
    push_cast; rfl
  have hG_normSq_mean :
      ‖∫ ω, G ω ∂(cellFreeMeasure M L K τUp τDp τDd)‖ ^ 2 =
        (net.jakesCorr k n) ^ 2 *
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 := by
    rw [hG_mean, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have hG_mem : MemLp G 2 (cellFreeMeasure M L K τUp τDp τDd) :=
    isPoly2Mode_memLp_two (net.isPoly2Mode_effChannelAt k k n)
  have hG_var :
      ∫ ω, ‖G ω - ∫ ω', G ω' ∂(cellFreeMeasure M L K τUp τDp τDd)‖ ^ 2
        ∂(cellFreeMeasure M L K τUp τDp τDd) = net.effChannelVar k k := by
    rw [integral_normSq_sub_mean hG_mem, net.integral_normSq_effChannelAt_self k hn,
      hG_normSq_mean]
    ring
  let term : Fin K → CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun k' ω ↦
    ((Real.sqrt net.snrData : ℝ) : ℂ) * net.effChannelAt k k' n ω * net.dataSym k' n ω
  have hW_eq : Wint = fun ω ↦ ∑ k' ∈ Finset.univ.erase k, term k' ω :=
    net.muiInterference_eq_sum k n
  have hterm_orth : ∀ k₁ ∈ Finset.univ.erase k, ∀ k₂ ∈ Finset.univ.erase k, k₁ ≠ k₂ →
      ∫ ω, term k₁ ω * starRingEnd ℂ (term k₂ ω) ∂(cellFreeMeasure M L K τUp τDp τDd) = 0 := by
    intro k₁ _ k₂ _ h12
    rw [← integral_condExp (net.measurable_effChannelEst k).comap_le]
    exact integral_eq_zero_of_ae (net.condExp_effChannelAt_dataSym_orth k hn h12)
  have hW_normSq : ∫ ω, ‖Wint ω‖ ^ 2 ∂(cellFreeMeasure M L K τUp τDp τDd) =
      net.cfMuiPower k n := by
    rw [hW_eq, integral_normSq_finsetSum_of_uncorr (Finset.univ.erase k)
      (fun k' _ ↦ net.memLp_effChannelAt_mul_dataSym k k' hn) hterm_orth, cfMuiPower_def]
    have hterm_sq : ∀ k' ∈ Finset.univ.erase k,
        ∫ ω, ‖term k' ω‖ ^ 2 ∂(cellFreeMeasure M L K τUp τDp τDd) =
          net.snrData * ∫ ω, Complex.normSq (net.effChannelAt k k' n ω)
            ∂(cellFreeMeasure M L K τUp τDp τDd) := fun k' _ ↦ by
      let idx : CellFreeNoiseIdx M L K τUp τDp τDd := CellFreeNoiseIdx.dataSym k' ⟨n, hn⟩
      have hnsq : (fun ω ↦ ‖term k' ω‖ ^ 2) =
          fun ω ↦ (net.snrData * ‖net.effChannelAt k k' n ω‖ ^ 2) * ‖stdMode idx ω‖ ^ 2 := by
        ext ω
        have hq : net.dataSym k' n ω = stdMode idx ω :=
          congrFun (net.dataSym_eq_stdMode k' hn) ω
        simp only [term, hq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt net.snrData_pos.le,
          mul_assoc]
      have hind_sq : IndepFun (fun ω ↦ net.snrData * ‖net.effChannelAt k k' n ω‖ ^ 2)
          (fun ω ↦ ‖stdMode idx ω‖ ^ 2) (cellFreeMeasure M L K τUp τDp τDd) :=
        (net.effChannelAt_indep_dataSym k k' hn).symm.comp
          (φ := fun z : ℂ ↦ net.snrData * ‖z‖ ^ 2)
          (ψ := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) (by fun_prop)
      have hleft_int : Integrable (fun ω ↦ net.snrData * ‖net.effChannelAt k k' n ω‖ ^ 2)
          (cellFreeMeasure M L K τUp τDp τDd) :=
        (isPoly2Mode_memLp_two (net.isPoly2Mode_effChannelAt k k' n)).norm.integrable_sq.const_mul _
      rw [hnsq, hind_sq.integral_fun_mul_eq_mul_integral
          hleft_int.aestronglyMeasurable (integrable_normSq_stdMode idx).aestronglyMeasurable,
        integral_normSq_stdMode idx, mul_one, integral_const_mul]
      exact congrArg _ (integral_congr_ae (ae_of_all _ fun ω ↦
        (Complex.normSq_eq_norm_sq _).symm))
    rw [Finset.sum_congr rfl hterm_sq, ← Finset.mul_sum]
    exact congrArg (net.snrData * ·)
      (Finset.sum_congr rfl fun k' _ ↦ net.integral_normSq_effChannelAt_eq k k' hn)
  rw [hG_normSq_mean, hG_var, hW_normSq, cfSinrCSI_def, cfSinrCSINum_def, cfSinrCSIDen_def]
  ring

/-- **Unconditional Shannon Mutual Information Lower Bound for Statistical CSI (Section III-B &
Appendix C, Equations `(22)`–`(23)` of `arXiv:2209.02777v1`)**:
For every user `k : Fin K` and every symbol index `n < τUp + τDp + τDd`, the closed-form
statistical-CSI spectral efficiency `net.cfSeCSI k n = log₂(1 + SINR_k^{CF, CSI}[n])` is an exact,
unconditional lower bound on the Shannon mutual information per channel use
`I(q_k[n]; r_{d, k}[n]) / ln 2` between the transmitted data symbol `q_k[n]` and the received
downlink signal `r_{d, k}[n]` on the canonical Gaussian probability space `cellFreeMeasure`. -/
theorem cfSeCSI_le_mutualInfo {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n : ℕ}
    (hn : n < τUp + τDp + τDd) :
    net.cfSeCSI k n ≤
      (InformationTheory.mutualInfoRV (net.dataSym k n) (net.dlDataRx k n)
        (cellFreeMeasure M L K τUp τDp τDd)).toReal / Real.log 2 := by
  let P := cellFreeMeasure M L K τUp τDp τDd
  let G : CellFreeSampleSpace M L K τUp τDp τDd → ℂ := net.effChannelAt k k n
  let Wint : CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun ω ↦
    ((Real.sqrt net.snrData : ℝ) : ℂ) *
      ∑ k' ∈ Finset.univ.erase k, net.effChannelAt k k' n ω * net.dataSym k' n ω
  have hQ_law : HasLaw (net.dataSym k n) stdComplexNormal P := by
    rw [net.dataSym_eq_stdMode k hn]; exact hasLaw_stdMode _
  have hW0_law : HasLaw (net.dlDataNoise k n) stdComplexNormal P := by
    rw [net.dlDataNoise_eq_stdMode k hn]; exact hasLaw_stdMode _
  have hQ_indep : IndepFun (net.dataSym k n) (fun ω ↦ (G ω, Wint ω)) P :=
    (net.indepFun_dataSym_joint k hn).comp measurable_id
      (measurable_fst.prodMk measurable_snd.fst)
  have hW0_indep : IndepFun (net.dlDataNoise k n)
      (fun ω ↦ (net.dataSym k n ω, G ω, Wint ω)) P :=
    (net.indepFun_dlDataNoise_joint k hn).comp measurable_id
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  have hG_mem : MemLp G 2 P := isPoly2Mode_memLp_two (net.isPoly2Mode_effChannelAt k k n)
  have hWint_mem : MemLp Wint 2 P := net.memLp_muiInterference k hn
  have hWint_mean : ∫ ω, Wint ω ∂P = 0 := net.integral_muiInterference k hn
  have hGWint_uncorr : ∫ ω, G ω * starRingEnd ℂ (Wint ω) ∂P = 0 := by
    let termW : Fin K → CellFreeSampleSpace M L K τUp τDp τDd → ℂ := fun k' ω ↦
      starRingEnd ℂ (stdMode (CellFreeNoiseIdx.dataSym (M := M) (L := L) (K := K)
        (τUp := τUp) (τDp := τDp) (τDd := τDd) k' ⟨n, hn⟩) ω) *
        (G ω * starRingEnd ℂ (((Real.sqrt net.snrData : ℝ) : ℂ) *
          net.effChannelAt k k' n ω))
    have hW_eq : (fun ω ↦ G ω * starRingEnd ℂ (Wint ω)) =
        fun ω ↦ ∑ k' ∈ Finset.univ.erase k, termW k' ω := by
      ext ω
      simp only [Wint, termW, map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [congrFun (net.dataSym_eq_stdMode k' hn) ω]
      ring
    have hprod_int : ∀ k' : Fin K, Integrable
        (fun ω ↦ G ω * starRingEnd ℂ (((Real.sqrt net.snrData : ℝ) : ℂ) *
          net.effChannelAt k k' n ω)) P := fun k' ↦
      hG_mem.integrable_mul
        (isPoly2Mode_memLp_two (isPoly2Mode_const_mul _ (net.isPoly2Mode_effChannelAt k k' n)).conj)
    rw [hW_eq]
    refine (integral_finsetSum (Finset.univ.erase k) fun k' _ ↦
      (net.indepFun_conj_dataSym_effChannelAt_prod k k' hn).integrable_mul
        (integrable_conj' (integrable_stdMode _)) (hprod_int k')).trans
      (Finset.sum_eq_zero fun k' _ ↦ ?_)
    let idx := CellFreeNoiseIdx.dataSym (M := M) (L := L) (K := K) (τUp := τUp)
      (τDp := τDp) (τDd := τDd) k' ⟨n, hn⟩
    exact ((net.indepFun_conj_dataSym_effChannelAt_prod k k' hn).integral_fun_mul_eq_mul_integral
        (Complex.continuous_conj.measurable.comp (measurable_stdMode idx)).aestronglyMeasurable
        (hprod_int k').aestronglyMeasurable).trans
      (by rw [integral_conj, integral_stdMode, map_zero, zero_mul])
  have hY : net.dlDataRx k n = fun ω ↦
      ((Real.sqrt net.snrData : ℝ) : ℂ) * G ω * net.dataSym k n ω + Wint ω +
        net.dlDataNoise k n ω := by
    ext ω; simp only [net.dlDataRx_eq_effChannelAt k n ω, G, Wint, mul_assoc]
  have hbound := mutualInfoRV_additive_noise_hardening_lower_bound net.snrData_pos.le
    hQ_law hW0_law hQ_indep hW0_indep hG_mem hWint_mem hWint_mean hGWint_uncorr hY
  rwa [net.cfSinrCSI_eq_moments k hn] at hbound

end CellFreeNetwork

end Papers.arxiv_2209_02777
end
