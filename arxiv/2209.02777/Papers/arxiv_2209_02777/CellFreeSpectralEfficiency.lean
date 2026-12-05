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

public import Papers.arxiv_2209_02777.DownlinkDataMoments
public import Papers.arxiv_2209_02777.ChannelCapacity

import Mathlib.Probability.Independence.Integration

/-!
# Achievable Downlink Spectral Efficiency in Cell-Free Massive MIMO

This module formalizes Section III ("Performance of Cell-Free mMIMO") and the moment-evaluation
and comparison results of Appendix A of Anand–Murthy–Chopra (`arXiv:2209.02777v1`), deriving
closed-form expressions for the instantaneous and average downlink SINR and spectral efficiency of
cell-free massive MIMO with channel aging under both downlink training and statistical CSI, along
with downlink-training dominance, static `n = 0` specialization, and mobility degradation
monotonicity.

The unconditional Shannon mutual-information lower bounds (`cfSeCSI_le_mutualInfo` and Appendix A's
conditional-expectation noise orthogonality and side-information capacity lower bound) are proved in
`Papers.arxiv_2209_02777.CellFreeMutualInformation`.

## Main declarations

- **Mode laws & coordinate-support independence**: `hasLaw_stdMode`,
  `indepFun_stdMode_of_notMem`, `indepFun_stdMode_of_support`.
- **Downlink training performance (Section III-A, Equations `(18)`–`(21)`)**:
  `CellFreeNetwork.cfSinrDTNum`, `CellFreeNetwork.cfSinrDTDen`, `CellFreeNetwork.cfSinrDT`,
  `CellFreeNetwork.cfSeDT`, `CellFreeNetwork.cfAvgSeDT`, `CellFreeNetwork.cfAvgSumSeDT`,
  `CellFreeNetwork.proposition_1_cfSinrDT_eq_moments`,
  `CellFreeNetwork.proposition_1_cfSeDT_eq`.
- **Statistical CSI performance (Section III-B, Equations `(22)`–`(25)`)**:
  `CellFreeNetwork.cfSinrCSINum`, `CellFreeNetwork.cfSinrCSIDen`, `CellFreeNetwork.cfSinrCSI`,
  `CellFreeNetwork.cfSeCSI`, `CellFreeNetwork.cfAvgSeCSI`, `CellFreeNetwork.cfAvgSumSeCSI`.
- **Structural comparisons, static specialization, and mobility degradation**:
  `CellFreeNetwork.cfSinrCSI_le_cfSinrDT`, `CellFreeNetwork.cfSinrCSI_lt_cfSinrDT`,
  `CellFreeNetwork.cfSeCSI_le_cfSeDT`, `CellFreeNetwork.cfSeCSI_lt_cfSeDT`,
  `CellFreeNetwork.cfSinrDT_zero`, `CellFreeNetwork.cfSinrCSI_zero`,
  `CellFreeNetwork.cfSinrDT_mono_jakesCorrSq`, `CellFreeNetwork.cfSeDT_mono_jakesCorrSq`,
  `CellFreeNetwork.cfSinrCSI_mono_jakesCorrSq`, `CellFreeNetwork.cfSeCSI_mono_jakesCorrSq`,
  `nonempty_orthogonal_cellFreeNetwork_witness`.

## Source correspondence

- `main.tex`:
  - Proposition 1 and Appendix A: closed-form
    instantaneous and average SE with downlink training.
  - Section III-B: closed-form SE with statistical CSI, comparison with downlink
    training, static `n = 0` reduction, and mobility degradation.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2209_02777

/-! ### 1. Distributional Law and Support Independence of Canonical Modes -/

lemma measurable_stdMode {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd) :
    Measurable (stdMode idx : CellFreeSampleSpace M L K τUp τDp τDd → ℂ) := by
  let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
  have h1 : (stdMode idx : CellFreeSampleSpace M L K τUp τDp τDd → ℂ) = fun ω ↦
      ((Real.sqrt 2)⁻¹ : ℝ) * ((ω ⟨2 * (e idx).1, by omega⟩ : ℂ) +
        Complex.I * (ω ⟨2 * (e idx).1 + 1, by omega⟩ : ℂ)) :=
    funext fun ω ↦ rfl
  rw [h1]
  fun_prop

private lemma measurePreserving_curry_pi {ι κ X : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace X] (μ : ι → κ → Measure X) [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.curry ι κ X)
      (Measure.pi fun p : ι × κ ↦ μ p.1 p.2)
      (Measure.pi fun i : ι ↦ Measure.pi fun j : κ ↦ μ i j) := by
  refine MeasurePreserving.symm _ ⟨(MeasurableEquiv.curry ι κ X).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hpre : (MeasurableEquiv.curry ι κ X).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : ι ↦ Set.univ.pi (fun j : κ ↦ s (i, j))) := by
    ext f; simp [Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × κ ↦ μ p.1 p.2 (s p))).symm

private lemma measurePreserving_mode2 :
    MeasurePreserving
      (fun u : Fin 2 → ℝ ↦
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((u 0 : ℂ) + Complex.I * (u 1 : ℂ)))
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) stdComplexNormal := by
  have h1 := measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)
  have hscale : MeasurePreserving (fun x : ℝ ↦ (1 / Real.sqrt 2) * x)
      (gaussianReal 0 1) (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul]
    congr 1 <;> [simp; exact NNReal.eq (by norm_num)]
  have h3 : MeasurePreserving Complex.measurableEquivRealProd.symm
      ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) stdComplexNormal :=
    ⟨Complex.measurableEquivRealProd.symm.measurable, rfl⟩
  refine (h3.comp ((hscale.prod hscale).comp h1)).congr (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  have h12 : (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (Real.sqrt_pos.mpr zero_lt_two).ne' two_ne_zero]
    linarith [Real.mul_self_sqrt zero_le_two]
  apply Complex.ext <;>
    simp [Complex.measurableEquivRealProd_symm_apply, Complex.mul_re, Complex.mul_im, h12]

private lemma measurePreserving_stdModePi (M L K τUp τDp τDd : ℕ) :
    MeasurePreserving (fun ω (idx : CellFreeNoiseIdx M L K τUp τDp τDd) ↦ stdMode idx ω)
      (cellFreeMeasure M L K τUp τDp τDd)
      (Measure.pi fun _ : CellFreeNoiseIdx M L K τUp τDp τDd ↦ stdComplexNormal) := by
  let N := Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd)
  let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
  let pairEquiv : Fin (2 * N) ≃ CellFreeNoiseIdx M L K τUp τDp τDd × Fin 2 :=
    { toFun := fun r ↦ (e.symm ⟨r.1 / 2, by omega⟩, ⟨r.1 % 2, by omega⟩)
      invFun := fun p ↦ ⟨2 * (e p.1).1 + p.2.1, by omega⟩
      left_inv := fun r ↦ Fin.ext (by
        change 2 * (e (e.symm ⟨r.1 / 2, _⟩)).1 + r.1 % 2 = r.1
        rw [e.apply_symm_apply]
        dsimp
        omega)
      right_inv := fun ⟨idx, b⟩ ↦ by
        ext
        · simp [show (2 * (e idx).1 + b.1) / 2 = (e idx).1 by omega]
        · simp [show (2 * (e idx).1 + b.1) % 2 = b.1 by omega] }
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft
        (fun _ : CellFreeNoiseIdx M L K τUp τDp τDd × Fin 2 ↦ ℝ) pairEquiv)
      (cellFreeMeasure M L K τUp τDp τDd)
      (Measure.pi fun _ : CellFreeNoiseIdx M L K τUp τDp τDd × Fin 2 ↦ gaussianReal 0 1) := by
    rw [cellFreeMeasure_def, stdRealGaussianPi_def]
    exact measurePreserving_piCongrLeft
      (fun _ : CellFreeNoiseIdx M L K τUp τDp τDd × Fin 2 ↦ gaussianReal 0 1) pairEquiv
  have h2 := measurePreserving_curry_pi
    (fun (_ : CellFreeNoiseIdx M L K τUp τDp τDd) (_ : Fin 2) ↦ gaussianReal 0 1)
  have h3 : MeasurePreserving
      (fun (h : CellFreeNoiseIdx M L K τUp τDp τDd → Fin 2 → ℝ)
        (idx : CellFreeNoiseIdx M L K τUp τDp τDd) ↦
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((h idx 0 : ℂ) + Complex.I * (h idx 1 : ℂ)))
      (Measure.pi fun _ : CellFreeNoiseIdx M L K τUp τDp τDd ↦
        Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)
      (Measure.pi fun _ : CellFreeNoiseIdx M L K τUp τDp τDd ↦ stdComplexNormal) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_mode2
  have hmeas : Measurable
      (fun ω (idx : CellFreeNoiseIdx M L K τUp τDp τDd) ↦ stdMode idx ω) :=
    measurable_pi_iff.mpr fun idx ↦ measurable_stdMode idx
  have hp0 : ∀ idx : CellFreeNoiseIdx M L K τUp τDp τDd,
      pairEquiv.symm (idx, 0) = ⟨2 * (e idx).1, by omega⟩ := fun idx ↦
    Fin.ext (by change 2 * (e idx).1 + 0 = 2 * (e idx).1; omega)
  have hp1 : ∀ idx : CellFreeNoiseIdx M L K τUp τDp τDd,
      pairEquiv.symm (idx, 1) = ⟨2 * (e idx).1 + 1, by omega⟩ := fun idx ↦ rfl
  have hcur : ∀ (ω : Fin (2 * N) → ℝ) p,
      (MeasurableEquiv.piCongrLeft
        (fun _ : CellFreeNoiseIdx M L K τUp τDp τDd × Fin 2 ↦ ℝ) pairEquiv) ω p =
        ω (pairEquiv.symm p) := fun ω p ↦ by
    have heq : ⇑(MeasurableEquiv.piCongrLeft
        (fun _ : CellFreeNoiseIdx M L K τUp τDp τDd × Fin 2 ↦ ℝ) pairEquiv) =
        ⇑(Equiv.piCongrLeft
          (fun _ : CellFreeNoiseIdx M L K τUp τDp τDd × Fin 2 ↦ ℝ) pairEquiv) := rfl
    rw [heq, Equiv.piCongrLeft_apply]
    simp
  refine (h3.comp (h2.comp h1)).congr hmeas (ae_of_all _ fun ω ↦ ?_)
  ext idx
  simp only [Function.comp_apply, MeasurableEquiv.curry_apply, hcur, hp0 idx, hp1 idx,
    stdMode_def, one_div]
  rfl

/-- Every canonical noise/symbol mode `stdMode idx` has standard circularly symmetric complex
normal law `stdComplexNormal` under `cellFreeMeasure`. -/
theorem hasLaw_stdMode {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd) :
    HasLaw (stdMode idx) stdComplexNormal (cellFreeMeasure M L K τUp τDp τDd) :=
  ((measurePreserving_eval (fun _ : CellFreeNoiseIdx M L K τUp τDp τDd ↦ stdComplexNormal) idx).comp
    (measurePreserving_stdModePi M L K τUp τDp τDd)).hasLaw

/-- Any mode `stdMode idx` with `idx ∉ S` is stochastically independent under `cellFreeMeasure`
of the joint family of modes `(stdMode j)_{j ∈ S}`. -/
theorem indepFun_stdMode_of_notMem {M L K τUp τDp τDd : ℕ}
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    (S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)) (hidx : idx ∉ S) :
    IndepFun (stdMode idx) (fun ω (j : S) ↦ stdMode j.1 ω)
      (cellFreeMeasure M L K τUp τDp τDd) := by
  have hi : iIndepFun (fun i ω ↦ stdMode i ω) (cellFreeMeasure M L K τUp τDp τDd) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hasLaw_stdMode i).aemeasurable,
      (measurePreserving_stdModePi M L K τUp τDp τDd).map_eq]
    simp_rw [(hasLaw_stdMode _).map_eq]
  have hind := hi.indepFun_finset S {idx}
    (Finset.disjoint_singleton_right.mpr hidx) measurable_stdMode
  have hmeas : Measurable
      (fun g : ({idx} : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)) → ℂ ↦
        g ⟨idx, Finset.mem_singleton_self idx⟩) :=
    measurable_pi_apply _
  exact hind.symm.comp hmeas measurable_id

private noncomputable def canonSample {M L K τUp τDp τDd : ℕ}
    (S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)) (f : S → ℂ) :
    CellFreeSampleSpace M L K τUp τDp τDd := fun r ↦
  let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
  let j := e.symm ⟨r.1 / 2, by omega⟩
  if hj : j ∈ S then
    if r.1 % 2 = 0 then Real.sqrt 2 * (f ⟨j, hj⟩).re
    else Real.sqrt 2 * (f ⟨j, hj⟩).im
  else 0

private lemma measurable_canonSample {M L K τUp τDp τDd : ℕ}
    (S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)) :
    Measurable (canonSample S) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  dsimp only [canonSample]
  split_ifs
  · exact Complex.continuous_re.measurable.const_mul _ |>.comp (measurable_pi_apply _)
  · exact Complex.continuous_im.measurable.const_mul _ |>.comp (measurable_pi_apply _)
  · exact measurable_const

private lemma stdMode_canonSample {M L K τUp τDp τDd : ℕ}
    (S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)) (f : S → ℂ)
    {j : CellFreeNoiseIdx M L K τUp τDp τDd} (hj : j ∈ S) :
    stdMode j (canonSample S f) = f ⟨j, hj⟩ := by
  let e := Fintype.equivFin (CellFreeNoiseIdx M L K τUp τDp τDd)
  let i := (e j).1
  have hi : i < Fintype.card (CellFreeNoiseIdx M L K τUp τDp τDd) := (e j).2
  have hdiv0 : (2 * i) / 2 = i := by omega
  have hdiv1 : (2 * i + 1) / 2 = i := by omega
  have hr0 : canonSample S f ⟨2 * i, by omega⟩ = Real.sqrt 2 * (f ⟨j, hj⟩).re := by
    simp only [canonSample, hdiv0]
    have hj_mem : (e.symm ⟨i, hi⟩) ∈ S := by simpa [i] using hj
    rw [dite_eq_left hj_mem, ite_eq_left (by omega)]
    have heq : (⟨e.symm ⟨i, hi⟩, hj_mem⟩ : S) = ⟨j, hj⟩ := by ext1; simp [i]
    rw [heq]
  have hr1 : canonSample S f ⟨2 * i + 1, by omega⟩ = Real.sqrt 2 * (f ⟨j, hj⟩).im := by
    simp only [canonSample, hdiv1]
    have hj_mem : (e.symm ⟨i, hi⟩) ∈ S := by simpa [i] using hj
    rw [dite_eq_left hj_mem, ite_eq_right (by omega)]
    have heq : (⟨e.symm ⟨i, hi⟩, hj_mem⟩ : S) = ⟨j, hj⟩ := by ext1; simp [i]
    rw [heq]
  rw [stdMode_def]
  change ((Real.sqrt 2)⁻¹ : ℝ) *
      ((canonSample S f ⟨2 * i, by omega⟩ : ℂ) +
        Complex.I * (canonSample S f ⟨2 * i + 1, by omega⟩ : ℂ)) = f ⟨j, hj⟩
  rw [hr0, hr1]
  have hsq2 : (Real.sqrt 2 / 2 : ℝ) * Real.sqrt 2 = 1 := by
    rw [div_eq_mul_inv, mul_comm, ← mul_assoc, Real.mul_self_sqrt zero_le_two,
      mul_inv_cancel₀ two_ne_zero]
  apply Complex.ext <;> simp [← mul_assoc, hsq2]

/-- Any measurable function `F` depending only on modes `stdMode j` with `j ∈ S` is independent
under `cellFreeMeasure` of `stdMode idx` whenever `idx ∉ S`. -/
theorem indepFun_stdMode_of_support {M L K τUp τDp τDd : ℕ} {β : Type*} [MeasurableSpace β]
    (idx : CellFreeNoiseIdx M L K τUp τDp τDd)
    (S : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)) (hidx : idx ∉ S)
    {F : CellFreeSampleSpace M L K τUp τDp τDd → β} (hF : Measurable F)
    (hsupp : ∀ ω₁ ω₂ : CellFreeSampleSpace M L K τUp τDp τDd,
      (∀ j ∈ S, stdMode j ω₁ = stdMode j ω₂) → F ω₁ = F ω₂) :
    IndepFun (stdMode idx) F (cellFreeMeasure M L K τUp τDp τDd) := by
  have hind := indepFun_stdMode_of_notMem idx S hidx
  have hcomp : F = (F ∘ canonSample S) ∘ (fun ω (j : S) ↦ stdMode j.1 ω) := by
    ext ω
    exact hsupp ω (canonSample S (fun j ↦ stdMode j.1 ω))
      fun j hj ↦ (stdMode_canonSample S (fun j ↦ stdMode j.1 ω) hj).symm
  rw [hcomp]
  exact hind.comp measurable_id (hF.comp (measurable_canonSample S))

/-- Two measurable functions `F` and `G` depending on disjoint subsets `S` and `T` of canonical
modes are stochastically independent under `cellFreeMeasure`. -/
theorem indepFun_of_disjoint_support {M L K τUp τDp τDd : ℕ}
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (S T : Finset (CellFreeNoiseIdx M L K τUp τDp τDd)) (hdisj : Disjoint S T)
    {F : CellFreeSampleSpace M L K τUp τDp τDd → α}
    {G : CellFreeSampleSpace M L K τUp τDp τDd → β}
    (hF : Measurable F) (hG : Measurable G)
    (hsuppF : ∀ ω₁ ω₂ : CellFreeSampleSpace M L K τUp τDp τDd,
      (∀ j ∈ S, stdMode j ω₁ = stdMode j ω₂) → F ω₁ = F ω₂)
    (hsuppG : ∀ ω₁ ω₂ : CellFreeSampleSpace M L K τUp τDp τDd,
      (∀ j ∈ T, stdMode j ω₁ = stdMode j ω₂) → G ω₁ = G ω₂) :
    IndepFun F G (cellFreeMeasure M L K τUp τDp τDd) := by
  have hi : iIndepFun (fun i ω ↦ stdMode i ω) (cellFreeMeasure M L K τUp τDp τDd) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hasLaw_stdMode i).aemeasurable,
      (measurePreserving_stdModePi M L K τUp τDp τDd).map_eq]
    simp_rw [(hasLaw_stdMode _).map_eq]
  have hind := hi.indepFun_finset S T hdisj measurable_stdMode
  have hcompF : F = (F ∘ canonSample S) ∘ (fun ω (j : S) ↦ stdMode j.1 ω) := by
    ext ω
    exact hsuppF ω (canonSample S (fun j ↦ stdMode j.1 ω))
      fun j hj ↦ (stdMode_canonSample S (fun j ↦ stdMode j.1 ω) hj).symm
  have hcompG : G = (G ∘ canonSample T) ∘ (fun ω (j : T) ↦ stdMode j.1 ω) := by
    ext ω
    exact hsuppG ω (canonSample T (fun j ↦ stdMode j.1 ω))
      fun j hj ↦ (stdMode_canonSample T (fun j ↦ stdMode j.1 ω) hj).symm
  rw [hcompF, hcompG]
  exact hind.comp (hF.comp (measurable_canonSample S)) (hG.comp (measurable_canonSample T))

namespace CellFreeNetwork

/-! ### 2. Closed-Form Downlink SINR and Spectral Efficiency Definitions (Section III) -/

/-- Numerator of the `n`-th instant effective downlink SINR with downlink training
(Equation `(19)` / ):
`ρ_k^2[n] E_d (∑_m L √(η_{mk}) γ_{mk})^2 + ρ_k^2[n] E_d κ_k`. -/
def cfSinrDTNum {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  (net.jakesCorr k n) ^ 2 * net.snrData *
    (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 +
    (net.jakesCorr k n) ^ 2 * net.snrData * net.dlGainEstVar k

theorem cfSinrDTNum_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSinrDTNum k n =
      (net.jakesCorr k n) ^ 2 * net.snrData *
        (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 +
        (net.jakesCorr k n) ^ 2 * net.snrData * net.dlGainEstVar k := rfl

/-- Numerator of the `n`-th instant effective downlink SINR with statistical CSI
(Equation `(23)` / ):
`ρ_k^2[n] E_d (∑_m L √(η_{mk}) γ_{mk})^2`. -/
def cfSinrCSINum {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  (net.jakesCorr k n) ^ 2 * net.snrData *
    (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2

theorem cfSinrCSINum_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSinrCSINum k n =
      (net.jakesCorr k n) ^ 2 * net.snrData *
        (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 := rfl

/-- Multi-user interference power for UE `k` at symbol instant `n`:
`E_d ∑_{k' ≠ k} (ς_{kk'} + ρ_k^2[n] (∑_m L √(η_{mk'}) γ_{mk'} (β_{mk}/β_{mk'}))^2`
`|φ_{k'}ᴴ φ_k|^2)`. -/
def cfMuiPower {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  net.snrData * ∑ k' ∈ Finset.univ.erase k,
    (net.effChannelVar k k' +
      (net.jakesCorr k n) ^ 2 *
        (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
          (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
        Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k)))

theorem cfMuiPower_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfMuiPower k n =
      net.snrData * ∑ k' ∈ Finset.univ.erase k,
        (net.effChannelVar k k' +
          (net.jakesCorr k n) ^ 2 *
            (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
              (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
            Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k))) := rfl

/-- Denominator of the `n`-th instant effective downlink SINR with downlink training
(Equation `(19)` / ):
`E_d ∑_{k' ≠ k} (...) + E_d (ς_{kk} - ρ_k^2[n] κ_k) + 1`. -/
def cfSinrDTDen {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  net.cfMuiPower k n + net.snrData * (net.effChannelVar k k - (net.jakesCorr k n) ^ 2 *
    net.dlGainEstVar k) + 1

theorem cfSinrDTDen_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSinrDTDen k n =
      net.cfMuiPower k n + net.snrData * (net.effChannelVar k k - (net.jakesCorr k n) ^ 2 *
        net.dlGainEstVar k) + 1 := rfl

/-- Denominator of the `n`-th instant effective downlink SINR with statistical CSI
(Equation `(23)` / ):
`E_d ∑_{k' ≠ k} (...) + E_d ς_{kk} + 1`. -/
def cfSinrCSIDen {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  net.cfMuiPower k n + net.snrData * net.effChannelVar k k + 1

theorem cfSinrCSIDen_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSinrCSIDen k n =
      net.cfMuiPower k n + net.snrData * net.effChannelVar k k + 1 := rfl

/-- Effective downlink SINR of UE `k` at symbol instant `n` with downlink training
(Equation `(19)` / ). -/
def cfSinrDT {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  net.cfSinrDTNum k n / net.cfSinrDTDen k n

theorem cfSinrDT_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSinrDT k n = net.cfSinrDTNum k n / net.cfSinrDTDen k n := rfl

/-- Effective downlink SINR of UE `k` at symbol instant `n` with statistical CSI
(Equation `(23)` / ). -/
def cfSinrCSI {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  net.cfSinrCSINum k n / net.cfSinrCSIDen k n

theorem cfSinrCSI_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSinrCSI k n = net.cfSinrCSINum k n / net.cfSinrCSIDen k n := rfl

/-- Instantaneous achievable downlink SE of UE `k` at symbol instant `n` with downlink training:
`SE_k^{CF, DT}[n] = log₂(1 + SINR_k^{CF, DT}[n])` (Equation `(18)` / ). -/
def cfSeDT {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  Real.logb 2 (1 + net.cfSinrDT k n)

theorem cfSeDT_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSeDT k n = Real.logb 2 (1 + net.cfSinrDT k n) := rfl

/-- Average downlink SE of UE `k` with downlink training across the `τ_frame = τ_up + τ_dp + τ_dd`
frame (Equation `(20)` / ):
`(1 / τ_frame) ∑_{n = τ_up + τ_dp}^{τ_frame - 1} SE_k^{CF, DT}[n]`. -/
def cfAvgSeDT {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) : ℝ :=
  (1 / (net.frameLenDT : ℝ)) *
    ∑ n ∈ Finset.Ico (τUp + τDp) net.frameLenDT, net.cfSeDT k n

theorem cfAvgSeDT_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.cfAvgSeDT k =
      (1 / (net.frameLenDT : ℝ)) *
        ∑ n ∈ Finset.Ico (τUp + τDp) net.frameLenDT, net.cfSeDT k n := rfl

theorem cfAvgSeDT_eq_prelog_avg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (hτDd : 0 < τDd) :
    net.cfAvgSeDT k =
      ((τDd : ℝ) / (net.frameLenDT : ℝ)) *
        ((1 / (τDd : ℝ)) * ∑ n ∈ Finset.Ico (τUp + τDp) net.frameLenDT, net.cfSeDT k n) := by
  have hne : (τDd : ℝ) ≠ 0 := (Nat.cast_pos (α := ℝ).mpr hτDd).ne'
  rw [cfAvgSeDT_def]; field_simp [hne]

/-- Average sum-SE of the cell-free network with downlink training
(Equation `(21)` / ). -/
def cfAvgSumSeDT {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) : ℝ :=
  ∑ k : Fin K, net.cfAvgSeDT k

theorem cfAvgSumSeDT_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) :
    net.cfAvgSumSeDT = ∑ k : Fin K, net.cfAvgSeDT k := rfl

/-- Instantaneous achievable downlink SE of UE `k` at symbol instant `n` with statistical CSI:
`SE_k^{CF, CSI}[n] = log₂(1 + SINR_k^{CF, CSI}[n])` (Equation `(22)` / ). -/
def cfSeCSI {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) : ℝ :=
  Real.logb 2 (1 + net.cfSinrCSI k n)

theorem cfSeCSI_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSeCSI k n = Real.logb 2 (1 + net.cfSinrCSI k n) := rfl

/-- Average downlink SE of UE `k` with statistical CSI across `τ_frame = τ_up + τ_dd` symbols
(Equation `(24)` / ):
`(1 / (τ_up + τ_dd)) ∑_{n = τ_up}^{τ_up + τ_dd - 1} SE_k^{CF, CSI}[n]`. -/
def cfAvgSeCSI {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) : ℝ :=
  (1 / (net.frameLenCSI : ℝ)) *
    ∑ n ∈ Finset.Ico τUp net.frameLenCSI, net.cfSeCSI k n

theorem cfAvgSeCSI_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.cfAvgSeCSI k =
      (1 / (net.frameLenCSI : ℝ)) *
        ∑ n ∈ Finset.Ico τUp net.frameLenCSI, net.cfSeCSI k n := rfl

/-- Average sum-SE of the cell-free network with statistical CSI
(Equation `(25)` / ). -/
def cfAvgSumSeCSI {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) : ℝ :=
  ∑ k : Fin K, net.cfAvgSeCSI k

theorem cfAvgSumSeCSI_def {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) :
    net.cfAvgSumSeCSI = ∑ k : Fin K, net.cfAvgSeCSI k := rfl

/-! ### 3. Nonnegativity, Strict Positivity, and Proposition 1 Derivation -/

theorem cfSinrDTNum_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 ≤ net.cfSinrDTNum k n := by
  rw [cfSinrDTNum_def]
  exact add_nonneg
    (mul_nonneg (mul_nonneg (sq_nonneg _) net.snrData_pos.le) (sq_nonneg _))
    (mul_nonneg (mul_nonneg (sq_nonneg _) net.snrData_pos.le) (net.dlGainEstVar_nonneg k))

theorem cfSinrCSINum_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 ≤ net.cfSinrCSINum k n := by
  rw [cfSinrCSINum_def]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) net.snrData_pos.le) (sq_nonneg _)

theorem cfMuiPower_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 ≤ net.cfMuiPower k n := by
  rw [cfMuiPower_def]
  refine mul_nonneg net.snrData_pos.le (Finset.sum_nonneg fun k' _ ↦ ?_)
  exact add_nonneg (net.effChannelVar_nonneg k k')
    (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Complex.normSq_nonneg _))

theorem cfSinrDTDen_pos {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 < net.cfSinrDTDen k n := by
  rw [cfSinrDTDen_def]
  have hle : (net.jakesCorr k n) ^ 2 * net.dlGainEstVar k ≤ net.effChannelVar k k := by
    calc (net.jakesCorr k n) ^ 2 * net.dlGainEstVar k
        ≤ 1 * net.effChannelVar k k :=
          mul_le_mul (net.jakesCorr_sq_le_one k n) (net.dlGainEstVar_le_effChannelVar k)
            (net.dlGainEstVar_nonneg k) zero_le_one
      _ = net.effChannelVar k k := one_mul _
  have h1 := net.cfMuiPower_nonneg k n
  have h2 := mul_nonneg net.snrData_pos.le (sub_nonneg.mpr hle)
  linarith

theorem cfSinrCSIDen_pos {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 < net.cfSinrCSIDen k n := by
  rw [cfSinrCSIDen_def]
  have h1 := net.cfMuiPower_nonneg k n
  have h2 := mul_nonneg net.snrData_pos.le (net.effChannelVar_nonneg k k)
  linarith

theorem cfSinrDT_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 ≤ net.cfSinrDT k n :=
  div_nonneg (net.cfSinrDTNum_nonneg k n) (net.cfSinrDTDen_pos k n).le

theorem cfSinrCSI_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 ≤ net.cfSinrCSI k n :=
  div_nonneg (net.cfSinrCSINum_nonneg k n) (net.cfSinrCSIDen_pos k n).le

theorem cfSeDT_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 ≤ net.cfSeDT k n :=
  Real.logb_nonneg one_lt_two (by linarith [net.cfSinrDT_nonneg k n])

theorem cfSeCSI_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    0 ≤ net.cfSeCSI k n :=
  Real.logb_nonneg one_lt_two (by linarith [net.cfSinrCSI_nonneg k n])

/-- **Proposition 1 of `arXiv:2209.02777v1` (SINR form, Appendix A, Eq. `(40)` -> Eq. `(19)`)**:
Evaluating every second-order expectation in  on `cellFreeMeasure`
under orthogonal uplink/downlink pilot books and disjoint pilot pairs yields identically the
closed-form downlink SINR `net.cfSinrDT k n`:
`cfSinrDT(k, n) = (ρ_k^2[n] E_d 𝔼[|d̂_{kk}|^2]) /`
`(E_d ∑_{k' ≠ k} 𝔼[|d_{kk'}[n]|^2] + E_d ρ_k^2[n] 𝔼[|d̃_{kk}|^2] +`
`E_d \bar{ρ}_k^2[n] 𝔼[|z_{kk}[n]|^2] + 1)`. -/
theorem proposition_1_cfSinrDT_eq_moments {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp)
    (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    ((net.jakesCorr k n) ^ 2 * net.snrData *
        ∫ ω, Complex.normSq (net.effChannelEst k ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) /
      (net.snrData * ∑ k' ∈ Finset.univ.erase k,
          (∫ ω, Complex.normSq (net.effChannelAt k k' n ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) +
        net.snrData * (net.jakesCorr k n) ^ 2 *
          (∫ ω, Complex.normSq (net.effChannelErr k ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) +
        net.snrData * (net.jakesInnov k n) ^ 2 *
          (∫ ω, Complex.normSq (net.agingInnovEff k k n ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) +
        1) =
      net.cfSinrDT k n := by
  rw [net.integral_normSq_effChannelEst hphi hpsi hdisj k,
    net.integral_normSq_effChannelErr hphi hpsi hdisj k,
    net.integral_normSq_agingInnovEff k k hn]
  have hsum : (∑ k' ∈ Finset.univ.erase k,
      ∫ ω, Complex.normSq (net.effChannelAt k k' n ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) =
      ∑ k' ∈ Finset.univ.erase k,
        (net.effChannelVar k k' +
          (net.jakesCorr k n) ^ 2 *
            (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
              (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
            Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k))) :=
    Finset.sum_congr rfl fun k' _ ↦ net.integral_normSq_effChannelAt_eq k k' hn
  rw [hsum, cfSinrDT_def, cfSinrDTNum_def, cfSinrDTDen_def, cfMuiPower_def]
  congr 1
  · ring
  · have hsq : (net.jakesCorr k n) ^ 2 + (net.jakesInnov k n) ^ 2 = 1 :=
      net.jakesCorr_sq_add_jakesInnov_sq k n
    have hsplit : net.snrData * (net.jakesCorr k n) ^ 2 *
          (net.effChannelVar k k - net.dlGainEstVar k) +
          net.snrData * (net.jakesInnov k n) ^ 2 * net.effChannelVar k k =
        net.snrData * (net.effChannelVar k k - (net.jakesCorr k n) ^ 2 * net.dlGainEstVar k) :=
      calc net.snrData * (net.jakesCorr k n) ^ 2 *
            (net.effChannelVar k k - net.dlGainEstVar k) +
            net.snrData * (net.jakesInnov k n) ^ 2 * net.effChannelVar k k
          = net.snrData * (((net.jakesCorr k n) ^ 2 + (net.jakesInnov k n) ^ 2) *
              net.effChannelVar k k - (net.jakesCorr k n) ^ 2 * net.dlGainEstVar k) := by ring
        _ = net.snrData * (net.effChannelVar k k -
              (net.jakesCorr k n) ^ 2 * net.dlGainEstVar k) := by rw [hsq, one_mul]
    linarith

/-- **Proposition 1 of `arXiv:2209.02777v1` (Spectral Efficiency form, Equations `(18)`–`(19)`)**:
The closed-form achievable downlink SE `net.cfSeDT k n` equals `log₂(1 + SINR_DT)` evaluated on
the exact second moments on `cellFreeMeasure`. -/
theorem proposition_1_cfSeDT_eq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd)
    (hphi : IsOrthogonalPilotBook net.pilotUp)
    (hpsi : IsOrthogonalPilotBook net.pilotDp)
    (hdisj : HasDisjointPilotPairs net.pilotUp net.pilotDp)
    (k : Fin K) {n : ℕ} (hn : n < τUp + τDp + τDd) :
    Real.logb 2 (1 + ((net.jakesCorr k n) ^ 2 * net.snrData *
        ∫ ω, Complex.normSq (net.effChannelEst k ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) /
      (net.snrData * ∑ k' ∈ Finset.univ.erase k,
          (∫ ω, Complex.normSq (net.effChannelAt k k' n ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) +
        net.snrData * (net.jakesCorr k n) ^ 2 *
          (∫ ω, Complex.normSq (net.effChannelErr k ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) +
        net.snrData * (net.jakesInnov k n) ^ 2 *
          (∫ ω, Complex.normSq (net.agingInnovEff k k n ω) ∂(cellFreeMeasure M L K τUp τDp τDd)) +
        1)) =
      net.cfSeDT k n := by
  rw [net.proposition_1_cfSinrDT_eq_moments hphi hpsi hdisj k hn, cfSeDT_def]

/-! ### 4. Downlink Training Dominance, Static Case, and Mobility Degradation -/

/-- Downlink training achieves at least as high an effective SINR as statistical CSI for every
user `k` and symbol instant `n`: `SINR_k^{CF, CSI}[n] ≤ SINR_k^{CF, DT}[n]`. -/
theorem cfSinrCSI_le_cfSinrDT {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSinrCSI k n ≤ net.cfSinrDT k n := by
  rw [cfSinrCSI_def, cfSinrDT_def,
    div_le_div_iff₀ (net.cfSinrCSIDen_pos k n) (net.cfSinrDTDen_pos k n)]
  have hnum : net.cfSinrCSINum k n ≤ net.cfSinrDTNum k n := by
    rw [cfSinrCSINum_def, cfSinrDTNum_def]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (sq_nonneg _) net.snrData_pos.le) (net.dlGainEstVar_nonneg k))
  have hden : net.cfSinrDTDen k n ≤ net.cfSinrCSIDen k n := by
    rw [cfSinrDTDen_def, cfSinrCSIDen_def]
    have hnn : 0 ≤ net.snrData * ((net.jakesCorr k n) ^ 2 * net.dlGainEstVar k) :=
      mul_nonneg net.snrData_pos.le (mul_nonneg (sq_nonneg _) (net.dlGainEstVar_nonneg k))
    linarith
  nlinarith [net.cfSinrCSINum_nonneg k n, net.cfSinrDTDen_pos k n]

/-- Strict SINR domination of downlink training over statistical CSI whenever
`ρ_k[n]^2 E_d κ_k > 0`. -/
theorem cfSinrCSI_lt_cfSinrDT {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (hgain : 0 < (net.jakesCorr k n) ^ 2 * net.snrData * net.dlGainEstVar k) :
    net.cfSinrCSI k n < net.cfSinrDT k n := by
  rw [cfSinrCSI_def, cfSinrDT_def,
    div_lt_div_iff₀ (net.cfSinrCSIDen_pos k n) (net.cfSinrDTDen_pos k n)]
  have hnum : net.cfSinrCSINum k n < net.cfSinrDTNum k n := by
    rw [cfSinrCSINum_def, cfSinrDTNum_def]; linarith
  have hden : net.cfSinrDTDen k n ≤ net.cfSinrCSIDen k n := by
    rw [cfSinrDTDen_def, cfSinrCSIDen_def]; linarith
  nlinarith [net.cfSinrCSINum_nonneg k n, net.cfSinrDTDen_pos k n]

/-- Downlink training achieves at least as high an instantaneous SE as statistical CSI for every
user `k` and symbol instant `n`: `SE_k^{CF, CSI}[n] ≤ SE_k^{CF, DT}[n]`. -/
theorem cfSeCSI_le_cfSeDT {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfSeCSI k n ≤ net.cfSeDT k n := by
  rw [cfSeCSI_def, cfSeDT_def]
  exact Real.logb_le_logb_of_le one_lt_two
    (by linarith [net.cfSinrCSI_nonneg k n]) (by linarith [net.cfSinrCSI_le_cfSinrDT k n])

/-- Strict instantaneous SE domination of downlink training over statistical CSI whenever
`ρ_k[n]^2 E_d κ_k > 0`. -/
theorem cfSeCSI_lt_cfSeDT {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ)
    (hgain : 0 < (net.jakesCorr k n) ^ 2 * net.snrData * net.dlGainEstVar k) :
    net.cfSeCSI k n < net.cfSeDT k n := by
  rw [cfSeCSI_def, cfSeDT_def]
  exact Real.logb_lt_logb one_lt_two
    (by linarith [net.cfSinrCSI_nonneg k n]) (by linarith [net.cfSinrCSI_lt_cfSinrDT k n hgain])

/-- Static special case (`n = 0`, Section III-A remark matching Interdonato et al. 2021):
at `n = 0`, `ρ_k[0] = 1` and the cell-free downlink-training SINR simplifies to the static
time-invariant formula. -/
@[simp]
theorem cfSinrDT_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.cfSinrDT k 0 =
      (net.snrData *
        (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 +
        net.snrData * net.dlGainEstVar k) /
      (net.snrData * ∑ k' ∈ Finset.univ.erase k,
        (net.effChannelVar k k' +
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
            (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
          Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k))) +
        net.snrData * (net.effChannelVar k k - net.dlGainEstVar k) + 1) := by
  simp only [cfSinrDT_def, cfSinrDTNum_def, cfSinrDTDen_def, cfMuiPower_def,
    net.jakesCorr_zero, one_pow, one_mul]

/-- Static special case (`n = 0`) for the cell-free statistical-CSI SINR. -/
@[simp]
theorem cfSinrCSI_zero {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    net.cfSinrCSI k 0 =
      (net.snrData *
        (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2) /
      (net.snrData * ∑ k' ∈ Finset.univ.erase k,
        (net.effChannelVar k k' +
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
            (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
          Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k))) +
        net.snrData * net.effChannelVar k k + 1) := by
  simp only [cfSinrCSI_def, cfSinrCSINum_def, cfSinrCSIDen_def, cfMuiPower_def,
    net.jakesCorr_zero, one_pow, one_mul]

private lemma linear_quotient_mono {r₁ r₂ A B C D₁ D₂ : ℝ}
    (hr : r₂ ≤ r₁) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hD₁ : D₁ = r₁ * B + C) (hD₂ : D₂ = r₂ * B + C)
    (hD₁_pos : 0 < D₁) (hD₂_pos : 0 < D₂) :
    (r₂ * A) / D₂ ≤ (r₁ * A) / D₁ := by
  rw [div_le_div_iff₀ hD₂_pos hD₁_pos, hD₁, hD₂]
  have hdiff : (r₁ * A) * (r₂ * B + C) - (r₂ * A) * (r₁ * B + C) = (r₁ - r₂) * A * C := by ring
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) hA) hC]

private lemma cfBaseNoise_nonneg {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) :
    0 ≤ net.snrData * ∑ k' ∈ Finset.univ.erase k, net.effChannelVar k k' +
      net.snrData * net.effChannelVar k k + 1 := by
  have h1 : 0 ≤ net.snrData * ∑ k' ∈ Finset.univ.erase k, net.effChannelVar k k' :=
    mul_nonneg net.snrData_pos.le (Finset.sum_nonneg fun k' _ ↦ net.effChannelVar_nonneg k k')
  have h2 : 0 ≤ net.snrData * net.effChannelVar k k :=
    mul_nonneg net.snrData_pos.le (net.effChannelVar_nonneg k k)
  linarith

private lemma cfMuiPower_eq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) (n : ℕ) :
    net.cfMuiPower k n =
      net.snrData * ∑ k' ∈ Finset.univ.erase k, net.effChannelVar k k' +
        (net.jakesCorr k n) ^ 2 * (net.snrData * ∑ k' ∈ Finset.univ.erase k,
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
            (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
            Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k))) := by
  have hsum : (∑ k' ∈ Finset.univ.erase k,
      (net.effChannelVar k k' +
        (net.jakesCorr k n) ^ 2 *
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
            (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
          Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k)))) =
      (∑ k' ∈ Finset.univ.erase k, net.effChannelVar k k') +
        (net.jakesCorr k n) ^ 2 * ∑ k' ∈ Finset.univ.erase k,
          (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
            (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
          Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k' _ ↦ ?_)
    ring
  rw [cfMuiPower_def, hsum]
  ring

/-- Mobility degradation monotonicity (Section III remark): whenever `ρ_k[n₂]^2 ≤ ρ_k[n₁]^2`
(for example, at higher transmission index `n₂ ≥ n₁` or higher user speed within the first zero
of `J_0`), the cell-free downlink-training SINR satisfies
`SINR_k^{CF, DT}[n₂] ≤ SINR_k^{CF, DT}[n₁]`. -/
theorem cfSinrDT_mono_jakesCorrSq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n₁ n₂ : ℕ}
    (hrho : (net.jakesCorr k n₂) ^ 2 ≤ (net.jakesCorr k n₁) ^ 2) :
    net.cfSinrDT k n₂ ≤ net.cfSinrDT k n₁ := by
  rw [cfSinrDT_def, cfSinrDT_def]
  let A : ℝ := net.snrData *
    (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2 +
    net.snrData * net.dlGainEstVar k
  let B : ℝ := net.snrData * ∑ k' ∈ Finset.univ.erase k,
    (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
      (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
      Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k)) -
    net.snrData * net.dlGainEstVar k
  let C : ℝ := net.snrData * ∑ k' ∈ Finset.univ.erase k, net.effChannelVar k k' +
    net.snrData * net.effChannelVar k k + 1
  have hA : 0 ≤ A := add_nonneg (mul_nonneg net.snrData_pos.le (sq_nonneg _))
    (mul_nonneg net.snrData_pos.le (net.dlGainEstVar_nonneg k))
  have hC : 0 ≤ C := net.cfBaseNoise_nonneg k
  have hnum : ∀ n, net.cfSinrDTNum k n = (net.jakesCorr k n) ^ 2 * A := fun n ↦ by
    simp only [cfSinrDTNum_def, A]; ring
  have hden : ∀ n, net.cfSinrDTDen k n = (net.jakesCorr k n) ^ 2 * B + C := fun n ↦ by
    rw [cfSinrDTDen_def, net.cfMuiPower_eq k n]; simp only [B, C]; ring
  rw [hnum n₁, hnum n₂]
  exact linear_quotient_mono hrho hA hC (hden n₁) (hden n₂)
    (net.cfSinrDTDen_pos k n₁) (net.cfSinrDTDen_pos k n₂)

/-- Mobility degradation monotonicity for instantaneous cell-free downlink-training SE:
whenever `ρ_k[n₂]^2 ≤ ρ_k[n₁]^2`, `SE_k^{CF, DT}[n₂] ≤ SE_k^{CF, DT}[n₁]`. -/
theorem cfSeDT_mono_jakesCorrSq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n₁ n₂ : ℕ}
    (hrho : (net.jakesCorr k n₂) ^ 2 ≤ (net.jakesCorr k n₁) ^ 2) :
    net.cfSeDT k n₂ ≤ net.cfSeDT k n₁ := by
  rw [cfSeDT_def, cfSeDT_def]
  exact Real.logb_le_logb_of_le one_lt_two
    (by linarith [net.cfSinrDT_nonneg k n₂]) (by linarith [net.cfSinrDT_mono_jakesCorrSq k hrho])

/-- Mobility degradation monotonicity for cell-free statistical-CSI SINR:
whenever `ρ_k[n₂]^2 ≤ ρ_k[n₁]^2`, `SINR_k^{CF, CSI}[n₂] ≤ SINR_k^{CF, CSI}[n₁]`. -/
theorem cfSinrCSI_mono_jakesCorrSq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n₁ n₂ : ℕ}
    (hrho : (net.jakesCorr k n₂) ^ 2 ≤ (net.jakesCorr k n₁) ^ 2) :
    net.cfSinrCSI k n₂ ≤ net.cfSinrCSI k n₁ := by
  rw [cfSinrCSI_def, cfSinrCSI_def]
  let A : ℝ := net.snrData *
    (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k) * net.estVarUp m k) ^ 2
  let B : ℝ := net.snrData * ∑ k' ∈ Finset.univ.erase k,
    (∑ m : Fin M, (L : ℝ) * Real.sqrt (net.powerControl m k') * net.estVarUp m k' *
      (net.largeScaleFading m k / net.largeScaleFading m k')) ^ 2 *
      Complex.normSq (pilotInner (net.pilotUp k') (net.pilotUp k))
  let C : ℝ := net.snrData * ∑ k' ∈ Finset.univ.erase k, net.effChannelVar k k' +
    net.snrData * net.effChannelVar k k + 1
  have hA : 0 ≤ A := mul_nonneg net.snrData_pos.le (sq_nonneg _)
  have hC : 0 ≤ C := net.cfBaseNoise_nonneg k
  have hnum : ∀ n, net.cfSinrCSINum k n = (net.jakesCorr k n) ^ 2 * A := fun n ↦ by
    simp only [cfSinrCSINum_def, A]; ring
  have hden : ∀ n, net.cfSinrCSIDen k n = (net.jakesCorr k n) ^ 2 * B + C := fun n ↦ by
    rw [cfSinrCSIDen_def, net.cfMuiPower_eq k n]; simp only [B, C]; ring
  rw [hnum n₁, hnum n₂]
  exact linear_quotient_mono hrho hA hC (hden n₁) (hden n₂)
    (net.cfSinrCSIDen_pos k n₁) (net.cfSinrCSIDen_pos k n₂)

/-- Mobility degradation monotonicity for cell-free statistical-CSI SE:
whenever `ρ_k[n₂]^2 ≤ ρ_k[n₁]^2`, `SE_k^{CF, CSI}[n₂] ≤ SE_k^{CF, CSI}[n₁]`. -/
theorem cfSeCSI_mono_jakesCorrSq {M L K τUp τDp τDd : ℕ}
    (net : CellFreeNetwork M L K τUp τDp τDd) (k : Fin K) {n₁ n₂ : ℕ}
    (hrho : (net.jakesCorr k n₂) ^ 2 ≤ (net.jakesCorr k n₁) ^ 2) :
    net.cfSeCSI k n₂ ≤ net.cfSeCSI k n₁ := by
  rw [cfSeCSI_def, cfSeCSI_def]
  exact Real.logb_le_logb_of_le one_lt_two
    (by linarith [net.cfSinrCSI_nonneg k n₂]) (by linarith [net.cfSinrCSI_mono_jakesCorrSq k hrho])

end CellFreeNetwork

/-- Non-vacuity witness for Proposition 1 and all Section III cell-free SE theorems: existence of a
non-degenerate multi-AP multi-user `CellFreeNetwork 2 4 3 2 2 10` satisfying orthogonal uplink and
downlink pilot codebooks (`IsOrthogonalPilotBook`) as well as disjoint uplink/downlink pilot-pair
assignment (`HasDisjointPilotPairs`). -/
theorem nonempty_orthogonal_cellFreeNetwork_witness :
    ∃ net : CellFreeNetwork 2 4 3 2 2 10,
      IsOrthogonalPilotBook net.pilotUp ∧
      IsOrthogonalPilotBook net.pilotDp ∧
      HasDisjointPilotPairs net.pilotUp net.pilotDp := by
  obtain ⟨phi, psi, hphi, hpsi, hdisj⟩ :=
    exists_disjoint_pilot_pairs_of_le_mul (K := 3) (τUp := 2) (τDp := 2) (by decide)
  obtain ⟨hη_nn, hη_le⟩ := CellFreeNetwork.uniformPowerControl_mem_powerConstraint
    (M := 2) (L := 4) (K := 3) (τUp := 2) (by decide) (by decide) (by decide)
    (snrUp := 1) zero_lt_one (β := fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one) phi
  refine ⟨{
    bandwidth := 1000000, carrierFreq := 2000000000, lightSpeed := 300000000
    snrUp := 1, snrDp := 1, snrData := 1, largeScaleFading := fun _ _ ↦ 1
    velocity := ![5, 15, 30], maxVelocity := 30, pilotUp := phi, pilotDp := psi
    powerControl := fun m _ ↦
      ((4 : ℝ) * ∑ k' : Fin 3, ulEstVar 2 4 3 2 1 (fun _ _ ↦ 1) phi m k')⁻¹
    bandwidth_pos := by norm_num, carrierFreq_pos := by norm_num, lightSpeed_pos := by norm_num
    snrUp_pos := zero_lt_one, snrDp_pos := zero_lt_one, snrData_pos := zero_lt_one
    largeScaleFading_pos := fun _ _ ↦ zero_lt_one
    velocity_nonneg := fun k ↦ by fin_cases k <;> norm_num
    maxVelocity_nonneg := by norm_num
    velocity_le_max := fun k ↦ by fin_cases k <;> norm_num
    pilotUp_norm_sq := hphi.1, pilotDp_norm_sq := hpsi.1
    powerControl_nonneg := hη_nn, powerControl_le := hη_le
  }, hphi, hpsi, hdisj⟩

end Papers.arxiv_2209_02777
end
