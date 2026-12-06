module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangfang Liu, Wanjie Tong, Yang Yang,
   Zhengfen Sun, Caili Guo, "Task-Oriented Image Semantic Communication Based on Rate-Distortion
   Theory", arXiv:2201.10929 (v1), https://arxiv.org/abs/2201.10929. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2201_10929.Defs

/-!
# Pipeline Markov Chains and Task-Relevant Information Distortion (Lemma 1)

Formalization of the TOSC-SR pipeline Markov chains (both noiseless and over an independent
Rayleigh fading channel), data-processing inequalities, and Lemma 1 (Section III-B, Eq. (15),
`main.tex:337–343`; Appendix A, Eqs. (45)–(50), `main.tex:968–1015`) for *Task-Oriented Image
Semantic Communication Based on Rate-Distortion Theory* (`arXiv:2201.10929v1`).

## Main declarations

- **Pipeline Markov chains & DPI** (Section III-A/B, Eqs. (1)–(9)):
  `isMarkovTriple_label_source_latent`, `isMarkovTriple_label_source_reconstruct`,
  `isMarkovTriple_label_reconstruct_predict`, `isMarkovTriple_source_latent_reconstruct`,
  `isMarkovTriple_label_source_decoder_of_latent`, `isMarkovTriple_rayleigh_channel_rate`,
  `isMarkovTriple_rayleigh_channel_task`, `toReal_mutualInfoRV_reconstruct_le_encoder`,
  `toReal_mutualInfoRV_predict_le_reconstruct`, `toReal_mutualInfoRV_reconstruct_le_source`.
- **Lemma 1 (random-variable / measure form)** (Eq. (15), `main.tex:337–343`):
  `expectedCondKLDiv_eq_sum_pointwiseTaskDistortion`,
  `condMutualInfoRVReal_eq_sub_mutualInfoRV_of_isMarkovTriple`,
  `taskDistortionRV_eq_condMutualInfo`, `taskDistortionRV_eq_sub_mutualInfo`,
  `taskDistortionRV_nonneg`, `semanticDistortionRV_eq`,
  `semanticCodec_taskDistortionRV_eq_sub_mutualInfo`, `semanticCodec_semanticDistortionRV_eq`.
- **Lemma 1 (discrete kernel / joint-PMF form)** (Appendix A Eqs. (45)–(50), lines 972–1015):
  `sourceMutualInfoSum`, `sourceMutualInfoSum_def`, `condMutualInfoKernel`,
  `condMutualInfoKernel_def`, `expectedTaskDistortionKernel_eq_condMutualInfoKernel`,
  `condMutualInfoKernel_eq_sub_mutualInfo`, `expectedTaskDistortionKernel_eq_sub_mutualInfo`,
  `expectedTaskDistortionKernel_nonneg`, `downstreamMutualInfoSum_le_sourceMutualInfoSum`.
- **Base-2 logarithmic scaling (`Real.logb 2`)**:
  `discreteKLDivBase2`, `discreteKLDivBase2_def`, `discreteKLDivBase2_eq_sum`,
  `discreteKLDivBase2_eq_div_log_two`, `expectedTaskDistortionBase2`,
  `expectedTaskDistortionBase2_def`, `expectedTaskDistortionBase2_eq_div_log_two`,
  `mutualInfoRVBase2`, `mutualInfoRVBase2_def`,
  `expectedTaskDistortionBase2_eq_sub_mutualInfoBase2`, `expectedTaskDistortionBase2_nonneg`.
- **Non-vacuity witness**:
  `exists_bool_lemma1_witness`.

## Source correspondence

In `main.tex` (`arXiv:2201.10929v1`):
- Section III-A (Eqs. (1)–(9), `main.tex:244–289`): deterministic pipeline `Z = c.encoder ∘ X`,
  `XHat = c.reconstruct ∘ X`, `YHat = c.predict ∘ X`, and noisy transmission through
  `rayleighChannelOutput` under fading/noise independent of `(Y, X)`.
- Section III-B (Eqs. (15)–(16), `main.tex:337–352`):
  equivalence of expected conditional KL task distortion $D_T(\bm{X}, \hat{\bm{X}})$ with
  $I(\bm{X}; \bm{Y}) - I(\hat{\bm{X}}; \bm{Y})$ and combined distortion $D_S$.
- Appendix A (Eqs. (45)–(50), `main.tex:968–1015`): two-step proof via
  $D_T = I(\bm{X}; \bm{Y} \mid \hat{\bm{X}})$ and
  $I(\bm{X}; \bm{Y}) - I(\hat{\bm{X}}; \bm{Y}) = I(\bm{X}; \bm{Y} \mid \hat{\bm{X}})$.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2201_10929

section PipelineMarkovChains

variable {Ω Img Lat Rec Lbl : Type*} [MeasurableSpace Ω]

/-- In a `SemanticCodec`, deterministic encoding `c.encoder ∘ X` induces the Markov triple
`Y - X - (c.encoder ∘ X)`. -/
theorem isMarkovTriple_label_source_latent (c : SemanticCodec Img Lat Rec Lbl)
    (Y : Ω → Lbl) (X : Ω → Img) (P : Measure Ω) :
    IsMarkovTriple Y X (c.encoder ∘ X) P :=
  isMarkovTriple_comp_right Y X c.encoder P

/-- In a `SemanticCodec`, end-to-end deterministic reconstruction `c.reconstruct ∘ X` induces the
Markov triple `Y - X - (c.reconstruct ∘ X)`. -/
theorem isMarkovTriple_label_source_reconstruct (c : SemanticCodec Img Lat Rec Lbl)
    (Y : Ω → Lbl) (X : Ω → Img) (P : Measure Ω) :
    IsMarkovTriple Y X (c.reconstruct ∘ X) P :=
  isMarkovTriple_comp_right Y X c.reconstruct P

/-- In a `SemanticCodec`, downstream task inference `c.classifier ∘ XHat` induces the Markov
triple `Y - XHat - (c.classifier ∘ XHat)`. -/
theorem isMarkovTriple_label_reconstruct_predict (c : SemanticCodec Img Lat Rec Lbl)
    (Y : Ω → Lbl) (XHat : Ω → Rec) (P : Measure Ω) :
    IsMarkovTriple Y XHat (c.classifier ∘ XHat) P :=
  isMarkovTriple_comp_right Y XHat c.classifier P

/-- In a `SemanticCodec`, decoding the encoded latent representation induces the Markov triple
`X - (c.encoder ∘ X) - (c.reconstruct ∘ X)`. -/
theorem isMarkovTriple_source_latent_reconstruct (c : SemanticCodec Img Lat Rec Lbl)
    (X : Ω → Img) (P : Measure Ω) :
    IsMarkovTriple X (c.encoder ∘ X) (c.reconstruct ∘ X) P := by
  rw [SemanticCodec.reconstruct_def, Function.comp_assoc]
  exact isMarkovTriple_comp_right X (c.encoder ∘ X) c.decoder P

/-- For any latent variable `Z` satisfying `IsMarkovTriple Y X Z P` (such as a noisy channel
output), deterministic decoding `c.decoder ∘ Z` preserves `Y - X - (c.decoder ∘ Z)`. -/
theorem isMarkovTriple_label_source_decoder_of_latent [Finite Lat]
    [MeasurableSpace Lbl] [MeasurableSingletonClass Lbl]
    [MeasurableSpace Img] [MeasurableSingletonClass Img]
    [MeasurableSpace Lat] [MeasurableSingletonClass Lat]
    (c : SemanticCodec Img Lat Rec Lbl) {Y : Ω → Lbl} {X : Ω → Img} {Z : Ω → Lat}
    {P : Measure Ω} [IsFiniteMeasure P] (hY : Measurable Y) (hX : Measurable X)
    (hZ : Measurable Z) (hmarkov : IsMarkovTriple Y X Z P) :
    IsMarkovTriple Y X (c.decoder ∘ Z) P :=
  hmarkov.comp_right hY hX hZ c.decoder

/-- **Noisy Rayleigh Fading Channel Rate Markov Chain** (Section III-A, Eqs. (1)–(8)):
when the Rayleigh fading coefficient and additive noise `(h, n)` are independent of the source `X`,
transmitting `tx (c.encoder (X ω))` across `rayleighChannelOutput (h ω) (n ω)` and demodulating/
decoding via `c.decoder ∘ rx` satisfies the bottleneck Markov chain `X - (c.encoder ∘ X) - XHat`. -/
theorem isMarkovTriple_rayleigh_channel_rate {k : ℕ}
    [MeasurableSpace Img] [MeasurableSingletonClass Img]
    [MeasurableSpace Lat] [MeasurableSingletonClass Lat]
    [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
    (c : SemanticCodec Img Lat Rec Lbl)
    (tx : Lat → Fin k → ℝ) (rx : (Fin k → ℂ) → Lat)
    {h : Ω → ℂ} {n : Ω → Fin k → ℂ} {X : Ω → Img}
    {P : Measure Ω}
    (he : Measurable c.encoder) (hrx : Measurable (c.decoder ∘ rx))
    (hindep : X ⟂ᵢ[P] (fun ω ↦ (h ω, n ω))) :
    IsMarkovTriple X (c.encoder ∘ X)
      (fun ω ↦ c.decoder (rx (rayleighChannelOutput (h ω) (n ω) (tx (c.encoder (X ω)))))) P := by
  rw [isMarkovTriple_iff]
  intro x z xHat
  by_cases hxz : c.encoder x = z
  · subst hxz
    let A : Set (ℂ × (Fin k → ℂ)) :=
      (fun pair : ℂ × (Fin k → ℂ) ↦
        c.decoder (rx (rayleighChannelOutput pair.1 pair.2 (tx (c.encoder x))))) ⁻¹' {xHat}
    have hcont : Continuous (fun pair : ℂ × (Fin k → ℂ) ↦
        rayleighChannelOutput pair.1 pair.2 (tx (c.encoder x))) := by
      rw [continuous_pi_iff]
      intro i
      simp only [rayleighChannelOutput_apply]
      fun_prop
    have hA_meas : MeasurableSet A :=
      (hrx.comp hcont.measurable) (measurableSet_singleton xHat)
    have hjoint : {ω | X ω = x ∧ (c.encoder ∘ X) ω = c.encoder x ∧
        c.decoder (rx (rayleighChannelOutput (h ω) (n ω) (tx (c.encoder (X ω))))) = xHat} =
        (X ⁻¹' {x}) ∩ ((fun ω ↦ (h ω, n ω)) ⁻¹' A) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, A]
      exact ⟨fun ⟨hx, _, hrec⟩ ↦ ⟨hx, hx ▸ hrec⟩, fun ⟨hx, hrec⟩ ↦ ⟨hx, congrArg c.encoder hx,
        hx.symm ▸ hrec⟩⟩
    have hxm : {ω | X ω = x ∧ (c.encoder ∘ X) ω = c.encoder x} = X ⁻¹' {x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff,
        and_iff_left_iff_imp]
      exact congrArg c.encoder
    have hmz : {ω | (c.encoder ∘ X) ω = c.encoder x ∧
        c.decoder (rx (rayleighChannelOutput (h ω) (n ω) (tx (c.encoder (X ω))))) = xHat} =
        (X ⁻¹' (c.encoder ⁻¹' {c.encoder x})) ∩ ((fun ω ↦ (h ω, n ω)) ⁻¹' A) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, A]
      exact ⟨fun ⟨hez, hrec⟩ ↦ ⟨hez, hez ▸ hrec⟩, fun ⟨hez, hrec⟩ ↦ ⟨hez, hez.symm ▸ hrec⟩⟩
    have hm : {ω | (c.encoder ∘ X) ω = c.encoder x} = X ⁻¹' (c.encoder ⁻¹' {c.encoder x}) := rfl
    have henc_meas : MeasurableSet (c.encoder ⁻¹' {c.encoder x}) :=
      he (measurableSet_singleton (c.encoder x))
    have hp1 := indepFun_iff_measure_inter_preimage_eq_mul.1 hindep
      {x} A (measurableSet_singleton x) hA_meas
    have hp2 := indepFun_iff_measure_inter_preimage_eq_mul.1 hindep
      (c.encoder ⁻¹' {c.encoder x}) A henc_meas hA_meas
    have hr1 : P.real ((X ⁻¹' {x}) ∩ ((fun ω ↦ (h ω, n ω)) ⁻¹' A)) =
        P.real (X ⁻¹' {x}) * P.real ((fun ω ↦ (h ω, n ω)) ⁻¹' A) := by
      rw [Measure.real, hp1, ENNReal.toReal_mul]; rfl
    have hr2 : P.real ((X ⁻¹' (c.encoder ⁻¹' {c.encoder x})) ∩ ((fun ω ↦ (h ω, n ω)) ⁻¹' A)) =
        P.real (X ⁻¹' (c.encoder ⁻¹' {c.encoder x})) *
          P.real ((fun ω ↦ (h ω, n ω)) ⁻¹' A) := by
      rw [Measure.real, hp2, ENNReal.toReal_mul]; rfl
    rw [hjoint, hxm, hmz, hm, hr1, hr2]
    ring
  · have he1 : {ω | X ω = x ∧ (c.encoder ∘ X) ω = z ∧
        c.decoder (rx (rayleighChannelOutput (h ω) (n ω) (tx (c.encoder (X ω))))) = xHat} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hez, -⟩; exact hxz hez
    have he2 : {ω | X ω = x ∧ (c.encoder ∘ X) ω = z} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Function.comp_apply, Set.mem_empty_iff_false, iff_false]
      rintro ⟨rfl, hez⟩; exact hxz hez
    rw [he1, he2]
    simp

/-- **Noisy Rayleigh Fading Channel Task Markov Chain** (Section III-A, Eqs. (1)–(8)):
when the Rayleigh fading coefficient and additive noise `(h, n)` are independent of `(Y, X)`,
the noisy reconstruction `XHat ω = c.decoder (rx (rayleighChannelOutput (h ω) (n ω)
(tx (c.encoder (X ω)))))` satisfies `Y - X - XHat`. -/
theorem isMarkovTriple_rayleigh_channel_task {k : ℕ}
    [MeasurableSpace Lbl] [MeasurableSingletonClass Lbl]
    [MeasurableSpace Img] [MeasurableSingletonClass Img]
    [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
    (c : SemanticCodec Img Lat Rec Lbl)
    (tx : Lat → Fin k → ℝ) (rx : (Fin k → ℂ) → Lat)
    {h : Ω → ℂ} {n : Ω → Fin k → ℂ} {Y : Ω → Lbl} {X : Ω → Img}
    {P : Measure Ω}
    (hrx : Measurable (c.decoder ∘ rx))
    (hindep : (fun ω ↦ (Y ω, X ω)) ⟂ᵢ[P] (fun ω ↦ (h ω, n ω))) :
    IsMarkovTriple Y X
      (fun ω ↦ c.decoder (rx (rayleighChannelOutput (h ω) (n ω) (tx (c.encoder (X ω)))))) P := by
  rw [isMarkovTriple_iff]
  intro y x xHat
  let A : Set (ℂ × (Fin k → ℂ)) :=
    (fun pair : ℂ × (Fin k → ℂ) ↦
      c.decoder (rx (rayleighChannelOutput pair.1 pair.2 (tx (c.encoder x))))) ⁻¹' {xHat}
  have hcont : Continuous (fun pair : ℂ × (Fin k → ℂ) ↦
      rayleighChannelOutput pair.1 pair.2 (tx (c.encoder x))) := by
    rw [continuous_pi_iff]
    intro i
    simp only [rayleighChannelOutput_apply]
    fun_prop
  have hA_meas : MeasurableSet A :=
    (hrx.comp hcont.measurable) (measurableSet_singleton xHat)
  have hjoint : {ω | Y ω = y ∧ X ω = x ∧
      c.decoder (rx (rayleighChannelOutput (h ω) (n ω) (tx (c.encoder (X ω))))) = xHat} =
      ((fun ω ↦ (Y ω, X ω)) ⁻¹' {(y, x)}) ∩ ((fun ω ↦ (h ω, n ω)) ⁻¹' A) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Prod.mk.injEq, A]
    exact ⟨fun ⟨hy, hx, hrec⟩ ↦ ⟨⟨hy, hx⟩, hx ▸ hrec⟩,
      fun ⟨⟨hy, hx⟩, hrec⟩ ↦ ⟨hy, hx, hx.symm ▸ hrec⟩⟩
  have hyx : {ω | Y ω = y ∧ X ω = x} = (fun ω ↦ (Y ω, X ω)) ⁻¹' {(y, x)} := by
    ext ω; simp [Prod.mk.injEq]
  have hxz : {ω | X ω = x ∧
      c.decoder (rx (rayleighChannelOutput (h ω) (n ω) (tx (c.encoder (X ω))))) = xHat} =
      ((fun ω ↦ (Y ω, X ω)) ⁻¹' (Set.univ ×ˢ {x})) ∩ ((fun ω ↦ (h ω, n ω)) ⁻¹' A) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_univ, Set.mem_singleton_iff, true_and, A]
    exact ⟨fun ⟨hx, hrec⟩ ↦ ⟨hx, hx ▸ hrec⟩, fun ⟨hx, hrec⟩ ↦ ⟨hx, hx.symm ▸ hrec⟩⟩
  have hx_eq : {ω | X ω = x} = (fun ω ↦ (Y ω, X ω)) ⁻¹' (Set.univ ×ˢ {x}) := by
    ext ω; simp
  have hp1 := indepFun_iff_measure_inter_preimage_eq_mul.1 hindep
    {(y, x)} A (measurableSet_singleton (y, x)) hA_meas
  have hp2 := indepFun_iff_measure_inter_preimage_eq_mul.1 hindep
    (Set.univ ×ˢ {x}) A (MeasurableSet.univ.prod (measurableSet_singleton x)) hA_meas
  have hr1 : P.real (((fun ω ↦ (Y ω, X ω)) ⁻¹' {(y, x)}) ∩ ((fun ω ↦ (h ω, n ω)) ⁻¹' A)) =
      P.real ((fun ω ↦ (Y ω, X ω)) ⁻¹' {(y, x)}) * P.real ((fun ω ↦ (h ω, n ω)) ⁻¹' A) := by
    rw [Measure.real, hp1, ENNReal.toReal_mul]; rfl
  have hr2 : P.real (((fun ω ↦ (Y ω, X ω)) ⁻¹' (Set.univ ×ˢ {x})) ∩
        ((fun ω ↦ (h ω, n ω)) ⁻¹' A)) =
      P.real ((fun ω ↦ (Y ω, X ω)) ⁻¹' (Set.univ ×ˢ {x})) *
        P.real ((fun ω ↦ (h ω, n ω)) ⁻¹' A) := by
    rw [Measure.real, hp2, ENNReal.toReal_mul]; rfl
  rw [hjoint, hyx, hxz, hx_eq, hr1, hr2]
  ring

/-- **Bottleneck rate data-processing inequality**: for a `SemanticCodec`, mutual information
between `X` and `c.reconstruct ∘ X` never exceeds mutual information between `X` and
`c.encoder ∘ X`. -/
theorem toReal_mutualInfoRV_reconstruct_le_encoder [Finite Img] [Finite Lat] [Finite Rec]
    [MeasurableSpace Img] [MeasurableSingletonClass Img]
    [MeasurableSpace Lat] [MeasurableSingletonClass Lat]
    [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
    (c : SemanticCodec Img Lat Rec Lbl) {X : Ω → Img} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) :
    (mutualInfoRV X (c.reconstruct ∘ X) P).toReal ≤ (mutualInfoRV X (c.encoder ∘ X) P).toReal := by
  have hZ : AEMeasurable (c.encoder ∘ X) P :=
    (Measurable.of_discrete (f := c.encoder)).comp_aemeasurable hX
  have hXHat : AEMeasurable (c.reconstruct ∘ X) P :=
    (Measurable.of_discrete (f := c.reconstruct)).comp_aemeasurable hX
  exact toReal_mutualInfoRV_le_of_isMarkovTriple hX hZ hXHat
    (isMarkovTriple_source_latent_reconstruct c X P)

/-- **Downstream task data-processing inequality**: for a `SemanticCodec`, mutual information
between `c.predict ∘ X` and `Y` never exceeds mutual information between `c.reconstruct ∘ X` and
`Y`. -/
theorem toReal_mutualInfoRV_predict_le_reconstruct [Finite Img] [Finite Rec] [Finite Lbl]
    [MeasurableSpace Img] [MeasurableSingletonClass Img]
    [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
    [MeasurableSpace Lbl] [MeasurableSingletonClass Lbl]
    (c : SemanticCodec Img Lat Rec Lbl) {X : Ω → Img} {Y : Ω → Lbl} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (mutualInfoRV (c.predict ∘ X) Y P).toReal ≤ (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal := by
  have hXHat : AEMeasurable (c.reconstruct ∘ X) P :=
    (Measurable.of_discrete (f := c.reconstruct)).comp_aemeasurable hX
  have hYHat : AEMeasurable (c.predict ∘ X) P :=
    (Measurable.of_discrete (f := c.predict)).comp_aemeasurable hX
  rw [mutualInfoRV_comm hYHat hY, mutualInfoRV_comm hXHat hY]
  have hcomp : c.predict ∘ X = c.classifier ∘ (c.reconstruct ∘ X) := by
    rw [SemanticCodec.predict_def, Function.comp_assoc]
  rw [hcomp]
  exact toReal_mutualInfoRV_le_of_isMarkovTriple hY hXHat
    ((Measurable.of_discrete (f := c.classifier)).comp_aemeasurable hXHat)
    (isMarkovTriple_label_reconstruct_predict c Y (c.reconstruct ∘ X) P)

/-- **Reconstruction-to-source label data-processing inequality**: mutual information between
`c.reconstruct ∘ X` and `Y` never exceeds `I(X; Y)`. -/
theorem toReal_mutualInfoRV_reconstruct_le_source [Finite Img] [Finite Rec] [Finite Lbl]
    [MeasurableSpace Img] [MeasurableSingletonClass Img]
    [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
    [MeasurableSpace Lbl] [MeasurableSingletonClass Lbl]
    (c : SemanticCodec Img Lat Rec Lbl) {X : Ω → Img} {Y : Ω → Lbl} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal ≤ (mutualInfoRV X Y P).toReal := by
  have hXHat : AEMeasurable (c.reconstruct ∘ X) P :=
    (Measurable.of_discrete (f := c.reconstruct)).comp_aemeasurable hX
  rw [mutualInfoRV_comm hXHat hY, mutualInfoRV_comm hX hY]
  exact toReal_mutualInfoRV_le_of_isMarkovTriple hY hX hXHat
    (isMarkovTriple_label_source_reconstruct c Y X P)

end PipelineMarkovChains

section Lemma1RandomVariables

variable {Ω ιX ιXHat ιY : Type*} [MeasurableSpace Ω]

/-- `expectedCondKLDiv` agrees with the expected `pointwiseTaskDistortion` between the source
and reconstructed conditional label distributions. -/
theorem expectedCondKLDiv_eq_sum_pointwiseTaskDistortion
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (X : Ω → ιX) (XHat : Ω → ιXHat) (Y : Ω → ιY) (P : Measure Ω) :
    expectedCondKLDiv X XHat Y P =
      ∑ x : ιX, ∑ xHat : ιXHat, P.real {ω | X ω = x ∧ XHat ω = xHat} *
        pointwiseTaskDistortion (fun y ↦ condProbRV Y X P y x)
          (fun y ↦ condProbRV Y XHat P y xHat) := by
  rw [expectedCondKLDiv_def]
  simp_rw [pointwiseTaskDistortion_def]

/-- Under the Markov chain `Y - X - XHat`, conditional mutual information `I(X; Y | XHat)` equals
`I(X; Y) - I(XHat; Y)` by the conditional mutual information chain rule. -/
theorem condMutualInfoRVReal_eq_sub_mutualInfoRV_of_isMarkovTriple
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {X : Ω → ιX} {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkov : IsMarkovTriple Y X XHat P) :
    condMutualInfoRVReal X Y XHat P =
      (mutualInfoRV X Y P).toReal - (mutualInfoRV XHat Y P).toReal := by
  have hcmi0 : condMutualInfoRVReal Y XHat X P = 0 :=
    (isMarkovTriple_iff_condMutualInfoRVReal_eq_zero hY hX hXHat).1 hmarkov
  rw [condMutualInfoRVReal_eq_cond_sub hY hXHat hX, sub_eq_zero] at hcmi0
  have hswap : condEntropyRVReal Y (fun ω ↦ (XHat ω, X ω)) P =
      condEntropyRVReal Y (fun ω ↦ (X ω, XHat ω)) P := by
    change condEntropyRVReal Y (MeasurableEquiv.prodComm ∘ fun ω ↦ (X ω, XHat ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hY (hX.prodMk hXHat)
  rw [condMutualInfoRVReal_comm hX hY hXHat, condMutualInfoRVReal_eq_cond_sub hY hX hXHat,
    ← hswap, ← hcmi0, mutualInfoRV_comm hX hY, mutualInfoRV_comm hXHat hY,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hX,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hXHat]
  ring

/-- **Lemma 1 (conditional mutual information form)**: under the Markov chain `Y - X - XHat`,
the expected task-relevant KL distortion `D_T(X, XHat)` equals `I(X; Y | XHat)`. -/
theorem taskDistortionRV_eq_condMutualInfo
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {X : Ω → ιX} {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkov : IsMarkovTriple Y X XHat P) :
    expectedCondKLDiv X XHat Y P = condMutualInfoRVReal X Y XHat P :=
  expectedCondKLDiv_eq_condMutualInfoRVReal hX hXHat hY hmarkov

/-- **Lemma 1 (mutual information difference form)**: under the Markov chain `Y - X - XHat`,
the expected task-relevant KL distortion `D_T(X, XHat)` equals `I(X; Y) - I(XHat; Y)`. -/
theorem taskDistortionRV_eq_sub_mutualInfo
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {X : Ω → ιX} {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkov : IsMarkovTriple Y X XHat P) :
    expectedCondKLDiv X XHat Y P =
      (mutualInfoRV X Y P).toReal - (mutualInfoRV XHat Y P).toReal := by
  rw [taskDistortionRV_eq_condMutualInfo hX hXHat hY hmarkov,
    condMutualInfoRVReal_eq_sub_mutualInfoRV_of_isMarkovTriple hX hXHat hY hmarkov]

/-- **Nonnegativity of expected task-relevant distortion**: under `Y - X - XHat`,
`0 ≤ expectedCondKLDiv X XHat Y P`. -/
theorem taskDistortionRV_nonneg
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {X : Ω → ιX} {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkov : IsMarkovTriple Y X XHat P) :
    0 ≤ expectedCondKLDiv X XHat Y P :=
  expectedCondKLDiv_nonneg hX hXHat hY hmarkov

/-- **Combined semantic distortion decomposition** (Section III-B, Eq. (16), `main.tex:349–351`):
under the Markov chain `Y - X - XHat` and pixel embeddings `embedX : ιX → EuclideanSpace ℝ (Fin d)`
and `embedXHat : ιXHat → EuclideanSpace ℝ (Fin d)`, the expected semantic distortion `D_S = D_R +
β D_T` equals `D_R(embedX ∘ X, embedXHat ∘ XHat) + β * (I(X; Y) - I(XHat; Y))`. -/
theorem semanticDistortionRV_eq
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {d : ℕ} (embedX : ιX → EuclideanSpace ℝ (Fin d))
    (embedXHat : ιXHat → EuclideanSpace ℝ (Fin d))
    {X : Ω → ιX} {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkov : IsMarkovTriple Y X XHat P) (β : ℝ) :
    expectedSemanticDistortion
        (expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P)
        (expectedCondKLDiv X XHat Y P) β =
      expectedPixelDistortionRV (embedX ∘ X) (embedXHat ∘ XHat) P +
        β * ((mutualInfoRV X Y P).toReal - (mutualInfoRV XHat Y P).toReal) := by
  rw [expectedSemanticDistortion_def, taskDistortionRV_eq_sub_mutualInfo hX hXHat hY hmarkov]

/-- Specialization of Lemma 1 to the deterministic reconstruction `c.reconstruct ∘ X` of a
`SemanticCodec`. -/
theorem semanticCodec_taskDistortionRV_eq_sub_mutualInfo
    {Img Lat Rec Lbl : Type*} [Fintype Img] [Fintype Rec] [Fintype Lbl]
    [MeasurableSpace Img] [MeasurableSingletonClass Img]
    [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
    [MeasurableSpace Lbl] [MeasurableSingletonClass Lbl]
    (c : SemanticCodec Img Lat Rec Lbl) {X : Ω → Img} {Y : Ω → Lbl} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    expectedCondKLDiv X (c.reconstruct ∘ X) Y P =
      (mutualInfoRV X Y P).toReal - (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal :=
  taskDistortionRV_eq_sub_mutualInfo hX
    ((Measurable.of_discrete (f := c.reconstruct)).comp_aemeasurable hX) hY
    (isMarkovTriple_label_source_reconstruct c Y X P)

/-- Specialization of the combined semantic distortion decomposition to a `SemanticCodec`
with coupled pixel embeddings `embedImg : Img → EuclideanSpace ℝ (Fin d)` and
`embedRec : Rec → EuclideanSpace ℝ (Fin d)`. -/
theorem semanticCodec_semanticDistortionRV_eq
    {Img Lat Rec Lbl : Type*} {d : ℕ} [Fintype Img] [Fintype Rec] [Fintype Lbl]
    [MeasurableSpace Img] [MeasurableSingletonClass Img]
    [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
    [MeasurableSpace Lbl] [MeasurableSingletonClass Lbl]
    (c : SemanticCodec Img Lat Rec Lbl)
    (embedImg : Img → EuclideanSpace ℝ (Fin d))
    (embedRec : Rec → EuclideanSpace ℝ (Fin d))
    {X : Ω → Img} {Y : Ω → Lbl}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (β : ℝ) :
    expectedSemanticDistortion
        (expectedPixelDistortionRV (embedImg ∘ X) (embedRec ∘ c.reconstruct ∘ X) P)
        (expectedCondKLDiv X (c.reconstruct ∘ X) Y P) β =
      expectedPixelDistortionRV (embedImg ∘ X) (embedRec ∘ c.reconstruct ∘ X) P +
        β * ((mutualInfoRV X Y P).toReal - (mutualInfoRV (c.reconstruct ∘ X) Y P).toReal) :=
  semanticDistortionRV_eq embedImg embedRec hX
    ((Measurable.of_discrete (f := c.reconstruct)).comp_aemeasurable hX) hY
    (isMarkovTriple_label_source_reconstruct c Y X P) β

end Lemma1RandomVariables

section Lemma1DiscreteKernel

variable {ιX ιXHat ιY : Type*}

/-- Source–label mutual information sum
$I(X; Y) = \sum_{x, y} p_X(x) p_{Y \mid X}(x, y) \log(p_{Y \mid X}(x, y) / p_Y(y))$. -/
def sourceMutualInfoSum [Fintype ιX] [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ) : ℝ :=
  ∑ x : ιX, ∑ y : ιY, pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y)

/-- Definitional unfolding of `sourceMutualInfoSum`. -/
lemma sourceMutualInfoSum_def [Fintype ιX] [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (pY : ιY → ℝ) :
    sourceMutualInfoSum pX pYGivenX pY =
      ∑ x : ιX, ∑ y : ιY, pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y) := by
  unfold sourceMutualInfoSum; rfl

/-- Conditional mutual information sum $I(X; Y \mid \hat{X})$ induced by encoder kernel $q$
under the Markov chain $Y \leftrightarrow X \leftrightarrow \hat{X}$. -/
def condMutualInfoKernel [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ) : ℝ :=
  ∑ xHat : ιXHat, ∑ x : ιX, ∑ y : ιY,
    channelMarginal pX q xHat *
      ((pX x * q x xHat * pYGivenX x y) / channelMarginal pX q xHat) *
      Real.log (((pX x * q x xHat * pYGivenX x y) / channelMarginal pX q xHat) /
        (((pX x * q x xHat) / channelMarginal pX q xHat) *
          downstreamCondLaw pX pYGivenX q xHat y))

/-- Definitional unfolding of `condMutualInfoKernel`. -/
lemma condMutualInfoKernel_def [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (pX : ιX → ℝ) (pYGivenX : ιX → ιY → ℝ) (q : ιX → ιXHat → ℝ) :
    condMutualInfoKernel pX pYGivenX q =
      ∑ xHat : ιXHat, ∑ x : ιX, ∑ y : ιY,
        channelMarginal pX q xHat *
          ((pX x * q x xHat * pYGivenX x y) / channelMarginal pX q xHat) *
          Real.log (((pX x * q x xHat * pYGivenX x y) / channelMarginal pX q xHat) /
            (((pX x * q x xHat) / channelMarginal pX q xHat) *
              downstreamCondLaw pX pYGivenX q xHat y)) := by
  unfold condMutualInfoKernel; rfl

private lemma channelMarginal_pos_of_pos [Fintype ιX] [Nonempty ιX]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x) {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat)
    (xHat : ιXHat) : 0 < channelMarginal pX q xHat := by
  rw [channelMarginal_def]
  exact Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hq x xHat)) Finset.univ_nonempty

private lemma downstreamCondLaw_pos_of_pos [Fintype ιX] [Nonempty ιX]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x) {pYGivenX : ιX → ιY → ℝ}
    (hpYGivenX : ∀ x y, 0 < pYGivenX x y) {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat)
    (xHat : ιXHat) (y : ιY) : 0 < downstreamCondLaw pX pYGivenX q xHat y := by
  rw [downstreamCondLaw_def, downstreamJointLaw_def]
  exact div_pos
    (Finset.sum_pos (fun x _ ↦ mul_pos (mul_pos (hpX x) (hq x xHat)) (hpYGivenX x y))
      Finset.univ_nonempty)
    (channelMarginal_pos_of_pos hpX hq xHat)

/-- **Appendix A first identity (kernel form, Eq. (48), lines 987–996)**:
`expectedTaskDistortionKernel pX pYGivenX q = condMutualInfoKernel pX pYGivenX q` for positive
distributions and encoder kernel. -/
theorem expectedTaskDistortionKernel_eq_condMutualInfoKernel
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) :
    expectedTaskDistortionKernel pX pYGivenX q = condMutualInfoKernel pX pYGivenX q := by
  by_cases hneX : Nonempty ιX
  · rw [expectedTaskDistortionKernel_def, expectedDistortionKernel_def, condMutualInfoKernel_def,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun xHat _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pointwiseTaskDistortion_def, discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hmarg_ne := (channelMarginal_pos_of_pos hpX hq xHat).ne'
    have hcond_ne := (downstreamCondLaw_pos_of_pos hpX hpYGivenX hq xHat y).ne'
    have hlog_arg :
        ((pX x * q x xHat * pYGivenX x y) / channelMarginal pX q xHat) /
            (((pX x * q x xHat) / channelMarginal pX q xHat) *
              downstreamCondLaw pX pYGivenX q xHat y) =
          pYGivenX x y / downstreamCondLaw pX pYGivenX q xHat y := by
      field_simp [(hpX x).ne', (hq x xHat).ne', hmarg_ne, hcond_ne]
    have hpref :
        channelMarginal pX q xHat *
            ((pX x * q x xHat * pYGivenX x y) / channelMarginal pX q xHat) =
          pX x * q x xHat * pYGivenX x y := by
      field_simp [hmarg_ne]
    rw [hlog_arg, hpref]
    ring
  · rw [not_nonempty_iff] at hneX
    simp [expectedTaskDistortionKernel_def, expectedDistortionKernel_def, condMutualInfoKernel_def]

/-- **Lemma 1 (discrete kernel / joint-PMF form, Appendix A Eqs. (49)–(50), lines 999–1015)**:
for positive source distribution `pX > 0`, positive conditional `pYGivenX > 0`, marginal
`pY y = ∑ x, pX x * pYGivenX x y`, and positive row-stochastic encoder kernel `q > 0`
(`∀ x, ∑ xHat, q x xHat = 1`),
`expectedTaskDistortionKernel pX pYGivenX q = sourceMutualInfoSum pX pYGivenX pY -
downstreamMutualInfoSum pX pYGivenX pY q`. -/
theorem expectedTaskDistortionKernel_eq_sub_mutualInfo
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {pY : ιY → ℝ} (hpY : ∀ y, pY y = ∑ x : ιX, pX x * pYGivenX x y)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) (hq_sum : ∀ x, ∑ xHat, q x xHat = 1) :
    expectedTaskDistortionKernel pX pYGivenX q =
      sourceMutualInfoSum pX pYGivenX pY - downstreamMutualInfoSum pX pYGivenX pY q := by
  by_cases hneX : Nonempty ιX
  · have hpY_pos : ∀ y : ιY, 0 < pY y := fun y ↦ by
      rw [hpY y]
      exact Finset.sum_pos (fun x _ ↦ mul_pos (hpX x) (hpYGivenX x y)) Finset.univ_nonempty
    have hsrc : sourceMutualInfoSum pX pYGivenX pY =
        ∑ x : ιX, ∑ xHat : ιXHat, ∑ y : ιY,
          pX x * q x xHat * pYGivenX x y * Real.log (pYGivenX x y / pY y) := by
      rw [sourceMutualInfoSum_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      symm
      calc ∑ xHat : ιXHat, pX x * q x xHat * pYGivenX x y * Real.log (pYGivenX x y / pY y)
          = ∑ xHat : ιXHat, q x xHat *
              (pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y)) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ xHat : ιXHat, q x xHat) *
              (pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y)) :=
            (Finset.sum_mul _ _ _).symm
        _ = pX x * pYGivenX x y * Real.log (pYGivenX x y / pY y) := by rw [hq_sum x, one_mul]
    have hdown : downstreamMutualInfoSum pX pYGivenX pY q =
        ∑ x : ιX, ∑ xHat : ιXHat, ∑ y : ιY,
          pX x * q x xHat * pYGivenX x y *
            Real.log (downstreamCondLaw pX pYGivenX q xHat y / pY y) := by
      rw [downstreamMutualInfoSum_def]
      calc ∑ xHat : ιXHat, ∑ y : ιY, downstreamJointLaw pX pYGivenX q xHat y *
            Real.log (downstreamJointLaw pX pYGivenX q xHat y /
              (channelMarginal pX q xHat * pY y))
          = ∑ xHat : ιXHat, ∑ y : ιY, ∑ x : ιX, pX x * q x xHat * pYGivenX x y *
              Real.log (downstreamCondLaw pX pYGivenX q xHat y / pY y) := by
            refine Finset.sum_congr rfl fun xHat _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            have hratio :
                downstreamJointLaw pX pYGivenX q xHat y / (channelMarginal pX q xHat * pY y) =
                  downstreamCondLaw pX pYGivenX q xHat y / pY y := by
              rw [downstreamCondLaw_def, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
              ring
            rw [hratio, downstreamJointLaw_def, Finset.sum_mul]
        _ = ∑ xHat : ιXHat, ∑ x : ιX, ∑ y : ιY, pX x * q x xHat * pYGivenX x y *
              Real.log (downstreamCondLaw pX pYGivenX q xHat y / pY y) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ x : ιX, ∑ xHat : ιXHat, ∑ y : ιY, pX x * q x xHat * pYGivenX x y *
              Real.log (downstreamCondLaw pX pYGivenX q xHat y / pY y) :=
            Finset.sum_comm
    rw [hsrc, hdown, ← Finset.sum_sub_distrib, expectedTaskDistortionKernel_def,
      expectedDistortionKernel_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun xHat _ ↦ ?_
    rw [← Finset.sum_sub_distrib, pointwiseTaskDistortion_def, discreteKLDiv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hcond_pos := downstreamCondLaw_pos_of_pos hpX hpYGivenX hq xHat y
    rw [Real.log_div (hpYGivenX x y).ne' (hpY_pos y).ne',
      Real.log_div hcond_pos.ne' (hpY_pos y).ne',
      Real.log_div (hpYGivenX x y).ne' hcond_pos.ne']
    ring
  · rw [not_nonempty_iff] at hneX
    simp [expectedTaskDistortionKernel_def, expectedDistortionKernel_def,
      sourceMutualInfoSum_def, downstreamMutualInfoSum_def, downstreamJointLaw_def]

/-- **Appendix A conditional mutual information difference form (kernel level)**:
`condMutualInfoKernel pX pYGivenX q = sourceMutualInfoSum pX pYGivenX pY -
downstreamMutualInfoSum pX pYGivenX pY q`. -/
theorem condMutualInfoKernel_eq_sub_mutualInfo
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    {pY : ιY → ℝ} (hpY : ∀ y, pY y = ∑ x : ιX, pX x * pYGivenX x y)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) (hq_sum : ∀ x, ∑ xHat, q x xHat = 1) :
    condMutualInfoKernel pX pYGivenX q =
      sourceMutualInfoSum pX pYGivenX pY - downstreamMutualInfoSum pX pYGivenX pY q := by
  rw [← expectedTaskDistortionKernel_eq_condMutualInfoKernel hpX hpYGivenX hq,
    expectedTaskDistortionKernel_eq_sub_mutualInfo hpX hpYGivenX hpY hq hq_sum]

/-- **Nonnegativity of discrete kernel task-relevant distortion**: for positive `pX`, row-stochastic
positive `pYGivenX`, and positive `q`, `0 ≤ expectedTaskDistortionKernel pX pYGivenX q`. -/
theorem expectedTaskDistortionKernel_nonneg
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) :
    0 ≤ expectedTaskDistortionKernel pX pYGivenX q := by
  by_cases hneX : Nonempty ιX
  · rw [expectedTaskDistortionKernel_def, expectedDistortionKernel_def]
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun xHat _ ↦ ?_
    have hmarg_pos := channelMarginal_pos_of_pos hpX hq xHat
    have hcond_sum : ∑ y : ιY, downstreamCondLaw pX pYGivenX q xHat y = 1 := by
      simp_rw [downstreamCondLaw_def, downstreamJointLaw_def, ← Finset.sum_div]
      rw [Finset.sum_comm]
      have hnum : (∑ x' : ιX, ∑ y : ιY, pX x' * q x' xHat * pYGivenX x' y) =
          channelMarginal pX q xHat := by
        rw [channelMarginal_def]
        refine Finset.sum_congr rfl fun x' _ ↦ ?_
        rw [← Finset.mul_sum, hpYGivenX_sum x', mul_one]
      rw [hnum, div_self hmarg_pos.ne']
    have hkl : 0 ≤ pointwiseTaskDistortion (pYGivenX x) (downstreamCondLaw pX pYGivenX q xHat) := by
      rw [pointwiseTaskDistortion_def]
      exact discreteKLDiv_nonneg (fun y ↦ (hpYGivenX x y).le)
        (fun y ↦ (downstreamCondLaw_pos_of_pos hpX hpYGivenX hq xHat y).le)
        (hpYGivenX_sum x) hcond_sum
        (fun y hy ↦ absurd hy (downstreamCondLaw_pos_of_pos hpX hpYGivenX hq xHat y).ne')
    exact mul_nonneg (mul_nonneg (hpX x).le (hq x xHat).le) hkl
  · rw [not_nonempty_iff] at hneX
    simp [expectedTaskDistortionKernel_def, expectedDistortionKernel_def]

/-- **Kernel-level task data-processing inequality**: `downstreamMutualInfoSum pX pYGivenX pY q ≤
sourceMutualInfoSum pX pYGivenX pY` for positive row-stochastic distributions and encoder kernel. -/
theorem downstreamMutualInfoSum_le_sourceMutualInfoSum
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    {pX : ιX → ℝ} (hpX : ∀ x, 0 < pX x)
    {pYGivenX : ιX → ιY → ℝ} (hpYGivenX : ∀ x y, 0 < pYGivenX x y)
    (hpYGivenX_sum : ∀ x, ∑ y, pYGivenX x y = 1)
    {pY : ιY → ℝ} (hpY : ∀ y, pY y = ∑ x : ιX, pX x * pYGivenX x y)
    {q : ιX → ιXHat → ℝ} (hq : ∀ x xHat, 0 < q x xHat) (hq_sum : ∀ x, ∑ xHat, q x xHat = 1) :
    downstreamMutualInfoSum pX pYGivenX pY q ≤ sourceMutualInfoSum pX pYGivenX pY := by
  have hsub := expectedTaskDistortionKernel_eq_sub_mutualInfo hpX hpYGivenX hpY hq hq_sum
  have hnn := expectedTaskDistortionKernel_nonneg hpX hpYGivenX hpYGivenX_sum hq
  linarith

end Lemma1DiscreteKernel

section Lemma1Base2

variable {Ω ιX ιXHat ιY : Type*} [MeasurableSpace Ω]

/-- Base-2 discrete Kullback–Leibler divergence
$D_{\mathrm{KL}}^{(2)}(p \Vert q) = \sum_{y : p(y) \ne 0} p(y) \log_2(p(y) / q(y))$. -/
def discreteKLDivBase2 [Fintype ιY] (p q : ιY → ℝ) : ℝ :=
  by classical exact ∑ y with p y ≠ 0, p y * Real.logb 2 (p y / q y)

/-- Definitional unfolding of `discreteKLDivBase2`. -/
lemma discreteKLDivBase2_def [Fintype ιY] (p q : ιY → ℝ) :
    discreteKLDivBase2 p q = ∑ y, if p y = 0 then 0 else p y * Real.logb 2 (p y / q y) := by
  classical simp only [discreteKLDivBase2, Finset.sum_filter, ite_not]

/-- Unfiltered sum representation of `discreteKLDivBase2`. -/
theorem discreteKLDivBase2_eq_sum [Fintype ιY] (p q : ιY → ℝ) :
    discreteKLDivBase2 p q = ∑ y, p y * Real.logb 2 (p y / q y) := by
  rw [discreteKLDivBase2_def]
  exact Finset.sum_congr rfl fun y _ ↦ by split_ifs with hy <;> simp [hy]

/-- Change-of-base identity `discreteKLDivBase2 p q = discreteKLDiv p q / Real.log 2`. -/
theorem discreteKLDivBase2_eq_div_log_two [Fintype ιY] (p q : ιY → ℝ) :
    discreteKLDivBase2 p q = discreteKLDiv p q / Real.log 2 := by
  rw [discreteKLDivBase2_eq_sum, discreteKLDiv_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.logb]
  ring

/-- Base-2 expected task-relevant distortion
$D_T^{(2)}(X, \hat{X}) = \mathbb{E}_{P(X, \hat{X})}[D_{\mathrm{KL}}^{(2)}(P(Y \mid X) \Vert
P(Y \mid \hat{X}))]$. -/
def expectedTaskDistortionBase2 [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (X : Ω → ιX) (XHat : Ω → ιXHat) (Y : Ω → ιY) (P : Measure Ω) : ℝ :=
  ∑ x : ιX, ∑ xHat : ιXHat, P.real {ω | X ω = x ∧ XHat ω = xHat} *
    discreteKLDivBase2 (fun y ↦ condProbRV Y X P y x) (fun y ↦ condProbRV Y XHat P y xHat)

/-- Definitional unfolding of `expectedTaskDistortionBase2`. -/
lemma expectedTaskDistortionBase2_def [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (X : Ω → ιX) (XHat : Ω → ιXHat) (Y : Ω → ιY) (P : Measure Ω) :
    expectedTaskDistortionBase2 X XHat Y P =
      ∑ x : ιX, ∑ xHat : ιXHat, P.real {ω | X ω = x ∧ XHat ω = xHat} *
        discreteKLDivBase2 (fun y ↦ condProbRV Y X P y x)
          (fun y ↦ condProbRV Y XHat P y xHat) := by
  unfold expectedTaskDistortionBase2; rfl

/-- Change-of-base identity `expectedTaskDistortionBase2 X XHat Y P =
expectedCondKLDiv X XHat Y P / Real.log 2`. -/
theorem expectedTaskDistortionBase2_eq_div_log_two [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    (X : Ω → ιX) (XHat : Ω → ιXHat) (Y : Ω → ιY) (P : Measure Ω) :
    expectedTaskDistortionBase2 X XHat Y P = expectedCondKLDiv X XHat Y P / Real.log 2 := by
  rw [expectedTaskDistortionBase2_def, expectedCondKLDiv_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun xHat _ ↦ ?_
  rw [discreteKLDivBase2_eq_div_log_two, mul_div_assoc]

/-- Base-2 mutual information $I_2(X; Y) = I(X; Y) / \ln 2$ (in bits) of two random variables
under `P`. -/
def mutualInfoRVBase2 {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (mutualInfoRV X Y P).toReal / Real.log 2

/-- Definitional unfolding of `mutualInfoRVBase2`. -/
lemma mutualInfoRVBase2_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoRVBase2 X Y P = (mutualInfoRV X Y P).toReal / Real.log 2 := by
  unfold mutualInfoRVBase2; rfl

/-- **Lemma 1 (base-2 bit scaling)**: under the Markov chain `Y - X - XHat`,
$D_T^{(2)}(X, \hat{X}) = I_2(X; Y) - I_2(\hat{X}; Y)$. -/
theorem expectedTaskDistortionBase2_eq_sub_mutualInfoBase2
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {X : Ω → ιX} {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkov : IsMarkovTriple Y X XHat P) :
    expectedTaskDistortionBase2 X XHat Y P =
      mutualInfoRVBase2 X Y P - mutualInfoRVBase2 XHat Y P := by
  rw [expectedTaskDistortionBase2_eq_div_log_two, mutualInfoRVBase2_def, mutualInfoRVBase2_def,
    ← sub_div, taskDistortionRV_eq_sub_mutualInfo hX hXHat hY hmarkov]

/-- Nonnegativity of `expectedTaskDistortionBase2` under `Y - X - XHat`. -/
theorem expectedTaskDistortionBase2_nonneg
    [Fintype ιX] [Fintype ιXHat] [Fintype ιY]
    [MeasurableSpace ιX] [MeasurableSingletonClass ιX]
    [MeasurableSpace ιXHat] [MeasurableSingletonClass ιXHat]
    [MeasurableSpace ιY] [MeasurableSingletonClass ιY]
    {X : Ω → ιX} {XHat : Ω → ιXHat} {Y : Ω → ιY} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hXHat : AEMeasurable XHat P) (hY : AEMeasurable Y P)
    (hmarkov : IsMarkovTriple Y X XHat P) :
    0 ≤ expectedTaskDistortionBase2 X XHat Y P := by
  rw [expectedTaskDistortionBase2_eq_div_log_two]
  exact div_nonneg (taskDistortionRV_nonneg hX hXHat hY hmarkov) (Real.log_nonneg one_le_two)

end Lemma1Base2

section NonVacuityWitness

private def lemma1WitnessMeasure : Measure (Fin 3 → Bool) :=
  (2⁻¹ : ℝ≥0) • Measure.dirac ![false, false, false] +
    (4⁻¹ : ℝ≥0) • Measure.dirac ![true, true, false] +
    (4⁻¹ : ℝ≥0) • Measure.dirac ![true, true, true]

private lemma smul_dirac_apply {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (c : ℝ≥0) (a : α) (S : Set α) [Decidable (a ∈ S)] :
    ((c • Measure.dirac a) S).toReal = if a ∈ S then (c : ℝ) else 0 := by
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

private lemma isProbabilityMeasure_lemma1Witness :
    IsProbabilityMeasure lemma1WitnessMeasure := by
  refine ⟨?_⟩
  simp only [lemma1WitnessMeasure, FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ,
    ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_one]
  congr 1
  norm_num

private lemma lemma1WitnessMeasure_real (S : Set (Fin 3 → Bool)) [DecidablePred (· ∈ S)] :
    lemma1WitnessMeasure.real S =
      (if ![false, false, false] ∈ S then (2⁻¹ : ℝ) else 0) +
      (if ![true, true, false] ∈ S then (4⁻¹ : ℝ) else 0) +
      (if ![true, true, true] ∈ S then (4⁻¹ : ℝ) else 0) := by
  rw [Measure.real, lemma1WitnessMeasure]
  simp only [FunLike.coe_add, Pi.add_apply]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
      (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    smul_dirac_apply, smul_dirac_apply, smul_dirac_apply]
  norm_num

/-- **Non-vacuity witness on `Fin 3 → Bool` for Lemma 1**: an asymmetric Z-channel joint law on
`(Y, X, XHat)` with `Y = X ~ Bernoulli(1/2)` and `P(XHat = true | X = true) = 1/2`,
`P(XHat = false | X = false) = 1` satisfies `IsMarkovTriple Y X XHat P`,
`expectedCondKLDiv X XHat Y P = (mutualInfoRV X Y P).toReal - (mutualInfoRV XHat Y P).toReal`,
`0 < expectedCondKLDiv X XHat Y P`, and `0 < (mutualInfoRV XHat Y P).toReal`. -/
theorem exists_bool_lemma1_witness :
    ∃ (P : Measure (Fin 3 → Bool)) (X XHat Y : (Fin 3 → Bool) → Bool),
      IsProbabilityMeasure P ∧ Measurable X ∧ Measurable XHat ∧ Measurable Y ∧
        IsMarkovTriple Y X XHat P ∧
        expectedCondKLDiv X XHat Y P =
          (mutualInfoRV X Y P).toReal - (mutualInfoRV XHat Y P).toReal ∧
        0 < expectedCondKLDiv X XHat Y P ∧
        0 < (mutualInfoRV XHat Y P).toReal := by
  have : IsProbabilityMeasure lemma1WitnessMeasure := isProbabilityMeasure_lemma1Witness
  let Y : (Fin 3 → Bool) → Bool := fun ω ↦ ω 0
  let X : (Fin 3 → Bool) → Bool := fun ω ↦ ω 1
  let XHat : (Fin 3 → Bool) → Bool := fun ω ↦ ω 2
  have hY : Measurable Y := measurable_pi_apply 0
  have hX : Measurable X := measurable_pi_apply 1
  have hXHat : Measurable XHat := measurable_pi_apply 2
  have hmarkov : IsMarkovTriple Y X XHat lemma1WitnessMeasure := by
    rw [isMarkovTriple_iff]
    intro y x xHat
    simp only [lemma1WitnessMeasure_real, Set.mem_ofPred_eq, Y, X, XHat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases y <;> cases x <;> cases xHat <;> norm_num
  have hdt_val : expectedCondKLDiv X XHat Y lemma1WitnessMeasure =
      (1 / 2 : ℝ) * Real.log (3 / 2) + (1 / 4 : ℝ) * Real.log 3 := by
    rw [expectedCondKLDiv_def]
    simp_rw [discreteKLDiv_eq_sum, condProbRV_def, Fintype.sum_bool, lemma1WitnessMeasure_real]
    simp only [Set.mem_ofPred_eq, Y, X, XHat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
    ring
  have hdt_pos : 0 < expectedCondKLDiv X XHat Y lemma1WitnessMeasure := by
    rw [hdt_val]
    have hlog1 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    positivity
  have hmi_pos : 0 < (mutualInfoRV XHat Y lemma1WitnessMeasure).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) (mutualInfoRV_ne_top_of_fintype _ _ _)
    have hind : XHat ⟂ᵢ[lemma1WitnessMeasure] Y :=
      (mutualInfoRV_eq_zero_iff_indepFun hXHat.aemeasurable hY.aemeasurable).1 h0
    have hprod := indepFun_iff_measure_inter_preimage_eq_mul.1 hind
      {true} {false} (measurableSet_singleton true) (measurableSet_singleton false)
    have hreal := congrArg ENNReal.toReal hprod
    rw [ENNReal.toReal_mul] at hreal
    have h1 : XHat ⁻¹' {true} ∩ Y ⁻¹' {false} =
        {ω : Fin 3 → Bool | ω 2 = true ∧ ω 0 = false} := rfl
    have h2 : XHat ⁻¹' {true} = {ω : Fin 3 → Bool | ω 2 = true} := rfl
    have h3 : Y ⁻¹' {false} = {ω : Fin 3 → Bool | ω 0 = false} := rfl
    change lemma1WitnessMeasure.real (XHat ⁻¹' {true} ∩ Y ⁻¹' {false}) =
      lemma1WitnessMeasure.real (XHat ⁻¹' {true}) *
        lemma1WitnessMeasure.real (Y ⁻¹' {false}) at hreal
    rw [h1, h2, h3, lemma1WitnessMeasure_real, lemma1WitnessMeasure_real,
      lemma1WitnessMeasure_real] at hreal
    simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_two] at hreal
    norm_num at hreal
  exact ⟨lemma1WitnessMeasure, X, XHat, Y, isProbabilityMeasure_lemma1Witness, hX, hXHat, hY,
    hmarkov, taskDistortionRV_eq_sub_mutualInfo hX.aemeasurable hXHat.aemeasurable
      hY.aemeasurable hmarkov, hdt_pos, hmi_pos⟩

end NonVacuityWitness

end Papers.arxiv_2201_10929

end
