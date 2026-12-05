module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington,
   "Boundedness and compactness of weighted composition operators and monomial operators",
   arXiv:2212.02172, https://arxiv.org/abs/2212.02172, DOI:
   https://doi.org/10.1007/s00013-023-01909-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HalfPlaneCarleson.VanishingCarleson
public import Papers.arxiv_2212_02172.MonomialSpace

import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint

/-!
# Weighted Composition Operators, Carleson Boundedness, and Vanishing-Carleson Compactness

Formalizes the Carleson-measure boundedness characterization and vanishing-Carleson compactness
characterization of weighted composition operators $W_{h, \varphi}$ on $\mathcal{H}^2(\mathbb{C}_+)$
and Agler–McCarthy monomial operators on $L^2(0, 1)$, the unweighted composition operator
criterion, Matache's non-compactness theorem, and the small-square vanishing counterexample on the
right half-plane in Chalendar and Partington, *Boundedness and compactness of weighted composition
operators and monomial operators* (`arXiv:2212.02172v1`), Section 2 (`main.tex` lines 204–255,
290–293, 310–363) under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02172

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### 1. Weighted Composition Pushforward Measure and Change of Variables -/

/-- Weighted composition pushforward measure $\mu_{h, \varphi}$ on $\mathbb{C}$, defined by pushing
forward the weighted imaginary-axis Lebesgue measure $|h(i\omega)|^2\,d\omega$ along
$\omega \mapsto \varphi(i\omega)$. -/
def weightedCompMeasure (h φ : ℂ → ℂ) : Measure ℂ :=
  Measure.map (fun ω : ℝ ↦ φ (I * (ω : ℂ)))
    (volume.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)))

/-- Definitional formula for `weightedCompMeasure`. -/
theorem weightedCompMeasure_def (h φ : ℂ → ℂ) :
    weightedCompMeasure h φ =
      Measure.map (fun ω : ℝ ↦ φ (I * (ω : ℂ)))
        (volume.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2))) := by rfl

/-- Almost-everywhere boundary congruence for `weightedCompMeasure`. -/
theorem weightedCompMeasure_congr_ae {h₁ φ₁ h₂ φ₂ : ℂ → ℂ}
    (hh : ∀ᵐ ω : ℝ, h₁ (I * (ω : ℂ)) = h₂ (I * (ω : ℂ)))
    (hφ : ∀ᵐ ω : ℝ, φ₁ (I * (ω : ℂ)) = φ₂ (I * (ω : ℂ))) :
    weightedCompMeasure h₁ φ₁ = weightedCompMeasure h₂ φ₂ := by
  have hd : volume.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (‖h₁ (I * (ω : ℂ))‖ ^ 2)) =
      volume.withDensity (fun ω : ℝ ↦ ENNReal.ofReal (‖h₂ (I * (ω : ℂ))‖ ^ 2)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hh] with ω hω
    simp only [hω]
  rw [weightedCompMeasure_def, weightedCompMeasure_def, hd]
  exact Measure.map_congr (withDensity_absolutelyContinuous _ _ hφ)

/-- Borel set evaluation of `weightedCompMeasure` under a.e.-measurability of the boundary map
$\omega \mapsto \varphi(i\omega)$. -/
theorem weightedCompMeasure_apply_of_aemeasurable (h : ℂ → ℂ) {φ : ℂ → ℂ}
    (hφ : AEMeasurable (fun ω : ℝ ↦ φ (I * (ω : ℂ))) volume) {E : Set ℂ}
    (hE : MeasurableSet E) :
    weightedCompMeasure h φ E =
      ∫⁻ ω in {ω : ℝ | φ (I * (ω : ℂ)) ∈ E}, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) := by
  let f : ℝ → ℂ := fun ω ↦ φ (I * (ω : ℂ))
  let w : ℝ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)
  let f₀ : ℝ → ℂ := hφ.mk f
  have hf₀ : Measurable f₀ := hφ.measurable_mk
  have hae : f =ᵐ[volume] f₀ := hφ.ae_eq_mk
  have hmap : Measure.map f (volume.withDensity w) = Measure.map f₀ (volume.withDensity w) :=
    Measure.map_congr (withDensity_absolutelyContinuous _ _ hae)
  have hset : (f₀ ⁻¹' E : Set ℝ) =ᵐ[volume] {ω : ℝ | f ω ∈ E} := by
    filter_upwards [hae] with ω hω
    exact ⟨fun hm ↦ by simpa [hω] using hm, fun hm ↦ by simpa [← hω] using hm⟩
  rw [weightedCompMeasure_def]
  change Measure.map f (volume.withDensity w) E = ∫⁻ ω in {ω : ℝ | f ω ∈ E}, w ω
  rw [hmap, Measure.map_apply hf₀ hE, withDensity_apply w (hf₀ hE), setLIntegral_congr hset]

/-- Borel set evaluation formula $\mu_{h, \varphi}(E) = \int_{\{\omega : \varphi(i\omega) \in E\}}
|h(i\omega)|^2\,d\omega$ for a half-plane composition symbol $\varphi$. -/
theorem weightedCompMeasure_apply (h : ℂ → ℂ) {φ : ℂ → ℂ} (hφ : IsHalfPlaneCompositionSymbol φ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    weightedCompMeasure h φ E =
      ∫⁻ ω in {ω : ℝ | φ (I * (ω : ℂ)) ∈ E}, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) :=
  weightedCompMeasure_apply_of_aemeasurable h hφ.aestronglyMeasurable_boundary.aemeasurable hE

/-- For a half-plane composition symbol $\varphi$, $\mu_{h, \varphi}$ vanishes outside
$\overline{\mathbb{C}_+}$. -/
theorem weightedCompMeasure_compl_closedRightHalfPlane (h : ℂ → ℂ) {φ : ℂ → ℂ}
    (hφ : IsHalfPlaneCompositionSymbol φ) :
    weightedCompMeasure h φ closedRightHalfPlaneᶜ = 0 := by
  rw [weightedCompMeasure_apply h hφ isClosed_closedRightHalfPlane.measurableSet.compl]
  have hnull : volume {ω : ℝ | φ (I * (ω : ℂ)) ∈ closedRightHalfPlaneᶜ} = 0 :=
    ae_iff.mp hφ.ae_mem_closedRightHalfPlane
  exact setLIntegral_measure_zero _ _ hnull

/-- Nonnegative Borel change-of-variables identity for `weightedCompMeasure` under
a.e.-measurability on the imaginary axis. -/
theorem lintegral_weightedCompMeasure_of_aemeasurable {h φ : ℂ → ℂ}
    (hh : AEStronglyMeasurable (fun ω : ℝ ↦ h (I * (ω : ℂ))) volume)
    (hφ : AEMeasurable (fun ω : ℝ ↦ φ (I * (ω : ℂ))) volume)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : ℂ, g z ∂weightedCompMeasure h φ =
      ∫⁻ ω : ℝ, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) * g (φ (I * (ω : ℂ))) := by
  let f : ℝ → ℂ := fun ω ↦ φ (I * (ω : ℂ))
  let w : ℝ → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2)
  let f₀ : ℝ → ℂ := hφ.mk f
  have hf₀ : Measurable f₀ := hφ.measurable_mk
  have hae : f =ᵐ[volume] f₀ := hφ.ae_eq_mk
  have hw : AEMeasurable w volume := (hh.norm.pow 2).aemeasurable.ennreal_ofReal
  have hmap : Measure.map f (volume.withDensity w) = Measure.map f₀ (volume.withDensity w) :=
    Measure.map_congr (withDensity_absolutelyContinuous _ _ hae)
  rw [weightedCompMeasure_def]
  change ∫⁻ z : ℂ, g z ∂Measure.map f (volume.withDensity w) = ∫⁻ ω : ℝ, w ω * g (f ω)
  rw [hmap, lintegral_map hg hf₀,
    lintegral_withDensity_eq_lintegral_mul₀ hw (g := fun a ↦ g (f₀ a)) (hg.comp hf₀).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with ω hω
  simp only [Pi.mul_apply, hω]

/-- Nonnegative Borel change-of-variables identity
$\int_{\mathbb{C}} g(z)\,d\mu_{h, \varphi}(z) = \int_{-\infty}^\infty |h(i\omega)|^2
g(\varphi(i\omega))\,d\omega$. -/
theorem lintegral_weightedCompMeasure {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : ℂ, g z ∂weightedCompMeasure h φ =
      ∫⁻ ω : ℝ, ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) * g (φ (I * (ω : ℂ))) :=
  lintegral_weightedCompMeasure_of_aemeasurable hh.aestronglyMeasurable_boundary
    hφ.aestronglyMeasurable_boundary.aemeasurable hg

private lemma aestronglyMeasurable_weightedComp_boundary {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) (hφ : IsHalfPlaneCompositionSymbol φ)
    (F : HalfPlaneH2Space) :
    AEStronglyMeasurable
      (fun ω : ℝ ↦ h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ))))
      volume :=
  hh.aestronglyMeasurable_boundary.mul
    (((HalfPlaneH2Space.measurable_canonicalExt F).comp_aemeasurable
      hφ.aestronglyMeasurable_boundary.aemeasurable).aestronglyMeasurable)

private lemma lintegral_norm_sq_weightedCompMeasure {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) (hφ : IsHalfPlaneCompositionSymbol φ)
    (F : HalfPlaneH2Space) :
    ∫⁻ z : ℂ, ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt F z‖ ^ 2)
        ∂weightedCompMeasure h φ =
      ∫⁻ ω : ℝ, ENNReal.ofReal
        (‖h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ)))‖ ^ 2) := by
  have hg : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt F z‖ ^ 2)) :=
    ((HalfPlaneH2Space.measurable_canonicalExt F).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_weightedCompMeasure hh hφ hg]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), norm_mul, mul_pow]

/-- Square-integrability of $\omega \mapsto h(i\omega)\,\widetilde{F}(\varphi(i\omega))$ on
$\mathbb{R}$ when $\mu_{h, \varphi}$ is a half-plane Carleson measure. -/
theorem integrable_weightedComp_boundary_sq {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    Integrable
      (fun ω : ℝ ↦ ‖h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ)))‖ ^ 2)
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun ω : ℝ ↦ ‖h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ)))‖ ^ 2)
      volume :=
    (aestronglyMeasurable_weightedComp_boundary hh hφ F).norm.pow 2
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ← lintegral_norm_sq_weightedCompMeasure hh hφ F]
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).mp
    (HalfPlaneH2Space.integrable_canonicalExt_sq_of_isHalfPlaneCarlesonMeasure hμ F).2

/-- Bochner $L^2$ change-of-variables identity
$\int_{\mathbb{C}} \|\widetilde{F}(z)\|^2\,d\mu_{h, \varphi}(z) = \int_{-\infty}^\infty
\|h(i\omega)\,\widetilde{F}(\varphi(i\omega))\|^2\,d\omega$. -/
theorem integral_norm_sq_weightedCompMeasure {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    ∫ z : ℂ, ‖HalfPlaneH2Space.canonicalExt F z‖ ^ 2 ∂weightedCompMeasure h φ =
      ∫ ω : ℝ, ‖h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ)))‖ ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (HalfPlaneH2Space.integrable_canonicalExt_sq_of_isHalfPlaneCarlesonMeasure hμ F).1,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_weightedComp_boundary_sq hh hφ hμ F).1,
    lintegral_norm_sq_weightedCompMeasure hh hφ F]

/-! ### 2. Boundedness of Weighted Composition Operators and Monomial Operators -/

private lemma ae_weightedComp_eq_of_ae_weightedCompMeasure {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) (hφ : IsHalfPlaneCompositionSymbol φ)
    {P Q : ℂ → ℂ} (hP : Measurable P) (hQ : Measurable Q)
    (hae : P =ᵐ[weightedCompMeasure h φ] Q) :
    ∀ᵐ ω : ℝ, h (I * (ω : ℂ)) * P (φ (I * (ω : ℂ))) =
      h (I * (ω : ℂ)) * Q (φ (I * (ω : ℂ))) := by
  let N : Set ℂ := (fun z : ℂ ↦ P z - Q z) ⁻¹' {(0 : ℂ)}ᶜ
  have hN_meas : MeasurableSet N := (hP.sub hQ) (measurableSet_singleton 0).compl
  have hN_null : weightedCompMeasure h φ N = 0 := by
    have h0 : weightedCompMeasure h φ {z : ℂ | P z ≠ Q z} = 0 := ae_iff.mp hae
    refine measure_mono_null (fun z hz ↦ ?_) h0
    exact sub_ne_zero.mp hz
  have hlint : ∫⁻ ω : ℝ,
      ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) * N.indicator 1 (φ (I * (ω : ℂ))) = 0 := by
    rw [← lintegral_weightedCompMeasure hh hφ (measurable_one.indicator hN_meas),
      lintegral_indicator_one hN_meas]
    exact hN_null
  have hae_prod : AEMeasurable
      (fun ω : ℝ ↦ ENNReal.ofReal (‖h (I * (ω : ℂ))‖ ^ 2) * N.indicator 1 (φ (I * (ω : ℂ))))
      volume :=
    (hh.aestronglyMeasurable_boundary.norm.pow 2).aemeasurable.ennreal_ofReal.mul
      ((measurable_one.indicator hN_meas).comp_aemeasurable
        hφ.aestronglyMeasurable_boundary.aemeasurable)
  filter_upwards [(lintegral_eq_zero_iff' hae_prod).mp hlint] with ω hω
  by_cases hm : φ (I * (ω : ℂ)) ∈ N
  · dsimp only [Pi.zero_apply] at hω
    rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hω
    have hh0 : h (I * (ω : ℂ)) = 0 := by
      have hle : ‖h (I * (ω : ℂ))‖ = 0 :=
        le_antisymm (by nlinarith [norm_nonneg (h (I * (ω : ℂ)))]) (norm_nonneg _)
      exact norm_eq_zero.mp hle
    rw [hh0, zero_mul, zero_mul]
  · have hPQ : P (φ (I * (ω : ℂ))) = Q (φ (I * (ω : ℂ))) := by
      by_contra hne
      exact hm (sub_ne_zero.mpr hne)
    rw [hPQ]

/-- Boundary `L²(iℝ)` membership of `s ↦ h s * canonicalExt F (φ s)` under a half-plane
Carleson pushforward measure `weightedCompMeasure h φ`. -/
theorem memLp_weightedComp_imagAxisMeasure {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    MemLp (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt F (φ s)) 2 imagAxisMeasure := by
  let u : ℝ → ℂ := fun ω ↦ h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ)))
  have hu : AEStronglyMeasurable u volume := aestronglyMeasurable_weightedComp_boundary hh hφ F
  have hsm : StronglyMeasurable (fun s : ℂ ↦ (hu.mk u) s.im) :=
    hu.stronglyMeasurable_mk.comp_measurable Complex.measurable_im
  have hae_eq : (fun s : ℂ ↦ (hu.mk u) s.im) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt F (φ s) := by
    rw [ae_imagAxisMeasure_iff]
    filter_upwards [hu.ae_eq_mk] with ω hω
    have him : (I * (ω : ℂ)).im = ω := by simp
    rw [him, ← hω]
  have hmeas : AEStronglyMeasurable
      (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt F (φ s)) imagAxisMeasure :=
    hsm.aestronglyMeasurable.congr hae_eq
  rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_imagAxisMeasure_iff]
  exact integrable_weightedComp_boundary_sq hh hφ hμ F

private lemma integral_norm_sq_Lp_eq_local {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (f : Lp ℂ 2 μ) : ∫ a : α, ‖f a‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have h := L2.inner_def (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K, show (fun a : α ↦ ⟪f a, f a⟫_ℂ) =
      fun a : α ↦ ((‖f a‖ ^ 2 : ℝ) : ℂ) by ext a; simp [inner_self_eq_norm_sq_to_K],
    integral_complex_ofReal] at h
  simpa [← Complex.ofReal_pow] using congrArg Complex.re h.symm

private def weightedCompImagLinearMap {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) :
    HalfPlaneH2Space →ₗ[ℂ] Lp ℂ 2 imagAxisMeasure where
  toFun F := (memLp_weightedComp_imagAxisMeasure hh hφ hμ F).toLp
    (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt F (φ s))
  map_add' F G := by
    rw [Lp.ext_iff]
    have hadd_ae := ae_weightedComp_eq_of_ae_weightedCompMeasure hh hφ
      (HalfPlaneH2Space.measurable_canonicalExt (F + G))
      ((HalfPlaneH2Space.measurable_canonicalExt F).add
        (HalfPlaneH2Space.measurable_canonicalExt G))
      (HalfPlaneH2Space.canonicalExt_add_ae_of_isHalfPlaneCarlesonMeasure hμ F G)
    have hadd_im :
        (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt (F + G) (φ s)) =ᵐ[imagAxisMeasure]
          fun s : ℂ ↦ h s * (HalfPlaneH2Space.canonicalExt F +
            HalfPlaneH2Space.canonicalExt G) (φ s) :=
      ae_imagAxisMeasure_iff.mpr hadd_ae
    filter_upwards [(memLp_weightedComp_imagAxisMeasure hh hφ hμ (F + G)).coeFn_toLp,
      Lp.coeFn_add ((memLp_weightedComp_imagAxisMeasure hh hφ hμ F).toLp _)
        ((memLp_weightedComp_imagAxisMeasure hh hφ hμ G).toLp _),
      (memLp_weightedComp_imagAxisMeasure hh hφ hμ F).coeFn_toLp,
      (memLp_weightedComp_imagAxisMeasure hh hφ hμ G).coeFn_toLp,
      hadd_im] with s hFG hsum hF hG heq
    rw [hFG, hsum, Pi.add_apply, hF, hG, heq, Pi.add_apply, mul_add]
  map_smul' c F := by
    rw [Lp.ext_iff]
    have hsmul_ae := ae_weightedComp_eq_of_ae_weightedCompMeasure hh hφ
      (HalfPlaneH2Space.measurable_canonicalExt (c • F))
      ((HalfPlaneH2Space.measurable_canonicalExt F).const_mul c)
      (HalfPlaneH2Space.canonicalExt_smul_ae_of_isHalfPlaneCarlesonMeasure hμ c F)
    have hsmul_im :
        (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt (c • F) (φ s)) =ᵐ[imagAxisMeasure]
          fun s : ℂ ↦ h s * (c * HalfPlaneH2Space.canonicalExt F (φ s)) :=
      ae_imagAxisMeasure_iff.mpr hsmul_ae
    filter_upwards [(memLp_weightedComp_imagAxisMeasure hh hφ hμ (c • F)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_weightedComp_imagAxisMeasure hh hφ hμ F).toLp _),
      (memLp_weightedComp_imagAxisMeasure hh hφ hμ F).coeFn_toLp,
      hsmul_im] with s hcF hsmul hF heq
    rw [RingHom.id_apply, hcF, hsmul, Pi.smul_apply, hF, heq, smul_eq_mul]
    ring

private lemma norm_weightedCompImagLinearMap_sq {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    ‖weightedCompImagLinearMap hh hφ hμ F‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ‖HalfPlaneH2Space.carlesonEmbedding hμ F‖ ^ 2 := by
  let L := (memLp_weightedComp_imagAxisMeasure hh hφ hμ F).toLp
    (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt F (φ s))
  change ‖L‖ ^ 2 = (2 * Real.pi)⁻¹ * ‖HalfPlaneH2Space.carlesonEmbedding hμ F‖ ^ 2
  have hcoe : (fun s : ℂ ↦ ‖L s‖ ^ 2) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ ‖h s * HalfPlaneH2Space.canonicalExt F (φ s)‖ ^ 2 :=
    (memLp_weightedComp_imagAxisMeasure hh hφ hμ F).coeFn_toLp.mono fun _ hs ↦ by
      dsimp only [L]
      rw [hs]
  rw [← integral_norm_sq_Lp_eq_local L, integral_congr_ae hcoe,
    integral_imagAxisMeasure_eq, smul_eq_mul,
    ← integral_norm_sq_weightedCompMeasure hh hφ hμ F,
    ← HalfPlaneH2Space.norm_carlesonEmbedding_sq_eq_integral hμ F]

private def weightedCompImagCLM {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) :
    HalfPlaneH2Space →L[ℂ] Lp ℂ 2 imagAxisMeasure :=
  (weightedCompImagLinearMap hh hφ hμ).mkContinuous
    ((Real.sqrt (2 * Real.pi))⁻¹ * ‖HalfPlaneH2Space.carlesonEmbedding hμ‖) fun F ↦ by
      have hsq : ‖weightedCompImagLinearMap hh hφ hμ F‖ ^ 2 ≤
          ((Real.sqrt (2 * Real.pi))⁻¹ * ‖HalfPlaneH2Space.carlesonEmbedding hμ‖ * ‖F‖) ^ 2 := by
        rw [norm_weightedCompImagLinearMap_sq hh hφ hμ F, mul_pow, mul_pow, inv_pow,
          Real.sq_sqrt (by positivity), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (by positivity))
        have hle := (HalfPlaneH2Space.carlesonEmbedding hμ).le_opNorm F
        nlinarith [norm_nonneg (HalfPlaneH2Space.carlesonEmbedding hμ F)]
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma isInHalfPlaneSmirnov_mul_reproducingKernel_comp' {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) (hφ : IsHalfPlaneCompositionSymbol φ)
    {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    IsInHalfPlaneSmirnov
      (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt
        (HalfPlaneH2Space.reproducingKernel w) (φ s)) := by
  have hw_re : 0 < w.re := mem_openRightHalfPlane_iff.mp hw
  have hg : IsInHalfPlaneSmirnov (fun s : ℂ ↦ h s / (φ s + 1)) :=
    hh.div_add_one hφ.differentiableOn hφ.mapsTo_closedRightHalfPlane
      (fun _ hu hl ↦ hφ.tendsto_boundary hu hl)
  let m : ℂ → ℂ := fun s ↦ (φ s + 1) / (φ s + star w)
  have hden_ne : ∀ z ∈ closedRightHalfPlane, z + star w ≠ 0 := fun z hz h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, star_def, conj_re, zero_re] at this
    linarith [mem_closedRightHalfPlane_iff.mp hz]
  have hm_diff : DifferentiableOn ℂ m openRightHalfPlane :=
    (hφ.differentiableOn.add (differentiableOn_const 1)).div
      (hφ.differentiableOn.add (differentiableOn_const (star w)))
      (fun s hs ↦ hden_ne (φ s) (hφ.mapsTo_closedRightHalfPlane hs))
  have hm_le : ∀ s ∈ openRightHalfPlane, ‖m s‖ ≤ 1 + ‖1 - star w‖ / w.re := fun s hs ↦ by
    have hφs : φ s ∈ closedRightHalfPlane := hφ.mapsTo_closedRightHalfPlane hs
    have hsplit : m s = 1 + (1 - star w) / (φ s + star w) := by
      dsimp only [m]; rw [one_add_div (hden_ne (φ s) hφs)]; congr 1; ring
    have hden_ge : w.re ≤ ‖φ s + star w‖ := by
      calc w.re ≤ (φ s).re + w.re := le_add_of_nonneg_left (mem_closedRightHalfPlane_iff.mp hφs)
        _ = (φ s + star w).re := by simp
        _ ≤ ‖φ s + star w‖ := Complex.re_le_norm _
    rw [hsplit]
    calc ‖1 + (1 - star w) / (φ s + star w)‖
        ≤ 1 + ‖1 - star w‖ / ‖φ s + star w‖ := by
          simpa [norm_div] using norm_add_le (1 : ℂ) ((1 - star w) / (φ s + star w))
      _ ≤ 1 + ‖1 - star w‖ / w.re := by gcongr
  have hm_lim : ∀ u : ℕ → ℝ, (∀ k : ℕ, 0 < u k) → Tendsto u atTop (𝓝 0) →
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        ∀ᵐ ω : ℝ, Tendsto (fun k : ℕ ↦ m ((u (sub k) : ℂ) + I * (ω : ℂ)))
          atTop (𝓝 (m (I * (ω : ℂ)))) := fun u hu_pos hu_lim ↦ by
    obtain ⟨sub, hsub, hae⟩ := hφ.tendsto_boundary hu_pos hu_lim
    refine ⟨sub, hsub, ?_⟩
    filter_upwards [hae, hφ.ae_mem_closedRightHalfPlane] with ω hω hω_mem
    exact (hω.add tendsto_const_nhds).div (hω.add tendsto_const_nhds) (hden_ne _ hω_mem)
  have h1_ne : ∀ z ∈ closedRightHalfPlane, z + 1 ≠ 0 := fun z hz h0 ↦ by
    have := congrArg Complex.re h0
    simp only [add_re, one_re, zero_re] at this; linarith [mem_closedRightHalfPlane_iff.mp hz]
  refine (hg.mul_of_bounded_holomorphic hm_diff hm_le hm_lim).congr_ae (fun s hs ↦ ?_) ?_
  · have hφs := hφ.mapsTo_closedRightHalfPlane hs
    dsimp only [m]
    rw [HalfPlaneH2Space.reproducingKernel_canonicalExt hw hφs, inv_eq_one_div]
    have hne := hden_ne _ hφs; have h1 := h1_ne _ hφs; field_simp [h1, hne]
  · filter_upwards [hφ.ae_mem_closedRightHalfPlane] with ω hω_mem
    dsimp only [m]
    rw [HalfPlaneH2Space.reproducingKernel_canonicalExt hw hω_mem, inv_eq_one_div]
    have hne := hden_ne _ hω_mem; have h1 := h1_ne _ hω_mem; field_simp [h1, hne]

private lemma exists_hardy_weightedComp_reproducingKernel {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    ∃ G : HalfPlaneH2Space,
      (G : Lp ℂ 2 imagAxisMeasure) =
        weightedCompImagCLM hh hφ hμ (HalfPlaneH2Space.reproducingKernel w) ∧
      ∀ s ∈ openRightHalfPlane,
        HalfPlaneH2Space.eval G s =
          h s * HalfPlaneH2Space.eval (HalfPlaneH2Space.reproducingKernel w) (φ s) := by
  let K := HalfPlaneH2Space.reproducingKernel w
  obtain ⟨G, hG_eval, hG_bdry, _⟩ :=
    exists_halfPlaneH2Space_of_isInHalfPlaneSmirnov_of_integrable
      (isInHalfPlaneSmirnov_mul_reproducingKernel_comp' hh hφ hw)
      (integrable_weightedComp_boundary_sq hh hφ hμ K)
  refine ⟨G, ?_, fun s hs ↦ ?_⟩
  · rw [Lp.ext_iff]
    have hcoe : (weightedCompImagCLM hh hφ hμ K : ℂ → ℂ) =ᵐ[imagAxisMeasure]
        fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt K (φ s) :=
      (memLp_weightedComp_imagAxisMeasure hh hφ hμ K).coeFn_toLp
    have hbdry_im : HalfPlaneH2Space.canonicalExt G =ᵐ[imagAxisMeasure]
        fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt K (φ s) :=
      ae_imagAxisMeasure_iff.mpr hG_bdry
    filter_upwards [(HalfPlaneH2Space.canonicalExt_ae_eq_coeLp G).symm, hcoe,
      hbdry_im] with s hsG hsW hbdry
    rw [hsG, hsW, hbdry]
  · rw [hG_eval s hs,
      HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane K (hφ.mapsTo hs)]

private lemma weightedCompImagCLM_mem_halfPlaneH2Space {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    weightedCompImagCLM hh hφ hμ F ∈ HalfPlaneH2Space := by
  have hclosed : IsClosed
      {G : HalfPlaneH2Space | weightedCompImagCLM hh hφ hμ G ∈ HalfPlaneH2Space} :=
    isClosed_halfPlaneH2Space.preimage (weightedCompImagCLM hh hφ hμ).continuous
  have hF_mem : F ∈ (Submodule.span ℂ
      (HalfPlaneH2Space.reproducingKernel '' openRightHalfPlane)).topologicalClosure := by
    rw [HalfPlaneH2Space.topologicalClosure_span_reproducingKernel]; trivial
  refine hclosed.closure_subset_iff.mpr (fun G hG ↦ ?_) hF_mem
  refine Submodule.span_induction
    (p := fun G _ ↦ weightedCompImagCLM hh hφ hμ G ∈ HalfPlaneH2Space) ?_
    (by rw [map_zero]; exact HalfPlaneH2Space.zero_mem)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact HalfPlaneH2Space.add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact HalfPlaneH2Space.smul_mem c hx) hG
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨G_w, hG_eq, _⟩ := exists_hardy_weightedComp_reproducingKernel hh hφ hμ hw
  rw [← hG_eq]
  exact G_w.2

/-- Bounded weighted composition operator $W_{h, \varphi} : \mathcal{H}^2(\mathbb{C}_+) \to
\mathcal{H}^2(\mathbb{C}_+)$ induced by a Smirnov weight $h$, a composition symbol $\varphi$, and a
half-plane Carleson pushforward measure $\mu_{h, \varphi}$. -/
def weightedCompCLM {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) :
    HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space :=
  (weightedCompImagCLM hh hφ hμ).codRestrict HalfPlaneH2Space
    (weightedCompImagCLM_mem_halfPlaneH2Space hh hφ hμ)

/-- Definitional `L²(iℝ)` coercion formula for `weightedCompCLM`. -/
theorem weightedCompCLM_def {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) :
    (fun F ↦ (weightedCompCLM hh hφ hμ F : Lp ℂ 2 imagAxisMeasure)) =
      fun F ↦ (memLp_weightedComp_imagAxisMeasure hh hφ hμ F).toLp
        (fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt F (φ s)) := by
  ext F : 1; simp [weightedCompCLM]; rfl

/-- Almost-everywhere boundary trace formula
$(W_{h, \varphi} F)(i\omega) = h(i\omega)\,\widetilde{F}(\varphi(i\omega))$ on $\mathbb{R}$. -/
theorem weightedCompCLM_canonicalExt_ae {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    ∀ᵐ ω : ℝ, HalfPlaneH2Space.canonicalExt (weightedCompCLM hh hφ hμ F) (I * (ω : ℂ)) =
      h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ))) := by
  have him : HalfPlaneH2Space.canonicalExt (weightedCompCLM hh hφ hμ F) =ᵐ[imagAxisMeasure]
      fun s : ℂ ↦ h s * HalfPlaneH2Space.canonicalExt F (φ s) :=
    (HalfPlaneH2Space.canonicalExt_ae_eq_coeLp (weightedCompCLM hh hφ hμ F)).trans
      (memLp_weightedComp_imagAxisMeasure hh hφ hμ F).coeFn_toLp
  exact ae_imagAxisMeasure_iff.mp him

/-- Interior evaluation formula $(W_{h, \varphi} F)(s) = h(s)\,F(\varphi(s))$ for all
$s \in \mathbb{C}_+$. -/
@[simp]
theorem weightedCompCLM_eval {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space)
    {s : ℂ} (hs : s ∈ openRightHalfPlane) :
    HalfPlaneH2Space.eval (weightedCompCLM hh hφ hμ F) s =
      h s * HalfPlaneH2Space.eval F (φ s) := by
  let L₁ : HalfPlaneH2Space →L[ℂ] ℂ :=
    (HalfPlaneH2Space.evalCLM s).comp (weightedCompCLM hh hφ hμ)
  let L₂ : HalfPlaneH2Space →L[ℂ] ℂ := h s • HalfPlaneH2Space.evalCLM (φ s)
  have hL_eq : L₁ F = L₂ F := by
    have hF_mem : F ∈ (Submodule.span ℂ
        (HalfPlaneH2Space.reproducingKernel '' openRightHalfPlane)).topologicalClosure := by
      rw [HalfPlaneH2Space.topologicalClosure_span_reproducingKernel]; trivial
    refine (isClosed_eq L₁.continuous L₂.continuous).closure_subset_iff.mpr (fun G hG ↦ ?_) hF_mem
    refine Submodule.span_induction (p := fun G _ ↦ L₁ G = L₂ G) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
      (fun a x _ hx ↦ by rw [map_smul, map_smul, hx]) hG
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨G_w, hG_coe, hG_eval⟩ := exists_hardy_weightedComp_reproducingKernel hh hφ hμ hw
    have hG_eq : weightedCompCLM hh hφ hμ (HalfPlaneH2Space.reproducingKernel w) = G_w :=
      Subtype.ext hG_coe.symm
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
      HalfPlaneH2Space.evalCLM_apply hs, HalfPlaneH2Space.evalCLM_apply (hφ.mapsTo hs),
      hG_eq]
    exact hG_eval s hs
  simpa [L₁, L₂, HalfPlaneH2Space.evalCLM_apply hs,
    HalfPlaneH2Space.evalCLM_apply (hφ.mapsTo hs)] using hL_eq

/-- Exact squared-norm identity $\|W_{h, \varphi} F\|_{\mathcal{H}^2}^2 =
(2\pi)^{-1}\,\|J_{\mu_{h, \varphi}} F\|_{L^2(\mu_{h, \varphi})}^2$. -/
theorem norm_weightedCompCLM_sq {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    ‖weightedCompCLM hh hφ hμ F‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ‖HalfPlaneH2Space.carlesonEmbedding hμ F‖ ^ 2 := by
  rw [← Submodule.norm_coe]
  exact norm_weightedCompImagLinearMap_sq hh hφ hμ F

/-- Exact squared-norm integral identity $\|W_{h, \varphi} F\|_{\mathcal{H}^2}^2 =
(2\pi)^{-1} \int_{\mathbb{C}} \|\widetilde{F}(z)\|^2\,d\mu_{h, \varphi}(z)$. -/
theorem norm_weightedCompCLM_sq_eq_integral {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    ‖weightedCompCLM hh hφ hμ F‖ ^ 2 =
      (2 * Real.pi)⁻¹ *
        ∫ z : ℂ, ‖HalfPlaneH2Space.canonicalExt F z‖ ^ 2 ∂weightedCompMeasure h φ := by
  rw [norm_weightedCompCLM_sq hh hφ hμ F,
    HalfPlaneH2Space.norm_carlesonEmbedding_sq_eq_integral hμ F]

/-- Norm identity $\|W_{h, \varphi} F\|_{\mathcal{H}^2} =
(2\pi)^{-1/2}\,\|J_{\mu_{h, \varphi}} F\|_{L^2(\mu_{h, \varphi})}$. -/
theorem norm_weightedCompCLM {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) (F : HalfPlaneH2Space) :
    ‖weightedCompCLM hh hφ hμ F‖ =
      (Real.sqrt (2 * Real.pi))⁻¹ * ‖HalfPlaneH2Space.carlesonEmbedding hμ F‖ := by
  have hsq : ‖weightedCompCLM hh hφ hμ F‖ ^ 2 =
      ((Real.sqrt (2 * Real.pi))⁻¹ * ‖HalfPlaneH2Space.carlesonEmbedding hμ F‖) ^ 2 := by
    rw [norm_weightedCompCLM_sq hh hφ hμ F, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ‖HalfPlaneH2Space.carlesonEmbedding hμ F‖ :=
    by positivity
  nlinarith [norm_nonneg (weightedCompCLM hh hφ hμ F)]

/-- Adjoint action of $W_{h, \varphi}$ on Cauchy reproducing kernels:
$W_{h, \varphi}^* k_w = \overline{h(w)}\,k_{\varphi(w)}$ for $w \in \mathbb{C}_+$. -/
theorem weightedCompCLM_adjoint_reproducingKernel {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) {w : ℂ}
    (hw : w ∈ openRightHalfPlane) :
    (weightedCompCLM hh hφ hμ).adjoint (HalfPlaneH2Space.reproducingKernel w) =
      star (h w) • HalfPlaneH2Space.reproducingKernel (φ w) := by
  refine ext_inner_right ℂ fun F ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, HalfPlaneH2Space.inner_reproducingKernel_left hw,
    weightedCompCLM_eval hh hφ hμ F hw, inner_smul_left, ← Complex.star_def, star_star,
    HalfPlaneH2Space.inner_reproducingKernel_left (hφ.mapsTo hw)]

/-- **Converse Carleson boundedness necessity**: if a bounded linear operator $W$ on
$\mathcal{H}^2(\mathbb{C}_+)$ acts by $(W F)(s) = h(s)\,F(\varphi(s))$ on $\mathbb{C}_+$, then
$\mu_{h, \varphi}$ is a half-plane Carleson measure. -/
theorem isHalfPlaneCarlesonMeasure_of_weightedCompCLM {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ) (W : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space)
    (hW : ∀ F : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
      HalfPlaneH2Space.eval (W F) s = h s * HalfPlaneH2Space.eval F (φ s)) :
    IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) := by
  let K : ℝ≥0 := Real.toNNReal (2 * Real.pi * ‖W‖ ^ 2)
  refine IsHalfPlaneCarlesonMeasureWith.isHalfPlaneCarlesonMeasure (C := (17 / 8 : ℝ≥0) * K)
    (isHalfPlaneCarlesonMeasureWith_iff.mpr
      ⟨weightedCompMeasure_compl_closedRightHalfPlane h hφ, fun t L hL ↦ ?_⟩)
  let w : ℂ := ((2 * L : ℝ) : ℂ) + I * (t : ℂ)
  have hw : w ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; simp [w, hL]
  let F := HalfPlaneH2Space.reproducingKernel w
  have hbdry : ∀ᵐ ω : ℝ, HalfPlaneH2Space.canonicalExt (W F) (I * (ω : ℂ)) =
      h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ))) :=
    (HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt (W F)).ae_eq_boundary_of_eqOn
      (isInHalfPlaneSmirnov_mul_reproducingKernel_comp' hh hφ hw) fun s hs ↦ by
        dsimp only
        rw [HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane _ hs, hW F s hs,
          HalfPlaneH2Space.canonicalExt_of_mem_openRightHalfPlane F (hφ.mapsTo hs)]
  have hlint_F : ∫⁻ z : ℂ, ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt F z‖ ^ 2)
      ∂weightedCompMeasure h φ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (‖F‖ ^ 2) := by
    have hcongr : (fun ω : ℝ ↦ ENNReal.ofReal
        (‖h (I * (ω : ℂ)) * HalfPlaneH2Space.canonicalExt F (φ (I * (ω : ℂ)))‖ ^ 2)) =ᵐ[volume]
        fun ω : ℝ ↦ ENNReal.ofReal
          (‖HalfPlaneH2Space.canonicalExt (W F) (I * (ω : ℂ))‖ ^ 2) :=
      hbdry.mono fun _ hω ↦ by dsimp only; rw [hω]
    rw [lintegral_norm_sq_weightedCompMeasure hh hφ F, lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (HalfPlaneH2Space.integrable_norm_canonicalExt_sq _)
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hsq := HalfPlaneH2Space.norm_sq_eq_integral_canonicalExt (W F)
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi] at hsq
    have hle : ‖W F‖ ^ 2 ≤ (‖W‖ * ‖F‖) ^ 2 := by nlinarith [W.le_opNorm F, norm_nonneg (W F)]
    rw [← hsq, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    rw [mul_pow] at hle
    nlinarith [Real.pi_pos]
  have hnorm_F : ‖F‖ ^ 2 = (4 * L)⁻¹ := by
    rw [HalfPlaneH2Space.norm_reproducingKernel_sq hw]; simp [w]; ring_nf
  have hlower : ∀ s ∈ halfPlaneCarlesonSquare t L,
      ENNReal.ofReal ((17 * L ^ 2)⁻¹) ≤
        ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt F s‖ ^ 2) := fun s hs ↦ by
    rw [HalfPlaneH2Space.reproducingKernel_canonicalExt hw
      (halfPlaneCarlesonSquare_subset_closedRightHalfPlane t L hs),
      norm_inv, inv_pow, Complex.sq_norm]
    rcases mem_halfPlaneCarlesonSquare_iff.mp hs with ⟨hre0, hre2, him1, him2⟩
    have hre : 0 < (s + star w).re ∧ (s + star w).re ≤ 4 * L := by
      simp only [w, add_re, Complex.star_def, conj_re, ofReal_re, mul_re, I_re, ofReal_im,
        zero_mul, sub_zero, I_im, one_mul, add_zero]
      exact ⟨by linarith, by linarith⟩
    have him : |(s + star w).im| ≤ L := by
      simp only [w, add_im, Complex.star_def, conj_im, ofReal_im, mul_im, I_re, ofReal_re,
        zero_mul, I_im, one_mul, add_zero, neg_add_rev, neg_zero]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hnsq_pos : 0 < Complex.normSq (s + star w) := by
      rw [Complex.normSq_apply]; nlinarith [hre.1, sq_nonneg (s + star w).im]
    have hnsq_le : Complex.normSq (s + star w) ≤ 17 * L ^ 2 := by
      rw [Complex.normSq_apply]
      have h2 := pow_le_pow_left₀ (abs_nonneg _) him 2
      rw [sq_abs] at h2
      nlinarith [hre.1, hre.2]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hnsq_pos hnsq_le)
  have hint_lower : ENNReal.ofReal ((17 * L ^ 2)⁻¹) *
      weightedCompMeasure h φ (halfPlaneCarlesonSquare t L) ≤
      (K : ℝ≥0∞) * ENNReal.ofReal ((4 * L)⁻¹) := by
    calc ENNReal.ofReal ((17 * L ^ 2)⁻¹) * weightedCompMeasure h φ (halfPlaneCarlesonSquare t L)
        = ∫⁻ _ in halfPlaneCarlesonSquare t L, ENNReal.ofReal ((17 * L ^ 2)⁻¹)
            ∂weightedCompMeasure h φ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ s in halfPlaneCarlesonSquare t L,
            ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt F s‖ ^ 2)
            ∂weightedCompMeasure h φ :=
          setLIntegral_mono_ae' (measurableSet_halfPlaneCarlesonSquare t L)
            (Filter.Eventually.of_forall hlower)
      _ ≤ ∫⁻ s : ℂ, ENNReal.ofReal (‖HalfPlaneH2Space.canonicalExt F s‖ ^ 2)
            ∂weightedCompMeasure h φ := setLIntegral_le_lintegral _ _
      _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal ((4 * L)⁻¹) := hnorm_F ▸ hlint_F
  have hmul := mul_le_mul_right hint_lower (ENNReal.ofReal (17 * L ^ 2))
  have h17_pos : (0 : ℝ) < 17 * L ^ 2 := by positivity
  rw [← mul_assoc, ← ENNReal.ofReal_mul h17_pos.le, mul_inv_cancel₀ h17_pos.ne',
    ENNReal.ofReal_one, one_mul] at hmul
  calc weightedCompMeasure h φ (halfPlaneCarlesonSquare t L)
      ≤ (K : ℝ≥0∞) * (ENNReal.ofReal (17 * L ^ 2) * ENNReal.ofReal ((4 * L)⁻¹)) :=
        hmul.trans_eq (by ring)
    _ = (K : ℝ≥0∞) * ENNReal.ofReal ((17 / 8 : ℝ) * (2 * L)) := by
        rw [← ENNReal.ofReal_mul h17_pos.le,
          show (17 * L ^ 2) * (4 * L)⁻¹ = (17 / 8 : ℝ) * (2 * L) by field_simp [hL.ne']; ring]
    _ = ((17 / 8 : ℝ≥0) * K : ℝ≥0) * ENNReal.ofReal (2 * L) := by
        rw [ENNReal.ofReal_mul (by norm_num),
          show ENNReal.ofReal (17 / 8 : ℝ) = ((17 / 8 : ℝ≥0) : ℝ≥0∞) by
            rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl,
          ENNReal.coe_mul]
        ring

/-- Uniqueness of the bounded weighted composition operator $W_{h, \varphi}$ on
$\mathcal{H}^2(\mathbb{C}_+)$. -/
theorem eq_weightedCompCLM {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ))
    (W : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space)
    (hW : ∀ F : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
      HalfPlaneH2Space.eval (W F) s = h s * HalfPlaneH2Space.eval F (φ s)) :
    W = weightedCompCLM hh hφ hμ := by
  refine ContinuousLinearMap.ext fun F ↦ HalfPlaneH2Space.ext_eval fun s hs ↦ ?_
  rw [hW F s hs, weightedCompCLM_eval hh hφ hμ F hs]

/-- **Carleson boundedness characterization of $W_{h, \varphi}$**: for a Smirnov weight $h$ and a
half-plane composition symbol $\varphi$, a bounded weighted composition operator $W_{h, \varphi}$ on
$\mathcal{H}^2(\mathbb{C}_+)$ exists if and only if $\mu_{h, \varphi}$ is a half-plane Carleson
measure. -/
theorem exists_weightedCompCLM_iff_isHalfPlaneCarlesonMeasure {h φ : ℂ → ℂ}
    (hh : IsInHalfPlaneSmirnov h) (hφ : IsHalfPlaneCompositionSymbol φ) :
    (∃ W : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space,
      ∀ F : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
        HalfPlaneH2Space.eval (W F) s = h s * HalfPlaneH2Space.eval F (φ s)) ↔
      IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) :=
  ⟨fun ⟨W, hW⟩ ↦ isHalfPlaneCarlesonMeasure_of_weightedCompCLM hh hφ W hW,
    fun hμ ↦ ⟨weightedCompCLM hh hφ hμ, fun F _ hs ↦ weightedCompCLM_eval hh hφ hμ F hs⟩⟩

/-- **Carleson boundedness characterization of monomial operators**: for monomial data `(c, p)` with
$\mathrm{Re}(p_n) > -1/2$ admitting a symbol pair `(h, φ)`, a bounded monomial operator $T$ on
$L^2(0, 1)$ exists if and only if $\mu_{h, \varphi}$ is a half-plane Carleson measure. -/
theorem exists_monomialOperator_iff_isHalfPlaneCarlesonMeasure
    {c p : ℕ → ℂ} (hp : ∀ n : ℕ, -1 / 2 < (p n).re)
    {h φ : ℂ → ℂ} (hpair : IsMonomialSymbolPair c p h φ) :
    (∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
      IsMonomialOperator T c p hp) ↔
      IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) := by
  rcases isMonomialSymbolPair_iff.mp hpair with ⟨hh, hφ, _, _⟩
  exact ⟨fun ⟨T, hT⟩ ↦ isHalfPlaneCarlesonMeasure_of_weightedCompCLM hh hφ (hardyConj T).adjoint
      (fun G _ hs ↦ hardyConj_adjoint_eval_eq_weightedComp hT hpair G hs),
    fun hμ ↦ ⟨unitIntervalConj (weightedCompCLM hh hφ hμ).adjoint,
      isMonomialOperator_unitIntervalConj_adjoint hp hpair
        (fun G _ hs ↦ weightedCompCLM_eval hh hφ hμ G hs)⟩⟩

/-! ### 3. Unweighted Composition Operators on the Right Half-Plane -/

/-- Unweighted composition pushforward measure $\mu_{1, \varphi} = \varphi_* m$ on $\mathbb{C}$. -/
def compMeasure (φ : ℂ → ℂ) : Measure ℂ :=
  weightedCompMeasure (fun _ ↦ 1) φ

/-- Definitional formula for `compMeasure`. -/
theorem compMeasure_def (φ : ℂ → ℂ) :
    compMeasure φ = weightedCompMeasure (fun _ ↦ 1) φ := by rfl

/-- Pushforward representation `compMeasure φ = Measure.map (fun ω ↦ φ (I * ω)) volume`. -/
theorem compMeasure_eq_map (φ : ℂ → ℂ) :
    compMeasure φ = Measure.map (fun ω : ℝ ↦ φ (I * (ω : ℂ))) volume := by
  rw [compMeasure_def, weightedCompMeasure_def]
  have hone : (fun _ : ℝ ↦ ENNReal.ofReal (‖(1 : ℂ)‖ ^ 2)) = 1 := by ext; simp
  rw [hone, withDensity_one]

/-- Borel set evaluation of $\mu_{1, \varphi}$ as one-dimensional Lebesgue preimage measure
$m(\{\omega \in \mathbb{R} : \varphi(i\omega) \in E\})$. -/
theorem weightedCompMeasure_const_one_apply {φ : ℂ → ℂ} (hφ : IsHalfPlaneCompositionSymbol φ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    weightedCompMeasure (fun _ ↦ 1) φ E = volume {ω : ℝ | φ (I * (ω : ℂ)) ∈ E} := by
  rw [← compMeasure_def, compMeasure_eq_map,
    Measure.map_apply_of_aemeasurable hφ.aestronglyMeasurable_boundary.aemeasurable hE]
  rfl

/-- Borel set evaluation of `compMeasure` as
$m(\{\omega \in \mathbb{R} : \varphi(i\omega) \in E\})$. -/
theorem compMeasure_apply {φ : ℂ → ℂ} (hφ : IsHalfPlaneCompositionSymbol φ)
    {E : Set ℂ} (hE : MeasurableSet E) :
    compMeasure φ E = volume {ω : ℝ | φ (I * (ω : ℂ)) ∈ E} :=
  weightedCompMeasure_const_one_apply hφ hE

/-- **Boundedness criterion for unweighted composition operators $C_\varphi = W_{1, \varphi}$**:
$C_\varphi$ is bounded on $\mathcal{H}^2(\mathbb{C}_+)$ if and only if there exists $K \ge 0$ such
that $m(\{\omega \in \mathbb{R} : \varphi(i\omega) \in Q_{t, L}\}) \le 2 K L$ for every Carleson
square $Q_{t, L}$ ($L > 0$). -/
theorem exists_compCLM_iff {φ : ℂ → ℂ} (hφ : IsHalfPlaneCompositionSymbol φ) :
    (∃ C : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space,
      ∀ F : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
        HalfPlaneH2Space.eval (C F) s = HalfPlaneH2Space.eval F (φ s)) ↔
      ∃ K : ℝ≥0, ∀ (t : ℝ) {L : ℝ}, 0 < L →
        volume {ω : ℝ | φ (I * (ω : ℂ)) ∈ halfPlaneCarlesonSquare t L} ≤
          (K : ℝ≥0∞) * ENNReal.ofReal (2 * L) := by
  have heq : (∃ C : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space,
      ∀ F : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
        HalfPlaneH2Space.eval (C F) s = HalfPlaneH2Space.eval F (φ s)) ↔
      (∃ C : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space,
        ∀ F : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
          HalfPlaneH2Space.eval (C F) s = (1 : ℂ) * HalfPlaneH2Space.eval F (φ s)) := by
    simp only [one_mul]
  rw [heq, exists_weightedCompCLM_iff_isHalfPlaneCarlesonMeasure (isInHalfPlaneSmirnov_const 1) hφ,
    isHalfPlaneCarlesonMeasure_iff]
  constructor
  · rintro ⟨K, hK_carl⟩
    rcases isHalfPlaneCarlesonMeasureWith_iff.mp hK_carl with ⟨_, hK⟩
    exact ⟨K, fun t L hL ↦
      weightedCompMeasure_const_one_apply hφ (measurableSet_halfPlaneCarlesonSquare t L) ▸
        hK t hL⟩
  · rintro ⟨K, hK⟩
    refine ⟨K, isHalfPlaneCarlesonMeasureWith_iff.mpr
      ⟨weightedCompMeasure_compl_closedRightHalfPlane (fun _ ↦ 1) hφ, fun t L hL ↦ ?_⟩⟩
    rw [weightedCompMeasure_const_one_apply hφ (measurableSet_halfPlaneCarlesonSquare t L)]
    exact hK t hL

/-! ### 4. Vanishing-Carleson Compactness, Matache's Theorem, and Half-Plane Counterexample -/

/-- **Compactness characterization of $W_{h, \varphi}$**: the bounded weighted composition operator
$W_{h, \varphi}$ is compact on $\mathcal{H}^2(\mathbb{C}_+)$ if and only if $\mu_{h, \varphi}$ is a
vanishing half-plane Carleson measure. -/
theorem isCompactOperator_weightedCompCLM_iff {h φ : ℂ → ℂ} (hh : IsInHalfPlaneSmirnov h)
    (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ)) :
    IsCompactOperator (weightedCompCLM hh hφ hμ) ↔
      IsVanishingHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) := by
  let W := weightedCompCLM hh hφ hμ
  let J := HalfPlaneH2Space.carlesonEmbedding hμ
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := by positivity
  have hdist : ∀ F G : HalfPlaneH2Space, dist (W F) (W G) = c * dist (J F) (J G) := by
    intro F G
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact norm_weightedCompCLM hh hφ hμ (F - G)
  rw [← HalfPlaneH2Space.isCompactOperator_carlesonEmbedding_iff hμ]
  change IsCompactOperator ⇑W.toLinearMap ↔ IsCompactOperator ⇑J.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall W.toLinearMap zero_lt_one,
    isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap zero_lt_one,
    isCompact_iff_totallyBounded_isComplete, isCompact_iff_totallyBounded_isComplete,
    and_iff_left isClosed_closure.isComplete, and_iff_left isClosed_closure.isComplete,
    totallyBounded_closure, totallyBounded_closure]
  change TotallyBounded (⇑W '' closedBall 0 1) ↔ TotallyBounded (⇑J '' closedBall 0 1)
  constructor
  · intro htbW
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
      Metric.finite_approx_of_totallyBounded htbW (c * ε) (mul_pos hc hε)
    choose F hF_mem hF_eq using fun y : t ↦ ht_sub y.2
    have := ht_fin.to_subtype
    refine ⟨Set.range (fun y : t ↦ J (F y)), Set.finite_range _, fun x hx ↦ ?_⟩
    rcases hx with ⟨G, hG_mem, rfl⟩
    obtain ⟨y, hy_mem, hy_dist⟩ := mem_iUnion₂.mp (ht_cov ⟨G, hG_mem, rfl⟩)
    refine mem_iUnion₂.mpr ⟨J (F ⟨y, hy_mem⟩), ⟨⟨y, hy_mem⟩, rfl⟩, ?_⟩
    rw [mem_ball] at hy_dist ⊢
    have hFy : W (F ⟨y, hy_mem⟩) = y := hF_eq ⟨y, hy_mem⟩
    rw [← hFy, hdist G (F ⟨y, hy_mem⟩)] at hy_dist
    exact lt_of_mul_lt_mul_left hy_dist hc.le
  · intro htbJ
    rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
      Metric.finite_approx_of_totallyBounded htbJ (ε / c) (div_pos hε hc)
    choose F hF_mem hF_eq using fun y : t ↦ ht_sub y.2
    have := ht_fin.to_subtype
    refine ⟨Set.range (fun y : t ↦ W (F y)), Set.finite_range _, fun x hx ↦ ?_⟩
    rcases hx with ⟨G, hG_mem, rfl⟩
    obtain ⟨y, hy_mem, hy_dist⟩ := mem_iUnion₂.mp (ht_cov ⟨G, hG_mem, rfl⟩)
    refine mem_iUnion₂.mpr ⟨W (F ⟨y, hy_mem⟩), ⟨⟨y, hy_mem⟩, rfl⟩, ?_⟩
    rw [mem_ball] at hy_dist ⊢
    have hFy : J (F ⟨y, hy_mem⟩) = y := hF_eq ⟨y, hy_mem⟩
    rw [← hFy] at hy_dist
    rw [hdist G (F ⟨y, hy_mem⟩)]
    exact (mul_lt_mul_of_pos_left hy_dist hc).trans_eq (mul_div_cancel₀ ε hc.ne')

private lemma exists_re_comp_le_mul {φ : ℂ → ℂ} (hφ : IsHalfPlaneCompositionSymbol φ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ lam : ℝ, 1 ≤ lam → (φ (lam : ℂ)).re ≤ K₀ * lam := by
  let ψ := rightHalfPlaneCayley 0 1
  let ψ_inv := rightHalfPlaneCayleyInv 0 1
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (analyticOnNhd_rightHalfPlaneCayley 0 1).differentiableOn
  have hψ_maps : MapsTo ψ (ball 0 1) openRightHalfPlane := fun z hz ↦
    mem_openRightHalfPlane_iff.mpr (re_rightHalfPlaneCayley_gt zero_lt_one hz)
  have hψ_inv_diff : DifferentiableOn ℂ ψ_inv openRightHalfPlane := by
    rw [openRightHalfPlane_def]
    exact (analyticOnNhd_rightHalfPlaneCayleyInv zero_lt_one).differentiableOn
  have hψ_inv_maps : MapsTo ψ_inv openRightHalfPlane (ball 0 1) := fun s hs ↦ by
    simpa [mem_ball, dist_zero_right] using
      norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one (mem_openRightHalfPlane_iff.mp hs)
  let g : ℂ → ℂ := fun z ↦ ψ_inv (φ (ψ z))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    hψ_inv_diff.comp (hφ.differentiableOn.comp hψ_diff hψ_maps) (hφ.mapsTo.comp hψ_maps)
  have hg_maps : MapsTo g (ball 0 1) (ball 0 1) :=
    hψ_inv_maps.comp (hφ.mapsTo.comp hψ_maps)
  let a : ℂ := g 0
  have ha : ‖a‖ < 1 := by
    simpa [a, mem_ball, dist_zero_right] using hg_maps (mem_ball_self zero_lt_one)
  have ha_sub : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  refine ⟨4 * (1 + ‖a‖) / (1 - ‖a‖), by positivity, fun lam hlam ↦ ?_⟩
  have hlam_open : (lam : ℂ) ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff, ofReal_re]; linarith
  let z : ℂ := ψ_inv (lam : ℂ)
  let r : ℝ := (lam - 1) / (lam + 1)
  have hz_ball : z ∈ ball (0 : ℂ) 1 := hψ_inv_maps hlam_open
  have hz_norm : ‖z‖ = r := by
    have hz_eq : z = (((1 - lam) / (1 + lam) : ℝ) : ℂ) := by
      dsimp only [z, ψ_inv]
      rw [rightHalfPlaneCayleyInv_apply]
      push_cast
      ring
    rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
    dsimp only [r]; ring
  have hψz : ψ z = (lam : ℂ) :=
    rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
      (add_sub_ne_zero_of_re_gt zero_lt_one (by simp; linarith))
  let w_r : ℂ := g z
  have hw_ball : w_r ∈ ball (0 : ℂ) 1 := hg_maps hz_ball
  have hw_norm : ‖w_r‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw_ball
  have hψw : ψ w_r = φ (lam : ℂ) := by
    dsimp only [w_r, g]
    rw [hψz]
    exact rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
      (add_sub_ne_zero_of_re_gt zero_lt_one
        (by simpa [mem_openRightHalfPlane_iff] using hφ.mapsTo hlam_open))
  have hsp : TauCeti.pseudoHyperbolicExpr w_r a ≤ r := by
    calc TauCeti.pseudoHyperbolicExpr w_r a
        ≤ TauCeti.pseudoHyperbolicExpr z 0 :=
          TauCeti.pseudoHyperbolicExpr_map_le hg_diff hg_maps hz_ball (mem_ball_self zero_lt_one)
      _ = r := by rw [TauCeti.pseudoHyperbolicExpr_zero_right, hz_norm]
  let D : ℝ := ‖(1 : ℂ) - starRingEnd ℂ a * w_r‖
  have hD_ge : 1 - ‖a‖ ≤ D := by
    calc 1 - ‖a‖ ≤ 1 - ‖a‖ * ‖w_r‖ := by nlinarith [norm_nonneg a]
      _ = ‖(1 : ℂ)‖ - ‖starRingEnd ℂ a * w_r‖ := by simp
      _ ≤ D := norm_sub_norm_le 1 _
  have hD_pos : 0 < D := ha_sub.trans_le hD_ge
  have hsub_le : ‖w_r - a‖ ≤ r * D := by
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] at hsp
    exact (div_le_iff₀ hD_pos).mp hsp
  have hsq_id : D ^ 2 - ‖w_r - a‖ ^ 2 = (1 - ‖w_r‖ ^ 2) * (1 - ‖a‖ ^ 2) :=
    TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w_r a
  have hr_nonneg : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hsq_le : ‖w_r - a‖ ^ 2 ≤ r ^ 2 * D ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hsub_le
    nlinarith
  have h1mr2 : 1 / lam ≤ 1 - r ^ 2 := by
    have h1 : 1 - r ^ 2 = 4 * lam / (lam + 1) ^ 2 := by
      dsimp only [r]; field_simp [show lam + 1 ≠ 0 by linarith]; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hw_gap : (1 - ‖a‖) / ((1 + ‖a‖) * lam) ≤ 1 - ‖w_r‖ ^ 2 := by
    have hD2 : (1 - ‖a‖) ^ 2 ≤ D ^ 2 := by nlinarith
    have h1mr2_pos : 0 < 1 - r ^ 2 := (div_pos one_pos (by linarith)).trans_le h1mr2
    have hprod : (1 - r ^ 2) * (1 - ‖a‖) ^ 2 ≤ (1 - ‖w_r‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
      calc (1 - r ^ 2) * (1 - ‖a‖) ^ 2
          ≤ (1 - r ^ 2) * D ^ 2 := mul_le_mul_of_nonneg_left hD2 h1mr2_pos.le
        _ = D ^ 2 - r ^ 2 * D ^ 2 := by ring
        _ ≤ D ^ 2 - ‖w_r - a‖ ^ 2 := by linarith
        _ = (1 - ‖w_r‖ ^ 2) * (1 - ‖a‖ ^ 2) := hsq_id
    have hcancel : (1 - r ^ 2) * (1 - ‖a‖) ≤ (1 - ‖w_r‖ ^ 2) * (1 + ‖a‖) := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hlam_inv : 1 ≤ lam * (1 - r ^ 2) := (div_le_iff₀' (by linarith)).mp h1mr2
    calc 1 - ‖a‖ = 1 * (1 - ‖a‖) := by ring
      _ ≤ (lam * (1 - r ^ 2)) * (1 - ‖a‖) := mul_le_mul_of_nonneg_right hlam_inv ha_sub.le
      _ = ((1 - r ^ 2) * (1 - ‖a‖)) * lam := by ring
      _ ≤ ((1 - ‖w_r‖ ^ 2) * (1 + ‖a‖)) * lam :=
          mul_le_mul_of_nonneg_right hcancel (by linarith)
      _ = (1 - ‖w_r‖ ^ 2) * ((1 + ‖a‖) * lam) := by ring
  have h1w_ge : 1 - ‖w_r‖ ≤ ‖1 + w_r‖ := by
    calc 1 - ‖w_r‖ = ‖(1 : ℂ)‖ - ‖-w_r‖ := by simp
      _ ≤ ‖(1 : ℂ) - (-w_r)‖ := norm_sub_norm_le 1 (-w_r)
      _ = ‖1 + w_r‖ := by ring_nf
  have hre_eq : (φ (lam : ℂ)).re = (1 - ‖w_r‖ ^ 2) / ‖1 + w_r‖ ^ 2 := by
    rw [← hψw, rightHalfPlaneCayley_re (one_add_ne_zero_of_mem_ball hw_ball)]
    ring
  have hre_le : (φ (lam : ℂ)).re ≤ 4 / (1 - ‖w_r‖ ^ 2) := by
    rw [hre_eq]
    have hw_sub : 0 < 1 - ‖w_r‖ := sub_pos.mpr hw_norm
    have h1w_pos : 0 < ‖1 + w_r‖ := hw_sub.trans_le h1w_ge
    calc (1 - ‖w_r‖ ^ 2) / ‖1 + w_r‖ ^ 2
        ≤ (1 - ‖w_r‖ ^ 2) / (1 - ‖w_r‖) ^ 2 := by
          refine div_le_div_of_nonneg_left (by nlinarith [norm_nonneg w_r]) (by positivity) ?_
          nlinarith
      _ = (1 + ‖w_r‖) ^ 2 / (1 - ‖w_r‖ ^ 2) := by
          field_simp [hw_sub.ne', show 1 - ‖w_r‖ ^ 2 ≠ 0 by nlinarith [norm_nonneg w_r]]
          ring
      _ ≤ 4 / (1 - ‖w_r‖ ^ 2) := by
          refine div_le_div_of_nonneg_right ?_ (by nlinarith [norm_nonneg w_r])
          nlinarith [norm_nonneg w_r]
  calc (φ (lam : ℂ)).re
      ≤ 4 / (1 - ‖w_r‖ ^ 2) := hre_le
    _ ≤ 4 / ((1 - ‖a‖) / ((1 + ‖a‖) * lam)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hw_gap
    _ = 4 * (1 + ‖a‖) / (1 - ‖a‖) * lam := by
        field_simp [ha_sub.ne', show 1 + ‖a‖ ≠ 0 by positivity, show lam ≠ 0 by linarith]

private lemma exists_vanishingCarlesonRegion_finset_lt_local {α : Type*} (s : Finset α)
    (G : α → HalfPlaneH2Space) {η : ℝ} (hη : 0 < η) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ a ∈ s, ∀ w ∈ vanishingCarlesonRegion r,
      ‖⟪HalfPlaneH2Space.normalizedReproducingKernel w, G a⟫_ℂ‖ < η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)⟩
  | @insert a₀ s' _ ih =>
    obtain ⟨r₁, ⟨hr₁0, hr₁1⟩, hb₁⟩ :=
      HalfPlaneH2Space.exists_norm_inner_normalizedReproducingKernel_lt (G a₀) hη
    obtain ⟨r₂, ⟨hr₂0, hr₂1⟩, hb₂⟩ := ih
    let r : ℝ := min r₁ r₂
    have hr0 : 0 < r := lt_min hr₁0 hr₂0
    refine ⟨r, ⟨hr0, (min_le_left _ _).trans_lt hr₁1⟩, fun a ha w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | has'
    · rcases mem_vanishingCarlesonRegion_iff.mp
          (vanishingCarlesonRegion_mono hr0 (min_le_left _ _) hw) with ⟨hw_open, hhor⟩
      exact hb₁ w hw_open hhor
    · exact hb₂ a has' w (vanishingCarlesonRegion_mono hr0 (min_le_right _ _) hw)

/-- **Matache's theorem (operator form)**: no bounded unweighted composition operator $C_\varphi$
on $\mathcal{H}^2(\mathbb{C}_+)$ is compact. -/
theorem not_isCompactOperator_of_eval_eq_comp {φ : ℂ → ℂ} (hφ : IsHalfPlaneCompositionSymbol φ)
    (C : HalfPlaneH2Space →L[ℂ] HalfPlaneH2Space)
    (hC : ∀ F : HalfPlaneH2Space, ∀ s ∈ openRightHalfPlane,
      HalfPlaneH2Space.eval (C F) s = HalfPlaneH2Space.eval F (φ s)) :
    ¬ IsCompactOperator C := by
  classical
  intro hcomp
  have hcomp_adj : IsCompactOperator C.adjoint :=
    ContinuousLinearMap.isCompactOperator_adjoint_iff.mpr hcomp
  obtain ⟨K₀, hK₀_pos, hK₀_bound⟩ := exists_re_comp_le_mul hφ
  let c₀ : ℝ := K₀⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hK₀_pos
  let δ : ℝ := min 1 (c₀ / (4 * (‖C.adjoint‖ + 1)))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K, hK_comp, hCK⟩ := hcomp_adj.image_closedBall_subset_compact 1
  have htb : TotallyBounded (C.adjoint '' closedBall 0 1) := hK_comp.totallyBounded.subset hCK
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := Metric.finite_approx_of_totallyBounded htb δ hδ_pos
  choose F _ hF_eq using fun y : t ↦ ht_sub y.2
  obtain ⟨r₀, ⟨hr₀0, _⟩, hr₀_bound⟩ :=
    exists_vanishingCarlesonRegion_finset_lt_local ht_fin.toFinset
      (fun y : HalfPlaneH2Space ↦ if hy : y ∈ t then C (C.adjoint (F ⟨y, hy⟩)) else 0)
      (by positivity : 0 < c₀ / 4)
  let lam : ℝ := max 1 (1 / r₀ + 1)
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlam_gt : 1 / r₀ < lam := (lt_add_one _).trans_le (le_max_right _ _)
  let w : ℂ := (lam : ℂ)
  have hw_open : w ∈ openRightHalfPlane := by
    rw [mem_openRightHalfPlane_iff]; dsimp [w]; linarith
  have hw_reg : w ∈ vanishingCarlesonRegion r₀ := by
    rw [mem_vanishingCarlesonRegion_iff]
    refine ⟨hw_open, Or.inr ?_⟩
    rw [show ‖w‖ = lam by dsimp [w]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
    exact hlam_gt
  let u := HalfPlaneH2Space.normalizedReproducingKernel w
  have hu_norm : ‖u‖ = 1 := HalfPlaneH2Space.norm_normalizedReproducingKernel hw_open
  obtain ⟨y, hy_mem, hy_dist⟩ :=
    mem_iUnion₂.mp (ht_cov ⟨u, by simp [mem_closedBall, dist_zero_right, hu_norm], rfl⟩)
  let F_y := F ⟨y, hy_mem⟩
  have hdiff_lt : ‖C.adjoint u - C.adjoint F_y‖ < δ := by
    simpa [dist_eq_norm, F_y, hF_eq ⟨y, hy_mem⟩] using hy_dist
  have hinner_lt : ‖⟪u, C (C.adjoint F_y)⟫_ℂ‖ < c₀ / 4 := by
    simpa [hy_mem, F_y] using hr₀_bound y (ht_fin.mem_toFinset.mpr hy_mem) w hw_reg
  have hupper : ‖C.adjoint u‖ ^ 2 < c₀ / 2 := by
    have hsq_eq : ‖C.adjoint u‖ ^ 2 = ‖⟪C.adjoint u, C.adjoint u⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp [Complex.norm_real, ← Complex.ofReal_pow]
    have hsplit : ⟪C.adjoint u, C.adjoint u⟫_ℂ =
        ⟪C.adjoint u, C.adjoint u - C.adjoint F_y⟫_ℂ + ⟪C.adjoint u, C.adjoint F_y⟫_ℂ := by
      rw [← inner_add_right, sub_add_cancel]
    have hterm1 : ‖⟪C.adjoint u, C.adjoint u - C.adjoint F_y⟫_ℂ‖ ≤ c₀ / 4 := by
      have hCu : ‖C.adjoint u‖ ≤ ‖C.adjoint‖ := by simpa [hu_norm] using C.adjoint.le_opNorm u
      calc ‖⟪C.adjoint u, C.adjoint u - C.adjoint F_y⟫_ℂ‖
          ≤ ‖C.adjoint u‖ * ‖C.adjoint u - C.adjoint F_y‖ := norm_inner_le_norm _ _
        _ ≤ (‖C.adjoint‖ + 1) * δ :=
            mul_le_mul (by linarith) hdiff_lt.le (norm_nonneg _) (by positivity)
        _ ≤ (‖C.adjoint‖ + 1) * (c₀ / (4 * (‖C.adjoint‖ + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = c₀ / 4 := by field_simp [show ‖C.adjoint‖ + 1 ≠ 0 by positivity]
    have hterm2 : ‖⟪C.adjoint u, C.adjoint F_y⟫_ℂ‖ < c₀ / 4 := by
      rwa [ContinuousLinearMap.adjoint_inner_left]
    rw [hsq_eq, hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hadj_u : C.adjoint u =
      ((Real.sqrt (2 * lam) : ℝ) : ℂ) • HalfPlaneH2Space.reproducingKernel (φ w) := by
    refine ext_inner_right ℂ fun G ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left,
      HalfPlaneH2Space.inner_normalizedReproducingKernel_left hw_open, hC G w hw_open,
      inner_smul_left, Complex.conj_ofReal,
      HalfPlaneH2Space.inner_reproducingKernel_left (hφ.mapsTo hw_open)]
    simp [w]
  have hlower : c₀ ≤ ‖C.adjoint u‖ ^ 2 := by
    have hφw_re : 0 < (φ w).re := mem_openRightHalfPlane_iff.mp (hφ.mapsTo hw_open)
    rw [hadj_u, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by linarith),
      HalfPlaneH2Space.norm_reproducingKernel_sq (hφ.mapsTo hw_open)]
    calc c₀ = lam / (K₀ * lam) := by
          dsimp [c₀]; field_simp [hK₀_pos.ne', show lam ≠ 0 by linarith]
      _ ≤ lam / (φ w).re := div_le_div_of_nonneg_left (by linarith) hφw_re (hK₀_bound lam hlam1)
      _ = 2 * lam * (2 * (φ w).re)⁻¹ := by field_simp [hφw_re.ne']
  linarith

/-- **Matache's theorem**: for every half-plane composition symbol $\varphi$ inducing a half-plane
Carleson pushforward measure $\mu_{1, \varphi}$, the unweighted composition operator
$C_\varphi = W_{1, \varphi}$ is not compact on $\mathcal{H}^2(\mathbb{C}_+)$. -/
theorem not_isCompactOperator_compCLM {φ : ℂ → ℂ} (hφ : IsHalfPlaneCompositionSymbol φ)
    (hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure (fun _ ↦ 1) φ)) :
    ¬ IsCompactOperator (weightedCompCLM (isInHalfPlaneSmirnov_const 1) hφ hμ) :=
  not_isCompactOperator_of_eval_eq_comp hφ (weightedCompCLM (isInHalfPlaneSmirnov_const 1) hφ hμ)
    fun F s hs ↦ by rw [weightedCompCLM_eval _ hφ hμ F hs, one_mul]

/-- **Vanishing-Carleson compactness characterization of monomial operators**: for a bounded
monomial operator $T(x^n) = c_n x^{p_n}$ on $L^2(0, 1)$ with symbol pair `(h, φ)`, $T$ is compact
if and only if $\mu_{h, \varphi}$ is a vanishing half-plane Carleson measure. -/
theorem isCompactOperator_monomialOperator_iff
    {T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure}
    {c p : ℕ → ℂ} {hp : ∀ n : ℕ, -1 / 2 < (p n).re} (hT : IsMonomialOperator T c p hp)
    {h φ : ℂ → ℂ} (hpair : IsMonomialSymbolPair c p h φ) :
    IsCompactOperator T ↔ IsVanishingHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) := by
  rcases isMonomialSymbolPair_iff.mp hpair with ⟨hh, hφ, _, _⟩
  have hμ : IsHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) :=
    (exists_monomialOperator_iff_isHalfPlaneCarlesonMeasure hp hpair).mp ⟨T, hT⟩
  have hadj : (hardyConj T).adjoint = weightedCompCLM hh hφ hμ :=
    eq_weightedCompCLM hh hφ hμ (hardyConj T).adjoint
      (fun G _ hs ↦ hardyConj_adjoint_eval_eq_weightedComp hT hpair G hs)
  rw [← isCompactOperator_hardyConj_iff, ← ContinuousLinearMap.isCompactOperator_adjoint_iff,
    hadj, isCompactOperator_weightedCompCLM_iff]

/-- The translation symbol $\varphi(s) = s + 1$ is a half-plane composition symbol. -/
theorem isHalfPlaneCompositionSymbol_add_one :
    IsHalfPlaneCompositionSymbol (fun s : ℂ ↦ s + 1) := by
  have heq : (fun s : ℂ ↦ s + 1) = affineMonomialSymbolPhi 1 1 := by
    ext s; rw [affineMonomialSymbolPhi_apply]; norm_num
  rw [heq, isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff]
  exact ⟨by norm_num, by norm_num, Or.inl zero_lt_one⟩

/-- For $\varphi(s) = s + 1$, every Carleson square $Q_{t, L}$ of side length $2 L < 1$ has zero
pushforward measure $\mu_{1, \varphi}(Q_{t, L}) = 0$, so the disk-style small-square condition
$\mu(Q_I)/|I| \to 0$ as $|I| \to 0$ holds trivially. -/
theorem compMeasure_add_one_carlesonSquare_eq_zero_of_lt (t : ℝ) {L : ℝ} (hL : 2 * L < 1) :
    compMeasure (fun s : ℂ ↦ s + 1) (halfPlaneCarlesonSquare t L) = 0 := by
  rw [compMeasure_apply isHalfPlaneCompositionSymbol_add_one
    (measurableSet_halfPlaneCarlesonSquare t L)]
  have hempty : {ω : ℝ | I * (ω : ℂ) + 1 ∈ halfPlaneCarlesonSquare t L} = ∅ := by
    ext ω
    simp only [mem_empty_iff_false, iff_false]
    intro hm
    rcases mem_halfPlaneCarlesonSquare_iff.mp hm with ⟨_, hre, _, _⟩
    simp only [add_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im, sub_zero, one_re,
      zero_add] at hre
    linarith
  rw [hempty, measure_empty]

/-- For $\varphi(s) = s + 1$, $\mu_{1, \varphi}$ is a half-plane Carleson measure, yet is not a
vanishing half-plane Carleson measure despite vanishing on all Carleson squares with $2 L < 1$. -/
theorem isHalfPlaneCarlesonMeasure_and_not_vanishing_compMeasure_add_one :
    IsHalfPlaneCarlesonMeasure (compMeasure (fun s : ℂ ↦ s + 1)) ∧
      ¬ IsVanishingHalfPlaneCarlesonMeasure (compMeasure (fun s : ℂ ↦ s + 1)) := by
  have hcarl : IsHalfPlaneCarlesonMeasure (compMeasure (fun s : ℂ ↦ s + 1)) := by
    refine IsHalfPlaneCarlesonMeasureWith.isHalfPlaneCarlesonMeasure (C := 1)
      (isHalfPlaneCarlesonMeasureWith_iff.mpr
        ⟨weightedCompMeasure_compl_closedRightHalfPlane (fun _ ↦ 1)
          isHalfPlaneCompositionSymbol_add_one, fun t L hL ↦ ?_⟩)
    rw [compMeasure_apply isHalfPlaneCompositionSymbol_add_one
      (measurableSet_halfPlaneCarlesonSquare t L), ENNReal.coe_one, one_mul]
    have hsub : {ω : ℝ | I * (ω : ℂ) + 1 ∈ halfPlaneCarlesonSquare t L} ⊆ Icc (t - L) (t + L) := by
      intro ω hm
      rcases mem_halfPlaneCarlesonSquare_iff.mp hm with ⟨_, _, him1, him2⟩
      simp only [add_im, mul_im, I_re, ofReal_re, zero_mul, I_im, one_mul, add_zero, one_im]
        at him1 him2
      exact ⟨by linarith, by linarith⟩
    calc volume {ω : ℝ | I * (ω : ℂ) + 1 ∈ halfPlaneCarlesonSquare t L}
        ≤ volume (Icc (t - L) (t + L)) := measure_mono hsub
      _ = ENNReal.ofReal (2 * L) := by rw [Real.volume_Icc]; ring_nf
  refine ⟨hcarl, fun hvan ↦ ?_⟩
  rw [compMeasure_def] at hcarl hvan
  exact not_isCompactOperator_compCLM isHalfPlaneCompositionSymbol_add_one hcarl
    ((isCompactOperator_weightedCompCLM_iff (isInHalfPlaneSmirnov_const 1)
      isHalfPlaneCompositionSymbol_add_one hcarl).mpr hvan)

/-- **Half-plane shift monomial counterexample**: the monomial shift $x^n \mapsto x^{n + 1}$ extends
to a bounded linear operator on $L^2(0, 1)$ that is not compact, even though its associated
measure $\mu_{1, s \mapsto s + 1}$ vanishes on all small Carleson squares ($2 L < 1$). -/
theorem exists_shift_monomialOperator_not_isCompactOperator :
    ∃ T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure,
      (∀ n : ℕ, T (natMonomialLp n) = natMonomialLp (n + 1)) ∧ ¬ IsCompactOperator T := by
  let p : ℕ → ℂ := fun n ↦ ((n : ℂ) + 1)
  have hp : ∀ n : ℕ, -1 / 2 < (p n).re := fun n ↦ by
    simp only [p, add_re, natCast_re, one_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpair : IsMonomialSymbolPair (fun _ ↦ 1) p (fun _ ↦ 1) (fun s : ℂ ↦ s + 1) := by
    rw [isMonomialSymbolPair_iff]
    refine ⟨isInHalfPlaneSmirnov_const 1, isHalfPlaneCompositionSymbol_add_one,
      fun _ ↦ by simp, fun n _ ↦ ?_⟩
    simp only [p, star_add, star_natCast, star_one]
    ring
  have hcarl := isHalfPlaneCarlesonMeasure_and_not_vanishing_compMeasure_add_one
  rw [compMeasure_def] at hcarl
  obtain ⟨T, hT⟩ := (exists_monomialOperator_iff_isHalfPlaneCarlesonMeasure hp hpair).mpr hcarl.1
  refine ⟨T, fun n ↦ ?_, fun hcomp ↦ hcarl.2
    ((isCompactOperator_monomialOperator_iff hT hpair).mp hcomp)⟩
  have hmon : natMonomialLp (n + 1) = monomialLp (p n) (hp n) := by
    rw [natMonomialLp_def]; congr 1; simp [p]
  rw [isMonomialOperator_iff.mp hT n, one_smul, hmon]

/-- Non-vacuity witness: there exists a nonzero compact monomial operator on $L^2(0, 1)$ (rank-one
projection onto $x^{1/2}$ with $c_n = (n + 3/2)^{-1}$, $p_n = 1/2$, $h(s) = (s + 1)^{-1}$, and
$\varphi(s) = 1$). -/
theorem exists_ne_zero_and_isCompactOperator_monomialOperator :
    ∃ (c p : ℕ → ℂ) (hp : ∀ n : ℕ, -1 / 2 < (p n).re)
      (T : Lp ℂ 2 unitIntervalMeasure →L[ℂ] Lp ℂ 2 unitIntervalMeasure),
      T ≠ 0 ∧ IsMonomialOperator T c p hp ∧ IsCompactOperator T := by
  let c : ℕ → ℂ := fun n ↦ ((n : ℂ) + 3 / 2)⁻¹
  let p : ℕ → ℂ := fun _ ↦ 1 / 2
  have hp : ∀ n : ℕ, -1 / 2 < (p n).re := fun _ ↦ by norm_num [p]
  let h : ℂ → ℂ := HalfPlaneH2Space.canonicalExt (HalfPlaneH2Space.reproducingKernel 1)
  let φ : ℂ → ℂ := fun _ ↦ 1
  have h1_open : (1 : ℂ) ∈ openRightHalfPlane := by rw [mem_openRightHalfPlane_iff]; norm_num
  have hφ : IsHalfPlaneCompositionSymbol φ := by
    have heq : φ = affineMonomialSymbolPhi 0 (1 / 2) := by
      ext s; rw [affineMonomialSymbolPhi_apply]; norm_num [φ]
    rw [heq, isHalfPlaneCompositionSymbol_affineMonomialSymbolPhi_iff]
    exact ⟨by norm_num, by norm_num, Or.inr (by norm_num)⟩
  have hh : IsInHalfPlaneSmirnov h :=
    HalfPlaneH2Space.isInHalfPlaneSmirnov_canonicalExt _
  have hpair : IsMonomialSymbolPair c p h φ := by
    rw [isMonomialSymbolPair_iff]
    refine ⟨hh, hφ, fun n ↦ ?_, fun _ _ ↦ by norm_num [φ, p]⟩
    have hn_closed : ((n : ℂ) + 1 / 2) ∈ closedRightHalfPlane :=
      openRightHalfPlane_subset_closedRightHalfPlane
        (by
          rw [mem_openRightHalfPlane_iff]
          simp only [one_div, add_re, natCast_re, inv_re, re_ofNat, normSq_ofNat]
          positivity)
    rw [show h ((n : ℂ) + 1 / 2) = ((n : ℂ) + 1 / 2 + star (1 : ℂ))⁻¹ from
      HalfPlaneH2Space.reproducingKernel_canonicalExt h1_open hn_closed]
    simp only [c, star_one, star_inv₀, star_add, star_natCast, star_div₀,
      show star (3 : ℂ) = 3 by norm_num, show star (2 : ℂ) = 2 by norm_num]
    congr 1; ring
  let a : ℝ≥0 := Real.toNNReal (∫ ω : ℝ, ‖h (I * (ω : ℂ))‖ ^ 2)
  have hle_dirac : weightedCompMeasure h φ ≤ a • Measure.dirac (1 : ℂ) := by
    refine Measure.le_iff.mpr fun E hE ↦ ?_
    rw [weightedCompMeasure_apply h hφ hE, smul_apply,
      Measure.dirac_apply' 1 hE]
    by_cases h1E : (1 : ℂ) ∈ E
    · have huniv : {ω : ℝ | φ (I * (ω : ℂ)) ∈ E} = Set.univ := by ext; simp [φ, h1E]
      rw [huniv, Measure.restrict_univ, Set.indicator_of_mem h1E, Pi.one_apply,
        ENNReal.smul_def, smul_eq_mul, mul_one,
        ← ofReal_integral_eq_lintegral_ofReal
          (HalfPlaneH2Space.integrable_norm_canonicalExt_sq _)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_coe_nnreal,
        Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _)]
    · have hempty : {ω : ℝ | φ (I * (ω : ℂ)) ∈ E} = ∅ := by ext; simp [φ, h1E]
      simp [hempty, h1E]
  have hvan : IsVanishingHalfPlaneCarlesonMeasure (weightedCompMeasure h φ) :=
    ((isVanishingHalfPlaneCarlesonMeasure_dirac_of_mem_openRightHalfPlane h1_open).smul a
      |>.mono_measure hle_dirac)
  obtain ⟨T, hT⟩ := (exists_monomialOperator_iff_isHalfPlaneCarlesonMeasure hp hpair).mpr
    hvan.isHalfPlaneCarlesonMeasure
  refine ⟨c, p, hp, T, ?_, hT, (isCompactOperator_monomialOperator_iff hT hpair).mpr hvan⟩
  intro hT0
  have h0 := isMonomialOperator_iff.mp hT 0
  rw [hT0, zero_apply] at h0
  have hc0 : c 0 ≠ 0 := by dsimp [c]; norm_num
  have hmon_ne : monomialLp (p 0) (hp 0) ≠ 0 := by
    intro hm0
    have hinner := inner_monomialLp (hp 0) (hp 0)
    rw [hm0, inner_zero_left] at hinner
    norm_num [p] at hinner
  exact smul_ne_zero hc0 hmon_ne h0.symm

end Papers.arxiv_2212_02172

end
