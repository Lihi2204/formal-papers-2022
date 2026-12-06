module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohd Younus Bhat, Aamir Hamid Dar, Didar
   Urynbassarova, Altyn Urynbassarova, "Quadratic phase wave packet transform", arXiv:2202.12942
   (v1), https://arxiv.org/abs/2202.12942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12942.QPFT
import PaperLib.Analysis.Fourier.Uncertainty.HeisenbergL2
import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Heisenberg–Pauli–Weyl Uncertainty Inequality in the QPFT Domain

This module formalizes the one-dimensional Heisenberg–Pauli–Weyl second-moment uncertainty
inequality for the quadratic-phase Fourier transform (QPFT) used in Section 4 (`\label{sec 4}`,
`main.tex:606–609`) of `main.tex` (`arXiv:2202.12942v1`),
*"Quadratic phase wave packet transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar
Urynbassarova, and Altyn Urynbassarova, under standard Lean axioms.

## Main declarations

* QPFT Heisenberg–Pauli–Weyl inequality: `lintegral_heisenberg_qpftLIE`, `heisenberg_qpftLIE`,
  `heisenberg_qpftFun_schwartz`.

## Source correspondence

Corresponds to `\eqref{hsb1}` (`main.tex:606–609`) in Section 4 of
`main.tex` (`arXiv:2202.12942v1`).

-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex SchwartzMap

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma inner_sub_zero_one_sq (x : ℝ) : ⟪x - 0, (1 : ℝ)⟫_ℝ ^ 2 = x ^ 2 := by
  rw [sub_zero, RCLike.inner_apply, conj_trivial]; ring

private lemma integrable_mul_unimodular {u f : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) (hf : Integrable f volume) :
    Integrable (fun x ↦ u x * f x) volume :=
  hf.norm.mono' (hu_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul, hu_norm x, one_mul])

private lemma memLp_mul_unimodular {u f : ℝ → ℂ} (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) {p : ℝ≥0∞} (hf : MemLp f p volume) :
    MemLp (fun x ↦ u x * f x) p volume :=
  hf.mono (hu_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ by rw [norm_mul, hu_norm x, one_mul])

private def unimodularMulCLM (u : ℝ → ℂ) (hu_cont : Continuous u) (hu_norm : ∀ x, ‖u x‖ = 1) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.multiplicationOperator
    ((memLp_top_of_bound (μ := volume) hu_cont.aestronglyMeasurable 1
      (.of_forall fun x ↦ (hu_norm x).le)).toLp u)

private lemma coeFn_unimodularMulCLM (u : ℝ → ℂ) (hu_cont : Continuous u)
    (hu_norm : ∀ x, ‖u x‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(unimodularMulCLM u hu_cont hu_norm f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ u x * f x := by
  let uLp : MemLp u ∞ (volume : Measure ℝ) := memLp_top_of_bound (μ := volume)
    hu_cont.aestronglyMeasurable 1 (.of_forall fun x ↦ (hu_norm x).le)
  filter_upwards [Lp.multiplicationOperator_ae (uLp.toLp u) f, uLp.coeFn_toLp] with x h1 h2
  change (⇑(Lp.multiplicationOperator (uLp.toLp u) f) : ℝ → ℂ) x = _
  rw [h1, h2, smul_eq_mul]

private lemma lp2_eq_of_schwartz_integrable
    {T₁ T₂ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ)}
    (h₁ : Continuous T₁) (h₂ : Continuous T₂)
    (heq : ∀ (φ : 𝓢(ℝ, ℂ)) (hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume),
      T₁ (hφ₂.toLp φ) = T₂ (hφ₂.toLp φ)) :
    ∀ f : Lp ℂ 2 (volume : Measure ℝ), T₁ f = T₂ f := by
  intro f
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on (p := fun g ↦ T₁ g = T₂ g) f (isClosed_eq h₁ h₂) fun φ ↦ ?_
  dsimp only [SchwartzMap.toLpCLM_apply]
  have hφ₂ : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have htoLp : φ.toLp 2 (μ := volume) = hφ₂.toLp (φ : ℝ → ℂ) :=
    Lp.ext ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
  rw [htoLp]
  exact heq φ hφ₂

private lemma norm_lp_sq_eq_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℂ 2 ν) : ‖u‖ ^ 2 = ∫ x : α, ‖(u : α → ℂ) x‖ ^ 2 ∂ν := by
  rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))

private lemma ofReal_norm_lp_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℂ 2 ν) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ x : α, ENNReal.ofReal (‖(u : α → ℂ) x‖ ^ 2) ∂ν := by
  rw [norm_lp_sq_eq_integral u,
    ofReal_integral_eq_lintegral_ofReal ((Lp.memLp u).integrable_norm_pow two_ne_zero)
      (.of_forall fun _ ↦ sq_nonneg _)]

private lemma lintegral_comp_mul_left_real {c : ℝ} (hc : c ≠ 0) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g volume) :
    ∫⁻ x : ℝ, g (c * x) = ENNReal.ofReal |c|⁻¹ * ∫⁻ y : ℝ, g y := by
  have hmap := lintegral_map' (hg.mono_ac (by
      rw [Real.map_volume_mul_left hc]; exact Measure.smul_absolutelyContinuous))
    (measurable_const_mul c).aemeasurable
  rw [Real.map_volume_mul_left hc, lintegral_smul_measure, abs_inv] at hmap
  exact hmap.symm

private def qpftChirpIn (μ : QPFTParam) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ))

private lemma continuous_qpftChirpIn (μ : QPFTParam) : Continuous (qpftChirpIn μ) := by
  unfold qpftChirpIn; fun_prop

private lemma norm_qpftChirpIn (μ : QPFTParam) (t : ℝ) : ‖qpftChirpIn μ t‖ = 1 :=
  norm_exp_I_ofReal _

private def qpftChirpOut (μ : QPFTParam) (ξ : ℝ) : ℂ :=
  MeasureTheory.lctPhaseFactor μ.b * Complex.exp (Complex.I * ((μ.c * ξ ^ 2 + μ.e * ξ : ℝ) : ℂ))

private lemma continuous_qpftChirpOut (μ : QPFTParam) : Continuous (qpftChirpOut μ) := by
  unfold qpftChirpOut; fun_prop

private lemma norm_qpftChirpOut (μ : QPFTParam) (ξ : ℝ) : ‖qpftChirpOut μ ξ‖ = 1 := by
  rw [qpftChirpOut, norm_mul, MeasureTheory.norm_lctPhaseFactor μ.hb, norm_exp_I_ofReal, mul_one]

private lemma qpftLIE_eq_fourier_comp (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    let c : ℝ := -μ.b / (2 * Real.pi)
    have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
    qpftLIE μ f = unimodularMulCLM (qpftChirpOut μ) (continuous_qpftChirpOut μ)
      (norm_qpftChirpOut μ)
      (MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ c hc
        (Lp.fourierTransformₗᵢ ℝ ℂ
          (unimodularMulCLM (qpftChirpIn μ) (continuous_qpftChirpIn μ)
            (norm_qpftChirpIn μ) f))) := by
  intro c hc
  refine lp2_eq_of_schwartz_integrable (qpftLIE μ).continuous
    ((unimodularMulCLM (qpftChirpOut μ) (continuous_qpftChirpOut μ)
      (norm_qpftChirpOut μ)).continuous.comp
      ((MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).continuous.comp
        ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp
          (unimodularMulCLM (qpftChirpIn μ) (continuous_qpftChirpIn μ)
            (norm_qpftChirpIn μ)).continuous)))
    (fun φ hφ₂ ↦ ?_) f
  dsimp only [Function.comp_apply]
  let gFun : ℝ → ℂ := fun t ↦ qpftChirpIn μ t * φ t
  have hg₁ : Integrable gFun volume :=
    integrable_mul_unimodular (continuous_qpftChirpIn μ) (norm_qpftChirpIn μ) φ.integrable
  have hg₂ : MemLp gFun 2 volume :=
    memLp_mul_unimodular (continuous_qpftChirpIn μ) (norm_qpftChirpIn μ) hφ₂
  have hmod_in : unimodularMulCLM (qpftChirpIn μ) (continuous_qpftChirpIn μ) (norm_qpftChirpIn μ)
      (hφ₂.toLp (φ : ℝ → ℂ)) = hg₂.toLp gFun := by
    apply Lp.ext
    filter_upwards [coeFn_unimodularMulCLM (qpftChirpIn μ) (continuous_qpftChirpIn μ)
        (norm_qpftChirpIn μ) (hφ₂.toLp (φ : ℝ → ℂ)),
      hφ₂.coeFn_toLp, hg₂.coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3]
  rw [hmod_in]
  let F₁ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ (hg₂.toLp gFun)
  let F₂ : Lp ℂ 2 (volume : Measure ℝ) := MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ c hc F₁
  have hF₁ : (⇑F₁ : ℝ → ℂ) =ᵐ[volume] 𝓕 gFun := hg₁.coeFn_fourier_toLp hg₂
  have hqmp : QuasiMeasurePreserving (fun ξ : ℝ ↦ c • ξ) volume volume :=
    Measure.quasiMeasurePreserving_smul volume hc
  apply Lp.ext
  filter_upwards [coeFn_qpftLIE_of_integrable μ φ.integrable hφ₂,
    coeFn_unimodularMulCLM (qpftChirpOut μ) (continuous_qpftChirpOut μ) (norm_qpftChirpOut μ) F₂,
    MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv c hc F₁,
    hqmp.ae_eq_comp hF₁] with ξ hL h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [hL, h1, h2, h3, qpftFun_eq_fourier, qpftConst_eq_mul_lctPhaseFactor μ.hb, qpftChirpOut,
    Module.finrank_self, Nat.cast_one, Complex.real_smul, smul_eq_mul]
  have habs : |c| ^ ((1 : ℝ) / 2) = Real.sqrt (|μ.b| / (2 * Real.pi)) := by
    dsimp only [c]
    rw [abs_div, abs_neg, abs_of_pos Real.two_pi_pos, Real.sqrt_eq_rpow]
  have hcξ : c * ξ = -μ.b * ξ / (2 * Real.pi) := by dsimp only [c]; ring
  rw [habs, hcξ]
  dsimp only [gFun, qpftChirpIn]
  ring

private lemma norm_qpftLIE_sq_ae (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    let g : Lp ℂ 2 (volume : Measure ℝ) :=
      unimodularMulCLM (qpftChirpIn μ) (continuous_qpftChirpIn μ) (norm_qpftChirpIn μ) f
    (fun ξ : ℝ ↦ ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ (|μ.b| / (2 * Real.pi)) *
        ‖(⇑(𝓕 g : Lp ℂ 2 (volume : Measure ℝ))) ((-μ.b / (2 * Real.pi)) * ξ)‖ ^ 2 := by
  intro g
  let c : ℝ := -μ.b / (2 * Real.pi)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
  let F₁ : Lp ℂ 2 (volume : Measure ℝ) := Lp.fourierTransformₗᵢ ℝ ℂ g
  let F₂ : Lp ℂ 2 (volume : Measure ℝ) := MeasureTheory.Lp.dilateLinearIsometryEquiv ℝ ℂ c hc F₁
  rw [qpftLIE_eq_fourier_comp μ f]
  filter_upwards [coeFn_unimodularMulCLM (qpftChirpOut μ) (continuous_qpftChirpOut μ)
      (norm_qpftChirpOut μ) F₂,
    MeasureTheory.Lp.coeFn_dilateLinearIsometryEquiv c hc F₁] with ξ h1 h2
  rw [h1, h2, norm_mul, norm_qpftChirpOut, one_mul, norm_smul, Real.norm_eq_abs,
    Module.finrank_self, Nat.cast_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg c) _),
    mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c),
    show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have habs : |c| = |μ.b| / (2 * Real.pi) := by
    dsimp only [c]; rw [abs_div, abs_neg, abs_of_pos Real.two_pi_pos]
  rw [habs, smul_eq_mul]
  rfl

/-- Unconditional `ℝ≥0∞` Heisenberg–Pauli–Weyl uncertainty inequality in the QPFT domain for
`f ∈ L²(ℝ, ℂ)`. -/
theorem lintegral_heisenberg_qpftLIE (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ENNReal.ofReal (((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2) ^ 2) ≤
      (∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2)) *
        (∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2)) := by
  let g : Lp ℂ 2 (volume : Measure ℝ) :=
    unimodularMulCLM (qpftChirpIn μ) (continuous_qpftChirpIn μ) (norm_qpftChirpIn μ) f
  have hg_ae : (fun t : ℝ ↦ ‖(g : ℝ → ℂ) t‖) =ᵐ[volume] fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖ := by
    filter_upwards [coeFn_unimodularMulCLM (qpftChirpIn μ) (continuous_qpftChirpIn μ)
      (norm_qpftChirpIn μ) f] with t ht
    rw [ht, norm_mul, norm_qpftChirpIn, one_mul]
  have he1 : ‖(1 : ℝ)‖ = 1 := norm_one
  have hbase := MeasureTheory.lintegral_directional_heisenberg_uncertainty_L2
    (E := ℝ) he1 0 0 g
  have hmass : ∫⁻ t : ℝ, ENNReal.ofReal (‖(g : ℝ → ℂ) t‖ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
    rw [ofReal_norm_lp_sq f]
    exact lintegral_congr_ae (hg_ae.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  have ht_eq : ∫⁻ t : ℝ, ENNReal.ofReal (⟪t - 0, (1 : ℝ)⟫_ℝ ^ 2 * ‖(g : ℝ → ℂ) t‖ ^ 2) =
      ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) := by
    refine lintegral_congr_ae (hg_ae.mono fun t ht ↦ ?_)
    dsimp only at ht ⊢; rw [inner_sub_zero_one_sq, ht]
  let c : ℝ := -μ.b / (2 * Real.pi)
  have hc : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
  have hb_pos : 0 < |μ.b| := abs_pos.mpr μ.hb
  let FG : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 g
  have hξ_eq : ∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2) =
      ENNReal.ofReal ((4 * Real.pi ^ 2) / |μ.b| ^ 2) *
        ∫⁻ ω : ℝ, ENNReal.ofReal (⟪ω - 0, (1 : ℝ)⟫_ℝ ^ 2 * ‖(FG : ℝ → ℂ) ω‖ ^ 2) := by
    have hae := norm_qpftLIE_sq_ae μ f
    have h1 : ∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2) =
        ∫⁻ ξ : ℝ, ENNReal.ofReal ((2 * Real.pi) / |μ.b| *
          ((c * ξ) ^ 2 * ‖(FG : ℝ → ℂ) (c * ξ)‖ ^ 2)) := by
      refine lintegral_congr_ae (hae.mono fun ξ hξ ↦ ?_)
      dsimp only at hξ ⊢
      congr 1; rw [hξ]; dsimp only [c]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      have hb_sq : μ.b ^ 2 = |μ.b| ^ 2 := (sq_abs μ.b).symm
      field_simp [hb_pos.ne', hpi]; rw [hb_sq]
    have hmeas_ω : AEMeasurable
        (fun ω : ℝ ↦ ENNReal.ofReal (ω ^ 2 * ‖(FG : ℝ → ℂ) ω‖ ^ 2)) volume :=
      (((continuous_id.pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable FG).norm.pow 2)).aemeasurable).ennreal_ofReal
    have hmeas_inner : AEMeasurable
        (fun ω : ℝ ↦ ENNReal.ofReal ((2 * Real.pi) / |μ.b| * (ω ^ 2 * ‖(FG : ℝ → ℂ) ω‖ ^ 2)))
        volume :=
      ((((continuous_id.pow 2).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable FG).norm.pow 2)).const_mul
        ((2 * Real.pi) / |μ.b|)).aemeasurable).ennreal_ofReal
    rw [h1, lintegral_comp_mul_left_real hc hmeas_inner]
    simp_rw [inner_sub_zero_one_sq]
    have hpull : ∫⁻ ω : ℝ, ENNReal.ofReal
          ((2 * Real.pi) / |μ.b| * (ω ^ 2 * ‖(FG : ℝ → ℂ) ω‖ ^ 2)) =
        ENNReal.ofReal ((2 * Real.pi) / |μ.b|) *
          ∫⁻ ω : ℝ, ENNReal.ofReal (ω ^ 2 * ‖(FG : ℝ → ℂ) ω‖ ^ 2) := by
      rw [← lintegral_const_mul'' _ hmeas_ω]
      exact lintegral_congr fun ω ↦ ENNReal.ofReal_mul (by positivity)
    rw [hpull, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg c))]
    congr 2
    have habs_inv : |c|⁻¹ = (2 * Real.pi) / |μ.b| := by
      dsimp only [c]; rw [abs_div, abs_neg, abs_of_pos Real.two_pi_pos, inv_div]
    rw [habs_inv]; ring
  rw [hmass, ht_eq] at hbase
  set It : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2)
  set Iω : ℝ≥0∞ := ∫⁻ ω : ℝ, ENNReal.ofReal (⟪ω - 0, (1 : ℝ)⟫_ℝ ^ 2 * ‖(FG : ℝ → ℂ) ω‖ ^ 2)
  have hconst_split : ENNReal.ofReal (16 * Real.pi ^ 2) =
      ENNReal.ofReal ((2 * |μ.b|) ^ 2) * ENNReal.ofReal ((4 * Real.pi ^ 2) / |μ.b| ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hb_pos.ne']; norm_num
  have hscaled : (ENNReal.ofReal (‖f‖ ^ 2)) ^ 2 ≤
      ENNReal.ofReal ((2 * |μ.b|) ^ 2) *
        (It * ∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2)) := by
    rw [hξ_eq]
    calc (ENNReal.ofReal (‖f‖ ^ 2)) ^ 2
        ≤ ENNReal.ofReal (16 * Real.pi ^ 2) * It * Iω := hbase
      _ = ENNReal.ofReal ((2 * |μ.b|) ^ 2) *
            (It * (ENNReal.ofReal ((4 * Real.pi ^ 2) / |μ.b| ^ 2) * Iω)) := by
          rw [hconst_split]; ring
  let K : ℝ≥0∞ := ENNReal.ofReal ((2 * |μ.b|) ^ 2)
  have hK0 : K ≠ 0 := by
    dsimp only [K]; rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hKtop : K ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : K⁻¹ * (ENNReal.ofReal (‖f‖ ^ 2)) ^ 2 ≤
      K⁻¹ * (K * (It * ∫⁻ ξ : ℝ, ENNReal.ofReal (ξ ^ 2 * ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2))) := by
    gcongr
  rw [← mul_assoc, ENNReal.inv_mul_cancel hK0 hKtop, one_mul] at hmul
  refine le_trans ?_ hmul
  dsimp only [K]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_pow (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

/-- Bochner-integral Heisenberg–Pauli–Weyl uncertainty inequality in the QPFT domain under finite
spatial and QPFT-frequency second moments. -/
theorem heisenberg_qpftLIE (μ : QPFTParam) (f : Lp ℂ 2 (volume : Measure ℝ))
    (ht : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) volume)
    (hξ : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2) volume) :
    ((2 * |μ.b|)⁻¹ * ‖f‖ ^ 2) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * ‖(f : ℝ → ℂ) t‖ ^ 2) *
        (∫ ξ : ℝ, ξ ^ 2 * ‖(qpftLIE μ f : ℝ → ℂ) ξ‖ ^ 2) := by
  have hlint := lintegral_heisenberg_qpftLIE μ f
  have ht_eq := ofReal_integral_eq_lintegral_ofReal ht (.of_forall fun _ ↦ by positivity)
  have hξ_eq := ofReal_integral_eq_lintegral_ofReal hξ (.of_forall fun _ ↦ by positivity)
  rw [← ht_eq, ← hξ_eq, ← ENNReal.ofReal_mul (integral_nonneg fun _ ↦ by positivity)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (integral_nonneg fun _ ↦ by positivity)
      (integral_nonneg fun _ ↦ by positivity))).mp hlint

private lemma hasTemperateGrowth_chirpPoly (a d : ℝ) :
    (fun t : ℝ ↦ Complex.exp (Complex.I * ((a * t ^ 2 + d * t : ℝ) : ℂ))).HasTemperateGrowth := by
  have hx : (fun t : ℝ ↦ t).HasTemperateGrowth := Function.HasTemperateGrowth.id
  have hp : (fun t : ℝ ↦ a * t ^ 2 + d * t).HasTemperateGrowth := by
    have heq : (fun t : ℝ ↦ a * (t * t) + d * t) = fun t : ℝ ↦ a * t ^ 2 + d * t := by
      ext t; ring
    rw [← heq]
    exact ((Function.HasTemperateGrowth.const a).mul (hx.mul hx)).add
      ((Function.HasTemperateGrowth.const d).mul hx)
  have hexp : (fun t : ℝ ↦ Complex.exp (((a * t ^ 2 + d * t : ℝ) : ℂ) * Complex.I)) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ((a * t ^ 2 + d * t : ℝ) : ℂ)) := by
    ext t; rw [mul_comm]
  rw [← hexp]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp hp

private lemma integrable_sq_mul_norm_sq_schwartz (φ : 𝓢(ℝ, ℂ)) :
    Integrable (fun t : ℝ ↦ t ^ 2 * ‖φ t‖ ^ 2) volume := by
  let tφ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (id : ℝ → ℝ) φ
  have htφ : Integrable (fun t : ℝ ↦ ‖tφ t‖ ^ 2) volume :=
    (tφ.memLp 2 volume).integrable_norm_pow two_ne_zero
  refine htφ.congr (.of_forall fun t ↦ ?_)
  dsimp only [tφ]
  rw [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id, id_eq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

/-- Unconditional Schwartz-space Heisenberg–Pauli–Weyl uncertainty inequality for `qpftFun`. -/
theorem heisenberg_qpftFun_schwartz (μ : QPFTParam) (f : 𝓢(ℝ, ℂ)) :
    ((2 * |μ.b|)⁻¹ * ∫ t : ℝ, ‖f t‖ ^ 2) ^ 2 ≤
      (∫ t : ℝ, t ^ 2 * ‖f t‖ ^ 2) * (∫ ξ : ℝ, ξ ^ 2 * ‖qpftFun μ f ξ‖ ^ 2) := by
  have hf₂ : MemLp (f : ℝ → ℂ) 2 volume := f.memLp 2 volume
  let fLp : Lp ℂ 2 (volume : Measure ℝ) := hf₂.toLp f
  have ht_int : Integrable (fun t : ℝ ↦ t ^ 2 * ‖(fLp : ℝ → ℂ) t‖ ^ 2) volume :=
    (integrable_sq_mul_norm_sq_schwartz f).congr
      (hf₂.coeFn_toLp.symm.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  let gSch : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (qpftChirpIn μ) f
  let FSch : 𝓢(ℝ, ℂ) := 𝓕 gSch
  have hω_int : Integrable (fun ω : ℝ ↦ ω ^ 2 * ‖FSch ω‖ ^ 2) volume :=
    integrable_sq_mul_norm_sq_schwartz FSch
  have hc : -μ.b / (2 * Real.pi) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
  have hξ_fun_int : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * ‖qpftFun μ f ξ‖ ^ 2) volume := by
    have hcomp := (hω_int.comp_mul_left' hc).const_mul
      ((|μ.b| / (2 * Real.pi)) * ((2 * Real.pi) / |μ.b|) ^ 2)
    refine hcomp.congr (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hg_eq : (fun t : ℝ ↦
        Complex.exp (Complex.I * ((μ.a * t ^ 2 + μ.d * t : ℝ) : ℂ)) * f t) =
        (gSch : ℝ → ℂ) := by
      have hchirp : (qpftChirpIn μ).HasTemperateGrowth := hasTemperateGrowth_chirpPoly μ.a μ.d
      ext t; dsimp only [gSch]
      rw [SchwartzMap.smulLeftCLM_apply_apply hchirp, qpftChirpIn, smul_eq_mul]
    have hF_eq : 𝓕 (gSch : ℝ → ℂ) (-μ.b * ξ / (2 * Real.pi)) =
        FSch ((-μ.b / (2 * Real.pi)) * ξ) := by
      rw [← SchwartzMap.fourier_coe]; congr 1; ring
    rw [qpftFun_eq_fourier, hg_eq, hF_eq, norm_mul, norm_mul, norm_qpftConst, norm_exp_I_ofReal,
      mul_one]
    simp only [mul_pow, div_pow, neg_sq, sq_abs,
      Real.sq_sqrt (div_nonneg (abs_nonneg μ.b) Real.two_pi_pos.le)]
    have hb0 : |μ.b| ≠ 0 := abs_ne_zero.mpr μ.hb
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [hb0, μ.hb, hpi]
  have hQ_ae := coeFn_qpftLIE_of_integrable μ f.integrable hf₂
  have hξ_int : Integrable (fun ξ : ℝ ↦ ξ ^ 2 * ‖(qpftLIE μ fLp : ℝ → ℂ) ξ‖ ^ 2) volume :=
    hξ_fun_int.congr (hQ_ae.symm.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])
  have hmain := heisenberg_qpftLIE μ fLp ht_int hξ_int
  have hnorm_f : ‖fLp‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    rw [norm_lp_sq_eq_integral fLp]
    exact integral_congr_ae (hf₂.coeFn_toLp.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  have hint_t : ∫ t : ℝ, t ^ 2 * ‖(fLp : ℝ → ℂ) t‖ ^ 2 = ∫ t : ℝ, t ^ 2 * ‖f t‖ ^ 2 :=
    integral_congr_ae (hf₂.coeFn_toLp.mono fun t ht ↦ by dsimp only at ht ⊢; rw [ht])
  have hint_ξ : ∫ ξ : ℝ, ξ ^ 2 * ‖(qpftLIE μ fLp : ℝ → ℂ) ξ‖ ^ 2 =
      ∫ ξ : ℝ, ξ ^ 2 * ‖qpftFun μ f ξ‖ ^ 2 :=
    integral_congr_ae (hQ_ae.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])
  rwa [hnorm_f, hint_t, hint_ξ] at hmain

end

end Papers.arxiv_2202_12942
