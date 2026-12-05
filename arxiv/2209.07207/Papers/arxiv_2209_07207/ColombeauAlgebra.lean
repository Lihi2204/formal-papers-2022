module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schrödinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207v2,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.HartreeNonlinearity
public import Papers.arxiv_2209_07207.SchrodingerForm

import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Schwartz `δ`-Mollifiers, `L²`/`H²` Embeddings, and `H²`-Based Colombeau Spaces

Foundational Colombeau-algebra infrastructure from Appendix A (`\label{app:Colombeau}`,
`main.tex`, lines 1126–1228) and Section 4 (`main.tex`, lines 995–1015, 1063) for
`arXiv:2209.07207v2` under standard Lean axioms:

* Schwartz `δ`-mollifiers (`IsSchwartzMollifier`, `exists_pos_schwartzMollifier`, `mollifierNet`),
  distributional `δ`-approximation (`tendsto_integral_mollifierNet_mul`), and `L²`/`H²`
  convolution embeddings (`mollifyL2`, `mollifyInitH2`, `tendsto_h2ToL2_mollifyInitH2`,
  `tendsto_mollifyInitH2_of_h2`, `norm_mollifyInitH2_le`).
* Domain and action identification of `schrodingerFormOp` for bounded measurable potentials on
  `H²(ℝ³)` (`schrodingerFormOp_domain_eq_of_memLp_top`, `schrodingerFormOp_apply_of_memLp_top`).
* Static and spacetime `H²`-based Colombeau spaces (`\eqref{eq:Gquotient}`, `\eqref{eq:EH2}`):
  `ColombeauH2Space`, `embedL2InColombeauH2`, `embedDeltaInColombeauH2`, `SpacetimeC1H2`,
  `ColombeauSpacetimeSpace`, `nontrivial_colombeauSpacetimeSpace`, and
  `sSup_image_Ico_eq_sSup_image_Icc`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology FourierTransform
open scoped BesselPotentialSpace ComplexConjugate Convolution Distributions ENNReal
  InnerProductSpace Laplacian LinearPMap NNReal Real SchwartzMap

/-! ### Section 1: Schwartz Mollifiers and `L²`/`H²` Convolution Embeddings (`\eqref{eq:colemb}`) -/

/-- Schwartz mollifier normalization `\int_{ℝ³} \rho(x)\,dx = 1`. -/
@[expose] def IsSchwartzMollifier (ρ : 𝓢(R3, ℝ)) : Prop :=
  (∫ x : R3, ρ x) = 1

/-- Explicit strictly positive Schwartz `δ`-mollifier `ρ ∈ 𝓢(ℝ³, ℝ)` with `∫ ρ = 1`. -/
theorem exists_pos_schwartzMollifier :
    ∃ ρ : 𝓢(R3, ℝ), IsSchwartzMollifier ρ ∧ ∀ x : R3, 0 < ρ x := by
  let g : 𝓢(R3, ℝ) :=
    (SchwartzMap.gaussian (V := R3) (b := (1 : ℂ)) (by simp)).postcompCLM (𝕜 := ℝ) Complex.reCLM
  have hg_eq (x : R3) : g x = Real.exp (-‖x‖ ^ 2) := by
    simp only [g, SchwartzMap.postcompCLM_apply, Complex.reCLM_apply, SchwartzMap.gaussian_apply]
    have hexp : (-1 : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hg_pos (x : R3) : 0 < g x := by rw [hg_eq]; exact Real.exp_pos _
  set I : ℝ := ∫ x : R3, g x
  have hI_pos : 0 < I := by
    let ind : R3 → ℝ := (Metric.ball (0 : R3) 1).indicator fun _ ↦ Real.exp (-1)
    have hind_int : Integrable ind MeasureTheory.volume :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne))
    have hind_le : ind ≤ g := fun x ↦ by
      dsimp only [ind]
      by_cases hx : x ∈ Metric.ball (0 : R3) 1
      · rw [Set.indicator_of_mem hx, hg_eq]
        rw [mem_ball_zero_iff] at hx
        exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])
      · rw [Set.indicator_of_notMem hx]; exact (hg_pos x).le
    have hpos_ind : 0 < ∫ x : R3, ind x := by
      dsimp only [ind]
      rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
        Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
        one_mul, ENNReal.toReal_ofReal (by positivity)]
      positivity
    exact hpos_ind.trans_le (integral_mono hind_int (g.integrable (μ := MeasureTheory.volume))
      hind_le)
  refine ⟨I⁻¹ • g, ?_, fun x ↦ mul_pos (inv_pos.mpr hI_pos) (hg_pos x)⟩
  change (∫ x : R3, I⁻¹ * g x) = 1
  rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne']

/-- Scaled Schwartz mollifier net `ρ_ε(x) = ε⁻³ ρ(x / ε)`. -/
@[expose] def mollifierNet (ρ : 𝓢(R3, ℝ)) (ε : ℝ) (x : R3) : ℝ :=
  scaledPotential (fun _ ↦ 1) 3 ρ ε x

theorem mollifierNet_def (ρ : 𝓢(R3, ℝ)) (ε : ℝ) :
    mollifierNet ρ ε = scaledPotential (fun _ ↦ 1) 3 ρ ε := rfl

theorem mollifierNet_apply (ρ : 𝓢(R3, ℝ)) (ε : ℝ) (x : R3) :
    mollifierNet ρ ε x = (ε ^ 3)⁻¹ * ρ (ε⁻¹ • x) := by
  rw [mollifierNet, scaledPotential_apply, one_div, Real.rpow_ofNat]

theorem memRealRollnik_schwartz (φ : 𝓢(R3, ℝ)) : MemRealRollnik φ :=
  memRealRollnik_of_memLp_three_halves (φ.memLp (ENNReal.ofReal (3 / 2)))

theorem integrable_mollifierNet (ρ : 𝓢(R3, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (mollifierNet ρ ε) MeasureTheory.volume := by
  have hm := memLp_comp_smul_r3 (ρ.memLp 1) (inv_ne_zero hε.ne')
  rw [memLp_one_iff_integrable] at hm
  exact (hm.const_mul (ε ^ 3)⁻¹).congr
    (ae_of_all _ fun x ↦ (mollifierNet_apply ρ ε x).symm)

theorem integral_comp_inv_smul_r3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : R3 → E) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : R3, (ε ^ 3)⁻¹ • g (ε⁻¹ • x)) = ∫ z : R3, g z := by
  have habs : |((ε⁻¹) ^ Module.finrank ℝ R3)⁻¹| = ε ^ 3 := by
    rw [finrank_r3, inv_pow, inv_inv, abs_of_pos (pow_pos hε 3)]
  rw [integral_smul, MeasureTheory.Measure.integral_comp_smul (μ := MeasureTheory.volume) g ε⁻¹,
    habs, smul_smul, inv_mul_cancel₀ (pow_ne_zero 3 hε.ne'), one_smul]

theorem integral_norm_mollifierNet (ρ : 𝓢(R3, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (∫ x : R3, ‖mollifierNet ρ ε x‖) = ∫ z : R3, ‖ρ z‖ := by
  have heq : (fun x : R3 ↦ ‖mollifierNet ρ ε x‖) =
      fun x : R3 ↦ (ε ^ 3)⁻¹ • ‖ρ (ε⁻¹ • x)‖ := by
    ext x; rw [mollifierNet_apply ρ ε x, norm_mul, Real.norm_of_nonneg (by positivity),
      smul_eq_mul]
  rw [heq, integral_comp_inv_smul_r3 (fun z : R3 ↦ ‖ρ z‖) hε]

/-- Distributional `δ`-approximation (`\delta_\varepsilon = \delta * \rho_\varepsilon \to \delta`
in `\mathcal{D}'(ℝ³)` and `\mathcal{S}'(ℝ³)`): `∫ ρ_ε(x) ψ(x) dx → ψ(0)` as `ε ↓ 0` for every
bounded continuous function `ψ : R3 → ℂ`. -/
theorem tendsto_integral_mollifierNet_mul {ρ : 𝓢(R3, ℝ)} (hρ : IsSchwartzMollifier ρ)
    {ψ : R3 → ℂ} (hψ_cont : Continuous ψ) {M : ℝ} (hψ_bdd : ∀ x : R3, ‖ψ x‖ ≤ M) :
    Tendsto (fun ε : ℝ ↦ ∫ x : R3, (mollifierNet ρ ε x : ℂ) * ψ x) (𝓝[>] 0) (𝓝 (ψ 0)) := by
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ z : R3, (ρ z : ℂ) * ψ (ε • z)) (𝓝[>] 0)
      (𝓝 (∫ z : R3, (ρ z : ℂ) * ψ 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z : R3 ↦ M * ‖ρ z‖) ?_ ?_
      ((ρ.integrable (μ := MeasureTheory.volume)).norm.const_mul M) ?_
    · exact Eventually.of_forall fun ε ↦
        (Complex.continuous_ofReal.comp ρ.continuous).mul
          (hψ_cont.comp (continuous_const_smul ε)) |>.aestronglyMeasurable
    · exact Eventually.of_forall fun ε ↦ ae_of_all _ fun z ↦ by
        rw [norm_mul, Complex.norm_real, mul_comm]
        exact mul_le_mul_of_nonneg_right (hψ_bdd _) (norm_nonneg _)
    · refine ae_of_all _ fun z ↦ ?_
      have hc : Continuous (fun ε : ℝ ↦ (ρ z : ℂ) * ψ (ε • z)) :=
        continuous_const.mul (hψ_cont.comp (continuous_id.smul (continuous_const (y := z))))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hint0 : (∫ z : R3, (ρ z : ℂ) * ψ 0) = ψ 0 := by
    rw [integral_mul_const]
    have hofr := Complex.ofRealCLM.integral_comp_comm (ρ.integrable (μ := MeasureTheory.volume))
    simp only [Complex.ofRealCLM_apply] at hofr
    rw [hofr, hρ, Complex.ofReal_one, one_mul]
  rw [hint0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have heq : (fun x : R3 ↦ (mollifierNet ρ ε x : ℂ) * ψ x) =
      fun x : R3 ↦ (ε ^ 3)⁻¹ • ((ρ (ε⁻¹ • x) : ℂ) * ψ (ε • (ε⁻¹ • x))) := by
    ext x; rw [mollifierNet_apply ρ ε x, smul_inv_smul₀ hε.ne' x,
      Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  rw [heq, integral_comp_inv_smul_r3 (fun z : R3 ↦ (ρ z : ℂ) * ψ (ε • z)) hε]

/-- Complex-linear lift of `TauCeti.convolutionLp` on `L²(ℝ³)`. -/
@[expose] def convolutionL2CLM (k : R3 → ℝ) : L2R3 →L[ℂ] L2R3 :=
  let T : L2R3 →L[ℝ] L2R3 :=
    TauCeti.convolutionLp (p := 2) (F := ℂ) ENNReal.ofNat_ne_top k MeasureTheory.volume
  { toLinearMap :=
      { toFun := T
        map_add' := T.map_add
        map_smul' := fun c f ↦ by
          dsimp only [RingHom.id_apply, T]
          by_cases hk : Integrable k MeasureTheory.volume
          · rw [TauCeti.convolutionLp_apply (p := 2) ENNReal.ofNat_ne_top hk,
              TauCeti.convolutionLp_apply (p := 2) ENNReal.ofNat_ne_top hk, ← integral_smul c]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only
            rw [smul_comm c (k y)]
            congr 1
            apply Lp.ext
            filter_upwards [Lp.coeFn_smul c (MeasureTheory.volume.translateLp 2 (-y) f),
              (Lp.memLp (c • f)).coeFn_translateLp_toLp (-y),
              (Lp.memLp f).coeFn_translateLp_toLp (-y),
              (MeasureTheory.measurePreserving_add_right MeasureTheory.volume (-y))
                |>.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
            dsimp only [Function.comp_apply, Pi.smul_apply] at h1 h2 h3 h4 ⊢
            have hto1 : (Lp.memLp (c • f)).toLp (c • f) = c • f := Lp.ext (Lp.memLp _).coeFn_toLp
            have hto2 : (Lp.memLp f).toLp f = f := Lp.ext (Lp.memLp f).coeFn_toLp
            rw [hto1] at h2; rw [hto2] at h3
            rw [h2, h4, h1, h3]
          · rw [TauCeti.convolutionLp_of_not_integrable (p := 2) (F := ℂ) ENNReal.ofNat_ne_top hk]
            simp }
    cont := T.continuous }

@[simp] theorem convolutionL2CLM_eq_convolutionLp (k : R3 → ℝ) (f : L2R3) :
    convolutionL2CLM k f =
      TauCeti.convolutionLp (p := 2) (F := ℂ) ENNReal.ofNat_ne_top k MeasureTheory.volume f :=
  rfl

theorem norm_convolutionL2CLM_le (k : R3 → ℝ) :
    ‖convolutionL2CLM k‖ ≤ ∫ y : R3, ‖k y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ ↦ norm_nonneg _) fun f ↦
    (TauCeti.convolutionLp (p := 2) (F := ℂ) ENNReal.ofNat_ne_top k
      MeasureTheory.volume).le_opNorm f |>.trans
      (mul_le_mul_of_nonneg_right
        (TauCeti.norm_convolutionLp_le (p := 2) (F := ℂ) (μ := MeasureTheory.volume)
          ENNReal.ofNat_ne_top k)
        (norm_nonneg f))

/-- Spatial convolution operator `a ↦ a * ρ_ε` on `L²(ℝ³)`. -/
@[expose] def mollifyL2 (ρ : 𝓢(R3, ℝ)) (ε : ℝ) : L2R3 →L[ℂ] L2R3 :=
  convolutionL2CLM (mollifierNet ρ ε)

theorem norm_mollifyL2_le (ρ : 𝓢(R3, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ‖mollifyL2 ρ ε‖ ≤ ∫ y : R3, ‖ρ y‖ :=
  (norm_convolutionL2CLM_le (mollifierNet ρ ε)).trans_eq (integral_norm_mollifierNet ρ hε)

theorem norm_mollifyL2_apply_le_of_nonneg {ρ : 𝓢(R3, ℝ)} (hρ : IsSchwartzMollifier ρ)
    (hρ_nn : 0 ≤ᵐ[MeasureTheory.volume] (ρ : R3 → ℝ)) {ε : ℝ} (hε : 0 < ε) (a : L2R3) :
    ‖mollifyL2 ρ ε a‖ ≤ ‖a‖ := by
  have hint1 : (∫ y : R3, ‖ρ y‖) = 1 := by
    rw [← hρ]; exact integral_congr_ae (hρ_nn.mono fun y hy ↦ Real.norm_of_nonneg hy)
  calc ‖mollifyL2 ρ ε a‖ ≤ ‖mollifyL2 ρ ε‖ * ‖a‖ := (mollifyL2 ρ ε).le_opNorm a
    _ ≤ (∫ y : R3, ‖ρ y‖) * ‖a‖ :=
        mul_le_mul_of_nonneg_right (norm_mollifyL2_le ρ hε) (norm_nonneg a)
    _ = ‖a‖ := by rw [hint1, one_mul]

/-- Strong `L²(ℝ³)` convergence `a * ρ_ε → a` as `ε ↓ 0` (`main.tex`, line 1063). -/
theorem tendsto_mollifyL2 {ρ : 𝓢(R3, ℝ)} (hρ : IsSchwartzMollifier ρ) (a : L2R3) :
    Tendsto (fun ε : ℝ ↦ mollifyL2 ρ ε a) (𝓝[>] 0) (𝓝 a) := by
  have hlim : Tendsto (fun ε : ℝ ↦
      ∫ z : R3, ρ z • MeasureTheory.volume.translateLp 2 (-(ε • z)) a) (𝓝[>] 0)
      (𝓝 (∫ z : R3, ρ z • a)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z : R3 ↦ ‖a‖ * ‖ρ z‖) ?_ ?_
      ((ρ.integrable (μ := MeasureTheory.volume)).norm.const_mul ‖a‖) ?_
    · exact Eventually.of_forall fun ε ↦
        (ρ.continuous.smul ((Measure.continuous_translateLp (p := 2) ENNReal.ofNat_ne_top a).comp
          (continuous_const_smul ε).neg)).aestronglyMeasurable
    · exact Eventually.of_forall fun ε ↦ ae_of_all _ fun z ↦ by
        rw [norm_smul, LinearIsometryEquiv.norm_map, mul_comm]
    · refine ae_of_all _ fun z ↦ ?_
      have hc : Continuous (fun ε : ℝ ↦ ρ z • MeasureTheory.volume.translateLp 2 (-(ε • z)) a) :=
        (((Measure.continuous_translateLp (p := 2) ENNReal.ofNat_ne_top a).comp
          (continuous_id.smul (continuous_const (y := z))).neg)).const_smul (ρ z)
      have h0 : ρ z • MeasureTheory.volume.translateLp 2 (-(0 • z)) a = ρ z • a := by simp
      simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hint_a : (∫ z : R3, ρ z • a) = a := by rw [integral_smul_const, hρ, one_smul]
  rw [hint_a] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [mollifyL2, convolutionL2CLM_eq_convolutionLp,
    TauCeti.convolutionLp_apply (p := 2) ENNReal.ofNat_ne_top (integrable_mollifierNet ρ hε) a]
  have heq : (fun y : R3 ↦ mollifierNet ρ ε y • MeasureTheory.volume.translateLp 2 (-y) a) =
      fun y : R3 ↦ (ε ^ 3)⁻¹ •
        (ρ (ε⁻¹ • y) • MeasureTheory.volume.translateLp 2 (-(ε • (ε⁻¹ • y))) a) := by
    ext y; rw [mollifierNet_apply ρ ε y, smul_inv_smul₀ hε.ne' y, smul_smul]
  rw [heq, integral_comp_inv_smul_r3
    (fun z : R3 ↦ ρ z • MeasureTheory.volume.translateLp 2 (-(ε • z)) a) hε]

/-- Real-valued negative Laplacian `-Δ ρ ∈ 𝓢(ℝ³, ℝ)` of a real Schwartz function. -/
def negLapSchwartzReal (ρ : 𝓢(R3, ℝ)) : 𝓢(R3, ℝ) :=
  (-Δ (ρ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)).postcompCLM (𝕜 := ℝ) Complex.reCLM

private theorem ofReal_negLapSchwartzReal (ρ : 𝓢(R3, ℝ)) (x : R3) :
    ((negLapSchwartzReal ρ x : ℝ) : ℂ) = (-Δ (ρ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM)) x := by
  have h := congrFun
    (congrArg DFunLike.coe (TauCeti.laplacian_postcompCLM Complex.ofRealCLM ρ)) x
  simp only [negLapSchwartzReal, SchwartzMap.postcompCLM_apply, neg_apply, h,
    Complex.reCLM_apply, Complex.ofRealCLM_apply, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_neg]

/-- Kernel `(-\Delta + 1) ρ_ε` whose `(-\Delta + 1)⁻¹`-image in `H²(ℝ³)` is `ρ_ε`. -/
def lapKernelNet (ρ : 𝓢(R3, ℝ)) (ε : ℝ) (x : R3) : ℝ :=
  if 0 < ε then (ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x) + mollifierNet ρ ε x else 0

private theorem integrable_lapKernelNet (ρ : 𝓢(R3, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Integrable (lapKernelNet ρ ε) MeasureTheory.volume := by
  have hm := memLp_comp_smul_r3 ((negLapSchwartzReal ρ).memLp 1) (inv_ne_zero hε.ne')
  rw [memLp_one_iff_integrable] at hm
  refine ((hm.const_mul (ε ^ 5)⁻¹).add (integrable_mollifierNet ρ hε)).congr
    (ae_of_all _ fun x ↦ ?_)
  simp [lapKernelNet, hε]

private theorem integral_norm_lapKernelNet_le (ρ : 𝓢(R3, ℝ)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∫ x : R3, ‖lapKernelNet ρ ε x‖) ≤
      ((∫ z : R3, ‖negLapSchwartzReal ρ z‖) + ∫ z : R3, ‖ρ z‖) * ε ^ (-2 : ℤ) := by
  have heq1 : (∫ x : R3, ‖(ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x)‖) =
      (ε ^ 2)⁻¹ * ∫ z : R3, ‖negLapSchwartzReal ρ z‖ := by
    have hfun : (fun x : R3 ↦ ‖(ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x)‖) =
        fun x : R3 ↦ (ε ^ 2)⁻¹ * ((ε ^ 3)⁻¹ • ‖negLapSchwartzReal ρ (ε⁻¹ • x)‖) := by
      ext x; rw [norm_mul, Real.norm_of_nonneg (by positivity), smul_eq_mul, ← mul_assoc]
      congr 1; field_simp [hε.ne']
    rw [hfun, integral_const_mul,
      integral_comp_inv_smul_r3 (fun z : R3 ↦ ‖negLapSchwartzReal ρ z‖) hε]
  have hi1 : Integrable (fun x : R3 ↦ ‖(ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x)‖)
      MeasureTheory.volume := by
    have hm := memLp_comp_smul_r3 ((negLapSchwartzReal ρ).memLp 1) (inv_ne_zero hε.ne')
    rw [memLp_one_iff_integrable] at hm
    exact (hm.const_mul (ε ^ 5)⁻¹).norm
  have htri : (∫ x : R3, ‖lapKernelNet ρ ε x‖) ≤
      (∫ x : R3, ‖(ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x)‖) +
        ∫ x : R3, ‖mollifierNet ρ ε x‖ := by
    rw [← integral_add hi1 (integrable_mollifierNet ρ hε).norm]
    refine integral_mono (integrable_lapKernelNet ρ hε).norm
      (hi1.add (integrable_mollifierNet ρ hε).norm) fun x ↦ ?_
    simp only [lapKernelNet, hε, ↓reduceIte]; exact norm_add_le _ _
  rw [heq1, integral_norm_mollifierNet ρ hε] at htri
  have h1_le : (1 : ℝ) ≤ (ε ^ 2)⁻¹ := by
    rw [one_le_inv₀ (pow_pos hε 2)]; nlinarith
  have hzpow : ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hzpow]
  have hnn2 : 0 ≤ ∫ z : R3, ‖ρ z‖ := integral_nonneg fun _ ↦ norm_nonneg _
  nlinarith

private theorem fourier_dilated_schwartz_real (q : 𝓢(R3, ℝ)) {ε : ℝ} (hε : 0 < ε) (ξ : R3) :
    𝓕 (fun x : R3 ↦ (((ε ^ 3)⁻¹ * q (ε⁻¹ • x) : ℝ) : ℂ)) ξ =
      𝓕 (q.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM) (ε • ξ) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have heq : (fun x : R3 ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • (((ε ^ 3)⁻¹ * q (ε⁻¹ • x) : ℝ) : ℂ)) =
      fun x : R3 ↦ (ε ^ 3)⁻¹ • (𝐞 (-⟪ε⁻¹ • x, ε • ξ⟫_ℝ) • (q (ε⁻¹ • x) : ℂ)) := by
    ext x
    have hinn : ⟪ε⁻¹ • x, ε • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    rw [hinn, Complex.ofReal_mul, ← Complex.real_smul, smul_comm]
  rw [heq, integral_comp_inv_smul_r3 (fun z : R3 ↦ 𝐞 (-⟪z, ε • ξ⟫_ℝ) • (q z : ℂ)) hε]
  rfl

private theorem fourier_const_mul_eq (c : ℂ) (g : R3 → ℂ) (ξ : R3) :
    𝓕 (fun x : R3 ↦ c * g x) ξ = c * 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  change (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * (c * g x) = c * ((𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * g x)
  ring

private theorem fourier_add_eq {f g : R3 → ℂ} (hf : Integrable f MeasureTheory.volume)
    (hg : Integrable g MeasureTheory.volume) (ξ : R3) :
    𝓕 (fun x : R3 ↦ f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hc_char : Continuous (fun x : R3 ↦ ((𝐞 (-⟪x, ξ⟫_ℝ) : Circle) : ℂ)) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  have hnorm1 (x : R3) : ‖((𝐞 (-⟪x, ξ⟫_ℝ) : Circle) : ℂ)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (𝐞 (-⟪x, ξ⟫_ℝ)).2
  have hi_char {h : R3 → ℂ} (hh : Integrable h MeasureTheory.volume) :
      Integrable (fun x : R3 ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • h x) MeasureTheory.volume :=
    hh.norm.mono' (hc_char.aestronglyMeasurable.mul hh.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        change ‖((𝐞 (-⟪x, ξ⟫_ℝ) : Circle) : ℂ) * h x‖ ≤ ‖h x‖
        rw [norm_mul, hnorm1 x, one_mul])
  simp_rw [smul_add]
  exact integral_add (hi_char hf) (hi_char hg)

private theorem freeResolventSymbol_mul_fourier_lapKernelNet (ρ : 𝓢(R3, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (ξ : R3) :
    freeResolventSymbol 1 ξ * 𝓕 (fun x : R3 ↦ (lapKernelNet ρ ε x : ℂ)) ξ =
      𝓕 (fun x : R3 ↦ (mollifierNet ρ ε x : ℂ)) ξ := by
  let ρC : 𝓢(R3, ℂ) := ρ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
  have hi_nl : Integrable (fun x : R3 ↦
      (((ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x) : ℝ) : ℂ)) MeasureTheory.volume := by
    have hm := memLp_comp_smul_r3 ((negLapSchwartzReal ρ).memLp 1) (inv_ne_zero hε.ne')
    rw [memLp_one_iff_integrable] at hm
    exact (hm.const_mul (ε ^ 5)⁻¹).ofReal
  have hi_m : Integrable (fun x : R3 ↦ (mollifierNet ρ ε x : ℂ)) MeasureTheory.volume :=
    (integrable_mollifierNet ρ hε).ofReal
  have hfun : (fun x : R3 ↦ (lapKernelNet ρ ε x : ℂ)) =
      fun x : R3 ↦ (((ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x) : ℝ) : ℂ) +
        (mollifierNet ρ ε x : ℂ) := by
    ext x; simp [lapKernelNet, hε]
  have hnl_scale : (fun x : R3 ↦ (((ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x) : ℝ) : ℂ)) =
      fun x : R3 ↦ (((ε ^ 2)⁻¹ : ℝ) : ℂ) *
        (((ε ^ 3)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x) : ℝ) : ℂ) := by
    ext x; simp only [← Complex.ofReal_mul, ← mul_assoc]
    congr 2; field_simp [hε.ne']
  have hf_nl : 𝓕 (fun x : R3 ↦ (((ε ^ 5)⁻¹ * negLapSchwartzReal ρ (ε⁻¹ • x) : ℝ) : ℂ)) ξ =
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 ρC (ε • ξ) := by
    rw [hnl_scale, fourier_const_mul_eq, fourier_dilated_schwartz_real (negLapSchwartzReal ρ) hε ξ]
    have hpost : (negLapSchwartzReal ρ).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM = -Δ ρC := by
      ext z; exact ofReal_negLapSchwartzReal ρ z
    rw [hpost, FourierTransform.fourier_neg, neg_apply,
      SchwartzMap.fourier_laplacian_apply, norm_smul, Real.norm_of_nonneg hε.le]
    simp only [Complex.real_smul]
    have hnz : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    push_cast; field_simp [hnz]; ring
  have hf_m : 𝓕 (fun x : R3 ↦ (mollifierNet ρ ε x : ℂ)) ξ = 𝓕 ρC (ε • ξ) := by
    have hm_eq : (fun x : R3 ↦ (mollifierNet ρ ε x : ℂ)) =
        fun x : R3 ↦ (((ε ^ 3)⁻¹ * ρ (ε⁻¹ • x) : ℝ) : ℂ) := by
      ext x; rw [mollifierNet_apply ρ ε x]
    rw [hm_eq, fourier_dilated_schwartz_real ρ hε ξ]
  rw [hfun, fourier_add_eq hi_nl hi_m, hf_nl, hf_m, freeResolventSymbol_apply]
  have hden : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  calc ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ *
        (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 ρC (ε • ξ) + 𝓕 ρC (ε • ξ))
      = (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ *
          ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ)) * 𝓕 ρC (ε • ξ) := by push_cast; ring
    _ = 𝓕 ρC (ε • ξ) := by rw [inv_mul_cancel₀ hden, one_mul]

/-- Smooth `H²(ℝ³)` mollification `a_ε = a * ρ_ε ∈ H²(ℝ³)` of any `a ∈ L²(ℝ³)` (`\eqref{eq:colemb}`,
`main.tex`, line 1219). -/
def mollifyInitH2 (ρ : 𝓢(R3, ℝ)) (a : L2R3) (ε : ℝ) : H2R3 :=
  freeResolventH2CLM 1 one_pos (convolutionL2CLM (lapKernelNet ρ ε) a)

/-- Identification `h2ToL2 (mollifyInitH2 ρ a ε) = mollifyL2 ρ ε a` for all `a ∈ L²(ℝ³)` and
`ε > 0`. -/
theorem h2ToL2_mollifyInitH2 (ρ : 𝓢(R3, ℝ)) (a : L2R3) {ε : ℝ} (hε : 0 < ε) :
    h2ToL2 (mollifyInitH2 ρ a ε) = mollifyL2 ρ ε a := by
  let L₁ : L2R3 →L[ℂ] L2R3 := h2ToL2.comp
    ((freeResolventH2CLM 1 one_pos).comp (convolutionL2CLM (lapKernelNet ρ ε)))
  let L₂ : L2R3 →L[ℂ] L2R3 := mollifyL2 ρ ε
  change L₁ a = L₂ a
  refine (SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (p := 2) (μ := MeasureTheory.volume)
    ENNReal.ofNat_ne_top).induction_on a (isClosed_eq L₁.continuous L₂.continuous) fun ψ ↦ ?_
  apply (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).injective
  have hto_ψ : ψ.toLp 2 MeasureTheory.volume = (ψ.memLp (2 : ℝ≥0∞)).toLp (ψ : R3 → ℂ) :=
    Lp.ext ((ψ.coeFn_toLp 2 MeasureTheory.volume).trans (ψ.memLp (2 : ℝ≥0∞)).coeFn_toLp.symm)
  have fourier_conv {k : R3 → ℝ} (hk : Integrable k MeasureTheory.volume) :
      ((𝓕 (convolutionL2CLM k (ψ.toLp 2 MeasureTheory.volume)) : L2R3) : R3 → ℂ)
        =ᵐ[MeasureTheory.volume]
        fun ξ ↦ 𝓕 (fun x : R3 ↦ (k x : ℂ)) ξ * 𝓕 (ψ : R3 → ℂ) ξ := by
    have hk_c : Integrable (fun x : R3 ↦ (k x : ℂ)) MeasureTheory.volume := hk.ofReal
    have hconv_eq : (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] (ψ : R3 → ℂ)) =
        ((fun x : R3 ↦ (k x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, MeasureTheory.volume]
          (ψ : R3 → ℂ)) := by
      ext x; simp [MeasureTheory.convolution_def, Complex.real_smul]
    have hae : (convolutionL2CLM k (ψ.toLp 2 MeasureTheory.volume) : R3 → ℂ)
        =ᵐ[MeasureTheory.volume]
        ((fun x : R3 ↦ (k x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, MeasureTheory.volume]
          (ψ : R3 → ℂ)) := by
      rw [convolutionL2CLM_eq_convolutionLp, hto_ψ, ← hconv_eq]
      exact TauCeti.convolutionLp_ae_eq_convolution (p := 2) ENNReal.ofNat_ne_top hk
        (ψ.memLp (2 : ℝ≥0∞))
    have hc_int : Integrable
        (((fun x : R3 ↦ (k x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, MeasureTheory.volume]
          (ψ : R3 → ℂ))) MeasureTheory.volume :=
      hk_c.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
        (ψ.integrable (μ := MeasureTheory.volume))
    have hc_mem : MemLp
        (((fun x : R3 ↦ (k x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, MeasureTheory.volume]
          (ψ : R3 → ℂ))) 2 MeasureTheory.volume :=
      (Lp.memLp (convolutionL2CLM k (ψ.toLp 2 MeasureTheory.volume))).ae_eq hae
    have h_eq : convolutionL2CLM k (ψ.toLp 2 MeasureTheory.volume) = hc_mem.toLp _ :=
      Lp.ext (hae.trans hc_mem.coeFn_toLp.symm)
    rw [h_eq]
    filter_upwards [hc_int.coeFn_fourier_toLp hc_mem] with ξ hξ
    rw [hξ, Real.fourier_mul_convolution_eq hk_c (ψ.integrable (μ := MeasureTheory.volume)) ξ]
  have hf_rhs := fourier_conv (integrable_mollifierNet ρ hε)
  have hf_lap := fourier_conv (integrable_lapKernelNet ρ hε)
  set w_lap := convolutionL2CLM (lapKernelNet ρ ε) (ψ.toLp 2 MeasureTheory.volume)
  have hL₁_eq : L₁ (ψ.toLp 2 MeasureTheory.volume) =
      MeasureTheory.Lp.fourierMultiplierCLM ℂ
        ((memLp_freeResolventSymbol one_pos).toLp (freeResolventSymbol 1)) w_lap := by
    dsimp only [L₁, ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply]
    rw [h2ToL2_freeResolventH2CLM one_pos,
      neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM one_pos]
  change (𝓕 (L₁ (ψ.toLp 2 MeasureTheory.volume)) : L2R3) =
    (𝓕 (mollifyL2 ρ ε (ψ.toLp 2 MeasureTheory.volume)) : L2R3)
  rw [hL₁_eq, MeasureTheory.Lp.fourier_fourierMultiplierCLM]
  set mSym := (memLp_freeResolventSymbol one_pos).toLp (freeResolventSymbol 1)
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) mSym (𝓕 w_lap),
    (memLp_freeResolventSymbol one_pos).coeFn_toLp, hf_lap, hf_rhs] with ξ hsm hsym hfl hfr
  change ((mSym • 𝓕 w_lap : L2R3) : R3 → ℂ) ξ =
    ((𝓕 (convolutionL2CLM (mollifierNet ρ ε) (ψ.toLp 2 MeasureTheory.volume)) : L2R3) : R3 → ℂ) ξ
  rw [hsm]; change mSym ξ • (𝓕 w_lap : L2R3) ξ = _
  rw [hsym, hfl, hfr, smul_eq_mul, ← mul_assoc,
    freeResolventSymbol_mul_fourier_lapKernelNet ρ hε ξ]

theorem tendsto_h2ToL2_mollifyInitH2 {ρ : 𝓢(R3, ℝ)} (hρ : IsSchwartzMollifier ρ) (a : L2R3) :
    Tendsto (fun ε : ℝ ↦ h2ToL2 (mollifyInitH2 ρ a ε)) (𝓝[>] 0) (𝓝 a) :=
  (tendsto_mollifyL2 hρ a).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact (h2ToL2_mollifyInitH2 ρ a hε).symm

/-- `H²(ℝ³)` moderateness bound `‖a * ρ_ε‖_{H²} ≤ C ε⁻²` for every `a ∈ L²(ℝ³)`
(`\eqref{eq:EH2}`). -/
theorem norm_mollifyInitH2_le (ρ : 𝓢(R3, ℝ)) (a : L2R3) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ‖mollifyInitH2 ρ a ε‖ ≤
      (‖freeResolventH2CLM 1 one_pos‖ *
        ((∫ z : R3, ‖negLapSchwartzReal ρ z‖) + ∫ z : R3, ‖ρ z‖) * ‖a‖) * ε ^ (-2 : ℤ) := by
  dsimp only [mollifyInitH2]
  calc ‖freeResolventH2CLM 1 one_pos (convolutionL2CLM (lapKernelNet ρ ε) a)‖
      ≤ ‖freeResolventH2CLM 1 one_pos‖ * ‖convolutionL2CLM (lapKernelNet ρ ε) a‖ :=
        (freeResolventH2CLM 1 one_pos).le_opNorm _
    _ ≤ ‖freeResolventH2CLM 1 one_pos‖ *
          ((∫ x : R3, ‖lapKernelNet ρ ε x‖) * ‖a‖) :=
        mul_le_mul_of_nonneg_left
          ((convolutionL2CLM (lapKernelNet ρ ε)).le_opNorm a |>.trans
            (mul_le_mul_of_nonneg_right (norm_convolutionL2CLM_le _) (norm_nonneg a)))
          (norm_nonneg _)
    _ ≤ ‖freeResolventH2CLM 1 one_pos‖ *
          ((((∫ z : R3, ‖negLapSchwartzReal ρ z‖) + ∫ z : R3, ‖ρ z‖) * ε ^ (-2 : ℤ)) * ‖a‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (integral_norm_lapKernelNet_le ρ hε hε1) (norm_nonneg a))
          (norm_nonneg _)
    _ = _ := by ring

private theorem real_convolution_comm (k₁ k₂ : R3 → ℝ) :
    (k₁ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] k₂) =
      (k₂ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, MeasureTheory.volume] k₁) := by
  ext x; simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun y : R3 ↦ k₁ y * k₂ (x - y)) MeasureTheory.volume x
  simp only [sub_sub_cancel] at hsub
  exact hsub.symm.trans (integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _))

/-- Strong `H²(ℝ³)` convergence `f * ρ_ε → f` for every `f ∈ H²(ℝ³)` (`main.tex`, line 1063). -/
theorem tendsto_mollifyInitH2_of_h2 {ρ : 𝓢(R3, ℝ)} (hρ : IsSchwartzMollifier ρ) (f : H2R3) :
    Tendsto (fun ε : ℝ ↦ mollifyInitH2 ρ (h2ToL2 f) ε) (𝓝[>] 0) (𝓝 f) := by
  set g : L2R3 := freeShiftedLaplacianCLE 1 one_pos f
  have hlim : Tendsto (fun ε : ℝ ↦ freeResolventH2CLM 1 one_pos (mollifyL2 ρ ε g)) (𝓝[>] 0)
      (𝓝 (freeResolventH2CLM 1 one_pos g)) :=
    ((freeResolventH2CLM 1 one_pos).continuous.tendsto g).comp (tendsto_mollifyL2 hρ g)
  have hfg : freeResolventH2CLM 1 one_pos g = f := by
    rw [← freeShiftedLaplacianCLE_symm_apply one_pos g]
    exact (freeShiftedLaplacianCLE 1 one_pos).symm_apply_apply f
  rw [hfg] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  dsimp only [mollifyInitH2]
  congr 1
  have hf_eq : h2ToL2 f = convolutionL2CLM (greenKernel 1) g := by
    rw [← hfg, h2ToL2_freeResolventH2CLM one_pos,
      neg_resolvent_freeNegLaplacian_eq_convolutionLp one_pos, convolutionL2CLM_eq_convolutionLp]
  have hcomm : convolutionL2CLM (lapKernelNet ρ ε) (convolutionL2CLM (greenKernel 1) g) =
      convolutionL2CLM (greenKernel 1) (convolutionL2CLM (lapKernelNet ρ ε) g) := by
    simp only [convolutionL2CLM_eq_convolutionLp]
    have h1 := DFunLike.congr_fun
      (TauCeti.convolutionLp_convolution (p := 2) (F := ℂ) ENNReal.ofNat_ne_top
        (integrable_lapKernelNet ρ hε) (integrable_greenKernel one_pos)) g
    have h2 := DFunLike.congr_fun
      (TauCeti.convolutionLp_convolution (p := 2) (F := ℂ) ENNReal.ofNat_ne_top
        (integrable_greenKernel one_pos) (integrable_lapKernelNet ρ hε)) g
    rw [ContinuousLinearMap.comp_apply] at h1 h2
    rw [← h1, real_convolution_comm, h2]
  rw [hf_eq, hcomm, convolutionL2CLM_eq_convolutionLp,
    ← neg_resolvent_freeNegLaplacian_eq_convolutionLp one_pos,
    ← h2ToL2_freeResolventH2CLM one_pos]
  exact (h2ToL2_mollifyInitH2 ρ g hε).symm

/-! ### Section 2: Bounded Real Potentials and `H²(ℝ³)` Domain of `schrodingerFormOp` -/

private theorem ae_abs_le_eLpNorm_top {W : R3 → ℝ} (hW : MemLp W ∞ MeasureTheory.volume) :
    ∀ᵐ x : R3 ∂MeasureTheory.volume, |W x| ≤ (eLpNorm W ∞ MeasureTheory.volume).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := W) (μ := MeasureTheory.volume)] with x hx
  have h := ENNReal.toReal_mono hW.eLpNorm_lt_top.ne (hx.trans eLpNormEssSup_le_eLpNorm_top)
  rwa [toReal_eNorm, Real.norm_eq_abs] at h

/-- Bounded multiplication operator `u ↦ W u` on `L²(ℝ³)` for `W ∈ L^∞(ℝ³, ℝ)`. -/
def mulBoundedRealCLM (W : R3 → ℝ) (hW : MemLp W ∞ MeasureTheory.volume) : L2R3 →L[ℂ] L2R3 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
        (ae_abs_le_eLpNorm_top hW) f).toLp _
      map_add' := fun f₁ f₂ ↦ Lp.ext <| by
        filter_upwards [(memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
            (ae_abs_le_eLpNorm_top hW) (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add
            ((memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
              (ae_abs_le_eLpNorm_top hW) f₁).toLp _)
            ((memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
              (ae_abs_le_eLpNorm_top hW) f₂).toLp _),
          (memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
            (ae_abs_le_eLpNorm_top hW) f₁).coeFn_toLp,
          (memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
            (ae_abs_le_eLpNorm_top hW) f₂).coeFn_toLp,
          Lp.coeFn_add f₁ f₂] with x h12 hadd h1 h2 hf
        rw [h12, hadd, Pi.add_apply, h1, h2, hf, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [(memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
            (ae_abs_le_eLpNorm_top hW) (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
            (ae_abs_le_eLpNorm_top hW) f).toLp _),
          (memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
            (ae_abs_le_eLpNorm_top hW) f).coeFn_toLp,
          Lp.coeFn_smul c f] with x hcf hsm h1 hf
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hcf hsm h1 hf ⊢
        rw [hcf, hsm, h1, hf]; ring }
    (eLpNorm W ∞ MeasureTheory.volume).toReal fun f ↦ by
      have hsq : ‖(memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
          (ae_abs_le_eLpNorm_top hW) f).toLp _‖ ^ 2 ≤
          ((eLpNorm W ∞ MeasureTheory.volume).toReal * ‖f‖) ^ 2 := by
        set M := (eLpNorm W ∞ MeasureTheory.volume).toReal
        rw [MeasureTheory.MemLp.norm_toLp_sq, mul_pow]
        have hint_f : Integrable (fun x : R3 ↦ ‖(f : R3 → ℂ) x‖ ^ 2) MeasureTheory.volume := by
          simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
            (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        have hf_sq : ∫ x : R3, ‖(f : R3 → ℂ) x‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, L2.inner_def,
            ← Complex.reCLM_apply,
            ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only [Function.comp_apply, Complex.reCLM_apply]
            rw [← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ)])
        rw [← hf_sq, ← integral_const_mul]
        refine integral_mono_ae
          (by simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
            (memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
              (ae_abs_le_eLpNorm_top hW) f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top)
          (hint_f.const_mul (M ^ 2)) ((ae_abs_le_eLpNorm_top hW).mono fun x hx ↦ ?_)
        dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg f))).2

theorem coeFn_mulBoundedRealCLM {W : R3 → ℝ} (hW : MemLp W ∞ MeasureTheory.volume) (f : L2R3) :
    (mulBoundedRealCLM W hW f : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ (W x : ℂ) * (f : R3 → ℂ) x :=
  (memLp_bdd_real_mul_l2 hW.aestronglyMeasurable ENNReal.toReal_nonneg
    (ae_abs_le_eLpNorm_top hW) f).coeFn_toLp

theorem norm_mulBoundedRealCLM_le {W : R3 → ℝ} (hW : MemLp W ∞ MeasureTheory.volume) :
    ‖mulBoundedRealCLM W hW‖ ≤ (eLpNorm W ∞ MeasureTheory.volume).toReal :=
  LinearMap.mkContinuous_norm_le _ ENNReal.toReal_nonneg _

theorem inner_mulBoundedRealCLM_eq_integral {W : R3 → ℝ} (hW : MemLp W ∞ MeasureTheory.volume)
    (u v : L2R3) :
    ⟪u, mulBoundedRealCLM W hW v⟫_ℂ = ∫ x : R3, (W x : ℂ) * conj (u x) * v x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulBoundedRealCLM hW v] with x hx
  rw [RCLike.inner_apply, hx]; ring

theorem im_inner_mulBoundedRealCLM_self {W : R3 → ℝ} (hW : MemLp W ∞ MeasureTheory.volume)
    (u : L2R3) :
    (⟪u, mulBoundedRealCLM W hW u⟫_ℂ).im = 0 := by
  have hint := L2.integrable_inner (𝕜 := ℂ) u (mulBoundedRealCLM W hW u)
  rw [L2.inner_def, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_mulBoundedRealCLM hW u] with x hx
  dsimp only [Function.comp_apply, Complex.imCLM_apply]
  change (⟪(u : R3 → ℂ) x, (mulBoundedRealCLM W hW u : R3 → ℂ) x⟫_ℂ).im = 0
  rw [hx, RCLike.inner_apply]
  have hm : (u : R3 → ℂ) x * conj ((u : R3 → ℂ) x) = ((‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    simpa [Complex.ofReal_pow] using Complex.mul_conj' ((u : R3 → ℂ) x)
  have hc : (W x : ℂ) * (u : R3 → ℂ) x * conj ((u : R3 → ℂ) x) =
      ((W x * ‖(u : R3 → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by rw [mul_assoc, hm, Complex.ofReal_mul]
  rw [hc, Complex.ofReal_im]

theorem memRollnikPlusLInfty_of_memLp_top {W : R3 → ℝ} (hW : MemLp W ∞ MeasureTheory.volume) :
    MemRollnikPlusLInfty W :=
  (memRollnikPlusLInfty_iff W).mpr
    ⟨0, W, (zero_add W).symm, (memRealRollnik_iff 0).mpr ⟨aestronglyMeasurable_zero, by simp⟩, hW⟩

/-- For any bounded measurable potential `W ∈ L^∞(ℝ³, ℝ)`, the KLMN form-sum operator
`schrodingerFormOp W hW` has operator domain equal to `freeNegLaplacian.domain = H²(ℝ³)`. -/
theorem schrodingerFormOp_domain_eq_of_memLp_top {W : R3 → ℝ}
    (hW_top : MemLp W ∞ MeasureTheory.volume) (hW : MemRollnikPlusLInfty W) :
    (schrodingerFormOp W hW).domain = freeNegLaplacian.domain := by
  ext u
  rw [schrodingerFormOp_def, freeNegLaplacian_eq_formOperator,
    MagneticSchrodinger.mem_formOperator_domain_iff,
    MagneticSchrodinger.mem_formOperator_domain_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl, f, hf⟩
    refine ⟨x, rfl, f - mulBoundedRealCLM W hW_top (h1ToL2 x), fun v ↦ ?_⟩
    have hp : potentialForm W hW v x = ⟪h1ToL2 v, mulBoundedRealCLM W hW_top (h1ToL2 x)⟫_ℂ := by
      rw [potentialForm_eq_integral, inner_mulBoundedRealCLM_eq_integral]
    have hs := hf v
    simp only [schrodingerForm_apply, hp] at hs
    rw [inner_sub_right, ← hs, add_sub_cancel_right]
  · rintro ⟨x, rfl, f, hf⟩
    refine ⟨x, rfl, f + mulBoundedRealCLM W hW_top (h1ToL2 x), fun v ↦ ?_⟩
    have hp : potentialForm W hW v x = ⟪h1ToL2 v, mulBoundedRealCLM W hW_top (h1ToL2 x)⟫_ℂ := by
      rw [potentialForm_eq_integral, inner_mulBoundedRealCLM_eq_integral]
    simp only [schrodingerForm_apply, hp, inner_add_right, hf v]

/-- On `H²(ℝ³)`, `schrodingerFormOp W hW` acts as `-\Delta f + W f` for `W ∈ L^∞(ℝ³, ℝ)`. -/
theorem schrodingerFormOp_apply_of_memLp_top {W : R3 → ℝ}
    (hW_top : MemLp W ∞ MeasureTheory.volume) (hW : MemRollnikPlusLInfty W) (f : H2R3) :
    schrodingerFormOp W hW ⟨h2ToL2 f, by
      rw [schrodingerFormOp_domain_eq_of_memLp_top hW_top hW]
      exact h2ToL2_mem_freeNegLaplacian_domain f⟩ =
      freeNegLaplacian (h2EquivDomain f) + mulBoundedRealCLM W hW_top (h2ToL2 f) := by
  have hu_free : h2ToL2 f ∈ (MagneticSchrodinger.formOperator h1ToL2 freeDirichletForm
      h1ToL2_injective denseRange_h1ToL2).domain := by
    rw [← freeNegLaplacian_eq_formOperator]; exact h2ToL2_mem_freeNegLaplacian_domain f
  obtain ⟨x, hx, hfx⟩ := MagneticSchrodinger.exists_preimage_formOperator
    h1ToL2_injective denseRange_h1ToL2 ⟨h2ToL2 f, hu_free⟩
  have hlap_eq : MagneticSchrodinger.formOperator h1ToL2 freeDirichletForm
      h1ToL2_injective denseRange_h1ToL2 ⟨h2ToL2 f, hu_free⟩ =
      freeNegLaplacian (h2EquivDomain f) := by
    have hcongr {A B : L2R3 →ₗ.[ℂ] L2R3} (heq : A = B) {y : L2R3} (hyA : y ∈ A.domain)
        (hyB : y ∈ B.domain) : A ⟨y, hyA⟩ = B ⟨y, hyB⟩ := by subst heq; rfl
    have hsub : (⟨h2ToL2 f, h2ToL2_mem_freeNegLaplacian_domain f⟩ : freeNegLaplacian.domain) =
        h2EquivDomain f := Subtype.ext (coe_h2EquivDomain f).symm
    exact (hcongr freeNegLaplacian_eq_formOperator.symm hu_free
      (h2ToL2_mem_freeNegLaplacian_domain f)).trans (congrArg freeNegLaplacian hsub)
  rw [hlap_eq] at hfx
  refine MagneticSchrodinger.formOperator_apply_eq h1ToL2_injective denseRange_h1ToL2 _ hx
    fun v ↦ ?_
  have hp : potentialForm W hW v x = ⟪h1ToL2 v, mulBoundedRealCLM W hW_top (h1ToL2 x)⟫_ℂ := by
    rw [potentialForm_eq_integral, inner_mulBoundedRealCLM_eq_integral]
  simp only [schrodingerForm_apply, hp, hx, inner_add_right, hfx v]

/-! ### Section 3: Static and Spacetime `H²`-Based Colombeau Spaces -/

/-- `ε`-indexed family `(u_ε)_{ε ∈ (0, 1]}` in `H²(ℝ³)`. -/
abbrev H2Net : Type := Set.Ioc (0 : ℝ) 1 → H2R3

/-- Moderate `H²(ℝ³)` net (`\mathcal{E}_{H^2}(ℝ³)`, `\eqref{eq:EH2}`): `‖u_ε‖_{H²} = O(ε^{-N})`. -/
@[expose] def IsModerateH2Net (u : H2Net) : Prop :=
  ∃ N : ℕ, ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ hε : ε ∈ Set.Ioc 0 1,
    ‖u ⟨ε, hε⟩‖ ≤ C * ε ^ (-(N : ℤ))

/-- Negligible `H²(ℝ³)` net (`\mathcal{N}_{H^2}(ℝ³)`, Eq. `(A.5)`, `main.tex`, lines 1195–1202):
`‖u_ε‖_{H²} = O(ε^M)` for all
`M ∈ ℕ`. -/
@[expose] def IsNegligibleH2Net (u : H2Net) : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ hε : ε ∈ Set.Ioc 0 1, ‖u ⟨ε, hε⟩‖ ≤ C * ε ^ M

theorem zpow_neg_nat_mono {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {N₁ N₂ : ℕ}
    (h : N₁ ≤ N₂) : ε ^ (-(N₁ : ℤ)) ≤ ε ^ (-(N₂ : ℤ)) :=
  zpow_le_zpow_right_of_le_one₀ hε0 hε1 (by omega)

/-- Submodule `\mathcal{E}_{H^2}(ℝ³)` of moderate `H²(ℝ³)` nets. -/
@[expose] def moderateH2Submodule : Submodule ℂ H2Net where
  carrier := {u | IsModerateH2Net u}
  zero_mem' := ⟨0, 0, Eventually.of_forall fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro u v ⟨N₁, C₁, hu⟩ ⟨N₂, C₂, hv⟩
    set Nm : ℕ := max N₁ N₂
    refine ⟨Nm, max C₁ 0 + max C₂ 0, ?_⟩
    filter_upwards [hu, hv] with ε h₁ h₂ hε
    have hz₁ : ε ^ (-(N₁ : ℤ)) ≤ ε ^ (-(Nm : ℤ)) :=
      zpow_neg_nat_mono hε.1 hε.2 (le_max_left N₁ N₂)
    have hz₂ : ε ^ (-(N₂ : ℤ)) ≤ ε ^ (-(Nm : ℤ)) :=
      zpow_neg_nat_mono hε.1 hε.2 (le_max_right N₁ N₂)
    have hp₁ : 0 ≤ ε ^ (-(N₁ : ℤ)) := zpow_nonneg hε.1.le _
    have hp₂ : 0 ≤ ε ^ (-(N₂ : ℤ)) := zpow_nonneg hε.1.le _
    calc ‖u ⟨ε, hε⟩ + v ⟨ε, hε⟩‖ ≤ ‖u ⟨ε, hε⟩‖ + ‖v ⟨ε, hε⟩‖ := norm_add_le _ _
      _ ≤ C₁ * ε ^ (-(N₁ : ℤ)) + C₂ * ε ^ (-(N₂ : ℤ)) := add_le_add (h₁ hε) (h₂ hε)
      _ ≤ max C₁ 0 * ε ^ (-(Nm : ℤ)) + max C₂ 0 * ε ^ (-(Nm : ℤ)) :=
          add_le_add
            ((mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hp₁).trans
              (mul_le_mul_of_nonneg_left hz₁ (le_max_right C₁ 0)))
            ((mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hp₂).trans
              (mul_le_mul_of_nonneg_left hz₂ (le_max_right C₂ 0)))
      _ = (max C₁ 0 + max C₂ 0) * ε ^ (-(Nm : ℤ)) := by ring
  smul_mem' := by
    rintro c u ⟨N, C, hu⟩
    refine ⟨N, ‖c‖ * max C 0, ?_⟩
    filter_upwards [hu] with ε h₁ hε
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((h₁ hε).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (zpow_nonneg hε.1.le _)))
      (norm_nonneg c)

/-- Submodule `\mathcal{N}_{H^2}(ℝ³)` of negligible `H²(ℝ³)` nets. -/
@[expose] def negligibleH2Submodule : Submodule ℂ H2Net where
  carrier := {u | IsNegligibleH2Net u}
  zero_mem' M := ⟨0, Eventually.of_forall fun _ _ ↦ by simp⟩
  add_mem' := by
    intro u v hu hv M
    obtain ⟨C₁, h₁⟩ := hu M; obtain ⟨C₂, h₂⟩ := hv M
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [h₁, h₂] with ε huε hvε hε
    calc ‖u ⟨ε, hε⟩ + v ⟨ε, hε⟩‖ ≤ ‖u ⟨ε, hε⟩‖ + ‖v ⟨ε, hε⟩‖ := norm_add_le _ _
      _ ≤ C₁ * ε ^ M + C₂ * ε ^ M := add_le_add (huε hε) (hvε hε)
      _ = (C₁ + C₂) * ε ^ M := by ring
  smul_mem' := by
    intro c u hu M
    obtain ⟨C, h₁⟩ := hu M
    refine ⟨‖c‖ * max C 0, ?_⟩
    filter_upwards [h₁] with ε huε hε
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((huε hε).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hε.1.le M)))
      (norm_nonneg c)

theorem negligible_le_moderateH2 : negligibleH2Submodule ≤ moderateH2Submodule := by
  intro u hu
  obtain ⟨C, hC⟩ := hu 0
  refine ⟨0, C, ?_⟩
  filter_upwards [hC] with ε hε_bd hε
  simpa using hε_bd hε

/-- Static `H²`-based Colombeau generalized function space
`\mathcal{G}_{H^2}(ℝ³) = \mathcal{E}_{H^2}(ℝ³) / \mathcal{N}_{H^2}(ℝ³)` (Eq. `(A.6)`,
`main.tex`, lines 1204–1206). -/
abbrev ColombeauH2Space : Type :=
  moderateH2Submodule ⧸ negligibleH2Submodule.comap moderateH2Submodule.subtype

/-- Canonical Colombeau embedding `a ↦ [(a * ρ_ε)]` of `L²(ℝ³)` into `\mathcal{G}_{H^2}(ℝ³)`. -/
def embedL2InColombeauH2 (ρ : 𝓢(R3, ℝ)) (a : L2R3) : ColombeauH2Space :=
  Submodule.Quotient.mk ⟨fun ε ↦ mollifyInitH2 ρ a ε.1, 2,
    ‖freeResolventH2CLM 1 one_pos‖ *
      ((∫ z : R3, ‖negLapSchwartzReal ρ z‖) + ∫ z : R3, ‖ρ z‖) * ‖a‖,
    Eventually.of_forall fun _ hε ↦ norm_mollifyInitH2_le ρ a hε.1 hε.2⟩

private def deltaLapKernelL2 (φ : 𝓢(R3, ℝ)) (ε : Set.Ioc (0 : ℝ) 1) : L2R3 :=
  ((ε.1 ^ (-7 / 2 : ℝ) : ℝ) : ℂ) •
      dilationL2 ε.1 ε.2.1
        (((negLapSchwartzReal φ).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2
          MeasureTheory.volume) +
    ((ε.1 ^ (-3 / 2 : ℝ) : ℝ) : ℂ) •
      dilationL2 ε.1 ε.2.1
        ((φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2 MeasureTheory.volume)

private theorem norm_deltaLapKernelL2_le (φ : 𝓢(R3, ℝ)) (ε : Set.Ioc (0 : ℝ) 1) :
    ‖deltaLapKernelL2 φ ε‖ ≤
      (‖((negLapSchwartzReal φ).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2
          MeasureTheory.volume‖ +
        ‖(φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2 MeasureTheory.volume‖) *
        ε.1 ^ (-4 : ℤ) := by
  have hr1 : ε.1 ^ (-7 / 2 : ℝ) ≤ ε.1 ^ (-4 : ℤ) := by
    rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_ge ε.2.1 ε.2.2 (by norm_num)
  have hr2 : ε.1 ^ (-3 / 2 : ℝ) ≤ ε.1 ^ (-4 : ℤ) := by
    rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_ge ε.2.1 ε.2.2 (by norm_num)
  dsimp only [deltaLapKernelL2]
  calc _ ≤ _ + _ := norm_add_le _ _
    _ = ε.1 ^ (-7 / 2 : ℝ) *
          ‖((negLapSchwartzReal φ).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2
            MeasureTheory.volume‖ +
        ε.1 ^ (-3 / 2 : ℝ) *
          ‖(φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2 MeasureTheory.volume‖ := by
        rw [norm_smul, norm_smul, (dilationL2 ε.1 ε.2.1).norm_map, (dilationL2 ε.1 ε.2.1).norm_map,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos ε.2.1 _).le,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos ε.2.1 _).le]
    _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right hr1
          (norm_nonneg (((negLapSchwartzReal φ).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2
            MeasureTheory.volume)),
          mul_le_mul_of_nonneg_right hr2
          (norm_nonneg ((φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2 MeasureTheory.volume))]

/-- Canonical Colombeau embedding `[(δ * φ_ε)]` of the Dirac `δ` distribution into
`\mathcal{G}_{H^2}(ℝ³)` (Eq. `(A.10)`, `main.tex`, lines 1256–1258). -/
def embedDeltaInColombeauH2 (φ : 𝓢(R3, ℝ)) : ColombeauH2Space :=
  Submodule.Quotient.mk ⟨fun ε ↦ freeResolventH2CLM 1 one_pos (deltaLapKernelL2 φ ε), 4,
    ‖freeResolventH2CLM 1 one_pos‖ *
      (‖((negLapSchwartzReal φ).postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2
          MeasureTheory.volume‖ +
        ‖(φ.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM).toLp 2 MeasureTheory.volume‖),
    Eventually.of_forall fun ε hε ↦
      ((freeResolventH2CLM 1 one_pos).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (norm_deltaLapKernelL2_le φ ⟨ε, hε⟩)
          (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Non-triviality of the static `H²`-based Colombeau quotient space `ColombeauH2Space`. -/
scoped instance instNontrivialColombeauH2Space : Nontrivial ColombeauH2Space := by
  let ind0 : L2R3 := indicatorConstLp 2 (s := Metric.ball (0 : R3) 1) measurableSet_ball
    (measure_ball_lt_top (x := (0 : R3)) (r := 1)).ne (1 : ℂ)
  let g₀ : H2R3 := freeResolventH2CLM 1 one_pos ind0
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    have hl2 : h2ToL2 g₀ = 0 := by rw [h0, map_zero]
    dsimp only [g₀] at hl2
    have happ := congrArg (freeShiftedLaplacianCLE 1 one_pos)
      (h2ToL2_injective (hl2.trans (map_zero h2ToL2).symm))
    simp only [map_zero] at happ
    have hinv : freeShiftedLaplacianCLE 1 one_pos (freeResolventH2CLM 1 one_pos ind0) = ind0 := by
      rw [← freeShiftedLaplacianCLE_symm_apply one_pos]
      exact (freeShiftedLaplacianCLE 1 one_pos).apply_symm_apply ind0
    rw [hinv] at happ
    have hpos : (0 : ℝ) < ‖ind0‖ := by
      dsimp only [ind0]
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul,
        Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
        one_mul, ENNReal.toReal_ofReal (by positivity)]
      positivity
    rw [happ, norm_zero] at hpos; exact lt_irrefl 0 hpos
  let c_net : moderateH2Submodule := ⟨fun _ ↦ g₀, 0, ‖g₀‖, Eventually.of_forall fun _ _ ↦ by simp⟩
  refine ⟨⟨Submodule.Quotient.mk c_net, 0, ?_⟩⟩
  intro heq
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at heq
  obtain ⟨C, hC⟩ := heq 1
  have hlim : Tendsto (fun ε : ℝ ↦ C * ε ^ 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.tendsto (0 : ℝ)).const_mul C).mono_left nhdsWithin_le_nhds
  have hev := (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hg₀_ne))).and
    (hC.and (Ioc_mem_nhdsGT zero_lt_one))
  obtain ⟨ε, hlt, hbd, hε⟩ := hev.exists
  have hbd' : ‖g₀‖ ≤ C * ε ^ 1 := hbd hε
  linarith

/-- Bounded `C([0, T), H²(ℝ³)) ∩ C¹([0, T), L²(ℝ³))` spacetime trajectory (`main.tex`,
lines 1161–1177). -/
@[ext]
structure SpacetimeC1H2 (T : ℝ) where
  /-- Spatial `H²(ℝ³)` trajectory `t ↦ u(t)`. -/
  val : ℝ → H2R3
  /-- Strong `L²(ℝ³)` time-derivative curve `t ↦ ∂_t u(t)`. -/
  dt : ℝ → L2R3
  /-- Continuity of `val` on `[0, T)` with respect to the `H²(ℝ³)` norm. -/
  continuousOn_val : ContinuousOn val (Set.Ico 0 T)
  /-- Continuity of `dt` on `[0, T)` with respect to the `L²(ℝ³)` norm. -/
  continuousOn_dt : ContinuousOn dt (Set.Ico 0 T)
  /-- Differentiability of `s ↦ h2ToL2 (val s)` within `[0, T)` with derivative `dt t`. -/
  hasDerivWithinAt_Ico : ∀ t ∈ Set.Ico 0 T,
    HasDerivWithinAt (fun s ↦ h2ToL2 (val s)) (dt t) (Set.Ico 0 T) t
  /-- Uniform boundedness of `t ↦ ‖val t‖_{H²}` on `[0, T)`. -/
  bddAbove_val : BddAbove ((fun t ↦ ‖val t‖) '' Set.Ico 0 T)
  /-- Uniform boundedness of `t ↦ ‖dt t‖_{L²}` on `[0, T)`. -/
  bddAbove_dt : BddAbove ((fun t ↦ ‖dt t‖) '' Set.Ico 0 T)

private theorem bddAbove_add_norm {X : Type*} [SeminormedAddCommGroup X] {s : Set ℝ}
    {f g : ℝ → X} (hf : BddAbove ((fun t ↦ ‖f t‖) '' s))
    (hg : BddAbove ((fun t ↦ ‖g t‖) '' s)) :
    BddAbove ((fun t ↦ ‖f t + g t‖) '' s) := by
  obtain ⟨M₁, h₁⟩ := hf; obtain ⟨M₂, h₂⟩ := hg
  refine ⟨M₁ + M₂, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  exact (norm_add_le _ _).trans (add_le_add (h₁ ⟨t, ht, rfl⟩) (h₂ ⟨t, ht, rfl⟩))

private theorem bddAbove_smul_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {s : Set ℝ} (c : ℂ) {f : ℝ → X} (hf : BddAbove ((fun t ↦ ‖f t‖) '' s)) :
    BddAbove ((fun t ↦ ‖c • f t‖) '' s) := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨‖c‖ * max M 0, ?_⟩; rintro _ ⟨t, ht, rfl⟩
  dsimp only; rw [norm_smul]
  exact mul_le_mul_of_nonneg_left ((hM ⟨t, ht, rfl⟩).trans (le_max_left M 0)) (norm_nonneg c)

/-- Pointwise additive commutative group structure on `SpacetimeC1H2 T`. -/
scoped instance instAddCommGroupSpacetimeC1H2 (T : ℝ) : AddCommGroup (SpacetimeC1H2 T) where
  zero := ⟨fun _ ↦ 0, fun _ ↦ 0, continuousOn_const, continuousOn_const,
    fun t _ ↦ (hasDerivWithinAt_const t (Set.Ico 0 T) (0 : L2R3)).congr
      (fun _ _ ↦ map_zero h2ToL2) (map_zero h2ToL2),
    ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩, ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩⟩
  add u v := ⟨fun s ↦ u.val s + v.val s, fun s ↦ u.dt s + v.dt s,
    u.continuousOn_val.add v.continuousOn_val, u.continuousOn_dt.add v.continuousOn_dt,
    fun t ht ↦ ((u.hasDerivWithinAt_Ico t ht).add (v.hasDerivWithinAt_Ico t ht)).congr
      (fun s _ ↦ map_add h2ToL2 (u.val s) (v.val s))
      (map_add h2ToL2 (u.val t) (v.val t)),
    by exact bddAbove_add_norm u.bddAbove_val v.bddAbove_val,
    by exact bddAbove_add_norm u.bddAbove_dt v.bddAbove_dt⟩
  neg u := ⟨fun s ↦ -u.val s, fun s ↦ -u.dt s, u.continuousOn_val.neg, u.continuousOn_dt.neg,
    fun t ht ↦ (u.hasDerivWithinAt_Ico t ht).neg.congr
      (fun s _ ↦ map_neg h2ToL2 (u.val s)) (map_neg h2ToL2 (u.val t)),
    by obtain ⟨M, hM⟩ := u.bddAbove_val; refine ⟨M, ?_⟩
       rintro _ ⟨t, ht, rfl⟩; simp only [norm_neg]; exact hM ⟨t, ht, rfl⟩,
    by obtain ⟨M, hM⟩ := u.bddAbove_dt; refine ⟨M, ?_⟩
       rintro _ ⟨t, ht, rfl⟩; simp only [norm_neg]; exact hM ⟨t, ht, rfl⟩⟩
  sub u v := ⟨fun s ↦ u.val s - v.val s, fun s ↦ u.dt s - v.dt s,
    u.continuousOn_val.sub v.continuousOn_val, u.continuousOn_dt.sub v.continuousOn_dt,
    fun t ht ↦ ((u.hasDerivWithinAt_Ico t ht).sub (v.hasDerivWithinAt_Ico t ht)).congr
      (fun s _ ↦ map_sub h2ToL2 (u.val s) (v.val s))
      (map_sub h2ToL2 (u.val t) (v.val t)),
    by obtain ⟨M₁, h₁⟩ := u.bddAbove_val; obtain ⟨M₂, h₂⟩ := v.bddAbove_val
       refine ⟨M₁ + M₂, ?_⟩; rintro _ ⟨t, ht, rfl⟩
       exact (_root_.norm_sub_le _ _).trans (add_le_add (h₁ ⟨t, ht, rfl⟩) (h₂ ⟨t, ht, rfl⟩)),
    by obtain ⟨M₁, h₁⟩ := u.bddAbove_dt; obtain ⟨M₂, h₂⟩ := v.bddAbove_dt
       refine ⟨M₁ + M₂, ?_⟩; rintro _ ⟨t, ht, rfl⟩
       exact (_root_.norm_sub_le _ _).trans (add_le_add (h₁ ⟨t, ht, rfl⟩) (h₂ ⟨t, ht, rfl⟩))⟩
  nsmul n u := ⟨fun s ↦ n • u.val s, fun s ↦ n • u.dt s,
    (continuous_const_smul (n : ℂ)).comp_continuousOn u.continuousOn_val |>.congr fun _ _ ↦ by
      simp [Nat.cast_smul_eq_nsmul],
    (continuous_const_smul (n : ℂ)).comp_continuousOn u.continuousOn_dt |>.congr fun _ _ ↦ by
      simp [Nat.cast_smul_eq_nsmul],
    fun t ht ↦ (((u.hasDerivWithinAt_Ico t ht).const_smul (n : ℂ)).congr
      (fun s _ ↦ by change h2ToL2 (n • u.val s) = (n : ℂ) • h2ToL2 (u.val s)
                    rw [map_nsmul, Nat.cast_smul_eq_nsmul])
      (by change h2ToL2 (n • u.val t) = (n : ℂ) • h2ToL2 (u.val t)
          rw [map_nsmul, Nat.cast_smul_eq_nsmul])).congr_deriv
      (Nat.cast_smul_eq_nsmul ℂ n (u.dt t)),
    by simpa [Nat.cast_smul_eq_nsmul] using bddAbove_smul_norm (n : ℂ) u.bddAbove_val,
    by simpa [Nat.cast_smul_eq_nsmul] using bddAbove_smul_norm (n : ℂ) u.bddAbove_dt⟩
  zsmul z u := ⟨fun s ↦ z • u.val s, fun s ↦ z • u.dt s,
    (continuous_const_smul (z : ℂ)).comp_continuousOn u.continuousOn_val |>.congr fun _ _ ↦ by
      simp [Int.cast_smul_eq_zsmul],
    (continuous_const_smul (z : ℂ)).comp_continuousOn u.continuousOn_dt |>.congr fun _ _ ↦ by
      simp [Int.cast_smul_eq_zsmul],
    fun t ht ↦ (((u.hasDerivWithinAt_Ico t ht).const_smul (z : ℂ)).congr
      (fun s _ ↦ by change h2ToL2 (z • u.val s) = (z : ℂ) • h2ToL2 (u.val s)
                    rw [map_zsmul, Int.cast_smul_eq_zsmul])
      (by change h2ToL2 (z • u.val t) = (z : ℂ) • h2ToL2 (u.val t)
          rw [map_zsmul, Int.cast_smul_eq_zsmul])).congr_deriv
      (Int.cast_smul_eq_zsmul ℂ z (u.dt t)),
    by simpa [Int.cast_smul_eq_zsmul] using bddAbove_smul_norm (z : ℂ) u.bddAbove_val,
    by simpa [Int.cast_smul_eq_zsmul] using bddAbove_smul_norm (z : ℂ) u.bddAbove_dt⟩
  add_assoc _ _ _ := SpacetimeC1H2.ext (funext fun _ ↦ add_assoc _ _ _)
    (funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := SpacetimeC1H2.ext (funext fun _ ↦ zero_add _) (funext fun _ ↦ zero_add _)
  add_zero _ := SpacetimeC1H2.ext (funext fun _ ↦ add_zero _) (funext fun _ ↦ add_zero _)
  add_comm _ _ := SpacetimeC1H2.ext (funext fun _ ↦ add_comm _ _) (funext fun _ ↦ add_comm _ _)
  neg_add_cancel _ := SpacetimeC1H2.ext (funext fun _ ↦ neg_add_cancel _)
    (funext fun _ ↦ neg_add_cancel _)
  sub_eq_add_neg _ _ := SpacetimeC1H2.ext (funext fun _ ↦ sub_eq_add_neg _ _)
    (funext fun _ ↦ sub_eq_add_neg _ _)
  nsmul_zero _ := SpacetimeC1H2.ext (funext fun _ ↦ zero_smul ℕ _)
    (funext fun _ ↦ zero_smul ℕ _)
  nsmul_succ n _ := SpacetimeC1H2.ext (funext fun _ ↦ succ_nsmul _ n)
    (funext fun _ ↦ succ_nsmul _ n)
  zsmul_zero' _ := SpacetimeC1H2.ext (funext fun _ ↦ zero_smul ℤ _)
    (funext fun _ ↦ zero_smul ℤ _)
  zsmul_succ' n _ := SpacetimeC1H2.ext (funext fun _ ↦ SubNegMonoid.zsmul_succ' n _)
    (funext fun _ ↦ SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := SpacetimeC1H2.ext (funext fun _ ↦ SubNegMonoid.zsmul_neg' n _)
    (funext fun _ ↦ SubNegMonoid.zsmul_neg' n _)

/-- Pointwise `ℂ`-module structure on `SpacetimeC1H2 T`. -/
scoped instance instModuleSpacetimeC1H2 (T : ℝ) : Module ℂ (SpacetimeC1H2 T) where
  smul c u := ⟨fun s ↦ c • u.val s, fun s ↦ c • u.dt s,
    (continuous_const_smul c).comp_continuousOn u.continuousOn_val,
    (continuous_const_smul c).comp_continuousOn u.continuousOn_dt,
    fun t ht ↦ ((u.hasDerivWithinAt_Ico t ht).const_smul c).congr
      (fun s _ ↦ map_smul h2ToL2 c (u.val s))
      (map_smul h2ToL2 c (u.val t)),
    by exact bddAbove_smul_norm c u.bddAbove_val,
    by exact bddAbove_smul_norm c u.bddAbove_dt⟩
  one_smul _ := SpacetimeC1H2.ext (funext fun _ ↦ one_smul ℂ _) (funext fun _ ↦ one_smul ℂ _)
  mul_smul _ _ _ := SpacetimeC1H2.ext (funext fun _ ↦ mul_smul _ _ _)
    (funext fun _ ↦ mul_smul _ _ _)
  smul_zero _ := SpacetimeC1H2.ext (funext fun _ ↦ smul_zero _) (funext fun _ ↦ smul_zero _)
  smul_add _ _ _ := SpacetimeC1H2.ext (funext fun _ ↦ smul_add _ _ _)
    (funext fun _ ↦ smul_add _ _ _)
  add_smul _ _ _ := SpacetimeC1H2.ext (funext fun _ ↦ add_smul _ _ _)
    (funext fun _ ↦ add_smul _ _ _)
  zero_smul _ := SpacetimeC1H2.ext (funext fun _ ↦ zero_smul ℂ _) (funext fun _ ↦ zero_smul ℂ _)

@[simp] theorem SpacetimeC1H2.zero_val (T t : ℝ) : (0 : SpacetimeC1H2 T).val t = 0 := rfl
@[simp] theorem SpacetimeC1H2.zero_dt (T t : ℝ) : (0 : SpacetimeC1H2 T).dt t = 0 := rfl
@[simp] theorem SpacetimeC1H2.add_val {T : ℝ} (u v : SpacetimeC1H2 T) (t : ℝ) :
    (u + v).val t = u.val t + v.val t := rfl
@[simp] theorem SpacetimeC1H2.add_dt {T : ℝ} (u v : SpacetimeC1H2 T) (t : ℝ) :
    (u + v).dt t = u.dt t + v.dt t := rfl
@[simp] theorem SpacetimeC1H2.sub_val {T : ℝ} (u v : SpacetimeC1H2 T) (t : ℝ) :
    (u - v).val t = u.val t - v.val t := rfl
@[simp] theorem SpacetimeC1H2.sub_dt {T : ℝ} (u v : SpacetimeC1H2 T) (t : ℝ) :
    (u - v).dt t = u.dt t - v.dt t := rfl
@[simp] theorem SpacetimeC1H2.smul_val {T : ℝ} (c : ℂ) (u : SpacetimeC1H2 T) (t : ℝ) :
    (c • u).val t = c • u.val t := rfl
@[simp] theorem SpacetimeC1H2.smul_dt {T : ℝ} (c : ℂ) (u : SpacetimeC1H2 T) (t : ℝ) :
    (c • u).dt t = c • u.dt t := rfl

/-- Spacetime `C¹, H²` seminorm
`\max\{\sup_{[0, T)} \|u(t)\|_{H^2}, \sup_{[0, T)} \|\partial_t u(t)\|_2\}` (Eq. `(A.1)`,
`main.tex`, lines 1167–1170). -/
@[expose] def spacetimeSeminorm (T : ℝ) (u : SpacetimeC1H2 T) : ℝ :=
  max (sSup ((fun t ↦ ‖u.val t‖) '' Set.Ico 0 T)) (sSup ((fun t ↦ ‖u.dt t‖) '' Set.Ico 0 T))

theorem spacetimeSeminorm_def (T : ℝ) (u : SpacetimeC1H2 T) :
    spacetimeSeminorm T u =
      max (sSup ((fun t ↦ ‖u.val t‖) '' Set.Ico 0 T))
        (sSup ((fun t ↦ ‖u.dt t‖) '' Set.Ico 0 T)) := rfl

theorem spacetimeSeminorm_nonneg {T : ℝ} (hT : 0 < T) (u : SpacetimeC1H2 T) :
    0 ≤ spacetimeSeminorm T u :=
  (norm_nonneg (u.val 0)).trans <|
    (le_csSup u.bddAbove_val ⟨0, Set.left_mem_Ico.mpr hT, rfl⟩).trans (le_max_left _ _)

theorem spacetimeSeminorm_zero {T : ℝ} (hT : 0 < T) :
    spacetimeSeminorm T (0 : SpacetimeC1H2 T) = 0 := by
  have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
  refine le_antisymm (max_le (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_))
    (spacetimeSeminorm_nonneg hT 0) <;> (rintro _ ⟨t, _, rfl⟩; simp)

theorem spacetimeSeminorm_add_le {T : ℝ} (hT : 0 < T) (u v : SpacetimeC1H2 T) :
    spacetimeSeminorm T (u + v) ≤ spacetimeSeminorm T u + spacetimeSeminorm T v := by
  have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
  refine max_le (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_)
  · rintro _ ⟨t, ht, rfl⟩; simp only [SpacetimeC1H2.add_val]
    exact (norm_add_le _ _).trans (add_le_add
      ((le_csSup u.bddAbove_val ⟨t, ht, rfl⟩).trans (le_max_left _ _))
      ((le_csSup v.bddAbove_val ⟨t, ht, rfl⟩).trans (le_max_left _ _)))
  · rintro _ ⟨t, ht, rfl⟩; simp only [SpacetimeC1H2.add_dt]
    exact (norm_add_le _ _).trans (add_le_add
      ((le_csSup u.bddAbove_dt ⟨t, ht, rfl⟩).trans (le_max_right _ _))
      ((le_csSup v.bddAbove_dt ⟨t, ht, rfl⟩).trans (le_max_right _ _)))

theorem spacetimeSeminorm_smul_le {T : ℝ} (hT : 0 < T) (c : ℂ) (u : SpacetimeC1H2 T) :
    spacetimeSeminorm T (c • u) ≤ ‖c‖ * spacetimeSeminorm T u := by
  have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
  refine max_le (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_)
  · rintro _ ⟨t, ht, rfl⟩; simp only [SpacetimeC1H2.smul_val, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((le_csSup u.bddAbove_val ⟨t, ht, rfl⟩).trans (le_max_left _ _)) (norm_nonneg c)
  · rintro _ ⟨t, ht, rfl⟩; simp only [SpacetimeC1H2.smul_dt, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((le_csSup u.bddAbove_dt ⟨t, ht, rfl⟩).trans (le_max_right _ _)) (norm_nonneg c)

/-- `ε`-indexed spacetime net `(u_ε)_{ε ∈ (0, 1]}` on `[0, T) × ℝ³`. -/
abbrev SpacetimeNet (T : ℝ) : Type := Set.Ioc (0 : ℝ) 1 → SpacetimeC1H2 T

/-- Moderate spacetime net (`\mathcal{E}_{C^1, H^2}([0, T) × ℝ³)`, Eq. `(A.1)`, `main.tex`,
lines 1167–1170). -/
@[expose] def IsModerateSpacetimeNet (T : ℝ) (u : SpacetimeNet T) : Prop :=
  ∃ N : ℕ, ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ hε : ε ∈ Set.Ioc 0 1,
    spacetimeSeminorm T (u ⟨ε, hε⟩) ≤ C * ε ^ (-(N : ℤ))

/-- Negligible spacetime net (`\mathcal{N}_{C^1, H^2}([0, T) × ℝ³)`, Eq. `(A.2)`, `main.tex`,
lines 1174–1177). -/
@[expose] def IsNegligibleSpacetimeNet (T : ℝ) (u : SpacetimeNet T) : Prop :=
  ∀ M : ℕ, ∃ C : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ hε : ε ∈ Set.Ioc 0 1,
    spacetimeSeminorm T (u ⟨ε, hε⟩) ≤ C * ε ^ M

/-- Submodule `\mathcal{E}_{C^1, H^2}([0, T) × ℝ³)` of moderate spacetime nets (`0 < T`). -/
@[expose] def moderateSpacetimeSubmodule (T : ℝ) (hT : 0 < T) : Submodule ℂ (SpacetimeNet T) where
  carrier := {u | IsModerateSpacetimeNet T u}
  zero_mem' := ⟨0, 0, Eventually.of_forall fun _ _ ↦ by
    rw [Pi.zero_apply, spacetimeSeminorm_zero hT]; simp⟩
  add_mem' := by
    rintro u v ⟨N₁, C₁, hu⟩ ⟨N₂, C₂, hv⟩
    set Nm : ℕ := max N₁ N₂
    refine ⟨Nm, max C₁ 0 + max C₂ 0, ?_⟩
    filter_upwards [hu, hv] with ε h₁ h₂ hε
    have hz₁ : ε ^ (-(N₁ : ℤ)) ≤ ε ^ (-(Nm : ℤ)) :=
      zpow_neg_nat_mono hε.1 hε.2 (le_max_left N₁ N₂)
    have hz₂ : ε ^ (-(N₂ : ℤ)) ≤ ε ^ (-(Nm : ℤ)) :=
      zpow_neg_nat_mono hε.1 hε.2 (le_max_right N₁ N₂)
    have hp₁ : 0 ≤ ε ^ (-(N₁ : ℤ)) := zpow_nonneg hε.1.le _
    have hp₂ : 0 ≤ ε ^ (-(N₂ : ℤ)) := zpow_nonneg hε.1.le _
    calc spacetimeSeminorm T ((u + v) ⟨ε, hε⟩)
        ≤ spacetimeSeminorm T (u ⟨ε, hε⟩) + spacetimeSeminorm T (v ⟨ε, hε⟩) :=
          spacetimeSeminorm_add_le hT _ _
      _ ≤ C₁ * ε ^ (-(N₁ : ℤ)) + C₂ * ε ^ (-(N₂ : ℤ)) := add_le_add (h₁ hε) (h₂ hε)
      _ ≤ max C₁ 0 * ε ^ (-(Nm : ℤ)) + max C₂ 0 * ε ^ (-(Nm : ℤ)) :=
          add_le_add
            ((mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hp₁).trans
              (mul_le_mul_of_nonneg_left hz₁ (le_max_right C₁ 0)))
            ((mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hp₂).trans
              (mul_le_mul_of_nonneg_left hz₂ (le_max_right C₂ 0)))
      _ = (max C₁ 0 + max C₂ 0) * ε ^ (-(Nm : ℤ)) := by ring
  smul_mem' := by
    rintro c u ⟨N, C, hu⟩
    refine ⟨N, ‖c‖ * max C 0, ?_⟩
    filter_upwards [hu] with ε h₁ hε
    calc spacetimeSeminorm T ((c • u) ⟨ε, hε⟩)
        ≤ ‖c‖ * spacetimeSeminorm T (u ⟨ε, hε⟩) := spacetimeSeminorm_smul_le hT c _
      _ ≤ ‖c‖ * (max C 0 * ε ^ (-(N : ℤ))) :=
          mul_le_mul_of_nonneg_left
            ((h₁ hε).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (zpow_nonneg hε.1.le _)))
            (norm_nonneg c)
      _ = _ := by ring

/-- Submodule `\mathcal{N}_{C^1, H^2}([0, T) × ℝ³)` of negligible spacetime nets (`0 < T`). -/
@[expose] def negligibleSpacetimeSubmodule (T : ℝ) (hT : 0 < T) : Submodule ℂ (SpacetimeNet T) where
  carrier := {u | IsNegligibleSpacetimeNet T u}
  zero_mem' M := ⟨0, Eventually.of_forall fun _ _ ↦ by
    rw [Pi.zero_apply, spacetimeSeminorm_zero hT]; simp⟩
  add_mem' := by
    intro u v hu hv M
    obtain ⟨C₁, h₁⟩ := hu M; obtain ⟨C₂, h₂⟩ := hv M
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [h₁, h₂] with ε huε hvε hε
    calc spacetimeSeminorm T ((u + v) ⟨ε, hε⟩)
        ≤ spacetimeSeminorm T (u ⟨ε, hε⟩) + spacetimeSeminorm T (v ⟨ε, hε⟩) :=
          spacetimeSeminorm_add_le hT _ _
      _ ≤ C₁ * ε ^ M + C₂ * ε ^ M := add_le_add (huε hε) (hvε hε)
      _ = (C₁ + C₂) * ε ^ M := by ring
  smul_mem' := by
    intro c u hu M
    obtain ⟨C, h₁⟩ := hu M
    refine ⟨‖c‖ * max C 0, ?_⟩
    filter_upwards [h₁] with ε huε hε
    calc spacetimeSeminorm T ((c • u) ⟨ε, hε⟩)
        ≤ ‖c‖ * spacetimeSeminorm T (u ⟨ε, hε⟩) := spacetimeSeminorm_smul_le hT c _
      _ ≤ ‖c‖ * (max C 0 * ε ^ M) :=
          mul_le_mul_of_nonneg_left
            ((huε hε).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hε.1.le M)))
            (norm_nonneg c)
      _ = _ := by ring

theorem negligible_le_moderateSpacetime {T : ℝ} (hT : 0 < T) :
    negligibleSpacetimeSubmodule T hT ≤ moderateSpacetimeSubmodule T hT := by
  intro u hu
  obtain ⟨C, hC⟩ := hu 0
  refine ⟨0, C, ?_⟩
  filter_upwards [hC] with ε hε_bd hε
  simpa using hε_bd hε

/-- Spacetime Colombeau quotient space
`\mathcal{G}_{C^1, H^2}([0, T) × ℝ³) = \mathcal{E}_{C^1, H^2} / \mathcal{N}_{C^1, H^2}`
(`\eqref{eq:Gquotient}`). -/
abbrev ColombeauSpacetimeSpace (T : ℝ) (hT : 0 < T) : Type :=
  moderateSpacetimeSubmodule T hT ⧸
    (negligibleSpacetimeSubmodule T hT).comap (moderateSpacetimeSubmodule T hT).subtype

theorem nontrivial_colombeauSpacetimeSpace {T : ℝ} (hT : 0 < T) :
    Nontrivial (ColombeauSpacetimeSpace T hT) := by
  obtain ⟨x, y, hxy⟩ := instNontrivialColombeauH2Space
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hdiff_not_neg : u.1 - v.1 ∉ negligibleH2Submodule := by
    intro hmem
    apply hxy
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_comap]
    exact hmem
  let w_h2 : H2Net := u.1 - v.1
  have hw_mod : IsModerateH2Net w_h2 := (moderateH2Submodule.sub_mem u.2 v.2)
  obtain ⟨N, C, hwC⟩ := hw_mod
  let st_net : SpacetimeNet T := fun ε ↦
    ⟨fun _ ↦ w_h2 ε, fun _ ↦ 0, continuousOn_const, continuousOn_const,
      fun t _ ↦ hasDerivWithinAt_const t (Set.Ico 0 T) (h2ToL2 (w_h2 ε)),
      ⟨‖w_h2 ε‖, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩,
      ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩⟩
  have hst_mod : st_net ∈ moderateSpacetimeSubmodule T hT := by
    refine ⟨N, max C 0, ?_⟩
    filter_upwards [hwC] with ε hε_bd hε
    have hne : (Set.Ico 0 T).Nonempty := Set.nonempty_Ico.mpr hT
    refine max_le (csSup_le (hne.image _) ?_) (csSup_le (hne.image _) ?_)
    · rintro _ ⟨_, _, rfl⟩
      exact (hε_bd hε).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (zpow_nonneg hε.1.le _))
    · rintro _ ⟨_, _, rfl⟩
      change ‖(0 : L2R3)‖ ≤ max C 0 * ε ^ (-(N : ℤ))
      rw [norm_zero]
      exact mul_nonneg (le_max_right C 0) (zpow_nonneg hε.1.le _)
  refine ⟨⟨Submodule.Quotient.mk ⟨st_net, hst_mod⟩, 0, ?_⟩⟩
  intro heq
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at heq
  refine hdiff_not_neg fun M ↦ ?_
  obtain ⟨C', hC'⟩ := heq M
  refine ⟨C', ?_⟩
  filter_upwards [hC'] with ε hε_bd hε
  have hle : ‖w_h2 ⟨ε, hε⟩‖ ≤ spacetimeSeminorm T (st_net ⟨ε, hε⟩) :=
    (le_csSup (st_net ⟨ε, hε⟩).bddAbove_val ⟨0, Set.left_mem_Ico.mpr hT, rfl⟩).trans
      (le_max_left _ _)
  exact hle.trans (hε_bd hε)

theorem sSup_image_Ico_eq_sSup_image_Icc {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    sSup (f '' Set.Ico 0 T) = sSup (f '' Set.Icc 0 T) := by
  have hb_cc : BddAbove (f '' Set.Icc 0 T) := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  have hb_co : BddAbove (f '' Set.Ico 0 T) := hb_cc.mono (Set.image_mono Set.Ico_subset_Icc_self)
  refine le_antisymm (csSup_le_csSup hb_cc ((Set.nonempty_Ico.mpr hT).image f)
    (Set.image_mono Set.Ico_subset_Icc_self)) ?_
  refine csSup_le ((Set.nonempty_Icc.mpr hT.le).image f) ?_
  rintro _ ⟨t, ht, rfl⟩
  have hcl : closure (Set.Ico (0 : ℝ) T) = Set.Icc 0 T := closure_Ico hT.ne
  have hf_cl : ContinuousOn f (closure (Set.Ico (0 : ℝ) T)) := hcl.symm ▸ hf
  have hmem_cl : f t ∈ closure (f '' Set.Ico 0 T) :=
    hf_cl.image_closure ⟨t, hcl.symm ▸ ht, rfl⟩
  exact isClosed_Iic.closure_subset_iff.mpr
    (by rintro _ ⟨s, hs, rfl⟩; exact le_csSup hb_co ⟨s, hs, rfl⟩) hmem_cl

end Papers.arxiv_2209_07207
