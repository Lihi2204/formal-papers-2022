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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2202_12942.QPWPT
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Operator Boundedness, Moyal Orthogonality, Reconstruction, and Reproducing Kernel for the QP-WPT

Formalizes the Hilbert-space operator norm, Moyal orthogonality, signal reconstruction, and
reproducing kernel characterization in Subsection 3.1 (`main.tex:366–483`) of
`main.tex` (`arXiv:2202.12942v1`), *"Quadratic phase wave packet
transform"*, by Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, and Altyn Urynbassarova,
under standard Lean axioms.

## Main declarations
* Operator norm: `qpwptCLM`, `coeFn_qpwptCLM`, `norm_qpwptCLM_apply`, `norm_qpwptCLM`.
* Moyal & energy (`\label{thm ortho}`, `\label{energy2}`): `integrable_qpwpt_mul_star`,
  `integral_qpwpt_mul_star`, `inner_qpwptCLM`, `integral_qpwpt_mul_star_same_wavelet`,
  `inner_qpwptCLM_same_wavelet`, `norm_qpwptCLM_sq`, `qpwptIsometry`,
  `inner_qpwptCLM_of_norm_eq_one`, `integral_norm_qpwpt_sq_of_norm_eq_one`,
  `integral_integral_norm_qpwpt_sq_of_norm_eq_one`.
* Reconstruction (`\label{th recon}`): `qpwptSynthesis`, `inner_qpwptSynthesis_right`,
  `qpwptSynthesis_qpwptCLM_apply`, `qpwptSynthesis_comp_qpwptCLM`, `qpwptSynthesis_qpwptCLM_inv`,
  `qpwptSynthesis_qpwptCLM_of_norm_eq_one`, `qpwptSynthesisFun`, `qpwptSynthesisFun_qpwpt_ae_eq`,
  `qpwptSynthesisFun_qpwpt_eq_of_continuous`, `qpwptSynthesisFun_qpwpt_ae_eq_of_norm_eq_one`,
  `qpwptSynthesisFun_qpwpt_eq_of_norm_eq_one`, `qpwptSynthesisFun_qpwpt_iterated_eq_of_norm_eq_one`.
* Reproducing kernel (`\label{thm rep ker}`): `qpwptReproKernel`, `qpwptReproKernel_eq_integral`,
  `qpwptReproKernel_eq_star_qpwpt`, `qpwpt_mul_norm_sq_eq_reproducing`,
  `qpwpt_reproducing_of_norm_eq_one`, `qpwpt_reproducing_iterated_of_norm_eq_one`,
  `exists_eq_qpwpt_iff_reproducing`.

## Source correspondence
Theorems 3.3, 3.5, 3.6, Remark 3.7 / Eq. (3.14), and Theorem 3.8; see
`README.md#formalization-notes` for `(‖ψ‖ ^ 2)⁻¹` and `2π`.
-/

public section

namespace Papers.arxiv_2202_12942

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate Complex

private lemma norm_exp_I_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma norm_exp_neg_I_ofReal (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private lemma star_exp_I_ofReal (r : ℝ) :
    star (Complex.exp (Complex.I * (r : ℂ))) = Complex.exp (-Complex.I * (r : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
private lemma exp_I_mul_exp_neg_I (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * Complex.exp (-Complex.I * (r : ℂ)) = 1 := by
  rw [← Complex.exp_add, show Complex.I * (r : ℂ) + -Complex.I * (r : ℂ) = 0 by ring,
    Complex.exp_zero]
private lemma exp_neg_I_mul_exp_I (r : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ)) * Complex.exp (Complex.I * (r : ℂ)) = 1 := by
  rw [mul_comm, exp_I_mul_exp_neg_I]
private lemma norm_qpwptAtom (μ : QPFTParam) (ψ : ℝ → ℂ) (ξ β α t : ℝ) :
    ‖qpwptAtom μ ψ ξ β α t‖ = Real.sqrt (|μ.b| / (2 * Real.pi)) * ‖dilateWavelet α ψ (t - β)‖ := by
  rw [qpwptAtom_apply, norm_mul, norm_mul, norm_star, norm_qpftConst, norm_exp_neg_I_ofReal,
    mul_one]
private lemma lp_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (u : Lp ℂ 2 ν) : ‖u‖ ^ 2 = ∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂ν := by
  apply (RCLike.ofReal_inj (K := ℂ)).mp
  rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, L2.inner_def, ← integral_ofReal]
  exact integral_congr_ae (.of_forall fun a ↦ by
    dsimp only; rw [RCLike.inner_apply, RCLike.mul_conj, RCLike.ofReal_pow])

/-! ### Theorem 3.3: Bounded Linear Operator on `L²(ℝ)` (`main.tex:366–374`) -/

private lemma norm_toLp_qpwpt (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) :
    ‖(memLp_qpwpt μ ψ f hα).toLp (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2)‖ = ‖ψ‖ * ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg ψ) (norm_nonneg f))).mp ?_
  rw [lp_norm_sq_eq_integral_sq, integral_congr_ae ((memLp_qpwpt μ ψ f hα).coeFn_toLp.mono
    fun q hq ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hq), integral_norm_qpwpt_sq, mul_pow]

/-- Continuous linear QP-WPT operator `qpwptCLM μ ψ hα : L²(ℝ, ℂ) →L[ℂ] L²(ℝ × ℝ, ℂ)` (`α > 0`). -/
def qpwptCLM (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_qpwpt μ ψ f hα).toLp (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2)
      map_add' := fun f₁ f₂ ↦ Lp.ext (by
        filter_upwards [(memLp_qpwpt μ ψ (f₁ + f₂) hα).coeFn_toLp,
          Lp.coeFn_add ((memLp_qpwpt μ ψ f₁ hα).toLp _) ((memLp_qpwpt μ ψ f₂ hα).toLp _),
          (memLp_qpwpt μ ψ f₁ hα).coeFn_toLp, (memLp_qpwpt μ ψ f₂ hα).coeFn_toLp] with q h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, qpwpt_apply, qpwpt_apply, qpwpt_apply, inner_add_right])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [(memLp_qpwpt μ ψ (c • f) hα).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_qpwpt μ ψ f hα).toLp _),
          (memLp_qpwpt μ ψ f hα).coeFn_toLp] with q h1 h2 h3
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, qpwpt_apply, qpwpt_apply,
          inner_smul_right]) }
    ‖ψ‖ (fun f ↦ (norm_toLp_qpwpt μ ψ f hα).le)

/-- Definitional unfolding of `qpwptCLM`. -/
theorem qpwptCLM_def (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    qpwptCLM μ ψ hα f =
      (memLp_qpwpt μ ψ f hα).toLp (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2) := by rfl

/-- Almost-everywhere evaluation of `qpwptCLM μ ψ hα f`. -/
theorem coeFn_qpwptCLM (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(qpwptCLM μ ψ hα f) : ℝ × ℝ → ℂ) =ᵐ[volume] fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2 :=
  (memLp_qpwpt μ ψ f hα).coeFn_toLp

/-- Exact `L²(ℝ × ℝ)` norm identity `‖qpwptCLM μ ψ hα f‖ = ‖ψ‖ * ‖f‖`. -/
@[simp, grind =]
theorem norm_qpwptCLM_apply (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (f : Lp ℂ 2 (volume : Measure ℝ)) : ‖qpwptCLM μ ψ hα f‖ = ‖ψ‖ * ‖f‖ :=
  norm_toLp_qpwpt μ ψ f hα

/-- Exact operator norm `‖qpwptCLM μ ψ hα‖ = ‖ψ‖` on `L²(ℝ, ℂ)`. -/
@[simp]
theorem norm_qpwptCLM (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) :
    ‖qpwptCLM μ ψ hα‖ = ‖ψ‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ) fun f ↦
    (norm_qpwptCLM_apply μ ψ hα f).le) ?_
  have h := (qpwptCLM μ ψ hα).le_opNorm Gabor.gaussianWindowLp
  rwa [norm_qpwptCLM_apply, Gabor.norm_gaussianWindowLp, mul_one, mul_one] at h

/-! ### Theorem 3.6: Moyal's Formula, Consequences, and Energy Conservation (`\label{thm ortho}`) -/

private def dilateWaveletLI (α : ℝ) (hα : 0 < α) :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun := dilateWaveletLp α hα
  map_add' u v := Lp.ext <| by
    filter_upwards [coeFn_dilateWaveletLp α hα (u + v),
      Lp.coeFn_add (dilateWaveletLp α hα u) (dilateWaveletLp α hα v),
      coeFn_dilateWaveletLp α hα u, coeFn_dilateWaveletLp α hα v,
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (inv_ne_zero hα.ne')).ae_eq_comp (Lp.coeFn_add u v)] with t h1 h2 h3 h4 h5
    dsimp only [Function.comp_apply, smul_eq_mul] at h5
    rw [h1, h2, Pi.add_apply, h3, h4, dilateWavelet_apply, dilateWavelet_apply,
      dilateWavelet_apply, ← inv_mul_eq_div, h5, Pi.add_apply, mul_add]
  map_smul' c u := Lp.ext <| by
    filter_upwards [coeFn_dilateWaveletLp α hα (c • u),
      Lp.coeFn_smul c (dilateWaveletLp α hα u), coeFn_dilateWaveletLp α hα u,
      (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
        (inv_ne_zero hα.ne')).ae_eq_comp (Lp.coeFn_smul c u)] with t h1 h2 h3 h4
    dsimp only [Function.comp_apply, smul_eq_mul] at h4
    rw [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, dilateWavelet_apply,
      dilateWavelet_apply, ← inv_mul_eq_div, h4, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  norm_map' := norm_dilateWaveletLp α hα
private lemma inner_dilateWaveletLp (α : ℝ) (hα : 0 < α) (ψ φ : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪dilateWaveletLp α hα ψ, dilateWaveletLp α hα φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  (dilateWaveletLI α hα).inner_map_map ψ φ
private lemma inner_qpwptChirpSignalLp (μ : QPFTParam) (g f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪qpwptChirpSignalLp μ g, qpwptChirpSignalLp μ f⟫_ℂ =
      ((|μ.b| / (2 * Real.pi) : ℝ) : ℂ) * ⟪g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [coeFn_qpwptChirpSignalLp μ g, coeFn_qpwptChirpSignalLp μ f] with t hg hf
  rw [hg, hf, RCLike.inner_apply, RCLike.inner_apply, starRingEnd_apply, starRingEnd_apply,
    qpwptChirpSignalFun_apply, qpwptChirpSignalFun_apply, star_mul', star_mul', star_exp_I_ofReal]
  let θ : ℝ := 2 * μ.a * t ^ 2 + 2 * μ.d * t
  calc _ = (qpftConst μ.b * star (qpftConst μ.b)) *
          (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) *
          (f t * star (g t)) := by dsimp only [θ]; ring
    _ = ((|μ.b| / (2 * Real.pi) : ℝ) : ℂ) * (f t * star (g t)) := by
        rw [qpftConst_mul_star, exp_neg_I_mul_exp_I, mul_one]
private lemma map_scaleFirst_volume {c : ℝ} (hc : c ≠ 0) :
    Measure.map (fun q : ℝ × ℝ ↦ (c * q.1, q.2)) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal |c|⁻¹ • (volume : Measure (ℝ × ℝ)) := by
  change Measure.map (Prod.map (c * ·) (id : ℝ → ℝ)) _ = _
  rw [Measure.volume_eq_prod, ← Measure.map_prod_map _ _ (measurable_const_mul c) measurable_id,
    Measure.map_id, Real.map_volume_mul_left hc, abs_inv, Measure.prod_smul_left,
    ← Measure.volume_eq_prod]
private lemma map_qpwptToStft_volume' (μ : QPFTParam) :
    Measure.map (fun q : ℝ × ℝ ↦ (q.2, (-μ.b / (2 * Real.pi)) * q.1))
        (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal ((2 * Real.pi) / |μ.b|) • (volume : Measure (ℝ × ℝ)) := by
  have hc : -μ.b / (2 * Real.pi) ≠ 0 := div_ne_zero (neg_ne_zero.mpr μ.hb) Real.two_pi_pos.ne'
  have habs : |-μ.b / (2 * Real.pi)|⁻¹ = (2 * Real.pi) / |μ.b| := by
    rw [abs_div, abs_neg, abs_of_pos Real.two_pi_pos, inv_div]
  change Measure.map (Prod.map (id : ℝ → ℝ) ((-μ.b / (2 * Real.pi)) * ·) ∘ Prod.swap) _ = _
  rw [← Measure.map_map (by fun_prop) measurable_swap, Measure.volume_eq_prod,
    Measure.measurePreserving_swap.map_eq,
    ← Measure.map_prod_map _ _ measurable_id (measurable_const_mul _),
    Measure.map_id, Real.map_volume_mul_left hc, abs_inv, habs, Measure.prod_smul_right,
    ← Measure.volume_eq_prod]

/-- Integrability of `q ↦ qpwpt μ ψ f hα q.1 q.2 * star (qpwpt μ φ g hα q.1 q.2)` on `ℝ × ℝ`. -/
theorem integrable_qpwpt_mul_star (μ : QPFTParam) (ψ f φ g : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) :
    Integrable (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2 * star (qpwpt μ φ g hα q.1 q.2))
      (volume : Measure (ℝ × ℝ)) :=
  (L2.integrable_inner (𝕜 := ℂ) (qpwptCLM μ φ hα g) (qpwptCLM μ ψ hα f)).congr (by
    filter_upwards [coeFn_qpwptCLM μ ψ hα f, coeFn_qpwptCLM μ φ hα g] with q h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, starRingEnd_apply])

/-- Moyal's orthogonality formula for the QP-WPT on `ℝ × ℝ` for `α > 0`. -/
theorem integral_qpwpt_mul_star (μ : QPFTParam) (ψ f φ g : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) :
    (∫ q : ℝ × ℝ, qpwpt μ ψ f hα q.1 q.2 * star (qpwpt μ φ g hα q.1 q.2)) =
      ⟪ψ, φ⟫_ℂ * ⟪g, f⟫_ℂ := by
  let ψd := dilateWaveletLp α hα ψ; let φd := dilateWaveletLp α hα φ
  let hf := qpwptChirpSignalLp μ f; let hg := qpwptChirpSignalLp μ g
  let G : ℝ × ℝ → ℂ := fun p ↦
    Gabor.Euclidean.stft ψd hf p.1 p.2 * star (Gabor.Euclidean.stft φd hg p.1 p.2)
  have hmeas_phi : Measurable (fun q : ℝ × ℝ ↦ (q.2, (-μ.b / (2 * Real.pi)) * q.1)) := by fun_prop
  have hG_asm : AEStronglyMeasurable G
      (ENNReal.ofReal ((2 * Real.pi) / |μ.b|) • (volume : Measure (ℝ × ℝ))) :=
    ((Gabor.Euclidean.integrable_stft_mul_star ψd hf φd hg).aestronglyMeasurable).mono_ac
      Measure.smul_absolutelyContinuous
  have hmap := integral_map hmeas_phi.aemeasurable (μ := (volume : Measure (ℝ × ℝ))) (f := G)
  rw [map_qpwptToStft_volume' μ] at hmap; have heq_map := hmap hG_asm
  rw [integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg Real.two_pi_pos.le (abs_nonneg _)),
    Complex.real_smul, Gabor.Euclidean.integral_stft_mul_star, inner_qpwptChirpSignalLp,
    inner_dilateWaveletLp] at heq_map
  have hlhs : (∫ q : ℝ × ℝ, qpwpt μ ψ f hα q.1 q.2 * star (qpwpt μ φ g hα q.1 q.2)) =
      ∫ q : ℝ × ℝ, G (q.2, (-μ.b / (2 * Real.pi)) * q.1) := by
    refine integral_congr_ae (.of_forall fun q ↦ ?_)
    dsimp only; rw [qpwpt_eq_stft μ ψ f hα q.1 q.2, qpwpt_eq_stft μ φ g hα q.1 q.2, star_mul',
      star_exp_I_ofReal]
    let θ : ℝ := μ.c * q.1 ^ 2 + μ.e * q.1 - μ.a * q.2 ^ 2 - μ.d * q.2
    have hfreq : (-μ.b / (2 * Real.pi)) * q.1 = -μ.b * q.1 / (2 * Real.pi) := by ring
    calc _ = (Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) *
          G (q.2, (-μ.b / (2 * Real.pi)) * q.1) := by
          dsimp only [G, ψd, φd, hf, hg, θ]; rw [hfreq]; ring
      _ = G (q.2, (-μ.b / (2 * Real.pi)) * q.1) := by rw [exp_I_mul_exp_neg_I, one_mul]
  rw [hlhs, ← heq_map]
  have hb : ((|μ.b| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr μ.hb)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hb, hpi]

/-- Operator-level Moyal inner product identity on `L²(ℝ × ℝ, ℂ)`. -/
theorem inner_qpwptCLM (μ : QPFTParam) (ψ f φ g : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) : ⟪qpwptCLM μ φ hα g, qpwptCLM μ ψ hα f⟫_ℂ = ⟪ψ, φ⟫_ℂ * ⟪g, f⟫_ℂ := by
  rw [← integral_qpwpt_mul_star μ ψ f φ g hα, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_qpwptCLM μ ψ hα f, coeFn_qpwptCLM μ φ hα g] with q h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, starRingEnd_apply]

/-- Same-wavelet Moyal orthogonality formula in integral form (`(‖ψ‖ ^ 2 : ℂ) * ⟪g, f⟫_ℂ`). -/
theorem integral_qpwpt_mul_star_same_wavelet (μ : QPFTParam)
    (ψ f g : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) :
    (∫ q : ℝ × ℝ, qpwpt μ ψ f hα q.1 q.2 * star (qpwpt μ ψ g hα q.1 q.2)) =
      (‖ψ‖ ^ 2 : ℂ) * ⟪g, f⟫_ℂ := by rw [integral_qpwpt_mul_star, inner_self_eq_norm_sq_to_K]; simp

/-- Same-wavelet Moyal orthogonality formula in `L²(ℝ × ℝ, ℂ)` inner-product form. -/
theorem inner_qpwptCLM_same_wavelet (μ : QPFTParam) (ψ f g : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) : ⟪qpwptCLM μ ψ hα g, qpwptCLM μ ψ hα f⟫_ℂ = (‖ψ‖ ^ 2 : ℂ) * ⟪g, f⟫_ℂ := by
  rw [inner_qpwptCLM, inner_self_eq_norm_sq_to_K]; simp

/-- Squared `L²(ℝ × ℝ, ℂ)` norm identity `‖qpwptCLM μ ψ hα f‖ ^ 2 = ‖ψ‖ ^ 2 * ‖f‖ ^ 2`. -/
theorem norm_qpwptCLM_sq (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) : ‖qpwptCLM μ ψ hα f‖ ^ 2 = ‖ψ‖ ^ 2 * ‖f‖ ^ 2 := by
  rw [norm_qpwptCLM_apply, mul_pow]

/-- Linear isometry `L²(ℝ, ℂ) →ₗᵢ[ℂ] L²(ℝ × ℝ, ℂ)` induced by a unit-norm wavelet `‖ψ‖ = 1`. -/
def qpwptIsometry (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)} (hψ : ‖ψ‖ = 1) {α : ℝ}
    (hα : 0 < α) : Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) where
  toLinearMap := (qpwptCLM μ ψ hα).toLinearMap
  norm_map' f := by simp [hψ]

/-- Definitional unfolding of `qpwptIsometry`. -/
theorem qpwptIsometry_def (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)} (hψ : ‖ψ‖ = 1)
    {α : ℝ} (hα : 0 < α) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    qpwptIsometry μ hψ hα f = qpwptCLM μ ψ hα f := by rfl

/-- Pointwise evaluation of `qpwptIsometry`. -/
@[simp, grind =] theorem qpwptIsometry_apply (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : ‖ψ‖ = 1) {α : ℝ} (hα : 0 < α) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    qpwptIsometry μ hψ hα f = qpwptCLM μ ψ hα f := by rfl

/-- Inner-product preservation on `L²(ℝ × ℝ, ℂ)` for a unit-norm wavelet `‖ψ‖ = 1`. -/
theorem inner_qpwptCLM_of_norm_eq_one (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : ‖ψ‖ = 1) (f g : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) :
    ⟪qpwptCLM μ ψ hα g, qpwptCLM μ ψ hα f⟫_ℂ = ⟪g, f⟫_ℂ := (qpwptIsometry μ hψ hα).inner_map_map g f

/-- Phase-space energy conservation on `ℝ × ℝ` when `‖ψ‖ = 1` and `α > 0`. -/
theorem integral_norm_qpwpt_sq_of_norm_eq_one (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : ‖ψ‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) :
    (∫ q : ℝ × ℝ, ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2) = ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 := by
  rw [integral_norm_qpwpt_sq μ ψ f hα, hψ, one_pow, one_mul, lp_norm_sq_eq_integral_sq]

/-- Iterated-integral phase-space energy conservation when `‖ψ‖ = 1` and `α > 0`. -/
theorem integral_integral_norm_qpwpt_sq_of_norm_eq_one (μ : QPFTParam)
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} (hψ : ‖ψ‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) : (∫ ξ : ℝ, ∫ β : ℝ, ‖qpwpt μ ψ f hα ξ β‖ ^ 2) = ∫ t : ℝ, ‖(f : ℝ → ℂ) t‖ ^ 2 := by
  have hint : Integrable (fun q : ℝ × ℝ ↦ ‖qpwpt μ ψ f hα q.1 q.2‖ ^ 2)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact integrable_norm_qpwpt_sq μ ψ f hα
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod,
    integral_norm_qpwpt_sq_of_norm_eq_one μ hψ f hα]

/-! ### Reconstruction Theorem -/

/-- Hilbert-space QP-WPT synthesis operator `qpwptSynthesis μ φ hα = (qpwptCLM μ φ hα)†`. -/
def qpwptSynthesis (μ : QPFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) := (qpwptCLM μ φ hα).adjoint

/-- Definitional unfolding of `qpwptSynthesis`. -/
theorem qpwptSynthesis_def (μ : QPFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) : qpwptSynthesis μ φ hα = (qpwptCLM μ φ hα).adjoint := by rfl

/-- Adjoint pairing characterization of `qpwptSynthesis μ φ hα F` against `h ∈ L²(ℝ, ℂ)`. -/
theorem inner_qpwptSynthesis_right (μ : QPFTParam) (φ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (F : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪h, qpwptSynthesis μ φ hα F⟫_ℂ = ⟪qpwptCLM μ φ hα h, F⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right (qpwptCLM μ φ hα) h F

/-- Resolution of the identity `qpwptSynthesis μ φ hα (qpwptCLM μ ψ hα f) = ⟪ψ, φ⟫_ℂ • f`. -/
@[simp, grind =] theorem qpwptSynthesis_qpwptCLM_apply (μ : QPFTParam)
    (ψ φ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    qpwptSynthesis μ φ hα (qpwptCLM μ ψ hα f) = ⟪ψ, φ⟫_ℂ • f := by
  apply ext_inner_left ℂ; intro h; rw [inner_qpwptSynthesis_right, inner_qpwptCLM, inner_smul_right]

/-- Operator-level resolution of the identity `(qpwptSynthesis μ φ hα) ∘L (qpwptCLM μ ψ hα)`. -/
theorem qpwptSynthesis_comp_qpwptCLM (μ : QPFTParam) (ψ φ : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) : (qpwptSynthesis μ φ hα).comp (qpwptCLM μ ψ hα) =
      ⟪ψ, φ⟫_ℂ • ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  ContinuousLinearMap.ext fun f ↦ qpwptSynthesis_qpwptCLM_apply μ ψ φ hα f

/-- Two-wavelet `L²(ℝ)` reconstruction formula whenever `⟪ψ, φ⟫_ℂ ≠ 0`. -/
theorem qpwptSynthesis_qpwptCLM_inv (μ : QPFTParam) {ψ φ : Lp ℂ 2 (volume : Measure ℝ)}
    (hinner : ⟪ψ, φ⟫_ℂ ≠ 0) {α : ℝ} (hα : 0 < α) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⟪ψ, φ⟫_ℂ)⁻¹ • qpwptSynthesis μ φ hα (qpwptCLM μ ψ hα f) = f := by
  rw [qpwptSynthesis_qpwptCLM_apply, inv_smul_smul₀ hinner]

/-- Canonical single-wavelet `L²(ℝ)` reconstruction formula for unit-norm `‖ψ‖ = 1`. -/
theorem qpwptSynthesis_qpwptCLM_of_norm_eq_one (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : ‖ψ‖ = 1) {α : ℝ} (hα : 0 < α) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    qpwptSynthesis μ ψ hα (qpwptCLM μ ψ hα f) = f := by
  rw [qpwptSynthesis_qpwptCLM_apply, inner_self_eq_norm_sq_to_K, hψ]; simp

/-- Pointwise QP-WPT synthesis integral `∫ q : ℝ × ℝ, W q.1 q.2 * qpwptAtom μ φ q.1 q.2 α t`. -/
def qpwptSynthesisFun (μ : QPFTParam) (φ : ℝ → ℂ) (α : ℝ) (W : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, W q.1 q.2 * qpwptAtom μ φ q.1 q.2 α t

/-- Definitional unfolding of `qpwptSynthesisFun`. -/
theorem qpwptSynthesisFun_def (μ : QPFTParam) (φ : ℝ → ℂ) (α : ℝ) (W : ℝ → ℝ → ℂ) (t : ℝ) :
    qpwptSynthesisFun μ φ α W t = ∫ q : ℝ × ℝ, W q.1 q.2 * qpwptAtom μ φ q.1 q.2 α t := by rfl

/-- Pointwise evaluation of `qpwptSynthesisFun`. -/
@[simp, grind =]
theorem qpwptSynthesisFun_apply (μ : QPFTParam) (φ : ℝ → ℂ) (α : ℝ) (W : ℝ → ℝ → ℂ) (t : ℝ) :
    qpwptSynthesisFun μ φ α W t = ∫ q : ℝ × ℝ, W q.1 q.2 * qpwptAtom μ φ q.1 q.2 α t := by rfl

private lemma continuous_dilateWavelet (α : ℝ) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Continuous (dilateWavelet α φ) := by
  rw [show dilateWavelet α φ = fun u : ℝ ↦ ((Real.sqrt α)⁻¹ : ℂ) * φ (u / α) by
    ext u; rw [dilateWavelet_apply]]; fun_prop
private lemma bdd_dilateWavelet (α : ℝ) {φ : ℝ → ℂ} (hφ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖φ u‖ ≤ C) :
    ∃ C' : ℝ, ∀ u : ℝ, ‖dilateWavelet α φ u‖ ≤ C' := by
  obtain ⟨C, hC⟩ := hφ_bdd; refine ⟨(Real.sqrt α)⁻¹ * C, fun u ↦ ?_⟩
  rw [dilateWavelet_apply, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg α))]
  exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (Real.sqrt_nonneg α))
private lemma integrable_wft_of_integrable_qpwpt (μ : QPFTParam)
    {ψ f : Lp ℂ 2 (volume : Measure ℝ)} {α : ℝ} (hα : 0 < α)
    (hint : Integrable (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2) (volume : Measure (ℝ × ℝ))) :
    Integrable (fun p : ℝ × ℝ ↦ wft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) p.1 p.2)
      (volume : Measure (ℝ × ℝ)) := by
  have hc : (-μ.b)⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr μ.hb)
  have hwft_comp : Integrable (fun q : ℝ × ℝ ↦
      wft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) (-μ.b * q.1) q.2)
      (volume : Measure (ℝ × ℝ)) := by
    refine (hint.norm.mono' (((by fun_prop : Continuous (fun q : ℝ × ℝ ↦ Complex.exp
        (-Complex.I * ((μ.c * q.1 ^ 2 + μ.e * q.1 - μ.a * q.2 ^ 2 - μ.d * q.2 : ℝ) : ℂ)))
        ).aestronglyMeasurable).mul hint.aestronglyMeasurable) (.of_forall fun q ↦ by
        rw [Pi.mul_apply, norm_mul, norm_exp_neg_I_ofReal, one_mul])).congr (.of_forall fun q ↦ ?_)
    rw [Pi.mul_apply, qpwpt_eq_wft μ ψ f hα q.1 q.2, ← mul_assoc, exp_neg_I_mul_exp_I, one_mul]
  have hsmul := hwft_comp.smul_measure (c := ENNReal.ofReal |(-μ.b)⁻¹|⁻¹) ENNReal.ofReal_ne_top
  rw [← map_scaleFirst_volume hc] at hsmul
  refine (hsmul.comp_measurable (by fun_prop)).congr (.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr μ.hb), one_mul]
private lemma qpwptSynthesisFun_eq_wftSynthesisFun (μ : QPFTParam)
    (ψ f : Lp ℂ 2 (volume : Measure ℝ)) {φ : ℝ → ℂ} {α : ℝ} (hα : 0 < α) (hφ_cont : Continuous φ)
    (hint : Integrable (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2) (volume : Measure (ℝ × ℝ)))
    (t : ℝ) : qpwptSynthesisFun μ φ α (qpwpt μ ψ f hα) t =
      star (qpftConst μ.b) *
        Complex.exp (-Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) * ((|μ.b|⁻¹ : ℝ) : ℂ) *
        wftSynthesisFun (dilateWavelet α φ)
          (wft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f)) t := by
  have hwft_int := integrable_wft_of_integrable_qpwpt μ hα hint
  let H : ℝ × ℝ → ℂ := fun p ↦
    wft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) p.1 p.2 *
      Complex.exp (Complex.I * (p.1 : ℂ) * (t : ℂ)) * dilateWavelet α φ (t - p.2)
  have hH_asm : AEStronglyMeasurable H (ENNReal.ofReal |-μ.b|⁻¹ • (volume : Measure (ℝ × ℝ))) :=
    ((hwft_int.aestronglyMeasurable.mul (by fun_prop : Continuous _).aestronglyMeasurable).mul
      (((continuous_dilateWavelet α hφ_cont).comp
        (continuous_const.sub continuous_snd)).aestronglyMeasurable)).mono_ac
      Measure.smul_absolutelyContinuous
  have hmeas_sc : Measurable fun q : ℝ × ℝ ↦ (-μ.b * q.1, q.2) := by fun_prop
  have hmap := integral_map hmeas_sc.aemeasurable (μ := (volume : Measure (ℝ × ℝ))) (f := H)
  rw [map_scaleFirst_volume (neg_ne_zero.mpr μ.hb)] at hmap; have heq_map := hmap hH_asm
  rw [abs_neg, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _)),
    Complex.real_smul, ← wftSynthesisFun_def] at heq_map
  rw [qpwptSynthesisFun_def, mul_assoc (star (qpftConst μ.b) * _), heq_map, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only [H]; rw [qpwpt_eq_wft μ ψ f hα q.1 q.2, qpwptAtom_apply]
  let θ₁ : ℝ := μ.c * q.1 ^ 2 + μ.e * q.1 - μ.a * q.2 ^ 2 - μ.d * q.2
  let θ₂ : ℝ := μ.a * t ^ 2 + μ.b * t * q.1 + μ.c * q.1 ^ 2 + μ.d * t + μ.e * q.1 +
    (μ.a * (t ^ 2 - q.2 ^ 2) + μ.d * (t - q.2))
  have hexp : Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (-Complex.I * (θ₂ : ℂ)) =
      Complex.exp (-Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-μ.b * q.1 : ℝ) : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [θ₁, θ₂]; push_cast; ring
  calc _ = star (qpftConst μ.b) *
          (Complex.exp (Complex.I * (θ₁ : ℂ)) * Complex.exp (-Complex.I * (θ₂ : ℂ))) *
          wft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f) (-μ.b * q.1) q.2 *
          dilateWavelet α φ (t - q.2) := by dsimp only [θ₁, θ₂]; ring
    _ = _ := by rw [hexp]; ring
private lemma dilateWavelet_memLp_two {φ : ℝ → ℂ} {α : ℝ} (hα : 0 < α) (hφ2 : MemLp φ 2 volume) :
    MemLp (dilateWavelet α φ) 2 volume := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  simpa only [sub_zero, ← h2] using
    (memLp_dilateWavelet_translate_iff (ψ := φ) hα 0 (p := 2) (by norm_num)).mpr (h2 ▸ hφ2)
private lemma inner_dilateWavelet_toLp (ψ : Lp ℂ 2 (volume : Measure ℝ)) {φ : ℝ → ℂ} {α : ℝ}
    (hα : 0 < α) (hφ2 : MemLp φ 2 volume) :
    ⟪dilateWaveletLp α hα ψ, (dilateWavelet_memLp_two hα hφ2).toLp (dilateWavelet α φ)⟫_ℂ =
      ⟪ψ, hφ2.toLp φ⟫_ℂ := by
  have heq : (dilateWavelet_memLp_two hα hφ2).toLp (dilateWavelet α φ) =
      dilateWaveletLp α hα (hφ2.toLp φ) := Lp.ext <| by
    have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hα.ne')
    filter_upwards [(dilateWavelet_memLp_two hα hφ2).coeFn_toLp,
      coeFn_dilateWaveletLp α hα (hφ2.toLp φ), hqmp.ae_eq_comp hφ2.coeFn_toLp] with t h1 h2 h3
    dsimp only [Function.comp_apply, smul_eq_mul] at h3
    rw [h1, h2, dilateWavelet_apply, dilateWavelet_apply, ← inv_mul_eq_div, h3]
  rw [heq, inner_dilateWaveletLp]
private lemma chirp_const_cancel (μ : QPFTParam) {c z : ℂ} (hc : c ≠ 0) (t : ℝ) :
    c⁻¹ * (star (qpftConst μ.b) *
      Complex.exp (-Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
      ((|μ.b|⁻¹ : ℝ) : ℂ) * (((2 * Real.pi : ℂ) * c) *
        (qpftConst μ.b * Complex.exp (Complex.I * ((2 * μ.a * t ^ 2 + 2 * μ.d * t : ℝ) : ℂ)) *
          z))) = z := by
  have hb : ((|μ.b| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr μ.hb)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  let θ : ℝ := 2 * μ.a * t ^ 2 + 2 * μ.d * t
  calc _ = (c⁻¹ * c) * ((qpftConst μ.b * star (qpftConst μ.b)) * ((|μ.b|⁻¹ : ℝ) : ℂ) *
          (2 * Real.pi : ℂ)) *
        (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) * z := by
          dsimp only [θ]; ring
    _ = z := by
        rw [inv_mul_cancel₀ hc, one_mul, qpftConst_mul_star, exp_neg_I_mul_exp_I, mul_one]
        push_cast; field_simp [hb, hpi]

/-- Almost-everywhere pointwise QP-WPT reconstruction for continuous bounded synthesis window `φ`
with `⟪ψ, φ⟫_ℂ ≠ 0` and integrable `qpwpt μ ψ f hα`. -/
theorem qpwptSynthesisFun_qpwpt_ae_eq (μ : QPFTParam) {ψ f : Lp ℂ 2 (volume : Measure ℝ)}
    {φ : ℝ → ℂ} {α : ℝ} (hα : 0 < α) (hφ2 : MemLp φ 2 (volume : Measure ℝ))
    (hφ_cont : Continuous φ) (hφ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖φ u‖ ≤ C)
    (hinner : ⟪ψ, hφ2.toLp φ⟫_ℂ ≠ 0)
    (hint : Integrable (fun q : ℝ × ℝ ↦ qpwpt μ ψ f hα q.1 q.2) (volume : Measure (ℝ × ℝ))) :
    (fun t : ℝ ↦ (⟪ψ, hφ2.toLp φ⟫_ℂ)⁻¹ *
      qpwptSynthesisFun μ φ α (qpwpt μ ψ f hα) t) =ᵐ[volume] ⇑f := by
  have hinner_dil := inner_dilateWavelet_toLp ψ hα hφ2
  have hpi_ne : (2 * Real.pi : ℂ) * ⟪ψ, hφ2.toLp φ⟫_ℂ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') hinner
  filter_upwards [wftSynthesisFun_wft_ae_eq (dilateWavelet_memLp_two hα hφ2)
      (continuous_dilateWavelet α hφ_cont) (bdd_dilateWavelet α hφ_bdd) (hinner_dil.symm ▸ hinner)
      (integrable_wft_of_integrable_qpwpt μ hα hint),
    coeFn_qpwptChirpSignalLp μ f] with t hwft hchirp
  rw [hinner_dil] at hwft
  rw [qpwptSynthesisFun_eq_wftSynthesisFun μ ψ f hα hφ_cont hint t,
    show wftSynthesisFun (dilateWavelet α φ)
        (wft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ f)) t =
      ((2 * Real.pi : ℂ) * ⟪ψ, hφ2.toLp φ⟫_ℂ) * qpwptChirpSignalFun μ f t by
      rw [← hchirp, ← hwft, mul_inv_cancel_left₀ hpi_ne], qpwptChirpSignalFun_apply]
  exact chirp_const_cancel μ hinner t

/-- Everywhere pointwise QP-WPT reconstruction for continuous `f₀ ∈ L²(ℝ)` and continuous bounded
synthesis window `φ ∈ L²(ℝ)` with `⟪ψ, φ⟫_ℂ ≠ 0`. -/
theorem qpwptSynthesisFun_qpwpt_eq_of_continuous (μ : QPFTParam)
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} {f₀ φ : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (hf₀ : MemLp f₀ 2 (volume : Measure ℝ)) (hf₀_cont : Continuous f₀)
    (hφ2 : MemLp φ 2 (volume : Measure ℝ)) (hφ_cont : Continuous φ)
    (hφ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖φ u‖ ≤ C) (hinner : ⟪ψ, hφ2.toLp φ⟫_ℂ ≠ 0)
    (hint : Integrable (fun q : ℝ × ℝ ↦ qpwpt μ ψ (hf₀.toLp f₀) hα q.1 q.2)
      (volume : Measure (ℝ × ℝ))) (t : ℝ) :
    (⟪ψ, hφ2.toLp φ⟫_ℂ)⁻¹ *
      qpwptSynthesisFun μ φ α (qpwpt μ ψ (hf₀.toLp f₀) hα) t = f₀ t := by
  have hinner_dil := inner_dilateWavelet_toLp ψ hα hφ2
  have hchirp_cont : Continuous (qpwptChirpSignalFun μ f₀) := by
    rw [show qpwptChirpSignalFun μ f₀ = fun u ↦ qpftConst μ.b *
      Complex.exp (Complex.I * ((2 * μ.a * u ^ 2 + 2 * μ.d * u : ℝ) : ℂ)) * f₀ u by
        ext u; rw [qpwptChirpSignalFun_apply]]; fun_prop
  have hchirp2 : MemLp (qpwptChirpSignalFun μ f₀) 2 (volume : Measure ℝ) :=
    (hf₀.const_smul (qpftConst μ.b)).mono hchirp_cont.aestronglyMeasurable (.of_forall fun u ↦ by
      rw [qpwptChirpSignalFun_apply, Pi.smul_apply, norm_mul, norm_mul, norm_exp_I_ofReal, mul_one,
        smul_eq_mul, norm_mul])
  have hchirp_lp : qpwptChirpSignalLp μ (hf₀.toLp f₀) = hchirp2.toLp (qpwptChirpSignalFun μ f₀) :=
    Lp.ext <| by
      filter_upwards [coeFn_qpwptChirpSignalLp μ (hf₀.toLp f₀), hchirp2.coeFn_toLp,
        hf₀.coeFn_toLp] with u h1 h2 h3
      rw [h1, h2, qpwptChirpSignalFun_apply, qpwptChirpSignalFun_apply, h3]
  have hwft_int := integrable_wft_of_integrable_qpwpt μ hα hint; rw [hchirp_lp] at hwft_int
  have hwft_pt := wftSynthesisFun_wft_eq_of_continuous hchirp2 hchirp_cont
    (dilateWavelet_memLp_two hα hφ2) (continuous_dilateWavelet α hφ_cont)
    (bdd_dilateWavelet α hφ_bdd) (hinner_dil.symm ▸ hinner) hwft_int t
  rw [hinner_dil] at hwft_pt
  have hpi_ne : (2 * Real.pi : ℂ) * ⟪ψ, hφ2.toLp φ⟫_ℂ ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') hinner
  rw [qpwptSynthesisFun_eq_wftSynthesisFun μ ψ (hf₀.toLp f₀) hα hφ_cont hint t,
    show wftSynthesisFun (dilateWavelet α φ)
        (wft (dilateWaveletLp α hα ψ) (qpwptChirpSignalLp μ (hf₀.toLp f₀))) t =
      ((2 * Real.pi : ℂ) * ⟪ψ, hφ2.toLp φ⟫_ℂ) * qpwptChirpSignalFun μ f₀ t by
      rw [hchirp_lp, ← hwft_pt, mul_inv_cancel_left₀ hpi_ne], qpwptChirpSignalFun_apply]
  exact chirp_const_cancel μ hinner t

/-- Single-wavelet almost-everywhere pointwise reconstruction for continuous bounded unit-norm
`φ ∈ L²(ℝ)`. -/
theorem qpwptSynthesisFun_qpwpt_ae_eq_of_norm_eq_one (μ : QPFTParam)
    {f : Lp ℂ 2 (volume : Measure ℝ)} {φ : ℝ → ℂ} {α : ℝ} (hα : 0 < α)
    (hφ2 : MemLp φ 2 (volume : Measure ℝ)) (hφ_cont : Continuous φ)
    (hφ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖φ u‖ ≤ C) (hφ_norm : ‖hφ2.toLp φ‖ = 1)
    (hint : Integrable (fun q : ℝ × ℝ ↦ qpwpt μ (hφ2.toLp φ) f hα q.1 q.2)
      (volume : Measure (ℝ × ℝ))) :
    qpwptSynthesisFun μ φ α (qpwpt μ (hφ2.toLp φ) f hα) =ᵐ[volume] ⇑f := by
  have hinner : ⟪hφ2.toLp φ, hφ2.toLp φ⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hφ_norm]
  filter_upwards [qpwptSynthesisFun_qpwpt_ae_eq μ hα hφ2 hφ_cont hφ_bdd
    (by rw [hinner]; exact one_ne_zero) hint] with t ht
  simpa only [hinner, inv_one, one_mul] using ht

/-- Single-wavelet everywhere pointwise reconstruction for continuous `f₀ ∈ L²(ℝ)` and continuous
bounded unit-norm `φ ∈ L²(ℝ)`. -/
theorem qpwptSynthesisFun_qpwpt_eq_of_norm_eq_one (μ : QPFTParam) {f₀ φ : ℝ → ℂ} {α : ℝ}
    (hα : 0 < α) (hf₀ : MemLp f₀ 2 (volume : Measure ℝ)) (hf₀_cont : Continuous f₀)
    (hφ2 : MemLp φ 2 (volume : Measure ℝ)) (hφ_cont : Continuous φ)
    (hφ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖φ u‖ ≤ C) (hφ_norm : ‖hφ2.toLp φ‖ = 1)
    (hint : Integrable (fun q : ℝ × ℝ ↦ qpwpt μ (hφ2.toLp φ) (hf₀.toLp f₀) hα q.1 q.2)
      (volume : Measure (ℝ × ℝ))) (t : ℝ) :
    qpwptSynthesisFun μ φ α (qpwpt μ (hφ2.toLp φ) (hf₀.toLp f₀) hα) t = f₀ t := by
  have hinner : ⟪hφ2.toLp φ, hφ2.toLp φ⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hφ_norm]
  simpa only [hinner, inv_one, one_mul] using qpwptSynthesisFun_qpwpt_eq_of_continuous μ hα hf₀
    hf₀_cont hφ2 hφ_cont hφ_bdd (by rw [hinner]; exact one_ne_zero) hint t

/-- Iterated-integral single-wavelet pointwise reconstruction for continuous `f₀ ∈ L²(ℝ)` and
continuous bounded unit-norm `φ ∈ L²(ℝ)`. -/
theorem qpwptSynthesisFun_qpwpt_iterated_eq_of_norm_eq_one (μ : QPFTParam) {f₀ φ : ℝ → ℂ}
    {α : ℝ} (hα : 0 < α) (hf₀ : MemLp f₀ 2 (volume : Measure ℝ)) (hf₀_cont : Continuous f₀)
    (hφ2 : MemLp φ 2 (volume : Measure ℝ)) (hφ_cont : Continuous φ)
    (hφ_bdd : ∃ C : ℝ, ∀ u : ℝ, ‖φ u‖ ≤ C) (hφ_norm : ‖hφ2.toLp φ‖ = 1)
    (hint : Integrable (fun q : ℝ × ℝ ↦ qpwpt μ (hφ2.toLp φ) (hf₀.toLp f₀) hα q.1 q.2)
      (volume : Measure (ℝ × ℝ))) (t : ℝ) :
    (∫ ξ : ℝ, ∫ β : ℝ,
      qpwpt μ (hφ2.toLp φ) (hf₀.toLp f₀) hα ξ β * qpwptAtom μ φ ξ β α t) = f₀ t := by
  obtain ⟨C, hC⟩ := hφ_bdd
  have hatom_cont : Continuous (fun q : ℝ × ℝ ↦ qpwptAtom μ φ q.1 q.2 α t) := by
    rw [show (fun q : ℝ × ℝ ↦ qpwptAtom μ φ q.1 q.2 α t) = fun q : ℝ × ℝ ↦
        star (qpftConst μ.b) * Complex.exp (-Complex.I *
          ((μ.a * t ^ 2 + μ.b * t * q.1 + μ.c * q.1 ^ 2 + μ.d * t + μ.e * q.1 +
            (μ.a * (t ^ 2 - q.2 ^ 2) + μ.d * (t - q.2)) : ℝ) : ℂ)) *
          (((Real.sqrt α)⁻¹ : ℂ) * φ ((t - q.2) / α)) by
      ext q; rw [qpwptAtom_apply, dilateWavelet_apply]]; fun_prop
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦
      qpwpt μ (hφ2.toLp φ) (hf₀.toLp f₀) hα q.1 q.2 * qpwptAtom μ φ q.1 q.2 α t)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine (hint.norm.mul_const (Real.sqrt (|μ.b| / (2 * Real.pi)) * ((Real.sqrt α)⁻¹ * C))).mono'
      (hint.aestronglyMeasurable.mul hatom_cont.aestronglyMeasurable) (.of_forall fun q ↦ ?_)
    rw [norm_mul, norm_qpwptAtom, dilateWavelet_apply, norm_mul, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg α))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (Real.sqrt_nonneg α)))
      (Real.sqrt_nonneg _)) (norm_nonneg _)
  rw [← integral_prod _ hint_prod, ← Measure.volume_eq_prod, ← qpwptSynthesisFun_def,
    qpwptSynthesisFun_qpwpt_eq_of_norm_eq_one μ hα hf₀ hf₀_cont hφ2 hφ_cont ⟨C, hC⟩ hφ_norm hint t]

/-! ### Reproducing Kernel and Range Characterization -/

/-- Reproducing kernel `⟪qpwptAtomLp μ ψ hα ξ₀ β₀, qpwptAtomLp μ ψ hα ξ β⟫_ℂ` of the QP-WPT. -/
def qpwptReproKernel (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α)
    (ξ β ξ₀ β₀ : ℝ) : ℂ := ⟪qpwptAtomLp μ ψ hα ξ₀ β₀, qpwptAtomLp μ ψ hα ξ β⟫_ℂ

/-- Definitional unfolding of `qpwptReproKernel`. -/
theorem qpwptReproKernel_def (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (ξ β ξ₀ β₀ : ℝ) : qpwptReproKernel μ ψ hα ξ β ξ₀ β₀ =
      ⟪qpwptAtomLp μ ψ hα ξ₀ β₀, qpwptAtomLp μ ψ hα ξ β⟫_ℂ := by rfl

/-- Pointwise evaluation of `qpwptReproKernel`. -/
@[simp, grind =] theorem qpwptReproKernel_apply (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) (ξ β ξ₀ β₀ : ℝ) : qpwptReproKernel μ ψ hα ξ β ξ₀ β₀ =
      ⟪qpwptAtomLp μ ψ hα ξ₀ β₀, qpwptAtomLp μ ψ hα ξ β⟫_ℂ := by rfl

/-- Integral representation of `qpwptReproKernel` against `qpwptAtom`. -/
theorem qpwptReproKernel_eq_integral (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (ξ β ξ₀ β₀ : ℝ) : qpwptReproKernel μ ψ hα ξ β ξ₀ β₀ =
      ∫ t : ℝ, qpwptAtom μ ψ ξ β α t * star (qpwptAtom μ ψ ξ₀ β₀ α t) := by
  rw [qpwptReproKernel_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_qpwptAtomLp μ ψ hα ξ₀ β₀, coeFn_qpwptAtomLp μ ψ hα ξ β] with t h₀ h₁
  rw [h₀, h₁, RCLike.inner_apply, starRingEnd_apply]

/-- Expressing `qpwptReproKernel` as the conjugate QP-WPT of `qpwptAtomLp μ ψ hα ξ₀ β₀`. -/
theorem qpwptReproKernel_eq_star_qpwpt (μ : QPFTParam) (ψ : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ}
    (hα : 0 < α) (ξ β ξ₀ β₀ : ℝ) : qpwptReproKernel μ ψ hα ξ β ξ₀ β₀ =
      star (qpwpt μ ψ (qpwptAtomLp μ ψ hα ξ₀ β₀) hα ξ β) := by
  rw [qpwptReproKernel_def, qpwpt_apply, ← inner_conj_symm (qpwptAtomLp μ ψ hα ξ₀ β₀),
    starRingEnd_apply]

/-- General reproducing identity for arbitrary `ψ, f ∈ L²(ℝ, ℂ)`. -/
theorem qpwpt_mul_norm_sq_eq_reproducing (μ : QPFTParam) (ψ f : Lp ℂ 2 (volume : Measure ℝ))
    {α : ℝ} (hα : 0 < α) (ξ₀ β₀ : ℝ) : (‖ψ‖ ^ 2 : ℂ) * qpwpt μ ψ f hα ξ₀ β₀ =
      ∫ q : ℝ × ℝ, qpwpt μ ψ f hα q.1 q.2 * qpwptReproKernel μ ψ hα q.1 q.2 ξ₀ β₀ := by
  simp_rw [qpwptReproKernel_eq_star_qpwpt]; rw [integral_qpwpt_mul_star_same_wavelet, ← qpwpt_apply]

/-- Unit-norm reproducing kernel equation in product-measure form for `‖ψ‖ = 1` and `α > 0`. -/
theorem qpwpt_reproducing_of_norm_eq_one (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : ‖ψ‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) (ξ₀ β₀ : ℝ) :
    qpwpt μ ψ f hα ξ₀ β₀ =
      ∫ q : ℝ × ℝ, qpwpt μ ψ f hα q.1 q.2 * qpwptReproKernel μ ψ hα q.1 q.2 ξ₀ β₀ := by
  simpa [hψ] using qpwpt_mul_norm_sq_eq_reproducing μ ψ f hα ξ₀ β₀

/-- Unit-norm reproducing kernel equation in iterated-integral form for `‖ψ‖ = 1` and `α > 0`. -/
theorem qpwpt_reproducing_iterated_of_norm_eq_one (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : ‖ψ‖ = 1) (f : Lp ℂ 2 (volume : Measure ℝ)) {α : ℝ} (hα : 0 < α) (ξ₀ β₀ : ℝ) :
    qpwpt μ ψ f hα ξ₀ β₀ =
      ∫ ξ : ℝ, ∫ β : ℝ, qpwpt μ ψ f hα ξ β * qpwptReproKernel μ ψ hα ξ β ξ₀ β₀ := by
  have hint : Integrable (fun q : ℝ × ℝ ↦
      qpwpt μ ψ f hα q.1 q.2 * qpwptReproKernel μ ψ hα q.1 q.2 ξ₀ β₀)
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_qpwpt_mul_star μ ψ f ψ (qpwptAtomLp μ ψ hα ξ₀ β₀) hα).congr
      (.of_forall fun q ↦ by dsimp only; rw [← qpwptReproKernel_eq_star_qpwpt])
  rw [← integral_prod _ hint, ← Measure.volume_eq_prod,
    ← qpwpt_reproducing_of_norm_eq_one μ hψ f hα ξ₀ β₀]

/-- Necessary and sufficient reproducing kernel characterization of the QP-WPT range inside
`L²(ℝ × ℝ, ℂ)` for a unit-norm wavelet `‖ψ‖ = 1` and `α > 0`. -/
theorem exists_eq_qpwpt_iff_reproducing (μ : QPFTParam) {ψ : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : ‖ψ‖ = 1) {α : ℝ} (hα : 0 < α) {W : ℝ → ℝ → ℂ}
    (hW : MemLp (fun q : ℝ × ℝ ↦ W q.1 q.2) 2 (volume : Measure (ℝ × ℝ))) :
    (∃ f : Lp ℂ 2 (volume : Measure ℝ), ∀ ξ β : ℝ, W ξ β = qpwpt μ ψ f hα ξ β) ↔
      ∀ ξ₀ β₀ : ℝ, W ξ₀ β₀ = ∫ q : ℝ × ℝ, W q.1 q.2 * qpwptReproKernel μ ψ hα q.1 q.2 ξ₀ β₀ := by
  refine ⟨fun ⟨f, hf⟩ ξ₀ β₀ ↦ ?_, fun hrep ↦
    ⟨qpwptSynthesis μ ψ hα (hW.toLp (fun q ↦ W q.1 q.2)), fun ξ₀ β₀ ↦ ?_⟩⟩
  · rw [hf ξ₀ β₀, qpwpt_reproducing_of_norm_eq_one μ hψ f hα ξ₀ β₀]
    exact integral_congr_ae (.of_forall fun q ↦ by dsimp only; rw [← hf q.1 q.2])
  · rw [hrep ξ₀ β₀, qpwpt_apply, inner_qpwptSynthesis_right, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_qpwptCLM μ ψ hα (qpwptAtomLp μ ψ hα ξ₀ β₀), hW.coeFn_toLp] with q h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, starRingEnd_apply, ← qpwptReproKernel_eq_star_qpwpt, mul_comm]

/-- Unconstrained necessary and sufficient reproducing kernel characterization of the QP-WPT range
among arbitrary phase-space functions `W : ℝ → ℝ → ℂ` for `‖ψ‖ = 1` and `α > 0`. -/
theorem exists_eq_qpwpt_iff_memLp_and_reproducing (μ : QPFTParam)
    {ψ : Lp ℂ 2 (volume : Measure ℝ)} (hψ : ‖ψ‖ = 1) {α : ℝ} (hα : 0 < α) (W : ℝ → ℝ → ℂ) :
    (∃ f : Lp ℂ 2 (volume : Measure ℝ), ∀ ξ β : ℝ, W ξ β = qpwpt μ ψ f hα ξ β) ↔
      MemLp (fun q : ℝ × ℝ ↦ W q.1 q.2) 2 (volume : Measure (ℝ × ℝ)) ∧
        ∀ ξ₀ β₀ : ℝ, W ξ₀ β₀ = ∫ q : ℝ × ℝ, W q.1 q.2 * qpwptReproKernel μ ψ hα q.1 q.2 ξ₀ β₀ := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨hW, hrep⟩ ↦
    (exists_eq_qpwpt_iff_reproducing μ hψ hα hW).mpr hrep⟩
  have hW : MemLp (fun q : ℝ × ℝ ↦ W q.1 q.2) 2 (volume : Measure (ℝ × ℝ)) :=
    (memLp_qpwpt μ ψ f hα).ae_eq (.of_forall fun q ↦ (hf q.1 q.2).symm)
  exact ⟨hW, (exists_eq_qpwpt_iff_reproducing μ hψ hα hW).mp ⟨f, hf⟩⟩

end

end Papers.arxiv_2202_12942
