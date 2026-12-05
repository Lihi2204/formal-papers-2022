module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07207.PointInteraction

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Signed Birman–Schwinger Operators and Zero-Energy Resonance Theory

Signed Birman–Schwinger operators `u(-\Delta + \mu)⁻¹v`, first-order zero-energy asymptotics,
Albeverio's zero-energy resonance characterization
(`\label{eq:ZERcondphi}`–`\label{eq:psiL2locnotL2}`), and absence of zero-energy `H¹` eigenvalues
(`main.tex`, line 302) for `arXiv:2209.07207` (`v1`) under standard Lean axioms.

## Main declarations

* Signed Birman–Schwinger family and asymptotics: `potSignCLM`, `potSqrtL2`, `potSignedSqrtL2`,
  `birmanSchwingerKernel`, `birmanSchwingerOp`, `isCompactOperator_birmanSchwingerOp`,
  `tendsto_birmanSchwingerOp_zero`, `tendsto_birmanSchwingerOp_slope`.
* Zero-energy resonance (`\label{eq:ZERcondphi}`–`\label{eq:psiL2locnotL2}`): `resonancePsi`,
  `memLp_resonancePsi_restrict_compact`, `memLp_resonancePsi_iff_integral_eq_zero`,
  `not_memLp_resonancePsi_iff_integral_ne_zero`, `HasSimpleZeroEnergyResonance`,
  `eq_zero_of_schrodingerForm_zero_of_resonance`, `eq_zero_of_schrodingerFormOp_zero_of_resonance`.

## Formalization Notes

* In `\eqref{eq:psiL2locnotL2}` (`main.tex`, line 300), for
  `u(-\Delta)^{-1}v \phi = -\phi` and `\psi := (-\Delta)^{-1}v\phi`, `V\psi = v(u\psi) = -v\phi`, so
  `\int V\psi\,dx = -\int v\phi\,dx`; formalized in `integral_potMul_resonancePsi`.
-/

public section
noncomputable section
namespace Papers.arxiv_2209_07207
open Filter MeasureTheory Metric Set Topology FourierTransform
open scoped BesselPotentialSpace ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

/-! ### Section 1: `potSignCLM`, `L²` square-root factors, and signed `birmanSchwingerOp` -/

theorem potSign_mul_potSignedSqrt (V : R3 → ℝ) (x : R3) :
    potSign V x * potSignedSqrt V x = potSqrt V x := by
  rw [potSignedSqrt_apply, ← mul_assoc, potSign_apply, potSqrt_apply]
  split_ifs with h1 h2
  · simp
  · simp
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

private def potSignLinear (V : R3 → ℝ) (hV : AEStronglyMeasurable V MeasureTheory.volume) :
    L2R3 →ₗ[ℂ] L2R3 :=
  let hm (f : L2R3) := memLp_bdd_real_mul_l2 (aestronglyMeasurable_potSign hV) zero_le_one
    (ae_of_all _ (abs_potSign_le_one V)) f
  { toFun := fun f ↦ (hm f).toLp _
    map_add' := fun f₁ f₂ ↦ Lp.ext <| by
      filter_upwards [(hm (f₁ + f₂)).coeFn_toLp, Lp.coeFn_add ((hm f₁).toLp _) ((hm f₂).toLp _),
        (hm f₁).coeFn_toLp, (hm f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂] with x h12 hadd h1 h2 hf
      rw [h12, hadd, Pi.add_apply, h1, h2, hf, Pi.add_apply, mul_add]
    map_smul' := fun c f ↦ Lp.ext <| by
      filter_upwards [(hm (c • f)).coeFn_toLp, Lp.coeFn_smul c ((hm f).toLp _),
        (hm f).coeFn_toLp, Lp.coeFn_smul c f] with x hcf hsm h1 hf
      rw [RingHom.id_apply, hcf, hsm, Pi.smul_apply, h1, hf, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]; ring }

/-- Bounded multiplication operator `f ↦ sign(V) f` on `L²(ℝ³)`. -/
def potSignCLM (V : R3 → ℝ) (hV : AEStronglyMeasurable V MeasureTheory.volume) :
    L2R3 →L[ℂ] L2R3 :=
  (potSignLinear V hV).mkContinuous 1 fun f ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change ‖(memLp_bdd_real_mul_l2 (aestronglyMeasurable_potSign hV) zero_le_one
      (ae_of_all _ (abs_potSign_le_one V)) f).toLp _‖ ^ 2 ≤ ‖f‖ ^ 2
    have hto : (Lp.memLp f).toLp f = f := Lp.ext (Lp.memLp f).coeFn_toLp
    conv_rhs => rw [← hto]
    rw [MeasureTheory.MemLp.norm_toLp_sq, MeasureTheory.MemLp.norm_toLp_sq]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      (by simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (Lp.memLp f).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top) (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_potSign_le_one V x) 2
    nlinarith [sq_nonneg ‖f x‖]

theorem coeFn_potSignCLM (V : R3 → ℝ) (hV : AEStronglyMeasurable V MeasureTheory.volume)
    (f : L2R3) : (potSignCLM V hV f : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ (potSign V x : ℂ) * f x :=
  (memLp_bdd_real_mul_l2 (aestronglyMeasurable_potSign hV) zero_le_one
    (ae_of_all _ (abs_potSign_le_one V)) f).coeFn_toLp
theorem norm_potSignCLM_le (V : R3 → ℝ) (hV : AEStronglyMeasurable V MeasureTheory.volume) :
    ‖potSignCLM V hV‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
theorem isSelfAdjoint_potSignCLM (V : R3 → ℝ) (hV : AEStronglyMeasurable V MeasureTheory.volume) :
    IsSelfAdjoint (potSignCLM V hV) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro f g
  rw [ContinuousLinearMap.coe_coe, L2.inner_def, L2.inner_def]; exact integral_congr_ae (by
    filter_upwards [coeFn_potSignCLM V hV f, coeFn_potSignCLM V hV g] with x hf hg
    rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring)
theorem memLp_potSqrt_of_integrable {V : R3 → ℝ} (hV : Integrable V MeasureTheory.volume) :
    MemLp (fun x : R3 ↦ (potSqrt V x : ℂ)) 2 MeasureTheory.volume := by
  have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable
    (aestronglyMeasurable_potSqrt hV.aestronglyMeasurable)
  rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
  exact hV.norm.congr (ae_of_all _ fun x ↦ by
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (potSqrt_nonneg V x), potSqrt_sq, Real.norm_eq_abs])
theorem memLp_potSignedSqrt_of_integrable {V : R3 → ℝ} (hV : Integrable V MeasureTheory.volume) :
    MemLp (fun x : R3 ↦ (potSignedSqrt V x : ℂ)) 2 MeasureTheory.volume := by
  have hm := Complex.continuous_ofReal.comp_aestronglyMeasurable
    (aestronglyMeasurable_potSignedSqrt hV.aestronglyMeasurable)
  rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
  exact hV.norm.congr (ae_of_all _ fun x ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_potSignedSqrt, potSqrt_sq])

/-- `L²(ℝ³)` vector `v = √|V|` for `V ∈ L¹(ℝ³)`. -/
def potSqrtL2 (V : R3 → ℝ) (hV : Integrable V MeasureTheory.volume) : L2R3 :=
  (memLp_potSqrt_of_integrable hV).toLp _
/-- `L²(ℝ³)` vector `u = sign(V) √|V|` for `V ∈ L¹(ℝ³)`. -/
def potSignedSqrtL2 (V : R3 → ℝ) (hV : Integrable V MeasureTheory.volume) : L2R3 :=
  (memLp_potSignedSqrt_of_integrable hV).toLp _
theorem coeFn_potSqrtL2 (V : R3 → ℝ) (hV : Integrable V MeasureTheory.volume) :
    (potSqrtL2 V hV : R3 → ℂ) =ᵐ[MeasureTheory.volume] fun x ↦ (potSqrt V x : ℂ) :=
  (memLp_potSqrt_of_integrable hV).coeFn_toLp
theorem coeFn_potSignedSqrtL2 (V : R3 → ℝ) (hV : Integrable V MeasureTheory.volume) :
    (potSignedSqrtL2 V hV : R3 → ℂ) =ᵐ[MeasureTheory.volume] fun x ↦ (potSignedSqrt V x : ℂ) :=
  (memLp_potSignedSqrt_of_integrable hV).coeFn_toLp
theorem norm_potSqrtL2_sq {V : R3 → ℝ} (hV : Integrable V MeasureTheory.volume) :
    ‖potSqrtL2 V hV‖ ^ 2 = ∫ x : R3, |V x| := by
  rw [potSqrtL2, MeasureTheory.MemLp.norm_toLp_sq]; exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [Complex.norm_real, Real.norm_of_nonneg (potSqrt_nonneg V x), potSqrt_sq])
theorem norm_potSignedSqrtL2_sq {V : R3 → ℝ} (hV : Integrable V MeasureTheory.volume) :
    ‖potSignedSqrtL2 V hV‖ ^ 2 = ∫ x : R3, |V x| := by
  rw [potSignedSqrtL2, MeasureTheory.MemLp.norm_toLp_sq]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [Complex.norm_real, Real.norm_eq_abs, abs_potSignedSqrt, potSqrt_sq])
theorem inner_potSqrtL2_eq_integral {V : R3 → ℝ} (hV : Integrable V MeasureTheory.volume)
    (f : L2R3) : ⟪potSqrtL2 V hV, f⟫_ℂ = ∫ x : R3, (potSqrt V x : ℂ) * f x := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_potSqrtL2 V hV] with x hx
  rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
theorem integrable_potSqrt_mul_l2 {V : R3 → ℝ} (hV : Integrable V MeasureTheory.volume)
    (f : L2R3) : Integrable (fun x : R3 ↦ (potSqrt V x : ℂ) * f x) MeasureTheory.volume := by
  refine (L2.integrable_inner (𝕜 := ℂ) (potSqrtL2 V hV) f).congr ?_
  filter_upwards [coeFn_potSqrtL2 V hV] with x hx
  rw [hx, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
theorem inner_potSignCLM_potSignedSqrtL2 {V : R3 → ℝ} (hV : Integrable V MeasureTheory.volume)
    (f : L2R3) : ⟪potSignCLM V hV.aestronglyMeasurable f, potSignedSqrtL2 V hV⟫_ℂ =
      conj ⟪potSqrtL2 V hV, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
  filter_upwards [coeFn_potSignCLM V hV.aestronglyMeasurable f, coeFn_potSignedSqrtL2 V hV,
    coeFn_potSqrtL2 V hV] with x hsf hu hv
  rw [hsf, hu, hv, RCLike.inner_apply, RCLike.inner_apply, map_mul, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_ofReal]
  have hs : (potSign V x : ℂ) * (potSignedSqrt V x : ℂ) = (potSqrt V x : ℂ) := by
    rw [← Complex.ofReal_mul, potSign_mul_potSignedSqrt]
  linear_combination conj (f x) * hs

/-- Signed Birman–Schwinger kernel `u(x) G_μ(x - y) v(y)` (`μ ≥ 0`). -/
def birmanSchwingerKernel (V : R3 → ℝ) (μ : ℝ) (x y : R3) : ℂ :=
  ((potSignedSqrt V x * (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) *
    potSqrt V y : ℝ) : ℂ)
theorem birmanSchwingerKernel_apply (V : R3 → ℝ) (μ : ℝ) (x y : R3) :
    birmanSchwingerKernel V μ x y =
      ((potSignedSqrt V x * (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) *
        potSqrt V y : ℝ) : ℂ) := by rfl
theorem norm_birmanSchwingerKernel_eq (V : R3 → ℝ) (μ : ℝ) (x y : R3) :
    ‖birmanSchwingerKernel V μ x y‖ = ‖posBirmanSchwingerKernel V μ x y‖ := by
  rw [birmanSchwingerKernel_apply, posBirmanSchwingerKernel_apply, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_potSignedSqrt, abs_of_nonneg (potSqrt_nonneg V x)]
private theorem aestronglyMeasurable_potSqrt_fst {V : R3 → ℝ} (hV : MemRealRollnik V) :
    AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt V p.1)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
  (aestronglyMeasurable_potSqrt hV.aestronglyMeasurable).comp_quasiMeasurePreserving
    MeasureTheory.Measure.quasiMeasurePreserving_fst

private theorem aestronglyMeasurable_potSqrt_snd {V : R3 → ℝ} (hV : MemRealRollnik V) :
    AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt V p.2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
  (aestronglyMeasurable_potSqrt hV.aestronglyMeasurable).comp_quasiMeasurePreserving
    MeasureTheory.Measure.quasiMeasurePreserving_snd

theorem memLp_uncurry_birmanSchwingerKernel {V : R3 → ℝ} (hV : MemRealRollnik V)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    MemLp (Function.uncurry (birmanSchwingerKernel V μ)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hm1 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSignedSqrt V p.1)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSignedSqrt hV.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hmk : Measurable (fun p : R3 × R3 ↦
      Real.exp (-Real.sqrt μ * ‖p.1 - p.2‖) / (4 * Real.pi * ‖p.1 - p.2‖)) := by fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry (birmanSchwingerKernel V μ))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hm1.mul hmk.aestronglyMeasurable).mul (aestronglyMeasurable_potSqrt_snd hV))
  exact (memLp_uncurry_posBirmanSchwingerKernel hV hμ).mono hm
    (ae_of_all _ fun p ↦ (norm_birmanSchwingerKernel_eq V μ p.1 p.2).le)
/-- Signed Birman–Schwinger Hilbert–Schmidt operator `u(-\Delta + \mu)⁻¹v` on `L²(ℝ³)` (`μ ≥ 0`). -/
@[expose] def birmanSchwingerOp (V : R3 → ℝ) (hV : MemRealRollnik V) (μ : ℝ) (hμ : 0 ≤ μ) :
    L2R3 →L[ℂ] L2R3 :=
  MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel (memLp_uncurry_birmanSchwingerKernel hV hμ)
theorem birmanSchwingerOp_def (V : R3 → ℝ) (hV : MemRealRollnik V) (μ : ℝ) (hμ : 0 ≤ μ) :
    birmanSchwingerOp V hV μ hμ =
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel (memLp_uncurry_birmanSchwingerKernel hV hμ) :=
  rfl
theorem isHilbertSchmidt_birmanSchwingerOp {V : R3 → ℝ} (hV : MemRealRollnik V)
    {μ : ℝ} (hμ : 0 ≤ μ) : (birmanSchwingerOp V hV μ hμ).IsHilbertSchmidt :=
  MeasureTheory.Lp.isHilbertSchmidt_hilbertSchmidtIntegralOfKernel _
theorem isCompactOperator_birmanSchwingerOp {V : R3 → ℝ} (hV : MemRealRollnik V)
    {μ : ℝ} (hμ : 0 ≤ μ) : IsCompactOperator (birmanSchwingerOp V hV μ hμ) :=
  MeasureTheory.Lp.isCompactOperator_hilbertSchmidtIntegralOfKernel _

theorem hilbertSchmidtNorm_birmanSchwingerOp_le {V : R3 → ℝ} (hV : MemRealRollnik V)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (birmanSchwingerOp V hV μ hμ).hilbertSchmidtNorm ≤ rollnikNorm V / (4 * Real.pi) := by
  rw [birmanSchwingerOp, MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel]
  have heq : (∫ p : R3 × R3, ‖birmanSchwingerKernel V μ p.1 p.2‖ ^ 2 ∂
        (MeasureTheory.volume.prod MeasureTheory.volume)) =
      ∫ p : R3 × R3, ‖posBirmanSchwingerKernel V μ p.1 p.2‖ ^ 2 ∂
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; rw [norm_birmanSchwingerKernel_eq])
  rw [heq, ← MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel]
  exact hilbertSchmidtNorm_posBirmanSchwingerOp_le hV hμ

theorem isSelfAdjoint_posBirmanSchwingerOp {V : R3 → ℝ} (hV : MemRealRollnik V)
    {μ : ℝ} (hμ : 0 ≤ μ) : IsSelfAdjoint (posBirmanSchwingerOp V hV μ hμ) := by
  rw [posBirmanSchwingerOp_def]
  refine MeasureTheory.Lp.isSelfAdjoint_hilbertSchmidtIntegralOfKernel _ (ae_of_all _ fun p ↦ ?_)
  rw [posBirmanSchwingerKernel_apply, posBirmanSchwingerKernel_apply, RCLike.star_def,
    Complex.conj_ofReal, norm_sub_rev p.2 p.1]; congr 1; ring

theorem birmanSchwingerOp_eq_potSignCLM_comp {V : R3 → ℝ} (hV : MemRealRollnik V)
    {μ : ℝ} (hμ : 0 ≤ μ) : birmanSchwingerOp V hV μ hμ =
      (potSignCLM V hV.aestronglyMeasurable).comp (posBirmanSchwingerOp V hV μ hμ) := by
  ext f : 1; rw [birmanSchwingerOp, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
    ContinuousLinearMap.comp_apply]
  refine MeasureTheory.Lp.hilbertSchmidtIntegralCLM_eq_iff.mpr ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (memLp_uncurry_birmanSchwingerKernel hV hμ).coeFn_toLp,
    coeFn_potSignCLM V hV.aestronglyMeasurable (posBirmanSchwingerOp V hV μ hμ f),
    MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
      (memLp_uncurry_posBirmanSchwingerKernel hV hμ) f] with x hkx hsx hpx
  rw [hsx, posBirmanSchwingerOp_def, hpx, ← integral_const_mul]
  refine integral_congr_ae (hkx.mono fun y hky ↦ ?_); dsimp only
  rw [hky, Function.uncurry_apply_pair, birmanSchwingerKernel_apply,
    posBirmanSchwingerKernel_apply, potSignedSqrt_apply]; push_cast; ring

theorem potSignCLM_comp_birmanSchwingerOp {V : R3 → ℝ} (hV : MemRealRollnik V)
    {μ : ℝ} (hμ : 0 ≤ μ) : (potSignCLM V hV.aestronglyMeasurable).comp
      (birmanSchwingerOp V hV μ hμ) = posBirmanSchwingerOp V hV μ hμ := by
  ext f : 1; rw [ContinuousLinearMap.comp_apply, posBirmanSchwingerOp_def,
    MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def]; symm
  refine MeasureTheory.Lp.hilbertSchmidtIntegralCLM_eq_iff.mpr ?_
  filter_upwards [
    Measure.ae_ae_of_ae_prod (memLp_uncurry_posBirmanSchwingerKernel hV hμ).coeFn_toLp,
    coeFn_potSignCLM V hV.aestronglyMeasurable (birmanSchwingerOp V hV μ hμ f),
    MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
      (memLp_uncurry_birmanSchwingerKernel hV hμ) f] with x hkx hsx hbx
  rw [hsx, birmanSchwingerOp, hbx, ← integral_const_mul]
  refine integral_congr_ae (hkx.mono fun y hky ↦ ?_)
  have hreal : potSqrt V x * (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) *
      potSqrt V y = potSign V x * (potSignedSqrt V x *
        (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) * potSqrt V y) := by
    linear_combination (potSign_mul_potSignedSqrt V x).symm *
      (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) * potSqrt V y
  dsimp only; rw [hky, Function.uncurry_apply_pair, posBirmanSchwingerKernel_apply,
    birmanSchwingerKernel_apply, hreal, Complex.ofReal_mul, mul_assoc]

theorem birmanSchwingerOp_eq_posBirmanSchwingerOp_of_ae_nonneg {V : R3 → ℝ}
    (hV : MemRealRollnik V) (hV_nn : 0 ≤ᵐ[MeasureTheory.volume] V) {μ : ℝ} (hμ : 0 ≤ μ) :
    birmanSchwingerOp V hV μ hμ = posBirmanSchwingerOp V hV μ hμ := by
  rw [birmanSchwingerOp, posBirmanSchwingerOp_def,
    MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
    MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def]; congr 1
  refine MemLp.toLp_congr _ _ ?_
  have hp_nn : ∀ᵐ p : R3 × R3 ∂(MeasureTheory.volume.prod MeasureTheory.volume), 0 ≤ V p.1 :=
    (MeasureTheory.Measure.quasiMeasurePreserving_fst
      (μ := MeasureTheory.volume) (ν := MeasureTheory.volume)).tendsto_ae.eventually hV_nn
  filter_upwards [hp_nn] with p hp
  simp only [Function.uncurry, birmanSchwingerKernel_apply, posBirmanSchwingerKernel_apply,
    potSignedSqrt_eq_potSqrt_of_nonneg hp]

/-- Hilbert–Schmidt convergence `B_μ → B_0` as `μ → 0+`. -/
theorem tendsto_hilbertSchmidtNorm_birmanSchwingerOp_zero {V : R3 → ℝ} (hV : MemRealRollnik V) :
    Tendsto (fun μ : ℝ ↦
      (birmanSchwingerOp V hV (max μ 0) (le_max_right _ _) -
        birmanSchwingerOp V hV 0 le_rfl).hilbertSchmidtNorm) (𝓝[>] 0) (𝓝 0) := by
  let G : R3 → R3 → ℝ := fun x y ↦ potSqrt V x * potSqrt V y / (4 * Real.pi * ‖x - y‖)
  have hG : MemLp (Function.uncurry G) 2 (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hmn : Measurable (fun p : R3 × R3 ↦ (4 * Real.pi * ‖p.1 - p.2‖)⁻¹) := by fun_prop
    have hm : AEStronglyMeasurable (Function.uncurry G)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (((aestronglyMeasurable_potSqrt_fst hV).mul (aestronglyMeasurable_potSqrt_snd hV)).mul
        hmn.aestronglyMeasurable).congr (ae_of_all _ fun _ ↦ (div_eq_mul_inv _ _).symm)
    rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
    refine (hV.integrable.const_mul ((16 * Real.pi ^ 2)⁻¹)).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, G]
    have hnn : 0 ≤ potSqrt V p.1 * potSqrt V p.2 / (4 * Real.pi * ‖p.1 - p.2‖) :=
      div_nonneg (mul_nonneg (potSqrt_nonneg V p.1) (potSqrt_nonneg V p.2)) (by positivity)
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg hnn, div_pow, mul_pow,
      potSqrt_sq, potSqrt_sq, mul_pow]; ring
  have hbd : ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ᵐ p : R3 × R3 ∂
      (MeasureTheory.volume.prod MeasureTheory.volume),
      ‖birmanSchwingerKernel V (max μ 0) p.1 p.2‖ ≤ G p.1 p.2 := by
    refine Eventually.of_forall fun μ ↦ ae_of_all _ fun p ↦ ?_
    rw [norm_birmanSchwingerKernel_eq, posBirmanSchwingerKernel_apply]
    have hexp : Real.exp (-Real.sqrt (max μ 0) * ‖p.1 - p.2‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (max μ 0), norm_nonneg (p.1 - p.2)])
    have h0x := potSqrt_nonneg V p.1
    have h0y := potSqrt_nonneg V p.2
    have hnn : 0 ≤ potSqrt V p.1 *
        (Real.exp (-Real.sqrt (max μ 0) * ‖p.1 - p.2‖) / (4 * Real.pi * ‖p.1 - p.2‖)) *
        potSqrt V p.2 := mul_nonneg (mul_nonneg h0x (by positivity)) h0y
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]; dsimp only [G]
    calc potSqrt V p.1 *
          (Real.exp (-Real.sqrt (max μ 0) * ‖p.1 - p.2‖) / (4 * Real.pi * ‖p.1 - p.2‖)) *
          potSqrt V p.2
        ≤ potSqrt V p.1 * (1 / (4 * Real.pi * ‖p.1 - p.2‖)) * potSqrt V p.2 := by gcongr
      _ = potSqrt V p.1 * potSqrt V p.2 / (4 * Real.pi * ‖p.1 - p.2‖) := by ring
  have hlim : ∀ᵐ p : R3 × R3 ∂(MeasureTheory.volume.prod MeasureTheory.volume),
      Tendsto (fun μ : ℝ ↦ birmanSchwingerKernel V (max μ 0) p.1 p.2) (𝓝[>] 0)
        (𝓝 (birmanSchwingerKernel V 0 p.1 p.2)) := by
    refine ae_of_all _ fun p ↦ ?_
    simp_rw [birmanSchwingerKernel_apply]
    have hcont : Continuous (fun μ : ℝ ↦ ((potSignedSqrt V p.1 *
        (Real.exp (-Real.sqrt (max μ 0) * ‖p.1 - p.2‖) / (4 * Real.pi * ‖p.1 - p.2‖)) *
        potSqrt V p.2 : ℝ) : ℂ)) := by fun_prop
    have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [max_self] at ht
  exact MeasureTheory.Lp.tendsto_hilbertSchmidtNorm_of_dominated
    (fun μ ↦ memLp_uncurry_birmanSchwingerKernel hV (le_max_right μ 0))
    (memLp_uncurry_birmanSchwingerKernel hV le_rfl) hG hbd hlim

theorem tendsto_birmanSchwingerOp_zero {V : R3 → ℝ} (hV : MemRealRollnik V) :
    Tendsto (fun μ : ℝ ↦ birmanSchwingerOp V hV (max μ 0) (le_max_right _ _))
      (𝓝[>] 0) (𝓝 (birmanSchwingerOp V hV 0 le_rfl)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ L2R3
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun μ ↦ ?_)
    (tendsto_hilbertSchmidtNorm_birmanSchwingerOp_zero hV)
  have hhs := (isHilbertSchmidt_birmanSchwingerOp hV (le_max_right μ 0)).sub
    (isHilbertSchmidt_birmanSchwingerOp hV le_rfl)
  exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b
    ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mp hhs)

/-- First-order operator-norm asymptotics `(B_{ε²λ} - B_0) / ε → -(√λ / (4π)) |u⟩⟨v|` as `ε → 0+`
for `V ∈ ℛ ∩ L¹(ℝ³)` and `lam > 0`. -/
theorem tendsto_birmanSchwingerOp_slope {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦ (ε⁻¹ : ℂ) •
      (birmanSchwingerOp V hV (max ε 0 ^ 2 * lam) (by positivity) -
        birmanSchwingerOp V hV 0 le_rfl)) (𝓝[>] 0)
      (𝓝 (-(Real.sqrt lam / (4 * Real.pi) : ℂ) •
        ketBra (potSignedSqrtL2 V hV_int) (potSqrtL2 V hV_int))) := by
  let k : ℝ → R3 → R3 → ℂ := fun ε x y ↦
    if 0 < ε then
      (ε⁻¹ : ℂ) * (birmanSchwingerKernel V (ε ^ 2 * lam) x y - birmanSchwingerKernel V 0 x y)
    else 0
  let k₀ : R3 → R3 → ℂ := fun x y ↦
    -(Real.sqrt lam / (4 * Real.pi) : ℂ) * (potSignedSqrt V x : ℂ) * (potSqrt V y : ℂ)
  let G : R3 → R3 → ℝ := fun x y ↦
    (Real.sqrt lam / (4 * Real.pi)) * potSqrt V x * potSqrt V y
  have hG : MemLp (Function.uncurry G) 2 (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hm1 := aestronglyMeasurable_potSqrt_fst hV
    have hm2 := aestronglyMeasurable_potSqrt_snd hV
    have hm : AEStronglyMeasurable (Function.uncurry G)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (hm1.const_mul (Real.sqrt lam / (4 * Real.pi))).mul hm2
    rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
    refine ((hV_int.norm.mul_prod hV_int.norm).const_mul
      ((Real.sqrt lam / (4 * Real.pi)) ^ 2)).congr (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, G]
    have hnn : 0 ≤ (Real.sqrt lam / (4 * Real.pi)) * potSqrt V p.1 * potSqrt V p.2 :=
      mul_nonneg (mul_nonneg (by positivity) (potSqrt_nonneg V p.1)) (potSqrt_nonneg V p.2)
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg hnn, mul_pow, mul_pow,
      potSqrt_sq, potSqrt_sq, Real.norm_eq_abs, Real.norm_eq_abs]; ring
  have hk_mem (ε : ℝ) : MemLp (Function.uncurry (k ε)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    by_cases hε : 0 < ε
    · exact (((memLp_uncurry_birmanSchwingerKernel hV (by positivity : 0 ≤ ε ^ 2 * lam)).sub
        (memLp_uncurry_birmanSchwingerKernel hV le_rfl)).const_mul (ε⁻¹ : ℂ)).ae_eq
          (ae_of_all _ fun _ ↦ by simp [Function.uncurry, k, hε])
    · exact MemLp.zero.ae_eq (ae_of_all _ fun _ ↦ by simp [Function.uncurry, k, hε])
  have hk₀_mem : MemLp (Function.uncurry k₀) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hm1 : AEStronglyMeasurable (fun p : R3 × R3 ↦ (potSignedSqrt V p.1 : ℂ))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((aestronglyMeasurable_potSignedSqrt hV.aestronglyMeasurable).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_fst)
    have hm2 : AEStronglyMeasurable (fun p : R3 × R3 ↦ (potSqrt V p.2 : ℂ))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        ((aestronglyMeasurable_potSqrt hV.aestronglyMeasurable).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd)
    refine hG.mono' ((hm1.const_mul _).mul hm2) (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry, k₀, G]
    have hc : (-(Real.sqrt lam / (4 * Real.pi) : ℂ)) =
        ((-(Real.sqrt lam / (4 * Real.pi)) : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, norm_mul, hc, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_potSignedSqrt, Real.norm_of_nonneg (potSqrt_nonneg V p.2)]
  have hbd : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ p : R3 × R3 ∂
      (MeasureTheory.volume.prod MeasureTheory.volume), ‖k ε p.1 p.2‖ ≤ G p.1 p.2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ae_ne_prod_r3.mono fun p hp ↦ ?_
    have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    dsimp only [k, G]; simp only [hε, ↓reduceIte]
    rw [birmanSchwingerKernel_apply, birmanSchwingerKernel_apply,
      Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le, Real.sqrt_zero, neg_zero, zero_mul,
      Real.exp_zero]
    set t : ℝ := ε * Real.sqrt lam * ‖p.1 - p.2‖
    have ht_pos : 0 ≤ t := by positivity
    have hexp_le : 0 ≤ 1 - Real.exp (-t) ∧ 1 - Real.exp (-t) ≤ t :=
      ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
        by linarith [Real.add_one_le_exp (-t)]⟩
    have hrew : (ε⁻¹ : ℂ) * (((potSignedSqrt V p.1 *
          (Real.exp (-(ε * Real.sqrt lam) * ‖p.1 - p.2‖) / (4 * Real.pi * ‖p.1 - p.2‖)) *
          potSqrt V p.2 : ℝ) : ℂ) -
        ((potSignedSqrt V p.1 * (1 / (4 * Real.pi * ‖p.1 - p.2‖)) * potSqrt V p.2 : ℝ) : ℂ)) =
        ((-potSignedSqrt V p.1 * potSqrt V p.2 *
          ((1 - Real.exp (-t)) / (4 * Real.pi * ε * ‖p.1 - p.2‖)) : ℝ) : ℂ) := by
      have hnt : -(ε * Real.sqrt lam) * ‖p.1 - p.2‖ = -t := by dsimp [t]; ring
      rw [hnt, ← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1; field_simp [hε.ne', hd.ne', Real.pi_ne_zero]; ring
    rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_potSignedSqrt,
      abs_of_nonneg (potSqrt_nonneg V p.2), abs_of_nonneg (div_nonneg hexp_le.1 (by positivity))]
    have hfrac : (1 - Real.exp (-t)) / (4 * Real.pi * ε * ‖p.1 - p.2‖) ≤
        Real.sqrt lam / (4 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right hexp_le.2 (by positivity : 0 ≤ 4 * Real.pi)
      dsimp [t] at h2; linarith
    calc potSqrt V p.1 * potSqrt V p.2 *
          ((1 - Real.exp (-t)) / (4 * Real.pi * ε * ‖p.1 - p.2‖))
        ≤ potSqrt V p.1 * potSqrt V p.2 * (Real.sqrt lam / (4 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hfrac
            (mul_nonneg (potSqrt_nonneg V p.1) (potSqrt_nonneg V p.2))
      _ = (Real.sqrt lam / (4 * Real.pi)) * potSqrt V p.1 * potSqrt V p.2 := by ring
  have hlim : ∀ᵐ p : R3 × R3 ∂(MeasureTheory.volume.prod MeasureTheory.volume),
      Tendsto (fun ε : ℝ ↦ k ε p.1 p.2) (𝓝[>] 0) (𝓝 (k₀ p.1 p.2)) := by
    refine ae_ne_prod_r3.mono fun p hp ↦ ?_
    have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    set a : ℝ := Real.sqrt lam * ‖p.1 - p.2‖
    have hder : HasDerivAt (fun ε : ℝ ↦ Real.exp (-a * ε)) (-a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-a)).exp
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hder).mono_left
      (nhdsWithin_mono 0 (fun _ (hε : _ ∈ Set.Ioi (0 : ℝ)) ↦
        Set.mem_compl_singleton_iff.mpr (Set.mem_Ioi.mp hε).ne'))
    have hreal := ((hsl.div_const (4 * Real.pi * ‖p.1 - p.2‖)).const_mul
      (potSignedSqrt V p.1)).mul_const (potSqrt V p.2)
    have hval : potSignedSqrt V p.1 * (-a / (4 * Real.pi * ‖p.1 - p.2‖)) * potSqrt V p.2 =
        -(Real.sqrt lam / (4 * Real.pi)) * potSignedSqrt V p.1 * potSqrt V p.2 := by
      dsimp [a]; field_simp [hd.ne', Real.pi_ne_zero]
    rw [hval] at hreal
    have hc := (Complex.continuous_ofReal.tendsto _).comp hreal
    have hk0_eq : (((-(Real.sqrt lam / (4 * Real.pi)) * potSignedSqrt V p.1 *
        potSqrt V p.2 : ℝ) : ℂ)) = k₀ p.1 p.2 := by dsimp [k₀]; push_cast; ring
    rw [hk0_eq] at hc
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [Function.comp_apply, k]; simp only [hε, ↓reduceIte]
    rw [slope_def_field, sub_zero, mul_zero, Real.exp_zero, birmanSchwingerKernel_apply,
      birmanSchwingerKernel_apply, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le, Real.sqrt_zero,
      neg_zero, zero_mul, Real.exp_zero]
    have heq : -(ε * Real.sqrt lam) * ‖p.1 - p.2‖ = -a * ε := by dsimp [a]; ring
    rw [heq]; push_cast; field_simp [hε.ne', hd.ne', Real.pi_ne_zero]
  have hconv := MeasureTheory.Lp.tendsto_hilbertSchmidtIntegralOfKernel_of_dominated hk_mem
    hk₀_mem hG hbd hlim
  have hk₀_eq : MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hk₀_mem =
      -(Real.sqrt lam / (4 * Real.pi) : ℂ) •
        ketBra (potSignedSqrtL2 V hV_int) (potSqrtL2 V hV_int) := by
    ext f : 1
    rw [MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def]
    refine MeasureTheory.Lp.hilbertSchmidtIntegralCLM_eq_iff.mpr ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hk₀_mem.coeFn_toLp,
      Lp.coeFn_smul (-(Real.sqrt lam / (4 * Real.pi) : ℂ))
        (ketBra (potSignedSqrtL2 V hV_int) (potSqrtL2 V hV_int) f),
      Lp.coeFn_smul ⟪potSqrtL2 V hV_int, f⟫_ℂ (potSignedSqrtL2 V hV_int),
      coeFn_potSignedSqrtL2 V hV_int] with x hkx hsm1 hsm2 hu
    rw [_root_.smul_apply, hsm1, Pi.smul_apply, ketBra_apply, hsm2, Pi.smul_apply, hu,
      inner_potSqrtL2_eq_integral hV_int f, smul_eq_mul, smul_eq_mul,
      ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (hkx.mono fun y hky ↦ ?_)
    dsimp only; rw [hky, Function.uncurry_apply_pair]; dsimp only [k₀]; ring
  rw [hk₀_eq] at hconv
  refine hconv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hm : max ε 0 = ε := max_eq_left hε.le
  rw [MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def, birmanSchwingerOp, birmanSchwingerOp,
    MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
    MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
    ← MeasureTheory.Lp.hilbertSchmidtIntegralCLM_sub,
    ← MeasureTheory.Lp.hilbertSchmidtIntegralCLM_smul]
  congr 1
  set m₁ := memLp_uncurry_birmanSchwingerKernel hV (by positivity : 0 ≤ max ε 0 ^ 2 * lam)
  set m₀ := memLp_uncurry_birmanSchwingerKernel hV le_rfl
  apply Lp.ext
  filter_upwards [(hk_mem ε).coeFn_toLp,
    Lp.coeFn_smul (ε⁻¹ : ℂ) (m₁.toLp _ - m₀.toLp _),
    Lp.coeFn_sub (m₁.toLp _) (m₀.toLp _),
    m₁.coeFn_toLp, m₀.coeFn_toLp] with p hp hsm hsub h1 h0
  rw [hp, hsm, Pi.smul_apply, hsub, Pi.sub_apply, h1, h0]
  simp only [Function.uncurry, k, hε, ↓reduceIte, hm, smul_eq_mul]

/-! ### Section 2: Zero-energy resonance (`\label{eq:ZERcondphi}`–`\label{eq:psiL2locnotL2}`) -/

/-- Zero-energy resonance candidate `\psi = (-\Delta)⁻¹(v\phi)`. -/
def resonancePsi (V : R3 → ℝ) (φ : L2R3) (x : R3) : ℂ :=
  ∫ y : R3, ((4 * Real.pi * ‖x - y‖)⁻¹ : ℂ) * ((potSqrt V y : ℂ) * φ y)
theorem potSignedSqrt_mul_resonancePsi_ae {V : R3 → ℝ} (hV : MemRealRollnik V) (φ : L2R3) :
    (fun x : R3 ↦ (potSignedSqrt V x : ℂ) * resonancePsi V φ x) =ᵐ[MeasureTheory.volume]
      birmanSchwingerOp V hV 0 le_rfl φ := by
  filter_upwards [MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
    (memLp_uncurry_birmanSchwingerKernel hV le_rfl) φ] with x hx
  rw [birmanSchwingerOp, hx, resonancePsi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [birmanSchwingerKernel_apply, Real.sqrt_zero, neg_zero, zero_mul, Real.exp_zero, one_div]
  push_cast; ring
theorem potMul_resonancePsi_ae_of_eigenvec {V : R3 → ℝ} (hV : MemRealRollnik V) {φ : L2R3}
    (hφ : birmanSchwingerOp V hV 0 le_rfl φ = -φ) :
    (fun x : R3 ↦ (V x : ℂ) * resonancePsi V φ x) =ᵐ[MeasureTheory.volume]
      fun x : R3 ↦ -((potSqrt V x : ℂ) * φ x) := by
  filter_upwards [potSignedSqrt_mul_resonancePsi_ae hV φ, Lp.coeFn_neg φ] with x hx hneg
  have h1 : (birmanSchwingerOp V hV 0 le_rfl φ : R3 → ℂ) x = (-φ : L2R3) x := by rw [hφ]
  have hV_eq : (V x : ℂ) = (potSqrt V x : ℂ) * (potSignedSqrt V x : ℂ) := by
    rw [← Complex.ofReal_mul, potSqrt_mul_potSignedSqrt]
  rw [hV_eq, mul_assoc, hx, h1, hneg, Pi.neg_apply, mul_neg]
/-- Exact integral relation `\int V \psi = -\int v \phi`. -/
theorem integral_potMul_resonancePsi {V : R3 → ℝ} (hV : MemRealRollnik V)
    (_hV_int : Integrable V MeasureTheory.volume) {φ : L2R3}
    (hφ : birmanSchwingerOp V hV 0 le_rfl φ = -φ) :
    (∫ x : R3, (V x : ℂ) * resonancePsi V φ x) = -∫ x : R3, (potSqrt V x : ℂ) * φ x := by
  rw [integral_congr_ae (potMul_resonancePsi_ae_of_eigenvec hV hφ), integral_neg]
theorem integrable_inv_norm_sq_ball {R : ℝ} (hR : 0 < R) :
    let gR : ℝ → ℝ := fun r ↦ if r < R then r⁻¹ ^ 2 else 0
    Integrable (fun x : R3 ↦ gR ‖x‖) MeasureTheory.volume ∧
      (∫ x : R3, gR ‖x‖) = 4 * Real.pi * R := by
  intro gR
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure R3).real (Metric.ball 0 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have heq_on : Set.EqOn (fun r : ℝ ↦ r ^ (3 - 1) • gR r)
      (Set.indicator (Set.Ioo 0 R) (fun _ ↦ (1 : ℝ))) (Set.Ioi 0) := fun r (hr : 0 < r) ↦ by
    dsimp only [gR]; by_cases hlt : r < R
    · have hmem : r ∈ Set.Ioo 0 R := ⟨hr, hlt⟩
      simp only [hlt, ↓reduceIte, Set.indicator_of_mem hmem, smul_eq_mul]; field_simp [hr.ne']
    · simp only [hlt, ↓reduceIte, Set.indicator_of_notMem (fun hm : r ∈ Set.Ioo 0 R ↦ hlt hm.2),
        smul_zero]
  have hint_on : IntegrableOn (fun r : ℝ ↦ r ^ (3 - 1) • gR r) (Set.Ioi 0)
      MeasureTheory.volume :=
    IntegrableOn.congr_fun
      (((integrable_indicator_iff measurableSet_Ioo).mpr
        (integrableOn_const (hs := measure_Ioo_lt_top.ne))).integrableOn)
      (fun _ hr ↦ (heq_on hr).symm) measurableSet_Ioi
  refine ⟨by rwa [MeasureTheory.integrable_fun_norm_addHaar, finrank_r3], ?_⟩
  rw [MeasureTheory.integral_fun_norm_addHaar, finrank_r3, hvol,
    setIntegral_congr_fun measurableSet_Ioi heq_on, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, setIntegral_const,
    Real.volume_real_Ioo_of_le hR.le, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]; ring

theorem integrable_inv_norm_four_compl_ball {R : ℝ} (hR : 0 < R) :
    let hR_fn : ℝ → ℝ := fun r ↦ if R < r then r⁻¹ ^ 4 else 0
    Integrable (fun x : R3 ↦ hR_fn ‖x‖) MeasureTheory.volume ∧
      (∫ x : R3, hR_fn ‖x‖) = 4 * Real.pi * R⁻¹ := by
  intro hR_fn
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure R3).real (Metric.ball 0 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  have heq_on : Set.EqOn (fun r : ℝ ↦ r ^ (3 - 1) • hR_fn r)
      (Set.indicator (Set.Ioi R) (fun r : ℝ ↦ r⁻¹ ^ 2)) (Set.Ioi 0) := fun r (hr : 0 < r) ↦ by
    dsimp only [hR_fn]
    by_cases hgt : R < r
    · have hmem : r ∈ Set.Ioi R := hgt
      simp only [hgt, ↓reduceIte, Set.indicator_of_mem hmem, smul_eq_mul]; field_simp [hr.ne']
    · have hnot : r ∉ Set.Ioi R := hgt
      simp only [hgt, ↓reduceIte, Set.indicator_of_notMem hnot, smul_zero]
  have hderiv : ∀ t ∈ Set.Ici R, HasDerivAt (fun u : ℝ ↦ -u⁻¹) (t⁻¹ ^ 2) t := fun t ht ↦ by
    convert (hasDerivAt_inv (lt_of_lt_of_le hR ht).ne').neg using 1; ring
  have hinf : Tendsto (fun u : ℝ ↦ -u⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  have hint_ioi := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ sq_nonneg _) hinf
  have hval_ioi : (∫ r in Set.Ioi R, r⁻¹ ^ 2) = R⁻¹ := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_ioi hinf
  have hint_on : IntegrableOn (fun r : ℝ ↦ r ^ (3 - 1) • hR_fn r) (Set.Ioi 0)
      MeasureTheory.volume :=
    IntegrableOn.congr_fun
      (((integrable_indicator_iff measurableSet_Ioi).mpr hint_ioi).integrableOn)
      (fun _ hr ↦ (heq_on hr).symm) measurableSet_Ioi
  refine ⟨by rwa [MeasureTheory.integrable_fun_norm_addHaar, finrank_r3], ?_⟩
  rw [MeasureTheory.integral_fun_norm_addHaar, finrank_r3, hvol,
    setIntegral_congr_fun measurableSet_Ioi heq_on, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hR.le), hval_ioi, nsmul_eq_mul, smul_eq_mul]; ring

/-- Truncated zero-energy Green-potential kernel `1_{B(0, R)}(x) (4π ‖x - y‖)⁻¹ √|V(y)|`. -/
private def ballZeroGreenKernel (V : R3 → ℝ) (R : ℝ) (x y : R3) : ℂ :=
  @ite ℂ (x ∈ Metric.ball (0 : R3) R) (Classical.propDecidable _)
    (((4 * Real.pi * ‖x - y‖)⁻¹ * potSqrt V y : ℝ) : ℂ) 0

private theorem memLp_uncurry_ballZeroGreenKernel {V : R3 → ℝ}
    (hV_int : Integrable V MeasureTheory.volume) {R : ℝ} (_hR_pos : 0 < R) :
    MemLp (Function.uncurry (ballZeroGreenKernel V R)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  classical
  let kR := ballZeroGreenKernel V R
  have hm_ind : Measurable (fun p : R3 × R3 ↦
      if p.1 ∈ Metric.ball (0 : R3) R then (4 * Real.pi * ‖p.1 - p.2‖)⁻¹ else 0) :=
    Measurable.ite (measurableSet_ball.preimage measurable_fst)
      (by fun_prop : Measurable fun p : R3 × R3 ↦ (4 * Real.pi * ‖p.1 - p.2‖)⁻¹)
      measurable_const
  have hm_v : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt V p.2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSqrt hV_int.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hm : AEStronglyMeasurable (Function.uncurry kR)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hm_ind.aestronglyMeasurable.mul hm_v)).congr (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry, kR, ballZeroGreenKernel, Pi.mul_apply]
        by_cases hx : p.1 ∈ Metric.ball (0 : R3) R
        · simp only [hx, ↓reduceIte]
        · simp only [hx, ↓reduceIte, zero_mul, Complex.ofReal_zero])
  rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
  obtain ⟨hg1_int, hg1_val⟩ := integrable_inv_norm_sq_ball one_pos
  let maj_x (y : R3) (x : R3) : ℝ :=
    (16 * Real.pi ^ 2)⁻¹ * ((if ‖x - y‖ < 1 then ‖x - y‖⁻¹ ^ 2 else 0) +
      (Metric.ball (0 : R3) R).indicator (fun _ ↦ (1 : ℝ)) x)
  have hmaj_int (y : R3) : Integrable (maj_x y) MeasureTheory.volume :=
    ((hg1_int.comp_sub_right y).add
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne)))).const_mul _
  have hmaj_le (y : R3) (x : R3) : ‖Function.uncurry kR (x, y)‖ ^ 2 ≤
      |V y| * maj_x y x := by
    dsimp only [Function.uncurry, kR, ballZeroGreenKernel, maj_x]
    by_cases hx : x ∈ Metric.ball (0 : R3) R
    · simp only [hx, ↓reduceIte]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs, potSqrt_sq,
        Set.indicator_of_mem hx]
      have h1 : ((4 * Real.pi * ‖x - y‖)⁻¹) ^ 2 =
          (16 * Real.pi ^ 2)⁻¹ * ‖x - y‖⁻¹ ^ 2 := by ring
      have hvy_nn : 0 ≤ (16 * Real.pi ^ 2)⁻¹ * |V y| :=
        mul_nonneg (by positivity) (abs_nonneg (V y))
      by_cases hd : ‖x - y‖ < 1
      · simp only [hd, ↓reduceIte, h1]; linarith
      · simp only [hd, ↓reduceIte, h1]
        have hinv_le : ‖x - y‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_lt.mp hd)
        have hsq_le : ‖x - y‖⁻¹ ^ 2 ≤ 1 := by
          nlinarith [inv_nonneg.mpr (norm_nonneg (x - y))]
        nlinarith [mul_le_mul_of_nonneg_left hsq_le hvy_nn]
    · simp only [hx, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (abs_nonneg _)
        (mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> positivity)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)))
  set CR : ℝ := (16 * Real.pi ^ 2)⁻¹ *
    (4 * Real.pi * 1 + (MeasureTheory.volume : MeasureTheory.Measure R3).real (Metric.ball 0 R))
  have hCR_nn : 0 ≤ CR := by dsimp [CR]; positivity
  have hmaj_val (y : R3) : (∫ x : R3, maj_x y x) = CR := by
    dsimp only [maj_x, CR]
    rw [integral_const_mul, integral_add (hg1_int.comp_sub_right y)
      ((integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (hs := measure_ball_lt_top.ne))),
      MeasureTheory.integral_sub_right_eq_self (fun z : R3 ↦ if ‖z‖ < 1 then ‖z‖⁻¹ ^ 2 else 0) y,
      hg1_val, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul]; ring
  have hm_norm : AEStronglyMeasurable
      (fun p : R3 × R3 ↦ ‖Function.uncurry kR p‖ ^ (2 : ℝ≥0∞).toReal)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hm.norm
  refine ⟨hm_norm, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun p : R3 × R3 ↦ ‖‖Function.uncurry kR p‖ ^ (2 : ℝ≥0∞).toReal‖ₑ) =
      fun p : R3 × R3 ↦ ENNReal.ofReal (‖Function.uncurry kR p‖ ^ 2) := by
    ext p; rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← ofReal_norm,
      Real.norm_of_nonneg (sq_nonneg _)]
  rw [heq, MeasureTheory.lintegral_prod_symm
    (fun p : R3 × R3 ↦ ENNReal.ofReal (‖Function.uncurry kR p‖ ^ 2))
    (ENNReal.measurable_ofReal.comp_aemeasurable ((hm.norm.pow 2).aemeasurable))]
  have hle_y (y : R3) : (∫⁻ x : R3, ENNReal.ofReal (‖Function.uncurry kR (x, y)‖ ^ 2)) ≤
      ENNReal.ofReal (|V y| * CR) := by
    calc (∫⁻ x : R3, ENNReal.ofReal (‖Function.uncurry kR (x, y)‖ ^ 2))
        ≤ ∫⁻ x : R3, ENNReal.ofReal (|V y| * maj_x y x) :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hmaj_le y x)
      _ = ENNReal.ofReal (∫ x : R3, |V y| * maj_x y x) := by
          refine (ofReal_integral_eq_lintegral_ofReal ((hmaj_int y).const_mul |V y|)
            (ae_of_all _ fun x ↦ ?_)).symm
          exact (sq_nonneg _).trans (hmaj_le y x)
      _ = ENNReal.ofReal (|V y| * CR) := by rw [integral_const_mul, hmaj_val]
  calc (∫⁻ y : R3, ∫⁻ x : R3, ENNReal.ofReal (‖Function.uncurry kR (x, y)‖ ^ 2))
      ≤ ∫⁻ y : R3, ENNReal.ofReal (|V y| * CR) := lintegral_mono hle_y
    _ = ENNReal.ofReal (∫ y : R3, |V y| * CR) :=
        (ofReal_integral_eq_lintegral_ofReal (hV_int.norm.mul_const CR)
          (ae_of_all _ fun y ↦ mul_nonneg (abs_nonneg _) hCR_nn)).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Local square-integrability `\psi ∈ L²_loc(ℝ³)` on every compact subset `K ⊆ ℝ³`. -/
theorem memLp_resonancePsi_restrict_compact {V : R3 → ℝ}
    (hV_int : Integrable V MeasureTheory.volume) (φ : L2R3) {K : Set R3} (hK : IsCompact K) :
    MemLp (resonancePsi V φ) 2 (MeasureTheory.volume.restrict K) := by
  classical
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball (0 : R3)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_max_of_lt_right one_pos
  have hKR : K ⊆ Metric.ball (0 : R3) R :=
    hKR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  have hkR := memLp_uncurry_ballZeroGreenKernel hV_int hR_pos
  have hmem := MeasureTheory.Lp.memLp_integral_uncurry_mul hkR φ
  have hmem_ind : MemLp ((Metric.ball (0 : R3) R).indicator (resonancePsi V φ)) 2
      MeasureTheory.volume := by
    refine hmem.ae_eq (ae_of_all _ fun x ↦ ?_)
    dsimp only [ballZeroGreenKernel, resonancePsi]
    by_cases hx : x ∈ Metric.ball (0 : R3) R
    · rw [Set.indicator_of_mem hx]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      simp only [hx, ↓reduceIte]; push_cast; ring
    · rw [Set.indicator_of_notMem hx]
      exact integral_eq_zero_of_ae (ae_of_all _ fun _ ↦ by simp [hx])
  have hmem_ball : MemLp (resonancePsi V φ) 2
      (MeasureTheory.volume.restrict (Metric.ball 0 R)) :=
    (hmem_ind.restrict (Metric.ball (0 : R3) R)).ae_eq
      ((ae_restrict_mem measurableSet_ball).mono fun _ hx ↦ Set.indicator_of_mem hx _)
  exact hmem_ball.mono_measure (Measure.restrict_mono hKR le_rfl)

private theorem not_memLp_coulombKernel :
    ¬ MemLp (fun x : R3 ↦ ((4 * Real.pi * ‖x‖)⁻¹ : ℂ)) 2 MeasureTheory.volume := by
  intro hmem
  have hint := hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_inv] at hint
  let g : ℝ → ℝ := fun r ↦ ((4 * Real.pi * |r|)⁻¹) ^ 2
  have hint_g : Integrable (fun x : R3 ↦ g ‖x‖) MeasureTheory.volume := by
    refine hint.congr (ae_of_all _ fun x ↦ ?_); dsimp only [g]
    have hc : (4 : ℂ) * (Real.pi : ℂ) * (‖x‖ : ℂ) = ((4 * Real.pi * |‖x‖| : ℝ) : ℂ) := by
      rw [abs_of_nonneg (norm_nonneg x)]; push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [MeasureTheory.integrable_fun_norm_addHaar, finrank_r3] at hint_g
  have hint_1 : IntegrableOn (fun r : ℝ ↦ r ^ 2 * g r) (Set.Ioi 1) MeasureTheory.volume := by
    simpa [smul_eq_mul] using hint_g.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) MeasureTheory.volume := by
    refine IntegrableOn.congr_fun (hint_1.const_mul (16 * Real.pi ^ 2))
      (fun r (hr : 1 < r) ↦ ?_) measurableSet_Ioi
    dsimp only [g]; rw [abs_of_pos (zero_lt_one.trans hr)]
    field_simp [(zero_lt_one.trans hr).ne', Real.pi_ne_zero]; ring
  obtain ⟨m, hm⟩ := exists_nat_gt (∫ _ in Set.Ioi (1 : ℝ), (1 : ℝ))
  have hle := setIntegral_mono_set hconst (ae_of_all _ fun _ ↦ zero_le_one)
    (Eventually.of_forall (fun r (hr : r ∈ Set.Ioo (1 : ℝ) (1 + m)) ↦ hr.1))
  rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m]),
    smul_eq_mul, mul_one, add_sub_cancel_left] at hle
  linarith

/-- **Albeverio's Zero-Energy Resonance Criterion**: if
`(1 + ‖·‖) V ∈ L¹(ℝ³)`, then for any `φ ∈ L²(ℝ³)`, `\psi = (-\Delta)⁻¹(v\phi)` belongs to `L²(ℝ³)`
if and only if `\int_{\mathbb{R}^3} \sqrt{|V(x)|}\,\phi(x)\,dx = 0`. -/
theorem memLp_resonancePsi_iff_integral_eq_zero {V : R3 → ℝ}
    (hV_w : Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume) (φ : L2R3) :
    MemLp (resonancePsi V φ) 2 MeasureTheory.volume ↔
      (∫ x : R3, (potSqrt V x : ℂ) * φ x) = 0 := by
  classical
  have hV_int : Integrable V MeasureTheory.volume := by
    have hm : AEStronglyMeasurable V MeasureTheory.volume := by
      have hc : Continuous (fun x : R3 ↦ (1 + ‖x‖)⁻¹) :=
        Continuous.inv₀ (continuous_const.add continuous_norm) fun _ ↦ by positivity
      exact (hc.aestronglyMeasurable.mul hV_w.aestronglyMeasurable).congr (ae_of_all _ fun x ↦ by
        dsimp only [Pi.mul_apply]; field_simp [(by positivity : (1 : ℝ) + ‖x‖ ≠ 0)])
    refine hV_w.norm.mono' hm (ae_of_all _ fun x ↦ ?_)
    calc |V x| ≤ (1 + ‖x‖) * |V x| := by nlinarith [norm_nonneg x, abs_nonneg (V x)]
      _ = |(1 + ‖x‖) * V x| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + ‖x‖)]
      _ = ‖(1 + ‖x‖) * V x‖ := (Real.norm_eq_abs _).symm
  let kDiff : R3 → R3 → ℂ := fun x y ↦
    ((((4 * Real.pi * ‖x - y‖)⁻¹ - (4 * Real.pi * ‖x‖)⁻¹) * potSqrt V y : ℝ) : ℂ)
  have hkDiff : MemLp (Function.uncurry kDiff) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hm1 : Measurable (fun p : R3 × R3 ↦
        (4 * Real.pi * ‖p.1 - p.2‖)⁻¹ - (4 * Real.pi * ‖p.1‖)⁻¹) := by fun_prop
    have hm2 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt V p.2)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      (aestronglyMeasurable_potSqrt hV_int.aestronglyMeasurable).comp_quasiMeasurePreserving
        MeasureTheory.Measure.quasiMeasurePreserving_snd
    have hm : AEStronglyMeasurable (Function.uncurry kDiff)
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable (hm1.aestronglyMeasurable.mul hm2)
    rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
    refine ⟨(Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hm.norm,
      ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun p : R3 × R3 ↦ ‖‖Function.uncurry kDiff p‖ ^ (2 : ℝ≥0∞).toReal‖ₑ) =
        fun p : R3 × R3 ↦ ENNReal.ofReal (‖Function.uncurry kDiff p‖ ^ 2) := by
      ext p; rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← ofReal_norm,
        Real.norm_of_nonneg (sq_nonneg _)]
    rw [heq, MeasureTheory.lintegral_prod_symm
      (fun p : R3 × R3 ↦ ENNReal.ofReal (‖Function.uncurry kDiff p‖ ^ 2))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hm.norm.pow 2).aemeasurable)]
    set C₀ : ℝ := 3 / Real.pi
    have hC₀_nn : 0 ≤ C₀ := by dsimp [C₀]; positivity
    have hle_y (y : R3) : (∫⁻ x : R3, ENNReal.ofReal (‖Function.uncurry kDiff (x, y)‖ ^ 2)) ≤
        ENNReal.ofReal (C₀ * ((1 + ‖y‖) * |V y|)) := by
      by_cases hy0 : y = 0
      · subst hy0
        have h0 : (fun x : R3 ↦ ENNReal.ofReal (‖Function.uncurry kDiff (x, 0)‖ ^ 2)) =
            fun _ ↦ 0 := by ext x; simp [Function.uncurry, kDiff]
        rw [h0, lintegral_zero]; exact bot_le
      · set r : ℝ := ‖y‖
        have hr_pos : 0 < r := norm_pos_iff.mpr hy0
        obtain ⟨hg2_int, hg2_val⟩ := integrable_inv_norm_sq_ball (mul_pos two_pos hr_pos)
        obtain ⟨hg3_int, hg3_val⟩ := integrable_inv_norm_sq_ball
          (mul_pos (by norm_num : (0 : ℝ) < 3) hr_pos)
        obtain ⟨hh2_int, hh2_val⟩ := integrable_inv_norm_four_compl_ball (mul_pos two_pos hr_pos)
        let maj12 (x : R3) : ℝ :=
          (if ‖x - y‖ < 3 * r then ‖x - y‖⁻¹ ^ 2 else 0) +
            (if ‖x‖ < 2 * r then ‖x‖⁻¹ ^ 2 else 0)
        let maj_y (x : R3) : ℝ :=
          (8 * Real.pi ^ 2)⁻¹ * maj12 x +
            (4 * Real.pi ^ 2)⁻¹ * r ^ 2 * (if 2 * r < ‖x‖ then ‖x‖⁻¹ ^ 4 else 0)
        have hmaj12_int : Integrable maj12 MeasureTheory.volume :=
          (hg3_int.comp_sub_right y).add hg2_int
        have hmaj_int : Integrable maj_y MeasureTheory.volume :=
          (hmaj12_int.const_mul _).add (hh2_int.const_mul _)
        have hsphere : ∀ᵐ x : R3 ∂MeasureTheory.volume, ‖x‖ ≠ 2 * r := by
          have hs0 : (MeasureTheory.volume : MeasureTheory.Measure R3)
              (Metric.sphere (0 : R3) (2 * r)) = 0 := by
            simpa using MeasureTheory.Measure.addHaar_sphere (μ := MeasureTheory.volume)
              (0 : R3) (2 * r)
          exact ae_iff.mpr (by convert hs0 using 2; ext x; simp)
        have hpt : ∀ᵐ x : R3 ∂MeasureTheory.volume,
            ‖Function.uncurry kDiff (x, y)‖ ^ 2 ≤ |V y| * maj_y x := by
          filter_upwards [hsphere] with x hxs
          dsimp only [Function.uncurry, kDiff, maj_y, maj12]
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs, potSqrt_sq,
            mul_comm _ |V y|]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (V y))
          rcases lt_trichotomy ‖x‖ (2 * r) with hlt | heq_r | hgt
          · have hxy_lt : ‖x - y‖ < 3 * r :=
              (norm_sub_le x y).trans_lt (by linarith [hlt])
            have hnot_gt : ¬ (2 * r < ‖x‖) := not_lt_of_gt hlt
            simp only [hxy_lt, hlt, hnot_gt, ↓reduceIte]
            have hsq : ((4 * Real.pi * ‖x - y‖)⁻¹ - (4 * Real.pi * ‖x‖)⁻¹) ^ 2 ≤
                2 * ((4 * Real.pi * ‖x - y‖)⁻¹ ^ 2 + (4 * Real.pi * ‖x‖)⁻¹ ^ 2) := by
              nlinarith [sq_nonneg ((4 * Real.pi * ‖x - y‖)⁻¹ + (4 * Real.pi * ‖x‖)⁻¹)]
            have hrew : 2 * ((4 * Real.pi * ‖x - y‖)⁻¹ ^ 2 + (4 * Real.pi * ‖x‖)⁻¹ ^ 2) =
                (8 * Real.pi ^ 2)⁻¹ * (‖x - y‖⁻¹ ^ 2 + ‖x‖⁻¹ ^ 2) := by ring
            nlinarith [hsq, hrew]
          · exact False.elim (hxs heq_r)
          · simp only [hgt, ↓reduceIte]
            have hx_pos : 0 < ‖x‖ := lt_trans (mul_pos two_pos hr_pos) hgt
            have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
              have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa using norm_add_le (x - y) y
              dsimp [r] at hgt; linarith
            have hxy_pos : 0 < ‖x - y‖ := lt_of_lt_of_le (half_pos hx_pos) hxy_ge
            have hdiff_abs : |(4 * Real.pi * ‖x - y‖)⁻¹ - (4 * Real.pi * ‖x‖)⁻¹| ≤
                (2 * Real.pi)⁻¹ * r * ‖x‖⁻¹ ^ 2 := by
              have h1 : (4 * Real.pi * ‖x - y‖)⁻¹ - (4 * Real.pi * ‖x‖)⁻¹ =
                  (‖x‖ - ‖x - y‖) / (4 * Real.pi * ‖x - y‖ * ‖x‖) := by
                field_simp [hx_pos.ne', hxy_pos.ne', Real.pi_ne_zero]
              have hnum : |‖x‖ - ‖x - y‖| ≤ r := by
                simpa [r, sub_sub_cancel] using abs_norm_sub_norm_le x (x - y)
              rw [h1, abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi * ‖x - y‖ * ‖x‖)]
              calc |‖x‖ - ‖x - y‖| / (4 * Real.pi * ‖x - y‖ * ‖x‖)
                  ≤ r / (4 * Real.pi * (‖x‖ / 2) * ‖x‖) := by
                    rw [div_le_div_iff₀ (by positivity) (by positivity)]
                    have hm1 := mul_le_mul_of_nonneg_right hnum
                      (by positivity : 0 ≤ 2 * Real.pi * ‖x‖ ^ 2)
                    have hden_le : 2 * Real.pi * ‖x‖ ^ 2 ≤ 4 * Real.pi * ‖x - y‖ * ‖x‖ := by
                      have hmul := mul_le_mul_of_nonneg_right hxy_ge
                        (by positivity : 0 ≤ 4 * Real.pi * ‖x‖)
                      linarith
                    have hm2 := mul_le_mul_of_nonneg_left hden_le hr_pos.le
                    linarith
                _ = (2 * Real.pi)⁻¹ * r * ‖x‖⁻¹ ^ 2 := by
                    field_simp [hx_pos.ne', Real.pi_ne_zero]; ring
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
            rw [sq_abs] at hsq
            have hrew : ((2 * Real.pi)⁻¹ * r * ‖x‖⁻¹ ^ 2) ^ 2 =
                (4 * Real.pi ^ 2)⁻¹ * r ^ 2 * ‖x‖⁻¹ ^ 4 := by ring
            have hnn_first : 0 ≤ (8 * Real.pi ^ 2)⁻¹ *
                ((if ‖x - y‖ < 3 * r then ‖x - y‖⁻¹ ^ 2 else 0) +
                  (if ‖x‖ < 2 * r then ‖x‖⁻¹ ^ 2 else 0)) := by split_ifs <;> positivity
            linarith
        have hmaj_val : (∫ x : R3, maj_y x) = C₀ * r := by
          dsimp only [maj_y, C₀]
          rw [integral_add (hmaj12_int.const_mul _) (hh2_int.const_mul _), integral_const_mul]
          dsimp only [maj12]
          rw [integral_add (hg3_int.comp_sub_right y) hg2_int,
            MeasureTheory.integral_sub_right_eq_self
              (fun z : R3 ↦ if ‖z‖ < 3 * r then ‖z‖⁻¹ ^ 2 else 0) y,
            hg3_val, hg2_val, integral_const_mul, hh2_val]
          field_simp [Real.pi_ne_zero, hr_pos.ne']; ring
        have hmaj_nn : ∀ᵐ x : R3 ∂MeasureTheory.volume, 0 ≤ |V y| * maj_y x :=
          hpt.mono fun x hx ↦ (sq_nonneg _).trans hx
        calc (∫⁻ x : R3, ENNReal.ofReal (‖Function.uncurry kDiff (x, y)‖ ^ 2))
            ≤ ∫⁻ x : R3, ENNReal.ofReal (|V y| * maj_y x) :=
              lintegral_mono_ae (hpt.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
          _ = ENNReal.ofReal (∫ x : R3, |V y| * maj_y x) :=
              (ofReal_integral_eq_lintegral_ofReal (hmaj_int.const_mul |V y|) hmaj_nn).symm
          _ = ENNReal.ofReal (C₀ * (r * |V y|)) := by rw [integral_const_mul, hmaj_val]; ring_nf
          _ ≤ ENNReal.ofReal (C₀ * ((1 + ‖y‖) * |V y|)) :=
              ENNReal.ofReal_le_ofReal (by dsimp [r]; nlinarith [abs_nonneg (V y)])
    calc (∫⁻ y : R3, ∫⁻ x : R3, ENNReal.ofReal (‖Function.uncurry kDiff (x, y)‖ ^ 2))
        ≤ ∫⁻ y : R3, ENNReal.ofReal (C₀ * ((1 + ‖y‖) * |V y|)) := lintegral_mono hle_y
      _ = ENNReal.ofReal (∫ y : R3, C₀ * ((1 + ‖y‖) * |V y|)) := by
          have hw_abs : Integrable (fun y : R3 ↦ (1 + ‖y‖) * |V y|) MeasureTheory.volume :=
            hV_w.norm.congr (ae_of_all _ fun y ↦ by
              calc ‖(1 + ‖y‖) * V y‖ = |(1 + ‖y‖) * V y| := Real.norm_eq_abs _
                _ = (1 + ‖y‖) * |V y| := by
                  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + ‖y‖)])
          exact (ofReal_integral_eq_lintegral_ofReal (hw_abs.const_mul C₀)
            (ae_of_all _ fun y ↦ by positivity)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  set c : ℂ := ∫ y : R3, (potSqrt V y : ℂ) * φ y
  set ψ₁ : L2R3 := MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hkDiff φ
  have hdecomp : (resonancePsi V φ : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x : R3 ↦ c * ((4 * Real.pi * ‖x‖)⁻¹ : ℂ) + ψ₁ x := by
    have hae_int : ∀ᵐ x : R3 ∂MeasureTheory.volume,
        Integrable (fun y : R3 ↦ kDiff x y * φ y) MeasureTheory.volume := by
      filter_upwards [Measure.ae_ae_of_ae_prod hkDiff.coeFn_toLp,
        MeasureTheory.Lp.ae_integrable_kernel_mul (hkDiff.toLp (Function.uncurry kDiff)) φ]
        with x hkx hint
      exact hint.congr (hkx.mono fun y hky ↦ by dsimp only; rw [hky, Function.uncurry_apply_pair])
    filter_upwards [hae_int, MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel hkDiff φ]
      with x hint_x hψ₁_x
    have hint_c : Integrable (fun y : R3 ↦ ((4 * Real.pi * ‖x‖)⁻¹ : ℂ) *
        ((potSqrt V y : ℂ) * φ y)) MeasureTheory.volume :=
      (integrable_potSqrt_mul_l2 hV_int φ).const_mul _
    have hsum : (fun y : R3 ↦ ((4 * Real.pi * ‖x - y‖)⁻¹ : ℂ) * ((potSqrt V y : ℂ) * φ y)) =
        fun y : R3 ↦ ((4 * Real.pi * ‖x‖)⁻¹ : ℂ) * ((potSqrt V y : ℂ) * φ y) +
          kDiff x y * φ y := by ext y; dsimp only [kDiff]; push_cast; ring
    rw [resonancePsi, hsum, integral_add hint_c hint_x, integral_const_mul, hψ₁_x]
    dsimp only [c]; ring
  constructor
  · intro hmem
    have hc_mem : MemLp (fun x : R3 ↦ c * ((4 * Real.pi * ‖x‖)⁻¹ : ℂ)) 2
        MeasureTheory.volume :=
      ((hmem.sub (Lp.memLp ψ₁)).ae_eq (hdecomp.mono fun x hx ↦ by
        simp only [Pi.sub_apply, hx, add_sub_cancel_right]))
    by_contra hc_ne
    exact not_memLp_coulombKernel
      ((hc_mem.const_mul c⁻¹).ae_eq (ae_of_all _ fun _ ↦ inv_mul_cancel_left₀ hc_ne _))
  · intro hc0
    exact (Lp.memLp ψ₁).ae_eq (hdecomp.mono fun x hx ↦ by
      dsimp only at hx ⊢; rw [hx, hc0, zero_mul, zero_add])

theorem not_memLp_resonancePsi_iff_integral_ne_zero {V : R3 → ℝ}
    (hV_w : Integrable (fun x : R3 ↦ (1 + ‖x‖) * V x) MeasureTheory.volume) (φ : L2R3) :
    ¬ MemLp (resonancePsi V φ) 2 MeasureTheory.volume ↔
      (∫ x : R3, (potSqrt V x : ℂ) * φ x) ≠ 0 :=
  (memLp_resonancePsi_iff_integral_eq_zero hV_w φ).not

/-- Simple zero-energy resonance condition (`\label{eq:ZERcondphi}`–`\label{eq:ZERcondphi2}`):
`φ ∈ L²(ℝ³) \ {0}` is the unique (up to scalar multiples) eigenvector of `u(-\Delta)⁻¹v` with
eigenvalue `-1`, and `\psi = (-\Delta)⁻¹(v\phi) ∉ L²(ℝ³)`. -/
@[expose] def HasSimpleZeroEnergyResonance (V : R3 → ℝ) (hV : MemRealRollnik V) (φ : L2R3) : Prop :=
  φ ≠ 0 ∧
    birmanSchwingerOp V hV 0 le_rfl φ = -φ ∧
    (∀ φ' : L2R3, birmanSchwingerOp V hV 0 le_rfl φ' = -φ' → ∃ c : ℂ, φ' = c • φ) ∧
    ¬ MemLp (resonancePsi V φ) 2 MeasureTheory.volume

private theorem tendsto_smul_neg_resolvent_freeNegLaplacian_zero (f : L2R3) :
    Tendsto (fun n : ℕ ↦
      ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        (-freeNegLaplacian.resolvent (-((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))) f)
      atTop (𝓝 0) := by
  have hlam (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hiso (n : ℕ) :
      ‖((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
          (-freeNegLaplacian.resolvent (-((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ))) f - 0‖ ^ 2 =
        ∫ ξ : R3, (((n : ℝ) + 1)⁻¹ / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 2 *
          ‖(𝓕 f : L2R3) ξ‖ ^ 2 := by
    set ln : ℝ := ((n : ℝ) + 1)⁻¹
    have hln : 0 < ln := hlam n
    rw [sub_zero, ← (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).norm_map, map_smul]
    change ‖(ln : ℂ) • 𝓕 ((-freeNegLaplacian.resolvent (-(ln : ℂ))) f)‖ ^ 2 = _
    rw [neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM hln,
      MeasureTheory.Lp.fourier_fourierMultiplierCLM]
    set mSym := (memLp_freeResolventSymbol hln).toLp (freeResolventSymbol ln)
    set w : L2R3 := (ln : ℂ) • (mSym • 𝓕 f : L2R3)
    have hto : (Lp.memLp w).toLp w = w := Lp.ext (Lp.memLp w).coeFn_toLp
    conv_lhs => rw [← hto]
    rw [MeasureTheory.MemLp.norm_toLp_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul (ln : ℂ) (mSym • 𝓕 f : L2R3),
      Lp.coeFn_lpSMul (r := 2) mSym (𝓕 f),
      (memLp_freeResolventSymbol hln).coeFn_toLp] with ξ hsm1 hsm2 hsym
    change ‖w ξ‖ ^ 2 = _
    have hwξ : w ξ = (ln : ℂ) • (mSym ξ • (𝓕 f : L2R3) ξ) := by
      dsimp only [w]; rw [hsm1, Pi.smul_apply, hsm2]; rfl
    have hsym_n : ‖freeResolventSymbol ln ξ‖ = (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ln)⁻¹ := by
      rw [freeResolventSymbol_apply, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hwξ, hsym, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, hsym_n, Complex.norm_real,
      Real.norm_of_nonneg hln.le, ← mul_assoc, ← div_eq_mul_inv, mul_pow]
  have hsq_lim : Tendsto (fun n : ℕ ↦
      ∫ ξ : R3, (((n : ℝ) + 1)⁻¹ / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 2 *
        ‖(𝓕 f : L2R3) ξ‖ ^ 2) atTop (𝓝 0) := by
    have hint_f : Integrable (fun ξ : R3 ↦ ‖(𝓕 f : L2R3) ξ‖ ^ 2) MeasureTheory.volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
        (Lp.memLp (𝓕 f)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hae_ne : ∀ᵐ ξ : R3 ∂MeasureTheory.volume, ξ ≠ 0 := by
      change ({0} : Set R3)ᶜ ∈ ae (MeasureTheory.volume : MeasureTheory.Measure R3)
      rw [mem_ae_iff, compl_compl]; exact measure_singleton (0 : R3)
    let fn (n : ℕ) (ξ : R3) : ℝ :=
      (((n : ℝ) + 1)⁻¹ / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 2
    have hfn_cont (n : ℕ) : Continuous (fn n) := by
      refine (Continuous.div continuous_const ?_ fun ξ ↦ ?_).pow 2
      · fun_prop
      · positivity
    have ht := MeasureTheory.tendsto_integral_of_dominated_convergence
      (F := fun n ξ ↦ fn n ξ * ‖(𝓕 f : L2R3) ξ‖ ^ 2) (f := fun _ : R3 ↦ (0 : ℝ))
      (fun ξ : R3 ↦ ‖(𝓕 f : L2R3) ξ‖ ^ 2)
      (fun n ↦ (hfn_cont n).aestronglyMeasurable.mul hint_f.aestronglyMeasurable) hint_f
      (fun n ↦ ae_of_all _ fun ξ ↦ by
        dsimp only [fn]
        have hle1 : ((n : ℝ) + 1)⁻¹ / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ((n : ℝ) + 1)⁻¹) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [sq_nonneg (2 * Real.pi * ‖ξ‖)])
        have hsq1 :
            (((n : ℝ) + 1)⁻¹ / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) ^ 2 ≤ 1 := by
          nlinarith [div_nonneg (hlam n).le (by positivity :
            0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ((n : ℝ) + 1)⁻¹)]
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) hsq1)
      (hae_ne.mono fun ξ hξ ↦ by
        dsimp only [fn]
        have hpos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 :=
          mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hξ))
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hden : Tendsto (fun n : ℕ ↦ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ((n : ℝ) + 1)⁻¹)
            atTop (𝓝 (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)) := by
          simpa only [add_zero] using
            (tendsto_const_nhds (x := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2)).add hinv
        have hdiv : Tendsto (fun n : ℕ ↦
            ((n : ℝ) + 1)⁻¹ / (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
          simpa only [zero_div, Pi.div_def] using hinv.div hden hpos.ne'
        simpa using (hdiv.pow 2).mul_const (‖(𝓕 f : L2R3) ξ‖ ^ 2))
    rw [MeasureTheory.integral_zero] at ht; exact ht
  have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim; rw [Real.sqrt_zero] at hrt
  refine hrt.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; rw [← hiso n, Real.sqrt_sq (norm_nonneg _)]

private theorem tendsto_clm_apply_const {α : Type*} {l : Filter α}
    {T : α → L2R3 →L[ℂ] L2R3} {T₀ : L2R3 →L[ℂ] L2R3} (hT : Tendsto T l (𝓝 T₀)) (x : L2R3) :
    Tendsto (fun i ↦ T i x) l (𝓝 (T₀ x)) :=
  ((ContinuousLinearMap.apply ℂ L2R3 x).continuous.tendsto T₀).comp hT
private def unitKernelA1 (V : R3 → ℝ) (lam : ℝ) (x y : R3) : ℂ :=
  ((greenKernel lam (x - y) * potSqrt V y : ℝ) : ℂ)
private def unitKernelC1 (V : R3 → ℝ) (lam : ℝ) (x y : R3) : ℂ :=
  ((potSignedSqrt V x * greenKernel lam (x - y) : ℝ) : ℂ)

private theorem memLp_unitKernelA1 {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {lam : ℝ} (hlam : 0 < lam) :
    MemLp (Function.uncurry (unitKernelA1 V lam)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hg2 : Integrable (fun z : R3 ↦ greenKernel lam z ^ 2) MeasureTheory.volume :=
    ((memLp_greenKernel_two hlam).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (ae_of_all _ fun _ ↦ by
        simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real, Real.norm_eq_abs,
          sq_abs])
  have hm1 : Measurable (fun p : R3 × R3 ↦ greenKernel lam (p.1 - p.2)) := by
    simp only [greenKernel_apply]; fun_prop
  have hm2 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt V p.2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSqrt hV.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hm : AEStronglyMeasurable (Function.uncurry (unitKernelA1 V lam))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hm1.aestronglyMeasurable.mul hm2)
  rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
  refine ⟨(Real.continuous_rpow_const ENNReal.toReal_nonneg).comp_aestronglyMeasurable hm.norm, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun p : R3 × R3 ↦ ‖‖Function.uncurry (unitKernelA1 V lam) p‖ ^ (2 : ℝ≥0∞).toReal‖ₑ) =
      fun p : R3 × R3 ↦ ENNReal.ofReal (greenKernel lam (p.1 - p.2) ^ 2 * |V p.2|) := by
    ext p; dsimp only [Function.uncurry, unitKernelA1]
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
      Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, sq_abs, sq_abs, potSqrt_sq]
  have hm_abs : AEMeasurable (fun p : R3 × R3 ↦ |V p.2|)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hV.aestronglyMeasurable.norm.aemeasurable.comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd
  rw [heq, MeasureTheory.lintegral_prod_symm
    (fun p : R3 × R3 ↦ ENNReal.ofReal (greenKernel lam (p.1 - p.2) ^ 2 * |V p.2|))
    (ENNReal.measurable_ofReal.comp_aemeasurable ((hm1.pow_const 2).aemeasurable.mul hm_abs))]
  have hconst (y : R3) :
      (∫⁻ x : R3, ENNReal.ofReal (greenKernel lam (x - y) ^ 2 * |V y|)) =
        ENNReal.ofReal ((∫ z : R3, greenKernel lam z ^ 2) * |V y|) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hg2.comp_sub_right y).mul_const |V y|)
      (ae_of_all _ fun _ ↦ by positivity), integral_mul_const,
      MeasureTheory.integral_sub_right_eq_self (fun z : R3 ↦ greenKernel lam z ^ 2) y]
  simp_rw [hconst]
  rw [← ofReal_integral_eq_lintegral_ofReal (hV_int.abs.const_mul _)
    (ae_of_all _ fun _ ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (abs_nonneg _))]
  exact ENNReal.ofReal_lt_top

private theorem memLp_unitKernelC1 {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {lam : ℝ} (hlam : 0 < lam) :
    MemLp (Function.uncurry (unitKernelC1 V lam)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hm1 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSignedSqrt V p.1)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSignedSqrt hV.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hm2 : Measurable (fun p : R3 × R3 ↦ greenKernel lam (p.1 - p.2)) := by
    simp only [greenKernel_apply]; fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry (unitKernelC1 V lam))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hm1.mul hm2.aestronglyMeasurable)
  refine ((memLp_unitKernelA1 hV hV_int hlam).comp_measurePreserving
    (MeasureTheory.Measure.measurePreserving_swap
      (μ := (MeasureTheory.volume : MeasureTheory.Measure R3))
      (ν := (MeasureTheory.volume : MeasureTheory.Measure R3)))).mono hm (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.uncurry, Function.comp_apply, Prod.swap, unitKernelC1, unitKernelA1]
  have hgn : greenKernel lam (p.1 - p.2) = greenKernel lam (p.2 - p.1) := by
    simpa only [neg_sub] using (greenKernel_neg lam (p.1 - p.2)).symm
  exact (by dsimp only [unitKernelC1, unitKernelA1]
            rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_mul, abs_mul, abs_potSignedSqrt, abs_of_nonneg (potSqrt_nonneg V p.1), hgn,
              mul_comm] :
      ‖unitKernelC1 V lam p.1 p.2‖ = ‖unitKernelA1 V lam p.2 p.1‖).le

private def unitOpA1 (V : R3 → ℝ) (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) (lam : ℝ) (hlam : 0 < lam) : L2R3 →L[ℂ] L2R3 :=
  MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel (memLp_unitKernelA1 hV hV_int hlam)
private def unitOpC1 (V : R3 → ℝ) (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) (lam : ℝ) (hlam : 0 < lam) : L2R3 →L[ℂ] L2R3 :=
  MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel (memLp_unitKernelC1 hV hV_int hlam)

private theorem norm_unitOpC1_le {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {lam : ℝ} (hlam : 0 < lam) :
    ‖unitOpC1 V hV hV_int lam hlam‖ ≤
      Real.sqrt ((∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt lam)) := by
  refine (MeasureTheory.Lp.norm_hilbertSchmidtIntegralOfKernel_le _).trans (Real.sqrt_le_sqrt ?_)
  have hint_p : Integrable (fun p : R3 × R3 ↦ ‖unitKernelC1 V lam p.1 p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    ((memLp_unitKernelC1 hV hV_int hlam).integrable_norm_rpow two_ne_zero
      ENNReal.ofNat_ne_top).congr
        (ae_of_all _ fun _ ↦ by simp [ENNReal.toReal_ofNat, Real.rpow_ofNat, Function.uncurry])
  rw [MeasureTheory.integral_prod _ hint_p]
  have hinner (x : R3) : (∫ y : R3, ‖unitKernelC1 V lam x y‖ ^ 2) =
      |V x| * (1 / (8 * Real.pi * Real.sqrt lam)) := by
    have heq_y : (fun y : R3 ↦ ‖unitKernelC1 V lam x y‖ ^ 2) =
        fun y : R3 ↦ |V x| * greenKernel lam (x - y) ^ 2 := by
      ext y; dsimp only [unitKernelC1]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_pow, abs_potSignedSqrt, potSqrt_sq,
        sq_abs]
    have hg_val : (∫ z : R3, greenKernel lam z ^ 2) = 1 / (8 * Real.pi * Real.sqrt lam) := by
      have hto : (Lp.memLp (greenKernelL2 lam hlam)).toLp _ = greenKernelL2 lam hlam :=
        Lp.ext (Lp.memLp _).coeFn_toLp
      rw [← norm_greenKernelL2_sq hlam, ← hto, MeasureTheory.MemLp.norm_toLp_sq]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_greenKernelL2 lam hlam] with z hz
      rw [hz, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [heq_y, integral_const_mul, MeasureTheory.integral_sub_left_eq_self
      (fun z : R3 ↦ greenKernel lam z ^ 2) MeasureTheory.volume x, hg_val]
  simp_rw [hinner]; rw [integral_mul_const]; exact le_of_eq (by ring)

private theorem schrodingerForm_zero_resolvent_step {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {u : H1R3}
    (hu : ∀ z : H1R3, schrodingerForm V hV.memRollnikPlusLInfty z u = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    let φ' := potSignedSqrtCLM V hV.memRollnikPlusLInfty u
    h1ToL2 u + unitOpA1 V hV hV_int lam hlam φ' =
      (lam : ℂ) • (-freeNegLaplacian.resolvent (-(lam : ℂ))) (h1ToL2 u) ∧
    φ' + birmanSchwingerOp V hV lam hlam.le φ' =
      (lam : ℂ) • unitOpC1 V hV hV_int lam hlam (h1ToL2 u) := by
  intro φ'
  set hVP := hV.memRollnikPlusLInfty
  set q_lam := MagneticSchrodinger.shiftedForm h1ToL2 freeDirichletForm lam
  have hq_herm := MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) freeDirichletForm_herm lam
  have hq_coer := MagneticSchrodinger.isSesqCoercive_shiftedForm freeDirichletForm_re_nonneg
    freeDirichletForm_shift_coercive hlam
  set z_lam : H1R3 := hq_coer.solutionOfFunctional
    (ContinuousLinearMap.toSesqForm (potSqrtCLM V hVP) φ')
  have hz_var (w : H1R3) : q_lam w z_lam = ⟪potSqrtCLM V hVP w, φ'⟫_ℂ := by
    have h1 : q_lam z_lam w = ⟪φ', potSqrtCLM V hVP w⟫_ℂ := by
      simpa only [z_lam, ContinuousLinearMap.toSesqForm_apply_coe,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
        hq_coer.apply_solutionOfFunctional_eq
          (ContinuousLinearMap.toSesqForm (potSqrtCLM V hVP) φ') w
    rw [← hq_herm, h1, inner_conj_symm]
  have huz_eq : u + z_lam =
      MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer ((lam : ℂ) • h1ToL2 u) := by
    refine hq_coer.eq_solutionOfFunctional fun w ↦ ?_
    have h1 : q_lam w (u + z_lam) = ⟪h1ToL2 w, (lam : ℂ) • h1ToL2 u⟫_ℂ := by
      rw [map_add, MagneticSchrodinger.shiftedForm_apply, hz_var, ← potentialForm_apply,
        inner_smul_right]
      have huw := hu w; rw [schrodingerForm_apply] at huw; linear_combination huw
    change q_lam (u + z_lam) w = ⟪(lam : ℂ) • h1ToL2 u, h1ToL2 w⟫_ℂ
    rw [← hq_herm, h1, inner_conj_symm]
  have hformInv_l2 (f : L2R3) :
      h1ToL2 (MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer f) =
        (-freeNegLaplacian.resolvent (-(lam : ℂ))) f := by
    rw [freeNegLaplacian_eq_formOperator,
      MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
        h1ToL2_injective denseRange_h1ToL2 freeDirichletForm_herm hq_coer, neg_neg,
      MagneticSchrodinger.formInv_apply]
  have hz_l2 : h1ToL2 z_lam = unitOpA1 V hV hV_int lam hlam φ' := by
    apply ext_inner_left ℂ; intro g
    set wg := MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer g
    set K := (memLp_unitKernelA1 hV hV_int hlam).toLp (Function.uncurry (unitKernelA1 V lam))
    have hadj_eq : potSqrtCLM V hVP wg =
        MeasureTheory.Lp.hilbertSchmidtIntegralCLM (MeasureTheory.Lp.adjointKernel K) g := by
      apply Lp.ext
      have hmp := MeasureTheory.Measure.measurePreserving_swap
        (μ := (MeasureTheory.volume : MeasureTheory.Measure R3))
        (ν := (MeasureTheory.volume : MeasureTheory.Measure R3))
      have hswap : (fun q : R3 × R3 ↦ star (K q.swap)) =ᵐ[MeasureTheory.volume.prod
          MeasureTheory.volume] fun q ↦ star (unitKernelA1 V lam q.2 q.1) := by
        filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp
          (memLp_unitKernelA1 hV hV_int hlam).coeFn_toLp] with q hq
        exact congrArg star hq
      filter_upwards [coeFn_potSqrtCLM hVP wg, coeFn_neg_resolvent_freeNegLaplacian hlam g,
        MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralCLM (MeasureTheory.Lp.adjointKernel K) g,
        Measure.ae_ae_of_ae_prod ((MeasureTheory.Lp.coeFn_adjointKernel K).trans hswap)]
        with y hvy hRy hTy hky
      rw [hvy, hformInv_l2 g, hRy, hTy, ← integral_const_mul]
      refine integral_congr_ae (hky.mono fun x hkx ↦ ?_)
      have hgn : greenKernel lam (x - y) = greenKernel lam (y - x) := by
        simpa only [neg_sub] using (greenKernel_neg lam (x - y)).symm
      dsimp only; rw [hkx]; dsimp only [unitKernelA1]
      rw [RCLike.star_def, Complex.conj_ofReal, hgn]; push_cast; ring
    calc ⟪g, h1ToL2 z_lam⟫_ℂ
        = conj ⟪h1ToL2 z_lam, g⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj (q_lam z_lam wg) := by rw [MagneticSchrodinger.apply_formInvV hq_herm hq_coer g]
      _ = q_lam wg z_lam := hq_herm z_lam wg
      _ = ⟪potSqrtCLM V hVP wg, φ'⟫_ℂ := hz_var wg
      _ = ⟪g, unitOpA1 V hV hV_int lam hlam φ'⟫_ℂ := by
          rw [hadj_eq, unitOpA1, MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def,
            ← MeasureTheory.Lp.adjoint_hilbertSchmidtIntegralCLM,
            ContinuousLinearMap.adjoint_inner_left]
  refine ⟨?_, ?_⟩
  · have happ := congrArg h1ToL2 huz_eq
    rwa [map_add, hz_l2, hformInv_l2, map_smul] at happ
  · have happ := congrArg (potSignedSqrtCLM V hVP) huz_eq; rw [map_add] at happ
    have hz_bs : potSignedSqrtCLM V hVP z_lam = birmanSchwingerOp V hV lam hlam.le φ' := by
      apply Lp.ext
      filter_upwards [coeFn_potSignedSqrtCLM hVP z_lam,
        MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
          (memLp_unitKernelA1 hV hV_int hlam) φ',
        MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
          (memLp_uncurry_birmanSchwingerKernel hV hlam.le) φ'] with x hux hAx hBx
      rw [hux, hz_l2, unitOpA1, hAx, birmanSchwingerOp, hBx, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [unitKernelA1]; rw [birmanSchwingerKernel_apply, ← greenKernel_apply]
      push_cast; ring
    have hrhs_c1 : potSignedSqrtCLM V hVP
        (MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer ((lam : ℂ) • h1ToL2 u)) =
        (lam : ℂ) • unitOpC1 V hV hV_int lam hlam (h1ToL2 u) := by
      rw [map_smul, map_smul]; congr 1; apply Lp.ext
      filter_upwards [coeFn_potSignedSqrtCLM hVP
          (MagneticSchrodinger.formInvV h1ToL2 q_lam hq_herm hq_coer (h1ToL2 u)),
        coeFn_neg_resolvent_freeNegLaplacian hlam (h1ToL2 u),
        MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
          (memLp_unitKernelC1 hV hV_int hlam) (h1ToL2 u)] with x hux hRx hCx
      rw [hux, hformInv_l2, hRx, unitOpC1, hCx, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [unitKernelC1]; push_cast; ring)
    change φ' + potSignedSqrtCLM V hVP z_lam = _ at happ
    rwa [hz_bs, hrhs_c1] at happ

private theorem resonancePsi_eq_limit_on_ball {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {φ φ' g : L2R3} {c : ℂ} (hc : φ' = c • φ)
    (hA1_tend : Tendsto (fun n : ℕ ↦ unitOpA1 V hV hV_int ((n : ℝ) + 1)⁻¹ (by positivity) φ')
      atTop (𝓝 g)) (m : ℕ) :
    ∀ᵐ x : R3 ∂MeasureTheory.volume,
      x ∈ Metric.ball (0 : R3) ((m : ℝ) + 1) → c * resonancePsi V φ x = g x := by
  classical
  have hlam_pos (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have hinv_nhds : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  set R : ℝ := (m : ℝ) + 1
  let kAR (n : ℕ) (x y : R3) : ℂ :=
    if x ∈ Metric.ball (0 : R3) R then unitKernelA1 V ((n : ℝ) + 1)⁻¹ x y else 0
  let GR (x y : R3) : ℝ := ‖ballZeroGreenKernel V R x y‖
  have hkR_mem := memLp_uncurry_ballZeroGreenKernel hV_int (by positivity : 0 < R)
  have hGR_mem : MemLp (Function.uncurry GR) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := hkR_mem.norm
  have hkAR_le (n : ℕ) (x y : R3) : ‖kAR n x y‖ ≤ GR x y := by
    dsimp only [kAR, GR, ballZeroGreenKernel, unitKernelA1]
    by_cases hx : x ∈ Metric.ball (0 : R3) R
    · simp only [hx, ↓reduceIte]
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_of_nonneg (greenKernel_nonneg _ _),
        abs_of_nonneg (by positivity : 0 ≤ (4 * Real.pi * ‖x - y‖)⁻¹),
        abs_of_nonneg (potSqrt_nonneg V y)]
      refine mul_le_mul_of_nonneg_right ?_ (potSqrt_nonneg V y)
      rw [greenKernel_apply]
      have hnn := mul_nonneg (Real.sqrt_nonneg ((n : ℝ) + 1)⁻¹) (norm_nonneg (x - y))
      have hexp : Real.exp (-Real.sqrt ((n : ℝ) + 1)⁻¹ * ‖x - y‖) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_right hexp (by positivity : 0 ≤ (4 * Real.pi * ‖x - y‖)⁻¹)
    · simp [hx]
  have hkAR_mem (n : ℕ) : MemLp (Function.uncurry (kAR n)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    hGR_mem.mono' (((memLp_unitKernelA1 hV hV_int (hlam_pos n)).aestronglyMeasurable.indicator
      ((measurableSet_ball (x := (0 : R3)) (ε := R)).preimage measurable_fst)).congr
      (ae_of_all _ fun p ↦ by
        by_cases hx : p.1 ∈ Metric.ball (0 : R3) R
        · simp only [Function.uncurry, kAR, hx, ↓reduceIte, Set.mem_preimage, Set.indicator_of_mem]
        · simp only [Function.uncurry, kAR, hx, ↓reduceIte, Set.mem_preimage, not_false_eq_true,
            Set.indicator_of_notMem]))
      (ae_of_all _ fun p ↦ hkAR_le n p.1 p.2)
  have hkAR_lim : ∀ᵐ p : R3 × R3 ∂(MeasureTheory.volume.prod MeasureTheory.volume),
      Tendsto (fun n : ℕ ↦ kAR n p.1 p.2) atTop (𝓝 (ballZeroGreenKernel V R p.1 p.2)) := by
    refine ae_ne_prod_r3.mono fun p _ ↦ ?_
    dsimp only [kAR, ballZeroGreenKernel, unitKernelA1]
    by_cases hx : p.1 ∈ Metric.ball (0 : R3) R
    · simp only [hx, ↓reduceIte]
      have hs := (Real.continuous_sqrt.tendsto 0).comp hinv_nhds; rw [Real.sqrt_zero] at hs
      have hmul : Tendsto (fun n : ℕ ↦ -Real.sqrt ((n : ℝ) + 1)⁻¹ * ‖p.1 - p.2‖)
          atTop (𝓝 0) := by simpa using hs.neg.mul_const ‖p.1 - p.2‖
      have hexp := (Real.continuous_exp.tendsto 0).comp hmul; rw [Real.exp_zero] at hexp
      have hdiv := (hexp.div_const (4 * Real.pi * ‖p.1 - p.2‖)).mul_const (potSqrt V p.2)
      rw [one_div] at hdiv
      exact ((Complex.continuous_ofReal.tendsto _).comp hdiv).congr fun _ ↦ by
        simp [greenKernel_apply]
    · simp [hx]
  have hAR_tend := tendsto_clm_apply_const
    (MeasureTheory.Lp.tendsto_hilbertSchmidtIntegralOfKernel_of_dominated hkAR_mem hkR_mem
      hGR_mem (Filter.Eventually.of_forall fun n ↦ ae_of_all _ fun p ↦ hkAR_le n p.1 p.2)
      hkAR_lim) φ'
  let indMem (f : L2R3) : MemLp ((Metric.ball (0 : R3) R).indicator (f : R3 → ℂ)) 2
      MeasureTheory.volume :=
    MemLp.indicator (measurableSet_ball (x := (0 : R3)) (ε := R)).nullMeasurableSet (Lp.memLp f)
  let A1 (n : ℕ) : L2R3 := unitOpA1 V hV hV_int ((n : ℝ) + 1)⁻¹ (hlam_pos n) φ'
  have hind_eq (n : ℕ) : (indMem (A1 n)).toLp _ =
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel (hkAR_mem n) φ' := by
    apply Lp.ext
    filter_upwards [(indMem (A1 n)).coeFn_toLp,
      MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel
        (memLp_unitKernelA1 hV hV_int (hlam_pos n)) φ',
      MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel (hkAR_mem n) φ']
      with x hind hA1x hARx
    rw [hind, hARx]
    by_cases hx : x ∈ Metric.ball (0 : R3) R
    · rw [Set.indicator_of_mem hx]; dsimp only [A1, unitOpA1]; rw [hA1x]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [kAR]; simp [hx])
    · rw [Set.indicator_of_notMem hx]
      exact (integral_eq_zero_of_ae (ae_of_all _ fun y ↦ by dsimp [kAR]; simp [hx])).symm
  have hind_tend : Tendsto (fun n : ℕ ↦ (indMem (A1 n)).toLp _) atTop (𝓝 ((indMem g).toLp _)) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.mp hA1_tend) (fun _ ↦ bot_le) fun n ↦ ?_
    rw [Lp.edist_toLp_toLp]
    have hsub : (Metric.ball (0 : R3) R).indicator (A1 n : R3 → ℂ) -
        (Metric.ball (0 : R3) R).indicator (g : R3 → ℂ) =
        (Metric.ball (0 : R3) R).indicator ((A1 n : R3 → ℂ) - (g : R3 → ℂ)) := by
      ext x; by_cases hx : x ∈ Metric.ball (0 : R3) R <;> simp [hx]
    rw [hsub]
    refine (eLpNorm_indicator_le _
      (measurableSet_ball (x := (0 : R3)) (ε := R)).nullMeasurableSet).trans ?_
    have ht1 : (Lp.memLp (A1 n)).toLp (A1 n) = A1 n := Lp.ext (Lp.memLp _).coeFn_toLp
    have ht2 : (Lp.memLp g).toLp g = g := Lp.ext (Lp.memLp _).coeFn_toLp
    have hed : edist (A1 n) g =
        eLpNorm ((A1 n : R3 → ℂ) - (g : R3 → ℂ)) 2 MeasureTheory.volume := by
      conv_lhs => rw [← ht1, ← ht2]
      exact Lp.edist_toLp_toLp _ _ _ _
    exact hed.symm.le
  have hψR_eq : MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hkR_mem φ' = (indMem g).toLp _ :=
    tendsto_nhds_unique hAR_tend (hind_tend.congr fun n ↦ hind_eq n)
  have hsm : MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hkR_mem φ' =
      c • MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hkR_mem φ := by rw [hc, map_smul]
  filter_upwards [(indMem g).coeFn_toLp,
    Lp.coeFn_smul c (MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hkR_mem φ),
    MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel hkR_mem φ] with x hind hsmx hRx hx
  have hval : (c • MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hkR_mem φ : L2R3) x =
      ((indMem g).toLp _) x := by rw [← hsm, hψR_eq]
  rw [hsmx, Pi.smul_apply, hRx, smul_eq_mul, hind, Set.indicator_of_mem hx] at hval
  rw [← hval]; congr 1; rw [resonancePsi]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only [ballZeroGreenKernel]; simp only [hx, ↓reduceIte]; push_cast; ring)

/-- **Absence of Zero-Energy `H¹` Eigenvalues under Simple Resonance** (`main.tex`, line 302):
if `V ∈ ℛ ∩ L¹(ℝ³)` satisfies `HasSimpleZeroEnergyResonance V hV φ`, then `u = 0` is the unique
`u ∈ H¹(ℝ³)` satisfying `∀ z ∈ H¹(ℝ³), (q₀ + q_V)(z, u) = 0`. -/
theorem eq_zero_of_schrodingerForm_zero_of_resonance {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {φ : L2R3}
    (hres : HasSimpleZeroEnergyResonance V hV φ) {u : H1R3}
    (hu : ∀ z : H1R3, schrodingerForm V hV.memRollnikPlusLInfty z u = 0) :
    u = 0 := by
  set φ' : L2R3 := potSignedSqrtCLM V hV.memRollnikPlusLInfty u
  have hlam_pos (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      (Filter.Eventually.of_forall hlam_pos)
  have hinv_nhds := tendsto_nhds_of_tendsto_nhdsWithin hinv_tend
  have hbs_tend : Tendsto (fun n : ℕ ↦
      φ' + birmanSchwingerOp V hV ((n : ℝ) + 1)⁻¹ (hlam_pos n).le φ') atTop
      (𝓝 (φ' + birmanSchwingerOp V hV 0 le_rfl φ')) := by
    have hcomp := tendsto_clm_apply_const ((tendsto_birmanSchwingerOp_zero hV).comp hinv_tend) φ'
    refine tendsto_const_nhds.add (hcomp.congr fun n ↦ ?_)
    have hm : max ((n : ℝ) + 1)⁻¹ 0 = ((n : ℝ) + 1)⁻¹ := max_eq_left (hlam_pos n).le
    dsimp only [Function.comp_apply]
    exact congrFun (congrArg DFunLike.coe
      ((birmanSchwingerOp V hV _ _).ext fun g ↦ by simp [hm])) φ'
  have hc1_tend : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
      unitOpC1 V hV hV_int ((n : ℝ) + 1)⁻¹ (hlam_pos n) (h1ToL2 u)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set CV : ℝ := (∫ x : R3, |V x|) / (8 * Real.pi)
    have hcalc {t : ℝ} (ht : 0 < t) :
        t ^ 2 * ((∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt t)) = CV * (t * Real.sqrt t) := by
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      dsimp only [CV]
      calc t ^ 2 * ((∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt t))
          = (t * Real.sqrt t ^ 2) * ((∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt t)) := by
              rw [hsq, sq]
        _ = ((∫ x : R3, |V x|) / (8 * Real.pi)) * (t * Real.sqrt t) := by
              field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr ht).ne']
    have hmaj : Tendsto (fun n : ℕ ↦
        Real.sqrt (CV * (((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1)⁻¹)) * ‖h1ToL2 u‖)
        atTop (𝓝 0) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp hinv_nhds; rw [Real.sqrt_zero] at hs
      have h1 : Tendsto (fun n : ℕ ↦ CV * (((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 0) := by simpa using (hinv_nhds.mul hs).const_mul CV
      simpa [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp h1).mul_const ‖h1ToL2 u‖
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
    set ln : ℝ := ((n : ℝ) + 1)⁻¹; have hln : 0 < ln := hlam_pos n
    rw [sub_zero, norm_smul, Complex.norm_real, Real.norm_of_nonneg hln.le]
    calc ln * ‖unitOpC1 V hV hV_int ln hln (h1ToL2 u)‖
        ≤ ln * (‖unitOpC1 V hV hV_int ln hln‖ * ‖h1ToL2 u‖) :=
          mul_le_mul_of_nonneg_left ((unitOpC1 V hV hV_int ln hln).le_opNorm _) hln.le
      _ ≤ ln * (Real.sqrt ((∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt ln)) * ‖h1ToL2 u‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_unitOpC1_le hV hV_int hln) (norm_nonneg _)) hln.le
      _ = Real.sqrt (CV * (ln * Real.sqrt ln)) * ‖h1ToL2 u‖ := by
          rw [← mul_assoc]; congr 1
          calc ln * Real.sqrt ((∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt ln))
              = Real.sqrt (ln ^ 2) *
                  Real.sqrt ((∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt ln)) := by
                rw [Real.sqrt_sq hln.le]
            _ = Real.sqrt (ln ^ 2 * ((∫ x : R3, |V x|) / (8 * Real.pi * Real.sqrt ln))) :=
                (Real.sqrt_mul (sq_nonneg ln) _).symm
            _ = Real.sqrt (CV * (ln * Real.sqrt ln)) := by rw [hcalc hln]
  have hφ'_eig : birmanSchwingerOp V hV 0 le_rfl φ' = -φ' :=
    eq_neg_of_add_eq_zero_right (tendsto_nhds_unique hbs_tend (hc1_tend.congr fun n ↦
      ((schrodingerForm_zero_resolvent_step hV hV_int hu (hlam_pos n)).2).symm))
  obtain ⟨c, hc⟩ := hres.2.2.1 φ' hφ'_eig
  have hA1_tend : Tendsto (fun n : ℕ ↦ unitOpA1 V hV hV_int ((n : ℝ) + 1)⁻¹ (hlam_pos n) φ')
      atTop (𝓝 (-h1ToL2 u)) := by
    have hsub := (tendsto_smul_neg_resolvent_freeNegLaplacian_zero (h1ToL2 u)).sub
      (tendsto_const_nhds (x := h1ToL2 u))
    rw [zero_sub] at hsub
    exact hsub.congr fun n ↦ by
      rw [← (schrodingerForm_zero_resolvent_step hV hV_int hu (hlam_pos n)).1]; abel
  have hc_zero : c = 0 := by
    by_contra hc_ne
    have hall : ∀ᵐ x : R3 ∂MeasureTheory.volume,
        c * resonancePsi V φ x = (-h1ToL2 u : L2R3) x := by
      filter_upwards [ae_all_iff.mpr (resonancePsi_eq_limit_on_ball hV hV_int hc hA1_tend)]
        with x hx
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
      exact hx m (by rw [Metric.mem_ball, dist_zero_right]; linarith)
    have hc_mem : MemLp (fun x : R3 ↦ c * resonancePsi V φ x) 2 MeasureTheory.volume :=
      (Lp.memLp (-h1ToL2 u)).ae_eq (hall.mono fun _ hx ↦ hx.symm)
    exact hres.2.2.2 ((hc_mem.const_mul c⁻¹).ae_eq
      (ae_of_all _ fun _ ↦ inv_mul_cancel_left₀ hc_ne _))
  have hφ'0 : φ' = 0 := by rw [hc, hc_zero, zero_smul]
  have hu_l2 : -h1ToL2 u = 0 :=
    tendsto_nhds_unique hA1_tend (tendsto_const_nhds.congr fun _ ↦ by rw [hφ'0, map_zero])
  exact h1ToL2_injective (by simpa using neg_eq_zero.mp hu_l2)
/-- Operator-level corollary of `eq_zero_of_schrodingerForm_zero_of_resonance`: under a simple
zero-energy resonance, `ker(H_V) = {0}` (`0` is not an `L²(ℝ³)` eigenvalue of `-\Delta + V`). -/
theorem eq_zero_of_schrodingerFormOp_zero_of_resonance {V : R3 → ℝ} (hV : MemRealRollnik V)
    (hV_int : Integrable V MeasureTheory.volume) {φ : L2R3}
    (hres : HasSimpleZeroEnergyResonance V hV φ)
    (u : (schrodingerFormOp V hV.memRollnikPlusLInfty).domain)
    (hu : schrodingerFormOp V hV.memRollnikPlusLInfty u = 0) :
    (u : L2R3) = 0 := by
  obtain ⟨x, hx, hfx⟩ := MagneticSchrodinger.exists_preimage_formOperator
    h1ToL2_injective denseRange_h1ToL2 u
  have hx0 : x = 0 := eq_zero_of_schrodingerForm_zero_of_resonance hV hV_int hres fun z ↦ by
    rw [hfx z]; change ⟪h1ToL2 z, schrodingerFormOp V hV.memRollnikPlusLInfty u⟫_ℂ = 0
    rw [hu, inner_zero_right]
  rw [← hx, hx0, map_zero]
end Papers.arxiv_2209_07207
