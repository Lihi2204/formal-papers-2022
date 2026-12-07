module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Yen-Chi Lee, Min-Hsiu Hsieh, "On the Capacity of Zero-Drift First Arrival Position Channels in
   Diffusive Molecular Communication", arXiv:2201.11383 (v3), https://arxiv.org/abs/2201.11383,
   DOI: https://doi.org/10.1109/ICC51166.2024.10622901. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.Distributions.MultivariateT.PDF

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Cauchy.Measurability
import TauCeti.Probability.Distributions.MultivariateT.Measurability

/-!
# First Arrival Position (FAP) Channels and Zero-Drift Cauchy Limits

Formalization of the 2D and 3D diffusive molecular communication first arrival position (FAP)
channel transition densities with drift, their zero-drift limits reducing to univariate and
isotropic bivariate Cauchy laws, and the additive zero-drift Cauchy Markov kernels from Yen-Chi
Lee and Min-Hsiu Hsieh, *On the Capacity of Zero-Drift First Arrival Position Channels in
Diffusive Molecular Communication* (`arXiv:2201.11383v3`, <https://arxiv.org/abs/2201.11383>).

## Main declarations

* `Papers.arxiv_2201_11383.fapDensity2D`, `Papers.arxiv_2201_11383.fapDensity2D_def`,
  `Papers.arxiv_2201_11383.fapDensity2D_apply`,
  `Papers.arxiv_2201_11383.fapDensity2D_tendsto_zero_drift`: 2D FAP transition density with
  drift velocity and convergence to the univariate Cauchy density as drift tends to zero.
* `Papers.arxiv_2201_11383.fapDensity3D`, `Papers.arxiv_2201_11383.fapDensity3D_def`,
  `Papers.arxiv_2201_11383.fapDensity3D_apply`,
  `Papers.arxiv_2201_11383.fapDensity3D_zero_drift`,
  `Papers.arxiv_2201_11383.fapDensity3D_tendsto_zero_drift`,
  `Papers.arxiv_2201_11383.fapDensity3D_zero_drift_eq_bivariateCauchy`,
  `Papers.arxiv_2201_11383.fapDensity3D_tendsto_zero_drift_bivariateCauchy`: 3D FAP
  transition density with drift velocity, zero-drift limit, and identification with the
  isotropic bivariate Cauchy (`t` with `1` degree of freedom) density.
* `Papers.arxiv_2201_11383.additiveCauchyKernel1D`,
  `Papers.arxiv_2201_11383.additiveCauchyKernel1D_apply`,
  `Papers.arxiv_2201_11383.isMarkovKernel_additiveCauchyKernel1D`,
  `Papers.arxiv_2201_11383.additiveCauchyKernel1D_comp_eq_conv`,
  `Papers.arxiv_2201_11383.isProbabilityMeasure_additiveCauchyKernel1D_comp`,
  `Papers.arxiv_2201_11383.hasLaw_add_eq_comp_additiveCauchyKernel1D`: Markov kernel and
  convolution representation for the zero-drift 2D FAP (1D receiver) channel.
* `Papers.arxiv_2201_11383.additiveCauchyKernel2D`,
  `Papers.arxiv_2201_11383.additiveCauchyKernel2D_apply`,
  `Papers.arxiv_2201_11383.isMarkovKernel_additiveCauchyKernel2D`,
  `Papers.arxiv_2201_11383.additiveCauchyKernel2D_comp_eq_conv`,
  `Papers.arxiv_2201_11383.isProbabilityMeasure_additiveCauchyKernel2D_comp`,
  `Papers.arxiv_2201_11383.hasLaw_add_eq_comp_additiveCauchyKernel2D`: Markov kernel and
  convolution representation for the zero-drift 3D FAP (2D receiver plane) channel.

## Source correspondence

`arXiv:2201.11383v3`:

* Section II (`recap-A.tex`, additive noise channel `Y = X + N`): `additiveCauchyKernel1D`,
  `additiveCauchyKernel2D`, and their convolution/law theorems.
* Section IV-A (`section-MR-A.tex`, , , ,
  and zero-drift 3D limit; Appendix A, ): `fapDensity2D`,
  `fapDensity2D_tendsto_zero_drift`, `fapDensity3D`, `fapDensity3D_zero_drift`,
  `fapDensity3D_tendsto_zero_drift`, `fapDensity3D_zero_drift_eq_bivariateCauchy`,
  `fapDensity3D_tendsto_zero_drift_bivariateCauchy`.
* Sections IV-B and IV-C (`section-MR-B.tex`, Eq. `(11)` ; `section-MR-C.tex`,
  Eq. `(16)` ): `additiveCauchyKernel1D`, `additiveCauchyKernel2D`,
  `additiveCauchyKernel1D_comp_eq_conv`, `additiveCauchyKernel2D_comp_eq_conv`,
  `hasLaw_add_eq_comp_additiveCauchyKernel1D`, `hasLaw_add_eq_comp_additiveCauchyKernel2D`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_11383

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 2D and 3D First Arrival Position Channel Densities and Zero-Drift Limits -/

/-- First arrival position (FAP) channel transition density in 2D space with drift velocity
`(v₁, v₂)`, transmission distance `lam`, microscopic diffusion coefficient `σSq`, transmitter
coordinate `x₁`, and receiver coordinate `y₁`. -/
def fapDensity2D (v₁ v₂ lam σSq x₁ y₁ : ℝ) : ℝ :=
  (√(v₁ ^ 2 + v₂ ^ 2) * lam / (σSq * Real.pi)) *
    Real.exp (-v₂ * lam / σSq) *
    Real.exp (-v₁ * (x₁ - y₁) / σSq) *
    (Real.besselK 1 (√(v₁ ^ 2 + v₂ ^ 2) / σSq * √((x₁ - y₁) ^ 2 + lam ^ 2)) /
      √((x₁ - y₁) ^ 2 + lam ^ 2))

/-- Function-level definitional unfolding of `fapDensity2D`. -/
theorem fapDensity2D_def :
    fapDensity2D = fun v₁ v₂ lam σSq x₁ y₁ ↦
      (√(v₁ ^ 2 + v₂ ^ 2) * lam / (σSq * Real.pi)) *
        Real.exp (-v₂ * lam / σSq) *
        Real.exp (-v₁ * (x₁ - y₁) / σSq) *
        (Real.besselK 1 (√(v₁ ^ 2 + v₂ ^ 2) / σSq * √((x₁ - y₁) ^ 2 + lam ^ 2)) /
          √((x₁ - y₁) ^ 2 + lam ^ 2)) := by rfl

/-- Pointwise evaluation formula for `fapDensity2D`. -/
theorem fapDensity2D_apply (v₁ v₂ lam σSq x₁ y₁ : ℝ) :
    fapDensity2D v₁ v₂ lam σSq x₁ y₁ =
      (√(v₁ ^ 2 + v₂ ^ 2) * lam / (σSq * Real.pi)) *
        Real.exp (-v₂ * lam / σSq) *
        Real.exp (-v₁ * (x₁ - y₁) / σSq) *
        (Real.besselK 1 (√(v₁ ^ 2 + v₂ ^ 2) / σSq * √((x₁ - y₁) ^ 2 + lam ^ 2)) /
          √((x₁ - y₁) ^ 2 + lam ^ 2)) := by rfl

/-- As the 2D drift velocity `(v₁, v₂)` approaches `(0, 0)` through nonzero velocities, the 2D
FAP transition density converges to the univariate Cauchy density
`cauchyPDFReal x₁ (NNReal.mk lam _) y₁`. -/
theorem fapDensity2D_tendsto_zero_drift {lam σSq : ℝ} (hlam : 0 < lam) (hσSq : 0 < σSq)
    (x₁ y₁ : ℝ) :
    Tendsto (fun v : ℝ × ℝ ↦ fapDensity2D v.1 v.2 lam σSq x₁ y₁)
      (𝓝[{(0, 0)}ᶜ] (0, 0)) (𝓝 (cauchyPDFReal x₁ (NNReal.mk lam hlam.le) y₁)) := by
  let d : ℝ := √((x₁ - y₁) ^ 2 + lam ^ 2)
  have hd_sq_pos : 0 < (x₁ - y₁) ^ 2 + lam ^ 2 := by positivity
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hd_sq_pos
  have hd_sq : d ^ 2 = (x₁ - y₁) ^ 2 + lam ^ 2 := Real.sq_sqrt hd_sq_pos.le
  let u : ℝ × ℝ → ℝ := fun v ↦ √(v.1 ^ 2 + v.2 ^ 2) / σSq * d
  have hu_pos : ∀ v ∈ ({(0, 0)}ᶜ : Set (ℝ × ℝ)), 0 < u v := by
    intro v hv
    have hv_ne : v ≠ (0, 0) := hv
    have hsum_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      by_contra hle
      push Not at hle
      have h1 : v.1 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg v.2]) (sq_nonneg v.1)
      have h2 : v.2 ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg v.1]) (sq_nonneg v.2)
      exact hv_ne (Prod.ext (sq_eq_zero_iff.mp h1) (sq_eq_zero_iff.mp h2))
    exact mul_pos (div_pos (Real.sqrt_pos.mpr hsum_pos) hσSq) hd_pos
  have hu_cont : Continuous u := by
    dsimp only [u]
    fun_prop
  have hu_zero : u (0, 0) = 0 := by
    simp [u]
  have hu_tendsto_nhds : Tendsto u (𝓝[{(0, 0)}ᶜ] (0, 0)) (𝓝 0) := by
    simpa only [hu_zero] using (hu_cont.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
  have hu_tendsto_gt : Tendsto u (𝓝[{(0, 0)}ᶜ] (0, 0)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto_nhds
      (eventually_of_mem self_mem_nhdsWithin hu_pos)
  have hbessel_lim : Tendsto (fun x : ℝ ↦ x * Real.besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have h := Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) zero_lt_one
    simp only [sub_self, Real.rpow_zero, Real.Gamma_one, mul_one, Real.rpow_one] at h
    exact h
  have h1 : Tendsto (fun v : ℝ × ℝ ↦ u v * Real.besselK 1 (u v))
      (𝓝[{(0, 0)}ᶜ] (0, 0)) (𝓝 1) := hbessel_lim.comp hu_tendsto_gt
  have h2 : Tendsto (fun v : ℝ × ℝ ↦ Real.exp (-v.2 * lam / σSq))
      (𝓝[{(0, 0)}ᶜ] (0, 0)) (𝓝 1) := by
    have hc : Continuous (fun v : ℝ × ℝ ↦ Real.exp (-v.2 * lam / σSq)) := by fun_prop
    simpa using (hc.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun v : ℝ × ℝ ↦ Real.exp (-v.1 * (x₁ - y₁) / σSq))
      (𝓝[{(0, 0)}ᶜ] (0, 0)) (𝓝 1) := by
    have hc : Continuous (fun v : ℝ × ℝ ↦ Real.exp (-v.1 * (x₁ - y₁) / σSq)) := by fun_prop
    simpa using (hc.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
  have hprod : Tendsto
      (fun v : ℝ × ℝ ↦ (lam / (Real.pi * d ^ 2)) *
        Real.exp (-v.2 * lam / σSq) *
        Real.exp (-v.1 * (x₁ - y₁) / σSq) *
        (u v * Real.besselK 1 (u v)))
      (𝓝[{(0, 0)}ᶜ] (0, 0)) (𝓝 ((lam / (Real.pi * d ^ 2)) * 1 * 1 * 1)) :=
    ((tendsto_const_nhds.mul h2).mul h3).mul h1
  have htarget : (lam / (Real.pi * d ^ 2)) * 1 * 1 * 1 =
      cauchyPDFReal x₁ (NNReal.mk lam hlam.le) y₁ := by
    rw [cauchyPDFReal_def, hd_sq]
    simp only [NNReal.coe_mk, mul_one]
    have hsq : (y₁ - x₁) ^ 2 + lam ^ 2 = (x₁ - y₁) ^ 2 + lam ^ 2 := by ring
    rw [hsq]
    field_simp [Real.pi_ne_zero, hd_sq_pos.ne']
  rw [htarget] at hprod
  refine hprod.congr fun v ↦ ?_
  rw [fapDensity2D_apply]
  dsimp only [u, d]
  have hd_ne : √((x₁ - y₁) ^ 2 + lam ^ 2) ≠ 0 := hd_pos.ne'
  have hσ_ne : σSq ≠ 0 := hσSq.ne'
  have hπ_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hd_ne, hσ_ne, hπ_ne]

/-- First arrival position (FAP) channel transition density in 3D space with drift velocity
`(v₁, v₂, v₃)`, transmission distance `lam`, microscopic diffusion coefficient `σSq`, transmitter
plane coordinates `(x₁, x₂)`, and receiver plane coordinates `(y₁, y₂)`. -/
def fapDensity3D (v₁ v₂ v₃ lam σSq x₁ x₂ y₁ y₂ : ℝ) : ℝ :=
  (lam / (2 * Real.pi)) *
    Real.exp (-v₃ * lam / σSq) *
    Real.exp ((v₁ / σSq) * (y₁ - x₁) + (v₂ / σSq) * (y₂ - x₂)) *
    Real.exp (-√(v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) / σSq * √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2)) *
    ((1 + √(v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) / σSq * √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2)) /
      √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) ^ 3)

/-- Function-level definitional unfolding of `fapDensity3D`. -/
theorem fapDensity3D_def :
    fapDensity3D = fun v₁ v₂ v₃ lam σSq x₁ x₂ y₁ y₂ ↦
      (lam / (2 * Real.pi)) *
        Real.exp (-v₃ * lam / σSq) *
        Real.exp ((v₁ / σSq) * (y₁ - x₁) + (v₂ / σSq) * (y₂ - x₂)) *
        Real.exp (-√(v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) / σSq *
          √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2)) *
        ((1 + √(v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) / σSq * √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2)) /
          √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) ^ 3) := by rfl

/-- Pointwise evaluation formula for `fapDensity3D`. -/
theorem fapDensity3D_apply (v₁ v₂ v₃ lam σSq x₁ x₂ y₁ y₂ : ℝ) :
    fapDensity3D v₁ v₂ v₃ lam σSq x₁ x₂ y₁ y₂ =
      (lam / (2 * Real.pi)) *
        Real.exp (-v₃ * lam / σSq) *
        Real.exp ((v₁ / σSq) * (y₁ - x₁) + (v₂ / σSq) * (y₂ - x₂)) *
        Real.exp (-√(v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) / σSq *
          √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2)) *
        ((1 + √(v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) / σSq * √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2)) /
          √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) ^ 3) := by rfl

/-- Evaluation of the 3D FAP transition density at zero drift velocity `(0, 0, 0)` for `lam > 0`
and `σSq > 0`. -/
theorem fapDensity3D_zero_drift {lam σSq : ℝ} (hlam : 0 < lam) (hσSq : 0 < σSq)
    (x₁ x₂ y₁ y₂ : ℝ) :
    fapDensity3D 0 0 0 lam σSq x₁ x₂ y₁ y₂ =
      (2 * Real.pi)⁻¹ * (lam / ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [fapDensity3D_apply]
  have ha : 0 ≤ (y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2 := by positivity
  have hpow : √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) ^ 3 =
      ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha]
    norm_num
  have _ := hσSq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero,
    neg_zero, zero_mul, zero_div, Real.exp_zero, mul_one, hpow]
  ring

/-- As the 3D drift velocity `(v₁, v₂, v₃)` approaches `(0, 0, 0)`, the 3D FAP transition density
converges to the zero-drift bivariate Cauchy density. -/
theorem fapDensity3D_tendsto_zero_drift {lam σSq : ℝ} (hlam : 0 < lam) (hσSq : 0 < σSq)
    (x₁ x₂ y₁ y₂ : ℝ) :
    Tendsto (fun v : ℝ × ℝ × ℝ ↦ fapDensity3D v.1 v.2.1 v.2.2 lam σSq x₁ x₂ y₁ y₂)
      (𝓝 (0, 0, 0))
      (𝓝 ((2 * Real.pi)⁻¹ *
        (lam / ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) ^ ((3 : ℝ) / 2)))) := by
  have hd_pos : 0 < √((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hnorm_cont : Continuous (fun v : ℝ × ℝ × ℝ ↦ √(v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hcont : Continuous
      (fun v : ℝ × ℝ × ℝ ↦ fapDensity3D v.1 v.2.1 v.2.2 lam σSq x₁ x₂ y₁ y₂) := by
    simp only [fapDensity3D_def]
    refine (((continuous_const.mul (Real.continuous_exp.comp
      (((continuous_snd.comp continuous_snd).neg.mul continuous_const).div
        continuous_const fun _ ↦ hσSq.ne'))).mul
      (Real.continuous_exp.comp
        (((continuous_fst.div continuous_const fun _ ↦ hσSq.ne').mul continuous_const).add
          (((continuous_fst.comp continuous_snd).div continuous_const fun _ ↦ hσSq.ne').mul
            continuous_const)))).mul
      (Real.continuous_exp.comp
        ((hnorm_cont.neg.div continuous_const fun _ ↦ hσSq.ne').mul continuous_const))).mul
      ((continuous_const.add
        ((hnorm_cont.div continuous_const fun _ ↦ hσSq.ne').mul continuous_const)).div
        continuous_const fun _ ↦ pow_ne_zero 3 hd_pos.ne')
  simpa only [fapDensity3D_zero_drift hlam hσSq] using hcont.tendsto (0, 0, 0)

/-- At zero drift velocity (`lam > 0`, `σSq > 0`), the 3D FAP transition density equals the
bivariate Cauchy density (`multivariateTPDFReal` with location `(x₁, x₂)`, scale `lam ^ 2 • 1`,
and `1` degree of freedom). -/
theorem fapDensity3D_zero_drift_eq_bivariateCauchy {lam σSq : ℝ} (hlam : 0 < lam) (hσSq : 0 < σSq)
    (x₁ x₂ y₁ y₂ : ℝ) :
    fapDensity3D 0 0 0 lam σSq x₁ x₂ y₁ y₂ =
      TauCeti.Probability.multivariateTPDFReal (WithLp.toLp 2 ![x₁, x₂])
        (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 (WithLp.toLp 2 ![y₁, y₂]) := by
  have hS : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hlam)
  rw [fapDensity3D_zero_drift hlam hσSq,
    TauCeti.Probability.multivariateTPDFReal_of_posDef _ zero_lt_one hS]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  rw [hcard]
  have hgamma1 : Real.Gamma ((1 + (2 : ℕ)) / 2) = (1 / 2) * √Real.pi := by
    have h32 : (1 + (2 : ℕ) : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hgamma2 : Real.Gamma ((1 : ℝ) / 2) = √Real.pi := Real.Gamma_one_half_eq
  have hpi : ((1 : ℝ) * Real.pi) ^ (((2 : ℕ) : ℝ) / 2) = Real.pi := by norm_num
  have hdet : √(lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = lam ^ 2 := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
      Real.sqrt_sq (sq_nonneg lam)]
  have hinv : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (lam ^ 2)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hlam).ne', one_smul]
  have hinner : ⟪WithLp.toLp 2 ![y₁, y₂] - WithLp.toLp 2 ![x₁, x₂],
      (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.toEuclideanLin
        (WithLp.toLp 2 ![y₁, y₂] - WithLp.toLp 2 ![x₁, x₂])⟫ =
      ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2) / lam ^ 2 := by
    rw [hinv, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
      LinearMap.id_apply, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, starRingEnd_apply, star_trivial]
    ring
  rw [hgamma1, hgamma2, hpi, hdet, hinner, div_one]
  have h1p : (1 : ℝ) + ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2) / lam ^ 2 =
      ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) / lam ^ 2 := by
    field_simp [(sq_pos_of_pos hlam).ne']
    ring
  have hexp : -(((1 : ℝ) + (2 : ℕ)) / 2) = -((3 : ℝ) / 2) := by norm_num
  rw [h1p, hexp]
  have hD_pos : 0 < (y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2 := by positivity
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hrpow : (((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) / lam ^ 2) ^ (-((3 : ℝ) / 2)) =
      lam ^ 3 / ((y₁ - x₁) ^ 2 + (y₂ - x₂) ^ 2 + lam ^ 2) ^ ((3 : ℝ) / 2) := by
    rw [Real.rpow_neg (div_nonneg hD_pos.le hlam2_pos.le),
      Real.div_rpow hD_pos.le hlam2_pos.le, inv_div]
    congr 1
    rw [← Real.rpow_natCast lam 2, ← Real.rpow_mul hlam.le]
    norm_num
  rw [hrpow]
  have hsqrt_pi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp [hsqrt_pi, hpi_ne, hlam_ne]

/-- As the 3D drift velocity `(v₁, v₂, v₃)` approaches `(0, 0, 0)`, the 3D FAP transition density
converges to the bivariate Cauchy density `multivariateTPDFReal`. -/
theorem fapDensity3D_tendsto_zero_drift_bivariateCauchy {lam σSq : ℝ} (hlam : 0 < lam)
    (hσSq : 0 < σSq) (x₁ x₂ y₁ y₂ : ℝ) :
    Tendsto (fun v : ℝ × ℝ × ℝ ↦ fapDensity3D v.1 v.2.1 v.2.2 lam σSq x₁ x₂ y₁ y₂)
      (𝓝 (0, 0, 0))
      (𝓝 (TauCeti.Probability.multivariateTPDFReal (WithLp.toLp 2 ![x₁, x₂])
        (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 (WithLp.toLp 2 ![y₁, y₂]))) := by
  rw [← fapDensity3D_zero_drift_eq_bivariateCauchy hlam hσSq, fapDensity3D_zero_drift hlam hσSq]
  exact fapDensity3D_tendsto_zero_drift hlam hσSq x₁ x₂ y₁ y₂

/-! ### Additive Zero-Drift FAP Channel Markov Kernels -/

/-- Markov transition kernel `x ↦ Cauchy(x, λ)` of the additive zero-drift 2D FAP channel
(1D receiver coordinate) for transmission distance `lam > 0`, and `0` for `lam ≤ 0`. -/
def additiveCauchyKernel1D (lam : ℝ) : ProbabilityTheory.Kernel ℝ ℝ :=
  if hlam : 0 < lam then
    ProbabilityTheory.Kernel.mk (fun x : ℝ ↦ cauchyMeasure x (NNReal.mk lam hlam.le)) (by
      exact TauCeti.Probability.measurable_cauchyMeasure.comp
        (measurable_id.prodMk measurable_const))
  else 0

/-- Evaluation of `additiveCauchyKernel1D lam` at `x : ℝ` when `0 < lam`. -/
theorem additiveCauchyKernel1D_apply {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    additiveCauchyKernel1D lam x = cauchyMeasure x (NNReal.mk lam hlam.le) := by
  rw [additiveCauchyKernel1D, dite_eq_left hlam]
  rfl

/-- For `0 < lam`, `additiveCauchyKernel1D lam` is a Markov kernel. -/
theorem isMarkovKernel_additiveCauchyKernel1D {lam : ℝ} (hlam : 0 < lam) :
    ProbabilityTheory.IsMarkovKernel (additiveCauchyKernel1D lam) := by
  refine ⟨fun x ↦ ?_⟩
  rw [additiveCauchyKernel1D_apply hlam x]
  infer_instance

/-- Composing `additiveCauchyKernel1D lam` with an input probability distribution `μ` yields
the additive convolution `μ ∗ cauchyMeasure 0 (NNReal.mk lam hlam.le)`. -/
theorem additiveCauchyKernel1D_comp_eq_conv {lam : ℝ} (hlam : 0 < lam) (μ : Measure ℝ) :
    additiveCauchyKernel1D lam ∘ₘ μ = μ ∗ cauchyMeasure 0 (NNReal.mk lam hlam.le) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_bind (additiveCauchyKernel1D lam).aemeasurable hf.aemeasurable,
    Measure.lintegral_conv hf]
  refine lintegral_congr fun x ↦ ?_
  rw [additiveCauchyKernel1D_apply hlam x,
    ← zero_add x, ← TauCeti.Probability.cauchyMeasure_map_add_const 0 x (NNReal.mk lam hlam.le),
    lintegral_map hf (measurable_add_const x)]
  refine lintegral_congr fun y ↦ ?_
  simp [add_comm]

/-- For `0 < lam` and an input probability distribution `μ`, the output measure
`additiveCauchyKernel1D lam ∘ₘ μ` is a probability measure. -/
theorem isProbabilityMeasure_additiveCauchyKernel1D_comp {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (additiveCauchyKernel1D lam ∘ₘ μ) := by
  have := isMarkovKernel_additiveCauchyKernel1D hlam
  infer_instance

/-- If `X` and `N` are independent real-valued random variables with laws `μ` and
`cauchyMeasure 0 (NNReal.mk lam hlam.le)`, then `X + N` has law
`additiveCauchyKernel1D lam ∘ₘ μ`. -/
theorem hasLaw_add_eq_comp_additiveCauchyKernel1D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X N : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (hXN : ProbabilityTheory.IndepFun X N P)
    (hX : ProbabilityTheory.HasLaw X μ P)
    (hN : ProbabilityTheory.HasLaw N (cauchyMeasure 0 (NNReal.mk lam hlam.le)) P) :
    ProbabilityTheory.HasLaw (X + N) (additiveCauchyKernel1D lam ∘ₘ μ) P := by
  rw [additiveCauchyKernel1D_comp_eq_conv hlam μ]
  exact hXN.hasLaw_add hX hN

/-- Markov transition kernel `x ↦ Cauchy₂(x, λ² I₂)` of the additive zero-drift 3D FAP channel
(2D receiver plane) for transmission distance `lam > 0`, and `0` for `lam ≤ 0`. -/
def additiveCauchyKernel2D (lam : ℝ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
  if hlam : 0 < lam then
    ProbabilityTheory.Kernel.mk
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        TauCeti.Probability.multivariateTMeasure x (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
      (by
        have h := TauCeti.Probability.measurable_multivariateTMeasure (ι := Fin 2)
        have h' : Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦
            (x, (fun i j : Fin 2 ↦ (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j), (1 : ℝ))) :=
          measurable_id.prodMk (measurable_const.prodMk measurable_const)
        have hmat : Matrix.of (fun i j : Fin 2 ↦
            (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j) =
            lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j
          rfl
        simpa only [Function.comp_def, hmat] using h.comp h')
  else 0

/-- Evaluation of `additiveCauchyKernel2D lam` at `x : EuclideanSpace ℝ (Fin 2)` when `0 < lam`. -/
theorem additiveCauchyKernel2D_apply {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    additiveCauchyKernel2D lam x =
      TauCeti.Probability.multivariateTMeasure x (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  simp [additiveCauchyKernel2D, hlam]

/-- For `0 < lam`, `additiveCauchyKernel2D lam` is a Markov kernel. -/
theorem isMarkovKernel_additiveCauchyKernel2D {lam : ℝ} (hlam : 0 < lam) :
    ProbabilityTheory.IsMarkovKernel (additiveCauchyKernel2D lam) := by
  have hS : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg lam)
  refine ⟨fun x ↦ ?_⟩
  rw [additiveCauchyKernel2D_apply hlam x]
  exact TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure x zero_lt_one hS

/-- Composing `additiveCauchyKernel2D lam` with an input probability distribution `μ` yields
the additive convolution `μ ∗ multivariateTMeasure 0 (lam ^ 2 • 1) 1`. -/
theorem additiveCauchyKernel2D_comp_eq_conv {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    additiveCauchyKernel2D lam ∘ₘ μ =
      μ ∗ TauCeti.Probability.multivariateTMeasure 0
        (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 := by
  have hS : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg lam)
  have : IsProbabilityMeasure
      (TauCeti.Probability.multivariateTMeasure 0 (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) :=
    TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure 0 zero_lt_one hS
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [Measure.lintegral_bind (additiveCauchyKernel2D lam).aemeasurable hf.aemeasurable,
    Measure.lintegral_conv hf]
  refine lintegral_congr fun x ↦ ?_
  have haff := TauCeti.Probability.map_affine_multivariateTMeasure 0 hS 1
    (1 : Matrix (Fin 2) (Fin 2) ℝ) x
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, zero_add, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one] at haff
  rw [additiveCauchyKernel2D_apply hlam x, ← haff,
    lintegral_map hf (measurable_add_const x)]
  refine lintegral_congr fun y ↦ ?_
  simp [add_comm]

/-- For `0 < lam` and an input probability distribution `μ`, the output measure
`additiveCauchyKernel2D lam ∘ₘ μ` is a probability measure. -/
theorem isProbabilityMeasure_additiveCauchyKernel2D_comp {lam : ℝ} (hlam : 0 < lam)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (additiveCauchyKernel2D lam ∘ₘ μ) := by
  have := isMarkovKernel_additiveCauchyKernel2D hlam
  infer_instance

/-- If `X` and `N` are independent `ℝ²`-valued random vectors with laws `μ` and
`multivariateTMeasure 0 (lam ^ 2 • 1) 1`, then `X + N` has law `additiveCauchyKernel2D lam ∘ₘ μ`. -/
theorem hasLaw_add_eq_comp_additiveCauchyKernel2D {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X N : Ω → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    {lam : ℝ} (hlam : 0 < lam) (hXN : ProbabilityTheory.IndepFun X N P)
    (hX : ProbabilityTheory.HasLaw X μ P)
    (hN : ProbabilityTheory.HasLaw N
      (TauCeti.Probability.multivariateTMeasure 0 (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1)
      P) :
    ProbabilityTheory.HasLaw (X + N) (additiveCauchyKernel2D lam ∘ₘ μ) P := by
  have hS : (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg lam)
  have : IsProbabilityMeasure
      (TauCeti.Probability.multivariateTMeasure 0 (lam ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1) :=
    TauCeti.Probability.isProbabilityMeasure_multivariateTMeasure 0 zero_lt_one hS
  rw [additiveCauchyKernel2D_comp_eq_conv hlam μ]
  exact hXN.hasLaw_add hX hN

end Papers.arxiv_2201_11383
