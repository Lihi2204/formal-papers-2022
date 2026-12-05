module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Conservation Laws for the Diatomic ES-BGK Target and Collision Operator

Formalizes Section 4.3 (`subsec:conservation`, Proposition `conserv`) of Mathiaud, Mieussens,
and Pfeiffer (`arXiv:2202.10906v1`): conservation of mass, momentum, internal energy, and total
energy for `esbgkTarget` and `esbgkCollisionOp`.

## Main declarations

- Target conservation: `esbgkTarget_conservation_mass`, `esbgkTarget_conservation_momentum`,
  `esbgkTarget_conservation_internal_energy`.
- Collision operator conservation: `esbgkOperator_conservation_mass`,
  `esbgkOperator_conservation_momentum`, `esbgkOperator_conservation_internal_energy`,
  `esbgkOperator_conservation_total_energy`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  ,  (lines 720–775).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2202_10906

/-! ### 1. Separable Phase-Space Integrals and Factor Integrability -/

private lemma kineticIntegral_mul3 (gv : EuclideanSpace ℝ (Fin 3) → ℝ)
    (gε : ℝ → ℝ) (gi : ℕ → ℝ) :
    kineticIntegral (fun v ε i ↦ gv v * gε ε * gi i) =
      (∫ v, gv v) * (∫ ε in Ioi (0 : ℝ), gε ε) * (∑' i : ℕ, gi i) := by
  rw [kineticIntegral_apply]
  have hinner (i : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
      (∫ ε in Ioi (0 : ℝ), gv v * gε ε * gi i) =
        (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε := by
    have hpt : (fun ε : ℝ ↦ gv v * gε ε * gi i) = fun ε ↦ (gv v * gi i) * gε ε := by
      ext ε; ring
    rw [hpt, integral_const_mul]
  simp_rw [hinner]
  have hvel (i : ℕ) :
      (∫ v : EuclideanSpace ℝ (Fin 3), (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε) =
        ((∫ v, gv v) * ∫ ε in Ioi (0 : ℝ), gε ε) * gi i := by
    have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦ (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε) =
        fun v ↦ (gi i * ∫ ε in Ioi (0 : ℝ), gε ε) * gv v := by
      ext v; ring
    rw [hpt, integral_const_mul]
    ring
  simp_rw [hvel, tsum_mul_left]

private lemma hasKineticIntegrals_mul3 {gv : EuclideanSpace ℝ (Fin 3) → ℝ}
    {gε : ℝ → ℝ} {gi : ℕ → ℝ}
    (hv : Integrable gv) (hε : IntegrableOn gε (Ioi 0)) (hi : Summable gi) :
    HasKineticIntegrals (fun v ε i ↦ gv v * gε ε * gi i) where
  rot_integrable i v := by
    have hpt : (fun ε : ℝ ↦ gv v * gε ε * gi i) = fun ε ↦ (gv v * gi i) * gε ε := by
      ext ε; ring
    rw [hpt]
    exact hε.const_mul (gv v * gi i)
  vel_integrable i := by
    have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ∫ ε in Ioi (0 : ℝ), gv v * gε ε * gi i) =
        fun v ↦ (gi i * ∫ ε in Ioi (0 : ℝ), gε ε) * gv v := by
      ext v
      have h1 : (fun ε : ℝ ↦ gv v * gε ε * gi i) = fun ε ↦ (gv v * gi i) * gε ε := by
        ext ε; ring
      rw [h1, integral_const_mul]
      ring
    rw [hpt]
    exact hv.const_mul (gi i * ∫ ε in Ioi (0 : ℝ), gε ε)
  vib_summable := by
    have hpt : (fun i : ℕ ↦
        ∫ v : EuclideanSpace ℝ (Fin 3), ∫ ε in Ioi (0 : ℝ), gv v * gε ε * gi i) =
        fun i ↦ ((∫ v, gv v) * ∫ ε in Ioi (0 : ℝ), gε ε) * gi i := by
      ext i
      have h1 (v : EuclideanSpace ℝ (Fin 3)) :
          (∫ ε in Ioi (0 : ℝ), gv v * gε ε * gi i) =
            (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε := by
        have h2 : (fun ε : ℝ ↦ gv v * gε ε * gi i) = fun ε ↦ (gv v * gi i) * gε ε := by
          ext ε; ring
        rw [h2, integral_const_mul]
      simp_rw [h1]
      have h3 : (fun v : EuclideanSpace ℝ (Fin 3) ↦
          (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε) =
          fun v ↦ (gi i * ∫ ε in Ioi (0 : ℝ), gε ε) * gv v := by
        ext v; ring
      rw [h3, integral_const_mul]
      ring
    rw [hpt]
    exact hi.mul_left ((∫ v, gv v) * ∫ ε in Ioi (0 : ℝ), gε ε)

private lemma integrableOn_esbgkGaussianRot {δ R T : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) :
    IntegrableOn (esbgkGaussianRot δ R T) (Ioi 0) := by
  have ha : 0 < δ / 2 := half_pos hδ
  have hr : 0 < (R * T)⁻¹ := inv_pos.mpr (mul_pos hR hT)
  have hbase := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr
  have hscaled := hbase.const_mul ((1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2))
  refine IntegrableOn.congr_fun hscaled (fun ε hε ↦ ?_) measurableSet_Ioi
  rw [esbgkGaussianRot_of_pos hε]
  have hexp1 : (δ - 2) / 2 = δ / 2 - 1 := by ring
  have hexp2 : -ε / (R * T) = -((R * T)⁻¹ * ε) := by ring
  rw [hexp1, hexp2]
  ring

private lemma integrableOn_energy_esbgkGaussianRot {δ R T : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) :
    IntegrableOn (fun ε ↦ ε * esbgkGaussianRot δ R T ε) (Ioi 0) := by
  have ha : 0 < δ / 2 + 1 := by linarith
  have hr : 0 < (R * T)⁻¹ := inv_pos.mpr (mul_pos hR hT)
  have hbase := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hr
  have hscaled := hbase.const_mul ((1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2))
  refine IntegrableOn.congr_fun hscaled (fun ε hε ↦ ?_) measurableSet_Ioi
  have hε_pos : 0 < ε := hε
  rw [esbgkGaussianRot_of_pos hε_pos]
  have hpow : ε * ε ^ ((δ - 2) / 2) = ε ^ (δ / 2 + 1 - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ε]
    rw [← Real.rpow_add hε_pos]
    congr 1
    ring
  have hexp2 : -ε / (R * T) = -((R * T)⁻¹ * ε) := by ring
  rw [hexp2, ← hpow]
  ring

private lemma summable_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    Summable (esbgkGaussianVib T₀ T) := by
  set q := Real.exp (-T₀ / T)
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  have hterm : esbgkGaussianVib T₀ T = fun i : ℕ ↦ (1 - q) * q ^ i := by
    ext i
    rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hterm]
  exact (summable_geometric_of_norm_lt_one hnorm).mul_left (1 - q)

private lemma summable_energy_esbgkGaussianVib (R : ℝ) {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    Summable (fun i : ℕ ↦ (i : ℝ) * R * T₀ * esbgkGaussianVib T₀ T i) := by
  set q := Real.exp (-T₀ / T)
  have hnorm : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  have hterm : (fun i : ℕ ↦ (i : ℝ) * R * T₀ * esbgkGaussianVib T₀ T i) =
      fun i : ℕ ↦ (R * T₀ * (1 - q)) * ((i : ℝ) * q ^ i) := by
    ext i
    rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]
    have hexp : Real.exp (-(i : ℝ) * (T₀ / T)) = Real.exp ((i : ℝ) * (-T₀ / T)) := by
      congr 1; ring
    rw [hexp]
    ring
  rw [hterm]
  exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left (R * T₀ * (1 - q))

private lemma integrable_coord_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {cov : Matrix (Fin 3) (Fin 3) ℝ} (hcov : cov.PosDef) (a : Fin 3) :
    Integrable (fun v ↦ v a * esbgkGaussianTr ρ u cov v) := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hcov u
  have hid : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a) (multivariateGaussian u cov) :=
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian u cov)).integrable one_le_two).eval_piLp a
  rw [hm, integrable_withDensity_iff_integrable_smul'
    (TauCeti.Probability.measurable_multivariateGaussianPDF u cov)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u cov))]
    at hid
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at hid
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a * esbgkGaussianTr ρ u cov v) =
      fun v ↦ ρ * (TauCeti.Probability.multivariateGaussianPDFReal u cov v * v a) := by
    ext v; rw [esbgkGaussianTr_apply]; ring
  rw [hpt]
  exact hid.const_mul ρ

private lemma integrable_kineticEnergy_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {cov : Matrix (Fin 3) (Fin 3) ℝ} (hcov : cov.PosDef) :
    Integrable (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u cov v) := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hcov u
  have hsq : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v - u‖ ^ 2)
      (multivariateGaussian u cov) := by
    have h0 := ((IsGaussian.memLp_two_id (μ := multivariateGaussian u cov)).sub
      (memLp_const u)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    convert h0 using 2
    simp
  rw [hm, integrable_withDensity_iff_integrable_smul'
    (TauCeti.Probability.measurable_multivariateGaussianPDF u cov)
    (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u cov))]
    at hsq
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at hsq
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u cov v) =
      fun v ↦ ((1 / 2) * ρ) *
        (TauCeti.Probability.multivariateGaussianPDFReal u cov v * ‖v - u‖ ^ 2) := by
    ext v; rw [esbgkGaussianTr_apply]; ring
  rw [hpt]
  exact hsq.const_mul ((1 / 2) * ρ)

private lemma hasKineticIntegrals_esbgkTarget {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hcov : (relaxationTensorPi R Pr (trTemp R f)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
      (tempTensor f)).PosDef) :
    HasKineticIntegrals (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f) := by
  have htarget : esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f =
      fun v ε i ↦
        esbgkGaussianTr (massDensity f) (bulkVelocity f)
          (relaxationTensorPi R Pr (trTemp R f)
            (relaxationTempTr δ R T₀ τ Zrot Zvib τc
              (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
            (tempTensor f)) v *
        esbgkGaussianRot δ R
          (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f)) ε *
        esbgkGaussianVib T₀
          (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)) i := by
    ext v ε i
    rw [esbgkTarget_apply, esbgkGaussianParam_apply]
  rw [htarget]
  exact hasKineticIntegrals_mul3
    (integrable_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov)
    (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
    (summable_esbgkGaussianVib hT₀ hTvibRel)

/-! ### 2. Conservation Properties of `𝒢[f]` and `Q(f)` (Section 4.3, Proposition `conserv`) -/

/-- Mass conservation of the ES-BGK target Gaussian: `⟨𝒢[f]⟩_{v,ε,i} = ρ(f)`
(Proposition `conserv`, part 1). -/
theorem esbgkTarget_conservation_mass {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hcov : (relaxationTensorPi R Pr (trTemp R f)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
      (tempTensor f)).PosDef) :
    kineticIntegral (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f) = massDensity f := by
  have htarget : esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f =
      fun v ε i ↦
        esbgkGaussianTr (massDensity f) (bulkVelocity f)
          (relaxationTensorPi R Pr (trTemp R f)
            (relaxationTempTr δ R T₀ τ Zrot Zvib τc
              (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
            (tempTensor f)) v *
        esbgkGaussianRot δ R
          (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f)) ε *
        esbgkGaussianVib T₀
          (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)) i := by
    ext v ε i
    rw [esbgkTarget_apply, esbgkGaussianParam_apply]
  rw [htarget, kineticIntegral_mul3,
    integral_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov,
    integral_esbgkGaussianRot hδ hR hTrotRel,
    tsum_esbgkGaussianVib hT₀ hTvibRel]
  ring

/-- Momentum conservation of the ES-BGK target Gaussian: `⟨v_a 𝒢[f]⟩_{v,ε,i} = (ρ u)(f)_a`
(Proposition `conserv`, part 2). -/
theorem esbgkTarget_conservation_momentum {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : massDensity f ≠ 0)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hcov : (relaxationTensorPi R Pr (trTemp R f)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
      (tempTensor f)).PosDef) (a : Fin 3) :
    kineticIntegral (fun v ε i ↦ v a * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
      momentumDensity f a := by
  have hpt : (fun v ε i ↦ v a * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
      fun v ε i ↦
        (v a * esbgkGaussianTr (massDensity f) (bulkVelocity f)
          (relaxationTensorPi R Pr (trTemp R f)
            (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
            (tempTensor f)) v) *
        esbgkGaussianRot δ R (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f)) ε *
        esbgkGaussianVib T₀ (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)) i := by
    ext v ε i
    simp only [esbgkTarget_apply, esbgkGaussianParam_apply]
    ring
  rw [hpt, kineticIntegral_mul3,
    integral_coord_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov a,
    integral_esbgkGaussianRot hδ hR hTrotRel,
    tsum_esbgkGaussianVib hT₀ hTvibRel, bulkVelocity_apply]
  field_simp [hρ]

/-- Internal energy conservation of the ES-BGK target Gaussian:
`⟨((1/2)|v - u|² + ε + i R T₀) 𝒢[f]⟩_{v,ε,i} = ⟨((1/2)|v - u|² + ε + i R T₀) f⟩_{v,ε,i}`
(Proposition `conserv`, part 3). -/
theorem esbgkTarget_conservation_internal_energy {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hρ : massDensity f ≠ 0) (hPr : Pr ≠ 0)
    (hEvib : 0 < specificVibEnergy R T₀ f)
    (hEvibRel : 0 < relaxationEnergyVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hcov : (relaxationTensorPi R Pr (trTemp R f)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
      (tempTensor f)).PosDef)
    (htrace : (tempTensor f).trace = 3 * R * trTemp R f)
    (htr_int : HasKineticIntegrals (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i))
    (hrot_int : HasKineticIntegrals (fun v ε i ↦ ε * f v ε i))
    (hvib_int : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * f v ε i)) :
    kineticIntegral (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
    kineticIntegral (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) := by
  set Ttr := trTemp R f
  set Trot := rotTemp δ R f
  set Tvib := vibTemp R T₀ f
  set TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
  set TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  set TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  set cov := relaxationTensorPi R Pr Ttr TtrRel (tempTensor f)
  have hTvibRel : 0 < TvibRel := by
    dsimp [TvibRel]
    rw [relaxationTempVib_apply]
    exact eVibInv_pos hR hT₀ hEvibRel
  set φ₁ := fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
    ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * esbgkGaussianTr (massDensity f) (bulkVelocity f) cov v) *
      esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel i
  set φ₂ := fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
    esbgkGaussianTr (massDensity f) (bulkVelocity f) cov v *
      (ε * esbgkGaussianRot δ R TrotRel ε) * esbgkGaussianVib T₀ TvibRel i
  set φ₃ := fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
    esbgkGaussianTr (massDensity f) (bulkVelocity f) cov v *
      esbgkGaussianRot δ R TrotRel ε * ((i : ℝ) * R * T₀ * esbgkGaussianVib T₀ TvibRel i)
  have hint₁ : HasKineticIntegrals φ₁ := hasKineticIntegrals_mul3
    (integrable_kineticEnergy_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov)
    (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
    (summable_esbgkGaussianVib hT₀ hTvibRel)
  have hint₂ : HasKineticIntegrals φ₂ := hasKineticIntegrals_mul3
    (integrable_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov)
    (integrableOn_energy_esbgkGaussianRot hδ hR hTrotRel)
    (summable_esbgkGaussianVib hT₀ hTvibRel)
  have hint₃ : HasKineticIntegrals φ₃ := hasKineticIntegrals_mul3
    (integrable_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov)
    (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
    (summable_energy_esbgkGaussianVib R hT₀ hTvibRel)
  have hsplit : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
      fun v ε i ↦ (φ₁ v ε i + φ₂ v ε i) + φ₃ v ε i := by
    ext v ε i
    dsimp [φ₁, φ₂, φ₃, cov, TtrRel, TvibRel, TrotRel, Tvib, Trot, Ttr]
    simp only [esbgkTarget_apply, esbgkGaussianParam_apply]
    ring
  have hcov_trace : cov.trace = 3 * R * TtrRel := by
    dsimp [cov]
    rw [Matrix.trace, Fin.sum_univ_three] at htrace ⊢
    simp only [relaxationTensorPi_apply, Matrix.diag_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte] at htrace ⊢
    field_simp [hPr]
    linear_combination (Pr - 1) * htrace
  have hval₁ : kineticIntegral φ₁ =
      massDensity f * relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib := by
    dsimp [φ₁]
    rw [kineticIntegral_mul3,
      integral_kineticEnergy_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov,
      integral_esbgkGaussianRot hδ hR hTrotRel,
      tsum_esbgkGaussianVib hT₀ hTvibRel, hcov_trace]
    have hetr : (1 / 2) * massDensity f * (3 * R * TtrRel) * 1 * 1 =
        massDensity f * eTr R TtrRel := by
      rw [eTr_apply]
      ring
    rw [hetr]
    dsimp [TtrRel]
    rw [relaxationTempTr_apply, eTr_eTrInv hR.ne']
  have hval₂ : kineticIntegral φ₂ =
      massDensity f * relaxationEnergyRot δ R τ Zrot τc Ttr Trot := by
    dsimp [φ₂]
    rw [kineticIntegral_mul3,
      integral_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov,
      integral_energy_esbgkGaussianRot hδ hR hTrotRel,
      tsum_esbgkGaussianVib hT₀ hTvibRel, mul_one]
    dsimp [TrotRel]
    rw [relaxationTempRot_apply, eRot_eRotInv hδ.ne' hR.ne']
  have hval₃ : kineticIntegral φ₃ =
      massDensity f * relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib := by
    dsimp [φ₃]
    rw [kineticIntegral_mul3,
      integral_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov,
      integral_esbgkGaussianRot hδ hR hTrotRel,
      tsum_energy_esbgkGaussianVib hT₀ hTvibRel, mul_one]
    dsimp [TvibRel]
    rw [relaxationTempVib_apply, eVib_eVibInv hR hT₀ hEvibRel]
  rw [hsplit, kineticIntegral_add (hint₁.add hint₂) hint₃, kineticIntegral_add hint₁ hint₂,
    hval₁, hval₂, hval₃]
  have hsum_rel :
      massDensity f * relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib +
        massDensity f * relaxationEnergyRot δ R τ Zrot τc Ttr Trot +
        massDensity f * relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib =
      massDensity f * (eTr R Ttr + eRot δ R Trot + eVib R T₀ Tvib) := by
    rw [← mul_add, ← mul_add, relaxationEnergy_sum_eq]
  rw [hsum_rel]
  have hback : eTr R Ttr + eRot δ R Trot + eVib R T₀ Tvib = specificInternalEnergy R T₀ f := by
    rw [specificInternalEnergy_eq_add htr_int hrot_int hvib_int]
    dsimp [Ttr, Trot, Tvib]
    rw [trTemp_apply, rotTemp_apply, vibTemp_apply, eTr_eTrInv hR.ne',
      eRot_eRotInv hδ.ne' hR.ne', eVib_eVibInv hR hT₀ hEvib]
  rw [hback, specificInternalEnergy_apply]
  field_simp [hρ]
  congr 1
  ext v ε i
  ring

/-- Mass conservation of the ES-BGK collision operator: `⟨Q(f)⟩_{v,ε,i} = 0`
(Proposition `conserv`, part 1). -/
theorem esbgkOperator_conservation_mass {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hcov : (relaxationTensorPi R Pr (trTemp R f)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
      (tempTensor f)).PosDef)
    (hf : HasKineticIntegrals f) :
    kineticIntegral (esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f) = 0 := by
  have hQ : esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f =
      fun v ε i ↦ (1 / τ) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i - f v ε i) := by
    ext v ε i
    rw [esbgkCollisionOp_apply]
  rw [hQ, kineticIntegral_const_mul,
    kineticIntegral_sub (hasKineticIntegrals_esbgkTarget hδ hR hT₀ hTrotRel hTvibRel hcov) hf,
    esbgkTarget_conservation_mass hδ hR hT₀ hTrotRel hTvibRel hcov, massDensity_apply, sub_self,
    mul_zero]

/-- Momentum conservation of the ES-BGK collision operator: `⟨v_a Q(f)⟩_{v,ε,i} = 0`
(Proposition `conserv`, part 2). -/
theorem esbgkOperator_conservation_momentum {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : massDensity f ≠ 0)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hcov : (relaxationTensorPi R Pr (trTemp R f)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
      (tempTensor f)).PosDef)
    (hf_mom : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f v ε i)) (a : Fin 3) :
    kineticIntegral
      (fun v ε i ↦ v a * esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i) = 0 := by
  have hpt : (fun v ε i ↦ v a * esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
      fun v ε i ↦
        (1 / τ) * (v a * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i - v a * f v ε i) := by
    ext v ε i
    rw [esbgkCollisionOp_apply]
    ring
  have htarget_mom : HasKineticIntegrals
      (fun v ε i ↦ v a * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) := by
    have hpt' : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        v a * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
        fun v ε i ↦
          (v a * esbgkGaussianTr (massDensity f) (bulkVelocity f)
            (relaxationTensorPi R Pr (trTemp R f)
              (relaxationTempTr δ R T₀ τ Zrot Zvib τc
                (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
              (tempTensor f)) v) *
          esbgkGaussianRot δ R
            (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f)) ε *
          esbgkGaussianVib T₀
            (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)) i := by
      ext v ε i
      simp only [esbgkTarget_apply, esbgkGaussianParam_apply]
      ring
    rw [hpt']
    exact hasKineticIntegrals_mul3
      (integrable_coord_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov a)
      (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
      (summable_esbgkGaussianVib hT₀ hTvibRel)
  rw [hpt, kineticIntegral_const_mul, kineticIntegral_sub htarget_mom (hf_mom a),
    esbgkTarget_conservation_momentum hδ hR hT₀ hρ hTrotRel hTvibRel hcov a,
    momentumDensity_apply, sub_self, mul_zero]

/-- Internal energy conservation of the ES-BGK collision operator:
`⟨((1/2)|v - u|² + ε + i R T₀) Q(f)⟩_{v,ε,i} = 0` (Proposition `conserv`, part 3). -/
theorem esbgkOperator_conservation_internal_energy {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hρ : massDensity f ≠ 0) (hPr : Pr ≠ 0)
    (hEvib : 0 < specificVibEnergy R T₀ f)
    (hEvibRel : 0 < relaxationEnergyVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hcov : (relaxationTensorPi R Pr (trTemp R f)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
      (tempTensor f)).PosDef)
    (htrace : (tempTensor f).trace = 3 * R * trTemp R f)
    (htr_int : HasKineticIntegrals (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i))
    (hrot_int : HasKineticIntegrals (fun v ε i ↦ ε * f v ε i))
    (hvib_int : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * f v ε i)) :
    kineticIntegral (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i) = 0 := by
  have hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f) := by
    rw [relaxationTempVib_apply]
    exact eVibInv_pos hR hT₀ hEvibRel
  have hint₁ := hasKineticIntegrals_mul3
    (integrable_kineticEnergy_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov)
    (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
    (summable_esbgkGaussianVib hT₀ hTvibRel)
  have hint₂ := hasKineticIntegrals_mul3
    (integrable_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov)
    (integrableOn_energy_esbgkGaussianRot hδ hR hTrotRel)
    (summable_esbgkGaussianVib hT₀ hTvibRel)
  have hint₃ := hasKineticIntegrals_mul3
    (integrable_esbgkGaussianTr (massDensity f) (bulkVelocity f) hcov)
    (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
    (summable_energy_esbgkGaussianVib R hT₀ hTvibRel)
  have htarget_int : HasKineticIntegrals (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) := by
    have hsum := (hint₁.add hint₂).add hint₃
    convert hsum using 1
    ext v ε i
    simp only [esbgkTarget_apply, esbgkGaussianParam_apply]
    ring
  have hf_int : HasKineticIntegrals (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) := by
    have hsum := (htr_int.add hrot_int).add hvib_int
    convert hsum using 1
    ext v ε i
    ring
  have hpt : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
      fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦ (1 / τ) * (
        ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
          esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i -
        ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) := by
    ext v ε i
    rw [esbgkCollisionOp_apply]
    ring
  rw [hpt, kineticIntegral_const_mul, kineticIntegral_sub htarget_int hf_int,
    esbgkTarget_conservation_internal_energy hδ hR hT₀ hρ hPr hEvib hEvibRel hTrotRel hcov
      htrace htr_int hrot_int hvib_int, sub_self, mul_zero]

/-- Total energy conservation of the ES-BGK collision operator:
`⟨((1/2)|v|² + ε + i R T₀) Q(f)⟩_{v,ε,i} = 0` (Proposition `conserv`). -/
theorem esbgkOperator_conservation_total_energy {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hρ : massDensity f ≠ 0) (hPr : Pr ≠ 0)
    (hEvib : 0 < specificVibEnergy R T₀ f)
    (hEvibRel : 0 < relaxationEnergyVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hcov : (relaxationTensorPi R Pr (trTemp R f)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
      (tempTensor f)).PosDef)
    (htrace : (tempTensor f).trace = 3 * R * trTemp R f)
    (hf : HasKineticIntegrals f)
    (hf_mom : ∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f v ε i))
    (htr_int : HasKineticIntegrals (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i))
    (hrot_int : HasKineticIntegrals (fun v ε i ↦ ε * f v ε i))
    (hvib_int : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * f v ε i)) :
    kineticIntegral (fun v ε i ↦
      ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i) = 0 := by
  let u := bulkVelocity f
  let Q := esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f
  have hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f) := by
    rw [relaxationTempVib_apply]
    exact eVibInv_pos hR hT₀ hEvibRel
  have hint_Q : HasKineticIntegrals Q := by
    have hQ : Q =
        fun v ε i ↦ (1 / τ) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i - f v ε i) := by
      ext v ε i
      dsimp [Q]
      rw [esbgkCollisionOp_apply]
    rw [hQ]
    exact ((hasKineticIntegrals_esbgkTarget hδ hR hT₀ hTrotRel hTvibRel hcov).sub hf).const_mul
      (1 / τ)
  have hint_mom_Q (a : Fin 3) : HasKineticIntegrals (fun v ε i ↦ v a * Q v ε i) := by
    have htarget_mom : HasKineticIntegrals
        (fun v ε i ↦ v a * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) := by
      have hpt' : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
          v a * esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) =
          fun v ε i ↦
            (v a * esbgkGaussianTr (massDensity f) u
              (relaxationTensorPi R Pr (trTemp R f)
                (relaxationTempTr δ R T₀ τ Zrot Zvib τc
                  (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
                (tempTensor f)) v) *
            esbgkGaussianRot δ R
              (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f)) ε *
            esbgkGaussianVib T₀
              (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)) i := by
        ext v ε i
        simp only [esbgkTarget_apply, esbgkGaussianParam_apply]
        ring
      rw [hpt']
      exact hasKineticIntegrals_mul3
        (integrable_coord_esbgkGaussianTr (massDensity f) u hcov a)
        (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
        (summable_esbgkGaussianVib hT₀ hTvibRel)
    have hsub := (htarget_mom.sub (hf_mom a)).const_mul (1 / τ)
    convert hsub using 1
    ext v ε i
    dsimp [Q]
    rw [esbgkCollisionOp_apply]
    ring
  have hint_int_Q : HasKineticIntegrals (fun v ε i ↦
      ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * Q v ε i) := by
    have hint₁ := hasKineticIntegrals_mul3
      (integrable_kineticEnergy_esbgkGaussianTr (massDensity f) u hcov)
      (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
      (summable_esbgkGaussianVib hT₀ hTvibRel)
    have hint₂ := hasKineticIntegrals_mul3
      (integrable_esbgkGaussianTr (massDensity f) u hcov)
      (integrableOn_energy_esbgkGaussianRot hδ hR hTrotRel)
      (summable_esbgkGaussianVib hT₀ hTvibRel)
    have hint₃ := hasKineticIntegrals_mul3
      (integrable_esbgkGaussianTr (massDensity f) u hcov)
      (integrableOn_esbgkGaussianRot hδ hR hTrotRel)
      (summable_energy_esbgkGaussianVib R hT₀ hTvibRel)
    have htarget_int : HasKineticIntegrals (fun v ε i ↦
        ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
          esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i) := by
      have hsum := (hint₁.add hint₂).add hint₃
      convert hsum using 1
      ext v ε i
      simp only [esbgkTarget_apply, esbgkGaussianParam_apply]
      ring
    have hf_int : HasKineticIntegrals (fun v ε i ↦
        ((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) := by
      have hsum := (htr_int.add hrot_int).add hvib_int
      convert hsum using 1
      ext v ε i
      ring
    have hsub := (htarget_int.sub hf_int).const_mul (1 / τ)
    convert hsub using 1
    ext v ε i
    dsimp [Q]
    rw [esbgkCollisionOp_apply]
    ring
  have hdecomp : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
      ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * Q v ε i) =
      fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        (((1 / 2) * ‖v - u‖ ^ 2 + ε + (i : ℝ) * R * T₀) * Q v ε i +
          (u 0 * (v 0 * Q v ε i) + u 1 * (v 1 * Q v ε i) + u 2 * (v 2 * Q v ε i))) -
          ((1 / 2) * ‖u‖ ^ 2) * Q v ε i := by
    ext v ε i
    have hnorm : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) - ‖u‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.sub_apply]
      ring
    rw [hnorm]
    ring
  have hm0 := (hint_mom_Q 0).const_mul (u 0)
  have hm1 := (hint_mom_Q 1).const_mul (u 1)
  have hm2 := (hint_mom_Q 2).const_mul (u 2)
  have hu_norm := hint_Q.const_mul ((1 / 2) * ‖u‖ ^ 2)
  rw [hdecomp,
    kineticIntegral_sub (hint_int_Q.add ((hm0.add hm1).add hm2)) hu_norm,
    kineticIntegral_add hint_int_Q ((hm0.add hm1).add hm2),
    kineticIntegral_add (hm0.add hm1) hm2,
    kineticIntegral_add hm0 hm1,
    kineticIntegral_const_mul (u 0), kineticIntegral_const_mul (u 1),
    kineticIntegral_const_mul (u 2), kineticIntegral_const_mul ((1 / 2) * ‖u‖ ^ 2)]
  dsimp [Q]
  rw [esbgkOperator_conservation_internal_energy hδ hR hT₀ hρ hPr hEvib hEvibRel hTrotRel hcov
      htrace htr_int hrot_int hvib_int,
    esbgkOperator_conservation_momentum hδ hR hT₀ hρ hTrotRel hTvibRel hcov hf_mom 0,
    esbgkOperator_conservation_momentum hδ hR hT₀ hρ hTrotRel hTvibRel hcov hf_mom 1,
    esbgkOperator_conservation_momentum hδ hR hT₀ hρ hTrotRel hTvibRel hcov hf_mom 2,
    esbgkOperator_conservation_mass hδ hR hT₀ hTrotRel hTvibRel hcov hf]
  ring

end Papers.arxiv_2202_10906
