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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.ReducedModel
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Reduced ES-BGK Kinetic System, Conservation Laws, and Reduced Entropy Functional

Formalizes the reduced ES-BGK kinetic PDE, macroscopic conservation laws, reduced entropy density
`h(F, G, H)`, exact gradient `∇_{(F,G,H)} h`, and Bregman divergence non-negativity (Section 6
`sec: r_esbgk`, Eqs. `eq: r_model`, `eq-hFGH`, `eq-Htheo-reduced`) of Mathiaud, Mieussens, and
Pfeiffer (`arXiv:2202.10906v1`).

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , ,
  (lines 1425–1488).

## Formalization notes

- None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2202_10906

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-! ### 1. Reduced ES-BGK System and Macroscopic Conservation Laws (`eq: r_model`) -/

/-- Reduced ES-BGK kinetic system for the triple `(F, G, H)`:
`∂_t F + v · ∇_x F = Q_{tr}(F, G, H)`,
`∂_t G + v · ∇_x G = Q_{rot}(F, G, H)`,
`∂_t H + v · ∇_x H = Q_{vib}(F, G, H)` (Eq. `eq: r_model`). -/
def reducedKineticEquation (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) : Prop :=
  deriv (fun s ↦ F s x v) t +
      ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ F t y v) x (EuclideanSpace.single a 1) =
    reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v ∧
  deriv (fun s ↦ G s x v) t +
      ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ G t y v) x (EuclideanSpace.single a 1) =
    reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v ∧
  deriv (fun s ↦ H s x v) t +
      ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ H t y v) x (EuclideanSpace.single a 1) =
    reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v

@[simp, grind =]
theorem reducedKineticEquation_iff (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    reducedKineticEquation δ R T₀ Pr τ Zrot Zvib τc F G H t x v ↔
      (deriv (fun s ↦ F s x v) t +
          ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ F t y v) x (EuclideanSpace.single a 1) =
        reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v ∧
      deriv (fun s ↦ G s x v) t +
          ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ G t y v) x (EuclideanSpace.single a 1) =
        reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v ∧
      deriv (fun s ↦ H s x v) t +
          ∑ a : Fin 3, v a * fderiv ℝ (fun y ↦ H t y v) x (EuclideanSpace.single a 1) =
        reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v) := by
  rfl

/-- Mass conservation of the reduced ES-BGK collision operator:
`∫_v Q_{tr}(F, G, H)(v) dv = 0`. -/
theorem reduced_conservation_mass {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {F G H : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hcov : (relaxationTensorPi R Pr (reducedTrTemp R F)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc
        (reducedTrTemp R F) (reducedRotTemp δ R F G) (reducedVibTemp R T₀ F H))
      (reducedTempTensor F)).PosDef)
    (hF : Integrable F) :
    ∫ v, reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v = 0 := by
  have hT := integrable_esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F) hcov
  have hpt : (fun v ↦ reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v) =
      fun v ↦ (1 / τ) * (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v - F v) := by
    ext v; rw [reducedCollisionOpTr_apply]
  have hT_int : Integrable (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H) := by
    refine hT.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [reducedTargetTr_apply]
  rw [hpt, integral_const_mul, integral_sub hT_int hF]
  have hT_eq : ∫ v, reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v = reducedMassDensity F := by
    simp only [reducedTargetTr_apply]
    exact integral_esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F) hcov
  rw [hT_eq, reducedMassDensity_apply, sub_self, mul_zero]

/-- Momentum conservation of the reduced ES-BGK collision operator:
`∫_v v_a Q_{tr}(F, G, H)(v) dv = 0`. -/
theorem reduced_conservation_momentum {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {F G H : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : reducedMassDensity F ≠ 0)
    (hcov : (relaxationTensorPi R Pr (reducedTrTemp R F)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc
        (reducedTrTemp R F) (reducedRotTemp δ R F G) (reducedVibTemp R T₀ F H))
      (reducedTempTensor F)).PosDef)
    (hvel : ∀ b : Fin 3, Integrable (fun v ↦ v b * F v)) (a : Fin 3) :
    ∫ v, v a * reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v = 0 := by
  set PiMat := relaxationTensorPi R Pr (reducedTrTemp R F)
    (relaxationTempTr δ R T₀ τ Zrot Zvib τc
      (reducedTrTemp R F) (reducedRotTemp δ R F G) (reducedVibTemp R T₀ F H))
    (reducedTempTensor F)
  have hT_mom : Integrable (fun v ↦ v a * reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v) := by
    have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hcov (reducedBulkVelocity F)
    have hid : Integrable (fun v : Vec3 ↦ v a)
        (multivariateGaussian (reducedBulkVelocity F) PiMat) :=
      ((IsGaussian.memLp_two_id).integrable one_le_two).eval_piLp a
    rw [hm, integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_multivariateGaussianPDF (reducedBulkVelocity F) PiMat)
      (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top
        (reducedBulkVelocity F) PiMat))] at hid
    simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at hid
    rw [show (fun v : Vec3 ↦ v a * reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v) =
        fun v ↦ reducedMassDensity F * (TauCeti.Probability.multivariateGaussianPDFReal
          (reducedBulkVelocity F) PiMat v * v a) by
      ext v; rw [reducedTargetTr_apply, esbgkGaussianTr_apply]; ring]
    exact hid.const_mul (reducedMassDensity F)
  have hpt : (fun v ↦ v a * reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v) =
      fun v ↦ (1 / τ) * (v a * reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v - v a * F v) := by
    ext v; rw [reducedCollisionOpTr_apply]; ring
  rw [hpt, integral_const_mul, integral_sub hT_mom (hvel a)]
  have hT_eq : ∫ v, v a * reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v =
      reducedMassDensity F * reducedBulkVelocity F a := by
    simp only [reducedTargetTr_apply]
    exact integral_coord_esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F) hcov a
  rw [hT_eq,
    show ∫ v, v a * F v = reducedMassDensity F * reducedBulkVelocity F a by
      rw [reducedBulkVelocity_apply, reducedMomentumDensity_apply, mul_inv_cancel_left₀ hρ],
    sub_self, mul_zero]

/-- Total internal energy conservation of the reduced ES-BGK collision operator:
`∫_v ((1/2)|v - u|² Q_{tr} + Q_{rot} + Q_{vib})(v) dv = 0`. -/
theorem reduced_conservation_total_energy {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {F G H : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hδ : δ ≠ 0) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hρ : reducedMassDensity F ≠ 0) (hPr : Pr ≠ 0)
    (hEvib : 0 < reducedSpecificVibEnergy F H)
    (hEvibRel : 0 < relaxationEnergyVib R T₀ τ Zvib τc
      (reducedTrTemp R F) (reducedVibTemp R T₀ F H))
    (hcov : (relaxationTensorPi R Pr (reducedTrTemp R F)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc
        (reducedTrTemp R F) (reducedRotTemp δ R F G) (reducedVibTemp R T₀ F H))
      (reducedTempTensor F)).PosDef)
    (htrace : (reducedTempTensor F).trace = 3 * R * reducedTrTemp R F)
    (htr : Integrable (fun v ↦ (1 / 2) * ‖v - reducedBulkVelocity F‖ ^ 2 * F v))
    (hG : Integrable G) (hH : Integrable H) :
    ∫ v, ((1 / 2) * ‖v - reducedBulkVelocity F‖ ^ 2 *
        reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc F G H v) = 0 := by
  set ρ := reducedMassDensity F
  set u := reducedBulkVelocity F
  set Ttr := reducedTrTemp R F
  set Trot := reducedRotTemp δ R F G
  set Tvib := reducedVibTemp R T₀ F H
  set TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  set TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
  set TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  set PiMat := relaxationTensorPi R Pr Ttr TtrRel (reducedTempTensor F)
  have hTtr_cov : PiMat.trace = 3 * R * TtrRel := by
    dsimp [PiMat]
    rw [Matrix.trace, Fin.sum_univ_three] at htrace ⊢
    simp only [relaxationTensorPi_apply, Matrix.diag_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte] at htrace ⊢
    field_simp [hPr]
    linear_combination (Pr - 1) * htrace
  have hGtr_int : Integrable (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H) := by
    have ht := integrable_esbgkGaussianTr ρ u hcov
    refine ht.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [reducedTargetTr_apply]
  have hGtr_out : ∀ a b : Fin 3,
      Integrable (fun v ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u PiMat v) :=
    fun a b ↦ by
      have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hcov u
      have hid : MemLp id 2 (multivariateGaussian u PiMat) := IsGaussian.memLp_two_id
      have hab := ((hid.eval_piLp a).sub (memLp_const (u a))).integrable_mul
        ((hid.eval_piLp b).sub (memLp_const (u b)))
      rw [hm, integrable_withDensity_iff
        (TauCeti.Probability.measurable_multivariateGaussianPDF u PiMat)
        (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u PiMat))]
        at hab
      simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hab
      rw [show (fun v : Vec3 ↦ (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u PiMat v) =
          fun v ↦ ρ * ((v a - u a) * (v b - u b) *
            TauCeti.Probability.multivariateGaussianPDFReal u PiMat v) by
        ext v; rw [esbgkGaussianTr_apply]; ring]
      exact hab.const_mul ρ
  have hGtr_kin : Integrable (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 *
      reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v) := by
    have h0 : Integrable (fun v : Vec3 ↦ (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u PiMat v) := by
      rw [show (fun v : Vec3 ↦ (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u PiMat v) = fun v ↦
          (1 / 2) * (((v 0 - u 0) * (v 0 - u 0) * esbgkGaussianTr ρ u PiMat v +
            (v 1 - u 1) * (v 1 - u 1) * esbgkGaussianTr ρ u PiMat v) +
            (v 2 - u 2) * (v 2 - u 2) * esbgkGaussianTr ρ u PiMat v) by
        ext v; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply]; ring]
      exact (((hGtr_out 0 0).add (hGtr_out 1 1)).add (hGtr_out 2 2)).const_mul (1 / 2)
    refine h0.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [reducedTargetTr_apply]
  have hGrot_int : Integrable (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H) := by
    have ht := hGtr_int.const_mul (eRot δ R TrotRel)
    refine ht.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [reducedTargetRot_apply]
  have hGvib_int : Integrable (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H) := by
    have ht := hGtr_int.const_mul (eVib R T₀ TvibRel)
    refine ht.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    rw [reducedTargetVib_apply]
  have hpt : (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 *
        reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc F G H v) =
      fun v ↦ (1 / τ) * (((1 / 2) * ‖v - u‖ ^ 2 *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
        reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
        reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v) -
        ((1 / 2) * ‖v - u‖ ^ 2 * F v + G v + H v)) := by
    ext v
    rw [reducedCollisionOpTr_apply, reducedCollisionOpRot_apply, reducedCollisionOpVib_apply]
    ring
  have hint_target : Integrable (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 *
      reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v) :=
    (hGtr_kin.add hGrot_int).add hGvib_int
  have hint_src : Integrable (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 * F v + G v + H v) :=
    (htr.add hG).add hH
  have h_sum1 : ∫ v, (1 / 2) * ‖v - u‖ ^ 2 *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v =
      (∫ v, (1 / 2) * ‖v - u‖ ^ 2 * reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v) +
        (∫ v, reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v) +
        (∫ v, reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v) := by
    have ha := integral_add hGtr_kin hGrot_int
    have hb := integral_add (hGtr_kin.add hGrot_int) hGvib_int
    simp only [Pi.add_apply] at ha hb
    linarith
  have h_sum2 : ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * F v + G v + H v =
      (∫ v, (1 / 2) * ‖v - u‖ ^ 2 * F v) + (∫ v, G v) + (∫ v, H v) := by
    have ha := integral_add htr hG
    have hb := integral_add (htr.add hG) hH
    simp only [Pi.add_apply] at ha hb
    linarith
  have ht1 : ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v =
      (1 / 2) * ρ * (3 * R * TtrRel) := by
    simp only [reducedTargetTr_apply]
    change ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u PiMat v = _
    rw [integral_kineticEnergy_esbgkGaussianTr ρ u hcov, hTtr_cov]
  have ht2 : ∫ v, reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v =
      eRot δ R TrotRel * ρ := by
    simp only [reducedTargetRot_apply, reducedTargetTr_apply, integral_const_mul]
    change eRot δ R TrotRel * ∫ v, esbgkGaussianTr ρ u PiMat v = _
    rw [integral_esbgkGaussianTr ρ u hcov]
  have ht3 : ∫ v, reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v =
      eVib R T₀ TvibRel * ρ := by
    simp only [reducedTargetVib_apply, reducedTargetTr_apply, integral_const_mul]
    change eVib R T₀ TvibRel * ∫ v, esbgkGaussianTr ρ u PiMat v = _
    rw [integral_esbgkGaussianTr ρ u hcov]
  rw [hpt, integral_const_mul, integral_sub hint_target hint_src, h_sum1, h_sum2, ht1, ht2, ht3]
  have h1 : (1 / 2) * ρ * (3 * R * TtrRel) =
      ρ * relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib := by
    rw [show (1 / 2) * ρ * (3 * R * TtrRel) = ρ * eTr R TtrRel by rw [eTr_apply]; ring]
    dsimp [TtrRel]; rw [relaxationTempTr_apply, eTr_eTrInv hR.ne']
  have h2 : eRot δ R TrotRel * ρ = ρ * relaxationEnergyRot δ R τ Zrot τc Ttr Trot := by
    rw [mul_comm]; dsimp [TrotRel]; rw [relaxationTempRot_apply, eRot_eRotInv hδ hR.ne']
  have h3 : eVib R T₀ TvibRel * ρ = ρ * relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib := by
    rw [mul_comm]; dsimp [TvibRel]; rw [relaxationTempVib_apply, eVib_eVibInv hR hT₀ hEvibRel]
  have hf1 : ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * F v = ρ * eTr R Ttr := by
    rw [show ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * F v = ρ * reducedSpecificTrEnergy F by
      rw [reducedSpecificTrEnergy_apply, mul_inv_cancel_left₀ hρ],
      show reducedSpecificTrEnergy F = eTr R Ttr by
        dsimp [Ttr]; rw [reducedTrTemp_apply, eTr_eTrInv hR.ne']]
  have hf2 : ∫ v, G v = ρ * eRot δ R Trot := by
    rw [show ∫ v, G v = ρ * reducedSpecificRotEnergy F G by
      rw [reducedSpecificRotEnergy_apply, mul_inv_cancel_left₀ hρ],
      show reducedSpecificRotEnergy F G = eRot δ R Trot by
        dsimp [Trot]; rw [reducedRotTemp_apply, eRot_eRotInv hδ hR.ne']]
  have hf3 : ∫ v, H v = ρ * eVib R T₀ Tvib := by
    rw [show ∫ v, H v = ρ * reducedSpecificVibEnergy F H by
      rw [reducedSpecificVibEnergy_apply, mul_inv_cancel_left₀ hρ],
      show reducedSpecificVibEnergy F H = eVib R T₀ Tvib by
        dsimp [Tvib]; rw [reducedVibTemp_apply, eVib_eVibInv hR hT₀ hEvib]]
  rw [h1, h2, h3, hf1, hf2, hf3, ← mul_add, ← mul_add, ← mul_add, ← mul_add,
    relaxationEnergy_sum_eq, sub_self, mul_zero]

/-! ### 2. Reduced Entropy Density, Gradient, and Bregman Divergence (`eq-hFGH`) -/

/-- Velocity integrand `h(F, G, H)` of the reduced entropy functional `ℋ(F, G, H) = ∫_v h(F, G, H)`
(Section 6, Eq. `eq-hFGH`, line 1463):
`h(F, G, H) = F [ (1 + δ/2) log(F / G^{δ / (2 + δ)}) + log(R T₀ F / (R T₀ F + H)) ] +`
`(H / (R T₀)) log(H / (R T₀ F + H))`. -/
def reducedEntropyDensity (δ R T₀ F G H : ℝ) : ℝ :=
  F * ((1 + δ / 2) * Real.log (F / G ^ (δ / (2 + δ))) +
      Real.log (R * T₀ * F / (R * T₀ * F + H))) +
    (H / (R * T₀)) * Real.log (H / (R * T₀ * F + H))

theorem reducedEntropyDensity_def (δ R T₀ F G H : ℝ) :
    reducedEntropyDensity δ R T₀ F G H =
      F * ((1 + δ / 2) * Real.log (F / G ^ (δ / (2 + δ))) +
          Real.log (R * T₀ * F / (R * T₀ * F + H))) +
        (H / (R * T₀)) * Real.log (H / (R * T₀ * F + H)) := by rfl

@[simp, grind =]
theorem reducedEntropyDensity_apply (δ R T₀ F G H : ℝ) :
    reducedEntropyDensity δ R T₀ F G H =
      F * ((1 + δ / 2) * Real.log (F / G ^ (δ / (2 + δ))) +
          Real.log (R * T₀ * F / (R * T₀ * F + H))) +
        (H / (R * T₀)) * Real.log (H / (R * T₀ * F + H)) := by rfl

/-- Reduced Boltzmann entropy functional `ℋ(F, G, H) = ∫_v h(F(v), G(v), H(v)) dv`
(Section 6, line 1461). -/
def reducedEntropy (δ R T₀ : ℝ) (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, reducedEntropyDensity δ R T₀ (F v) (G v) (H v)

@[simp, grind =]
theorem reducedEntropy_apply (δ R T₀ : ℝ) (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedEntropy δ R T₀ F G H = ∫ v, reducedEntropyDensity δ R T₀ (F v) (G v) (H v) := by rfl

/-- Reduced entropy flux vector `⟨v h(F, G, H)⟩_v = ∫_v v h(F(v), G(v), H(v)) dv`
(Eq. `eq-Htheo-reduced`). -/
def reducedEntropyFlux (δ R T₀ : ℝ) (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ ∫ v, v a * reducedEntropyDensity δ R T₀ (F v) (G v) (H v)

@[simp, grind =]
theorem reducedEntropyFlux_apply (δ R T₀ : ℝ) (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin 3) :
    reducedEntropyFlux δ R T₀ F G H a =
      ∫ v, v a * reducedEntropyDensity δ R T₀ (F v) (G v) (H v) := by rfl

/-- Explicit gradient `∇_{(F,G,H)} h(F, G, H) = (∂_F h, ∂_G h, ∂_H h)` of the reduced entropy
density `h(F, G, H)` (Eqs. `eq-hFGH`, `eq-Htheo-reduced`). -/
def reducedEntropyGrad (δ R T₀ F G H : ℝ) : ℝ × ℝ × ℝ :=
  ((1 + δ / 2) * Real.log (F / G ^ (δ / (2 + δ))) +
      Real.log (R * T₀ * F / (R * T₀ * F + H)) + (1 + δ / 2),
    -(δ / 2) * (F / G),
    (1 / (R * T₀)) * Real.log (H / (R * T₀ * F + H)))

@[simp, grind =]
theorem reducedEntropyGrad_apply (δ R T₀ F G H : ℝ) :
    reducedEntropyGrad δ R T₀ F G H =
      ((1 + δ / 2) * Real.log (F / G ^ (δ / (2 + δ))) +
          Real.log (R * T₀ * F / (R * T₀ * F + H)) + (1 + δ / 2),
        -(δ / 2) * (F / G),
        (1 / (R * T₀)) * Real.log (H / (R * T₀ * F + H))) := by rfl

/-- Reduced entropy production functional
`∫_v ∇_{(F,G,H)} h(F, G, H) · Q_{red}(F, G, H) dv` (Eq. `eq-Htheo-reduced`). -/
def reducedEntropyProduction (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v,
    (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 *
        reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 *
        reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 *
        reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc F G H v

@[simp, grind =]
theorem reducedEntropyProduction_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc F G H =
      ∫ v,
        (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 *
            reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 *
            reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 *
            reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc F G H v := by rfl

/-- Exact algebraic relation linking `reducedEntropyDensity δ R T₀ F G H` with the constant-density
internal entropies `s_{rot}(G/F)` and `s_{vib}(H/F)`:
`h(F, G, H) = F log F - (F / R) (s_{rot}(G/F) + s_{vib}(H/F))`. -/
theorem reducedEntropyDensity_eq_internalEntropy {δ R T₀ F G H : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hF : 0 < F) (hG : 0 < G) (hH : 0 < H) :
    reducedEntropyDensity δ R T₀ F G H =
      F * Real.log F - (F / R) * (sRot δ R (G / F) + sVib R T₀ (H / F)) := by
  have hrt_pos : 0 < R * T₀ := mul_pos hR hT₀
  have hden_pos : 0 < R * T₀ * F + H := by positivity
  have hGpow_pos : 0 < G ^ (δ / (2 + δ)) := Real.rpow_pos_of_pos hG _
  have h1 : Real.log (F / G ^ (δ / (2 + δ))) =
      Real.log F - (δ / (2 + δ)) * Real.log G := by
    rw [Real.log_div hF.ne' hGpow_pos.ne', Real.log_rpow hG]
  have h2 : Real.log (R * T₀ * F / (R * T₀ * F + H)) =
      -Real.log (1 + (H / F) / (R * T₀)) := by
    have hq : (1 + (H / F) / (R * T₀)) * (R * T₀ * F / (R * T₀ * F + H)) = 1 := by
      field_simp [hF.ne', hrt_pos.ne', hden_pos.ne']
    have hp1 : 0 < 1 + (H / F) / (R * T₀) := by positivity
    have hp2 : 0 < R * T₀ * F / (R * T₀ * F + H) := div_pos (mul_pos hrt_pos hF) hden_pos
    have hlog := congr_arg Real.log hq
    rw [Real.log_mul hp1.ne' hp2.ne', Real.log_one] at hlog
    linarith
  have h3 : Real.log (H / (R * T₀ * F + H)) =
      -Real.log (1 + R * T₀ / (H / F)) := by
    have hq : (1 + R * T₀ / (H / F)) * (H / (R * T₀ * F + H)) = 1 := by
      field_simp [hF.ne', hH.ne', hden_pos.ne']; ring
    have hp1 : 0 < 1 + R * T₀ / (H / F) := by positivity
    have hp2 : 0 < H / (R * T₀ * F + H) := div_pos hH hden_pos
    have hlog := congr_arg Real.log hq
    rw [Real.log_mul hp1.ne' hp2.ne', Real.log_one] at hlog
    linarith
  have h2d : 2 + δ ≠ 0 := by linarith
  have hlog_gf : Real.log (G / F) = Real.log G - Real.log F := Real.log_div hG.ne' hF.ne'
  have hsub1 : Real.log (1 + H / F / (R * T₀)) =
      Real.log (R * T₀ * F + H) - Real.log (F * R * T₀) := by
    rw [show 1 + H / F / (R * T₀) = (R * T₀ * F + H) / (F * R * T₀) by
        field_simp [hF.ne', hR.ne', hT₀.ne'],
      Real.log_div hden_pos.ne' (mul_pos (mul_pos hF hR) hT₀).ne']
  have hsub2 : Real.log (1 + R * T₀ / (H / F)) =
      Real.log (R * T₀ * F + H) - Real.log H := by
    rw [show 1 + R * T₀ / (H / F) = (R * T₀ * F + H) / H by
        field_simp [hF.ne', hH.ne']; ring,
      Real.log_div hden_pos.ne' hH.ne']
  have hlog_frt : Real.log (F * R * T₀) = Real.log F + Real.log R + Real.log T₀ := by
    rw [Real.log_mul (mul_pos hF hR).ne' hT₀.ne', Real.log_mul hF.ne' hR.ne']
  rw [reducedEntropyDensity_apply, h1, h2, h3, sRot_apply, sVib_apply, hlog_gf, hsub1, hsub2,
    hlog_frt]
  field_simp [hR.ne', hT₀.ne', h2d]
  ring

/-- Partial derivatives of `reducedEntropyDensity` equal `reducedEntropyGrad`:
`HasDerivAt (fun x ↦ h x G H) g.1 F`, `HasDerivAt (fun y ↦ h F y H) g.2.1 G`, and
`HasDerivAt (fun z ↦ h F G z) g.2.2 H`. -/
theorem hasDerivAt_reducedEntropyDensity {δ R T₀ F G H : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hF : 0 < F) (hG : 0 < G) (hH : 0 < H) :
    let g := reducedEntropyGrad δ R T₀ F G H
    HasDerivAt (fun x ↦ reducedEntropyDensity δ R T₀ x G H) g.1 F ∧
      HasDerivAt (fun y ↦ reducedEntropyDensity δ R T₀ F y H) g.2.1 G ∧
      HasDerivAt (fun z ↦ reducedEntropyDensity δ R T₀ F G z) g.2.2 H := by
  have hrt_pos : 0 < R * T₀ := mul_pos hR hT₀
  have hden_pos : 0 < R * T₀ * F + H := by positivity
  have hGpow_pos : 0 < G ^ (δ / (2 + δ)) := Real.rpow_pos_of_pos hG _
  have h2d : 2 + δ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h_f1 : HasDerivAt (fun x ↦ x / G ^ (δ / (2 + δ))) (1 / G ^ (δ / (2 + δ))) F := by
      simpa using (hasDerivAt_id F).div_const (G ^ (δ / (2 + δ)))
    have h_l1 : HasDerivAt (fun x ↦ Real.log (x / G ^ (δ / (2 + δ)))) (1 / F) F := by
      refine (h_f1.log (div_pos hF hGpow_pos).ne').congr_deriv ?_
      field_simp [hF.ne', hGpow_pos.ne']
    have h_q1 : HasDerivAt (fun x ↦ R * T₀ * x / (R * T₀ * x + H))
        (R * T₀ * H / (R * T₀ * F + H) ^ 2) F := by
      have hn : HasDerivAt (fun x ↦ R * T₀ * x) (R * T₀) F := by
        simpa using (hasDerivAt_id F).const_mul (R * T₀)
      have hd : HasDerivAt (fun x ↦ R * T₀ * x + H) (R * T₀) F := hn.add_const H
      refine (hn.div hd hden_pos.ne').congr_deriv ?_
      ring
    have h_l2 : HasDerivAt (fun x ↦ Real.log (R * T₀ * x / (R * T₀ * x + H)))
        (H / (F * (R * T₀ * F + H))) F := by
      refine (h_q1.log (div_pos (mul_pos hrt_pos hF) hden_pos).ne').congr_deriv ?_
      field_simp [hR.ne', hT₀.ne', hF.ne', hden_pos.ne']
    have h_q2 : HasDerivAt (fun x ↦ H / (R * T₀ * x + H))
        (-(H * (R * T₀)) / (R * T₀ * F + H) ^ 2) F := by
      have hd : HasDerivAt (fun x ↦ R * T₀ * x + H) (R * T₀) F := by
        simpa using ((hasDerivAt_id F).const_mul (R * T₀)).add_const H
      refine ((hasDerivAt_const F H).div hd hden_pos.ne').congr_deriv ?_
      ring
    have h_l3 : HasDerivAt (fun x ↦ Real.log (H / (R * T₀ * x + H)))
        (-(R * T₀) / (R * T₀ * F + H)) F := by
      refine (h_q2.log (div_pos hH hden_pos).ne').congr_deriv ?_
      field_simp [hH.ne', hden_pos.ne']
    have h_inner := (h_l1.const_mul (1 + δ / 2)).add h_l2
    have h_term1 := (hasDerivAt_id F).mul h_inner
    have h_term2 := h_l3.const_mul (H / (R * T₀))
    refine ((h_term1.add h_term2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [reducedEntropyGrad_apply]
    dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
    field_simp [hR.ne', hT₀.ne', hF.ne', hden_pos.ne']
    ring
  · have h_rpow : HasDerivAt (fun y ↦ y ^ (δ / (2 + δ)))
        ((δ / (2 + δ)) * G ^ (δ / (2 + δ) - 1)) G :=
      Real.hasDerivAt_rpow_const (Or.inl hG.ne')
    have h_div : HasDerivAt (fun y ↦ F / y ^ (δ / (2 + δ)))
        (-(F * ((δ / (2 + δ)) * G ^ (δ / (2 + δ) - 1))) / (G ^ (δ / (2 + δ))) ^ 2) G := by
      convert (hasDerivAt_const G F).div h_rpow hGpow_pos.ne' using 1
      ring
    have h_log : HasDerivAt (fun y ↦ Real.log (F / y ^ (δ / (2 + δ))))
        (-(δ / (2 + δ)) / G) G := by
      refine (h_div.log (div_pos hF hGpow_pos).ne').congr_deriv ?_
      have hgp : G ^ (δ / (2 + δ)) = G * G ^ (δ / (2 + δ) - 1) := by
        conv_rhs => arg 1; rw [← Real.rpow_one G]
        rw [← Real.rpow_add hG]; congr 1; ring
      rw [hgp]
      field_simp [hF.ne', hG.ne', (Real.rpow_pos_of_pos hG (δ / (2 + δ) - 1)).ne']
    have h_t := ((h_log.const_mul (1 + δ / 2)).add_const
      (Real.log (R * T₀ * F / (R * T₀ * F + H)))).const_mul F |>.add_const
      ((H / (R * T₀)) * Real.log (H / (R * T₀ * F + H)))
    refine (h_t.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [reducedEntropyGrad_apply]
    dsimp only
    field_simp [h2d, hG.ne']
  · have h_q1 : HasDerivAt (fun z ↦ R * T₀ * F / (R * T₀ * F + z))
        (-(R * T₀ * F) / (R * T₀ * F + H) ^ 2) H := by
      have hd : HasDerivAt (fun z ↦ R * T₀ * F + z) 1 H := (hasDerivAt_id H).const_add (R * T₀ * F)
      refine ((hasDerivAt_const H (R * T₀ * F)).div hd hden_pos.ne').congr_deriv ?_; ring
    have h_l1 : HasDerivAt (fun z ↦ Real.log (R * T₀ * F / (R * T₀ * F + z)))
        (-1 / (R * T₀ * F + H)) H := by
      refine (h_q1.log (div_pos (mul_pos hrt_pos hF) hden_pos).ne').congr_deriv ?_
      field_simp [hR.ne', hT₀.ne', hF.ne', hden_pos.ne']
    have h_q2 : HasDerivAt (fun z ↦ z / (R * T₀ * F + z))
        (R * T₀ * F / (R * T₀ * F + H) ^ 2) H := by
      have hd : HasDerivAt (fun z ↦ R * T₀ * F + z) 1 H := (hasDerivAt_id H).const_add (R * T₀ * F)
      refine ((hasDerivAt_id H).div hd hden_pos.ne').congr_deriv ?_
      dsimp only [id_eq]; ring
    have h_l2 : HasDerivAt (fun z ↦ Real.log (z / (R * T₀ * F + z)))
        (R * T₀ * F / (H * (R * T₀ * F + H))) H := by
      refine (h_q2.log (div_pos hH hden_pos).ne').congr_deriv ?_
      field_simp [hH.ne', hden_pos.ne']
    have h_hz : HasDerivAt (fun z ↦ z / (R * T₀)) (1 / (R * T₀)) H := by
      simpa using (hasDerivAt_id H).div_const (R * T₀)
    have h_t1 := (h_l1.const_add ((1 + δ / 2) * Real.log (F / G ^ (δ / (2 + δ))))).const_mul F
    have h_t2 := h_hz.mul h_l2
    refine ((h_t1.add h_t2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    rw [reducedEntropyGrad_apply]
    dsimp only
    field_simp [hR.ne', hT₀.ne', hH.ne', hden_pos.ne']
    ring

/-- Reduced entropy Bregman divergence non-negativity and strict equilibrium identity:
`h(F', G', H') - h(F, G, H) - ∇h(F, G, H) · (F' - F, G' - G, H' - H) ≥ 0`, with equality iff
`F = F' ∧ G = G' ∧ H = H'` for positive triples `(F, G, H)` and `(F', G', H')`
(Eqs. `eq-hFGH`, `eq-Htheo-reduced`). -/
theorem reducedEntropyDensity_bregman_nonneg {δ R T₀ F G H F' G' H' : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hF : 0 < F) (hG : 0 < G) (hH : 0 < H)
    (hF' : 0 < F') (hG' : 0 < G') (hH' : 0 < H') :
    let grad := reducedEntropyGrad δ R T₀ F G H
    let breg := reducedEntropyDensity δ R T₀ F' G' H' - reducedEntropyDensity δ R T₀ F G H -
      (grad.1 * (F' - F) + grad.2.1 * (G' - G) + grad.2.2 * (H' - H))
    0 ≤ breg ∧ (breg = 0 ↔ F = F' ∧ G = G' ∧ H = H') := by
  intro grad breg
  have h2d : 2 + δ ≠ 0 := by linarith
  have hrt : 0 < R * T₀ := mul_pos hR hT₀
  have hden : 0 < R * T₀ * F + H := by positivity
  have hden' : 0 < R * T₀ * F' + H' := by positivity
  have hGpow : 0 < G ^ (δ / (2 + δ)) := Real.rpow_pos_of_pos hG _
  have hGpow' : 0 < G' ^ (δ / (2 + δ)) := Real.rpow_pos_of_pos hG' _
  set x := F / F'
  set u := (F * G') / (F' * G)
  set p := (R * T₀ * F) / (R * T₀ * F + H)
  set q := H / (R * T₀ * F + H)
  set p' := (R * T₀ * F') / (R * T₀ * F' + H')
  set q' := H' / (R * T₀ * F' + H')
  have hx : 0 < x := div_pos hF hF'
  have hu : 0 < u := div_pos (mul_pos hF hG') (mul_pos hF' hG)
  have hp : 0 < p := div_pos (mul_pos hrt hF) hden
  have hq : 0 < q := div_pos hH hden
  have hp' : 0 < p' := div_pos (mul_pos hrt hF') hden'
  have hq' : 0 < q' := div_pos hH' hden'
  have hpq' : p' + q' = 1 := by
    dsimp [p', q']; field_simp [hden'.ne']
  have hT1 : Real.log (F' / G' ^ (δ / (2 + δ))) - Real.log (F / G ^ (δ / (2 + δ))) =
      -((1 : ℝ) / (1 + δ / 2)) * Real.log x - (δ / (2 + δ)) * Real.log u := by
    rw [Real.log_div hF'.ne' hGpow'.ne', Real.log_div hF.ne' hGpow.ne',
      Real.log_rpow hG', Real.log_rpow hG,
      show x = F / F' from rfl, Real.log_div hF.ne' hF'.ne',
      show u = (F * G') / (F' * G) from rfl,
      Real.log_div (mul_pos hF hG').ne' (mul_pos hF' hG).ne',
      Real.log_mul hF.ne' hG'.ne', Real.log_mul hF'.ne' hG.ne']
    field_simp [h2d]; ring
  have hbreg_id : breg =
      F' * (x - 1 - Real.log x) +
        (δ / 2) * F' * (u - 1 - Real.log u) +
        (R * T₀ * F' + H') / (R * T₀) * (p' * Real.log (p' / p) + q' * Real.log (q' / q)) := by
    dsimp only [breg, grad]
    rw [reducedEntropyDensity_apply, reducedEntropyDensity_apply, reducedEntropyGrad_apply]
    have hlog_p : Real.log p' - Real.log p = Real.log (p' / p) := (Real.log_div hp'.ne' hp.ne').symm
    have hlog_q : Real.log q' - Real.log q = Real.log (q' / q) := (Real.log_div hq'.ne' hq.ne').symm
    have hlin : F' * ((1 + δ / 2) * Real.log (F' / G' ^ (δ / (2 + δ))) +
        Real.log (R * T₀ * F' / (R * T₀ * F' + H'))) +
        (H' / (R * T₀)) * Real.log (H' / (R * T₀ * F' + H')) -
      (F * ((1 + δ / 2) * Real.log (F / G ^ (δ / (2 + δ))) +
        Real.log (R * T₀ * F / (R * T₀ * F + H))) +
        (H / (R * T₀)) * Real.log (H / (R * T₀ * F + H))) -
      (((1 + δ / 2) * Real.log (F / G ^ (δ / (2 + δ))) +
        Real.log (R * T₀ * F / (R * T₀ * F + H)) + (1 + δ / 2)) * (F' - F) +
        (-(δ / 2) * (F / G)) * (G' - G) +
        ((1 / (R * T₀)) * Real.log (H / (R * T₀ * F + H))) * (H' - H)) =
      F' * (1 + δ / 2) * (Real.log (F' / G' ^ (δ / (2 + δ))) -
          Real.log (F / G ^ (δ / (2 + δ)))) +
        F' * (Real.log p' - Real.log p) + (H' / (R * T₀)) * (Real.log q' - Real.log q) -
        (1 + δ / 2) * (F' - F) + (δ / 2) * (F / G) * (G' - G) := by
      dsimp [p, q, p', q']; ring
    rw [hlin, hT1, hlog_p, hlog_q]
    have hx_val : F' * x = F := by dsimp [x]; field_simp [hF'.ne']
    have hu_val : F' * u = F * G' / G := by dsimp [u]; field_simp [hF'.ne', hG.ne']
    have hp_val : (R * T₀ * F' + H') / (R * T₀) * p' = F' := by
      dsimp [p']; field_simp [hrt.ne', hden'.ne']
    have hq_val : (R * T₀ * F' + H') / (R * T₀) * q' = H' / (R * T₀) := by
      dsimp [q']; field_simp [hrt.ne', hden'.ne']
    have h1d : (1 + δ / 2) * ((1 : ℝ) / (1 + δ / 2)) = 1 := by
      field_simp [show (1 + δ / 2 : ℝ) ≠ 0 by linarith]
    have h2ds : (1 + δ / 2) * (δ / (2 + δ)) = δ / 2 := by field_simp [h2d]
    calc
      F' * (1 + δ / 2) * (-((1 : ℝ) / (1 + δ / 2)) * Real.log x - (δ / (2 + δ)) * Real.log u) +
          F' * Real.log (p' / p) + (H' / (R * T₀)) * Real.log (q' / q) -
          (1 + δ / 2) * (F' - F) + (δ / 2) * (F / G) * (G' - G)
        = -F' * Real.log x - (δ / 2) * F' * Real.log u -
            (F' - F) + (δ / 2) * (F * G' / G - F') +
            F' * Real.log (p' / p) + (H' / (R * T₀)) * Real.log (q' / q) := by
          have hmul1 : F' * (1 + δ / 2) * (-((1 : ℝ) / (1 + δ / 2)) * Real.log x -
              (δ / (2 + δ)) * Real.log u) =
              -F' * Real.log x - (δ / 2) * F' * Real.log u := by
            calc
              F' * (1 + δ / 2) * (-((1 : ℝ) / (1 + δ / 2)) * Real.log x -
                  (δ / (2 + δ)) * Real.log u)
                = -F' * ((1 + δ / 2) * ((1 : ℝ) / (1 + δ / 2))) * Real.log x -
                    F' * ((1 + δ / 2) * (δ / (2 + δ))) * Real.log u := by ring
              _ = -F' * Real.log x - (δ / 2) * F' * Real.log u := by rw [h1d, h2ds]; ring
          rw [hmul1]
          field_simp [hG.ne']; ring
      _ = F' * (x - 1 - Real.log x) + (δ / 2) * F' * (u - 1 - Real.log u) +
            (R * T₀ * F' + H') / (R * T₀) *
              (p' * Real.log (p' / p) + q' * Real.log (q' / q)) := by
          rw [mul_add ((R * T₀ * F' + H') / (R * T₀)), ← mul_assoc, hp_val, ← mul_assoc, hq_val]
          have hA : F' * (x - 1 - Real.log x) = F - F' - F' * Real.log x := by
            rw [mul_sub, mul_sub, hx_val, mul_one]
          have hB : (δ / 2) * F' * (u - 1 - Real.log u) =
              (δ / 2) * (F * G' / G - F') - (δ / 2) * F' * Real.log u := by
            calc
              (δ / 2) * F' * (u - 1 - Real.log u)
                = (δ / 2) * (F' * u - F') - (δ / 2) * F' * Real.log u := by ring
              _ = (δ / 2) * (F * G' / G - F') - (δ / 2) * F' * Real.log u := by rw [hu_val]
          rw [hA, hB]; ring
  have hkl_x : 0 ≤ x - 1 - Real.log x := sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)
  have hkl_u : 0 ≤ u - 1 - Real.log u := sub_nonneg.mpr (Real.log_le_sub_one_of_pos hu)
  have hkl_x_eq : x - 1 - Real.log x = 0 ↔ x = 1 := by
    rw [sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.log_one, sub_self]⟩
    by_contra hne
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    rw [h, Real.exp_log hx] at hlt; linarith
  have hkl_u_eq : u - 1 - Real.log u = 0 ↔ u = 1 := by
    rw [sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.log_one, sub_self]⟩
    by_contra hne
    have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    rw [h, Real.exp_log hu] at hlt; linarith
  have hkl_pq_eq : p' * Real.log (p' / p) + q' * Real.log (q' / q) =
      p' * ((p / p' - 1) - Real.log (p / p')) + q' * ((q / q' - 1) - Real.log (q / q')) := by
    have h1 : Real.log (p' / p) = -Real.log (p / p') := by
      rw [Real.log_div hp'.ne' hp.ne', Real.log_div hp.ne' hp'.ne']; ring
    have h2 : Real.log (q' / q) = -Real.log (q / q') := by
      rw [Real.log_div hq'.ne' hq.ne', Real.log_div hq.ne' hq'.ne']; ring
    have hpq : p + q = 1 := by dsimp [p, q]; field_simp [hden.ne']
    have hp_val : p' * (p / p' - 1) + q' * (q / q' - 1) = 0 := by
      have hp1 : p' * (p / p') = p := by field_simp [hp'.ne']
      have hq1 : q' * (q / q') = q := by field_simp [hq'.ne']
      calc
        p' * (p / p' - 1) + q' * (q / q' - 1) = p' * (p / p') + q' * (q / q') - (p' + q') := by
          ring
        _ = (p + q) - (p' + q') := by rw [hp1, hq1]
        _ = 0 := by rw [hpq, hpq', sub_self]
    rw [h1, h2]
    linarith
  have hpp' : 0 < p / p' := div_pos hp hp'
  have hqq' : 0 < q / q' := div_pos hq hq'
  have hkl_p : 0 ≤ (p / p' - 1) - Real.log (p / p') :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos hpp')
  have hkl_q : 0 ≤ (q / q' - 1) - Real.log (q / q') :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos hqq')
  have hkl_pq_nonneg : 0 ≤ p' * Real.log (p' / p) + q' * Real.log (q' / q) := by
    rw [hkl_pq_eq]
    exact add_nonneg (mul_nonneg hp'.le hkl_p) (mul_nonneg hq'.le hkl_q)
  have hcoeff1 : 0 < F' := hF'
  have hcoeff2 : 0 < (δ / 2) * F' := by positivity
  have hcoeff3 : 0 < (R * T₀ * F' + H') / (R * T₀) := div_pos hden' hrt
  refine ⟨?_, ?_⟩
  · rw [hbreg_id]
    exact add_nonneg (add_nonneg (mul_nonneg hcoeff1.le hkl_x) (mul_nonneg hcoeff2.le hkl_u))
      (mul_nonneg hcoeff3.le hkl_pq_nonneg)
  · rw [hbreg_id]
    refine ⟨fun hzero ↦ ?_, ?_⟩
    · have ht1 : F' * (x - 1 - Real.log x) = 0 := by
        have ha := mul_nonneg hcoeff2.le hkl_u
        have hb := mul_nonneg hcoeff3.le hkl_pq_nonneg
        have hc := mul_nonneg hcoeff1.le hkl_x
        linarith
      have ht2 : (δ / 2) * F' * (u - 1 - Real.log u) = 0 := by
        have ha := mul_nonneg hcoeff1.le hkl_x
        have hb := mul_nonneg hcoeff3.le hkl_pq_nonneg
        have hc := mul_nonneg hcoeff2.le hkl_u
        linarith
      have ht3 : (R * T₀ * F' + H') / (R * T₀) *
          (p' * Real.log (p' / p) + q' * Real.log (q' / q)) = 0 := by
        have ha := mul_nonneg hcoeff1.le hkl_x
        have hb := mul_nonneg hcoeff2.le hkl_u
        have hc := mul_nonneg hcoeff3.le hkl_pq_nonneg
        linarith
      have hx1 : x = 1 := hkl_x_eq.mp ((mul_eq_zero.mp ht1).resolve_left hcoeff1.ne')
      have hu1 : u = 1 := hkl_u_eq.mp ((mul_eq_zero.mp ht2).resolve_left hcoeff2.ne')
      have hpq0 : p' * ((p / p' - 1) - Real.log (p / p')) +
          q' * ((q / q' - 1) - Real.log (q / q')) = 0 := by
        rw [← hkl_pq_eq]
        exact (mul_eq_zero.mp ht3).resolve_left hcoeff3.ne'
      have hp0 : (p / p' - 1) - Real.log (p / p') = 0 := by
        have ha := mul_nonneg hq'.le hkl_q
        have hb := mul_nonneg hp'.le hkl_p
        exact (mul_eq_zero.mp (by linarith)).resolve_left hp'.ne'
      have hp1 : p / p' = 1 := by
        rw [sub_eq_zero] at hp0
        by_contra hne
        have hlt := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
        rw [hp0, Real.exp_log hpp'] at hlt; linarith
      have hFF' : F = F' := (div_eq_one_iff_eq hF'.ne').mp hx1
      have hGG' : G = G' := by
        have hmul : F * G' = F' * G := (div_eq_one_iff_eq (mul_pos hF' hG).ne').mp hu1
        rw [hFF'] at hmul
        exact (mul_left_cancel₀ hF'.ne' hmul).symm
      have hHH' : H = H' := by
        have hpeq : p = p' := (div_eq_one_iff_eq hp'.ne').mp hp1
        dsimp [p, p'] at hpeq
        rw [hFF'] at hpeq
        have hden_eq : R * T₀ * F' + H = R * T₀ * F' + H' := by
          have hinv := congr_arg (fun t ↦ (R * T₀ * F') / t) hpeq
          have hr1 : R * T₀ * F' / (R * T₀ * F' / (R * T₀ * F' + H)) = R * T₀ * F' + H := by
            field_simp [hR.ne', hT₀.ne', hF'.ne', (by positivity : R * T₀ * F' + H ≠ 0)]
          have hr2 : R * T₀ * F' / (R * T₀ * F' / (R * T₀ * F' + H')) = R * T₀ * F' + H' := by
            field_simp [hR.ne', hT₀.ne', hF'.ne', hden'.ne']
          linarith
        linarith
      exact ⟨hFF', hGG', hHH'⟩
    · rintro ⟨rfl, rfl, rfl⟩
      have hx1 : x = 1 := div_self hF.ne'
      have hu1 : u = 1 := div_self (mul_pos hF hG).ne'
      have hp1 : p' / p = 1 := div_self hp.ne'
      have hq1 : q' / q = 1 := div_self hq.ne'
      rw [hx1, hu1, hp1, hq1, Real.log_one]
      ring

/-- Joint Fréchet derivative `HasFDerivAt` of `reducedEntropyDensity` at any positive triple
`(F, G, H)`, with components `reducedEntropyGrad δ R T₀ F G H`. -/
theorem hasFDerivAt_reducedEntropyDensity {δ R T₀ F G H : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hF : 0 < F) (hG : 0 < G) (hH : 0 < H) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ reducedEntropyDensity δ R T₀ p.1 p.2.1 p.2.2)
      ((reducedEntropyGrad δ R T₀ F G H).1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (reducedEntropyGrad δ R T₀ F G H).2.1 •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        (reducedEntropyGrad δ R T₀ F G H).2.2 •
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
      (F, G, H) := by
  have h2d : 2 + δ ≠ 0 := by linarith
  have hrt : 0 < R * T₀ := mul_pos hR hT₀
  have hden : 0 < R * T₀ * F + H := by positivity
  have hGpow : 0 < G ^ (δ / (2 + δ)) := Real.rpow_pos_of_pos hG _
  let L₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let L₃ : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have d₁ : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.1) L₁ (F, G, H) := L₁.hasFDerivAt
  have d₂ : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.1) L₂ (F, G, H) := L₂.hasFDerivAt
  have d₃ : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ p.2.2) L₃ (F, G, H) := L₃.hasFDerivAt
  have d_logF : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) (F⁻¹ • L₁) (F, G, H) :=
    ((Real.hasDerivAt_log hF.ne').comp_hasFDerivAt (F, G, H) d₁).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have d_logG : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.2.1) (G⁻¹ • L₂) (F, G, H) :=
    ((Real.hasDerivAt_log hG.ne').comp_hasFDerivAt (F, G, H) d₂).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have d_logH : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log p.2.2) (H⁻¹ • L₃) (F, G, H) :=
    ((Real.hasDerivAt_log hH.ne').comp_hasFDerivAt (F, G, H) d₃).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have d_den : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ R * T₀ * p.1 + p.2.2)
      ((R * T₀) • L₁ + L₃) (F, G, H) := (d₁.const_mul (R * T₀)).add d₃
  have d_logDen : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ Real.log (R * T₀ * p.1 + p.2.2))
      ((R * T₀ * F + H)⁻¹ • ((R * T₀) • L₁ + L₃)) (F, G, H) :=
    ((Real.hasDerivAt_log hden.ne').comp_hasFDerivAt (F, G, H) d_den).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have d_t1 := d₁.mul ((d_logF.const_mul (1 + δ / 2)).sub (d_logG.const_mul (δ / 2)))
  have d_t2 := d₁.mul ((d_logF.const_add (Real.log (R * T₀))).sub d_logDen)
  have d_t3 := (d₃.const_mul (R * T₀)⁻¹).mul (d_logH.sub d_logDen)
  have hsum := (d_t1.add d_t2).add d_t3
  refine (hsum.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · have hopen : IsOpen {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2} :=
      (isOpen_Ioi.preimage continuous_fst).inter
        ((isOpen_Ioi.preimage (continuous_fst.comp continuous_snd)).inter
          (isOpen_Ioi.preimage (continuous_snd.comp continuous_snd)))
    filter_upwards [hopen.mem_nhds ⟨hF, hG, hH⟩] with p ⟨hp1, hp2, hp3⟩
    have hpg : 0 < p.2.1 ^ (δ / (2 + δ)) := Real.rpow_pos_of_pos hp2 _
    have hpd : 0 < R * T₀ * p.1 + p.2.2 := by positivity
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [reducedEntropyDensity_apply, Real.log_div hp1.ne' hpg.ne', Real.log_rpow hp2,
      Real.log_div (mul_pos hrt hp1).ne' hpd.ne', Real.log_mul hrt.ne' hp1.ne',
      Real.log_div hp3.ne' hpd.ne']
    have h12 : (1 + δ / 2) * (δ / (2 + δ)) = δ / 2 := by field_simp [h2d]
    rw [div_eq_mul_inv p.2.2 (R * T₀)]
    calc
      p.1 * ((1 + δ / 2) * (Real.log p.1 - (δ / (2 + δ)) * Real.log p.2.1) +
          (Real.log (R * T₀) + Real.log p.1 - Real.log (R * T₀ * p.1 + p.2.2))) +
          p.2.2 * (R * T₀)⁻¹ * (Real.log p.2.2 - Real.log (R * T₀ * p.1 + p.2.2))
        = p.1 * ((1 + δ / 2) * Real.log p.1 -
            ((1 + δ / 2) * (δ / (2 + δ))) * Real.log p.2.1) +
            p.1 * (Real.log (R * T₀) + Real.log p.1 - Real.log (R * T₀ * p.1 + p.2.2)) +
            (R * T₀)⁻¹ * p.2.2 * (Real.log p.2.2 - Real.log (R * T₀ * p.1 + p.2.2)) := by
          ring
      _ = p.1 * ((1 + δ / 2) * Real.log p.1 - (δ / 2) * Real.log p.2.1) +
            p.1 * (Real.log (R * T₀) + Real.log p.1 - Real.log (R * T₀ * p.1 + p.2.2)) +
            (R * T₀)⁻¹ * p.2.2 * (Real.log p.2.2 - Real.log (R * T₀ * p.1 + p.2.2)) := by
          rw [h12]
  · refine ContinuousLinearMap.ext fun (x, y, z) ↦ ?_
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', Function.comp_apply,
      smul_eq_mul, L₁, L₂, L₃, reducedEntropyGrad_apply, Pi.sub_apply]
    rw [Real.log_div hF.ne' hGpow.ne', Real.log_rpow hG,
      Real.log_div (mul_pos hrt hF).ne' hden.ne', Real.log_mul hrt.ne' hF.ne',
      Real.log_div hH.ne' hden.ne']
    field_simp [hR.ne', hT₀.ne', hF.ne', hG.ne', hH.ne', h2d, hden.ne']
    ring

end Papers.arxiv_2202_10906
