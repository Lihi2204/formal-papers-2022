module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Huang, Yihong Chen, Wen-An Yong
   (Huang Qian, Chen Yihong, Yong Wen-An), "Discrete-velocity-direction models of BGK-type with
   minimum entropy: I. Basic idea", arXiv:2206.00572 (v1), https://arxiv.org/abs/2206.00572,
   DOI: https://doi.org/10.1007/s10915-023-02211-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_00572.ContinuousBGK
public import Papers.arxiv_2206_00572.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import PaperLib.Analysis.KineticTransport.GaussianMoments
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Planar Flows and Reduced Distribution Functions (Remark 2.4)

This module formalizes Remark 2.4 of Qian Huang, Yihong Chen, and Wen-An Yong,
*Discrete-velocity-direction models of BGK-type with minimum entropy: I. Basic idea*
(`arXiv:2206.00572v1`), under standard Lean axioms:

* `planarLift3D` and `integral_eq_integral_planarLift3D`: orthogonal `(ξ_x, ξ_y) × ξ_z` lift
  and volume-preserving Fubini integration over `ℝ³`.
* `chuReducedPair`, `chuReducedPair_moment_reduction`, `chuReducedPair_globalMaxwellian`, and
  `chuReducedPair_bgkCollision`: Chu (1965) reduced pair `(g, h) = ∫ (1, ξ_z²) f dξ_z`,
  recovering 2D mass/momentum/energy moments, 2D Maxwellian equilibrium `(M₂, θ M₂)` when
  `U 2 = 0`, and coupled 2D BGK relaxation terms.
* `sharipovReducedPair`, `sharipovReducedPair_planarConst`, `sharipovReducedPair_smul`,
  `sharipovReducedPair_add`, `sharipovReducedPair_moment_reduction`,
  `sharipovReducedPair_globalMaxwellian`, and `sharipovReducedPair_bgkCollision`: Sharipov (2015)
  reduced pair `(g, h) = π⁻¹/² ∫ (e^{-ξ_z²}, (ξ_z² - 1/2) e^{-ξ_z²}) f dξ_z`, exact 2D moment
  recovery, planar Maxwellian evaluation, and coupled 2D BGK collision source.
-/

public section

namespace Papers.arxiv_2206_00572

open MeasureTheory ProbabilityTheory
open scoped NNReal

private lemma integral_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ x : ℝ, x ^ 2 * gaussianPDFReal μ v x) = μ ^ 2 + (v : ℝ) := by
  have h1 : (∫ x : ℝ, x ^ 2 * gaussianPDFReal μ v x) = ∫ x : ℝ, gaussianPDFReal μ v x • x ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [h1, ← integral_gaussianReal_eq_integral_smul hv, TauCeti.Probability.integral_sq_gaussianReal,
    add_comm]

/-- Lift `(ξ2, ξz) ∈ ℝ² × ℝ` to `(ξ2 0, ξ2 1, ξz) ∈ ℝ³` for planar-flow reduced distributions. -/
noncomputable def planarLift3D (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (Fin.snoc ξ2 ξz)

theorem planarLift3D_def :
    planarLift3D = fun (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) ↦
      WithLp.toLp 2 (Fin.snoc ξ2 ξz) := by rfl

@[simp, grind =]
theorem planarLift3D_apply (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    planarLift3D ξ2 ξz = WithLp.toLp 2 (Fin.snoc ξ2 ξz) := by rfl

theorem planarLift3D_coord0 (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    planarLift3D ξ2 ξz 0 = ξ2 0 := by
  rw [planarLift3D_apply, WithLp.ofLp_toLp]; rfl

theorem planarLift3D_coord1 (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    planarLift3D ξ2 ξz 1 = ξ2 1 := by
  rw [planarLift3D_apply, WithLp.ofLp_toLp]; rfl

theorem planarLift3D_coord2 (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    planarLift3D ξ2 ξz 2 = ξz := by
  rw [planarLift3D_apply, WithLp.ofLp_toLp]; rfl

private lemma norm_sq_planarLift3D_sub {U : EuclideanSpace ℝ (Fin 3)} (hU2 : U 2 = 0)
    (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    ‖planarLift3D ξ2 ξz - U‖ ^ 2 =
      ‖ξ2 - dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U‖ ^ 2 + ξz ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [PiLp.sub_apply]
  rw [planarLift3D_coord0, planarLift3D_coord1, planarLift3D_coord2]
  simp [dvdmSpatialProj_apply, hU2]

private lemma globalMaxwellian_planarLift3D {ρ θ : ℝ} (hθ : 0 < θ)
    {U : EuclideanSpace ℝ (Fin 3)} (hU2 : U 2 = 0) (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz) =
      MeasureTheory.globalMaxwellian (d := 2) ρ
        (dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U) θ ξ2 *
        gaussianPDFReal 0 θ.toNNReal ξz := by
  have hpi : (0 : ℝ) < 2 * Real.pi * θ := by positivity
  rw [MeasureTheory.globalMaxwellian_apply, MeasureTheory.globalMaxwellian_apply,
    gaussianPDFReal_def, Real.coe_toNNReal θ hθ.le]
  dsimp only
  rw [sub_zero]
  have hnorm3 : ‖planarLift3D ξ2 ξz - U‖ ^ 2 =
      ‖ξ2 - dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U‖ ^ 2 + ξz ^ 2 :=
    norm_sq_planarLift3D_sub hU2 ξ2 ξz
  have hrpow : (2 * Real.pi * θ) ^ (-((3 : ℕ) : ℝ) / 2) =
      (2 * Real.pi * θ) ^ (-((2 : ℕ) : ℝ) / 2) * (√(2 * Real.pi * θ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpi.le, ← Real.rpow_add hpi]
    congr 1; norm_num
  rw [hnorm3, neg_add, add_div, Real.exp_add, hrpow]
  ring

private lemma sharipov_gaussian_factor {ρ θ : ℝ} (hθ : 0 < θ)
    {U : EuclideanSpace ℝ (Fin 3)} (hU2 : U 2 = 0) (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    let s : ℝ := θ / (1 + 2 * θ)
    Real.exp (-ξz ^ 2) * MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz) =
      ((1 + 2 * θ) ^ (-(1 / 2 : ℝ)) *
        MeasureTheory.globalMaxwellian (d := 2) ρ
          (dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U) θ ξ2) *
        gaussianPDFReal 0 s.toNNReal ξz := by
  intro s
  have h1θ_pos : 0 < 1 + 2 * θ := by linarith
  have hs_pos : 0 < s := div_pos hθ h1θ_pos
  let M2 := MeasureTheory.globalMaxwellian (d := 2) ρ
    (dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U) θ ξ2
  have hM3 : MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz) =
      M2 * gaussianPDFReal 0 θ.toNNReal ξz :=
    globalMaxwellian_planarLift3D hθ hU2 ξ2 ξz
  rw [hM3, gaussianPDFReal_def, gaussianPDFReal_def,
    Real.coe_toNNReal θ hθ.le, Real.coe_toNNReal s hs_pos.le]
  dsimp only
  rw [sub_zero]
  have hexp : Real.exp (-ξz ^ 2) * Real.exp (-ξz ^ 2 / (2 * θ)) =
      Real.exp (-ξz ^ 2 / (2 * s)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [s]
    have hθ_ne : θ ≠ 0 := hθ.ne'
    have h1_ne : 1 + 2 * θ ≠ 0 := h1θ_pos.ne'
    field_simp
    ring
  have hnorm : (√(2 * Real.pi * θ))⁻¹ =
      (1 + 2 * θ) ^ (-(1 / 2 : ℝ)) * (√(2 * Real.pi * s))⁻¹ := by
    have h2pis_nonneg : 0 ≤ 2 * Real.pi * s := by positivity
    have hprod : 2 * Real.pi * θ = (1 + 2 * θ) * (2 * Real.pi * s) := by
      dsimp only [s]
      have h1_ne : 1 + 2 * θ ≠ 0 := h1θ_pos.ne'
      field_simp
    rw [hprod, Real.sqrt_mul h1θ_pos.le, mul_inv, Real.rpow_neg h1θ_pos.le,
      ← Real.sqrt_eq_rpow]
  calc Real.exp (-ξz ^ 2) * (M2 * ((√(2 * Real.pi * θ))⁻¹ * Real.exp (-ξz ^ 2 / (2 * θ))))
      = M2 * (√(2 * Real.pi * θ))⁻¹ * (Real.exp (-ξz ^ 2) * Real.exp (-ξz ^ 2 / (2 * θ))) := by
        ring
    _ = M2 * ((1 + 2 * θ) ^ (-(1 / 2 : ℝ)) * (√(2 * Real.pi * s))⁻¹) *
          Real.exp (-ξz ^ 2 / (2 * s)) := by
        rw [hexp, hnorm]
    _ = (1 + 2 * θ) ^ (-(1 / 2 : ℝ)) * M2 *
          ((√(2 * Real.pi * s))⁻¹ * Real.exp (-ξz ^ 2 / (2 * s))) := by
        ring

/-- Squared Euclidean norm decomposition `‖planarLift3D ξ2 ξz‖² = ‖ξ2‖² + ξz²`. -/
theorem norm_sq_planarLift3D (ξ2 : EuclideanSpace ℝ (Fin 2)) (ξz : ℝ) :
    ‖planarLift3D ξ2 ξz‖ ^ 2 = ‖ξ2‖ ^ 2 + ξz ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two,
    planarLift3D_coord0, planarLift3D_coord1, planarLift3D_coord2]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma planarLift3D_measurableEquiv_volume_preserving :
    ∃ e : EuclideanSpace ℝ (Fin 2) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 3),
      MeasurePreserving e volume volume ∧ ∀ p, e p = planarLift3D p.1 p.2 := by
  let e1 : EuclideanSpace ℝ (Fin 2) × ℝ ≃ᵐ (Fin 2 → ℝ) × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)
  let e2 : (Fin 2 → ℝ) × ℝ ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.prodComm
  let e3 : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).symm
  let e4 : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let e := (e1.trans e2).trans (e3.trans e4)
  have h1 : MeasurePreserving e1 volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).prod
      (MeasurePreserving.id volume)
  have h2 : MeasurePreserving e2 volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have h3 : MeasurePreserving e3 volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) (Fin.last 2)).symm
  have h4 : MeasurePreserving e4 volume volume := PiLp.volume_preserving_toLp (ι := Fin 3)
  refine ⟨e, h4.comp (h3.comp (h2.comp h1)), fun ⟨ξ2, ξz⟩ ↦ ?_⟩
  ext k
  fin_cases k <;> rfl

/-- Fubini integration over `ℝ³` along `planarLift3D`. -/
theorem integral_eq_integral_planarLift3D {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : Integrable F) :
    (∫ ξ : EuclideanSpace ℝ (Fin 3), F ξ) =
      ∫ ξ2 : EuclideanSpace ℝ (Fin 2), ∫ ξz : ℝ, F (planarLift3D ξ2 ξz) := by
  obtain ⟨e, he_mp, he_eq⟩ := planarLift3D_measurableEquiv_volume_preserving
  have hF_comp : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ F (planarLift3D p.1 p.2)) := by
    have := (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hF
    exact this.congr (Filter.Eventually.of_forall fun p ↦ by simp [he_eq p])
  rw [← he_mp.integral_comp']
  simp_rw [he_eq]
  exact integral_prod _ hF_comp

/-- Chu (1965) planar-flow reduced distribution pair `(g, h) = ∫ (1, ξ_z²) f dξ_z` (Remark 2.4(i)).
-/
noncomputable def chuReducedPair (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ξ2 : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (∫ ξz : ℝ, f (planarLift3D ξ2 ξz), ∫ ξz : ℝ, ξz ^ 2 * f (planarLift3D ξ2 ξz))

theorem chuReducedPair_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    chuReducedPair f = fun ξ2 ↦
      (∫ ξz : ℝ, f (planarLift3D ξ2 ξz), ∫ ξz : ℝ, ξz ^ 2 * f (planarLift3D ξ2 ξz)) := by rfl

@[simp, grind =]
theorem chuReducedPair_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ) (ξ2 : EuclideanSpace ℝ (Fin 2)) :
    chuReducedPair f ξ2 =
      (∫ ξz : ℝ, f (planarLift3D ξ2 ξz), ∫ ξz : ℝ, ξz ^ 2 * f (planarLift3D ξ2 ξz)) := by rfl

/-- Scalar homogeneity of `chuReducedPair`. -/
theorem chuReducedPair_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ξ2 : EuclideanSpace ℝ (Fin 2)) :
    chuReducedPair (fun ξ ↦ c * f ξ) ξ2 =
      (c * (chuReducedPair f ξ2).1, c * (chuReducedPair f ξ2).2) := by
  have h2 : (fun ξz : ℝ ↦ ξz ^ 2 * (c * f (planarLift3D ξ2 ξz))) =
      fun ξz ↦ c * (ξz ^ 2 * f (planarLift3D ξ2 ξz)) := funext fun _ ↦ by ring
  simp only [chuReducedPair_apply, h2, integral_const_mul]

/-- Additivity of `chuReducedPair` under `ξ_z`-integrability at `ξ2`. -/
theorem chuReducedPair_add {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ξ2 : EuclideanSpace ℝ (Fin 2)}
    (h₁0 : Integrable (fun ξz ↦ f₁ (planarLift3D ξ2 ξz)))
    (h₂0 : Integrable (fun ξz ↦ f₂ (planarLift3D ξ2 ξz)))
    (h₁2 : Integrable (fun ξz ↦ ξz ^ 2 * f₁ (planarLift3D ξ2 ξz)))
    (h₂2 : Integrable (fun ξz ↦ ξz ^ 2 * f₂ (planarLift3D ξ2 ξz))) :
    chuReducedPair (fun ξ ↦ f₁ ξ + f₂ ξ) ξ2 =
      ((chuReducedPair f₁ ξ2).1 + (chuReducedPair f₂ ξ2).1,
        (chuReducedPair f₁ ξ2).2 + (chuReducedPair f₂ ξ2).2) := by
  simp only [chuReducedPair_apply]
  refine Prod.ext (integral_add h₁0 h₂0) ?_
  have heq : (fun ξz : ℝ ↦ ξz ^ 2 * (f₁ (planarLift3D ξ2 ξz) + f₂ (planarLift3D ξ2 ξz))) =
      fun ξz ↦ ξz ^ 2 * f₁ (planarLift3D ξ2 ξz) + ξz ^ 2 * f₂ (planarLift3D ξ2 ξz) := by
    ext ξz; ring
  rw [heq, integral_add h₁2 h₂2]

/-- Mass, planar-momentum, and total-energy reduction via Chu's reduced distribution `(g, h)`. -/
theorem chuReducedPair_moment_reduction {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f) (hf0 : Integrable (fun ξ ↦ ξ 0 * f ξ))
    (hf1 : Integrable (fun ξ ↦ ξ 1 * f ξ))
    (hf2 : Integrable (fun ξ ↦ (‖ξ‖ ^ 2 / 2) * f ξ)) :
    (∫ ξ, f ξ) = (∫ ξ2, (chuReducedPair f ξ2).1) ∧
    (∫ ξ, ξ 0 * f ξ) = (∫ ξ2, ξ2 0 * (chuReducedPair f ξ2).1) ∧
    (∫ ξ, ξ 1 * f ξ) = (∫ ξ2, ξ2 1 * (chuReducedPair f ξ2).1) ∧
    (∫ ξ, (‖ξ‖ ^ 2 / 2) * f ξ) =
      ∫ ξ2, (‖ξ2‖ ^ 2 * (chuReducedPair f ξ2).1 + (chuReducedPair f ξ2).2) / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [chuReducedPair_apply] using integral_eq_integral_planarLift3D hf
  · rw [integral_eq_integral_planarLift3D hf0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ2 ↦ ?_)
    dsimp only
    rw [chuReducedPair_apply]
    dsimp only
    simp_rw [planarLift3D_coord0, integral_const_mul]
  · rw [integral_eq_integral_planarLift3D hf1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ2 ↦ ?_)
    dsimp only
    rw [chuReducedPair_apply]
    dsimp only
    simp_rw [planarLift3D_coord1, integral_const_mul]
  · have hf_sq2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ 2 ^ 2 * f ξ) := by
      have hdiff : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ 2 ^ 2 * f ξ) =
          fun ξ ↦ 2 * ((‖ξ‖ ^ 2 / 2) * f ξ) -
            ‖dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) ξ‖ ^ 2 * f ξ := by
        ext ξ
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
        simp [dvdmSpatialProj_apply]
        ring
      have h0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ 0 ^ 2 * f ξ) := by
        have hbd : ∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ 0 ^ 2 * f ξ‖ ≤
            ‖2 * ((‖ξ‖ ^ 2 / 2) * f ξ)‖ := by
          intro ξ
          have heq2 : 2 * ((‖ξ‖ ^ 2 / 2) * f ξ) = ‖ξ‖ ^ 2 * f ξ := by ring
          rw [heq2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2,
            Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
        refine (hf2.const_mul 2).norm.mono' ?_ (Filter.Eventually.of_forall hbd)
        exact ((continuous_apply 0).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)) |>.pow 2).aestronglyMeasurable.mul
          hf.aestronglyMeasurable
      have h1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ 1 ^ 2 * f ξ) := by
        have hbd : ∀ ξ : EuclideanSpace ℝ (Fin 3), ‖ξ 1 ^ 2 * f ξ‖ ≤
            ‖2 * ((‖ξ‖ ^ 2 / 2) * f ξ)‖ := by
          intro ξ
          have heq2 : 2 * ((‖ξ‖ ^ 2 / 2) * f ξ) = ‖ξ‖ ^ 2 * f ξ := by ring
          rw [heq2, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2,
            Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 2)]
        refine (hf2.const_mul 2).norm.mono' ?_ (Filter.Eventually.of_forall hbd)
        exact ((continuous_apply 1).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ)) |>.pow 2).aestronglyMeasurable.mul
          hf.aestronglyMeasurable
      have hp : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          ‖dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) ξ‖ ^ 2 * f ξ) := by
        have heq : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
            ‖dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) ξ‖ ^ 2 * f ξ) =
            fun ξ ↦ ξ 0 ^ 2 * f ξ + ξ 1 ^ 2 * f ξ := by
          ext ξ
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
          simp [dvdmSpatialProj_apply]
          ring
        rw [heq]
        exact h0.add h1
      rw [hdiff]
      exact (hf2.const_mul 2).sub hp
    obtain ⟨e, he_mp, he_eq⟩ := planarLift3D_measurableEquiv_volume_preserving
    have hf_prod : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f (planarLift3D p.1 p.2))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((he_mp.integrable_comp_emb e.measurableEmbedding).mpr hf).congr
        (Filter.Eventually.of_forall fun p ↦ by simp [he_eq p])
    have hsq_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.2 ^ 2 * f (planarLift3D p.1 p.2))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact ((he_mp.integrable_comp_emb e.measurableEmbedding).mpr hf_sq2).congr
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Function.comp_def]
          rw [he_eq p, planarLift3D_coord2])
    rw [integral_eq_integral_planarLift3D hf2]
    refine integral_congr_ae ?_
    filter_upwards [hf_prod.prod_right_ae, hsq_prod.prod_right_ae] with ξ2 hg_z hh_z
    have heq_z : (fun ξz : ℝ ↦ (‖planarLift3D ξ2 ξz‖ ^ 2 / 2) * f (planarLift3D ξ2 ξz)) =
        fun ξz ↦ (‖ξ2‖ ^ 2 / 2) * f (planarLift3D ξ2 ξz) +
          (ξz ^ 2 * f (planarLift3D ξ2 ξz)) / 2 := by
      ext ξz
      rw [norm_sq_planarLift3D]
      ring
    rw [heq_z, integral_add (hg_z.const_mul _) (hh_z.div_const 2), integral_const_mul,
      integral_div, chuReducedPair_apply]
    ring

/-- Chu reduced pair of a planar 3D Maxwellian (`U 2 = 0`) recovers the 2D Maxwellian `(M₂, θ M₂)`.
-/
theorem chuReducedPair_globalMaxwellian {ρ θ : ℝ} (hθ : 0 < θ)
    {U : EuclideanSpace ℝ (Fin 3)} (hU2 : U 2 = 0) (ξ2 : EuclideanSpace ℝ (Fin 2)) :
    chuReducedPair (MeasureTheory.globalMaxwellian ρ U θ) ξ2 =
      (MeasureTheory.globalMaxwellian (d := 2) ρ (dvdmSpatialProj (by norm_num) U) θ ξ2,
        θ * MeasureTheory.globalMaxwellian (d := 2) ρ (dvdmSpatialProj (by norm_num) U) θ ξ2) := by
  have hv : θ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hθ).ne'
  let U2 := dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U
  let M2 := MeasureTheory.globalMaxwellian (d := 2) ρ U2 θ ξ2
  have hpt : ∀ ξz : ℝ,
      MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz) =
        M2 * gaussianPDFReal 0 θ.toNNReal ξz :=
    fun ξz ↦ globalMaxwellian_planarLift3D hθ hU2 ξ2 ξz
  rw [chuReducedPair_apply]
  simp_rw [hpt]
  have hf1 : (∫ ξz : ℝ, M2 * gaussianPDFReal 0 θ.toNNReal ξz) = M2 := by
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]
  have hf2 : (∫ ξz : ℝ, ξz ^ 2 * (M2 * gaussianPDFReal 0 θ.toNNReal ξz)) = θ * M2 := by
    have heq : (fun ξz : ℝ ↦ ξz ^ 2 * (M2 * gaussianPDFReal 0 θ.toNNReal ξz)) =
        fun ξz ↦ M2 * (ξz ^ 2 * gaussianPDFReal 0 θ.toNNReal ξz) := by
      ext ξz; ring
    rw [heq, integral_const_mul, integral_sq_mul_gaussianPDFReal 0 hv, Real.coe_toNNReal θ hθ.le]
    ring
  exact Prod.ext hf1 hf2

/-- Chu reduced pair of the planar 3D BGK relaxation operator `(1 / τ) (M₃ - f)` with `U 2 = 0`
yields the coupled 2D BGK collision source `(τ⁻¹ (M₂ - g), τ⁻¹ (θ M₂ - h))`. -/
theorem chuReducedPair_bgkCollision {τ ρ θ : ℝ} (hθ : 0 < θ)
    {U : EuclideanSpace ℝ (Fin 3)} (hU2 : U 2 = 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (ξ2 : EuclideanSpace ℝ (Fin 2))
    (hf0 : Integrable (fun ξz ↦ f (planarLift3D ξ2 ξz)))
    (hf2 : Integrable (fun ξz ↦ ξz ^ 2 * f (planarLift3D ξ2 ξz))) :
    chuReducedPair (fun ξ ↦ (1 / τ) * (MeasureTheory.globalMaxwellian ρ U θ ξ - f ξ)) ξ2 =
      ((1 / τ) *
          (MeasureTheory.globalMaxwellian (d := 2) ρ (dvdmSpatialProj (by norm_num) U) θ ξ2 -
            (chuReducedPair f ξ2).1),
        (1 / τ) *
          (θ * MeasureTheory.globalMaxwellian (d := 2) ρ (dvdmSpatialProj (by norm_num) U) θ ξ2 -
            (chuReducedPair f ξ2).2)) := by
  let M3 := MeasureTheory.globalMaxwellian ρ U θ
  let M2 := MeasureTheory.globalMaxwellian (d := 2) ρ
    (dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U) θ ξ2
  have hv : θ.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hθ).ne'
  have hM_int : Integrable (fun ξz ↦ M3 (planarLift3D ξ2 ξz)) := by
    have hpt : (fun ξz : ℝ ↦ M3 (planarLift3D ξ2 ξz)) =
        fun ξz ↦ M2 * gaussianPDFReal 0 θ.toNNReal ξz :=
      funext fun ξz ↦ globalMaxwellian_planarLift3D hθ hU2 ξ2 ξz
    rw [hpt]
    exact (integrable_gaussianPDFReal 0 θ.toNNReal).const_mul _
  have hM_sq : Integrable (fun ξz ↦ ξz ^ 2 * M3 (planarLift3D ξ2 ξz)) := by
    have hpt : (fun ξz : ℝ ↦ ξz ^ 2 * M3 (planarLift3D ξ2 ξz)) =
        fun ξz ↦ M2 * (ξz ^ 2 * gaussianPDFReal 0 θ.toNNReal ξz) := by
      ext ξz
      change ξz ^ 2 * MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz) = _
      rw [globalMaxwellian_planarLift3D hθ hU2 ξ2 ξz]
      ring
    rw [hpt]
    exact (KineticTransport.integrable_pow_mul_gaussianPDFReal 0 hv 2).const_mul _
  rw [chuReducedPair_smul]
  have hsub_eq : (fun ξ ↦ M3 ξ - f ξ) = fun ξ ↦ M3 ξ + (-f ξ) :=
    funext fun ξ ↦ sub_eq_add_neg _ _
  rw [show (fun ξ ↦ MeasureTheory.globalMaxwellian ρ U θ ξ - f ξ) = fun ξ ↦ M3 ξ + (-f ξ) from
    hsub_eq]
  rw [chuReducedPair_add hM_int hf0.neg hM_sq (by simpa [mul_neg] using hf2.neg)]
  have hneg : chuReducedPair (fun ξ ↦ -f ξ) ξ2 =
      (-(chuReducedPair f ξ2).1, -(chuReducedPair f ξ2).2) := by
    simpa using chuReducedPair_smul (-1) f ξ2
  rw [hneg, chuReducedPair_globalMaxwellian hθ hU2 ξ2]
  simp only [sub_eq_add_neg]

/-- Sharipov (2015) planar-flow reduced distribution pair
`(g, h) = π^{-1/2} ∫ (e^{-ξ_z²}, (ξ_z² - 1/2) e^{-ξ_z²}) f dξ_z` (Remark 2.4(ii)). -/
noncomputable def sharipovReducedPair (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ξ2 : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  ((√Real.pi)⁻¹ * ∫ ξz : ℝ, Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz),
    (√Real.pi)⁻¹ * ∫ ξz : ℝ, (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz))

theorem sharipovReducedPair_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    sharipovReducedPair f = fun ξ2 ↦
      ((√Real.pi)⁻¹ * ∫ ξz : ℝ, Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz),
        (√Real.pi)⁻¹ *
          ∫ ξz : ℝ, (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) := by rfl

@[simp, grind =]
theorem sharipovReducedPair_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ξ2 : EuclideanSpace ℝ (Fin 2)) :
    sharipovReducedPair f ξ2 =
      ((√Real.pi)⁻¹ * ∫ ξz : ℝ, Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz),
        (√Real.pi)⁻¹ *
          ∫ ξz : ℝ, (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) := by rfl

/-- Evaluation of `sharipovReducedPair` on a `ξ_z`-independent planar distribution `f2` yields
`(f2 ξ2, 0)`. -/
theorem sharipovReducedPair_planarConst {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {f2 : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ∀ ξ2 ξz, f (planarLift3D ξ2 ξz) = f2 ξ2)
    (ξ2 : EuclideanSpace ℝ (Fin 2)) :
    sharipovReducedPair f ξ2 = (f2 ξ2, 0) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : ∀ ξz : ℝ, Real.exp (-ξz ^ 2) = √Real.pi * gaussianPDFReal 0 (1 / 2 : ℝ≥0) ξz := by
    intro ξz
    rw [gaussianPDFReal_def]
    push_cast
    have hmul : 2 * Real.pi * ((1 : ℝ) / 2) = Real.pi := by ring
    have hdiv : -(ξz - 0) ^ 2 / (2 * ((1 : ℝ) / 2)) = -ξz ^ 2 := by ring
    rw [hmul, hdiv, mul_inv_cancel_left₀ hpi.ne']
  have h1 : (∫ ξz : ℝ, Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) = √Real.pi * f2 ξ2 := by
    have heq : (fun ξz : ℝ ↦ Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) =
        fun ξz ↦ (√Real.pi * f2 ξ2) * gaussianPDFReal 0 (1 / 2 : ℝ≥0) ξz := by
      ext ξz; rw [hf, hexp]; ring
    rw [heq, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv, mul_one]
  have h2 : (∫ ξz : ℝ, (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) = 0 := by
    have hsq_eq : (fun ξz : ℝ ↦ ξz ^ 2 * Real.exp (-ξz ^ 2)) =
        fun ξz ↦ √Real.pi * (ξz ^ 2 * gaussianPDFReal 0 (1 / 2 : ℝ≥0) ξz) := by
      ext ξz; rw [hexp]; ring
    have hint2 : Integrable (fun ξz : ℝ ↦ ξz ^ 2 * Real.exp (-ξz ^ 2)) := by
      rw [hsq_eq]
      exact (KineticTransport.integrable_pow_mul_gaussianPDFReal 0 hv 2).const_mul _
    have hint0 : Integrable (fun ξz : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-ξz ^ 2)) := by
      simp_rw [hexp]
      exact ((integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).const_mul _).const_mul _
    have hsplit :
        (fun ξz : ℝ ↦ (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) =
        fun ξz ↦ f2 ξ2 * (ξz ^ 2 * Real.exp (-ξz ^ 2) - (1 / 2 : ℝ) * Real.exp (-ξz ^ 2)) := by
      ext ξz; rw [hf]; ring
    rw [hsplit, integral_const_mul, integral_sub hint2 hint0, hsq_eq]
    simp_rw [hexp]
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sq_mul_gaussianPDFReal 0 hv, integral_gaussianPDFReal_eq_one 0 hv]
    push_cast
    ring
  rw [sharipovReducedPair_apply, h1, h2, mul_zero, inv_mul_cancel_left₀ hpi.ne']

/-- Scalar homogeneity of `sharipovReducedPair`. -/
theorem sharipovReducedPair_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ξ2 : EuclideanSpace ℝ (Fin 2)) :
    sharipovReducedPair (fun ξ ↦ c * f ξ) ξ2 =
      (c * (sharipovReducedPair f ξ2).1, c * (sharipovReducedPair f ξ2).2) := by
  have h1 : (fun ξz : ℝ ↦ Real.exp (-ξz ^ 2) * (c * f (planarLift3D ξ2 ξz))) =
      fun ξz ↦ c * (Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) := funext fun _ ↦ by ring
  have h2 : (fun ξz : ℝ ↦ (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * (c * f (planarLift3D ξ2 ξz))) =
      fun ξz ↦ c * ((ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) :=
    funext fun _ ↦ by ring
  simp only [sharipovReducedPair_apply, h1, h2, integral_const_mul]
  exact Prod.ext (by ring) (by ring)

/-- Additivity of `sharipovReducedPair` under Gaussian-weighted `ξ_z`-integrability at `ξ2`. -/
theorem sharipovReducedPair_add {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {ξ2 : EuclideanSpace ℝ (Fin 2)}
    (h₁0 : Integrable (fun ξz ↦ Real.exp (-ξz ^ 2) * f₁ (planarLift3D ξ2 ξz)))
    (h₂0 : Integrable (fun ξz ↦ Real.exp (-ξz ^ 2) * f₂ (planarLift3D ξ2 ξz)))
    (h₁2 : Integrable (fun ξz ↦ (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f₁ (planarLift3D ξ2 ξz)))
    (h₂2 : Integrable (fun ξz ↦ (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f₂ (planarLift3D ξ2 ξz))) :
    sharipovReducedPair (fun ξ ↦ f₁ ξ + f₂ ξ) ξ2 =
      ((sharipovReducedPair f₁ ξ2).1 + (sharipovReducedPair f₂ ξ2).1,
        (sharipovReducedPair f₁ ξ2).2 + (sharipovReducedPair f₂ ξ2).2) := by
  have heq1 : (fun ξz : ℝ ↦ Real.exp (-ξz ^ 2) * (f₁ (planarLift3D ξ2 ξz) +
      f₂ (planarLift3D ξ2 ξz))) =
      fun ξz ↦ Real.exp (-ξz ^ 2) * f₁ (planarLift3D ξ2 ξz) +
        Real.exp (-ξz ^ 2) * f₂ (planarLift3D ξ2 ξz) := funext fun _ ↦ by ring
  have heq2 : (fun ξz : ℝ ↦ (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) *
      (f₁ (planarLift3D ξ2 ξz) + f₂ (planarLift3D ξ2 ξz))) =
      fun ξz ↦ (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f₁ (planarLift3D ξ2 ξz) +
        (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f₂ (planarLift3D ξ2 ξz) :=
    funext fun _ ↦ by ring
  simp only [sharipovReducedPair_apply, heq1, heq2, integral_add h₁0 h₂0, integral_add h₁2 h₂2]
  exact Prod.ext (by ring) (by ring)

theorem sharipovReducedPair_moment_reduction {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * f ξ))
    (hf0 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * (ξ 0 * f ξ)))
    (hf1 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * (ξ 1 * f ξ)))
    (hf2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * ((‖ξ‖ ^ 2 / 2) * f ξ))) :
    (∫ ξ : EuclideanSpace ℝ (Fin 3),
        (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * f ξ) =
      (∫ ξ2, (sharipovReducedPair f ξ2).1) ∧
    (∫ ξ : EuclideanSpace ℝ (Fin 3),
        (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * (ξ 0 * f ξ)) =
      (∫ ξ2, ξ2 0 * (sharipovReducedPair f ξ2).1) ∧
    (∫ ξ : EuclideanSpace ℝ (Fin 3),
        (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * (ξ 1 * f ξ)) =
      (∫ ξ2, ξ2 1 * (sharipovReducedPair f ξ2).1) ∧
    (∫ ξ : EuclideanSpace ℝ (Fin 3),
        (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * ((‖ξ‖ ^ 2 / 2) * f ξ)) =
      ∫ ξ2, ((‖ξ2‖ ^ 2 + 1 / 2) * (sharipovReducedPair f ξ2).1 +
        (sharipovReducedPair f ξ2).2) / 2 := by
  let fw : EuclideanSpace ℝ (Fin 3) → ℝ := fun ξ ↦
    (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * f ξ
  have hchu0 : Integrable fw := hf
  have hchu_0 : Integrable (fun ξ ↦ ξ 0 * fw ξ) := by
    refine hf0.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [fw]; ring
  have hchu_1 : Integrable (fun ξ ↦ ξ 1 * fw ξ) := by
    refine hf1.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [fw]; ring
  have hchu_2 : Integrable (fun ξ ↦ (‖ξ‖ ^ 2 / 2) * fw ξ) := by
    refine hf2.congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [fw]; ring
  obtain ⟨hm, hmx, hmy, hme⟩ := chuReducedPair_moment_reduction hchu0 hchu_0 hchu_1 hchu_2
  have hchu_fst : ∀ ξ2 : EuclideanSpace ℝ (Fin 2),
      (chuReducedPair fw ξ2).1 = (sharipovReducedPair f ξ2).1 := fun ξ2 ↦ by
    simp only [chuReducedPair_apply, sharipovReducedPair_apply, fw, planarLift3D_coord2,
      mul_assoc, integral_const_mul]
  have hf_sq2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ 2 ^ 2 * fw ξ) := by
    have hdiff : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ ξ 2 ^ 2 * fw ξ) =
        fun ξ ↦ 2 * ((‖ξ‖ ^ 2 / 2) * fw ξ) -
          ‖dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) ξ‖ ^ 2 * fw ξ := by
      ext ξ
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [dvdmSpatialProj_apply]
      ring
    have hcoord_sq : ∀ k : Fin 2, Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ξ (Fin.castLE (by norm_num) k) ^ 2 * fw ξ) := fun k ↦ by
      have hbd : ∀ ξ : EuclideanSpace ℝ (Fin 3),
          ‖ξ (Fin.castLE (by norm_num) k) ^ 2 * fw ξ‖ ≤ ‖2 * ((‖ξ‖ ^ 2 / 2) * fw ξ)‖ := by
        intro ξ
        have hsq : ξ (Fin.castLE (by norm_num) k) ^ 2 ≤ ‖ξ‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          fin_cases k
          · change ξ 0 ^ 2 ≤ ∑ i : Fin 3, ‖ξ i‖ ^ 2
            rw [Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]
            linarith [sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
          · change ξ 1 ^ 2 ≤ ∑ i : Fin 3, ‖ξ i‖ ^ 2
            rw [Fin.sum_univ_three]
            simp only [Real.norm_eq_abs, sq_abs]
            linarith [sq_nonneg (ξ 0), sq_nonneg (ξ 2)]
        calc ‖ξ (Fin.castLE (by norm_num) k) ^ 2 * fw ξ‖
            = ξ (Fin.castLE (by norm_num) k) ^ 2 * |fw ξ| := by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          _ ≤ ‖ξ‖ ^ 2 * |fw ξ| := mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
          _ = ‖2 * ((‖ξ‖ ^ 2 / 2) * fw ξ)‖ := by
              rw [show 2 * ((‖ξ‖ ^ 2 / 2) * fw ξ) = ‖ξ‖ ^ 2 * fw ξ by ring,
                Real.norm_eq_abs, abs_mul (‖ξ‖ ^ 2) (fw ξ), abs_of_nonneg (sq_nonneg ‖ξ‖)]
      refine (hchu_2.const_mul 2).norm.mono' ?_ (Filter.Eventually.of_forall hbd)
      have hcoord_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          ξ (Fin.castLE (by norm_num) k) ^ 2) :=
        ((continuous_apply (Fin.castLE (by norm_num) k)).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin 3 ↦ ℝ))).pow 2
      exact hcoord_cont.aestronglyMeasurable.mul hchu0.aestronglyMeasurable
    have hp : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
        ‖dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) ξ‖ ^ 2 * fw ξ) := by
      have heq : (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
          ‖dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) ξ‖ ^ 2 * fw ξ) =
          fun ξ ↦ ξ 0 ^ 2 * fw ξ + ξ 1 ^ 2 * fw ξ := by
        ext ξ
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [dvdmSpatialProj_apply]
        ring
      rw [heq]
      exact (hcoord_sq 0).add (hcoord_sq 1)
    rw [hdiff]
    exact (hchu_2.const_mul 2).sub hp
  obtain ⟨e, he_mp, he_eq⟩ := planarLift3D_measurableEquiv_volume_preserving
  have hprod0 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      Real.exp (-p.2 ^ 2) * f (planarLift3D p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hsub : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ fw (planarLift3D p.1 p.2)) :=
      ((he_mp.integrable_comp_emb e.measurableEmbedding).mpr hf).congr
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Function.comp_def]; rw [he_eq p])
    refine (hsub.const_mul √Real.pi).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    have hpi : (√Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    change √Real.pi * ((√Real.pi)⁻¹ * Real.exp (-(planarLift3D p.1 p.2 2) ^ 2) *
      f (planarLift3D p.1 p.2)) = _
    rw [planarLift3D_coord2]
    calc √Real.pi * ((√Real.pi)⁻¹ * Real.exp (-p.2 ^ 2) * f (planarLift3D p.1 p.2))
        = (√Real.pi * (√Real.pi)⁻¹) * (Real.exp (-p.2 ^ 2) * f (planarLift3D p.1 p.2)) := by
          ring
      _ = Real.exp (-p.2 ^ 2) * f (planarLift3D p.1 p.2) := by
          rw [mul_inv_cancel₀ hpi, one_mul]
  have hprod2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      p.2 ^ 2 * (Real.exp (-p.2 ^ 2) * f (planarLift3D p.1 p.2))) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hsub : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        p.2 ^ 2 * fw (planarLift3D p.1 p.2)) :=
      ((he_mp.integrable_comp_emb e.measurableEmbedding).mpr hf_sq2).congr
        (Filter.Eventually.of_forall fun p ↦ by
          dsimp only [Function.comp_def]; rw [he_eq p, planarLift3D_coord2])
    refine (hsub.const_mul √Real.pi).congr (Filter.Eventually.of_forall fun p ↦ ?_)
    have hpi : (√Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    change √Real.pi * (p.2 ^ 2 * ((√Real.pi)⁻¹ * Real.exp (-(planarLift3D p.1 p.2 2) ^ 2) *
      f (planarLift3D p.1 p.2))) = _
    rw [planarLift3D_coord2]
    calc √Real.pi * (p.2 ^ 2 * ((√Real.pi)⁻¹ * Real.exp (-p.2 ^ 2) * f (planarLift3D p.1 p.2)))
        = (√Real.pi * (√Real.pi)⁻¹) *
            (p.2 ^ 2 * (Real.exp (-p.2 ^ 2) * f (planarLift3D p.1 p.2))) := by
          ring
      _ = p.2 ^ 2 * (Real.exp (-p.2 ^ 2) * f (planarLift3D p.1 p.2)) := by
          rw [mul_inv_cancel₀ hpi, one_mul]
  have hme_ae : (∫ ξ2, (‖ξ2‖ ^ 2 * (chuReducedPair fw ξ2).1 + (chuReducedPair fw ξ2).2) / 2) =
      ∫ ξ2, ((‖ξ2‖ ^ 2 + 1 / 2) * (sharipovReducedPair f ξ2).1 +
        (sharipovReducedPair f ξ2).2) / 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hprod0.prod_right_ae, hprod2.prod_right_ae] with ξ2 h0 h2
    have hsnd : (chuReducedPair fw ξ2).2 =
        (sharipovReducedPair f ξ2).2 + (1 / 2) * (sharipovReducedPair f ξ2).1 := by
      simp only [chuReducedPair_apply, sharipovReducedPair_apply, fw, planarLift3D_coord2]
      have heq_f : (fun ξz : ℝ ↦ ξz ^ 2 * ((√Real.pi)⁻¹ * Real.exp (-ξz ^ 2) *
          f (planarLift3D ξ2 ξz))) =
          fun ξz ↦ (√Real.pi)⁻¹ * (ξz ^ 2 * (Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz))) :=
        funext fun _ ↦ by ring
      have hsplit : (fun ξz : ℝ ↦
          (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) =
          fun ξz ↦ ξz ^ 2 * (Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) -
            (1 / 2 : ℝ) * (Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)) :=
        funext fun _ ↦ by ring
      rw [heq_f, integral_const_mul, hsplit, integral_sub h2 (h0.const_mul (1 / 2)),
        integral_const_mul]
      ring
    rw [hchu_fst, hsnd]
    ring_nf
  have hm' : (∫ ξ : EuclideanSpace ℝ (Fin 3), fw ξ) =
      ∫ ξ2 : EuclideanSpace ℝ (Fin 2), (sharipovReducedPair f ξ2).1 :=
    hm.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ2 ↦ hchu_fst ξ2))
  have hmx' : (∫ ξ : EuclideanSpace ℝ (Fin 3), ξ 0 * fw ξ) =
      ∫ ξ2 : EuclideanSpace ℝ (Fin 2), ξ2 0 * (sharipovReducedPair f ξ2).1 :=
    hmx.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ2 ↦ by
      dsimp only; rw [hchu_fst]))
  have hmy' : (∫ ξ : EuclideanSpace ℝ (Fin 3), ξ 1 * fw ξ) =
      ∫ ξ2 : EuclideanSpace ℝ (Fin 2), ξ2 1 * (sharipovReducedPair f ξ2).1 :=
    hmy.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ2 ↦ by
      dsimp only; rw [hchu_fst]))
  have hm_lhs : (∫ ξ : EuclideanSpace ℝ (Fin 3), (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * (ξ 0 * f ξ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3), ξ 0 * fw ξ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [fw]; ring)
  have hmy_lhs : (∫ ξ : EuclideanSpace ℝ (Fin 3),
        (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * (ξ 1 * f ξ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3), ξ 1 * fw ξ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [fw]; ring)
  have hme_lhs : (∫ ξ : EuclideanSpace ℝ (Fin 3),
        (√Real.pi)⁻¹ * Real.exp (-ξ 2 ^ 2) * ((‖ξ‖ ^ 2 / 2) * f ξ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin 3), (‖ξ‖ ^ 2 / 2) * fw ξ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [fw]; ring)
  refine ⟨hm', hm_lhs.trans hmx', hmy_lhs.trans hmy', hme_lhs.trans (hme.trans hme_ae)⟩

/-- Exact evaluation of `sharipovReducedPair` on a planar 3D Maxwellian (`U 2 = 0`):
integrating against `π^{-1/2} exp(-ξ_z²)` and `π^{-1/2} (ξ_z² - 1/2) exp(-ξ_z²)` yields
`((√π)⁻¹ (1 + 2θ)⁻¹/² * M₂, -(2 * (1 + 2θ))⁻¹ * (√π)⁻¹ (1 + 2θ)⁻¹/² * M₂)`. -/
theorem sharipovReducedPair_globalMaxwellian {ρ θ : ℝ} (hθ : 0 < θ)
    {U : EuclideanSpace ℝ (Fin 3)} (hU2 : U 2 = 0) (ξ2 : EuclideanSpace ℝ (Fin 2)) :
    let U2 := dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U
    let M2 := MeasureTheory.globalMaxwellian (d := 2) ρ U2 θ ξ2
    let c0 := (√Real.pi)⁻¹ * (1 + 2 * θ) ^ (-(1 / 2 : ℝ))
    sharipovReducedPair (MeasureTheory.globalMaxwellian ρ U θ) ξ2 =
      (c0 * M2, (-(1 : ℝ) / (2 * (1 + 2 * θ))) * c0 * M2) := by
  intro U2 M2 c0
  have h1θ_pos : 0 < 1 + 2 * θ := by linarith
  let s : ℝ := θ / (1 + 2 * θ)
  have hs_pos : 0 < s := div_pos hθ h1θ_pos
  have hv_s : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs_pos).ne'
  have hfactor : ∀ ξz : ℝ,
      (√Real.pi)⁻¹ * Real.exp (-ξz ^ 2) *
          MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz) =
        (c0 * M2) * gaussianPDFReal 0 s.toNNReal ξz := by
    intro ξz
    rw [mul_assoc, sharipov_gaussian_factor hθ hU2 ξ2 ξz]
    dsimp only [c0]; ring
  have hg : (sharipovReducedPair (MeasureTheory.globalMaxwellian ρ U θ) ξ2).1 = c0 * M2 := by
    rw [sharipovReducedPair_apply, ← integral_const_mul]
    have hfun : (fun ξz : ℝ ↦
        (√Real.pi)⁻¹ * (Real.exp (-ξz ^ 2) *
          MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz))) =
        fun ξz ↦ (c0 * M2) * gaussianPDFReal 0 s.toNNReal ξz := by
      ext ξz; simpa only [mul_assoc] using hfactor ξz
    rw [hfun, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv_s, mul_one]
  have hh : (sharipovReducedPair (MeasureTheory.globalMaxwellian ρ U θ) ξ2).2 =
      (-(1 : ℝ) / (2 * (1 + 2 * θ))) * c0 * M2 := by
    have hint2 : Integrable (fun ξz : ℝ ↦
        (c0 * M2) * (ξz ^ 2 * gaussianPDFReal 0 s.toNNReal ξz)) :=
      (KineticTransport.integrable_pow_mul_gaussianPDFReal 0 hv_s 2).const_mul _
    have hint0 : Integrable (fun ξz : ℝ ↦
        ((1 / 2 : ℝ) * (c0 * M2)) * gaussianPDFReal 0 s.toNNReal ξz) :=
      (integrable_gaussianPDFReal 0 s.toNNReal).const_mul _
    have hfun : (fun ξz : ℝ ↦
        (√Real.pi)⁻¹ * ((ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) *
          MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz))) =
        fun ξz ↦ ((c0 * M2) * (ξz ^ 2 * gaussianPDFReal 0 s.toNNReal ξz) -
          ((1 / 2 : ℝ) * (c0 * M2)) * gaussianPDFReal 0 s.toNNReal ξz) := by
      ext ξz
      have hf := hfactor ξz
      calc (√Real.pi)⁻¹ * ((ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) *
            MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz))
          = (ξz ^ 2 - 1 / 2) * ((√Real.pi)⁻¹ * Real.exp (-ξz ^ 2) *
              MeasureTheory.globalMaxwellian ρ U θ (planarLift3D ξ2 ξz)) := by ring
        _ = (ξz ^ 2 - 1 / 2) * ((c0 * M2) * gaussianPDFReal 0 s.toNNReal ξz) := by rw [hf]
        _ = (c0 * M2) * (ξz ^ 2 * gaussianPDFReal 0 s.toNNReal ξz) -
              ((1 / 2 : ℝ) * (c0 * M2)) * gaussianPDFReal 0 s.toNNReal ξz := by ring
    rw [sharipovReducedPair_apply]
    dsimp only
    rw [← integral_const_mul, hfun, integral_sub hint2 hint0, integral_const_mul,
      integral_const_mul, integral_sq_mul_gaussianPDFReal 0 hv_s,
      integral_gaussianPDFReal_eq_one 0 hv_s, Real.coe_toNNReal s hs_pos.le]
    dsimp only [s]
    have h1_ne : (1 + 2 * θ) ≠ 0 := h1θ_pos.ne'
    field_simp [h1_ne]
    ring
  exact Prod.ext hg hh

/-- Sharipov (2015) reduced pair of the planar 3D BGK relaxation operator `(1 / τ) (M₃ - f)` with
`U 2 = 0` yields the coupled 2D BGK collision source matching `sharipovReducedPair M₃`. -/
theorem sharipovReducedPair_bgkCollision {τ ρ θ : ℝ} (hθ : 0 < θ)
    {U : EuclideanSpace ℝ (Fin 3)} (hU2 : U 2 = 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (ξ2 : EuclideanSpace ℝ (Fin 2))
    (hf0 : Integrable (fun ξz ↦ Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz)))
    (hf2 : Integrable (fun ξz ↦ (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * f (planarLift3D ξ2 ξz))) :
    let U2 := dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U
    let M2 := MeasureTheory.globalMaxwellian (d := 2) ρ U2 θ ξ2
    let c0 := (√Real.pi)⁻¹ * (1 + 2 * θ) ^ (-(1 / 2 : ℝ))
    sharipovReducedPair (fun ξ ↦ (1 / τ) * (MeasureTheory.globalMaxwellian ρ U θ ξ - f ξ)) ξ2 =
      ((1 / τ) * (c0 * M2 - (sharipovReducedPair f ξ2).1),
        (1 / τ) * ((-(1 : ℝ) / (2 * (1 + 2 * θ))) * c0 * M2 -
          (sharipovReducedPair f ξ2).2)) := by
  let M3 := MeasureTheory.globalMaxwellian ρ U θ
  let U2 := dvdmSpatialProj (Dx := 2) (D := 3) (by norm_num) U
  let M2 := MeasureTheory.globalMaxwellian (d := 2) ρ U2 θ ξ2
  have h1θ_pos : 0 < 1 + 2 * θ := by linarith
  let s : ℝ := θ / (1 + 2 * θ)
  have hs_pos : 0 < s := div_pos hθ h1θ_pos
  have hM_eq : ∀ ξz : ℝ,
      Real.exp (-ξz ^ 2) * M3 (planarLift3D ξ2 ξz) =
        ((1 + 2 * θ) ^ (-(1 / 2 : ℝ)) * M2) * gaussianPDFReal 0 s.toNNReal ξz :=
    fun ξz ↦ sharipov_gaussian_factor hθ hU2 ξ2 ξz
  have hv_s : s.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hs_pos).ne'
  have hM_int : Integrable (fun ξz ↦ Real.exp (-ξz ^ 2) * M3 (planarLift3D ξ2 ξz)) := by
    simp_rw [hM_eq]
    exact (integrable_gaussianPDFReal 0 s.toNNReal).const_mul _
  have hM_sq : Integrable (fun ξz ↦ (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) *
      M3 (planarLift3D ξ2 ξz)) := by
    have hsplit : (fun ξz : ℝ ↦
        (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * M3 (planarLift3D ξ2 ξz)) =
        fun ξz ↦ ((1 + 2 * θ) ^ (-(1 / 2 : ℝ)) * M2) *
          (ξz ^ 2 * gaussianPDFReal 0 s.toNNReal ξz) -
          (1 / 2 * ((1 + 2 * θ) ^ (-(1 / 2 : ℝ)) * M2)) *
            gaussianPDFReal 0 s.toNNReal ξz := by
      ext ξz
      calc (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * M3 (planarLift3D ξ2 ξz)
          = (ξz ^ 2 - 1 / 2) * (Real.exp (-ξz ^ 2) * M3 (planarLift3D ξ2 ξz)) := by ring
        _ = (ξz ^ 2 - 1 / 2) *
              (((1 + 2 * θ) ^ (-(1 / 2 : ℝ)) * M2) * gaussianPDFReal 0 s.toNNReal ξz) := by
            rw [hM_eq ξz]
        _ = _ := by ring
    rw [hsplit]
    exact ((KineticTransport.integrable_pow_mul_gaussianPDFReal 0 hv_s 2).const_mul _).sub
      ((integrable_gaussianPDFReal 0 s.toNNReal).const_mul _)
  rw [sharipovReducedPair_smul]
  have hsub_eq : (fun ξ ↦ MeasureTheory.globalMaxwellian ρ U θ ξ - f ξ) =
      fun ξ ↦ M3 ξ + (-f ξ) := funext fun ξ ↦ sub_eq_add_neg _ _
  rw [hsub_eq]
  have hf0_neg : Integrable (fun ξz ↦ Real.exp (-ξz ^ 2) * (-f (planarLift3D ξ2 ξz))) := by
    simpa [mul_neg] using hf0.neg
  have hf2_neg : Integrable (fun ξz ↦
      (ξz ^ 2 - 1 / 2) * Real.exp (-ξz ^ 2) * (-f (planarLift3D ξ2 ξz))) := by
    simpa [mul_neg] using hf2.neg
  rw [sharipovReducedPair_add hM_int hf0_neg hM_sq hf2_neg]
  have hneg : sharipovReducedPair (fun ξ ↦ -f ξ) ξ2 =
      (-(sharipovReducedPair f ξ2).1, -(sharipovReducedPair f ξ2).2) := by
    simpa using sharipovReducedPair_smul (-1) f ξ2
  rw [hneg, sharipovReducedPair_globalMaxwellian hθ hU2 ξ2]
  simp only [sub_eq_add_neg]

end Papers.arxiv_2206_00572
