module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.MultiscaleBasis

import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Global Energy Projection Error Estimate (Lemma 4.1)

This module formalizes Lemma 4.1 of Lina Zhao and Eric Chung, "Constraint energy minimizing
generalized multiscale finite element method for convection diffusion equation"
(`arXiv:2203.16035`), establishing the spectral convergence rate of the global energy projection
`ũ ∈ V_glo` in the energy norm.

## Main declarations

* `Papers.arxiv_2203_16035.ConvectionDiffusionPDE.weightedSourceNorm`: weighted `L²(Ω)` source
  norm `‖κ^{-1/2} |β|^{-1} f‖_{L²(Ω)}`.
* `Papers.arxiv_2203_16035.ConvectionDiffusionPDE.weightedGradNorm`: weighted `L²(Ω)` gradient
  norm `‖κ^{-1/2} ∇u‖_{L²(Ω)}`.
* `LocalSpectralSystem.energyNorm_sub_energyProjection_le`: Lemma 4.1 bounding `‖u - ũ‖_a` by
  `H Λ^{-1/2} (‖κ^{-1/2} |β|^{-1} f‖_{L²(Ω)} + ‖κ^{-1/2} ∇u‖_{L²(Ω)})`.

## Source correspondence

* `paper2.tex`:
  * Section 4, Lemma 4.1:
    `ConvectionDiffusionPDE.weightedSourceNorm`, `ConvectionDiffusionPDE.weightedGradNorm`,
    `LocalSpectralSystem.energyNorm_sub_energyProjection_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

namespace ConvectionDiffusionPDE

variable (P : ConvectionDiffusionPDE)

/-- Weighted `L²(Ω)` source norm `‖κ^{-1/2} |β|^{-1} f‖_{L²(Ω)}` (Lemma 4.1). -/
def weightedSourceNorm (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : ℝ :=
  Real.sqrt (∫ x in P.Omega, (P.kappa x)⁻¹ * (‖P.beta x‖ ^ 2)⁻¹ * f x ^ 2)

/-- Weighted `L²(Ω)` gradient norm `‖κ^{-1/2} ∇u‖_{L²(Ω)}` (Lemma 4.1). -/
def weightedGradNorm (u : H10 P.Omega) : ℝ :=
  Real.sqrt (∫ x in P.Omega,
    (P.kappa x)⁻¹ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2)

theorem weightedSourceNorm_nonneg (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    0 ≤ P.weightedSourceNorm f :=
  Real.sqrt_nonneg _

theorem weightedGradNorm_nonneg (u : H10 P.Omega) :
    0 ≤ P.weightedGradNorm u :=
  Real.sqrt_nonneg _

private theorem integrable_weightedSourceNorm_sq
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    Integrable (fun x ↦ (P.kappa x)⁻¹ * (‖P.beta x‖ ^ 2)⁻¹ * f x ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ (P.kappa x)⁻¹ * (‖P.beta x‖ ^ 2)⁻¹ * f x ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) :=
    (P.hkappa_meas.aemeasurable.inv.mul
      (P.hbeta_meas.norm.pow 2).aemeasurable.inv).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).pow 2)
  refine (Lp.memLp f).integrable_sq.mono' hmeas ?_
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk1 : 1 ≤ P.kappa x := le_trans P.hkappa0 (P.hkappa_bounds x hxO).1
  have hb1 : 1 ≤ ‖P.beta x‖ := le_trans P.hbeta0 (P.hbeta_bounds x hxO).1
  have hk_inv : (P.kappa x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hb_inv : (‖P.beta x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
  have hk_nonneg : 0 ≤ (P.kappa x)⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hk1)
  have hb_nonneg : 0 ≤ (‖P.beta x‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (P.kappa x)⁻¹ * (‖P.beta x‖ ^ 2)⁻¹ * f x ^ 2 ≤ 1 * 1 * f x ^ 2 := by gcongr
    _ = f x ^ 2 := by ring

private theorem integrable_weightedGradNorm_sq (u : H10 P.Omega) :
    Integrable
      (fun x ↦ (P.kappa x)⁻¹ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (P.kappa x)⁻¹ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) :=
    P.hkappa_meas.aemeasurable.inv.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)
  have hgrad_sq :=
    (Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2))).norm.integrable_sq
  refine hgrad_sq.mono' hmeas ?_
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk1 : 1 ≤ P.kappa x := le_trans P.hkappa0 (P.hkappa_bounds x hxO).1
  have hk_inv : (P.kappa x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
  have hk_nonneg : 0 ≤ (P.kappa x)⁻¹ := inv_nonneg.mpr (le_trans zero_le_one hk1)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    (P.kappa x)⁻¹ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 ≤
        1 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := by gcongr
    _ = ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := one_mul _

theorem weightedSourceNorm_sq (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    P.weightedSourceNorm f ^ 2 =
      ∫ x in P.Omega, (P.kappa x)⁻¹ * (‖P.beta x‖ ^ 2)⁻¹ * f x ^ 2 := by
  refine Real.sq_sqrt (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk_nonneg : 0 ≤ (P.kappa x)⁻¹ :=
    inv_nonneg.mpr (le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1)
  have hb_nonneg : 0 ≤ (‖P.beta x‖ ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  positivity

theorem weightedGradNorm_sq (u : H10 P.Omega) :
    P.weightedGradNorm u ^ 2 =
      ∫ x in P.Omega,
        (P.kappa x)⁻¹ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := by
  refine Real.sq_sqrt (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hk_nonneg : 0 ≤ (P.kappa x)⁻¹ :=
    inv_nonneg.mpr (le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1)
  positivity

/-- Elementary `L²` Cauchy-Schwarz inequality `(∫_Ω A B)² ≤ (∫_Ω A²)(∫_Ω B²)` for
`A, B ∈ L²(Ω)`. -/
private theorem sq_integral_mul_le_of_integrable_sq {A B : Domain2D → ℝ}
    (hA : Integrable (fun x ↦ A x ^ 2) (volume.restrict (P.Omega : Set Domain2D)))
    (hB : Integrable (fun x ↦ B x ^ 2) (volume.restrict (P.Omega : Set Domain2D)))
    (hAB : Integrable (fun x ↦ A x * B x) (volume.restrict (P.Omega : Set Domain2D))) :
    (∫ x in P.Omega, A x * B x) ^ 2 ≤
      (∫ x in P.Omega, A x ^ 2) * (∫ x in P.Omega, B x ^ 2) := by
  have hquad : ∀ t : ℝ,
      0 ≤ (∫ x in P.Omega, A x ^ 2) +
        2 * t * (∫ x in P.Omega, A x * B x) +
        t ^ 2 * (∫ x in P.Omega, B x ^ 2) := by
    intro t
    have hint : (∫ x in P.Omega, (A x + t * B x) ^ 2) =
        (∫ x in P.Omega, A x ^ 2) +
          2 * t * (∫ x in P.Omega, A x * B x) +
          t ^ 2 * (∫ x in P.Omega, B x ^ 2) := by
      calc
        (∫ x in P.Omega, (A x + t * B x) ^ 2) =
            ∫ x in P.Omega, (A x ^ 2 + 2 * t * (A x * B x)) + t ^ 2 * B x ^ 2 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          ring
        _ = (∫ x in P.Omega, (A x ^ 2 + 2 * t * (A x * B x))) +
              (∫ x in P.Omega, t ^ 2 * B x ^ 2) :=
          integral_add (hA.add (hAB.const_mul (2 * t))) (hB.const_mul (t ^ 2))
        _ = (∫ x in P.Omega, A x ^ 2) + 2 * t * (∫ x in P.Omega, A x * B x) +
              t ^ 2 * (∫ x in P.Omega, B x ^ 2) := by
          rw [integral_add hA (hAB.const_mul (2 * t)), integral_const_mul, integral_const_mul]
    rw [← hint]
    exact integral_nonneg fun x ↦ sq_nonneg _
  by_cases hB0 : (∫ x in P.Omega, B x ^ 2) = 0
  · by_contra hne
    push Not at hne
    have hAB0 : (∫ x in P.Omega, A x * B x) ≠ 0 := by
      intro h0
      rw [h0, sq, zero_mul, hB0, mul_zero] at hne
      exact lt_irrefl 0 hne
    have hneg := hquad (-((∫ x in P.Omega, A x ^ 2) + 1) / (2 * (∫ x in P.Omega, A x * B x)))
    rw [hB0, mul_zero, add_zero] at hneg
    have halg : (∫ x in P.Omega, A x ^ 2) +
        2 * (-((∫ x in P.Omega, A x ^ 2) + 1) / (2 * (∫ x in P.Omega, A x * B x))) *
          (∫ x in P.Omega, A x * B x) = -1 := by
      field_simp [hAB0]
      ring
    linarith
  · have hB_pos : 0 < ∫ x in P.Omega, B x ^ 2 :=
      lt_of_le_of_ne (integral_nonneg fun x ↦ sq_nonneg _) (Ne.symm hB0)
    have hmin := hquad (-(∫ x in P.Omega, A x * B x) / (∫ x in P.Omega, B x ^ 2))
    have halg : (∫ x in P.Omega, B x ^ 2) * ((∫ x in P.Omega, A x ^ 2) +
        2 * (-(∫ x in P.Omega, A x * B x) / (∫ x in P.Omega, B x ^ 2)) *
          (∫ x in P.Omega, A x * B x) +
        (-(∫ x in P.Omega, A x * B x) / (∫ x in P.Omega, B x ^ 2)) ^ 2 *
          (∫ x in P.Omega, B x ^ 2)) =
        (∫ x in P.Omega, A x ^ 2) * (∫ x in P.Omega, B x ^ 2) -
          (∫ x in P.Omega, A x * B x) ^ 2 := by
      field_simp [hB_pos.ne']
      ring
    nlinarith

private theorem integrable_of_ae_eq {f g : Domain2D → ℝ}
    (hf : Integrable f (volume.restrict (P.Omega : Set Domain2D)))
    (hfg : f =ᵐ[volume.restrict (P.Omega : Set Domain2D)] g) :
    Integrable g (volume.restrict (P.Omega : Set Domain2D)) :=
  hf.congr hfg

private theorem integral_mono_of_ae {f g : Domain2D → ℝ}
    (hf : Integrable f (volume.restrict (P.Omega : Set Domain2D)))
    (hg : Integrable g (volume.restrict (P.Omega : Set Domain2D)))
    (hfg : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D), f x ≤ g x) :
    (∫ x in P.Omega, f x) ≤ ∫ x in P.Omega, g x :=
  integral_mono_ae hf hg hfg

private theorem abs_integral_le_mul_of_sq_bounds
    {F A B : Domain2D → ℝ} {cA cB : ℝ}
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hA_int : Integrable (fun x ↦ A x ^ 2) (volume.restrict (P.Omega : Set Domain2D)))
    (hB_int : Integrable (fun x ↦ B x ^ 2) (volume.restrict (P.Omega : Set Domain2D)))
    (hAB_int : Integrable (fun x ↦ A x * B x) (volume.restrict (P.Omega : Set Domain2D)))
    (hF_le : |∫ x in P.Omega, F x| ≤ ∫ x in P.Omega, A x * B x)
    (hA_eq : (∫ x in P.Omega, A x ^ 2) = cA ^ 2)
    (hB_eq : (∫ x in P.Omega, B x ^ 2) = cB ^ 2) :
    |∫ x in P.Omega, F x| ≤ cA * cB := by
  have hcs := P.sq_integral_mul_le_of_integrable_sq hA_int hB_int hAB_int
  have hsq : |∫ x in P.Omega, F x| ^ 2 ≤ (cA * cB) ^ 2 := by
    calc
      |∫ x in P.Omega, F x| ^ 2 ≤ (∫ x in P.Omega, A x * B x) ^ 2 :=
        sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg _),
          abs_of_nonneg (le_trans (abs_nonneg _) hF_le)])
      _ ≤ (∫ x in P.Omega, A x ^ 2) * (∫ x in P.Omega, B x ^ 2) := hcs
      _ = cA ^ 2 * cB ^ 2 := by rw [hA_eq, hB_eq]
      _ = (cA * cB) ^ 2 := by ring
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq (mul_nonneg hcA hcB)]
  exact Real.sqrt_le_sqrt hsq

end ConvectionDiffusionPDE

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

private theorem integrable_kappa_beta_sq_mul_value_sq (w : H10 P.Omega) :
    Integrable (fun x ↦ P.kappa x * ‖P.beta x‖ ^ 2 *
      TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) := by
  have hcoeff_meas : AEStronglyMeasurable (fun x ↦ P.kappa x * ‖P.beta x‖ ^ 2)
      (volume.restrict (P.Omega : Set Domain2D)) :=
    P.hkappa_meas.mul (P.hbeta_meas.norm.pow 2)
  have hmul :=
    (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))).integrable_sq.bdd_mul
      (c := max P.kappa1 0 * max P.beta1 0 ^ 2) hcoeff_meas (by
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk := P.hkappa_bounds x hxO
    have hb := P.hbeta_bounds x hxO
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hk.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      P.kappa x * ‖P.beta x‖ ^ 2 ≤ max P.kappa1 0 * max P.beta1 0 ^ 2 := by
        gcongr
        · exact le_trans hk.2 (le_max_left _ _)
        · exact le_trans hb.2 (le_max_left _ _))
  exact hmul.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.mul_apply])

private theorem integral_kappa_beta_sq_mul_value_sq (w : H10 P.Omega) :
    (∫ x in P.Omega, P.kappa x * ‖P.beta x‖ ^ 2 *
      TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2) =
      G.meshSize ^ 2 * S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) ^ 2 := by
  rw [S.sNorm_sq, S.globalSBilin_eq_integral]
  have hH2 : (1 : ℝ) = G.meshSize ^ 2 * G.meshSize ^ (-2 : ℝ) := by
    have hpow : G.meshSize ^ (2 : ℝ) * G.meshSize ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_add G.hmeshSize]
      norm_num
    simpa only [Real.rpow_two] using hpow.symm
  have hint_eq :
      (∫ x in P.Omega, G.meshSize ^ 2 *
        (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2)) =
      G.meshSize ^ 2 *
        (∫ x in P.Omega, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x) := by
    rw [integral_const_mul]
    exact congrArg (G.meshSize ^ 2 * ·)
      (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring))
  calc
    (∫ x in P.Omega, P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2) =
        ∫ x in P.Omega, G.meshSize ^ 2 *
          (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      calc
        P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2 =
            1 * (P.kappa x * ‖P.beta x‖ ^ 2 *
              TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2) := (one_mul _).symm
        _ = G.meshSize ^ 2 *
              (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
                TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2) := by
            rw [hH2]
            ring
    _ = G.meshSize ^ 2 *
          ∫ x in P.Omega, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x *
              TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x := hint_eq

/-- Weighted Cauchy-Schwarz bound `|(f, w)| ≤ H ‖κ^{-1/2} |β|^{-1} f‖_{L²(Ω)} ‖w‖_s`. -/
theorem abs_integral_mul_le_weightedSourceNorm_mul_sNorm
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) (w : H10 P.Omega) :
    |∫ x in P.Omega, f x * TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
      G.meshSize * P.weightedSourceNorm f *
        S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := by
  let A : Domain2D → ℝ := fun x ↦ Real.sqrt (P.kappa x)⁻¹ * ‖P.beta x‖⁻¹ * |f x|
  let B : Domain2D → ℝ := fun x ↦
    Real.sqrt (P.kappa x) * ‖P.beta x‖ *
      |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x|
  have hAsq_ae : (fun x ↦ A x ^ 2) =ᵐ[volume.restrict (P.Omega : Set Domain2D)]
      fun x ↦ (P.kappa x)⁻¹ * (‖P.beta x‖ ^ 2)⁻¹ * f x ^ 2 := by
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk_nonneg : 0 ≤ (P.kappa x)⁻¹ :=
      inv_nonneg.mpr (le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1)
    dsimp only [A]
    rw [mul_pow, mul_pow, Real.sq_sqrt hk_nonneg, inv_pow, sq_abs]
  have hBsq_ae : (fun x ↦ B x ^ 2) =ᵐ[volume.restrict (P.Omega : Set Domain2D)]
      fun x ↦ P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2 := by
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1
    dsimp only [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt hk_nonneg, sq_abs]
  have hAB_ae : (fun x ↦ A x * B x) =ᵐ[volume.restrict (P.Omega : Set Domain2D)]
      fun x ↦ |f x * TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| := by
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk_pos : 0 < P.kappa x := lt_of_lt_of_le P.kappa0_pos (P.hkappa_bounds x hxO).1
    have hb_pos : 0 < ‖P.beta x‖ := lt_of_lt_of_le P.beta0_pos (P.hbeta_bounds x hxO).1
    dsimp only [A, B]
    rw [abs_mul]
    calc
      Real.sqrt (P.kappa x)⁻¹ * ‖P.beta x‖⁻¹ * |f x| *
          (Real.sqrt (P.kappa x) * ‖P.beta x‖ *
            |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x|) =
          (Real.sqrt (P.kappa x)⁻¹ * Real.sqrt (P.kappa x)) *
            (‖P.beta x‖⁻¹ * ‖P.beta x‖) *
            (|f x| * |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x|) := by ring
      _ = 1 * 1 * (|f x| * |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x|) := by
          have hk_sq : Real.sqrt (P.kappa x)⁻¹ * Real.sqrt (P.kappa x) = 1 := by
            rw [← Real.sqrt_mul (inv_nonneg.mpr hk_pos.le), inv_mul_cancel₀ hk_pos.ne',
              Real.sqrt_one]
          have hb_inv : ‖P.beta x‖⁻¹ * ‖P.beta x‖ = 1 := inv_mul_cancel₀ hb_pos.ne'
          rw [hk_sq, hb_inv]
      _ = |f x| * |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| := by ring
  have hA_int : Integrable (fun x ↦ A x ^ 2) (volume.restrict (P.Omega : Set Domain2D)) :=
    P.integrable_of_ae_eq (P.integrable_weightedSourceNorm_sq f) hAsq_ae.symm
  have hB_int : Integrable (fun x ↦ B x ^ 2) (volume.restrict (P.Omega : Set Domain2D)) :=
    P.integrable_of_ae_eq (integrable_kappa_beta_sq_mul_value_sq w) hBsq_ae.symm
  have hAB_int : Integrable (fun x ↦ A x * B x) (volume.restrict (P.Omega : Set Domain2D)) :=
    P.integrable_of_ae_eq ((Lp.memLp f).integrable_mul
      (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)))).norm hAB_ae.symm
  have hA_eq : (∫ x in P.Omega, A x ^ 2) = P.weightedSourceNorm f ^ 2 :=
    (integral_congr_ae hAsq_ae).trans (P.weightedSourceNorm_sq f).symm
  have hB_eq : (∫ x in P.Omega, B x ^ 2) =
      (G.meshSize * S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))) ^ 2 := by
    rw [(integral_congr_ae hBsq_ae).trans (S.integral_kappa_beta_sq_mul_value_sq w), mul_pow]
  have habs_le : |∫ x in P.Omega, f x * TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
      ∫ x in P.Omega, A x * B x := by
    rw [integral_congr_ae hAB_ae]
    exact abs_integral_le_integral_abs
  have hcs_bound := P.abs_integral_le_mul_of_sq_bounds (P.weightedSourceNorm_nonneg f)
    (mul_nonneg G.hmeshSize.le (S.sNorm_nonneg _)) hA_int hB_int hAB_int habs_le hA_eq hB_eq
  calc
    |∫ x in P.Omega, f x * TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
        P.weightedSourceNorm f *
          (G.meshSize * S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))) :=
      hcs_bound
    _ = G.meshSize * P.weightedSourceNorm f *
          S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := by ring

private theorem integrable_beta_dot_grad_mul_value (u w : H10 P.Omega) :
    Integrable (fun x ↦
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x)
      (volume.restrict (P.Omega : Set Domain2D)) := by
  have hmeas : AEStronglyMeasurable (fun x ↦
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x)
      (volume.restrict (P.Omega : Set Domain2D)) :=
    ((Lp.aestronglyMeasurable
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2))).inner P.hbeta_meas).mul
      (Lp.aestronglyMeasurable (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)))
  have hgrad_w :=
    ((Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2))).norm.integrable_mul
      (Lp.memLp (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)))).norm.const_mul
      (max P.beta1 0)
  refine hgrad_w.mono' hmeas ?_
  filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
  have hb := P.hbeta_bounds x hxO
  have hinner : |P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x| ≤
      ‖P.beta x‖ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ :=
    (abs_real_inner_le_norm (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x)
      (P.beta x)).trans_eq (mul_comm _ _)
  dsimp only [Pi.mul_apply]
  have hnorm_inner : ‖‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ *
      TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x‖ =
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ *
        |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
  rw [Real.norm_eq_abs, abs_mul, hnorm_inner]
  have h1 : |P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x| *
        |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
        (‖P.beta x‖ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖) *
          |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| :=
    mul_le_mul_of_nonneg_right hinner (abs_nonneg _)
  have h2 : (‖P.beta x‖ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖) *
        |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
        (max P.beta1 0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖) *
          |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_trans hb.2 (le_max_left _ _)) (norm_nonneg _))
      (abs_nonneg _)
  calc
    |P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x| *
        |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
        (‖P.beta x‖ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖) *
          |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| := h1
    _ ≤ (max P.beta1 0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖) *
          |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| := h2
    _ = max P.beta1 0 *
          (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ *
            |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x|) := by ring

/-- Weighted Cauchy-Schwarz bound `|(β · ∇u, w)| ≤ H ‖κ^{-1/2} ∇u‖_{L²(Ω)} ‖w‖_s`. -/
theorem abs_integral_beta_dot_grad_mul_le_weightedGradNorm_mul_sNorm
    (u w : H10 P.Omega) :
    |∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
      G.meshSize * P.weightedGradNorm u *
        S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := by
  let A : Domain2D → ℝ := fun x ↦
    Real.sqrt (P.kappa x)⁻¹ *
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖
  let B : Domain2D → ℝ := fun x ↦
    Real.sqrt (P.kappa x) * ‖P.beta x‖ *
      |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x|
  have hAsq_ae : (fun x ↦ A x ^ 2) =ᵐ[volume.restrict (P.Omega : Set Domain2D)]
      fun x ↦ (P.kappa x)⁻¹ *
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk_nonneg : 0 ≤ (P.kappa x)⁻¹ :=
      inv_nonneg.mpr (le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1)
    dsimp only [A]
    rw [mul_pow, Real.sq_sqrt hk_nonneg]
  have hBsq_ae : (fun x ↦ B x ^ 2) =ᵐ[volume.restrict (P.Omega : Set Domain2D)]
      fun x ↦ P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x ^ 2 := by
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le (P.hkappa_bounds x hxO).1
    dsimp only [B]
    rw [mul_pow, mul_pow, Real.sq_sqrt hk_nonneg, sq_abs]
  have hA_int : Integrable (fun x ↦ A x ^ 2) (volume.restrict (P.Omega : Set Domain2D)) :=
    P.integrable_of_ae_eq (P.integrable_weightedGradNorm_sq u) hAsq_ae.symm
  have hB_int : Integrable (fun x ↦ B x ^ 2) (volume.restrict (P.Omega : Set Domain2D)) :=
    P.integrable_of_ae_eq (integrable_kappa_beta_sq_mul_value_sq w) hBsq_ae.symm
  have hAB_int : Integrable (fun x ↦ A x * B x) (volume.restrict (P.Omega : Set Domain2D)) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ A x * B x)
        (volume.restrict (P.Omega : Set Domain2D)) := by
      have hA_m : AEStronglyMeasurable A (volume.restrict (P.Omega : Set Domain2D)) :=
        (Real.continuous_sqrt.comp_aestronglyMeasurable
          P.hkappa_meas.aemeasurable.inv.aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable
            (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2))).norm
      have hB_m : AEStronglyMeasurable B (volume.restrict (P.Omega : Set Domain2D)) :=
        ((Real.continuous_sqrt.comp_aestronglyMeasurable P.hkappa_meas).mul
          P.hbeta_meas.norm).mul
          (Lp.aestronglyMeasurable (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))).norm
      exact hA_m.mul hB_m
    refine (hA_int.add hB_int).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    have hAnonneg : 0 ≤ A x := by
      dsimp only [A]
      positivity
    have hBnonneg : 0 ≤ B x := by
      dsimp only [B]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hAnonneg hBnonneg)]
    nlinarith [sq_nonneg (A x - B x)]
  have hA_eq : (∫ x in P.Omega, A x ^ 2) = P.weightedGradNorm u ^ 2 :=
    (integral_congr_ae hAsq_ae).trans (P.weightedGradNorm_sq u).symm
  have hB_eq : (∫ x in P.Omega, B x ^ 2) =
      (G.meshSize * S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))) ^ 2 := by
    rw [(integral_congr_ae hBsq_ae).trans (S.integral_kappa_beta_sq_mul_value_sq w), mul_pow]
  have habs_le : |∫ x in P.Omega,
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
      ∫ x in P.Omega, A x * B x := by
    calc
      |∫ x in P.Omega,
          (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
          ∫ x in P.Omega,
            |(P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
              TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ x in P.Omega, A x * B x := by
        refine P.integral_mono_of_ae (integrable_beta_dot_grad_mul_value u w).norm hAB_int ?_
        filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
        have hk_pos : 0 < P.kappa x := lt_of_lt_of_le P.kappa0_pos (P.hkappa_bounds x hxO).1
        rw [abs_mul]
        dsimp only [A, B]
        have hinner : |P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x| ≤
            ‖P.beta x‖ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ :=
          (abs_real_inner_le_norm (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x)
            (P.beta x)).trans_eq (mul_comm _ _)
        calc
          |P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x| *
              |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
              (‖P.beta x‖ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖) *
                |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| :=
            mul_le_mul_of_nonneg_right hinner (abs_nonneg _)
          _ = (Real.sqrt (P.kappa x)⁻¹ * Real.sqrt (P.kappa x)) *
                (‖P.beta x‖ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ *
                  |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x|) := by
            have hk_sq : Real.sqrt (P.kappa x)⁻¹ * Real.sqrt (P.kappa x) = 1 := by
              rw [← Real.sqrt_mul (inv_nonneg.mpr hk_pos.le), inv_mul_cancel₀ hk_pos.ne',
                Real.sqrt_one]
            rw [hk_sq, one_mul]
          _ = Real.sqrt (P.kappa x)⁻¹ *
                ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ *
                (Real.sqrt (P.kappa x) * ‖P.beta x‖ *
                  |TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x|) := by ring
  have hcs_bound := P.abs_integral_le_mul_of_sq_bounds (P.weightedGradNorm_nonneg u)
    (mul_nonneg G.hmeshSize.le (S.sNorm_nonneg _)) hA_int hB_int hAB_int habs_le hA_eq hB_eq
  calc
    |∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x| ≤
        P.weightedGradNorm u *
          (G.meshSize * S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2))) :=
      hcs_bound
    _ = G.meshSize * P.weightedGradNorm u *
          S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := by ring

/-- **Lemma 4.1**: global energy projection error estimate
`‖u - ũ‖_a ≤ H Λ^{-1/2} (‖κ^{-1/2} |β|^{-1} f‖_{L²(Ω)} + ‖κ^{-1/2} ∇u‖_{L²(Ω)})`. -/
theorem energyNorm_sub_energyProjection_le
    {ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega}
    (hψ_glo : ∀ i j, S.IsGlobalMultiscaleBasis i j (ψ_glo i j))
    (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    P.energyNorm (P.weakSolution f - S.energyProjection ψ_glo (P.weakSolution f)) ≤
      G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
        (P.weightedSourceNorm f + P.weightedGradNorm (P.weakSolution f)) := by
  let u : H10 P.Omega := P.weakSolution f
  let ut : H10 P.Omega := S.energyProjection ψ_glo u
  set w : H10 P.Omega := u - ut
  have hw_ker : w ∈ S.auxKernel := S.sub_energyProjection_mem_auxKernel hψ_glo u
  have horth_ut : P.diffBilin ut w = 0 :=
    S.diffBilin_eq_zero_of_mem_globalMultiscaleSubmodule hψ_glo
      (S.energyProjection_mem ψ_glo u) hw_ker
  have ha_id : P.energyNorm w ^ 2 =
      (∫ x in P.Omega, f x * TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x) -
        (∫ x in P.Omega,
          (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
            TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x) := by
    rw [P.energyNorm_sq]
    have hsub : P.diffBilin w w = P.diffBilin u w - P.diffBilin ut w :=
      P.diffBilin_sub_left u ut w
    have hweak := P.weakSolution_spec f w
    rw [P.convDiffBilin_eq_diffBilin_add] at hweak
    linarith
  have hrhs_le : P.energyNorm w ^ 2 ≤
      G.meshSize * (P.weightedSourceNorm f + P.weightedGradNorm u) *
        S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := by
    have h1 := le_abs_self
      (∫ x in P.Omega, f x * TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x)
    have h2 := neg_le_abs
      (∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x)
    have hcs1 := S.abs_integral_mul_le_weightedSourceNorm_mul_sNorm f w
    have hcs2 := S.abs_integral_beta_dot_grad_mul_le_weightedGradNorm_mul_sNorm u w
    linarith [ha_id]
  have hs_le : S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) ≤
      S.spectralGap ^ (-(1 / 2 : ℝ)) * P.energyNorm w := by
    have hsq := S.sNorm_sq_le_inv_spectralGap_mul_energyNorm_sq hw_ker
    have hlam_nonneg : 0 ≤ S.spectralGap ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg S.hspectralGap_pos.le _
    have hlam_sq : (S.spectralGap ^ (-(1 / 2 : ℝ))) ^ 2 = S.spectralGap⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul S.hspectralGap_pos.le]
      norm_num [Real.rpow_neg_one]
    have hsq2 : S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) ^ 2 ≤
        (S.spectralGap ^ (-(1 / 2 : ℝ)) * P.energyNorm w) ^ 2 := by
      rw [mul_pow, hlam_sq]
      exact hsq
    nlinarith [S.sNorm_nonneg (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)),
      P.energyNorm_nonneg w, mul_nonneg hlam_nonneg (P.energyNorm_nonneg w)]
  by_cases hw0 : P.energyNorm w = 0
  · rw [hw0]
    have hlam_nonneg : 0 ≤ S.spectralGap ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_nonneg S.hspectralGap_pos.le _
    have h1 := G.hmeshSize.le
    have h2 := P.weightedSourceNorm_nonneg f
    have h3 := P.weightedGradNorm_nonneg u
    positivity
  · have hw_pos : 0 < P.energyNorm w := lt_of_le_of_ne (P.energyNorm_nonneg w) (Ne.symm hw0)
    have hC_nonneg : 0 ≤ G.meshSize * (P.weightedSourceNorm f + P.weightedGradNorm u) := by
      have h1 := G.hmeshSize.le
      have h2 := P.weightedSourceNorm_nonneg f
      have h3 := P.weightedGradNorm_nonneg u
      positivity
    have hmul : P.energyNorm w ^ 2 ≤
        (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
          (P.weightedSourceNorm f + P.weightedGradNorm u)) * P.energyNorm w := by
      calc
        P.energyNorm w ^ 2 ≤
            G.meshSize * (P.weightedSourceNorm f + P.weightedGradNorm u) *
              S.sNorm (TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2)) := hrhs_le
        _ ≤ G.meshSize * (P.weightedSourceNorm f + P.weightedGradNorm u) *
              (S.spectralGap ^ (-(1 / 2 : ℝ)) * P.energyNorm w) := by gcongr
        _ = (G.meshSize * S.spectralGap ^ (-(1 / 2 : ℝ)) *
              (P.weightedSourceNorm f + P.weightedGradNorm u)) * P.energyNorm w := by ring
    refine le_of_mul_le_mul_right ?_ hw_pos
    simpa only [sq] using hmul

end LocalSpectralSystem

end Papers.arxiv_2203_16035
