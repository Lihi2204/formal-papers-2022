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
public import Papers.arxiv_2202_10906.EntropyTriangle
public import Papers.arxiv_2202_10906.HTheorem
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.MinimumEntropy
public import Papers.arxiv_2202_10906.ModelProperties
public import Papers.arxiv_2202_10906.ReducedEntropy
public import Papers.arxiv_2202_10906.ReducedModel
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Reduced ES-BGK H-Theorem and Equilibrium Characterization

Formalizes the reduced entropy monotonicity inequality, collision entropy dissipation, space-time
entropy balance, and Maxwellian equilibrium characterization (Section 6 `sec: r_esbgk`, Eqs.
`eq-hFGH`, `eq-Htheo-reduced`) of Mathiaud, Mieussens, and Pfeiffer (`arXiv:2202.10906v1`).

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

private lemma trace_inv_mul_three {M : Mat3} (hM : M.PosDef) :
    (∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * M a b) = 3 := by
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM.det_pos.ne'.isUnit
  have htr : (M⁻¹ * M).trace = 3 := by rw [hinv, Matrix.trace_one, Fintype.card_fin]; norm_num
  rw [← htr, Matrix.trace]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsym : M a b = M b a := hM.1.apply b a
  rw [hsym]

private lemma reduced_moments_eq {δ R T₀ ρ Ttr Trot Tvib : ℝ}
    (hδ : δ ≠ 0) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0) (hTvib : 0 < Tvib)
    {u : Vec3} {Θ : Mat3} (htrace : Θ.trace = 3 * R * Ttr) {F G H : Vec3 → ℝ}
    (hcov_int : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * F v))
    (hF_mass : ∫ v, F v = ρ)
    (hF_mom : ∀ a : Fin 3, ∫ v, v a * F v = ρ * u a)
    (hF_cov : ∀ a b : Fin 3, ∫ v, (v a - u a) * (v b - u b) * F v = ρ * Θ a b)
    (hG_rot : ∫ v, G v = ρ * eRot δ R Trot)
    (hH_vib : ∫ v, H v = ρ * eVib R T₀ Tvib) :
    reducedMassDensity F = ρ ∧ reducedBulkVelocity F = u ∧ reducedTempTensor F = Θ ∧
      reducedTrTemp R F = Ttr ∧ reducedRotTemp δ R F G = Trot ∧
      reducedVibTemp R T₀ F H = Tvib := by
  have hm : reducedMassDensity F = ρ := by rw [reducedMassDensity_apply, hF_mass]
  have hu : reducedBulkVelocity F = u := by
    ext a; rw [reducedBulkVelocity_apply, hm, reducedMomentumDensity_apply, hF_mom a,
      inv_mul_cancel_left₀ hρ]
  have hΘ_F : reducedTempTensor F = Θ := by
    ext a b; rw [reducedTempTensor_apply, hm, reducedPressureTensor_apply, hu, hF_cov a b,
      inv_mul_cancel_left₀ hρ]
  have htr_tr : ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * F v = (1 / 2) * (ρ * Θ.trace) := by
    have hsq : (fun v ↦ (1 / 2) * ‖v - u‖ ^ 2 * F v) = fun v ↦
        (1 / 2) * ((v 0 - u 0) * (v 0 - u 0) * F v + (v 1 - u 1) * (v 1 - u 1) * F v +
          (v 2 - u 2) * (v 2 - u 2) * F v) := by
      ext v; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply]; ring
    have ha := integral_add (hcov_int 0 0) (hcov_int 1 1)
    have hb := integral_add ((hcov_int 0 0).add (hcov_int 1 1)) (hcov_int 2 2)
    simp only [Pi.add_apply] at ha hb
    rw [hsq, integral_const_mul, hb, ha, hF_cov 0 0, hF_cov 1 1, hF_cov 2 2,
      Matrix.trace, Fin.sum_univ_three]
    simp only [Matrix.diag_apply]
    ring
  have hTtr_F : reducedTrTemp R F = Ttr := by
    rw [reducedTrTemp_apply, reducedSpecificTrEnergy_apply, hm, hu, htr_tr, htrace, eTrInv_apply]
    field_simp [hρ, hR.ne']
  have hTrot_F : reducedRotTemp δ R F G = Trot := by
    rw [reducedRotTemp_apply, reducedSpecificRotEnergy_apply, hm, hG_rot,
      inv_mul_cancel_left₀ hρ, eRotInv_eRot hδ hR.ne']
  have hTvib_F : reducedVibTemp R T₀ F H = Tvib := by
    rw [reducedVibTemp_apply, reducedSpecificVibEnergy_apply, hm, hH_vib,
      inv_mul_cancel_left₀ hρ, eVibInv_eVib hR hT₀ hTvib]
  exact ⟨hm, hu, hΘ_F, hTtr_F, hTrot_F, hTvib_F⟩

/-- Reduced entropy monotonicity `ℋ(𝒢_{red}[F, G, H]) ≤ ℋ(F, G, H)` for any positive reduced
triple `(F, G, H)` realized under the H-theorem conditions (Section 6, `eq-Htheo-reduced`). -/
theorem reducedEntropy_esbgkTarget_le {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {F G H : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 ≤ τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hF_pos : ∀ v, 0 < F v) (hG_pos : ∀ v, 0 < G v) (hH_pos : ∀ v, 0 < H v)
    (hF_int : Integrable F)
    (hG_int : Integrable G)
    (hH_int : Integrable H)
    (hcov_int : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * F v))
    (hF_mass : ∫ v, F v = ρ)
    (hF_mom : ∀ a : Fin 3, ∫ v, v a * F v = ρ * u a)
    (hF_cov : ∀ a b : Fin 3, ∫ v, (v a - u a) * (v b - u b) * F v = ρ * Θ a b)
    (hG_rot : ∫ v, G v = ρ * eRot δ R Trot)
    (hH_vib : ∫ v, H v = ρ * eVib R T₀ Tvib)
    (hEnt_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀ (F v) (G v) (H v))) :
    reducedEntropy δ R T₀
      (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H)
      (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H)
      (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H) ≤
      reducedEntropy δ R T₀ F G H := by
  obtain ⟨hmass_F, hvel_F, hΘ_F, hTtr_F, hTrot_F, hTvib_F⟩ :=
    reduced_moments_eq hδ.ne' hR hT₀ hρ.ne' hTvib htrace hcov_int hF_mass hF_mom hF_cov
      hG_rot hH_vib
  set TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
  set TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  set TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  set PiMat := relaxationTensorPi R Pr Ttr TtrRel Θ
  obtain ⟨hTrotRel, hTvibRel, _⟩ :=
    relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hener
  have hPiMat : PiMat.PosDef :=
    relaxationTensorPi_posDef hδ hR hT₀ hTtr hTrot hTvib hτ hZrot hZvib hτc hPr hΘ htrace
      hener hpi
  set FT := reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H
  set GT := reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H
  set HT := reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H
  have hFT_eq : FT = esbgkGaussianTr ρ u PiMat := by
    ext v; dsimp [FT]; rw [reducedTargetTr_apply, hmass_F, hvel_F, hΘ_F, hTtr_F, hTrot_F, hTvib_F]
  have hGT_eq : GT = fun v ↦ eRot δ R TrotRel * esbgkGaussianTr ρ u PiMat v := by
    ext v; dsimp [GT]; rw [reducedTargetRot_apply, hTtr_F, hTrot_F, ← hFT_eq]
  have hHT_eq : HT = fun v ↦ eVib R T₀ TvibRel * esbgkGaussianTr ρ u PiMat v := by
    ext v; dsimp [HT]; rw [reducedTargetVib_apply, hTtr_F, hTvib_F, ← hFT_eq]
  have hS_le : minEntropyValue δ R T₀ ρ PiMat TrotRel TvibRel ≤
      minEntropyValue δ R T₀ ρ Θ Trot Tvib :=
    minEntropyValue_esbgkTarget_le hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ hZrot hZvib hτc hPr
      hener hpi hZ hΘ htrace
  set F_star := esbgkGaussianTr ρ u Θ
  set G_star : Vec3 → ℝ := fun v ↦ eRot δ R Trot * F_star v
  set H_star : Vec3 → ℝ := fun v ↦ eVib R T₀ Tvib * F_star v
  have hdet2pi_Θ : 0 < ((2 * Real.pi) • Θ).det := by
    rw [Matrix.det_smul, Fintype.card_fin]; have := hΘ.det_pos; positivity
  have hF_star_pos : ∀ v, 0 < F_star v := fun v ↦ by
    dsimp [F_star]; rw [esbgkGaussianTr_eq_formula ρ u hΘ v]; positivity
  have hG_star_pos : ∀ v, 0 < G_star v := fun v ↦ mul_pos (eRot_pos hδ hR hTrot) (hF_star_pos v)
  have hH_star_pos : ∀ v, 0 < H_star v := fun v ↦ mul_pos (eVib_pos hR hT₀ hTvib) (hF_star_pos v)
  have heval_gauss : ∀ {M : Mat3} (hM : M.PosDef) {T₂ T₃ : ℝ} (hT₂ : 0 < T₂) (hT₃ : 0 < T₃),
      Integrable (fun v ↦ reducedEntropyDensity δ R T₀ (esbgkGaussianTr ρ u M v)
        (eRot δ R T₂ * esbgkGaussianTr ρ u M v) (eVib R T₀ T₃ * esbgkGaussianTr ρ u M v)) ∧
      ∫ v, reducedEntropyDensity δ R T₀ (esbgkGaussianTr ρ u M v)
        (eRot δ R T₂ * esbgkGaussianTr ρ u M v) (eVib R T₀ T₃ * esbgkGaussianTr ρ u M v) =
        minEntropyValue δ R T₀ ρ M T₂ T₃ +
          (1 + δ / 2 + Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (δ / 2)) * ρ := by
    intro M hM T₂ T₃ hT₂ hT₃
    set g := esbgkGaussianTr ρ u M
    have hg_int : Integrable g := integrable_esbgkGaussianTr ρ u hM
    have hg_out : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * g v) :=
      fun a b ↦ by
        have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hM u
        have hid : MemLp id 2 (multivariateGaussian u M) := IsGaussian.memLp_two_id
        have hab := ((hid.eval_piLp a).sub (memLp_const (u a))).integrable_mul
          ((hid.eval_piLp b).sub (memLp_const (u b)))
        rw [hm, integrable_withDensity_iff
          (TauCeti.Probability.measurable_multivariateGaussianPDF u M)
          (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u M))]
          at hab
        simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hab
        rw [show (fun v : Vec3 ↦ (v a - u a) * (v b - u b) * g v) =
            fun v ↦ ρ * ((v a - u a) * (v b - u b) *
              TauCeti.Probability.multivariateGaussianPDFReal u M v) by
          ext v; dsimp [g]; rw [esbgkGaussianTr_apply]; ring]
        exact hab.const_mul ρ
    have hg_quad : Integrable (fun v ↦ ⟪v - u, M⁻¹.toEuclideanLin (v - u)⟫ * g v) := by
      have hpt : (fun v : Vec3 ↦ ⟪v - u, M⁻¹.toEuclideanLin (v - u)⟫ * g v) =
          fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3,
            M⁻¹ a b * ((v a - u a) * (v b - u b) * g v) := by
        ext v
        have hinner : ⟪v - u, M⁻¹.toEuclideanLin (v - u)⟫ =
            ∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * ((v a - u a) * (v b - u b)) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (M⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
            ∑ b : Fin 3, M⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
          have hmul : (M⁻¹.toEuclideanLin (v - u)).ofLp a =
              ∑ b : Fin 3, M⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
          rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hinner, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hpt]
      exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (hg_out a b).const_mul (M⁻¹ a b)
    have hg_quad_val : ∫ v, ⟪v - u, M⁻¹.toEuclideanLin (v - u)⟫ * g v = 3 * ρ := by
      have hpt : (fun v : Vec3 ↦ ⟪v - u, M⁻¹.toEuclideanLin (v - u)⟫ * g v) =
          fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3,
            M⁻¹ a b * ((v a - u a) * (v b - u b) * g v) := by
        ext v
        have hinner : ⟪v - u, M⁻¹.toEuclideanLin (v - u)⟫ =
            ∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * ((v a - u a) * (v b - u b)) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (M⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
            ∑ b : Fin 3, M⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
          have hmul : (M⁻¹.toEuclideanLin (v - u)).ofLp a =
              ∑ b : Fin 3, M⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
          rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hinner, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hpt, integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ (hg_out a b).const_mul (M⁻¹ a b)]
      simp_rw [integral_finsetSum Finset.univ fun b _ ↦ (hg_out _ b).const_mul (M⁻¹ _ b),
        integral_const_mul]
      dsimp only [g]
      simp_rw [integral_outer_esbgkGaussianTr ρ u hM]
      have htr_sum : (∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * M a b) = 3 :=
        trace_inv_mul_three hM
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * (ρ * M a b)) =
          ρ * ∑ a : Fin 3, ∑ b : Fin 3, M⁻¹ a b * M a b := by
        simp only [Fin.sum_univ_three]; ring
      rw [hsum, htr_sum]; ring
    have hdet2pi : 0 < ((2 * Real.pi) • M).det := by
      rw [Matrix.det_smul, Fintype.card_fin]; have := hM.det_pos; positivity
    let c₀ : ℝ := Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log M.det -
      (sRot δ R (eRot δ R T₂) + sVib R T₀ (eVib R T₀ T₃)) / R
    have hpt_dens : (fun v ↦ reducedEntropyDensity δ R T₀ (g v) (eRot δ R T₂ * g v)
          (eVib R T₀ T₃ * g v)) =
        fun v ↦ c₀ * g v - (1 / 2) * (⟪v - u, M⁻¹.toEuclideanLin (v - u)⟫ * g v) := by
      ext v
      have hgv : 0 < g v := by dsimp [g]; rw [esbgkGaussianTr_eq_formula ρ u hM v]; positivity
      have her_pos : 0 < eRot δ R T₂ := eRot_pos hδ hR hT₂
      have hev_pos : 0 < eVib R T₀ T₃ := eVib_pos hR hT₀ hT₃
      rw [reducedEntropyDensity_eq_internalEntropy hδ hR hT₀ hgv (mul_pos her_pos hgv)
        (mul_pos hev_pos hgv),
        mul_div_cancel_right₀ _ hgv.ne', mul_div_cancel_right₀ _ hgv.ne']
      have hlog_g : Real.log (g v) = Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) -
          (1 / 2) * Real.log M.det - (1 / 2) * ⟪v - u, M⁻¹.toEuclideanLin (v - u)⟫ := by
        dsimp [g]
        rw [esbgkGaussianTr_eq_formula ρ u hM v,
          Real.log_mul (div_pos hρ (Real.sqrt_pos.mpr hdet2pi)).ne' (Real.exp_pos _).ne',
          Real.log_div hρ.ne' (Real.sqrt_pos.mpr hdet2pi).ne', Real.log_exp,
          Matrix.det_smul, Fintype.card_fin,
          Real.log_sqrt (mul_nonneg (by positivity) hM.det_pos.le),
          Real.log_mul (by positivity) hM.det_pos.ne', Real.log_pow, Nat.cast_ofNat]; ring
      rw [hlog_g]; dsimp only [c₀]; ring
    rw [hpt_dens]
    refine ⟨(hg_int.const_mul c₀).sub (hg_quad.const_mul (1 / 2)), ?_⟩
    rw [integral_sub (hg_int.const_mul c₀) (hg_quad.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, integral_esbgkGaussianTr ρ u hM, hg_quad_val,
      minEntropyValue_apply, totalEntropyConstDensity_apply, sTr_apply, entropyConst_apply]
    have hs_tr : Real.log ((3 / 2) * M.det ^ ((1 : ℝ) / 3)) =
        Real.log (3 / 2) + (1 / 3) * Real.log M.det := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hM.det_pos _).ne',
        Real.log_rpow hM.det_pos]
    have hlog_4pi3 : Real.log (4 * Real.pi / 3) = Real.log (2 * Real.pi) - Real.log (3 / 2) := by
      rw [← Real.log_div (by positivity) (by norm_num)]; congr 1; ring
    rw [hs_tr, hlog_4pi3]
    dsimp only [c₀]
    field_simp [hR.ne']; ring
  obtain ⟨_, hT_eval⟩ := heval_gauss hPiMat hTrotRel hTvibRel
  obtain ⟨hS_int, hS_eval⟩ := heval_gauss hΘ hTrot hTvib
  have hT_eq : reducedEntropy δ R T₀ FT GT HT =
      minEntropyValue δ R T₀ ρ PiMat TrotRel TvibRel +
        (1 + δ / 2 + Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (δ / 2)) * ρ := by
    rw [reducedEntropy_apply]
    convert hT_eval using 2
    ext v; rw [hFT_eq, hGT_eq, hHT_eq]
  have hS_eq : reducedEntropy δ R T₀ F_star G_star H_star =
      minEntropyValue δ R T₀ ρ Θ Trot Tvib +
        (1 + δ / 2 + Real.log (Real.Gamma (δ / 2)) - (δ / 2) * Real.log (δ / 2)) * ρ := by
    rw [reducedEntropy_apply]; exact hS_eval
  have hS_le_F : reducedEntropy δ R T₀ F_star G_star H_star ≤ reducedEntropy δ R T₀ F G H := by
    have her_pos : 0 < eRot δ R Trot := eRot_pos hδ hR hTrot
    have hev_pos : 0 < eVib R T₀ Tvib := eVib_pos hR hT₀ hTvib
    have h2d : 2 + δ ≠ 0 := by linarith
    have hdet2pi : 0 < ((2 * Real.pi) • Θ).det := by
      rw [Matrix.det_smul, Fintype.card_fin]; have := hΘ.det_pos; positivity
    let er := eRot δ R Trot
    let ev := eVib R T₀ Tvib
    have hden_pos : 0 < R * T₀ + ev := by positivity
    let α₀ : ℝ := (1 + δ / 2) * (Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) -
        (1 / 2) * Real.log Θ.det) / (1 + δ / 2) -
        (δ / 2) * Real.log er + Real.log (R * T₀ / (R * T₀ + ev)) + (1 + δ / 2)
    let β₀ : ℝ := -(δ / 2) / er
    let γ₀ : ℝ := (1 / (R * T₀)) * Real.log (ev / (R * T₀ + ev))
    have hgrad_pt : ∀ v : Vec3,
        reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v) =
          (α₀ - (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫, β₀, γ₀) := fun v ↦ by
      have hf : 0 < F_star v := hF_star_pos v
      have hgpow : 0 < (er * F_star v) ^ (δ / (2 + δ)) :=
        Real.rpow_pos_of_pos (mul_pos her_pos hf) _
      have hlog_f : Real.log (F_star v) = Real.log ρ - (3 / 2) * Real.log (2 * Real.pi) -
          (1 / 2) * Real.log Θ.det - (1 / 2) * ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ := by
        dsimp [F_star]
        rw [esbgkGaussianTr_eq_formula ρ u hΘ v,
          Real.log_mul (div_pos hρ (Real.sqrt_pos.mpr hdet2pi)).ne' (Real.exp_pos _).ne',
          Real.log_div hρ.ne' (Real.sqrt_pos.mpr hdet2pi).ne', Real.log_exp,
          Matrix.det_smul, Fintype.card_fin,
          Real.log_sqrt (mul_nonneg (by positivity) hΘ.det_pos.le),
          Real.log_mul (by positivity) hΘ.det_pos.ne', Real.log_pow, Nat.cast_ofNat]; ring
      have h1 : (1 + δ / 2) * Real.log (F_star v / (G_star v) ^ (δ / (2 + δ))) =
          Real.log (F_star v) - (δ / 2) * Real.log er := by
        change (1 + δ / 2) * Real.log (F_star v / (er * F_star v) ^ (δ / (2 + δ))) = _
        rw [Real.log_div hf.ne' hgpow.ne', Real.log_rpow (mul_pos her_pos hf),
          Real.log_mul her_pos.ne' hf.ne']
        have h12 : (1 + δ / 2) * (δ / (2 + δ)) = δ / 2 := by field_simp [h2d]
        calc
          (1 + δ / 2) * (Real.log (F_star v) - (δ / (2 + δ)) * (Real.log er + Real.log (F_star v)))
            = ((1 + δ / 2) - (1 + δ / 2) * (δ / (2 + δ))) * Real.log (F_star v) -
                ((1 + δ / 2) * (δ / (2 + δ))) * Real.log er := by ring
          _ = Real.log (F_star v) - (δ / 2) * Real.log er := by rw [h12]; ring
      have h2 : Real.log (R * T₀ * F_star v / (R * T₀ * F_star v + H_star v)) =
          Real.log (R * T₀ / (R * T₀ + ev)) := by
        change Real.log (R * T₀ * F_star v / (R * T₀ * F_star v + ev * F_star v)) = _
        congr 1; field_simp [hf.ne', hden_pos.ne']
      have h3 : Real.log (H_star v / (R * T₀ * F_star v + H_star v)) =
          Real.log (ev / (R * T₀ + ev)) := by
        change Real.log (ev * F_star v / (R * T₀ * F_star v + ev * F_star v)) = _
        congr 1; field_simp [hf.ne', hden_pos.ne']
      have h4 : F_star v / G_star v = 1 / er := by
        change F_star v / (er * F_star v) = 1 / er; field_simp [hf.ne', her_pos.ne']
      rw [reducedEntropyGrad_apply, h1, h2, h3, h4, hlog_f]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · dsimp only [α₀]; field_simp [show (1 + δ / 2 : ℝ) ≠ 0 by linarith]; ring
      · dsimp only [β₀]; ring
      · dsimp only [γ₀]
    have hF_quad : Integrable (fun v ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F v) := by
      rw [show (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F v) =
          fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b) * F v) by
        ext v
        have hinner : ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ =
            ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b)) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (Θ⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
            ∑ b : Fin 3, Θ⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
          have hmul : (Θ⁻¹.toEuclideanLin (v - u)).ofLp a =
              ∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
          rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hinner, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring]
      exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (hcov_int a b).const_mul (Θ⁻¹ a b)
    have hF_quad_val : ∫ v, ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F v = 3 * ρ := by
      rw [show (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F v) =
          fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b) * F v) by
        ext v
        have hinner : ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ =
            ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b)) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (Θ⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
            ∑ b : Fin 3, Θ⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
          have hmul : (Θ⁻¹.toEuclideanLin (v - u)).ofLp a =
              ∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
          rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hinner, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring,
        integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ (hcov_int a b).const_mul (Θ⁻¹ a b)]
      simp_rw [integral_finsetSum Finset.univ fun b _ ↦ (hcov_int _ b).const_mul (Θ⁻¹ _ b),
        integral_const_mul, hF_cov]
      have htr_sum : (∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * Θ a b) = 3 :=
        trace_inv_mul_three hΘ
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * (ρ * Θ a b)) =
          ρ * ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * Θ a b := by
        simp only [Fin.sum_univ_three]; ring
      rw [hsum, htr_sum]; ring
    have hS_out : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * F_star v) :=
      fun a b ↦ by
        have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hΘ u
        have hid : MemLp id 2 (multivariateGaussian u Θ) := IsGaussian.memLp_two_id
        have hab := ((hid.eval_piLp a).sub (memLp_const (u a))).integrable_mul
          ((hid.eval_piLp b).sub (memLp_const (u b)))
        rw [hm, integrable_withDensity_iff
          (TauCeti.Probability.measurable_multivariateGaussianPDF u Θ)
          (Filter.Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDF_lt_top u Θ))]
          at hab
        simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF] at hab
        rw [show (fun v : Vec3 ↦ (v a - u a) * (v b - u b) * F_star v) =
            fun v ↦ ρ * ((v a - u a) * (v b - u b) *
              TauCeti.Probability.multivariateGaussianPDFReal u Θ v) by
          ext v; dsimp [F_star]; rw [esbgkGaussianTr_apply]; ring]
        exact hab.const_mul ρ
    have hS_quad : Integrable (fun v ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F_star v) := by
      rw [show (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F_star v) =
          fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3,
            Θ⁻¹ a b * ((v a - u a) * (v b - u b) * F_star v) by
        ext v
        have hinner : ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ =
            ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b)) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (Θ⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
            ∑ b : Fin 3, Θ⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
          have hmul : (Θ⁻¹.toEuclideanLin (v - u)).ofLp a =
              ∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
          rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hinner, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring]
      exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
        (hS_out a b).const_mul (Θ⁻¹ a b)
    have hS_quad_val : ∫ v, ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F_star v = 3 * ρ := by
      rw [show (fun v : Vec3 ↦ ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F_star v) =
          fun v ↦ ∑ a : Fin 3, ∑ b : Fin 3,
            Θ⁻¹ a b * ((v a - u a) * (v b - u b) * F_star v) by
        ext v
        have hinner : ⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ =
            ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * ((v a - u a) * (v b - u b)) := by
          rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
          change (Θ⁻¹.toEuclideanLin (v - u)).ofLp a * (v.ofLp a - u.ofLp a) =
            ∑ b : Fin 3, Θ⁻¹ a b * ((v.ofLp a - u.ofLp a) * (v.ofLp b - u.ofLp b))
          have hmul : (Θ⁻¹.toEuclideanLin (v - u)).ofLp a =
              ∑ b : Fin 3, Θ⁻¹ a b * (v.ofLp b - u.ofLp b) := rfl
          rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hinner, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring,
        integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ (hS_out a b).const_mul (Θ⁻¹ a b)]
      simp_rw [integral_finsetSum Finset.univ fun b _ ↦ (hS_out _ b).const_mul (Θ⁻¹ _ b),
        integral_const_mul]
      dsimp only [F_star]
      simp_rw [integral_outer_esbgkGaussianTr ρ u hΘ]
      have htr_sum : (∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * Θ a b) = 3 :=
        trace_inv_mul_three hΘ
      have hsum : (∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * (ρ * Θ a b)) =
          ρ * ∑ a : Fin 3, ∑ b : Fin 3, Θ⁻¹ a b * Θ a b := by
        simp only [Fin.sum_univ_three]; ring
      rw [hsum, htr_sum]; ring
    let D : Vec3 → ℝ := fun v ↦
      reducedEntropyDensity δ R T₀ (F v) (G v) (H v) -
        reducedEntropyDensity δ R T₀ (F_star v) (G_star v) (H_star v) -
        ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * (F v - F_star v) +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * (G v - G_star v) +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * (H v - H_star v))
    have hD_nonneg : ∀ v : Vec3, 0 ≤ D v := fun v ↦
      (reducedEntropyDensity_bregman_nonneg hδ hR hT₀ (hF_star_pos v) (hG_star_pos v)
        (hH_star_pos v) (hF_pos v) (hG_pos v) (hH_pos v)).1
    have hlin_intF : Integrable (fun v ↦
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F v +
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G v +
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H v) := by
      have hpt : (fun v ↦
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F v +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G v +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H v) =
          fun v ↦ (α₀ * F v - (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F v)) +
            (β₀ * G v + γ₀ * H v) := by
        ext v; rw [hgrad_pt v]; ring
      rw [hpt]
      exact ((hF_int.const_mul α₀).sub (hF_quad.const_mul (1 / 2))).add
        ((hG_int.const_mul β₀).add (hH_int.const_mul γ₀))
    have hlin_intS : Integrable (fun v ↦
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F_star v +
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G_star v +
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H_star v) := by
      have hS_int_g : Integrable F_star := integrable_esbgkGaussianTr ρ u hΘ
      have hpt : (fun v ↦
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F_star v +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G_star v +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H_star v) =
          fun v ↦ ((α₀ + β₀ * er + γ₀ * ev) * F_star v -
            (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F_star v)) := by
        ext v; rw [hgrad_pt v]; dsimp [G_star, H_star, er, ev]; ring
      rw [hpt]
      exact (hS_int_g.const_mul _).sub (hS_quad.const_mul (1 / 2))
    have hlin_zero : ∫ v,
        ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * (F v - F_star v) +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * (G v - G_star v) +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * (H v - H_star v)) =
            0 := by
      have hsub_int := integral_sub hlin_intF hlin_intS
      rw [show (fun v ↦
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * (F v - F_star v) +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * (G v - G_star v) +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * (H v - H_star v)) =
          fun v ↦ ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H v) -
            ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F_star v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G_star v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H_star v) by
          ext v; ring,
        hsub_int]
      have h1 : ∫ v, ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F v +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G v +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H v) =
          α₀ * ρ - (1 / 2) * (3 * ρ) + β₀ * (ρ * er) + γ₀ * (ρ * ev) := by
        have hi_sub := integral_sub (hF_int.const_mul α₀) (hF_quad.const_mul (1 / 2))
        have hi_add1 := integral_add (hG_int.const_mul β₀) (hH_int.const_mul γ₀)
        have hi_add2 := integral_add ((hF_int.const_mul α₀).sub (hF_quad.const_mul (1 / 2)))
          ((hG_int.const_mul β₀).add (hH_int.const_mul γ₀))
        simp only [Pi.add_apply, Pi.sub_apply] at hi_sub hi_add1 hi_add2
        rw [show (fun v ↦
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H v) =
            fun v ↦ (α₀ * F v - (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F v)) +
              (β₀ * G v + γ₀ * H v) by ext v; rw [hgrad_pt v]; ring,
          hi_add2, hi_sub, hi_add1,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          hF_mass, hF_quad_val, hG_rot, hH_vib]
        dsimp [er, ev]; ring
      have h2 : ∫ v, ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F_star v +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G_star v +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H_star v) =
          α₀ * ρ - (1 / 2) * (3 * ρ) + β₀ * (ρ * er) + γ₀ * (ρ * ev) := by
        have hS_int_g : Integrable F_star := integrable_esbgkGaussianTr ρ u hΘ
        have hi_sub := integral_sub (hS_int_g.const_mul (α₀ + β₀ * er + γ₀ * ev))
          (hS_quad.const_mul (1 / 2))
        rw [show (fun v ↦
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F_star v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G_star v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H_star v) =
            fun v ↦ (α₀ + β₀ * er + γ₀ * ev) * F_star v -
              (1 / 2) * (⟪v - u, Θ⁻¹.toEuclideanLin (v - u)⟫ * F_star v) by
            ext v; rw [hgrad_pt v]; dsimp [G_star, H_star, er, ev]; ring,
          hi_sub, integral_const_mul, integral_const_mul,
          show ∫ v, F_star v = ρ by dsimp only [F_star]; exact integral_esbgkGaussianTr ρ u hΘ,
          hS_quad_val]
        ring
      rw [h1, h2, sub_self]
    have hD_nonneg_int : 0 ≤ ∫ v, D v := integral_nonneg hD_nonneg
    have hD_lin_int : Integrable (fun v ↦
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * (F v - F_star v) +
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * (G v - G_star v) +
        (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * (H v - H_star v)) := by
      rw [show (fun v ↦
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * (F v - F_star v) +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * (G v - G_star v) +
          (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * (H v - H_star v)) =
          fun v ↦ ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H v) -
            ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * F_star v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * G_star v +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * H_star v) by
          ext v; ring]
      exact hlin_intF.sub hlin_intS
    have h_d1 := integral_sub hEnt_int hS_int
    have h_d2 := integral_sub (hEnt_int.sub hS_int) hD_lin_int
    simp only [Pi.sub_apply] at h_d1 h_d2
    rw [show D = fun v ↦
        (reducedEntropyDensity δ R T₀ (F v) (G v) (H v) -
          reducedEntropyDensity δ R T₀ (F_star v) (G_star v) (H_star v)) -
          ((reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).1 * (F v - F_star v) +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.1 * (G v - G_star v) +
            (reducedEntropyGrad δ R T₀ (F_star v) (G_star v) (H_star v)).2.2 * (H v - H_star v))
        from rfl,
      h_d2, h_d1, hlin_zero, sub_zero] at hD_nonneg_int
    rw [reducedEntropy_apply, reducedEntropy_apply]
    linarith
  linarith [hS_le, hT_eq, hS_eq, hS_le_F]

/-- Reduced Bregman integral setup relating `ℋ(𝒢_{red}[F, G, H]) - ℋ(F, G, H)` and
`τ * reducedEntropyProduction`. -/
private lemma reducedBregman_integral_setup {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : Vec3} {Θ : Mat3} {F G H : Vec3 → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hF_pos : ∀ v, 0 < F v) (hG_pos : ∀ v, 0 < G v) (hH_pos : ∀ v, 0 < H v)
    (hcov_int : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * F v))
    (hF_mass : ∫ v, F v = ρ) (hF_mom : ∀ a : Fin 3, ∫ v, v a * F v = ρ * u a)
    (hF_cov : ∀ a b : Fin 3, ∫ v, (v a - u a) * (v b - u b) * F v = ρ * Θ a b)
    (hG_rot : ∫ v, G v = ρ * eRot δ R Trot) (hH_vib : ∫ v, H v = ρ * eVib R T₀ Tvib)
    (hEnt_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀ (F v) (G v) (H v)))
    (hGrad_int : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * F v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * G v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * H v))
    (hT_log : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 *
        reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 *
        reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v))
    (hTarget_ent_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀
      (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v)
      (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v)
      (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v))) :
    let FT := reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H
    let GT := reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H
    let HT := reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H
    let Δ : Vec3 → ℝ := fun v ↦
      reducedEntropyDensity δ R T₀ (FT v) (GT v) (HT v) -
        reducedEntropyDensity δ R T₀ (F v) (G v) (H v) -
        ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * (FT v - F v) +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * (GT v - G v) +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * (HT v - H v))
    Integrable Δ ∧ (∀ v, 0 ≤ Δ v) ∧
      (∀ v, Δ v = 0 ↔ F v = FT v ∧ G v = GT v ∧ H v = HT v) ∧
      ∫ v, Δ v = reducedEntropy δ R T₀ FT GT HT - reducedEntropy δ R T₀ F G H -
        τ * reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc F G H := by
  intro FT GT HT Δ
  obtain ⟨hmass_F, hvel_F, hΘ_F, hTtr_F, hTrot_F, hTvib_F⟩ :=
    reduced_moments_eq hδ.ne' hR hT₀ hρ.ne' hTvib htrace hcov_int hF_mass hF_mom hF_cov
      hG_rot hH_vib
  set TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
  set TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  set TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  set PiMat := relaxationTensorPi R Pr Ttr TtrRel Θ
  obtain ⟨hTrotRel, hTvibRel, _⟩ :=
    relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hener
  have hPiMat : PiMat.PosDef :=
    relaxationTensorPi_posDef hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hPr hΘ htrace
      hener hpi
  have hFT_pos : ∀ v, 0 < FT v := fun v ↦ by
    dsimp [FT]; rw [reducedTargetTr_apply, hmass_F, hvel_F, hΘ_F, hTtr_F, hTrot_F, hTvib_F,
      esbgkGaussianTr_eq_formula ρ u hPiMat v]
    have hdet2pi : 0 < ((2 * Real.pi) • PiMat).det := by
      rw [Matrix.det_smul, Fintype.card_fin]; have := hPiMat.det_pos; positivity
    exact mul_pos (div_pos hρ (Real.sqrt_pos.mpr hdet2pi)) (Real.exp_pos _)
  have hGT_pos : ∀ v, 0 < GT v := fun v ↦ by
    dsimp [GT]; rw [reducedTargetRot_apply, hTtr_F, hTrot_F]
    exact mul_pos (eRot_pos hδ hR hTrotRel) (hFT_pos v)
  have hHT_pos : ∀ v, 0 < HT v := fun v ↦ by
    dsimp [HT]; rw [reducedTargetVib_apply, hTtr_F, hTvib_F]
    exact mul_pos (eVib_pos hR hT₀ hTvibRel) (hFT_pos v)
  have hΔ_int : Integrable Δ := by
    have h1 := (hTarget_ent_int.sub hEnt_int).sub (hT_log.sub hGrad_int)
    refine h1.congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp [Δ]; ring
  refine ⟨hΔ_int,
    fun v ↦ (reducedEntropyDensity_bregman_nonneg hδ hR hT₀ (hF_pos v) (hG_pos v) (hH_pos v)
      (hFT_pos v) (hGT_pos v) (hHT_pos v)).1,
    fun v ↦ (reducedEntropyDensity_bregman_nonneg hδ hR hT₀ (hF_pos v) (hG_pos v) (hH_pos v)
      (hFT_pos v) (hGT_pos v) (hHT_pos v)).2, ?_⟩
  have hlin : (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * (FT v - F v) +
        (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * (GT v - G v) +
        (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * (HT v - H v)) =
      fun v ↦
        ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * FT v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * GT v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * HT v) -
        ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * F v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * G v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * H v) := by
    ext v; ring
  have hprod : ∫ v,
      ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * (FT v - F v) +
        (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * (GT v - G v) +
        (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * (HT v - H v)) =
      τ * reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc F G H := by
    rw [reducedEntropyProduction_apply, ← integral_const_mul]
    congr 1; ext v
    dsimp [FT, GT, HT]
    rw [reducedCollisionOpTr_apply, reducedCollisionOpRot_apply, reducedCollisionOpVib_apply]
    field_simp [hτ.ne']
  have h_sub1 := integral_sub hTarget_ent_int hEnt_int
  have h_sub2 := integral_sub (hTarget_ent_int.sub hEnt_int) (hT_log.sub hGrad_int)
  simp only [Pi.sub_apply] at h_sub1 h_sub2
  dsimp only [Δ]
  rw [show (fun v ↦ reducedEntropyDensity δ R T₀ (FT v) (GT v) (HT v) -
        reducedEntropyDensity δ R T₀ (F v) (G v) (H v) -
        ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * (FT v - F v) +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * (GT v - G v) +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * (HT v - H v))) =
      fun v ↦ (reducedEntropyDensity δ R T₀ (FT v) (GT v) (HT v) -
        reducedEntropyDensity δ R T₀ (F v) (G v) (H v)) -
        (((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * FT v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * GT v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * HT v) -
        ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * F v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * G v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * H v)) by
      ext v; ring,
    h_sub2, h_sub1, ← reducedEntropy_apply, ← reducedEntropy_apply, ← hlin, hprod]

/-- Reduced collision entropy production non-positivity:
`⟨∇_F h(F) · Q_{red}(F)⟩_v ≤ 0` (Proposition at `ms.tex:1460-1487`, Eq. `eq-Htheo-reduced`). -/
theorem reducedEntropyProduction_nonpos {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {F G H : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hF_pos : ∀ v, 0 < F v) (hG_pos : ∀ v, 0 < G v) (hH_pos : ∀ v, 0 < H v)
    (hF_int : Integrable F) (hG_int : Integrable G) (hH_int : Integrable H)
    (hcov_int : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * F v))
    (hF_mass : ∫ v, F v = ρ)
    (hF_mom : ∀ a : Fin 3, ∫ v, v a * F v = ρ * u a)
    (hF_cov : ∀ a b : Fin 3, ∫ v, (v a - u a) * (v b - u b) * F v = ρ * Θ a b)
    (hG_rot : ∫ v, G v = ρ * eRot δ R Trot)
    (hH_vib : ∫ v, H v = ρ * eVib R T₀ Tvib)
    (hEnt_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀ (F v) (G v) (H v)))
    (hGrad_int : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * F v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * G v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * H v))
    (hT_log : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 *
        reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 *
        reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v))
    (hTarget_ent_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀
      (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v)
      (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v)
      (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v))) :
    reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc F G H ≤ 0 := by
  obtain ⟨_, hΔ_nn, _, hΔ_eq⟩ := reducedBregman_integral_setup hδ hR hT₀ hρ hTtr hTrot hTvib hτ
    hZrot hZvib hτc hPr hener hpi hΘ htrace hF_pos hG_pos hH_pos hcov_int hF_mass hF_mom hF_cov
    hG_rot hH_vib hEnt_int hGrad_int hT_log hTarget_ent_int
  have hΔ_nonneg : 0 ≤ ∫ v,
      reducedEntropyDensity δ R T₀
        (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v)
        (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v)
        (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v) -
      reducedEntropyDensity δ R T₀ (F v) (G v) (H v) -
      ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 *
          (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v - F v) +
        (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 *
          (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v - G v) +
        (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 *
          (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v - H v)) :=
    integral_nonneg hΔ_nn
  have hmon := reducedEntropy_esbgkTarget_le hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ.le hZrot hZvib
    hτc hPr hener hpi hZ hΘ htrace hF_pos hG_pos hH_pos hF_int hG_int hH_int hcov_int
    hF_mass hF_mom hF_cov hG_rot hH_vib hEnt_int
  have hmul : τ * reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc F G H ≤ 0 := by linarith
  exact nonpos_of_mul_nonpos_right hmul hτ

/-- Reduced H-theorem space-time entropy balance and dissipation inequality:
`∂_t ℋ(F, G, H) + ∇_x · ⟨v h(F, G, H)⟩_v =`
`⟨∇_{(F,G,H)} h(F, G, H) · (1 / τ) (𝒢_{red}[F, G, H] - (F, G, H))⟩_v ≤ 0`
(Proposition at `ms.tex:1460-1487`, Eq. `eq-Htheo-reduced`). -/
theorem reducedHTheorem_balance_and_dissipation
    {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {F G H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hkin : ∀ v, reducedKineticEquation δ R T₀ Pr τ Zrot Zvib τc F G H t x v)
    (hF_pos : ∀ v, 0 < F t x v) (hG_pos : ∀ v, 0 < G t x v) (hH_pos : ∀ v, 0 < H t x v)
    (hF_int : Integrable (F t x)) (hG_int : Integrable (G t x)) (hH_int : Integrable (H t x))
    (hcov_int : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * F t x v))
    (hF_mass : ∫ v, F t x v = ρ)
    (hF_mom : ∀ a : Fin 3, ∫ v, v a * F t x v = ρ * u a)
    (hF_cov : ∀ a b : Fin 3, ∫ v, (v a - u a) * (v b - u b) * F t x v = ρ * Θ a b)
    (hG_rot : ∫ v, G t x v = ρ * eRot δ R Trot)
    (hH_vib : ∫ v, H t x v = ρ * eVib R T₀ Tvib)
    (hEnt_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀ (F t x v) (G t x v) (H t x v)))
    (hGrad_int : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).1 * F t x v +
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.1 * G t x v +
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.2 * H t x v))
    (hT_log : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).1 *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v +
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.1 *
        reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v +
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.2 *
        reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v))
    (hTarget_ent_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀
      (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v)
      (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v)
      (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) v)))
    (hdtF : ∀ v, DifferentiableAt ℝ (fun s ↦ F s x v) t)
    (hdtG : ∀ v, DifferentiableAt ℝ (fun s ↦ G s x v) t)
    (hdtH : ∀ v, DifferentiableAt ℝ (fun s ↦ H s x v) t)
    (hdxF : ∀ v, DifferentiableAt ℝ (fun y ↦ F t y v) x)
    (hdxG : ∀ v, DifferentiableAt ℝ (fun y ↦ G t y v) x)
    (hdxH : ∀ v, DifferentiableAt ℝ (fun y ↦ H t y v) x)
    (hdt_int : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).1 * deriv (fun s ↦ F s x v) t +
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.1 * deriv (fun s ↦ G s x v) t +
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.2 * deriv (fun s ↦ H s x v) t))
    (hdx_int : ∀ b : Fin 3, Integrable (fun v ↦ v b *
      ((reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).1 *
          fderiv ℝ (fun y ↦ F t y v) x (EuclideanSpace.single b 1) +
        (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.1 *
          fderiv ℝ (fun y ↦ G t y v) x (EuclideanSpace.single b 1) +
        (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.2 *
          fderiv ℝ (fun y ↦ H t y v) x (EuclideanSpace.single b 1))))
    (hcomm_dt : deriv (fun s ↦ reducedEntropy δ R T₀ (F s x) (G s x) (H s x)) t =
      ∫ v, deriv (fun s ↦ reducedEntropyDensity δ R T₀ (F s x v) (G s x v) (H s x v)) t)
    (hcomm_dx : ∀ b : Fin 3,
      fderiv ℝ (fun y ↦ reducedEntropyFlux δ R T₀ (F t y) (G t y) (H t y) b) x
        (EuclideanSpace.single b 1) =
        ∫ v, fderiv ℝ (fun y ↦
          v b * reducedEntropyDensity δ R T₀ (F t y v) (G t y v) (H t y v)) x
          (EuclideanSpace.single b 1)) :
    (deriv (fun s ↦ reducedEntropy δ R T₀ (F s x) (G s x) (H s x)) t +
        spatialDiv (fun y ↦ reducedEntropyFlux δ R T₀ (F t y) (G t y) (H t y)) x =
      reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x)) ∧
    (deriv (fun s ↦ reducedEntropy δ R T₀ (F s x) (G s x) (H s x)) t +
        spatialDiv (fun y ↦ reducedEntropyFlux δ R T₀ (F t y) (G t y) (H t y)) x ≤ 0) := by
  have hdt_eq : deriv (fun s ↦ reducedEntropy δ R T₀ (F s x) (G s x) (H s x)) t =
      ∫ v, (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).1 *
          deriv (fun s ↦ F s x v) t +
        (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.1 *
          deriv (fun s ↦ G s x v) t +
        (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.2 *
          deriv (fun s ↦ H s x v) t := by
    rw [hcomm_dt]
    congr 1; ext v
    have hd_trip : HasDerivAt (fun s ↦ (F s x v, G s x v, H s x v))
        (deriv (fun s ↦ F s x v) t, deriv (fun s ↦ G s x v) t, deriv (fun s ↦ H s x v) t) t :=
      (hdtF v).hasDerivAt.prodMk ((hdtG v).hasDerivAt.prodMk (hdtH v).hasDerivAt)
    have hcomp := (hasFDerivAt_reducedEntropyDensity hδ hR hT₀
      (hF_pos v) (hG_pos v) (hH_pos v)).comp_hasDerivAt t hd_trip
    have hval := hcomp.deriv
    simp only [Function.comp_def, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd', smul_eq_mul] at hval
    linarith
  have hdx_eq : ∀ b : Fin 3,
      fderiv ℝ (fun y ↦ reducedEntropyFlux δ R T₀ (F t y) (G t y) (H t y) b) x
        (EuclideanSpace.single b 1) =
        ∫ v, v b * ((reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).1 *
            fderiv ℝ (fun y ↦ F t y v) x (EuclideanSpace.single b 1) +
          (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.1 *
            fderiv ℝ (fun y ↦ G t y v) x (EuclideanSpace.single b 1) +
          (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.2 *
            fderiv ℝ (fun y ↦ H t y v) x (EuclideanSpace.single b 1)) := by
    intro b; rw [hcomm_dx b]
    congr 1; ext v
    have hd_trip : HasFDerivAt (fun y ↦ (F t y v, G t y v, H t y v))
        ((fderiv ℝ (fun y ↦ F t y v) x).prod
          ((fderiv ℝ (fun y ↦ G t y v) x).prod (fderiv ℝ (fun y ↦ H t y v) x))) x :=
      (hdxF v).hasFDerivAt.prodMk ((hdxG v).hasFDerivAt.prodMk (hdxH v).hasFDerivAt)
    have hcomp := ((hasFDerivAt_reducedEntropyDensity hδ hR hT₀
      (hF_pos v) (hG_pos v) (hH_pos v)).comp x hd_trip).const_mul (v b)
    have hval := congrArg (fun L : Vec3 →L[ℝ] ℝ ↦ L (EuclideanSpace.single b 1)) hcomp.fderiv
    simp only [Function.comp_def, smul_apply, ContinuousLinearMap.comp_apply,
      add_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, smul_eq_mul] at hval
    rw [hval]
  have hbal : deriv (fun s ↦ reducedEntropy δ R T₀ (F s x) (G s x) (H s x)) t +
      spatialDiv (fun y ↦ reducedEntropyFlux δ R T₀ (F t y) (G t y) (H t y)) x =
      reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc (F t x) (G t x) (H t x) := by
    have h_i1 := integral_add hdt_int (hdx_int 0)
    have h_i2 := integral_add (hdt_int.add (hdx_int 0)) (hdx_int 1)
    have h_i3 := integral_add ((hdt_int.add (hdx_int 0)).add (hdx_int 1)) (hdx_int 2)
    simp only [Pi.add_apply] at h_i1 h_i2 h_i3
    rw [spatialDiv_apply, Fin.sum_univ_three, ← add_assoc, ← add_assoc, hdt_eq, hdx_eq 0,
      hdx_eq 1, hdx_eq 2, ← h_i1, ← h_i2, ← h_i3, reducedEntropyProduction_apply]
    congr 1; ext v
    obtain ⟨hkF, hkG, hkH⟩ := (reducedKineticEquation_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hkin v)
    rw [Fin.sum_univ_three] at hkF hkG hkH
    linear_combination
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).1 * hkF +
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.1 * hkG +
      (reducedEntropyGrad δ R T₀ (F t x v) (G t x v) (H t x v)).2.2 * hkH
  exact ⟨hbal, hbal ▸ reducedEntropyProduction_nonpos hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ
    hZrot hZvib hτc hPr hener hpi hZ hΘ htrace hF_pos hG_pos hH_pos hF_int hG_int hH_int
    hcov_int hF_mass hF_mom hF_cov hG_rot hH_vib hEnt_int hGrad_int hT_log hTarget_ent_int⟩

private lemma reducedTarget_congr_ae {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {F F' G G' H H' : Vec3 → ℝ}
    (hF : F =ᵐ[volume] F') (hG : G =ᵐ[volume] G') (hH : H =ᵐ[volume] H') :
    reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H =
      reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F' G' H' ∧
    reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H =
      reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F' G' H' ∧
    reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H =
      reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F' G' H' := by
  have hm : reducedMassDensity F = reducedMassDensity F' := by
    rw [reducedMassDensity_apply, reducedMassDensity_apply]; exact integral_congr_ae hF
  have hu : reducedBulkVelocity F = reducedBulkVelocity F' := by
    ext a; rw [reducedBulkVelocity_apply, reducedBulkVelocity_apply, hm,
      reducedMomentumDensity_apply,
      reducedMomentumDensity_apply,
      integral_congr_ae (hF.mono fun v hv ↦ by rw [hv])]
  have hΘ : reducedTempTensor F = reducedTempTensor F' := by
    ext a b; rw [reducedTempTensor_apply, reducedTempTensor_apply, hm, reducedPressureTensor_apply,
      reducedPressureTensor_apply, hu,
      integral_congr_ae (hF.mono fun v hv ↦ by rw [hv])]
  have hTtr : reducedTrTemp R F = reducedTrTemp R F' := by
    rw [reducedTrTemp_apply, reducedTrTemp_apply, reducedSpecificTrEnergy_apply,
      reducedSpecificTrEnergy_apply, hm, hu,
      integral_congr_ae (hF.mono fun v hv ↦ by rw [hv])]
  have hTrot : reducedRotTemp δ R F G = reducedRotTemp δ R F' G' := by
    rw [reducedRotTemp_apply, reducedRotTemp_apply, reducedSpecificRotEnergy_apply,
      reducedSpecificRotEnergy_apply, hm, integral_congr_ae hG]
  have hTvib : reducedVibTemp R T₀ F H = reducedVibTemp R T₀ F' H' := by
    rw [reducedVibTemp_apply, reducedVibTemp_apply, reducedSpecificVibEnergy_apply,
      reducedSpecificVibEnergy_apply, hm, integral_congr_ae hH]
  refine ⟨?_, ?_, ?_⟩ <;> ext v <;>
    simp only [reducedTargetTr_apply, reducedTargetRot_apply, reducedTargetVib_apply,
      hm, hu, hΘ, hTtr, hTrot, hTvib]

/-- Reduced equilibrium characterization (a.e.):
`reducedEntropyProduction ... F G H = 0` iff `(F, G, H) =ᵐ (ℳ_{tr}[F], e_{rot}(T_{eq})ℳ_{tr}[F],`
`e_{vib}(T_{eq})ℳ_{tr}[F])` (Proposition at `ms.tex:1460-1487`, Eq. `eq-Htheo-reduced`). -/
theorem reducedEntropyProduction_eq_zero_iff_ae
    {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {F G H : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hF_pos : ∀ v, 0 < F v) (hG_pos : ∀ v, 0 < G v) (hH_pos : ∀ v, 0 < H v)
    (hF_int : Integrable F) (hG_int : Integrable G) (hH_int : Integrable H)
    (hcov_int : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * F v))
    (hF_mass : ∫ v, F v = ρ)
    (hF_mom : ∀ a : Fin 3, ∫ v, v a * F v = ρ * u a)
    (hF_cov : ∀ a b : Fin 3, ∫ v, (v a - u a) * (v b - u b) * F v = ρ * Θ a b)
    (hG_rot : ∫ v, G v = ρ * eRot δ R Trot)
    (hH_vib : ∫ v, H v = ρ * eVib R T₀ Tvib)
    (hEnt_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀ (F v) (G v) (H v)))
    (hGrad_int : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * F v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * G v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * H v))
    (hT_log : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 *
        reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 *
        reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v))
    (hTarget_ent_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀
      (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v)
      (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v)
      (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v))) :
    let Teq := reducedEqTemp δ R T₀ F G H
    let Mtr := reducedMaxwellianTr R (reducedMassDensity F) (reducedBulkVelocity F) Teq
    reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc F G H = 0 ↔
      F =ᵐ[volume] Mtr ∧
      G =ᵐ[volume] (fun v ↦ eRot δ R Teq * Mtr v) ∧
      H =ᵐ[volume] (fun v ↦ eVib R T₀ Teq * Mtr v) := by
  intro Teq Mtr
  have hPr_ne : Pr ≠ 0 := (by linarith [hPr.1] : 0 < Pr).ne'
  obtain ⟨hmass_F, hvel_F, hΘ_F, hTtr_F, hTrot_F, hTvib_F⟩ :=
    reduced_moments_eq hδ.ne' hR hT₀ hρ.ne' hTvib htrace hcov_int hF_mass hF_mom hF_cov
      hG_rot hH_vib
  have hevib_F : reducedSpecificVibEnergy F H = eVib R T₀ Tvib := by
    rw [reducedSpecificVibEnergy_apply, hmass_F, hH_vib, inv_mul_cancel_left₀ hρ.ne']
  have hTeq_eq : Teq = eTotInv δ R T₀ (eTr R Ttr + eRot δ R Trot + eVib R T₀ Tvib) := by
    dsimp [Teq]
    rw [reducedEqTemp_apply,
      show reducedSpecificTrEnergy F = eTr R Ttr by
        rw [← hTtr_F, reducedTrTemp_apply, eTr_eTrInv hR.ne'],
      show reducedSpecificRotEnergy F G = eRot δ R Trot by
        rw [← hTrot_F, reducedRotTemp_apply, eRot_eRotInv hδ.ne' hR.ne'],
      hevib_F]
  have hTeq_pos : 0 < Teq := by
    rw [hTeq_eq]
    exact eTotInv_pos hδ hR hT₀
      (add_pos (add_pos (eTr_pos hR hTtr) (eRot_pos hδ hR hTrot)) (eVib_pos hR hT₀ hTvib))
  refine ⟨fun hzero ↦ ?_, fun ⟨haeF, haeG, haeH⟩ ↦ ?_⟩
  · set FT := reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H
    set GT := reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H
    set HT := reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H
    let TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
    let TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
    let TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
    let PiMat := relaxationTensorPi R Pr Ttr TtrRel Θ
    obtain ⟨_, hEvibRel, _⟩ :=
      relaxationEnergies_pos hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hener
    obtain ⟨hTrotRel, hTvibRel, _⟩ :=
      relaxationTemps_pos hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hener
    have hPiMat : PiMat.PosDef :=
      relaxationTensorPi_posDef hδ hR hT₀ hTtr hTrot hTvib hτ.le hZrot hZvib hτc hPr hΘ htrace
        hener hpi
    have hFT_eq : FT = esbgkGaussianTr ρ u PiMat := by
      ext v; dsimp [FT]; rw [reducedTargetTr_apply, hmass_F, hvel_F, hΘ_F, hTtr_F, hTrot_F, hTvib_F]
    have hGT_eq : GT = fun v ↦ eRot δ R TrotRel * FT v := by
      ext v; dsimp [GT]; rw [reducedTargetRot_apply, hTtr_F, hTrot_F]
    have hHT_eq : HT = fun v ↦ eVib R T₀ TvibRel * FT v := by
      ext v; dsimp [HT]; rw [reducedTargetVib_apply, hTtr_F, hTvib_F]
    obtain ⟨hΔ_int, hΔ_nn, hΔ_iff, hΔ_eq⟩ := reducedBregman_integral_setup hδ hR hT₀ hρ hTtr hTrot
      hTvib hτ hZrot hZvib hτc hPr hener hpi hΘ htrace hF_pos hG_pos hH_pos hcov_int hF_mass
      hF_mom hF_cov hG_rot hH_vib hEnt_int hGrad_int hT_log hTarget_ent_int
    have hmon := reducedEntropy_esbgkTarget_le hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ.le hZrot
      hZvib hτc hPr hener hpi hZ hΘ htrace hF_pos hG_pos hH_pos hF_int hG_int hH_int hcov_int
      hF_mass hF_mom hF_cov hG_rot hH_vib hEnt_int
    have hΔ_zero : ∫ v,
        (reducedEntropyDensity δ R T₀ (FT v) (GT v) (HT v) -
          reducedEntropyDensity δ R T₀ (F v) (G v) (H v) -
          ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * (FT v - F v) +
            (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * (GT v - G v) +
            (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * (HT v - H v))) = 0 := by
      refine le_antisymm ?_ (integral_nonneg hΔ_nn)
      have hΔ_eq' : ∫ v,
          (reducedEntropyDensity δ R T₀ (FT v) (GT v) (HT v) -
            reducedEntropyDensity δ R T₀ (F v) (G v) (H v) -
            ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * (FT v - F v) +
              (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * (GT v - G v) +
              (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * (HT v - H v))) =
          reducedEntropy δ R T₀ FT GT HT - reducedEntropy δ R T₀ F G H -
            τ * reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc F G H := hΔ_eq
      rw [hΔ_eq', hzero, mul_zero, sub_zero]
      exact sub_nonpos.mpr hmon
    have hΔ_ae : ∀ᵐ v : Vec3,
        reducedEntropyDensity δ R T₀ (FT v) (GT v) (HT v) -
          reducedEntropyDensity δ R T₀ (F v) (G v) (H v) -
          ((reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * (FT v - F v) +
            (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * (GT v - G v) +
            (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * (HT v - H v)) = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hΔ_nn) hΔ_int).mp hΔ_zero
    have hae_trip : F =ᵐ[volume] FT ∧ G =ᵐ[volume] GT ∧ H =ᵐ[volume] HT :=
      ⟨hΔ_ae.mono fun v hv ↦ ((hΔ_iff v).mp hv).1,
        hΔ_ae.mono fun v hv ↦ ((hΔ_iff v).mp hv).2.1,
        hΔ_ae.mono fun v hv ↦ ((hΔ_iff v).mp hv).2.2⟩
    have hG_rot_eq : Trot = TrotRel := by
      have hm := integral_congr_ae hae_trip.2.1
      rw [hG_rot, hGT_eq] at hm
      have hGT_int : ∫ v, eRot δ R TrotRel * FT v = ρ * eRot δ R TrotRel := by
        rw [integral_const_mul, hFT_eq, integral_esbgkGaussianTr ρ u hPiMat, mul_comm]
      rw [hGT_int] at hm
      have he := mul_left_cancel₀ hρ.ne' hm
      rw [← eRotInv_eRot hδ.ne' hR.ne' (T := Trot), he, eRotInv_eRot hδ.ne' hR.ne']
    have hTtr_eq_Trot : Ttr = Trot := by
      have he : eRot δ R TrotRel = eRot δ R Trot := by rw [hG_rot_eq]
      dsimp [TrotRel] at he
      rw [relaxationTempRot_apply, eRot_eRotInv hδ.ne' hR.ne', relaxationEnergyRot_apply,
        eRot_apply, eRot_apply] at he
      have hdiff : Ttr - Trot = 0 :=
        mul_left_cancel₀ (by positivity : (τ / (Zrot * τc)) * ((δ / 2) * R) ≠ 0) (by linarith)
      linarith
    have hH_vib_eq : Tvib = TvibRel := by
      have hm := integral_congr_ae hae_trip.2.2
      rw [hH_vib, hHT_eq] at hm
      have hHT_int : ∫ v, eVib R T₀ TvibRel * FT v = ρ * eVib R T₀ TvibRel := by
        rw [integral_const_mul, hFT_eq, integral_esbgkGaussianTr ρ u hPiMat, mul_comm]
      rw [hHT_int] at hm
      have he := mul_left_cancel₀ hρ.ne' hm
      rw [← eVibInv_eVib hR hT₀ hTvib, he, eVibInv_eVib hR hT₀ hTvibRel]
    have hTtr_eq_Tvib : Ttr = Tvib := by
      have he : eVib R T₀ TvibRel = eVib R T₀ Tvib := by rw [hH_vib_eq]
      dsimp [TvibRel] at he
      rw [relaxationTempVib_apply, eVib_eVibInv hR hT₀ hEvibRel, relaxationEnergyVib_apply] at he
      have he2 : eVib R T₀ Ttr = eVib R T₀ Tvib :=
        sub_eq_zero.mp (mul_left_cancel₀ (by positivity : τ / (Zvib * τc) ≠ 0) (by linarith))
      rw [← eVibInv_eVib hR hT₀ hTtr, he2, eVibInv_eVib hR hT₀ hTvib]
    have hTtrRel_eq : TtrRel = Ttr := by
      dsimp [TtrRel]
      rw [relaxationTempTr_apply, relaxationEnergyTr_apply, ← hTtr_eq_Trot, ← hTtr_eq_Tvib,
        sub_self, mul_zero, sub_self, mul_zero, sub_zero, sub_zero, eTrInv_eTr hR.ne']
    have hΘ_eq_PiMat : Θ = PiMat := by
      ext a b
      have hm := integral_congr_ae (hae_trip.1.mono fun v hv ↦
        congrArg ((v a - u a) * (v b - u b) * ·) hv)
      rw [hF_cov a b, hFT_eq, integral_outer_esbgkGaussianTr ρ u hPiMat a b] at hm
      exact mul_left_cancel₀ hρ.ne' hm
    have hΘ_iso : Θ = (R * Ttr) • (1 : Mat3) := by
      ext a b
      have hab := congr_arg (fun M : Mat3 ↦ M a b) hΘ_eq_PiMat
      dsimp [PiMat] at hab
      rw [relaxationTensorPi_apply, hTtrRel_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, smul_eq_mul] at hab
      simp only [Matrix.smul_apply, smul_eq_mul] at hab ⊢
      have hdiff : Θ a b - (R * Ttr) * (1 : Mat3) a b = 0 :=
        mul_left_cancel₀ (one_div_ne_zero hPr_ne) (by
          rw [show (1 / Pr) * (Θ a b - (R * Ttr) * (1 : Mat3) a b) =
              Θ a b - ((R * Ttr) * (1 : Mat3) a b +
                ((Pr - 1) / Pr) * (Θ a b - (R * Ttr) * (1 : Mat3) a b)) by
            field_simp [hPr_ne]; ring]; linarith)
      linarith
    have hTeq_Ttr : Teq = Ttr := by
      rw [hTeq_eq, ← hTtr_eq_Trot, ← hTtr_eq_Tvib, ← eTot_apply, eTotInv_eTot hδ hR hT₀ hTtr]
    have hFT_Mtr : FT = Mtr := by
      ext v; dsimp [Mtr]
      rw [hFT_eq, reducedMaxwellianTr_apply, hmass_F, hvel_F, hTeq_Ttr, ← hΘ_eq_PiMat, hΘ_iso]
    have hGT_Mtr : GT = fun v ↦ eRot δ R Teq * Mtr v := by
      ext v; rw [hGT_eq, hFT_Mtr, ← hG_rot_eq, ← hTtr_eq_Trot, hTeq_Ttr]
    have hHT_Mtr : HT = fun v ↦ eVib R T₀ Teq * Mtr v := by
      ext v; rw [hHT_eq, hFT_Mtr, ← hH_vib_eq, ← hTtr_eq_Tvib, hTeq_Ttr]
    exact ⟨by simpa [hFT_Mtr] using hae_trip.1,
      by simpa [hGT_Mtr] using hae_trip.2.1,
      by simpa [hHT_Mtr] using hae_trip.2.2⟩
  · have hPi_iso : ((R * Teq) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (mul_pos hR hTeq_pos)
    have hm_Mtr : reducedMassDensity Mtr = reducedMassDensity F := by
      dsimp [Mtr]; rw [reducedMassDensity_apply, reducedMaxwellianTr_def,
        integral_esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F) hPi_iso]
    have hu_Mtr : reducedBulkVelocity Mtr = reducedBulkVelocity F := by
      ext a; dsimp [Mtr]
      rw [reducedBulkVelocity_apply, hm_Mtr, reducedMomentumDensity_apply, reducedMaxwellianTr_def,
        integral_coord_esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F) hPi_iso a,
        hmass_F, inv_mul_cancel_left₀ hρ.ne']
    have hΘ_Mtr : reducedTempTensor Mtr = (R * Teq) • (1 : Mat3) := by
      ext a b; dsimp [Mtr]
      rw [reducedTempTensor_apply, hm_Mtr, reducedPressureTensor_apply, hu_Mtr,
        reducedMaxwellianTr_def,
        integral_outer_esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F) hPi_iso a b,
        hmass_F, inv_mul_cancel_left₀ hρ.ne', Matrix.smul_apply, smul_eq_mul]
    have hTtr_Mtr : reducedTrTemp R Mtr = Teq := by
      rw [reducedTrTemp_apply, reducedSpecificTrEnergy_apply, hm_Mtr, hu_Mtr]
      have htr_tr : ∫ v, (1 / 2) * ‖v - reducedBulkVelocity F‖ ^ 2 * Mtr v =
          (1 / 2) * reducedMassDensity F * ((R * Teq) • (1 : Mat3)).trace := by
        dsimp [Mtr]; rw [reducedMaxwellianTr_def]
        exact integral_kineticEnergy_esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F)
          hPi_iso
      rw [htr_tr, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, hmass_F,
        eTrInv_apply]
      norm_num; field_simp [hρ.ne', hR.ne']
    have hTrot_Mtr : reducedRotTemp δ R Mtr (fun v ↦ eRot δ R Teq * Mtr v) = Teq := by
      rw [reducedRotTemp_apply, reducedSpecificRotEnergy_apply, hm_Mtr, integral_const_mul,
        ← reducedMassDensity_apply, hm_Mtr, hmass_F, mul_comm (eRot δ R Teq),
        inv_mul_cancel_left₀ hρ.ne', eRotInv_eRot hδ.ne' hR.ne']
    have hTvib_Mtr : reducedVibTemp R T₀ Mtr (fun v ↦ eVib R T₀ Teq * Mtr v) = Teq := by
      rw [reducedVibTemp_apply, reducedSpecificVibEnergy_apply, hm_Mtr, integral_const_mul,
        ← reducedMassDensity_apply, hm_Mtr, hmass_F, mul_comm (eVib R T₀ Teq),
        inv_mul_cancel_left₀ hρ.ne', eVibInv_eVib hR hT₀ hTeq_pos]
    obtain ⟨hcF, hcG, hcH⟩ := reducedTarget_congr_ae (δ := δ) (R := R) (T₀ := T₀)
      (Pr := Pr) (τ := τ) (Zrot := Zrot) (Zvib := Zvib) (τc := τc) haeF haeG haeH
    have hTtrRel_Teq : relaxationTempTr δ R T₀ τ Zrot Zvib τc Teq Teq Teq = Teq := by
      rw [relaxationTempTr_apply, relaxationEnergyTr_apply, sub_self, mul_zero, sub_self,
        mul_zero, sub_zero, sub_zero, eTrInv_eTr hR.ne']
    have hTT_tr : reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H = Mtr := by
      ext v; rw [hcF, reducedTargetTr_apply, hm_Mtr, hu_Mtr, hΘ_Mtr, hTtr_Mtr, hTrot_Mtr,
        hTvib_Mtr, hTtrRel_Teq, relaxationTensorPi_apply, sub_self, smul_zero, add_zero]
      exact (reducedMaxwellianTr_apply R (reducedMassDensity F) (reducedBulkVelocity F) Teq v).symm
    have hTT_rot : reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H =
        fun v ↦ eRot δ R Teq * Mtr v := by
      ext v; rw [hcG, reducedTargetRot_apply]
      have hsub : reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc Mtr
          (fun w ↦ eRot δ R Teq * Mtr w) (fun w ↦ eVib R T₀ Teq * Mtr w) = Mtr := by
        rw [← hcF, hTT_tr]
      rw [hsub, hTtr_Mtr, hTrot_Mtr, relaxationTempRot_apply, relaxationEnergyRot_apply,
        sub_self, mul_zero, add_zero, eRotInv_eRot hδ.ne' hR.ne']
    have hTT_vib : reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H =
        fun v ↦ eVib R T₀ Teq * Mtr v := by
      ext v; rw [hcH, reducedTargetVib_apply]
      have hsub : reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc Mtr
          (fun w ↦ eRot δ R Teq * Mtr w) (fun w ↦ eVib R T₀ Teq * Mtr w) = Mtr := by
        rw [← hcF, hTT_tr]
      rw [hsub, hTtr_Mtr, hTvib_Mtr, relaxationTempVib_apply, relaxationEnergyVib_apply,
        sub_self, mul_zero, add_zero, eVibInv_eVib hR hT₀ hTeq_pos]
    rw [reducedEntropyProduction_apply]
    have hae_zero : (fun v ↦
        (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 *
            reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 *
            reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
          (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 *
            reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc F G H v) =ᵐ[volume]
        (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [haeF, haeG, haeH] with v hvF hvG hvH
      rw [reducedCollisionOpTr_apply, reducedCollisionOpRot_apply, reducedCollisionOpVib_apply,
        hTT_tr, hTT_rot, hTT_vib, hvF, hvG, hvH, sub_self, sub_self, sub_self]
      simp
    rw [integral_congr_ae hae_zero, integral_zero]

/-- Pointwise reduced equilibrium characterization: for continuous `(F, G, H)` satisfying the
reduced H-theorem hypotheses, reduced entropy production vanishes if and only if
`(F, G, H) = (ℳ_{tr}[F], e_{rot}(T_{eq}) ℳ_{tr}[F], e_{vib}(T_{eq}) ℳ_{tr}[F])` everywhere
(Proposition at `ms.tex:1460-1487`, Eq. `eq-Htheo-reduced`). -/
theorem reducedEntropyProduction_eq_zero_iff
    {δ R T₀ ρ Ttr Trot Tvib τ Zrot Zvib τc Pr : ℝ}
    {u : EuclideanSpace ℝ (Fin 3)} {Θ : Matrix (Fin 3) (Fin 3) ℝ}
    {F G H : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hδ : 0 < δ) (hδ_le : δ ≤ 2) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : 0 < ρ)
    (hTtr : 0 < Ttr) (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (hτ : 0 < τ) (hZrot : 0 < Zrot) (hZvib : 0 < Zvib) (hτc : 0 < τc)
    (hPr : 2 / 3 < Pr ∧ Pr ≤ 1)
    (hener : RelaxationEnergyPosCond δ R T₀ τ Zrot Zvib τc Ttr)
    (hpi : RelaxationTensorPosCond δ R T₀ Pr τ Zrot Zvib τc Ttr)
    (hZ : τ / (Zrot * τc) + τ / (Zvib * τc) ≤ 3 / 5)
    (hΘ : Θ.PosDef) (htrace : Θ.trace = 3 * R * Ttr)
    (hF_pos : ∀ v, 0 < F v) (hG_pos : ∀ v, 0 < G v) (hH_pos : ∀ v, 0 < H v)
    (hF_cont : Continuous F) (hG_cont : Continuous G) (hH_cont : Continuous H)
    (hF_int : Integrable F) (hG_int : Integrable G) (hH_int : Integrable H)
    (hcov_int : ∀ a b : Fin 3, Integrable (fun v ↦ (v a - u a) * (v b - u b) * F v))
    (hF_mass : ∫ v, F v = ρ)
    (hF_mom : ∀ a : Fin 3, ∫ v, v a * F v = ρ * u a)
    (hF_cov : ∀ a b : Fin 3, ∫ v, (v a - u a) * (v b - u b) * F v = ρ * Θ a b)
    (hG_rot : ∫ v, G v = ρ * eRot δ R Trot)
    (hH_vib : ∫ v, H v = ρ * eVib R T₀ Tvib)
    (hEnt_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀ (F v) (G v) (H v)))
    (hGrad_int : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 * F v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 * G v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 * H v))
    (hT_log : Integrable (fun v ↦
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).1 *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.1 *
        reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v +
      (reducedEntropyGrad δ R T₀ (F v) (G v) (H v)).2.2 *
        reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v))
    (hTarget_ent_int : Integrable (fun v ↦ reducedEntropyDensity δ R T₀
      (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v)
      (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v)
      (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v))) :
    let Teq := reducedEqTemp δ R T₀ F G H
    let Mtr := reducedMaxwellianTr R (reducedMassDensity F) (reducedBulkVelocity F) Teq
    reducedEntropyProduction δ R T₀ Pr τ Zrot Zvib τc F G H = 0 ↔
      (F = Mtr ∧ G = (fun v ↦ eRot δ R Teq * Mtr v) ∧ H = (fun v ↦ eVib R T₀ Teq * Mtr v)) := by
  intro Teq Mtr
  have hae_iff := reducedEntropyProduction_eq_zero_iff_ae hδ hδ_le hR hT₀ hρ hTtr hTrot hTvib hτ
    hZrot hZvib hτc hPr hener hpi hZ hΘ htrace hF_pos hG_pos hH_pos hF_int hG_int hH_int hcov_int
    hF_mass hF_mom hF_cov hG_rot hH_vib hEnt_int hGrad_int hT_log hTarget_ent_int
  dsimp only at hae_iff
  rw [hae_iff]
  have hPi_cont : Continuous Mtr := by
    have hPi_iso : ((R * Teq) • (1 : Mat3)).PosDef := by
      have hTeq_pos : 0 < Teq := by
        obtain ⟨hmass_F, _, _, hTtr_F, hTrot_F, hTvib_F⟩ :=
          reduced_moments_eq hδ.ne' hR hT₀ hρ.ne' hTvib htrace hcov_int hF_mass hF_mom hF_cov
            hG_rot hH_vib
        have hevib_F : reducedSpecificVibEnergy F H = eVib R T₀ Tvib := by
          rw [reducedSpecificVibEnergy_apply, hmass_F, hH_vib, inv_mul_cancel_left₀ hρ.ne']
        dsimp [Teq]; rw [reducedEqTemp_apply,
          show reducedSpecificTrEnergy F = eTr R Ttr by
            rw [← hTtr_F, reducedTrTemp_apply, eTr_eTrInv hR.ne'],
          show reducedSpecificRotEnergy F G = eRot δ R Trot by
            rw [← hTrot_F, reducedRotTemp_apply, eRot_eRotInv hδ.ne' hR.ne'],
          hevib_F]
        exact eTotInv_pos hδ hR hT₀
          (add_pos (add_pos (eTr_pos hR hTtr) (eRot_pos hδ hR hTrot)) (eVib_pos hR hT₀ hTvib))
      exact Matrix.PosDef.one.smul (mul_pos hR hTeq_pos)
    let Pi := (R * Teq) • (1 : Mat3)
    let uF := reducedBulkVelocity F
    have hquad_cont : Continuous (fun v : Vec3 ↦ ⟪v - uF, Pi⁻¹.toEuclideanLin (v - uF)⟫) := by
      rw [show (fun v : Vec3 ↦ ⟪v - uF, Pi⁻¹.toEuclideanLin (v - uF)⟫) =
          fun v : Vec3 ↦ ∑ a : Fin 3, ∑ b : Fin 3, Pi⁻¹ a b * ((v a - uF a) * (v b - uF b)) by
        ext v; rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        change (Pi⁻¹.toEuclideanLin (v - uF)).ofLp a * (v.ofLp a - uF.ofLp a) =
          ∑ b : Fin 3, Pi⁻¹ a b * ((v.ofLp a - uF.ofLp a) * (v.ofLp b - uF.ofLp b))
        have hmul : (Pi⁻¹.toEuclideanLin (v - uF)).ofLp a =
            ∑ b : Fin 3, Pi⁻¹ a b * (v.ofLp b - uF.ofLp b) := rfl
        rw [hmul, Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring]
      simp only [Fin.sum_univ_three]
      have hc : ∀ a : Fin 3, Continuous (fun v : Vec3 ↦ v a - uF a) := fun a ↦
        (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.sub continuous_const
      fun_prop
    refine (Continuous.mul (continuous_const :
        Continuous (fun _ : Vec3 ↦ reducedMassDensity F / Real.sqrt (((2 * Real.pi) • Pi).det)))
      (Real.continuous_exp.comp
        ((continuous_const (y := -(1 / 2 : ℝ))).mul hquad_cont))).congr fun v ↦ ?_
    dsimp [Mtr, Pi, uF]
    rw [reducedMaxwellianTr_apply, esbgkGaussianTr_eq_formula (reducedMassDensity F)
      (reducedBulkVelocity F) hPi_iso v]
  refine ⟨fun ⟨hF, hG, hH⟩ ↦ ⟨MeasureTheory.Measure.eq_of_ae_eq hF hF_cont hPi_cont,
      MeasureTheory.Measure.eq_of_ae_eq hG hG_cont (continuous_const.mul hPi_cont),
      MeasureTheory.Measure.eq_of_ae_eq hH hH_cont (continuous_const.mul hPi_cont)⟩,
    fun ⟨hF, hG, hH⟩ ↦ by
      refine ⟨?_, ?_, ?_⟩
      · exact Filter.EventuallyEq.of_eq hF
      · exact Filter.EventuallyEq.of_eq hG
      · exact Filter.EventuallyEq.of_eq hH⟩

end Papers.arxiv_2202_10906
