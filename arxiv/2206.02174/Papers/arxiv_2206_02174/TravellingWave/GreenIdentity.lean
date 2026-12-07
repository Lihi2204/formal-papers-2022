module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v2),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Defs

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential

/-!
# Screened-Poisson Green Representation and Lamb Dipole Potential Identity

Whole-plane and half-plane Bessel Green representations and variational energy positivity for the
quasi-geostrophic shallow-water (QGSW) Lamb dipole of Shanfa Lai, Guolin Qin, and Weicheng Zhan
(`main.tex`, `arXiv:2206.02174v2`), proved under standard Lean
axioms:

1. **Whole-plane screened-Poisson Green representation**
   (`besselStreamWhole_eq_of_neg_laplacian_add_eq`): heat-semigroup subordination proof that every
   `C²` function `u : ℝ² → ℝ` with bounded `0`th, `1`st, and `2`nd derivatives satisfies
   `besselStreamWhole (-Δ u + u) = u`.
2. **Half-plane Green identity and positive variational energy for the Lamb dipole**
   (`neg_laplacian_add_lambStreamFun_eq_oddExtendSecond`,
   `tendsto_fderiv_lambStreamFun_cocompact`,
   `besselStreamWhole_oddExtendSecond_lambVorticity`, `besselPotentialHalfPlane_lambVorticity`,
   `qgswEnergy_lambVorticity_eq`, `qgswEnergy_lambVorticity_pos`): verification that
   `PDE.besselPotentialHalfPlane (lambVorticity lam W) = lambStreamFun lam W` everywhere on `ℝ²`
   and `0 < qgswEnergy lam (lambVorticity lam W)` for `1 < lam` and `0 < W`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v2`):
  - Section 1.2 (`(1.6)` / `\label{1.7}`, `(1.7)` / `\label{1.8}`) and Section 2 (`(2.2)` /
    `\label{1.10}`):
    `neg_laplacian_add_lambStreamFun_eq_oddExtendSecond`,
    `besselStreamWhole_oddExtendSecond_lambVorticity`,
    `besselPotentialHalfPlane_lambVorticity`.
  - Section 3 (`\label{sect2}`), Lemma `3.5` (`\label{lm2.4}`, lines 684–689):
    `qgswEnergy_lambVorticity_eq`, `qgswEnergy_lambVorticity_pos`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric PDE Set
open scoped Convolution ENNReal Laplacian Real RealInnerProductSpace Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Whole-plane screened-Poisson Green representation -/

private lemma integrableOn_exp_neg_Ioi_zero :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) volume := by
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ -Real.exp (-t)) (Ici 0) 0 :=
    (Real.continuous_exp.comp continuous_neg).neg.continuousWithinAt
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t :=
    fun t _ ↦ (((hasDerivAt_id' t).neg.exp).neg).congr_deriv (by simp)
  have htend : Tendsto (fun t : ℝ ↦ -Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun t _ ↦ (Real.exp_pos _).le) htend

/-- **Whole-plane screened-Poisson Green representation**: if `u : ℝ² → ℝ` is `C²` with bounded
`0`th, `1`st, and `2`nd derivatives and `-Δ u + u = f` everywhere on `ℝ²`, then
`besselStreamWhole f x = u x` for all `x ∈ ℝ²`. -/
theorem besselStreamWhole_eq_of_neg_laplacian_add_eq {u f : E2 → ℝ}
    (hu : ContDiff ℝ 2 u)
    (hu₀ : ∃ M₀, ∀ x, ‖u x‖ ≤ M₀)
    (hu₁ : ∃ M₁, ∀ x, ‖fderiv ℝ u x‖ ≤ M₁)
    (hu₂ : ∃ M₂, ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ M₂)
    (hpde : ∀ x, -Δ u x + u x = f x) (x : E2) :
    besselStreamWhole f x = u x := by
  rcases hu₀ with ⟨M₀, hM₀⟩
  rcases hu₁ with ⟨M₁, hM₁⟩
  rcases hu₂ with ⟨M₂, hM₂⟩
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg (u 0)).trans (hM₀ 0)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ u) 0)).trans (hM₂ 0)
  have hf_eq : f = (-1 : ℝ) • Δ u + u := by
    ext y; simp [← hpde y]
  have hΔ_cont : Continuous (Δ u) := hu.continuous_laplacian
  have hΔ_bdd : ∀ y, ‖Δ u y‖ ≤ 2 * M₂ := fun y ↦ by
    have h := TauCeti.norm_laplacian_le u y
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hM₂ y) zero_le_two)
  have hf_cont : Continuous f := by
    rw [hf_eq]
    exact (continuous_const.smul hΔ_cont).add hu.continuous
  set Mf : ℝ := 2 * M₂ + M₀
  have hMf_nn : 0 ≤ Mf := by positivity
  have hf_bdd : ∀ y, ‖f y‖ ≤ Mf := fun y ↦ by
    rw [hf_eq]
    calc ‖((-1 : ℝ) • Δ u + u) y‖
        ≤ ‖(-1 : ℝ) • Δ u y‖ + ‖u y‖ := norm_add_le _ _
      _ = ‖Δ u y‖ + ‖u y‖ := by simp
      _ ≤ 2 * M₂ + M₀ := add_le_add (hΔ_bdd y) (hM₀ y)
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * TauCeti.heatCauchyPotential u t x
  let g' : ℝ → ℝ := fun t ↦ -Real.exp (-t) * TauCeti.heatCauchyPotential f t x
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp continuous_neg).mul
      ((TauCeti.continuous_heatCauchyPotential hu.continuous hM₀).comp
        (continuous_id.prodMk continuous_const))
  have hg0 : g 0 = u x := by
    simp [g, TauCeti.heatCauchyPotential_zero]
  have hg_top : Tendsto g atTop (𝓝 0) := by
    let bg : ℝ → ℝ := fun t ↦ Real.exp (-t) * M₀
    have hbg : Tendsto bg atTop (𝓝 0) := by
      simpa only [bg, zero_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const M₀
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) hbg)
    dsimp only [g, bg]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (TauCeti.norm_heatCauchyPotential_le hM₀ t x)
      (Real.exp_pos _).le
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t (ht : 0 < t) ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      (((hasDerivAt_id' t).neg.exp)).congr_deriv (by simp)
    have hd2 : HasDerivAt (fun s : ℝ ↦ TauCeti.heatCauchyPotential u s x)
        (TauCeti.heatCauchyPotential (Δ u) t x) t :=
      TauCeti.hasDerivAt_heatCauchyPotential hu hM₀ hM₁ hM₂ ht x
    refine (hd1.mul hd2).congr_deriv ?_
    have hlin : TauCeti.heatCauchyPotential f t x =
        -TauCeti.heatCauchyPotential (Δ u) t x + TauCeti.heatCauchyPotential u t x := by
      rw [hf_eq, TauCeti.heatCauchyPotential_add (g₁ := (-1 : ℝ) • Δ u) (g₂ := u)
        (continuous_const.smul hΔ_cont) (fun y ↦ by simpa using hΔ_bdd y) hu.continuous hM₀ t x,
        TauCeti.heatCauchyPotential_smul]
      simp
    dsimp only [g']
    rw [hlin]
    ring
  have hg'_cont : Continuous g' :=
    (Real.continuous_exp.comp continuous_neg).neg.mul
      ((TauCeti.continuous_heatCauchyPotential hf_cont hf_bdd).comp
        (continuous_id.prodMk continuous_const))
  have hg'_int : IntegrableOn g' (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi_zero.const_mul Mf).mono' hg'_cont.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g']
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (TauCeti.norm_heatCauchyPotential_le hf_bdd t x)
      (Real.exp_pos _).le
  have hftc : ∫ t in Ioi (0 : ℝ), g' t = 0 - g 0 :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hg_cont.continuousWithinAt hg_deriv
      hg'_int hg_top
  have hu_eq : u x = ∫ t in Ioi (0 : ℝ), Real.exp (-t) * TauCeti.heatCauchyPotential f t x := by
    have hneg : ∫ t in Ioi (0 : ℝ),
        -(Real.exp (-t) * TauCeti.heatCauchyPotential f t x) = -u x := by
      simpa [g', hg0, neg_mul] using hftc
    rw [integral_neg] at hneg
    linarith
  let F : ℝ → E2 → ℝ := fun t z ↦ Real.exp (-t) * (TauCeti.heatKernel t z * f (x - z))
  have hF_meas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hprod_eq : (volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure E2) =
        (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ (univ : Set E2)) := by
      rw [Measure.restrict_prod_eq_prod_univ]
    rw [hprod_eq]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod MeasurableSet.univ)
    have hK_cont : ContinuousOn (fun p : ℝ × E2 ↦ TauCeti.heatKernel p.1 p.2)
        (Ioi (0 : ℝ) ×ˢ (univ : Set E2)) := by
      set S : Set (ℝ × E2) := Ioi (0 : ℝ) ×ˢ (univ : Set E2)
      have hhk1 : ContinuousOn (fun p : ℝ × E2 ↦ (4 * π * p.1)⁻¹) S :=
        (continuousOn_const.mul continuous_fst.continuousOn).inv₀ fun p (hp : p ∈ S) ↦
          mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (ne_of_gt hp.1)
      have hhk2 : ContinuousOn (fun p : ℝ × E2 ↦ Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))) S := by
        refine Real.continuous_exp.comp_continuousOn ?_
        exact ((continuous_norm.comp continuous_snd |>.pow 2).neg.continuousOn).div
          (continuousOn_const.mul continuous_fst.continuousOn) fun p (hp : p ∈ S) ↦
            mul_ne_zero (by norm_num) (ne_of_gt hp.1)
      refine (hhk1.mul hhk2).congr fun p _ ↦ ?_
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
      have hpow : (-(2 : ℝ) / 2) = -1 := by norm_num
      rw [hpow, Real.rpow_neg_one]
      rfl
    exact ((Real.continuous_exp.comp continuous_fst.neg).continuousOn).mul
      (hK_cont.mul ((hf_cont.comp (continuous_const.sub continuous_snd)).continuousOn))
  have hslice_int : ∀ {t : ℝ}, 0 < t → Integrable (fun z : E2 ↦ F t z) volume :=
    fun {t} ht ↦ by
      have h1 : Integrable (fun z : E2 ↦ f (x - z) * TauCeti.heatKernel t z) volume :=
        (TauCeti.integrable_heatKernel ht).bdd_mul
          (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
          (Eventually.of_forall fun z ↦ hf_bdd (x - z))
      exact (h1.congr (Eventually.of_forall fun z ↦ mul_comm _ _)).const_mul (Real.exp (-t))
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine integrable_prod_iff hF_meas |>.mpr ⟨?_, ?_⟩
    · exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ hslice_int ht
    · refine (integrableOn_exp_neg_Ioi_zero.const_mul Mf).mono' ?_ ?_
      · exact hF_meas.norm.integral_prod_right'
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        dsimp only [Function.uncurry_apply_pair]
        have hnn : ∀ z : E2, 0 ≤ ‖F t z‖ := fun _ ↦ norm_nonneg _
        rw [Real.norm_of_nonneg (integral_nonneg hnn)]
        have hle : ∀ z : E2, ‖F t z‖ ≤ Mf * Real.exp (-t) * TauCeti.heatKernel t z := fun z ↦ by
          dsimp only [F]
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (TauCeti.heatKernel_pos ht z).le]
          calc Real.exp (-t) * (TauCeti.heatKernel t z * ‖f (x - z)‖)
              ≤ Real.exp (-t) * (TauCeti.heatKernel t z * Mf) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hf_bdd (x - z)) (TauCeti.heatKernel_pos ht z).le)
                  (Real.exp_pos _).le
            _ = Mf * Real.exp (-t) * TauCeti.heatKernel t z := by ring
        calc ∫ z : E2, ‖F t z‖
            ≤ ∫ z : E2, Mf * Real.exp (-t) * TauCeti.heatKernel t z :=
              integral_mono (hslice_int ht).norm ((TauCeti.integrable_heatKernel ht).const_mul _)
                hle
          _ = Mf * Real.exp (-t) * ∫ z : E2, TauCeti.heatKernel t z := integral_const_mul _ _
          _ = Mf * Real.exp (-t) := by rw [TauCeti.integral_heatKernel ht, mul_one]
  have hconv_eq : ∫ t in Ioi (0 : ℝ), Real.exp (-t) * TauCeti.heatCauchyPotential f t x =
      ∫ t in Ioi (0 : ℝ), ∫ z : E2, F t z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [TauCeti.heatCauchyPotential_eq_convolution f ht x, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← integral_const_mul, F]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hae_z : ∀ᵐ z : E2 ∂volume,
      (∫ t in Ioi (0 : ℝ), F t z) = besselFundamental2D z * f (x - z) := by
    have h0 : ({0} : Set E2)ᶜ ∈ ae (volume : Measure E2) :=
      compl_mem_ae_iff.mpr (measure_singleton (0 : E2))
    filter_upwards [h0] with z (hz : z ≠ 0)
    have hpull : (fun t : ℝ ↦ F t z) =
        fun t : ℝ ↦ (Real.exp (-t) * TauCeti.heatKernel t z) * f (x - z) := by
      ext t; dsimp only [F]; ring
    rw [hpull, integral_mul_const, ← besselFundamental2D_eq_integral_heatKernel hz]
  rw [hu_eq, hconv_eq, hswap, integral_congr_ae hae_z]
  have hsub := integral_sub_left_eq_self
    (fun z : E2 ↦ besselFundamental2D z * f (x - z)) volume x
  simpa only [sub_sub_cancel, besselStreamWhole_apply] using hsub

/-! ### 2. Half-plane Green identity and positive energy for the Lamb dipole -/

private lemma lambStreamFun_reflectSecond (lam W : ℝ) (x : E2) :
    lambStreamFun lam W (reflectSecond x) = -lambStreamFun lam W x := by
  rw [reflectSecond_def]
  exact lambStreamFun_reflect lam W x

private lemma laplacian_lambStreamFun_reflectSecond (lam W : ℝ) (x : E2) :
    Δ (lambStreamFun lam W) (reflectSecond x) = -Δ (lambStreamFun lam W) x := by
  have hcomp : lambStreamFun lam W ∘ reflectSecond = -(lambStreamFun lam W) := by
    ext y; exact lambStreamFun_reflectSecond lam W y
  have h1 := congr_fun
    (TauCeti.laplacian_comp_linearIsometryEquiv_right reflectSecond (lambStreamFun lam W)) x
  change Δ (lambStreamFun lam W ∘ reflectSecond) x = Δ (lambStreamFun lam W) (reflectSecond x) at h1
  rw [← h1, hcomp, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
  have hf1 : fderiv ℝ (-(lambStreamFun lam W)) = -fderiv ℝ (lambStreamFun lam W) := by
    ext z v
    exact ContinuousLinearMap.ext_iff.mp (fderiv_neg (𝕜 := ℝ) (f := lambStreamFun lam W) (x := z)) v
  rw [hf1, fderiv_neg (𝕜 := ℝ), map_neg]

/-- Global screened-Poisson PDE for `lambStreamFun lam W` across all of `ℝ²` (`1 < lam`, `0 < W`):
`-Δ (lambStreamFun lam W) x + lambStreamFun lam W x = oddExtendSecond (lambVorticity lam W) x`. -/
theorem neg_laplacian_add_lambStreamFun_eq_oddExtendSecond {lam W : ℝ} (hlam : 1 < lam)
    (hW : 0 < W) (x : E2) :
    -Δ (lambStreamFun lam W) x + lambStreamFun lam W x =
      oddExtendSecond (lambVorticity lam W) x := by
  rcases lt_trichotomy 0 (x 1) with hpos | hzero | hneg
  · rw [oddExtendSecond_of_pos _ hpos]
    exact neg_laplacian_add_lambStreamFun_eq_lambVorticity hlam hW hpos
  · have hx0 : x 1 = 0 := hzero.symm
    have href : reflectSecond x = x := by
      ext i; fin_cases i <;> simp [hx0]
    have hlap0 : Δ (lambStreamFun lam W) x = 0 := by
      have h := laplacian_lambStreamFun_reflectSecond lam W x
      rw [href] at h
      linarith
    rw [hlap0, lambStreamFun_boundary_eq_zero lam W hx0, oddExtendSecond_of_zero _ hx0]
    ring
  · have hy : 0 < (reflectSecond x) 1 := by simp [hneg]
    have hpde := neg_laplacian_add_lambStreamFun_eq_lambVorticity hlam hW hy
    rw [laplacian_lambStreamFun_reflectSecond, lambStreamFun_reflectSecond] at hpde
    rw [oddExtendSecond_of_neg _ hneg]
    linarith

private lemma hasFDerivAt_norm_euclid {x : E2} (hx : x ≠ 0) :
    HasFDerivAt (norm : E2 → ℝ) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : E2 ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖x‖)) (‖x‖ ^ 2) := by
    simpa [Real.sqrt_sq hpos.le] using Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')
  have hcomp := hsqrt.comp_hasFDerivAt x hsq
  have heq : (Real.sqrt ∘ fun y : E2 ↦ ‖y‖ ^ 2) = norm := by
    ext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp [hpos.ne']

private lemma hasFDerivAt_coord_one (x : E2) :
    HasFDerivAt (fun z : E2 ↦ z 1) (innerSL ℝ (!₂[0, 1] : E2)) x := by
  have h : (fun z : E2 ↦ z 1) = fun z : E2 ↦ innerSL ℝ (!₂[0, 1] : E2) z := by
    ext z
    simp [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  rw [h]
  exact (innerSL ℝ (!₂[0, 1] : E2)).hasFDerivAt

private lemma norm_coord_one_clm : ‖innerSL ℝ (!₂[0, 1] : E2)‖ ≤ 1 := by
  rw [innerSL_apply_norm]
  have hsq : ‖(!₂[0, 1] : E2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (!₂[0, 1] : E2)]

private lemma tendsto_besselK_atTop (ν : ℝ) :
    Tendsto (Real.besselK ν) atTop (𝓝 0) := by
  let B : ℝ → ℝ := fun r ↦ Real.sqrt (2 * π) * Real.exp (ν ^ 2 / 2) * Real.exp (-r)
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [B, mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.sqrt (2 * π) * Real.exp (ν ^ 2 / 2))
  refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun r hr ↦ (Real.besselK_pos ν hr).le)
    (eventually_ge_atTop 1 |>.mono fun r hr ↦ ?_) hB
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  dsimp only [B]
  calc Real.besselK ν r
      ≤ Real.sqrt (2 * π / r) * Real.exp (-r + ν ^ 2 / (2 * r)) :=
        Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν hr0
    _ ≤ Real.sqrt (2 * π) * Real.exp (ν ^ 2 / 2) * Real.exp (-r) := by
        have h1 : Real.sqrt (2 * π / r) ≤ Real.sqrt (2 * π) :=
          Real.sqrt_le_sqrt (div_le_self (by positivity) hr)
        have h2 : Real.exp (-r + ν ^ 2 / (2 * r)) ≤ Real.exp (ν ^ 2 / 2) * Real.exp (-r) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hd : ν ^ 2 / (2 * r) ≤ ν ^ 2 / 2 :=
            div_le_div_of_nonneg_left (sq_nonneg ν) zero_lt_two (by linarith)
          linarith
        calc Real.sqrt (2 * π / r) * Real.exp (-r + ν ^ 2 / (2 * r))
            ≤ Real.sqrt (2 * π) * (Real.exp (ν ^ 2 / 2) * Real.exp (-r)) :=
              mul_le_mul h1 h2 (Real.exp_pos _).le (Real.sqrt_nonneg _)
          _ = Real.sqrt (2 * π) * Real.exp (ν ^ 2 / 2) * Real.exp (-r) := by ring

/-- Cocompact decay of `fderiv ℝ (lambStreamFun lam W)` at infinity for `1 < lam`. -/
theorem tendsto_fderiv_lambStreamFun_cocompact {lam W : ℝ} (hlam : 1 < lam) :
    Tendsto (fderiv ℝ (lambStreamFun lam W)) (cocompact E2) (𝓝 0) := by
  set a := lambRadius lam
  have ha : 0 < a := lambRadius_pos hlam
  set C := W * a / Real.besselK 1 a
  let g : ℝ → ℝ := fun r ↦ Real.besselK 1 r / r
  have hg_deriv : ∀ r > 0,
      HasDerivAt g (deriv (Real.besselK 1) r / r - Real.besselK 1 r / r ^ 2) r := fun r hr ↦ by
    have hK := (Real.hasDerivAt_besselK 1 hr).differentiableAt.hasDerivAt
    exact (hK.div (hasDerivAt_id' r) hr.ne').congr_deriv (by field_simp [hr.ne'])
  have hfderiv_outer : ∀ x : E2, a < ‖x‖ →
      fderiv ℝ (lambStreamFun lam W) x =
        C • (g ‖x‖ • innerSL ℝ (!₂[0, 1] : E2) +
          (x 1 * deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) := by
    intro x hx
    have hr : 0 < ‖x‖ := ha.trans hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp hr
    have hev : lambStreamFun lam W =ᶠ[𝓝 x] fun z : E2 ↦ C * (z 1 * g ‖z‖) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx]
        with z (hz : a < ‖z‖)
      have hz0 : z ≠ 0 := norm_pos_iff.mp (ha.trans hz)
      rw [lambStreamFun_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz0,
        lambRadialProfile_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz.not_ge]
      dsimp only [C, g]
      ring
    have hd_g : HasFDerivAt (fun z : E2 ↦ g ‖z‖) ((deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      have h1 := ((hg_deriv ‖x‖ hr).differentiableAt.hasDerivAt).comp_hasFDerivAt x
        (hasFDerivAt_norm_euclid hx0)
      refine h1.congr_fderiv ?_
      ext v; simp [smul_smul, mul_comm]
    have hd_prod : HasFDerivAt (fun z : E2 ↦ z 1 * g ‖z‖)
        (g ‖x‖ • innerSL ℝ (!₂[0, 1] : E2) +
          (x 1 * deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      have h1 := (hasFDerivAt_coord_one x).mul hd_g
      refine h1.congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    exact ((hd_prod.const_mul C).congr_of_eventuallyEq hev).fderiv
  let bound : ℝ → ℝ := fun r ↦ |C| * (|g r| + r * |deriv g r|)
  have hbound_tend : Tendsto bound atTop (𝓝 0) := by
    have hg_tend : Tendsto g atTop (𝓝 0) := by
      change Tendsto (fun r ↦ Real.besselK 1 r / r) atTop (𝓝 0)
      exact (tendsto_besselK_atTop 1).div_atTop tendsto_id
    have hrdg_tend : Tendsto (fun r : ℝ ↦ r * |deriv g r|) atTop (𝓝 0) := by
      have hev : (fun r : ℝ ↦ r * |deriv g r|) =ᶠ[atTop]
          fun r : ℝ ↦ |-(Real.besselK 0 r + Real.besselK 2 r) / 2 - g r| := by
        filter_upwards [eventually_gt_atTop 0] with r hr
        have hmul_eq : r * deriv g r = -(Real.besselK 0 r + Real.besselK 2 r) / 2 - g r := by
          rw [(hg_deriv r hr).deriv, Real.deriv_besselK_eq_neg_add_div 1 hr]
          have hsub1 : (1 : ℝ) - 1 = 0 := by norm_num
          have hadd1 : (1 : ℝ) + 1 = 2 := by norm_num
          rw [hsub1, hadd1]
          dsimp only [g]
          field_simp [hr.ne']
        calc r * |deriv g r|
            = |r| * |deriv g r| := by rw [abs_of_pos hr]
          _ = |r * deriv g r| := (abs_mul r _).symm
          _ = |-(Real.besselK 0 r + Real.besselK 2 r) / 2 - g r| := by rw [hmul_eq]
      rw [tendsto_congr' hev]
      have h0 := tendsto_besselK_atTop 0
      have h2 := tendsto_besselK_atTop 2
      have hcomb := (((h0.add h2).neg).div_const 2).sub hg_tend
      simpa using hcomb.abs
    simpa [bound] using (hg_tend.abs.add hrdg_tend).const_mul |C|
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (hbound_tend.comp tendsto_norm_cocompact_atTop)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop a)] with x hx
  have hr : 0 < ‖x‖ := ha.trans hx
  rw [hfderiv_outer x hx, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  calc ‖g ‖x‖ • innerSL ℝ (!₂[0, 1] : E2) +
          (x 1 * deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x‖
      ≤ ‖g ‖x‖ • innerSL ℝ (!₂[0, 1] : E2)‖ +
          ‖(x 1 * deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x‖ := norm_add_le _ _
    _ ≤ |g ‖x‖| * 1 + |x 1 * deriv g ‖x‖ * ‖x‖⁻¹| * ‖x‖ := by
        gcongr
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left norm_coord_one_clm (abs_nonneg _)
        · rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    _ ≤ |g ‖x‖| + ‖x‖ * |deriv g ‖x‖| := by
        have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
        rw [abs_mul, abs_mul, abs_inv, abs_of_pos hr, mul_one]
        have hcancel : |x 1| * |deriv g ‖x‖| * ‖x‖⁻¹ * ‖x‖ = |x 1| * |deriv g ‖x‖| := by
          field_simp [hr.ne']
        rw [hcancel]
        gcongr

private lemma exists_norm_lambStreamFun_and_fderivs_le {lam W : ℝ} (hlam : 1 < lam)
    (hW : 0 < W) :
    (∃ M₀, ∀ x, ‖lambStreamFun lam W x‖ ≤ M₀) ∧
    (∃ M₁, ∀ x, ‖fderiv ℝ (lambStreamFun lam W) x‖ ≤ M₁) ∧
    (∃ M₂, ∀ x, ‖fderiv ℝ (fderiv ℝ (lambStreamFun lam W)) x‖ ≤ M₂) := by
  have hcd := contDiff_lambStreamFun (W := W) hlam
  have hbdd0 : ∃ M₀, ∀ x, ‖lambStreamFun lam W x‖ ≤ M₀ := by
    obtain ⟨C, _, hC⟩ := exists_abs_lambStreamFun_le_exp hlam hW
    refine ⟨C, fun x ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (hC x).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg x))))
  have hbdd1 : ∃ M₁, ∀ x, ‖fderiv ℝ (lambStreamFun lam W) x‖ ≤ M₁ := by
    have htend := tendsto_fderiv_lambStreamFun_cocompact (W := W) hlam
    have hS : ∀ᶠ x in cocompact E2, ‖fderiv ℝ (lambStreamFun lam W) x‖ ≤ 1 :=
      (tendsto_zero_iff_norm_tendsto_zero.mp htend).eventually (ge_mem_nhds zero_lt_one)
    rw [hasBasis_cocompact.eventually_iff] at hS
    obtain ⟨K, hK_comp, hK_sub⟩ := hS
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      (hcd.continuous_fderiv (by norm_num)).continuousOn
    refine ⟨max M 1, fun x ↦ ?_⟩
    by_cases hxK : x ∈ K
    · exact (hM x hxK).trans (le_max_left M 1)
    · exact (hK_sub hxK).trans (le_max_right M 1)
  refine ⟨hbdd0, hbdd1, ?_⟩
  set a := lambRadius lam
  have ha : 0 < a := lambRadius_pos hlam
  set R := a + 1
  obtain ⟨M_in, hM_in⟩ := (isCompact_closedBall (0 : E2) R).exists_bound_of_continuousOn
    ((hcd.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero).continuousOn
  set C := W * a / Real.besselK 1 a
  let e₂ : E2 →L[ℝ] ℝ := innerSL ℝ (!₂[0, 1] : E2)
  let g : ℝ → ℝ := fun r ↦ Real.besselK 1 r / r
  let h : ℝ → ℝ := fun r ↦ deriv g r / r
  have hg_d : ∀ r > 0,
      HasDerivAt g (deriv (Real.besselK 1) r / r - Real.besselK 1 r / r ^ 2) r := fun r hr ↦ by
    have hK := (Real.hasDerivAt_besselK 1 hr).differentiableAt.hasDerivAt
    exact (hK.div (hasDerivAt_id' r) hr.ne').congr_deriv (by field_simp [hr.ne'])
  have hh_d : ∀ r > 0, HasDerivAt h
      (deriv (deriv (Real.besselK 1)) r / r ^ 2 - 3 * deriv (Real.besselK 1) r / r ^ 3 +
        3 * Real.besselK 1 r / r ^ 4) r := fun r hr ↦ by
    have hev : h =ᶠ[𝓝 r] fun s ↦ deriv (Real.besselK 1) s / s ^ 2 - Real.besselK 1 s / s ^ 3 := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      dsimp only [h]
      rw [(hg_d s hs).deriv]
      field_simp [hs.ne']
    have hK1 : HasDerivAt (Real.besselK 1) (deriv (Real.besselK 1) r) r :=
      (Real.hasDerivAt_besselK 1 hr).differentiableAt.hasDerivAt
    have hK2 : HasDerivAt (deriv (Real.besselK 1)) (deriv (deriv (Real.besselK 1)) r) r :=
      ((((Real.contDiffOn_besselK_Ioi 1).contDiffAt (isOpen_Ioi.mem_nhds hr)).derivWithin
        (m := 1) (by simp)).differentiableAt one_ne_zero).hasDerivAt
    have hd1 := hK2.div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr.ne')
    have hd2 := hK1.div ((hasDerivAt_id' r).pow 3) (pow_ne_zero 3 hr.ne')
    refine ((hd1.sub hd2).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Pi.pow_apply]
    field_simp [hr.ne']
    ring
  set Kbar := (Real.besselK 0 1 + Real.besselK 2 1) / 2 + Real.besselK 1 1
  set M_out := |C| * (20 * Kbar)
  refine ⟨max M_in M_out, fun x ↦ ?_⟩
  by_cases hxR : x ∈ closedBall (0 : E2) R
  · exact (hM_in x hxR).trans (le_max_left M_in M_out)
  · have hnormR : R < ‖x‖ := by simpa [mem_closedBall, dist_zero_right] using hxR
    have hr1 : 1 ≤ ‖x‖ := by linarith
    have hra : a < ‖x‖ := by linarith
    have hr0 : 0 < ‖x‖ := zero_lt_one.trans_le hr1
    let J : E2 →L[ℝ] E2 →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ E2).toContinuousLinearMap
    have hJ_eq : ∀ z : E2, J z = innerSL ℝ z := fun z ↦ by
      ext v; simp [J, InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    let L : E2 → E2 →L[ℝ] ℝ := fun z ↦
      C • (g ‖z‖ • e₂ + (z 1 * h ‖z‖) • J z)
    have hevL : fderiv ℝ (lambStreamFun lam W) =ᶠ[𝓝 x] L := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hra]
        with z (hz : a < ‖z‖)
      have hzr : 0 < ‖z‖ := ha.trans hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp hzr
      have hev_z : lambStreamFun lam W =ᶠ[𝓝 z] fun w : E2 ↦ C * (w 1 * g ‖w‖) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        have hw0 : w ≠ 0 := norm_pos_iff.mp (ha.trans hw)
        rw [lambStreamFun_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hw0,
          lambRadialProfile_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hw.not_ge]
        dsimp only [C, g]; ring
      have hd_g : HasFDerivAt (fun w : E2 ↦ g ‖w‖) (h ‖z‖ • innerSL ℝ z) z := by
        have h1 := ((hg_d ‖z‖ hzr).differentiableAt.hasDerivAt).comp_hasFDerivAt z
          (hasFDerivAt_norm_euclid hz0)
        refine h1.congr_fderiv ?_
        ext v; simp [h, smul_smul, div_eq_mul_inv]
      have hd_p : HasFDerivAt (fun w : E2 ↦ w 1 * g ‖w‖)
          (g ‖z‖ • e₂ + (z 1 * h ‖z‖) • J z) z := by
        refine ((hasFDerivAt_coord_one z).mul hd_g).congr_fderiv ?_
        ext v
        rw [hJ_eq]
        simp only [e₂, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
        ring
      exact ((hd_p.const_mul C).congr_of_eventuallyEq hev_z).fderiv
    have hx0 : x ≠ 0 := norm_pos_iff.mp hr0
    have hd_g_x : HasFDerivAt (fun z : E2 ↦ g ‖z‖) ((deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      refine (((hg_d ‖x‖ hr0).differentiableAt.hasDerivAt).comp_hasFDerivAt x
        (hasFDerivAt_norm_euclid hx0)).congr_fderiv ?_
      ext v; simp [smul_smul, mul_comm]
    have hd_h_x : HasFDerivAt (fun z : E2 ↦ h ‖z‖) ((deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      refine (((hh_d ‖x‖ hr0).differentiableAt.hasDerivAt).comp_hasFDerivAt x
        (hasFDerivAt_norm_euclid hx0)).congr_fderiv ?_
      ext v; simp [smul_smul, mul_comm]
    have hd_zh : HasFDerivAt (fun z : E2 ↦ z 1 * h ‖z‖)
        (h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) x := by
      refine ((hasFDerivAt_coord_one x).mul hd_h_x).congr_fderiv ?_
      ext v
      simp only [e₂, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    have hd_term1 := hd_g_x.smul_const e₂
    have hd_inner : HasFDerivAt J J x := J.hasFDerivAt
    have hd_term2 := hd_zh.smul hd_inner
    have hdL := ((hd_term1.add hd_term2).const_smul C).congr_of_eventuallyEq hevL
    rw [hdL.fderiv]
    have hproj_le : ‖e₂‖ ≤ 1 := norm_coord_one_clm
    have hK1_le : Real.besselK 1 ‖x‖ ≤ Kbar := by
      have h1 := Real.besselK_anti_right 1 zero_lt_one hr1
      have h0 : 0 ≤ (Real.besselK 0 1 + Real.besselK 2 1) / 2 := by
        have := Real.besselK_pos 0 zero_lt_one
        have := Real.besselK_pos 2 zero_lt_one
        positivity
      dsimp only [Kbar]; linarith
    have hdK1_le : |deriv (Real.besselK 1) ‖x‖| ≤ Kbar := by
      rw [Real.deriv_besselK_eq_neg_add_div 1 hr0]
      have hs1 : (1 : ℝ) - 1 = 0 := by norm_num
      have ha1 : (1 : ℝ) + 1 = 2 := by norm_num
      rw [hs1, ha1]
      have h0_pos := Real.besselK_pos 0 hr0
      have h2_pos := Real.besselK_pos 2 hr0
      have h0_le := Real.besselK_anti_right 0 zero_lt_one hr1
      have h2_le := Real.besselK_anti_right 2 zero_lt_one hr1
      have hK1_1 := Real.besselK_pos 1 zero_lt_one
      rw [abs_div, abs_neg, abs_of_pos (add_pos h0_pos h2_pos), abs_of_pos zero_lt_two]
      dsimp only [Kbar]; linarith
    have hddK1_le : |deriv (deriv (Real.besselK 1)) ‖x‖| ≤ 3 * Kbar := by
      have hode := Real.sq_mul_deriv_deriv_besselK_sub 1 hr0
      simp only [one_pow] at hode
      have hdd_eq : deriv (deriv (Real.besselK 1)) ‖x‖ =
          -deriv (Real.besselK 1) ‖x‖ / ‖x‖ + (1 + 1 / ‖x‖ ^ 2) * Real.besselK 1 ‖x‖ := by
        field_simp [hr0.ne']
        linarith
      rw [hdd_eq]
      have h1_inv : 1 / ‖x‖ ^ 2 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hr1) (sq_nonneg _)
      have hd_div : |-deriv (Real.besselK 1) ‖x‖ / ‖x‖| ≤ Kbar := by
        rw [abs_div, abs_neg, abs_of_pos hr0]
        exact (div_le_self (abs_nonneg _) hr1).trans hdK1_le
      have hK_nn : 0 ≤ Real.besselK 1 ‖x‖ := (Real.besselK_pos 1 hr0).le
      have hprod_nn : 0 ≤ (1 + 1 / ‖x‖ ^ 2) * Real.besselK 1 ‖x‖ :=
        mul_nonneg (by positivity) hK_nn
      calc |-deriv (Real.besselK 1) ‖x‖ / ‖x‖ + (1 + 1 / ‖x‖ ^ 2) * Real.besselK 1 ‖x‖|
          ≤ |-deriv (Real.besselK 1) ‖x‖ / ‖x‖| + |(1 + 1 / ‖x‖ ^ 2) * Real.besselK 1 ‖x‖| :=
            abs_add_le _ _
        _ = |-deriv (Real.besselK 1) ‖x‖ / ‖x‖| + (1 + 1 / ‖x‖ ^ 2) * Real.besselK 1 ‖x‖ := by
            rw [abs_of_nonneg hprod_nn]
        _ ≤ Kbar + 2 * Kbar := by nlinarith
        _ = 3 * Kbar := by ring
    have hdg_le : |deriv g ‖x‖| ≤ 2 * Kbar := by
      rw [(hg_d ‖x‖ hr0).deriv]
      have h1 : |deriv (Real.besselK 1) ‖x‖ / ‖x‖| ≤ Kbar := by
        rw [abs_div, abs_of_pos hr0]
        exact (div_le_self (abs_nonneg _) hr1).trans hdK1_le
      have h2 : |Real.besselK 1 ‖x‖ / ‖x‖ ^ 2| ≤ Kbar := by
        rw [abs_div, abs_of_pos (Real.besselK_pos 1 hr0), abs_of_pos (sq_pos_of_pos hr0)]
        exact (div_le_self (Real.besselK_pos 1 hr0).le (one_le_pow₀ hr1)).trans hK1_le
      calc |deriv (Real.besselK 1) ‖x‖ / ‖x‖ - Real.besselK 1 ‖x‖ / ‖x‖ ^ 2|
          ≤ |deriv (Real.besselK 1) ‖x‖ / ‖x‖| + |Real.besselK 1 ‖x‖ / ‖x‖ ^ 2| := abs_sub _ _
        _ ≤ Kbar + Kbar := add_le_add h1 h2
        _ = 2 * Kbar := by ring
    have hrh_le : ‖x‖ * |h ‖x‖| ≤ 2 * Kbar := by
      dsimp only [h]
      rw [abs_div, abs_of_pos hr0, mul_div_cancel₀ _ hr0.ne']
      exact hdg_le
    have hr2dh_le : ‖x‖ ^ 2 * |deriv h ‖x‖| ≤ 9 * Kbar := by
      have hexp : ‖x‖ ^ 2 * deriv h ‖x‖ =
          deriv (deriv (Real.besselK 1)) ‖x‖ - 3 * (deriv (Real.besselK 1) ‖x‖ / ‖x‖) +
            3 * (Real.besselK 1 ‖x‖ / ‖x‖ ^ 2) := by
        rw [(hh_d ‖x‖ hr0).deriv]
        field_simp [hr0.ne']
      have habs : ‖x‖ ^ 2 * |deriv h ‖x‖| = |‖x‖ ^ 2 * deriv h ‖x‖| := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hr0)]
      rw [habs, hexp]
      have h1 : |deriv (Real.besselK 1) ‖x‖ / ‖x‖| ≤ Kbar := by
        rw [abs_div, abs_of_pos hr0]; exact (div_le_self (abs_nonneg _) hr1).trans hdK1_le
      have h2 : |Real.besselK 1 ‖x‖ / ‖x‖ ^ 2| ≤ Kbar := by
        rw [abs_div, abs_of_pos (Real.besselK_pos 1 hr0), abs_of_pos (sq_pos_of_pos hr0)]
        exact (div_le_self (Real.besselK_pos 1 hr0).le (one_le_pow₀ hr1)).trans hK1_le
      calc |deriv (deriv (Real.besselK 1)) ‖x‖ - 3 * (deriv (Real.besselK 1) ‖x‖ / ‖x‖) +
              3 * (Real.besselK 1 ‖x‖ / ‖x‖ ^ 2)|
          ≤ |deriv (deriv (Real.besselK 1)) ‖x‖ - 3 * (deriv (Real.besselK 1) ‖x‖ / ‖x‖)| +
              |3 * (Real.besselK 1 ‖x‖ / ‖x‖ ^ 2)| := abs_add_le _ _
        _ ≤ |deriv (deriv (Real.besselK 1)) ‖x‖| + |3 * (deriv (Real.besselK 1) ‖x‖ / ‖x‖)| +
              |3 * (Real.besselK 1 ‖x‖ / ‖x‖ ^ 2)| := by gcongr; exact abs_sub _ _
        _ = |deriv (deriv (Real.besselK 1)) ‖x‖| + 3 * |deriv (Real.besselK 1) ‖x‖ / ‖x‖| +
              3 * |Real.besselK 1 ‖x‖ / ‖x‖ ^ 2| := by simp [abs_mul]
        _ ≤ 3 * Kbar + 3 * Kbar + 3 * Kbar := by linarith
        _ = 9 * Kbar := by ring
    have hx1 : |x 1| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have hn1 : ‖((deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x).smulRight e₂‖ ≤ 2 * Kbar := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_inv, abs_of_pos hr0, innerSL_apply_norm]
      have hcan : |deriv g ‖x‖| * ‖x‖⁻¹ * ‖x‖ * ‖e₂‖ = |deriv g ‖x‖| * ‖e₂‖ := by
        field_simp [hr0.ne']
      rw [hcan]
      exact (mul_le_of_le_one_right (abs_nonneg _) hproj_le).trans hdg_le
    have hn_zh : ‖h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x‖ ≤
        |h ‖x‖| + ‖x‖ * |deriv h ‖x‖| := by
      calc ‖h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x‖
          ≤ ‖h ‖x‖ • e₂‖ + ‖(x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x‖ := norm_add_le _ _
        _ ≤ |h ‖x‖| * 1 + |x 1 * deriv h ‖x‖ * ‖x‖⁻¹| * ‖x‖ := by
            gcongr
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left hproj_le (abs_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
        _ ≤ |h ‖x‖| + ‖x‖ * |deriv h ‖x‖| := by
            rw [abs_mul, abs_mul, abs_inv, abs_of_pos hr0, mul_one]
            have hcan : |x 1| * |deriv h ‖x‖| * ‖x‖⁻¹ * ‖x‖ = |x 1| * |deriv h ‖x‖| := by
              field_simp [hr0.ne']
            rw [hcan]; gcongr
    have hKbar_nn : 0 ≤ Kbar := by
      have := Real.besselK_pos 0 zero_lt_one
      have := Real.besselK_pos 1 zero_lt_one
      have := Real.besselK_pos 2 zero_lt_one
      dsimp only [Kbar]; positivity
    have hM_out_nn : 0 ≤ M_out := by dsimp only [M_out]; positivity
    refine (ContinuousLinearMap.opNorm_le_bound _ hM_out_nn fun v ↦ ?_).trans
      (le_max_right M_in M_out)
    simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply]
    rw [norm_smul, Real.norm_eq_abs, hJ_eq v, hJ_eq x]
    have ht1 : ‖(((deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v) • e₂‖ ≤ 2 * Kbar * ‖v‖ := by
      have hle := ContinuousLinearMap.le_opNorm (((deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x).smulRight e₂)
        v
      simpa only [ContinuousLinearMap.smulRight_apply] using
        hle.trans (mul_le_mul_of_nonneg_right hn1 (norm_nonneg v))
    have ht2 : ‖(x 1 * h ‖x‖) • innerSL ℝ v‖ ≤ 2 * Kbar * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, innerSL_apply_norm]
      calc |x 1| * |h ‖x‖| * ‖v‖
          ≤ (‖x‖ * |h ‖x‖|) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx1 (abs_nonneg _))
              (norm_nonneg v)
        _ ≤ 2 * Kbar * ‖v‖ := mul_le_mul_of_nonneg_right hrh_le (norm_nonneg v)
    have ht3 : ‖((h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v) • innerSL ℝ x‖ ≤
        11 * Kbar * ‖v‖ := by
      rw [norm_smul, innerSL_apply_norm]
      have hlv : ‖(h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v‖ ≤
          (|h ‖x‖| + ‖x‖ * |deriv h ‖x‖|) * ‖v‖ :=
        (ContinuousLinearMap.le_opNorm _ v).trans
          (mul_le_mul_of_nonneg_right hn_zh (norm_nonneg v))
      calc ‖(h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v‖ * ‖x‖
          ≤ ((|h ‖x‖| + ‖x‖ * |deriv h ‖x‖|) * ‖v‖) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hlv hr0.le
        _ = (‖x‖ * |h ‖x‖| + ‖x‖ ^ 2 * |deriv h ‖x‖|) * ‖v‖ := by ring
        _ ≤ (2 * Kbar + 9 * Kbar) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (add_le_add hrh_le hr2dh_le) (norm_nonneg v)
        _ = 11 * Kbar * ‖v‖ := by ring
    have hsum : ‖(((deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v) • e₂ +
          ((x 1 * h ‖x‖) • innerSL ℝ v +
            ((h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v) • innerSL ℝ x)‖ ≤
        20 * Kbar * ‖v‖ := by
      have h12 := norm_add_le (((deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v • e₂)
        ((x 1 * h ‖x‖) • innerSL ℝ v +
          ((h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v) • innerSL ℝ x)
      have h23 := norm_add_le ((x 1 * h ‖x‖) • innerSL ℝ v)
        (((h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v) • innerSL ℝ x)
      nlinarith [norm_nonneg v]
    calc |C| * ‖(((deriv g ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v) • e₂ +
            ((x 1 * h ‖x‖) • innerSL ℝ v +
              ((h ‖x‖ • e₂ + (x 1 * deriv h ‖x‖ * ‖x‖⁻¹) • innerSL ℝ x) v) • innerSL ℝ x)‖
        ≤ |C| * (20 * Kbar * ‖v‖) := mul_le_mul_of_nonneg_left hsum (abs_nonneg C)
      _ = M_out * ‖v‖ := by dsimp only [M_out]; ring

/-- **Whole-plane Green identity for the Lamb dipole**: for `1 < lam` and `0 < W`,
`besselStreamWhole (oddExtendSecond (lambVorticity lam W)) x = lambStreamFun lam W x` for every
`x ∈ ℝ²`. -/
theorem besselStreamWhole_oddExtendSecond_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    (x : E2) :
    besselStreamWhole (oddExtendSecond (lambVorticity lam W)) x = lambStreamFun lam W x := by
  obtain ⟨hb0, hb1, hb2⟩ := exists_norm_lambStreamFun_and_fderivs_le hlam hW
  exact besselStreamWhole_eq_of_neg_laplacian_add_eq (contDiff_lambStreamFun hlam) hb0 hb1 hb2
    (neg_laplacian_add_lambStreamFun_eq_oddExtendSecond hlam hW) x

/-- **Half-plane Green identity for the Lamb dipole**: for `1 < lam` and `0 < W`,
`PDE.besselPotentialHalfPlane (lambVorticity lam W) x = lambStreamFun lam W x` for every
`x ∈ ℝ²`. -/
theorem besselPotentialHalfPlane_lambVorticity {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W)
    (x : E2) :
    besselPotentialHalfPlane (lambVorticity lam W) x = lambStreamFun lam W x := by
  have hω2 : MemLp (lambVorticity lam W) 2 (volume.restrict upperHalfPlane) := by
    rw [upperHalfPlane_def]
    exact memLp_two_lambVorticity hlam hW
  rw [← besselStreamWhole_oddExtendSecond_eq hω2 x,
    besselStreamWhole_oddExtendSecond_lambVorticity hlam hW x]

/-- Exact variational energy formula for the Lamb dipole:
`qgswEnergy lam (lambVorticity lam W) = (W / 2) * impulseHalfPlane (lambVorticity lam W)`. -/
theorem qgswEnergy_lambVorticity_eq {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    qgswEnergy lam (lambVorticity lam W) = (W / 2) * impulseHalfPlane (lambVorticity lam W) := by
  have hω1 : MemLp (lambVorticity lam W) 1 (volume.restrict upperHalfPlane) := by
    rw [upperHalfPlane_def]; exact memLp_one_lambVorticity hlam hW
  have hω2 : MemLp (lambVorticity lam W) 2 (volume.restrict upperHalfPlane) := by
    rw [upperHalfPlane_def]; exact memLp_two_lambVorticity hlam hW
  have hint1 : IntegrableOn
      (fun x : E2 ↦ (1 / 2 : ℝ) * (lambVorticity lam W x *
        besselPotentialHalfPlane (lambVorticity lam W) x)) upperHalfPlane volume :=
    (integrableOn_mul_besselPotentialHalfPlane hω1 hω1 hω2).const_mul (1 / 2)
  have hint2 : IntegrableOn
      (fun x : E2 ↦ (1 / (2 * lam)) * (lambVorticity lam W x) ^ 2) upperHalfPlane volume :=
    hω2.integrable_sq.const_mul (1 / (2 * lam))
  rw [qgswEnergy_apply, besselKineticEnergy_def, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hint1 hint2, impulseHalfPlane_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_upperHalfPlane fun x _ ↦ ?_
  dsimp only
  rw [besselPotentialHalfPlane_lambVorticity hlam hW x, lambVorticity_def]
  have hlam0 : lam ≠ 0 := by linarith
  by_cases hle : lambStreamFun lam W x - W * x 1 ≤ 0
  · rw [max_eq_right hle]
    ring
  · push Not at hle
    rw [max_eq_left hle.le]
    field_simp [hlam0]
    ring

/-- Strict positivity of the variational energy `0 < qgswEnergy lam (lambVorticity lam W)` for
`1 < lam` and `0 < W`. -/
theorem qgswEnergy_lambVorticity_pos {lam W : ℝ} (hlam : 1 < lam) (hW : 0 < W) :
    0 < qgswEnergy lam (lambVorticity lam W) := by
  rw [qgswEnergy_lambVorticity_eq hlam hW, impulseHalfPlane_def, upperHalfPlane_def]
  exact mul_pos (half_pos hW) (setIntegral_impulse_lambVorticity_pos hlam hW)

end Papers.arxiv_2206_02174

end
