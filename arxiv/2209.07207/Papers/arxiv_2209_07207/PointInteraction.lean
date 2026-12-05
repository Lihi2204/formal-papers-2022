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


public import Papers.arxiv_2209_07207.SchrodingerForm

import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Three-Dimensional Point-Interaction Hamiltonians `-\Delta_\alpha` (Appendix B)

Complete unbounded self-adjoint operator theory of the Ter-Martirosyan–Skornyakov / Berezin–Faddeev
point-interaction Hamiltonians `-\Delta_\alpha` (`\alpha ∈ ℝ ∪ \{\infty\}`) on `L²(ℝ³)` for
`arXiv:2209.07207` (`v1`, Appendix B `\label{app:Delta-alpha}`) under standard Lean axioms.

## Main declarations

* Singular Green-kernel splitting:
  `greenKernelL2_notMem_freeNegLaplacian_domain`, `greenKernelL2_notMem_range_h2ToL2`,
  `inner_greenKernelL2`, `greenKernelDiffH2`, `h2ToL2_greenKernelDiffH2`,
  `evalZeroH2_greenKernelDiffH2`, `freeShiftedLaplacianCLE_greenKernelDiffH2`.
* Domain, `λ`-independence, and action: `pointInteractionOp`,
  `extPointInteractionOp`, `mem_pointInteractionOp_domain_iff`,
  `pointInteractionOp_apply_of_decomp`.
* Krein's rank-one resolvent formula and self-adjointness:
  `pointInteractionNegResolvent`, `isResolventAt_neg_pointInteractionNegResolvent`,
  `resolvent_pointInteractionOp_neg`, `isSelfAdjoint_pointInteractionOp`,
  `isSelfAdjoint_extPointInteractionOp`.
* Spectral structure, bound state, `H²_0` agreement, and locality:
  `pointInteractionOp_isNonnegative`, `pointInteractionBoundState`,
  `norm_pointInteractionBoundState`, `pointInteractionOp_pointInteractionBoundState`,
  `pointInteractionOp_eigenvalue_iff`, `h2ToL2_mem_pointInteractionOp_domain_iff`,
  `pointInteractionOp_eq_freeNegLaplacian_of_ae_zero_ball`.

## Formalization Notes

* In Appendix B (`main.tex`, line 1372), the bound-state formula for
  `\alpha < 0` is printed as `\Psi_\alpha(x) := \sqrt{-2|\alpha|}\,e^{-4\pi|\alpha||x|}/|x|` with a
  redundant minus sign next to `|\alpha|` under the square root; the normalized `L²(ℝ³)`
  eigenfunction of eigenvalue `-(4\pi\alpha)^2` has prefactor `\sqrt{2|\alpha|} = \sqrt{-2\alpha}`,
  formalized in `pointInteractionBoundState` with `norm_pointInteractionBoundState`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology FourierTransform
open scoped BesselPotentialSpace ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

/-! ### Section 1: Singular Green-kernel regularity and `G_λ - G_μ ∈ H²(ℝ³)` -/

/-- The Yukawa Green kernel `G_λ` (`λ > 0`) does not lie in `dom(-\Delta) = H²(ℝ³)`. -/
theorem greenKernelL2_notMem_freeNegLaplacian_domain {lam : ℝ} (hlam : 0 < lam) :
    greenKernelL2 lam hlam ∉ freeNegLaplacian.domain := by
  intro hmem
  rw [freeNegLaplacian_def, LinearPMap.mem_unitaryConj_domain_iff,
    MeasureTheory.mem_mulRealLp_domain_iff, LinearIsometryEquiv.symm_symm] at hmem
  have hae : (fun x : R3 ↦ ((-TauCeti.laplacianSymbol x : ℝ) : ℂ) *
        ((𝓕 (greenKernelL2 lam hlam) : L2R3) : R3 → ℂ) x) =ᵐ[MeasureTheory.volume]
      fun x : R3 ↦ ((4 * Real.pi ^ 2 * ‖x‖ ^ 2 / (4 * Real.pi ^ 2 * ‖x‖ ^ 2 + lam) : ℝ) : ℂ) := by
    filter_upwards [fourier_greenKernelL2 hlam] with x hx
    rw [hx, TauCeti.laplacianSymbol_apply, freeResolventSymbol_apply, neg_neg]
    push_cast; ring
  have hmem2 := hmem.ae_eq hae
  have hint := hmem2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Complex.norm_real] at hint
  let g : ℝ → ℝ := fun r ↦ (|4 * Real.pi ^ 2 * r ^ 2 / (4 * Real.pi ^ 2 * r ^ 2 + lam)|) ^ 2
  have hint_g : Integrable (fun x : R3 ↦ g ‖x‖) MeasureTheory.volume := hint
  rw [MeasureTheory.integrable_fun_norm_addHaar, finrank_r3] at hint_g
  set R : ℝ := Real.sqrt lam / (2 * Real.pi) + 1
  have hR_pos : 1 ≤ R := by dsimp [R]; linarith [div_pos (Real.sqrt_pos.mpr hlam) Real.two_pi_pos]
  have hint_R : IntegrableOn (fun r : ℝ ↦ r ^ 2 * g r) (Set.Ioi R) MeasureTheory.volume := by
    simpa [smul_eq_mul] using hint_g.mono_set (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ R))
  have hge : ∀ r ∈ Set.Ioi R, (1 / 4 : ℝ) ≤ r ^ 2 * g r := fun r (hr : R < r) ↦ by
    have hr1 : 1 ≤ r := hR_pos.trans hr.le
    have hnum : lam ≤ 4 * Real.pi ^ 2 * r ^ 2 := by
      have hlt : Real.sqrt lam / (2 * Real.pi) < r := by dsimp [R] at hr; linarith
      have hsr : Real.sqrt lam ≤ 2 * Real.pi * r := by
        linarith [(div_lt_iff₀ Real.two_pi_pos).mp hlt]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg lam) hsr 2
      rw [Real.sq_sqrt hlam.le] at hsq
      linarith
    have hfrac : (1 / 2 : ℝ) ≤ 4 * Real.pi ^ 2 * r ^ 2 / (4 * Real.pi ^ 2 * r ^ 2 + lam) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith
    have h14 : (1 / 4 : ℝ) ≤ g r := by
      dsimp only [g]; rw [abs_of_nonneg (by positivity)]; nlinarith
    nlinarith [sq_nonneg (r - 1)]
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 4 : ℝ)) (Set.Ioi R) MeasureTheory.volume :=
    hint_R.mono' aestronglyMeasurable_const <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_of_nonneg (by norm_num)]
      exact hge r hr
  have htop : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Ioi R) < ⊤ :=
    (integrableOn_const_iff).mp hconst |>.resolve_left (by norm_num)
  simp at htop

theorem greenKernelL2_notMem_range_h2ToL2 {lam : ℝ} (hlam : 0 < lam) :
    greenKernelL2 lam hlam ∉ Set.range h2ToL2 := by
  rw [range_h2ToL2_eq_freeNegLaplacian_domain]
  exact greenKernelL2_notMem_freeNegLaplacian_domain hlam

/-- Exact `L²(ℝ³)` inner product `⟪G_λ, G_μ⟫ = (4π (√λ + √μ))⁻¹` for `λ, μ > 0`. -/
theorem inner_greenKernelL2 {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ⟪greenKernelL2 lam hlam, greenKernelL2 mu hmu⟫_ℂ =
      ((4 * Real.pi * (Real.sqrt lam + Real.sqrt mu))⁻¹ : ℂ) := by
  rw [L2.inner_def]
  let g : ℝ → ℝ := fun r ↦
    (Real.exp (-Real.sqrt lam * r) / (4 * Real.pi * r)) *
      (Real.exp (-Real.sqrt mu * r) / (4 * Real.pi * r))
  have hae : (fun x : R3 ↦ ⟪greenKernelL2 lam hlam x, greenKernelL2 mu hmu x⟫_ℂ)
      =ᵐ[MeasureTheory.volume] fun x : R3 ↦ (g ‖x‖ : ℂ) := by
    filter_upwards [coeFn_greenKernelL2 lam hlam, coeFn_greenKernelL2 mu hmu] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm,
      greenKernel_apply, greenKernel_apply]
  have hint_g : Integrable (fun x : R3 ↦ g ‖x‖) MeasureTheory.volume := by
    have hi := L2.integrable_inner (𝕜 := ℂ) (greenKernelL2 lam hlam) (greenKernelL2 mu hmu)
    exact (Complex.reCLM.integrable_comp (hi.congr hae)).congr (ae_of_all _ fun _ ↦ by simp)
  have hofr := (Complex.ofRealCLM.integral_comp_comm hint_g).symm
  simp only [Complex.ofRealCLM_apply] at hofr
  rw [integral_congr_ae hae, ← hofr, MeasureTheory.integral_fun_norm_addHaar, finrank_r3]
  have hvol : (MeasureTheory.volume : MeasureTheory.Measure R3).real (Metric.ball 0 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  set s : ℝ := Real.sqrt lam + Real.sqrt mu
  have hs_pos : 0 < s := add_pos (Real.sqrt_pos.mpr hlam) (Real.sqrt_pos.mpr hmu)
  have hrad : (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • g r) = (16 * Real.pi ^ 2)⁻¹ * s⁻¹ := by
    calc (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • g r)
        = ∫ r in Set.Ioi (0 : ℝ), (16 * Real.pi ^ 2)⁻¹ * Real.exp (-s * r) :=
          setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
            dsimp only [g, s]; rw [smul_eq_mul]
            have hexp : Real.exp (-Real.sqrt lam * r) * Real.exp (-Real.sqrt mu * r) =
                Real.exp (-(Real.sqrt lam + Real.sqrt mu) * r) := by
              rw [← Real.exp_add]; congr 1; ring
            calc r ^ 2 * ((Real.exp (-Real.sqrt lam * r) / (4 * Real.pi * r)) *
                  (Real.exp (-Real.sqrt mu * r) / (4 * Real.pi * r)))
                = (16 * Real.pi ^ 2)⁻¹ *
                    (Real.exp (-Real.sqrt lam * r) * Real.exp (-Real.sqrt mu * r)) := by
                  field_simp [hr.ne']; ring
              _ = (16 * Real.pi ^ 2)⁻¹ * Real.exp (-(Real.sqrt lam + Real.sqrt mu) * r) := by
                  rw [hexp]
      _ = (16 * Real.pi ^ 2)⁻¹ * s⁻¹ := by
          rw [integral_const_mul]; congr 1
          have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt (fun u : ℝ ↦ -(s⁻¹ * Real.exp (-s * u)))
              (Real.exp (-s * t)) t := fun t _ ↦ by
            refine (((hasDerivAt_id t).const_mul (-s)).exp.const_mul s⁻¹).neg.congr_deriv ?_
            simp only [id_eq]; field_simp [hs_pos.ne']
          have hinf : Tendsto (fun u : ℝ ↦ -(s⁻¹ * Real.exp (-s * u))) atTop (𝓝 0) := by
            simpa using ((Real.tendsto_exp_atBot.comp
              (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs_pos))).const_mul s⁻¹).neg
          simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
            (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs_pos) 0) hinf
  rw [hvol, hrad, nsmul_eq_mul, smul_eq_mul]
  dsimp only [s]
  have hs_c : ((Real.sqrt lam : ℂ) + (Real.sqrt mu : ℂ)) ≠ 0 := by exact_mod_cast hs_pos.ne'
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi_c, hs_c]; ring

/-- Regularized Green-kernel difference `G_λ - G_μ ∈ H²(ℝ³)` (`λ, μ > 0`). -/
def greenKernelDiffH2 (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) : H2R3 :=
  ((mu - lam : ℝ) : ℂ) • freeResolventH2CLM lam hlam (greenKernelL2 mu hmu)

theorem h2ToL2_greenKernelDiffH2 {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    h2ToL2 (greenKernelDiffH2 lam mu hlam hmu) =
      greenKernelL2 lam hlam - greenKernelL2 mu hmu := by
  rw [greenKernelDiffH2, map_smul, h2ToL2_freeResolventH2CLM]
  apply (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).injective
  rw [map_smul, map_sub]
  change ((mu - lam : ℝ) : ℂ) • 𝓕 ((-freeNegLaplacian.resolvent (-(lam : ℂ)))
      (greenKernelL2 mu hmu)) =
    𝓕 (greenKernelL2 lam hlam) - 𝓕 (greenKernelL2 mu hmu)
  rw [neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM hlam,
    MeasureTheory.Lp.fourier_fourierMultiplierCLM]
  set mSym := (memLp_freeResolventSymbol hlam).toLp (freeResolventSymbol lam)
  set gFour : L2R3 := 𝓕 (greenKernelL2 mu hmu)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul ((mu - lam : ℝ) : ℂ) (mSym • gFour : L2R3),
    Lp.coeFn_lpSMul (r := 2) mSym gFour,
    (memLp_freeResolventSymbol hlam).coeFn_toLp,
    fourier_greenKernelL2 hlam, fourier_greenKernelL2 hmu,
    Lp.coeFn_sub (𝓕 (greenKernelL2 lam hlam)) (𝓕 (greenKernelL2 mu hmu))]
    with ξ hsm1 hsm2 hsym hfl hfm hsub
  change (((mu - lam : ℝ) : ℂ) • (mSym • gFour : L2R3)) ξ =
    ((𝓕 (greenKernelL2 lam hlam) - 𝓕 (greenKernelL2 mu hmu) : L2R3)) ξ
  rw [hsm1, hsub, Pi.smul_apply, Pi.sub_apply, hsm2]
  change ((mu - lam : ℝ) : ℂ) • (mSym ξ • gFour ξ) =
    (𝓕 (greenKernelL2 lam hlam) : L2R3) ξ - gFour ξ
  rw [hsym, hfm, hfl, smul_eq_mul, smul_eq_mul, freeResolventSymbol_apply,
    freeResolventSymbol_apply]
  have h1 : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + lam : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h2 : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + mu : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast at h1 h2 ⊢; field_simp [h1, h2]; ring

theorem evalZeroH2_greenKernelDiffH2 {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    evalZeroH2 (greenKernelDiffH2 lam mu hlam hmu) =
      -((Real.sqrt lam - Real.sqrt mu) / (4 * Real.pi) : ℂ) := by
  rw [greenKernelDiffH2, map_smul, evalZeroH2_freeResolventH2CLM, inner_greenKernelL2 hlam hmu,
    smul_eq_mul]
  have hs : Real.sqrt lam + Real.sqrt mu ≠ 0 :=
    (add_pos (Real.sqrt_pos.mpr hlam) (Real.sqrt_pos.mpr hmu)).ne'
  have hs_c : ((Real.sqrt lam : ℂ) + (Real.sqrt mu : ℂ)) ≠ 0 := by exact_mod_cast hs
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiff : ((mu - lam : ℝ) : ℂ) =
      ((Real.sqrt mu : ℂ) - (Real.sqrt lam : ℂ)) * ((Real.sqrt lam : ℂ) + (Real.sqrt mu : ℂ)) := by
    exact_mod_cast (by nlinarith [Real.sq_sqrt hlam.le, Real.sq_sqrt hmu.le] :
      mu - lam = (Real.sqrt mu - Real.sqrt lam) * (Real.sqrt lam + Real.sqrt mu))
  rw [hdiff]
  field_simp [hs_c, hpi_c]; ring

theorem freeShiftedLaplacianCLE_greenKernelDiffH2 {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) :
    freeShiftedLaplacianCLE mu hmu (greenKernelDiffH2 lam mu hlam hmu) =
      ((mu - lam : ℝ) : ℂ) • greenKernelL2 lam hlam := by
  have hsym : greenKernelDiffH2 lam mu hlam hmu = -greenKernelDiffH2 mu lam hmu hlam := by
    apply h2ToL2_injective
    rw [map_neg, h2ToL2_greenKernelDiffH2, h2ToL2_greenKernelDiffH2, neg_sub]
  rw [hsym, map_neg, greenKernelDiffH2, map_smul, ← freeShiftedLaplacianCLE_symm_apply hmu,
    ContinuousLinearEquiv.apply_symm_apply, ← neg_smul]
  congr 1; push_cast; ring

theorem pointInteraction_decomp_unique {lam : ℝ} (hlam : 0 < lam) {f₁ f₂ : H2R3} {c₁ c₂ : ℂ}
    (h : h2ToL2 f₁ + c₁ • greenKernelL2 lam hlam = h2ToL2 f₂ + c₂ • greenKernelL2 lam hlam) :
    f₁ = f₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    by_contra hne
    have hsub : (c₁ - c₂) • greenKernelL2 lam hlam = h2ToL2 (f₂ - f₁) := by
      rw [sub_smul, map_sub]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (c₁ • _), h, add_comm])
    have hmem : greenKernelL2 lam hlam ∈ Set.range h2ToL2 :=
      ⟨(c₁ - c₂)⁻¹ • (f₂ - f₁), by
        rw [map_smul, ← hsub, inv_smul_smul₀ (sub_ne_zero.mpr hne)]⟩
    exact greenKernelL2_notMem_range_h2ToL2 hlam hmem
  subst hc
  exact ⟨h2ToL2_injective (add_right_cancel h), rfl⟩

/-! ### Section 2: Definition of `-\Delta_\alpha`, `λ`-independence, and Krein's resolvent -/

private def pointInteractionDomain (α : ℝ) : Submodule ℂ L2R3 where
  carrier := {g : L2R3 | ∃ f : H2R3, ∃ c : ℂ,
    g = h2ToL2 f + c • greenKernelL2 1 one_pos ∧
      evalZeroH2 f = ((α + 1 / (4 * Real.pi) : ℝ) : ℂ) * c}
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f₁, c₁, rfl, hb₁⟩ ⟨f₂, c₂, rfl, hb₂⟩
    exact ⟨f₁ + f₂, c₁ + c₂, by rw [map_add, add_smul]; abel,
      by rw [map_add, hb₁, hb₂, mul_add]⟩
  smul_mem' := by
    rintro k _ ⟨f, c, rfl, hb⟩
    exact ⟨k • f, k * c, by rw [smul_add, map_smul, mul_smul],
      by rw [map_smul, smul_eq_mul, hb, mul_left_comm]⟩

/-- Three-dimensional point-interaction Hamiltonian `-\Delta_\alpha` (`\alpha ∈ ℝ`) on `L²(ℝ³)`. -/
def pointInteractionOp (α : ℝ) : L2R3 →ₗ.[ℂ] L2R3 where
  domain := pointInteractionDomain α
  toFun :=
    { toFun := fun g ↦
        freeShiftedLaplacianCLE 1 one_pos g.2.choose - (g : L2R3)
      map_add' := fun g₁ g₂ ↦ by
        have h1 := g₁.2.choose_spec.choose_spec.1
        have h2 := g₂.2.choose_spec.choose_spec.1
        have h12 := (g₁ + g₂).2.choose_spec.choose_spec.1
        have hsum : (g₁ : L2R3) + (g₂ : L2R3) =
            h2ToL2 (g₁.2.choose + g₂.2.choose) +
              (g₁.2.choose_spec.choose + g₂.2.choose_spec.choose) • greenKernelL2 1 one_pos := by
          calc (g₁ : L2R3) + (g₂ : L2R3)
              = (h2ToL2 g₁.2.choose + g₁.2.choose_spec.choose • greenKernelL2 1 one_pos) +
                  (h2ToL2 g₂.2.choose + g₂.2.choose_spec.choose • greenKernelL2 1 one_pos) :=
                congrArg₂ HAdd.hAdd h1 h2
            _ = _ := by rw [map_add, add_smul]; abel
        have huniq := pointInteraction_decomp_unique one_pos (f₁ := (g₁ + g₂).2.choose)
          (c₁ := (g₁ + g₂).2.choose_spec.choose)
          (f₂ := g₁.2.choose + g₂.2.choose)
          (c₂ := g₁.2.choose_spec.choose + g₂.2.choose_spec.choose)
          (h12.symm.trans ((Submodule.coe_add g₁ g₂).trans hsum))
        rw [huniq.1, map_add, Submodule.coe_add]; abel
      map_smul' := fun k g ↦ by
        have h1 := g.2.choose_spec.choose_spec.1
        have hk := (k • g).2.choose_spec.choose_spec.1
        have hsm : k • (g : L2R3) =
            h2ToL2 (k • g.2.choose) + (k * g.2.choose_spec.choose) • greenKernelL2 1 one_pos := by
          calc k • (g : L2R3)
              = k • (h2ToL2 g.2.choose + g.2.choose_spec.choose • greenKernelL2 1 one_pos) :=
                congrArg (k • ·) h1
            _ = _ := by rw [smul_add, map_smul, mul_smul]
        have huniq := pointInteraction_decomp_unique one_pos (f₁ := (k • g).2.choose)
          (c₁ := (k • g).2.choose_spec.choose)
          (f₂ := k • g.2.choose) (c₂ := k * g.2.choose_spec.choose)
          (hk.symm.trans ((Submodule.coe_smul k g).trans hsm))
        rw [huniq.1, map_smul, RingHom.id_apply, Submodule.coe_smul, smul_sub] }

/-- Extended point-interaction family `-\Delta_\alpha` (`\alpha ∈ ℝ ∪ \{\infty\}`), with
`\alpha = ⊤` equal to the free Laplacian `-\Delta`. -/
def extPointInteractionOp : WithTop ℝ → L2R3 →ₗ.[ℂ] L2R3
  | ⊤ => freeNegLaplacian
  | (α : ℝ) => pointInteractionOp α

@[simp] theorem extPointInteractionOp_top :
    extPointInteractionOp ⊤ = freeNegLaplacian := by rfl

@[simp] theorem extPointInteractionOp_coe (α : ℝ) :
    extPointInteractionOp (α : WithTop ℝ) = pointInteractionOp α := by rfl

private theorem pointInteraction_shift_aux (α : ℝ) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (f : H2R3) (c : ℂ) :
    let f' : H2R3 := f + c • greenKernelDiffH2 lam mu hlam hmu
    h2ToL2 f' + c • greenKernelL2 mu hmu = h2ToL2 f + c • greenKernelL2 lam hlam ∧
      (evalZeroH2 f' = ((α + Real.sqrt mu / (4 * Real.pi) : ℝ) : ℂ) * c ↔
        evalZeroH2 f = ((α + Real.sqrt lam / (4 * Real.pi) : ℝ) : ℂ) * c) ∧
      freeShiftedLaplacianCLE mu hmu f' - (mu : ℂ) • (h2ToL2 f + c • greenKernelL2 lam hlam) =
        freeShiftedLaplacianCLE lam hlam f -
          (lam : ℂ) • (h2ToL2 f + c • greenKernelL2 lam hlam) := by
  intro f'
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [f']
    rw [map_add, map_smul, h2ToL2_greenKernelDiffH2, smul_sub]; abel
  · dsimp only [f']
    rw [map_add, map_smul, evalZeroH2_greenKernelDiffH2, smul_eq_mul]
    have hrel : ((α + Real.sqrt mu / (4 * Real.pi) : ℝ) : ℂ) * c -
        c * -((Real.sqrt lam - Real.sqrt mu) / (4 * Real.pi) : ℂ) =
        ((α + Real.sqrt lam / (4 * Real.pi) : ℝ) : ℂ) * c := by push_cast; ring
    constructor <;> intro h
    · rw [← hrel]; linear_combination h
    · rw [← hrel] at h; linear_combination h
  · dsimp only [f']
    rw [map_add, map_smul, freeShiftedLaplacianCLE_greenKernelDiffH2, freeShiftedLaplacianCLE_apply,
      freeShiftedLaplacianCLE_apply, smul_comm c ((mu - lam : ℝ) : ℂ), smul_add, smul_add,
      Complex.ofReal_sub, sub_smul]
    abel

/-- `λ`-independent domain characterization `\label{eq:defDelta-alpha}` of `pointInteractionOp α`
at any spectral shift `lam > 0`. -/
theorem mem_pointInteractionOp_domain_iff (α : ℝ) {lam : ℝ} (hlam : 0 < lam) (g : L2R3) :
    g ∈ (pointInteractionOp α).domain ↔
      ∃ f : H2R3, ∃ c : ℂ, g = h2ToL2 f + c • greenKernelL2 lam hlam ∧
        evalZeroH2 f = ((α + Real.sqrt lam / (4 * Real.pi) : ℝ) : ℂ) * c := by
  change (∃ f : H2R3, ∃ c : ℂ, g = h2ToL2 f + c • greenKernelL2 1 one_pos ∧
    evalZeroH2 f = ((α + 1 / (4 * Real.pi) : ℝ) : ℂ) * c) ↔ _
  constructor
  · rintro ⟨f, c, rfl, hb⟩
    have hsh := pointInteraction_shift_aux α one_pos hlam f c
    rw [Real.sqrt_one] at hsh
    exact ⟨f + c • greenKernelDiffH2 1 lam one_pos hlam, c, hsh.1.symm, hsh.2.1.mpr hb⟩
  · rintro ⟨f, c, rfl, hb⟩
    have hsh := pointInteraction_shift_aux α hlam one_pos f c
    rw [Real.sqrt_one] at hsh
    exact ⟨f + c • greenKernelDiffH2 lam 1 hlam one_pos, c, hsh.1.symm, hsh.2.1.mpr hb⟩

/-- `λ`-independent action formula `(-\Delta_\alpha + lam) g = (-\Delta + lam) f_λ`. -/
theorem pointInteractionOp_apply_of_decomp (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (g : (pointInteractionOp α).domain) {f : H2R3} {c : ℂ}
    (hg : (g : L2R3) = h2ToL2 f + c • greenKernelL2 lam hlam) :
    pointInteractionOp α g = freeShiftedLaplacianCLE lam hlam f - (lam : ℂ) • (g : L2R3) := by
  have h1 := g.2.choose_spec.choose_spec.1
  have hsh := pointInteraction_shift_aux α hlam one_pos f c
  have huniq := pointInteraction_decomp_unique one_pos (f₁ := g.2.choose)
    (c₁ := g.2.choose_spec.choose) (f₂ := f + c • greenKernelDiffH2 lam 1 hlam one_pos) (c₂ := c)
    (by rw [← h1, hg, ← hsh.1])
  change freeShiftedLaplacianCLE 1 one_pos g.2.choose - (g : L2R3) = _
  rw [huniq.1, hg]
  simpa only [Complex.ofReal_one, one_smul] using hsh.2.2

/-- Krein's positive-shift resolvent operator
`(-\Delta + lam)⁻¹ + (α + √lam / (4π))⁻¹ |G_λ⟩⟨G_λ|`. -/
def pointInteractionNegResolvent (α lam : ℝ) (hlam : 0 < lam) : L2R3 →L[ℂ] L2R3 :=
  -freeNegLaplacian.resolvent (-(lam : ℂ)) +
    (((α + Real.sqrt lam / (4 * Real.pi))⁻¹ : ℝ) : ℂ) •
      ketBra (greenKernelL2 lam hlam) (greenKernelL2 lam hlam)

theorem pointInteractionNegResolvent_apply (α lam : ℝ) (hlam : 0 < lam) (F : L2R3) :
    pointInteractionNegResolvent α lam hlam F =
      (-freeNegLaplacian.resolvent (-(lam : ℂ))) F +
        (((α + Real.sqrt lam / (4 * Real.pi))⁻¹ : ℝ) : ℂ) •
          (⟪greenKernelL2 lam hlam, F⟫_ℂ • greenKernelL2 lam hlam) := by
  rw [pointInteractionNegResolvent, add_apply, smul_apply, ketBra_apply]

theorem isSelfAdjoint_pointInteractionNegResolvent (α lam : ℝ) (hlam : 0 < lam) :
    IsSelfAdjoint (pointInteractionNegResolvent α lam hlam) := by
  rw [pointInteractionNegResolvent]
  refine IsSelfAdjoint.add ?_ ?_
  · have hq_coer := MagneticSchrodinger.isSesqCoercive_shiftedForm freeDirichletForm_re_nonneg
      freeDirichletForm_shift_coercive hlam
    have hres : -freeNegLaplacian.resolvent (-(lam : ℂ)) =
        MagneticSchrodinger.formInv h1ToL2 _
          (MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) freeDirichletForm_herm lam)
          hq_coer := by
      rw [freeNegLaplacian_eq_formOperator,
        MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
          h1ToL2_injective denseRange_h1ToL2 freeDirichletForm_herm hq_coer, neg_neg]
    rw [hres, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact MagneticSchrodinger.formInv_isSymmetric _ hq_coer
  · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      (isSelfAdjoint_ketBra_self (greenKernelL2 lam hlam)).star_eq]

/-- **Krein's Resolvent Theorem**: for any `lam > 0` with
`α + √lam / (4π) ≠ 0`, `-pointInteractionNegResolvent α lam hlam` is the resolvent of
`pointInteractionOp α` at `-(lam : ℂ)`. -/
theorem isResolventAt_neg_pointInteractionNegResolvent (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hden : α + Real.sqrt lam / (4 * Real.pi) ≠ 0) :
    LinearPMap.IsResolventAt (pointInteractionOp α) (-(lam : ℂ))
      (-pointInteractionNegResolvent α lam hlam) := by
  set κ : ℝ := (α + Real.sqrt lam / (4 * Real.pi))⁻¹
  have hκ_mul : ((α + Real.sqrt lam / (4 * Real.pi) : ℝ) : ℂ) * (κ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hden, Complex.ofReal_one]
  have hmem (F : L2R3) : pointInteractionNegResolvent α lam hlam F ∈
      (pointInteractionOp α).domain := by
    rw [mem_pointInteractionOp_domain_iff α hlam]
    refine ⟨freeResolventH2CLM lam hlam F, (κ : ℂ) * ⟪greenKernelL2 lam hlam, F⟫_ℂ, ?_, ?_⟩
    · rw [pointInteractionNegResolvent_apply, h2ToL2_freeResolventH2CLM, mul_smul]
    · rw [evalZeroH2_freeResolventH2CLM, ← mul_assoc, hκ_mul, one_mul]
  have happ (F : L2R3) :
      pointInteractionOp α ⟨pointInteractionNegResolvent α lam hlam F, hmem F⟩ +
        (lam : ℂ) • pointInteractionNegResolvent α lam hlam F = F := by
    have hd : pointInteractionNegResolvent α lam hlam F =
        h2ToL2 (freeResolventH2CLM lam hlam F) +
          ((κ : ℂ) * ⟪greenKernelL2 lam hlam, F⟫_ℂ) • greenKernelL2 lam hlam := by
      rw [pointInteractionNegResolvent_apply, h2ToL2_freeResolventH2CLM, mul_smul]
    rw [pointInteractionOp_apply_of_decomp α hlam ⟨_, hmem F⟩ hd, sub_add_cancel,
      ← freeShiftedLaplacianCLE_symm_apply hlam, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨fun F ↦ (pointInteractionOp α).domain.neg_mem (hmem F), fun F ↦ ?_, fun g ↦ ?_⟩
  · have hsub : (⟨(-pointInteractionNegResolvent α lam hlam) F,
        (pointInteractionOp α).domain.neg_mem (hmem F)⟩ : (pointInteractionOp α).domain) =
        -⟨pointInteractionNegResolvent α lam hlam F, hmem F⟩ := Subtype.ext rfl
    rw [hsub, LinearPMap.map_neg, neg_apply, neg_smul, smul_neg, neg_neg, sub_neg_eq_add,
      add_comm]
    exact happ F
  · obtain ⟨f, c, hg, hb⟩ := (mem_pointInteractionOp_domain_iff α hlam (g : L2R3)).mp g.2
    have hact := pointInteractionOp_apply_of_decomp α hlam g hg
    have hsm : (-(lam : ℂ)) • (g : L2R3) - pointInteractionOp α g =
        -freeShiftedLaplacianCLE lam hlam f := by
      rw [hact, neg_smul]; abel
    rw [hsm, neg_apply, map_neg, neg_neg, pointInteractionNegResolvent_apply]
    have hf : freeResolventH2CLM lam hlam (freeShiftedLaplacianCLE lam hlam f) = f := by
      rw [← freeShiftedLaplacianCLE_symm_apply hlam, ContinuousLinearEquiv.symm_apply_apply]
    have hinn : ⟪greenKernelL2 lam hlam, freeShiftedLaplacianCLE lam hlam f⟫_ℂ = evalZeroH2 f := by
      rw [← evalZeroH2_freeResolventH2CLM hlam, hf]
    have hc_eq : (κ : ℂ) * evalZeroH2 f = c := by
      rw [hb, ← mul_assoc, mul_comm (κ : ℂ), hκ_mul, one_mul]
    rw [← h2ToL2_freeResolventH2CLM hlam, hf, hinn, ← mul_smul, hc_eq, ← hg]

theorem neg_ofReal_mem_resolventSet_pointInteractionOp (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hden : α + Real.sqrt lam / (4 * Real.pi) ≠ 0) :
    -(lam : ℂ) ∈ (pointInteractionOp α).resolventSet :=
  (isResolventAt_neg_pointInteractionNegResolvent α hlam hden).mem_resolventSet

theorem resolvent_pointInteractionOp_neg (α : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hden : α + Real.sqrt lam / (4 * Real.pi) ≠ 0) :
    (pointInteractionOp α).resolvent (-(lam : ℂ)) = -pointInteractionNegResolvent α lam hlam :=
  LinearPMap.resolvent_eq_of_isResolventAt
    (isResolventAt_neg_pointInteractionNegResolvent α hlam hden)

/-- **Self-adjointness of `-\Delta_\alpha`** (`\alpha ∈ ℝ`) on `L²(ℝ³)`. -/
theorem isSelfAdjoint_pointInteractionOp (α : ℝ) :
    IsSelfAdjoint (pointInteractionOp α) := by
  set lam : ℝ := (4 * Real.pi * |α| + 1) ^ 2
  have hlam : 0 < lam := by positivity
  have hden : α + Real.sqrt lam / (4 * Real.pi) ≠ 0 := by
    rw [Real.sqrt_sq (by positivity)]
    have hdiv : (4 * Real.pi * |α| + 1) / (4 * Real.pi) = |α| + 1 / (4 * Real.pi) := by
      field_simp [Real.pi_ne_zero]
    rw [hdiv]
    have hpos : 0 < α + (|α| + 1 / (4 * Real.pi)) := by
      linarith [neg_abs_le α, div_pos one_pos (by positivity : 0 < 4 * Real.pi)]
    exact hpos.ne'
  have hres := isResolventAt_neg_pointInteractionNegResolvent α hlam hden
  set R := -pointInteractionNegResolvent α lam hlam
  have hR_sym : ∀ x y : L2R3, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := by
    have hsa : IsSelfAdjoint R := (isSelfAdjoint_pointInteractionNegResolvent α lam hlam).neg
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  have hsym : (pointInteractionOp α).IsFormalAdjoint (pointInteractionOp α) := fun u w ↦ by
    set x : L2R3 := (-(lam : ℂ)) • (u : L2R3) - pointInteractionOp α u
    set y : L2R3 := (-(lam : ℂ)) • (w : L2R3) - pointInteractionOp α w
    have hu_eq : R x = (u : L2R3) := hres.apply_smul_sub u
    have hw_eq : R y = (w : L2R3) := hres.apply_smul_sub w
    have hAu : pointInteractionOp α u = (-(lam : ℂ)) • R x - x := by
      rw [hu_eq]; dsimp [x]; abel
    have hAw : pointInteractionOp α w = (-(lam : ℂ)) • R y - y := by
      rw [hw_eq]; dsimp [y]; abel
    rw [hAu, hAw, ← hu_eq, ← hw_eq, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, map_neg, Complex.conj_ofReal, hR_sym x y]
  refine LinearPMap.isSelfAdjoint_of_surjective_sub_smul hsym (μ := -lam) fun F ↦ ?_
  refine ⟨⟨R (-F), hres.mem_domain (-F)⟩, ?_⟩
  have h1 := congrArg Neg.neg (hres.smul_sub_apply (-F))
  rw [neg_sub, neg_neg] at h1
  dsimp only; rwa [RCLike.ofReal_neg]

theorem isSelfAdjoint_extPointInteractionOp (α : WithTop ℝ) :
    IsSelfAdjoint (extPointInteractionOp α) := by
  cases α with
  | top => exact isSelfAdjoint_freeNegLaplacian
  | coe a => exact isSelfAdjoint_pointInteractionOp a

/-! ### Section 3: Spectrum, bound state `\Psi_\alpha`, `H²_0` agreement, and locality -/

/-- Nonnegativity `-\Delta_\alpha ≥ 0` for `\alpha ≥ 0`. -/
theorem pointInteractionOp_isNonnegative {α : ℝ} (hα : 0 ≤ α) :
    (pointInteractionOp α).IsNonnegative := fun u ↦ by
  have hpos_all : ∀ n : ℕ,
      0 ≤ (⟪pointInteractionOp α u, (u : L2R3)⟫_ℂ).re + ((n : ℝ) + 1)⁻¹ * ‖(u : L2R3)‖ ^ 2 := by
    intro n
    set lam : ℝ := ((n : ℝ) + 1)⁻¹
    have hlam : 0 < lam := by positivity
    have hden_pos : 0 < α + Real.sqrt lam / (4 * Real.pi) :=
      add_pos_of_nonneg_of_pos hα (div_pos (Real.sqrt_pos.mpr hlam) (by positivity))
    have hres := isResolventAt_neg_pointInteractionNegResolvent α hlam hden_pos.ne'
    set F : L2R3 := pointInteractionOp α u + (lam : ℂ) • (u : L2R3)
    have hu_eq : (u : L2R3) = pointInteractionNegResolvent α lam hlam F := by
      have h := hres.apply_smul_sub u
      have hneg : (-(lam : ℂ)) • (u : L2R3) - pointInteractionOp α u = -F := by
        change (-(lam : ℂ)) • (u : L2R3) - pointInteractionOp α u =
          -(pointInteractionOp α u + (lam : ℂ) • (u : L2R3))
        rw [neg_smul]; abel
      rw [hneg, neg_apply, map_neg, neg_neg] at h
      exact h.symm
    have hlhs : (⟪pointInteractionOp α u, (u : L2R3)⟫_ℂ).re + lam * ‖(u : L2R3)‖ ^ 2 =
        (⟪F, pointInteractionNegResolvent α lam hlam F⟫_ℂ).re := by
      have hn : ‖(u : L2R3)‖ ^ 2 = (⟪(u : L2R3), (u : L2R3)⟫_ℂ).re := by
        simpa only [RCLike.re_to_complex] using
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (u : L2R3)
      rw [← hu_eq]; dsimp only [F]
      rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hn]
    rw [hlhs, pointInteractionNegResolvent_apply, inner_add_right, inner_smul_right,
      inner_smul_right, Complex.add_re]
    have hq_coer := MagneticSchrodinger.isSesqCoercive_shiftedForm freeDirichletForm_re_nonneg
      freeDirichletForm_shift_coercive hlam
    have h1 : 0 ≤ (⟪F, (-freeNegLaplacian.resolvent (-(lam : ℂ))) F⟫_ℂ).re := by
      rw [freeNegLaplacian_eq_formOperator,
        MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
          h1ToL2_injective denseRange_h1ToL2 freeDirichletForm_herm hq_coer, neg_neg,
        MagneticSchrodinger.inner_formInv_eq
          (MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) freeDirichletForm_herm lam) hq_coer]
      exact hq_coer.re_apply_self_nonneg _
    have h2 : 0 ≤ ((((α + Real.sqrt lam / (4 * Real.pi))⁻¹ : ℝ) : ℂ) *
        (⟪greenKernelL2 lam hlam, F⟫_ℂ * ⟪F, greenKernelL2 lam hlam⟫_ℂ)).re := by
      rw [← inner_conj_symm F (greenKernelL2 lam hlam), mul_comm ⟪_, _⟫_ℂ,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (inv_nonneg.mpr hden_pos.le) (sq_nonneg _)
    exact add_nonneg h1 h2
  have hlim : Tendsto (fun n : ℕ ↦
      (⟪pointInteractionOp α u, (u : L2R3)⟫_ℂ).re + ((n : ℝ) + 1)⁻¹ * ‖(u : L2R3)‖ ^ 2)
      atTop (𝓝 (⟪pointInteractionOp α u, (u : L2R3)⟫_ℂ).re) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa only [zero_mul, add_zero] using
      tendsto_const_nhds.add (hinv.mul_const (‖(u : L2R3)‖ ^ 2))
  rw [zero_mul, RCLike.re_to_complex, ← inner_conj_symm (u : L2R3), Complex.conj_re]
  exact ge_of_tendsto' hlim hpos_all

/-- Normalized bound-state eigenfunction `\Psi_\alpha(x) = \sqrt{-2\alpha} e^{-4\pi|\alpha||x|}/|x|`
of `-\Delta_\alpha` for `\alpha < 0`. -/
def pointInteractionBoundState (α : ℝ) (hα : α < 0) : L2R3 :=
  ((4 * Real.pi * Real.sqrt (-2 * α) : ℝ) : ℂ) •
    greenKernelL2 ((4 * Real.pi * α) ^ 2) (sq_pos_of_ne_zero (mul_ne_zero
      (mul_ne_zero (by norm_num) Real.pi_ne_zero) hα.ne))

theorem coeFn_pointInteractionBoundState {α : ℝ} (hα : α < 0) :
    (pointInteractionBoundState α hα : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ ((Real.sqrt (2 * |α|) * Real.exp (-4 * Real.pi * |α| * ‖x‖) / ‖x‖ : ℝ) : ℂ) := by
  have hlam : 0 < (4 * Real.pi * α) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hα.ne)
  filter_upwards [Lp.coeFn_smul ((4 * Real.pi * Real.sqrt (-2 * α) : ℝ) : ℂ)
      (greenKernelL2 ((4 * Real.pi * α) ^ 2) hlam),
    coeFn_greenKernelL2 ((4 * Real.pi * α) ^ 2) hlam] with x hsm hg
  rw [pointInteractionBoundState, hsm, Pi.smul_apply, hg, smul_eq_mul, ← Complex.ofReal_mul,
    greenKernel_apply]
  congr 1
  have habs : |α| = -α := abs_of_neg hα
  have hsq : Real.sqrt ((4 * Real.pi * α) ^ 2) = 4 * Real.pi * |α| := by
    rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  rw [hsq, habs]
  have h2 : 2 * -α = -2 * α := by ring
  rw [h2]; field_simp [Real.pi_ne_zero]

@[simp] theorem norm_pointInteractionBoundState {α : ℝ} (hα : α < 0) :
    ‖pointInteractionBoundState α hα‖ = 1 := by
  have hlam : 0 < (4 * Real.pi * α) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hα.ne)
  have hsq : ‖pointInteractionBoundState α hα‖ ^ 2 = 1 ^ 2 := by
    rw [pointInteractionBoundState, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, norm_greenKernelL2_sq hlam,
      Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi), abs_of_neg hα,
      Real.sq_sqrt (by linarith : 0 ≤ -2 * α)]
    have hα0 : α ≠ 0 := hα.ne
    field_simp [Real.pi_ne_zero, hα0]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

theorem pointInteractionBoundState_mem_domain {α : ℝ} (hα : α < 0) :
    pointInteractionBoundState α hα ∈ (pointInteractionOp α).domain := by
  have hlam : 0 < (4 * Real.pi * α) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hα.ne)
  rw [mem_pointInteractionOp_domain_iff α hlam]
  refine ⟨0, ((4 * Real.pi * Real.sqrt (-2 * α) : ℝ) : ℂ), ?_, ?_⟩
  · simp [pointInteractionBoundState]
  · have hzero : α + Real.sqrt ((4 * Real.pi * α) ^ 2) / (4 * Real.pi) = 0 := by
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi), abs_of_neg hα]
      field_simp [Real.pi_ne_zero]; ring
    rw [map_zero, hzero, Complex.ofReal_zero, zero_mul]

theorem pointInteractionOp_pointInteractionBoundState {α : ℝ} (hα : α < 0) :
    pointInteractionOp α ⟨pointInteractionBoundState α hα,
      pointInteractionBoundState_mem_domain hα⟩ =
      (-((4 * Real.pi * α) ^ 2 : ℝ) : ℂ) • pointInteractionBoundState α hα := by
  have hlam : 0 < (4 * Real.pi * α) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hα.ne)
  have hd : pointInteractionBoundState α hα =
      h2ToL2 0 + ((4 * Real.pi * Real.sqrt (-2 * α) : ℝ) : ℂ) •
        greenKernelL2 ((4 * Real.pi * α) ^ 2) hlam := by
    simp [pointInteractionBoundState]
  rw [pointInteractionOp_apply_of_decomp α hlam ⟨_, pointInteractionBoundState_mem_domain hα⟩ hd,
    map_zero, zero_sub, ← neg_smul]

private theorem pointInteractionOp_eq_zero_of_nonneg_eigenvalue {α E : ℝ} (hE : 0 ≤ E)
    {g : (pointInteractionOp α).domain} (heig : pointInteractionOp α g = (E : ℂ) • (g : L2R3)) :
    (g : L2R3) = 0 := by
  obtain ⟨f, c, hg, -⟩ := (mem_pointInteractionOp_domain_iff α one_pos (g : L2R3)).mp g.2
  have hact := pointInteractionOp_apply_of_decomp α one_pos g hg
  have hcle : freeShiftedLaplacianCLE 1 one_pos f = ((E + 1 : ℝ) : ℂ) • (g : L2R3) := by
    rw [heig] at hact
    have h1 : freeShiftedLaplacianCLE 1 one_pos f =
        (E : ℂ) • (g : L2R3) + (1 : ℂ) • (g : L2R3) := eq_add_of_sub_eq hact.symm
    rw [h1, ← add_smul, Complex.ofReal_add, Complex.ofReal_one]
  have hf_res : h2ToL2 f =
      ((E + 1 : ℝ) : ℂ) • (-freeNegLaplacian.resolvent (-((1 : ℝ) : ℂ))) (g : L2R3) := by
    have h1 := congrArg (freeResolventH2CLM 1 one_pos) hcle
    rw [← freeShiftedLaplacianCLE_symm_apply one_pos, ContinuousLinearEquiv.symm_apply_apply,
      map_smul] at h1
    have h2 := congrArg h2ToL2 h1
    rwa [map_smul, h2ToL2_freeResolventH2CLM] at h2
  have hae_four : ∀ᵐ ξ : R3 ∂MeasureTheory.volume,
      ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - E : ℝ) : ℂ) * ((𝓕 (g : L2R3) : L2R3) : R3 → ℂ) ξ = c := by
    set mSym := (memLp_freeResolventSymbol one_pos).toLp (freeResolventSymbol 1)
    set gFour : L2R3 := 𝓕 (g : L2R3)
    have hfg : gFour = ((E + 1 : ℝ) : ℂ) • (mSym • gFour : L2R3) +
        c • 𝓕 (greenKernelL2 1 one_pos) := by
      change (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ) (g : L2R3) = _
      conv_lhs => rw [hg, hf_res, neg_resolvent_freeNegLaplacian_eq_fourierMultiplierCLM one_pos]
      rw [map_add, map_smul, map_smul]
      change ((E + 1 : ℝ) : ℂ) • 𝓕 (MeasureTheory.Lp.fourierMultiplierCLM ℂ mSym (g : L2R3)) +
          c • 𝓕 (greenKernelL2 1 one_pos) = _
      rw [MeasureTheory.Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_add (((E + 1 : ℝ) : ℂ) • (mSym • gFour : L2R3))
        (c • 𝓕 (greenKernelL2 1 one_pos)),
      Lp.coeFn_smul ((E + 1 : ℝ) : ℂ) (mSym • gFour : L2R3),
      Lp.coeFn_lpSMul (r := 2) mSym gFour,
      (memLp_freeResolventSymbol one_pos).coeFn_toLp,
      Lp.coeFn_smul c (𝓕 (greenKernelL2 1 one_pos)),
      fourier_greenKernelL2 one_pos] with ξ hadd hsm1 hsm2 hsym hsmc hG
    have hfg_ξ := congrArg (fun u : L2R3 ↦ u ξ) hfg
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, hsm2, hsmc, Pi.smul_apply] at hfg_ξ
    have hfg_ξ' : gFour ξ =
        ((E + 1 : ℝ) : ℂ) • (mSym ξ • gFour ξ) + c • (𝓕 (greenKernelL2 1 one_pos) : L2R3) ξ :=
      hfg_ξ
    rw [hsym, hG, smul_eq_mul, smul_eq_mul, smul_eq_mul, freeResolventSymbol_apply] at hfg_ξ'
    have hden : ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast at hfg_ξ' hden ⊢
    field_simp [hden] at hfg_ξ'
    linear_combination hfg_ξ'
  have hint_fg : Integrable (fun ξ : R3 ↦ ‖((𝓕 (g : L2R3) : L2R3) : R3 → ℂ) ξ‖ ^ 2)
      MeasureTheory.volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      (Lp.memLp (𝓕 (g : L2R3))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hc0 : c = 0 := by
    by_contra hc_ne
    set r₀ : ℝ := Real.sqrt E / (2 * Real.pi)
    have hr₀_nn : 0 ≤ r₀ := div_nonneg (Real.sqrt_nonneg E) Real.two_pi_pos.le
    have hE_eq : E = 4 * Real.pi ^ 2 * r₀ ^ 2 := by
      dsimp [r₀]; rw [div_pow, Real.sq_sqrt hE]; field_simp [Real.pi_ne_zero]; ring
    set J : ℝ := ∫ ξ : R3, ‖((𝓕 (g : L2R3) : L2R3) : R3 → ℂ) ξ‖ ^ 2
    have hJ_nn : 0 ≤ J := integral_nonneg fun _ ↦ sq_nonneg _
    set K : ℝ := ‖c‖ ^ 2 / (64 * Real.pi ^ 3)
    have hK_pos : 0 < K := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hc_ne)) (by positivity)
    set δ : ℝ := K / (J + 1)
    have hδ_pos : 0 < δ := div_pos hK_pos (by positivity)
    let hrad_fn : ℝ → ℝ := fun r ↦
      if r ∈ Set.Ioo (r₀ + δ) (r₀ + 2 * δ) then ‖c‖ ^ 2 / (256 * Real.pi ^ 4 * r ^ 2 * δ ^ 2)
      else 0
    have hpt : ∀ᵐ ξ : R3 ∂MeasureTheory.volume,
        hrad_fn ‖ξ‖ ≤ ‖((𝓕 (g : L2R3) : L2R3) : R3 → ℂ) ξ‖ ^ 2 := by
      filter_upwards [hae_four] with ξ hξ
      dsimp only [hrad_fn]
      split_ifs with hmem
      · have hr_gt : r₀ + δ < ‖ξ‖ := hmem.1
        have hr_lt : ‖ξ‖ < r₀ + 2 * δ := hmem.2
        have hr_pos : 0 < ‖ξ‖ := by linarith
        have hdiff_pos : 0 < 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - E := by
          rw [hE_eq]
          have : r₀ ^ 2 < ‖ξ‖ ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_nonneg hr₀_nn, abs_of_pos hr_pos]; linarith)
          nlinarith [sq_pos_of_ne_zero Real.pi_ne_zero]
        have hdiff_le : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - E ≤ 16 * Real.pi ^ 2 * ‖ξ‖ * δ := by
          rw [hE_eq]
          have h1 : ‖ξ‖ - r₀ ≤ 2 * δ := by linarith
          have h2 : ‖ξ‖ + r₀ ≤ 2 * ‖ξ‖ := by linarith
          have h3 : (‖ξ‖ - r₀) * (‖ξ‖ + r₀) ≤ (2 * δ) * (2 * ‖ξ‖) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * Real.pi ^ 2)
          linarith
        have hnorm_eq := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hξ
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_pos.le, mul_pow] at hnorm_eq
        rw [div_le_iff₀ (by positivity)]
        have hsq_le : (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - E) ^ 2 ≤
            256 * Real.pi ^ 4 * ‖ξ‖ ^ 2 * δ ^ 2 := by
          have h := pow_le_pow_left₀ hdiff_pos.le hdiff_le 2
          linarith
        calc ‖c‖ ^ 2 = (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - E) ^ 2 *
                ‖((𝓕 (g : L2R3) : L2R3) : R3 → ℂ) ξ‖ ^ 2 := hnorm_eq.symm
          _ ≤ (256 * Real.pi ^ 4 * ‖ξ‖ ^ 2 * δ ^ 2) *
                ‖((𝓕 (g : L2R3) : L2R3) : R3 → ℂ) ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
          _ = ‖((𝓕 (g : L2R3) : L2R3) : R3 → ℂ) ξ‖ ^ 2 *
                (256 * Real.pi ^ 4 * ‖ξ‖ ^ 2 * δ ^ 2) := by ring
      · exact sq_nonneg _
    have hm_rad : Measurable (fun ξ : R3 ↦ hrad_fn ‖ξ‖) := by
      refine Measurable.ite (measurableSet_Ioo.preimage continuous_norm.measurable) ?_
        measurable_const
      fun_prop
    have hint_rad : Integrable (fun ξ : R3 ↦ hrad_fn ‖ξ‖) MeasureTheory.volume :=
      hint_fg.mono' hm_rad.aestronglyMeasurable
        (hpt.mono fun ξ hξ ↦ by
          rw [Real.norm_of_nonneg (by dsimp [hrad_fn]; split_ifs <;> positivity)]; exact hξ)
    have hle_J : (∫ ξ : R3, hrad_fn ‖ξ‖) ≤ J := integral_mono_ae hint_rad hint_fg hpt
    rw [MeasureTheory.integral_fun_norm_addHaar, finrank_r3] at hle_J
    have hvol : (MeasureTheory.volume : MeasureTheory.Measure R3).real (Metric.ball 0 1) =
        Real.pi * 4 / 3 := by
      rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
        one_mul, ENNReal.toReal_ofReal (by positivity)]
    have hrad_val : (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • hrad_fn r) =
        ‖c‖ ^ 2 / (256 * Real.pi ^ 4 * δ) := by
      have heq : Set.EqOn (fun r : ℝ ↦ r ^ (3 - 1) • hrad_fn r)
          (Set.indicator (Set.Ioo (r₀ + δ) (r₀ + 2 * δ))
            (fun _ ↦ ‖c‖ ^ 2 / (256 * Real.pi ^ 4 * δ ^ 2))) (Set.Ioi 0) := fun r (hr : 0 < r) ↦ by
        dsimp only [hrad_fn]
        split_ifs with hm
        · rw [Set.indicator_of_mem hm, smul_eq_mul]
          field_simp [hr.ne', hδ_pos.ne', Real.pi_ne_zero]
        · rw [Set.indicator_of_notMem hm, smul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr
          (fun r (hr : r ∈ Set.Ioo (r₀ + δ) (r₀ + 2 * δ)) ↦
            lt_of_le_of_lt (add_nonneg hr₀_nn hδ_pos.le) hr.1),
        setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
      field_simp [hδ_pos.ne', Real.pi_ne_zero]; ring
    rw [hvol, hrad_val, nsmul_eq_mul, smul_eq_mul] at hle_J
    have hcalc : (3 : ℝ) * (Real.pi * 4 / 3 * (‖c‖ ^ 2 / (256 * Real.pi ^ 4 * δ))) = J + 1 := by
      dsimp only [δ, K]
      have hne : J + 1 ≠ 0 := by positivity
      have hc_pos : ‖c‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hc_ne)).ne'
      field_simp [Real.pi_ne_zero, hne, hc_pos]; ring
    linarith [hle_J, hcalc]
  subst hc0
  have hzero_ae : ((𝓕 (g : L2R3) : L2R3) : R3 → ℂ) =ᵐ[MeasureTheory.volume] 0 := by
    set r₀ : ℝ := Real.sqrt E / (2 * Real.pi)
    have hsphere0 : (MeasureTheory.volume : MeasureTheory.Measure R3)
        (Metric.sphere (0 : R3) r₀) = 0 := by
      simpa using MeasureTheory.Measure.addHaar_sphere (μ := MeasureTheory.volume) (0 : R3) r₀
    have hnot_sphere : ∀ᵐ ξ : R3 ∂MeasureTheory.volume, ξ ∉ Metric.sphere (0 : R3) r₀ :=
      ae_iff.mpr <| by convert hsphere0 using 2; ext ξ; simp
    filter_upwards [hae_four, hnot_sphere] with ξ hξ hns
    rw [mem_sphere_zero_iff_norm] at hns
    have hnz : 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - E ≠ 0 := by
      intro h0
      have hsq : (2 * Real.pi * ‖ξ‖) ^ 2 = (Real.sqrt E) ^ 2 := by
        rw [Real.sq_sqrt hE]; linarith
      have habs : 2 * Real.pi * ‖ξ‖ = Real.sqrt E :=
        (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg E)).mp hsq
      exact hns ((eq_div_iff Real.two_pi_pos.ne').mpr (by linarith))
    exact (mul_eq_zero.mp hξ).resolve_left (Complex.ofReal_ne_zero.mpr hnz)
  apply (MeasureTheory.Lp.fourierTransformₗᵢ R3 ℂ).injective
  rw [map_zero]
  exact Lp.ext (hzero_ae.trans (Lp.coeFn_zero ℂ 2 _).symm)

private theorem greenKernelL2_congr {l₁ l₂ : ℝ} (h : l₁ = l₂) (hl₁ : 0 < l₁) :
    greenKernelL2 l₁ hl₁ = greenKernelL2 l₂ (h ▸ hl₁) := by
  subst h; rfl

/-- **Complete real point-spectrum theorem for `-\Delta_\alpha`**:
for `\alpha ≥ 0` there are no real eigenvalues; for `\alpha < 0` the unique real eigenvalue is
`-(4\pi\alpha)^2`, and its eigenspace is spanned by `pointInteractionBoundState α`. -/
theorem pointInteractionOp_eigenvalue_iff (α E : ℝ) (g : (pointInteractionOp α).domain) :
    pointInteractionOp α g = (E : ℂ) • (g : L2R3) ↔
      (g : L2R3) = 0 ∨
        ∃ hα : α < 0, E = -(4 * Real.pi * α) ^ 2 ∧
          ∃ k : ℂ, (g : L2R3) = k • pointInteractionBoundState α hα := by
  constructor
  · intro heig
    rcases le_or_gt 0 E with hE | hE
    · exact Or.inl (pointInteractionOp_eq_zero_of_nonneg_eigenvalue hE heig)
    · set lam : ℝ := -E
      have hlam : 0 < lam := neg_pos.mpr hE
      by_cases hden : α + Real.sqrt lam / (4 * Real.pi) = 0
      · have hα : α < 0 := by
          have : 0 < Real.sqrt lam / (4 * Real.pi) :=
            div_pos (Real.sqrt_pos.mpr hlam) (by positivity)
          linarith
        have hlam_eq : lam = (4 * Real.pi * α) ^ 2 := by
          have hs : Real.sqrt lam = -4 * Real.pi * α := by
            field_simp [Real.pi_ne_zero] at hden; linarith
          have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hs
          rw [Real.sq_sqrt hlam.le] at hsq
          linarith
        have hE_eq : E = -(4 * Real.pi * α) ^ 2 := by linarith
        obtain ⟨f, c, hg, -⟩ := (mem_pointInteractionOp_domain_iff α hlam (g : L2R3)).mp g.2
        have hact := pointInteractionOp_apply_of_decomp α hlam g hg
        have hf0 : freeShiftedLaplacianCLE lam hlam f = 0 := by
          have hlam_c : (lam : ℂ) = -(E : ℂ) := by simp [lam]
          have h1 : pointInteractionOp α g + (lam : ℂ) • (g : L2R3) = 0 := by
            rw [heig, hlam_c, neg_smul, add_neg_cancel]
          rw [hact, sub_add_cancel] at h1; exact h1
        have hf_eq0 : f = 0 := (freeShiftedLaplacianCLE lam hlam).injective
          (hf0.trans (map_zero _).symm)
        have hG_eq : greenKernelL2 lam hlam =
            greenKernelL2 ((4 * Real.pi * α) ^ 2) (hlam_eq ▸ hlam) :=
          greenKernelL2_congr hlam_eq hlam
        have hsc : ((4 * Real.pi * Real.sqrt (-2 * α) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr <|
            mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
              (Real.sqrt_pos.mpr (by linarith)).ne'
        refine Or.inr ⟨hα, hE_eq, c / ((4 * Real.pi * Real.sqrt (-2 * α) : ℝ) : ℂ), ?_⟩
        rw [hg, hf_eq0, map_zero, zero_add, pointInteractionBoundState, hG_eq, smul_smul,
          div_mul_cancel₀ _ hsc]
      · have hres := isResolventAt_neg_pointInteractionNegResolvent α hlam hden
        have hlam_c : -(lam : ℂ) = (E : ℂ) := by simp [lam]
        have h0 : (-(lam : ℂ)) • (g : L2R3) - pointInteractionOp α g = 0 := by
          rw [heig, hlam_c, sub_self]
        have hg0 := hres.apply_smul_sub g
        rw [h0, map_zero] at hg0
        exact Or.inl hg0.symm
  · rintro (h0 | ⟨hα, rfl, k, hk⟩)
    · have hg0 : g = 0 := Subtype.ext h0
      rw [hg0, LinearPMap.map_zero, Submodule.coe_zero, smul_zero]
    · have hg_eq : g = k • ⟨pointInteractionBoundState α hα,
          pointInteractionBoundState_mem_domain hα⟩ := Subtype.ext hk
      rw [hg_eq, LinearPMap.map_smul, pointInteractionOp_pointInteractionBoundState hα,
        Submodule.coe_smul_of_tower, Subtype.coe_mk, Complex.ofReal_neg, smul_comm]

/-- On `H²(ℝ³)`, `-\Delta_\alpha` has domain `{f ∈ H²(ℝ³) : f(0) = 0}` and agrees with `-\Delta`. -/
theorem h2ToL2_mem_pointInteractionOp_domain_iff (α : ℝ) (f : H2R3) :
    h2ToL2 f ∈ (pointInteractionOp α).domain ↔ evalZeroH2 f = 0 := by
  rw [mem_pointInteractionOp_domain_iff α one_pos]
  constructor
  · rintro ⟨f', c, h, hb⟩
    have huniq := pointInteraction_decomp_unique one_pos (f₁ := f) (c₁ := 0) (f₂ := f') (c₂ := c)
      (by simpa using h)
    rw [huniq.1, hb, ← huniq.2, mul_zero]
  · intro hf0
    exact ⟨f, 0, by simp, by simp [hf0]⟩

theorem pointInteractionOp_h2ToL2 (α : ℝ) {f : H2R3} (hf0 : evalZeroH2 f = 0) :
    pointInteractionOp α ⟨h2ToL2 f, (h2ToL2_mem_pointInteractionOp_domain_iff α f).mpr hf0⟩ =
      freeNegLaplacian (h2EquivDomain f) := by
  have hd : h2ToL2 f = h2ToL2 f + (0 : ℂ) • greenKernelL2 1 one_pos := by simp
  rw [pointInteractionOp_apply_of_decomp α one_pos _ hd, freeShiftedLaplacianCLE_apply,
    Subtype.coe_mk, add_sub_cancel_right]

/-- **Locality of `-\Delta_\alpha` away from the origin**: any `g ∈ dom(-\Delta_\alpha)` vanishing
almost everywhere on a ball `B(0, r)` (`r > 0`) lies in `dom(-\Delta)` with
`-\Delta_\alpha g = -\Delta g`. -/
theorem pointInteractionOp_eq_freeNegLaplacian_of_ae_zero_ball (α : ℝ)
    (g : (pointInteractionOp α).domain) {r : ℝ} (hr : 0 < r)
    (hzero : ∀ᵐ x : R3 ∂(MeasureTheory.volume.restrict (Metric.ball 0 r)), (g : L2R3) x = 0) :
    ∃ hmem : (g : L2R3) ∈ freeNegLaplacian.domain,
      pointInteractionOp α g = freeNegLaplacian ⟨(g : L2R3), hmem⟩ := by
  obtain ⟨f, c, hg, hb⟩ := (mem_pointInteractionOp_domain_iff α one_pos (g : L2R3)).mp g.2
  have hc0 : c = 0 := by
    by_contra hc_ne
    set f_c₀ := BesselPotentialSpace.toZeroAtInftyCLM finrank_r3_lt_four f
    set M : ℝ := ‖f_c₀.toBCF‖
    have hM_nn : 0 ≤ M := norm_nonneg _
    have hf_ae : (h2ToL2 f : R3 → ℂ) =ᵐ[MeasureTheory.volume] (f_c₀ : R3 → ℂ) := by
      have h1 := BesselPotentialSpace.inclusion_toLp_ae_eq_toZeroAtInftyCLM finrank_r3_lt_four
        (by norm_num : (0 : ℝ) ≤ 2) f
      have h2 : (h2ToL2 f : R3 → ℂ) =
          ((BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) f).toLp : R3 → ℂ) := by
        rw [h2ToL2_apply]
      exact h2 ▸ h1
    have hf_le (x : R3) : ‖(f_c₀ : R3 → ℂ) x‖ ≤ M :=
      BoundedContinuousFunction.norm_coe_le_norm (f := f_c₀.toBCF) x
    set δ : ℝ := min (min r 1) (‖c‖ * Real.exp (-1) / (8 * Real.pi * (M + 1)))
    have hδ_pos : 0 < δ :=
      lt_min (lt_min hr one_pos)
        (div_pos (mul_pos (norm_pos_iff.mpr hc_ne) (Real.exp_pos _)) (by positivity))
    have hδ_le_r : δ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_le_c : δ ≤ ‖c‖ * Real.exp (-1) / (8 * Real.pi * (M + 1)) := min_le_right _ _
    have hvol_pos : 0 < (MeasureTheory.volume : MeasureTheory.Measure R3)
        (Metric.ball 0 δ \ {0}) := by
      rw [measure_sdiff_null (by simp : (MeasureTheory.volume : MeasureTheory.Measure R3) {0} = 0),
        EuclideanSpace.volume_ball_fin_three]
      positivity
    have hae_ball : ∀ᵐ x : R3 ∂MeasureTheory.volume,
        x ∈ Metric.ball (0 : R3) δ \ {0} →
          ‖c‖ * (Real.exp (-‖x‖) / (4 * Real.pi * ‖x‖)) ≤ M := by
      rw [ae_restrict_iff' measurableSet_ball] at hzero
      have hdecomp : (g : L2R3) =ᵐ[MeasureTheory.volume]
          fun x ↦ (f_c₀ : R3 → ℂ) x + c * (greenKernel 1 x : ℂ) := by
        conv_lhs => rw [hg]
        filter_upwards [Lp.coeFn_add (h2ToL2 f) (c • greenKernelL2 1 one_pos),
          hf_ae, Lp.coeFn_smul c (greenKernelL2 1 one_pos),
          coeFn_greenKernelL2 1 one_pos] with x hadd hf hsm hG
        rw [hadd, Pi.add_apply, hf, hsm, Pi.smul_apply, hG, smul_eq_mul]
      filter_upwards [hzero, hdecomp] with x hx0 hxd hx_mem
      have hxr : x ∈ Metric.ball (0 : R3) r :=
        Metric.ball_subset_ball hδ_le_r hx_mem.1
      have hgx0 : (g : L2R3) x = 0 := hx0 hxr
      rw [hgx0] at hxd
      have heq : c * (greenKernel 1 x : ℂ) = -(f_c₀ : R3 → ℂ) x :=
        eq_neg_of_add_eq_zero_right hxd.symm
      have hn := congrArg norm heq
      rw [norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (greenKernel_nonneg 1 x), greenKernel_apply, Real.sqrt_one,
        neg_one_mul] at hn
      exact hn.le.trans (hf_le x)
    have hexists : ∃ x ∈ Metric.ball (0 : R3) δ \ {0},
        ‖c‖ * (Real.exp (-‖x‖) / (4 * Real.pi * ‖x‖)) ≤ M := by
      by_contra hno
      push Not at hno
      have hsub : Metric.ball (0 : R3) δ \ {0} ⊆
          {x : R3 | ¬ (x ∈ Metric.ball (0 : R3) δ \ {0} →
            ‖c‖ * (Real.exp (-‖x‖) / (4 * Real.pi * ‖x‖)) ≤ M)} := fun x hx h ↦
        not_lt_of_ge (h hx) (hno x hx)
      exact hvol_pos.ne' (measure_mono_null hsub (ae_iff.mp hae_ball))
    obtain ⟨x, ⟨hx_ball, hx_ne⟩, hx_le⟩ := hexists
    rw [mem_ball_zero_iff] at hx_ball
    rw [mem_singleton_iff] at hx_ne
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-‖x‖) :=
      Real.exp_le_exp.mpr (by linarith)
    have hgt : M + 1 < ‖c‖ * (Real.exp (-‖x‖) / (4 * Real.pi * ‖x‖)) := by
      have h1 : 4 * Real.pi * ‖x‖ * (M + 1) < ‖c‖ * Real.exp (-1) := by
        have hlt : ‖x‖ ≤ ‖c‖ * Real.exp (-1) / (8 * Real.pi * (M + 1)) := hx_ball.le.trans hδ_le_c
        have hmul := (le_div_iff₀ (by positivity : 0 < 8 * Real.pi * (M + 1))).mp hlt
        nlinarith [mul_pos (mul_pos Real.pi_pos hx_pos) (by positivity : 0 < M + 1)]
      have h2 : 4 * Real.pi * ‖x‖ * (M + 1) < ‖c‖ * Real.exp (-‖x‖) :=
        h1.trans_le (mul_le_mul_of_nonneg_left hexp_ge (norm_nonneg c))
      rwa [mul_div_assoc', lt_div_iff₀ (by positivity : 0 < 4 * Real.pi * ‖x‖), mul_comm (M + 1)]
    linarith
  subst hc0
  rw [mul_zero] at hb
  rw [zero_smul, add_zero] at hg
  have hmem : (g : L2R3) ∈ freeNegLaplacian.domain := hg ▸ h2ToL2_mem_freeNegLaplacian_domain f
  refine ⟨hmem, ?_⟩
  have hge : g = ⟨h2ToL2 f, (h2ToL2_mem_pointInteractionOp_domain_iff α f).mpr hb⟩ :=
    Subtype.ext hg
  calc pointInteractionOp α g
      = pointInteractionOp α
          ⟨h2ToL2 f, (h2ToL2_mem_pointInteractionOp_domain_iff α f).mpr hb⟩ :=
        congrArg (pointInteractionOp α) hge
    _ = freeNegLaplacian (h2EquivDomain f) := pointInteractionOp_h2ToL2 α hb
    _ = freeNegLaplacian ⟨(g : L2R3), hmem⟩ :=
        congrArg freeNegLaplacian (Subtype.ext ((coe_h2EquivDomain f).trans hg.symm))

end Papers.arxiv_2209_07207
