module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Bor, Connor Jackman, Serge Tabachnikov,
   "Bicycling geodesics are Kirchhoff rods", arXiv:2208.11242, https://arxiv.org/abs/2208.11242,
   DOI: https://doi.org/10.1088/1361-6544/acd613. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2208_11242.SingularCurves
public import Papers.arxiv_2208_11242.VariationalFlow
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Normal and Singular Dichotomy and Normality of All Bicycle Geodesics

Formalization of the variational normal/singular dichotomy (`main.tex:335-343`) and `cor:ab`
("All bicycle geodesics are normal", `main.tex:763-768`) of Gil Bor, Connor Jackman, and Serge
Tabachnikov, *"Bicycling geodesics are Kirchhoff rods"* (`arXiv:2208.11242`,
`DOI: 10.1088/1361-6544/acd613`).
-/

namespace Papers.arxiv_2208_11242

open MeasureTheory Set Filter
open scoped ContDiff Manifold RealInnerProductSpace Topology

public section

private lemma variational_normal_orth {n d : ℕ} {a b c : ℝ} (hab : a < b) (hc_pos : 0 < c)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hx : ContDiffOn ℝ 2 x (Icc a b))
    (hv : ContDiffOn ℝ 2 (fun t ↦ (v t : BikeSpace n)) (Icc a b))
    (hb : IsBicyclePathOn x v (Icc a b))
    (hspd : ∀ t ∈ Icc a b, ‖derivWithin x (Icc a b) t‖ = c)
    (hcrit : IsCriticalBicyclePathOn x v a b)
    (bK : OrthonormalBasis (Fin d) ℝ (ℝ ∙ (v b : BikeSpace n))ᗮ)
    (ηvec : Fin d → ℝ → BikeSpace n)
    (hηvec : ∀ i, ContDiffOn ℝ 2 (ηvec i) (Icc a b) ∧ ηvec i a = 0 ∧ ηvec i b = 0)
    (hηvec_hit : ∀ i, shiftFwdSol (linFwdOp (extIcc hab.le (derivWithin x (Icc a b)))
      (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) a
      (fun t ↦ extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t -
        ⟪extIcc hab.le (derivWithin (ηvec i) (Icc a b)) t,
          extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t⟫ •
        extIcc hab.le (fun u ↦ (v u : BikeSpace n)) t) b = (bK i : BikeSpace n))
    (η₀ : ℝ → BikeSpace n) (hη₀ : ContDiffOn ℝ 2 η₀ (Icc a b)) (hη₀a : η₀ a = 0) (hη₀b : η₀ b = 0) :
    let r_b : BikeSpace n := ∑ i : Fin d,
      (∫ t in a..b, ⟪c⁻¹ • derivWithin x (Icc a b) t, derivWithin (ηvec i) (Icc a b) t⟫) •
        (bK i : BikeSpace n)
    let r₀ := shiftAdjSol (linAdjOp (extIcc hab.le (derivWithin x (Icc a b)))
      (extIcc hab.le (fun u ↦ (v u : BikeSpace n)))) b r_b
    ∫ t in a..b, ⟪c⁻¹ • derivWithin x (Icc a b) t - r₀ t, derivWithin η₀ (Icc a b) t⟫ = 0 := by
  classical
  intro r_b r₀
  let hu := uniqueDiffOn_Icc hab
  let x'Ext := extIcc hab.le (derivWithin x (Icc a b))
  let vExt := extIcc hab.le (fun u ↦ (v u : BikeSpace n))
  have hx'c : Continuous x'Ext :=
    continuous_extIcc hab.le (hx.continuousOn_derivWithin hu (by simp))
  have hvc : Continuous vExt := continuous_extIcc hab.le hv.continuousOn
  have hMadj := continuous_linAdjOp hx'c hvc
  have hr_b_orth : ⟪r_b, (v b : BikeSpace n)⟫ = 0 := by
    simp only [r_b, sum_inner, real_inner_smul_left]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bK i).2, mul_zero]
  have hr₀_der : ∀ t : ℝ, HasDerivAt r₀ (linAdjOp x'Ext vExt t (r₀ t)) t :=
    hasDerivAt_shiftAdjSol hMadj b r_b
  have hr₀_c1 : ContDiffOn ℝ 1 r₀ (Icc a b) := (contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hr₀_der t).differentiableAt,
      (hMadj.clm_apply (continuous_iff_continuousAt.2 fun t ↦
        (hr₀_der t).continuousAt)).congr fun t ↦ (hr₀_der t).deriv.symm⟩).contDiffOn
  have hr₀_v : ∀ t ∈ Icc a b, ⟪r₀ t, (v t : BikeSpace n)⟫ = 0 :=
    shiftAdjSol_inner_eq_zero hab hb hr_b_orth
  let projV : (ℝ → BikeSpace n) → ℝ → BikeSpace n := fun g t ↦ g t - ⟪g t, vExt t⟫ • vExt t
  let wη : (ℝ → BikeSpace n) → ℝ → BikeSpace n :=
    fun η ↦ shiftFwdSol (linFwdOp x'Ext vExt) a (projV (extIcc hab.le (derivWithin η (Icc a b))))
  obtain ⟨δ, hδ, α, V, hX_c2, hV_c2, h0, hb_var, hend, hα0, hα_c1, hα_der⟩ :=
    bikeODE_ift_variation hab hx hv hb bK η₀ hη₀ hη₀a hη₀b ηvec hηvec hηvec_hit
  let X : ℝ → ℝ → BikeSpace n := fun ε t ↦ x t + ε • η₀ t + ∑ i, α ε i • ηvec i t
  have hcrit' := hcrit
  rw [isCriticalBicyclePathOn_def] at hcrit'
  have hcrit0 := hcrit' δ hδ X V hX_c2 hV_c2 h0 hb_var hend
  let U_fun : ℝ → ℝ → BikeSpace n := fun ε t ↦
    derivWithin x (Icc a b) t + ε • derivWithin η₀ (Icc a b) t +
      ∑ i, α ε i • derivWithin (ηvec i) (Icc a b) t
  have hx_d1 : ContDiffOn ℝ 1 (derivWithin x (Icc a b)) (Icc a b) := hx.derivWithin hu le_rfl
  have hη₀_d1 : ContDiffOn ℝ 1 (derivWithin η₀ (Icc a b)) (Icc a b) := hη₀.derivWithin hu le_rfl
  have hηi_d1 : ∀ i : Fin d, ContDiffOn ℝ 1 (derivWithin (ηvec i) (Icc a b)) (Icc a b) :=
    fun i ↦ (hηvec i).1.derivWithin hu le_rfl
  have hU_c1 : ContDiffOn ℝ 1 (Function.uncurry U_fun) (Ioo (-δ) δ ×ˢ Icc a b) :=
    ((hx_d1.comp contDiffOn_snd Set.mapsTo_snd_prod).add
      (contDiffOn_fst.smul (hη₀_d1.comp contDiffOn_snd Set.mapsTo_snd_prod))).add
      (ContDiffOn.sum fun i _ ↦
        (((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).contDiff.comp_contDiffOn
          (hα_c1.comp contDiffOn_fst Set.mapsTo_fst_prod)).smul
          ((hηi_d1 i).comp contDiffOn_snd Set.mapsTo_snd_prod)))
  have hU0 : ∀ t ∈ Icc a b, U_fun 0 t = derivWithin x (Icc a b) t := fun t _ ↦ by
    simp [U_fun, hα0]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hη₀.continuousOn_derivWithin hu (by simp))
  have hMi_ex : ∀ i : Fin d, ∃ Mᵢ : ℝ, ∀ t ∈ Icc a b,
      ‖derivWithin (ηvec i) (Icc a b) t‖ ≤ Mᵢ := fun i ↦
    isCompact_Icc.exists_bound_of_continuousOn ((hηvec i).1.continuousOn_derivWithin hu (by simp))
  choose Mᵢ hMᵢ using hMi_ex
  let M_tot : ℝ := max M₀ 0 + ∑ i, max (Mᵢ i) 0 + 1
  have hM_pos : 0 < M_tot := by positivity
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hα_cont0 : ContinuousAt α 0 :=
    hα_c1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0_mem)
  have h_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ Ioo (-δ) δ ∧ |ε| < c / (2 * M_tot) ∧
      ‖α ε‖ < c / (2 * M_tot) := by
    refine Filter.Eventually.and (isOpen_Ioo.mem_nhds h0_mem) ?_
    refine ((continuousAt_id.norm.eventually (IsOpen.mem_nhds isOpen_Iio ?_))).and ?_
    · simpa [Real.norm_eq_abs] using div_pos hc_pos (mul_pos two_pos hM_pos)
    · refine (hα_cont0.norm.eventually (IsOpen.mem_nhds isOpen_Iio ?_))
      simpa [hα0] using div_pos hc_pos (mul_pos two_pos hM_pos)
  obtain ⟨δ', hδ', hball'⟩ := Metric.mem_nhds_iff.mp h_ev
  have hIoo' : ∀ ε ∈ Ioo (-δ') δ', ε ∈ Metric.ball (0 : ℝ) δ' := fun ε hε ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]; exact hε
  have hU_ne : ∀ p ∈ Ioo (-δ') δ' ×ˢ Icc a b, U_fun p.1 p.2 ≠ 0 := by
    rintro ⟨ε, t⟩ ⟨hε, ht⟩
    have hbε := hball' (hIoo' ε hε)
    have hdiff : ‖U_fun ε t - derivWithin x (Icc a b) t‖ < c / 2 := by
      have h1 : U_fun ε t - derivWithin x (Icc a b) t =
          ε • derivWithin η₀ (Icc a b) t + ∑ i, α ε i • derivWithin (ηvec i) (Icc a b) t := by
        simp only [U_fun]; abel
      rw [h1]
      have hle1 : ‖ε • derivWithin η₀ (Icc a b) t‖ ≤ (c / (2 * M_tot)) * max M₀ 0 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hbε.2.1.le ((hM₀ t ht).trans (le_max_left _ _))
          (norm_nonneg _) (div_pos hc_pos (mul_pos two_pos hM_pos)).le
      have hle2 : ‖∑ i, α ε i • derivWithin (ηvec i) (Icc a b) t‖ ≤
          ∑ i, (c / (2 * M_tot)) * max (Mᵢ i) 0 := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have hαi : |α ε i| ≤ ‖α ε‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (α ε) i
        exact mul_le_mul (hαi.trans hbε.2.2.le) ((hMᵢ i t ht).trans (le_max_left _ _))
          (norm_nonneg _) (div_pos hc_pos (mul_pos two_pos hM_pos)).le
      have hsum_le : (c / (2 * M_tot)) * max M₀ 0 + ∑ i, (c / (2 * M_tot)) * max (Mᵢ i) 0 <
          c / 2 := by
        rw [← Finset.mul_sum, ← mul_add]
        have hlt : (max M₀ 0 + ∑ i, max (Mᵢ i) 0) / M_tot < 1 := by
          rw [div_lt_one hM_pos]; linarith
        calc (c / (2 * M_tot)) * (max M₀ 0 + ∑ i, max (Mᵢ i) 0)
            = (c / 2) * ((max M₀ 0 + ∑ i, max (Mᵢ i) 0) / M_tot) := by field_simp
          _ < (c / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hc_pos)
          _ = c / 2 := mul_one _
      exact ((norm_add_le _ _).trans (add_le_add hle1 hle2)).trans_lt hsum_le
    intro h0'; rw [h0', zero_sub, norm_neg, hspd t ht] at hdiff; linarith
  have h_sub : Ioo (-δ') δ' ⊆ Ioo (-δ) δ := fun ε hε ↦ (hball' (hIoo' ε hε)).1
  have hF_cd : ContDiffOn ℝ 1 (Function.uncurry fun ε t ↦ ‖U_fun ε t‖)
      (Ioo (-δ') δ' ×ˢ Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab.le]
    exact (hU_c1.mono (Set.prod_mono_left h_sub)).norm ℝ hU_ne
  have h0_mem' : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨neg_lt_zero.mpr hδ', hδ'⟩
  have hInt_fderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (isOpen_Ioo.mem_nhds h0_mem') hF_cd
  let α' : Fin d → ℝ := fun i ↦ -⟪(bK i : BikeSpace n), wη η₀ b⟫
  let U'₀ : ℝ → BikeSpace n := fun t ↦
    derivWithin η₀ (Icc a b) t + ∑ i, α' i • derivWithin (ηvec i) (Icc a b) t
  let g_d : ℝ → ℝ := fun t ↦ ⟪c⁻¹ • derivWithin x (Icc a b) t, U'₀ t⟫
  have hNorm_der : ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ ‖U_fun ε t‖) (g_d t) 0 := by
    intro t ht
    have hU_der : HasDerivAt (fun ε ↦ U_fun ε t) (U'₀ t) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (derivWithin x (Icc a b) t)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const (derivWithin η₀ (Icc a b) t))
      have h2 : HasDerivAt (fun ε ↦ ∑ i, α ε i • derivWithin (ηvec i) (Icc a b) t)
          (∑ i, α' i • derivWithin (ηvec i) (Icc a b) t) 0 :=
        HasDerivAt.fun_sum fun i _ ↦ (hα_der i).smul_const _
      exact (h1.add h2).congr_deriv (by simp [U'₀])
    have hsq_pos : ‖U_fun 0 t‖ ^ 2 ≠ 0 := by
      rw [hU0 t ht, hspd t ht]; exact pow_ne_zero 2 hc_pos.ne'
    have hsqrt := (hU_der.norm_sq).sqrt hsq_pos
    refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦
      (Real.sqrt_sq (norm_nonneg (U_fun ε t))).symm)).congr_deriv ?_
    rw [hU0 t ht, Real.sqrt_sq (by rw [hspd t ht]; exact hc_pos.le), hspd t ht]
    dsimp only [g_d]
    rw [real_inner_smul_left]
    field_simp [hc_pos.ne']
  have hg_d_cont : ContinuousOn g_d (Icc a b) := by
    have hx' := hx.continuousOn_derivWithin hu (by simp)
    have hη₀' := hη₀.continuousOn_derivWithin hu (by simp)
    have hU'₀_c : ContinuousOn U'₀ (Icc a b) := hη₀'.add (continuousOn_sum fun i _ ↦
      ((hηvec i).1.continuousOn_derivWithin hu (by simp)).const_smul (α' i))
    exact (hx'.const_smul c⁻¹).inner hU'₀_c
  have hfderiv_eq : ∀ t ∈ Icc a b, fderiv ℝ (fun ε ↦ ‖U_fun ε t‖) 0 =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (g_d t) := fun t ht ↦ by
    rw [(hNorm_der t ht).hasFDerivAt.fderiv]; rfl
  have hfderiv_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun ε ↦ ‖U_fun ε t‖) 0)
      volume a b := by
    refine (ContinuousOn.congr (f := fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g_d t))
      ?_ fun t ht ↦ hfderiv_eq t ht).intervalIntegrable_of_Icc hab.le
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hg_d_cont
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hfderiv_int
  have hInt_deriv : HasDerivAt (fun ε ↦ ∫ t in a..b, ‖U_fun ε t‖) (∫ t in a..b, g_d t) 0 := by
    refine hInt_fderiv.hasDerivAt.congr_deriv ?_
    change ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
      (∫ t in a..b, fderiv ℝ (fun ε ↦ ‖U_fun ε t‖) 0) = _
    rw [← hcomm]
    exact intervalIntegral.integral_congr (by
      rw [Set.uIcc_of_le hab.le]
      intro t ht; simp [hfderiv_eq t ht])
  have hlen_eq : ∀ ε ∈ Ioo (-δ') δ', frontLength (X ε) a b = ∫ t in a..b, ‖U_fun ε t‖ := by
    intro ε hε
    rw [frontLength_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hne_a : ∀ᵐ t ∂volume, t ≠ a := ae_iff.mpr (by simp)
    have hne_b : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
    filter_upwards [hne_a, hne_b] with t hta htb ht_ioc
    rw [Set.uIoc_of_le hab.le] at ht_ioc
    have ht_oo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht_ioc.1.le hta.symm, lt_of_le_of_ne ht_ioc.2 htb⟩
    have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht_oo
    have hXε : ContDiffOn ℝ 1 (X ε) (Icc a b) :=
      ((hX_c2.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun s hs ↦ ⟨h_sub hε, hs⟩)
    have hd_at : HasDerivAt (X ε) (derivWithin (X ε) (Icc a b) t) t :=
      (hXε.differentiableOn one_ne_zero t ht_cc).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds ht_oo.1 ht_oo.2)
    have hd_val : derivWithin (X ε) (Icc a b) t = U_fun ε t :=
      (((hx.differentiableOn (by simp) t ht_cc).hasDerivWithinAt.add
        ((hη₀.differentiableOn (by simp) t ht_cc).hasDerivWithinAt.const_smul ε)).add
        (HasDerivWithinAt.fun_sum fun i _ ↦
          ((hηvec i).1.differentiableOn (by simp) t ht_cc).hasDerivWithinAt.const_smul
            (α ε i))).derivWithin (hu t ht_cc)
    rw [hd_at.deriv, hd_val]
  have h_int_zero : ∫ t in a..b, g_d t = 0 :=
    (hInt_deriv.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem') hlen_eq)).unique hcrit0
  have hx'_cont : ContinuousOn (fun t ↦ c⁻¹ • derivWithin x (Icc a b) t) (Icc a b) :=
    (hx.continuousOn_derivWithin hu (by simp)).const_smul c⁻¹
  have hη₀'_cont : ContinuousOn (derivWithin η₀ (Icc a b)) (Icc a b) :=
    hη₀.continuousOn_derivWithin hu (by simp)
  have hηi'_cont : ∀ i : Fin d, ContinuousOn (derivWithin (ηvec i) (Icc a b)) (Icc a b) :=
    fun i ↦ (hηvec i).1.continuousOn_derivWithin hu (by simp)
  have h_g_eq : EqOn g_d (fun t ↦ ⟪c⁻¹ • derivWithin x (Icc a b) t, derivWithin η₀ (Icc a b) t⟫ +
      ∑ i, α' i * ⟪c⁻¹ • derivWithin x (Icc a b) t, derivWithin (ηvec i) (Icc a b) t⟫)
      (Icc a b) := fun t _ ↦ by
    simp only [g_d, U'₀, inner_add_right, inner_sum, real_inner_smul_right]
  have h_sum_int : ∫ t in a..b, ∑ i : Fin d,
      α' i * ⟪c⁻¹ • derivWithin x (Icc a b) t, derivWithin (ηvec i) (Icc a b) t⟫ =
      ∑ i : Fin d, α' i *
        ∫ t in a..b, ⟪c⁻¹ • derivWithin x (Icc a b) t, derivWithin (ηvec i) (Icc a b) t⟫ := by
    rw [intervalIntegral_sum Finset.univ fun i _ ↦
      ((hx'_cont.inner (hηi'_cont i)).const_mul (α' i)).intervalIntegrable_of_Icc hab.le]
    exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
  have h_rb_eq : ∑ i : Fin d, α' i *
      ∫ t in a..b, ⟪c⁻¹ • derivWithin x (Icc a b) t, derivWithin (ηvec i) (Icc a b) t⟫ =
      -⟪r_b, wη η₀ b⟫ := by
    simp only [α', r_b, sum_inner, real_inner_smul_left, neg_mul, Finset.sum_neg_distrib]
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  have h_dual : ⟪r_b, wη η₀ b⟫ = ∫ t in a..b, ⟪r₀ t, derivWithin η₀ (Icc a b) t⟫ := by
    have hη_cont : Continuous (projV (extIcc hab.le (derivWithin η₀ (Icc a b)))) := by
      have h := continuous_extIcc hab.le hη₀'_cont
      exact h.sub ((h.inner (𝕜 := ℝ) hvc).smul hvc)
    have hdu := shiftAdjSol_duality hab hb hr_b_orth hη_cont fun t ht ↦ by
      have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
      simp only [projV, hvt, extIcc_of_mem hab.le ht _, inner_sub_left, real_inner_smul_left,
        inner_bikeSphere_self, mul_one, sub_self]
    refine hdu.trans (intervalIntegral.integral_congr (by
      rw [Set.uIcc_of_le hab.le]; intro t ht
      have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
      have hηt : extIcc hab.le (derivWithin η₀ (Icc a b)) t = derivWithin η₀ (Icc a b) t :=
        extIcc_of_mem hab.le ht _
      simp only [r₀, projV, hvt, hηt, inner_sub_right, real_inner_smul_right, hr₀_v t ht,
        mul_zero, sub_zero]))
  rw [intervalIntegral.integral_congr (by rw [Set.uIcc_of_le hab.le]; exact h_g_eq),
    intervalIntegral.integral_add
      ((hx'_cont.inner hη₀'_cont).intervalIntegrable_of_Icc hab.le)
      ((continuousOn_sum fun i _ ↦
        (hx'_cont.inner (hηi'_cont i)).const_mul (α' i)).intervalIntegrable_of_Icc hab.le),
    h_sum_int, h_rb_eq, h_dual, ← sub_eq_add_neg, ← intervalIntegral.integral_sub
      ((hx'_cont.inner hη₀'_cont).intervalIntegrable_of_Icc hab.le)
      ((hr₀_c1.continuousOn.inner hη₀'_cont).intervalIntegrable_of_Icc hab.le)] at h_int_zero
  simp_rw [← inner_sub_left] at h_int_zero; exact h_int_zero

/-- **Variational Normal/Singular Dichotomy (`main.tex:342, 685`)**: every constant-speed (`c > 0`)
`C²` bicycle path `(x, v)` critical for `frontLength` on `[a, b]` (`a < b`) either admits a
normal Hamiltonian lift `IsNormalBikeHamOn x v p r (Icc a b)` or is singular on `Icc a b`
(`backCurve x v` constant and `∃ p₀ ≠ 0, ∀ t ∈ Icc a b, ⟪p₀, v t⟫ = 0`). -/
theorem variational_dichotomy_on {n : ℕ} {a b c : ℝ} (hab : a < b) (hc_pos : 0 < c)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hx : ContDiffOn ℝ 2 x (Icc a b))
    (hv : ContDiffOn ℝ 2 (fun t ↦ (v t : BikeSpace n)) (Icc a b))
    (hb : IsBicyclePathOn x v (Icc a b))
    (hspd : ∀ t ∈ Icc a b, ‖derivWithin x (Icc a b) t‖ = c)
    (hcrit : IsCriticalBicyclePathOn x v a b) :
    (∃ p r : ℝ → BikeSpace n, IsNormalBikeHamOn x (fun t ↦ (v t : BikeSpace n)) p r (Icc a b)) ∨
      ((∃ y₀ : BikeSpace n, ∀ t ∈ Icc a b, backCurve x v t = y₀) ∧
        ∃ p₀ : BikeSpace n, p₀ ≠ 0 ∧ ∀ t ∈ Icc a b, ⟪p₀, (v t : BikeSpace n)⟫ = 0) := by
  classical
  let K := (ℝ ∙ (v b : BikeSpace n))ᗮ
  let hu := uniqueDiffOn_Icc hab
  let x'Ext := extIcc hab.le (derivWithin x (Icc a b))
  let vExt := extIcc hab.le (fun u ↦ (v u : BikeSpace n))
  have hx'c : Continuous x'Ext :=
    continuous_extIcc hab.le (hx.continuousOn_derivWithin hu (by simp))
  have hvc : Continuous vExt := continuous_extIcc hab.le hv.continuousOn
  let M := linFwdOp x'Ext vExt
  let Madj := linAdjOp x'Ext vExt
  let projV : (ℝ → BikeSpace n) → ℝ → BikeSpace n := fun g t ↦ g t - ⟪g t, vExt t⟫ • vExt t
  let wη : (ℝ → BikeSpace n) → ℝ → BikeSpace n :=
    fun η ↦ shiftFwdSol M a (projV (extIcc hab.le (derivWithin η (Icc a b))))
  have hproj_cont : ∀ {η : ℝ → BikeSpace n}, ContDiffOn ℝ 2 η (Icc a b) →
      Continuous (projV (extIcc hab.le (derivWithin η (Icc a b)))) := fun {η} hη ↦ by
    have h := continuous_extIcc hab.le (hη.continuousOn_derivWithin hu (by simp))
    exact h.sub ((h.inner (𝕜 := ℝ) hvc).smul hvc)
  have hwη_mem : ∀ η : ℝ → BikeSpace n, ContDiffOn ℝ 2 η (Icc a b) → wη η b ∈ K := by
    intro η hη
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    refine shiftFwdSol_inner_eq_zero hab hb (hproj_cont hη) (fun t ht ↦ ?_) b
      (right_mem_Icc.2 hab.le)
    have hvt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
    simp [projV, hvt, inner_sub_left, real_inner_smul_left]
  let W_reach : Submodule ℝ K :=
    { carrier := { u : K | ∃ η : ℝ → BikeSpace n, ContDiffOn ℝ 2 η (Icc a b) ∧
        η a = 0 ∧ η b = 0 ∧ (u : BikeSpace n) = wη η b }
      zero_mem' := ⟨0, contDiffOn_const, rfl, rfl, by
        have h0 : projV (extIcc hab.le (derivWithin (0 : ℝ → BikeSpace n) (Icc a b))) =
            fun _ ↦ 0 := by ext t; simp [projV, extIcc_apply]
        change (0 : BikeSpace n) = wη 0 b
        dsimp only [wη]
        rw [h0]
        exact shiftFwdSol_eq_of_hasDerivWithinAt hab (continuous_linFwdOp hx'c hvc) continuous_const
          (w := fun _ ↦ (0 : BikeSpace n)) rfl
          (fun t _ ↦ (hasDerivWithinAt_const t (Icc a b) (0 : BikeSpace n)).congr_deriv
            (by simp)) b (right_mem_Icc.2 hab.le)⟩
      add_mem' := by
        rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ⟨η₁, h1, h1a, h1b, hu1⟩ ⟨η₂, h2, h2a, h2b, hu2⟩
        refine ⟨η₁ + η₂, h1.add h2, by simp [h1a, h2a], by simp [h1b, h2b], ?_⟩
        have hM := continuous_linFwdOp hx'c hvc
        have hsum : projV (extIcc hab.le (derivWithin (η₁ + η₂) (Icc a b))) =
            fun s ↦ projV (extIcc hab.le (derivWithin η₁ (Icc a b))) s +
              projV (extIcc hab.le (derivWithin η₂ (Icc a b))) s := by
          funext s
          have hs := (Set.projIcc a b hab.le s).2
          have hd := derivWithin_add (h1.differentiableOn (by simp) _ hs)
            (h2.differentiableOn (by simp) _ hs)
          simp only [projV, extIcc_apply, hd, inner_add_left, add_smul]
          abel
        change u₁ + u₂ = wη (η₁ + η₂) b
        dsimp only [wη] at hu1 hu2 ⊢
        rw [hsum, shiftFwdSol_add hab hM (hproj_cont h1) (hproj_cont h2) b (right_mem_Icc.2 hab.le),
          ← hu1, ← hu2]
      smul_mem' := by
        rintro k ⟨u, hu_m⟩ ⟨η, h1, ha, hb0, hu_eq⟩
        refine ⟨k • η, h1.const_smul k, by simp [ha], by simp [hb0], ?_⟩
        have hM := continuous_linFwdOp hx'c hvc
        have hsm : projV (extIcc hab.le (derivWithin (k • η) (Icc a b))) =
            fun s ↦ k • projV (extIcc hab.le (derivWithin η (Icc a b))) s := by
          funext s
          have hs := (Set.projIcc a b hab.le s).2
          have hd := derivWithin_const_smul k (h1.differentiableOn (by simp) _ hs)
          simp only [projV, extIcc_apply, hd, real_inner_smul_left, smul_sub, smul_smul]
        change k • u = wη (k • η) b
        dsimp only [wη] at hu_eq ⊢
        rw [hsm, shiftFwdSol_smul hab hM k (hproj_cont h1) b (right_mem_Icc.2 hab.le), ← hu_eq] }
  by_cases hW : W_reach = ⊤
  · left
    let d := Module.finrank ℝ K
    let bK := stdOrthonormalBasis ℝ K
    have hη_ex : ∀ i : Fin d, ∃ η : ℝ → BikeSpace n,
        ContDiffOn ℝ 2 η (Icc a b) ∧ η a = 0 ∧ η b = 0 ∧ (bK i : BikeSpace n) = wη η b :=
      fun i ↦ by
        have hm : bK i ∈ W_reach := hW ▸ Submodule.mem_top
        exact hm
    choose ηvec hηvec_p using hη_ex
    let r_b : BikeSpace n := ∑ i : Fin d,
      (∫ t in a..b, ⟪c⁻¹ • derivWithin x (Icc a b) t, derivWithin (ηvec i) (Icc a b) t⟫) •
        (bK i : BikeSpace n)
    have hr_b_orth : ⟪r_b, (v b : BikeSpace n)⟫ = 0 := by
      simp only [r_b, sum_inner, real_inner_smul_left]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bK i).2, mul_zero]
    have hMadj := continuous_linAdjOp hx'c hvc
    let r₀ := shiftAdjSol Madj b r_b
    have hr₀_der : ∀ t : ℝ, HasDerivAt r₀ (Madj t (r₀ t)) t := hasDerivAt_shiftAdjSol hMadj b r_b
    have hr₀_c1 : ContDiffOn ℝ 1 r₀ (Icc a b) := (contDiff_one_iff_deriv.mpr
      ⟨fun t ↦ (hr₀_der t).differentiableAt,
        (hMadj.clm_apply (continuous_iff_continuousAt.2 fun t ↦
          (hr₀_der t).continuousAt)).congr fun t ↦ (hr₀_der t).deriv.symm⟩).contDiffOn
    have hr₀_v : ∀ t ∈ Icc a b, ⟪r₀ t, (v t : BikeSpace n)⟫ = 0 :=
      shiftAdjSol_inner_eq_zero hab hb hr_b_orth
    have horth : ∀ η₀ : ℝ → BikeSpace n, ContDiffOn ℝ 2 η₀ (Icc a b) → η₀ a = 0 → η₀ b = 0 →
        ∫ t in a..b, ⟪c⁻¹ • derivWithin x (Icc a b) t - r₀ t, derivWithin η₀ (Icc a b) t⟫ = 0 :=
      fun η₀ hη₀ hη₀a hη₀b ↦ variational_normal_orth hab hc_pos hx hv hb hspd hcrit bK ηvec
        (fun i ↦ ⟨(hηvec_p i).1, (hηvec_p i).2.1, (hηvec_p i).2.2.1⟩)
        (fun i ↦ (hηvec_p i).2.2.2.symm) η₀ hη₀ hη₀a hη₀b
    let f₀ : ℝ → BikeSpace n := fun t ↦ c⁻¹ • derivWithin x (Icc a b) t - r₀ t
    have hx_d1 : ContDiffOn ℝ 1 (derivWithin x (Icc a b)) (Icc a b) :=
      hx.derivWithin hu le_rfl
    have hf₀_c1 : ContDiffOn ℝ 1 f₀ (Icc a b) :=
      (contDiffOn_const (c := c⁻¹).smul hx_d1).sub hr₀_c1
    have hf₀_const := du_bois_reymond_of_contDiff_two hab hf₀_c1 horth
    let p₀ : BikeSpace n := (b - a)⁻¹ • ∫ s in a..b, f₀ s
    let p : ℝ → BikeSpace n := fun _ ↦ c • p₀
    let r : ℝ → BikeSpace n := fun t ↦ c • r₀ t
    have hhb := hb; rw [isBicyclePathOn_iff] at hhb
    refine ⟨p, r, ?_⟩
    rw [isNormalBikeHamOn_iff]
    refine ⟨hhb.1, hhb.2.1, contDiffOn_const, (contDiffOn_const (c := c)).smul hr₀_c1,
      fun t ht ↦ ?_⟩
    have hx't : derivWithin x (Icc a b) t = p t + r t := by
      have h1 := hf₀_const t ht
      change c⁻¹ • derivWithin x (Icc a b) t - r₀ t = p₀ at h1
      have h2 := congrArg (fun u ↦ c • u) (eq_add_of_sub_eq h1)
      simpa [p, r, smul_add, smul_smul, mul_inv_cancel₀ hc_pos.ne'] using h2
    have hrv : ⟪r t, (v t : BikeSpace n)⟫ = 0 := by
      simp only [r, real_inner_smul_left, hr₀_v t ht, mul_zero]
    have hxd : HasDerivWithinAt x (p t + r t) (Icc a b) t := by
      rw [← hx't]; exact (hhb.1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hvd : HasDerivWithinAt (fun u ↦ (v u : BikeSpace n))
        (p t + r t - ⟪(v t : BikeSpace n), p t⟫ • (v t : BikeSpace n)) (Icc a b) t := by
      have hv1 := (hhb.2.1.differentiableOn one_ne_zero t ht).hasDerivWithinAt
      rw [hhb.2.2 t ht, hx't, inner_add_left, hrv, add_zero,
        real_inner_comm (v t : BikeSpace n) (p t)] at hv1
      exact hv1
    have hrd : HasDerivWithinAt r
        (⟪(v t : BikeSpace n), p t⟫ • r t - ⟪r t, r t + p t⟫ • (v t : BikeSpace n))
        (Icc a b) t := by
      have hr1 := ((hr₀_der t).hasDerivWithinAt (s := Icc a b)).const_smul c
      refine hr1.congr_deriv ?_
      have hx'Ext : x'Ext t = p t + r t := (extIcc_of_mem hab.le ht _).trans hx't
      have hvExt : vExt t = (v t : BikeSpace n) := extIcc_of_mem hab.le ht _
      rw [linAdjOp_apply, hx'Ext, hvExt, smul_sub, smul_smul, smul_smul, mul_comm c _,
        ← smul_assoc, smul_eq_mul, ← real_inner_smul_left, show c • r₀ t = r t from rfl,
        inner_add_left, real_inner_comm (p t) (v t : BikeSpace n), hrv, add_zero, add_comm (p t)]
    exact ⟨norm_bikeSphere_coe (v t), hrv, hxd, hvd, hasDerivWithinAt_const t (Icc a b) (c • p₀),
      hrd⟩
  · right
    have hbot : W_reachᗮ ≠ ⊥ := fun h0 ↦
      hW <| by rw [← Submodule.orthogonal_orthogonal W_reach, h0]; simp
    obtain ⟨r_b, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact variational_singular_of_ne_top hab hb (Subtype.coe_ne_coe.mpr hr_ne)
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp r_b.2)
      fun η hη hηa hηb ↦ by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal _ _).mp hr_mem
          ⟨wη η b, hwη_mem η hη⟩ ⟨η, hη, hηa, hηb, rfl⟩

/-! ### 4. All Bicycle Geodesics Are Normal (`cor:ab`, `main.tex:763-768`) -/

/-- Any constant-speed (`c > 0`) `C²` bicycle path `(x, v)` with constant back wheel on
`[a, b]` (`a < b`) that is critical for `frontLength` satisfies the spherical geodesic
acceleration equation `v'' = -c² v` on `[a, b]`. -/
theorem singular_geodesic_sphere_accel {n : ℕ} {a b c : ℝ} (hab : a < b) (hc_pos : 0 < c)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hv : ContDiffOn ℝ 2 (fun t ↦ (v t : BikeSpace n)) (Icc a b))
    {y₀ : BikeSpace n} (hy : ∀ t ∈ Icc a b, backCurve x v t = y₀)
    (hspd : ∀ t ∈ Icc a b, ‖derivWithin x (Icc a b) t‖ = c)
    (hcrit : IsCriticalBicyclePathOn x v a b) :
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (derivWithin (fun u ↦ (v u : BikeSpace n)) (Icc a b))
        (-(c ^ 2) • (v t : BikeSpace n)) (Icc a b) t := by
  let hu := uniqueDiffOn_Icc hab
  let v₁ : ℝ → BikeSpace n := fun t ↦ (v t : BikeSpace n)
  let v' : ℝ → BikeSpace n := derivWithin v₁ (Icc a b)
  have hx_eq : EqOn x (fun t ↦ y₀ + v₁ t) (Icc a b) := fun t ht ↦ by
    have h := hy t ht; rw [backCurve_apply, sub_eq_iff_eq_add] at h; exact h
  have hdx_eq : ∀ t ∈ Icc a b, derivWithin x (Icc a b) t = v' t := fun t ht ↦
    (((hasDerivWithinAt_const t (Icc a b) y₀).add
      (hv.differentiableOn (by simp) t ht).hasDerivWithinAt).congr_deriv
      (zero_add _)).congr hx_eq (hx_eq ht) |>.derivWithin (hu t ht)
  have hv'_norm : ∀ t ∈ Icc a b, ‖v' t‖ = c := fun t ht ↦ by
    rw [← hdx_eq t ht, hspd t ht]
  have hv'_orth : ∀ t ∈ Icc a b, ⟪v' t, v₁ t⟫ = 0 := fun t ht ↦
    inner_derivWithin_bikeSphere_eq_zero hab (hv.of_le (by simp)) ht
  have hv'_c1 : ContDiffOn ℝ 1 v' (Icc a b) := hv.derivWithin hu le_rfl
  let F : ℝ → BikeSpace n := fun t ↦ ∫ s in a..t, c • extIcc hab.le v₁ s
  have hvc_ext : Continuous (fun s ↦ c • extIcc hab.le v₁ s) :=
    (continuous_extIcc hab.le hv.continuousOn).const_smul c
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (c • extIcc hab.le v₁ t) t := fun t ↦
    (hvc_ext.integral_hasStrictDerivAt a t).hasDerivAt
  have hF_c1 : ContDiffOn ℝ 1 F (Icc a b) := (contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hF_deriv t).differentiableAt,
      hvc_ext.congr fun t ↦ (hF_deriv t).deriv.symm⟩).contDiffOn
  have horth : ∀ η : ℝ → BikeSpace n, ContDiffOn ℝ 2 η (Icc a b) → η a = 0 → η b = 0 →
      ∫ t in a..b, ⟪c⁻¹ • v' t + F t, derivWithin η (Icc a b) t⟫ = 0 := by
    intro η hη hηa hηb
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuousOn
    let δ : ℝ := (2 * (max M 0 + 1))⁻¹
    have hδ : 0 < δ := by positivity
    let W : ℝ → ℝ → BikeSpace n := fun ε t ↦ v₁ t + ε • η t
    have hW_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ W p.1 p.2) (Ioo (-δ) δ ×ˢ Icc a b) :=
      (hv.comp contDiffOn_snd Set.mapsTo_snd_prod).add
        (contDiffOn_fst.smul (hη.comp contDiffOn_snd Set.mapsTo_snd_prod))
    have hW_bd : ∀ p ∈ Ioo (-δ) δ ×ˢ Icc a b, (1 / 2 : ℝ) < ‖W p.1 p.2‖ := by
      rintro ⟨ε, t⟩ ⟨hε, ht⟩
      have hε_lt : |ε| < δ := abs_lt.mpr hε
      have hsm : ‖ε • η t‖ < 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        have hle : |ε| * ‖η t‖ ≤ |ε| * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left _ _)) (abs_nonneg _)
        have hlt : |ε| * max M 0 < δ * (max M 0 + 1) := by
          have h1 : |ε| * max M 0 ≤ |ε| * (max M 0 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [le_max_right M 0]) (abs_nonneg _)
          exact h1.trans_lt (mul_lt_mul_of_pos_right hε_lt (by positivity))
        have hd : δ * (max M 0 + 1) = 1 / 2 := by
          dsimp only [δ]; field_simp
        linarith
      have htri : ‖v₁ t‖ ≤ ‖W ε t‖ + ‖ε • η t‖ := by
        have h := norm_sub_le (W ε t) (ε • η t)
        simpa [W] using h
      rw [norm_bikeSphere_coe (v t)] at htri
      linarith
    have hW_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Icc a b, W p.1 p.2 ≠ 0 := fun p hp h0 ↦ by
      have h := hW_bd p hp; rw [h0, norm_zero] at h; linarith
    let V : ℝ → ℝ → BikeSphere n := fun ε t ↦
      if h : W ε t ≠ 0 then
        ⟨‖W ε t‖⁻¹ • W ε t, Metric.mem_sphere.mpr (by
          rw [dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩
      else v t
    let X : ℝ → ℝ → BikeSpace n := fun ε t ↦ y₀ + (V ε t : BikeSpace n)
    have hV_eq : EqOn (fun p : ℝ × ℝ ↦ (V p.1 p.2 : BikeSpace n))
        (fun p : ℝ × ℝ ↦ ‖W p.1 p.2‖⁻¹ • W p.1 p.2) (Ioo (-δ) δ ×ˢ Icc a b) := fun p hp ↦ by
      dsimp only [V]
      split_ifs with h
      · rfl
      · exact absurd (hW_ne p hp) h
    have hW_norm_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ ‖W p.1 p.2‖) (Ioo (-δ) δ ×ˢ Icc a b) :=
      hW_c2.norm ℝ hW_ne
    have hV_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ (V p.1 p.2 : BikeSpace n))
        (Ioo (-δ) δ ×ˢ Icc a b) :=
      ((hW_norm_c2.inv fun p hp ↦ norm_ne_zero_iff.mpr (hW_ne p hp)).smul hW_c2).congr hV_eq
    have hX_c2 : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ X p.1 p.2) (Ioo (-δ) δ ×ˢ Icc a b) :=
      contDiffOn_const.add hV_c2
    have h0 : ∀ t ∈ Icc a b, X 0 t = x t ∧ V 0 t = v t := fun t ht ↦ by
      have hV0 : V 0 t = v t := Subtype.ext (by
        have hmem : ((0 : ℝ), t) ∈ Ioo (-δ) δ ×ˢ Icc a b := ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, ht⟩
        rw [show (V 0 t : BikeSpace n) = ‖W 0 t‖⁻¹ • W 0 t from @hV_eq (0, t) hmem]
        simp [W, v₁])
      exact ⟨by dsimp only [X]; rw [hV0]; exact (hx_eq ht).symm, hV0⟩
    have hb_var : ∀ ε ∈ Ioo (-δ) δ, IsBicyclePathOn (X ε) (V ε) (Icc a b) := fun ε hε ↦
      isBicyclePathOn_of_const_backCurve hab
        ((hV_c2.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id)
          fun t ht ↦ ⟨hε, ht⟩)
        (fun t _ ↦ by dsimp only [X]; rw [backCurve_apply]; abel)
    have hend : ∀ ε ∈ Ioo (-δ) δ,
        X ε a = x a ∧ X ε b = x b ∧ V ε a = v a ∧ V ε b = v b := fun ε hε ↦ by
      have hVa : V ε a = v a := Subtype.ext (by
        rw [show (V ε a : BikeSpace n) = ‖W ε a‖⁻¹ • W ε a from
          @hV_eq (ε, a) ⟨hε, left_mem_Icc.mpr hab.le⟩]
        simp [W, hηa, v₁])
      have hVb : V ε b = v b := Subtype.ext (by
        rw [show (V ε b : BikeSpace n) = ‖W ε b‖⁻¹ • W ε b from
          @hV_eq (ε, b) ⟨hε, right_mem_Icc.mpr hab.le⟩]
        simp [W, hηb, v₁])
      exact ⟨by dsimp only [X]; rw [hVa]; exact (hx_eq (left_mem_Icc.2 hab.le)).symm,
        by dsimp only [X]; rw [hVb]; exact (hx_eq (right_mem_Icc.2 hab.le)).symm, hVa, hVb⟩
    have hcrit0 := (isCriticalBicyclePathOn_def x v a b ▸ hcrit)
      δ hδ X V hX_c2 hV_c2 h0 hb_var hend
    let η' : ℝ → BikeSpace n := derivWithin η (Icc a b)
    let W' : ℝ → ℝ → BikeSpace n := fun ε t ↦ v' t + ε • η' t
    let U : ℝ → ℝ → BikeSpace n := fun ε t ↦
      ‖W ε t‖⁻¹ • W' ε t - (⟪W ε t, W' ε t⟫ * (‖W ε t‖ ^ 3)⁻¹) • W ε t
    have hW'_c1 : ContDiffOn ℝ 1 (Function.uncurry W') (Ioo (-δ) δ ×ˢ Icc a b) :=
      (hv'_c1.comp contDiffOn_snd Set.mapsTo_snd_prod).add
        (contDiffOn_fst.smul ((hη.derivWithin hu le_rfl).comp contDiffOn_snd
          Set.mapsTo_snd_prod))
    have hU_c1 : ContDiffOn ℝ 1 (Function.uncurry U) (Ioo (-δ) δ ×ˢ Icc a b) :=
      let hW1 := hW_c2.of_le (by simp)
      let hN1 := hW_norm_c2.of_le (by simp)
      ((hN1.inv fun p hp ↦ norm_ne_zero_iff.mpr (hW_ne p hp)).smul hW'_c1).sub
        ((((hW1.inner ℝ hW'_c1).mul
          ((hN1.pow 3).inv fun p hp ↦ pow_ne_zero 3 (norm_ne_zero_iff.mpr (hW_ne p hp))))).smul
          hW1)
    have hU0 : ∀ t ∈ Icc a b, U 0 t = v' t := fun t ht ↦ by
      dsimp only [U, W, W', v₁]
      rw [zero_smul, add_zero, zero_smul, add_zero, norm_bikeSphere_coe, inv_one, one_smul,
        real_inner_comm, hv'_orth t ht, zero_mul, zero_smul, sub_zero]
    let pI : ℝ → ℝ := fun t ↦ (Set.projIcc a b hab.le t : ℝ)
    have hpI_mem : ∀ t : ℝ, pI t ∈ Icc a b := fun t ↦ (Set.projIcc a b hab.le t).2
    have hpI_cont : Continuous pI := continuous_subtype_val.comp continuous_projIcc
    have hW_ext_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 (pI p.2)) (Ioo (-δ) δ ×ˢ univ) :=
      (hv.continuousOn.comp (hpI_cont.comp continuous_snd).continuousOn
          fun p _ ↦ hpI_mem p.2).add
        (continuousOn_fst.smul (hη.continuousOn.comp
          (hpI_cont.comp continuous_snd).continuousOn fun p _ ↦ hpI_mem p.2))
    have hW'_ext_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W' p.1 (pI p.2)) (Ioo (-δ) δ ×ˢ univ) :=
      (hv'_c1.continuousOn.comp (hpI_cont.comp continuous_snd).continuousOn
          fun p _ ↦ hpI_mem p.2).add
        (continuousOn_fst.smul ((hη.continuousOn_derivWithin hu (by simp)).comp
          (hpI_cont.comp continuous_snd).continuousOn fun p _ ↦ hpI_mem p.2))
    have hW_ext_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ (univ : Set ℝ), ‖W p.1 (pI p.2)‖ ≠ 0 := fun p hp ↦
      norm_ne_zero_iff.mpr (hW_ne (p.1, pI p.2) ⟨hp.1, hpI_mem p.2⟩)
    have hU_ext_cont : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 (pI p.2)) (Ioo (-δ) δ ×ˢ univ) :=
      ((hW_ext_cont.norm.inv₀ hW_ext_ne).smul hW'_ext_cont).sub
        (((hW_ext_cont.inner hW'_ext_cont).mul
          ((hW_ext_cont.norm.pow 3).inv₀ fun p hp ↦ pow_ne_zero 3 (hW_ext_ne p hp))).smul
          hW_ext_cont)
    have hopen : IsOpen ((Ioo (-δ) δ ×ˢ univ) ∩
        (fun p : ℝ × ℝ ↦ ‖U p.1 (pI p.2)‖) ⁻¹' Ioi (c / 2)) :=
      hU_ext_cont.norm.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) isOpen_Ioi
    have hsub0 : ({(0 : ℝ)} : Set ℝ) ×ˢ Icc a b ⊆
        (Ioo (-δ) δ ×ˢ univ) ∩ (fun p : ℝ × ℝ ↦ ‖U p.1 (pI p.2)‖) ⁻¹' Ioi (c / 2) := by
      rintro ⟨ε, t⟩ ⟨hε, ht⟩
      rw [Set.mem_singleton_iff] at hε; dsimp only at hε
      refine ⟨⟨⟨by rw [hε]; exact neg_lt_zero.mpr hδ, by rw [hε]; exact hδ⟩, trivial⟩, ?_⟩
      change c / 2 < ‖U ε (pI t)‖
      rw [hε, show pI t = t from congrArg Subtype.val (Set.projIcc_of_mem hab.le ht),
        hU0 t ht, hv'_norm t ht]
      linarith
    obtain ⟨u_0, v_0, hu_0, _, h0_sub, hIcc_sub, huv_sub⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hsub0
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (hu_0.mem_nhds (h0_sub rfl))
    let δ' : ℝ := min δ r₀
    have hδ' : 0 < δ' := lt_min hδ hr₀_pos
    have h_sub : Ioo (-δ') δ' ⊆ Ioo (-δ) δ := fun ε hε ↦
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hε.1,
        lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hU_ne : ∀ p ∈ Ioo (-δ') δ' ×ˢ Icc a b, U p.1 p.2 ≠ 0 := by
      rintro ⟨ε, t⟩ ⟨hε, ht⟩ h0
      have hε_u : ε ∈ u_0 := hr₀_ball (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hε.1,
          lt_of_lt_of_le hε.2 (min_le_right _ _)⟩)
      have hgt : c / 2 < ‖U ε (pI t)‖ := (huv_sub ⟨hε_u, hIcc_sub ht⟩).2
      rw [show pI t = t from congrArg Subtype.val (Set.projIcc_of_mem hab.le ht),
        h0, norm_zero] at hgt
      linarith
    have hF_cd : ContDiffOn ℝ 1 (Function.uncurry fun ε t ↦ ‖U ε t‖)
        (Ioo (-δ') δ' ×ˢ Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]
      exact (hU_c1.mono (Set.prod_mono_left h_sub)).norm ℝ hU_ne
    have h0_mem' : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨neg_lt_zero.mpr hδ', hδ'⟩
    have hInt_fderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := volume) (isOpen_Ioo.mem_nhds h0_mem') hF_cd
    have hX_der : ∀ ε ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b,
        HasDerivWithinAt (X ε) (U ε t) (Icc a b) t := fun ε hε t ht ↦ by
      have hW_der : HasDerivWithinAt (W ε) (W' ε t) (Icc a b) t :=
        (hv.differentiableOn (by simp) t ht).hasDerivWithinAt.add
          ((hη.differentiableOn (by simp) t ht).hasDerivWithinAt.const_smul ε)
      have hw_pos : 0 < ‖W ε t‖ := lt_trans (by norm_num) (hW_bd (ε, t) ⟨hε, ht⟩)
      have hW_norm_der : HasDerivWithinAt (fun u ↦ ‖W ε u‖)
          (⟪W ε t, W' ε t⟫ / ‖W ε t‖) (Icc a b) t := by
        have h1 := ((hW_der.norm_sq).sqrt (pow_ne_zero 2 hw_pos.ne')).congr
          (fun u _ ↦ (Real.sqrt_sq (norm_nonneg _)).symm)
          (Real.sqrt_sq (norm_nonneg _)).symm
        refine h1.congr_deriv ?_
        rw [Real.sqrt_sq hw_pos.le]
        have hre : ⟪W' ε t, W ε t⟫ = ⟪W ε t, W' ε t⟫ := real_inner_comm _ _
        field_simp [hw_pos.ne']
      have hW_inv_der : HasDerivWithinAt (fun u ↦ ‖W ε u‖⁻¹)
          (-(⟪W ε t, W' ε t⟫ * (‖W ε t‖ ^ 3)⁻¹)) (Icc a b) t :=
        (hW_norm_der.inv hw_pos.ne').congr_deriv (by field_simp [hw_pos.ne'])
      refine (((hW_inv_der.smul hW_der).const_add y₀).congr (f₁ := X ε)
        (fun u hu' ↦ by dsimp only [X]; exact congrArg (y₀ + ·) (@hV_eq (ε, u) ⟨hε, hu'⟩))
        (by dsimp only [X]; exact congrArg (y₀ + ·) (@hV_eq (ε, t) ⟨hε, ht⟩))).congr_deriv ?_
      dsimp only [U]; rw [neg_smul]; abel
    have hlen_eq : ∀ ε ∈ Ioo (-δ') δ', frontLength (X ε) a b = ∫ t in a..b, ‖U ε t‖ := by
      intro ε hε
      rw [frontLength_def]
      refine intervalIntegral.integral_congr_ae ?_
      have hne_a : ∀ᵐ t ∂volume, t ≠ a := ae_iff.mpr (by simp)
      have hne_b : ∀ᵐ t ∂volume, t ≠ b := ae_iff.mpr (by simp)
      filter_upwards [hne_a, hne_b] with t hta htb ht_ioc
      rw [Set.uIoc_of_le hab.le] at ht_ioc
      have ht_oo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht_ioc.1.le hta.symm, lt_of_le_of_ne ht_ioc.2 htb⟩
      have hd_at : HasDerivAt (X ε) (U ε t) t :=
        (hX_der ε (h_sub hε) t (Ioo_subset_Icc_self ht_oo)).hasDerivAt
          (Icc_mem_nhds ht_oo.1 ht_oo.2)
      rw [hd_at.deriv]
    let g_d : ℝ → ℝ := fun t ↦ ⟪c⁻¹ • v' t, η' t⟫ - ⟪c • v₁ t, η t⟫
    have hNorm_der : ∀ t ∈ Icc a b, HasDerivAt (fun ε ↦ ‖U ε t‖) (g_d t) 0 := by
      intro t ht
      have h1 : HasDerivAt (fun ε ↦ W ε t) (η t) 0 :=
        ((hasDerivAt_const (0 : ℝ) (v₁ t)).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (η t))).congr_deriv (by simp)
      have h2 : HasDerivAt (fun ε ↦ W' ε t) (η' t) 0 :=
        ((hasDerivAt_const (0 : ℝ) (v' t)).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (η' t))).congr_deriv (by simp)
      have hv₁_n : ‖v₁ t‖ = 1 := norm_bikeSphere_coe (v t)
      have h3 : HasDerivAt (fun ε ↦ ‖W ε t‖) ⟪v₁ t, η t⟫ 0 := by
        have hs := (h1.norm_sq).sqrt (by simp [W, hv₁_n])
        refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦
          (Real.sqrt_sq (norm_nonneg _)).symm)).congr_deriv ?_
        simp [W, hv₁_n]
      have h4 : HasDerivAt (fun ε ↦ ‖W ε t‖⁻¹) (-⟪v₁ t, η t⟫) 0 :=
        ((h3.inv (by simp [W, hv₁_n])).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [W, hv₁_n])
      have h5 : HasDerivAt (fun ε ↦ (‖W ε t‖ ^ 3)⁻¹) (-3 * ⟪v₁ t, η t⟫) 0 := by
        have hp3 := (h3.pow 3).inv (by simp [W, hv₁_n])
        refine hp3.congr_deriv ?_
        simp [W, hv₁_n]
      have h6 : HasDerivAt (fun ε ↦ ⟪W ε t, W' ε t⟫) (⟪η t, v' t⟫ + ⟪v₁ t, η' t⟫) 0 :=
        (h1.inner ℝ h2).congr_deriv (by dsimp only [W, W']; rw [add_comm]; simp)
      have hv0 : ⟪v₁ t, v' t⟫ = 0 := by rw [real_inner_comm]; exact hv'_orth t ht
      have h7 : HasDerivAt (fun ε ↦ ⟪W ε t, W' ε t⟫ * (‖W ε t‖ ^ 3)⁻¹)
          (⟪η t, v' t⟫ + ⟪v₁ t, η' t⟫) 0 := by
        refine (h6.mul h5).congr_deriv ?_
        dsimp only [W, W']
        rw [zero_smul, add_zero, zero_smul, add_zero, hv₁_n, one_pow, inv_one, mul_one,
          hv0, zero_mul, add_zero]
      let U_der : BikeSpace n :=
        η' t - ⟪v₁ t, η t⟫ • v' t - (⟪η t, v' t⟫ + ⟪v₁ t, η' t⟫) • v₁ t
      have hU_der : HasDerivAt (fun ε ↦ U ε t) U_der 0 := by
        refine ((h4.smul h2).sub (h7.smul h1)).congr_deriv ?_
        dsimp only [U_der, W, W']
        rw [zero_smul, add_zero, zero_smul, add_zero, hv₁_n, one_pow, inv_one,
          one_smul, mul_one, hv0, zero_smul, neg_smul]
        abel
      have hsq_pos : ‖U 0 t‖ ^ 2 ≠ 0 := by
        rw [hU0 t ht, hv'_norm t ht]; exact pow_ne_zero 2 hc_pos.ne'
      have hsqrt := (hU_der.norm_sq).sqrt hsq_pos
      refine (hsqrt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦
        (Real.sqrt_sq (norm_nonneg _)).symm)).congr_deriv ?_
      rw [hU0 t ht, Real.sqrt_sq (by rw [hv'_norm t ht]; exact hc_pos.le), hv'_norm t ht]
      have hvv' : ⟪v' t, v₁ t⟫ = 0 := hv'_orth t ht
      have hnorm2 : ⟪v' t, v' t⟫ = c ^ 2 := by
        rw [real_inner_self_eq_norm_sq, hv'_norm t ht]
      dsimp only [g_d, U_der]
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        hvv', mul_zero, sub_zero, hnorm2, real_inner_smul_left, real_inner_smul_left]
      field_simp [hc_pos.ne']
    have hg_d_cont : ContinuousOn g_d (Icc a b) :=
      ((hv'_c1.continuousOn.const_smul c⁻¹).inner
        (hη.continuousOn_derivWithin hu (by simp))).sub
        ((hv.continuousOn.const_smul c).inner hη.continuousOn)
    have hfderiv_eq : ∀ t ∈ Icc a b, fderiv ℝ (fun ε ↦ ‖U ε t‖) 0 =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (g_d t) := fun t ht ↦ by
      rw [(hNorm_der t ht).hasFDerivAt.fderiv]; rfl
    have hfderiv_int : IntervalIntegrable (fun t ↦ fderiv ℝ (fun ε ↦ ‖U ε t‖) 0) volume a b := by
      refine (ContinuousOn.congr (f := fun t ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (g_d t))
        ?_ fun t ht ↦ hfderiv_eq t ht).intervalIntegrable_of_Icc hab.le
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn hg_d_cont
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hfderiv_int
    have hInt_deriv : HasDerivAt (fun ε ↦ ∫ t in a..b, ‖U ε t‖) (∫ t in a..b, g_d t) 0 := by
      refine hInt_fderiv.hasDerivAt.congr_deriv ?_
      change ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
        (∫ t in a..b, fderiv ℝ (fun ε ↦ ‖U ε t‖) 0) = _
      rw [← hcomm]
      exact intervalIntegral.integral_congr (by
        rw [Set.uIcc_of_le hab.le]; intro t ht; simp [hfderiv_eq t ht])
    have h_int_zero : ∫ t in a..b, g_d t = 0 :=
      (hInt_deriv.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds h0_mem') hlen_eq)).unique hcrit0
    have hibp : ∫ t in a..b, (⟪c • v₁ t, η t⟫ + ⟪F t, η' t⟫) = 0 := by
      have hder_ip : ∀ t ∈ Ioo a b, HasDerivAt (fun u ↦ ⟪F u, η u⟫)
          (⟪c • v₁ t, η t⟫ + ⟪F t, η' t⟫) t := fun t ht ↦ by
        have htcc := Ioo_subset_Icc_self ht
        have hFd := (hF_deriv t).congr_deriv (by
          rw [show extIcc hab.le v₁ t = v₁ t from extIcc_of_mem hab.le htcc _])
        have hηd := ((hη.differentiableOn (by simp) t htcc).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)
        exact (hFd.inner ℝ hηd).congr_deriv (add_comm _ _)
      have hc_ip : ContinuousOn (fun t ↦ ⟪F t, η t⟫) (Icc a b) :=
        hF_c1.continuousOn.inner hη.continuousOn
      have hi_ip : IntervalIntegrable (fun t ↦ ⟪c • v₁ t, η t⟫ + ⟪F t, η' t⟫) volume a b :=
        (((hv.continuousOn.const_smul c).inner hη.continuousOn).add
          (hF_c1.continuousOn.inner (hη.continuousOn_derivWithin hu (by simp)))
          ).intervalIntegrable_of_Icc hab.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hc_ip hder_ip hi_ip
      simpa [hηa, hηb] using hftc
    have hi1 : IntervalIntegrable (fun t ↦ ⟪c⁻¹ • v' t, η' t⟫) volume a b :=
      ((hv'_c1.continuousOn.const_smul c⁻¹).inner
        (hη.continuousOn_derivWithin hu (by simp))).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun t ↦ ⟪c • v₁ t, η t⟫) volume a b :=
      ((hv.continuousOn.const_smul c).inner hη.continuousOn).intervalIntegrable_of_Icc hab.le
    have hi3 : IntervalIntegrable (fun t ↦ ⟪F t, η' t⟫) volume a b :=
      (hF_c1.continuousOn.inner
        (hη.continuousOn_derivWithin hu (by simp))).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_sub hi1 hi2, sub_eq_zero] at h_int_zero
    rw [intervalIntegral.integral_add hi2 hi3] at hibp
    have heq_sum : ∫ t in a..b, ⟪c⁻¹ • v' t + F t, η' t⟫ =
        (∫ t in a..b, ⟪c⁻¹ • v' t, η' t⟫) + ∫ t in a..b, ⟪F t, η' t⟫ :=
      (intervalIntegral.integral_congr fun t _ ↦ inner_add_left _ _ _).trans
        (intervalIntegral.integral_add hi1 hi3)
    exact (heq_sum.trans (congrArg (· + ∫ t in a..b, ⟪F t, η' t⟫) h_int_zero)).trans hibp
  have hf₀_c1 : ContDiffOn ℝ 1 (fun t ↦ c⁻¹ • v' t + F t) (Icc a b) :=
    (contDiffOn_const (c := c⁻¹).smul hv'_c1).add hF_c1
  have hconst := du_bois_reymond_of_contDiff_two hab hf₀_c1 horth
  let avg : BikeSpace n := (b - a)⁻¹ • ∫ s in a..b, (c⁻¹ • v' s + F s)
  intro t ht
  have hv'_eq : EqOn v' (fun s ↦ c • (avg - F s)) (Icc a b) := fun s hs ↦ by
    have h1 := hconst s hs
    have h2 : c⁻¹ • v' s = avg - F s := eq_sub_of_add_eq h1
    have h3 := congrArg (fun u ↦ c • u) h2
    simpa [smul_smul, mul_inv_cancel₀ hc_pos.ne'] using h3
  have hFd : HasDerivWithinAt F (c • v₁ t) (Icc a b) t :=
    ((hF_deriv t).hasDerivWithinAt (s := Icc a b)).congr_deriv
      (by rw [show extIcc hab.le v₁ t = v₁ t from extIcc_of_mem hab.le ht _])
  have hsub := ((hasDerivWithinAt_const t (Icc a b) avg).sub hFd).const_smul c
  refine (hsub.congr hv'_eq (hv'_eq ht)).congr_deriv ?_
  rw [zero_sub, smul_neg, smul_smul, ← sq, neg_smul]

private lemma global_sphere_accel_of_const_backCurve {n : ℕ}
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hunit : IsUnitSpeedBicyclePath x v) (hgeo : IsBicycleGeodesic x v)
    {y₀ : BikeSpace n} (hy : ∀ t : ℝ, backCurve x v t = y₀) :
    (∀ t : ℝ, HasDerivAt (deriv (fun u ↦ (v u : BikeSpace n))) (-(v t : BikeSpace n)) t) ∧
      (∀ t : ℝ, ‖deriv (fun u ↦ (v u : BikeSpace n)) t‖ = 1) := by
  obtain ⟨hgeo_x, hgeo_v, _, _, hgeo_crit⟩ := isBicycleGeodesic_iff.mp hgeo
  obtain ⟨_, hunit_s⟩ := isUnitSpeedBicyclePath_iff.mp hunit
  let v₁ : ℝ → BikeSpace n := fun t ↦ (v t : BikeSpace n)
  have h_loc : ∀ t : ℝ, HasDerivAt (deriv v₁) (-v₁ t) t ∧ ‖deriv v₁ t‖ = 1 := fun t ↦ by
    let R := |t| + 1
    have hR : -R < R := by linarith [abs_nonneg t]
    have ht_oo : t ∈ Ioo (-R) R := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    have ht_cc : t ∈ Icc (-R) R := Ioo_subset_Icc_self ht_oo
    have hspd : ∀ s ∈ Icc (-R) R, ‖derivWithin x (Icc (-R) R) s‖ = 1 := fun s hs ↦ by
      rw [(hgeo_x.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hR s hs)]
      exact hunit_s s
    have hacc := singular_geodesic_sphere_accel hR one_pos hgeo_v.contDiffOn
      (fun s _ ↦ hy s) hspd (hgeo_crit (-R) R hR) t ht_cc
    have heq : EqOn (derivWithin v₁ (Icc (-R) R)) (deriv v₁) (Ioo (-R) R) := fun s hs ↦
      (hgeo_v.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hR s (Ioo_subset_Icc_self hs))
    have hder := ((hacc.mono Ioo_subset_Icc_self).hasDerivAt
      (isOpen_Ioo.mem_nhds ht_oo)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_oo) fun s hs ↦ (heq hs).symm)
    have hdx_eq : deriv x t = deriv v₁ t := by
      have hx_eq : x = fun u ↦ y₀ + v₁ u := funext fun u ↦ by
        have h := hy u; rw [backCurve_apply, sub_eq_iff_eq_add] at h; exact h
      rw [hx_eq, deriv_const_add]
    exact ⟨by simpa [one_pow, one_smul] using hder, by rw [← hdx_eq]; exact hunit_s t⟩
  exact ⟨fun t ↦ (h_loc t).1, fun t ↦ (h_loc t).2⟩

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact in
/-- **`cor:ab` (Singular geodesic lift, `main.tex:763-768`)**: for `n > 2`, any unit-speed
`C²` bicycle geodesic `(x, v)` with constant back wheel traces a spherical great circle
`TauCeti.sphereGreatCircle` on `S^{n-1}` (a Riemannian geodesic of `S^{n-1}`) and lifts to a
normal Hamiltonian trajectory `IsNormalBikeHam` with constant `p₀ ≠ 0` orthogonal to `v` and
`v'` and `r(t) = v'(t) - p₀`. -/
theorem cor_ab_const_backCurve {m : ℕ} (hm : 2 ≤ m)
    {x : ℝ → BikeSpace (m + 1)} {v : ℝ → BikeSphere (m + 1)}
    (hunit : IsUnitSpeedBicyclePath x v) (hgeo : IsBicycleGeodesic x v)
    {y₀ : BikeSpace (m + 1)} (hy : ∀ t : ℝ, backCurve x v t = y₀) :
    (∃ v₁ : BikeSphere (m + 1),
      ∃ h₀₁ : ⟪(v 0 : BikeSpace (m + 1)), (v₁ : BikeSpace (m + 1))⟫ = 0,
      v = TauCeti.sphereGreatCircle (v 0) v₁ h₀₁ ∧ TauCeti.Manifold.IsGeodesicCurve (𝓡 m) v) ∧
    ∃ p₀ : BikeSpace (m + 1), p₀ ≠ 0 ∧
      IsNormalBikeHam x (fun t ↦ (v t : BikeSpace (m + 1))) (fun _ ↦ p₀)
        (fun t ↦ deriv (fun u ↦ (v u : BikeSpace (m + 1))) t - p₀) := by
  obtain ⟨hgeo_x, hgeo_v, _, _, _⟩ := isBicycleGeodesic_iff.mp hgeo
  let v₁ : ℝ → BikeSpace (m + 1) := fun t ↦ (v t : BikeSpace (m + 1))
  obtain ⟨h_acc, h_spd⟩ := global_sphere_accel_of_const_backCurve hunit hgeo hy
  have hv₁_0_orth : ⟪(v 0 : BikeSpace (m + 1)), deriv v₁ 0⟫ = 0 := by
    have hnorm := (hgeo_v.differentiable (by simp) 0).hasDerivAt.inner ℝ
      (hgeo_v.differentiable (by simp) 0).hasDerivAt
    have h1 : (fun u ↦ ⟪v₁ u, v₁ u⟫) = fun _ ↦ (1 : ℝ) := funext fun u ↦ inner_bikeSphere_self (v u)
    have h0 := hnorm.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ congrFun h1 u))
    linarith [real_inner_comm (deriv v₁ 0) (v 0 : BikeSpace (m + 1))]
  let v₁_sph : BikeSphere (m + 1) := ⟨deriv v₁ 0, Metric.mem_sphere.mpr (by
    rw [dist_zero_right]; exact h_spd 0)⟩
  let γ := TauCeti.sphereGreatCircle (v 0) v₁_sph hv₁_0_orth
  let γ' : ℝ → BikeSpace (m + 1) := fun t ↦
    -Real.sin t • (v 0 : BikeSpace (m + 1)) + Real.cos t • (v₁_sph : BikeSpace (m + 1))
  have hγ_der : ∀ t : ℝ, HasDerivAt (fun u ↦ (γ u : BikeSpace (m + 1))) (γ' t) t := fun t ↦ by
    have h := ((Real.hasDerivAt_cos t).smul_const (v 0 : BikeSpace (m + 1))).add
      ((Real.hasDerivAt_sin t).smul_const (v₁_sph : BikeSpace (m + 1)))
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
      TauCeti.coe_sphereGreatCircle (v 0) v₁_sph hv₁_0_orth u)
  have hγ'_der : ∀ t : ℝ, HasDerivAt γ' (-(γ t : BikeSpace (m + 1))) t := fun t ↦ by
    have h := (((Real.hasDerivAt_sin t).neg).smul_const (v 0 : BikeSpace (m + 1))).add
      ((Real.hasDerivAt_cos t).smul_const (v₁_sph : BikeSpace (m + 1)))
    refine h.congr_deriv ?_
    rw [TauCeti.coe_sphereGreatCircle]; simp only [neg_smul, neg_add]
  let w : ℝ → BikeSpace (m + 1) := fun t ↦ v₁ t - (γ t : BikeSpace (m + 1))
  let w' : ℝ → BikeSpace (m + 1) := fun t ↦ deriv v₁ t - γ' t
  have hE0 : ∀ t : ℝ, HasDerivAt (fun u ↦ ‖w u‖ ^ 2 + ‖w' u‖ ^ 2) 0 t := fun t ↦ by
    have hw : HasDerivAt w (w' t) t :=
      (hgeo_v.differentiable (by simp) t).hasDerivAt.sub (hγ_der t)
    have hw' : HasDerivAt w' (-w t) t := by
      refine ((h_acc t).sub (hγ'_der t)).congr_deriv ?_
      dsimp only [w, v₁]; abel
    refine ((hw.norm_sq).add (hw'.norm_sq)).congr_deriv ?_
    rw [inner_neg_right, real_inner_comm (w' t) (w t)]; ring
  have hE_const : ∀ t : ℝ, ‖w t‖ ^ 2 + ‖w' t‖ ^ 2 = 0 := fun t ↦ by
    have h := is_const_of_deriv_eq_zero (fun u ↦ (hE0 u).differentiableAt)
      (fun u ↦ (hE0 u).deriv) t 0
    have h0 : ‖w 0‖ ^ 2 + ‖w' 0‖ ^ 2 = 0 := by
      simp [w, w', γ, γ', v₁_sph, v₁]
    linarith
  have hv_eq : v = γ := funext fun t ↦ Subtype.ext (by
    have h := hE_const t
    have hw0 : ‖w t‖ = 0 := by nlinarith [sq_nonneg ‖w t‖, sq_nonneg ‖w' t‖, norm_nonneg (w t)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hw0))
  let S : Submodule ℝ (BikeSpace (m + 1)) :=
    Submodule.span ℝ {(v 0 : BikeSpace (m + 1)), (v₁_sph : BikeSpace (m + 1))}
  have hdim_S : Module.finrank ℝ S ≤ 2 := by
    have hle := finrank_span_le_card (R := ℝ)
      ({(v 0 : BikeSpace (m + 1)), (v₁_sph : BikeSpace (m + 1))} : Set (BikeSpace (m + 1)))
    refine le_trans hle ?_
    simp only [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hdim_orth : 1 ≤ Module.finrank ℝ Sᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin] at h; omega
  obtain ⟨p₀, hp₀_mem, hp₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun hbot ↦ by rw [hbot, finrank_bot] at hdim_orth; omega : Sᗮ ≠ ⊥)
  have hp₀_v0 : ⟪p₀, (v 0 : BikeSpace (m + 1))⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S p₀).mp hp₀_mem _ (Submodule.subset_span (by simp))
  have hp₀_v1 : ⟪p₀, (v₁_sph : BikeSpace (m + 1))⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal S p₀).mp hp₀_mem _ (Submodule.subset_span (by simp))
  have hp₀_v : ∀ t : ℝ, ⟪p₀, v₁ t⟫ = 0 := fun t ↦ by
    have hvt : v₁ t = (γ t : BikeSpace (m + 1)) := congrArg (fun f : ℝ → BikeSphere (m + 1) ↦
      (f t : BikeSpace (m + 1))) hv_eq
    rw [hvt, TauCeti.coe_sphereGreatCircle, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hp₀_v0, hp₀_v1, mul_zero, mul_zero, add_zero]
  have hp₀_v' : ∀ t : ℝ, ⟪p₀, deriv v₁ t⟫ = 0 := fun t ↦ by
    have h := ((hasDerivAt_const t p₀).inner ℝ
      (hgeo_v.differentiable (by simp) t).hasDerivAt).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ hp₀_v u))
    rw [inner_zero_left, add_zero] at h; exact h
  refine ⟨⟨v₁_sph, hv₁_0_orth, hv_eq, by
      rw [hv_eq]; exact TauCeti.isGeodesicCurve_sphereGreatCircle (v 0) v₁_sph hv₁_0_orth⟩,
    p₀, hp₀_ne, ?_⟩
  rw [isNormalBikeHam_iff]
  refine ⟨hgeo_x.of_le (by simp), hgeo_v.of_le (by simp), contDiff_const,
    (ContDiff.deriv' (n := 1) hgeo_v).sub contDiff_const, fun t ↦ ?_⟩
  have hdx : HasDerivAt x (deriv v₁ t) t := by
    have hx_eq : x = fun u ↦ y₀ + v₁ u := funext fun u ↦ by
      have h := hy u; rw [backCurve_apply, sub_eq_iff_eq_add] at h; exact h
    rw [hx_eq]
    exact ((hasDerivAt_const t y₀).add
      (hgeo_v.differentiable (by simp) t).hasDerivAt).congr_deriv (zero_add _)
  have hdv : HasDerivAt v₁ (deriv v₁ t) t := (hgeo_v.differentiable (by simp) t).hasDerivAt
  have hdr : HasDerivAt (fun u ↦ deriv v₁ u - p₀) (-v₁ t) t :=
    (h_acc t).sub (hasDerivAt_const t p₀) |>.congr_deriv (sub_zero _)
  have hrv : ⟪deriv v₁ t - p₀, v₁ t⟫ = 0 := by
    have hv_orth : ⟪deriv v₁ t, v₁ t⟫ = 0 := by
      have h := (hdv.inner ℝ hdv).unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ inner_bikeSphere_self (v u)))
      linarith [real_inner_comm (deriv v₁ t) (v₁ t)]
    rw [inner_sub_left, hv_orth, hp₀_v t, sub_zero]
  have hp₀_v_comm : ⟪v₁ t, p₀⟫ = 0 := by rw [real_inner_comm]; exact hp₀_v t
  have hr_rhs : ⟪v₁ t, p₀⟫ • (deriv v₁ t - p₀) -
      ⟪deriv v₁ t - p₀, deriv v₁ t - p₀ + p₀⟫ • v₁ t = -v₁ t := by
    rw [hp₀_v_comm, zero_smul, zero_sub, sub_add_cancel,
      inner_sub_left, real_inner_self_eq_norm_sq, h_spd t, one_pow, hp₀_v' t, sub_zero,
      one_smul]
  refine ⟨norm_bikeSphere_coe (v t), hrv, ?_, ?_, hasDerivAt_const t p₀, by rw [hr_rhs]; exact hdr⟩
  · exact hdx.congr_deriv (by dsimp only [v₁]; abel)
  · exact hdv.congr_deriv (by
      change deriv v₁ t = p₀ + (deriv v₁ t - p₀) - ⟪v₁ t, p₀⟫ • v₁ t
      rw [hp₀_v_comm, zero_smul, sub_zero]; abel)

/-- On an interval `[a, b]` (`a < b`), if `(x, v)` is NOT singular on `Icc a b`, any normal
Hamiltonian lift `(p, r)` satisfying `IsNormalBikeHamOn x v p r (Icc a b)` is uniquely
determined on `Icc a b`. -/
theorem isNormalBikeHamOn_unique_of_not_singular {n : ℕ} {a b : ℝ} (hab : a < b)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hb : IsBicyclePathOn x v (Icc a b))
    (hnotsing : ¬ ((∃ y₀ : BikeSpace n, ∀ t ∈ Icc a b, backCurve x v t = y₀) ∧
      ∃ p₀ : BikeSpace n, p₀ ≠ 0 ∧ ∀ t ∈ Icc a b, ⟪p₀, (v t : BikeSpace n)⟫ = 0))
    {p₁ r₁ p₂ r₂ : ℝ → BikeSpace n}
    (h₁ : IsNormalBikeHamOn x (fun t ↦ (v t : BikeSpace n)) p₁ r₁ (Icc a b))
    (h₂ : IsNormalBikeHamOn x (fun t ↦ (v t : BikeSpace n)) p₂ r₂ (Icc a b)) :
    (∀ t ∈ Icc a b, p₁ t = p₂ t) ∧ (∀ t ∈ Icc a b, r₁ t = r₂ t) := by
  rw [isNormalBikeHamOn_iff] at h₁ h₂
  rw [isBicyclePathOn_iff] at hb
  have hu := uniqueDiffOn_Icc hab
  let v₁ : ℝ → BikeSpace n := fun t ↦ (v t : BikeSpace n)
  have hp1_const : ∀ t ∈ Icc a b, p₁ t = p₁ a := fun t ht ↦
    isConst_of_derivWithin_eq_zero_Icc hab h₁.2.2.1 (fun s hs ↦
      (h₁.2.2.2.2 s hs).2.2.2.2.1.derivWithin (hu s hs)) t ht
  have hp2_const : ∀ t ∈ Icc a b, p₂ t = p₂ a := fun t ht ↦
    isConst_of_derivWithin_eq_zero_Icc hab h₂.2.2.1 (fun s hs ↦
      (h₂.2.2.2.2 s hs).2.2.2.2.1.derivWithin (hu s hs)) t ht
  have hsum : ∀ t ∈ Icc a b, p₁ t + r₁ t = p₂ t + r₂ t := fun t ht ↦
    ((h₁.2.2.2.2 t ht).2.2.1.derivWithin (hu t ht)).symm.trans
      ((h₂.2.2.2.2 t ht).2.2.1.derivWithin (hu t ht))
  let dp : BikeSpace n := p₁ a - p₂ a
  have hdp_eq : ∀ t ∈ Icc a b, p₁ t - p₂ t = dp := fun t ht ↦ by
    rw [hp1_const t ht, hp2_const t ht]
  have hdr_eq : ∀ t ∈ Icc a b, r₁ t - r₂ t = -dp := fun t ht ↦ by
    calc r₁ t - r₂ t = (p₁ t + r₁ t) - p₁ t - r₂ t := by abel
      _ = (p₂ t + r₂ t) - p₁ t - r₂ t := by rw [hsum t ht]
      _ = -(p₁ t - p₂ t) := by abel
      _ = -dp := by rw [hdp_eq t ht]
  have hdp_v : ∀ t ∈ Icc a b, ⟪dp, v₁ t⟫ = 0 := fun t ht ↦ by
    have h1 := (h₁.2.2.2.2 t ht).2.1
    have h2 := (h₂.2.2.2.2 t ht).2.1
    have hsub : ⟪r₁ t - r₂ t, v₁ t⟫ = 0 := by rw [inner_sub_left, h1, h2, sub_zero]
    rwa [hdr_eq t ht, inner_neg_left, neg_eq_zero] at hsub
  have hdp0 : dp = 0 := by
    by_contra hdp_ne
    apply hnotsing
    have hvp1 : ∀ t ∈ Icc a b, ⟪v₁ t, p₁ t⟫ = 0 := fun t ht ↦ by
      have hdr_0 : HasDerivWithinAt (fun u ↦ r₁ u - r₂ u) 0 (Icc a b) t :=
        (hasDerivWithinAt_const t (Icc a b) (-dp)).congr hdr_eq (hdr_eq t ht)
      have hdr_diff := (h₁.2.2.2.2 t ht).2.2.2.2.2.sub (h₂.2.2.2.2 t ht).2.2.2.2.2
      have hode := (hu t ht).eq_deriv (Icc a b) hdr_0 hdr_diff
      have hvp_eq : ⟪v₁ t, p₂ t⟫ = ⟪v₁ t, p₁ t⟫ := by
        have h := hdp_v t ht; rw [← hdp_eq t ht, inner_sub_left, sub_eq_zero] at h
        calc ⟪v₁ t, p₂ t⟫ = ⟪p₂ t, v₁ t⟫ := real_inner_comm _ _
          _ = ⟪p₁ t, v₁ t⟫ := h.symm
          _ = ⟪v₁ t, p₁ t⟫ := real_inner_comm _ _
      change 0 = ⟪v₁ t, p₁ t⟫ • r₁ t - ⟪r₁ t, r₁ t + p₁ t⟫ • v₁ t -
        (⟪v₁ t, p₂ t⟫ • r₂ t - ⟪r₂ t, r₂ t + p₂ t⟫ • v₁ t) at hode
      rw [hvp_eq, sub_sub_sub_comm, ← smul_sub, hdr_eq t ht, smul_neg, ← sub_smul] at hode
      have h_alg : ⟪v₁ t, p₁ t⟫ • dp =
          (-(⟪r₁ t, r₁ t + p₁ t⟫ - ⟪r₂ t, r₂ t + p₂ t⟫)) • v₁ t := by
        rw [neg_smul]
        calc ⟪v₁ t, p₁ t⟫ • dp
            = -(-(⟪v₁ t, p₁ t⟫ • dp) - (⟪r₁ t, r₁ t + p₁ t⟫ - ⟪r₂ t, r₂ t + p₂ t⟫) • v₁ t) -
                (⟪r₁ t, r₁ t + p₁ t⟫ - ⟪r₂ t, r₂ t + p₂ t⟫) • v₁ t := by abel
          _ = -0 - (⟪r₁ t, r₁ t + p₁ t⟫ - ⟪r₂ t, r₂ t + p₂ t⟫) • v₁ t := by rw [← hode]
          _ = -((⟪r₁ t, r₁ t + p₁ t⟫ - ⟪r₂ t, r₂ t + p₂ t⟫) • v₁ t) := by abel
      have hv_eq : -(⟪r₁ t, r₁ t + p₁ t⟫ - ⟪r₂ t, r₂ t + p₂ t⟫) = 0 := by
        have h2 := congrArg (fun u ↦ ⟪u, v₁ t⟫) h_alg
        rw [real_inner_smul_left, real_inner_smul_left, hdp_v t ht, mul_zero,
          inner_bikeSphere_self, mul_one] at h2
        exact h2.symm
      rw [hv_eq, zero_smul, smul_eq_zero] at h_alg
      exact h_alg.resolve_right hdp_ne
    have hx'v : ∀ t ∈ Icc a b, ⟪derivWithin x (Icc a b) t, v₁ t⟫ = 0 := fun t ht ↦ by
      rw [(h₁.2.2.2.2 t ht).2.2.1.derivWithin (hu t ht), inner_add_left]
      change ⟪p₁ t, v₁ t⟫ + ⟪r₁ t, v₁ t⟫ = 0
      rw [real_inner_comm, hvp1 t ht, zero_add]
      exact (h₁.2.2.2.2 t ht).2.1
    have hy_const : ∀ t ∈ Icc a b, backCurve x v t = backCurve x v a :=
      isConst_of_derivWithin_eq_zero_Icc hab
        ((hb.1.sub hb.2.1).congr fun u _ ↦ backCurve_apply x v u) fun t ht ↦ by
          have hd := (((hb.1.differentiableOn one_ne_zero t ht).hasDerivWithinAt.sub
            (hb.2.1.differentiableOn one_ne_zero t ht).hasDerivWithinAt).congr
            (fun u _ ↦ backCurve_apply x v u) (backCurve_apply x v t)).derivWithin (hu t ht)
          rw [hd, hb.2.2 t ht, hx'v t ht, zero_smul, sub_zero, sub_self]
    exact ⟨⟨backCurve x v a, hy_const⟩, dp, hdp_ne, hdp_v⟩
  have hp_eq : ∀ t ∈ Icc a b, p₁ t = p₂ t := fun t ht ↦
    sub_eq_zero.mp ((hdp_eq t ht).trans hdp0)
  refine ⟨hp_eq, fun t ht ↦ sub_eq_zero.mp ((hdr_eq t ht).trans (by rw [hdp0, neg_zero]))⟩

/-- **`cor:ab` ("All bicycle geodesics are normal", `main.tex:763-768`)**: for all `n ≥ 2`,
every unit-speed `C²` bicycle geodesic `(x, v)` lifts to a global normal Hamiltonian trajectory
`IsNormalBikeHam x (fun t ↦ (v t : BikeSpace n)) p r`. -/
theorem all_bicycle_geodesics_are_normal {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ → BikeSpace n} {v : ℝ → BikeSphere n}
    (hunit : IsUnitSpeedBicyclePath x v) (hgeo : IsBicycleGeodesic x v) :
    ∃ p r : ℝ → BikeSpace n, IsNormalBikeHam x (fun t ↦ (v t : BikeSpace n)) p r := by
  obtain ⟨hunit_b, hunit_s⟩ := isUnitSpeedBicyclePath_iff.mp hunit
  obtain ⟨hgeo_x, hgeo_v, _, _, hgeo_crit⟩ := isBicycleGeodesic_iff.mp hgeo
  let v₁ : ℝ → BikeSpace n := fun t ↦ (v t : BikeSpace n)
  let IsSingOn : ℝ → ℝ → Prop := fun a b ↦
    (∃ y₀ : BikeSpace n, ∀ t ∈ Icc a b, backCurve x v t = y₀) ∧
      ∃ p₀ : BikeSpace n, p₀ ≠ 0 ∧ ∀ t ∈ Icc a b, ⟪p₀, v₁ t⟫ = 0
  by_cases hsing_all : ∀ N : ℕ, IsSingOn (-(N : ℝ) - 1) ((N : ℝ) + 1)
  · rcases eq_or_lt_of_le hn with rfl | hn_gt
    · exfalso
      obtain ⟨⟨y₀, hy₀⟩, p₀, hp₀, hpv⟩ := hsing_all 0
      have hdim2 := no_regular_singular_curves_dim2_on (by norm_num : (-1 : ℝ) < 1)
        (hgeo_v.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).contDiffOn
        (by simpa using hy₀) hp₀ (by simpa using hpv)
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
      have hdx0 : deriv x 0 = 0 := by
        rw [← (hgeo_x.differentiable (by simp) 0).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 0 h0)]
        exact hdim2.2.2 0 h0
      have hspd := hunit_s 0; rw [hdx0, norm_zero] at hspd; linarith
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn_gt
      have hn_eq : n = (k + 2) + 1 := by omega
      subst hn_eq
      have hy_all : ∀ t : ℝ, backCurve x v t = backCurve x v 0 := fun t ↦ by
        let N : ℕ := Nat.ceil |t|
        obtain ⟨y₀, hy₀⟩ := (hsing_all N).1
        have h0_mem : (0 : ℝ) ∈ Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) := by
          constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
        have ht_mem : t ∈ Icc (-(N : ℝ) - 1) ((N : ℝ) + 1) := by
          have hle : |t| ≤ N := Nat.le_ceil |t|
          constructor <;> linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]
        exact (hy₀ t ht_mem).trans (hy₀ 0 h0_mem).symm
      obtain ⟨_, p₀, _, hnorm⟩ := cor_ab_const_backCurve (m := k + 2) (by omega) hunit hgeo hy_all
      exact ⟨fun _ ↦ p₀, fun t ↦ deriv (fun u ↦ (v u : BikeSpace (k + 2 + 1))) t - p₀, hnorm⟩
  · push Not at hsing_all
    obtain ⟨N₀, hN₀⟩ := hsing_all
    let a₀ : ℝ := -(N₀ : ℝ) - 1
    let b₀ : ℝ := (N₀ : ℝ) + 1
    have ha₀b₀ : a₀ < b₀ := by dsimp only [a₀, b₀]; linarith [Nat.cast_nonneg (α := ℝ) N₀]
    have hb_loc : IsBicyclePathOn x v (Icc a₀ b₀) := by
      rw [isBicyclePathOn_iff]
      refine ⟨(hgeo_x.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).contDiffOn,
        (hgeo_v.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).contDiffOn, fun t ht ↦ ?_⟩
      have h := (isBicyclePath_iff.mp hunit_b).2.2 t
      rw [(hgeo_x.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc ha₀b₀ t ht),
        (hgeo_v.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc ha₀b₀ t ht)]
      exact h
    have hspd₀ : ∀ t ∈ Icc a₀ b₀, ‖derivWithin x (Icc a₀ b₀) t‖ = 1 := fun t ht ↦ by
      rw [(hgeo_x.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc ha₀b₀ t ht)]
      exact hunit_s t
    obtain ⟨p₀, r₀, hp₀r₀⟩ | hsing₀ := variational_dichotomy_on ha₀b₀ one_pos hgeo_x.contDiffOn
        hgeo_v.contDiffOn hb_loc hspd₀ (hgeo_crit a₀ b₀ ha₀b₀)
    · let p : ℝ → BikeSpace n := fun _ ↦ p₀ 0
      let r : ℝ → BikeSpace n := fun t ↦ deriv x t - p₀ 0
      refine ⟨p, r, ?_⟩
      rw [isNormalBikeHam_iff]
      refine ⟨hgeo_x.of_le (by simp), hgeo_v.of_le (by simp), contDiff_const,
        (ContDiff.deriv' (n := 1) hgeo_x).sub contDiff_const, fun t ↦ ?_⟩
      let N : ℕ := max N₀ (Nat.ceil |t|)
      let a : ℝ := -(N : ℝ) - 1
      let b : ℝ := (N : ℝ) + 1
      have hab : a < b := by dsimp only [a, b]; linarith [Nat.cast_nonneg (α := ℝ) N]
      have hN₀_le : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr (le_max_left _ _)
      have hsub : Icc a₀ b₀ ⊆ Icc a b := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hnsing_N : ¬ IsSingOn a b := by
        rintro ⟨⟨y₀, hy⟩, p', hp', hpv⟩
        exact hN₀ ⟨⟨y₀, fun s hs ↦ hy s (hsub hs)⟩, p', hp', fun s hs ↦ hpv s (hsub hs)⟩
      have hb_N : IsBicyclePathOn x v (Icc a b) := by
        rw [isBicyclePathOn_iff]
        refine ⟨(hgeo_x.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).contDiffOn,
          (hgeo_v.of_le (by simp : (1 : ℕ∞ω) ≤ 2)).contDiffOn, fun s hs ↦ ?_⟩
        have h := (isBicyclePath_iff.mp hunit_b).2.2 s
        rw [(hgeo_x.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hab s hs),
          (hgeo_v.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hab s hs)]
        exact h
      have hspd_N : ∀ s ∈ Icc a b, ‖derivWithin x (Icc a b) s‖ = 1 := fun s hs ↦ by
        rw [(hgeo_x.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc hab s hs)]
        exact hunit_s s
      obtain ⟨p_N, r_N, hpNrN⟩ | hsing_N := variational_dichotomy_on hab one_pos hgeo_x.contDiffOn
          hgeo_v.contDiffOn hb_N hspd_N (hgeo_crit a b hab)
      · have hpNrN_loc : IsNormalBikeHamOn x v₁ p_N r_N (Icc a₀ b₀) := by
          rw [isNormalBikeHamOn_iff] at hpNrN ⊢
          exact ⟨hpNrN.1.mono hsub, hpNrN.2.1.mono hsub, hpNrN.2.2.1.mono hsub,
            hpNrN.2.2.2.1.mono hsub, fun s hs ↦
              ⟨(hpNrN.2.2.2.2 s (hsub hs)).1, (hpNrN.2.2.2.2 s (hsub hs)).2.1,
               (hpNrN.2.2.2.2 s (hsub hs)).2.2.1.mono hsub,
               (hpNrN.2.2.2.2 s (hsub hs)).2.2.2.1.mono hsub,
               (hpNrN.2.2.2.2 s (hsub hs)).2.2.2.2.1.mono hsub,
               (hpNrN.2.2.2.2 s (hsub hs)).2.2.2.2.2.mono hsub⟩⟩
        have huniq := isNormalBikeHamOn_unique_of_not_singular ha₀b₀ hb_loc hN₀ hpNrN_loc hp₀r₀
        have h0_mem : (0 : ℝ) ∈ Icc a₀ b₀ := by
          dsimp only [a₀, b₀]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N₀]
        have hp_N_const : ∀ s ∈ Icc a b, p_N s = p₀ 0 := fun s hs ↦ by
          have hp_eq := isConst_of_derivWithin_eq_zero_Icc hab
            ((isNormalBikeHamOn_iff.mp hpNrN).2.2.1)
            (fun u hu ↦ ((isNormalBikeHamOn_iff.mp hpNrN).2.2.2.2 u hu).2.2.2.2.1.derivWithin
              (uniqueDiffOn_Icc hab u hu))
          exact (hp_eq s hs).trans ((hp_eq 0 (hsub h0_mem)).symm.trans (huniq.1 0 h0_mem))
        have hr_N_eq : ∀ s ∈ Icc a b, r_N s = r s := fun s hs ↦ by
          have hsum := ((isNormalBikeHamOn_iff.mp hpNrN).2.2.2.2 s hs).2.2.1.derivWithin
            (uniqueDiffOn_Icc hab s hs)
          rw [(hgeo_x.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc hab s hs), hp_N_const s hs] at hsum
          dsimp only [r]; exact eq_sub_of_add_eq' hsum.symm
        have ht_oo : t ∈ Ioo a b := by
          have hle : |t| ≤ N := (Nat.le_ceil |t|).trans (Nat.cast_le.mpr (le_max_right _ _))
          dsimp only [a, b]; constructor <;> linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]
        have ht_cc : t ∈ Icc a b := Ioo_subset_Icc_self ht_oo
        have hnhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds ht_oo.1 ht_oo.2
        have hpt := ((isNormalBikeHamOn_iff.mp hpNrN).2.2.2.2 t ht_cc)
        refine ⟨hpt.1, by rw [← hr_N_eq t ht_cc]; exact hpt.2.1, ?_, ?_,
          hasDerivAt_const t (p₀ 0), ?_⟩
        · have h := hpt.2.2.1.hasDerivAt hnhds
          rwa [hp_N_const t ht_cc, hr_N_eq t ht_cc] at h
        · have h := hpt.2.2.2.1.hasDerivAt hnhds
          rwa [hp_N_const t ht_cc, hr_N_eq t ht_cc] at h
        · have h := (hpt.2.2.2.2.2.hasDerivAt hnhds).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnhds fun s hs ↦ (hr_N_eq s hs).symm)
          rwa [hp_N_const t ht_cc, hr_N_eq t ht_cc] at h
      · exact absurd hsing_N hnsing_N
    · exact absurd hsing₀ hN₀

end

end Papers.arxiv_2208_11242
