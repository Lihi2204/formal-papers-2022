module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.FullSystemWeakIBP

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Distributional Conservation Laws and Dirac Representation (`arXiv:2209.00100`)

Distributional limit identities and Dirac concentration formula for the singular limit theorem
(`\label{th:diff}`, Section 3, lines 516--532 of `arXiv:2209.00100`):

## Main declarations

- `distributional_laws_of_limit`: establishes $\partial_t w_{\mathrm{lim}} = -\nu$,
  $u_{\varepsilon_{\psi(n)}} v_{\varepsilon_{\psi(n)}} \rightharpoonup \mu\,\nu$,
  $\partial_t v_{\mathrm{lim}} = -\mu\,\nu$, and the Dirac measure identity
  $\nu = (\ln v^0_{\mathrm{lim}}(x) - \ln v^0_{\mathrm{lim},-}(x))\,\delta(t - \tau(x))\,
  \mathbf{1}_{\{v^0_{\mathrm{lim}}(x) > \mu,\, \tau(x) < \infty\}}$ on
  $C^2_c((0, \infty) \times \mathbb{R})$.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`),
Section 3 (`Convergence as \varepsilon \to 0`, lines 516--532).

## Formalization notes

None.
-/

public section
namespace Papers.arxiv_2209_00100

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Interval NNReal Topology
noncomputable section

/-! ### Distributional conservation laws and Dirac representation for the singular limit -/

/-- **Distributional conservation laws and Dirac representation (`arXiv:2209.00100`,
Section 3 `Convergence as \varepsilon \to 0`, lines 516--532)**: given $L^1_{\mathrm{loc}}$
convergence $(w_n, v_n) \to (w_{\mathrm{lim}}, v_{\mathrm{lim}})$, local weak* convergence
$u_n \rightharpoonup \nu$, and the single-jump characterization across $\tau(x)$, establishes
$\partial_t w_{\mathrm{lim}} = -\nu$, $u_n v_n \rightharpoonup \mu\,\nu$,
$\partial_t v_{\mathrm{lim}} = -\mu\,\nu$, and the explicit Dirac formula on
$C^2_c((0, \infty) \times \mathbb{R})$. -/
lemma distributional_laws_of_limit {μ C₀ M₁ : ℝ} (hμ : 0 < μ) (hC₀ : 0 < C₀) (hM₁_nn : 0 ≤ M₁)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n ∧ ε n ≤ 1) (hε0 : Tendsto ε atTop (𝓝 0))
    {u₀ v₀ : ℕ → ℝ → ℝ} {u v : ℕ → ℝ → ℝ → ℝ}
    (hsol : ∀ n, IsClassicalFullSol (ε n) μ (u₀ n) (v₀ n) (u n) (v n))
    (hAssump : ∀ n, IsFullInitAssump (ε n) μ C₀ (u₀ n) (v₀ n))
    {v₀_lim : ℝ → ℝ}
    {w_lim v_lim : ℝ → ℝ → ℝ} (hw_meas : Measurable (Function.uncurry w_lim))
    (hw_bd : ∀ t x, -M₁ ≤ w_lim t x ∧ w_lim t x ≤ M₁)
    (hv_eq_exp : ∀ t x, v_lim t x = Real.exp (w_lim t x))
    (hw_L1_conv : ∀ T > 0, ∀ R > 0, Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |fullLogV (v n) t x - w_lim t x|) atTop (𝓝 0))
    (hv_L1_conv : ∀ T > 0, ∀ R > 0, Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R)..R,
      |v n t x - v_lim t x|) atTop (𝓝 0))
    {ν : Measure (ℝ × ℝ)}
    (hν_lim : TendstoLocalWeak (fun n ↦ spaceTimeDensityMeasure (u n)) ν)
    (hregime_le : ∀ᵐ x : ℝ, v₀_lim x ≤ μ →
      ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
        w_lim t x = Real.log (v₀_lim x) ∧ v_lim t x = v₀_lim x)
    (hregime_gt : ∀ᵐ x : ℝ, μ < v₀_lim x →
      (∀ t : ℝ, 0 < t → ENNReal.ofReal t < fullLimitJumpTime v₀_lim w_lim x →
        ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 t)),
          w_lim s x = Real.log (v₀_lim x) ∧ v_lim s x = v₀_lim x) ∧
      (∀ t : ℝ, fullLimitJumpTime v₀_lim w_lim x < ENNReal.ofReal t →
        ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (fullLimitJumpTime v₀_lim w_lim x).toReal t)),
          w_lim s x = branchNegOf μ (Real.log (v₀_lim x)) ∧
          v_lim s x = vBranchNegOf μ (v₀_lim x))) :
    let τ : ℝ → ℝ≥0∞ := fullLimitJumpTime v₀_lim w_lim
    ∀ (χ : ℝ → ℝ → ℝ),
      ContDiff ℝ 2 (Function.uncurry χ) →
      HasCompactSupport (Function.uncurry χ) →
      tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) →
      (-(∫ p : ℝ × ℝ, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
        -(∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
      Tendsto (fun n ↦ ∫ p : ℝ × ℝ, u n p.1 p.2 * v n p.1 p.2 * χ p.1 p.2)
        atTop (𝓝 (μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
      (-(∫ p : ℝ × ℝ, v_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
        -(μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) ∧
      (∀ R > 0, tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-R) R →
        ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν =
          ∫ x in (-R)..R,
            {x : ℝ | μ < v₀_lim x ∧ τ x < ⊤}.indicator
              (fun x ↦ (Real.log (v₀_lim x) - Real.log (vBranchNegOf μ (v₀_lim x))) *
                χ (τ x).toReal x) x) := by
  intro τ
  let B₀ : ℝ := Real.exp C₀ + μ * C₀ + 2 * C₀
  intro χ hχ_cd2 hχ_comp hχ_pos
  obtain ⟨T, R₀, hT, hR₀, hsub₀⟩ := exists_box_of_tsupport_subset_Ioi hχ_comp hχ_pos
  have hb₀ := test_boundary_vanish hsub₀
  have hχ_cont : Continuous (Function.uncurry χ) := hχ_cd2.continuous
  have hdχ_t_cont : Continuous (Function.uncurry fun t x ↦ deriv (fun s ↦ χ s x) t) :=
    deriv_t_cont_of_contDiff2 hχ_cd2
  have hd2χ_x_cont : Continuous (Function.uncurry fun t x ↦ deriv (deriv (χ t)) x) :=
    deriv_xx_cont_of_contDiff2 hχ_cd2
  obtain ⟨M_χ, hM_χ⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 T ×ˢ Icc (-R₀) R₀)).exists_bound_of_continuousOn hχ_cont.continuousOn
  obtain ⟨M_dt, hM_dt⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 T ×ˢ Icc (-R₀) R₀)).exists_bound_of_continuousOn hdχ_t_cont.continuousOn
  obtain ⟨M_dxx, hM_dxx⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc 0 T ×ˢ Icc (-R₀) R₀)).exists_bound_of_continuousOn hd2χ_x_cont.continuousOn
  -- Helper: equate global space-time integrals of χ-supported integrands to [0, T] × [-R₀, R₀]
  have h_glob_box : ∀ (F : ℝ → ℝ → ℝ),
      (∀ p : ℝ × ℝ, p ∉ Ioo 0 T ×ˢ Ioo (-R₀) R₀ → F p.1 p.2 = 0) →
      IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Ioc 0 T ×ˢ Ioc (-R₀) R₀) volume →
      (∫ p : ℝ × ℝ, F p.1 p.2) = ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, F t x := by
    intro F hF_out hF_int
    have hset : (∫ p : ℝ × ℝ, F p.1 p.2) =
        ∫ p in Ioc 0 T ×ˢ Ioc (-R₀) R₀, F p.1 p.2 := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ hF_out p fun hm ↦
        hp ⟨Ioo_subset_Ioc_self hm.1, Ioo_subset_Ioc_self hm.2⟩
    rw [Measure.volume_eq_prod] at hF_int
    rw [hset, Measure.volume_eq_prod, setIntegral_prod _ hF_int]
    simp only [intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)]
  -- Helper: spaceTimeDensityMeasure (u n) integral of χ equals box integral
  have hu_st_eq : ∀ n : ℕ,
      (∫ p : ℝ × ℝ, Function.uncurry χ p ∂(spaceTimeDensityMeasure (u n))) =
      ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * χ t x := by
    intro n
    rw [spaceTimeDensityMeasure_def]
    have hu_aemeas :
        AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (u n p.1 p.2))
          (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) :=
      (((hsol n).1.continuousOn_u.mono (prod_mono Ioi_subset_Ici_self Subset.rfl)).aemeasurable
        (measurableSet_Ioi.prod MeasurableSet.univ)).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul₀ hu_aemeas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have htoReal : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (ENNReal.ofReal (u n p.1 p.2)).toReal • Function.uncurry χ p =
        u n p.1 p.2 * χ p.1 p.2 := by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      have hunn : 0 ≤ u n t x :=
        ((hsol n).1.pos_u (hε n).1 (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1) t ht.le x).le
      simp [ENNReal.toReal_ofReal hunn, smul_eq_mul]
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) htoReal]
    have hset : (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), u n p.1 p.2 * χ p.1 p.2) =
        ∫ p in Ioc 0 T ×ˢ Ioc (-R₀) R₀, u n p.1 p.2 * χ p.1 p.2 := by
      have h1 : (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), u n p.1 p.2 * χ p.1 p.2) =
          ∫ p : ℝ × ℝ, u n p.1 p.2 * χ p.1 p.2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
          have hχ0 := (hb₀ p.1 p.2 fun hm ↦ hp ⟨hm.1.1, mem_univ _⟩).1
          simp [hχ0]
      have h2 : (∫ p in Ioc 0 T ×ˢ Ioc (-R₀) R₀, u n p.1 p.2 * χ p.1 p.2) =
          ∫ p : ℝ × ℝ, u n p.1 p.2 * χ p.1 p.2 :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ by
          have hχ0 := (hb₀ p.1 p.2 fun hm ↦
            hp ⟨Ioo_subset_Ioc_self hm.1, Ioo_subset_Ioc_self hm.2⟩).1
          simp [hχ0]
      exact h1.trans h2.symm
    have hint_box : IntegrableOn (fun p : ℝ × ℝ ↦ u n p.1 p.2 * χ p.1 p.2)
        (Ioc 0 T ×ˢ Ioc (-R₀) R₀) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (((hsol n).1.continuousOn_u.mono
        (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).mul
        hχ_cont.continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [hset, Measure.volume_eq_prod, setIntegral_prod _ hint_box]
    simp only [intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)]
  -- Convergence of ∫ χ d(spaceTimeDensityMeasure (u n)) → ∫ χ dν
  have hu_χ_lim : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * χ t x)
      atTop (𝓝 (∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) := by
    have hbd_χ : Bornology.IsBounded (range (Function.uncurry χ)) :=
      (hχ_comp.isCompact_range hχ_cont).isBounded
    exact (hν_lim (Function.uncurry χ) hχ_cont hbd_χ hχ_comp.isBounded).congr fun n ↦ hu_st_eq n
  -- Helper: L¹ convergence on [0, T] × [-R₀, R₀] implies convergence against bounded G
  have h_box_weighted_lim : ∀ (f_seq : ℕ → ℝ → ℝ → ℝ) (f_lim : ℝ → ℝ → ℝ) (M_f : ℝ),
      0 ≤ M_f →
      (∀ n, Measurable (Function.uncurry (f_seq n))) →
      Measurable (Function.uncurry f_lim) →
      (∀ n t x, |f_seq n t x| ≤ M_f) →
      (∀ t x, |f_lim t x| ≤ M_f) →
      Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, |f_seq n t x - f_lim t x|)
        atTop (𝓝 0) →
      ∀ (G : ℝ → ℝ → ℝ) (M_G : ℝ),
        Measurable (Function.uncurry G) →
        (∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-R₀) R₀, |G p.1 p.2| ≤ M_G) →
        Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, f_seq n t x * G t x)
          atTop (𝓝 (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, f_lim t x * G t x)) := by
    intro f_seq f_lim M_f hMf_nn hf_m hfl_m hf_bd hfl_bd hf_L1 G M_G hG_m hG_bd
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hf_L1.const_mul (|M_G| + 1))
    rw [Real.norm_eq_abs]
    have hG_nn : 0 ≤ |M_G| + 1 := by positivity
    have hbox_meas_lt : volume (Ioc (0 : ℝ) T ×ˢ Ioc (-R₀) R₀) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    have hprod_eq : (volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-R₀) R₀)) =
        volume.restrict (Ioc 0 T ×ˢ Ioc (-R₀) R₀) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hint_prod : ∀ (h : ℝ → ℝ → ℝ), Measurable (Function.uncurry h) →
        (∀ t x, |h t x| ≤ 2 * M_f) →
        Integrable (fun p : ℝ × ℝ ↦ h p.1 p.2 * G p.1 p.2)
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R₀) R₀))) := by
      intro h hm hbd
      rw [hprod_eq]
      exact IntegrableOn.of_bound hbox_meas_lt
        (hm.mul hG_m).aestronglyMeasurable (2 * M_f * (|M_G| + 1))
        (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hg := hG_bd p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
          exact mul_le_mul (hbd p.1 p.2) (by linarith [le_abs_self M_G]) (abs_nonneg _)
            (by positivity))
    have hint_t : ∀ (h : ℝ → ℝ → ℝ), Measurable (Function.uncurry h) →
        (∀ t x, |h t x| ≤ 2 * M_f) →
        IntervalIntegrable (fun t ↦ ∫ x in (-R₀)..R₀, h t x * G t x) volume 0 T := by
      intro h hm hbd
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact (Integrable.integral_prod_left (hint_prod h hm hbd)).congr
        (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)).symm)
    have hint_x : ∀ (h : ℝ → ℝ → ℝ), Measurable (Function.uncurry h) →
        (∀ t x, |h t x| ≤ 2 * M_f) → ∀ t ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun x ↦ h t x * G t x) volume (-R₀) R₀ := by
      intro h hm hbd t ht
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      exact IntegrableOn.of_bound measure_Ioc_lt_top
        ((hm.comp (measurable_const.prodMk measurable_id)).mul
          (hG_m.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (2 * M_f * (|M_G| + 1))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          have hg := hG_bd (t, x) ⟨ht, Ioc_subset_Icc_self hx⟩
          exact mul_le_mul (hbd t x) (by linarith [le_abs_self M_G]) (abs_nonneg _)
            (by positivity))
    have hd_meas : Measurable (Function.uncurry fun t x ↦ f_seq n t x - f_lim t x) :=
      (hf_m n).sub hfl_m
    have hd_bd : ∀ t x, |f_seq n t x - f_lim t x| ≤ 2 * M_f := fun t x ↦ by
      linarith [abs_sub (f_seq n t x) (f_lim t x), hf_bd n t x, hfl_bd t x]
    have hdiff_eq : (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, f_seq n t x * G t x) -
        (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, f_lim t x * G t x) =
        ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, (f_seq n t x - f_lim t x) * G t x := by
      rw [← intervalIntegral.integral_sub
        (hint_t (f_seq n) (hf_m n) fun t x ↦ by linarith [hf_bd n t x])
        (hint_t f_lim hfl_m fun t x ↦ by linarith [hfl_bd t x])]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      rw [← intervalIntegral.integral_sub
        (hint_x (f_seq n) (hf_m n) (fun t x ↦ by linarith [hf_bd n t x]) t ht)
        (hint_x f_lim hfl_m (fun t x ↦ by linarith [hfl_bd t x]) t ht)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    have habs_int_t : IntervalIntegrable
        (fun t ↦ ∫ x in (-R₀)..R₀, |(f_seq n t x - f_lim t x) * G t x|) volume 0 T := by
      have hp := (hint_prod (fun t x ↦ f_seq n t x - f_lim t x) hd_meas hd_bd).norm
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact (Integrable.integral_prod_left hp).congr
        (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)).symm)
    have hL1_int_t : IntervalIntegrable
        (fun t ↦ (|M_G| + 1) * ∫ x in (-R₀)..R₀, |f_seq n t x - f_lim t x|) volume 0 T := by
      have hp : Integrable (fun p : ℝ × ℝ ↦ |f_seq n p.1 p.2 - f_lim p.1 p.2|)
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R₀) R₀))) := by
        rw [hprod_eq]
        exact IntegrableOn.of_bound hbox_meas_lt
          (continuous_abs.measurable.comp hd_meas).aestronglyMeasurable (2 * M_f)
          (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hd_bd p.1 p.2)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact ((Integrable.integral_prod_left hp).congr
        (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)).symm)
        ).const_mul (|M_G| + 1)
    rw [hdiff_eq]
    calc |(∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, (f_seq n t x - f_lim t x) * G t x)|
        ≤ ∫ t in (0 : ℝ)..T, |(∫ x in (-R₀)..R₀, (f_seq n t x - f_lim t x) * G t x)| :=
          intervalIntegral.abs_integral_le_integral_abs hT.le
      _ ≤ ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, |(f_seq n t x - f_lim t x) * G t x| :=
          intervalIntegral.integral_mono_on (μ := volume) hT.le
            ((hint_t (fun t x ↦ f_seq n t x - f_lim t x) hd_meas hd_bd).abs) habs_int_t
            fun t _ ↦ intervalIntegral.abs_integral_le_integral_abs (by linarith)
      _ ≤ ∫ t in (0 : ℝ)..T, (|M_G| + 1) * ∫ x in (-R₀)..R₀, |f_seq n t x - f_lim t x| := by
          refine intervalIntegral.integral_mono_on (μ := volume) hT.le habs_int_t hL1_int_t
            fun t ht ↦ ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R₀ ≤ R₀)
            ((hint_x (fun t x ↦ f_seq n t x - f_lim t x) hd_meas hd_bd t ht).abs)
            (by
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
              exact (IntegrableOn.of_bound measure_Ioc_lt_top
                (continuous_abs.measurable.comp
                  (hd_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
                (2 * M_f) (ae_of_all _ fun x ↦ by
                  change ‖|f_seq n t x - f_lim t x|‖ ≤ 2 * M_f
                  rw [Real.norm_eq_abs, abs_abs]
                  exact hd_bd t x)).const_mul _)
            fun x hx ↦ ?_
          rw [abs_mul]
          have hg := hG_bd (t, x) ⟨ht, hx⟩
          dsimp only at hg
          have hMg_le : |G t x| ≤ |M_G| + 1 := hg.trans (by linarith [le_abs_self M_G])
          rw [mul_comm (|M_G| + 1)]
          exact mul_le_mul_of_nonneg_left hMg_le (abs_nonneg _)
      _ = (|M_G| + 1) * ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, |f_seq n t x - f_lim t x| :=
          intervalIntegral.integral_const_mul _ _
  have hM_dt_bd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-R₀) R₀,
      |deriv (fun s ↦ χ s p.2) p.1| ≤ M_dt := fun p hp ↦ by
    have h1 := hM_dt p hp; rwa [Real.norm_eq_abs] at h1
  have hbox_meas_lt₀ : volume (Ioc (0 : ℝ) T ×ˢ Ioc (-R₀) R₀) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  -- 1. ∂_t w_lim = -ν
  have hlaw1 : -(∫ p : ℝ × ℝ, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
      -(∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν) := by
    have hw_box_eq : (∫ p : ℝ × ℝ, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
        ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, w_lim t x * deriv (fun s ↦ χ s x) t :=
      h_glob_box (fun t x ↦ w_lim t x * deriv (fun s ↦ χ s x) t)
        (fun p hp ↦ by rw [(hb₀ p.1 p.2 hp).2.1, mul_zero])
        (IntegrableOn.of_bound hbox_meas_lt₀
          (hw_meas.mul hdχ_t_cont.measurable).aestronglyMeasurable (M₁ * (|M_dt| + 1))
          (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            have hd := hM_dt_bd p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
            exact mul_le_mul (abs_le.mpr (hw_bd p.1 p.2)) (by linarith [le_abs_self M_dt])
              (abs_nonneg _) hM₁_nn))
    let w_tr : ℕ → ℝ → ℝ → ℝ := fun n t x ↦ if 0 ≤ t then fullLogV (v n) t x else 0
    have hw_tr_meas : ∀ n, Measurable (Function.uncurry (w_tr n)) := by
      intro n
      let g_ext : ℝ × ℝ → ℝ := fun p ↦ fullLogV (v n) (max p.1 0) p.2
      have hg_cont : Continuous g_ext := by
        have hv_c : ContinuousOn (Function.uncurry (v n)) (Ici 0 ×ˢ univ) :=
          (hsol n).1.continuousOn_v
        have hv_p : ∀ p ∈ Ici (0 : ℝ) ×ˢ (univ : Set ℝ), 0 < v n p.1 p.2 :=
          fun p hp ↦ (hsol n).1.v_pos (hAssump n).2.2.2.2.2.2.2.2.1 p.1 hp.1 p.2
        exact (hv_c.log fun p hp ↦ (hv_p p hp).ne').comp_continuous
          ((continuous_fst.max continuous_const).prodMk continuous_snd)
          fun p ↦ ⟨le_max_right _ _, mem_univ _⟩
      have heq_ite : Function.uncurry (w_tr n) =
          (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator g_ext := by
        ext ⟨t, x⟩
        by_cases ht : 0 ≤ t <;> simp [w_tr, g_ext, ht]
      rw [heq_ite]
      exact hg_cont.measurable.indicator (measurableSet_Ici.prod MeasurableSet.univ)
    have hw_tr_bd : ∀ n t x, |w_tr n t x| ≤ max M₁ C₀ + ((B₀ + 1) / μ) := by
      intro n t x
      dsimp only [w_tr]
      split_ifs with ht
      · have hlo := ((hsol n).fullLogV_lower_bound (hε n).2 (hAssump n) t ht x).1
        have hhi := ((hsol n).1.fullLogV_le_branchPosOf (hε n).1 hμ
          (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1.le)
          (hAssump n).2.2.2.2.2.2.2.2.1 ht x).1
        have hw₀_le : Real.log (v₀ n x) ≤ C₀ := by
          have habs : |Real.log (v₀ n x)| ≤ C₀ := by
            linarith [(hAssump n).2.2.2.2.2.2.2.2.2.2.2.2.2 x,
              abs_nonneg (deriv (fun y ↦ Real.log (v₀ n y)) x)]
          exact (abs_le.mp habs).2
        have hB_nn : 0 ≤ (B₀ + 1) / μ := by dsimp only [B₀]; positivity
        rw [abs_le]
        refine ⟨?_, hhi.trans (hw₀_le.trans (by linarith [le_max_right M₁ C₀]))⟩
        have h1 : C₀ ≤ max M₁ C₀ + (B₀ + 1) / μ := by linarith [le_max_right M₁ C₀]
        have h2 : (Real.exp C₀ + μ * C₀ + 2 * C₀ + 1) / μ ≤ max M₁ C₀ + (B₀ + 1) / μ := by
          change (B₀ + 1) / μ ≤ max M₁ C₀ + (B₀ + 1) / μ
          linarith [hM₁_nn, le_max_left M₁ C₀]
        exact (neg_le_neg (max_le h1 h2)).trans hlo
      · have : 0 ≤ max M₁ C₀ + ((B₀ + 1) / μ) := by
          have : 0 ≤ max M₁ C₀ := hM₁_nn.trans (le_max_left _ _)
          dsimp only [B₀]; positivity
        simpa [abs_zero] using this
    have hw_tr_L1 : Tendsto
        (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, |w_tr n t x - w_lim t x|)
        atTop (𝓝 0) := by
      refine (hw_L1_conv T hT R₀ hR₀).congr fun n ↦ ?_
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [w_tr, ht.1]
    let M_bnd : ℝ := max M₁ C₀ + (B₀ + 1) / μ
    have hM_bnd_nn : 0 ≤ M_bnd := by
      have : 0 ≤ max M₁ C₀ := hM₁_nn.trans (le_max_left _ _)
      dsimp only [M_bnd, B₀]; positivity
    have hw_lim_bd' : ∀ t x, |w_lim t x| ≤ M_bnd := fun t x ↦
      (abs_le.mpr (hw_bd t x)).trans (by
        have h1 : 0 ≤ (B₀ + 1) / μ := by dsimp only [B₀]; positivity
        dsimp only [M_bnd]; linarith [le_max_left M₁ C₀])
    have hw_lim_int := (h_box_weighted_lim w_tr w_lim M_bnd hM_bnd_nn hw_tr_meas hw_meas
      hw_tr_bd hw_lim_bd' hw_tr_L1
      (fun t x ↦ deriv (fun s ↦ χ s x) t) M_dt hdχ_t_cont.measurable hM_dt_bd).neg
    have hibp_eq : (fun n ↦ -(∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
          w_tr n t x * deriv (fun s ↦ χ s x) t)) =
        fun n ↦ -(∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * χ t x) := by
      ext n
      have hcongr_tr : (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
          w_tr n t x * deriv (fun s ↦ χ s x) t) =
          ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
            fullLogV (v n) t x * deriv (fun s ↦ χ s x) t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp [w_tr, ht.1]
      rw [hcongr_tr]
      exact classical_logV_ibp_t (hsol n)
        (hAssump n).2.2.2.2.2.2.2.2.1 hχ_cd2 hT hR₀ hsub₀
    rw [hw_box_eq]
    exact tendsto_nhds_unique hw_lim_int (hibp_eq ▸ hu_χ_lim.neg)
  -- 2. u_{ψ n} v_{ψ n} ⇀ μ ν
  have huv_box_lim : Tendsto
      (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * v n t x * χ t x)
      atTop (𝓝 (μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) := by
    have hid : ∀ n,
        (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * v n t x * χ t x) =
        μ * (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * χ t x) -
        ε n * (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * deriv (fun s ↦ χ s x) t) -
        (ε n) ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
          u n t x * deriv (deriv (χ t)) x) := fun n ↦
      classical_uv_identity (hε n).1 (hsol n) hχ_cd2 hT hR₀ hsub₀
    have hu_mass_bd : ∀ n,
        (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x) ≤
          2 * R₀ * (C₀ + max C₀ ((B₀ + 1) / μ)) := by
      intro n
      have hprod_eq : (volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (-R₀) R₀)) =
          volume.restrict (Ioc 0 T ×ˢ Ioc (-R₀) R₀) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      have h_int2 : Integrable (Function.uncurry (u n))
          ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R₀) R₀))) := by
        rw [hprod_eq]
        exact ((hsol n).1.continuousOn_u.mono
          (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [intervalIntegral.integral_of_le hT.le]
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)]
      rw [integral_integral_swap h_int2]
      have hslice : ∀ x ∈ Ioc (-R₀) R₀,
          (∫ t in Ioc 0 T, u n t x) ≤ C₀ + max C₀ ((B₀ + 1) / μ) := by
        intro x _
        rw [← intervalIntegral.integral_of_le hT.le]
        exact (hsol n).integral_u_time_le (hε n).2 (hAssump n) hT.le x
      have hint_x : IntegrableOn (fun x ↦ ∫ t in Ioc 0 T, u n t x) (Ioc (-R₀) R₀) volume :=
        Integrable.integral_prod_right h_int2
      calc (∫ x in Ioc (-R₀) R₀, ∫ t in Ioc 0 T, u n t x)
          ≤ ∫ _ in Ioc (-R₀) R₀, (C₀ + max C₀ ((B₀ + 1) / μ)) :=
            setIntegral_mono_on hint_x (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc hslice
        _ = 2 * R₀ * (C₀ + max C₀ ((B₀ + 1) / μ)) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
            ring
    let C_m : ℝ := 2 * R₀ * (C₀ + max C₀ ((B₀ + 1) / μ))
    have hC_m_nn : 0 ≤ C_m := by dsimp only [C_m, B₀]; positivity
    have hrem1 : Tendsto (fun n ↦ ε n *
        (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * deriv (fun s ↦ χ s x) t))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using hε0.const_mul (C_m * (|M_dt| + 1)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hε n).1, mul_comm (ε n)]
      refine mul_le_mul_of_nonneg_right ?_ (hε n).1.le
      have h1 : |(∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
          u n t x * deriv (fun s ↦ χ s x) t)| ≤
          ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * (|M_dt| + 1) := by
        have hint_t_abs : IntervalIntegrable
            (fun t ↦ |∫ x in (-R₀)..R₀, u n t x * deriv (fun s ↦ χ s x) t|) volume 0 T := by
          have h2 : IntegrableOn
              (fun p : ℝ × ℝ ↦ u n p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1)
              (Ioc 0 T ×ˢ Ioc (-R₀) R₀) volume :=
            ((((hsol n).1.continuousOn_u.mono
              (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).mul
              hdχ_t_cont.continuousOn).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
          exact ((Integrable.integral_prod_left h2).congr
            (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)).symm)
            ).norm
        have hbd_t : IntervalIntegrable
            (fun t ↦ ∫ x in (-R₀)..R₀, u n t x * (|M_dt| + 1)) volume 0 T := by
          have h2 : IntegrableOn
              (fun p : ℝ × ℝ ↦ u n p.1 p.2 * (|M_dt| + 1))
              (Ioc 0 T ×ˢ Ioc (-R₀) R₀) volume :=
            (((hsol n).1.continuousOn_u.mono
              (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).mul
              continuousOn_const).integrableOn_compact
              (isCompact_Icc.prod isCompact_Icc) |>.mono_set
              (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
          exact (Integrable.integral_prod_left h2).congr
            (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)).symm)
        refine (intervalIntegral.abs_integral_le_integral_abs hT.le).trans ?_
        refine intervalIntegral.integral_mono_on (μ := volume) hT.le
          hint_t_abs hbd_t fun t ht ↦ ?_
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
        refine intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R₀ ≤ R₀)
          ((((hsol n).1.continuousOn_u.comp (continuous_const.prodMk continuous_id).continuousOn
            (s := Icc (-R₀) R₀) fun x hx ↦ ⟨ht.1, mem_univ x⟩).mul
            (hdχ_t_cont.comp
              (continuous_const.prodMk continuous_id)).continuousOn).abs.intervalIntegrable_of_Icc
            (by linarith))
          ((((hsol n).1.continuousOn_u.comp (continuous_const.prodMk continuous_id).continuousOn
            (s := Icc (-R₀) R₀) fun x hx ↦ ⟨ht.1, mem_univ x⟩).mul
            continuousOn_const).intervalIntegrable_of_Icc (by linarith))
          fun x hx ↦ ?_
        rw [abs_mul, abs_of_nonneg ((hsol n).1.pos_u (hε n).1
          (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1) t ht.1 x).le]
        exact mul_le_mul_of_nonneg_left (by linarith [hM_dt_bd (t, x) ⟨ht, hx⟩, le_abs_self M_dt])
          ((hsol n).1.pos_u (hε n).1
            (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1) t ht.1 x).le
      have h2 : (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * (|M_dt| + 1)) =
          (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x) * (|M_dt| + 1) := by
        simp_rw [intervalIntegral.integral_mul_const]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hu_mass_bd n) (by positivity))
    have hrem2 : Tendsto (fun n ↦ (ε n) ^ 2 *
        (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * deriv (deriv (χ t)) x))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (hε0.pow 2).const_mul (C_m * (|M_dxx| + 1)))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos (hε n).1),
        mul_comm ((ε n) ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hM_dxx_bd : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (-R₀) R₀,
          |deriv (deriv (χ p.1)) p.2| ≤ M_dxx := fun p hp ↦ by
        have h1 := hM_dxx p hp; rwa [Real.norm_eq_abs] at h1
      have hbd_t : IntervalIntegrable
          (fun t ↦ ∫ x in (-R₀)..R₀, u n t x * (|M_dxx| + 1)) volume 0 T := by
        have h2 : IntegrableOn
            (fun p : ℝ × ℝ ↦ u n p.1 p.2 * (|M_dxx| + 1))
            (Ioc 0 T ×ˢ Ioc (-R₀) R₀) volume :=
          (((hsol n).1.continuousOn_u.mono
            (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).mul
            continuousOn_const).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc) |>.mono_set
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        exact (Integrable.integral_prod_left h2).congr
          (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)).symm)
      have h1 : |(∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
          u n t x * deriv (deriv (χ t)) x)| ≤
          ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * (|M_dxx| + 1) := by
        refine (intervalIntegral.abs_integral_le_integral_abs hT.le).trans ?_
        refine intervalIntegral.integral_mono_on (μ := volume) hT.le
          (by
            have h2 : IntegrableOn
                (fun p : ℝ × ℝ ↦ u n p.1 p.2 * deriv (deriv (χ p.1)) p.2)
                (Ioc 0 T ×ˢ Ioc (-R₀) R₀) volume :=
              ((((hsol n).1.continuousOn_u.mono
                (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).mul
                hd2χ_x_cont.continuousOn).integrableOn_compact
                (isCompact_Icc.prod isCompact_Icc)).mono_set
                (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
            rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
            exact ((Integrable.integral_prod_left h2).congr
              (ae_of_all _ fun t ↦ (intervalIntegral.integral_of_le (by linarith : -R₀ ≤ R₀)).symm)
              ).norm)
          hbd_t fun t ht ↦ ?_
        refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
        refine intervalIntegral.integral_mono_on (μ := volume) (by linarith : -R₀ ≤ R₀)
          ((((hsol n).1.continuousOn_u.comp (continuous_const.prodMk continuous_id).continuousOn
            (s := Icc (-R₀) R₀) fun x hx ↦ ⟨ht.1, mem_univ x⟩).mul
            (hd2χ_x_cont.comp
              (continuous_const.prodMk continuous_id)).continuousOn).abs.intervalIntegrable_of_Icc
            (by linarith))
          ((((hsol n).1.continuousOn_u.comp (continuous_const.prodMk continuous_id).continuousOn
            (s := Icc (-R₀) R₀) fun x hx ↦ ⟨ht.1, mem_univ x⟩).mul
            continuousOn_const).intervalIntegrable_of_Icc (by linarith))
          fun x hx ↦ ?_
        rw [abs_mul, abs_of_nonneg ((hsol n).1.pos_u (hε n).1
          (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1) t ht.1 x).le]
        exact mul_le_mul_of_nonneg_left
          (by linarith [hM_dxx_bd (t, x) ⟨ht, hx⟩, le_abs_self M_dxx])
          ((hsol n).1.pos_u (hε n).1
            (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1) t ht.1 x).le
      have h2 : (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x * (|M_dxx| + 1)) =
          (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, u n t x) * (|M_dxx| + 1) := by
        simp_rw [intervalIntegral.integral_mul_const]
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (hu_mass_bd n) (by positivity))
    have htot := (((hu_χ_lim.const_mul μ).sub hrem1).sub hrem2)
    simp only [sub_zero] at htot
    exact htot.congr fun n ↦ (hid n).symm
  have hlaw2 : Tendsto (fun n ↦ ∫ p : ℝ × ℝ, u n p.1 p.2 * v n p.1 p.2 * χ p.1 p.2)
      atTop (𝓝 (μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν)) := by
    refine huv_box_lim.congr fun n ↦ ?_
    symm
    refine h_glob_box (fun t x ↦ u n t x * v n t x * χ t x)
      (fun p hp ↦ by rw [(hb₀ p.1 p.2 hp).1, mul_zero]) ?_
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ u n p.1 p.2 * v n p.1 p.2 * χ p.1 p.2)
        (Icc 0 T ×ˢ Icc (-R₀) R₀) :=
      (((hsol n).1.continuousOn_u.mono (Set.prod_mono Icc_subset_Ici_self (subset_univ _))).mul
        ((hsol n).1.continuousOn_v.mono
          (Set.prod_mono Icc_subset_Ici_self (subset_univ _)))).mul hχ_cont.continuousOn
    exact (ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) hc).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hv_meas : Measurable (Function.uncurry v_lim) := by
    have h1 : Function.uncurry v_lim = fun p : ℝ × ℝ ↦ Real.exp (Function.uncurry w_lim p) := by
      ext ⟨t, x⟩; exact hv_eq_exp t x
    rw [h1]; exact hw_meas.exp
  -- 3. ∂_t v_lim = -μ ν
  have hlaw3 : -(∫ p : ℝ × ℝ, v_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
      -(μ * ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν) := by
    have hv_box_eq : (∫ p : ℝ × ℝ, v_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
        ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, v_lim t x * deriv (fun s ↦ χ s x) t :=
      h_glob_box (fun t x ↦ v_lim t x * deriv (fun s ↦ χ s x) t)
        (fun p hp ↦ by rw [(hb₀ p.1 p.2 hp).2.1, mul_zero])
        (IntegrableOn.of_bound hbox_meas_lt₀
          (hv_meas.mul hdχ_t_cont.measurable).aestronglyMeasurable
          (Real.exp M₁ * (|M_dt| + 1))
          (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ by
            rw [Real.norm_eq_abs, abs_mul, hv_eq_exp, abs_of_pos (Real.exp_pos _)]
            have hd := hM_dt_bd p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
            exact mul_le_mul (Real.exp_le_exp.mpr (hw_bd p.1 p.2).2)
              (by linarith [le_abs_self M_dt]) (abs_nonneg _) (Real.exp_nonneg _)))
    let v_tr : ℕ → ℝ → ℝ → ℝ := fun n t x ↦ if 0 ≤ t then v n t x else 0
    have hv_tr_meas : ∀ n, Measurable (Function.uncurry (v_tr n)) := by
      intro n
      let g_ext : ℝ × ℝ → ℝ := fun p ↦ v n (max p.1 0) p.2
      have hg_cont : Continuous g_ext :=
        (hsol n).1.continuousOn_v.comp_continuous
          ((continuous_fst.max continuous_const).prodMk continuous_snd)
          fun p ↦ ⟨le_max_right _ _, mem_univ _⟩
      have heq_ite : Function.uncurry (v_tr n) =
          (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)).indicator g_ext := by
        ext ⟨t, x⟩
        by_cases ht : 0 ≤ t <;> simp [v_tr, g_ext, ht]
      rw [heq_ite]
      exact hg_cont.measurable.indicator (measurableSet_Ici.prod MeasurableSet.univ)
    have hv_tr_bd : ∀ n t x, |v_tr n t x| ≤ Real.exp (max M₁ C₀) := by
      intro n t x
      dsimp only [v_tr]
      split_ifs with ht
      · have hv_p := (hsol n).1.v_pos (hAssump n).2.2.2.2.2.2.2.2.1 t ht x
        have hhi := ((hsol n).1.fullLogV_le_branchPosOf (hε n).1 hμ
          (fun z ↦ ((hAssump n).2.2.2.2.2.1 z).1.le)
          (hAssump n).2.2.2.2.2.2.2.2.1 ht x).1
        have hw₀_le : Real.log (v₀ n x) ≤ C₀ := by
          have habs : |Real.log (v₀ n x)| ≤ C₀ := by
            linarith [(hAssump n).2.2.2.2.2.2.2.2.2.2.2.2.2 x,
              abs_nonneg (deriv (fun y ↦ Real.log (v₀ n y)) x)]
          exact (abs_le.mp habs).2
        rw [abs_of_pos hv_p, ← Real.exp_log hv_p]
        exact Real.exp_le_exp.mpr (hhi.trans (hw₀_le.trans (le_max_right M₁ C₀)))
      · simp [Real.exp_nonneg]
    have hv_lim_bd_exp : ∀ t x, |v_lim t x| ≤ Real.exp (max M₁ C₀) := fun t x ↦ by
      rw [hv_eq_exp, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((hw_bd t x).2.trans (le_max_left M₁ C₀))
    have hv_tr_L1 : Tendsto
        (fun n ↦ ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, |v_tr n t x - v_lim t x|)
        atTop (𝓝 0) := by
      refine (hv_L1_conv T hT R₀ hR₀).congr fun n ↦ ?_
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT.le] at ht
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [v_tr, ht.1]
    have hv_lim_int := (h_box_weighted_lim v_tr v_lim (Real.exp (max M₁ C₀)) (Real.exp_nonneg _)
      hv_tr_meas hv_meas hv_tr_bd hv_lim_bd_exp hv_tr_L1
      (fun t x ↦ deriv (fun s ↦ χ s x) t) M_dt hdχ_t_cont.measurable hM_dt_bd).neg
    have hibp_eq : (fun n ↦ -(∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
          v_tr n t x * deriv (fun s ↦ χ s x) t)) =
        fun n ↦ -(∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
          u n t x * v n t x * χ t x) := by
      ext n
      have hcongr_tr : (∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀,
          v_tr n t x * deriv (fun s ↦ χ s x) t) =
          ∫ t in (0 : ℝ)..T, ∫ x in (-R₀)..R₀, v n t x * deriv (fun s ↦ χ s x) t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hT.le] at ht
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp [v_tr, ht.1]
      rw [hcongr_tr]
      exact classical_v_ibp_t (hsol n) hχ_cd2 hT hR₀ hsub₀
    rw [hv_box_eq]
    exact tendsto_nhds_unique hv_lim_int (hibp_eq ▸ huv_box_lim.neg)
  -- 4. Dirac representation of ν
  have hlaw4 : ∀ R > 0, tsupport (Function.uncurry χ) ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-R) R →
      ∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν =
        ∫ x in (-R)..R,
          {x : ℝ | μ < v₀_lim x ∧ τ x < ⊤}.indicator
            (fun x ↦ (Real.log (v₀_lim x) - Real.log (vBranchNegOf μ (v₀_lim x))) *
              χ (τ x).toReal x) x := by
    intro R hR hsub_R
    have hsub_TR : tsupport (Function.uncurry χ) ⊆ Ioo 0 T ×ˢ Ioo (-R) R :=
      fun p hp ↦ ⟨(hsub₀ hp).1, (hsub_R hp).2⟩
    have hb_TR := test_boundary_vanish hsub_TR
    have h_int2 : Integrable (Function.uncurry fun t x ↦ w_lim t x * deriv (fun s ↦ χ s x) t)
        ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R))) := by
      have hprod_eq : (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R)) =
          volume.restrict (Ioc 0 T ×ˢ Ioc (-R) R) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      rw [hprod_eq]
      obtain ⟨M_dtR, hM_dtR⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (Icc 0 T ×ˢ Icc (-R) R)).exists_bound_of_continuousOn hdχ_t_cont.continuousOn
      exact IntegrableOn.of_bound
        (by
          rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top (measure_Ioc_lt_top (a := 0) (b := T))
            (measure_Ioc_lt_top (a := -R) (b := R)))
        (hw_meas.mul hdχ_t_cont.measurable).aestronglyMeasurable
        (M₁ * (|M_dtR| + 1))
        (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ by
          dsimp only [Function.uncurry]
          rw [Real.norm_eq_abs, abs_mul]
          have hd := hM_dtR p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩
          rw [Real.norm_eq_abs, Function.uncurry_apply_pair] at hd
          exact mul_le_mul (abs_le.mpr (hw_bd p.1 p.2))
            (by linarith [le_abs_self M_dtR]) (abs_nonneg _) hM₁_nn)
    have hν_eq_fub : (∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν) =
        ∫ x in (-R)..R, ∫ t in (0 : ℝ)..T, w_lim t x * deriv (fun s ↦ χ s x) t := by
      have h1 : (∫ p : ℝ × ℝ, Function.uncurry χ p ∂ν) =
          ∫ p : ℝ × ℝ, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1 := by linarith [hlaw1]
      have h2 : (∫ p : ℝ × ℝ, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) =
          ∫ p in Ioc 0 T ×ˢ Ioc (-R) R, w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1 := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_
        rw [(hb_TR p.1 p.2 fun hm ↦
          hp ⟨Ioo_subset_Ioc_self hm.1, Ioo_subset_Ioc_self hm.2⟩).2.1, mul_zero]
      have hprod_eq : (volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc (-R) R)) =
          volume.restrict (Ioc 0 T ×ˢ Ioc (-R) R) := by
        rw [Measure.volume_eq_prod, Measure.prod_restrict]
      have hswap := integral_integral_swap h_int2
      rw [h1, h2, ← hprod_eq,
        integral_prod (fun p : ℝ × ℝ ↦ w_lim p.1 p.2 * deriv (fun s ↦ χ s p.2) p.1) h_int2,
        hswap, intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [← intervalIntegral.integral_of_le hT.le]
    rw [hν_eq_fub]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le (by linarith : -R ≤ R)]
    have hae_x : ∀ᵐ x ∂(volume.restrict (Ioc (-R) R)),
        (v₀_lim x ≤ μ → ∀ᵐ t : ℝ ∂(volume.restrict (Ioi 0)),
          w_lim t x = Real.log (v₀_lim x) ∧ v_lim t x = v₀_lim x) ∧
        (μ < v₀_lim x →
          (∀ t : ℝ, 0 < t → ENNReal.ofReal t < τ x →
            ∀ᵐ s : ℝ ∂(volume.restrict (Ioo 0 t)),
              w_lim s x = Real.log (v₀_lim x) ∧ v_lim s x = v₀_lim x) ∧
          (∀ t : ℝ, τ x < ENNReal.ofReal t →
            ∀ᵐ s : ℝ ∂(volume.restrict (Ioo (τ x).toReal t)),
              w_lim s x = branchNegOf μ (Real.log (v₀_lim x)) ∧
              v_lim s x = vBranchNegOf μ (v₀_lim x))) :=
      ae_mono Measure.restrict_le_self (hregime_le.and hregime_gt)
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_x
    filter_upwards [hae_x] with x hx_mem_imp hx_mem
    obtain ⟨hx_le, hx_gt⟩ := hx_mem_imp hx_mem
    have hconst_zero : ∀ c : ℝ,
        (∫ t in (0 : ℝ)..T, c * deriv (fun s ↦ χ s x) t) = 0 := by
      intro c
      rw [intervalIntegral.integral_const_mul]
      have hχ_c1 : ContDiff ℝ 1 (fun t ↦ χ t x) :=
        (hχ_cd2.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
      have hftc := intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ (hχ_c1.differentiable one_ne_zero).differentiableAt)
        ((hχ_c1.continuous_deriv le_rfl).intervalIntegrable 0 T)
      rw [hftc, (hb_TR 0 x fun hm ↦ lt_irrefl 0 hm.1.1).1,
        (hb_TR T x fun hm ↦ lt_irrefl T hm.1.2).1, sub_self, mul_zero]
    by_cases hv_le : v₀_lim x ≤ μ
    · have hnot : x ∉ {x : ℝ | μ < v₀_lim x ∧ τ x < ⊤} :=
        fun hm ↦ not_lt.mpr hv_le hm.1
      rw [Set.indicator_of_notMem hnot]
      have hae_ioo : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
          w_lim t x * deriv (fun s ↦ χ s x) t =
            Real.log (v₀_lim x) * deriv (fun s ↦ χ s x) t := by
        filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
          (hx_le hv_le)] with t ht
        rw [ht.1]
      have hcongr : (∫ t in (0 : ℝ)..T, w_lim t x * deriv (fun s ↦ χ s x) t) =
          ∫ t in (0 : ℝ)..T, Real.log (v₀_lim x) * deriv (fun s ↦ χ s x) t :=
        intervalIntegral.integral_congr_ae
          (by rw [Set.uIoc_of_le hT.le]; exact (ae_restrict_iff' measurableSet_Ioc).mp hae_ioo)
      rw [hcongr, hconst_zero]
    · have hv_gt : μ < v₀_lim x := lt_of_not_ge hv_le
      by_cases hτ_top : τ x = ⊤
      · have hnot : x ∉ {x : ℝ | μ < v₀_lim x ∧ τ x < ⊤} :=
          fun hm ↦ lt_irrefl ⊤ (hτ_top ▸ hm.2)
        rw [Set.indicator_of_notMem hnot]
        have hae_ioo : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
            w_lim t x * deriv (fun s ↦ χ s x) t =
              Real.log (v₀_lim x) * deriv (fun s ↦ χ s x) t := by
          have h1 := ((hx_gt hv_gt).1 T hT (hτ_top.symm ▸ ENNReal.ofReal_lt_top))
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h1
          filter_upwards [h1] with t ht
          rw [ht.1]
        have hcongr : (∫ t in (0 : ℝ)..T, w_lim t x * deriv (fun s ↦ χ s x) t) =
            ∫ t in (0 : ℝ)..T, Real.log (v₀_lim x) * deriv (fun s ↦ χ s x) t :=
          intervalIntegral.integral_congr_ae
            (by rw [Set.uIoc_of_le hT.le]; exact (ae_restrict_iff' measurableSet_Ioc).mp hae_ioo)
        rw [hcongr, hconst_zero]
      · have hτ_lt_top : τ x < ⊤ := lt_top_iff_ne_top.mpr hτ_top
        rw [Set.indicator_of_mem (s := {x : ℝ | μ < v₀_lim x ∧ τ x < ⊤}) ⟨hv_gt, hτ_lt_top⟩,
          vBranchNegOf_def, Real.log_exp]
        have hw_sl_meas : Measurable (fun t ↦ w_lim t x) :=
          hw_meas.comp (measurable_id.prodMk measurable_const)
        have hχ_c1 : ContDiff ℝ 1 (fun t ↦ χ t x) :=
          (hχ_cd2.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
        have hχ_out : ∀ t, t ∉ Ioo 0 T → χ t x = 0 := fun t ht ↦ (hb_TR t x fun hm ↦ ht hm.1).1
        have hw_le_T : ENNReal.ofReal T ≤ τ x →
            ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), w_lim t x = Real.log (v₀_lim x) := by
          intro hle
          let seq : ℕ → ℝ := fun k ↦ T - T / ((k : ℝ) + 2)
          have hunion : Ioo (0 : ℝ) T = ⋃ k : ℕ, Ioo 0 (seq k) := by
            ext t
            simp only [mem_Ioo, mem_iUnion]
            refine ⟨fun ⟨ht0, htT⟩ ↦ ?_, fun ⟨k, hk0, hk_lt⟩ ↦ ⟨hk0, ?_⟩⟩
            · obtain ⟨k, hk⟩ := exists_nat_gt (T / (T - t))
              refine ⟨k, ht0, ?_⟩
              have hdiv : T / ((k : ℝ) + 2) < T - t := by
                rw [div_lt_iff₀ (by positivity)]
                have h1 := (div_lt_iff₀ (sub_pos.mpr htT)).mp hk
                nlinarith
              dsimp only [seq]; linarith
            · have hpos : 0 < T / ((k : ℝ) + 2) := by positivity
              dsimp only [seq] at hk_lt; linarith
          rw [hunion, ae_restrict_iUnion_iff]
          intro k
          have hseq_pos : 0 < seq k := by
            have hdiv : T / ((k : ℝ) + 2) < T := by rw [div_lt_iff₀ (by positivity)]; nlinarith
            dsimp only [seq]; linarith
          have hseq_lt : seq k < T := by
            have hpos : 0 < T / ((k : ℝ) + 2) := by positivity
            dsimp only [seq]; linarith
          have hlt_τ : ENNReal.ofReal (seq k) < τ x :=
            ((ENNReal.ofReal_lt_ofReal_iff hT).mpr hseq_lt).trans_le hle
          filter_upwards [(hx_gt hv_gt).1 (seq k) hseq_pos hlt_τ] with t ht
          exact ht.1
        have hw_lt_T : τ x < ENNReal.ofReal T →
            (∀ᵐ t ∂(volume.restrict (Ioo 0 (τ x).toReal)), w_lim t x = Real.log (v₀_lim x)) ∧
            (∀ᵐ t ∂(volume.restrict (Ioo (τ x).toReal T)),
              w_lim t x = branchNegOf μ (Real.log (v₀_lim x))) := by
          intro hlt
          refine ⟨?_, ?_⟩
          · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := τ x)) with h0 | hpos
            · rw [← h0, Ioo_self, Measure.restrict_empty]
              simp
            · have hlt_self : ENNReal.ofReal (τ x).toReal ≤ τ x := ENNReal.ofReal_toReal_le
              let seq : ℕ → ℝ := fun k ↦ (τ x).toReal - (τ x).toReal / ((k : ℝ) + 2)
              have hunion : Ioo (0 : ℝ) (τ x).toReal = ⋃ k : ℕ, Ioo 0 (seq k) := by
                ext t
                simp only [mem_Ioo, mem_iUnion]
                refine ⟨fun ⟨ht0, htT⟩ ↦ ?_, fun ⟨k, hk0, hk_lt⟩ ↦ ⟨hk0, ?_⟩⟩
                · obtain ⟨k, hk⟩ := exists_nat_gt ((τ x).toReal / ((τ x).toReal - t))
                  refine ⟨k, ht0, ?_⟩
                  have hdiv : (τ x).toReal / ((k : ℝ) + 2) < (τ x).toReal - t := by
                    rw [div_lt_iff₀ (by positivity)]
                    have h1 := (div_lt_iff₀ (sub_pos.mpr htT)).mp hk
                    nlinarith
                  dsimp only [seq]; linarith
                · have hpos' : 0 < (τ x).toReal / ((k : ℝ) + 2) := by positivity
                  dsimp only [seq] at hk_lt; linarith
              rw [hunion, ae_restrict_iUnion_iff]
              intro k
              have hseq_pos : 0 < seq k := by
                have hdiv : (τ x).toReal / ((k : ℝ) + 2) < (τ x).toReal := by
                  rw [div_lt_iff₀ (by positivity)]; nlinarith
                dsimp only [seq]; linarith
              have hseq_lt : seq k < (τ x).toReal := by
                have hpos' : 0 < (τ x).toReal / ((k : ℝ) + 2) := by positivity
                dsimp only [seq]; linarith
              have hlt_τ : ENNReal.ofReal (seq k) < τ x :=
                ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hseq_lt).trans_le hlt_self
              filter_upwards [(hx_gt hv_gt).1 (seq k) hseq_pos hlt_τ] with t ht
              exact ht.1
          · filter_upwards [(hx_gt hv_gt).2 T hlt] with t ht
            exact ht.1
        let w_hi : ℝ := Real.log (v₀_lim x)
        let w_lo : ℝ := branchNegOf μ (Real.log (v₀_lim x))
        let B_sl : ℝ := max |w_hi| |w_lo|
        let w_sl : ℝ → ℝ := fun t ↦ max (min (w_lim t x) B_sl) (-B_sl)
        have hw_sl_meas' : Measurable w_sl :=
          (hw_sl_meas.min measurable_const).max measurable_const
        have hw_bd_slice : ∀ t, |w_sl t| ≤ B_sl + 1 := fun t ↦ by
          have hB_nn : 0 ≤ B_sl := (abs_nonneg _).trans (le_max_left _ _)
          rw [abs_le]
          refine ⟨?_, ?_⟩
          · dsimp only [w_sl]
            linarith [le_max_right (min (w_lim t x) B_sl) (-B_sl)]
          · dsimp only [w_sl]
            exact (max_le (min_le_right _ _) (by linarith)).trans (by linarith)
        have hw_hi_fix : ∀ t, w_lim t x = w_hi → w_sl t = w_hi := fun t ht ↦ by
          have hm : w_hi ∈ Icc (-B_sl) B_sl := abs_le.mp (le_max_left _ _)
          dsimp only [w_sl]
          rw [ht, min_eq_left hm.2, max_eq_left hm.1]
        have hw_lo_fix : ∀ t, w_lim t x = w_lo → w_sl t = w_lo := fun t ht ↦ by
          have hm : w_lo ∈ Icc (-B_sl) B_sl := abs_le.mp (le_max_right _ _)
          dsimp only [w_sl]
          rw [ht, min_eq_left hm.2, max_eq_left hm.1]
        have hw_le_T' : ENNReal.ofReal T ≤ τ x →
            ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), w_sl t = w_hi := fun hle ↦
          (hw_le_T hle).mono fun t ht ↦ hw_hi_fix t ht
        have hw_lt_T' : τ x < ENNReal.ofReal T →
            (∀ᵐ t ∂(volume.restrict (Ioo 0 (τ x).toReal)), w_sl t = w_hi) ∧
            (∀ᵐ t ∂(volume.restrict (Ioo (τ x).toReal T)), w_sl t = w_lo) := fun hlt ↦
          ⟨(hw_lt_T hlt).1.mono fun t ht ↦ hw_hi_fix t ht,
           (hw_lt_T hlt).2.mono fun t ht ↦ hw_lo_fix t ht⟩
        have hw_sl_ae_eq : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
            w_lim t x * deriv (fun s ↦ χ s x) t = w_sl t * deriv (fun s ↦ χ s x) t := by
          have hae_ioo : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), w_sl t = w_lim t x := by
            rcases le_or_gt (ENNReal.ofReal T) (τ x) with hle | hlt
            · filter_upwards [hw_le_T hle] with t ht
              rw [hw_hi_fix t ht, ht]
            · have h1 := (hw_lt_T hlt).1
              have h2 := (hw_lt_T hlt).2
              rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo] at h1 h2 ⊢
              have hsub_u : {t | ¬w_sl t = w_lim t x} ∩ Ioo 0 T ⊆
                  ({t | ¬w_lim t x = w_hi} ∩ Ioo 0 (τ x).toReal) ∪
                  ({t | ¬w_lim t x = w_lo} ∩ Ioo (τ x).toReal T) ∪ {(τ x).toReal} := by
                rintro t ⟨hne, ht0, htT⟩
                rcases lt_trichotomy t (τ x).toReal with hlt' | rfl | hgt'
                · exact Or.inl (Or.inl ⟨fun heq ↦ hne (by rw [hw_hi_fix t heq, heq]), ht0, hlt'⟩)
                · exact Or.inr rfl
                · exact Or.inl (Or.inr ⟨fun heq ↦ hne (by rw [hw_lo_fix t heq, heq]), hgt', htT⟩)
              refine le_antisymm ((measure_mono hsub_u).trans ?_) bot_le
              calc volume (({t | ¬w_lim t x = w_hi} ∩ Ioo 0 (τ x).toReal) ∪
                    ({t | ¬w_lim t x = w_lo} ∩ Ioo (τ x).toReal T) ∪ {(τ x).toReal})
                  ≤ volume (({t | ¬w_lim t x = w_hi} ∩ Ioo 0 (τ x).toReal) ∪
                    ({t | ¬w_lim t x = w_lo} ∩ Ioo (τ x).toReal T)) +
                    volume {(τ x).toReal} := measure_union_le _ _
                _ ≤ (volume ({t | ¬w_lim t x = w_hi} ∩ Ioo 0 (τ x).toReal) +
                    volume ({t | ¬w_lim t x = w_lo} ∩ Ioo (τ x).toReal T)) +
                    volume {(τ x).toReal} := add_le_add (measure_union_le _ _) le_rfl
                _ = 0 := by rw [h1, h2, measure_singleton]; simp
          rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hae_ioo
          filter_upwards [hae_ioo] with t ht
          rw [ht]
        have hcongr : (∫ t in (0 : ℝ)..T, w_lim t x * deriv (fun s ↦ χ s x) t) =
            ∫ t in (0 : ℝ)..T, w_sl t * deriv (fun s ↦ χ s x) t :=
          intervalIntegral.integral_congr_ae (by
            rw [Set.uIoc_of_le hT.le]
            exact (ae_restrict_iff' measurableSet_Ioc).mp hw_sl_ae_eq)
        rw [hcongr]
        exact integral_jump_deriv_eq hT hw_sl_meas' hw_bd_slice hχ_c1 hχ_out hw_le_T' hw_lt_T'
  exact ⟨hlaw1, hlaw2, hlaw3, hlaw4⟩

end

end Papers.arxiv_2209_00100
