module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2209_02108.VeryWeakBase
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Very Weak Solutions: Transposition Existence, Proposition 2.3, Double Lifting, and Weak-* Limit

This module completes the very weak solution theory for `u_{tt} - (x^\alpha u_x)_x = g` on
`(0, T) × (0, 1)` (`arXiv:2209.02108`):
- Existence of solutions by transposition (`veryWeakSol_isVeryWeakSolution`).
- Proposition B.3 (`prop_well_pos_trans`), the repaired energy bound
  `veryWeakSol_norm_sq_add_deriv_sq_le`, and the counterexample `prop_well_pos_trans_literal_false`
  disproving the literal missing square on `‖z_t(t)‖_{H^{-1}_\alpha}` in Eq. (B.3).
- Double time-integration lifting `Ψ` (`doubleLiftedInit`, `doubleLiftedWeakSol`) with
  `Ψ(t) ∈ D(A)` and explicit `L^2` bound on `A Ψ(t)`.
- Weak boundedness and weak-* convergence helpers (`eventually_norm_le_of_tendsto_toWeakSpace`,
  `veryWeakSol_weakStar_tendsto`) used in Theorem 3.1.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped Distributions ENNReal InnerProductSpace ContDiff

/-! ### Private Measure, Integration-by-Parts, and Test-Function Helpers -/

private lemma isFiniteMeasure_timeIoo_lift (T : ℝ) :
    IsFiniteMeasure (volume.restrict (timeIoo T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma memLp_two_of_continuousOn_lift {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {g : ℝ → E} (hg : ContinuousOn g (Set.Icc 0 T)) :
    MemLp g 2 (volume.restrict (timeIoo T)) := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo_lift T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound
    ((hg.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t (Set.Ioo_subset_Icc_self ht)

private lemma integral_inner_ibp_time {T : ℝ} (hT : 0 < T)
    {g g' φ_t : ℝ → L2Unit} (hg : ContinuousOn g (Set.Icc 0 T))
    (hg' : ContinuousOn g' (Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (g' t) t)
    (hφ_t : MemLp φ_t 2 (volume.restrict (timeIoo T))) :
    ∫ t in timeIoo T, ⟪g' t, -(∫ s in t..T, φ_t s)⟫_ℝ =
      -(∫ s in timeIoo T, ⟪g s, φ_t s⟫_ℝ) - ⟪g 0, -(∫ s in (0 : ℝ)..T, φ_t s)⟫_ℝ := by
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo_lift T
  have hφ_int : IntegrableOn φ_t (timeIoo T) volume := hφ_t.integrable one_le_two
  have hg'_int : IntegrableOn g' (timeIoo T) volume :=
    (hg'.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  let K : ℝ → ℝ → ℝ := fun t s => if t < s then ⟪g' t, φ_t s⟫_ℝ else 0
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (timeIoo T)).prod (volume.restrict (timeIoo T))) := by
    have hprod : Integrable (fun p : ℝ × ℝ => ⟪g' p.1, φ_t p.2⟫_ℝ)
        ((volume.restrict (timeIoo T)).prod (volume.restrict (timeIoo T))) :=
      (hg'_int.norm.mul_prod hφ_int.norm).mono'
        ((hg'_int.aestronglyMeasurable.comp_fst).inner (hφ_int.aestronglyMeasurable.comp_snd))
        (ae_of_all _ fun _ => abs_real_inner_le_norm _ _)
    have heq : Function.uncurry K =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => ⟪g' p.1, φ_t p.2⟫_ℝ) := by
      ext ⟨t, s⟩; simp [K, Set.indicator_apply]
    rw [heq]; exact hprod.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h1 : ∫ t in timeIoo T, ⟪g' t, -(∫ s in t..T, φ_t s)⟫_ℝ =
      -(∫ t in timeIoo T, ∫ s in timeIoo T, K t s) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [inner_neg_right]; congr 1
    have hL := (innerSL ℝ (g' t)).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.2.le).2
        (hφ_int.mono_set (Set.Ioo_subset_Ioo_left ht.1.le)))
    simp only [innerSL_apply_apply] at hL
    rw [← hL, intervalIntegral.integral_of_le ht.2.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hind : (fun s => K t s) = (Set.Ioi t).indicator (fun s => ⟪g' t, φ_t s⟫_ℝ) := by
      ext s; simp [K, Set.indicator_apply]
    have hinter : timeIoo T ∩ Set.Ioi t = Set.Ioo t T := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_trans ht.1 h1, h2⟩, h1⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ioi, hinter]
  have h2 : ∫ s in timeIoo T, ∫ t in timeIoo T, K t s =
      ∫ s in timeIoo T, ⟪g s - g 0, φ_t s⟫_ℝ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hind : (fun t => K t s) = (Set.Iio s).indicator (fun t => ⟪g' t, φ_t s⟫_ℝ) := by
      ext t; simp [K, Set.indicator_apply]
    have hinter : timeIoo T ∩ Set.Iio s = Set.Ioo 0 s := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 hs.2⟩, h2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iio, hinter,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs.1.le]
    have hint_g' : IntervalIntegrable g' volume 0 s :=
      (hg'.mono (Set.Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hcomm : ∫ t in (0 : ℝ)..s, ⟪g' t, φ_t s⟫_ℝ = ⟪∫ t in (0 : ℝ)..s, g' t, φ_t s⟫_ℝ := by
      have hL := (innerSL ℝ (φ_t s)).intervalIntegral_comp_comm hint_g'
      simp only [innerSL_apply_apply] at hL
      rw [real_inner_comm (φ_t s), ← hL]
      exact intervalIntegral.integral_congr fun _ _ => real_inner_comm _ _
    rw [hcomm]; congr 1
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le
      (hg.mono (Set.Icc_subset_Icc_right hs.2.le))
      (fun t ht => hderiv t ⟨ht.1, lt_trans ht.2 hs.2⟩) hint_g'
  have h3 : ∫ s in timeIoo T, ⟪g s - g 0, φ_t s⟫_ℝ =
      (∫ s in timeIoo T, ⟪g s, φ_t s⟫_ℝ) - ⟪g 0, ∫ s in (0 : ℝ)..T, φ_t s⟫_ℝ := by
    have hsub : ∫ s in timeIoo T, ⟪g s - g 0, φ_t s⟫_ℝ =
        (∫ s in timeIoo T, ⟪g s, φ_t s⟫_ℝ) - ∫ s in timeIoo T, ⟪g 0, φ_t s⟫_ℝ := by
      have hg2 := memLp_two_of_continuousOn_lift hg
      have hc2 : MemLp (fun _ : ℝ => g 0) 2 (volume.restrict (timeIoo T)) := memLp_const (g 0)
      rw [← integral_sub
        ((hg2.norm.integrable_mul hφ_t.norm).mono'
          (hg2.aestronglyMeasurable.inner hφ_t.aestronglyMeasurable)
          (ae_of_all _ fun _ => abs_real_inner_le_norm _ _))
        ((hc2.norm.integrable_mul hφ_t.norm).mono'
          (hc2.aestronglyMeasurable.inner hφ_t.aestronglyMeasurable)
          (ae_of_all _ fun _ => abs_real_inner_le_norm _ _))]
      exact integral_congr_ae (ae_of_all _ fun _ => inner_sub_left _ _ _)
    rw [hsub]; congr 1
    have hL := (innerSL ℝ (g 0)).intervalIntegral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hφ_int)
    simp only [innerSL_apply_apply] at hL
    rw [← hL, intervalIntegral.integral_of_le hT.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  rw [h1, integral_integral_swap hK_int, h2, h3, inner_neg_right]; ring

private lemma testFunH1_contDiffOn {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) :
    ContDiffOn ℝ 1 (fun x : ℝ => F (t, x)) (Set.Icc 0 1) :=
  ((F.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le
    (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffOn

private lemma testFunH1_zero_at_zero {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) : F (t, 0) = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem => (F.tsupport_subset hmem).2.1.ne rfl

private lemma testFunH1_zero_at_one {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) : F (t, 1) = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem => (F.tsupport_subset hmem).2.2.ne rfl

private def testFunH1 {α : ℝ} (hα0 : 0 < α) {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) :
    WeightedH1 α :=
  WeightedH1.ofContDiff hα0 (testFunH1_contDiffOn F t)
    (testFunH1_zero_at_zero F t) (testFunH1_zero_at_one F t)

private lemma testFunH1_val {α : ℝ} (hα0 : 0 < α) {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) :
    (testFunH1 hα0 F t).val = testFunSlice F t := by
  refine Lp.ext ?_
  filter_upwards [WeightedH1.val_ofContDiff_ae hα0 (testFunH1_contDiffOn F t)
    (testFunH1_zero_at_zero F t) (testFunH1_zero_at_one F t), testFunSlice_ae F t] with x h1 h2
  exact h1.trans h2.symm

private lemma testFunH1_wDeriv_ae {α : ℝ} (hα0 : 0 < α) {T : ℝ}
    (F : 𝓓(OpenCylinder T, ℝ)) (t : ℝ) :
    ∀ᵐ x ∂volume.restrict unitIoo,
      (testFunH1 hα0 F t).wDeriv x = x ^ (α / 2) * fderiv ℝ F (t, x) (0, 1) := by
  let wd : ℝ → ℝ := (testFunH1 hα0 F t).wDeriv
  change ∀ᵐ x ∂volume.restrict unitIoo, wd x = x ^ (α / 2) * fderiv ℝ F (t, x) (0, 1)
  have hunit : unitIoo = ⋃ n : ℕ, Set.Ioo (1 / ((n : ℝ) + 2)) 1 := by
    ext x; simp only [Set.mem_Ioo, Set.mem_iUnion]
    constructor
    · rintro ⟨hx0, hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
      refine ⟨n, ?_, hx1⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have : 1 < x * (n : ℝ) := by rw [div_lt_iff₀ hx0] at hn; linarith
      nlinarith
    · rintro ⟨n, h1, h2⟩; exact ⟨lt_trans (by positivity) h1, h2⟩
  rw [hunit, MeasureTheory.ae_restrict_iUnion_iff]
  intro n
  set a : ℝ := 1 / ((n : ℝ) + 2)
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hint : IntervalIntegrable (fun s : ℝ => s ^ (-(α / 2)) * wd s) volume a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha1.le]
    have hc : ContinuousOn (fun s : ℝ => s ^ (-(α / 2))) (Set.Icc a 1) := fun s hs =>
      (Real.continuousAt_rpow_const s (-(α / 2))
        (Or.inl (lt_of_lt_of_le ha0 hs.1).ne')).continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioo a 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have h1 : MemLp (fun s : ℝ => s ^ (-(α / 2))) 2 (volume.restrict (Set.Ioo a 1)) :=
      MemLp.of_bound ((hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact hC s ⟨hs.1.le, hs.2.le⟩)
    exact h1.integrable_mul
      ((Lp.memLp (testFunH1 hα0 F t).wDeriv).mono_measure
        (Measure.restrict_mono (Set.Ioo_subset_Ioo_left ha0.le) le_rfl))
  have hftc := ae_restrict_of_ae (μ := volume) (s := Set.Ioo a 1) hint.ae_hasDerivAt_integral
  filter_upwards [hftc, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hx0 : 0 < x := lt_trans ha0 hxIoo.1
  have hd_int : HasDerivAt (fun y => ∫ s in a..y, s ^ (-(α / 2)) * wd s)
      (x ^ (-(α / 2)) * wd x) x :=
    hx (by rw [Set.uIcc_of_le ha1.le]; exact ⟨hxIoo.1.le, hxIoo.2.le⟩) a
      (by rw [Set.uIcc_of_le ha1.le]; exact ⟨le_rfl, ha1.le⟩)
  have hEq : (fun y => ∫ s in a..y, s ^ (-(α / 2)) * wd s) =ᶠ[𝓝 x]
      (fun y => F (t, y) - F (t, a)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hxIoo] with y hy
    have hrep := (testFunH1 hα0 F t).rep_sub_eq_integral ha0 ha1.le (lt_trans ha0 hy.1) hy.2.le
    dsimp only [testFunH1] at hrep
    rw [WeightedH1.rep_ofContDiff hα0 (testFunH1_contDiffOn F t)
        (testFunH1_zero_at_zero F t) (testFunH1_zero_at_one F t) (lt_trans ha0 hy.1) hy.2.le,
      WeightedH1.rep_ofContDiff hα0 (testFunH1_contDiffOn F t)
        (testFunH1_zero_at_zero F t) (testFunH1_zero_at_one F t) ha0 ha1.le] at hrep
    exact hrep.symm
  have hd_F : HasDerivAt (fun y => F (t, y) - F (t, a)) (fderiv ℝ F (t, x) (0, 1)) x := by
    have hcomp := (((F.contDiff.differentiable (by simp) (t, x)).hasFDerivAt).comp x
      ((hasDerivAt_const x t).hasFDerivAt.prodMk (hasDerivAt_id x).hasFDerivAt)).hasDerivAt
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using
      hcomp.sub_const (F (t, a))
  have hder_eq : x ^ (-(α / 2)) * wd x = fderiv ℝ F (t, x) (0, 1) :=
    (hd_int.congr_of_eventuallyEq hEq.symm).unique hd_F
  calc wd x = x ^ (α / 2) * (x ^ (-(α / 2)) * wd x) := by
        rw [← mul_assoc, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, one_mul]
    _ = x ^ (α / 2) * fderiv ℝ F (t, x) (0, 1) := by rw [hder_eq]

private lemma continuous_testFunH1 {α : ℝ} (hα0 : 0 < α) {T : ℝ} (F : 𝓓(OpenCylinder T, ℝ)) :
    Continuous (testFunH1 hα0 F) := by
  have hc_val : Continuous (fun t => (testFunH1 hα0 F t).val) :=
    (continuous_testFunSlice F).congr fun t => (testFunH1_val hα0 F t).symm
  have hG_cont : Continuous (fun p : ℝ × ℝ => p.2 ^ (α / 2) * fderiv ℝ F p (0, 1)) :=
    ((Real.continuous_rpow_const (by linarith : 0 ≤ α / 2)).comp continuous_snd).mul
      ((F.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hc_w : Continuous (fun t => (testFunH1 hα0 F t).wDeriv) :=
    continuous_toLp_of_continuous_prod
      (G := fun t x => x ^ (α / 2) * fderiv ℝ F (t, x) (0, 1)) hG_cont
      (fun t => testFunH1_wDeriv_ae hα0 F t)
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim_sq : Tendsto (fun t => ‖testFunH1 hα0 F t - testFunH1 hα0 F t₀‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp (hc_val.continuousAt (x := t₀))).pow 2
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp (hc_w.continuousAt (x := t₀))).pow 2
    have hsum : Tendsto (fun t => ‖(testFunH1 hα0 F t).val - (testFunH1 hα0 F t₀).val‖ ^ 2 +
        ‖(testFunH1 hα0 F t).wDeriv - (testFunH1 hα0 F t₀).wDeriv‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
      simpa using h1.add h2
    exact hsum.congr fun t => by
      rw [WeightedH1.norm_sq_eq, WeightedH1.val_sub, WeightedH1.wDeriv_sub]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hlim_sq

private lemma measurePreserving_sub_left_timeIoo_lift (T : ℝ) :
    MeasurePreserving (fun t : ℝ => T - t)
      (volume.restrict (timeIoo T)) (volume.restrict (timeIoo T)) := by
  have hpre : (fun t : ℝ => T - t) ⁻¹' timeIoo T = timeIoo T := by
    ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hres := (Measure.measurePreserving_sub_left volume T).restrict_preimage_emb
    (MeasurableEquiv.subLeft T).measurableEmbedding (timeIoo T)
  simpa [hpre] using hres

private lemma integral_inner_volterra_fubini {T : ℝ} (g : L1L2Space T)
    {θ_val θ' : ℝ → L2Unit} (hθ'_cont : ContinuousOn θ' (Set.Icc 0 T))
    (hprim : ∀ s ∈ Set.Icc 0 T, θ_val s = -(∫ t in s..T, θ' t)) :
    ∫ t in timeIoo T, ⟪volterraFun g t, θ' t⟫_ℝ = -∫ s in timeIoo T, ⟪g s, θ_val s⟫_ℝ := by
  have hg_int : IntegrableOn (g : ℝ → L2Unit) (timeIoo T) volume := (Lp.memLp g).integrable le_rfl
  have hθ'_int : IntegrableOn θ' (timeIoo T) volume :=
    (hθ'_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  let K : ℝ → ℝ → ℝ := fun s t => if s < t then ⟪g s, θ' t⟫_ℝ else 0
  have hK_int : Integrable (Function.uncurry K)
      ((volume.restrict (timeIoo T)).prod (volume.restrict (timeIoo T))) := by
    have hprod : Integrable (fun p : ℝ × ℝ => ⟪g p.1, θ' p.2⟫_ℝ)
        ((volume.restrict (timeIoo T)).prod (volume.restrict (timeIoo T))) :=
      (hg_int.norm.mul_prod hθ'_int.norm).mono'
        ((hg_int.aestronglyMeasurable.comp_fst).inner (hθ'_int.aestronglyMeasurable.comp_snd))
        (ae_of_all _ fun _ => abs_real_inner_le_norm _ _)
    have heq : Function.uncurry K =
        {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => ⟪g p.1, θ' p.2⟫_ℝ) := by
      ext ⟨s, t⟩; simp [K, Set.indicator_apply]
    rw [heq]; exact hprod.indicator (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hleft : ∫ t in timeIoo T, ⟪volterraFun g t, θ' t⟫_ℝ =
      ∫ t in timeIoo T, ∫ s in timeIoo T, K s t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [volterraFun_def]
    have hsub : IntervalIntegrable (g : ℝ → L2Unit) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).2
        (hg_int.mono_set (Set.Ioo_subset_Ioo_right ht.2.le))
    have hcomm : ⟪∫ s in (0 : ℝ)..t, g s, θ' t⟫_ℝ = ∫ s in (0 : ℝ)..t, ⟪g s, θ' t⟫_ℝ := by
      have hL := (innerSL ℝ (θ' t)).intervalIntegral_comp_comm hsub
      simp only [innerSL_apply_apply] at hL
      rw [real_inner_comm, ← hL]
      exact intervalIntegral.integral_congr fun _ _ => real_inner_comm _ _
    rw [hcomm, intervalIntegral.integral_of_le ht.1.le,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hind : (fun s => K s t) = (Set.Iio t).indicator (fun s => ⟪g s, θ' t⟫_ℝ) := by
      ext s; simp [K, Set.indicator_apply]
    have hinter : timeIoo T ∩ Set.Iio t = Set.Ioo 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, lt_trans h2 ht.2⟩, h2⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Iio, hinter]
  have hright : ∫ s in timeIoo T, ∫ t in timeIoo T, K s t =
      -∫ s in timeIoo T, ⟪g s, θ_val s⟫_ℝ := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hind : (fun t => K s t) = (Set.Ioi s).indicator (fun t => ⟪g s, θ' t⟫_ℝ) := by
      ext t; simp [K, Set.indicator_apply]
    have hinter : timeIoo T ∩ Set.Ioi s = Set.Ioo s T := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ⟨⟨_, h2⟩, h1⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_trans hs.1 h1, h2⟩, h1⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ioi, hinter,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs.2.le]
    have hL := (innerSL ℝ (g s)).intervalIntegral_comp_comm
      ((hθ'_cont.mono (Set.Icc_subset_Icc_left hs.1.le)).intervalIntegrable_of_Icc (μ := volume)
        hs.2.le)
    simp only [innerSL_apply_apply] at hL
    rw [hL, hprim s (Set.Ioo_subset_Icc_self hs), inner_neg_right, neg_neg]
  rw [hleft, ← integral_integral_swap hK_int, hright]

/-! ### Section 1: Transposition Identity and Existence of Very Weak Solutions -/

private lemma veryWeakSol_transposition_identity {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (F : 𝓓(OpenCylinder T, ℝ)) :
    let FRev := timeReverseL1 T (testFunToL1L2 F)
    let θ := fun t => weakSol hα0 hα2 FRev 0 0 (T - t)
    let θ' := fun t => -weakSolDeriv hα0 hα2 FRev 0 0 (T - t)
    ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, testFunSlice F t⟫_ℝ =
      -⟪z₀, θ' 0⟫_ℝ + z₁.pair (θ 0) + ∫ t in timeIoo T, ⟪g t, (θ t).val⟫_ℝ := by
  intro FRev θ θ'
  have _ : IsFiniteMeasure (volume.restrict (timeIoo T)) := isFiniteMeasure_timeIoo_lift T
  let dθ : ClassicalWaveData α hα0 hα2 T :=
    { u₀ := 0
      u₁ := 0
      hinit := (waveGenerator α hα0 hα2).domain.zero_mem
      fw := fun s => testFunH1 hα0 F (T - s)
      hfw_cont := (continuous_testFunH1 hα0 F).comp (continuous_const.sub continuous_id)
      f := FRev
      hf_ae := by
        have hcomp := (measurePreserving_sub_left_timeIoo_lift T).quasiMeasurePreserving.ae
          (testFunToL1L2_ae F)
        filter_upwards [timeReverseL1_ae T (testFunToL1L2 F), hcomp] with s h1 h2
        rw [h1, h2, testFunH1_val hα0 F (T - s)] }
  let S := (waveSemigroup α hα0 hα2).toStronglyContinuousSemigroup
  let Fw : ℝ → WaveState α hα0 hα2 := fun s => WithLp.toLp 2 (0, (dθ.fw s).val)
  let U : ℝ → WaveState α hα0 hα2 := S.duhamel Fw 0
  have hU_sol : TauCeti.Semigroups.IsInhomogeneousClassicalSolution (waveGenerator α hα0 hα2)
      Fw 0 U := by
    have h0 : (WithLp.toLp 2 (⟨(0 : WeightedH1 α)⟩, (0 : L2Unit)) : WaveState α hα0 hα2) = 0 := rfl
    simpa only [dθ, h0] using classicalWaveData_isClassicalSolution hα0 hα2 dθ
  rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hU_sol
  obtain ⟨_, U', hU'_cont, hU_deriv⟩ := hU_sol
  have heqU : Set.EqOn (waveDuhamel hα0 hα2 FRev 0 0) U (Set.Icc 0 T) := fun s hs => by
    have h0 : (WithLp.toLp 2 (⟨(0 : WeightedH1 α)⟩, (0 : L2Unit)) : WaveState α hα0 hα2) = 0 := rfl
    simpa only [dθ, h0] using waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 dθ hs
  let φ : ℝ → WeightedH1 α := fun t => -(WithLp.fst (U' (T - t))).toH1
  let φ_t : ℝ → L2Unit := fun t => WithLp.snd (U' (T - t))
  have hU'_fst_val : ∀ s ∈ Set.Icc 0 T,
      ((WithLp.fst (U' s)).toH1).val = weakSolDeriv hα0 hα2 FRev 0 0 s := fun s hs => by
    obtain ⟨hus, _, hU's⟩ := hU_deriv s hs.1
    obtain ⟨_, v, hv⟩ := mem_waveGenerator_domain_iff.mp hus
    have hfst : WithLp.fst (U' s) = ⟨v⟩ := by
      have h1 : U' s = waveGenerator α hα0 hα2 ⟨U s, hus⟩ + Fw s := hU's
      rw [h1, waveGenerator_apply ⟨U s, hus⟩ hv]; simp [Fw]
    have hsnd : WithLp.snd (U s) = weakSolDeriv hα0 hα2 FRev 0 0 s := by
      rw [← heqU hs, waveDuhamel_eq_mk_weakSol]; rfl
    rw [hfst, hv, hsnd]
  have hφ_val : ∀ t ∈ Set.Icc 0 T, (φ t).val = θ' t := fun t ht => by
    simp only [φ, θ', WeightedH1.val_neg]
    rw [hU'_fst_val (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩]
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) := by
    have hfst : Continuous (fun X : WaveState α hα0 hα2 => (WithLp.fst X).toH1) :=
      (EnergyH1.toWeightedH1CLE.continuous.comp
        (WithLp.fstL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).continuous).congr
        fun _ => by simp [EnergyH1.toWeightedH1CLE_apply]
    exact (hfst.comp_continuousOn (hU'_cont.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ (ht : _ ∈ Set.Icc 0 T) => sub_nonneg.mpr ht.2))).neg
  have hφ_t_cont : ContinuousOn φ_t (Set.Icc 0 T) :=
    (WithLp.sndL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit).continuous.comp_continuousOn
      (hU'_cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun _ (ht : _ ∈ Set.Icc 0 T) => sub_nonneg.mpr ht.2))
  have hφ_test : IsWeakTestFun α T φ φ_t := by
    rw [isWeakTestFun_iff]
    refine ⟨memLp_two_of_continuousOn_lift hφ_cont, memLp_two_of_continuousOn_lift hφ_t_cont,
      fun t ht => ?_⟩
    rw [hφ_val t ht]
    have hsub_int : ∫ s in t..T, φ_t s = ∫ r in (0 : ℝ)..(T - t), WithLp.snd (U' r) := by
      simpa only [φ_t, sub_self] using
        intervalIntegral.integral_comp_sub_left (fun r => WithLp.snd (U' r)) T (a := t) (b := T)
    rw [hsub_int]
    let L₂ : WaveState α hα0 hα2 →L[ℝ] L2Unit := WithLp.sndL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit
    have hcont_L2 : ContinuousOn (fun r => L₂ (U r)) (Set.Icc 0 (T - t)) :=
      ((continuousOn_weakSolDeriv hα0 hα2 hT FRev 0 0).mono
        (Set.Icc_subset_Icc_right (sub_le_self T ht.1))).congr fun r hr => by
          have hr' : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans (sub_le_self T ht.1)⟩
          simp [L₂, ← heqU hr', waveDuhamel_eq_mk_weakSol]
    have hderiv_L2 : ∀ r ∈ Set.Ioo 0 (T - t), HasDerivAt (fun x => L₂ (U x)) (L₂ (U' r)) r :=
      fun r hr => by
        obtain ⟨_, hd, _⟩ := hU_deriv r hr.1.le
        exact L₂.hasFDerivAt.comp_hasDerivAt r (hd.hasDerivAt (Ici_mem_nhds hr.1))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sub_nonneg.mpr ht.2)
      hcont_L2 hderiv_L2
      ((L₂.continuous.comp_continuousOn
        (hU'_cont.mono fun _ (hr : _ ∈ Set.Icc 0 (T - t)) => hr.1)).intervalIntegrable_of_Icc
        (sub_nonneg.mpr ht.2))
    have hU_Tt : L₂ (U (T - t)) = weakSolDeriv hα0 hα2 FRev 0 0 (T - t) := by
      simp [L₂, ← heqU ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩, waveDuhamel_eq_mk_weakSol]
    have hU_0 : L₂ (U 0) = 0 := by simp [L₂, ← heqU ⟨le_rfl, hT.le⟩, waveDuhamel_zero]
    rw [hU_Tt, hU_0, sub_zero] at hftc
    change -weakSolDeriv hα0 hα2 FRev 0 0 (T - t) = -(∫ r in (0 : ℝ)..(T - t), L₂ (U' r))
    rw [hftc]
  let Aθ : ℝ → L2Unit := fun t => testFunSlice F t - φ_t t
  have hAθ_cont : ContinuousOn Aθ (Set.Icc 0 T) :=
    (continuous_testFunSlice F).continuousOn.sub hφ_t_cont
  have hAθ_spec : ∀ t ∈ Set.Icc 0 T, ∀ w : WeightedH1 α,
      energyBilin α (θ t) w = ⟪Aθ t, w.val⟫_ℝ := fun t ht w => by
    have ht' : T - t ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
    obtain ⟨hus, _, hU's⟩ := hU_deriv (T - t) ht'.1
    obtain ⟨hu_dom, v, hv⟩ := mem_waveGenerator_domain_iff.mp hus
    have heq : (WithLp.fst (U (T - t))).toH1 = θ t := by
      rw [← heqU ht', waveDuhamel_eq_mk_weakSol]; rfl
    have hφt : φ_t t = -opApply hα0 ⟨(WithLp.fst (U (T - t))).toH1, hu_dom⟩ + testFunSlice F t := by
      have h1 : U' (T - t) = waveGenerator α hα0 hα2 ⟨U (T - t), hus⟩ + Fw (T - t) := hU's
      change WithLp.snd (U' (T - t)) = _
      rw [h1, waveGenerator_apply ⟨U (T - t), hus⟩ hv]
      change -opApply hα0 ⟨(WithLp.fst (U (T - t))).toH1, hu_dom⟩ +
        (testFunH1 hα0 F (T - (T - t))).val = _
      rw [sub_sub_cancel, testFunH1_val]
    have hA : Aθ t = opApply hα0 ⟨(WithLp.fst (U (T - t))).toH1, hu_dom⟩ := by
      simp only [Aθ, hφt]; abel
    rw [hA, ← opApply_spec hα0]
    exact congrArg (fun u => energyBilin α u w) heq.symm
  let G := volterraL1L2L T hT g
  let Φ₀ := liftedInit hα0 hα2 z₁
  let Φ := liftedWeakSol hα0 hα2 hT g z₀ z₁
  let z := veryWeakSol hα0 hα2 hT g z₀ z₁
  have hΦ_eq : ∀ s, Φ s = weakSol hα0 hα2 G Φ₀ z₀ s := fun s =>
    liftedWeakSol_def hα0 hα2 hT g z₀ z₁ s
  have hz_eq : ∀ s, z s = weakSolDeriv hα0 hα2 G Φ₀ z₀ s := fun s =>
    veryWeakSol_def hα0 hα2 hT g z₀ z₁ s
  have h_energy_ibp :
      ∫ t in timeIoo T, (⟪z t, Aθ t⟫_ℝ + energyBilin α (Φ t) (φ t)) = -energyBilin α Φ₀ (θ 0) := by
    have hclass_ibp : ∀ d : ClassicalWaveData α hα0 hα2 T,
        ∫ t in timeIoo T, (⟪weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t, Aθ t⟫_ℝ +
          energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (φ t)) =
          -energyBilin α d.u₀ (θ 0) := fun d => by
      let Fd : ℝ → WaveState α hα0 hα2 := fun s => WithLp.toLp 2 (0, (d.fw s).val)
      let V : ℝ → WaveState α hα0 hα2 := S.duhamel Fd (WithLp.toLp 2 (⟨d.u₀⟩, d.u₁))
      have hV := classicalWaveData_isClassicalSolution hα0 hα2 d
      rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff] at hV
      obtain ⟨_, V', _, hV_deriv⟩ := hV
      have heqV : Set.EqOn (waveDuhamel hα0 hα2 d.f d.u₀ d.u₁) V (Set.Icc 0 T) :=
        fun s hs => waveDuhamel_eq_duhamel_of_classicalWaveData hα0 hα2 d hs
      let P₁ : WaveState α hα0 hα2 →L[ℝ] EnergyH1 α hα0 hα2 :=
        WithLp.fstL 2 ℝ (EnergyH1 α hα0 hα2) L2Unit
      let H : ℝ → ℝ := fun t => ⟪P₁ (V t), P₁ (U (T - t))⟫_ℝ
      have hH_eq : ∀ t ∈ Set.Icc 0 T,
          H t = energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (θ t) := fun t ht => by
        have ht' : T - t ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
        have h1 : (P₁ (V t)).toH1 = weakSol hα0 hα2 d.f d.u₀ d.u₁ t := by
          simp [P₁, ← heqV ht, waveDuhamel_eq_mk_weakSol]
        have h2 : (P₁ (U (T - t))).toH1 = θ t := by
          simp [P₁, θ, ← heqU ht', waveDuhamel_eq_mk_weakSol]
        rw [show H t = ⟪P₁ (V t), P₁ (U (T - t))⟫_ℝ from rfl, EnergyH1.inner_eq, h1, h2,
          energyBilin_apply]
      have hH_cont : ContinuousOn H (Set.Icc 0 T) := by
        have h1 : ContinuousOn (fun t => P₁ (V t)) (Set.Icc 0 T) :=
          (P₁.continuous.comp_continuousOn
            (continuousOn_waveDuhamel hα0 hα2 hT d.f d.u₀ d.u₁)).congr
            fun t ht => by simp [heqV ht]
        have h2 : ContinuousOn (fun t => P₁ (U (T - t))) (Set.Icc 0 T) :=
          (P₁.continuous.comp_continuousOn
            ((continuousOn_waveDuhamel hα0 hα2 hT FRev 0 0).comp
              (continuous_const.sub continuous_id).continuousOn
              (fun _ (ht : _ ∈ Set.Icc 0 T) => ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩))).congr
            fun t ht => by simp [heqU ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩]
        exact h1.inner h2
      have hH_deriv : ∀ t ∈ Set.Ioo 0 T,
          HasDerivAt H (⟪weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t, Aθ t⟫_ℝ +
            energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (φ t)) t := fun t ht => by
        have ht' : T - t ∈ Set.Ioo 0 T := ⟨sub_pos.mpr ht.2, sub_lt_self T ht.1⟩
        obtain ⟨hvt, hdV, hV't⟩ := hV_deriv t ht.1.le
        obtain ⟨_, hdU, _⟩ := hU_deriv (T - t) ht'.1.le
        have h1 : HasDerivAt (fun s => P₁ (V s)) (P₁ (V' t)) t :=
          P₁.hasFDerivAt.comp_hasDerivAt t (hdV.hasDerivAt (Ici_mem_nhds ht.1))
        have h2 : HasDerivAt (fun s => P₁ (U (T - s))) (-(P₁ (U' (T - t)))) t := by
          have hdU1 : HasDerivAt (fun r => P₁ (U r)) (P₁ (U' (T - t))) (T - t) :=
            P₁.hasFDerivAt.comp_hasDerivAt (T - t) (hdU.hasDerivAt (Ici_mem_nhds ht'.1))
          have hsub : HasDerivAt (fun s : ℝ => T - s) (-1 : ℝ) t :=
            (hasDerivAt_const t T).sub (hasDerivAt_id t) |>.congr_deriv (by ring)
          have hc := hdU1.scomp t hsub
          simpa [Function.comp_def] using hc
        have hd := h1.inner ℝ h2
        have hterm1 : ⟪P₁ (V t), -(P₁ (U' (T - t)))⟫_ℝ =
            energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (φ t) := by
          have hv1 : (P₁ (V t)).toH1 = weakSol hα0 hα2 d.f d.u₀ d.u₁ t := by
            simp [P₁, ← heqV (Set.Ioo_subset_Icc_self ht), waveDuhamel_eq_mk_weakSol]
          rw [EnergyH1.inner_eq, hv1, EnergyH1.toH1_neg, energyBilin_apply]; rfl
        have hterm2 : ⟪P₁ (V' t), P₁ (U (T - t))⟫_ℝ =
            ⟪weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t, Aθ t⟫_ℝ := by
          obtain ⟨_, w, hw⟩ := mem_waveGenerator_domain_iff.mp hvt
          have hV'fst : (P₁ (V' t)).toH1 = w := by
            have hV'eq : V' t = waveGenerator α hα0 hα2 ⟨V t, hvt⟩ + Fd t := hV't
            rw [hV'eq, waveGenerator_apply ⟨V t, hvt⟩ hw]; simp [P₁, Fd]
          have hw_val : w.val = weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t := by
            have hVt : V t = waveDuhamel hα0 hα2 d.f d.u₀ d.u₁ t :=
              (heqV (Set.Ioo_subset_Icc_self ht)).symm
            change w.val = WithLp.snd (V t) at hw
            rw [hw, hVt, waveDuhamel_eq_mk_weakSol]; rfl
          have hu1 : (P₁ (U (T - t))).toH1 = θ t := by
            simp [P₁, θ, ← heqU (Set.Ioo_subset_Icc_self ht'), waveDuhamel_eq_mk_weakSol]
          rw [EnergyH1.inner_eq, hV'fst, hu1, ← energyBilin_apply, energyBilin_symm,
            hAθ_spec t (Set.Ioo_subset_Icc_self ht) w, hw_val, real_inner_comm]
        rw [hterm1, hterm2, add_comm] at hd; exact hd
      have hint_d : IntervalIntegrable
          (fun t => ⟪weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t, Aθ t⟫_ℝ +
            energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (φ t)) volume 0 T := by
        have hc1 : ContinuousOn
            (fun t => ⟪weakSolDeriv hα0 hα2 d.f d.u₀ d.u₁ t, Aθ t⟫_ℝ) (Set.Icc 0 T) :=
          (continuousOn_weakSolDeriv hα0 hα2 hT d.f d.u₀ d.u₁).inner hAθ_cont
        have hc2 : ContinuousOn
            (fun t => energyBilin α (weakSol hα0 hα2 d.f d.u₀ d.u₁ t) (φ t)) (Set.Icc 0 T) :=
          (((WeightedH1.wDerivL.continuous.comp_continuousOn
              (continuousOn_weakSol hα0 hα2 hT d.f d.u₀ d.u₁)).congr
              fun _ _ => (WeightedH1.wDerivL_apply _).symm).inner
            ((WeightedH1.wDerivL.continuous.comp_continuousOn hφ_cont).congr
              fun _ _ => (WeightedH1.wDerivL_apply _).symm)).congr
            fun _ _ => by simp [energyBilin_apply]
        exact (hc1.add hc2).intervalIntegrable_of_Icc hT.le
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hH_cont hH_deriv hint_d
      rw [intervalIntegral.integral_of_le hT.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm] at hftc
      rw [hftc, hH_eq T ⟨hT.le, le_rfl⟩, hH_eq 0 ⟨le_rfl, hT.le⟩, weakSol_zero_time]
      have hθT : θ T = 0 := by simp [θ]
      rw [hθT, map_zero, zero_sub]
    obtain ⟨d, δ, _, hu₀d, _, hδ, hδ0, hdiff⟩ := exists_classical_approx_unif hα0 hα2 hT G Φ₀ z₀
    obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hAθ_cont
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((WeightedH1.wDerivL.continuous.comp_continuousOn hφ_cont).congr
        fun _ _ => (WeightedH1.wDerivL_apply _).symm)
    have hlim_lhs : Tendsto (fun n => ∫ t in timeIoo T,
        (⟪weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t, Aθ t⟫_ℝ +
          energyBilin α (weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t) (φ t))) atTop
        (𝓝 (∫ t in timeIoo T, (⟪z t, Aθ t⟫_ℝ + energyBilin α (Φ t) (φ t)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (by simpa using (hδ.mul_const (max MA 0 + max Mφ 0)).const_mul T)
      have hint_pair : ∀ (v : ℝ → WeightedH1 α) (v_t : ℝ → L2Unit),
          ContinuousOn v (Set.Icc 0 T) → ContinuousOn v_t (Set.Icc 0 T) →
          IntegrableOn (fun t => ⟪v_t t, Aθ t⟫_ℝ + energyBilin α (v t) (φ t))
            (timeIoo T) volume := fun v v_t hv hvt =>
        (((hvt.inner hAθ_cont).add
          ((((WeightedH1.wDerivL.continuous.comp_continuousOn hv).congr
              fun _ _ => (WeightedH1.wDerivL_apply _).symm).inner
            ((WeightedH1.wDerivL.continuous.comp_continuousOn hφ_cont).congr
              fun _ _ => (WeightedH1.wDerivL_apply _).symm)).congr
            fun _ _ => by simp [energyBilin_apply])).integrableOn_compact isCompact_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have hint_n := hint_pair _ _ (continuousOn_weakSol hα0 hα2 hT (d n).f (d n).u₀ (d n).u₁)
        (continuousOn_weakSolDeriv hα0 hα2 hT (d n).f (d n).u₀ (d n).u₁)
      have hint_Φ := hint_pair Φ z (continuousOn_liftedWeakSol hα0 hα2 hT g z₀ z₁)
        (continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁)
      rw [← integral_sub hint_n hint_Φ]
      calc ‖∫ t in timeIoo T,
            ((⟪weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t, Aθ t⟫_ℝ +
              energyBilin α (weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t) (φ t)) -
              (⟪z t, Aθ t⟫_ℝ + energyBilin α (Φ t) (φ t)))‖
          ≤ ∫ t in timeIoo T,
            ‖(⟪weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t, Aθ t⟫_ℝ +
              energyBilin α (weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t) (φ t)) -
              (⟪z t, Aθ t⟫_ℝ + energyBilin α (Φ t) (φ t))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in timeIoo T, δ n * (max MA 0 + max Mφ 0) := by
            refine integral_mono_ae (hint_n.sub hint_Φ).norm
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            have hsimp :
                (⟪weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t, Aθ t⟫_ℝ +
                  energyBilin α (weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t) (φ t)) -
                  (⟪z t, Aθ t⟫_ℝ + energyBilin α (Φ t) (φ t)) =
                ⟪weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t - z t, Aθ t⟫_ℝ +
                  ⟪(weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t - Φ t).wDeriv, (φ t).wDeriv⟫_ℝ := by
              simp only [energyBilin_apply, inner_sub_left, WeightedH1.wDeriv_sub]; ring
            rw [hsimp, hΦ_eq t, hz_eq t]
            have hb := hdiff n t (Set.Ioo_subset_Icc_self ht)
            have hA := le_trans (hMA t (Set.Ioo_subset_Icc_self ht)) (le_max_left MA 0)
            have hP := le_trans (hMφ t (Set.Ioo_subset_Icc_self ht)) (le_max_left Mφ 0)
            calc ‖⟪weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t -
                    weakSolDeriv hα0 hα2 G Φ₀ z₀ t, Aθ t⟫_ℝ +
                  ⟪(weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t -
                    weakSol hα0 hα2 G Φ₀ z₀ t).wDeriv, (φ t).wDeriv⟫_ℝ‖
                ≤ ‖⟪weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t -
                      weakSolDeriv hα0 hα2 G Φ₀ z₀ t, Aθ t⟫_ℝ‖ +
                  ‖⟪(weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t -
                      weakSol hα0 hα2 G Φ₀ z₀ t).wDeriv,
                    (φ t).wDeriv⟫_ℝ‖ := norm_add_le _ _
              _ ≤ ‖weakSolDeriv hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t -
                    weakSolDeriv hα0 hα2 G Φ₀ z₀ t‖ * ‖Aθ t‖ +
                  ‖(weakSol hα0 hα2 (d n).f (d n).u₀ (d n).u₁ t -
                    weakSol hα0 hα2 G Φ₀ z₀ t).wDeriv‖ * ‖(φ t).wDeriv‖ :=
                  add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
              _ ≤ δ n * max MA 0 + δ n * max Mφ 0 :=
                  add_le_add (mul_le_mul hb.1 hA (norm_nonneg _) (hδ0 n))
                    (mul_le_mul hb.2 hP (norm_nonneg _) (hδ0 n))
              _ = δ n * (max MA 0 + max Mφ 0) := by ring
        _ = T * (δ n * (max MA 0 + max Mφ 0)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal hT.le]
    have hlim_rhs : Tendsto (fun n => -energyBilin α (d n).u₀ (θ 0)) atTop
        (𝓝 (-energyBilin α Φ₀ (θ 0))) :=
      (((energyBilin α).flip (θ 0)).continuous.neg).continuousAt.tendsto.comp hu₀d
    simp_rw [hclass_ibp] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs
  have hG_fubini : ∫ t in timeIoo T, ⟪G t, (φ t).val⟫_ℝ =
      -∫ s in timeIoo T, ⟪g s, (θ s).val⟫_ℝ := by
    have h1 : ∫ t in timeIoo T, ⟪G t, (φ t).val⟫_ℝ =
        ∫ t in timeIoo T, ⟪volterraFun g t, θ' t⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [volterraL1L2L_ae hT g, ae_restrict_mem measurableSet_Ioo] with t ht htIoo
      rw [ht, hφ_val t (Set.Ioo_subset_Icc_self htIoo)]
    rw [h1]
    refine integral_inner_volterra_fubini g
      (((continuousOn_weakSolDeriv hα0 hα2 hT FRev 0 0).comp
        (continuous_const.sub continuous_id).continuousOn
        (fun _ (ht : _ ∈ Set.Icc 0 T) => ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩)).neg)
      fun s hs => ?_
    have hw := (isWeakSolution_iff.mp (weakSol_isWeakSolution hα0 hα2 hT FRev 0 0)).2.2.1 (T - s)
      ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
    simp only [WeightedH1.val_zero, zero_add] at hw
    have hcomp : ∫ t in s..T, θ' t =
        -(∫ r in (0 : ℝ)..(T - s), weakSolDeriv hα0 hα2 FRev 0 0 r) := by
      simp only [θ', intervalIntegral.integral_neg]
      congr 1
      rw [intervalIntegral.integral_comp_sub_left
        (fun r => weakSolDeriv hα0 hα2 FRev 0 0 r) T (a := s) (b := T)]
      simp
    rw [hcomp, neg_neg, ← hw]
  have hΦ_weak := (isWeakSolution_iff.mp (weakSol_isWeakSolution hα0 hα2 hT G Φ₀ z₀)).2.2.2.2
    φ φ_t hφ_test
  have hΦ_weak' : (∫ t in timeIoo T, (-⟪z t, φ_t t⟫_ℝ + energyBilin α (Φ t) (φ t))) -
      ⟪z₀, (φ 0).val⟫_ℝ = ∫ t in timeIoo T, ⟪G t, (φ t).val⟫_ℝ := by
    simpa only [hΦ_eq, hz_eq] using hΦ_weak
  have hsplit : ∫ t in timeIoo T, (-⟪z t, φ_t t⟫_ℝ + energyBilin α (Φ t) (φ t)) =
      (∫ t in timeIoo T, (⟪z t, Aθ t⟫_ℝ + energyBilin α (Φ t) (φ t))) -
        ∫ t in timeIoo T, ⟪z t, testFunSlice F t⟫_ℝ := by
    have hint1 : IntegrableOn (fun t => ⟪z t, Aθ t⟫_ℝ + energyBilin α (Φ t) (φ t))
        (timeIoo T) volume :=
      ((((continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁).inner hAθ_cont).add
        ((((WeightedH1.wDerivL.continuous.comp_continuousOn
            (continuousOn_liftedWeakSol hα0 hα2 hT g z₀ z₁)).congr
            fun _ _ => (WeightedH1.wDerivL_apply _).symm).inner
          ((WeightedH1.wDerivL.continuous.comp_continuousOn hφ_cont).congr
            fun _ _ => (WeightedH1.wDerivL_apply _).symm)).congr
          fun _ _ => by simp [Φ, energyBilin_apply])).integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun t => ⟪z t, testFunSlice F t⟫_ℝ) (timeIoo T) volume :=
      (((continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁).inner
        (continuous_testFunSlice F).continuousOn).integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self
    rw [← integral_sub hint1 hint2]
    refine setIntegral_congr_fun measurableSet_Ioo fun _ _ => ?_
    simp only [Aθ, inner_sub_right]; ring
  rw [hsplit, h_energy_ibp, energyBilin_liftedInit, hφ_val 0 ⟨le_rfl, hT.le⟩, hG_fubini] at hΦ_weak'
  linarith

/-- The canonical lifted solution `veryWeakSol` is a very weak solution (Definition 3) on `(0, T)`
(`arXiv:2209.02108`, Definition 3 & Proposition 2.3). -/
theorem veryWeakSol_isVeryWeakSolution {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    IsVeryWeakSolution hα0 hα2 g z₀ z₁ (veryWeakSol hα0 hα2 hT g z₀ z₁) := by
  rw [isVeryWeakSolution_iff]
  refine ⟨?_, fun F => ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁)
    refine memLp_top_of_bound
      (((continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁).mono
        Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC t (Set.Ioo_subset_Icc_self ht)
  · simpa only [transpositionTestSol_def, transpositionTestSolDeriv_def] using
      veryWeakSol_transposition_identity hα0 hα2 hT g z₀ z₁ F

/-! ### Section 2: Proposition B.3 (Repaired Energy Bound and Counterexample) -/

/-- Repaired energy estimate for Proposition 2.3 (`\eqref{ineq-2.3}` with squared `‖z_t(t)‖^2`). -/
theorem veryWeakSol_norm_sq_add_deriv_sq_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2),
        ∀ t ∈ Set.Icc 0 T,
          ‖veryWeakSol hα0 hα2 hT g z₀ z₁ t‖ ^ 2 + ‖veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t‖ ^ 2 ≤
            C * (‖g‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₀‖ ^ 2) := by
  let K : ℝ := ‖WeightedHNeg1.ofL2L (α := α) (hα0 := hα0) (hα2 := hα2)‖
  refine ⟨2 * K ^ 2 + 8 * T ^ 2 + 4, by positivity, fun g z₀ z₁ t ht => ?_⟩
  have hE := waveEnergy_le hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ ht
  rw [waveEnergy_eq_half_norm_sq hα0 hα2, waveEnergy_eq_half_norm_sq hα0 hα2] at hE
  simp only [weakSol_zero_time, weakSolDeriv_zero_time, WithLp.prod_norm_sq_eq_of_L2] at hE
  rw [← liftedWeakSol_def hα0 hα2 hT g z₀ z₁ t, ← veryWeakSol_def hα0 hα2 hT g z₀ z₁ t] at hE
  set z := veryWeakSol hα0 hα2 hT g z₀ z₁ t
  set Φ := liftedWeakSol hα0 hα2 hT g z₀ z₁ t
  set vg := WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2) (volterraFun g t)
  have hfst_t : ‖(WithLp.toLp 2 (⟨Φ⟩, z) : WaveState α hα0 hα2).fst‖ = ‖Φ.wDeriv‖ := by
    rw [EnergyH1.norm_eq]; rfl
  have hsnd_t : ‖(WithLp.toLp 2 (⟨Φ⟩, z) : WaveState α hα0 hα2).snd‖ = ‖z‖ := rfl
  have hfst_0 : ‖(WithLp.toLp 2 (⟨liftedInit hα0 hα2 z₁⟩, z₀) : WaveState α hα0 hα2).fst‖ =
      ‖z₁‖ := by
    rw [EnergyH1.norm_eq]; exact norm_wDeriv_liftedInit z₁
  have hsnd_0 : ‖(WithLp.toLp 2 (⟨liftedInit hα0 hα2 z₁⟩, z₀) : WaveState α hα0 hα2).snd‖ =
      ‖z₀‖ := rfl
  change (1 / 2 : ℝ) * (‖(WithLp.toLp 2 (⟨Φ⟩, z) : WaveState α hα0 hα2).fst‖ ^ 2 +
    ‖(WithLp.toLp 2 (⟨Φ⟩, z) : WaveState α hα0 hα2).snd‖ ^ 2) ≤
    2 * (‖volterraL1L2L T hT g‖ ^ 2 + (1 / 2 : ℝ) *
      (‖(WithLp.toLp 2 (⟨liftedInit hα0 hα2 z₁⟩, z₀) : WaveState α hα0 hα2).fst‖ ^ 2 +
        ‖(WithLp.toLp 2 (⟨liftedInit hα0 hα2 z₁⟩, z₀) : WaveState α hα0 hα2).snd‖ ^ 2)) at hE
  rw [hfst_t, hsnd_t, hfst_0, hsnd_0] at hE
  have hVg : ‖volterraL1L2L T hT g‖ ^ 2 ≤ T ^ 2 * ‖g‖ ^ 2 := by
    have h1 := norm_volterraL1L2L_le hT g
    calc ‖volterraL1L2L T hT g‖ ^ 2 ≤ (T * ‖g‖) ^ 2 := by
          nlinarith [norm_nonneg (volterraL1L2L T hT g)]
      _ = T ^ 2 * ‖g‖ ^ 2 := mul_pow T ‖g‖ 2
  have hof : ‖vg‖ ≤ K * ‖g‖ :=
    le_trans (WeightedHNeg1.ofL2L.le_opNorm _)
      (mul_le_mul_of_nonneg_left (norm_volterraFun_le g ht) (norm_nonneg _))
  have hof_sq : ‖vg‖ ^ 2 ≤ K ^ 2 * ‖g‖ ^ 2 := by
    calc ‖vg‖ ^ 2 ≤ (K * ‖g‖) ^ 2 := by nlinarith [norm_nonneg vg]
      _ = K ^ 2 * ‖g‖ ^ 2 := mul_pow K ‖g‖ 2
  have hderiv_le : ‖veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t‖ ^ 2 ≤
      2 * ‖vg‖ ^ 2 + 2 * ‖Φ.wDeriv‖ ^ 2 := by
    have htri : ‖veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t‖ ≤ ‖vg‖ + ‖Φ.wDeriv‖ := by
      rw [veryWeakSolDeriv_def, ← norm_negEllipticDual (hα0 := hα0) (hα2 := hα2)]
      exact norm_sub_le _ _
    have hsq : ‖veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t‖ ^ 2 ≤ (‖vg‖ + ‖Φ.wDeriv‖) ^ 2 := by
      nlinarith [norm_nonneg (veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t)]
    nlinarith [sq_nonneg (‖vg‖ - ‖Φ.wDeriv‖)]
  nlinarith [sq_nonneg ‖g‖, sq_nonneg ‖z₀‖, sq_nonneg ‖z₁‖, sq_nonneg K, sq_nonneg T,
    sq_nonneg ‖z‖]

/-- Proposition 2.3 (`\label{well-pos-trans}`, `arXiv:2209.02108`, lines 563-569): existence,
uniqueness, `C^0([0, T]; L^2(0, 1)) ∩ C^1([0, T]; H^{-1}_\alpha)` regularity, and repaired
quadratic energy estimate for very weak solutions (solutions by transposition). -/
theorem prop_well_pos_trans {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2),
        ContinuousOn (veryWeakSol hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) ∧
        ContinuousOn (veryWeakSolDeriv hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s => WeightedHNeg1.ofL2L (hα0 := hα0) (hα2 := hα2)
            (veryWeakSol hα0 hα2 hT g z₀ z₁ s))
            (veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t) (Set.Icc 0 T) t) ∧
        IsVeryWeakSolution hα0 hα2 g z₀ z₁ (veryWeakSol hα0 hα2 hT g z₀ z₁) ∧
        (∀ z : ℝ → L2Unit, IsVeryWeakSolution hα0 hα2 g z₀ z₁ z →
          z =ᵐ[volume.restrict (timeIoo T)] veryWeakSol hα0 hα2 hT g z₀ z₁) ∧
        (∀ z : ℝ → L2Unit, ContinuousOn z (Set.Icc 0 T) →
          IsVeryWeakSolution hα0 hα2 g z₀ z₁ z →
          Set.EqOn z (veryWeakSol hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T)) ∧
        (∀ t ∈ Set.Icc 0 T,
          ‖veryWeakSol hα0 hα2 hT g z₀ z₁ t‖ ^ 2 +
            ‖veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t‖ ^ 2 ≤
            C * (‖g‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₀‖ ^ 2)) := by
  obtain ⟨C, hC, hbound⟩ := veryWeakSol_norm_sq_add_deriv_sq_le hα0 hα2 hT
  refine ⟨C, hC, fun g z₀ z₁ => ?_⟩
  have hsol := veryWeakSol_isVeryWeakSolution hα0 hα2 hT g z₀ z₁
  have hcont := continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁
  exact ⟨hcont, continuousOn_veryWeakSolDeriv hα0 hα2 hT g z₀ z₁,
    fun t ht => veryWeakSol_hasDerivWithinAt hα0 hα2 hT g z₀ z₁ ht, hsol,
    fun z hz => isVeryWeakSolution_unique_ae hz hsol,
    fun z hzc hz => isVeryWeakSolution_unique_continuousOn hT hz hsol hzc hcont,
    hbound g z₀ z₁⟩

/-- Counterexample disproving the literal missing square on `‖z_t(t)‖_{H^{-1}_\alpha}` in
Eq. (B.3) of Proposition B.3 (`arXiv:2209.02108`, line 566). -/
theorem prop_well_pos_trans_literal_false {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) {C : ℝ} (hC : 0 < C) :
    ∃ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ),
      t ∈ Set.Icc 0 T ∧
      ‖veryWeakSol hα0 hα2 hT g z₀ z₁ t‖ ^ 2 + ‖veryWeakSolDeriv hα0 hα2 hT g z₀ z₁ t‖ >
        C * (‖g‖ ^ 2 + ‖z₁‖ ^ 2 + ‖z₀‖ ^ 2) := by
  have _ : Nontrivial (WeightedH1 α) := WeightedH1.nontrivial hα0
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : WeightedH1 α)
  let w₀ : WeightedHNeg1 α hα0 hα2 := negEllipticDual hα0 hα2 u₀
  have hw₀_ne : w₀ ≠ 0 := by
    intro h
    have hnorm : ‖u₀.wDeriv‖ = 0 := by
      rw [← norm_negEllipticDual (hα0 := hα0) (hα2 := hα2)]; simp [w₀, h]
    exact hu₀ (WeightedH1.ext_wDeriv hα0 hα2 (by simpa using norm_eq_zero.mp hnorm))
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let z₁₀ : WeightedHNeg1 α hα0 hα2 := ‖w₀‖⁻¹ • w₀
  have hz₁₀_norm : ‖z₁₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_pos.le), inv_mul_cancel₀ hw₀_pos.ne']
  let c : ℝ := (2 * C)⁻¹
  have hc_pos : 0 < c := by positivity
  refine ⟨0, 0, c • z₁₀, 0, ⟨le_rfl, hT.le⟩, ?_⟩
  rw [veryWeakSol_zero_time, veryWeakSolDeriv_zero_time]
  have hz1_norm : ‖c • z₁₀‖ = c := by
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le, hz₁₀_norm, mul_one]
  rw [hz1_norm]
  simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero]
  have hCc : C * c ^ 2 = c / 2 := by simp only [c]; field_simp [hC.ne']
  rw [hCc]; linarith

/-! ### Section 3: Double Time-Integration Lifting `Ψ` -/

/-- Initial datum `Ψ⁰ = -A⁻¹ z⁰ ∈ D(A) ⊂ H^1_\alpha` (`arXiv:2209.02108`, line 1051). -/
def doubleLiftedInit {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (z₀ : L2Unit) : WeightedH1 α :=
  -opInv hα0 hα2 z₀

theorem doubleLiftedInit_def {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2} (z₀ : L2Unit) :
    doubleLiftedInit hα0 hα2 z₀ = -opInv hα0 hα2 z₀ := by rfl

/-- Double time-integration lifted weak solution `Ψ` solving `Ψ_{tt} - (x^\alpha Ψ_x)_x = V^2 g`
with `Ψ(0) = Ψ⁰` and `Ψ_t(0) = Φ⁰` (`arXiv:2209.02108`, lines 1048-1054). -/
def doubleLiftedWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) : WeightedH1 α :=
  weakSol hα0 hα2 (volterraL1L2L T hT (volterraL1L2L T hT g))
    (doubleLiftedInit hα0 hα2 z₀) (liftedInit hα0 hα2 z₁).val t

theorem doubleLiftedWeakSol_def {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) :
    doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t =
      weakSol hα0 hα2 (volterraL1L2L T hT (volterraL1L2L T hT g))
        (doubleLiftedInit hα0 hα2 z₀) (liftedInit hα0 hα2 z₁).val t := by rfl

private def doubleLiftedCand {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) (t : ℝ) : WeightedH1 α :=
  doubleLiftedInit hα0 hα2 z₀ + ∫ s in (0 : ℝ)..t, liftedWeakSol hα0 hα2 hT g z₀ z₁ s

private lemma doubleLiftedCand_energyBilin {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (v : WeightedH1 α) :
    energyBilin α (doubleLiftedCand hα0 hα2 hT g z₀ z₁ t) v =
      ⟪volterraFun (volterraL1L2L T hT g) t - veryWeakSol hα0 hα2 hT g z₀ z₁ t, v.val⟫_ℝ := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  have hΦ_int : IntervalIntegrable (liftedWeakSol hα0 hα2 hT g z₀ z₁) volume 0 t :=
    ((continuousOn_liftedWeakSol hα0 hα2 hT g z₀ z₁).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have h1 : energyBilin α (doubleLiftedCand hα0 hα2 hT g z₀ z₁ t) v =
      -⟪z₀, v.val⟫_ℝ +
        (∫ s in (0 : ℝ)..t,
          negEllipticDual hα0 hα2 (liftedWeakSol hα0 hα2 hT g z₀ z₁ s)).pair v := by
    simp only [doubleLiftedCand, map_add, add_apply, doubleLiftedInit,
      map_neg, neg_apply, opInv_spec hα0 hα2 z₀ v]
    congr 1
    let L₁ : WeightedH1 α →L[ℝ] ℝ := (energyBilin α).flip v
    let L₂ : WeightedHNeg1 α hα0 hα2 →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp WeightedHNeg1.toStrongDualCLE.toContinuousLinearMap
    have hint_neg : IntervalIntegrable
        (fun s => negEllipticDual hα0 hα2 (liftedWeakSol hα0 hα2 hT g z₀ z₁ s)) volume 0 t :=
      (((negEllipticDualL hα0 hα2).continuous.comp_continuousOn
        ((continuousOn_liftedWeakSol hα0 hα2 hT g z₀ z₁).mono
          (Set.Icc_subset_Icc_right ht.2))).congr
        fun _ _ => (negEllipticDualL_apply _).symm).intervalIntegrable_of_Icc ht.1
    have hcomm1 := L₁.intervalIntegral_comp_comm hΦ_int
    have hcomm2 := L₂.intervalIntegral_comp_comm hint_neg
    have hL2_eq : ∀ w : WeightedHNeg1 α hα0 hα2, L₂ w = w.pair v := fun w => by
      simp [L₂, WeightedHNeg1.toStrongDualCLE_apply, WeightedHNeg1.pair_apply]
    have hL1_eq : ∀ u : WeightedH1 α, L₁ u = energyBilin α u v := fun _ => rfl
    rw [← hL1_eq, ← hL2_eq, ← hcomm1, ← hcomm2]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hL1_eq, hL2_eq, pair_negEllipticDual]
  have hid := weakSolDeriv_integral_identity hα0 hα2 hT (volterraL1L2L T hT g)
    (liftedInit hα0 hα2 z₁) z₀ ht
  rw [← veryWeakSol_def hα0 hα2 hT g z₀ z₁ t] at hid
  have hint_congr :
      ∫ s in (0 : ℝ)..t,
          negEllipticDual hα0 hα2
            (weakSol hα0 hα2 (volterraL1L2L T hT g) (liftedInit hα0 hα2 z₁) z₀ s) =
        ∫ s in (0 : ℝ)..t, negEllipticDual hα0 hα2 (liftedWeakSol hα0 hα2 hT g z₀ z₁ s) :=
    intervalIntegral.integral_congr fun s _ => by rw [liftedWeakSol_def]
  rw [hint_congr] at hid
  have hpair := congrArg (fun w : WeightedHNeg1 α hα0 hα2 => w.pair v) hid
  rw [WeightedHNeg1.pair_ofL2L, WeightedHNeg1.pair_apply, WeightedHNeg1.toDual_sub,
    WeightedHNeg1.toDual_add, sub_apply, add_apply, ← WeightedHNeg1.pair_apply,
    ← WeightedHNeg1.pair_apply, ← WeightedHNeg1.pair_apply,
    WeightedHNeg1.pair_ofL2L, WeightedHNeg1.pair_ofL2L] at hpair
  rw [h1, inner_sub_left]; linarith

private lemma doubleLiftedCand_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2) :
    Set.EqOn (doubleLiftedCand hα0 hα2 hT g z₀ z₁)
      (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) ∧
    Set.EqOn (fun t => (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val)
      (weakSolDeriv hα0 hα2 (volterraL1L2L T hT (volterraL1L2L T hT g))
        (doubleLiftedInit hα0 hα2 z₀) (liftedInit hα0 hα2 z₁).val) (Set.Icc 0 T) := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  have hΦ_weak := weakSol_isWeakSolution hα0 hα2 hT (volterraL1L2L T hT g)
    (liftedInit hα0 hα2 z₁) z₀
  have hcand_sol : IsWeakSolution hα0 hα2 (volterraL1L2L T hT (volterraL1L2L T hT g))
      (doubleLiftedInit hα0 hα2 z₀) (liftedInit hα0 hα2 z₁).val
      (doubleLiftedCand hα0 hα2 hT g z₀ z₁)
      (fun t => (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val) := by
    rw [isWeakSolution_iff]
    have hcont_Φ : ContinuousOn (liftedWeakSol hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) :=
      continuousOn_liftedWeakSol hα0 hα2 hT g z₀ z₁
    have hcont_cand : ContinuousOn (doubleLiftedCand hα0 hα2 hT g z₀ z₁) (Set.Icc 0 T) := by
      have hint : IntegrableOn (liftedWeakSol hα0 hα2 hT g z₀ z₁) (Set.uIcc 0 T) volume := by
        rw [Set.uIcc_of_le hT.le]; exact hcont_Φ.integrableOn_compact isCompact_Icc
      have hc := intervalIntegral.continuousOn_primitive_interval hint
      rw [Set.uIcc_of_le hT.le] at hc
      exact continuousOn_const.add hc
    have hcont_val : ContinuousOn (fun t => (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val)
        (Set.Icc 0 T) :=
      (WeightedH1.valL.continuous.comp_continuousOn hcont_Φ).congr
        fun _ _ => (WeightedH1.valL_apply _).symm
    refine ⟨hcont_cand, hcont_val, ?_, by simp [doubleLiftedCand], ?_⟩
    · intro t ht
      simp only [doubleLiftedCand, WeightedH1.val_add]
      congr 1
      have hint := (hcont_Φ.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc
        (μ := volume) ht.1
      simpa only [WeightedH1.valL_apply] using
        (WeightedH1.valL.intervalIntegral_comp_comm hint).symm
    · intro φ φ_t hφ
      have hφ' := isWeakTestFun_iff.mp hφ
      have hderiv_val : ∀ t ∈ Set.Ioo 0 T,
          HasDerivAt (fun s => (liftedWeakSol hα0 hα2 hT g z₀ z₁ s).val)
            (veryWeakSol hα0 hα2 hT g z₀ z₁ t) t := fun t ht => by
        have hd := (hΦ_weak.hasDerivWithinAt_val (Set.Ioo_subset_Icc_self ht)).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)
        simpa only [← liftedWeakSol_def hα0 hα2 hT g z₀ z₁, ← veryWeakSol_def hα0 hα2 hT g z₀ z₁]
          using hd
      have hibp := integral_inner_ibp_time hT hcont_val
        (continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁) hderiv_val hφ'.2.1
      have h1 : ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, (φ t).val⟫_ℝ =
          -(∫ s in timeIoo T, ⟪(liftedWeakSol hα0 hα2 hT g z₀ z₁ s).val, φ_t s⟫_ℝ) -
            ⟪(liftedInit hα0 hα2 z₁).val, (φ 0).val⟫_ℝ := by
        have hL : ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, (φ t).val⟫_ℝ =
            ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, -(∫ s in t..T, φ_t s)⟫_ℝ :=
          setIntegral_congr_fun measurableSet_Ioo fun t ht => by
            rw [hφ'.2.2 t (Set.Ioo_subset_Icc_self ht)]
        rw [hL, hibp, ← hφ'.2.2 0 ⟨le_rfl, hT.le⟩, liftedWeakSol_zero_time]
      have h2 : ∫ t in timeIoo T,
          (-⟪(liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val, φ_t t⟫_ℝ +
            energyBilin α (doubleLiftedCand hα0 hα2 hT g z₀ z₁ t) (φ t)) =
          (∫ t in timeIoo T, -⟪(liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val, φ_t t⟫_ℝ) +
          (∫ t in timeIoo T, ⟪volterraFun (volterraL1L2L T hT g) t, (φ t).val⟫_ℝ) -
          ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, (φ t).val⟫_ℝ := by
        have hmem_v := memLp_two_of_continuousOn_lift hcont_val
        have hint_a : IntegrableOn
            (fun t => -⟪(liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val, φ_t t⟫_ℝ) (timeIoo T) volume :=
          ((hmem_v.norm.integrable_mul hφ'.2.1.norm).mono'
            (hmem_v.aestronglyMeasurable.inner hφ'.2.1.aestronglyMeasurable)
            (ae_of_all _ fun _ => abs_real_inner_le_norm _ _)).neg
        have hint_b : IntegrableOn
            (fun t => ⟪volterraFun (volterraL1L2L T hT g) t, (φ t).val⟫_ℝ) (timeIoo T) volume :=
          (((continuousOn_volterraFun hT (volterraL1L2L T hT g)).inner
            (hφ.continuousOn_val hT.le)).integrableOn_compact isCompact_Icc).mono_set
            Set.Ioo_subset_Icc_self
        have hint_ab : IntegrableOn
            (fun t => -⟪(liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val, φ_t t⟫_ℝ +
              ⟪volterraFun (volterraL1L2L T hT g) t, (φ t).val⟫_ℝ) (timeIoo T) volume :=
          hint_a.add hint_b
        have hint_c : IntegrableOn
            (fun t => ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, (φ t).val⟫_ℝ) (timeIoo T) volume :=
          (((continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁).inner
            (hφ.continuousOn_val hT.le)).integrableOn_compact isCompact_Icc).mono_set
            Set.Ioo_subset_Icc_self
        rw [← integral_add hint_a hint_b, ← integral_sub hint_ab hint_c]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [doubleLiftedCand_energyBilin hα0 hα2 hT g z₀ z₁ (Set.Ioo_subset_Icc_self ht) (φ t),
          inner_sub_left]; ring
      have h3 : ∫ t in timeIoo T, ⟪volterraFun (volterraL1L2L T hT g) t, (φ t).val⟫_ℝ =
          ∫ t in timeIoo T, ⟪volterraL1L2L T hT (volterraL1L2L T hT g) t, (φ t).val⟫_ℝ := by
        refine integral_congr_ae ?_
        filter_upwards [volterraL1L2L_ae hT (volterraL1L2L T hT g)] with t ht; rw [ht]
      rw [h2, integral_neg, h1, h3]; ring
  exact isWeakSolution_unique hα0 hα2 hT hcand_sol
    (weakSol_isWeakSolution hα0 hα2 hT (volterraL1L2L T hT (volterraL1L2L T hT g))
      (doubleLiftedInit hα0 hα2 z₀) (liftedInit hα0 hα2 z₁).val)

theorem doubleLiftedWeakSolDeriv_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    weakSolDeriv hα0 hα2 (volterraL1L2L T hT (volterraL1L2L T hT g))
      (doubleLiftedInit hα0 hα2 z₀) (liftedInit hα0 hα2 z₁).val t =
      (liftedWeakSol hα0 hα2 hT g z₀ z₁ t).val :=
  ((doubleLiftedCand_eq hα0 hα2 hT g z₀ z₁).2 ht).symm

theorem doubleLiftedWeakSol_eq_integral {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).val =
      (doubleLiftedInit hα0 hα2 z₀).val +
        ∫ s in (0 : ℝ)..t, (liftedWeakSol hα0 hα2 hT g z₀ z₁ s).val := by
  have h1 := (isWeakSolution_iff.mp
    (weakSol_isWeakSolution hα0 hα2 hT (volterraL1L2L T hT (volterraL1L2L T hT g))
      (doubleLiftedInit hα0 hα2 z₀) (liftedInit hα0 hα2 z₁).val)).2.2.1 t ht
  change (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t).val = _ at h1
  rw [h1]; congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht.1] at hs
  exact doubleLiftedWeakSolDeriv_eq hα0 hα2 hT g z₀ z₁ ⟨hs.1, hs.2.trans ht.2⟩

theorem doubleLiftedWeakSol_mem_opDomain {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t ∈ opDomain α := by
  rw [← (doubleLiftedCand_eq hα0 hα2 hT g z₀ z₁).1 ht, mem_opDomain_iff]
  exact ⟨volterraFun (volterraL1L2L T hT g) t - veryWeakSol hα0 hα2 hT g z₀ z₁ t,
    doubleLiftedCand_energyBilin hα0 hα2 hT g z₀ z₁ ht⟩

theorem opApply_doubleLiftedWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    opApply hα0 ⟨doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t,
      doubleLiftedWeakSol_mem_opDomain hα0 hα2 hT g z₀ z₁ ht⟩ =
      volterraFun (volterraL1L2L T hT g) t - veryWeakSol hα0 hα2 hT g z₀ z₁ t := by
  symm
  refine eq_opApply hα0 fun v => ?_
  change energyBilin α (doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t) v = _
  rw [← (doubleLiftedCand_eq hα0 hα2 hT g z₀ z₁).1 ht]
  exact doubleLiftedCand_energyBilin hα0 hα2 hT g z₀ z₁ ht v

theorem norm_opApply_doubleLiftedWeakSol_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2),
        ∀ t (ht : t ∈ Set.Icc 0 T),
          ‖opApply hα0 ⟨doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ t,
            doubleLiftedWeakSol_mem_opDomain hα0 hα2 hT g z₀ z₁ ht⟩‖ ≤
            C * (‖g‖ + ‖z₀‖ + ‖z₁‖) := by
  refine ⟨max (2 * T) 1, by positivity, fun g z₀ z₁ t ht => ?_⟩
  rw [opApply_doubleLiftedWeakSol hα0 hα2 hT g z₀ z₁ ht]
  have h1 : ‖volterraFun (volterraL1L2L T hT g) t‖ ≤ T * ‖g‖ :=
    le_trans (norm_volterraFun_le _ ht) (norm_volterraL1L2L_le hT g)
  have h2 : ‖veryWeakSol hα0 hα2 hT g z₀ z₁ t‖ ≤ ‖z₁‖ + ‖z₀‖ + T * ‖g‖ :=
    norm_veryWeakSol_le hα0 hα2 hT g z₀ z₁ ht
  have htri := norm_sub_le (volterraFun (volterraL1L2L T hT g) t)
    (veryWeakSol hα0 hα2 hT g z₀ z₁ t)
  have hC1 : 2 * T ≤ max (2 * T) 1 := le_max_left _ _
  have hC2 : (1 : ℝ) ≤ max (2 * T) 1 := le_max_right _ _
  nlinarith [norm_nonneg g, norm_nonneg z₀, norm_nonneg z₁]

/-! ### Section 4: Weak Boundedness and Weak-* Convergence Helpers for Theorem 3.1 -/

/-- A family `x ε` converging weakly along `𝓝[>] 0` in a real normed space is eventually norm
bounded. -/
theorem eventually_norm_le_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {x₀ : E}
    (hx : Tendsto (fun ε => toWeakSpace ℝ E (x ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ E x₀))) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖x ε‖ ≤ M := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ ε : ℝ, ε ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ∧
      (n : ℝ) + 1 < ‖x ε‖ := by
    intro n
    have hne := h ((n : ℝ) + 1) (by positivity)
    by_contra hle
    push Not at hle
    exact hne (Filter.eventually_of_mem
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
      fun ε hε => not_lt.mpr (hle ε hε))
  choose ε hε_mem hε_gt using hex
  have hε_tendsto : Tendsto ε atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨squeeze_zero (fun n => (hε_mem n).1.le) (fun n => (hε_mem n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n => (hε_mem n).1⟩
  have hbdd := (hx.comp hε_tendsto).isBounded_range_of_toWeakSpace
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hbdd
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle : ‖x (ε n)‖ ≤ C := by
    have hm := hC ⟨n, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hm
  linarith [hε_gt n]

private lemma integrableOn_inner_veryWeakSol {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (F : L1L2Space T) :
    IntegrableOn (fun t => ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, F t⟫_ℝ) (timeIoo T) volume := by
  have hF_int : IntegrableOn (F : ℝ → L2Unit) (timeIoo T) volume := (Lp.memLp F).integrable le_rfl
  refine (hF_int.norm.const_mul (‖z₁‖ + ‖z₀‖ + T * ‖g‖)).mono'
    ((((continuousOn_veryWeakSol hα0 hα2 hT g z₀ z₁).mono
      Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).inner
      hF_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right
      (norm_veryWeakSol_le hα0 hα2 hT g z₀ z₁ (Set.Ioo_subset_Icc_self ht))
      (norm_nonneg _))

private lemma abs_integral_inner_veryWeakSol_le {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {T : ℝ} (hT : 0 < T) (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2)
    (F : L1L2Space T) :
    ‖∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, F t⟫_ℝ‖ ≤
      (‖z₁‖ + ‖z₀‖ + T * ‖g‖) * ‖F‖ := by
  have hF_int : IntegrableOn (F : ℝ → L2Unit) (timeIoo T) volume := (Lp.memLp F).integrable le_rfl
  calc ‖∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, F t⟫_ℝ‖
      ≤ ∫ t in timeIoo T, ‖⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, F t⟫_ℝ‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in timeIoo T, (‖z₁‖ + ‖z₀‖ + T * ‖g‖) * ‖F t‖ := by
        refine integral_mono_ae (integrableOn_inner_veryWeakSol hα0 hα2 hT g z₀ z₁ F).norm
          (hF_int.norm.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right
            (norm_veryWeakSol_le hα0 hα2 hT g z₀ z₁ (Set.Ioo_subset_Icc_self ht))
            (norm_nonneg _))
    _ = (‖z₁‖ + ‖z₀‖ + T * ‖g‖) * ‖F‖ := by
        rw [integral_const_mul, ← L1.norm_eq_integral_norm F]

private lemma tendsto_dual_of_tendsto_toWeakSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : ℝ → E} {x₀ : E}
    (hx : Tendsto (fun ε => toWeakSpace ℝ E (x ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ E x₀))) (ℓ : StrongDual ℝ E) :
    Tendsto (fun ε => ℓ (x ε)) (𝓝[>] (0 : ℝ)) (𝓝 (ℓ x₀)) :=
  (WeakBilin.eval_continuous (B := (topDualPairing ℝ E).flip) ℓ).continuousAt.tendsto.comp hx

/-- Weak-* convergence in `L^\infty(0, T; L^2(0, 1))` of very weak solutions under weak
convergence of the data `(h_ε, φ⁰_ε, φ¹_ε)` (`arXiv:2209.02108`, line 484). -/
theorem veryWeakSol_weakStar_tendsto {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {T : ℝ} (hT : 0 < T)
    {hε : ℝ → L1L2Space T} {h : L1L2Space T}
    {φ₀ε : ℝ → L2Unit} {φ₀ : L2Unit}
    {φ₁ε : ℝ → WeightedHNeg1 α hα0 hα2} {φ₁ : WeightedHNeg1 α hα0 hα2}
    (hh : Tendsto (fun ε => toWeakSpace ℝ (L1L2Space T) (hε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ (L1L2Space T) h)))
    (hφ₀ : Tendsto (fun ε => toWeakSpace ℝ L2Unit (φ₀ε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ L2Unit φ₀)))
    (hφ₁ : Tendsto (fun ε => toWeakSpace ℝ (WeightedHNeg1 α hα0 hα2) (φ₁ε ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (toWeakSpace ℝ (WeightedHNeg1 α hα0 hα2) φ₁)))
    (F : L1L2Space T) :
    Tendsto (fun ε => ∫ t in timeIoo T,
        ⟪veryWeakSol hα0 hα2 hT (hε ε) (φ₀ε ε) (φ₁ε ε) t, F t⟫_ℝ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT h φ₀ φ₁ t, F t⟫_ℝ)) := by
  let ℓ₁ : StrongDual ℝ (L1L2Space T) :=
    LinearMap.mkContinuous
      { toFun := fun g => ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g 0 0 t, F t⟫_ℝ
        map_add' := fun g₁ g₂ => by
          rw [← integral_add (integrableOn_inner_veryWeakSol hα0 hα2 hT g₁ 0 0 F)
            (integrableOn_inner_veryWeakSol hα0 hα2 hT g₂ 0 0 F)]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hadd := veryWeakSol_add hα0 hα2 hT g₁ g₂ 0 0 0 0 ht.2.le
          simp only [add_zero] at hadd
          rw [hadd, inner_add_left]
        map_smul' := fun c g => by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hsmul := veryWeakSol_smul hα0 hα2 hT c g 0 0 ht.2.le
          simp only [smul_zero] at hsmul
          rw [hsmul, inner_smul_left, conj_trivial] }
      (T * ‖F‖) fun g => by
        have hb := abs_integral_inner_veryWeakSol_le hα0 hα2 hT g 0 0 F
        simpa [norm_zero, mul_comm, mul_left_comm, mul_assoc] using hb
  let ℓ₂ : StrongDual ℝ L2Unit :=
    LinearMap.mkContinuous
      { toFun := fun z₀ => ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT 0 z₀ 0 t, F t⟫_ℝ
        map_add' := fun z₀₁ z₀₂ => by
          rw [← integral_add (integrableOn_inner_veryWeakSol hα0 hα2 hT 0 z₀₁ 0 F)
            (integrableOn_inner_veryWeakSol hα0 hα2 hT 0 z₀₂ 0 F)]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hadd := veryWeakSol_add hα0 hα2 hT 0 0 z₀₁ z₀₂ 0 0 ht.2.le
          simp only [add_zero] at hadd
          rw [hadd, inner_add_left]
        map_smul' := fun c z₀ => by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hsmul := veryWeakSol_smul hα0 hα2 hT c 0 z₀ 0 ht.2.le
          simp only [smul_zero] at hsmul
          rw [hsmul, inner_smul_left, conj_trivial] }
      ‖F‖ fun z₀ => by
        have hb := abs_integral_inner_veryWeakSol_le hα0 hα2 hT 0 z₀ 0 F
        simpa [norm_zero, mul_comm] using hb
  let ℓ₃ : StrongDual ℝ (WeightedHNeg1 α hα0 hα2) :=
    LinearMap.mkContinuous
      { toFun := fun z₁ => ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT 0 0 z₁ t, F t⟫_ℝ
        map_add' := fun z₁₁ z₁₂ => by
          rw [← integral_add (integrableOn_inner_veryWeakSol hα0 hα2 hT 0 0 z₁₁ F)
            (integrableOn_inner_veryWeakSol hα0 hα2 hT 0 0 z₁₂ F)]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hadd := veryWeakSol_add hα0 hα2 hT 0 0 0 0 z₁₁ z₁₂ ht.2.le
          simp only [add_zero] at hadd
          rw [hadd, inner_add_left]
        map_smul' := fun c z₁ => by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hsmul := veryWeakSol_smul hα0 hα2 hT c 0 0 z₁ ht.2.le
          simp only [smul_zero] at hsmul
          rw [hsmul, inner_smul_left, conj_trivial] }
      ‖F‖ fun z₁ => by
        have hb := abs_integral_inner_veryWeakSol_le hα0 hα2 hT 0 0 z₁ F
        simpa [norm_zero, mul_comm] using hb
  have hdecomp : ∀ (g : L1L2Space T) (z₀ : L2Unit) (z₁ : WeightedHNeg1 α hα0 hα2),
      ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, F t⟫_ℝ = ℓ₁ g + ℓ₂ z₀ + ℓ₃ z₁ := by
    intro g z₀ z₁
    have h12 : IntegrableOn
        (fun t => ⟪veryWeakSol hα0 hα2 hT g 0 0 t, F t⟫_ℝ +
          ⟪veryWeakSol hα0 hα2 hT 0 z₀ 0 t, F t⟫_ℝ) (timeIoo T) volume :=
      (integrableOn_inner_veryWeakSol hα0 hα2 hT g 0 0 F).add
        (integrableOn_inner_veryWeakSol hα0 hα2 hT 0 z₀ 0 F)
    change ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g z₀ z₁ t, F t⟫_ℝ =
      (∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT g 0 0 t, F t⟫_ℝ) +
      (∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT 0 z₀ 0 t, F t⟫_ℝ) +
      ∫ t in timeIoo T, ⟪veryWeakSol hα0 hα2 hT 0 0 z₁ t, F t⟫_ℝ
    rw [← integral_add (integrableOn_inner_veryWeakSol hα0 hα2 hT g 0 0 F)
      (integrableOn_inner_veryWeakSol hα0 hα2 hT 0 z₀ 0 F),
      ← integral_add h12 (integrableOn_inner_veryWeakSol hα0 hα2 hT 0 0 z₁ F)]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1 := veryWeakSol_add hα0 hα2 hT g 0 0 z₀ 0 0 ht.2.le
    have h2 := veryWeakSol_add hα0 hα2 hT (g + 0) 0 (0 + z₀) 0 0 z₁ ht.2.le
    simp only [add_zero, zero_add] at h1 h2
    rw [h2, h1, inner_add_left, inner_add_left]
  simp_rw [hdecomp]
  exact ((tendsto_dual_of_tendsto_toWeakSpace hh ℓ₁).add
    (tendsto_dual_of_tendsto_toWeakSpace hφ₀ ℓ₂)).add
    (tendsto_dual_of_tendsto_toWeakSpace hφ₁ ℓ₃)

end Papers.arxiv_2209_02108
