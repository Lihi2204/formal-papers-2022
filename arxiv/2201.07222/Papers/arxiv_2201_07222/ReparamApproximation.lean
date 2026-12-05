module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Mariconda, "Avoidance of the
   Lavrentiev gap for one-dimensional non autonomous functionals with state constraints",
   arXiv:2201.07222 (v1), https://arxiv.org/abs/2201.07222. Original paper copyright (c) 2022
   Carlo Mariconda, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2201_07222.ChangeOfVariables

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Reparametrization `Lᵖ` and `L¹` Approximation (Lemma 4.3) and Sharpness Counterexample

This module formalizes Lemma 4.3 (`\label{lemma:approx100}`, Section 4.2) of Carlo Mariconda,
*Avoidance of the Lavrentiev gap for one-dimensional non autonomous functionals with state
constraints* (`arXiv:2201.07222v1`), together with its `Lᵖ` preimage generalization used in
Section 4.3 and a smooth rational counterexample on `[0, 1]` showing why the printed uniform
sup-norm hypothesis `(‖ψ_ν‖_∞)_ν` must be repaired to a uniform Lipschitz bound on the inverses
`ψ_ν` (matching what the paper's proof actually uses: `K ≥ L_{ψ_ν}`, `(φ_ν)' ≥ 1/K` a.e.), all
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.07222».memLp_comp_and_integral_rpow_le_of_lipschitz_inv`:
  pullback `Lᵖ` membership and integral norm bound under a reparametrization with `K`-Lipschitz
  restricted inverse.
* `Papers.«arxiv-2201.07222».tendsto_integral_norm_comp_sub_rpow_on_preimage`:
  general `Lᵖ` (`0 < p`) approximation on `Icc t T ∩ (φ ν) ⁻¹' Icc t T` covering both bijective
  reparametrizations (Claim 2 / Lemma 4.3) and surjective-onto-`[t, T]` reparametrizations
  (Claim 1 of Theorem 3.2).
* `Papers.«arxiv-2201.07222».tendsto_eLpNorm_comp_sub_of_uniform_lipschitz_inv`,
  `Papers.«arxiv-2201.07222».tendsto_L1_comp_of_uniform_lipschitz_inv`:
  repaired `Lᵖ` and `L¹` Lemma 4.3 for bijections `φ ν : [t, T] → [t, T]` with uniformly
  `K`-Lipschitz inverses `ψ ν`.
* `Papers.«arxiv-2201.07222».exists_counterexample_printed_lemma_approx100`:
  smooth rational counterexample on `[0, 1]` with `f(s) = s^{-3/4}` where `(‖ψ_ν‖_∞)_ν ≤ 1` holds
  and `φ_ν → id` uniformly, yet `‖f ∘ φ_ν - f‖₁ → +∞`.

## Source correspondence

* Section 4.2, Lemma 4.3 (`\label{lemma:approx100}`):
  `tendsto_L1_comp_of_uniform_lipschitz_inv`,
  `tendsto_eLpNorm_comp_sub_of_uniform_lipschitz_inv`,
  `tendsto_integral_norm_comp_sub_rpow_on_preimage`,
  `memLp_comp_and_integral_rpow_le_of_lipschitz_inv`.

## Formalization notes

* Lemma 4.3 (`\label{lemma:approx100}`, Section 4.2, line 964 of `Lavrentiev_1DIM_CONVEX2.tex`,
  `arXiv:2201.07222v1`): the statement writes "each inverse `ψ_ν` of `φ_ν` is Lipschitz continuous,
  with `(‖ψ_ν‖_∞)_ν` bounded", whereas line 976 of the proof explicitly invokes a uniform Lipschitz
  constant `K` of `ψ_ν` (`K ≥ L_{ψ_ν}`, `(φ_ν)' ≥ 1/K > 0` a.e.). Since every bijection of `[t, T]`
  automatically satisfies `‖ψ_ν‖_∞ ≤ max(|t|, |T|)` independently of `ν`, `(‖ψ_ν‖_∞)_ν` bounded is
  automatic and insufficient; `exists_counterexample_printed_lemma_approx100` provides a smooth
  counterexample on `[0, 1]` and `tendsto_L1_comp_of_uniform_lipschitz_inv` proves the sharp repair
  under a uniform Lipschitz constant `K`. See `Papers/arxiv-2201.07222/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_07222

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

section Approximation

private lemma rpow_norm_add_three_le {E : Type*} [SeminormedAddCommGroup E]
    (a b c : E) {p : ℝ} (hp : 0 ≤ p) :
    ‖a + b + c‖ ^ p ≤ (3 : ℝ) ^ p * (‖a‖ ^ p + ‖b‖ ^ p + ‖c‖ ^ p) := by
  let M := max ‖a‖ (max ‖b‖ ‖c‖)
  have hM0 : 0 ≤ M := (norm_nonneg a).trans (le_max_left _ _)
  have hsum : ‖a + b + c‖ ≤ 3 * M := by
    linarith [norm_add_le (a + b) c, norm_add_le a b, le_max_left ‖a‖ (max ‖b‖ ‖c‖),
      (le_max_left ‖b‖ ‖c‖).trans (le_max_right ‖a‖ _),
      (le_max_right ‖b‖ ‖c‖).trans (le_max_right ‖a‖ _)]
  have h1 := (Real.rpow_le_rpow (norm_nonneg _) hsum hp).trans_eq
    (Real.mul_rpow (by positivity) hM0)
  have h2 : M ^ p ≤ ‖a‖ ^ p + ‖b‖ ^ p + ‖c‖ ^ p := by
    have ha0 : 0 ≤ ‖a‖ ^ p := by positivity
    have hb0 : 0 ≤ ‖b‖ ^ p := by positivity
    have hc0 : 0 ≤ ‖c‖ ^ p := by positivity
    rcases max_choice ‖a‖ (max ‖b‖ ‖c‖) with hMa | hMbc
    · rw [show M = ‖a‖ from hMa]; linarith
    · rw [show M = max ‖b‖ ‖c‖ from hMbc]
      rcases max_choice ‖b‖ ‖c‖ with hMb | hMc <;> [rw [hMb]; rw [hMc]] <;> linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma preimage_Icc_eq_and_ae_one_le_mul_deriv {φ ψ : ℝ → ℝ} {t T : ℝ} {K : ℝ≥0}
    (htT : t ≤ T) (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hφ_deriv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv φ τ)
    (hφ_surj : Icc t T ⊆ φ '' Icc t T)
    (hleft : LeftInvOn ψ φ (Icc t T ∩ φ ⁻¹' Icc t T))
    (hlip : LipschitzOnWith K ψ (Icc t T)) :
    let ψ₀ := reparamInvOn φ t T
    ψ₀ t ∈ Icc t T ∧ ψ₀ T ∈ Icc t T ∧ ψ₀ t ≤ ψ₀ T ∧
      Icc t T ∩ φ ⁻¹' Icc t T = Icc (ψ₀ t) (ψ₀ T) ∧
      BijOn φ (Icc (ψ₀ t) (ψ₀ T)) (Icc t T) ∧
      (∀ᵐ τ ∂volume.restrict (Icc (ψ₀ t) (ψ₀ T)), 1 ≤ (K : ℝ) * deriv φ τ) := by
  intro ψ₀
  have hsub : Icc t T ⊆ Icc (φ t) (φ T) :=
    hφ_surj.trans (image_Icc_eq_of_ac_ae_deriv_pos htT hφ_ac hφ_deriv).subset
  obtain ⟨ha, hb, hab, hpre, hbij, -⟩ :=
    preimage_Icc_eq_Icc_reparamInvOn htT htT hφ_ac hφ_deriv hsub
  refine ⟨ha, hb, hab, hpre, hbij, ?_⟩
  rcases hab.eq_or_lt with heq | hlt
  · change ψ₀ t = ψ₀ T at heq
    rw [heq, Icc_self, Measure.restrict_zero_set (measure_singleton _)]; simp
  · rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_of_ae hφ_ac.ae_differentiableAt,
      ae_restrict_of_ae_restrict_of_subset
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)) hφ_deriv,
      ae_restrict_mem measurableSet_Ioo] with τ hdiff hpos hτ_Ioo
    have hτ_Icc : τ ∈ Icc (ψ₀ t) (ψ₀ T) := Ioo_subset_Icc_self hτ_Ioo
    have hτ_uIcc : τ ∈ uIcc t T := uIcc_of_le htT ▸ ⟨ha.1.trans hτ_Icc.1, hτ_Icc.2.trans hb.2⟩
    have hslope : Tendsto (fun x ↦ (K : ℝ) * |slope φ τ x|) (𝓝[≠] τ)
        (𝓝 ((K : ℝ) * |deriv φ τ|)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hdiff hτ_uIcc).hasDerivAt).abs).const_mul (K : ℝ)
    have hev : ∀ᶠ x in 𝓝[≠] τ, 1 ≤ (K : ℝ) * |slope φ τ x| := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hτ_Ioo.1 hτ_Ioo.2),
        self_mem_nhdsWithin] with x hx_Ioo hx_ne
      have hx_pre : x ∈ Icc t T ∩ φ ⁻¹' Icc t T := hpre.symm ▸ Ioo_subset_Icc_self hx_Ioo
      have hτ_pre : τ ∈ Icc t T ∩ φ ⁻¹' Icc t T := hpre.symm ▸ hτ_Icc
      have hdist := hlip.dist_le_mul (φ x) hx_pre.2 (φ τ) hτ_pre.2
      rw [hleft hx_pre, hleft hτ_pre, Real.dist_eq, Real.dist_eq] at hdist
      rw [slope_def_field, abs_div, ← mul_div_assoc,
        one_le_div (abs_pos.mpr (sub_ne_zero.mpr hx_ne))]
      exact hdist
    have hle := ge_of_tendsto hslope hev
    rwa [abs_of_pos hpos] at hle

/-- Pullback `Lᵖ` membership and integral norm bound under a reparametrization with `K`-Lipschitz
inverse. -/
theorem memLp_comp_and_integral_rpow_le_of_lipschitz_inv
    {E : Type*} [NormedAddCommGroup E] {φ ψ : ℝ → ℝ} {t T p : ℝ} {K : ℝ≥0}
    (htT : t ≤ T) (hp : 0 < p) (hφ_ac : AbsolutelyContinuousOnInterval φ t T)
    (hφ_deriv : ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv φ τ)
    (hφ_surj : Icc t T ⊆ φ '' Icc t T)
    (hleft : LeftInvOn ψ φ (Icc t T ∩ φ ⁻¹' Icc t T))
    (hlip : LipschitzOnWith K ψ (Icc t T))
    {h : ℝ → E} (hh : MemLp h (ENNReal.ofReal p) (volume.restrict (Icc t T))) :
    MemLp (fun τ ↦ h (φ τ)) (ENNReal.ofReal p) (volume.restrict (Icc t T ∩ φ ⁻¹' Icc t T)) ∧
      (∫ τ in Icc t T ∩ φ ⁻¹' Icc t T, ‖h (φ τ)‖ ^ p) ≤
        (K : ℝ) * ∫ s in Icc t T, ‖h s‖ ^ p := by
  let a := reparamInvOn φ t T t
  let b := reparamInvOn φ t T T
  obtain ⟨ha, hb, hab, hpre, hbij, hK_deriv⟩ :=
    preimage_Icc_eq_and_ae_one_le_mul_deriv htT hφ_ac hφ_deriv hφ_surj hleft hlip
  have hφ_ac_sub : AbsolutelyContinuousOnInterval φ a b :=
    hφ_ac.mono (by rw [uIcc_of_le hab, uIcc_of_le htT]; exact Icc_subset_Icc ha.1 hb.2)
  have hφ_deriv_sub : ∀ᵐ τ ∂volume.restrict (Icc a b), 0 < deriv φ τ :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha.1 hb.2) hφ_deriv
  have hpre_sub : Icc a b ∩ φ ⁻¹' Icc t T = Icc a b := inter_eq_left.mpr hbij.mapsTo
  rw [hpre]
  have haesm_comp : AEStronglyMeasurable (fun τ ↦ h (φ τ)) (volume.restrict (Icc a b)) := by
    have haesm0 := aestronglyMeasurable_comp_of_ac_bijOn hab htT hφ_ac_sub hbij hφ_deriv_sub
      Subset.rfl hh.aestronglyMeasurable
    rwa [hpre_sub] at haesm0
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hlint_le : ∫⁻ τ in Icc a b, ‖h (φ τ)‖ₑ ^ p ≤
      ENNReal.ofReal (K : ℝ) * ∫⁻ s in Icc t T, ‖h s‖ₑ ^ p := by
    rw [setLIntegral_eq_of_ac_bijOn hab htT hφ_ac_sub hbij hφ_deriv_sub Subset.rfl, hpre_sub,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (hK_deriv.mono fun τ hK ↦ ?_)
    have hK_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (K : ℝ) * ENNReal.ofReal (deriv φ τ) := by
      rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg K)]; exact ENNReal.one_le_ofReal.mpr hK
    calc
      ‖h (φ τ)‖ₑ ^ p = ‖h (φ τ)‖ₑ ^ p * 1 := (mul_one _).symm
      _ ≤ ‖h (φ τ)‖ₑ ^ p * (ENNReal.ofReal (K : ℝ) * ENNReal.ofReal (deriv φ τ)) := by gcongr
      _ = ENNReal.ofReal (K : ℝ) * (‖h (φ τ)‖ₑ ^ p * ENNReal.ofReal (deriv φ τ)) := by ring
  have hmemLp : MemLp (fun τ ↦ h (φ τ)) (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
    change eLpNorm (fun τ ↦ h (φ τ)) (ENNReal.ofReal p) (volume.restrict (Icc a b)) < ∞
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top haesm_comp,
      ENNReal.toReal_ofReal hp.le]
    have hlt_top : ∫⁻ s in Icc t T, ‖h s‖ₑ ^ p < ∞ := by
      have hfin := hh.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        hh.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hfin
      exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)).mp hfin
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le)
      ((hlint_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt_top)).ne)
  refine ⟨hmemLp, ?_⟩
  have hint_rhs : IntegrableOn (fun s ↦ ‖h s‖ ^ p) (Icc t T) volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp.le] using
      hh.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have hint_lhs : IntegrableOn (fun τ ↦ ‖h (φ τ)‖ ^ p) (Icc a b) volume := by
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp.le] using
      hmemLp.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have hint_jac : IntegrableOn (fun τ ↦ deriv φ τ * ‖h (φ τ)‖ ^ p) (Icc a b) volume := by
    have hi := (integrableOn_iff_of_ac_bijOn hab htT hφ_ac_sub hbij hφ_deriv_sub Subset.rfl
      (f := fun s ↦ ‖h s‖ ^ p)).mp hint_rhs
    rwa [hpre_sub] at hi
  rw [setIntegral_eq_of_ac_bijOn hab htT hφ_ac_sub hbij hφ_deriv_sub Subset.rfl, hpre_sub,
    ← integral_const_mul]
  refine integral_mono_ae hint_lhs (hint_jac.const_mul (K : ℝ)) (hK_deriv.mono fun τ hK ↦ ?_)
  have hrp0 : 0 ≤ ‖h (φ τ)‖ ^ p := by positivity
  calc
    ‖h (φ τ)‖ ^ p = 1 * ‖h (φ τ)‖ ^ p := (one_mul _).symm
    _ ≤ ((K : ℝ) * deriv φ τ) * ‖h (φ τ)‖ ^ p := mul_le_mul_of_nonneg_right hK hrp0
    _ = (K : ℝ) * (deriv φ τ • ‖h (φ τ)‖ ^ p) := by simp [smul_eq_mul, mul_assoc]

/-- General `Lᵖ` (`0 < p`) approximation under reparametrizations (covering both Lemma 4.3 when
`BijOn (φ ν) (Icc t T) (Icc t T)` and Claim 1 of Section 4.3 where `Icc t T ⊆ φ ν '' Icc t T`):
if `f ∈ Lᵖ([t, T]; E)`, each `φ ν` is absolutely continuous on `[t, T]` with `0 < deriv (φ ν)` a.e.
and `Icc t T ⊆ φ ν '' Icc t T`, the restricted inverses `ψ ν` are uniformly `K`-Lipschitz on
`[t, T]`, and `φ ν → id` uniformly on `[t, T]`, then
`∫ τ in Icc t T ∩ (φ ν) ⁻¹' Icc t T, ‖f (φ ν τ) - f τ‖ ^ p → 0`. -/
theorem tendsto_integral_norm_comp_sub_rpow_on_preimage
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t T p : ℝ} (htT : t ≤ T) (hp : 0 < p)
    {f : ℝ → E} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Icc t T)))
    {φ ψ : ℕ → ℝ → ℝ} {K : ℝ≥0}
    (hφ_ac : ∀ ν, AbsolutelyContinuousOnInterval (φ ν) t T)
    (hφ_deriv : ∀ ν, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ ν) τ)
    (hφ_surj : ∀ ν, Icc t T ⊆ φ ν '' Icc t T)
    (hleft : ∀ ν, LeftInvOn (ψ ν) (φ ν) (Icc t T ∩ (φ ν) ⁻¹' Icc t T))
    (hlip : ∀ ν, LipschitzOnWith K (ψ ν) (Icc t T))
    (hφ_unif : TendstoUniformlyOn φ id atTop (Icc t T)) :
    Tendsto (fun ν ↦ ∫ τ in Icc t T ∩ (φ ν) ⁻¹' Icc t T, ‖f (φ ν τ) - f τ‖ ^ p)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := (3 : ℝ) ^ p * ((K : ℝ) + 2)
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let f_ext : ℝ → E := (Icc t T).indicator f
  have hf_ext : MemLp f_ext (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hf
  obtain ⟨g, hg_supp, hg_int_all, hg_cont, hg_mem⟩ :=
    MeasureTheory.MemLp.exists_hasCompactSupport_integral_rpow_sub_le hp hf_ext hδ_pos
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hg_mem_Icc : MemLp g (ENNReal.ofReal p) (volume.restrict (Icc t T)) := hg_mem.restrict _
  have hfg_int_Icc : (∫ s in Icc t T, ‖f s - g s‖ ^ p) ≤ δ := by
    have heq : ∫ s in Icc t T, ‖f s - g s‖ ^ p = ∫ s in Icc t T, ‖f_ext s - g s‖ ^ p :=
      setIntegral_congr_fun measurableSet_Icc fun s hs ↦ by simp [f_ext, hs]
    have hint_all : Integrable (fun s ↦ ‖f_ext s - g s‖ ^ p) volume := by
      simpa [hp_toReal] using (hf_ext.sub hg_mem).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    exact heq.trans_le ((setIntegral_le_integral hint_all
      (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans hg_int_all)
  have hL_pos : 0 < T - t + 1 := by linarith
  let ηp : ℝ := ε / (4 * (3 : ℝ) ^ p * (T - t + 1))
  have hηp_pos : 0 < ηp := div_pos hε (by positivity)
  let η : ℝ := ηp ^ (1 / p)
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp
    (hg_supp.uniformContinuous_of_continuous hg_cont) η (Real.rpow_pos_of_pos hηp_pos _)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendstoUniformlyOn_iff.mp hφ_unif r hr_pos).exists_forall_of_atTop
  refine ⟨N₀, fun ν hν ↦ ?_⟩
  let D := Icc t T ∩ (φ ν) ⁻¹' Icc t T
  obtain ⟨hmem_comp_f, -⟩ := memLp_comp_and_integral_rpow_le_of_lipschitz_inv htT hp
    (hφ_ac ν) (hφ_deriv ν) (hφ_surj ν) (hleft ν) (hlip ν) hf
  obtain ⟨hmem_comp_g, -⟩ := memLp_comp_and_integral_rpow_le_of_lipschitz_inv htT hp
    (hφ_ac ν) (hφ_deriv ν) (hφ_surj ν) (hleft ν) (hlip ν) hg_mem_Icc
  obtain ⟨hmem_comp_fg, hbound_comp_fg⟩ := memLp_comp_and_integral_rpow_le_of_lipschitz_inv htT hp
    (hφ_ac ν) (hφ_deriv ν) (hφ_surj ν) (hleft ν) (hlip ν) (hf.sub hg_mem_Icc)
  have hsub_meas : volume.restrict D ≤ volume.restrict (Icc t T) :=
    Measure.restrict_mono inter_subset_left le_rfl
  have hf_D : MemLp f (ENNReal.ofReal p) (volume.restrict D) := hf.mono_measure hsub_meas
  have hg_D : MemLp g (ENNReal.ofReal p) (volume.restrict D) := hg_mem_Icc.mono_measure hsub_meas
  have hint_tot : IntegrableOn (fun τ ↦ ‖f (φ ν τ) - f τ‖ ^ p) D volume := by
    simpa [IntegrableOn, hp_toReal] using
      (hmem_comp_f.sub hf_D).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have hint_1 : IntegrableOn (fun τ ↦ ‖f (φ ν τ) - g (φ ν τ)‖ ^ p) D volume := by
    simpa [IntegrableOn, hp_toReal] using
      hmem_comp_fg.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have hint_2 : IntegrableOn (fun τ ↦ ‖g (φ ν τ) - g τ‖ ^ p) D volume := by
    simpa [IntegrableOn, hp_toReal] using
      (hmem_comp_g.sub hg_D).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have hint_3 : IntegrableOn (fun τ ↦ ‖g τ - f τ‖ ^ p) D volume := by
    simpa [IntegrableOn, hp_toReal] using
      (hg_D.sub hf_D).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have h1_le : (∫ τ in D, ‖f (φ ν τ) - g (φ ν τ)‖ ^ p) ≤ (K : ℝ) * δ :=
    hbound_comp_fg.trans (mul_le_mul_of_nonneg_left hfg_int_Icc (NNReal.coe_nonneg K))
  have h2_le : (∫ τ in D, ‖g (φ ν τ) - g τ‖ ^ p) ≤ (T - t) * ηp := by
    have hη_rpow : η ^ p = ηp := by
      rw [← Real.rpow_mul hηp_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    have hfin_D : volume D ≠ ∞ :=
      ((measure_mono inter_subset_left).trans_lt measure_Icc_lt_top).ne
    have hmem_D : ∀ᵐ τ ∂volume.restrict D, τ ∈ Icc t T :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (ae_restrict_mem measurableSet_Icc)
    have hpt : ∀ᵐ τ ∂volume.restrict D, ‖g (φ ν τ) - g τ‖ ^ p ≤ ηp := by
      filter_upwards [hmem_D] with τ hτ
      have hd : dist (φ ν τ) τ < r := by simpa [dist_comm] using hN₀ ν hν τ hτ
      have hnorm_le : ‖g (φ ν τ) - g τ‖ ≤ η :=
        ((dist_eq_norm (g (φ ν τ)) (g τ)).symm.trans_lt (hr_uc hd)).le
      exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hp.le).trans_eq hη_rpow
    calc
      (∫ τ in D, ‖g (φ ν τ) - g τ‖ ^ p) ≤ ∫ _ in D, ηp :=
        integral_mono_ae hint_2 (integrableOn_const (hs := hfin_D)) hpt
      _ ≤ ∫ _ in Icc t T, ηp :=
        setIntegral_mono_set (integrableOn_const (hs := measure_Icc_lt_top.ne))
          (Filter.Eventually.of_forall fun _ ↦ hηp_pos.le)
          (Filter.Eventually.of_forall inter_subset_left)
      _ = (T - t) * ηp := by simp [Real.volume_real_Icc_of_le htT]
  have h3_le : (∫ τ in D, ‖g τ - f τ‖ ^ p) ≤ δ := by
    have heq : (∫ τ in D, ‖g τ - f τ‖ ^ p) = ∫ τ in D, ‖f τ - g τ‖ ^ p :=
      integral_congr_ae (Filter.Eventually.of_forall fun τ ↦ by dsimp only; rw [norm_sub_rev])
    have hint_fg : IntegrableOn (fun s ↦ ‖f s - g s‖ ^ p) (Icc t T) volume := by
      simpa [IntegrableOn, hp_toReal] using
        (hf.sub hg_mem_Icc).integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
    exact heq.trans_le ((setIntegral_mono_set hint_fg
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall inter_subset_left)).trans hfg_int_Icc)
  have hsum_le : (∫ τ in D, ‖f (φ ν τ) - f τ‖ ^ p) ≤
      (3 : ℝ) ^ p * ((∫ τ in D, ‖f (φ ν τ) - g (φ ν τ)‖ ^ p) +
        (∫ τ in D, ‖g (φ ν τ) - g τ‖ ^ p) + (∫ τ in D, ‖g τ - f τ‖ ^ p)) := by
    have hpt : ∀ τ, ‖f (φ ν τ) - f τ‖ ^ p ≤
        (3 : ℝ) ^ p * (‖f (φ ν τ) - g (φ ν τ)‖ ^ p + ‖g (φ ν τ) - g τ‖ ^ p +
          ‖g τ - f τ‖ ^ p) := fun τ ↦ by
      rw [show f (φ ν τ) - f τ =
        (f (φ ν τ) - g (φ ν τ)) + (g (φ ν τ) - g τ) + (g τ - f τ) by abel]
      exact rpow_norm_add_three_le _ _ _ hp.le
    have hadd_int : ∫ τ in D, (‖f (φ ν τ) - g (φ ν τ)‖ ^ p + ‖g (φ ν τ) - g τ‖ ^ p +
        ‖g τ - f τ‖ ^ p) = (∫ τ in D, ‖f (φ ν τ) - g (φ ν τ)‖ ^ p) +
          (∫ τ in D, ‖g (φ ν τ) - g τ‖ ^ p) + (∫ τ in D, ‖g τ - f τ‖ ^ p) :=
      (integral_add (hint_1.add hint_2) hint_3).trans
        (congr_arg (· + _) (integral_add hint_1 hint_2))
    exact (integral_mono hint_tot (((hint_1.add hint_2).add hint_3).const_mul _) hpt).trans_eq
      ((integral_const_mul _ _).trans (congr_arg _ hadd_int))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
  have hCδ : (3 : ℝ) ^ p * ((K : ℝ) * δ + δ) < ε / 2 := by
    have hlt : (3 : ℝ) ^ p * ((K : ℝ) + 1) < C := by dsimp [C]; gcongr; linarith
    calc
      (3 : ℝ) ^ p * ((K : ℝ) * δ + δ) = ((3 : ℝ) ^ p * ((K : ℝ) + 1)) * δ := by ring
      _ < C * δ := mul_lt_mul_of_pos_right hlt hδ_pos
      _ = ε / 2 := by dsimp [δ]; field_simp [hC_pos.ne']
  have hη_term : (3 : ℝ) ^ p * ((T - t) * ηp) < ε / 2 := by
    have hlt : T - t < T - t + 1 := by linarith
    have h3p : 0 < (3 : ℝ) ^ p := by positivity
    calc
      (3 : ℝ) ^ p * ((T - t) * ηp) < (3 : ℝ) ^ p * ((T - t + 1) * ηp) := by gcongr
      _ = ε / 4 := by dsimp [ηp]; field_simp [h3p.ne', hL_pos.ne']
      _ < ε / 2 := by linarith
  calc
    (∫ τ in D, ‖f (φ ν τ) - f τ‖ ^ p) ≤
        (3 : ℝ) ^ p * ((K : ℝ) * δ + (T - t) * ηp + δ) :=
      hsum_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = (3 : ℝ) ^ p * ((K : ℝ) * δ + δ) + (3 : ℝ) ^ p * ((T - t) * ηp) := by ring
    _ < ε / 2 + ε / 2 := add_lt_add hCδ hη_term
    _ = ε := add_halves ε

/-- Repaired `Lᵖ` (`0 < p`) version of Lemma 4.3 (`\label{lemma:approx100}`) for bijections
`φ ν : [t, T] → [t, T]` with uniformly Lipschitz inverses `ψ ν`: both the `Lᵖ` integral of
`f ∘ φ ν - f` and its `eLpNorm` converge to `0`. -/
theorem tendsto_eLpNorm_comp_sub_of_uniform_lipschitz_inv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t T p : ℝ} (htT : t ≤ T) (hp : 0 < p)
    {f : ℝ → E} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (Icc t T)))
    {φ ψ : ℕ → ℝ → ℝ} {K : ℝ≥0}
    (hφ_bij : ∀ ν, BijOn (φ ν) (Icc t T) (Icc t T))
    (hφ_ac : ∀ ν, AbsolutelyContinuousOnInterval (φ ν) t T)
    (hφ_deriv : ∀ ν, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ ν) τ)
    (hleft : ∀ ν, LeftInvOn (ψ ν) (φ ν) (Icc t T))
    (hlip : ∀ ν, LipschitzOnWith K (ψ ν) (Icc t T))
    (hφ_unif : TendstoUniformlyOn φ id atTop (Icc t T)) :
    Tendsto (fun ν ↦ ∫ τ in Icc t T, ‖f (φ ν τ) - f τ‖ ^ p) atTop (𝓝 0) ∧
      Tendsto (fun ν ↦
        eLpNorm (fun τ ↦ f (φ ν τ) - f τ) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
        atTop (𝓝 0) := by
  have hpre : ∀ ν, Icc t T ∩ (φ ν) ⁻¹' Icc t T = Icc t T :=
    fun ν ↦ inter_eq_left.mpr (hφ_bij ν).mapsTo
  have hint_tendsto :
      Tendsto (fun ν ↦ ∫ τ in Icc t T, ‖f (φ ν τ) - f τ‖ ^ p) atTop (𝓝 0) := by
    simpa [hpre] using tendsto_integral_norm_comp_sub_rpow_on_preimage htT hp hf hφ_ac hφ_deriv
      (fun ν ↦ (hφ_bij ν).surjOn) (fun ν ↦ (hleft ν).mono inter_subset_left) hlip hφ_unif
  refine ⟨hint_tendsto, ?_⟩
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have heq : ∀ ν, eLpNorm (fun τ ↦ f (φ ν τ) - f τ) (ENNReal.ofReal p)
      (volume.restrict (Icc t T)) =
      ENNReal.ofReal ((∫ τ in Icc t T, ‖f (φ ν τ) - f τ‖ ^ p) ^ (1 / p)) := by
    intro ν
    obtain ⟨hmem_comp, -⟩ := memLp_comp_and_integral_rpow_le_of_lipschitz_inv htT hp
      (hφ_ac ν) (hφ_deriv ν) (hφ_bij ν).surjOn ((hleft ν).mono inter_subset_left) (hlip ν) hf
    rw [hpre ν] at hmem_comp
    change eLpNorm ((fun τ ↦ f (φ ν τ)) - f) (ENNReal.ofReal p) (volume.restrict (Icc t T)) = _
    rw [(hmem_comp.sub hf).eLpNorm_eq_integral_rpow_norm hp_ne0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, one_div]
    rfl
  simp_rw [heq]
  have hp_inv : 0 < p⁻¹ := inv_pos.mpr hp
  have hrpow : Tendsto (fun ν ↦ (∫ τ in Icc t T, ‖f (φ ν τ) - f τ‖ ^ p) ^ (1 / p))
      atTop (𝓝 0) := by
    simpa [one_div, Real.zero_rpow hp_inv.ne'] using hint_tendsto.rpow_const (Or.inr hp_inv.le)
  simpa using ENNReal.tendsto_ofReal hrpow

/-- Repaired `L¹` Lemma 4.3 (`\label{lemma:approx100}`): if `f ∈ L¹([t, T])` and `φ ν : [t, T] →
[t, T]` are absolutely continuous bijections with `0 < deriv (φ ν)` a.e., uniformly `K`-Lipschitz
inverses `ψ ν`, and `φ ν → id` uniformly on `[t, T]`, then `f ∘ φ ν → f` in `L¹([t, T])`. -/
theorem tendsto_L1_comp_of_uniform_lipschitz_inv
    {t T : ℝ} (htT : t ≤ T) {f : ℝ → ℝ} (hf : IntegrableOn f (Icc t T) volume)
    {φ ψ : ℕ → ℝ → ℝ} {K : ℝ≥0}
    (hφ_bij : ∀ ν, BijOn (φ ν) (Icc t T) (Icc t T))
    (hφ_ac : ∀ ν, AbsolutelyContinuousOnInterval (φ ν) t T)
    (hφ_deriv : ∀ ν, ∀ᵐ τ ∂volume.restrict (Icc t T), 0 < deriv (φ ν) τ)
    (hleft : ∀ ν, LeftInvOn (ψ ν) (φ ν) (Icc t T))
    (hlip : ∀ ν, LipschitzOnWith K (ψ ν) (Icc t T))
    (hφ_unif : TendstoUniformlyOn φ id atTop (Icc t T)) :
    Tendsto (fun ν ↦ ∫ τ in Icc t T, |f (φ ν τ) - f τ|) atTop (𝓝 0) ∧
      Tendsto (fun ν ↦
        eLpNorm (fun τ ↦ f (φ ν τ) - f τ) 1 (volume.restrict (Icc t T))) atTop (𝓝 0) := by
  have hf_lp : MemLp f (ENNReal.ofReal 1) (volume.restrict (Icc t T)) := by
    rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.mpr hf
  obtain ⟨h1, h2⟩ := tendsto_eLpNorm_comp_sub_of_uniform_lipschitz_inv htT zero_lt_one hf_lp
    hφ_bij hφ_ac hφ_deriv hleft hlip hφ_unif
  exact ⟨by simpa [Real.norm_eq_abs] using h1, by simpa using h2⟩

/-! ### Smooth Rational Counterexample to Printed `(‖ψ_ν‖_∞)_ν` in Lemma 4.3 -/

private def ceDelta (ν : ℕ) : ℝ := 1 / ((ν : ℝ) + 2) ^ 4

private def ceEps (ν : ℕ) : ℝ := (ceDelta ν) ^ 2

private def cePhi (ν : ℕ) (τ : ℝ) : ℝ :=
  ((1 + ceDelta ν) / (1 + ceEps ν)) *
    (τ + ceEps ν - ceDelta ν + ceDelta ν * (ceDelta ν - ceEps ν) * (τ + ceDelta ν)⁻¹)

private lemma ceDelta_bounds (ν : ℕ) :
    0 < ceDelta ν ∧ ceDelta ν ≤ 1 / 16 ∧ 0 < ceEps ν ∧ ceEps ν < ceDelta ν := by
  have hN : (2 : ℝ) ≤ (ν : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) ν]
  have hpow : (16 : ℝ) ≤ ((ν : ℝ) + 2) ^ 4 :=
    (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hN 4)
  have hδ_pos : 0 < ceDelta ν := by dsimp [ceDelta]; positivity
  exact ⟨hδ_pos, one_div_le_one_div_of_le (by norm_num) hpow,
    by dsimp [ceEps]; positivity, by
      have := one_div_le_one_div_of_le (by norm_num) hpow; dsimp [ceEps, ceDelta] at *; nlinarith⟩

private lemma cePhi_eq_rat (ν : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    cePhi ν τ =
      ((1 + ceDelta ν) / (1 + ceEps ν)) * (τ * (τ + ceEps ν) / (τ + ceDelta ν)) := by
  have hden : τ + ceDelta ν ≠ 0 := by linarith [(ceDelta_bounds ν).1]
  dsimp [cePhi]; field_simp [hden]; ring

private lemma hasDerivAt_cePhi (ν : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivAt (cePhi ν)
      (((1 + ceDelta ν) / (1 + ceEps ν)) *
        (1 - ceDelta ν * (ceDelta ν - ceEps ν) / (τ + ceDelta ν) ^ 2)) τ := by
  have hden : τ + ceDelta ν ≠ 0 := by linarith [(ceDelta_bounds ν).1]
  have h1 : HasDerivAt (fun x ↦ x + ceEps ν - ceDelta ν) 1 τ := by
    simpa using ((hasDerivAt_id τ).add_const (ceEps ν)).sub_const (ceDelta ν)
  have h2 : HasDerivAt (fun x ↦ (x + ceDelta ν)⁻¹) (-1 / (τ + ceDelta ν) ^ 2) τ :=
    ((hasDerivAt_id τ).add_const (ceDelta ν)).inv hden
  have h3 : HasDerivAt
      (fun x ↦ x + ceEps ν - ceDelta ν + ceDelta ν * (ceDelta ν - ceEps ν) * (x + ceDelta ν)⁻¹)
      (1 + ceDelta ν * (ceDelta ν - ceEps ν) * (-1 / (τ + ceDelta ν) ^ 2)) τ :=
    h1.add (h2.const_mul (ceDelta ν * (ceDelta ν - ceEps ν)))
  exact (h3.const_mul ((1 + ceDelta ν) / (1 + ceEps ν))).congr_deriv (by ring)

private lemma deriv_cePhi_bounds (ν : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ceDelta ν ≤ deriv (cePhi ν) τ ∧ deriv (cePhi ν) τ ≤ 2 := by
  obtain ⟨hδ_pos, hδ_le, hε_pos, hε_lt⟩ := ceDelta_bounds ν
  rw [(hasDerivAt_cePhi ν hτ).deriv]
  have hnum_pos : 0 < ceDelta ν * (ceDelta ν - ceEps ν) := mul_pos hδ_pos (sub_pos.mpr hε_lt)
  have hquot_le :
      ceDelta ν * (ceDelta ν - ceEps ν) / (τ + ceDelta ν) ^ 2 ≤ 1 - ceDelta ν :=
    (div_le_div_of_nonneg_left hnum_pos.le (by positivity)
      (pow_le_pow_left₀ hδ_pos.le (by linarith) 2)).trans_eq
      (by dsimp [ceEps]; field_simp [hδ_pos.ne'])
  have hquot_nonneg : 0 ≤ ceDelta ν * (ceDelta ν - ceEps ν) / (τ + ceDelta ν) ^ 2 :=
    div_nonneg hnum_pos.le (by positivity)
  have hfac_ge : 1 ≤ (1 + ceDelta ν) / (1 + ceEps ν) :=
    (one_le_div (by linarith)).mpr (by linarith)
  have hfac_le : (1 + ceDelta ν) / (1 + ceEps ν) ≤ 2 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Smooth counterexample on `[0, 1]` to the printed hypotheses of Lemma 4.3
(`\label{lemma:approx100}`): there exist `f ∈ L¹([0, 1])` and smooth bijections
`φ ν : [0, 1] → [0, 1]` with `0 < deriv (φ ν)` everywhere on `[0, 1]`, Lipschitz inverses `ψ ν`
satisfying `∀ ν, ∀ s ∈ [0, 1], |ψ ν s| ≤ 1` (`(‖ψ_ν‖_∞)_ν` uniformly bounded), and `φ ν → id`
uniformly on `[0, 1]`, such that `∫ τ in [0, 1], |f (φ ν τ) - f τ|` diverges to `+∞` (and in
particular does not converge to `0`) because the Lipschitz constants of `ψ ν` are not uniformly
bounded in `ν`. -/
theorem exists_counterexample_printed_lemma_approx100 :
    ∃ (f : ℝ → ℝ) (φ ψ : ℕ → ℝ → ℝ),
      IntegrableOn f (Icc 0 1) volume ∧
      (∀ ν, BijOn (φ ν) (Icc 0 1) (Icc 0 1)) ∧
      (∀ ν, AbsolutelyContinuousOnInterval (φ ν) 0 1) ∧
      (∀ ν, ∀ τ ∈ Icc 0 1, 0 < deriv (φ ν) τ) ∧
      (∀ ν, LeftInvOn (ψ ν) (φ ν) (Icc 0 1) ∧ RightInvOn (ψ ν) (φ ν) (Icc 0 1)) ∧
      (∀ ν, ∃ K : ℝ≥0, LipschitzOnWith K (ψ ν) (Icc 0 1)) ∧
      (∃ M : ℝ, ∀ ν, ∀ s ∈ Icc 0 1, |ψ ν s| ≤ M) ∧
      TendstoUniformlyOn φ id atTop (Icc 0 1) ∧
      ¬ Tendsto (fun ν ↦ ∫ τ in Icc 0 1, |f (φ ν τ) - f τ|) atTop (𝓝 0) := by
  let f : ℝ → ℝ := fun s ↦ if 0 < s then s ^ (-(3 / 4 : ℝ)) else 0
  let ψ : ℕ → ℝ → ℝ := fun ν ↦ reparamInvOn (cePhi ν) 0 1
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hf_int : IntegrableOn f (Icc 0 1) volume := by
    have hrpow_Ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -(3 / 4 : ℝ)) (a := (0 : ℝ)) (b := 1)
        (by norm_num))
    have hf_Ioc : IntegrableOn f (Ioc 0 1) volume :=
      hrpow_Ioc.congr_fun (fun s hs ↦ by simp [f, hs.1]) measurableSet_Ioc
    rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hf_Ioc
  have hf_val : ∫ s in Icc 0 1, f s = 4 := by
    have heq : ∫ s in Icc 0 1, f s = ∫ s in (0 : ℝ)..1, s ^ (-(3 / 4 : ℝ)) := by
      rw [intervalIntegral.integral_of_le h01, ← integral_Icc_eq_integral_Ioc,
        ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [f, hs.1]
    rw [heq, integral_rpow (Or.inl (by norm_num))]; norm_num
  have hφ0 : ∀ ν, cePhi ν 0 = 0 := fun ν ↦ by rw [cePhi_eq_rat ν le_rfl]; simp
  have hφ1 : ∀ ν, cePhi ν 1 = 1 := fun ν ↦ by
    obtain ⟨hδ_pos, -, hε_pos, -⟩ := ceDelta_bounds ν
    rw [cePhi_eq_rat ν h01]
    field_simp [(by linarith : 1 + ceDelta ν ≠ 0), (by linarith : 1 + ceEps ν ≠ 0)]
  have hφ_ac : ∀ ν, AbsolutelyContinuousOnInterval (cePhi ν) 0 1 := fun ν ↦ by
    have hlip : LipschitzOnWith 2 (cePhi ν) (Icc (0 : ℝ) 1) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
        (fun τ hτ ↦ (hasDerivAt_cePhi ν hτ.1).differentiableAt) (fun τ hτ ↦ ?_)
        (convex_Icc (0 : ℝ) 1)
      obtain ⟨hd1, hd2⟩ := deriv_cePhi_bounds ν hτ.1
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_pos ((ceDelta_bounds ν).1.trans_le hd1)]
      exact_mod_cast hd2
    exact (uIcc_of_le h01 ▸ hlip).absolutelyContinuousOnInterval
  have hφ_deriv_pos : ∀ ν, ∀ τ ∈ Icc (0 : ℝ) 1, 0 < deriv (cePhi ν) τ := fun ν τ hτ ↦
    (ceDelta_bounds ν).1.trans_le (deriv_cePhi_bounds ν hτ.1).1
  have hφ_deriv_ae : ∀ ν, ∀ᵐ τ ∂volume.restrict (Icc 0 1), 0 < deriv (cePhi ν) τ := fun ν ↦
    (ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ hφ_deriv_pos ν τ hτ
  have hφ_bij : ∀ ν, BijOn (cePhi ν) (Icc 0 1) (Icc 0 1) := fun ν ↦ by
    simpa [hφ0 ν, hφ1 ν] using bijOn_Icc_of_ac_ae_deriv_pos h01 (hφ_ac ν) (hφ_deriv_ae ν)
  have hψ_inv : ∀ ν, LeftInvOn (ψ ν) (cePhi ν) (Icc 0 1) ∧ RightInvOn (ψ ν) (cePhi ν) (Icc 0 1) :=
    fun ν ↦ by
      obtain ⟨hinv, -, -, -, -⟩ :=
        invOn_and_bijOn_reparamInvOn h01 (hφ_ac ν) (hφ_deriv_ae ν)
      rw [hφ0 ν, hφ1 ν] at hinv; exact ⟨hinv.1, hinv.2⟩
  have hψ_lip : ∀ ν, ∃ K : ℝ≥0, LipschitzOnWith K (ψ ν) (Icc 0 1) := fun ν ↦ by
    refine ⟨Real.toNNReal (ceDelta ν)⁻¹, ?_⟩
    have hge : ∀ᵐ τ ∂volume.restrict (Icc 0 1), ceDelta ν ≤ deriv (cePhi ν) τ :=
      (ae_restrict_mem measurableSet_Icc).mono fun τ hτ ↦ (deriv_cePhi_bounds ν hτ.1).1
    have hlip := lipschitzOnWith_reparamInvOn h01 (hφ_ac ν) (ceDelta_bounds ν).1 hge
    dsimp only [ψ]
    rwa [hφ0 ν, hφ1 ν] at hlip
  have hψ_bdd : ∃ M : ℝ, ∀ ν, ∀ s ∈ Icc (0 : ℝ) 1, |ψ ν s| ≤ M := ⟨1, fun ν s hs ↦ by
    obtain ⟨-, hbij_inv, -, -, -⟩ :=
      invOn_and_bijOn_reparamInvOn h01 (hφ_ac ν) (hφ_deriv_ae ν)
    rw [hφ0 ν, hφ1 ν] at hbij_inv
    dsimp only [ψ]
    exact abs_le.mpr ⟨by linarith [(hbij_inv.mapsTo hs).1], (hbij_inv.mapsTo hs).2⟩⟩
  have hφ_unif : TendstoUniformlyOn cePhi id atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have htend : Tendsto (fun ν : ℕ ↦ 2 * ceDelta ν) atTop (𝓝 0) := by
      have hpow : Tendsto (fun ν : ℕ ↦ ((ν : ℝ) + 2) ^ 4) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [ceDelta, one_div] using hpow.inv_tendsto_atTop.const_mul 2
    filter_upwards [(Metric.tendsto_nhds.mp htend ε hε)] with ν hν τ hτ
    obtain ⟨hδ_pos, -, hε_pos, hε_lt⟩ := ceDelta_bounds ν
    let h := τ * (τ + ceEps ν) / (τ + ceDelta ν)
    have hh_eq : h = τ + ceEps ν - ceDelta ν +
        ceDelta ν * (ceDelta ν - ceEps ν) / (τ + ceDelta ν) := by
      dsimp [h]; field_simp [(by linarith [hτ.1] : τ + ceDelta ν ≠ 0)]; ring
    have hq_nonneg : 0 ≤ ceDelta ν * (ceDelta ν - ceEps ν) / (τ + ceDelta ν) :=
      div_nonneg (mul_pos hδ_pos (sub_pos.mpr hε_lt)).le (by linarith [hτ.1])
    have hq_le : ceDelta ν * (ceDelta ν - ceEps ν) / (τ + ceDelta ν) ≤ ceDelta ν - ceEps ν :=
      (div_le_div_of_nonneg_left (mul_pos hδ_pos (sub_pos.mpr hε_lt)).le hδ_pos
        (by linarith [hτ.1])).trans_eq (mul_div_cancel_left₀ _ hδ_pos.ne')
    have hh_nonneg : 0 ≤ h := div_nonneg (mul_nonneg hτ.1 (by linarith [hτ.1]))
      (by linarith [hτ.1])
    have hh_le1 : h ≤ 1 := by linarith [hh_eq, hq_le, hτ.2]
    have hh_sub : |h - τ| ≤ ceDelta ν := abs_le.mpr ⟨by linarith, by linarith⟩
    have hφ_sub_h : |cePhi ν τ - h| ≤ ceDelta ν := by
      have hid : cePhi ν τ - h = ((ceDelta ν - ceEps ν) / (1 + ceEps ν)) * h := by
        rw [show cePhi ν τ = ((1 + ceDelta ν) / (1 + ceEps ν)) * h from cePhi_eq_rat ν hτ.1]
        field_simp [(by linarith : 1 + ceEps ν ≠ 0)]; ring
      rw [hid, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) hh_nonneg)]
      exact (mul_le_mul ((div_le_iff₀ (by linarith)).mpr (by nlinarith)) hh_le1 hh_nonneg
        hδ_pos.le).trans_eq (mul_one _)
    have htot : |cePhi ν τ - τ| ≤ 2 * ceDelta ν := by
      linarith [abs_sub_le (cePhi ν τ) h τ, hφ_sub_h, hh_sub]
    rw [Real.dist_eq, id_eq, abs_sub_comm]
    rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos zero_lt_two hδ_pos)] at hν
    exact htot.trans_lt hν
  refine ⟨f, cePhi, ψ, hf_int, hφ_bij, hφ_ac, hφ_deriv_pos, hψ_inv, hψ_lip, hψ_bdd, hφ_unif, ?_⟩
  intro htend_bad
  have hf_lp : MemLp f (ENNReal.ofReal 1) (volume.restrict (Icc 0 1)) := by
    rw [ENNReal.ofReal_one]; exact memLp_one_iff_integrable.mpr hf_int
  have hlarge : ∀ ν : ℕ, 40 ≤ ν → (1 : ℝ) ≤ ∫ τ in Icc 0 1, |f (cePhi ν τ) - f τ| := by
    intro ν hν40
    obtain ⟨K, hK⟩ := hψ_lip ν
    obtain ⟨hmem_comp, -⟩ := memLp_comp_and_integral_rpow_le_of_lipschitz_inv h01
      zero_lt_one (hφ_ac ν) (hφ_deriv_ae ν) (hφ_bij ν).surjOn
      ((hψ_inv ν).1.mono inter_subset_left) hK hf_lp
    rw [inter_eq_left.mpr (hφ_bij ν).mapsTo, ENNReal.ofReal_one, memLp_one_iff_integrable]
      at hmem_comp
    have hcomp_int : IntegrableOn (fun τ ↦ f (cePhi ν τ)) (Icc 0 1) volume := hmem_comp
    obtain ⟨hδ_pos, hδ_le, hε_pos, hε_lt⟩ := ceDelta_bounds ν
    let N : ℝ := (ν : ℝ) + 2
    have hN_pos : 0 < N := by positivity
    have hε_sub : Ioo 0 (ceEps ν) ⊆ Icc 0 1 :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by linarith))
    have hpt_low : ∀ τ ∈ Ioo 0 (ceEps ν), N ^ 9 / 8 ≤ f (cePhi ν τ) := by
      intro τ ⟨hτ1, hτ2⟩
      have hφ_pos : 0 < cePhi ν τ := by
        rw [cePhi_eq_rat ν hτ1.le]
        exact mul_pos (by positivity) (div_pos (mul_pos hτ1 (by linarith)) (by linarith))
      have hφ_le : cePhi ν τ ≤ (2 / N ^ 3) ^ (4 : ℝ) := by
        have hfac : (1 + ceDelta ν) / (1 + ceEps ν) ≤ 2 :=
          (div_le_iff₀ (by linarith)).mpr (by linarith)
        have hrat : τ * (τ + ceEps ν) / (τ + ceDelta ν) ≤ 2 * (ceDelta ν) ^ 3 :=
          (div_le_div₀ (by positivity) (by nlinarith : τ * (τ + ceEps ν) ≤ 2 * (ceEps ν) ^ 2)
            hδ_pos (by linarith)).trans_eq (by dsimp [ceEps]; field_simp [hδ_pos.ne'])
        have h4δ3 : cePhi ν τ ≤ 4 * (ceDelta ν) ^ 3 := by
          rw [cePhi_eq_rat ν hτ1.le]
          exact (mul_le_mul hfac hrat (div_nonneg (mul_nonneg hτ1.le (by linarith)) (by linarith))
            (by norm_num)).trans_eq (by ring)
        have hpow_eq : (2 / N ^ 3) ^ (4 : ℝ) = 16 * (ceDelta ν) ^ 3 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          dsimp [ceDelta, N]; field_simp [hN_pos.ne']; ring
        rw [hpow_eq]; nlinarith [pow_pos hδ_pos 3]
      rw [show f (cePhi ν τ) = (cePhi ν τ) ^ (-(3 / 4 : ℝ)) from
        ite_eq_left_iff.mpr fun h ↦ absurd hφ_pos h]
      have hrpow_ge := Real.rpow_le_rpow_of_nonpos hφ_pos hφ_le (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      have hrpow_eval : ((2 / N ^ 3) ^ (4 : ℝ)) ^ (-(3 / 4 : ℝ)) = N ^ 9 / 8 := by
        have hbase_pos : 0 < 2 / N ^ 3 := by positivity
        rw [← Real.rpow_mul hbase_pos.le, show (4 : ℝ) * -(3 / 4 : ℝ) = (-3 : ℤ) by norm_num,
          Real.rpow_intCast]; field_simp [hN_pos.ne']; ring
      rwa [hrpow_eval] at hrpow_ge
    have hint_low : N / 8 ≤ ∫ τ in Icc 0 1, f (cePhi ν τ) := by
      have hf_nonneg : ∀ τ, 0 ≤ f (cePhi ν τ) := fun τ ↦ by
        dsimp [f]; split_ifs with h; exacts [Real.rpow_nonneg h.le _, le_rfl]
      have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hcomp_int.mono_set hε_sub) measurableSet_Ioo hpt_low
      have h2 := setIntegral_mono_set hcomp_int (Filter.Eventually.of_forall hf_nonneg)
        (Filter.Eventually.of_forall hε_sub)
      have heval : ∫ _ in Ioo 0 (ceEps ν), (N ^ 9 / 8) = N / 8 := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hε_pos.le, sub_zero, smul_eq_mul]
        dsimp [ceEps, ceDelta, N]; field_simp [hN_pos.ne']
      linarith
    have hdiff_int : (∫ τ in Icc 0 1, f (cePhi ν τ)) - (∫ τ in Icc 0 1, f τ) ≤
        ∫ τ in Icc 0 1, |f (cePhi ν τ) - f τ| := by
      rw [← integral_sub hcomp_int hf_int]
      exact integral_mono (hcomp_int.sub hf_int) (hcomp_int.sub hf_int).abs fun _ ↦ le_abs_self _
    have hN42 : (42 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast Nat.add_le_add_right hν40 2
    linarith [hf_val]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_bad (1 / 2) (by norm_num)
  have hlt := hN₀ (max N₀ 40) (le_max_left _ _)
  have hge := hlarge (max N₀ 40) (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hlt
  linarith

end Approximation

end Papers.arxiv_2201_07222
