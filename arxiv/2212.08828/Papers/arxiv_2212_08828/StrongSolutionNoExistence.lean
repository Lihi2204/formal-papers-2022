module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Wang, Yi Zhou, "Global well-posedness
   for radial extremal hypersurface equation in $\left(1+3 \right)$-dimensional Minkowski
   space-time in critical Sobolev space", arXiv:2212.08828 (v1),
   https://arxiv.org/abs/2212.08828, DOI: https://doi.org/10.1007/s40818-025-00228-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08828.Defs
public import Papers.arxiv_2212_08828.HardyAndEnergy
public import Papers.arxiv_2212_08828.StrongSolutionRefutation
public import Papers.arxiv_2212_08828.WaveTestFunction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutation of Strong-Solution Existence (Theorems 1.4 and 1.5) for `arXiv:2212.08828v1`

This module combines the universal nonlinear initial-data inequality
`initialData_ineq_of_origin_vanishing` (`StrongSolutionRefutation.lean`) with the weighted
Hardy–Sobolev `L∞` bounds (`HardyAndEnergy.lean`) and the test-function pairing identity
`integral_rho_cube_mul_etaWave_t_pos` (`WaveTestFunction.lean`) to prove that no strong solution
under Definition 1.1 (`IsStrongSolution`) and Definition 1.2 exists on `[0, T]` for any `T > 0`
from the smooth radial Gaussian datum `(α e^{-r²}, 0)` with `α > 0`.

## Main declarations

- `no_strongSolution_gaussian`: non-existence of strong solutions on `[0, T]` for
  `(α e^{-r²}, 0)` for any `α > 0` and `T > 0`.
- `refutation_theorem_1_4`: refutation of Theorem 1.4 (`\label{1.4}`, `main.tex:179-186`) for
  the small-norm datum `((ε / 2) e^{-r²}, 0)`.
- `refutation_theorem_1_5`: refutation of Theorem 1.5 (`\label{1.5}`, `main.tex:189-191`) for
  `(e^{-r²}, 0)` on `[0, δ]` for any `δ > 0`.
- `refutation_theorem_1_5_general`: parameterized non-existence on `[0, δ]` for any `α > 0`.
-/

public section

namespace Papers.arxiv_2212_08828

open MeasureTheory Set Filter Topology

private lemma origin_vanishing_of_classical_memH1Rad {φ₀ φ₁ : R2 → ℝ} {T : ℝ}
    {φ : ℝ → R2 → ℝ}
    (hsol : IsClassicalRadialSolution φ₀ φ₁ T φ)
    (hae : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), MemH1Rad (dtW T (radialProfile φ) t)) :
    ∀ t ∈ Icc 0 T, dtW T (radialProfile φ) t 0 = 0 ∧ dr (radialProfile φ) t 0 = 0 := by
  have hT := hsol.hT
  have hu := contDiffOn_radialProfile hsol.contDiff
  obtain ⟨hdt_c, _, _, _, _⟩ := radialProfile_cont_partials hT hu
  have hf_cont : ContinuousOn (fun t ↦ dtW T (radialProfile φ) t 0) (Icc 0 T) :=
    hdt_c.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hae_zero : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), dtW T (radialProfile φ) t 0 = 0 := by
    refine (hae.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨ht_h1, htIcc⟩ ↦ ?_
    have hcont_r : Continuous (fun r ↦ dtW T (radialProfile φ) t r) :=
      hdt_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨htIcc, mem_univ _⟩
    exact eval_zero_eq_zero_of_memH1Rad hcont_r.continuousWithinAt ht_h1
  have hdt_zero : ∀ t ∈ Icc 0 T, dtW T (radialProfile φ) t 0 = 0 := by
    intro t₀ ht₀
    by_contra hne
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf_cont t₀ ht₀)
      |dtW T (radialProfile φ) t₀ 0| (abs_pos.mpr hne)
    let a : ℝ := max 0 (t₀ - δ)
    let b : ℝ := min T (t₀ + δ)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨hT, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
    have hsub_Icc : Ioo a b ⊆ Icc 0 T := fun t ht ↦
      ⟨(le_max_left 0 (t₀ - δ)).trans ht.1.le, ht.2.le.trans (min_le_left T (t₀ + δ))⟩
    have hne_on : ∀ t ∈ Ioo a b, dtW T (radialProfile φ) t 0 ≠ 0 := by
      intro t ht hzero
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (t₀ - δ), ht.1],
          by linarith [min_le_right T (t₀ + δ), ht.2]⟩
      have hlt := hδ (hsub_Icc ht) hdist
      rw [Real.dist_eq, hzero, zero_sub, abs_neg] at hlt
      exact lt_irrefl _ hlt
    have hmeas0 : volume.restrict (Icc 0 T) (Ioo a b) = 0 := by
      refine measure_mono_null (s := Ioo a b)
        (t := {t | dtW T (radialProfile φ) t 0 ≠ 0}) (fun t ht ↦ hne_on t ht) ?_
      exact ae_iff.mp hae_zero
    have hpos_vol : 0 < volume (Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub_Icc] at hmeas0
    exact hpos_vol.ne' hmeas0
  intro t ht
  exact ⟨hdt_zero t ht, dr_radialProfile_zero hsol.radial hsol.contDiff ht⟩

private lemma memH2Rad_sub_of_contDiff {g₁ g₂ : ℝ → ℝ}
    (hc1 : ContDiff ℝ 2 g₁) (hc2 : ContDiff ℝ 2 g₂)
    (hm1 : MemH2Rad g₁) (hm2 : MemH2Rad g₂) :
    MemH2Rad (fun r ↦ g₁ r - g₂ r) := by
  have hd1 : Differentiable ℝ g₁ := hc1.differentiable (by norm_num)
  have hd2 : Differentiable ℝ g₂ := hc2.differentiable (by norm_num)
  have hdd1 : Differentiable ℝ (deriv g₁) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc1).2.2.differentiable (by norm_num)
  have hdd2 : Differentiable ℝ (deriv g₂) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hc2).2.2.differentiable (by norm_num)
  have hderiv : deriv (fun x ↦ g₁ x - g₂ x) = fun r ↦ deriv g₁ r - deriv g₂ r := by
    ext r
    exact (hd1.differentiableAt.hasDerivAt.sub hd2.differentiableAt.hasDerivAt).deriv
  have hdderiv : ∀ r, deriv (deriv (fun x ↦ g₁ x - g₂ x)) r =
      deriv (deriv g₁) r - deriv (deriv g₂) r := by
    intro r
    rw [hderiv]
    exact (hdd1.differentiableAt.hasDerivAt.sub hdd2.differentiableAt.hasDerivAt).deriv
  have hcont_sub : ContDiff ℝ 2 (fun r ↦ g₁ r - g₂ r) := hc1.sub hc2
  have hmeas : AEStronglyMeasurable
      (fun r : ℝ ↦ r * (deriv (deriv (fun x ↦ g₁ x - g₂ x)) r) ^ 2 +
        (deriv (fun x ↦ g₁ x - g₂ x) r) ^ 2 / r) (volume.restrict (Ioi 0)) := by
    have hc1_d : ContDiff ℝ 1 (deriv (fun x ↦ g₁ x - g₂ x)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hcont_sub).2.2
    have hc_d1 : Continuous (deriv (fun x ↦ g₁ x - g₂ x)) := hc1_d.continuous
    have hc_d2 : Continuous (deriv (deriv (fun x ↦ g₁ x - g₂ x))) :=
      (contDiff_one_iff_deriv.mp hc1_d).2
    refine ((continuousOn_id.mul (hc_d2.continuousOn.pow 2)).add
      ((hc_d1.continuousOn.pow 2).div continuousOn_id
        fun r (hr : r ∈ Ioi (0 : ℝ)) ↦ hr.ne')).aestronglyMeasurable measurableSet_Ioi
  rw [memH2Rad_iff]
  refine (((memH2Rad_iff g₁).mp hm1).const_mul 2).add
    (((memH2Rad_iff g₂).mp hm2).const_mul 2) |>.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  have h1 : (deriv (fun x ↦ g₁ x - g₂ x) r) ^ 2 ≤
      2 * (deriv g₁ r) ^ 2 + 2 * (deriv g₂ r) ^ 2 := by
    rw [congrFun hderiv r]
    nlinarith [sq_nonneg (deriv g₁ r + deriv g₂ r)]
  have h2 : (deriv (deriv (fun x ↦ g₁ x - g₂ x)) r) ^ 2 ≤
      2 * (deriv (deriv g₁) r) ^ 2 + 2 * (deriv (deriv g₂) r) ^ 2 := by
    rw [hdderiv]
    nlinarith [sq_nonneg (deriv (deriv g₁) r + deriv (deriv g₂) r)]
  have hdiv : (deriv (fun x ↦ g₁ x - g₂ x) r) ^ 2 / r ≤
      (2 * (deriv g₁ r) ^ 2 + 2 * (deriv g₂ r) ^ 2) / r :=
    div_le_div_of_nonneg_right h1 hr0.le
  have hmul : r * (deriv (deriv (fun x ↦ g₁ x - g₂ x)) r) ^ 2 ≤
      r * (2 * (deriv (deriv g₁) r) ^ 2 + 2 * (deriv (deriv g₂) r) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 hr0.le
  have hnonneg : 0 ≤ r * (deriv (deriv (fun x ↦ g₁ x - g₂ x)) r) ^ 2 +
      (deriv (fun x ↦ g₁ x - g₂ x) r) ^ 2 / r := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  simp only [Pi.add_apply]
  exact (add_le_add hmul hdiv).trans_eq (by ring)

private lemma memH1Rad_congr_Ioi {g₁ g₂ : ℝ → ℝ}
    (heq : ∀ r ≥ 0, g₁ r = g₂ r) (hm : MemH1Rad g₂) :
    MemH1Rad g₁ ∧ h1RadNormSq g₁ = h1RadNormSq g₂ := by
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), deriv g₁ r = deriv g₂ r := fun r hr ↦ by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hr] with ρ hρ
    exact heq ρ hρ.le
  have hfn : EqOn (fun r ↦ r * (deriv g₁ r) ^ 2 + (g₁ r) ^ 2 / r)
      (fun r ↦ r * (deriv g₂ r) ^ 2 + (g₂ r) ^ 2 / r) (Ioi 0) := fun r hr ↦ by
    dsimp only
    rw [heq r hr.le, hderiv r hr]
  have hm1 : MemH1Rad g₁ := by
    rw [memH1Rad_iff]
    exact ((memH1Rad_iff g₂).mp hm).congr_fun_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun r hr ↦
        (hfn hr).symm))
  have hnorm : h1RadNormSq g₁ = h1RadNormSq g₂ := by
    rw [h1RadNormSq_def, h1RadNormSq_def]
    exact setIntegral_congr_fun measurableSet_Ioi hfn
  exact ⟨hm1, hnorm⟩

private lemma contDiff_radialProfile_zero {T : ℝ} (hT : 0 < T) {φ : ℝ → R2 → ℝ}
    (hφ : ContDiffOn ℝ 2 (Function.uncurry φ) (Icc 0 T ×ˢ (univ : Set R2))) :
    ContDiff ℝ 2 (fun r ↦ radialProfile φ 0 r) := by
  have hmap : ContDiff ℝ 2 (fun r : ℝ ↦ ((0 : ℝ), r)) := contDiff_const.prodMk contDiff_id
  have hmaps : ∀ r : ℝ, ((0 : ℝ), r) ∈ Icc 0 T ×ˢ (univ : Set ℝ) := fun _ ↦
    ⟨⟨le_rfl, hT.le⟩, mem_univ _⟩
  exact (contDiffOn_radialProfile hφ).comp_contDiff hmap hmaps

private lemma contDiff_dtW_zero {T : ℝ} (hT : 0 < T) {φ : ℝ → R2 → ℝ}
    (hφ : ContDiffOn ℝ ⊤ (Function.uncurry φ) (Icc 0 T ×ˢ (univ : Set R2))) :
    ContDiff ℝ 1 (fun r ↦ dtW T (radialProfile φ) 0 r) := by
  have hu := contDiffOn_radialProfile (hφ.of_le le_top)
  obtain ⟨_, _, _, _, hdtr_p, _⟩ := radialProfile_partials hT hu
  obtain ⟨_, _, _, hdtr_c, _⟩ := radialProfile_cont_partials hT hu
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hc_d : Continuous (fun r ↦ dtrW T (radialProfile φ) 0 r) :=
    hdtr_c.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨h0T, mem_univ _⟩
  have hderiv_eq : deriv (fun r ↦ dtW T (radialProfile φ) 0 r) =
      fun r ↦ dtrW T (radialProfile φ) 0 r := by
    ext r
    exact (hdtr_p 0 h0T r).deriv
  have hdiff : Differentiable ℝ (fun r ↦ dtW T (radialProfile φ) 0 r) := fun r ↦
    (hdtr_p 0 h0T r).differentiableAt
  exact contDiff_one_iff_deriv.mpr ⟨hdiff, by rwa [hderiv_eq]⟩

private lemma gaussian_initial_limit_ineq {α C₀ T T₀ : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hT₀ : 0 < T₀) (hT₀_half : T₀ ≤ T / 2)
    (hC₀ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioc (0 : ℝ) 1,
      τ ≤ ρ ∨ (τ ≤ 1 / 4 ∧ ρ ≤ 1 / 4) →
        |etaWave τ ρ| ≤ C₀ ∧ |etaWave_t τ ρ| ≤ C₀ ∧ |etaWave_r τ ρ| ≤ C₀)
    {φ : ℝ → R2 → ℝ} (hstrong : IsStrongSolution (gaussianInitial α) 0 T φ) :
    |∫ r in (0 : ℝ)..T₀,
        r * ((gaussianProfile α r - α) * ((1 / T₀) * etaWave_t 0 (r / T₀)))| ≤
      (3 * C₀) * ∫ r in (0 : ℝ)..T₀,
        r * timeEnergyDensity 0 (deriv (gaussianProfile α) r) := by
  obtain ⟨φ₀n, φ₁n, φn, _, hsol, hsmooth, hmem_init, hconv, hae_h1, _⟩ := hstrong.approx
  have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (hC₀ 0 ⟨le_rfl, zero_le_one⟩ 1
    ⟨zero_lt_one, le_rfl⟩ (Or.inl zero_le_one)).1
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let g : ℝ → ℝ := gaussianProfile α
  have hg_eq : radialProfile1 (gaussianInitial α) = g :=
    funext fun r ↦ by rw [radialProfile1_gaussianInitial]
  have hg_c2 : ContDiff ℝ 2 g := by
    have heq : g = fun r ↦ α * Real.exp (-r ^ 2) := funext (gaussianProfile_def α)
    rw [heq]
    exact contDiff_const.mul (contDiff_id.pow 2).neg.exp
  have hg_mem : MemH2Rad g := memH2Rad_gaussianProfile α
  have hg_d0 : deriv g 0 = 0 := by
    simp [g, deriv_gaussianProfile]
  have hg_0 : g 0 = α := by
    simp [g, gaussianProfile_def]
  have hineq_n : ∀ n : ℕ,
      |∫ r in (0 : ℝ)..T₀,
          r * ((radialProfile (φn n) 0 r - radialProfile (φn n) 0 0) *
              ((1 / T₀) * etaWave_t 0 (r / T₀)) -
            dtW T (radialProfile (φn n)) 0 r * etaWave 0 (r / T₀))| ≤
        (3 * C₀) * ∫ r in (0 : ℝ)..T₀,
          r * timeEnergyDensity (dtW T (radialProfile (φn n)) 0 r)
            (dr (radialProfile (φn n)) 0 r) := by
    intro n
    have h0 := origin_vanishing_of_classical_memH1Rad (hsol n)
      ((hae_h1 n).mono fun _ h ↦ h.2.1)
    exact initialData_ineq_of_origin_vanishing hT hT₀ hT₀_half hC₀
      (contDiffOn_radialProfile (hsol n).contDiff) (hsol n).timelike (hsol n).pde h0
  let d : ℕ → ℝ := fun n ↦ initialDataNormSq
    (fun x ↦ φ₀n n x - gaussianInitial α x) (fun x ↦ φ₁n n x - 0)
  have hd_nonneg : ∀ n, 0 ≤ d n := fun n ↦ initialDataNormSq_nonneg _ _
  have hgn_eq : ∀ n, radialProfile1 (φ₀n n) = radialProfile (φn n) 0 := fun n ↦
    funext fun r ↦ by rw [radialProfile1_def, radialProfile_def, (hsol n).init_pos]
  have hgn_c2 : ∀ n, ContDiff ℝ 2 (radialProfile (φn n) 0) := fun n ↦
    contDiff_radialProfile_zero hT (hsol n).contDiff
  have hhn_c1 : ∀ n, ContDiff ℝ 1 (dtW T (radialProfile (φn n)) 0) := fun n ↦
    contDiff_dtW_zero hT (hsmooth n)
  have hgn_d_bd : ∀ n : ℕ, ∀ r ≥ 0,
      |deriv (radialProfile (φn n) 0) r - deriv g r| ≤ Real.sqrt (d n) := by
    intro n r hr
    let δg : ℝ → ℝ := fun x ↦ radialProfile (φn n) 0 x - g x
    have hδg_eq : radialProfile1 (fun x ↦ φ₀n n x - gaussianInitial α x) = δg := by
      ext x
      dsimp only [δg]
      rw [← hgn_eq n, radialProfile1_def, radialProfile1_def]
      congr 1
      have h1 : radialProfile1 (gaussianInitial α) x = g x := by rw [radialProfile1_gaussianInitial]
      simpa [radialProfile1_def] using h1
    have hδg_c2 : ContDiff ℝ 2 δg := (hgn_c2 n).sub hg_c2
    have hδg_mem : MemH2Rad δg := by
      have hm_n : MemH2Rad (radialProfile (φn n) 0) := by
        simpa [hgn_eq n] using (hmem_init n).1
      exact memH2Rad_sub_of_contDiff (hgn_c2 n) hg_c2 hm_n hg_mem
    have hδg_d0 : deriv δg 0 = 0 := by
      have hdr0 := dr_radialProfile_zero (hsol n).radial (hsol n).contDiff h0T
      have hd_n : deriv (radialProfile (φn n) 0) 0 = 0 := by
        rwa [← dr_def (radialProfile (φn n)) 0 0]
      have hd1 : DifferentiableAt ℝ (radialProfile (φn n) 0) 0 :=
        ((hgn_c2 n).differentiable (by norm_num)).differentiableAt
      have hd2 : DifferentiableAt ℝ g 0 := (hg_c2.differentiable (by norm_num)).differentiableAt
      have heq : deriv δg 0 = deriv (radialProfile (φn n) 0) 0 - deriv g 0 :=
        (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
      rw [heq, hd_n, hg_d0, sub_zero]
    have hsq := deriv_sq_le_h2RadNormSq hδg_c2.contDiffOn hδg_d0 hδg_mem r hr
    have hle_dn : h2RadNormSq δg ≤ d n := by
      dsimp only [d]
      rw [initialDataNormSq_def, hδg_eq]
      linarith [h1RadNormSq_nonneg (radialProfile1 (fun x ↦ φ₁n n x - 0))]
    have hsq' : (deriv δg r) ^ 2 ≤ d n := hsq.trans hle_dn
    have hd1 : DifferentiableAt ℝ (radialProfile (φn n) 0) r :=
      ((hgn_c2 n).differentiable (by norm_num)).differentiableAt
    have hd2 : DifferentiableAt ℝ g r := (hg_c2.differentiable (by norm_num)).differentiableAt
    have heq : deriv δg r = deriv (radialProfile (φn n) 0) r - deriv g r :=
      (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
    rw [← heq]
    exact Real.abs_le_sqrt hsq'
  have hgn_val_bd : ∀ n : ℕ, ∀ r ∈ Icc 0 T₀,
      |(radialProfile (φn n) 0 r - radialProfile (φn n) 0 0) - (g r - α)| ≤
        T₀ * Real.sqrt (d n) := by
    intro n r hr
    let δg : ℝ → ℝ := fun x ↦ radialProfile (φn n) 0 x - g x
    have hδg_c2 : ContDiff ℝ 2 δg := (hgn_c2 n).sub hg_c2
    have hδg_diff : ∀ s ∈ uIcc 0 r, HasDerivAt δg (deriv δg s) s := fun s _ ↦
      ((hδg_c2.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have hδg_cont : ContinuousOn (deriv δg) (uIcc 0 r) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hδg_c2).2.2.continuous.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hδg_diff
      (hδg_cont.intervalIntegrable (μ := volume))
    have hdiff_eq : (radialProfile (φn n) 0 r - radialProfile (φn n) 0 0) - (g r - α) =
        δg r - δg 0 := by
      dsimp only [δg]; rw [hg_0]; ring
    rw [hdiff_eq, ← hftc, ← Real.norm_eq_abs]
    have hbd_s : ∀ s ∈ Ioc (0 : ℝ) r, ‖deriv δg s‖ ≤ Real.sqrt (d n) := fun s hs ↦ by
      rw [Real.norm_eq_abs]
      have hd1 : DifferentiableAt ℝ (radialProfile (φn n) 0) s :=
        ((hgn_c2 n).differentiable (by norm_num)).differentiableAt
      have hd2 : DifferentiableAt ℝ g s := (hg_c2.differentiable (by norm_num)).differentiableAt
      have heq : deriv δg s = deriv (radialProfile (φn n) 0) s - deriv g s :=
        (hd1.hasDerivAt.sub hd2.hasDerivAt).deriv
      rw [heq]
      exact hgn_d_bd n s hs.1.le
    have hle := intervalIntegral.norm_integral_le_of_norm_le hr.1
      (Filter.Eventually.of_forall hbd_s) (intervalIntegrable_const (μ := volume))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hr.2 (Real.sqrt_nonneg _))
  have hhn_bd : ∀ n : ℕ, ∀ r ≥ 0,
      |dtW T (radialProfile (φn n)) 0 r| ≤ Real.sqrt (d n) := by
    intro n r hr
    let hn : ℝ → ℝ := dtW T (radialProfile (φn n)) 0
    have heq : ∀ ρ ≥ 0, hn ρ = radialProfile1 (fun x ↦ φ₁n n x - 0) ρ := fun ρ hρ ↦ by
      dsimp only [hn]
      rw [(hsol n).init_vel ρ hρ, radialProfile1_def, radialProfile1_def]
      simp
    have hm_sub : MemH1Rad (radialProfile1 (fun x ↦ φ₁n n x - 0)) := by
      have heq0 : radialProfile1 (fun x ↦ φ₁n n x - 0) = radialProfile1 (φ₁n n) := by
        ext ρ; simp [radialProfile1_def]
      rw [heq0]
      exact (hmem_init n).2
    obtain ⟨hhn_mem, hhn_norm⟩ := memH1Rad_congr_Ioi heq hm_sub
    have h0 := origin_vanishing_of_classical_memH1Rad (hsol n)
      ((hae_h1 n).mono fun _ h ↦ h.2.1)
    have hhn_0 : hn 0 = 0 := (h0 0 h0T).1
    have hsq := sq_le_h1RadNormSq (hhn_c1 n).continuous.continuousOn
      (fun ρ _ ↦ ((hhn_c1 n).differentiable (by norm_num)).differentiableAt)
      (contDiff_one_iff_deriv.mp (hhn_c1 n)).2.continuousOn hhn_0 hhn_mem r hr
    have hle_dn : h1RadNormSq hn ≤ d n := by
      dsimp only [d]
      rw [initialDataNormSq_def, hhn_norm]
      linarith [h2RadNormSq_nonneg (radialProfile1 (fun x ↦ φ₀n n x - gaussianInitial α x))]
    exact Real.abs_le_sqrt (hsq.trans hle_dn)
  have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt (d n)) atTop (𝓝 0) := by
    have hconv' : Tendsto d atTop (𝓝 0) := by simpa [d] using hconv
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp hconv'
    simpa [Function.comp_def] using hcomp
  let lhs_fn : ℕ → ℝ → ℝ := fun n r ↦
    r * ((radialProfile (φn n) 0 r - radialProfile (φn n) 0 0) *
        ((1 / T₀) * etaWave_t 0 (r / T₀)) -
      dtW T (radialProfile (φn n)) 0 r * etaWave 0 (r / T₀))
  let lhs_lim_fn : ℝ → ℝ := fun r ↦
    r * ((g r - α) * ((1 / T₀) * etaWave_t 0 (r / T₀)))
  have hLHS_lim : Tendsto (fun n ↦ |∫ r in (0 : ℝ)..T₀, lhs_fn n r|) atTop
      (𝓝 |∫ r in (0 : ℝ)..T₀, lhs_lim_fn r|) := by
    have hlim_int : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..T₀, lhs_fn n r) atTop
        (𝓝 (∫ r in (0 : ℝ)..T₀, lhs_lim_fn r)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hdiff_le : ∀ n : ℕ, ‖(∫ r in (0 : ℝ)..T₀, lhs_fn n r) -
          ∫ r in (0 : ℝ)..T₀, lhs_lim_fn r‖ ≤ 2 * T₀ ^ 2 * C₀ * Real.sqrt (d n) := by
        intro n
        have hcont_n : ContinuousOn (lhs_fn n) (uIcc 0 T₀) := by
          rw [uIcc_of_le hT₀.le]
          have hdiv : ContinuousOn (fun r ↦ r / T₀) (Icc 0 T₀) := continuousOn_id.div_const T₀
          have hmap : ∀ r ∈ Icc 0 T₀, r / T₀ ∈ Icc (0 : ℝ) 1 := fun r hr ↦
            ⟨div_nonneg hr.1 hT₀.le, (div_le_one hT₀).mpr hr.2⟩
          exact continuousOn_id.mul
            ((((hgn_c2 n).continuous.continuousOn.sub continuousOn_const).mul
              (continuousOn_const.mul (continuousOn_etaWave_t_zero.comp hdiv hmap))).sub
              ((hhn_c1 n).continuous.continuousOn.mul (continuousOn_etaWave_zero.comp hdiv hmap)))
        have hcont_lim : ContinuousOn lhs_lim_fn (uIcc 0 T₀) := by
          rw [uIcc_of_le hT₀.le]
          have hdiv : ContinuousOn (fun r ↦ r / T₀) (Icc 0 T₀) := continuousOn_id.div_const T₀
          have hmap : ∀ r ∈ Icc 0 T₀, r / T₀ ∈ Icc (0 : ℝ) 1 := fun r hr ↦
            ⟨div_nonneg hr.1 hT₀.le, (div_le_one hT₀).mpr hr.2⟩
          exact continuousOn_id.mul
            ((hg_c2.continuous.continuousOn.sub continuousOn_const).mul
              (continuousOn_const.mul (continuousOn_etaWave_t_zero.comp hdiv hmap)))
        rw [← intervalIntegral.integral_sub
          (hcont_n.intervalIntegrable (μ := volume))
          (hcont_lim.intervalIntegrable (μ := volume))]
        have hbd_r : ∀ r ∈ Ioc (0 : ℝ) T₀,
            ‖lhs_fn n r - lhs_lim_fn r‖ ≤ 2 * T₀ * C₀ * Real.sqrt (d n) := by
          intro r hr
          obtain ⟨hη0, hηt0, _⟩ := hC₀ 0 ⟨le_rfl, zero_le_one⟩ (r / T₀)
            ⟨div_pos hr.1 hT₀, (div_le_one hT₀).mpr hr.2⟩ (Or.inl (div_nonneg hr.1.le hT₀.le))
          have h1 := hgn_val_bd n r ⟨hr.1.le, hr.2⟩
          have h2 := hhn_bd n r hr.1.le
          have hηt_abs : |(1 / T₀) * etaWave_t 0 (r / T₀)| ≤ C₀ / T₀ := by
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hT₀)]
            simpa [one_div, div_eq_inv_mul] using
              mul_le_mul_of_nonneg_left hηt0 (one_div_pos.mpr hT₀).le
          rw [Real.norm_eq_abs]
          calc |lhs_fn n r - lhs_lim_fn r|
              = |r * (((radialProfile (φn n) 0 r - radialProfile (φn n) 0 0) - (g r - α)) *
                    ((1 / T₀) * etaWave_t 0 (r / T₀)) -
                  dtW T (radialProfile (φn n)) 0 r * etaWave 0 (r / T₀))| := by
                dsimp only [lhs_fn, lhs_lim_fn]
                congr 1; ring
            _ = r * |((radialProfile (φn n) 0 r - radialProfile (φn n) 0 0) - (g r - α)) *
                    ((1 / T₀) * etaWave_t 0 (r / T₀)) -
                  dtW T (radialProfile (φn n)) 0 r * etaWave 0 (r / T₀)| := by
                rw [abs_mul, abs_of_pos hr.1]
            _ ≤ r * (|(radialProfile (φn n) 0 r - radialProfile (φn n) 0 0) - (g r - α)| *
                    |(1 / T₀) * etaWave_t 0 (r / T₀)| +
                  |dtW T (radialProfile (φn n)) 0 r| * |etaWave 0 (r / T₀)|) := by
                refine mul_le_mul_of_nonneg_left ?_ hr.1.le
                simpa [abs_mul] using abs_sub
                  (((radialProfile (φn n) 0 r - radialProfile (φn n) 0 0) - (g r - α)) *
                    ((1 / T₀) * etaWave_t 0 (r / T₀)))
                  (dtW T (radialProfile (φn n)) 0 r * etaWave 0 (r / T₀))
            _ ≤ T₀ * ((T₀ * Real.sqrt (d n)) * (C₀ / T₀) + Real.sqrt (d n) * C₀) := by
                refine mul_le_mul hr.2 (add_le_add ?_ ?_) (by positivity) hT₀.le
                · exact mul_le_mul h1 hηt_abs (abs_nonneg _)
                    (mul_nonneg hT₀.le (Real.sqrt_nonneg _))
                · exact mul_le_mul h2 hη0 (abs_nonneg _) (Real.sqrt_nonneg _)
            _ = 2 * T₀ * C₀ * Real.sqrt (d n) := by field_simp [hT₀.ne']; ring
        have hle := intervalIntegral.norm_integral_le_of_norm_le hT₀.le
          (Filter.Eventually.of_forall hbd_r) (intervalIntegrable_const (μ := volume))
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
        exact hle.trans_eq (by ring)
      have htop : Tendsto (fun n ↦ 2 * T₀ ^ 2 * C₀ * Real.sqrt (d n)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := 2 * T₀ ^ 2 * C₀)).mul hsqrt_lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) (Filter.Eventually.of_forall hdiff_le)
    exact hlim_int.abs
  let rhs_fn : ℕ → ℝ → ℝ := fun n r ↦
    r * timeEnergyDensity (dtW T (radialProfile (φn n)) 0 r) (dr (radialProfile (φn n)) 0 r)
  let rhs_lim_fn : ℝ → ℝ := fun r ↦ r * timeEnergyDensity 0 (deriv g r)
  have hRHS_lim : Tendsto (fun n ↦ (3 * C₀) * ∫ r in (0 : ℝ)..T₀, rhs_fn n r) atTop
      (𝓝 ((3 * C₀) * ∫ r in (0 : ℝ)..T₀, rhs_lim_fn r)) := by
    refine tendsto_const_nhds.mul ?_
    let B : ℝ := 2 * α * T₀ + 1
    have hB_pos : 0 < B := by positivity
    let K_box : Set (ℝ × ℝ) := Icc (-1 / 2) (1 / 2) ×ˢ Icc (-B) B
    have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
    have he_cont : ContinuousOn (fun p : ℝ × ℝ ↦ timeEnergyDensity p.1 p.2) K_box := by
      have hΔ_pos : ∀ p ∈ K_box, 0 < 1 + p.2 ^ 2 - p.1 ^ 2 := fun p hp ↦ by
        have hp1 : p.1 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := hp.1
        nlinarith [hp1.1, hp1.2, sq_nonneg p.2]
      have h1 : ContinuousOn (fun p : ℝ × ℝ ↦
          (1 + p.2 ^ 2) / Real.sqrt (1 + p.2 ^ 2 - p.1 ^ 2) - 1) K_box :=
        ((continuousOn_const.add (continuousOn_snd.pow 2)).div
          (((continuousOn_const.add (continuousOn_snd.pow 2)).sub
            (continuousOn_fst.pow 2)).sqrt)
          fun p hp ↦ (Real.sqrt_pos.mpr (hΔ_pos p hp)).ne').sub continuousOn_const
      exact h1.congr fun p _ ↦ timeEnergyDensity_def p.1 p.2
    obtain ⟨M_e, hM_e⟩ := hK_comp.bddAbove_image he_cont.norm
    have hM_e_nn : 0 ≤ M_e := (norm_nonneg _).trans
      (hM_e ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩)
    have hev_half : ∀ᶠ n in atTop, Real.sqrt (d n) ≤ 1 / 2 :=
      hsqrt_lim (Iic_mem_nhds (by norm_num))
    have hdg_bd : ∀ r ∈ Icc 0 T₀, |deriv g r| ≤ 2 * α * T₀ := fun r hr ↦ by
      have h1 : deriv g r = -2 * α * r * Real.exp (-r ^ 2) := by
        dsimp only [g]; rw [deriv_gaussianProfile]
      rw [h1, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hr.1,
        show |(-2 : ℝ)| = 2 by norm_num, abs_of_pos hα]
      have hexp : Real.exp (-r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
      calc 2 * α * r * Real.exp (-r ^ 2) ≤ 2 * α * T₀ * 1 := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by positivity)) hexp
              (Real.exp_pos _).le (by positivity)
        _ = 2 * α * T₀ := mul_one _
    have hdr_eq : ∀ n r, dr (radialProfile (φn n)) 0 r = deriv (radialProfile (φn n) 0) r :=
      fun n r ↦ dr_def _ 0 r
    have hmeas_n : ∀ᶠ n in atTop, AEStronglyMeasurable (rhs_fn n)
        (volume.restrict (uIoc 0 T₀)) := Filter.Eventually.of_forall fun n ↦ by
      have hc : ContinuousOn (rhs_fn n) (Icc 0 T₀) := by
        obtain ⟨hdt_cn, hdr_cn, _, _, _⟩ := radialProfile_cont_partials hT
          (contDiffOn_radialProfile (hsol n).contDiff)
        have hsub0 : MapsTo (fun r : ℝ ↦ ((0 : ℝ), r)) (Icc 0 T₀) (Icc 0 T ×ˢ (univ : Set ℝ)) :=
          fun _ _ ↦ ⟨h0T, mem_univ _⟩
        have hdt_l : ContinuousOn (fun r ↦ dtW T (radialProfile (φn n)) 0 r) (Icc 0 T₀) :=
          hdt_cn.comp (continuousOn_const.prodMk continuousOn_id) hsub0
        have hdr_l : ContinuousOn (fun r ↦ dr (radialProfile (φn n)) 0 r) (Icc 0 T₀) :=
          hdr_cn.comp (continuousOn_const.prodMk continuousOn_id) hsub0
        have hΔ_l : ContinuousOn (fun r ↦
            1 + (dr (radialProfile (φn n)) 0 r) ^ 2 - (dtW T (radialProfile (φn n)) 0 r) ^ 2)
            (Icc 0 T₀) := (continuousOn_const.add (hdr_l.pow 2)).sub (hdt_l.pow 2)
        have hS_ne : ∀ r ∈ Icc 0 T₀,
            Real.sqrt (1 + (dr (radialProfile (φn n)) 0 r) ^ 2 -
              (dtW T (radialProfile (φn n)) 0 r) ^ 2) ≠ 0 := by
          intro r hr
          have hΔ := (isTimelike_iff T (radialProfile (φn n))).mp (hsol n).timelike 0 h0T r hr.1
          rw [radialDelta_def] at hΔ
          exact (Real.sqrt_pos.mpr hΔ).ne'
        have he_l : ContinuousOn (fun r ↦
            timeEnergyDensity (dtW T (radialProfile (φn n)) 0 r)
              (dr (radialProfile (φn n)) 0 r)) (Icc 0 T₀) :=
          (((continuousOn_const.add (hdr_l.pow 2)).div hΔ_l.sqrt hS_ne).sub
            continuousOn_const).congr fun r _ ↦ timeEnergyDensity_def _ _
        exact continuousOn_id.mul he_l
      rw [uIoc_of_le hT₀.le]
      exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hbound : ∀ᶠ n in atTop, ∀ᵐ r, r ∈ uIoc 0 T₀ → ‖rhs_fn n r‖ ≤ T₀ * M_e := by
      refine hev_half.mono fun n hn ↦ ?_
      refine Filter.Eventually.of_forall fun r hr ↦ ?_
      rw [uIoc_of_le hT₀.le] at hr
      have ha_bd : |dtW T (radialProfile (φn n)) 0 r| ≤ 1 / 2 :=
        (hhn_bd n r hr.1.le).trans hn
      have hb_bd : |dr (radialProfile (φn n)) 0 r| ≤ B := by
        rw [hdr_eq]
        have htri : |deriv (radialProfile (φn n) 0) r| ≤
            |deriv (radialProfile (φn n) 0) r - deriv g r| + |deriv g r| := by
          calc |deriv (radialProfile (φn n) 0) r|
              = |(deriv (radialProfile (φn n) 0) r - deriv g r) + deriv g r| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith [hgn_d_bd n r hr.1.le, hdg_bd r ⟨hr.1.le, hr.2⟩]
      have hmem_K : (dtW T (radialProfile (φn n)) 0 r, dr (radialProfile (φn n)) 0 r) ∈ K_box :=
        ⟨⟨by linarith [(abs_le.mp ha_bd).1], (abs_le.mp ha_bd).2⟩,
          ⟨by linarith [(abs_le.mp hb_bd).1], (abs_le.mp hb_bd).2⟩⟩
      have he_bd := hM_e ⟨_, hmem_K, rfl⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      exact mul_le_mul hr.2 (by simpa [Real.norm_eq_abs] using he_bd)
        (abs_nonneg _) hT₀.le
    have hlim_pt : ∀ᵐ r, r ∈ uIoc 0 T₀ →
        Tendsto (fun n ↦ rhs_fn n r) atTop (𝓝 (rhs_lim_fn r)) := by
      refine Filter.Eventually.of_forall fun r hr ↦ ?_
      rw [uIoc_of_le hT₀.le] at hr
      have ha_lim : Tendsto (fun n ↦ dtW T (radialProfile (φn n)) 0 r) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr <|
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall fun n ↦ by
              simpa [Real.norm_eq_abs, sub_zero] using hhn_bd n r hr.1.le)
      have hb_lim : Tendsto (fun n ↦ dr (radialProfile (φn n)) 0 r) atTop (𝓝 (deriv g r)) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr <|
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Filter.Eventually.of_forall fun n ↦ by
              simpa [Real.norm_eq_abs, hdr_eq] using hgn_d_bd n r hr.1.le)
      have hp_lim : Tendsto (fun n ↦
          (dtW T (radialProfile (φn n)) 0 r, dr (radialProfile (φn n)) 0 r))
          atTop (𝓝 (0, deriv g r)) := ha_lim.prodMk_nhds hb_lim
      have h0_mem : (0, deriv g r) ∈ interior K_box := by
        rw [interior_prod_eq, interior_Icc, interior_Icc]
        have hdr_lt : |deriv g r| < B := by linarith [hdg_bd r ⟨hr.1.le, hr.2⟩]
        exact ⟨⟨by norm_num, by norm_num⟩, abs_lt.mp hdr_lt⟩
      have hca : ContinuousAt (fun p : ℝ × ℝ ↦ timeEnergyDensity p.1 p.2) (0, deriv g r) :=
        he_cont.continuousAt (mem_interior_iff_mem_nhds.mp h0_mem)
      exact tendsto_const_nhds.mul (hca.tendsto.comp hp_lim)
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ T₀ * M_e) hmeas_n hbound intervalIntegrable_const hlim_pt
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hineq_n)

private lemma abs_exp_neg_sub_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1 + x| ≤ x ^ 2 := by
  have hlo : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hquad_pos : 0 < 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hprod : 1 ≤ (1 - x + x ^ 2) * (1 + x) := by nlinarith [pow_nonneg hx 3]
  have hexp_ge : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hprod_exp : 1 ≤ (1 - x + x ^ 2) * Real.exp x :=
    hprod.trans (mul_le_mul_of_nonneg_left hexp_ge hquad_pos.le)
  have hhi : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hprod_exp (Real.exp_pos (-x)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- No strong solution under Definition 1.1 and Definition 1.2 exists on `[0, T]` for any `T > 0`
and any smooth radial Gaussian initial datum `(α e^{-r²}, 0)` with `α > 0`. -/
theorem no_strongSolution_gaussian {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    ¬ ∃ φ : ℝ → R2 → ℝ, IsStrongSolution (gaussianInitial α) 0 T φ := by
  rintro ⟨φ, hstrong⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_etaWave_bound
  let I₃ : ℝ := ∫ ρ in (0 : ℝ)..1, ρ ^ 3 * etaWave_t 0 ρ
  have hI₃_pos : 0 < I₃ := integral_rho_cube_mul_etaWave_t_pos
  let T₀ : ℝ := min (T / 2) (min 1 (I₃ / (2 * C₀ + 3 * C₀ * α + 1)))
  have hT₀_pos : 0 < T₀ := lt_min (by positivity)
    (lt_min zero_lt_one (div_pos hI₃_pos (by positivity)))
  have hT₀_half : T₀ ≤ T / 2 := min_le_left _ _
  have hT₀_one : T₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hT₀_small : T₀ ≤ I₃ / (2 * C₀ + 3 * C₀ * α + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hineq := gaussian_initial_limit_ineq hα hT hT₀_pos hT₀_half hC₀ hstrong
  have hLHS_scale :
      ∫ r in (0 : ℝ)..T₀,
          r * ((gaussianProfile α r - α) * ((1 / T₀) * etaWave_t 0 (r / T₀))) =
        α * T₀ * ∫ ρ in (0 : ℝ)..1, ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ := by
    have heq_sub := intervalIntegral.integral_comp_mul_left
      (fun r ↦ r * ((gaussianProfile α r - α) * ((1 / T₀) * etaWave_t 0 (r / T₀))))
      (a := (0 : ℝ)) (b := 1) hT₀_pos.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at heq_sub
    have hsmul : T₀ * ∫ ρ in (0 : ℝ)..1,
        (T₀ * ρ) * ((gaussianProfile α (T₀ * ρ) - α) * ((1 / T₀) * etaWave_t 0 ((T₀ * ρ) / T₀))) =
        α * T₀ * ∫ ρ in (0 : ℝ)..1, ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      rw [gaussianProfile_def]
      have hdiv : T₀ * ρ / T₀ = ρ := mul_div_cancel_left₀ ρ hT₀_pos.ne'
      rw [hdiv]
      field_simp [hT₀_pos.ne']
    calc ∫ r in (0 : ℝ)..T₀,
          r * ((gaussianProfile α r - α) * ((1 / T₀) * etaWave_t 0 (r / T₀)))
        = T₀ * (T₀⁻¹ * ∫ r in (0 : ℝ)..T₀,
            r * ((gaussianProfile α r - α) * ((1 / T₀) * etaWave_t 0 (r / T₀)))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hT₀_pos.ne', one_mul]
      _ = T₀ * ∫ ρ in (0 : ℝ)..1,
            (T₀ * ρ) * ((gaussianProfile α (T₀ * ρ) - α) *
              ((1 / T₀) * etaWave_t 0 ((T₀ * ρ) / T₀))) := by
          rw [heq_sub]
      _ = α * T₀ * ∫ ρ in (0 : ℝ)..1,
            ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ := hsmul
  have hLHS_err :
      |(∫ ρ in (0 : ℝ)..1, ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ) -
          (-T₀ ^ 2 * I₃)| ≤
        C₀ * T₀ ^ 4 := by
    have hf1 : ContinuousOn (fun ρ : ℝ ↦ ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ)
        (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      have hexp : Continuous (fun ρ : ℝ ↦ Real.exp (-T₀ ^ 2 * ρ ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
      exact (continuousOn_id.mul (hexp.continuousOn.sub continuousOn_const)).mul
        continuousOn_etaWave_t_zero
    have hf2 : ContinuousOn (fun ρ : ℝ ↦ -T₀ ^ 2 * (ρ ^ 3 * etaWave_t 0 ρ)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul ((continuousOn_id.pow 3).mul continuousOn_etaWave_t_zero)
    have hsub :
        (∫ ρ in (0 : ℝ)..1, ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ) -
            (-T₀ ^ 2 * I₃) =
          ∫ ρ in (0 : ℝ)..1,
            ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1 + T₀ ^ 2 * ρ ^ 2) * etaWave_t 0 ρ := by
      have hconst_int : -T₀ ^ 2 * I₃ =
          ∫ ρ in (0 : ℝ)..1, -T₀ ^ 2 * (ρ ^ 3 * etaWave_t 0 ρ) := by
        dsimp only [I₃]
        rw [← intervalIntegral.integral_const_mul]
      have hint_sub := intervalIntegral.integral_sub
        (hf1.intervalIntegrable (μ := volume)) (hf2.intervalIntegrable (μ := volume))
      rw [hconst_int, ← hint_sub]
      refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
      ring
    rw [hsub, ← Real.norm_eq_abs]
    have hbd : ∀ ρ ∈ Ioc (0 : ℝ) 1,
        ‖ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1 + T₀ ^ 2 * ρ ^ 2) * etaWave_t 0 ρ‖ ≤
          C₀ * T₀ ^ 4 := by
      intro ρ hρ
      have hη := (hC₀ 0 ⟨le_rfl, zero_le_one⟩ ρ hρ (Or.inl hρ.1.le)).2.1
      have hexp := abs_exp_neg_sub_one_add_le (x := T₀ ^ 2 * ρ ^ 2) (by positivity)
      rw [show -T₀ ^ 2 * ρ ^ 2 = -(T₀ ^ 2 * ρ ^ 2) by ring, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hρ.1]
      have h1 : ρ * |Real.exp (-(T₀ ^ 2 * ρ ^ 2)) - 1 + T₀ ^ 2 * ρ ^ 2| ≤
        1 * (T₀ ^ 2 * ρ ^ 2) ^ 2 :=
        mul_le_mul hρ.2 hexp (abs_nonneg _) zero_le_one
      have h2 : (T₀ ^ 2 * ρ ^ 2) ^ 2 ≤ T₀ ^ 4 := by
        have hρ4 : ρ ^ 4 ≤ 1 := pow_le_one₀ hρ.1.le hρ.2
        calc (T₀ ^ 2 * ρ ^ 2) ^ 2 = T₀ ^ 4 * ρ ^ 4 := by ring
          _ ≤ T₀ ^ 4 * 1 := mul_le_mul_of_nonneg_left hρ4 (by positivity)
          _ = T₀ ^ 4 := mul_one _
      calc ρ * |Real.exp (-(T₀ ^ 2 * ρ ^ 2)) - 1 + T₀ ^ 2 * ρ ^ 2| * |etaWave_t 0 ρ|
          ≤ T₀ ^ 4 * C₀ := mul_le_mul (h1.trans (by linarith)) hη (abs_nonneg _) (by positivity)
        _ = C₀ * T₀ ^ 4 := mul_comm _ _
    have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall hbd) (intervalIntegrable_const (μ := volume))
    simpa using hle
  have hLHS_lb : α * I₃ * T₀ ^ 3 - α * C₀ * T₀ ^ 5 ≤
      |∫ r in (0 : ℝ)..T₀,
        r * ((gaussianProfile α r - α) * ((1 / T₀) * etaWave_t 0 (r / T₀)))| := by
    rw [hLHS_scale, abs_mul, abs_of_pos (mul_pos hα hT₀_pos)]
    have htri : T₀ ^ 2 * I₃ ≤
        |∫ ρ in (0 : ℝ)..1, ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ| +
          C₀ * T₀ ^ 4 := by
      let A : ℝ := ∫ ρ in (0 : ℝ)..1, ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ
      let Bv : ℝ := -T₀ ^ 2 * I₃
      have h1 : |Bv| ≤ |A| + |A - Bv| := by
        calc |Bv| = |A - (A - Bv)| := by congr 1; ring
          _ ≤ |A| + |A - Bv| := abs_sub _ _
      have h2 : |Bv| = T₀ ^ 2 * I₃ := by
        dsimp only [Bv]
        rw [abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hT₀_pos), abs_of_pos hI₃_pos]
      have h3 : |A - Bv| ≤ C₀ * T₀ ^ 4 := by
        dsimp only [A, Bv]
        exact hLHS_err
      linarith
    calc α * I₃ * T₀ ^ 3 - α * C₀ * T₀ ^ 5
        = (α * T₀) * (T₀ ^ 2 * I₃ - C₀ * T₀ ^ 4) := by ring
      _ ≤ (α * T₀) *
          |∫ ρ in (0 : ℝ)..1, ρ * (Real.exp (-T₀ ^ 2 * ρ ^ 2) - 1) * etaWave_t 0 ρ| := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hRHS_ub :
      (3 * C₀) * ∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity 0 (deriv (gaussianProfile α) r) ≤
        (3 / 2 : ℝ) * C₀ * α ^ 2 * T₀ ^ 4 := by
    have hint1 : IntervalIntegrable
        (fun r : ℝ ↦ r * timeEnergyDensity 0 (deriv (gaussianProfile α) r)) volume 0 T₀ := by
      have hc : ContinuousOn
          (fun r : ℝ ↦ r * timeEnergyDensity 0 (deriv (gaussianProfile α) r)) (uIcc 0 T₀) := by
        rw [uIcc_of_le hT₀_pos.le]
        have hdr_c : ContinuousOn (fun r ↦ deriv (gaussianProfile α) r) (Icc 0 T₀) := by
          have heq : (fun r ↦ deriv (gaussianProfile α) r) =
              fun r ↦ -2 * α * r * Real.exp (-r ^ 2) := funext (deriv_gaussianProfile α)
          rw [heq]
          exact (continuousOn_const.mul continuousOn_id).mul
            (Real.continuous_exp.comp (continuous_id.pow 2).neg).continuousOn
        have hS_ne : ∀ r ∈ Icc 0 T₀,
            Real.sqrt (1 + (deriv (gaussianProfile α) r) ^ 2 - 0 ^ 2) ≠ 0 := fun r _ ↦
          (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (deriv (gaussianProfile α) r)])).ne'
        have he_c : ContinuousOn (fun r ↦ timeEnergyDensity 0 (deriv (gaussianProfile α) r))
            (Icc 0 T₀) := by
          have h1 : ContinuousOn (fun r ↦
              (1 + (deriv (gaussianProfile α) r) ^ 2) /
                Real.sqrt (1 + (deriv (gaussianProfile α) r) ^ 2 - 0 ^ 2) - 1) (Icc 0 T₀) :=
            ((continuousOn_const.add (hdr_c.pow 2)).div
              (((continuousOn_const.add (hdr_c.pow 2)).sub continuousOn_const).sqrt)
              hS_ne).sub continuousOn_const
          exact h1.congr fun r _ ↦ timeEnergyDensity_def _ _
        exact continuousOn_id.mul he_c
      exact hc.intervalIntegrable
    have hint2 : IntervalIntegrable (fun r : ℝ ↦ 2 * α ^ 2 * r ^ 3) volume 0 T₀ :=
      (continuous_const.mul (continuous_id.pow 3)).continuousOn.intervalIntegrable
    have hmono :
        ∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity 0 (deriv (gaussianProfile α) r) ≤
          ∫ r in (0 : ℝ)..T₀, 2 * α ^ 2 * r ^ 3 := by
      refine intervalIntegral.integral_mono_on hT₀_pos.le hint1 hint2 fun r hr ↦ ?_
      have hle : timeEnergyDensity 0 (deriv (gaussianProfile α) r) ≤
          (-2 * α * r * Real.exp (-r ^ 2)) ^ 2 / 2 := by
        rw [deriv_gaussianProfile]
        exact timeEnergyDensity_zero_left_le _
      have hexp : Real.exp (-r ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
      have hsq : (-2 * α * r * Real.exp (-r ^ 2)) ^ 2 ≤ 4 * α ^ 2 * r ^ 2 := by
        have h1 : (Real.exp (-r ^ 2)) ^ 2 ≤ 1 := by nlinarith [(Real.exp_pos (-r ^ 2)).le, hexp]
        calc (-2 * α * r * Real.exp (-r ^ 2)) ^ 2
            = 4 * α ^ 2 * r ^ 2 * (Real.exp (-r ^ 2)) ^ 2 := by ring
          _ ≤ 4 * α ^ 2 * r ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * α ^ 2 * r ^ 2 := mul_one _
      calc r * timeEnergyDensity 0 (deriv (gaussianProfile α) r)
          ≤ r * ((-2 * α * r * Real.exp (-r ^ 2)) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hle hr.1
        _ ≤ r * ((4 * α ^ 2 * r ^ 2) / 2) := by
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by norm_num)) hr.1
        _ = 2 * α ^ 2 * r ^ 3 := by ring
    have heval : ∫ r in (0 : ℝ)..T₀, 2 * α ^ 2 * r ^ 3 = (1 / 2 : ℝ) * α ^ 2 * T₀ ^ 4 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r : ℝ ↦ (1 / 2 : ℝ) * α ^ 2 * r ^ 4)
        (f' := fun r : ℝ ↦ 2 * α ^ 2 * r ^ 3)
        (a := (0 : ℝ)) (b := T₀)
        (fun r _ ↦
          (((hasDerivAt_id' r).pow 4).const_mul ((1 / 2 : ℝ) * α ^ 2)).congr_deriv (by ring))
        hint2
      rw [hftc]
      ring
    calc (3 * C₀) * ∫ r in (0 : ℝ)..T₀, r * timeEnergyDensity 0 (deriv (gaussianProfile α) r)
        ≤ (3 * C₀) * ((1 / 2 : ℝ) * α ^ 2 * T₀ ^ 4) := by
          exact mul_le_mul_of_nonneg_left (hmono.trans_eq heval) (by positivity)
      _ = (3 / 2 : ℝ) * C₀ * α ^ 2 * T₀ ^ 4 := by ring
  have hcomb : α * I₃ * T₀ ^ 3 ≤ α * C₀ * T₀ ^ 5 + (3 / 2 : ℝ) * C₀ * α ^ 2 * T₀ ^ 4 := by
    linarith [hLHS_lb, hineq, hRHS_ub]
  have hdiv_ineq : I₃ ≤ C₀ * T₀ ^ 2 + (3 / 2 : ℝ) * C₀ * α * T₀ := by
    have hden : 0 < α * T₀ ^ 3 := mul_pos hα (pow_pos hT₀_pos 3)
    have hmul : α * T₀ ^ 3 * I₃ ≤ α * T₀ ^ 3 * (C₀ * T₀ ^ 2 + (3 / 2 : ℝ) * C₀ * α * T₀) := by
      linarith
    exact le_of_mul_le_mul_left hmul hden
  have hT₀_sq : T₀ ^ 2 ≤ T₀ := by nlinarith [hT₀_pos, hT₀_one]
  have hbound_T₀ : C₀ * T₀ ^ 2 + (3 / 2 : ℝ) * C₀ * α * T₀ ≤
      (C₀ + (3 / 2 : ℝ) * C₀ * α) * T₀ := by
    nlinarith [hC₀_pos.le]
  have hT₀_lt : (C₀ + (3 / 2 : ℝ) * C₀ * α) * T₀ < I₃ := by
    have h1 : T₀ * (2 * C₀ + 3 * C₀ * α + 1) ≤ I₃ :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₀ + 3 * C₀ * α + 1)).mp hT₀_small
    linarith [hC₀_pos, hT₀_pos, mul_pos hC₀_pos (mul_pos hα hT₀_pos)]
  linarith

/-- Refutation of Theorem 1.4 (`\label{1.4}`, `main.tex:179-186`): for every `ε > 0` and `T > 0`,
no strong solution under Definition 1.1 and Definition 1.2 exists on `[0, T]` for the small-norm
smooth radial Gaussian initial datum `((ε / 2) e^{-r²}, 0)` (which satisfies
`‖(φ₀, φ₁)‖² = ε² / 2 < ε²` and `φ₁(0) = 0`). -/
theorem refutation_theorem_1_4 {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    ¬ ∃ φ : ℝ → R2 → ℝ, IsStrongSolution (gaussianInitial (ε / 2)) 0 T φ :=
  no_strongSolution_gaussian (half_pos hε) hT

/-- Parameterized refutation of Theorem 1.5 (`\label{1.5}`, `main.tex:189-191`): for every `α > 0`,
no local strong solution under Definition 1.1 and Definition 1.2 exists on `[0, δ]` for any `δ > 0`
from initial data `(α e^{-r²}, 0)`. -/
theorem refutation_theorem_1_5_general {α : ℝ} (hα : 0 < α) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ φ : ℝ → R2 → ℝ, IsStrongSolution (gaussianInitial α) 0 δ φ := by
  rintro ⟨δ, hδ, h⟩
  exact no_strongSolution_gaussian hα hδ h

/-- Refutation of Theorem 1.5 (`\label{1.5}`, `main.tex:189-191`): for the smooth radial Gaussian
initial datum `(e^{-r²}, 0) ∈ H²_rad(ℝ²) × H¹_rad(ℝ²)` with `φ₁ = 0`, no strong solution under
Definition 1.1 and Definition 1.2 exists on `[0, δ]` for any `δ > 0`. -/
theorem refutation_theorem_1_5 :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∃ φ : ℝ → R2 → ℝ, IsStrongSolution (gaussianInitial 1) 0 δ φ :=
  refutation_theorem_1_5_general one_pos

end Papers.arxiv_2212_08828
