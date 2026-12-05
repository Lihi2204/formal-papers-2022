module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Chang Hung, "Generalization of
   Completely Monotone Conjecture for Tsallis entropy", arXiv:2212.09269v1,
   https://arxiv.org/abs/2212.09269. Original paper Copyright (c) 2022 Li-Chang Hung, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09269.TailIntegrability

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# First-Order Time Derivative of Tsallis and Shannon Entropy

Section 2 Theorem 2.2 of Li-Chang Hung, *"Generalization of Completely Monotone Conjecture for
Tsallis entropy"* (`arXiv:2212.09269v1`): rigorous differentiation under the integral sign and
integration by parts for `∫ u(t, x)^α dx`, proving Theorem 2.2 (`d/dt H_α[u(t)] ≥ 0`) for all
`α ∈ (0, 1) ∪ (1, ∞)` under `HasAlphaHeatDecay α g` (automatic when `α > 1`), together with the
matching Shannon (`α = 1`) derivative identity and unified `α > 0` formulation.

## Main declarations

* `hasDerivAt_integral_rpow_heatSolution`
* `hasDerivAt_tsallisDiffEntropy_heatSolution`
* `hasDerivAt_shannonDiffEntropy_heatSolution`
* `hasDerivAt_tsallisDiffEntropy_heatSolution_all`

## Source correspondence (`arXiv:2212.09269v1`)

* Theorem 2.2 (`\thlabel{thm: First Time Derivative}`, `main.tex:493-559`):
  `hasDerivAt_tsallisDiffEntropy_heatSolution` and the unified `α > 0` identity
  `hasDerivAt_tsallisDiffEntropy_heatSolution_all`.

## Formalization Notes

For `α ∈ (0, 1)` and `α = 1`, bounded continuous probability density data `g ∈ C(ℝ) ∩ L^∞(ℝ)`
alone do not guarantee `u(t, ·)^α ∈ L¹(ℝ)` (`not_integrable_rpow_half_heatSolution_cauchy`) or
`u(t, ·) log u(t, ·) ∈ L¹(ℝ)` (`not_integrable_mul_log_heatSolution_inv_log_sq` in
`TailIntegrability.lean`). Adding `HasAlphaHeatDecay α g` (a finite `q`-th moment with
`q > (1 - α) / α` for `0 < α < 1`, polylogarithmic moments at `α = 1`, and automatic for `α > 1`)
repairs Theorem 2.2 sharply; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2212_09269

open Filter MeasureTheory Real Set
open scoped Topology

noncomputable section

section FirstOrderDerivative

/-- Integrability and time derivative of `t ↦ ∫ x, (heatSolution g t x) ^ α` for all `α > 0`
satisfying `HasAlphaHeatDecay α g`. -/
theorem hasDerivAt_integral_rpow_heatSolution {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ (heatSolution g t x) ^ α) volume ∧
      Integrable (fun x : ℝ ↦ (heatSolution g t x) ^ α *
        (deriv (heatSolution g t) x / heatSolution g t x) ^ 2) volume ∧
      HasDerivAt (fun s : ℝ ↦ ∫ x : ℝ, (heatSolution g s x) ^ α)
        (-(α * (α - 1) / 2) * ∫ x : ℝ, (heatSolution g t x) ^ α *
          (deriv (heatSolution g t) x / heatSolution g t x) ^ 2) t := by
  let sSet : Set ℝ := Icc (t / 2) (2 * t)
  have hsSet : sSet ∈ 𝓝 t :=
    mem_nhds_iff.mpr ⟨Ioo (t / 2) (2 * t), Ioo_subset_Icc_self, isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩
  obtain ⟨w0, hw0_int, hw0⟩ := exists_integrable_bound_rpow_mul_prod_logDeriv_heatSolution
    hgc hM hg hα hdec (half_pos ht) (by linarith : t / 2 ≤ 2 * t) ∅ (fun _ ↦ 0)
  obtain ⟨w2, hw2_int, hw2⟩ := exists_integrable_bound_rpow_mul_prod_logDeriv_heatSolution
    hgc hM hg hα hdec (half_pos ht) (by linarith : t / 2 ≤ 2 * t) {2} (fun _ ↦ 1)
  obtain ⟨w11, hw11_int, hw11⟩ := exists_integrable_bound_rpow_mul_prod_logDeriv_heatSolution
    hgc hM hg hα hdec (half_pos ht) (by linarith : t / 2 ≤ 2 * t) {1} (fun _ ↦ 2)
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (fun x : ℝ ↦ (heatSolution g s x) ^ α) volume := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hc : Continuous (heatSolution g s) :=
      (continuous_heatSolution hgc hM).comp (continuous_const.prodMk continuous_id)
    exact (hc.rpow_const fun x ↦ Or.inl (pos_heatSolution hgc hg hs x).ne').aestronglyMeasurable
  have hF_int : Integrable (fun x : ℝ ↦ (heatSolution g t x) ^ α) volume := by
    refine hw0_int.mono' hF_meas.self_of_nhds (ae_of_all _ fun x ↦ ?_)
    have h0 := hw0 t ⟨by linarith, by linarith⟩ x
    simpa [Real.norm_eq_abs] using h0
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ (α / 2 : ℝ) * (heatSolution g t x) ^ α *
        (iteratedDeriv 2 (heatSolution g t) x / heatSolution g t x)) volume := by
    have hc0 : Continuous (heatSolution g t) :=
      (continuous_heatSolution hgc hM).comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (iteratedDeriv 2 (heatSolution g t)) :=
      (contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht).continuous_iteratedDeriv
        2 (by simp)
    have hc_pow : Continuous (fun x : ℝ ↦ (heatSolution g t x) ^ α) :=
      hc0.rpow_const fun x ↦ Or.inl (pos_heatSolution hgc hg ht x).ne'
    have hc_div :
        Continuous (fun x : ℝ ↦ iteratedDeriv 2 (heatSolution g t) x / heatSolution g t x) :=
      hc2.div hc0 fun x ↦ (pos_heatSolution hgc hg ht x).ne'
    exact ((hc_pow.const_mul (α / 2)).mul hc_div).aestronglyMeasurable
  have hbound_ae : ∀ᵐ x ∂volume, ∀ s ∈ sSet,
      ‖(α / 2 : ℝ) * (heatSolution g s x) ^ α *
        (iteratedDeriv 2 (heatSolution g s) x / heatSolution g s x)‖ ≤ (α / 2) * w2 x := by
    filter_upwards with x s hs
    have h2 := hw2 s hs x
    simp only [Finset.prod_singleton, pow_one] at h2
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ α / 2), mul_assoc (α / 2),
      ← norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hdiff_ae : ∀ᵐ x ∂volume, ∀ s ∈ sSet,
      HasDerivAt (fun τ ↦ (heatSolution g τ x) ^ α)
        ((α / 2 : ℝ) * (heatSolution g s x) ^ α *
          (iteratedDeriv 2 (heatSolution g s) x / heatSolution g s x)) s := by
    filter_upwards with x s hs
    have hs_pos : 0 < s := by linarith [hs.1]
    have hu_pos : 0 < heatSolution g s x := pos_heatSolution hgc hg hs_pos x
    have hud := hasDerivAt_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) hs_pos x
    have hrp := hud.rpow_const (p := α) (Or.inl hu_pos.ne')
    refine hrp.congr_deriv ?_
    have hpow : (heatSolution g s x) ^ (α - 1) = (heatSolution g s x) ^ α / heatSolution g s x := by
      rw [eq_div_iff hu_pos.ne', ← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
    rw [hpow]; ring
  obtain ⟨hF'_int, hderiv_raw⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hsSet hF_meas
    hF_int hF'_meas hbound_ae (hw2_int.const_mul (α / 2)) hdiff_ae
  have hprod_int : Integrable (fun x : ℝ ↦
      (heatSolution g t x) ^ α * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2) volume := by
    have hc0 : Continuous (heatSolution g t) :=
      (continuous_heatSolution hgc hM).comp (continuous_const.prodMk continuous_id)
    have hc1 : Continuous (deriv (heatSolution g t)) :=
      (contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht).continuous_deriv
        (by simp)
    have hc_pow : Continuous (fun x : ℝ ↦ (heatSolution g t x) ^ α) :=
      hc0.rpow_const fun x ↦ Or.inl (pos_heatSolution hgc hg ht x).ne'
    have hc_div : Continuous (fun x : ℝ ↦ deriv (heatSolution g t) x / heatSolution g t x) :=
      hc1.div hc0 fun x ↦ (pos_heatSolution hgc hg ht x).ne'
    refine hw11_int.mono' (hc_pow.mul (hc_div.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have h11 := hw11 t ⟨by linarith, by linarith⟩ x
    have hnn := mul_nonneg (Real.rpow_nonneg (nonneg_heatSolution hg.nonneg t x) α)
      (sq_nonneg (deriv (heatSolution g t) x / heatSolution g t x))
    simp only [Finset.prod_singleton, iteratedDeriv_one] at h11
    rw [abs_of_nonneg hnn] at h11
    rwa [Real.norm_of_nonneg hnn]
  have hibp :
      ∫ x : ℝ, (heatSolution g t x) ^ α *
          (iteratedDeriv 2 (heatSolution g t) x / heatSolution g t x) =
        -(α - 1) * ∫ x : ℝ,
          (heatSolution g t x) ^ α * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2 := by
    let F : ℝ → ℝ := fun x ↦
      (heatSolution g t x) ^ α * (deriv (heatSolution g t) x / heatSolution g t x)
    let F' : ℝ → ℝ := fun x ↦
      (heatSolution g t x) ^ α * (iteratedDeriv 2 (heatSolution g t) x / heatSolution g t x) +
        (α - 1) *
          ((heatSolution g t x) ^ α * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2)
    have huc : ContDiff ℝ (⊤ : ℕ∞) (heatSolution g t) :=
      contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x ↦ by
      have hu_pos : 0 < heatSolution g t x := pos_heatSolution hgc hg ht x
      have hd1 : HasDerivAt (heatSolution g t) (deriv (heatSolution g t) x) x :=
        (huc.differentiable (by simp) x).hasDerivAt
      have hd2 :
          HasDerivAt (deriv (heatSolution g t)) (iteratedDeriv 2 (heatSolution g t) x) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((huc.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'.differentiable
          one_ne_zero x).hasDerivAt
      have hpow_d : HasDerivAt (fun y ↦ (heatSolution g t y) ^ (α - 1))
          ((α - 1) * (heatSolution g t x) ^ (α - 2) * deriv (heatSolution g t) x) x := by
        have hr := hd1.rpow_const (p := α - 1) (Or.inl hu_pos.ne')
        refine hr.congr_deriv ?_
        rw [show α - 1 - 1 = α - 2 by ring]; ring
      have hF_eq : F = fun y ↦ (heatSolution g t y) ^ (α - 1) * deriv (heatSolution g t) y := by
        funext y
        have hy_pos : 0 < heatSolution g t y := pos_heatSolution hgc hg ht y
        have hpow : (heatSolution g t y) ^ (α - 1) =
            (heatSolution g t y) ^ α / heatSolution g t y := by
          rw [eq_div_iff hy_pos.ne', ← Real.rpow_add_one hy_pos.ne', sub_add_cancel]
        dsimp only [F]; rw [hpow]; ring
      rw [hF_eq]
      refine (hpow_d.mul hd2).congr_deriv ?_
      have ha1 :
          (heatSolution g t x) ^ (α - 1) = (heatSolution g t x) ^ α / heatSolution g t x := by
        rw [eq_div_iff hu_pos.ne', ← Real.rpow_add_one hu_pos.ne', sub_add_cancel]
      have ha2 : (heatSolution g t x) ^ (α - 2) =
          (heatSolution g t x) ^ α / (heatSolution g t x) ^ 2 := by
        rw [eq_div_iff (pow_pos hu_pos 2).ne', ← Real.rpow_natCast _ 2, ← Real.rpow_add hu_pos]
        congr 1; ring
      dsimp only [F']
      rw [ha1, ha2]; ring
    have h2_int : Integrable (fun x : ℝ ↦
        (heatSolution g t x) ^ α * (iteratedDeriv 2 (heatSolution g t) x / heatSolution g t x))
        volume := by
      simpa only [mul_assoc] using (hF'_int.const_mul (2 / α)).congr (ae_of_all _ fun x ↦ by
        field_simp [hα.ne'])
    have hF'_int : Integrable F' volume := h2_int.add (hprod_int.const_mul (α - 1))
    have hbot : Tendsto F atBot (𝓝 0) :=
      ((tendsto_rpow_mul_prod_logDeriv_cocompact hgc hM hg hα ht {1} (fun _ ↦ 1)).congr
        fun x ↦ by simp [F, iteratedDeriv_one]).mono_left
        ((cocompact_eq_atBot_atTop (α := ℝ)).symm ▸ le_sup_left)
    have htop : Tendsto F atTop (𝓝 0) :=
      ((tendsto_rpow_mul_prod_logDeriv_cocompact hgc hM hg hα ht {1} (fun _ ↦ 1)).congr
        fun x ↦ by simp [F, iteratedDeriv_one]).mono_left
        ((cocompact_eq_atBot_atTop (α := ℝ)).symm ▸ le_sup_right)
    have hzero : ∫ x : ℝ, F' x = 0 := by
      simpa using integral_of_hasDerivAt_of_tendsto hF_deriv hF'_int hbot htop
    dsimp only [F'] at hzero
    rw [integral_add h2_int (hprod_int.const_mul (α - 1)), integral_const_mul] at hzero
    linarith
  refine ⟨hF_int, hprod_int, ?_⟩
  have heq_deriv :
      ∫ x : ℝ, (α / 2 : ℝ) * (heatSolution g t x) ^ α *
          (iteratedDeriv 2 (heatSolution g t) x / heatSolution g t x) =
        -(α * (α - 1) / 2) *
          ∫ x : ℝ, (heatSolution g t x) ^ α *
            (deriv (heatSolution g t) x / heatSolution g t x) ^ 2 := by
    simp_rw [mul_assoc (α / 2)]
    rw [integral_const_mul, hibp]
    ring
  rwa [heq_deriv] at hderiv_raw

/-- First-order time derivative of Tsallis differential entropy for `α ∈ (0, 1) ∪ (1, ∞)` under
`HasAlphaHeatDecay α g` (automatic for `α > 1`):
`d/dt H_α[u(t)] = (α / 2) ∫ u^{α - 2} (u_x)^2 dx ≥ 0`. -/
theorem hasDerivAt_tsallisDiffEntropy_heatSolution {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα₀ : 0 < α) (hα₁ : α ≠ 1) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s))
        ((α / 2) * ∫ x : ℝ, (heatSolution g t x) ^ (α - 2) * (deriv (heatSolution g t) x) ^ 2) t ∧
      0 ≤ (α / 2) * ∫ x : ℝ,
        (heatSolution g t x) ^ (α - 2) * (deriv (heatSolution g t) x) ^ 2 := by
  have hd := (hasDerivAt_integral_rpow_heatSolution hgc hM hg hα₀ hdec ht).2.2
  have hts : (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s)) =
      fun s : ℝ ↦ (α - 1)⁻¹ * (1 - ∫ x : ℝ, (heatSolution g s x) ^ α) :=
    funext fun s ↦ tsallisDiffEntropy_of_ne_one hα₁ _
  have hchain : HasDerivAt (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s))
      ((α / 2) * ∫ x : ℝ,
        (heatSolution g t x) ^ α * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2) t := by
    rw [hts]
    refine (((hasDerivAt_const t 1).sub hd).const_mul (α - 1)⁻¹).congr_deriv ?_
    have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα₁
    field_simp [hα_sub]
    ring
  have heq : (∫ x : ℝ,
        (heatSolution g t x) ^ α * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2) =
      ∫ x : ℝ, (heatSolution g t x) ^ (α - 2) * (deriv (heatSolution g t) x) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hu_pos := pos_heatSolution hgc hg ht x
    have hpow : (heatSolution g t x) ^ (α - 2) =
        (heatSolution g t x) ^ α / (heatSolution g t x) ^ 2 := by
      rw [eq_div_iff (pow_pos hu_pos 2).ne', ← Real.rpow_natCast _ 2, ← Real.rpow_add hu_pos]
      congr 1; ring
    dsimp only; rw [hpow, div_pow]; ring
  rw [heq] at hchain
  refine ⟨hchain, mul_nonneg (by positivity) (integral_nonneg fun x ↦ ?_)⟩
  exact mul_nonneg (Real.rpow_nonneg (nonneg_heatSolution hg.nonneg t x) _) (sq_nonneg _)

/-- Shannon (`α = 1`) time-derivative identity under `HasAlphaHeatDecay 1 g`:
`d/dt h(u(t)) = (1 / 2) ∫ u (u_x / u)^2 dx`. -/
theorem hasDerivAt_shannonDiffEntropy_heatSolution {g : ℝ → ℝ} {M : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hdec : HasAlphaHeatDecay 1 g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s))
      ((1 / 2 : ℝ) * ∫ x : ℝ,
        heatSolution g t x * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2) t := by
  let sSet : Set ℝ := Icc (t / 2) (2 * t)
  have hsSet : sSet ∈ 𝓝 t :=
    mem_nhds_iff.mpr ⟨Ioo (t / 2) (2 * t), Ioo_subset_Icc_self, isOpen_Ioo,
      ⟨by linarith, by linarith⟩⟩
  obtain ⟨w_log, hw_log_int, hw_log⟩ := exists_integrable_bound_rpow_mul_log_heatSolution hgc hM hg
    one_pos hdec (half_pos ht) (by linarith : t / 2 ≤ 2 * t) 2
  obtain ⟨w4, hw4_int, hw4⟩ := exists_integrable_bound_rpow_mul_log_heatSolution hgc hM hg
    one_pos hdec (half_pos ht) (by linarith : t / 2 ≤ 2 * t) 4
  obtain ⟨w11, hw11_int, hw11⟩ := exists_integrable_bound_rpow_mul_prod_logDeriv_heatSolution
    hgc hM hg one_pos hdec (half_pos ht) (by linarith : t / 2 ≤ 2 * t) {1} (fun _ ↦ 2)
  obtain ⟨C₁, hC₁, hb1⟩ := exists_abs_iteratedDeriv_heatSolution_le_on_Icc hgc hM hg (half_pos ht)
    (by linarith : t / 2 ≤ 2 * t) 1
  obtain ⟨C₂, hC₂, hb2⟩ := exists_abs_iteratedDeriv_heatSolution_le_on_Icc hgc hM hg (half_pos ht)
    (by linarith : t / 2 ≤ 2 * t) 2
  let B₀ : ℝ := max (Real.exp 1) (|M| + 1)
  let C_log : ℝ := max 1 |Real.log B₀|
  have hlog_abs : ∀ s ∈ sSet, ∀ x : ℝ,
      |Real.log (heatSolution g s x)| ≤
        C_log * Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) := by
    intro s hs x
    have hs_pos := lt_of_lt_of_le (half_pos ht) hs.1
    have hu_pos := pos_heatSolution hgc hg hs_pos x
    have hu_le : heatSolution g s x ≤ B₀ :=
      (le_trans (le_abs_self _) (abs_heatSolution_le hM s x)).trans
        ((by linarith [le_abs_self M] : M ≤ |M| + 1).trans (le_max_right _ _))
    rcases le_or_gt 1 (heatSolution g s x) with hu1 | hu1
    · rw [abs_of_nonneg (Real.log_nonneg hu1)]
      have h1 : Real.log (heatSolution g s x) ≤ Real.log B₀ := Real.log_le_log hu_pos hu_le
      have h2 : 1 ≤ Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) := by
        simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos 1) (by linarith [inv_pos.mpr hu_pos])
      calc Real.log (heatSolution g s x) ≤ |Real.log B₀| := h1.trans (le_abs_self _)
        _ ≤ C_log * 1 := by linarith [le_max_right 1 |Real.log B₀|]
        _ ≤ C_log * Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    · rw [abs_of_neg (Real.log_neg hu_pos hu1), ← Real.log_inv]
      have hinv_gt : 1 < (heatSolution g s x)⁻¹ := (one_lt_inv₀ hu_pos).mpr hu1
      have h1 : Real.log ((heatSolution g s x)⁻¹) ≤
          Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) :=
        Real.log_le_log (inv_pos.mpr hu_pos) (by linarith [Real.exp_pos 1])
      calc Real.log ((heatSolution g s x)⁻¹)
          = 1 * Real.log ((heatSolution g s x)⁻¹) := (one_mul _).symm
        _ ≤ C_log * Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) :=
            mul_le_mul (le_max_left _ _) h1 (Real.log_nonneg hinv_gt.le) (by positivity)
  have hlog_add_abs : ∀ s ∈ sSet, ∀ x : ℝ,
      |Real.log (heatSolution g s x) + 1| ≤
        (C_log + 1) * (√(Real.log (Real.exp 1 + (heatSolution g s x)⁻¹))) ^ 2 := by
    intro s hs x
    have hs_pos := lt_of_lt_of_le (half_pos ht) hs.1
    have hu_pos := pos_heatSolution hgc hg hs_pos x
    have hL_ge : 1 ≤ Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) := by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (by linarith [inv_pos.mpr hu_pos])
    have hsq : (√(Real.log (Real.exp 1 + (heatSolution g s x)⁻¹))) ^ 2 =
        Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) :=
      Real.sq_sqrt (by linarith)
    rw [hsq]
    calc |Real.log (heatSolution g s x) + 1|
        ≤ |Real.log (heatSolution g s x)| + |1| := abs_add_le _ _
      _ = |Real.log (heatSolution g s x)| + 1 := by rw [abs_one]
      _ ≤ C_log * Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) +
            Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) :=
          add_le_add (hlog_abs s hs x) hL_ge
      _ = (C_log + 1) * Real.log (Real.exp 1 + (heatSolution g s x)⁻¹) := by ring
  have hF_meas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable
        (fun x : ℝ ↦ heatSolution g s x * Real.log (heatSolution g s x)) volume := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hc : Continuous (heatSolution g s) :=
      (continuous_heatSolution hgc hM).comp (continuous_const.prodMk continuous_id)
    have hcl : Continuous (fun x : ℝ ↦ Real.log (heatSolution g s x)) :=
      hc.log fun x ↦ (pos_heatSolution hgc hg hs x).ne'
    exact (hc.mul hcl).aestronglyMeasurable
  have hF_int :
      Integrable (fun x : ℝ ↦ heatSolution g t x * Real.log (heatSolution g t x)) volume := by
    refine (hw_log_int.const_mul C_log).mono' hF_meas.self_of_nhds (ae_of_all _ fun x ↦ ?_)
    have hu_pos := pos_heatSolution hgc hg ht x
    have hL_nn : 0 ≤ Real.log (Real.exp 1 + (heatSolution g t x)⁻¹) := by
      have hge : 1 ≤ Real.log (Real.exp 1 + (heatSolution g t x)⁻¹) := by
        simpa [Real.log_exp] using
          Real.log_le_log (Real.exp_pos 1) (by linarith [inv_pos.mpr hu_pos])
      linarith
    have hw := hw_log t ⟨by linarith, by linarith⟩ x
    rw [Real.rpow_one, Real.sq_sqrt hL_nn, abs_of_nonneg (mul_nonneg hu_pos.le hL_nn)] at hw
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hu_pos]
    calc heatSolution g t x * |Real.log (heatSolution g t x)|
        ≤ heatSolution g t x * (C_log * Real.log (Real.exp 1 + (heatSolution g t x)⁻¹)) :=
          mul_le_mul_of_nonneg_left (hlog_abs t ⟨by linarith, by linarith⟩ x) hu_pos.le
      _ = C_log * (heatSolution g t x * Real.log (Real.exp 1 + (heatSolution g t x)⁻¹)) := by ring
      _ ≤ C_log * w_log x := mul_le_mul_of_nonneg_left hw (by positivity)
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log (heatSolution g t x) + 1) *
        iteratedDeriv 2 (heatSolution g t) x) volume := by
    have hc0 : Continuous (heatSolution g t) :=
      (continuous_heatSolution hgc hM).comp (continuous_const.prodMk continuous_id)
    have hc2 : Continuous (iteratedDeriv 2 (heatSolution g t)) :=
      (contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht).continuous_iteratedDeriv
        2 (by simp)
    have hcl : Continuous (fun x : ℝ ↦ Real.log (heatSolution g t x) + 1) :=
      (hc0.log fun x ↦ (pos_heatSolution hgc hg ht x).ne').add continuous_const
    exact ((hcl.const_mul (1 / 2 : ℝ)).mul hc2).aestronglyMeasurable
  let Kbd : ℝ := (1 / 2 : ℝ) * (C_log + 1) * C₂
  have hbound_ae : ∀ᵐ x ∂volume, ∀ s ∈ sSet,
      ‖(1 / 2 : ℝ) * (Real.log (heatSolution g s x) + 1) *
        iteratedDeriv 2 (heatSolution g s) x‖ ≤ Kbd * w4 x := by
    filter_upwards with x s hs
    have hs_pos := lt_of_lt_of_le (half_pos ht) hs.1
    have hu_pos := pos_heatSolution hgc hg hs_pos x
    have h1 := hlog_add_abs s hs x
    have h2 := hb2 s hs x
    have hw := hw4 s hs x
    rw [Real.rpow_one] at hw
    rw [abs_of_nonneg (mul_nonneg hu_pos.le (pow_nonneg (Real.sqrt_nonneg _) _))] at hw
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.log (heatSolution g s x) + 1| *
          |iteratedDeriv 2 (heatSolution g s) x|
        ≤ (1 / 2 : ℝ) * ((C_log + 1) * (√(Real.log (Real.exp 1 + (heatSolution g s x)⁻¹))) ^ 2) *
            (C₂ * heatSolution g s x *
              (√(Real.log (Real.exp 1 + (heatSolution g s x)⁻¹))) ^ 2) := by
          gcongr
      _ = Kbd * (heatSolution g s x *
            (√(Real.log (Real.exp 1 + (heatSolution g s x)⁻¹))) ^ 4) := by
          dsimp only [Kbd]
          rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]; ring
      _ ≤ Kbd * w4 x := by gcongr
  have hdiff_ae : ∀ᵐ x ∂volume, ∀ s ∈ sSet,
      HasDerivAt (fun τ ↦ heatSolution g τ x * Real.log (heatSolution g τ x))
        ((1 / 2 : ℝ) * (Real.log (heatSolution g s x) + 1) *
          iteratedDeriv 2 (heatSolution g s) x) s := by
    filter_upwards with x s hs
    have hs_pos := lt_of_lt_of_le (half_pos ht) hs.1
    have hu_pos := pos_heatSolution hgc hg hs_pos x
    have hud := hasDerivAt_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) hs_pos x
    refine (hud.mul (hud.log hu_pos.ne')).congr_deriv ?_
    field_simp [hu_pos.ne']
  obtain ⟨hF'_int, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hsSet hF_meas
    hF_int hF'_meas hbound_ae (hw4_int.const_mul Kbd) hdiff_ae
  have hprod_int : Integrable (fun x : ℝ ↦
      heatSolution g t x * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2) volume := by
    have hc0 : Continuous (heatSolution g t) :=
      (continuous_heatSolution hgc hM).comp (continuous_const.prodMk continuous_id)
    have hc1 : Continuous (deriv (heatSolution g t)) :=
      (contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht).continuous_deriv
        (by simp)
    have hc_div : Continuous (fun x : ℝ ↦ deriv (heatSolution g t) x / heatSolution g t x) :=
      hc1.div hc0 fun x ↦ (pos_heatSolution hgc hg ht x).ne'
    refine hw11_int.mono' (hc0.mul (hc_div.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have h11 := hw11 t ⟨by linarith, by linarith⟩ x
    have hnn := mul_nonneg (nonneg_heatSolution hg.nonneg t x)
      (sq_nonneg (deriv (heatSolution g t) x / heatSolution g t x))
    simp only [Finset.prod_singleton, Real.rpow_one, iteratedDeriv_one] at h11
    rw [abs_of_nonneg hnn] at h11
    rwa [Real.norm_of_nonneg hnn]
  have hibp :
      ∫ x : ℝ, (Real.log (heatSolution g t x) + 1) * iteratedDeriv 2 (heatSolution g t) x =
        -∫ x : ℝ,
          heatSolution g t x * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2 := by
    let G : ℝ → ℝ := fun x ↦
      (Real.log (heatSolution g t x) + 1) * deriv (heatSolution g t) x
    let G' : ℝ → ℝ := fun x ↦
      heatSolution g t x * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2 +
        (Real.log (heatSolution g t x) + 1) * iteratedDeriv 2 (heatSolution g t) x
    have huc : ContDiff ℝ (⊤ : ℕ∞) (heatSolution g t) :=
      contDiff_heatSolution hgc.aestronglyMeasurable (ae_of_all _ hM) ht
    have hG_deriv : ∀ x : ℝ, HasDerivAt G (G' x) x := fun x ↦ by
      have hu_pos := pos_heatSolution hgc hg ht x
      have hd1 : HasDerivAt (heatSolution g t) (deriv (heatSolution g t) x) x :=
        (huc.differentiable (by simp) x).hasDerivAt
      have hd2 :
          HasDerivAt (deriv (heatSolution g t)) (iteratedDeriv 2 (heatSolution g t) x) x := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact ((huc.of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv'.differentiable
          one_ne_zero x).hasDerivAt
      refine ((hd1.log hu_pos.ne' |>.add_const 1).mul hd2).congr_deriv ?_
      dsimp only [G']
      field_simp [hu_pos.ne']
    have h2_int : Integrable (fun x : ℝ ↦
        (Real.log (heatSolution g t x) + 1) * iteratedDeriv 2 (heatSolution g t) x) volume :=
      (hF'_int.const_mul 2).congr (ae_of_all _ fun x ↦ by ring)
    have hG'_int : Integrable G' volume := hprod_int.add h2_int
    have hG_coc : Tendsto G (cocompact ℝ) (𝓝 0) := by
      have hu_tend : Tendsto (heatSolution g t) (cocompact ℝ) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_heatSolution_cocompact hg.integrable ht)
          (Eventually.of_forall fun x ↦ pos_heatSolution hgc hg ht x)
      have hcomp := (tendsto_rpow_mul_sqrt_log_zero one_pos 3).comp hu_tend
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun x ↦ norm_nonneg _) (fun x ↦ ?_)
        (by simpa [Real.rpow_one] using hcomp.const_mul ((C_log + 1) * C₁))
      have h1 := hlog_add_abs t ⟨by linarith, by linarith⟩ x
      have h2 := hb1 t ⟨by linarith, by linarith⟩ x
      rw [iteratedDeriv_one, pow_one] at h2
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.log (heatSolution g t x) + 1| * |deriv (heatSolution g t) x|
          ≤ ((C_log + 1) * (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ 2) *
              (C₁ * heatSolution g t x * √(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) := by
            gcongr
        _ = (C_log + 1) * C₁ * (heatSolution g t x *
              (√(Real.log (Real.exp 1 + (heatSolution g t x)⁻¹))) ^ 3) := by
            rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one]; ring
    have hbot : Tendsto G atBot (𝓝 0) :=
      hG_coc.mono_left ((cocompact_eq_atBot_atTop (α := ℝ)).symm ▸ le_sup_left)
    have htop : Tendsto G atTop (𝓝 0) :=
      hG_coc.mono_left ((cocompact_eq_atBot_atTop (α := ℝ)).symm ▸ le_sup_right)
    have hzero : ∫ x : ℝ, G' x = 0 := by
      simpa using integral_of_hasDerivAt_of_tendsto hG_deriv hG'_int hbot htop
    dsimp only [G'] at hzero
    rw [integral_add hprod_int h2_int] at hzero
    linarith
  have hsh : (fun s : ℝ ↦ InformationTheory.shannonDiffEntropy (heatSolution g s)) =
      fun s : ℝ ↦ -∫ x : ℝ, heatSolution g s x * Real.log (heatSolution g s x) :=
    funext fun s ↦ InformationTheory.shannonDiffEntropy_apply _
  rw [hsh]
  refine hderiv_int.neg.congr_deriv ?_
  have hrw :
      ∫ x : ℝ, (1 / 2 : ℝ) * (Real.log (heatSolution g t x) + 1) *
          iteratedDeriv 2 (heatSolution g t) x =
        (1 / 2 : ℝ) * ∫ x : ℝ,
          (Real.log (heatSolution g t x) + 1) * iteratedDeriv 2 (heatSolution g t) x := by
    simp_rw [mul_assoc (1 / 2 : ℝ)]
    exact integral_const_mul _ _
  rw [hrw, hibp]
  ring

/-- Unified first-order derivative formula valid for **every** `α > 0` (`α ≠ 1` and `α = 1`)
under `HasAlphaHeatDecay α g`:
`d/dt (tsallisDiffEntropy α (heatSolution g t)) = (α / 2) ∫ u^α (u_x / u)^2 dx`. -/
theorem hasDerivAt_tsallisDiffEntropy_heatSolution_all {g : ℝ → ℝ} {M α : ℝ}
    (hgc : Continuous g) (hM : ∀ y, |g y| ≤ M)
    (hg : InformationTheory.IsProbabilityDensity g)
    (hα : 0 < α) (hdec : HasAlphaHeatDecay α g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ tsallisDiffEntropy α (heatSolution g s))
      ((α / 2) * ∫ x : ℝ,
        (heatSolution g t x) ^ α * (deriv (heatSolution g t) x / heatSolution g t x) ^ 2) t := by
  by_cases hα1 : α = 1
  · subst hα1
    simp only [tsallisDiffEntropy_one, Real.rpow_one]
    exact hasDerivAt_shannonDiffEntropy_heatSolution hgc hM hg hdec ht
  · obtain ⟨hd, -⟩ := hasDerivAt_tsallisDiffEntropy_heatSolution hgc hM hg hα hα1 hdec ht
    refine hd.congr_deriv ?_
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hu_pos := pos_heatSolution hgc hg ht x
    have hpow : (heatSolution g t x) ^ (α - 2) =
        (heatSolution g t x) ^ α / (heatSolution g t x) ^ 2 := by
      rw [eq_div_iff (pow_pos hu_pos 2).ne', ← Real.rpow_natCast _ 2, ← Real.rpow_add hu_pos]
      congr 1; ring
    dsimp only; rw [hpow, div_pow]; ring

end FirstOrderDerivative

end
end Papers.arxiv_2212_09269
