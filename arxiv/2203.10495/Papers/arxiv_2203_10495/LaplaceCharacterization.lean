module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Rastegar, Alex Roitershtein, "On a
   characterization of exponential and double exponential distributions", arXiv:2203.10495,
   https://arxiv.org/abs/2203.10495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2203_10495.Defs

import PaperLib.Probability.CharacteristicFunction.CharacteristicMoments.Basic
import Papers.arxiv_2203_10495.DerivativeRecurrence
import Papers.arxiv_2203_10495.WeightMoments
import TauCeti.Probability.Distributions.Laplace.Basic

/-!
# Characterization of Laplace (Double Exponential) Distributions (Theorem 1.2)

This module formalizes **Theorem 1.2** (, lines 283–298) of `arXiv:2203.10495`:

* **Theorem 1.2 (`laplace_characterization` and `laplace_characterization_of_iid`)**:
  Let `n ≥ 2` and `μ_0, …, μ_{n-1}` be distinct positive real numbers (`0 < μ_k`). If `X` is a
  measurable real random variable whose characteristic function `φ(t) = E(e^{itX})` is `C^∞` at
  `0` and satisfies
  `∏_{k=0}^{n-1} φ(μ_k t) = ∑_{k=0}^{n-1} laplaceWeight μ k * φ(μ_k t)`
  for all `t ∈ ℝ`, where `laplaceWeight μ k = ∏_{j ≠ k} μ_k^2 / (μ_k^2 - μ_j^2)`, then either
  `X =ᵐ[P] 0` or `X` has a centered Laplace (double exponential) distribution
  `TauCeti.Probability.laplaceMeasure 0 lam⁻¹` (`lam > 0`).

  Unlike Theorem 1.1, no separate weight non-degeneracy assumption is needed because positivity of
  `μ_0, …, μ_{n-1}` automatically implies both the odd-order non-degeneracy
  `∑_k laplaceWeight μ k * μ_k^{2r+1} ≠ ∑_k μ_k^{2r+1}` (`r ≥ 0`) and the even-order
  non-degeneracy `∑_k laplaceWeight μ k * μ_k^{2r} ≠ ∑_k μ_k^{2r}` (`r ≥ 2`).

## Main declarations

* `Papers.arxiv_2203_10495.laplace_characterization`.
* `Papers.arxiv_2203_10495.laplace_characterization_of_iid`.

## Source correspondence

* `main.tex`:
  * Section 1 (`Theorem \ref{yan}`, lines 283–298): `laplace_characterization`,
    `laplace_characterization_of_iid`.

## Formalization Notes

None in this module.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open PaperLib.MeasureTheory PaperLib.ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2203_10495

/-- **Theorem 1.2** of `arXiv:2203.10495`: let `n ≥ 2` and `μ_0, …, μ_{n-1}` be
distinct positive real numbers. If `X` is a measurable real random variable whose characteristic
function `φ(t) = E(e^{itX})` is `C^∞` at `0` and solves
`∏_{k=0}^{n-1} φ(μ_k t) = ∑_{k=0}^{n-1} laplaceWeight μ k * φ(μ_k t)` for all `t ∈ ℝ`, then
either `X =ᵐ[P] 0` or `X` has a centered Laplace (double exponential) distribution. -/
theorem laplace_characterization {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hpos : ∀ k : Fin n, 0 < μ k)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X)
    (hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (charFun (P.map X)) 0)
    (heq : ∀ t : ℝ, ∏ k : Fin n, charFun (P.map X) (μ k * t) =
      ∑ k : Fin n, (laplaceWeight μ k : ℂ) * charFun (P.map X) (μ k * t)) :
    X =ᵐ[P] 0 ∨ isLaplaceLaw P X := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let φ : ℝ → ℂ := charFun (P.map X)
  have hφ0 : φ 0 = 1 := by simp [φ, charFun_zero]
  set v : ℝ := ∫ x : ℝ, x ^ 2 ∂(P.map X)
  have hv_nonneg : 0 ≤ v := integral_nonneg fun _ ↦ sq_nonneg _
  have h2_formula : iteratedDeriv 2 φ 0 = -(v : ℂ) := by
    have h := iteratedDeriv_charFun_zero_of_contDiffAt_top hsmooth 2
    rw [Complex.I_sq] at h
    simpa [φ, v] using h
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
  · left
    have h2 : iteratedDeriv 2 φ 0 = 0 := by
      rw [h2_formula, ← hv0]
      simp
    exact ae_eq_zero_of_iteratedDeriv_two_charFun_zero hX
      (hsmooth.of_le (WithTop.coe_le_coe.mpr le_top)) h2
  · right
    let b : ℝ := Real.sqrt (v / 2)
    have hb : 0 < b := Real.sqrt_pos.mpr (half_pos hv_pos)
    have hb_sq : 2 * b ^ 2 = v := by
      dsimp [b]
      rw [Real.sq_sqrt (half_pos hv_pos).le]
      ring
    let lam : ℝ := b⁻¹
    have hlam : 0 < lam := inv_pos.mpr hb
    have hlam_inv : lam⁻¹ = b := inv_inv b
    let ν : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 b
    have : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb 0
    let ψ : ℝ → ℂ := charFun ν
    have hν_exp : (0 : ℝ) ∈ interior (integrableExpSet id ν) := by
      rw [TauCeti.Probability.integrableExpSet_id_laplaceMeasure hb 0]
      rw [isOpen_Ioo.interior_eq]
      exact ⟨neg_lt_zero.mpr (inv_pos.mpr hb), inv_pos.mpr hb⟩
    have hψ_memLp : ∀ k : ℕ, MemLp id k ν := fun k ↦ by
      rcases k with _ | k
      · simp only [Nat.cast_zero]
        exact memLp_zero_iff_aestronglyMeasurable.mpr (measurable_id (α := ℝ)).aestronglyMeasurable
      · have habs : Integrable (fun y : ℝ ↦ |y - 0| ^ (2 * (k + 1))) ν :=
          TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure 0 (2 * (k + 1))
        have hpow : Integrable (fun y : ℝ ↦ y ^ (2 * (k + 1))) ν := by
          refine habs.congr (ae_of_all _ fun y ↦ ?_)
          simp only [sub_zero, even_two, Even.mul_right, Even.pow_abs]
        have hne0 : (((2 * (k + 1) : ℕ) : ℝ≥0∞)) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero two_ne_zero (Nat.succ_ne_zero k))
        have h2k : MemLp id ((2 * (k + 1) : ℕ) : ℝ≥0∞) ν := by
          refine (integrable_norm_rpow_iff (measurable_id (α := ℝ)).aestronglyMeasurable
            hne0 ENNReal.coe_ne_top).1 ?_
          refine hpow.congr (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [ENNReal.toReal_natCast, Real.rpow_natCast, id_eq, Real.norm_eq_abs,
            even_two.mul_right (k + 1) |>.pow_abs]
        exact h2k.mono_exponent (by exact_mod_cast Nat.le_mul_of_pos_left (k + 1) two_pos)
    have hψ_smooth : ContDiffAt ℝ (⊤ : ℕ∞) ψ 0 :=
      (contDiff_charFun' (n := (⊤ : ℕ∞)) hψ_memLp).contDiffAt
    have h2_eq : iteratedDeriv 2 φ 0 = iteratedDeriv 2 ψ 0 := by
      have hψ2 := iteratedDeriv_charFun_zero (hψ_memLp 2)
      rw [Complex.I_sq] at hψ2
      have hmom2 : ∫ y : ℝ, y ^ 2 ∂ν = v := by
        have habs2 := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 2
        have hcongr : ∫ y : ℝ, |y - 0| ^ 2 ∂ν = ∫ y : ℝ, y ^ 2 ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          simp
        rw [hcongr] at habs2
        rw [habs2, ← hb_sq]
        norm_num
      have hψ2' : iteratedDeriv 2 ψ 0 = -(v : ℂ) := by
        rw [hψ2, hmom2]
        ring
      rw [h2_formula, hψ2']
    have hψ_prod : ∀ t : ℝ, ∏ k : Fin n, ψ (μ k * t) =
        ∑ k : Fin n, (laplaceWeight μ k : ℂ) * ψ (μ k * t) := by
      have h := charFun_laplaceMeasure_prod_eq_sum hlam hinj hpos
      simpa only [ψ, ν, hlam_inv] using h
    have hψ0 : ψ 0 = 1 := by simp [ψ, charFun_zero]
    have hall := forall_iteratedDeriv_eq_of_second_deriv_eq μ (laplaceWeight μ) hsmooth hψ_smooth
      hφ0 hψ0 h2_eq heq hψ_prod
      (fun r ↦ sum_laplaceWeight_mul_odd_pow_ne_sum_odd_pow hn hinj hpos r)
      (fun r hr ↦ sum_laplaceWeight_mul_even_pow_ne_sum_even_pow hn hinj hpos hr)
    have hmap_eq : P.map X = TauCeti.Probability.laplaceMeasure 0 lam⁻¹ := by
      rw [hlam_inv]
      exact measure_eq_of_forall_iteratedDeriv_charFun_zero_eq hsmooth hν_exp hall
    rw [isLaplaceLaw_iff]
    exact ⟨lam, hlam, ⟨hX.aemeasurable, hmap_eq⟩⟩

/-- **Theorem 1.2** stated directly for `n` independent copies `X_0, …, X_{n-1}`
of `X₀` whose weighted sum `S = ∑_{k=0}^{n-1} μ_k X_k` has characteristic function
`E(e^{itS}) = ∑_{k=0}^{n-1} laplaceWeight μ k * E(e^{it μ_k X₀})`. -/
theorem laplace_characterization_of_iid {n : ℕ} (hn : 2 ≤ n) {μ : Fin n → ℝ}
    (hinj : Function.Injective μ) (hpos : ∀ k : Fin n, 0 < μ k)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Fin n → Ω → ℝ} {X₀ : Ω → ℝ} (hX₀ : Measurable X₀)
    (hindep : iIndepFun X P) (hident : ∀ k : Fin n, IdentDistrib (X k) X₀ P P)
    (hsmooth : ContDiffAt ℝ (⊤ : ℕ∞) (charFun (P.map X₀)) 0)
    (heq_sum : ∀ t : ℝ, charFun (P.map (fun ω ↦ ∑ k : Fin n, μ k * X k ω)) t =
      ∑ k : Fin n, (laplaceWeight μ k : ℂ) * charFun (P.map X₀) (μ k * t)) :
    X₀ =ᵐ[P] 0 ∨ isLaplaceLaw P X₀ := by
  refine laplace_characterization hn hinj hpos hX₀ hsmooth fun t ↦ ?_
  rw [← charFun_weightedSum_eq_prod hindep hident μ t]
  exact heq_sum t

end Papers.arxiv_2203_10495
