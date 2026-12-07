module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04336.MoebiusAtomicCore

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Finite Atomic Approximation Engine for $B_1$ (`main.tex:109-117`)

Discretizes the circle integral representation of `bergmanKernelB1`
(`exists_approx_bergmanKernelB1`) and proves the Bochner reproducing integral representation
(`sub_taylor_one_eq_bochner_integral`) in `MinimalMoebiusSpace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_04336

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace MinimalMoebiusSpace

/-! ### Step 3c (continued): Circle Integral Discretization and $K_z$ Approximation -/

private def circleWeight (z : ℂ) (θ : ℝ) : ℂ :=
  -((((1 - (3 / 4 : ℝ) ^ 2) * (3 / 4 : ℝ) : ℝ) : ℂ))⁻¹ *
    (Complex.exp (I * (θ : ℂ)) / (1 - (star z / (3 / 4 : ℂ)) * Complex.exp (I * (θ : ℂ))))

private lemma norm_circleWeight_le {z : ℂ} (hz : ‖z‖ < 1 / 2) (θ : ℝ) :
    ‖circleWeight z θ‖ ≤ 10 := by
  dsimp only [circleWeight]
  have h1 : ‖-((((1 - (3 / 4 : ℝ) ^ 2) * (3 / 4 : ℝ) : ℝ) : ℂ))⁻¹‖ = 64 / 21 := by
    rw [norm_neg, norm_inv, Complex.norm_of_nonneg (by norm_num)]
    norm_num
  have hden : 1 / 3 ≤ ‖1 - (star z / (3 / 4 : ℂ)) * Complex.exp (I * (θ : ℂ))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((star z / (3 / 4 : ℂ)) * Complex.exp (I * (θ : ℂ)))
    have hexp : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
      rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]
    have hmul : ‖(star z / (3 / 4 : ℂ)) * Complex.exp (I * (θ : ℂ))‖ < 2 / 3 := by
      rw [norm_mul, hexp, mul_one, norm_div, norm_star,
        show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]
      linarith
    rw [norm_one] at htri
    linarith
  have hnum : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
    rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, h1, norm_div, hnum]
  calc
    (64 / 21 : ℝ) * (1 / ‖1 - (star z / (3 / 4 : ℂ)) * Complex.exp (I * (θ : ℂ))‖)
        ≤ (64 / 21 : ℝ) * (1 / (1 / 3)) := by gcongr
    _ = 64 / 7 := by norm_num
    _ ≤ 10 := by norm_num

private lemma continuous_circleWeight {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    Continuous (circleWeight z) := by
  refine continuous_const.mul (Continuous.div
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))))
    fun θ ↦ ?_)
  intro h0
  have hden : 1 / 3 ≤ ‖1 - (star z / (3 / 4 : ℂ)) * Complex.exp (I * (θ : ℂ))‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((star z / (3 / 4 : ℂ)) * Complex.exp (I * (θ : ℂ)))
    have hexp : ‖Complex.exp (I * (θ : ℂ))‖ = 1 := by
      rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]
    have hmul : ‖(star z / (3 / 4 : ℂ)) * Complex.exp (I * (θ : ℂ))‖ < 2 / 3 := by
      rw [norm_mul, hexp, mul_one, norm_div, norm_star,
        show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num)]
      linarith
    rw [norm_one] at htri
    linarith
  rw [h0, norm_zero] at hden
  norm_num at hden

private lemma circle_integral_weight_mul_diskMoebius {z w : ℂ} (hz : ‖z‖ < 1 / 2)
    (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        circleWeight z θ * diskMoebius ((3 / 4 : ℂ) * Complex.exp (I * (θ : ℂ))) w =
      (2 * Real.pi : ℂ) * (w ^ 2 / (1 - star z * w)) := by
  let r : ℝ := 3 / 4
  let q : ℂ := star z / (r : ℂ)
  have hq_lt : ‖q‖ < 2 / 3 := by
    dsimp only [q, r]
    rw [norm_div, norm_star, Complex.norm_of_nonneg (by norm_num)]
    linarith
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hzw_lt : ‖star z * w‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg z, norm_nonneg w]
  have hzw_ne : 1 - star z * w ≠ 0 := by
    intro h0
    have h1 : ‖(1 : ℂ)‖ = ‖star z * w‖ := congrArg norm (sub_eq_zero.mp h0)
    rw [norm_one] at h1
    linarith
  let term : ℕ × ℕ → ℝ → ℂ := fun p θ ↦
    q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
      ((r : ℂ) * Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) + 1 - (p.2 : ℤ) : ℤ) * (θ : ℂ)) -
        w * Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) - (p.2 : ℤ) : ℤ) * (θ : ℂ)))
  have hexp_norm : ∀ (k : ℤ) (θ : ℝ), ‖Complex.exp (I * (k : ℂ) * (θ : ℂ))‖ = 1 := fun k θ ↦ by
    rw [show I * (k : ℂ) * (θ : ℂ) = (((k : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hterm_le : ∀ p : ℕ × ℕ, ∀ θ : ℝ,
      ‖term p θ‖ ≤ 2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2 := fun p θ ↦ by
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_of_nonneg (by norm_num)]
    have hq_p : ‖q‖ ^ p.1 ≤ (2 / 3 : ℝ) ^ p.1 := pow_le_pow_left₀ (norm_nonneg _) hq_lt.le _
    have hrw_p : ((3 / 4 : ℝ) * ‖w‖) ^ p.2 ≤ (3 / 4 : ℝ) ^ p.2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      nlinarith [norm_nonneg w]
    have hdiff_le :
        ‖(r : ℂ) * Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) + 1 - (p.2 : ℤ) : ℤ) * (θ : ℂ)) -
          w * Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) - (p.2 : ℤ) : ℤ) * (θ : ℂ))‖ ≤ 2 := by
      have h1 :
          ‖(r : ℂ) * Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) + 1 - (p.2 : ℤ) : ℤ) * (θ : ℂ))‖ ≤
            1 := by
        rw [norm_mul, Complex.norm_of_nonneg (by norm_num), hexp_norm, mul_one]
        norm_num [r]
      have h2 :
          ‖w * Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) - (p.2 : ℤ) : ℤ) * (θ : ℂ))‖ ≤ 1 := by
        rw [norm_mul, hexp_norm, mul_one]
        exact hw_lt.le
      exact (norm_sub_le _ _).trans (by linarith)
    calc
      ‖q‖ ^ p.1 * ((3 / 4 : ℝ) * ‖w‖) ^ p.2 * ‖_‖
          ≤ (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2 * 2 := by gcongr
      _ = 2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2 := by ring
  have hsum_real : Summable (fun p : ℕ × ℕ ↦ 2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2) := by
    have h1 : Summable (fun n : ℕ ↦ (2 / 3 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have h2 : Summable (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [mul_assoc] using
      (h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).mul_left 2
  have hterm_eq : ∀ θ : ℝ,
      circleWeight z θ * diskMoebius ((3 / 4 : ℂ) * Complex.exp (I * (θ : ℂ))) w =
        -((((1 - r ^ 2) * r : ℝ) : ℂ))⁻¹ * ∑' p : ℕ × ℕ, term p θ := fun θ ↦ by
    let eθ : ℂ := Complex.exp (I * (θ : ℂ))
    have heθ_norm : ‖eθ‖ = 1 := by
      dsimp only [eθ]
      rw [show I * (θ : ℂ) = (θ : ℂ) * I by ring, Complex.norm_exp_ofReal_mul_I]
    have hstar_eθ : star eθ = Complex.exp (-I * (θ : ℂ)) := by
      dsimp only [eθ]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hA : HasSum (fun n : ℕ ↦ q ^ n * Complex.exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ)))
        (eθ / (1 - q * eθ)) := by
      have hg : HasSum (fun n : ℕ ↦ (q * eθ) ^ n) ((1 - q * eθ)⁻¹) := by
        refine hasSum_geometric_of_norm_lt_one ?_
        rw [norm_mul, heθ_norm, mul_one]
        linarith
      refine (hg.mul_left eθ).congr_fun fun n ↦ ?_
      rw [mul_pow, show eθ * (q ^ n * eθ ^ n) = q ^ n * (eθ * eθ ^ n) by ring]
      congr 1
      dsimp only [eθ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hB : HasSum (fun m : ℕ ↦ ((r : ℂ) * w) ^ m * Complex.exp (I * (-(m : ℤ) : ℂ) * (θ : ℂ)))
        ((1 - star ((r : ℂ) * eθ) * w)⁻¹) := by
      have hrw_lt : ‖star ((r : ℂ) * eθ) * w‖ < 1 := by
        rw [norm_mul, norm_star, norm_mul, Complex.norm_of_nonneg (by norm_num [r]), heθ_norm,
          mul_one]
        dsimp only [r]
        nlinarith [norm_nonneg w]
      have hg : HasSum (fun m : ℕ ↦ (star ((r : ℂ) * eθ) * w) ^ m)
          ((1 - star ((r : ℂ) * eθ) * w)⁻¹) := hasSum_geometric_of_norm_lt_one hrw_lt
      refine hg.congr_fun fun m ↦ ?_
      have hm1 : Complex.exp (-I * (θ : ℂ)) ^ m =
          Complex.exp (I * (-(m : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      calc
        ((r : ℂ) * w) ^ m * Complex.exp (I * (-(m : ℤ) : ℂ) * (θ : ℂ))
            = ((r : ℂ) * w) ^ m * Complex.exp (-I * (θ : ℂ)) ^ m := by rw [hm1]
        _ = (((r : ℂ) * w) * Complex.exp (-I * (θ : ℂ))) ^ m := (mul_pow _ _ m).symm
        _ = (star ((r : ℂ) * eθ) * w) ^ m := by
              rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hstar_eθ]
              ring_nf
    have hAB : HasSum
        (fun p : ℕ × ℕ ↦
          (q ^ p.1 * Complex.exp (I * ((p.1 + 1 : ℕ) : ℂ) * (θ : ℂ))) *
            (((r : ℂ) * w) ^ p.2 * Complex.exp (I * (-(p.2 : ℤ) : ℂ) * (θ : ℂ))))
        ((eθ / (1 - q * eθ)) * (1 - star ((r : ℂ) * eθ) * w)⁻¹) := by
      refine hA.mul hB ?_
      have hsA : Summable (fun n : ℕ ↦
          ‖q ^ n * Complex.exp (I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ))‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)))
        rw [norm_mul, norm_pow,
          show I * ((n + 1 : ℕ) : ℂ) * (θ : ℂ) = (((n + 1 : ℕ) * θ : ℝ) : ℂ) * I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact pow_le_pow_left₀ (norm_nonneg _) hq_lt.le n
      have hsB : Summable (fun m : ℕ ↦
          ‖((r : ℂ) * w) ^ m * Complex.exp (I * (-(m : ℤ) : ℂ) * (θ : ℂ))‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)))
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_of_nonneg (by norm_num),
          show I * (-(m : ℤ) : ℂ) * (θ : ℂ) = ((-(m : ℝ) * θ : ℝ) : ℂ) * I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg w]) m
      exact summable_mul_of_summable_norm hsA hsB
    have hAB_mul := hAB.mul_right ((r : ℂ) * eθ - w)
    have heq :
        circleWeight z θ * diskMoebius ((3 / 4 : ℂ) * eθ) w =
          -((((1 - r ^ 2) * r : ℝ) : ℂ))⁻¹ *
            (((eθ / (1 - q * eθ)) * (1 - star ((r : ℂ) * eθ) * w)⁻¹) * ((r : ℂ) * eθ - w)) := by
      dsimp only [circleWeight, diskMoebius, q, r]
      norm_num
      ring
    rw [heq, ← hAB_mul.tsum_eq]
    congr 1
    refine tsum_congr fun p ↦ ?_
    dsimp only [term, eθ]
    rw [show ((r : ℂ) * Complex.exp (I * (θ : ℂ)) - w) =
        (r : ℂ) * Complex.exp (I * (θ : ℂ)) - w by rfl]
    have he1 : Complex.exp (I * ((p.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) *
        Complex.exp (I * (-(p.2 : ℤ) : ℂ) * (θ : ℂ)) * Complex.exp (I * (θ : ℂ)) =
        Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) + 1 - (p.2 : ℤ) : ℤ) * (θ : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have he2 : Complex.exp (I * ((p.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) *
        Complex.exp (I * (-(p.2 : ℤ) : ℂ) * (θ : ℂ)) =
        Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) - (p.2 : ℤ) : ℤ) * (θ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      q ^ p.1 * Complex.exp (I * ((p.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) *
          (((r : ℂ) * w) ^ p.2 * Complex.exp (I * (-(p.2 : ℤ) : ℂ) * (θ : ℂ))) *
          ((r : ℂ) * Complex.exp (I * (θ : ℂ)) - w)
          = q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
              ((r : ℂ) * (Complex.exp (I * ((p.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) *
                  Complex.exp (I * (-(p.2 : ℤ) : ℂ) * (θ : ℂ)) * Complex.exp (I * (θ : ℂ))) -
                w * (Complex.exp (I * ((p.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) *
                  Complex.exp (I * (-(p.2 : ℤ) : ℂ) * (θ : ℂ)))) := by ring
      _ = term p θ := by rw [he1, he2]
  simp_rw [hterm_eq, intervalIntegral.integral_const_mul]
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hswap :
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' p : ℕ × ℕ, term p θ =
        ∑' p : ℕ × ℕ, ∫ θ in (0 : ℝ)..(2 * Real.pi), term p θ := by
    rw [intervalIntegral.integral_of_le hpi]
    have hmeas : ∀ p : ℕ × ℕ,
        AEStronglyMeasurable (term p) (volume.restrict (Ioc 0 (2 * Real.pi))) := fun p ↦
      (Continuous.aestronglyMeasurable <| by
        refine continuous_const.mul (Continuous.sub ?_ ?_)
        · exact continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))
        · exact continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)))
    have hbound :
        (∑' p : ℕ × ℕ, ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖term p θ‖ₑ) ≠ ⊤ := by
      have hterm_ebound : ∀ p : ℕ × ℕ,
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖term p θ‖ₑ ≤
            ENNReal.ofReal ((2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2) * (2 * Real.pi)) := by
        intro p
        calc
          ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖term p θ‖ₑ
              ≤ ∫⁻ _ in Ioc 0 (2 * Real.pi),
                  ENNReal.ofReal (2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2) := by
                refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
                filter_upwards with θ _
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hterm_le p θ)
          _ = ENNReal.ofReal (2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2) *
                volume (Ioc 0 (2 * Real.pi)) := setLIntegral_const _ _
          _ = ENNReal.ofReal ((2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2) * (2 * Real.pi)) := by
                rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      have hsum_top :
          (∑' p : ℕ × ℕ,
            ENNReal.ofReal ((2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2) * (2 * Real.pi))) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (hsum_real.mul_right (2 * Real.pi))]
        exact ENNReal.ofReal_lt_top
      exact (tsum_le_tsum hterm_ebound).trans_lt hsum_top |>.ne
    rw [MeasureTheory.integral_tsum hmeas hbound]
    refine tsum_congr fun p ↦ ?_
    rw [intervalIntegral.integral_of_le hpi]
  rw [hswap]
  have hint_term : ∀ p : ℕ × ℕ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), term p θ =
        q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
          ((r : ℂ) * (if p.1 + 2 = p.2 then (2 * Real.pi : ℂ) else 0) -
            w * (if p.1 + 1 = p.2 then (2 * Real.pi : ℂ) else 0)) := fun p ↦ by
    dsimp only [term]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have h1 : IntervalIntegrable (fun θ : ℝ ↦
        (r : ℂ) * Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) + 1 - (p.2 : ℤ) : ℤ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun θ : ℝ ↦
        w * Complex.exp (I * (((p.1 + 1 : ℕ) : ℤ) - (p.2 : ℤ) : ℤ) * (θ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_exp_I_mul_int, integral_exp_I_mul_int]
    have hc1 : ((((p.1 + 1 : ℕ) : ℤ) + 1 - (p.2 : ℤ) : ℤ) = 0) ↔ p.1 + 2 = p.2 := by omega
    have hc2 : ((((p.1 + 1 : ℕ) : ℤ) - (p.2 : ℤ) : ℤ) = 0) ↔ p.1 + 1 = p.2 := by omega
    simp only [hc1, hc2]
  simp_rw [hint_term]
  let diag : ℕ → ℂ := fun n ↦ -((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * star z ^ n * w ^ (n + 2)
  have hdiag_has : HasSum diag
      (-((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * (w ^ 2 / (1 - star z * w))) := by
    have hg := hasSum_geometric_of_norm_lt_one hzw_lt
    rw [div_eq_mul_inv, ← mul_assoc]
    refine (hg.mul_left (-((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * w ^ 2)).congr_fun fun n ↦ ?_
    dsimp only [diag]
    rw [mul_pow, pow_add]
    ring
  have htsum_eq :
      (∑' p : ℕ × ℕ,
        q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
          ((r : ℂ) * (if p.1 + 2 = p.2 then (2 * Real.pi : ℂ) else 0) -
            w * (if p.1 + 1 = p.2 then (2 * Real.pi : ℂ) else 0))) =
        (2 * Real.pi : ℂ) * (-((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) * (w ^ 2 / (1 - star z * w))) := by
    have hsplit1 : Summable (fun p : ℕ × ℕ ↦
        q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
          ((r : ℂ) * (if p.1 + 2 = p.2 then (2 * Real.pi : ℂ) else 0))) := by
      refine Summable.of_norm_bounded
        (hsum_real.mul_right (2 * Real.pi)) fun p ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul,
        Complex.norm_of_nonneg (by norm_num [r])]
      split_ifs
      · rw [norm_mul, Complex.norm_of_nonneg (by norm_num [r]),
          show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg (by positivity)]
        have hq_p : ‖q‖ ^ p.1 ≤ (2 / 3 : ℝ) ^ p.1 := pow_le_pow_left₀ (norm_nonneg _) hq_lt.le _
        have hrw_p : ((3 / 4 : ℝ) * ‖w‖) ^ p.2 ≤ (3 / 4 : ℝ) ^ p.2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          nlinarith [norm_nonneg w]
        dsimp only [r]
        calc
          ‖q‖ ^ p.1 * ((3 / 4 : ℝ) * ‖w‖) ^ p.2 * ((3 / 4 : ℝ) * (2 * Real.pi))
              ≤ (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2 * (2 * (2 * Real.pi)) := by
                gcongr
                linarith [Real.pi_pos]
          _ = 2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2 * (2 * Real.pi) := by ring
      · simp only [norm_zero, mul_zero]; positivity
    have hsplit2 : Summable (fun p : ℕ × ℕ ↦
        q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
          (w * (if p.1 + 1 = p.2 then (2 * Real.pi : ℂ) else 0))) := by
      refine Summable.of_norm_bounded
        (hsum_real.mul_right (2 * Real.pi)) fun p ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_mul,
        Complex.norm_of_nonneg (by norm_num [r])]
      split_ifs
      · rw [norm_mul, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_of_nonneg (by positivity)]
        have hq_p : ‖q‖ ^ p.1 ≤ (2 / 3 : ℝ) ^ p.1 := pow_le_pow_left₀ (norm_nonneg _) hq_lt.le _
        have hrw_p : ((3 / 4 : ℝ) * ‖w‖) ^ p.2 ≤ (3 / 4 : ℝ) ^ p.2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          nlinarith [norm_nonneg w]
        calc
          ‖q‖ ^ p.1 * ((3 / 4 : ℝ) * ‖w‖) ^ p.2 * (‖w‖ * (2 * Real.pi))
              ≤ (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2 * (2 * (2 * Real.pi)) := by
                gcongr
                linarith [Real.pi_pos]
          _ = 2 * (2 / 3 : ℝ) ^ p.1 * (3 / 4 : ℝ) ^ p.2 * (2 * Real.pi) := by ring
      · simp only [norm_zero, mul_zero]; positivity
    have heq_sub :
        (fun p : ℕ × ℕ ↦
          q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
            ((r : ℂ) * (if p.1 + 2 = p.2 then (2 * Real.pi : ℂ) else 0) -
              w * (if p.1 + 1 = p.2 then (2 * Real.pi : ℂ) else 0))) =
          fun p ↦
            q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
              ((r : ℂ) * (if p.1 + 2 = p.2 then (2 * Real.pi : ℂ) else 0)) -
            q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
              (w * (if p.1 + 1 = p.2 then (2 * Real.pi : ℂ) else 0)) := by
      ext p; ring
    rw [heq_sub, hsplit1.tsum_sub hsplit2]
    have hs1 : HasSum (fun n : ℕ ↦ (2 * Real.pi : ℂ) * ((r : ℂ) ^ 3 * star z ^ n * w ^ (n + 2)))
        ((2 * Real.pi : ℂ) * ((r : ℂ) ^ 3 * (w ^ 2 / (1 - star z * w)))) := by
      have hg := hasSum_geometric_of_norm_lt_one hzw_lt
      rw [div_eq_mul_inv, ← mul_assoc ((r : ℂ) ^ 3)]
      refine ((hg.mul_left ((r : ℂ) ^ 3 * w ^ 2)).mul_left (2 * Real.pi : ℂ)).congr_fun fun n ↦ ?_
      rw [mul_pow, pow_add]; ring
    have hs2 : HasSum (fun n : ℕ ↦ (2 * Real.pi : ℂ) * ((r : ℂ) * star z ^ n * w ^ (n + 2)))
        ((2 * Real.pi : ℂ) * ((r : ℂ) * (w ^ 2 / (1 - star z * w)))) := by
      have hg := hasSum_geometric_of_norm_lt_one hzw_lt
      rw [div_eq_mul_inv, ← mul_assoc (r : ℂ)]
      refine ((hg.mul_left ((r : ℂ) * w ^ 2)).mul_left (2 * Real.pi : ℂ)).congr_fun fun n ↦ ?_
      rw [mul_pow, pow_add]; ring
    have h1_val :
        (∑' p : ℕ × ℕ,
          q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
            ((r : ℂ) * (if p.1 + 2 = p.2 then (2 * Real.pi : ℂ) else 0))) =
          (2 * Real.pi : ℂ) * ((r : ℂ) ^ 3 * (w ^ 2 / (1 - star z * w))) := by
      have hinj : Function.Injective (fun n : ℕ ↦ (n, n + 2)) := fun a b h ↦ (Prod.ext_iff.mp h).1
      refine ((hinj.hasSum_iff ?_).mp (hs1.congr_fun fun n ↦ ?_)).tsum_eq
      · rintro ⟨a, b⟩ hmem
        simp only [mem_range, not_exists] at hmem
        have hne : ¬ a + 2 = b := fun h ↦ hmem a (Prod.ext rfl h)
        simp [hne]
      · simp only [Function.comp_apply, ↓reduceIte, q, div_pow, mul_pow, pow_add]
        have hr_ne : (r : ℂ) ≠ 0 := by norm_num [r]
        field_simp [hr_ne]
    have h2_val :
        (∑' p : ℕ × ℕ,
          q ^ p.1 * ((r : ℂ) * w) ^ p.2 *
            (w * (if p.1 + 1 = p.2 then (2 * Real.pi : ℂ) else 0))) =
          (2 * Real.pi : ℂ) * ((r : ℂ) * (w ^ 2 / (1 - star z * w))) := by
      have hinj : Function.Injective (fun n : ℕ ↦ (n, n + 1)) := fun a b h ↦ (Prod.ext_iff.mp h).1
      refine ((hinj.hasSum_iff ?_).mp (hs2.congr_fun fun n ↦ ?_)).tsum_eq
      · rintro ⟨a, b⟩ hmem
        simp only [mem_range, not_exists] at hmem
        have hne : ¬ a + 1 = b := fun h ↦ hmem a (Prod.ext rfl h)
        simp [hne]
      · simp only [Function.comp_apply, ↓reduceIte, q, div_pow, mul_pow, pow_add]
        have hr_ne : (r : ℂ) ≠ 0 := by norm_num [r]
        field_simp [hr_ne]
    rw [h1_val, h2_val]
    push_cast
    ring
  rw [htsum_eq]
  have hzw_ne' : 1 - w * star z ≠ 0 := by simpa [mul_comm] using hzw_ne
  dsimp only [r]
  push_cast
  field_simp [hzw_ne, hzw_ne']

theorem exists_approx_bergmanKernelB1 {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ (k_approx : MinimalMoebiusSpace) (l : List (ℂ × ℂ)),
      FinAtomicList k_approx l ∧ finAtomicCost l ≤ 11 ∧
      ‖bergmanKernelB1 z hz - k_approx‖ ≤ 1 / 16 := by
  by_cases hz_half : 1 / 2 ≤ ‖z‖
  · obtain ⟨u₁, l₁, hl₁, hcost₁, hu₁_err⟩ := exists_approx_monomial_zero
    have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hz_ne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz_half; norm_num at hz_half
    have hstar_ne : star z ≠ 0 := star_ne_zero.mpr hz_ne
    let α : ℂ := -(star z)⁻¹
    let g_inner : MinimalMoebiusSpace :=
      diskMoebiusAtom z hz - z • u₁ - ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • diskMoebiusAtom 0 hz0
    let k_approx : MinimalMoebiusSpace := α • g_inner
    have hexact : bergmanKernelB1 z hz =
        α • (diskMoebiusAtom z hz - z • monomial 0 -
          ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • diskMoebiusAtom 0 hz0) := by
      ext w hw
      rw [bergmanKernelB1_apply_of_mem hz hw, smul_apply, sub_apply, sub_apply, smul_apply,
        smul_apply, diskMoebiusAtom_apply_of_mem hz hw, monomial_apply_of_mem 0 hw, pow_zero,
        diskMoebiusAtom_apply_of_mem hz0 hw, diskMoebius_zero, diskMoebius_def]
      have hden : 1 - star z * w ≠ 0 := one_sub_star_mul_ne_zero_of_mem_ball hz hw
      have hden' : 1 - w * star z ≠ 0 := by simpa [mul_comm] using hden
      have hzz : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      dsimp only [α]
      field_simp [hstar_ne, hden, hden']
      rw [Complex.ofReal_sub, Complex.ofReal_one, hzz]
      ring
    have herr_le : ‖bergmanKernelB1 z hz - k_approx‖ ≤ 1 / 16 := by
      have hdiff : bergmanKernelB1 z hz - k_approx = -(α * z) • (monomial 0 - u₁) := by
        rw [hexact]
        dsimp only [k_approx, g_inner]
        module
      rw [hdiff, norm_smul, norm_neg, norm_mul]
      have hαz : ‖α‖ * ‖z‖ = 1 := by
        dsimp only [α]
        rw [norm_neg, norm_inv, norm_star, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
      rw [hαz, one_mul]
      exact hu₁_err.trans (by norm_num)
    have h1 : FinAtomicList (diskMoebiusAtom z hz) [(1, z)] := by
      simpa using finAtomicList_singleton 1 z hz
    have h2 := finAtomicList_smul z hl₁
    have h12 := finAtomicList_sub h1 h2
    have h3 : FinAtomicList (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) • diskMoebiusAtom 0 hz0)
        [(((1 - ‖z‖ ^ 2 : ℝ) : ℂ), 0)] :=
      finAtomicList_singleton _ 0 hz0
    have h123 : FinAtomicList g_inner _ := finAtomicList_sub h12 h3
    have hfinal := finAtomicList_smul α h123
    refine ⟨k_approx, _, hfinal, ?_, herr_le⟩
    rw [finAtomicCost_smul, finAtomicCost_append, finAtomicCost_append, finAtomicCost_neg_map,
      finAtomicCost_neg_map, finAtomicCost_smul]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hcost_a : finAtomicCost ([(1, z)] : List (ℂ × ℂ)) = 1 := by
      rw [finAtomicCost_singleton, norm_one]
    have hcost_b : finAtomicCost ([(((1 - ‖z‖ ^ 2 : ℝ) : ℂ), 0)] : List (ℂ × ℂ)) =
        1 - ‖z‖ ^ 2 := by
      rw [finAtomicCost_singleton, Complex.norm_of_nonneg h1z2]
    rw [hcost_a, hcost_b]
    have hα_le : ‖α‖ ≤ 2 := by
      dsimp only [α]
      rw [norm_neg, norm_inv, norm_star]
      exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hinner_le : 1 + ‖z‖ * finAtomicCost l₁ + (1 - ‖z‖ ^ 2) ≤ 4 := by
      have hm : ‖z‖ * finAtomicCost l₁ ≤ 1 * 2 :=
        mul_le_mul hz_lt.le hcost₁ (finAtomicCost_nonneg _) zero_le_one
      nlinarith [sq_nonneg ‖z‖]
    have hinner_nn : 0 ≤ 1 + ‖z‖ * finAtomicCost l₁ + (1 - ‖z‖ ^ 2) := by
      have : 0 ≤ ‖z‖ * finAtomicCost l₁ := mul_nonneg (norm_nonneg _) (finAtomicCost_nonneg _)
      linarith
    calc
      ‖α‖ * (1 + ‖z‖ * finAtomicCost l₁ + (1 - ‖z‖ ^ 2)) ≤ 2 * 4 :=
        mul_le_mul hα_le hinner_le hinner_nn (by norm_num)
      _ ≤ 11 := by norm_num
  · have hz_lt : ‖z‖ < 1 / 2 := lt_of_not_ge hz_half
    have hz1 : ‖z‖ < 1 := hz_lt.trans (by norm_num)
    have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have ha_mem : ∀ θ : ℝ, (3 / 4 : ℂ) * Complex.exp (I * (θ : ℂ)) ∈ ball (0 : ℂ) 1 := fun θ ↦ by
      simpa using diskMoebiusAtom_circle_mem (r := 3 / 4) (by norm_num) (by norm_num) θ
    let Φ : ℝ → MinimalMoebiusSpace := fun θ ↦
      (((1 - ‖z‖ ^ 2) / (2 * Real.pi) : ℝ) : ℂ) •
        (circleWeight z θ • diskMoebiusAtom ((3 / 4 : ℂ) * Complex.exp (I * (θ : ℂ))) (ha_mem θ))
    have hΦ_cont : Continuous Φ := by
      dsimp only [Φ]
      have hc : Continuous (fun _ : ℝ ↦ (((1 - ‖z‖ ^ 2) / (2 * Real.pi) : ℝ) : ℂ)) :=
        continuous_const
      exact hc.smul ((continuous_circleWeight hz_lt).smul continuous_diskMoebiusAtom_circle)
    have hΦ_int : IntervalIntegrable Φ volume 0 (2 * Real.pi) :=
      hΦ_cont.intervalIntegrable 0 (2 * Real.pi)
    have hker_eq : bergmanKernelB1 z hz = ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ θ := by
      ext w hw
      rw [← evalCLM_apply w (bergmanKernelB1 z hz),
        ← evalCLM_apply w (∫ θ in (0 : ℝ)..(2 * Real.pi), Φ θ),
        ← (evalCLM w).intervalIntegral_comp_comm hΦ_int]
      have heval : (fun θ : ℝ ↦ evalCLM w (Φ θ)) = fun θ : ℝ ↦
          (((1 - ‖z‖ ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
            (circleWeight z θ * diskMoebius ((3 / 4 : ℂ) * Complex.exp (I * (θ : ℂ))) w) := by
        ext θ
        simp [Φ, evalCLM_apply, diskMoebiusAtom_apply_of_mem (ha_mem θ) hw]
      rw [heval, intervalIntegral.integral_const_mul,
        circle_integral_weight_mul_diskMoebius hz_lt hw, evalCLM_apply,
        bergmanKernelB1_apply_of_mem hz hw]
      have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      push_cast
      field_simp [hpi_ne]
    have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
      hΦ_cont.continuousOn
    have hε_pos : (0 : ℝ) < 1 / (16 * (2 * Real.pi)) := by positivity
    obtain ⟨δ, hδ_pos, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc _ hε_pos
    obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt (div_pos hδ_pos (mul_pos two_pos Real.pi_pos))
    let L : ℕ := N + 1
    have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
    let step : ℝ := 2 * Real.pi / (L : ℝ)
    have hstep_pos : 0 < step := by dsimp only [step]; positivity
    have hstep_lt : step < δ := by
      have h1 : (1 : ℝ) / (L : ℝ) < δ / (2 * Real.pi) := by simpa [L] using hN_lt
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      calc
        step = 2 * Real.pi * (1 / (L : ℝ)) := by dsimp only [step]; ring
        _ < 2 * Real.pi * (δ / (2 * Real.pi)) := mul_lt_mul_of_pos_left h1 h2pi_pos
        _ = δ := by field_simp [h2pi_pos.ne']
    let node : ℕ → ℝ := fun j ↦ (j : ℝ) * step
    have hnode0 : node 0 = 0 := by simp [node]
    have hnodeL : node L = 2 * Real.pi := by
      dsimp only [node, step]
      field_simp [hL_pos.ne']
    have hnode_mem : ∀ j ≤ L, node j ∈ Icc (0 : ℝ) (2 * Real.pi) := fun j hj ↦ by
      refine ⟨by dsimp only [node]; positivity, ?_⟩
      dsimp only [node, step]
      calc
        (j : ℝ) * (2 * Real.pi / (L : ℝ)) ≤ (L : ℝ) * (2 * Real.pi / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)
        _ = 2 * Real.pi := by field_simp [hL_pos.ne']
    let k_approx : MinimalMoebiusSpace := ∑ j : Fin L, (step : ℂ) • Φ (node j)
    let c_coeff : Fin L → ℂ := fun j ↦
      (step : ℂ) * (((1 - ‖z‖ ^ 2) / (2 * Real.pi) : ℝ) : ℂ) * circleWeight z (node j)
    let a_pt : Fin L → ℂ := fun j ↦ (3 / 4 : ℂ) * Complex.exp (I * ((node j : ℝ) : ℂ))
    have hk_eq : k_approx =
        ∑ j : Fin L, c_coeff j • diskMoebiusAtom (a_pt j) (ha_mem (node j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Φ, c_coeff, a_pt]
      rw [smul_smul, smul_smul]
    obtain ⟨l, hl, hcost_l⟩ := exists_finAtomicList_of_finSum c_coeff a_pt (fun j ↦ ha_mem (node j))
    rw [← hk_eq] at hl
    have hcost_le : finAtomicCost l ≤ 11 := by
      refine hcost_l.trans ?_
      have hterm : ∀ j : Fin L, ‖c_coeff j‖ ≤ 10 / (L : ℝ) := fun j ↦ by
        dsimp only [c_coeff]
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg hstep_pos.le,
          Complex.norm_of_nonneg (by positivity)]
        have hstep_div : step * ((1 - ‖z‖ ^ 2) / (2 * Real.pi)) ≤ 1 / (L : ℝ) := by
          dsimp only [step]
          have h1z : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
          have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
          calc
            2 * Real.pi / (L : ℝ) * ((1 - ‖z‖ ^ 2) / (2 * Real.pi))
                = (1 - ‖z‖ ^ 2) / (L : ℝ) := by field_simp [h2pi_ne, hL_pos.ne']
            _ ≤ 1 / (L : ℝ) := div_le_div_of_nonneg_right h1z hL_pos.le
        have hcw := norm_circleWeight_le hz_lt (node j)
        calc
          step * ((1 - ‖z‖ ^ 2) / (2 * Real.pi)) * ‖circleWeight z (node j)‖
              ≤ (1 / (L : ℝ)) * 10 := mul_le_mul hstep_div hcw (norm_nonneg _) (by positivity)
          _ = 10 / (L : ℝ) := by ring
      calc
        ∑ j : Fin L, ‖c_coeff j‖ ≤ ∑ _j : Fin L, (10 / (L : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (L : ℝ) * (10 / (L : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = 10 := by field_simp [hL_pos.ne']
        _ ≤ 11 := by norm_num
    have herr_le : ‖bergmanKernelB1 z hz - k_approx‖ ≤ 1 / 16 := by
      rw [hker_eq]
      have hint_adj :
          (∑ j ∈ Finset.range L, ∫ θ in node j..node (j + 1), Φ θ) =
            ∫ θ in (0 : ℝ)..(2 * Real.pi), Φ θ := by
        have h := intervalIntegral.sum_integral_adjacent_intervals
          (n := L) (a := node) (f := Φ) (μ := volume) fun j _ ↦ hΦ_cont.intervalIntegrable _ _
        simpa [hnode0, hnodeL] using h
      have hk_sum : k_approx = ∑ j ∈ Finset.range L, (step : ℂ) • Φ (node j) := by
        dsimp only [k_approx]
        exact Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (step : ℂ) • Φ (node j)) L
      have hterm_int : ∀ j : ℕ,
          (step : ℂ) • Φ (node j) = ∫ _ in node j..node (j + 1), Φ (node j) := fun j ↦ by
        rw [intervalIntegral.integral_const, Complex.coe_smul]
        congr 1
        dsimp only [node]
        push_cast
        ring
      have hsub :
          (∫ θ in (0 : ℝ)..(2 * Real.pi), Φ θ) - k_approx =
            ∑ j ∈ Finset.range L, ∫ θ in node j..node (j + 1), (Φ θ - Φ (node j)) := by
        rw [← hint_adj, hk_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hterm_int j, ← intervalIntegral.integral_sub (hΦ_cont.intervalIntegrable _ _)
          intervalIntegrable_const]
      rw [hsub]
      have hpiece : ∀ j ∈ Finset.range L,
          ‖∫ θ in node j..node (j + 1), (Φ θ - Φ (node j))‖ ≤
            (1 / (16 * (2 * Real.pi))) * step := fun j hj ↦ by
        have hj_lt : j < L := Finset.mem_range.mp hj
        have hle : node j ≤ node (j + 1) := by
          dsimp only [node]
          push_cast
          nlinarith [hstep_pos]
        have hnorm_on : ∀ θ ∈ Ioc (node j) (node (j + 1)),
            ‖Φ θ - Φ (node j)‖ ≤ 1 / (16 * (2 * Real.pi)) := fun θ hθ ↦ by
          have hθ_mem : θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
            ⟨(hnode_mem j hj_lt.le).1.trans hθ.1.le, hθ.2.trans (hnode_mem (j + 1) hj_lt).2⟩
          have hdist : dist θ (node j) < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hθ.1)]
            have h1 : node (j + 1) - node j = step := by
              dsimp only [node]; push_cast; ring
            linarith [hθ.2]
          simpa only [dist_eq_norm] using
            (hδ_unif θ hθ_mem (node j) (hnode_mem j hj_lt.le) hdist).le
        have hbn := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := node j) (b := node (j + 1)) (C := 1 / (16 * (2 * Real.pi)))
          (f := fun θ ↦ Φ θ - Φ (node j)) fun θ hθ ↦ by
            rw [Set.uIoc_of_le hle] at hθ
            exact hnorm_on θ hθ
        have hdiff_s : |node (j + 1) - node j| = step := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          dsimp only [node]; push_cast; ring
        rwa [hdiff_s] at hbn
      calc
        ‖∑ j ∈ Finset.range L, ∫ θ in node j..node (j + 1), (Φ θ - Φ (node j))‖
            ≤ ∑ j ∈ Finset.range L, ‖∫ θ in node j..node (j + 1), (Φ θ - Φ (node j))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range L, (1 / (16 * (2 * Real.pi))) * step :=
              Finset.sum_le_sum hpiece
        _ = (L : ℝ) * ((1 / (16 * (2 * Real.pi))) * (2 * Real.pi / (L : ℝ))) := by
              simp [step, Finset.sum_const, nsmul_eq_mul]
        _ = 1 / 16 := by
              have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
              field_simp [h2pi_ne, hL_pos.ne']
    exact ⟨k_approx, l, hl, hcost_le, herr_le⟩

/-! ### Step 3d: Bochner Integral Representation and Finite Atomic Approximation in $B_1$ -/

private lemma integral_diskArea_one_sub_norm_sq_mul_pow_mul_star_pow (k m : ℕ) :
    ∫ z, (ball (0 : ℂ) 1).indicator
        (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * w ^ k * star w ^ m) z ∂diskAreaMeasure =
      if k = m then ((k + 1 : ℂ) * (k + 2 : ℂ))⁻¹ else 0 := by
  classical
  let g : ℂ → ℂ := (ball (0 : ℂ) 1).indicator
    (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * w ^ k * star w ^ m)
  have hg_cont : ContinuousOn g (ball (0 : ℂ) 1) := by
    refine ContinuousOn.congr ?_ fun z hz ↦ indicator_of_mem hz _
    have h1 : Continuous (fun z : ℂ ↦ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub (continuous_norm.pow 2))
    exact ((h1.mul (continuous_pow k)).mul
      ((continuous_star.pow m))).continuousOn
  have hg_bdd : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := fun z hz ↦ by
    dsimp only [g]
    rw [indicator_of_mem hz, norm_mul, norm_mul, norm_pow, norm_pow, norm_star]
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    rw [Complex.norm_of_nonneg h1z2]
    have h1 : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    have h2 : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_lt.le
    have h3 : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_lt.le
    have h12 : (1 - ‖z‖ ^ 2) * ‖z‖ ^ k ≤ 1 :=
      (mul_le_mul h1 h2 (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul h12 h3 (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul 1)
  have hg_meas : AEStronglyMeasurable g diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn hg_cont
  have hg_int : Integrable g diskAreaMeasure := by
    have hdom : Integrable (fun z : ℂ ↦ ‖(DiskBergmanSpace.monomial 1 0 : ℂ → ℂ) z‖ * (1 : ℝ))
        diskAreaMeasure :=
      (DiskBergmanSpace.monomial 1 0).integrable_diskArea.norm.mul_const 1
    refine hdom.mono' hg_meas ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [DiskBergmanSpace.monomial_apply_of_mem 1 0 hz, pow_zero, norm_one, one_mul]
    exact hg_bdd z hz
  change ∫ z, g z ∂diskAreaMeasure = _
  rw [integral_diskAreaMeasure_eq_integral_circleAverage hg_int]
  have havg : ∀ r ∈ Ioo (0 : ℝ) 1,
      (2 * r) • Real.circleAverage g 0 r =
        if k = m then ((2 * r * (1 - r ^ 2) * r ^ (2 * k) : ℝ) : ℂ) else 0 := fun r hr ↦ by
    rw [Real.circleAverage_def, Complex.real_smul, Complex.real_smul,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hcirc : ∀ θ : ℝ, g (circleMap 0 r θ) =
        ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (k + m) *
          Complex.exp (I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := fun θ ↦ by
      have hmem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr.1]
        exact hr.2
      have hnorm : ‖circleMap 0 r θ‖ = r := by
        rw [norm_circleMap_zero, abs_of_pos hr.1]
      dsimp only [g]
      rw [indicator_of_mem hmem, hnorm, circleMap, zero_add, mul_pow, Complex.star_def, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
        mul_pow]
      have he1 : Complex.exp ((θ : ℂ) * I) ^ k = Complex.exp (I * (k : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have he2 : Complex.exp ((θ : ℂ) * -I) ^ m = Complex.exp (I * (-(m : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [he1, he2]
      calc
        ((1 - r ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ k * Complex.exp (I * (k : ℂ) * (θ : ℂ))) *
            ((r : ℂ) ^ m * Complex.exp (I * (-(m : ℤ) : ℂ) * (θ : ℂ)))
            = ((1 - r ^ 2 : ℝ) : ℂ) * ((r : ℂ) ^ k * (r : ℂ) ^ m) *
                (Complex.exp (I * (k : ℂ) * (θ : ℂ)) *
                  Complex.exp (I * (-(m : ℤ) : ℂ) * (θ : ℂ))) := by ring
        _ = ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (k + m) *
              Complex.exp (I * (((k : ℤ) - (m : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
            rw [← pow_add, ← Complex.exp_add]
            congr 2
            push_cast
            ring
    have hint_eq :
        ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), g (circleMap 0 r θ) =
          ((1 - r ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ (k + m) *
            (if k = m then (2 * Real.pi : ℂ) else 0) := by
      simp_rw [hcirc, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        intervalIntegral.integral_const_mul, integral_exp_I_mul_int]
      have hkm : (((k : ℤ) - (m : ℤ) : ℤ) = 0) ↔ k = m := by omega
      simp [hkm]
    rw [hint_eq]
    by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte]
      have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
        exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      push_cast
      rw [show k + k = 2 * k by omega]
      field_simp [hpi_ne]
    · simp [hkm]
  rw [setIntegral_congr_fun measurableSet_Ioo havg]
  by_cases hkm : k = m
  · subst hkm
    simp only [↓reduceIte]
    have heq_r : (fun r : ℝ ↦ ((2 * r * (1 - r ^ 2) * r ^ (2 * k) : ℝ) : ℂ)) =
        fun r ↦ Complex.ofRealCLM (2 * r ^ (2 * k + 1) - 2 * r ^ (2 * k + 3)) := by
      ext r
      simp only [Complex.ofRealCLM_apply]
      push_cast
      ring
    rw [heq_r]
    have hint_r : IntegrableOn (fun r : ℝ ↦ 2 * r ^ (2 * k + 1) - 2 * r ^ (2 * k + 3))
        (Ioo (0 : ℝ) 1) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [Complex.ofRealCLM.integral_comp_comm hint_r, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    let F : ℝ → ℝ := fun r ↦ r ^ (2 * k + 2) / (k + 1 : ℝ) - r ^ (2 * k + 4) / (k + 2 : ℝ)
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
        HasDerivAt F (2 * r ^ (2 * k + 1) - 2 * r ^ (2 * k + 3)) r := fun r _ ↦ by
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * k + 2) / (k + 1 : ℝ))
          (2 * r ^ (2 * k + 1)) r := by
        have hp := hasDerivAt_pow (2 * k + 2) r
        rw [show 2 * k + 2 - 1 = 2 * k + 1 by omega] at hp
        refine (hp.div_const (k + 1 : ℝ)).congr_deriv ?_
        field_simp [hk1]
        push_cast
        ring
      have h2 : HasDerivAt (fun x : ℝ ↦ x ^ (2 * k + 4) / (k + 2 : ℝ))
          (2 * r ^ (2 * k + 3)) r := by
        have hp := hasDerivAt_pow (2 * k + 4) r
        rw [show 2 * k + 4 - 1 = 2 * k + 3 by omega] at hp
        refine (hp.div_const (k + 2 : ℝ)).congr_deriv ?_
        field_simp [hk2]
        push_cast
        ring
      exact h1.sub h2
    have hit : IntervalIntegrable (fun r : ℝ ↦ 2 * r ^ (2 * k + 1) - 2 * r ^ (2 * k + 3))
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hit]
    have hF1 : F 1 = 1 / (k + 1 : ℝ) - 1 / (k + 2 : ℝ) := by simp [F]
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF1, hF0, sub_zero, Complex.ofRealCLM_apply]
    have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos k).ne'
    have hk2 : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos (k + 1)).ne'
    push_cast
    field_simp [hk1, hk2]
    ring
  · simp [hkm]

theorem integrable_deriv2Bergman_smul_bergmanKernelB1Ext (f : MinimalMoebiusSpace) :
    Integrable (fun z : ℂ ↦ f.deriv2Bergman z • bergmanKernelB1Ext z) diskAreaMeasure := by
  have hcont : ContinuousOn (fun z : ℂ ↦ f.deriv2Bergman z • bergmanKernelB1Ext z)
      (ball (0 : ℂ) 1) :=
    f.deriv2Bergman.continuousOn.smul continuousOn_bergmanKernelB1_ext
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ f.deriv2Bergman z • bergmanKernelB1Ext z)
      diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn hcont
  refine (f.deriv2Bergman.integrable_diskArea.norm.const_mul 4).mono' hmeas ?_
  filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
  rw [norm_smul, bergmanKernelB1Ext_apply_of_mem hz]
  calc
    ‖f.deriv2Bergman z‖ * ‖bergmanKernelB1 z hz‖
        ≤ ‖f.deriv2Bergman z‖ * 4 :=
          mul_le_mul_of_nonneg_left (norm_bergmanKernelB1_le hz) (norm_nonneg _)
    _ = 4 * ‖f.deriv2Bergman z‖ := by ring

theorem sub_taylor_one_eq_bochner_integral (f : MinimalMoebiusSpace) :
    f - f 0 • monomial 0 + deriv f 0 • diskMoebiusAtom 0 (mem_ball_self zero_lt_one) =
      ∫ z : ℂ, f.deriv2Bergman z • bergmanKernelB1Ext z ∂diskAreaMeasure := by
  classical
  have hz0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hhint := integrable_deriv2Bergman_smul_bergmanKernelB1Ext f
  ext w hw
  rw [← evalCLM_apply w (f - f 0 • monomial 0 + deriv f 0 • diskMoebiusAtom 0 hz0),
    ← evalCLM_apply w (∫ z : ℂ, f.deriv2Bergman z • bergmanKernelB1Ext z ∂diskAreaMeasure),
    ← (evalCLM w).integral_comp_comm hhint]
  have hev : (fun z : ℂ ↦ evalCLM w (f.deriv2Bergman z • bergmanKernelB1Ext z)) =
      fun z : ℂ ↦
        if z ∈ ball (0 : ℂ) 1 then
          f.deriv2Bergman z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
        else 0 := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [evalCLM_apply, bergmanKernelB1Ext_apply_of_mem hz, hz,
        bergmanKernelB1_apply_of_mem hz hw]
    · simp [evalCLM_apply, bergmanKernelB1Ext_apply_of_notMem hz, hz]
  rw [hev]
  have hf_taylor :
      evalCLM w (f - f 0 • monomial 0 + deriv f 0 • diskMoebiusAtom 0 hz0) =
        ofZeroDeriv 0
          ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm f.deriv2Bergman).1 w := by
    have heq_f : f - f 0 • monomial 0 + deriv f 0 • diskMoebiusAtom 0 hz0 =
        ofZeroDeriv 0
          ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm f.deriv2Bergman).1 := by
      refine ext_of_eval_zero_derivDirichlet ?_ ?_
      · simp [mem_ball_self zero_lt_one, diskMoebiusAtom_apply_of_mem hz0 hz0]
      · refine DiskDirichletSpace.ext_of_eval_zero_derivBergman ?_ ?_
        · simp only [derivDirichlet_add, derivDirichlet_sub, derivDirichlet_smul,
            derivDirichlet_monomial_zero, smul_zero, sub_zero, derivDirichlet_ofZeroDeriv,
            DiskDirichletSpace.zeroSubspaceEquivBergman_symm_apply]
          rw [DiskDirichletSpace.add_apply, DiskDirichletSpace.smul_apply,
            DiskDirichletSpace.ofZeroDeriv_apply_zero, ← f.deriv_eq_derivDirichlet hz0]
          have hd0 : (diskMoebiusAtom 0 hz0).derivDirichlet 0 = -1 := by
            rw [← (diskMoebiusAtom 0 hz0).deriv_eq_derivDirichlet hz0]
            have hev0 : (diskMoebiusAtom 0 hz0 : ℂ → ℂ) =ᶠ[𝓝 0] diskMoebius 0 := by
              filter_upwards [isOpen_ball.mem_nhds hz0] with u hu
              exact diskMoebiusAtom_apply_of_mem hz0 hu
            rw [hev0.deriv_eq, (hasDerivAt_diskMoebius
              (one_sub_star_mul_ne_zero_of_mem_ball hz0 hz0)).deriv]
            simp
          rw [hd0]
          ring
        · simp only [derivDirichlet_add, derivDirichlet_sub, derivDirichlet_smul,
            derivDirichlet_monomial_zero, smul_zero, sub_zero, derivDirichlet_ofZeroDeriv,
            DiskDirichletSpace.zeroSubspaceEquivBergman_symm_apply,
            DiskDirichletSpace.derivBergman_add, DiskDirichletSpace.derivBergman_smul,
            DiskDirichletSpace.derivBergman_ofZeroDeriv]
          have hd2_m : (diskMoebiusAtom 0 hz0).derivDirichlet.derivBergman = 0 := by
            rw [← deriv2Bergman_def]
            ext u hu
            rw [← (diskMoebiusAtom 0 hz0).iteratedDeriv_two_eq_deriv2Bergman hu]
            have hevu : (diskMoebiusAtom 0 hz0 : ℂ → ℂ) =ᶠ[𝓝 u] (fun x : ℂ ↦ -x) := by
              filter_upwards [isOpen_ball.mem_nhds hu] with x hx
              simp [diskMoebiusAtom_apply_of_mem hz0 hx, diskMoebius_zero]
            rw [hevu.iteratedDeriv_eq 2, iteratedDeriv_fun_neg, iteratedDeriv_succ,
              iteratedDeriv_one]
            simp
          rw [hd2_m, smul_zero, add_zero]
          exact (deriv2Bergman_def f).symm
    rw [heq_f, evalCLM_apply]
  rw [hf_taylor]
  let T₁ : DiskBergmanSpace 1 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦
          ofZeroDeriv 0 ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g).1 w
        map_add' := fun g₁ g₂ ↦ by
          have hs : ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm (g₁ + g₂)).1 =
              ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g₁).1 +
              ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g₂).1 := by
            simp [map_add]
          have h12 : ofZeroDeriv 0
              (((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g₁).1 +
               ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g₂).1) =
              ofZeroDeriv 0 ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g₁).1 +
              ofZeroDeriv 0 ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g₂).1 := by
            refine ext_of_eval_zero_derivDirichlet ?_ ?_ <;>
              simp
          rw [hs, h12, add_apply]
        map_smul' := fun c g ↦ by
          have hs : ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm (c • g)).1 =
              c • ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g).1 := by
            simp [map_smul]
          have hcg : ofZeroDeriv 0
              (c • ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g).1) =
              c • ofZeroDeriv 0 ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g).1 := by
            refine ext_of_eval_zero_derivDirichlet ?_ ?_ <;>
              simp
          rw [hs, hcg, smul_apply, RingHom.id_apply, smul_eq_mul] }
      2 fun g ↦ by
        let F : MinimalMoebiusSpace :=
          ofZeroDeriv 0 ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm g).1
        have hbd := F.norm_apply_le_two_mul_norm w
        have hF_norm : ‖F‖ = ‖g‖ := by
          rw [norm_eq_add_derivDirichlet]
          have h0 : F 0 = 0 := ofZeroDeriv_apply_zero _ _
          have hd : ‖F.derivDirichlet‖ = ‖g‖ := by
            dsimp only [F]
            rw [derivDirichlet_ofZeroDeriv]
            exact (DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm.norm_map g
          rw [h0, norm_zero, zero_add, hd]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        exact hF_norm ▸ hbd
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_lt
  let K_w : ℝ := ‖w‖ ^ 2 / (1 - ‖w‖)
  have hKw_nn : 0 ≤ K_w := by positivity
  have hker_bd : ∀ z ∈ ball (0 : ℂ) 1,
      ‖w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w)‖ ≤ K_w := fun z hz ↦ by
    have hden : 1 - ‖w‖ ≤ ‖1 - star z * w‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (star z * w)
      rw [norm_one, norm_mul, norm_star] at htri
      nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z, norm_nonneg w]
    have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
    have h1z_le : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_of_nonneg h1z2]
    calc
      ‖w‖ ^ 2 * (1 - ‖z‖ ^ 2) / ‖1 - star z * w‖
          ≤ (‖w‖ ^ 2 * 1) / (1 - ‖w‖) :=
            div_le_div₀ (by positivity) (by gcongr) h1w_pos hden
      _ = K_w := by simp [K_w]
  have hT2_int : ∀ g : DiskBergmanSpace 1,
      Integrable (fun z : ℂ ↦
        if z ∈ ball (0 : ℂ) 1 then
          g z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
        else 0) diskAreaMeasure := fun g ↦ by
    have hcont0 : ContinuousOn (fun z : ℂ ↦
        g z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))) (ball (0 : ℂ) 1) := by
      refine g.continuousOn.mul (ContinuousOn.div ?_ ?_ ?_)
      · exact continuousOn_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.sub (continuous_norm.pow 2))).continuousOn
      · exact continuousOn_const.sub (continuous_star.continuousOn.mul continuousOn_const)
      · intro z hz
        exact one_sub_star_mul_ne_zero_of_mem_ball hz hw
    have hcont : ContinuousOn (fun z : ℂ ↦
        if z ∈ ball (0 : ℂ) 1 then
          g z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
        else 0) (ball (0 : ℂ) 1) := hcont0.congr fun z hz ↦ by simp [hz]
    refine (g.integrable_diskArea.norm.mul_const K_w).mono'
      (aestronglyMeasurable_diskAreaMeasure_of_continuousOn hcont) ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    simp only [hz, ↓reduceIte, norm_mul]
    exact mul_le_mul_of_nonneg_left (hker_bd z hz) (norm_nonneg _)
  let T₂ : DiskBergmanSpace 1 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∫ z : ℂ,
          (if z ∈ ball (0 : ℂ) 1 then
            g z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
          else 0) ∂diskAreaMeasure
        map_add' := fun g₁ g₂ ↦ by
          have heq_f : (fun z : ℂ ↦
              if z ∈ ball (0 : ℂ) 1 then
                (g₁ + g₂) z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
              else 0) = fun z ↦
              (if z ∈ ball (0 : ℂ) 1 then
                g₁ z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
              else 0) +
              (if z ∈ ball (0 : ℂ) 1 then
                g₂ z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
              else 0) := by
            ext z
            by_cases hz : z ∈ ball (0 : ℂ) 1
            · simp [hz, DiskBergmanSpace.add_apply, add_mul]
            · simp [hz]
          rw [heq_f, integral_add (hT2_int g₁) (hT2_int g₂)]
        map_smul' := fun c g ↦ by
          have heq_f : (fun z : ℂ ↦
              if z ∈ ball (0 : ℂ) 1 then
                (c • g) z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
              else 0) = fun z ↦ c *
              (if z ∈ ball (0 : ℂ) 1 then
                g z * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
              else 0) := by
            ext z
            by_cases hz : z ∈ ball (0 : ℂ) 1
            · simp [hz, DiskBergmanSpace.smul_apply, mul_assoc]
            · simp [hz]
          rw [heq_f, integral_const_mul]
          rfl }
      K_w fun g ↦ by
        change ‖∫ z : ℂ, _ ∂diskAreaMeasure‖ ≤ K_w * ‖g‖
        calc
          ‖∫ z : ℂ, _ ∂diskAreaMeasure‖
              ≤ ∫ z : ℂ, ‖g z‖ * K_w ∂diskAreaMeasure := by
                refine (norm_integral_le_integral_norm _).trans ?_
                refine integral_mono_ae (hT2_int g).norm
                  (g.integrable_diskArea.norm.mul_const K_w) ?_
                filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
                simp only [hz, ↓reduceIte, norm_mul]
                exact mul_le_mul_of_nonneg_left (hker_bd z hz) (norm_nonneg _)
          _ = K_w * ‖g‖ := by
                rw [integral_mul_const, ← diskArea_eq_diskAreaMeasure,
                  ← DiskBergmanSpace.norm_eq_integral_norm, mul_comm]
  have hT_eq : T₁ = T₂ := by
    refine DiskBergmanSpace.eq_of_eq_on_monomial fun k ↦ ?_
    have hT1_val : T₁ (DiskBergmanSpace.monomial 1 k) =
        w ^ (k + 2) / ((k + 1 : ℂ) * (k + 2 : ℂ)) := by
      dsimp only [T₁, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos k).ne'
      have hk2 : (k + 2 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos (k + 1)).ne'
      let P : MinimalMoebiusSpace :=
        (((k + 1 : ℂ) * (k + 2 : ℂ))⁻¹) • monomial (k + 2)
      have hP_eq : ofZeroDeriv 0
          ((DiskDirichletSpace.zeroSubspaceEquivBergman 1).symm
            (DiskBergmanSpace.monomial 1 k)).1 = P := by
        refine ext_of_eval_zero_derivDirichlet ?_ ?_
        · simp [P, mem_ball_self zero_lt_one]
        · refine DiskDirichletSpace.ext_of_eval_zero_derivBergman ?_ ?_
          · simp [P, mem_ball_self zero_lt_one]
          · simp only [derivDirichlet_ofZeroDeriv,
              DiskDirichletSpace.zeroSubspaceEquivBergman_symm_apply,
              DiskDirichletSpace.derivBergman_ofZeroDeriv, P, derivDirichlet_smul,
              derivDirichlet_monomial_succ, DiskDirichletSpace.derivBergman_smul,
              DiskDirichletSpace.derivBergman_monomial_succ]
            rw [smul_smul, smul_smul]
            have hc : (((k + 1 : ℂ) * (k + 2 : ℂ))⁻¹ * (((k + 1 : ℕ) : ℂ) + 1) *
                ((k : ℂ) + 1)) = 1 := by
              push_cast
              field_simp [hk1, hk2]
              ring
            rw [hc, one_smul]
      rw [hP_eq]
      simp [P, smul_apply, monomial_apply_of_mem _ hw, div_eq_inv_mul]
    have hT2_val : T₂ (DiskBergmanSpace.monomial 1 k) =
        w ^ (k + 2) / ((k + 1 : ℂ) * (k + 2 : ℂ)) := by
      dsimp only [T₂, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      let term : ℕ → ℂ → ℂ := fun m z ↦
        if z ∈ ball (0 : ℂ) 1 then
          w ^ (m + 2) * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * z ^ k * star z ^ m)
        else 0
      have hsum_fn : ∀ z : ℂ,
          (if z ∈ ball (0 : ℂ) 1 then
            (DiskBergmanSpace.monomial 1 k : ℂ → ℂ) z *
              (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w))
          else 0) = ∑' m : ℕ, term m z := fun z ↦ by
        by_cases hz : z ∈ ball (0 : ℂ) 1
        · simp only [hz, ↓reduceIte, DiskBergmanSpace.monomial_apply_of_mem 1 k hz]
          have hzw : ‖star z * w‖ < 1 := by
            rw [norm_mul, norm_star]
            nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z, norm_nonneg w]
          have hg := hasSum_geometric_of_norm_lt_one hzw
          have hm := hg.mul_left (z ^ k * w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ))
          have heq1 : z ^ k * (w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) / (1 - star z * w)) =
              z ^ k * w ^ 2 * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (1 - star z * w)⁻¹ := by
            rw [div_eq_mul_inv]; ring
          rw [heq1, ← hm.tsum_eq]
          refine tsum_congr fun m ↦ ?_
          dsimp only [term]
          simp only [hz, ↓reduceIte, mul_pow, pow_add]
          ring
        · have hz' : ¬‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
          simp [term, hz']
      simp_rw [hsum_fn]
      have hterm_meas : ∀ m : ℕ, AEStronglyMeasurable (term m) diskAreaMeasure := fun m ↦ by
        have hcont_m : ContinuousOn (fun z : ℂ ↦
            w ^ (m + 2) * (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * z ^ k * star z ^ m)) (ball (0 : ℂ) 1) :=
          (continuous_const.mul ((Complex.continuous_ofReal.comp
            (continuous_const.sub (continuous_norm.pow 2))).mul (continuous_pow k) |>.mul
            (continuous_star.pow m))).continuousOn
        refine aestronglyMeasurable_diskAreaMeasure_of_continuousOn
          (hcont_m.congr fun z hz ↦ ?_)
        dsimp only [term]
        rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]
      have hterm_ebound :
          (∑' m : ℕ, ∫⁻ z : ℂ, ‖term m z‖ₑ ∂diskAreaMeasure) ≠ ⊤ := by
        have hle_m : ∀ m : ℕ,
            ∫⁻ z : ℂ, ‖term m z‖ₑ ∂diskAreaMeasure ≤ ENNReal.ofReal (‖w‖ ^ (m + 2)) := fun m ↦ by
          have hpt : ∀ᵐ z ∂diskAreaMeasure, ‖term m z‖ₑ ≤ ENNReal.ofReal (‖w‖ ^ (m + 2)) := by
            filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [term]
            simp only [hz, ↓reduceIte, norm_mul, norm_pow, norm_star]
            have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
            have h1z2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
            rw [Complex.norm_of_nonneg h1z2]
            have h1 : (1 - ‖z‖ ^ 2) * ‖z‖ ^ k * ‖z‖ ^ m ≤ 1 := by
              have h1' : 1 - ‖z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
              have hk' : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_lt.le
              have hm' : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_lt.le
              have h1k : (1 - ‖z‖ ^ 2) * ‖z‖ ^ k ≤ 1 :=
                (mul_le_mul h1' hk' (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul 1)
              exact (mul_le_mul h1k hm' (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq
                (one_mul 1)
            calc
              ‖w‖ ^ (m + 2) * ((1 - ‖z‖ ^ 2) * ‖z‖ ^ k * ‖z‖ ^ m)
                  ≤ ‖w‖ ^ (m + 2) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
              _ = ‖w‖ ^ (m + 2) := mul_one _
          calc
            ∫⁻ z : ℂ, ‖term m z‖ₑ ∂diskAreaMeasure
                ≤ ∫⁻ _ : ℂ, ENNReal.ofReal (‖w‖ ^ (m + 2)) ∂diskAreaMeasure :=
                  lintegral_mono_ae hpt
            _ = ENNReal.ofReal (‖w‖ ^ (m + 2)) * diskAreaMeasure univ := by
                  simp [lintegral_const]
            _ = ENNReal.ofReal (‖w‖ ^ (m + 2)) := by
                  rw [← diskArea_eq_diskAreaMeasure]
                  simp
        have hsum_w : Summable (fun m : ℕ ↦ ‖w‖ ^ (m + 2)) := by
          have hg := summable_geometric_of_lt_one (norm_nonneg _) hw_lt
          simpa [pow_add] using hg.mul_right (‖w‖ ^ 2)
        have hlt_top : (∑' m : ℕ, ENNReal.ofReal (‖w‖ ^ (m + 2))) < ⊤ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_w]
          exact ENNReal.ofReal_lt_top
        exact ((tsum_le_tsum hle_m).trans_lt hlt_top).ne
      rw [MeasureTheory.integral_tsum hterm_meas hterm_ebound]
      have hterm_val : ∀ m : ℕ,
          (∫ z : ℂ, term m z ∂diskAreaMeasure) =
            if k = m then w ^ (k + 2) / ((k + 1 : ℂ) * (k + 2 : ℂ)) else 0 := fun m ↦ by
        have heq_m : term m = fun z ↦ w ^ (m + 2) *
            (ball (0 : ℂ) 1).indicator
              (fun w ↦ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * w ^ k * star w ^ m) z := by
          ext z
          by_cases hz : z ∈ ball (0 : ℂ) 1
          · dsimp only [term]
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hz).elim), indicator_of_mem hz]
          · dsimp only [term]
            rw [ite_eq_right_iff.mpr (fun h ↦ (hz h).elim), indicator_of_notMem hz, mul_zero]
        rw [heq_m, integral_const_mul, integral_diskArea_one_sub_norm_sq_mul_pow_mul_star_pow k m]
        split_ifs with hkm
        · subst hkm; rw [div_eq_mul_inv]
        · rw [mul_zero]
      simp_rw [hterm_val, tsum_ite_eq']
    rw [hT1_val, hT2_val]
  exact congrArg (fun T : DiskBergmanSpace 1 →L[ℂ] ℂ ↦ T f.deriv2Bergman) hT_eq

end MinimalMoebiusSpace

end Papers.arxiv_2210_04336
