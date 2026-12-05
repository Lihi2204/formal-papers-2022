module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.KolmogorovGaussian
public import Papers.arxiv_2205_00708.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.CardEmbedding
import Papers.arxiv_2205_00708.TensorSigmaApprox
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Tight Gaussian Variance-Difference Bound and Refined `tensorB` Estimates

Support estimates for the main Berry–Esseen estimate (`MainBerryEsseen`, Theorem `t1.4`) of
`arXiv:2205.00708v3`, using standard Lean axioms only.

## Main declarations

- `ks_gaussianReal_zero_le_two_thirds_variance_diff`: tight `2 / 3` Kolmogorov–Smirnov comparison
  between centered Gaussian distributions `N(0, v₁)` and `N(0, v₂)`.
- `rpow_add_le_add_rpow`: subadditivity `(a + b) ^ p ≤ a ^ p + b ^ p` for `0 < p ≤ 1`.
- `sum_sq_le_sq_sum_of_nonneg`: `∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2` for nonnegative `f`.
- `seven_twenty_mul_sq_le_tensorKappa`: `720 * d ^ 2 ≤ tensorKappa d` for `1 ≤ d`.
- `abs_tensorDelta_zero_le_tensorB_add`: `|δ₀| ≤ B(X) + 8 * d ^ 2 / n`.
- `tensorB_le_refined`: `B(X) ≤ |δ₀| + d ^ 2 * δ₁ / n + d ^ 4 / n ^ 2`.

## Source correspondence

- `Tensors-v3.tex`:
  `\label{subsec11.3}` (`\label{e11.33}`–`\label{e11.37}`).
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Tight Centered Gaussian Variance-Difference Comparison -/

section TightGaussianBound

private lemma mul_exp_neg_sq_div_two_le (x : ℝ) :
    x * Real.exp (-(x ^ 2 / 2)) ≤ Real.exp (-(1 / 2 : ℝ)) := by
  have h1 : x ^ 2 ≤ Real.exp (x ^ 2 - 1) := by linarith [Real.add_one_le_exp (x ^ 2 - 1)]
  have hsq : (x * Real.exp (-(x ^ 2 / 2))) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      show (2 : ℕ) * -(x ^ 2 / 2) = -x ^ 2 by push_cast; ring,
      show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by push_cast; ring]
    calc x ^ 2 * Real.exp (-x ^ 2)
        ≤ Real.exp (x ^ 2 - 1) * Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  exact le_of_sq_le_sq hsq (Real.exp_pos _).le

private lemma four_mul_exp_neg_half_le_sqrt_two_pi :
    4 * Real.exp (-(1 / 2 : ℝ)) ≤ Real.sqrt (2 * Real.pi) := by
  have h_e : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h_pi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq : (4 * Real.exp (-(1 / 2 : ℝ))) ^ 2 ≤ (Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (by positivity),
      show (2 : ℕ) * -(1 / 2 : ℝ) = -1 by push_cast; ring, Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ (2.7 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_e
    nlinarith
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

private lemma ks_gaussianReal_zero_one_scale_le_half {s : ℝ} (hs0 : 0 ≤ s) :
    kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) ≤ 1 / 2 := by
  let vs : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  change kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 vs) ≤ 1 / 2
  rw [kolmogorovSmirnovDist_le_iff]; intro x
  have h0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · have hvs : vs = 0 := Subtype.ext (by simp [vs])
    rw [hvs, TauCeti.Probability.cdf_gaussianReal_zero]
    by_cases hx : 0 ≤ x
    · simp only [hx, ↓reduceIte]
      have hge : 1 / 2 ≤ cdf (gaussianReal 0 1) x := h0 ▸ monotone_cdf (gaussianReal 0 1) hx
      exact abs_sub_le_iff.mpr ⟨by linarith [cdf_le_one (gaussianReal 0 1) x], by linarith⟩
    · simp only [hx, ↓reduceIte, sub_zero, abs_of_nonneg (cdf_nonneg _ _)]
      exact h0 ▸ monotone_cdf (gaussianReal 0 1) (le_of_not_ge hx)
  · have hv : vs ≠ 0 := fun h ↦ by
      have : s ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith
    have hsqrt : Real.sqrt (vs : ℝ) = s := Real.sqrt_sq hs0
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv x, sub_zero, hsqrt]
    rcases le_total x 0 with hx | hx
    · have h1 : cdf (gaussianReal 0 1) x ≤ 1 / 2 := h0 ▸ monotone_cdf (gaussianReal 0 1) hx
      have h2 : cdf (gaussianReal 0 1) (x / s) ≤ 1 / 2 :=
        h0 ▸ monotone_cdf (gaussianReal 0 1) (div_nonpos_of_nonpos_of_nonneg hx hs0)
      exact abs_sub_le_iff.mpr ⟨by linarith [cdf_nonneg (gaussianReal 0 1) (x / s)],
        by linarith [cdf_nonneg (gaussianReal 0 1) x]⟩
    · have h1 : 1 / 2 ≤ cdf (gaussianReal 0 1) x := h0 ▸ monotone_cdf (gaussianReal 0 1) hx
      have h2 : 1 / 2 ≤ cdf (gaussianReal 0 1) (x / s) :=
        h0 ▸ monotone_cdf (gaussianReal 0 1) (div_nonneg hx hs0)
      exact abs_sub_le_iff.mpr ⟨by linarith [cdf_le_one (gaussianReal 0 1) x],
        by linarith [cdf_le_one (gaussianReal 0 1) (x / s)]⟩

private lemma ks_gaussianReal_zero_one_scale_le_two_thirds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 ⟨s ^ 2, sq_nonneg s⟩) ≤
      (2 / 3 : ℝ) * (1 - s ^ 2) := by
  by_cases hs_half : s ≤ 1 / 2
  · exact (ks_gaussianReal_zero_one_scale_le_half hs0).trans (by nlinarith)
  · push Not at hs_half
    have hs_pos : 0 < s := by linarith
    let vs : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
    have hv : vs ≠ 0 := fun h ↦ by
      have : s ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith
    have hsqrt : Real.sqrt (vs : ℝ) = s := Real.sqrt_sq hs0
    have h_nonneg : ∀ x : ℝ, 0 ≤ x →
        |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (x / s)| ≤ (1 / 2 : ℝ) * (1 - s) := by
      intro x hx
      have hx_le : x ≤ x / s := le_div_self hx hs_pos hs1
      have hcdf_le : cdf (gaussianReal 0 1) x ≤ cdf (gaussianReal 0 1) (x / s) :=
        monotone_cdf (gaussianReal 0 1) hx_le
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcdf_le)]
      have hderiv : ∀ t, HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
        fun t ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
      have hbound : ∀ t ∈ Set.Icc x (x / s),
          ‖deriv (cdf (gaussianReal 0 1)) t‖ ≤
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
        intro t ht
        rw [(hderiv t).deriv, Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
          gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        linarith [pow_le_pow_left₀ hx ht.1 2]
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc x (x / s))
        (Set.left_mem_Icc.mpr hx_le) (Set.right_mem_Icc.mpr hx_le)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcdf_le),
        abs_of_nonneg (sub_nonneg.mpr hx_le)] at hmvt
      have h_sub : x / s - x = ((1 - s) / s) * x := by field_simp [hs_pos.ne']
      have h_inv_s : (1 - s) / s ≤ 2 * (1 - s) := (div_le_iff₀ hs_pos).mpr (by nlinarith)
      have hcoeff : 2 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        linarith [four_mul_exp_neg_half_le_sqrt_two_pi]
      calc cdf (gaussianReal 0 1) (x / s) - cdf (gaussianReal 0 1) x
          ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) * (x / s - x) := hmvt
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ((1 - s) / s) * (x * Real.exp (-(x ^ 2 / 2))) := by
              rw [h_sub]; ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (2 * (1 - s)) * Real.exp (-(1 / 2 : ℝ)) := by
              have h1 := mul_exp_neg_sq_div_two_le x
              have h2 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
              have h3 : 0 ≤ x * Real.exp (-(x ^ 2 / 2)) := by positivity
              gcongr
        _ = (2 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)) * (1 - s) := by ring
        _ ≤ (1 / 2 : ℝ) * (1 - s) := mul_le_mul_of_nonneg_right hcoeff (by linarith)
    have hks_half : kolmogorovSmirnovDist (gaussianReal 0 1) (gaussianReal 0 vs) ≤
        (1 / 2 : ℝ) * (1 - s) := by
      rw [kolmogorovSmirnovDist_le_iff]; intro x
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv x, sub_zero, hsqrt]
      rcases le_total 0 x with hx | hx
      · exact h_nonneg x hx
      · rw [show |cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (x / s)| =
              |cdf (gaussianReal 0 1) (-x) - cdf (gaussianReal 0 1) ((-x) / s)| by
            rw [neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg x,
              TauCeti.Probability.cdf_gaussianReal_zero_one_neg (x / s),
              show (1 - cdf (gaussianReal 0 1) x) - (1 - cdf (gaussianReal 0 1) (x / s)) =
                -(cdf (gaussianReal 0 1) x - cdf (gaussianReal 0 1) (x / s)) by ring, abs_neg]]
        exact h_nonneg (-x) (neg_nonneg.mpr hx)
    exact hks_half.trans (by nlinarith)

/-- Tight Kolmogorov–Smirnov comparison between centered Gaussians `N(0, v₁)` and `N(0, v₂)`:
`d_K(N(0, v₁), N(0, v₂)) ≤ (2 / 3) * |v₁ - v₂| / max v₁ v₂` whenever `0 < max v₁ v₂`. -/
theorem ks_gaussianReal_zero_le_two_thirds_variance_diff {v₁ v₂ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hmax : 0 < max v₁ v₂) :
    kolmogorovSmirnovDist (gaussianReal 0 ⟨v₁, hv₁⟩) (gaussianReal 0 ⟨v₂, hv₂⟩) ≤
      (2 / 3 : ℝ) * |v₁ - v₂| / max v₁ v₂ := by
  have hord : ∀ (va vb : ℝ≥0), 0 < (va : ℝ) → (vb : ℝ) ≤ (va : ℝ) →
      kolmogorovSmirnovDist (gaussianReal 0 va) (gaussianReal 0 vb) ≤
        (2 / 3 : ℝ) * |(va : ℝ) - (vb : ℝ)| / (va : ℝ) := by
    intro va vb ha_pos hba
    set σ : ℝ := Real.sqrt (va : ℝ)
    set s : ℝ := Real.sqrt (vb : ℝ) / σ
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr ha_pos
    have hs0 : 0 ≤ s := div_nonneg (Real.sqrt_nonneg _) hσ_pos.le
    have hs1 : s ≤ 1 := (div_le_one hσ_pos).mpr (Real.sqrt_le_sqrt hba)
    let vs : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
    have hmap1 : (gaussianReal 0 va).map (fun x : ℝ ↦ σ⁻¹ * x + 0) = gaussianReal 0 1 := by
      simp only [add_zero]; rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.eq; change (σ⁻¹) ^ 2 * (va : ℝ) = 1
      have hsq : σ ^ 2 = (va : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg va)
      field_simp [hσ_pos.ne']; linarith
    have hmap2 : (gaussianReal 0 vb).map (fun x : ℝ ↦ σ⁻¹ * x + 0) = gaussianReal 0 vs := by
      simp only [add_zero]; rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; apply NNReal.eq; change (σ⁻¹) ^ 2 * (vb : ℝ) = s ^ 2
      have hsq : Real.sqrt (vb : ℝ) ^ 2 = (vb : ℝ) := Real.sq_sqrt (NNReal.coe_nonneg vb)
      dsimp only [s]; field_simp [hσ_pos.ne']; linarith
    rw [← kolmogorovSmirnovDist_map_affine (gaussianReal 0 va) (gaussianReal 0 vb)
        (inv_pos.mpr hσ_pos) 0, hmap1, hmap2]
    refine (ks_gaussianReal_zero_one_scale_le_two_thirds hs0 hs1).trans_eq ?_
    have hs_sq : s ^ 2 = (vb : ℝ) / (va : ℝ) := by
      dsimp only [s, σ]
      rw [div_pow, Real.sq_sqrt (NNReal.coe_nonneg vb), Real.sq_sqrt (NNReal.coe_nonneg va)]
    rw [hs_sq, abs_of_nonneg (sub_nonneg.mpr hba)]
    field_simp [ha_pos.ne']
  let u₁ : ℝ≥0 := ⟨v₁, hv₁⟩
  let u₂ : ℝ≥0 := ⟨v₂, hv₂⟩
  change kolmogorovSmirnovDist (gaussianReal 0 u₁) (gaussianReal 0 u₂) ≤ _
  rcases le_total v₂ v₁ with hle | hle
  · rw [max_eq_left hle] at hmax ⊢; exact hord u₁ u₂ hmax hle
  · rw [max_eq_right hle] at hmax ⊢
    rw [kolmogorovSmirnovDist_comm, abs_sub_comm v₁ v₂]
    exact hord u₂ u₁ hmax hle

end TightGaussianBound

/-! ## Elementary Real Inequalities and Refined `tensorB` Bounds -/

section RefinedTensorB

/-- Subadditivity of fractional powers `(a + b) ^ p ≤ a ^ p + b ^ p` for `0 ≤ a`, `0 ≤ b`, and
`0 < p ≤ 1`. -/
theorem rpow_add_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp0 : 0 < p) (hp1 : p ≤ 1) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow hp0.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [Real.zero_rpow hp0.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos ha_pos hab) ((div_le_one hab).mpr (by linarith)) hp1
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos hb_pos hab) ((div_le_one hab).mpr (by linarith)) hp1
  rw [Real.div_rpow ha hab.le] at h1
  rw [Real.div_rpow hb hab.le] at h2
  have hsum : 1 ≤ (a ^ p + b ^ p) / (a + b) ^ p := by
    rw [add_div]
    calc (1 : ℝ) = a / (a + b) + b / (a + b) := by field_simp [hab.ne']
      _ ≤ a ^ p / (a + b) ^ p + b ^ p / (a + b) ^ p := add_le_add h1 h2
  exact (one_le_div (Real.rpow_pos_of_pos hab p)).mp hsum

/-- For nonnegative terms on a finite set, the sum of squares is at most the square of the sum:
`∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2`. -/
theorem sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) : ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft : ∀ x ∈ t, 0 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    nlinarith [ih hft, mul_nonneg hfa (Finset.sum_nonneg hft)]

/-- Elementary lower bound `720 * d ^ 2 ≤ tensorKappa d` for every `1 ≤ d`. -/
theorem seven_twenty_mul_sq_le_tensorKappa {d : ℕ} (hd : 1 ≤ d) :
    720 * (d : ℝ) ^ 2 ≤ tensorKappa d := by
  rw [tensorKappa_def]
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h18 : (18 : ℝ) ≤ (18 : ℝ) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 18) hd
  have hfac : (2 : ℝ) ≤ ((2 * d).factorial : ℝ) := by
    exact_mod_cast (show 2 ≤ (2 * d).factorial from
      (by decide : 2 = (2 : ℕ).factorial).trans_le (Nat.factorial_le (by omega)))
  have hprod : (36 : ℝ) ≤ (18 : ℝ) ^ d * ((2 * d).factorial : ℝ) := by nlinarith
  have hd3 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by nlinarith
  nlinarith [mul_le_mul hd3 hprod (by norm_num) (by positivity)]

private lemma card_image_inter_le {n d : ℕ} (p : (Fin d → Fin n) × (Fin d → Fin n)) :
    (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card ≤ d :=
  (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans (by simp))

private lemma tensorB_eq_inv_pow_sum_inj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (h2d : 2 * d ≤ n) {X : (Fin d → Fin n) → Ω → ℝ}
    (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) :
    tensorB P X = (1 / (n : ℝ) ^ (2 * d)) *
      ∑ p ∈ injTupleSet n d ×ˢ injTupleSet n d,
        tensorDelta h2d ((Finset.univ.image p.1 ∩ Finset.univ.image p.2).card)
          (card_image_inter_le p) P X := by
  have hpw : (fun ω ↦ ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, X i ω) ^ 2) =
      fun ω ↦ (1 / (n : ℝ) ^ (2 * d)) *
        ∑ p : (Fin d → Fin n) × (Fin d → Fin n), X p.1 ω * X p.2 ω := by
    funext ω
    rw [mul_pow, one_div, inv_pow, ← pow_mul, mul_comm d 2, ← one_div, sq,
      Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  rw [tensorB_def, hpw, integral_const_mul,
    integral_finsetSum Finset.univ (fun p _ ↦ hA1.integrable_mul p.1 p.2)]
  congr 1
  have hsub :
      (∑ p : (Fin d → Fin n) × (Fin d → Fin n), ∫ ω, X p.1 ω * X p.2 ω ∂P) =
        ∑ p ∈ injTupleSet n d ×ˢ injTupleSet n d, ∫ ω, X p.1 ω * X p.2 ω ∂P := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hnp ↦ ?_
    rw [Finset.mem_product, mem_injTupleSet, mem_injTupleSet, not_and_or] at hnp
    have hzero : (fun ω ↦ X p.1 ω * X p.2 ω) = fun _ ↦ 0 := by
      funext ω; rcases hnp with h1 | h2
      · have h0 : X p.1 ω = 0 := hA2.2.2 ω p.1 h1; rw [h0, zero_mul]
      · have h0 : X p.2 ω = 0 := hA2.2.2 ω p.2 h2; rw [h0, mul_zero]
    rw [hzero, integral_zero]
  rw [hsub]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_product, mem_injTupleSet, mem_injTupleSet] at hp
  exact integral_mul_eq_tensorDelta h2d _ hA1 hA2 hp.1 hp.2 rfl

private lemma card_disjoint_injPairs {n d : ℕ} :
    ((injTupleSet n d ×ˢ injTupleSet n d).filter (fun p ↦
        (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card = 0)).card =
      n.descFactorial (2 * d) := by
  let S := (injTupleSet n d ×ˢ injTupleSet n d).filter (fun p ↦
    (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card = 0)
  have hbij : S.card = Fintype.card (Fin (2 * d) ↪ Fin n) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun p hp ↦ ⟨fun k ↦ if hk : k.1 < d then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - d, by omega⟩, ?_⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro k₁ k₂ hk
      simp only [S, Finset.mem_filter, Finset.mem_product, mem_injTupleSet,
        Finset.card_eq_zero] at hp
      have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr hp.2
      by_cases h1 : k₁.1 < d <;> by_cases h2 : k₂.1 < d
      · simp only [h1, h2, ↓reduceDIte] at hk
        exact Fin.ext (by simpa using congrArg Fin.val (hp.1.1 hk))
      · simp only [h1, h2, ↓reduceDIte] at hk
        exact (Finset.disjoint_left.mp hdisj
          (Finset.mem_image_of_mem p.1 (Finset.mem_univ _))
          (hk ▸ Finset.mem_image_of_mem p.2 (Finset.mem_univ _))).elim
      · simp only [h1, h2, ↓reduceDIte] at hk
        exact (Finset.disjoint_left.mp hdisj
          (hk.symm ▸ Finset.mem_image_of_mem p.1 (Finset.mem_univ _))
          (Finset.mem_image_of_mem p.2 (Finset.mem_univ _))).elim
      · simp only [h1, h2, ↓reduceDIte] at hk
        have hv := congrArg Fin.val (hp.1.2 hk); simp only at hv; exact Fin.ext (by omega)
    · intro p₁ _ p₂ _ hEq
      apply Prod.ext <;> funext r
      · have h := congrArg (fun f : Fin (2 * d) ↪ Fin n ↦ f.toFun ⟨r.1, by omega⟩) hEq
        simpa [r.2] using h
      · have h := congrArg (fun f : Fin (2 * d) ↪ Fin n ↦ f.toFun ⟨d + r.1, by omega⟩) hEq
        have hnot : ¬(d + r.1 < d) := by omega
        simpa [hnot, Nat.add_sub_cancel_left] using h
    · intro f _
      let i : Fin d → Fin n := fun r ↦ f ⟨r.1, by omega⟩
      let j : Fin d → Fin n := fun r ↦ f ⟨d + r.1, by omega⟩
      have hi : Function.Injective i := fun _ _ hab ↦
        Fin.ext (by simpa using congrArg Fin.val (f.injective hab))
      have hj : Function.Injective j := fun _ _ hab ↦ by
        have hv := congrArg Fin.val (f.injective hab); simp only at hv; exact Fin.ext (by omega)
      have hdisj : (Finset.univ.image i ∩ Finset.univ.image j).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; rw [Finset.mem_inter] at hx
        rcases Finset.mem_image.mp hx.1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx.2 with ⟨b, _, hab⟩
        have hv := congrArg Fin.val (f.injective hab); simp only at hv; omega
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_injTupleSet.mpr hi, mem_injTupleSet.mpr hj⟩, hdisj⟩, ?_⟩
      apply Function.Embedding.ext; intro k
      simp only [Function.Embedding.coeFn_mk]
      split_ifs with hk
      · rfl
      · dsimp only [j]; congr 1; exact Fin.ext (Nat.add_sub_of_le (not_lt.mp hk))
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

private lemma nat_descFactorial_cast_eq_div {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    ((m.descFactorial ℓ : ℕ) : ℝ) = (m.factorial : ℝ) / ((m - ℓ).factorial : ℝ) := by
  induction ℓ with
  | zero => simp [Nat.factorial_ne_zero]
  | succ ℓ ih =>
    have hfac0 : ((m - (ℓ + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne : (m : ℝ) - (ℓ : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ ℓ))
    have hsucc : m - ℓ = (m - (ℓ + 1)) + 1 := by omega
    have hcast : ((m - ℓ : ℕ) : ℝ) = (m : ℝ) - (ℓ : ℝ) := by rw [Nat.cast_sub (by omega)]
    rw [Nat.descFactorial_succ, Nat.cast_mul, ih (by omega), hsucc, Nat.factorial_succ,
      Nat.cast_mul, ← hsucc, hcast]
    field_simp [hfac0, hne]

/-- Upper bound `|tensorDelta h2d 0 _ P X| ≤ tensorB P X + 8 * d ^ 2 / n` comparing the
disjoint-index correlation parameter `δ₀` to `B(X)`. -/
theorem abs_tensorDelta_zero_le_tensorB_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X) :
    |tensorDelta h2d 0 (Nat.zero_le d) P X| ≤ tensorB P X + 8 * (d : ℝ) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_all := injTupleSet n d ×ˢ injTupleSet n d
  let c : (Fin d → Fin n) × (Fin d → Fin n) → ℕ :=
    fun p ↦ (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card
  let S₀ := P_all.filter (fun p ↦ c p = 0)
  let R := P_all.filter (fun p ↦ ¬c p = 0)
  let δ₀ := tensorDelta h2d 0 (Nat.zero_le d) P X
  let c₀ : ℝ := (S₀.card : ℝ) / (n : ℝ) ^ (2 * d)
  have hS₀_card : S₀.card = n.descFactorial (2 * d) := card_disjoint_injPairs
  have hc₀_eq : c₀ = (n.factorial : ℝ) / (((n - 2 * d).factorial : ℝ) * (n : ℝ) ^ (2 * d)) := by
    dsimp only [c₀]; rw [hS₀_card, nat_descFactorial_cast_eq_div h2d, div_div]
  have hPall_le : P_all.card ≤ n ^ (2 * d) := by
    have h1 : P_all.card ≤ Fintype.card ((Fin d → Fin n) × (Fin d → Fin n)) := Finset.card_le_univ _
    simpa [Fintype.card_prod, Fintype.card_pi, two_mul, pow_add] using h1
  have hc₀_le_one : c₀ ≤ 1 := by
    dsimp only [c₀]; refine (div_le_one (pow_pos hn_pos (2 * d))).mpr ?_
    exact_mod_cast (Finset.card_filter_le _ _).trans hPall_le
  have h1_sub_c₀ : 1 - c₀ ≤ 4 * (d : ℝ) ^ 2 / (n : ℝ) := by
    have hf := abs_descFactorial_div_pow_sub_one_le (n := n) (k := 0) (ℓ := 2 * d)
      (by omega) (by omega)
    simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at hf
    rw [← hc₀_eq] at hf
    exact ((abs_sub_comm 1 c₀ ▸ le_abs_self (1 - c₀)).trans hf).trans_eq (by push_cast; ring)
  have hrest_card : (R.card : ℝ) / (n : ℝ) ^ (2 * d) ≤ 1 - c₀ := by
    have hadd : S₀.card + R.card = P_all.card := Finset.card_filter_add_card_filter_not _
    have hcast : (S₀.card : ℝ) + (R.card : ℝ) ≤ (n : ℝ) ^ (2 * d) := by
      exact_mod_cast hadd.le.trans hPall_le
    rw [div_le_iff₀ (pow_pos hn_pos (2 * d))]
    dsimp only [c₀]; field_simp [pow_ne_zero (2 * d) hn_pos.ne']; linarith
  have hsum_S₀ : (∑ p ∈ S₀, tensorDelta h2d (c p) (card_image_inter_le p) P X) =
      (S₀.card : ℝ) * δ₀ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h0 : c p = 0 := (Finset.mem_filter.mp hp).2; simp only [δ₀, h0]
  have hdiff : |tensorB P X - δ₀| ≤ 8 * (d : ℝ) ^ 2 / (n : ℝ) := by
    rw [tensorB_eq_inv_pow_sum_inj h2d hA1 hA2,
      ← Finset.sum_filter_add_sum_filter_not P_all (fun p ↦ c p = 0)]
    change |(1 / (n : ℝ) ^ (2 * d)) * ((∑ p ∈ S₀, _) + (∑ p ∈ R, _)) - δ₀| ≤ _
    rw [hsum_S₀, mul_add, show (1 / (n : ℝ) ^ (2 * d)) * ((S₀.card : ℝ) * δ₀) +
        (1 / (n : ℝ) ^ (2 * d)) * (∑ p ∈ R, tensorDelta h2d (c p) (card_image_inter_le p) P X) -
        δ₀ = (c₀ - 1) * δ₀ + (1 / (n : ℝ) ^ (2 * d)) *
        (∑ p ∈ R, tensorDelta h2d (c p) (card_image_inter_le p) P X) by dsimp only [c₀]; ring]
    have ht1 : |(c₀ - 1) * δ₀| ≤ 1 - c₀ := by
      rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc₀_le_one)]
      exact (mul_le_mul_of_nonneg_left (abs_tensorDelta_le_one h2d 0 (Nat.zero_le d) hA1)
        (sub_nonneg.mpr hc₀_le_one)).trans_eq (mul_one _)
    have ht2 : |(1 / (n : ℝ) ^ (2 * d)) *
        (∑ p ∈ R, tensorDelta h2d (c p) (card_image_inter_le p) P X)| ≤ 1 - c₀ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / (n : ℝ) ^ (2 * d)) * |∑ p ∈ R, _|
          ≤ (1 / (n : ℝ) ^ (2 * d)) *
              ∑ p ∈ R, |tensorDelta h2d (c p) (card_image_inter_le p) P X| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (n : ℝ) ^ (2 * d)) * ∑ _p ∈ R, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
              abs_tensorDelta_le_one h2d _ _ hA1) (by positivity)
        _ = (R.card : ℝ) / (n : ℝ) ^ (2 * d) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]; ring
        _ ≤ 1 - c₀ := hrest_card
    have h8 : 2 * (4 * (d : ℝ) ^ 2 / (n : ℝ)) = 8 * (d : ℝ) ^ 2 / (n : ℝ) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have htri : |δ₀| ≤ tensorB P X + |tensorB P X - δ₀| := by
    calc |δ₀| = |tensorB P X - (tensorB P X - δ₀)| := by ring_nf
      _ ≤ |tensorB P X| + |tensorB P X - δ₀| := abs_sub _ _
      _ = tensorB P X + |tensorB P X - δ₀| := by rw [abs_of_nonneg (tensorB_nonneg P X)]
  linarith

private lemma card_filter_eq_one_coord {n d : ℕ} (hd : 1 ≤ d) (r₁ r₂ : Fin d) :
    (Finset.univ.filter (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦ p.2 r₂ = p.1 r₁)).card =
      n ^ (2 * d - 1) := by
  let e : {p : (Fin d → Fin n) × (Fin d → Fin n) // p.2 r₂ = p.1 r₁} ≃
      (Fin d → Fin n) × ({k : Fin d // k ≠ r₂} → Fin n) :=
    { toFun := fun p ↦ (p.1.1, fun k ↦ p.1.2 k.1)
      invFun := fun q ↦ ⟨(q.1, fun k ↦ if hk : k = r₂ then q.1 r₁ else q.2 ⟨k, hk⟩), by simp⟩
      left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · funext k; by_cases hk : k = r₂
          · subst hk; simp only [↓reduceDIte]; exact hij.symm
          · simp [hk]
      right_inv := fun ⟨_, _⟩ ↦ by
        apply Prod.ext
        · rfl
        · funext ⟨k, hk⟩; simp [hk] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : Fintype.card {k : Fin d // k ≠ r₂} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hsub, ← pow_add]; congr 1; omega

private lemma card_filter_eq_two_coords {n d : ℕ} (h2d : 2 ≤ d) (r₁ r₂ s₁ s₂ : Fin d)
    (hs : s₁ ≠ s₂) :
    (Finset.univ.filter (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦
        p.2 s₁ = p.1 r₁ ∧ p.2 s₂ = p.1 r₂)).card = n ^ (2 * d - 2) := by
  let e : {p : (Fin d → Fin n) × (Fin d → Fin n) // p.2 s₁ = p.1 r₁ ∧ p.2 s₂ = p.1 r₂} ≃
      (Fin d → Fin n) × ({k : Fin d // k ≠ s₁ ∧ k ≠ s₂} → Fin n) :=
    { toFun := fun p ↦ (p.1.1, fun k ↦ p.1.2 k.1)
      invFun := fun q ↦ ⟨(q.1, fun k ↦
        if hk1 : k = s₁ then q.1 r₁ else if hk2 : k = s₂ then q.1 r₂ else q.2 ⟨k, hk1, hk2⟩),
        by simp [hs.symm]⟩
      left_inv := fun ⟨⟨i, j⟩, h1, h2⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · funext k; by_cases hk1 : k = s₁
          · subst hk1; simp only [↓reduceDIte]; exact h1.symm
          · by_cases hk2 : k = s₂
            · subst hk2; simp only [hk1, ↓reduceDIte]; exact h2.symm
            · simp [hk1, hk2]
      right_inv := fun ⟨_, _⟩ ↦ by
        apply Prod.ext
        · rfl
        · funext ⟨k, h1, h2⟩; simp [h1, h2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : Fintype.card {k : Fin d // k ≠ s₁ ∧ k ≠ s₂} = d - 2 := by
    have hEq : (Finset.univ.filter (fun k : Fin d ↦ k ≠ s₁ ∧ k ≠ s₂)) =
        Finset.univ \ ({s₁, s₂} : Finset (Fin d)) := by ext k; simp [not_or]
    rw [Fintype.card_subtype, hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hs]
  rw [hsub, ← pow_add]; congr 1; omega

/-- Refined overlap-stratified upper bound
`tensorB P X ≤ |δ₀| + d ^ 2 * δ₁ / n + d ^ 4 / n ^ 2` when `0 ≤ δ₁`. -/
theorem tensorB_le_refined {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hd : 1 ≤ d) (h2d : 2 * d ≤ n)
    {X : (Fin d → Fin n) → Ω → ℝ} (hA1 : IsTensorA1 P X) (hA2 : IsTensorA2 P X)
    (hδ1 : 0 ≤ tensorDelta h2d 1 hd P X) :
    tensorB P X ≤ |tensorDelta h2d 0 (Nat.zero_le d) P X| +
      (d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X / (n : ℝ) + (d : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let P_all := injTupleSet n d ×ˢ injTupleSet n d
  let c : (Fin d → Fin n) × (Fin d → Fin n) → ℕ :=
    fun p ↦ (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card
  let S₀ := P_all.filter (fun p ↦ c p = 0)
  let S₁ := P_all.filter (fun p ↦ c p = 1)
  let S₂ := P_all.filter (fun p ↦ 2 ≤ c p)
  have hS₁_eq : (P_all.filter (fun p ↦ ¬c p = 0)).filter (fun p ↦ c p = 1) = S₁ := by
    ext p; simp only [S₁, Finset.mem_filter]; constructor
    · rintro ⟨⟨hp, _⟩, h1⟩; exact ⟨hp, h1⟩
    · rintro ⟨hp, h1⟩; exact ⟨⟨hp, by omega⟩, h1⟩
  have hS₂_eq : (P_all.filter (fun p ↦ ¬c p = 0)).filter (fun p ↦ ¬c p = 1) = S₂ := by
    ext p; simp only [S₂, Finset.mem_filter]; constructor
    · rintro ⟨⟨hp, h0⟩, h1⟩; exact ⟨hp, by omega⟩
    · rintro ⟨hp, h2⟩; exact ⟨⟨hp, by omega⟩, by omega⟩
  rw [tensorB_eq_inv_pow_sum_inj h2d hA1 hA2,
    ← Finset.sum_filter_add_sum_filter_not P_all (fun p ↦ c p = 0),
    ← Finset.sum_filter_add_sum_filter_not (P_all.filter (fun p ↦ ¬c p = 0)) (fun p ↦ c p = 1)]
  change (1 / (n : ℝ) ^ (2 * d)) * ((∑ p ∈ S₀, _) +
    ((∑ p ∈ (P_all.filter (fun p ↦ ¬c p = 0)).filter (fun p ↦ c p = 1), _) +
      (∑ p ∈ (P_all.filter (fun p ↦ ¬c p = 0)).filter (fun p ↦ ¬c p = 1), _))) ≤ _
  rw [hS₁_eq, hS₂_eq]
  have hsum0 : (∑ p ∈ S₀, tensorDelta h2d (c p) (card_image_inter_le p) P X) ≤
      (n : ℝ) ^ (2 * d) * |tensorDelta h2d 0 (Nat.zero_le d) P X| := by
    have hcard0 : (S₀.card : ℝ) ≤ (n : ℝ) ^ (2 * d) := by
      have h1 : S₀.card ≤ Fintype.card ((Fin d → Fin n) × (Fin d → Fin n)) := Finset.card_le_univ _
      exact_mod_cast (by simpa [Fintype.card_prod, Fintype.card_pi, two_mul, pow_add] using h1)
    calc ∑ p ∈ S₀, tensorDelta h2d (c p) (card_image_inter_le p) P X
        ≤ ∑ _p ∈ S₀, |tensorDelta h2d 0 (Nat.zero_le d) P X| := Finset.sum_le_sum fun p hp ↦ by
          have h0 : c p = 0 := (Finset.mem_filter.mp hp).2; simp only [h0]; exact le_abs_self _
      _ = (S₀.card : ℝ) * |tensorDelta h2d 0 (Nat.zero_le d) P X| := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (2 * d) * |tensorDelta h2d 0 (Nat.zero_le d) P X| :=
          mul_le_mul_of_nonneg_right hcard0 (abs_nonneg _)
  have hcard1 : S₁.card ≤ d ^ 2 * n ^ (2 * d - 1) := by
    have hsub : S₁ ⊆ Finset.univ.biUnion (fun r : Fin d × Fin d ↦
        Finset.univ.filter (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦ p.2 r.2 = p.1 r.1)) := by
      intro p hp
      have hc1 : c p = 1 := (Finset.mem_filter.mp hp).2
      dsimp only [c] at hc1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 <
        (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card)
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_image.mp hx.1 with ⟨r₁, _, hr₁⟩
      rcases Finset.mem_image.mp hx.2 with ⟨r₂, _, hr₂⟩
      exact Finset.mem_biUnion.mpr ⟨(r₁, r₂), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₂.trans hr₁.symm⟩⟩
    calc S₁.card ≤ (Finset.univ.biUnion _).card := Finset.card_le_card hsub
      _ ≤ ∑ r : Fin d × Fin d, (Finset.univ.filter (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦
            p.2 r.2 = p.1 r.1)).card := Finset.card_biUnion_le
      _ = ∑ _r : Fin d × Fin d, n ^ (2 * d - 1) :=
            Finset.sum_congr rfl fun r _ ↦ card_filter_eq_one_coord hd r.1 r.2
      _ = d ^ 2 * n ^ (2 * d - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              smul_eq_mul, sq]
  have hsum1 : (∑ p ∈ S₁, tensorDelta h2d (c p) (card_image_inter_le p) P X) ≤
      ((d : ℝ) ^ 2 * (n : ℝ) ^ (2 * d - 1)) * tensorDelta h2d 1 hd P X := by
    have hcard1' : (S₁.card : ℝ) ≤ (d : ℝ) ^ 2 * (n : ℝ) ^ (2 * d - 1) := by exact_mod_cast hcard1
    calc ∑ p ∈ S₁, tensorDelta h2d (c p) (card_image_inter_le p) P X
        = ∑ _p ∈ S₁, tensorDelta h2d 1 hd P X := Finset.sum_congr rfl fun p hp ↦ by
          have h1 : c p = 1 := (Finset.mem_filter.mp hp).2; simp only [h1]
      _ = (S₁.card : ℝ) * tensorDelta h2d 1 hd P X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d : ℝ) ^ 2 * (n : ℝ) ^ (2 * d - 1)) * tensorDelta h2d 1 hd P X :=
          mul_le_mul_of_nonneg_right hcard1' hδ1
  have hcard2 : S₂.card ≤ d ^ 4 * n ^ (2 * d - 2) := by
    by_cases hd2 : d = 1
    · have hemp : S₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        have h2 : 2 ≤ c p := (Finset.mem_filter.mp hp).2
        have hle : c p ≤ d := card_image_inter_le p
        omega
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hge2 : 2 ≤ d := by omega
      let idx := (Finset.univ : Finset ((Fin d × Fin d) × (Fin d × Fin d))).filter
        (fun q ↦ q.2.1 ≠ q.2.2)
      have hsub : S₂ ⊆ idx.biUnion (fun q ↦
          Finset.univ.filter (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦
            p.2 q.2.1 = p.1 q.1.1 ∧ p.2 q.2.2 = p.1 q.1.2)) := by
        intro p hp
        have hc2 : 2 ≤ c p := (Finset.mem_filter.mp hp).2
        dsimp only [c] at hc2
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega :
          1 < (Finset.univ.image p.1 ∩ Finset.univ.image p.2).card)
        rw [Finset.mem_inter] at hx hy
        rcases Finset.mem_image.mp hx.1 with ⟨r₁, _, hr₁⟩
        rcases Finset.mem_image.mp hx.2 with ⟨s₁, _, hs₁⟩
        rcases Finset.mem_image.mp hy.1 with ⟨r₂, _, hr₂⟩
        rcases Finset.mem_image.mp hy.2 with ⟨s₂, _, hs₂⟩
        exact Finset.mem_biUnion.mpr ⟨((r₁, r₂), (s₁, s₂)),
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h ↦ hxy (by dsimp only at h; rw [← hs₁, ← hs₂, h])⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁.trans hr₁.symm, hs₂.trans hr₂.symm⟩⟩
      calc S₂.card ≤ (idx.biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ q ∈ idx, (Finset.univ.filter (fun p : (Fin d → Fin n) × (Fin d → Fin n) ↦
              p.2 q.2.1 = p.1 q.1.1 ∧ p.2 q.2.2 = p.1 q.1.2)).card := Finset.card_biUnion_le
        _ = ∑ _q ∈ idx, n ^ (2 * d - 2) := Finset.sum_congr rfl fun q hq ↦
              card_filter_eq_two_coords hge2 q.1.1 q.1.2 q.2.1 q.2.2 (Finset.mem_filter.mp hq).2
        _ = idx.card * n ^ (2 * d - 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ d ^ 4 * n ^ (2 * d - 2) := Nat.mul_le_mul_right _ <|
              (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fin]; ring)
  have hsum2 : (∑ p ∈ S₂, tensorDelta h2d (c p) (card_image_inter_le p) P X) ≤
      (d : ℝ) ^ 4 * (n : ℝ) ^ (2 * d - 2) := by
    have hcard2' : (S₂.card : ℝ) ≤ (d : ℝ) ^ 4 * (n : ℝ) ^ (2 * d - 2) := by exact_mod_cast hcard2
    calc ∑ p ∈ S₂, tensorDelta h2d (c p) (card_image_inter_le p) P X
        ≤ ∑ _p ∈ S₂, (1 : ℝ) := Finset.sum_le_sum fun p _ ↦
          (le_abs_self _).trans (abs_tensorDelta_le_one h2d _ _ hA1)
      _ = (S₂.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ (d : ℝ) ^ 4 * (n : ℝ) ^ (2 * d - 2) := hcard2'
  have hpow1 : (n : ℝ) ^ (2 * d) = (n : ℝ) ^ (2 * d - 1) * (n : ℝ) := by
    rw [← pow_succ]; congr 1; omega
  have hpow2 : (n : ℝ) ^ (2 * d) = (n : ℝ) ^ (2 * d - 2) * (n : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  calc (1 / (n : ℝ) ^ (2 * d)) * ((∑ p ∈ S₀, _) + ((∑ p ∈ S₁, _) + (∑ p ∈ S₂, _)))
      ≤ (1 / (n : ℝ) ^ (2 * d)) *
          ((n : ℝ) ^ (2 * d) * |tensorDelta h2d 0 (Nat.zero_le d) P X| +
            (((d : ℝ) ^ 2 * (n : ℝ) ^ (2 * d - 1)) * tensorDelta h2d 1 hd P X +
              (d : ℝ) ^ 4 * (n : ℝ) ^ (2 * d - 2))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum0 (add_le_add hsum1 hsum2)) (by positivity)
    _ = |tensorDelta h2d 0 (Nat.zero_le d) P X| +
          (d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X / (n : ℝ) + (d : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
        rw [mul_add, mul_add]
        have h1 : (1 / (n : ℝ) ^ (2 * d)) * ((n : ℝ) ^ (2 * d) *
            |tensorDelta h2d 0 (Nat.zero_le d) P X|) = |tensorDelta h2d 0 (Nat.zero_le d) P X| := by
          field_simp [pow_ne_zero (2 * d) hn_pos.ne']
        have h2 : (1 / (n : ℝ) ^ (2 * d)) * (((d : ℝ) ^ 2 * (n : ℝ) ^ (2 * d - 1)) *
            tensorDelta h2d 1 hd P X) = (d : ℝ) ^ 2 * tensorDelta h2d 1 hd P X / (n : ℝ) := by
          rw [hpow1]; field_simp [pow_ne_zero (2 * d - 1) hn_pos.ne', hn_pos.ne']
        have h3 : (1 / (n : ℝ) ^ (2 * d)) * ((d : ℝ) ^ 4 * (n : ℝ) ^ (2 * d - 2)) =
            (d : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
          rw [hpow2]; field_simp [pow_ne_zero (2 * d - 2) hn_pos.ne', hn_pos.ne']
        rw [h1, h2, h3]; ring

end RefinedTensorB

end Papers.arxiv_2205_00708
