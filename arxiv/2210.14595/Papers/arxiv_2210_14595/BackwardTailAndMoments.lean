module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiwen Lu, Yilin Mo, "Safe and Efficient
   Switching Mechanism Design for Uncertified Linear Controller", arXiv:2210.14595 (v1),
   https://arxiv.org/abs/2210.14595. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14595.SwitchingGapTools

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Linearly Weighted Exponential Tail Sums, Renewal Fourth Moments, and Fallback Probabilities

This module builds on `backwardRenewalNoise` (`SwitchingGapTools.lean`) to prove the $(r, M, t)$-
uniform renewal-state Gaussian tail bound (`renewal_state_tail_le_of_aux`), the $(r, M, t)$-uniform
renewal-state fourth-moment bound (`renewal_state_fourth_moment_le_of_aux`), the Markov polynomial
tail bound (`renewal_in_tail_of_fourth_moment_le`), and the fallback activation probability bound
(`measureReal_switchedInput_ne_K₁_le`).

## Main declarations

- `Papers.«arxiv-2210.14595».thm_exp_weight_linear_sum`: weighted tail bound for sums with linear
  tail prefactors $(u + 2) C_1 \exp(-C_2 b^2)$.
- `Papers.«arxiv-2210.14595».renewal_state_tail_le_of_aux`: $(r, M, t)$-free renewal-time
  sub-Gaussian tail bound $\mathbb{P}(r \in I \land a \le \|x_r\|_P)$.
- `Papers.«arxiv-2210.14595».renewal_state_fourth_moment_le_of_aux`: $(r, M, t)$-free
  renewal-time fourth-moment bound $\mathbb{E}[\mathbf{1}_{r \in I} \|x_r\|_P^4]$.
- `Papers.«arxiv-2210.14595».renewal_in_tail_of_fourth_moment_le`: Markov polynomial tail bound at
  renewal times.
- `Papers.«arxiv-2210.14595».measureReal_switchedInput_ne_K₁_le`: fallback activation probability
  bound $\mathbb{P}(u_k \neq K_1 x_k) \le t B_{\mathrm{esc}}$.

## Source correspondence

- `theory.tex` (`\label{thm:moment_prob}`,
  `\label{cor:superexponential}`): `thm_exp_weight_linear_sum`,
  `renewal_state_tail_le_of_aux`, `measureReal_switchedInput_ne_K₁_le`.
- `extension.tex` (`\label{thm:moment_prob_heavytail}`,
  `\label{cor:heavy}`): `renewal_state_fourth_moment_le_of_aux`,
  `renewal_in_tail_of_fourth_moment_le`, `measureReal_switchedInput_ne_K₁_le`.

## Formalization notes

None in the results proved here; `thm_exp_weight_linear_sum` includes the sharp factor
$\min(\rho^{-1/2} - 1, 1)^2$ valid for all $0 < \rho < 1$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2210_14595

section ExponentialLinearTailAndMoments

variable {n m : ℕ}

private lemma measureReal_biUnion_finset_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {α : Type*} (s : Finset α) (f : α → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma sum_add_two_mul_pow_le (r : ℕ) {s : ℝ} (hs_nn : 0 ≤ s) (hs_lt : s < 1) :
    ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * s ^ u ≤ 2 / (1 - s) ^ 2 := by
  have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt
  have hmul : (1 - s) * ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * s ^ u ≤ 1 + (1 - s)⁻¹ := by
    have hsplit : (1 - s) * ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * s ^ u =
        ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * s ^ u -
          ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * s ^ (u + 1) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [pow_succ]; ring
    rw [hsplit]
    cases r with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_self]
      positivity
    | succ k =>
      have h1 : ∑ u ∈ Finset.range (k + 1), ((u : ℝ) + 2) * s ^ u =
          2 + ∑ u ∈ Finset.range k, ((u : ℝ) + 3) * s ^ (u + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        push_cast; ring
      have h2 : ∑ u ∈ Finset.range (k + 1), ((u : ℝ) + 2) * s ^ (u + 1) =
          (∑ u ∈ Finset.range k, ((u : ℝ) + 2) * s ^ (u + 1)) +
            ((k : ℝ) + 2) * s ^ (k + 1) := Finset.sum_range_succ _ k
      rw [h1, h2]
      have hsub : (∑ u ∈ Finset.range k, ((u : ℝ) + 3) * s ^ (u + 1)) -
          ∑ u ∈ Finset.range k, ((u : ℝ) + 2) * s ^ (u + 1) =
          ∑ u ∈ Finset.range k, s ^ (u + 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      have hgeom_k : ∑ u ∈ Finset.range k, s ^ (u + 1) ≤ (1 - s)⁻¹ - 1 := by
        have hstep : 1 + ∑ u ∈ Finset.range k, s ^ (u + 1) = ∑ u ∈ Finset.range (k + 1), s ^ u := by
          rw [Finset.sum_range_succ', pow_zero, add_comm]
        have hsum_le : ∑ u ∈ Finset.range (k + 1), s ^ u ≤ (1 - s)⁻¹ := by
          rw [geom_sum_eq hs_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hs_nn (k + 1)]) h1ms.le
        linarith
      have htail_nn : 0 ≤ ((k : ℝ) + 2) * s ^ (k + 1) := by positivity
      linarith
  have h1_le_inv : 1 ≤ (1 - s)⁻¹ := (one_le_inv₀ h1ms).mpr (by linarith)
  have hdiv : ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * s ^ u ≤ (2 * (1 - s)⁻¹) * (1 - s)⁻¹ := by
    calc ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * s ^ u
        = (1 - s)⁻¹ * ((1 - s) * ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * s ^ u) := by
            field_simp [h1ms.ne']
      _ ≤ (1 - s)⁻¹ * (1 + (1 - s)⁻¹) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1ms.le)
      _ ≤ (1 - s)⁻¹ * ((1 - s)⁻¹ + (1 - s)⁻¹) := by gcongr
      _ = (2 * (1 - s)⁻¹) * (1 - s)⁻¹ := by ring
  exact hdiv.trans_eq (by field_simp [h1ms.ne'])

private lemma sum_linear_beta_pow_alpha_le {α β : ℝ} (hα : 1 < α) (hβ_pos : 0 < β)
    (hβ_half : β ≤ 1 / 2) (r : ℕ) :
    ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * β ^ (α ^ u) ≤ 8 * β / min (α - 1) 1 ^ 2 := by
  have hβ_lt_one : β < 1 := by linarith
  have hβ_le_one : β ≤ 1 := hβ_lt_one.le
  have hαm1_pos : 0 < α - 1 := sub_pos.mpr hα
  have hterm : ∀ u ∈ Finset.range r,
      ((u : ℝ) + 2) * β ^ (α ^ u) ≤ β * (((u : ℝ) + 2) * (β ^ (α - 1)) ^ u) := by
    intro u _
    have hbern : 1 + (u : ℝ) * (α - 1) ≤ α ^ u := by
      have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ α - 1) u
      simpa [add_sub_cancel] using h1
    have hrpow : β ^ (α ^ u) ≤ β ^ (1 + (u : ℝ) * (α - 1)) :=
      Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_le_one hbern
    have heq : β ^ (1 + (u : ℝ) * (α - 1)) = β * (β ^ (α - 1)) ^ u := by
      rw [Real.rpow_add hβ_pos 1 _, Real.rpow_one, mul_comm (u : ℝ) (α - 1),
        Real.rpow_mul hβ_pos.le, Real.rpow_natCast]
    calc ((u : ℝ) + 2) * β ^ (α ^ u)
        ≤ ((u : ℝ) + 2) * (β * (β ^ (α - 1)) ^ u) :=
          mul_le_mul_of_nonneg_left (hrpow.trans_eq heq) (by positivity)
      _ = β * (((u : ℝ) + 2) * (β ^ (α - 1)) ^ u) := by ring
  have hgeom_r_lt : β ^ (α - 1) < 1 := Real.rpow_lt_one hβ_pos.le hβ_lt_one hαm1_pos
  have hgeom_r_nn : 0 ≤ β ^ (α - 1) := Real.rpow_nonneg hβ_pos.le _
  have hdenom : min (α - 1) 1 / 2 ≤ 1 - β ^ (α - 1) := by
    rcases le_or_gt 2 α with hα2 | hα2
    · rw [min_eq_right (by linarith)]
      have hpow1 : β ^ (α - 1) ≤ β :=
        (Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_le_one (by linarith)).trans_eq (Real.rpow_one β)
      linarith
    · rw [min_eq_left (by linarith)]
      have hr0 : 0 ≤ α - 1 := hαm1_pos.le
      have hr1 : 0 ≤ 1 - (α - 1) := by linarith
      have hamgm := Real.geom_mean_le_arith_mean2_weighted hr0 hr1 hβ_pos.le zero_le_one
        (add_sub_cancel (α - 1) 1)
      rw [Real.one_rpow, mul_one, mul_one] at hamgm
      have h1mb : 1 / 2 ≤ 1 - β := by linarith
      calc (α - 1) / 2
          = (α - 1) * (1 / 2) := by ring
        _ ≤ (α - 1) * (1 - β) := mul_le_mul_of_nonneg_left h1mb hr0
        _ = 1 - ((α - 1) * β + (1 - (α - 1))) := by ring
        _ ≤ 1 - β ^ (α - 1) := sub_le_sub_left hamgm 1
  have hmin_pos : 0 < min (α - 1) 1 := lt_min hαm1_pos zero_lt_one
  have hdenom_pos : 0 < min (α - 1) 1 / 2 := half_pos hmin_pos
  have hinv_le : (1 - β ^ (α - 1))⁻¹ ^ 2 ≤ (min (α - 1) 1 / 2)⁻¹ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr (sub_pos.mpr hgeom_r_lt).le) (inv_anti₀ hdenom_pos hdenom) 2
  calc ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * β ^ (α ^ u)
      ≤ ∑ u ∈ Finset.range r, β * (((u : ℝ) + 2) * (β ^ (α - 1)) ^ u) := Finset.sum_le_sum hterm
    _ = β * ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * (β ^ (α - 1)) ^ u := (Finset.mul_sum _ _ _).symm
    _ ≤ β * (2 / (1 - β ^ (α - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_add_two_mul_pow_le r hgeom_r_nn hgeom_r_lt) hβ_pos.le
    _ = β * (2 * (1 - β ^ (α - 1))⁻¹ ^ 2) := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ β * (2 * (min (α - 1) 1 / 2)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le zero_le_two) hβ_pos.le
    _ = 8 * β / min (α - 1) 1 ^ 2 := by field_simp; ring

/-- Exponentially weighted sum tail bound when each summand satisfies
$\mathbb{P}(Y_u \ge b) \le (u + 2) C_1 \exp(-C_2 b^2)$. -/
theorem thm_exp_weight_linear_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ) (C₁ C₂ ϱ : ℝ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hϱ : 0 < ϱ ∧ ϱ < 1)
    (hY_tail : ∀ u : ℕ, ∀ b : ℝ, 0 < b →
      μ.real {ω | b ≤ Y u ω} ≤ ((u : ℝ) + 2) * C₁ * Real.exp (-C₂ * b ^ 2))
    (r : ℕ) (a : ℝ) (ha : 2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - ϱ ^ (1 / 2 : ℝ))⁻¹ ≤ a) :
    μ.real {ω | a ≤ ∑ u ∈ Finset.range r, ϱ ^ u * Y u ω} ≤
      (8 * C₁ / min (ϱ⁻¹ - 1) 1 ^ 2) *
        Real.exp (-((1 - ϱ ^ (1 / 2 : ℝ)) ^ 2 * C₂) * a ^ 2) := by
  set σ : ℝ := ϱ ^ (1 / 2 : ℝ)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hϱ.1 _
  have hσ_lt : σ < 1 := Real.rpow_lt_one hϱ.1.le hϱ.2 (by norm_num)
  have h1mσ_pos : 0 < 1 - σ := sub_pos.mpr hσ_lt
  have hσ_sq : σ ^ 2 = ϱ := by
    dsimp [σ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hϱ.1.le]
    norm_num
  have hC₂_rpow_pos : 0 < C₂ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hC₂ _
  have ha_pos : 0 < a := (by positivity : 0 < 2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - σ)⁻¹).trans_le ha
  rcases eq_or_ne r 0 with rfl | hr_ne
  · have hempty : {ω | a ≤ ∑ u ∈ Finset.range 0, ϱ ^ u * Y u ω} = ∅ := by
      ext ω; simp [not_le.mpr ha_pos]
    rw [hempty, measureReal_empty]
    positivity
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
  have hsum_weights : ∑ u ∈ Finset.range r, σ ^ u * ((1 - σ) * a) < a := by
    have hgeom : (∑ u ∈ Finset.range r, σ ^ u) * (1 - σ) = 1 - σ ^ r := by
      rw [geom_sum_eq hσ_lt.ne]
      have hne : σ - 1 ≠ 0 := by linarith
      field_simp
      ring
    calc ∑ u ∈ Finset.range r, σ ^ u * ((1 - σ) * a)
        = ((∑ u ∈ Finset.range r, σ ^ u) * (1 - σ)) * a := by rw [← Finset.sum_mul]; ring
      _ = (1 - σ ^ r) * a := by rw [hgeom]
      _ < 1 * a := mul_lt_mul_of_pos_right (by linarith [pow_pos hσ_pos r]) ha_pos
      _ = a := one_mul a
  have hsub : {ω | a ≤ ∑ u ∈ Finset.range r, ϱ ^ u * Y u ω} ⊆
      ⋃ u ∈ Finset.range r, {ω | (σ / ϱ) ^ u * (1 - σ) * a ≤ Y u ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    by_contra hall
    push Not at hall
    have hlt_sum : ∑ u ∈ Finset.range r, ϱ ^ u * Y u ω <
        ∑ u ∈ Finset.range r, σ ^ u * ((1 - σ) * a) := by
      refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hr_pos⟩ fun u hu ↦ ?_
      have hϱ_pow_pos : 0 < ϱ ^ u := pow_pos hϱ.1 u
      have hmul := mul_lt_mul_of_pos_left (hall u hu) hϱ_pow_pos
      have heq_w : ϱ ^ u * ((σ / ϱ) ^ u * (1 - σ) * a) = σ ^ u * ((1 - σ) * a) := by
        rw [div_pow, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hϱ_pow_pos.ne']
        ring
      rwa [heq_w] at hmul
    linarith
  set β : ℝ := Real.exp (-((1 - σ) ^ 2 * C₂) * a ^ 2)
  set α : ℝ := ϱ⁻¹
  have hβ_pos : 0 < β := Real.exp_pos _
  have hβ_half : β ≤ 1 / 2 := by
    have hC₂_inv : C₂ ^ (-(1 / 2 : ℝ)) * C₂ ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hC₂]; simp
    have hprod2 : 2 ≤ (1 - σ) * C₂ ^ (1 / 2 : ℝ) * a := by
      have hmul := mul_le_mul_of_nonneg_left ha
        (mul_nonneg h1mσ_pos.le (Real.rpow_nonneg hC₂.le (1 / 2 : ℝ)))
      have heq : (1 - σ) * C₂ ^ (1 / 2 : ℝ) * (2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - σ)⁻¹) = 2 := by
        calc (1 - σ) * C₂ ^ (1 / 2 : ℝ) * (2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - σ)⁻¹)
            = 2 * ((1 - σ) * (1 - σ)⁻¹) * (C₂ ^ (-(1 / 2 : ℝ)) * C₂ ^ (1 / 2 : ℝ)) := by ring
          _ = 2 := by rw [mul_inv_cancel₀ h1mσ_pos.ne', hC₂_inv]; ring
      linarith
    have hsq4 : 4 ≤ ((1 - σ) ^ 2 * C₂) * a ^ 2 := by
      have hsq := pow_le_pow_left₀ zero_le_two hprod2 2
      have hC₂_sq : (C₂ ^ (1 / 2 : ℝ)) ^ 2 = C₂ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC₂.le]; norm_num
      have heq : ((1 - σ) * C₂ ^ (1 / 2 : ℝ) * a) ^ 2 = ((1 - σ) ^ 2 * C₂) * a ^ 2 := by
        calc ((1 - σ) * C₂ ^ (1 / 2 : ℝ) * a) ^ 2
            = (1 - σ) ^ 2 * (C₂ ^ (1 / 2 : ℝ)) ^ 2 * a ^ 2 := by ring
          _ = ((1 - σ) ^ 2 * C₂) * a ^ 2 := by rw [hC₂_sq]
      linarith
    have hexp_le : β ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc β ≤ Real.exp (-1) := hexp_le
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 2⁻¹ := inv_anti₀ zero_lt_two he1
      _ = 1 / 2 := by norm_num
  have hα_gt : 1 < α := (one_lt_inv₀ hϱ.1).mpr hϱ.2
  have hratio_sq : (σ / ϱ) ^ 2 = α := by
    rw [div_pow, hσ_sq, sq]
    dsimp [α]
    field_simp [hϱ.1.ne']
  have htail_u : ∀ u ∈ Finset.range r,
      μ.real {ω | (σ / ϱ) ^ u * (1 - σ) * a ≤ Y u ω} ≤ ((u : ℝ) + 2) * C₁ * β ^ (α ^ u) := by
    intro u _
    have hb_pos : 0 < (σ / ϱ) ^ u * (1 - σ) * a :=
      mul_pos (mul_pos (pow_pos (div_pos hσ_pos hϱ.1) _) h1mσ_pos) ha_pos
    refine (hY_tail u _ hb_pos).trans_eq ?_
    congr 1
    have harg : -C₂ * ((σ / ϱ) ^ u * (1 - σ) * a) ^ 2 =
        (-((1 - σ) ^ 2 * C₂) * a ^ 2) * α ^ u := by
      calc -C₂ * ((σ / ϱ) ^ u * (1 - σ) * a) ^ 2
          = (-((1 - σ) ^ 2 * C₂) * a ^ 2) * ((σ / ϱ) ^ 2) ^ u := by ring
        _ = (-((1 - σ) ^ 2 * C₂) * a ^ 2) * α ^ u := by rw [hratio_sq]
    rw [harg, Real.exp_mul]
  have hseries := sum_linear_beta_pow_alpha_le hα_gt hβ_pos hβ_half r
  calc μ.real {ω | a ≤ ∑ u ∈ Finset.range r, ϱ ^ u * Y u ω}
      ≤ μ.real (⋃ u ∈ Finset.range r, {ω | (σ / ϱ) ^ u * (1 - σ) * a ≤ Y u ω}) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ u ∈ Finset.range r, μ.real {ω | (σ / ϱ) ^ u * (1 - σ) * a ≤ Y u ω} :=
        measureReal_biUnion_finset_le μ _ _
    _ ≤ ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * C₁ * β ^ (α ^ u) := Finset.sum_le_sum htail_u
    _ = C₁ * ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * β ^ (α ^ u) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ ≤ C₁ * (8 * β / min (α - 1) 1 ^ 2) := mul_le_mul_of_nonneg_left hseries hC₁.le
    _ = (8 * C₁ / min (ϱ⁻¹ - 1) 1 ^ 2) * β := by dsimp [α]; ring

/-- $(r, M, t)$-free renewal-time sub-Gaussian tail bound via `backwardRenewalNoise`. -/
theorem renewal_state_tail_le_of_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    {t : ℕ} (ht : 1 ≤ t)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (M : ℝ) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hw_tail : ∀ (k : ℕ) (b : ℝ), 0 < b →
      μ.real {ω | b ≤ posDefVecNorm P (w k ω)} ≤ C₁ * Real.exp (-C₂ * b ^ 2))
    (hbn_tail : ∀ (k : ℕ) (b : ℝ), 0 < b →
      μ.real {ω | b ≤ posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t)} ≤
        C₁ * Real.exp (-C₂ * b ^ 2))
    (r : ℕ) {a : ℝ} (ha : 2 * C₂ ^ (-(1 / 2 : ℝ)) * (1 - ρ ^ (1 / 4 : ℝ))⁻¹ ≤ a) :
    μ.real {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
        a ≤ posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)} ≤
      (8 * C₁ / min (ρ ^ (-(1 / 2 : ℝ)) - 1) 1 ^ 2) *
        Real.exp (-((1 - ρ ^ (1 / 4 : ℝ)) ^ 2 * C₂) * a ^ 2) := by
  set ϱ : ℝ := ρ ^ (1 / 2 : ℝ)
  have hϱ_pos : 0 < ϱ := Real.rpow_pos_of_pos hρ.1 _
  have hϱ_lt : ϱ < 1 := Real.rpow_lt_one hρ.1.le hρ.2 (by norm_num)
  have hϱ_inv : ϱ⁻¹ = ρ ^ (-(1 / 2 : ℝ)) := (Real.rpow_neg hρ.1.le _).symm
  have hϱ_half : ϱ ^ (1 / 2 : ℝ) = ρ ^ (1 / 4 : ℝ) := by
    dsimp [ϱ]
    rw [← Real.rpow_mul hρ.1.le]
    norm_num
  let Y : ℕ → Ω → ℝ := fun u ω ↦ backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω)
  have hsub : {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
        a ≤ posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)} ⊆
      {ω | a ≤ ∑ u ∈ Finset.range r, ϱ ^ u * Y u ω} := by
    intro ω ⟨⟨j, _, hr⟩, hge⟩
    exact hge.trans (switchedState_norm_le_backwardRenewalSum_of_renewal A B K₁ K₀ hP hρ.1
      hdec_K₁ ht hdec_K₀t M (fun s ↦ w s ω) hr)
  have hY_tail : ∀ u : ℕ, ∀ b : ℝ, 0 < b →
      μ.real {ω | b ≤ Y u ω} ≤ ((u : ℝ) + 2) * C₁ * Real.exp (-C₂ * b ^ 2) := by
    intro u b hb
    have hnn : 0 ≤ C₁ * Real.exp (-C₂ * b ^ 2) := by positivity
    simpa only [mul_assoc] using backwardRenewalNoise_tail_le A B K₁ K₀ P M ht hw_meas hw_indep
      hb hnn (fun k ↦ hw_tail k b hb) (fun k ↦ hbn_tail k b hb) r u
  have hlin := thm_exp_weight_linear_sum Y C₁ C₂ ϱ hC₁ hC₂ ⟨hϱ_pos, hϱ_lt⟩ hY_tail r a
    (by rwa [hϱ_half])
  rw [hϱ_inv, hϱ_half] at hlin
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans hlin

private lemma weighted_backward_sum_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : ℕ → Ω → ℝ} {ρ c₄ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hc₄ : 0 ≤ c₄) (hY_nn : ∀ u ω, 0 ≤ Y u ω) (hY_mem : ∀ u, MemLp (Y u) 4 μ)
    (hY_four : ∀ u, ∫ ω, Y u ω ^ 4 ∂μ ≤ ((u : ℝ) + 2) * c₄) (r : ℕ) :
    ∫ ω, (∑ u ∈ Finset.range r, (ρ ^ (1 / 2 : ℝ)) ^ u * Y u ω) ^ 4 ∂μ ≤
      2 * c₄ / (1 - ρ ^ (1 / 2 : ℝ)) ^ 7 := by
  set σ : ℝ := ρ ^ (1 / 2 : ℝ)
  have hσ_pos : 0 < σ := Real.rpow_pos_of_pos hρ_pos _
  have hσ_lt : σ < 1 := Real.rpow_lt_one hρ_pos.le hρ_lt (by norm_num)
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ_lt
  rcases eq_or_ne r 0 with rfl | hr_ne
  · simp only [Finset.range_zero, Finset.sum_empty, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero]
    positivity
  set S : ℝ := ∑ u ∈ Finset.range r, ((u : ℝ) + 2) * σ ^ u
  have hS_pos : 0 < S := by
    dsimp [S]
    refine Finset.sum_pos' (fun u _ ↦ by positivity)
      ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hr_ne), by norm_num⟩
  have hS_le : S ≤ 2 / (1 - σ) ^ 2 := sum_add_two_mul_pow_le r hσ_pos.le hσ_lt
  have hpt : ∀ ω, (∑ u ∈ Finset.range r, σ ^ u * Y u ω) ^ 4 ≤
      S ^ 3 * ∑ u ∈ Finset.range r, (σ ^ u / ((u : ℝ) + 2) ^ 3) * Y u ω ^ 4 := by
    intro ω
    have hw_nn : ∀ u ∈ Finset.range r, 0 ≤ (((u : ℝ) + 2) * σ ^ u) / S := fun u _ ↦ by positivity
    have hw_sum : ∑ u ∈ Finset.range r, (((u : ℝ) + 2) * σ ^ u) / S = 1 := by
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hj := ConvexOn.map_sum_le (convexOn_pow 4) hw_nn hw_sum
      (fun u _ ↦ div_nonneg (hY_nn u ω) (by positivity : (0 : ℝ) ≤ (u : ℝ) + 2))
    simp only [smul_eq_mul] at hj
    have hfactor : ∑ u ∈ Finset.range r, σ ^ u * Y u ω =
        S * ∑ u ∈ Finset.range r, ((((u : ℝ) + 2) * σ ^ u) / S) * (Y u ω / ((u : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu2 : ((u : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hS_pos.ne', hu2]
    have hfactor4 : ∑ u ∈ Finset.range r, ((((u : ℝ) + 2) * σ ^ u) / S) *
          (Y u ω / ((u : ℝ) + 2)) ^ 4 =
        S⁻¹ * ∑ u ∈ Finset.range r, (σ ^ u / ((u : ℝ) + 2) ^ 3) * Y u ω ^ 4 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hu2 : ((u : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hS_pos.ne', hu2]
    rw [hfactor, mul_pow]
    calc S ^ 4 * (∑ u ∈ Finset.range r,
          ((((u : ℝ) + 2) * σ ^ u) / S) * (Y u ω / ((u : ℝ) + 2))) ^ 4
        ≤ S ^ 4 * ∑ u ∈ Finset.range r,
            ((((u : ℝ) + 2) * σ ^ u) / S) * (Y u ω / ((u : ℝ) + 2)) ^ 4 :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ = S ^ 4 * (S⁻¹ * ∑ u ∈ Finset.range r, (σ ^ u / ((u : ℝ) + 2) ^ 3) * Y u ω ^ 4) := by
          rw [hfactor4]
      _ = S ^ 3 * ∑ u ∈ Finset.range r, (σ ^ u / ((u : ℝ) + 2) ^ 3) * Y u ω ^ 4 := by
          field_simp [hS_pos.ne']
  have hint_lhs : Integrable (fun ω ↦ (∑ u ∈ Finset.range r, σ ^ u * Y u ω) ^ 4) μ := by
    have hmem : MemLp (fun ω ↦ ∑ u ∈ Finset.range r, σ ^ u * Y u ω) 4 μ :=
      memLp_finsetSum _ fun u _ ↦ (hY_mem u).const_mul _
    have hr := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
      show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using hr
  have hint_term : ∀ u ∈ Finset.range r,
      Integrable (fun ω ↦ (σ ^ u / ((u : ℝ) + 2) ^ 3) * Y u ω ^ 4) μ := by
    intro u _
    have hr := (hY_mem u).integrable_norm_rpow (by norm_num) (by norm_num)
    have h4 : Integrable (fun ω ↦ Y u ω ^ 4) μ := by
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
        show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using hr
    exact h4.const_mul _
  have hint_rhs : Integrable (fun ω ↦
      S ^ 3 * ∑ u ∈ Finset.range r, (σ ^ u / ((u : ℝ) + 2) ^ 3) * Y u ω ^ 4) μ :=
    (integrable_finsetSum _ hint_term).const_mul _
  have hgeom : ∑ u ∈ Finset.range r, σ ^ u ≤ (1 - σ)⁻¹ := by
    rw [geom_sum_eq hσ_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hσ_pos.le r]) h1mσ.le
  calc ∫ ω, (∑ u ∈ Finset.range r, σ ^ u * Y u ω) ^ 4 ∂μ
      ≤ ∫ ω, S ^ 3 * ∑ u ∈ Finset.range r, (σ ^ u / ((u : ℝ) + 2) ^ 3) * Y u ω ^ 4 ∂μ :=
        integral_mono hint_lhs hint_rhs hpt
    _ = S ^ 3 * ∑ u ∈ Finset.range r, (σ ^ u / ((u : ℝ) + 2) ^ 3) * ∫ ω, Y u ω ^ 4 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ hint_term]
        simp_rw [integral_const_mul]
    _ ≤ S ^ 3 * ∑ u ∈ Finset.range r,
          (σ ^ u / ((u : ℝ) + 2) ^ 3) * (((u : ℝ) + 2) * c₄) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (hY_four u) (by positivity)
    _ ≤ S ^ 3 * ∑ u ∈ Finset.range r, (σ ^ u / 4) * c₄ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_) (by positivity)
        have hu_pos : (0 : ℝ) < (u : ℝ) + 2 := by positivity
        have hu2 : (4 : ℝ) ≤ ((u : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) u]
        have hstep : (σ ^ u / ((u : ℝ) + 2) ^ 3) * (((u : ℝ) + 2) * c₄) =
            (σ ^ u / ((u : ℝ) + 2) ^ 2) * c₄ := by field_simp [hu_pos.ne']
        rw [hstep]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (pow_nonneg hσ_pos.le u) (by norm_num) hu2) hc₄
    _ = S ^ 3 * (c₄ / 4) * ∑ u ∈ Finset.range r, σ ^ u := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ ≤ (2 / (1 - σ) ^ 2) ^ 3 * (c₄ / 4) * (1 - σ)⁻¹ := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS_pos.le hS_le 3) (by positivity))
          hgeom (Finset.sum_nonneg fun u _ ↦ pow_nonneg hσ_pos.le u) (by positivity)
    _ = 2 * c₄ / (1 - σ) ^ 7 := by field_simp [h1mσ.ne']; ring

/-- $(r, M, t)$-free fourth-moment bound on renewal states:
$$\mathbb{E}[\mathbf{1}_{\{r \in I\}} \|x_r\|_P^4] \le \frac{2 c_4}{(1 - \rho^{1/2})^7}.$$ -/
theorem renewal_state_fourth_moment_le_of_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hdec_K₁ : (ρ • P - (A + B * K₁)ᵀ * P * (A + B * K₁)).PosDef)
    {t : ℕ} (ht : 1 ≤ t)
    (hdec_K₀t : (ρ • P - ((A + B * K₀) ^ t)ᵀ * P * (A + B * K₀) ^ t).PosDef)
    (M : ℝ) {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_indep : iIndepFun w μ) (hw_mem4 : ∀ k, MemLp (w k) 4 μ) {c₄ : ℝ} (hc₄ : 0 ≤ c₄)
    (hw_four : ∀ k, ∫ ω, posDefVecNorm P (w k ω) ^ 4 ∂μ ≤ c₄)
    (hbn_four : ∀ k,
      ∫ ω, posDefVecNorm P (blockNoise A B K₀ (fun s ↦ w s ω) k t) ^ 4 ∂μ ≤ c₄)
    (r : ℕ) :
    ∫ ω, (if ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r then
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 else 0) ∂μ ≤
      2 * c₄ / (1 - ρ ^ (1 / 2 : ℝ)) ^ 7 := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  let Y : ℕ → Ω → ℝ := fun u ω ↦ backwardRenewalNoise A B K₁ K₀ P M t r u (fun s ↦ w s ω)
  have hY_nn : ∀ u ω, 0 ≤ Y u ω := fun u ω ↦
    backwardRenewalNoise_nonneg A B K₁ K₀ P M t r u _
  have hY_mem : ∀ u, MemLp (Y u) 4 μ := fun u ↦
    memLp_backwardRenewalNoise_four A B K₁ K₀ P M t hw_meas hw_mem4 r u
  have hY_four : ∀ u, ∫ ω, Y u ω ^ 4 ∂μ ≤ ((u : ℝ) + 2) * c₄ := fun u ↦
    backwardRenewalNoise_fourth_moment_le A B K₁ K₀ P M ht hw_meas hw_indep hw_mem4 hc₄
      hw_four hbn_four r u
  have hsum_bound := weighted_backward_sum_fourth_moment_le hρ.1 hρ.2 hc₄ hY_nn hY_mem hY_four r
  have hint_lhs : Integrable (fun ω ↦
      if ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r then
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 else 0) μ := by
    have hmeas_set : MeasurableSet {ω : Ω |
        ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r} :=
      (measurableSet_exists_renewalIndex A B K₁ K₀ M t r).preimage hw_path
    have hx4 : Integrable (fun ω ↦
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4) μ := by
      have h4 : MemLp (fun ω ↦
          posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)) 4 μ :=
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp'
          (memLp_switchedState_four A B K₁ K₀ M t hw_meas hw_mem4 r)).norm
      have hr := h4.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
        abs_of_nonneg (posDefVecNorm_nonneg P _)] using hr
    exact hx4.indicator hmeas_set |>.congr (Filter.Eventually.of_forall fun ω ↦ by
      simp [Set.indicator_apply])
  have hint_rhs : Integrable (fun ω ↦ (∑ u ∈ Finset.range r,
      (ρ ^ (1 / 2 : ℝ)) ^ u * Y u ω) ^ 4) μ := by
    have hmem : MemLp (fun ω ↦ ∑ u ∈ Finset.range r, (ρ ^ (1 / 2 : ℝ)) ^ u * Y u ω) 4 μ :=
      memLp_finsetSum _ fun u _ ↦ (hY_mem u).const_mul _
    have hr := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
      show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from fun x ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]] using hr
  have hpt : ∀ ω, (if ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r then
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 else 0) ≤
      (∑ u ∈ Finset.range r, (ρ ^ (1 / 2 : ℝ)) ^ u * Y u ω) ^ 4 := by
    intro ω
    split_ifs with hex
    · obtain ⟨j, _, hr⟩ := hex
      exact pow_le_pow_left₀ (posDefVecNorm_nonneg P _)
        (switchedState_norm_le_backwardRenewalSum_of_renewal A B K₁ K₀ hP hρ.1 hdec_K₁ ht
          hdec_K₀t M (fun s ↦ w s ω) hr) 4
    · positivity
  exact (integral_mono hint_lhs hint_rhs hpt).trans hsum_bound

/-- Markov polynomial tail bound at renewal times from a fourth-moment bound on
`1_{r ∈ I} ‖x_r‖_P^4`. -/
theorem renewal_in_tail_of_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) (t : ℕ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hw_meas : ∀ k, Measurable (w k))
    (hw_mem4 : ∀ k, MemLp (w k) 4 μ) {B_rn a : ℝ} (ha : 0 < a) (r : ℕ)
    (hrn : ∫ ω, (if ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r then
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 else 0) ∂μ ≤
      B_rn) :
    μ.real {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
        a ≤ posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)} ≤
      B_rn / a ^ 4 := by
  have hw_path : Measurable (fun ω : Ω ↦ (fun s : ℕ ↦ w s ω)) := measurable_pi_iff.mpr hw_meas
  let E : Set Ω := {ω | (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
    a ≤ posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)}
  have hnorm_p : Measurable (fun v : EuclideanSpace ℝ (Fin n) ↦ posDefVecNorm P v) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).continuous.norm.measurable
  have hE_meas : MeasurableSet E :=
    ((measurableSet_exists_renewalIndex A B K₁ K₀ M t r).preimage hw_path).inter
      (measurableSet_le measurable_const
        ((hnorm_p.comp (measurable_switchedState A B K₁ K₀ M t r)).comp hw_path))
  have hint_g : Integrable (fun ω ↦
      if ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r then
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 else 0) μ := by
    have hmeas_set : MeasurableSet {ω : Ω |
        ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r} :=
      (measurableSet_exists_renewalIndex A B K₁ K₀ M t r).preimage hw_path
    have hx4 : Integrable (fun ω ↦
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4) μ := by
      have h4 : MemLp (fun ω ↦
          posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)) 4 μ :=
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt P)).comp_memLp'
          (memLp_switchedState_four A B K₁ K₀ M t hw_meas hw_mem4 r)).norm
      have hr := h4.integrable_norm_rpow (by norm_num) (by norm_num)
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_ofNat,
        abs_of_nonneg (posDefVecNorm_nonneg P _)] using hr
    exact hx4.indicator hmeas_set |>.congr (Filter.Eventually.of_forall fun ω ↦ by
      simp [Set.indicator_apply])
  have hpt : ∀ ω, E.indicator (fun _ ↦ a ^ 4) ω ≤
      if ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r then
        posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 else 0 := by
    intro ω
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω, ite_eq_left hω.1]
      exact pow_le_pow_left₀ ha.le hω.2 4
    · rw [Set.indicator_of_notMem hω]
      split_ifs <;> positivity
  have hint_ind : ∫ ω, E.indicator (fun _ ↦ a ^ 4) ω ∂μ = a ^ 4 * μ.real E := by
    have heq : (fun ω ↦ E.indicator (fun _ ↦ a ^ 4) ω) =
        fun ω ↦ a ^ 4 * E.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω; by_cases h : ω ∈ E <;> simp [h]
    rw [heq, integral_const_mul,
      show ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real E from integral_indicator_one hE_meas]
  have hle : a ^ 4 * μ.real E ≤ B_rn := by
    calc a ^ 4 * μ.real E
        = ∫ ω, E.indicator (fun _ ↦ a ^ 4) ω ∂μ := hint_ind.symm
      _ ≤ ∫ ω, (if ∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r then
            posDefVecNorm P (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r) ^ 4 else 0) ∂μ :=
          integral_mono ((integrable_const _).indicator hE_meas) hint_g hpt
      _ ≤ B_rn := hrn
  exact (le_div_iff₀ (pow_pos ha 4)).mpr (by linarith)

/-- Fallback activation probability bound from a renewal-time escape probability bound:
$$\mathbb{P}(u_k \neq K_1 x_k) \le t B_{\mathrm{escape}}.$$
This avoids any random-index conditioning and yields the sharp factor $t$ (Theorems 3(2) &
5(2)). -/
theorem measureReal_switchedInput_ne_K₁_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K₁ K₀ : Matrix (Fin m) (Fin n) ℝ) (M : ℝ) {t : ℕ} (ht : 1 ≤ t)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {B_esc : ℝ}
    (hesc : ∀ r : ℕ, μ.real {ω |
        (∃ j ≤ r, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = r) ∧
        M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
          (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) r)‖} ≤ B_esc)
    (k : ℕ) :
    μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ≤
      (t : ℝ) * B_esc := by
  let E : ℕ → Set Ω := fun τ ↦
    {ω | (∃ j ≤ k - τ, renewalIndex A B K₁ K₀ M t (fun s ↦ w s ω) j = k - τ) ∧
      M ≤ ‖Matrix.toEuclideanLin (K₁ - K₀)
        (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) (k - τ))‖}
  have hsub : {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
      Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)} ⊆
      ⋃ τ ∈ Finset.range t, E τ := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop] at hω ⊢
    obtain ⟨τ, hτ, _, j, _, hr, hge⟩ :=
      switchedInput_ne_K₁_imp A B K₁ K₀ M ht (fun s ↦ w s ω) hω
    refine ⟨τ, Finset.mem_range.mpr hτ, ⟨j, ?_, hr⟩, hge⟩
    exact (le_renewalIndex A B K₁ K₀ M ht _ j).trans hr.le
  calc μ.real {ω | switchedInput A B K₁ K₀ M t (fun s ↦ w s ω) k ≠
        Matrix.toEuclideanLin K₁ (switchedState A B K₁ K₀ M t (fun s ↦ w s ω) k)}
      ≤ μ.real (⋃ τ ∈ Finset.range t, E τ) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ τ ∈ Finset.range t, μ.real (E τ) := measureReal_biUnion_finset_le μ _ _
    _ ≤ ∑ _τ ∈ Finset.range t, B_esc := Finset.sum_le_sum fun τ _ ↦ hesc (k - τ)
    _ = (t : ℝ) * B_esc := by simp

end ExponentialLinearTailAndMoments

end Papers.arxiv_2210_14595
