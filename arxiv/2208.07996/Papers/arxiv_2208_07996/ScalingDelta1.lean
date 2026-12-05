module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ScalingDelta1GSq

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Second-Moment Asymptotic Bound for the First-Order Scaling Fluctuation

This module formalizes the Taylor linearization of the leading term `scaleAlpha` in
$\delta_1^2 = \alpha + \beta$, its asymptotic bound
$\mathbb{E}[\alpha] \le \frac{\sigma_1}{C_K n^2} + C n^{-5/2}$, and the sharp second-moment
estimate $\mathbb{E}[\delta_1^2] \le \frac{\sigma_1}{C_K n^2} + C n^{-5/2}$ for the
first-order bootstrap scaling fluctuation $\delta_1$ when $K \ge C_K n$, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.est_scaleDelta1_sq`:
  upper bound $\mathbb{E}[\delta_1^2] \le \frac{\sigma_1}{C_K n^2} + C n^{-5/2}$ for all
  $n \ge 1$ and $K \ge C_K n$.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{eqn:est_delta1_2}` (§7.2.4): `est_scaleDelta1_sq`.
-/

public section

namespace Papers.arxiv_2208_07996

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

/-! ### Section 1: Asymptotic Bound for $\alpha$ -/

private lemma est_scaleDelta1_alpha {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleAlpha F μ x k) ≤
        sigma1 F μ / (C_K * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  let Fstar := F (xStar μ)
  have hFs_pos : 0 < Fstar := hB.trans_le (hFB (xStar μ))
  have hσ1_nn : 0 ≤ sigma1 F μ := sigma1_nonneg F μ (integrable_sub_xStar_mul_allOrders hμ)
  obtain ⟨C_in, hCin_0, C_rem, hCrem_0, hg_le⟩ := integral_bootstrapSingleExpect_g_sq_le μ hF hμ
  let C : ℝ := C_in / C_K + C_rem / (C_K * Fstar ^ 4)
  refine ⟨C, by dsimp [C]; positivity, fun n K hn hKn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := lt_of_lt_of_le (mul_pos hCK hn_pos) hKn
  have hK : 1 ≤ K := Nat.succ_le_of_lt (Nat.cast_pos.mp hK_pos)
  let g : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → Fin n) → ℝ := fun x k₀ ↦
    F (bootstrapMean x k₀) *
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) -
      (F (bootstrapMean x k₀)) ^ 2 *
        bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁))
  have halpha_eq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleAlpha F μ x k)) =
      fun x ↦ ((K : ℝ) * Fstar ^ 4)⁻¹ *
        bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (g x k₀) ^ 2) := by
    funext x
    have hg0 : bootstrapSingleExpect (g x) = 0 := by
      have hpt : g x = fun k₀ : Fin n → Fin n ↦
          bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ (F (bootstrapMean x k₁)) ^ 2) *
            F (bootstrapMean x k₀) -
          bootstrapSingleExpect (fun k₁ : Fin n → Fin n ↦ F (bootstrapMean x k₁)) *
            (F (bootstrapMean x k₀)) ^ 2 := by
        funext k₀; dsimp [g]; ring
      rw [hpt, bootstrapSingleExpect_sub, bootstrapSingleExpect_const_mul,
        bootstrapSingleExpect_const_mul, mul_comm (bootstrapSingleExpect _), sub_self]
    have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hmean_eq : (fun k : Fin K → Fin n → Fin n ↦
        (scalingS1 F x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
          scalingS2 F x k *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2) =
        fun k ↦ ((K : ℝ)⁻¹ * ∑ r : Fin K, g x (k r) - bootstrapSingleExpect (g x)) ^ 2 := by
      funext k
      rw [hg0, sub_zero, scalingS1_def, scalingS2_def]
      have hs : ∑ r : Fin K, g x (k r) =
          (∑ r : Fin K, F (bootstrapMean x (k r))) *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
          (∑ r : Fin K, (F (bootstrapMean x (k r))) ^ 2) *
            bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀)) := by
        dsimp [g]; simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hs]; ring
    have hpull : bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleAlpha F μ x k) =
        (Fstar ^ 4)⁻¹ * bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦
          (scalingS1 F x k *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ (F (bootstrapMean x k₀)) ^ 2) -
            scalingS2 F x k *
              bootstrapSingleExpect (fun k₀ : Fin n → Fin n ↦ F (bootstrapMean x k₀))) ^ 2) := by
      dsimp only [Fstar]
      simp_rw [scaleAlpha_def, div_eq_inv_mul, bootstrapMultiExpect_const_mul]
    rw [hpull, hmean_eq, bootstrapMultiExpect_mean_sub_expect_sq_eq hn hK (g x)]
    simp_rw [hg0, sub_zero]
    rw [← mul_assoc, ← mul_inv, mul_comm (Fstar ^ 4)]
  rw [jointExpect_def, halpha_eq, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left (hg_le n hn) (by positivity : 0 ≤ ((K : ℝ) * Fstar ^ 4)⁻¹)
  have hFs_ne : Fstar ^ 4 ≠ 0 := (pow_pos hFs_pos 4).ne'
  have hK_inv : (K : ℝ)⁻¹ ≤ (C_K * (n : ℝ))⁻¹ := inv_anti₀ (mul_pos hCK hn_pos) hKn
  have hterm1 : (K : ℝ)⁻¹ * (sigma1 F μ / (n : ℝ)) ≤ sigma1 F μ / (C_K * (n : ℝ) ^ 2) := by
    calc (K : ℝ)⁻¹ * (sigma1 F μ / (n : ℝ))
        ≤ (C_K * (n : ℝ))⁻¹ * (sigma1 F μ / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_inv (div_nonneg hσ1_nn hn_pos.le)
      _ = sigma1 F μ / (C_K * (n : ℝ) ^ 2) := by ring
  have hterm2 : (K : ℝ)⁻¹ * (C_in / (n : ℝ) ^ 2) ≤ (C_in / C_K) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have h52 : (n : ℝ) ^ ((5 : ℝ) / 2) ≤ (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (n : ℝ) 3]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    calc (K : ℝ)⁻¹ * (C_in / (n : ℝ) ^ 2)
        ≤ (C_K * (n : ℝ))⁻¹ * (C_in / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_inv (by positivity)
      _ = (C_in / C_K) / (n : ℝ) ^ 3 := by ring
      _ ≤ (C_in / C_K) / (n : ℝ) ^ ((5 : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn_pos _) h52
  have hterm3 : (K : ℝ)⁻¹ * (C_rem / Fstar ^ 4 / (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (C_rem / (C_K * Fstar ^ 4)) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    have hrpow : (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ ((5 : ℝ) / 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn_pos]
      norm_num
    calc (K : ℝ)⁻¹ * (C_rem / Fstar ^ 4 / (n : ℝ) ^ ((3 : ℝ) / 2))
        ≤ (C_K * (n : ℝ))⁻¹ * (C_rem / Fstar ^ 4 / (n : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hK_inv (by positivity)
      _ = (C_rem / (C_K * Fstar ^ 4)) / ((n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ = (C_rem / (C_K * Fstar ^ 4)) / (n : ℝ) ^ ((5 : ℝ) / 2) := by rw [hrpow]
  have hclean : ((K : ℝ) * Fstar ^ 4)⁻¹ *
      (Fstar ^ 4 * (sigma1 F μ / (n : ℝ) + C_in / (n : ℝ) ^ 2) + C_rem / (n : ℝ) ^ ((3 : ℝ) / 2)) =
      (K : ℝ)⁻¹ * (sigma1 F μ / (n : ℝ)) + (K : ℝ)⁻¹ * (C_in / (n : ℝ) ^ 2) +
        (K : ℝ)⁻¹ * (C_rem / Fstar ^ 4 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    field_simp [hFs_ne, hK_pos.ne']
  rw [hclean] at h1
  calc ((K : ℝ) * Fstar ^ 4)⁻¹ * ∫ x, bootstrapSingleExpect (fun k₀ ↦ (g x k₀) ^ 2) ∂sampleLaw μ n
      ≤ sigma1 F μ / (C_K * (n : ℝ) ^ 2) + (C_in / C_K) / (n : ℝ) ^ ((5 : ℝ) / 2) +
          (C_rem / (C_K * Fstar ^ 4)) / (n : ℝ) ^ ((5 : ℝ) / 2) :=
        h1.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ = sigma1 F μ / (C_K * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by dsimp [C]; ring

/-! ### Section 2: Main Second-Moment Bound for $\delta_1$ -/

/-- Second-moment asymptotic bound for the first-order scaling fluctuation $\delta_1$:
under `HasBoundedFourthDeriv F`, `HasFiniteMomentsAllOrders μ`, and
`HasPositiveLowerBound F`, if $K \ge C_K n$ with $C_K > 0$, then
$\mathbb{E}[\delta_1^2] \le \frac{\sigma_1}{C_K n^2} + \frac{C}{n^{5/2}}$ for all $n \ge 1$. -/
theorem est_scaleDelta1_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta1 F x k) ^ 2) ≤
        sigma1 F μ / (C_K * (n : ℝ) ^ 2) + C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  obtain ⟨C_α, hCα_0, hCα⟩ := est_scaleDelta1_alpha μ hCK hF hμ hpos
  obtain ⟨C_β, hCβ_0, hCβ⟩ := est_scaleDelta1_beta μ hCK hF hμ hpos
  refine ⟨C_α + C_β, add_nonneg hCα_0 hCβ_0, fun n K hn hKn ↦ ?_⟩
  have hsplit : jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ (scaleDelta1 F x k) ^ 2) =
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleAlpha F μ x k) +
        jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleBeta F μ x k) := by
    simp only [jointExpect_def]
    have hpt : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ (scaleDelta1 F x k) ^ 2)) =
        fun x ↦ bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleAlpha F μ x k) +
          bootstrapMultiExpect (fun k : Fin K → Fin n → Fin n ↦ scaleBeta F μ x k) := by
      funext x
      rw [← bootstrapMultiExpect_add]
      congr 1; funext k
      exact scaleDelta1_sq_eq_alpha_add_beta hn μ hpos x k
    rw [hpt]
    exact integral_add (integrable_bootstrapMultiExpect_scaleAlpha (K := K) hn μ hF hμ)
      (integrable_bootstrapMultiExpect_scaleBeta (K := K) hn μ hF hμ hpos)
  rw [hsplit]
  have hβ_le : jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleBeta F μ x k) ≤
      C_β / (n : ℝ) ^ ((5 : ℝ) / 2) :=
    (le_abs_self _).trans (hCβ n K hn hKn)
  calc jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleAlpha F μ x k) +
        jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦ scaleBeta F μ x k)
      ≤ (sigma1 F μ / (C_K * (n : ℝ) ^ 2) + C_α / (n : ℝ) ^ ((5 : ℝ) / 2)) +
          C_β / (n : ℝ) ^ ((5 : ℝ) / 2) := add_le_add (hCα n K hn hKn) hβ_le
    _ = sigma1 F μ / (C_K * (n : ℝ) ^ 2) + (C_α + C_β) / (n : ℝ) ^ ((5 : ℝ) / 2) := by ring

end Papers.arxiv_2208_07996
