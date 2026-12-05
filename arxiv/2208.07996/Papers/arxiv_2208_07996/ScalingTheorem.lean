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

public import Papers.arxiv_2208_07996.ScalingCounterexample
public import Papers.arxiv_2208_07996.ShiftingMain
public import Papers.arxiv_2208_07996.IntendedDomain

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Scaling Debiasing Mean Squared Error Theorem, Disproof, and Combined Main Results

This module combines the scaling bias, fluctuation, and cross-moment asymptotic bounds into the
repaired $O(n^{-2}) + O(n^{-5/2})$ mean-squared-error difference upper bound and strict MSE
reduction theorem for scaling debiasing (including the dimension-one reduction where
$\sigma_{12} = \sigma_1 \sigma_2$), establishes the global disproof of the literal printed
scaling theorem statement, formalizes the repaired combined informal main theorem for shifting and
scaling debiasing, and verifies a simultaneous non-vacuity witness on $\mathbb{R}^2$, all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.scaling_mse_diff_bound`:
  repaired $O(n^{-2}) + O(n^{-5/2})$ MSE difference upper bound for scaling debiasing.
- `Papers.arxiv_2208_07996.main_scaling_theorem_repaired`:
  repaired scaling debiasing MSE reduction theorem with $\sigma_{12}$ and $\sigma'_3$.
- `Papers.arxiv_2208_07996.main_scaling_theorem_dim_one`:
  one-dimensional specialization recovering the scalar coefficient
  $4 \sigma_1 \sigma_2 / F(\mathbf{x}^*)$.
- `Papers.arxiv_2208_07996.disprove_literal_main_scaling`:
  global negation of the literal printed `thm:main_scaling` statement with strict `>` and
  $4 \sigma_1 \sigma_2 / F(\mathbf{x}^*)$.
- `Papers.arxiv_2208_07996.informal_main_theorem_repaired`:
  repaired simultaneous MSE reduction theorem for both shifting and scaling debiasing.
- `Papers.arxiv_2208_07996.intended_domain_witness_both_improve`:
  non-degenerate $\mathbb{R}^2$ Gaussian witness achieving strict MSE reduction for both methods.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- Informal main theorem (§1): `informal_main_theorem_repaired`.
- `\label{thm:main_scaling}`, `\label{eqn:thm_cond_scaling}` (§3):
  `main_scaling_theorem_repaired`, `main_scaling_theorem_dim_one`,
  `disprove_literal_main_scaling`.
- Putting together (§7.2.8): `scaling_mse_diff_bound`.
- `\label{sec:exp}` (§4): `intended_domain_witness_both_improve`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Scaling MSE Difference Bound and Repaired Scaling Theorem -/

private lemma rpow_one_half_sq_scaling {r : ℝ} (hr : 0 ≤ r) :
    (r ^ ((1 : ℝ) / 2)) ^ 2 = r := by
  rw [← Real.rpow_natCast (r ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hr]
  norm_num

private lemma div_pow_le_div_rpow_five_halves {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : (5 : ℝ) / 2 ≤ (k : ℝ)) :
    c / (n : ℝ) ^ k ≤ c / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [← Real.rpow_natCast (n : ℝ) k]
  exact div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hn_pos _)
    (Real.rpow_le_rpow_of_exponent_le hn1 hk)

/-- Combined $O(n^{-2}) + O(n^{-5/2})$ upper bound on the mean squared error difference between
the scaling-debiased estimator and the plug-in estimator for $n \ge 1$ and $K \ge C_K n$
($C_K > 0$):
$\mathbb{E}[(\hat{s} F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))^2] -
\mathbb{E}[(F(\bar{\mathbf{x}}) - F(\mathbf{x}^*))^2] \le
\frac{-\sigma_2^2 / 4 + \sigma_1 / C_K - \sigma_3 - \sigma_4 -
2 \sigma'_3 / F(\mathbf{x}^*) - 4 \sigma_{12} / F(\mathbf{x}^*) +
3 \sigma_1^2 / F(\mathbf{x}^*)^2}{n^2} + C n^{-5/2}$. -/
theorem scaling_mse_diff_bound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F) :
    ∃ C ≥ (0 : ℝ), ∀ (n K : ℕ), 1 ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
          (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) -
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n ≤
        (-(sigma2 F μ) ^ 2 / 4 + sigma1 F μ / C_K - sigma3 F μ - sigma4 F μ -
            2 * sigma3Prime F μ / F (xStar μ) - 4 * sigma12 F μ / F (xStar μ) +
            3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) / (n : ℝ) ^ 2 +
          C / (n : ℝ) ^ ((5 : ℝ) / 2) := by
  rcases (hasPositiveLowerBound_iff F).mp hpos with ⟨B, hB, hFB⟩
  have hFstar_ne : F (xStar μ) ≠ 0 := (hB.trans_le (hFB (xStar μ))).ne'
  obtain ⟨C1, hC1_0, h1⟩ := est_expectedScaleC_sq μ hF hμ hpos
  obtain ⟨C2, hC2_0, h2⟩ := est_scaleDelta1_sq μ hCK hF hμ hpos
  obtain ⟨C3, hC3_0, h3⟩ := est_scaleDelta2_sq μ hCK hF hμ hpos
  obtain ⟨C4, hC4_0, h4⟩ := est_expectedScaleC_scaleDelta2 μ hCK hF hμ hpos
  obtain ⟨C5, hC5_0, h5⟩ := est_scaleDelta1_scaleDelta2 μ hCK hF hμ hpos
  obtain ⟨C6, hC6_0, h6⟩ := est_expectedScaleC_Fdiff μ hF hμ hpos
  obtain ⟨C7, hC7_0, h7⟩ := est_scaleDelta2_Fdiff μ hCK hF hμ hpos
  refine ⟨C1 + C2 + C3 + 2 * C4 + 2 * C5 + 2 * C6 + 2 * C7, by positivity,
    fun n K hn hCK_le ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : 1 ≤ K :=
    Nat.succ_le_of_lt (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hCK hn_pos) hCK_le))
  rw [jointExpect_scaleDebiasedEstimate_sub_sq hn hK μ hF hμ hpos]
  have hb1 := h1 n hn
  have hb2 := h2 n K hn hCK_le
  have hb3 := (h3 n K hn hCK_le).trans
    (div_pow_le_div_rpow_five_halves hC3_0 hn (by norm_num : (5 : ℝ) / 2 ≤ ((4 : ℕ) : ℝ)))
  have hb4 := (le_abs_self _).trans ((h4 n K hn hCK_le).trans
    (div_pow_le_div_rpow_five_halves hC4_0 hn (by norm_num : (5 : ℝ) / 2 ≤ ((3 : ℕ) : ℝ))))
  have hb5 := (le_abs_self _).trans ((h5 n K hn hCK_le).trans
    (div_pow_le_div_rpow_five_halves hC5_0 hn (by norm_num : (5 : ℝ) / 2 ≤ ((3 : ℕ) : ℝ))))
  have hb6 := h6 n hn
  have hb7 := (le_abs_self _).trans (h7 n K hn hCK_le)
  have halg1 : (sigma2 F μ + 2 * sigma1 F μ / F (xStar μ)) ^ 2 / (4 * (n : ℝ) ^ 2) +
      sigma1 F μ / (C_K * (n : ℝ) ^ 2) +
      2 * ((-(sigma2 F μ) ^ 2 - 2 * sigma3 F μ - 2 * sigma4 F μ -
        4 * sigma3Prime F μ / F (xStar μ) -
        (2 * sigma1 F μ * sigma2 F μ + 8 * sigma12 F μ) / F (xStar μ) +
        4 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) / (4 * (n : ℝ) ^ 2)) =
      (-(sigma2 F μ) ^ 2 / 4 + sigma1 F μ / C_K - sigma3 F μ - sigma4 F μ -
        2 * sigma3Prime F μ / F (xStar μ) - 4 * sigma12 F μ / F (xStar μ) +
        3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2) / (n : ℝ) ^ 2 := by
    field_simp [hFstar_ne, hCK.ne', hn_pos.ne']
    ring
  have halg2 : C1 / (n : ℝ) ^ ((5 : ℝ) / 2) + C2 / (n : ℝ) ^ ((5 : ℝ) / 2) +
      C3 / (n : ℝ) ^ ((5 : ℝ) / 2) + 2 * (C4 / (n : ℝ) ^ ((5 : ℝ) / 2)) +
      2 * (C5 / (n : ℝ) ^ ((5 : ℝ) / 2)) + 2 * (C6 / (n : ℝ) ^ ((5 : ℝ) / 2)) +
      2 * (C7 / (n : ℝ) ^ ((5 : ℝ) / 2)) =
      (C1 + C2 + C3 + 2 * C4 + 2 * C5 + 2 * C6 + 2 * C7) / (n : ℝ) ^ ((5 : ℝ) / 2) := by
    ring
  linarith

/-- Repaired scaling debiasing MSE reduction theorem: assuming $F$ satisfies
`HasBoundedFourthDeriv` and `HasPositiveLowerBound`, $\mu$ satisfies
`HasFiniteMomentsAllOrders`, $C_K > 0$, and the repaired strict asymptotic variance condition
$\frac{\sigma_2^2}{4} + \sigma_3 + \sigma_4 + \frac{2 \sigma'_3}{F(\mathbf{x}^*)} +
\frac{4 \sigma_{12}}{F(\mathbf{x}^*)} - \frac{3 \sigma_1^2}{F(\mathbf{x}^*)^2} -
\frac{\sigma_1}{C_K} > 0$, there exists $N \ge 1$ such that for all $n \ge N$ and
$K \ge C_K n$, the scaling-debiased estimator has strictly smaller mean squared error than the
plug-in estimator. -/
theorem main_scaling_theorem_repaired {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F)
    (hcond : 0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
      2 * sigma3Prime F μ / F (xStar μ) + 4 * sigma12 F μ / F (xStar μ) -
      3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / C_K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
          (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n := by
  let α : ℝ := (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
    2 * sigma3Prime F μ / F (xStar μ) + 4 * sigma12 F μ / F (xStar μ) -
    3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / C_K
  have hα : 0 < α := hcond
  obtain ⟨C, _, hC⟩ := scaling_mse_diff_bound μ hCK hF hμ hpos
  obtain ⟨M, hM⟩ := exists_nat_gt ((C / α) ^ 2)
  refine ⟨max M 1, le_max_right M 1, fun n K hn hCK_le ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right M 1) hn
  have hMn : (C / α) ^ 2 < (n : ℝ) :=
    lt_of_lt_of_le hM (Nat.cast_le.mpr (le_trans (le_max_left M 1) hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow12_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hCa_lt : C / α < (n : ℝ) ^ ((1 : ℝ) / 2) := by
    by_contra hnot
    push Not at hnot
    have hsq := pow_le_pow_left₀ hrpow12_pos.le hnot 2
    rw [rpow_one_half_sq_scaling hn_pos.le] at hsq
    linarith
  have hC_lt : C < α * (n : ℝ) ^ ((1 : ℝ) / 2) :=
    ((div_lt_iff₀ hα).mp hCa_lt).trans_eq (mul_comm _ _)
  have hrpow52 : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
    congr 1
    norm_num
  have hC_div_lt : C / (n : ℝ) ^ ((5 : ℝ) / 2) < α / (n : ℝ) ^ 2 := by
    rw [hrpow52,
      div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hrpow12_pos) (sq_pos_of_pos hn_pos)]
    have hmul := mul_lt_mul_of_pos_right hC_lt (sq_pos_of_pos hn_pos)
    linarith
  have hdiff := hC n K hn1 hCK_le
  have hneg_α : -(sigma2 F μ) ^ 2 / 4 + sigma1 F μ / C_K - sigma3 F μ - sigma4 F μ -
      2 * sigma3Prime F μ / F (xStar μ) - 4 * sigma12 F μ / F (xStar μ) +
      3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 = -α := by
    dsimp [α]
    ring
  rw [hneg_α, neg_div] at hdiff
  linarith

/-- One-dimensional specialization of the scaling debiasing MSE reduction theorem: under
`HasBoundedFourthDeriv F`, when $d = 1$ we have $\sigma_{12} = \sigma_1 \sigma_2$, so the scalar
condition with coefficient $4 \sigma_1 \sigma_2 / F(\mathbf{x}^*)$ guarantees strict MSE
reduction for all sufficiently large $n$ with $K \ge C_K n$. -/
theorem main_scaling_theorem_dim_one
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin 1) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : HasBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F)
    (hcond : 0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
      2 * sigma3Prime F μ / F (xStar μ) + 4 * sigma1 F μ * sigma2 F μ / F (xStar μ) -
      3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / C_K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
          (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n := by
  rw [mul_assoc 4 (sigma1 F μ) (sigma2 F μ), ← sigma12_eq_mul_of_dim_one F μ] at hcond
  exact main_scaling_theorem_repaired μ hCK hF hμ hpos hcond

/-! ### Section 2: Disproof of the Literal Printed Scaling Theorem Statement -/

/-- Disproof of the exact literal printed scaling theorem statement (`thm:main_scaling` in v2):
replacing the matrix contraction $\sigma_{12}$ by the scalar product $\sigma_1 \sigma_2$ fails in
general dimension $d$ (already for $d = 2$ with an isotropic Rademacher measure and convex
quadratic $F$). -/
theorem disprove_literal_main_scaling :
    ¬ (∀ (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
        (F : EuclideanSpace ℝ (Fin d) → ℝ) (C_K : ℝ),
        HasBoundedFourthDeriv F → HasFiniteMomentsAllOrders μ →
        HasPositiveLowerBound F → 0 < C_K →
        0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
          2 * sigma3Prime F μ / F (xStar μ) +
          4 * sigma1 F μ * sigma2 F μ / F (xStar μ) -
          3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / C_K →
        ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
          jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
              (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
            ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n) := by
  intro h
  exact disprove_literal_main_scaling_2d (fun μ [IsProbabilityMeasure μ] F C_K ↦ h 2 μ F C_K)

/-! ### Section 3: Combined Informal Main Theorem and Intended-Domain Witness -/

/-- Repaired informal main theorem combining both shifting and scaling debiasing: under all
standing regularity, finite-moment, and positivity assumptions together with the strict shifting
and repaired strict scaling asymptotic variance inequalities for $C_K > 0$, there exists a common
threshold $N \ge 1$ such that for all $n \ge N$ and $K \ge C_K n$, both the shifting-debiased
and scaling-debiased estimators strictly reduce mean squared error relative to the plug-in
estimator. -/
theorem informal_main_theorem_repaired {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {C_K : ℝ} (hCK : 0 < C_K)
    (hF : IsConvexWithBoundedFourthDeriv F) (hμ : HasFiniteMomentsAllOrders μ)
    (hpos : HasPositiveLowerBound F)
    (hshift : 0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ - sigma1 F μ / C_K)
    (hscale : 0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
      2 * sigma3Prime F μ / F (xStar μ) + 4 * sigma12 F μ / F (xStar μ) -
      3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / C_K) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
          (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n ∧
      jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
          (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
        ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n := by
  obtain ⟨N₁, hN₁, h1⟩ :=
    main_shifting_theorem μ hμ.hasFiniteMomentsUpTo8 hF.hasBoundedFourthDeriv hCK hshift
  obtain ⟨N₂, _, h2⟩ :=
    main_scaling_theorem_repaired μ hCK hF.hasBoundedFourthDeriv hμ hpos hscale
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left N₁ N₂), fun n K hn hKn ↦ ?_⟩
  exact ⟨h1 n K ((le_max_left N₁ N₂).trans hn) hKn, h2 n K ((le_max_right N₁ N₂).trans hn) hKn⟩

/-- Non-vacuity witness on $\mathbb{R}^2$ simultaneously realizing strict mean-squared-error
reduction for both shifting and scaling debiasing: there exist a strongly convex positive quadratic
$F$, a standard Gaussian law $\mu$, and $C_K > 0$ satisfying all standing hypotheses alongside
$\sigma_1 > 0$, $\sigma_2 > 0$, and a common threshold $N \ge 1$ above which both estimators
strictly outperform the plug-in estimator whenever $K \ge C_K n$. -/
theorem intended_domain_witness_both_improve :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) (C_K : ℝ),
      IsProbabilityMeasure μ ∧
      0 < C_K ∧
      IsConvexWithBoundedFourthDeriv F ∧
      HasFiniteMomentsUpTo8 μ ∧
      HasFiniteMomentsAllOrders μ ∧
      HasPositiveLowerBound F ∧
      0 < sigma1 F μ ∧
      0 < sigma2 F μ ∧
      ∃ N : ℕ, 1 ≤ N ∧ ∀ (n K : ℕ), N ≤ n → C_K * (n : ℝ) ≤ (K : ℝ) →
        jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
            (shiftDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
          ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n ∧
        jointExpect μ (fun x (k : Fin K → Fin n → Fin n) ↦
            (scaleDebiasedEstimate F x k - F (xStar μ)) ^ 2) <
          ∫ x, (F (sampleAvg x) - F (xStar μ)) ^ 2 ∂sampleLaw μ n := by
  obtain ⟨F, μ, C_K, hprob, hCK, _, hF, hμ8, hμ, _, hpos, hσ1, hσ2, hshift, hscale, _⟩ :=
    exists_intended_domain_witness
  have : IsProbabilityMeasure μ := hprob
  exact ⟨F, μ, C_K, hprob, hCK, hF, hμ8, hμ, hpos, hσ1, hσ2,
    informal_main_theorem_repaired μ hCK hF hμ hpos hshift hscale⟩

end Papers.arxiv_2208_07996
