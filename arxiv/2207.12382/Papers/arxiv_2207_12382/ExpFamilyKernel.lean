module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12382.LogLowerBound
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Polynomial-Log Lower Bounds and Exponential-Family Kernels

This module develops the order-`2n` polynomial-logarithmic lower bounds on two-horse betting
factors, the exponential-family kernel and normalization constant on `(0, 1)`, its polynomial-
exponential representation, and the sequential raw-moment parameter updates from `arXiv:2207.12382`,
proved under standard Lean axioms:

1. **Two-horse polynomial-log lower bounds**: strict positivity and the upper-branch (`b ∈ [m, 1)`)
   and lower-branch (`b ∈ (0, m]`) order-`2n` polynomial-log lower bounds on
   `b * (y / m) + (1 - b) * ((1 - y) / (1 - m))`.
2. **Exponential-family kernel, normalizer, and density**: `expFamilyKernel`, `expFamilyNorm`,
   `expFamilyPolyCoeff`, and `expFamilyDensity` on `(0, 1)`, the polynomial-exponential integral
   representation `∫_0^1 x ^ η * exp (∑_{j=0}^{2n-1} a_j x^j) dx`, integrability (`↔ -1 < η`),
   parametric continuity, and the `n = 1` lower incomplete gamma identity plus its `ρ_1 = 0`
   boundary disproof.
3. **Cumulative product lower bound and raw-moment updates**: `lbupRho`, `lbupEta`, `seqRawMoment`,
   the `t`-round cumulative product lower bound, empirical raw-moment expansions, concatenation
   additivity, and an order-`2`, two-round benchmark.

## Main declarations

* `Papers.arxiv_2207_12382.log_twoHorseGain_ge_upper_branch`,
  `Papers.arxiv_2207_12382.log_twoHorseGain_ge_lower_branch`
* `Papers.arxiv_2207_12382.expFamilyKernel`, `Papers.arxiv_2207_12382.expFamilyNorm`,
  `Papers.arxiv_2207_12382.expFamilyPolyCoeff`, `Papers.arxiv_2207_12382.expFamilyDensity`
* `Papers.arxiv_2207_12382.expFamilyKernel_eq_rpow_mul_exp_poly`,
  `Papers.arxiv_2207_12382.expFamilyNorm_eq_poly_exp_integral`
* `Papers.arxiv_2207_12382.integrableOn_expFamilyKernel_iff`,
  `Papers.arxiv_2207_12382.continuousAt_expFamilyNorm`,
  `Papers.arxiv_2207_12382.continuousOn_expFamilyNorm`,
  `Papers.arxiv_2207_12382.continuous_expFamilyNorm`
* `Papers.arxiv_2207_12382.expFamilyNorm_one_eq_lowerIncompleteGamma`,
  `Papers.arxiv_2207_12382.expFamilyNorm_one_zero_left`,
  `Papers.arxiv_2207_12382.expFamilyNorm_one_zero_ne_lowerIncompleteGamma_formula`
* `Papers.arxiv_2207_12382.lbupRho`, `Papers.arxiv_2207_12382.lbupEta`,
  `Papers.arxiv_2207_12382.seqRawMoment`,
  `Papers.arxiv_2207_12382.prod_twoHorseGain_ge_expFamilyKernel`,
  `Papers.arxiv_2207_12382.lbupEta_eq_rawMoment_sum`,
  `Papers.arxiv_2207_12382.lbupRho_eq_rawMoment_sum`,
  `Papers.arxiv_2207_12382.expFamilyKernel_two_twoRound_benchmark`

## Source correspondence (`arXiv:2207.12382`)

* `\label{lem:generalized_lower_bound}` (`main_text.tex:806–830`, `appendix.tex:219–243`) —
  `log_twoHorseGain_ge_upper_branch`, `log_twoHorseGain_ge_lower_branch`
* `\eqref{eq:normal_cont_special}` (`main_text.tex:845–847`) —
  `expFamilyNorm_one_eq_lowerIncompleteGamma`, `expFamilyNorm_one_zero_left`
* `\eqref{eq:additive}` (`main_text.tex:863–864`) — `expFamilyKernel_mul`, `expFamilyKernel_prod`
* `\label{lem:generalized_lower_bound_product}` (`main_text.tex:868–893`) —
  `prod_twoHorseGain_ge_expFamilyKernel`
* Sequential raw-moment update (`main_text.tex:896–906`) — `lbupRho_eq_rawMoment_sum`,
  `lbupEta_eq_rawMoment_sum`, `lbupRho_append`, `lbupEta_append`
* `\label{rem:tradeoff}` (`main_text.tex:1034–1037`) — `expFamilyPolyCoeff`,
  `expFamilyKernel_eq_rpow_mul_exp_poly`, `expFamilyNorm_eq_poly_exp_integral`

## Formalization Notes (`arXiv:2207.12382`)

* **`\eqref{eq:normal_cont_special}` (`main_text.tex:845–847`)**: the incomplete-gamma expression
  `Z_1(ρ_1, η) = exp(ρ_1) * ρ_1 ^ (-η - 1) * γ(η + 1, ρ_1)` requires strict positivity `0 < ρ_1`
  (and `-1 < η`, rather than `0 ≤ ρ_1`); at `ρ_1 = 0`, `γ(η + 1, 0) = 0` whereas
  `Z_1(0, η) = 1 / (η + 1) > 0` (`expFamilyNorm_one_zero_left`,
  `expFamilyNorm_one_zero_ne_lowerIncompleteGamma_formula`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_12382

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### Section 1: Polynomial-Log Lower Bound for Two-Horse Betting Factors -/

/-- Even-order remainder identity for `logRemainderRatio (2 * n)` across all `x > -1`. -/
private lemma even_pow_mul_logRemainderRatio {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (x ^ (2 * n) / (2 * n : ℝ)) * logRemainderRatio (2 * n) x =
      Real.log (1 + x) - ∑ k ∈ Finset.Ico 1 (2 * n), (-1 : ℝ) ^ (k + 1) * x ^ k / (k : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h2n : 2 * n ≠ 0 := by omega
    have hsum : ∑ k ∈ Finset.Ico 1 (2 * n), (-1 : ℝ) ^ (k + 1) * (0 : ℝ) ^ k / (k : ℝ) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
        simp [zero_pow hk0]
    simp [zero_pow h2n, hsum]
  · rw [logRemainderRatio_of_ne_zero (2 * n) hx, (even_two_mul n).neg_one_pow, one_mul]
    push_cast
    have hden : x ^ (2 * n) / (2 * (n : ℝ)) ≠ 0 :=
      div_ne_zero (pow_ne_zero _ hx) (by exact_mod_cast (by omega : 2 * n ≠ 0))
    exact mul_div_cancel₀ _ hden

/-- Strict positivity of `b * (y / m) + (1 - b) * ((1 - y) / (1 - m))` on `m ∈ (0, 1)`,
`b ∈ [m, 1)`, `0 ≤ y`. -/
theorem twoHorseGain_pos_of_mem_Ico {m b y : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ico m 1) (hy : 0 ≤ y) :
    0 < b * (y / m) + (1 - b) * ((1 - y) / (1 - m)) := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  let u : ℝ := (b - m) / (1 - m)
  let v : ℝ := 1 - y / m
  have hfactor : b * (y / m) + (1 - b) * ((1 - y) / (1 - m)) = 1 - u * v := by
    dsimp [u, v]; field_simp [hm0.ne', hm1.ne']; ring
  rw [hfactor]
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hb.1) hm1.le
  have hu1 : u < 1 := (div_lt_one hm1).mpr (by linarith [hb.2])
  have hv1 : v ≤ 1 := by dsimp [v]; linarith [div_nonneg hy hm0.le]
  rcases le_or_gt 0 v with hv0 | hv_neg
  · nlinarith [mul_le_mul_of_nonneg_left hv1 hu0]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hu0 hv_neg.le]

/-- Strict positivity of `b * (y / m) + (1 - b) * ((1 - y) / (1 - m))` on `m ∈ (0, 1)`,
`b ∈ (0, m]`, `y ≤ 1`. -/
theorem twoHorseGain_pos_of_mem_Ioc {m b y : ℝ} (hm : m ∈ Set.Ioo 0 1)
    (hb : b ∈ Set.Ioc 0 m) (hy : y ≤ 1) :
    0 < b * (y / m) + (1 - b) * ((1 - y) / (1 - m)) := by
  have hpos := twoHorseGain_pos_of_mem_Ico (m := 1 - m) (b := 1 - b) (y := 1 - y)
    ⟨by linarith [hm.2], by linarith [hm.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩
    (sub_nonneg.mpr hy)
  convert hpos using 1; ring

/-- Upper-branch order-`2n` polynomial-log lower bound on the two-horse betting factor for
`1 ≤ n`, `m ∈ (0, 1)`, `b ∈ [m, 1)`, and `0 ≤ y`. -/
theorem log_twoHorseGain_ge_upper_branch {n : ℕ} (hn : 1 ≤ n) {m b y : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ico m 1) (hy : 0 ≤ y) :
    ∑ k ∈ Finset.Icc 1 (2 * n - 1),
        (1 / (k : ℝ)) * (1 - (1 - b) / (1 - m)) ^ k *
          ((1 - y / m) ^ (2 * n) - (1 - y / m) ^ k) +
      (1 - y / m) ^ (2 * n) * Real.log ((1 - b) / (1 - m)) ≤
      Real.log (b * (y / m) + (1 - b) * ((1 - y) / (1 - m))) := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  let u : ℝ := 1 - (1 - b) / (1 - m)
  let v : ℝ := 1 - y / m
  have hu_eq : u = (b - m) / (1 - m) := by dsimp [u]; field_simp [hm1.ne']; ring
  have hu0 : 0 ≤ u := hu_eq ▸ div_nonneg (sub_nonneg.mpr hb.1) hm1.le
  have hu1 : u < 1 := by rw [hu_eq, div_lt_one hm1]; linarith [hb.2]
  have h1mu : (1 - b) / (1 - m) = 1 - u := by dsimp [u]; ring
  have hgain : b * (y / m) + (1 - b) * ((1 - y) / (1 - m)) = 1 - u * v := by
    rw [hu_eq]; dsimp [v]; field_simp [hm0.ne', hm1.ne']; ring
  change ∑ k ∈ Finset.Icc 1 (2 * n - 1), (1 / (k : ℝ)) * u ^ k * (v ^ (2 * n) - v ^ k) +
      v ^ (2 * n) * Real.log ((1 - b) / (1 - m)) ≤ _
  rw [h1mu, hgain]
  rcases eq_or_lt_of_le hu0 with hu_zero | hu_pos
  · rw [← hu_zero]
    have hsum : ∑ k ∈ Finset.Icc 1 (2 * n - 1),
        (1 / (k : ℝ)) * (0 : ℝ) ^ k * (v ^ (2 * n) - v ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [zero_pow hk0]
    rw [hsum]; simp
  · let x₀ : ℝ := -u
    let x : ℝ := -(u * v)
    have hx₀_gt : -1 < x₀ := by dsimp [x₀]; linarith
    have hx₀_le_x : x₀ ≤ x := by dsimp [x₀, x, v]; nlinarith [div_nonneg hy hm0.le]
    have hx_gt : -1 < x := hx₀_gt.trans_le hx₀_le_x
    have hmono := (strictMonoOn_logRemainderRatio (ℓ := 2 * n) (by omega)).monotoneOn
      hx₀_gt hx_gt hx₀_le_x
    have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
    have hmul := mul_le_mul_of_nonneg_left hmono
      (div_nonneg ((even_two_mul n).pow_nonneg x) h2n_pos.le)
    rw [even_pow_mul_logRemainderRatio hn x] at hmul
    have hx_pow : x ^ (2 * n) = v ^ (2 * n) * x₀ ^ (2 * n) := by
      dsimp [x, x₀]; rw [← neg_mul, mul_pow]; ring
    rw [hx_pow, mul_div_assoc, mul_assoc, even_pow_mul_logRemainderRatio hn x₀] at hmul
    have hIcc : Finset.Icc 1 (2 * n - 1) = Finset.Ico 1 (2 * n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, show 1 - u * v = 1 + x by dsimp [x]; ring, show 1 - u = 1 + x₀ by dsimp [x₀]; ring]
    have hsign : ∀ (z : ℝ) (k : ℕ), (-1 : ℝ) ^ (k + 1) * (-z) ^ k = -(z ^ k) := fun z k ↦ by
      calc (-1 : ℝ) ^ (k + 1) * (-z) ^ k
          = ((-1 : ℝ) ^ (2 * k) * (-1 : ℝ)) * z ^ k := by
            rw [← neg_one_mul z, mul_pow, ← mul_assoc, ← pow_add]; ring_nf
        _ = -(z ^ k) := by rw [(even_two_mul k).neg_one_pow]; ring
    have halg :
        ∑ k ∈ Finset.Ico 1 (2 * n), (1 / (k : ℝ)) * u ^ k * (v ^ (2 * n) - v ^ k) +
            v ^ (2 * n) * Real.log (1 + x₀) =
          ∑ k ∈ Finset.Ico 1 (2 * n), (-1 : ℝ) ^ (k + 1) * x ^ k / (k : ℝ) +
            v ^ (2 * n) * (Real.log (1 + x₀) -
              ∑ k ∈ Finset.Ico 1 (2 * n), (-1 : ℝ) ^ (k + 1) * x₀ ^ k / (k : ℝ)) := by
      dsimp [x, x₀]; simp_rw [hsign, mul_pow]; rw [mul_sub, Finset.mul_sum]
      have hcomb : ∑ k ∈ Finset.Ico 1 (2 * n), (1 / (k : ℝ)) * u ^ k * (v ^ (2 * n) - v ^ k) =
          ∑ k ∈ Finset.Ico 1 (2 * n), -(u ^ k * v ^ k) / (k : ℝ) -
            ∑ k ∈ Finset.Ico 1 (2 * n), v ^ (2 * n) * (-(u ^ k) / (k : ℝ)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hcomb]; ring
    linarith

/-- Lower-branch order-`2n` polynomial-log lower bound on the two-horse betting factor for
`1 ≤ n`, `m ∈ (0, 1)`, `b ∈ (0, m]`, and `y ≤ 1`. -/
theorem log_twoHorseGain_ge_lower_branch {n : ℕ} (hn : 1 ≤ n) {m b y : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioc 0 m) (hy : y ≤ 1) :
    ∑ k ∈ Finset.Icc 1 (2 * n - 1),
        (1 / (k : ℝ)) * (1 - b / m) ^ k *
          ((1 - (1 - y) / (1 - m)) ^ (2 * n) - (1 - (1 - y) / (1 - m)) ^ k) +
      (1 - (1 - y) / (1 - m)) ^ (2 * n) * Real.log (b / m) ≤
      Real.log (b * (y / m) + (1 - b) * ((1 - y) / (1 - m))) := by
  have hupper := log_twoHorseGain_ge_upper_branch hn (m := 1 - m) (b := 1 - b) (y := 1 - y)
    ⟨by linarith [hm.2], by linarith [hm.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩
    (sub_nonneg.mpr hy)
  rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel, add_comm ((1 - b) * _)] at hupper
  exact hupper

/-! ### Section 2: Exponential-Family Kernel, Normalizer, and Density -/

/-- Unnormalized exponential-family kernel on `(0, 1)` of order `n`:
`φ_n(x; ρ, η) = x ^ η * exp (∑_{k : Fin (2n - 1)} ((1 - x)^{k + 1} / (k + 1)) * ρ_k)`. -/
def expFamilyKernel (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η x : ℝ) : ℝ :=
  x ^ η * Real.exp (∑ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * ρ k)

/-- Unfolded definition of `expFamilyKernel`. -/
theorem expFamilyKernel_def (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η x : ℝ) :
    expFamilyKernel n ρ η x =
      x ^ η * Real.exp (∑ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * ρ k) := by
  rfl

/-- Strict positivity of `expFamilyKernel n ρ η x` for `0 < x`. -/
theorem expFamilyKernel_pos {n : ℕ} (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < expFamilyKernel n ρ η x := by
  exact mul_pos (Real.rpow_pos_of_pos hx η) (Real.exp_pos _)

/-- Nonnegativity of `expFamilyKernel n ρ η x` for `0 ≤ x`. -/
theorem expFamilyKernel_nonneg {n : ℕ} (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ expFamilyKernel n ρ η x := by
  exact mul_nonneg (Real.rpow_nonneg hx η) (Real.exp_pos _).le

/-- Logarithm of `expFamilyKernel` for `0 < x`. -/
theorem log_expFamilyKernel {n : ℕ} (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) {x : ℝ} (hx : 0 < x) :
    Real.log (expFamilyKernel n ρ η x) =
      ∑ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * ρ k + η * Real.log x := by
  rw [expFamilyKernel_def, Real.log_mul (Real.rpow_pos_of_pos hx η).ne' (Real.exp_pos _).ne',
    Real.log_rpow hx, Real.log_exp, add_comm]

@[simp, grind =] theorem expFamilyKernel_one (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) :
    expFamilyKernel n ρ η 1 = 1 := by simp [expFamilyKernel]

@[simp, grind =] theorem expFamilyKernel_zero_zero (n : ℕ) (x : ℝ) :
    expFamilyKernel n 0 0 x = 1 := by simp [expFamilyKernel]

/-- Multiplicative parameter additivity of `expFamilyKernel` for `0 < x`. -/
theorem expFamilyKernel_mul (n : ℕ) (ρ₁ ρ₂ : Fin (2 * n - 1) → ℝ) (η₁ η₂ : ℝ) {x : ℝ}
    (hx : 0 < x) :
    expFamilyKernel n ρ₁ η₁ x * expFamilyKernel n ρ₂ η₂ x =
      expFamilyKernel n (ρ₁ + ρ₂) (η₁ + η₂) x := by
  simp only [expFamilyKernel_def, Pi.add_apply]; rw [Real.rpow_add hx]
  have hsum : ∑ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * (ρ₁ k + ρ₂ k) =
      (∑ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * ρ₁ k) +
        ∑ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * ρ₂ k := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ mul_add _ _ _
  rw [hsum, Real.exp_add]; ring

/-- Finite-product parameter additivity of `expFamilyKernel` for `0 < x`. -/
theorem expFamilyKernel_prod {ι : Type*} (s : Finset ι) (n : ℕ)
    (ρ : ι → Fin (2 * n - 1) → ℝ) (η : ι → ℝ) {x : ℝ} (hx : 0 < x) :
    ∏ i ∈ s, expFamilyKernel n (ρ i) (η i) x =
      expFamilyKernel n (fun k ↦ ∑ i ∈ s, ρ i k) (∑ i ∈ s, η i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun _ : Fin (2 * n - 1) ↦ (0 : ℝ)) = 0 := rfl
    simp [h0]
  | insert i s his ih =>
    rw [Finset.prod_insert his, ih, expFamilyKernel_mul _ _ _ _ _ hx, Finset.sum_insert his]
    congr 1; ext k; simp [Finset.sum_insert his]

/-- Normalization constant `Z_n(ρ, η) = ∫ x in (0, 1), expFamilyKernel n ρ η x`. -/
def expFamilyNorm (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) : ℝ :=
  ∫ x in Set.Ioo (0 : ℝ) 1, expFamilyKernel n ρ η x

/-- Unfolded definition of `expFamilyNorm`. -/
theorem expFamilyNorm_def (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) :
    expFamilyNorm n ρ η = ∫ x in Set.Ioo (0 : ℝ) 1, expFamilyKernel n ρ η x := by rfl

/-- Interval-integral representation of `expFamilyNorm`. -/
theorem expFamilyNorm_eq_intervalIntegral (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) :
    expFamilyNorm n ρ η = ∫ x in (0 : ℝ)..1, expFamilyKernel n ρ η x := by
  rw [expFamilyNorm_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Polynomial-exponential coefficient `a_j` (`0 ≤ j < 2n`) of the exponent in `expFamilyKernel`:
`a_j = (-1) ^ j * ∑_{k : Fin (2n - 1)} C(k + 1, j) / (k + 1) * ρ_k`. -/
def expFamilyPolyCoeff (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (j : Fin (2 * n)) : ℝ :=
  (-1 : ℝ) ^ j.val *
    ∑ k : Fin (2 * n - 1), ((k.val + 1).choose j.val : ℝ) / (k.val + 1 : ℝ) * ρ k

/-- Unapplied characterization of `expFamilyPolyCoeff`. -/
theorem expFamilyPolyCoeff_def (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) :
    expFamilyPolyCoeff n ρ = fun j ↦
      (-1 : ℝ) ^ j.val *
        ∑ k : Fin (2 * n - 1), ((k.val + 1).choose j.val : ℝ) / (k.val + 1 : ℝ) * ρ k := by rfl

@[simp, grind =] theorem expFamilyPolyCoeff_apply (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ)
    (j : Fin (2 * n)) :
    expFamilyPolyCoeff n ρ j =
      (-1 : ℝ) ^ j.val *
        ∑ k : Fin (2 * n - 1), ((k.val + 1).choose j.val : ℝ) / (k.val + 1 : ℝ) * ρ k := by rfl

@[simp, grind =] theorem expFamilyPolyCoeff_zero (n : ℕ) : expFamilyPolyCoeff n 0 = 0 := by
  ext j; simp

/-- Polynomial-exponential representation of `expFamilyKernel` via `expFamilyPolyCoeff`. -/
theorem expFamilyKernel_eq_rpow_mul_exp_poly (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η x : ℝ) :
    expFamilyKernel n ρ η x =
      x ^ η * Real.exp (∑ j : Fin (2 * n), expFamilyPolyCoeff n ρ j * x ^ j.val) := by
  rw [expFamilyKernel_def]; congr 2
  have hpow : ∀ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) =
      ∑ j : Fin (2 * n), (-1 : ℝ) ^ j.val * ((k.val + 1).choose j.val : ℝ) * x ^ j.val := by
    intro k
    have hbin := add_pow (-x) 1 (k.val + 1)
    rw [show -x + 1 = 1 - x by ring] at hbin
    rw [hbin, Fin.sum_univ_eq_sum_range
      (fun i ↦ (-1 : ℝ) ^ i * ((k.val + 1).choose i : ℝ) * x ^ i) (2 * n)]
    have hsub : Finset.range (k.val + 1 + 1) ⊆ Finset.range (2 * n) :=
      Finset.range_mono (by omega)
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Finset.sum_subset hsub fun i _ hi ↦ ?_)
    · rw [show (-x) ^ i = (-1 : ℝ) ^ i * x ^ i by rw [← neg_one_mul x, mul_pow], one_pow]; ring
    · have hlt : k.val + 1 < i := by simp only [Finset.mem_range] at hi; omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  have hterm : ∀ k : Fin (2 * n - 1),
      (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * ρ k =
        ∑ j : Fin (2 * n),
          (-1 : ℝ) ^ j.val * (((k.val + 1).choose j.val : ℝ) / (k.val + 1 : ℝ) * ρ k) *
            x ^ j.val := fun k ↦ by
    rw [hpow k, Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [expFamilyPolyCoeff_apply, Finset.mul_sum, Finset.sum_mul]

/-- Polynomial-exponential integral representation of `expFamilyNorm`. -/
theorem expFamilyNorm_eq_poly_exp_integral (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) :
    expFamilyNorm n ρ η =
      ∫ x in Set.Ioo (0 : ℝ) 1,
        x ^ η * Real.exp (∑ j : Fin (2 * n), expFamilyPolyCoeff n ρ j * x ^ j.val) := by
  simp_rw [expFamilyNorm_def, expFamilyKernel_eq_rpow_mul_exp_poly]

/-- Exact integrability criterion `IntegrableOn (expFamilyKernel n ρ η) (Ioo 0 1) ↔ -1 < η`. -/
@[simp, grind =] theorem integrableOn_expFamilyKernel_iff (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ)
    (η : ℝ) :
    IntegrableOn (expFamilyKernel n ρ η) (Set.Ioo (0 : ℝ) 1) volume ↔ -1 < η := by
  let G : ℝ → ℝ := fun x ↦
    Real.exp (∑ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * ρ k)
  have hG : Continuous G := by dsimp [G]; fun_prop
  have hG_inv : Continuous (fun x : ℝ ↦ (G x)⁻¹) := hG.inv₀ fun _ ↦ (Real.exp_pos _).ne'
  refine ⟨fun hint ↦ ?_, fun hη ↦ ?_⟩
  · have h_ivl : IntervalIntegrable (expFamilyKernel n ρ η) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint
    have hprod : IntegrableOn (fun x : ℝ ↦ expFamilyKernel n ρ η x * (G x)⁻¹)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (h_ivl.mul_continuousOn hG_inv.continuousOn)
    have h_rpow : IntegrableOn (fun x : ℝ ↦ x ^ η) (Set.Ioo (0 : ℝ) 1) volume :=
      hprod.congr_fun (fun x _ ↦ mul_inv_cancel_right₀ (Real.exp_pos _).ne' (x ^ η))
        measurableSet_Ioo
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h_rpow
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      ((intervalIntegral.intervalIntegrable_rpow' hη).mul_continuousOn hG.continuousOn)

/-- Interval integrability of `expFamilyKernel` on `0..1` for `-1 < η`. -/
theorem intervalIntegrable_expFamilyKernel {n : ℕ} (ρ : Fin (2 * n - 1) → ℝ) {η : ℝ}
    (hη : -1 < η) : IntervalIntegrable (expFamilyKernel n ρ η) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    ((integrableOn_expFamilyKernel_iff n ρ η).mpr hη)

/-- Strict positivity of `expFamilyNorm n ρ η` when `-1 < η`. -/
theorem expFamilyNorm_pos {n : ℕ} (ρ : Fin (2 * n - 1) → ℝ) {η : ℝ} (hη : -1 < η) :
    0 < expFamilyNorm n ρ η := by
  rw [expFamilyNorm_def]
  have hint := (integrableOn_expFamilyKernel_iff n ρ η).mpr hη
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] expFamilyKernel n ρ η := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact expFamilyKernel_nonneg ρ η hx.1.le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsupp : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (expFamilyKernel n ρ η) ∩ Set.Ioo (0 : ℝ) 1 :=
    fun x hx ↦ ⟨(expFamilyKernel_pos ρ η hx.1).ne', hx⟩
  have hvol : (0 : ENNReal) < volume (Set.Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
  exact hvol.trans_le (measure_mono hsupp)

/-- Nonnegativity of `expFamilyNorm n ρ η` for all parameters `ρ` and `η`. -/
theorem expFamilyNorm_nonneg (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) :
    0 ≤ expFamilyNorm n ρ η := by
  exact setIntegral_nonneg measurableSet_Ioo fun _ hx ↦ expFamilyKernel_nonneg ρ η hx.1.le

@[simp, grind =] theorem expFamilyNorm_zero_zero (n : ℕ) : expFamilyNorm n 0 0 = 1 := by
  rw [expFamilyNorm_eq_intervalIntegral]; simp

/-- Joint continuity of `(ρ, η) ↦ expFamilyNorm n ρ η` at any `(ρ₀, η₀)` with `-1 < η₀`. -/
theorem continuousAt_expFamilyNorm (n : ℕ) {p₀ : (Fin (2 * n - 1) → ℝ) × ℝ} (hη₀ : -1 < p₀.2) :
    ContinuousAt (fun p : (Fin (2 * n - 1) → ℝ) × ℝ ↦ expFamilyNorm n p.1 p.2) p₀ := by
  let η_min : ℝ := (p₀.2 - 1) / 2
  have hη_min_gt : -1 < η_min := by dsimp [η_min]; linarith
  let R : ℝ := ‖p₀.1‖ + 1
  let M : ℝ := Real.exp (((2 * n - 1 : ℕ) : ℝ) * R)
  have hU_open : IsOpen {p : (Fin (2 * n - 1) → ℝ) × ℝ | ‖p.1‖ < R ∧ η_min < p.2} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
  have hU_nhds : {p : (Fin (2 * n - 1) → ℝ) × ℝ | ‖p.1‖ < R ∧ η_min < p.2} ∈ 𝓝 p₀ :=
    hU_open.mem_nhds ⟨by dsimp [R]; linarith, by dsimp [η_min]; linarith⟩
  refine MeasureTheory.continuousAt_of_dominated (bound := fun x ↦ x ^ η_min * M) ?_ ?_ ?_ ?_
  · filter_upwards [hU_nhds] with p hp
    exact ((integrableOn_expFamilyKernel_iff n p.1 p.2).mpr
      (hη_min_gt.trans hp.2)).aestronglyMeasurable
  · filter_upwards [hU_nhds] with p hp
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [Real.norm_of_nonneg (expFamilyKernel_nonneg p.1 p.2 hx.1.le), expFamilyKernel_def]
    have hx_pow : x ^ p.2 ≤ x ^ η_min := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hp.2.le
    have hexp_le :
        Real.exp (∑ k : Fin (2 * n - 1), (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) * p.1 k) ≤ M := by
      dsimp only [M]
      have hcard : ∑ _k : Fin (2 * n - 1), R = ((2 * n - 1 : ℕ) : ℝ) * R := by simp
      refine Real.exp_le_exp.mpr ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq hcard)
      have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
      have hcoeff_nn : 0 ≤ (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) :=
        div_nonneg (pow_nonneg h1x_nn _) (by positivity)
      have hcoeff_le : (1 - x) ^ (k.val + 1) / (k.val + 1 : ℝ) ≤ 1 :=
        (div_le_one (by positivity)).mpr ((pow_le_one₀ h1x_nn (by linarith [hx.1])).trans
          (by exact_mod_cast Nat.succ_pos k.val))
      have hpk_le : p.1 k ≤ R := (le_abs_self _).trans ((norm_le_pi_norm p.1 k).trans hp.1.le)
      rcases le_or_gt 0 (p.1 k) with hpk0 | hpk_neg
      · exact (mul_le_mul hcoeff_le hpk_le hpk0 zero_le_one).trans_eq (one_mul R)
      · linarith [mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hpk_neg.le,
          show (0 : ℝ) < R by dsimp [R]; positivity]
    exact mul_le_mul hx_pow hexp_le (Real.exp_pos _).le (Real.rpow_nonneg hx.1.le _)
  · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hη_min_gt).mul_const M
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine Continuous.continuousAt ?_
    simp only [expFamilyKernel_def]
    exact ((Real.continuous_const_rpow hx.1.ne').comp continuous_snd).mul (by fun_prop)

/-- Parametric `ContinuousOn` for `m ↦ expFamilyNorm n (ρ m) (η m)` when `-1 < η m` on `s`. -/
theorem continuousOn_expFamilyNorm {α : Type*} [TopologicalSpace α] {s : Set α} {n : ℕ}
    {ρ : α → Fin (2 * n - 1) → ℝ} {η : α → ℝ} (hρ : ContinuousOn ρ s) (hη : ContinuousOn η s)
    (hη_gt : ∀ m ∈ s, -1 < η m) :
    ContinuousOn (fun m ↦ expFamilyNorm n (ρ m) (η m)) s := by
  have hbase : ContinuousOn (fun p : (Fin (2 * n - 1) → ℝ) × ℝ ↦ expFamilyNorm n p.1 p.2)
      (Set.univ ×ˢ Set.Ioi (-1)) :=
    fun p hp ↦ (continuousAt_expFamilyNorm n hp.2).continuousWithinAt
  exact hbase.comp (hρ.prodMk hη) fun m hm ↦ ⟨trivial, hη_gt m hm⟩

/-- Parametric `Continuous` for `m ↦ expFamilyNorm n (ρ m) (η m)` when `-1 < η m` everywhere. -/
theorem continuous_expFamilyNorm {α : Type*} [TopologicalSpace α] {n : ℕ}
    {ρ : α → Fin (2 * n - 1) → ℝ} {η : α → ℝ} (hρ : Continuous ρ) (hη : Continuous η)
    (hη_gt : ∀ m, -1 < η m) :
    Continuous (fun m ↦ expFamilyNorm n (ρ m) (η m)) := by
  rw [← continuousOn_univ]
  exact continuousOn_expFamilyNorm hρ.continuousOn hη.continuousOn fun m _ ↦ hη_gt m

/-- Normalized exponential-family density `p_n(x; ρ, η) = expFamilyKernel / expFamilyNorm`. -/
def expFamilyDensity (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η x : ℝ) : ℝ :=
  expFamilyKernel n ρ η x / expFamilyNorm n ρ η

/-- Unfolded definition of `expFamilyDensity`. -/
theorem expFamilyDensity_def (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η x : ℝ) :
    expFamilyDensity n ρ η x = expFamilyKernel n ρ η x / expFamilyNorm n ρ η := by rfl

/-- Strict positivity of `expFamilyDensity n ρ η x` for `-1 < η` and `0 < x`. -/
theorem expFamilyDensity_pos {n : ℕ} (ρ : Fin (2 * n - 1) → ℝ) {η x : ℝ} (hη : -1 < η)
    (hx : 0 < x) : 0 < expFamilyDensity n ρ η x := by
  exact div_pos (expFamilyKernel_pos ρ η hx) (expFamilyNorm_pos ρ hη)

/-- Nonnegativity of `expFamilyDensity n ρ η x` for `0 ≤ x`. -/
theorem expFamilyDensity_nonneg (n : ℕ) (ρ : Fin (2 * n - 1) → ℝ) (η : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ expFamilyDensity n ρ η x := by
  exact div_nonneg (expFamilyKernel_nonneg ρ η hx) (expFamilyNorm_nonneg n ρ η)

/-- For `-1 < η`, `expFamilyDensity n ρ η` integrates to `1` over `(0, 1)`. -/
theorem setIntegral_expFamilyDensity_Ioo {n : ℕ} (ρ : Fin (2 * n - 1) → ℝ) {η : ℝ} (hη : -1 < η) :
    ∫ x in Set.Ioo (0 : ℝ) 1, expFamilyDensity n ρ η x = 1 := by
  simp only [expFamilyDensity_def, integral_div]; exact div_self (expFamilyNorm_pos ρ hη).ne'

/-- Interval-integral version: for `-1 < η`, `∫ x in 0..1, expFamilyDensity n ρ η x = 1`. -/
theorem integral_expFamilyDensity_zero_one {n : ℕ} (ρ : Fin (2 * n - 1) → ℝ) {η : ℝ}
    (hη : -1 < η) : ∫ x in (0 : ℝ)..1, expFamilyDensity n ρ η x = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_expFamilyDensity_Ioo ρ hη

@[simp, grind =] theorem expFamilyDensity_zero_zero (n : ℕ) (x : ℝ) :
    expFamilyDensity n 0 0 x = 1 := by simp [expFamilyDensity]

/-- Special-case formula for `n = 1` when `0 < ρ 0` and `-1 < η`:
`expFamilyNorm 1 ρ η = exp (ρ 0) * (ρ 0) ^ (-η - 1) * γ(η + 1, ρ 0)`. -/
theorem expFamilyNorm_one_eq_lowerIncompleteGamma {ρ : Fin (2 * 1 - 1) → ℝ} {η : ℝ}
    (hρ : 0 < ρ ⟨0, by omega⟩) (hη : -1 < η) :
    expFamilyNorm 1 ρ η =
      Real.exp (ρ ⟨0, by omega⟩) * (ρ ⟨0, by omega⟩) ^ (-η - 1) *
        TauCeti.lowerIncompleteGamma (η + 1) (ρ ⟨0, by omega⟩) := by
  let r : ℝ := ρ ⟨0, by omega⟩
  have hr_pos : 0 < r := hρ
  have hs_pos : 0 < η + 1 := by linarith
  rw [expFamilyNorm_eq_intervalIntegral]
  have hker : ∀ x : ℝ, expFamilyKernel 1 ρ η x = Real.exp r * (x ^ η * Real.exp (-(r * x))) := by
    intro x; rw [expFamilyKernel_def, Fin.sum_univ_one]
    have h0 : (0 : Fin (2 * 1 - 1)) = ⟨0, by omega⟩ := rfl
    simp only [CharP.cast_eq_zero, zero_add, pow_one, div_one, h0]
    rw [show (1 - x) * r = r + -(r * x) by ring, Real.exp_add]; ring
  simp_rw [hker]; rw [intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun x ↦ TauCeti.lowerIncompleteGamma (η + 1) (r * x)
  have hF_cont : Continuous F :=
    (TauCeti.continuous_lowerIncompleteGamma (η + 1)).comp (continuous_const.mul continuous_id)
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (r ^ (η + 1) * (x ^ η * Real.exp (-(r * x)))) x := fun x hx ↦ by
    refine ((TauCeti.hasDerivAt_lowerIncompleteGamma hs_pos (mul_pos hr_pos hx.1)).comp x
      ((hasDerivAt_id x).const_mul r)).congr_deriv ?_
    rw [show η + 1 - 1 = η by ring, Real.mul_rpow hr_pos.le hx.1.le, Real.rpow_add hr_pos,
      Real.rpow_one]; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ r ^ (η + 1) * (x ^ η * Real.exp (-(r * x))))
      volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' hη).mul_continuousOn (by fun_prop)).const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hF_deriv hint
    hF_cont.continuousAt.continuousWithinAt hF_cont.continuousAt.continuousWithinAt
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = TauCeti.lowerIncompleteGamma (η + 1) r := by simp [F]
  rw [hF0, hF1, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have hr_pow : r ^ (-η - 1) * r ^ (η + 1) = 1 := by
    rw [← Real.rpow_add hr_pos, show -η - 1 + (η + 1) = 0 by ring, Real.rpow_zero]
  calc Real.exp r * ∫ x in (0 : ℝ)..1, x ^ η * Real.exp (-(r * x))
      = Real.exp r * ((r ^ (-η - 1) * r ^ (η + 1)) *
          ∫ x in (0 : ℝ)..1, x ^ η * Real.exp (-(r * x))) := by rw [hr_pow, one_mul]
    _ = Real.exp r * r ^ (-η - 1) *
          (r ^ (η + 1) * ∫ x in (0 : ℝ)..1, x ^ η * Real.exp (-(r * x))) := by ring
    _ = Real.exp r * r ^ (-η - 1) * TauCeti.lowerIncompleteGamma (η + 1) r := by rw [hftc]

/-- Boundary evaluation `expFamilyNorm 1 0 η = 1 / (η + 1)` for `-1 < η`. -/
theorem expFamilyNorm_one_zero_left {η : ℝ} (hη : -1 < η) :
    expFamilyNorm 1 0 η = 1 / (η + 1) := by
  rw [expFamilyNorm_eq_intervalIntegral]
  have hker : ∀ x : ℝ, expFamilyKernel 1 0 η x = x ^ η := fun x ↦ by simp [expFamilyKernel]
  simp_rw [hker]
  rw [integral_rpow (Or.inl hη), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]

/-- At `ρ = 0`, for every `-1 < η` (including all `0 ≤ η`) and every real value `v : ℝ`, the lower
incomplete gamma factor `γ(η + 1, 0)` equals `0` whereas `expFamilyNorm 1 0 η = 1 / (η + 1) > 0`
never equals `exp 0 * v * γ(η + 1, 0)`. -/
theorem expFamilyNorm_one_zero_ne_lowerIncompleteGamma_formula {η : ℝ} (hη : -1 < η) (v : ℝ) :
    TauCeti.lowerIncompleteGamma (η + 1) 0 = 0 ∧
      expFamilyNorm 1 0 η ≠
        Real.exp 0 * v * TauCeti.lowerIncompleteGamma (η + 1) 0 := by
  have hγ : TauCeti.lowerIncompleteGamma (η + 1) 0 = 0 :=
    TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl
  refine ⟨hγ, ?_⟩
  rw [hγ, mul_zero, expFamilyNorm_one_zero_left hη]
  exact (one_div_pos.mpr (by linarith)).ne'

/-! ### Section 3: Cumulative Product Lower Bound & Sequential Raw-Moment Updates -/

/-- Cumulative parameter vector `ρ_n(y^t; m)` for the order-`n` lower-bound portfolio. -/
def lbupRho (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (m : ℝ) : Fin (2 * n - 1) → ℝ :=
  fun k ↦ ∑ i : Fin t, ((1 - y i / m) ^ (2 * n) - (1 - y i / m) ^ (k.val + 1))

/-- Unapplied characterization of `lbupRho`. -/
theorem lbupRho_def (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (m : ℝ) :
    lbupRho n y m =
      fun k ↦ ∑ i : Fin t, ((1 - y i / m) ^ (2 * n) - (1 - y i / m) ^ (k.val + 1)) := by rfl

@[simp, grind =] theorem lbupRho_apply (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (m : ℝ)
    (k : Fin (2 * n - 1)) :
    lbupRho n y m k =
      ∑ i : Fin t, ((1 - y i / m) ^ (2 * n) - (1 - y i / m) ^ (k.val + 1)) := by rfl

@[simp, grind =] theorem lbupRho_zero (n : ℕ) (y : Fin 0 → ℝ) (m : ℝ) : lbupRho n y m = 0 := by
  ext k; simp [lbupRho]

/-- Cumulative scalar parameter `η_n(y^t; m) = ∑_{i=1}^t (1 - y_i / m)^{2n}`. -/
def lbupEta (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (m : ℝ) : ℝ :=
  ∑ i : Fin t, (1 - y i / m) ^ (2 * n)

/-- Unfolded definition of `lbupEta`. -/
theorem lbupEta_def (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (m : ℝ) :
    lbupEta n y m = ∑ i : Fin t, (1 - y i / m) ^ (2 * n) := by rfl

@[simp, grind =] theorem lbupEta_zero (n : ℕ) (y : Fin 0 → ℝ) (m : ℝ) : lbupEta n y m = 0 := by
  simp [lbupEta]

/-- `lbupEta n y m` is nonnegative because every summand is an even power. -/
theorem lbupEta_nonneg (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (m : ℝ) : 0 ≤ lbupEta n y m := by
  exact Finset.sum_nonneg fun i _ ↦ (even_two_mul n).pow_nonneg (1 - y i / m)

/-- Unnormalized empirical `j`-th raw moment `s_j(y^t) = ∑_{i=1}^t y_i ^ j`. -/
def seqRawMoment {t : ℕ} (y : Fin t → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin t, (y i) ^ j

/-- Unfolded definition of `seqRawMoment`. -/
theorem seqRawMoment_def {t : ℕ} (y : Fin t → ℝ) (j : ℕ) :
    seqRawMoment y j = ∑ i : Fin t, (y i) ^ j := by rfl

@[simp, grind =] theorem seqRawMoment_zero_right {t : ℕ} (y : Fin t → ℝ) :
    seqRawMoment y 0 = (t : ℝ) := by simp [seqRawMoment]

@[simp, grind =] theorem seqRawMoment_zero_left (y : Fin 0 → ℝ) (j : ℕ) :
    seqRawMoment y j = 0 := by simp [seqRawMoment]

/-- Single-factor upper-branch bound in terms of `expFamilyKernel` for `1 ≤ n`, `m ∈ (0, 1)`,
`b ∈ [m, 1)`, and `0 ≤ y`. -/
theorem twoHorseGain_ge_expFamilyKernel_upper {n : ℕ} (hn : 1 ≤ n) {m b y : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ico m 1) (hy : 0 ≤ y) :
    expFamilyKernel n (fun k ↦ (1 - y / m) ^ (2 * n) - (1 - y / m) ^ (k.val + 1))
        ((1 - y / m) ^ (2 * n)) ((1 - b) / (1 - m)) ≤
      b * (y / m) + (1 - b) * ((1 - y) / (1 - m)) := by
  have hx_pos : 0 < (1 - b) / (1 - m) := div_pos (sub_pos.mpr hb.2) (sub_pos.mpr hm.2)
  have hgain_pos := twoHorseGain_pos_of_mem_Ico hm hb hy
  rw [← Real.exp_log (expFamilyKernel_pos _ _ hx_pos), ← Real.exp_log hgain_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [log_expFamilyKernel _ _ hx_pos]
  have hsum_eq :
      (∑ k : Fin (2 * n - 1),
          (1 - (1 - b) / (1 - m)) ^ (k.val + 1) / (k.val + 1 : ℝ) *
            ((1 - y / m) ^ (2 * n) - (1 - y / m) ^ (k.val + 1))) =
        ∑ j ∈ Finset.Icc 1 (2 * n - 1),
          (1 / (j : ℝ)) * (1 - (1 - b) / (1 - m)) ^ j *
            ((1 - y / m) ^ (2 * n) - (1 - y / m) ^ j) := by
    refine Finset.sum_bij (fun (k : Fin (2 * n - 1)) _ ↦ k.val + 1) ?_ ?_ ?_ ?_
    · intro k _; rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ h; exact Fin.ext (Nat.add_right_cancel h)
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by simp only; omega⟩
    · intro k _; push_cast; ring
  rw [hsum_eq]
  exact log_twoHorseGain_ge_upper_branch hn hm hb hy

/-- Single-factor lower-branch bound in terms of `expFamilyKernel` for `1 ≤ n`, `m ∈ (0, 1)`,
`b ∈ (0, m]`, and `y ≤ 1`. -/
theorem twoHorseGain_ge_expFamilyKernel_lower {n : ℕ} (hn : 1 ≤ n) {m b y : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioc 0 m) (hy : y ≤ 1) :
    expFamilyKernel n
        (fun k ↦ (1 - (1 - y) / (1 - m)) ^ (2 * n) - (1 - (1 - y) / (1 - m)) ^ (k.val + 1))
        ((1 - (1 - y) / (1 - m)) ^ (2 * n)) (b / m) ≤
      b * (y / m) + (1 - b) * ((1 - y) / (1 - m)) := by
  have h := twoHorseGain_ge_expFamilyKernel_upper hn (m := 1 - m) (b := 1 - b) (y := 1 - y)
    ⟨by linarith [hm.2], by linarith [hm.1]⟩ ⟨by linarith [hb.2], by linarith [hb.1]⟩
    (sub_nonneg.mpr hy)
  rw [sub_sub_cancel, sub_sub_cancel, sub_sub_cancel, add_comm] at h
  exact h

/-- Cumulative product lower bound for a constant bettor across `t` rounds: for `1 ≤ n`,
`m ∈ (0, 1)`, `b ∈ [0, 1]`, and `y i ∈ [0, 1]`, the product of two-horse betting factors exceeds
the sum of the `(m, 1)` and `(0, m]` exponential-family kernels parameterized by `lbupRho` and
`lbupEta`. -/
theorem prod_twoHorseGain_ge_expFamilyKernel {n : ℕ} (hn : 1 ≤ n) {m b : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (hb : b ∈ Set.Icc 0 1) {t : ℕ} (y : Fin t → ℝ)
    (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    (Set.Ioo m 1).indicator
        (fun b' ↦ expFamilyKernel n (lbupRho n y m) (lbupEta n y m) ((1 - b') / (1 - m))) b +
      (Set.Ioc 0 m).indicator
        (fun b' ↦
          expFamilyKernel n (lbupRho n (fun i ↦ 1 - y i) (1 - m))
            (lbupEta n (fun i ↦ 1 - y i) (1 - m)) (b' / m)) b ≤
      ∏ i : Fin t, (b * (y i / m) + (1 - b) * ((1 - y i) / (1 - m))) := by
  have hprod_nonneg : 0 ≤ ∏ i : Fin t, (b * (y i / m) + (1 - b) * ((1 - y i) / (1 - m))) :=
    Finset.prod_nonneg fun i _ ↦ add_nonneg (mul_nonneg hb.1 (div_nonneg (hy i).1 hm.1.le))
      (mul_nonneg (sub_nonneg.mpr hb.2)
        (div_nonneg (sub_nonneg.mpr (hy i).2) (sub_pos.mpr hm.2).le))
  by_cases hbm_gt : m < b
  · rw [Set.indicator_of_notMem (fun h : b ∈ Set.Ioc 0 m ↦ not_le_of_gt hbm_gt h.2), add_zero]
    rcases eq_or_lt_of_le hb.2 with rfl | hb_lt1
    · rw [Set.indicator_of_notMem fun h : (1 : ℝ) ∈ Set.Ioo m 1 ↦ lt_irrefl 1 h.2]
      exact hprod_nonneg
    · rw [Set.indicator_of_mem (⟨hbm_gt, hb_lt1⟩ : b ∈ Set.Ioo m 1)]
      have hx_pos : 0 < (1 - b) / (1 - m) := div_pos (sub_pos.mpr hb_lt1) (sub_pos.mpr hm.2)
      have hprod_ker := expFamilyKernel_prod (s := Finset.univ) n
        (fun i : Fin t ↦ fun k ↦ (1 - y i / m) ^ (2 * n) - (1 - y i / m) ^ (k.val + 1))
        (fun i : Fin t ↦ (1 - y i / m) ^ (2 * n)) hx_pos
      rw [← lbupRho_def, ← lbupEta_def] at hprod_ker; rw [← hprod_ker]
      gcongr with i
      · exact fun j _ ↦ expFamilyKernel_nonneg _ _ hx_pos.le
      · exact twoHorseGain_ge_expFamilyKernel_upper hn hm ⟨hbm_gt.le, hb_lt1⟩ (hy i).1
  · have hb_le_m : b ≤ m := not_lt.mp hbm_gt
    rw [Set.indicator_of_notMem (fun h : b ∈ Set.Ioo m 1 ↦ not_lt_of_ge hb_le_m h.1), zero_add]
    rcases eq_or_lt_of_le hb.1 with rfl | hb_pos
    · rw [Set.indicator_of_notMem fun h : (0 : ℝ) ∈ Set.Ioc 0 m ↦ lt_irrefl 0 h.1]
      exact hprod_nonneg
    · rw [Set.indicator_of_mem (⟨hb_pos, hb_le_m⟩ : b ∈ Set.Ioc 0 m)]
      have hx_pos : 0 < b / m := div_pos hb_pos hm.1
      have hprod_ker := expFamilyKernel_prod (s := Finset.univ) n
        (fun i : Fin t ↦ fun k ↦
          (1 - (1 - y i) / (1 - m)) ^ (2 * n) - (1 - (1 - y i) / (1 - m)) ^ (k.val + 1))
        (fun i : Fin t ↦ (1 - (1 - y i) / (1 - m)) ^ (2 * n)) hx_pos
      change expFamilyKernel n (lbupRho n (fun i ↦ 1 - y i) (1 - m))
          (lbupEta n (fun i ↦ 1 - y i) (1 - m)) (b / m) ≤ _
      rw [← lbupRho_def, ← lbupEta_def] at hprod_ker; rw [← hprod_ker]
      gcongr with i
      · exact fun j _ ↦ expFamilyKernel_nonneg _ _ hx_pos.le
      · exact twoHorseGain_ge_expFamilyKernel_lower hn hm ⟨hb_pos, hb_le_m⟩ (hy i).2

/-- Binomial expansion of `∑_{i : Fin t} (1 - y_i / m)^d` in terms of `seqRawMoment`. -/
private lemma sum_one_sub_div_pow_eq_rawMoment_sum {t : ℕ} (y : Fin t → ℝ) (m : ℝ) (d : ℕ) :
    ∑ i : Fin t, (1 - y i / m) ^ d =
      ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * (seqRawMoment y j / (-m) ^ j) := by
  have hexpand : ∀ i : Fin t, (1 - y i / m) ^ d =
      ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * ((y i) ^ j / (-m) ^ j) := fun i ↦ by
    have hbin := add_pow (-(y i / m)) 1 d
    rw [show -(y i / m) + 1 = 1 - y i / m by ring] at hbin; rw [hbin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(div_neg (a := y i) (b := m)).symm, div_pow, one_pow, mul_one, mul_comm]
  simp_rw [hexpand]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_div, ← seqRawMoment_def]

/-- Sequential raw-moment expansion of `lbupEta`. -/
theorem lbupEta_eq_rawMoment_sum (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (m : ℝ) :
    lbupEta n y m =
      ∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) * (seqRawMoment y j / (-m) ^ j) := by
  exact sum_one_sub_div_pow_eq_rawMoment_sum y m (2 * n)

/-- Sequential raw-moment expansion of `lbupRho`. -/
theorem lbupRho_eq_rawMoment_sum (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (m : ℝ) (k : Fin (2 * n - 1)) :
    lbupRho n y m k =
      (∑ j ∈ Finset.range (2 * n + 1), ((2 * n).choose j : ℝ) * (seqRawMoment y j / (-m) ^ j)) -
        ∑ j ∈ Finset.range (k.val + 1 + 1),
          ((k.val + 1).choose j : ℝ) * (seqRawMoment y j / (-m) ^ j) := by
  rw [lbupRho_apply, Finset.sum_sub_distrib, sum_one_sub_div_pow_eq_rawMoment_sum,
    sum_one_sub_div_pow_eq_rawMoment_sum]

/-- Concatenation additivity of `seqRawMoment` under `Fin.append`. -/
@[simp, grind =] theorem seqRawMoment_append {t₁ t₂ : ℕ} (y₁ : Fin t₁ → ℝ) (y₂ : Fin t₂ → ℝ)
    (j : ℕ) : seqRawMoment (Fin.append y₁ y₂) j = seqRawMoment y₁ j + seqRawMoment y₂ j := by
  simp only [seqRawMoment_def]; rw [Fin.sum_univ_add]; simp

/-- Concatenation additivity of `lbupRho` under `Fin.append`. -/
@[simp, grind =] theorem lbupRho_append (n : ℕ) {t₁ t₂ : ℕ} (y₁ : Fin t₁ → ℝ) (y₂ : Fin t₂ → ℝ)
    (m : ℝ) : lbupRho n (Fin.append y₁ y₂) m = lbupRho n y₁ m + lbupRho n y₂ m := by
  ext k; simp only [lbupRho_apply, Pi.add_apply]; rw [Fin.sum_univ_add]; simp

/-- Concatenation additivity of `lbupEta` under `Fin.append`. -/
@[simp, grind =] theorem lbupEta_append (n : ℕ) {t₁ t₂ : ℕ} (y₁ : Fin t₁ → ℝ) (y₂ : Fin t₂ → ℝ)
    (m : ℝ) : lbupEta n (Fin.append y₁ y₂) m = lbupEta n y₁ m + lbupEta n y₂ m := by
  simp only [lbupEta_def]; rw [Fin.sum_univ_add]; simp

/-- Non-degenerate order-`2`, two-round benchmark on `(0, 1)` at `m = 1 / 2`, `b = 3 / 4`, and
`y = (1 / 4, 3 / 4)`. -/
theorem expFamilyKernel_two_twoRound_benchmark :
    let y : Fin 2 → ℝ := fun i ↦ if i.val = 0 then 1 / 4 else 3 / 4
    0 < expFamilyNorm 2 (lbupRho 2 y (1 / 2)) (lbupEta 2 y (1 / 2)) ∧
      0 < expFamilyKernel 2 (lbupRho 2 y (1 / 2)) (lbupEta 2 y (1 / 2)) (1 / 2) ∧
      expFamilyKernel 2 (lbupRho 2 y (1 / 2)) (lbupEta 2 y (1 / 2)) (1 / 2) ≤ 15 / 16 := by
  intro y
  have hη : -1 < lbupEta 2 y (1 / 2) :=
    lt_of_lt_of_le (by norm_num) (lbupEta_nonneg 2 y (1 / 2))
  refine ⟨expFamilyNorm_pos _ hη, expFamilyKernel_pos _ _ (by norm_num), ?_⟩
  have hy : ∀ i : Fin 2, y i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [y] <;> norm_num
  have hbound := prod_twoHorseGain_ge_expFamilyKernel (n := 2) (by omega)
    (m := 1 / 2) (b := 3 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ y hy
  have hmem : (3 / 4 : ℝ) ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnot : (3 / 4 : ℝ) ∉ Set.Ioc 0 (1 / 2 : ℝ) := fun h ↦ by linarith [h.2]
  rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero,
    show (1 - (3 / 4 : ℝ)) / (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, Fin.prod_univ_two] at hbound
  have hy0 : y 0 = 1 / 4 := rfl
  have hy1 : y 1 = 3 / 4 := rfl
  rw [hy0, hy1] at hbound; linarith

end Papers.arxiv_2207_12382

end
