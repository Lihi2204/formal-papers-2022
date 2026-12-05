module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "A Double
   Chebyshev Series: Derivation And Evaluation", arXiv:2210.15485 (v1),
   https://arxiv.org/abs/2210.15485. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15485.SpecialFunctions

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Sharp Summability Characterization for the Double Chebyshev Series

Sharp summability characterization and non-summability counterexamples for the double Chebyshev
series of `arXiv:2210.15485v1` (*A Double Chebyshev Series: Derivation And Evaluation*, by Robert
Reynolds and Allan Stauffer; `main.tex:328, 374, 383, 419, 438, 459-534`).

For any nonzero `a : ℂ` and arbitrary `α, β : ℂ`, the double series
`∑' (n, p), T_n(α) T_p(β) / ((a π)^(n + p) (k)_{1 - n - p})` is summable in `ℂ` if and only if
`k = N + 1` for some `N : ℕ`. Whenever `k ∉ {1, 2, 3, ...}`, the reciprocal Pochhammer factor
`1 / (k)_{-n} = ∏_{j=1}^n (k - j)` grows super-exponentially along `(n + 1, 0)` while the
Chebyshev recurrence prevents `(2 ‖α‖ + 1)^n ‖T_n(α)‖` from tending to zero.

## Main results

* `Papers.«arxiv-2210.15485».not_summable_chebyDoubleSeriesTerm_of_not_nat_succ` — divergence
  (non-summability) of `chebyDoubleSeriesTerm a k α β` whenever `a ≠ 0` and `k ≠ N + 1` for all
  `N : ℕ`.
* `Papers.«arxiv-2210.15485».summable_chebyDoubleSeriesTerm_iff` — sharp characterization
  `Summable (chebyDoubleSeriesTerm a k α β) ↔ ∃ N : ℕ, k = (N : ℂ) + 1` for `a ≠ 0`.
* `Papers.«arxiv-2210.15485».chebyDoubleSeries_eq_zero_of_not_nat_succ` — vanishing of the
  `tsum` default value `chebyDoubleSeries a k α β = 0` when `a ≠ 0` and `k ∉ ℕ + 1`.
* `Papers.«arxiv-2210.15485».not_summable_chebyDoubleSeriesTerm_one_half` — non-summability at
  `a = 1 / π`, `k = 1 / 2`, `α = β = 1`.
* `Papers.«arxiv-2210.15485».not_summable_example_5_4` & `example_5_4_lhs_not_summable` —
  non-summability at the parameters of Example 5.4 (`main.tex:419`, `a = exp 4 / π`,
  `k = -1 / 2`, `α = cos (π / 2)`, `β = cos (π / 4)`).
* `Papers.«arxiv-2210.15485».not_summable_neg_sub_self_of_not_nat_succ` — non-summability of
  the Section 6 parity-difference double series along `α = β = m` (`1 ≤ m`) for `k ∉ ℤ_{≥ 1}`.
-/

public section

noncomputable section

open Complex Finset Filter
open scoped Topology BigOperators Nat

namespace Papers.arxiv_2210_15485

/-! ### Private Asymptotic and Recurrence Helpers -/

private lemma chebyDoubleSeriesTerm_succ_zero_norm (a k α β : ℂ) (n : ℕ) :
    ‖chebyDoubleSeriesTerm a k α β (n + 1, 0)‖ =
      ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ *
        ((∏ j ∈ Finset.Icc 1 n, ‖k - (j : ℂ)‖) / ‖a * (Real.pi : ℂ)‖ ^ (n + 1)) := by
  have hterm :
      chebyDoubleSeriesTerm a k α β (n + 1, 0) =
        (Polynomial.Chebyshev.T ℂ (n + 1)).eval α *
          (∏ j ∈ Finset.Icc 1 n, (k - (j : ℂ))) / (a * (Real.pi : ℂ)) ^ (n + 1) := by
    rw [chebyDoubleSeriesTerm_def, chebyshevDoubleProd_def]
    dsimp only
    rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one, add_zero,
      div_eq_mul_inv, mul_inv, ← one_div (Hypergeometric.bilateralPochhammer _ _),
      one_div_bilateralPochhammer_one_sub_eq_prod]
    push_cast
    ring
  rw [hterm, norm_div, norm_mul, norm_pow, norm_prod, mul_div_assoc]

private lemma sub_natCast_ne_zero_of_not_nat_succ {k : ℂ} (hk : ∀ N : ℕ, k ≠ (N : ℂ) + 1)
    {j : ℕ} (hj : 1 ≤ j) :
    k - (j : ℂ) ≠ 0 := by
  intro h0
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  apply hk r
  rw [sub_eq_zero] at h0
  simpa [Nat.cast_succ] using h0

private lemma prod_Icc_norm_sub_lower_bound {k : ℂ} (hk : ∀ N : ℕ, k ≠ (N : ℂ) + 1)
    {M : ℝ} (hM : 0 < M) :
    ∃ j0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, j0 ≤ n →
      c * M ^ n ≤ ∏ j ∈ Finset.Icc 1 n, ‖k - (j : ℂ)‖ := by
  obtain ⟨j0, hj0⟩ := exists_nat_ge (‖k‖ + M + 1)
  have hj0_pos : 1 ≤ j0 := by
    have h1 : (1 : ℝ) ≤ (j0 : ℝ) := by linarith [norm_nonneg k]
    exact Nat.one_le_cast.mp h1
  let P : ℕ → ℝ := fun n ↦ ∏ j ∈ Finset.Icc 1 n, ‖k - (j : ℂ)‖
  have hPj0_pos : 0 < P j0 := by
    refine Finset.prod_pos fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact norm_pos_iff.mpr (sub_natCast_ne_zero_of_not_nat_succ hk hj.1)
  have hstep : ∀ j : ℕ, j0 ≤ j → M ≤ ‖k - (j : ℂ)‖ := by
    intro j hj
    have hj_real : (j0 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    have hrev : (j : ℝ) - ‖k‖ ≤ ‖k - (j : ℂ)‖ := by
      calc (j : ℝ) - ‖k‖ = ‖(j : ℂ)‖ - ‖k‖ := by rw [Complex.norm_natCast]
        _ ≤ ‖(j : ℂ) - k‖ := norm_sub_norm_le (j : ℂ) k
        _ = ‖k - (j : ℂ)‖ := norm_sub_rev (j : ℂ) k
    linarith
  have hP_succ : ∀ r : ℕ, P (r + 1) = ‖k - ((r + 1 : ℕ) : ℂ)‖ * P r := by
    intro r
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    dsimp [P]
    rw [hIcc, Finset.prod_insert (by simp)]
  have hm_bound : ∀ m : ℕ, M ^ m * P j0 ≤ P (j0 + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, hP_succ, pow_succ', mul_assoc]
      exact mul_le_mul (hstep (j0 + m + 1) (by omega)) ih
        (mul_nonneg (pow_nonneg hM.le m) hPj0_pos.le) (norm_nonneg _)
  refine ⟨j0, P j0 / M ^ j0, div_pos hPj0_pos (pow_pos hM j0), fun n hn ↦ ?_⟩
  have hsplit : n = j0 + (n - j0) := by omega
  have hMj0 : M ^ j0 ≠ 0 := (pow_pos hM j0).ne'
  have hrewrite : (P j0 / M ^ j0) * M ^ n = M ^ (n - j0) * P j0 := by
    conv_lhs => rw [hsplit, pow_add]
    field_simp [hMj0]
  rw [hrewrite]
  conv_rhs => rw [hsplit]
  exact hm_bound (n - j0)

private lemma cheby_weighted_norm_step (α : ℂ) (m : ℕ)
    (h1 : (2 * ‖α‖ + 1) ^ (m + 1) * ‖(Polynomial.Chebyshev.T ℂ (m + 1)).eval α‖ < 1 / 2)
    (h2 : (2 * ‖α‖ + 1) ^ (m + 2) * ‖(Polynomial.Chebyshev.T ℂ (m + 2)).eval α‖ < 1 / 2) :
    (2 * ‖α‖ + 1) ^ m * ‖(Polynomial.Chebyshev.T ℂ m).eval α‖ < 1 / 2 := by
  set B : ℝ := 2 * ‖α‖ + 1
  have hB_ge : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg α]
  have hB_pos : 0 < B := by linarith
  have hrec :
      (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α =
        2 * α * (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α -
          (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval α := by
    rw [Polynomial.Chebyshev.T_add_two ℂ (m : ℤ)]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
  have hTm :
      (Polynomial.Chebyshev.T ℂ (m : ℤ)).eval α =
        2 * α * (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α -
          (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α := by
    linear_combination hrec
  have hnorm_le :
      ‖(Polynomial.Chebyshev.T ℂ (m : ℤ)).eval α‖ ≤
        2 * ‖α‖ * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α‖ +
          ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α‖ := by
    rw [hTm]
    calc ‖2 * α * (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α -
            (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α‖
        ≤ ‖2 * α * (Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α‖ +
            ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α‖ := norm_sub_le _ _
      _ = 2 * ‖α‖ * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α‖ +
            ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α‖ := by
          rw [norm_mul, norm_mul, Complex.norm_two]
  have hscaled :
      B ^ 2 * (B ^ m * ‖(Polynomial.Chebyshev.T ℂ (m : ℤ)).eval α‖) < B ^ 2 * (1 / 2) := by
    have hmul1 :
        2 * ‖α‖ * B * (B ^ (m + 1) * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α‖) ≤
          2 * ‖α‖ * B * (1 / 2) := by
      refine mul_le_mul_of_nonneg_left h1.le ?_
      exact mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg α)) hB_pos.le
    have hsum :
        2 * ‖α‖ * B * (B ^ (m + 1) * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α‖) +
          B ^ (m + 2) * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α‖ <
          2 * ‖α‖ * B * (1 / 2) + 1 / 2 :=
      add_lt_add_of_le_of_lt hmul1 h2
    have hpoly : 2 * ‖α‖ * B * (1 / 2) + 1 / 2 ≤ B ^ 2 * (1 / 2) := by
      have h2a : 2 * ‖α‖ = B - 1 := by dsimp [B]; ring
      rw [h2a]
      nlinarith
    have hid :
        B ^ 2 * (B ^ m * (2 * ‖α‖ * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α‖ +
          ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α‖)) =
          2 * ‖α‖ * B * (B ^ (m + 1) * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α‖) +
            B ^ (m + 2) * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α‖ := by
      ring
    have hle :
        B ^ 2 * (B ^ m * ‖(Polynomial.Chebyshev.T ℂ (m : ℤ)).eval α‖) ≤
          B ^ 2 * (B ^ m * (2 * ‖α‖ * ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 1)).eval α‖ +
            ‖(Polynomial.Chebyshev.T ℂ ((m : ℤ) + 2)).eval α‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_le (pow_nonneg hB_pos.le m))
        (sq_nonneg B)
    linarith
  exact lt_of_mul_lt_mul_left hscaled (sq_nonneg B)

private lemma cheby_weighted_norm_not_tendsto_zero (α : ℂ) :
    ¬ Tendsto (fun m : ℕ ↦ (2 * ‖α‖ + 1) ^ m * ‖(Polynomial.Chebyshev.T ℂ m).eval α‖)
        atTop (𝓝 0) := by
  intro htend
  let u : ℕ → ℝ := fun m ↦ (2 * ‖α‖ + 1) ^ m * ‖(Polynomial.Chebyshev.T ℂ m).eval α‖
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hback : ∀ r : ℕ, r ≤ N → u (N - r) < 1 / 2 ∧ u (N - r + 1) < 1 / 2 := by
    intro r hr
    induction r with
    | zero =>
      simp only [Nat.sub_zero]
      exact ⟨hN N le_rfl, hN (N + 1) (Nat.le_succ N)⟩
    | succ r ih =>
      obtain ⟨hu1, hu2⟩ := ih (by omega)
      have hm1 : N - r = (N - (r + 1)) + 1 := by omega
      have hm2 : N - r + 1 = (N - (r + 1)) + 2 := by omega
      rw [hm1] at hu1
      rw [hm2] at hu2
      exact ⟨cheby_weighted_norm_step α (N - (r + 1)) hu1 hu2, hu1⟩
  have hu0 : u 0 < 1 / 2 := by
    have h0 := (hback N le_rfl).1
    simpa [Nat.sub_self] using h0
  have hu0_eq : u 0 = 1 := by
    dsimp [u]
    rw [pow_zero, one_mul, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, norm_one]
  linarith

private lemma chebyshev_real_ge_one_of_one_le {m : ℝ} (hm : 1 ≤ m) :
    ∀ r : ℕ, 1 ≤ (Polynomial.Chebyshev.T ℝ r).eval m ∧
      (Polynomial.Chebyshev.T ℝ r).eval m ≤ (Polynomial.Chebyshev.T ℝ (r + 1)).eval m
  | 0 => by
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, zero_add,
      Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    exact ⟨le_rfl, hm⟩
  | r + 1 => by
    obtain ⟨h1, h2⟩ := chebyshev_real_ge_one_of_one_le hm r
    refine ⟨h1.trans h2, ?_⟩
    have hrec :
        (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 2)).eval m =
          2 * m * (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1)).eval m -
            (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval m := by
      rw [Polynomial.Chebyshev.T_add_two ℝ (r : ℤ)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have hr1 : (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval m ≤
        (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1)).eval m := by simpa using h2
    have hpos : 0 ≤ (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1)).eval m :=
      le_trans zero_le_one (by simpa using h1.trans h2)
    have hge :
        (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1)).eval m ≤
          (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 2)).eval m := by nlinarith
    simpa [Nat.cast_add, add_assoc] using hge

private lemma chebyshev_complex_ofReal_pair (m : ℝ) :
    ∀ r : ℕ,
      (Polynomial.Chebyshev.T ℂ r).eval (m : ℂ) =
        (((Polynomial.Chebyshev.T ℝ r).eval m : ℝ) : ℂ) ∧
      (Polynomial.Chebyshev.T ℂ (r + 1)).eval (m : ℂ) =
        (((Polynomial.Chebyshev.T ℝ (r + 1)).eval m : ℝ) : ℂ)
  | 0 => by
    simp [Polynomial.Chebyshev.T_zero, Polynomial.Chebyshev.T_one]
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := chebyshev_complex_ofReal_pair m r
    refine ⟨ih1, ?_⟩
    have hrecC :
        (Polynomial.Chebyshev.T ℂ ((r : ℤ) + 2)).eval (m : ℂ) =
          2 * (m : ℂ) * (Polynomial.Chebyshev.T ℂ ((r : ℤ) + 1)).eval (m : ℂ) -
            (Polynomial.Chebyshev.T ℂ (r : ℤ)).eval (m : ℂ) := by
      rw [Polynomial.Chebyshev.T_add_two ℂ (r : ℤ)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    have hrecR :
        (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 2)).eval m =
          2 * m * (Polynomial.Chebyshev.T ℝ ((r : ℤ) + 1)).eval m -
            (Polynomial.Chebyshev.T ℝ (r : ℤ)).eval m := by
      rw [Polynomial.Chebyshev.T_add_two ℝ (r : ℤ)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    rw [show ((r + 1 : ℕ) : ℤ) + 1 = (r : ℤ) + 2 by omega, hrecC, hrecR, ih0, ih1]
    push_cast; ring

/-! ### Sharp Summability Characterization and Non-Summability Results -/

/-- **Non-summability outside positive integers** (`main.tex:328, 374, 383, 438, 459-534`):
for any nonzero `a : ℂ` and any `k : ℂ` with `k ≠ N + 1` for all `N : ℕ`, the double Chebyshev
series term `chebyDoubleSeriesTerm a k α β` is not summable in `ℂ`. -/
theorem not_summable_chebyDoubleSeriesTerm_of_not_nat_succ {a k α β : ℂ} (ha : a ≠ 0)
    (hk : ∀ N : ℕ, k ≠ (N : ℂ) + 1) :
    ¬ Summable (chebyDoubleSeriesTerm a k α β) := by
  intro hsum
  have hinj : Function.Injective (fun n : ℕ ↦ (n + 1, 0)) := by
    intro n₁ n₂ h
    injection h with h1
    omega
  have htend0 : Tendsto (fun n : ℕ ↦ ‖chebyDoubleSeriesTerm a k α β (n + 1, 0)‖) atTop (𝓝 0) := by
    simpa using (hsum.comp_injective hinj).tendsto_atTop_zero.norm
  set z : ℂ := a * (Real.pi : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : z ≠ 0 := mul_ne_zero ha hpi
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set B : ℝ := 2 * ‖α‖ + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith [norm_nonneg α]
  have hM_pos : 0 < 2 * B * ‖z‖ := mul_pos (mul_pos (by norm_num) hB_pos) hz_norm
  obtain ⟨j0, c, hc_pos, hc_bound⟩ := prod_Icc_norm_sub_lower_bound hk hM_pos
  set c' : ℝ := c / ‖z‖
  have hc'_pos : 0 < c' := div_pos hc_pos hz_norm
  have hc'_ne : c' ≠ 0 := hc'_pos.ne'
  have hratio_bound :
      ∀ n : ℕ, j0 ≤ n →
        c' * (2 * B) ^ n ≤ (∏ j ∈ Finset.Icc 1 n, ‖k - (j : ℂ)‖) / ‖z‖ ^ (n + 1) := by
    intro n hn
    have hbn := hc_bound n hn
    have hzpow : 0 < ‖z‖ ^ (n + 1) := pow_pos hz_norm (n + 1)
    rw [le_div_iff₀ hzpow]
    have hpow_eq : c' * (2 * B) ^ n * ‖z‖ ^ (n + 1) = c * (2 * B * ‖z‖) ^ n := by
      dsimp [c']
      simp only [pow_succ', mul_pow]
      field_simp [hz_norm.ne']
    rw [hpow_eq]
    exact hbn
  have hdom :
      ∀ᶠ n : ℕ in atTop,
        B ^ n * ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ ≤
          ((1 / c') * (1 / 2) ^ n) * ‖chebyDoubleSeriesTerm a k α β (n + 1, 0)‖ := by
    refine eventually_atTop.mpr ⟨j0, fun n hn ↦ ?_⟩
    have hcoeff_nn : 0 ≤ (1 / c') * (1 / 2) ^ n :=
      mul_nonneg (one_div_nonneg.mpr hc'_pos.le) (pow_nonneg (by norm_num) n)
    have hT_nn : 0 ≤ ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ := norm_nonneg _
    have hstep1 :
        ((1 / c') * (1 / 2) ^ n) * (c' * (2 * B) ^ n) *
            ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ ≤
          ((1 / c') * (1 / 2) ^ n) *
            ((∏ j ∈ Finset.Icc 1 n, ‖k - (j : ℂ)‖) / ‖z‖ ^ (n + 1)) *
            ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hratio_bound n hn) hcoeff_nn) hT_nn
    have hlhs :
        ((1 / c') * (1 / 2) ^ n) * (c' * (2 * B) ^ n) *
            ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ =
          B ^ n * ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ := by
      have hhalf : (1 / 2 : ℝ) ^ n * (2 * B) ^ n = B ^ n := by
        rw [← mul_pow]
        ring
      calc ((1 / c') * (1 / 2) ^ n) * (c' * (2 * B) ^ n) *
              ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖
          = ((1 / c') * c') * ((1 / 2 : ℝ) ^ n * (2 * B) ^ n) *
              ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ := by ring
        _ = B ^ n * ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ := by
            rw [one_div_mul_cancel hc'_ne, one_mul, hhalf]
    have hrhs :
        ((1 / c') * (1 / 2) ^ n) *
            ((∏ j ∈ Finset.Icc 1 n, ‖k - (j : ℂ)‖) / ‖z‖ ^ (n + 1)) *
            ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖ =
          ((1 / c') * (1 / 2) ^ n) * ‖chebyDoubleSeriesTerm a k α β (n + 1, 0)‖ := by
      rw [chebyDoubleSeriesTerm_succ_zero_norm]
      ring
    rw [hlhs, hrhs] at hstep1
    exact hstep1
  have htend_rhs :
      Tendsto (fun n : ℕ ↦ ((1 / c') * (1 / 2) ^ n) * ‖chebyDoubleSeriesTerm a k α β (n + 1, 0)‖)
        atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using (hpow.const_mul (1 / c')).mul htend0
  have htend_B1 :
      Tendsto (fun n : ℕ ↦ B ^ n * ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
      (Eventually.of_forall fun n ↦ mul_nonneg (pow_nonneg hB_pos.le n) (norm_nonneg _)) hdom
  have htend_B_succ :
      Tendsto (fun n : ℕ ↦ B ^ (n + 1) * ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖)
        atTop (𝓝 0) := by
    have hmul :
        Tendsto (fun n : ℕ ↦ B * (B ^ n * ‖(Polynomial.Chebyshev.T ℂ (n + 1)).eval α‖))
          atTop (𝓝 (B * 0)) := htend_B1.const_mul B
    simpa [pow_succ', mul_assoc] using hmul
  exact cheby_weighted_norm_not_tendsto_zero α ((tendsto_add_atTop_iff_nat 1).mp htend_B_succ)

/-- **Sharp summability characterization** (`main.tex:328, 374, 383, 438, 459-534`):
for any nonzero `a : ℂ` and arbitrary `α, β : ℂ`, `chebyDoubleSeriesTerm a k α β` is summable in
`ℂ` if and only if `k = N + 1` for some `N : ℕ`. -/
theorem summable_chebyDoubleSeriesTerm_iff {a k α β : ℂ} (ha : a ≠ 0) :
    Summable (chebyDoubleSeriesTerm a k α β) ↔ ∃ N : ℕ, k = (N : ℂ) + 1 := by
  constructor
  · intro hsum
    by_contra hk
    push Not at hk
    exact not_summable_chebyDoubleSeriesTerm_of_not_nat_succ ha hk hsum
  · rintro ⟨N, rfl⟩
    exact summable_chebyDoubleSeriesTerm_nat_succ a α β N

/-- Outside `k = N + 1` (`N : ℕ`), the infinite double series `chebyDoubleSeries a k α β`
evaluates to Mathlib's non-summable `tsum` default `0` whenever `a ≠ 0`. -/
theorem chebyDoubleSeries_eq_zero_of_not_nat_succ {a k α β : ℂ} (ha : a ≠ 0)
    (hk : ∀ N : ℕ, k ≠ (N : ℂ) + 1) :
    chebyDoubleSeries a k α β = 0 := by
  rw [chebyDoubleSeries_def]
  exact tsum_eq_zero_of_not_summable (not_summable_chebyDoubleSeriesTerm_of_not_nat_succ ha hk)

/-- Explicit non-summability counterexample at `a = 1 / π`, `k = 1 / 2`, and `α = β = 1`. -/
theorem not_summable_chebyDoubleSeriesTerm_one_half :
    ¬ Summable (chebyDoubleSeriesTerm (1 / (Real.pi : ℂ)) ((1 : ℂ) / 2) 1 1) := by
  refine not_summable_chebyDoubleSeriesTerm_of_not_nat_succ ?_ ?_
  · exact one_div_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  · intro N h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Explicit non-summability counterexample at the exact parameters of Example 5.4
(`main.tex:419`: `a = exp 4 / π`, `k = -1 / 2`, `α = cos (π / 2)`, `β = cos (π / 4)`). -/
theorem not_summable_example_5_4 :
    ¬ Summable
      (chebyDoubleSeriesTerm (Complex.exp 4 / (Real.pi : ℂ)) (-(1 / 2 : ℂ))
        (Complex.cos ((Real.pi : ℂ) / 2)) (Complex.cos ((Real.pi : ℂ) / 4))) := by
  refine not_summable_chebyDoubleSeriesTerm_of_not_nat_succ ?_ ?_
  · exact div_ne_zero (Complex.exp_ne_zero 4) (by exact_mod_cast Real.pi_ne_zero)
  · intro N h
    have hre := congrArg Complex.re h
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) N]

/-- Non-summability of the explicit double series on the left-hand side of Example 5.4
(`main.tex:419-428`). -/
theorem example_5_4_lhs_not_summable :
    ¬ Summable fun p : ℕ × ℕ ↦
      (Complex.exp (-4 * ((p.1 + p.2 : ℕ) : ℂ)) *
          Complex.cos ((Real.pi : ℂ) * (p.1 : ℂ) / 2) *
          Complex.cos ((Real.pi : ℂ) * (p.2 : ℂ) / 4)) /
        Hypergeometric.bilateralPochhammer (-(1 / 2 : ℂ)) (1 - ((p.1 + p.2 : ℕ) : ℤ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have heq :
      (fun p : ℕ × ℕ ↦
        (Complex.exp (-4 * ((p.1 + p.2 : ℕ) : ℂ)) *
            Complex.cos ((Real.pi : ℂ) * (p.1 : ℂ) / 2) *
            Complex.cos ((Real.pi : ℂ) * (p.2 : ℂ) / 4)) /
          Hypergeometric.bilateralPochhammer (-(1 / 2 : ℂ)) (1 - ((p.1 + p.2 : ℕ) : ℤ))) =
      chebyDoubleSeriesTerm (Complex.exp 4 / (Real.pi : ℂ)) (-(1 / 2 : ℂ))
        (Complex.cos ((Real.pi : ℂ) / 2)) (Complex.cos ((Real.pi : ℂ) / 4)) := by
    ext p
    rw [chebyDoubleSeriesTerm_def, chebyshevDoubleProd_cos, div_mul_cancel₀ _ hpi,
      ← Complex.exp_nat_mul]
    have hexp :
        (Complex.exp ((p.1 + p.2 : ℕ) * (4 : ℂ)))⁻¹ =
          Complex.exp (-4 * ((p.1 + p.2 : ℕ) : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [div_eq_mul_inv _ (Hypergeometric.bilateralPochhammer _ _),
      div_eq_mul_inv _ (_ * Hypergeometric.bilateralPochhammer _ _),
      mul_inv, hexp]
    have ha1 : (p.1 : ℂ) * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) * (p.1 : ℂ) / 2 := by ring
    have ha2 : (p.2 : ℂ) * ((Real.pi : ℂ) / 4) = (Real.pi : ℂ) * (p.2 : ℂ) / 4 := by ring
    rw [ha1, ha2]; ring
  rw [heq]; exact not_summable_example_5_4

/-- Non-summability of the Section 6 negative-index parity difference series along `α = β = m`
(`1 ≤ m`) whenever `a ≠ 0` and `k ≠ N + 1` for all `N : ℕ`. -/
theorem not_summable_neg_sub_self_of_not_nat_succ {a k : ℂ} (ha : a ≠ 0)
    {m : ℝ} (hm : 1 ≤ m) (hk : ∀ N : ℕ, k ≠ (N : ℂ) + 1) :
    ¬ Summable fun p : ℕ × ℕ ↦
      ((-1 + (-1 : ℂ) ^ (p.1 + p.2)) * chebyshevDoubleProd (m : ℂ) (m : ℂ) p.1 p.2) /
        ((a * (Real.pi : ℂ)) ^ (p.1 + p.2) *
          Hypergeometric.bilateralPochhammer k (1 - ((p.1 + p.2 : ℕ) : ℤ))) := by
  intro hsum
  have hinj : Function.Injective (fun n : ℕ ↦ (2 * n + 1, 0)) := fun n₁ n₂ h ↦ by
    injection h with h1; omega
  have htend0 :
      Tendsto (fun n : ℕ ↦
        ‖((-1 + (-1 : ℂ) ^ (2 * n + 1 + 0)) * chebyshevDoubleProd (m : ℂ) (m : ℂ) (2 * n + 1) 0) /
          ((a * (Real.pi : ℂ)) ^ (2 * n + 1 + 0) *
            Hypergeometric.bilateralPochhammer k (1 - ((2 * n + 1 + 0 : ℕ) : ℤ)))‖)
        atTop (𝓝 0) := by
    simpa using (hsum.comp_injective hinj).tendsto_atTop_zero.norm
  set z : ℂ := a * (Real.pi : ℂ)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : z ≠ 0 := mul_ne_zero ha hpi
  have hz_norm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨j0, c, hc_pos, hc_bound⟩ := prod_Icc_norm_sub_lower_bound hk hz_norm
  have hterm_norm : ∀ n : ℕ,
      ‖((-1 + (-1 : ℂ) ^ (2 * n + 1 + 0)) * chebyshevDoubleProd (m : ℂ) (m : ℂ) (2 * n + 1) 0) /
        (z ^ (2 * n + 1 + 0) *
          Hypergeometric.bilateralPochhammer k (1 - ((2 * n + 1 + 0 : ℕ) : ℤ)))‖ =
      2 * (Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval m *
        ((∏ j ∈ Finset.Icc 1 (2 * n), ‖k - (j : ℂ)‖) / ‖z‖ ^ (2 * n + 1)) := by
    intro n
    have hpow1 : (-1 : ℂ) ^ (2 * n + 1 + 0) = -1 := by
      rw [add_zero, pow_succ, pow_mul, neg_one_sq, one_pow]; ring
    have hcheb : chebyshevDoubleProd (m : ℂ) (m : ℂ) (2 * n + 1) 0 =
        (((Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval m : ℝ) : ℂ) := by
      rw [chebyshevDoubleProd_def, Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one,
        mul_one]
      exact (chebyshev_complex_ofReal_pair m (2 * n + 1)).1
    have hpoch : (Hypergeometric.bilateralPochhammer k (1 - ((2 * n + 1 + 0 : ℕ) : ℤ)))⁻¹ =
        ∏ j ∈ Finset.Icc 1 (2 * n), (k - (j : ℂ)) := by
      simpa [← one_div] using one_div_bilateralPochhammer_one_sub_eq_prod k (2 * n)
    have hrew :
        ((-1 + (-1 : ℂ) ^ (2 * n + 1 + 0)) * chebyshevDoubleProd (m : ℂ) (m : ℂ) (2 * n + 1) 0) /
          (z ^ (2 * n + 1 + 0) *
            Hypergeometric.bilateralPochhammer k (1 - ((2 * n + 1 + 0 : ℕ) : ℤ))) =
        (-2) * (((Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval m : ℝ) : ℂ) *
          ((∏ j ∈ Finset.Icc 1 (2 * n), (k - (j : ℂ))) / z ^ (2 * n + 1)) := by
      rw [show (-1 + (-1 : ℂ) ^ (2 * n + 1 + 0)) = -2 by rw [hpow1]; ring, hcheb,
        div_eq_mul_inv, mul_inv, hpoch]; simp only [add_zero]; ring
    have hT_nonneg : 0 ≤ (Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval m :=
      le_trans zero_le_one (by simpa using (chebyshev_real_ge_one_of_one_le hm (2 * n + 1)).1)
    rw [hrew, norm_mul, norm_mul, norm_neg, Complex.norm_two, Complex.norm_real,
      Real.norm_of_nonneg hT_nonneg, norm_div, norm_prod, norm_pow]
  have hlower : ∀ n : ℕ, j0 ≤ n →
      2 * c / ‖z‖ ≤
        ‖((-1 + (-1 : ℂ) ^ (2 * n + 1 + 0)) * chebyshevDoubleProd (m : ℂ) (m : ℂ) (2 * n + 1) 0) /
          (z ^ (2 * n + 1 + 0) *
            Hypergeometric.bilateralPochhammer k (1 - ((2 * n + 1 + 0 : ℕ) : ℤ)))‖ := by
    intro n hn
    rw [hterm_norm n]
    have hp := hc_bound (2 * n) (by omega)
    have hT : 1 ≤ (Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval m := by
      simpa using (chebyshev_real_ge_one_of_one_le hm (2 * n + 1)).1
    have hratio : c / ‖z‖ ≤ (∏ j ∈ Finset.Icc 1 (2 * n), ‖k - (j : ℂ)‖) / ‖z‖ ^ (2 * n + 1) := by
      rw [div_le_div_iff₀ hz_norm (pow_pos hz_norm _)]
      calc c * ‖z‖ ^ (2 * n + 1) = (c * ‖z‖ ^ (2 * n)) * ‖z‖ := by ring
        _ ≤ (∏ j ∈ Finset.Icc 1 (2 * n), ‖k - (j : ℂ)‖) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hp hz_norm.le
    calc 2 * c / ‖z‖ = 2 * 1 * (c / ‖z‖) := by ring
      _ ≤ 2 * (Polynomial.Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)).eval m *
            ((∏ j ∈ Finset.Icc 1 (2 * n), ‖k - (j : ℂ)‖) / ‖z‖ ^ (2 * n + 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num)) hratio
            (div_nonneg hc_pos.le hz_norm.le) (by linarith)
  have hle0 : 2 * c / ‖z‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend0 (eventually_atTop.mpr ⟨j0, hlower⟩)
  have hpos0 : 0 < 2 * c / ‖z‖ := div_pos (mul_pos (by norm_num) hc_pos) hz_norm
  linarith

end Papers.arxiv_2210_15485

end
