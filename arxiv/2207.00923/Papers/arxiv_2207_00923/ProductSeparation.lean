module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Zhang, "On fractional sums of the
   divisor functions", arXiv:2207.00923, https://arxiv.org/abs/2207.00923, DOI:
   https://doi.org/10.1142/S1793042123500665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2207_00923/README.md.
-/

public import Papers.arxiv_2207_00923.DyadicDecomposition
public import Papers.arxiv_2207_00923.Lemmas

/-!
# Balanced Exponent Threshold and General-Cutoff Vaaler Product Separation

This module establishes two analytic ingredients used in the Case II & Case III estimation of
Section 2 of Wei Zhang, *On fractional sums of the divisor functions*, `arXiv:2207.00923v1`:

1. **Balanced exponent `exponentPairTheta`**:
   $\theta(\kappa, \lambda) = \frac{2\kappa + \lambda + 3}{4\kappa + \lambda + 7}$, its
   evaluations $\theta(1/2, 1/2) = 9/19$ and $\theta(0, 1/2) = 7/15$, and the uniform range
   $7/15 \le \theta(\kappa, \lambda) \le 1/2$.
2. **General upper-cutoff Vaaler product separation (`norm_sum_filter_prod_Ioc_le_vaaler`)**:
   separating the multiplicative constraint $\lfloor D \rfloor_+ < m n \le D_{\mathrm{hi}}$
   for any upper cutoff $D_{\mathrm{hi}} \le \lfloor 2 D \rfloor_+$.

## Main declarations

- `Papers.arxiv_2207_00923.exponentPairTheta`,
  `Papers.arxiv_2207_00923.exponentPairTheta_def`,
  `Papers.arxiv_2207_00923.exponentPairTheta_half_half`,
  `Papers.arxiv_2207_00923.exponentPairTheta_zero_half`,
  `Papers.arxiv_2207_00923.seven_div_fifteen_le_exponentPairTheta`,
  `Papers.arxiv_2207_00923.exponentPairTheta_le_half`.
- `Papers.arxiv_2207_00923.norm_sum_filter_prod_Ioc_le_vaaler`.

## Source correspondence

`main.tex` (`arXiv:2207.00923v1`), Remark 1 (lines 176--195) and
Section 2, Case II & Case III (lines 348--388).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00923

/-! ### 1. Balanced Exponent $\theta(\kappa, \lambda)$ -/

section ExponentPairTheta

/-- The balanced error-term exponent
$\theta(\kappa, \lambda) = \frac{2\kappa + \lambda + 3}{4\kappa + \lambda + 7}$
arising from balancing the hyperbola cutoff $N = x^\theta$ against Lemma 2.1 (`lemma_LWY`) on
dyadic shells $D \in [x^\theta, x^{1 - \theta}]$. -/
noncomputable def exponentPairTheta (κ lam : ℝ) : ℝ :=
  (2 * κ + lam + 3) / (4 * κ + lam + 7)

/-- Definitional unfolding of `exponentPairTheta`. -/
theorem exponentPairTheta_def (κ lam : ℝ) :
    exponentPairTheta κ lam = (2 * κ + lam + 3) / (4 * κ + lam + 7) := by rfl

/-- At the van der Corput pair $(\kappa, \lambda) = (1/2, 1/2)$,
$\theta(1/2, 1/2) = 9 / 19$. -/
theorem exponentPairTheta_half_half : exponentPairTheta (1 / 2) (1 / 2) = 9 / 19 := by
  rw [exponentPairTheta_def]; norm_num

/-- At the exponent-pair conjecture limit $(\kappa, \lambda) = (0, 1/2)$,
$\theta(0, 1/2) = 7 / 15$. -/
theorem exponentPairTheta_zero_half : exponentPairTheta 0 (1 / 2) = 7 / 15 := by
  rw [exponentPairTheta_def]; norm_num

/-- Lower bound $7 / 15 \le \theta(\kappa, \lambda)$ for every exponent pair with
$\kappa \ge 0$ and $\lambda \ge 1 / 2$. -/
theorem seven_div_fifteen_le_exponentPairTheta {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : 1 / 2 ≤ lam) :
    (7 : ℝ) / 15 ≤ exponentPairTheta κ lam := by
  rw [exponentPairTheta_def, div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- Upper bound $\theta(\kappa, \lambda) \le 1 / 2$ for every exponent pair with
$\kappa \ge 0$ and $1 / 2 \le \lambda \le 1$. -/
theorem exponentPairTheta_le_half {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam0 : 1 / 2 ≤ lam)
    (hlam1 : lam ≤ 1) :
    exponentPairTheta κ lam ≤ 1 / 2 := by
  rw [exponentPairTheta_def, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

private lemma exponentPairTheta_balance {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : 1 / 2 ≤ lam) :
    κ / (2 + 2 * κ) +
        (1 - exponentPairTheta κ lam) * ((3 + lam) / (4 + 4 * κ)) =
      exponentPairTheta κ lam := by
  rw [exponentPairTheta_def]
  have h1 : (2 + 2 * κ : ℝ) ≠ 0 := by linarith
  have h2 : (4 + 4 * κ : ℝ) ≠ 0 := by linarith
  have h3 : (4 * κ + lam + 7 : ℝ) ≠ 0 := by linarith
  field_simp [h1, h2, h3]
  ring

end ExponentPairTheta

/-! ### 2. Vaaler Product Separation for Arbitrary Upper Cutoff -/

section VaalerProductSeparation

private lemma abs_le_distInt_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |u| ≤ Real.distInt u := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| ≤ |u - m| + |u| := by
      simpa [abs_sub_comm (m : ℝ) u] using abs_sub_le (m : ℝ) u 0
    linarith

private lemma inv_sixteen_mul_le_abs_log_nat_sub_half {D : ℝ} (hD : 1 ≤ D) {N M : ℕ}
    (hN_pos : 1 ≤ N) (hM_lt : (M : ℝ) + 1 / 2 < 4 * D) :
    (16 * D)⁻¹ ≤ |Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2)| := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hMR_pos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
  have hlog_lower {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
      (v - u) / v ≤ Real.log v - Real.log u := by
    have hv : 0 < v := hu.trans_le huv
    have hle := Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
    rw [inv_div, Real.log_div hv.ne' hu.ne', show 1 - u / v = (v - u) / v by field_simp [hv.ne']]
      at hle
    exact hle
  rcases le_or_gt N M with hNM | hMN
  · have hNM_R : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    have hlt : (N : ℝ) < (M : ℝ) + 1 / 2 := by linarith
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.log_lt_log hNR_pos hlt))]
    calc (16 * D)⁻¹ ≤ (1 / 2 : ℝ) / (4 * D) := by
          rw [show (1 / 2 : ℝ) / (4 * D) = (8 * D)⁻¹ by field_simp; ring]
          exact inv_anti₀ (by positivity) (by linarith)
      _ ≤ (((M : ℝ) + 1 / 2) - (N : ℝ)) / ((M : ℝ) + 1 / 2) := by
          have h1 : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1 / 2) - (N : ℝ) := by linarith
          exact (div_le_div_of_nonneg_left (by positivity) hMR_pos hM_lt.le).trans
            (div_le_div_of_nonneg_right h1 hMR_pos.le)
      _ ≤ Real.log ((M : ℝ) + 1 / 2) - Real.log (N : ℝ) := hlog_lower hNR_pos hlt.le
  · have hMN_R : (M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hMN
    have hlt : (M : ℝ) + 1 / 2 < (N : ℝ) := by linarith
    rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hMR_pos hlt))]
    rcases le_or_gt (N : ℝ) (8 * D) with hN8 | hN8
    · calc (16 * D)⁻¹ = (1 / 2 : ℝ) / (8 * D) := by field_simp; ring
        _ ≤ ((N : ℝ) - ((M : ℝ) + 1 / 2)) / (N : ℝ) := by
            have h1 : (1 / 2 : ℝ) ≤ (N : ℝ) - ((M : ℝ) + 1 / 2) := by linarith
            exact (div_le_div_of_nonneg_left (by positivity) hNR_pos hN8).trans
              (div_le_div_of_nonneg_right h1 hNR_pos.le)
        _ ≤ Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2) := hlog_lower hMR_pos hlt.le
    · calc (16 * D)⁻¹ ≤ (1 / 2 : ℝ) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ two_pos (by linarith)
        _ = (8 * D - 4 * D) / (8 * D) := by field_simp [show D ≠ 0 by positivity]; ring
        _ ≤ Real.log (8 * D) - Real.log (4 * D) := hlog_lower (by positivity) (by linarith)
        _ ≤ Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2) :=
            sub_le_sub (Real.log_le_log (by positivity) hN8.le)
              (Real.log_le_log hMR_pos hM_lt.le)

/-- **Vaaler product separation for arbitrary upper cutoff**
($D_{\mathrm{hi}} \le \lfloor 2 D \rfloor_+$): for finite sets $I_M, I_N \subseteq \mathbb{N}_+$
with $m n \in [2^{-k} D, 2^k D]$ ($D \ge 1$), complex weights $F(m, n) \in \mathbb{C}$,
and any $J \in \mathbb{N}$ with $L = (2 k + 6) \log 2$,
$$\Bigl\|\sum_{\substack{(m, n) \in I_M \times I_N \\ \lfloor D \rfloor_+ < mn \le D_{\mathrm{hi}}}}
    F(m, n)\Bigr\| \le
  \Bigl\|\sum_{(m, n) \in I_M \times I_N} F(m, n)\Bigr\| +
  2 \sum_{1 \le |j| \le J} \frac{1}{2\pi |j|} \Bigl\|\sum_{(m, n) \in I_M \times I_N} F(m, n)\,
    e\!\left(\frac{j}{L}\log m\right) e\!\left(\frac{j}{L}\log n\right)\Bigr\| +
  \frac{64 L^2 D^2}{(J + 1)^2} \sum_{(m, n) \in I_M \times I_N} \|F(m, n)\|.$$ -/
theorem norm_sum_filter_prod_Ioc_le_vaaler (I_M I_N : Finset ℕ) (F : ℕ × ℕ → ℂ)
    {D : ℝ} {D_hi k : ℕ} (hD : 1 ≤ D) (hD_hi : D_hi ≤ ⌊2 * D⌋₊)
    (hM : ∀ m ∈ I_M, 1 ≤ m) (hN : ∀ n ∈ I_N, 1 ≤ n)
    (hprod : ∀ m ∈ I_M, ∀ n ∈ I_N,
      (2 : ℝ) ^ (-(k : ℤ)) * D ≤ (m : ℝ) * (n : ℝ) ∧ (m : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ k * D)
    (J : ℕ) :
    ‖∑ p ∈ (I_M ×ˢ I_N).filter (fun p ↦ ⌊D⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ D_hi), F p‖ ≤
      ‖∑ p ∈ I_M ×ˢ I_N, F p‖ +
        2 * (∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
          (2 * Real.pi * |(j : ℝ)|)⁻¹ *
            ‖∑ p ∈ I_M ×ˢ I_N, F p *
              CircleMethod.stdExp
                (((j : ℝ) / ((2 * (k : ℝ) + 6) * Real.log 2)) * Real.log (p.1 : ℝ)) *
              CircleMethod.stdExp
                (((j : ℝ) / ((2 * (k : ℝ) + 6) * Real.log 2)) * Real.log (p.2 : ℝ))‖) +
        (64 * ((2 * (k : ℝ) + 6) * Real.log 2) ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2) *
          ∑ p ∈ I_M ×ˢ I_N, ‖F p‖ := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_or_gt D_hi ⌊D⌋₊ with hle | hlt
  · have hempty :
        (I_M ×ˢ I_N).filter (fun p ↦ ⌊D⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ D_hi) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ h ↦ by omega
    rw [hempty, Finset.sum_empty, norm_zero]
    have hsum1 : 0 ≤ ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
        (2 * Real.pi * |(j : ℝ)|)⁻¹ *
          ‖∑ p ∈ I_M ×ˢ I_N, F p *
            CircleMethod.stdExp
              (((j : ℝ) / ((2 * (k : ℝ) + 6) * Real.log 2)) * Real.log (p.1 : ℝ)) *
            CircleMethod.stdExp
              (((j : ℝ) / ((2 * (k : ℝ) + 6) * Real.log 2)) * Real.log (p.2 : ℝ))‖ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum2 : 0 ≤ ∑ p ∈ I_M ×ˢ I_N, ‖F p‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hcoeff : 0 ≤ 64 * ((2 * (k : ℝ) + 6) * Real.log 2) ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2 := by
      positivity
    linarith [norm_nonneg (∑ p ∈ I_M ×ˢ I_N, F p), mul_nonneg hcoeff hsum2]
  · have hk_nn : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2.le
    set L : ℝ := (2 * (k : ℝ) + 6) * Real.log 2
    have hL_pos : 0 < L := mul_pos (by positivity) hlog2
    have hL_half : L / 2 = (k : ℝ) * Real.log 2 + 3 * Real.log 2 := by dsimp [L]; ring
    set A : ℝ := (⌊D⌋₊ : ℝ) + 1 / 2
    set B : ℝ := (D_hi : ℝ) + 1 / 2
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hB_pos : 0 < B := by dsimp [B]; positivity
    have hAB : A ≤ B := by
      dsimp [A, B]
      have : (⌊D⌋₊ : ℝ) ≤ (D_hi : ℝ) := by exact_mod_cast hlt.le
      linarith
    have hA_gt_halfD : D / 2 < A := by
      dsimp [A]
      have h1 : (1 : ℝ) ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hD
      linarith [Nat.lt_floor_add_one D]
    have hA_lt_2D : A < 2 * D := by
      dsimp [A]; linarith [Nat.floor_le (zero_le_one.trans hD)]
    have hB_lt_4D : B < 4 * D := by
      dsimp [B]
      have hle2 : (D_hi : ℝ) ≤ 2 * D :=
        (by exact_mod_cast hD_hi : (D_hi : ℝ) ≤ ⌊2 * D⌋₊).trans (Nat.floor_le (by linarith))
      linarith
    have hlogA_lo : Real.log D - Real.log 2 < Real.log A := by
      rw [← Real.log_div (by positivity) two_ne_zero]
      exact Real.log_lt_log (by positivity) hA_gt_halfD
    have hlogA_hi : Real.log A < Real.log D + Real.log 2 := by
      rw [← Real.log_mul (by positivity) two_ne_zero]
      exact Real.log_lt_log hA_pos (by linarith)
    have hlogB_lo : Real.log D - Real.log 2 < Real.log B :=
      hlogA_lo.trans_le (Real.log_le_log hA_pos hAB)
    have hlogB_hi : Real.log B < Real.log D + 2 * Real.log 2 := by
      have h4 : Real.log (4 * D) = Real.log D + 2 * Real.log 2 := by
        rw [mul_comm, Real.log_mul (by positivity) (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast; rfl
      rw [← h4]
      exact Real.log_lt_log hB_pos hB_lt_4D
    have hlog_bounds : ∀ p ∈ I_M ×ˢ I_N,
        -(k : ℝ) * Real.log 2 + Real.log D ≤ Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
          Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ (k : ℝ) * Real.log 2 + Real.log D := by
      intro p hp
      rw [Finset.mem_product] at hp
      have hm1 : 1 ≤ p.1 := hM p.1 hp.1
      have hn1 : 1 ≤ p.2 := hN p.2 hp.2
      have hmn_pos : (0 : ℝ) < (p.1 : ℝ) * (p.2 : ℝ) := by positivity
      obtain ⟨hlo, hhi⟩ := hprod p.1 hp.1 p.2 hp.2
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
      have h1 := Real.log_le_log (mul_pos h2pow_pos (by positivity)) hlo
      rw [Real.log_mul h2pow_pos.ne' (by positivity), Real.log_zpow, Int.cast_neg,
        Int.cast_natCast] at h1
      have h2 := Real.log_le_log hmn_pos hhi
      have hlog_rhs : Real.log ((2 : ℝ) ^ k * D) = (k : ℝ) * Real.log 2 + Real.log D := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      rw [hlog_rhs] at h2
      exact ⟨h1, h2⟩
    let y : ℕ × ℕ → ℝ := fun p ↦ (Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log D + L / 2) / L
    let a : ℝ := (Real.log A - Real.log D + L / 2) / L
    let b : ℝ := (Real.log B - Real.log D + L / 2) / L
    let δ : ℝ := (16 * L * D)⁻¹
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have ha0 : 0 ≤ a := div_nonneg (by rw [hL_half]; linarith) hL_pos.le
    have hab : a ≤ b :=
      div_le_div_of_nonneg_right (by linarith [Real.log_le_log hA_pos hAB]) hL_pos.le
    have hb1 : b < 1 := (div_lt_one hL_pos).mpr (by
      change Real.log B - Real.log D + L / 2 < L
      linarith [hL_half])
    have hy_mem : ∀ p ∈ I_M ×ˢ I_N, y p ∈ Set.Ico 0 1 := by
      intro p hp
      obtain ⟨hlo, hhi⟩ := hlog_bounds p hp
      refine ⟨div_nonneg (by
          change 0 ≤ Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log D + L / 2
          linarith [hL_half]) hL_pos.le,
        (div_lt_one hL_pos).mpr (by
          change Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log D + L / 2 < L
          linarith [hL_half])⟩
    have hsep : ∀ p ∈ I_M ×ˢ I_N,
        δ ≤ Real.distInt (y p - a) ∧ δ ≤ Real.distInt (y p - b) := by
      intro p hp
      obtain ⟨hlo, hhi⟩ := hlog_bounds p hp
      rw [Finset.mem_product] at hp
      have hprod_nat : 1 ≤ p.1 * p.2 := Nat.mul_pos (hM p.1 hp.1) (hN p.2 hp.2)
      have hsub_a : y p - a = (Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log A) / L := by
        dsimp [y, a]; ring
      have hsub_b : y p - b = (Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log B) / L := by
        dsimp [y, b]; ring
      have hhalf_a : |y p - a| ≤ 1 / 2 := by
        rw [hsub_a, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos,
          show (1 / 2 : ℝ) * L = L / 2 by ring, hL_half, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hhalf_b : |y p - b| ≤ 1 / 2 := by
        rw [hsub_b, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos,
          show (1 / 2 : ℝ) * L = L / 2 by ring, hL_half, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hcast_prod : (p.1 : ℝ) * (p.2 : ℝ) = ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; rfl
      constructor
      · refine le_trans (b := |y p - a|) ?_ (abs_le_distInt_of_abs_le_half hhalf_a)
        rw [hsub_a, hcast_prod, abs_div, abs_of_pos hL_pos]
        have h1 := inv_sixteen_mul_le_abs_log_nat_sub_half hD hprod_nat
          (M := ⌊D⌋₊) (by dsimp [A] at hA_lt_2D; linarith)
        rw [show δ = (16 * D)⁻¹ / L by dsimp [δ]; field_simp [hL_pos.ne']]
        exact div_le_div_of_nonneg_right h1 hL_pos.le
      · refine le_trans (b := |y p - b|) ?_ (abs_le_distInt_of_abs_le_half hhalf_b)
        rw [hsub_b, hcast_prod, abs_div, abs_of_pos hL_pos]
        have h1 := inv_sixteen_mul_le_abs_log_nat_sub_half hD hprod_nat (M := D_hi) hB_lt_4D
        rw [show δ = (16 * D)⁻¹ / L by dsimp [δ]; field_simp [hL_pos.ne']]
        exact div_le_div_of_nonneg_right h1 hL_pos.le
    have hfilter_eq :
        (I_M ×ˢ I_N).filter (fun p ↦ ⌊D⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ D_hi) =
          (I_M ×ˢ I_N).filter (fun p ↦ y p ∈ Set.Ioc a b) := by
      ext p
      simp only [Finset.mem_filter]
      refine and_congr_right fun hp ↦ ?_
      rw [Finset.mem_product] at hp
      have hm1 : 1 ≤ p.1 := hM p.1 hp.1
      have hn1 : 1 ≤ p.2 := hN p.2 hp.2
      have hmn_pos : (0 : ℝ) < (p.1 : ℝ) * (p.2 : ℝ) := by positivity
      have hcast : (p.1 : ℝ) * (p.2 : ℝ) = ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; rfl
      dsimp [y, a, b, A, B]
      simp only [Set.mem_Ioc, div_lt_div_iff_of_pos_right hL_pos,
        div_le_div_iff_of_pos_right hL_pos]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : (⌊D⌋₊ : ℝ) + 1 / 2 < (p.1 : ℝ) * (p.2 : ℝ) := by
          rw [hcast]; have : (⌊D⌋₊ : ℝ) + 1 ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have h2' : (p.1 : ℝ) * (p.2 : ℝ) ≤ (D_hi : ℝ) + 1 / 2 := by
          rw [hcast]; have : ((p.1 * p.2 : ℕ) : ℝ) ≤ (D_hi : ℝ) := by exact_mod_cast h2
          linarith
        exact ⟨by linarith [Real.log_lt_log hA_pos h1'], by linarith [Real.log_le_log hmn_pos h2']⟩
      · rintro ⟨h1, h2⟩
        have h1' : (⌊D⌋₊ : ℝ) + 1 / 2 < ((p.1 * p.2 : ℕ) : ℝ) := by
          rw [← hcast]; exact (Real.log_lt_log_iff hA_pos hmn_pos).mp (by linarith)
        have h2' : ((p.1 * p.2 : ℕ) : ℝ) ≤ (D_hi : ℝ) + 1 / 2 := by
          rw [← hcast]; exact (Real.log_le_log_iff hmn_pos hB_pos).mp (by linarith)
        constructor
        · by_contra hle; push Not at hle
          have : ((p.1 * p.2 : ℕ) : ℝ) ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast hle
          linarith
        · by_contra hgt; push Not at hgt
          have : (D_hi : ℝ) + 1 ≤ ((p.1 * p.2 : ℕ) : ℝ) := by exact_mod_cast hgt
          linarith
    have hmain := CircleMethod.norm_sum_filter_mem_Ioc_le_vaaler
      (I_M ×ˢ I_N) y F ha0 hab hb1 hδ_pos hy_mem hsep J
    rw [← hfilter_eq] at hmain
    have hexp_norm : ∀ j : ℤ,
        ‖∑ p ∈ I_M ×ˢ I_N, F p * CircleMethod.stdExp ((j : ℝ) * y p)‖ =
          ‖∑ p ∈ I_M ×ˢ I_N, F p *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖ := by
      intro j
      have hfac : (∑ p ∈ I_M ×ˢ I_N, F p * CircleMethod.stdExp ((j : ℝ) * y p)) =
          CircleMethod.stdExp ((j : ℝ) * ((-Real.log D + L / 2) / L)) *
            ∑ p ∈ I_M ×ˢ I_N, F p *
              CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
              CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_product] at hp
        have hm_ne : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM p.1 hp.1; omega)
        have hn_ne : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN p.2 hp.2; omega)
        have hy_split : (j : ℝ) * y p =
            (j : ℝ) * ((-Real.log D + L / 2) / L) +
              (((j : ℝ) / L) * Real.log (p.1 : ℝ) + ((j : ℝ) / L) * Real.log (p.2 : ℝ)) := by
          dsimp [y]
          rw [Real.log_mul hm_ne hn_ne]
          field_simp [hL_pos.ne']
          ring
        rw [hy_split, CircleMethod.stdExp_add, CircleMethod.stdExp_add]
        ring
      rw [hfac, norm_mul, CircleMethod.norm_stdExp, one_mul]
    have herr_eq : (4 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ =
        64 * L ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2 := by
      have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
      dsimp [δ]
      field_simp [hJ1, hL_pos.ne', (zero_lt_one.trans_le hD).ne']
      ring
    refine hmain.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    · rw [Finset.sum_congr rfl fun j _ ↦ by rw [hexp_norm j]]
    · rw [herr_eq]

end VaalerProductSeparation

end Papers.arxiv_2207_00923
