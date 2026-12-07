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

public import Papers.arxiv_2207_00923.ProductSeparation

import Papers.arxiv_2207_00923.Lemmas

/-!
# Section 2 Case II & III Bilinear Estimate and Dyadic-Shell Sawtooth Bound

This module completes the Section 2 exponential-sum estimation of Wei Zhang, *On fractional sums
of the divisor functions*, `arXiv:2207.00923v2` (lines 348--396), generalized to any finite-jet
exponent pair $(\kappa, \lambda)$ with balanced exponent
$\theta(\kappa, \lambda) = \frac{2\kappa + \lambda + 3}{4\kappa + \lambda + 7}$, entirely
under standard Lean axioms:

1. **Case II & Case III bilinear exponential-sum bound (`exists_sum_caseII_III_bilinear_le`)**:
   dyadic decomposition in $h \in [1, \lfloor D / x^\theta \rfloor_+]$, unit-phase norm
   removal, Vaaler separation (`norm_sum_filter_prod_Ioc_le_vaaler`), and Lemma 2.1 (`lemma_LWY`).
2. **Master dyadic-shell sawtooth bound (`exists_abs_sum_Ioc_divisorCount_sawtooth_shell_le`)**:
   combining the Vaaler sawtooth reduction (`abs_sum_Ioc_divisorCount_sawtooth_le`), the dyadic
   $k$-tuple decomposition (`sum_Ioc_divisorCount_stdExp_eq_sum_boxes`), Case I
   (`sum_caseI_boxExpSum_le`), and Case II & III (`exists_dyadic_bilinear_decomp_of_lt_two_thirds`
   and `exists_sum_caseII_III_bilinear_le`).

## Main declarations

- `Papers.arxiv_2207_00923.exists_sum_caseII_III_bilinear_le`: Case II & III bilinear bound.
- `Papers.arxiv_2207_00923.exists_abs_sum_Ioc_divisorCount_sawtooth_shell_le`: master
  dyadic-shell sawtooth estimate.

## Source correspondence

`main.tex` (`arXiv:2207.00923v2`), Section 2 (lines 348--396):
- Case II & Case III (lines 348--388): `exists_sum_caseII_III_bilinear_le`.
- Combined dyadic-shell estimate (lines 389--396):
  `exists_abs_sum_Ioc_divisorCount_sawtooth_shell_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00923

/-! ### 3. Case II & Case III Bilinear Exponential-Sum Bound -/

section BilinearEstimate

private lemma divisorCount_mono_left {t k n : ℕ} (htk : t ≤ k) (hn : 1 ≤ n) :
    divisorCount t n ≤ divisorCount k n := by
  induction htk with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [divisorCount_succ_eq_sum_divisors]
    have h1_mem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
    have hle := Finset.single_le_sum (f := fun d ↦ divisorCount m (n / d))
      (fun _ _ ↦ Nat.zero_le _) h1_mem
    rw [Nat.div_one] at hle
    exact ih.trans hle

private lemma log_le_inv_mul_rpow {u η : ℝ} (hu : 1 ≤ u) (hη : 0 < η) :
    Real.log u ≤ η⁻¹ * u ^ η := by
  have hu_pos : 0 < u := zero_lt_one.trans_le hu
  have h1 : η * Real.log u = Real.log (u ^ η) := (Real.log_rpow hu_pos η).symm
  have h2 : Real.log (u ^ η) ≤ u ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos η)
  rw [← div_eq_inv_mul, le_div_iff₀ hη]
  linarith

private lemma natLog_two_le_log_div {n : ℕ} {u : ℝ} (hu : 1 ≤ u) (hnu : (n : ℝ) ≤ u) :
    (Nat.log 2 n : ℝ) ≤ Real.log u / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.log_zero_right, Nat.cast_zero]
    exact div_nonneg (Real.log_nonneg hu) hlog2.le
  · have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ u :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hn0 : (2 : ℝ) ^ Nat.log 2 n ≤ n).trans hnu
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2).mpr hlog

private lemma sum_Icc_inv_le_one_add_log {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ Finset.Icc 1 J, ((j : ℝ))⁻¹ ≤ 1 + Real.log (J : ℝ) := by
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hle := Real.one_sub_inv_le_log_of_pos (div_pos hm1_pos hm_pos)
      rw [inv_div, Real.log_div hm1_pos.ne' hm_pos.ne',
        show 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ))⁻¹ by
          push_cast; field_simp [hm1_pos.ne']; ring] at hle
      exact hle
    linarith

private lemma sum_Icc_int_erase_zero_inv_abs_le {J : ℕ} (hJ : 1 ≤ J) :
    ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0, (2 * Real.pi * |(j : ℝ)|)⁻¹ ≤
      1 + Real.log (J : ℝ) := by
  set pos : Finset ℤ := Finset.Icc 1 (J : ℤ)
  set neg : Finset ℤ := pos.image Neg.neg
  have hsplit : (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0 = pos ∪ neg := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image, pos, neg]
    constructor
    · rintro ⟨hj0, hlo, hhi⟩
      rcases lt_or_gt_of_ne hj0 with hlt | hgt
      · exact Or.inr ⟨-j, ⟨by omega, by omega⟩, neg_neg j⟩
      · exact Or.inl ⟨by omega, hhi⟩
    · rintro (⟨h1, h2⟩ | ⟨u, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hdisj : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Icc, Finset.mem_image, pos, neg] at hj1 hj2
    obtain ⟨u, ⟨hu1, _⟩, rfl⟩ := hj2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ neg_inj.mp h)]
  have hneg_eq : ∑ j ∈ pos, (2 * Real.pi * |((-j : ℤ) : ℝ)|)⁻¹ =
      ∑ j ∈ pos, (2 * Real.pi * |(j : ℝ)|)⁻¹ :=
    Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hneg_eq, ← two_mul]
  have hnat_eq : ∑ j ∈ pos, (2 * Real.pi * |(j : ℝ)|)⁻¹ =
      (2 * Real.pi)⁻¹ * ∑ n ∈ Finset.Icc 1 J, ((n : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (j : ℤ) _ ↦ j.toNat) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [pos, Finset.mem_Icc] at hj ⊢
      omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [pos, Finset.mem_Icc] at hj₁ hj₂
      omega
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      exact ⟨(n : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [pos, Finset.mem_Icc] at hj
      have hj_nn : 0 ≤ j := by omega
      have hcast : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hj_nn
      rw [hcast, abs_of_nonneg (by exact_mod_cast hj_nn), mul_inv]
  rw [hnat_eq, ← mul_assoc,
    show (2 : ℝ) * (2 * Real.pi)⁻¹ = (Real.pi)⁻¹ by
      field_simp [Real.pi_ne_zero]]
  have hpi_inv : (Real.pi)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 J, ((n : ℝ))⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  exact (mul_le_of_le_one_left hsum_nn hpi_inv).trans (sum_Icc_inv_le_one_add_log hJ)

/-- Pointwise bound on all four terms of Lemma 2.1 (`lemma_LWY`) divided by $H_1$ in the Case II
& Case III bilinear regime. -/
private lemma caseII_III_lwy_terms_le {k : ℕ} (hk : 2 ≤ k) {κ lam x D M N₀ H₁ X : ℝ}
    (hκ0 : 0 ≤ κ) (hlam0 : 1 / 2 ≤ lam) (hlam1 : lam ≤ 1)
    (hx : 1 ≤ x) (hD_pos : 0 < D) (hD_hi : D ≤ x / x ^ exponentPairTheta κ lam)
    (hH₁ : 1 ≤ H₁) (hM_pos : 0 < M) (hN_pos : 0 < N₀) (hMN_hi : M * N₀ ≤ 2 * D)
    (hM_lo : D ^ ((1 : ℝ) / 2) / 2 ≤ M) (hM_hi : M ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3))
    (hX_lo : H₁ * x / (2 * M * N₀) ≤ X) (hX_hi : X ≤ H₁ * x / (M * N₀)) :
    (1 / H₁) *
      ((X ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
        H₁ * M ^ ((1 : ℝ) / 2) * N₀ +
        H₁ ^ ((1 : ℝ) / 2) * M * N₀ ^ ((1 : ℝ) / 2) +
        X ^ (-(1 : ℝ) / 2) * H₁ * M * N₀) ≤
      (16 + (2 : ℝ) ^ k) * x ^ exponentPairTheta κ lam := by
  set θ : ℝ := exponentPairTheta κ lam
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hH₁_pos : 0 < H₁ := zero_lt_one.trans_le hH₁
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_lo
  have hθ_lo : (7 : ℝ) / 15 ≤ θ := seven_div_fifteen_le_exponentPairTheta hκ0 hlam0
  have hD_le_pow : D ≤ x ^ (1 - θ) := by
    rwa [Real.rpow_sub hx_pos, Real.rpow_one]
  -- Term 1: exponent-pair term
  have ht1 : (1 / H₁) *
      (X ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) ≤
      8 * x ^ θ := by
    have h22κ_pos : 0 < 2 + 2 * κ := by linarith
    have hinv_pos : 0 < (2 + 2 * κ)⁻¹ := inv_pos.mpr h22κ_pos
    have hX_pow : X ^ κ ≤ (H₁ * x / (M * N₀)) ^ κ :=
      Real.rpow_le_rpow hX_pos.le hX_hi hκ0
    have hinside : X ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ) ≤
        H₁ ^ (2 + 2 * κ) * (8 * x ^ κ * D ^ ((3 + lam) / 2)) := by
      have hstep1 : X ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ) ≤
          (H₁ * x / (M * N₀)) ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX_pow (by positivity))
            (by positivity)) (by positivity)
      have hsimp : (H₁ * x / (M * N₀)) ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ) =
          H₁ ^ (2 + 2 * κ) * x ^ κ * (M * N₀) ^ (2 : ℝ) * M ^ (lam - 1) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hH₁_pos.le hx_pos.le, Real.mul_rpow hM_pos.le hN_pos.le,
          Real.mul_rpow hM_pos.le hN_pos.le]
        have hH_exp : H₁ ^ κ * H₁ ^ (2 + κ) = H₁ ^ (2 + 2 * κ) := by
          rw [← Real.rpow_add hH₁_pos]; congr 1; ring
        have hM_exp : M ^ (1 + κ + lam) / M ^ κ = M ^ (2 : ℝ) * M ^ (lam - 1) := by
          rw [← Real.rpow_sub hM_pos, ← Real.rpow_add hM_pos]; congr 1; ring
        have hN_exp : N₀ ^ (2 + κ) / N₀ ^ κ = N₀ ^ (2 : ℝ) := by
          rw [← Real.rpow_sub hN_pos]; congr 1; ring
        calc H₁ ^ κ * x ^ κ / (M ^ κ * N₀ ^ κ) * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ)
            = (H₁ ^ κ * H₁ ^ (2 + κ)) * x ^ κ *
                ((M ^ (1 + κ + lam) / M ^ κ) * (N₀ ^ (2 + κ) / N₀ ^ κ)) := by ring
          _ = H₁ ^ (2 + 2 * κ) * x ^ κ * (M ^ (2 : ℝ) * N₀ ^ (2 : ℝ)) * M ^ (lam - 1) := by
              rw [hH_exp, hM_exp, hN_exp]; ring
      have hMN_sq : (M * N₀) ^ (2 : ℝ) ≤ 4 * D ^ (2 : ℝ) := by
        calc (M * N₀) ^ (2 : ℝ) ≤ (2 * D) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hMN_hi (by norm_num)
          _ = 4 * D ^ (2 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) hD_pos.le]; norm_num
      have hM_neg : M ^ (lam - 1) ≤ 2 * D ^ ((lam - 1) / 2) := by
        calc M ^ (lam - 1) ≤ (D ^ ((1 : ℝ) / 2) / 2) ^ (lam - 1) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hM_lo (by linarith)
          _ = D ^ ((lam - 1) / 2) / (2 : ℝ) ^ (lam - 1) := by
              rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hD_pos.le]
              congr 2; ring
          _ = (2 : ℝ) ^ (1 - lam) * D ^ ((lam - 1) / 2) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
              congr 2; ring
          _ ≤ 2 * D ^ ((lam - 1) / 2) := by
              have h2pow : (2 : ℝ) ^ (1 - lam) ≤ 2 :=
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
                  (Real.rpow_one 2)
              exact mul_le_mul_of_nonneg_right h2pow (by positivity)
      have hD_comb : D ^ (2 : ℝ) * D ^ ((lam - 1) / 2) = D ^ ((3 + lam) / 2) := by
        rw [← Real.rpow_add hD_pos]; congr 1; ring
      refine hstep1.trans ?_
      rw [hsimp]
      calc H₁ ^ (2 + 2 * κ) * x ^ κ * (M * N₀) ^ (2 : ℝ) * M ^ (lam - 1)
          ≤ H₁ ^ (2 + 2 * κ) * x ^ κ * (4 * D ^ (2 : ℝ)) * (2 * D ^ ((lam - 1) / 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMN_sq (by positivity)) hM_neg (by positivity)
              (by positivity)
        _ = H₁ ^ (2 + 2 * κ) * (8 * x ^ κ * (D ^ (2 : ℝ) * D ^ ((lam - 1) / 2))) := by ring
        _ = H₁ ^ (2 + 2 * κ) * (8 * x ^ κ * D ^ ((3 + lam) / 2)) := by rw [hD_comb]
    calc (1 / H₁) *
          (X ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹)
        ≤ (1 / H₁) * (H₁ ^ (2 + 2 * κ) * (8 * x ^ κ * D ^ ((3 + lam) / 2))) ^ ((2 + 2 * κ)⁻¹) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hinside hinv_pos.le)
            (by positivity)
      _ = (8 : ℝ) ^ ((2 + 2 * κ)⁻¹) *
            (x ^ (κ / (2 + 2 * κ)) * D ^ ((3 + lam) / (4 + 4 * κ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hH₁_pos.le, mul_inv_cancel₀ h22κ_pos.ne', Real.rpow_one,
            ← mul_assoc, one_div_mul_cancel hH₁_pos.ne', one_mul,
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hD_pos.le, mul_assoc]
          have heq1 : κ * (2 + 2 * κ)⁻¹ = κ / (2 + 2 * κ) := (div_eq_mul_inv _ _).symm
          have h44 : (4 + 4 * κ : ℝ) ≠ 0 := by linarith
          have heq2 : (3 + lam) / 2 * (2 + 2 * κ)⁻¹ = (3 + lam) / (4 + 4 * κ) := by
            field_simp [h22κ_pos.ne', h44]; ring
          rw [heq1, heq2]
      _ ≤ 8 * (x ^ (κ / (2 + 2 * κ)) * (x ^ (1 - θ)) ^ ((3 + lam) / (4 + 4 * κ))) := by
          have h8 : (8 : ℝ) ^ ((2 + 2 * κ)⁻¹) ≤ 8 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num)
              (inv_le_one_of_one_le₀ (by linarith))).trans_eq (Real.rpow_one 8)
          have hDpow : D ^ ((3 + lam) / (4 + 4 * κ)) ≤
              (x ^ (1 - θ)) ^ ((3 + lam) / (4 + 4 * κ)) :=
            Real.rpow_le_rpow hD_pos.le hD_le_pow (by positivity)
          exact mul_le_mul h8 (mul_le_mul_of_nonneg_left hDpow (by positivity))
            (by positivity) (by norm_num)
      _ = 8 * x ^ θ := by
          rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
          congr 2
          have h44 : (4 + 4 * κ : ℝ) ≠ 0 := by linarith
          have hden : (4 * κ + lam + 7 : ℝ) ≠ 0 := by linarith
          dsimp [θ]; rw [exponentPairTheta_def]
          field_simp [h22κ_pos.ne', h44, hden]; ring
  -- Term 2: M^(1/2) * N₀
  have ht2 : (1 / H₁) * (H₁ * M ^ ((1 : ℝ) / 2) * N₀) ≤ 4 * x ^ θ := by
    have hsimp : (1 / H₁) * (H₁ * M ^ ((1 : ℝ) / 2) * N₀) = (M * N₀) * M ^ (-(1 : ℝ) / 2) := by
      have hM_split : M ^ ((1 : ℝ) / 2) = M * M ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_one_add' hM_pos.le (by norm_num)]; norm_num
      rw [hM_split]; field_simp [hH₁_pos.ne']
    have hM_neg : M ^ (-(1 : ℝ) / 2) ≤ 2 * D ^ (-(1 : ℝ) / 4) := by
      calc M ^ (-(1 : ℝ) / 2) ≤ (D ^ ((1 : ℝ) / 2) / 2) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hM_lo (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 4) := by
            rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hD_pos.le,
              div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
            norm_num
        _ ≤ 2 * D ^ (-(1 : ℝ) / 4) := by
            have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq
                (Real.rpow_one 2)
            exact mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [hsimp]
    calc (M * N₀) * M ^ (-(1 : ℝ) / 2)
        ≤ (2 * D) * (2 * D ^ (-(1 : ℝ) / 4)) :=
          mul_le_mul hMN_hi hM_neg (by positivity) (by positivity)
      _ = 4 * D ^ ((3 : ℝ) / 4) := by
          have h1 : D * D ^ (-(1 : ℝ) / 4) = D ^ ((3 : ℝ) / 4) := by
            rw [← Real.rpow_one_add' hD_pos.le (by norm_num)]; norm_num
          linarith
      _ ≤ 4 * (x ^ (1 - θ)) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD_pos.le hD_le_pow (by norm_num))
            (by norm_num)
      _ ≤ 4 * x ^ θ := by
          rw [← Real.rpow_mul hx_pos.le]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
  -- Term 3: H₁^(-1/2) * M * N₀^(1/2)
  have ht3 : (1 / H₁) * (H₁ ^ ((1 : ℝ) / 2) * M * N₀ ^ ((1 : ℝ) / 2)) ≤ (2 : ℝ) ^ k * x ^ θ := by
    have hH_le : (1 / H₁) * H₁ ^ ((1 : ℝ) / 2) ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hH₁_pos]
      exact (Real.rpow_le_rpow_of_exponent_le hH₁ (by norm_num)).trans_eq (Real.rpow_one H₁)
    have hprod_le : M * N₀ ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ k * D ^ ((5 : ℝ) / 6) := by
      have hsq : M * N₀ ^ ((1 : ℝ) / 2) = (M * N₀ * M) ^ ((1 : ℝ) / 2) := by
        rw [Real.mul_rpow (by positivity) hM_pos.le, Real.mul_rpow hM_pos.le hN_pos.le,
          mul_right_comm, ← Real.rpow_add hM_pos]; norm_num
      have h2k_sq : 2 * (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ (2 : ℕ) := by
        rw [sq]
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ k :=
          (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ k))
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      rw [hsq]
      calc (M * N₀ * M) ^ ((1 : ℝ) / 2)
          ≤ ((2 * D) * ((2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3))) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity)
              (mul_le_mul hMN_hi hM_hi hM_pos.le (by positivity)) (by norm_num)
        _ ≤ (((2 : ℝ) ^ k) ^ (2 : ℕ) * D ^ ((5 : ℝ) / 3)) ^ ((1 : ℝ) / 2) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            have hD53 : D * D ^ ((2 : ℝ) / 3) = D ^ ((5 : ℝ) / 3) := by
              rw [← Real.rpow_one_add' hD_pos.le (by norm_num)]; norm_num
            rw [show 2 * D * ((2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3)) =
                (2 * (2 : ℝ) ^ k) * (D * D ^ ((2 : ℝ) / 3)) by ring, hD53]
            exact mul_le_mul_of_nonneg_right h2k_sq (by positivity)
        _ = (2 : ℝ) ^ k * D ^ ((5 : ℝ) / 6) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast ((2 : ℝ) ^ k) 2, ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul hD_pos.le]
            norm_num
    calc (1 / H₁) * (H₁ ^ ((1 : ℝ) / 2) * M * N₀ ^ ((1 : ℝ) / 2))
        = ((1 / H₁) * H₁ ^ ((1 : ℝ) / 2)) * (M * N₀ ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ 1 * ((2 : ℝ) ^ k * D ^ ((5 : ℝ) / 6)) :=
          mul_le_mul hH_le hprod_le (by positivity) zero_le_one
      _ ≤ (2 : ℝ) ^ k * (x ^ (1 - θ)) ^ ((5 : ℝ) / 6) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD_pos.le hD_le_pow (by norm_num))
            (by positivity)
      _ ≤ (2 : ℝ) ^ k * x ^ θ := by
          rw [← Real.rpow_mul hx_pos.le]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
  -- Term 4: X^(-1/2) * M * N₀
  have ht4 : (1 / H₁) * (X ^ (-(1 : ℝ) / 2) * H₁ * M * N₀) ≤ 4 * x ^ θ := by
    have hsimp : (1 / H₁) * (X ^ (-(1 : ℝ) / 2) * H₁ * M * N₀) = X ^ (-(1 : ℝ) / 2) * (M * N₀) := by
      field_simp [hH₁_pos.ne']
    have hX_lb : x / (2 * M * N₀) ≤ X :=
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hx_pos.le hH₁) (by positivity)).trans hX_lo
    have hX_neg : X ^ (-(1 : ℝ) / 2) ≤
        (2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) * (M * N₀) ^ ((1 : ℝ) / 2) := by
      calc X ^ (-(1 : ℝ) / 2) ≤ (x / (2 * M * N₀)) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hX_lb (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) * (M * N₀) ^ ((1 : ℝ) / 2) := by
            rw [Real.div_rpow hx_pos.le (by positivity),
              show 2 * M * N₀ = 2 * (M * N₀) by ring,
              Real.mul_rpow (by norm_num) (by positivity),
              div_eq_mul_inv, mul_inv,
              ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_neg (by positivity : 0 ≤ M * N₀)]
            norm_num; ring
    rw [hsimp]
    calc X ^ (-(1 : ℝ) / 2) * (M * N₀)
        ≤ ((2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) * (M * N₀) ^ ((1 : ℝ) / 2)) * (M * N₀) :=
          mul_le_mul_of_nonneg_right hX_neg (by positivity)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) * (M * N₀) ^ ((3 : ℝ) / 2) := by
          have h32 : (M * N₀) ^ ((1 : ℝ) / 2) * (M * N₀) = (M * N₀) ^ ((3 : ℝ) / 2) := by
            rw [mul_comm, ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
          rw [mul_assoc, h32]
      _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) * (2 * D) ^ ((3 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hMN_hi (by norm_num))
            (by positivity)
      _ = 4 * (x ^ (-(1 : ℝ) / 2) * D ^ ((3 : ℝ) / 2)) := by
          rw [Real.mul_rpow (by norm_num) hD_pos.le]
          have h22 : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((3 : ℝ) / 2) = 4 := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
          rw [show (2 : ℝ) ^ ((1 : ℝ) / 2) * x ^ (-(1 : ℝ) / 2) *
              ((2 : ℝ) ^ ((3 : ℝ) / 2) * D ^ ((3 : ℝ) / 2)) =
              ((2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((3 : ℝ) / 2)) *
                (x ^ (-(1 : ℝ) / 2) * D ^ ((3 : ℝ) / 2)) by ring, h22]
      _ ≤ 4 * (x ^ (-(1 : ℝ) / 2) * (x ^ (1 - θ)) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD_pos.le hD_le_pow (by norm_num))
              (by positivity)) (by norm_num)
      _ ≤ 4 * x ^ θ := by
          rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by norm_num)
  linarith

/-- Uniform bound for a single Fourier separation frequency $j \in \mathbb{Z}$ inside a dyadic
$h$-block in Case II & Case III, via Lemma 2.1 (`lemma_LWY`). -/
private lemma caseII_III_fourier_mode_le {k : ℕ} (hk : 2 ≤ k) {κ lam η C_lwy B_k : ℝ}
    (hκ0 : 0 ≤ κ) (hlam0 : 1 / 2 ≤ lam) (hlam1 : lam ≤ 1)
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hC_lwy_pos : 0 < C_lwy)
    (hlwy : ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
      0 < X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
      H ≤ N ^ ((1 : ℝ) - 1) * M ^ (1 : ℝ) → |δ| ≤ η⁻¹ →
      (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
      ‖trilinearSum 1 1 1 X H M N δ a b‖ ≤
        C_lwy * ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
          H * M ^ ((1 : ℝ) / 2) * N +
          H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
          X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ η)
    {x D M N₀ H₁ U₁ U₂ L : ℝ} {δ r : ℕ} {B_r : Finset ℕ} {W₁ W₂ : ℕ → ℕ} {A : ℕ → ℂ}
    (hx_ge1 : 1 ≤ x) (hD_pos : 0 < D) (hD_hi_x : D ≤ x / x ^ exponentPairTheta κ lam)
    (hδ : δ ≤ 1) (hN₁ : 1 ≤ N₀) (hNM : N₀ ≤ M)
    (hMN_lo : D / 4 ≤ M * N₀) (hMN_hi : M * N₀ ≤ 2 * D)
    (hM_lo : D ^ ((1 : ℝ) / 2) / 2 ≤ M) (hM_hi : M ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3))
    (hB_sub : B_r ⊆ dyadicBlock r) (hne : B_r.Nonempty)
    (hH₁_def : H₁ = if r = 0 then 1 else (2 : ℝ) ^ (r - 1))
    (hH₁_ge1 : 1 ≤ H₁) (hH₁_le_M : H₁ ≤ M) (hH₁_le_D : H₁ ≤ D)
    (hU₁_pos : 0 < U₁) (hU₂_pos : 0 < U₂)
    (hU_prod_le : U₁ * U₂ ≤ B_k ^ 2 * 8 ^ η * x ^ η)
    (hA_norm : ∀ h ∈ B_r, ‖A h‖ ≤ 1)
    (hW₁_le : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, (W₁ m : ℝ) ≤ U₁)
    (hW₂_le : ∀ n ∈ Finset.Ioc ⌊N₀⌋₊ ⌊2 * N₀⌋₊, (W₂ n : ℝ) ≤ U₂) (j : ℤ) :
    (1 / H₁) *
      ‖∑ p ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊N₀⌋₊ ⌊2 * N₀⌋₊,
        (∑ h ∈ B_r, A h * ((W₁ p.1 : ℂ) * (W₂ p.2 : ℂ) *
          CircleMethod.stdExp ((h : ℝ) * x / ((p.1 * p.2 + δ : ℕ) : ℝ)))) *
        CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
        CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖ ≤
      C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η *
        x ^ (exponentPairTheta κ lam + 2 * η) := by
  classical
  set θ : ℝ := exponentPairTheta κ lam
  set I_M : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  set I_N : Finset ℕ := Finset.Ioc ⌊N₀⌋₊ ⌊2 * N₀⌋₊
  have hx_pos : 0 < x := by linarith
  have hM_ge1 : 1 ≤ M := hN₁.trans hNM
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N₀ := by linarith
  have hH₁_pos : 0 < H₁ := by linarith
  have hMN_pos : 0 < M * N₀ := mul_pos hM_pos hN_pos
  set X : ℝ := if r = 0 then x / (2 * M * N₀) else H₁ * x / (M * N₀)
  have hX_lo : H₁ * x / (2 * M * N₀) ≤ X := by
    dsimp [X]; rw [hH₁_def]; split_ifs
    · simp
    · exact div_le_div_of_nonneg_left (by positivity) hMN_pos (by linarith)
  have hX_hi : X ≤ H₁ * x / (M * N₀) := by
    dsimp [X]; rw [hH₁_def]; split_ifs
    · rw [one_mul]; exact div_le_div_of_nonneg_left hx_pos.le hMN_pos (by linarith)
    · exact le_rfl
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_lo
  have hX_le_4x : X ≤ 4 * x := by
    refine hX_hi.trans ?_
    rw [div_le_iff₀ hMN_pos]
    calc H₁ * x ≤ D * x := mul_le_mul_of_nonneg_right hH₁_le_D hx_pos.le
      _ = 4 * x * (D / 4) := by ring
      _ ≤ 4 * x * (M * N₀) := mul_le_mul_of_nonneg_left hMN_lo (by positivity)
  let b_j : ℕ → ℂ := fun m ↦
    (((W₁ m : ℝ) / U₁ : ℝ) : ℂ) * CircleMethod.stdExp (((j : ℝ) / L) * Real.log (m : ℝ))
  let a_raw : ℕ → ℕ → ℂ := fun h n ↦
    (if h ∈ B_r then A h else 0) * (((W₂ n : ℝ) / U₂ : ℝ) : ℂ) *
      CircleMethod.stdExp (((j : ℝ) / L) * Real.log (n : ℝ))
  let a_j : ℕ → ℕ → ℂ := fun h' n ↦
    if r = 0 then (if h' = 2 then a_raw 1 n else 0) else a_raw h' n
  have hb_norm : ∀ m ∈ I_M, ‖b_j m‖ ≤ 1 := fun m hm ↦ by
    dsimp [b_j]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hU₁_pos.le),
      CircleMethod.norm_stdExp, mul_one]
    exact (div_le_one hU₁_pos).mpr (hW₁_le m hm)
  have ha_raw_norm : ∀ h n, n ∈ I_N → ‖a_raw h n‖ ≤ 1 := fun h n hn ↦ by
    dsimp [a_raw]
    rw [norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hU₂_pos.le)]
    have h1 : ‖if h ∈ B_r then A h else 0‖ ≤ 1 := by
      split_ifs with hh
      · exact hA_norm h hh
      · simp
    exact (mul_le_mul h1 ((div_le_one hU₂_pos).mpr (hW₂_le n hn))
      (div_nonneg (Nat.cast_nonneg _) hU₂_pos.le) zero_le_one).trans_eq (one_mul 1)
  have ha_norm : ∀ h' ∈ Finset.Ioc ⌊H₁⌋₊ ⌊2 * H₁⌋₊, ∀ n ∈ I_N, ‖a_j h' n‖ ≤ 1 :=
    fun h' _ n hn ↦ by
      dsimp [a_j]; split_ifs
      · exact ha_raw_norm 1 n hn
      · simp
      · exact ha_raw_norm h' n hn
  have htril_eq :
      ∑ p ∈ I_M ×ˢ I_N,
        (∑ h ∈ B_r, A h * ((W₁ p.1 : ℂ) * (W₂ p.2 : ℂ) *
          CircleMethod.stdExp ((h : ℝ) * x / ((p.1 * p.2 + δ : ℕ) : ℝ)))) *
        CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
        CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ)) =
      ((U₁ * U₂ : ℝ) : ℂ) * trilinearSum 1 1 1 X H₁ M N₀ (δ : ℝ) a_j b_j := by
    rw [trilinearSum_def, Finset.mul_sum]
    have hU₁_ne : (U₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU₁_pos.ne'
    have hU₂_ne : (U₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU₂_pos.ne'
    have hU12_cancel : ∀ m n : ℕ,
        ((U₁ * U₂ : ℝ) : ℂ) *
          (((W₂ n : ℝ) / U₂ : ℝ) : ℂ) * (((W₁ m : ℝ) / U₁ : ℝ) : ℂ) =
          (W₁ m : ℂ) * (W₂ n : ℂ) := fun m n ↦ by
      push_cast
      rw [show (U₁ : ℂ) * (U₂ : ℂ) * ((W₂ n : ℂ) / (U₂ : ℂ)) * ((W₁ m : ℂ) / (U₁ : ℂ)) =
          ((U₁ : ℂ) * ((W₁ m : ℂ) / (U₁ : ℂ))) * ((U₂ : ℂ) * ((W₂ n : ℂ) / (U₂ : ℂ))) by ring,
        mul_div_cancel₀ _ hU₁_ne, mul_div_cancel₀ _ hU₂_ne]
    have hlhs : ∑ p ∈ I_M ×ˢ I_N,
          (∑ h ∈ B_r, A h * ((W₁ p.1 : ℂ) * (W₂ p.2 : ℂ) *
            CircleMethod.stdExp ((h : ℝ) * x / ((p.1 * p.2 + δ : ℕ) : ℝ)))) *
          CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
          CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ)) =
        ∑ h ∈ B_r, ∑ m ∈ I_M, ∑ n ∈ I_N,
          A h * (W₁ m : ℂ) * (W₂ n : ℂ) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (m : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (n : ℝ)) *
            CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hlhs]
    by_cases hr0 : r = 0
    · have hH₁_one : H₁ = 1 := by simp [hH₁_def, hr0]
      have hX_val : X = x / (2 * M * N₀) := by simp [X, hr0]
      have hBr_one : B_r = {1} := by
        have hsub : B_r ⊆ {1} := by
          intro u hu; exact by simpa [hr0, dyadicBlock_zero] using hB_sub hu
        obtain ⟨u, hu⟩ := hne
        have hu1 : u = 1 := Finset.mem_singleton.mp (hsub hu)
        exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr (hu1 ▸ hu))
      have hIoc_two : Finset.Ioc ⌊H₁⌋₊ ⌊2 * H₁⌋₊ = {2} := by
        rw [hH₁_one]; norm_num
      rw [hBr_one, hIoc_two, Finset.sum_singleton, Finset.sum_singleton, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hphase : X * (M ^ (1 : ℝ) * N₀ ^ (1 : ℝ) / H₁ ^ (1 : ℝ)) *
          (((2 : ℕ) : ℝ) ^ (1 : ℝ) / ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) + (δ : ℝ))) =
          ((1 : ℕ) : ℝ) * x / ((m * n + δ : ℕ) : ℝ) := by
        rw [hH₁_one, hX_val, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
          Real.rpow_one, Real.rpow_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one, one_mul, div_one]
        have h1 : x / (2 * M * N₀) * (M * N₀) * 2 = x := by
          have hMN_ne : M * N₀ ≠ 0 := hMN_pos.ne'
          rw [show 2 * M * N₀ = 2 * (M * N₀) by ring, div_mul_eq_mul_div,
            mul_div_mul_right _ _ hMN_ne, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        rw [mul_div_assoc', h1]
      rw [hphase]
      have h1_mem : 1 ∈ B_r := by rw [hBr_one]; simp
      dsimp only [a_j, a_raw, b_j]
      simp only [hr0, ↓reduceIte, h1_mem]
      calc A 1 * (W₁ m : ℂ) * (W₂ n : ℂ) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (m : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (n : ℝ)) *
            CircleMethod.stdExp (((1 : ℕ) : ℝ) * x / ((m * n + δ : ℕ) : ℝ))
          = A 1 * ((W₁ m : ℂ) * (W₂ n : ℂ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (m : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (n : ℝ)) *
            CircleMethod.stdExp (((1 : ℕ) : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) := by ring
        _ = A 1 * (((U₁ * U₂ : ℝ) : ℂ) *
              (((W₂ n : ℝ) / U₂ : ℝ) : ℂ) * (((W₁ m : ℝ) / U₁ : ℝ) : ℂ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (m : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (n : ℝ)) *
            CircleMethod.stdExp (((1 : ℕ) : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) := by
            rw [hU12_cancel m n]
        _ = _ := by ring
    · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hH₁_pow : H₁ = ((2 ^ r' : ℕ) : ℝ) := by simp [hH₁_def, hr']
      have hX_val : X = H₁ * x / (M * N₀) := by simp [X, hr0]
      have hIoc_blk : Finset.Ioc ⌊H₁⌋₊ ⌊2 * H₁⌋₊ = dyadicBlock r := by
        rw [hH₁_pow, Nat.floor_natCast, show 2 * ((2 ^ r' : ℕ) : ℝ) = ((2 ^ (r' + 1) : ℕ) : ℝ) by
          rw [pow_succ']; push_cast; ring, Nat.floor_natCast, hr', dyadicBlock_succ]
      rw [hIoc_blk]
      have hsum_Br : ∑ h ∈ dyadicBlock r,
          ((U₁ * U₂ : ℝ) : ℂ) * ∑ m ∈ I_M, ∑ n ∈ I_N,
            a_j h n * b_j m * CircleMethod.stdExp (X * (M ^ (1 : ℝ) * N₀ ^ (1 : ℝ) / H₁ ^ (1 : ℝ)) *
              ((h : ℝ) ^ (1 : ℝ) / ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) + (δ : ℝ)))) =
          ∑ h ∈ B_r,
            ((U₁ * U₂ : ℝ) : ℂ) * ∑ m ∈ I_M, ∑ n ∈ I_N,
              a_j h n * b_j m *
                CircleMethod.stdExp (X * (M ^ (1 : ℝ) * N₀ ^ (1 : ℝ) / H₁ ^ (1 : ℝ)) *
                  ((h : ℝ) ^ (1 : ℝ) / ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) + (δ : ℝ)))) := by
        symm
        refine Finset.sum_subset hB_sub fun h _ hnot ↦ ?_
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
        dsimp [a_j, a_raw]; simp [hr0, hnot]
      rw [hsum_Br]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hphase : X * (M ^ (1 : ℝ) * N₀ ^ (1 : ℝ) / H₁ ^ (1 : ℝ)) *
          ((h : ℝ) ^ (1 : ℝ) / ((m : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ) + (δ : ℝ))) =
          (h : ℝ) * x / ((m * n + δ : ℕ) : ℝ) := by
        rw [hX_val, Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one,
          Real.rpow_one, Real.rpow_one, Nat.cast_add, Nat.cast_mul]
        have h1 : H₁ * x / (M * N₀) * (M * N₀ / H₁) = x := by
          have hMN_ne : M * N₀ ≠ 0 := hMN_pos.ne'
          have hH_ne : H₁ ≠ 0 := hH₁_pos.ne'
          rw [div_mul_div_comm, show H₁ * x * (M * N₀) = (M * N₀ * H₁) * x by ring,
            mul_div_cancel_left₀ _ (mul_ne_zero hMN_ne hH_ne)]
        rw [h1, mul_div_assoc', mul_comm x]
      rw [hphase]
      dsimp only [a_j, a_raw, b_j]
      simp only [hr0, ↓reduceIte, hh]
      calc A h * (W₁ m : ℂ) * (W₂ n : ℂ) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (m : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (n : ℝ)) *
            CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ))
          = A h * ((W₁ m : ℂ) * (W₂ n : ℂ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (m : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (n : ℝ)) *
            CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) := by ring
        _ = A h * (((U₁ * U₂ : ℝ) : ℂ) *
              (((W₂ n : ℝ) / U₂ : ℝ) : ℂ) * (((W₁ m : ℝ) / U₁ : ℝ) : ℂ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (m : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (n : ℝ)) *
            CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ)) := by
            rw [hU12_cancel m n]
        _ = _ := by ring
  have hδ_abs : |(δ : ℝ)| ≤ η⁻¹ := by
    rw [abs_of_nonneg (Nat.cast_nonneg δ)]
    have h1 : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
    have h2 : (4 : ℝ) ≤ η⁻¹ := by
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hη]
      linarith
    linarith
  have hH₁_cond : H₁ ≤ N₀ ^ ((1 : ℝ) - 1) * M ^ (1 : ℝ) := by
    simpa using hH₁_le_M
  have hbd := hlwy hX_pos hH₁_ge1 hM_ge1 hN₁ hH₁_cond hδ_abs ha_norm hb_norm
  have hterms := caseII_III_lwy_terms_le hk hκ0 hlam0 hlam1 hx_ge1 hD_pos hD_hi_x hH₁_ge1
    hM_pos hN_pos hMN_hi hM_lo hM_hi hX_lo hX_hi
  have hX_rpow : X ^ η ≤ 4 ^ η * x ^ η :=
    (Real.rpow_le_rpow hX_pos.le hX_le_4x hη.le).trans_eq (Real.mul_rpow (by norm_num) hx_pos.le)
  rw [htril_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hstep1 : (1 / H₁) * ‖trilinearSum 1 1 1 X H₁ M N₀ (δ : ℝ) a_j b_j‖ ≤
      C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * x ^ (θ + η) := by
    calc (1 / H₁) * ‖trilinearSum 1 1 1 X H₁ M N₀ (δ : ℝ) a_j b_j‖
        ≤ (1 / H₁) * (C_lwy *
            ((X ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
              H₁ * M ^ ((1 : ℝ) / 2) * N₀ +
              H₁ ^ ((1 : ℝ) / 2) * M * N₀ ^ ((1 : ℝ) / 2) +
              X ^ (-(1 : ℝ) / 2) * H₁ * M * N₀) * X ^ η) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = C_lwy * ((1 / H₁) *
            ((X ^ κ * H₁ ^ (2 + κ) * M ^ (1 + κ + lam) * N₀ ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
              H₁ * M ^ ((1 : ℝ) / 2) * N₀ +
              H₁ ^ ((1 : ℝ) / 2) * M * N₀ ^ ((1 : ℝ) / 2) +
              X ^ (-(1 : ℝ) / 2) * H₁ * M * N₀)) * X ^ η := by ring
      _ ≤ C_lwy * ((16 + (2 : ℝ) ^ k) * x ^ θ) * (4 ^ η * x ^ η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hterms hC_lwy_pos.le) hX_rpow
            (by positivity) (by positivity)
      _ = C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * x ^ (θ + η) := by
          rw [Real.rpow_add hx_pos]; ring
  calc (1 / H₁) * (U₁ * U₂ * ‖trilinearSum 1 1 1 X H₁ M N₀ (δ : ℝ) a_j b_j‖)
      = (U₁ * U₂) * ((1 / H₁) * ‖trilinearSum 1 1 1 X H₁ M N₀ (δ : ℝ) a_j b_j‖) := by ring
    _ ≤ (B_k ^ 2 * 8 ^ η * x ^ η) * (C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * x ^ (θ + η)) :=
        mul_le_mul hU_prod_le hstep1 (by positivity) (by positivity)
    _ = C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η * x ^ (θ + 2 * η) := by
        have hpow : x ^ η * x ^ (θ + η) = x ^ (θ + 2 * η) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        rw [show (B_k ^ 2 * 8 ^ η * x ^ η) * (C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * x ^ (θ + η)) =
            C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η * (x ^ η * x ^ (θ + η)) by ring,
          hpow]

/-- Single dyadic $h$-block bound in Case II & Case III using unit-phase norm removal, Vaaler
product separation (`norm_sum_filter_prod_Ioc_le_vaaler`), and Lemma 2.1 (`lemma_LWY`). -/
private lemma caseII_III_block_le {k : ℕ} (hk : 2 ≤ k) {κ lam η C_lwy B_k : ℝ}
    (hκ0 : 0 ≤ κ) (hlam0 : 1 / 2 ≤ lam) (hlam1 : lam ≤ 1)
    (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hC_lwy_pos : 0 < C_lwy) (hBk_pos : 0 < B_k)
    (hlwy : ∀ {X H M N δ : ℝ} {a : ℕ → ℕ → ℂ} {b : ℕ → ℂ},
      0 < X → 1 ≤ H → 1 ≤ M → 1 ≤ N →
      H ≤ N ^ ((1 : ℝ) - 1) * M ^ (1 : ℝ) → |δ| ≤ η⁻¹ →
      (∀ h ∈ Finset.Ioc ⌊H⌋₊ ⌊2 * H⌋₊, ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a h n‖ ≤ 1) →
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖b m‖ ≤ 1) →
      ‖trilinearSum 1 1 1 X H M N δ a b‖ ≤
        C_lwy * ((X ^ κ * H ^ (2 + κ) * M ^ (1 + κ + lam) * N ^ (2 + κ)) ^ ((2 + 2 * κ)⁻¹) +
          H * M ^ ((1 : ℝ) / 2) * N +
          H ^ ((1 : ℝ) / 2) * M * N ^ ((1 : ℝ) / 2) +
          X ^ (-(1 : ℝ) / 2) * H * M * N) * X ^ η)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (divisorCount k m : ℝ) ≤ B_k * (m : ℝ) ^ η)
    {x D M N₀ : ℝ} {D_hi δ t₁ t₂ r : ℕ} {W₁ W₂ : ℕ → ℕ}
    (hx : 64 ≤ x) (hD_lo : x ^ exponentPairTheta κ lam ≤ D)
    (hD_hi_x : D ≤ x / x ^ exponentPairTheta κ lam) (hD_hi : D_hi ≤ ⌊2 * D⌋₊) (hδ : δ ≤ 1)
    (ht : t₁ + t₂ = k)
    (hW₁ : ∀ m, W₁ m ≤ divisorCount t₁ m) (hW₂ : ∀ n, W₂ n ≤ divisorCount t₂ n)
    (hN₁ : 1 ≤ N₀) (hNM : N₀ ≤ M)
    (hMN_lo : D / 4 ≤ M * N₀) (hMN_hi : M * N₀ ≤ 2 * D)
    (hM_lo : D ^ ((1 : ℝ) / 2) / 2 ≤ M) (hM_hi : M ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3)) :
    ∑ h ∈ (dyadicBlock r).filter (· ≤ ⌊D / x ^ exponentPairTheta κ lam⌋₊), (1 / (h : ℝ)) *
      ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊N₀⌋₊ ⌊2 * N₀⌋₊).filter (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
          (W₁ m : ℂ) * (W₂ n : ℂ) *
            CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ))‖ ≤
      (C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η *
            (1 + 2 * (1 + η⁻¹ * 2 ^ η)) +
          512 * (12 * Real.log 2) ^ 2 * B_k ^ 2 * 8 ^ η) *
        x ^ (exponentPairTheta κ lam + 4 * η) := by
  classical
  set θ : ℝ := exponentPairTheta κ lam
  set H : ℕ := ⌊D / x ^ θ⌋₊
  set B_r : Finset ℕ := (dyadicBlock r).filter (· ≤ H)
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hθ_lo : (7 : ℝ) / 15 ≤ θ := seven_div_fifteen_le_exponentPairTheta hκ0 hlam0
  have hθ_pos : 0 < θ := by linarith
  have hD_ge4 : 4 ≤ D := by
    have h4 : (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := by
      have : ((4 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 4 := by
        rw [← Real.rpow_natCast (4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
      simpa [show (4 : ℝ) ^ (3 : ℕ) = 64 by norm_num] using this.symm
    calc (4 : ℝ) = (64 : ℝ) ^ ((1 : ℝ) / 3) := h4
      _ ≤ (64 : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ x ^ θ := Real.rpow_le_rpow (by norm_num) hx hθ_pos.le
      _ ≤ D := hD_lo
  have hD_ge1 : 1 ≤ D := by linarith
  have hD_pos : 0 < D := by linarith
  have hD_le_x : D ≤ x := hD_hi_x.trans (div_le_self hx_pos.le (Real.one_le_rpow hx_ge1 hθ_pos.le))
  have hM_ge1 : 1 ≤ M := hN₁.trans hNM
  have hM_pos : 0 < M := by linarith
  have hN_pos : 0 < N₀ := by linarith
  by_cases hne : B_r.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  set H₁ : ℝ := if r = 0 then 1 else (2 : ℝ) ^ (r - 1)
  have hH₁_ge1 : 1 ≤ H₁ := by
    dsimp [H₁]; split_ifs
    · exact le_rfl
    · exact one_le_pow₀ (by norm_num)
  have hH₁_pos : 0 < H₁ := by linarith
  have hH₁_le_H : H₁ ≤ (H : ℝ) := by
    obtain ⟨h₀, hh₀⟩ := hne
    have hh₀_mem := Finset.mem_filter.mp hh₀
    dsimp [H₁]; split_ifs with hr0
    · subst hr0
      have hh1 : h₀ = 1 := Finset.mem_singleton.mp (by simpa [dyadicBlock_zero] using hh₀_mem.1)
      exact_mod_cast (by omega : 1 ≤ H)
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hh_gt : 2 ^ r' < h₀ :=
        (Finset.mem_Ioc.mp (by simpa [dyadicBlock_succ] using hh₀_mem.1)).1
      simpa using (by exact_mod_cast (by omega : 2 ^ r' ≤ H) : ((2 ^ r' : ℕ) : ℝ) ≤ H)
  have hH_le_M : (H : ℝ) ≤ M := by
    have hH_le : (H : ℝ) ≤ D / x ^ θ := Nat.floor_le (by positivity)
    have h4_le : (4 : ℝ) ≤ x ^ (3 * θ - 1) := by
      have h32 : (4 : ℝ) = (32 : ℝ) ^ ((2 : ℝ) / 5) := by
        have : ((2 : ℝ) ^ (5 : ℕ)) ^ ((2 : ℝ) / 5) = 4 := by
          rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num)]; norm_num
        simpa [show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num] using this.symm
      calc (4 : ℝ) = (32 : ℝ) ^ ((2 : ℝ) / 5) := h32
        _ ≤ (32 : ℝ) ^ (3 * θ - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ x ^ (3 * θ - 1) := Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith)
    have h4D_le : 4 * D ≤ (x ^ θ) ^ 2 := by
      have hD_pow : D ≤ x ^ (1 - θ) := by rwa [Real.rpow_sub hx_pos, Real.rpow_one]
      have hsq : (x ^ θ) ^ 2 = x ^ (3 * θ - 1) * x ^ (1 - θ) := by
        rw [← Real.rpow_natCast (x ^ θ) 2, ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
        congr 1; ring
      rw [hsq]
      exact mul_le_mul h4_le hD_pow hD_pos.le (by positivity)
    have h2sq : 2 * D ^ ((1 : ℝ) / 2) ≤ x ^ θ := by
      nlinarith [show (2 * D ^ ((1 : ℝ) / 2)) ^ 2 = 4 * D by
        rw [mul_pow, ← Real.rpow_natCast (D ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hD_pos.le]
        norm_num, show 0 ≤ x ^ θ by positivity]
    have hdiv_le : D / x ^ θ ≤ D ^ ((1 : ℝ) / 2) / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have hD_half : D ^ ((1 : ℝ) / 2) * D ^ ((1 : ℝ) / 2) = D := by
        rw [← Real.rpow_add hD_pos]; norm_num
      nlinarith [show 0 ≤ D ^ ((1 : ℝ) / 2) by positivity]
    exact hH_le.trans (hdiv_le.trans hM_lo)
  have hH₁_le_M : H₁ ≤ M := hH₁_le_H.trans hH_le_M
  have hBr_card : (B_r.card : ℝ) ≤ H₁ := by
    have hsub : B_r.card ≤ (dyadicBlock r).card := Finset.card_le_card (Finset.filter_subset _ _)
    refine (by exact_mod_cast hsub : (B_r.card : ℝ) ≤ (dyadicBlock r).card).trans ?_
    dsimp [H₁]; split_ifs with hr0
    · subst hr0; simp [dyadicBlock_zero]
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      rw [dyadicBlock_succ, Nat.card_Ioc,
        show 2 ^ (r' + 1) - 2 ^ r' = 2 ^ r' by rw [pow_succ']; omega]
      simp
  have hH₁_le_h : ∀ h ∈ B_r, H₁ ≤ (h : ℝ) := fun h hh ↦ by
    have hh_blk : h ∈ dyadicBlock r := (Finset.mem_filter.mp hh).1
    dsimp [H₁]; split_ifs with hr0
    · subst hr0
      have : h = 1 := Finset.mem_singleton.mp (by simpa [dyadicBlock_zero] using hh_blk)
      subst this; norm_num
    · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hgt : 2 ^ r' < h := (Finset.mem_Ioc.mp (by simpa [dyadicBlock_succ] using hh_blk)).1
      simpa using (by exact_mod_cast hgt.le : ((2 ^ r' : ℕ) : ℝ) ≤ h)
  -- Setup I_M, I_N, inner sums z h, and unit phases A h
  set I_M : Finset ℕ := Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊
  set I_N : Finset ℕ := Finset.Ioc ⌊N₀⌋₊ ⌊2 * N₀⌋₊
  have hIM_pos : ∀ m ∈ I_M, 1 ≤ m := fun m hm ↦ by
    have hfl : 1 ≤ ⌊M⌋₊ := Nat.floor_pos.mpr hM_ge1
    have := (Finset.mem_Ioc.mp hm).1; omega
  have hIN_pos : ∀ n ∈ I_N, 1 ≤ n := fun n hn ↦ by
    have hfl : 1 ≤ ⌊N₀⌋₊ := Nat.floor_pos.mpr hN₁
    have := (Finset.mem_Ioc.mp hn).1; omega
  have hIM_bounds : ∀ m ∈ I_M, M < (m : ℝ) ∧ (m : ℝ) ≤ 2 * M := fun m hm ↦ by
    rw [Finset.mem_Ioc] at hm
    exact ⟨(Nat.floor_lt hM_pos.le).mp hm.1,
      (by exact_mod_cast hm.2 : (m : ℝ) ≤ ⌊2 * M⌋₊).trans (Nat.floor_le (by positivity))⟩
  have hIN_bounds : ∀ n ∈ I_N, N₀ < (n : ℝ) ∧ (n : ℝ) ≤ 2 * N₀ := fun n hn ↦ by
    rw [Finset.mem_Ioc] at hn
    exact ⟨(Nat.floor_lt hN_pos.le).mp hn.1,
      (by exact_mod_cast hn.2 : (n : ℝ) ≤ ⌊2 * N₀⌋₊).trans (Nat.floor_le (by positivity))⟩
  let z : ℕ → ℂ := fun h ↦
    ∑ m ∈ I_M,
      ∑ n ∈ I_N.filter (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
        (W₁ m : ℂ) * (W₂ n : ℂ) *
          CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ))
  let c : ℕ → ℂ := fun h ↦ if z h = 0 then 0 else star (z h) / (‖z h‖ : ℂ)
  let A : ℕ → ℂ := fun h ↦ ((H₁ / (h : ℝ) : ℝ) : ℂ) * c h
  have hA_norm : ∀ h ∈ B_r, ‖A h‖ ≤ 1 := fun h hh ↦ by
    have hh_pos : (0 : ℝ) < h := lt_of_lt_of_le hH₁_pos (hH₁_le_h h hh)
    have hfrac : H₁ / (h : ℝ) ≤ 1 := (div_le_one hh_pos).mpr (hH₁_le_h h hh)
    have hc_le : ‖c h‖ ≤ 1 := by
      dsimp [c]; split_ifs with hz
      · simp
      · have hnz : ‖z h‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self hnz]
    dsimp [A]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hH₁_pos.le hh_pos.le)]
    exact (mul_le_mul hfrac hc_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsum_norm_eq : ∑ h ∈ B_r, (1 / (h : ℝ)) * ‖z h‖ = (1 / H₁) * ‖∑ h ∈ B_r, A h * z h‖ := by
    have hterm : ∀ h ∈ B_r, A h * z h = ((H₁ * ((1 / (h : ℝ)) * ‖z h‖) : ℝ) : ℂ) := fun h hh ↦ by
      have hh_pos : (0 : ℝ) < h := lt_of_lt_of_le hH₁_pos (hH₁_le_h h hh)
      dsimp [A, c]
      split_ifs with hz
      · simp [hz]
      · have hnz : (‖z h‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        have hcz : star (z h) / (‖z h‖ : ℂ) * z h = (‖z h‖ : ℂ) := by
          rw [div_mul_eq_mul_div, show star (z h) * z h = (‖z h‖ : ℂ) * (‖z h‖ : ℂ) by
            simpa [sq, Complex.normSq_eq_norm_sq] using Complex.conj_mul' (z h)]
          exact mul_div_cancel_left₀ _ hnz
        rw [mul_assoc, ← Complex.star_def, hcz]
        push_cast; field_simp [hh_pos.ne']
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, ← Finset.mul_sum,
      Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg hH₁_pos.le (Finset.sum_nonneg fun _ _ ↦ by positivity))]
    field_simp [hH₁_pos.ne']
  -- Swap sums to apply Vaaler product separation
  let F : ℕ × ℕ → ℂ := fun p ↦
    ∑ h ∈ B_r, A h * ((W₁ p.1 : ℂ) * (W₂ p.2 : ℂ) *
      CircleMethod.stdExp ((h : ℝ) * x / ((p.1 * p.2 + δ : ℕ) : ℝ)))
  have hswap : ∑ h ∈ B_r, A h * z h =
      ∑ p ∈ (I_M ×ˢ I_N).filter (fun p ↦ ⌊D⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ D_hi), F p := by
    have hz_eq : ∀ h, A h * z h =
        ∑ p ∈ (I_M ×ˢ I_N).filter (fun p ↦ ⌊D⌋₊ < p.1 * p.2 ∧ p.1 * p.2 ≤ D_hi),
          A h * ((W₁ p.1 : ℂ) * (W₂ p.2 : ℂ) *
            CircleMethod.stdExp ((h : ℝ) * x / ((p.1 * p.2 + δ : ℕ) : ℝ))) := fun h ↦ by
      dsimp [z]
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_product', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> ring
    simp_rw [hz_eq]
    rw [Finset.sum_comm]
  -- Apply Vaaler product separation with k' = 3, J = ⌈D^2⌉₊
  set J : ℕ := ⌈D ^ 2⌉₊
  set L : ℝ := (2 * ((3 : ℕ) : ℝ) + 6) * Real.log 2
  have hL_eq : L = 12 * Real.log 2 := by dsimp [L]; norm_num
  have hJ_ge1 : 1 ≤ J := Nat.ceil_pos.mpr (sq_pos_of_pos hD_pos)
  have hprod_rng : ∀ m ∈ I_M, ∀ n ∈ I_N,
      (2 : ℝ) ^ (-(3 : ℤ)) * D ≤ (m : ℝ) * (n : ℝ) ∧
        (m : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) * D := by
    intro m hm n hn
    obtain ⟨hm_lo, hm_hi⟩ := hIM_bounds m hm
    obtain ⟨hn_lo, hn_hi⟩ := hIN_bounds n hn
    constructor
    · have h1 : M * N₀ ≤ (m : ℝ) * (n : ℝ) :=
        mul_le_mul hm_lo.le hn_lo.le hN_pos.le (by positivity)
      have h2 : (2 : ℝ) ^ (-(3 : ℤ)) * D = D / 8 := by norm_num; ring
      rw [h2]; linarith
    · have h1 : (m : ℝ) * (n : ℝ) ≤ (2 * M) * (2 * N₀) :=
        mul_le_mul hm_hi hn_hi (Nat.cast_nonneg n) (by positivity)
      have h2 : (2 : ℝ) ^ (3 : ℕ) * D = 8 * D := by norm_num
      rw [h2]; linarith
  have hvaaler := norm_sum_filter_prod_Ioc_le_vaaler I_M I_N F hD_ge1 hD_hi hIM_pos hIN_pos
    hprod_rng J
  -- Divisor-weight normalization
  set U₁ : ℝ := B_k * (2 * M) ^ η
  set U₂ : ℝ := B_k * (2 * N₀) ^ η
  have hU₁_pos : 0 < U₁ := by positivity
  have hU₂_pos : 0 < U₂ := by positivity
  have hW₁_le : ∀ m ∈ I_M, (W₁ m : ℝ) ≤ U₁ := fun m hm ↦ by
    have hm1 := hIM_pos m hm
    have h1 : (W₁ m : ℝ) ≤ (divisorCount k m : ℝ) := by
      exact_mod_cast (hW₁ m).trans (divisorCount_mono_left (by omega : t₁ ≤ k) hm1)
    exact h1.trans ((hdiv m hm1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hIM_bounds m hm).2 hη.le)
        hBk_pos.le))
  have hW₂_le : ∀ n ∈ I_N, (W₂ n : ℝ) ≤ U₂ := fun n hn ↦ by
    have hn1 := hIN_pos n hn
    have h1 : (W₂ n : ℝ) ≤ (divisorCount k n : ℝ) := by
      exact_mod_cast (hW₂ n).trans (divisorCount_mono_left (by omega : t₂ ≤ k) hn1)
    exact h1.trans ((hdiv n hn1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hIN_bounds n hn).2 hη.le)
        hBk_pos.le))
  have hU_prod_le : U₁ * U₂ ≤ B_k ^ 2 * 8 ^ η * x ^ η := by
    calc U₁ * U₂ = B_k ^ 2 * (4 * (M * N₀)) ^ η := by
          dsimp [U₁, U₂]
          rw [show (4 * (M * N₀)) ^ η = (2 * M) ^ η * (2 * N₀) ^ η by
            rw [show 4 * (M * N₀) = (2 * M) * (2 * N₀) by ring,
              Real.mul_rpow (by positivity) (by positivity)]]
          ring
      _ ≤ B_k ^ 2 * (8 * x) ^ η :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith) hη.le) (by positivity)
      _ = B_k ^ 2 * 8 ^ η * x ^ η := by
          rw [Real.mul_rpow (by norm_num) hx_pos.le]; ring
  -- Uniform Lemma 2.1 bound for every Fourier frequency j : ℤ
  have hH₁_le_D : H₁ ≤ D := hH₁_le_H.trans
    ((Nat.floor_le (by positivity)).trans
      (div_le_self hD_pos.le (Real.one_le_rpow hx_ge1 hθ_pos.le)))
  have hfourier : ∀ j : ℤ,
      (1 / H₁) *
        ‖∑ p ∈ I_M ×ˢ I_N, F p *
          CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
          CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖ ≤
        C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η * x ^ (θ + 2 * η) := fun j ↦
    caseII_III_fourier_mode_le hk hκ0 hlam0 hlam1 hη hη4 hC_lwy_pos hlwy
      hx_ge1 hD_pos hD_hi_x hδ hN₁ hNM hMN_lo hMN_hi hM_lo hM_hi
      (Finset.filter_subset _ _) hne rfl hH₁_ge1 hH₁_le_M hH₁_le_D
      hU₁_pos hU₂_pos hU_prod_le hA_norm hW₁_le hW₂_le j
  -- Bound the j = 0 term and harmonic sum
  have h0_bound : (1 / H₁) * ‖∑ p ∈ I_M ×ˢ I_N, F p‖ ≤
      C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η * x ^ (θ + 2 * η) := by
    have h0 := hfourier 0
    simpa [CircleMethod.stdExp_zero] using h0
  have hharm : 1 + 2 * (1 + Real.log (J : ℝ)) ≤
      (1 + 2 * (1 + η⁻¹ * 2 ^ η)) * x ^ (2 * η) := by
    have hJ_le : (J : ℝ) ≤ 2 * x ^ 2 := by
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ D ^ 2 by positivity)
      have hD2 : D ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) hD_le_x
      have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx_ge1
      linarith
    have hlogJ : Real.log (J : ℝ) ≤ η⁻¹ * 2 ^ η * x ^ (2 * η) := by
      have h1 : Real.log (J : ℝ) ≤ Real.log (2 * x ^ 2) :=
        Real.log_le_log (Nat.cast_pos.mpr hJ_ge1) hJ_le
      have hx2_ge1 : (1 : ℝ) ≤ 2 * x ^ 2 := by
        have : 1 ≤ x ^ 2 := one_le_pow₀ hx_ge1
        linarith
      have h2 := log_le_inv_mul_rpow hx2_ge1 hη
      have h3 : (2 * x ^ 2) ^ η = 2 ^ η * x ^ (2 * η) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast x 2,
          ← Real.rpow_mul hx_pos.le]; norm_num
      rw [h3, ← mul_assoc] at h2
      exact h1.trans h2
    have hx2η : 1 ≤ x ^ (2 * η) := Real.one_le_rpow hx_ge1 (by positivity)
    have hc_pos : 0 ≤ η⁻¹ * 2 ^ η := by positivity
    calc 1 + 2 * (1 + Real.log (J : ℝ))
        ≤ 3 + 2 * (η⁻¹ * 2 ^ η * x ^ (2 * η)) := by linarith
      _ ≤ 3 * x ^ (2 * η) + 2 * (η⁻¹ * 2 ^ η * x ^ (2 * η)) := by linarith
      _ = (1 + 2 * (1 + η⁻¹ * 2 ^ η)) * x ^ (2 * η) := by ring
  -- Bound the Vaaler tail term
  have htail : (1 / H₁) * ((64 * L ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2) *
        ∑ p ∈ I_M ×ˢ I_N, ‖F p‖) ≤
      512 * (12 * Real.log 2) ^ 2 * B_k ^ 2 * 8 ^ η * x ^ (θ + 4 * η) := by
    have hFp_le : ∀ p ∈ I_M ×ˢ I_N, ‖F p‖ ≤ H₁ * (U₁ * U₂) := fun p hp ↦ by
      rw [Finset.mem_product] at hp
      dsimp [F]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ h ∈ B_r, ‖A h * ((W₁ p.1 : ℂ) * (W₂ p.2 : ℂ) *
              CircleMethod.stdExp ((h : ℝ) * x / ((p.1 * p.2 + δ : ℕ) : ℝ)))‖
          ≤ ∑ _h ∈ B_r, (U₁ * U₂) := Finset.sum_le_sum fun h hh ↦ by
            rw [norm_mul (A h), norm_mul _ (CircleMethod.stdExp _), CircleMethod.norm_stdExp,
              mul_one, norm_mul (W₁ p.1 : ℂ), Complex.norm_natCast, Complex.norm_natCast]
            exact (mul_le_of_le_one_left (by positivity) (hA_norm h hh)).trans
              (mul_le_mul (hW₁_le p.1 hp.1) (hW₂_le p.2 hp.2) (Nat.cast_nonneg _) hU₁_pos.le)
        _ = (B_r.card : ℝ) * (U₁ * U₂) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ H₁ * (U₁ * U₂) := mul_le_mul_of_nonneg_right hBr_card (by positivity)
    have hcard_prod : ((I_M ×ˢ I_N).card : ℝ) ≤ 8 * D := by
      have hcM : (I_M.card : ℝ) ≤ 2 * M := by
        have hle : I_M.card ≤ ⌊2 * M⌋₊ := by
          dsimp [I_M]; rw [Nat.card_Ioc]; exact Nat.sub_le _ _
        exact (by exact_mod_cast hle : (I_M.card : ℝ) ≤ ⌊2 * M⌋₊).trans
          (Nat.floor_le (by positivity))
      have hcN : (I_N.card : ℝ) ≤ 2 * N₀ := by
        have hle : I_N.card ≤ ⌊2 * N₀⌋₊ := by
          dsimp [I_N]; rw [Nat.card_Ioc]; exact Nat.sub_le _ _
        exact (by exact_mod_cast hle : (I_N.card : ℝ) ≤ ⌊2 * N₀⌋₊).trans
          (Nat.floor_le (by positivity))
      rw [Finset.card_product, Nat.cast_mul]
      calc (I_M.card : ℝ) * (I_N.card : ℝ) ≤ (2 * M) * (2 * N₀) :=
            mul_le_mul hcM hcN (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (M * N₀) := by ring
        _ ≤ 8 * D := by linarith
    have hsumF : (1 / H₁) * ∑ p ∈ I_M ×ˢ I_N, ‖F p‖ ≤ 8 * D * (U₁ * U₂) := by
      calc (1 / H₁) * ∑ p ∈ I_M ×ˢ I_N, ‖F p‖
          ≤ (1 / H₁) * ∑ _p ∈ I_M ×ˢ I_N, (H₁ * (U₁ * U₂)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hFp_le) (by positivity)
        _ = ((I_M ×ˢ I_N).card : ℝ) * (U₁ * U₂) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              show (1 / H₁) * (((I_M ×ˢ I_N).card : ℝ) * (H₁ * (U₁ * U₂))) =
                ((1 / H₁) * H₁) * (((I_M ×ˢ I_N).card : ℝ) * (U₁ * U₂)) by ring,
              one_div_mul_cancel hH₁_pos.ne', one_mul]
        _ ≤ 8 * D * (U₁ * U₂) := mul_le_mul_of_nonneg_right hcard_prod (by positivity)
    have hD2_div : D ^ 2 / ((J : ℝ) + 1) ^ 2 ≤ 1 / D ^ 2 := by
      have hJ_ge : D ^ 2 ≤ (J : ℝ) + 1 := (Nat.le_ceil (D ^ 2)).trans (by linarith)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, sq ((J : ℝ) + 1)]
      exact mul_le_mul hJ_ge hJ_ge (by positivity) (by positivity)
    have hD_inv : (1 / D ^ 2) * D ≤ 1 := by
      rw [show (1 / D ^ 2) * D = (D / D) * (1 / D) by ring, div_self hD_pos.ne', one_mul]
      exact div_le_one_of_le₀ hD_ge1 hD_pos.le
    have hL_nn : 0 ≤ 64 * L ^ 2 := by positivity
    calc (1 / H₁) * ((64 * L ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2) * ∑ p ∈ I_M ×ˢ I_N, ‖F p‖)
        = (64 * L ^ 2 * (D ^ 2 / ((J : ℝ) + 1) ^ 2)) * ((1 / H₁) * ∑ p ∈ I_M ×ˢ I_N, ‖F p‖) := by
          ring
      _ ≤ (64 * L ^ 2 * (1 / D ^ 2)) * (8 * D * (U₁ * U₂)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD2_div hL_nn) hsumF (by positivity) (by positivity)
      _ = 512 * L ^ 2 * ((1 / D ^ 2) * D) * (U₁ * U₂) := by ring
      _ ≤ 512 * L ^ 2 * 1 * (B_k ^ 2 * 8 ^ η * x ^ η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_inv (by positivity)) hU_prod_le
            (by positivity) (by positivity)
      _ ≤ 512 * (12 * Real.log 2) ^ 2 * B_k ^ 2 * 8 ^ η * x ^ (θ + 4 * η) := by
          rw [hL_eq, mul_one]
          have hx_mono : x ^ η ≤ x ^ (θ + 4 * η) :=
            Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
          rw [show 512 * (12 * Real.log 2) ^ 2 * (B_k ^ 2 * 8 ^ η * x ^ η) =
              (512 * (12 * Real.log 2) ^ 2 * B_k ^ 2 * 8 ^ η) * x ^ η by ring]
          exact mul_le_mul_of_nonneg_left hx_mono (by positivity)
  -- Assemble all pieces
  rw [hsum_norm_eq, hswap]
  have hmul := mul_le_mul_of_nonneg_left hvaaler (by positivity : 0 ≤ 1 / H₁)
  set M_f : ℝ := C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η * x ^ (θ + 2 * η)
  have hM_f_nn : 0 ≤ M_f := by positivity
  have hsum_j : (1 / H₁) * (2 * ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
      (2 * Real.pi * |(j : ℝ)|)⁻¹ *
        ‖∑ p ∈ I_M ×ˢ I_N, F p *
          CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
          CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖) ≤
      2 * (1 + Real.log (J : ℝ)) * M_f := by
    calc (1 / H₁) * (2 * ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
          (2 * Real.pi * |(j : ℝ)|)⁻¹ *
            ‖∑ p ∈ I_M ×ˢ I_N, F p *
              CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
              CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖)
        = 2 * ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
            (2 * Real.pi * |(j : ℝ)|)⁻¹ *
              ((1 / H₁) * ‖∑ p ∈ I_M ×ˢ I_N, F p *
                CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
                CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
            (2 * Real.pi * |(j : ℝ)|)⁻¹ * M_f :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hfourier j) (by positivity)) zero_le_two
      _ = 2 * (∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
            (2 * Real.pi * |(j : ℝ)|)⁻¹) * M_f := by rw [← Finset.sum_mul, mul_assoc]
      _ ≤ 2 * (1 + Real.log (J : ℝ)) * M_f :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_Icc_int_erase_zero_inv_abs_le hJ_ge1) zero_le_two)
            hM_f_nn
  have hmain_comb : M_f + 2 * (1 + Real.log (J : ℝ)) * M_f ≤
      C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η *
        (1 + 2 * (1 + η⁻¹ * 2 ^ η)) * x ^ (θ + 4 * η) := by
    calc M_f + 2 * (1 + Real.log (J : ℝ)) * M_f
        = (1 + 2 * (1 + Real.log (J : ℝ))) * M_f := by ring
      _ ≤ ((1 + 2 * (1 + η⁻¹ * 2 ^ η)) * x ^ (2 * η)) * M_f :=
          mul_le_mul_of_nonneg_right hharm hM_f_nn
      _ = C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η *
            (1 + 2 * (1 + η⁻¹ * 2 ^ η)) * (x ^ (2 * η) * x ^ (θ + 2 * η)) := by
          dsimp [M_f]; ring
      _ = C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η *
            (1 + 2 * (1 + η⁻¹ * 2 ^ η)) * x ^ (θ + 4 * η) := by
          rw [← Real.rpow_add hx_pos]; congr 2; ring
  have hdist : (1 / H₁) * (‖∑ p ∈ I_M ×ˢ I_N, F p‖ +
      2 * (∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
        (2 * Real.pi * |(j : ℝ)|)⁻¹ *
          ‖∑ p ∈ I_M ×ˢ I_N, F p *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖) +
      (64 * L ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2) * ∑ p ∈ I_M ×ˢ I_N, ‖F p‖) =
      (1 / H₁) * ‖∑ p ∈ I_M ×ˢ I_N, F p‖ +
      (1 / H₁) * (2 * ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
        (2 * Real.pi * |(j : ℝ)|)⁻¹ *
          ‖∑ p ∈ I_M ×ˢ I_N, F p *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
            CircleMethod.stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖) +
      (1 / H₁) * ((64 * L ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2) * ∑ p ∈ I_M ×ˢ I_N, ‖F p‖) := by
    ring
  rw [hdist] at hmul
  linarith

/-- **Case II & Case III bilinear exponential-sum bound** (Section 2, lines 348--388, generalized
to any finite-jet exponent pair $(\kappa, \lambda)$): for any $k \ge 2$, any finite-jet exponent
pair $(\kappa, \lambda)$ with $\theta = \theta(\kappa, \lambda)$, and any $\varepsilon > 0$, there
exist $X_0 \ge 64$ and $C > 0$ such that for all $x \ge X_0$, $D \in [x^\theta, x / x^\theta]$,
$D_{\mathrm{hi}} \le \lfloor 2 D \rfloor_+$, $\delta \le 1$, and every ordered dyadic bilinear
sub-box $(M, N_0, t_1, t_2, W_1, W_2)$ produced by
`exists_dyadic_bilinear_decomp_of_lt_two_thirds`,
$$\sum_{1 \le h \le \lfloor D / x^\theta \rfloor_+} \frac{1}{h}
  \Bigl\|\sum_{M < m \le 2M}
    \sum_{\substack{N_0 < n \le 2 N_0 \\ \lfloor D \rfloor_+ < m n \le D_{\mathrm{hi}}}}
    W_1(m) W_2(n)\, e\!\left(\frac{h x}{m n + \delta}\right)\Bigr\|
  \le C x^{\theta + \varepsilon}.$$ -/
theorem exists_sum_caseII_III_bilinear_le {k : ℕ} (hk : 2 ≤ k) {κ lam ε : ℝ}
    (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 64 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {x D M N₀ : ℝ} {D_hi δ t₁ t₂ : ℕ} {W₁ W₂ : ℕ → ℕ},
        X₀ ≤ x →
        x ^ exponentPairTheta κ lam ≤ D →
        D ≤ x / x ^ exponentPairTheta κ lam →
        D_hi ≤ ⌊2 * D⌋₊ →
        δ ≤ 1 →
        t₁ + t₂ = k →
        (∀ m, W₁ m ≤ divisorCount t₁ m) →
        (∀ n, W₂ n ≤ divisorCount t₂ n) →
        1 ≤ N₀ → N₀ ≤ M →
        D / 4 ≤ M * N₀ → M * N₀ ≤ 2 * D →
        D ^ ((1 : ℝ) / 2) / 2 ≤ M → M ≤ (2 : ℝ) ^ k * D ^ ((2 : ℝ) / 3) →
        ∑ h ∈ Finset.Icc 1 ⌊D / x ^ exponentPairTheta κ lam⌋₊, (1 / (h : ℝ)) *
          ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ n ∈ (Finset.Ioc ⌊N₀⌋₊ ⌊2 * N₀⌋₊).filter
                (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
              (W₁ m : ℂ) * (W₂ n : ℂ) *
                CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ))‖ ≤
          C * x ^ (exponentPairTheta κ lam + ε) := by
  obtain ⟨hκ0, _, hlam0, hlam1, _⟩ := CircleMethod.isFiniteJetExponentPair_iff.mp hpair
  set η : ℝ := min (ε / 16) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hη_eps : 5 * η ≤ ε := by linarith [min_le_left (ε / 16) (1 / 4)]
  obtain ⟨C_lwy, hC_lwy_pos, hlwy⟩ :=
    lemma_LWY (α := 1) (β := 1) (γ := 1) zero_lt_one zero_lt_one zero_lt_one hpair hη (by linarith)
  obtain ⟨B_k, hBk_pos, hdiv⟩ := exists_divisorCount_le_mul_rpow k hη
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_blk : ℝ := C_lwy * (16 + (2 : ℝ) ^ k) * 4 ^ η * B_k ^ 2 * 8 ^ η *
      (1 + 2 * (1 + η⁻¹ * 2 ^ η)) +
    512 * (12 * Real.log 2) ^ 2 * B_k ^ 2 * 8 ^ η
  have hC_blk_pos : 0 < C_blk := by positivity
  set C_cnt : ℝ := 2 + (Real.log 2)⁻¹ * η⁻¹
  have hC_cnt_pos : 0 < C_cnt := by positivity
  refine ⟨64, le_rfl, C_cnt * C_blk, mul_pos hC_cnt_pos hC_blk_pos, ?_⟩
  intro x D M N₀ D_hi δ t₁ t₂ W₁ W₂ hx hD_lo hD_hi_x hD_hi hδ ht hW₁ hW₂ hN₁ hNM
    hMN_lo hMN_hi hM_lo hM_hi
  set θ : ℝ := exponentPairTheta κ lam
  set H : ℕ := ⌊D / x ^ θ⌋₊
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hθ_pos : 0 < θ :=
    lt_of_lt_of_le (by norm_num) (seven_div_fifteen_le_exponentPairTheta hκ0 hlam0)
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hD_lo
  have hH_le_x : (H : ℝ) ≤ x :=
    (Nat.floor_le (by positivity)).trans
      ((div_le_self hD_pos.le (Real.one_le_rpow hx_ge1 hθ_pos.le)).trans
        (hD_hi_x.trans (div_le_self hx_pos.le (Real.one_le_rpow hx_ge1 hθ_pos.le))))
  -- Partition Finset.Icc 1 H into Finset.range (Nat.log 2 H + 2) dyadic blocks
  have hpart : Finset.Icc 1 H =
      (Finset.range (Nat.log 2 H + 2)).biUnion (fun r ↦ (dyadicBlock r).filter (· ≤ H)) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    have hbi := biUnion_range_dyadicBlock_eq_Icc (Nat.log 2 H + 1)
    have hH_lt : H < 2 ^ (Nat.log 2 H + 1) := Nat.lt_pow_succ_log_self one_lt_two H
    constructor
    · rintro ⟨h1, h2⟩
      have hmem : h ∈ (Finset.range (Nat.log 2 H + 2)).biUnion dyadicBlock := by
        rw [hbi, Finset.mem_Icc]; exact ⟨h1, by omega⟩
      obtain ⟨r, hr, hblk⟩ := Finset.mem_biUnion.mp hmem
      exact ⟨r, Finset.mem_range.mp hr, hblk, h2⟩
    · rintro ⟨r, _, hblk, h2⟩
      exact ⟨mem_dyadicBlock_pos hblk, h2⟩
  have hdisj : (Finset.range (Nat.log 2 H + 2) : Set ℕ).PairwiseDisjoint
      (fun r ↦ (dyadicBlock r).filter (· ≤ H)) := fun r₁ _ r₂ _ hne ↦
    (pairwiseDisjoint_dyadicBlock (Set.mem_univ r₁) (Set.mem_univ r₂) hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [hpart, Finset.sum_biUnion hdisj]
  have hcnt : ((Nat.log 2 H + 2 : ℕ) : ℝ) ≤ C_cnt * x ^ η := by
    have h1 := natLog_two_le_log_div hx_ge1 hH_le_x
    have h2 := log_le_inv_mul_rpow hx_ge1 hη
    have hxη : 1 ≤ x ^ η := Real.one_le_rpow hx_ge1 hη.le
    have h3 : Real.log x / Real.log 2 ≤ (Real.log 2)⁻¹ * η⁻¹ * x ^ η := by
      rw [div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlog2.le)
    push_cast
    dsimp [C_cnt]
    nlinarith
  calc ∑ r ∈ Finset.range (Nat.log 2 H + 2),
        ∑ h ∈ (dyadicBlock r).filter (· ≤ H), (1 / (h : ℝ)) *
          ‖∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
            ∑ n ∈ (Finset.Ioc ⌊N₀⌋₊ ⌊2 * N₀⌋₊).filter
                (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
              (W₁ m : ℂ) * (W₂ n : ℂ) *
                CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ))‖
      ≤ ∑ _r ∈ Finset.range (Nat.log 2 H + 2), C_blk * x ^ (θ + 4 * η) :=
        Finset.sum_le_sum fun r _ ↦
          caseII_III_block_le hk hκ0 hlam0 hlam1 hη hη4 hC_lwy_pos hBk_pos hlwy hdiv
            hx hD_lo hD_hi_x hD_hi hδ ht hW₁ hW₂ hN₁ hNM hMN_lo hMN_hi hM_lo hM_hi
    _ = ((Nat.log 2 H + 2 : ℕ) : ℝ) * (C_blk * x ^ (θ + 4 * η)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (C_cnt * x ^ η) * (C_blk * x ^ (θ + 4 * η)) :=
        mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ = (C_cnt * C_blk) * x ^ (θ + 5 * η) := by
        have hpow : x ^ η * x ^ (θ + 4 * η) = x ^ (θ + 5 * η) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        rw [← hpow]; ring
    _ ≤ (C_cnt * C_blk) * x ^ (θ + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)) (by positivity)

end BilinearEstimate

/-! ### 4. Master Dyadic-Shell Sawtooth Bound -/

section DyadicShellSawtooth

/-- **Master dyadic-shell sawtooth bound** (Section 2, lines 296--396, generalized to any
finite-jet exponent pair $(\kappa, \lambda)$): for every $k \ge 2$, every finite-jet exponent
pair $(\kappa, \lambda)$ with $\theta = \theta(\kappa, \lambda)$, and every $\varepsilon > 0$,
there exist $X_0 \ge 4$ and $C > 0$ such that for all $x \ge X_0$, $D \in [x^\theta, x / x^\theta]$,
$D_{\mathrm{hi}} \le \lfloor 2 D \rfloor_+$, and $\delta \in \{0, 1\}$,
$$\Bigl|\sum_{\lfloor D \rfloor_+ < d \le D_{\mathrm{hi}}}
    \tau_k(d)\, \psi\!\left(\frac{x}{d + \delta}\right)\Bigr| \le
  C x^{\theta(\kappa, \lambda) + \varepsilon}.$$ -/
theorem exists_abs_sum_Ioc_divisorCount_sawtooth_shell_le {k : ℕ} (hk : 2 ≤ k)
    {κ lam ε : ℝ} (hpair : CircleMethod.IsFiniteJetExponentPair κ lam) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {x D : ℝ} {D_hi δ : ℕ},
        X₀ ≤ x →
        x ^ exponentPairTheta κ lam ≤ D →
        D ≤ x / x ^ exponentPairTheta κ lam →
        D_hi ≤ ⌊2 * D⌋₊ →
        δ ≤ 1 →
        |∑ d ∈ Finset.Ioc ⌊D⌋₊ D_hi,
            (divisorCount k d : ℝ) * CircleMethod.sawtooth (x / ((d + δ : ℕ) : ℝ))| ≤
          C * x ^ (exponentPairTheta κ lam + ε) := by
  obtain ⟨hκ0, _, hlam0, _, _⟩ := CircleMethod.isFiniteJetExponentPair_iff.mp hpair
  have hθ_lo : (7 : ℝ) / 15 ≤ exponentPairTheta κ lam :=
    seven_div_fifteen_le_exponentPairTheta hκ0 hlam0
  have hθ_pos : 0 < exponentPairTheta κ lam := by linarith
  obtain ⟨C_div, hC_div_pos, hdiv_sum⟩ := exists_sum_Icc_divisorCount_le k hε
  obtain ⟨X_b, hXb_ge, C_b, hCb_pos, hbilin⟩ :=
    exists_sum_caseII_III_bilinear_le hk hpair (half_pos hε)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set η_b : ℝ := ε / (2 * (k : ℝ))
  have hη_b : 0 < η_b := by positivity
  set C_box1 : ℝ := 2 + (Real.log 2)⁻¹ * η_b⁻¹ * 2 ^ η_b
  have hC_box1_pos : 0 < C_box1 := by positivity
  set C_box : ℝ := C_box1 ^ k
  have hC_box_pos : 0 < C_box := pow_pos hC_box1_pos k
  set C_per : ℝ := 80000 * (2 : ℝ) ^ k + (k : ℝ) ^ 2 * C_b
  have hC_per_pos : 0 < C_per := by positivity
  set X₀ : ℝ := max X_b ((2 : ℝ) ^ (7 * k))
  set C : ℝ := C_div * 2 ^ ε + 2 * C_box * C_per
  refine ⟨X₀, (by norm_num : (4 : ℝ) ≤ 64).trans (hXb_ge.trans (le_max_left _ _)),
    C, by positivity, ?_⟩
  intro x D D_hi δ hx hD_lo hD_hi_x hD_hi hδ
  set θ : ℝ := exponentPairTheta κ lam
  set H : ℕ := ⌊D / x ^ θ⌋₊
  have hx_Xb : X_b ≤ x := (le_max_left _ _).trans hx
  have hx_ge64 : 64 ≤ x := hXb_ge.trans hx_Xb
  have hx_ge1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hD_ge_23k : (2 : ℝ) ^ (3 * k) ≤ D := by
    have hx_pow : (2 : ℝ) ^ (7 * k) ≤ x := (le_max_right _ _).trans hx
    calc (2 : ℝ) ^ (3 * k)
        = ((2 : ℝ) ^ (7 * k)) ^ ((3 : ℝ) / 7) := by
          rw [← Real.rpow_natCast (2 : ℝ) (7 * k), ← Real.rpow_mul (by norm_num),
            show ((7 * k : ℕ) : ℝ) * ((3 : ℝ) / 7) = ((3 * k : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
      _ ≤ ((2 : ℝ) ^ (7 * k)) ^ θ :=
          Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
      _ ≤ x ^ θ := Real.rpow_le_rpow (by positivity) hx_pow hθ_pos.le
      _ ≤ D := hD_lo
  have hD_ge4 : 4 ≤ D := by
    have h6 : (4 : ℝ) ≤ (2 : ℝ) ^ (3 * k) := by
      have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    exact h6.trans hD_ge_23k
  have hD_pos : 0 < D := by linarith
  have hD_le_x : D ≤ x := hD_hi_x.trans (div_le_self hx_pos.le (Real.one_le_rpow hx_ge1 hθ_pos.le))
  have hD_le_pow : D ≤ x ^ (1 - θ) := by rwa [Real.rpow_sub hx_pos, Real.rpow_one]
  -- Step 1: Vaaler sawtooth reduction
  have hvaaler := abs_sum_Ioc_divisorCount_sawtooth_le k (x := x) δ ⌊D⌋₊ D_hi H
  -- Step 2: First term (divisor sum / (2 (H + 1)))
  have hterm1 : (1 / (2 * ((H : ℝ) + 1))) * ∑ d ∈ Finset.Ioc ⌊D⌋₊ D_hi, (divisorCount k d : ℝ) ≤
      C_div * 2 ^ ε * x ^ (θ + ε) := by
    have hsub : Finset.Ioc ⌊D⌋₊ D_hi ⊆ Finset.Icc 1 ⌊2 * D⌋₊ := by
      intro d hd
      rw [Finset.mem_Ioc] at hd
      have hfl1 : 1 ≤ ⌊D⌋₊ := Nat.floor_pos.mpr (by linarith)
      exact Finset.mem_Icc.mpr ⟨by omega, hd.2.trans hD_hi⟩
    have hsum_le : ∑ d ∈ Finset.Ioc ⌊D⌋₊ D_hi, (divisorCount k d : ℝ) ≤
        C_div * (2 * D) ^ (1 + ε) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _).trans
        (hdiv_sum (2 * D) (by linarith))
    have hH1_gt : D / x ^ θ < (H : ℝ) + 1 := Nat.lt_floor_add_one (D / x ^ θ)
    have hinv_le : 1 / (2 * ((H : ℝ) + 1)) ≤ x ^ θ / (2 * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < x ^ θ)).mp hH1_gt
      linarith
    calc (1 / (2 * ((H : ℝ) + 1))) * ∑ d ∈ Finset.Ioc ⌊D⌋₊ D_hi, (divisorCount k d : ℝ)
        ≤ (x ^ θ / (2 * D)) * (C_div * (2 * D) ^ (1 + ε)) :=
          mul_le_mul hinv_le hsum_le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity)
      _ = C_div * x ^ θ * (2 * D) ^ ε := by
          rw [Real.rpow_add (by positivity : (0 : ℝ) < 2 * D), Real.rpow_one]
          field_simp [show (2 * D : ℝ) ≠ 0 by positivity]
      _ ≤ C_div * x ^ θ * (2 * x) ^ ε :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by linarith) hε.le) (by positivity)
      _ = C_div * 2 ^ ε * x ^ (θ + ε) := by
          rw [Real.mul_rpow (by norm_num) hx_pos.le, Real.rpow_add hx_pos]; ring
  -- Step 3: Dyadic k-tuple box decomposition + Case I vs Case II/III
  set R_boxes : Finset (Fin k → ℕ) :=
    Fintype.piFinset (fun _ : Fin k ↦ Finset.range (Nat.log 2 D_hi + 2))
  have hbox_per : ∀ r ∈ R_boxes,
      ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) * ‖boxExpSum r ⌊D⌋₊ D_hi x δ h‖ ≤
        C_per * x ^ (θ + ε / 2) := by
    intro r _
    obtain ⟨r', hr'_mono, hr'_eq⟩ := exists_sorted_perm_boxExpSum r
    simp_rw [hr'_eq ⌊D⌋₊ D_hi x δ]
    by_cases hne : ((Fintype.piFinset fun i : Fin k ↦ dyadicBlock (r' i)).filter
        (fun d ↦ ⌊D⌋₊ < (∏ i, d i) ∧ (∏ i, d i) ≤ D_hi)).Nonempty
    swap
    · have hz : ∀ h, boxExpSum r' ⌊D⌋₊ D_hi x δ h = 0 := fun h ↦ by
        rw [boxExpSum_def, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      simp_rw [hz, norm_zero, mul_zero, Finset.sum_const_zero]; positivity
    by_cases hcase1 : D ^ ((2 : ℝ) / 3) ≤ dyadicBlockScale (r' ⟨k - 1, by omega⟩)
    · -- Case I
      have hc1 := sum_caseI_boxExpSum_le (by omega : 1 ≤ k) hD_ge4 hx_ge1 hD_hi hδ hcase1 (H := H)
      have hH_le : (H : ℝ) ≤ D / x ^ θ := Nat.floor_le (by positivity)
      have ht1_c1 : (H : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) ≤ x ^ θ := by
        calc (H : ℝ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6)
            ≤ (D / x ^ θ) ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (Nat.cast_nonneg H) hH_le (by norm_num)) (by positivity))
                (by positivity)
          _ = x ^ ((1 - θ) / 2) * D ^ ((1 : ℝ) / 3) := by
              rw [Real.div_rpow hD_pos.le (by positivity), ← Real.rpow_mul hx_pos.le]
              have hx_c : x ^ ((1 : ℝ) / 2) / x ^ (θ * ((1 : ℝ) / 2)) = x ^ ((1 - θ) / 2) := by
                rw [← Real.rpow_sub hx_pos]; congr 1; ring
              have hD_c : D ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6) = D ^ ((1 : ℝ) / 3) := by
                rw [← Real.rpow_add hD_pos]; norm_num
              calc D ^ ((1 : ℝ) / 2) / x ^ (θ * ((1 : ℝ) / 2)) * x ^ ((1 : ℝ) / 2) *
                    D ^ (-(1 : ℝ) / 6)
                  = (x ^ ((1 : ℝ) / 2) / x ^ (θ * ((1 : ℝ) / 2))) *
                      (D ^ ((1 : ℝ) / 2) * D ^ (-(1 : ℝ) / 6)) := by ring
                _ = x ^ ((1 - θ) / 2) * D ^ ((1 : ℝ) / 3) := by rw [hx_c, hD_c]
          _ ≤ x ^ ((1 - θ) / 2) * (x ^ (1 - θ)) ^ ((1 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD_pos.le hD_le_pow (by norm_num))
                (by positivity)
          _ ≤ x ^ θ := by
              rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
              exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
      have ht2_c1 : D ^ 2 / x ≤ x ^ θ := by
        calc D ^ 2 / x ≤ (x ^ (1 - θ)) ^ (2 : ℕ) / x :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ hD_pos.le hD_le_pow 2) hx_pos.le
          _ = x ^ (1 - 2 * θ) := by
              rw [← Real.rpow_natCast (x ^ (1 - θ)) 2, ← Real.rpow_mul hx_pos.le,
                ← Real.rpow_sub_one hx_pos.ne']; congr 1; ring
          _ ≤ x ^ θ := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
      have hx_mono : x ^ θ ≤ x ^ (θ + ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
      refine hc1.trans ?_
      dsimp [C_per]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity,
        show (0 : ℝ) ≤ (k : ℝ) ^ 2 * C_b * x ^ (θ + ε / 2) by positivity]
    · -- Case II & Case III
      push Not at hcase1
      obtain ⟨S, M, N, t₁, t₂, W₁, W₂, hS_card, hS_props, hS_eq⟩ :=
        exists_dyadic_bilinear_decomp_of_lt_two_thirds hk hr'_mono hD_ge_23k hD_hi hne hcase1
      calc ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) * ‖boxExpSum r' ⌊D⌋₊ D_hi x δ h‖
          ≤ ∑ h ∈ Finset.Icc 1 H, ∑ p ∈ S, (1 / (h : ℝ)) *
              ‖∑ m ∈ Finset.Ioc ⌊M p⌋₊ ⌊2 * M p⌋₊,
                ∑ n ∈ (Finset.Ioc ⌊N p⌋₊ ⌊2 * N p⌋₊).filter
                    (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
                  (W₁ p m : ℂ) * (W₂ p n : ℂ) *
                    CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ))‖ := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            rw [hS_eq x δ h, ← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = ∑ p ∈ S, ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) *
              ‖∑ m ∈ Finset.Ioc ⌊M p⌋₊ ⌊2 * M p⌋₊,
                ∑ n ∈ (Finset.Ioc ⌊N p⌋₊ ⌊2 * N p⌋₊).filter
                    (fun n ↦ ⌊D⌋₊ < m * n ∧ m * n ≤ D_hi),
                  (W₁ p m : ℂ) * (W₂ p n : ℂ) *
                    CircleMethod.stdExp ((h : ℝ) * x / ((m * n + δ : ℕ) : ℝ))‖ :=
            Finset.sum_comm
        _ ≤ ∑ _p ∈ S, C_b * x ^ (θ + ε / 2) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            obtain ⟨_, _, ht, hW₁, hW₂, hN₁, hNM, hMN_lo, hMN_hi, hM_lo, hM_hi, _, _⟩ :=
              hS_props p hp
            exact hbilin hx_Xb hD_lo hD_hi_x hD_hi hδ ht hW₁ hW₂ hN₁ hNM hMN_lo hMN_hi hM_lo hM_hi
        _ = (S.card : ℝ) * (C_b * x ^ (θ + ε / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) ^ 2 * (C_b * x ^ (θ + ε / 2)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) (by positivity)
        _ ≤ C_per * x ^ (θ + ε / 2) := by
            dsimp [C_per]
            nlinarith [show (0 : ℝ) ≤ 80000 * (2 : ℝ) ^ k * x ^ (θ + ε / 2) by positivity]
  have hR_card : (R_boxes.card : ℝ) ≤ C_box * x ^ (ε / 2) := by
    have hDhi_le : (D_hi : ℝ) ≤ 2 * x :=
      ((by exact_mod_cast hD_hi : (D_hi : ℝ) ≤ ⌊2 * D⌋₊).trans
        (Nat.floor_le (by positivity))).trans (by linarith)
    have hlog1 : ((Nat.log 2 D_hi + 2 : ℕ) : ℝ) ≤ C_box1 * x ^ η_b := by
      have h1 := natLog_two_le_log_div (by linarith : (1 : ℝ) ≤ 2 * x) hDhi_le
      have h2 := log_le_inv_mul_rpow (by linarith : (1 : ℝ) ≤ 2 * x) hη_b
      have h3 : (2 * x) ^ η_b = 2 ^ η_b * x ^ η_b := Real.mul_rpow (by norm_num) hx_pos.le
      have hxη : 1 ≤ x ^ η_b := Real.one_le_rpow hx_ge1 hη_b.le
      have h4 : Real.log (2 * x) / Real.log 2 ≤ (Real.log 2)⁻¹ * η_b⁻¹ * 2 ^ η_b * x ^ η_b := by
        rw [div_eq_inv_mul, show (Real.log 2)⁻¹ * η_b⁻¹ * 2 ^ η_b * x ^ η_b =
            (Real.log 2)⁻¹ * (η_b⁻¹ * (2 ^ η_b * x ^ η_b)) by ring]
        exact mul_le_mul_of_nonneg_left (h3 ▸ h2) (inv_nonneg.mpr hlog2.le)
      push_cast; dsimp [C_box1]; nlinarith
    have hcard_eq : (R_boxes.card : ℝ) = (((Nat.log 2 D_hi + 2 : ℕ) : ℝ)) ^ k := by
      dsimp [R_boxes]
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.card_range, Nat.cast_pow]
    rw [hcard_eq]
    calc (((Nat.log 2 D_hi + 2 : ℕ) : ℝ)) ^ k
        ≤ (C_box1 * x ^ η_b) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog1 k
      _ = C_box * x ^ (ε / 2) := by
          rw [mul_pow, ← Real.rpow_mul_natCast hx_pos.le]
          congr 2; dsimp [η_b]
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hk_ne]
  have hterm2 : ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) *
      ‖∑ d ∈ Finset.Ioc ⌊D⌋₊ D_hi,
        (divisorCount k d : ℂ) * CircleMethod.stdExp ((h : ℝ) * x / ((d + δ : ℕ) : ℝ))‖ ≤
      C_box * C_per * x ^ (θ + ε) := by
    calc ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) *
          ‖∑ d ∈ Finset.Ioc ⌊D⌋₊ D_hi,
            (divisorCount k d : ℂ) * CircleMethod.stdExp ((h : ℝ) * x / ((d + δ : ℕ) : ℝ))‖
        ≤ ∑ h ∈ Finset.Icc 1 H, ∑ r ∈ R_boxes, (1 / (h : ℝ)) * ‖boxExpSum r ⌊D⌋₊ D_hi x δ h‖ := by
          refine Finset.sum_le_sum fun h _ ↦ ?_
          rw [sum_Ioc_divisorCount_stdExp_eq_sum_boxes, ← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ∑ r ∈ R_boxes, ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) * ‖boxExpSum r ⌊D⌋₊ D_hi x δ h‖ :=
          Finset.sum_comm
      _ ≤ ∑ _r ∈ R_boxes, C_per * x ^ (θ + ε / 2) := Finset.sum_le_sum hbox_per
      _ = (R_boxes.card : ℝ) * (C_per * x ^ (θ + ε / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C_box * x ^ (ε / 2)) * (C_per * x ^ (θ + ε / 2)) :=
          mul_le_mul_of_nonneg_right hR_card (by positivity)
      _ = C_box * C_per * x ^ (θ + ε) := by
          have hpow : x ^ (ε / 2) * x ^ (θ + ε / 2) = x ^ (θ + ε) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
          rw [← hpow]; ring
  dsimp [C]
  linarith

end DyadicShellSawtooth

end Papers.arxiv_2207_00923
