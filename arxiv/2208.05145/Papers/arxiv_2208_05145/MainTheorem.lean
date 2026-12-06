module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katerina Santicola, "Reverse Engineered
   Diophantine Equations over $\mathbb{Q}$", arXiv:2208.05145 (v1),
   https://arxiv.org/abs/2208.05145, DOI: https://doi.org/10.5802/jtnb.1268. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2208_05145.Preliminaries
public import Papers.arxiv_2208_05145.Section3Setup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reverse Engineered Diophantine Equations over $\mathbb{Q}$ (Main Theorem)

This module formalizes the remaining Section 3 lemmas and main theorems of Katerina Santicola,
*Reverse engineered Diophantine equations over $\mathbb{Q}$* (`arXiv:2208.05145v1`), inside
`namespace Papers.arxiv_2208_05145`:

1. **Lemmas 10–11 and odd-prime valuation step** (under standard Lean axioms `propext`,
   `Classical.choice`, `Quot.sound`):
   - `santicolaRedB_pow_add_ne_two` (`Lemma 10`): $B_S(x)^k + w_S(x)^k \neq 2$
     whenever $S \neq \emptyset$ and $f_S(x) \in \mathcal{P}_{\mathbb{Q}}$, using
     `Rat.not_isPerfectPower_neg_two_pow_two_pow` at $x = 0$ and
     `not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt` on nonzero roots of $F_S$.
   - `santicolaRedB_eq_zero_of_aeval_eq_zero` (`Lemma 11`):
     $f_S(x) = 0 \implies B_S(x) = 0$.
   - `exists_odd_pow_or_two_mul_pow_santicolaRedB_pow_add` (Section 3): if $f_S(x) = y^n$
     with $y \neq 0$ and $n \ge 2$, then $B_S(x)^k + w_S(x)^k \in \{z^n, 2 z^n\}$ for an odd
     integer $z$.
2. **Main Theorem and Question 2** (via the allowlisted `PaperLib` megatheorem
   `PaperLib.Int.sq_add_pow_four_ne_pow` and its quartic power-sum corollaries):
   - `mem_of_isPerfectPower_aeval_santicolaPoly`, `isPerfectPower_aeval_santicolaPoly_iff`, and
     `range_aeval_santicolaPoly_inter_perfectPowers` (`Theorem 3`, explicit `Finset ℚ` form:
     $f_S(\mathbb{Q}) \cap \mathcal{P}_{\mathbb{Q}} = S$).
   - `exists_int_polynomial_range_aeval_inter_perfectPowers_eq` and
     `exists_int_polynomial_range_eval_map_inter_perfectPowers_eq` (`Theorem 3`:
     integer polynomial realization over $\mathbb{Q}$).
   - `exists_rat_polynomial_range_eval_inter_perfectPowers_eq` (`Question 2`, equation (3):
     rational polynomial realization over $\mathbb{Q}$).
   - `range_aeval_santicolaPoly_witness`: non-integer rational witness on
     $S = \{-8/27, 0, 1, 9/4\}$.
-/

public section

namespace Papers.arxiv_2208_05145

open Polynomial

/-! ### 1. Lemmas 10–11 and Odd-Prime Valuation Step -/

/-- **Lemma 10**: if $S$ is nonempty and $f_S(x) \in \mathcal{P}_{\mathbb{Q}}$,
then $B_S(x)^k + w_S(x)^k \neq 2$. -/
theorem santicolaRedB_pow_add_ne_two {S : Finset ℚ} (hS_ne : S.Nonempty) {x : ℚ}
    (hx : IsPerfectPower (aeval x (santicolaPoly S))) :
    santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S ≠ 2 := by
  intro h2
  set k : ℕ := santicolaExp S
  set B : ℤ := santicolaRedB S x
  set w : ℤ := santicolaRedW S x
  have hk4 : 4 ≤ k := four_le_santicolaExp S
  have hB_nn : 0 ≤ B ^ k := (even_santicolaExp S).pow_nonneg B
  have hw1 : 1 ≤ w := one_le_santicolaRedW S x
  have hw_eq : w = 1 := by
    by_contra hw_ne
    have hw2 : 2 ≤ w := by omega
    have hw16 : (16 : ℤ) ≤ w ^ k := by
      calc (16 : ℤ) = 2 ^ 4 := by norm_num
        _ ≤ w ^ 4 := pow_le_pow_left₀ (by decide) hw2 4
        _ ≤ w ^ k := pow_le_pow_right₀ (by omega) hk4
    omega
  have hBk_eq : B ^ k = 1 := by rw [hw_eq, one_pow] at h2; omega
  have hB_abs : |B| = 1 := by
    have habs_pow : |B| ^ k = 1 := by rw [← abs_pow, hBk_eq, abs_one]
    by_contra habs_ne
    rcases lt_trichotomy |B| 1 with hlt | heq | hgt
    · have hB0 : |B| = 0 := by have := abs_nonneg B; omega
      rw [hB0, zero_pow (by omega)] at habs_pow; omega
    · exact habs_ne heq
    · have h16 : (16 : ℤ) ≤ |B| ^ k := by
        calc (16 : ℤ) = 2 ^ 4 := by norm_num
          _ ≤ |B| ^ 4 := pow_le_pow_left₀ (by decide) (by omega) 4
          _ ≤ |B| ^ k := pow_le_pow_right₀ (by omega) hk4
      omega
  have hg2 : aeval x (santicolaFactor S) = 2 := by
    have hg_eq := aeval_santicolaFactor_mul_pow_santicolaRedW S x
    change aeval x (santicolaFactor S) * (w : ℚ) ^ k = ((B ^ k + w ^ k : ℤ) : ℚ) at hg_eq
    rw [h2, hw_eq] at hg_eq
    simpa using hg_eq
  have hf_eq : aeval x (santicolaPoly S) = 4 * x - (2 : ℚ) ^ (santicolaShift S + 1) := by
    rw [aeval_santicolaPoly_of_nonempty hS_ne, aeval_santicolaAux, hg2, pow_succ']; ring
  have hx_ne : x ≠ 0 := by
    rintro rfl
    rw [hf_eq, mul_zero, zero_sub, santicolaShift_add_one] at hx
    exact Rat.not_isPerfectPower_neg_two_pow_two_pow (one_le_santicolaKappa S) hx
  have hx_root : aeval x (santicolaRootPoly S) = 0 := by
    have hprod := prod_den_mul_sub_num_mul_santicolaRedW S x
    change (∏ β ∈ S, ((β.den : ℚ) * x - β.num)) * (w : ℚ) = (B : ℚ) at hprod
    rw [hw_eq, Int.cast_one, mul_one] at hprod
    have hsq : (∏ β ∈ S, ((β.den : ℚ) * x - β.num) ^ 2) = 1 := by
      rw [Finset.prod_pow, hprod]
      rcases abs_eq (zero_le_one' ℤ) |>.mp hB_abs with hB1 | hBneg1
      · simp [hB1]
      · simp [hBneg1]
    rw [aeval_santicolaRootPoly, hsq, sub_self]
  have hx_mem : x ∈ santicolaNonzeroRoots S :=
    (mem_santicolaNonzeroRoots_iff hS_ne).mpr ⟨hx_ne, hx_root⟩
  have hthresh_lt : santicolaThreshold (4 * x) < santicolaShift S + 1 :=
    Nat.lt_succ_of_le (santicolaThreshold_le_santicolaShift hx_mem)
  rw [hf_eq] at hx
  exact not_isPerfectPower_sub_two_pow_of_santicolaThreshold_lt
    (mul_ne_zero (by norm_num) hx_ne) hthresh_lt hx

/-- **Lemma 11**: if $S$ is nonempty and $f_S(x) = 0$, then $B_S(x) = 0$. -/
theorem santicolaRedB_eq_zero_of_aeval_eq_zero {S : Finset ℚ} (hS_ne : S.Nonempty) {x : ℚ}
    (hx0 : aeval x (santicolaPoly S) = 0) :
    santicolaRedB S x = 0 := by
  set k : ℕ := santicolaExp S
  set B : ℤ := santicolaRedB S x
  set w : ℤ := santicolaRedW S x
  set M : ℤ := B ^ k + w ^ k
  have hk_ne : k ≠ 0 := by have h4 := four_le_santicolaExp S; omega
  have hM_ne2 : M ≠ 2 := santicolaRedB_pow_add_ne_two hS_ne (hx0 ▸ isPerfectPower_zero)
  have hM_ge1 : 1 ≤ M := one_le_santicolaRedB_pow_add S x
  have hg_ne : aeval x (santicolaFactor S) ≠ 0 := by
    intro hg0
    have hg_eq := aeval_santicolaFactor_mul_pow_santicolaRedW S x
    rw [hg0, zero_mul] at hg_eq
    have hM0 : M = 0 := by exact_mod_cast hg_eq.symm
    omega
  have hh0 : aeval x (santicolaAux S) = 0 := by
    rw [aeval_santicolaPoly_of_nonempty hS_ne, mul_eq_zero] at hx0
    exact hx0.resolve_left hg_ne
  have hrel : (x.num - (2 : ℤ) ^ santicolaShift S * (x.den : ℤ)) * M +
      (2 : ℤ) ^ santicolaShift S * (x.den : ℤ) * w ^ k = 0 := by
    have hh_eq := aeval_santicolaAux_mul_den_mul_pow_santicolaRedW S x
    rw [hh0, zero_mul, zero_mul] at hh_eq
    exact_mod_cast hh_eq.symm
  have hdvd_rhs : M ∣ (2 : ℤ) ^ santicolaShift S * (x.den : ℤ) * w ^ k :=
    ⟨-(x.num - (2 : ℤ) ^ santicolaShift S * (x.den : ℤ)), by linarith⟩
  obtain ⟨e, m, hm_odd, hm_eq⟩ :=
    Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr (by omega : M ≠ 0))
  have hM_abs : (M.natAbs : ℤ) = M := Int.natAbs_of_nonneg (by omega)
  have hm1 : m = 1 := by
    by_contra hm_ne1
    set p : ℕ := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm_ne1
    have hp_m : p ∣ m := Nat.minFac_dvd m
    have hp2 : p ≠ 2 := by
      intro hp_eq; rw [hp_eq] at hp_m
      exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hp_m)
    have hp_M : (p : ℤ) ∣ M := by
      rw [← hM_abs]
      exact Int.natCast_dvd_natCast.mpr (dvd_trans hp_m ⟨2 ^ e, by rw [hm_eq, mul_comm]⟩)
    have hp_prod : (p : ℤ) ∣ (2 : ℤ) ^ santicolaShift S * (x.den : ℤ) * w ^ k :=
      dvd_trans hp_M hdvd_rhs
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int.dvd_or_dvd hp_prod with hp_2v | hp_wk
    · rcases hp_int.dvd_or_dvd hp_2v with hp_2s | hp_v
      · rcases (Nat.dvd_prime Nat.prime_two).mp
            (Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hp hp_2s)) with hp1 | hp_eq
        · exact hp.ne_one hp1
        · exact hp2 hp_eq
      · exact not_dvd_den_of_odd_prime_dvd_santicolaRedB_pow_add hp hp2 hp_M hp_v
    · exact not_dvd_santicolaRedW_of_prime_dvd_pow_add hp hp_M (Int.Prime.dvd_pow' hp hp_wk)
  rw [hm1, mul_one] at hm_eq
  have hM_pow2 : M = (2 : ℤ) ^ e := by rw [← hM_abs, hm_eq, Nat.cast_pow, Nat.cast_ofNat]
  have he_lt2 : e < 2 := by
    by_contra he_ge2
    have h4_dvd : (4 : ℤ) ∣ M := by
      rw [hM_pow2, ← Nat.sub_add_cancel (by omega : 2 ≤ e), pow_add]
      exact ⟨(2 : ℤ) ^ (e - 2), by ring⟩
    exact not_four_dvd_santicolaRedB_pow_add S x h4_dvd
  have he0 : e = 0 := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · rfl
    · rw [pow_one] at hM_pow2; exact absurd hM_pow2 hM_ne2
  rw [he0, pow_zero] at hM_pow2
  have hw_ge1 : 1 ≤ w ^ k := one_le_pow₀ (one_le_santicolaRedW S x)
  have hB_nn : 0 ≤ B ^ k := (even_santicolaExp S).pow_nonneg B
  have hBk0 : B ^ k = 0 := by dsimp only [M] at hM_pow2; omega
  exact (pow_eq_zero_iff hk_ne).mp hBk0

/-- If $S$ is nonempty and $f_S(x) = y^n$ with $y \neq 0$ and $n \ge 2$, then
$B_S(x)^k + w_S(x)^k = z^n$ or $B_S(x)^k + w_S(x)^k = 2 z^n$ for some odd integer $z$. -/
theorem exists_odd_pow_or_two_mul_pow_santicolaRedB_pow_add {S : Finset ℚ} (hS_ne : S.Nonempty)
    {x y : ℚ} {n : ℕ} (hn : 2 ≤ n) (hy : y ≠ 0)
    (hfx : aeval x (santicolaPoly S) = y ^ n) :
    ∃ z : ℤ, Odd z ∧
      (santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S = z ^ n ∨
        santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S = 2 * z ^ n) := by
  set k : ℕ := santicolaExp S
  set B : ℤ := santicolaRedB S x
  set w : ℤ := santicolaRedW S x
  set M : ℤ := B ^ k + w ^ k
  set Nh : ℤ := (x.num - (2 : ℤ) ^ santicolaShift S * (x.den : ℤ)) * M +
    (2 : ℤ) ^ santicolaShift S * (x.den : ℤ) * w ^ k
  have hM_ge1 : 1 ≤ M := one_le_santicolaRedB_pow_add S x
  have hw_ge1 : 1 ≤ w := one_le_santicolaRedW S x
  have hf_cleared : aeval x (santicolaPoly S) * (x.den : ℚ) * (w : ℚ) ^ (2 * k) =
      (M : ℚ) * (Nh : ℚ) := by
    have hg_eq := aeval_santicolaFactor_mul_pow_santicolaRedW S x
    have hh_eq := aeval_santicolaAux_mul_den_mul_pow_santicolaRedW S x
    calc aeval x (santicolaPoly S) * (x.den : ℚ) * (w : ℚ) ^ (2 * k)
        = (aeval x (santicolaFactor S) * (w : ℚ) ^ k) *
            (aeval x (santicolaAux S) * (x.den : ℚ) * (w : ℚ) ^ k) := by
          rw [aeval_santicolaPoly_of_nonempty hS_ne, two_mul, pow_add]; ring
      _ = (M : ℚ) * (Nh : ℚ) := by rw [hg_eq, hh_eq]
  have hy_cleared : y ^ n * (y.den : ℚ) ^ n = (y.num : ℚ) ^ n := by
    rw [← mul_pow, Rat.mul_den_eq_num]
  have hint_eq : M * Nh * (y.den : ℤ) ^ n = (x.den : ℤ) * w ^ (2 * k) * y.num ^ n := by
    have hrat_eq : (M : ℚ) * (Nh : ℚ) * (y.den : ℚ) ^ n =
        (x.den : ℚ) * (w : ℚ) ^ (2 * k) * (y.num : ℚ) ^ n := by
      calc (M : ℚ) * (Nh : ℚ) * (y.den : ℚ) ^ n
          = aeval x (santicolaPoly S) * (x.den : ℚ) * (w : ℚ) ^ (2 * k) *
              (y.den : ℚ) ^ n := by rw [← hf_cleared]
        _ = (y ^ n * (y.den : ℚ) ^ n) * (x.den : ℚ) * (w : ℚ) ^ (2 * k) := by rw [hfx]; ring
        _ = (x.den : ℚ) * (w : ℚ) ^ (2 * k) * (y.num : ℚ) ^ n := by rw [hy_cleared]; ring
    exact_mod_cast hrat_eq
  have hy_num_ne : y.num ≠ 0 := Rat.num_ne_zero.mpr hy
  have hrhs_ne : (x.den : ℤ) * w ^ (2 * k) * y.num ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr x.den_nz) (pow_ne_zero _ (by omega)))
      (pow_ne_zero n hy_num_ne)
  have hNh_ne : Nh ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hint_eq; exact hrhs_ne hint_eq.symm
  have hnat_eq : M.natAbs * Nh.natAbs * y.den ^ n =
      x.den * w.natAbs ^ (2 * k) * y.num.natAbs ^ n := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using
      congrArg Int.natAbs hint_eq
  have hM_abs_ne : M.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hNh_abs_ne : Nh.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hNh_ne
  have hyden_pow_ne : y.den ^ n ≠ 0 := pow_ne_zero n y.den_nz
  have hw_abs_pow_ne : w.natAbs ^ (2 * k) ≠ 0 :=
    pow_ne_zero _ (Int.natAbs_ne_zero.mpr (by omega))
  have hynum_pow_ne : y.num.natAbs ^ n ≠ 0 := pow_ne_zero n (Int.natAbs_ne_zero.mpr hy_num_ne)
  obtain ⟨e, m, hm_odd, hm_eq⟩ := Nat.exists_eq_two_pow_mul_odd hM_abs_ne
  have hm_ne : m ≠ 0 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr hm_odd) Even.zero
  have hM_abs : (M.natAbs : ℤ) = M := Int.natAbs_of_nonneg (by omega)
  have hdvd_fac : ∀ p ∈ m.primeFactors, n ∣ m.factorization p := by
    intro p hp_mem
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_m : p ∣ m := (Nat.mem_primeFactors.mp hp_mem).2.1
    have hp2 : p ≠ 2 := by
      rintro rfl; exact (Nat.not_even_iff_odd.mpr hm_odd) (even_iff_two_dvd.mpr hp_m)
    have hp_M : (p : ℤ) ∣ M := by
      rw [← hM_abs]
      exact Int.natCast_dvd_natCast.mpr (dvd_trans hp_m ⟨2 ^ e, by rw [hm_eq, mul_comm]⟩)
    have hp_not_xden : ¬ (p ∣ x.den) := fun hpd ↦
      not_dvd_den_of_odd_prime_dvd_santicolaRedB_pow_add hp hp2 hp_M
        (Int.natCast_dvd_natCast.mpr hpd)
    have hp_not_w : ¬ (p ∣ w.natAbs) := fun hpd ↦
      not_dvd_santicolaRedW_of_prime_dvd_pow_add hp hp_M (Int.natCast_dvd.mpr hpd)
    have hp_not_2e : ¬ (p ∣ 2 ^ e) := fun hpd ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd) with rfl | rfl
      · exact hp.ne_one rfl
      · exact hp2 rfl
    have hp_not_Nh : ¬ (p ∣ Nh.natAbs) := by
      intro hpd
      have hp_2vw : (p : ℤ) ∣ (2 : ℤ) ^ santicolaShift S * (x.den : ℤ) * w ^ k := by
        have hsub := dvd_sub (Int.natCast_dvd.mpr hpd)
          (dvd_mul_of_dvd_right hp_M (x.num - (2 : ℤ) ^ santicolaShift S * (x.den : ℤ)))
        dsimp only [Nh] at hsub
        rwa [add_sub_cancel_left] at hsub
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hp_int.dvd_or_dvd hp_2vw with hp_2v | hp_wk
      · rcases hp_int.dvd_or_dvd hp_2v with hp_2s | hp_v
        · rcases (Nat.dvd_prime Nat.prime_two).mp
              (Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hp hp_2s)) with rfl | rfl
          · exact hp.ne_one rfl
          · exact hp2 rfl
        · exact hp_not_xden (Int.natCast_dvd_natCast.mp hp_v)
      · exact not_dvd_santicolaRedW_of_prime_dvd_pow_add hp hp_M (Int.Prime.dvd_pow' hp hp_wk)
    have hfac_eq := congrArg (fun N : ℕ ↦ N.factorization p) hnat_eq
    rw [Nat.factorization_mul (mul_ne_zero hM_abs_ne hNh_abs_ne) hyden_pow_ne,
      Nat.factorization_mul hM_abs_ne hNh_abs_ne,
      Nat.factorization_mul (mul_ne_zero x.den_nz hw_abs_pow_ne) hynum_pow_ne,
      Nat.factorization_mul x.den_nz hw_abs_pow_ne,
      Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
      hm_eq, Nat.factorization_mul (pow_ne_zero e (by decide)) hm_ne] at hfac_eq
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hp_not_2e,
      Nat.factorization_eq_zero_of_not_dvd hp_not_Nh,
      Nat.factorization_eq_zero_of_not_dvd hp_not_xden,
      Nat.factorization_eq_zero_of_not_dvd hp_not_w,
      mul_zero, zero_add, add_zero] at hfac_eq
    exact (Nat.dvd_add_left (dvd_mul_right n (y.den.factorization p))).mp
      ⟨y.num.natAbs.factorization p, hfac_eq⟩
  set z₀ : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / n)
  have hz₀_pow : z₀ ^ n = m := by
    dsimp only [z₀]; rw [← Finset.prod_pow]
    calc ∏ p ∈ m.primeFactors, (p ^ (m.factorization p / n)) ^ n
        = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          rw [← pow_mul, Nat.div_mul_cancel (hdvd_fac p hp)]
      _ = m := (Nat.prod_primeFactors_pow_factorization hm_ne).symm
  have hz₀_odd : Odd (z₀ : ℤ) := by
    have hz₀_odd_nat : Odd z₀ := by
      by_contra hz₀_even
      rw [Nat.not_odd_iff_even] at hz₀_even
      exact (Nat.not_even_iff_odd.mpr hm_odd)
        (hz₀_pow ▸ hz₀_even.pow_of_ne_zero (by omega))
    obtain ⟨r, hr⟩ := hz₀_odd_nat
    exact ⟨(r : ℤ), by exact_mod_cast hr⟩
  have he_lt2 : e < 2 := by
    by_contra he_ge2
    have h4_dvd : (4 : ℤ) ∣ M := by
      rw [← hM_abs, hm_eq, ← Nat.sub_add_cancel (by omega : 2 ≤ e), pow_add]
      push_cast; exact ⟨(2 : ℤ) ^ (e - 2) * (m : ℤ), by ring⟩
    exact not_four_dvd_santicolaRedB_pow_add S x h4_dvd
  refine ⟨(z₀ : ℤ), hz₀_odd, ?_⟩
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · left; rw [← hM_abs, hm_eq, pow_zero, one_mul, ← hz₀_pow, Nat.cast_pow]
  · right
    rw [← hM_abs, hm_eq, pow_one, ← hz₀_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]

/-! ### 2. Main Theorem and Question 2 -/

/-- For every finite subset $S \subseteq \mathbb{Q}$ (including $S = \emptyset$) and every rational
$x \in \mathbb{Q}$, if $f_S(x) \in \mathcal{P}_{\mathbb{Q}}$, then $x \in S$. -/
theorem mem_of_isPerfectPower_aeval_santicolaPoly {S : Finset ℚ} {x : ℚ}
    (hx : IsPerfectPower (aeval x (santicolaPoly S))) : x ∈ S := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · rw [aeval_santicolaPoly_empty] at hx
    exact absurd hx Rat.not_isPerfectPower_two
  · rw [← santicolaRedB_eq_zero_iff_mem]
    rcases eq_or_ne (aeval x (santicolaPoly S)) 0 with hx0 | hx_ne
    · exact santicolaRedB_eq_zero_of_aeval_eq_zero hS_ne hx0
    · rcases isPerfectPower_iff.mp hx with ⟨y, n, hn, hy_pow⟩
      have hy_ne : y ≠ 0 := by
        rintro rfl; rw [zero_pow (by omega)] at hy_pow; exact hx_ne hy_pow.symm
      obtain ⟨z, _, hz_cases⟩ :=
        exists_odd_pow_or_two_mul_pow_santicolaRedB_pow_add hS_ne hn hy_ne hy_pow.symm
      obtain ⟨q, hkq⟩ := four_dvd_santicolaExp S
      have hq_ne : q ≠ 0 := by have h4 := four_le_santicolaExp S; omega
      have hpow4 : (santicolaRedB S x ^ q) ^ 4 + (santicolaRedW S x ^ q) ^ 4 =
          santicolaRedB S x ^ santicolaExp S + santicolaRedW S x ^ santicolaExp S := by
        rw [← pow_mul, ← pow_mul, mul_comm q 4, ← hkq]
      have hcop_q : IsCoprime (santicolaRedB S x ^ q) (santicolaRedW S x ^ q) :=
        (isCoprime_santicolaRedB_santicolaRedW S x).pow
      rcases hz_cases with hz1 | hz2
      · rw [← hpow4] at hz1
        rcases eq_zero_pm_one_of_pow_four_add_pow_four_eq_pow hn hcop_q hz1 with
          ⟨hBq, _⟩ | ⟨hwq, _⟩
        · exact (pow_eq_zero_iff hq_ne).mp hBq
        · have hw0 : santicolaRedW S x = 0 := (pow_eq_zero_iff hq_ne).mp hwq
          have hw1 := one_le_santicolaRedW S x
          omega
      · rw [← hpow4] at hz2
        obtain ⟨hBq, hwq⟩ :=
          eq_pm_one_of_pow_four_add_pow_four_eq_two_mul_pow hn hcop_q hz2
        have hsum2 : santicolaRedB S x ^ santicolaExp S +
            santicolaRedW S x ^ santicolaExp S = 2 := by
          rw [← hpow4]
          rcases hBq with h1 | h1 <;> rcases hwq with h2 | h2 <;> rw [h1, h2] <;> norm_num
        exact absurd hsum2 (santicolaRedB_pow_add_ne_two hS_ne hx)

/-- When $S \subseteq \mathcal{P}_{\mathbb{Q}}$, a rational $x \in \mathbb{Q}$ satisfies
$f_S(x) \in \mathcal{P}_{\mathbb{Q}}$ if and only if $x \in S$. -/
theorem isPerfectPower_aeval_santicolaPoly_iff {S : Finset ℚ}
    (hS : (S : Set ℚ) ⊆ perfectPowers ℚ) {x : ℚ} :
    IsPerfectPower (aeval x (santicolaPoly S)) ↔ x ∈ S := by
  refine ⟨mem_of_isPerfectPower_aeval_santicolaPoly, fun hx ↦ ?_⟩
  rw [aeval_santicolaPoly_of_mem hx, ← mem_perfectPowers_iff]
  exact hS hx

/-- **Santicola's Explicit Polynomial Theorem**: for every finite subset
$S \subseteq \mathcal{P}_{\mathbb{Q}}$, the rational values of Santicola's integer polynomial
$f_S \in \mathbb{Z}[X]$ intersect $\mathcal{P}_{\mathbb{Q}}$ in precisely $S$:
$f_S(\mathbb{Q}) \cap \mathcal{P}_{\mathbb{Q}} = S$. -/
theorem range_aeval_santicolaPoly_inter_perfectPowers {S : Finset ℚ}
    (hS : (S : Set ℚ) ⊆ perfectPowers ℚ) :
    Set.range (fun x : ℚ ↦ aeval x (santicolaPoly S)) ∩ perfectPowers ℚ =
      (S : Set ℚ) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_range, mem_perfectPowers_iff, Finset.mem_coe]
  constructor
  · rintro ⟨⟨x, rfl⟩, hy⟩
    have hx : x ∈ S := mem_of_isPerfectPower_aeval_santicolaPoly hy
    rwa [aeval_santicolaPoly_of_mem hx]
  · intro hy
    exact ⟨⟨y, aeval_santicolaPoly_of_mem hy⟩, mem_perfectPowers_iff.mp (hS hy)⟩

/-- **Theorem 3** (algebraic evaluation form): for every finite subset
$S \subseteq \mathcal{P}_{\mathbb{Q}}$ of rational perfect powers, there exists an integer
polynomial $f \in \mathbb{Z}[X]$ such that $f(\mathbb{Q}) \cap \mathcal{P}_{\mathbb{Q}} = S$. -/
theorem exists_int_polynomial_range_aeval_inter_perfectPowers_eq {S : Set ℚ}
    (hS_fin : S.Finite) (hS : S ⊆ perfectPowers ℚ) :
    ∃ f : Polynomial ℤ,
      Set.range (fun x : ℚ ↦ aeval x f) ∩ perfectPowers ℚ = S := by
  refine ⟨santicolaPoly hS_fin.toFinset, ?_⟩
  rw [range_aeval_santicolaPoly_inter_perfectPowers]
  · exact hS_fin.coe_toFinset
  · rwa [hS_fin.coe_toFinset]

/-- **Theorem 3** (mapped polynomial evaluation form): for every finite subset
$S \subseteq \mathcal{P}_{\mathbb{Q}}$, there exists an integer polynomial $f \in \mathbb{Z}[X]$
whose image in $\mathbb{Q}[X]$ satisfies $f(\mathbb{Q}) \cap \mathcal{P}_{\mathbb{Q}} = S$. -/
theorem exists_int_polynomial_range_eval_map_inter_perfectPowers_eq {S : Set ℚ}
    (hS_fin : S.Finite) (hS : S ⊆ perfectPowers ℚ) :
    ∃ f : Polynomial ℤ,
      Set.range (f.map (Int.castRingHom ℚ)).eval ∩ perfectPowers ℚ = S := by
  obtain ⟨f, hf⟩ := exists_int_polynomial_range_aeval_inter_perfectPowers_eq hS_fin hS
  refine ⟨f, ?_⟩
  have hfun : (f.map (Int.castRingHom ℚ)).eval = fun x : ℚ ↦ aeval x f := by
    ext x
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, Polynomial.eval_map_algebraMap]
  rwa [hfun]

/-- **Question 2** (equation (3)): affirmative answer to Siksek's
rational perfect-power question: for every finite subset $S \subseteq \mathcal{P}_{\mathbb{Q}}$ of
rational perfect powers, there exists a rational polynomial $f \in \mathbb{Q}[X]$ such that
$f(\mathbb{Q}) \cap \mathcal{P}_{\mathbb{Q}} = S$. -/
theorem exists_rat_polynomial_range_eval_inter_perfectPowers_eq {S : Set ℚ}
    (hS_fin : S.Finite) (hS : S ⊆ perfectPowers ℚ) :
    ∃ f : Polynomial ℚ, Set.range f.eval ∩ perfectPowers ℚ = S := by
  obtain ⟨f, hf⟩ := exists_int_polynomial_range_eval_map_inter_perfectPowers_eq hS_fin hS
  exact ⟨f.map (Int.castRingHom ℚ), hf⟩

/-- **Intended-Domain Joint Non-Vacuity Witness** for Santicola's construction on the non-degenerate
finite subset $S = \{-8 / 27, 0, 1, 9 / 4\} \subseteq \mathcal{P}_{\mathbb{Q}}$ containing a
negative non-integer odd cube, zero, a unit, and a positive non-integer square with distinct prime
denominators $2$ and $3$: $f_S(\mathbb{Q}) \cap \mathcal{P}_{\mathbb{Q}} = S$. -/
theorem range_aeval_santicolaPoly_witness :
    Set.range (fun x : ℚ ↦
      aeval x (santicolaPoly ({(-8 : ℚ) / 27, 0, 1, (9 : ℚ) / 4} : Finset ℚ))) ∩
      perfectPowers ℚ =
    ({(-8 : ℚ) / 27, 0, 1, (9 : ℚ) / 4} : Set ℚ) := by
  have hsub : (({(-8 : ℚ) / 27, 0, 1, (9 : ℚ) / 4} : Finset ℚ) : Set ℚ) ⊆ perfectPowers ℚ := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rw [mem_perfectPowers_iff, isPerfectPower_iff]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨(-2 : ℚ) / 3, 3, by decide, by norm_num⟩
    · exact ⟨0, 2, le_rfl, by norm_num⟩
    · exact ⟨1, 2, le_rfl, by norm_num⟩
    · exact ⟨(3 : ℚ) / 2, 2, le_rfl, by norm_num⟩
  rw [range_aeval_santicolaPoly_inter_perfectPowers hsub]
  simp only [Finset.coe_insert, Finset.coe_singleton]

end Papers.arxiv_2208_05145
