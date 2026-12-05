module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Gontsov, Irina Goryuchkina, Alberto
   Lastra, "Small divisors in the problem of the convergence of generalized power series
   solutions of $q$-difference equations", arXiv:2209.09365, https://arxiv.org/abs/2209.09365.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09365.Defs
public import Papers.arxiv_2209_09365.SmallDivisors
public import Papers.arxiv_2209_09365.Majorant
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Main Small-Divisor Estimate, Polydisc Convergence, and Sector Convergence

This module formalizes Sections 2.4 and 2.5 of R. Gontsov, I. Goryuchkina, and A. Lastra,
*Small divisors in the problem of the convergence of generalized power series solutions of
$q$-difference equations* (`arXiv:2209.09365`, lines 532–640):

- Siegel's elementary product inequality (`siegel_lemma1`).
- Lemma 5 (`lemma_l3`): the main estimate
  $s_{\bf m}^n \delta_{\bf m} \le |{\bf m}|^{-2\nu n} N_2^{|{\bf m}| - 1} Q^{|{\bf m}|}$,
  yielding exponential growth bounds for $\delta_{\bf m}$ (`deltaSeq_exp_bound`) and for the
  reduced power series solution (`reducedSolution_exp_bound`).
- Polydisc convergence (`HasPolydiscConvergence`, `hasPolydiscConvergence_of_exp_bound`).
- Substitution $z_i \mapsto z^{\alpha_i}$ (`evalMvPowerSeriesExp`) and uniform holomorphic
  convergence on open sectors of opening $< 2\pi$ (`HasSectorConvergence`,
  `hasSectorConvergence_of_exp_bound`, `hasSectorConvergence_add_zPow_mul_of_exp_bound`,
  `hasSectorConvergence_of_reducedSolution`).

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial MvPolynomial

public section

/-! ### Part 1: Siegel's Lemma 1 -/

private lemma sum_le_card_mul_prod {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 1 ≤ f a) :
    ∑ a ∈ s, f a ≤ (s.card : ℝ) * ∏ a ∈ s, f a := by
  classical
  calc ∑ a ∈ s, f a
      ≤ ∑ _a ∈ s, ∏ b ∈ s, f b := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← Finset.mul_prod_erase s f ha]
        exact le_mul_of_one_le_right (zero_le_one.trans (hf a ha))
          (Finset.one_le_prod₀ fun b hb => hf b (Finset.mem_of_mem_erase hb))
    _ = (s.card : ℝ) * ∏ b ∈ s, f b := by simp

private lemma four_mul_le_eight_pow {τ : ℕ} (hτ : 2 ≤ τ) :
    4 * (τ : ℝ) * ((τ : ℝ) - 1) ^ 2 ≤ (8 : ℝ) ^ (τ - 1) := by
  induction τ, hτ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ (8 : ℝ), Nat.cast_add, Nat.cast_one,
      show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]
    have hstep : 4 * ((k : ℝ) + 1) * (k : ℝ) ^ 2 ≤ 4 * (k : ℝ) * ((k : ℝ) - 1) ^ 2 * 8 := by
      nlinarith [sq_nonneg ((k : ℝ) - 2)]
    linarith

private lemma nat_le_eight_pow_pred {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ≤ (8 : ℝ) ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ (8 : ℝ), Nat.cast_add, Nat.cast_one]
    nlinarith

private lemma sixteen_mul_sq_le_eight_pow {τ : ℕ} (hτ : 2 ≤ τ) :
    16 * (τ : ℝ) ^ 2 ≤ (8 : ℝ) ^ τ := by
  induction τ, hτ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [pow_succ (8 : ℝ), Nat.cast_add, Nat.cast_one]
    have hstep : 16 * ((k : ℝ) + 1) ^ 2 ≤ 16 * (k : ℝ) ^ 2 * 8 := by nlinarith
    linarith

private lemma sixty_four_mul_sq_le_nine_mul_eight_pow_ge3 {τ : ℕ} (hτ : 3 ≤ τ) :
    64 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2 ≤ 9 * (8 : ℝ) ^ τ := by
  induction τ, hτ using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [pow_succ (8 : ℝ), Nat.cast_add, Nat.cast_one, show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]
    have hpoly : ((k : ℝ) + 1) ^ 2 ≤ 8 * ((k : ℝ) - 1) ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) - 3)]
    have hmul : 64 * ((k : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 ≤
        64 * (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 * 8 := by
      nlinarith [sq_nonneg (k : ℝ)]
    linarith

private lemma sixty_four_mul_sq_le_nine_mul_eight_pow {τ : ℕ} (hτ : 2 ≤ τ) :
    64 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2 ≤ 9 * (8 : ℝ) ^ τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ3
  · norm_num
  · exact sixty_four_mul_sq_le_nine_mul_eight_pow_ge3 hτ3

/-- Siegel's Lemma 1 (elementary product lower bound used in the main estimate). -/
theorem siegel_lemma1 {r τ : ℕ} (hτ : 2 ≤ τ)
    {x : Fin r → ℝ} {y : Fin τ → ℝ} {M : ℝ}
    (hx : ∀ p, 1 ≤ x p) (hy : ∀ i, 1 ≤ y i)
    (hsum : (∑ p, x p) + (∑ i, y i) = M)
    (hSy : M / 2 < ∑ i, y i)
    (hy_le : ∀ i, y i ≤ M / 2) :
    M ^ 3 / (8 : ℝ) ^ (r + τ - 1) ≤ (∏ i, y i ^ 2) * (∏ p, x p) := by
  have : Nonempty (Fin τ) := ⟨⟨0, by omega⟩⟩
  set Sx : ℝ := ∑ p : Fin r, x p
  set Sy : ℝ := ∑ i : Fin τ, y i
  have hSx_ge : (r : ℝ) ≤ Sx := by
    calc (r : ℝ) = ∑ _p : Fin r, (1 : ℝ) := by simp
      _ ≤ Sx := Finset.sum_le_sum fun p _ => hx p
  have hSy_ge : (τ : ℝ) ≤ Sy := by
    calc (τ : ℝ) = ∑ _i : Fin τ, (1 : ℝ) := by simp
      _ ≤ Sy := Finset.sum_le_sum fun i _ => hy i
  have hτ_ge2 : (2 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := by linarith
  have hτ1_pos : (0 : ℝ) < (τ : ℝ) - 1 := by linarith
  have hM_pos : 0 < M := by linarith [show (0 : ℝ) ≤ (r : ℝ) from Nat.cast_nonneg r]
  have hPx_ge1 : 1 ≤ ∏ p : Fin r, x p := Finset.one_le_prod₀ fun p _ => hx p
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  set Y : ℝ := y i₀
  set Y' : ℝ := ∑ i ∈ Finset.univ.erase i₀, y i
  have hY_ge1 : 1 ≤ Y := hy i₀
  have hY_le : Y ≤ M / 2 := hy_le i₀
  have hSy_split : Y + Y' = Sy := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i₀)
  have hSy_le : Sy ≤ (τ : ℝ) * Y := by
    calc Sy = ∑ i : Fin τ, y i := rfl
      _ ≤ ∑ _i : Fin τ, Y := Finset.sum_le_sum fun i _ => hi₀ i (Finset.mem_univ i)
      _ = (τ : ℝ) * Y := by simp
  have hY'_nn : 0 ≤ Y' := Finset.sum_nonneg fun i _ => zero_le_one.trans (hy i)
  have hPy_eq : ∏ i : Fin τ, y i ^ 2 =
      Y ^ 2 * (∏ i ∈ Finset.univ.erase i₀, y i) ^ 2 := by
    rw [Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ i₀), mul_pow]
  have hPerase_ge1 : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, y i :=
    Finset.one_le_prod₀ fun i _ => hy i
  have hPy_ge_Y2 : Y ^ 2 ≤ ∏ i : Fin τ, y i ^ 2 := by
    rw [hPy_eq]
    exact le_mul_of_one_le_right (sq_nonneg Y) (one_le_pow₀ hPerase_ge1)
  have hY'_le_prod : Y' ≤ ((τ : ℝ) - 1) * ∏ i ∈ Finset.univ.erase i₀, y i := by
    have hcard : ((Finset.univ.erase i₀).card : ℝ) = (τ : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [← hcard]
    exact sum_le_card_mul_prod _ fun i _ => hy i
  have hPy_ge_YY' : Y ^ 2 * Y' ^ 2 / ((τ : ℝ) - 1) ^ 2 ≤ ∏ i : Fin τ, y i ^ 2 := by
    rw [div_le_iff₀ (pow_pos hτ1_pos 2), hPy_eq]
    have hsq : Y' ^ 2 ≤ ((τ : ℝ) - 1) ^ 2 * (∏ i ∈ Finset.univ.erase i₀, y i) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hY'_nn hY'_le_prod 2
    nlinarith [sq_nonneg Y]
  by_cases hr0 : r = 0
  · subst hr0
    have hSx0 : Sx = 0 := by simp [Sx]
    have hSyM : Sy = M := by linarith
    have hY_ge : M / (τ : ℝ) ≤ Y := (div_le_iff₀ hτ_pos).mpr (by linarith)
    have hY'_ge : M / 2 ≤ Y' := by linarith
    have hM_ge_τ : (τ : ℝ) ≤ M := by linarith
    have hprod_ge : M ^ 4 / (4 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) ≤
        Y ^ 2 * Y' ^ 2 / ((τ : ℝ) - 1) ^ 2 := by
      have h1 : (M / (τ : ℝ)) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hY_ge 2
      have h2 : (M / 2) ^ 2 ≤ Y' ^ 2 := pow_le_pow_left₀ (by positivity) hY'_ge 2
      have h3 : (M / (τ : ℝ)) ^ 2 * (M / 2) ^ 2 ≤ Y ^ 2 * Y' ^ 2 :=
        mul_le_mul h1 h2 (by positivity) (sq_nonneg Y)
      calc M ^ 4 / (4 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2)
          = (M / (τ : ℝ)) ^ 2 * (M / 2) ^ 2 / ((τ : ℝ) - 1) ^ 2 := by
            field_simp [hτ_pos.ne', hτ1_pos.ne']; ring
        _ ≤ Y ^ 2 * Y' ^ 2 / ((τ : ℝ) - 1) ^ 2 :=
            div_le_div_of_nonneg_right h3 (sq_nonneg _)
    have hM4 : M ^ 3 / (4 * (τ : ℝ) * ((τ : ℝ) - 1) ^ 2) ≤
        M ^ 4 / (4 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc M ^ 3 * (4 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2)
          = (M ^ 3 * (τ : ℝ)) * (4 * (τ : ℝ) * ((τ : ℝ) - 1) ^ 2) := by ring
        _ ≤ (M ^ 3 * M) * (4 * (τ : ℝ) * ((τ : ℝ) - 1) ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_ge_τ (pow_nonneg hM_pos.le 3)) (by positivity)
        _ = M ^ 4 * (4 * (τ : ℝ) * ((τ : ℝ) - 1) ^ 2) := by ring
    have h8 : M ^ 3 / (8 : ℝ) ^ (0 + τ - 1) ≤ M ^ 3 / (4 * (τ : ℝ) * ((τ : ℝ) - 1) ^ 2) := by
      rw [zero_add]
      exact div_le_div_of_nonneg_left (pow_nonneg hM_pos.le 3) (by positivity)
        (four_mul_le_eight_pow hτ)
    calc M ^ 3 / (8 : ℝ) ^ (0 + τ - 1)
        ≤ ∏ i : Fin τ, y i ^ 2 := h8.trans (hM4.trans (hprod_ge.trans hPy_ge_YY'))
      _ ≤ (∏ i : Fin τ, y i ^ 2) * (∏ p : Fin 0, x p) := by simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    by_cases hSx_big : M / 4 ≤ Sx
    · have hY_ge : M / (2 * (τ : ℝ)) ≤ Y := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hPy : M ^ 2 / (4 * (τ : ℝ) ^ 2) ≤ ∏ i : Fin τ, y i ^ 2 := by
        have h1 : (M / (2 * (τ : ℝ))) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hY_ge 2
        have h2 : M ^ 2 / (4 * (τ : ℝ) ^ 2) = (M / (2 * (τ : ℝ))) ^ 2 := by
          field_simp [hτ_pos.ne']; ring
        linarith
      have hPx : M / (4 * (r : ℝ)) ≤ ∏ p : Fin r, x p := by
        have hcard := sum_le_card_mul_prod (Finset.univ : Finset (Fin r)) fun p _ => hx p
        simp only [Finset.card_univ, Fintype.card_fin] at hcard
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hprod : M ^ 3 / (16 * (r : ℝ) * (τ : ℝ) ^ 2) ≤
          (∏ i : Fin τ, y i ^ 2) * (∏ p : Fin r, x p) := by
        have hmul := mul_le_mul hPy hPx (by positivity) (by linarith [sq_nonneg Y])
        have hid : (M ^ 2 / (4 * (τ : ℝ) ^ 2)) * (M / (4 * (r : ℝ))) =
            M ^ 3 / (16 * (r : ℝ) * (τ : ℝ) ^ 2) := by
          field_simp [hτ_pos.ne', hr_pos.ne']; ring
        linarith
      have hdenom : 16 * (r : ℝ) * (τ : ℝ) ^ 2 ≤ (8 : ℝ) ^ (r + τ - 1) := by
        have h1 := nat_le_eight_pow_pred hr1
        have h2 := sixteen_mul_sq_le_eight_pow hτ
        have hpow : (8 : ℝ) ^ (r - 1) * (8 : ℝ) ^ τ = (8 : ℝ) ^ (r + τ - 1) := by
          rw [← pow_add, show r - 1 + τ = r + τ - 1 by omega]
        calc 16 * (r : ℝ) * (τ : ℝ) ^ 2
            = (r : ℝ) * (16 * (τ : ℝ) ^ 2) := by ring
          _ ≤ (8 : ℝ) ^ (r - 1) * (8 : ℝ) ^ τ :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = (8 : ℝ) ^ (r + τ - 1) := hpow
      exact (div_le_div_of_nonneg_left (pow_nonneg hM_pos.le 3) (by positivity) hdenom).trans hprod
    · push Not at hSx_big
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hM_gt4 : 4 < M := by linarith
      have hY_ge : 3 * M / (4 * (τ : ℝ)) ≤ Y := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hY'_ge : M / 4 ≤ Y' := by linarith
      have hprod_ge : 9 * M ^ 4 / (256 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) ≤
          Y ^ 2 * Y' ^ 2 / ((τ : ℝ) - 1) ^ 2 := by
        have h1 : (3 * M / (4 * (τ : ℝ))) ^ 2 ≤ Y ^ 2 :=
          pow_le_pow_left₀ (by positivity) hY_ge 2
        have h2 : (M / 4) ^ 2 ≤ Y' ^ 2 := pow_le_pow_left₀ (by positivity) hY'_ge 2
        have h3 : (3 * M / (4 * (τ : ℝ))) ^ 2 * (M / 4) ^ 2 ≤ Y ^ 2 * Y' ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (sq_nonneg Y)
        calc 9 * M ^ 4 / (256 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2)
            = (3 * M / (4 * (τ : ℝ))) ^ 2 * (M / 4) ^ 2 / ((τ : ℝ) - 1) ^ 2 := by
              field_simp [hτ_pos.ne', hτ1_pos.ne']; ring
          _ ≤ Y ^ 2 * Y' ^ 2 / ((τ : ℝ) - 1) ^ 2 :=
              div_le_div_of_nonneg_right h3 (sq_nonneg _)
      have hM4 : 9 * M ^ 3 / (64 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) ≤
          9 * M ^ 4 / (256 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) := by
        calc 9 * M ^ 3 / (64 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2)
            = (9 * M ^ 3 * 4) / (256 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) := by
              field_simp [hτ_pos.ne', hτ1_pos.ne']; ring
          _ ≤ (9 * M ^ 3 * M) / (256 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hM_gt4.le (by positivity)) (by positivity)
          _ = 9 * M ^ 4 / (256 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) := by ring
      have h8τ : M ^ 3 / (8 : ℝ) ^ τ ≤ 9 * M ^ 3 / (64 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h64 := sixty_four_mul_sq_le_nine_mul_eight_pow hτ
        calc M ^ 3 * (64 * (τ : ℝ) ^ 2 * ((τ : ℝ) - 1) ^ 2)
            ≤ M ^ 3 * (9 * (8 : ℝ) ^ τ) := mul_le_mul_of_nonneg_left h64 (by positivity)
          _ = 9 * M ^ 3 * (8 : ℝ) ^ τ := by ring
      have h8r : M ^ 3 / (8 : ℝ) ^ (r + τ - 1) ≤ M ^ 3 / (8 : ℝ) ^ τ :=
        div_le_div_of_nonneg_left (pow_nonneg hM_pos.le 3) (by positivity)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8) (by omega))
      have hPy : M ^ 3 / (8 : ℝ) ^ (r + τ - 1) ≤ ∏ i : Fin τ, y i ^ 2 :=
        h8r.trans (h8τ.trans (hM4.trans (hprod_ge.trans hPy_ge_YY')))
      exact hPy.trans (le_mul_of_one_le_right
        (Finset.prod_nonneg fun i _ => sq_nonneg (y i)) hPx_ge1)

/-! ### Part 2: Lemma 5 (`lemma_l3`) -/

/-- The constant $N_2(\nu, n) = 8^{\nu n} N_1(\nu)^n$ in Lemma 5. -/
noncomputable def N2 (ν : ℝ) (n : ℕ) : ℝ :=
  (8 : ℝ) ^ (ν * (n : ℝ)) * (N1 ν) ^ n

theorem N2_def (ν : ℝ) (n : ℕ) :
    N2 ν n = (8 : ℝ) ^ (ν * (n : ℝ)) * (N1 ν) ^ n := by rfl

theorem N2_pos (ν : ℝ) (n : ℕ) : 0 < N2 ν n := by
  rw [N2_def, N1_def]
  positivity

theorem one_le_N2 {ν : ℝ} (hν : 0 ≤ ν) (n : ℕ) : 1 ≤ N2 ν n := by
  rw [N2_def, N1_def]
  have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ (ν * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h2 : (1 : ℝ) ≤ ((2 : ℝ) ^ (2 * ν + 1)) ^ n :=
    one_le_pow₀ (Real.one_le_rpow (by norm_num) (by linarith))
  exact one_le_mul_of_one_le_of_one_le h1 h2

/-- The weight $Q = \max(1, |q_1|^n, \dots, |q_s|^n)$ in Lemma 5. -/
noncomputable def QWeight {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (n : ℕ) : ℝ :=
  if h : 0 < s then
    max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      fun i : Fin s => ‖qPow q (α i)‖ ^ n)
  else 1

theorem QWeight_def {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (n : ℕ) :
    QWeight q α n =
      if h : 0 < s then
        max 1 (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
          fun i : Fin s => ‖qPow q (α i)‖ ^ n)
      else 1 := by rfl

theorem one_le_QWeight {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (n : ℕ) :
    1 ≤ QWeight q α n := by
  rw [QWeight_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem QWeight_pos {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (n : ℕ) :
    0 < QWeight q α n :=
  lt_of_lt_of_le zero_lt_one (one_le_QWeight q α n)

theorem norm_qPow_pow_le_QWeight {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (n : ℕ) (i : Fin s) :
    ‖qPow q (α i)‖ ^ n ≤ QWeight q α n := by
  have hs : 0 < s := Nat.pos_of_ne_zero (Fin.pos i).ne'
  rw [QWeight_def]
  split_ifs
  exact le_trans (Finset.le_sup' (f := fun j : Fin s => ‖qPow q (α j)‖ ^ n) (Finset.mem_univ i))
    (le_max_right _ _)

private lemma exists_single_of_multiDeg_eq_one {s : ℕ} {m : Fin s →₀ ℕ} (hm : multiDeg m = 1) :
    ∃ i : Fin s, m = Finsupp.single i 1 := by
  have hne : m ≠ 0 := multiDeg_pos_iff.mp (by omega)
  have hex : ∃ i : Fin s, m i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  rw [multiDeg_eq_sum] at hm
  have hmi_le : m i ≤ 1 := by
    have := Finset.single_le_sum (f := fun j : Fin s => m j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have hmi : m i = 1 := by omega
  ext j
  by_cases hji : j = i
  · subst hji; rw [Finsupp.single_eq_same, hmi]
  · rw [Finsupp.single_eq_of_ne hji]
    have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin s => m k) (Finset.mem_univ i)
    have hmj_le : m j ≤ ∑ k ∈ Finset.univ.erase i, m k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    omega

theorem sWeight_pow_le_QWeight_of_deg_one {s : ℕ} (q : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {m : Fin s →₀ ℕ} (hm : multiDeg m = 1) :
    sWeight q α m ^ n ≤ QWeight q α n := by
  obtain ⟨i, rfl⟩ := exists_single_of_multiDeg_eq_one hm
  have hqp : qProd q α (Finsupp.single i 1) = qPow q (α i) := by
    rw [qProd_eq_qPow, multiDot_single, Nat.cast_one, one_mul]
  rw [sWeight_def, hqp]
  rcases le_total (1 : ℝ) ‖qPow q (α i)‖ with h | h
  · rw [max_eq_right h]
    exact norm_qPow_pow_le_QWeight q α n i
  · rw [max_eq_left h, one_pow]
    exact one_le_QWeight q α n

private noncomputable def alphaBound (ν : ℝ) (n : ℕ) (Q : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) ^ (-(2 * ν * (n : ℝ))) * (N2 ν n) ^ (d - 1) * Q ^ d

private lemma alphaBound_pos {ν Q : ℝ} (n : ℕ) (hQ : 0 < Q) {d : ℕ} (hd : 1 ≤ d) :
    0 < alphaBound ν n Q d := by
  have hd' : (0 : ℝ) < (d : ℝ) := by positivity
  have hN2 := N2_pos ν n
  unfold alphaBound
  positivity

private lemma alphaBound_mul_le {ν Q : ℝ} (hν : 0 < ν) (n : ℕ) (hQ : 0 < Q)
    {d₁ d₂ : ℕ} (h1 : 1 ≤ d₁) (h2 : 1 ≤ d₂) :
    alphaBound ν n Q d₁ * alphaBound ν n Q d₂ ≤ alphaBound ν n Q (d₁ + d₂) := by
  have hd1 : (0 : ℝ) < (d₁ : ℝ) := by positivity
  have hd2 : (0 : ℝ) < (d₂ : ℝ) := by positivity
  have hd12 : (0 : ℝ) < ((d₁ + d₂ : ℕ) : ℝ) := by positivity
  have h1r : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast h1
  have h2r : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast h2
  have hfrac : ((d₁ + d₂ : ℕ) : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (mul_pos hd1 hd2), Nat.cast_add]
    nlinarith
  have h2_le_N2 : (2 : ℝ) ^ (2 * ν * (n : ℝ)) ≤ N2 ν n := by
    rw [N2_def]
    have hpow2 : (2 : ℝ) ^ (2 * ν * (n : ℝ)) = (4 : ℝ) ^ (ν * (n : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    have h48 : (4 : ℝ) ^ (ν * (n : ℝ)) ≤ (8 : ℝ) ^ (ν * (n : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    have hN1 : (1 : ℝ) ≤ (N1 ν) ^ n :=
      one_le_pow₀ (by rw [N1_def]; exact Real.one_le_rpow (by norm_num) (by linarith))
    exact hpow2 ▸ h48.trans (le_mul_of_one_le_right (by positivity) hN1)
  have hrpow : (((d₁ + d₂ : ℕ) : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) ^ (2 * ν * (n : ℝ)) ≤ N2 ν n :=
    (Real.rpow_le_rpow (by positivity) hfrac (by positivity)).trans h2_le_N2
  have hrpow_id : (d₁ : ℝ) ^ (-(2 * ν * (n : ℝ))) * (d₂ : ℝ) ^ (-(2 * ν * (n : ℝ))) =
      ((d₁ + d₂ : ℕ) : ℝ) ^ (-(2 * ν * (n : ℝ))) *
        (((d₁ + d₂ : ℕ) : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) ^ (2 * ν * (n : ℝ)) := by
    rw [Real.div_rpow hd12.le (mul_pos hd1 hd2).le, Real.mul_rpow hd1.le hd2.le,
      Real.rpow_neg hd1.le, Real.rpow_neg hd2.le, Real.rpow_neg hd12.le]
    have ha : ((d₁ + d₂ : ℕ) : ℝ) ^ (2 * ν * (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hd12 _).ne'
    have hb : (d₁ : ℝ) ^ (2 * ν * (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hd1 _).ne'
    have hc : (d₂ : ℝ) ^ (2 * ν * (n : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hd2 _).ne'
    field_simp [ha, hb, hc]
  have hN2_exp : (N2 ν n) ^ (d₁ - 1) * (N2 ν n) ^ (d₂ - 1) * N2 ν n =
      (N2 ν n) ^ (d₁ + d₂ - 1) := by
    rw [← pow_add, ← pow_succ]
    congr 1; omega
  unfold alphaBound
  have hQ_exp : Q ^ d₁ * Q ^ d₂ = Q ^ (d₁ + d₂) := (pow_add Q d₁ d₂).symm
  calc (d₁ : ℝ) ^ (-(2 * ν * (n : ℝ))) * N2 ν n ^ (d₁ - 1) * Q ^ d₁ *
        ((d₂ : ℝ) ^ (-(2 * ν * (n : ℝ))) * N2 ν n ^ (d₂ - 1) * Q ^ d₂)
      = ((d₁ : ℝ) ^ (-(2 * ν * (n : ℝ))) * (d₂ : ℝ) ^ (-(2 * ν * (n : ℝ)))) *
          (N2 ν n ^ (d₁ - 1) * N2 ν n ^ (d₂ - 1)) * (Q ^ d₁ * Q ^ d₂) := by ring
    _ = ((d₁ + d₂ : ℕ) : ℝ) ^ (-(2 * ν * (n : ℝ))) *
          ((((d₁ + d₂ : ℕ) : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ))) ^ (2 * ν * (n : ℝ))) *
          (N2 ν n ^ (d₁ - 1) * N2 ν n ^ (d₂ - 1)) * Q ^ (d₁ + d₂) := by rw [hrpow_id, hQ_exp]
    _ ≤ ((d₁ + d₂ : ℕ) : ℝ) ^ (-(2 * ν * (n : ℝ))) * N2 ν n *
          (N2 ν n ^ (d₁ - 1) * N2 ν n ^ (d₂ - 1)) * Q ^ (d₁ + d₂) := by
        have hN2_nn : 0 ≤ N2 ν n ^ (d₁ - 1) * N2 ν n ^ (d₂ - 1) :=
          mul_nonneg (pow_nonneg (N2_pos ν n).le _) (pow_nonneg (N2_pos ν n).le _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow (by positivity)) hN2_nn)
          (pow_nonneg hQ.le _)
    _ = ((d₁ + d₂ : ℕ) : ℝ) ^ (-(2 * ν * (n : ℝ))) * N2 ν n ^ (d₁ + d₂ - 1) * Q ^ (d₁ + d₂) := by
        rw [← hN2_exp]; ring

private lemma multiDeg_list_sum' {s : ℕ} (l : List (Fin s →₀ ℕ)) :
    multiDeg l.sum = (l.map multiDeg).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma list_prod_le_alphaBound {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {ν : ℝ} (hν : 0 < ν) {B : ℕ}
    (hIH : ∀ k : Fin s →₀ ℕ, k ≠ 0 → multiDeg k < B →
      sWeight q α k ^ n * deltaSeq L q lam α n k ≤
        alphaBound ν n (QWeight q α n) (multiDeg k))
    (l : List (Fin s →₀ ℕ)) (hne : l ≠ []) (hnz : ∀ x ∈ l, x ≠ 0)
    (hsum_lt : multiDeg l.sum < B) :
    (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod ≤
      alphaBound ν n (QWeight q α n) (multiDeg l.sum) := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero] at hsum_lt ⊢
      exact hIH a (hnz a List.mem_cons_self) hsum_lt
    | cons b t' =>
      have ha_ne : a ≠ 0 := hnz a List.mem_cons_self
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil b t'
      have ht_nz : ∀ x ∈ b :: t', x ≠ 0 := fun x hx => hnz x (List.mem_cons_of_mem a hx)
      have ha_pos : 1 ≤ multiDeg a := multiDeg_pos_iff.mpr ha_ne
      have ht_pos : 1 ≤ multiDeg (b :: t').sum := by
        rw [List.sum_cons, multiDeg_add]
        have := multiDeg_pos_iff.mpr (ht_nz b List.mem_cons_self)
        omega
      have hdeg_split : multiDeg (a :: b :: t').sum = multiDeg a + multiDeg (b :: t').sum := by
        rw [List.sum_cons, multiDeg_add]
      have ha_lt : multiDeg a < B := by omega
      have ht_lt : multiDeg (b :: t').sum < B := by omega
      have h1 := hIH a ha_ne ha_lt
      have h2 := ih ht_ne ht_nz ht_lt
      have hnn1 : 0 ≤ sWeight q α a ^ n * deltaSeq L q lam α n a :=
        mul_nonneg (pow_nonneg (sWeight_pos q α a).le n) (deltaSeq_nonneg L q lam α n a)
      have hnn2 : 0 ≤ ((b :: t').map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod :=
        List.prod_nonneg fun y hy => by
          rw [List.mem_map] at hy; obtain ⟨x, _, rfl⟩ := hy
          exact mul_nonneg (pow_nonneg (sWeight_pos q α x).le n) (deltaSeq_nonneg L q lam α n x)
      rw [List.map_cons, List.prod_cons, hdeg_split]
      exact (mul_le_mul h1 h2 hnn2 (alphaBound_pos n (QWeight_pos q α n) ha_pos).le).trans
        (alphaBound_mul_le hν n (QWeight_pos q α n) ha_pos ht_pos)

private lemma exists_heavy_chain {s : ℕ} (L : Polynomial ℂ) (q lam : ℂ) (α : Fin s → ℂ) (n : ℕ)
    {M : ℕ} (hM2 : 2 ≤ M) :
    ∀ u : Fin s →₀ ℕ, M < 2 * multiDeg u →
      ∃ (r : ℕ) (ms : Fin (r + 1) → (Fin s →₀ ℕ)) (rest : Fin r → List (Fin s →₀ ℕ))
        (finalList : List (Fin s →₀ ℕ)),
        ms 0 = u ∧
        IsStrictChain ms ∧
        M < 2 * multiDeg (ms (Fin.last r)) ∧
        (∀ p : Fin r, rest p ≠ [] ∧ (∀ x ∈ rest p, x ≠ 0) ∧
          (rest p).sum = ms p.castSucc - ms p.succ) ∧
        2 ≤ finalList.length ∧ (∀ x ∈ finalList, x ≠ 0) ∧
        finalList.sum = ms (Fin.last r) ∧ (∀ x ∈ finalList, 2 * multiDeg x ≤ M) ∧
        sWeight q α u ^ n * deltaSeq L q lam α n u =
          (∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i)) *
          (∏ p : Fin r, ((rest p).map fun x =>
            sWeight q α x ^ n * deltaSeq L q lam α n x).prod) *
          (finalList.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod := by
  intro u
  induction hdeg : multiDeg u using Nat.strong_induction_on generalizing u with
  | _ d ih =>
    intro hu_heavy
    have hu2 : 2 ≤ multiDeg u := by omega
    have hu_ne : u ≠ 0 := multiDeg_pos_iff.mp (by omega)
    obtain ⟨l, hlen, hnz, hlt_u, hsum_u, hmu_eq⟩ := exists_decomp_muSeq L q lam α n hu2
    have hdelta_eq : sWeight q α u ^ n * deltaSeq L q lam α n u =
        (sWeight q α u ^ n * epsL L q lam α u) *
          (l.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod := by
      rw [deltaSeq_eq_eps_mul_mu L q lam α n hu2, hmu_eq, mul_assoc]
    by_cases hheavy : ∃ g ∈ l, M < 2 * multiDeg g
    · obtain ⟨g, hg_mem, hg_heavy⟩ := hheavy
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hg_mem
      let rest0 : List (Fin s →₀ ℕ) := l₁ ++ l₂
      have hrest0_ne : rest0 ≠ [] := fun h0 => by
        have hlen0 := congr_arg List.length h0
        simp only [rest0, List.length_append, List.length_nil] at hlen0
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hrest0_nz : ∀ x ∈ rest0, x ≠ 0 := fun x hx => by
        apply hnz x
        rcases List.mem_append.mp hx with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem g h2)
      have hg_lt_u : g < u := hlt_u g (List.mem_append_right _ List.mem_cons_self)
      have hrest0_sum : rest0.sum = u - g := by
        have h1 : g + rest0.sum = u := by
          dsimp only [rest0]
          rw [List.sum_append, ← hsum_u, List.sum_append, List.sum_cons]
          abel
        rw [← h1, add_tsub_cancel_left]
      have hprod_split :
          ((l₁ ++ g :: l₂).map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod =
            (sWeight q α g ^ n * deltaSeq L q lam α n g) *
              (rest0.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod := by
        simp only [rest0, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        ring
      obtain ⟨r', ms', rest', finalList, hms'0, hms'_chain, hms'_last, hrest', hfl_len, hfl_nz,
        hfl_sum, hfl_le, hprod'⟩ :=
        ih (multiDeg g) (hdeg ▸ multiDeg_lt_of_lt hg_lt_u) g rfl hg_heavy
      have hms'_c := (isStrictChain_iff ms').mp hms'_chain
      let msNew : Fin (r' + 2) → (Fin s →₀ ℕ) := Fin.cons u ms'
      let restNew : Fin (r' + 1) → List (Fin s →₀ ℕ) := Fin.cons rest0 rest'
      refine ⟨r' + 1, msNew, restNew, finalList, rfl, ?_, ?_, ?_,
        hfl_len, hfl_nz, ?_, hfl_le, ?_⟩
      · rw [isStrictChain_iff]
        refine ⟨Fin.cases hu_ne hms'_c.1, Fin.cases ?_ ?_⟩
        · simpa [msNew, hms'0] using hg_lt_u
        · intro j
          simpa [msNew] using hms'_c.2 j
      · simpa [msNew, Fin.succ_last] using hms'_last
      · refine Fin.cases ⟨hrest0_ne, hrest0_nz, ?_⟩ ?_
        · simpa [msNew, restNew, hms'0] using hrest0_sum
        · intro j
          simpa [msNew, restNew] using hrest' j
      · simpa [msNew, Fin.succ_last] using hfl_sum
      · have h1 : ∏ i : Fin (r' + 2),
            sWeight q α (msNew i) ^ n * epsL L q lam α (msNew i) =
            (sWeight q α u ^ n * epsL L q lam α u) *
              ∏ i : Fin (r' + 1), sWeight q α (ms' i) ^ n * epsL L q lam α (ms' i) := by
          rw [Fin.prod_univ_succ]; simp [msNew]
        have h2 : ∏ p : Fin (r' + 1), ((restNew p).map fun x =>
            sWeight q α x ^ n * deltaSeq L q lam α n x).prod =
            (rest0.map fun x => sWeight q α x ^ n * deltaSeq L q lam α n x).prod *
              ∏ p : Fin r', ((rest' p).map fun x =>
                sWeight q α x ^ n * deltaSeq L q lam α n x).prod := by
          rw [Fin.prod_univ_succ]; simp [restNew]
        rw [hdelta_eq, hprod_split, hprod', h1, h2]
        ring
    · push Not at hheavy
      refine ⟨0, fun _ => u, Fin.elim0, l, rfl,
        (isStrictChain_iff _).mpr ⟨fun _ => hu_ne, fun i => i.elim0⟩,
        by simpa [hdeg] using hu_heavy, fun p => p.elim0, hlen, hnz, hsum_u, hheavy, ?_⟩
      rw [hdelta_eq, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]

private lemma chain_le_head {s r : ℕ} {ms : Fin (r + 1) → (Fin s →₀ ℕ)}
    (hms : IsStrictChain ms) (i : Fin (r + 1)) : ms i ≤ ms 0 := by
  have hstep := ((isStrictChain_iff ms).mp hms).2
  induction i using Fin.induction with
  | zero => exact le_rfl
  | succ j ih => exact (le_of_lt (hstep j)).trans ih

private lemma finset_prod_rpow {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (a : ℝ) :
    (∏ i ∈ S, f i) ^ a = ∏ i ∈ S, f i ^ a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      Real.mul_rpow (hf x (Finset.mem_insert_self x s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_chain_gaps {s r : ℕ} {ms : Fin (r + 1) → (Fin s →₀ ℕ)}
    (hms : IsStrictChain ms) :
    (∑ p : Fin r, (multiDeg (ms p.castSucc) - multiDeg (ms p.succ))) +
      multiDeg (ms (Fin.last r)) = multiDeg (ms 0) := by
  induction r with
  | zero => simp
  | succ r' ih =>
    have hms' := (isStrictChain_iff ms).mp hms
    have htail : IsStrictChain (fun i : Fin (r' + 1) => ms i.succ) :=
      (isStrictChain_iff _).mpr ⟨fun i => hms'.1 i.succ, fun i => hms'.2 i.succ⟩
    have hih := ih htail
    have h01 : multiDeg (ms 1) < multiDeg (ms 0) := multiDeg_lt_of_lt (hms'.2 0)
    rw [Fin.sum_univ_succ, add_assoc]
    change (multiDeg (ms 0) - multiDeg (ms 1)) +
      ((∑ p : Fin r', (multiDeg (ms p.succ.castSucc) - multiDeg (ms p.succ.succ))) +
        multiDeg (ms (Fin.last (r' + 1)))) = multiDeg (ms 0)
    have hlast : ms (Fin.last (r' + 1)) = (fun i : Fin (r' + 1) => ms i.succ) (Fin.last r') := rfl
    have hcast : ∀ p : Fin r', ms p.succ.castSucc = ms p.castSucc.succ := fun p => rfl
    simp_rw [hcast]
    rw [hlast, hih]
    change multiDeg (ms 0) - multiDeg (ms 1) + multiDeg (ms 1) = multiDeg (ms 0)
    omega

private lemma sum_sub_one_eq {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, 1 ≤ f i) :
    ∑ i ∈ S, (f i - 1) = (∑ i ∈ S, f i) - S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    have ha1 := hf a (Finset.mem_insert_self a t)
    have ht_le : t.card ≤ ∑ i ∈ t, f i := by
      calc t.card = ∑ _i ∈ t, 1 := by simp
        _ ≤ ∑ i ∈ t, f i := Finset.sum_le_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    omega

/-- Lemma 5: the main small-divisor estimate for $s_{\bf m}^n \delta_{\bf m}$. -/
theorem lemma_l3 {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ} {n : ℕ} {ν : ℝ}
    (hce : HasChainEstimate L q lam α n ν) :
    ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      sWeight q α m ^ n * deltaSeq L q lam α n m ≤
        (multiDeg m : ℝ) ^ (-(2 * ν * (n : ℝ))) *
          (N2 ν n) ^ (multiDeg m - 1) * (QWeight q α n) ^ (multiDeg m) := by
  have ⟨hν, _hL_ne, hchain⟩ := (hasChainEstimate_iff L q lam α n ν).mp hce
  let Q := QWeight q α n
  have hQ_pos : 0 < Q := QWeight_pos q α n
  have hN2_pos : 0 < N2 ν n := N2_pos ν n
  intro m
  induction hdeg : multiDeg m using Nat.strong_induction_on generalizing m with
  | _ M ih =>
    intro hm
    change sWeight q α m ^ n * deltaSeq L q lam α n m ≤ alphaBound ν n Q M
    by_cases hm1 : M = 1
    · have hm1' : multiDeg m = 1 := hdeg.trans hm1
      rw [deltaSeq_deg_one L q lam α n hm1', mul_one]
      unfold alphaBound
      rw [hm1, Nat.cast_one, Real.one_rpow, Nat.sub_self, pow_zero, pow_one, one_mul, one_mul]
      exact sWeight_pow_le_QWeight_of_deg_one q α n hm1'
    · have hM2 : 2 ≤ M := by have := multiDeg_pos_iff.mpr hm; omega
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hIH : ∀ k : Fin s →₀ ℕ, k ≠ 0 → multiDeg k < M →
          sWeight q α k ^ n * deltaSeq L q lam α n k ≤ alphaBound ν n Q (multiDeg k) :=
        fun k hk hlt => ih (multiDeg k) hlt k rfl hk
      obtain ⟨r, ms, rest, finalList, hms0, hms_chain, hms_last_heavy, hrest, hfl_len, hfl_nz,
        hfl_sum, hfl_le, hdecomp⟩ :=
        exists_heavy_chain L q lam α n hM2 m (by omega)
      have hms_c := (isStrictChain_iff ms).mp hms_chain
      set τ : ℕ := finalList.length
      let dx : Fin r → ℕ := fun p => multiDeg (ms p.castSucc) - multiDeg (ms p.succ)
      let dy : Fin τ → ℕ := fun i => multiDeg (finalList[i])
      let x : Fin r → ℝ := fun p => (dx p : ℝ)
      let y : Fin τ → ℝ := fun i => (dy i : ℝ)
      have hdx_ge1 : ∀ p : Fin r, 1 ≤ dx p := fun p => by
        have hlt := multiDeg_lt_of_lt (hms_c.2 p)
        dsimp only [dx]; omega
      have hdy_ge1 : ∀ i : Fin τ, 1 ≤ dy i := fun i =>
        multiDeg_pos_iff.mpr (hfl_nz (finalList[i]) (List.getElem_mem i.isLt))
      have hx_ge1 : ∀ p : Fin r, 1 ≤ x p := fun p => by
        dsimp only [x]; exact_mod_cast hdx_ge1 p
      have hy_ge1 : ∀ i : Fin τ, 1 ≤ y i := fun i => by
        dsimp only [y]; exact_mod_cast hdy_ge1 i
      have hsum_dy : ∑ i : Fin τ, dy i = multiDeg (ms (Fin.last r)) := by
        rw [← hfl_sum, multiDeg_list_sum', ← List.sum_ofFn]
        congr 1
        apply List.ext_getElem (by simp [τ])
        intro i h1 h2
        simp [dy]
      have hsum_nat : (∑ p : Fin r, dx p) + (∑ i : Fin τ, dy i) = M := by
        rw [hsum_dy, ← hdeg, ← hms0]
        exact sum_chain_gaps hms_chain
      have hsum_real : (∑ p : Fin r, x p) + (∑ i : Fin τ, y i) = (M : ℝ) := by
        have := congr_arg (Nat.cast (R := ℝ)) hsum_nat
        simpa only [x, y, Nat.cast_add, Nat.cast_sum] using this
      have hSy_gt : (M : ℝ) / 2 < ∑ i : Fin τ, y i := by
        have h1 : (M : ℝ) < 2 * (multiDeg (ms (Fin.last r)) : ℝ) := by
          exact_mod_cast hms_last_heavy
        have h2 : ∑ i : Fin τ, y i = (multiDeg (ms (Fin.last r)) : ℝ) := by
          rw [← hsum_dy, Nat.cast_sum]
        linarith
      have hy_le : ∀ i : Fin τ, y i ≤ (M : ℝ) / 2 := fun i => by
        have h1 : 2 * dy i ≤ M := hfl_le (finalList[i]) (List.getElem_mem i.isLt)
        have h2 : 2 * y i ≤ (M : ℝ) := by dsimp only [y]; exact_mod_cast h1
        linarith
      have hsiegel : (M : ℝ) ^ 3 / (8 : ℝ) ^ (r + τ - 1) ≤
          (∏ i : Fin τ, y i ^ 2) * (∏ p : Fin r, x p) :=
        siegel_lemma1 hfl_len hx_ge1 hy_ge1 hsum_real hSy_gt hy_le
      have hchain_est :
          ∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i) ≤
            (N1 ν) ^ (n * (r + 1)) * (M : ℝ) ^ (ν * (n : ℝ)) *
              (∏ p : Fin r, x p) ^ (ν * (n : ℝ)) := by
        have hc := hchain r ms hms_chain
        rw [hms0, hdeg] at hc
        refine hc.trans_eq ?_
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (r + 1) n,
          ← Real.rpow_natCast ((M : ℝ) ^ ν) n, ← Real.rpow_mul hM_pos.le,
          ← finset_prod_rpow Finset.univ x (fun p _ => zero_le_one.trans (hx_ge1 p)),
          ← Real.rpow_natCast ((∏ p : Fin r, x p) ^ ν) n,
          ← Real.rpow_mul (Finset.prod_nonneg fun p _ => zero_le_one.trans (hx_ge1 p))]
      have hrest_est :
          ∏ p : Fin r, ((rest p).map fun z =>
              sWeight q α z ^ n * deltaSeq L q lam α n z).prod ≤
            (∏ p : Fin r, x p) ^ (-(2 * ν * (n : ℝ))) *
              (N2 ν n) ^ ((∑ p : Fin r, dx p) - r) * Q ^ (∑ p : Fin r, dx p) := by
        have hpt : ∀ p : Fin r,
            ((rest p).map fun z => sWeight q α z ^ n * deltaSeq L q lam α n z).prod ≤
              alphaBound ν n Q (dx p) := fun p => by
          obtain ⟨hr_ne, hr_nz, hr_sum⟩ := hrest p
          have hdeg_eq : multiDeg (rest p).sum = dx p := by
            rw [hr_sum, multiDeg_sub (le_of_lt (hms_c.2 p))]
          have hlt_M : multiDeg (rest p).sum < M := by
            have hle_m : multiDeg (ms p.castSucc) ≤ M := by
              have hle := chain_le_head hms_chain p.castSucc
              have hdeg_le : multiDeg (ms p.castSucc) ≤ multiDeg (ms 0) := by
                rw [multiDeg_eq_sum, multiDeg_eq_sum]
                exact Finset.sum_le_sum fun i _ => hle i
              rw [hms0, hdeg] at hdeg_le; exact hdeg_le
            have hpos_s : 0 < multiDeg (ms p.succ) := multiDeg_pos_iff.mpr (hms_c.1 p.succ)
            have hlt_s := multiDeg_lt_of_lt (hms_c.2 p)
            rw [hdeg_eq]; dsimp only [dx]; omega
          rw [← hdeg_eq]
          exact list_prod_le_alphaBound hν hIH (rest p) hr_ne hr_nz hlt_M
        have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin r)))
          (fun p _ => List.prod_nonneg fun z hz => by
            rw [List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz
            exact mul_nonneg (pow_nonneg (sWeight_pos q α w).le n) (deltaSeq_nonneg L q lam α n w))
          (fun p _ => hpt p)
        refine hprod.trans_eq ?_
        simp only [alphaBound, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [← finset_prod_rpow Finset.univ x (fun p _ => zero_le_one.trans (hx_ge1 p)),
          sum_sub_one_eq Finset.univ dx (fun p _ => hdx_ge1 p),
          Finset.card_univ, Fintype.card_fin]
      have hfinal_est :
          (finalList.map fun z => sWeight q α z ^ n * deltaSeq L q lam α n z).prod ≤
            (∏ i : Fin τ, y i) ^ (-(2 * ν * (n : ℝ))) *
              (N2 ν n) ^ ((∑ i : Fin τ, dy i) - τ) * Q ^ (∑ i : Fin τ, dy i) := by
        have hlist_eq : (finalList.map fun z =>
            sWeight q α z ^ n * deltaSeq L q lam α n z).prod =
            ∏ i : Fin τ, sWeight q α (finalList[i]) ^ n * deltaSeq L q lam α n (finalList[i]) := by
          rw [← List.prod_ofFn]
          congr 1
          apply List.ext_getElem (by simp [τ])
          intro i h1 h2
          simp
        rw [hlist_eq]
        have hpt : ∀ i : Fin τ,
            sWeight q α (finalList[i]) ^ n * deltaSeq L q lam α n (finalList[i]) ≤
              alphaBound ν n Q (dy i) := fun i => by
          have hmem := List.getElem_mem i.isLt
          have hle_i : 2 * multiDeg (finalList[i]) ≤ M := hfl_le (finalList[i]) hmem
          have hlt : multiDeg (finalList[i]) < M := by omega
          exact hIH (finalList[i]) (hfl_nz _ hmem) hlt
        have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin τ)))
          (fun i _ => mul_nonneg (pow_nonneg (sWeight_pos q α _).le n)
            (deltaSeq_nonneg L q lam α n _))
          (fun i _ => hpt i)
        refine hprod.trans_eq ?_
        simp only [alphaBound, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [← finset_prod_rpow Finset.univ y (fun i _ => zero_le_one.trans (hy_ge1 i)),
          sum_sub_one_eq Finset.univ dy (fun i _ => hdy_ge1 i),
          Finset.card_univ, Fintype.card_fin]
      have hnn_chain : 0 ≤ ∏ i : Fin (r + 1),
          sWeight q α (ms i) ^ n * epsL L q lam α (ms i) :=
        Finset.prod_nonneg fun i _ =>
          mul_nonneg (pow_nonneg (sWeight_pos q α _).le n) (by rw [epsL_def]; positivity)
      have hnn_rest : 0 ≤ ∏ p : Fin r, ((rest p).map fun z =>
          sWeight q α z ^ n * deltaSeq L q lam α n z).prod :=
        Finset.prod_nonneg fun p _ => List.prod_nonneg fun z hz => by
          rw [List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz
          exact mul_nonneg (pow_nonneg (sWeight_pos q α w).le n) (deltaSeq_nonneg L q lam α n w)
      have hnn_final : 0 ≤ (finalList.map fun z =>
          sWeight q α z ^ n * deltaSeq L q lam α n z).prod :=
        List.prod_nonneg fun z hz => by
          rw [List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz
          exact mul_nonneg (pow_nonneg (sWeight_pos q α w).le n) (deltaSeq_nonneg L q lam α n w)
      have hPx_pos : 0 < ∏ p : Fin r, x p :=
        Finset.prod_pos fun p _ => lt_of_lt_of_le zero_lt_one (hx_ge1 p)
      have hPy_pos : 0 < ∏ i : Fin τ, y i :=
        Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (hy_ge1 i)
      have hP_pos : 0 < (∏ i : Fin τ, y i ^ 2) * (∏ p : Fin r, x p) :=
        mul_pos
          (Finset.prod_pos fun i _ => pow_pos (lt_of_lt_of_le zero_lt_one (hy_ge1 i)) 2) hPx_pos
      have hP_rpow : (∏ p : Fin r, x p) ^ (ν * (n : ℝ)) *
          (∏ p : Fin r, x p) ^ (-(2 * ν * (n : ℝ))) *
          (∏ i : Fin τ, y i) ^ (-(2 * ν * (n : ℝ))) =
          ((∏ i : Fin τ, y i ^ 2) * (∏ p : Fin r, x p)) ^ (-(ν * (n : ℝ))) := by
        rw [← Real.rpow_add hPx_pos, show ν * (n : ℝ) + -(2 * ν * (n : ℝ)) = -(ν * (n : ℝ)) by ring,
          show (∏ i : Fin τ, y i) ^ (-(2 * ν * (n : ℝ))) =
            ((∏ i : Fin τ, y i) ^ (2 : ℕ)) ^ (-(ν * (n : ℝ))) by
              rw [← Real.rpow_natCast (∏ i : Fin τ, y i) 2, ← Real.rpow_mul hPy_pos.le]
              congr 1; push_cast; ring,
          ← Finset.prod_pow,
          Real.mul_rpow (Finset.prod_nonneg fun i _ => sq_nonneg (y i)) hPx_pos.le, mul_comm]
      have hP_bound : ((∏ i : Fin τ, y i ^ 2) * (∏ p : Fin r, x p)) ^ (-(ν * (n : ℝ))) ≤
          (M : ℝ) ^ (-(3 * ν * (n : ℝ))) * ((8 : ℝ) ^ (ν * (n : ℝ))) ^ (r + τ - 1) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hsiegel
          (show -(ν * (n : ℝ)) ≤ 0 by nlinarith [Nat.cast_nonneg (α := ℝ) n])
        refine h1.trans_eq ?_
        rw [Real.div_rpow (pow_nonneg hM_pos.le 3) (by positivity),
          ← Real.rpow_natCast (M : ℝ) 3, ← Real.rpow_mul hM_pos.le,
          ← Real.rpow_natCast (8 : ℝ) (r + τ - 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
          mul_neg ((r + τ - 1 : ℕ) : ℝ) (ν * (n : ℝ)),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8), div_inv_eq_mul,
          ← Real.rpow_natCast ((8 : ℝ) ^ (ν * (n : ℝ))) (r + τ - 1),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8)]
        congr 2 <;> push_cast <;> ring
      have hM_comb : (M : ℝ) ^ (ν * (n : ℝ)) * (M : ℝ) ^ (-(3 * ν * (n : ℝ))) =
          (M : ℝ) ^ (-(2 * ν * (n : ℝ))) := by
        rw [← Real.rpow_add hM_pos]; congr 1; ring
      have hsum_r_le : r ≤ ∑ p : Fin r, dx p := by
        calc r = ∑ _p : Fin r, 1 := by simp
          _ ≤ ∑ p : Fin r, dx p := Finset.sum_le_sum fun p _ => hdx_ge1 p
      have hsum_τ_le : τ ≤ ∑ i : Fin τ, dy i := by
        calc τ = ∑ _i : Fin τ, 1 := by simp
          _ ≤ ∑ i : Fin τ, dy i := Finset.sum_le_sum fun i _ => hdy_ge1 i
      have hN1_le : (N1 ν) ^ (n * (r + 1)) ≤ ((N1 ν) ^ n) ^ (r + τ - 1) := by
        rw [pow_mul]
        have hN1_ge1 : 1 ≤ (N1 ν) ^ n :=
          one_le_pow₀ (by rw [N1_def]; exact Real.one_le_rpow (by norm_num) (by linarith))
        exact pow_le_pow_right₀ hN1_ge1 (by omega)
      have hN2_comb : ((N1 ν) ^ n) ^ (r + τ - 1) * ((8 : ℝ) ^ (ν * (n : ℝ))) ^ (r + τ - 1) *
          ((N2 ν n) ^ ((∑ p : Fin r, dx p) - r) * (N2 ν n) ^ ((∑ i : Fin τ, dy i) - τ)) =
          (N2 ν n) ^ (M - 1) := by
        rw [← mul_pow, mul_comm ((N1 ν) ^ n), ← N2_def, ← pow_add, ← pow_add]
        congr 1; omega
      have hQ_comb : Q ^ (∑ p : Fin r, dx p) * Q ^ (∑ i : Fin τ, dy i) = Q ^ M := by
        rw [← pow_add, hsum_nat]
      rw [hdecomp]
      calc (∏ i : Fin (r + 1), sWeight q α (ms i) ^ n * epsL L q lam α (ms i)) *
            (∏ p : Fin r, ((rest p).map fun z =>
              sWeight q α z ^ n * deltaSeq L q lam α n z).prod) *
            (finalList.map fun z => sWeight q α z ^ n * deltaSeq L q lam α n z).prod
          ≤ ((N1 ν) ^ (n * (r + 1)) * (M : ℝ) ^ (ν * (n : ℝ)) *
              (∏ p : Fin r, x p) ^ (ν * (n : ℝ))) *
            ((∏ p : Fin r, x p) ^ (-(2 * ν * (n : ℝ))) *
              (N2 ν n) ^ ((∑ p : Fin r, dx p) - r) * Q ^ (∑ p : Fin r, dx p)) *
            ((∏ i : Fin τ, y i) ^ (-(2 * ν * (n : ℝ))) *
              (N2 ν n) ^ ((∑ i : Fin τ, dy i) - τ) * Q ^ (∑ i : Fin τ, dy i)) :=
            mul_le_mul (mul_le_mul hchain_est hrest_est hnn_rest (by
              have hN1_pos : 0 < N1 ν := by rw [N1_def]; positivity
              positivity)) hfinal_est hnn_final (by
              have hN1_pos : 0 < N1 ν := by rw [N1_def]; positivity
              positivity)
        _ = (N1 ν) ^ (n * (r + 1)) *
            ((N2 ν n) ^ ((∑ p : Fin r, dx p) - r) * (N2 ν n) ^ ((∑ i : Fin τ, dy i) - τ)) *
            (Q ^ (∑ p : Fin r, dx p) * Q ^ (∑ i : Fin τ, dy i)) *
            (M : ℝ) ^ (ν * (n : ℝ)) *
            ((∏ p : Fin r, x p) ^ (ν * (n : ℝ)) * (∏ p : Fin r, x p) ^ (-(2 * ν * (n : ℝ))) *
              (∏ i : Fin τ, y i) ^ (-(2 * ν * (n : ℝ)))) := by ring
        _ = (N1 ν) ^ (n * (r + 1)) *
            ((N2 ν n) ^ ((∑ p : Fin r, dx p) - r) * (N2 ν n) ^ ((∑ i : Fin τ, dy i) - τ)) *
            Q ^ M * (M : ℝ) ^ (ν * (n : ℝ)) *
            ((∏ i : Fin τ, y i ^ 2) * (∏ p : Fin r, x p)) ^ (-(ν * (n : ℝ))) := by
            rw [hP_rpow, hQ_comb]
        _ ≤ (N1 ν) ^ (n * (r + 1)) *
            ((N2 ν n) ^ ((∑ p : Fin r, dx p) - r) * (N2 ν n) ^ ((∑ i : Fin τ, dy i) - τ)) *
            Q ^ M * (M : ℝ) ^ (ν * (n : ℝ)) *
            ((M : ℝ) ^ (-(3 * ν * (n : ℝ))) * ((8 : ℝ) ^ (ν * (n : ℝ))) ^ (r + τ - 1)) := by
            have hN1_pos : 0 < N1 ν := by rw [N1_def]; positivity
            exact mul_le_mul_of_nonneg_left hP_bound (by positivity)
        _ = ((M : ℝ) ^ (ν * (n : ℝ)) * (M : ℝ) ^ (-(3 * ν * (n : ℝ)))) *
            ((N1 ν) ^ (n * (r + 1)) * ((8 : ℝ) ^ (ν * (n : ℝ))) ^ (r + τ - 1) *
              ((N2 ν n) ^ ((∑ p : Fin r, dx p) - r) * (N2 ν n) ^ ((∑ i : Fin τ, dy i) - τ))) *
            Q ^ M := by ring
        _ ≤ (M : ℝ) ^ (-(2 * ν * (n : ℝ))) *
            (((N1 ν) ^ n) ^ (r + τ - 1) * ((8 : ℝ) ^ (ν * (n : ℝ))) ^ (r + τ - 1) *
              ((N2 ν n) ^ ((∑ p : Fin r, dx p) - r) * (N2 ν n) ^ ((∑ i : Fin τ, dy i) - τ))) *
            Q ^ M := by
            rw [hM_comb]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hN1_le (by positivity)) (by positivity))
                (by positivity))
              (pow_nonneg hQ_pos.le M)
        _ = alphaBound ν n Q M := by rw [hN2_comb]; rfl

/-! ### Part 3: Exponential Bounds, Polydisc Convergence, and Sector Convergence -/

/-- Exponential growth bound on the small-divisor sequence $\delta_{\bf m}$. -/
theorem deltaSeq_exp_bound {s : ℕ} {L : Polynomial ℂ} {q lam : ℂ} {α : Fin s → ℂ}
    {n : ℕ} {ν : ℝ} (hce : HasChainEstimate L q lam α n ν) :
    ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      deltaSeq L q lam α n m ≤ (N2 ν n * QWeight q α n) ^ multiDeg m := by
  have hν : 0 < ν := ((hasChainEstimate_iff L q lam α n ν).mp hce).1
  intro m hm
  have h1 : deltaSeq L q lam α n m ≤ sWeight q α m ^ n * deltaSeq L q lam α n m :=
    le_mul_of_one_le_left (deltaSeq_nonneg L q lam α n m) (one_le_pow₀ (one_le_sWeight q α m))
  have h2 := lemma_l3 hce m hm
  have hm_ge1 : (1 : ℝ) ≤ (multiDeg m : ℝ) := by exact_mod_cast multiDeg_pos_iff.mpr hm
  have hrpow_le1 : (multiDeg m : ℝ) ^ (-(2 * ν * (n : ℝ))) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hm_ge1
      (show -(2 * ν * (n : ℝ)) ≤ 0 by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hN2_le : (N2 ν n) ^ (multiDeg m - 1) ≤ (N2 ν n) ^ multiDeg m :=
    pow_le_pow_right₀ (one_le_N2 hν.le n) (Nat.sub_le _ _)
  calc deltaSeq L q lam α n m
      ≤ (multiDeg m : ℝ) ^ (-(2 * ν * (n : ℝ))) *
          (N2 ν n) ^ (multiDeg m - 1) * (QWeight q α n) ^ multiDeg m := h1.trans h2
    _ ≤ 1 * (N2 ν n) ^ multiDeg m * (QWeight q α n) ^ multiDeg m :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hrpow_le1 hN2_le (pow_nonneg (N2_pos ν n).le _) zero_le_one)
          (pow_nonneg (QWeight_pos q α n).le _)
    _ = (N2 ν n * QWeight q α n) ^ multiDeg m := by rw [one_mul, mul_pow]

/-- Exponential growth bound on the coefficients of the formal reduced solution $\tilde{\psi}$. -/
theorem reducedSolution_exp_bound {s n : ℕ} {L : Polynomial ℂ} {q lam : ℂ}
    {α : Fin s → ℂ} {M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ}
    {ψ : MvPowerSeries (Fin s) ℂ} {ν : ℝ}
    (hM : IsAdmissibleReducedPoly M)
    (hψ : IsReducedSolution L q lam α M ψ)
    (hce : HasChainEstimate L q lam α n ν) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      ‖MvPowerSeries.coeff m ψ‖ ≤ B ^ multiDeg m := by
  have hL_ne := ((hasChainEstimate_iff L q lam α n ν).mp hce).2.1
  let E : ℝ := ∑ i : Fin s, epsL L q lam α (Finsupp.single i 1)
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ => by rw [epsL_def]; positivity
  let nuTilde : ℝ := 1 / (1 + E)
  have hnu_pos : 0 < nuTilde := by positivity
  have hnu_le : nuTilde ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hnu_eps : ∀ m : Fin s →₀ ℕ, multiDeg m = 1 → nuTilde * epsL L q lam α m ≤ 1 := by
    intro m hm1
    obtain ⟨i, rfl⟩ := exists_single_of_multiDeg_eq_one hm1
    have hle : epsL L q lam α (Finsupp.single i 1) ≤ E :=
      Finset.single_le_sum (f := fun j : Fin s => epsL L q lam α (Finsupp.single j 1))
        (fun j _ => by rw [epsL_def]; positivity) (Finset.mem_univ i)
    rw [show nuTilde * epsL L q lam α (Finsupp.single i 1) =
      epsL L q lam α (Finsupp.single i 1) / (1 + E) by dsimp only [nuTilde]; ring]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hmaj := lemma_maj L q lam α M ψ hM hψ hL_ne hnu_pos hnu_le hnu_eps
  obtain ⟨K, hK_pos, hK⟩ := majorantSeries_exp_bound M hnu_pos hM
  refine ⟨N2 ν n * QWeight q α n * K, by
    have := N2_pos ν n; have := QWeight_pos q α n; positivity, fun m hm => ?_⟩
  calc ‖MvPowerSeries.coeff m ψ‖
      ≤ deltaSeq L q lam α n m * MvPowerSeries.coeff m (majorantSeries M nuTilde) := hmaj m hm
    _ ≤ (N2 ν n * QWeight q α n) ^ multiDeg m * K ^ multiDeg m :=
        mul_le_mul (deltaSeq_exp_bound hce m hm) (hK m hm)
          (majorantSeries_coeff_nonneg M hnu_pos m)
          (pow_nonneg (mul_nonneg (N2_pos ν n).le (QWeight_pos q α n).le) _)
    _ = (N2 ν n * QWeight q α n * K) ^ multiDeg m := (mul_pow _ _ _).symm

/-- Polydisc convergence of a multivariate formal power series: there exists $\rho > 0$ such
that the series converges absolutely on the closed polydisc $\{|z_i| \le \rho\}$. -/
def HasPolydiscConvergence {s : ℕ} (ψ : MvPowerSeries (Fin s) ℂ) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Fin s → ℂ, (∀ i, ‖z i‖ ≤ ρ) →
    Summable fun m : Fin s →₀ ℕ => ‖MvPowerSeries.coeff m ψ‖ * ∏ i : Fin s, ‖z i‖ ^ m i

theorem hasPolydiscConvergence_iff {s : ℕ} (ψ : MvPowerSeries (Fin s) ℂ) :
    HasPolydiscConvergence ψ ↔
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : Fin s → ℂ, (∀ i, ‖z i‖ ≤ ρ) →
        Summable fun m : Fin s →₀ ℕ => ‖MvPowerSeries.coeff m ψ‖ * ∏ i : Fin s, ‖z i‖ ^ m i := by
  rfl

private lemma summable_prod_pow_fin (s : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun f : Fin s → ℕ => ∏ i : Fin s, r ^ f i := by
  induction s with
  | zero => exact Summable.of_finite
  | succ s' ih =>
    have hgeom : Summable fun k : ℕ => r ^ k := summable_geometric_of_lt_one hr0 hr1
    have hprod : Summable fun p : ℕ × (Fin s' → ℕ) => r ^ p.1 * ∏ j : Fin s', r ^ p.2 j :=
      hgeom.mul_of_nonneg ih (fun _ => pow_nonneg hr0 _)
        (fun _ => Finset.prod_nonneg fun _ _ => pow_nonneg hr0 _)
    let e : (Fin (s' + 1) → ℕ) → ℕ × (Fin s' → ℕ) := fun f => (f 0, fun j => f j.succ)
    have he_inj : Function.Injective e := fun f g hfg => by
      funext i
      refine Fin.cases ?_ ?_ i
      · exact congr_arg Prod.fst hfg
      · intro j; exact congr_fun (congr_arg Prod.snd hfg) j
    have hcomp : (fun f : Fin (s' + 1) → ℕ => ∏ i : Fin (s' + 1), r ^ f i) =
        (fun p : ℕ × (Fin s' → ℕ) => r ^ p.1 * ∏ j : Fin s', r ^ p.2 j) ∘ e := by
      ext f
      simp only [Function.comp_apply, e, Fin.prod_univ_succ]
    rw [hcomp]
    exact hprod.comp_injective he_inj

private lemma summable_pow_multiDeg {s : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : Fin s →₀ ℕ => r ^ multiDeg m := by
  have heq : (fun m : Fin s →₀ ℕ => r ^ multiDeg m) =
      (fun f : Fin s → ℕ => ∏ i : Fin s, r ^ f i) ∘ (fun m : Fin s →₀ ℕ => (m : Fin s → ℕ)) := by
    ext m
    simp only [Function.comp_apply, multiDeg_eq_sum, Finset.prod_pow_eq_pow_sum]
  rw [heq]
  exact (summable_prod_pow_fin s hr0 hr1).comp_injective DFunLike.coe_injective

/-- Under an exponential coefficient bound `‖coeff m ψ‖ ≤ B ^ |m|`, the series
`∑ m, ‖coeff m ψ‖ * ρ ^ |m|` is summable for every `0 < ρ < B⁻¹`. -/
theorem summable_norm_coeff_mul_pow_of_exp_bound {s : ℕ} {ψ : MvPowerSeries (Fin s) ℂ}
    {B ρ : ℝ} (hB : 0 < B) (hρ0 : 0 < ρ) (hρ : ρ < B⁻¹)
    (hbound : ∀ m : Fin s →₀ ℕ, m ≠ 0 → ‖MvPowerSeries.coeff m ψ‖ ≤ B ^ multiDeg m) :
    Summable fun m : Fin s →₀ ℕ => ‖MvPowerSeries.coeff m ψ‖ * ρ ^ multiDeg m := by
  have hBr0 : 0 ≤ B * ρ := by positivity
  have hBr1 : B * ρ < 1 := by
    have := mul_lt_mul_of_pos_left hρ hB
    rwa [mul_inv_cancel₀ hB.ne'] at this
  let C : ℝ := max 1 ‖MvPowerSeries.coeff 0 ψ‖
  have hdom : Summable fun m : Fin s →₀ ℕ => C * (B * ρ) ^ multiDeg m :=
    (summable_pow_multiDeg hBr0 hBr1).mul_left C
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  by_cases hm : m = 0
  · subst hm
    simp only [multiDeg_zero, pow_zero, mul_one]
    exact le_max_right _ _
  · calc ‖MvPowerSeries.coeff m ψ‖ * ρ ^ multiDeg m
        ≤ B ^ multiDeg m * ρ ^ multiDeg m :=
          mul_le_mul_of_nonneg_right (hbound m hm) (pow_nonneg hρ0.le _)
      _ = 1 * (B * ρ) ^ multiDeg m := by rw [one_mul, mul_pow]
      _ ≤ C * (B * ρ) ^ multiDeg m :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hBr0 _)

/-- An exponential bound on the coefficients of $\tilde{\psi}$ implies polydisc convergence. -/
theorem hasPolydiscConvergence_of_exp_bound {s : ℕ} {ψ : MvPowerSeries (Fin s) ℂ}
    (hbound : ∃ B : ℝ, 0 < B ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      ‖MvPowerSeries.coeff m ψ‖ ≤ B ^ multiDeg m) :
    HasPolydiscConvergence ψ := by
  obtain ⟨B, hB, hbd⟩ := hbound
  let ρ : ℝ := (2 * B)⁻¹
  have hρ0 : 0 < ρ := by positivity
  have hρlt : ρ < B⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) hB]; linarith
  refine ⟨ρ, hρ0, fun z hz => ?_⟩
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (summable_norm_coeff_mul_pow_of_exp_bound hB hρ0 hρlt hbd)
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [multiDeg_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hz i) _

/-- Uniform holomorphic convergence of a generalized formal power series on every open sector
of opening `< 2π` at the origin (for a sufficiently small radius `δ > 0`). -/
def HasSectorConvergence (φ : HahnSeries ExpKey ℂ) : Prop :=
  ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → θ₂ - θ₁ < 2 * Real.pi →
    ∃ δ : ℝ, 0 < δ ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f (sector θ₁ θ₂ δ) ∧
      (∀ z ∈ sector θ₁ θ₂ δ,
        HasSum (fun e : φ.support => φ.coeff e * sectorPow θ₁ θ₂ (ofExpKey e) z) (f z)) ∧
      TendstoUniformlyOn
        (fun (F : Finset φ.support) (z : ℂ) =>
          ∑ e ∈ F, φ.coeff e * sectorPow θ₁ θ₂ (ofExpKey e) z)
        f Filter.atTop (sector θ₁ θ₂ δ)

theorem hasSectorConvergence_iff (φ : HahnSeries ExpKey ℂ) :
    HasSectorConvergence φ ↔
      ∀ θ₁ θ₂ : ℝ, θ₁ < θ₂ → θ₂ - θ₁ < 2 * Real.pi →
        ∃ δ : ℝ, 0 < δ ∧ ∃ f : ℂ → ℂ,
          DifferentiableOn ℂ f (sector θ₁ θ₂ δ) ∧
          (∀ z ∈ sector θ₁ θ₂ δ,
            HasSum (fun e : φ.support => φ.coeff e * sectorPow θ₁ θ₂ (ofExpKey e) z) (f z)) ∧
          TendstoUniformlyOn
            (fun (F : Finset φ.support) (z : ℂ) =>
              ∑ e ∈ F, φ.coeff e * sectorPow θ₁ θ₂ (ofExpKey e) z)
            f Filter.atTop (sector θ₁ θ₂ δ) := by rfl

private lemma finite_multiDot_re_le {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) (M : ℝ) :
    {m : Fin s →₀ ℕ | (multiDot m α).re ≤ M}.Finite := by
  cases s with
  | zero => exact Set.toFinite _
  | succ s' =>
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (s' + 1) => (α i).re
    have hc_pos : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hα i
    let N : ℕ := Nat.floor (max 0 (M / c)) + 1
    let S : Finset (Fin (s' + 1) →₀ ℕ) :=
      (Finset.range N).biUnion fun r =>
        Finset.finsuppAntidiag (Finset.univ : Finset (Fin (s' + 1))) r
    have hsub : {m : Fin (s' + 1) →₀ ℕ | (multiDot m α).re ≤ M} ⊆
        (S : Set (Fin (s' + 1) →₀ ℕ)) := by
      intro m hm
      simp only [Set.mem_ofPred_eq] at hm
      have hre : (multiDot m α).re = ∑ i : Fin (s' + 1), (m i : ℝ) * (α i).re := by
        rw [multiDot_eq_sum, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => by simp
      have hge : c * (multiDeg m : ℝ) ≤ (multiDot m α).re := by
        rw [hre, multiDeg_eq_sum, Nat.cast_sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          rw [mul_comm c]
          exact mul_le_mul_of_nonneg_left
            (Finset.inf'_le (f := fun j : Fin (s' + 1) => (α j).re) (Finset.mem_univ i))
            (Nat.cast_nonneg _)
      have hdeg_le : (multiDeg m : ℝ) ≤ max 0 (M / c) :=
        ((le_div_iff₀' hc_pos).mpr (hge.trans hm)).trans (le_max_right _ _)
      have hlt : multiDeg m < N := by
        have : (multiDeg m : ℝ) < (N : ℝ) := by
          have := Nat.lt_floor_add_one (max 0 (M / c))
          dsimp only [N]; push_cast; linarith
        exact_mod_cast this
      simp only [S, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
      exact ⟨multiDeg m, hlt, by rw [← multiDeg_eq_sum]⟩
    exact S.finite_toSet.subset hsub

/-- The finite fiber of multi-indices `m` with `multiDot m α = ofExpKey e`, assuming
`Re(α_i) > 0` for all `i`. -/
noncomputable def multiDotFiber {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) (e : ExpKey) :
    Finset (Fin s →₀ ℕ) :=
  have hfin : {m : Fin s →₀ ℕ | multiDot m α = ofExpKey e}.Finite :=
    (finite_multiDot_re_le α hα (ofExpKey e).re).subset fun m hm => by
      simp only [Set.mem_ofPred_eq] at hm ⊢
      rw [hm]
  hfin.toFinset

@[simp]
theorem mem_multiDotFiber {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (e : ExpKey) (m : Fin s →₀ ℕ) :
    m ∈ multiDotFiber α hα e ↔ multiDot m α = ofExpKey e := by
  simp [multiDotFiber]

private lemma evalMvPowerSeriesExp_finite_re_le {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ψ : MvPowerSeries (Fin s) ℂ) (M : ℝ) :
    {e : ExpKey | (∑ m ∈ multiDotFiber α hα e, MvPowerSeries.coeff m ψ) ≠ 0 ∧
      (ofLex e).1 ≤ M}.Finite := by
  have himg : ((fun m : Fin s →₀ ℕ => toExpKey (multiDot m α)) ''
      {m : Fin s →₀ ℕ | (multiDot m α).re ≤ M}).Finite :=
    (finite_multiDot_re_le α hα M).image _
  refine himg.subset fun e he => ?_
  have hne : (multiDotFiber α hα e).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact he.1 (by rw [hemp, Finset.sum_empty])
  obtain ⟨m, hm⟩ := hne
  have hdot : multiDot m α = ofExpKey e := (mem_multiDotFiber α hα e m).mp hm
  refine ⟨m, ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, hdot, ofExpKey_re]
    exact he.2
  · dsimp only
    rw [hdot, toExpKey_ofExpKey]

/-- Substitution $z_i \mapsto z^{\alpha_i}$ of a multivariate formal power series
$\tilde{\psi}(z_1, \dots, z_s)$ into a generalized formal power series in `HahnSeries ExpKey ℂ`,
assuming $\mathrm{Re}\,\alpha_i > 0$ for all $i$. -/
noncomputable def evalMvPowerSeriesExp {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ψ : MvPowerSeries (Fin s) ℂ) : HahnSeries ExpKey ℂ :=
  mkGFPS (fun z => ∑ m ∈ multiDotFiber α hα (toExpKey z), MvPowerSeries.coeff m ψ) (by
    intro M
    simpa [toExpKey_ofExpKey] using evalMvPowerSeriesExp_finite_re_le α hα ψ M)

theorem evalMvPowerSeriesExp_coeff {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ψ : MvPowerSeries (Fin s) ℂ) (e : ExpKey) :
    (evalMvPowerSeriesExp α hα ψ).coeff e =
      ∑ m ∈ multiDotFiber α hα e, MvPowerSeries.coeff m ψ := by
  simp [evalMvPowerSeriesExp]

theorem isGFPS_evalMvPowerSeriesExp {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ψ : MvPowerSeries (Fin s) ℂ) :
    IsGFPS (evalMvPowerSeriesExp α hα ψ) :=
  isGFPS_mkGFPS _ _

theorem evalMvPowerSeriesExp_coeff_zero {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (ψ : MvPowerSeries (Fin s) ℂ) :
    (evalMvPowerSeriesExp α hα ψ).coeff 0 = MvPowerSeries.constantCoeff ψ := by
  rw [evalMvPowerSeriesExp_coeff]
  have hfib : multiDotFiber α hα 0 = {0} := by
    ext m
    rw [mem_multiDotFiber, Finset.mem_singleton, ofExpKey_zero]
    constructor
    · intro hdot
      have hre : ∑ i : Fin s, (m i : ℝ) * (α i).re = 0 := by
        have := congr_arg Complex.re hdot
        rw [multiDot_eq_sum, Complex.re_sum, Complex.zero_re] at this
        simpa using this
      ext i
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (Nat.cast_nonneg _) (hα j).le).mp hre i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hzero with hmi | hα0
      · exact_mod_cast hmi
      · exact ((hα i).ne' hα0).elim
    · rintro rfl; simp
  rw [hfib, Finset.sum_singleton, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- When `constantCoeff ψ = 0`, every exponent in the support of `evalMvPowerSeriesExp α hα ψ`
has strictly positive real part. -/
theorem evalMvPowerSeriesExp_zero_coeff {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    {ψ : MvPowerSeries (Fin s) ℂ} (hψ0 : MvPowerSeries.constantCoeff ψ = 0)
    {e : ExpKey} (he : e ∈ (evalMvPowerSeriesExp α hα ψ).support) :
    0 < (ofExpKey e).re := by
  rw [HahnSeries.mem_support, evalMvPowerSeriesExp_coeff] at he
  obtain ⟨m, hm, hm_coeff⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have hm_ne : m ≠ 0 := fun h0 => hm_coeff (by
    rw [h0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hψ0])
  have hdot : multiDot m α = ofExpKey e := (mem_multiDotFiber α hα e m).mp hm
  rw [← hdot, multiDot_eq_sum, Complex.re_sum]
  have hex : ∃ i : Fin s, 0 < m i := by
    by_contra hall
    push Not at hall
    exact hm_ne (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (hall i))
  obtain ⟨i₀, hi₀⟩ := hex
  have hterm : 0 < ((m i₀ : ℂ) * α i₀).re := by
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr hi₀) (hα i₀)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun i : Fin s => ((m i : ℂ) * α i).re)
    (fun i _ => by
      simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (hα i).le)
    (Finset.mem_univ i₀))

private lemma norm_sectorPow_add_multiDot_le {s : ℕ} {θ₁ θ₂ δ ρ : ℝ} {lam : ℂ}
    {α : Fin s → ℂ} {m : Fin s →₀ ℕ} {z : ℂ}
    (hδ : 0 < δ)
    (hstep : ∀ i : Fin s, δ ^ (α i).re * Real.exp (max |θ₁| |θ₂| * |(α i).im|) ≤ ρ)
    (hre_pos : 0 < (lam + multiDot m α).re)
    (hz : z ∈ sector θ₁ θ₂ δ) :
    ‖sectorPow θ₁ θ₂ (lam + multiDot m α) z‖ ≤
      (δ ^ lam.re * Real.exp (max |θ₁| |θ₂| * |lam.im|)) * ρ ^ multiDeg m := by
  have h1 := norm_sectorPow_le hre_pos hz
  have hre_dot : (multiDot m α).re = ∑ i : Fin s, (m i : ℝ) * (α i).re := by
    rw [multiDot_eq_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  have him_dot : |(multiDot m α).im| ≤ ∑ i : Fin s, (m i : ℝ) * |(α i).im| := by
    rw [multiDot_eq_sum, Complex.im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    simp [abs_mul]
  have hM_nn : 0 ≤ max |θ₁| |θ₂| := le_trans (abs_nonneg θ₁) (le_max_left _ _)
  have him_add : |(lam + multiDot m α).im| ≤ |lam.im| + ∑ i : Fin s, (m i : ℝ) * |(α i).im| :=
    (abs_add_le lam.im (multiDot m α).im).trans (add_le_add le_rfl him_dot)
  have hexp_le : Real.exp (max |θ₁| |θ₂| * |(lam + multiDot m α).im|) ≤
      Real.exp (max |θ₁| |θ₂| * |lam.im|) *
        ∏ i : Fin s, Real.exp (max |θ₁| |θ₂| * |(α i).im|) ^ m i := by
    calc Real.exp (max |θ₁| |θ₂| * |(lam + multiDot m α).im|)
        ≤ Real.exp (max |θ₁| |θ₂| * |lam.im| +
            ∑ i : Fin s, (m i : ℝ) * (max |θ₁| |θ₂| * |(α i).im|)) := by
          apply Real.exp_le_exp.mpr
          have hsum_eq : ∑ i : Fin s, (m i : ℝ) * (max |θ₁| |θ₂| * |(α i).im|) =
              max |θ₁| |θ₂| * ∑ i : Fin s, (m i : ℝ) * |(α i).im| := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hsum_eq, ← mul_add]
          exact mul_le_mul_of_nonneg_left him_add hM_nn
      _ = Real.exp (max |θ₁| |θ₂| * |lam.im|) *
            ∏ i : Fin s, Real.exp (max |θ₁| |θ₂| * |(α i).im|) ^ m i := by
          rw [Real.exp_add, Real.exp_sum]
          congr 1
          exact Finset.prod_congr rfl fun i _ => Real.exp_nat_mul _ _
  have hrpow_eq : δ ^ (lam + multiDot m α).re =
      δ ^ lam.re * ∏ i : Fin s, (δ ^ (α i).re) ^ m i := by
    rw [Complex.add_re, Real.rpow_add hδ, hre_dot]
    congr 1
    rw [Real.rpow_def_of_pos hδ, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Real.rpow_def_of_pos hδ, ← Real.exp_nat_mul]; congr 1; ring
  have hprod_le : (∏ i : Fin s, (δ ^ (α i).re) ^ m i) *
      (∏ i : Fin s, Real.exp (max |θ₁| |θ₂| * |(α i).im|) ^ m i) ≤ ρ ^ multiDeg m := by
    rw [← Finset.prod_mul_distrib, multiDeg_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hstep i) (m i)
  calc ‖sectorPow θ₁ θ₂ (lam + multiDot m α) z‖
      ≤ δ ^ (lam + multiDot m α).re * Real.exp (max |θ₁| |θ₂| * |(lam + multiDot m α).im|) := h1
    _ ≤ (δ ^ lam.re * ∏ i : Fin s, (δ ^ (α i).re) ^ m i) *
        (Real.exp (max |θ₁| |θ₂| * |lam.im|) *
          ∏ i : Fin s, Real.exp (max |θ₁| |θ₂| * |(α i).im|) ^ m i) := by
        rw [hrpow_eq]
        exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (δ ^ lam.re * Real.exp (max |θ₁| |θ₂| * |lam.im|)) *
        ((∏ i : Fin s, (δ ^ (α i).re) ^ m i) *
          (∏ i : Fin s, Real.exp (max |θ₁| |θ₂| * |(α i).im|) ^ m i)) := by ring
    _ ≤ (δ ^ lam.re * Real.exp (max |θ₁| |θ₂| * |lam.im|)) * ρ ^ multiDeg m :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)

private lemma exists_sector_radius {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    (θ₁ θ₂ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin s,
      δ ^ (α i).re * Real.exp (max |θ₁| |θ₂| * |(α i).im|) ≤ ρ := by
  cases s with
  | zero => exact ⟨1, zero_lt_one, fun i => i.elim0⟩
  | succ s' =>
    let r : Fin (s' + 1) → ℝ := fun i =>
      (ρ / Real.exp (max |θ₁| |θ₂| * |(α i).im|)) ^ ((α i).re)⁻¹
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ =>
        Real.rpow_pos_of_pos (div_pos hρ (Real.exp_pos _)) _
    refine ⟨δ, hδ_pos, fun i => ?_⟩
    have hle : δ ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
    have hpow : δ ^ (α i).re ≤ ρ / Real.exp (max |θ₁| |θ₂| * |(α i).im|) := by
      calc δ ^ (α i).re
          ≤ (r i) ^ (α i).re := Real.rpow_le_rpow hδ_pos.le hle (hα i).le
        _ = ρ / Real.exp (max |θ₁| |θ₂| * |(α i).im|) := by
            dsimp only [r]
            rw [← Real.rpow_mul (div_pos hρ (Real.exp_pos _)).le, inv_mul_cancel₀ (hα i).ne',
              Real.rpow_one]
    exact (le_div_iff₀ (Real.exp_pos _)).mp hpow

private lemma summable_fiber_sum {s : ℕ} (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    {ι : Type*} (shift : ι → ExpKey) (hshift : Function.Injective shift)
    {g : (Fin s →₀ ℕ) → ℝ} (hg_nn : ∀ m, 0 ≤ g m) (hg : Summable g) :
    Summable fun e : ι => ∑ m ∈ multiDotFiber α hα (shift e), g m := by
  classical
  refine summable_of_sum_le (c := ∑' m, g m)
    (fun e => Finset.sum_nonneg fun m _ => hg_nn m) (fun S => ?_)
  have hdisj : Set.PairwiseDisjoint (S : Set ι) fun e => multiDotFiber α hα (shift e) := by
    intro e₁ _ e₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [mem_multiDotFiber] at hm₁ hm₂
    apply hne
    exact hshift (by rw [← toExpKey_ofExpKey (shift e₁), ← hm₁, hm₂, toExpKey_ofExpKey])
  rw [← Finset.sum_biUnion hdisj]
  exact hg.sum_le_tsum _ fun m _ => hg_nn m

/-- Sector convergence for `φ₀ + z^λ * evalMvPowerSeriesExp α hα ψ` whenever `φ₀` is finitely
supported, `ψ` satisfies an exponential coefficient bound, and `Re(α_i) > 0` for all `i`. -/
theorem hasSectorConvergence_add_zPow_mul_of_exp_bound {s : ℕ}
    (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    {ψ : MvPowerSeries (Fin s) ℂ}
    (hbound : ∃ B : ℝ, 0 < B ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      ‖MvPowerSeries.coeff m ψ‖ ≤ B ^ multiDeg m)
    {φ₀ : HahnSeries ExpKey ℂ} (hφ₀ : φ₀.support.Finite) (lam : ℂ) :
    HasSectorConvergence (φ₀ + zPow lam * evalMvPowerSeriesExp α hα ψ) := by
  classical
  obtain ⟨B, hB, hbd⟩ := hbound
  let ρ : ℝ := (2 * B)⁻¹
  have hρ0 : 0 < ρ := by positivity
  have hρlt : ρ < B⁻¹ := by rw [inv_lt_inv₀ (by positivity) hB]; linarith
  have hsum_g : Summable fun m : Fin s →₀ ℕ => ‖MvPowerSeries.coeff m ψ‖ * ρ ^ multiDeg m :=
    summable_norm_coeff_mul_pow_of_exp_bound hB hρ0 hρlt hbd
  let φ : HahnSeries ExpKey ℂ := φ₀ + zPow lam * evalMvPowerSeriesExp α hα ψ
  have hφ₀_gfps : IsGFPS φ₀ := (isGFPS_iff φ₀).mpr fun M => hφ₀.subset fun _ he => he.1
  have hφ_gfps : IsGFPS φ :=
    isGFPS_add hφ₀_gfps (isGFPS_mul (isGFPS_zPow lam) (isGFPS_evalMvPowerSeriesExp α hα ψ))
  intro θ₁ θ₂ _hθ _hopen
  obtain ⟨δ, hδ_pos, hstep⟩ := exists_sector_radius α hα θ₁ θ₂ hρ0
  let C_lam : ℝ := δ ^ lam.re * Real.exp (max |θ₁| |θ₂| * |lam.im|)
  have hC_nn : 0 ≤ C_lam := by positivity
  let term : φ.support → ℂ → ℂ := fun e z => φ.coeff e * sectorPow θ₁ θ₂ (ofExpKey e) z
  let u : φ.support → ℝ := fun e =>
    C_lam * ∑ m ∈ multiDotFiber α hα (e.1 - toExpKey lam),
      ‖MvPowerSeries.coeff m ψ‖ * ρ ^ multiDeg m
  have hu : Summable u :=
    (summable_fiber_sum α hα (fun e : φ.support => e.1 - toExpKey lam)
      (fun e₁ e₂ h => Subtype.ext (sub_left_inj.mp h))
      (fun m => by positivity) hsum_g).mul_left C_lam
  let Sbad_set : Set φ.support :=
    {e : φ.support | (ofLex e.1).1 ≤ 0 ∨ e.1 ∈ φ₀.support}
  have hSbad_fin : Sbad_set.Finite := by
    have h1 : ({e ∈ φ.support | (ofLex e).1 ≤ 0} ∪ φ₀.support).Finite :=
      ((isGFPS_iff φ).mp hφ_gfps 0).union hφ₀
    refine (h1.preimage (Subtype.val_injective.injOn)).subset fun e he => ?_
    rcases he with hle | hmem
    · exact Or.inl ⟨e.2, hle⟩
    · exact Or.inr hmem
  let Sbad : Finset φ.support := hSbad_fin.toFinset
  have hgood : ∀ e : φ.support, e ∉ Sbad → ∀ z ∈ sector θ₁ θ₂ δ, ‖term e z‖ ≤ u e := by
    intro e he z hz
    have hnot : ¬ ((ofLex e.1).1 ≤ 0 ∨ e.1 ∈ φ₀.support) := by
      simpa [Sbad, Sbad_set] using he
    push Not at hnot
    have hre_pos : 0 < (ofExpKey e.1).re := by simpa [ofExpKey_re] using hnot.1
    have hφ₀_zero : φ₀.coeff e.1 = 0 := by simpa [HahnSeries.mem_support] using hnot.2
    have hcoeff : φ.coeff e.1 =
        ∑ m ∈ multiDotFiber α hα (e.1 - toExpKey lam), MvPowerSeries.coeff m ψ := by
      simp only [φ, HahnSeries.coeff_add, hφ₀_zero, zero_add, zPow_mul_coeff,
        evalMvPowerSeriesExp_coeff]
    dsimp only [term, u]
    rw [hcoeff, Finset.sum_mul, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hdot : lam + multiDot m α = ofExpKey e.1 := by
      have hm' := (mem_multiDotFiber α hα (e.1 - toExpKey lam) m).mp hm
      rw [hm', ofExpKey_sub, ofExpKey_toExpKey]; ring
    rw [norm_mul, ← hdot]
    have hsp := norm_sectorPow_add_multiDot_le hδ_pos hstep (hdot.symm ▸ hre_pos) hz
    have hmul := mul_le_mul_of_nonneg_left hsp (norm_nonneg (MvPowerSeries.coeff m ψ))
    linarith
  have hcofin : ∀ᶠ e : φ.support in Filter.cofinite, ∀ z ∈ sector θ₁ θ₂ δ, ‖term e z‖ ≤ u e :=
    Filter.eventually_cofinite.mpr (Sbad.finite_toSet.subset fun e he => by
      by_contra hnot; exact he (hgood e hnot))
  let tailTerm : φ.support → ℂ → ℂ := fun e z => if e ∈ Sbad then 0 else term e z
  have htail_bd : ∀ e : φ.support, ∀ z ∈ sector θ₁ θ₂ δ, ‖tailTerm e z‖ ≤ u e := by
    intro e z hz
    dsimp only [tailTerm]
    split_ifs with he
    · rw [norm_zero]
      exact mul_nonneg hC_nn (Finset.sum_nonneg fun _ _ => by positivity)
    · exact hgood e he z hz
  have hdiff_term : ∀ e : φ.support, DifferentiableOn ℂ (term e) (sector θ₁ θ₂ δ) := fun e =>
    (differentiableOn_sectorPow θ₁ θ₂ δ (ofExpKey e.1)).const_mul (φ.coeff e.1)
  have hdiff_tail : DifferentiableOn ℂ (fun z => ∑' e : φ.support, tailTerm e z)
      (sector θ₁ θ₂ δ) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun e => by
        dsimp only [tailTerm]
        split_ifs
        · exact differentiableOn_const 0
        · exact hdiff_term e)
      (sector_isOpen θ₁ θ₂ δ) htail_bd
  have hdiff_head : DifferentiableOn ℂ (fun z => ∑ e ∈ Sbad, term e z) (sector θ₁ θ₂ δ) :=
    DifferentiableOn.fun_sum fun e _ => hdiff_term e
  let f : ℂ → ℂ := fun z => ∑' e : φ.support, term e z
  have hsum_z : ∀ z ∈ sector θ₁ θ₂ δ, Summable (fun e : φ.support => term e z) := by
    intro z hz
    have htail_sum : Summable (fun e : φ.support => tailTerm e z) :=
      Summable.of_norm_bounded hu fun e => htail_bd e z hz
    have hhead_sum : Summable (fun e : φ.support => if e ∈ Sbad then term e z else 0) :=
      summable_of_ne_finset_zero (s := Sbad) fun e he => by simp [he]
    have hadd : (fun e : φ.support => term e z) =
        (fun e => (if e ∈ Sbad then term e z else 0) + tailTerm e z) := by
      ext e; dsimp only [tailTerm]; split_ifs <;> simp
    rw [hadd]
    exact hhead_sum.add htail_sum
  have hf_eq : Set.EqOn f
      (fun z => (∑ e ∈ Sbad, term e z) + ∑' e : φ.support, tailTerm e z) (sector θ₁ θ₂ δ) := by
    intro z hz
    have htail_sum : Summable (fun e : φ.support => tailTerm e z) :=
      Summable.of_norm_bounded hu fun e => htail_bd e z hz
    have hhead_sum : Summable (fun e : φ.support => if e ∈ Sbad then term e z else 0) :=
      summable_of_ne_finset_zero (s := Sbad) fun e he => by simp [he]
    have hadd : (fun e : φ.support => term e z) =
        (fun e => (if e ∈ Sbad then term e z else 0) + tailTerm e z) := by
      ext e; dsimp only [tailTerm]; split_ifs <;> simp
    dsimp only [f]
    conv_lhs => rw [hadd]
    rw [hhead_sum.tsum_add htail_sum, tsum_eq_sum (s := Sbad) fun e he => by simp [he]]
    congr 1
    exact Finset.sum_congr rfl fun e he => by simp [he]
  refine ⟨δ, hδ_pos, f, (hdiff_head.add hdiff_tail).congr hf_eq,
    fun z hz => (hsum_z z hz).hasSum,
    tendstoUniformlyOn_tsum_of_cofinite_eventually hu hcofin⟩

/-- Sector convergence for `evalMvPowerSeriesExp α hα ψ` under an exponential coefficient bound. -/
theorem hasSectorConvergence_of_exp_bound {s : ℕ}
    (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re)
    {ψ : MvPowerSeries (Fin s) ℂ}
    (hbound : ∃ B : ℝ, 0 < B ∧ ∀ m : Fin s →₀ ℕ, m ≠ 0 →
      ‖MvPowerSeries.coeff m ψ‖ ≤ B ^ multiDeg m) :
    HasSectorConvergence (evalMvPowerSeriesExp α hα ψ) := by
  have h := hasSectorConvergence_add_zPow_mul_of_exp_bound α hα hbound
    (φ₀ := 0) (by simp) 0
  simpa [zPow_zero] using h

/-- Polydisc and sector convergence of the formal reduced solution $\tilde{\psi}$ under
`HasChainEstimate`. -/
theorem hasSectorConvergence_of_reducedSolution {s n : ℕ} {L : Polynomial ℂ} {q lam : ℂ}
    {α : Fin s → ℂ} {M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ}
    {ψ : MvPowerSeries (Fin s) ℂ} {ν : ℝ}
    (hM : IsAdmissibleReducedPoly M)
    (hψ : IsReducedSolution L q lam α M ψ)
    (hce : HasChainEstimate L q lam α n ν)
    (hα : ∀ i, 0 < (α i).re) :
    HasPolydiscConvergence ψ ∧
      HasSectorConvergence (evalMvPowerSeriesExp α hα ψ) ∧
      ∀ (φ₀ : HahnSeries ExpKey ℂ) (μ : ℂ), φ₀.support.Finite →
        HasSectorConvergence (φ₀ + zPow μ * evalMvPowerSeriesExp α hα ψ) := by
  have hbound := reducedSolution_exp_bound hM hψ hce
  exact ⟨hasPolydiscConvergence_of_exp_bound hbound,
    hasSectorConvergence_of_exp_bound α hα hbound,
    fun φ₀ μ hφ₀ => hasSectorConvergence_add_zPow_mul_of_exp_bound α hα hbound hφ₀ μ⟩

end

end Papers.arxiv_2209_09365
