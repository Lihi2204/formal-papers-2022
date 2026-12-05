module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan
   Tran, "A proof of Frankl's conjecture on cross-union families", arXiv:2202.10365,
   https://arxiv.org/abs/2202.10365. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Binomial

import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Technical Slice Inequalities and Real Binomial Derivatives

This module formalizes Section 2.2 of Cambie–Kim–Liu–Tran (`CT.tex`, lines 420–484) together with
the real-variable derivative identities for `Ring.choose`:

1. **Real-variable binomial derivatives**: `hasDerivAt_choose_real_prod` establishes the
   product-rule derivative formula for `t ↦ Ring.choose t m` everywhere on `ℝ`, and
   `hasDerivAt_choose_real` gives the logarithmic-derivative form
   `Ring.choose x m * ∑ i ∈ range m, (x - i)⁻¹` for `((m - 1 : ℕ) : ℝ) < x`.
2. **Binomial margin bounds (Lemma 2.9)**: for `n = k * s + ℓ` with `1 ≤ ℓ ≤ k` and `4 * ℓ ≤ s`,
   `binom_margin_ge_div_of_two_mul_le` handles `2 * ℓ ≤ k` via iterated ratios and Bernoulli's
   inequality, while `binom_margin_ge_choose_of_lt_two_mul` handles `k < 2 * ℓ` via the
   `(1 + 1 / k) ^ (k - 1) ≤ k` estimate and hockey-stick telescoping.
3. **Different-slices inequality and rigidity (Lemma 2.10)**:
   `choose_div_choose_add_le_choose_div_choose`, `choose_div_choose_add_lt_of_lt`, and
   `choose_div_choose_eq_iff` establish the monotone slice comparison
   `choose x₀ k / n.choose k + (k - ℓ) / n ≤ choose x₀ ℓ / n.choose ℓ` and its exact equality
   characterization, together with concrete witnesses in `exists_sliceInequalities_witnesses`.

## Main declarations

- `Papers.arxiv_2202_10365.hasDerivAt_choose_real_prod`,
  `Papers.arxiv_2202_10365.hasDerivAt_choose_real`
- `Papers.arxiv_2202_10365.binom_margin_ge_div_of_two_mul_le`,
  `Papers.arxiv_2202_10365.binom_margin_ge_choose_of_lt_two_mul`
- `Papers.arxiv_2202_10365.choose_div_choose_add_le_choose_div_choose`,
  `Papers.arxiv_2202_10365.choose_div_choose_add_lt_of_lt`,
  `Papers.arxiv_2202_10365.choose_div_choose_eq_iff`
- `Papers.arxiv_2202_10365.exists_sliceInequalities_witnesses`

## Source correspondence

From `CT.tex`:

- Section 2.2 (`CT.tex:420-484`): subsection overview.
- Lemma 2.9 (`CT.tex:422-447`): `binom_margin_ge_div_of_two_mul_le`,
  `binom_margin_ge_choose_of_lt_two_mul`.
- Lemma 2.10 (`CT.tex:450-484`): `hasDerivAt_choose_real_prod`, `hasDerivAt_choose_real`,
  `choose_div_choose_add_le_choose_div_choose`, `choose_div_choose_add_lt_of_lt`,
  `choose_div_choose_eq_iff`, `exists_sliceInequalities_witnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2202_10365

open Finset

/-- Product-rule derivative of the real binomial polynomial `t ↦ Ring.choose t m` at any `x : ℝ`. -/
theorem hasDerivAt_choose_real_prod (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Ring.choose t m)
      ((∑ i ∈ Finset.range m, ∏ j ∈ (Finset.range m).erase i, (x - (j : ℝ))) /
        (m.factorial : ℝ)) x := by
  have hfn : (fun t : ℝ ↦ Ring.choose t m) =
      fun t : ℝ ↦ (∏ i ∈ Finset.range m, (t - (i : ℝ))) / (m.factorial : ℝ) :=
    funext fun t ↦ Ring.choose_real_eq_prod t m
  rw [hfn]
  have hprod : HasDerivAt (fun t : ℝ ↦ ∏ i ∈ Finset.range m, (t - (i : ℝ)))
      (∑ i ∈ Finset.range m, ∏ j ∈ (Finset.range m).erase i, (x - (j : ℝ))) x := by
    have hraw := HasDerivAt.fun_finsetProd (u := Finset.range m)
      (f := fun i (t : ℝ) ↦ t - (i : ℝ)) (f' := fun _ ↦ (1 : ℝ)) (x := x)
      fun i _ ↦ (hasDerivAt_id' x).sub_const (i : ℝ)
    simpa [smul_eq_mul, mul_one] using hraw
  exact hprod.div_const (m.factorial : ℝ)

/-- Logarithmic-derivative formula for `t ↦ Ring.choose t m` at any `x > m - 1`. -/
theorem hasDerivAt_choose_real (m : ℕ) (x : ℝ) (hx : ((m - 1 : ℕ) : ℝ) < x) :
    HasDerivAt (fun t : ℝ ↦ Ring.choose t m)
      (Ring.choose x m * ∑ i ∈ Finset.range m, (x - (i : ℝ))⁻¹) x := by
  convert hasDerivAt_choose_real_prod m x using 1
  rw [Ring.choose_real_eq_prod, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hi_le : (i : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : i ≤ m - 1)
  have hne : x - (i : ℝ) ≠ 0 := by linarith
  have hmul : (∏ j ∈ Finset.range m, (x - (j : ℝ))) =
      (x - (i : ℝ)) * ∏ j ∈ (Finset.range m).erase i, (x - (j : ℝ)) :=
    (Finset.mul_prod_erase (Finset.range m) (fun j ↦ x - (j : ℝ)) hi).symm
  rw [hmul, mul_assoc, mul_comm (∏ j ∈ (Finset.range m).erase i, (x - (j : ℝ))) (x - (i : ℝ))⁻¹,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-! ### 1. Binomial margin inequalities -/

section Computation

private lemma choose_sub_one_mul_real_eq {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) :
    ((m - 1).choose k : ℝ) * (m : ℝ) = (m.choose k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
  have hnat : (m - 1).choose k * m = m.choose k * (m - k) := by
    have h := Nat.choose_mul_succ_eq (m - 1) k
    rwa [Nat.sub_add_cancel hm] at h
  have hreal : ((m - 1).choose k : ℝ) * (m : ℝ) = (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rwa [Nat.cast_sub hkm] at hreal

private lemma choose_sub_one_ge_one_sub_inv_mul {k s x : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hx : k * s ≤ x) :
    (1 - 1 / (s : ℝ)) * (x.choose k : ℝ) ≤ ((x - 1).choose k : ℝ) := by
  have hkx : k ≤ x := (Nat.le_mul_of_pos_right k hs).trans hx
  have hx1 : 1 ≤ x := hk.trans hkx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hks_le : (k : ℝ) * (s : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hdiv : 1 - 1 / (s : ℝ) ≤ ((x : ℝ) - (k : ℝ)) / (x : ℝ) := by
    have h1 : (k : ℝ) / (x : ℝ) ≤ 1 / (s : ℝ) := by
      rw [div_le_div_iff₀ hx_pos hs_pos]
      linarith
    have h2 : ((x : ℝ) - (k : ℝ)) / (x : ℝ) = 1 - (k : ℝ) / (x : ℝ) := by
      field_simp
    linarith
  have hmul : ((x - 1).choose k : ℝ) = (((x : ℝ) - (k : ℝ)) / (x : ℝ)) * (x.choose k : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hx_pos.ne']
    exact (choose_sub_one_mul_real_eq hx1 hkx).trans (mul_comm _ _)
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)

private lemma one_sub_inv_pow_mul_choose_le {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    ∀ j : ℕ, (1 - 1 / (s : ℝ)) ^ j * ((k * s + j).choose k : ℝ) ≤ ((k * s).choose k : ℝ)
  | 0 => by simp
  | j + 1 => by
    have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hbase_nonneg : 0 ≤ 1 - 1 / (s : ℝ) := by
      have : 1 / (s : ℝ) ≤ 1 := div_le_one_of_le₀ hs_ge (by positivity)
      linarith
    have hstep : (1 - 1 / (s : ℝ)) * (((k * s + (j + 1)).choose k : ℝ)) ≤
        ((k * s + j).choose k : ℝ) := by
      have h := choose_sub_one_ge_one_sub_inv_mul hk hs (by omega : k * s ≤ k * s + (j + 1))
      simpa [Nat.add_assoc] using h
    calc (1 - 1 / (s : ℝ)) ^ (j + 1) * ((k * s + (j + 1)).choose k : ℝ)
        = (1 - 1 / (s : ℝ)) ^ j *
            ((1 - 1 / (s : ℝ)) * ((k * s + (j + 1)).choose k : ℝ)) := by ring
      _ ≤ (1 - 1 / (s : ℝ)) ^ j * ((k * s + j).choose k : ℝ) :=
          mul_le_mul_of_nonneg_left hstep (pow_nonneg hbase_nonneg j)
      _ ≤ ((k * s).choose k : ℝ) := one_sub_inv_pow_mul_choose_le hk hs j

/-- For `n = k * s + ℓ` with `1 ≤ ℓ`, `2 * ℓ ≤ k`, and `4 * ℓ ≤ s`, the cross-union binomial
margin `(s + 1) * (n - 1).choose k - s * n.choose k + (k * s).choose k` is at least
`(ℓ / k) * n.choose k`. -/
theorem binom_margin_ge_div_of_two_mul_le {k ℓ s : ℕ} (hℓ₁ : 1 ≤ ℓ) (hk2ℓ : 2 * ℓ ≤ k)
    (hs : 4 * ℓ ≤ s) :
    let n := k * s + ℓ
    ((ℓ : ℝ) / (k : ℝ)) * (n.choose k : ℝ) ≤
      ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) - (s : ℝ) * (n.choose k : ℝ) +
        ((k * s).choose k : ℝ) := by
  intro n
  have hk₁ : 1 ≤ k := by omega
  have hs₁ : 1 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk₁
  have hbern : 1 - (ℓ : ℝ) / (s : ℝ) ≤ (1 - 1 / (s : ℝ)) ^ ℓ := by
    have hneg2 : (-2 : ℝ) ≤ -(1 / (s : ℝ)) := by
      have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs₁
      have : 1 / (s : ℝ) ≤ 1 := div_le_one_of_le₀ hs_ge (by positivity)
      linarith
    have hb := one_add_mul_le_pow hneg2 ℓ
    have h1 : 1 + (ℓ : ℝ) * -(1 / (s : ℝ)) = 1 - (ℓ : ℝ) / (s : ℝ) := by ring
    have h2 : 1 + -(1 / (s : ℝ)) = 1 - 1 / (s : ℝ) := by ring
    rwa [h1, h2] at hb
  have hks_ge : (1 - (ℓ : ℝ) / (s : ℝ)) * (n.choose k : ℝ) ≤ ((k * s).choose k : ℝ) := by
    have hpow := one_sub_inv_pow_mul_choose_le hk₁ hs₁ ℓ
    have hmul : (1 - (ℓ : ℝ) / (s : ℝ)) * (n.choose k : ℝ) ≤
        (1 - 1 / (s : ℝ)) ^ ℓ * (n.choose k : ℝ) :=
      mul_le_mul_of_nonneg_right hbern (Nat.cast_nonneg _)
    exact hmul.trans hpow
  have hn1_ge : (1 - 1 / (s : ℝ)) * (n.choose k : ℝ) ≤ ((n - 1).choose k : ℝ) :=
    choose_sub_one_ge_one_sub_inv_mul hk₁ hs₁ (by dsimp [n]; omega)
  have hs1_nonneg : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
  have hmargin_ge : (1 - ((ℓ : ℝ) + 1) / (s : ℝ)) * (n.choose k : ℝ) ≤
      ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) - (s : ℝ) * (n.choose k : ℝ) +
        ((k * s).choose k : ℝ) := by
    have hid : (1 - ((ℓ : ℝ) + 1) / (s : ℝ)) * (n.choose k : ℝ) =
        ((s : ℝ) + 1) * ((1 - 1 / (s : ℝ)) * (n.choose k : ℝ)) - (s : ℝ) * (n.choose k : ℝ) +
          (1 - (ℓ : ℝ) / (s : ℝ)) * (n.choose k : ℝ) := by
      field_simp
      ring
    linarith [mul_le_mul_of_nonneg_left hn1_ge hs1_nonneg]
  have hcoeff : (ℓ : ℝ) / (k : ℝ) ≤ 1 - ((ℓ : ℝ) + 1) / (s : ℝ) := by
    have hℓ_ge : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ₁
    have hk_ge : 2 * (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2ℓ
    have hs_ge : 4 * (ℓ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hleft : (ℓ : ℝ) / (k : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hk_pos (by norm_num)]
      linarith
    have hright : ((ℓ : ℝ) + 1) / (s : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hs_pos (by norm_num)]
      linarith
    linarith
  exact (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)).trans hmargin_ge

private lemma one_add_inv_pow_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / (k : ℝ)) ^ (k - 1) ≤ (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · norm_num
  rcases eq_or_lt_of_le (show 2 ≤ k from hk2) with rfl | hk3
  · norm_num
  have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have hpow : (1 + 1 / (k : ℝ)) ^ (k - 1) ≤ (Real.exp (1 / (k : ℝ))) ^ (k - 1) :=
    pow_le_pow_left₀ (by positivity) h1 (k - 1)
  have hexp_eq : (Real.exp (1 / (k : ℝ))) ^ (k - 1) =
      Real.exp (((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ))) := by
    rw [← Real.exp_nat_mul]
  have harg : ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    rw [mul_one_div, div_le_one hk_pos]
    linarith
  have hexp_le : Real.exp (((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ))) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr harg
  linarith [Real.exp_one_lt_three]

private lemma choose_sub_one_pred_le_mul_choose {k n : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k ^ 2 + 2 * k ≤ n) :
    ((n - 1).choose (k - 1) : ℝ) ≤ (k : ℝ) * ((n - 2 * k).choose (k - 1) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h4k : 4 * k ≤ n := by nlinarith
  have hn1 : k - 1 ≤ n - 1 := by omega
  have hn2 : k - 1 ≤ n - 2 * k := by omega
  have hfac_pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := by positivity
  have hprod_le : (∏ i ∈ range (k - 1), ((n - 1 - i : ℕ) : ℝ)) ≤
      (1 + 1 / (k : ℝ)) ^ (k - 1) * ∏ i ∈ range (k - 1), ((n - 2 * k - i : ℕ) : ℝ) := by
    calc ∏ i ∈ range (k - 1), ((n - 1 - i : ℕ) : ℝ)
        ≤ ∏ i ∈ range (k - 1), ((1 + 1 / (k : ℝ)) * ((n - 2 * k - i : ℕ) : ℝ)) := by
          refine prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i hi ↦ ?_
          have hik : i < k - 1 := mem_range.mp hi
          have hi1 : i + 1 ≤ n := by omega
          have hi2 : 2 * k + i ≤ n := by omega
          have hcast1 : ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          have hcast2 : ((n - 2 * k - i : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - (i : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            push_cast
            rfl
          have hn_real : 2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hik_real : (i : ℝ) + 1 ≤ (k : ℝ) - 1 := by
            exact_mod_cast (by omega : i + 1 ≤ k - 1)
          rw [hcast1, hcast2]
          have hmul_le : (k : ℝ) * ((n : ℝ) - 1 - (i : ℝ)) ≤
              ((k : ℝ) + 1) * ((n : ℝ) - 2 * (k : ℝ) - (i : ℝ)) := by
            nlinarith
          rw [show (1 + 1 / (k : ℝ)) = ((k : ℝ) + 1) / (k : ℝ) by field_simp, div_mul_eq_mul_div,
            le_div_iff₀ hk_pos]
          linarith
      _ = (1 + 1 / (k : ℝ)) ^ (k - 1) * ∏ i ∈ range (k - 1), ((n - 2 * k - i : ℕ) : ℝ) := by
          rw [prod_mul_distrib, prod_const, card_range]
  have hch1 : ((n - 1).choose (k - 1) : ℝ) =
      (∏ i ∈ range (k - 1), ((n - 1 - i : ℕ) : ℝ)) / ((k - 1).factorial : ℝ) := by
    have hmul : ((n - 1).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) =
        ∏ i ∈ range (k - 1), ((n - 1 - i : ℕ) : ℝ) := by
      have hdesc : (n - 1).descFactorial (k - 1) = (n - 1).choose (k - 1) * (k - 1).factorial :=
        Nat.descFactorial_eq_factorial_mul_choose (n - 1) (k - 1) |>.trans (Nat.mul_comm _ _)
      rw [← Nat.cast_mul, ← hdesc, Nat.descFactorial_eq_prod_range]
      push_cast
      rfl
    exact eq_div_of_mul_eq hfac_pos.ne' hmul
  have hch2 : ((n - 2 * k).choose (k - 1) : ℝ) =
      (∏ i ∈ range (k - 1), ((n - 2 * k - i : ℕ) : ℝ)) / ((k - 1).factorial : ℝ) := by
    have hmul : ((n - 2 * k).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ) =
        ∏ i ∈ range (k - 1), ((n - 2 * k - i : ℕ) : ℝ) := by
      have hdesc : (n - 2 * k).descFactorial (k - 1) =
          (n - 2 * k).choose (k - 1) * (k - 1).factorial :=
        Nat.descFactorial_eq_factorial_mul_choose (n - 2 * k) (k - 1) |>.trans (Nat.mul_comm _ _)
      rw [← Nat.cast_mul, ← hdesc, Nat.descFactorial_eq_prod_range]
      push_cast
      rfl
    exact eq_div_of_mul_eq hfac_pos.ne' hmul
  have hdiv_le : ((n - 1).choose (k - 1) : ℝ) ≤
      (1 + 1 / (k : ℝ)) ^ (k - 1) * ((n - 2 * k).choose (k - 1) : ℝ) := by
    rw [hch1, hch2, mul_div_assoc']
    exact div_le_div_of_nonneg_right hprod_le hfac_pos.le
  exact hdiv_le.trans (mul_le_mul_of_nonneg_right (one_add_inv_pow_sub_one_le hk)
    (Nat.cast_nonneg _))

private lemma choose_add_eq_choose_add_sum (m k : ℕ) (hk : 1 ≤ k) :
    ∀ r : ℕ, (m + r).choose k = m.choose k + ∑ i ∈ range r, (m + i).choose (k - 1)
  | 0 => by simp
  | r + 1 => by
    rw [← Nat.add_assoc, Nat.choose_succ_left (m + r) k hk,
      choose_add_eq_choose_add_sum m k hk r, sum_range_succ]
    omega

private lemma choose_sub_add_mul_choose_le {k n : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    (n - 2 * k).choose k + k * (n - 2 * k).choose (k - 1) ≤ (n - k).choose k := by
  have hid := choose_add_eq_choose_add_sum (n - 2 * k) k hk k
  rw [show n - 2 * k + k = n - k by omega] at hid
  rw [hid]
  refine Nat.add_le_add_left ?_ _
  calc k * (n - 2 * k).choose (k - 1)
      = ∑ _i ∈ range k, (n - 2 * k).choose (k - 1) := by simp
    _ ≤ ∑ i ∈ range k, (n - 2 * k + i).choose (k - 1) :=
        sum_le_sum fun i _ ↦ Nat.choose_le_choose (k - 1) (Nat.le_add_right _ i)

/-- For `n = k * s + ℓ` with `1 ≤ ℓ ≤ k`, `k < 2 * ℓ`, and `4 * ℓ ≤ s`, the cross-union binomial
margin `(s + 1) * (n - 1).choose k - s * n.choose k + (k * s).choose k` is at least
`Ring.choose ((1 - 1 / k) * n + 1) k`. -/
theorem binom_margin_ge_choose_of_lt_two_mul {k ℓ s : ℕ} (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hk2ℓ : k < 2 * ℓ) (hs : 4 * ℓ ≤ s) :
    let n := k * s + ℓ
    Ring.choose ((1 - 1 / (k : ℝ)) * (n : ℝ) + 1) k ≤
      ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) - (s : ℝ) * (n.choose k : ℝ) +
        ((k * s).choose k : ℝ) := by
  intro n
  have hk₁ : 1 ≤ k := hℓ₁.trans hℓk
  have hs_ge : 2 * k + 2 ≤ s := by omega
  have hn_ge : 2 * k ^ 2 + 2 * k ≤ n := by
    dsimp [n]
    nlinarith
  have h2k_le_n : 2 * k ≤ n := by nlinarith
  have hk_le_n : k ≤ n := by omega
  have hn₁ : 1 ≤ n := hk₁.trans hk_le_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk₁
  have hstep1 : -((n - 1).choose (k - 1) : ℝ) ≤
      ((s : ℝ) + 1) * ((n - 1).choose k : ℝ) - (s : ℝ) * (n.choose k : ℝ) := by
    have hid1 : ((n - 1).choose k : ℝ) * (n : ℝ) = (n.choose k : ℝ) * ((n : ℝ) - (k : ℝ)) :=
      choose_sub_one_mul_real_eq hn₁ hk_le_n
    have hid2 : (n : ℝ) * ((n - 1).choose (k - 1) : ℝ) = (k : ℝ) * (n.choose k : ℝ) := by
      have hnat : n * (n - 1).choose (k - 1) = k * n.choose k := by
        have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
        rw [Nat.sub_add_cancel hn₁, Nat.sub_add_cancel hk₁, Nat.mul_comm (n.choose k) k] at h
        exact h
      exact_mod_cast hnat
    have hn_eq : (n : ℝ) = (k : ℝ) * (s : ℝ) + (ℓ : ℝ) := by
      dsimp [n]
      push_cast
      rfl
    have hmul_nonneg : 0 ≤ (n : ℝ) * (((s : ℝ) + 1) * ((n - 1).choose k : ℝ) -
        (s : ℝ) * (n.choose k : ℝ) + ((n - 1).choose (k - 1) : ℝ)) := by
      have hcalc : (n : ℝ) * (((s : ℝ) + 1) * ((n - 1).choose k : ℝ) -
          (s : ℝ) * (n.choose k : ℝ) + ((n - 1).choose (k - 1) : ℝ)) =
          (ℓ : ℝ) * (n.choose k : ℝ) := by
        calc (n : ℝ) * (((s : ℝ) + 1) * ((n - 1).choose k : ℝ) -
              (s : ℝ) * (n.choose k : ℝ) + ((n - 1).choose (k - 1) : ℝ))
            = ((s : ℝ) + 1) * (((n - 1).choose k : ℝ) * (n : ℝ)) -
                (s : ℝ) * (n : ℝ) * (n.choose k : ℝ) +
                ((n : ℝ) * ((n - 1).choose (k - 1) : ℝ)) := by ring
          _ = ((s : ℝ) + 1) * ((n.choose k : ℝ) * ((n : ℝ) - (k : ℝ))) -
                (s : ℝ) * (n : ℝ) * (n.choose k : ℝ) + (k : ℝ) * (n.choose k : ℝ) := by
              rw [hid1, hid2]
          _ = (ℓ : ℝ) * (n.choose k : ℝ) := by rw [hn_eq]; ring
      rw [hcalc]
      positivity
    have hnonneg := (mul_nonneg_iff_of_pos_left hn_pos).mp hmul_nonneg
    linarith
  have hks_ge_nk : ((n - k).choose k : ℝ) ≤ ((k * s).choose k : ℝ) := by
    exact_mod_cast Nat.choose_le_choose k (by dsimp [n]; omega)
  have hpred_le : ((n - 1).choose (k - 1) : ℝ) ≤ (k : ℝ) * ((n - 2 * k).choose (k - 1) : ℝ) :=
    choose_sub_one_pred_le_mul_choose hk₁ hn_ge
  have hhock : ((n - 2 * k).choose k : ℝ) ≤
      ((n - k).choose k : ℝ) - (k : ℝ) * ((n - 2 * k).choose (k - 1) : ℝ) := by
    have hnat : ((n - 2 * k).choose k : ℝ) + (k : ℝ) * ((n - 2 * k).choose (k - 1) : ℝ) ≤
        ((n - k).choose k : ℝ) := by
      exact_mod_cast choose_sub_add_mul_choose_le hk₁ h2k_le_n
    linarith
  have harg_le : (1 - 1 / (k : ℝ)) * (n : ℝ) + 1 ≤ ((n - 2 * k : ℕ) : ℝ) := by
    have hn_real : 2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
    have hdiv : 2 * (k : ℝ) + 1 ≤ (n : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      nlinarith
    rw [Nat.cast_sub h2k_le_n]
    push_cast
    linarith [show (1 - 1 / (k : ℝ)) * (n : ℝ) + 1 = (n : ℝ) - (n : ℝ) / (k : ℝ) + 1 by
      field_simp]
  have harg_lo : ((k - 1 : ℕ) : ℝ) ≤ (1 - 1 / (k : ℝ)) * (n : ℝ) + 1 := by
    have h1 : 0 ≤ 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk₁) hk_pos.le
      linarith
    have hn_ge_k : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le_n
    have hmul : (1 - 1 / (k : ℝ)) * (k : ℝ) ≤ (1 - 1 / (k : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn_ge_k h1
    have hkeq : (1 - 1 / (k : ℝ)) * (k : ℝ) + 1 = (k : ℝ) := by field_simp; ring
    have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    linarith
  have hright_lo : ((k - 1 : ℕ) : ℝ) ≤ ((n - 2 * k : ℕ) : ℝ) := harg_lo.trans harg_le
  have hchoose_le :
      Ring.choose ((1 - 1 / (k : ℝ)) * (n : ℝ) + 1) k ≤ ((n - 2 * k).choose k : ℝ) := by
    rw [← Ring.choose_natCast]
    exact (Ring.strictMonoOn_choose_real hk₁).monotoneOn (Set.mem_Ici.mpr harg_lo)
      (Set.mem_Ici.mpr hright_lo) harg_le
  linarith

end Computation

/-! ### 2. Different-slices comparison and equality rigidity -/

section DifferentSlices

private lemma mul_sum_inv_range_le {k ℓ : ℕ} {x : ℝ} (hℓk : ℓ ≤ k) (hx : (k : ℝ) ≤ x) :
    (k : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ ≤ (ℓ : ℝ) * ∑ i ∈ range k, (x - (i : ℝ))⁻¹ := by
  rcases eq_or_lt_of_le hℓk with rfl | hℓk_lt
  · exact le_rfl
  have hsplit : ∑ i ∈ range k, (x - (i : ℝ))⁻¹ =
      (∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹) + ∑ i ∈ Ico ℓ k, (x - (i : ℝ))⁻¹ :=
    (sum_range_add_sum_Ico (fun i ↦ (x - (i : ℝ))⁻¹) hℓk).symm
  have hxℓ_pos : 0 < x - (ℓ : ℝ) := by
    have : (ℓ : ℝ) < (k : ℝ) := by exact_mod_cast hℓk_lt
    linarith
  have hlow : ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ ≤ (ℓ : ℝ) * (x - (ℓ : ℝ))⁻¹ := by
    calc ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹
        ≤ ∑ _i ∈ range ℓ, (x - (ℓ : ℝ))⁻¹ := by
          refine sum_le_sum fun i hi ↦ ?_
          have hi_lt : (i : ℝ) < (ℓ : ℝ) := by exact_mod_cast mem_range.mp hi
          exact inv_anti₀ hxℓ_pos (by linarith)
      _ = (ℓ : ℝ) * (x - (ℓ : ℝ))⁻¹ := by simp
  have hhigh : ((k - ℓ : ℕ) : ℝ) * (x - (ℓ : ℝ))⁻¹ ≤ ∑ i ∈ Ico ℓ k, (x - (i : ℝ))⁻¹ := by
    calc ((k - ℓ : ℕ) : ℝ) * (x - (ℓ : ℝ))⁻¹
        = ∑ _i ∈ Ico ℓ k, (x - (ℓ : ℝ))⁻¹ := by simp [Nat.card_Ico]
      _ ≤ ∑ i ∈ Ico ℓ k, (x - (i : ℝ))⁻¹ := by
          refine sum_le_sum fun i hi ↦ ?_
          have hi_lo : (ℓ : ℝ) ≤ (i : ℝ) := by exact_mod_cast (mem_Ico.mp hi).1
          have hi_hi : (i : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Ico.mp hi).2
          exact inv_anti₀ (by linarith) (by linarith)
  have hkl_nonneg : (0 : ℝ) ≤ ((k - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hℓ_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg _
  have hcmp : ((k - ℓ : ℕ) : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ ≤
      (ℓ : ℝ) * ∑ i ∈ Ico ℓ k, (x - (i : ℝ))⁻¹ := by
    calc ((k - ℓ : ℕ) : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹
        ≤ ((k - ℓ : ℕ) : ℝ) * ((ℓ : ℝ) * (x - (ℓ : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hlow hkl_nonneg
      _ = (ℓ : ℝ) * (((k - ℓ : ℕ) : ℝ) * (x - (ℓ : ℝ))⁻¹) := by ring
      _ ≤ (ℓ : ℝ) * ∑ i ∈ Ico ℓ k, (x - (i : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hhigh hℓ_nonneg
  have hcast_k : ((k - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (k : ℝ) := by
    rw [Nat.cast_sub hℓk]
    ring
  rw [hsplit, mul_add]
  linarith [show (k : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ =
    ((k - ℓ : ℕ) : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ +
      (ℓ : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ by rw [← add_mul, hcast_k]]

private lemma ratio_choose_div_choose_eq_prod {k ℓ n : ℕ} {x : ℝ} (hℓ₁ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hkn : k < n) (hx : (k : ℝ) ≤ x) :
    (Ring.choose x k / (n.choose k : ℝ)) / (Ring.choose x ℓ / (n.choose ℓ : ℝ)) =
      ∏ i ∈ Ico ℓ k, ((x - (i : ℝ)) / ((n : ℝ) - (i : ℝ))) := by
  have hk_pos_nat : 1 ≤ k := hℓ₁.trans hℓk
  have hx_k : ((k - 1 : ℕ) : ℝ) < x := by
    have : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    exact this.trans_le hx
  have hx_ℓ : ((ℓ - 1 : ℕ) : ℝ) < x := by
    have : ((ℓ - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : ℓ - 1 < k)
    exact this.trans_le hx
  have hch_x_ℓ_ne : Ring.choose x ℓ ≠ 0 := (Ring.choose_real_pos_of_sub_one_lt hℓ₁ hx_ℓ).ne'
  have hch_n_ℓ_ne : ((n.choose ℓ : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (hℓk.trans hkn.le)).ne'
  have hch_n_k_ne : ((n.choose k : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn.le).ne'
  have hprod_x : Ring.choose x k = Ring.choose x ℓ *
      (((ℓ.factorial : ℝ) / (k.factorial : ℝ)) * ∏ i ∈ Ico ℓ k, (x - (i : ℝ))) := by
    rw [Ring.choose_real_eq_prod x k, Ring.choose_real_eq_prod x ℓ,
      ← prod_range_mul_prod_Ico (fun i ↦ x - (i : ℝ)) hℓk]
    have hℓf : (ℓ.factorial : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hprod_n : (n.choose k : ℝ) = (n.choose ℓ : ℝ) *
      (((ℓ.factorial : ℝ) / (k.factorial : ℝ)) * ∏ i ∈ Ico ℓ k, ((n : ℝ) - (i : ℝ))) := by
    rw [← Ring.choose_natCast, ← Ring.choose_natCast,
      Ring.choose_real_eq_prod (n : ℝ) k, Ring.choose_real_eq_prod (n : ℝ) ℓ,
      ← prod_range_mul_prod_Ico (fun i ↦ (n : ℝ) - (i : ℝ)) hℓk]
    have hℓf : (ℓ.factorial : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hprod_n_Ico_ne : ∏ i ∈ Ico ℓ k, ((n : ℝ) - (i : ℝ)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun i hi ↦ ?_
    have hin : (i : ℝ) < (n : ℝ) := by exact_mod_cast ((mem_Ico.mp hi).2.trans hkn)
    linarith
  have hℓf : (ℓ.factorial : ℝ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [hprod_x, hprod_n, prod_div_distrib]
  field_simp

private lemma choose_div_choose_sub_at_sub_one {k ℓ n : ℕ} (hℓk : ℓ ≤ k) (hkn : k < n) :
    Ring.choose ((n : ℝ) - 1) ℓ / (n.choose ℓ : ℝ) -
      Ring.choose ((n : ℝ) - 1) k / (n.choose k : ℝ) = ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) := by
  have hn₁ : 1 ≤ n := by omega
  have hℓn : ℓ ≤ n := hℓk.trans hkn.le
  have hcast_n1 : (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn₁, Nat.cast_one]
  have hterm (m : ℕ) (hm : m ≤ n) :
      Ring.choose ((n : ℝ) - 1) m / (n.choose m : ℝ) = ((n : ℝ) - (m : ℝ)) / (n : ℝ) := by
    rw [hcast_n1, Ring.choose_natCast]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hch_ne : (n.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    rw [div_eq_div_iff hch_ne hn_ne]
    linarith [choose_sub_one_mul_real_eq hn₁ hm]
  rw [hterm ℓ hℓn, hterm k hkn.le]
  ring

private lemma sliceDiff_hasDerivAt {k ℓ n : ℕ} {x : ℝ} (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hx : (k : ℝ) ≤ x) :
    HasDerivAt
      (fun t : ℝ ↦ Ring.choose t ℓ / (n.choose ℓ : ℝ) - Ring.choose t k / (n.choose k : ℝ))
      ((Ring.choose x ℓ / (n.choose ℓ : ℝ)) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ -
        (Ring.choose x k / (n.choose k : ℝ)) * ∑ i ∈ range k, (x - (i : ℝ))⁻¹) x := by
  have hk_lt : ((k - 1 : ℕ) : ℝ) < x := by
    have : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    exact this.trans_le hx
  have hℓ_lt : ((ℓ - 1 : ℕ) : ℝ) < x := by
    have : ((ℓ - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : ℓ - 1 < k)
    exact this.trans_le hx
  have hA := (hasDerivAt_choose_real k x hk_lt).div_const (n.choose k : ℝ)
  have hB := (hasDerivAt_choose_real ℓ x hℓ_lt).div_const (n.choose ℓ : ℝ)
  convert hB.sub hA using 1
  ring

private lemma sliceDiff_deriv_nonpos {k ℓ n : ℕ} {x₀ x : ℝ} (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hkn : k < n) (hx₀Lo : (k : ℝ) ≤ x₀) (hx₀_x : x₀ ≤ x)
    (hcond : Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤
      ((k : ℝ) / (ℓ : ℝ)) * (Ring.choose x₀ k / (n.choose k : ℝ))) :
    (Ring.choose x ℓ / (n.choose ℓ : ℝ)) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ -
      (Ring.choose x k / (n.choose k : ℝ)) * ∑ i ∈ range k, (x - (i : ℝ))⁻¹ ≤ 0 := by
  have hk₁ : 1 ≤ k := hℓ₁.trans hℓk
  have hx : (k : ℝ) ≤ x := hx₀Lo.trans hx₀_x
  have hx₀_ℓ : ((ℓ - 1 : ℕ) : ℝ) < x₀ := by
    have : ((ℓ - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : ℓ - 1 < k)
    exact this.trans_le hx₀Lo
  have hx_ℓ : ((ℓ - 1 : ℕ) : ℝ) < x := hx₀_ℓ.trans_le hx₀_x
  have hx_k : ((k - 1 : ℕ) : ℝ) < x := by
    have : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    exact this.trans_le hx
  have hB₀_pos : 0 < Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) :=
    div_pos (Ring.choose_real_pos_of_sub_one_lt hℓ₁ hx₀_ℓ)
      (by exact_mod_cast Nat.choose_pos (hℓk.trans hkn.le))
  have hB_pos : 0 < Ring.choose x ℓ / (n.choose ℓ : ℝ) :=
    div_pos (Ring.choose_real_pos_of_sub_one_lt hℓ₁ hx_ℓ)
      (by exact_mod_cast Nat.choose_pos (hℓk.trans hkn.le))
  have hA_pos : 0 < Ring.choose x k / (n.choose k : ℝ) :=
    div_pos (Ring.choose_real_pos_of_sub_one_lt hk₁ hx_k) (by exact_mod_cast Nat.choose_pos hkn.le)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk₁
  have hprod_le :
      (Ring.choose x₀ k / (n.choose k : ℝ)) / (Ring.choose x₀ ℓ / (n.choose ℓ : ℝ)) ≤
        (Ring.choose x k / (n.choose k : ℝ)) / (Ring.choose x ℓ / (n.choose ℓ : ℝ)) := by
    rw [ratio_choose_div_choose_eq_prod hℓ₁ hℓk hkn hx₀Lo,
      ratio_choose_div_choose_eq_prod hℓ₁ hℓk hkn hx]
    refine prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
    · have hi_k : (i : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Ico.mp hi).2
      have hi_n : (i : ℝ) < (n : ℝ) := by exact_mod_cast ((mem_Ico.mp hi).2.trans hkn)
      exact div_nonneg (by linarith) (by linarith)
    · have hi_n : (i : ℝ) < (n : ℝ) := by exact_mod_cast ((mem_Ico.mp hi).2.trans hkn)
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hratio₀ : (ℓ : ℝ) / (k : ℝ) ≤
      (Ring.choose x₀ k / (n.choose k : ℝ)) / (Ring.choose x₀ ℓ / (n.choose ℓ : ℝ)) := by
    rw [le_div_iff₀ hB₀_pos]
    have hmul := mul_le_mul_of_nonneg_left hcond (div_nonneg hℓ_pos.le hk_pos.le)
    have h1 : (ℓ : ℝ) / (k : ℝ) * ((k : ℝ) / (ℓ : ℝ) * (Ring.choose x₀ k / (n.choose k : ℝ))) =
        Ring.choose x₀ k / (n.choose k : ℝ) := by field_simp
    linarith
  have hratio : (ℓ : ℝ) * (Ring.choose x ℓ / (n.choose ℓ : ℝ)) ≤
      (k : ℝ) * (Ring.choose x k / (n.choose k : ℝ)) := by
    have h := hratio₀.trans hprod_le
    rw [div_le_div_iff₀ hk_pos hB_pos, mul_comm _ (k : ℝ)] at h
    exact h
  have hsum := mul_sum_inv_range_le hℓk hx
  have hSℓ_nonneg : 0 ≤ ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ :=
    sum_nonneg fun i hi ↦ by
      have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast ((mem_range.mp hi).trans_le hℓk)
      exact inv_nonneg.mpr (by linarith)
  have hprod_mul : ((ℓ : ℝ) * (Ring.choose x ℓ / (n.choose ℓ : ℝ))) *
      ((k : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹) ≤
      ((k : ℝ) * (Ring.choose x k / (n.choose k : ℝ))) *
        ((ℓ : ℝ) * ∑ i ∈ range k, (x - (i : ℝ))⁻¹) :=
    mul_le_mul hratio hsum (mul_nonneg hk_pos.le hSℓ_nonneg)
      (mul_nonneg hk_pos.le hA_pos.le)
  have hℓk_pos : 0 < (ℓ : ℝ) * (k : ℝ) := mul_pos hℓ_pos hk_pos
  nlinarith

private lemma sliceDiff_deriv_neg {k ℓ n : ℕ} {x₀ x : ℝ} (hℓ₁ : 1 ≤ ℓ) (hℓk_lt : ℓ < k)
    (hkn : k < n) (hx₀Lo : (k : ℝ) ≤ x₀) (hx₀_x : x₀ < x)
    (hcond : Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤
      ((k : ℝ) / (ℓ : ℝ)) * (Ring.choose x₀ k / (n.choose k : ℝ))) :
    (Ring.choose x ℓ / (n.choose ℓ : ℝ)) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ -
      (Ring.choose x k / (n.choose k : ℝ)) * ∑ i ∈ range k, (x - (i : ℝ))⁻¹ < 0 := by
  have hℓk : ℓ ≤ k := hℓk_lt.le
  have hk₁ : 1 ≤ k := hℓ₁.trans hℓk
  have hx : (k : ℝ) ≤ x := hx₀Lo.trans hx₀_x.le
  have hx₀_ℓ : ((ℓ - 1 : ℕ) : ℝ) < x₀ := by
    have : ((ℓ - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : ℓ - 1 < k)
    exact this.trans_le hx₀Lo
  have hx_ℓ : ((ℓ - 1 : ℕ) : ℝ) < x := hx₀_ℓ.trans hx₀_x
  have hx_k : ((k - 1 : ℕ) : ℝ) < x := by
    have : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
    exact this.trans_le hx
  have hB₀_pos : 0 < Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) :=
    div_pos (Ring.choose_real_pos_of_sub_one_lt hℓ₁ hx₀_ℓ)
      (by exact_mod_cast Nat.choose_pos (hℓk.trans hkn.le))
  have hB_pos : 0 < Ring.choose x ℓ / (n.choose ℓ : ℝ) :=
    div_pos (Ring.choose_real_pos_of_sub_one_lt hℓ₁ hx_ℓ)
      (by exact_mod_cast Nat.choose_pos (hℓk.trans hkn.le))
  have hA_pos : 0 < Ring.choose x k / (n.choose k : ℝ) :=
    div_pos (Ring.choose_real_pos_of_sub_one_lt hk₁ hx_k) (by exact_mod_cast Nat.choose_pos hkn.le)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ₁
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk₁
  have hprod_lt :
      (Ring.choose x₀ k / (n.choose k : ℝ)) / (Ring.choose x₀ ℓ / (n.choose ℓ : ℝ)) <
        (Ring.choose x k / (n.choose k : ℝ)) / (Ring.choose x ℓ / (n.choose ℓ : ℝ)) := by
    rw [ratio_choose_div_choose_eq_prod hℓ₁ hℓk hkn hx₀Lo,
      ratio_choose_div_choose_eq_prod hℓ₁ hℓk hkn hx]
    refine prod_lt_prod_of_nonempty₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      ⟨ℓ, mem_Ico.mpr ⟨le_rfl, hℓk_lt⟩⟩
    · have hi_k : (i : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Ico.mp hi).2
      have hi_n : (i : ℝ) < (n : ℝ) := by exact_mod_cast ((mem_Ico.mp hi).2.trans hkn)
      exact div_pos (by linarith) (by linarith)
    · have hi_n : (i : ℝ) < (n : ℝ) := by exact_mod_cast ((mem_Ico.mp hi).2.trans hkn)
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hratio₀ : (ℓ : ℝ) / (k : ℝ) ≤
      (Ring.choose x₀ k / (n.choose k : ℝ)) / (Ring.choose x₀ ℓ / (n.choose ℓ : ℝ)) := by
    rw [le_div_iff₀ hB₀_pos]
    have hmul := mul_le_mul_of_nonneg_left hcond (div_nonneg hℓ_pos.le hk_pos.le)
    have h1 : (ℓ : ℝ) / (k : ℝ) * ((k : ℝ) / (ℓ : ℝ) * (Ring.choose x₀ k / (n.choose k : ℝ))) =
        Ring.choose x₀ k / (n.choose k : ℝ) := by field_simp
    linarith
  have hratio : (ℓ : ℝ) * (Ring.choose x ℓ / (n.choose ℓ : ℝ)) <
      (k : ℝ) * (Ring.choose x k / (n.choose k : ℝ)) := by
    have h := hratio₀.trans_lt hprod_lt
    rw [div_lt_div_iff₀ hk_pos hB_pos, mul_comm _ (k : ℝ)] at h
    exact h
  have hsum := mul_sum_inv_range_le hℓk hx
  have hSℓ_pos : 0 < ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹ :=
    sum_pos (fun i hi ↦ by
      have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast ((mem_range.mp hi).trans_le hℓk)
      exact inv_pos.mpr (by linarith)) ⟨0, mem_range.mpr hℓ₁⟩
  have hprod_mul : ((ℓ : ℝ) * (Ring.choose x ℓ / (n.choose ℓ : ℝ))) *
      ((k : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹) <
      ((k : ℝ) * (Ring.choose x k / (n.choose k : ℝ))) *
        ((ℓ : ℝ) * ∑ i ∈ range k, (x - (i : ℝ))⁻¹) := by
    calc ((ℓ : ℝ) * (Ring.choose x ℓ / (n.choose ℓ : ℝ))) *
            ((k : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹)
        < ((k : ℝ) * (Ring.choose x k / (n.choose k : ℝ))) *
            ((k : ℝ) * ∑ i ∈ range ℓ, (x - (i : ℝ))⁻¹) :=
          mul_lt_mul_of_pos_right hratio (mul_pos hk_pos hSℓ_pos)
      _ ≤ ((k : ℝ) * (Ring.choose x k / (n.choose k : ℝ))) *
            ((ℓ : ℝ) * ∑ i ∈ range k, (x - (i : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hsum (mul_pos hk_pos hA_pos).le
  have hℓk_pos : 0 < (ℓ : ℝ) * (k : ℝ) := mul_pos hℓ_pos hk_pos
  nlinarith

/-- Monotone different-slices inequality: for integers `1 ≤ ℓ ≤ k < n` and real `x₀ ∈ [k, n - 1]`
satisfying `Ring.choose x₀ ℓ / n.choose ℓ ≤ (k / ℓ) * (Ring.choose x₀ k / n.choose k)`,
we have `Ring.choose x₀ k / n.choose k + (k - ℓ) / n ≤ Ring.choose x₀ ℓ / n.choose ℓ`. -/
theorem choose_div_choose_add_le_choose_div_choose {k ℓ n : ℕ} {x₀ : ℝ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k < n) (hx₀Lo : (k : ℝ) ≤ x₀)
    (hx₀Hi : x₀ ≤ (n : ℝ) - 1)
    (hcond : Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤
      ((k : ℝ) / (ℓ : ℝ)) * (Ring.choose x₀ k / (n.choose k : ℝ))) :
    Ring.choose x₀ k / (n.choose k : ℝ) + ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) ≤
      Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) := by
  let f : ℝ → ℝ :=
    fun t ↦ Ring.choose t ℓ / (n.choose ℓ : ℝ) - Ring.choose t k / (n.choose k : ℝ)
  let f' : ℝ → ℝ := fun t ↦
    (Ring.choose t ℓ / (n.choose ℓ : ℝ)) * ∑ i ∈ range ℓ, (t - (i : ℝ))⁻¹ -
      (Ring.choose t k / (n.choose k : ℝ)) * ∑ i ∈ range k, (t - (i : ℝ))⁻¹
  have hcont : ContinuousOn f (Set.Icc x₀ ((n : ℝ) - 1)) :=
    (((Ring.continuous_choose_real ℓ).div_const _).sub
      ((Ring.continuous_choose_real k).div_const _)).continuousOn
  have hanti : AntitoneOn f (Set.Icc x₀ ((n : ℝ) - 1)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc x₀ ((n : ℝ) - 1)) hcont
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (sliceDiff_hasDerivAt hℓ₁ hℓk (hx₀Lo.trans hx.1.le)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact sliceDiff_deriv_nonpos hℓ₁ hℓk hkn hx₀Lo hx.1.le hcond
  have hle := hanti (Set.left_mem_Icc.mpr hx₀Hi) (Set.right_mem_Icc.mpr hx₀Hi) hx₀Hi
  have hf_end : f ((n : ℝ) - 1) = ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) :=
    choose_div_choose_sub_at_sub_one hℓk hkn
  dsimp only [f] at hle
  linarith

/-- Strict different-slices inequality: for integers `1 ≤ ℓ < k < n` and real `x₀ ∈ [k, n - 1)`
satisfying `Ring.choose x₀ ℓ / n.choose ℓ ≤ (k / ℓ) * (Ring.choose x₀ k / n.choose k)`,
we have `Ring.choose x₀ k / n.choose k + (k - ℓ) / n < Ring.choose x₀ ℓ / n.choose ℓ`. -/
theorem choose_div_choose_add_lt_of_lt {k ℓ n : ℕ} {x₀ : ℝ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk_lt : ℓ < k) (hkn : k < n) (hx₀Lo : (k : ℝ) ≤ x₀)
    (hx₀Lt : x₀ < (n : ℝ) - 1)
    (hcond : Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤
      ((k : ℝ) / (ℓ : ℝ)) * (Ring.choose x₀ k / (n.choose k : ℝ))) :
    Ring.choose x₀ k / (n.choose k : ℝ) + ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) <
      Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) := by
  let f : ℝ → ℝ :=
    fun t ↦ Ring.choose t ℓ / (n.choose ℓ : ℝ) - Ring.choose t k / (n.choose k : ℝ)
  let f' : ℝ → ℝ := fun t ↦
    (Ring.choose t ℓ / (n.choose ℓ : ℝ)) * ∑ i ∈ range ℓ, (t - (i : ℝ))⁻¹ -
      (Ring.choose t k / (n.choose k : ℝ)) * ∑ i ∈ range k, (t - (i : ℝ))⁻¹
  have hcont : ContinuousOn f (Set.Icc x₀ ((n : ℝ) - 1)) :=
    (((Ring.continuous_choose_real ℓ).div_const _).sub
      ((Ring.continuous_choose_real k).div_const _)).continuousOn
  have hanti : StrictAntiOn f (Set.Icc x₀ ((n : ℝ) - 1)) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := f') (convex_Icc x₀ ((n : ℝ) - 1)) hcont
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      exact (sliceDiff_hasDerivAt hℓ₁ hℓk_lt.le (hx₀Lo.trans hx.1.le)).hasDerivWithinAt
    · rw [interior_Icc] at hx
      exact sliceDiff_deriv_neg hℓ₁ hℓk_lt hkn hx₀Lo hx.1 hcond
  have hlt := hanti (Set.left_mem_Icc.mpr hx₀Lt.le) (Set.right_mem_Icc.mpr hx₀Lt.le) hx₀Lt
  have hf_end : f ((n : ℝ) - 1) = ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) :=
    choose_div_choose_sub_at_sub_one hℓk_lt.le hkn
  dsimp only [f] at hlt
  linarith

/-- Equality characterization in the different-slices inequality: for integers `1 ≤ ℓ ≤ k < n`
and real `x₀ ∈ [k, n - 1]` satisfying
`Ring.choose x₀ ℓ / n.choose ℓ ≤ (k / ℓ) * (Ring.choose x₀ k / n.choose k)`, equality
`Ring.choose x₀ ℓ / n.choose ℓ = Ring.choose x₀ k / n.choose k + (k - ℓ) / n` holds iff either
`ℓ = k`, or `ℓ < k` and `x₀ = n - 1`. -/
theorem choose_div_choose_eq_iff {k ℓ n : ℕ} {x₀ : ℝ}
    (hℓ₁ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k < n) (hx₀Lo : (k : ℝ) ≤ x₀)
    (hx₀Hi : x₀ ≤ (n : ℝ) - 1)
    (hcond : Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) ≤
      ((k : ℝ) / (ℓ : ℝ)) * (Ring.choose x₀ k / (n.choose k : ℝ))) :
    Ring.choose x₀ ℓ / (n.choose ℓ : ℝ) =
      Ring.choose x₀ k / (n.choose k : ℝ) + ((k : ℝ) - (ℓ : ℝ)) / (n : ℝ) ↔
      ℓ = k ∨ (ℓ < k ∧ x₀ = (n : ℝ) - 1) := by
  constructor
  · intro heq
    rcases eq_or_lt_of_le hℓk with rfl | hℓk_lt
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hx₀Hi with rfl | hx₀Lt
      · exact Or.inr ⟨hℓk_lt, rfl⟩
      · have hlt := choose_div_choose_add_lt_of_lt hℓ₁ hℓk_lt hkn hx₀Lo hx₀Lt hcond
        linarith
  · rintro (rfl | ⟨_, rfl⟩)
    · simp
    · have hend := choose_div_choose_sub_at_sub_one hℓk hkn
      linarith

end DifferentSlices

/-! ### 3. Concrete positive, strictness, and equality witnesses -/

section Witnesses

/-- Concrete positive, strictness, and equality witnesses for the slice inequalities:
1. `binom_margin_ge_div_of_two_mul_le` holds strictly at `(k, ℓ, s) = (2, 1, 4)` (`18 < 24`).
2. `binom_margin_ge_choose_of_lt_two_mul` holds strictly at `(k, ℓ, s) = (3, 2, 8)`
   (`70070 / 81 < 1924`).
3. `choose_div_choose_add_lt_of_lt` holds at `(k, ℓ, n, x₀) = (2, 1, 4, 5 / 2)` (with equality in
   `hcond`, `5 / 8 ≤ 5 / 8`, and strict inequality `9 / 16 < 5 / 8`).
4. `choose_div_choose_eq_iff` holds with equality at `(k, ℓ, n, x₀) = (2, 1, 4, 3)`. -/
theorem exists_sliceInequalities_witnesses :
    ((1 : ℝ) / (2 : ℝ)) * ((2 * 4 + 1).choose 2 : ℝ) <
        ((4 : ℝ) + 1) * ((2 * 4 + 1 - 1).choose 2 : ℝ) -
          (4 : ℝ) * ((2 * 4 + 1).choose 2 : ℝ) + ((2 * 4).choose 2 : ℝ) ∧
      Ring.choose ((1 - 1 / (3 : ℝ)) * ((3 * 8 + 2 : ℕ) : ℝ) + 1) 3 <
        ((8 : ℝ) + 1) * ((3 * 8 + 2 - 1).choose 3 : ℝ) -
          (8 : ℝ) * ((3 * 8 + 2).choose 3 : ℝ) + ((3 * 8).choose 3 : ℝ) ∧
      (Ring.choose (5 / 2 : ℝ) 1 / ((4 : ℕ).choose 1 : ℝ) ≤
          ((2 : ℝ) / (1 : ℝ)) * (Ring.choose (5 / 2 : ℝ) 2 / ((4 : ℕ).choose 2 : ℝ)) ∧
        Ring.choose (5 / 2 : ℝ) 2 / ((4 : ℕ).choose 2 : ℝ) + ((2 : ℝ) - (1 : ℝ)) / (4 : ℝ) <
          Ring.choose (5 / 2 : ℝ) 1 / ((4 : ℕ).choose 1 : ℝ)) ∧
      (Ring.choose (3 : ℝ) 1 / ((4 : ℕ).choose 1 : ℝ) ≤
          ((2 : ℝ) / (1 : ℝ)) * (Ring.choose (3 : ℝ) 2 / ((4 : ℕ).choose 2 : ℝ)) ∧
        Ring.choose (3 : ℝ) 1 / ((4 : ℕ).choose 1 : ℝ) =
          Ring.choose (3 : ℝ) 2 / ((4 : ℕ).choose 2 : ℝ) + ((2 : ℝ) - (1 : ℝ)) / (4 : ℝ)) := by
  have hc9 : (2 * 4 + 1).choose 2 = 36 := by decide
  have hc8 : (2 * 4).choose 2 = 28 := by decide
  have hc25 : (3 * 8 + 2 - 1).choose 3 = 2300 := by decide
  have hc26 : (3 * 8 + 2).choose 3 = 2600 := by decide
  have hc24 : (3 * 8).choose 3 = 2024 := by decide
  have hc41 : (4 : ℕ).choose 1 = 4 := by decide
  have hc42 : (4 : ℕ).choose 2 = 6 := by decide
  have hrch3 : Ring.choose ((1 - 1 / (3 : ℝ)) * ((3 * 8 + 2 : ℕ) : ℝ) + 1) 3 = 70070 / 81 := by
    rw [Ring.choose_real_eq_prod]
    simp [prod_range_succ, Nat.factorial]
    norm_num
  have hrch52_1 : Ring.choose (5 / 2 : ℝ) 1 = 5 / 2 := Ring.choose_one_right _
  have hrch52_2 : Ring.choose (5 / 2 : ℝ) 2 = 15 / 8 := by
    rw [Ring.choose_real_eq_prod]
    simp [prod_range_succ, Nat.factorial]
    norm_num
  have hcond_52 : Ring.choose (5 / 2 : ℝ) 1 / ((4 : ℕ).choose 1 : ℝ) ≤
      ((2 : ℝ) / (1 : ℝ)) * (Ring.choose (5 / 2 : ℝ) 2 / ((4 : ℕ).choose 2 : ℝ)) := by
    rw [hrch52_1, hrch52_2, hc41, hc42]
    norm_num
  have hrch3_1 : Ring.choose (3 : ℝ) 1 = 3 := Ring.choose_one_right _
  have hrch3_2 : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]
    norm_num
  have hcond_3 : Ring.choose (3 : ℝ) 1 / ((4 : ℕ).choose 1 : ℝ) ≤
      ((2 : ℝ) / (1 : ℝ)) * (Ring.choose (3 : ℝ) 2 / ((4 : ℕ).choose 2 : ℝ)) := by
    rw [hrch3_1, hrch3_2, hc41, hc42]
    norm_num
  refine ⟨?_, ?_, ⟨hcond_52, ?_⟩, ⟨hcond_3, ?_⟩⟩
  · rw [hc9, hc8]
    norm_num
  · rw [hrch3, hc25, hc26, hc24]
    norm_num
  · simpa using choose_div_choose_add_lt_of_lt (k := 2) (ℓ := 1) (n := 4) (x₀ := 5 / 2)
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by simpa using hcond_52)
  · simpa using (choose_div_choose_eq_iff (k := 2) (ℓ := 1) (n := 4) (x₀ := 3)
      (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by simpa using hcond_3)).mpr
      (Or.inr ⟨by omega, by norm_num⟩)

end Witnesses

end Papers.arxiv_2202_10365
