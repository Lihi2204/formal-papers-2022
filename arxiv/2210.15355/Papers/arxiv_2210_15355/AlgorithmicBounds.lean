module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheryl E. Praeger, Enoch Suleiman, "On the
   proportion of elements of prime order in finite symmetric groups", arXiv:2210.15355,
   https://arxiv.org/abs/2210.15355. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2210_15355.Asymptotics
public import Papers.arxiv_2210_15355.PRegularProduct
public import Papers.arxiv_2210_15355.Recurrence

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Algorithmic Proportion Bounds in $S_n$

This module formalizes the explicit proportion bounds and comparisons discussed in Section 1.2
of the paper under only standard Lean axioms:

1. Explicit sandwich bounds $(4 m^{1/p})^{-1} < s_{\neg p}(m) < 3 m^{-1/p}$ for $m \ge 1$ and the
   resulting pre-$p$-cycle bounds $(4 p (n - p)^{1/p})^{-1} < \mathrm{pre}_p(n) <
   3 / (p (n - p)^{1/p})$ for $p < n$.
2. Exact characterization of when pre-$p$-cycles strictly outnumber $p$-cycles (`pCycleProp <
   prePCycleProp`), the boundary equality $\mathrm{cyc}_2(4) = \mathrm{pre}_2(4)$, and the
   factorial-ratio lower bound $\mathrm{pre}_p(n) / \mathrm{cyc}_p(n) > (n - p)! /
   (4 (n - p)^{1/p})$.
3. The $p$-singular lower bound $1 - s_{\neg p}(n) > 1 - 3 n^{-1/p}$, exact characterization of
   strict containment $\rho_p(n) < 1 - s_{\neg p}(n)$, and the comparison
   $\rho_p(n) \le 1/p < 1 - 3 n^{-1/p} < 1 - s_{\neg p}(n)$ combining Theorem 1 with the
   $p$-singular bound (valid for $n > (3p / (p - 1))^p$, in particular $n > 6^p$).
4. Note on the line-106 citation of `[BLNPS, Theorem 5.1]`: every subset proportion in $S_n$ is
   strictly less than $0.318 n^{1/2}$ for all $n \ge 10$ (the cited theorem in `[BLNPS]` has the
   negative exponent $0.318 n^{-1/2}$).

## Main declarations

- `Papers.arxiv_2210_15355.inv_four_mul_rpow_lt_pRegularProp`,
  `Papers.arxiv_2210_15355.pRegularProp_lt_three_mul_rpow`,
  `Papers.arxiv_2210_15355.prePCycleProp_bounds`: explicit sandwich bounds on $s_{\neg p}(m)$
  and $\mathrm{pre}_p(n)$.
- `Papers.arxiv_2210_15355.pCycleProp_two_four_eq_prePCycleProp_two_four`,
  `Papers.arxiv_2210_15355.pCycleProp_lt_prePCycleProp_iff`,
  `Papers.arxiv_2210_15355.pCycleProp_lt_prePCycleProp`,
  `Papers.arxiv_2210_15355.div_pCycleProp_prePCycleProp_gt`: pre-$p$-cycle vs $p$-cycle
  comparisons.
- `Papers.arxiv_2210_15355.pSingularProp_gt_one_sub_three_mul`,
  `Papers.arxiv_2210_15355.primeOrderProp_lt_pSingularProp_iff`,
  `Papers.arxiv_2210_15355.primeOrderProp_lt_one_sub_three_mul_lt_pSingularProp`,
  `Papers.arxiv_2210_15355.primeOrderProp_lt_pSingularProp_of_six_pow`: $p$-singular bounds and
  comparisons with $\rho_p(n)$.
- `Papers.arxiv_2210_15355.proportion_lt_coeff_sqrt_of_ten_le`,
  `Papers.arxiv_2210_15355.blnpsTranspositionElements`,
  `Papers.arxiv_2210_15355.blnpsTranspositionProp`,
  `Papers.arxiv_2210_15355.not_blnps_positive_exponent_bound`,
  `Papers.arxiv_2210_15355.blnps_transpositionProp_ge`: refutation of the $0.318 n^{1/2}$
  exponent typo and full proof of the repaired `[BLNPS, Theorem 5.1]` lower bound
  $0.318 n^{-1/2}$.
- `Papers.arxiv_2210_15355.tendsto_pSingularProp_atTop`,
  `Papers.arxiv_2210_15355.tendsto_pSingularProp_div_primeOrderProp_atTop`: asymptotic density
  $1 - s_{\neg p}(n) \to 1$ and divergence $(1 - s_{\neg p}(n)) / \rho_p(n) \to +\infty$.

## Source correspondence

All references are to `main.tex` (`arXiv:2210.15355v1`),
Section 1.2 (`\label{sec:algs}`, lines 100–116):
- Line 106 (`[BLNPS, Theorem 5.1]` exponent-sign check and repaired lower bound):
  `proportion_lt_coeff_sqrt_of_ten_le`, `blnpsTranspositionElements`,
  `blnpsTranspositionProp`, `not_blnps_positive_exponent_bound`, `blnps_transpositionProp_ge`.
- Lines 109–111 (`[BLNPS, Theorem 2.3b]`, `[LNP09, Lemma 4.2]`, `[NPP10, Lemma 3.1(i)]`):
  `inv_four_mul_rpow_lt_pRegularProp`, `pRegularProp_lt_three_mul_rpow`, `prePCycleProp_bounds`.
- Line 112 (pre-$p$-cycles vs $p$-cycles): `pCycleProp_two_four_eq_prePCycleProp_two_four`,
  `pCycleProp_lt_prePCycleProp_iff`, `pCycleProp_lt_prePCycleProp`,
  `div_pCycleProp_prePCycleProp_gt`.
- Lines 114–115 ($p$-singular proportion vs $\rho_p(n)$): `pSingularProp_gt_one_sub_three_mul`,
  `primeOrderProp_lt_pSingularProp_iff`,
  `primeOrderProp_lt_one_sub_three_mul_lt_pSingularProp`,
  `primeOrderProp_lt_pSingularProp_of_six_pow`, `tendsto_pSingularProp_atTop`,
  `tendsto_pSingularProp_div_primeOrderProp_atTop`.
-/

public section

namespace Papers.arxiv_2210_15355

open Equiv (Perm)

section ExplicitProductBounds

private lemma nat_lt_three_pow (p : ℕ) : p < 3 ^ p := by
  induction p with
  | zero => decide
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · decide
    · calc k + 1 ≤ 2 * k := by omega
        _ < 2 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_right _ (by decide)
        _ = 3 ^ (k + 1) := (pow_succ' 3 k).symm

private lemma rpow_inv_lt_three {p : ℕ} (hp : p.Prime) : (p : ℝ) ^ ((p : ℝ)⁻¹) < 3 := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg hp_pos.le _) (by norm_num : (0 : ℝ) ≤ 3) hp_pos,
    ← Real.rpow_mul hp_pos.le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one, Real.rpow_natCast]
  exact_mod_cast nat_lt_three_pow p

private lemma log_succ_le_harmonic (k : ℕ) :
    Real.log ((k + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 k, ((j : ℝ))⁻¹ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
        ((m + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.log_div hm2_pos.ne' hm1_pos.ne']
      have hdiv_pos : 0 < ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hm2_pos hm1_pos
      have hle := Real.log_le_sub_one_of_pos hdiv_pos
      have heq : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        field_simp [hm1_pos.ne']
        ring
      rwa [heq] at hle
    linarith

private lemma lower_prod_bound {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) :
    1 - (p : ℝ)⁻¹ ≤
      (k : ℝ) ^ ((p : ℝ)⁻¹) * ∏ j ∈ Finset.Icc 1 k, (1 - (((j * p : ℕ) : ℝ))⁻¹) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp only [zero_add, Nat.cast_one, Real.one_rpow, one_mul, Finset.Icc_self,
        Finset.prod_singleton, le_refl]
    · have hm1 : 1 ≤ m := hm
      have ih_m := ih hm1
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hstep_pos : 0 ≤ 1 - (((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹) := by
        have h1 : (1 : ℝ) ≤ (((m + 1 : ℕ) * p : ℕ) : ℝ) := by
          exact_mod_cast (by have := hp.two_le; nlinarith : 1 ≤ (m + 1) * p)
        have h2 : (((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹) ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      have hratio : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ ((p : ℝ)⁻¹) ≤
          1 - (((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹) := by
        rw [← pow_le_pow_iff_left₀ (by positivity) hstep_pos hp.ne_zero]
        have hlhs : (((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ ((p : ℝ)⁻¹)) ^ p =
            (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne',
            Real.rpow_one]
        have hrhs : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
            (1 - (((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹)) ^ p := by
          have hx_ge : (-2 : ℝ) ≤ -(((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹) := by
            have h1 : (1 : ℝ) ≤ (((m + 1 : ℕ) * p : ℕ) : ℝ) := by
              exact_mod_cast (by have := hp.two_le; nlinarith : 1 ≤ (m + 1) * p)
            have h2 : (((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹) ≤ 1 := inv_le_one_of_one_le₀ h1
            linarith
          have hbern := one_add_mul_le_pow hx_ge p
          have heq_l : 1 + (p : ℝ) * -(((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹) =
              (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
            push_cast
            field_simp [hp_pos.ne', hm1_pos.ne']
            ring
          rw [← heq_l, sub_eq_add_neg]
          exact hbern
        rwa [hlhs]
      have hrpow_mul : (m : ℝ) ^ ((p : ℝ)⁻¹) ≤
          ((m + 1 : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) * (1 - (((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹)) := by
        have heq_m : (m : ℝ) ^ ((p : ℝ)⁻¹) =
            ((m + 1 : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ ((p : ℝ)⁻¹) := by
          rw [Real.div_rpow hm_pos.le hm1_pos.le]
          field_simp [(Real.rpow_pos_of_pos hm1_pos _).ne']
        rw [heq_m]
        gcongr
      have hprod_pos : 0 ≤ ∏ j ∈ Finset.Icc 1 m, (1 - (((j * p : ℕ) : ℝ))⁻¹) := by
        refine Finset.prod_nonneg fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have h1 : (1 : ℝ) ≤ ((j * p : ℕ) : ℝ) := by
          exact_mod_cast (by have := hp.two_le; nlinarith : 1 ≤ j * p)
        have h2 : (((j * p : ℕ) : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
      calc 1 - (p : ℝ)⁻¹
        _ ≤ (m : ℝ) ^ ((p : ℝ)⁻¹) * ∏ j ∈ Finset.Icc 1 m, (1 - (((j * p : ℕ) : ℝ))⁻¹) := ih_m
        _ ≤ (((m + 1 : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) * (1 - (((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹))) *
              ∏ j ∈ Finset.Icc 1 m, (1 - (((j * p : ℕ) : ℝ))⁻¹) := by
          gcongr
        _ = ((m + 1 : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) *
              ((∏ j ∈ Finset.Icc 1 m, (1 - (((j * p : ℕ) : ℝ))⁻¹)) *
                (1 - (((((m + 1 : ℕ) * p : ℕ) : ℝ))⁻¹))) := by
          ring

/-- **Lower bound for $s_{\neg p}(m)$** (`[BLNPS, Theorem 2.3b]`, `[LNP09, Lemma 4.2]`,
`main.tex` line 110): for every prime $p$ and $m \ge 1$,
$$\frac{1}{4 m^{1/p}} < s_{\neg p}(m).$$ -/
theorem inv_four_mul_rpow_lt_pRegularProp {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    ((4 : ℝ) * (m : ℝ) ^ ((p : ℝ)⁻¹))⁻¹ < (pRegularProp p m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hrpow_pos : 0 < (m : ℝ) ^ ((p : ℝ)⁻¹) := Real.rpow_pos_of_pos hm_pos _
  rw [pRegularProp_eq_prod hp m]
  push_cast
  rcases lt_or_ge m p with hlt | hle
  · rw [Nat.div_eq_of_lt hlt]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty]
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hrpow_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((p : ℝ)⁻¹) := Real.one_le_rpow hm_ge1 (by positivity)
    have h4_ge : (4 : ℝ) ≤ 4 * (m : ℝ) ^ ((p : ℝ)⁻¹) := by linarith
    have hinv_le : ((4 : ℝ) * (m : ℝ) ^ ((p : ℝ)⁻¹))⁻¹ ≤ 4⁻¹ := inv_anti₀ (by positivity) h4_ge
    linarith
  · have hk_pos : 1 ≤ m / p := Nat.div_pos hle hp.pos
    have hlow := lower_prod_bound hp (m / p) hk_pos
    have hp_half : (1 : ℝ) / 2 ≤ 1 - (p : ℝ)⁻¹ := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      linarith
    have hk_le : ((m / p : ℕ) : ℝ) ≤ (m : ℝ) / p := by
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self m p
    have hk_rpow_le : ((m / p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) ≤ ((m : ℝ) / p) ^ ((p : ℝ)⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le (by positivity)
    have hp_rpow_gt1 : 1 < (p : ℝ) ^ ((p : ℝ)⁻¹) :=
      Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by positivity)
    have hdiv_rpow : ((m : ℝ) / p) ^ ((p : ℝ)⁻¹) =
        (m : ℝ) ^ ((p : ℝ)⁻¹) / (p : ℝ) ^ ((p : ℝ)⁻¹) :=
      Real.div_rpow hm_pos.le hp_pos.le _
    have hk_rpow_pos : 0 < ((m / p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk_pos) _
    have hprod_lb : (2 : ℝ)⁻¹ * (((m / p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹))⁻¹ ≤
        ∏ j ∈ Finset.Icc 1 (m / p), (1 - ((j : ℝ) * p)⁻¹) := by
      have h1 : (2 : ℝ)⁻¹ ≤ ((m / p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) *
          ∏ j ∈ Finset.Icc 1 (m / p), (1 - ((j : ℝ) * p)⁻¹) := by
        simpa [Nat.cast_mul] using hp_half.trans hlow
      rw [← div_eq_mul_inv, div_le_iff₀ hk_rpow_pos]
      linarith
    have hk_inv_gt : (m : ℝ) ^ (-(p : ℝ)⁻¹) < (((m / p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹))⁻¹ := by
      rw [Real.rpow_neg hm_pos.le]
      have h1 : ((m / p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) < (m : ℝ) ^ ((p : ℝ)⁻¹) := by
        calc ((m / p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹)
          _ ≤ ((m : ℝ) / p) ^ ((p : ℝ)⁻¹) := hk_rpow_le
          _ = (m : ℝ) ^ ((p : ℝ)⁻¹) / (p : ℝ) ^ ((p : ℝ)⁻¹) := hdiv_rpow
          _ < (m : ℝ) ^ ((p : ℝ)⁻¹) / 1 := by gcongr
          _ = (m : ℝ) ^ ((p : ℝ)⁻¹) := div_one _
      exact inv_strictAnti₀ hk_rpow_pos h1
    calc ((4 : ℝ) * (m : ℝ) ^ ((p : ℝ)⁻¹))⁻¹
      _ = 4⁻¹ * (m : ℝ) ^ (-(p : ℝ)⁻¹) := by rw [mul_inv, Real.rpow_neg hm_pos.le]
      _ < 2⁻¹ * (m : ℝ) ^ (-(p : ℝ)⁻¹) := by
        have hpos : 0 < (m : ℝ) ^ (-(p : ℝ)⁻¹) := Real.rpow_pos_of_pos hm_pos _
        linarith
      _ < 2⁻¹ * (((m / p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹))⁻¹ := by gcongr
      _ ≤ ∏ j ∈ Finset.Icc 1 (m / p), (1 - ((j : ℝ) * p)⁻¹) := hprod_lb

/-- **Upper bound for $s_{\neg p}(m)$** (`[BLNPS, Theorem 2.3b]`, `[NPP10, Lemma 3.1(i)]`,
`main.tex` lines 110 and 114): for every prime $p$ and $m \ge 1$,
$$s_{\neg p}(m) < \frac{3}{m^{1/p}}.$$ -/
theorem pRegularProp_lt_three_mul_rpow {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    (pRegularProp p m : ℝ) < 3 / (m : ℝ) ^ ((p : ℝ)⁻¹) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hrpow_pos : 0 < (m : ℝ) ^ ((p : ℝ)⁻¹) := Real.rpow_pos_of_pos hm_pos _
  rw [pRegularProp_eq_prod hp m]
  push_cast
  rcases lt_or_ge m p with hlt | hle
  · rw [Nat.div_eq_of_lt hlt]
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.prod_empty]
    have hm_rpow : (m : ℝ) ^ ((p : ℝ)⁻¹) < (p : ℝ) ^ ((p : ℝ)⁻¹) :=
      Real.rpow_lt_rpow hm_pos.le (by exact_mod_cast hlt) (by positivity)
    have h3 : (m : ℝ) ^ ((p : ℝ)⁻¹) < 3 := hm_rpow.trans (rpow_inv_lt_three hp)
    rw [lt_div_iff₀ hrpow_pos, one_mul]
    exact h3
  · have hterm_le : ∀ j ∈ Finset.Icc 1 (m / p),
        1 - ((j : ℝ) * p)⁻¹ ≤ Real.exp (-((j : ℝ) * p)⁻¹) := fun j _ ↦ by
      linarith [Real.add_one_le_exp (-((j : ℝ) * p)⁻¹)]
    have hterm_nn : ∀ j ∈ Finset.Icc 1 (m / p), 0 ≤ 1 - ((j : ℝ) * p)⁻¹ := fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have h1 : (1 : ℝ) ≤ (j : ℝ) * p := by
        exact_mod_cast (by have := hp.two_le; nlinarith : 1 ≤ j * p)
      have h2 : ((j : ℝ) * p)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
      linarith
    have hprod_le : ∏ j ∈ Finset.Icc 1 (m / p), (1 - ((j : ℝ) * p)⁻¹) ≤
        ∏ j ∈ Finset.Icc 1 (m / p), Real.exp (-((j : ℝ) * p)⁻¹) :=
      Finset.prod_le_prod₀ hterm_nn hterm_le
    have hprod_exp : ∏ j ∈ Finset.Icc 1 (m / p), Real.exp (-((j : ℝ) * p)⁻¹) =
        Real.exp (-(p : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (m / p), ((j : ℝ))⁻¹) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_inv]
      ring
    have hlog_le := log_succ_le_harmonic (m / p)
    have hexp_le : Real.exp (-(p : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (m / p), ((j : ℝ))⁻¹) ≤
        Real.exp (-(p : ℝ)⁻¹ * Real.log ((m / p + 1 : ℕ) : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hlog_le (neg_nonpos.mpr (by positivity))
    have hm1_pos : (0 : ℝ) < ((m / p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hrpow_eq : Real.exp (-(p : ℝ)⁻¹ * Real.log ((m / p + 1 : ℕ) : ℝ)) =
        ((m / p + 1 : ℕ) : ℝ) ^ (-(p : ℝ)⁻¹) := by
      rw [Real.rpow_def_of_pos hm1_pos]
      congr 1
      ring
    have hm_lt_succ : (m : ℝ) / p < ((m / p + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hp_pos, mul_comm]
      exact_mod_cast Nat.lt_mul_div_succ m hp.pos
    have hrpow_lt : ((m / p + 1 : ℕ) : ℝ) ^ (-(p : ℝ)⁻¹) < ((m : ℝ) / p) ^ (-(p : ℝ)⁻¹) := by
      rw [Real.rpow_neg hm1_pos.le, Real.rpow_neg (div_pos hm_pos hp_pos).le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos (div_pos hm_pos hp_pos) _)
        (Real.rpow_lt_rpow (div_pos hm_pos hp_pos).le hm_lt_succ (by positivity))
    have hdiv_rpow : ((m : ℝ) / p) ^ (-(p : ℝ)⁻¹) =
        (p : ℝ) ^ ((p : ℝ)⁻¹) / (m : ℝ) ^ ((p : ℝ)⁻¹) := by
      rw [Real.rpow_neg (div_pos hm_pos hp_pos).le, Real.div_rpow hm_pos.le hp_pos.le, inv_div]
    calc ∏ j ∈ Finset.Icc 1 (m / p), (1 - ((j : ℝ) * p)⁻¹)
      _ ≤ ∏ j ∈ Finset.Icc 1 (m / p), Real.exp (-((j : ℝ) * p)⁻¹) := hprod_le
      _ = Real.exp (-(p : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 (m / p), ((j : ℝ))⁻¹) := hprod_exp
      _ ≤ Real.exp (-(p : ℝ)⁻¹ * Real.log ((m / p + 1 : ℕ) : ℝ)) := hexp_le
      _ = ((m / p + 1 : ℕ) : ℝ) ^ (-(p : ℝ)⁻¹) := hrpow_eq
      _ < ((m : ℝ) / p) ^ (-(p : ℝ)⁻¹) := hrpow_lt
      _ = (p : ℝ) ^ ((p : ℝ)⁻¹) / (m : ℝ) ^ ((p : ℝ)⁻¹) := hdiv_rpow
      _ < 3 / (m : ℝ) ^ ((p : ℝ)⁻¹) := by
        gcongr
        exact rpow_inv_lt_three hp

/-- **Pre-$p$-cycle explicit bounds** (`main.tex`, Section 1.2,
lines 109–111): for prime $p$ and $p < n$, the proportion of pre-$p$-cycles in $S_n$ satisfies
$$\frac{1}{4 p \cdot (n - p)^{1/p}} < \mathrm{pre}_p(n) < \frac{3}{p \cdot (n - p)^{1/p}}.$$ -/
theorem prePCycleProp_bounds {p n : ℕ} (hp : p.Prime) (hpn : p < n) :
    ((4 * p : ℝ) * ((n - p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹))⁻¹ < (prePCycleProp p n : ℝ) ∧
      (prePCycleProp p n : ℝ) < 3 / ((p : ℝ) * ((n - p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hm_pos : 0 < n - p := by omega
  have hpre : (prePCycleProp p n : ℝ) = (pRegularProp p (n - p) : ℝ) / p := by
    exact_mod_cast prePCycleProp_eq hp hpn.le
  rw [hpre]
  refine ⟨?_, ?_⟩
  · have hlb := inv_four_mul_rpow_lt_pRegularProp hp hm_pos
    have heq : ((4 * p : ℝ) * ((n - p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹))⁻¹ =
        ((4 : ℝ) * ((n - p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹))⁻¹ / p := by
      have hne : ((n - p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) ≠ 0 :=
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm_pos) _).ne'
      field_simp [hp_pos.ne', hne]
    rw [heq]
    exact div_lt_div_of_pos_right hlb hp_pos
  · have hub := pRegularProp_lt_three_mul_rpow hp hm_pos
    have heq : 3 / ((p : ℝ) * ((n - p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹)) =
        (3 / ((n - p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹)) / p := by
      ring
    rw [heq]
    exact div_lt_div_of_pos_right hub hp_pos

end ExplicitProductBounds

section PrePCycleVsPCycle

private lemma orderOf_viaEmbedding_finRotate {k m : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) :
    orderOf (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hkm) (finRotate k)) = k := by
  rw [orderOf_injective _ (Equiv.Perm.viaEmbeddingHom_injective _),
    (isCycle_finRotate_of_le hk).orderOf, support_finRotate_of_le hk, Finset.card_univ,
    Fintype.card_fin]

/-- Boundary equality between $2$-cycles and pre-$2$-cycles in $S_4$:
$\mathrm{cyc}_2(4) = \mathrm{pre}_2(4) = 1 / 4$. -/
theorem pCycleProp_two_four_eq_prePCycleProp_two_four :
    pCycleProp 2 4 = prePCycleProp 2 4 := by
  rw [pCycleProp_eq Nat.prime_two (by decide : 2 ≤ 4),
    prePCycleProp_eq Nat.prime_two (by decide : 2 ≤ 4),
    pRegularProp_eq_prod Nat.prime_two (4 - 2)]
  norm_num [Finset.Icc_self, Nat.factorial]

/-- Characterization of when pre-$p$-cycles strictly outnumber $p$-cycles in $S_n$
(`main.tex`, line 112): for prime $p$ and $p \le n$,
$\mathrm{cyc}_p(n) < \mathrm{pre}_p(n)$ holds if and only if either $p = 2$ and $n \ge 5$,
or $p \ge 3$ and $n \ge p + 2$. -/
theorem pCycleProp_lt_prePCycleProp_iff {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    pCycleProp p n < prePCycleProp p n ↔ (p = 2 ∧ 5 ≤ n) ∨ (3 ≤ p ∧ p + 2 ≤ n) := by
  rw [pCycleProp_eq hp hpn, prePCycleProp_eq hp hpn, pRegularProp_def]
  have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp.pos
  have hfac_pos : (0 : ℚ) < ((n - p).factorial : ℚ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - p))
  have hlhs : ((p : ℚ) * ((n - p).factorial : ℚ))⁻¹ =
      ((1 : ℚ) / ((n - p).factorial : ℚ)) / p := by
    field_simp [hp_pos.ne', hfac_pos.ne']
  rw [hlhs, div_lt_div_iff_of_pos_right hp_pos, div_lt_div_iff_of_pos_right hfac_pos]
  norm_cast
  have h1_mem : (1 : Perm (Fin (n - p))) ∈ pRegularSet (Fin (n - p)) p := by simp
  have hcard_iff : 1 < (pRegularSet (Fin (n - p)) p).card ↔
      ∃ g ∈ pRegularSet (Fin (n - p)) p, g ≠ 1 := by
    constructor
    · intro hlt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
      by_cases ha1 : a = 1
      · exact ⟨b, hb, fun hb1 ↦ hab (ha1.trans hb1.symm)⟩
      · exact ⟨a, ha, ha1⟩
    · rintro ⟨g, hg, hne⟩
      exact Finset.one_lt_card.mpr ⟨1, h1_mem, g, hg, hne.symm⟩
  rw [hcard_iff]
  constructor
  · rintro ⟨g, hg, hne⟩
    by_contra hnot
    have hp2 := hp.two_le
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · have hnm : n - 2 ≤ 2 := by omega
      rcases lt_or_eq_of_le hnm with hle1 | h2
      · apply hne
        ext i
        simp only [Equiv.Perm.one_apply]
        have hi := i.isLt
        have hgi := (g i).isLt
        omega
      · have hcard_lt : 1 < (pRegularSet (Fin (n - 2)) 2).card :=
          Finset.one_lt_card.mpr ⟨1, by simp, g, hg, hne.symm⟩
        rw [h2] at hcard_lt
        have hprop2 : pRegularProp 2 2 = 1 / 2 := by
          rw [pRegularProp_eq_prod Nat.prime_two 2]
          norm_num [Finset.Icc_self]
        rw [pRegularProp_def] at hprop2
        norm_num [Nat.factorial] at hprop2
        have hcard1 : (pRegularSet (Fin 2) 2).card = 1 := by exact_mod_cast hprop2
        omega
    · have hnm : n - p ≤ 1 := by omega
      apply hne
      ext i
      simp only [Equiv.Perm.one_apply]
      have hi := i.isLt
      have hgi := (g i).isLt
      omega
  · rintro (⟨rfl, hn5⟩ | ⟨hp3, hpn2⟩)
    · let g : Perm (Fin (n - 2)) :=
        Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (by omega : 3 ≤ n - 2)) (finRotate 3)
      have hord : orderOf g = 3 := orderOf_viaEmbedding_finRotate (by decide) (by omega)
      refine ⟨g, mem_pRegularSet.mpr ?_, fun h1 ↦ by simp [h1] at hord⟩
      rw [hord]
      decide
    · let g : Perm (Fin (n - p)) :=
        Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (by omega : 2 ≤ n - p)) (finRotate 2)
      have hord : orderOf g = 2 := orderOf_viaEmbedding_finRotate (by decide) (by omega)
      refine ⟨g, mem_pRegularSet.mpr ?_, fun h1 ↦ by simp [h1] at hord⟩
      rw [hord, Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hdvd
      have h2 := (Nat.dvd_prime Nat.prime_two).mp hdvd
      omega

/-- Convenience forward form of `pCycleProp_lt_prePCycleProp_iff`
(`main.tex`, line 112). -/
theorem pCycleProp_lt_prePCycleProp {p n : ℕ} (hp : p.Prime)
    (hpn : (p = 2 ∧ 5 ≤ n) ∨ (3 ≤ p ∧ p + 2 ≤ n)) :
    pCycleProp p n < prePCycleProp p n :=
  (pCycleProp_lt_prePCycleProp_iff hp (by omega)).mpr hpn

/-- Pre-$p$-cycles exceed $p$-cycles by a factor strictly greater than
$(n - p)! / (4 (n - p)^{1/p})$ for every prime $p$ and $p < n$
(`main.tex`, lines 109–112). -/
theorem div_pCycleProp_prePCycleProp_gt {p n : ℕ} (hp : p.Prime) (hpn : p < n) :
    ((n - p).factorial : ℝ) / (4 * ((n - p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹)) <
      (prePCycleProp p n : ℝ) / (pCycleProp p n : ℝ) := by
  have hm_pos : 0 < n - p := by omega
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hfac_pos : (0 : ℝ) < ((n - p).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - p))
  have hpre : (prePCycleProp p n : ℝ) = (pRegularProp p (n - p) : ℝ) / p := by
    exact_mod_cast prePCycleProp_eq hp hpn.le
  have hcyc : (pCycleProp p n : ℝ) = ((p : ℝ) * ((n - p).factorial : ℝ))⁻¹ := by
    rw [pCycleProp_eq hp hpn.le]
    push_cast
    rfl
  have hratio : (prePCycleProp p n : ℝ) / (pCycleProp p n : ℝ) =
      (pRegularProp p (n - p) : ℝ) * ((n - p).factorial : ℝ) := by
    rw [hpre, hcyc, div_inv_eq_mul]
    field_simp [hp_pos.ne']
  rw [hratio, div_eq_mul_inv, mul_comm ((n - p).factorial : ℝ)]
  exact mul_lt_mul_of_pos_right (inv_four_mul_rpow_lt_pRegularProp hp hm_pos) hfac_pos

end PrePCycleVsPCycle

section PSingularVsPrimeOrder

/-- **Lower bound for $p$-singular permutations** (`main.tex`,
line 114): for every prime $p$ and $n \ge 1$,
$$1 - \frac{3}{n^{1/p}} < 1 - s_{\neg p}(n).$$ -/
theorem pSingularProp_gt_one_sub_three_mul {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    1 - 3 / (n : ℝ) ^ ((p : ℝ)⁻¹) < (pSingularProp p n : ℝ) := by
  have hsing : (pSingularProp p n : ℝ) = 1 - (pRegularProp p n : ℝ) := by
    exact_mod_cast pSingularProp_eq_one_sub_pRegularProp hp n
  rw [hsing]
  linarith [pRegularProp_lt_three_mul_rpow hp hn]

/-- Exact characterization of when $p$-singular permutations strictly outnumber elements of
order $p$ in $S_n$: for prime $p$, $\rho_p(n) < 1 - s_{\neg p}(n)$ if and only if either
$p = 2$ and $n \ge 4$, or $p \ge 3$ and $n \ge p + 2$. -/
theorem primeOrderProp_lt_pSingularProp_iff {p n : ℕ} (hp : p.Prime) :
    primeOrderProp p n < pSingularProp p n ↔ (p = 2 ∧ 4 ≤ n) ∨ (3 ≤ p ∧ p + 2 ≤ n) := by
  rw [primeOrderProp_def, pSingularProp_def,
    div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos n))]
  norm_cast
  have hsub : primeOrderSet (Fin n) p ⊆ pSingularSet (Fin n) p := fun g hg ↦ by
    rw [mem_primeOrderSet] at hg
    rw [mem_pSingularSet, hg]
  have hlt_iff : (primeOrderSet (Fin n) p).card < (pSingularSet (Fin n) p).card ↔
      ∃ g : Perm (Fin n), p ∣ orderOf g ∧ orderOf g ≠ p := by
    constructor
    · intro hlt
      obtain ⟨g, hg_sing, hg_not⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hlt.ne (congrArg Finset.card heq)⟩)
      rw [mem_pSingularSet] at hg_sing
      rw [mem_primeOrderSet] at hg_not
      exact ⟨g, hg_sing, hg_not⟩
    · rintro ⟨g, hdvd, hne⟩
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦
        hne (mem_primeOrderSet.mp (heq ▸ mem_pSingularSet.mpr hdvd))⟩)
  rw [hlt_iff]
  constructor
  · rintro ⟨g, hdvd, hne⟩
    have hg_not_reg : g ∉ pRegularSet (Fin n) p :=
      (mem_pSingularSet_iff_notMem_pRegularSet hp).mp (mem_pSingularSet.mpr hdvd)
    have hex_cyc : ∃ c ∈ g.cycleType, p ∣ c := by
      by_contra hnone
      push Not at hnone
      exact hg_not_reg ((mem_pRegularSet_iff_cycleType hp).mpr hnone)
    obtain ⟨c, hc_mem, hpc⟩ := hex_cyc
    have hc2 : 2 ≤ c := Equiv.Perm.two_le_of_mem_cycleType hc_mem
    have hc_le_n : c ≤ n :=
      (Multiset.le_sum_of_mem hc_mem).trans
        ((Equiv.Perm.sum_cycleType_le g).trans_eq (Fintype.card_fin n))
    have hpn : p ≤ n := (Nat.le_of_dvd (by omega) hpc).trans hc_le_n
    by_contra hnot
    have hp2 := hp.two_le
    have hn_lt_2p : n < 2 * p := by omega
    have hnp_le1 : n - p ≤ 1 := by omega
    have hc_eq_p : c = p := by
      obtain ⟨k, hk⟩ := hpc
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp at hk; omega
        · exact hkpos
      have hk_lt2 : k < 2 := by
        by_contra hk2
        have h2p_le : 2 * p ≤ p * k := by
          rw [mul_comm 2 p]
          exact Nat.mul_le_mul_left p (by omega)
        omega
      have hk1_eq : k = 1 := by omega
      rw [hk, hk1_eq, mul_one]
    have hp_mem : p ∈ g.cycleType := hc_eq_p ▸ hc_mem
    have herase_sum : (g.cycleType.erase p).sum ≤ n - p := by
      have hsum_eq : p + (g.cycleType.erase p).sum = g.cycleType.sum := by
        rw [← Multiset.sum_cons, Multiset.cons_erase hp_mem]
      have hsum_le : g.cycleType.sum ≤ n :=
        (Equiv.Perm.sum_cycleType_le g).trans_eq (Fintype.card_fin n)
      omega
    have herase_empty : g.cycleType.erase p = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro d hd
      have hd_mem : d ∈ g.cycleType := Multiset.mem_of_mem_erase hd
      have hd2 : 2 ≤ d := Equiv.Perm.two_le_of_mem_cycleType hd_mem
      have hd_le : d ≤ (g.cycleType.erase p).sum := Multiset.le_sum_of_mem hd
      omega
    have hct_eq : g.cycleType = {p} := by
      rw [← Multiset.cons_erase hp_mem, herase_empty, Multiset.cons_zero]
    have hord_eq : orderOf g = p := by
      rw [← Equiv.Perm.lcm_cycleType, hct_eq, Multiset.lcm_singleton, normalize_eq]
    exact hne hord_eq
  · rintro (⟨rfl, hn4⟩ | ⟨hp3, hpn2⟩)
    · let g : Perm (Fin n) :=
        Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hn4) (finRotate 4)
      have hord : orderOf g = 4 := orderOf_viaEmbedding_finRotate (by decide) hn4
      exact ⟨g, by rw [hord]; decide, by omega⟩
    · let ι : Fin p ↪ Fin n := Fin.castLEEmb (by omega : p ≤ n)
      let c : Perm (Fin n) := Equiv.Perm.viaEmbeddingHom ι (finRotate p)
      let a : Fin n := ⟨p, by omega⟩
      let b : Fin n := ⟨p + 1, by omega⟩
      let s : Perm (Fin n) := Equiv.swap a b
      have hab : a ≠ b := Fin.ne_of_val_ne (by simp [a, b])
      have hc_ord : orderOf c = p := orderOf_viaEmbedding_finRotate hp.two_le (by omega)
      have hs_ord : orderOf s = 2 := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        refine orderOf_eq_prime (Equiv.swap_mul_self a b) fun h1 ↦ ?_
        have := Equiv.Perm.ext_iff.mp h1 a
        simp only [s, Equiv.swap_apply_left, Equiv.Perm.one_apply] at this
        exact hab this.symm
      have hdisj : Equiv.Perm.Disjoint c s := by
        intro x
        by_cases hx : x.val < p
        · right
          exact Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by simp [a]; omega))
            (Fin.ne_of_val_ne (by simp [b]; omega))
        · left
          have hx_not : x ∉ Set.range ι := by
            rintro ⟨y, hy⟩
            have hy_lt : (ι y).val < p := y.isLt
            rw [hy] at hy_lt
            exact hx hy_lt
          exact Equiv.Perm.viaEmbedding_apply_of_notMem (finRotate p) ι x hx_not
      have hcop : Nat.Coprime p 2 := by
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        have h2 := (Nat.dvd_prime Nat.prime_two).mp hdvd
        omega
      have hord : orderOf (c * s) = 2 * p := by
        rw [hdisj.orderOf, hc_ord, hs_ord, hcop.lcm_eq_mul, mul_comm]
      exact ⟨c * s, by rw [hord]; exact dvd_mul_left p 2, by omega⟩

/-- **Theorem 1 combined with the $p$-singular lower bound**
(`main.tex`, lines 114–115): whenever
$n > \bigl(\frac{3p}{p - 1}\bigr)^p$, Theorem 1 yields $\rho_p(n) \le 1 / p$, while
$1/p < 1 - 3 n^{-1/p} < 1 - s_{\neg p}(n)$. -/
theorem primeOrderProp_lt_one_sub_three_mul_lt_pSingularProp {p n : ℕ} (hp : p.Prime)
    (hn : 0 < n) (hn_gt : ((3 * p : ℝ) / ((p : ℝ) - 1)) ^ p < (n : ℝ)) :
    (primeOrderProp p n : ℝ) ≤ (p : ℝ)⁻¹ ∧
      (p : ℝ)⁻¹ < 1 - 3 / (n : ℝ) ^ ((p : ℝ)⁻¹) ∧
      1 - 3 / (n : ℝ) ^ ((p : ℝ)⁻¹) < (pSingularProp p n : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have h1 : (primeOrderProp p n : ℝ) ≤ (p : ℝ)⁻¹ := by
    have hq := (primeOrderProp_le_mod hp hn).1
    have hfac1 : (1 : ℚ) ≤ ((n % p).factorial : ℚ) :=
      by exact_mod_cast Nat.factorial_pos (n % p)
    have hle : ((p : ℚ) * ((n % p).factorial : ℚ))⁻¹ ≤ (p : ℚ)⁻¹ := by
      apply inv_anti₀ (by exact_mod_cast hp.pos)
      calc (p : ℚ) = (p : ℚ) * 1 := (mul_one (p : ℚ)).symm
        _ ≤ (p : ℚ) * ((n % p).factorial : ℚ) :=
          mul_le_mul_of_nonneg_left hfac1 (by exact_mod_cast hp.pos.le)
    simpa using (Rat.cast_le (K := ℝ)).mpr (hq.trans hle)
  have h2 : (p : ℝ)⁻¹ < 1 - 3 / (n : ℝ) ^ ((p : ℝ)⁻¹) := by
    have hrpow_gt : (3 * p : ℝ) / ((p : ℝ) - 1) < (n : ℝ) ^ ((p : ℝ)⁻¹) := by
      have hlhs_nn : 0 ≤ ((3 * p : ℝ) / ((p : ℝ) - 1)) ^ p := by positivity
      have hlt := Real.rpow_lt_rpow hlhs_nn hn_gt (inv_pos.mpr hp_pos)
      have hlhs_eq : (((3 * p : ℝ) / ((p : ℝ) - 1)) ^ p) ^ ((p : ℝ)⁻¹) =
          (3 * p : ℝ) / ((p : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hp_pos.ne',
          Real.rpow_one]
      rwa [hlhs_eq] at hlt
    have hrpow_pos : 0 < (n : ℝ) ^ ((p : ℝ)⁻¹) := Real.rpow_pos_of_pos hn_pos _
    have hmul_lt : 3 * (p : ℝ) < ((p : ℝ) - 1) * (n : ℝ) ^ ((p : ℝ)⁻¹) := by
      linarith [(div_lt_iff₀ hp1_pos).mp hrpow_gt]
    have hdiv_lt : 3 / (n : ℝ) ^ ((p : ℝ)⁻¹) < ((p : ℝ) - 1) / (p : ℝ) := by
      rw [div_lt_div_iff₀ hrpow_pos hp_pos]
      linarith
    have heq : ((p : ℝ) - 1) / (p : ℝ) = 1 - (p : ℝ)⁻¹ := by
      field_simp [hp_pos.ne']
    rw [heq] at hdiv_lt
    linarith
  exact ⟨h1, h2, pSingularProp_gt_one_sub_three_mul hp hn⟩

/-- Simple explicit threshold $n > 6^p$ guaranteeing $\rho_p(n) < 1 - s_{\neg p}(n)$ via Theorem 1
and the $p$-singular bound. -/
theorem primeOrderProp_lt_pSingularProp_of_six_pow {p n : ℕ} (hp : p.Prime) (hn : 6 ^ p < n) :
    primeOrderProp p n < pSingularProp p n := by
  have hn_pos : 0 < n := (by positivity : 0 < 6 ^ p).trans hn
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hbase_le : (3 * p : ℝ) / ((p : ℝ) - 1) ≤ 6 := by
    rw [div_le_iff₀ hp1_pos]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  have hpow_le : ((3 * p : ℝ) / ((p : ℝ) - 1)) ^ p ≤ (6 : ℝ) ^ p :=
    pow_le_pow_left₀ (by positivity) hbase_le p
  have hn_real : (6 : ℝ) ^ p < (n : ℝ) := by exact_mod_cast hn
  have hchain := primeOrderProp_lt_one_sub_three_mul_lt_pSingularProp hp hn_pos
    (hpow_le.trans_lt hn_real)
  exact Rat.cast_lt.mp (hchain.1.trans_lt (hchain.2.1.trans hchain.2.2))

end PSingularVsPrimeOrder

section CitationTypoNote

/-- Note on the line-106 citation of `[BLNPS, Theorem 5.1]`
(`main.tex`, line 106): for all $n \ge 10$,
$0.318 n^{1/2} > 1$, so every subset proportion in $S_n$ is strictly less than $0.318 n^{1/2}$
(the bound cited in `[BLNPS, Theorem 5.1]` carries the negative exponent $0.318 n^{-1/2}$). -/
theorem proportion_lt_coeff_sqrt_of_ten_le {n : ℕ} (hn : 10 ≤ n) (S : Finset (Perm (Fin n))) :
    ((S.card : ℝ) / (n.factorial : ℝ)) < (318 / 1000 : ℝ) * Real.sqrt n := by
  have hcard_le : (S.card : ℝ) ≤ (n.factorial : ℝ) := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp [Fintype.card_perm])
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hprop_le : (S.card : ℝ) / (n.factorial : ℝ) ≤ 1 := (div_le_one hfac_pos).mpr hcard_le
  have hsqrt_gt : (1000 / 318 : ℝ) < Real.sqrt n := by
    apply Real.lt_sqrt_of_sq_lt
    have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
    norm_num
    linarith
  have h1_lt : 1 < (318 / 1000 : ℝ) * Real.sqrt n := by linarith
  exact hprop_le.trans_lt h1_lt

end CitationTypoNote

section BLNPSTranspositionBound

/-- The finset of permutations $b \in S_n$ for which there exists an odd positive integer
$f \le n^{18 \log n}$ such that $\mathrm{ord}(b) = 2f$ and $b^f$ is a transposition
(`main.tex`, line 106, `[BLNPS, Theorem 5.1]`). -/
noncomputable def blnpsTranspositionElements (n : ℕ) : Finset (Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun b : Perm (Fin n) ↦
    ∃ f : ℕ, Odd f ∧ (f : ℝ) ≤ (n : ℝ) ^ (18 * Real.log n) ∧
      orderOf b = 2 * f ∧ (b ^ f).IsSwap

/-- Definitional expansion of `blnpsTranspositionElements`. -/
lemma blnpsTranspositionElements_def (n : ℕ) :
    blnpsTranspositionElements n = by
      classical
      exact Finset.univ.filter fun b : Perm (Fin n) ↦
        ∃ f : ℕ, Odd f ∧ (f : ℝ) ≤ (n : ℝ) ^ (18 * Real.log n) ∧
          orderOf b = 2 * f ∧ (b ^ f).IsSwap := by rfl

/-- Membership characterization for `blnpsTranspositionElements`. -/
@[simp, grind =]
lemma mem_blnpsTranspositionElements {n : ℕ} {b : Perm (Fin n)} :
    b ∈ blnpsTranspositionElements n ↔
      ∃ f : ℕ, Odd f ∧ (f : ℝ) ≤ (n : ℝ) ^ (18 * Real.log n) ∧
        orderOf b = 2 * f ∧ (b ^ f).IsSwap := by
  classical
  simp [blnpsTranspositionElements_def]

/-- The proportion of permutations $b \in S_n$ yielding a transposition as $b^f$ for some odd
$f \le n^{18 \log n}$ (`[BLNPS, Theorem 5.1]`). -/
noncomputable def blnpsTranspositionProp (n : ℕ) : ℝ :=
  ((blnpsTranspositionElements n).card : ℝ) / (n.factorial : ℝ)

/-- Definitional expansion of `blnpsTranspositionProp`. -/
lemma blnpsTranspositionProp_def (n : ℕ) :
    blnpsTranspositionProp n = ((blnpsTranspositionElements n).card : ℝ) / (n.factorial : ℝ) := by
  rfl

/-- Formal refutation of the positive-exponent bound $0.318 n^{1/2}$ stated on line 106 of
`main.tex`: for $n = 10$, $0.318 \sqrt{10} > 1 \ge
\mathrm{blnpsTranspositionProp}(10)$. -/
theorem not_blnps_positive_exponent_bound :
    ¬ (∀ n : ℕ, 10 ≤ n → (318 / 1000 : ℝ) * Real.sqrt n ≤ blnpsTranspositionProp n) := by
  intro h
  have h10 := h 10 (le_refl 10)
  have hlt := proportion_lt_coeff_sqrt_of_ten_le (le_refl 10) (blnpsTranspositionElements 10)
  rw [blnpsTranspositionProp_def] at h10
  linarith

private lemma two_mul_centralBinom_succ (m : ℕ) :
    2 * (2 * m + 1) * m.centralBinom = (m + 1) * (m + 1).centralBinom := by
  have h0 : m.centralBinom * m.factorial * m.factorial = (2 * m).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rwa [show 2 * m - m = m by omega] at hc
  have h1 : (m + 1).centralBinom * (m + 1).factorial * (m + 1).factorial =
      (2 * (m + 1)).factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * (m + 1))
    rwa [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hc
  have hfac2 : (2 * (m + 1)).factorial =
      2 * (m + 1) * ((2 * m + 1) * (2 * m).factorial) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have hpos : 0 < (m + 1) * (m.factorial * m.factorial) := by positivity
  refine Nat.mul_right_cancel hpos ?_
  calc (2 * (2 * m + 1) * m.centralBinom) * ((m + 1) * (m.factorial * m.factorial))
    _ = 2 * (m + 1) * ((2 * m + 1) * (m.centralBinom * m.factorial * m.factorial)) := by ring
    _ = (2 * (m + 1)).factorial := by rw [h0, ← hfac2]
    _ = (m + 1).centralBinom * (m + 1).factorial * (m + 1).factorial := h1.symm
    _ = ((m + 1) * (m + 1).centralBinom) * ((m + 1) * (m.factorial * m.factorial)) := by
      rw [Nat.factorial_succ]; ring

private lemma prod_one_sub_two_mul_inv (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, (1 - ((j : ℚ) * 2)⁻¹) =
      (k.centralBinom : ℚ) / (4 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    have hcb : ((2 * (2 * m + 1) * m.centralBinom : ℕ) : ℚ) =
        (((m + 1) * (m + 1).centralBinom : ℕ) : ℚ) := by
      exact_mod_cast two_mul_centralBinom_succ m
    push_cast at hcb ⊢
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hm1]
    linarith

private lemma prePCycleProp_two_gt {n : ℕ} (hn : 4 ≤ n) :
    (39 / 100 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) < (prePCycleProp 2 n : ℝ) := by
  set k := (n - 2) / 2
  have hpre : (prePCycleProp 2 n : ℝ) = (pRegularProp 2 (n - 2) : ℝ) / 2 := by
    exact_mod_cast prePCycleProp_eq Nat.prime_two (by omega : 2 ≤ n)
  have hreg : (pRegularProp 2 (n - 2) : ℝ) = (k.centralBinom : ℝ) / (4 : ℝ) ^ k := by
    have hq : pRegularProp 2 (n - 2) = (k.centralBinom : ℚ) / (4 : ℚ) ^ k := by
      have hp := pRegularProp_eq_prod Nat.prime_two (n - 2)
      push_cast at hp
      rw [hp]
      exact prod_one_sub_two_mul_inv k
    simpa using (Rat.cast_inj (α := ℝ)).mpr hq
  have hcb_lb : (4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) < (k.centralBinom : ℝ) :=
    Nat.four_pow_div_sqrt_pi_mul_lt_centralBinom k
  have hk_lt : (k : ℝ) + 1 / 2 < (n : ℝ) / 2 := by
    have h2k : (2 * k : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by exact_mod_cast Nat.mul_div_le (n - 2) 2
    have hn2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt1 : Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) < Real.sqrt (Real.pi * ((n : ℝ) / 2)) :=
    Real.sqrt_lt_sqrt (by positivity) (mul_lt_mul_of_pos_left hk_lt hpi_pos)
  have hsqrt_pos1 : 0 < Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) :=
    Real.sqrt_pos.mpr (by positivity)
  have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hinv_cb : 1 / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) <
      (k.centralBinom : ℝ) / (4 : ℝ) ^ k := by
    rw [div_lt_div_iff₀ hsqrt_pos1 h4k_pos, one_mul]
    exact (div_lt_iff₀ hsqrt_pos1).mp hcb_lb
  have hinv_n : 1 / Real.sqrt (Real.pi * ((n : ℝ) / 2)) <
      1 / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) :=
    div_lt_div_of_pos_left zero_lt_one hsqrt_pos1 hsqrt1
  have hsqrt_prod : 2 * Real.sqrt (Real.pi * ((n : ℝ) / 2)) =
      Real.sqrt (2 * Real.pi) * Real.sqrt n := by
    rw [← Real.sqrt_mul (by positivity)]
    have h4 : (2 : ℝ) * Real.sqrt (Real.pi * ((n : ℝ) / 2)) =
        Real.sqrt 4 * Real.sqrt (Real.pi * ((n : ℝ) / 2)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have hpi_coeff : (39 / 100 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    have hsq : Real.sqrt (2 * Real.pi) < 100 / 39 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_d2]
    have h39 : ((100 / 39 : ℝ))⁻¹ = 39 / 100 := by norm_num
    rw [← h39]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsq
  have hrpow_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  rw [hpre, hreg, hrpow_eq]
  calc (39 / 100 : ℝ) * (Real.sqrt n)⁻¹
    _ < (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt n)⁻¹ :=
      mul_lt_mul_of_pos_right hpi_coeff (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos))
    _ = (Real.sqrt (2 * Real.pi) * Real.sqrt n)⁻¹ := (mul_inv _ _).symm
    _ = 1 / (2 * Real.sqrt (Real.pi * ((n : ℝ) / 2))) := by rw [← hsqrt_prod, one_div]
    _ = (1 / Real.sqrt (Real.pi * ((n : ℝ) / 2))) / 2 := by ring
    _ < ((k.centralBinom : ℝ) / (4 : ℝ) ^ k) / 2 :=
      div_lt_div_of_pos_right (hinv_n.trans hinv_cb) (by norm_num)

private def totalCycles {m : ℕ} (σ : Perm (Fin m)) : ℕ :=
  Multiset.card σ.cycleType + (m - σ.support.card)

private lemma totalCycles_viaEmbedding_succ {m : ℕ} (τ : Perm (Fin m)) :
    totalCycles (Equiv.Perm.viaEmbeddingHom (Fin.succEmb m) τ) = totalCycles τ + 1 := by
  let e : Fin m ≃ Subtype (· ∈ Set.range (Fin.succEmb m)) :=
    Equiv.ofInjective (Fin.succEmb m) (Fin.succEmb m).injective
  have hv_eq : Equiv.Perm.viaEmbeddingHom (Fin.succEmb m) τ = τ.extendDomain e := by
    refine Equiv.Perm.ext fun x ↦ ?_
    by_cases hx : x ∈ Set.range (Fin.succEmb m)
    · obtain ⟨y, rfl⟩ := hx
      have h1 : Equiv.Perm.viaEmbeddingHom (Fin.succEmb m) τ ((Fin.succEmb m) y) =
          (Fin.succEmb m) (τ y) := Equiv.Perm.viaEmbedding_apply τ (Fin.succEmb m) y
      have h2 : (τ.extendDomain e) (e y) = e (τ y) := Equiv.Perm.extendDomain_apply_image τ e y
      have h3 : (e (τ y) : Fin (m + 1)) = (Fin.succEmb m) (τ y) := rfl
      have h4 : (e y : Fin (m + 1)) = (Fin.succEmb m) y := rfl
      rw [h1, ← h3, ← h2, h4]
    · have h1 : Equiv.Perm.viaEmbeddingHom (Fin.succEmb m) τ x = x :=
        Equiv.Perm.viaEmbedding_apply_of_notMem τ (Fin.succEmb m) x hx
      have h2 : (τ.extendDomain e) x = x :=
        Equiv.Perm.extendDomain_apply_not_subtype τ e hx
      rw [h1, h2]
  have hct : (Equiv.Perm.viaEmbeddingHom (Fin.succEmb m) τ).cycleType = τ.cycleType := by
    rw [hv_eq, Equiv.Perm.cycleType_extendDomain]
  have hsupp : (Equiv.Perm.viaEmbeddingHom (Fin.succEmb m) τ).support.card = τ.support.card := by
    refine (Finset.card_bij (fun (x : Fin m) _ ↦ (Fin.succEmb m) x)
      (fun x hx ↦ ?_) ?_ fun y hy ↦ ?_).symm
    · rw [Equiv.Perm.mem_support] at hx ⊢
      intro h0
      apply hx
      apply (Fin.succEmb m).injective
      rwa [← Equiv.Perm.viaEmbedding_apply]
    · intro x₁ _ x₂ _ h
      exact (Fin.succEmb m).injective h
    · rw [Equiv.Perm.mem_support] at hy
      cases y using Fin.cases with
      | zero =>
        exfalso
        apply hy
        apply Equiv.Perm.viaEmbedding_apply_of_notMem
        rintro ⟨x, hx⟩
        exact Fin.succ_ne_zero x hx
      | succ x =>
        refine ⟨x, Equiv.Perm.mem_support.mpr fun h0 ↦ hy ?_, rfl⟩
        change (τ.viaEmbedding (Fin.succEmb m)) ((Fin.succEmb m) x) = (Fin.succEmb m) x
        rw [Equiv.Perm.viaEmbedding_apply, h0]
  have hle : τ.support.card ≤ m := (τ.support.card_le_univ).trans_eq (Fintype.card_fin m)
  simp only [totalCycles, hct, hsupp]
  omega

private lemma totalCycles_swap_zero_mul {m : ℕ} (q : Fin (m + 1)) (hq : q ≠ 0)
    {σ : Perm (Fin (m + 1))} (hσ0 : σ 0 = 0) :
    1 ≤ totalCycles σ ∧ totalCycles (Equiv.swap 0 q * σ) = totalCycles σ - 1 := by
  have h0_not : (0 : Fin (m + 1)) ∉ σ.support := Equiv.Perm.notMem_support.mpr hσ0
  have hsupp_le : σ.support.card ≤ m := by
    have hsub : σ.support ⊆ Finset.univ.erase 0 := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h0 ↦ h0_not (h0 ▸ hx), Finset.mem_univ x⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have htc_ge1 : 1 ≤ totalCycles σ := by
    simp only [totalCycles]
    omega
  refine ⟨htc_ge1, ?_⟩
  by_cases hσq : σ q = q
  · have hdisj : Equiv.Perm.Disjoint (Equiv.swap 0 q) σ := fun x ↦ by
      by_cases hx0 : x = 0
      · exact Or.inr (hx0 ▸ hσ0)
      · by_cases hxq : x = q
        · exact Or.inr (hxq ▸ hσq)
        · exact Or.inl (Equiv.swap_apply_of_ne_of_ne hx0 hxq)
    have hsw_supp : (Equiv.swap (0 : Fin (m + 1)) q).support = {0, q} := by
      ext x
      simp only [Equiv.Perm.mem_support, ne_eq, Finset.mem_insert, Finset.mem_singleton]
      by_cases hx0 : x = 0
      · subst hx0; simp [hq]
      · by_cases hxq : x = q
        · subst hxq; simp [hq.symm]
        · simp [hx0, hxq, Equiv.swap_apply_of_ne_of_ne hx0 hxq]
    have hsw_cyc : (Equiv.swap (0 : Fin (m + 1)) q).IsCycle := by
      refine ⟨0, by simp [hq], fun y hy ↦ ?_⟩
      have hym : y ∈ ({0, q} : Finset (Fin (m + 1))) := hsw_supp ▸ Equiv.Perm.mem_support.mpr hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hym
      rcases hym with rfl | rfl
      · exact Equiv.Perm.SameCycle.rfl
      · exact ⟨1, by simp⟩
    have hsw_ct : (Equiv.swap (0 : Fin (m + 1)) q).cycleType = {2} := by
      rw [hsw_cyc.cycleType, hsw_supp, Finset.card_pair hq.symm]
    have hct_mul : (Equiv.swap 0 q * σ).cycleType = 2 ::ₘ σ.cycleType := by
      rw [hdisj.cycleType_mul, hsw_ct, Multiset.singleton_add]
    have hdisj_supp : Disjoint ({0, q} : Finset (Fin (m + 1))) σ.support := by
      rw [Finset.disjoint_left]
      intro x hx hxs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h0_not hxs
      · exact Equiv.Perm.notMem_support.mpr hσq hxs
    have hsupp_mul : (Equiv.swap 0 q * σ).support.card = 2 + σ.support.card := by
      rw [hdisj.support_mul, hsw_supp, Finset.card_union_of_disjoint hdisj_supp,
        Finset.card_pair hq.symm]
    have hsupp_le2 : σ.support.card + 2 ≤ m + 1 := by
      have hsub : σ.support ⊆ (Finset.univ.erase (0 : Fin (m + 1))).erase q := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxq ↦ Equiv.Perm.notMem_support.mpr hσq (hxq ▸ hx),
          Finset.mem_erase.mpr ⟨fun hx0 ↦ h0_not (hx0 ▸ hx), Finset.mem_univ x⟩⟩
      have hcard_er : ((Finset.univ.erase (0 : Fin (m + 1))).erase q).card = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq, Finset.mem_univ q⟩),
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
        omega
      have := (Finset.card_le_card hsub).trans_eq hcard_er
      omega
    simp only [totalCycles, hct_mul, Multiset.card_cons, hsupp_mul]
    omega
  · let c := σ.cycleOf q
    let σ₁ := c⁻¹ * σ
    have hc : c.IsCycle := Equiv.Perm.isCycle_cycleOf σ hσq
    have hc0 : c 0 = 0 := by
      apply Equiv.Perm.cycleOf_apply_of_not_sameCycle
      intro hsc
      obtain ⟨k, hk⟩ := hsc.symm
      have h0k : (σ ^ k) 0 = 0 := by
        clear hk
        induction k using Int.induction_on with
        | zero => rfl
        | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hσ0, ih]
        | pred i ih =>
          have hinv0 : σ⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hσ0.symm
          rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv0, ih]
      exact hq (hk.symm.trans h0k)
    have hfix : ∀ x ∈ c.support, σ₁ x = x := by
      intro x hx
      have hsc : σ.SameCycle q x := (Equiv.Perm.mem_support_cycleOf_iff' hσq).mp hx
      have hcx : c x = σ x := hsc.cycleOf_apply
      simp [σ₁, Equiv.Perm.mul_apply, ← hcx]
    have hdisj_c : Equiv.Perm.Disjoint c σ₁ := fun x ↦ by
      by_cases hx : x ∈ c.support
      · exact Or.inr (hfix x hx)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hx)
    have hσ_eq : c * σ₁ = σ := mul_inv_cancel_left c σ
    have hσ₁0 : σ₁ 0 = 0 := by
      have hcinv0 : c⁻¹ 0 = 0 := by rw [Equiv.Perm.inv_eq_iff_eq]; exact hc0.symm
      simp [σ₁, Equiv.Perm.mul_apply, hσ0, hcinv0]
    let π := Equiv.swap 0 q * c
    have hq_supp : q ∈ c.support := Equiv.Perm.mem_support.mpr (by
      change σ.cycleOf q q ≠ q
      rw [Equiv.Perm.cycleOf_apply_self]
      exact hσq)
    have h0_not_c : (0 : Fin (m + 1)) ∉ c.support := Equiv.Perm.notMem_support.mpr hc0
    have hπ_supp : π.support = insert 0 c.support := by
      ext x
      simp only [π, Equiv.Perm.mem_support, ne_eq, Equiv.Perm.mul_apply, Finset.mem_insert]
      by_cases hx0 : x = 0
      · subst hx0
        simp [hc0, hq]
      · simp only [hx0, false_or]
        by_cases hcx : c x = x
        · have hxq : x ≠ q := fun h ↦ by subst h; exact Equiv.Perm.mem_support.mp hq_supp hcx
          rw [hcx, Equiv.swap_apply_of_ne_of_ne hx0 hxq]
        · by_cases hcxq : c x = q
          · rw [hcxq, Equiv.swap_apply_right]
            exact ⟨fun _ ↦ hcxq ▸ hcx, fun _ ↦ Ne.symm hx0⟩
          · have hcx0 : c x ≠ 0 := fun h ↦ hx0 (c.injective (h.trans hc0.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hcx0 hcxq]
    have hπ_pow : ∀ k < orderOf c, (π ^ (k + 1)) 0 = (c ^ k) q := by
      intro k hk
      induction k with
      | zero => simp [π, hc0]
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
        change Equiv.swap 0 q (c ((c ^ j) q)) = (c ^ (j + 1)) q
        rw [← Equiv.Perm.mul_apply c (c ^ j), ← pow_succ']
        have hne_q : (c ^ (j + 1)) q ≠ q := by
          intro hq_eq
          have hpow1 : c ^ (j + 1) = 1 := by
            refine Equiv.Perm.ext fun y ↦ ?_
            by_cases hy : y ∈ c.support
            · obtain ⟨i, _, _, rfl⟩ :=
                (hc.sameCycle (Equiv.Perm.mem_support.mp hq_supp)
                  (Equiv.Perm.mem_support.mp hy)).exists_pow_eq
              rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm (j + 1) i,
                pow_add, Equiv.Perm.mul_apply, hq_eq, Equiv.Perm.one_apply]
            · have hcy : c y = y := Equiv.Perm.notMem_support.mp hy
              have hpow_fix : ∀ n : ℕ, (c ^ n) y = y := by
                intro n
                induction n with
                | zero => rfl
                | succ r ihr => rw [pow_succ', Equiv.Perm.mul_apply, ihr, hcy]
              exact hpow_fix (j + 1)
          have hdvd : orderOf c ∣ j + 1 := orderOf_dvd_of_pow_eq_one hpow1
          exact Nat.not_le_of_lt hk (Nat.le_of_dvd (by omega) hdvd)
        have hne_0 : (c ^ (j + 1)) q ≠ 0 := by
          intro h0_eq
          have hc0_pow : (c ^ (j + 1)) 0 = 0 := by
            clear hne_q h0_eq ih hk
            induction j + 1 with
            | zero => rfl
            | succ r ihr => rw [pow_succ', Equiv.Perm.mul_apply, ihr, hc0]
          exact hq ((c ^ (j + 1)).injective (h0_eq.trans hc0_pow.symm))
        exact Equiv.swap_apply_of_ne_of_ne hne_0 hne_q
    have hπ_cyc : π.IsCycle := by
      refine ⟨0, ?_, fun y hy ↦ ?_⟩
      · simp [π, hc0, hq]
      · have hy_mem : y ∈ insert 0 c.support := hπ_supp ▸ Equiv.Perm.mem_support.mpr hy
        rcases Finset.mem_insert.mp hy_mem with rfl | hyc
        · exact Equiv.Perm.SameCycle.rfl
        · have hsc : c.SameCycle q y :=
            hc.sameCycle (Equiv.Perm.mem_support.mp hq_supp) (Equiv.Perm.mem_support.mp hyc)
          obtain ⟨i, _, _, hi_eq⟩ := hsc.exists_pow_eq
          have hk_lt : i % orderOf c < orderOf c := Nat.mod_lt i (orderOf_pos c)
          have hk_eq : (c ^ (i % orderOf c)) q = y := by
            rw [pow_mod_orderOf, hi_eq]
          refine ⟨((i % orderOf c + 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, hπ_pow (i % orderOf c) hk_lt, hk_eq]
    have hπ_ct : π.cycleType = {c.support.card + 1} := by
      rw [hπ_cyc.cycleType, hπ_supp, Finset.card_insert_of_notMem h0_not_c]
    have hdisj_π : Equiv.Perm.Disjoint π σ₁ := fun x ↦ by
      by_cases hx : x ∈ π.support
      · rw [hπ_supp] at hx
        rcases Finset.mem_insert.mp hx with rfl | hxc
        · exact Or.inr hσ₁0
        · exact Or.inr (hfix x hxc)
      · exact Or.inl (Equiv.Perm.notMem_support.mp hx)
    have hmul_eq : Equiv.swap 0 q * σ = π * σ₁ := by
      rw [← hσ_eq, ← mul_assoc]
    have hct_mul : (Equiv.swap 0 q * σ).cycleType = (c.support.card + 1) ::ₘ σ₁.cycleType := by
      rw [hmul_eq, hdisj_π.cycleType_mul, hπ_ct, Multiset.singleton_add]
    have hct_σ : σ.cycleType = c.support.card ::ₘ σ₁.cycleType := by
      rw [← hσ_eq, hdisj_c.cycleType_mul, hc.cycleType, Multiset.singleton_add]
    have hsupp_mul : (Equiv.swap 0 q * σ).support.card = σ.support.card + 1 := by
      rw [hmul_eq, hdisj_π.support_mul, Finset.card_union_of_disjoint hdisj_π.disjoint_support,
        hπ_supp, Finset.card_insert_of_notMem h0_not_c,
        ← hσ_eq, hdisj_c.support_mul, Finset.card_union_of_disjoint hdisj_c.disjoint_support]
      omega
    simp only [totalCycles, hct_mul, hct_σ, Multiset.card_cons, hsupp_mul]
    omega

private lemma sum_two_pow_totalCycles (m : ℕ) :
    ∑ σ : Perm (Fin m), 2 ^ totalCycles σ = (m + 1).factorial := by
  induction m with
  | zero =>
    have h0 : (1 : Perm (Fin 0)).cycleType = 0 := by simp
    simp [totalCycles, Subsingleton.elim _ (1 : Perm (Fin 0)), h0]
  | succ k ih =>
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    have hdecomp : ∀ (q : Fin (k + 1)) (τ : Perm (Fin k)),
        Equiv.Perm.decomposeFin.symm (q, τ) =
          Equiv.swap 0 q * Equiv.Perm.viaEmbeddingHom (Fin.succEmb k) τ := by
      intro q τ
      refine Equiv.Perm.ext fun x ↦ ?_
      cases x using Fin.cases with
      | zero =>
        rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.mul_apply]
        have h0 : Equiv.Perm.viaEmbeddingHom (Fin.succEmb k) τ 0 = 0 :=
          Equiv.Perm.viaEmbedding_apply_of_notMem τ (Fin.succEmb k) 0
            (by rintro ⟨y, hy⟩; exact Fin.succ_ne_zero y hy)
        rw [h0, Equiv.swap_apply_left]
      | succ y =>
        rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.Perm.mul_apply]
        have h1 : Equiv.Perm.viaEmbeddingHom (Fin.succEmb k) τ ((Fin.succEmb k) y) =
            (Fin.succEmb k) (τ y) := Equiv.Perm.viaEmbedding_apply τ (Fin.succEmb k) y
        exact congrArg (Equiv.swap 0 q) h1.symm
    have hzero : ∑ τ : Perm (Fin k), 2 ^ totalCycles (Equiv.Perm.decomposeFin.symm (0, τ)) =
        2 * (k + 1).factorial := by
      rw [← ih, Finset.mul_sum]
      have hsw0 : Equiv.swap (0 : Fin (k + 1)) 0 = 1 := Equiv.swap_self 0
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hdecomp 0 τ, hsw0, one_mul, totalCycles_viaEmbedding_succ, pow_succ']
    have hnonzero : ∀ q : Fin (k + 1), q ≠ 0 →
        ∑ τ : Perm (Fin k), 2 ^ totalCycles (Equiv.Perm.decomposeFin.symm (q, τ)) =
          (k + 1).factorial := by
      intro q hq
      rw [← ih]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [hdecomp q τ]
      have hfix0 : Equiv.Perm.viaEmbeddingHom (Fin.succEmb k) τ 0 = 0 :=
        Equiv.Perm.viaEmbedding_apply_of_notMem τ (Fin.succEmb k) 0
          (by rintro ⟨y, hy⟩; exact Fin.succ_ne_zero y hy)
      obtain ⟨_, heq⟩ := totalCycles_swap_zero_mul q hq hfix0
      rw [heq, totalCycles_viaEmbedding_succ, Nat.add_sub_cancel]
    rw [Fin.sum_univ_succ, hzero]
    have hsum_succ : ∑ i : Fin k, ∑ τ : Perm (Fin k),
        2 ^ totalCycles (Equiv.Perm.decomposeFin.symm (i.succ, τ)) = k * (k + 1).factorial := by
      simp only [Finset.sum_congr rfl fun i _ ↦ hnonzero i.succ (Fin.succ_ne_zero i),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum_succ, Nat.factorial_succ (k + 1)]
    ring

private lemma two_div_three_lt_log_two : (2 / 3 : ℝ) < Real.log 2 := by
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have h1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_cutoff_lt_eighteen_log {n : ℕ} (hn : 4 ≤ n) :
    ((2 * Nat.log 2 n + 20 : ℕ) : ℝ) < 18 * Real.log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog2 := two_div_three_lt_log_two
  have hpow_le : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_pow : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow_le
  have hlog4_le : Real.log 4 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlog4 : 4 / 3 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  push_cast
  nlinarith

private lemma log_cutoff_lt_totalCycles_of_notMem {n : ℕ} (hn : 4 ≤ n) {b : Perm (Fin n)}
    (hb_pre : b ∈ prePCycleSet (Fin n) 2) (hb_not : b ∉ blnpsTranspositionElements n) :
    2 * Nat.log 2 n + 21 ≤ totalCycles b := by
  rw [mem_prePCycleSet] at hb_pre
  have h2_mem : 2 ∈ b.cycleType := Multiset.count_pos.mp (by omega)
  obtain ⟨c, g', rfl, hdisj, hcyc, hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp h2_mem
  have hc_swap : c.IsSwap := Equiv.Perm.isSwap_iff_cycleType.mpr (by rw [hcyc.cycleType, hcard])
  have hct_mul : (c * g').cycleType = 2 ::ₘ g'.cycleType := by
    rw [hdisj.cycleType_mul, hcyc.cycleType, hcard, Multiset.singleton_add]
  have h2_not_g' : 2 ∉ g'.cycleType := by
    have hcnt := hb_pre.1
    rw [hct_mul, Multiset.count_cons_self] at hcnt
    exact Multiset.count_eq_zero.mp (by omega)
  have hg'_odd : Odd (orderOf g') := by
    rw [← Nat.coprime_two_right, ← mem_pRegularSet, mem_pRegularSet_iff_cycleType Nat.prime_two]
    intro d hd hdvd
    rcases hb_pre.2 d (by rw [hct_mul]; exact Multiset.mem_cons_of_mem hd) with rfl | hcop
    · exact h2_not_g' hd
    · exact (Nat.prime_two.coprime_iff_not_dvd.mp hcop.symm) hdvd
  have hc_ord : orderOf c = 2 := by rw [hcyc.orderOf, hcard]
  have hord_mul : orderOf (c * g') = 2 * orderOf g' := by
    rw [hdisj.orderOf, hc_ord, (Nat.coprime_two_left.mpr hg'_odd).lcm_eq_mul]
  have hpow_swap : ((c * g') ^ orderOf g').IsSwap := by
    rw [hdisj.commute.mul_pow, pow_orderOf_eq_one, mul_one]
    obtain ⟨k, hk_eq⟩ := hg'_odd
    obtain ⟨x, y, hne, hxy⟩ := hc_swap
    rw [hk_eq, hxy, pow_add, pow_one, pow_mul, sq, Equiv.swap_mul_self, one_pow, one_mul]
    exact ⟨x, y, hne, rfl⟩
  have hgt : (n : ℝ) ^ (18 * Real.log n) < (orderOf g' : ℝ) := by
    by_contra hle
    push Not at hle
    exact hb_not (mem_blnpsTranspositionElements.mpr ⟨orderOf g', hg'_odd, hle, hord_mul,
      hpow_swap⟩)
  have hord_le_prod : orderOf g' ≤ g'.cycleType.prod := by
    rw [← Equiv.Perm.lcm_cycleType]
    refine Nat.le_of_dvd (Multiset.prod_pos fun d hd ↦ ?_)
      (Multiset.lcm_dvd.mpr fun d hd ↦ Multiset.dvd_prod hd)
    exact lt_trans zero_lt_one (Equiv.Perm.one_lt_of_mem_cycleType hd)
  have hprod_le_pow : g'.cycleType.prod ≤ n ^ Multiset.card g'.cycleType := by
    have hall : ∀ d ∈ g'.cycleType, d ≤ n := fun d hd ↦
      (Multiset.le_sum_of_mem hd).trans
        ((Equiv.Perm.sum_cycleType_le g').trans_eq (Fintype.card_fin n))
    generalize g'.cycleType = M at hall ⊢
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact Nat.mul_le_mul (hall a (Multiset.mem_cons_self a s))
        (ih fun d hd ↦ hall d (Multiset.mem_cons_of_mem hd))
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hrpow_lt : (n : ℝ) ^ (18 * Real.log n) < (n : ℝ) ^ (Multiset.card g'.cycleType : ℝ) := by
    refine hgt.trans_le ?_
    rw [Real.rpow_natCast]
    exact_mod_cast hord_le_prod.trans hprod_le_pow
  have hlog_lt := Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) _) hrpow_lt
  rw [Real.log_rpow (by linarith), Real.log_rpow (by linarith)] at hlog_lt
  have hlog_n_pos : 0 < Real.log n := Real.log_pos hn1
  have hcard_g' : 18 * Real.log n < (Multiset.card g'.cycleType : ℝ) := by
    nlinarith
  have hcut := log_cutoff_lt_eighteen_log hn
  have hlt_nat : 2 * Nat.log 2 n + 20 < Multiset.card g'.cycleType := by
    exact_mod_cast hcut.trans hcard_g'
  have htc_ge : Multiset.card g'.cycleType + 1 ≤ totalCycles (c * g') := by
    simp only [totalCycles, hct_mul, Multiset.card_cons]
    omega
  omega

private lemma sdiff_prop_le_of_markov {n : ℕ} (hn4 : 4 ≤ n) (c : ℕ)
    (hmarkov : c * (524288 * n ^ 2) ≤ (2 * n) * n.factorial) :
    (c : ℝ) / (n.factorial : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcast : (c : ℝ) * (524288 * (n : ℝ) ^ 2) ≤ (2 * (n : ℝ)) * (n.factorial : ℝ) := by
    exact_mod_cast hmarkov
  have hdiv1 : (c : ℝ) / (n.factorial : ℝ) ≤ 1 / (262144 * (n : ℝ)) := by
    rw [div_le_div_iff₀ hfac_pos (by positivity)]
    nlinarith
  have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) hn_pos.le]
    exact_mod_cast hn4
  have hrpow_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
    rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
  have hsqrt_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hdiv2 : 1 / (262144 * (n : ℝ)) ≤ (1 / 1000 : ℝ) * (Real.sqrt n)⁻¹ := by
    have hgt1000 : (1000 : ℝ) ≤ 262144 * Real.sqrt n := by nlinarith
    have hinv_le : (262144 * Real.sqrt n)⁻¹ ≤ 1 / 1000 :=
      (inv_anti₀ (by norm_num) hgt1000).trans_eq (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr (Real.sqrt_nonneg n))
    rw [← mul_inv, mul_assoc, hsqrt_sq] at hmul
    simpa [one_div] using hmul
  rw [hrpow_eq]
  exact hdiv1.trans hdiv2

/-- **Repaired `[BLNPS, Theorem 5.1]` lower bound** (`main.tex`,
line 106): for every $n \ge 2$, the proportion of elements $b \in S_n$ having order $2f$ for some
odd positive integer $f \le n^{18 \log n}$ with $b^f$ a transposition is at least
$0.318 n^{-1/2}$. -/
theorem blnps_transpositionProp_ge {n : ℕ} (hn : 2 ≤ n) :
    (318 / 1000 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ blnpsTranspositionProp n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rcases lt_or_ge n 4 with hn_lt4 | hn4
  · have hsub : pCycleSet (Fin n) 2 ⊆ blnpsTranspositionElements n := by
      intro b hb
      rw [mem_pCycleSet] at hb
      rw [mem_blnpsTranspositionElements]
      refine ⟨1, odd_one, ?_, ?_, ?_⟩
      · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        simpa using Real.one_le_rpow (x := (n : ℝ)) hn1
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 18) (Real.log_nonneg hn1))
      · rw [← Equiv.Perm.lcm_cycleType, hb, Multiset.lcm_singleton, normalize_eq, mul_one]
      · rw [pow_one]
        exact Equiv.Perm.isSwap_iff_cycleType.mpr hb
    have hprop_le : (pCycleProp 2 n : ℝ) ≤ blnpsTranspositionProp n := by
      rw [pCycleProp_def, blnpsTranspositionProp_def]
      push_cast
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hfac_pos.le
    have hpcyc_half : (pCycleProp 2 n : ℝ) = 1 / 2 := by
      have hq : pCycleProp 2 n = 1 / 2 := by
        rw [pCycleProp_eq Nat.prime_two hn]
        have hnm : n - 2 ≤ 1 := by omega
        rcases eq_or_lt_of_le hnm with h1 | h0
        · rw [h1]; norm_num [Nat.factorial]
        · have : n - 2 = 0 := by omega
          rw [this]; norm_num [Nat.factorial]
      simpa using (Rat.cast_inj (α := ℝ)).mpr hq
    have hrpow_le1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    linarith
  · set E := prePCycleSet (Fin n) 2 \ blnpsTranspositionElements n
    have hpow_lb : 524288 * n ^ 2 ≤ 2 ^ (2 * Nat.log 2 n + 21) := by
      have hlog_gt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hsq : n ^ 2 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_le_pow_left hlog_gt.le 2
      have hexp : 2 * Nat.log 2 n + 21 = 19 + (Nat.log 2 n + 1) * 2 := by omega
      rw [hexp, pow_add, pow_mul]
      have h19 : 2 ^ 19 = 524288 := by decide
      rw [h19]
      exact Nat.mul_le_mul_left 524288 hsq
    have hmarkov : E.card * (524288 * n ^ 2) ≤ (2 * n) * n.factorial := by
      have hconst : ∑ _ ∈ E, 2 ^ (2 * Nat.log 2 n + 21) = E.card * 2 ^ (2 * Nat.log 2 n + 21) := by
        simp
      have hsum_E : E.card * 2 ^ (2 * Nat.log 2 n + 21) ≤ ∑ b ∈ E, 2 ^ totalCycles b := by
        rw [← hconst]
        refine Finset.sum_le_sum fun b hb ↦ ?_
        obtain ⟨hb_pre, hb_not⟩ := Finset.mem_sdiff.mp hb
        exact Nat.pow_le_pow_right (by decide)
          (log_cutoff_lt_totalCycles_of_notMem hn4 hb_pre hb_not)
      have hsum_all : ∑ b ∈ E, 2 ^ totalCycles b ≤ (n + 1).factorial := by
        rw [← sum_two_pow_totalCycles n]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ E)
      have hfac_le : (n + 1).factorial ≤ (2 * n) * n.factorial := by
        rw [Nat.factorial_succ]
        exact Nat.mul_le_mul_right n.factorial (by omega)
      calc E.card * (524288 * n ^ 2)
        _ ≤ E.card * 2 ^ (2 * Nat.log 2 n + 21) := Nat.mul_le_mul_left _ hpow_lb
        _ ≤ ∑ b ∈ E, 2 ^ totalCycles b := hsum_E
        _ ≤ (n + 1).factorial := hsum_all
        _ ≤ (2 * n) * n.factorial := hfac_le
    have hE_prop := sdiff_prop_le_of_markov hn4 E.card hmarkov
    have hcard_split : (prePCycleSet (Fin n) 2).card ≤
        (blnpsTranspositionElements n).card + E.card := by
      have := Finset.card_le_card_sdiff_add_card (s := prePCycleSet (Fin n) 2)
        (t := blnpsTranspositionElements n)
      linarith
    have hpre_le : (prePCycleProp 2 n : ℝ) ≤
        blnpsTranspositionProp n + (E.card : ℝ) / (n.factorial : ℝ) := by
      rw [prePCycleProp_def, blnpsTranspositionProp_def, ← add_div]
      push_cast
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_split) hfac_pos.le
    have hpre_gt := prePCycleProp_two_gt hn4
    have hrpow_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
    linarith

end BLNPSTranspositionBound

section PSingularAsymptotics

open Filter Topology

private lemma tendsto_factorial_div_pow {C : ℕ} (hC : 0 < C) :
    Tendsto (fun k : ℕ ↦ (k.factorial : ℝ) / ((C : ℝ) ^ k)) atTop atTop := by
  set B := max C 1
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  let K₀ := 2 * B
  have hstep : ∀ k : ℕ, K₀ ≤ k →
      ((K₀.factorial : ℝ) / ((B : ℝ) ^ K₀)) * (2 : ℝ) ^ (k - K₀) ≤
        (k.factorial : ℝ) / ((B : ℝ) ^ k) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ r ih =>
      rw [show K₀ + (r + 1) = (K₀ + r) + 1 by omega, Nat.factorial_succ, pow_succ, pow_succ]
      push_cast
      have hge2 : (2 : ℝ) ≤ (((K₀ + r : ℕ) : ℝ) + 1) / B := by
        rw [le_div_iff₀ hB_pos]
        have : (2 * B : ℝ) ≤ ((K₀ + r : ℕ) : ℝ) := by exact_mod_cast (by omega : K₀ ≤ K₀ + r)
        linarith
      calc ((K₀.factorial : ℝ) / ((B : ℝ) ^ K₀)) * ((2 : ℝ) ^ r * 2)
        _ = (((K₀.factorial : ℝ) / ((B : ℝ) ^ K₀)) * (2 : ℝ) ^ r) * 2 := by ring
        _ ≤ (((K₀ + r).factorial : ℝ) / ((B : ℝ) ^ (K₀ + r))) *
              ((((K₀ + r : ℕ) : ℝ) + 1) / B) := by
          gcongr
          exact ih (by omega)
        _ = (((K₀ + r : ℕ) : ℝ) + 1) * ((K₀ + r).factorial : ℝ) /
              ((B : ℝ) ^ (K₀ + r) * (B : ℝ)) := by ring
        _ = (((K₀ : ℝ) + (r : ℝ) + 1) * ((K₀ + r).factorial : ℝ)) /
              ((B : ℝ) ^ (K₀ + r) * (B : ℝ)) := by push_cast; ring
  have hlower : ∀ k : ℕ, K₀ ≤ k →
      ((K₀.factorial : ℝ) / ((B : ℝ) ^ K₀)) * (2 : ℝ) ^ (k - K₀) ≤
        (k.factorial : ℝ) / ((C : ℝ) ^ k) := by
    intro k hk
    have hCB : (C : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_max_left C 1
    have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
    refine (hstep k hk).trans ?_
    gcongr
  have hc_pos : 0 < (K₀.factorial : ℝ) / ((B : ℝ) ^ K₀) := by positivity
  have ht_sub : Tendsto (fun k : ℕ ↦ k - K₀) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + K₀, fun k hk ↦ by omega⟩
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨K₀, hlower⟩)
    (((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp ht_sub).const_mul_atTop
      hc_pos)

/-- **Asymptotic density of $p$-singular elements**
(`main.tex`, line 114): for every prime $p$, the proportion
$1 - s_{\neg p}(n)$ of $p$-singular permutations in $S_n$ tends to $1$ as $n \to \infty$. -/
theorem tendsto_pSingularProp_atTop {p : ℕ} (hp : p.Prime) :
    Tendsto (fun n : ℕ ↦ (pSingularProp p n : ℝ)) atTop (𝓝 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlow : Tendsto (fun n : ℕ ↦ 1 - 3 / (n : ℝ) ^ ((p : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((p : ℝ)⁻¹)) atTop atTop :=
      (tendsto_rpow_atTop (inv_pos.mpr hp_pos)).comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hrpow)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (pSingularProp_gt_one_sub_three_mul hp hn).le
  · filter_upwards with n
    have hq : pSingularProp p n ≤ 1 := by
      rw [pSingularProp_eq_one_sub_pRegularProp hp n]
      linarith [pRegularProp_nonneg p n]
    exact_mod_cast hq

/-- **Asymptotic dominance of $p$-singular elements over elements of order $p$**
(`main.tex`, lines 114–115): for every prime $p$,
$$\frac{1 - s_{\neg p}(n)}{\rho_p(n)} \longrightarrow +\infty \qquad (n \to \infty).$$ -/
theorem tendsto_pSingularProp_div_primeOrderProp_atTop {p : ℕ} (hp : p.Prime) :
    Tendsto (fun n : ℕ ↦ (pSingularProp p n : ℝ) / (primeOrderProp p n : ℝ)) atTop atTop := by
  let B := 2 ^ (p + 1)
  have hB_pos : (0 : ℝ) < B := by positivity
  have hdiv_atTop : Tendsto (fun n : ℕ ↦ n / p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * p, fun n hn ↦ (Nat.le_div_iff_mul_le hp.pos).mpr hn⟩
  have hfac_atTop : Tendsto (fun n : ℕ ↦
      ((2 : ℝ) * (2 ^ p : ℝ))⁻¹ * (((n / p).factorial : ℝ) / ((B : ℝ) ^ (n / p)))) atTop atTop :=
    ((tendsto_factorial_div_pow (by positivity : 0 < B)).comp hdiv_atTop).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hfac_atTop
  filter_upwards [eventually_ge_atTop (max p (6 ^ p))] with n hn
  have hpn : p ≤ n := le_trans (le_max_left _ _) hn
  have h6n : 6 ^ p ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : 0 < n := lt_of_lt_of_le hp.pos hpn
  have hsing_ge : (1 / 2 : ℝ) ≤ (pSingularProp p n : ℝ) := by
    have h6_rpow : (6 : ℝ) ≤ (n : ℝ) ^ ((p : ℝ)⁻¹) := by
      have h6_eq : (6 : ℝ) = ((6 ^ p : ℕ) : ℝ) ^ ((p : ℝ)⁻¹) := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), Real.rpow_one]
      rw [h6_eq]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h6n) (by positivity)
    have h3_le : 3 / (n : ℝ) ^ ((p : ℝ)⁻¹) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [pSingularProp_gt_one_sub_three_mul hp hn_pos]
  have hrho_pos : 0 < (primeOrderProp p n : ℝ) := by
    exact_mod_cast primeOrderProp_pos hp hpn
  have hrho_ub : (primeOrderProp p n : ℝ) ≤
      ((n / p : ℕ) : ℝ) * (2 : ℝ) ^ n / ((n / p).factorial : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).mpr (primeOrderProp_le_two_pow_div_factorial hp n)
  have hk_pos : (0 : ℝ) < ((n / p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hpn hp.pos)
  have h2n_le : (2 : ℝ) ^ n ≤ (2 ^ p : ℝ) * ((2 ^ p : ℝ) ^ (n / p)) := by
    have hn_lt : n ≤ p * (n / p + 1) := (Nat.lt_mul_div_succ n hp.pos).le
    have hpow : 2 ^ n ≤ 2 ^ p * (2 ^ p) ^ (n / p) := by
      calc 2 ^ n ≤ 2 ^ (p * (n / p + 1)) := Nat.pow_le_pow_right (by decide) hn_lt
        _ = (2 ^ p) ^ (n / p + 1) := pow_mul 2 p (n / p + 1)
        _ = 2 ^ p * (2 ^ p) ^ (n / p) := pow_succ' (2 ^ p) (n / p)
    exact_mod_cast hpow
  have hk_le_2k : ((n / p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n / p) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n / p)).le
  have hden_le : ((n / p : ℕ) : ℝ) * (2 : ℝ) ^ n ≤ (2 ^ p : ℝ) * ((B : ℝ) ^ (n / p)) := by
    have hB_eq : (B : ℝ) = (2 : ℝ) * (2 ^ p : ℝ) := by
      dsimp [B]
      rw [pow_succ']
      push_cast
      ring
    calc ((n / p : ℕ) : ℝ) * (2 : ℝ) ^ n
      _ ≤ (2 : ℝ) ^ (n / p) * ((2 ^ p : ℝ) * ((2 ^ p : ℝ) ^ (n / p))) := by gcongr
      _ = (2 ^ p : ℝ) * (((2 : ℝ) * (2 ^ p : ℝ)) ^ (n / p)) := by rw [mul_pow]; ring
      _ = (2 ^ p : ℝ) * ((B : ℝ) ^ (n / p)) := by rw [hB_eq]
  have hfac_pos : (0 : ℝ) < ((n / p).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hnum_pos : (0 : ℝ) < ((n / p : ℕ) : ℝ) * (2 : ℝ) ^ n := by positivity
  calc ((2 : ℝ) * (2 ^ p : ℝ))⁻¹ * (((n / p).factorial : ℝ) / ((B : ℝ) ^ (n / p)))
    _ = (1 / 2) * (((n / p).factorial : ℝ) / ((2 ^ p : ℝ) * ((B : ℝ) ^ (n / p)))) := by ring
    _ ≤ (1 / 2) * (((n / p).factorial : ℝ) / (((n / p : ℕ) : ℝ) * (2 : ℝ) ^ n)) := by gcongr
    _ = (1 / 2) / (((n / p : ℕ) : ℝ) * (2 : ℝ) ^ n / ((n / p).factorial : ℝ)) := by
      field_simp [hnum_pos.ne', hfac_pos.ne']
    _ ≤ (pSingularProp p n : ℝ) / (primeOrderProp p n : ℝ) := by
      gcongr

end PSingularAsymptotics

end Papers.arxiv_2210_15355
