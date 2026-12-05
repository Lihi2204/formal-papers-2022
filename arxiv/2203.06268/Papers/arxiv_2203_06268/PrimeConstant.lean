module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.EulerProduct.MertensProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Sah, Mehtaab Sawhney, "Enumerating
   coprime permutations", arXiv:2203.06268, https://arxiv.org/abs/2203.06268, DOI:
   https://doi.org/10.1112/mtk.12159. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Prime Product Constant and Mertens Estimates for Coprime Permutations

This module defines the local prime factors and infinite product constants appearing in the
asymptotic enumeration of coprime permutations (Sah–Sawhney, *Enumerating coprime permutations*,
arXiv:2203.06268), establishes their positivity, monotonicity, convergence, truncation tail bounds,
entropy-factor identities, and derives the Mertens reciprocal-sum and Euler-product bounds used in
the upper and lower bound proofs.

## Main declarations

- `Papers.arxiv_2203_06268.coprimeConstFactor`, `Papers.arxiv_2203_06268.coprimeOddConstFactor`,
  `Papers.arxiv_2203_06268.coprimeConst`, `Papers.arxiv_2203_06268.coprimeOddConst`,
  `Papers.arxiv_2203_06268.coprimeConst_eq_tprod_primes`,
  `Papers.arxiv_2203_06268.coprimeOddConst_eq_tprod_primes`
- `Papers.arxiv_2203_06268.log_coprimeConstFactor_eq`,
`Papers.arxiv_2203_06268.coprimeConstFactor_pos`,
  `Papers.arxiv_2203_06268.coprimeConstFactor_le_one`,
  `Papers.arxiv_2203_06268.neg_six_div_sq_le_log_coprimeConstFactor`,
  `Papers.arxiv_2203_06268.summable_log_coprimeConstFactor`,
  `Papers.arxiv_2203_06268.multipliable_coprimeConstFactor`,
  `Papers.arxiv_2203_06268.multipliable_coprimeOddConstFactor`,
  `Papers.arxiv_2203_06268.coprimeConst_pos`, `Papers.arxiv_2203_06268.coprimeOddConst_pos`,
  `Papers.arxiv_2203_06268.coprimeConst_le_one`,
  `Papers.arxiv_2203_06268.coprimeConst_eq_half_mul_odd`
- `Papers.arxiv_2203_06268.coprimeConst_le_prod_coprimeConstFactor`,
  `Papers.arxiv_2203_06268.prod_coprimeConstFactor_le_exp_mul`,
  `Papers.arxiv_2203_06268.coprimeOddConst_le_prod_coprimeOddConstFactor`,
  `Papers.arxiv_2203_06268.prod_coprimeOddConstFactor_le_exp_mul`,
  `Papers.arxiv_2203_06268.coprimeConstFactor_eq_entropy_ratio`,
  `Papers.arxiv_2203_06268.coprimeConstFactor_two_eq_entropy_ratio`
- `Papers.arxiv_2203_06268.eventually_sum_inv_prime_le`,
  `Papers.arxiv_2203_06268.eventually_prod_one_sub_inv_prime_ge`,
  `Papers.arxiv_2203_06268.eventually_prod_one_sub_inv_oddPrime_ge`,
  `Papers.arxiv_2203_06268.eventually_prod_one_sub_two_inv_oddPrime_ge`

## Source correspondence

`main.tex` (arXiv:2203.06268):
-  and following remark: `Papers.arxiv_2203_06268.coprimeConstFactor`,
  `Papers.arxiv_2203_06268.coprimeConst`,
  `Papers.arxiv_2203_06268.coprimeConst_eq_tprod_primes`,
  `Papers.arxiv_2203_06268.coprimeConst_pos`, `Papers.arxiv_2203_06268.coprimeConst_le_one`.
-  (entropy product identity and prime tail estimate):
  `Papers.arxiv_2203_06268.coprimeConstFactor_eq_entropy_ratio`,
  `Papers.arxiv_2203_06268.coprimeConstFactor_two_eq_entropy_ratio`,
  `Papers.arxiv_2203_06268.coprimeConst_le_prod_coprimeConstFactor`,
  `Papers.arxiv_2203_06268.prod_coprimeConstFactor_le_exp_mul`.
-  (odd-prime constant and tail estimate):
  `Papers.arxiv_2203_06268.coprimeOddConstFactor`, `Papers.arxiv_2203_06268.coprimeOddConst`,
  `Papers.arxiv_2203_06268.coprimeOddConst_eq_tprod_primes`,
  `Papers.arxiv_2203_06268.coprimeConst_eq_half_mul_odd`,
  `Papers.arxiv_2203_06268.coprimeOddConst_le_prod_coprimeOddConstFactor`,
  `Papers.arxiv_2203_06268.prod_coprimeOddConstFactor_le_exp_mul`.
- , ,
  (Mertens estimates): `Papers.arxiv_2203_06268.eventually_sum_inv_prime_le`,
  `Papers.arxiv_2203_06268.eventually_prod_one_sub_inv_prime_ge`,
  `Papers.arxiv_2203_06268.eventually_prod_one_sub_inv_oddPrime_ge`,
  `Papers.arxiv_2203_06268.eventually_prod_one_sub_two_inv_oddPrime_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2203_06268

/-! ### Prime Factors and Infinite Product Constants -/

section PrimeFactors

/-- The local factor at `p : ℕ` in the coprime permutation asymptotic constant: `1 / 2` at `p = 2`,
`(p - 1)^(2 (1 - 1 / p)) / (p (p - 2)^(1 - 2 / p))` at odd primes `p`, and `1` otherwise. -/
noncomputable def coprimeConstFactor (p : ℕ) : ℝ :=
  if p = 2 then 1 / 2
  else if p.Prime then
    ((p : ℝ) - 1) ^ (2 * (1 - 1 / (p : ℝ))) / ((p : ℝ) * ((p : ℝ) - 2) ^ (1 - 2 / (p : ℝ)))
  else 1

/-- The odd-prime local factor at `p : ℕ`: equals `coprimeConstFactor p` for odd primes `p > 2`,
and `1` otherwise. -/
noncomputable def coprimeOddConstFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then
    ((p : ℝ) - 1) ^ (2 * (1 - 1 / (p : ℝ))) / ((p : ℝ) * ((p : ℝ) - 2) ^ (1 - 2 / (p : ℝ)))
  else 1

/-- The asymptotic constant `c = ∏' p, coprimeConstFactor p` governing the number of coprime
permutations `C(n) = n! (c + o(1))^n`. -/
noncomputable def coprimeConst : ℝ :=
  ∏' p : ℕ, coprimeConstFactor p

/-- The odd-prime asymptotic constant `c_odd = ∏' p, coprimeOddConstFactor p` governing the count
`C_0(n)` of coprime bijections from `{1, 3, ..., 2n - 1}` to `{1, ..., n}`. -/
noncomputable def coprimeOddConst : ℝ :=
  ∏' p : ℕ, coprimeOddConstFactor p

/-- Defining equation for `Papers.arxiv_2203_06268.coprimeConstFactor`. -/
lemma coprimeConstFactor_def (p : ℕ) :
    coprimeConstFactor p =
      if p = 2 then 1 / 2
      else if p.Prime then
        ((p : ℝ) - 1) ^ (2 * (1 - 1 / (p : ℝ))) / ((p : ℝ) * ((p : ℝ) - 2) ^ (1 - 2 / (p : ℝ)))
      else 1 := rfl

/-- Defining equation for `Papers.arxiv_2203_06268.coprimeOddConstFactor`. -/
lemma coprimeOddConstFactor_def (p : ℕ) :
    coprimeOddConstFactor p =
      if p.Prime ∧ 2 < p then
        ((p : ℝ) - 1) ^ (2 * (1 - 1 / (p : ℝ))) / ((p : ℝ) * ((p : ℝ) - 2) ^ (1 - 2 / (p : ℝ)))
      else 1 := rfl

/-- Defining equation for `Papers.arxiv_2203_06268.coprimeConst`. -/
lemma coprimeConst_def : coprimeConst = ∏' p : ℕ, coprimeConstFactor p := rfl

/-- Defining equation for `Papers.arxiv_2203_06268.coprimeOddConst`. -/
lemma coprimeOddConst_def : coprimeOddConst = ∏' p : ℕ, coprimeOddConstFactor p := rfl

@[simp, grind =]
lemma coprimeConstFactor_two : coprimeConstFactor 2 = 1 / 2 := by
  simp [coprimeConstFactor_def]

@[simp, grind =]
lemma coprimeConstFactor_of_prime_of_two_lt {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    coprimeConstFactor p =
      ((p : ℝ) - 1) ^ (2 * (1 - 1 / (p : ℝ))) / ((p : ℝ) * ((p : ℝ) - 2) ^ (1 - 2 / (p : ℝ))) := by
  simp [coprimeConstFactor_def, hp2.ne', hp]

@[simp, grind =]
lemma coprimeConstFactor_of_not_prime {p : ℕ} (hp : ¬ p.Prime) :
    coprimeConstFactor p = 1 := by
  have hp2 : p ≠ 2 := fun h ↦ hp (h ▸ Nat.prime_two)
  simp [coprimeConstFactor_def, hp2, hp]

@[simp, grind =]
lemma coprimeConstFactor_zero : coprimeConstFactor 0 = 1 :=
  coprimeConstFactor_of_not_prime Nat.not_prime_zero

@[simp, grind =]
lemma coprimeConstFactor_one : coprimeConstFactor 1 = 1 :=
  coprimeConstFactor_of_not_prime Nat.not_prime_one

@[simp, grind =]
lemma coprimeOddConstFactor_two : coprimeOddConstFactor 2 = 1 := by
  simp [coprimeOddConstFactor_def]

@[simp, grind =]
lemma coprimeOddConstFactor_of_prime_of_two_lt {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    coprimeOddConstFactor p =
      ((p : ℝ) - 1) ^ (2 * (1 - 1 / (p : ℝ))) / ((p : ℝ) * ((p : ℝ) - 2) ^ (1 - 2 / (p : ℝ))) := by
  simp [coprimeOddConstFactor_def, hp, hp2]

@[simp, grind =]
lemma coprimeOddConstFactor_of_not_prime {p : ℕ} (hp : ¬ p.Prime) :
    coprimeOddConstFactor p = 1 := by
  simp [coprimeOddConstFactor_def, hp]

@[simp, grind =]
lemma coprimeOddConstFactor_zero : coprimeOddConstFactor 0 = 1 :=
  coprimeOddConstFactor_of_not_prime Nat.not_prime_zero

@[simp, grind =]
lemma coprimeOddConstFactor_one : coprimeOddConstFactor 1 = 1 :=
  coprimeOddConstFactor_of_not_prime Nat.not_prime_one

/-- For every `p ≠ 2`, `coprimeOddConstFactor p` agrees with `coprimeConstFactor p`. -/
lemma coprimeOddConstFactor_eq_coprimeConstFactor_of_ne_two {p : ℕ} (hp : p ≠ 2) :
    coprimeOddConstFactor p = coprimeConstFactor p := by
  by_cases hprime : p.Prime
  · have hp2 : 2 < p := lt_of_le_of_ne hprime.two_le hp.symm
    rw [coprimeOddConstFactor_of_prime_of_two_lt hprime hp2,
      coprimeConstFactor_of_prime_of_two_lt hprime hp2]
  · rw [coprimeOddConstFactor_of_not_prime hprime, coprimeConstFactor_of_not_prime hprime]

/-- The infinite product defining `coprimeConst` equals the product over `Nat.Primes`. -/
theorem coprimeConst_eq_tprod_primes :
    coprimeConst = ∏' p : Nat.Primes, coprimeConstFactor p := by
  rw [coprimeConst_def]
  have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := Subtype.val_injective
  refine (hinj.tprod_eq fun p hp ↦ ?_).symm
  have hprime : p.Prime := by
    by_contra hnp
    exact hp (coprimeConstFactor_of_not_prime hnp)
  exact ⟨⟨p, hprime⟩, rfl⟩

/-- The infinite product defining `coprimeOddConst` equals the product over `Nat.Primes`. -/
theorem coprimeOddConst_eq_tprod_primes :
    coprimeOddConst = ∏' p : Nat.Primes, coprimeOddConstFactor p := by
  rw [coprimeOddConst_def]
  have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := Subtype.val_injective
  refine (hinj.tprod_eq fun p hp ↦ ?_).symm
  have hprime : p.Prime := by
    by_contra hnp
    exact hp (coprimeOddConstFactor_of_not_prime hnp)
  exact ⟨⟨p, hprime⟩, rfl⟩

end PrimeFactors

/-! ### Logarithmic Bounds, Positivity, Convergence, and Exact Relations -/

section Convergence

/-- For every odd prime `p > 2`, the logarithm of `coprimeConstFactor p` equals
`2 (1 - 1/p) log(1 - 1/p) - (1 - 2/p) log(1 - 2/p)`. -/
theorem log_coprimeConstFactor_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    Real.log (coprimeConstFactor p) =
      2 * (1 - 1 / (p : ℝ)) * Real.log (1 - 1 / (p : ℝ)) -
        (1 - 2 / (p : ℝ)) * Real.log (1 - 2 / (p : ℝ)) := by
  have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hsub1 : (1 : ℝ) - 1 / (p : ℝ) = ((p : ℝ) - 1) / (p : ℝ) := by field_simp
  have hsub2 : (1 : ℝ) - 2 / (p : ℝ) = ((p : ℝ) - 2) / (p : ℝ) := by field_simp
  rw [coprimeConstFactor_of_prime_of_two_lt hp hp2,
    Real.log_div (Real.rpow_pos_of_pos hp1 _).ne'
      (mul_pos hp0 (Real.rpow_pos_of_pos hp2_pos _)).ne',
    Real.log_mul hp0.ne' (Real.rpow_pos_of_pos hp2_pos _).ne',
    Real.log_rpow hp1, Real.log_rpow hp2_pos,
    hsub1, hsub2, Real.log_div hp1.ne' hp0.ne', Real.log_div hp2_pos.ne' hp0.ne']
  have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'
  field_simp
  ring

/-- Every local factor `coprimeConstFactor p` is strictly positive. -/
theorem coprimeConstFactor_pos (p : ℕ) : 0 < coprimeConstFactor p := by
  by_cases h2 : p = 2
  · subst h2; rw [coprimeConstFactor_two]; norm_num
  · by_cases hp : p.Prime
    · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
      have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      rw [coprimeConstFactor_of_prime_of_two_lt hp hp2]
      exact div_pos (Real.rpow_pos_of_pos (by linarith) _)
        (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _))
    · rw [coprimeConstFactor_of_not_prime hp]; exact zero_lt_one

/-- Every odd-prime local factor `coprimeOddConstFactor p` is strictly positive. -/
theorem coprimeOddConstFactor_pos (p : ℕ) : 0 < coprimeOddConstFactor p := by
  by_cases h2 : p = 2
  · subst h2; rw [coprimeOddConstFactor_two]; exact zero_lt_one
  · rw [coprimeOddConstFactor_eq_coprimeConstFactor_of_ne_two h2]
    exact coprimeConstFactor_pos p

/-- Every local factor `coprimeConstFactor p` is at most `1`. -/
theorem coprimeConstFactor_le_one (p : ℕ) : coprimeConstFactor p ≤ 1 := by
  by_cases h2 : p = 2
  · subst h2; rw [coprimeConstFactor_two]; norm_num
  · by_cases hp : p.Prime
    · have hp2 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm h2)
      have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have hpos : 0 < coprimeConstFactor p := coprimeConstFactor_pos p
      rw [← Real.log_nonpos_iff hpos.le, log_coprimeConstFactor_eq hp hp2]
      have hconv := Real.convexOn_mul_log
      have hmem1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
      have hmem2 : (1 : ℝ) - 2 / (p : ℝ) ∈ Set.Ici (0 : ℝ) := by
        rw [Set.mem_Ici]
        have : 2 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_real
        linarith
      have hmid := hconv.2 hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      have heq : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (1 - 2 / (p : ℝ)) = 1 - 1 / (p : ℝ) := by
        simp only [smul_eq_mul]; ring
      rw [heq] at hmid
      simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hmid
      linarith
    · rw [coprimeConstFactor_of_not_prime hp]

/-- Every odd-prime local factor `coprimeOddConstFactor p` is at most `1`. -/
theorem coprimeOddConstFactor_le_one (p : ℕ) : coprimeOddConstFactor p ≤ 1 := by
  by_cases h2 : p = 2
  · subst h2; rw [coprimeOddConstFactor_two]
  · rw [coprimeOddConstFactor_eq_coprimeConstFactor_of_ne_two h2]
    exact coprimeConstFactor_le_one p

private lemma hasDerivAt_one_sub_mul_log {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u)) (-(Real.log (1 - t) + 1)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t := by
    have hlog := (Real.hasDerivAt_log (sub_pos.mpr ht).ne').comp t h1
    refine hlog.congr_deriv ?_
    have : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
    field_simp
  refine (h1.mul h2).congr_deriv ?_
  have : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
  field_simp; ring

private lemma hasDerivAt_neg_log_one_sub_add_one {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun u : ℝ ↦ -(Real.log (1 - u) + 1)) (1 / (1 - t)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-1 / (1 - t)) t := by
    have hlog := (Real.hasDerivAt_log (sub_pos.mpr ht).ne').comp t h1
    refine hlog.congr_deriv ?_
    have : 1 - t ≠ 0 := (sub_pos.mpr ht).ne'
    field_simp
  refine (h2.add_const 1).neg.congr_deriv ?_
  ring

/-- Quantitative lower bound on the logarithm of an odd-prime factor:
`-(6 : ℝ) / p ^ 2 ≤ Real.log (coprimeConstFactor p)` for every prime `p > 2`. -/
theorem neg_six_div_sq_le_log_coprimeConstFactor {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    -(6 : ℝ) / (p : ℝ) ^ 2 ≤ Real.log (coprimeConstFactor p) := by
  rw [log_coprimeConstFactor_eq hp hp2]
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 3 ≤ p)
  set x : ℝ := 1 / (p : ℝ)
  have hx_pos : 0 < x := one_div_pos.mpr (by linarith)
  have hx_le : x ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
  let h : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t)
  let h' : ℝ → ℝ := fun t ↦ -(Real.log (1 - t) + 1)
  have hh_cont : ContinuousOn h (Set.Icc 0 (2 * x)) := fun t ht ↦
    (hasDerivAt_one_sub_mul_log (by linarith [ht.2])).continuousAt.continuousWithinAt
  have hh_deriv : ∀ t ∈ Set.Ioo 0 (2 * x), HasDerivAt h (h' t) t := fun t ht ↦
    hasDerivAt_one_sub_mul_log (by linarith [ht.2])
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope h h' hx_pos
    (hh_cont.mono (Set.Icc_subset_Icc_right (by linarith)))
    (fun t ht ↦ hh_deriv t ⟨ht.1, ht.2.trans (by linarith)⟩)
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope h h' (by linarith : x < 2 * x)
    (hh_cont.mono (Set.Icc_subset_Icc_left hx_pos.le))
    (fun t ht ↦ hh_deriv t ⟨hx_pos.trans ht.1, ht.2⟩)
  have hc₁_lt_c₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hh'_cont : ContinuousOn h' (Set.Icc c₁ c₂) := fun t ht ↦
    (hasDerivAt_neg_log_one_sub_add_one (by linarith [ht.2, hc₂.2])).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope₃⟩ := exists_hasDerivAt_eq_slope h' (fun t ↦ 1 / (1 - t)) hc₁_lt_c₂
    hh'_cont (fun t ht ↦ hasDerivAt_neg_log_one_sub_add_one (by linarith [ht.2, hc₂.2]))
  have hξ_le : 1 / (1 - ξ) ≤ 3 := by
    have hdenom : 1 / 3 ≤ 1 - ξ := by linarith [hξ.2, hc₂.2]
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hc_diff : c₂ - c₁ ≤ 2 * x := by linarith [hc₁.1, hc₂.2]
  have hh'_diff : h' c₂ - h' c₁ ≤ 6 * x := by
    have heq : h' c₂ - h' c₁ = (1 / (1 - ξ)) * (c₂ - c₁) := by
      have hne : c₂ - c₁ ≠ 0 := (sub_pos.mpr hc₁_lt_c₂).ne'
      rw [hslope₃]; field_simp
    rw [heq]
    nlinarith [sub_pos.mpr hc₁_lt_c₂]
  have h_ident : h (2 * x) - 2 * h x = x * (h' c₂ - h' c₁) := by
    have h0 : h 0 = 0 := by simp [h]
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have h1 : h x = x * h' c₁ := by
      rw [hslope₁, h0, sub_zero, sub_zero]; field_simp
    have h2 : h (2 * x) - h x = x * h' c₂ := by
      rw [hslope₂]
      have : 2 * x - x = x := by ring
      rw [this]; field_simp
    linarith
  have hgoal : -(6 : ℝ) / (p : ℝ) ^ 2 = -(6 * x ^ 2) := by
    simp only [x]; ring
  have hrhs : 2 * (1 - 1 / (p : ℝ)) * Real.log (1 - 1 / (p : ℝ)) -
      (1 - 2 / (p : ℝ)) * Real.log (1 - 2 / (p : ℝ)) = -(h (2 * x) - 2 * h x) := by
    have h2x : 2 * x = 2 / (p : ℝ) := by simp only [x]; ring
    simp only [h, h2x]
    ring
  rw [hgoal, hrhs]
  nlinarith

/-- The logarithmic series `p ↦ Real.log (coprimeConstFactor p)` is summable on `ℕ`. -/
theorem summable_log_coprimeConstFactor :
    Summable (fun p : ℕ ↦ Real.log (coprimeConstFactor p)) := by
  have hdom : Summable (fun p : ℕ ↦ (6 : ℝ) / (p : ℝ) ^ 2) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (6 : ℝ)
  refine hdom.of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop 3] with p hp3
  rw [Real.norm_eq_abs]
  by_cases hp : p.Prime
  · have hp2 : 2 < p := by omega
    have hle0 : Real.log (coprimeConstFactor p) ≤ 0 :=
      Real.log_nonpos (coprimeConstFactor_pos p).le (coprimeConstFactor_le_one p)
    rw [abs_of_nonpos hle0]
    have hlb := neg_six_div_sq_le_log_coprimeConstFactor hp hp2
    rw [neg_div] at hlb
    linarith
  · rw [coprimeConstFactor_of_not_prime hp, Real.log_one, abs_zero]
    positivity

/-- The logarithmic series `p ↦ Real.log (coprimeOddConstFactor p)` is summable on `ℕ`. -/
theorem summable_log_coprimeOddConstFactor :
    Summable (fun p : ℕ ↦ Real.log (coprimeOddConstFactor p)) := by
  refine summable_log_coprimeConstFactor.congr_cofinite ?_
  have hne2 : ∀ᶠ p : ℕ in Filter.cofinite, p ≠ 2 := by
    simp [Filter.eventually_cofinite]
  filter_upwards [hne2] with p hp
  rw [coprimeOddConstFactor_eq_coprimeConstFactor_of_ne_two hp]

/-- The infinite product `∏' p, coprimeConstFactor p` converges. -/
theorem multipliable_coprimeConstFactor : Multipliable coprimeConstFactor :=
  Real.multipliable_of_summable_log coprimeConstFactor_pos summable_log_coprimeConstFactor

/-- The infinite product `∏' p, coprimeOddConstFactor p` converges. -/
theorem multipliable_coprimeOddConstFactor : Multipliable coprimeOddConstFactor :=
  Real.multipliable_of_summable_log coprimeOddConstFactor_pos summable_log_coprimeOddConstFactor

/-- The asymptotic constant `coprimeConst` is strictly positive. -/
theorem coprimeConst_pos : 0 < coprimeConst := by
  rw [coprimeConst_def,
    ← Real.rexp_tsum_eq_tprod coprimeConstFactor_pos summable_log_coprimeConstFactor]
  exact Real.exp_pos _

/-- The odd-prime asymptotic constant `coprimeOddConst` is strictly positive. -/
theorem coprimeOddConst_pos : 0 < coprimeOddConst := by
  rw [coprimeOddConst_def,
    ← Real.rexp_tsum_eq_tprod coprimeOddConstFactor_pos summable_log_coprimeOddConstFactor]
  exact Real.exp_pos _

/-- The asymptotic constant `coprimeConst` is at most `1`. -/
theorem coprimeConst_le_one : coprimeConst ≤ 1 := by
  rw [coprimeConst_def,
    ← Real.rexp_tsum_eq_tprod coprimeConstFactor_pos summable_log_coprimeConstFactor]
  refine Real.exp_le_one_iff.mpr (tsum_nonpos fun p ↦ ?_)
  exact Real.log_nonpos (coprimeConstFactor_pos p).le (coprimeConstFactor_le_one p)

/-- The asymptotic constant satisfies `coprimeConst = (1 / 2) * coprimeOddConst`. -/
theorem coprimeConst_eq_half_mul_odd : coprimeConst = (1 / 2 : ℝ) * coprimeOddConst := by
  rw [coprimeConst_def, coprimeOddConst_def,
    ← Real.rexp_tsum_eq_tprod coprimeConstFactor_pos summable_log_coprimeConstFactor,
    ← Real.rexp_tsum_eq_tprod coprimeOddConstFactor_pos summable_log_coprimeOddConstFactor,
    ← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), ← Real.exp_add]
  congr 1
  rw [summable_log_coprimeConstFactor.tsum_eq_add_tsum_ite 2, coprimeConstFactor_two]
  congr 1
  refine tsum_congr fun p ↦ ?_
  split_ifs with h
  · subst h; rw [coprimeOddConstFactor_two, Real.log_one]
  · rw [coprimeOddConstFactor_eq_coprimeConstFactor_of_ne_two h]

end Convergence

/-! ### Finite Prime Truncation Tail Bounds and Entropy Factor Identities -/

section TruncationAndEntropy

private lemma sum_primes_eq_sum_range_log (W : ℝ) :
    ∑ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, Real.log (coprimeConstFactor p) =
      ∑ p ∈ range (⌊W⌋₊ + 1), Real.log (coprimeConstFactor p) := by
  have hsub : (Icc 1 ⌊W⌋₊).filter Nat.Prime ⊆ range (⌊W⌋₊ + 1) := by
    intro p hp
    rw [mem_filter, mem_Icc] at hp
    rw [mem_range]; omega
  rw [← sum_sdiff hsub]
  have hzero : ∑ p ∈ range (⌊W⌋₊ + 1) \ (Icc 1 ⌊W⌋₊).filter Nat.Prime,
      Real.log (coprimeConstFactor p) = 0 := by
    refine sum_eq_zero fun p hp ↦ ?_
    rcases mem_sdiff.mp hp with ⟨hpr, hpnot⟩
    rw [mem_range] at hpr
    by_cases hprime : p.Prime
    · exact False.elim (hpnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, by omega⟩, hprime⟩))
    · rw [coprimeConstFactor_of_not_prime hprime, Real.log_one]
  rw [hzero, zero_add]

private lemma prod_coprimeConstFactor_eq_half_mul_odd {W : ℝ} (hW : 2 ≤ W) :
    ∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, coprimeConstFactor p =
      (1 / 2 : ℝ) *
        ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, coprimeOddConstFactor p := by
  have hmem2 : (2 : ℕ) ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor hW⟩, Nat.prime_two⟩
  rw [← mul_prod_erase _ _ hmem2, coprimeConstFactor_two]
  congr 1
  refine prod_congr rfl fun p hp ↦ ?_
  exact (coprimeOddConstFactor_eq_coprimeConstFactor_of_ne_two (mem_erase.mp hp).1).symm

private lemma neg_twelve_div_le_tsum_log_tail {W : ℝ} (hW : 2 ≤ W) :
    -(12 / W) ≤ ∑' k : ℕ, Real.log (coprimeConstFactor (k + (⌊W⌋₊ + 1))) := by
  have hN2 : 2 ≤ ⌊W⌋₊ := Nat.le_floor hW
  let N : ℕ := ⌊W⌋₊
  have hnonneg : ∀ k : ℕ, 0 ≤ -Real.log (coprimeConstFactor (k + (N + 1))) := fun k ↦
    neg_nonneg.mpr (Real.log_nonpos (coprimeConstFactor_pos _).le (coprimeConstFactor_le_one _))
  have hbound_range : ∀ n : ℕ,
      ∑ k ∈ range n, -Real.log (coprimeConstFactor (k + (N + 1))) ≤ 12 / W := by
    intro n
    have hpt : ∀ k ∈ range n,
        -Real.log (coprimeConstFactor (k + (N + 1))) ≤
          6 * (((k + (N + 1) : ℕ) : ℝ) ^ 2)⁻¹ := by
      intro k _
      have hp2 : 2 < k + (N + 1) := by omega
      by_cases hprime : (k + (N + 1)).Prime
      · have hlb := neg_six_div_sq_le_log_coprimeConstFactor hprime hp2
        rw [neg_div, div_eq_mul_inv] at hlb
        linarith
      · rw [coprimeConstFactor_of_not_prime hprime, Real.log_one, neg_zero]
        positivity
    have hsub : (range n).image (fun k ↦ k + (N + 1)) ⊆ Ioo N (n + (N + 1)) := by
      intro m hm
      rcases mem_image.mp hm with ⟨k, hk, rfl⟩
      rw [mem_range] at hk
      rw [mem_Ioo]; omega
    have hinj : Set.InjOn (fun k : ℕ ↦ k + (N + 1)) (range n) := fun a _ b _ h ↦ by
      dsimp only at h; omega
    calc ∑ k ∈ range n, -Real.log (coprimeConstFactor (k + (N + 1)))
        ≤ ∑ k ∈ range n, 6 * (((k + (N + 1) : ℕ) : ℝ) ^ 2)⁻¹ := sum_le_sum hpt
      _ = 6 * ∑ k ∈ range n, (((k + (N + 1) : ℕ) : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
      _ = 6 * ∑ m ∈ (range n).image (fun k ↦ k + (N + 1)), ((m : ℝ) ^ 2)⁻¹ := by
            rw [sum_image hinj]
      _ ≤ 6 * ∑ m ∈ Ioo N (n + (N + 1)), ((m : ℝ) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by norm_num)
      _ ≤ 6 * (2 / ((N : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le N (n + (N + 1))) (by norm_num)
      _ ≤ 6 * (2 / W) := by
            have hWlt : W < (N : ℝ) + 1 := Nat.lt_floor_add_one W
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left zero_le_two (by linarith) hWlt.le) (by norm_num)
      _ = 12 / W := by ring
  have hbound : ∑' k : ℕ, -Real.log (coprimeConstFactor (k + (N + 1))) ≤ 12 / W :=
    Real.tsum_le_of_sum_range_le hnonneg hbound_range
  rw [tsum_neg] at hbound
  linarith

/-- Any finite prime truncation upper-bounds the infinite product constant `coprimeConst`. -/
theorem coprimeConst_le_prod_coprimeConstFactor (W : ℝ) :
    coprimeConst ≤ ∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, coprimeConstFactor p := by
  have hlog_eq : Real.log (∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, coprimeConstFactor p) =
      ∑ p ∈ range (⌊W⌋₊ + 1), Real.log (coprimeConstFactor p) := by
    rw [Real.log_prod fun p _ ↦ (coprimeConstFactor_pos p).ne', sum_primes_eq_sum_range_log W]
  have hprod_pos : 0 < ∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, coprimeConstFactor p :=
    prod_pos fun p _ ↦ coprimeConstFactor_pos p
  rw [coprimeConst_def,
    ← Real.rexp_tsum_eq_tprod coprimeConstFactor_pos summable_log_coprimeConstFactor,
    ← Real.exp_log hprod_pos, hlog_eq]
  refine Real.exp_le_exp.mpr ?_
  rw [← summable_log_coprimeConstFactor.sum_add_tsum_nat_add (⌊W⌋₊ + 1)]
  have htail_nonpos : ∑' k : ℕ, Real.log (coprimeConstFactor (k + (⌊W⌋₊ + 1))) ≤ 0 :=
    tsum_nonpos fun k ↦
      Real.log_nonpos (coprimeConstFactor_pos _).le (coprimeConstFactor_le_one _)
  linarith

/-- Truncation tail bound: the product of `coprimeConstFactor p` over primes `p ≤ W` exceeds
`coprimeConst` by a factor of at most `exp (12 / W)`. -/
theorem prod_coprimeConstFactor_le_exp_mul {W : ℝ} (hW : 2 ≤ W) :
    ∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, coprimeConstFactor p ≤
      Real.exp (12 / W) * coprimeConst := by
  have hlog_eq : Real.log (∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, coprimeConstFactor p) =
      ∑ p ∈ range (⌊W⌋₊ + 1), Real.log (coprimeConstFactor p) := by
    rw [Real.log_prod fun p _ ↦ (coprimeConstFactor_pos p).ne', sum_primes_eq_sum_range_log W]
  have hprod_pos : 0 < ∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, coprimeConstFactor p :=
    prod_pos fun p _ ↦ coprimeConstFactor_pos p
  rw [coprimeConst_def,
    ← Real.rexp_tsum_eq_tprod coprimeConstFactor_pos summable_log_coprimeConstFactor,
    ← Real.exp_log hprod_pos, hlog_eq, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  rw [← summable_log_coprimeConstFactor.sum_add_tsum_nat_add (⌊W⌋₊ + 1)]
  linarith [neg_twelve_div_le_tsum_log_tail hW]

/-- Any finite odd-prime truncation upper-bounds `coprimeOddConst`. -/
theorem coprimeOddConst_le_prod_coprimeOddConstFactor (W : ℝ) :
    coprimeOddConst ≤
      ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, coprimeOddConstFactor p := by
  have hsub : ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2 ⊆ range (⌊W⌋₊ + 1) := by
    intro p hp
    rw [mem_erase, mem_filter, mem_Icc] at hp
    rw [mem_range]; omega
  have hlog_eq : Real.log (∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2,
        coprimeOddConstFactor p) =
      ∑ p ∈ range (⌊W⌋₊ + 1), Real.log (coprimeOddConstFactor p) := by
    rw [Real.log_prod fun p _ ↦ (coprimeOddConstFactor_pos p).ne', ← sum_sdiff hsub]
    have hzero : ∑ p ∈ range (⌊W⌋₊ + 1) \ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2,
        Real.log (coprimeOddConstFactor p) = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      rcases mem_sdiff.mp hp with ⟨hpr, hpnot⟩
      rw [mem_range] at hpr
      by_cases h2 : p = 2
      · subst h2; rw [coprimeOddConstFactor_two, Real.log_one]
      · by_cases hprime : p.Prime
        · exact False.elim (hpnot (mem_erase.mpr
            ⟨h2, mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, by omega⟩, hprime⟩⟩))
        · rw [coprimeOddConstFactor_of_not_prime hprime, Real.log_one]
    rw [hzero, zero_add]
  have hprod_pos :
      0 < ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, coprimeOddConstFactor p :=
    prod_pos fun p _ ↦ coprimeOddConstFactor_pos p
  rw [coprimeOddConst_def,
    ← Real.rexp_tsum_eq_tprod coprimeOddConstFactor_pos summable_log_coprimeOddConstFactor,
    ← Real.exp_log hprod_pos, hlog_eq]
  refine Real.exp_le_exp.mpr ?_
  rw [← summable_log_coprimeOddConstFactor.sum_add_tsum_nat_add (⌊W⌋₊ + 1)]
  have htail_nonpos : ∑' k : ℕ, Real.log (coprimeOddConstFactor (k + (⌊W⌋₊ + 1))) ≤ 0 :=
    tsum_nonpos fun k ↦
      Real.log_nonpos (coprimeOddConstFactor_pos _).le (coprimeOddConstFactor_le_one _)
  linarith

/-- Odd-prime truncation tail bound: the product of `coprimeOddConstFactor p` over odd primes
`2 < p ≤ W` exceeds `coprimeOddConst` by a factor of at most `exp (12 / W)`. -/
theorem prod_coprimeOddConstFactor_le_exp_mul {W : ℝ} (hW : 2 ≤ W) :
    ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, coprimeOddConstFactor p ≤
      Real.exp (12 / W) * coprimeOddConst := by
  have hmain := prod_coprimeConstFactor_le_exp_mul hW
  rw [prod_coprimeConstFactor_eq_half_mul_odd hW, coprimeConst_eq_half_mul_odd] at hmain
  linarith

/-- Algebraic entropy-ratio identity at an odd prime `p > 2`: the product of marginal and joint
entropy exponentials equals `coprimeConstFactor p`. -/
theorem coprimeConstFactor_eq_entropy_ratio {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ))) ^ 2 *
      ((1 - 2 / (p : ℝ)) ^ (-(1 - 2 / (p : ℝ))) * (1 / (p : ℝ)) ^ (-(2 / (p : ℝ)))) =
      coprimeConstFactor p := by
  have hp_real : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < p := by linarith
  have h1p : (0 : ℝ) < 1 / (p : ℝ) := one_div_pos.mpr hp0
  have h1sub1 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one hp0).mpr (by linarith)
    linarith
  have h1sub2 : (0 : ℝ) < 1 - 2 / (p : ℝ) := by
    have : 2 / (p : ℝ) < 1 := (div_lt_one hp0).mpr hp_real
    linarith
  have hlhs_pos :
      0 < ((1 - 1 / (p : ℝ)) ^ (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (1 / (p : ℝ))) ^ 2 *
        ((1 - 2 / (p : ℝ)) ^ (-(1 - 2 / (p : ℝ))) * (1 / (p : ℝ)) ^ (-(2 / (p : ℝ)))) :=
    mul_pos (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos h1sub1 _) (Real.rpow_pos_of_pos h1p _)))
      (mul_pos (Real.rpow_pos_of_pos h1sub2 _) (Real.rpow_pos_of_pos h1p _))
  rw [← Real.exp_log hlhs_pos, ← Real.exp_log (coprimeConstFactor_pos p)]
  congr 1
  rw [log_coprimeConstFactor_eq hp hp2,
    Real.log_mul
      (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos h1sub1 _)
        (Real.rpow_pos_of_pos h1p _))).ne'
      (mul_pos (Real.rpow_pos_of_pos h1sub2 _) (Real.rpow_pos_of_pos h1p _)).ne',
    Real.log_pow, Real.log_mul (Real.rpow_pos_of_pos h1sub1 _).ne' (Real.rpow_pos_of_pos h1p _).ne',
    Real.log_mul (Real.rpow_pos_of_pos h1sub2 _).ne' (Real.rpow_pos_of_pos h1p _).ne',
    Real.log_rpow h1sub1, Real.log_rpow h1p, Real.log_rpow h1sub2, Real.log_rpow h1p]
  push_cast
  ring

/-- Algebraic entropy-ratio identity at `p = 2`. -/
theorem coprimeConstFactor_two_eq_entropy_ratio :
    ((1 - 1 / (2 : ℝ)) ^ (1 - 1 / (2 : ℝ)) * (1 / (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 *
      ((1 / (2 : ℝ)) ^ (-(1 : ℝ))) = coprimeConstFactor 2 := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, coprimeConstFactor_two]
  have hlhs_pos :
      0 < ((1 / (2 : ℝ)) ^ (1 / (2 : ℝ)) * (1 / (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 *
        ((1 / (2 : ℝ)) ^ (-(1 : ℝ))) :=
    mul_pos (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos h12 _) (Real.rpow_pos_of_pos h12 _)))
      (Real.rpow_pos_of_pos h12 _)
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hlhs_pos) (Set.mem_Ioi.mpr h12)
  rw [Real.log_mul
      (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos h12 _) (Real.rpow_pos_of_pos h12 _))).ne'
      (Real.rpow_pos_of_pos h12 _).ne',
    Real.log_pow, Real.log_mul (Real.rpow_pos_of_pos h12 _).ne' (Real.rpow_pos_of_pos h12 _).ne',
    Real.log_rpow h12, Real.log_rpow h12]
  push_cast
  ring

end TruncationAndEntropy

/-! ### Mertens Reciprocal-Sum and Euler-Product Bounds -/

section MertensBounds

/-- Eventually as `W → ∞`, the sum of prime reciprocals `∑_{p ≤ W} 1 / p` is at most
`2 * log (log W)`. -/
theorem eventually_sum_inv_prime_le :
    ∀ᶠ W : ℝ in atTop,
      ∑ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤ 2 * Real.log (Real.log W) := by
  have h1 : ∀ᶠ W : ℝ in atTop,
      EulerProduct.mertensSecondSum W - Real.log (Real.log W) <
        EulerProduct.meisselMertensConstant + 1 :=
    EulerProduct.tendsto_mertensSecondSum_sub_log_log.eventually
      (Iio_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ W : ℝ in atTop,
      EulerProduct.meisselMertensConstant + 1 ≤ Real.log (Real.log W) :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop _
  filter_upwards [h1, h2] with W hW1 hW2
  rw [← Nat.primesLE_eq_filter_Icc_one, ← EulerProduct.mertensSecondSum_eq]
  linarith

/-- There exists `c > 0` such that eventually as `W → ∞`,
`c / log W ≤ ∏_{p ≤ W} (1 - 1 / p)`. -/
theorem eventually_prod_one_sub_inv_prime_ge :
    ∃ c > 0, ∀ᶠ W : ℝ in atTop,
      c / Real.log W ≤ ∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p) := by
  set L : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hL : 0 < L := Real.exp_pos _
  refine ⟨L / 2, half_pos hL, ?_⟩
  have htend := EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log.eventually
    (Ioi_mem_nhds (half_lt_self hL))
  filter_upwards [htend, eventually_ge_atTop (2 : ℝ)] with W hW hW2
  have hlogW : 0 < Real.log W := Real.log_pos (by linarith)
  rw [div_le_iff₀ hlogW]
  exact hW.le

/-- There exists `c > 0` such that eventually as `W → ∞`,
`c / log W ≤ ∏_{2 < p ≤ W} (1 - 1 / p)`. -/
theorem eventually_prod_one_sub_inv_oddPrime_ge :
    ∃ c > 0, ∀ᶠ W : ℝ in atTop,
      c / Real.log W ≤ ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, (1 - (1 : ℝ) / p) := by
  obtain ⟨c, hc, hW⟩ := eventually_prod_one_sub_inv_prime_ge
  refine ⟨c, hc, ?_⟩
  filter_upwards [hW, eventually_ge_atTop (2 : ℝ)] with W hWc hW2
  have hmem2 : (2 : ℕ) ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, Nat.le_floor hW2⟩, Nat.prime_two⟩
  have hsplit : ∏ p ∈ (Icc 1 ⌊W⌋₊).filter Nat.Prime, (1 - (1 : ℝ) / p) =
      (1 / 2 : ℝ) * ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, (1 - (1 : ℝ) / p) := by
    rw [← mul_prod_erase _ _ hmem2]
    norm_num
  have hnonneg : 0 ≤ ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, (1 - (1 : ℝ) / p) := by
    refine prod_nonneg fun p hp ↦ ?_
    have hp_prime : p.Prime := (mem_filter.mp (mem_erase.mp hp).2).2
    have h1 : (1 : ℝ) / p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hp_prime.pos)).mpr
      (by exact_mod_cast hp_prime.one_le)
    linarith
  linarith

/-- There exists `c > 0` such that eventually as `W → ∞`,
`c / (log W)^2 ≤ ∏_{2 < p ≤ W} (1 - 2 / p)`. -/
theorem eventually_prod_one_sub_two_inv_oddPrime_ge :
    ∃ c > 0, ∀ᶠ W : ℝ in atTop,
      c / (Real.log W) ^ 2 ≤ ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, (1 - (2 : ℝ) / p) := by
  set L : ℝ := (EulerProduct.mertensGenConst 2) ^ (2 : ℝ)
  have hL : 0 < L := Real.rpow_pos_of_pos (EulerProduct.mertensGenConst_pos 2) 2
  refine ⟨L / 2, half_pos hL, ?_⟩
  have htend := (EulerProduct.tendsto_mertensGenProd_mul_rpow_log (by norm_num : (0 : ℝ) < 2))
    |>.eventually (Ioi_mem_nhds (half_lt_self hL))
  filter_upwards [htend, eventually_ge_atTop (2 : ℝ)] with W hW hW2
  have hlogW : 0 < Real.log W := Real.log_pos (by linarith)
  have hset : (Icc 1 ⌊W⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (2 : ℝ) < (p : ℝ)) =
      ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2 := by
    ext p
    simp only [mem_filter, mem_erase, mem_Icc]
    refine ⟨fun ⟨⟨h1, h2⟩, hp, hp2⟩ ↦ ?_, fun ⟨hne, ⟨h1, h2⟩, hp⟩ ↦ ?_⟩
    · have hp2_nat : 2 < p := by exact_mod_cast hp2
      exact ⟨hp2_nat.ne', ⟨h1, h2⟩, hp⟩
    · have hp2_nat : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hne)
      exact ⟨⟨h1, h2⟩, hp, by exact_mod_cast hp2_nat⟩
  have hprod : EulerProduct.mertensGenProd 2 W =
      ∏ p ∈ ((Icc 1 ⌊W⌋₊).filter Nat.Prime).erase 2, (1 - (2 : ℝ) / p) := by
    rw [EulerProduct.mertensGenProd_apply, hset]
  rw [hprod, show (Real.log W) ^ (2 : ℝ) = (Real.log W) ^ 2 by norm_cast] at hW
  rw [div_le_iff₀ (sq_pos_of_pos hlogW)]
  exact hW.le

end MertensBounds

end Papers.arxiv_2203_06268
