module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "On a conjecture of R. M.
   Murty and V. K. Murty", arXiv:2208.06704 (v1), https://arxiv.org/abs/2208.06704. Original
   paper copyright (c) 2022 Yuchen Ding, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.ShiftedPrimeOmega

import PaperLib.NumberTheory.Sieve.BombieriVinogradovLi
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2208_06704.UpperBound

/-!
# Restricted-LCM Second-Moment Asymptotic and Analysis of Un-truncated Identities

This module analyzes the prime-pair least-common-multiple and totient-weighted progression
identities quoted in `arXiv:2208.06704v1` (`main.tex` Equation (1), line 119, and line 156, citing
R. M. Murty and V. K. Murty, *Hardy–Ramanujan J.* **44** (2021), eq. (4.10) and p. 6):

1. **Sharp repaired restricted-LCM asymptotic**: retaining the condition
   $\mathrm{lcm}(p - 1, q - 1) \le \lfloor x \rfloor_+$ where
   $\lfloor x / \mathrm{lcm}(p - 1, q - 1) \rfloor$ is nonzero, Murty and Murty's linear prime-pair
   LCM bound yields
   \[
     \sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2
     = \sum_{\substack{p, q \le \lfloor x \rfloor_+ \\
         \mathrm{lcm}(p - 1, q - 1) \le \lfloor x \rfloor_+}}
         \frac{x}{\mathrm{lcm}(p - 1, q - 1)} + O(x).
   \]
2. **Asymptotic size of the omitted tail $\mathrm{lcm}(p - 1, q - 1) > \lfloor x \rfloor_+$**:
   combining the composite-modulus Bombieri–Vinogradov theorem with dyadic prime blocks in
   $(x^{7/8}, x]$ shows that the unrestricted sums exceed
   $\sum_{1 \le n \le \lfloor x \rfloor_+} \omega^*(n)^2$ by at least $c x \log x$ for all
   sufficiently large $x$, so the un-truncated $+ O(x)$ relations do not hold as $x \to \infty$.

## Main declarations

- `Papers.arxiv_2208_06704.exists_abs_sum_omegaStar_sq_sub_restricted_lcm_le`,
  `Papers.arxiv_2208_06704.isBigO_sum_omegaStar_sq_sub_restricted_lcm`: sharp $O(x)$ asymptotic
  between $\sum_{n \le \lfloor x \rfloor_+} \omega^*(n)^2$ and the
  $\mathrm{lcm}(p - 1, q - 1) \le \lfloor x \rfloor_+$-restricted prime-pair sum.
- `Papers.arxiv_2208_06704.exists_le_unrestricted_lcm_sub_sum_omegaStar_sq`,
  `Papers.arxiv_2208_06704.exists_le_totient_primesCongrOne_sq_sub_sum_omegaStar_sq`:
  $\Omega(x \log x)$ lower bounds on the difference between the un-truncated sums and
  $\sum_{n \le \lfloor x \rfloor_+} \omega^*(n)^2$.
- `Papers.arxiv_2208_06704.not_isBigO_sum_omegaStar_sq_sub_unrestricted_lcm`,
  `Papers.arxiv_2208_06704.not_exists_abs_sum_omegaStar_sq_sub_unrestricted_lcm_le`,
  `Papers.arxiv_2208_06704.not_isBigO_sum_omegaStar_sq_sub_totient_primesCongrOne_sq`,
  `Papers.arxiv_2208_06704.not_exists_abs_sum_omegaStar_sq_sub_totient_primesCongrOne_sq_le`:
  formal refutations of the un-truncated $O(x)$ remainder statements as $x \to \infty$.

## Source correspondence

`main.tex` (`arXiv:2208.06704v1`):
- Equation (1) (`\label{eq1}`, `main.tex` line 119) and `main.tex` line 156 (repaired restricted-LCM
  form and analysis of the omitted tail $\mathrm{lcm}(p - 1, q - 1) > \lfloor x \rfloor_+$).

## Formalization Notes

In `arXiv:2208.06704v1`, Equation (1) (`main.tex` line 119) and the display on `main.tex` line 156
(quoted from R. M. Murty and V. K. Murty, *Hardy–Ramanujan J.* **44** (2021), eq. (4.10) and p. 6)
state $\sum_{n \le x} \omega^*(n)^2 = x \sum_{d \le x} \varphi(d) (\sum_{p \le x,\, p \equiv 1
\pmod d} \frac{1}{p - 1})^2 + O(x)$ and $\sum_{n \le x} \omega^*(n)^2 = \sum_{p, q \le x}
\frac{x}{[p - 1, q - 1]} + O(x)$ without restricting to $[p - 1, q - 1] \le x$. Because pairs with
$[p - 1, q - 1] > x$ contribute $0$ to $\lfloor x / [p - 1, q - 1] \rfloor$ yet contribute at least
$c x \log x$ to $\sum_{p, q \le x} x / [p - 1, q - 1]$, the un-truncated remainders are of order
$x \log x$ rather than $O(x)$ (`not_isBigO_sum_omegaStar_sq_sub_totient_primesCongrOne_sq`,
`not_isBigO_sum_omegaStar_sq_sub_unrestricted_lcm`). Retaining $[p - 1, q - 1] \le \lfloor x
\rfloor_+$ restores the $O(x)$ remainder (`exists_abs_sum_omegaStar_sq_sub_restricted_lcm_le`),
and the paper's main order-of-magnitude bounds $\sum_{n \le x} \omega^*(n)^2 \asymp x \log x$ and
$\sum_{p, q \le x} 1 / [p - 1, q - 1] \asymp \log x$ remain unaffected (using the
$\sqrt{x}$-truncated lower bound
`Nat.mul_sum_totient_primesCongrOne_sqrt_sub_le_sum_Icc_omegaStar_sq`).
-/

public section

open Finset Nat

namespace Papers.arxiv_2208_06704

/-! ### Repaired Restricted-LCM Second-Moment Asymptotic -/

section RepairedAsymptotic

/-- Sharp restricted-LCM second-moment approximation: there exists $C > 0$ such that for all
$x \ge 1$,
$\bigl|\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2 -
\sum_{p, q \le \lfloor x \rfloor_+,\, \mathrm{lcm}(p - 1, q - 1) \le \lfloor x \rfloor_+}
\frac{x}{\mathrm{lcm}(p - 1, q - 1)}\bigr| \le C x$. -/
theorem exists_abs_sum_omegaStar_sq_sub_restricted_lcm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) -
        ∑ pq ∈ (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
            (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
          x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ)| ≤ C * x := by
  obtain ⟨C_mm, hC_mm_pos, hC_mm⟩ := exists_card_prime_pairs_lcm_sub_one_le
  refine ⟨5 + C_mm, by positivity, fun x hx ↦ ?_⟩
  let S₂ : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2
  let S₂' : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, (Nat.omegaStarLE x n : ℝ) ^ 2
  let P_res := (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
    (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊)
  let R_x : ℝ := ∑ pq ∈ P_res, x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ)
  have hbds := Nat.sum_Icc_omegaStar_sq_sub_omegaStarLE_sq_bounds hx
  have hsqrt_x : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have habs1 : |S₂ - S₂'| ≤ 5 * x := by
    rw [abs_of_nonneg hbds.1]; linarith
  have hS₂'_eq : S₂' = ∑ pq ∈ P_res, ((⌊x⌋₊ / ((pq.1 - 1).lcm (pq.2 - 1)) : ℕ) : ℝ) := by
    have hid : S₂' = ∑ pq ∈ Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊,
        ((⌊x⌋₊ / ((pq.1 - 1).lcm (pq.2 - 1)) : ℕ) : ℝ) := by
      dsimp only [S₂']; rw [Finset.sum_product]; dsimp only
      exact_mod_cast Nat.sum_Icc_omegaStarLE_sq_eq x ⌊x⌋₊
    rw [hid, ← Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊)
      (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊)]
    have hzero : (∑ pq ∈ (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
        (fun pq : ℕ × ℕ ↦ ¬ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        ((⌊x⌋₊ / ((pq.1 - 1).lcm (pq.2 - 1)) : ℕ) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun pq hpq ↦ by
        rw [Nat.div_eq_of_lt (not_le.mp (mem_filter.mp hpq).2), Nat.cast_zero]
    rw [hzero, add_zero]
  have hdiff_res : 0 ≤ R_x - S₂' ∧ R_x - S₂' ≤ (P_res.card : ℝ) := by
    rw [hS₂'_eq, ← Finset.sum_sub_distrib]
    have hpt : ∀ pq ∈ P_res,
        0 ≤ x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ) -
            ((⌊x⌋₊ / ((pq.1 - 1).lcm (pq.2 - 1)) : ℕ) : ℝ) ∧
          x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ) -
            ((⌊x⌋₊ / ((pq.1 - 1).lcm (pq.2 - 1)) : ℕ) : ℝ) ≤ 1 := fun ⟨p, q⟩ hpq ↦ by
      rcases mem_product.mp (mem_filter.mp hpq).1 with ⟨hp, hq⟩
      have hp2 := (Nat.prime_of_mem_primesLE hp).two_le
      have hq2 := (Nat.prime_of_mem_primesLE hq).two_le
      set L := (p - 1).lcm (q - 1)
      have hL_nat : 0 < L := Nat.lcm_pos (by omega) (by omega)
      have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL_nat
      have hlo : ((⌊x⌋₊ / L : ℕ) : ℝ) ≤ x / (L : ℝ) := (le_div_iff₀ hL_pos).mpr <|
        (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ L : ((⌊x⌋₊ / L : ℕ) : ℝ) * L ≤ ⌊x⌋₊).trans
          (Nat.floor_le (by linarith))
      have hhi : x / (L : ℝ) ≤ ((⌊x⌋₊ / L : ℕ) : ℝ) + 1 := (div_le_iff₀ hL_pos).mpr <| by
        have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (((⌊x⌋₊ / L + 1) * L : ℕ) : ℝ) := by
          exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ ⌊x⌋₊ hL_nat)
        push_cast at h1; linarith [Nat.lt_floor_add_one x]
      exact ⟨by linarith, by linarith⟩
    refine ⟨Finset.sum_nonneg fun pq hpq ↦ (hpt pq hpq).1,
      (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun pq hpq ↦ (hpt pq hpq).2).trans_eq (by simp)⟩
  have hcard_res : (P_res.card : ℝ) ≤ C_mm * x := by
    have hsub : P_res ⊆ (Nat.primesLE (⌊x⌋₊ + 1) ×ˢ Nat.primesLE (⌊x⌋₊ + 1)).filter
        (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊) := fun ⟨p, q⟩ hpq ↦ by
      rcases mem_filter.mp hpq with ⟨hpqP, hlcm⟩
      rcases mem_product.mp hpqP with ⟨hp, hq⟩
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (Nat.le_succ _),
          (Nat.mem_primesLE.mp hp).2⟩,
         Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hq).1.trans (Nat.le_succ _),
          (Nat.mem_primesLE.mp hq).2⟩⟩, hlcm⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hC_mm x hx)
  have habs2 : |S₂' - R_x| ≤ C_mm * x := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_res.1]; exact hdiff_res.2.trans hcard_res
  calc |S₂ - R_x| = |(S₂ - S₂') + (S₂' - R_x)| := by ring_nf
    _ ≤ |S₂ - S₂'| + |S₂' - R_x| := abs_add_le _ _
    _ ≤ 5 * x + C_mm * x := _root_.add_le_add habs1 habs2
    _ = (5 + C_mm) * x := by ring

/-- Big-$O$ formulation of the repaired restricted-LCM second-moment asymptotic as
$x \to \infty$. -/
theorem isBigO_sum_omegaStar_sq_sub_restricted_lcm :
    Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) -
        ∑ pq ∈ (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
            (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
          x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ))
      (fun x : ℝ ↦ x) := by
  obtain ⟨C, _, hC⟩ := exists_abs_sum_omegaStar_sq_sub_restricted_lcm_le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun x hx ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]
  exact hC x hx

end RepairedAsymptotic

/-! ### Order-$x \log x$ Lower Bound on the Omitted Tail and Refutation of Un-truncated Bounds -/

section OmittedTailAndDisproof

private lemma rpow_log_le_mul_rpow_pos {s : ℝ} (hs : 0 < s) (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℝ, 3 ≤ z → (Real.log z) ^ R ≤ K * z ^ s := by
  let m : ℕ := ⌈max R 0⌉₊
  refine ⟨(m.factorial : ℝ) / s ^ m, by positivity, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z := by linarith
  have hlog1 : 1 ≤ Real.log z :=
    (Real.le_log_iff_exp_le hz_pos).mpr (Real.exp_one_lt_three.le.trans hz)
  have hrpow : (Real.log z) ^ R ≤ (Real.log z) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 ((le_max_left R 0).trans (Nat.le_ceil _))
  have hexp := Real.pow_div_factorial_le_exp (s * Real.log z) (by positivity) m
  rw [mul_pow, show Real.exp (s * Real.log z) = z ^ s by
    rw [Real.rpow_def_of_pos hz_pos, mul_comm]] at hexp
  refine hrpow.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs m), mul_comm]
  exact ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp hexp).trans_eq (mul_comm _ _)

private noncomputable def highPrimes (x : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ x ^ (3 / 4 : ℝ) < ((p - 1 : ℕ) : ℝ))

private lemma omitted_tail_ge_totient_sq_sub_bad {x : ℝ} (hx : 2 ≤ x) :
    let P_hi := highPrimes x
    let D_lo := Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊
    x * (∑ d ∈ D_lo, (d.totient : ℝ) *
        (∑ p ∈ P_hi.filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2) -
      x * (∑ d ∈ D_lo, (d.totient : ℝ) *
        ∑ pq ∈ (P_hi ×ˢ P_hi).filter
            (fun pq : ℕ × ℕ ↦ (d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1) ∧
              (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
          (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) ≤
      ∑ pq ∈ (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
          (fun pq : ℕ × ℕ ↦ ¬ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ) := by
  have hx0 : 0 ≤ x := by linarith
  let P_hi := highPrimes x
  let D_lo := Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊
  have hsub_P : (P_hi ×ˢ P_hi).filter (fun pq : ℕ × ℕ ↦ ¬ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊) ⊆
      (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
        (fun pq : ℕ × ℕ ↦ ¬ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊) :=
    Finset.filter_subset_filter _ (Finset.product_subset_product
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hpt : ∀ pq ∈ P_hi ×ˢ P_hi,
      (∑ d ∈ D_lo, if d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1 then
          x * ((d.totient : ℝ) * (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) else 0) ≤
        x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ) := fun ⟨p, q⟩ hpq ↦ by
    rcases mem_product.mp hpq with ⟨hp, hq⟩
    have hp_pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hq_pr := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
    have ha_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_pr.one_lt
    have hb_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_pr.one_lt
    have haR : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast ha_pos
    have hbR : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hb_pos
    have hlcmR : (0 : ℝ) < (((p - 1).lcm (q - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lcm_pos ha_pos hb_pos
    have hmul : (((p - 1).gcd (q - 1) : ℕ) : ℝ) * (((p - 1).lcm (q - 1) : ℕ) : ℝ) =
        ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm (p - 1) (q - 1)
    have hinv_eq : x / (((p - 1).lcm (q - 1) : ℕ) : ℝ) =
        x * ((((p - 1).gcd (q - 1) : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹ * ((q - 1 : ℕ) : ℝ)⁻¹)) := by
      field_simp [haR.ne', hbR.ne', hlcmR.ne']; nlinarith
    have hsub_div : D_lo.filter (fun d ↦ d ∣ p - 1 ∧ d ∣ q - 1) ⊆
        ((p - 1).gcd (q - 1)).divisors := fun d hd ↦
      Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (mem_filter.mp hd).2.1 (mem_filter.mp hd).2.2,
        (Nat.gcd_pos_of_pos_left _ ha_pos).ne'⟩
    have htot_le : (∑ d ∈ D_lo.filter (fun d ↦ d ∣ p - 1 ∧ d ∣ q - 1), (d.totient : ℝ)) ≤
        (((p - 1).gcd (q - 1) : ℕ) : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ ↦ by positivity).trans_eq
        (by exact_mod_cast Nat.sum_totient ((p - 1).gcd (q - 1)))
    rw [← Finset.sum_filter, hinv_eq]
    refine (le_of_eq ?_).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htot_le (by positivity)) hx0)
    rw [Finset.sum_mul, Finset.mul_sum]
  have h1 := (Finset.sum_le_sum fun pq hpq ↦ hpt pq (mem_filter.mp hpq).1).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_P fun _ _ _ ↦ by positivity)
  refine (le_of_eq ?_).trans h1
  rw [Finset.sum_comm]
  have hfull : ∀ d ∈ D_lo,
      (∑ pq ∈ (P_hi ×ˢ P_hi).filter (fun pq : ℕ × ℕ ↦ ¬ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        if d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1 then
          x * ((d.totient : ℝ) * (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) else 0) =
      x * ((d.totient : ℝ) * (∑ p ∈ P_hi.filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2) -
      x * ((d.totient : ℝ) * ∑ pq ∈ (P_hi ×ˢ P_hi).filter
          (fun pq : ℕ × ℕ ↦ (d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1) ∧
            (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) := fun d _ ↦ by
    have hadd := Finset.sum_filter_add_sum_filter_not (P_hi ×ˢ P_hi)
      (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊)
      (fun pq : ℕ × ℕ ↦ if d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1 then
        x * ((d.totient : ℝ) * (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) else 0)
    have hprod_sq : (∑ pq ∈ P_hi ×ˢ P_hi, if d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1 then
        x * ((d.totient : ℝ) * (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) else 0) =
        x * ((d.totient : ℝ) *
          (∑ p ∈ P_hi.filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2) := by
      rw [sq, Finset.sum_product]; dsimp only
      rw [Finset.sum_filter, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      by_cases hp : d ∣ p - 1 <;> by_cases hq : d ∣ q - 1 <;> simp [hp, hq]
    have hbad_rw : (∑ pq ∈ (P_hi ×ˢ P_hi).filter
        (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        if d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1 then
          x * ((d.totient : ℝ) * (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) else 0) =
        x * ((d.totient : ℝ) * ∑ pq ∈ (P_hi ×ˢ P_hi).filter
            (fun pq : ℕ × ℕ ↦ (d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1) ∧
              (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
          (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) := by
      rw [← Finset.sum_filter, Finset.filter_filter, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr (by ext pq; simp [and_comm]) fun _ _ ↦ by ring
    linarith
  rw [Finset.sum_congr rfl hfull, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma sum_Icc_inv_sq_tail_le {K₀ : ℕ} (hK₀ : 1 ≤ K₀) (N : ℕ) :
    (∑ k ∈ Icc K₀ N, 1 / (k : ℝ) ^ 2) ≤ 2 / (K₀ : ℝ) := by
  by_cases hKN : N < K₀
  · rw [Finset.Icc_eq_empty_of_lt hKN, Finset.sum_empty]; positivity
  have hle : K₀ ≤ N := not_lt.mp hKN
  have hstep : ∀ k ∈ Ico K₀ (N + 1),
      1 / (k : ℝ) ^ 2 ≤ 2 / (k : ℝ) - 2 / ((k + 1 : ℕ) : ℝ) := fun k hk ↦ by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hK₀.trans (mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show 2 / (k : ℝ) - 2 / ((k + 1 : ℕ) : ℝ) = 2 / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) by
      push_cast; field_simp [hk_pos.ne']; ring, div_le_div_iff₀ (pow_pos hk_pos 2)
      (mul_pos hk_pos hk1_pos)]
    push_cast; nlinarith
  have htele : ∀ m : ℕ, K₀ ≤ m →
      (∑ k ∈ Ico K₀ m, (2 / (k : ℝ) - 2 / ((k + 1 : ℕ) : ℝ))) =
        2 / (K₀ : ℝ) - 2 / (m : ℝ) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ r hr ih => rw [Finset.sum_Ico_succ_top hr, ih]; ring
  rw [show Icc K₀ N = Ico K₀ (N + 1) by ext k; simp only [mem_Icc, mem_Ico]; omega]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [htele (N + 1) (hle.trans (Nat.le_succ N))]
  linarith [show (0 : ℝ) ≤ 2 / ((N + 1 : ℕ) : ℝ) by positivity]

private lemma sum_primesLE_dvd_sub_one_inv_le {x : ℝ} (hx : 1 ≤ x) {M : ℕ} (hM : 1 ≤ M) :
    (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ M ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ≤
      (M : ℝ)⁻¹ * (Real.log x + 1) := by
  have hfx1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have hharm_x : (∑ r ∈ Icc 1 ⌊x⌋₊, (r : ℝ)⁻¹) ≤ Real.log x + 1 := by
    linarith [Nat.sum_Icc_inv_le_log_add_one hfx1,
      Real.log_le_log (by exact_mod_cast hfx1) (Nat.floor_le (by linarith))]
  have hinj : Set.InjOn (fun p : ℕ ↦ (p - 1) / M)
      ↑((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ M ∣ p - 1)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rcases mem_filter.mp (mem_coe.mp hp₁) with ⟨hp₁L, hMp₁⟩
    rcases mem_filter.mp (mem_coe.mp hp₂) with ⟨hp₂L, hMp₂⟩
    have := (Nat.prime_of_mem_primesLE hp₁L).two_le
    have := (Nat.prime_of_mem_primesLE hp₂L).two_le
    have hsub : p₁ - 1 = p₂ - 1 := by
      dsimp only at heq; rw [← Nat.mul_div_cancel' hMp₁, heq, Nat.mul_div_cancel' hMp₂]
    omega
  have hrew : (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ M ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) =
      (M : ℝ)⁻¹ * ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ M ∣ p - 1),
        ((((p - 1) / M : ℕ) : ℝ)⁻¹) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (mem_filter.mp hp).2]
  rw [hrew, ← Finset.sum_image (f := fun r : ℕ ↦ (r : ℝ)⁻¹) hinj]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (t := Icc 1 ⌊x⌋₊)
    (fun r hr ↦ ?_) fun _ _ _ ↦ by positivity).trans hharm_x) (by positivity)
  rcases mem_image.mp hr with ⟨p, hp, rfl⟩
  rcases mem_filter.mp hp with ⟨hpL, hMp⟩
  rcases Nat.mem_primesLE.mp hpL with ⟨hpx, hpr⟩
  exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := hpr.two_le; omega) hMp) hM,
    (Nat.div_le_self _ _).trans (by omega)⟩

private lemma bad_pairs_totient_sum_le {x K₃ : ℝ} (hx3 : 3 ≤ x) (hlog1 : 1 ≤ Real.log x)
    (hK₃_pos : 0 < K₃) (hK₃ : (Real.log x) ^ (3 : ℝ) ≤ K₃ * x ^ (1 / 12 : ℝ))
    (hx_K₃ : (max 1 (16 * K₃)) ^ 12 ≤ x) :
    x * (∑ d ∈ Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊, (d.totient : ℝ) *
      ∑ pq ∈ (highPrimes x ×ˢ highPrimes x).filter
          (fun pq : ℕ × ℕ ↦ (d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1) ∧
            (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) ≤ x := by
  have hx_pos : 0 < x := by linarith
  have hfx1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hharm_x : (∑ r ∈ Icc 1 ⌊x⌋₊, (r : ℝ)⁻¹) ≤ Real.log x + 1 := by
    linarith [Nat.sum_Icc_inv_le_log_add_one hfx1,
      Real.log_le_log (by exact_mod_cast hfx1) (Nat.floor_le hx_pos.le)]
  let K₀ : ℕ := ⌊x ^ (1 / 6 : ℝ)⌋₊ + 1
  have hK₀_gt : x ^ (1 / 6 : ℝ) < (K₀ : ℝ) := by dsimp [K₀]; exact_mod_cast Nat.lt_floor_add_one _
  have hd_bound : ∀ d ∈ Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊,
      (d.totient : ℝ) * (∑ pq ∈ (highPrimes x ×ˢ highPrimes x).filter
          (fun pq : ℕ × ℕ ↦ (d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1) ∧
            (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) ≤
        (2 * (Real.log x + 1) ^ 2 / x ^ (1 / 6 : ℝ)) * (d : ℝ)⁻¹ := fun d hd ↦ by
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
    have hd_le : (d : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
      (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp hd).2
    let B_k : ℕ → Finset (ℕ × ℕ) := fun k ↦
      ((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ k * d ∣ p - 1)) ×ˢ
        ((Nat.primesLE ⌊x⌋₊).filter (fun q ↦ k * d ∣ q - 1))
    have hcov : (highPrimes x ×ˢ highPrimes x).filter
        (fun pq : ℕ × ℕ ↦ (d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1) ∧
          (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊) ⊆ (Icc K₀ ⌊x⌋₊).biUnion B_k :=
      fun ⟨p, q⟩ hpq ↦ by
        rcases mem_filter.mp hpq with ⟨hpq_hi, ⟨hdp, hdq⟩, hlcm⟩
        rcases mem_product.mp hpq_hi with ⟨hp_hi, hq_hi⟩
        rcases mem_filter.mp hp_hi with ⟨hpL, hp_gt⟩
        rcases mem_filter.mp hq_hi with ⟨hqL, hq_gt⟩
        let g := (p - 1).gcd (q - 1)
        have hdg : d ∣ g := Nat.dvd_gcd hdp hdq
        let k := g / d
        have hkd_g : k * d = g := Nat.div_mul_cancel hdg
        dsimp only at hp_gt hq_gt
        have hg_mul : x ^ (3 / 2 : ℝ) < (g : ℝ) * x := calc
          x ^ (3 / 2 : ℝ) = x ^ (3 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hx_pos]; norm_num
          _ < ((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ) := by gcongr
          _ = (g : ℝ) * (((p - 1).lcm (q - 1) : ℕ) : ℝ) := by
            exact_mod_cast (Nat.gcd_mul_lcm _ _).symm
          _ ≤ (g : ℝ) * x := mul_le_mul_of_nonneg_left
            ((by exact_mod_cast hlcm : _ ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le))
            (by positivity)
        have hg_gt : x ^ (1 / 2 : ℝ) < (g : ℝ) := by
          rw [show x ^ (3 / 2 : ℝ) = x ^ (1 / 2 : ℝ) * x by
            rw [← Real.rpow_add_one hx_pos.ne']; norm_num] at hg_mul
          exact lt_of_mul_lt_mul_right hg_mul hx_pos.le
        have hk_gt : x ^ (1 / 6 : ℝ) < (k : ℝ) := by
          have h1 : x ^ (1 / 6 : ℝ) * (d : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
            (mul_le_mul_of_nonneg_left hd_le (by positivity)).trans_eq
              (by rw [← Real.rpow_add hx_pos]; norm_num)
          exact lt_of_mul_lt_mul_right
            (h1.trans_lt (by simpa [Nat.cast_mul, ← hkd_g] using hg_gt)) hd_pos.le
        have hk_ge_K₀ : K₀ ≤ k := Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr hk_gt)
        have hk_le_x : k ≤ ⌊x⌋₊ := (Nat.div_le_self g d).trans
          ((Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.prime_of_mem_primesLE hpL).one_lt)
            (Nat.gcd_dvd_left _ _)).trans ((Nat.sub_le p 1).trans (Nat.mem_primesLE.mp hpL).1))
        exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk_ge_K₀, hk_le_x⟩, mem_product.mpr
          ⟨mem_filter.mpr ⟨hpL, hkd_g.symm ▸ (Nat.gcd_dvd_left _ _)⟩,
           mem_filter.mpr ⟨hqL, hkd_g.symm ▸ (Nat.gcd_dvd_right _ _)⟩⟩⟩
    have hbiU : ∀ {s : Finset ℕ} {t : ℕ → Finset (ℕ × ℕ)} {f : ℕ × ℕ → ℝ},
        (∀ z, 0 ≤ f z) → ∑ z ∈ s.biUnion t, f z ≤ ∑ i ∈ s, ∑ z ∈ t i, f z := by
      intro s t f hf; classical
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
        linarith [Finset.sum_nonneg fun z (_ : z ∈ t a ∩ s.biUnion t) ↦ hf z]
    have hsum_k : (∑ pq ∈ (highPrimes x ×ˢ highPrimes x).filter
        (fun pq : ℕ × ℕ ↦ (d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1) ∧
          (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) ≤
        ((Real.log x + 1) ^ 2 / (d : ℝ) ^ 2) * ∑ k ∈ Icc K₀ ⌊x⌋₊, 1 / (k : ℝ) ^ 2 := by
      refine ((Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity).trans
        (hbiU fun _ ↦ by positivity)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Nat.succ_pos _).trans_le (mem_Icc.mp hk).1
      have hprod_eq : (∑ pq ∈ B_k k, (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) =
          (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ k * d ∣ p - 1),
            (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 := by
        dsimp [B_k]; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum, sq]
      rw [hprod_eq]
      exact (pow_le_pow_left₀ (by positivity)
        (sum_primesLE_dvd_sub_one_inv_le (by linarith) (Nat.mul_pos hk1 hd1)) 2).trans_eq
        (by push_cast; ring)
    have htail := (sum_Icc_inv_sq_tail_le (Nat.succ_pos _) ⌊x⌋₊).trans
      (div_le_div_of_nonneg_left zero_le_two (by positivity) hK₀_gt.le)
    calc (d.totient : ℝ) * _
        ≤ (d : ℝ) * (((Real.log x + 1) ^ 2 / (d : ℝ) ^ 2) * (2 / x ^ (1 / 6 : ℝ))) :=
          mul_le_mul (by exact_mod_cast Nat.totient_le d)
            (hsum_k.trans (mul_le_mul_of_nonneg_left htail (by positivity)))
            (Finset.sum_nonneg fun _ _ ↦ by positivity) hd_pos.le
      _ = (2 * (Real.log x + 1) ^ 2 / x ^ (1 / 6 : ℝ)) * (d : ℝ)⁻¹ := by field_simp [hd_pos.ne']
  have hsub_d : Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ ⊆ Icc 1 ⌊x⌋₊ := Icc_subset_Icc_right <| Nat.floor_mono <|
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one x)
  have hsum_all : x * (∑ d ∈ Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊, (d.totient : ℝ) *
      ∑ pq ∈ (highPrimes x ×ˢ highPrimes x).filter
          (fun pq : ℕ × ℕ ↦ (d ∣ pq.1 - 1 ∧ d ∣ pq.2 - 1) ∧
            (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        (((pq.1 - 1 : ℕ) : ℝ)⁻¹ * ((pq.2 - 1 : ℕ) : ℝ)⁻¹)) ≤
      x * ((2 * (Real.log x + 1) ^ 3) / x ^ (1 / 6 : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hd_bound) hx_pos.le).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub_d fun _ _ _ ↦ by positivity).trans hharm_x)
      (by positivity)) hx_pos.le).trans_eq (by ring)
  have h16K : 16 * K₃ ≤ x ^ (1 / 12 : ℝ) := (le_max_right 1 (16 * K₃)).trans <| by
    have h := Real.rpow_le_rpow (by positivity) hx_K₃ (by norm_num : (0 : ℝ) ≤ 1 / 12)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ max 1 (16 * K₃)),
      show ((12 : ℕ) : ℝ) * (1 / 12 : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hlog3 : 2 * (Real.log x + 1) ^ 3 ≤ x ^ (1 / 6 : ℝ) := calc
    2 * (Real.log x + 1) ^ 3 ≤ 16 * (Real.log x) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith : Real.log x + 1 ≤ 2 * Real.log x) 3) zero_le_two).trans_eq (by ring)
    _ ≤ 16 * (K₃ * x ^ (1 / 12 : ℝ)) := mul_le_mul_of_nonneg_left hK₃ (by norm_num)
    _ ≤ x ^ (1 / 12 : ℝ) * x ^ (1 / 12 : ℝ) := by
      nlinarith [Real.rpow_nonneg hx_pos.le (1 / 12 : ℝ)]
    _ = x ^ (1 / 6 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
  exact hsum_all.trans ((mul_le_of_le_one_right hx_pos.le
    ((div_le_one (by positivity)).mpr hlog3)))

private lemma dyadic_block_inv_sub_one_ge {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy4 : 4 ≤ y)
    (herr : Nat.maxPrimeCountingLiModError y d ≤ y / (8 * (d.totient : ℝ) * Real.log y)) :
    1 / (4 * (d.totient : ℝ) * Real.log y) ≤
      ∑ p ∈ Nat.primesCongrOne d y \ Nat.primesCongrOne d (y / 2), (((p - 1 : ℕ) : ℝ)⁻¹) := by
  have hy_pos : 0 < y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
  have hdtot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
  have hint1 := TauCeti.Real.intervalIntegrable_inv_log_pow 1 one_lt_two (by linarith : 1 < y / 2)
  have hint2 := TauCeti.Real.intervalIntegrable_inv_log_pow 1 (by linarith : 1 < y / 2)
    (by linarith : 1 < y)
  simp only [pow_one] at hint1 hint2
  have hli_split : TauCeti.Real.logIntegral (y / 2) + ∫ t in (y / 2)..y, (Real.log t)⁻¹ =
      TauCeti.Real.logIntegral y := by
    rw [TauCeti.Real.logIntegral_def, TauCeti.Real.logIntegral_def]
    exact intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hli_lo := TauCeti.Real.le_integral_inv_log_pow 1 (by linarith : 1 < y / 2)
    (by linarith : y / 2 ≤ y)
  simp only [pow_one] at hli_lo
  have hli_diff : y / (2 * Real.log y) ≤
      TauCeti.Real.logIntegral y - TauCeti.Real.logIntegral (y / 2) := by
    rw [show y / (2 * Real.log y) = (y - y / 2) / Real.log y by ring]; linarith
  have he1 := (abs_le.mp (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
    (z := y) (y := y) (by linarith) le_rfl hd isCoprime_one_left)).1
  have he2 := (abs_le.mp (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModError
    (z := y) (y := y / 2) (by linarith) (by linarith) hd isCoprime_one_left)).2
  let B := Nat.primesCongrOne d y \ Nat.primesCongrOne d (y / 2)
  have hcard_B : (B.card : ℝ) =
      (Nat.primeCountingMod y d 1 : ℝ) - (Nat.primeCountingMod (y / 2) d 1 : ℝ) := by
    have hcs : ((B.card + (Nat.primesCongrOne d (y / 2)).card : ℕ) : ℝ) =
        ((Nat.primesCongrOne d y).card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card
        (Nat.primesCongrOne_mono (by linarith : y / 2 ≤ y))
    push_cast at hcs
    rw [← Nat.primeCountingMod_one_right, ← Nat.primeCountingMod_one_right] at hcs
    linarith
  have hB_lo : y / (4 * (d.totient : ℝ) * Real.log y) ≤ (B.card : ℝ) := by
    have hdiv_li : y / (2 * (d.totient : ℝ) * Real.log y) ≤
        (TauCeti.Real.logIntegral y - TauCeti.Real.logIntegral (y / 2)) / d.totient :=
      (le_of_eq (by field_simp [hdtot_pos.ne', hlogy_pos.ne'])).trans
        (div_le_div_of_nonneg_right hli_diff hdtot_pos.le)
    have h84 : y / (2 * (d.totient : ℝ) * Real.log y) -
        2 * (y / (8 * (d.totient : ℝ) * Real.log y)) =
        y / (4 * (d.totient : ℝ) * Real.log y) := by ring
    rw [sub_div] at hdiv_li; linarith
  have hsum_inv : (B.card : ℝ) * y⁻¹ ≤ ∑ p ∈ B, (((p - 1 : ℕ) : ℝ)⁻¹) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases Nat.mem_primesCongrOne_iff.mp (mem_sdiff.mp hp).1 with ⟨hpr, hpy, _⟩
    exact inv_anti₀ (by exact_mod_cast Nat.sub_pos_of_lt hpr.one_lt)
      ((by exact_mod_cast Nat.sub_le p 1 : ((p - 1 : ℕ) : ℝ) ≤ p).trans hpy)
  calc 1 / (4 * (d.totient : ℝ) * Real.log y)
      = (y / (4 * (d.totient : ℝ) * Real.log y)) * y⁻¹ := by field_simp [hy_pos.ne']
    _ ≤ (B.card : ℝ) * y⁻¹ := mul_le_mul_of_nonneg_right hB_lo (by positivity)
    _ ≤ ∑ p ∈ B, (((p - 1 : ℕ) : ℝ)⁻¹) := hsum_inv

private lemma good_modulus_inv_sub_one_sq_lb {x Q : ℝ} {R_x d : ℕ} (hx1 : 1 ≤ x)
    (hx_pos : 0 < x) (hlog30 : 30 ≤ Real.log x) (hRx_lo : Real.log x / 16 ≤ (R_x : ℝ))
    (hy_props : ∀ r ∈ range R_x, x ^ (7 / 8 : ℝ) ≤ (x / (2 : ℝ) ^ r) / 2 ∧
      4 ≤ x / (2 : ℝ) ^ r ∧ x / (2 : ℝ) ^ r ≤ x ∧ Real.log x / 2 ≤ Real.log (x / (2 : ℝ) ^ r))
    (hQ4 : 4 ≤ Q) (hdI : d ∈ Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊)
    (hgood : ∀ r ∈ range R_x, Nat.maxPrimeCountingLiModError (x / (2 : ℝ) ^ r) d ≤
      (x / (2 : ℝ) ^ r) / (8 * (d.totient : ℝ) * Real.log (x / (2 : ℝ) ^ r))) :
    1 / (8192 * Q) ≤ (d.totient : ℝ) *
      (∑ p ∈ (highPrimes x).filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 := by
  have hlog_pos : 0 < Real.log x := by linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hd1 : 1 ≤ d := by have := (mem_Ioc.mp hdI).1; omega
  have hdtot_pos : (0 : ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)
  let y_r : ℕ → ℝ := fun r ↦ x / (2 : ℝ) ^ r
  let P_dr : ℕ → Finset ℕ := fun r ↦
    Nat.primesCongrOne d (y_r r) \ Nat.primesCongrOne d (y_r r / 2)
  have hP_disj : (range R_x : Set ℕ).PairwiseDisjoint P_dr := fun r₁ _ r₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    have hp₁_hi : y_r r₁ / 2 < (p : ℝ) := by
      rcases mem_sdiff.mp hp₁ with ⟨h1, h2⟩
      rcases Nat.mem_primesCongrOne_iff.mp h1 with ⟨hpr, _, hmod⟩
      by_contra! hle; exact h2 (Nat.mem_primesCongrOne_iff.mpr ⟨hpr, hle, hmod⟩)
    have hp₂_hi : y_r r₂ / 2 < (p : ℝ) := by
      rcases mem_sdiff.mp hp₂ with ⟨h1, h2⟩
      rcases Nat.mem_primesCongrOne_iff.mp h1 with ⟨hpr, _, hmod⟩
      by_contra! hle; exact h2 (Nat.mem_primesCongrOne_iff.mpr ⟨hpr, hle, hmod⟩)
    have hp₁_lo := (Nat.mem_primesCongrOne_iff.mp (mem_sdiff.mp hp₁).1).2.1
    have hp₂_lo := (Nat.mem_primesCongrOne_iff.mp (mem_sdiff.mp hp₂).1).2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : y_r r₂ ≤ y_r r₁ / 2 := by
        dsimp [y_r]; rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_left hx_pos.le (by positivity) (pow_le_pow_right₀ one_le_two hlt)
      linarith
    · have : y_r r₁ ≤ y_r r₂ / 2 := by
        dsimp [y_r]; rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_left hx_pos.le (by positivity) (pow_le_pow_right₀ one_le_two hgt)
      linarith
  have hP_sub : (range R_x).biUnion P_dr ⊆
      (highPrimes x).filter (fun p ↦ d ∣ p - 1) := fun p hp ↦ by
    rcases mem_biUnion.mp hp with ⟨r, hr, hpr_mem⟩
    rcases hy_props r hr with ⟨hy2_ge, _, hy_le_x, _⟩
    rcases mem_sdiff.mp hpr_mem with ⟨h1, h2⟩
    rcases Nat.mem_primesCongrOne_iff.mp h1 with ⟨hpr, hpy, hmod⟩
    have hp_gt : y_r r / 2 < (p : ℝ) := by
      by_contra! hle; exact h2 (Nat.mem_primesCongrOne_iff.mpr ⟨hpr, hle, hmod⟩)
    have hx78_diff : x ^ (3 / 4 : ℝ) + 1 < x ^ (7 / 8 : ℝ) := by
      have hx18 : (4 : ℝ) ≤ x ^ (1 / 8 : ℝ) :=
        ((by norm_num : (4 : ℝ) = 2 ^ 2).trans_le
          (by simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2e 2)).trans
          (by rw [Real.rpow_def_of_pos hx_pos]; exact Real.exp_le_exp.mpr (by linarith))
      have hx34 : 1 ≤ x ^ (3 / 4 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      have hprod : x ^ (3 / 4 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (7 / 8 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      nlinarith
    have hp1_gt : x ^ (3 / 4 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpr.one_le, Nat.cast_one]; linarith
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff hx_pos.le).mpr (hpy.trans hy_le_x), hpr⟩, hp1_gt⟩,
      (Nat.isPrimeCongrOne_iff_prime_and_dvd_sub_one.mp
        (Nat.isPrimeCongrOne_iff.mpr ⟨hpr, hmod⟩)).2⟩
  have hp_sum_ge : 1 / (64 * (d.totient : ℝ)) ≤
      ∑ p ∈ (highPrimes x).filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹) := by
    have hr_ge : ∀ r ∈ range R_x,
        1 / (4 * (d.totient : ℝ) * Real.log x) ≤ ∑ p ∈ P_dr r, (((p - 1 : ℕ) : ℝ)⁻¹) :=
      fun r hr ↦ by
        rcases hy_props r hr with ⟨_, hy4, hy_le_x, _⟩
        exact (div_le_div_of_nonneg_left zero_le_one
          (mul_pos (by positivity) (Real.log_pos (by linarith : 1 < y_r r)))
          (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hy_le_x)
            (by positivity))).trans (dyadic_block_inv_sub_one_ge hd1 hy4 (hgood r hr))
    have hbi := (Finset.sum_le_sum hr_ge).trans
      ((Finset.sum_biUnion hP_disj).symm.trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hbi
    exact ((le_of_eq (by field_simp [hdtot_pos.ne', hlog_pos.ne']; ring :
      1 / (64 * (d.totient : ℝ)) =
        (Real.log x / 16) * (1 / (4 * (d.totient : ℝ) * Real.log x)))).trans
      (mul_le_mul_of_nonneg_right hRx_lo (by positivity))).trans hbi
  have htot_2Q : (d.totient : ℝ) ≤ 2 * Q :=
    (by exact_mod_cast Nat.totient_le d : (d.totient : ℝ) ≤ d).trans
      ((by exact_mod_cast (mem_Ioc.mp hdI).2 : (d : ℝ) ≤ ⌊2 * Q⌋₊).trans
        (Nat.floor_le (by positivity)))
  calc 1 / (8192 * Q) ≤ 1 / (4096 * (d.totient : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    _ = (d.totient : ℝ) * (1 / (64 * (d.totient : ℝ))) ^ 2 := by
        field_simp [hdtot_pos.ne']; ring
    _ ≤ (d.totient : ℝ) * _ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp_sum_ge 2) hdtot_pos.le

private lemma good_moduli_dyadic_interval_lb {B C_bv K_B x Q : ℝ} {R_x : ℕ}
    (hB_pos : 0 < B) (hC_bv_pos : 0 < C_bv)
    (hBV : ∀ z : ℝ, 3 ≤ z → ∀ Q₁ Q₂ : ℕ, (Q₂ : ℝ) ≤ Real.sqrt z / (Real.log z) ^ B →
      (∑ d ∈ Ioc Q₁ Q₂, Nat.maxPrimeCountingLiModError z d) ≤ C_bv * z / (Real.log z) ^ (4 : ℝ))
    (hK_B : ∀ z : ℝ, 3 ≤ z → (Real.log z) ^ B ≤ K_B * z ^ (1 / 20 : ℝ))
    (hx1 : 1 ≤ x) (hx_pos : 0 < x) (hx_log : max 30 (32 * C_bv + 30) ≤ Real.log x)
    (hx_KB : (max 1 K_B) ^ 20 ≤ x)
    (hRx_lo : Real.log x / 16 ≤ (R_x : ℝ)) (hRx_hi : (R_x : ℝ) ≤ Real.log x)
    (hy_props : ∀ r ∈ range R_x, x ^ (7 / 8 : ℝ) ≤ (x / (2 : ℝ) ^ r) / 2 ∧
      4 ≤ x / (2 : ℝ) ^ r ∧ x / (2 : ℝ) ^ r ≤ x ∧ Real.log x / 2 ≤ Real.log (x / (2 : ℝ) ^ r))
    (hQ4 : 4 ≤ Q) (h2Q_le : 2 * Q ≤ x ^ (17 / 52 : ℝ)) :
    (1 / 16384 : ℝ) ≤ ∑ d ∈ Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊, (d.totient : ℝ) *
      (∑ p ∈ (highPrimes x).filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 := by
  have hlog30 : 30 ≤ Real.log x := (le_max_left _ _).trans hx_log
  have hlog_pos : 0 < Real.log x := by linarith
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  let y_r : ℕ → ℝ := fun r ↦ x / (2 : ℝ) ^ r
  let I := Ioc ⌊Q⌋₊ ⌊2 * Q⌋₊
  let Bad : ℕ → Finset ℕ := fun r ↦ I.filter (fun d ↦
    y_r r / (8 * (d.totient : ℝ) * Real.log (y_r r)) < Nat.maxPrimeCountingLiModError (y_r r) d)
  let Bad_all := (range R_x).biUnion Bad
  have hBad_sub : Bad_all ⊆ I := fun d hd ↦ by
    rcases mem_biUnion.mp hd with ⟨r, _, hdr⟩; exact (mem_filter.mp hdr).1
  have hBad_r : ∀ r ∈ range R_x,
      ((Bad r).card : ℝ) ≤ 128 * C_bv * Q / (Real.log x) ^ 3 := fun r hr ↦ by
    rcases hy_props r hr with ⟨hy2_ge, hy4, hy_le_x, hlogy_lo⟩
    have hy_pos : 0 < y_r r := by linarith
    have hlogy_pos : 0 < Real.log (y_r r) := by linarith
    have hQ_lvl : (⌊2 * Q⌋₊ : ℝ) ≤ Real.sqrt (y_r r) / (Real.log (y_r r)) ^ B := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogy_pos B)]
      have hKB_x : K_B ≤ x ^ (1 / 20 : ℝ) := (le_max_right 1 K_B).trans <| by
        have h := Real.rpow_le_rpow (by positivity) hx_KB (by norm_num : (0 : ℝ) ≤ 1 / 20)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ max 1 K_B),
          show ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      have hlogB_le : (Real.log (y_r r)) ^ B ≤ x ^ (1 / 10 : ℝ) :=
        ((Real.rpow_le_rpow hlogy_pos.le (Real.log_le_log hy_pos hy_le_x) hB_pos.le).trans
          (hK_B x (by linarith))).trans
          ((mul_le_mul_of_nonneg_right hKB_x (by positivity)).trans_eq
            (by rw [← Real.rpow_add hx_pos]; norm_num))
      have hsqrt_y : x ^ (7 / 16 : ℝ) ≤ Real.sqrt (y_r r) := by
        rw [Real.sqrt_eq_rpow]
        exact (le_of_eq (by rw [← Real.rpow_mul hx_pos.le]; norm_num :
          x ^ (7 / 16 : ℝ) = (x ^ (7 / 8 : ℝ)) ^ (1 / 2 : ℝ))).trans
          (Real.rpow_le_rpow (by positivity) (hy2_ge.trans (by linarith)) (by norm_num))
      exact ((mul_le_mul ((Nat.floor_le (by positivity)).trans h2Q_le) hlogB_le
        (by positivity) (by positivity)).trans_eq (by rw [← Real.rpow_add hx_pos]; norm_num)).trans
        ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (111 / 260 : ℝ) ≤ 7 / 16)).trans
          hsqrt_y)
    have hmarkov : ((Bad r).card : ℝ) * (y_r r / (16 * Q * Real.log (y_r r))) ≤
        ∑ d ∈ I, Nat.maxPrimeCountingLiModError (y_r r) d := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine (Finset.sum_le_sum fun d hd ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          Nat.maxPrimeCountingLiModError_nonneg _ _)
      have hd1 : 1 ≤ d := by have := (mem_Ioc.mp (mem_filter.mp hd).1).1; omega
      have hd_2Q : (d.totient : ℝ) ≤ 2 * Q :=
        (by exact_mod_cast Nat.totient_le d : (d.totient : ℝ) ≤ d).trans
          ((by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hd).1).2 : (d : ℝ) ≤ ⌊2 * Q⌋₊).trans
            (Nat.floor_le (by positivity)))
      exact (div_le_div_of_nonneg_left hy_pos.le
        (mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hd1)))
          hlogy_pos) (by nlinarith)).trans (mem_filter.mp hd).2.le
    have hbv_sum := hmarkov.trans (hBV (y_r r) (by linarith) ⌊Q⌋₊ ⌊2 * Q⌋₊ hQ_lvl)
    have hcard1 : ((Bad r).card : ℝ) ≤ 16 * C_bv * Q / (Real.log (y_r r)) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hlogy_pos 3)]
      have hmul1 := mul_le_mul_of_nonneg_right hbv_sum
        (by positivity : 0 ≤ (16 * Q * Real.log (y_r r) / y_r r) * (Real.log (y_r r)) ^ 3)
      have hlhs : ((Bad r).card : ℝ) * (y_r r / (16 * Q * Real.log (y_r r))) *
          ((16 * Q * Real.log (y_r r) / y_r r) * (Real.log (y_r r)) ^ 3) =
          ((Bad r).card : ℝ) * (Real.log (y_r r)) ^ 3 := by
        have hQ_ne : Q ≠ 0 := by linarith
        field_simp [hy_pos.ne', hlogy_pos.ne', hQ_ne]
      have hrhs : (C_bv * y_r r / (Real.log (y_r r)) ^ (4 : ℝ)) *
          ((16 * Q * Real.log (y_r r) / y_r r) * (Real.log (y_r r)) ^ 3) = 16 * C_bv * Q := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hy_pos.ne', hlogy_pos.ne']
      linarith
    exact hcard1.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hlogy_lo 3)).trans_eq (by field_simp [hlog_pos.ne']; ring))
  have hBad_all_le : (Bad_all.card : ℝ) ≤ Q / 4 := by
    have h1 : (Bad_all.card : ℝ) ≤ (R_x : ℝ) * (128 * C_bv * Q / (Real.log x) ^ 3) :=
      ((Nat.cast_le.mpr Finset.card_biUnion_le).trans
        (by push_cast; exact Finset.sum_le_sum hBad_r)).trans_eq (by simp)
    have h2 : (R_x : ℝ) * (128 * C_bv * Q / (Real.log x) ^ 3) ≤
        128 * C_bv * Q / (Real.log x) ^ 2 :=
      (mul_le_mul_of_nonneg_right hRx_hi (by positivity)).trans_eq (by field_simp [hlog_pos.ne'])
    have hlog_sq : 512 * C_bv ≤ (Real.log x) ^ 2 := by
      have hc : 32 * C_bv ≤ Real.log x := by linarith [(le_max_right _ _).trans hx_log]
      nlinarith
    exact (h1.trans h2).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      hlog_sq).trans_eq (by field_simp [hC_bv_pos.ne']; ring))
  let Good := I \ Bad_all
  have hGood_card : Q / 2 ≤ (Good.card : ℝ) := by
    have hcs : ((Good.card + Bad_all.card : ℕ) : ℝ) = (I.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hBad_sub
    have hI_card : (3 / 4 : ℝ) * Q ≤ (I.card : ℝ) := by
      rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (by linarith))]
      linarith [Nat.floor_le (by positivity : 0 ≤ Q), Nat.lt_floor_add_one (2 * Q)]
    push_cast at hcs; linarith
  have hd_good : ∀ d ∈ Good,
      1 / (8192 * Q) ≤ (d.totient : ℝ) *
        (∑ p ∈ (highPrimes x).filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 :=
    fun d hd ↦ by
      rcases mem_sdiff.mp hd with ⟨hdI, hd_not_bad⟩
      exact good_modulus_inv_sub_one_sq_lb hx1 hx_pos hlog30 hRx_lo hy_props hQ4 hdI fun r hr ↦
        not_lt.mp fun hbad ↦ hd_not_bad (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hdI, hbad⟩⟩)
  calc (1 / 16384 : ℝ) = (Q / 2) * (1 / (8192 * Q)) := by
        have hQ_ne : Q ≠ 0 := by linarith
        field_simp [hQ_ne]; ring
    _ ≤ (Good.card : ℝ) * (1 / (8192 * Q)) :=
        mul_le_mul_of_nonneg_right hGood_card (by positivity)
    _ ≤ ∑ d ∈ Good, (d.totient : ℝ) * _ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hd_good
    _ ≤ ∑ d ∈ I, (d.totient : ℝ) * _ :=
        Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦ by positivity

private lemma totient_sum_good_moduli_ge {B C_bv K_B x : ℝ} (hB_pos : 0 < B)
    (hC_bv_pos : 0 < C_bv)
    (hBV : ∀ z : ℝ, 3 ≤ z → ∀ Q₁ Q₂ : ℕ, (Q₂ : ℝ) ≤ Real.sqrt z / (Real.log z) ^ B →
      (∑ d ∈ Ioc Q₁ Q₂, Nat.maxPrimeCountingLiModError z d) ≤ C_bv * z / (Real.log z) ^ (4 : ℝ))
    (hK_B : ∀ z : ℝ, 3 ≤ z → (Real.log z) ^ B ≤ K_B * z ^ (1 / 20 : ℝ))
    (hx_pos : 0 < x) (hx_log : max 30 (32 * C_bv + 30) ≤ Real.log x)
    (hx_KB : (max 1 K_B) ^ 20 ≤ x) :
    (1 / 425984 : ℝ) * Real.log x ≤
      ∑ d ∈ Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊, (d.totient : ℝ) *
        (∑ p ∈ (highPrimes x).filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 := by
  have hlog30 : 30 ≤ Real.log x := (le_max_left _ _).trans hx_log
  have hlog_pos : 0 < Real.log x := by linarith
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) Real.half_le_log_two
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hx1 : 1 ≤ x := by
    have h0 := (Real.le_log_iff_exp_le hx_pos).mp (by linarith : (0 : ℝ) ≤ Real.log x)
    rwa [Real.exp_zero] at h0
  let R_x : ℕ := ⌊Real.log x / (8 * Real.log 2)⌋₊
  let J_x : ℕ := ⌊Real.log x / (13 * Real.log 2)⌋₊
  have hRx_lo : Real.log x / 16 ≤ (R_x : ℝ) := by
    have h1 : Real.log x / (8 * Real.log 2) - 1 < (R_x : ℝ) := by
      dsimp [R_x]; linarith [Nat.lt_floor_add_one (Real.log x / (8 * Real.log 2))]
    have h2 : 1 ≤ Real.log x / (16 * Real.log 2) := (one_le_div (by positivity)).mpr
      (by nlinarith [Real.log_two_le_one])
    have h3 : Real.log x / 16 ≤ Real.log x / (16 * Real.log 2) :=
      div_le_div_of_nonneg_left hlog_pos.le (by positivity) (by linarith [Real.log_two_le_one])
    linarith [show Real.log x / (8 * Real.log 2) = 2 * (Real.log x / (16 * Real.log 2)) by ring]
  have hRx_hi : (R_x : ℝ) ≤ Real.log x := (Nat.floor_le (by positivity)).trans
    (_root_.div_le_self hlog_pos.le (by linarith [Real.half_le_log_two]))
  have hJx_lo : Real.log x / 26 ≤ (J_x : ℝ) := by
    have h1 : Real.log x / (13 * Real.log 2) - 1 < (J_x : ℝ) := by
      dsimp [J_x]; linarith [Nat.lt_floor_add_one (Real.log x / (13 * Real.log 2))]
    have h2 : 1 ≤ Real.log x / (26 * Real.log 2) := (one_le_div (by positivity)).mpr
      (by nlinarith [Real.log_two_le_one])
    have h3 : Real.log x / 26 ≤ Real.log x / (26 * Real.log 2) :=
      div_le_div_of_nonneg_left hlog_pos.le (by positivity) (by linarith [Real.log_two_le_one])
    linarith [show Real.log x / (13 * Real.log 2) = 2 * (Real.log x / (26 * Real.log 2)) by ring]
  let y_r : ℕ → ℝ := fun r ↦ x / (2 : ℝ) ^ r
  have hy_props : ∀ r ∈ range R_x,
      x ^ (7 / 8 : ℝ) ≤ y_r r / 2 ∧ 4 ≤ y_r r ∧ y_r r ≤ x ∧ Real.log x / 2 ≤ Real.log (y_r r) :=
    fun r hr ↦ by
      have hr1 : ((r + 1 : ℕ) : ℝ) ≤ Real.log x / (8 * Real.log 2) :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hr))).trans (Nat.floor_le (by positivity))
      have h2pow : (2 : ℝ) ^ (r + 1) ≤ x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hx_pos]
        exact Real.exp_le_exp.mpr (by nlinarith [(le_div_iff₀ (by positivity)).mp hr1])
      have hy2_ge : x ^ (7 / 8 : ℝ) ≤ y_r r / 2 := by
        rw [show y_r r / 2 = x / (2 : ℝ) ^ (r + 1) by dsimp [y_r]; rw [pow_succ]; ring,
          le_div_iff₀ (by positivity)]
        exact (mul_le_mul_of_nonneg_left h2pow (by positivity)).trans_eq
          (by rw [← Real.rpow_add hx_pos]; norm_num)
      have hx78_ge8 : (8 : ℝ) ≤ x ^ (7 / 8 : ℝ) := by
        have h8e : (8 : ℝ) ≤ Real.exp 3 := (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le
          (by simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2e 3)
        exact h8e.trans
          (by rw [Real.rpow_def_of_pos hx_pos]; exact Real.exp_le_exp.mpr (by linarith))
      have hy_le_x : y_r r ≤ x := _root_.div_le_self hx_pos.le (one_le_pow₀ one_le_two)
      have hlogy_lo : Real.log x / 2 ≤ Real.log (y_r r) := by
        have hx12 : x ^ (1 / 2 : ℝ) ≤ y_r r := (Real.rpow_le_rpow_of_exponent_le hx1
          (by norm_num : (1 / 2 : ℝ) ≤ 7 / 8)).trans (hy2_ge.trans (by linarith))
        have hlog12 := Real.log_le_log (by positivity) hx12
        rw [Real.log_rpow hx_pos] at hlog12; linarith
      exact ⟨hy2_ge, by linarith, hy_le_x, hlogy_lo⟩
  let Q_j : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * x ^ (1 / 4 : ℝ)
  let I_j : ℕ → Finset ℕ := fun j ↦ Ioc ⌊Q_j j⌋₊ ⌊2 * Q_j j⌋₊
  have hI_disj : (range J_x : Set ℕ).PairwiseDisjoint I_j := fun j₁ _ j₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro d hd₁ hd₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2Q : 2 * Q_j j₁ ≤ Q_j j₂ := by
        dsimp [Q_j]; rw [show 2 * ((2 : ℝ) ^ j₁ * x ^ (1 / 4 : ℝ)) =
          (2 : ℝ) ^ (j₁ + 1) * x ^ (1 / 4 : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hlt) (by positivity)
      have := Nat.floor_mono h2Q
      have := (mem_Ioc.mp hd₁).2; have := (mem_Ioc.mp hd₂).1; omega
    · have h2Q : 2 * Q_j j₂ ≤ Q_j j₁ := by
        dsimp [Q_j]; rw [show 2 * ((2 : ℝ) ^ j₂ * x ^ (1 / 4 : ℝ)) =
          (2 : ℝ) ^ (j₂ + 1) * x ^ (1 / 4 : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hgt) (by positivity)
      have := Nat.floor_mono h2Q
      have := (mem_Ioc.mp hd₁).1; have := (mem_Ioc.mp hd₂).2; omega
  have hI_sub : ∀ j ∈ range J_x, I_j j ⊆ Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ ∧ 4 ≤ Q_j j ∧
      2 * Q_j j ≤ x ^ (17 / 52 : ℝ) := fun j hj ↦ by
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ Real.log x / (13 * Real.log 2) :=
      (Nat.cast_le.mpr (Nat.succ_le_of_lt (mem_range.mp hj))).trans (Nat.floor_le (by positivity))
    have h2pow : (2 : ℝ) ^ (j + 1) ≤ x ^ (1 / 13 : ℝ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hx_pos]
      exact Real.exp_le_exp.mpr (by nlinarith [(le_div_iff₀ (by positivity)).mp hj1])
    have h2Q_le : 2 * Q_j j ≤ x ^ (17 / 52 : ℝ) := by
      rw [show 2 * Q_j j = (2 : ℝ) ^ (j + 1) * x ^ (1 / 4 : ℝ) by dsimp [Q_j]; rw [pow_succ]; ring]
      exact (mul_le_mul_of_nonneg_right h2pow (by positivity)).trans_eq
        (by rw [← Real.rpow_add hx_pos]; norm_num)
    have hQ4 : 4 ≤ Q_j j := by
      have h8e : (8 : ℝ) ≤ x ^ (1 / 4 : ℝ) := ((by norm_num : (8 : ℝ) = 2 ^ 3).trans_le
        (by simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2e 3)).trans
        (by rw [Real.rpow_def_of_pos hx_pos]; exact Real.exp_le_exp.mpr (by linarith))
      dsimp [Q_j]; nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := j)]
    have hsub : I_j j ⊆ Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ := fun d hd ↦
      mem_Icc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2.trans
        (Nat.floor_mono (h2Q_le.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))))⟩
    exact ⟨hsub, hQ4, h2Q_le⟩
  have hbi_I : (range J_x).biUnion I_j ⊆ Icc 1 ⌊x ^ (1 / 3 : ℝ)⌋₊ := fun d hd ↦ by
    rcases mem_biUnion.mp hd with ⟨j, hj, hdj⟩; exact (hI_sub j hj).1 hdj
  have hj_lb : ∀ j ∈ range J_x, (1 / 16384 : ℝ) ≤ ∑ d ∈ I_j j, (d.totient : ℝ) *
      (∑ p ∈ (highPrimes x).filter (fun p ↦ d ∣ p - 1), (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2 :=
    fun j hj ↦ good_moduli_dyadic_interval_lb hB_pos hC_bv_pos hBV hK_B hx1 hx_pos hx_log hx_KB
      hRx_lo hRx_hi hy_props (hI_sub j hj).2.1 (hI_sub j hj).2.2
  have hsum_J := (Finset.sum_le_sum hj_lb).trans ((Finset.sum_biUnion hI_disj).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg hbi_I fun _ _ _ ↦ by positivity))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_J
  exact ((le_of_eq (by ring : (1 / 425984 : ℝ) * Real.log x =
    (Real.log x / 26) * (1 / 16384))).trans
    (mul_le_mul_of_nonneg_right hJx_lo (by norm_num))).trans hsum_J

/-- For all sufficiently large $x$, the unrestricted prime-pair reciprocal-LCM sum
$\sum_{p, q \le \lfloor x \rfloor_+} \frac{x}{\mathrm{lcm}(p - 1, q - 1)}$ exceeds
$\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2$ by at least $c x \log x$ ($c > 0$). -/
theorem exists_le_unrestricted_lcm_sub_sum_omegaStar_sq :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * x * Real.log x ≤
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
          x / (((p - 1).lcm (q - 1) : ℕ) : ℝ)) -
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_sum_omegaStar_sq_sub_restricted_lcm_le
  obtain ⟨B, hB_pos, C_bv, hC_bv_pos, hBV⟩ :=
    Nat.exists_sum_Ioc_maxPrimeCountingLiModError_le 4 (by norm_num)
  obtain ⟨K_B, hK_B_pos, hK_B⟩ := rpow_log_le_mul_rpow_pos (by norm_num : (0 : ℝ) < 1 / 20) B
  obtain ⟨K₃, hK₃_pos, hK₃⟩ := rpow_log_le_mul_rpow_pos (by norm_num : (0 : ℝ) < 1 / 12) 3
  let L₀ : ℝ := max (max 30 (32 * C_bv + 30)) (1000000 * (1 + C₁))
  let X₀ : ℝ := max (max ((max 1 K_B) ^ 20) ((max 1 (16 * K₃)) ^ 12)) (Real.exp L₀)
  have hX₀_ge_exp : Real.exp 30 ≤ X₀ :=
    (Real.exp_le_exp.mpr ((le_max_left 30 _).trans (le_max_left _ _))).trans (le_max_right _ _)
  have hX₀_ge3 : 3 ≤ X₀ := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h4 : (4 : ℝ) ≤ Real.exp 30 := ((by norm_num : (4 : ℝ) = 2 ^ 2).trans_le
      (by simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num) h2e 2)).trans
      (Real.exp_le_exp.mpr (by norm_num))
    linarith [h4.trans hX₀_ge_exp]
  refine ⟨1 / 1000000, by norm_num, X₀, by linarith, fun x hx ↦ ?_⟩
  have hx3 : 3 ≤ x := hX₀_ge3.trans hx
  have hx_pos : 0 < x := by linarith
  have hlog_L₀ : L₀ ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr ((le_max_right _ _).trans hx)
  have hlog30 : 30 ≤ Real.log x :=
    ((le_max_left 30 _).trans (le_max_left _ _)).trans hlog_L₀
  have hres := (abs_le.mp (hC₁ x (by linarith))).2
  have hfull_split : (∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
      x / (((p - 1).lcm (q - 1) : ℕ) : ℝ)) =
      (∑ pq ∈ (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
          (fun pq : ℕ × ℕ ↦ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ)) +
      (∑ pq ∈ (Nat.primesLE ⌊x⌋₊ ×ˢ Nat.primesLE ⌊x⌋₊).filter
          (fun pq : ℕ × ℕ ↦ ¬ (pq.1 - 1).lcm (pq.2 - 1) ≤ ⌊x⌋₊),
        x / (((pq.1 - 1).lcm (pq.2 - 1) : ℕ) : ℝ)) := by
    rw [← Finset.sum_product', Finset.sum_filter_add_sum_filter_not]
  have htail_lo := omitted_tail_ge_totient_sq_sub_bad (by linarith : 2 ≤ x)
  have hbad_hi := bad_pairs_totient_sum_le hx3 (by linarith) hK₃_pos (hK₃ x hx3)
    (((le_max_right _ _).trans (le_max_left _ _)).trans hx)
  have hgood_lo := mul_le_mul_of_nonneg_left (totient_sum_good_moduli_ge hB_pos hC_bv_pos
    hBV hK_B hx_pos ((le_max_left _ _).trans hlog_L₀)
    (((le_max_left _ _).trans (le_max_left _ _)).trans hx)) hx_pos.le
  have hlog_c : 1000000 * (1 + C₁) ≤ Real.log x := (le_max_right _ _).trans hlog_L₀
  have hmargin : (1 + C₁) * x ≤ (1 / 425984 - 1 / 1000000 : ℝ) * x * Real.log x := by
    have : 1 + C₁ ≤ (1 / 425984 - 1 / 1000000 : ℝ) * Real.log x := by linarith
    nlinarith
  dsimp only at htail_lo
  linarith

/-- Totient-weighted progression equivalent of
`exists_le_unrestricted_lcm_sub_sum_omegaStar_sq`:
there exist $c > 0$ and $X_0 \ge 2$ such that for all $x \ge X_0$,
$c x \log x \le x \sum_{d=1}^{\lfloor x \rfloor_+} \varphi(d)
\bigl(\sum_{p \in \mathcal{P}_d(x)} \frac{1}{p - 1}\bigr)^2 -
\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2$. -/
theorem exists_le_totient_primesCongrOne_sq_sub_sum_omegaStar_sq :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      c * x * Real.log x ≤
        x * (∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
          (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d x, (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2) -
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2 := by
  obtain ⟨c, hc, X₀, hX₀, h⟩ := exists_le_unrestricted_lcm_sub_sum_omegaStar_sq
  refine ⟨c, hc, X₀, hX₀, fun x hx ↦ (h x hx).trans_eq ?_⟩
  rw [← Nat.sum_primesLE_inv_lcm_sub_one_eq x, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ (div_eq_mul_inv x _).symm

private lemma not_exists_abs_le_of_omega_x_log_x {f : ℝ → ℝ} {c X₀ : ℝ} (hc : 0 < c)
    (hX₀ : 2 ≤ X₀) (h : ∀ x : ℝ, X₀ ≤ x → c * x * Real.log x ≤ -f x) :
    ¬ ∃ C : ℝ, ∃ X₁ : ℝ, ∀ x : ℝ, X₁ ≤ x → |f x| ≤ C * x := by
  rintro ⟨C, X₁, hC⟩
  let x : ℝ := max (max X₀ X₁) (Real.exp ((max C 0 + 1) / c))
  have hx0 : X₀ ≤ x := (le_max_left X₀ X₁).trans (le_max_left _ _)
  have hx1 : X₁ ≤ x := (le_max_right X₀ X₁).trans (le_max_left _ _)
  have hx_pos : 0 < x := by linarith
  have hlog : (max C 0 + 1) / c ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx_pos).mpr (le_max_right _ _)
  have hcx : (max C 0 + 1) * x ≤ c * x * Real.log x := by
    have := (div_le_iff₀' hc).mp hlog; nlinarith
  have habs : -f x ≤ |f x| := neg_le_abs _
  have hle := hC x hx1
  have hgt : C * x < (max C 0 + 1) * x :=
    mul_lt_mul_of_pos_right (by linarith [le_max_left C 0]) hx_pos
  linarith [h x hx0]

private lemma not_isBigO_of_not_exists_abs_le {f : ℝ → ℝ}
    (hne : ¬ ∃ C : ℝ, ∃ X₁ : ℝ, ∀ x : ℝ, X₁ ≤ x → |f x| ≤ C * x) :
    ¬ Asymptotics.IsBigO Filter.atTop f (fun x : ℝ ↦ x) := fun hO ↦ by
  rcases Asymptotics.isBigO_iff.mp hO with ⟨C, hEv⟩
  rcases Filter.eventually_atTop.mp hEv with ⟨X₁, hX₁⟩
  refine hne ⟨C, max X₁ 0, fun x hx ↦ ?_⟩
  have h := hX₁ x ((le_max_left X₁ 0).trans hx)
  rwa [Real.norm_eq_abs, Real.norm_of_nonneg ((le_max_right X₁ 0).trans hx)] at h

/-- Explicit quantifier negation refuting an $O(x)$ bound on the difference between
$\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2$ and the un-truncated sum
$\sum_{p, q \le \lfloor x \rfloor_+} \frac{x}{\mathrm{lcm}(p - 1, q - 1)}$. -/
theorem not_exists_abs_sum_omegaStar_sq_sub_unrestricted_lcm_le :
    ¬ ∃ C : ℝ, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) -
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
          x / (((p - 1).lcm (q - 1) : ℕ) : ℝ)| ≤ C * x := by
  obtain ⟨c, hc, X₀, hX₀, h⟩ := exists_le_unrestricted_lcm_sub_sum_omegaStar_sq
  exact not_exists_abs_le_of_omega_x_log_x hc hX₀ fun x hx ↦ by simpa [neg_sub] using h x hx

/-- The difference between $\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2$ and the un-truncated
prime-pair LCM sum $\sum_{p, q \le \lfloor x \rfloor_+} \frac{x}{\mathrm{lcm}(p - 1, q - 1)}$ is
not $O(x)$ as $x \to \infty$. -/
theorem not_isBigO_sum_omegaStar_sq_sub_unrestricted_lcm :
    ¬ Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) -
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ q ∈ Nat.primesLE ⌊x⌋₊,
          x / (((p - 1).lcm (q - 1) : ℕ) : ℝ))
      (fun x : ℝ ↦ x) :=
  not_isBigO_of_not_exists_abs_le not_exists_abs_sum_omegaStar_sq_sub_unrestricted_lcm_le

/-- Explicit quantifier negation refuting an $O(x)$ bound on the difference between
$\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2$ and the un-truncated totient-weighted sum
$x \sum_{d=1}^{\lfloor x \rfloor_+} \varphi(d)
\bigl(\sum_{p \in \mathcal{P}_d(x)} \frac{1}{p - 1}\bigr)^2$. -/
theorem not_exists_abs_sum_omegaStar_sq_sub_totient_primesCongrOne_sq_le :
    ¬ ∃ C : ℝ, ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) -
        x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
          (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d x, (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2| ≤ C * x := by
  obtain ⟨c, hc, X₀, hX₀, h⟩ := exists_le_totient_primesCongrOne_sq_sub_sum_omegaStar_sq
  exact not_exists_abs_le_of_omega_x_log_x hc hX₀ fun x hx ↦ by simpa [neg_sub] using h x hx

/-- The difference between $\sum_{n=1}^{\lfloor x \rfloor_+} \omega^*(n)^2$ and the un-truncated
totient-weighted progression sum $x \sum_{d=1}^{\lfloor x \rfloor_+} \varphi(d)
\bigl(\sum_{p \in \mathcal{P}_d(x)} \frac{1}{p - 1}\bigr)^2$ is not $O(x)$ as $x \to \infty$. -/
theorem not_isBigO_sum_omegaStar_sq_sub_totient_primesCongrOne_sq :
    ¬ Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Nat.omegaStar n : ℝ) ^ 2) -
        x * ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
          (d.totient : ℝ) * (∑ p ∈ Nat.primesCongrOne d x, (((p - 1 : ℕ) : ℝ)⁻¹)) ^ 2)
      (fun x : ℝ ↦ x) :=
  not_isBigO_of_not_exists_abs_le not_exists_abs_sum_omegaStar_sq_sub_totient_primesCongrOne_sq_le

end OmittedTailAndDisproof

end Papers.arxiv_2208_06704
