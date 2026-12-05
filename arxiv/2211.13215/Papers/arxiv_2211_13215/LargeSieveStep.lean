module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, "Partial Liouville sums over
   divisors", arXiv:2211.13215, https://arxiv.org/abs/2211.13215. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_13215.Errata

import PaperLib.NumberTheory.Analytic.LargeSieve.Inequality
import Mathlib.Algebra.Order.Chebyshev

/-!
# Large-Sieve $\ell^2$ Totient Bound (Corollary 1) for `arXiv:2211.13215`

This module proves Corollary 1 (`\label{COROLLARY}` in `Partial_Sums.tex`) from Milo Moses,
*Partial Liouville sums over divisors* (`arXiv:2211.13215`), for both zero-indexed sequences
$(a_{n,x})_{n \ge 0}$ and positive-indexed sequences $(a_{n,x})_{n \ge 1}$:

1. Combining the repaired Ramanujan-sum identity (`moebiusAvgSumFromZero_eq_sum_Icc_coprime`)
   with Cauchy–Schwarz and the Farey rational large sieve inequality
   (`LargeSieve.farey_large_sieve`) gives the finite-$x$, finite-$Q$ bound
   $$\sum_{1 \le q \le Q} \frac{|g_x(q)|^2}{\varphi(q)}
     \le \frac{Q^2 + \pi \lceil x \rceil_+}{x^2} \sum_{0 \le n < x} |a_{n,x}|^2.$$
2. Taking $x \to \infty$ under $\limsup_{x \to \infty} x^{-1} \sum_{n < x} |a_{n,x}|^2 < \infty$
   yields a uniform bound on all partial sums in $Q$, hence convergence of
   $\sum_{q=1}^{\infty} |g(q)|^2 / \varphi(q)$ (`Summable` and explicit `tsum` bounds).

## Main declarations

- `Papers.«arxiv-2211.13215».sum_Icc_norm_sq_moebiusAvgSumFromZero_div_totient_le`:
  finite-$x$, finite-$Q$ large-sieve bound for `moebiusAvgSumFromZero`.
- `Papers.«arxiv-2211.13215».sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero`,
  `Papers.«arxiv-2211.13215».summable_norm_sq_div_totient_fromZero`,
  `Papers.«arxiv-2211.13215».summable_norm_sq_div_totient_succ_fromZero`:
  Corollary 1 (`Summable` and `Finset.Icc` bounds) for zero-indexed sequences $(a_{n,x})_{n \ge 0}$.
- `Papers.«arxiv-2211.13215».summable_norm_sq_div_totient`,
  `Papers.«arxiv-2211.13215».summable_norm_sq_div_totient_succ`,
  `Papers.«arxiv-2211.13215».tsum_norm_sq_div_totient_le_of_eventually_le`:
  Corollary 1 (`Summable` and `tsum` upper bound) for positive-indexed sequences
  $(a_{n,x})_{n \ge 1}$.

## Source correspondence

- `Partial-Liouville-Sums.tex`, Corollary 2.1.
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2211_13215

private lemma card_filter_Icc_coprime {q : ℕ} (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (Nat.Coprime · q)).card = q.totient := by
  have hones : ((Finset.Icc 1 q).filter (Nat.Coprime · q)).card =
      ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), (1 : ℕ) := by
    simp
  have hfilt : (Finset.range q).filter (Nat.Coprime · q) =
      (Finset.range q).filter (Nat.Coprime q) := by
    ext b
    simp [Nat.coprime_comm]
  rw [hones, sum_coprime_Icc_eq_sum_coprime_range hq (f := fun _ : ℝ ↦ (1 : ℕ)) (fun _ ↦ rfl),
    hfilt]
  simp [Nat.totient_eq_card_coprime]

private lemma expAvgSumFromZero_eq_trigPoly (a : ℕ → ℝ → ℂ) (x α : ℝ) :
    expAvgSumFromZero a x α =
      (x : ℂ)⁻¹ *
        CircleMethod.trigPoly (fun m : ℤ ↦ if 0 ≤ m then a m.toNat x else 0) (-1) ⌈x⌉₊ α := by
  rw [expAvgSumFromZero_def, CircleMethod.trigPoly_def]
  congr 1
  symm
  refine Finset.sum_bij (fun m _ ↦ m.toNat) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_Ioc] at hm₁ hm₂
    omega
  · intro n hn
    rw [Finset.mem_range] at hn
    refine ⟨(n : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro m hm
    have hm0 : 0 ≤ m := by
      rw [Finset.mem_Ioc] at hm
      omega
    have hm_cast : (m : ℝ) = ((m.toNat : ℕ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hm0).symm
    simp [hm0, hm_cast]

private lemma sum_Ioc_norm_sq_eq_sum_range (a : ℕ → ℝ → ℂ) (x : ℝ) :
    ∑ m ∈ Finset.Ioc (-1 : ℤ) (-1 + (⌈x⌉₊ : ℤ)),
        ‖if 0 ≤ m then a m.toNat x else 0‖ ^ 2 =
      ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2 := by
  refine Finset.sum_bij (fun m _ ↦ m.toNat) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_range]
    omega
  · intro m₁ hm₁ m₂ hm₂ h
    rw [Finset.mem_Ioc] at hm₁ hm₂
    omega
  · intro n hn
    rw [Finset.mem_range] at hn
    refine ⟨(n : ℤ), Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro m hm
    have hm0 : 0 ≤ m := by
      rw [Finset.mem_Ioc] at hm
      omega
    simp [hm0]

/-- Finite-$x$, finite-$Q$ Farey large-sieve bound for `moebiusAvgSumFromZero`: for $x > 0$ and
$Q \ge 1$,
$$\sum_{q=1}^Q \frac{\|g_x(q)\|^2}{\varphi(q)}
  \le \frac{Q^2 + \pi \lceil x \rceil_+}{x^2} \sum_{0 \le n < x} \|a_{n,x}\|^2.$$ -/
theorem sum_Icc_norm_sq_moebiusAvgSumFromZero_div_totient_le
    (a : ℕ → ℝ → ℂ) {x : ℝ} (hx : 0 < x) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, ‖moebiusAvgSumFromZero a x q‖ ^ 2 / (q.totient : ℝ) ≤
      ((Q : ℝ) ^ 2 + Real.pi * ⌈x⌉₊) / x ^ 2 * ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2 := by
  have hcs : ∀ q ∈ Finset.Icc 1 Q,
      ‖moebiusAvgSumFromZero a x q‖ ^ 2 / (q.totient : ℝ) ≤
        ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖expAvgSumFromZero a x ((b : ℝ) / q)‖ ^ 2 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq1
    rw [moebiusAvgSumFromZero_eq_sum_Icc_coprime a x hq1]
    have hnorm : ‖∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          expAvgSumFromZero a x ((b : ℝ) / q)‖ ^ 2 ≤
        (∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖expAvgSumFromZero a x ((b : ℝ) / q)‖) ^ 2 := by
      have htri := norm_sum_le ((Finset.Icc 1 q).filter (Nat.Coprime · q))
        (fun b ↦ expAvgSumFromZero a x ((b : ℝ) / q))
      nlinarith [norm_nonneg (∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        expAvgSumFromZero a x ((b : ℝ) / q))]
    have hsq := sq_sum_le_card_mul_sum_sq
      (s := (Finset.Icc 1 q).filter (Nat.Coprime · q))
      (f := fun b ↦ ‖expAvgSumFromZero a x ((b : ℝ) / q)‖)
    rw [card_filter_Icc_coprime hq1] at hsq
    rw [div_le_iff₀ hphi_pos, mul_comm _ (q.totient : ℝ)]
    exact hnorm.trans hsq
  have hsum_cs :
      ∑ q ∈ Finset.Icc 1 Q, ‖moebiusAvgSumFromZero a x q‖ ^ 2 / (q.totient : ℝ) ≤
        ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖expAvgSumFromZero a x ((b : ℝ) / q)‖ ^ 2 :=
    Finset.sum_le_sum hcs
  let c : ℤ → ℂ := fun m ↦ if 0 ≤ m then a m.toNat x else 0
  have htrig :
      ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖expAvgSumFromZero a x ((b : ℝ) / q)‖ ^ 2 =
        (x ^ 2)⁻¹ * ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖CircleMethod.trigPoly c (-1) ⌈x⌉₊ ((b : ℝ) / q)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [expAvgSumFromZero_eq_trigPoly, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hx.le, mul_pow, inv_pow]
  have hN : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx
  have hls := LargeSieve.farey_large_sieve hQ c (-1) hN
  rw [sum_Ioc_norm_sq_eq_sum_range] at hls
  calc ∑ q ∈ Finset.Icc 1 Q, ‖moebiusAvgSumFromZero a x q‖ ^ 2 / (q.totient : ℝ)
      ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖expAvgSumFromZero a x ((b : ℝ) / q)‖ ^ 2 := hsum_cs
    _ = (x ^ 2)⁻¹ * ∑ q ∈ Finset.Icc 1 Q, ∑ b ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ‖CircleMethod.trigPoly c (-1) ⌈x⌉₊ ((b : ℝ) / q)‖ ^ 2 := htrig
    _ ≤ (x ^ 2)⁻¹ * (((Q : ℝ) ^ 2 + Real.pi * ⌈x⌉₊) *
          ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hls (by positivity)
    _ = ((Q : ℝ) ^ 2 + Real.pi * ⌈x⌉₊) / x ^ 2 * ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2 := by
        ring

/-- Uniform partial-sum bound in $Q$ from an eventual bound
$x^{-1} \sum_{n < x} \|a_{n,x}\|^2 \le C$ (quantitative $\ell^2$ totient form for zero-indexed
sequences). -/
theorem sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero
    {a : ℕ → ℝ → ℂ} {g : ℕ → ℂ} {C : ℝ}
    (hbound : ∀ᶠ x in atTop, x⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2 ≤ C)
    (hg : ∀ q : ℕ, 1 ≤ q → Tendsto (fun x : ℝ ↦ moebiusAvgSumFromZero a x q) atTop (𝓝 (g q)))
    {Q : ℕ} (hQ : 1 ≤ Q) :
    ∑ q ∈ Finset.Icc 1 Q, ‖g q‖ ^ 2 / (q.totient : ℝ) ≤ Real.pi * C := by
  have hlhs_lim :
      Tendsto (fun x : ℝ ↦
        ∑ q ∈ Finset.Icc 1 Q, ‖moebiusAvgSumFromZero a x q‖ ^ 2 / (q.totient : ℝ))
        atTop (𝓝 (∑ q ∈ Finset.Icc 1 Q, ‖g q‖ ^ 2 / (q.totient : ℝ))) := by
    refine tendsto_finsetSum _ fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    exact (((hg q hq1).norm).pow 2).div_const (q.totient : ℝ)
  have hceil_div : Tendsto (fun x : ℝ ↦ (⌈x⌉₊ : ℝ) / x) atTop (𝓝 1) := by
    have hhi : Tendsto (fun x : ℝ ↦ 1 + 1 / x) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (one_le_div hx).mpr (Nat.le_ceil x)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlt := Nat.ceil_lt_add_one hx.le
      rw [show 1 + 1 / x = (x + 1) / x by field_simp [hx.ne']]
      exact div_le_div_of_nonneg_right hlt.le hx.le
  have hcoeff_lim :
      Tendsto (fun x : ℝ ↦ (((Q : ℝ) ^ 2 + Real.pi * ⌈x⌉₊) / x) * C) atTop (𝓝 (Real.pi * C)) := by
    have hq2 : Tendsto (fun x : ℝ ↦ ((Q : ℝ) ^ 2) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hpi : Tendsto (fun x : ℝ ↦ Real.pi * ((⌈x⌉₊ : ℝ) / x)) atTop (𝓝 (Real.pi * 1)) :=
      tendsto_const_nhds.mul hceil_div
    have hsum : Tendsto (fun x : ℝ ↦ ((Q : ℝ) ^ 2) / x + Real.pi * ((⌈x⌉₊ : ℝ) / x))
        atTop (𝓝 (0 + Real.pi * 1)) := hq2.add hpi
    rw [zero_add, mul_one] at hsum
    refine (hsum.mul_const C).congr fun x ↦ ?_
    ring
  refine le_of_tendsto_of_tendsto hlhs_lim hcoeff_lim ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbound] with x hx hbx
  have hls := sum_Icc_norm_sq_moebiusAvgSumFromZero_div_totient_le a hx hQ
  have hrew : ((Q : ℝ) ^ 2 + Real.pi * ⌈x⌉₊) / x ^ 2 * ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2 =
      (((Q : ℝ) ^ 2 + Real.pi * ⌈x⌉₊) / x) * (x⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2) := by
    field_simp [hx.ne']
  have hcoeff_nn : 0 ≤ ((Q : ℝ) ^ 2 + Real.pi * ⌈x⌉₊) / x := by positivity
  rw [hrew] at hls
  exact hls.trans (mul_le_mul_of_nonneg_left hbx hcoeff_nn)

/-- Large-sieve $\ell^2$ totient convergence for zero-indexed sequences $(a_{n,x})_{n \ge 0}$:
under $\limsup_{x \to \infty} x^{-1} \sum_{0 \le n < x} |a_{n,x}|^2 < \infty$, if
$g(q) = \lim_{x \to \infty} g_x(q)$ exists for all $q \ge 1$, then
$\sum_{q=1}^{\infty} |g(q)|^2 / \varphi(q)$ converges (`Summable`). -/
theorem summable_norm_sq_div_totient_fromZero
    {a : ℕ → ℝ → ℂ} {g : ℕ → ℂ}
    (hsup : Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤)
    (hg : ∀ q : ℕ, 1 ≤ q → Tendsto (fun x : ℝ ↦ moebiusAvgSumFromZero a x q) atTop (𝓝 (g q))) :
    Summable (fun q : ℕ ↦ if q = 0 then 0 else ‖g q‖ ^ 2 / (q.totient : ℝ)) := by
  obtain ⟨C, _, hbound⟩ := exists_pos_eventually_le_of_limsup_lt_top hsup
  refine summable_of_sum_range_le (c := Real.pi * C)
    (fun q ↦ by split_ifs <;> positivity) fun N ↦ ?_
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Finset.sum_range_zero]
    have hq1 := sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero hbound hg (Q := 1) le_rfl
    have hnn : 0 ≤ ∑ q ∈ Finset.Icc 1 1, ‖g q‖ ^ 2 / (q.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hnn.trans hq1
  · have hsum_eq : ∑ q ∈ Finset.range N, (if q = 0 then 0 else ‖g q‖ ^ 2 / (q.totient : ℝ)) =
        ∑ q ∈ Finset.Icc 1 (N - 1), ‖g q‖ ^ 2 / (q.totient : ℝ) := by
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN1,
        Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
      have hIco : Finset.Ico (0 + 1) N = Finset.Icc 1 (N - 1) := by
        ext q; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq0 : q ≠ 0 := by
        have := (Finset.mem_Icc.mp hq).1
        omega
      exact ite_eq_right hq0
    rw [hsum_eq]
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hN) with rfl | hN2
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hq1 := sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero hbound hg (Q := 1) le_rfl
      have hnn : 0 ≤ ∑ q ∈ Finset.Icc 1 1, ‖g q‖ ^ 2 / (q.totient : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      exact hnn.trans hq1
    · exact sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero hbound hg (by omega)

/-- Shifted ($q \mapsto q + 1$) version of `summable_norm_sq_div_totient_fromZero`. -/
theorem summable_norm_sq_div_totient_succ_fromZero
    {a : ℕ → ℝ → ℂ} {g : ℕ → ℂ}
    (hsup : Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤)
    (hg : ∀ q : ℕ, 1 ≤ q → Tendsto (fun x : ℝ ↦ moebiusAvgSumFromZero a x q) atTop (𝓝 (g q))) :
    Summable (fun q : ℕ ↦ ‖g (q + 1)‖ ^ 2 / ((q + 1).totient : ℝ)) := by
  have hs := (summable_nat_add_iff 1).mpr (summable_norm_sq_div_totient_fromZero hsup hg)
  refine hs.congr fun q ↦ ?_
  have hne : q + 1 ≠ 0 := by omega
  exact ite_eq_right hne

private lemma sum_range_eq_sum_Ico_one {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M)
    (hf0 : f 0 = 0) :
    ∑ n ∈ Finset.range N, f n = ∑ n ∈ Finset.Ico 1 N, f n := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN1,
      Finset.sum_insert (by simp), hf0, zero_add]
    rfl

private lemma sum_range_norm_sq_zeroAtZero (a : ℕ → ℝ → ℂ) (x : ℝ) :
    ∑ n ∈ Finset.range ⌈x⌉₊, ‖zeroAtZero a n x‖ ^ 2 =
      ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 := by
  rw [sum_range_eq_sum_Ico_one ⌈x⌉₊ _ (by simp [zeroAtZero_zero])]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (Finset.mem_Ico.mp hn).1
  rw [zeroAtZero_of_ne_zero a hn0]

/-- Quantitative `tsum` bound for positive-indexed sequences $(a_{n,x})_{n \ge 1}$ satisfying an
eventual upper bound $x^{-1} \sum_{1 \le n < x} |a_{n,x}|^2 \le C$. -/
theorem tsum_norm_sq_div_totient_le_of_eventually_le
    {a : ℕ → ℝ → ℂ} {g : ℕ → ℂ} {C : ℝ}
    (hbound : ∀ᶠ x in atTop, x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 ≤ C)
    (hg : ∀ q : ℕ, 1 ≤ q → Tendsto (fun x : ℝ ↦ moebiusAvgSum a x q) atTop (𝓝 (g q))) :
    ∑' q : ℕ, (if q = 0 then 0 else ‖g q‖ ^ 2 / (q.totient : ℝ)) ≤ Real.pi * C := by
  have hbound' : ∀ᶠ x in atTop,
      x⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊, ‖zeroAtZero a n x‖ ^ 2 ≤ C :=
    hbound.mono fun x hx ↦ by rwa [sum_range_norm_sq_zeroAtZero]
  have hg' : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun x : ℝ ↦ moebiusAvgSumFromZero (zeroAtZero a) x q) atTop (𝓝 (g q)) := by
    intro q hq
    simpa only [moebiusAvgSumFromZero_zeroAtZero] using hg q hq
  refine Real.tsum_le_of_sum_range_le (fun q ↦ by split_ifs <;> positivity) fun N ↦ ?_
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Finset.sum_range_zero]
    have hq1 := sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero hbound' hg' (Q := 1) le_rfl
    have hnn : 0 ≤ ∑ q ∈ Finset.Icc 1 1, ‖g q‖ ^ 2 / (q.totient : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    exact hnn.trans hq1
  · have hsum_eq : ∑ q ∈ Finset.range N, (if q = 0 then 0 else ‖g q‖ ^ 2 / (q.totient : ℝ)) =
        ∑ q ∈ Finset.Icc 1 (N - 1), ‖g q‖ ^ 2 / (q.totient : ℝ) := by
      have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
      rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico hN1,
        Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
      have hIco : Finset.Ico (0 + 1) N = Finset.Icc 1 (N - 1) := by
        ext q; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hIco]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq0 : q ≠ 0 := by
        have := (Finset.mem_Icc.mp hq).1
        omega
      exact ite_eq_right hq0
    rw [hsum_eq]
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hN) with rfl | hN2
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have hq1 := sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero hbound' hg' (Q := 1)
        le_rfl
      have hnn : 0 ≤ ∑ q ∈ Finset.Icc 1 1, ‖g q‖ ^ 2 / (q.totient : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      exact hnn.trans hq1
    · exact sum_Icc_norm_sq_div_totient_le_of_eventually_le_fromZero hbound' hg' (by omega)

/-- Large-sieve $\ell^2$ totient convergence for positive-indexed sequences $(a_{n,x})_{n \ge 1}$:
under $\limsup_{x \to \infty} x^{-1} \sum_{1 \le n < x} |a_{n,x}|^2 < \infty$, if
$g(q) = \lim_{x \to \infty} g_x(q)$ exists for all $q \ge 1$, then
$\sum_{q=1}^{\infty} |g(q)|^2 / \varphi(q)$ converges (`Summable`). -/
theorem summable_norm_sq_div_totient
    {a : ℕ → ℝ → ℂ} {g : ℕ → ℂ}
    (hsup : Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤)
    (hg : ∀ q : ℕ, 1 ≤ q → Tendsto (fun x : ℝ ↦ moebiusAvgSum a x q) atTop (𝓝 (g q))) :
    Summable (fun q : ℕ ↦ if q = 0 then 0 else ‖g q‖ ^ 2 / (q.totient : ℝ)) := by
  have hsup' : Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.range ⌈x⌉₊, ‖zeroAtZero a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤ := by
    simpa only [sum_range_norm_sq_zeroAtZero] using hsup
  have hg' : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun x : ℝ ↦ moebiusAvgSumFromZero (zeroAtZero a) x q) atTop (𝓝 (g q)) := by
    intro q hq
    simpa only [moebiusAvgSumFromZero_zeroAtZero] using hg q hq
  exact summable_norm_sq_div_totient_fromZero hsup' hg'

/-- Shifted ($q \mapsto q + 1$) version of `summable_norm_sq_div_totient`. -/
theorem summable_norm_sq_div_totient_succ
    {a : ℕ → ℝ → ℂ} {g : ℕ → ℂ}
    (hsup : Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤)
    (hg : ∀ q : ℕ, 1 ≤ q → Tendsto (fun x : ℝ ↦ moebiusAvgSum a x q) atTop (𝓝 (g q))) :
    Summable (fun q : ℕ ↦ ‖g (q + 1)‖ ^ 2 / ((q + 1).totient : ℝ)) := by
  have hs := (summable_nat_add_iff 1).mpr (summable_norm_sq_div_totient hsup hg)
  refine hs.congr fun q ↦ ?_
  have hne : q + 1 ≠ 0 := by omega
  exact ite_eq_right hne

end Papers.arxiv_2211_13215
