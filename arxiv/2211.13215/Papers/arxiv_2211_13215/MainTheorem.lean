module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milo Moses, "Partial Liouville sums over
   divisors", arXiv:2211.13215, https://arxiv.org/abs/2211.13215. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.MoebiusReciprocal
public import Papers.arxiv_2211_13215.LargeSieveStep

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Main Theorem (Theorem 1) for `arXiv:2211.13215`

This module proves Theorem 1 (`\label{THEOREM}` in `Partial_Sums.tex`) from Milo Moses,
*Partial Liouville sums over divisors* (`arXiv:2211.13215`):

If $(a_{n,x})_{n \ge 1}$ satisfies $\limsup_{x \to \infty} x^{-1} \sum_{1 \le n < x} |a_{n,x}|^2
< \infty$ and the limits
$$L(z) := \lim_{x \to \infty} \frac{1}{x} \sum_{1 \le n < x} a_{n,x} L(n, z)$$
exist for every $z \in \mathbb{R}$, then $\lim_{z \to \infty} L(z) = 0$.

The proof combines:
1. Extraction of the progression-average limits $f(d) = \lim_{x \to \infty} f_x(d)$ and their
   Möbius transforms $g(q) = \lim_{x \to \infty} g_x(q)$ (`Errata.lean`),
2. Complete multiplicativity of $\lambda$ (`ArithmeticFunction.liouville_apply_mul`) to rewrite
   $L(z) = \sum_{1 \le q < z} \frac{\lambda(q) g(q)}{q} \sum_{1 \le d < z/q} \frac{\lambda(d)}{d}$,
3. Logarithmic decay $\bigl|\sum_{1 \le d < y} \lambda(d)/d\bigr| \le C_L / \max(1, \log y)$
   (`ArithmeticFunction.exists_abs_sum_Ico_liouville_div_le_div_log`),
4. The large-sieve $\ell^2$ totient convergence $\sum_{q=1}^{\infty} |g(q)|^2 / \varphi(q) < \infty$
   (`LargeSieveStep.lean`), and
5. Cauchy–Schwarz across $[1, \lceil z / e^M \rceil_+)$ and
   $[\lceil z / e^M \rceil_+, \lceil z \rceil_+)$ using
   `Real.sum_Ico_one_div_mul_max_one_log_sq_le` and `Real.sum_Ico_one_div_le`.

We also include a non-degenerate intended-domain witness (`a_{n,x} = (-1)^n`) demonstrating joint
satisfiability of all hypotheses with a non-vanishing Möbius transform ($g(2) = 1$).

## Main declarations

- `Papers.«arxiv-2211.13215».tendsto_limit_liouvillePartialSum_atTop_zero`:
  Theorem 1 for an explicit limit function $L : \mathbb{R} \to \mathbb{C}$.
- `Papers.«arxiv-2211.13215».exists_limit_and_tendsto_zero_of_exists_limit`:
  existential limit formulation matching `\label{THEOREM}`.
- `Papers.«arxiv-2211.13215».theorem_witness_alternating_sign`:
  non-degenerate joint-satisfiability witness $a_{n,x} = (-1)^n$.

## Source correspondence

- `Partial-Liouville-Sums.tex`, Theorem 1.1.
-/

@[expose] public section

open Filter Finset
open scoped Topology ArithmeticFunction.Moebius

namespace Papers.arxiv_2211_13215

private lemma sum_Ico_liouville_div_mul_avg_eq (z : ℝ) (f g : ℕ → ℂ)
    (hf : ∀ d : ℕ, 1 ≤ d → f d = ∑ q ∈ d.divisors, g q) :
    ∑ d ∈ Finset.Ico 1 ⌈z⌉₊, ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * f d =
      ∑ q ∈ Finset.Ico 1 ⌈z⌉₊,
        ((ArithmeticFunction.liouville q : ℂ) * g q / (q : ℂ)) *
          ∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
            ((ArithmeticFunction.liouville m : ℂ) / (m : ℂ)) := by
  have hlhs :
      ∑ d ∈ Finset.Ico 1 ⌈z⌉₊, ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * f d =
        ∑ d ∈ Finset.Ico 1 ⌈z⌉₊, ∑ q ∈ d.divisors,
          ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * g q := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [hf d (Finset.mem_Ico.mp hd).1, Finset.mul_sum]
  have hrhs :
      ∑ q ∈ Finset.Ico 1 ⌈z⌉₊,
          ((ArithmeticFunction.liouville q : ℂ) * g q / (q : ℂ)) *
            ∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
              ((ArithmeticFunction.liouville m : ℂ) / (m : ℂ)) =
        ∑ q ∈ Finset.Ico 1 ⌈z⌉₊, ∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
          ((ArithmeticFunction.liouville q : ℂ) * g q / (q : ℂ)) *
            ((ArithmeticFunction.liouville m : ℂ) / (m : ℂ)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  rw [hlhs, hrhs, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p ↦ ⟨p.2, p.1 / p.2⟩)
    (fun r ↦ ⟨r.1 * r.2, r.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hd1, hdz⟩, ⟨hqd, _⟩⟩
    have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hqd hd1
    have hm1 : 1 ≤ d / q := Nat.div_pos (Nat.le_of_dvd hd1 hqd) hq1
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hlt : ((d / q : ℕ) : ℝ) < z / (q : ℝ) := by
      rw [lt_div_iff₀ hq_rpos, ← Nat.cast_mul, Nat.div_mul_cancel hqd]
      exact Nat.lt_ceil.mp hdz
    exact ⟨⟨hq1, Nat.lt_ceil.mpr (lt_of_le_of_lt (by
      have hqm : q ≤ d := Nat.le_of_dvd hd1 hqd
      exact_mod_cast hqm) (Nat.lt_ceil.mp hdz))⟩, ⟨hm1, Nat.lt_ceil.mpr hlt⟩⟩
  · rintro ⟨q, m⟩ hr
    simp only [Finset.mem_sigma, Finset.mem_Ico, Nat.mem_divisors] at hr ⊢
    rcases hr with ⟨⟨hq1, _⟩, ⟨hm1, hmz⟩⟩
    have hqm1 : 1 ≤ q * m := Nat.mul_pos hq1 hm1
    have hq_rpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hlt : ((q * m : ℕ) : ℝ) < z := by
      rw [Nat.cast_mul, mul_comm (q : ℝ)]
      exact (lt_div_iff₀ hq_rpos).mp (Nat.lt_ceil.mp hmz)
    exact ⟨⟨hqm1, Nat.lt_ceil.mpr hlt⟩, ⟨dvd_mul_right q m, by omega⟩⟩
  · rintro ⟨d, q⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
  · rintro ⟨q, m⟩ hr
    simp only [Finset.mem_sigma, Finset.mem_Ico] at hr
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m hr.1.1))
  · rintro ⟨d, q⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ico, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨hd1, _⟩, ⟨hqd, _⟩⟩
    have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hqd hd1
    have hm1 : 1 ≤ d / q := Nat.div_pos (Nat.le_of_dvd hd1 hqd) hq1
    have hmul : q * (d / q) = d := Nat.mul_div_cancel' hqd
    have hliou :
        (ArithmeticFunction.liouville d : ℂ) =
          (ArithmeticFunction.liouville q : ℂ) * (ArithmeticFunction.liouville (d / q) : ℂ) := by
      conv_lhs => rw [← hmul]
      rw [ArithmeticFunction.liouville_apply_mul]
      push_cast
      rfl
    have hcast : (d : ℂ) = (q : ℂ) * ((d / q : ℕ) : ℂ) := by
      conv_lhs => rw [← hmul]
      push_cast
      rfl
    rw [hliou, hcast]
    ring

private lemma cauchy_schwarz_totient_bound (s : Finset ℕ) (hs : ∀ q ∈ s, 1 ≤ q)
    (g : ℕ → ℂ) (z : ℝ) :
    ∑ q ∈ s, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q))) ≤
      Real.sqrt ((∑ q ∈ s, ‖g q‖ ^ 2 / (q.totient : ℝ)) *
        (∑ q ∈ s, (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2))) := by
  let u : ℕ → ℝ := fun q ↦ ‖g q‖ / Real.sqrt (q.totient : ℝ)
  let v : ℕ → ℝ := fun q ↦ Real.sqrt (q.totient : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)))
  have hprod : ∀ q ∈ s, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q))) = u q * v q := by
    intro q hq
    have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (hs q hq)
    have hsqrt_ne : Real.sqrt (q.totient : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphi_pos).ne'
    dsimp only [u, v]
    field_simp [hsqrt_ne]
  have hsq :
      (∑ q ∈ s, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q)))) ^ 2 ≤
        (∑ q ∈ s, ‖g q‖ ^ 2 / (q.totient : ℝ)) *
          (∑ q ∈ s, (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2)) := by
    calc (∑ q ∈ s, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q)))) ^ 2
        = (∑ q ∈ s, u q * v q) ^ 2 := by
          congr 1
          exact Finset.sum_congr rfl hprod
      _ ≤ (∑ q ∈ s, u q ^ 2) * (∑ q ∈ s, v q ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq s u v
      _ ≤ (∑ q ∈ s, ‖g q‖ ^ 2 / (q.totient : ℝ)) *
            (∑ q ∈ s, (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2)) := by
          refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ by positivity)
          · refine Finset.sum_le_sum fun q hq ↦ ?_
            have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := by positivity
            dsimp only [u]
            rw [div_pow, Real.sq_sqrt hphi_nn]
          · refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq1 : 1 ≤ q := hs q hq
            have hphi_nn : (0 : ℝ) ≤ (q.totient : ℝ) := by positivity
            have hphi_le : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
            have hmax_pos : (0 : ℝ) < max 1 (Real.log (z / q)) := by positivity
            dsimp only [v]
            rw [div_pow, Real.sq_sqrt hphi_nn, mul_pow]
            calc (q.totient : ℝ) / ((q : ℝ) ^ 2 * max 1 (Real.log (z / q)) ^ 2)
                ≤ (q : ℝ) / ((q : ℝ) ^ 2 * max 1 (Real.log (z / q)) ^ 2) := by
                  gcongr
              _ = 1 / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) := by
                  field_simp [hq_pos.ne', hmax_pos.ne']
  exact Real.le_sqrt_of_sq_le hsq

private lemma sum_Ico_le_tsum_add {w : ℕ → ℝ} (hw : Summable w) (hnn : ∀ n, 0 ≤ w n)
    (K M : ℕ) :
    ∑ q ∈ Finset.Ico K M, w q ≤ ∑' j : ℕ, w (j + K) := by
  have hwK : Summable (fun j : ℕ ↦ w (j + K)) := (summable_nat_add_iff K).mpr hw
  rcases le_or_gt M K with hMK | hKM
  · rw [Finset.Ico_eq_empty (not_lt.mpr hMK), Finset.sum_empty]
    exact tsum_nonneg fun j ↦ hnn (j + K)
  · have hbij : ∑ q ∈ Finset.Ico K M, w q = ∑ j ∈ Finset.range (M - K), w (j + K) := by
      refine Finset.sum_bij (fun q _ ↦ q - K) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_Ico] at hq
        rw [Finset.mem_range]
        omega
      · intro q₁ hq₁ q₂ hq₂ h
        rw [Finset.mem_Ico] at hq₁ hq₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨j + K, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro q hq
        rw [Finset.mem_Ico] at hq
        have hqK : q - K + K = q := by omega
        rw [hqK]
    rw [hbij]
    exact hwK.sum_le_tsum (Finset.range (M - K)) fun j _ ↦ hnn (j + K)

private lemma norm_liouvillePartialSum_limit_le
    {L : ℝ → ℂ} {g : ℕ → ℂ} {C_L : ℝ}
    (hPNT : ∀ y : ℝ, 1 ≤ y →
      |∑ d ∈ Finset.Ico 1 ⌈y⌉₊, (ArithmeticFunction.liouville d : ℝ) / d| ≤
        C_L / max 1 (Real.log y))
    (hLz_eq : ∀ z : ℝ, L z =
      ∑ q ∈ Finset.Ico 1 ⌈z⌉₊,
        ((ArithmeticFunction.liouville q : ℂ) * g q / (q : ℂ)) *
          ∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
            ((ArithmeticFunction.liouville m : ℂ) / (m : ℂ)))
    (z : ℝ) :
    ‖L z‖ ≤ C_L * ∑ q ∈ Finset.Ico 1 ⌈z⌉₊, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q))) := by
  rw [hLz_eq z, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq ↦ ?_)
  have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
  have hqz : (q : ℝ) < z := Nat.lt_ceil.mp (Finset.mem_Ico.mp hq).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hy : 1 ≤ z / (q : ℝ) := (one_le_div hq_pos).mpr hqz.le
  have hliou_norm : ‖(ArithmeticFunction.liouville q : ℂ)‖ = 1 := by
    have hq0 : q ≠ 0 := by omega
    rw [ArithmeticFunction.liouville_apply hq0]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  have hinner_norm :
      ‖∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
          ((ArithmeticFunction.liouville m : ℂ) / (m : ℂ))‖ ≤
        C_L / max 1 (Real.log (z / (q : ℝ))) := by
    have hcast :
        ∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
            ((ArithmeticFunction.liouville m : ℂ) / (m : ℂ)) =
          (((∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
            (ArithmeticFunction.liouville m : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact hPNT (z / (q : ℝ)) hy
  rw [norm_mul, norm_div, norm_mul, hliou_norm, one_mul, Complex.norm_natCast]
  calc (‖g q‖ / (q : ℝ)) *
        ‖∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
            ((ArithmeticFunction.liouville m : ℂ) / (m : ℂ))‖
      ≤ (‖g q‖ / (q : ℝ)) * (C_L / max 1 (Real.log (z / (q : ℝ)))) :=
        mul_le_mul_of_nonneg_left hinner_norm (by positivity)
    _ = C_L * (‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / (q : ℝ))))) := by ring

private lemma two_chunk_totient_sum_le
    {g : ℕ → ℂ} {w : ℕ → ℝ}
    (hw_eq : ∀ q : ℕ, 1 ≤ q → w q = ‖g q‖ ^ 2 / (q.totient : ℝ))
    (hw_sum : Summable w) (hw_nn : ∀ q, 0 ≤ w q)
    {M z : ℝ} (hM1 : 1 ≤ M) (hz_exp : Real.exp M ≤ z) :
    ∑ q ∈ Finset.Ico 1 ⌈z⌉₊, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q))) ≤
      Real.sqrt ((∑' q, w q) * (4 / M)) +
        Real.sqrt ((∑' j : ℕ, w (j + ⌈z / Real.exp M⌉₊)) * (1 + M)) := by
  have hM_pos : 0 < M := by linarith
  have hT_pos : 0 < Real.exp M := Real.exp_pos M
  have h1_le_exp : 1 ≤ Real.exp M := Real.one_le_exp hM_pos.le
  have hz_pos : 0 < z := lt_of_lt_of_le (by linarith) hz_exp
  have ha_ge1 : 1 ≤ z / Real.exp M := (one_le_div hT_pos).mpr hz_exp
  have ha_le_z : z / Real.exp M ≤ z := div_le_self hz_pos.le h1_le_exp
  let K : ℕ := ⌈z / Real.exp M⌉₊
  have hK1 : 1 ≤ K := Nat.one_le_cast.mp (ha_ge1.trans (Nat.le_ceil _))
  have hK_le : K ≤ ⌈z⌉₊ := Nat.ceil_mono ha_le_z
  have hpart : Finset.Ico 1 ⌈z⌉₊ = Finset.Ico 1 K ∪ Finset.Ico K ⌈z⌉₊ := by
    ext q; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 K) (Finset.Ico K ⌈z⌉₊) :=
    Finset.Ico_disjoint_Ico_consecutive 1 K ⌈z⌉₊
  have hS_nn : 0 ≤ ∑' q, w q := tsum_nonneg hw_nn
  have hcs1 :
      ∑ q ∈ Finset.Ico 1 K, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q))) ≤
        Real.sqrt ((∑' q, w q) * (4 / M)) := by
    have hbase := cauchy_schwarz_totient_bound (Finset.Ico 1 K)
      (fun q hq ↦ (Finset.mem_Ico.mp hq).1) g z
    have hf1 : ∑ q ∈ Finset.Ico 1 K, ‖g q‖ ^ 2 / (q.totient : ℝ) ≤ ∑' q, w q := by
      have heq : ∑ q ∈ Finset.Ico 1 K, ‖g q‖ ^ 2 / (q.totient : ℝ) =
          ∑ q ∈ Finset.Ico 1 K, w q :=
        Finset.sum_congr rfl fun q hq ↦ (hw_eq q (Finset.mem_Ico.mp hq).1).symm
      rw [heq]
      exact hw_sum.sum_le_tsum (Finset.Ico 1 K) fun q _ ↦ hw_nn q
    have hf2 : ∑ q ∈ Finset.Ico 1 K, (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) ≤
        4 / M :=
      Real.sum_Ico_one_div_mul_max_one_log_sq_le hz_pos hM1
    refine hbase.trans (Real.sqrt_le_sqrt (mul_le_mul hf1 hf2 ?_ hS_nn))
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcs2 :
      ∑ q ∈ Finset.Ico K ⌈z⌉₊, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q))) ≤
        Real.sqrt ((∑' j : ℕ, w (j + K)) * (1 + M)) := by
    have hbase := cauchy_schwarz_totient_bound (Finset.Ico K ⌈z⌉₊)
      (fun q hq ↦ hK1.trans (Finset.mem_Ico.mp hq).1) g z
    have hf1 : ∑ q ∈ Finset.Ico K ⌈z⌉₊, ‖g q‖ ^ 2 / (q.totient : ℝ) ≤ ∑' j : ℕ, w (j + K) := by
      have heq : ∑ q ∈ Finset.Ico K ⌈z⌉₊, ‖g q‖ ^ 2 / (q.totient : ℝ) =
          ∑ q ∈ Finset.Ico K ⌈z⌉₊, w q :=
        Finset.sum_congr rfl fun q hq ↦ (hw_eq q (hK1.trans (Finset.mem_Ico.mp hq).1)).symm
      rw [heq]
      exact sum_Ico_le_tsum_add hw_sum hw_nn K ⌈z⌉₊
    have hf2 : ∑ q ∈ Finset.Ico K ⌈z⌉₊, (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) ≤
        1 + M := by
      have hterm : ∀ q ∈ Finset.Ico K ⌈z⌉₊,
          (1 : ℝ) / ((q : ℝ) * max 1 (Real.log (z / q)) ^ 2) ≤ (1 : ℝ) / q := by
        intro q hq
        have hq_pos : (0 : ℝ) < (q : ℝ) := by
          have := hK1.trans (Finset.mem_Ico.mp hq).1
          exact_mod_cast this
        have hmax1 : 1 ≤ max 1 (Real.log (z / q)) ^ 2 := by
          have h1 : 1 ≤ max 1 (Real.log (z / q)) := le_max_left _ _
          nlinarith
        have hden : (q : ℝ) ≤ (q : ℝ) * max 1 (Real.log (z / q)) ^ 2 :=
          le_mul_of_one_le_right hq_pos.le hmax1
        exact one_div_le_one_div_of_le hq_pos hden
      have hlog : Real.log (z / (z / Real.exp M)) = M := by
        rw [div_div_cancel₀ hz_pos.ne', Real.log_exp]
      have hharm := Real.sum_Ico_one_div_le ha_ge1 ha_le_z
      rw [hlog] at hharm
      exact (Finset.sum_le_sum hterm).trans hharm
    refine hbase.trans (Real.sqrt_le_sqrt (mul_le_mul hf1 hf2 ?_ ?_))
    · exact Finset.sum_nonneg fun _ _ ↦ by positivity
    · exact tsum_nonneg fun j ↦ hw_nn (j + K)
  rw [hpart, Finset.sum_union hdisj]
  exact add_le_add hcs1 hcs2

/-- Vanishing of partial Liouville divisor-sum limits: let $(a_{n,x})_{n \ge 1}$ satisfy
$\limsup_{x \to \infty} x^{-1} \sum_{1 \le n < x} |a_{n,x}|^2 < \infty$. If the limits
$$L(z) = \lim_{x \to \infty} x^{-1} \sum_{1 \le n < x} a_{n,x} L(n, z)$$
exist for every $z \in \mathbb{R}$, then $\lim_{z \to \infty} L(z) = 0$. -/
theorem tendsto_limit_liouvillePartialSum_atTop_zero
    {a : ℕ → ℝ → ℂ} {L : ℝ → ℂ}
    (hsup : Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤)
    (hL : ∀ z : ℝ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 (L z))) :
    Tendsto L atTop (𝓝 0) := by
  have hf_ex : ∀ d : ℕ, 1 ≤ d →
      ∃ fd : ℂ, Tendsto (fun x : ℝ ↦ avgMultipleSum a x d) atTop (𝓝 fd) :=
    fun d hd ↦ ⟨_, tendsto_avgMultipleSum_of_tendsto_mul_liouvillePartialSum hL d hd⟩
  choose f hf_lim using hf_ex
  let f0 : ℕ → ℂ := fun d ↦ if hd : 1 ≤ d then f d hd else 0
  let g : ℕ → ℂ := fun q ↦ ∑ d ∈ q.divisors, (μ (q / d) : ℂ) * f0 d
  have hf0_lim : ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun x : ℝ ↦ avgMultipleSum a x d) atTop (𝓝 (f0 d)) := by
    intro d hd
    simpa only [f0, dite_eq_left hd] using hf_lim d hd
  have hg_lim : ∀ q : ℕ, 1 ≤ q →
      Tendsto (fun x : ℝ ↦ moebiusAvgSum a x q) atTop (𝓝 (g q)) := by
    intro q _
    simp only [moebiusAvgSum_def, g]
    refine tendsto_finsetSum _ fun d hd ↦ ?_
    exact tendsto_const_nhds.mul (hf0_lim d (Nat.pos_of_mem_divisors hd))
  have hf_inv : ∀ d : ℕ, 1 ≤ d → f0 d = ∑ q ∈ d.divisors, g q := by
    intro d hd
    have hsum_lim :
        Tendsto (fun x : ℝ ↦ ∑ q ∈ d.divisors, moebiusAvgSum a x q)
          atTop (𝓝 (∑ q ∈ d.divisors, g q)) :=
      tendsto_finsetSum _ fun q hq ↦ hg_lim q (Nat.pos_of_mem_divisors hq)
    exact tendsto_nhds_unique
      ((hf0_lim d hd).congr fun x ↦ avgMultipleSum_eq_sum_divisors_moebiusAvgSum a x hd) hsum_lim
  have hLz_eq : ∀ z : ℝ, L z =
      ∑ q ∈ Finset.Ico 1 ⌈z⌉₊,
        ((ArithmeticFunction.liouville q : ℂ) * g q / (q : ℂ)) *
          ∑ m ∈ Finset.Ico 1 ⌈z / (q : ℝ)⌉₊,
            ((ArithmeticFunction.liouville m : ℂ) / (m : ℂ)) := by
    intro z
    have hsum_lim :
        Tendsto (fun x : ℝ ↦ ∑ d ∈ Finset.Ico 1 ⌈z⌉₊,
            ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * avgMultipleSum a x d)
          atTop
          (𝓝 (∑ d ∈ Finset.Ico 1 ⌈z⌉₊,
            ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * f0 d)) :=
      tendsto_finsetSum _ fun d hd ↦ tendsto_const_nhds.mul (hf0_lim d (Finset.mem_Ico.mp hd).1)
    have hL_f0 := tendsto_nhds_unique
      ((hL z).congr fun x ↦ inv_mul_sum_Ico_mul_liouvillePartialSum_eq a x z) hsum_lim
    rw [hL_f0, sum_Ico_liouville_div_mul_avg_eq z f0 g hf_inv]
  obtain ⟨C_L, hC_L, hPNT⟩ := ArithmeticFunction.exists_abs_sum_Ico_liouville_div_le_div_log
  let w : ℕ → ℝ := fun q ↦ if q = 0 then 0 else ‖g q‖ ^ 2 / (q.totient : ℝ)
  have hw_sum : Summable w := summable_norm_sq_div_totient hsup hg_lim
  have hw_nn : ∀ q, 0 ≤ w q := fun q ↦ by dsimp only [w]; split_ifs <;> positivity
  have hw_eq : ∀ q : ℕ, 1 ≤ q → w q = ‖g q‖ ^ 2 / (q.totient : ℝ) := fun q hq ↦
    ite_eq_right (by omega)
  let S : ℝ := ∑' q, w q
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := max 1 (16 * C_L ^ 2 * S / ε ^ 2 + 1)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := by linarith
  have hfirst_chunk : C_L * Real.sqrt (S * (4 / M)) < ε / 2 := by
    have hsqrt : Real.sqrt (S * (4 / M)) < ε / (2 * C_L) := by
      rw [Real.sqrt_lt' (by positivity)]
      have hM_gt : 16 * C_L ^ 2 * S / ε ^ 2 < M :=
        lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have h1 : 4 * S < (ε / (2 * C_L)) ^ 2 * M := by
        have hmul := mul_lt_mul_of_pos_left hM_gt (by positivity : 0 < (ε / (2 * C_L)) ^ 2)
        have hrew : (ε / (2 * C_L)) ^ 2 * (16 * C_L ^ 2 * S / ε ^ 2) = 4 * S := by
          field_simp [hC_L.ne', hε.ne']
          ring
        linarith
      rw [← mul_div_assoc, div_lt_iff₀ hM_pos]
      linarith
    calc C_L * Real.sqrt (S * (4 / M)) < C_L * (ε / (2 * C_L)) :=
          mul_lt_mul_of_pos_left hsqrt hC_L
      _ = ε / 2 := by field_simp [hC_L.ne']
  have htail_ev : ∀ᶠ k : ℕ in atTop, ∑' j : ℕ, w (j + k) < (ε / (2 * C_L)) ^ 2 / (1 + M) :=
    (tendsto_sum_nat_add w).eventually (gt_mem_nhds (by positivity))
  rw [eventually_atTop] at htail_ev
  obtain ⟨K₀, hK₀⟩ := htail_ev
  refine ⟨max (Real.exp M) ((K₀ : ℝ) * Real.exp M), fun z hz ↦ ?_⟩
  rw [dist_zero_right]
  have hz_exp : Real.exp M ≤ z := (le_max_left _ _).trans hz
  have hz_K0 : (K₀ : ℝ) * Real.exp M ≤ z := (le_max_right _ _).trans hz
  have hT_pos : 0 < Real.exp M := Real.exp_pos M
  have hK0_le_K : K₀ ≤ ⌈z / Real.exp M⌉₊ :=
    Nat.cast_le.mp (((le_div_iff₀ hT_pos).mpr hz_K0).trans (Nat.le_ceil _))
  have hsecond_chunk :
      C_L * Real.sqrt ((∑' j : ℕ, w (j + ⌈z / Real.exp M⌉₊)) * (1 + M)) < ε / 2 := by
    have hsqrt : Real.sqrt ((∑' j : ℕ, w (j + ⌈z / Real.exp M⌉₊)) * (1 + M)) < ε / (2 * C_L) := by
      rw [Real.sqrt_lt' (by positivity)]
      have h1M_pos : 0 < 1 + M := by linarith
      calc (∑' j : ℕ, w (j + ⌈z / Real.exp M⌉₊)) * (1 + M)
          < ((ε / (2 * C_L)) ^ 2 / (1 + M)) * (1 + M) :=
            mul_lt_mul_of_pos_right (hK₀ _ hK0_le_K) h1M_pos
        _ = (ε / (2 * C_L)) ^ 2 := div_mul_cancel₀ _ h1M_pos.ne'
    calc C_L * Real.sqrt ((∑' j : ℕ, w (j + ⌈z / Real.exp M⌉₊)) * (1 + M))
        < C_L * (ε / (2 * C_L)) := mul_lt_mul_of_pos_left hsqrt hC_L
      _ = ε / 2 := by field_simp [hC_L.ne']
  calc ‖L z‖
      ≤ C_L * ∑ q ∈ Finset.Ico 1 ⌈z⌉₊, ‖g q‖ / ((q : ℝ) * max 1 (Real.log (z / q))) :=
        norm_liouvillePartialSum_limit_le hPNT hLz_eq z
    _ ≤ C_L * (Real.sqrt (S * (4 / M)) +
          Real.sqrt ((∑' j : ℕ, w (j + ⌈z / Real.exp M⌉₊)) * (1 + M))) :=
        mul_le_mul_of_nonneg_left
          (two_chunk_totient_sum_le hw_eq hw_sum hw_nn hM1 hz_exp) hC_L.le
    _ = C_L * Real.sqrt (S * (4 / M)) +
          C_L * Real.sqrt ((∑' j : ℕ, w (j + ⌈z / Real.exp M⌉₊)) * (1 + M)) := mul_add ..
    _ < ε / 2 + ε / 2 := add_lt_add hfirst_chunk hsecond_chunk
    _ = ε := add_halves ε

/-- Existential limit formulation of partial Liouville sum vanishing: if
$\limsup_{x \to \infty} x^{-1} \sum_{1 \le n < x} |a_{n,x}|^2 < \infty$ and
$\lim_{x \to \infty} x^{-1} \sum_{1 \le n < x} a_{n,x} L(n, z)$ exists for every $z$, then there
is a limit function $L : \mathbb{R} \to \mathbb{C}$ satisfying $\lim_{z \to \infty} L(z) = 0$. -/
theorem exists_limit_and_tendsto_zero_of_exists_limit
    (a : ℕ → ℝ → ℂ)
    (hsup : Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤)
    (hex : ∀ z : ℝ, ∃ Lz : ℂ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 Lz)) :
    ∃ L : ℝ → ℂ,
      (∀ z : ℝ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
        a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 (L z))) ∧
      Tendsto L atTop (𝓝 0) := by
  choose L hL using hex
  exact ⟨L, hL, tendsto_limit_liouvillePartialSum_atTop_zero hsup hL⟩

private lemma sum_Ico_even_neg_one_pow (A m : ℕ) :
    ∑ n ∈ Finset.Ico A (A + 2 * m), (-1 : ℂ) ^ n = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show A + 2 * (m + 1) = A + 2 * m + 1 + 1 by ring,
      Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      ih, zero_add, pow_succ (-1 : ℂ) (A + 2 * m), pow_add]
    ring

private lemma sum_Ico_neg_one_pow_norm_le_one (A B : ℕ) :
    ‖∑ n ∈ Finset.Ico A B, (-1 : ℂ) ^ n‖ ≤ 1 := by
  rcases lt_or_ge B A with hBA | hAB
  · simp [Finset.Ico_eq_empty_of_le hBA.le]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hAB
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, sum_Ico_even_neg_one_pow, norm_zero]
      exact zero_le_one
    · rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right A (2 * m)),
        sum_Ico_even_neg_one_pow, zero_add, norm_pow, norm_neg, norm_one, one_pow]

/-- Non-degenerate intended-domain witness for partial Liouville vanishing: the alternating
sequence $a_{n,x} = (-1)^n$ satisfies
$\limsup_{x \to \infty} x^{-1} \sum_{1 \le n < x} |a_{n,x}|^2 < \infty$, converges against
$L(n, z)$ to $L(z) = \sum_{1 \le d < z,\, 2 \mid d} \lambda(d) / d$ (which tends to $0$ as
$z \to \infty$), and has non-zero Möbius transform $g(2) = 1$. -/
theorem theorem_witness_alternating_sign :
    let a : ℕ → ℝ → ℂ := fun n _ ↦ (-1 : ℂ) ^ n
    let L : ℝ → ℂ := fun z ↦
      ∑ d ∈ Finset.Ico 1 ⌈z⌉₊,
        ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * (if 2 ∣ d then (1 : ℂ) else 0)
    Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤ ∧
    (∀ z : ℝ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 (L z))) ∧
    Tendsto (fun x : ℝ ↦ moebiusAvgSum a x 2) atTop (𝓝 (1 : ℂ)) ∧
    Tendsto L atTop (𝓝 0) := by
  intro a L
  have hsup : Filter.limsup (fun x : ℝ ↦
      ((x⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊, ‖a n x‖ ^ 2 : ℝ) : EReal)) atTop < ⊤ := by
    refine limsup_ereal_lt_top_iff_eventually_le.mpr ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hnorm : ∀ n, ‖a n x‖ ^ 2 = 1 := fun n ↦ by
      simp [a]
    simp_rw [hnorm]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hle : ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
      have h1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hx_pos
      exact (Nat.lt_ceil.mp (by omega : ⌈x⌉₊ - 1 < ⌈x⌉₊)).le
    calc x⁻¹ * ((⌈x⌉₊ - 1 : ℕ) : ℝ) ≤ x⁻¹ * x :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hx_pos.le)
      _ = 1 := inv_mul_cancel₀ hx_pos.ne'
  have havg : ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun x : ℝ ↦ avgMultipleSum a x d) atTop
        (𝓝 (if 2 ∣ d then (1 : ℂ) else 0)) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    by_cases h2 : 2 ∣ d
    · rw [ite_eq_left h2]
      have hev : (fun x : ℝ ↦ avgMultipleSum a x d) =
          fun x : ℝ ↦ ((d : ℂ) / (x : ℂ)) * ((⌈x / (d : ℝ)⌉₊ - 1 : ℕ) : ℂ) := by
        funext x
        rw [avgMultipleSum_def]
        congr 1
        have h1 : ∀ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, a (d * m) x = 1 := by
          intro m _
          obtain ⟨k, rfl⟩ := h2
          dsimp only [a]
          rw [mul_assoc, pow_mul, neg_one_sq, one_pow]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [hev]
      have hreal : Tendsto (fun x : ℝ ↦ (d : ℝ) / x * ((⌈x / (d : ℝ)⌉₊ - 1 : ℕ) : ℝ))
          atTop (𝓝 1) := by
        have hceil : Tendsto (fun y : ℝ ↦ ((⌈y⌉₊ - 1 : ℕ) : ℝ) / y) atTop (𝓝 1) := by
          have hlo : Tendsto (fun y : ℝ ↦ 1 - 1 / y) atTop (𝓝 (1 - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
          rw [sub_zero] at hlo
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
            have hy_pos : 0 < y := by linarith
            have h1 : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hy_pos
            have hge : y - 1 ≤ ((⌈y⌉₊ - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub h1, Nat.cast_one]
              linarith [Nat.le_ceil y]
            rw [show 1 - 1 / y = (y - 1) / y by field_simp [hy_pos.ne']]
            exact div_le_div_of_nonneg_right hge hy_pos.le
          · filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
            have hy_pos : 0 < y := by linarith
            have h1 : 1 ≤ ⌈y⌉₊ := Nat.ceil_pos.mpr hy_pos
            exact (div_le_one hy_pos).mpr (Nat.lt_ceil.mp (by omega : ⌈y⌉₊ - 1 < ⌈y⌉₊)).le
        have hcomp := hceil.comp (Tendsto.atTop_div_const hd_pos tendsto_id)
        refine hcomp.congr' ((eventually_ge_atTop (d : ℝ)).mono fun x hx ↦ ?_)
        have hx_pos : 0 < x := lt_of_lt_of_le hd_pos hx
        dsimp only [Function.comp_def, id_eq]
        field_simp [hx_pos.ne', hd_pos.ne']
      have hc : Tendsto (fun x : ℝ ↦
          (((d : ℝ) / x * ((⌈x / (d : ℝ)⌉₊ - 1 : ℕ) : ℝ) : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      refine hc.congr fun x ↦ ?_
      push_cast
      rfl
    · rw [ite_eq_right h2]
      have hodd : Odd d := Nat.not_even_iff_odd.mp (fun h ↦ h2 (even_iff_two_dvd.mp h))
      have hbound : ∀ x : ℝ, 0 < x → ‖avgMultipleSum a x d‖ ≤ (d : ℝ) / x := by
        intro x hx
        rw [avgMultipleSum_def, norm_mul, norm_div, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg hx.le]
        have hsum_congr : ∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, a (d * m) x =
            ∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, (-1 : ℂ) ^ m := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [a]
          rw [pow_mul, hodd.neg_one_pow]
        rw [hsum_congr]
        calc (d : ℝ) / x * ‖∑ m ∈ Finset.Ico 1 ⌈x / (d : ℝ)⌉₊, (-1 : ℂ) ^ m‖
            ≤ (d : ℝ) / x * 1 :=
              mul_le_mul_of_nonneg_left (sum_Ico_neg_one_pow_norm_le_one 1 _) (by positivity)
          _ = (d : ℝ) / x := mul_one _
      have hlim : Tendsto (fun x : ℝ ↦ (d : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact hbound x hx
  have hL : ∀ z : ℝ, Tendsto (fun x : ℝ ↦ (x : ℂ)⁻¹ * ∑ n ∈ Finset.Ico 1 ⌈x⌉₊,
      a n x * (liouvillePartialSum n z : ℂ)) atTop (𝓝 (L z)) := by
    intro z
    have hsum_lim :
        Tendsto (fun x : ℝ ↦ ∑ d ∈ Finset.Ico 1 ⌈z⌉₊,
            ((ArithmeticFunction.liouville d : ℂ) / (d : ℂ)) * avgMultipleSum a x d)
          atTop (𝓝 (L z)) := by
      dsimp only [L]
      refine tendsto_finsetSum _ fun d hd ↦ ?_
      exact tendsto_const_nhds.mul (havg d (Finset.mem_Ico.mp hd).1)
    exact hsum_lim.congr fun x ↦ (inv_mul_sum_Ico_mul_liouvillePartialSum_eq a x z).symm
  have hg2 : Tendsto (fun x : ℝ ↦ moebiusAvgSum a x 2) atTop (𝓝 (1 : ℂ)) := by
    have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
    have hrew : (fun x : ℝ ↦ moebiusAvgSum a x 2) =
        fun x : ℝ ↦ -(avgMultipleSum a x 1) + avgMultipleSum a x 2 := by
      funext x
      rw [moebiusAvgSum_def, hdiv, Finset.sum_pair (by decide)]
      have hmu2 : (μ (2 / 1) : ℂ) = -1 := by
        rw [show 2 / 1 = 2 by omega, ArithmeticFunction.moebius_apply_prime Nat.prime_two]
        norm_num
      have hmu1 : (μ (2 / 2) : ℂ) = 1 := by
        rw [show 2 / 2 = 1 by omega, ArithmeticFunction.moebius_apply_one]
        norm_num
      rw [hmu2, hmu1]
      ring
    rw [hrew]
    have h1 := havg 1 le_rfl
    have h2 := havg 2 (by omega)
    simp only [show ¬ 2 ∣ 1 by omega, ↓reduceIte, show 2 ∣ 2 by omega] at h1 h2
    simpa using h1.neg.add h2
  exact ⟨hsup, hL, hg2, tendsto_limit_liouvillePartialSum_atTop_zero hsup hL⟩

end Papers.arxiv_2211_13215
