module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Hyekyung Kim (Hye Kyung Kim),
   and Taekyun Kim, "Some identities on generalized harmonic numbers and generalized harmonic
   functions", arXiv:2212.14850 (v1), https://arxiv.org/abs/2212.14850.
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Papers.arxiv_2212_14850.BetaDerivatives
public import Papers.arxiv_2212_14850.Preliminaries

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# General-Order Generalized Harmonic Identities ($r \ge 0$)

This module establishes the general-order ($r \ge 0$) alternating binomial sum formula via the
general Leibniz rule on $H_n(x, 1) F_n(x)$, its binomial inversion and Hurwitz/Riemann zeta series
evaluations, and the $(r + 2)!$ series evaluation over log-power beta integrals in Section 2 of
Dae San Kim, Hyekyung Kim, and Taekyun Kim, *Some identities on generalized harmonic numbers and
generalized harmonic functions*, `arXiv:2212.14850v1` (`main.tex`).

## Main declarations

- `Papers.arxiv_2212_14850.iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_sum_zpow`,
  `Papers.arxiv_2212_14850.iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_leibniz`: evaluation of
  $\frac{d^r}{dx^r}(H_n(x, 1) F_n(x))$ as an alternating binomial sum and via Leibniz's rule.
- `Papers.arxiv_2212_14850.alternating_sum_inv_pow_add_two_eq_sum_integral`,
  `Papers.arxiv_2212_14850.alternating_sum_inv_pow_add_two_zero_x_eq_sum_integral`:
  general-order alternating binomial identity (`\eqref{30}` and Theorem 2.6(1)) and its
  specialization at $x = 0$.
- `Papers.arxiv_2212_14850.alternating_sum_leibniz_beta_eq_inv_pow`,
  `Papers.arxiv_2212_14850.hasSum_alternating_leibniz_beta`,
  `Papers.arxiv_2212_14850.tsum_alternating_leibniz_beta_eq_hurwitzZetaReal`,
  `Papers.arxiv_2212_14850.tsum_alternating_leibniz_beta_zero_x_eq_riemannZeta`: binomial
  inversion and Hurwitz/Riemann zeta series (`\eqref{31}` and Theorem 2.6(2)).
- `Papers.arxiv_2212_14850.summable_pnat_one_div_mul_genHarmonic_mul_integral_log_pow`,
  `Papers.arxiv_2212_14850.tsum_pnat_leibniz_beta_eq_add_two`,
  `Papers.arxiv_2212_14850.sum_leibniz_beta_tsum_pnat_eq_factorial`: absolute convergence of each
  term series and the $(r + 2)!$ evaluation (`\eqref{32}` and Theorem 2.6(3)).

## Source correspondence

- `main.tex`, Section 2:
  - Lines 338–343: `Papers.arxiv_2212_14850.iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_sum_zpow`,
    `Papers.arxiv_2212_14850.iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_leibniz`.
  - `\eqref{30}` and Theorem 2.6(1) (lines 345–348, 368–369):
    `Papers.arxiv_2212_14850.alternating_sum_inv_pow_add_two_eq_sum_integral`,
    `Papers.arxiv_2212_14850.alternating_sum_inv_pow_add_two_zero_x_eq_sum_integral`.
  - `\eqref{31}`, lines 354–358, and Theorem 2.6(2) (lines 350–358, 370–371):
    `Papers.arxiv_2212_14850.alternating_sum_leibniz_beta_eq_inv_pow`,
    `Papers.arxiv_2212_14850.hasSum_alternating_leibniz_beta`,
    `Papers.arxiv_2212_14850.tsum_alternating_leibniz_beta_eq_hurwitzZetaReal`,
    `Papers.arxiv_2212_14850.hasSum_alternating_leibniz_beta_zero_x`,
    `Papers.arxiv_2212_14850.tsum_alternating_leibniz_beta_zero_x_eq_riemannZeta`.
  - `\eqref{32}` and Theorem 2.6(3) (lines 359–363, 374–376):
    `Papers.arxiv_2212_14850.summable_pnat_one_div_mul_genHarmonic_mul_integral_log_pow`,
    `Papers.arxiv_2212_14850.tsum_pnat_leibniz_beta_eq_add_two`,
    `Papers.arxiv_2212_14850.sum_leibniz_beta_tsum_pnat_eq_factorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14850

open scoped Nat Topology

/-! ### Leibniz Expansion of $\frac{d^r}{dx^r}(H_n(x, 1) F_n(x))$ and `\eqref{30}` -/

/-- For $n, r \in \mathbb{N}$ and $x > -1$, the $r$-th derivative of $t \mapsto H_n(t, 1) F_n(t)$
equals $(r + 1)! \sum_{k=0}^n \binom{n}{k} (-1)^{k - r} \frac{1}{(k + x + 1)^{r + 2}}$. -/
theorem iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_sum_zpow (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv r (fun t ↦ genHarmonicFun n t 1 * betaSeq n t) x =
      ((r + 1)! : ℝ) * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ ((k : ℤ) - (r : ℤ)) / ((k : ℝ) + x + 1) ^ (r + 2) := by
  have hEv : (fun t ↦ genHarmonicFun n t 1 * betaSeq n t) =ᶠ[𝓝 x]
      fun t ↦ -deriv (betaSeq n) t := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [deriv_betaSeq n ht]
    ring
  rw [hEv.iteratedDeriv_eq r]
  change iteratedDeriv r (-deriv (betaSeq n)) x = _
  rw [iteratedDeriv_neg, ← iteratedDeriv_succ',
    iteratedDeriv_betaSeq_eq_sum_zpow n (r + 1) hx, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow : -(-1 : ℝ) ^ ((k : ℤ) - ((r + 1 : ℕ) : ℤ)) =
      (-1 : ℝ) ^ ((k : ℤ) - (r : ℤ)) := by
    have hexp : (k : ℤ) - (r : ℤ) = ((k : ℤ) - ((r + 1 : ℕ) : ℤ)) + 1 := by omega
    rw [hexp, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    ring
  rw [← neg_div, ← mul_neg, hpow, add_comm x (k : ℝ)]

/-- General Leibniz expansion of $\frac{d^r}{dx^r}(H_n(x, 1) F_n(x))$ for $n, r \in \mathbb{N}$
and $x > -1$. -/
theorem iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_leibniz (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    iteratedDeriv r (fun t ↦ genHarmonicFun n t 1 * betaSeq n t) x =
      ∑ l ∈ Finset.range (r + 1),
        (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l * genHarmonicFun n x (l + 1) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ (r - l) * t ^ x := by
  have hleib := iteratedDeriv_mul (n := r) (x := x)
    (contDiffAt_genHarmonicFun n hx 1) (contDiffAt_betaSeq n hx)
  change iteratedDeriv r ((fun t ↦ genHarmonicFun n t 1) * betaSeq n) x = _
  rw [hleib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [iteratedDeriv_genHarmonicFun_one l n hx, iteratedDeriv_betaSeq_eq_integral n (r - l) hx]
  ring

/-- General-order alternating binomial sum identity for $n, r \in \mathbb{N}$ and $x > -1$:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + x + 1)^{r + 2}} =
\frac{(-1)^r}{(r + 1)!} \sum_{l=0}^r \binom{r}{l} l! (-1)^l H_n(x, l + 1)
\int_0^1 (1 - t)^n (\log t)^{r - l} t^x \, dt$. -/
theorem alternating_sum_inv_pow_add_two_eq_sum_integral (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + x + 1) ^ (r + 2)) =
      ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
        ∑ l ∈ Finset.range (r + 1),
          (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l * genHarmonicFun n x (l + 1) *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ (r - l) * t ^ x := by
  have h1 := iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_sum_zpow n r hx
  have h2 := iteratedDeriv_genHarmonicFun_mul_betaSeq_eq_leibniz n r hx
  rw [h1] at h2
  have hr1 : ((r + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hscaled := congrArg (((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) * ·) h2
  rw [← hscaled, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hz : (-1 : ℝ) ^ ((k : ℤ) - (r : ℤ)) = (-1 : ℝ) ^ k * (-1 : ℝ) ^ r := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_natCast, div_eq_mul_inv,
      ← inv_pow, inv_neg, inv_one]
  rw [hz]
  calc
    (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + x + 1) ^ (r + 2) =
        (n.choose k : ℝ) * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) /
          ((k : ℝ) + x + 1) ^ (r + 2) := by rw [hsign, mul_one]
    _ = (-1 : ℝ) ^ r / ((r + 1)! : ℝ) *
          (((r + 1)! : ℝ) * ((n.choose k : ℝ) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ r) /
            ((k : ℝ) + x + 1) ^ (r + 2))) := by
          field_simp [hr1]

/-- Specialization at $x = 0$ of the general-order alternating binomial sum identity:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{(k + 1)^{r + 2}} =
\frac{(-1)^r}{(r + 1)!} \sum_{l=0}^r \binom{r}{l} l! (-1)^l H_{n+1}^{(l+1)}
\int_0^1 (1 - t)^n (\log t)^{r - l} \, dt$. -/
theorem alternating_sum_inv_pow_add_two_zero_x_eq_sum_integral (n r : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ (r + 2)) =
      ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
        ∑ l ∈ Finset.range (r + 1),
          (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l *
            Harmonic.genHarmonic (n + 1) ((l + 1 : ℕ) : ℝ) *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ (r - l) := by
  have h := alternating_sum_inv_pow_add_two_eq_sum_integral n r (by norm_num : (-1 : ℝ) < 0)
  simpa only [add_zero, Real.rpow_zero, mul_one, genHarmonicFun_zero_x] using h

/-! ### Binomial Inversion and Hurwitz / Riemann Zeta Identities (`\eqref{31}`) -/

/-- General-order binomial inversion identity for $n, r \in \mathbb{N}$ and $x > -1$:
$\frac{(-1)^r}{(r + 1)!} \sum_{k=0}^n \binom{n}{k} (-1)^k \sum_{l=0}^r \binom{r}{l} l! (-1)^l
H_k(x, l + 1) \int_0^1 (1 - t)^k (\log t)^{r - l} t^x \, dt = \frac{1}{(n + x + 1)^{r + 2}}$. -/
theorem alternating_sum_leibniz_beta_eq_inv_pow (n r : ℕ) {x : ℝ} (hx : -1 < x) :
    ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k *
            (∑ l ∈ Finset.range (r + 1),
              (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l * genHarmonicFun k x (l + 1) *
                ∫ t in (0 : ℝ)..1, (1 - t) ^ k * Real.log t ^ (r - l) * t ^ x) =
      1 / ((n : ℝ) + x + 1) ^ (r + 2) := by
  have hinv : 1 / ((n : ℝ) + x + 1) ^ (r + 2) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k *
          (∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * (-1 : ℝ) ^ j * (1 / ((j : ℝ) + x + 1) ^ (r + 2))) :=
    binomial_inversion_of_eq (a := fun j ↦ 1 / ((j : ℝ) + x + 1) ^ (r + 2))
      (b := fun k ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ j * (1 / ((j : ℝ) + x + 1) ^ (r + 2))) fun k _ ↦ rfl
  rw [hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := alternating_sum_inv_pow_add_two_eq_sum_integral k r hx
  have hsum_eq : (∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1 : ℝ) ^ j * (1 / ((j : ℝ) + x + 1) ^ (r + 2))) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ j / ((j : ℝ) + x + 1) ^ (r + 2) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq, hk]
  ring

/-- Convergence of the general-order alternating Hurwitz zeta series for $r \in \mathbb{N}$ and
$x > -1$. -/
theorem hasSum_alternating_leibniz_beta (r : ℕ) {x : ℝ} (hx : -1 < x) :
    HasSum (fun n : ℕ ↦
        ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (-1 : ℝ) ^ k *
              (∑ l ∈ Finset.range (r + 1),
                (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l * genHarmonicFun k x (l + 1) *
                  ∫ t in (0 : ℝ)..1, (1 - t) ^ k * Real.log t ^ (r - l) * t ^ x))
      (hurwitzZetaReal (x + 1) (r + 2)) := by
  refine (hasSum_hurwitzZetaReal (by linarith : 0 < x + 1) (by omega : 2 ≤ r + 2)).congr_fun
    fun n ↦ ?_
  rw [alternating_sum_leibniz_beta_eq_inv_pow n r hx]
  congr 2
  ring

/-- General-order alternating Hurwitz zeta series identity: for $r \in \mathbb{N}$
and $x > -1$,
$\frac{(-1)^r}{(r + 1)!} \sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\sum_{l=0}^r \binom{r}{l} l! (-1)^l H_k(x, l + 1)
\int_0^1 (1 - t)^k (\log t)^{r - l} t^x \, dt = \zeta(x + 1, r + 2)$. -/
theorem tsum_alternating_leibniz_beta_eq_hurwitzZetaReal (r : ℕ) {x : ℝ} (hx : -1 < x) :
    ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
        ∑' n : ℕ,
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (-1 : ℝ) ^ k *
              (∑ l ∈ Finset.range (r + 1),
                (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l * genHarmonicFun k x (l + 1) *
                  ∫ t in (0 : ℝ)..1, (1 - t) ^ k * Real.log t ^ (r - l) * t ^ x) =
      hurwitzZetaReal (x + 1) (r + 2) := by
  rw [← tsum_mul_left]
  exact (hasSum_alternating_leibniz_beta r hx).tsum_eq

/-- Convergence at $x = 0$ of the general-order alternating Riemann zeta series. -/
theorem hasSum_alternating_leibniz_beta_zero_x (r : ℕ) :
    HasSum (fun n : ℕ ↦
        ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (-1 : ℝ) ^ k *
              (∑ l ∈ Finset.range (r + 1),
                (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l *
                  Harmonic.genHarmonic (k + 1) ((l + 1 : ℕ) : ℝ) *
                  ∫ t in (0 : ℝ)..1, (1 - t) ^ k * Real.log t ^ (r - l)))
      (riemannZeta ((r + 2 : ℕ) : ℂ)).re := by
  have h := hasSum_alternating_leibniz_beta r (by norm_num : (-1 : ℝ) < 0)
  rw [zero_add, hurwitzZetaReal_one_eq_re_riemannZeta (by omega : 2 ≤ r + 2)] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [genHarmonicFun_zero_x, Real.rpow_zero, mul_one]

/-- Evaluation at $x = 0$ of the general-order alternating Riemann zeta series:
$\frac{(-1)^r}{(r + 1)!} \sum_{n=0}^\infty \sum_{k=0}^n \binom{n}{k} (-1)^k
\sum_{l=0}^r \binom{r}{l} l! (-1)^l H_{k+1}^{(l+1)}
\int_0^1 (1 - t)^k (\log t)^{r - l} \, dt = \mathrm{Re}\,\zeta(r + 2)$. -/
theorem tsum_alternating_leibniz_beta_zero_x_eq_riemannZeta (r : ℕ) :
    ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
        ∑' n : ℕ,
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * (-1 : ℝ) ^ k *
              (∑ l ∈ Finset.range (r + 1),
                (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l *
                  Harmonic.genHarmonic (k + 1) ((l + 1 : ℕ) : ℝ) *
                  ∫ t in (0 : ℝ)..1, (1 - t) ^ k * Real.log t ^ (r - l)) =
      (riemannZeta ((r + 2 : ℕ) : ℂ)).re := by
  rw [← tsum_mul_left]
  exact (hasSum_alternating_leibniz_beta_zero_x r).tsum_eq

/-! ### Term-by-Term Convergence and $(r + 2)!$ Series Evaluation (`\eqref{32}`) -/

private lemma integral_one_sub_pow_mul_rpow_neg_quarter_le (n : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, (1 - t) ^ n * t ^ (-(1 / 4 : ℝ))) ≤
      2 / Real.sqrt (n : ℝ) := by
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ n * t ^ (-(1 / 4 : ℝ)))
      MeasureTheory.volume 0 1 := by
    have hlog0 := intervalIntegrable_log_pow_mul_rpow 0
      (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ n) (Set.uIcc 0 1) := by fun_prop
    simpa only [pow_zero, one_mul] using hlog0.continuousOn_mul hcont
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ (1 / (2 * Real.sqrt (n : ℝ))) * t ^ (-(3 / 4 : ℝ)))
      MeasureTheory.volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))).const_mul _
  have hle_ae : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (1 - t) ^ n * t ^ (-(1 / 4 : ℝ)) ≤ (1 / (2 * Real.sqrt (n : ℝ))) * t ^ (-(3 / 4 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hbern : 1 + (n : ℝ) * t ≤ (1 + t) ^ n :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) n
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hprod_le : (1 - t) ^ n * (1 + (n : ℝ) * t) ≤ 1 := by
      calc
        (1 - t) ^ n * (1 + (n : ℝ) * t) ≤ (1 - t) ^ n * (1 + t) ^ n :=
          mul_le_mul_of_nonneg_left hbern (pow_nonneg h1t_nonneg n)
        _ = (1 - t ^ 2) ^ n := by rw [← mul_pow]; ring_nf
        _ ≤ 1 ^ n := pow_le_pow_left₀ (by nlinarith) (by nlinarith [sq_nonneg t]) n
        _ = 1 := one_pow n
    have ham : 2 * Real.sqrt ((n : ℝ) * t) ≤ 1 + (n : ℝ) * t := by
      have hsq : 0 ≤ (1 - Real.sqrt ((n : ℝ) * t)) ^ 2 := sq_nonneg _
      have hrt : Real.sqrt ((n : ℝ) * t) ^ 2 = (n : ℝ) * t := Real.sq_sqrt (by positivity)
      nlinarith
    have hsqrt_pos : 0 < 2 * Real.sqrt ((n : ℝ) * t) := by positivity
    have h1t_bound : (1 - t) ^ n ≤ 1 / (2 * Real.sqrt ((n : ℝ) * t)) := by
      rw [le_div_iff₀ hsqrt_pos]
      exact (mul_le_mul_of_nonneg_left ham (pow_nonneg h1t_nonneg n)).trans hprod_le
    have hsqrt_mul : Real.sqrt ((n : ℝ) * t) = Real.sqrt (n : ℝ) * t ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hn_pos.le, Real.sqrt_eq_rpow t]
    have hpow_eq : t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ)) = t ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add ht0]
      norm_num
    calc
      (1 - t) ^ n * t ^ (-(1 / 4 : ℝ)) ≤
          (1 / (2 * Real.sqrt ((n : ℝ) * t))) * t ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right h1t_bound (Real.rpow_nonneg ht0.le _)
      _ = (1 / (2 * Real.sqrt (n : ℝ))) * (t ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 4 : ℝ))) := by
        rw [hsqrt_mul, Real.rpow_neg ht0.le (1 / 2 : ℝ)]
        ring
      _ = (1 / (2 * Real.sqrt (n : ℝ))) * t ^ (-(3 / 4 : ℝ)) := by rw [hpow_eq]
  have hint_le : (∫ t in (0 : ℝ)..1, (1 - t) ^ n * t ^ (-(1 / 4 : ℝ))) ≤
      ∫ t in (0 : ℝ)..1, (1 / (2 * Real.sqrt (n : ℝ))) * t ^ (-(3 / 4 : ℝ)) :=
    intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs
      fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero, mul_zero]
        · exact hle_ae t ⟨ht0, ht.2⟩
  have heval : (∫ t in (0 : ℝ)..1, (1 / (2 * Real.sqrt (n : ℝ))) * t ^ (-(3 / 4 : ℝ))) =
      2 / Real.sqrt (n : ℝ) := by
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4 : ℝ))),
      Real.one_rpow, Real.zero_rpow (by norm_num)]
    norm_num
    ring
  exact hint_le.trans_eq heval

private lemma abs_integral_one_sub_pow_mul_log_pow_le (m n : ℕ) (hn : 1 ≤ n) :
    |∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ m| ≤
      (4 * ((m : ℝ) + 1)) ^ m * (2 / Real.sqrt (n : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((m : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  have hm_eps_le : (m : ℝ) * ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ n * Real.log t ^ m‖ ≤ ε⁻¹ ^ m * ((1 - t) ^ n * t ^ (-(1 / 4 : ℝ))) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hlog_neg : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
    have hlog_bound : |Real.log t| ≤ t ^ (-ε) / ε := by
      rw [abs_of_nonpos hlog_neg]
      have hneg := neg_le_neg (Real.neg_rpow_div_le_log ht0.le hε_pos)
      rwa [neg_div, neg_neg] at hneg
    have hpow_bound : |Real.log t| ^ m ≤ ε⁻¹ ^ m * t ^ (-(m : ℝ) * ε) := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hlog_bound m
      have htrpow : (t ^ (-ε)) ^ m = t ^ (-(m : ℝ) * ε) := by
        rw [← Real.rpow_natCast (t ^ (-ε)) m, ← Real.rpow_mul ht0.le]
        ring_nf
      rw [div_pow, htrpow] at h1
      calc
        |Real.log t| ^ m ≤ t ^ (-(m : ℝ) * ε) / ε ^ m := h1
        _ = ε⁻¹ ^ m * t ^ (-(m : ℝ) * ε) := by rw [div_eq_mul_inv, inv_pow, mul_comm]
    have hrpow_le : t ^ (-(m : ℝ) * ε) ≤ t ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr ht1), abs_pow]
    calc
      (1 - t) ^ n * |Real.log t| ^ m ≤
          (1 - t) ^ n * (ε⁻¹ ^ m * t ^ (-(m : ℝ) * ε)) :=
        mul_le_mul_of_nonneg_left hpow_bound (pow_nonneg (sub_nonneg.mpr ht1) n)
      _ ≤ (1 - t) ^ n * (ε⁻¹ ^ m * t ^ (-(1 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
          (pow_nonneg (sub_nonneg.mpr ht1) n)
      _ = ε⁻¹ ^ m * ((1 - t) ^ n * t ^ (-(1 / 4 : ℝ))) := by ring
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ ε⁻¹ ^ m * ((1 - t) ^ n * t ^ (-(1 / 4 : ℝ))))
      MeasureTheory.volume 0 1 := by
    refine ((intervalIntegrable_log_pow_mul_rpow 0
      (by norm_num : (-1 : ℝ) < -(1 / 4 : ℝ))).continuousOn_mul
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ n) (Set.uIcc 0 1))).congr
      (fun t _ ↦ by simp only [pow_zero, one_mul]) |>.const_mul (ε⁻¹ ^ m)
  have hnorm_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ n * Real.log t ^ m‖ ≤
      ∫ t in (0 : ℝ)..1, ε⁻¹ ^ m * ((1 - t) ^ n * t ^ (-(1 / 4 : ℝ))) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ hbound t ht) hint_rhs
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hnorm_le
  have hε_inv : ε⁻¹ = 4 * ((m : ℝ) + 1) := by simp [ε]
  rw [hε_inv] at hnorm_le
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left
    (integral_one_sub_pow_mul_rpow_neg_quarter_le n hn) (by positivity))

/-- Absolute convergence of each $l$-indexed log-power harmonic series:
for every $l, m \in \mathbb{N}$, the series
$\sum_{n=1}^\infty \frac{1}{n} H_{n+1}^{(l+1)} \int_0^1 (1 - t)^n (\log t)^m \, dt$
is summable. -/
theorem summable_pnat_one_div_mul_genHarmonic_mul_integral_log_pow (l m : ℕ) :
    Summable (fun n : ℕ+ ↦
      (1 / (n : ℝ)) * Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (n : ℕ) * Real.log t ^ m) := by
  let C : ℝ := 20 * (4 * ((m : ℝ) + 1)) ^ m
  have hp : Summable fun n : ℕ+ ↦ C * (1 / (n : ℝ) ^ (5 / 4 : ℝ)) := by
    have hnat : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (5 / 4 : ℝ) :=
      Real.summable_one_div_nat_rpow.mpr (by norm_num)
    exact (hnat.comp_injective PNat.coe_injective).mul_left C
  refine Summable.of_norm_bounded hp fun n ↦ ?_
  have hn1 : 1 ≤ (n : ℕ) := n.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hgh_le : Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) ≤
      10 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) ≤
        Harmonic.genHarmonic ((n : ℕ) + 1) 1 :=
      Harmonic.genHarmonic_anti_right _ (by exact_mod_cast Nat.succ_pos l)
    have h2 : Harmonic.genHarmonic ((n : ℕ) + 1) 1 ≤ 1 + Real.log (((n : ℕ) + 1 : ℕ) : ℝ) :=
      Harmonic.genHarmonic_one_le_one_add_log (Nat.succ_pos _)
    have hlog : Real.log (((n : ℕ) + 1 : ℕ) : ℝ) ≤
        (((n : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
      Real.log_le_rpow_div (by positivity) (by norm_num)
    have h1_le : (1 : ℝ) ≤ (((n : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast Nat.succ_pos (n : ℕ)) (by norm_num)
    have hadd_le : (((n : ℕ) + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      push_cast
      linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn1]
    have hrpow_add : (((n : ℕ) + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h3 := Real.rpow_le_rpow (by positivity) hadd_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow zero_le_two hn_pos.le] at h3
      have h2q : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
        Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
      nlinarith [Real.rpow_nonneg hn_pos.le (1 / 4 : ℝ)]
    linarith
  have hint_abs := abs_integral_one_sub_pow_mul_log_pow_le m (n : ℕ) hn1
  have hnorm : ‖(1 / (n : ℝ)) * Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) *
      ∫ t in (0 : ℝ)..1, (1 - t) ^ (n : ℕ) * Real.log t ^ m‖ ≤
      (1 / (n : ℝ)) * (10 * (n : ℝ) ^ (1 / 4 : ℝ)) *
        ((4 * ((m : ℝ) + 1)) ^ m * (2 / Real.sqrt (n : ℝ))) := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)),
      abs_of_nonneg (Harmonic.genHarmonic_nonneg _ _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgh_le (by positivity)) hint_abs
      (abs_nonneg _) (by positivity)
  refine hnorm.trans_eq ?_
  have hrpow_eq : (n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
      1 / (n : ℝ) ^ (5 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, div_eq_div_iff (by positivity) (by positivity), one_mul]
    calc
      (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (5 / 4 : ℝ) =
          (n : ℝ) ^ ((1 / 4 : ℝ) + 5 / 4) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hn_pos _ _
      _ = (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
  dsimp only [C]
  calc
    (1 / (n : ℝ)) * (10 * (n : ℝ) ^ (1 / 4 : ℝ)) *
        ((4 * ((m : ℝ) + 1)) ^ m * (2 / Real.sqrt (n : ℝ))) =
        20 * (4 * ((m : ℝ) + 1)) ^ m * ((n : ℝ) ^ (1 / 4 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          ring
    _ = 20 * (4 * ((m : ℝ) + 1)) ^ m * (1 / (n : ℝ) ^ (5 / 4 : ℝ)) := by rw [hrpow_eq]

/-- General-order $(r + 2)$ series identity: for every $r \in \mathbb{N}$,
$\frac{(-1)^r}{(r + 1)!} \sum_{l=0}^r \binom{r}{l} l! (-1)^l
\sum_{n=1}^\infty \frac{1}{n} H_{n+1}^{(l+1)} \int_0^1 (1 - t)^n (\log t)^{r - l} \, dt =
r + 2$. -/
theorem tsum_pnat_leibniz_beta_eq_add_two (r : ℕ) :
    ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
        ∑ l ∈ Finset.range (r + 1),
          (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l *
            ∑' n : ℕ+, (1 / (n : ℝ)) * Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) *
              ∫ t in (0 : ℝ)..1, (1 - t) ^ (n : ℕ) * Real.log t ^ (r - l) =
      (r : ℝ) + 2 := by
  have hbase := tsum_pnat_one_div_mul_alternating_sum_pow (r + 2)
  have hterm : (∑' n : ℕ+, 1 / (n : ℝ) *
      ∑ k ∈ Finset.range ((n : ℕ) + 1),
        ((n : ℕ).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ (r + 2)) =
      ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
        ∑ l ∈ Finset.range (r + 1),
          (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l *
            ∑' n : ℕ+, (1 / (n : ℝ)) * Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) *
              ∫ t in (0 : ℝ)..1, (1 - t) ^ (n : ℕ) * Real.log t ^ (r - l) := by
    have hpt : (fun n : ℕ+ ↦ 1 / (n : ℝ) *
        ∑ k ∈ Finset.range ((n : ℕ) + 1),
          ((n : ℕ).choose k : ℝ) * (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ (r + 2)) =
        fun n : ℕ+ ↦ ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
          ∑ l ∈ Finset.range (r + 1),
            ((r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l) *
              ((1 / (n : ℝ)) * Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) *
                ∫ t in (0 : ℝ)..1, (1 - t) ^ (n : ℕ) * Real.log t ^ (r - l)) := by
      ext n
      rw [alternating_sum_inv_pow_add_two_zero_x_eq_sum_integral (n : ℕ) r,
        mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hpt, tsum_mul_left, Summable.tsum_finsetSum]
    · congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [tsum_mul_left]
    · intro l _
      exact (summable_pnat_one_div_mul_genHarmonic_mul_integral_log_pow l (r - l)).mul_left _
  rw [← hterm, hbase]
  push_cast
  ring

/-- General-order $(r + 2)!$ series evaluation: for every $r \in \mathbb{N}$,
$\sum_{l=0}^r \binom{r}{l} l! (-1)^l \sum_{n=1}^\infty \frac{1}{n} H_{n+1}^{(l+1)}
\int_0^1 (1 - t)^n (\log t)^{r - l} \, dt = (-1)^r (r + 2)!$. -/
theorem sum_leibniz_beta_tsum_pnat_eq_factorial (r : ℕ) :
    (∑ l ∈ Finset.range (r + 1),
        (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l *
          ∑' n : ℕ+, (1 / (n : ℝ)) * Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (n : ℕ) * Real.log t ^ (r - l)) =
      (-1 : ℝ) ^ r * ((r + 2)! : ℝ) := by
  have h := tsum_pnat_leibniz_beta_eq_add_two r
  have hr1 : ((r + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hmul := congrArg (((-1 : ℝ) ^ r * ((r + 1)! : ℝ)) * ·) h
  calc
    (∑ l ∈ Finset.range (r + 1),
        (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l *
          ∑' n : ℕ+, (1 / (n : ℝ)) * Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) *
            ∫ t in (0 : ℝ)..1, (1 - t) ^ (n : ℕ) * Real.log t ^ (r - l)) =
        ((-1 : ℝ) ^ r * ((r + 1)! : ℝ)) * (((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) *
          ∑ l ∈ Finset.range (r + 1),
            (r.choose l : ℝ) * (l ! : ℝ) * (-1 : ℝ) ^ l *
              ∑' n : ℕ+, (1 / (n : ℝ)) * Harmonic.genHarmonic ((n : ℕ) + 1) ((l + 1 : ℕ) : ℝ) *
                ∫ t in (0 : ℝ)..1, (1 - t) ^ (n : ℕ) * Real.log t ^ (r - l)) := by
          rw [← mul_assoc]
          have hcoeff : ((-1 : ℝ) ^ r * ((r + 1)! : ℝ)) * ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) = 1 := by
            calc
              ((-1 : ℝ) ^ r * ((r + 1)! : ℝ)) * ((-1 : ℝ) ^ r / ((r + 1)! : ℝ)) =
                  ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * (((r + 1)! : ℝ) / ((r + 1)! : ℝ)) := by ring
              _ = 1 := by rw [hsign, div_self hr1, mul_one]
          rw [hcoeff, one_mul]
    _ = ((-1 : ℝ) ^ r * ((r + 1)! : ℝ)) * ((r : ℝ) + 2) := hmul
    _ = (-1 : ℝ) ^ r * ((r + 2)! : ℝ) := by
          rw [Nat.factorial_succ (r + 1), Nat.cast_mul]
          push_cast
          ring

end Papers.arxiv_2212_14850
