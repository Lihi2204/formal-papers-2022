module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Moshaiov, "An elementary proof of the
   rationality of $\zeta(2n)/\pi^{2n}$", arXiv:2203.13930 (v2),
   https://arxiv.org/abs/2203.13930v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2203_13930.PolynomialAsymptotics

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Euler's Formula and Rationality for Even Riemann Zeta Values

This module completes Tom Moshaiov's elementary proof (`arXiv:2203.13930v2`) of Euler's formula
for $\zeta(2k)$ and the rationality of $\zeta(2k) / \pi^{2k}$:

* From $0 < \sin x < x < \tan x$ on $(0, \pi / 2)$, summing over $x_\ell = \frac{2\ell - 1}{4n}\pi$
  gives the finite-sum sandwich
  $$P_k(n) < \left(\frac{4n}{\pi}\right)^{2k} \sum_{\ell=1}^n (2\ell - 1)^{-2k} < Q_k(n);$$
* Dividing by $n^{2k}$ and applying the squeeze theorem with $P_k(n)/n^{2k} \to a_k$ and
  $Q_k(n)/n^{2k} \to a_k$ yields
  $$\sum_{\ell=1}^\infty (2\ell - 1)^{-2k} = \frac{\pi^{2k}}{4^{2k}} a_k;$$
* Splitting $\zeta(2k) = \sum_{n=1}^\infty n^{-2k}$ into even and odd terms gives
  $\sum_{\ell=1}^\infty (2\ell - 1)^{-2k} = (1 - 2^{-2k})\zeta(2k)$, concluding Theorem (iii):
  $$\zeta(2k) = \frac{\pi^{2k}}{4^{2k} - 4^k} a_k;$$
* Consequently $\zeta(2k) / \pi^{2k} = a_k / (4^{2k} - 4^k) \in \mathbb{Q}$ for all $k \ge 1$,
  and $\zeta(2k)$ satisfies the explicit recursive formula stated in the introduction.

## Main declarations

* `Papers.arxiv_2203_13930.cot_pow_lt_inv_pow_lt_sin_inv_pow`: elementary trigonometric
  inequality $\cot^{2k} x < x^{-2k} < \sin^{-2k} x$ on $(0, \pi / 2)$.
* `Papers.arxiv_2203_13930.cotPowerSum_lt_odd_sum_lt_sinInvPowerSum`: finite-sum sandwich
  between $P_k(n)$ and $Q_k(n)$.
* `Papers.arxiv_2203_13930.tsum_odd_inv_pow`: evaluation of $\sum_{m=0}^\infty (2m+1)^{-2k}$.
* `Papers.arxiv_2203_13930.riemannZeta_two_mul_eq`: Theorem (iii),
  $\zeta(2k) = \frac{\pi^{2k}}{4^{2k} - 4^k} a_k$.
* `Papers.arxiv_2203_13930.riemannZeta_two_mul_div_pi_pow_rational`: rationality of
  $\zeta(2k) / \pi^{2k}$.
* `Papers.arxiv_2203_13930.riemannZeta_two_mul_recurrence`: explicit recurrence for $\zeta(2k)$.
* `Papers.arxiv_2203_13930.riemannZeta_two_eq`, `Papers.arxiv_2203_13930.riemannZeta_four_eq`:
  special-value evaluations $\zeta(2) = \pi^2 / 6$ and $\zeta(4) = \pi^4 / 90$.

## Source correspondence

* Main recursive formula for $\zeta(2k)$ (`main.tex`, line 28).
* Theorem (iii) (`main.tex`, line 39) and proof
  (`main.tex`, lines 69–74).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_13930

open Filter Finset
open scoped Topology

/-- Elementary trigonometric sandwich: for `0 < x < π / 2` and `1 ≤ k`,
`cot x ^ (2 * k) < x⁻¹ ^ (2 * k) < (sin x)⁻¹ ^ (2 * k)`. -/
theorem cot_pow_lt_inv_pow_lt_sin_inv_pow {x : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    Real.cot x ^ (2 * k) < x⁻¹ ^ (2 * k) ∧ x⁻¹ ^ (2 * k) < (Real.sin x)⁻¹ ^ (2 * k) := by
  have hx_lt_pi : x < Real.pi := hxπ.trans (half_lt_self Real.pi_pos)
  have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx_lt_pi
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxπ⟩
  have hcot_nonneg : 0 ≤ Real.cot x := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_nonneg hcos_pos.le hsin_pos.le
  have hcot_lt : Real.cot x < x⁻¹ := by
    have hlt_tan : x < Real.tan x := Real.lt_tan hx0 hxπ
    have hcot_eq : Real.cot x = (Real.tan x)⁻¹ := by
      rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, inv_div]
    rw [hcot_eq]
    exact inv_strictAnti₀ hx0 hlt_tan
  have hsin_inv_gt : x⁻¹ < (Real.sin x)⁻¹ :=
    inv_strictAnti₀ hsin_pos (Real.sin_lt hx0)
  have hk_ne : 2 * k ≠ 0 := by omega
  exact ⟨pow_lt_pow_left₀ hcot_lt hcot_nonneg hk_ne,
    pow_lt_pow_left₀ hsin_inv_gt (inv_nonneg.mpr hx0.le) hk_ne⟩

/-- Finite-sum sandwich for `1 ≤ k` and `1 ≤ n`:
`P_k(n) < (4 / π) ^ (2 * k) * n ^ (2 * k) * ∑ l = 1..n, (2 * l - 1)⁻¹ ^ (2 * k) < Q_k(n)`. -/
theorem cotPowerSum_lt_odd_sum_lt_sinInvPowerSum {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    cotPowerSum k n <
        (4 / Real.pi) ^ (2 * k) * (n : ℝ) ^ (2 * k) *
          ∑ l ∈ Icc 1 n, ((2 * (l : ℝ) - 1)⁻¹) ^ (2 * k) ∧
      (4 / Real.pi) ^ (2 * k) * (n : ℝ) ^ (2 * k) *
          ∑ l ∈ Icc 1 n, ((2 * (l : ℝ) - 1)⁻¹) ^ (2 * k) <
        sinInvPowerSum k n := by
  have hne : (Icc 1 n).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm (l : ℕ) (hl : l ∈ Icc 1 n) :
      Real.cot (cotNodeAngle n l) ^ (2 * k) <
          (4 / Real.pi) ^ (2 * k) * (n : ℝ) ^ (2 * k) * ((2 * (l : ℝ) - 1)⁻¹) ^ (2 * k) ∧
        (4 / Real.pi) ^ (2 * k) * (n : ℝ) ^ (2 * k) * ((2 * (l : ℝ) - 1)⁻¹) ^ (2 * k) <
          (Real.sin (cotNodeAngle n l))⁻¹ ^ (2 * k) := by
    rw [mem_Icc] at hl
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr hl.1
    have hln : (l : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hl.2
    have hθ0 : 0 < cotNodeAngle n l := by
      rw [cotNodeAngle_def]
      exact mul_pos (div_pos (by linarith) (by positivity)) Real.pi_pos
    have hθπ : cotNodeAngle n l < Real.pi / 2 := by
      rw [cotNodeAngle_def]
      have hfrac : (2 * (l : ℝ) - 1) / (4 * (n : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      nlinarith [Real.pi_pos]
    have hinv_eq :
        (cotNodeAngle n l)⁻¹ ^ (2 * k) =
          (4 / Real.pi) ^ (2 * k) * (n : ℝ) ^ (2 * k) * ((2 * (l : ℝ) - 1)⁻¹) ^ (2 * k) := by
      have h2l : (2 * (l : ℝ) - 1) ≠ 0 := by linarith
      have h1 : (cotNodeAngle n l)⁻¹ = (4 / Real.pi) * (n : ℝ) * (2 * (l : ℝ) - 1)⁻¹ := by
        rw [cotNodeAngle_def]
        field_simp [Real.pi_ne_zero, hn_pos.ne', h2l]
      rw [h1, mul_pow, mul_pow]
    obtain ⟨h1, h2⟩ := cot_pow_lt_inv_pow_lt_sin_inv_pow hθ0 hθπ hk
    rw [hinv_eq] at h1 h2
    exact ⟨h1, h2⟩
  have hsum_eq :
      (∑ l ∈ Icc 1 n,
        (4 / Real.pi) ^ (2 * k) * (n : ℝ) ^ (2 * k) * ((2 * (l : ℝ) - 1)⁻¹) ^ (2 * k)) =
      (4 / Real.pi) ^ (2 * k) * (n : ℝ) ^ (2 * k) *
        ∑ l ∈ Icc 1 n, ((2 * (l : ℝ) - 1)⁻¹) ^ (2 * k) := by
    rw [← mul_sum]
  refine ⟨?_, ?_⟩
  · rw [cotPowerSum_def, ← hsum_eq]
    exact sum_lt_sum_of_nonempty hne fun l hl => (hterm l hl).1
  · rw [sinInvPowerSum_def, ← hsum_eq]
    exact sum_lt_sum_of_nonempty hne fun l hl => (hterm l hl).2

private lemma summable_odd_inv_pow {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun m : ℕ => ((2 * (m : ℝ) + 1)⁻¹) ^ (2 * k)) := by
  have hbase : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹) ^ (2 * k)) := by
    have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * k))
    refine hs.congr fun m => ?_
    simp [one_div, inv_pow]
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hbase
  gcongr
  push_cast
  linarith

/-- Odd reciprocal power series:
`∑' m : ℕ, (2 * m + 1)⁻¹ ^ (2 * k) = π ^ (2 * k) / 4 ^ (2 * k) * a_k` for `1 ≤ k`. -/
theorem tsum_odd_inv_pow {k : ℕ} (hk : 1 ≤ k) :
    (∑' m : ℕ, ((2 * (m : ℝ) + 1)⁻¹) ^ (2 * k)) =
      Real.pi ^ (2 * k) / (4 : ℝ) ^ (2 * k) * zetaCoeff k := by
  have hsumm := summable_odd_inv_pow hk
  have hpart_lim :
      Tendsto
        (fun n : ℕ => (4 / Real.pi) ^ (2 * k) * ∑ l ∈ Icc 1 n, ((2 * (l : ℝ) - 1)⁻¹) ^ (2 * k))
        atTop (𝓝 ((4 / Real.pi) ^ (2 * k) * ∑' m : ℕ, ((2 * (m : ℝ) + 1)⁻¹) ^ (2 * k))) := by
    refine (tendsto_const_nhds.mul hsumm.tendsto_sum_tsum_nat).congr fun n => ?_
    congr 1
    refine sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm
      rw [mem_range] at hm
      rw [mem_Icc]
      omega
    · intro m₁ _ m₂ _ heq
      omega
    · intro l hl
      rw [mem_Icc] at hl
      refine ⟨l - 1, mem_range.mpr (by omega), by omega⟩
    · intro m _
      push_cast
      ring_nf
  have hsq :
      (4 / Real.pi) ^ (2 * k) * (∑' m : ℕ, ((2 * (m : ℝ) + 1)⁻¹) ^ (2 * k)) = zetaCoeff k := by
    refine tendsto_nhds_unique hpart_lim
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_cotPowerSum_div_pow hk)
        (tendsto_sinInvPowerSum_div_pow hk) ?_ ?_)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (2 * k) :=
        pow_pos (Nat.cast_pos.mpr (by omega)) (2 * k)
      obtain ⟨hlow, _⟩ := cotPowerSum_lt_odd_sum_lt_sinInvPowerSum hk hn
      rw [div_le_iff₀ hn_pow_pos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ (2 * k) :=
        pow_pos (Nat.cast_pos.mpr (by omega)) (2 * k)
      obtain ⟨_, hhigh⟩ := cotPowerSum_lt_odd_sum_lt_sinInvPowerSum hk hn
      rw [le_div_iff₀ hn_pow_pos]
      linarith
  have h4pi_ne : (4 / Real.pi) ^ (2 * k) ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (by norm_num) Real.pi_ne_zero)
  calc
    (∑' m : ℕ, ((2 * (m : ℝ) + 1)⁻¹) ^ (2 * k)) =
        ((4 / Real.pi) ^ (2 * k))⁻¹ *
          ((4 / Real.pi) ^ (2 * k) * ∑' m : ℕ, ((2 * (m : ℝ) + 1)⁻¹) ^ (2 * k)) := by
      rw [← mul_assoc, inv_mul_cancel₀ h4pi_ne, one_mul]
    _ = ((4 / Real.pi) ^ (2 * k))⁻¹ * zetaCoeff k := by rw [hsq]
    _ = Real.pi ^ (2 * k) / (4 : ℝ) ^ (2 * k) * zetaCoeff k := by
      rw [div_pow, inv_div]

/-- **Theorem (iii)**: for every `1 ≤ k`,
`riemannZeta (2 * k) = π ^ (2 * k) / (4 ^ (2 * k) - 4 ^ k) * a_k` (real-cast form). -/
theorem riemannZeta_two_mul_eq {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta ((2 * k : ℕ) : ℂ) =
      ((Real.pi ^ (2 * k) / ((4 : ℝ) ^ (2 * k) - (4 : ℝ) ^ k) * zetaCoeff k : ℝ) : ℂ) := by
  have hsumm : Summable (fun n : ℕ => ((n : ℝ)⁻¹) ^ (2 * k)) := by
    refine (Real.summable_one_div_nat_pow.mpr (by omega : 1 < 2 * k)).congr fun n => ?_
    simp [one_div, inv_pow]
  have hterm (m : ℕ) :
      (((2 * m : ℕ) : ℝ)⁻¹) ^ (2 * k) = ((4 : ℝ) ^ k)⁻¹ * (((m : ℝ)⁻¹) ^ (2 * k)) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [show 2 * k ≠ 0 by omega]
    · have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
        rw [pow_mul]
        norm_num
      push_cast
      rw [h4, mul_inv, mul_pow, inv_pow]
  have heven :
      (∑' m : ℕ, (((2 * m : ℕ) : ℝ)⁻¹) ^ (2 * k)) =
        ((4 : ℝ) ^ k)⁻¹ * (∑' n : ℕ, ((n : ℝ)⁻¹) ^ (2 * k)) := by
    simp_rw [hterm]
    exact (hsumm.hasSum.mul_left ((4 : ℝ) ^ k)⁻¹).tsum_eq
  have hsplit :
      (∑' n : ℕ, ((n : ℝ)⁻¹) ^ (2 * k)) =
        ((4 : ℝ) ^ k)⁻¹ * (∑' n : ℕ, ((n : ℝ)⁻¹) ^ (2 * k)) +
          Real.pi ^ (2 * k) / (4 : ℝ) ^ (2 * k) * zetaCoeff k := by
    have heven_summ : Summable (fun m : ℕ => (((2 * m : ℕ) : ℝ)⁻¹) ^ (2 * k)) := by
      simp_rw [hterm]
      exact hsumm.mul_left ((4 : ℝ) ^ k)⁻¹
    have hodd_summ : Summable (fun m : ℕ => (((2 * m + 1 : ℕ) : ℝ)⁻¹) ^ (2 * k)) :=
      (summable_odd_inv_pow hk).congr fun m => by push_cast; rfl
    have hs := tsum_even_add_odd (f := fun n : ℕ => ((n : ℝ)⁻¹) ^ (2 * k)) heven_summ hodd_summ
    have hodd :
        (∑' m : ℕ, (((2 * m + 1 : ℕ) : ℝ)⁻¹) ^ (2 * k)) =
          Real.pi ^ (2 * k) / (4 : ℝ) ^ (2 * k) * zetaCoeff k := by
      convert tsum_odd_inv_pow hk using 2 with m
      push_cast
      rfl
    rw [heven, hodd] at hs
    exact hs.symm
  generalize hS_def : (∑' n : ℕ, ((n : ℝ)⁻¹) ^ (2 * k)) = S at hsplit ⊢
  have h4k_gt_one : (1 : ℝ) < (4 : ℝ) ^ k :=
    one_lt_pow₀ (by norm_num : (1 : ℝ) < 4) (by omega)
  have h4k_ne : (4 : ℝ) ^ k ≠ 0 := by linarith
  have hdenom_pos : 0 < (4 : ℝ) ^ (2 * k) - (4 : ℝ) ^ k := by
    have h42k : (4 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
      rw [← pow_add, show k + k = 2 * k by omega]
    nlinarith
  have hS_eq : S = Real.pi ^ (2 * k) / ((4 : ℝ) ^ (2 * k) - (4 : ℝ) ^ k) * zetaCoeff k := by
    have h42k : (4 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
      rw [← pow_add, show k + k = 2 * k by omega]
    rw [h42k] at hsplit ⊢
    field_simp [h4k_ne, show (4 : ℝ) ^ k - 1 ≠ 0 by linarith] at hsplit ⊢
    linarith
  rw [zeta_nat_eq_tsum_of_gt_one (by omega : 1 < 2 * k), ← hS_eq, ← hS_def, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  simp [one_div, inv_pow]

/-- **Theorem (iii)** in complex arithmetic:
`riemannZeta (2 * k) = π ^ (2 * k) / (4 ^ (2 * k) - 4 ^ k) * a_k` for `1 ≤ k`. -/
theorem riemannZeta_two_mul_eq' {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta ((2 * k : ℕ) : ℂ) =
      (Real.pi : ℂ) ^ (2 * k) / ((4 : ℂ) ^ (2 * k) - (4 : ℂ) ^ k) * (zetaCoeff k : ℂ) := by
  rw [riemannZeta_two_mul_eq hk]
  push_cast
  rfl

/-- **Main rationality result**: for every `1 ≤ k`, `riemannZeta (2 * k) / π ^ (2 * k)` is a
rational number (`a_k / (4 ^ (2 * k) - 4 ^ k) ∈ ℚ`). -/
theorem riemannZeta_two_mul_div_pi_pow_rational {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, riemannZeta ((2 * k : ℕ) : ℂ) / (Real.pi : ℂ) ^ (2 * k) = (q : ℂ) := by
  refine ⟨zetaCoeffRat k / ((4 : ℚ) ^ (2 * k) - (4 : ℚ) ^ k), ?_⟩
  rw [riemannZeta_two_mul_eq' hk, zetaCoeff_def]
  have hpi_ne : ((Real.pi : ℂ) ^ (2 * k)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi_ne]

/-- **Explicit recurrence for `ζ(2k)`** (Introduction formula):
`ζ(2k) = -((-π²) ^ k / (4 ^ (2k) - 4 ^ k)) *`
`(4 ^ k * k / (2k)! + ∑ l = 1..k-1, (4 ^ (2l) - 4 ^ l) * (4 ^ (k - l) / (2k - 2l)!) *`
`(ζ(2l) / (-π²) ^ l))`. -/
theorem riemannZeta_two_mul_recurrence {k : ℕ} (hk : 1 ≤ k) :
    riemannZeta ((2 * k : ℕ) : ℂ) =
      -((-(Real.pi : ℂ) ^ 2) ^ k / ((4 : ℂ) ^ (2 * k) - (4 : ℂ) ^ k)) *
        ((4 : ℂ) ^ k * (k : ℂ) / ((2 * k).factorial : ℂ) +
          ∑ l ∈ Ico 1 k,
            ((4 : ℂ) ^ (2 * l) - (4 : ℂ) ^ l) *
              ((4 : ℂ) ^ (k - l) / ((2 * (k - l)).factorial : ℂ)) *
              (riemannZeta ((2 * l : ℕ) : ℂ) / (-(Real.pi : ℂ) ^ 2) ^ l)) := by
  have h4_ne (m : ℕ) (hm : 1 ≤ m) : (4 : ℂ) ^ (2 * m) - (4 : ℂ) ^ m ≠ 0 := by
    have hpos : 0 < (4 : ℝ) ^ (2 * m) - (4 : ℝ) ^ m := by
      have h1 : (1 : ℝ) < (4 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
      have h2 : (4 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m * (4 : ℝ) ^ m := by
        rw [← pow_add, show m + m = 2 * m by omega]
      nlinarith
    exact_mod_cast hpos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hneg_pi_sq (m : ℕ) : (-(Real.pi : ℂ) ^ 2) ^ m = (-1 : ℂ) ^ m * (Real.pi : ℂ) ^ (2 * m) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  have hterm (l : ℕ) (hl : l ∈ Ico 1 k) :
      ((4 : ℂ) ^ (2 * l) - (4 : ℂ) ^ l) *
          ((4 : ℂ) ^ (k - l) / ((2 * (k - l)).factorial : ℂ)) *
          (riemannZeta ((2 * l : ℕ) : ℂ) / (-(Real.pi : ℂ) ^ 2) ^ l) =
        (-1 : ℂ) ^ l * (4 : ℂ) ^ (k - l) / ((2 * (k - l)).factorial : ℂ) *
          (zetaCoeff l : ℂ) := by
    have hl1 : 1 ≤ l := (mem_Ico.mp hl).1
    rw [riemannZeta_two_mul_eq' hl1, hneg_pi_sq l]
    have hpi_pow_ne : (Real.pi : ℂ) ^ (2 * l) ≠ 0 := pow_ne_zero _ hpi_ne
    have h1_l_ne : (-1 : ℂ) ^ l ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4l_ne : (4 : ℂ) ^ (2 * l) - (4 : ℂ) ^ l ≠ 0 := h4_ne l hl1
    have h1_sq : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by
      rw [← pow_add, show l + l = 2 * l by omega, pow_mul]
      norm_num
    field_simp [hpi_pow_ne, h1_l_ne, h4l_ne]
    calc
      (zetaCoeff l : ℂ) / ((2 * (k - l)).factorial : ℂ) =
          (zetaCoeff l : ℂ) * ((-1 : ℂ) ^ l * (-1 : ℂ) ^ l) / ((2 * (k - l)).factorial : ℂ) := by
        rw [h1_sq, mul_one]
      _ = (zetaCoeff l : ℂ) * ((-1 : ℂ) ^ l) ^ 2 / ((2 * (k - l)).factorial : ℂ) := by
        rw [sq]
  rw [riemannZeta_two_mul_eq' hk, zetaCoeff_eq hk]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_sum,
    Complex.ofReal_ofNat]
  rw [sum_congr rfl hterm, hneg_pi_sq k]
  have h1_k : -((-1 : ℂ) ^ k) = (-1 : ℂ) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    simp [pow_add]
  calc
    (Real.pi : ℂ) ^ (2 * k) / ((4 : ℂ) ^ (2 * k) - (4 : ℂ) ^ k) *
        ((-1 : ℂ) ^ (k - 1) *
          ((4 : ℂ) ^ k * (k : ℂ) / ((2 * k).factorial : ℂ) +
            ∑ l ∈ Ico 1 k,
              (-1 : ℂ) ^ l * (4 : ℂ) ^ (k - l) / ((2 * (k - l)).factorial : ℂ) *
                (zetaCoeff l : ℂ))) =
      (-1 : ℂ) ^ (k - 1) * (Real.pi : ℂ) ^ (2 * k) / ((4 : ℂ) ^ (2 * k) - (4 : ℂ) ^ k) *
        ((4 : ℂ) ^ k * (k : ℂ) / ((2 * k).factorial : ℂ) +
          ∑ l ∈ Ico 1 k,
            (-1 : ℂ) ^ l * (4 : ℂ) ^ (k - l) / ((2 * (k - l)).factorial : ℂ) *
              (zetaCoeff l : ℂ)) := by ring
    _ = -((-1 : ℂ) ^ k * (Real.pi : ℂ) ^ (2 * k) / ((4 : ℂ) ^ (2 * k) - (4 : ℂ) ^ k)) *
        ((4 : ℂ) ^ k * (k : ℂ) / ((2 * k).factorial : ℂ) +
          ∑ l ∈ Ico 1 k,
            (-1 : ℂ) ^ l * (4 : ℂ) ^ (k - l) / ((2 * (k - l)).factorial : ℂ) *
              (zetaCoeff l : ℂ)) := by
      rw [← h1_k]
      ring

/-- Special case `ζ(2) = π² / 6` obtained from `riemannZeta_two_mul_eq` at `k = 1`. -/
theorem riemannZeta_two_eq : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  have h := riemannZeta_two_mul_eq (k := 1) le_rfl
  rw [zetaCoeff_def, zetaCoeffRat_one] at h
  norm_num at h
  rw [h]
  ring

/-- Special case `ζ(4) = π⁴ / 90` obtained from `riemannZeta_two_mul_eq` at `k = 2`. -/
theorem riemannZeta_four_eq : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := by
  have h := riemannZeta_two_mul_eq (k := 2) (by omega)
  rw [zetaCoeff_def, zetaCoeffRat_two] at h
  norm_num at h
  rw [h]
  ring

end Papers.arxiv_2203_13930
