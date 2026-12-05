module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horst Alzer, Semyon Yakubovich, "Identities
   for combinatorial sums involving trigonometric functions", arXiv:2212.14841,
   https://arxiv.org/abs/2212.14841. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2212_14841.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Combinatorial Trigonometric Sums: First Proof

Formalizes the generating-function identities and the first proof of the main theorem of
Alzer and Yakubovich (`arXiv:2212.14841`, Sections 1 and 2).

## Main declarations

* `Papers.arxiv_2212_14841.hasSum_sin_mul_pow`, `Papers.arxiv_2212_14841.tsum_sin_mul_pow`:
  Prudnikov's trigonometric power series $\sum_{k=1}^\infty \sin(k\alpha) z^k =
  \frac{z \sin\alpha}{1 + z^2 - 2z\cos\alpha}$ for $|z| < 1$.
* `Papers.arxiv_2212_14841.sum_sin_div_eq_G`,
  `Papers.arxiv_2212_14841.sum_sin_div_eq_G_of_abs_ne_one`: the Chu–Marini identity
  $\sum_{k=0}^{n-1} \frac{\sin(a + 2k\pi/n)}{1 + x^2 - 2x\cos(a + 2k\pi/n)} = G_{n,a}(x)$.
* `Papers.arxiv_2212_14841.S`, `Papers.arxiv_2212_14841.G_eq_tsum_sum_S`,
  `Papers.arxiv_2212_14841.sum_S_even`, `Papers.arxiv_2212_14841.sum_S_odd`:
  double-series expansion of $G_{n,a}(x)$ in powers of $x$ on $|x| < \sqrt{2} - 1$.
* `Papers.arxiv_2212_14841.hasFPowerSeriesOnBall_G_AB`,
  `Papers.arxiv_2212_14841.G_eq_tsum_A_add_tsum_B`,
  `Papers.arxiv_2212_14841.A_eq_iteratedDeriv_G`,
  `Papers.arxiv_2212_14841.B_eq_iteratedDeriv_G`: extraction of $A_{m,n}(a)$ and $B_{m,n}(a)$
  from the Taylor coefficients of $G_{n,a}$ at $0$.
* `Papers.arxiv_2212_14841.G_eq_tsum_sin_mul_pow`,
  `Papers.arxiv_2212_14841.hasFPowerSeriesOnBall_G_sin`,
  `Papers.arxiv_2212_14841.iteratedDeriv_G_zero_of_not_dvd`,
  `Papers.arxiv_2212_14841.iteratedDeriv_G_zero_of_eq_mul_sub_one`: the Fourier–Taylor series
  of $G_{n,a}(x)$ on $|x| < 1$ and its derivatives at $0$.
* `Papers.arxiv_2212_14841.theorem_part_i_firstProof`,
  `Papers.arxiv_2212_14841.theorem_part_ii_firstProof`,
  `Papers.arxiv_2212_14841.theorem_part_iii_firstProof`,
  `Papers.arxiv_2212_14841.theorem_part_iv_firstProof`: the four cases of the main theorem.

## Source correspondence

* `main.tex` (`arXiv:2212.14841`):
  - Section 1, equations `(1.1)`–`(1.2)`.
  - Section 2, equations `(2.1)`–`(2.7)`, Prudnikov 5.4.12.1 and the unnumbered Fourier–Taylor
    series for $G_{n,a}(x)$, and Cases 1–4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_14841

open Finset

/-! ### Trigonometric power series and the Chu–Marini identity -/

private lemma one_add_sq_sub_two_mul_cos_pos {z : ℝ} (hz : |z| < 1) (α : ℝ) :
    0 < 1 + z ^ 2 - 2 * z * Real.cos α := by
  have hcos : z * Real.cos α ≤ |z| := by
    calc z * Real.cos α ≤ |z * Real.cos α| := le_abs_self _
      _ = |z| * |Real.cos α| := abs_mul z (Real.cos α)
      _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one α) (abs_nonneg z)
      _ = |z| := mul_one _
  have hsq : (1 - |z|) ^ 2 > 0 := sq_pos_of_pos (sub_pos.mpr hz)
  nlinarith [sq_abs z]

private lemma one_add_sq_sub_two_mul_cos_pos_of_abs_ne_one {z : ℝ} (hz : |z| ≠ 1) (α : ℝ) :
    0 < 1 + z ^ 2 - 2 * z * Real.cos α := by
  have hcos : z * Real.cos α ≤ |z| := by
    calc z * Real.cos α ≤ |z * Real.cos α| := le_abs_self _
      _ = |z| * |Real.cos α| := abs_mul z (Real.cos α)
      _ ≤ |z| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one α) (abs_nonneg z)
      _ = |z| := mul_one _
  have hne : 1 - |z| ≠ 0 := sub_ne_zero.mpr hz.symm
  have hsq : 0 < (1 - |z|) ^ 2 := sq_pos_of_ne_zero hne
  nlinarith [sq_abs z]

private lemma hasSum_sin_mul_pow_pred (α : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ Real.sin ((k + 1 : ℕ) * α) * z ^ k)
      (Real.sin α / (1 + z ^ 2 - 2 * z * Real.cos α)) := by
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  let w : ℂ := (z : ℂ) * u
  have hu_norm : ‖u‖ = 1 := by
    simp [u, mul_comm (α : ℂ) Complex.I]
  have hw_norm : ‖w‖ < 1 := by
    rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hgeom : HasSum (fun k : ℕ ↦ u * w ^ k) (u * (1 - w)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hw_norm).mul_left u
  have him : HasSum (fun k : ℕ ↦ (u * w ^ k).im) (u * (1 - w)⁻¹).im :=
    Complex.imCLM.hasSum hgeom
  refine him.congr_fun ?_ |>.trans_eq ?_
  · intro k
    have hpow : u * w ^ k = (z : ℂ) ^ k * Complex.exp (((k + 1 : ℕ) * α : ℝ) * Complex.I) := by
      have hu_pow : u ^ k = Complex.exp ((k : ℂ) * ((α : ℂ) * Complex.I)) := by
        simp [u, ← Complex.exp_nat_mul]
      rw [mul_pow, hu_pow]
      calc u * ((z : ℂ) ^ k * Complex.exp ((k : ℂ) * ((α : ℂ) * Complex.I)))
          = (z : ℂ) ^ k * (Complex.exp ((α : ℂ) * Complex.I) *
              Complex.exp ((k : ℂ) * ((α : ℂ) * Complex.I))) := by ring
        _ = (z : ℂ) ^ k * Complex.exp (((k + 1 : ℕ) * α : ℝ) * Complex.I) := by
            rw [← Complex.exp_add]
            congr 2
            push_cast
            ring
    rw [hpow, Complex.mul_im, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    ring
  · have h1mw_ne : (1 - w) ≠ 0 := by
      intro h
      have h1 : ‖w‖ = 1 := by rw [← sub_eq_zero.mp h]; simp
      exact absurd h1 hw_norm.ne
    have hnormSq : Complex.normSq (1 - w) = 1 + z ^ 2 - 2 * z * Real.cos α := by
      have hw_re : w.re = z * Real.cos α := by
        simp [w, u, Complex.exp_ofReal_mul_I_re]
      have hw_im : w.im = z * Real.sin α := by
        simp [w, u, Complex.exp_ofReal_mul_I_im]
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        zero_sub, hw_re, hw_im]
      have hsc : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      nlinarith
    have hconj : u * star (1 - w) = Complex.exp ((α : ℂ) * Complex.I) - (z : ℂ) := by
      have hstar_u : star u = Complex.exp (-(α : ℂ) * Complex.I) := by
        simp [u, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
      have hmul_u : u * star u = 1 := by
        rw [hstar_u, ← Complex.exp_add]
        simp
      have hstar_w : star w = (z : ℂ) * star u := by
        simp [w, star_mul, mul_comm, Complex.conj_ofReal]
      rw [star_sub, star_one, mul_sub, mul_one, hstar_w, ← mul_assoc, mul_comm u (z : ℂ),
        mul_assoc, hmul_u, mul_one]
    rw [Complex.inv_def, ← Complex.star_def, ← mul_assoc, hconj, hnormSq, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Complex.sub_im,
      Complex.ofReal_im, sub_zero, Complex.exp_ofReal_mul_I_im, div_eq_mul_inv]

/-- Prudnikov's trigonometric series: for any `α : ℝ` and `|z| < 1`,
$\sum_{k=1}^\infty \sin(k\alpha) z^k = \frac{z\sin\alpha}{1 + z^2 - 2z\cos\alpha}$. -/
theorem hasSum_sin_mul_pow (α : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ Real.sin ((k + 1 : ℕ) * α) * z ^ (k + 1))
      (z * Real.sin α / (1 + z ^ 2 - 2 * z * Real.cos α)) := by
  have h := (hasSum_sin_mul_pow_pred α hz).mul_left z
  refine h.congr_fun (fun k ↦ by rw [pow_succ]; ring) |>.trans_eq ?_
  rw [mul_div_assoc']

/-- `tsum` form of `hasSum_sin_mul_pow`. -/
theorem tsum_sin_mul_pow (α : ℝ) {z : ℝ} (hz : |z| < 1) :
    ∑' k : ℕ, Real.sin ((k + 1 : ℕ) * α) * z ^ (k + 1) =
      z * Real.sin α / (1 + z ^ 2 - 2 * z * Real.cos α) :=
  (hasSum_sin_mul_pow α hz).tsum_eq

private lemma sum_sin_add_two_mul_pi_div (n : ℕ) (hn : 1 ≤ n) (a : ℝ) (r : ℕ) :
    ∑ k ∈ range n, Real.sin ((r : ℝ) * (a + 2 * (k : ℝ) * Real.pi / n)) =
      if n ∣ r then (n : ℝ) * Real.sin (r * a) else 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hrewrite : ∀ k : ℕ,
      (r : ℝ) * (a + 2 * (k : ℝ) * Real.pi / n) =
        ((r : ℝ) * (2 * Real.pi / n)) * (k : ℝ) + (r : ℝ) * a := by
    intro k; ring
  simp_rw [hrewrite]
  split_ifs with hdiv
  · rcases hdiv with ⟨q, rfl⟩
    have hterm : ∀ k ∈ range n,
        Real.sin (((n * q : ℕ) : ℝ) * (2 * Real.pi / n) * (k : ℝ) + ((n * q : ℕ) : ℝ) * a) =
          Real.sin (((n * q : ℕ) : ℝ) * a) := by
      intro k _
      have harg : ((n * q : ℕ) : ℝ) * (2 * Real.pi / n) * (k : ℝ) =
          ((q * k : ℕ) : ℝ) * (2 * Real.pi) := by
        push_cast
        field_simp [hn_ne]
      rw [harg, add_comm, Real.sin_add_nat_mul_two_pi]
    rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]
  · have hsin_ne : Real.sin (((r : ℝ) * (2 * Real.pi / n)) / 2) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      rcases h0 with ⟨m, hm⟩
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have harg : (r : ℝ) * (2 * Real.pi / n) / 2 = (r : ℝ) / n * Real.pi := by ring
      rw [harg] at hm
      have hcast : ((m : ℤ) : ℝ) * (n : ℝ) = (r : ℝ) := by
        have h1 : (m : ℝ) = (r : ℝ) / n := mul_right_cancel₀ hpi hm
        field_simp [hn_ne] at h1 ⊢
        linarith
      have hint : (m : ℤ) * (n : ℤ) = (r : ℤ) := by exact_mod_cast hcast
      have hdvd_int : (n : ℤ) ∣ (r : ℤ) := ⟨m, by rw [mul_comm]; exact hint.symm⟩
      exact hdiv (Int.ofNat_dvd.mp hdvd_int)
    have hsum_sin := Real.sin_mul_sum_sin n ((r : ℝ) * (2 * Real.pi / n)) ((r : ℝ) * a)
    have hnsin : Real.sin ((n : ℝ) * ((r : ℝ) * (2 * Real.pi / n)) / 2) = 0 := by
      have harg : (n : ℝ) * ((r : ℝ) * (2 * Real.pi / n)) / 2 = (r : ℝ) * Real.pi := by
        field_simp [hn_ne]
      rw [harg]
      exact Real.sin_nat_mul_pi r
    rw [hnsin, zero_mul, mul_eq_zero] at hsum_sin
    exact hsum_sin.resolve_left hsin_ne

/-- The Chu–Marini generating-function identity for `1 ≤ n` and `|x| < 1`. -/
theorem sum_sin_div_eq_G {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    ∑ k ∈ range n,
        Real.sin (a + 2 * (k : ℝ) * Real.pi / n) /
          (1 + x ^ 2 - 2 * x * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) =
      G n a x := by
  have hterm : ∀ k ∈ range n,
      HasSum (fun m : ℕ ↦
        Real.sin ((m + 1 : ℕ) * (a + 2 * (k : ℝ) * Real.pi / n)) * x ^ m)
        (Real.sin (a + 2 * (k : ℝ) * Real.pi / n) /
          (1 + x ^ 2 - 2 * x * Real.cos (a + 2 * (k : ℝ) * Real.pi / n))) :=
    fun k _ ↦ hasSum_sin_mul_pow_pred _ hx
  have hsum := hasSum_sum hterm
  have hsum' : HasSum (fun m : ℕ ↦
      (if n ∣ (m + 1) then (n : ℝ) * Real.sin ((m + 1 : ℕ) * a) else 0) * x ^ m)
      (∑ k ∈ range n, Real.sin (a + 2 * (k : ℝ) * Real.pi / n) /
        (1 + x ^ 2 - 2 * x * Real.cos (a + 2 * (k : ℝ) * Real.pi / n))) := by
    refine hsum.congr_fun (fun m ↦ ?_)
    simp_rw [← sum_mul]
    rw [sum_sin_add_two_mul_pi_div n hn a (m + 1)]
  have hx_pow : |x ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (Nat.pos_iff_ne_zero.mp hn)
  have hG_sum : HasSum (fun j : ℕ ↦
      (n : ℝ) * Real.sin ((j + 1 : ℕ) * (n * a)) * x ^ (n * (j + 1) - 1)) (G n a x) := by
    have hpred := (hasSum_sin_mul_pow_pred (n * a) hx_pow).mul_left ((n : ℝ) * x ^ (n - 1))
    refine hpred.congr_fun (fun j ↦ ?_) |>.trans_eq ?_
    · have hexp : n - 1 + n * j = n * (j + 1) - 1 := by
        rw [Nat.mul_succ]
        omega
      rw [← pow_mul, show ((n : ℝ) * x ^ (n - 1)) * (Real.sin ((j + 1 : ℕ) * (n * a)) *
        x ^ (n * j)) = (n : ℝ) * Real.sin ((j + 1 : ℕ) * (n * a)) *
          (x ^ (n - 1) * x ^ (n * j)) by ring, ← pow_add, hexp]
    · rw [G_def, ← pow_mul, show n * 2 = 2 * n by ring, mul_div_assoc']
  have hinj : Function.Injective (fun j : ℕ ↦ n * (j + 1) - 1) := by
    intro j₁ j₂ hj
    dsimp only at hj
    have h1 : 1 ≤ n * (j₁ + 1) := Nat.succ_le_of_lt (Nat.mul_pos hn (Nat.succ_pos j₁))
    have h2 : 1 ≤ n * (j₂ + 1) := Nat.succ_le_of_lt (Nat.mul_pos hn (Nat.succ_pos j₂))
    have heq : n * (j₁ + 1) = n * (j₂ + 1) := by omega
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hn heq)
  have hG_reindexed : HasSum (fun m : ℕ ↦
      (if n ∣ (m + 1) then (n : ℝ) * Real.sin ((m + 1 : ℕ) * a) else 0) * x ^ m) (G n a x) := by
    refine (hinj.hasSum_iff fun m hm ↦ ?_).mp (hG_sum.congr_fun fun j ↦ ?_)
    · split_ifs with h
      · rcases h with ⟨k, hk⟩
        have hk_pos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk0
          · simp at hk
          · exact hk0
        refine absurd ⟨k - 1, ?_⟩ hm
        dsimp only
        rw [show (k - 1 + 1) = k by omega, ← hk]
        exact Nat.add_sub_cancel m 1
      · exact zero_mul _
    · dsimp only [Function.comp_apply]
      have h1 : 1 ≤ n * (j + 1) := Nat.succ_le_of_lt (Nat.mul_pos hn (Nat.succ_pos j))
      have hsub : n * (j + 1) - 1 + 1 = n * (j + 1) := Nat.sub_add_cancel h1
      rw [hsub]
      split_ifs with hdvd
      · have harg : (((n * (j + 1) : ℕ) : ℝ) * a) = (j + 1 : ℕ) * (n * a) := by
          push_cast; ring
        rw [harg]
      · exact absurd ⟨j + 1, rfl⟩ hdvd
  exact hsum'.unique hG_reindexed

/-- The Chu–Marini generating-function identity for `1 ≤ n` and `|x| ≠ 1`. -/
theorem sum_sin_div_eq_G_of_abs_ne_one {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {x : ℝ} (hx : |x| ≠ 1) :
    ∑ k ∈ range n,
        Real.sin (a + 2 * (k : ℝ) * Real.pi / n) /
          (1 + x ^ 2 - 2 * x * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) =
      G n a x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact sum_sin_div_eq_G hn a hlt
  · have hx_ne : x ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hgt
      linarith
    have hy : |x⁻¹| < 1 := by
      rw [abs_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    have hinv := sum_sin_div_eq_G hn a hy
    have hlhs : ∑ k ∈ range n,
        Real.sin (a + 2 * (k : ℝ) * Real.pi / n) /
          (1 + x ^ 2 - 2 * x * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) =
        (x⁻¹) ^ 2 * ∑ k ∈ range n,
          Real.sin (a + 2 * (k : ℝ) * Real.pi / n) /
            (1 + (x⁻¹) ^ 2 - 2 * (x⁻¹) * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      have hden : 1 + (x⁻¹) ^ 2 - 2 * x⁻¹ * Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ≠ 0 :=
        (one_add_sq_sub_two_mul_cos_pos hy _).ne'
      have hden' : 1 + x ^ 2 - 2 * x * Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ≠ 0 :=
        (one_add_sq_sub_two_mul_cos_pos_of_abs_ne_one hx _).ne'
      field_simp [hx_ne, hden, hden']
      ring
    have hrhs : (x⁻¹) ^ 2 * G n a (x⁻¹) = G n a x := by
      rw [G_def, G_def]
      set y := x ^ n
      have hy_ne : y ≠ 0 := pow_ne_zero n hx_ne
      have hyn : |x⁻¹ ^ n| ≠ 1 := by
        rw [abs_pow]
        exact (pow_lt_one₀ (abs_nonneg _) hy (Nat.pos_iff_ne_zero.mp hn)).ne
      have hden : 1 + (x⁻¹) ^ (2 * n) - 2 * (x⁻¹) ^ n * Real.cos (n * a) ≠ 0 := by
        rw [show 2 * n = n * 2 by ring, pow_mul]
        exact (one_add_sq_sub_two_mul_cos_pos_of_abs_ne_one hyn _).ne'
      have hden' : 1 + x ^ (2 * n) - 2 * x ^ n * Real.cos (n * a) ≠ 0 := by
        have hxn_ne : |y| ≠ 1 := by
          dsimp [y]
          rw [abs_pow]
          exact (one_lt_pow₀ hgt (Nat.pos_iff_ne_zero.mp hn)).ne'
        rw [show 2 * n = n * 2 by ring, pow_mul]
        exact (one_add_sq_sub_two_mul_cos_pos_of_abs_ne_one hxn_ne _).ne'
      have hpow_sub : (x⁻¹) ^ 2 * (x⁻¹) ^ (n - 1) = x ^ (n - 1) / y ^ 2 := by
        have h1 : 2 + (n - 1) = n + 1 := by omega
        have h2 : (n + 1) + (n - 1) = 2 * n := by omega
        rw [← pow_add, h1, inv_pow]
        dsimp [y]
        rw [← pow_mul, mul_comm n 2]
        field_simp [hx_ne]
        rw [← pow_add, h2]
      have hpow_n : (x⁻¹) ^ n = 1 / y := by dsimp [y]; rw [inv_pow, one_div]
      have hpow_2n : (x⁻¹) ^ (2 * n) = 1 / y ^ 2 := by
        dsimp [y]
        rw [inv_pow, one_div, show 2 * n = n * 2 by ring, pow_mul]
      have hx2n : x ^ (2 * n) = y ^ 2 := by dsimp [y]; rw [show 2 * n = n * 2 by ring, pow_mul]
      rw [show (x⁻¹) ^ 2 * ((n : ℝ) * (x⁻¹) ^ (n - 1) * Real.sin (n * a) /
        (1 + (x⁻¹) ^ (2 * n) - 2 * (x⁻¹) ^ n * Real.cos (n * a))) =
        (n : ℝ) * ((x⁻¹) ^ 2 * (x⁻¹) ^ (n - 1)) * Real.sin (n * a) /
        (1 + (x⁻¹) ^ (2 * n) - 2 * (x⁻¹) ^ n * Real.cos (n * a)) by ring]
      rw [hpow_sub, hpow_n, hpow_2n]
      rw [hx2n] at hden' ⊢
      change (n : ℝ) * (x ^ (n - 1) / y ^ 2) * Real.sin (↑n * a) /
          (1 + 1 / y ^ 2 - 2 * (1 / y) * Real.cos (↑n * a)) =
        (n : ℝ) * x ^ (n - 1) * Real.sin (↑n * a) / (1 + y ^ 2 - 2 * y * Real.cos (↑n * a))
      have hden'' : 1 + 1 / y ^ 2 - 2 * (1 / y) * Real.cos (↑n * a) ≠ 0 := by
        simpa [hpow_n, hpow_2n] using hden
      field_simp [hy_ne, hden'', hden']
      ring
    rw [hlhs, hinv, hrhs]

/-! ### Double-series expansion of `G_{n,a}` on `|x| < √2 - 1` -/

/-- The auxiliary term $S(j, \nu)$ in the double-series expansion of $G_{n,a}(x)$. -/
noncomputable def S (n : ℕ) (a x : ℝ) (j ν : ℕ) : ℝ :=
  (-1 : ℝ) ^ j * (ν.choose j : ℝ) * 2 ^ (ν - j) * x ^ (ν + j) *
    ∑ k ∈ range n,
      Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
        Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (ν - j)

/-- Definitional unfolding of `S`. -/
theorem S_def (n : ℕ) (a x : ℝ) (j ν : ℕ) :
    S n a x j ν =
      (-1 : ℝ) ^ j * (ν.choose j : ℝ) * 2 ^ (ν - j) * x ^ (ν + j) *
        ∑ k ∈ range n,
          Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
            Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (ν - j) := by rfl

/-- If `|x| < √2 - 1`, then `|x * (x - 2 * cos θ)| < 1` for every `θ : ℝ`. -/
theorem abs_x_mul_sub_two_cos_lt_one {x : ℝ} (hx : |x| < Real.sqrt 2 - 1) (θ : ℝ) :
    |x * (x - 2 * Real.cos θ)| < 1 := by
  have h1 : |x| + 1 < Real.sqrt 2 := by linarith
  have hsq : (|x| + 1) ^ 2 < 2 := by
    have hnonneg : 0 ≤ |x| + 1 := by positivity
    calc (|x| + 1) ^ 2 < (Real.sqrt 2) ^ 2 := by gcongr
      _ = 2 := Real.sq_sqrt (by norm_num)
  have hbound : |x| * (|x| + 2) < 1 := by nlinarith
  have hcos : |x - 2 * Real.cos θ| ≤ |x| + 2 := by
    calc |x - 2 * Real.cos θ| ≤ |x| + |2 * Real.cos θ| := abs_sub x (2 * Real.cos θ)
      _ = |x| + 2 * |Real.cos θ| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |x| + 2 * 1 := by gcongr; exact Real.abs_cos_le_one θ
      _ = |x| + 2 := by ring
  calc |x * (x - 2 * Real.cos θ)| = |x| * |x - 2 * Real.cos θ| := abs_mul _ _
    _ ≤ |x| * (|x| + 2) := mul_le_mul_of_nonneg_left hcos (abs_nonneg x)
    _ < 1 := hbound

private lemma abs_lt_one_of_lt_sqrt_two_sub_one {x : ℝ} (hx : |x| < Real.sqrt 2 - 1) :
    |x| < 1 := by
  have hsqrt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma abs_sq_add_two_abs_lt_one {x : ℝ} (hx : |x| < Real.sqrt 2 - 1) :
    |x| ^ 2 + 2 * |x| < 1 := by
  have h1 : |x| + 1 < Real.sqrt 2 := by linarith
  have hsq : (|x| + 1) ^ 2 < 2 := by
    have hnonneg : 0 ≤ |x| + 1 := by positivity
    calc (|x| + 1) ^ 2 < (Real.sqrt 2) ^ 2 := by gcongr
      _ = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma summable_S_abs_sigma (n : ℕ) {x : ℝ} (hx : |x| < Real.sqrt 2 - 1) :
    Summable fun p : Σ ν : ℕ, Fin (ν + 1) ↦
      ((p.1.choose p.2 : ℝ) * 2 ^ (p.1 - p.2) * |x| ^ (p.1 + p.2.1) * (n : ℝ)) := by
  rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
  refine ⟨fun ν ↦ hasSum_fintype _ |>.summable, ?_⟩
  have hrow : ∀ ν : ℕ,
      (∑' j : Fin (ν + 1), (ν.choose j : ℝ) * 2 ^ (ν - j) * |x| ^ (ν + j.1) * (n : ℝ)) =
        (n : ℝ) * (|x| ^ 2 + 2 * |x|) ^ ν := by
    intro ν
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun j ↦ (ν.choose j : ℝ) * 2 ^ (ν - j) *
      |x| ^ (ν + j) * (n : ℝ))]
    have hterm : ∀ j ∈ range (ν + 1),
        (ν.choose j : ℝ) * 2 ^ (ν - j) * |x| ^ (ν + j) * (n : ℝ) =
          (n : ℝ) * ((|x| ^ 2) ^ j * (2 * |x|) ^ (ν - j) * (ν.choose j : ℝ)) := by
      intro j hj
      have hj_le : j ≤ ν := Nat.lt_succ_iff.mp (mem_range.mp hj)
      calc (ν.choose j : ℝ) * 2 ^ (ν - j) * |x| ^ (ν + j) * (n : ℝ)
          = (ν.choose j : ℝ) * 2 ^ (ν - j) * |x| ^ (2 * j + (ν - j)) * (n : ℝ) := by
              rw [show 2 * j + (ν - j) = ν + j by omega]
        _ = (n : ℝ) * (|x| ^ (2 * j) * (2 ^ (ν - j) * |x| ^ (ν - j)) * (ν.choose j : ℝ)) := by
              rw [pow_add]; ring
        _ = (n : ℝ) * ((|x| ^ 2) ^ j * (2 * |x|) ^ (ν - j) * (ν.choose j : ℝ)) := by
              rw [pow_mul, mul_pow]
    rw [sum_congr rfl hterm, ← mul_sum, ← add_pow]
  simp_rw [hrow]
  exact (summable_geometric_of_lt_one (by positivity) (abs_sq_add_two_abs_lt_one hx)).mul_left _

/-- Summability of the double series `(j, ν) ↦ S n a x j ν` over `Σ ν : ℕ, Fin (ν + 1)`
for `|x| < √2 - 1`. -/
theorem summable_S_sigma (n : ℕ) (a : ℝ) {x : ℝ} (hx : |x| < Real.sqrt 2 - 1) :
    Summable fun p : Σ ν : ℕ, Fin (ν + 1) ↦ S n a x p.2 p.1 := by
  refine (summable_S_abs_sigma n hx).of_norm_bounded fun p ↦ ?_
  rw [Real.norm_eq_abs, S_def]
  have hsum_le : |∑ k ∈ range n,
      Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
        Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (p.1 - p.2)| ≤ (n : ℝ) := by
    calc |∑ k ∈ range n, Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
          Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (p.1 - p.2)|
        ≤ ∑ k ∈ range n, |Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
            Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (p.1 - p.2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ range n, (1 : ℝ) := by
          refine sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_pow]
          calc |Real.sin (a + 2 * (k : ℝ) * Real.pi / n)| *
                |Real.cos (a + 2 * (k : ℝ) * Real.pi / n)| ^ (p.1 - p.2)
              ≤ 1 * 1 ^ (p.1 - p.2) := by
                  gcongr
                  · exact Real.abs_sin_le_one _
                  · exact Real.abs_cos_le_one _
            _ = 1 := by simp
      _ = (n : ℝ) := by simp
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), abs_pow]
  gcongr

/-- Double-series expansion of `G n a x`: for `1 ≤ n` and `|x| < √2 - 1`,
$G_{n,a}(x) = \sum_{\nu=0}^\infty \sum_{j=0}^\nu S(j, \nu)$. -/
theorem G_eq_tsum_sum_S {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {x : ℝ} (hx : |x| < Real.sqrt 2 - 1) :
    G n a x = ∑' ν : ℕ, ∑ j ∈ range (ν + 1), S n a x j ν := by
  have hx1 : |x| < 1 := abs_lt_one_of_lt_sqrt_two_sub_one hx
  have hCM := (sum_sin_div_eq_G hn a hx1).symm
  have hgeom : ∀ k ∈ range n,
      HasSum (fun ν : ℕ ↦
        Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
          (-x) ^ ν * (x - 2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) ^ ν)
        (Real.sin (a + 2 * (k : ℝ) * Real.pi / n) /
          (1 + x ^ 2 - 2 * x * Real.cos (a + 2 * (k : ℝ) * Real.pi / n))) := by
    intro k _
    have hz : |- (x * (x - 2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)))| < 1 := by
      rw [abs_neg]
      exact abs_x_mul_sub_two_cos_lt_one hx _
    have hs := (hasSum_geometric_of_abs_lt_one hz).mul_left
      (Real.sin (a + 2 * (k : ℝ) * Real.pi / n))
    refine hs.congr_fun (fun ν ↦ ?_) |>.trans_eq ?_
    · rw [mul_assoc, ← mul_pow, show -(x * (x - 2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n))) =
        (-x) * (x - 2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) by ring, mul_pow, mul_assoc]
    · rw [div_eq_mul_inv]
      congr 2
      ring
  have hsum_k := hasSum_sum hgeom
  have hrow : ∀ ν : ℕ,
      (∑ k ∈ range n, Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
        (-x) ^ ν * (x - 2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) ^ ν) =
        ∑ j ∈ range (ν + 1), S n a x j ν := by
    intro ν
    have hexp : ∀ k ∈ range n,
        Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
          (-x) ^ ν * (x - 2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) ^ ν =
          ∑ j ∈ range (ν + 1),
            (-1 : ℝ) ^ j * (ν.choose j : ℝ) * 2 ^ (ν - j) * x ^ (ν + j) *
              (Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
                Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (ν - j)) := by
      intro k _
      rw [sub_eq_add_neg, add_pow, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ ν := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h1 : (-x) ^ ν = (-1 : ℝ) ^ ν * x ^ ν := by rw [neg_eq_neg_one_mul, mul_pow]
      have h2 : (-2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) ^ (ν - j) =
          (-1 : ℝ) ^ (ν - j) * 2 ^ (ν - j) *
            Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (ν - j) := by
        rw [show -2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n) =
          (-1 : ℝ) * (2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) by ring,
          mul_pow, mul_pow, ← mul_assoc]
      have hneg : (-1 : ℝ) ^ ν * (-1 : ℝ) ^ (ν - j) = (-1 : ℝ) ^ j := by
        rw [← pow_add, show ν + (ν - j) = 2 * (ν - j) + j by omega, pow_add,
          pow_mul, neg_one_sq, one_pow, one_mul]
      rw [show -(2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n)) =
        -2 * Real.cos (a + 2 * (k : ℝ) * Real.pi / n) by ring, h1, h2]
      calc Real.sin (a + 2 * (k : ℝ) * Real.pi / n) * ((-1 : ℝ) ^ ν * x ^ ν) *
            (x ^ j * ((-1 : ℝ) ^ (ν - j) * 2 ^ (ν - j) *
              Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (ν - j)) * (ν.choose j : ℝ))
          = ((-1 : ℝ) ^ ν * (-1 : ℝ) ^ (ν - j)) * (ν.choose j : ℝ) * 2 ^ (ν - j) *
              (x ^ ν * x ^ j) * (Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
                Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (ν - j)) := by ring
        _ = (-1 : ℝ) ^ j * (ν.choose j : ℝ) * 2 ^ (ν - j) * x ^ (ν + j) *
              (Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
                Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (ν - j)) := by
              rw [hneg, ← pow_add]
    rw [sum_congr rfl hexp, sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [S_def, ← mul_sum]
  rw [hCM, ← (hsum_k.congr_fun (fun ν ↦ (hrow ν).symm)).tsum_eq]

/-- Even-diagonal sum of `S`: for all `m n : ℕ` and `a x : ℝ`,
$\sum_{j=0}^m S(j, 2m - j) = (-1)^m A_{m,n}(a) x^{2m}$. -/
theorem sum_S_even (m n : ℕ) (a x : ℝ) :
    ∑ j ∈ range (m + 1), S n a x j (2 * m - j) = (-1 : ℝ) ^ m * A m n a * x ^ (2 * m) := by
  rw [A_def, mul_sum, sum_mul]
  refine (Finset.sum_range_reflect (fun j ↦ S n a x j (2 * m - j)) (m + 1)).symm.trans ?_
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h1 : m + 1 - 1 - j = m - j := by omega
  rw [h1, S_def]
  have hsub1 : 2 * m - (m - j) = m + j := by omega
  have hsub2 : m + j - (m - j) = 2 * j := by omega
  have hadd : m + j + (m - j) = 2 * m := by omega
  rw [hsub1, hsub2, hadd]
  have hchoose : (m + j).choose (m - j) = (m + j).choose (2 * j) := by
    rw [← Nat.choose_symm (by omega : m - j ≤ m + j)]
    congr 1
  rw [hchoose]
  have hneg4 : (-1 : ℝ) ^ m * (-4 : ℝ) ^ j = (-1 : ℝ) ^ (m - j) * (2 : ℝ) ^ (2 * j) := by
    rw [show (-4 : ℝ) = (-1 : ℝ) * 2 ^ 2 by norm_num, mul_pow, ← pow_mul]
    have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (m - j) := by
      rw [← pow_add, show m + j = (m - j) + 2 * j by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    rw [← mul_assoc, hpow]
  calc (-1 : ℝ) ^ (m - j) * ((m + j).choose (2 * j) : ℝ) * (2 : ℝ) ^ (2 * j) * x ^ (2 * m) *
        ∑ k ∈ range n,
          Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
            Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j)
      = ((-1 : ℝ) ^ (m - j) * (2 : ℝ) ^ (2 * j)) * ((m + j).choose (2 * j) : ℝ) *
          (∑ k ∈ range n,
            Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
              Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j)) * x ^ (2 * m) := by ring
    _ = (-1 : ℝ) ^ m * ((-4 : ℝ) ^ j * ((m + j).choose (2 * j) : ℝ) *
          ∑ k ∈ range n,
            Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
              Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j)) * x ^ (2 * m) := by
          rw [← hneg4]; ring

/-- Odd-diagonal sum of `S`: for all `m n : ℕ` and `a x : ℝ`,
$\sum_{j=0}^m S(j, 2m + 1 - j) = 2 (-1)^m B_{m,n}(a) x^{2m+1}$. -/
theorem sum_S_odd (m n : ℕ) (a x : ℝ) :
    ∑ j ∈ range (m + 1), S n a x j (2 * m + 1 - j) =
      2 * (-1 : ℝ) ^ m * B m n a * x ^ (2 * m + 1) := by
  rw [B_def, mul_sum, sum_mul]
  refine (Finset.sum_range_reflect (fun j ↦ S n a x j (2 * m + 1 - j)) (m + 1)).symm.trans ?_
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have h1 : m + 1 - 1 - j = m - j := by omega
  rw [h1, S_def]
  have hsub1 : 2 * m + 1 - (m - j) = m + j + 1 := by omega
  have hsub2 : m + j + 1 - (m - j) = 2 * j + 1 := by omega
  have hadd : m + j + 1 + (m - j) = 2 * m + 1 := by omega
  rw [hsub1, hsub2, hadd]
  have hchoose : (m + j + 1).choose (m - j) = (m + j + 1).choose (2 * j + 1) := by
    rw [← Nat.choose_symm (by omega : m - j ≤ m + j + 1)]
    congr 1
  rw [hchoose]
  have hneg4 : 2 * (-1 : ℝ) ^ m * (-4 : ℝ) ^ j =
      (-1 : ℝ) ^ (m - j) * (2 : ℝ) ^ (2 * j + 1) := by
    rw [show (-4 : ℝ) = (-1 : ℝ) * 2 ^ 2 by norm_num, mul_pow, ← pow_mul, pow_succ]
    have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ j = (-1 : ℝ) ^ (m - j) := by
      rw [← pow_add, show m + j = (m - j) + 2 * j by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    calc 2 * (-1 : ℝ) ^ m * ((-1 : ℝ) ^ j * 2 ^ (2 * j))
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ j) * (2 ^ (2 * j) * 2) := by ring
      _ = (-1 : ℝ) ^ (m - j) * (2 ^ (2 * j) * 2) := by rw [hpow]
  calc (-1 : ℝ) ^ (m - j) * ((m + j + 1).choose (2 * j + 1) : ℝ) * (2 : ℝ) ^ (2 * j + 1) *
        x ^ (2 * m + 1) *
        ∑ k ∈ range n,
          Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
            Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1)
      = ((-1 : ℝ) ^ (m - j) * (2 : ℝ) ^ (2 * j + 1)) * ((m + j + 1).choose (2 * j + 1) : ℝ) *
          (∑ k ∈ range n,
            Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
              Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1)) * x ^ (2 * m + 1) := by
          ring
    _ = 2 * (-1 : ℝ) ^ m * ((-4 : ℝ) ^ j * ((m + j + 1).choose (2 * j + 1) : ℝ) *
          ∑ k ∈ range n,
            Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
              Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (2 * j + 1)) * x ^ (2 * m + 1) := by
          rw [← hneg4]; ring

/-! ### Power series expansion of `G_{n,a}` in terms of `A_{m,n}` and `B_{m,n}` -/

private noncomputable def coeffAB (n : ℕ) (a : ℝ) (p : ℕ) : ℝ :=
  if Even p then (-1 : ℝ) ^ (p / 2) * A (p / 2) n a else 2 * (-1 : ℝ) ^ (p / 2) * B (p / 2) n a

private def diagEquiv : (Σ ν : ℕ, Fin (ν + 1)) ≃ (Σ p : ℕ, Fin (p / 2 + 1)) where
  toFun q := ⟨q.1 + q.2.1, ⟨q.2.1, by have := q.2.isLt; omega⟩⟩
  invFun r := ⟨r.1 - r.2.1, ⟨r.2.1, by have := r.2.isLt; omega⟩⟩
  left_inv q := by
    rcases q with ⟨ν, ⟨j, hj⟩⟩
    exact Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)
  right_inv r := by
    rcases r with ⟨p, ⟨j, hj⟩⟩
    exact Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl)

private lemma sum_S_diag (p n : ℕ) (a x : ℝ) :
    ∑ j : Fin (p / 2 + 1), S n a x j (p - j) = coeffAB n a p * x ^ p := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ S n a x j (p - j)), coeffAB]
  rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
  · simp only [even_two, Even.mul_right, ↓reduceIte, show 2 * m / 2 = m by omega]
    exact sum_S_even m n a x
  · have hnot : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    simp only [hnot, ↓reduceIte, show (2 * m + 1) / 2 = m by omega]
    exact sum_S_odd m n a x

private lemma sqrt_two_sub_one_pos : 0 < Real.sqrt 2 - 1 := by
  rw [sub_pos, Real.lt_sqrt (by norm_num)]
  norm_num

/-- For `1 ≤ n`, `G n a` admits the power series around `0` of radius `√2 - 1` whose even and
odd coefficients are given by `A_{m,n}(a)` and `B_{m,n}(a)`. -/
theorem hasFPowerSeriesOnBall_G_AB {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    HasFPowerSeriesOnBall (G n a)
      (FormalMultilinearSeries.ofScalars ℝ fun p ↦
        if Even p then (-1 : ℝ) ^ (p / 2) * A (p / 2) n a
        else 2 * (-1 : ℝ) ^ (p / 2) * B (p / 2) n a)
      0 (ENNReal.ofReal (Real.sqrt 2 - 1)) := by
  change HasFPowerSeriesOnBall (G n a) (FormalMultilinearSeries.ofScalars ℝ (coeffAB n a)) 0
    (ENNReal.ofReal (Real.sqrt 2 - 1))
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_,
    ENNReal.ofReal_pos.mpr sqrt_two_sub_one_pos, fun {y} hy ↦ ?_⟩
  · have hρ_lt : (ρ : ℝ) < Real.sqrt 2 - 1 := by
      rw [← ENNReal.ofReal_coe_nnreal] at hρ
      exact (ENNReal.ofReal_lt_ofReal_iff sqrt_two_sub_one_pos).mp hρ
    have hρ_abs : |(ρ : ℝ)| < Real.sqrt 2 - 1 := by
      simpa [abs_of_nonneg (NNReal.coe_nonneg ρ)] using hρ_lt
    have hsum_abs : Summable fun r : Σ p : ℕ, Fin (p / 2 + 1) ↦
        (((r.1 - r.2.1).choose r.2.1 : ℝ) * 2 ^ (r.1 - r.2.1 - r.2.1) *
          (ρ : ℝ) ^ r.1 * (n : ℝ)) := by
      have h := (diagEquiv.symm.summable_iff).mpr (summable_S_abs_sigma n hρ_abs)
      refine h.congr fun r ↦ ?_
      have hr : r.2.1 ≤ r.1 := by have := r.2.isLt; omega
      simp only [Function.comp_apply, diagEquiv, Equiv.coe_fn_symm_mk]
      rw [abs_of_nonneg (NNReal.coe_nonneg ρ), Nat.sub_add_cancel hr]
    have hsum_p : Summable fun p : ℕ ↦
        ∑' j : Fin (p / 2 + 1),
          (((p - j.1).choose j.1 : ℝ) * 2 ^ (p - j.1 - j.1) * (ρ : ℝ) ^ p * (n : ℝ)) :=
      hsum_abs.sigma
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    refine hsum_p.of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
    have hS_bound : |coeffAB n a p * (ρ : ℝ) ^ p| ≤
        ∑ j : Fin (p / 2 + 1),
          (((p - j.1).choose j.1 : ℝ) * 2 ^ (p - j.1 - j.1) * (ρ : ℝ) ^ p * (n : ℝ)) := by
      rw [← sum_S_diag p n a ρ]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
      have hj_le : j.1 ≤ p := by have := j.isLt; omega
      rw [S_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity),
        Nat.sub_add_cancel hj_le, abs_pow, abs_of_nonneg (NNReal.coe_nonneg ρ)]
      have hsum_le : |∑ k ∈ range n,
          Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
            Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (p - j.1 - j.1)| ≤ (n : ℝ) := by
        calc |∑ k ∈ range n, Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
              Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (p - j.1 - j.1)|
            ≤ ∑ k ∈ range n, |Real.sin (a + 2 * (k : ℝ) * Real.pi / n) *
                Real.cos (a + 2 * (k : ℝ) * Real.pi / n) ^ (p - j.1 - j.1)| :=
                abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ range n, (1 : ℝ) := by
              refine sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_pow]
              calc |Real.sin (a + 2 * (k : ℝ) * Real.pi / n)| *
                    |Real.cos (a + 2 * (k : ℝ) * Real.pi / n)| ^ (p - j.1 - j.1)
                  ≤ 1 * 1 ^ (p - j.1 - j.1) := by
                      gcongr
                      · exact Real.abs_sin_le_one _
                      · exact Real.abs_cos_le_one _
                _ = 1 := by simp
          _ = (n : ℝ) := by simp
      gcongr
    rw [abs_mul, abs_pow, abs_of_nonneg (NNReal.coe_nonneg ρ)] at hS_bound
    simpa [tsum_fintype] using hS_bound
  · rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff sqrt_two_sub_one_pos] at hy
    rw [zero_add]
    have hsigma : Summable fun q : Σ ν : ℕ, Fin (ν + 1) ↦ S n a y q.2 q.1 :=
      summable_S_sigma n a hy
    have hG : HasSum (fun ν : ℕ ↦ ∑ j : Fin (ν + 1), S n a y j ν) (G n a y) := by
      have hG_eq := G_eq_tsum_sum_S hn a hy
      have hrow : Summable fun ν : ℕ ↦ ∑ j : Fin (ν + 1), S n a y j ν := by
        simpa [tsum_fintype] using hsigma.sigma
      have htsum : ∑' ν : ℕ, ∑ j : Fin (ν + 1), S n a y j ν = G n a y := by
        rw [tsum_congr fun ν ↦ Fin.sum_univ_eq_sum_range (fun j ↦ S n a y j ν) (ν + 1)]
        exact hG_eq.symm
      rw [← htsum]
      exact hrow.hasSum
    have hsigma_hasSum : HasSum (fun q : Σ ν : ℕ, Fin (ν + 1) ↦ S n a y q.2 q.1) (G n a y) :=
      HasSum.sigma_of_hasSum (f := fun q : Σ ν : ℕ, Fin (ν + 1) ↦ S n a y q.2 q.1)
        (g := fun ν ↦ ∑ j : Fin (ν + 1), S n a y j ν) hG
        (fun ν ↦ hasSum_fintype fun j : Fin (ν + 1) ↦ S n a y j ν) hsigma
    have hdiag : HasSum (fun r : Σ p : ℕ, Fin (p / 2 + 1) ↦ S n a y r.2 (r.1 - r.2)) (G n a y) := by
      refine (diagEquiv.hasSum_iff (f := fun r : Σ p : ℕ, Fin (p / 2 + 1) ↦
        S n a y r.2 (r.1 - r.2))).mp ?_
      refine hsigma_hasSum.congr_fun fun q ↦ ?_
      simp [diagEquiv]
    have hp : HasSum (fun p : ℕ ↦ ∑ j : Fin (p / 2 + 1), S n a y j (p - j)) (G n a y) :=
      hdiag.sigma fun p ↦ hasSum_fintype fun j : Fin (p / 2 + 1) ↦ S n a y j (p - j)
    refine hp.congr_fun fun p ↦ ?_
    rw [sum_S_diag, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Explicit even-and-odd series expansion of `G n a x` for `1 ≤ n` and `|x| < √2 - 1`:
$G_{n,a}(x) = \sum_{m=0}^\infty (-1)^m A_{m,n}(a) x^{2m} +
\sum_{m=0}^\infty 2 (-1)^m B_{m,n}(a) x^{2m+1}$. -/
theorem G_eq_tsum_A_add_tsum_B {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {x : ℝ}
    (hx : |x| < Real.sqrt 2 - 1) :
    G n a x =
      (∑' m : ℕ, (-1 : ℝ) ^ m * A m n a * x ^ (2 * m)) +
        ∑' m : ℕ, 2 * (-1 : ℝ) ^ m * B m n a * x ^ (2 * m + 1) := by
  have hx_ball : x ∈ Metric.eball 0 (ENNReal.ofReal (Real.sqrt 2 - 1)) := by
    rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff sqrt_two_sub_one_pos]
    exact hx
  have hsum : HasSum (fun p : ℕ ↦ coeffAB n a p * x ^ p) (G n a x) := by
    have h := (hasFPowerSeriesOnBall_G_AB hn a).hasSum hx_ball
    rw [zero_add] at h
    refine h.congr_fun fun p ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, coeffAB]
  have hinj_even : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by
    dsimp only at h; omega
  have hinj_odd : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by
    dsimp only at h; omega
  have hs_even : Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m * A m n a * x ^ (2 * m)) := by
    refine (hsum.summable.comp_injective hinj_even).congr fun m ↦ ?_
    simp [Function.comp_apply, coeffAB, show 2 * m / 2 = m by omega]
  have hs_odd : Summable (fun m : ℕ ↦ 2 * (-1 : ℝ) ^ m * B m n a * x ^ (2 * m + 1)) := by
    refine (hsum.summable.comp_injective hinj_odd).congr fun m ↦ ?_
    have hnot : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    simp [Function.comp_apply, coeffAB, hnot, show (2 * m + 1) / 2 = m by omega]
  have hEven : HasSum (fun p : ℕ ↦ if Even p then coeffAB n a p * x ^ p else 0)
      (∑' m : ℕ, (-1 : ℝ) ^ m * A m n a * x ^ (2 * m)) := by
    refine (hinj_even.hasSum_iff fun p hp ↦ ?_).mp (hs_even.hasSum.congr_fun fun m ↦ ?_)
    · split_ifs with he
      · rcases he with ⟨m, rfl⟩
        exact absurd ⟨m, by dsimp only; omega⟩ hp
      · rfl
    · simp [Function.comp_apply, coeffAB, show 2 * m / 2 = m by omega]
  have hOdd : HasSum (fun p : ℕ ↦ if Even p then 0 else coeffAB n a p * x ^ p)
      (∑' m : ℕ, 2 * (-1 : ℝ) ^ m * B m n a * x ^ (2 * m + 1)) := by
    refine (hinj_odd.hasSum_iff fun p hp ↦ ?_).mp (hs_odd.hasSum.congr_fun fun m ↦ ?_)
    · split_ifs with he
      · rfl
      · rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
        · exact absurd ⟨m, by omega⟩ he
        · exact absurd ⟨m, rfl⟩ hp
    · have hnot : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
      simp [Function.comp_apply, coeffAB, hnot, show (2 * m + 1) / 2 = m by omega]
  have hAdd : HasSum (fun p : ℕ ↦ coeffAB n a p * x ^ p)
      ((∑' m : ℕ, (-1 : ℝ) ^ m * A m n a * x ^ (2 * m)) +
        ∑' m : ℕ, 2 * (-1 : ℝ) ^ m * B m n a * x ^ (2 * m + 1)) := by
    refine (hEven.add hOdd).congr_fun fun p ↦ ?_
    split_ifs <;> simp
  exact hsum.unique hAdd

/-- Even-order Taylor coefficient formula for `G n a`: for `1 ≤ n`,
$A_{m,n}(a) = (-1)^m \frac{G_{n,a}^{(2m)}(0)}{(2m)!}$. -/
theorem A_eq_iteratedDeriv_G {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (a : ℝ) :
    A m n a = (-1 : ℝ) ^ m * iteratedDeriv (2 * m) (G n a) 0 / ((2 * m).factorial : ℝ) := by
  have hf := hasFPowerSeriesOnBall_G_AB hn a
  have h0 : ‖(0 : ℝ)‖ₑ < ENNReal.ofReal (Real.sqrt 2 - 1) := by
    simpa using ENNReal.ofReal_pos.mpr sqrt_two_sub_one_pos
  have hderiv := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow h0 (2 * m)
  rw [hderiv, tsum_eq_single (2 * m)]
  · have hfac : (2 * m).descFactorial (2 * m) = (2 * m).factorial := Nat.descFactorial_self _
    have hne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp only [Nat.sub_self, pow_zero, mul_one, hfac, even_two, Even.mul_right, ↓reduceIte,
      show 2 * m / 2 = m by omega]
    field_simp [hne]
    rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow, mul_one]
  · intro k hk
    rcases hk.lt_or_gt with hk_lt | hk_gt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk_lt, Nat.cast_zero, zero_mul, zero_mul]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hk_gt)]

/-- Odd-order Taylor coefficient formula for `G n a`: for `1 ≤ n`,
$B_{m,n}(a) = (-1)^m \frac{G_{n,a}^{(2m+1)}(0)}{2(2m+1)!}$. -/
theorem B_eq_iteratedDeriv_G {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (a : ℝ) :
    B m n a =
      (-1 : ℝ) ^ m * iteratedDeriv (2 * m + 1) (G n a) 0 / (2 * ((2 * m + 1).factorial : ℝ)) := by
  have hf := hasFPowerSeriesOnBall_G_AB hn a
  have h0 : ‖(0 : ℝ)‖ₑ < ENNReal.ofReal (Real.sqrt 2 - 1) := by
    simpa using ENNReal.ofReal_pos.mpr sqrt_two_sub_one_pos
  have hderiv := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow h0 (2 * m + 1)
  rw [hderiv, tsum_eq_single (2 * m + 1)]
  · have hfac : (2 * m + 1).descFactorial (2 * m + 1) = (2 * m + 1).factorial :=
      Nat.descFactorial_self _
    have hne : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnot : ¬ Even (2 * m + 1) := Nat.not_even_two_mul_add_one m
    simp only [Nat.sub_self, pow_zero, mul_one, hfac, hnot, ↓reduceIte,
      show (2 * m + 1) / 2 = m by omega]
    field_simp [hne]
    rw [← pow_mul, mul_comm m 2, pow_mul, neg_one_sq, one_pow]
    ring
  · intro k hk
    rcases hk.lt_or_gt with hk_lt | hk_gt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk_lt, Nat.cast_zero, zero_mul, zero_mul]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hk_gt)]

/-! ### Fourier–Taylor series of `G_{n,a}` on `|x| < 1` and its derivatives at `0` -/

private lemma hasSum_G_sin {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ ↦ (n : ℝ) * Real.sin ((j + 1 : ℕ) * n * a) * x ^ (n * (j + 1) - 1))
      (G n a x) := by
  have hx_pow : |x ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (Nat.pos_iff_ne_zero.mp hn)
  have hpred := (hasSum_sin_mul_pow_pred (n * a) hx_pow).mul_left ((n : ℝ) * x ^ (n - 1))
  refine hpred.congr_fun (fun j ↦ ?_) |>.trans_eq ?_
  · have hexp : n - 1 + n * j = n * (j + 1) - 1 := by
      rw [Nat.mul_succ]
      omega
    rw [← pow_mul, ← mul_assoc ((j + 1 : ℕ) : ℝ) n a,
      show ((n : ℝ) * x ^ (n - 1)) * (Real.sin ((j + 1 : ℕ) * n * a) * x ^ (n * j)) =
        (n : ℝ) * Real.sin ((j + 1 : ℕ) * n * a) * (x ^ (n - 1) * x ^ (n * j)) by ring,
      ← pow_add, hexp]
  · rw [G_def, ← pow_mul, show n * 2 = 2 * n by ring, mul_div_assoc']

/-- Fourier–Taylor series expansion of $G_{n,a}(x)$ for `1 ≤ n` and `|x| < 1`:
$G_{n,a}(x) = \sum_{k=1}^\infty n \sin(kna) x^{nk-1}$. -/
theorem G_eq_tsum_sin_mul_pow {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    G n a x = ∑' k : ℕ, (n : ℝ) * Real.sin ((k + 1 : ℕ) * n * a) * x ^ (n * (k + 1) - 1) :=
  (hasSum_G_sin hn a hx).tsum_eq.symm

/-- For `1 ≤ n`, `G n a` admits the power series around `0` of radius `1` whose `p`-th coefficient
is `n * sin((p + 1) * a)` when `n ∣ (p + 1)` and `0` otherwise. -/
theorem hasFPowerSeriesOnBall_G_sin {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    HasFPowerSeriesOnBall (G n a)
      (FormalMultilinearSeries.ofScalars ℝ fun p ↦
        if n ∣ (p + 1) then (n : ℝ) * Real.sin ((p + 1 : ℕ) * a) else 0)
      0 1 := by
  refine ⟨?_, zero_lt_one, fun {y} hy ↦ ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ (n : ℝ) (r := 1) fun p ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one, Real.norm_eq_abs]
    split_ifs
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_sin_le_one _)
    · simp [Nat.cast_nonneg]
  · rw [mem_eball_zero_iff, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hy
    rw [zero_add]
    have hG := hasSum_G_sin hn a hy
    have hinj : Function.Injective (fun j : ℕ ↦ n * (j + 1) - 1) := by
      intro j₁ j₂ hj
      dsimp only at hj
      have h1 : 1 ≤ n * (j₁ + 1) := Nat.succ_le_of_lt (Nat.mul_pos hn (Nat.succ_pos j₁))
      have h2 : 1 ≤ n * (j₂ + 1) := Nat.succ_le_of_lt (Nat.mul_pos hn (Nat.succ_pos j₂))
      have heq : n * (j₁ + 1) = n * (j₂ + 1) := by omega
      exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hn heq)
    have hreidx : HasSum (fun p : ℕ ↦
        (if n ∣ (p + 1) then (n : ℝ) * Real.sin ((p + 1 : ℕ) * a) else 0) * y ^ p) (G n a y) := by
      refine (hinj.hasSum_iff fun p hp ↦ ?_).mp (hG.congr_fun fun j ↦ ?_)
      · split_ifs with h
        · rcases h with ⟨k, hk⟩
          have hk_pos : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · simp at hk
            · exact hk0
          refine absurd ⟨k - 1, ?_⟩ hp
          dsimp only
          rw [show (k - 1 + 1) = k by omega, ← hk]
          exact Nat.add_sub_cancel p 1
        · exact zero_mul _
      · dsimp only [Function.comp_apply]
        have h1 : 1 ≤ n * (j + 1) := Nat.succ_le_of_lt (Nat.mul_pos hn (Nat.succ_pos j))
        have hsub : n * (j + 1) - 1 + 1 = n * (j + 1) := Nat.sub_add_cancel h1
        rw [hsub]
        split_ifs with hdvd
        · have harg : (((n * (j + 1) : ℕ) : ℝ) * a) = (j + 1 : ℕ) * n * a := by
            push_cast; ring
          rw [harg]
        · exact absurd ⟨j + 1, rfl⟩ hdvd
    refine hreidx.congr_fun fun p ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Vanishing of iterated derivatives of `G n a` at `0`: if `1 ≤ n` and `¬ n ∣ (p + 1)`,
then `iteratedDeriv p (G n a) 0 = 0`. -/
theorem iteratedDeriv_G_zero_of_not_dvd {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {p : ℕ}
    (hp : ¬ n ∣ (p + 1)) :
    iteratedDeriv p (G n a) 0 = 0 := by
  have hf := hasFPowerSeriesOnBall_G_sin hn a
  have hderiv := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (by rw [eNorm_zero]; exact zero_lt_one) p
  rw [hderiv, tsum_eq_single p]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    simp only [hp, ↓reduceIte, mul_zero]
  · intro q hq
    rcases hq.lt_or_gt with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, zero_mul]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

/-- Evaluation of iterated derivatives of `G n a` at `0`: if `1 ≤ n` and `p + 1 = n * k`,
then $G_{n,a}^{(p)}(0) = p! n \sin(kna)$. -/
theorem iteratedDeriv_G_zero_of_eq_mul_sub_one {n : ℕ} (hn : 1 ≤ n) (a : ℝ) {p k : ℕ}
    (hpk : p + 1 = n * k) :
    iteratedDeriv p (G n a) 0 = (p.factorial : ℝ) * n * Real.sin (k * n * a) := by
  have hf := hasFPowerSeriesOnBall_G_sin hn a
  have hderiv := hf.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (by rw [eNorm_zero]; exact zero_lt_one) p
  rw [hderiv, tsum_eq_single p]
  · have hdvd : n ∣ (p + 1) := ⟨k, hpk⟩
    rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self]
    simp only [hdvd, ↓reduceIte]
    have harg : ((p + 1 : ℕ) : ℝ) * a = (k : ℝ) * n * a := by
      rw [hpk]
      push_cast
      ring
    rw [harg]
    ring
  · intro q hq
    rcases hq.lt_or_gt with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul, zero_mul]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hgt)]

/-! ### Main theorem (first proof, Cases 1–4) -/

/-- Closed-form evaluation of `A m n a` via generating functions: if `1 ≤ n` and
`2 * m + 1 ≡ 0 [MOD n]`, then $A_{m,n}(a) = (-1)^m n \sin((2m + 1) a)$. -/
theorem theorem_part_i_firstProof (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (hmod : 2 * m + 1 ≡ 0 [MOD n]) :
    A m n a = (-1 : ℝ) ^ m * n * Real.sin ((2 * m + 1 : ℕ) * a) := by
  rcases Nat.modEq_zero_iff_dvd.mp hmod with ⟨k, hk⟩
  rw [A_eq_iteratedDeriv_G hn m a, iteratedDeriv_G_zero_of_eq_mul_sub_one hn a hk]
  have hne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have harg : (k : ℝ) * n * a = ((2 * m + 1 : ℕ) : ℝ) * a := by
    rw [mul_comm (k : ℝ) n, ← Nat.cast_mul, ← hk]
  rw [harg]
  field_simp [hne]

/-- Vanishing of `A m n a` via generating functions: if `1 ≤ n` and
`¬ (2 * m + 1 ≡ 0 [MOD n])`, then $A_{m,n}(a) = 0$. -/
theorem theorem_part_ii_firstProof (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (hmod : ¬ 2 * m + 1 ≡ 0 [MOD n]) :
    A m n a = 0 := by
  have hndvd : ¬ n ∣ (2 * m + 1) := fun hdvd ↦ hmod (Nat.modEq_zero_iff_dvd.mpr hdvd)
  rw [A_eq_iteratedDeriv_G hn m a, iteratedDeriv_G_zero_of_not_dvd hn a hndvd]
  simp

/-- Closed-form evaluation of `B m n a` via generating functions: if `1 ≤ n` and
`2 * (m + 1) ≡ 0 [MOD n]`, then $B_{m,n}(a) = (-1)^m \frac{n}{2} \sin(2(m + 1) a)$. -/
theorem theorem_part_iii_firstProof (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (hmod : 2 * (m + 1) ≡ 0 [MOD n]) :
    B m n a = (-1 : ℝ) ^ m * ((n : ℝ) / 2) * Real.sin ((2 * (m + 1) : ℕ) * a) := by
  rcases Nat.modEq_zero_iff_dvd.mp hmod with ⟨k, hk⟩
  have hpk : (2 * m + 1) + 1 = n * k := by omega
  rw [B_eq_iteratedDeriv_G hn m a, iteratedDeriv_G_zero_of_eq_mul_sub_one hn a hpk]
  have hne : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have harg : (k : ℝ) * n * a = ((2 * (m + 1) : ℕ) : ℝ) * a := by
    rw [mul_comm (k : ℝ) n, ← Nat.cast_mul, ← hk]
  rw [harg]
  field_simp [hne]

/-- Vanishing of `B m n a` via generating functions: if `1 ≤ n` and
`¬ (2 * (m + 1) ≡ 0 [MOD n])`, then $B_{m,n}(a) = 0$. -/
theorem theorem_part_iv_firstProof (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (a : ℝ)
    (hmod : ¬ 2 * (m + 1) ≡ 0 [MOD n]) :
    B m n a = 0 := by
  have hndvd : ¬ n ∣ ((2 * m + 1) + 1) := by
    intro hdvd
    rw [show (2 * m + 1) + 1 = 2 * (m + 1) by omega] at hdvd
    exact hmod (Nat.modEq_zero_iff_dvd.mpr hdvd)
  rw [B_eq_iteratedDeriv_G hn m a, iteratedDeriv_G_zero_of_not_dvd hn a hndvd]
  simp

end Papers.arxiv_2212_14841
