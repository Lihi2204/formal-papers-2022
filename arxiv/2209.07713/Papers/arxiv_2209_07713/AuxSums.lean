module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Zhitai Li, Dennis Stanton,
   Ting Xue, Ae Ja Yee, "The Ariki--Koike algebras and Rogers--Ramanujan type partitions",
   arXiv:2209.07713, https://arxiv.org/abs/2209.07713, DOI:
   https://doi.org/10.1007/s10801-024-01340-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.QGauss
public import PaperLib.NumberTheory.QSeries.A2Bailey
import PaperLib.Analysis.QCalculus.AnalyticBailey
import Mathlib.Algebra.Polynomial.Roots
import Papers.arxiv_2209_07713.WellPoisedPhi21

/-!
# Closed-Form Evaluation of the Finite Convolution Sums $S_{1,M}$ and $S_{2,M}$

This module defines the finite $q$-series convolution sums $S_{1,M}$ and $S_{2,M}$ introduced in
Section 4.2 of `arXiv:2209.07713`, rewrites them as terminating well-poised ${}_2\phi_1$ series,
evaluates them over $\mathbb{C}$ via `phi21_wellPoised_eval`, and transfers the resulting rational
identities to arbitrary fields and normed fields under standard Lean axioms.

## Main declarations

- `auxS1`, `auxS2`, `auxS2_eq_sum_range_succ_invQPoch`: the finite sums $S_{1,M}(q)$ and
  $S_{2,M}(q)$ over any field.
- `auxS1_eq_phi21`, `auxS2_eq_phi21`: terminating well-poised ${}_2\phi_1$ representations.
- `auxS1_eval_of_qPochhammer_ne_zero`, `auxS2_eval_of_qPochhammer_ne_zero`,
  `auxS2_eq_auxS1_of_qPochhammer_ne_zero`: closed-form evaluations over any field when
  $(q; q)_{2M} \ne 0$.
- `auxS1_eval`, `auxS2_eval`, `auxS2_eq_auxS1`: closed-form evaluations over any normed field when
  $\lVert q \rVert < 1$.

## Source correspondence

- `main.tex` Section 4.2 (`lines 1059–1099`), equations defining
  $S_{1,M}$, $S_{2,M}$, and proving $S_{1,M} = S_{2,M} =
  \frac{q^{M(M+3)/2} (-q; q)_{M-1}}{(q; q^2)_M (q; q)_M}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07713

open scoped BigOperators Polynomial

/-- First finite convolution sum $S_{1,M}(q) = \sum_{r+s=M} \frac{q^{r^2 + r + s^2 + 2s}}
{(q^2; q^2)_r (q; q^2)_r (q^2; q^2)_s (q; q^2)_s}$. -/
def auxS1 {K : Type*} [Field K] (M : ℕ) (q : K) : K :=
  ∑ r ∈ Finset.range (M + 1),
    q ^ (r ^ 2 + r + (M - r) ^ 2 + 2 * (M - r)) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) r *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r) *
        TauCeti.qPochhammer q (q ^ 2) (M - r))

/-- Definitional expansion of `auxS1`. -/
theorem auxS1_def {K : Type*} [Field K] (M : ℕ) (q : K) :
    auxS1 M q =
      ∑ r ∈ Finset.range (M + 1),
        q ^ (r ^ 2 + r + (M - r) ^ 2 + 2 * (M - r)) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) r *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r) *
            TauCeti.qPochhammer q (q ^ 2) (M - r)) := by
  rfl

/-- Second finite convolution sum $S_{2,M}(q) = \sum_{r+s=M, s \ge 1}
\frac{q^{r^2 + 2r + s^2 + s}}{(q^2; q^2)_r (q; q^2)_{r+1} (q^2; q^2)_{s-1} (q; q^2)_s}$. -/
def auxS2 {K : Type*} [Field K] (M : ℕ) (q : K) : K :=
  ∑ r ∈ Finset.range M,
    q ^ (r ^ 2 + 2 * r + (M - r) ^ 2 + (M - r)) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) (r + 1) *
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r - 1) *
        TauCeti.qPochhammer q (q ^ 2) (M - r))

/-- Definitional expansion of `auxS2`. -/
theorem auxS2_def {K : Type*} [Field K] (M : ℕ) (q : K) :
    auxS2 M q =
      ∑ r ∈ Finset.range M,
        q ^ (r ^ 2 + 2 * r + (M - r) ^ 2 + (M - r)) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) (r + 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r - 1) *
            TauCeti.qPochhammer q (q ^ 2) (M - r)) := by
  rfl

/-- Equivalence of `auxS2 M q` with the full $0 \le r \le M$ sum using
`QSeries.A2Bailey.invQPoch (q ^ 2) (M - r - 1)` to vanish at $r = M$. -/
theorem auxS2_eq_sum_range_succ_invQPoch {K : Type*} [Field K] (M : ℕ) (q : K) :
    auxS2 M q =
      ∑ r ∈ Finset.range (M + 1),
        q ^ (r ^ 2 + 2 * r + (M - r) ^ 2 + (M - r)) *
          QSeries.A2Bailey.invQPoch (q ^ 2) ((M : ℤ) - r - 1) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) (r + 1) *
            TauCeti.qPochhammer q (q ^ 2) (M - r)) := by
  rw [auxS2_def, Finset.sum_range_succ,
    show ((M : ℤ) - (M : ℤ) - 1) = -1 by ring,
    QSeries.A2Bailey.invQPoch_of_neg (q ^ 2) (by omega), mul_zero, zero_div, add_zero]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrM : r < M := Finset.mem_range.mp hr
  have hcast : ((M : ℤ) - r - 1) = ((M - r - 1 : ℕ) : ℤ) := by omega
  rw [hcast, QSeries.A2Bailey.invQPoch_natCast]
  ring

private theorem qPochhammer_two_mul_add_one_self {R : Type*} [CommRing R] (q : R) (r : ℕ) :
    TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) (r + 1) =
      TauCeti.qPochhammer q q (2 * r + 1) := by
  have h2 := QCalculus.qPochhammer_two_mul q q r
  rw [← sq] at h2
  rw [TauCeti.qPochhammer_succ q q (2 * r), h2, TauCeti.qPochhammer_succ q (q ^ 2) r, ← pow_mul]
  ring

private theorem qPochhammer_self_ne_zero_of_le {K : Type*} [Field K] {q : K} {m n : ℕ}
    (hmn : m ≤ n) (hn : TauCeti.qPochhammer q q n ≠ 0) :
    TauCeti.qPochhammer q q m ≠ 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  intro hm0
  apply hn
  rw [TauCeti.qPochhammer_add, hm0, zero_mul]

/-- Terminating ${}_2\phi_1$ representation of `auxS1 M q`. -/
theorem auxS1_eq_phi21 {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : ℕ} {q : 𝕜}
    (hq0 : q ≠ 0) (hq2M : TauCeti.qPochhammer q q (2 * M) ≠ 0) :
    auxS1 M q =
      q ^ (M ^ 2 + 2 * M) /
          (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) M) *
        QCalculus.phi21 (q ^ (-(2 * M : ℤ))) (q ^ (1 - 2 * (M : ℤ))) q (q ^ 2) (q ^ (2 * M)) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have ha : q ^ (-(2 * M : ℤ)) = ((q ^ 2) ^ M)⁻¹ := by
    rw [← pow_mul, zpow_neg, show (2 * M : ℤ) = ((2 * M : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  rw [auxS1_def, ha, QCalculus.phi21_inv_pow_eq_sum_range hQ0 M, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hden_r : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) r =
      TauCeti.qPochhammer q q (2 * r) := by
    simpa [sq, mul_comm] using (QCalculus.qPochhammer_two_mul q q r).symm
  have hden_s : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r) *
      TauCeti.qPochhammer q (q ^ 2) (M - r) = TauCeti.qPochhammer q q (2 * (M - r)) := by
    simpa [sq, mul_comm] using (QCalculus.qPochhammer_two_mul q q (M - r)).symm
  have hden_M : TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) M =
      TauCeti.qPochhammer q q (2 * M) := by
    simpa [sq] using (QCalculus.qPochhammer_two_mul q q M).symm
  have hnum_r : TauCeti.qPochhammer (((q ^ 2) ^ M)⁻¹) (q ^ 2) r *
      TauCeti.qPochhammer (q ^ (1 - 2 * (M : ℤ))) (q ^ 2) r =
      TauCeti.qPochhammer ((q ^ (2 * M))⁻¹) q (2 * r) := by
    have hb : q ^ (1 - 2 * (M : ℤ)) = (q ^ (2 * M))⁻¹ * q := by
      rw [sub_eq_neg_add, zpow_add₀ hq0, zpow_one, zpow_neg,
        show (2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    rw [← pow_mul, hb, ← QCalculus.qPochhammer_two_mul ((q ^ (2 * M))⁻¹) q r]
  have h1 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) r *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r) * TauCeti.qPochhammer q (q ^ 2) (M - r) =
      TauCeti.qPochhammer q q (2 * r) * TauCeti.qPochhammer q q (2 * (M - r)) := by
    rw [mul_assoc (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * _), hden_r, hden_s]
  rw [hden_M, hnum_r, h1, hden_r]
  have hr_ne := qPochhammer_self_ne_zero_of_le (show 2 * r ≤ 2 * M by omega) hq2M
  have hs_ne := qPochhammer_self_ne_zero_of_le (show 2 * (M - r) ≤ 2 * M by omega) hq2M
  have hinv := QCalculus.qPochhammer_inv_pow_mul hq0 (show 2 * r ≤ 2 * M by omega)
  rw [show 2 * M - 2 * r = 2 * (M - r) by omega, pow_mul (-1 : 𝕜) 2 r, neg_one_sq, one_pow,
    one_mul] at hinv
  have hpow_eq : q ^ (r ^ 2 + r + (M - r) ^ 2 + 2 * (M - r)) * q ^ (2 * M * (2 * r)) =
      q ^ (M ^ 2 + 2 * M) * (q ^ (2 * M)) ^ r * q ^ (2 * r).choose 2 := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, M = r + s := ⟨M - r, by omega⟩
    rw [Nat.add_sub_cancel_left]
    cases r with
    | zero => simp
    | succ d =>
      have hge : d + 1 ≤ 2 * (d + 1) ^ 2 := by nlinarith
      have hch : (2 * (d + 1)).choose 2 = 2 * (d + 1) ^ 2 - (d + 1) := by
        rw [Nat.choose_two_right]
        have hdiv : 2 * (d + 1) * (2 * (d + 1) - 1) = 2 * ((d + 1) * (2 * d + 1)) := by
          rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega]; ring
        rw [hdiv, Nat.mul_div_right _ (by omega)]
        zify [hge]; ring
      rw [hch]
      zify [hge]; ring
  apply mul_right_cancel₀ (pow_ne_zero (2 * M * (2 * r)) hq0)
  have hgoal :
      q ^ (r ^ 2 + r + (M - r) ^ 2 + 2 * (M - r)) * TauCeti.qPochhammer q q (2 * M) *
          q ^ (2 * M * (2 * r)) =
        q ^ (M ^ 2 + 2 * M) * TauCeti.qPochhammer ((q ^ (2 * M))⁻¹) q (2 * r) *
          (q ^ (2 * M)) ^ r * TauCeti.qPochhammer q q (2 * (M - r)) *
          q ^ (2 * M * (2 * r)) := by
    calc q ^ (r ^ 2 + r + (M - r) ^ 2 + 2 * (M - r)) * TauCeti.qPochhammer q q (2 * M) *
            q ^ (2 * M * (2 * r))
        = (q ^ (r ^ 2 + r + (M - r) ^ 2 + 2 * (M - r)) * q ^ (2 * M * (2 * r))) *
            TauCeti.qPochhammer q q (2 * M) := by ring
      _ = q ^ (M ^ 2 + 2 * M) * (q ^ (2 * M)) ^ r *
            (q ^ (2 * r).choose 2 * TauCeti.qPochhammer q q (2 * M)) := by
          rw [hpow_eq]; ring
      _ = q ^ (M ^ 2 + 2 * M) * (q ^ (2 * M)) ^ r *
            (TauCeti.qPochhammer ((q ^ (2 * M))⁻¹) q (2 * r) *
              TauCeti.qPochhammer q q (2 * (M - r)) * q ^ (2 * M * (2 * r))) := by
          rw [← hinv]
      _ = _ := by ring
  have hfrac : ∀ (x y c d e f g h : 𝕜), y ≠ 0 → d ≠ 0 → f ≠ 0 →
      x * h * (d * f) = c * e * g * h * y → x / y * h = c / d * (e / f * g) * h :=
    fun x y c d e f g h hy hd hf heq ↦ by field_simp [hy, hd, hf]; linear_combination heq
  exact hfrac _ _ _ _ _ _ _ _ (mul_ne_zero hr_ne hs_ne) hq2M hr_ne
    (by linear_combination TauCeti.qPochhammer q q (2 * r) * hgoal)

/-- Terminating ${}_2\phi_1$ representation of `auxS2 M q` for $M \ge 1$. -/
theorem auxS2_eq_phi21 {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : ℕ}
    (hM : 1 ≤ M) {q : 𝕜} (hq0 : q ≠ 0) (hq2M : TauCeti.qPochhammer q q (2 * M) ≠ 0) :
    auxS2 M q =
      q ^ (M ^ 2 + M) /
          ((1 - q) * TauCeti.qPochhammer q (q ^ 2) M *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1)) *
        QCalculus.phi21 (q ^ (2 - 2 * (M : ℤ))) (q ^ (1 - 2 * (M : ℤ))) (q ^ 3)
          (q ^ 2) (q ^ (2 * M)) := by
  have hQ0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have ha : q ^ (2 - 2 * (M : ℤ)) = ((q ^ 2) ^ (M - 1))⁻¹ := by
    have hcast : (2 - 2 * (M : ℤ)) = -(((2 * (M - 1) : ℕ)) : ℤ) := by omega
    rw [hcast, zpow_neg, zpow_natCast, pow_mul]
  have hsub1 : M - 1 + 1 = M := by omega
  rw [auxS2_def, ha, QCalculus.phi21_inv_pow_eq_sum_range hQ0 (M - 1), hsub1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrM : r < M := Finset.mem_range.mp hr
  have h1q_ne : 1 - q ≠ 0 := by
    have h1 := qPochhammer_self_ne_zero_of_le (show 1 ≤ 2 * M by omega) hq2M
    simpa [TauCeti.qPochhammer_one] using h1
  have h1q2M_ne : 1 - q ^ (2 * M) ≠ 0 := by
    intro h0
    apply hq2M
    conv_lhs => rw [show 2 * M = (2 * M - 1) + 1 by omega]
    rw [TauCeti.qPochhammer_succ, ← pow_succ', show (2 * M - 1) + 1 = 2 * M by omega, h0, mul_zero]
  have hden_r : (1 - q) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
      TauCeti.qPochhammer (q ^ 3) (q ^ 2) r) = TauCeti.qPochhammer q q (2 * r + 1) := by
    calc (1 - q) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) r)
        = TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
            ((1 - q) * TauCeti.qPochhammer (q * q ^ 2) (q ^ 2) r) := by
          rw [show q ^ 3 = q * q ^ 2 by ring]; ring
      _ = TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
            TauCeti.qPochhammer q (q ^ 2) (r + 1) := by
          rw [← TauCeti.qPochhammer_succ_left]
      _ = TauCeti.qPochhammer q q (2 * r + 1) := qPochhammer_two_mul_add_one_self q r
  have hden_lhs : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) (r + 1) *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r - 1) * TauCeti.qPochhammer q (q ^ 2) (M - r) =
      TauCeti.qPochhammer q q (2 * r + 1) * TauCeti.qPochhammer q q (2 * (M - r - 1) + 1) := by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, M - r = t + 1 := ⟨M - r - 1, by omega⟩
    have ht1 : M - r - 1 = t := by omega
    rw [mul_assoc (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * _),
      qPochhammer_two_mul_add_one_self q r, ht1, ht, qPochhammer_two_mul_add_one_self q t]
  have hden_M : TauCeti.qPochhammer q (q ^ 2) M *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) * (1 - q ^ (2 * M)) =
      TauCeti.qPochhammer q q (2 * M) := by
    have hM2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) M =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) * (1 - q ^ (2 * M)) := by
      conv_lhs => rw [← hsub1]
      rw [TauCeti.qPochhammer_succ, ← pow_succ', hsub1, ← pow_mul]
    have h2M : TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) M =
        TauCeti.qPochhammer q q (2 * M) := by
      simpa [sq] using (QCalculus.qPochhammer_two_mul q q M).symm
    rw [mul_assoc, ← hM2, h2M]
  have hnum_r : (1 - (q ^ (2 * M))⁻¹) *
      (TauCeti.qPochhammer (((q ^ 2) ^ (M - 1))⁻¹) (q ^ 2) r *
        TauCeti.qPochhammer (q ^ (1 - 2 * (M : ℤ))) (q ^ 2) r) =
      TauCeti.qPochhammer ((q ^ (2 * M))⁻¹) q (2 * r + 1) := by
    have hb1 : q ^ (1 - 2 * (M : ℤ)) = (q ^ (2 * M))⁻¹ * q := by
      rw [sub_eq_neg_add, zpow_add₀ hq0, zpow_one, zpow_neg,
        show (2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have hb2 : ((q ^ 2) ^ (M - 1))⁻¹ = (q ^ (2 * M))⁻¹ * q * q := by
      rw [← hb1, ← ha, sub_eq_add_neg]
      have : (2 : ℤ) + -(2 * (M : ℤ)) = (1 - 2 * (M : ℤ)) + 1 := by omega
      rw [this, zpow_add₀ hq0, zpow_one]
    rw [hb1, hb2, mul_comm (TauCeti.qPochhammer (_ * q * q) _ r),
      ← QCalculus.qPochhammer_two_mul, ← TauCeti.qPochhammer_succ_left]
  have h1_inv : (1 - (q ^ (2 * M))⁻¹) * q ^ (2 * M) = -(1 - q ^ (2 * M)) := by
    have hq2M0 : q ^ (2 * M) ≠ 0 := pow_ne_zero _ hq0
    field_simp [hq2M0]; ring
  have hinv := QCalculus.qPochhammer_inv_pow_mul hq0 (show 2 * r + 1 ≤ 2 * M by omega)
  rw [show 2 * M - (2 * r + 1) = 2 * (M - r - 1) + 1 by omega,
    pow_succ (-1 : 𝕜) (2 * r), pow_mul (-1 : 𝕜) 2 r, neg_one_sq, one_pow, one_mul] at hinv
  have hr_ne := qPochhammer_self_ne_zero_of_le (show 2 * r + 1 ≤ 2 * M by omega) hq2M
  have hs_ne := qPochhammer_self_ne_zero_of_le
    (show 2 * (M - r - 1) + 1 ≤ 2 * M by omega) hq2M
  have hM_part_ne : (1 - q) * TauCeti.qPochhammer q (q ^ 2) M *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) ≠ 0 := by
    intro h0
    apply hq2M
    rw [← hden_M]
    rcases mul_eq_zero.mp h0 with h0' | h0'
    · rcases mul_eq_zero.mp h0' with h1 | h2
      · exact absurd h1 h1q_ne
      · simp [h2]
    · simp [h0']
  have hden_r_part_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
      TauCeti.qPochhammer (q ^ 3) (q ^ 2) r ≠ 0 :=
    fun h0 ↦ hr_ne (by rw [← hden_r, h0, mul_zero])
  have hpow_eq : q ^ (r ^ 2 + 2 * r + (M - r) ^ 2 + (M - r)) * q ^ (2 * M * (2 * r + 1)) =
      q ^ (M ^ 2 + M) * (q ^ (2 * M)) ^ r * q ^ (2 * M) * q ^ (2 * r + 1).choose 2 := by
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    have hch : (2 * r + 1).choose 2 = 2 * r ^ 2 + r := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have : (2 * r + 1) * (2 * r) = 2 * (2 * r ^ 2 + r) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    rw [hch]
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, M = r + t + 1 := ⟨M - r - 1, by omega⟩
    rw [show r + t + 1 - r = t + 1 by omega]
    ring
  rw [hden_lhs]
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero (2 * M * (2 * r + 1)) hq0) h1q2M_ne)
  have hgoal :
      q ^ (r ^ 2 + 2 * r + (M - r) ^ 2 + (M - r)) * (1 - q) *
          (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer (q ^ 3) (q ^ 2) r) *
          (q ^ (2 * M * (2 * r + 1)) * (1 - q ^ (2 * M))) =
        q ^ (M ^ 2 + M) *
          (TauCeti.qPochhammer (((q ^ 2) ^ (M - 1))⁻¹) (q ^ 2) r *
            TauCeti.qPochhammer (q ^ (1 - 2 * (M : ℤ))) (q ^ 2) r) *
          (q ^ (2 * M)) ^ r *
          (TauCeti.qPochhammer q q (2 * r + 1) *
            TauCeti.qPochhammer q q (2 * (M - r - 1) + 1)) *
          (q ^ (2 * M * (2 * r + 1)) * (1 - q ^ (2 * M))) := by
    calc q ^ (r ^ 2 + 2 * r + (M - r) ^ 2 + (M - r)) * (1 - q) *
            (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer (q ^ 3) (q ^ 2) r) *
            (q ^ (2 * M * (2 * r + 1)) * (1 - q ^ (2 * M)))
        = (q ^ (r ^ 2 + 2 * r + (M - r) ^ 2 + (M - r)) * q ^ (2 * M * (2 * r + 1))) *
            (TauCeti.qPochhammer q (q ^ 2) M *
              TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) * (1 - q ^ (2 * M))) *
            ((1 - q) * (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r *
              TauCeti.qPochhammer (q ^ 3) (q ^ 2) r)) := by ring
      _ = q ^ (M ^ 2 + M) * (q ^ (2 * M)) ^ r * q ^ (2 * M) * q ^ (2 * r + 1).choose 2 *
            TauCeti.qPochhammer q q (2 * M) * TauCeti.qPochhammer q q (2 * r + 1) := by
          rw [hpow_eq, hden_M, hden_r]
      _ = -(q ^ (M ^ 2 + M) * (q ^ (2 * M)) ^ r * q ^ (2 * M) *
            (-1 * q ^ (2 * r + 1).choose 2 * TauCeti.qPochhammer q q (2 * M)) *
            TauCeti.qPochhammer q q (2 * r + 1)) := by ring
      _ = -(q ^ (M ^ 2 + M) * (q ^ (2 * M)) ^ r * q ^ (2 * M) *
            (TauCeti.qPochhammer ((q ^ (2 * M))⁻¹) q (2 * r + 1) *
              TauCeti.qPochhammer q q (2 * (M - r - 1) + 1) * q ^ (2 * M * (2 * r + 1))) *
            TauCeti.qPochhammer q q (2 * r + 1)) := by rw [← hinv]
      _ = q ^ (M ^ 2 + M) *
            (TauCeti.qPochhammer (((q ^ 2) ^ (M - 1))⁻¹) (q ^ 2) r *
              TauCeti.qPochhammer (q ^ (1 - 2 * (M : ℤ))) (q ^ 2) r) *
            (q ^ (2 * M)) ^ r *
            (TauCeti.qPochhammer q q (2 * r + 1) *
              TauCeti.qPochhammer q q (2 * (M - r - 1) + 1)) *
            (q ^ (2 * M * (2 * r + 1)) * -((1 - (q ^ (2 * M))⁻¹) * q ^ (2 * M))) := by
          rw [← hnum_r]; ring
      _ = _ := by rw [h1_inv, neg_neg]
  have hfrac : ∀ (x y c d e f g h : 𝕜), y ≠ 0 → d ≠ 0 → f ≠ 0 →
      x * h * (d * f) = c * e * g * h * y → x / y * h = c / d * (e / f * g) * h :=
    fun x y c d e f g h hy hd hf heq ↦ by field_simp [hy, hd, hf]; linear_combination heq
  exact hfrac _ _ _ _ _ _ _ _ (mul_ne_zero hr_ne hs_ne) hM_part_ne hden_r_part_ne
    (by linear_combination hgoal)

private theorem qPochhammer_neg_inv_pow {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammer (-(q ^ m)⁻¹) q m * q ^ (m * (m + 1) / 2) =
      TauCeti.qPochhammer (-q) q m := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have htr : (m + 1) * (m + 2) / 2 = (m + 1) + m * (m + 1) / 2 := by
      have : (m + 1) * (m + 2) = 2 * (m + 1) + m * (m + 1) := by ring
      rw [this, Nat.mul_add_div (by omega)]
    have hshift : -(q ^ (m + 1))⁻¹ * q = -(q ^ m)⁻¹ := by
      rw [pow_succ]; field_simp [hq0]
    have hfac : (1 - -(q ^ (m + 1))⁻¹) * q ^ (m + 1) = 1 - -q * q ^ m := by
      have hqm1 : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
      field_simp [hqm1]
      rw [pow_succ']
      ring
    calc TauCeti.qPochhammer (-(q ^ (m + 1))⁻¹) q (m + 1) * q ^ ((m + 1) * (m + 2) / 2)
        = ((1 - -(q ^ (m + 1))⁻¹) * TauCeti.qPochhammer (-(q ^ (m + 1))⁻¹ * q) q m) *
            (q ^ (m + 1) * q ^ (m * (m + 1) / 2)) := by
          rw [TauCeti.qPochhammer_succ_left, htr, pow_add (q) (m + 1)]
      _ = (TauCeti.qPochhammer (-(q ^ m)⁻¹) q m * q ^ (m * (m + 1) / 2)) *
            ((1 - -(q ^ (m + 1))⁻¹) * q ^ (m + 1)) := by
          rw [hshift]; ring
      _ = TauCeti.qPochhammer (-q) q (m + 1) := by
          rw [ih, hfac, ← TauCeti.qPochhammer_succ]

private theorem qPochhammerInf_neg_inv_pow {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) :
    TauCeti.qPochhammerInf (-(q ^ m)⁻¹) q =
      2 * (q ^ (m * (m + 1) / 2))⁻¹ * TauCeti.qPochhammer (-q) q m *
        TauCeti.qPochhammerInf (-q) q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (-(q ^ m)⁻¹) (m + 1),
    TauCeti.qPochhammer_succ,
    show -(q ^ m)⁻¹ * q ^ m = -1 by field_simp [pow_ne_zero m hq0],
    show -(q ^ m)⁻¹ * q ^ (m + 1) = -q by rw [pow_succ]; field_simp [pow_ne_zero m hq0]]
  have hpm : TauCeti.qPochhammer (-(q ^ m)⁻¹) q m =
      (q ^ (m * (m + 1) / 2))⁻¹ * TauCeti.qPochhammer (-q) q m := by
    rw [← qPochhammer_neg_inv_pow hq0 m]
    field_simp [pow_ne_zero (m * (m + 1) / 2) hq0]
  rw [hpm]
  ring

private theorem auxS1_eval_complex {M : ℕ} (hM : 1 ≤ M) {q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    auxS1 M q =
      q ^ (M * (M + 3) / 2) * TauCeti.qPochhammer (-q) q (M - 1) /
        (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hqq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hodd_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hq2M_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqq_inf (2 * M)
  rw [auxS1_eq_phi21 hq0 hq2M_ne]
  set u : ℂ := q ^ (-(M : ℤ))
  set b : ℂ := q ^ (1 - 2 * (M : ℤ))
  have hu2 : u ^ 2 = q ^ (-(2 * M : ℤ)) := by
    dsimp only [u]; rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  have hb0 : b ≠ 0 := zpow_ne_zero _ hq0
  have hqb_eq : q / b = q ^ (2 * M) := by
    dsimp only [b]
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_one_add₀ hq0,
      show (1 : ℤ) + -(1 - 2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by push_cast; omega, zpow_natCast]
  have hqb : ‖q / b‖ < 1 := by
    rw [hqb_eq, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have haq2b : q ^ (-(2 * M : ℤ)) * q ^ 2 / b = q := by
    dsimp only [b]
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_natCast q 2, ← zpow_add₀ hq0, ← zpow_add₀ hq0,
      show -(2 * (M : ℤ)) + (2 : ℕ) + -(1 - 2 * (M : ℤ)) = 1 by push_cast; ring, zpow_one]
  have hden : ∀ k : ℕ, q ^ (-(2 * M : ℤ)) * q ^ 2 / b * (q ^ 2) ^ k ≠ 1 := fun k h1 ↦ by
    rw [haq2b] at h1
    have hlt : ‖q * (q ^ 2) ^ k‖ < 1 := by
      rw [← pow_mul, ← pow_succ', norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hphi := phi21_wellPoised_eval hu2 hq hb0 hqb hden
  rw [haq2b, hqb_eq] at hphi
  rw [hphi]
  have hqub : q * u / b = q ^ M := by
    dsimp only [u, b]
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_one_add₀ hq0, ← zpow_add₀ hq0,
      show (1 : ℤ) + -(M : ℤ) + -(1 - 2 * (M : ℤ)) = (M : ℤ) by ring, zpow_natCast]
  have hu_vanish : TauCeti.qPochhammerInf u q = 0 := by
    have hshift := qPochhammerInf_shift_div_eq_invQPoch hq hq0 (-1 - (M : ℤ))
    rw [show (1 : ℤ) + (-1 - (M : ℤ)) = -(M : ℤ) by ring,
      QSeries.A2Bailey.invQPoch_of_neg q (by omega)] at hshift
    exact (div_eq_zero_iff.mp hshift).resolve_right hqq_inf
  have hnu_eq : -u = -(q ^ M)⁻¹ := by
    dsimp only [u]; rw [zpow_neg, zpow_natCast]
  rw [hqub, hu_vanish, zero_mul, add_zero, hnu_eq, qPochhammerInf_neg_inv_pow hq hq0 M]
  have hqM_inf : TauCeti.qPochhammerInf (q ^ M) q =
      (1 - q ^ M) * (TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q M) := by
    have h1 := TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ M)
    have h2 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q M
    have hqm_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqq_inf M
    rw [h1, show q ^ M * q = q * q ^ M by ring, h2]
    field_simp [hqm_ne]
  have hq2_split : TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
      TauCeti.qPochhammerInf (q ^ (2 * M)) (q ^ 2) =
      (1 - q ^ (2 * M)) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) (M - 1)
    have h2 : TauCeti.qPochhammer (q ^ 2) (q ^ 2) M =
        TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) * (1 - q ^ (2 * M)) := by
      conv_lhs => rw [show M = (M - 1) + 1 by omega]
      rw [TauCeti.qPochhammer_succ, show q ^ 2 * (q ^ 2) ^ (M - 1) = q ^ (2 * M) by
        rw [← pow_succ', show (M - 1) + 1 = M by omega, ← pow_mul]]
    rw [show q ^ 2 * (q ^ 2) ^ (M - 1) = q ^ (2 * M) by
      rw [← pow_succ', show (M - 1) + 1 = M by omega, ← pow_mul]] at h1
    rw [h2, h1]; ring
  have hnegM : TauCeti.qPochhammer (-q) q M =
      TauCeti.qPochhammer (-q) q (M - 1) * (1 + q ^ M) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    rw [TauCeti.qPochhammer_succ, show 1 - -q * q ^ (M - 1) = 1 + q ^ M by
      rw [neg_mul, sub_neg_eq_add, ← pow_succ', show (M - 1) + 1 = M by omega]]
  have hsq_inf := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hexp : q ^ (M ^ 2 + 2 * M) * (q ^ (M * (M + 1) / 2))⁻¹ = q ^ (M * (M + 3) / 2) := by
    have hsum : M * (M + 3) / 2 + M * (M + 1) / 2 = M ^ 2 + 2 * M := by
      have hdvd1 : 2 ∣ M * (M + 1) := (Nat.even_mul_succ_self M).two_dvd
      have hdvd2 : 2 ∣ M * (M + 3) := by
        have h : M * (M + 3) = M * (M + 1) + 2 * M := by ring
        rw [h]; exact dvd_add hdvd1 ⟨M, rfl⟩
      have hmul : 2 * (M * (M + 3) / 2 + M * (M + 1) / 2) = 2 * (M ^ 2 + 2 * M) := by
        rw [mul_add, Nat.mul_div_cancel' hdvd2, Nat.mul_div_cancel' hdvd1]; ring
      omega
    rw [← hsum, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hq0)]
  have hqm_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqq_inf M
  have hodd_M_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2 hodd_inf M
  have h1q2M_ne : 1 - q ^ (2 * M) ≠ 0 := by
    intro h0
    have : q ^ (2 * M) = 1 := sub_eq_zero.mp h0 |>.symm
    have hlt : ‖q ^ (2 * M)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [this, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hq2M_inf_ne : TauCeti.qPochhammerInf (q ^ (2 * M)) (q ^ 2) ≠ 0 :=
    fun h0 ↦ by
      rw [h0, mul_zero] at hq2_split
      exact mul_ne_zero h1q2M_ne hq2_inf hq2_split.symm
  have hq2M_fin_ne : TauCeti.qPochhammer (q ^ 2) (q ^ 2) M ≠ 0 :=
    QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2 hq2_inf M
  rw [hqM_inf, hnegM]
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  apply mul_right_cancel₀ (mul_ne_zero h1q2M_ne hq2_inf)
  calc q ^ (M ^ 2 + 2 * M) /
          (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) M) *
          (TauCeti.qPochhammerInf q (q ^ 2) *
            (2 * (q ^ (M * (M + 1) / 2))⁻¹ *
              (TauCeti.qPochhammer (-q) q (M - 1) * (1 + q ^ M)) *
              TauCeti.qPochhammerInf (-q) q *
              ((1 - q ^ M) * (TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q M))) /
            (2 * TauCeti.qPochhammerInf q (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ (2 * M)) (q ^ 2))) *
          ((1 - q ^ (2 * M)) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))
      = (q ^ (M ^ 2 + 2 * M) * (q ^ (M * (M + 1) / 2))⁻¹) *
          TauCeti.qPochhammer (-q) q (M - 1) /
          (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) *
          ((2 * TauCeti.qPochhammerInf q (q ^ 2)) /
            (2 * TauCeti.qPochhammerInf q (q ^ 2))) *
          (((1 + q ^ M) * (1 - q ^ M) *
              (TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q)) *
            ((1 - q ^ (2 * M)) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) M *
              TauCeti.qPochhammerInf (q ^ (2 * M)) (q ^ 2))) := by
        field_simp [hodd_M_ne, hq2M_fin_ne, h2ne, hodd_inf, hq2M_inf_ne, hqm_ne]
    _ = _ := by
        rw [hexp, div_self (mul_ne_zero h2ne hodd_inf), mul_one, ← hsq_inf, hq2_split,
          show (1 + q ^ M) * (1 - q ^ M) = 1 - q ^ (2 * M) by rw [pow_mul]; ring,
          mul_div_cancel_left₀ _ (mul_ne_zero h1q2M_ne hq2_inf)]

private theorem auxS2_eval_complex {M : ℕ} (hM : 1 ≤ M) {q : ℂ} (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) :
    auxS2 M q =
      q ^ (M * (M + 3) / 2) * TauCeti.qPochhammer (-q) q (M - 1) /
        (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hqq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq2_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hodd_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  have hq2M_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqq_inf (2 * M)
  rw [auxS2_eq_phi21 hM hq0 hq2M_ne]
  set u : ℂ := q ^ (1 - (M : ℤ))
  set b : ℂ := q ^ (1 - 2 * (M : ℤ))
  have hu2 : u ^ 2 = q ^ (2 - 2 * (M : ℤ)) := by
    dsimp only [u]; rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
  have hb0 : b ≠ 0 := zpow_ne_zero _ hq0
  have hqb_eq : q / b = q ^ (2 * M) := by
    dsimp only [b]
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_one_add₀ hq0,
      show (1 : ℤ) + -(1 - 2 * (M : ℤ)) = ((2 * M : ℕ) : ℤ) by push_cast; omega, zpow_natCast]
  have hqb : ‖q / b‖ < 1 := by
    rw [hqb_eq, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have haq2b : q ^ (2 - 2 * (M : ℤ)) * q ^ 2 / b = q ^ 3 := by
    dsimp only [b]
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_natCast q 2, ← zpow_natCast q 3,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1; push_cast; ring
  have hq3_norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hden : ∀ k : ℕ, q ^ (2 - 2 * (M : ℤ)) * q ^ 2 / b * (q ^ 2) ^ k ≠ 1 := fun k h1 ↦ by
    rw [haq2b] at h1
    have hlt : ‖q ^ 3 * (q ^ 2) ^ k‖ < 1 := by
      rw [← pow_mul, ← pow_add, norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [h1, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hphi := phi21_wellPoised_eval hu2 hq hb0 hqb hden
  rw [haq2b, hqb_eq] at hphi
  rw [hphi]
  have hqub : q * u / b = q * q ^ M := by
    dsimp only [u, b]
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_one_add₀ hq0, ← zpow_add₀ hq0,
      show (1 : ℤ) + (1 - (M : ℤ)) + -(1 - 2 * (M : ℤ)) = 1 + (M : ℤ) by ring,
      zpow_add₀ hq0, zpow_one, zpow_natCast]
  have hu_vanish : TauCeti.qPochhammerInf u q = 0 := by
    have hshift := qPochhammerInf_shift_div_eq_invQPoch hq hq0 (-(M : ℤ))
    rw [show (1 : ℤ) + -(M : ℤ) = 1 - (M : ℤ) by ring,
      QSeries.A2Bailey.invQPoch_of_neg q (by omega)] at hshift
    exact (div_eq_zero_iff.mp hshift).resolve_right hqq_inf
  have hnu_eq : -u = -(q ^ (M - 1))⁻¹ := by
    dsimp only [u]
    rw [← zpow_natCast, ← zpow_neg, show -((M - 1 : ℕ) : ℤ) = 1 - (M : ℤ) by omega]
  rw [hqub, hu_vanish, zero_mul, add_zero, hnu_eq, qPochhammerInf_neg_inv_pow hq hq0 (M - 1),
    show M - 1 + 1 = M by omega]
  have hqM_inf : TauCeti.qPochhammerInf (q * q ^ M) q =
      TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q M :=
    qPochhammerInf_mul_pow_eq_div hq hqq_inf M
  have hq2_split : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) *
      TauCeti.qPochhammerInf (q ^ (2 * M)) (q ^ 2) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
    have h1 := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) (M - 1)
    rw [show q ^ 2 * (q ^ 2) ^ (M - 1) = q ^ (2 * M) by
      rw [← pow_succ', show (M - 1) + 1 = M by omega, ← pow_mul]] at h1
    exact h1.symm
  have hodd_shift : TauCeti.qPochhammerInf q (q ^ 2) =
      (1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) := by
    simpa [show q * q ^ 2 = q ^ 3 by ring] using TauCeti.qPochhammerInf_eq_mul_shift hq2 q
  have hsq_inf := QCalculus.qPochhammerInf_sq_eq_mul_neg q hq
  have hexp : q ^ (M ^ 2 + M) * (q ^ ((M - 1) * M / 2))⁻¹ = q ^ (M * (M + 3) / 2) := by
    have hsum : M * (M + 3) / 2 + (M - 1) * M / 2 = M ^ 2 + M := by
      obtain ⟨d, rfl⟩ : ∃ d : ℕ, M = d + 1 := ⟨M - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have hdvd1 : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
      have hdvd2 : 2 ∣ (d + 1) * (d + 1 + 3) := by
        have h : (d + 1) * (d + 1 + 3) = d * (d + 1) + 2 * (2 * d + 2) := by ring
        rw [h]; exact dvd_add hdvd1 ⟨2 * d + 2, rfl⟩
      have hmul : 2 * ((d + 1) * (d + 1 + 3) / 2 + d * (d + 1) / 2) =
          2 * ((d + 1) ^ 2 + (d + 1)) := by
        rw [mul_add, Nat.mul_div_cancel' hdvd2, Nat.mul_div_cancel' hdvd1]; ring
      omega
    rw [← hsum, pow_add, mul_inv_cancel_right₀ (pow_ne_zero _ hq0)]
  have hqm_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hqq_inf M
  have hodd_M_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2 hodd_inf M
  have hq3_inf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq3_norm
  have h1q_ne : 1 - q ≠ 0 := fun h0 ↦ hodd_inf (by rw [hodd_shift, h0, zero_mul])
  have hq2M1_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq2 hq2_inf (M - 1)
  have hq2M_inf_ne : TauCeti.qPochhammerInf (q ^ (2 * M)) (q ^ 2) ≠ 0 :=
    fun h0 ↦ hq2_inf (by rw [← hq2_split, h0, mul_zero])
  have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
  rw [hqM_inf, hodd_shift]
  calc q ^ (M ^ 2 + M) /
          ((1 - q) * TauCeti.qPochhammer q (q ^ 2) M *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1)) *
          ((1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) *
            (2 * (q ^ ((M - 1) * M / 2))⁻¹ * TauCeti.qPochhammer (-q) q (M - 1) *
              TauCeti.qPochhammerInf (-q) q *
              (TauCeti.qPochhammerInf q q / TauCeti.qPochhammer q q M)) /
            (2 * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ (2 * M)) (q ^ 2)))
      = (q ^ (M ^ 2 + M) * (q ^ ((M - 1) * M / 2))⁻¹) *
          TauCeti.qPochhammer (-q) q (M - 1) /
          (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) *
          ((2 * (1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2)) /
            (2 * (1 - q) * TauCeti.qPochhammerInf (q ^ 3) (q ^ 2))) *
          ((TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q) /
            (TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - 1) *
              TauCeti.qPochhammerInf (q ^ (2 * M)) (q ^ 2))) := by
        field_simp [h1q_ne, hodd_M_ne, hq2M1_ne, h2ne, hq3_inf_ne, hq2M_inf_ne, hqm_ne]
    _ = _ := by
        rw [hexp, div_self (mul_ne_zero (mul_ne_zero h2ne h1q_ne) hq3_inf_ne), mul_one,
          ← hsq_inf, hq2_split, div_self hq2_inf, mul_one]

private noncomputable def polyAuxS1 (M : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.range (M + 1),
    Polynomial.X ^ (r ^ 2 + r + (M - r) ^ 2 + 2 * (M - r)) *
      QAnalogue.qBinom Polynomial.X (2 * M) (2 * r)

private noncomputable def polyAuxS2 (M : ℕ) : ℤ[X] :=
  ∑ r ∈ Finset.range M,
    Polynomial.X ^ (r ^ 2 + 2 * r + (M - r) ^ 2 + (M - r)) *
      QAnalogue.qBinom Polynomial.X (2 * M) (2 * r + 1)

private noncomputable def polyAuxRHS (M : ℕ) : ℤ[X] :=
  Polynomial.X ^ (M * (M + 3) / 2) *
    TauCeti.qPochhammer (-Polynomial.X) Polynomial.X (M - 1) *
    TauCeti.qPochhammer (-Polynomial.X) Polynomial.X M

private theorem eval₂_polyAuxS1 {K : Type*} [Field K] (M : ℕ) {q : K}
    (hq : TauCeti.qPochhammer q q (2 * M) ≠ 0) :
    Polynomial.eval₂ (Int.castRingHom K) q (polyAuxS1 M) =
      TauCeti.qPochhammer q q (2 * M) * auxS1 M q := by
  change Polynomial.eval₂RingHom (Int.castRingHom K) q (polyAuxS1 M) = _
  dsimp only [polyAuxS1]
  rw [map_sum, auxS1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrM : r ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [map_mul, map_pow, QAnalogue.map_qBinom]
  have hX : (Polynomial.eval₂RingHom (Int.castRingHom K) q) Polynomial.X = q :=
    Polynomial.eval₂_X (Int.castRingHom K) q
  rw [hX]
  have hr_ne := qPochhammer_self_ne_zero_of_le (show 2 * r ≤ 2 * M by omega) hq
  have hs_ne := qPochhammer_self_ne_zero_of_le (show 2 * M - 2 * r ≤ 2 * M by omega) hq
  rw [QCalculus.qBinom_eq_qPochhammer_div (show 2 * r ≤ 2 * M by omega) hr_ne hs_ne]
  have hden_r : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) r =
      TauCeti.qPochhammer q q (2 * r) := by
    simpa [sq, mul_comm] using (QCalculus.qPochhammer_two_mul q q r).symm
  have hden_s : TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r) *
      TauCeti.qPochhammer q (q ^ 2) (M - r) = TauCeti.qPochhammer q q (2 * (M - r)) := by
    simpa [sq, mul_comm] using (QCalculus.qPochhammer_two_mul q q (M - r)).symm
  have hden : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) r *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r) * TauCeti.qPochhammer q (q ^ 2) (M - r) =
      TauCeti.qPochhammer q q (2 * r) * TauCeti.qPochhammer q q (2 * M - 2 * r) := by
    rw [mul_assoc (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * _), hden_r, hden_s,
      show 2 * (M - r) = 2 * M - 2 * r by omega]
  rw [hden]
  ring

private theorem eval₂_polyAuxS2 {K : Type*} [Field K] (M : ℕ) {q : K}
    (hq : TauCeti.qPochhammer q q (2 * M) ≠ 0) :
    Polynomial.eval₂ (Int.castRingHom K) q (polyAuxS2 M) =
      TauCeti.qPochhammer q q (2 * M) * auxS2 M q := by
  change Polynomial.eval₂RingHom (Int.castRingHom K) q (polyAuxS2 M) = _
  dsimp only [polyAuxS2]
  rw [map_sum, auxS2_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrM : r < M := Finset.mem_range.mp hr
  rw [map_mul, map_pow, QAnalogue.map_qBinom]
  have hX : (Polynomial.eval₂RingHom (Int.castRingHom K) q) Polynomial.X = q :=
    Polynomial.eval₂_X (Int.castRingHom K) q
  rw [hX]
  have hr_ne := qPochhammer_self_ne_zero_of_le (show 2 * r + 1 ≤ 2 * M by omega) hq
  have hs_ne := qPochhammer_self_ne_zero_of_le (show 2 * M - (2 * r + 1) ≤ 2 * M by omega) hq
  rw [QCalculus.qBinom_eq_qPochhammer_div (show 2 * r + 1 ≤ 2 * M by omega) hr_ne hs_ne]
  have hden : TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * TauCeti.qPochhammer q (q ^ 2) (r + 1) *
      TauCeti.qPochhammer (q ^ 2) (q ^ 2) (M - r - 1) * TauCeti.qPochhammer q (q ^ 2) (M - r) =
      TauCeti.qPochhammer q q (2 * r + 1) * TauCeti.qPochhammer q q (2 * M - (2 * r + 1)) := by
    obtain ⟨t, ht⟩ : ∃ t : ℕ, M - r = t + 1 := ⟨M - r - 1, by omega⟩
    have ht1 : M - r - 1 = t := by omega
    rw [mul_assoc (TauCeti.qPochhammer (q ^ 2) (q ^ 2) r * _),
      qPochhammer_two_mul_add_one_self q r, ht1, ht, qPochhammer_two_mul_add_one_self q t,
      show 2 * t + 1 = 2 * M - (2 * r + 1) by omega]
  rw [hden]
  ring

private theorem eval₂_polyAuxRHS {K : Type*} [Field K] (M : ℕ) {q : K}
    (hq : TauCeti.qPochhammer q q (2 * M) ≠ 0) :
    Polynomial.eval₂ (Int.castRingHom K) q (polyAuxRHS M) =
      TauCeti.qPochhammer q q (2 * M) *
        (q ^ (M * (M + 3) / 2) * TauCeti.qPochhammer (-q) q (M - 1) /
          (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M)) := by
  change Polynomial.eval₂RingHom (Int.castRingHom K) q (polyAuxRHS M) = _
  dsimp only [polyAuxRHS]
  rw [map_mul, map_mul, map_pow, TauCeti.map_qPochhammer, TauCeti.map_qPochhammer, map_neg]
  have hX : (Polynomial.eval₂RingHom (Int.castRingHom K) q) Polynomial.X = q :=
    Polynomial.eval₂_X (Int.castRingHom K) q
  rw [hX]
  have hfac : TauCeti.qPochhammer q q (2 * M) =
      (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) *
        TauCeti.qPochhammer (-q) q M := by
    have h2M : TauCeti.qPochhammer q q (2 * M) =
        TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer (q ^ 2) (q ^ 2) M := by
      simpa [sq] using QCalculus.qPochhammer_two_mul q q M
    have hsq : TauCeti.qPochhammer (q ^ 2) (q ^ 2) M =
        TauCeti.qPochhammer q q M * TauCeti.qPochhammer (-q) q M := by
      simpa [sq] using QCalculus.qPochhammer_sq_sq q q M
    rw [h2M, hsq]
    ring
  have hden_ne : TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M ≠ 0 :=
    fun h0 ↦ hq (by rw [hfac, h0, zero_mul])
  rw [hfac]
  field_simp [left_ne_zero_of_mul hden_ne, right_ne_zero_of_mul hden_ne]

private theorem poly_eq_of_eval_unit_inv {P Q : ℤ[X]}
    (h : ∀ n : ℕ,
      Polynomial.eval₂ (Int.castRingHom ℂ) (((n : ℂ) + 2)⁻¹) P =
        Polynomial.eval₂ (Int.castRingHom ℂ) (((n : ℂ) + 2)⁻¹) Q) :
    P = Q := by
  suffices hsub : P - Q = 0 from sub_eq_zero.mp hsub
  apply Polynomial.map_injective (Int.castRingHom ℂ) (RingHom.injective_int (Int.castRingHom ℂ))
  rw [Polynomial.map_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun n : ℕ ↦ ((n : ℂ) + 2)⁻¹) := fun a b hab ↦ by
    have h1 : (a : ℂ) + 2 = (b : ℂ) + 2 := inv_injective hab
    exact Nat.cast_injective (add_right_cancel h1)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_map,
    Polynomial.eval₂_sub, h n, sub_self]

private theorem polyAuxS1_eq_polyAuxRHS {M : ℕ} (hM : 1 ≤ M) :
    polyAuxS1 M = polyAuxRHS M := by
  refine poly_eq_of_eval_unit_inv fun n ↦ ?_
  set z : ℂ := ((n : ℂ) + 2)⁻¹
  have hz_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hz_gt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm_add : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
    rw [show (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le]
  have hz0 : z ≠ 0 := inv_ne_zero (by intro h0; rw [h0, norm_zero] at hnorm_add; linarith)
  have hz1 : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_inv, hnorm_add]
    exact inv_lt_one_of_one_lt₀ hz_gt1
  have hzz_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hz1
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1 hz1) (2 * M)
  rw [eval₂_polyAuxS1 M hzz_ne, eval₂_polyAuxRHS M hzz_ne, auxS1_eval_complex hM hz1 hz0]

private theorem polyAuxS2_eq_polyAuxRHS {M : ℕ} (hM : 1 ≤ M) :
    polyAuxS2 M = polyAuxRHS M := by
  refine poly_eq_of_eval_unit_inv fun n ↦ ?_
  set z : ℂ := ((n : ℂ) + 2)⁻¹
  have hz_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hz_gt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm_add : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by
    rw [show (n : ℂ) + 2 = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hz_pos.le]
  have hz0 : z ≠ 0 := inv_ne_zero (by intro h0; rw [h0, norm_zero] at hnorm_add; linarith)
  have hz1 : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_inv, hnorm_add]
    exact inv_lt_one_of_one_lt₀ hz_gt1
  have hzz_ne := QCalculus.qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hz1
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hz1 hz1) (2 * M)
  rw [eval₂_polyAuxS2 M hzz_ne, eval₂_polyAuxRHS M hzz_ne, auxS2_eval_complex hM hz1 hz0]

/-- Closed-form evaluation of `auxS1 M q` over any field $K$ when $M \ge 1$ and
$(q; q)_{2M} \ne 0$. -/
theorem auxS1_eval_of_qPochhammer_ne_zero {K : Type*} [Field K] {M : ℕ} (hM : 1 ≤ M) {q : K}
    (hq : TauCeti.qPochhammer q q (2 * M) ≠ 0) :
    auxS1 M q =
      q ^ (M * (M + 3) / 2) * TauCeti.qPochhammer (-q) q (M - 1) /
        (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) := by
  apply mul_left_cancel₀ hq
  rw [← eval₂_polyAuxS1 M hq, polyAuxS1_eq_polyAuxRHS hM, eval₂_polyAuxRHS M hq]

/-- Closed-form evaluation of `auxS2 M q` over any field $K$ when $M \ge 1$ and
$(q; q)_{2M} \ne 0$. -/
theorem auxS2_eval_of_qPochhammer_ne_zero {K : Type*} [Field K] {M : ℕ} (hM : 1 ≤ M) {q : K}
    (hq : TauCeti.qPochhammer q q (2 * M) ≠ 0) :
    auxS2 M q =
      q ^ (M * (M + 3) / 2) * TauCeti.qPochhammer (-q) q (M - 1) /
        (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) := by
  apply mul_left_cancel₀ hq
  rw [← eval₂_polyAuxS2 M hq, polyAuxS2_eq_polyAuxRHS hM, eval₂_polyAuxRHS M hq]

/-- Equality $S_{2,M}(q) = S_{1,M}(q)$ over any field $K$ when $M \ge 1$ and
$(q; q)_{2M} \ne 0$. -/
theorem auxS2_eq_auxS1_of_qPochhammer_ne_zero {K : Type*} [Field K] {M : ℕ} (hM : 1 ≤ M) {q : K}
    (hq : TauCeti.qPochhammer q q (2 * M) ≠ 0) :
    auxS2 M q = auxS1 M q := by
  rw [auxS2_eval_of_qPochhammer_ne_zero hM hq, auxS1_eval_of_qPochhammer_ne_zero hM hq]

private theorem qPochhammer_self_ne_zero_of_norm_lt_one {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammer q q n ≠ 0 := by
  rw [TauCeti.qPochhammer_ne_zero_iff]
  intro k _ h1
  have hlt : ‖q * q ^ k‖ < 1 := by
    rw [← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [h1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Closed-form evaluation of `auxS1 M q` over any normed field when $M \ge 1$ and
$\lVert q \rVert < 1$. -/
theorem auxS1_eval {𝕜 : Type*} [NormedField 𝕜] {M : ℕ} (hM : 1 ≤ M) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxS1 M q =
      q ^ (M * (M + 3) / 2) * TauCeti.qPochhammer (-q) q (M - 1) /
        (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) :=
  auxS1_eval_of_qPochhammer_ne_zero hM (qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * M))

/-- Closed-form evaluation of `auxS2 M q` over any normed field when $M \ge 1$ and
$\lVert q \rVert < 1$. -/
theorem auxS2_eval {𝕜 : Type*} [NormedField 𝕜] {M : ℕ} (hM : 1 ≤ M) {q : 𝕜} (hq : ‖q‖ < 1) :
    auxS2 M q =
      q ^ (M * (M + 3) / 2) * TauCeti.qPochhammer (-q) q (M - 1) /
        (TauCeti.qPochhammer q (q ^ 2) M * TauCeti.qPochhammer q q M) :=
  auxS2_eval_of_qPochhammer_ne_zero hM (qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * M))

/-- Equality $S_{2,M}(q) = S_{1,M}(q)$ over any normed field when $M \ge 1$ and
$\lVert q \rVert < 1$. -/
theorem auxS2_eq_auxS1 {𝕜 : Type*} [NormedField 𝕜] {M : ℕ} (hM : 1 ≤ M) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    auxS2 M q = auxS1 M q :=
  auxS2_eq_auxS1_of_qPochhammer_ne_zero hM (qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * M))

end Papers.arxiv_2209_07713
