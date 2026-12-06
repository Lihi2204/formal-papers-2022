module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Buhmann, Janin Jäger, Yuan Xu,
   "$$\ell ^1$$-summability and Fourier series of B-splines with respect to their knots",
   arXiv:2208.02167 (arXiv:2208.02167v1), https://arxiv.org/abs/2208.02167, DOI:
   https://doi.org/10.1007/s00209-024-03440-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.GegenbauerBounds
public import Papers.arxiv_2208_02167.GegenbauerIdentities

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerGenerating
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Gegenbauer Connection Integrals, Bernstein Decay, and Weighted Gegenbauer Series Convergence

Develops the binomial–Pochhammer inversion identity, odd and even connection integrals for
$(1 - t^2)^{(d-2)/2}$, Bernstein decay bounds for integer-parameter Gegenbauer polynomials,
the Abel telescoping identity for the Pochhammer-weighted Gegenbauer partial sums, pointwise
convergence on $(-1, 1)$ with a uniform $(1 - u^2)^{d - 3/2}$-weighted bound for $d \ge 3$, and
unweighted endpoint divergence at $u = 1$.

## Main declarations

* `sum_neg_one_pow_choose_mul_ascPochhammer_div_factorial`: binomial–Pochhammer inversion
  identity.
* `integral_gegenbauerPoly_mul_one_sub_sq_rpow_odd`,
  `integral_gegenbauerPoly_mul_one_sub_sq_rpow_even`: connection integrals used to identify
  $m_{0,d}$.
* `abs_gegenbauerPoly_cos_le_bernstein`: Bernstein trigonometric decay bound.
* `sum_ascPochhammer_div_factorial_mul_gegenbauer_telescoping`: Abel summation identity for the
  Pochhammer-weighted Gegenbauer partial sums.
* `exists_tendsto_pochhammer_gegenbauer_series`,
  `exists_uniform_bound_weighted_pochhammer_gegenbauer_series`,
  `not_tendsto_pochhammer_gegenbauer_series_at_one`: convergence on $(-1, 1)$, uniform weighted
  bound for Dominated Convergence ($d \ge 3$), and unweighted divergence at $u = 1$.

## Source correspondence

* `main.tex` (Section 3):
  - Eq. (3.8) (`main.tex` line 723):
    `sum_neg_one_pow_choose_mul_ascPochhammer_div_factorial`.
  - Connection integrals for $m_{0,d}$:
    `integral_gegenbauerPoly_mul_one_sub_sq_rpow_odd`,
    `integral_gegenbauerPoly_mul_one_sub_sq_rpow_even`.
  - Eq. (3.6) (`main.tex` line 688) convergence on $(-1, 1)$ and unweighted divergence at $u = 1$:
    `abs_gegenbauerPoly_cos_le_bernstein`,
    `sum_ascPochhammer_div_factorial_mul_gegenbauer_telescoping`,
    `exists_tendsto_pochhammer_gegenbauer_series`,
    `exists_uniform_bound_weighted_pochhammer_gegenbauer_series`,
    `not_tendsto_pochhammer_gegenbauer_series_at_one`.

## Formalization notes

* Note on Eq. (3.6) (`main.tex` line 690): the unweighted inner series converges pointwise on
  $(-1, 1)$ (`exists_tendsto_pochhammer_gegenbauer_series`) and diverges at $u = \pm 1$
  (`not_tendsto_pochhammer_gegenbauer_series_at_one`), whereas multiplying each partial sum by
  the prefactor $(1 - u^2)^{d - 3/2}$ makes the weighted partial sums converge to $m_{n,d}(u)$
  for all $u \in [-1, 1]$ ($d \ge 3$).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Polynomial Set
open scoped Nat Topology

namespace Papers.arxiv_2208_02167

section CombinatoricsAndIntegrals

/-- **Binomial–Pochhammer inversion identity**: for `2 ≤ d` and `l : ℕ`,
`∑ j ∈ range (l + 1), (-1)^j * C(d - 1, j) * ((d - 1)_{l - j} / (l - j)!) = δ_{0, l}`. -/
theorem sum_neg_one_pow_choose_mul_ascPochhammer_div_factorial {d : ℕ} (hd : 2 ≤ d) (l : ℕ) :
    ∑ j ∈ Finset.range (l + 1),
        (-1 : ℝ) ^ j * (Nat.choose (d - 1) j : ℝ) *
          ((ascPochhammer ℝ (l - j)).eval ((d : ℝ) - 1) / (((l - j)! : ℕ) : ℝ)) =
      if l = 0 then 1 else 0 := by
  set m : ℕ := d - 1
  have hcast_m : ((d : ℝ) - 1) = (m : ℝ) := by
    rw [show m = d - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast_m]
  have hps : ∀ r : ℕ, (1 - PowerSeries.X : PowerSeries ℝ) ^ r *
      PowerSeries.mk (fun k ↦ (ascPochhammer ℝ k).eval (r : ℝ) / ((k ! : ℕ) : ℝ)) = 1 := by
    intro r
    induction r with
    | zero =>
      rw [pow_zero, one_mul]
      ext k : 1
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.cast_zero]
        have h0 : (ascPochhammer ℝ (k + 1)).eval (0 : ℝ) = 0 := by
          rw [ascPochhammer_eval_eq_zero_iff]
          exact ⟨0, by omega, by simp⟩
        rw [h0, zero_div]
    | succ r ih =>
      have hstep : (1 - PowerSeries.X : PowerSeries ℝ) *
          PowerSeries.mk (fun k ↦ (ascPochhammer ℝ k).eval ((r + 1 : ℕ) : ℝ) / ((k ! : ℕ) : ℝ)) =
          PowerSeries.mk (fun k ↦ (ascPochhammer ℝ k).eval (r : ℝ) / ((k ! : ℕ) : ℝ)) := by
        ext k : 1
        rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        cases k with
        | zero => simp [PowerSeries.coeff_zero_X_mul]
        | succ k =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
          have h1 : (ascPochhammer ℝ (k + 1)).eval (r : ℝ) =
              (r : ℝ) * (ascPochhammer ℝ k).eval ((r : ℝ) + 1) := by
            rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
          have h2 : (ascPochhammer ℝ (k + 1)).eval ((r + 1 : ℕ) : ℝ) =
              (ascPochhammer ℝ k).eval ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + (k : ℝ)) :=
            ascPochhammer_succ_eval k _
          rw [h1, h2, Nat.factorial_succ, Nat.cast_mul]
          push_cast
          have hkf : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hkf, hk1]; ring
      rw [pow_succ, mul_assoc, hstep, ih]
  have hl := congrArg (PowerSeries.coeff l) (hps m)
  rw [PowerSeries.coeff_one, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a ((1 - PowerSeries.X : PowerSeries ℝ) ^ m) *
        PowerSeries.coeff b _)] at hl
  rw [← hl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_mk]
  congr 1
  rw [sub_eq_add_neg, add_comm 1 (-PowerSeries.X), add_pow, map_sum]
  by_cases hjm : j ≤ m
  · rw [Finset.sum_eq_single j]
    · rw [one_pow, mul_one, show (-PowerSeries.X : PowerSeries ℝ) = (-1) * PowerSeries.X by ring,
        mul_pow,
        show (-1 : PowerSeries ℝ) ^ j * PowerSeries.X ^ j *
            ((Nat.choose m j : ℕ) : PowerSeries ℝ) =
          PowerSeries.C ((-1 : ℝ) ^ j * (Nat.choose m j : ℝ)) * PowerSeries.X ^ j by
          rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp
    · intro i _ hij
      rw [one_pow, mul_one, show (-PowerSeries.X : PowerSeries ℝ) = (-1) * PowerSeries.X by ring,
        mul_pow,
        show (-1 : PowerSeries ℝ) ^ i * PowerSeries.X ^ i *
            ((Nat.choose m i : ℕ) : PowerSeries ℝ) =
          PowerSeries.C ((-1 : ℝ) ^ i * (Nat.choose m i : ℝ)) * PowerSeries.X ^ i by
          rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp [hij.symm]
    · intro hjnot; exact absurd (Finset.mem_range.mpr (by omega)) hjnot
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    symm
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i < m + 1 := Finset.mem_range.mp hi
    have hij : j ≠ i := by omega
    rw [one_pow, mul_one, show (-PowerSeries.X : PowerSeries ℝ) = (-1) * PowerSeries.X by ring,
      mul_pow,
      show (-1 : PowerSeries ℝ) ^ i * PowerSeries.X ^ i *
          ((Nat.choose m i : ℕ) : PowerSeries ℝ) =
        PowerSeries.C ((-1 : ℝ) ^ i * (Nat.choose m i : ℝ)) * PowerSeries.X ^ i by
        rw [map_mul, map_pow, map_neg, map_one, map_natCast]; ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp only [hij, ↓reduceIte, mul_zero]

private lemma integral_cos_sub_one_sub_sq {μ : ℝ} (g : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, g t * (1 - t ^ 2) ^ (μ - 1) =
      ∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
    (a := (0 : ℝ)) (b := Real.pi) (f := Real.cos) (f' := fun θ ↦ -Real.sin θ)
    (g := fun t ↦ g t * (1 - t ^ 2) ^ (μ - 1)) Real.continuous_cos.continuousOn
    (fun θ _ ↦ Real.hasDerivAt_cos θ)
    (fun θ hθ ↦ by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1] at hsub
  dsimp only [Function.comp_apply] at hsub
  have hneg : ∫ θ in (0 : ℝ)..Real.pi,
        (g (Real.cos θ) * (1 - Real.cos θ ^ 2) ^ (μ - 1)) * (-Real.sin θ) =
      -(∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * (Real.sin θ) ^ (2 * μ - 1)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ θ ∂volume, θ ≠ Real.pi by rw [ae_iff]; simp] with θ hθpi hθ
    rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθpi)
    have hrp : (1 - Real.cos θ ^ 2) ^ (μ - 1) * Real.sin θ = (Real.sin θ) ^ (2 * μ - 1) := by
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        ← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hsin.le]
      conv_lhs => rhs; rw [← Real.rpow_one (Real.sin θ)]
      rw [← Real.rpow_add hsin]; congr 1; push_cast; ring
    linear_combination -g (Real.cos θ) * hrp
  linarith

/-- Odd connection integral vanishes for `1 ≤ d` and `k : ℕ`:
`∫ t in -1..1, C_{2k+1}^{d-1}(t) * (1 - t^2)^{(d-2)/2} = 0`. -/
theorem integral_gegenbauerPoly_mul_one_sub_sq_rpow_odd {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (2 * k + 1)).eval t *
        (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  rw [show (((m + 1 : ℕ) : ℝ) - 2) / 2 = ((m + 1 : ℕ) : ℝ) / 2 - 1 by ring,
    integral_cos_sub_one_sub_sq (μ := ((m + 1 : ℕ) : ℝ) / 2)
      (fun t ↦ (Polynomial.gegenbauerPoly ℝ (((m + 1 : ℕ) : ℝ) - 1) (2 * k + 1)).eval t)]
  exact Polynomial.integral_gegenbauerPoly_cos_mul_sin_rpow_odd (((m + 1 : ℕ) : ℝ) - 1)
    (((m + 1 : ℕ) : ℝ) / 2) k

/-- Even connection integral for `3 ≤ d` and `k : ℕ` (used for the explicit formula of $m_{0,d}$):
`c_{d-1} * ∫ t in -1..1, C_{2k}^{d-1}(t) * (1 - t^2)^{(d-2)/2}` equals
`(c_{d-1} / c_{(d-1)/2}) * ((d - 1)_k / k!) * ((d - 1) / (2k + d - 1))`. -/
theorem integral_gegenbauerPoly_mul_one_sub_sq_rpow_even {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    gegenbauerNormConst ((d : ℝ) - 1) *
        ∫ t in (-1 : ℝ)..1,
          (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (2 * k)).eval t *
            (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) =
      (gegenbauerNormConst ((d : ℝ) - 1) / gegenbauerNormConst (((d : ℝ) - 1) / 2)) *
        ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
        (((d : ℝ) - 1) / (2 * (k : ℝ) + (d : ℝ) - 1)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hμ : 0 < (d : ℝ) / 2 := by linarith
  rw [show ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 - 1 by ring,
    integral_cos_sub_one_sub_sq (μ := (d : ℝ) / 2)
      (fun t ↦ (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (2 * k)).eval t),
    Polynomial.integral_gegenbauerPoly_cos_mul_sin_rpow_even ((d : ℝ) - 1) hμ k]
  have hc_half : Real.Gamma ((d : ℝ) / 2) * Real.Gamma (1 / 2) / Real.Gamma ((d : ℝ) / 2 + 1 / 2) =
      (gegenbauerNormConst (((d : ℝ) - 1) / 2))⁻¹ := by
    rw [gegenbauerNormConst_def, inv_div,
      show ((d : ℝ) - 1) / 2 + 1 = (d : ℝ) / 2 + 1 / 2 by ring,
      show ((d : ℝ) - 1) / 2 + 1 / 2 = (d : ℝ) / 2 by ring, mul_comm]
  have hpoch_ratio : ∀ (a : ℝ) (ha : 0 < a) (m : ℕ),
      (ascPochhammer ℝ m).eval a / (ascPochhammer ℝ m).eval (a + 1) = a / (a + (m : ℝ)) := by
    intro a ha m
    induction m with
    | zero => simp [div_self ha.ne']
    | succ m ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      have hne2 : a + 1 + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hne3 : a + (m : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hne4 : a + ((m + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [mul_div_mul_comm, ih]
      field_simp [hne2, hne3, hne4]; push_cast; ring
  rw [hc_half, show (d : ℝ) - 1 - (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) - 1) / 2 by ring,
    show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) - 1) / 2 + 1 by ring]
  have hr := hpoch_ratio (((d : ℝ) - 1) / 2) (by linarith) k
  have hden1 : (ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2 + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, _, hj⟩; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hden2 : 2 * (k : ℝ) + (d : ℝ) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hden3 : ((d : ℝ) - 1) / 2 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc_pos : gegenbauerNormConst (((d : ℝ) - 1) / 2) ≠ 0 :=
    (gegenbauerNormConst_pos (by linarith)).ne'
  calc gegenbauerNormConst ((d : ℝ) - 1) *
          ((gegenbauerNormConst (((d : ℝ) - 1) / 2))⁻¹ *
            ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) *
              (ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2) /
              ((ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2 + 1) * (k ! : ℝ))))
      = (gegenbauerNormConst ((d : ℝ) - 1) / gegenbauerNormConst (((d : ℝ) - 1) / 2)) *
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
          ((ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2) /
            (ascPochhammer ℝ k).eval (((d : ℝ) - 1) / 2 + 1)) := by
        field_simp [hden1, hkf, hc_pos]
    _ = (gegenbauerNormConst ((d : ℝ) - 1) / gegenbauerNormConst (((d : ℝ) - 1) / 2)) *
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
          ((((d : ℝ) - 1) / 2) / (((d : ℝ) - 1) / 2 + (k : ℝ))) := by rw [hr]
    _ = _ := by
        congr 1
        rw [div_eq_div_iff hden3 hden2]; ring

end CombinatoricsAndIntegrals

section BernsteinAndSeries

/-- **Bernstein decay bound for integer-parameter Gegenbauer polynomials**: for `1 ≤ lam`,
`θ ∈ (0, π)`, and `m : ℕ`,
`|C_m^λ(cos θ)| / C_m^λ(1) ≤ C_{2λ+2} * ((m + λ) * sin θ)^{-λ}`. -/
theorem abs_gegenbauerPoly_cos_le_bernstein {lam : ℕ} (hlam : 1 ≤ lam) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (m : ℕ) :
    |(Polynomial.gegenbauerPoly ℝ (lam : ℝ) m).eval (Real.cos θ)| /
        (Polynomial.gegenbauerPoly ℝ (lam : ℝ) m).eval 1 ≤
      MvPolynomial.sphericalLegendreDecayConst (2 * lam + 2) *
        (((m : ℝ) + (lam : ℝ)) * Real.sin θ) ^ (-(lam : ℝ)) := by
  have hbd := MvPolynomial.abs_eval_sphericalLegendrePoly_cos_le (n := 2 * lam + 2) (j := m)
    (by omega) hθ
  rw [MvPolynomial.eval_sphericalLegendrePoly_eq_div,
    show (((2 * lam + 2 : ℕ) : ℝ) - 2) / 2 = (lam : ℝ) by push_cast; ring] at hbd
  have hpos := Polynomial.eval_one_gegenbauerPoly_pos
    (show (0 : ℝ) < (lam : ℝ) by exact_mod_cast (by omega : 0 < lam)) m
  rwa [abs_div, abs_of_pos hpos] at hbd

/-- **Abel summation / telescoping identity** for Pochhammer-weighted Gegenbauer partial sums:
rewrites `∑ k ∈ range K, ((d - 1)_k / k!) * (C_{n+2k}^{d-1}(u) / C_{n+2k}^{d-1}(1))`
in terms of `C_{n+2k}^d(u)` with a summable difference term and vanishing boundary term. -/
theorem sum_ascPochhammer_div_factorial_mul_gegenbauer_telescoping {d : ℕ} (hd : 2 ≤ d)
    (n : ℕ) (u : ℝ) (K : ℕ) :
    let lam : ℝ := (d : ℝ) - 1
    let b : ℕ → ℝ := fun k ↦
      ((ascPochhammer ℝ k).eval lam / (k ! : ℝ)) *
        (lam / (((n + 2 * k : ℕ) : ℝ) + lam)) /
        (Polynomial.gegenbauerPoly ℝ lam (n + 2 * k)).eval 1
    ∑ k ∈ Finset.range K,
        ((ascPochhammer ℝ k).eval lam / (k ! : ℝ)) *
          ((Polynomial.gegenbauerPoly ℝ lam (n + 2 * k)).eval u /
            (Polynomial.gegenbauerPoly ℝ lam (n + 2 * k)).eval 1) =
      (if K = 0 then 0 else
        b (K - 1) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * (K - 1))).eval u -
        b 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u +
        ∑ k ∈ Finset.range (K - 1),
          (b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u) := by
  intro lam b
  have hlam : 0 < lam := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [lam]; linarith
  have hterm : ∀ k : ℕ,
      ((ascPochhammer ℝ k).eval lam / (k ! : ℝ)) *
          ((Polynomial.gegenbauerPoly ℝ lam (n + 2 * k)).eval u /
            (Polynomial.gegenbauerPoly ℝ lam (n + 2 * k)).eval 1) =
        b k * ((Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u -
          (gegenbauerZ (d : ℝ) (((n + 2 * k : ℕ) : ℤ) - 2)).eval u) := by
    intro k
    have hshift := congrArg (Polynomial.eval u) (gegenbauer_shift_sub lam (n + 2 * k))
    simp only [eval_mul, eval_sub, eval_C] at hshift
    rw [show lam + 1 = (d : ℝ) by dsimp only [lam]; ring] at hshift
    have hden : ((n + 2 * k : ℕ) : ℝ) + lam ≠ 0 := by positivity
    have hCeq : (Polynomial.gegenbauerPoly ℝ lam (n + 2 * k)).eval u =
        (lam / (((n + 2 * k : ℕ) : ℝ) + lam)) *
          ((Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u -
            (gegenbauerZ (d : ℝ) (((n + 2 * k : ℕ) : ℤ) - 2)).eval u) := by
      field_simp [hden]; linarith
    rw [hCeq]; dsimp only [b]; ring
  simp_rw [hterm]
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    cases K with
    | zero => simp; ring
    | succ K' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [sum_range_succ]
      have hidx : (((n + 2 * (K' + 1) : ℕ) : ℤ) - 2) = ((n + 2 * K' : ℕ) : ℤ) := by omega
      rw [hidx, gegenbauerZ_ofNat]
      ring

private lemma ascPochhammer_div_factorial_le_pow {lam : ℕ} (hlam : 1 ≤ lam) (k : ℕ) :
    (ascPochhammer ℝ k).eval (lam : ℝ) / (k ! : ℝ) ≤ ((k : ℝ) + (lam : ℝ)) ^ (lam - 1) := by
  have h1 : (ascPochhammer ℝ k).eval (lam : ℝ) / (k ! : ℝ) =
      (Nat.choose (k + lam - 1) (lam - 1) : ℝ) := by
    have hmult : ((k ! : ℕ) : ℝ) * Ring.multichoose (lam : ℝ) k =
        (ascPochhammer ℕ k).smeval (lam : ℝ) := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer (lam : ℝ) k
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at hmult
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [(div_eq_iff hkf).mpr (by rw [mul_comm]; exact hmult.symm)]
    have hcast : (k : ℝ) + (lam : ℝ) - 1 = ((k + lam - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, Ring.choose_natCast,
      Nat.choose_symm_of_eq_add (by omega : k + lam - 1 = k + (lam - 1))]
  rw [h1]
  have hchoose_le : ∀ (N r : ℕ), (Nat.choose N r : ℝ) ≤ (N : ℝ) ^ r := by
    intro N r
    have hle : Nat.choose N r ≤ N ^ r :=
      (by rw [Nat.choose_eq_descFactorial_div_factorial]; exact Nat.div_le_self _ _ :
          Nat.choose N r ≤ Nat.descFactorial N r).trans (Nat.descFactorial_le_pow N r)
    exact_mod_cast hle
  refine (hchoose_le (k + lam - 1) (lam - 1)).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [Nat.cast_sub (by omega)]; push_cast; linarith

private lemma eval_one_gegenbauer_step_ratio {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    (Polynomial.gegenbauerPoly ℝ (lam + 1) m).eval 1 /
        (Polynomial.gegenbauerPoly ℝ lam m).eval 1 =
      (((m : ℝ) + 2 * lam) * ((m : ℝ) + 2 * lam + 1)) / (2 * lam * (2 * lam + 1)) := by
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma (by linarith : 0 < lam + 1) m,
    Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam m]
  have hg1 : Real.Gamma ((m : ℝ) + 2 * (lam + 1)) =
      ((m : ℝ) + 2 * lam + 1) * ((m : ℝ) + 2 * lam) * Real.Gamma ((m : ℝ) + 2 * lam) := by
    rw [show (m : ℝ) + 2 * (lam + 1) = ((m : ℝ) + 2 * lam + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one (by positivity)]; ring
  have hg2 : Real.Gamma (2 * (lam + 1)) =
      (2 * lam + 1) * (2 * lam) * Real.Gamma (2 * lam) := by
    rw [show 2 * (lam + 1) = (2 * lam + 1) + 1 by ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]; ring
  rw [hg1, hg2]
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hG1 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((m : ℝ) + 2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hmf, hG1, hG2, (by linarith : 2 * lam ≠ 0), (by linarith : 2 * lam + 1 ≠ 0)]

private lemma eval_one_gegenbauer_add_two_ratio {lam : ℝ} (hlam : 0 < lam) (m : ℕ) :
    (Polynomial.gegenbauerPoly ℝ lam m).eval 1 /
        (Polynomial.gegenbauerPoly ℝ lam (m + 2)).eval 1 =
      (((m : ℝ) + 1) * ((m : ℝ) + 2)) / (((m : ℝ) + 2 * lam) * ((m : ℝ) + 2 * lam + 1)) := by
  rw [Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam m,
    Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam (m + 2)]
  have hg : Real.Gamma (((m + 2 : ℕ) : ℝ) + 2 * lam) =
      ((m : ℝ) + 2 * lam + 1) * ((m : ℝ) + 2 * lam) * Real.Gamma ((m : ℝ) + 2 * lam) := by
    rw [show ((m + 2 : ℕ) : ℝ) + 2 * lam = ((m : ℝ) + 2 * lam + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]; ring
  have hfac : (((m + 2)! : ℕ) : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hg, hfac]
  have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hG1 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma ((m : ℝ) + 2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hmf, hG1, hG2, (by positivity : (m : ℝ) + 2 * lam ≠ 0),
    (by positivity : (m : ℝ) + 2 * lam + 1 ≠ 0)]

private lemma pochhammer_gegenbauer_abel_bounds {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    let lamN : ℕ := d - 1
    let b : ℕ → ℝ := fun k ↦
      ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ)) *
        ((lamN : ℝ) / (((n + 2 * k : ℕ) : ℝ) + (lamN : ℝ))) /
        (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (n + 2 * k)).eval 1
    let M : ℝ := 2 * MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
      (Real.sin (Real.arccos u)) ^ (-(d : ℝ))
    (∀ k : ℕ, 0 < b k) ∧ 0 < M ∧
      (∀ k : ℕ, b k * |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| ≤
        M / ((k : ℝ) + 1)) ∧
      (∀ k : ℕ, |b k - b (k + 1)| ≤ b k * ((4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1))) := by
  intro lamN b M
  have hlamN : 1 ≤ lamN := by omega
  have hlam_eq : (d : ℝ) - 1 = (lamN : ℝ) := by
    rw [show lamN = d - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
  have hlam : (0 : ℝ) < (lamN : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_eq : (lamN : ℝ) + 1 = (d : ℝ) := by rw [← hlam_eq]; ring
  set θ : ℝ := Real.arccos u
  have hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi :=
    ⟨Real.arccos_pos.mpr hu.2, Real.arccos_lt_pi.mpr hu.1⟩
  have hcos : Real.cos θ = u := Real.cos_arccos hu.1.le hu.2.le
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦ by
    dsimp only [b]
    have hpoch_pos : 0 < (ascPochhammer ℝ k).eval (lamN : ℝ) := by
      induction k with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; positivity
    exact div_pos (mul_pos (div_pos hpoch_pos (Nat.cast_pos.mpr k.factorial_pos))
      (div_pos hlam (by positivity))) (Polynomial.eval_one_gegenbauerPoly_pos hlam _)
  have hM_pos : 0 < M :=
    mul_pos (mul_pos two_pos (MvPolynomial.sphericalLegendreDecayConst_pos (by omega)))
      (Real.rpow_pos_of_pos hsin _)
  have hterm_bd : ∀ k : ℕ,
      b k * |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| ≤ M / ((k : ℝ) + 1) := by
    intro k
    set m : ℕ := n + 2 * k
    have hbern := abs_gegenbauerPoly_cos_le_bernstein (lam := d) (by omega) hθ m
    rw [hcos] at hbern
    have hC1d_pos := Polynomial.eval_one_gegenbauerPoly_pos
      (show (0 : ℝ) < (d : ℝ) by exact_mod_cast (by omega : 0 < d)) m
    have hCd_le : |(Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval u| ≤
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 *
          MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
          (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) := by
      have h1 := (div_le_iff₀ hC1d_pos).mp hbern
      linarith [show MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
        (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 =
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 *
        MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
        (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) by ring]
    have hratio := eval_one_gegenbauer_step_ratio hlam m
    rw [hd_eq] at hratio
    have hbC1 : b k * (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 =
        ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ)) *
        ((((m : ℝ) + 2 * (lamN : ℝ)) * ((m : ℝ) + 2 * (lamN : ℝ) + 1)) /
          (2 * (2 * (lamN : ℝ) + 1) * ((m : ℝ) + (lamN : ℝ)))) := by
      change ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ) *
          ((lamN : ℝ) / ((m : ℝ) + (lamN : ℝ))) /
          (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) m).eval 1) *
        (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 = _
      rw [mul_comm, ← mul_div_assoc, mul_comm ((Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1),
        mul_div_assoc, hratio]
      field_simp [hlam.ne', (by positivity : ((m : ℝ) + (lamN : ℝ)) ≠ 0),
        (by linarith : 2 * (lamN : ℝ) + 1 ≠ 0)]
    have hfrac_le :
        (((m : ℝ) + 2 * (lamN : ℝ)) * ((m : ℝ) + 2 * (lamN : ℝ) + 1)) /
          (2 * (2 * (lamN : ℝ) + 1) * ((m : ℝ) + (lamN : ℝ))) ≤
        2 * ((m : ℝ) + (d : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (m : ℝ) + 2 * (lamN : ℝ) ≤ 2 * ((m : ℝ) + (lamN : ℝ)) := by linarith
      have h2 : (m : ℝ) + 2 * (lamN : ℝ) + 1 ≤
          (2 * (lamN : ℝ) + 1) * ((m : ℝ) + (lamN : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      rw [← hd_eq]
      nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
    have hpoch_le : (ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ) ≤
        ((m : ℝ) + (d : ℝ)) ^ (lamN - 1) :=
      (ascPochhammer_div_factorial_le_pow hlamN k).trans
        (pow_le_pow_left₀ (by positivity) (by
          rw [← hd_eq]; dsimp only [m]; push_cast; linarith) _)
    have hprod_le : b k * (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 ≤
        2 * ((m : ℝ) + (d : ℝ)) ^ lamN := by
      rw [hbC1]
      have hmul := mul_le_mul hpoch_le hfrac_le (by positivity) (by positivity)
      refine hmul.trans_eq ?_
      conv_rhs => rw [show lamN = (lamN - 1) + 1 by omega, pow_succ]
      ring
    have hrpow_split : (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) =
        (((m : ℝ) + (d : ℝ)) ^ d)⁻¹ * (Real.sin θ) ^ (-(d : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hsin.le, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    have hpow_cancel : ((m : ℝ) + (d : ℝ)) ^ lamN * (((m : ℝ) + (d : ℝ)) ^ d)⁻¹ =
        ((m : ℝ) + (d : ℝ))⁻¹ := by
      rw [show d = lamN + 1 by omega, pow_succ, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul]
    have hmd_ge : (k : ℝ) + 1 ≤ (m : ℝ) + (d : ℝ) := by
      dsimp only [m]; push_cast
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    calc b k * |(Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval u|
        ≤ b k * ((Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1 *
            MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
            (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left hCd_le (hb_pos k).le
      _ = (b k * (Polynomial.gegenbauerPoly ℝ (d : ℝ) m).eval 1) *
            MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
            (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) := by ring
      _ ≤ (2 * ((m : ℝ) + (d : ℝ)) ^ lamN) *
            MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
            (((m : ℝ) + (d : ℝ)) * Real.sin θ) ^ (-(d : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hprod_le
              (MvPolynomial.sphericalLegendreDecayConst_pos (by omega)).le)
            (Real.rpow_nonneg (by positivity) _)
      _ = M * (((m : ℝ) + (d : ℝ)) ^ lamN * (((m : ℝ) + (d : ℝ)) ^ d)⁻¹) := by
          rw [hrpow_split]; dsimp only [M]; ring
      _ = M / ((m : ℝ) + (d : ℝ)) := by rw [hpow_cancel, div_eq_mul_inv]
      _ ≤ M / ((k : ℝ) + 1) := div_le_div_of_nonneg_left hM_pos.le (by positivity) hmd_ge
  have hdiff_bd : ∀ k : ℕ, |b k - b (k + 1)| ≤ b k * ((4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1)) := by
    intro k
    set m : ℕ := n + 2 * k
    have hratio_eq : b (k + 1) / b k =
        (((k : ℝ) + (lamN : ℝ)) / ((k : ℝ) + 1)) *
        ((((m : ℝ) + (lamN : ℝ)) / ((m : ℝ) + 2 + (lamN : ℝ))) *
        ((((m : ℝ) + 1) / ((m : ℝ) + 2 * (lamN : ℝ))) *
        (((m : ℝ) + 2) / ((m : ℝ) + 2 * (lamN : ℝ) + 1)))) := by
      dsimp only [b]
      have hpoch_s : (ascPochhammer ℝ (k + 1)).eval (lamN : ℝ) =
          (ascPochhammer ℝ k).eval (lamN : ℝ) * ((lamN : ℝ) + (k : ℝ)) :=
        ascPochhammer_succ_eval k (lamN : ℝ)
      have hfac_s : (((k + 1)! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hC_s := eval_one_gegenbauer_add_two_ratio hlam m
      rw [show n + 2 * (k + 1) = m + 2 by omega, hpoch_s, hfac_s]
      have hpoch_ne : (ascPochhammer ℝ k).eval (lamN : ℝ) ≠ 0 := by
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨j, _, hj⟩; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hCm : (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) m).eval 1 ≠ 0 :=
        (Polynomial.eval_one_gegenbauerPoly_pos hlam m).ne'
      have hCm2 : (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (m + 2)).eval 1 ≠ 0 :=
        (Polynomial.eval_one_gegenbauerPoly_pos hlam (m + 2)).ne'
      have hstep :
          ((ascPochhammer ℝ k).eval (lamN : ℝ) * ((lamN : ℝ) + (k : ℝ)) /
              (((k : ℝ) + 1) * (k ! : ℝ)) *
              ((lamN : ℝ) / (((m + 2 : ℕ) : ℝ) + (lamN : ℝ))) /
              (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (m + 2)).eval 1) /
          ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ) *
              ((lamN : ℝ) / ((m : ℝ) + (lamN : ℝ))) /
              (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) m).eval 1) =
          (((k : ℝ) + (lamN : ℝ)) / ((k : ℝ) + 1)) *
          (((m : ℝ) + (lamN : ℝ)) / ((m : ℝ) + 2 + (lamN : ℝ))) *
          ((Polynomial.gegenbauerPoly ℝ (lamN : ℝ) m).eval 1 /
            (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (m + 2)).eval 1) := by
        push_cast
        field_simp [hpoch_ne, hkf, hlam.ne', hCm, hCm2,
          (by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + (lamN : ℝ) ≠ 0),
          (by positivity : (m : ℝ) + 2 + (lamN : ℝ) ≠ 0)]
        ring
      rw [hstep, hC_s]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0),
        (by positivity : (m : ℝ) + 2 + (lamN : ℝ) ≠ 0),
        (by positivity : (m : ℝ) + 2 * (lamN : ℝ) ≠ 0),
        (by positivity : (m : ℝ) + 2 * (lamN : ℝ) + 1 ≠ 0)]
    set f1 : ℝ := ((k : ℝ) + (lamN : ℝ)) / ((k : ℝ) + 1)
    set f2 : ℝ := ((m : ℝ) + (lamN : ℝ)) / ((m : ℝ) + 2 + (lamN : ℝ))
    set f3 : ℝ := ((m : ℝ) + 1) / ((m : ℝ) + 2 * (lamN : ℝ))
    set f4 : ℝ := ((m : ℝ) + 2) / ((m : ℝ) + 2 * (lamN : ℝ) + 1)
    have hlam1R : (1 : ℝ) ≤ (lamN : ℝ) := by exact_mod_cast hlamN
    have hf1_ge : 1 ≤ f1 := by
      dsimp only [f1]; rw [one_le_div (by positivity)]; linarith
    have hf1_le : f1 ≤ 1 + (lamN : ℝ) / ((k : ℝ) + 1) := by
      dsimp only [f1]; rw [div_le_iff₀ (by positivity)]
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; linarith
    have hf2_nn : 0 ≤ f2 := by positivity
    have hf2_le : f2 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hf3_nn : 0 ≤ f3 := by positivity
    have hf3_le : f3 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hf4_nn : 0 ≤ f4 := by positivity
    have hf4_le : f4 ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h1f2 : 1 - f2 ≤ 2 / ((k : ℝ) + 1) := by
      have hden : (k : ℝ) + 1 ≤ (m : ℝ) + 2 + (lamN : ℝ) := by dsimp only [m]; push_cast; linarith
      have heq : 1 - f2 = 2 / ((m : ℝ) + 2 + (lamN : ℝ)) := by
        dsimp only [f2]; field_simp [(by positivity : (m : ℝ) + 2 + (lamN : ℝ) ≠ 0)]; ring
      rw [heq]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    have h1f3 : 1 - f3 ≤ (2 * (lamN : ℝ)) / ((k : ℝ) + 1) := by
      have hden : (k : ℝ) + 1 ≤ (m : ℝ) + 2 * (lamN : ℝ) := by
        dsimp only [m]; push_cast; linarith
      have heq : 1 - f3 = (2 * (lamN : ℝ) - 1) / ((m : ℝ) + 2 * (lamN : ℝ)) := by
        dsimp only [f3]; field_simp [(by positivity : (m : ℝ) + 2 * (lamN : ℝ) ≠ 0)]; ring
      rw [heq]
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have h1f4 : 1 - f4 ≤ (2 * (lamN : ℝ)) / ((k : ℝ) + 1) := by
      have hden : (k : ℝ) + 1 ≤ (m : ℝ) + 2 * (lamN : ℝ) + 1 := by
        dsimp only [m]; push_cast; linarith
      have heq : 1 - f4 = (2 * (lamN : ℝ) - 1) / ((m : ℝ) + 2 * (lamN : ℝ) + 1) := by
        dsimp only [f4]; field_simp [(by positivity : (m : ℝ) + 2 * (lamN : ℝ) + 1 ≠ 0)]; ring
      rw [heq]
      exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
    have hprod_lb : 1 - f2 * (f3 * f4) ≤ (1 - f2) + (1 - f3) + (1 - f4) := by
      have h1 : 1 - f2 * (f3 * f4) = (1 - f2) + f2 * (1 - f3) + (f2 * f3) * (1 - f4) := by ring
      rw [h1]
      have hf23_le : f2 * f3 ≤ 1 := (mul_le_of_le_one_left hf3_nn hf2_le).trans hf3_le
      nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr hf3_le) hf2_le,
        mul_le_of_le_one_left (sub_nonneg.mpr hf4_le) hf23_le]
    have hratio_lb : f2 * (f3 * f4) ≤ b (k + 1) / b k := by
      rw [hratio_eq]
      exact le_mul_of_one_le_left (mul_nonneg hf2_nn (mul_nonneg hf3_nn hf4_nn)) hf1_ge
    have hratio_ub : b (k + 1) / b k ≤ f1 := by
      rw [hratio_eq]
      have hf34_le : f3 * f4 ≤ 1 := (mul_le_of_le_one_left hf4_nn hf3_le).trans hf4_le
      have hf234_le : f2 * (f3 * f4) ≤ 1 :=
        (mul_le_of_le_one_left (mul_nonneg hf3_nn hf4_nn) hf2_le).trans hf34_le
      exact mul_le_of_le_one_right (by linarith) hf234_le
    have habs_ratio : |1 - b (k + 1) / b k| ≤ (4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [abs_le]
      constructor
      · have h1 : b (k + 1) / b k - 1 ≤ (lamN : ℝ) / ((k : ℝ) + 1) := by linarith
        have h2 : (lamN : ℝ) / ((k : ℝ) + 1) ≤ (4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      · have hsum : (1 - f2) + (1 - f3) + (1 - f4) ≤ (4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1) := by
          have : 2 / ((k : ℝ) + 1) + 2 * (lamN : ℝ) / ((k : ℝ) + 1) +
              2 * (lamN : ℝ) / ((k : ℝ) + 1) = (4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1) := by ring
          linarith
        linarith
    have hrewrite : b k - b (k + 1) = b k * (1 - b (k + 1) / b k) := by
      field_simp [(hb_pos k).ne']
    rw [hrewrite, abs_mul, abs_of_pos (hb_pos k)]
    exact mul_le_mul_of_nonneg_left habs_ratio (hb_pos k).le
  exact ⟨hb_pos, hM_pos, hterm_bd, hdiff_bd⟩

/-- **Pointwise convergence of the Pochhammer-weighted Gegenbauer series on `(-1, 1)`**:
for `2 ≤ d`, `n : ℕ`, and `u ∈ (-1, 1)`, the partial sums
`∑ k ∈ range K, ((d - 1)_k / k!) * (C_{n+2k}^{d-1}(u) / C_{n+2k}^{d-1}(1))` converge to a
finite limit as `K → ∞`. -/
theorem exists_tendsto_pochhammer_gegenbauer_series {d : ℕ} (hd : 2 ≤ d) (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ L : ℝ, Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
          ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
            (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1))
      Filter.atTop (𝓝 L) := by
  set lamN : ℕ := d - 1
  have hlam_eq : (d : ℝ) - 1 = (lamN : ℝ) := by
    rw [show lamN = d - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
  set b : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ)) *
      ((lamN : ℝ) / (((n + 2 * k : ℕ) : ℝ) + (lamN : ℝ))) /
      (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (n + 2 * k)).eval 1
  set M : ℝ := 2 * MvPolynomial.sphericalLegendreDecayConst (2 * d + 2) *
    (Real.sin (Real.arccos u)) ^ (-(d : ℝ))
  obtain ⟨hb_pos, _, hterm_bd, hdiff_bd⟩ := pochhammer_gegenbauer_abel_bounds hd n hu
  have hs_summable : Summable (fun k : ℕ ↦
      (b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u) := by
    have hp2 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-2 : ℝ)) := by
      have h0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      refine ((summable_nat_add_iff 1).mpr h0).congr fun k ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast]
    refine Summable.of_norm_bounded (hp2.mul_left ((4 * (lamN : ℝ) + 2) * M)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |b k - b (k + 1)| * |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u|
        ≤ (b k * ((4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1))) *
            |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| :=
          mul_le_mul_of_nonneg_right (hdiff_bd k) (abs_nonneg _)
      _ = ((4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1)) *
            (b k * |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u|) := by ring
      _ ≤ ((4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1)) * (M / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (hterm_bd k) (by positivity)
      _ = (4 * (lamN : ℝ) + 2) * M * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
            Real.rpow_natCast]
          field_simp
  have hbd_zero : Filter.Tendsto
      (fun k : ℕ ↦ b k * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u)
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ M / ((k : ℝ) + 1)) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hb_pos k)]
      exact hterm_bd k
    · simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul M
  set S_lim : ℝ := ∑' k : ℕ,
    (b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u
  refine ⟨0 - b 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u + S_lim, ?_⟩
  have hsum_tend : Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range (K - 1),
        (b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u)
      Filter.atTop (𝓝 S_lim) :=
    hs_summable.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  have hbd_shift : Filter.Tendsto
      (fun K : ℕ ↦ b (K - 1) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * (K - 1))).eval u)
      Filter.atTop (𝓝 0) :=
    hbd_zero.comp (tendsto_sub_atTop_nat 1)
  have hcomb :=
    (hbd_shift.sub (tendsto_const_nhds (x := b 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u))).add
      hsum_tend
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have htel := sum_ascPochhammer_div_factorial_mul_gegenbauer_telescoping hd n u K
  dsimp only at htel
  rw [hlam_eq] at htel ⊢
  rw [htel]
  simp [b, show K ≠ 0 by omega]

/-- **Uniform `(1 - u^2)^{d - 3/2}`-weighted bound on the Pochhammer-weighted Gegenbauer partial
sums**: for `3 ≤ d` and `n : ℕ`, there exists `C ≥ 0` independent of `K` and `u ∈ (-1, 1)` such
that
`(1 - u^2)^{d - 3/2} * |∑ k < K, ((d - 1)_k / k!) * C_{n+2k}^{d-1}(u) / C_{n+2k}^{d-1}(1)| ≤ C`.
-/
theorem exists_uniform_bound_weighted_pochhammer_gegenbauer_series {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) {u : ℝ}, u ∈ Set.Ioo (-1 : ℝ) 1 →
      (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
        |∑ k ∈ Finset.range K,
          ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
            ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval u /
              (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1)| ≤ C := by
  set lamN : ℕ := d - 1
  have hlam_eq : (d : ℝ) - 1 = (lamN : ℝ) := by
    rw [show lamN = d - 1 from rfl, Nat.cast_sub (by omega), Nat.cast_one]
  set b : ℕ → ℝ := fun k ↦
    ((ascPochhammer ℝ k).eval (lamN : ℝ) / (k ! : ℝ)) *
      ((lamN : ℝ) / (((n + 2 * k : ℕ) : ℝ) + (lamN : ℝ))) /
      (Polynomial.gegenbauerPoly ℝ (lamN : ℝ) (n + 2 * k)).eval 1
  let B₀ : ℝ := b 0 * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n - 2)).eval 1
  let A : ℝ := 2 * MvPolynomial.sphericalLegendreDecayConst (2 * d + 2)
  let C : ℝ := A * (1 + 2 * (4 * (lamN : ℝ) + 2)) + B₀
  have hA_pos : 0 < A :=
    mul_pos two_pos (MvPolynomial.sphericalLegendreDecayConst_pos (by omega))
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB₀_nn : 0 ≤ B₀ := by
    have hb0 : 0 ≤ b 0 := by
      dsimp only [b]
      have hlam : (0 : ℝ) < (lamN : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_nonneg (mul_nonneg (by simp) (div_nonneg hlam.le (by positivity)))
        (Polynomial.eval_one_gegenbauerPoly_pos hlam _).le
    exact mul_nonneg hb0 (Polynomial.eval_one_gegenbauerPoly_pos hdpos (n - 2)).le
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC_nn, fun K u hu ↦ ?_⟩
  have h1u_pos : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have h1u_le : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  have hw_nonneg : 0 ≤ (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) := Real.rpow_nonneg h1u_pos.le _
  have hd3R : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hw_le_one : (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) ≤ 1 :=
    Real.rpow_le_one h1u_pos.le h1u_le (by linarith)
  have hinv_sum (N : ℕ) : ∑ k ∈ Finset.range N, ((k : ℝ) + 1) ^ (-2 : ℝ) ≤ 2 := by
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ']
      have h0 : ((0 : ℕ) : ℝ) + 1 = 1 := by simp
      rw [h0, Real.one_rpow]
      have htel : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-2 : ℝ) ≤
          ∑ k ∈ Finset.range N, ((1 / ((k : ℝ) + 1)) - (1 / ((k : ℝ) + 2))) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring,
          show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
          Real.rpow_natCast, inv_eq_one_div]
        have heq : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          field_simp; ring
        rw [heq]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) N
      have htel_eq : ∑ k ∈ Finset.range N, ((1 / ((k : ℝ) + 1)) - (1 / ((k : ℝ) + 2))) =
          1 - 1 / ((N : ℝ) + 1) := by
        simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hsub
      linarith [show 0 ≤ 1 / ((N : ℝ) + 1) by positivity]
  have htel := sum_ascPochhammer_div_factorial_mul_gegenbauer_telescoping (by omega : 2 ≤ d) n u K
  dsimp only at htel
  rw [hlam_eq] at htel ⊢
  rw [htel]
  cases K with
  | zero => simpa using hC_nn
  | succ K' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    obtain ⟨hb_pos, _, hterm_bd, hdiff_bd⟩ :=
      pochhammer_gegenbauer_abel_bounds (by omega : 2 ≤ d) n hu
    set M : ℝ := A * (Real.sin (Real.arccos u)) ^ (-(d : ℝ))
    have hsin_sq : (Real.sin (Real.arccos u)) ^ 2 = 1 - u ^ 2 := by
      rw [Real.sin_arccos, Real.sq_sqrt h1u_pos.le]
    have hsin_pos : 0 < Real.sin (Real.arccos u) :=
      Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hu.2) (Real.arccos_lt_pi.mpr hu.1)
    have hsin_le : Real.sin (Real.arccos u) ≤ 1 := Real.sin_le_one _
    have hwM : (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) * M ≤ A := by
      have hrpow_sin : (Real.sin (Real.arccos u)) ^ (-(d : ℝ)) =
          (1 - u ^ 2) ^ (-((d : ℝ) / 2)) := by
        rw [← hsin_sq, ← Real.rpow_natCast (Real.sin (Real.arccos u)) 2,
          ← Real.rpow_mul hsin_pos.le]
        congr 1; push_cast; ring
      have hexp : (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) * (1 - u ^ 2) ^ (-((d : ℝ) / 2)) =
          (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2) := by
        rw [← Real.rpow_add h1u_pos]; congr 1; ring
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hrp_le : (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2) ≤ 1 :=
        Real.rpow_le_one h1u_pos.le h1u_le (by linarith)
      dsimp only [M]
      rw [hrpow_sin, ← mul_assoc, mul_comm _ A, mul_assoc, hexp]
      exact (mul_le_mul_of_nonneg_left hrp_le hA_pos.le).trans_eq (mul_one A)
    have hterm_bd' : ∀ k : ℕ,
        |b k * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| ≤ M / ((k : ℝ) + 1) :=
      fun k ↦ by rw [abs_mul, abs_of_pos (hb_pos k)]; exact hterm_bd k
    have hbd_top : |b K' * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * K')).eval u| ≤ M := by
      refine (hterm_bd' K').trans ?_
      exact div_le_self (mul_nonneg hA_pos.le (Real.rpow_nonneg hsin_pos.le _))
        (by linarith [Nat.cast_nonneg (α := ℝ) K'])
    have hbd_z : |b 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u| ≤ B₀ := by
      rw [abs_mul, abs_of_pos (hb_pos 0)]
      refine mul_le_mul_of_nonneg_left ?_ (hb_pos 0).le
      by_cases hn2 : 2 ≤ n
      · have hnonneg : 0 ≤ (n : ℤ) - 2 := by omega
        have htoNat : ((n : ℤ) - 2).toNat = n - 2 := by omega
        rw [gegenbauerZ_of_nonneg _ hnonneg, htoNat]
        exact Polynomial.abs_gegenbauerPoly_eval_le_eval_one hdpos (n - 2) ⟨hu.1.le, hu.2.le⟩
      · rw [gegenbauerZ_of_neg _ (by omega), eval_zero, abs_zero]
        exact (Polynomial.eval_one_gegenbauerPoly_pos hdpos (n - 2)).le
    have hbd_sum : |∑ k ∈ Finset.range K',
          (b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| ≤
        (4 * (lamN : ℝ) + 2) * M * 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range K',
              |(b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u|
          ≤ ∑ k ∈ Finset.range K',
              (4 * (lamN : ℝ) + 2) * M * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [abs_mul]
            calc |b k - b (k + 1)| * |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u|
                ≤ (b k * ((4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1))) *
                    |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| :=
                  mul_le_mul_of_nonneg_right (hdiff_bd k) (abs_nonneg _)
              _ = ((4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1)) *
                    (b k * |(Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u|) := by ring
              _ ≤ ((4 * (lamN : ℝ) + 2) / ((k : ℝ) + 1)) * (M / ((k : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left (hterm_bd k) (by positivity)
              _ = (4 * (lamN : ℝ) + 2) * M * ((k : ℝ) + 1) ^ (-2 : ℝ) := by
                  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
                    Real.rpow_natCast]
                  field_simp
        _ = (4 * (lamN : ℝ) + 2) * M * ∑ k ∈ Finset.range K', ((k : ℝ) + 1) ^ (-2 : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 * (lamN : ℝ) + 2) * M * 2 :=
            mul_le_mul_of_nonneg_left (hinv_sum K') (by
              have hM_nn : 0 ≤ M := mul_nonneg hA_pos.le (Real.rpow_nonneg hsin_pos.le _)
              positivity)
    have htri : |b K' * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * K')).eval u -
          b 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u +
          ∑ k ∈ Finset.range K',
            (b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u| ≤
        M * (1 + 2 * (4 * (lamN : ℝ) + 2)) + B₀ := by
      have h1 := abs_add_le
        (b K' * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * K')).eval u -
          b 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u)
        (∑ k ∈ Finset.range K',
          (b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u)
      have h2 := abs_sub
        (b K' * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * K')).eval u)
        (b 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u)
      linarith
    calc (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) *
          |b K' * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * K')).eval u -
            b 0 * (gegenbauerZ (d : ℝ) ((n : ℤ) - 2)).eval u +
            ∑ k ∈ Finset.range K',
              (b k - b (k + 1)) * (Polynomial.gegenbauerPoly ℝ (d : ℝ) (n + 2 * k)).eval u|
        ≤ (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) * (M * (1 + 2 * (4 * (lamN : ℝ) + 2)) + B₀) :=
          mul_le_mul_of_nonneg_left htri hw_nonneg
      _ = ((1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) * M) * (1 + 2 * (4 * (lamN : ℝ) + 2)) +
            (1 - u ^ 2) ^ ((d : ℝ) - 3 / 2) * B₀ := by ring
      _ ≤ A * (1 + 2 * (4 * (lamN : ℝ) + 2)) + 1 * B₀ :=
          add_le_add (mul_le_mul_of_nonneg_right hwM (by positivity))
            (mul_le_mul_of_nonneg_right hw_le_one hB₀_nn)
      _ = C := by dsimp only [C]; ring

/-- **Endpoint divergence of the unweighted Pochhammer--Gegenbauer series at `u = 1`**: for
`2 ≤ d` and `n : ℕ`, every term at `u = 1` is at least `1`, so the unweighted partial sums do not
converge to any finite limit. -/
theorem not_tendsto_pochhammer_gegenbauer_series_at_one {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K,
        ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
          ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1 /
            (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1))
      Filter.atTop (𝓝 L) := by
  have hlam : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hge_one : ∀ k : ℕ, 1 ≤ (ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ) := by
    intro k
    rw [one_le_div (Nat.cast_pos.mpr k.factorial_pos)]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_pos (α := ℝ).mpr k.factorial_pos]
  have hsum_ge : ∀ K : ℕ, (K : ℝ) ≤ ∑ k ∈ Finset.range K,
      ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
        ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1 /
          (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1) := by
    intro K
    calc (K : ℝ) = ∑ _k ∈ Finset.range K, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ by
        rw [div_self (Polynomial.eval_one_gegenbauerPoly_pos hlam _).ne', mul_one]
        exact hge_one k
  rintro ⟨L, hL⟩
  have hbdd : ∀ᶠ K : ℕ in Filter.atTop,
      (∑ k ∈ Finset.range K,
        ((ascPochhammer ℝ k).eval ((d : ℝ) - 1) / (k ! : ℝ)) *
          ((Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1 /
            (Polynomial.gegenbauerPoly ℝ ((d : ℝ) - 1) (n + 2 * k)).eval 1)) < L + 1 :=
    hL.eventually (gt_mem_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbdd
  obtain ⟨K, hKN, hKL⟩ : ∃ K : ℕ, N ≤ K ∧ L + 1 ≤ (K : ℝ) := by
    obtain ⟨M, hM⟩ := exists_nat_ge (L + 1)
    exact ⟨max N M, le_max_left _ _, hM.trans (Nat.cast_le.mpr (le_max_right _ _))⟩
  linarith [hN K hKN, hsum_ge K]

end BernsteinAndSeries

end Papers.arxiv_2208_02167

end
