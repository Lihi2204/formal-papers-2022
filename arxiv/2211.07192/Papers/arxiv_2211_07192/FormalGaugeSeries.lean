module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v3), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2211_07192.SeibergWitten

import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# All-Orders Formal Power Series for Noncommutative Gauge Fields and Seiberg–Witten Maps

Building on `Papers.arxiv_2211_07192.SeibergWitten`, this module formalizes the exact all-orders
formal power series in `FormalStarSeries (ncPlaneStarCoeffs r)` (`C^∞(ℝ²)[[\vartheta]]`) for the
noncommutative `U(1)_⋆` gauge potentials, effective magnetic field, and Seiberg–Witten maps of
Chowdhury and Chowdhury (`arXiv:2211.07192`, Sections 1, 3, 4, and Appendix Section 6):
- the Catalan formal power series `bBarSeries`, `ncGaugeFullSeriesX`, and `ncGaugeFullSeriesY`
  for `(1.8)`, `(3.20)–(3.21)`, `(4.9)`, `(4.15)`, and `(6.1)–(6.2)`, together with exact
  all-orders curl, noncommutative Yang–Mills field-strength, and covariant-momentum commutator
  identities;
- the geometric and central-binomial formal power series `swMagFieldSeries`, `swBBarSeries`,
  `swGaugeFullSeriesX`, `swGaugeFullSeriesY`, and `swFieldStrengthSeries` for `(4.1)`, `(4.3)`,
  `(4.10)`, `(4.14)`, and `(4.19)`, together with their all-orders product and field-strength
  identities.

## Main declarations

* `Papers.arxiv_2211_07192.bBarSeries`, `Papers.arxiv_2211_07192.ncGaugeFullSeriesX`,
  `Papers.arxiv_2211_07192.ncGaugeFullSeriesY`: all-orders Catalan formal power series for
  `\bar{B}(r, \vartheta)`, `A^{nc}_x`, and `A^{nc}_y` in terms of `B`.
* `Papers.arxiv_2211_07192.ncGaugeFullSeries_curl_eq`,
  `Papers.arxiv_2211_07192.ncGaugeFullSeries_fieldStrength_eq`,
  `Papers.arxiv_2211_07192.ncGaugeFullSeries_kinMom_comm_eq`: all-orders `(3.20)`,
  `(3.21)`/`(4.15)`, and `(4.9)` identities.
* `Papers.arxiv_2211_07192.swMagFieldSeries`, `Papers.arxiv_2211_07192.swBBarSeries`,
  `Papers.arxiv_2211_07192.swGaugeFullSeriesX`, `Papers.arxiv_2211_07192.swGaugeFullSeriesY`,
  `Papers.arxiv_2211_07192.swFieldStrengthSeries`: all-orders Seiberg–Witten formal power
  series for `(4.1)`, `(4.3)`, `(4.10)`, `(4.14)`, and `(4.19)`.
* `Papers.arxiv_2211_07192.swMagFieldSeries_mul_inv`,
  `Papers.arxiv_2211_07192.swGaugeFullSeries_fieldStrength_eq`: all-orders Seiberg–Witten
  algebraic identities `(4.1)` and `(4.19)`.

## Source correspondence

From `main.tex`:
* `(1.8)`, `(3.20)–(3.21)`, `(4.9)`, `(4.15)`, `(6.1)–(6.2)`: `bBarSeries`, `ncGaugeFullSeriesX`,
  `ncGaugeFullSeriesY`, and their all-orders identities.
* `(4.1)`, `(4.3)`, `(4.10)`, `(4.14)`, `(4.19)`: `swMagFieldSeries`, `swBBarSeries`,
  `swGaugeFullSeriesX`, `swGaugeFullSeriesY`, `swFieldStrengthSeries`, and their all-orders
  identities.

## Formalization Notes

None for the all-orders formal series identities in this module.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

open scoped Papers.arxiv_2211_07192

section CoordinateStarCommutator

private theorem ncPlaneStarCoeffs_zero_coordY_coordX (r : ℝ) :
    ncPlaneStarCoeffs r 0 coordY coordX = ncPlaneStarCoeffs r 0 coordX coordY := by
  simp [ncPlaneStarCoeffs_def, ncStarCoeffs_def, mul_comm]

private theorem ncPlaneStarCoeffs_one_comm_coordY_coordX (r : ℝ) :
    ncPlaneStarCoeffs r 1 coordY coordX - ncPlaneStarCoeffs r 1 coordX coordY =
      (-Complex.I) • (1 : SmoothPlane) := by
  rw [← FormalStarSeries.starPoissonBracket_apply, ncPlaneStarCoeffs_def, ncStarCoeffs_def,
    FormalStarSeries.starPoissonBracket_expBidiffCoeffs, ncStarWeightLeft_sub_ncStarWeightRight,
    smoothPartialX_coordY, smoothPartialY_coordX, smoothPartialY_coordY, smoothPartialX_coordX]
  ext p; simp

private theorem smoothPartialX_iterate_zero (k : ℕ) :
    (smoothPartialX^[k]) (0 : SmoothPlane) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, smoothPartialX.map_zero]

private theorem smoothPartialY_iterate_zero (k : ℕ) :
    (smoothPartialY^[k]) (0 : SmoothPlane) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, smoothPartialY.map_zero]

private theorem smoothPartial_iterate_coordY_zero {i j : ℕ} (hij : 2 ≤ i + j) :
    (smoothPartialX^[i]) ((smoothPartialY^[j]) coordY) = 0 := by
  rcases i with _ | i
  · rcases j with _ | _ | j
    · omega
    · omega
    · rw [Function.iterate_zero_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        smoothPartialY_coordY, smoothPartialY.map_one_eq_zero, smoothPartialY_iterate_zero]
  · rw [Function.iterate_succ_apply]
    have hcomm : ∀ m : ℕ, smoothPartialX ((smoothPartialY^[m]) coordY) =
        (smoothPartialY^[m]) (smoothPartialX coordY) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', smoothPartialX_comm_smoothPartialY, ih,
          Function.iterate_succ_apply']
    rw [hcomm, smoothPartialX_coordY, smoothPartialY_iterate_zero, smoothPartialX_iterate_zero]

private theorem smoothPartial_iterate_coordX_zero {i j : ℕ} (hij : 2 ≤ i + j) :
    (smoothPartialX^[i]) ((smoothPartialY^[j]) coordX) = 0 := by
  rcases j with _ | j
  · rcases i with _ | _ | i
    · omega
    · omega
    · rw [Function.iterate_zero_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
        smoothPartialX_coordX, smoothPartialX.map_one_eq_zero, smoothPartialX_iterate_zero]
  · rw [Function.iterate_succ_apply, smoothPartialY_coordX, smoothPartialY_iterate_zero,
      smoothPartialX_iterate_zero]

private theorem ncPlaneStarCoeffs_add_two_coordY_coordX (r : ℝ) (m : ℕ) :
    ncPlaneStarCoeffs r (m + 2) coordY coordX = 0 := by
  rw [ncPlaneStarCoeffs_def, ncStarCoeffs_def, LinearMap.expBidiffCoeffs_apply_apply]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [smoothPartial_iterate_coordY_zero (by omega), zero_mul, smul_zero]

private theorem ncPlaneStarCoeffs_add_two_coordX_coordY (r : ℝ) (m : ℕ) :
    ncPlaneStarCoeffs r (m + 2) coordX coordY = 0 := by
  rw [ncPlaneStarCoeffs_def, ncStarCoeffs_def, LinearMap.expBidiffCoeffs_apply_apply]
  refine Finset.sum_eq_zero fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [smoothPartial_iterate_coordX_zero (by omega), zero_mul, smul_zero]

private theorem coordY_series_comm_coordX_series_coeff (r : ℝ) (α β : ℕ → ℝ)
    (f g : FormalStarSeries (ncPlaneStarCoeffs r))
    (hf : ∀ n, f.coeff n = (α n : ℂ) • coordY)
    (hg : ∀ n, g.coeff n = (β n : ℂ) • coordX) :
    (f * g - g * f).coeff 0 = 0 ∧
      ∀ k : ℕ, (f * g - g * f).coeff (k + 1) =
        (-Complex.I * ((∑ ij ∈ Finset.antidiagonal k, α ij.1 * β ij.2 : ℝ) : ℂ)) •
          (1 : SmoothPlane) := by
  have hdiff : ∀ n : ℕ, (f * g - g * f).coeff n =
      ∑ i ∈ Finset.antidiagonal n, ∑ j ∈ Finset.antidiagonal i.2,
        ((α j.1 * β j.2 : ℝ) : ℂ) •
          (ncPlaneStarCoeffs r i.1 coordY coordX - ncPlaneStarCoeffs r i.1 coordX coordY) := by
    intro n
    rw [FormalStarSeries.coeff_sub, FormalStarSeries.coeff_mul, FormalStarSeries.coeff_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hswap :
        ∑ j ∈ Finset.antidiagonal i.2, ncPlaneStarCoeffs r i.1 (g.coeff j.1) (f.coeff j.2) =
          ∑ j ∈ Finset.antidiagonal i.2,
            ((α j.1 * β j.2 : ℝ) : ℂ) • ncPlaneStarCoeffs r i.1 coordX coordY := by
      refine Finset.sum_bijective Prod.swap
        ⟨Prod.swap_injective, fun p ↦ ⟨p.swap, Prod.swap_swap p⟩⟩
        (fun j ↦ ?_) (fun j _ ↦ ?_)
      · simp [Finset.mem_antidiagonal, add_comm]
      · simp only [Prod.fst_swap, Prod.snd_swap, hg, hf, map_smul, LinearMap.smul_apply,
          smul_smul, ← Complex.ofReal_mul]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hf, hg, map_smul, LinearMap.smul_apply, smul_smul, ← Complex.ofReal_mul,
      mul_comm (β j.2) (α j.1), ← smul_sub]
  refine ⟨?_, ?_⟩
  · rw [hdiff 0]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_antidiagonal] at hi
    rcases i with ⟨_ | m, _⟩
    · simp [ncPlaneStarCoeffs_zero_coordY_coordX]
    · omega
  · intro k
    rw [hdiff (k + 1), Finset.sum_eq_single (1, k)]
    · simp only [ncPlaneStarCoeffs_one_comm_coordY_coordX, smul_smul, ← Finset.sum_smul,
        Complex.ofReal_sum, ← Finset.mul_sum, mul_comm _ (-Complex.I)]
    · rintro ⟨_ | _ | m, l⟩ hil hne
      · simp [ncPlaneStarCoeffs_zero_coordY_coordX]
      · rw [Finset.mem_antidiagonal] at hil
        exact False.elim (hne (Prod.ext rfl (by omega)))
      · simp [ncPlaneStarCoeffs_add_two_coordY_coordX, ncPlaneStarCoeffs_add_two_coordX_coordY]
    · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (by omega))).elim

end CoordinateStarCommutator

section AllOrdersNCGaugeSeries

/-- All-orders Catalan formal power series `(1.8)` / `(3.20)` for the effective magnetic field
`\bar{B}(r, \vartheta)` in `FormalStarSeries (ncPlaneStarCoeffs r)`. -/
noncomputable def bBarSeries (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) where
  toPowerSeries := PowerSeries.mk fun n ↦
    ((B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • (1 : SmoothPlane)

theorem bBarSeries_def (r e ħ B : ℝ) :
    bBarSeries r e ħ B =
      { toPowerSeries := PowerSeries.mk fun n ↦
          ((B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) •
            (1 : SmoothPlane) } := rfl

@[simp] theorem coeff_bBarSeries (r e ħ B : ℝ) (n : ℕ) :
    (bBarSeries r e ħ B).coeff n =
      ((B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • (1 : SmoothPlane) := by
  rw [bBarSeries_def, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]

/-- All-orders Catalan formal power series `(1.8)` / `(6.1)` for the noncommutative `U(1)_⋆`
gauge field `x`-component `A^{nc}_x` in terms of `B`. -/
noncomputable def ncGaugeFullSeriesX (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) where
  toPowerSeries := PowerSeries.mk fun n ↦
    (((r - 1) * B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • coordY

theorem ncGaugeFullSeriesX_def (r e ħ B : ℝ) :
    ncGaugeFullSeriesX r e ħ B =
      { toPowerSeries := PowerSeries.mk fun n ↦
          (((r - 1) * B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) •
            coordY } := rfl

@[simp] theorem coeff_ncGaugeFullSeriesX (r e ħ B : ℝ) (n : ℕ) :
    (ncGaugeFullSeriesX r e ħ B).coeff n =
      (((r - 1) * B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • coordY := by
  rw [ncGaugeFullSeriesX_def, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]

/-- All-orders Catalan formal power series `(1.8)` / `(6.2)` for the noncommutative `U(1)_⋆`
gauge field `y`-component `A^{nc}_y` in terms of `B`. -/
noncomputable def ncGaugeFullSeriesY (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) where
  toPowerSeries := PowerSeries.mk fun n ↦
    ((r * B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • coordX

theorem ncGaugeFullSeriesY_def (r e ħ B : ℝ) :
    ncGaugeFullSeriesY r e ħ B =
      { toPowerSeries := PowerSeries.mk fun n ↦
          ((r * B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • coordX } := rfl

@[simp] theorem coeff_ncGaugeFullSeriesY (r e ħ B : ℝ) (n : ℕ) :
    (ncGaugeFullSeriesY r e ħ B).coeff n =
      ((r * B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • coordX := by
  rw [ncGaugeFullSeriesY_def, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]

/-- Order-`0` agreement of `ncGaugeFullSeriesX` with `ncGaugeSeriesX` (`(6.1)`). -/
theorem coeff_zero_ncGaugeFullSeriesX (r e ħ B : ℝ) :
    (ncGaugeFullSeriesX r e ħ B).coeff 0 = (ncGaugeSeriesX r e ħ B).coeff 0 := by
  simp [catalan_zero]

/-- Order-`1` agreement of `ncGaugeFullSeriesX` with `ncGaugeSeriesX` (`(6.1)`). -/
theorem coeff_one_ncGaugeFullSeriesX (r e ħ B : ℝ) :
    (ncGaugeFullSeriesX r e ħ B).coeff 1 = (ncGaugeSeriesX r e ħ B).coeff 1 := by
  simp only [coeff_ncGaugeFullSeriesX, coeff_one_ncGaugeSeriesX, catalan_one, Nat.cast_one,
    pow_one]
  congr 1; push_cast; ring

/-- Order-`0` agreement of `ncGaugeFullSeriesY` with `ncGaugeSeriesY` (`(6.2)`). -/
theorem coeff_zero_ncGaugeFullSeriesY (r e ħ B : ℝ) :
    (ncGaugeFullSeriesY r e ħ B).coeff 0 = (ncGaugeSeriesY r e ħ B).coeff 0 := by
  simp [catalan_zero]

/-- Order-`1` agreement of `ncGaugeFullSeriesY` with `ncGaugeSeriesY` (`(6.2)`). -/
theorem coeff_one_ncGaugeFullSeriesY (r e ħ B : ℝ) :
    (ncGaugeFullSeriesY r e ħ B).coeff 1 = (ncGaugeSeriesY r e ħ B).coeff 1 := by
  simp only [coeff_ncGaugeFullSeriesY, coeff_one_ncGaugeSeriesY, catalan_one, Nat.cast_one,
    pow_one]
  congr 1; push_cast; ring

/-- All-orders curl identity `(3.20)`:
`∂_x A^{nc}_y - ∂_y A^{nc}_x = \bar{B}(r, \vartheta) \mathbb{I}` in
`FormalStarSeries (ncPlaneStarCoeffs r)`. -/
theorem ncGaugeFullSeries_curl_eq (r e ħ B : ℝ) :
    (ncStarDerivX r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
        (ncGaugeFullSeriesY r e ħ B) -
      (ncStarDerivY r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
        (ncGaugeFullSeriesX r e ħ B) =
      bBarSeries r e ħ B := by
  refine FormalStarSeries.ext_coeff fun n ↦ ?_
  simp only [FormalStarSeries.coeff_sub, coeff_ncStarDerivX, coeff_ncStarDerivY,
    coeff_ncGaugeFullSeriesY, coeff_ncGaugeFullSeriesX, coeff_bBarSeries, Derivation.map_smul,
    smoothPartialX_coordX, smoothPartialY_coordY, ← sub_smul]
  congr 1; push_cast; ring

/-- All-orders noncommutative Yang–Mills field-strength identity `(3.21)` / `(4.15)`:
`∂_x A^{nc}_y - ∂_y A^{nc}_x - (i e / ħ) [A^{nc}_x, A^{nc}_y]_{*^r} = B \mathbb{I}` in
`FormalStarSeries (ncPlaneStarCoeffs r)`. -/
theorem ncGaugeFullSeries_fieldStrength_eq {r e ħ B : ℝ} (hħ : ħ ≠ 0) :
    (ncStarDerivX r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
        (ncGaugeFullSeriesY r e ħ B) -
      (ncStarDerivY r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
        (ncGaugeFullSeriesX r e ħ B) -
      (Complex.I * (e : ℂ) / (ħ : ℂ)) •
        (ncGaugeFullSeriesX r e ħ B * ncGaugeFullSeriesY r e ħ B -
          ncGaugeFullSeriesY r e ħ B * ncGaugeFullSeriesX r e ħ B) =
      (B : ℂ) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)) := by
  obtain ⟨hc0, hck⟩ := coordY_series_comm_coordX_series_coeff r
    (fun n ↦ (r - 1) * B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n)
    (fun n ↦ r * B * (catalan n : ℝ) * (r * (r - 1) * e * B / ħ) ^ n)
    (ncGaugeFullSeriesX r e ħ B) (ncGaugeFullSeriesY r e ħ B)
    (coeff_ncGaugeFullSeriesX r e ħ B) (coeff_ncGaugeFullSeriesY r e ħ B)
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  refine FormalStarSeries.ext_coeff fun n ↦ ?_
  rw [FormalStarSeries.coeff_sub, ncGaugeFullSeries_curl_eq, FormalStarSeries.coeff_smul,
    FormalStarSeries.coeff_smul, FormalStarSeries.coeff_one]
  rcases n with _ | k
  · simp [hc0, catalan_zero]
  · rw [hck k, coeff_bBarSeries, smul_smul, ← sub_smul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, smul_zero]
    have hsum :
        (∑ ij ∈ Finset.antidiagonal k,
          ((r - 1) * B * (catalan ij.1 : ℝ) * (r * (r - 1) * e * B / ħ) ^ ij.1) *
            (r * B * (catalan ij.2 : ℝ) * (r * (r - 1) * e * B / ħ) ^ ij.2)) =
          r * (r - 1) * B ^ 2 * (catalan (k + 1) : ℝ) * (r * (r - 1) * e * B / ħ) ^ k := by
      have hterm : ∀ ij ∈ Finset.antidiagonal k,
          ((r - 1) * B * (catalan ij.1 : ℝ) * (r * (r - 1) * e * B / ħ) ^ ij.1) *
            (r * B * (catalan ij.2 : ℝ) * (r * (r - 1) * e * B / ħ) ^ ij.2) =
          r * (r - 1) * B ^ 2 * (r * (r - 1) * e * B / ħ) ^ k *
            ((catalan ij.1 : ℝ) * (catalan ij.2 : ℝ)) := by
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        calc
          ((r - 1) * B * (catalan ij.1 : ℝ) * (r * (r - 1) * e * B / ħ) ^ ij.1) *
              (r * B * (catalan ij.2 : ℝ) * (r * (r - 1) * e * B / ħ) ^ ij.2)
            = r * (r - 1) * B ^ 2 *
                ((r * (r - 1) * e * B / ħ) ^ ij.1 * (r * (r - 1) * e * B / ħ) ^ ij.2) *
                ((catalan ij.1 : ℝ) * (catalan ij.2 : ℝ)) := by ring
          _ = r * (r - 1) * B ^ 2 * (r * (r - 1) * e * B / ħ) ^ k *
                ((catalan ij.1 : ℝ) * (catalan ij.2 : ℝ)) := by
              rw [← pow_add, hij]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, catalan_succ' k, Nat.cast_sum]
      simp only [Nat.cast_mul]; ring
    rw [hsum]
    have hzero : ((B * (catalan (k + 1) : ℝ) * (r * (r - 1) * e * B / ħ) ^ (k + 1) : ℝ) : ℂ) -
        Complex.I * (e : ℂ) / (ħ : ℂ) * (-Complex.I *
          ((r * (r - 1) * B ^ 2 * (catalan (k + 1) : ℝ) *
            (r * (r - 1) * e * B / ħ) ^ k : ℝ) : ℂ)) = 0 := by
      rw [pow_succ]; push_cast; field_simp [hħc]; simp only [Complex.I_sq]; ring
    rw [hzero, zero_smul]

/-- All-orders covariant-momentum star commutator `(4.9)`:
`i ħ (e ∂_x A^{nc}_y - e ∂_y A^{nc}_x) + e^2 [A^{nc}_x, A^{nc}_y]_{*^r} = i e ħ B \mathbb{I}`
in `FormalStarSeries (ncPlaneStarCoeffs r)`. -/
theorem ncGaugeFullSeries_kinMom_comm_eq {r e ħ B : ℝ} (hħ : ħ ≠ 0) :
    (Complex.I * (ħ : ℂ)) •
        ((e : ℂ) • (ncStarDerivX r : Module.End ℂ _) (ncGaugeFullSeriesY r e ħ B) -
          (e : ℂ) • (ncStarDerivY r : Module.End ℂ _) (ncGaugeFullSeriesX r e ħ B)) +
      ((e ^ 2 : ℝ) : ℂ) •
        (ncGaugeFullSeriesX r e ħ B * ncGaugeFullSeriesY r e ħ B -
          ncGaugeFullSeriesY r e ħ B * ncGaugeFullSeriesX r e ħ B) =
      (Complex.I * ((e * ħ * B : ℝ) : ℂ)) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)) := by
  have hfs := congrArg ((Complex.I * (e : ℂ) * (ħ : ℂ)) • ·)
    (ncGaugeFullSeries_fieldStrength_eq (r := r) (e := e) (B := B) hħ)
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hc : -((Complex.I * (e : ℂ) * (ħ : ℂ)) * (Complex.I * (e : ℂ) / (ħ : ℂ))) =
      ((e ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp [hħc]; rw [Complex.I_sq]; ring
  have hrhs : (Complex.I * (e : ℂ) * (ħ : ℂ)) •
      ((B : ℂ) • (1 : FormalStarSeries (ncPlaneStarCoeffs r))) =
      (Complex.I * ((e * ħ * B : ℝ) : ℂ)) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)) := by
    rw [smul_smul]; congr 1; push_cast; ring
  rw [hrhs] at hfs
  calc
    (Complex.I * (ħ : ℂ)) •
          ((e : ℂ) • (ncStarDerivX r : Module.End ℂ _) (ncGaugeFullSeriesY r e ħ B) -
            (e : ℂ) • (ncStarDerivY r : Module.End ℂ _) (ncGaugeFullSeriesX r e ħ B)) +
        ((e ^ 2 : ℝ) : ℂ) •
          (ncGaugeFullSeriesX r e ħ B * ncGaugeFullSeriesY r e ħ B -
            ncGaugeFullSeriesY r e ħ B * ncGaugeFullSeriesX r e ħ B)
      = (Complex.I * (e : ℂ) * (ħ : ℂ)) •
          ((ncStarDerivX r : Module.End ℂ _) (ncGaugeFullSeriesY r e ħ B) -
            (ncStarDerivY r : Module.End ℂ _) (ncGaugeFullSeriesX r e ħ B) -
            (Complex.I * (e : ℂ) / (ħ : ℂ)) •
              (ncGaugeFullSeriesX r e ħ B * ncGaugeFullSeriesY r e ħ B -
                ncGaugeFullSeriesY r e ħ B * ncGaugeFullSeriesX r e ħ B)) := by
          rw [← hc]
          simp only [smul_add, smul_smul, smul_neg, neg_smul, neg_add, neg_neg, sub_eq_add_neg,
            mul_right_comm Complex.I (ħ : ℂ) (e : ℂ)]
    _ = (Complex.I * ((e * ħ * B : ℝ) : ℂ)) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)) := hfs

end AllOrdersNCGaugeSeries

section AllOrdersSeibergWittenSeries

/-- All-orders geometric series `(4.1)` for the Seiberg–Witten commutative magnetic field
`\mathfrak{B} = B (1 - 4 r(r - 1) e \vartheta B / \hbar)^{-1}` in
`FormalStarSeries (ncPlaneStarCoeffs r)`. -/
noncomputable def swMagFieldSeries (r e ħ B : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) where
  toPowerSeries := PowerSeries.mk fun n ↦
    ((B * (4 * r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • (1 : SmoothPlane)

theorem swMagFieldSeries_def (r e ħ B : ℝ) :
    swMagFieldSeries r e ħ B =
      { toPowerSeries := PowerSeries.mk fun n ↦
          ((B * (4 * r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • (1 : SmoothPlane) } := rfl

@[simp] theorem coeff_swMagFieldSeries (r e ħ B : ℝ) (n : ℕ) :
    (swMagFieldSeries r e ħ B).coeff n =
      ((B * (4 * r * (r - 1) * e * B / ħ) ^ n : ℝ) : ℂ) • (1 : SmoothPlane) := by
  rw [swMagFieldSeries_def, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]

private theorem geometric_starSeries_mul_inv (r : ℝ) (a q : ℝ) :
    ({ toPowerSeries := PowerSeries.mk fun n ↦
        ((a * q ^ n : ℝ) : ℂ) • (1 : SmoothPlane) } : FormalStarSeries (ncPlaneStarCoeffs r)) *
      (1 - (q : ℂ) • FormalStarSeries.formalParam (ncPlaneStarCoeffs r)) =
      (a : ℂ) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)) := by
  let f : FormalStarSeries (ncPlaneStarCoeffs r) :=
    { toPowerSeries := PowerSeries.mk fun n ↦ ((a * q ^ n : ℝ) : ℂ) • (1 : SmoothPlane) }
  let g : FormalStarSeries (ncPlaneStarCoeffs r) :=
    1 - (q : ℂ) • FormalStarSeries.formalParam (ncPlaneStarCoeffs r)
  have hf_coeff : ∀ n : ℕ, f.coeff n = ((a * q ^ n : ℝ) : ℂ) • (1 : SmoothPlane) := fun n ↦ by
    simp only [f, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]
  have hg0 : g.coeff 0 = 1 := by
    simp only [g, FormalStarSeries.coeff_sub, FormalStarSeries.coeff_one,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_formalParam, zero_ne_one, ↓reduceIte,
      smul_zero, sub_zero]
  have hg1 : g.coeff 1 = -(q : ℂ) • (1 : SmoothPlane) := by
    simp only [g, FormalStarSeries.coeff_sub, FormalStarSeries.coeff_one,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_formalParam, one_ne_zero, ↓reduceIte,
      zero_sub, neg_smul]
  have hg2 : ∀ m : ℕ, g.coeff (m + 2) = 0 := fun m ↦ by
    simp only [g, FormalStarSeries.coeff_sub, FormalStarSeries.coeff_one,
      FormalStarSeries.coeff_smul, FormalStarSeries.coeff_formalParam,
      show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte, smul_zero, sub_zero]
  have hx1 : ∀ k : ℕ, (smoothPartialX^[k + 1]) (1 : SmoothPlane) = 0 := fun k ↦ by
    rw [Function.iterate_succ_apply, smoothPartialX.map_one_eq_zero, smoothPartialX_iterate_zero]
  have hy1 : ∀ k : ℕ, (smoothPartialY^[k + 1]) (1 : SmoothPlane) = 0 := fun k ↦ by
    rw [Function.iterate_succ_apply, smoothPartialY.map_one_eq_zero, smoothPartialY_iterate_zero]
  have hc1 : ∀ m : ℕ, ncPlaneStarCoeffs r (m + 1) (1 : SmoothPlane) (1 : SmoothPlane) = 0 :=
    fun m ↦ by
      rw [ncPlaneStarCoeffs_def, ncStarCoeffs_def, LinearMap.expBidiffCoeffs_apply_apply]
      refine Finset.sum_eq_zero fun ij hij ↦ ?_
      rw [Finset.mem_antidiagonal] at hij
      rcases ij with ⟨_ | u, _ | v⟩
      · omega
      · simp [hy1]
      · simp [hx1]
      · simp [hx1]
  refine FormalStarSeries.ext_coeff fun n ↦ ?_
  change (f * g).coeff n = ((a : ℂ) • (1 : FormalStarSeries (ncPlaneStarCoeffs r))).coeff n
  rw [FormalStarSeries.coeff_mul, FormalStarSeries.coeff_smul, FormalStarSeries.coeff_one]
  have houter : (∑ i ∈ Finset.antidiagonal n, ∑ j ∈ Finset.antidiagonal i.2,
      ncPlaneStarCoeffs r i.1 (f.coeff j.1) (g.coeff j.2)) =
      ∑ j ∈ Finset.antidiagonal n, f.coeff j.1 * g.coeff j.2 := by
    rw [Finset.sum_eq_single (0, n)]
    · simp [ncPlaneStarCoeffs_def, ncStarCoeffs_def]
    · rintro ⟨_ | m, l⟩ hil hne
      · rw [Finset.mem_antidiagonal] at hil
        exact False.elim (hne (Prod.ext rfl (by omega)))
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        rcases j with ⟨j1, _ | _ | j2⟩
        · simp only [hg0, hf_coeff, map_smul, LinearMap.smul_apply, hc1, smul_zero]
        · simp only [hg1, hf_coeff, map_smul, LinearMap.smul_apply, hc1, smul_zero]
        · rw [hg2 j2, map_zero]
    · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (zero_add n))).elim
  rw [houter]
  rcases n with _ | k
  · simp [hf_coeff, hg0]
  · simp only [Nat.succ_ne_zero, ↓reduceIte, smul_zero]
    rw [Finset.Nat.sum_antidiagonal_succ']
    have hrest : (∑ j ∈ Finset.antidiagonal k, f.coeff j.1 * g.coeff (j.2 + 1)) =
        f.coeff k * g.coeff 1 := by
      rw [Finset.sum_eq_single (k, 0)]
      · rintro ⟨j1, _ | j2⟩ hjk hne
        · rw [Finset.mem_antidiagonal] at hjk
          exact False.elim (hne (Prod.ext (by omega) rfl))
        · rw [hg2 j2, mul_zero]
      · exact fun h ↦ (h (Finset.mem_antidiagonal.mpr (add_zero k))).elim
    rw [hrest, hf_coeff (k + 1), hf_coeff k, hg0, hg1]
    simp only [mul_one, neg_smul, mul_neg, smul_mul_assoc, one_mul, smul_smul, ← sub_eq_add_neg,
      ← sub_smul]
    have hq : ((a * q ^ (k + 1) : ℝ) : ℂ) - ((a * q ^ k : ℝ) : ℂ) * (q : ℂ) = 0 := by
      rw [pow_succ]; push_cast; ring
    rw [hq, zero_smul]

/-- Multiplicative inverse identity `(4.1)` for `swMagFieldSeries`:
`\mathfrak{B} (1 - 4 r(r - 1) e \vartheta B / \hbar) = B \mathbb{I}`. -/
theorem swMagFieldSeries_mul_inv (r e ħ B : ℝ) :
    swMagFieldSeries r e ħ B *
        (1 - ((4 * r * (r - 1) * e * B / ħ : ℝ) : ℂ) •
          FormalStarSeries.formalParam (ncPlaneStarCoeffs r)) =
      (B : ℂ) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)) :=
  geometric_starSeries_mul_inv r B (4 * r * (r - 1) * e * B / ħ)

/-- All-orders central-binomial formal power series `(4.3)` for `\bar{B}(r, \vartheta)` in terms
of the Seiberg–Witten commutative field strength `\mathfrak{B}` (`frakB`). -/
noncomputable def swBBarSeries (r e ħ frakB : ℝ) : FormalStarSeries (ncPlaneStarCoeffs r) where
  toPowerSeries := PowerSeries.mk fun n ↦
    ((frakB * ((2 * n + 1).choose n : ℝ) * (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) •
      (1 : SmoothPlane)

theorem swBBarSeries_def (r e ħ frakB : ℝ) :
    swBBarSeries r e ħ frakB =
      { toPowerSeries := PowerSeries.mk fun n ↦
          ((frakB * ((2 * n + 1).choose n : ℝ) * (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) •
            (1 : SmoothPlane) } := rfl

@[simp] theorem coeff_swBBarSeries (r e ħ frakB : ℝ) (n : ℕ) :
    (swBBarSeries r e ħ frakB).coeff n =
      ((frakB * ((2 * n + 1).choose n : ℝ) * (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) •
        (1 : SmoothPlane) := by
  rw [swBBarSeries_def, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]

/-- All-orders formal power series `(4.3)` / `(4.10)` for `A^{nc}_x` in terms of `\mathfrak{B}`
(`frakB`). -/
noncomputable def swGaugeFullSeriesX (r e ħ frakB : ℝ) :
    FormalStarSeries (ncPlaneStarCoeffs r) where
  toPowerSeries := PowerSeries.mk fun n ↦
    (((r - 1) * frakB * ((2 * n + 1).choose n : ℝ) *
      (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) • coordY

theorem swGaugeFullSeriesX_def (r e ħ frakB : ℝ) :
    swGaugeFullSeriesX r e ħ frakB =
      { toPowerSeries := PowerSeries.mk fun n ↦
          (((r - 1) * frakB * ((2 * n + 1).choose n : ℝ) *
            (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) • coordY } := rfl

@[simp] theorem coeff_swGaugeFullSeriesX (r e ħ frakB : ℝ) (n : ℕ) :
    (swGaugeFullSeriesX r e ħ frakB).coeff n =
      (((r - 1) * frakB * ((2 * n + 1).choose n : ℝ) *
        (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) • coordY := by
  rw [swGaugeFullSeriesX_def, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]

/-- All-orders formal power series `(4.3)` / `(4.14)` for `A^{nc}_y` in terms of `\mathfrak{B}`
(`frakB`). -/
noncomputable def swGaugeFullSeriesY (r e ħ frakB : ℝ) :
    FormalStarSeries (ncPlaneStarCoeffs r) where
  toPowerSeries := PowerSeries.mk fun n ↦
    ((r * frakB * ((2 * n + 1).choose n : ℝ) *
      (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) • coordX

theorem swGaugeFullSeriesY_def (r e ħ frakB : ℝ) :
    swGaugeFullSeriesY r e ħ frakB =
      { toPowerSeries := PowerSeries.mk fun n ↦
          ((r * frakB * ((2 * n + 1).choose n : ℝ) *
            (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) • coordX } := rfl

@[simp] theorem coeff_swGaugeFullSeriesY (r e ħ frakB : ℝ) (n : ℕ) :
    (swGaugeFullSeriesY r e ħ frakB).coeff n =
      ((r * frakB * ((2 * n + 1).choose n : ℝ) *
        (-r * (r - 1) * e * frakB / ħ) ^ n : ℝ) : ℂ) • coordX := by
  rw [swGaugeFullSeriesY_def, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]

/-- Order-`0` agreement of `swGaugeFullSeriesX` with `swGaugeSeriesX` (`(4.10)`). -/
theorem coeff_zero_swGaugeFullSeriesX (r e ħ frakB : ℝ) :
    (swGaugeFullSeriesX r e ħ frakB).coeff 0 = (swGaugeSeriesX r e ħ frakB).coeff 0 := by
  simp

/-- Order-`1` agreement of `swGaugeFullSeriesX` with `swGaugeSeriesX` (`(4.10)`). -/
theorem coeff_one_swGaugeFullSeriesX (r e ħ frakB : ℝ) :
    (swGaugeFullSeriesX r e ħ frakB).coeff 1 = (swGaugeSeriesX r e ħ frakB).coeff 1 := by
  simp only [coeff_swGaugeFullSeriesX, coeff_one_swGaugeSeriesX, pow_one]
  norm_num [Nat.choose_succ_succ]
  rw [← neg_smul]; congr 1; ring

/-- Order-`0` agreement of `swGaugeFullSeriesY` with `swGaugeSeriesY` (`(4.14)`). -/
theorem coeff_zero_swGaugeFullSeriesY (r e ħ frakB : ℝ) :
    (swGaugeFullSeriesY r e ħ frakB).coeff 0 = (swGaugeSeriesY r e ħ frakB).coeff 0 := by
  simp

/-- Order-`1` agreement of `swGaugeFullSeriesY` with `swGaugeSeriesY` (`(4.14)`). -/
theorem coeff_one_swGaugeFullSeriesY (r e ħ frakB : ℝ) :
    (swGaugeFullSeriesY r e ħ frakB).coeff 1 = (swGaugeSeriesY r e ħ frakB).coeff 1 := by
  simp only [coeff_swGaugeFullSeriesY, coeff_one_swGaugeSeriesY, pow_one]
  norm_num [Nat.choose_succ_succ]
  congr 1; ring

/-- All-orders Seiberg–Witten curl identity `(4.3)`:
`∂_x A^{nc}_y - ∂_y A^{nc}_x = \bar{B}(r, \vartheta) \mathbb{I}` in terms of `\mathfrak{B}`. -/
theorem swGaugeFullSeries_curl_eq (r e ħ frakB : ℝ) :
    (ncStarDerivX r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
        (swGaugeFullSeriesY r e ħ frakB) -
      (ncStarDerivY r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
        (swGaugeFullSeriesX r e ħ frakB) =
      swBBarSeries r e ħ frakB := by
  refine FormalStarSeries.ext_coeff fun n ↦ ?_
  simp only [FormalStarSeries.coeff_sub, coeff_ncStarDerivX, coeff_ncStarDerivY,
    coeff_swGaugeFullSeriesY, coeff_swGaugeFullSeriesX, coeff_swBBarSeries, Derivation.map_smul,
    smoothPartialX_coordX, smoothPartialY_coordY, ← sub_smul]
  congr 1; push_cast; ring

/-- All-orders geometric series `(4.19)` for the noncommutative Seiberg–Witten field strength
`F^{nc}_{xy} = \mathfrak{B} (1 - 4 r(1 - r) e \vartheta \mathfrak{B} / \hbar)^{-1} \mathbb{I}`
in `FormalStarSeries (ncPlaneStarCoeffs r)`. -/
noncomputable def swFieldStrengthSeries (r e ħ frakB : ℝ) :
    FormalStarSeries (ncPlaneStarCoeffs r) where
  toPowerSeries := PowerSeries.mk fun n ↦
    ((frakB * (4 * r * (1 - r) * e * frakB / ħ) ^ n : ℝ) : ℂ) • (1 : SmoothPlane)

theorem swFieldStrengthSeries_def (r e ħ frakB : ℝ) :
    swFieldStrengthSeries r e ħ frakB =
      { toPowerSeries := PowerSeries.mk fun n ↦
          ((frakB * (4 * r * (1 - r) * e * frakB / ħ) ^ n : ℝ) : ℂ) • (1 : SmoothPlane) } := rfl

@[simp] theorem coeff_swFieldStrengthSeries (r e ħ frakB : ℝ) (n : ℕ) :
    (swFieldStrengthSeries r e ħ frakB).coeff n =
      ((frakB * (4 * r * (1 - r) * e * frakB / ħ) ^ n : ℝ) : ℂ) • (1 : SmoothPlane) := by
  rw [swFieldStrengthSeries_def, FormalStarSeries.coeff_mk, PowerSeries.coeff_mk]

/-- Multiplicative inverse identity `(4.19)` for `swFieldStrengthSeries`:
`F^{nc}_{xy} (1 - 4 r(1 - r) e \vartheta \mathfrak{B} / \hbar) = \mathfrak{B} \mathbb{I}`. -/
theorem swFieldStrengthSeries_mul_inv (r e ħ frakB : ℝ) :
    swFieldStrengthSeries r e ħ frakB *
        (1 - ((4 * r * (1 - r) * e * frakB / ħ : ℝ) : ℂ) •
          FormalStarSeries.formalParam (ncPlaneStarCoeffs r)) =
      (frakB : ℂ) • (1 : FormalStarSeries (ncPlaneStarCoeffs r)) :=
  geometric_starSeries_mul_inv r frakB (4 * r * (1 - r) * e * frakB / ħ)

private theorem choose_two_mul_add_one_conv (k : ℕ) :
    ((2 * k + 3).choose (k + 1) : ℝ) +
        ∑ ij ∈ Finset.antidiagonal k,
          ((2 * ij.1 + 1).choose ij.1 : ℝ) * ((2 * ij.2 + 1).choose ij.2 : ℝ) =
      (4 : ℝ) ^ (k + 1) := by
  let C : PowerSeries ℚ := PowerSeries.catalanSeries.map (Nat.castRingHom ℚ)
  let F : PowerSeries ℚ := PowerSeries.mk fun n ↦ (((2 * n + 1).choose n : ℕ) : ℚ)
  let G : PowerSeries ℚ := PowerSeries.mk fun n ↦ ((4 : ℚ) ^ n)
  let FourX : PowerSeries ℚ := PowerSeries.C 4 * PowerSeries.X
  have hC_alg : C ^ 2 * PowerSeries.X + 1 = C := by
    have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa [C] using h
  have hC_lin : (1 - FourX) * F = PowerSeries.C 2 - C := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | m
    · simp [F, C, FourX, PowerSeries.coeff_map, PowerSeries.catalanSeries_coeff,
        -PowerSeries.coeff_zero_eq_constantCoeff]
      norm_num
    · have hcoeff :
          PowerSeries.coeff (m + 1) ((1 - FourX) * F) =
            PowerSeries.coeff (m + 1) F - 4 * PowerSeries.coeff m F := by
        rw [sub_mul, one_mul, map_sub]
        have hfx : FourX * F = PowerSeries.C 4 * (PowerSeries.X * F) := by
          dsimp only [FourX]; ring
        rw [hfx, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      rw [hcoeff]
      simp only [F, C, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C,
        Nat.succ_ne_zero, ↓reduceIte, zero_sub, PowerSeries.coeff_map,
        PowerSeries.catalanSeries_coeff]
      have hbinom1 : (m + 2) * (2 * m + 3).choose (m + 1) =
          2 * (2 * m + 3) * (2 * m + 1).choose m := by
        have h1 : (2 * m + 3).choose (m + 1) =
            (2 * m + 2).choose m + (2 * m + 2).choose (m + 1) :=
          Nat.choose_succ_succ (2 * m + 2) m
        have h2 : (2 * m + 2).choose (m + 1) = 2 * (2 * m + 1).choose m := by
          rw [Nat.choose_succ_succ (2 * m + 1) m,
            Nat.choose_symm_of_eq_add (show 2 * m + 1 = m + (m + 1) by omega)]
          ring
        have h3 : 2 * (2 * m + 1).choose m * (m + 1) = (2 * m + 2).choose m * (m + 2) := by
          have hs := Nat.choose_succ_right_eq (2 * m + 2) m
          rw [h2, show 2 * m + 2 - m = m + 2 by omega] at hs
          exact hs
        rw [h1, h2]
        nlinarith
      have hbinom2 : (m + 2) * catalan (m + 1) = 2 * (2 * m + 1).choose m := by
        have hc := succ_mul_catalan_eq_centralBinom (m + 1)
        rw [Nat.centralBinom, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          Nat.choose_succ_succ (2 * m + 1) m,
          ← Nat.choose_symm_of_eq_add (show 2 * m + 1 = m + (m + 1) by omega)] at hc
        linarith
      have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
      have hb1q := congrArg (Nat.cast : ℕ → ℚ) hbinom1
      have hb2q := congrArg (Nat.cast : ℕ → ℚ) hbinom2
      push_cast at hb1q hb2q ⊢
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
      apply mul_left_cancel₀ hm2
      linear_combination hb1q + hb2q
  have hG_inv : (1 - FourX) * G = 1 := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | m
    · simp [G, FourX]
    · rw [sub_mul, one_mul, map_sub]
      have hgx : FourX * G = PowerSeries.C 4 * (PowerSeries.X * G) := by
        dsimp only [FourX]; ring
      rw [hgx, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
      simp only [G, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        pow_succ]
      ring
  have hFG : (1 - FourX) * (F + PowerSeries.X * F ^ 2) = (1 - FourX) * G := by
    have hsq := congrArg (fun p : PowerSeries ℚ ↦ PowerSeries.X * p ^ 2) hC_lin
    have hsq' : PowerSeries.X * ((1 - FourX) ^ 2 * F ^ 2) =
        PowerSeries.X * (PowerSeries.C 2 - C) ^ 2 := by
      simpa [mul_pow] using hsq
    have hXC : PowerSeries.X * C ^ 2 = C - 1 := by
      linear_combination (norm := ring) hC_alg
    have hc2sq : (PowerSeries.C (2 : ℚ)) ^ 2 = PowerSeries.C 4 := by
      rw [← map_pow]; norm_num
    have hc22 : (2 : PowerSeries ℚ) * PowerSeries.C (2 : ℚ) = PowerSeries.C 4 := by
      rw [← map_ofNat PowerSeries.C 2, ← map_mul]; norm_num
    have haux : (1 - FourX) * (PowerSeries.X * (1 - FourX) * F ^ 2) =
        (1 - FourX) * (C - 1) := by
      calc
        (1 - FourX) * (PowerSeries.X * (1 - FourX) * F ^ 2)
          = PowerSeries.X * ((1 - FourX) ^ 2 * F ^ 2) := by ring
        _ = PowerSeries.X * (PowerSeries.C 2 - C) ^ 2 := hsq'
        _ = PowerSeries.X * (PowerSeries.C 2) ^ 2 -
              PowerSeries.X * (2 * PowerSeries.C 2) * C + PowerSeries.X * C ^ 2 := by ring
        _ = FourX - FourX * C + (C - 1) := by
            rw [hc2sq, hc22, hXC]; dsimp only [FourX]; ring
        _ = (1 - FourX) * (C - 1) := by ring
    have hu : IsUnit (1 - FourX) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [FourX]
    have hquad : PowerSeries.X * (1 - FourX) * F ^ 2 = C - 1 :=
      hu.mul_left_cancel haux
    rw [hG_inv]
    calc
      (1 - FourX) * (F + PowerSeries.X * F ^ 2)
        = (1 - FourX) * F + PowerSeries.X * (1 - FourX) * F ^ 2 := by ring
      _ = (PowerSeries.C 2 - C) + (C - 1) := by rw [hC_lin, hquad]
      _ = PowerSeries.C 2 - 1 := by ring
      _ = 1 := by rw [← map_one PowerSeries.C, ← map_sub]; norm_num
  have hu : IsUnit (1 - FourX) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [FourX]
  have hmain : F + PowerSeries.X * F ^ 2 = G := hu.mul_left_cancel hFG
  have hk := congrArg (PowerSeries.coeff (k + 1)) hmain
  rw [map_add, PowerSeries.coeff_succ_X_mul, sq, PowerSeries.coeff_mul] at hk
  simp only [F, G, PowerSeries.coeff_mk, show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at hk
  exact_mod_cast hk

/-- All-orders Seiberg–Witten field-strength identity `(4.19)`:
`∂_x A^{nc}_y - ∂_y A^{nc}_x - (i e / ħ) [A^{nc}_x, A^{nc}_y]_{*^r} =
  \mathfrak{B} (1 - 4 r(1 - r) e \vartheta \mathfrak{B} / \hbar)^{-1} \mathbb{I}`
in `FormalStarSeries (ncPlaneStarCoeffs r)`. -/
theorem swGaugeFullSeries_fieldStrength_eq {r e ħ frakB : ℝ} (hħ : ħ ≠ 0) :
    (ncStarDerivX r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
        (swGaugeFullSeriesY r e ħ frakB) -
      (ncStarDerivY r : Module.End ℂ (FormalStarSeries (ncPlaneStarCoeffs r)))
        (swGaugeFullSeriesX r e ħ frakB) -
      (Complex.I * (e : ℂ) / (ħ : ℂ)) •
        (swGaugeFullSeriesX r e ħ frakB * swGaugeFullSeriesY r e ħ frakB -
          swGaugeFullSeriesY r e ħ frakB * swGaugeFullSeriesX r e ħ frakB) =
      swFieldStrengthSeries r e ħ frakB := by
  obtain ⟨hc0, hck⟩ := coordY_series_comm_coordX_series_coeff r
    (fun n ↦ (r - 1) * frakB * ((2 * n + 1).choose n : ℝ) *
      (-r * (r - 1) * e * frakB / ħ) ^ n)
    (fun n ↦ r * frakB * ((2 * n + 1).choose n : ℝ) *
      (-r * (r - 1) * e * frakB / ħ) ^ n)
    (swGaugeFullSeriesX r e ħ frakB) (swGaugeFullSeriesY r e ħ frakB)
    (coeff_swGaugeFullSeriesX r e ħ frakB) (coeff_swGaugeFullSeriesY r e ħ frakB)
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  refine FormalStarSeries.ext_coeff fun n ↦ ?_
  rw [FormalStarSeries.coeff_sub, swGaugeFullSeries_curl_eq, FormalStarSeries.coeff_smul,
    coeff_swFieldStrengthSeries]
  rcases n with _ | k
  · simp [hc0]
  · rw [hck k, coeff_swBBarSeries, smul_smul, ← sub_smul]
    congr 1
    have hsum :
        (∑ ij ∈ Finset.antidiagonal k,
          ((r - 1) * frakB * ((2 * ij.1 + 1).choose ij.1 : ℝ) *
              (-r * (r - 1) * e * frakB / ħ) ^ ij.1) *
            (r * frakB * ((2 * ij.2 + 1).choose ij.2 : ℝ) *
              (-r * (r - 1) * e * frakB / ħ) ^ ij.2)) =
          r * (r - 1) * frakB ^ 2 * (-r * (r - 1) * e * frakB / ħ) ^ k *
            ∑ ij ∈ Finset.antidiagonal k,
              ((2 * ij.1 + 1).choose ij.1 : ℝ) * ((2 * ij.2 + 1).choose ij.2 : ℝ) := by
      have hterm : ∀ ij ∈ Finset.antidiagonal k,
          ((r - 1) * frakB * ((2 * ij.1 + 1).choose ij.1 : ℝ) *
              (-r * (r - 1) * e * frakB / ħ) ^ ij.1) *
            (r * frakB * ((2 * ij.2 + 1).choose ij.2 : ℝ) *
              (-r * (r - 1) * e * frakB / ħ) ^ ij.2) =
          r * (r - 1) * frakB ^ 2 * (-r * (r - 1) * e * frakB / ħ) ^ k *
            (((2 * ij.1 + 1).choose ij.1 : ℝ) * ((2 * ij.2 + 1).choose ij.2 : ℝ)) := by
        intro ij hij
        rw [Finset.mem_antidiagonal] at hij
        calc
          ((r - 1) * frakB * ((2 * ij.1 + 1).choose ij.1 : ℝ) *
                (-r * (r - 1) * e * frakB / ħ) ^ ij.1) *
              (r * frakB * ((2 * ij.2 + 1).choose ij.2 : ℝ) *
                (-r * (r - 1) * e * frakB / ħ) ^ ij.2)
            = r * (r - 1) * frakB ^ 2 *
                ((-r * (r - 1) * e * frakB / ħ) ^ ij.1 *
                  (-r * (r - 1) * e * frakB / ħ) ^ ij.2) *
                (((2 * ij.1 + 1).choose ij.1 : ℝ) * ((2 * ij.2 + 1).choose ij.2 : ℝ)) := by
              ring
          _ = r * (r - 1) * frakB ^ 2 * (-r * (r - 1) * e * frakB / ħ) ^ k *
                (((2 * ij.1 + 1).choose ij.1 : ℝ) * ((2 * ij.2 + 1).choose ij.2 : ℝ)) := by
              rw [← pow_add, hij]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [hsum]
    have hconv := choose_two_mul_add_one_conv k
    have hpow : (4 * r * (1 - r) * e * frakB / ħ) ^ (k + 1) =
        (4 : ℝ) ^ (k + 1) * (-r * (r - 1) * e * frakB / ħ) ^ (k + 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [hpow, show 2 * (k + 1) + 1 = 2 * k + 3 by omega, ← hconv, pow_succ]
    push_cast
    field_simp [hħc]
    simp only [Complex.I_sq]
    ring

end AllOrdersSeibergWittenSeries

end Papers.arxiv_2211_07192
