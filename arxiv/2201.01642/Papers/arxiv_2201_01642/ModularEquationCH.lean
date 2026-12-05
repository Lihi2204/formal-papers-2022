module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01642.ModularEquationPoly
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Chern–Hirschhorn Modular Equation `\eqref{Mod-eq-CH}` and Linear Recurrences

This module proves the Chern–Hirschhorn modular equation `\eqref{Mod-eq-CH}` relating Tang's
Hauptmodul $\xi(X)$ and $\xi(X^5)$ over any commutative ring via cyclotomic Galois-orbit symmetric
functions and Kronecker-certified bivariate polynomial identities, and deduces the fifth-order
linear recurrences `\eqref{Rec-CH}` and `\eqref{Rec-CH-app}` for
$\mathrm{dissect}\; 5\; r\; (f \cdot \xi(X)^i)$ ($r < 5$, $i \ge 5$).

## Main declarations

* `tangXi_modular_eq`: Chern–Hirschhorn modular equation `\eqref{Mod-eq-CH}` for $\xi(X)$.
* `dissect_five_mul_tangXi_pow_rec`: general fifth-order linear recurrence for
  $\mathrm{dissect}\; 5\; r\; (f \cdot \xi(X)^i)$ ($r < 5$, $i \ge 5$).
* `dissect_five_zero_mul_tangXi_pow_rec`: `\eqref{Rec-CH}` for $U(f \cdot \xi(X)^i)$.
* `dissect_five_two_mul_tangXi_pow_rec`: `\eqref{Rec-CH-app}` for
  $\mathrm{dissect}\; 5\; 2\; (f \cdot \xi(X)^i)$.

## Source correspondence

Formalizes Section 2 (`\eqref{Mod-eq-CH}`, `\eqref{Rec-CH}`, `\eqref{Rec-CH-app}`, lines 243–321)
of Dazhao Tang, *A conjecture of Baruah and Begum on the smallest parts function of restricted
overpartitions*, `arXiv:2201.01642v1`.

## Formalization Notes

At lines 245–246 of `arXiv:2201.01642v1`, `\eqref{Mod-eq-CH}` prints `160000X^6` in the $\xi^4$
coefficient (instead of `160000X^5`) and `4475X` in the $\xi^3$ coefficient (instead of `4475X^2`);
`tangXi_modular_eq` proves the true modular equation matching `\eqref{Rec-CH}` and `\eqref{D-HS}`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries

section ChernHirschhornModularEquation

private lemma tangXi_power_sum_basis {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ5 : ζ ^ 5 = 1)
    (hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0) :
    let ξ := tangXi K
    let Y := expand 5 (NeZero.ne 5) (tangXi K)
    let U := rogersRamanujanFive K
    let V := expand 10 (NeZero.ne 10) (rogersRamanujan K)
    let E1 := pentagonalSeries K
    let E5 := expand 5 (NeZero.ne 5) E1
    let E10 := expand 10 (NeZero.ne 10) E1
    let E25 := expand 25 (NeZero.ne 25) E1
    let E50 := expand 50 (NeZero.ne 50) E1
    (∀ (m : ℕ) (f : K⟦X⟧),
      (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (f ^ m)) =
        5 * expand 5 (NeZero.ne 5) (dissect 5 0 (f ^ m))) ∧
    IsUnit (Poly2.eval pVP U V) ∧
    IsUnit (Poly2.eval pDX U V) ∧
    IsUnit (Poly2.eval pDxi U V) ∧
    (Poly2.eval pNX U V = X ^ 5 * Poly2.eval pDX U V) ∧
    (Poly2.eval pNxi U V = X ^ 5 * (Poly2.eval pDX U V * Poly2.eval pVP U V)) ∧
    (Poly2.eval pDxi U V * Y = Poly2.eval pNxi U V) ∧
    (Poly2.eval pNA1 U V =
      U ^ 5 * V ^ 4 * Poly2.eval pVP U V ^ 2 * (E5 ^ 6 * Ring.inverse E25 ^ 6)) ∧
    (Poly2.eval pNA2 U V =
      U ^ 4 * V ^ 5 * Poly2.eval pVP U V ^ 4 * (E10 ^ 6 * Ring.inverse E50 ^ 6)) ∧
    (1 + 4 * Y = E10 ^ 2 * E25 ^ 4 * Ring.inverse (E5 ^ 4 * E50 ^ 2)) ∧
    (1 + 5 * Y = E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50)) ∧
    (Poly2.eval pN14 U V = Poly2.eval pDxi U V * (1 + 4 * Y)) ∧
    (Poly2.eval pN15 U V = Poly2.eval pDxi U V * (1 + 5 * Y)) ∧
    (Poly2.eval pDxi U V * E10 * E50 ^ 3 =
      Poly2.eval pDX U V * Poly2.eval pVP U V * E5 ^ 3 * E25) ∧
    (∀ m : ℕ,
      5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ m)) *
          Poly2.eval pDX U V ^ dissectMaxR m (q1Poly1.pow (3 * m)) (p2Poly1.pow m) *
          E5 ^ (19 * m) * U ^ (12 * m) * V ^ m =
        5 * E25 ^ (15 * m) * E50 ^ m * E10 ^ (3 * m) *
          Poly2.eval (dissectPoly2 m 0 (q1Poly1.pow (3 * m)) (p2Poly1.pow m)) U V) := by
  have hsum_pow : ∀ (m : ℕ) (f : K⟦X⟧),
      (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (f ^ m)) =
        5 * expand 5 (NeZero.ne 5) (dissect 5 0 (f ^ m)) := by
    intro m f
    ext d
    rw [map_sum, coeff_ofNat_mul]
    simp_rw [coeff_rescale]
    by_cases h5d : 5 ∣ d
    · obtain ⟨q, rfl⟩ := h5d
      rw [coeff_expand_mul, coeff_dissect]
      have h1 : ∀ k ∈ Finset.range 5, ((ζ ^ k) ^ (5 * q)) = 1 := fun k _ ↦ by
        rw [← pow_mul, show k * (5 * q) = 5 * (k * q) by ring, pow_mul, hζ5, one_pow]
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [h1 k hk, one_mul],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d, mul_zero]
      have hgeom : (∑ k ∈ Finset.range 5, (ζ ^ k) ^ d) = 0 := by
        have h := hprim d h5d
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [← pow_mul, pow_zero]
        linear_combination h
      calc ∑ k ∈ Finset.range 5, (ζ ^ k) ^ d * coeff d (f ^ m)
          = (∑ k ∈ Finset.range 5, (ζ ^ k) ^ d) * coeff d (f ^ m) := by rw [Finset.sum_mul]
        _ = 0 := by rw [hgeom, zero_mul]
  set ξ := tangXi K
  set Y := expand 5 (NeZero.ne 5) ξ
  set U := rogersRamanujanFive K
  set V := expand 10 (NeZero.ne 10) (rogersRamanujan K)
  set E1 := pentagonalSeries K
  set E2 := expand 2 (NeZero.ne 2) E1
  set E5 := expand 5 (NeZero.ne 5) E1
  set E10 := expand 10 (NeZero.ne 10) E1
  set E25 := expand 25 (NeZero.ne 25) E1
  set E50 := expand 50 (NeZero.ne 50) E1
  have huE1 : IsUnit E1 := isUnit_pentagonalSeries K
  have huE5 : IsUnit E5 := isUnit_expand_pentagonalSeries K (NeZero.ne 5)
  have huE10 : IsUnit E10 := isUnit_expand_pentagonalSeries K (NeZero.ne 10)
  have huE25 : IsUnit E25 := isUnit_expand_pentagonalSeries K (NeZero.ne 25)
  have huU : IsUnit U := isUnit_rogersRamanujanFive K
  have huV : IsUnit V := (expand 10 (NeZero.ne 10)).isUnit_map (isUnit_rogersRamanujan K)
  have hDX_ev : Poly2.eval pDX U V = U * V ^ 2 * (V + U ^ 2) := eval_pDX U V
  have hVP_ev : Poly2.eval pVP U V = V + U ^ 2 := eval_pVP U V
  have hNX_ev : Poly2.eval pNX U V = V - U ^ 2 := eval_pNX U V
  have hX5 : Poly2.eval pDX U V * (X : K⟦X⟧) ^ 5 = Poly2.eval pNX U V := by
    have h5 := congrArg (expand 5 (NeZero.ne 5)) (rogersRamanujan_two_sub_sq K)
    rw [map_sub, map_mul, map_mul, map_mul, map_add, map_pow, map_pow, expand_X,
      expand_five_expand_two, ← show U = expand 5 (NeZero.ne 5) (rogersRamanujan K) from rfl] at h5
    rw [hDX_ev, hNX_ev]; linear_combination -h5
  have hccU : constantCoeff U = 1 := by
    dsimp only [U]; rw [rogersRamanujanFive_def, ← coeff_zero_eq_constantCoeff_apply,
      show (0 : ℕ) = 5 * 0 from rfl, coeff_expand_mul, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_rogersRamanujan K
  have hccV : constantCoeff V = 1 := by
    dsimp only [V]; rw [← coeff_zero_eq_constantCoeff_apply,
      show (0 : ℕ) = 10 * 0 from rfl, coeff_expand_mul, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_rogersRamanujan K
  have hVP_unit : IsUnit (Poly2.eval pVP U V) := by
    rw [isUnit_iff_constantCoeff, hVP_ev, map_add, map_pow, hccU, hccV]; norm_num
  have hDX_unit : IsUnit (Poly2.eval pDX U V) := by
    rw [hDX_ev, ← hVP_ev]; exact (huU.mul (huV.pow 2)).mul hVP_unit
  have hDxi_unit : IsUnit (Poly2.eval pDxi U V) := by
    rw [isUnit_iff_constantCoeff, eval_pDxi, map_mul, map_ofNat, map_sub, map_add, map_mul,
      map_pow, map_pow, map_pow, hccU, hccV]
    norm_num
  have hNX_eq : Poly2.eval pNX U V = X ^ 5 * Poly2.eval pDX U V := by
    rw [← hX5]; ring
  have hNxi_eq : Poly2.eval pNxi U V = X ^ 5 * (Poly2.eval pDX U V * Poly2.eval pVP U V) := by
    have hfac : Poly2.eval pNxi U V = Poly2.eval pNX U V * Poly2.eval pVP U V := by
      rw [eval_pNxi, eval_pNX, eval_pVP]; ring
    rw [hfac, hNX_eq]; ring
  have hY_rel : Poly2.eval pDxi U V * Y = Poly2.eval pNxi U V := by
    have h5 := congrArg (expand 5 (NeZero.ne 5)) (tangXi_eq_rogersRamanujan_quot K)
    rw [map_mul, map_mul, map_ofNat, map_sub, map_add, map_mul, map_pow, map_pow, map_sub,
      map_pow, map_pow, expand_five_expand_two,
      ← show U = expand 5 (NeZero.ne 5) (rogersRamanujan K) from rfl,
      ← show Y = expand 5 (NeZero.ne 5) ξ from rfl] at h5
    rw [eval_pDxi, eval_pNxi]; exact h5
  have hxi_fac :
      ξ = (E25 ^ 15 * E50 * E10 ^ 3 * Ring.inverse E5 ^ 19 *
            Ring.inverse U ^ 12 * Ring.inverse V) *
          (X * q1Poly1.eval (X * U) * (q1Poly1.eval (X * U) * q1Poly1.eval (X * U)) *
            p2Poly1.eval (X ^ 2 * V)) := by
    have hE2 := expand_two_pentagonalSeries_eq_expand_fifty_mul K
    have hE1i := ringInverse_pentagonalSeries_eq_poly_mul K
    have hP2_ev : p2Poly1.eval (X ^ 2 * V) = 1 - X ^ 2 * V - X ^ 4 * V ^ 2 := by
      rw [eval_p2Poly1]; ring
    have hu10 : IsUnit (expand 10 (NeZero.ne 10) (rogersRamanujan K)) :=
      (expand 10 (NeZero.ne 10)).isUnit_map (isUnit_rogersRamanujan K)
    have hE2' : E2 = E50 * Ring.inverse V * p2Poly1.eval (X ^ 2 * V) := by
      dsimp only [E2]
      rw [hE2, hP2_ev]
      dsimp only [E50, V]
      calc expand 50 (NeZero.ne 50) (pentagonalSeries K) *
            (Ring.inverse (expand 10 (NeZero.ne 10) (rogersRamanujan K)) - X ^ 2 -
              X ^ 4 * expand 10 (NeZero.ne 10) (rogersRamanujan K))
          = expand 50 (NeZero.ne 50) (pentagonalSeries K) *
              (Ring.inverse (expand 10 (NeZero.ne 10) (rogersRamanujan K)) *
                (1 - X ^ 2 * expand 10 (NeZero.ne 10) (rogersRamanujan K) -
                  X ^ 4 * expand 10 (NeZero.ne 10) (rogersRamanujan K) ^ 2) +
                (X ^ 2 + X ^ 4 * expand 10 (NeZero.ne 10) (rogersRamanujan K)) *
                  (Ring.inverse (expand 10 (NeZero.ne 10) (rogersRamanujan K)) *
                    expand 10 (NeZero.ne 10) (rogersRamanujan K) - 1)) := by ring
        _ = expand 50 (NeZero.ne 50) (pentagonalSeries K) *
              Ring.inverse (expand 10 (NeZero.ne 10) (rogersRamanujan K)) *
              (1 - X ^ 2 * expand 10 (NeZero.ne 10) (rogersRamanujan K) -
                X ^ 4 * expand 10 (NeZero.ne 10) (rogersRamanujan K) ^ 2) := by
              rw [Ring.inverse_mul_cancel _ hu10]; ring
    have hQ1_ev : invPentagonalPoly K = Ring.inverse U ^ 4 * q1Poly1.eval (X * U) := by
      rw [invPentagonalPoly_def, eval_q1Poly1]; dsimp only [U]; ring
    dsimp only [ξ]
    rw [tangXi_def, show pentagonalSeries K = E1 from rfl,
      show expand 2 (NeZero.ne 2) E1 = E2 from rfl,
      show expand 5 (NeZero.ne 5) E1 = E5 from rfl,
      show expand 10 (NeZero.ne 10) E1 = E10 from rfl,
      hE2', hE1i, hQ1_ev]
    dsimp only [E25, E5, U]; ring
  have hNA1_eq : Poly2.eval pNA1 U V =
      U ^ 5 * V ^ 4 * Poly2.eval pVP U V ^ 2 * (E5 ^ 6 * Ring.inverse E25 ^ 6) := by
    have h5 := congrArg (expand 5 (NeZero.ne 5))
      (pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six K)
    rw [map_sub, map_sub, map_mul, map_pow, map_pow, expand_ringInverse_of_isUnit _ huE5,
      expand_five_expand_five, ← show E5 = expand 5 _ E1 from rfl, map_pow,
      expand_ringInverse_of_isUnit _ (isUnit_rogersRamanujan K),
      ← show U = expand 5 _ (rogersRamanujan K) from rfl, map_mul, map_ofNat, expand_X,
      map_mul, map_pow, expand_X, ← pow_mul, show 5 * 2 = 10 by decide, map_pow,
      ← show U = expand 5 _ (rogersRamanujan K) from rfl] at h5
    have hX5' : X ^ 5 * (U * V ^ 2 * (V + U ^ 2)) = V - U ^ 2 := by
      rw [hDX_ev, hNX_ev] at hX5; linear_combination hX5
    rw [eval_pNA1, hVP_ev, h5]
    calc V ^ 4 * (V + U ^ 2) ^ 2 - 11 * U ^ 4 * (V - U ^ 2) * V ^ 2 * (V + U ^ 2) -
          U ^ 8 * (V - U ^ 2) ^ 2
        = U ^ 5 * V ^ 4 * (V + U ^ 2) ^ 2 *
            (Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5) +
          (V ^ 4 * (V + U ^ 2) ^ 2) * (1 - (U * Ring.inverse U) ^ 5) +
          11 * U ^ 4 * V ^ 2 * (V + U ^ 2) * (X ^ 5 * (U * V ^ 2 * (V + U ^ 2)) - (V - U ^ 2)) +
          U ^ 8 * ((X ^ 5 * (U * V ^ 2 * (V + U ^ 2))) ^ 2 - (V - U ^ 2) ^ 2) := by ring
      _ = U ^ 5 * V ^ 4 * (V + U ^ 2) ^ 2 *
            (Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5) := by
            rw [Ring.mul_inverse_cancel _ huU, hX5']; ring
  have hNA2_eq : Poly2.eval pNA2 U V =
      U ^ 4 * V ^ 5 * Poly2.eval pVP U V ^ 4 * (E10 ^ 6 * Ring.inverse E50 ^ 6) := by
    have h10 := congrArg (expand 10 (NeZero.ne 10))
      (pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six K)
    rw [map_sub, map_sub, map_mul, map_pow, map_pow, expand_ringInverse_of_isUnit _ huE5,
      expand_ten_expand_five, ← show E10 = expand 10 _ E1 from rfl, map_pow,
      expand_ringInverse_of_isUnit _ (isUnit_rogersRamanujan K),
      ← show V = expand 10 _ (rogersRamanujan K) from rfl, map_mul, map_ofNat, expand_X,
      map_mul, map_pow, expand_X, ← pow_mul, show 10 * 2 = 20 by decide, map_pow,
      ← show V = expand 10 _ (rogersRamanujan K) from rfl] at h10
    have hX5' : X ^ 5 * (U * V ^ 2 * (V + U ^ 2)) = V - U ^ 2 := by
      rw [hDX_ev, hNX_ev] at hX5; linear_combination hX5
    rw [eval_pNA2, hVP_ev, h10]
    calc U ^ 4 * (V + U ^ 2) ^ 4 - 11 * (V - U ^ 2) ^ 2 * V * U ^ 2 * (V + U ^ 2) ^ 2 -
          (V - U ^ 2) ^ 4 * V ^ 2
        = U ^ 4 * V ^ 5 * (V + U ^ 2) ^ 4 *
            (Ring.inverse V ^ 5 - 11 * X ^ 10 - X ^ 20 * V ^ 5) +
          (U ^ 4 * (V + U ^ 2) ^ 4) * (1 - (V * Ring.inverse V) ^ 5) +
          11 * V * U ^ 2 * (V + U ^ 2) ^ 2 *
            ((X ^ 5 * (U * V ^ 2 * (V + U ^ 2))) ^ 2 - (V - U ^ 2) ^ 2) +
          V ^ 2 * ((X ^ 5 * (U * V ^ 2 * (V + U ^ 2))) ^ 4 - (V - U ^ 2) ^ 4) := by ring
      _ = U ^ 4 * V ^ 5 * (V + U ^ 2) ^ 4 *
            (Ring.inverse V ^ 5 - 11 * X ^ 10 - X ^ 20 * V ^ 5) := by
            rw [Ring.mul_inverse_cancel _ huV, hX5']; ring
  have h14_Y : 1 + 4 * Y = E10 ^ 2 * E25 ^ 4 * Ring.inverse (E5 ^ 4 * E50 ^ 2) := by
    have h := congrArg (expand 5 (NeZero.ne 5)) (one_add_four_mul_tangXi K)
    rw [map_add, map_one, map_mul, map_ofNat, ← show Y = expand 5 _ ξ from rfl,
      map_mul, map_mul, map_pow, map_pow, expand_five_expand_two, expand_five_expand_five,
      expand_ringInverse_of_isUnit _ ((huE1.pow 4).mul (huE10.pow 2)),
      map_mul, map_pow, map_pow, ← show E5 = expand 5 _ E1 from rfl,
      expand_five_expand_ten] at h
    exact h
  have h15_Y : 1 + 5 * Y = E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50) := by
    have h := congrArg (expand 5 (NeZero.ne 5)) (one_add_five_mul_tangXi K)
    rw [map_add, map_one, map_mul, map_ofNat, ← show Y = expand 5 _ ξ from rfl,
      map_mul, map_mul, map_pow, expand_five_expand_two, expand_five_expand_five,
      expand_ringInverse_of_isUnit _ ((huE1.pow 5).mul huE10),
      map_mul, map_pow, ← show E5 = expand 5 _ E1 from rfl,
      expand_five_expand_ten] at h
    exact h
  have hN14_eq : Poly2.eval pN14 U V = Poly2.eval pDxi U V * (1 + 4 * Y) := by
    rw [eval_pN14, ← hY_rel]; ring
  have hN15_eq : Poly2.eval pN15 U V = Poly2.eval pDxi U V * (1 + 5 * Y) := by
    have hN15_ev : Poly2.eval pN15 U V = Poly2.eval pDxi U V + 5 * Poly2.eval pNxi U V := by
      rw [eval_pN15, eval_pDxi, eval_pNxi]; ring
    rw [hN15_ev, ← hY_rel]; ring
  have hY_eta : Y = X ^ 5 * E10 * E50 ^ 3 * Ring.inverse E5 ^ 3 * Ring.inverse E25 := by
    have h := congrArg (expand 5 (NeZero.ne 5)) (tangXi_def K)
    rw [← show Y = expand 5 _ ξ from rfl, map_mul, map_mul, map_mul, map_mul, expand_X,
      expand_five_expand_two, map_pow, expand_five_expand_ten, map_pow,
      expand_ringInverse_of_isUnit _ huE1, ← show E5 = expand 5 _ E1 from rfl,
      expand_ringInverse_of_isUnit _ huE5, expand_five_expand_five] at h
    exact h
  have hY_clear : Y * E5 ^ 3 * E25 = X ^ 5 * E10 * E50 ^ 3 := by
    rw [hY_eta]
    calc (X ^ 5 * E10 * E50 ^ 3 * Ring.inverse E5 ^ 3 * Ring.inverse E25) * E5 ^ 3 * E25
        = X ^ 5 * E10 * E50 ^ 3 * (Ring.inverse E5 * E5) ^ 3 * (Ring.inverse E25 * E25) := by ring
      _ = X ^ 5 * E10 * E50 ^ 3 := by
          rw [Ring.inverse_mul_cancel _ huE5, Ring.inverse_mul_cancel _ huE25,
            one_pow, mul_one, mul_one]
  have hrel_Dxi : Poly2.eval pDxi U V * E10 * E50 ^ 3 =
      Poly2.eval pDX U V * Poly2.eval pVP U V * E5 ^ 3 * E25 := by
    apply cancel_X_pow 5
    calc (X : K⟦X⟧) ^ 5 * (Poly2.eval pDxi U V * E10 * E50 ^ 3)
        = Poly2.eval pDxi U V * (X ^ 5 * E10 * E50 ^ 3) := by ring
      _ = (Poly2.eval pDxi U V * Y) * E5 ^ 3 * E25 := by rw [← hY_clear]; ring
      _ = (X : K⟦X⟧) ^ 5 * (Poly2.eval pDX U V * Poly2.eval pVP U V * E5 ^ 3 * E25) := by
            rw [hY_rel, hNxi_eq]; ring
  have huU_rng : U ∈ Set.range (expand 5 (NeZero.ne 5)) := ⟨rogersRamanujan K, rfl⟩
  have huV_rng : V ∈ Set.range (expand 5 (NeZero.ne 5)) :=
    ⟨expand 2 (NeZero.ne 2) (rogersRamanujan K), expand_five_expand_two _⟩
  have hdis_m : ∀ (m : ℕ),
      5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ m)) *
          Poly2.eval pDX U V ^ dissectMaxR m (q1Poly1.pow (3 * m)) (p2Poly1.pow m) *
          E5 ^ (19 * m) * U ^ (12 * m) * V ^ m =
        5 * E25 ^ (15 * m) * E50 ^ m * E10 ^ (3 * m) *
          Poly2.eval (dissectPoly2 m 0 (q1Poly1.pow (3 * m)) (p2Poly1.pow m)) U V := by
    intro m
    let pre0 : K⟦X⟧ := E5 ^ (15 * m) * E10 ^ m * E2 ^ (3 * m) * Ring.inverse E1 ^ (19 * m) *
      Ring.inverse (rogersRamanujan K) ^ (12 * m) *
      Ring.inverse (expand 2 (NeZero.ne 2) (rogersRamanujan K)) ^ m
    have hpre : expand 5 (NeZero.ne 5) pre0 =
        E25 ^ (15 * m) * E50 ^ m * E10 ^ (3 * m) * Ring.inverse E5 ^ (19 * m) *
          Ring.inverse U ^ (12 * m) * Ring.inverse V ^ m := by
      have hus : IsUnit (expand 2 (NeZero.ne 2) (rogersRamanujan K)) :=
        (expand 2 (NeZero.ne 2)).isUnit_map (isUnit_rogersRamanujan K)
      dsimp only [pre0, E5, E10, E25, E50, U, V, E2]
      rw [rogersRamanujanFive_def]
      simp only [map_mul, map_pow]
      rw [expand_ringInverse_of_isUnit _ huE1,
        expand_ringInverse_of_isUnit _ (isUnit_rogersRamanujan K),
        expand_ringInverse_of_isUnit _ hus,
        expand_five_expand_five, expand_five_expand_ten, expand_five_expand_two,
        expand_five_expand_two]
    have hxim : ξ ^ m =
        expand 5 (NeZero.ne 5) pre0 *
          (X ^ m * Poly1.eval (q1Poly1.pow (3 * m)) (X * U) *
            Poly1.eval (p2Poly1.pow m) (X ^ 2 * V)) := by
      rw [hpre, hxi_fac]; simp only [Poly1.eval_pow, mul_pow, ← pow_mul]; ring
    have hexp_d : expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ m)) =
        (E25 ^ (15 * m) * E50 ^ m * E10 ^ (3 * m) * Ring.inverse E5 ^ (19 * m) *
          Ring.inverse U ^ (12 * m) * Ring.inverse V ^ m) *
        expand 5 (NeZero.ne 5) (dissect 5 0 (X ^ m * Poly1.eval (q1Poly1.pow (3 * m)) (X * U) *
          Poly1.eval (p2Poly1.pow m) (X ^ 2 * V))) := by
      rw [hxim, dissect_expand_mul _ (by decide : 0 < 5), map_mul, hpre]
    rw [hexp_d, ← dissect_five_poly_mul_eval m 0 (by decide) (q1Poly1.pow (3 * m))
      (p2Poly1.pow m) U V huU_rng huV_rng hX5]
    calc 5 * ((E25 ^ (15 * m) * E50 ^ m * E10 ^ (3 * m) * Ring.inverse E5 ^ (19 * m) *
            Ring.inverse U ^ (12 * m) * Ring.inverse V ^ m) *
          expand 5 (NeZero.ne 5) (dissect 5 0 (X ^ m * Poly1.eval (q1Poly1.pow (3 * m)) (X * U) *
            Poly1.eval (p2Poly1.pow m) (X ^ 2 * V)))) *
          Poly2.eval pDX U V ^ dissectMaxR m (q1Poly1.pow (3 * m)) (p2Poly1.pow m) *
          E5 ^ (19 * m) * U ^ (12 * m) * V ^ m
        = 5 * E25 ^ (15 * m) * E50 ^ m * E10 ^ (3 * m) *
            (Poly2.eval pDX U V ^ dissectMaxR m (q1Poly1.pow (3 * m)) (p2Poly1.pow m) *
              expand 5 (NeZero.ne 5) (dissect 5 0
                (X ^ m * Poly1.eval (q1Poly1.pow (3 * m)) (X * U) *
                  Poly1.eval (p2Poly1.pow m) (X ^ 2 * V)))) *
            (Ring.inverse E5 * E5) ^ (19 * m) *
            (Ring.inverse U * U) ^ (12 * m) * (Ring.inverse V * V) ^ m := by ring
      _ = 5 * E25 ^ (15 * m) * E50 ^ m * E10 ^ (3 * m) *
            (Poly2.eval pDX U V ^ dissectMaxR m (q1Poly1.pow (3 * m)) (p2Poly1.pow m) *
              expand 5 (NeZero.ne 5) (dissect 5 0
                (X ^ m * Poly1.eval (q1Poly1.pow (3 * m)) (X * U) *
                  Poly1.eval (p2Poly1.pow m) (X ^ 2 * V)))) := by
            rw [Ring.inverse_mul_cancel _ huE5, Ring.inverse_mul_cancel _ huU,
              Ring.inverse_mul_cancel _ huV, one_pow, one_pow, one_pow,
              mul_one, mul_one, mul_one]
  exact ⟨hsum_pow, hVP_unit, hDX_unit, hDxi_unit, hNX_eq, hNxi_eq, hY_rel,
    hNA1_eq, hNA2_eq, h14_Y, h15_Y, hN14_eq, hN15_eq, hrel_Dxi, hdis_m⟩

private lemma tangXi_power_sums {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ5 : ζ ^ 5 = 1)
    (hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0) :
    let ξ := tangXi K
    let Y := expand 5 (NeZero.ne 5) (tangXi K)
    let c1 := 205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5
    let c2 := 215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5
    let c3 := 85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5
    let c4 := 15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5
    (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (ξ ^ 1)) = c1 ∧
    (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (ξ ^ 2)) = c1 ^ 2 + 2 * c2 ∧
    (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (ξ ^ 3)) = c1 ^ 3 + 3 * c1 * c2 + 3 * c3 ∧
    (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (ξ ^ 4)) =
      c1 ^ 4 + 4 * c1 ^ 2 * c2 + 4 * c1 * c3 + 2 * c2 ^ 2 + 4 * c4 := by
  obtain ⟨hsum_pow, hVP_unit, hDX_unit, hDxi_unit, hNX_eq, hNxi_eq, hY_rel,
    hNA1_eq, hNA2_eq, h14_Y, h15_Y, hN14_eq, hN15_eq, hrel_Dxi, hdis_m⟩ :=
    tangXi_power_sum_basis hζ5 hprim
  set ξ := tangXi K
  set Y := expand 5 (NeZero.ne 5) ξ
  set U := rogersRamanujanFive K
  set V := expand 10 (NeZero.ne 10) (rogersRamanujan K)
  set E1 := pentagonalSeries K
  set E5 := expand 5 (NeZero.ne 5) E1
  set E10 := expand 10 (NeZero.ne 10) E1
  set E25 := expand 25 (NeZero.ne 25) E1
  set E50 := expand 50 (NeZero.ne 50) E1
  have huE5 : IsUnit E5 := isUnit_expand_pentagonalSeries K (NeZero.ne 5)
  have huE10 : IsUnit E10 := isUnit_expand_pentagonalSeries K (NeZero.ne 10)
  have huE25 : IsUnit E25 := isUnit_expand_pentagonalSeries K (NeZero.ne 25)
  have huE50 : IsUnit E50 := isUnit_expand_pentagonalSeries K (NeZero.ne 50)
  have huU : IsUnit U := isUnit_rogersRamanujanFive K
  have huV : IsUnit V := (expand 10 (NeZero.ne 10)).isUnit_map (isUnit_rogersRamanujan K)
  have hDX_VP : Poly2.eval pDX U V = U * V ^ 2 * Poly2.eval pVP U V := by
    rw [eval_pDX, eval_pVP]
  set c1 : K⟦X⟧ := 205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5
  set c2 : K⟦X⟧ := 215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5
  set c3 : K⟦X⟧ := 85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5
  set c4 : K⟦X⟧ := 15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5
  have hs1 : (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (ξ ^ 1)) = c1 := by
    rw [hsum_pow 1 ξ]
    have hpid := poly2_id_m1 hY_rel
    dsimp only at hpid
    have hd1 := hdis_m 1
    have hmax1 : dissectMaxR 1 (q1Poly1.pow (3 * 1)) (p2Poly1.pow 1) = 6 := by decide
    have hev_p2 : Poly2.eval (dissectPoly2 1 0 (q1Poly1.pow 3) (p2Poly1.pow 1)) U V =
        Poly2.eval (dissectPoly2 1 0 (q1Poly1.pow 3) p2Poly1) U V := by
      have hp2_ev : Poly1.eval (p2Poly1.pow 1) (X ^ 2 * V) = Poly1.eval p2Poly1 (X ^ 2 * V) := by
        simp only [Poly1.eval_pow, pow_one]
      have hmax_eq : dissectMaxR 1 (q1Poly1.pow 3) (p2Poly1.pow 1) =
          dissectMaxR 1 (q1Poly1.pow 3) p2Poly1 := by decide
      have huU_rng : U ∈ Set.range (expand 5 (NeZero.ne 5)) := ⟨rogersRamanujan K, rfl⟩
      have huV_rng : V ∈ Set.range (expand 5 (NeZero.ne 5)) :=
        ⟨expand 2 (NeZero.ne 2) (rogersRamanujan K), expand_five_expand_two _⟩
      have hX5 : Poly2.eval pDX U V * (X : K⟦X⟧) ^ 5 = Poly2.eval pNX U V := by
        rw [hNX_eq]; ring
      rw [← dissect_five_poly_mul_eval 1 0 (by decide) _ _ U V huU_rng huV_rng hX5,
        ← dissect_five_poly_mul_eval 1 0 (by decide) _ _ U V huU_rng huV_rng hX5,
        hp2_ev, hmax_eq]
    rw [hmax1, show 3 * 1 = 3 from rfl, show 19 * 1 = 19 from rfl, show 12 * 1 = 12 from rfl,
      show 15 * 1 = 15 from rfl, pow_one V, pow_one E50, hev_p2] at hd1
    set den1 : K⟦X⟧ := Poly2.eval pDX U V ^ 7 * Poly2.eval pVP U V *
      Poly2.eval pDxi U V ^ 4 * E5 ^ 19 * E10 ^ 2 * E25 ^ 4 * U ^ 12 * V
    have hX5_1 : (X : K⟦X⟧) ^ 5 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 1))) * den1) =
        (X : K⟦X⟧) ^ 5 * (c1 * den1) := by
      calc (X : K⟦X⟧) ^ 5 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 1))) * den1)
          = ((X : K⟦X⟧) ^ 5 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 1))) * den1)) *
              (Ring.inverse (E5 ^ 4 * E50 ^ 2) * (E5 ^ 4 * E50 ^ 2)) := by
              rw [Ring.inverse_mul_cancel _ ((huE5.pow 4).mul (huE50.pow 2)), mul_one]
        _ = (5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 1)) *
                Poly2.eval pDX U V ^ 6 * E5 ^ 19 * U ^ 12 * V) *
              (Poly2.eval pDxi U V * (E10 ^ 2 * E25 ^ 4 * Ring.inverse (E5 ^ 4 * E50 ^ 2))) *
              (X ^ 5 * (Poly2.eval pDX U V * Poly2.eval pVP U V)) *
              Poly2.eval pDxi U V ^ 3 * (E5 ^ 4 * E50 ^ 2) := by
              dsimp only [den1]; ring
        _ = (5 * Poly2.eval pN14 U V * Poly2.eval pNxi U V * Poly2.eval pDxi U V ^ 3 *
                Poly2.eval (dissectPoly2 1 0 (q1Poly1.pow 3) p2Poly1) U V) *
              E25 ^ 15 * E10 ^ 3 * E5 ^ 4 * E50 ^ 3 := by
              rw [hd1, ← h14_Y, ← hN14_eq, ← hNxi_eq]; ring
        _ = (X : K⟦X⟧) ^ 5 * c1 * Poly2.eval pDX U V * U ^ 12 * V *
              (U * V ^ 2 * Poly2.eval pVP U V) ^ 5 * Poly2.eval pDxi U V ^ 4 *
              (Poly2.eval pDxi U V * E10 * E50 ^ 3) * E10 ^ 2 * E25 ^ 3 * E5 ^ 16 *
              (Ring.inverse E25 * E25) ^ 12 := by
              rw [hpid, hNA1_eq, hNX_eq]; dsimp only [c1]; ring
        _ = (X : K⟦X⟧) ^ 5 * (c1 * den1) := by
              rw [Ring.inverse_mul_cancel _ huE25, hrel_Dxi, ← hDX_VP]
              dsimp only [den1]; ring
    have hcancel := cancel_X_pow 5 hX5_1
    have huden : IsUnit den1 :=
      (((((((hDX_unit.pow 7).mul hVP_unit).mul (hDxi_unit.pow 4)).mul (huE5.pow 19)).mul
        (huE10.pow 2)).mul (huE25.pow 4)).mul (huU.pow 12)).mul huV
    exact huden.mul_right_cancel hcancel
  have hs2 : (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (ξ ^ 2)) = c1 ^ 2 + 2 * c2 := by
    rw [hsum_pow 2 ξ]
    have hpid := poly2_id_m2 hY_rel
    dsimp only at hpid
    have hd2 := hdis_m 2
    have hmax2 : dissectMaxR 2 (q1Poly1.pow (3 * 2)) (p2Poly1.pow 2) = 12 := by decide
    rw [hmax2, show 3 * 2 = 6 from rfl, show 19 * 2 = 38 from rfl, show 12 * 2 = 24 from rfl,
      show 15 * 2 = 30 from rfl] at hd2
    set den2 : K⟦X⟧ := Poly2.eval pDX U V ^ 13 * Poly2.eval pVP U V *
      Poly2.eval pDxi U V ^ 9 * E5 ^ 38 * E10 ^ 5 * E25 * U ^ 24 * V ^ 2
    have hX5_2 : (X : K⟦X⟧) ^ 5 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 2))) * den2) =
        (X : K⟦X⟧) ^ 5 * ((c1 ^ 2 + 2 * c2) * den2) := by
      calc (X : K⟦X⟧) ^ 5 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 2))) * den2)
          = ((X : K⟦X⟧) ^ 5 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 2))) * den2)) *
              (Ring.inverse (E5 ^ 5 * E50) * (E5 ^ 5 * E50)) := by
              rw [Ring.inverse_mul_cancel _ ((huE5.pow 5).mul huE50), mul_one]
        _ = (5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 2)) *
                Poly2.eval pDX U V ^ 12 * E5 ^ 38 * U ^ 24 * V ^ 2) *
              (X ^ 5 * (Poly2.eval pDX U V * Poly2.eval pVP U V)) *
              (Poly2.eval pDxi U V * (E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50))) *
              Poly2.eval pDxi U V ^ 8 * (E5 ^ 5 * E50) := by
              dsimp only [den2]; ring
        _ = (5 * Poly2.eval pNxi U V * Poly2.eval pN15 U V * Poly2.eval pDxi U V ^ 8 *
                Poly2.eval (dissectPoly2 2 0 (q1Poly1.pow 6) (p2Poly1.pow 2)) U V) *
              E25 ^ 30 * E10 ^ 6 * E5 ^ 5 * E50 ^ 3 := by
              rw [hd2, ← h15_Y, ← hN15_eq, ← hNxi_eq]; ring
        _ = (X : K⟦X⟧) ^ 5 * (c1 ^ 2 + 2 * c2) * Poly2.eval pDX U V * U ^ 24 * V ^ 2 *
              (U * V ^ 2 * Poly2.eval pVP U V) ^ 11 * Poly2.eval pDxi U V ^ 9 *
              (Poly2.eval pDxi U V * E10 * E50 ^ 3) * E10 ^ 5 * E5 ^ 35 *
              (Ring.inverse E25 * E25) ^ 30 := by
              rw [hpid, hNA1_eq, hNX_eq]; dsimp only [c1, c2]; ring
        _ = (X : K⟦X⟧) ^ 5 * ((c1 ^ 2 + 2 * c2) * den2) := by
              rw [Ring.inverse_mul_cancel _ huE25, hrel_Dxi, ← hDX_VP]
              dsimp only [den2]; ring
    have hcancel := cancel_X_pow 5 hX5_2
    have huden : IsUnit den2 :=
      (((((((hDX_unit.pow 13).mul hVP_unit).mul (hDxi_unit.pow 9)).mul (huE5.pow 38)).mul
        (huE10.pow 5)).mul huE25).mul (huU.pow 24)).mul (huV.pow 2)
    exact huden.mul_right_cancel hcancel
  have hs3 : (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (ξ ^ 3)) =
      c1 ^ 3 + 3 * c1 * c2 + 3 * c3 := by
    rw [hsum_pow 3 ξ]
    have hpid := poly2_id_m3 hY_rel
    dsimp only at hpid
    have hd3 := hdis_m 3
    have hmax3 : dissectMaxR 3 (q1Poly1.pow (3 * 3)) (p2Poly1.pow 3) = 18 := by decide
    rw [hmax3, show 3 * 3 = 9 from rfl, show 19 * 3 = 57 from rfl, show 12 * 3 = 36 from rfl,
      show 15 * 3 = 45 from rfl] at hd3
    set den3 : K⟦X⟧ := Poly2.eval pDX U V ^ 18 * Poly2.eval pDxi U V ^ 15 *
      E5 ^ 57 * E10 ^ 15 * E25 ^ 3 * E50 ^ 3 * U ^ 36 * V ^ 3
    have h_eq3 : (5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 3))) * den3 =
        (c1 ^ 3 + 3 * c1 * c2 + 3 * c3) * den3 := by
      calc (5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 3))) * den3
          = ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 3))) * den3) *
              (Ring.inverse (E5 ^ 5 * E50) * (E5 ^ 5 * E50)) ^ 3 := by
              rw [Ring.inverse_mul_cancel _ ((huE5.pow 5).mul huE50), one_pow, mul_one]
        _ = (5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 3)) *
                Poly2.eval pDX U V ^ 18 * E5 ^ 57 * U ^ 36 * V ^ 3) *
              (Poly2.eval pDxi U V * (E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50))) ^ 3 *
              Poly2.eval pDxi U V ^ 12 * (E5 ^ 5 * E50) ^ 3 * E50 ^ 3 := by
              dsimp only [den3]; ring
        _ = (5 * Poly2.eval pN15 U V ^ 3 * Poly2.eval pDxi U V ^ 12 *
                Poly2.eval (dissectPoly2 3 0 (q1Poly1.pow 9) (p2Poly1.pow 3)) U V) *
              E25 ^ 45 * E10 ^ 9 * E5 ^ 15 * E50 ^ 9 := by
              rw [hd3, ← h15_Y, ← hN15_eq]; ring
        _ = (c1 ^ 3 + 3 * c1 * c2 + 3 * c3) * Poly2.eval pDxi U V ^ 15 *
              U ^ 36 * V ^ 3 * (U * V ^ 2 * Poly2.eval pVP U V) ^ 18 *
              E5 ^ 57 * E10 ^ 15 * E25 ^ 3 * E50 ^ 3 *
              (Ring.inverse E25 * E25) ^ 42 * (Ring.inverse E50 * E50) ^ 6 := by
              rw [hpid, hNA1_eq, hNA2_eq]; dsimp only [c1, c2, c3]; ring
        _ = (c1 ^ 3 + 3 * c1 * c2 + 3 * c3) * den3 := by
              rw [Ring.inverse_mul_cancel _ huE25, Ring.inverse_mul_cancel _ huE50, ← hDX_VP]
              dsimp only [den3]; ring
    have huden : IsUnit den3 :=
      (((((((hDX_unit.pow 18).mul (hDxi_unit.pow 15)).mul (huE5.pow 57)).mul
        (huE10.pow 15)).mul (huE25.pow 3)).mul (huE50.pow 3)).mul (huU.pow 36)).mul (huV.pow 3)
    exact huden.mul_right_cancel h_eq3
  have hs4 : (∑ k ∈ Finset.range 5, rescale (ζ ^ k) (ξ ^ 4)) =
      c1 ^ 4 + 4 * c1 ^ 2 * c2 + 4 * c1 * c3 + 2 * c2 ^ 2 + 4 * c4 := by
    rw [hsum_pow 4 ξ]
    have hpid := poly2_id_m4 hY_rel
    dsimp only at hpid
    have hd4 := hdis_m 4
    have hmax4 : dissectMaxR 4 (q1Poly1.pow (3 * 4)) (p2Poly1.pow 4) = 23 := by decide
    rw [hmax4, show 3 * 4 = 12 from rfl, show 19 * 4 = 76 from rfl, show 12 * 4 = 48 from rfl,
      show 15 * 4 = 60 from rfl] at hd4
    set den4 : K⟦X⟧ := Poly2.eval pDX U V ^ 25 * Poly2.eval pVP U V ^ 2 *
      Poly2.eval pDxi U V ^ 18 * E5 ^ 76 * E10 ^ 10 * E25 ^ 2 * U ^ 48 * V ^ 4
    have hX10_4 : (X : K⟦X⟧) ^ 10 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 4))) * den4) =
        (X : K⟦X⟧) ^ 10 *
          ((c1 ^ 4 + 4 * c1 ^ 2 * c2 + 4 * c1 * c3 + 2 * c2 ^ 2 + 4 * c4) * den4) := by
      calc (X : K⟦X⟧) ^ 10 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 4))) * den4)
          = ((X : K⟦X⟧) ^ 10 * ((5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 4))) * den4)) *
              (Ring.inverse (E5 ^ 5 * E50) * (E5 ^ 5 * E50)) ^ 2 := by
              rw [Ring.inverse_mul_cancel _ ((huE5.pow 5).mul huE50), one_pow, mul_one]
        _ = (5 * expand 5 (NeZero.ne 5) (dissect 5 0 (ξ ^ 4)) *
                Poly2.eval pDX U V ^ 23 * E5 ^ 76 * U ^ 48 * V ^ 4) *
              (X ^ 5 * (Poly2.eval pDX U V * Poly2.eval pVP U V)) ^ 2 *
              (Poly2.eval pDxi U V * (E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50))) ^ 2 *
              Poly2.eval pDxi U V ^ 16 * (E5 ^ 5 * E50) ^ 2 := by
              dsimp only [den4]; ring
        _ = (5 * Poly2.eval pNxi U V ^ 2 * Poly2.eval pN15 U V ^ 2 * Poly2.eval pDxi U V ^ 16 *
                Poly2.eval (dissectPoly2 4 0 (q1Poly1.pow 12) (p2Poly1.pow 4)) U V) *
              E25 ^ 60 * E10 ^ 12 * E5 ^ 10 * E50 ^ 6 := by
              rw [hd4, ← h15_Y, ← hN15_eq, ← hNxi_eq]; ring
        _ = (X : K⟦X⟧) ^ 10 *
              (c1 ^ 4 + 4 * c1 ^ 2 * c2 + 4 * c1 * c3 + 2 * c2 ^ 2 + 4 * c4) *
              Poly2.eval pDX U V ^ 2 * U ^ 48 * V ^ 4 *
              (U * V ^ 2 * Poly2.eval pVP U V) ^ 21 * Poly2.eval pDxi U V ^ 18 *
              (Poly2.eval pDxi U V * E10 * E50 ^ 3) ^ 2 * E10 ^ 10 * E5 ^ 70 *
              (Ring.inverse E25 * E25) ^ 60 := by
              rw [hpid, hNA1_eq, hNX_eq]; dsimp only [c1, c2, c3, c4]; ring
        _ = (X : K⟦X⟧) ^ 10 *
              ((c1 ^ 4 + 4 * c1 ^ 2 * c2 + 4 * c1 * c3 + 2 * c2 ^ 2 + 4 * c4) * den4) := by
              rw [Ring.inverse_mul_cancel _ huE25, hrel_Dxi, ← hDX_VP]
              dsimp only [den4]; ring
    have hcancel := cancel_X_pow 10 hX10_4
    have huden : IsUnit den4 :=
      (((((((hDX_unit.pow 25).mul (hVP_unit.pow 2)).mul (hDxi_unit.pow 18)).mul
        (huE5.pow 76)).mul (huE10.pow 10)).mul (huE25.pow 2)).mul (huU.pow 48)).mul (huV.pow 4)
    exact huden.mul_right_cancel hcancel
  exact ⟨hs1, hs2, hs3, hs4⟩

private lemma tangXi_conj_prod {K : Type*} [Field K] {ζ : K}
    (hζ5 : ζ ^ 5 = 1)
    (hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0) :
    let ξ := tangXi K
    let Y := expand 5 (NeZero.ne 5) (tangXi K)
    let c5 := Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5
    (∏ k ∈ Finset.range 5, rescale (ζ ^ k) ξ) = c5 := by
  set ξ := tangXi K
  set Y := expand 5 (NeZero.ne 5) ξ
  set E1 := pentagonalSeries K
  set E2 := expand 2 (NeZero.ne 2) E1
  set E5 := expand 5 (NeZero.ne 5) E1
  set E10 := expand 10 (NeZero.ne 10) E1
  set E25 := expand 25 (NeZero.ne 25) E1
  set E50 := expand 50 (NeZero.ne 50) E1
  have huE1 : IsUnit E1 := isUnit_pentagonalSeries K
  have huE5 : IsUnit E5 := isUnit_expand_pentagonalSeries K (NeZero.ne 5)
  have huE10 : IsUnit E10 := isUnit_expand_pentagonalSeries K (NeZero.ne 10)
  have huE25 : IsUnit E25 := isUnit_expand_pentagonalSeries K (NeZero.ne 25)
  have huE50 : IsUnit E50 := isUnit_expand_pentagonalSeries K (NeZero.ne 50)
  have h15_Y : 1 + 5 * Y = E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50) := by
    have h := congrArg (expand 5 (NeZero.ne 5)) (one_add_five_mul_tangXi K)
    rw [map_add, map_one, map_mul, map_ofNat, ← show Y = expand 5 _ ξ from rfl,
      map_mul, map_mul, map_pow, expand_five_expand_two, expand_five_expand_five,
      expand_ringInverse_of_isUnit _ ((huE1.pow 5).mul huE10),
      map_mul, map_pow, ← show E5 = expand 5 _ E1 from rfl,
      expand_five_expand_ten] at h
    exact h
  have hY_eta : Y = X ^ 5 * E10 * E50 ^ 3 * Ring.inverse E5 ^ 3 * Ring.inverse E25 := by
    have h := congrArg (expand 5 (NeZero.ne 5)) (tangXi_def K)
    rw [← show Y = expand 5 _ ξ from rfl, map_mul, map_mul, map_mul, map_mul, expand_X,
      expand_five_expand_two, map_pow, expand_five_expand_ten, map_pow,
      expand_ringInverse_of_isUnit _ huE1, ← show E5 = expand 5 _ E1 from rfl,
      expand_ringInverse_of_isUnit _ huE5, expand_five_expand_five] at h
    exact h
  set c5 : K⟦X⟧ := Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5
  have hterm : ∀ k ∈ Finset.range 5,
      rescale (ζ ^ k) ξ =
        (PowerSeries.C (ζ ^ k) * X) * rescale (ζ ^ k) E2 * E10 ^ 3 *
          Ring.inverse (rescale (ζ ^ k) E1) ^ 3 * Ring.inverse E5 := by
    intro k _
    have hres_inv : rescale (ζ ^ k) (Ring.inverse E1) = Ring.inverse (rescale (ζ ^ k) E1) := by
      have h1 := congrArg (rescale (ζ ^ k)) (Ring.mul_inverse_cancel _ huE1)
      rw [map_mul, map_one] at h1
      exact ((rescale (ζ ^ k)).isUnit_map huE1).mul_left_cancel
        (h1.trans (Ring.mul_inverse_cancel _ ((rescale (ζ ^ k)).isUnit_map huE1)).symm)
    have hE5_inv : rescale (ζ ^ k) (Ring.inverse E5) = Ring.inverse E5 := by
      have h1 := congrArg (rescale (ζ ^ k)) (Ring.mul_inverse_cancel _ huE5)
      rw [map_mul, map_one, rescale_invariant_of_five_dvd hζ5 k E1] at h1
      exact huE5.mul_left_cancel (h1.trans (Ring.mul_inverse_cancel _ huE5).symm)
    have hE10_eq : E10 = expand 5 (NeZero.ne 5) E2 := (expand_five_expand_two E1).symm
    dsimp only [ξ]
    rw [tangXi_def, show pentagonalSeries K = E1 from rfl,
      show expand 2 (NeZero.ne 2) E1 = E2 from rfl,
      show expand 5 (NeZero.ne 5) E1 = E5 from rfl,
      show expand 10 (NeZero.ne 10) E1 = E10 from rfl,
      map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, rescale_X, hres_inv,
      hE5_inv, hE10_eq, rescale_invariant_of_five_dvd hζ5 k E2, ← hE10_eq]
  dsimp only
  rw [Finset.prod_congr rfl hterm]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow]
  have hXprod : (∏ k ∈ Finset.range 5, PowerSeries.C (ζ ^ k)) * (X : K⟦X⟧) ^ 5 = X ^ 5 := by
    rw [← map_prod]
    have hz10 : (∏ k ∈ Finset.range 5, ζ ^ k) = 1 := by
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_one]
      simp only [pow_zero, pow_one]
      calc 1 * ζ * ζ ^ 2 * ζ ^ 3 * ζ ^ 4 = (ζ ^ 5) ^ 2 := by ring
        _ = 1 := by rw [hζ5, one_pow]
    rw [hz10, map_one, one_mul]
  have hE1prod : (∏ k ∈ Finset.range 5, rescale (ζ ^ k) E1) = E5 ^ 6 * Ring.inverse E25 := by
    have h := prod_rescale_primitive_fifth_pentagonalSeries hζ5 hprim
    change (∏ k ∈ Finset.range 5, rescale (ζ ^ k) E1) * E25 = E5 ^ 6 at h
    refine huE25.mul_right_cancel ?_
    rw [h, mul_assoc, Ring.inverse_mul_cancel _ huE25, mul_one]
  have hE2prod : (∏ k ∈ Finset.range 5, rescale (ζ ^ k) E2) = E10 ^ 6 * Ring.inverse E50 := by
    have h := prod_rescale_primitive_fifth_expand_two_pentagonalSeries hζ5 hprim
    change (∏ k ∈ Finset.range 5, rescale (ζ ^ k) E2) * E50 = E10 ^ 6 at h
    refine huE50.mul_right_cancel ?_
    rw [h, mul_assoc, Ring.inverse_mul_cancel _ huE50, mul_one]
  have hinv_prod : (∏ k ∈ Finset.range 5, Ring.inverse (rescale (ζ ^ k) E1)) =
      Ring.inverse (∏ k ∈ Finset.range 5, rescale (ζ ^ k) E1) := by
    have hu_prod : IsUnit (∏ k ∈ Finset.range 5, rescale (ζ ^ k) E1) :=
      Finset.prod_induction _ _ (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
        fun k _ ↦ (rescale (ζ ^ k)).isUnit_map huE1
    refine hu_prod.mul_left_cancel ?_
    rw [← Finset.prod_mul_distrib]
    have h1 : ∀ k ∈ Finset.range 5,
        rescale (ζ ^ k) E1 * Ring.inverse (rescale (ζ ^ k) E1) = 1 := fun k _ ↦
      Ring.mul_inverse_cancel _ ((rescale (ζ ^ k)).isUnit_map huE1)
    rw [Finset.prod_congr rfl h1, Finset.prod_const_one, Ring.mul_inverse_cancel _ hu_prod]
  have hinv_E5E25 : Ring.inverse (E5 ^ 6 * Ring.inverse E25) = E25 * Ring.inverse E5 ^ 6 := by
    have hu := (huE5.pow 6).mul (isUnit_ringInverse.mpr huE25)
    refine hu.mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ hu]
    symm
    calc (E5 ^ 6 * Ring.inverse E25) * (E25 * Ring.inverse E5 ^ 6)
        = (E5 * Ring.inverse E5) ^ 6 * (Ring.inverse E25 * E25) := by ring
      _ = 1 := by
          rw [Ring.mul_inverse_cancel _ huE5, Ring.inverse_mul_cancel _ huE25,
            one_pow, mul_one]
  rw [hXprod, hE2prod, hinv_prod, hE1prod, hinv_E5E25, ← pow_mul]
  have hc5_fac : c5 = Y * (1 + 5 * Y) ^ 4 := by dsimp only [c5]; ring
  rw [← show c5 = Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5 from rfl,
    hc5_fac, h15_Y, hY_eta]
  have hu5_den : IsUnit (E5 ^ 23 * E50) := (huE5.pow 23).mul huE50
  refine hu5_den.mul_right_cancel ?_
  have h15_4 : (E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50)) ^ 4 * (E5 ^ 5 * E50) ^ 4 =
      (E10 ^ 5 * E25) ^ 4 := by
    rw [← mul_pow, mul_assoc (E10 ^ 5 * E25),
      Ring.inverse_mul_cancel _ ((huE5.pow 5).mul huE50), mul_one]
  have hlhs : (X ^ 5 * (E10 ^ 6 * Ring.inverse E50) * E10 ^ (3 * 5) *
        (E25 * Ring.inverse E5 ^ 6) ^ 3 * Ring.inverse E5 ^ 5) * (E5 ^ 23 * E50) =
      X ^ 5 * E10 ^ 21 * E25 ^ 3 := by
    calc (X ^ 5 * (E10 ^ 6 * Ring.inverse E50) * E10 ^ (3 * 5) *
          (E25 * Ring.inverse E5 ^ 6) ^ 3 * Ring.inverse E5 ^ 5) * (E5 ^ 23 * E50)
        = X ^ 5 * E10 ^ 21 * E25 ^ 3 * (Ring.inverse E5 * E5) ^ 23 *
            (Ring.inverse E50 * E50) := by ring
      _ = X ^ 5 * E10 ^ 21 * E25 ^ 3 := by
          rw [Ring.inverse_mul_cancel _ huE5, Ring.inverse_mul_cancel _ huE50,
            one_pow, mul_one, mul_one]
  have hrhs : ((X ^ 5 * E10 * E50 ^ 3 * Ring.inverse E5 ^ 3 * Ring.inverse E25) *
        (E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50)) ^ 4) * (E5 ^ 23 * E50) =
      X ^ 5 * E10 ^ 21 * E25 ^ 3 := by
    have h1 : ((X ^ 5 * E10 * E50 ^ 3 * Ring.inverse E5 ^ 3 * Ring.inverse E25) *
          (E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50)) ^ 4) * (E5 ^ 23 * E50) =
        X ^ 5 * E10 * ((E10 ^ 5 * E25 * Ring.inverse (E5 ^ 5 * E50)) ^ 4 *
            (E5 ^ 5 * E50) ^ 4) * (Ring.inverse E5 * E5) ^ 3 * Ring.inverse E25 := by ring
    rw [h1, h15_4, Ring.inverse_mul_cancel _ huE5, one_pow, mul_one]
    calc X ^ 5 * E10 * (E10 ^ 5 * E25) ^ 4 * Ring.inverse E25
        = X ^ 5 * E10 ^ 21 * E25 ^ 3 * (Ring.inverse E25 * E25) := by ring
      _ = X ^ 5 * E10 ^ 21 * E25 ^ 3 := by rw [Ring.inverse_mul_cancel _ huE25, mul_one]
  exact hlhs.trans hrhs.symm

private lemma tangXi_modular_eq_of_primitive_fifth {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ5 : ζ ^ 5 = 1)
    (hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0) :
    let ξ := tangXi K
    let Y := expand 5 (NeZero.ne 5) (tangXi K)
    ξ ^ 5 -
      (205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 4 -
      (215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 3 -
      (85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5) * ξ ^ 2 -
      (15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5) * ξ -
      (Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5) = 0 := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := tangXi_power_sums hζ5 hprim
  have he5 := tangXi_conj_prod hζ5 hprim
  dsimp only at hs1 hs2 hs3 hs4 he5
  set ξ := tangXi K
  set Y := expand 5 (NeZero.ne 5) ξ
  set c1 := 205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5
  set c2 := 215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5
  set c3 := 85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5
  set c4 := 15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5
  set c5 := Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5
  have hres0 : rescale (ζ ^ 0) ξ = ξ := by
    ext d; rw [coeff_rescale, pow_zero, one_pow, one_mul]
  rw [pow_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hs1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, map_pow, map_pow, map_pow, map_pow, map_pow] at hs2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, map_pow, map_pow, map_pow, map_pow, map_pow] at hs3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, map_pow, map_pow, map_pow, map_pow, map_pow] at hs4
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one] at he5
  have h24 := vieta_fifth_from_power_sums (rescale (ζ ^ 0) ξ) (rescale (ζ ^ 1) ξ)
    (rescale (ζ ^ 2) ξ) (rescale (ζ ^ 3) ξ) (rescale (ζ ^ 4) ξ) c1 c2 c3 c4 c5
    hs1 hs2 hs3 hs4 he5
  rw [hres0] at h24
  ext d
  have hd := congrArg (coeff d) h24
  rw [coeff_ofNat_mul, map_zero, mul_eq_zero] at hd
  exact hd.resolve_left (by norm_num)

/-- **Chern–Hirschhorn modular equation** `\eqref{Mod-eq-CH}`: over any commutative ring `R`,
setting $\xi = \xi(X)$ and $Y = \xi(X^5)$,
$$\xi^5 - c_1(Y)\xi^4 - c_2(Y)\xi^3 - c_3(Y)\xi^2 - c_4(Y)\xi - c_5(Y) = 0.$$ -/
theorem tangXi_modular_eq (R : Type*) [CommRing R] :
    let ξ := tangXi R
    let Y := expand 5 (NeZero.ne 5) (tangXi R)
    ξ ^ 5 -
      (205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 4 -
      (215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 3 -
      (85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5) * ξ ^ 2 -
      (15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5) * ξ -
      (Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5) = 0 := by
  suffices hint :
      let ξ := tangXi ℤ
      let Y := expand 5 (NeZero.ne 5) (tangXi ℤ)
      ξ ^ 5 -
        (205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 4 -
        (215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5) * ξ ^ 3 -
        (85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5) * ξ ^ 2 -
        (15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5) * ξ -
        (Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5) = 0 by
    have h := congrArg (map (Int.castRingHom R)) hint
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, map_expand,
      map_tangXi ℤ (Int.castRingHom R)] at h
    exact h
  apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, map_expand,
    map_tangXi ℤ (Int.castRingHom ℚ)]
  let K := CyclotomicField 5 ℚ
  have : IsCyclotomicExtension {5} ℚ K := CyclotomicField.isCyclotomicExtension 5 ℚ
  let ζ : K := IsCyclotomicExtension.zeta 5 ℚ K
  have hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ K
  let φ : ℚ →+* K := algebraMap ℚ K
  apply PowerSeries.map_injective φ (RingHom.injective φ)
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, map_expand,
    map_tangXi ℚ φ]
  have hζ5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0 := by
    intro m hm
    have hzm : IsPrimitiveRoot (ζ ^ m) 5 :=
      hζ.pow_of_coprime m ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hm).symm
    have hsum := hzm.geom_sum_eq_zero (by decide : 1 < 5)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hsum
    simp only [← pow_mul, pow_zero] at hsum
    linear_combination hsum
  exact tangXi_modular_eq_of_primitive_fifth hζ5 hprim

/-- **General fifth-order linear recurrence for `dissect 5 r (f * tangXi R ^ i)`**: over any
commutative ring `R`, for any residue `r < 5`, any power series `f : R⟦X⟧`, and any `i ≥ 5`,
$$\mathrm{dissect}\; 5\; r\; (f \cdot \xi(X)^i) =
  \sum_{k=1}^5 c_k(\xi(X))\, \mathrm{dissect}\; 5\; r\; (f \cdot \xi(X)^{i - k}).$$ -/
theorem dissect_five_mul_tangXi_pow_rec {R : Type*} [CommRing R] {r : ℕ} (hr : r < 5)
    (f : R⟦X⟧) {i : ℕ} (hi : 5 ≤ i) :
    let ξ := tangXi R
    let A := 205 * ξ + 4300 * ξ ^ 2 + 34000 * ξ ^ 3 + 120000 * ξ ^ 4 + 160000 * ξ ^ 5
    let B := 215 * ξ + 4475 * ξ ^ 2 + 35000 * ξ ^ 3 + 122000 * ξ ^ 4 + 160000 * ξ ^ 5
    let C := 85 * ξ + 1750 * ξ ^ 2 + 13525 * ξ ^ 3 + 46500 * ξ ^ 4 + 60000 * ξ ^ 5
    let D := 15 * ξ + 305 * ξ ^ 2 + 2325 * ξ ^ 3 + 7875 * ξ ^ 4 + 10000 * ξ ^ 5
    let E := ξ + 20 * ξ ^ 2 + 150 * ξ ^ 3 + 500 * ξ ^ 4 + 625 * ξ ^ 5
    dissect 5 r (f * ξ ^ i) =
      A * dissect 5 r (f * ξ ^ (i - 1)) +
      B * dissect 5 r (f * ξ ^ (i - 2)) +
      C * dissect 5 r (f * ξ ^ (i - 3)) +
      D * dissect 5 r (f * ξ ^ (i - 4)) +
      E * dissect 5 r (f * ξ ^ (i - 5)) := by
  dsimp only
  set ξ := tangXi R
  set Y := expand 5 (NeZero.ne 5) ξ
  set c1Y := 205 * Y + 4300 * Y ^ 2 + 34000 * Y ^ 3 + 120000 * Y ^ 4 + 160000 * Y ^ 5
  set c2Y := 215 * Y + 4475 * Y ^ 2 + 35000 * Y ^ 3 + 122000 * Y ^ 4 + 160000 * Y ^ 5
  set c3Y := 85 * Y + 1750 * Y ^ 2 + 13525 * Y ^ 3 + 46500 * Y ^ 4 + 60000 * Y ^ 5
  set c4Y := 15 * Y + 305 * Y ^ 2 + 2325 * Y ^ 3 + 7875 * Y ^ 4 + 10000 * Y ^ 5
  set c5Y := Y + 20 * Y ^ 2 + 150 * Y ^ 3 + 500 * Y ^ 4 + 625 * Y ^ 5
  have hmod := tangXi_modular_eq R
  change ξ ^ 5 - c1Y * ξ ^ 4 - c2Y * ξ ^ 3 - c3Y * ξ ^ 2 - c4Y * ξ - c5Y = 0 at hmod
  have hxi5 : ξ ^ 5 = c1Y * ξ ^ 4 + c2Y * ξ ^ 3 + c3Y * ξ ^ 2 + c4Y * ξ + c5Y := by
    linear_combination hmod
  have hsplit : f * ξ ^ i =
      expand 5 (NeZero.ne 5)
        (205 * ξ + 4300 * ξ ^ 2 + 34000 * ξ ^ 3 + 120000 * ξ ^ 4 + 160000 * ξ ^ 5) *
        (f * ξ ^ (i - 1)) +
      expand 5 (NeZero.ne 5)
        (215 * ξ + 4475 * ξ ^ 2 + 35000 * ξ ^ 3 + 122000 * ξ ^ 4 + 160000 * ξ ^ 5) *
        (f * ξ ^ (i - 2)) +
      expand 5 (NeZero.ne 5)
        (85 * ξ + 1750 * ξ ^ 2 + 13525 * ξ ^ 3 + 46500 * ξ ^ 4 + 60000 * ξ ^ 5) *
        (f * ξ ^ (i - 3)) +
      expand 5 (NeZero.ne 5)
        (15 * ξ + 305 * ξ ^ 2 + 2325 * ξ ^ 3 + 7875 * ξ ^ 4 + 10000 * ξ ^ 5) *
        (f * ξ ^ (i - 4)) +
      expand 5 (NeZero.ne 5)
        (ξ + 20 * ξ ^ 2 + 150 * ξ ^ 3 + 500 * ξ ^ 4 + 625 * ξ ^ 5) *
        (f * ξ ^ (i - 5)) := by
    have he1 : i = (i - 5) + 5 := by omega
    have he2 : i - 1 = (i - 5) + 4 := by omega
    have he3 : i - 2 = (i - 5) + 3 := by omega
    have he4 : i - 3 = (i - 5) + 2 := by omega
    have he5' : i - 4 = (i - 5) + 1 := by omega
    have hexp_c :
        expand 5 (NeZero.ne 5)
          (205 * ξ + 4300 * ξ ^ 2 + 34000 * ξ ^ 3 + 120000 * ξ ^ 4 + 160000 * ξ ^ 5) = c1Y ∧
        expand 5 (NeZero.ne 5)
          (215 * ξ + 4475 * ξ ^ 2 + 35000 * ξ ^ 3 + 122000 * ξ ^ 4 + 160000 * ξ ^ 5) = c2Y ∧
        expand 5 (NeZero.ne 5)
          (85 * ξ + 1750 * ξ ^ 2 + 13525 * ξ ^ 3 + 46500 * ξ ^ 4 + 60000 * ξ ^ 5) = c3Y ∧
        expand 5 (NeZero.ne 5)
          (15 * ξ + 305 * ξ ^ 2 + 2325 * ξ ^ 3 + 7875 * ξ ^ 4 + 10000 * ξ ^ 5) = c4Y ∧
        expand 5 (NeZero.ne 5)
          (ξ + 20 * ξ ^ 2 + 150 * ξ ^ 3 + 500 * ξ ^ 4 + 625 * ξ ^ 5) = c5Y := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        · simp only [map_add, map_mul, map_pow, map_ofNat]; rfl
    rcases hexp_c with ⟨hc1, hc2, hc3, hc4, hc5⟩
    rw [hc1, hc2, hc3, hc4, hc5, he2, he3, he4, he5']
    conv_lhs => rw [he1]
    simp only [pow_add, pow_one, hxi5]
    ring
  rw [hsplit, dissect_add, dissect_add, dissect_add, dissect_add,
    dissect_expand_mul _ hr, dissect_expand_mul _ hr, dissect_expand_mul _ hr,
    dissect_expand_mul _ hr, dissect_expand_mul _ hr]

/-- **Chern–Hirschhorn $U$-operator recurrence `\eqref{Rec-CH}`**: over any commutative ring `R`,
for any `f : R⟦X⟧` and `i ≥ 5`, setting $U = \mathrm{dissect}\; 5\; 0$,
$$U(f \cdot \xi(X)^i) = \sum_{k=1}^5 c_k(\xi(X))\, U(f \cdot \xi(X)^{i - k}).$$ -/
theorem dissect_five_zero_mul_tangXi_pow_rec {R : Type*} [CommRing R] (f : R⟦X⟧)
    {i : ℕ} (hi : 5 ≤ i) :
    let ξ := tangXi R
    dissect 5 0 (f * ξ ^ i) =
      (205 * ξ + 4300 * ξ ^ 2 + 34000 * ξ ^ 3 + 120000 * ξ ^ 4 + 160000 * ξ ^ 5) *
        dissect 5 0 (f * ξ ^ (i - 1)) +
      (215 * ξ + 4475 * ξ ^ 2 + 35000 * ξ ^ 3 + 122000 * ξ ^ 4 + 160000 * ξ ^ 5) *
        dissect 5 0 (f * ξ ^ (i - 2)) +
      (85 * ξ + 1750 * ξ ^ 2 + 13525 * ξ ^ 3 + 46500 * ξ ^ 4 + 60000 * ξ ^ 5) *
        dissect 5 0 (f * ξ ^ (i - 3)) +
      (15 * ξ + 305 * ξ ^ 2 + 2325 * ξ ^ 3 + 7875 * ξ ^ 4 + 10000 * ξ ^ 5) *
        dissect 5 0 (f * ξ ^ (i - 4)) +
      (ξ + 20 * ξ ^ 2 + 150 * ξ ^ 3 + 500 * ξ ^ 4 + 625 * ξ ^ 5) *
        dissect 5 0 (f * ξ ^ (i - 5)) :=
  dissect_five_mul_tangXi_pow_rec (by decide) f hi

/-- **Linear recurrence for `dissect 5 2 (f * tangXi R ^ i)`** (`\eqref{Rec-CH-app}`): over any
commutative ring `R`, for any power series `f : R⟦X⟧` and any `i ≥ 5`,
$$\mathrm{dissect}\; 5\; 2\; (f \cdot \xi(X)^i) =
  \sum_{k=1}^5 c_k(\xi(X))\, \mathrm{dissect}\; 5\; 2\; (f \cdot \xi(X)^{i - k}).$$ -/
theorem dissect_five_two_mul_tangXi_pow_rec {R : Type*} [CommRing R] (f : R⟦X⟧)
    {i : ℕ} (hi : 5 ≤ i) :
    let ξ := tangXi R
    dissect 5 2 (f * ξ ^ i) =
      (205 * ξ + 4300 * ξ ^ 2 + 34000 * ξ ^ 3 + 120000 * ξ ^ 4 + 160000 * ξ ^ 5) *
        dissect 5 2 (f * ξ ^ (i - 1)) +
      (215 * ξ + 4475 * ξ ^ 2 + 35000 * ξ ^ 3 + 122000 * ξ ^ 4 + 160000 * ξ ^ 5) *
        dissect 5 2 (f * ξ ^ (i - 2)) +
      (85 * ξ + 1750 * ξ ^ 2 + 13525 * ξ ^ 3 + 46500 * ξ ^ 4 + 60000 * ξ ^ 5) *
        dissect 5 2 (f * ξ ^ (i - 3)) +
      (15 * ξ + 305 * ξ ^ 2 + 2325 * ξ ^ 3 + 7875 * ξ ^ 4 + 10000 * ξ ^ 5) *
        dissect 5 2 (f * ξ ^ (i - 4)) +
      (ξ + 20 * ξ ^ 2 + 150 * ξ ^ 3 + 500 * ξ ^ 4 + 625 * ξ ^ 5) *
        dissect 5 2 (f * ξ ^ (i - 5)) :=
  dissect_five_mul_tangXi_pow_rec (by decide) f hi

end ChernHirschhornModularEquation

end Papers.arxiv_2201_01642
