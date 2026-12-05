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

public import Papers.arxiv_2201_01642.ModularRelations

/-!
# Rogers–Ramanujan $R(X)$–$R(X^2)$ Identity and Berndt's First Level-$5$ Theta Identity

This module establishes the first two modular building blocks connecting the Rogers–Ramanujan
continued fractions $R(X)$, $R(X^2)$ and Ramanujan's theta series $\psi(X)$:

1. **Rogers–Ramanujan $R(X)$–$R(X^2)$ identity** (`rogersRamanujan_two_sub_sq`):
   $$R(X^2) - R(X)^2 = X R(X) R(X^2)^2 \left(R(X^2) + R(X)^2\right),$$
   derived from the $5$-dissection of Ramanujan's theta series $\psi(X)$.
2. **Berndt's first quadratic theta identity of level $5$**
   (`ramanujanPsi_sq_sub_X_mul_expand_five`):
   $$\psi(X)^2 - X \psi(X^5)^2 = \frac{E(X^2) E(X^5)^3}{E(X) E(X^{10})}.$$

For Berndt's second quadratic theta identity and the $\eta$-quotient formulas for $1 + 4\xi$ and
$1 + 5\xi$, see `BerndtThetaIdentities`; for the bivariate polynomial dissection engine and
rational parametrization of $\xi$, see `ModularPolynomials` and `ModularEquationCH`.

## Main declarations

* `map_pentagonalSeries_gen`, `map_ringInverse_gen`: ring-homomorphism transport for
  `pentagonalSeries` and `Ring.inverse` on units in `R⟦X⟧`.
* `rogersRamanujan_two_sub_sq`: $R(X^2) - R(X)^2 = X R(X) R(X^2)^2 (R(X^2) + R(X)^2)$.
* `coeff_tsum_int_mul_tsum_int`: general Cauchy-product coefficient formula for sparse
  integer theta-type `tsum` series.
* `ramanujanPsi_sq_sub_X_mul_expand_five`:
  $\psi(X)^2 - X\psi(X^5)^2 = E(X^2) E(X^5)^3 / (E(X) E(X^{10}))$.

## Source correspondence

Supports the level-$5$ and level-$10$ modular equation prerequisites cited in Section 2 of
Dazhao Tang, *A conjecture of Baruah and Begum on the smallest parts function of restricted
overpartitions*, `arXiv:2201.01642v1` (`\eqref{Mod-eq-CH}`, lines 243–260).

## Formalization Notes

None in the scope of this module (`\eqref{Mod-eq-CH}` itself is proved and its printed typo is
documented in `ModularEquationCH` and `Errata`).
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Five-Dissection of $\psi(X)$ and the $R(X)$–$R(X^2)$ Identity -/

section RogersRamanujanTwo

lemma map_pentagonalSeries_gen {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · rcases hn with ⟨k, rfl⟩
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]; simp
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

lemma map_ringInverse_gen {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {u : R⟦X⟧} (hu : IsUnit u) :
    map φ (Ring.inverse u) = Ring.inverse (map φ u) := by
  have h1 : map φ u * map φ (Ring.inverse u) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  exact ((map φ).isUnit_map hu).mul_left_cancel (h1.trans (Ring.mul_inverse_cancel _
    ((map φ).isUnit_map hu)).symm)

private lemma tri_mod_five (k : ℕ) :
    (k * (k + 1) / 2) % 5 =
      if k % 5 = 0 ∨ k % 5 = 4 then 0
      else if k % 5 = 1 ∨ k % 5 = 3 then 1 else 3 := by
  have h2 : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  obtain ⟨q, r, hdiv, hr5⟩ : ∃ q r : ℕ, k = 5 * q + r ∧ r < 5 := ⟨k / 5, k % 5, by omega, by omega⟩
  have heven : 2 * ((5 * q ^ 2 + 2 * q * r + q) / 2) = 5 * q ^ 2 + 2 * q * r + q :=
    Nat.mul_div_cancel' (by
      rcases Nat.even_or_odd q with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨10 * t ^ 2 + 2 * t * r + t, by ring⟩
      · exact ⟨10 * t ^ 2 + 11 * t + 2 * t * r + r + 3, by ring⟩)
  have hring : (5 * q + r) * (5 * q + r + 1) =
      10 * ((5 * q ^ 2 + 2 * q * r + q) / 2) + r * (r + 1) := by
    calc (5 * q + r) * (5 * q + r + 1)
        = 5 * (5 * q ^ 2 + 2 * q * r + q) + r * (r + 1) := by ring
      _ = 5 * (2 * ((5 * q ^ 2 + 2 * q * r + q) / 2)) + r * (r + 1) := by rw [heven]
      _ = 10 * ((5 * q ^ 2 + 2 * q * r + q) / 2) + r * (r + 1) := by ring
  rw [hdiv, hring] at h2 ⊢
  set M := (5 * q ^ 2 + 2 * q * r + q) / 2
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

private lemma dissect_five_two_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 5 2 (ramanujanPsi R) = 0 := by
  ext d; rw [coeff_dissect, map_zero, coeff_ramanujanPsi_eq_zero R]
  intro k hk
  have htri := tri_mod_five k
  have hk5 : k % 5 < 5 := Nat.mod_lt k (by decide)
  rcases (show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with
    hm | hm | hm | hm | hm <;> simp [hm] at htri <;> omega

private lemma dissect_five_four_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 5 4 (ramanujanPsi R) = 0 := by
  ext d; rw [coeff_dissect, map_zero, coeff_ramanujanPsi_eq_zero R]
  intro k hk
  have htri := tri_mod_five k
  have hk5 : k % 5 < 5 := Nat.mod_lt k (by decide)
  rcases (show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with
    hm | hm | hm | hm | hm <;> simp [hm] at htri <;> omega

private lemma dissect_five_three_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 5 3 (ramanujanPsi R) = expand 5 (NeZero.ne 5) (ramanujanPsi R) := by
  ext d; rw [coeff_dissect]
  have hfrom : ∀ k : ℕ, k * (k + 1) / 2 = 5 * d + 3 → ∃ m : ℕ, 5 * (m * (m + 1) / 2) = d := by
    intro k hk
    have h2k : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have htri := tri_mod_five k
    have hk5 : k % 5 < 5 := Nat.mod_lt k (by decide)
    have hk2 : k % 5 = 2 := by
      rcases (show k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 by omega) with
        hm | hm | hm | hm | hm <;> simp [hm] at htri <;> omega
    refine ⟨k / 5, ?_⟩
    have h2m : 2 * ((k / 5) * (k / 5 + 1) / 2) = (k / 5) * (k / 5 + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k / 5)))
    have hrel : k = 5 * (k / 5) + 2 := by omega
    rw [hk, hrel] at h2k
    have hquad : (5 * (k / 5) + 2) * (5 * (k / 5) + 2 + 1) =
        25 * ((k / 5) * (k / 5 + 1)) + 6 := by ring
    linarith
  by_cases h5 : 5 ∣ d
  · rcases h5 with ⟨j, rfl⟩
    rw [coeff_expand_mul]
    by_cases hj : ∃ m : ℕ, m * (m + 1) / 2 = j
    · rcases hj with ⟨m, rfl⟩
      have htri : (5 * m + 2) * (5 * m + 3) / 2 = 5 * (5 * (m * (m + 1) / 2)) + 3 := by
        have h2a : 2 * ((5 * m + 2) * (5 * m + 3) / 2) = (5 * m + 2) * (5 * m + 3) :=
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (5 * m + 2)))
        have h2b : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
          Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
        have hquad : (5 * m + 2) * (5 * m + 3) = 25 * (m * (m + 1)) + 6 := by ring
        linarith
      rw [show 5 * m + 2 + 1 = 5 * m + 3 from rfl] at htri
      rw [← htri, coeff_ramanujanPsi_tri, coeff_ramanujanPsi_tri]
    · rw [coeff_ramanujanPsi_eq_zero R (fun m hm ↦ hj ⟨m, hm⟩),
        coeff_ramanujanPsi_eq_zero R (fun k hk ↦ by
          rcases hfrom k hk with ⟨m, hm⟩; exact hj ⟨m, by omega⟩)]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5, coeff_ramanujanPsi_eq_zero R]
    intro k hk; rcases hfrom k hk with ⟨m, hm⟩; exact h5 ⟨m * (m + 1) / 2, hm.symm⟩

private lemma ramanujanPsi_five_dissection (R : Type*) [CommRing R] :
    ramanujanPsi R =
      expand 5 (NeZero.ne 5) (dissect 5 0 (ramanujanPsi R)) +
        X * expand 5 (NeZero.ne 5) (dissect 5 1 (ramanujanPsi R)) +
        X ^ 3 * expand 25 (NeZero.ne 25) (ramanujanPsi R) := by
  have hsum := eq_sum_expand_dissect (NeZero.ne 5) (ramanujanPsi R)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hsum
  rw [dissect_five_two_ramanujanPsi, dissect_five_four_ramanujanPsi,
    dissect_five_three_ramanujanPsi] at hsum
  have hexp25 : expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) (ramanujanPsi R)) =
      expand 25 (NeZero.ne 25) (ramanujanPsi R) := by
    ext d; by_cases h5d : 5 ∣ d
    · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
      by_cases h5q : 5 ∣ q
      · obtain ⟨r, rfl⟩ := h5q
        rw [show 5 * (5 * r) = 25 * r by ring, coeff_expand_mul, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
          coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
        coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5d ⟨5 * r, by omega⟩]
  rw [hexp25] at hsum
  simpa only [pow_zero, one_mul, pow_one, map_zero, mul_zero, add_zero, zero_add, add_assoc] using
    hsum

private lemma isUnit_ramanujanPsi (R : Type*) [CommRing R] : IsUnit (ramanujanPsi R) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
  simp [coeff_ramanujanPsi_tri R 0]

private lemma dissect_five_X_pow_mul_expand {R : Type*} [CommRing R] (r k : ℕ) (hr : r < 5)
    (hk : k < 5) (g : R⟦X⟧) :
    dissect 5 r (X ^ k * expand 5 (NeZero.ne 5) g) = if r = k then g else 0 := by
  ext d; rw [coeff_dissect, coeff_X_pow_mul']
  by_cases hle : k ≤ 5 * d + r
  · rw [ite_eq_left hle]
    by_cases hdvd : 5 ∣ 5 * d + r - k
    · obtain ⟨q, hq⟩ := hdvd
      have hrk : r = k := by omega
      have hqd : q = d := by omega
      subst hrk; subst hqd
      rw [hq, coeff_expand_mul]
      simp
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ hdvd,
        ite_eq_right (by have := hr; omega), map_zero]
  · rw [ite_eq_right hle, ite_eq_right (by have := hr; omega), map_zero]

private lemma dissect_five_X_pow_five_add_mul_expand {R : Type*} [CommRing R] (r k : ℕ)
    (hr : r < 5) (hk : k < 5) (g : R⟦X⟧) :
    dissect 5 r (X ^ (5 + k) * expand 5 (NeZero.ne 5) g) = if r = k then X * g else 0 := by
  have h1 : (X : R⟦X⟧) ^ (5 + k) * expand 5 (NeZero.ne 5) g =
      X ^ k * expand 5 (NeZero.ne 5) (X * g) := by
    rw [pow_add, map_mul, expand_X]; ring
  rw [h1, dissect_five_X_pow_mul_expand r k hr hk (X * g)]

private lemma rogersRamanujan_two_sub_sq_int :
    expand 2 (NeZero.ne 2) (rogersRamanujan ℤ) - rogersRamanujan ℤ ^ 2 =
      X * rogersRamanujan ℤ * expand 2 (NeZero.ne 2) (rogersRamanujan ℤ) ^ 2 *
        (expand 2 (NeZero.ne 2) (rogersRamanujan ℤ) + rogersRamanujan ℤ ^ 2) := by
  generalize hU_def : rogersRamanujanFive ℤ = U
  generalize hUi_def : Ring.inverse U = Ui
  generalize hV_def : expand 10 (NeZero.ne 10) (rogersRamanujan ℤ) = V
  generalize hVi_def : Ring.inverse V = Vi
  generalize hE1_def : pentagonalSeries ℤ = E1
  generalize hE25_def : expand 25 (NeZero.ne 25) E1 = E25
  generalize hE50_def : expand 50 (NeZero.ne 50) E1 = E50
  generalize hψ0_def : dissect 5 0 (ramanujanPsi ℤ) = ψ0
  generalize hψ1_def : dissect 5 1 (ramanujanPsi ℤ) = ψ1
  generalize hψ5_def : expand 5 (NeZero.ne 5) (ramanujanPsi ℤ) = ψ5
  generalize hψ25_def : expand 25 (NeZero.ne 25) (ramanujanPsi ℤ) = ψ25
  have huU_is : IsUnit U := hU_def ▸ isUnit_rogersRamanujanFive ℤ
  have huV_is : IsUnit V :=
    hV_def ▸ (expand 10 (NeZero.ne 10)).isUnit_map (isUnit_rogersRamanujan ℤ)
  have huU : U * Ui = 1 := hUi_def ▸ Ring.mul_inverse_cancel _ huU_is
  have huV : V * Vi = 1 := hVi_def ▸ Ring.mul_inverse_cancel _ huV_is
  have hE25ψ25 : E25 * ψ25 = E50 ^ 2 := by
    rw [← hE25_def, ← hψ25_def, ← hE50_def, ← hE1_def]
    have h25 := congrArg (expand 25 (NeZero.ne 25)) (pentagonalSeries_mul_ramanujanPsi (R := ℤ))
    have hexp50 : expand 25 (NeZero.ne 25) (expand 2 (NeZero.ne 2) (pentagonalSeries ℤ)) =
        expand 50 (NeZero.ne 50) (pentagonalSeries ℤ) := by
      ext d; by_cases h25d : 25 ∣ d
      · obtain ⟨q, rfl⟩ := h25d; rw [coeff_expand_mul]
        by_cases h2q : 2 ∣ q
        · obtain ⟨r, rfl⟩ := h2q
          rw [show 25 * (2 * r) = 50 * r by ring, coeff_expand_mul, coeff_expand_mul]
        · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2q,
            coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h2q ⟨r, by omega⟩]
      · rw [coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ h25d,
          coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h25d ⟨2 * r, by omega⟩]
    rw [map_mul, map_pow, hexp50] at h25; exact h25
  have hmain : (Ui - X - X ^ 2 * U) *
      (expand 5 (NeZero.ne 5) ψ0 + X * expand 5 (NeZero.ne 5) ψ1 + X ^ 3 * ψ25) =
      ψ25 * (Vi - X ^ 2 - X ^ 4 * V) ^ 2 := by
    refine (hE25_def ▸ hE1_def ▸ isUnit_expand_pentagonalSeries ℤ (NeZero.ne 25)).mul_left_cancel ?_
    calc E25 * ((Ui - X - X ^ 2 * U) *
          (expand 5 (NeZero.ne 5) ψ0 + X * expand 5 (NeZero.ne 5) ψ1 + X ^ 3 * ψ25))
        = (E25 * (Ui - X - X ^ 2 * U)) *
            (expand 5 (NeZero.ne 5) ψ0 + X * expand 5 (NeZero.ne 5) ψ1 + X ^ 3 * ψ25) := by ring
      _ = E1 * ramanujanPsi ℤ := by
          rw [← hE25_def, ← hUi_def, ← hU_def, ← hE1_def, ← hψ0_def, ← hψ1_def, ← hψ25_def,
            ← pentagonalSeries_eq_expand_twentyFive_mul ℤ, ← ramanujanPsi_five_dissection ℤ]
      _ = expand 2 (NeZero.ne 2) E1 ^ 2 := hE1_def ▸ pentagonalSeries_mul_ramanujanPsi
      _ = (E50 * (Vi - X ^ 2 - X ^ 4 * V)) ^ 2 := by
          rw [← hE50_def, ← hE1_def, ← hVi_def, ← hV_def,
            expand_two_pentagonalSeries_eq_expand_fifty_mul ℤ]
      _ = E50 ^ 2 * (Vi - X ^ 2 - X ^ 4 * V) ^ 2 := by ring
      _ = E25 * (ψ25 * (Vi - X ^ 2 - X ^ 4 * V) ^ 2) := by rw [← hE25ψ25]; ring
  have hexp5_ψ5 : expand 5 (NeZero.ne 5) ψ5 = ψ25 := by
    rw [← hψ5_def, ← hψ25_def]
    ext d; by_cases h5d : 5 ∣ d
    · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
      by_cases h5q : 5 ∣ q
      · obtain ⟨r, rfl⟩ := h5q
        rw [show 5 * (5 * r) = 25 * r by ring, coeff_expand_mul, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
          coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
        coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5d ⟨5 * r, by omega⟩]
  generalize hu_def : rogersRamanujan ℤ = u
  generalize hui_def : Ring.inverse u = ui
  generalize hv_def : expand 2 (NeZero.ne 2) u = v
  generalize hvi_def : Ring.inverse v = vi
  have hu_is : IsUnit u := hu_def ▸ isUnit_rogersRamanujan ℤ
  have hv_is : IsUnit v := hv_def ▸ (expand 2 (NeZero.ne 2)).isUnit_map hu_is
  have hU_exp : U = expand 5 (NeZero.ne 5) u := by rw [← hU_def, ← hu_def]; rfl
  have hUi_exp : Ui = expand 5 (NeZero.ne 5) ui := by
    have h1 := congrArg (expand 5 (NeZero.ne 5)) (hui_def ▸ Ring.mul_inverse_cancel _ hu_is)
    rw [map_mul, map_one, ← hU_exp] at h1
    exact huU_is.mul_left_cancel (huU.trans h1.symm)
  have hV_exp : V = expand 5 (NeZero.ne 5) v := by
    rw [← hV_def, ← hv_def, ← hu_def]
    ext d; by_cases h5d : 5 ∣ d
    · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
      by_cases h2q : 2 ∣ q
      · obtain ⟨r, rfl⟩ := h2q
        rw [show 5 * (2 * r) = 10 * r by ring, coeff_expand_mul, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2q,
          coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h2q ⟨r, by omega⟩]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
        coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h5d ⟨2 * r, by omega⟩]
  have hVi_exp : Vi = expand 5 (NeZero.ne 5) vi := by
    have h1 := congrArg (expand 5 (NeZero.ne 5)) (hvi_def ▸ Ring.mul_inverse_cancel _ hv_is)
    rw [map_mul, map_one, ← hV_exp] at h1
    exact huV_is.mul_left_cancel (huV.trans h1.symm)
  have h_expand_lhs : (Ui - X - X ^ 2 * U) *
      (expand 5 (NeZero.ne 5) ψ0 + X * expand 5 (NeZero.ne 5) ψ1 + X ^ 3 * ψ25) =
      expand 5 (NeZero.ne 5) (ui * ψ0) +
      X ^ 1 * expand 5 (NeZero.ne 5) (ui * ψ1 - ψ0) +
      X ^ 2 * expand 5 (NeZero.ne 5) (-u * ψ0 - ψ1) +
      X ^ 3 * expand 5 (NeZero.ne 5) (ui * ψ5 - u * ψ1) +
      X ^ 4 * expand 5 (NeZero.ne 5) (-ψ5) +
      X ^ (5 + 0) * expand 5 (NeZero.ne 5) (-u * ψ5) := by
    have e1 : expand 5 (NeZero.ne 5) (ui * ψ0) = Ui * expand 5 (NeZero.ne 5) ψ0 := by
      rw [hUi_exp, map_mul]
    have e2 : expand 5 (NeZero.ne 5) (ui * ψ1 - ψ0) =
        Ui * expand 5 (NeZero.ne 5) ψ1 - expand 5 (NeZero.ne 5) ψ0 := by
      rw [map_sub, hUi_exp, map_mul]
    have e3 : expand 5 (NeZero.ne 5) (-u * ψ0 - ψ1) =
        -U * expand 5 (NeZero.ne 5) ψ0 - expand 5 (NeZero.ne 5) ψ1 := by
      rw [map_sub, map_mul, map_neg, hU_exp]
    have e4 : expand 5 (NeZero.ne 5) (ui * ψ5 - u * ψ1) =
        Ui * ψ25 - U * expand 5 (NeZero.ne 5) ψ1 := by
      rw [map_sub, map_mul, map_mul, hUi_exp, hU_exp, hexp5_ψ5]
    have e5 : expand 5 (NeZero.ne 5) (-ψ5) = -ψ25 := by
      rw [map_neg, hexp5_ψ5]
    have e6 : expand 5 (NeZero.ne 5) (-u * ψ5) = -U * ψ25 := by
      rw [map_mul, map_neg, hU_exp, hexp5_ψ5]
    rw [e1, e2, e3, e4, e5, e6]
    ring
  have h_expand_rhs : ψ25 * (Vi - X ^ 2 - X ^ 4 * V) ^ 2 =
      expand 5 (NeZero.ne 5) (ψ5 * vi ^ 2) +
      X ^ 2 * expand 5 (NeZero.ne 5) (-2 * ψ5 * vi) +
      X ^ 4 * expand 5 (NeZero.ne 5) (ψ5 - 2 * ψ5 * vi * v) +
      X ^ (5 + 1) * expand 5 (NeZero.ne 5) (2 * ψ5 * v) +
      X ^ (5 + 3) * expand 5 (NeZero.ne 5) (ψ5 * v ^ 2) := by
    have e1 : expand 5 (NeZero.ne 5) (ψ5 * vi ^ 2) = ψ25 * Vi ^ 2 := by
      rw [map_mul, map_pow, hexp5_ψ5, hVi_exp]
    have e4 : expand 5 (NeZero.ne 5) (2 * ψ5 * v) = 2 * ψ25 * V := by
      rw [map_mul, map_mul, map_ofNat, hexp5_ψ5, hV_exp]
    have e5 : expand 5 (NeZero.ne 5) (ψ5 * v ^ 2) = ψ25 * V ^ 2 := by
      rw [map_mul, map_pow, hexp5_ψ5, hV_exp]
    rw [e1, e4, e5]
    generalize hV' : V = xV, hVi' : Vi = xVi, hψ25' : ψ25 = xψ25
    calc xψ25 * (xVi - X ^ 2 - X ^ 4 * xV) ^ 2
        = xψ25 * xVi ^ 2 +
          X ^ 2 * (-2 * xψ25 * xVi) +
          X ^ 4 * (xψ25 - 2 * xψ25 * xVi * xV) +
          X ^ (5 + 1) * (2 * xψ25 * xV) +
          X ^ (5 + 3) * (xψ25 * xV ^ 2) := by ring
      _ = xψ25 * xVi ^ 2 +
          X ^ 2 * expand 5 (NeZero.ne 5) (-2 * ψ5 * vi) +
          X ^ 4 * expand 5 (NeZero.ne 5) (ψ5 - 2 * ψ5 * vi * v) +
          X ^ (5 + 1) * (2 * xψ25 * xV) +
          X ^ (5 + 3) * (xψ25 * xV ^ 2) := by
          rw [← hV', ← hVi', ← hψ25']
          have e2 : expand 5 (NeZero.ne 5) (-2 * ψ5 * vi) = -2 * ψ25 * Vi := by
            rw [map_mul, map_mul, map_neg, map_ofNat, hexp5_ψ5, hVi_exp]
          have e3 : expand 5 (NeZero.ne 5) (ψ5 - 2 * ψ5 * vi * v) = ψ25 - 2 * ψ25 * Vi * V := by
            rw [map_sub, map_mul, map_mul, map_mul, map_ofNat, hexp5_ψ5, hVi_exp, hV_exp]
          rw [e2, e3]
  have d5_exp : ∀ (r : ℕ), r ≠ 0 → r < 5 → ∀ g : ℤ⟦X⟧,
      dissect 5 r (expand 5 (NeZero.ne 5) g) = 0 := fun r hr0 hr5 g ↦ by
    have h := dissect_five_X_pow_mul_expand r 0 hr5 (by decide) g
    simpa [hr0] using h
  rw [h_expand_lhs, h_expand_rhs] at hmain
  have h3 := congrArg (dissect 5 3) hmain
  simp only [dissect_add, d5_exp 3 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 3 1 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 3 2 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 3 3 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 3 4 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 3 0 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 3 1 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 3 3 (by decide) (by decide)] at h3
  norm_num at h3
  have h1 := congrArg (dissect 5 1) hmain
  simp only [dissect_add, d5_exp 1 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 1 1 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 1 2 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 1 3 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 1 4 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 1 0 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 1 1 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 1 3 (by decide) (by decide)] at h1
  norm_num at h1
  have h2 := congrArg (dissect 5 2) hmain
  simp only [dissect_add, d5_exp 2 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 2 1 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 2 2 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 2 3 (by decide) (by decide),
    dissect_five_X_pow_mul_expand 2 4 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 2 0 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 2 1 (by decide) (by decide),
    dissect_five_X_pow_five_add_mul_expand 2 3 (by decide) (by decide)] at h2
  norm_num at h2
  have hu_u : u * ui = 1 := hui_def ▸ Ring.mul_inverse_cancel _ hu_is
  have hu_v : v * vi = 1 := hvi_def ▸ Ring.mul_inverse_cancel _ hv_is
  have hψ1_eq : ψ1 = (ui ^ 2 - X * ui * v ^ 2) * ψ5 := by
    have h3' : ui * (ui * ψ5 - u * ψ1) = ui * (X * (ψ5 * v ^ 2)) := congrArg (ui * ·) h3
    linear_combination -h3' - ψ1 * hu_u
  have hψ0_eq : ψ0 = (ui ^ 3 - X * ui ^ 2 * v ^ 2 - 2 * X * v) * ψ5 := by
    rw [hψ1_eq] at h1
    linear_combination -h1
  rw [hψ0_eq, hψ1_eq] at h2
  have hψ5_unit : IsUnit ψ5 :=
    hψ5_def ▸ (expand 5 (NeZero.ne 5)).isUnit_map (isUnit_ramanujanPsi ℤ)
  have h2_cancel : -u * (ui ^ 3 - X * ui ^ 2 * v ^ 2 - 2 * X * v) -
      (ui ^ 2 - X * ui * v ^ 2) = -2 * vi := by
    refine hψ5_unit.mul_right_cancel ?_
    calc (-u * (ui ^ 3 - X * ui ^ 2 * v ^ 2 - 2 * X * v) - (ui ^ 2 - X * ui * v ^ 2)) * ψ5
        = -u * ((ui ^ 3 - X * ui ^ 2 * v ^ 2 - 2 * X * v) * ψ5) -
            (ui ^ 2 - X * ui * v ^ 2) * ψ5 := by ring
      _ = -2 * ψ5 * vi := by linear_combination h2
      _ = (-2 * vi) * ψ5 := by ring
  have htwo_eq : (2 : ℤ⟦X⟧) * (v - u ^ 2) =
      (2 : ℤ⟦X⟧) * (X * u * v ^ 2 * (v + u ^ 2)) := by
    have hmul := congrArg (u ^ 2 * v * ·) h2_cancel
    linear_combination -hmul - v * (u ^ 2 * ui ^ 2 + 2 * u * ui + 2) * hu_u +
      X * v ^ 3 * (u ^ 2 * ui + 2 * u) * hu_u + (2 * u ^ 2) * hu_v
  ext d
  have hd := congrArg (coeff d) htwo_eq
  rw [coeff_ofNat_mul, coeff_ofNat_mul] at hd
  exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) hd

/-- **Rogers–Ramanujan $R(X)$–$R(X^2)$ identity**: over any commutative ring `R`,
$$R(X^2) - R(X)^2 = X R(X) R(X^2)^2 \left(R(X^2) + R(X)^2\right).$$ -/
theorem rogersRamanujan_two_sub_sq (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (rogersRamanujan R) - rogersRamanujan R ^ 2 =
      X * rogersRamanujan R * expand 2 (NeZero.ne 2) (rogersRamanujan R) ^ 2 *
        (expand 2 (NeZero.ne 2) (rogersRamanujan R) + rogersRamanujan R ^ 2) := by
  have h := congrArg (map (Int.castRingHom R)) rogersRamanujan_two_sub_sq_int
  simp only [map_sub, map_add, map_mul, map_pow, map_X, map_expand,
    map_rogersRamanujan ℤ (Int.castRingHom R)] at h
  exact h

end RogersRamanujanTwo

/-! ### Part 2: Berndt's First Quadratic Theta Identity ($\psi(X)^2 - X \psi(X^5)^2$) -/

section BerndtThetaIdentities

private lemma summable_int_smul_X_pow {c : ℤ → ℤ} {Q : ℤ → ℤ}
    (hQ : ∀ d : ℕ, ∀ k : ℤ, (d : ℤ) + 1 < |k| → (d : ℤ) < Q k) :
    let : TopologicalSpace ℤ := ⊥
    Summable (fun k : ℤ ↦ c k • (X : ℤ⟦X⟧) ^ (Q k).toNat) := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  rw [WithPiTopology.summable_iff_summable_coeff]
  intro n
  refine summable_of_ne_finset_zero (s := Finset.Icc (-((n : ℤ) + 1)) (n + 1)) fun k hk ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  rw [map_smul, coeff_X_pow]
  have habs : (n : ℤ) + 1 < |k| := by
    rw [lt_abs]; rcases hk with hlt | hgt
    · right; omega
    · left; omega
  have hgt : (n : ℤ) < Q k := hQ n k habs
  simp [show n ≠ (Q k).toNat by omega]

private lemma coeff_tsum_int_smul_X_pow {c : ℤ → ℤ} {Q : ℤ → ℤ}
    (hQ : ∀ d : ℕ, ∀ k : ℤ, (d : ℤ) + 1 < |k| → (d : ℤ) < Q k)
    (hQ0 : ∀ k : ℤ, 0 ≤ Q k) (d : ℕ) :
    coeff d (∑' k : ℤ, c k • (X : ℤ⟦X⟧) ^ (Q k).toNat) =
      ∑ k ∈ Finset.Icc (-((d : ℤ) + 1)) (d + 1), if Q k = (d : ℤ) then c k else 0 := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hsum : HasSum (fun k : ℤ ↦ c k • (X : ℤ⟦X⟧) ^ (Q k).toNat)
      (∑' k : ℤ, c k • (X : ℤ⟦X⟧) ^ (Q k).toNat) :=
    (summable_int_smul_X_pow (c := c) hQ).hasSum
  have hcoeff : HasSum (fun k : ℤ ↦ coeff d (c k • (X : ℤ⟦X⟧) ^ (Q k).toNat))
      (coeff d (∑' k : ℤ, c k • (X : ℤ⟦X⟧) ^ (Q k).toNat)) :=
    (WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hsum d
  refine hcoeff.tsum_eq.symm.trans ?_
  trans ∑ k ∈ Finset.Icc (-((d : ℤ) + 1)) (d + 1), coeff d (c k • (X : ℤ⟦X⟧) ^ (Q k).toNat)
  · refine tsum_eq_sum (f := fun k : ℤ ↦ coeff d (c k • (X : ℤ⟦X⟧) ^ (Q k).toNat)) fun k hk ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    rw [map_smul, coeff_X_pow]
    have habs : (d : ℤ) + 1 < |k| := by
      rw [lt_abs]; rcases hk with hlt | hgt
      · right; omega
      · left; omega
    have hgt : (d : ℤ) < Q k := hQ d k habs
    simp [show d ≠ (Q k).toNat by omega]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, coeff_X_pow, smul_eq_mul, mul_boole]
    have h0 := hQ0 k
    split_ifs with h1 h2 h2 <;> [rfl; exfalso; exfalso; rfl] <;> omega

lemma coeff_tsum_int_mul_tsum_int {c1 c2 : ℤ → ℤ} {Q1 Q2 : ℤ → ℤ}
    (hQ1 : ∀ d : ℕ, ∀ u : ℤ, (d : ℤ) + 1 < |u| → (d : ℤ) < Q1 u)
    (hQ2 : ∀ d : ℕ, ∀ v : ℤ, (d : ℤ) + 1 < |v| → (d : ℤ) < Q2 v)
    (hQ1_0 : ∀ u : ℤ, 0 ≤ Q1 u) (hQ2_0 : ∀ v : ℤ, 0 ≤ Q2 v) (d : ℕ) :
    coeff d ((∑' u : ℤ, c1 u • (X : ℤ⟦X⟧) ^ (Q1 u).toNat) *
        (∑' v : ℤ, c2 v • (X : ℤ⟦X⟧) ^ (Q2 v).toNat)) =
      ∑ q ∈ (Finset.Icc (-((d : ℤ) + 1)) (d + 1) ×ˢ Finset.Icc (-((d : ℤ) + 1)) (d + 1)).filter
          (fun q ↦ Q1 q.1 + Q2 q.2 = (d : ℤ)), c1 q.1 * c2 q.2 := by
  rw [coeff_mul, Finset.sum_filter, Finset.sum_product]
  have h1_ext : ∀ x ∈ Finset.antidiagonal d,
      coeff x.1 (∑' u : ℤ, c1 u • (X : ℤ⟦X⟧) ^ (Q1 u).toNat) =
        ∑ u ∈ Finset.Icc (-((d : ℤ) + 1)) (d + 1), if Q1 u = (x.1 : ℤ) then c1 u else 0 := by
    intro x hx; rw [Finset.mem_antidiagonal] at hx
    rw [coeff_tsum_int_smul_X_pow hQ1 hQ1_0 x.1]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun u _ hnot ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    have habs : (x.1 : ℤ) + 1 < |u| := by
      rw [lt_abs]; rcases hnot with h | h
      · right; omega
      · left; omega
    have hgt := hQ1 x.1 u habs
    exact ite_eq_right (by omega)
  have h2_ext : ∀ x ∈ Finset.antidiagonal d,
      coeff x.2 (∑' v : ℤ, c2 v • (X : ℤ⟦X⟧) ^ (Q2 v).toNat) =
        ∑ v ∈ Finset.Icc (-((d : ℤ) + 1)) (d + 1), if Q2 v = (x.2 : ℤ) then c2 v else 0 := by
    intro x hx; rw [Finset.mem_antidiagonal] at hx
    rw [coeff_tsum_int_smul_X_pow hQ2 hQ2_0 x.2]
    refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun v _ hnot ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
    have habs : (x.2 : ℤ) + 1 < |v| := by
      rw [lt_abs]; rcases hnot with h | h
      · right; omega
      · left; omega
    have hgt := hQ2 x.2 v habs
    exact ite_eq_right (by omega)
  have hrew : ∑ x ∈ Finset.antidiagonal d,
        coeff x.1 (∑' u : ℤ, c1 u • (X : ℤ⟦X⟧) ^ (Q1 u).toNat) *
          coeff x.2 (∑' v : ℤ, c2 v • (X : ℤ⟦X⟧) ^ (Q2 v).toNat) =
      ∑ x ∈ Finset.antidiagonal d,
        ∑ u ∈ Finset.Icc (-((d : ℤ) + 1)) (d + 1), ∑ v ∈ Finset.Icc (-((d : ℤ) + 1)) (d + 1),
          (if Q1 u = (x.1 : ℤ) then c1 u else 0) * (if Q2 v = (x.2 : ℤ) then c2 v else 0) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [h1_ext x hx, h2_ext x hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
  rw [hrew, Finset.sum_comm (s := Finset.antidiagonal d)
    (t := Finset.Icc (-((d : ℤ) + 1)) (d + 1))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.antidiagonal d)
    (t := Finset.Icc (-((d : ℤ) + 1)) (d + 1))]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have h1 := hQ1_0 u; have h2 := hQ2_0 v
  by_cases hsum : Q1 u + Q2 v = (d : ℤ)
  · have huniq : ∀ x ∈ Finset.antidiagonal d,
        (if Q1 u = (x.1 : ℤ) then c1 u else 0) * (if Q2 v = (x.2 : ℤ) then c2 v else 0) =
        if x = ((Q1 u).toNat, (Q2 v).toNat) then c1 u * c2 v else 0 := by
      intro x hx; rw [Finset.mem_antidiagonal] at hx
      split_ifs with ha hb hc hc hb hc hc <;>
        first | rfl | omega | (exfalso; apply hc; ext <;> dsimp <;> omega) |
          (exfalso; have hfst := congrArg Prod.fst hc; dsimp at hfst; omega)
    rw [Finset.sum_congr rfl huniq,
      Finset.sum_ite_eq' (Finset.antidiagonal d) ((Q1 u).toNat, (Q2 v).toNat)]
    simp [Finset.mem_antidiagonal, show (Q1 u).toNat + (Q2 v).toNat = d by omega, hsum]
  · have hzero : ∑ x ∈ Finset.antidiagonal d,
        (if Q1 u = (x.1 : ℤ) then c1 u else 0) * (if Q2 v = (x.2 : ℤ) then c2 v else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      split_ifs with ha hb <;> [exfalso; ring; ring; ring]; omega
    rw [hzero, ite_eq_right hsum]

private lemma ramanujanPsi_eq_tsum_int :
    (2 : ℤ⟦X⟧) * ramanujanPsi ℤ = ∑' k : ℤ, (1 : ℤ) • (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2).toNat := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  have hpos : HasSum (fun n : ℕ ↦ (1 : ℤ) • (X : ℤ⟦X⟧) ^ (n * (n + 1) / 2)) (ramanujanPsi ℤ) := by
    simpa using hasSum_ramanujanPsi (R := ℤ)
  have hneg : HasSum (fun n : ℕ ↦
      (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) / 2).toNat)
      (ramanujanPsi ℤ) := by
    refine hpos.congr_fun fun n ↦ ?_
    congr 1
    have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
    have hquad : (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) = ((n * (n + 1) : ℕ) : ℤ) := by
      push_cast; ring
    have h1 : (-((n : ℤ) + 1)) * (-((n : ℤ) + 1) + 1) / 2 = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      omega
    rw [h1, Int.toNat_natCast]
  have hall : HasSum (fun k : ℤ ↦ (1 : ℤ) • (X : ℤ⟦X⟧) ^ (k * (k + 1) / 2).toNat)
      (ramanujanPsi ℤ + ramanujanPsi ℤ) :=
    HasSum.of_nat_of_neg_add_one hpos hneg
  exact (two_mul (ramanujanPsi ℤ)).trans hall.tsum_eq.symm

private lemma ramanujanPsi_sq_sub_X_mul_expand_five_int :
    ramanujanPsi ℤ ^ 2 - X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) *
        expand 5 (NeZero.ne 5) (pentagonalSeries ℤ) ^ 3 *
        Ring.inverse (pentagonalSeries ℤ * expand 10 (NeZero.ne 10) (pentagonalSeries ℤ)) := by
  let : TopologicalSpace ℤ := ⊥
  have : DiscreteTopology ℤ := ⟨rfl⟩
  set E1 := pentagonalSeries ℤ
  set E2 := expand 2 (NeZero.ne 2) E1
  set E5 := expand 5 (NeZero.ne 5) E1
  set E10 := expand 10 (NeZero.ne 10) E1
  set F14 := (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4)))
  set F23 := (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
    (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3)))
  have hj1 := jacobi_triple_product (a := (X : ℤ⟦X⟧)) (b := X ^ 4)
    (constantCoeff_X (R := ℤ)) (by rw [map_pow, constantCoeff_X]; simp)
  have hj2 := jacobi_triple_product (a := (X : ℤ⟦X⟧) ^ 3) (b := X ^ 2)
    (by rw [map_pow, constantCoeff_X]; simp) (by rw [map_pow, constantCoeff_X]; simp)
  have hp0 : (∏' n : ℕ, (1 - ((X : ℤ⟦X⟧) ^ 5) ^ (n + 1))) = E5 := by
    dsimp only [E5, E1]
    rw [expand_pentagonalSeries_eq_tprod (NeZero.ne 5)]; congr 1; funext n; rw [← pow_mul]
  have h14_eq : F14 * E5 = ∑' u : ℤ, (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((5 * u ^ 2 - 3 * u) / 2).toNat := by
    have hring : (X : ℤ⟦X⟧) * X ^ 4 = X ^ 5 := by ring
    rw [hring, hp0,
      show (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1)) by
          congr 1; funext n; rw [← pow_mul, ← pow_succ'],
      show (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 4 * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4)) by
          congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 4]] at hj1
    rw [show F14 * E5 = E5 * (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))) by dsimp [F14]; ring, hj1]
    congr 1; funext u; rw [one_smul]; cases u with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
      congr 1; have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2' : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hdiff : n * (n + 1) = n * (n - 1) + 2 * n := by cases n <;> simp; ring
      have hle : 3 * n ≤ 5 * n ^ 2 := by nlinarith only [hdiff]
      have hquad : n * (n + 1) + 4 * (n * (n - 1)) = 5 * n ^ 2 - 3 * n := by
        cases n with
        | zero => simp
        | succ m => zify [hle]; push_cast; ring
      have he_nat : n * (n + 1) / 2 + 4 * (n * (n - 1) / 2) = (5 * n ^ 2 - 3 * n) / 2 := by
        omega
      have htoNat : ((5 * (n : ℤ) ^ 2 - 3 * n) / 2).toNat = (5 * n ^ 2 - 3 * n) / 2 := by
        have hcast : ((5 * n ^ 2 - 3 * n : ℕ) : ℤ) = 5 * (n : ℤ) ^ 2 - 3 * n := by
          rw [Nat.cast_sub hle]; push_cast; ring
        rw [← hcast]
        exact_mod_cast Int.toNat_natCast ((5 * n ^ 2 - 3 * n) / 2)
      omega
    | negSucc n =>
      simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
      congr 1; have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2' : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
      have hquad : n * (n + 1) + 4 * ((n + 1) * (n + 2)) = 5 * (n + 1) ^ 2 + 3 * (n + 1) := by
        ring
      have he_nat : n * (n + 1) / 2 + 4 * ((n + 1) * (n + 2) / 2) =
          (5 * (n + 1) ^ 2 + 3 * (n + 1)) / 2 := by omega
      rw [Int.negSucc_eq]
      have hcast : (5 * (-(n + 1 : ℤ)) ^ 2 - 3 * (-(n + 1 : ℤ))) / 2 =
          (((5 * (n + 1) ^ 2 + 3 * (n + 1)) / 2 : ℕ) : ℤ) := by
        have h1 : (5 * (-(n + 1 : ℤ)) ^ 2 - 3 * (-(n + 1 : ℤ))) =
            ((5 * (n + 1) ^ 2 + 3 * (n + 1) : ℕ) : ℤ) := by push_cast; ring
        rw [h1]; exact_mod_cast rfl
      rw [hcast, Int.toNat_natCast]; omega
  have h23_eq : F23 * E5 = ∑' v : ℤ, (1 : ℤ) • (X : ℤ⟦X⟧) ^ ((5 * v ^ 2 + v) / 2).toNat := by
    have hring : (X : ℤ⟦X⟧) ^ 3 * X ^ 2 = X ^ 5 := by ring
    rw [hring, hp0,
      show (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 3 * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3)) by
          congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 3],
      show (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ 2 * ((X : ℤ⟦X⟧) ^ 5) ^ n)) =
        ∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2)) by
          congr 1; funext n; rw [← pow_mul, ← pow_add, add_comm 2]] at hj2
    rw [show F23 * E5 = E5 * (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))) by dsimp [F23]; ring, hj2]
    congr 1; funext v; rw [one_smul]; cases v with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, QAnalogue.jacobiTerm_natCast, ← pow_mul, ← pow_add]
      congr 1; have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2' : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))
      have hquad : 3 * (n * (n + 1)) + 2 * (n * (n - 1)) = 5 * n ^ 2 + n := by
        cases n <;> simp; ring
      have he_nat : 3 * (n * (n + 1) / 2) + 2 * (n * (n - 1) / 2) = (5 * n ^ 2 + n) / 2 := by
        omega
      have htoNat : ((5 * (n : ℤ) ^ 2 + n) / 2).toNat = (5 * n ^ 2 + n) / 2 := by
        have hcast : ((5 * n ^ 2 + n : ℕ) : ℤ) = 5 * (n : ℤ) ^ 2 + n := by push_cast; ring
        rw [← hcast]
        exact_mod_cast Int.toNat_natCast ((5 * n ^ 2 + n) / 2)
      omega
    | negSucc n =>
      simp only [QAnalogue.jacobiTerm_negSucc, ← pow_mul, ← pow_add]
      congr 1; have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have h2' : 2 * ((n + 1) * (n + 2) / 2) = (n + 1) * (n + 2) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (n + 1)))
      have hle : n + 1 ≤ 5 * (n + 1) ^ 2 := by nlinarith only
      have hquad : 3 * (n * (n + 1)) + 2 * ((n + 1) * (n + 2)) =
          5 * (n + 1) ^ 2 - (n + 1) := by
        zify [hle]; ring
      have he_nat : 3 * (n * (n + 1) / 2) + 2 * ((n + 1) * (n + 2) / 2) =
          (5 * (n + 1) ^ 2 - (n + 1)) / 2 := by omega
      rw [Int.negSucc_eq]
      have hcast : (5 * (-(n + 1 : ℤ)) ^ 2 + (-(n + 1 : ℤ))) / 2 =
          (((5 * (n + 1) ^ 2 - (n + 1)) / 2 : ℕ) : ℤ) := by
        have h1 : 5 * (-(n + 1 : ℤ)) ^ 2 + (-(n + 1 : ℤ)) =
            ((5 * (n + 1) ^ 2 - (n + 1) : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle]; push_cast; ring
        rw [h1]; exact_mod_cast rfl
      rw [hcast, Int.toNat_natCast]; omega
  have hF_eta : F14 * F23 * E5 ^ 2 = E2 * E5 ^ 3 * Ring.inverse (E1 * E10) := by
    have hsplit_sub : ∀ (m : ℕ) (hm : m ≠ 0),
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m * n + m * 1))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m * n + m * 2))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m * n + m * 3))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m * n + m * 4))) *
        expand (5 * m) (mul_ne_zero (by decide) hm) (pentagonalSeries ℤ) =
        expand m hm (pentagonalSeries ℤ) := by
      intro m hm
      have h1 := tprod_eq_prod_range_tprod_mul_add (m := 5) (by decide)
        (g := fun k : ℕ ↦ 1 - (X : ℤ⟦X⟧) ^ (m * (k + 1))) fun d ↦ ⟨d + 1, fun i hi ↦ by
          rw [sub_sub_cancel_left]
          exact dvd_neg.mpr
            (pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith only [hi, Nat.pos_of_ne_zero hm]))⟩
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_one] at h1
      have ha : ∀ j : ℕ, (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (5 * n + j + 1)))) =
          ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m * n + m * (j + 1))) := fun j ↦ by
        congr 1; funext n; congr 2; ring
      rw [ha 0, ha 1, ha 2, ha 3, ha 4] at h1
      have hp_m : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (m * (n + 1)))) =
          expand m hm (pentagonalSeries ℤ) :=
        (expand_pentagonalSeries_eq_tprod hm).symm
      have hp_5m : (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * m * n + m * 5))) =
          expand (5 * m) (mul_ne_zero (by decide) hm) (pentagonalSeries ℤ) := by
        rw [expand_pentagonalSeries_eq_tprod (mul_ne_zero (by decide) hm)]
        congr 1; funext n; congr 2; ring
      rw [hp_m, hp_5m] at h1
      exact h1.symm
    have h1_split := hsplit_sub 1 one_ne_zero
    simp only [mul_one, show 1 * 2 = 2 by decide, show 1 * 3 = 3 by decide,
      show 1 * 4 = 4 by decide, expand_one] at h1_split
    have h2_split := hsplit_sub 2 (NeZero.ne 2)
    simp only [show 5 * 2 = 10 by decide] at h2_split
    have hpm : ∀ k : ℕ, 1 ≤ k →
        (∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + k))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + k))) =
        ∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 2 * k)) := fun k hk ↦ by
      rw [tprod_mul_tprod
        (fun d ↦ ⟨d + 1, fun i hi ↦ by
          rw [add_sub_cancel_left]; exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)⟩)
        (fun d ↦ ⟨d + 1, fun i hi ↦ by
          rw [sub_sub_cancel_left]; exact dvd_neg.mpr (pow_dvd_pow (X : ℤ⟦X⟧) (by omega))⟩)]
      congr 1; funext n
      calc (1 + (X : ℤ⟦X⟧) ^ (5 * n + k)) * (1 - (X : ℤ⟦X⟧) ^ (5 * n + k))
          = 1 - ((X : ℤ⟦X⟧) ^ (5 * n + k)) ^ 2 := by ring
        _ = 1 - (X : ℤ⟦X⟧) ^ (10 * n + 2 * k) := by rw [← pow_mul]; congr 2; ring
    have hprod_pm : (F14 * F23) *
        ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
         (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
         (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
         (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4)))) =
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 2))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 4))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 6))) *
        (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 8))) := by
      dsimp only [F14, F23]
      calc _ = ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
              (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1)))) *
            ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
              (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2)))) *
            ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
              (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3)))) *
            ((∏' n : ℕ, (1 + (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
              (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4)))) := by ring
        _ = _ := by rw [hpm 1 (by decide), hpm 2 (by decide), hpm 3 (by decide), hpm 4 (by decide)]
    have hu1 : IsUnit (E1 * E10) := (isUnit_pentagonalSeries ℤ).mul
      (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 10))
    refine hu1.mul_right_cancel ?_
    calc (F14 * F23 * E5 ^ 2) * (E1 * E10)
        = (F14 * F23) *
            ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 1))) *
             (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 2))) *
             (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 3))) *
             (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (5 * n + 4))) *
             expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) * E5 ^ 2 * E10 := by
          rw [h1_split]
          change F14 * F23 * E5 ^ 2 * (E1 * E10) = F14 * F23 * E1 * E5 ^ 2 * E10; ring
      _ = ((∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 2))) *
           (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 4))) *
           (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 6))) *
           (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 8))) *
           expand 10 (NeZero.ne 10) (pentagonalSeries ℤ)) * E5 ^ 3 := by
          rw [← hprod_pm]; ring
      _ = E2 * E5 ^ 3 := by
          rw [show (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 2))) *
              (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 4))) *
              (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 6))) *
              (∏' n : ℕ, (1 - (X : ℤ⟦X⟧) ^ (10 * n + 8))) *
              expand 10 (NeZero.ne 10) (pentagonalSeries ℤ) = E2 by exact h2_split]
      _ = E2 * E5 ^ 3 * (Ring.inverse (E1 * E10) * (E1 * E10)) := by
          rw [Ring.inverse_mul_cancel _ hu1, mul_one]
      _ = (E2 * E5 ^ 3 * Ring.inverse (E1 * E10)) * (E1 * E10) := by ring
  have h_even_tri : ∀ a : ℤ, 2 * (a * (a + 1) / 2) = a * (a + 1) := fun a ↦
    Int.mul_ediv_cancel' (by
      rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩)
  have h_even_u : ∀ u : ℤ, 2 * ((5 * u ^ 2 - 3 * u) / 2) = 5 * u ^ 2 - 3 * u := fun u ↦
    Int.mul_ediv_cancel' (by
      rcases Int.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨10 * k ^ 2 - 3 * k, by ring⟩
      · exact ⟨10 * k ^ 2 + 7 * k + 1, by ring⟩)
  have h_even_v : ∀ v : ℤ, 2 * ((5 * v ^ 2 + v) / 2) = 5 * v ^ 2 + v := fun v ↦
    Int.mul_ediv_cancel' (by
      rcases Int.even_or_odd v with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨10 * k ^ 2 + k, by ring⟩
      · exact ⟨10 * k ^ 2 + 11 * k + 3, by ring⟩)
  have hQ_tri : ∀ d : ℕ, ∀ k : ℤ, (d : ℤ) + 1 < |k| → (d : ℤ) < k * (k + 1) / 2 := by
    intro d k hk
    have h2e := h_even_tri k
    have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    have hdd : 0 ≤ (d : ℤ) * ((d : ℤ) - 1) := by
      rcases eq_or_lt_of_le hd0 with h0 | h1
      · rw [← h0]; simp
      · nlinarith only [h1]
    have hdd' : 2 * (d : ℤ) + 2 ≤ ((d : ℤ) + 2) * ((d : ℤ) + 1) := by nlinarith only [hdd]
    rcases lt_trichotomy k 0 with hk0 | rfl | hk0
    · rw [abs_of_neg hk0] at hk
      have hprod : ((d : ℤ) + 2) * ((d : ℤ) + 1) ≤ (-k) * (-(k + 1)) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have hneg_mul : (-k) * (-(k + 1)) = k * (k + 1) := by ring
      omega
    · simp at hk; omega
    · rw [abs_of_pos hk0] at hk
      have hprod : ((d : ℤ) + 2) * ((d : ℤ) + 1) ≤ k * (k + 1) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      omega
  have hQ_tri0 : ∀ k : ℤ, 0 ≤ k * (k + 1) / 2 := fun k ↦ by
    refine Int.ediv_nonneg ?_ (by decide : (0 : ℤ) ≤ 2)
    rcases le_or_gt 0 k with hk | hk
    · nlinarith only [hk]
    · have hk1 : k + 1 ≤ 0 := by omega
      nlinarith only [hk, hk1]
  have hQ_u : ∀ d : ℕ, ∀ u : ℤ, (d : ℤ) + 1 < |u| → (d : ℤ) < (5 * u ^ 2 - 3 * u) / 2 := by
    intro d u hu
    have h2e := h_even_u u
    have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    have hdd : 0 ≤ (d : ℤ) * ((d : ℤ) - 1) := by
      rcases eq_or_lt_of_le hd0 with h0 | h1
      · rw [← h0]; simp
      · nlinarith only [h1]
    rcases lt_trichotomy u 0 with hu0 | rfl | hu0
    · rw [abs_of_neg hu0] at hu
      have hu1 : (d : ℤ) + 2 ≤ -u := by omega
      have hmul : 2 * (d : ℤ) < 5 * u ^ 2 - 3 * u := by
        nlinarith only [hu, hu0, hu1, hd0, hdd]
      omega
    · simp at hu; omega
    · rw [abs_of_pos hu0] at hu
      have hu1 : 0 ≤ 5 * u - 3 := by omega
      have hu2 : (d : ℤ) + 2 ≤ u := by omega
      have hmul : 2 * (d : ℤ) < 5 * u ^ 2 - 3 * u := by
        nlinarith only [hu, hu0, hu1, hu2, hd0, hdd]
      omega
  have hQ_u0 : ∀ u : ℤ, 0 ≤ (5 * u ^ 2 - 3 * u) / 2 := fun u ↦ by
    refine Int.ediv_nonneg ?_ (by decide : (0 : ℤ) ≤ 2)
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · nlinarith only [hu]
    · simp
    · have hu1 : 0 ≤ 5 * u - 3 := by omega
      nlinarith only [hu, hu1]
  have hQ_v : ∀ d : ℕ, ∀ v : ℤ, (d : ℤ) + 1 < |v| → (d : ℤ) < (5 * v ^ 2 + v) / 2 := by
    intro d v hv
    have h2e := h_even_v v
    have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
    have hdd : 0 ≤ (d : ℤ) * ((d : ℤ) - 1) := by
      rcases eq_or_lt_of_le hd0 with h0 | h1
      · rw [← h0]; simp
      · nlinarith only [h1]
    rcases lt_trichotomy v 0 with hv0 | rfl | hv0
    · rw [abs_of_neg hv0] at hv
      have hv1 : 5 * v + 1 ≤ 0 := by omega
      have hv2 : (d : ℤ) + 2 ≤ -v := by omega
      have hmul : 2 * (d : ℤ) < 5 * v ^ 2 + v := by
        nlinarith only [hv, hv0, hv1, hv2, hd0, hdd]
      omega
    · simp at hv; omega
    · rw [abs_of_pos hv0] at hv
      have hv2 : (d : ℤ) + 2 ≤ v := by omega
      have hmul : 2 * (d : ℤ) < 5 * v ^ 2 + v := by
        nlinarith only [hv, hv0, hv2, hd0, hdd]
      omega
  have hQ_v0 : ∀ v : ℤ, 0 ≤ (5 * v ^ 2 + v) / 2 := fun v ↦ by
    refine Int.ediv_nonneg ?_ (by decide : (0 : ℤ) ≤ 2)
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have hv1 : 5 * v + 1 ≤ 0 := by omega
      nlinarith only [hv, hv1]
    · simp
    · nlinarith only [hv]
  suffices hfour : (4 : ℤ⟦X⟧) *
      (ramanujanPsi ℤ ^ 2 - X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2)) =
      (4 : ℤ⟦X⟧) * (F14 * F23 * E5 ^ 2) by
    rw [hF_eta] at hfour
    ext d; have hd := congrArg (coeff d) hfour
    rw [coeff_ofNat_mul, coeff_ofNat_mul] at hd
    exact Int.eq_of_mul_eq_mul_left (by decide : (4 : ℤ) ≠ 0) hd
  ext d
  rw [show (4 : ℤ⟦X⟧) * (ramanujanPsi ℤ ^ 2 - X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2)) =
        (4 : ℤ) • (ramanujanPsi ℤ ^ 2 - X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2)) by simp,
    show (4 : ℤ⟦X⟧) * (F14 * F23 * E5 ^ 2) = (4 : ℤ) • (F14 * F23 * E5 ^ 2) by simp,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, map_sub]
  have h4psi : (4 : ℤ) * coeff d (ramanujanPsi ℤ ^ 2) =
      coeff d (((2 : ℤ⟦X⟧) * ramanujanPsi ℤ) * ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ)) := by
    rw [← coeff_ofNat_mul]; congr 1; ring
  rw [mul_sub, h4psi, ramanujanPsi_eq_tsum_int,
    coeff_tsum_int_mul_tsum_int hQ_tri hQ_tri hQ_tri0 hQ_tri0 d]
  have hrhs_eq : coeff d (F14 * F23 * E5 ^ 2) =
      ∑ q ∈ (Finset.Icc (-((d : ℤ) + 1)) (d + 1) ×ˢ Finset.Icc (-((d : ℤ) + 1)) (d + 1)).filter
          (fun q ↦ (5 * q.1 ^ 2 - 3 * q.1) / 2 + (5 * q.2 ^ 2 + q.2) / 2 = (d : ℤ)),
        (1 : ℤ) * 1 := by
    rw [show F14 * F23 * E5 ^ 2 = (F14 * E5) * (F23 * E5) by ring, h14_eq, h23_eq,
      coeff_tsum_int_mul_tsum_int hQ_u hQ_v hQ_u0 hQ_v0 d]
  rw [hrhs_eq]
  set B := Finset.Icc (-((d : ℤ) + 1)) (d + 1) ×ˢ Finset.Icc (-((d : ℤ) + 1)) (d + 1)
  set S := B.filter (fun p : ℤ × ℤ ↦ p.1 * (p.1 + 1) / 2 + p.2 * (p.2 + 1) / 2 = (d : ℤ))
  set Sr : ℤ → Finset (ℤ × ℤ) := fun r ↦ S.filter (fun p : ℤ × ℤ ↦ (2 * p.1 + 4 * p.2 + 3) % 5 = r)
  have hpart : ∑ p ∈ S, (1 : ℤ) * 1 =
      ∑ p ∈ Sr 0, 1 + ∑ p ∈ Sr 1, 1 + ∑ p ∈ Sr 2, 1 + ∑ p ∈ Sr 3, 1 + ∑ p ∈ Sr 4, 1 := by
    have hunion : S = Sr 0 ∪ (Sr 1 ∪ (Sr 2 ∪ (Sr 3 ∪ Sr 4))) := by
      ext p; simp only [Sr, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have h5 : 0 ≤ (2 * p.1 + 4 * p.2 + 3) % 5 ∧ (2 * p.1 + 4 * p.2 + 3) % 5 < 5 :=
          ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
        rcases (by omega : (2 * p.1 + 4 * p.2 + 3) % 5 = 0 ∨
          (2 * p.1 + 4 * p.2 + 3) % 5 = 1 ∨ (2 * p.1 + 4 * p.2 + 3) % 5 = 2 ∨
          (2 * p.1 + 4 * p.2 + 3) % 5 = 3 ∨ (2 * p.1 + 4 * p.2 + 3) % 5 = 4) with
          h | h | h | h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr (Or.inl ⟨hp, h⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hp, h⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, h⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, h⟩)))
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.sum_union, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · simp [add_assoc]
    all_goals
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Sr, Finset.mem_union, Finset.mem_filter] at hp1 hp2
      omega
  have h_tri_bound : ∀ x : ℤ, x * (x + 1) / 2 ≤ (d : ℤ) → -((d : ℤ) + 1) ≤ x ∧ x ≤ (d : ℤ) + 1 := by
    intro x hle
    by_contra hnot
    have habs : (d : ℤ) + 1 < |x| := by
      rw [lt_abs]; by_cases hx : 0 ≤ x
      · left; omega
      · right; omega
    have hlt := hQ_tri d x habs
    omega
  have hmod_lem : ∀ a b : ℤ, (a * (b % 5)) % 5 = (a * b) % 5 := fun a b ↦ by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  have hmod_rot1 : ∀ x y : ℤ,
      (2 * y + 4 * (-x - 1) + 3) % 5 = (3 * ((2 * x + 4 * y + 3) % 5)) % 5 := fun x y ↦ by
    rw [hmod_lem]; omega
  have hmod_rot2 : ∀ x y : ℤ,
      (2 * (-y - 1) + 4 * x + 3) % 5 = (2 * ((2 * x + 4 * y + 3) % 5)) % 5 := fun x y ↦ by
    rw [hmod_lem]; omega
  have hrot : ∀ r : ℤ, 0 ≤ r → r < 5 →
      ∑ p ∈ Sr r, (1 : ℤ) = ∑ p ∈ Sr ((3 * r) % 5), (1 : ℤ) := by
    intro r hr0 hr5
    refine Finset.sum_nbij' (fun p : ℤ × ℤ ↦ (p.2, -p.1 - 1))
      (fun p : ℤ × ℤ ↦ (-p.2 - 1, p.1))
      (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ ?_) (fun p _ ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have htri : (-p.1 - 1) * (-p.1 - 1 + 1) / 2 = p.1 * (p.1 + 1) / 2 := by
        congr 1; ring
      have heq' : p.2 * (p.2 + 1) / 2 + (-p.1 - 1) * (-p.1 - 1 + 1) / 2 = (d : ℤ) := by
        rw [htri, add_comm]; exact hp.1.2
      have hnn2 := hQ_tri0 p.2
      exact ⟨⟨⟨⟨hp.1.1.2.1, hp.1.1.2.2⟩, h_tri_bound (-p.1 - 1) (by omega)⟩, heq'⟩,
        by rw [hmod_rot1, hp.2]⟩
    · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have htri : (-p.2 - 1) * (-p.2 - 1 + 1) / 2 = p.2 * (p.2 + 1) / 2 := by
        congr 1; ring
      have heq' : (-p.2 - 1) * (-p.2 - 1 + 1) / 2 + p.1 * (p.1 + 1) / 2 = (d : ℤ) := by
        rw [htri, add_comm]; exact hp.1.2
      have hnn1 := hQ_tri0 p.1
      exact ⟨⟨⟨h_tri_bound (-p.2 - 1) (by omega), ⟨hp.1.1.1.1, hp.1.1.1.2⟩⟩, heq'⟩,
        by rw [hmod_rot2, hp.2, hmod_lem]; omega⟩
    · ext <;> omega
    · ext <;> omega
  have h13 : ∑ p ∈ Sr 1, (1 : ℤ) = ∑ p ∈ Sr 3, 1 := by
    simpa using hrot 1 (by decide) (by decide)
  have h34 : ∑ p ∈ Sr 3, (1 : ℤ) = ∑ p ∈ Sr 4, 1 := by
    simpa using hrot 3 (by decide) (by decide)
  have h42 : ∑ p ∈ Sr 4, (1 : ℤ) = ∑ p ∈ Sr 2, 1 := by
    simpa using hrot 4 (by decide) (by decide)
  have h_u_bound : ∀ u : ℤ, (5 * u ^ 2 - 3 * u) / 2 ≤ (d : ℤ) →
      -((d : ℤ) + 1) ≤ u ∧ u ≤ (d : ℤ) + 1 := by
    intro u hle
    by_contra hnot
    have habs : (d : ℤ) + 1 < |u| := by
      rw [lt_abs]; by_cases hu : 0 ≤ u
      · left; omega
      · right; omega
    have hlt := hQ_u d u habs
    omega
  have h_v_bound : ∀ v : ℤ, (5 * v ^ 2 + v) / 2 ≤ (d : ℤ) →
      -((d : ℤ) + 1) ≤ v ∧ v ≤ (d : ℤ) + 1 := by
    intro v hle
    by_contra hnot
    have habs : (d : ℤ) + 1 < |v| := by
      rw [lt_abs]; by_cases hv : 0 ≤ v
      · left; omega
      · right; omega
    have hlt := hQ_v d v habs
    omega
  have hSr3 : ∑ p ∈ Sr 3, (1 : ℤ) =
      ∑ q ∈ B.filter (fun q ↦ (5 * q.1 ^ 2 - 3 * q.1) / 2 + (5 * q.2 ^ 2 + q.2) / 2 = (d : ℤ)),
        1 * 1 := by
    refine Finset.sum_nbij' (fun p : ℤ × ℤ ↦ ((-p.1 - 2 * p.2) / 5, (2 * p.1 - p.2) / 5))
      (fun q : ℤ × ℤ ↦ (-q.1 + 2 * q.2, -2 * q.1 - q.2))
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_) (fun _ _ ↦ by ring)
    · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      have hmod1 : 5 ∣ -p.1 - 2 * p.2 := by omega
      have hmod2 : 5 ∣ 2 * p.1 - p.2 := by omega
      obtain ⟨u, hu⟩ := hmod1; obtain ⟨v, hv⟩ := hmod2
      have hp1 : p.1 = -u + 2 * v := by omega
      have hp2 : p.2 = -2 * u - v := by omega
      rw [show (-p.1 - 2 * p.2) / 5 = u by omega,
        show (2 * p.1 - p.2) / 5 = v by omega]
      have h2_1 := h_even_tri p.1
      have h2_2 := h_even_tri p.2
      have h2_u := h_even_u u
      have h2_v := h_even_v v
      have hquad : p.1 * (p.1 + 1) + p.2 * (p.2 + 1) = (5 * u ^ 2 - 3 * u) + (5 * v ^ 2 + v) := by
        rw [hp1, hp2]; ring
      have heq_uv : (5 * u ^ 2 - 3 * u) / 2 + (5 * v ^ 2 + v) / 2 = (d : ℤ) := by omega
      have hu_nn := hQ_u0 u
      have hv_nn := hQ_v0 v
      exact ⟨⟨h_u_bound u (by omega), h_v_bound v (by omega)⟩, heq_uv⟩
    · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      have h2_u := h_even_u q.1
      have h2_v := h_even_v q.2
      have h2_1 := h_even_tri (-q.1 + 2 * q.2)
      have h2_2 := h_even_tri (-2 * q.1 - q.2)
      have hquad : (-q.1 + 2 * q.2) * (-q.1 + 2 * q.2 + 1) +
          (-2 * q.1 - q.2) * (-2 * q.1 - q.2 + 1) =
          (5 * q.1 ^ 2 - 3 * q.1) + (5 * q.2 ^ 2 + q.2) := by ring
      have heq_d : (-q.1 + 2 * q.2) * (-q.1 + 2 * q.2 + 1) / 2 +
          (-2 * q.1 - q.2) * (-2 * q.1 - q.2 + 1) / 2 = (d : ℤ) := by omega
      have ht1_nn := hQ_tri0 (-q.1 + 2 * q.2)
      have ht2_nn := hQ_tri0 (-2 * q.1 - q.2)
      refine ⟨⟨⟨h_tri_bound _ (by omega), h_tri_bound _ (by omega)⟩, heq_d⟩, ?_⟩
      rw [show 2 * (-q.1 + 2 * q.2) + 4 * (-2 * q.1 - q.2) + 3 = 5 * (-2 * q.1) + 3 by ring]
      omega
    · simp only [Sr, Finset.mem_filter] at hp
      dsimp; ext <;> dsimp <;> omega
    · dsimp; ext <;> dsimp <;> omega
  have hSr0 : ∑ p ∈ Sr 0, (1 : ℤ) =
      4 * coeff d (X * expand 5 (NeZero.ne 5) (ramanujanPsi ℤ ^ 2)) := by
    rw [← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul']
    split_ifs with hd1
    · by_cases h5 : 5 ∣ d - 1
      · obtain ⟨m, hm⟩ := h5
        rw [hm, coeff_expand_mul]
        have h4m : (4 : ℤ) * coeff m (ramanujanPsi ℤ ^ 2) =
            coeff m (((2 : ℤ⟦X⟧) * ramanujanPsi ℤ) * ((2 : ℤ⟦X⟧) * ramanujanPsi ℤ)) := by
          rw [← coeff_ofNat_mul]; congr 1; ring
        have h4rhs : (4 : ℤ) * coeff m (ramanujanPsi ℤ ^ 2) =
            ∑ q ∈ (Finset.Icc (-((m : ℤ) + 1)) (m + 1) ×ˢ
              Finset.Icc (-((m : ℤ) + 1)) (m + 1)).filter
                (fun q ↦ q.1 * (q.1 + 1) / 2 + q.2 * (q.2 + 1) / 2 = (m : ℤ)), (1 : ℤ) * 1 := by
          rw [h4m, ramanujanPsi_eq_tsum_int,
            coeff_tsum_int_mul_tsum_int hQ_tri hQ_tri hQ_tri0 hQ_tri0 m]
        have h_m_bound : ∀ x : ℤ, x * (x + 1) / 2 ≤ (m : ℤ) →
            -((m : ℤ) + 1) ≤ x ∧ x ≤ (m : ℤ) + 1 := by
          intro x hle
          by_contra hnot
          have habs : (m : ℤ) + 1 < |x| := by
            rw [lt_abs]; by_cases hx : 0 ≤ x
            · left; omega
            · right; omega
          have hlt := hQ_tri m x habs
          omega
        have hbij : ∑ p ∈ Sr 0, (1 : ℤ) =
            ∑ q ∈ (Finset.Icc (-((m : ℤ) + 1)) (m + 1) ×ˢ
              Finset.Icc (-((m : ℤ) + 1)) (m + 1)).filter
                (fun q ↦ q.1 * (q.1 + 1) / 2 + q.2 * (q.2 + 1) / 2 = (m : ℤ)), (1 : ℤ) * 1 := by
          refine Finset.sum_nbij'
            (fun p : ℤ × ℤ ↦ ((p.1 + 2 * p.2 - 1) / 5, (2 * p.1 - p.2 - 2) / 5))
            (fun q : ℤ × ℤ ↦ (q.1 + 2 * q.2 + 1, 2 * q.1 - q.2))
            (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ ?_) (fun _ _ ↦ by ring)
          · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
            have hmod1 : 5 ∣ p.1 + 2 * p.2 - 1 := by omega
            have hmod2 : 5 ∣ 2 * p.1 - p.2 - 2 := by omega
            obtain ⟨u, hu⟩ := hmod1; obtain ⟨v, hv⟩ := hmod2
            have hp1 : p.1 = u + 2 * v + 1 := by omega
            have hp2 : p.2 = 2 * u - v := by omega
            rw [show (p.1 + 2 * p.2 - 1) / 5 = u by omega,
              show (2 * p.1 - p.2 - 2) / 5 = v by omega]
            have h2_1 := h_even_tri p.1
            have h2_2 := h_even_tri p.2
            have h2_u := h_even_tri u
            have h2_v := h_even_tri v
            have hquad : p.1 * (p.1 + 1) + p.2 * (p.2 + 1) =
                5 * (u * (u + 1) + v * (v + 1)) + 2 := by rw [hp1, hp2]; ring
            have heq_m : u * (u + 1) / 2 + v * (v + 1) / 2 = (m : ℤ) := by omega
            have hu_nn := hQ_tri0 u
            have hv_nn := hQ_tri0 v
            exact ⟨⟨h_m_bound u (by omega), h_m_bound v (by omega)⟩, heq_m⟩
          · simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
            have h2_u := h_even_tri q.1
            have h2_v := h_even_tri q.2
            have h2_1 := h_even_tri (q.1 + 2 * q.2 + 1)
            have h2_2 := h_even_tri (2 * q.1 - q.2)
            have hquad : (q.1 + 2 * q.2 + 1) * (q.1 + 2 * q.2 + 1 + 1) +
                (2 * q.1 - q.2) * (2 * q.1 - q.2 + 1) =
                5 * (q.1 * (q.1 + 1) + q.2 * (q.2 + 1)) + 2 := by ring
            have heq_d : (q.1 + 2 * q.2 + 1) * (q.1 + 2 * q.2 + 1 + 1) / 2 +
                (2 * q.1 - q.2) * (2 * q.1 - q.2 + 1) / 2 = (d : ℤ) := by omega
            have ht1_nn := hQ_tri0 (q.1 + 2 * q.2 + 1)
            have ht2_nn := hQ_tri0 (2 * q.1 - q.2)
            refine ⟨⟨⟨h_tri_bound _ (by omega), h_tri_bound _ (by omega)⟩, heq_d⟩, ?_⟩
            rw [show 2 * (q.1 + 2 * q.2 + 1) + 4 * (2 * q.1 - q.2) + 3 = 5 * (2 * q.1 + 1) by ring]
            exact Int.mul_emod_right 5 (2 * q.1 + 1)
          · simp only [Sr, Finset.mem_filter] at hp
            dsimp; ext <;> dsimp <;> omega
          · dsimp; ext <;> dsimp <;> omega
        exact hbij.trans h4rhs.symm
      · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5, mul_zero]
        suffices h_empty : Sr 0 = ∅ by simp [h_empty]
        ext p; simp only [Sr, S, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨_, heq⟩, hmod⟩
        have h2_1 := h_even_tri p.1
        have h2_2 := h_even_tri p.2
        have hmod1 : 5 ∣ p.1 + 2 * p.2 - 1 := by omega
        have hmod2 : 5 ∣ 2 * p.1 - p.2 - 2 := by omega
        obtain ⟨u, hu⟩ := hmod1; obtain ⟨v, hv⟩ := hmod2
        have hp1 : p.1 = u + 2 * v + 1 := by omega
        have hp2 : p.2 = 2 * u - v := by omega
        have hquad : p.1 * (p.1 + 1) + p.2 * (p.2 + 1) =
            5 * (u * (u + 1) + v * (v + 1)) + 2 := by rw [hp1, hp2]; ring
        have h2_u := h_even_tri u
        have h2_v := h_even_tri v
        apply h5; refine ⟨(u * (u + 1) / 2 + v * (v + 1) / 2).toNat, ?_⟩
        have hnonneg : 0 ≤ u * (u + 1) / 2 + v * (v + 1) / 2 := by
          linarith [hQ_tri0 u, hQ_tri0 v]
        have hcast : (((u * (u + 1) / 2 + v * (v + 1) / 2).toNat : ℕ) : ℤ) =
            u * (u + 1) / 2 + v * (v + 1) / 2 := Int.toNat_of_nonneg hnonneg
        have h5eq : ((d - 1 : ℕ) : ℤ) =
            ((5 * (u * (u + 1) / 2 + v * (v + 1) / 2).toNat : ℕ) : ℤ) := by
          rw [Nat.cast_sub hd1]; push_cast; linarith
        exact Int.ofNat.inj h5eq
    · rw [mul_zero]
      suffices h_empty : Sr 0 = ∅ by simp [h_empty]
      ext p
      simp only [Sr, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, heq⟩, hmod⟩
      have hd0 : (d : ℤ) = 0 := by omega
      have h2_1 := h_even_tri p.1
      have h2_2 := h_even_tri p.2
      have hnn1 := hQ_tri0 p.1
      have hnn2 := hQ_tri0 p.2
      have hq1 : p.1 * (p.1 + 1) = 0 := by omega
      have hq2 : p.2 * (p.2 + 1) = 0 := by omega
      rcases mul_eq_zero.mp hq1 with h1 | h1 <;>
        rcases mul_eq_zero.mp hq2 with h2 | h2 <;> omega
  linarith

/-- **Berndt's first quadratic theta identity of level $5$**: over any commutative ring `R`,
$$\psi(X)^2 - X \psi(X^5)^2 = \frac{E(X^2) E(X^5)^3}{E(X) E(X^{10})}.$$ -/
theorem ramanujanPsi_sq_sub_X_mul_expand_five (R : Type*) [CommRing R] :
    ramanujanPsi R ^ 2 - X * expand 5 (NeZero.ne 5) (ramanujanPsi R ^ 2) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R * expand 10 (NeZero.ne 10) (pentagonalSeries R)) := by
  have h := congrArg (map (Int.castRingHom R)) ramanujanPsi_sq_sub_X_mul_expand_five_int
  have hmap_psi : map (Int.castRingHom R) (ramanujanPsi ℤ) = ramanujanPsi R := by
    ext n; rw [coeff_map]; by_cases hn : ∃ k : ℕ, k * (k + 1) / 2 = n
    · rcases hn with ⟨k, rfl⟩; rw [coeff_ramanujanPsi_tri, coeff_ramanujanPsi_tri]; simp
    · rw [coeff_ramanujanPsi_eq_zero _ (fun k hk ↦ hn ⟨k, hk⟩),
        coeff_ramanujanPsi_eq_zero _ (fun k hk ↦ hn ⟨k, hk⟩), map_zero]
  have hu : IsUnit (pentagonalSeries ℤ * expand 10 (NeZero.ne 10) (pentagonalSeries ℤ)) :=
    (isUnit_pentagonalSeries ℤ).mul (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 10))
  simp only [map_sub, map_mul, map_pow, map_X, map_expand,
    map_ringInverse_gen (Int.castRingHom R) hu, map_pentagonalSeries_gen (Int.castRingHom R)] at h
  rw [← map_pow (expand 5 (NeZero.ne 5)), hmap_psi] at h
  exact h

end BerndtThetaIdentities

end Papers.arxiv_2201_01642
