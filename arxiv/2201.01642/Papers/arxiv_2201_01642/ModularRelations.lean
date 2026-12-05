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

public import Papers.arxiv_2201_01642.BaileySpt
public import Papers.arxiv_2201_01642.JacobiOddDivisor
public import Papers.arxiv_2201_01642.SptOmega
public import Papers.arxiv_2201_01642.PentagonalDissection

/-!
# Wang's Generating Function, Eta-Quotients $\gamma, \delta, \xi$, and Level-$10$ Modular Relations

This module connects the Andrews–Dixit–Schultz–Yee generating function for
$\overline{\mathrm{spt}}_\omega(n)$ to the Bailey–ADSY series and Jacobi's odd-divisor series to
prove Wang's odd-index generating function
$$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2n+1)\, q^n = \frac{E(q^2)^9}{E(q)^6},$$
defines Tang's modular eta-quotients $\gamma, \delta, \xi$, and establishes the cyclotomic $5$-norm
identity $E(X)^6 E(X^5)^{-6} = R(X)^{-5} - 11 X - X^2 R(X)^5$.

## Main declarations

* `sptOmegaSeries_eq_mul_baileySptSeries`, `dissect_two_one_sptOmegaSeries`: Wang's generating
  function $\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2n+1) X^n = E(X^2)^9 E(X)^{-6}$.
* `tangGamma`, `tangDelta`, `tangXi`: Tang's modular eta-quotients `\eqref{three-defs}` and their
  unit, valuation, and ring-homomorphism APIs.
* `pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six`: cyclotomic norm identity
  $E(X)^6 E(X^5)^{-6} = R(X)^{-5} - 11 X - X^2 R(X)^5$.
* `invPentagonalPoly`, `ringInverse_pentagonalSeries_eq_poly_mul`,
  `expand_two_pentagonalSeries_eq_expand_fifty_mul`, `tangGamma_eq_expand_five_mul`,
  `tangDelta_eq_expand_five_mul`: polynomial $5$-dissections of $E(X)^{-1}$, $E(X^2)$,
  $\gamma(X)$, and $\delta(X)$.

## Source correspondence

Formalizes the generating-function identities and modular parametrizations in Section 1 (lines
127–130) and Section 2 (`\eqref{three-defs}`, `\eqref{Mod-eq-CH}`, lines 186–251) of Dazhao Tang,
*A conjecture of Baruah and Begum on the smallest parts function of restricted overpartitions*,
`arXiv:2201.01642v1`.

## Formalization Notes

At line 129 of `arXiv:2201.01642v1`, Wang's generating function is stated with $q^n$ on the
left-hand side instead of $q^{2n+1}$; `dissect_two_one_sptOmegaSeries` proves the true odd-index
identity $\sum_{n \ge 0} \overline{\mathrm{spt}}_\omega(2n+1) X^n = E(X^2)^9 E(X)^{-6}$.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Wang's Odd-Index Generating Function for $\overline{\mathrm{spt}}_\omega(2n+1)$ -/

section WangGeneratingFunction

variable (R : Type*) [CommRing R]

/-- Over any commutative ring `R`, the ADSY generating function `sptOmegaSeries R` factors as
$E(X^4) E(X^2)^{-2}$ times `baileySptSeries R`. -/
theorem sptOmegaSeries_eq_mul_baileySptSeries :
    sptOmegaSeries R =
      (expand 4 (NeZero.ne 4) (pentagonalSeries R) *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2) *
        baileySptSeries R := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  set C0 : R⟦X⟧ :=
    expand 4 (NeZero.ne 4) (pentagonalSeries R) *
      Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2
  have h1 : HasSum (fun m : ℕ ↦ adsyTerm R (m + 1)) (sptOmegaSeries R) :=
    hasSum_adsyTerm_sptOmegaSeries R
  have h2 : HasSum (fun m : ℕ ↦ adsyTerm R (m + 1)) (C0 * baileySptSeries R) := by
    have hmul : HasSum (fun m : ℕ ↦ C0 * baileySptTerm R (m + 1)) (C0 * baileySptSeries R) :=
      (hasSum_baileySptSeries R).map (AddMonoidHom.mulLeft C0)
        (continuous_const.mul continuous_id)
    refine hmul.congr_fun fun m ↦ ?_
    rw [adsyTerm_eq_pentagonalSeries_mul R (Nat.succ_pos m), baileySptTerm_def]
    simp only [Nat.succ_sub_one, qFact_def, C0]
  exact h1.unique h2

/-- **Wang's odd-index generating function**: over any commutative ring `R`,
$$\sum_{n=0}^{\infty} \overline{\mathrm{spt}}_\omega(2n+1)\, X^n = E(X^2)^9 E(X)^{-6}.$$ -/
theorem dissect_two_one_sptOmegaSeries :
    dissect 2 1 (sptOmegaSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 9 *
        Ring.inverse (pentagonalSeries R) ^ 6 := by
  rw [sptOmegaSeries_eq_mul_baileySptSeries R,
    dissect_two_one_expand_four_mul_inverse_expand_two_sq_mul,
    dissect_two_one_baileySptSeries R, ← oddDivisorSeries_def,
    oddDivisorSeries_mul_expand_two_div_pentagonal_sq]

end WangGeneratingFunction

/-! ### Part 2: Tang's Modular Eta-Quotients $\gamma$, $\delta$, and $\xi$ -/

section ModularEtaQuotients

private lemma map_pentagonalSeries_aux {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (pentagonalSeries R) = pentagonalSeries S := by
  ext n; rw [coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · rcases hn with ⟨k, rfl⟩
    rw [coeff_pentagonalSeries_pentagonal, coeff_pentagonalSeries_pentagonal]; simp
  · rw [coeff_pentagonalSeries_eq_zero R hn, coeff_pentagonalSeries_eq_zero S hn, map_zero]

private lemma map_ringInverse_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {u : R⟦X⟧} (hu : IsUnit u) :
    PowerSeries.map φ (Ring.inverse u) = Ring.inverse (PowerSeries.map φ u) := by
  have h1 : PowerSeries.map φ u * PowerSeries.map φ (Ring.inverse u) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  exact ((PowerSeries.map φ).isUnit_map hu).mul_left_cancel
    (h1.trans (Ring.mul_inverse_cancel _ ((PowerSeries.map φ).isUnit_map hu)).symm)

private lemma map_ringInverse_of_ringHom {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    {u : A} (hu : IsUnit u) :
    ψ (Ring.inverse u) = Ring.inverse (ψ u) := by
  have h1 : ψ u * ψ (Ring.inverse u) = 1 := by
    rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  exact (ψ.isUnit_map hu).mul_left_cancel
    (h1.trans (Ring.mul_inverse_cancel _ (ψ.isUnit_map hu)).symm)

variable (R : Type*) [CommRing R]

/-- Tang's eta-quotient $\gamma = E(X)^2 E(X^{10})$ (`\eqref{three-defs}`). -/
noncomputable def tangGamma : R⟦X⟧ :=
  pentagonalSeries R ^ 2 * expand 10 (NeZero.ne 10) (pentagonalSeries R)

/-- Definitional unfolding of `tangGamma`. -/
theorem tangGamma_def :
    tangGamma R = pentagonalSeries R ^ 2 * expand 10 (NeZero.ne 10) (pentagonalSeries R) := rfl

/-- Tang's eta-quotient $\delta = E(X^2) E(X^5)^2$ (`\eqref{three-defs}`). -/
noncomputable def tangDelta : R⟦X⟧ :=
  expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 2

/-- Definitional unfolding of `tangDelta`. -/
theorem tangDelta_def :
    tangDelta R =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 2 := rfl

/-- Tang's Hauptmodul $\xi = X E(X^2) E(X^{10})^3 E(X)^{-3} E(X^5)^{-1}$ (`\eqref{three-defs}`). -/
noncomputable def tangXi : R⟦X⟧ :=
  X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
    expand 10 (NeZero.ne 10) (pentagonalSeries R) ^ 3 *
    Ring.inverse (pentagonalSeries R) ^ 3 *
    Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R))

/-- Definitional unfolding of `tangXi`. -/
theorem tangXi_def :
    tangXi R =
      X * expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 10 (NeZero.ne 10) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R) ^ 3 *
        Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) := rfl

/-- `tangGamma R` is a unit in `R⟦X⟧`. -/
theorem isUnit_tangGamma : IsUnit (tangGamma R) :=
  ((isUnit_pentagonalSeries R).pow 2).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 10))

/-- `tangDelta R` is a unit in `R⟦X⟧`. -/
theorem isUnit_tangDelta : IsUnit (tangDelta R) :=
  (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul
    ((isUnit_expand_pentagonalSeries R (NeZero.ne 5)).pow 2)

/-- `X` divides `tangXi R` in `R⟦X⟧`. -/
theorem X_dvd_tangXi : (X : R⟦X⟧) ∣ tangXi R := by
  rw [tangXi_def, mul_assoc, mul_assoc, mul_assoc]
  exact dvd_mul_right _ _

/-- The constant coefficient of `tangXi R` is `0`. -/
@[simp] theorem constantCoeff_tangXi : constantCoeff (tangXi R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact X_pow_dvd_iff.mp (by simpa using X_dvd_tangXi R) 0 Nat.zero_lt_one

/-- Base change of `tangGamma` along any ring homomorphism `φ : R →+* S`. -/
theorem map_tangGamma {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (tangGamma R) = tangGamma S := by
  rw [tangGamma_def, tangGamma_def, map_mul, map_pow, map_pentagonalSeries_aux, map_expand,
    map_pentagonalSeries_aux]

/-- Base change of `tangDelta` along any ring homomorphism `φ : R →+* S`. -/
theorem map_tangDelta {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (tangDelta R) = tangDelta S := by
  rw [tangDelta_def, tangDelta_def, map_mul, map_pow, map_expand, map_expand,
    map_pentagonalSeries_aux]

/-- Base change of `tangXi` along any ring homomorphism `φ : R →+* S`. -/
theorem map_tangXi {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (tangXi R) = tangXi S := by
  rw [tangXi_def, tangXi_def, map_mul, map_mul, map_mul, map_mul, map_X, map_pow, map_pow,
    map_ringInverse_eq φ (isUnit_pentagonalSeries R),
    map_ringInverse_eq φ (isUnit_expand_pentagonalSeries R (NeZero.ne 5)),
    map_expand, map_expand, map_expand, map_pentagonalSeries_aux]

end ModularEtaQuotients

/-! ### Part 3: Cyclotomic $5$-Norm Identity $E(X)^6 E(X^5)^{-6} = R(X)^{-5} - 11 X - X^2 R(X)^5$ -/

section CyclotomicNorm

private lemma primitive_fifth_five_term_prod {K : Type*} [Field K] {ζ : K}
    (h5 : ζ ^ 5 = 1) (hsum : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0) (A B C : K⟦X⟧) :
    (∏ k ∈ Finset.range 5,
        (A - PowerSeries.C (ζ ^ k) * B - PowerSeries.C (ζ ^ (2 * k)) * C)) =
      A ^ 5 - B ^ 5 - C ^ 5 - 5 * A ^ 2 * B * C ^ 2 - 5 * A * B ^ 3 * C := by
  have h4 : ζ ^ 4 = -ζ ^ 3 - ζ ^ 2 - ζ - 1 := by linear_combination hsum
  have h6 : ζ ^ 6 = ζ := by rw [show 6 = 5 + 1 by decide, pow_add, h5, one_mul, pow_one]
  have h8 : ζ ^ 8 = ζ ^ 3 := by rw [show 8 = 5 + 3 by decide, pow_add, h5, one_mul]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_succ, Finset.prod_range_one]
  have hz0 : PowerSeries.C (ζ ^ 0) = (1 : K⟦X⟧) := by rw [pow_zero, map_one]
  have hz1 : PowerSeries.C (ζ ^ 1) = PowerSeries.C ζ := by rw [pow_one]
  have hz2 : PowerSeries.C (ζ ^ (2 * 2)) = PowerSeries.C (ζ ^ 4) := rfl
  have hz3 : PowerSeries.C (ζ ^ (2 * 3)) = PowerSeries.C ζ := by rw [show 2 * 3 = 6 by decide, h6]
  have hz4 : PowerSeries.C (ζ ^ (2 * 4)) = PowerSeries.C (ζ ^ 3) := by
    rw [show 2 * 4 = 8 by decide, h8]
  rw [mul_zero, mul_one, hz0, hz1, hz2, hz3, hz4, h4]
  set Z := PowerSeries.C ζ
  have hZ2 : PowerSeries.C (ζ ^ 2) = Z ^ 2 := map_pow _ _ _
  have hZ3 : PowerSeries.C (ζ ^ 3) = Z ^ 3 := map_pow _ _ _
  have hZneg : PowerSeries.C (-ζ ^ 3 - ζ ^ 2 - ζ - 1) = -Z ^ 3 - Z ^ 2 - Z - 1 := by
    rw [map_sub, map_sub, map_sub, map_neg, map_one, hZ2, hZ3]
  have hZ5 : Z ^ 5 = 1 := by rw [← map_pow, h5, map_one]
  have hZsum : Z ^ 4 + Z ^ 3 + Z ^ 2 + Z + 1 = 0 := by
    rw [← map_pow, ← map_pow, ← map_pow, ← map_one PowerSeries.C, ← map_add, ← map_add,
      ← map_add, ← map_add, hsum, map_zero]
  have hZ4 : Z ^ 4 = -Z ^ 3 - Z ^ 2 - Z - 1 := by linear_combination hZsum
  have hZ6 : Z ^ 6 = Z := by rw [show 6 = 5 + 1 by decide, pow_add, hZ5, one_mul, pow_one]
  have hZ7 : Z ^ 7 = Z ^ 2 := by rw [show 7 = 5 + 2 by decide, pow_add, hZ5, one_mul]
  have hZ8 : Z ^ 8 = Z ^ 3 := by rw [show 8 = 5 + 3 by decide, pow_add, hZ5, one_mul]
  have hZ9 : Z ^ 9 = Z ^ 4 := by rw [show 9 = 5 + 4 by decide, pow_add, hZ5, one_mul]
  have hZ10 : Z ^ 10 = 1 := by rw [show 10 = 5 * 2 by decide, pow_mul, hZ5, one_pow]
  have hZ11 : Z ^ 11 = Z := by rw [show 11 = 10 + 1 by decide, pow_add, hZ10, one_mul, pow_one]
  rw [hZ2, hZ3, hZneg]
  ring_nf
  rw [hZ11, hZ10, hZ9, hZ8, hZ7, hZ6, hZ5, hZ4]
  ring

private lemma prod_one_sub_primitive_fifth_mul {K : Type*} [Field K] {ζ : K}
    (h5 : ζ ^ 5 = 1)
    (hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0)
    (m : ℕ) :
    (∏ k ∈ Finset.range 5, (1 - PowerSeries.C (ζ ^ (k * m)) * (X : K⟦X⟧) ^ m)) =
      if 5 ∣ m then (1 - (X : K⟦X⟧) ^ m) ^ 5 else 1 - (X : K⟦X⟧) ^ (5 * m) := by
  split_ifs with hdiv5
  · obtain ⟨q, rfl⟩ := hdiv5
    have h1 : ∀ k ∈ Finset.range 5, ζ ^ (k * (5 * q)) = 1 := fun k _ ↦ by
      rw [show k * (5 * q) = 5 * (k * q) by ring, pow_mul, h5, one_pow]
    rw [Finset.prod_congr rfl fun k hk ↦ by rw [h1 k hk, map_one, one_mul]]
    simp
  · set ω : K := ζ ^ m
    have hω5 : ω ^ 5 = 1 := by rw [← pow_mul, mul_comm m 5, pow_mul, h5, one_pow]
    have hωsum : ω ^ 4 + ω ^ 3 + ω ^ 2 + ω + 1 = 0 := by
      have h := hprim m hdiv5
      simpa only [ω, ← pow_mul, mul_comm m] using h
    have hω6 : ω ^ 6 = ω := by rw [show 6 = 5 + 1 by decide, pow_add, hω5, one_mul, pow_one]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    have hk0 : ζ ^ (0 * m) = 1 := by rw [zero_mul, pow_zero]
    have hk1 : ζ ^ (1 * m) = ω := by rw [one_mul]
    have hk2 : ζ ^ (2 * m) = ω ^ 2 := by rw [mul_comm 2 m, pow_mul]
    have hk3 : ζ ^ (3 * m) = ω ^ 3 := by rw [mul_comm 3 m, pow_mul]
    have hk4 : ζ ^ (4 * m) = ω ^ 4 := by rw [mul_comm 4 m, pow_mul]
    rw [hk0, hk1, hk2, hk3, hk4, map_one, one_mul]
    simp only [map_pow]
    set Ω := PowerSeries.C ω
    set T := (X : K⟦X⟧) ^ m
    have hΩ5 : Ω ^ 5 = 1 := by rw [← map_pow, hω5, map_one]
    have hΩ6 : Ω ^ 6 = Ω := by rw [← map_pow, hω6]
    have hΩsum : Ω ^ 4 + Ω ^ 3 + Ω ^ 2 + Ω + 1 = 0 := by
      rw [← map_pow, ← map_pow, ← map_pow, ← map_one PowerSeries.C, ← map_add, ← map_add,
        ← map_add, ← map_add, hωsum, map_zero]
    have hT5 : T ^ 5 = (X : K⟦X⟧) ^ (5 * m) := by rw [← pow_mul, mul_comm m 5]
    rw [← hT5]
    have hstep12 : (1 - T) * (1 - Ω * T) = 1 - (Ω + 1) * T + Ω * T ^ 2 := by ring
    have hstep123 :
        (1 - (Ω + 1) * T + Ω * T ^ 2) * (1 - Ω ^ 2 * T) =
          1 - (Ω ^ 2 + Ω + 1) * T + (Ω ^ 3 + Ω ^ 2 + Ω) * T ^ 2 - Ω ^ 3 * T ^ 3 := by ring
    have hstep1234 :
        (1 - (Ω ^ 2 + Ω + 1) * T + (Ω ^ 3 + Ω ^ 2 + Ω) * T ^ 2 - Ω ^ 3 * T ^ 3) *
            (1 - Ω ^ 3 * T) =
          1 + Ω ^ 4 * T + Ω ^ 3 * T ^ 2 + Ω ^ 2 * T ^ 3 + Ω * T ^ 4 := by
      linear_combination (-T + Ω * T ^ 2 - Ω ^ 2 * T ^ 3) * hΩsum + T ^ 4 * hΩ6
    rw [hstep12, hstep123, hstep1234]
    linear_combination (-Ω ^ 3 * T ^ 2 - Ω ^ 2 * T ^ 3 - Ω * T ^ 4 - T ^ 5) * hΩ5

/-- **Cyclotomic $5$-norm of Euler's pentagonal series**: for any primitive $5$-th root of unity
$\zeta$ in a field $K$,
$$\prod_{k=0}^{4} E(\zeta^k X) \cdot E(X^{25}) = E(X^5)^6.$$ -/
theorem prod_rescale_primitive_fifth_pentagonalSeries {K : Type*} [Field K] {ζ : K}
    (h5 : ζ ^ 5 = 1)
    (hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0) :
    (∏ k ∈ Finset.range 5, rescale (ζ ^ k) (pentagonalSeries K)) *
        expand 25 (NeZero.ne 25) (pentagonalSeries K) =
      expand 5 (NeZero.ne 5) (pentagonalSeries K) ^ 6 := by
  let : TopologicalSpace K := ⊥
  have : DiscreteTopology K := ⟨rfl⟩
  have h1 : ∀ k : ℕ, rescale (ζ ^ k) (pentagonalSeries K) =
      ∏' n : ℕ, (1 - PowerSeries.C (ζ ^ (k * (n + 1))) * (X : K⟦X⟧) ^ (n + 1)) := by
    intro k
    rw [← WithPiTopology.tprod_one_sub_X_pow K]
    have hcont : Continuous (rescale (ζ ^ k) : K⟦X⟧ → K⟦X⟧) := by
      refine continuous_iff_continuousAt.mpr fun f ↦ ?_
      rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto K]
      intro d
      simpa only [coeff_rescale] using
        (tendsto_const_nhds (x := (ζ ^ k) ^ d)).mul
          ((WithPiTopology.continuous_coeff K d).tendsto f)
    have hmulti : Multipliable (fun n : ℕ ↦ (1 - (X : K⟦X⟧) ^ (n + 1))) :=
      (WithPiTopology.hasProd_one_sub_X_pow K).multipliable
    have hmap := hmulti.hasProd.map (rescale (ζ ^ k)) hcont
    rw [← hmap.tprod_eq]
    refine tprod_congr fun n ↦ ?_
    change rescale (ζ ^ k) (1 - (X : K⟦X⟧) ^ (n + 1)) = _
    rw [map_sub, map_one, map_pow, rescale_X, mul_pow, ← map_pow, ← pow_mul,
      mul_comm k (n + 1)]
  have hsplit : ∀ k : ℕ,
      rescale (ζ ^ k) (pentagonalSeries K) =
        ∏ r ∈ Finset.range 5,
          ∏' n : ℕ, (1 - PowerSeries.C (ζ ^ (k * (5 * n + r + 1))) *
            (X : K⟦X⟧) ^ (5 * n + r + 1)) := by
    intro k
    rw [h1 k]
    exact tprod_eq_prod_range_tprod_mul_add (by decide : 5 ≠ 0) fun d ↦
      ⟨d, fun i hi ↦ by
        rw [sub_sub_cancel_left, dvd_neg]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _⟩
  simp_rw [hsplit]
  rw [Finset.prod_comm]
  have hdvd_r : ∀ (k r d : ℕ), ∃ B, ∀ n, B ≤ n →
      (X : K⟦X⟧) ^ (d + 1) ∣
        (1 - PowerSeries.C (ζ ^ (k * (5 * n + r + 1))) *
          (X : K⟦X⟧) ^ (5 * n + r + 1)) - 1 :=
    fun k r d ↦ ⟨d, fun n hn ↦ by
      rw [sub_sub_cancel_left, dvd_neg]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _⟩
  have hinner : ∀ r ∈ Finset.range 5,
      (∏ k ∈ Finset.range 5,
        ∏' n : ℕ, (1 - PowerSeries.C (ζ ^ (k * (5 * n + r + 1))) *
          (X : K⟦X⟧) ^ (5 * n + r + 1))) =
      ∏' n : ℕ,
        if 5 ∣ (5 * n + r + 1) then (1 - (X : K⟦X⟧) ^ (5 * n + r + 1)) ^ 5
        else 1 - (X : K⟦X⟧) ^ (5 * (5 * n + r + 1)) := by
    intro r _
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    have hdvd01 : ∀ d, ∃ B, ∀ n, B ≤ n →
        (X : K⟦X⟧) ^ (d + 1) ∣
          (1 - PowerSeries.C (ζ ^ (0 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)) *
          (1 - PowerSeries.C (ζ ^ (1 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)) - 1 := by
      intro d; refine ⟨d, fun n hn ↦ ?_⟩
      set a := PowerSeries.C (ζ ^ (0 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)
      set b := PowerSeries.C (ζ ^ (1 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)
      rw [show (1 - a) * (1 - b) - 1 = -a * (1 - b) - b by ring]
      exact dvd_sub
        (dvd_mul_of_dvd_left (dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
    have hdvd012 : ∀ d, ∃ B, ∀ n, B ≤ n →
        (X : K⟦X⟧) ^ (d + 1) ∣
          ((1 - PowerSeries.C (ζ ^ (0 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)) *
          (1 - PowerSeries.C (ζ ^ (1 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1))) *
          (1 - PowerSeries.C (ζ ^ (2 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)) - 1 := by
      intro d; obtain ⟨B, hB⟩ := hdvd01 d; refine ⟨max B d, fun n hn ↦ ?_⟩
      have h1' := hB n (le_of_max_le_left hn)
      set p := (1 - PowerSeries.C (ζ ^ (0 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)) *
        (1 - PowerSeries.C (ζ ^ (1 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1))
      set c := PowerSeries.C (ζ ^ (2 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)
      rw [show p * (1 - c) - 1 = (p - 1) * (1 - c) - c by ring]
      exact dvd_sub (dvd_mul_of_dvd_left h1' _)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_of_max_le_right hn; omega)) _)
    have hdvd0123 : ∀ d, ∃ B, ∀ n, B ≤ n →
        (X : K⟦X⟧) ^ (d + 1) ∣
          (((1 - PowerSeries.C (ζ ^ (0 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)) *
          (1 - PowerSeries.C (ζ ^ (1 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1))) *
          (1 - PowerSeries.C (ζ ^ (2 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1))) *
          (1 - PowerSeries.C (ζ ^ (3 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)) - 1 := by
      intro d; obtain ⟨B, hB⟩ := hdvd012 d; refine ⟨max B d, fun n hn ↦ ?_⟩
      have h1' := hB n (le_of_max_le_left hn)
      set p := ((1 - PowerSeries.C (ζ ^ (0 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)) *
        (1 - PowerSeries.C (ζ ^ (1 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1))) *
        (1 - PowerSeries.C (ζ ^ (2 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1))
      set c := PowerSeries.C (ζ ^ (3 * (5 * n + r + 1))) * (X : K⟦X⟧) ^ (5 * n + r + 1)
      rw [show p * (1 - c) - 1 = (p - 1) * (1 - c) - c by ring]
      exact dvd_sub (dvd_mul_of_dvd_left h1' _)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ (by have := le_of_max_le_right hn; omega)) _)
    rw [tprod_mul_tprod (hdvd_r 0 r) (hdvd_r 1 r), tprod_mul_tprod hdvd01 (hdvd_r 2 r),
      tprod_mul_tprod hdvd012 (hdvd_r 3 r), tprod_mul_tprod hdvd0123 (hdvd_r 4 r)]
    refine tprod_congr fun n ↦ ?_
    have hprod5 := prod_one_sub_primitive_fifth_mul h5 hprim (5 * n + r + 1)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one] at hprod5
    exact hprod5
  rw [Finset.prod_congr rfl hinner]
  have hr4 : (∏' n : ℕ,
      if 5 ∣ (5 * n + 4 + 1) then (1 - (X : K⟦X⟧) ^ (5 * n + 4 + 1)) ^ 5
      else 1 - (X : K⟦X⟧) ^ (5 * (5 * n + 4 + 1))) =
      expand 5 (NeZero.ne 5) (pentagonalSeries K) ^ 5 := by
    have hcond : ∀ n : ℕ,
        (if 5 ∣ (5 * n + 4 + 1) then (1 - (X : K⟦X⟧) ^ (5 * n + 4 + 1)) ^ 5
         else 1 - (X : K⟦X⟧) ^ (5 * (5 * n + 4 + 1))) =
        (1 - (X : K⟦X⟧) ^ (5 * (n + 1))) ^ 5 := fun n ↦ by
      rw [ite_eq_left ⟨n + 1, by omega⟩, show 5 * n + 4 + 1 = 5 * (n + 1) by omega]
    simp_rw [hcond, expand_pentagonalSeries_eq_tprod (NeZero.ne 5)]
    set f : ℕ → K⟦X⟧ := fun n ↦ 1 - (X : K⟦X⟧) ^ (5 * (n + 1))
    have hdvd5 : ∀ (k d : ℕ), ∃ B, ∀ n, B ≤ n → (X : K⟦X⟧) ^ (d + 1) ∣ f n ^ k - 1 := by
      intro k d; induction k with
      | zero => exact ⟨0, fun _ _ ↦ by simp⟩
      | succ k ih =>
        obtain ⟨B, hB⟩ := ih; refine ⟨max B d, fun n hn ↦ ?_⟩
        rw [show f n ^ (k + 1) - 1 = (f n ^ k - 1) * f n - (X : K⟦X⟧) ^ (5 * (n + 1)) by
          dsimp only [f]; ring]
        exact dvd_sub (dvd_mul_of_dvd_left (hB n (le_of_max_le_left hn)) _)
          (pow_dvd_pow _ (by have := le_of_max_le_right hn; omega))
    have hdvd5_1 : ∀ d, ∃ B, ∀ n, B ≤ n → (X : K⟦X⟧) ^ (d + 1) ∣ f n - 1 :=
      fun d ↦ by simpa only [pow_one] using hdvd5 1 d
    have h2 : (∏' n : ℕ, f n) * (∏' n : ℕ, f n) = ∏' n : ℕ, f n ^ 2 := by
      rw [tprod_mul_tprod (f := f) (g := f) hdvd5_1 hdvd5_1]
      exact tprod_congr fun n ↦ by ring
    have h3 : (∏' n : ℕ, f n) * (∏' n : ℕ, f n ^ 2) = ∏' n : ℕ, f n ^ 3 := by
      rw [tprod_mul_tprod (f := f) (g := fun n ↦ f n ^ 2) hdvd5_1 (hdvd5 2)]
      exact tprod_congr fun n ↦ by ring
    have h4 : (∏' n : ℕ, f n) * (∏' n : ℕ, f n ^ 3) = ∏' n : ℕ, f n ^ 4 := by
      rw [tprod_mul_tprod (f := f) (g := fun n ↦ f n ^ 3) hdvd5_1 (hdvd5 3)]
      exact tprod_congr fun n ↦ by ring
    have h5p : (∏' n : ℕ, f n) * (∏' n : ℕ, f n ^ 4) = ∏' n : ℕ, f n ^ 5 := by
      rw [tprod_mul_tprod (f := f) (g := fun n ↦ f n ^ 4) hdvd5_1 (hdvd5 4)]
      exact tprod_congr fun n ↦ by ring
    calc (∏' n : ℕ, f n ^ 5)
        = (∏' n : ℕ, f n) * ((∏' n : ℕ, f n) * ((∏' n : ℕ, f n) *
            ((∏' n : ℕ, f n) * (∏' n : ℕ, f n)))) := by rw [h2, h3, h4, h5p]
      _ = (∏' n : ℕ, f n) ^ 5 := by ring
  have hrem :
      ((∏ r ∈ Finset.range 4, ∏' n : ℕ,
          if 5 ∣ (5 * n + r + 1) then (1 - (X : K⟦X⟧) ^ (5 * n + r + 1)) ^ 5
          else 1 - (X : K⟦X⟧) ^ (5 * (5 * n + r + 1))) *
        expand 25 (NeZero.ne 25) (pentagonalSeries K)) =
      expand 5 (NeZero.ne 5) (pentagonalSeries K) := by
    have hr_lt4 : ∀ r ∈ Finset.range 4,
        (∏' n : ℕ,
          if 5 ∣ (5 * n + r + 1) then (1 - (X : K⟦X⟧) ^ (5 * n + r + 1)) ^ 5
          else 1 - (X : K⟦X⟧) ^ (5 * (5 * n + r + 1))) =
        ∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (5 * (5 * n + r + 1))) := by
      intro r hr
      have hrlt := Finset.mem_range.mp hr
      refine tprod_congr fun n ↦ ?_
      rw [ite_eq_right (by omega)]
    rw [Finset.prod_congr rfl hr_lt4, expand_pentagonalSeries_eq_tprod (NeZero.ne 25),
      expand_pentagonalSeries_eq_tprod (NeZero.ne 5)]
    have hexp25 : (∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (25 * (n + 1)))) =
        ∏' n : ℕ, (1 - (X : K⟦X⟧) ^ (5 * (5 * n + 4 + 1))) :=
      tprod_congr fun n ↦ by congr 2; omega
    rw [hexp25, ← Finset.prod_range_succ]
    exact (tprod_eq_prod_range_tprod_mul_add (g := fun i : ℕ ↦ 1 - (X : K⟦X⟧) ^ (5 * (i + 1)))
      (by decide : 5 ≠ 0) fun d ↦
      ⟨d, fun i hi ↦ by
        rw [sub_sub_cancel_left, dvd_neg]; exact pow_dvd_pow _ (by omega)⟩).symm
  rw [Finset.prod_range_succ, hr4]
  calc ((∏ r ∈ Finset.range 4, ∏' n : ℕ,
          if 5 ∣ (5 * n + r + 1) then (1 - (X : K⟦X⟧) ^ (5 * n + r + 1)) ^ 5
          else 1 - (X : K⟦X⟧) ^ (5 * (5 * n + r + 1))) *
        expand 5 (NeZero.ne 5) (pentagonalSeries K) ^ 5) *
        expand 25 (NeZero.ne 25) (pentagonalSeries K)
      = ((∏ r ∈ Finset.range 4, ∏' n : ℕ,
            if 5 ∣ (5 * n + r + 1) then (1 - (X : K⟦X⟧) ^ (5 * n + r + 1)) ^ 5
            else 1 - (X : K⟦X⟧) ^ (5 * (5 * n + r + 1))) *
          expand 25 (NeZero.ne 25) (pentagonalSeries K)) *
          expand 5 (NeZero.ne 5) (pentagonalSeries K) ^ 5 := by ring
    _ = expand 5 (NeZero.ne 5) (pentagonalSeries K) ^ 6 := by rw [hrem]; ring

private lemma expand_injective_five {R : Type*} [CommRing R] :
    Function.Injective (expand 5 (NeZero.ne 5) : R⟦X⟧ → R⟦X⟧) := by
  intro f g h; ext n
  have h5 := congrArg (coeff (5 * n)) h
  simpa only [coeff_expand_mul] using h5

private lemma expand_five_ringInverse {R : Type*} [CommRing R] {u : R⟦X⟧} (hu : IsUnit u) :
    expand 5 (NeZero.ne 5) (Ring.inverse u) = Ring.inverse (expand 5 (NeZero.ne 5) u) := by
  have hu5 : IsUnit (expand 5 (NeZero.ne 5) u) := (expand 5 (NeZero.ne 5)).isUnit_map hu
  refine hu5.mul_left_cancel ?_
  have h := congrArg (expand 5 (NeZero.ne 5)) (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  rwa [Ring.mul_inverse_cancel _ hu5]

private lemma pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six_of_primitive
    {K : Type*} [Field K] {ζ : K} (h5 : ζ ^ 5 = 1)
    (hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0) :
    pentagonalSeries K ^ 6 *
        Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries K)) ^ 6 =
      Ring.inverse (rogersRamanujan K) ^ 5 - 11 * X -
        X ^ 2 * rogersRamanujan K ^ 5 := by
  have hsum : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    simpa using hprim 1 (by decide)
  set E1 := pentagonalSeries K
  set E5 := expand 5 (NeZero.ne 5) E1
  set E25 := expand 25 (NeZero.ne 25) E1
  set U := rogersRamanujanFive K
  have h5_res : ∀ k : ℕ, rescale (ζ ^ k) E1 =
      E25 * (Ring.inverse U - PowerSeries.C (ζ ^ k) * X -
        PowerSeries.C (ζ ^ (2 * k)) * (X ^ 2 * U)) := by
    intro k
    have hbase := congrArg (rescale (ζ ^ k)) (pentagonalSeries_eq_expand_twentyFive_mul K)
    have hE25_res : rescale (ζ ^ k) E25 = E25 := by
      ext d; rw [coeff_rescale]
      by_cases h25 : 25 ∣ d
      · obtain ⟨q, rfl⟩ := h25
        have hpow : (ζ ^ k) ^ (25 * q) = 1 := by
          rw [← pow_mul, show k * (25 * q) = 5 * (k * (5 * q)) by ring, pow_mul,
            h5, one_pow]
        rw [hpow, one_mul]
      · simp [E25, coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ h25]
    have hU_res : rescale (ζ ^ k) U = U := by
      ext d; rw [coeff_rescale]
      by_cases h5d : 5 ∣ d
      · obtain ⟨q, rfl⟩ := h5d
        have hpow : (ζ ^ k) ^ (5 * q) = 1 := by
          rw [← pow_mul, show k * (5 * q) = 5 * (k * q) by ring, pow_mul,
            h5, one_pow]
        rw [hpow, one_mul]
      · dsimp only [U]
        rw [rogersRamanujanFive_def, coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d, mul_zero]
    have hX2_res : rescale (ζ ^ k) ((X : K⟦X⟧) ^ 2) = PowerSeries.C (ζ ^ (2 * k)) * X ^ 2 := by
      rw [map_pow, rescale_X, mul_pow, ← map_pow, ← pow_mul, mul_comm k 2]
    rw [map_mul, map_sub, map_sub, map_mul,
      map_ringInverse_of_ringHom (rescale (ζ ^ k)) (isUnit_rogersRamanujanFive K),
      rescale_X, hX2_res] at hbase
    change rescale (ζ ^ k) E1 =
      rescale (ζ ^ k) E25 * (Ring.inverse (rescale (ζ ^ k) U) - PowerSeries.C (ζ ^ k) * X -
        PowerSeries.C (ζ ^ (2 * k)) * X ^ 2 * rescale (ζ ^ k) U) at hbase
    rw [hE25_res, hU_res] at hbase
    calc rescale (ζ ^ k) E1
        = E25 * (Ring.inverse U - PowerSeries.C (ζ ^ k) * X -
            PowerSeries.C (ζ ^ (2 * k)) * X ^ 2 * U) := hbase
      _ = E25 * (Ring.inverse U - PowerSeries.C (ζ ^ k) * X -
            PowerSeries.C (ζ ^ (2 * k)) * (X ^ 2 * U)) := by ring
  have hprod_k :
      (∏ k ∈ Finset.range 5, rescale (ζ ^ k) E1) =
        E25 ^ 5 * (Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5) := by
    simp_rw [h5_res]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      primitive_fifth_five_term_prod h5 hsum (Ring.inverse U) X (X ^ 2 * U)]
    have huU' : Ring.inverse U * U = 1 := Ring.inverse_mul_cancel _ (isUnit_rogersRamanujanFive K)
    congr 1
    calc Ring.inverse U ^ 5 - X ^ 5 - (X ^ 2 * U) ^ 5 -
          5 * Ring.inverse U ^ 2 * X * (X ^ 2 * U) ^ 2 -
          5 * Ring.inverse U * X ^ 3 * (X ^ 2 * U)
        = Ring.inverse U ^ 5 - X ^ 5 - X ^ 10 * U ^ 5 -
            5 * X ^ 5 * (Ring.inverse U * U) ^ 2 -
            5 * X ^ 5 * (Ring.inverse U * U) := by ring
      _ = Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5 := by rw [huU', one_pow, mul_one]; ring
  have hnorm := prod_rescale_primitive_fifth_pentagonalSeries h5 hprim
  change (∏ k ∈ Finset.range 5, rescale (ζ ^ k) E1) * E25 = E5 ^ 6 at hnorm
  rw [hprod_k] at hnorm
  have hE25_6 : E25 ^ 6 * (Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5) = E5 ^ 6 := by
    calc E25 ^ 6 * (Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5)
        = E25 ^ 5 * (Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5) * E25 := by ring
      _ = E5 ^ 6 := hnorm
  have hexp5_eq :
      expand 5 (NeZero.ne 5)
          (E1 ^ 6 * Ring.inverse E5 ^ 6) =
        expand 5 (NeZero.ne 5)
          (Ring.inverse (rogersRamanujan K) ^ 5 - 11 * X -
            X ^ 2 * rogersRamanujan K ^ 5) := by
    have hE25_def : E25 = expand 5 (NeZero.ne 5) E5 := by
      ext d; by_cases h5d : 5 ∣ d
      · obtain ⟨q, rfl⟩ := h5d
        change coeff (5 * q) (expand 25 (NeZero.ne 25) E1) =
          coeff (5 * q) (expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) E1))
        rw [coeff_expand_mul]
        by_cases h5q : 5 ∣ q
        · obtain ⟨r, rfl⟩ := h5q
          rw [show 5 * (5 * r) = 25 * r by ring, coeff_expand_mul, coeff_expand_mul]
        · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
            coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
      · change coeff d (expand 25 (NeZero.ne 25) E1) =
          coeff d (expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) E1))
        rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
          coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5d ⟨5 * r, by omega⟩]
    rw [map_mul, map_pow, map_pow,
      expand_five_ringInverse (isUnit_expand_pentagonalSeries K (NeZero.ne 5)),
      ← show E5 = expand 5 (NeZero.ne 5) E1 from rfl,
      ← hE25_def, map_sub, map_sub, map_pow,
      expand_five_ringInverse (isUnit_rogersRamanujan K),
      ← show U = expand 5 (NeZero.ne 5) (rogersRamanujan K) from rfl,
      map_mul, map_ofNat, expand_X, map_mul, map_pow, expand_X, map_pow]
    have huE25 : IsUnit (E25 ^ 6) := (isUnit_expand_pentagonalSeries K (NeZero.ne 25)).pow 6
    refine huE25.mul_left_cancel ?_
    calc E25 ^ 6 * (E5 ^ 6 * Ring.inverse E25 ^ 6)
        = (E25 * Ring.inverse E25) ^ 6 * E5 ^ 6 := by ring
      _ = E5 ^ 6 := by
          rw [Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries K (NeZero.ne 25)),
            one_pow, one_mul]
      _ = E25 ^ 6 * (Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5) := hE25_6.symm
      _ = E25 ^ 6 * (Ring.inverse U ^ 5 - 11 * X ^ 5 - (X ^ 5) ^ 2 * U ^ 5) := by
          rw [← pow_mul, show 5 * 2 = 10 by decide]
  exact expand_injective_five hexp5_eq

private lemma pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six_rat :
    pentagonalSeries ℚ ^ 6 *
        Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries ℚ)) ^ 6 =
      Ring.inverse (rogersRamanujan ℚ) ^ 5 - 11 * X -
        X ^ 2 * rogersRamanujan ℚ ^ 5 := by
  have : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  let ζ : CyclotomicField 5 ℚ := IsCyclotomicExtension.zeta 5 ℚ (CyclotomicField 5 ℚ)
  have hζ : IsPrimitiveRoot ζ 5 := IsCyclotomicExtension.zeta_spec 5 ℚ (CyclotomicField 5 ℚ)
  let φ : ℚ →+* CyclotomicField 5 ℚ := algebraMap ℚ (CyclotomicField 5 ℚ)
  have hinj : Function.Injective (map φ : ℚ⟦X⟧ →+* (CyclotomicField 5 ℚ)⟦X⟧) :=
    PowerSeries.map_injective φ (RingHom.injective φ)
  apply hinj
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_X,
    map_ringInverse_eq φ (isUnit_expand_pentagonalSeries ℚ (NeZero.ne 5)),
    map_ringInverse_eq φ (isUnit_rogersRamanujan ℚ),
    map_expand, map_pentagonalSeries_aux, map_rogersRamanujan ℚ φ]
  refine pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six_of_primitive
    hζ.pow_eq_one fun m hm ↦ ?_
  have hprim_m : IsPrimitiveRoot (ζ ^ m) 5 :=
    hζ.pow_of_coprime m ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm).symm
  have h := hprim_m.geom_sum_eq_zero (by decide : 1 < 5)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [← pow_mul, mul_comm m, pow_zero, one_mul] at h
  linear_combination h

/-- **Cyclotomic $5$-norm identity**: over any commutative ring `R`,
$$E(X)^6 E(X^5)^{-6} = R(X)^{-5} - 11 X - X^2 R(X)^5.$$ -/
theorem pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six (R : Type*) [CommRing R] :
    pentagonalSeries R ^ 6 *
        Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ 6 =
      Ring.inverse (rogersRamanujan R) ^ 5 - 11 * X -
        X ^ 2 * rogersRamanujan R ^ 5 := by
  have hint :
      pentagonalSeries ℤ ^ 6 *
          Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries ℤ)) ^ 6 =
        Ring.inverse (rogersRamanujan ℤ) ^ 5 - 11 * X -
          X ^ 2 * rogersRamanujan ℤ ^ 5 := by
    apply PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_X,
      map_ringInverse_eq (Int.castRingHom ℚ) (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5)),
      map_ringInverse_eq (Int.castRingHom ℚ) (isUnit_rogersRamanujan ℤ),
      map_expand, map_pentagonalSeries_aux, map_rogersRamanujan ℤ (Int.castRingHom ℚ)]
    exact pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six_rat
  have hmap := congrArg (map (Int.castRingHom R)) hint
  simp only [map_sub, map_mul, map_pow, map_ofNat, map_X,
    map_ringInverse_eq (Int.castRingHom R) (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 5)),
    map_ringInverse_eq (Int.castRingHom R) (isUnit_rogersRamanujan ℤ),
    map_expand, map_pentagonalSeries_aux, map_rogersRamanujan ℤ (Int.castRingHom R)] at hmap
  exact hmap

end CyclotomicNorm

/-! ### Part 4: Polynomial $5$-Dissections of $E(X)^{-1}$, $E(X^2)$, $\gamma$, and $\delta$ -/

section PolynomialFiveDissections

variable (R : Type*) [CommRing R]

/-- The polynomial $5$-dissection factor of $E(X)^{-1}$ in terms of $U = R(X^5)$. -/
noncomputable def invPentagonalPoly : R⟦X⟧ :=
  let U := rogersRamanujanFive R
  Ring.inverse U ^ 4 *
    (1 + X * U + 2 * X ^ 2 * U ^ 2 + 3 * X ^ 3 * U ^ 3 + 5 * X ^ 4 * U ^ 4 -
      3 * X ^ 5 * U ^ 5 + 2 * X ^ 6 * U ^ 6 - X ^ 7 * U ^ 7 + X ^ 8 * U ^ 8)

/-- Definitional unfolding of `invPentagonalPoly`. -/
theorem invPentagonalPoly_def :
    invPentagonalPoly R =
      let U := rogersRamanujanFive R
      Ring.inverse U ^ 4 *
        (1 + X * U + 2 * X ^ 2 * U ^ 2 + 3 * X ^ 3 * U ^ 3 + 5 * X ^ 4 * U ^ 4 -
          3 * X ^ 5 * U ^ 5 + 2 * X ^ 6 * U ^ 6 - X ^ 7 * U ^ 7 + X ^ 8 * U ^ 8) := rfl

/-- Polynomial $5$-dissection of $E(X)^{-1}$:
$$E(X)^{-1} = E(X^{25})^5 E(X^5)^{-6} \cdot \mathrm{invPentagonalPoly}(X).$$ -/
theorem ringInverse_pentagonalSeries_eq_poly_mul :
    Ring.inverse (pentagonalSeries R) =
      expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ 5 *
        Ring.inverse (expand 5 (NeZero.ne 5) (pentagonalSeries R)) ^ 6 *
        invPentagonalPoly R := by
  set E1 := pentagonalSeries R
  set E5 := expand 5 (NeZero.ne 5) E1
  set E25 := expand 25 (NeZero.ne 25) E1
  set U := rogersRamanujanFive R
  have hpoly :
      (Ring.inverse U - X - X ^ 2 * U) * invPentagonalPoly R =
        Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5 := by
    rw [invPentagonalPoly_def]
    dsimp only [U]
    set u := rogersRamanujanFive R
    set ui := Ring.inverse u
    have hui : ui * u = 1 := Ring.inverse_mul_cancel _ (isUnit_rogersRamanujanFive R)
    have h1 : (ui - X - X ^ 2 * u) * ui ^ 4 = ui ^ 5 * (1 - X * u - X ^ 2 * u ^ 2) := by
      linear_combination (X * ui ^ 4 + X ^ 2 * ui ^ 4 * u) * hui
    calc (ui - X - X ^ 2 * u) *
          (ui ^ 4 * (1 + X * u + 2 * X ^ 2 * u ^ 2 + 3 * X ^ 3 * u ^ 3 + 5 * X ^ 4 * u ^ 4 -
            3 * X ^ 5 * u ^ 5 + 2 * X ^ 6 * u ^ 6 - X ^ 7 * u ^ 7 + X ^ 8 * u ^ 8))
        = (ui ^ 5 * (1 - X * u - X ^ 2 * u ^ 2)) *
            (1 + X * u + 2 * X ^ 2 * u ^ 2 + 3 * X ^ 3 * u ^ 3 + 5 * X ^ 4 * u ^ 4 -
              3 * X ^ 5 * u ^ 5 + 2 * X ^ 6 * u ^ 6 - X ^ 7 * u ^ 7 + X ^ 8 * u ^ 8) := by
          rw [← mul_assoc, h1]
      _ = ui ^ 5 * (1 - 11 * X ^ 5 * u ^ 5 - X ^ 10 * u ^ 10) := by ring
      _ = ui ^ 5 - 11 * X ^ 5 * (ui * u) ^ 5 - X ^ 10 * u ^ 5 * (ui * u) ^ 5 := by ring
      _ = ui ^ 5 - 11 * X ^ 5 - X ^ 10 * u ^ 5 := by rw [hui, one_pow, mul_one, mul_one]
  have hnorm5 :
      E5 ^ 6 * Ring.inverse E25 ^ 6 =
        Ring.inverse U ^ 5 - 11 * X ^ 5 - X ^ 10 * U ^ 5 := by
    have h5 := congrArg (expand 5 (NeZero.ne 5))
      (pentagonalSeries_pow_six_mul_ringInverse_expand_five_pow_six R)
    have hE25_eq : expand 5 (NeZero.ne 5) E5 = E25 := by
      ext d; by_cases h5d : 5 ∣ d
      · obtain ⟨q, rfl⟩ := h5d
        change coeff (5 * q) (expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) E1)) =
          coeff (5 * q) (expand 25 (NeZero.ne 25) E1)
        rw [coeff_expand_mul]
        by_cases h5q : 5 ∣ q
        · obtain ⟨r, rfl⟩ := h5q
          rw [show 5 * (5 * r) = 25 * r by ring, coeff_expand_mul, coeff_expand_mul]
        · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
            coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
      · change coeff d (expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) E1)) =
          coeff d (expand 25 (NeZero.ne 25) E1)
        rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
          coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5d ⟨5 * r, by omega⟩]
    rw [map_mul, map_pow, map_pow,
      expand_five_ringInverse (isUnit_expand_pentagonalSeries R (NeZero.ne 5)),
      ← show E5 = expand 5 (NeZero.ne 5) E1 from rfl, hE25_eq,
      map_sub, map_sub, map_pow, expand_five_ringInverse (isUnit_rogersRamanujan R),
      ← show U = expand 5 (NeZero.ne 5) (rogersRamanujan R) from rfl,
      map_mul, map_ofNat, expand_X, map_mul, map_pow, expand_X, map_pow,
      ← pow_mul, show 5 * 2 = 10 by decide] at h5
    exact h5
  refine (isUnit_pentagonalSeries R).mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ (isUnit_pentagonalSeries R)]
  symm
  calc E1 * (E25 ^ 5 * Ring.inverse E5 ^ 6 * invPentagonalPoly R)
      = pentagonalSeries R * (E25 ^ 5 * Ring.inverse E5 ^ 6 * invPentagonalPoly R) := rfl
    _ = (E25 * (Ring.inverse U - X - X ^ 2 * U)) *
          (E25 ^ 5 * Ring.inverse E5 ^ 6 * invPentagonalPoly R) := by
        rw [pentagonalSeries_eq_expand_twentyFive_mul R]
    _ = E25 ^ 6 * Ring.inverse E5 ^ 6 *
          ((Ring.inverse U - X - X ^ 2 * U) * invPentagonalPoly R) := by ring
    _ = E25 ^ 6 * Ring.inverse E5 ^ 6 * (E5 ^ 6 * Ring.inverse E25 ^ 6) := by
        rw [hpoly, ← hnorm5]
    _ = (E25 * Ring.inverse E25) ^ 6 * (E5 * Ring.inverse E5) ^ 6 := by ring
    _ = 1 := by
        rw [Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 25)),
          Ring.mul_inverse_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 5)),
          one_pow, mul_one]

/-- Polynomial $5$-dissection of $E(X^2)$:
$$E(X^2) = E(X^{50}) \left(R(X^{10})^{-1} - X^2 - X^4 R(X^{10})\right).$$ -/
theorem expand_two_pentagonalSeries_eq_expand_fifty_mul :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      expand 50 (NeZero.ne 50) (pentagonalSeries R) *
        (Ring.inverse (expand 10 (NeZero.ne 10) (rogersRamanujan R)) - X ^ 2 -
          X ^ 4 * expand 10 (NeZero.ne 10) (rogersRamanujan R)) := by
  have h2 := congrArg (expand 2 (NeZero.ne 2)) (pentagonalSeries_eq_expand_twentyFive_mul R)
  have hexp50 : expand 2 (NeZero.ne 2) (expand 25 (NeZero.ne 25) (pentagonalSeries R)) =
      expand 50 (NeZero.ne 50) (pentagonalSeries R) := by
    ext d; by_cases h2d : 2 ∣ d
    · obtain ⟨q, rfl⟩ := h2d
      rw [coeff_expand_mul]
      by_cases h25q : 25 ∣ q
      · obtain ⟨r, rfl⟩ := h25q
        rw [show 2 * (25 * r) = 50 * r by ring, coeff_expand_mul, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ h25q,
          coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h25q ⟨r, by omega⟩]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2d,
        coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h2d ⟨25 * r, by omega⟩]
  have hexp10 : expand 2 (NeZero.ne 2) (rogersRamanujanFive R) =
      expand 10 (NeZero.ne 10) (rogersRamanujan R) := by
    ext d; by_cases h2d : 2 ∣ d
    · obtain ⟨q, rfl⟩ := h2d
      rw [rogersRamanujanFive_def, coeff_expand_mul]
      by_cases h5q : 5 ∣ q
      · obtain ⟨r, rfl⟩ := h5q
        rw [show 2 * (5 * r) = 10 * r by ring, coeff_expand_mul, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
          coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2d,
        coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h2d ⟨5 * r, by omega⟩]
  have hinv10 : expand 2 (NeZero.ne 2) (Ring.inverse (rogersRamanujanFive R)) =
      Ring.inverse (expand 10 (NeZero.ne 10) (rogersRamanujan R)) := by
    have hu10 : IsUnit (expand 10 (NeZero.ne 10) (rogersRamanujan R)) :=
      (expand 10 (NeZero.ne 10)).isUnit_map (isUnit_rogersRamanujan R)
    refine hu10.mul_left_cancel ?_
    have h1 := congrArg (expand 2 (NeZero.ne 2))
      (Ring.mul_inverse_cancel _ (isUnit_rogersRamanujanFive R))
    rw [map_mul, hexp10, map_one] at h1
    rwa [Ring.mul_inverse_cancel _ hu10]
  rw [map_mul, hexp50, map_sub, map_sub, hinv10, expand_X, map_mul, map_pow, expand_X,
    hexp10, ← pow_mul, show 2 * 2 = 4 by decide] at h2
  exact h2

/-- Factorization $\gamma(X) = \delta(X^5) (R(X^5)^{-1} - X - X^2 R(X^5))^2$. -/
theorem tangGamma_eq_expand_five_mul :
    tangGamma R =
      expand 5 (NeZero.ne 5) (tangDelta R) *
        (Ring.inverse (rogersRamanujanFive R) - X - X ^ 2 * rogersRamanujanFive R) ^ 2 := by
  have hexp10 : expand 5 (NeZero.ne 5) (expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      expand 10 (NeZero.ne 10) (pentagonalSeries R) := by
    ext d; by_cases h5d : 5 ∣ d
    · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
      by_cases h2q : 2 ∣ q
      · obtain ⟨r, rfl⟩ := h2q
        rw [show 5 * (2 * r) = 10 * r by ring, coeff_expand_mul, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2q,
          coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h2q ⟨r, by omega⟩]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
        coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h5d ⟨2 * r, by omega⟩]
  have hexp25 : expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) (pentagonalSeries R)) =
      expand 25 (NeZero.ne 25) (pentagonalSeries R) := by
    ext d; by_cases h5d : 5 ∣ d
    · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
      by_cases h5q : 5 ∣ q
      · obtain ⟨r, rfl⟩ := h5q
        rw [show 5 * (5 * r) = 25 * r by ring, coeff_expand_mul, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
          coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
        coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5d ⟨5 * r, by omega⟩]
  have hexp5 : expand 5 (NeZero.ne 5) (tangDelta R) =
      expand 10 (NeZero.ne 10) (pentagonalSeries R) *
        expand 25 (NeZero.ne 25) (pentagonalSeries R) ^ 2 := by
    rw [tangDelta_def, map_mul, map_pow, hexp10, hexp25]
  rw [tangGamma_def, hexp5]
  nth_rw 1 [pentagonalSeries_eq_expand_twentyFive_mul R]
  set E10 := expand 10 (NeZero.ne 10) (pentagonalSeries R)
  set E25 := expand 25 (NeZero.ne 25) (pentagonalSeries R)
  set P1 := Ring.inverse (rogersRamanujanFive R) - X - X ^ 2 * rogersRamanujanFive R
  ring

/-- Factorization $\delta(X) = \gamma(X^5) (R(X^{10})^{-1} - X^2 - X^4 R(X^{10}))$. -/
theorem tangDelta_eq_expand_five_mul :
    tangDelta R =
      expand 5 (NeZero.ne 5) (tangGamma R) *
        (Ring.inverse (expand 10 (NeZero.ne 10) (rogersRamanujan R)) - X ^ 2 -
          X ^ 4 * expand 10 (NeZero.ne 10) (rogersRamanujan R)) := by
  have hexp50 : expand 5 (NeZero.ne 5) (expand 10 (NeZero.ne 10) (pentagonalSeries R)) =
      expand 50 (NeZero.ne 50) (pentagonalSeries R) := by
    ext d; by_cases h5d : 5 ∣ d
    · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
      by_cases h10q : 10 ∣ q
      · obtain ⟨r, rfl⟩ := h10q
        rw [show 5 * (10 * r) = 50 * r by ring, coeff_expand_mul, coeff_expand_mul]
      · rw [coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ h10q,
          coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h10q ⟨r, by omega⟩]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
        coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h5d ⟨10 * r, by omega⟩]
  have hexp5 : expand 5 (NeZero.ne 5) (tangGamma R) =
      expand 5 (NeZero.ne 5) (pentagonalSeries R) ^ 2 *
        expand 50 (NeZero.ne 50) (pentagonalSeries R) := by
    rw [tangGamma_def, map_mul, map_pow, hexp50]
  rw [tangDelta_def, expand_two_pentagonalSeries_eq_expand_fifty_mul R, hexp5]
  set E5 := expand 5 (NeZero.ne 5) (pentagonalSeries R)
  set E50 := expand 50 (NeZero.ne 50) (pentagonalSeries R)
  set P2 := Ring.inverse (expand 10 (NeZero.ne 10) (rogersRamanujan R)) - X ^ 2 -
    X ^ 4 * expand 10 (NeZero.ne 10) (rogersRamanujan R)
  ring

end PolynomialFiveDissections

end Papers.arxiv_2201_01642
