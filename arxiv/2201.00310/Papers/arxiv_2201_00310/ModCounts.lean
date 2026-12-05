module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Richa Sharma, "On a
   family of elliptic curves of rank at least $2$", arXiv:2201.00310,
   https://arxiv.org/abs/2201.00310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2201_00310.Curve
public import Papers.arxiv_2201_00310.ReductionRank

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount

/-!
# Good Reduction and Finite-Field Point Counts for `C_m`

This module formalizes Section 4 of `arXiv:2201.00310v1`: good reduction of `familyCurve m p q`
at primes `ℓ ∈ {5, 7, 17, 19}` (using the non-square criterion for `3` modulo `ℓ`), exact
point counts of `familyCurveMod m p q ℓ` over `ZMod ℓ`, and the resulting divisibility bounds on
`Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point)`.

In the `p = 5, q = 7` case, combining the reduction modulo `17` with the reduction modulo `19`
eliminates `19` from the candidate torsion orders without invoking Mazur's torsion theorem.

## Main declarations

* `not_dvd_familyCurve_Δ_of_not_isSquare_three`, `not_five_dvd_familyCurve_Δ`,
  `not_seven_dvd_familyCurve_Δ`, `not_seventeen_dvd_familyCurve_Δ`,
  `not_nineteen_dvd_familyCurve_Δ`
* `isElliptic_familyCurveMod`, `natCard_familyCurveMod_eq`
* `card_familyCurveMod_five_mem`, `card_familyCurveMod_seven_mem`,
  `card_familyCurveMod_seventeen_mem`, `card_familyCurveMod_nineteen_mem`
* `card_torsion_dvd_of_ne_five`, `card_torsion_mem_of_ne_five`,
  `card_torsion_dvd_of_five_ne_seven`, `card_torsion_mem_of_five_ne_seven`,
  `card_torsion_dvd_seventeen_of_five_seven`, `card_torsion_dvd_nineteen_of_five_seven`,
  `card_torsion_mem_of_five_seven`, `prime_dvd_card_torsion_mem_of_five_seven`

Formalizes `arXiv:2201.00310v1` Section 4 (Cases (I) and (II), together with the auxiliary
reduction modulo `19` in Case (II)(b')).
-/

public section

namespace Papers.arxiv_2201_00310

section GoodReduction

/-- If `ℓ` is an odd prime `≠ 3` dividing neither `p` nor `q`, and `3` is not a square modulo
`ℓ`, then `ℓ` does not divide the discriminant of `familyCurve m p q`. -/
theorem not_dvd_familyCurve_Δ_of_not_isSquare_three {m p q : ℤ} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) (hℓp : ¬ (ℓ : ℤ) ∣ p) (hℓq : ¬ (ℓ : ℤ) ∣ q)
    (h3 : ¬ IsSquare (3 : ZMod ℓ)) :
    ¬ (ℓ : ℤ) ∣ (familyCurve m p q).Δ := by
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  intro hdvd
  rw [familyCurve_Δ] at hdvd
  have hmod : ((16 * (4 * m ^ 6 - 27 * p ^ 4 * q ^ 4) : ℤ) : ZMod ℓ) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hdvd
  push_cast at hmod
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have hd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h
    exact hℓ2 (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hℓ.ne_one)
  have h3_ne : (3 : ZMod ℓ) ≠ 0 := by
    intro h
    have hd : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h
    exact hℓ3 (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hℓ.ne_one)
  have hp_ne : (p : ZMod ℓ) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd p ℓ).mp hℓp
  have hq_ne : (q : ZMod ℓ) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd q ℓ).mp hℓq
  have h16 : (16 : ZMod ℓ) ≠ 0 := by
    rw [show (16 : ZMod ℓ) = (2 : ZMod ℓ) ^ 4 by norm_num]
    exact pow_ne_zero 4 h2
  have hpoly : 4 * (m : ZMod ℓ) ^ 6 - 27 * (p : ZMod ℓ) ^ 4 * (q : ZMod ℓ) ^ 4 = 0 :=
    (mul_eq_zero.mp hmod).resolve_left h16
  let u : ZMod ℓ := 3 * (p : ZMod ℓ) ^ 2 * (q : ZMod ℓ) ^ 2
  have hu : u ≠ 0 :=
    mul_ne_zero (mul_ne_zero h3_ne (pow_ne_zero 2 hp_ne)) (pow_ne_zero 2 hq_ne)
  apply h3
  refine ⟨2 * (m : ZMod ℓ) ^ 3 * u⁻¹, ?_⟩
  have hsq : (2 * (m : ZMod ℓ) ^ 3) ^ 2 = 3 * u ^ 2 := by
    dsimp [u]
    linear_combination hpoly
  calc
    (3 : ZMod ℓ) = (3 * u ^ 2) * (u ^ 2)⁻¹ := by
      rw [mul_inv_cancel_right₀ (pow_ne_zero 2 hu)]
    _ = (2 * (m : ZMod ℓ) ^ 3) ^ 2 * (u ^ 2)⁻¹ := by rw [hsq]
    _ = (2 * (m : ZMod ℓ) ^ 3 * u⁻¹) * (2 * (m : ZMod ℓ) ^ 3 * u⁻¹) := by
      rw [← inv_pow]
      ring

private lemma not_prime_cast_dvd_of_ne {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime)
    (hne : p ≠ ℓ) : ¬ (ℓ : ℤ) ∣ (p : ℤ) := by
  intro h
  have hnat : ℓ ∣ p := Int.natCast_dvd_natCast.mp h
  exact hne (((Nat.dvd_prime hp).mp hnat).resolve_left hℓ.ne_one).symm

private lemma not_isSquare_three_of_forall {ℓ : ℕ}
    (h : ∀ x : ZMod ℓ, x * x ≠ 3) : ¬ IsSquare (3 : ZMod ℓ) := by
  rintro ⟨r, hr⟩
  exact h r hr.symm

private lemma not_isSquare_three_five : ¬ IsSquare (3 : ZMod 5) :=
  not_isSquare_three_of_forall (by decide)

private lemma not_isSquare_three_seven : ¬ IsSquare (3 : ZMod 7) :=
  not_isSquare_three_of_forall (by decide)

private lemma not_isSquare_three_seventeen : ¬ IsSquare (3 : ZMod 17) :=
  not_isSquare_three_of_forall (by decide)

private lemma not_isSquare_three_nineteen : ¬ IsSquare (3 : ZMod 19) :=
  not_isSquare_three_of_forall (by decide)

/-- If `p` and `q` are primes distinct from `5`, then `5` does not divide
`(familyCurve m p q).Δ`. -/
theorem not_five_dvd_familyCurve_Δ (m : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) :
    ¬ (5 : ℤ) ∣ (familyCurve m p q).Δ :=
  not_dvd_familyCurve_Δ_of_not_isSquare_three Nat.prime_five (by decide) (by decide)
    (not_prime_cast_dvd_of_ne Nat.prime_five hp hp5)
    (not_prime_cast_dvd_of_ne Nat.prime_five hq hq5)
    not_isSquare_three_five

/-- If `p = 5` and `q` is a prime distinct from `7`, then `7` does not divide
`(familyCurve m p q).Δ`. -/
theorem not_seven_dvd_familyCurve_Δ (m : ℤ) {p q : ℕ} (hp5 : p = 5) (hq : q.Prime)
    (hq7 : q ≠ 7) :
    ¬ (7 : ℤ) ∣ (familyCurve m p q).Δ := by
  subst hp5
  exact not_dvd_familyCurve_Δ_of_not_isSquare_three (by decide) (by decide) (by decide)
    (by decide) (not_prime_cast_dvd_of_ne (by decide) hq hq7) not_isSquare_three_seven

/-- If `p = 5` and `q = 7`, then `17` does not divide `(familyCurve m p q).Δ`. -/
theorem not_seventeen_dvd_familyCurve_Δ (m : ℤ) {p q : ℕ} (hp5 : p = 5) (hq7 : q = 7) :
    ¬ (17 : ℤ) ∣ (familyCurve m p q).Δ := by
  subst hp5 hq7
  exact not_dvd_familyCurve_Δ_of_not_isSquare_three (by decide) (by decide) (by decide)
    (by decide) (by decide) not_isSquare_three_seventeen

/-- If `p = 5` and `q = 7`, then `19` does not divide `(familyCurve m p q).Δ`. -/
theorem not_nineteen_dvd_familyCurve_Δ (m : ℤ) {p q : ℕ} (hp5 : p = 5) (hq7 : q = 7) :
    ¬ (19 : ℤ) ∣ (familyCurve m p q).Δ := by
  subst hp5 hq7
  exact not_dvd_familyCurve_Δ_of_not_isSquare_three (by decide) (by decide) (by decide)
    (by decide) (by decide) not_isSquare_three_nineteen

end GoodReduction

section PointCounts

/-- If a prime `ℓ` does not divide `(familyCurve m p q).Δ`, then `familyCurveMod m p q ℓ` is an
elliptic curve over `ZMod ℓ`. -/
theorem isElliptic_familyCurveMod {m p q : ℤ} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hΔ : ¬ (ℓ : ℤ) ∣ (familyCurve m p q).Δ) :
    (familyCurveMod m p q ℓ).IsElliptic := by
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, familyCurveMod_def,
    WeierstrassCurve.map_Δ, Int.coe_castRingHom]
  intro h0
  exact hΔ ((ZMod.intCast_zmod_eq_zero_iff_dvd (familyCurve m p q).Δ ℓ).mp h0)

/-- Exact point-counting formula for `familyCurveMod m p q ℓ` at a prime `ℓ` of good
reduction. -/
theorem natCard_familyCurveMod_eq (m p q : ℤ) {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime)
    (hΔ : ¬ (ℓ : ℤ) ∣ (familyCurve m p q).Δ) :
    Nat.card (familyCurveMod m p q ℓ).toAffine.Point =
      1 + ∑ x : ZMod ℓ, (Finset.univ.filter fun y : ZMod ℓ ↦
        y ^ 2 = x ^ 3 - (m : ZMod ℓ) ^ 2 * x + ((p : ZMod ℓ) * (q : ZMod ℓ)) ^ 2).card := by
  have _ : Fact ℓ.Prime := ⟨hℓ⟩
  have _ : (familyCurveMod m p q ℓ).IsElliptic := isElliptic_familyCurveMod hℓ hΔ
  rw [← WeierstrassCurve.pointCount_eq_card_point, WeierstrassCurve.pointCount_def, add_comm]
  congr 1
  let e :
      { pt : ZMod ℓ × ZMod ℓ // (familyCurveMod m p q ℓ).toAffine.Equation pt.1 pt.2 } ≃
        Σ x : ZMod ℓ, { y : ZMod ℓ //
          y ^ 2 = x ^ 3 - (m : ZMod ℓ) ^ 2 * x + ((p : ZMod ℓ) * (q : ZMod ℓ)) ^ 2 } :=
    { toFun := fun pt ↦
        ⟨pt.1.1, ⟨pt.1.2, by
          have h := (equation_familyCurveMod_iff m p q ℓ pt.1.1 pt.1.2).mp pt.2
          simpa only [mul_pow] using h⟩⟩
      invFun := fun s ↦
        ⟨(s.1, s.2.1),
          (equation_familyCurveMod_iff m p q ℓ s.1 s.2.1).mpr
            (by simpa only [mul_pow] using s.2.2)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.card_subtype]

private lemma sum_zmod_eq_split {ℓ : ℕ} [NeZero ℓ] (k : ℕ) (hk : k ≤ ℓ)
    (f : ZMod ℓ → ℕ) :
    (∑ x : ZMod ℓ, f x) =
      (∑ i ∈ Finset.range k, f (i : ZMod ℓ)) +
        (∑ i ∈ Finset.Ico k ℓ, f (i : ZMod ℓ)) := by
  let e : Fin ℓ ≃ ZMod ℓ :=
    { toFun := fun i ↦ ((i : ℕ) : ZMod ℓ)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun i ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.2])
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  rw [← Fintype.sum_equiv e (fun i : Fin ℓ ↦ f ((i : ℕ) : ZMod ℓ)) f (fun _ ↦ rfl),
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ f (j : ZMod ℓ)),
    Finset.sum_range_add_sum_Ico _ hk]

private lemma zmod_ne_zero_of_prime_ne {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) (hne : p ≠ ℓ) :
    (p : ZMod ℓ) ≠ 0 := by
  intro h
  have hd : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp h
  exact hne (((Nat.dvd_prime hp).mp hd).resolve_left hℓ.ne_one).symm

/-- For primes `p, q ≠ 5`, the point count of `familyCurveMod m p q 5` belongs to
`{6, 8, 9}`. -/
theorem card_familyCurveMod_five_mem (m : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) :
    Nat.card (familyCurveMod m p q 5).toAffine.Point ∈ ({6, 8, 9} : Set ℕ) := by
  have hΔ := not_five_dvd_familyCurve_Δ m hp hq hp5 hq5
  rw [natCard_familyCurveMod_eq m p q Nat.prime_five hΔ]
  have hp_ne : (p : ZMod 5) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_five hp hp5
  have hq_ne : (q : ZMod 5) ≠ 0 := zmod_ne_zero_of_prime_ne Nat.prime_five hq hq5
  have hm_sq :
      (m : ZMod 5) ^ 2 = 0 ∨ (m : ZMod 5) ^ 2 = 1 ∨ (m : ZMod 5) ^ 2 = 4 := by
    generalize (m : ZMod 5) = a
    revert a
    decide
  have hsq_nz : ∀ x : ZMod 5, x ≠ 0 → x ^ 2 = 1 ∨ x ^ 2 = 4 := by decide
  have hpq_sq :
      (((p : ℤ) : ZMod 5) * ((q : ℤ) : ZMod 5)) ^ 2 = 1 ∨
        (((p : ℤ) : ZMod 5) * ((q : ℤ) : ZMod 5)) ^ 2 = 4 := by
    simp only [Int.cast_natCast, mul_pow]
    rcases hsq_nz (p : ZMod 5) hp_ne with hp' | hp' <;>
      rcases hsq_nz (q : ZMod 5) hq_ne with hq' | hq' <;>
      rw [hp', hq'] <;> decide
  rcases hm_sq with hm | hm | hm <;> rcases hpq_sq with hc | hc <;> rw [hm, hc]
  · have h :
        1 + ∑ x : ZMod 5, (Finset.univ.filter fun y : ZMod 5 ↦
          y ^ 2 = x ^ 3 - 0 * x + 1).card = 6 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 5, (Finset.univ.filter fun y : ZMod 5 ↦
          y ^ 2 = x ^ 3 - 0 * x + 4).card = 6 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 5, (Finset.univ.filter fun y : ZMod 5 ↦
          y ^ 2 = x ^ 3 - 1 * x + 1).card = 8 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 5, (Finset.univ.filter fun y : ZMod 5 ↦
          y ^ 2 = x ^ 3 - 1 * x + 4).card = 8 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 5, (Finset.univ.filter fun y : ZMod 5 ↦
          y ^ 2 = x ^ 3 - 4 * x + 1).card = 9 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 5, (Finset.univ.filter fun y : ZMod 5 ↦
          y ^ 2 = x ^ 3 - 4 * x + 4).card = 9 := by decide
    rw [h]; simp

/-- For `p = 5` and a prime `q ≠ 7`, the point count of `familyCurveMod m p q 7` belongs to
`{3, 9, 10, 12}`. -/
theorem card_familyCurveMod_seven_mem (m : ℤ) {p q : ℕ} (hp5 : p = 5) (hq : q.Prime)
    (hq7 : q ≠ 7) :
    Nat.card (familyCurveMod m p q 7).toAffine.Point ∈ ({3, 9, 10, 12} : Set ℕ) := by
  have hΔ := not_seven_dvd_familyCurve_Δ m hp5 hq hq7
  rw [natCard_familyCurveMod_eq m p q (by decide) hΔ]
  subst hp5
  have hq_ne : (q : ZMod 7) ≠ 0 := zmod_ne_zero_of_prime_ne (by decide) hq hq7
  have hm_sq :
      (m : ZMod 7) ^ 2 = 0 ∨ (m : ZMod 7) ^ 2 = 1 ∨
        (m : ZMod 7) ^ 2 = 2 ∨ (m : ZMod 7) ^ 2 = 4 := by
    generalize (m : ZMod 7) = a
    revert a
    decide
  have hsq_nz : ∀ x : ZMod 7, x ≠ 0 → x ^ 2 = 1 ∨ x ^ 2 = 2 ∨ x ^ 2 = 4 := by decide
  have hc :
      ((((5 : ℕ) : ℤ) : ZMod 7) * ((q : ℤ) : ZMod 7)) ^ 2 = 4 ∨
        ((((5 : ℕ) : ℤ) : ZMod 7) * ((q : ℤ) : ZMod 7)) ^ 2 = 1 ∨
        ((((5 : ℕ) : ℤ) : ZMod 7) * ((q : ℤ) : ZMod 7)) ^ 2 = 2 := by
    simp only [Int.cast_natCast, mul_pow, show ((5 : ℕ) : ZMod 7) ^ 2 = 4 by decide]
    rcases hsq_nz (q : ZMod 7) hq_ne with hq' | hq' | hq' <;> rw [hq']
    · left; decide
    · right; left; decide
    · right; right; decide
  rcases hm_sq with hm | hm | hm | hm <;> rcases hc with hc | hc | hc <;> rw [hm, hc]
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 0 * x + 4).card = 3 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 0 * x + 1).card = 12 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 0 * x + 2).card = 9 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 1 * x + 4).card = 10 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 1 * x + 1).card = 12 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 1 * x + 2).card = 9 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 2 * x + 4).card = 10 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 2 * x + 1).card = 12 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 2 * x + 2).card = 9 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 4 * x + 4).card = 10 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 4 * x + 1).card = 12 := by decide
    rw [h]; simp
  · have h :
        1 + ∑ x : ZMod 7, (Finset.univ.filter fun y : ZMod 7 ↦
          y ^ 2 = x ^ 3 - 4 * x + 2).card = 9 := by decide
    rw [h]; simp

private lemma mod17_count_eq (b : ZMod 17) (n₁ n₂ : ℕ)
    (h₁ : (∑ i ∈ Finset.range (9 : ℕ), (Finset.univ.filter fun y : ZMod 17 ↦
      y ^ 2 = (i : ZMod 17) ^ 3 - b * (i : ZMod 17) + 1).card) = n₁)
    (h₂ : (∑ i ∈ Finset.Ico (9 : ℕ) 17, (Finset.univ.filter fun y : ZMod 17 ↦
      y ^ 2 = (i : ZMod 17) ^ 3 - b * (i : ZMod 17) + 1).card) = n₂) :
    1 + ∑ x : ZMod 17, (Finset.univ.filter fun y : ZMod 17 ↦
      y ^ 2 = x ^ 3 - b * x + 1).card = 1 + n₁ + n₂ := by
  rw [sum_zmod_eq_split 9 (by norm_num), h₁, h₂, add_assoc]

/-- For `p = 5` and `q = 7`, the point count of `familyCurveMod m p q 17` belongs to
`{14, 16, 18, 19, 21, 24, 25}`. -/
theorem card_familyCurveMod_seventeen_mem (m : ℤ) {p q : ℕ} (hp5 : p = 5) (hq7 : q = 7) :
    Nat.card (familyCurveMod m p q 17).toAffine.Point ∈
      ({14, 16, 18, 19, 21, 24, 25} : Set ℕ) := by
  have hΔ := not_seventeen_dvd_familyCurve_Δ m hp5 hq7
  rw [natCard_familyCurveMod_eq m p q (by decide) hΔ]
  subst hp5 hq7
  have hc : ((((5 : ℕ) : ℤ) : ZMod 17) * (((7 : ℕ) : ℤ) : ZMod 17)) ^ 2 = 1 := by decide
  rw [hc]
  have hm_sq :
      (m : ZMod 17) ^ 2 = 0 ∨ (m : ZMod 17) ^ 2 = 1 ∨ (m : ZMod 17) ^ 2 = 2 ∨
        (m : ZMod 17) ^ 2 = 4 ∨ (m : ZMod 17) ^ 2 = 8 ∨ (m : ZMod 17) ^ 2 = 9 ∨
        (m : ZMod 17) ^ 2 = 13 ∨ (m : ZMod 17) ^ 2 = 15 ∨ (m : ZMod 17) ^ 2 = 16 := by
    generalize (m : ZMod 17) = a
    revert a
    decide
  rcases hm_sq with hm | hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm]
  · rw [mod17_count_eq 0 10 7 (by decide) (by decide)]; simp
  · rw [mod17_count_eq 1 8 5 (by decide) (by decide)]; simp
  · rw [mod17_count_eq 2 7 8 (by decide) (by decide)]; simp
  · rw [mod17_count_eq 4 12 12 (by decide) (by decide)]; simp
  · rw [mod17_count_eq 8 12 8 (by decide) (by decide)]; simp
  · rw [mod17_count_eq 9 12 6 (by decide) (by decide)]; simp
  · rw [mod17_count_eq 13 9 14 (by decide) (by decide)]; simp
  · rw [mod17_count_eq 15 14 9 (by decide) (by decide)]; simp
  · rw [mod17_count_eq 16 6 11 (by decide) (by decide)]; simp

private lemma mod19_count_eq (b : ZMod 19) (n₁ n₂ : ℕ)
    (h₁ : (∑ i ∈ Finset.range (10 : ℕ), (Finset.univ.filter fun y : ZMod 19 ↦
      y ^ 2 = (i : ZMod 19) ^ 3 - b * (i : ZMod 19) + 9).card) = n₁)
    (h₂ : (∑ i ∈ Finset.Ico (10 : ℕ) 19, (Finset.univ.filter fun y : ZMod 19 ↦
      y ^ 2 = (i : ZMod 19) ^ 3 - b * (i : ZMod 19) + 9).card) = n₂) :
    1 + ∑ x : ZMod 19, (Finset.univ.filter fun y : ZMod 19 ↦
      y ^ 2 = x ^ 3 - b * x + 9).card = 1 + n₁ + n₂ := by
  rw [sum_zmod_eq_split 10 (by norm_num), h₁, h₂, add_assoc]

/-- For `p = 5` and `q = 7`, the point count of `familyCurveMod m p q 19` belongs to
`{16, 21, 23, 24}`. -/
theorem card_familyCurveMod_nineteen_mem (m : ℤ) {p q : ℕ} (hp5 : p = 5) (hq7 : q = 7) :
    Nat.card (familyCurveMod m p q 19).toAffine.Point ∈ ({16, 21, 23, 24} : Set ℕ) := by
  have hΔ := not_nineteen_dvd_familyCurve_Δ m hp5 hq7
  rw [natCard_familyCurveMod_eq m p q (by decide) hΔ]
  subst hp5 hq7
  have hc : ((((5 : ℕ) : ℤ) : ZMod 19) * (((7 : ℕ) : ℤ) : ZMod 19)) ^ 2 = 9 := by decide
  rw [hc]
  have hm_sq :
      (m : ZMod 19) ^ 2 = 0 ∨ (m : ZMod 19) ^ 2 = 1 ∨ (m : ZMod 19) ^ 2 = 4 ∨
        (m : ZMod 19) ^ 2 = 5 ∨ (m : ZMod 19) ^ 2 = 6 ∨ (m : ZMod 19) ^ 2 = 7 ∨
        (m : ZMod 19) ^ 2 = 9 ∨ (m : ZMod 19) ^ 2 = 11 ∨ (m : ZMod 19) ^ 2 = 16 ∨
        (m : ZMod 19) ^ 2 = 17 := by
    generalize (m : ZMod 19) = a
    revert a
    decide
  rcases hm_sq with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;> rw [hm]
  · rw [mod19_count_eq 0 14 6 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 1 7 8 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 4 14 9 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 5 12 10 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 6 15 8 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 7 8 7 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 9 11 12 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 11 6 9 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 16 12 10 (by decide) (by decide)]; simp
  · rw [mod19_count_eq 17 14 8 (by decide) (by decide)]; simp

/-- For `p = 5` and `q = 7`, `19` never divides the point count modulo `19`. -/
theorem not_nineteen_dvd_card_familyCurveMod_nineteen (m : ℤ) {p q : ℕ} (hp5 : p = 5)
    (hq7 : q = 7) :
    ¬ 19 ∣ Nat.card (familyCurveMod m p q 19).toAffine.Point := by
  have h := card_familyCurveMod_nineteen_mem m hp5 hq7
  rcases h with h | h | h | h <;> rw [h] <;> decide

end PointCounts

section TorsionDivisibility

/-- For primes `p, q ≠ 5`, the rational torsion order divides one of `6, 8, 9`. -/
theorem card_torsion_dvd_of_ne_five (m : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) :
    ∃ n ∈ ({6, 8, 9} : Set ℕ),
      Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∣ n := by
  have hΔ := not_five_dvd_familyCurve_Δ m hp hq hp5 hq5
  have hdvd := card_torsion_dvd_card_mod_of_odd (familyCurve m p q) Nat.prime_five (by decide) hΔ
  rw [← familyCurveRat_def, ← familyCurveMod_def] at hdvd
  exact ⟨Nat.card (familyCurveMod m p q 5).toAffine.Point,
    card_familyCurveMod_five_mem m hp hq hp5 hq5, hdvd⟩

/-- For primes `p, q ≠ 5`, the rational torsion order belongs to `{1, 2, 3, 4, 6, 8, 9}`. -/
theorem card_torsion_mem_of_ne_five (m : ℤ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp5 : p ≠ 5) (hq5 : q ≠ 5) :
    Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∈
      ({1, 2, 3, 4, 6, 8, 9} : Set ℕ) := by
  obtain ⟨n, hn, hdvd⟩ := card_torsion_dvd_of_ne_five m hp hq hp5 hq5
  have hmem :
      Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∈
        ({1, 2, 3, 4, 6, 8, 9} : Finset ℕ) := by
    rcases hn with rfl | rfl | rfl
    · have hle := Nat.le_of_dvd (by decide) hdvd
      have hfin : ∀ t ≤ 6, t ∣ 6 → t ∈ ({1, 2, 3, 4, 6, 8, 9} : Finset ℕ) := by decide
      exact hfin _ hle hdvd
    · have hle := Nat.le_of_dvd (by decide) hdvd
      have hfin : ∀ t ≤ 8, t ∣ 8 → t ∈ ({1, 2, 3, 4, 6, 8, 9} : Finset ℕ) := by decide
      exact hfin _ hle hdvd
    · have hle := Nat.le_of_dvd (by decide) hdvd
      have hfin : ∀ t ≤ 9, t ∣ 9 → t ∈ ({1, 2, 3, 4, 6, 8, 9} : Finset ℕ) := by decide
      exact hfin _ hle hdvd
  simpa using hmem

/-- For `p = 5` and a prime `q ≠ 7`, the rational torsion order divides one of `3, 9, 10, 12`. -/
theorem card_torsion_dvd_of_five_ne_seven (m : ℤ) {p q : ℕ} (hp5 : p = 5)
    (hq : q.Prime) (hq7 : q ≠ 7) :
    ∃ n ∈ ({3, 9, 10, 12} : Set ℕ),
      Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∣ n := by
  have hΔ := not_seven_dvd_familyCurve_Δ m hp5 hq hq7
  have hdvd := card_torsion_dvd_card_mod_of_odd (familyCurve m p q) (by decide) (by decide) hΔ
  rw [← familyCurveRat_def, ← familyCurveMod_def] at hdvd
  exact ⟨Nat.card (familyCurveMod m p q 7).toAffine.Point,
    card_familyCurveMod_seven_mem m hp5 hq hq7, hdvd⟩

/-- For `p = 5` and a prime `q ≠ 7`, the rational torsion order belongs to
`{1, 2, 3, 4, 5, 6, 9, 10, 12}`. -/
theorem card_torsion_mem_of_five_ne_seven (m : ℤ) {p q : ℕ} (hp5 : p = 5)
    (hq : q.Prime) (hq7 : q ≠ 7) :
    Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∈
      ({1, 2, 3, 4, 5, 6, 9, 10, 12} : Set ℕ) := by
  obtain ⟨n, hn, hdvd⟩ := card_torsion_dvd_of_five_ne_seven m hp5 hq hq7
  have hmem :
      Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∈
        ({1, 2, 3, 4, 5, 6, 9, 10, 12} : Finset ℕ) := by
    rcases hn with rfl | rfl | rfl | rfl
    · have hle := Nat.le_of_dvd (by decide) hdvd
      have hfin :
          ∀ t ≤ 3, t ∣ 3 → t ∈ ({1, 2, 3, 4, 5, 6, 9, 10, 12} : Finset ℕ) := by decide
      exact hfin _ hle hdvd
    · have hle := Nat.le_of_dvd (by decide) hdvd
      have hfin :
          ∀ t ≤ 9, t ∣ 9 → t ∈ ({1, 2, 3, 4, 5, 6, 9, 10, 12} : Finset ℕ) := by decide
      exact hfin _ hle hdvd
    · have hle := Nat.le_of_dvd (by decide) hdvd
      have hfin :
          ∀ t ≤ 10, t ∣ 10 → t ∈ ({1, 2, 3, 4, 5, 6, 9, 10, 12} : Finset ℕ) := by decide
      exact hfin _ hle hdvd
    · have hle := Nat.le_of_dvd (by decide) hdvd
      have hfin :
          ∀ t ≤ 12, t ∣ 12 → t ∈ ({1, 2, 3, 4, 5, 6, 9, 10, 12} : Finset ℕ) := by decide
      exact hfin _ hle hdvd
  simpa using hmem

/-- For `p = 5` and `q = 7`, reduction modulo `17` shows that the rational torsion order divides
one of `14, 16, 18, 19, 21, 24, 25`. -/
theorem card_torsion_dvd_seventeen_of_five_seven (m : ℤ) {p q : ℕ} (hp5 : p = 5)
    (hq7 : q = 7) :
    ∃ n ∈ ({14, 16, 18, 19, 21, 24, 25} : Set ℕ),
      Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∣ n := by
  have hΔ := not_seventeen_dvd_familyCurve_Δ m hp5 hq7
  have hdvd := card_torsion_dvd_card_mod_of_odd (familyCurve m p q) (by decide) (by decide) hΔ
  rw [← familyCurveRat_def, ← familyCurveMod_def] at hdvd
  exact ⟨Nat.card (familyCurveMod m p q 17).toAffine.Point,
    card_familyCurveMod_seventeen_mem m hp5 hq7, hdvd⟩

/-- For `p = 5` and `q = 7`, reduction modulo `19` shows that the rational torsion order divides
one of `16, 21, 23, 24`. -/
theorem card_torsion_dvd_nineteen_of_five_seven (m : ℤ) {p q : ℕ} (hp5 : p = 5)
    (hq7 : q = 7) :
    ∃ n ∈ ({16, 21, 23, 24} : Set ℕ),
      Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∣ n := by
  have hΔ := not_nineteen_dvd_familyCurve_Δ m hp5 hq7
  have hdvd := card_torsion_dvd_card_mod_of_odd (familyCurve m p q) (by decide) (by decide) hΔ
  rw [← familyCurveRat_def, ← familyCurveMod_def] at hdvd
  exact ⟨Nat.card (familyCurveMod m p q 19).toAffine.Point,
    card_familyCurveMod_nineteen_mem m hp5 hq7, hdvd⟩

/-- For `p = 5` and `q = 7`, combining reductions modulo `17` and `19` shows that the rational
torsion order belongs to `{1, 2, 3, 4, 6, 7, 8, 12, 16, 21, 24}`. -/
theorem card_torsion_mem_of_five_seven (m : ℤ) {p q : ℕ} (hp5 : p = 5) (hq7 : q = 7) :
    Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∈
      ({1, 2, 3, 4, 6, 7, 8, 12, 16, 21, 24} : Set ℕ) := by
  obtain ⟨n₁, hn₁, hdvd₁⟩ := card_torsion_dvd_seventeen_of_five_seven m hp5 hq7
  obtain ⟨n₂, hn₂, hdvd₂⟩ := card_torsion_dvd_nineteen_of_five_seven m hp5 hq7
  have hle : Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ≤ 25 := by
    rcases hn₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Nat.le_of_dvd (by decide) hdvd₁).trans (by decide)
  have hcomb : ∀ t ≤ 25,
      (t ∣ 14 ∨ t ∣ 16 ∨ t ∣ 18 ∨ t ∣ 19 ∨ t ∣ 21 ∨ t ∣ 24 ∨ t ∣ 25) →
      (t ∣ 16 ∨ t ∣ 21 ∨ t ∣ 23 ∨ t ∣ 24) →
      t ∈ ({1, 2, 3, 4, 6, 7, 8, 12, 16, 21, 24} : Finset ℕ) := by decide
  have hmem :
      Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ∈
        ({1, 2, 3, 4, 6, 7, 8, 12, 16, 21, 24} : Finset ℕ) := by
    refine hcomb _ hle ?_ ?_
    · rcases hn₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hdvd₁]
    · rcases hn₂ with rfl | rfl | rfl | rfl <;> simp [hdvd₂]
  simpa using hmem

/-- For `p = 5` and `q = 7`, the rational torsion order is not `19`. -/
theorem card_torsion_ne_nineteen_of_five_seven (m : ℤ) {p q : ℕ} (hp5 : p = 5)
    (hq7 : q = 7) :
    Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point) ≠ 19 := by
  have h := card_torsion_mem_of_five_seven m hp5 hq7
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- For `p = 5` and `q = 7`, any prime dividing the rational torsion order belongs to
`{2, 3, 5, 7}` (in fact to `{2, 3, 7}`). -/
theorem prime_dvd_card_torsion_mem_of_five_seven (m : ℤ) {p q r : ℕ} (hp5 : p = 5)
    (hq7 : q = 7) (hr : r.Prime)
    (hdvd : r ∣ Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point)) :
    r ∈ ({2, 3, 5, 7} : Set ℕ) := by
  have hmem := card_torsion_mem_of_five_seven m hp5 hq7
  have hr_le : r ≤ 24 := by
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at hdvd <;> exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
  have hcheck : ∀ t ≤ 24, t.Prime →
      t ∣ 1 ∨ t ∣ 2 ∨ t ∣ 3 ∨ t ∣ 4 ∨ t ∣ 6 ∨ t ∣ 7 ∨ t ∣ 8 ∨ t ∣ 12 ∨
        t ∣ 16 ∨ t ∣ 21 ∨ t ∣ 24 →
      t ∈ ({2, 3, 5, 7} : Finset ℕ) := by decide
  have hr_mem : r ∈ ({2, 3, 5, 7} : Finset ℕ) := by
    refine hcheck r hr_le hr ?_
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h <;>
      rw [h] at hdvd <;> simp [hdvd]
  simpa using hr_mem

/-- For any primes `p` and `q`, any prime dividing the rational torsion order of
`familyCurveRat m p q` belongs to `{2, 3, 5, 7}`. -/
theorem prime_dvd_card_torsion_mem (m : ℤ) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime)
    (hdvd : r ∣ Nat.card (AddCommGroup.torsion (familyCurveRat m p q).toAffine.Point)) :
    r ∈ ({2, 3, 5, 7} : Set ℕ) := by
  by_cases hp5 : p = 5
  · by_cases hq7 : q = 7
    · exact prime_dvd_card_torsion_mem_of_five_seven m hp5 hq7 hr hdvd
    · have hmem := card_torsion_mem_of_five_ne_seven m hp5 hq hq7
      have hr_le : r ≤ 12 := by
        rcases hmem with h | h | h | h | h | h | h | h | h <;>
          rw [h] at hdvd <;> exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
      have hcheck : ∀ t ≤ 12, t.Prime →
          t ∣ 1 ∨ t ∣ 2 ∨ t ∣ 3 ∨ t ∣ 4 ∨ t ∣ 5 ∨ t ∣ 6 ∨ t ∣ 9 ∨ t ∣ 10 ∨ t ∣ 12 →
          t ∈ ({2, 3, 5, 7} : Finset ℕ) := by decide
      have hr_mem : r ∈ ({2, 3, 5, 7} : Finset ℕ) := by
        refine hcheck r hr_le hr ?_
        rcases hmem with h | h | h | h | h | h | h | h | h <;>
          rw [h] at hdvd <;> simp [hdvd]
      simpa using hr_mem
  · by_cases hq5 : q = 5
    · rw [familyCurveRat_comm] at hdvd
      by_cases hp7 : p = 7
      · exact prime_dvd_card_torsion_mem_of_five_seven m hq5 hp7 hr hdvd
      · have hmem := card_torsion_mem_of_five_ne_seven m hq5 hp hp7
        have hr_le : r ≤ 12 := by
          rcases hmem with h | h | h | h | h | h | h | h | h <;>
            rw [h] at hdvd <;> exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
        have hcheck : ∀ t ≤ 12, t.Prime →
            t ∣ 1 ∨ t ∣ 2 ∨ t ∣ 3 ∨ t ∣ 4 ∨ t ∣ 5 ∨ t ∣ 6 ∨ t ∣ 9 ∨ t ∣ 10 ∨ t ∣ 12 →
            t ∈ ({2, 3, 5, 7} : Finset ℕ) := by decide
        have hr_mem : r ∈ ({2, 3, 5, 7} : Finset ℕ) := by
          refine hcheck r hr_le hr ?_
          rcases hmem with h | h | h | h | h | h | h | h | h <;>
            rw [h] at hdvd <;> simp [hdvd]
        simpa using hr_mem
    · have hmem := card_torsion_mem_of_ne_five m hp hq hp5 hq5
      have hr_le : r ≤ 9 := by
        rcases hmem with h | h | h | h | h | h | h <;>
          rw [h] at hdvd <;> exact (Nat.le_of_dvd (by decide) hdvd).trans (by decide)
      have hcheck : ∀ t ≤ 9, t.Prime →
          t ∣ 1 ∨ t ∣ 2 ∨ t ∣ 3 ∨ t ∣ 4 ∨ t ∣ 6 ∨ t ∣ 8 ∨ t ∣ 9 →
          t ∈ ({2, 3, 5, 7} : Finset ℕ) := by decide
      have hr_mem : r ∈ ({2, 3, 5, 7} : Finset ℕ) := by
        refine hcheck r hr_le hr ?_
        rcases hmem with h | h | h | h | h | h | h <;>
          rw [h] at hdvd <;> simp [hdvd]
      simpa using hr_mem

end TorsionDivisibility

end Papers.arxiv_2201_00310
