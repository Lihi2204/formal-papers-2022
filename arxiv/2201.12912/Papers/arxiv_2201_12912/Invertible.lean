

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayden Julius, "Fixed product preserving
   mappings on Banach algebras", arXiv:2201.12912v2, https://arxiv.org/abs/2201.12912. Original
   paper copyright (c) 2022 Hayden Julius, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.StrongInvertibility
public import Mathlib.Analysis.Normed.Lp.lpSpace

import PaperLib.Analysis.OperatorIdeal.FiniteRank

/-!
# Fixed-Product Preservers at Invertible Elements

Formalization of Section 4 ("Fixed product preservers at invertible elements") of Hayden Julius,
*Fixed product preserving mappings on Banach algebras* (`arXiv:2201.12912v2`), together with
unconditional strengthenings that bypass the paper's invalid citation of Proposition 3.1(3) in
infinite dimensions.

## Main declarations

* Unconditional pure-ring and Banach-domain results (without assuming `IsUnit c`, bijectivity of
  `φ`, or norm/completeness on `B`):
  - `Papers.arxiv_2201_12912.isUnit_map_one_of_isFixedProductPreserving`
  - `Papers.arxiv_2201_12912.isUnit_map_c_of_isFixedProductPreserving`
  - `Papers.arxiv_2201_12912.isUnit_map_units_of_isFixedProductPreserving`
  - `Papers.arxiv_2201_12912.map_units_inv_mul_eq_ringInverse_mul_of_isFixedProductPreserving`
  - `Papers.arxiv_2201_12912.map_units_inv_of_isUnit_one_sub_of_isFixedProductPreserving`
  - `Papers.arxiv_2201_12912.map_ringInverse_of_isFixedProductPreserving`
  - `Papers.arxiv_2201_12912.isStrongInvertibilityPreserving_of_isFixedProductPreserving`
  - `Papers.arxiv_2201_12912.isJordanRingHom_of_isFixedProductPreserving`
* Invertibility of `c` under bijectivity:
  - `Papers.arxiv_2201_12912.isUnit_of_bijective_isFixedProductPreserving_isUnit`
* Main theorem family:
  - `Papers.arxiv_2201_12912.thm_four_one_part1`
  - `Papers.arxiv_2201_12912.thm_four_one_part2`
  - `Papers.arxiv_2201_12912.thm_four_one_part3`
  - `Papers.arxiv_2201_12912.thm_four_one_part4`
  - `Papers.arxiv_2201_12912.thm_four_one_part4_algEquiv`
  - `Papers.arxiv_2201_12912.thm_four_one`
  - `Papers.arxiv_2201_12912.thm_four_one_algEquiv`
* Remarks and intended-domain joint witness:
  - `Papers.arxiv_2201_12912.remark_invertible_noncentral_antihom_general`
  - `Papers.arxiv_2201_12912.remark_invertible_noncentral_antihom_witness`
  - `Papers.arxiv_2201_12912.remark_central_unit_mul_inv_eq`
  - `Papers.arxiv_2201_12912.l2NatComplex_section4_joint_witness`

## Source correspondence

* `main2.tex` (Section 4, lines 218–293) and `intro.tex` (Theorem 4.1, lines 45–55):
  - Theorem 4.1: `thm_four_one_part1`, `thm_four_one_part2`, `thm_four_one_part3`,
    `thm_four_one_part4`, `thm_four_one_part4_algEquiv`, `thm_four_one`, `thm_four_one_algEquiv`
    (with unconditional forms `map_ringInverse_of_isFixedProductPreserving`,
    `isStrongInvertibilityPreserving_of_isFixedProductPreserving`,
    `isJordanRingHom_of_isFixedProductPreserving`, and bijective extraction
    `isUnit_of_bijective_isFixedProductPreserving_isUnit`).
  - First remark following Theorem 4.1 (`main2.tex`, line 286):
    `remark_invertible_noncentral_antihom_general`,
    `remark_invertible_noncentral_antihom_witness`.
  - Second remark following Theorem 4.1 (`main2.tex`, line 291):
    `remark_central_unit_mul_inv_eq`.
  - Intended-domain joint witness on `B(ℓ²(ℕ, ℂ))`:
    `l2NatComplex_section4_joint_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2201_12912

/-! ### 1. Pure-ring unit and Hua identities without assuming `IsUnit c` -/

section PureRing

private lemma isUnit_and_ringInverse_of_mul_eq_one {B : Type*} [Ring B] {a l r : B}
    (hl : l * a = 1) (hr : a * r = 1) :
    IsUnit a ∧ Ring.inverse a = r ∧ Ring.inverse a = l := by
  have hlr : l = r := by
    calc
      l = l * 1 := (mul_one l).symm
      _ = l * (a * r) := by rw [hr]
      _ = (l * a) * r := (mul_assoc l a r).symm
      _ = r := by rw [hl, one_mul]
  let u : Bˣ := ⟨a, r, hr, hlr ▸ hl⟩
  have hinv : Ring.inverse a = r := Ring.inverse_unit u
  exact ⟨⟨u, rfl⟩, hinv, hinv.trans hlr.symm⟩

private lemma ringInverse_mulLeft_bijective {B : Type*} [Ring B] [Algebra ℂ B]
    {z : B} (hz : IsUnit z) : Function.Bijective (LinearMap.mulLeft ℂ (Ring.inverse z)) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨z * y, ?_⟩⟩
  · have h := congrArg (z * ·) hxy
    simpa [LinearMap.mulLeft_apply, ← mul_assoc, Ring.mul_inverse_cancel z hz] using h
  · simp [LinearMap.mulLeft_apply, ← mul_assoc, Ring.inverse_mul_cancel z hz]

/-- An additive fixed-product preserver `φ : A →+ B` at `(c, d)` with `IsUnit d` sends `1` to a
unit in `B`, unconditionally without bijectivity or `IsUnit c`. -/
theorem isUnit_map_one_of_isFixedProductPreserving {A B : Type*} [Ring A] [Ring B]
    (φ : A →+ B) {c : A} {d : B} (hd : IsUnit d) (hφ : IsFixedProductPreserving φ c d) :
    IsUnit (φ 1) := by
  obtain ⟨ud, hud⟩ := hd
  have h1c : φ 1 * φ c = (ud : B) := hud ▸ hφ.apply (one_mul c)
  have hc1 : φ c * φ 1 = (ud : B) := hud ▸ hφ.apply (mul_one c)
  have hl : ((↑ud⁻¹ : B) * φ c) * φ 1 = 1 := by rw [mul_assoc, hc1, Units.inv_mul]
  have hr : φ 1 * (φ c * (↑ud⁻¹ : B)) = 1 := by rw [← mul_assoc, h1c, Units.mul_inv]
  exact (isUnit_and_ringInverse_of_mul_eq_one hl hr).1

/-- An additive fixed-product preserver `φ : A →+ B` at `(c, d)` with `IsUnit d` sends `c` to a
unit in `B`, unconditionally without bijectivity or `IsUnit c`. -/
theorem isUnit_map_c_of_isFixedProductPreserving {A B : Type*} [Ring A] [Ring B]
    (φ : A →+ B) {c : A} {d : B} (hd : IsUnit d) (hφ : IsFixedProductPreserving φ c d) :
    IsUnit (φ c) := by
  obtain ⟨ud, hud⟩ := hd
  have h1c : φ 1 * φ c = (ud : B) := hud ▸ hφ.apply (one_mul c)
  have hc1 : φ c * φ 1 = (ud : B) := hud ▸ hφ.apply (mul_one c)
  have hl : ((↑ud⁻¹ : B) * φ 1) * φ c = 1 := by rw [mul_assoc, h1c, Units.inv_mul]
  have hr : φ c * (φ 1 * (↑ud⁻¹ : B)) = 1 := by rw [← mul_assoc, hc1, Units.mul_inv]
  exact (isUnit_and_ringInverse_of_mul_eq_one hl hr).1

/-- An additive fixed-product preserver `φ : A →+ B` at `(c, d)` with `IsUnit d` maps every unit
`u : Aˣ` to a unit in `B`. -/
theorem isUnit_map_units_of_isFixedProductPreserving {A B : Type*} [Ring A] [Ring B]
    (φ : A →+ B) {c : A} {d : B} (hd : IsUnit d) (hφ : IsFixedProductPreserving φ c d)
    (u : Aˣ) : IsUnit (φ (u : A)) := by
  obtain ⟨ud, hud⟩ := hd
  have hu1 : φ (u : A) * φ ((↑u⁻¹ : A) * c) = (ud : B) :=
    hud ▸ hφ.apply (by rw [← mul_assoc, u.mul_inv, one_mul])
  have h1u : φ (c * (↑u⁻¹ : A)) * φ (u : A) = (ud : B) :=
    hud ▸ hφ.apply (by rw [mul_assoc, u.inv_mul, mul_one])
  have hl : ((↑ud⁻¹ : B) * φ (c * (↑u⁻¹ : A))) * φ (u : A) = 1 := by
    rw [mul_assoc, h1u, Units.inv_mul]
  have hr : φ (u : A) * (φ ((↑u⁻¹ : A) * c) * (↑ud⁻¹ : B)) = 1 := by
    rw [← mul_assoc, hu1, Units.mul_inv]
  exact (isUnit_and_ringInverse_of_mul_eq_one hl hr).1

/-- For an additive fixed-product preserver `φ : A →+ B` at `(c, d)` with `IsUnit d`, any unit
`u : Aˣ` satisfies `φ ((↑u⁻¹ : A) * c) = Ring.inverse (φ (u : A)) * d`. -/
theorem map_units_inv_mul_eq_ringInverse_mul_of_isFixedProductPreserving {A B : Type*}
    [Ring A] [Ring B] (φ : A →+ B) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) (u : Aˣ) :
    φ ((↑u⁻¹ : A) * c) = Ring.inverse (φ (u : A)) * d := by
  have hφu := isUnit_map_units_of_isFixedProductPreserving φ hd hφ u
  rw [← one_mul (φ ((↑u⁻¹ : A) * c)), ← Ring.inverse_mul_cancel (φ (u : A)) hφu, mul_assoc,
    hφ.apply (by rw [← mul_assoc, u.mul_inv, one_mul])]

private lemma map_units_inv_of_isUnit_one_sub_core {A B : Type*} [Ring A] [Ring B]
    (φ : A →+ B) {c : A} {d : B} (hd : IsUnit d) (hφ : IsFixedProductPreserving φ c d)
    (h1 : IsUnit (φ 1)) {u : Aˣ} (hφu : IsUnit (φ (u : A))) (h1u : IsUnit (1 - (u : A))) :
    φ (↑u⁻¹ : A) = φ 1 * Ring.inverse (φ (u : A)) * φ 1 := by
  obtain ⟨v, hv⟩ := h1u
  let w : Aˣ := u⁻¹ * v
  have hw_val : (w : A) = (↑u⁻¹ : A) - 1 := by
    rw [Units.val_mul, hv, mul_sub, mul_one, u.inv_mul]
  have hw_inv : (↑w⁻¹ : A) = (↑v⁻¹ : A) * (u : A) := by
    simp [w, mul_inv_rev]
  have hv_hua : (↑v⁻¹ : A) = 1 + (↑w⁻¹ : A) := by
    have hmul : (v : A) * (1 + (↑w⁻¹ : A)) = 1 := by
      rw [mul_add, mul_one, hw_inv, ← mul_assoc, v.mul_inv, one_mul, hv, sub_add_cancel]
    calc
      (↑v⁻¹ : A) = (↑v⁻¹ : A) * ((v : A) * (1 + (↑w⁻¹ : A))) := by rw [hmul, mul_one]
      _ = ((↑v⁻¹ : A) * (v : A)) * (1 + (↑w⁻¹ : A)) := (mul_assoc _ _ _).symm
      _ = 1 + (↑w⁻¹ : A) := by rw [v.inv_mul, one_mul]
  have hvc_eq : (↑v⁻¹ : A) * c = c + (↑w⁻¹ : A) * c := by
    rw [hv_hua, add_mul, one_mul]
  have hd_prod : (φ 1 - φ (u : A)) * (φ c + φ ((↑w⁻¹ : A) * c)) = d := by
    rw [← φ.map_sub, ← φ.map_add, ← hv, ← hvc_eq]
    exact hφ.apply (by rw [← mul_assoc, v.mul_inv, one_mul])
  have h1c : φ 1 * φ c = d := hφ.apply (one_mul c)
  have hφc_eq : φ c = Ring.inverse (φ 1) * d := by
    rw [← one_mul (φ c), ← Ring.inverse_mul_cancel (φ 1) h1, mul_assoc, h1c]
  have hφw_unit : IsUnit (φ (w : A)) :=
    isUnit_map_units_of_isFixedProductPreserving φ hd hφ w
  have hφw_eq : φ ((↑w⁻¹ : A) * c) = Ring.inverse (φ (w : A)) * d :=
    map_units_inv_mul_eq_ringInverse_mul_of_isFixedProductPreserving φ hd hφ w
  have hzero_d : (φ 1 * Ring.inverse (φ (w : A)) - φ (u : A) * Ring.inverse (φ 1) -
      φ (u : A) * Ring.inverse (φ (w : A))) * d = 0 := by
    have hexp : (φ 1 - φ (u : A)) * (φ c + φ ((↑w⁻¹ : A) * c)) - d =
        (φ 1 * Ring.inverse (φ (w : A)) - φ (u : A) * Ring.inverse (φ 1) -
          φ (u : A) * Ring.inverse (φ (w : A))) * d := by
      rw [sub_mul, mul_add, mul_add, h1c, hφc_eq, hφw_eq]
      simp only [sub_mul, mul_assoc]
      abel
    rw [← hexp, hd_prod, sub_self]
  have hzero : φ 1 * Ring.inverse (φ (w : A)) - φ (u : A) * Ring.inverse (φ 1) -
      φ (u : A) * Ring.inverse (φ (w : A)) = 0 := by
    have hmul := congrArg (· * Ring.inverse d) hzero_d
    rwa [mul_assoc, Ring.mul_inverse_cancel d hd, mul_one, zero_mul] at hmul
  have hmul_w := congrArg (· * φ (w : A)) hzero
  rw [zero_mul, sub_mul, sub_mul, mul_assoc (φ 1), Ring.inverse_mul_cancel _ hφw_unit, mul_one,
    mul_assoc (φ (u : A)) (Ring.inverse (φ (w : A))), Ring.inverse_mul_cancel _ hφw_unit,
    mul_one] at hmul_w
  have hφw_sub : φ (w : A) = φ (↑u⁻¹ : A) - φ 1 := by rw [hw_val, φ.map_sub]
  rw [hφw_sub, mul_sub, mul_assoc (φ (u : A)) (Ring.inverse (φ 1)) (φ 1),
    Ring.inverse_mul_cancel (φ 1) h1, mul_one] at hmul_w
  have hmid : φ (u : A) * Ring.inverse (φ 1) * φ (↑u⁻¹ : A) = φ 1 := by
    have hsim : φ 1 - φ (u : A) * Ring.inverse (φ 1) * φ (↑u⁻¹ : A) = 0 := by
      simpa [sub_eq_add_neg, add_assoc] using hmul_w
    exact (sub_eq_zero.mp hsim).symm
  calc
    φ (↑u⁻¹ : A) = (φ 1 * Ring.inverse (φ 1)) * φ (↑u⁻¹ : A) := by
      rw [Ring.mul_inverse_cancel (φ 1) h1, one_mul]
    _ = φ 1 * (Ring.inverse (φ (u : A)) * φ (u : A)) * Ring.inverse (φ 1) * φ (↑u⁻¹ : A) := by
      rw [Ring.inverse_mul_cancel (φ (u : A)) hφu, mul_one]
    _ = (φ 1 * Ring.inverse (φ (u : A))) * (φ (u : A) * Ring.inverse (φ 1) * φ (↑u⁻¹ : A)) := by
      simp only [mul_assoc]
    _ = φ 1 * Ring.inverse (φ (u : A)) * φ 1 := by rw [hmid, mul_assoc]

/-- **Pure-ring Hua step without `IsUnit c`**: for an additive fixed-product preserver
`φ : A →+ B` at `(c, d)` with `IsUnit d`, any unit `u : Aˣ` such that `1 - (u : A)` is also a
unit satisfies `φ (↑u⁻¹ : A) = φ 1 * Ring.inverse (φ (u : A)) * φ 1`. -/
theorem map_units_inv_of_isUnit_one_sub_of_isFixedProductPreserving {A B : Type*}
    [Ring A] [Ring B] (φ : A →+ B) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) {u : Aˣ} (h1u : IsUnit (1 - (u : A))) :
    φ (↑u⁻¹ : A) = φ 1 * Ring.inverse (φ (u : A)) * φ 1 :=
  map_units_inv_of_isUnit_one_sub_core φ hd hφ
    (isUnit_map_one_of_isFixedProductPreserving φ hd hφ)
    (isUnit_map_units_of_isFixedProductPreserving φ hd hφ u) h1u

end PureRing

/-! ### 2. Unconditional Banach-domain results and unit extraction under bijectivity -/

section BanachDomain

private lemma hua_rescale_unit_step {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [Ring B] [Algebra ℂ B] (φ : A →ₗ[ℂ] B) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) (h1 : IsUnit (φ 1)) (u : Aˣ)
    (hφu : IsUnit (φ (u : A))) :
    φ (↑u⁻¹ : A) = φ 1 * Ring.inverse (φ (u : A)) * φ 1 := by
  let rReal : ℝ := (2 * (‖(u : A)‖ + 1))⁻¹
  have hrReal_pos : 0 < rReal := by positivity
  let r : ℂ := (rReal : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr hrReal_pos.ne'
  have hnorm : ‖r • (u : A)‖ < 1 := by
    have hr_mul : rReal * ‖(u : A)‖ < 1 := by
      have hden : 0 < 2 * (‖(u : A)‖ + 1) := by positivity
      dsimp only [rReal]
      rw [inv_mul_lt_iff₀ hden]
      linarith [norm_nonneg (u : A)]
    calc
      ‖r • (u : A)‖ ≤ ‖r‖ * ‖(u : A)‖ := norm_smul_le r (u : A)
      _ = rReal * ‖(u : A)‖ := by rw [Complex.norm_of_nonneg hrReal_pos.le]
      _ < 1 := hr_mul
  let ru : Aˣ :=
    { val := r • (u : A)
      inv := r⁻¹ • (↑u⁻¹ : A)
      val_inv := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hr_ne,
          one_smul, u.mul_inv]
      inv_val := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hr_ne,
          one_smul, u.inv_mul] }
  have h1ru : IsUnit (1 - (ru : A)) :=
    ⟨Units.oneSub (r • (u : A)) hnorm, Units.val_oneSub (r • (u : A)) hnorm⟩
  have hφru_unit : IsUnit (φ (ru : A)) := by
    obtain ⟨v, hv⟩ := hφu
    let rv : Bˣ :=
      { val := r • (v : B)
        inv := r⁻¹ • (↑v⁻¹ : B)
        val_inv := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hr_ne,
            one_smul, v.mul_inv]
        inv_val := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hr_ne,
            one_smul, v.inv_mul] }
    refine ⟨rv, ?_⟩
    change r • (v : B) = φ (r • (u : A))
    rw [hv, φ.map_smul]
  have hscaled := map_units_inv_of_isUnit_one_sub_core φ.toAddMonoidHom hd hφ h1 hφru_unit h1ru
  change φ (↑ru⁻¹ : A) = φ 1 * Ring.inverse (φ (ru : A)) * φ 1 at hscaled
  obtain ⟨v, hv⟩ := hφu
  let rv : Bˣ :=
    { val := r • (v : B)
      inv := r⁻¹ • (↑v⁻¹ : B)
      val_inv := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hr_ne,
          one_smul, v.mul_inv]
      inv_val := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hr_ne,
          one_smul, v.inv_mul] }
  have hrv_val : (rv : B) = φ (ru : A) := by
    change r • (v : B) = φ (r • (u : A))
    rw [hv, φ.map_smul]
  have hinv_rv : Ring.inverse (φ (ru : A)) = r⁻¹ • Ring.inverse (φ (u : A)) := by
    rw [← hrv_val, Ring.inverse_unit rv, ← hv, Ring.inverse_unit v]
    rfl
  have hLHS : φ (↑ru⁻¹ : A) = r⁻¹ • φ (↑u⁻¹ : A) := φ.map_smul r⁻¹ (↑u⁻¹ : A)
  rw [hLHS, hinv_rv, Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at hscaled
  have hcancel := congrArg (r • ·) hscaled
  rwa [smul_smul, smul_smul, mul_inv_cancel₀ hr_ne, one_smul, one_smul] at hcancel

private lemma isStrongInvertibilityPreserving_mulLeft_of_map_ringInverse {A B : Type*}
    [Ring A] [Ring B] [Algebra ℂ B] [Module ℂ A] (φ : A →ₗ[ℂ] B) (h1 : IsUnit (φ 1))
    (hinv : ∀ x : A, IsUnit x →
      IsUnit (φ x) ∧ φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1) :
    IsStrongInvertibilityPreserving (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) := by
  intro u
  obtain ⟨hφu, hφu_inv⟩ := hinv (u : A) u.isUnit
  rw [Ring.inverse_unit u] at hφu_inv
  change (Ring.inverse (φ 1) * φ (u : A)) * (Ring.inverse (φ 1) * φ (↑u⁻¹ : A)) = 1 ∧
    (Ring.inverse (φ 1) * φ (↑u⁻¹ : A)) * (Ring.inverse (φ 1) * φ (u : A)) = 1
  rw [hφu_inv]
  refine ⟨?_, ?_⟩
  · calc
      (Ring.inverse (φ 1) * φ (u : A)) *
          (Ring.inverse (φ 1) * (φ 1 * Ring.inverse (φ (u : A)) * φ 1))
          = Ring.inverse (φ 1) * (φ (u : A) * ((Ring.inverse (φ 1) * φ 1) *
              Ring.inverse (φ (u : A)))) * φ 1 := by simp only [mul_assoc]
      _ = Ring.inverse (φ 1) * (φ (u : A) * Ring.inverse (φ (u : A))) * φ 1 := by
            rw [Ring.inverse_mul_cancel (φ 1) h1, one_mul]
      _ = Ring.inverse (φ 1) * φ 1 := by
            rw [Ring.mul_inverse_cancel (φ (u : A)) hφu, mul_one]
      _ = 1 := Ring.inverse_mul_cancel (φ 1) h1
  · calc
      (Ring.inverse (φ 1) * (φ 1 * Ring.inverse (φ (u : A)) * φ 1)) *
          (Ring.inverse (φ 1) * φ (u : A))
          = (Ring.inverse (φ 1) * φ 1) * Ring.inverse (φ (u : A)) *
              (φ 1 * Ring.inverse (φ 1)) * φ (u : A) := by simp only [mul_assoc]
      _ = Ring.inverse (φ (u : A)) * φ (u : A) := by
            rw [Ring.inverse_mul_cancel (φ 1) h1, one_mul, Ring.mul_inverse_cancel (φ 1) h1,
              mul_one]
      _ = 1 := Ring.inverse_mul_cancel (φ (u : A)) hφu

/-- **Unconditional Banach-domain inverse formula**: for any `ℂ`-linear fixed-product preserver
`φ : A →ₗ[ℂ] B` from a complete normed `ℂ`-algebra `A` into an arbitrary `ℂ`-algebra `B` with
`IsUnit d` (assuming neither `IsUnit c`, bijectivity of `φ`, nor a norm on `B`), `φ 1` is a unit
and every unit `x : A` has unit image with `φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1`. -/
theorem map_ringInverse_of_isFixedProductPreserving {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Ring B] [Algebra ℂ B]
    (φ : A →ₗ[ℂ] B) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    IsUnit (φ 1) ∧ ∀ x : A, IsUnit x →
      IsUnit (φ x) ∧ φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1 := by
  have h1 := isUnit_map_one_of_isFixedProductPreserving φ.toAddMonoidHom hd hφ
  refine ⟨h1, fun x hx ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hx
  have hφu := isUnit_map_units_of_isFixedProductPreserving φ.toAddMonoidHom hd hφ u
  refine ⟨hφu, ?_⟩
  rw [Ring.inverse_unit u]
  exact hua_rescale_unit_step φ hd hφ h1 u hφu

/-- **Unconditional strong invertibility preservation**: if `φ : A →ₗ[ℂ] B` from a complete
normed `ℂ`-algebra `A` into a `ℂ`-algebra `B` preserves fixed products at `(c, d)` with `IsUnit d`,
then `LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ` strongly preserves invertibility. -/
theorem isStrongInvertibilityPreserving_of_isFixedProductPreserving {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Ring B] [Algebra ℂ B]
    (φ : A →ₗ[ℂ] B) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    IsStrongInvertibilityPreserving (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) := by
  obtain ⟨h1, hinv⟩ := map_ringInverse_of_isFixedProductPreserving φ hd hφ
  exact isStrongInvertibilityPreserving_mulLeft_of_map_ringInverse φ h1 hinv

/-- **Unconditional Jordan homomorphism property**: if `φ : A →ₗ[ℂ] B` from a complete normed
`ℂ`-algebra `A` into a `ℂ`-algebra `B` preserves fixed products at `(c, d)` with `IsUnit d`, then
`LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ` is a Jordan ring homomorphism. -/
theorem isJordanRingHom_of_isFixedProductPreserving {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Ring B] [Algebra ℂ B]
    (φ : A →ₗ[ℂ] B) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    IsJordanRingHom (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) := by
  have h1 := isUnit_map_one_of_isFixedProductPreserving φ.toAddMonoidHom hd hφ
  have hψ1 : (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) 1 = 1 := by
    simpa [LinearMap.comp_apply, LinearMap.mulLeft_apply] using Ring.inverse_mul_cancel (φ 1) h1
  exact LinearMap.isJordanRingHom_of_isStrongInvertibilityPreserving
    (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) hψ1
    (isStrongInvertibilityPreserving_of_isFixedProductPreserving φ hd hφ)

/-- **Valid replacement for infinite-dimensional unit extraction**: if `φ : A →ₗ[ℂ] B` is a
bijective `ℂ`-linear fixed-product preserver at `(c, d)` from a complete normed `ℂ`-algebra `A`
into a `ℂ`-algebra `B` with `IsUnit d`, then `c` is a unit in `A`. -/
theorem isUnit_of_bijective_isFixedProductPreserving_isUnit {A B : Type*}
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Ring B] [Algebra ℂ B]
    (φ : A →ₗ[ℂ] B) (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) : IsUnit c := by
  have h1 : IsUnit (φ 1) := isUnit_map_one_of_isFixedProductPreserving φ.toAddMonoidHom hd hφ
  have hc : IsUnit (φ c) := isUnit_map_c_of_isFixedProductPreserving φ.toAddMonoidHom hd hφ
  let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
  have hJ : IsJordanRingHom ψ := isJordanRingHom_of_isFixedProductPreserving φ hd hφ
  have hψbij : Function.Bijective ψ := (ringInverse_mulLeft_bijective h1).comp hbij
  have hψc : IsUnit (ψ c) := h1.ringInverse.mul hc
  obtain ⟨u, hu⟩ := hψc
  obtain ⟨x, hx⟩ := hψbij.surjective ((↑u⁻¹ : B) * (↑u⁻¹ : B))
  have hψ_prod : ψ (c * x * c) = ψ 1 := by
    calc
      ψ (c * x * c) = ψ c * ψ x * ψ c := hJ.map_mul_self c x
      _ = (u : B) * ((↑u⁻¹ : B) * (↑u⁻¹ : B)) * (u : B) := by rw [hu, hx]
      _ = ((u : B) * (↑u⁻¹ : B)) * ((↑u⁻¹ : B) * (u : B)) := by simp only [mul_assoc]
      _ = 1 := by rw [u.mul_inv, u.inv_mul, one_mul]
      _ = ψ 1 := hJ.map_one.symm
  have h1eq : c * x * c = 1 := hψbij.injective hψ_prod
  have hl : (c * x) * c = 1 := h1eq
  have hr : c * (x * c) = 1 := by simpa [mul_assoc] using h1eq
  exact (isUnit_and_ringInverse_of_mul_eq_one hl hr).1

end BanachDomain

/-! ### 3. Main theorem family for bijective fixed-product preservers -/

section MainTheorems

private lemma isUnit_map_one_of_units_c {A B : Type*} [Ring A] [Ring B] (φ : A →+ B)
    {uc : Aˣ} {c : A} (huc : (uc : A) = c) {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) : IsUnit (φ 1) := by
  obtain ⟨ud, hud⟩ := hd
  have h1c : φ 1 * φ (uc : A) = (ud : B) := hud ▸ hφ.apply (by rw [one_mul, huc])
  have hc1 : φ (uc : A) * φ 1 = (ud : B) := hud ▸ hφ.apply (by rw [mul_one, huc])
  have hl : ((↑ud⁻¹ : B) * φ (uc : A)) * φ 1 = 1 := by rw [mul_assoc, hc1, Units.inv_mul]
  have hr : φ 1 * (φ (uc : A) * (↑ud⁻¹ : B)) = 1 := by rw [← mul_assoc, h1c, Units.mul_inv]
  exact (isUnit_and_ringInverse_of_mul_eq_one hl hr).1

private lemma isUnit_map_units_of_units_c {A B : Type*} [Ring A] [Ring B] (φ : A →+ B)
    {uc : Aˣ} {c : A} (huc : (uc : A) = c) {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) (u : Aˣ) : IsUnit (φ (u : A)) := by
  obtain ⟨ud, hud⟩ := hd
  have hu1 : φ (u : A) * φ ((↑(u⁻¹ * uc) : A)) = (ud : B) :=
    hud ▸ hφ.apply (by rw [Units.val_mul, ← mul_assoc, u.mul_inv, one_mul, huc])
  have h1u : φ ((↑(uc * u⁻¹) : A)) * φ (u : A) = (ud : B) :=
    hud ▸ hφ.apply (by rw [Units.val_mul, mul_assoc, u.inv_mul, mul_one, huc])
  have hl : ((↑ud⁻¹ : B) * φ ((↑(uc * u⁻¹) : A))) * φ (u : A) = 1 := by
    rw [mul_assoc, h1u, Units.inv_mul]
  have hr : φ (u : A) * (φ ((↑(u⁻¹ * uc) : A)) * (↑ud⁻¹ : B)) = 1 := by
    rw [← mul_assoc, hu1, Units.mul_inv]
  exact (isUnit_and_ringInverse_of_mul_eq_one hl hr).1

/-- **Part 1 of the invertible fixed-product theorem**: if `φ : A →ₗ[ℂ] B` is a bijective
`ℂ`-linear fixed-product preserver at `(c, d)` between unital complex Banach algebras with
`IsUnit d`, then `φ 1` is a unit and every unit `x : A` satisfies `IsUnit (φ x)` and
`φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1`. -/
@[nolint unusedArguments]
theorem thm_four_one_part1 {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →ₗ[ℂ] B)
    (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    IsUnit (φ 1) ∧ ∀ x : A, IsUnit x →
      IsUnit (φ x) ∧ φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1 := by
  obtain ⟨uc, huc⟩ := isUnit_of_bijective_isFixedProductPreserving_isUnit φ hbij hd hφ
  have h1 : IsUnit (φ 1) := isUnit_map_one_of_units_c φ.toAddMonoidHom huc hd hφ
  refine ⟨h1, fun x hx ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hx
  have hφu : IsUnit (φ (u : A)) := isUnit_map_units_of_units_c φ.toAddMonoidHom huc hd hφ u
  refine ⟨hφu, ?_⟩
  rw [Ring.inverse_unit u]
  exact hua_rescale_unit_step φ hd hφ h1 u hφu

/-- **Part 2 of the invertible fixed-product theorem**: under the hypotheses of part 1,
`φ 1` is a unit and `LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ` strongly preserves
invertibility. -/
theorem thm_four_one_part2 {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →ₗ[ℂ] B)
    (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    IsUnit (φ 1) ∧
      IsStrongInvertibilityPreserving (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) := by
  obtain ⟨h1, hinv⟩ := thm_four_one_part1 φ hbij hd hφ
  exact ⟨h1, isStrongInvertibilityPreserving_mulLeft_of_map_ringInverse φ h1 hinv⟩

/-- **Part 3 of the invertible fixed-product theorem**: under the hypotheses of part 1,
`φ 1` is a unit and `LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ` is a Jordan ring
homomorphism. -/
theorem thm_four_one_part3 {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →ₗ[ℂ] B)
    (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    IsUnit (φ 1) ∧ IsJordanRingHom (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) := by
  obtain ⟨h1, hstrong⟩ := thm_four_one_part2 φ hbij hd hφ
  have hψ1 : (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) 1 = 1 := by
    simpa [LinearMap.comp_apply, LinearMap.mulLeft_apply] using Ring.inverse_mul_cancel (φ 1) h1
  exact ⟨h1, LinearMap.isJordanRingHom_of_isStrongInvertibilityPreserving _ hψ1 hstrong⟩

/-- **Part 4 of the invertible fixed-product theorem (multiplicative/anti-multiplicative form)**:
when the target Banach algebra `B` is prime, `LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ` is
either multiplicative or anti-multiplicative. -/
theorem thm_four_one_part4 {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [IsPrimeRing B] (φ : A →ₗ[ℂ] B)
    (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    IsUnit (φ 1) ∧
      let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
      (∀ x y : A, ψ (x * y) = ψ x * ψ y) ∨ (∀ x y : A, ψ (x * y) = ψ y * ψ x) := by
  obtain ⟨h1, hstrong⟩ := thm_four_one_part2 φ hbij hd hφ
  let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
  have hψbij : Function.Bijective ψ := (ringInverse_mulLeft_bijective h1).comp hbij
  have hψ1 : ψ 1 = 1 := by
    simpa [ψ, LinearMap.comp_apply, LinearMap.mulLeft_apply] using Ring.inverse_mul_cancel (φ 1) h1
  exact ⟨h1, LinearMap.mul_or_mul_swap_of_surjective_of_isStrongInvertibilityPreserving
    ψ hψbij.surjective hψ1 hstrong⟩

/-- **Part 4 of the invertible fixed-product theorem (bundled `AlgEquiv` form)**: when the target
Banach algebra `B` is prime, `LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ` comes from either an
algebra equivalence `A ≃ₐ[ℂ] B` or an algebra anti-equivalence `A ≃ₐ[ℂ] Bᵐᵒᵖ`. -/
theorem thm_four_one_part4_algEquiv {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] [IsPrimeRing B]
    (φ : A →ₗ[ℂ] B) (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    IsUnit (φ 1) ∧
      let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
      (∃ Φ : A ≃ₐ[ℂ] B, ∀ x : A, Φ x = ψ x) ∨
        (∃ Φ : A ≃ₐ[ℂ] Bᵐᵒᵖ, ∀ x : A, (Φ x).unop = ψ x) := by
  obtain ⟨h1, hstrong⟩ := thm_four_one_part2 φ hbij hd hφ
  let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
  have hψbij : Function.Bijective ψ := (ringInverse_mulLeft_bijective h1).comp hbij
  have hψ1 : ψ 1 = 1 := by
    simpa [ψ, LinearMap.comp_apply, LinearMap.mulLeft_apply] using Ring.inverse_mul_cancel (φ 1) h1
  exact ⟨h1, LinearMap.algEquiv_or_mulOpposite_of_bijective_isStrongInvertibilityPreserving
    ψ hψbij hψ1 hstrong⟩

/-- **Invertible fixed-product classification theorem**: for a bijective `ℂ`-linear map
`φ : A →ₗ[ℂ] B` between unital complex Banach algebras satisfying `φ a * φ b = d` whenever
`a * b = c` with `IsUnit d`, `φ 1` is a unit, `φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1`
on all units `x : A`, `ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ` strongly preserves
invertibility and is a Jordan ring homomorphism, and if `B` is prime then `ψ` is either
multiplicative or anti-multiplicative. -/
theorem thm_four_one {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →ₗ[ℂ] B)
    (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
    IsUnit (φ 1) ∧
      (∀ x : A, IsUnit x →
        IsUnit (φ x) ∧ φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1) ∧
      IsStrongInvertibilityPreserving ψ ∧
      IsJordanRingHom ψ ∧
      (IsPrimeRing B →
        (∀ x y : A, ψ (x * y) = ψ x * ψ y) ∨ (∀ x y : A, ψ (x * y) = ψ y * ψ x)) := by
  obtain ⟨h1, hinv⟩ := thm_four_one_part1 φ hbij hd hφ
  obtain ⟨_, hstrong⟩ := thm_four_one_part2 φ hbij hd hφ
  obtain ⟨_, hJ⟩ := thm_four_one_part3 φ hbij hd hφ
  refine ⟨h1, hinv, hstrong, hJ, fun hprime ↦ ?_⟩
  exact (thm_four_one_part4 φ hbij hd hφ).2

/-- **Invertible fixed-product classification theorem (`AlgEquiv` form)**: bundled equivalence
variant of `thm_four_one` yielding `A ≃ₐ[ℂ] B` or `A ≃ₐ[ℂ] Bᵐᵒᵖ` when `B` is prime. -/
theorem thm_four_one_algEquiv {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →ₗ[ℂ] B)
    (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) :
    let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
    IsUnit (φ 1) ∧
      (∀ x : A, IsUnit x →
        IsUnit (φ x) ∧ φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1) ∧
      IsStrongInvertibilityPreserving ψ ∧
      IsJordanRingHom ψ ∧
      (IsPrimeRing B →
        (∃ Φ : A ≃ₐ[ℂ] B, ∀ x : A, Φ x = ψ x) ∨
          (∃ Φ : A ≃ₐ[ℂ] Bᵐᵒᵖ, ∀ x : A, (Φ x).unop = ψ x)) := by
  obtain ⟨h1, hinv⟩ := thm_four_one_part1 φ hbij hd hφ
  obtain ⟨_, hstrong⟩ := thm_four_one_part2 φ hbij hd hφ
  obtain ⟨_, hJ⟩ := thm_four_one_part3 φ hbij hd hφ
  refine ⟨h1, hinv, hstrong, hJ, fun hprime ↦ ?_⟩
  exact (thm_four_one_part4_algEquiv φ hbij hd hφ).2

end MainTheorems

/-! ### 4. Matrix anti-homomorphism family, concrete noncentral witness, and central identity -/

section Remarks

open scoped Matrix

private lemma nonzero_scalar_of_matrix_inv_eq {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {α : ℂ} {C D U : Matrix n n ℂ} (hD : IsUnit D)
    (heq : α ^ 2 • (U * Cᵀ * Ring.inverse U) = Ring.inverse D) : α ≠ 0 := by
  intro h0
  rw [h0, sq, zero_mul, zero_smul] at heq
  have hmul : D * Ring.inverse D = 1 := Ring.mul_inverse_cancel D hD
  rw [← heq, mul_zero] at hmul
  have i₀ : n := Classical.arbitrary n
  have h10 := congrArg (fun M : Matrix n n ℂ ↦ M i₀ i₀) hmul
  simp at h10

/-- **General matrix anti-homomorphism family**: on `Matrix n n ℂ` (`[Fintype n] [DecidableEq n]`),
given `α : ℂ` and units `C, D, U` satisfying `α ^ 2 • (U * Cᵀ * Ring.inverse U) = Ring.inverse D`,
the `ℂ`-linear map `φ T = α • (D * U * Tᵀ * Ring.inverse U)` is bijective, preserves fixed
products at `(C, D)`, satisfies `φ 1 = α • D`, and makes `Ring.inverse (φ 1) * φ`
anti-multiplicative. -/
theorem remark_invertible_noncentral_antihom_general {n : Type*} [Fintype n] [DecidableEq n]
    (α : ℂ) (C D U : Matrix n n ℂ) (hC : IsUnit C) (hD : IsUnit D) (hU : IsUnit U)
    (heq : α ^ 2 • (U * Cᵀ * Ring.inverse U) = Ring.inverse D) :
    let φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
      α • ((LinearMap.mulRight ℂ (Ring.inverse U)) ∘ₗ (LinearMap.mulLeft ℂ (D * U)) ∘ₗ
        (Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap)
    Function.Bijective φ ∧ IsFixedProductPreserving φ C D ∧ φ 1 = α • D ∧
      ∀ X Y : Matrix n n ℂ,
        Ring.inverse (φ 1) * φ (X * Y) =
          (Ring.inverse (φ 1) * φ Y) * (Ring.inverse (φ 1) * φ X) := by
  intro φ
  have hφ_apply : ∀ T : Matrix n n ℂ, φ T = α • (D * U * Tᵀ * Ring.inverse U) := fun _ ↦ rfl
  have hφ1 : φ 1 = α • D := by
    rw [hφ_apply 1, Matrix.transpose_one, mul_one, mul_assoc D U, Ring.mul_inverse_cancel U hU,
      mul_one]
  rcases isEmpty_or_nonempty n with hemp | hne
  · refine ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _, hφ1, fun _ _ ↦ Subsingleton.elim _ _⟩
  · have hα : α ≠ 0 := nonzero_scalar_of_matrix_inv_eq hD heq
    let φInv : Matrix n n ℂ → Matrix n n ℂ :=
      fun Y ↦ (α⁻¹ • (Ring.inverse U * Ring.inverse D * Y * U))ᵀ
    have hbij : Function.Bijective φ := by
      refine Function.bijective_iff_has_inverse.mpr ⟨φInv, fun T ↦ ?_, fun Y ↦ ?_⟩
      · dsimp only [φInv]
        rw [hφ_apply T, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
          inv_mul_cancel₀ hα, one_smul]
        calc
          (Ring.inverse U * Ring.inverse D * (D * U * Tᵀ * Ring.inverse U) * U)ᵀ
              = ((Ring.inverse U * (Ring.inverse D * D) * U) * Tᵀ *
                  (Ring.inverse U * U))ᵀ := by simp only [mul_assoc]
          _ = T := by
                rw [Ring.inverse_mul_cancel D hD, mul_one, Ring.inverse_mul_cancel U hU,
                  one_mul, mul_one, Matrix.transpose_transpose]
      · dsimp only [φInv]
        rw [hφ_apply, Matrix.transpose_transpose, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          smul_smul, mul_inv_cancel₀ hα, one_smul]
        calc
          D * U * (Ring.inverse U * Ring.inverse D * Y * U) * Ring.inverse U
              = D * (U * Ring.inverse U) * Ring.inverse D * Y * (U * Ring.inverse U) := by
                simp only [mul_assoc]
          _ = Y := by
                rw [Ring.mul_inverse_cancel U hU, mul_one, mul_one,
                  Ring.mul_inverse_cancel D hD, one_mul]
    have hfp : IsFixedProductPreserving φ C D := fun A B hAB ↦ by
      obtain ⟨uC, huC⟩ := hC
      have hD_eq : D = (α⁻¹ ^ 2) • (U * (↑uC⁻¹ : Matrix n n ℂ)ᵀ * Ring.inverse U) := by
        have hright : (α ^ 2 • (U * Cᵀ * Ring.inverse U)) *
            ((α⁻¹ ^ 2) • (U * (↑uC⁻¹ : Matrix n n ℂ)ᵀ * Ring.inverse U)) = 1 := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← mul_pow,
            mul_inv_cancel₀ hα, one_pow, one_smul]
          calc
            U * Cᵀ * Ring.inverse U * (U * (↑uC⁻¹ : Matrix n n ℂ)ᵀ * Ring.inverse U)
                = U * (Cᵀ * (Ring.inverse U * U) * (↑uC⁻¹ : Matrix n n ℂ)ᵀ) *
                    Ring.inverse U := by simp only [mul_assoc]
            _ = U * ((↑uC⁻¹ : Matrix n n ℂ) * C)ᵀ * Ring.inverse U := by
                  rw [Ring.inverse_mul_cancel U hU, mul_one, Matrix.transpose_mul]
            _ = 1 := by
                  rw [← huC, uC.inv_mul, Matrix.transpose_one, mul_one,
                    Ring.mul_inverse_cancel U hU]
        rw [heq] at hright
        have hDmul := congrArg (D * ·) hright
        rw [← mul_assoc, Ring.mul_inverse_cancel D hD, one_mul, mul_one] at hDmul
        exact hDmul.symm
      have hB_inv_A : B * (↑uC⁻¹ : Matrix n n ℂ) * A = 1 := by
        have hA_mul : A * (B * (↑uC⁻¹ : Matrix n n ℂ)) = 1 := by
          rw [← mul_assoc, hAB, ← huC, uC.mul_inv]
        exact mul_eq_one_comm.mp hA_mul
      rw [hφ_apply A, hφ_apply B]
      conv_lhs => rhs; rw [hD_eq]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [show α * α⁻¹ ^ 2 * α = 1 by field_simp [hα], one_smul]
      calc
        D * U * Aᵀ * Ring.inverse U *
            (U * (↑uC⁻¹ : Matrix n n ℂ)ᵀ * Ring.inverse U * U * Bᵀ * Ring.inverse U)
            = D * U * (Aᵀ * (Ring.inverse U * U) * (↑uC⁻¹ : Matrix n n ℂ)ᵀ *
                (Ring.inverse U * U) * Bᵀ) * Ring.inverse U := by simp only [mul_assoc]
        _ = D * U * (B * (↑uC⁻¹ : Matrix n n ℂ) * A)ᵀ * Ring.inverse U := by
              rw [Ring.inverse_mul_cancel U hU, mul_one, mul_one, Matrix.transpose_mul,
                Matrix.transpose_mul]
              simp only [mul_assoc]
        _ = D := by
              rw [hB_inv_A, Matrix.transpose_one, mul_one, mul_assoc D U,
                Ring.mul_inverse_cancel U hU, mul_one]
    have hanti : ∀ X Y : Matrix n n ℂ,
        Ring.inverse (φ 1) * φ (X * Y) =
          (Ring.inverse (φ 1) * φ Y) * (Ring.inverse (φ 1) * φ X) := fun X Y ↦ by
      let v1 : (Matrix n n ℂ)ˣ :=
        { val := α • D
          inv := α⁻¹ • Ring.inverse D
          val_inv := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_inv_cancel₀ hα,
              one_smul, Ring.mul_inverse_cancel D hD]
          inv_val := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, inv_mul_cancel₀ hα,
              one_smul, Ring.inverse_mul_cancel D hD] }
      have hinv_φ1 : Ring.inverse (φ 1) = α⁻¹ • Ring.inverse D := by
        rw [hφ1]; exact Ring.inverse_unit v1
      have hconj : ∀ T : Matrix n n ℂ,
          Ring.inverse (φ 1) * φ T = U * Tᵀ * Ring.inverse U := fun T ↦ by
        rw [hinv_φ1, hφ_apply T, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          inv_mul_cancel₀ hα, one_smul]
        simp only [← mul_assoc, Ring.inverse_mul_cancel D hD, one_mul]
      rw [hconj (X * Y), hconj Y, hconj X, Matrix.transpose_mul]
      calc
        U * (Yᵀ * Xᵀ) * Ring.inverse U
            = U * Yᵀ * (Ring.inverse U * U) * Xᵀ * Ring.inverse U := by
              rw [Ring.inverse_mul_cancel U hU, mul_one, ← mul_assoc U Yᵀ Xᵀ]
        _ = (U * Yᵀ * Ring.inverse U) * (U * Xᵀ * Ring.inverse U) := by simp only [mul_assoc]
    exact ⟨hbij, hfp, hφ1, hanti⟩

section MatrixWitness

open scoped Matrix.Norms.Operator

/-- Explicit `2 × 2` complex matrix witness realizing the noncentral anti-homomorphism case: with
`C = diag(1, 2)`, `D = diag(1, 2⁻¹)`, `U = 1`, and `α = 1`, the map `φ T = D * Tᵀ` satisfies all
hypotheses and conclusions of the Banach fixed-product theorem, `φ 1 ∉ Set.center M₂(ℂ)`, and
`Ring.inverse (φ 1) * φ` is anti-multiplicative and fails multiplicativity. -/
theorem remark_invertible_noncentral_antihom_witness :
    let C : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else 2) else 0
    let D : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℂ) else (2 : ℂ)⁻¹) else 0
    ∃ φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ T : Matrix (Fin 2) (Fin 2) ℂ, φ T = D * Tᵀ) ∧
      Function.Bijective φ ∧
      IsUnit D ∧
      IsFixedProductPreserving φ C D ∧
      IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) ∧
      CompleteSpace (Matrix (Fin 2) (Fin 2) ℂ) ∧
      φ 1 ∉ Set.center (Matrix (Fin 2) (Fin 2) ℂ) ∧
      let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
      IsUnit (φ 1) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, IsUnit X →
        IsUnit (φ X) ∧ φ (Ring.inverse X) = φ 1 * Ring.inverse (φ X) * φ 1) ∧
      IsStrongInvertibilityPreserving ψ ∧
      IsJordanRingHom ψ ∧
      (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, ψ (X * Y) = ψ Y * ψ X) ∧
      ¬ (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ, ψ (X * Y) = ψ X * ψ Y) := by
  intro C D
  have hCD : C * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, D, Matrix.mul_apply]
  have hDC : D * C = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, D, Matrix.mul_apply]
  let uC : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨C, D, hCD, hDC⟩
  let uD : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨D, C, hDC, hCD⟩
  have hC : IsUnit C := ⟨uC, rfl⟩
  have hD : IsUnit D := ⟨uD, rfl⟩
  have hCT : Cᵀ = C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C]
  have heq : (1 : ℂ) ^ 2 • ((1 : Matrix (Fin 2) (Fin 2) ℂ) * Cᵀ *
      Ring.inverse (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Ring.inverse D := by
    rw [one_pow, one_smul, one_mul, Ring.inverse_one, mul_one, hCT]
    exact (Ring.inverse_unit uD).symm
  let φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    (1 : ℂ) • ((LinearMap.mulRight ℂ (Ring.inverse (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∘ₗ
      (LinearMap.mulLeft ℂ (D * 1)) ∘ₗ
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap)
  obtain ⟨hbij, hfp, hφ1, hanti⟩ :=
    remark_invertible_noncentral_antihom_general (1 : ℂ) C D 1 hC hD isUnit_one heq
  have hφ_eq : ∀ T : Matrix (Fin 2) (Fin 2) ℂ, φ T = D * Tᵀ := fun T ↦ by
    change (1 : ℂ) • (D * 1 * Tᵀ * Ring.inverse (1 : Matrix (Fin 2) (Fin 2) ℂ)) = D * Tᵀ
    rw [one_smul, mul_one, Ring.inverse_one, mul_one]
  have hncenter : φ 1 ∉ Set.center (Matrix (Fin 2) (Fin 2) ℂ) := fun hc ↦ by
    have hcomm := Semigroup.mem_center_iff.mp hc (Matrix.single 0 1 (1 : ℂ))
    rw [hφ1, one_smul] at hcomm
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hcomm
    simp [D, Matrix.mul_apply] at h01
  obtain ⟨h1, hinv, hstrong, hJ, _⟩ := thm_four_one φ hbij hD hfp
  have hnm : ¬ (∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) (X * Y) =
        (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) X *
          (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) Y) := fun hm ↦ by
    have h0 := hm (Matrix.single 0 0 (1 : ℂ)) (Matrix.single 0 1 (1 : ℂ))
    have hψ_eq : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,
        (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) T = Tᵀ := fun T ↦ by
      change Ring.inverse (φ 1) * φ T = Tᵀ
      rw [hφ1, one_smul, Ring.inverse_unit uD, hφ_eq T, ← mul_assoc, uD.inv_mul, one_mul]
    rw [hψ_eq, hψ_eq, hψ_eq] at h0
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h0
    simp [Matrix.mul_apply] at h10
  exact ⟨φ, hφ_eq, hbij, hD, hfp, inferInstance, inferInstance, hncenter,
    h1, hinv, hstrong, hJ, hanti, hnm⟩

end MatrixWitness

/-- **Central normalization identity**: under the hypotheses of the invertible fixed-product
theorem, if `φ 1 ∈ Set.center B`, then `φ x * φ (Ring.inverse x) = φ y * φ (Ring.inverse y)` for
all units `x, y : A`. -/
theorem remark_central_unit_mul_inv_eq {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B] (φ : A →ₗ[ℂ] B)
    (hbij : Function.Bijective φ) {c : A} {d : B} (hd : IsUnit d)
    (hφ : IsFixedProductPreserving φ c d) (hcenter : φ 1 ∈ Set.center B) :
    ∀ x y : A, IsUnit x → IsUnit y → φ x * φ (Ring.inverse x) = φ y * φ (Ring.inverse y) := by
  obtain ⟨_, hinv⟩ := thm_four_one_part1 φ hbij hd hφ
  have hconst : ∀ z : A, IsUnit z → φ z * φ (Ring.inverse z) = φ 1 * φ 1 := fun z hz ↦ by
    obtain ⟨hφz, hφz_inv⟩ := hinv z hz
    rw [hφz_inv, ← mul_assoc (φ z), ← mul_assoc (φ z),
      Semigroup.mem_center_iff.mp hcenter (φ z), mul_assoc (φ 1),
      Ring.mul_inverse_cancel (φ z) hφz, mul_one]
  intro x y hx hy
  exact (hconst x hx).trans (hconst y hy).symm

end Remarks

/-! ### 5. Intended-domain joint witness on `B(ℓ²(ℕ, ℂ))` -/

section L2Witness

private noncomputable def l2SignFlip0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if n = 0 then -(x n) else x n, by
        refine (lp.memℓp x).mono' fun n ↦ ?_
        split_ifs <;> simp⟩
      map_add' := fun x y ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp [add_comm]
      map_smul' := fun c x ↦ by
        ext n
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply]
        split_ifs <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) fun n ↦ ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;> simp)

private lemma l2SignFlip0_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2SignFlip0 x n = if n = 0 then -(x n) else x n := rfl

private lemma l2SignFlip0_mul_self : l2SignFlip0 * l2SignFlip0 = 1 := by
  ext x n
  change l2SignFlip0 (l2SignFlip0 x) n = x n
  by_cases hn : n = 0 <;> simp [l2SignFlip0_apply, hn]

private noncomputable def l2Shift01 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ lp.single 2 0 (x 1)
      map_add' := fun x y ↦ by
        ext n
        simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext n
        simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
          Pi.single_apply]
        split_ifs <;> simp }
    1
    (fun x ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [lp.norm_single (by norm_num)]
      exact lp.norm_apply_le_norm (by norm_num) x 1)

private lemma l2Shift01_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2Shift01 x n = if n = 0 then x 1 else 0 := by
  change (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (x 1)) n = _
  simp [lp.single_apply, Pi.single_apply]

/-- Intended-domain joint witness on the infinite-dimensional non-commutative prime complex Banach
algebra `B(ℓ²(ℕ, ℂ))`: for the sign-flip involution `u` on coordinate `0`, the scaled inner
conjugation `φ T = (3 : ℂ) • (u * T * u)` with `c = (4 : ℂ) • 1` and `d = (36 : ℂ) • 1`
jointly satisfies every hypothesis and conclusion of `thm_four_one`, with `IsUnit c`, `φ 1 ≠ 1`,
and `LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ ≠ LinearMap.id`. -/
theorem l2NatComplex_section4_joint_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    ¬ FiniteDimensional ℂ H ∧
      (∃ S T : H →L[ℂ] H, S * T ≠ T * S) ∧
      IsPrimeRing (H →L[ℂ] H) ∧
      CompleteSpace (H →L[ℂ] H) ∧
      ∃ (u : H →L[ℂ] H) (φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) (c d : H →L[ℂ] H),
        u * u = 1 ∧ u ≠ 1 ∧
        (∀ T : H →L[ℂ] H, φ T = (3 : ℂ) • (u * T * u)) ∧
        c = (4 : ℂ) • (1 : H →L[ℂ] H) ∧
        d = (36 : ℂ) • (1 : H →L[ℂ] H) ∧
        Function.Bijective φ ∧
        IsUnit d ∧
        IsFixedProductPreserving φ c d ∧
        IsUnit c ∧
        φ 1 ≠ 1 ∧
        let ψ := LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ
        ψ ≠ LinearMap.id ∧
        IsUnit (φ 1) ∧
        (∀ x : H →L[ℂ] H, IsUnit x →
          IsUnit (φ x) ∧ φ (Ring.inverse x) = φ 1 * Ring.inverse (φ x) * φ 1) ∧
        IsStrongInvertibilityPreserving ψ ∧
        IsJordanRingHom ψ ∧
        (∀ x y : H →L[ℂ] H, ψ (x * y) = ψ x * ψ y) := by
  intro H
  let e0 : H := lp.single 2 0 (1 : ℂ)
  let e1 : H := lp.single 2 1 (1 : ℂ)
  have : Nontrivial H := ⟨⟨e0, 0, fun h ↦ by
    have heval := congrArg (fun f : H ↦ f 0) h
    simp [e0, lp.single_apply] at heval⟩⟩
  have hprime : IsPrimeRing (H →L[ℂ] H) := ContinuousLinearMap.instIsPrimeRing ℂ H
  have hnoncomm : l2SignFlip0 * l2Shift01 ≠ l2Shift01 * l2SignFlip0 := fun h ↦ by
    have heval := congrArg (fun T : H →L[ℂ] H ↦ T e1 0) h
    change l2SignFlip0 (l2Shift01 e1) 0 = l2Shift01 (l2SignFlip0 e1) 0 at heval
    simp [l2SignFlip0_apply, l2Shift01_apply, e1] at heval
    norm_num at heval
  have hu_ne_1 : l2SignFlip0 ≠ 1 := fun h ↦ by
    have heval := congrArg (fun T : H →L[ℂ] H ↦ T e0 0) h
    change l2SignFlip0 e0 0 = e0 0 at heval
    simp [l2SignFlip0_apply, e0, lp.single_apply] at heval
    norm_num at heval
  let φ : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    (3 : ℂ) • ((LinearMap.mulRight ℂ l2SignFlip0) ∘ₗ (LinearMap.mulLeft ℂ l2SignFlip0))
  have hφ_apply : ∀ T : H →L[ℂ] H, φ T = (3 : ℂ) • (l2SignFlip0 * T * l2SignFlip0) :=
    fun _ ↦ rfl
  let c : H →L[ℂ] H := (4 : ℂ) • (1 : H →L[ℂ] H)
  let d : H →L[ℂ] H := (36 : ℂ) • (1 : H →L[ℂ] H)
  have hbij : Function.Bijective φ := by
    let φInv : (H →L[ℂ] H) → (H →L[ℂ] H) :=
      fun T ↦ (3 : ℂ)⁻¹ • (l2SignFlip0 * T * l2SignFlip0)
    refine Function.bijective_iff_has_inverse.mpr ⟨φInv, fun T ↦ ?_, fun T ↦ ?_⟩
    · dsimp only [φInv]
      rw [hφ_apply T, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
        show (3 : ℂ)⁻¹ * 3 = 1 by norm_num, one_smul]
      simp only [mul_assoc, l2SignFlip0_mul_self, mul_one]
      rw [← mul_assoc, l2SignFlip0_mul_self, one_mul]
    · dsimp only [φInv]
      rw [hφ_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
        show (3 : ℂ) * (3 : ℂ)⁻¹ = 1 by norm_num, one_smul]
      simp only [mul_assoc, l2SignFlip0_mul_self, mul_one]
      rw [← mul_assoc, l2SignFlip0_mul_self, one_mul]
  let ud : (H →L[ℂ] H)ˣ :=
    { val := d
      inv := (36 : ℂ)⁻¹ • (1 : H →L[ℂ] H)
      val_inv := by simp [d, Algebra.mul_smul_comm, smul_smul]
      inv_val := by simp [d, Algebra.mul_smul_comm, smul_smul] }
  have hd : IsUnit d := ⟨ud, rfl⟩
  have hfp : IsFixedProductPreserving φ c d := fun A B hAB ↦ by
    rw [hφ_apply A, hφ_apply B, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    calc
      ((3 : ℂ) * 3) • (l2SignFlip0 * A * l2SignFlip0 * (l2SignFlip0 * B * l2SignFlip0))
          = (9 : ℂ) • (l2SignFlip0 * A * (l2SignFlip0 * l2SignFlip0) * B * l2SignFlip0) := by
            norm_num; simp only [mul_assoc]
      _ = (9 : ℂ) • (l2SignFlip0 * (A * B) * l2SignFlip0) := by
            rw [l2SignFlip0_mul_self, mul_one]; simp only [mul_assoc]
      _ = (9 : ℂ) • (l2SignFlip0 * ((4 : ℂ) • (1 : H →L[ℂ] H)) * l2SignFlip0) := by rw [hAB]
      _ = d := by
            rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, mul_one,
              l2SignFlip0_mul_self]
            norm_num [d]
  have hc : IsUnit c := isUnit_of_bijective_isFixedProductPreserving_isUnit φ hbij hd hfp
  have hφ1_eq : φ 1 = (3 : ℂ) • (1 : H →L[ℂ] H) := by
    rw [hφ_apply 1, mul_one, l2SignFlip0_mul_self]
  have hφ1_ne : φ 1 ≠ 1 := fun h ↦ by
    have heval := congrArg (fun T : H →L[ℂ] H ↦ (T e0 : H) 0) h
    rw [hφ1_eq, smul_apply, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply] at heval
    simp [e0, lp.single_apply] at heval
  let u3 : (H →L[ℂ] H)ˣ :=
    { val := (3 : ℂ) • (1 : H →L[ℂ] H)
      inv := (3 : ℂ)⁻¹ • (1 : H →L[ℂ] H)
      val_inv := by simp [Algebra.mul_smul_comm, smul_smul]
      inv_val := by simp [Algebra.mul_smul_comm, smul_smul] }
  have hinv_φ1 : Ring.inverse (φ 1) = (3 : ℂ)⁻¹ • (1 : H →L[ℂ] H) := by
    rw [hφ1_eq]; exact Ring.inverse_unit u3
  have hψ_apply : ∀ T : H →L[ℂ] H,
      (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) T = l2SignFlip0 * T * l2SignFlip0 :=
    fun T ↦ by
      change Ring.inverse (φ 1) * φ T = l2SignFlip0 * T * l2SignFlip0
      rw [hinv_φ1, hφ_apply T, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        show (3 : ℂ)⁻¹ * 3 = 1 by norm_num, one_smul, one_mul]
  have hψ_ne_id : LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ ≠ LinearMap.id := fun h ↦ by
    have hT := congrArg (fun L : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) ↦ L l2Shift01 e1 0) h
    change ((LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) l2Shift01) e1 0 = l2Shift01 e1 0 at hT
    rw [hψ_apply l2Shift01] at hT
    change l2SignFlip0 (l2Shift01 (l2SignFlip0 e1)) 0 = l2Shift01 e1 0 at hT
    simp [l2SignFlip0_apply, l2Shift01_apply, e1] at hT
    norm_num at hT
  have hψ_mul : ∀ x y : H →L[ℂ] H,
      (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) (x * y) =
        (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) x *
          (LinearMap.mulLeft ℂ (Ring.inverse (φ 1)) ∘ₗ φ) y := fun x y ↦ by
    rw [hψ_apply (x * y), hψ_apply x, hψ_apply y]
    calc
      l2SignFlip0 * (x * y) * l2SignFlip0
          = l2SignFlip0 * x * (l2SignFlip0 * l2SignFlip0) * y * l2SignFlip0 := by
            rw [l2SignFlip0_mul_self, mul_one]; simp only [mul_assoc]
      _ = (l2SignFlip0 * x * l2SignFlip0) * (l2SignFlip0 * y * l2SignFlip0) := by
            simp only [mul_assoc]
  obtain ⟨h1, hinv, hstrong, hJ, _⟩ := thm_four_one φ hbij hd hfp
  exact ⟨lp.not_finiteDimensional_l2_nat_complex, ⟨l2SignFlip0, l2Shift01, hnoncomm⟩, hprime,
    inferInstance, l2SignFlip0, φ, c, d, l2SignFlip0_mul_self, hu_ne_1, hφ_apply, rfl, rfl, hbij,
    hd, hfp, hc, hφ1_ne, hψ_ne_id, h1, hinv, hstrong, hJ, hψ_mul⟩

end L2Witness

end Papers.arxiv_2201_12912
