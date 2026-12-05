module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Furthur
   developements regarding Euler equation xyz(x+y+z)=a", arXiv:2209.08157 (v1),
   https://arxiv.org/abs/2209.08157v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08157.FourVarAlgebra
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Appendix (Infinitude): Nagell–Lutz Infinite Order and Infinitely Many Four-Variable Solutions

Formalizes the infinitude results in the Appendix of Tomita and Couto (`arXiv:2209.08157v1`):
1. Infinite additive order of the base point `P` on `E₃ = fourVarCurve a t` via Nagell–Lutz over
   `ℤ` (for arbitrary `a ∈ ℚˣ`) and over `ℚ[t]` (for `RatFunc ℚ`).
2. Infinitely many distinct rational solutions `(w, x, y, z) ∈ ℚ⁴` and infinitely many distinct
   parametric solutions `(w(t), x(t), y(t), z(t)) ∈ (ℚ(t))⁴` for arbitrary `a : ℚ`
   (including `a = 0`).

## Main declarations

- `fourVarBasePoint_not_isOfFinAddOrder`: infinite order of `P` on `E₃` for nonzero `a : ℚ`.
- `infinite_fourVar_rat_solutions_zero`, `infinite_fourVar_rat_solutions`,
  `infinite_fourVar_parametric_solutions`: infinitely many rational and rational-function
  solutions in `InFourVarFamily` for arbitrary `a : ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Appendix (lines 338,
  382–401).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2209_08157

private lemma two_mul_cube_add_cube_ne_zero {p q : ℤ} (hcop : Int.gcd p q = 1) :
    2 * p ^ 3 + q ^ 3 ≠ 0 := by
  intro h
  have hq2 : (2 : ℤ) ∣ q ^ 3 := ⟨-p ^ 3, by linear_combination h⟩
  rcases Int.prime_two.dvd_of_dvd_pow hq2 with ⟨k, rfl⟩
  have hp3 : p ^ 3 = -4 * k ^ 3 := by
    have : 2 * (p ^ 3 + 4 * k ^ 3) = 0 := by linear_combination h
    omega
  have hp2 : (2 : ℤ) ∣ p ^ 3 := ⟨-2 * k ^ 3, by rw [hp3]; ring⟩
  have hg := Int.dvd_gcd (Int.prime_two.dvd_of_dvd_pow hp2) ⟨k, rfl⟩
  norm_cast at hg
  rw [hcop] at hg; omega

private lemma four_mul_cube_add_cube_ne_zero {p q : ℤ} (hcop : Int.gcd p q = 1) :
    4 * p ^ 3 + q ^ 3 ≠ 0 := by
  intro h
  have hq2 : (2 : ℤ) ∣ q ^ 3 := ⟨-2 * p ^ 3, by linear_combination h⟩
  rcases Int.prime_two.dvd_of_dvd_pow hq2 with ⟨k, rfl⟩
  have hp3 : p ^ 3 = -2 * k ^ 3 := by
    have : 4 * (p ^ 3 + 2 * k ^ 3) = 0 := by linear_combination h
    omega
  have hp2 : (2 : ℤ) ∣ p ^ 3 := ⟨-k ^ 3, by rw [hp3]; ring⟩
  have hg := Int.dvd_gcd (Int.prime_two.dvd_of_dvd_pow hp2) ⟨k, rfl⟩
  norm_cast at hg
  rw [hcop] at hg; omega

private lemma rat_mul_cube_add_one_ne_zero {a : ℚ} {c : ℤ}
    (hc : ∀ {p q : ℤ}, Int.gcd p q = 1 → c * p ^ 3 + q ^ 3 ≠ 0) :
    (c : ℚ) * a ^ 3 + 1 ≠ 0 := by
  intro h
  have hq : ((a.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast a.pos.ne'
  have ha_eq : a = (a.num : ℚ) / ((a.den : ℤ) : ℚ) := by push_cast; exact (Rat.num_div_den a).symm
  have hrat : ((c : ℚ) * a ^ 3 + 1) * ((a.den : ℤ) : ℚ) ^ 3 = 0 := by rw [h, zero_mul]
  nth_rw 1 [ha_eq] at hrat; field_simp at hrat
  have hcop : Int.gcd a.num (a.den : ℤ) = 1 := a.reduced
  exact hc hcop (by exact_mod_cast hrat)

private def fourVarIntCurve (p q t₀ : ℤ) : WeierstrassCurve ℤ where
  a₁ := -4 * p * q ^ 4 * t₀ ^ 5
  a₂ := 4 * p * q ^ 4 * t₀ ^ 5 - 4 * p ^ 2 * q ^ 8 * t₀ ^ 10
  a₃ := -8 * q ^ 15 * t₀ ^ 15
  a₄ := -16 * q ^ 15 * t₀ ^ 15
  a₆ := -64 * p * q ^ 19 * t₀ ^ 20 + 64 * p ^ 2 * q ^ 23 * t₀ ^ 25

private lemma fourVarIntCurve_baseChange (a : ℚ) (t₀ : ℤ) :
    (fourVarIntCurve a.num (a.den : ℤ) t₀).baseChange ℚ =
      fourVarCurve a ((a.den : ℚ) * (t₀ : ℚ)) := by
  have hnum : (a.num : ℚ) = a * (a.den : ℚ) := (Rat.mul_den_eq_num a).symm
  ext
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, fourVarIntCurve,
      fourVarCurve_a₁, algebraMap_int_eq, Int.coe_castRingHom]
    push_cast; rw [hnum]; ring
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, fourVarIntCurve,
      fourVarCurve_a₂, algebraMap_int_eq, Int.coe_castRingHom]
    push_cast; rw [hnum]; ring
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, fourVarIntCurve,
      fourVarCurve_a₃, algebraMap_int_eq, Int.coe_castRingHom]
    push_cast; ring
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, fourVarIntCurve,
      fourVarCurve_a₄, algebraMap_int_eq, Int.coe_castRingHom]
    push_cast; ring
  · simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, fourVarIntCurve,
      fourVarCurve_a₆, algebraMap_int_eq, Int.coe_castRingHom]
    push_cast; rw [hnum]; ring

private lemma isOfFinAddOrder_curve_eq_iff {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} (hW : W₁ = W₂) {x y : K}
    (hns₁ : W₁.toAffine.Nonsingular x y) (hns₂ : W₂.toAffine.Nonsingular x y) :
    IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns₁) ↔
      IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns₂) := by
  subst hW; rfl

private lemma fourVar_num_rem_id {R : Type*} [CommRing R] (p q t₀ : R) :
    let den := q ^ 4 * (2 * p ^ 3 + q ^ 3) * t₀ ^ 5 - 2 * p ^ 2
    let u := q ^ 4 * (2 * p ^ 3 + q ^ 3) * t₀ ^ 5
    let num := 16 *
      (q ^ 16 * (-p ^ 2 * q ^ 6 - 2 * p ^ 5 * q ^ 3 + p ^ 8) * t₀ ^ 20 +
        q ^ 12 * (-2 * p ^ 4 * q ^ 3 - p * q ^ 6 - 4 * p ^ 7) * t₀ ^ 15 +
        q ^ 8 * (q ^ 6 + 6 * p ^ 6 + 6 * p ^ 3 * q ^ 3) * t₀ ^ 10 +
        q ^ 4 * (-2 * p ^ 2 * q ^ 3 - 4 * p ^ 5) * t₀ ^ 5 + p ^ 4)
    (2 * p ^ 3 + q ^ 3) ^ 4 * num - 16 * p ^ 4 * q ^ 6 * (4 * p ^ 3 + q ^ 3) ^ 2 =
      den * (16 * (-p ^ 2 * q ^ 6 - 2 * p ^ 5 * q ^ 3 + p ^ 8) *
          (u ^ 3 + 2 * p ^ 2 * u ^ 2 + 4 * p ^ 4 * u + 8 * p ^ 6) +
        16 * (2 * p ^ 3 + q ^ 3) * (-2 * p ^ 4 * q ^ 3 - p * q ^ 6 - 4 * p ^ 7) *
          (u ^ 2 + 2 * p ^ 2 * u + 4 * p ^ 4) +
        16 * (2 * p ^ 3 + q ^ 3) ^ 2 * (q ^ 6 + 6 * p ^ 6 + 6 * p ^ 3 * q ^ 3) *
          (u + 2 * p ^ 2) +
        16 * (2 * p ^ 3 + q ^ 3) ^ 3 * (-2 * p ^ 2 * q ^ 3 - 4 * p ^ 5)) := by
  dsimp only; ring

/-- For every nonzero `a : ℚ`, there exists `t : ℚ` (`t ≠ 0`) such that the base point `P` on
`fourVarCurve a t` is nonsingular and has infinite order. -/
theorem fourVarBasePoint_not_isOfFinAddOrder {a : ℚ} (ha : a ≠ 0) :
    ∃ (t : ℚ) (hns : (fourVarCurve a t).toAffine.Nonsingular
      (fourVarCurveBaseCoords a t).1 (fourVarCurveBaseCoords a t).2),
      t ≠ 0 ∧ (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2 ≠ 0 ∧
        ¬ IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns) := by
  obtain ⟨p, hp_eq⟩ : ∃ p : ℤ, p = a.num := ⟨_, rfl⟩
  obtain ⟨q, hq_eq⟩ : ∃ q : ℤ, q = (a.den : ℤ) := ⟨_, rfl⟩
  have hp : p ≠ 0 := hp_eq ▸ Rat.num_ne_zero.mpr ha
  have hq_pos : 0 < q := hq_eq ▸ Int.natCast_pos.mpr a.pos
  have hq : 1 ≤ q := by omega
  have hcop : Int.gcd p q = 1 := hp_eq ▸ hq_eq ▸ a.reduced
  have h2pq : 2 * p ^ 3 + q ^ 3 ≠ 0 := two_mul_cube_add_cube_ne_zero hcop
  have h4pq : 4 * p ^ 3 + q ^ 3 ≠ 0 := four_mul_cube_add_cube_ne_zero hcop
  obtain ⟨R, hR_eq⟩ : ∃ R : ℤ, R = 16 * p ^ 4 * q ^ 6 * (4 * p ^ 3 + q ^ 3) ^ 2 := ⟨_, rfl⟩
  obtain ⟨t₀, ht₀_eq⟩ : ∃ t₀ : ℤ, t₀ = R + 2 * p ^ 2 + 2 := ⟨_, rfl⟩
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  have ht₀_pos : 0 < t₀ := by have : 0 ≤ 2 * p ^ 2 := (by positivity); omega
  set t : ℚ := (q : ℚ) * (t₀ : ℚ)
  have hq_rat : (q : ℚ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have ht : t ≠ 0 := mul_ne_zero hq_rat (by exact_mod_cast ht₀_pos.ne')
  have ha_eq : a = (p : ℚ) / (q : ℚ) := by
    rw [hp_eq, hq_eq]; push_cast; exact (Rat.num_div_den a).symm
  obtain ⟨den, hden_eq⟩ : ∃ den : ℤ, den = q ^ 4 * (2 * p ^ 3 + q ^ 3) * t₀ ^ 5 - 2 * p ^ 2 :=
    ⟨_, rfl⟩
  have hden_gt : R < |den| := by
    have hq4 : 1 ≤ q ^ 4 := one_le_pow₀ hq
    have ht₀5 : t₀ ≤ t₀ ^ 5 := le_self_pow₀ (by omega) (by decide)
    have h2pq_abs : 1 ≤ |2 * p ^ 3 + q ^ 3| := Int.one_le_abs h2pq
    have h1 : 1 ≤ q ^ 4 * |2 * p ^ 3 + q ^ 3| := by nlinarith
    have hprod_abs : t₀ ≤ |q ^ 4 * (2 * p ^ 3 + q ^ 3) * t₀ ^ 5| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q ^ 4),
        abs_of_nonneg (by positivity : (0 : ℤ) ≤ t₀ ^ 5)]
      nlinarith
    have htri := abs_sub_abs_le_abs_sub (q ^ 4 * (2 * p ^ 3 + q ^ 3) * t₀ ^ 5) (2 * p ^ 2)
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * p ^ 2), ← hden_eq] at htri
    linarith
  have hden_ne : den ≠ 0 := fun h ↦ by rw [h, abs_zero] at hden_gt; omega
  have hden_rat : (den : ℚ) ≠ 0 := by exact_mod_cast hden_ne
  have hd_eq : (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2 = (den : ℚ) / (q : ℚ) ^ 2 := by
    dsimp only [t]; rw [hden_eq, ha_eq]; push_cast; field_simp
  have hd : (2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2 ≠ 0 :=
    hd_eq ▸ div_ne_zero hden_rat (pow_ne_zero 2 hq_rat)
  have hns : (fourVarCurve a t).toAffine.Nonsingular
      (fourVarCurveBaseCoords a t).1 (fourVarCurveBaseCoords a t).2 :=
    fourVarBasePoint_nonsingular (by norm_num) ht hd
  refine ⟨t, hns, ht, hd, fun htor ↦ ?_⟩
  obtain ⟨hns₂, h2P⟩ := fourVarBasePoint_double_coords (by norm_num) ht hd hns
  have htor₂ : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns₂) := h2P ▸ htor.nsmul
  have hcurve_eq : (fourVarIntCurve p q t₀).baseChange ℚ = fourVarCurve a t := by
    dsimp only [t]; rw [hp_eq, hq_eq]; exact fourVarIntCurve_baseChange a t₀
  set X₂ := 4 * ((-a ^ 2 - 2 * a ^ 5 + a ^ 8) * t ^ 20 +
      (-2 * a ^ 4 - a - 4 * a ^ 7) * t ^ 15 +
      (1 + 6 * a ^ 6 + 6 * a ^ 3) * t ^ 10 +
      (-2 * a ^ 2 - 4 * a ^ 5) * t ^ 5 + a ^ 4) /
    ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 2
  set Y₂ := 8 * (t ^ 10 * a ^ 4 - 2 * t ^ 5 * a ^ 3 + a ^ 2 - t ^ 5) *
    (3 * a ^ 8 * t ^ 20 - 8 * a ^ 7 * t ^ 15 + 6 * a ^ 6 * t ^ 10 + 6 * a ^ 5 * t ^ 20 -
      6 * a ^ 4 * t ^ 15 - a ^ 4 - 2 * a ^ 3 * t ^ 10 + 2 * a ^ 2 * t ^ 20 +
      2 * a ^ 2 * t ^ 5 - t ^ 10) /
    ((2 * a ^ 3 + 1) * t ^ 5 - 2 * a ^ 2) ^ 3
  have hns₂_int : ((fourVarIntCurve p q t₀).baseChange ℚ).toAffine.Nonsingular X₂ Y₂ :=
    hcurve_eq ▸ hns₂
  have htor₂_int : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns₂_int) :=
    (isOfFinAddOrder_curve_eq_iff hcurve_eq hns₂_int hns₂).mpr htor₂
  have h4X₂_int : IsLocalization.IsInteger ℤ (4 * X₂) := by
    rcases WeierstrassCurve.isInteger_or_order_two_of_torsion_rat
        (W := fourVarIntCurve p q t₀) hns₂_int htor₂_int with
      ⟨⟨m, hm⟩, _⟩ | ⟨_, h4x, _⟩
    · exact ⟨4 * m, by rw [map_mul, map_ofNat, hm]⟩
    · exact h4x
  obtain ⟨num, hnum_eq⟩ : ∃ num : ℤ, num = 16 *
      (q ^ 16 * (-p ^ 2 * q ^ 6 - 2 * p ^ 5 * q ^ 3 + p ^ 8) * t₀ ^ 20 +
        q ^ 12 * (-2 * p ^ 4 * q ^ 3 - p * q ^ 6 - 4 * p ^ 7) * t₀ ^ 15 +
        q ^ 8 * (q ^ 6 + 6 * p ^ 6 + 6 * p ^ 3 * q ^ 3) * t₀ ^ 10 +
        q ^ 4 * (-2 * p ^ 2 * q ^ 3 - 4 * p ^ 5) * t₀ ^ 5 + p ^ 4) := ⟨_, rfl⟩
  have h4X₂_eq : 4 * X₂ = (num : ℚ) / (den : ℚ) ^ 2 := by
    dsimp only [X₂, t]; rw [hnum_eq, hden_eq, ha_eq]; push_cast; field_simp; ring
  rcases h4X₂_int with ⟨m, hm⟩
  rw [algebraMap_int_eq, Int.coe_castRingHom, h4X₂_eq, eq_div_iff (pow_ne_zero 2 hden_rat)] at hm
  simp only at hm
  norm_cast at hm
  have hden_dvd_num : den ∣ num := ⟨m * den, by rw [← hm]; ring⟩
  have hrem := fourVar_num_rem_id p q t₀
  rw [← hden_eq, ← hnum_eq, ← hR_eq] at hrem
  have hden_dvd_R : den ∣ R := by
    have hsub := dvd_sub (dvd_mul_of_dvd_right hden_dvd_num ((2 * p ^ 3 + q ^ 3) ^ 4)) ⟨_, hrem⟩
    rwa [sub_sub_cancel] at hsub
  rw [← Int.natAbs_dvd_natAbs] at hden_dvd_R
  have hle_nat := Nat.le_of_dvd (Int.natAbs_pos.mpr hR_pos.ne') hden_dvd_R
  have hR_abs : (R.natAbs : ℤ) = R := Int.natAbs_of_nonneg hR_pos.le
  have hden_abs : (den.natAbs : ℤ) = |den| := Int.natCast_natAbs den
  omega

private lemma finite_roots_image {K : Type*} [Field K] (p : Polynomial K) (hp : p ≠ 0)
    (g : K → K × K) :
    {Q : K × K | ∃ x : K, p.IsRoot x ∧ Q = g x}.Finite := by
  classical
  have hroots : {x : K | p.IsRoot x}.Finite := by
    refine Set.Finite.subset p.roots.toFinset.finite_toSet fun x hx ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]; exact hx
  exact (hroots.image g).subset (by rintro Q ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)

private lemma finite_curve_line_section {K : Type*} [Field K] (a t m X₀ : K) :
    {Q : K × K | (fourVarCurve a t).toAffine.Equation Q.1 Q.2 ∧ Q.2 = m * (Q.1 - X₀)}.Finite := by
  let W := fourVarCurve a t
  let P : Polynomial K := Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
    Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆ -
    (Polynomial.C m * (Polynomial.X - Polynomial.C X₀)) ^ 2 -
    Polynomial.C W.a₁ * Polynomial.X * (Polynomial.C m * (Polynomial.X - Polynomial.C X₀)) -
    Polynomial.C W.a₃ * (Polynomial.C m * (Polynomial.X - Polynomial.C X₀))
  have hP_ne : P ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun f : Polynomial K ↦ f.coeff 3) h
    have hpow : (Polynomial.C m * (Polynomial.X - Polynomial.C X₀)) ^ 2 =
        Polynomial.C (m ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (-2 * m ^ 2 * X₀) * Polynomial.X + Polynomial.C (m ^ 2 * X₀ ^ 2) := by
      simp only [map_mul, map_pow, map_neg, map_ofNat]; ring
    have hlin1 : Polynomial.C W.a₁ * Polynomial.X *
        (Polynomial.C m * (Polynomial.X - Polynomial.C X₀)) =
        Polynomial.C (W.a₁ * m) * Polynomial.X ^ 2 +
          Polynomial.C (-W.a₁ * m * X₀) * Polynomial.X := by simp only [map_mul, map_neg]; ring
    have hlin2 : Polynomial.C W.a₃ * (Polynomial.C m * (Polynomial.X - Polynomial.C X₀)) =
        Polynomial.C (W.a₃ * m) * Polynomial.X + Polynomial.C (-W.a₃ * m * X₀) := by
      simp only [map_mul, map_neg]; ring
    simp only [P, hpow, hlin1, hlin2, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X] at hc
    norm_num at hc
  refine (finite_roots_image P hP_ne fun x ↦ (x, m * (x - X₀))).subset ?_
  rintro ⟨x, y⟩ ⟨heq, hy⟩
  refine ⟨x, ?_, Prod.ext rfl hy⟩
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  rw [Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [hy] at heq
  linear_combination -heq

private lemma finite_curve_vertical_section {K : Type*} [Field K] (a t X₀ : K) :
    {Q : K × K | (fourVarCurve a t).toAffine.Equation Q.1 Q.2 ∧ Q.1 = X₀}.Finite := by
  let W := fourVarCurve a t
  let P : Polynomial K := Polynomial.X ^ 2 + Polynomial.C (W.a₁ * X₀ + W.a₃) * Polynomial.X -
    Polynomial.C (X₀ ^ 3 + W.a₂ * X₀ ^ 2 + W.a₄ * X₀ + W.a₆)
  have hP_ne : P ≠ 0 := fun h ↦ by
    have hc := congr_arg (fun f : Polynomial K ↦ f.coeff 2) h
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_X] at hc
    norm_num at hc
  refine (finite_roots_image P hP_ne fun y ↦ (X₀, y)).subset ?_
  rintro ⟨x, y⟩ ⟨heq, hx⟩
  refine ⟨y, ?_, Prod.ext hx rfl⟩
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  rw [Polynomial.IsRoot.def]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  rw [hx] at heq
  linear_combination heq

private lemma infinite_inFourVarFamily_of_not_isOfFinAddOrder
    {K : Type*} [Field K] [DecidableEq K] (h8 : (8 : K) ≠ 0)
    {a t : K} (ha : a ≠ 0) (ht : t ≠ 0)
    (hns : (fourVarCurve a t).toAffine.Nonsingular
      (fourVarCurveBaseCoords a t).1 (fourVarCurveBaseCoords a t).2)
    (hinf : ¬ IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns)) :
    {sol : K × K × K × K | InFourVarFamily a t sol.1 sol.2.1 sol.2.2.1 sol.2.2.2}.Infinite := by
  have h2 : (2 : K) ≠ 0 := fun h ↦ h8 (by linear_combination (4 : K) * h)
  have h4 : (4 : K) ≠ 0 := fun h ↦ h8 (by linear_combination (2 : K) * h)
  set P₀ := WeierstrassCurve.Affine.Point.some _ _ hns
  have hne : ∀ n : ℕ, (n + 1) • P₀ ≠ 0 := fun n h ↦
    hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n + 1, Nat.succ_pos n, h⟩)
  have hdiff : ∀ {i j : ℕ}, i < j → (i + 1) • P₀ = (j + 1) • P₀ → False := fun {i j} hij heq ↦ by
    have h0 : (j - i) • P₀ = 0 := add_right_cancel
      ((by rw [← add_nsmul, ← add_assoc, Nat.sub_add_cancel (le_of_lt hij), ← heq] :
        (j - i) • P₀ + (i + 1) • P₀ = (i + 1) • P₀).trans (zero_add _).symm)
    exact hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨j - i, Nat.sub_pos_of_lt hij, h0⟩)
  have hinj_pt : Function.Injective (fun n : ℕ ↦ (n + 1) • P₀) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact False.elim (hdiff hlt hmn)
    · rfl
    · exact False.elim (hdiff hgt hmn.symm)
  have hex : ∀ n : ℕ, ∃ x y : K, ∃ hns_n : (fourVarCurve a t).toAffine.Nonsingular x y,
      (n + 1) • P₀ = WeierstrassCurve.Affine.Point.some x y hns_n := fun n ↦ by
    cases hP : (n + 1) • P₀ with
    | zero => exact False.elim (hne n hP)
    | some x y hns_n => exact ⟨x, y, hns_n, rfl⟩
  let ptOf : ℕ → K × K := fun n ↦ ⟨(hex n).choose, (hex n).choose_spec.choose⟩
  have hinj_coord : Function.Injective ptOf := fun m n hmn ↦ by
    obtain ⟨_, hm_eq⟩ := (hex m).choose_spec.choose_spec
    obtain ⟨_, hn_eq⟩ := (hex n).choose_spec.choose_spec
    obtain ⟨hx, hy⟩ := Prod.mk.inj hmn
    have hsame : WeierstrassCurve.Affine.Point.some (hex m).choose (hex m).choose_spec.choose
        (hex m).choose_spec.choose_spec.choose =
        WeierstrassCurve.Affine.Point.some (hex n).choose (hex n).choose_spec.choose
        (hex n).choose_spec.choose_spec.choose :=
      (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩
    exact hinj_pt (hm_eq.trans (hsame.trans hn_eq.symm))
  let S_pt : Set (K × K) := {Q | (fourVarCurve a t).toAffine.Equation Q.1 Q.2}
  have hS_inf : S_pt.Infinite := (Set.infinite_range_of_injective hinj_coord).mono
    (by rintro _ ⟨n, rfl⟩; exact (hex n).choose_spec.choose_spec.choose.left)
  let Good : K × K → Prop := fun Q ↦
    let A := fourVarQuarticA a t Q.1 Q.2
    let v := fourVarQuarticV a t Q.1 Q.2
    Q.2 ≠ 0 ∧ A ≠ 0 ∧ t ^ 5 * A - A ^ 2 ≠ 0 ∧ (-t ^ 5 + v) / (2 * (t ^ 5 * A - A ^ 2)) ≠ 0
  have hBad_fin : {Q ∈ S_pt | ¬ Good Q}.Finite := by
    let P_A : Polynomial K := Polynomial.X ^ 2 + Polynomial.C a
    have hPA_ne : P_A ≠ 0 := fun h ↦ by
      have hc := congr_arg (fun f : Polynomial K ↦ f.coeff 2) h
      simp [P_A, Polynomial.coeff_X_pow] at hc
    let B₄ := {Q : K × K | ∃ A : K, P_A.IsRoot A ∧ A ≠ 0 ∧
      (fourVarCurve a t).toAffine.Equation Q.1 Q.2 ∧
      Q.2 = (2 * t ^ 5 / A) * (Q.1 - (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2))}
    have hB₄_fin : B₄.Finite := by
      have hA_fin : {A : K | P_A.IsRoot A}.Finite := by
        refine Set.Finite.subset P_A.roots.toFinset.finite_toSet fun A hA ↦ ?_
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPA_ne]; exact hA
      exact (hA_fin.biUnion fun A _ ↦ finite_curve_line_section a t (2 * t ^ 5 / A)
        (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2)).subset
        (by rintro Q ⟨A, hPA, _, heq, hline⟩; exact Set.mem_iUnion₂.mpr ⟨A, hPA, heq, hline⟩)
    refine ((finite_curve_line_section a t 0 0).union
      ((finite_curve_vertical_section a t (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2)).union
        ((finite_curve_line_section a t (2 * t ^ 5 / t ^ 5)
          (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2)).union hB₄_fin))).subset ?_
    rintro ⟨X, Y⟩ ⟨heq, hng⟩
    by_cases hY : Y = 0
    · exact Or.inl ⟨heq, by simp [hY]⟩
    set A := fourVarQuarticA a t X Y
    by_cases hA : A = 0
    · refine Or.inr (Or.inl ⟨heq, ?_⟩)
      have hnum0 : 2 * t ^ 5 * (X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) = 0 := by
        have hAY : fourVarQuarticA a t X Y * Y = 0 := by change A * Y = 0; rw [hA, zero_mul]
        rwa [fourVarQuarticA_def, div_mul_cancel₀ _ hY] at hAY
      have hx0 : X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2 = 0 :=
        (mul_eq_zero.mp hnum0).resolve_left (mul_ne_zero h2 (pow_ne_zero 5 ht))
      linear_combination hx0
    have hYA : Y = (2 * t ^ 5 / A) * (X - (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2)) := by
      have hA_eq : A * Y = 2 * t ^ 5 * (X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) := by
        dsimp only [A]; rw [fourVarQuarticA_def, div_mul_cancel₀ _ hY]
      rw [div_mul_eq_mul_div, eq_div_iff hA]
      linear_combination hA_eq
    by_cases hcoeff : t ^ 5 * A - A ^ 2 = 0
    · have hAt : A = t ^ 5 := by
        have hsub : t ^ 5 - A = 0 :=
          (mul_eq_zero.mp (by linear_combination hcoeff : A * (t ^ 5 - A) = 0)).resolve_left hA
        linear_combination -hsub
      exact Or.inr (Or.inr (Or.inl ⟨heq, by rw [hYA, hAt]⟩))
    refine Or.inr (Or.inr (Or.inr ⟨A, ?_, hA, heq, hYA⟩))
    have hC0 : (-t ^ 5 + fourVarQuarticV a t X Y) / (2 * (t ^ 5 * A - A ^ 2)) = 0 :=
      by_contra fun hC ↦ hng ⟨hY, hA, hcoeff, hC⟩
    have hv : fourVarQuarticV a t X Y = t ^ 5 := by
      have hnum0 := (div_eq_zero_iff.mp hC0).resolve_right (mul_ne_zero h2 hcoeff)
      linear_combination hnum0
    have hq := fourVarQuartic_of_fourVarCurve heq hY
    rw [fourVarQuarticEq_iff, hv] at hq
    have hfac : (4 * t ^ 5 * A) * (A - t ^ 5) * (A ^ 2 + a) = 0 := by linear_combination -hq
    have hAt : A - t ^ 5 ≠ 0 := fun h ↦ hcoeff (by linear_combination -A * h)
    have hA2 : A ^ 2 + a = 0 := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 (pow_ne_zero 5 ht)) hA) hAt)
    rw [Polynomial.IsRoot.def]
    simp only [P_A, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact hA2
  let S_good : Set (K × K) := S_pt \ {Q ∈ S_pt | ¬ Good Q}
  have hS_good_inf : S_good.Infinite := hS_inf.sdiff hBad_fin
  let S_sol : Set (K × K × K × K) :=
    {sol | InFourVarFamily a t sol.1 sol.2.1 sol.2.2.1 sol.2.2.2}
  have hmaps : Set.MapsTo (fun Q : K × K ↦ fourVarSolOfCoords a t Q.1 Q.2) S_good S_sol := by
    rintro ⟨X, Y⟩ ⟨heq, hnotbad⟩
    rcases (by_contra fun hng ↦ hnotbad ⟨heq, hng⟩ : Good (X, Y)) with ⟨hY, hA, hcoeff, hC⟩
    exact ⟨fourVarQuarticA a t X Y, _, hA, hC, rfl,
      (fourVarAnsatz_isEulerFourSol_iff ha ht hA hC).mpr
        (fourVarQuad_of_fourVarQuartic h2 (fourVarQuartic_of_fourVarCurve heq hY) hcoeff)⟩
  by_contra hfin
  rw [Set.not_infinite] at hfin
  let fiber : K × K × K × K → Set (K × K) :=
    fun sol ↦ {Q ∈ S_good | fourVarSolOfCoords a t Q.1 Q.2 = sol}
  have hfiber_fin : ∀ sol ∈ S_sol, (fiber sol).Finite := by
    rintro ⟨w, x, y, z⟩ _
    by_cases hx : x = 0
    · have hemp : fiber (w, x, y, z) = ∅ := by
        ext ⟨X, Y⟩
        simp only [fiber, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro ⟨heq, hnotbad⟩ hsol
        have hgood : Good (X, Y) := by_contra fun hng ↦ hnotbad ⟨heq, hng⟩
        have hx_eq := congr_arg (fun s : K × K × K × K ↦ s.2.1) hsol
        rw [fourVarSolOfCoords_def] at hx_eq
        simp only [fourVarAnsatz_snd_fst] at hx_eq
        exact div_ne_zero ht hgood.2.1 (hx_eq.trans hx)
      rw [hemp]; exact Set.finite_empty
    set A := t / x
    refine (finite_curve_line_section a t (2 * t ^ 5 / A)
      (-4 * t ^ 5 * a + 4 * t ^ 10 * a ^ 2)).subset ?_
    rintro ⟨X, Y⟩ ⟨⟨heq, hnotbad⟩, hsol⟩
    have hgood : Good (X, Y) := by_contra fun hng ↦ hnotbad ⟨heq, hng⟩
    have hx_eq : t / fourVarQuarticA a t X Y = x := by
      have h1 := congr_arg (fun s : K × K × K × K ↦ s.2.1) hsol
      rw [fourVarSolOfCoords_def] at h1
      simpa only [fourVarAnsatz_snd_fst] using h1
    have hA_eq : fourVarQuarticA a t X Y = A := by dsimp only [A]; rw [← hx_eq, div_div_cancel₀ ht]
    refine ⟨heq, ?_⟩
    have hY := hgood.1; have hA := hgood.2.1
    have hAY : A * Y = 2 * t ^ 5 * (X + 4 * t ^ 5 * a - 4 * t ^ 10 * a ^ 2) := by
      rw [← hA_eq, fourVarQuarticA_def, div_mul_cancel₀ _ hY]
    rw [hA_eq] at hA; rw [div_mul_eq_mul_div, eq_div_iff hA]; linear_combination hAY
  have hS_good_fin : S_good.Finite :=
    (hfin.biUnion hfiber_fin).subset fun Q hQ ↦
      Set.mem_iUnion₂.mpr ⟨fourVarSolOfCoords a t Q.1 Q.2, hmaps hQ, hQ, rfl⟩
  exact hS_good_inf hS_good_fin

/-- For `a = 0`, `InFourVarFamily 0 1` contains infinitely many distinct rational solutions
`(w, x, y, z) ∈ ℚ⁴`. -/
theorem infinite_fourVar_rat_solutions_zero :
    {sol : ℚ × ℚ × ℚ × ℚ |
      InFourVarFamily (0 : ℚ) 1 sol.1 sol.2.1 sol.2.2.1 sol.2.2.2}.Infinite := by
  let f : ℕ → ℚ × ℚ × ℚ × ℚ := fun n ↦ fourVarAnsatz 0 1 1 ((n : ℚ) + 1)
  have hinj : Function.Injective f := by
    intro m n hmn
    have hz := congrArg (fun q ↦ q.2.2.2) hmn
    simp only [f, fourVarAnsatz_snd_snd_snd, mul_one] at hz
    have hrat : (m : ℚ) = (n : ℚ) := by linarith
    exact Nat.cast_injective hrat
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hC : ((n : ℚ) + 1) ≠ 0 := by positivity
  refine ⟨1, (n : ℚ) + 1, one_ne_zero, hC, rfl, ?_⟩
  simp [f, isEulerFourSol_iff, fourVarAnsatz_def]

/-- For an arbitrary rational `a : ℚ`, there exists `t : ℚ` (`t ≠ 0`) such that
`InFourVarFamily a t` contains infinitely many rational solutions `(w, x, y, z) ∈ ℚ⁴`. -/
theorem infinite_fourVar_rat_solutions (a : ℚ) :
    ∃ t : ℚ, t ≠ 0 ∧
      {sol : ℚ × ℚ × ℚ × ℚ | InFourVarFamily a t sol.1 sol.2.1 sol.2.2.1 sol.2.2.2}.Infinite := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨1, one_ne_zero, infinite_fourVar_rat_solutions_zero⟩
  · obtain ⟨t, hns, ht, _, hinf⟩ := fourVarBasePoint_not_isOfFinAddOrder ha
    exact ⟨t, ht, infinite_inFourVarFamily_of_not_isOfFinAddOrder (by norm_num) ha ht hns hinf⟩

/-- For an arbitrary rational `a : ℚ`, there exist infinitely many rational-function solutions
`(w(t), x(t), y(t), z(t)) ∈ (ℚ(t))⁴` in `InFourVarFamily (RatFunc.C a) RatFunc.X`. -/
theorem infinite_fourVar_parametric_solutions (a : ℚ) :
    {sol : RatFunc ℚ × RatFunc ℚ × RatFunc ℚ × RatFunc ℚ |
      InFourVarFamily (RatFunc.C a) RatFunc.X sol.1 sol.2.1 sol.2.2.1 sol.2.2.2}.Infinite := by
  classical
  by_cases ha : a = 0
  · subst ha
    let f : ℕ → RatFunc ℚ × RatFunc ℚ × RatFunc ℚ × RatFunc ℚ :=
      fun n ↦ fourVarAnsatz (RatFunc.C 0) RatFunc.X 1 (RatFunc.X ^ (n + 1))
    have hinj : Function.Injective f := by
      intro m n hmn
      have hz := congrArg (fun q ↦ q.2.2.2) hmn
      simp only [f, fourVarAnsatz_snd_snd_snd] at hz
      have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
      have hpow : (RatFunc.X : RatFunc ℚ) ^ (m + 1) = (RatFunc.X : RatFunc ℚ) ^ (n + 1) :=
        mul_right_cancel₀ hX hz
      have hpoly : (Polynomial.X : Polynomial ℚ) ^ (m + 1) =
          (Polynomial.X : Polynomial ℚ) ^ (n + 1) := by
        apply IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
        simpa only [map_pow, RatFunc.algebraMap_X] using hpow
      have hdeg := congrArg Polynomial.natDegree hpoly
      simp only [Polynomial.natDegree_X_pow] at hdeg
      omega
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    have hC : (RatFunc.X : RatFunc ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    refine ⟨1, RatFunc.X ^ (n + 1), one_ne_zero, hC, rfl, ?_⟩
    simp [f, isEulerFourSol_iff, fourVarAnsatz_def]
  · have ha_rf : (RatFunc.C a : RatFunc ℚ) ≠ 0 := by simpa using RatFunc.C_injective.ne ha
    have hX_rf : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h8_rf : (8 : RatFunc ℚ) ≠ 0 := by norm_num
    have h2a : 2 * a ^ 3 + 1 ≠ 0 :=
      rat_mul_cube_add_one_ne_zero fun hcop ↦ two_mul_cube_add_cube_ne_zero hcop
    have h4a : 4 * a ^ 3 + 1 ≠ 0 :=
      rat_mul_cube_add_one_ne_zero fun hcop ↦ four_mul_cube_add_cube_ne_zero hcop
    let D_poly : Polynomial ℚ :=
      Polynomial.C (2 * a ^ 3 + 1) * Polynomial.X ^ 5 - Polynomial.C (2 * a ^ 2)
    have hD_deg : 5 ≤ D_poly.natDegree := by
      apply Polynomial.le_natDegree_of_ne_zero
      simp only [D_poly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ↓reduceIte, mul_one, Polynomial.coeff_C, Nat.reduceEqDiff, sub_zero]
      exact h2a
    have hD_ne : D_poly ≠ 0 := fun h ↦ by simp [h] at hD_deg
    have hD_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) D_poly ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))
        (mem_nonZeroDivisors_of_ne_zero hD_ne)
    have hd_eq : (2 * (RatFunc.C a) ^ 3 + 1) * RatFunc.X ^ 5 - 2 * (RatFunc.C a) ^ 2 =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) D_poly := by
      simp only [D_poly, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_sub, map_mul,
        map_add, map_pow, map_one, map_ofNat]
    have hd_rf : (2 * (RatFunc.C a) ^ 3 + 1) * RatFunc.X ^ 5 - 2 * (RatFunc.C a) ^ 2 ≠ 0 :=
      hd_eq ▸ hD_rf
    have hns : (fourVarCurve (RatFunc.C a) RatFunc.X).toAffine.Nonsingular
        (fourVarCurveBaseCoords (RatFunc.C a) RatFunc.X).1
        (fourVarCurveBaseCoords (RatFunc.C a) RatFunc.X).2 :=
      fourVarBasePoint_nonsingular h8_rf hX_rf hd_rf
    refine infinite_inFourVarFamily_of_not_isOfFinAddOrder h8_rf ha_rf hX_rf hns fun htor ↦ ?_
    obtain ⟨hns₂, h2P⟩ := fourVarBasePoint_double_coords h8_rf hX_rf hd_rf hns
    have htor₂ : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns₂) := h2P ▸ htor.nsmul
    let W_poly : WeierstrassCurve (Polynomial ℚ) := fourVarCurve (Polynomial.C a) Polynomial.X
    have hcurve_eq : W_poly.baseChange (RatFunc ℚ) = fourVarCurve (RatFunc.C a) RatFunc.X := by
      ext <;> simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, W_poly,
        fourVarCurve_a₁, fourVarCurve_a₂, fourVarCurve_a₃, fourVarCurve_a₄, fourVarCurve_a₆,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_ofNat, map_neg, map_mul, map_add,
        map_sub, map_pow]
    set X₂ := 4 * ((-(RatFunc.C a) ^ 2 - 2 * (RatFunc.C a) ^ 5 + (RatFunc.C a) ^ 8) *
          (RatFunc.X : RatFunc ℚ) ^ 20 +
        (-2 * (RatFunc.C a) ^ 4 - RatFunc.C a - 4 * (RatFunc.C a) ^ 7) *
          (RatFunc.X : RatFunc ℚ) ^ 15 +
        (1 + 6 * (RatFunc.C a) ^ 6 + 6 * (RatFunc.C a) ^ 3) * (RatFunc.X : RatFunc ℚ) ^ 10 +
        (-2 * (RatFunc.C a) ^ 2 - 4 * (RatFunc.C a) ^ 5) * (RatFunc.X : RatFunc ℚ) ^ 5 +
        (RatFunc.C a) ^ 4) /
      ((2 * (RatFunc.C a) ^ 3 + 1) * (RatFunc.X : RatFunc ℚ) ^ 5 - 2 * (RatFunc.C a) ^ 2) ^ 2
    set Y₂ := 8 * ((RatFunc.X : RatFunc ℚ) ^ 10 * (RatFunc.C a) ^ 4 -
          2 * (RatFunc.X : RatFunc ℚ) ^ 5 * (RatFunc.C a) ^ 3 +
          (RatFunc.C a) ^ 2 - (RatFunc.X : RatFunc ℚ) ^ 5) *
        (3 * (RatFunc.C a) ^ 8 * (RatFunc.X : RatFunc ℚ) ^ 20 -
          8 * (RatFunc.C a) ^ 7 * (RatFunc.X : RatFunc ℚ) ^ 15 +
          6 * (RatFunc.C a) ^ 6 * (RatFunc.X : RatFunc ℚ) ^ 10 +
          6 * (RatFunc.C a) ^ 5 * (RatFunc.X : RatFunc ℚ) ^ 20 -
          6 * (RatFunc.C a) ^ 4 * (RatFunc.X : RatFunc ℚ) ^ 15 - (RatFunc.C a) ^ 4 -
          2 * (RatFunc.C a) ^ 3 * (RatFunc.X : RatFunc ℚ) ^ 10 +
          2 * (RatFunc.C a) ^ 2 * (RatFunc.X : RatFunc ℚ) ^ 20 +
          2 * (RatFunc.C a) ^ 2 * (RatFunc.X : RatFunc ℚ) ^ 5 -
          (RatFunc.X : RatFunc ℚ) ^ 10) /
      ((2 * (RatFunc.C a) ^ 3 + 1) * (RatFunc.X : RatFunc ℚ) ^ 5 - 2 * (RatFunc.C a) ^ 2) ^ 3
    have hns₂_poly : (W_poly.baseChange (RatFunc ℚ)).toAffine.Nonsingular X₂ Y₂ :=
      hcurve_eq ▸ hns₂
    have htor₂_poly : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns₂_poly) :=
      (isOfFinAddOrder_curve_eq_iff hcurve_eq hns₂_poly hns₂).mpr htor₂
    have h4X₂_int : IsLocalization.IsInteger (Polynomial ℚ) (4 * X₂) := by
      rcases WeierstrassCurve.isInteger_or_order_two_of_torsion_of_squarefree
          (W := W_poly) hns₂_poly htor₂_poly (fun _ p hp _ ↦ by
            have hp_ne : ((p : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by exact_mod_cast hp.ne_zero)
            exact (by simpa using Polynomial.isUnit_C.mpr hp_ne.isUnit :
              IsUnit (((p : ℤ) : Polynomial ℚ))).squarefree) with
        ⟨⟨f, hf⟩, _⟩ | ⟨_, h4x, _⟩
      · exact ⟨4 * f, by rw [map_mul, map_ofNat, hf]⟩
      · exact h4x
    let N_poly : Polynomial ℚ := 16 *
      (Polynomial.C (-a ^ 2 - 2 * a ^ 5 + a ^ 8) * Polynomial.X ^ 20 +
        Polynomial.C (-2 * a ^ 4 - a - 4 * a ^ 7) * Polynomial.X ^ 15 +
        Polynomial.C (1 + 6 * a ^ 6 + 6 * a ^ 3) * Polynomial.X ^ 10 +
        Polynomial.C (-2 * a ^ 2 - 4 * a ^ 5) * Polynomial.X ^ 5 + Polynomial.C (a ^ 4))
    have h4X₂_eq : 4 * X₂ =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) N_poly /
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) D_poly) ^ 2 := by
      dsimp only [X₂]; rw [hd_eq]
      simp only [N_poly, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_mul, map_add,
        map_sub, map_neg, map_pow, map_one, map_ofNat]
      field_simp; ring
    rcases h4X₂_int with ⟨f, hf⟩
    rw [h4X₂_eq, eq_div_iff (pow_ne_zero 2 hD_rf), ← map_pow, ← map_mul] at hf
    have hpoly_eq : f * D_poly ^ 2 = N_poly :=
      IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) hf
    have hD_dvd_N : D_poly ∣ N_poly := ⟨f * D_poly, by rw [← hpoly_eq, sq]; ring⟩
    have hrem := fourVar_num_rem_id (Polynomial.C a) 1 Polynomial.X
    let q_rem : Polynomial ℚ :=
      16 * (-Polynomial.C a ^ 2 + Polynomial.C a ^ 8 - 2 * Polynomial.C a ^ 5) *
        ((2 * Polynomial.C a ^ 3 + 1) ^ 3 * Polynomial.X ^ 15 +
          2 * Polynomial.C a ^ 2 * (2 * Polynomial.C a ^ 3 + 1) ^ 2 * Polynomial.X ^ 10 +
          4 * Polynomial.C a ^ 4 * (2 * Polynomial.C a ^ 3 + 1) * Polynomial.X ^ 5 +
          8 * Polynomial.C a ^ 6) +
      16 * (2 * Polynomial.C a ^ 3 + 1) *
        (-2 * Polynomial.C a ^ 4 - Polynomial.C a - 4 * Polynomial.C a ^ 7) *
        ((2 * Polynomial.C a ^ 3 + 1) ^ 2 * Polynomial.X ^ 10 +
          2 * Polynomial.C a ^ 2 * (2 * Polynomial.C a ^ 3 + 1) * Polynomial.X ^ 5 +
          4 * Polynomial.C a ^ 4) +
      16 * (2 * Polynomial.C a ^ 3 + 1) ^ 2 *
        (1 + 6 * Polynomial.C a ^ 6 + 6 * Polynomial.C a ^ 3) *
        ((2 * Polynomial.C a ^ 3 + 1) * Polynomial.X ^ 5 + 2 * Polynomial.C a ^ 2) +
      16 * (2 * Polynomial.C a ^ 3 + 1) ^ 3 * (-2 * Polynomial.C a ^ 2 - 4 * Polynomial.C a ^ 5)
    have hD_dvd_rem : D_poly ∣ Polynomial.C ((2 * a ^ 3 + 1) ^ 4) * N_poly -
        Polynomial.C (16 * a ^ 4 * (4 * a ^ 3 + 1) ^ 2) := by
      refine ⟨q_rem, ?_⟩
      convert hrem using 2
      all_goals
        simp only [D_poly, N_poly, q_rem, map_add, map_sub, map_neg, map_mul, map_pow,
          map_one, map_ofNat, one_pow, mul_one, one_mul]
      ring
    have hD_dvd_C : D_poly ∣ Polynomial.C (16 * a ^ 4 * (4 * a ^ 3 + 1) ^ 2) := by
      have hsub := dvd_sub (dvd_mul_of_dvd_right hD_dvd_N (Polynomial.C ((2 * a ^ 3 + 1) ^ 4)))
        hD_dvd_rem
      rwa [sub_sub_cancel] at hsub
    have hC_ne : (Polynomial.C (16 * a ^ 4 * (4 * a ^ 3 + 1) ^ 2) : Polynomial ℚ) ≠ 0 := by
      rw [Polynomial.C_ne_zero]; positivity
    have hdeg_le := Polynomial.natDegree_le_of_dvd hD_dvd_C hC_ne
    rw [Polynomial.natDegree_C] at hdeg_le
    omega

end Papers.arxiv_2209_08157
