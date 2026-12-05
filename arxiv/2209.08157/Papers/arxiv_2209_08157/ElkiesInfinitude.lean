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

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2209_08157.ElkiesAlgebra

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz

/-!
# Section 3 (Infinitude): Nagell–Lutz Infinite Order and Infinitely Many Elkies Solutions

Formalizes the infinitude results in Section 3 of Tomita and Couto (`arXiv:2209.08157v1`):
1. Infinite additive order of `P = (s^4 - 4a, s^6 + 12as^2)` on `elkiesCurve a s` via
   Nagell–Lutz over `ℤ` (for arbitrary `a ∈ ℚˣ`) and over `ℚ[s]` (for `RatFunc ℚ`).
2. Infinitely many distinct rational solutions and infinitely many distinct parametric solutions
   in Elkies's family for arbitrary `a : ℚ` (including `a = 0`).

## Main declarations

- `elkies_rat_nonvanishing`, `elkiesBasePoint_not_isOfFinAddOrder`,
  `elkiesBasePoint_ratFunc_not_isOfFinAddOrder`: infinite order of `P` over `ℚ` and over `ℚ(s)`.
- `infinite_elkiesFamily_of_not_isOfFinAddOrder`: infinitely many distinct solutions from an
  infinite-order base point.
- `infinite_elkiesFamily_rat_solutions_zero`, `infinite_elkiesFamily_rat_solutions`,
  `exists_infinite_elkiesFamily_rat_solutions`, `infinite_elkiesFamily_parametric_solutions`:
  infinitely many rational and parametric solutions for arbitrary `a : ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Section 3 (lines 137,
  185–203).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2209_08157

/-- Integral Weierstrass model obtained from `elkiesCurve (p / q) (q * s₀)` by rescaling
`(X, Y) ↦ (q ^ 2 * X, q ^ 3 * Y)`. -/
private def elkiesIntCurve (p q s₀ : ℤ) : WeierstrassCurve ℤ where
  a₁ := 0
  a₂ := 4 * p * q
  a₃ := 0
  a₄ := -32 * p * q ^ 7 * s₀ ^ 4
  a₆ := 64 * p * q ^ 13 * s₀ ^ 8

private lemma elkiesIntCurve_baseChange_eq {p q s₀ : ℤ} (hq : (q : ℚ) ≠ 0) {A V : ℚ} :
    ((elkiesIntCurve p q s₀).baseChange ℚ).toAffine.Equation
        ((q : ℚ) ^ 2 * A) ((q : ℚ) ^ 3 * V) ↔
      (elkiesCurve ((p : ℚ) / (q : ℚ)) ((q : ℚ) * (s₀ : ℚ))).toAffine.Equation A V := by
  rw [WeierstrassCurve.Affine.equation_iff, elkiesCurve_equation_iff]
  simp only [elkiesIntCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_zero, Int.cast_mul, Int.cast_ofNat,
    Int.cast_neg, Int.cast_pow, zero_mul, add_zero]
  have hid : ((q : ℚ) ^ 3 * V) ^ 2 -
      (((q : ℚ) ^ 2 * A) ^ 3 + 4 * (p : ℚ) * (q : ℚ) * ((q : ℚ) ^ 2 * A) ^ 2 +
        -32 * (p : ℚ) * (q : ℚ) ^ 7 * (s₀ : ℚ) ^ 4 * ((q : ℚ) ^ 2 * A) +
        64 * (p : ℚ) * (q : ℚ) ^ 13 * (s₀ : ℚ) ^ 8) =
      (q : ℚ) ^ 6 * (V ^ 2 - (A ^ 3 + 4 * ((p : ℚ) / (q : ℚ)) * A ^ 2 -
        32 * ((q : ℚ) * (s₀ : ℚ)) ^ 4 * ((p : ℚ) / (q : ℚ)) * A +
        64 * ((p : ℚ) / (q : ℚ)) * ((q : ℚ) * (s₀ : ℚ)) ^ 8)) := by
    field_simp
    ring
  rw [← sub_eq_zero, hid, mul_eq_zero, or_iff_right (pow_ne_zero 6 hq), sub_eq_zero]

private lemma elkiesIntCurve_baseChange_ns {p q s₀ : ℤ} (hq : (q : ℚ) ≠ 0) {A V : ℚ} :
    ((elkiesIntCurve p q s₀).baseChange ℚ).toAffine.Nonsingular
        ((q : ℚ) ^ 2 * A) ((q : ℚ) ^ 3 * V) ↔
      (elkiesCurve ((p : ℚ) / (q : ℚ)) ((q : ℚ) * (s₀ : ℚ))).toAffine.Nonsingular A V := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.nonsingular_iff',
    elkiesIntCurve_baseChange_eq hq]
  simp only [elkiesIntCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    elkiesCurve_a₁, elkiesCurve_a₂, elkiesCurve_a₃, elkiesCurve_a₄, algebraMap_int_eq,
    Int.coe_castRingHom, Int.cast_zero, Int.cast_mul, Int.cast_ofNat, Int.cast_neg,
    Int.cast_pow, zero_mul, zero_sub, add_zero]
  refine and_congr_right' (or_congr ?_ ?_)
  · have h1 : -(3 * ((q : ℚ) ^ 2 * A) ^ 2 + 2 * (4 * (p : ℚ) * (q : ℚ)) * ((q : ℚ) ^ 2 * A) +
        -32 * (p : ℚ) * (q : ℚ) ^ 7 * (s₀ : ℚ) ^ 4) =
        (q : ℚ) ^ 4 * -(3 * A ^ 2 + 2 * (4 * ((p : ℚ) / (q : ℚ))) * A +
          -32 * ((q : ℚ) * (s₀ : ℚ)) ^ 4 * ((p : ℚ) / (q : ℚ))) := by
      field_simp
    rw [h1, mul_ne_zero_iff, and_iff_right_iff_imp]
    exact fun _ ↦ pow_ne_zero 4 hq
  · have h2 : 2 * ((q : ℚ) ^ 3 * V) = (q : ℚ) ^ 3 * (2 * V) := by ring
    rw [h2, mul_ne_zero_iff, and_iff_right_iff_imp]
    exact fun _ ↦ pow_ne_zero 3 hq

private noncomputable def elkiesRescaleHom {p q s₀ : ℤ} (hq : (q : ℚ) ≠ 0) :
    (elkiesCurve ((p : ℚ) / (q : ℚ)) ((q : ℚ) * (s₀ : ℚ))).toAffine.Point →+
      ((elkiesIntCurve p q s₀).baseChange ℚ).toAffine.Point where
  toFun
    | 0 => 0
    | .some A V h => .some ((q : ℚ) ^ 2 * A) ((q : ℚ) ^ 3 * V)
        ((elkiesIntCurve_baseChange_ns hq).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨A₁, V₁, h₁⟩) (_ | ⟨A₂, V₂, h₂⟩) <;> try rfl
    set E₁ := (elkiesCurve ((p : ℚ) / (q : ℚ)) ((q : ℚ) * (s₀ : ℚ))).toAffine
    set E₂ := ((elkiesIntCurve p q s₀).baseChange ℚ).toAffine
    have hq2 : (q : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have hq3 : (q : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hq
    have hvert : ((q : ℚ) ^ 2 * A₁ = (q : ℚ) ^ 2 * A₂ ∧
        (q : ℚ) ^ 3 * V₁ = E₂.negY ((q : ℚ) ^ 2 * A₂) ((q : ℚ) ^ 3 * V₂)) ↔
        (A₁ = A₂ ∧ V₁ = E₁.negY A₂ V₂) := by
      simp only [E₁, E₂, elkiesIntCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        WeierstrassCurve.Affine.negY, elkiesCurve_a₁, elkiesCurve_a₃, algebraMap_int_eq,
        Int.coe_castRingHom, Int.cast_zero, zero_mul, sub_zero]
      refine and_congr (mul_right_inj' hq2) ?_
      rw [show -((q : ℚ) ^ 3 * V₂) = (q : ℚ) ^ 3 * -V₂ by ring]
      exact mul_right_inj' hq3
    by_cases hxy : A₁ = A₂ ∧ V₁ = E₁.negY A₂ V₂
    · have hxy' := hvert.mpr hxy
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
        WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
    · have hxy' : ¬((q : ℚ) ^ 2 * A₁ = (q : ℚ) ^ 2 * A₂ ∧
          (q : ℚ) ^ 3 * V₁ = E₂.negY ((q : ℚ) ^ 2 * A₂) ((q : ℚ) ^ 3 * V₂)) :=
        fun h ↦ hxy (hvert.mp h)
      rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hxy']
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      have hsl : E₂.slope ((q : ℚ) ^ 2 * A₁) ((q : ℚ) ^ 2 * A₂)
          ((q : ℚ) ^ 3 * V₁) ((q : ℚ) ^ 3 * V₂) = (q : ℚ) * E₁.slope A₁ A₂ V₁ V₂ := by
        by_cases hA : A₁ = A₂
        · have hV : V₁ ≠ E₁.negY A₂ V₂ := fun h ↦ hxy ⟨hA, h⟩
          have hV' : (q : ℚ) ^ 3 * V₁ ≠ E₂.negY ((q : ℚ) ^ 2 * A₂) ((q : ℚ) ^ 3 * V₂) :=
            fun h ↦ hxy' ⟨congrArg _ hA, h⟩
          rw [WeierstrassCurve.Affine.slope_of_Y_ne (congrArg _ hA) hV',
            WeierstrassCurve.Affine.slope_of_Y_ne hA hV]
          simp only [E₁, E₂, elkiesIntCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
            WeierstrassCurve.Affine.negY, elkiesCurve_a₁, elkiesCurve_a₂, elkiesCurve_a₃,
            elkiesCurve_a₄, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_zero, Int.cast_mul,
            zero_mul, sub_zero]
          push_cast
          field_simp
        · have hA' : (q : ℚ) ^ 2 * A₁ ≠ (q : ℚ) ^ 2 * A₂ := fun h ↦ hA (mul_left_cancel₀ hq2 h)
          rw [WeierstrassCurve.Affine.slope_of_X_ne hA', WeierstrassCurve.Affine.slope_of_X_ne hA]
          field_simp
      refine ⟨?_, ?_⟩
      · simp only [WeierstrassCurve.Affine.addX, hsl]
        simp only [E₁, E₂, elkiesIntCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          elkiesCurve_a₁, elkiesCurve_a₂, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_zero,
          Int.cast_mul, zero_mul]
        push_cast
        field_simp
        ring
      · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, hsl]
        simp only [E₁, E₂, elkiesIntCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
          elkiesCurve_a₁, elkiesCurve_a₂, elkiesCurve_a₃, algebraMap_int_eq, Int.coe_castRingHom,
          Int.cast_zero, Int.cast_mul, zero_mul, sub_zero]
        push_cast
        field_simp
        ring

private lemma elkies_denominator_not_dvd_numerator {p q s₀ : ℤ}
    (hp : p ≠ 0) (hq : 0 < q) (hcop : Int.gcd p q = 1) (hs₀ : s₀ = 100 * |p| + 1) :
    let m : ℤ := q ^ 5 * s₀ ^ 4
    ¬ ((12 * p + m) ∣
      (4 * p - m) * (64 * p ^ 3 + 208 * p ^ 2 * m + 460 * p * m ^ 2 - m ^ 3)) := by
  intro m hdvd
  set d : ℤ := 12 * p + m
  have habs_p : 1 ≤ |p| := Int.one_le_abs hp
  have hs₀_ge : 101 ≤ s₀ := by omega
  have hs₀_pow_ge_self : s₀ ≤ s₀ ^ 4 := by
    have : 1 ≤ s₀ ^ 3 := one_le_pow₀ (by omega)
    nlinarith
  have hs₀_pow_ge_const : (101 : ℤ) ^ 4 ≤ s₀ ^ 4 := by gcongr
  have hq_pow : 1 ≤ q ^ 5 := one_le_pow₀ (by omega)
  have hm_ge : s₀ ^ 4 ≤ m := by nlinarith
  have hd_gt : 2 ^ 20 < d := by
    have habs_bound : -p ≤ |p| := neg_le_abs p
    have h1 : (2 : ℤ) ^ 20 < 101 ^ 4 - 101 := by norm_num
    have h2 : 12 * |p| ≤ s₀ := by omega
    dsimp only [d]
    linarith
  have hid_exact :
      (4 * p - m) * (64 * p ^ 3 + 208 * p ^ 2 * m + 460 * p * m ^ 2 - m ^ 3) =
        d * (m ^ 3 - 476 * p * m ^ 2 + 7344 * p ^ 2 * m - 87360 * p ^ 3) + 2 ^ 20 * p ^ 4 := by
    dsimp only [d]
    ring
  have hdvd_rem : d ∣ 2 ^ 20 * p ^ 4 := by
    rw [hid_exact] at hdvd
    exact (dvd_add_right (dvd_mul_right d _)).mp hdvd
  have hcop_qp : IsCoprime q p := (Int.isCoprime_iff_gcd_eq_one.mpr hcop).symm
  have hcop_s₀p : IsCoprime s₀ p := by
    rcases abs_choice p with hpos | hneg
    · exact ⟨1, -100, by rw [hs₀, hpos]; ring⟩
    · exact ⟨1, 100, by rw [hs₀, hneg]; ring⟩
  have hcop_mp : IsCoprime m p :=
    (hcop_qp.pow_left (m := 5)).mul_left (hcop_s₀p.pow_left (m := 4))
  have hcop_dp : IsCoprime d p := by
    rcases hcop_mp with ⟨u, v, huv⟩
    exact ⟨u, v - 12 * u, by dsimp only [d]; linear_combination huv⟩
  have hdvd_two : d ∣ 2 ^ 20 := (hcop_dp.pow_right (n := 4)).dvd_of_dvd_mul_right hdvd_rem
  have hle : d ≤ 2 ^ 20 := Int.le_of_dvd (by norm_num) hdvd_two
  omega

/-- Nonvanishing of `s`, `4 * a + 27 * s ^ 4`, and `s ^ 4 + 12 * a` at
`s = a.den * (100 * |a.num| + 1)` for any nonzero `a : ℚ`. -/
theorem elkies_rat_nonvanishing {a : ℚ} (ha : a ≠ 0) :
    let s : ℚ := (a.den : ℚ) * ((100 * |a.num| + 1 : ℤ) : ℚ)
    s ≠ 0 ∧ 4 * a + 27 * s ^ 4 ≠ 0 ∧ s ^ 4 + 12 * a ≠ 0 := by
  intro s
  set p : ℤ := a.num
  set q : ℤ := (a.den : ℤ)
  set s₀ : ℤ := 100 * |p| + 1
  have hp : p ≠ 0 := Rat.num_ne_zero.mpr ha
  have hq_pos : 0 < q := Int.natCast_pos.mpr a.den_pos
  have hq_ne : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq_pos.ne'
  have habs_p : 1 ≤ |p| := Int.one_le_abs hp
  have hs₀_ge : 101 ≤ s₀ := by omega
  have hs₀_pow_ge : s₀ ≤ s₀ ^ 4 := by
    have : 1 ≤ s₀ ^ 3 := one_le_pow₀ (by omega)
    nlinarith
  have hq_pow : 1 ≤ q ^ 5 := one_le_pow₀ (by omega)
  have hm_ge : s₀ ≤ q ^ 5 * s₀ ^ 4 := by nlinarith
  have hp_bound : -|p| ≤ p := neg_abs_le p
  have ha_eq : a = (p : ℚ) / (q : ℚ) := (Rat.num_div_den a).symm
  have hs_eq : s = (q : ℚ) * (s₀ : ℚ) := by dsimp only [s, q, s₀]; push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hs_eq]
    exact mul_ne_zero hq_ne (Int.cast_ne_zero.mpr (by omega))
  · have hnum : 0 < 4 * p + 27 * q ^ 5 * s₀ ^ 4 := by nlinarith
    have hfrac : 4 * a + 27 * s ^ 4 = ((4 * p + 27 * q ^ 5 * s₀ ^ 4 : ℤ) : ℚ) / (q : ℚ) := by
      simp only [ha_eq, hs_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
      field_simp
    rw [hfrac]
    exact div_ne_zero (Int.cast_ne_zero.mpr hnum.ne') hq_ne
  · have hnum : 0 < q ^ 5 * s₀ ^ 4 + 12 * p := by nlinarith
    have hfrac : s ^ 4 + 12 * a = ((q ^ 5 * s₀ ^ 4 + 12 * p : ℤ) : ℚ) / (q : ℚ) := by
      simp only [ha_eq, hs_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
      field_simp
    rw [hfrac]
    exact div_ne_zero (Int.cast_ne_zero.mpr hnum.ne') hq_ne

private lemma elkies_tor_congr {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} (hW : W₁ = W₂) {x y : K}
    (h₁ : W₁.toAffine.Nonsingular x y) (h₂ : W₂.toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y h₁)) :
    IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x y h₂) := by
  subst hW
  exact htor

/-- For any nonzero rational number `a` and `s = a.den * (100 * |a.num| + 1)`, the base point
`P = (s ^ 4 - 4 * a, s ^ 6 + 12 * a * s ^ 2)` on `elkiesCurve a s` has infinite order. -/
theorem elkiesBasePoint_not_isOfFinAddOrder {a : ℚ} (ha : a ≠ 0) :
    let s : ℚ := (a.den : ℚ) * ((100 * |a.num| + 1 : ℤ) : ℚ)
    have hs : s ≠ 0 := (elkies_rat_nonvanishing ha).1
    have hΔ : 4 * a + 27 * s ^ 4 ≠ 0 := (elkies_rat_nonvanishing ha).2.1
    ¬ IsOfFinAddOrder (elkiesBasePoint ha hs hΔ) := by
  intro s hs hΔ htor
  have hC : s ^ 4 + 12 * a ≠ 0 := (elkies_rat_nonvanishing ha).2.2
  set p : ℤ := a.num
  set q : ℤ := (a.den : ℤ)
  set s₀ : ℤ := 100 * |p| + 1
  have hp : p ≠ 0 := Rat.num_ne_zero.mpr ha
  have hq_pos : 0 < q := Int.natCast_pos.mpr a.den_pos
  have hq_ne : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq_pos.ne'
  have ha_eq : a = (p : ℚ) / (q : ℚ) := (Rat.num_div_den a).symm
  have hs_eq : s = (q : ℚ) * (s₀ : ℚ) := by dsimp only [s, q, s₀]; push_cast; rfl
  obtain ⟨hns₂, h2P, _⟩ := elkiesBasePoint_double_coords ha hs hΔ hC
  have h2P_tor : IsOfFinAddOrder ((2 : ℕ) • elkiesBasePoint ha hs hΔ) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor ⊢
    obtain ⟨n, hn, hnx⟩ := htor
    exact ⟨n, hn, by rw [← mul_nsmul, mul_comm, mul_nsmul, hnx, nsmul_zero]⟩
  let W_int := elkiesIntCurve p q s₀
  have ha_subst : elkiesCurve a s = elkiesCurve ((p : ℚ) / (q : ℚ)) ((q : ℚ) * (s₀ : ℚ)) := by
    rw [← ha_eq, ← hs_eq]
  set x₂ := (s ^ 16 - 464 * s ^ 12 * a + 1632 * s ^ 8 * a ^ 2 +
      768 * a ^ 3 * s ^ 4 + 256 * a ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a) ^ 2)
  set y₂ := -((-16 * a ^ 2 - 32 * s ^ 4 * a + s ^ 8) *
      (s ^ 16 + 1136 * s ^ 12 * a - 928 * s ^ 8 * a ^ 2 +
        1792 * a ^ 3 * s ^ 4 + 256 * a ^ 4)) / (8 * s ^ 6 * (s ^ 4 + 12 * a) ^ 3)
  have hns₂' : (elkiesCurve ((p : ℚ) / (q : ℚ)) ((q : ℚ) * (s₀ : ℚ))).toAffine.Nonsingular
      x₂ y₂ := ha_subst ▸ hns₂
  have hns_int : (W_int.baseChange ℚ).toAffine.Nonsingular
      ((q : ℚ) ^ 2 * x₂) ((q : ℚ) ^ 3 * y₂) :=
    (elkiesIntCurve_baseChange_ns hq_ne).mpr hns₂'
  have htor_int : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some _ _ hns_int) := by
    have h2P_some : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) := by
      rw [isOfFinAddOrder_iff_nsmul_eq_zero] at h2P_tor ⊢
      obtain ⟨n, hn, hnx⟩ := h2P_tor
      rw [h2P, smul_neg, neg_eq_zero] at hnx
      exact ⟨n, hn, hnx⟩
    have h2P' : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂') :=
      elkies_tor_congr ha_subst hns₂ hns₂' h2P_some
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at h2P' ⊢
    obtain ⟨n, hn, hnx⟩ := h2P'
    refine ⟨n, hn, ?_⟩
    have hmap := congrArg (elkiesRescaleHom (p := p) (q := q) (s₀ := s₀) hq_ne) hnx
    rw [map_nsmul, map_zero] at hmap
    exact hmap
  have hnl := WeierstrassCurve.isInteger_or_order_two_of_torsion_rat hns_int htor_int
  have h4x_int : IsLocalization.IsInteger ℤ (4 * ((q : ℚ) ^ 2 * x₂)) := by
    rcases hnl with ⟨⟨k, hk⟩, _⟩ | ⟨_, h4x, _⟩
    · exact ⟨4 * k, by rw [map_mul, map_ofNat, hk]⟩
    · exact h4x
  rcases h4x_int with ⟨k, hk⟩
  rw [algebraMap_int_eq, Int.coe_castRingHom] at hk
  set m : ℤ := q ^ 5 * s₀ ^ 4
  have hd_ne : ((12 * p + m : ℤ) : ℚ) ≠ 0 := by
    have hC' : ((12 * p + m : ℤ) : ℚ) = (q : ℚ) * (s ^ 4 + 12 * a) := by
      simp only [m, hs_eq, ha_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_pow]
      field_simp
      ring
    rw [hC']
    exact mul_ne_zero hq_ne hC
  have hd_ne' : 12 * (p : ℚ) + (m : ℚ) ≠ 0 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hd_ne
  have hden_ne : ((q ^ 4 * s₀ ^ 4 * (12 * p + m) ^ 2 : ℤ) : ℚ) ≠ 0 := by
    push_cast
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hq_ne)
      (pow_ne_zero 4 (Int.cast_ne_zero.mpr (by positivity)))) (pow_ne_zero 2 hd_ne')
  have h4x_formula : 4 * ((q : ℚ) ^ 2 * x₂) =
      (((4 * p - m) * (64 * p ^ 3 + 208 * p ^ 2 * m + 460 * p * m ^ 2 - m ^ 3) : ℤ) : ℚ) /
        ((q ^ 4 * s₀ ^ 4 * (12 * p + m) ^ 2 : ℤ) : ℚ) := by
    simp only [x₂, m, hs_eq, ha_eq, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_pow]
    field_simp
    ring
  rw [h4x_formula, eq_div_iff hden_ne] at hk
  dsimp only at hk
  have hk_int : k * (q ^ 4 * s₀ ^ 4 * (12 * p + m) ^ 2) =
      (4 * p - m) * (64 * p ^ 3 + 208 * p ^ 2 * m + 460 * p * m ^ 2 - m ^ 3) := by
    exact_mod_cast hk
  exact elkies_denominator_not_dvd_numerator hp hq_pos a.reduced rfl
    ⟨k * (q ^ 4 * s₀ ^ 4 * (12 * p + m)), by rw [← hk_int]; ring⟩

private lemma ratFunc_const_plus_X4_ne_zero {a : ℚ} (ha : a ≠ 0) {c₀ c₄ : ℚ} (hc₀ : c₀ ≠ 0) :
    RatFunc.C c₀ * RatFunc.C a + RatFunc.C c₄ * RatFunc.X ^ 4 ≠ 0 := by
  have hp : (Polynomial.C c₀ * Polynomial.C a +
      Polynomial.C c₄ * Polynomial.X ^ 4 : Polynomial ℚ) ≠ 0 := by
    intro h
    have h0 := congrArg (Polynomial.eval 0) h
    simp [hc₀, ha] at h0
  have hmap := (RatFunc.algebraMap_injective ℚ).ne hp
  simpa only [map_add, map_mul, map_pow, map_zero,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hmap

/-- Over `RatFunc ℚ`, the base point `(X ^ 4 - 4 * C a, X ^ 6 + 12 * C a * X ^ 2)` on
`elkiesCurve (RatFunc.C a) RatFunc.X` has infinite order for every `a ≠ 0`. -/
theorem elkiesBasePoint_ratFunc_not_isOfFinAddOrder {a : ℚ} (ha : a ≠ 0) :
    let _ : DecidableEq (RatFunc ℚ) := Classical.decEq (RatFunc ℚ)
    let a₀ : RatFunc ℚ := RatFunc.C a
    let s : RatFunc ℚ := RatFunc.X
    have ha₀ : a₀ ≠ 0 := fun h ↦ ha (RatFunc.C_injective (h.trans (map_zero RatFunc.C).symm))
    have hs : s ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
    have hΔ : 4 * a₀ + 27 * s ^ 4 ≠ 0 := by
      have h4 : (4 : RatFunc ℚ) = RatFunc.C 4 := (map_ofNat RatFunc.C 4).symm
      have h27 : (27 : RatFunc ℚ) = RatFunc.C 27 := (map_ofNat RatFunc.C 27).symm
      rw [h4, h27]
      exact ratFunc_const_plus_X4_ne_zero ha (by norm_num)
    ¬ IsOfFinAddOrder (elkiesBasePoint ha₀ hs hΔ) := by
  intro _ a₀ s ha₀ hs hΔ htor
  have hC : s ^ 4 + 12 * a₀ ≠ 0 := by
    have h12 : (12 : RatFunc ℚ) = RatFunc.C 12 := (map_ofNat RatFunc.C 12).symm
    rw [add_comm, h12, ← one_mul (s ^ 4), ← map_one RatFunc.C]
    exact ratFunc_const_plus_X4_ne_zero ha (by norm_num)
  obtain ⟨hns₂, h2P, _⟩ := elkiesBasePoint_double_coords ha₀ hs hΔ hC
  have h2P_tor : IsOfFinAddOrder ((2 : ℕ) • elkiesBasePoint ha₀ hs hΔ) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor ⊢
    obtain ⟨n, hn, hnx⟩ := htor
    exact ⟨n, hn, by rw [← mul_nsmul, mul_comm, mul_nsmul, hnx, nsmul_zero]⟩
  let W_poly : WeierstrassCurve (Polynomial ℚ) := elkiesCurve (Polynomial.C a) Polynomial.X
  have hW_bc : W_poly.baseChange (RatFunc ℚ) = elkiesCurve a₀ s := by
    ext <;> simp [W_poly, a₀, s, WeierstrassCurve.baseChange, elkiesCurve_a₁, elkiesCurve_a₂,
      elkiesCurve_a₃, elkiesCurve_a₄, elkiesCurve_a₆, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
      map_ofNat] ; ring
  set x₂ := (s ^ 16 - 464 * s ^ 12 * a₀ + 1632 * s ^ 8 * a₀ ^ 2 +
      768 * a₀ ^ 3 * s ^ 4 + 256 * a₀ ^ 4) / (4 * s ^ 4 * (s ^ 4 + 12 * a₀) ^ 2)
  set y₂ := -((-16 * a₀ ^ 2 - 32 * s ^ 4 * a₀ + s ^ 8) *
      (s ^ 16 + 1136 * s ^ 12 * a₀ - 928 * s ^ 8 * a₀ ^ 2 +
        1792 * a₀ ^ 3 * s ^ 4 + 256 * a₀ ^ 4)) / (8 * s ^ 6 * (s ^ 4 + 12 * a₀) ^ 3)
  have hns₂' : (W_poly.baseChange (RatFunc ℚ)).toAffine.Nonsingular x₂ y₂ :=
    hW_bc ▸ hns₂
  have h2P_some : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at h2P_tor ⊢
    obtain ⟨n, hn, hnx⟩ := h2P_tor
    rw [h2P, smul_neg, neg_eq_zero] at hnx
    exact ⟨n, hn, hnx⟩
  have h2P_tor' : IsOfFinAddOrder (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂') :=
    elkies_tor_congr hW_bc.symm hns₂ hns₂' h2P_some
  have hnl := WeierstrassCurve.isInteger_or_order_two_of_torsion_of_squarefree
    W_poly hns₂' h2P_tor' fun _ p hp _ ↦ by
      rw [Int.cast_natCast, ← Polynomial.C_eq_natCast]
      exact ((IsUnit.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)).map Polynomial.C).squarefree
  have h4x_int : IsLocalization.IsInteger (Polynomial ℚ) (4 * x₂) := by
    rcases hnl with ⟨⟨f, hf⟩, _⟩ | ⟨_, h4x, _⟩
    · exact ⟨4 * f, by rw [map_mul, map_ofNat, hf]⟩
    · exact h4x
  rcases h4x_int with ⟨f, hf⟩
  have hden_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (Polynomial.X ^ 4 * (Polynomial.X ^ 4 + 12 * Polynomial.C a) ^ 2) ≠ 0 := by
    simp only [map_mul, map_pow, map_add, map_ofNat, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    exact mul_ne_zero (pow_ne_zero 4 hs) (pow_ne_zero 2 hC)
  have h4x_eq : 4 * x₂ =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (Polynomial.X ^ 16 - 464 * Polynomial.X ^ 12 * Polynomial.C a +
          1632 * Polynomial.X ^ 8 * Polynomial.C a ^ 2 +
          768 * Polynomial.C a ^ 3 * Polynomial.X ^ 4 + 256 * Polynomial.C a ^ 4) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (Polynomial.X ^ 4 * (Polynomial.X ^ 4 + 12 * Polynomial.C a) ^ 2) := by
    simp only [x₂, a₀, s, map_sub, map_add, map_mul, map_pow, map_ofNat,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    field_simp
  rw [h4x_eq, eq_div_iff hden_ne, ← map_mul] at hf
  have hpoly : f * (Polynomial.X ^ 4 * (Polynomial.X ^ 4 + 12 * Polynomial.C a) ^ 2) =
      Polynomial.X ^ 16 - 464 * Polynomial.X ^ 12 * Polynomial.C a +
        1632 * Polynomial.X ^ 8 * Polynomial.C a ^ 2 +
        768 * Polynomial.C a ^ 3 * Polynomial.X ^ 4 + 256 * Polynomial.C a ^ 4 :=
    RatFunc.algebraMap_injective ℚ hf
  have heval0 := congrArg (Polynomial.eval 0) hpoly
  simp [ha] at heval0

private lemma elkies_good_nsmul {K : Type*} [Field K] [DecidableEq K]
    {a s : K} (hs : s ≠ 0) {P : (elkiesCurve a s).toAffine.Point}
    (hnsmul_ne : ∀ n : ℕ, n ≠ 0 → n • P ≠ 0) {n : ℕ}
    (hn : n ∈ Set.univ \ ({0} ∪ {n : ℕ | (n • P).xRep 0 = 0} ∪
      {n : ℕ | (n • P).xRep 0 = 4 * s ^ 4})) :
    ∃ (A V : K) (hns : (elkiesCurve a s).toAffine.Nonsingular A V),
      n • P = .some A V hns ∧ A ≠ 0 ∧ -A + 4 * s ^ 4 ≠ 0 ∧ V ≠ 0 ∧ V / s ^ 2 ≠ 0 := by
  have hn0 : n ≠ 0 := fun h ↦ hn.2 (Or.inl (Or.inl h))
  have hA_xrep : (n • P).xRep 0 ≠ 0 := fun h ↦ hn.2 (Or.inl (Or.inr h))
  have hB_xrep : (n • P).xRep 0 ≠ 4 * s ^ 4 := fun h ↦ hn.2 (Or.inr h)
  rcases hQ : n • P with _ | ⟨A, V, hns⟩
  · exact absurd hQ (hnsmul_ne n hn0)
  · have hA : A ≠ 0 := by
      simpa only [hQ, WeierstrassCurve.Affine.Point.xRep_some, Matrix.cons_val_zero] using hA_xrep
    have hB : -A + 4 * s ^ 4 ≠ 0 := by
      intro h
      apply hB_xrep
      have hA_eq : A = 4 * s ^ 4 := by linear_combination -h
      simpa only [hQ, WeierstrassCurve.Affine.Point.xRep_some, Matrix.cons_val_zero] using hA_eq
    have hV : V ≠ 0 := by
      intro hV0
      apply hnsmul_ne (2 * n) (by omega)
      rw [mul_comm 2 n, mul_nsmul, two_nsmul, hQ]
      apply WeierstrassCurve.Affine.Point.add_of_Y_eq rfl
      simp [WeierstrassCurve.Affine.negY, elkiesCurve_a₁, elkiesCurve_a₃, hV0]
    exact ⟨A, V, hns, rfl, hA, hB, hV, div_ne_zero hV (pow_ne_zero 2 hs)⟩

/-- Whenever `P = elkiesBasePoint ha hs hΔ` has infinite order on `elkiesCurve a s`, its multiples
generate infinitely many distinct triples in `InElkiesFamily a s`. -/
theorem infinite_elkiesFamily_of_not_isOfFinAddOrder {K : Type*} [Field K] [DecidableEq K]
    [NeZero (2 : K)] {a s : K} (ha : a ≠ 0) (hs : s ≠ 0) (hΔ : 4 * a + 27 * s ^ 4 ≠ 0)
    (hinf : ¬ IsOfFinAddOrder (elkiesBasePoint ha hs hΔ)) :
    {sol : K × K × K | InElkiesFamily a s sol.1 sol.2.1 sol.2.2}.Infinite := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  set E := (elkiesCurve a s).toAffine
  set P₂ := elkiesBasePoint ha hs hΔ
  have hnsmul_ne : ∀ n : ℕ, n ≠ 0 → n • P₂ ≠ 0 := fun n hn h0 ↦
    hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, h0⟩)
  have hnsmul_inj : Function.Injective (fun n : ℕ ↦ n • P₂) := by
    intro m n hmn
    dsimp only at hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exfalso
      exact hnsmul_ne (n - m) (by omega)
        (by rw [sub_nsmul P₂ hlt.le, hmn, add_neg_cancel])
    · rfl
    · exfalso
      exact hnsmul_ne (m - n) (by omega)
        (by rw [sub_nsmul P₂ hgt.le, hmn, add_neg_cancel])
  let S_bad : Set ℕ :=
    {0} ∪ {n : ℕ | (n • P₂).xRep 0 = 0} ∪ {n : ℕ | (n • P₂).xRep 0 = 4 * s ^ 4}
  have hS_bad : S_bad.Finite :=
    ((Set.finite_singleton 0).union ((E.finite_preimage_xRep0 0).preimage hnsmul_inj.injOn)).union
      ((E.finite_preimage_xRep0 (4 * s ^ 4)).preimage hnsmul_inj.injOn)
  have hS_good : (Set.univ \ S_bad).Infinite := Set.infinite_univ.sdiff hS_bad
  let phi : ℕ → K × K × K := fun n ↦
    match n • P₂ with
    | 0 => (0, 0, 0)
    | .some A V _ => elkiesSolOfCoords a s A V
  have hmaps : Set.MapsTo phi (Set.univ \ S_bad)
      {sol : K × K × K | InElkiesFamily a s sol.1 sol.2.1 sol.2.2} := by
    intro n hn
    obtain ⟨A, V, hns, hQ, hA, hB, _, hC⟩ := elkies_good_nsmul hs hnsmul_ne hn
    have hphi : phi n = elkiesSolOfCoords a s A V := by simp only [phi, hQ]
    rw [Set.mem_ofPred_eq, hphi]
    exact ⟨A, -A + 4 * s ^ 4, V / s ^ 2, hA, hB, hC, rfl,
      (elkiesAnsatz_isEulerThreeSol_iff ha hs hA hB hC).mpr
        ((elkiesCurve_of_specialization hs).2 hns.1)⟩
  have himg_inf : (phi '' (Set.univ \ S_bad)).Infinite := by
    intro hfin
    let recoverA : K × K × K → K := fun sol ↦ 4 * s ^ 4 * sol.1 * sol.2.1 * sol.2.2 ^ 2 / a
    have hsub : (Set.univ \ S_bad) ⊆
        ⋃ sol ∈ phi '' (Set.univ \ S_bad), {n : ℕ | (n • P₂).xRep 0 = recoverA sol} := by
      intro n hn
      rw [Set.mem_iUnion₂]
      refine ⟨phi n, Set.mem_image_of_mem phi hn, ?_⟩
      obtain ⟨A, V, _, hQ, hA, hB, _, hC⟩ := elkies_good_nsmul hs hnsmul_ne hn
      simp only [Set.mem_ofPred_eq, hQ, WeierstrassCurve.Affine.Point.xRep_some,
        Matrix.cons_val_zero, recoverA, phi, elkiesSolOfCoords_def, elkiesAnsatz_def]
      field_simp
      norm_num
    exact hS_good ((hfin.biUnion fun sol _ ↦
      (E.finite_preimage_xRep0 (recoverA sol)).preimage hnsmul_inj.injOn).subset hsub)
  exact himg_inf.mono (Set.image_subset_iff.mpr hmaps)

/-- For `a = 0`, Elkies's family over `ℚ` contains infinitely many distinct rational solutions. -/
theorem infinite_elkiesFamily_rat_solutions_zero :
    {sol : ℚ × ℚ × ℚ | InElkiesFamily (0 : ℚ) 1 sol.1 sol.2.1 sol.2.2}.Infinite := by
  let f : ℕ → ℚ × ℚ × ℚ := fun n ↦ elkiesAnsatz 0 1 1 1 ((n : ℚ) + 1)
  have hinj : Function.Injective f := by
    intro m n hmn
    have hz := congrArg (fun q ↦ q.2.2) hmn
    simp only [f, elkiesAnsatz_snd_snd] at hz
    have hrat : (m : ℚ) = (n : ℚ) := by linarith
    exact Nat.cast_injective hrat
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hC : ((n : ℚ) + 1) ≠ 0 := by positivity
  refine ⟨1, 1, (n : ℚ) + 1, one_ne_zero, one_ne_zero, hC, rfl, ?_⟩
  simp [f, isEulerThreeSol_iff, elkiesAnsatz_def]

/-- For every nonzero `a : ℚ`, Elkies's family contains infinitely many rational solutions to
`x * y * z * (x + y + z) = a`. -/
theorem infinite_elkiesFamily_rat_solutions {a : ℚ} (ha : a ≠ 0) :
    {sol : ℚ × ℚ × ℚ |
      InElkiesFamily a ((a.den : ℚ) * ((100 * |a.num| + 1 : ℤ) : ℚ))
        sol.1 sol.2.1 sol.2.2}.Infinite :=
  infinite_elkiesFamily_of_not_isOfFinAddOrder ha
    (elkies_rat_nonvanishing ha).1 (elkies_rat_nonvanishing ha).2.1
    (elkiesBasePoint_not_isOfFinAddOrder ha)

/-- For an arbitrary rational `a : ℚ`, there exists `s ≠ 0` such that Elkies's family contains
infinitely many distinct rational solutions to `x * y * z * (x + y + z) = a`. -/
theorem exists_infinite_elkiesFamily_rat_solutions (a : ℚ) :
    ∃ s : ℚ, s ≠ 0 ∧
      {sol : ℚ × ℚ × ℚ | InElkiesFamily a s sol.1 sol.2.1 sol.2.2}.Infinite := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨1, one_ne_zero, infinite_elkiesFamily_rat_solutions_zero⟩
  · exact ⟨_, (elkies_rat_nonvanishing ha).1, infinite_elkiesFamily_rat_solutions ha⟩

/-- For an arbitrary `a : ℚ`, Elkies's family contains infinitely many distinct parametric
solutions over `RatFunc ℚ` to `x * y * z * (x + y + z) = C a`. -/
theorem infinite_elkiesFamily_parametric_solutions (a : ℚ) :
    {sol : RatFunc ℚ × RatFunc ℚ × RatFunc ℚ |
      InElkiesFamily (RatFunc.C a) RatFunc.X sol.1 sol.2.1 sol.2.2}.Infinite := by
  classical
  by_cases ha : a = 0
  · subst ha
    let f : ℕ → RatFunc ℚ × RatFunc ℚ × RatFunc ℚ :=
      fun n ↦ elkiesAnsatz (RatFunc.C 0) RatFunc.X 1 1 (RatFunc.X ^ (n + 1))
    have hinj : Function.Injective f := by
      intro m n hmn
      have hz := congrArg (fun q ↦ q.2.2) hmn
      simp only [f, elkiesAnsatz_snd_snd] at hz
      have h2 : (2 : RatFunc ℚ) ≠ 0 := by norm_num
      have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
      have hpow : (RatFunc.X : RatFunc ℚ) ^ (m + 1) = (RatFunc.X : RatFunc ℚ) ^ (n + 1) := by
        rw [div_eq_div_iff (mul_ne_zero h2 one_ne_zero) (mul_ne_zero h2 one_ne_zero)] at hz
        exact mul_left_cancel₀ hX (mul_right_cancel₀ (mul_ne_zero h2 one_ne_zero)
          (by linear_combination hz))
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
    refine ⟨1, 1, RatFunc.X ^ (n + 1), one_ne_zero, one_ne_zero, hC, rfl, ?_⟩
    simp [f, isEulerThreeSol_iff, elkiesAnsatz_def]
  · have hΔ : 4 * RatFunc.C a + 27 * RatFunc.X ^ 4 ≠ 0 := by
      have h4 : (4 : RatFunc ℚ) = RatFunc.C 4 := (map_ofNat RatFunc.C 4).symm
      have h27 : (27 : RatFunc ℚ) = RatFunc.C 27 := (map_ofNat RatFunc.C 27).symm
      rw [h4, h27]
      exact ratFunc_const_plus_X4_ne_zero ha (by norm_num)
    exact infinite_elkiesFamily_of_not_isOfFinAddOrder
      (fun h ↦ ha (RatFunc.C_injective (h.trans (map_zero RatFunc.C).symm)))
      (RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero) hΔ
      (elkiesBasePoint_ratFunc_not_isOfFinAddOrder ha)

end Papers.arxiv_2209_08157
