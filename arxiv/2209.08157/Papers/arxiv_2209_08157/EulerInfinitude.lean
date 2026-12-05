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

public import Papers.arxiv_2209_08157.EulerAlgebra
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 2 (Infinitude): Nagell–Lutz Infinite Order and Infinitely Many Euler Solutions

Formalizes the infinitude results in Section 2 of Tomita–Couto (`arXiv:2209.08157v1`):
1. Infinite additive order of the base point `P₁ = (4 s^4, 16 s^6 - 8 s^2 a t^4)` on
   `eulerCurve a s t` via Nagell–Lutz over `ℤ` (for arbitrary `a ∈ ℚˣ`) and over `ℚ[t]`
   (for `RatFunc ℚ`).
2. Infinitely many distinct rational solutions and infinitely many distinct parametric solutions
   in Euler's family for arbitrary `a : ℚ` (including `a = 0`).

## Main declarations

- `eulerBasePoint_not_isOfFinAddOrder`, `eulerBasePoint_ratFunc_not_isOfFinAddOrder`: infinite
  order of `P₁` over `ℚ` and over `ℚ(t)`.
- `infinite_inEulerFamily_of_not_isOfFinAddOrder`: infinitely many distinct solutions from an
  infinite-order base point.
- `infinite_eulerFamily_rat_solutions_zero`, `infinite_eulerFamily_rat_solutions`,
  `exists_infinite_eulerFamily_rat_solutions`, `infinite_eulerFamily_parametric_solutions`:
  infinitely many rational and parametric solutions for arbitrary `a : ℚ`.

## Source correspondence

- `main.tex` (`arXiv:2209.08157v1`), Section 2 (lines 61, 115–125).

## Formalization Notes

- None.
-/

public section

namespace Papers.arxiv_2209_08157

open WeierstrassCurve WeierstrassCurve.Affine

private theorem isOfFinAddOrder_point_some_congr {K : Type*} [Field K] [DecidableEq K]
    {W₁ W₂ : WeierstrassCurve K} (hW : W₁ = W₂) {x y : K}
    {h₁ : W₁.toAffine.Nonsingular x y} {h₂ : W₂.toAffine.Nonsingular x y}
    (htor : IsOfFinAddOrder (Point.some _ _ h₂)) :
    IsOfFinAddOrder (Point.some _ _ h₁) := by
  subst hW; exact htor

private theorem rat_baseChange_eulerCurve (a : ℚ) :
    (eulerCurve (a.num * (a.den : ℤ) ^ 3 * 10000) 1 1).baseChange ℚ =
      eulerCurve a 1 (10 * a.den : ℚ) := by
  have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hk : (a.num : ℚ) * (a.den : ℚ) ^ 3 * 10000 = a * (10 * a.den : ℚ) ^ 4 := by
    calc
      (a.num : ℚ) * (a.den : ℚ) ^ 3 * 10000 =
          ((a.num : ℚ) / (a.den : ℚ)) * (10 * (a.den : ℚ)) ^ 4 := by field_simp; ring
      _ = a * (10 * (a.den : ℚ)) ^ 4 := by rw [Rat.num_div_den]
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  ext <;> dsimp only <;>
    simp only [eulerCurve_a₁, eulerCurve_a₂, eulerCurve_a₃, eulerCurve_a₄, eulerCurve_a₆,
      algebraMap_int_eq, eq_intCast] <;> push_cast
  · ring
  · ring
  · rw [hk]; ring
  · rw [hk]; ring
  · rw [hk]; ring

/-- For any nonzero rational `a : ℚ`, the base point `P₁` on `eulerCurve a 1 (10 * a.den)` has
infinite additive order. -/
theorem eulerBasePoint_not_isOfFinAddOrder {a : ℚ} (ha : a ≠ 0) :
    ¬ IsOfFinAddOrder
      (eulerBasePoint (a := a) (t := (10 * a.den : ℚ)) one_ne_zero) := by
  set t : ℚ := 10 * a.den
  have ht : t ≠ 0 := by positivity
  set k : ℤ := a.num * (a.den : ℤ) ^ 3 * 10000
  have hden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hk_rat : (k : ℚ) = a * t ^ 4 := by
    simp only [k, t]; push_cast
    calc
      (a.num : ℚ) * (a.den : ℚ) ^ 3 * 10000 =
          ((a.num : ℚ) / (a.den : ℚ)) * (10 * (a.den : ℚ)) ^ 4 := by field_simp; ring
      _ = a * (10 * (a.den : ℚ)) ^ 4 := by rw [Rat.num_div_den]
  have hk_abs : 10000 ≤ k.natAbs := by
    have hnum_pos : 1 ≤ a.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ha)
    have hden_pos : 1 ≤ a.den ^ 3 := Nat.one_le_pow 3 a.den a.den_pos
    have hk_natAbs : k.natAbs = a.num.natAbs * a.den ^ 3 * 10000 := by
      simp only [k, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]; rfl
    nlinarith
  have hk2_abs : 9998 ≤ (k - 2).natAbs := by
    have htri : k.natAbs ≤ (k - 2).natAbs + (2 : ℤ).natAbs := by
      simpa using Int.natAbs_add_le (k - 2) 2
    omega
  have hk2_ne : (k - 2 : ℤ) ≠ 0 := fun h ↦ by rw [h] at hk2_abs; norm_num at hk2_abs
  have hA : a * t ^ 4 - 2 * (1 : ℚ) ^ 4 ≠ 0 := by rw [← hk_rat]; exact_mod_cast hk2_ne
  obtain ⟨hns2, h2P⟩ := eulerBasePoint_double_coords (a := a) (t := t) one_ne_zero hA
  intro htor
  have htor2 : IsOfFinAddOrder ((2 : ℕ) • eulerBasePoint (a := a) (t := t) one_ne_zero) :=
    htor.nsmul
  rw [h2P] at htor2
  set W : WeierstrassCurve ℤ := eulerCurve k 1 1
  have hW : W.baseChange ℚ = eulerCurve a 1 t := rat_baseChange_eulerCurve a
  set x₂ := 4 * (1 : ℚ) ^ 4 * (7 * a ^ 2 * t ^ 8 + 26 * a * (1 : ℚ) ^ 4 * t ^ 4 + (1 : ℚ) ^ 8) /
    (a * t ^ 4 - 2 * (1 : ℚ) ^ 4) ^ 2
  set y₂ := 24 * (1 : ℚ) ^ 6 * (4 * a * t ^ 4 + (1 : ℚ) ^ 4) *
    (2 * a ^ 2 * t ^ 8 + 10 * a * (1 : ℚ) ^ 4 * t ^ 4 - (1 : ℚ) ^ 8) /
    (a * t ^ 4 - 2 * (1 : ℚ) ^ 4) ^ 3
  have hns2' : (W.baseChange ℚ).toAffine.Nonsingular x₂ y₂ := by rwa [hW]
  have hnl := WeierstrassCurve.isInteger_or_order_two_of_torsion_rat hns2'
    (isOfFinAddOrder_point_some_congr hW htor2)
  have hint4 : IsLocalization.IsInteger ℤ (4 * x₂) := by
    rcases hnl with ⟨⟨m, hm⟩, _⟩ | ⟨_, hx4, _⟩
    · rw [algebraMap_int_eq, eq_intCast] at hm
      exact ⟨4 * m, by rw [algebraMap_int_eq, eq_intCast]; push_cast; rw [hm]⟩
    · exact hx4
  rcases hint4 with ⟨m, hm⟩
  rw [algebraMap_int_eq, eq_intCast] at hm
  have hx₂_eq : x₂ = 4 * (7 * (k : ℚ) ^ 2 + 26 * (k : ℚ) + 1) / ((k : ℚ) - 2) ^ 2 := by
    have hx₂_rew : x₂ =
        4 * (7 * (a * t ^ 4) ^ 2 + 26 * (a * t ^ 4) + 1) / (a * t ^ 4 - 2) ^ 2 := by
      simp only [x₂]; ring
    rw [hx₂_rew, ← hk_rat]
  have hx₂_val : 4 * x₂ = ((16 * (7 * k ^ 2 + 26 * k + 1) : ℤ) : ℚ) / (((k - 2) ^ 2 : ℤ) : ℚ) := by
    rw [hx₂_eq]; push_cast; ring
  rw [hx₂_val, eq_div_iff (by exact_mod_cast pow_ne_zero 2 hk2_ne)] at hm
  have hm_int : m * (k - 2) ^ 2 = 16 * (7 * k ^ 2 + 26 * k + 1) := by exact_mod_cast hm
  have hdvd1 : (k - 2) ∣ 16 * (7 * k ^ 2 + 26 * k + 1) :=
    ⟨m * (k - 2), by rw [← hm_int]; ring⟩
  have hid : 16 * (7 * k ^ 2 + 26 * k + 1) = (k - 2) * (16 * (7 * k + 40)) + 1296 := by ring
  rw [hid] at hdvd1
  have hdvd2 : (k - 2) ∣ 1296 := (dvd_add_right ⟨16 * (7 * k + 40), rfl⟩).mp hdvd1
  have hle : (k - 2).natAbs ≤ (1296 : ℤ).natAbs :=
    Nat.le_of_dvd (by decide) (Int.natAbs_dvd_natAbs.mpr hdvd2)
  omega

private theorem ratFunc_C_ne_zero {a : ℚ} (ha : a ≠ 0) : (RatFunc.C a : RatFunc ℚ) ≠ 0 := by
  intro h
  rw [← map_zero RatFunc.C] at h
  exact ha (RatFunc.C_injective h)

private theorem ratFunc_baseChange_eulerCurve (a : ℚ) :
    (eulerCurve (Polynomial.C a) 1 Polynomial.X).baseChange (RatFunc ℚ) =
      eulerCurve (RatFunc.C a) 1 (RatFunc.X : RatFunc ℚ) := by
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map]
  ext <;> dsimp only <;>
    simp only [eulerCurve_a₁, eulerCurve_a₂, eulerCurve_a₃, eulerCurve_a₄, eulerCurve_a₆,
      map_neg, map_one, map_mul, map_pow, map_ofNat]
  all_goals rfl

/-- For any nonzero rational `a : ℚ`, the base point `P₁` on `eulerCurve (RatFunc.C a) 1 RatFunc.X`
over `ℚ(t)` has infinite additive order. -/
theorem eulerBasePoint_ratFunc_not_isOfFinAddOrder
    {a : ℚ} (ha : a ≠ 0) :
    let _ : DecidableEq (RatFunc ℚ) := Classical.decEq (RatFunc ℚ)
    ¬ IsOfFinAddOrder
      (@eulerBasePoint (RatFunc ℚ) _ ⟨by norm_num⟩ ⟨by norm_num⟩
        (RatFunc.C a) 1 (RatFunc.X : RatFunc ℚ) one_ne_zero) := by
  intro _
  have ht_rf : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hinj := IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)
  set pA : Polynomial ℚ := Polynomial.C a * Polynomial.X ^ 4 - 2
  have hpA_deg : pA.natDegree = 4 := by
    have h1 : (Polynomial.C a * Polynomial.X ^ 4 : Polynomial ℚ).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul ha, Polynomial.natDegree_X_pow]
    have h2 : (2 : Polynomial ℚ).natDegree < (Polynomial.C a * Polynomial.X ^ 4).natDegree := by
      rw [h1]; norm_num
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
  have hpA_ne : pA ≠ 0 := fun h ↦ by
    rw [h, Polynomial.natDegree_zero] at hpA_deg; norm_num at hpA_deg
  have hA_rf : RatFunc.C a * (RatFunc.X : RatFunc ℚ) ^ 4 - 2 * (1 : RatFunc ℚ) ^ 4 ≠ 0 := by
    have hmap : algebraMap (Polynomial ℚ) (RatFunc ℚ) pA =
        RatFunc.C a * (RatFunc.X : RatFunc ℚ) ^ 4 - 2 * (1 : RatFunc ℚ) ^ 4 := by
      simp only [pA, map_sub, map_mul, map_pow, map_ofNat,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
      ring
    rw [← hmap]
    exact fun h ↦ hpA_ne ((injective_iff_map_eq_zero _).mp hinj pA h)
  obtain ⟨hns2, h2P⟩ :=
    @eulerBasePoint_double_coords (RatFunc ℚ) _ _ ⟨by norm_num⟩ ⟨by norm_num⟩
      (RatFunc.C a) 1 RatFunc.X one_ne_zero hA_rf
  intro htor
  have htor2 :
      IsOfFinAddOrder ((2 : ℕ) •
        @eulerBasePoint (RatFunc ℚ) _ ⟨by norm_num⟩ ⟨by norm_num⟩
          (RatFunc.C a) 1 RatFunc.X one_ne_zero) :=
    htor.nsmul
  rw [h2P] at htor2
  set W : WeierstrassCurve (Polynomial ℚ) := eulerCurve (Polynomial.C a) 1 Polynomial.X
  have hW : W.baseChange (RatFunc ℚ) = eulerCurve (RatFunc.C a) 1 (RatFunc.X : RatFunc ℚ) :=
    ratFunc_baseChange_eulerCurve a
  set x₂ : RatFunc ℚ := 4 * (1 : RatFunc ℚ) ^ 4 *
      (7 * (RatFunc.C a) ^ 2 * (RatFunc.X : RatFunc ℚ) ^ 8 +
        26 * RatFunc.C a * (1 : RatFunc ℚ) ^ 4 * (RatFunc.X : RatFunc ℚ) ^ 4 +
        (1 : RatFunc ℚ) ^ 8) /
    (RatFunc.C a * (RatFunc.X : RatFunc ℚ) ^ 4 - 2 * (1 : RatFunc ℚ) ^ 4) ^ 2
  set y₂ : RatFunc ℚ := 24 * (1 : RatFunc ℚ) ^ 6 *
      (4 * RatFunc.C a * (RatFunc.X : RatFunc ℚ) ^ 4 + (1 : RatFunc ℚ) ^ 4) *
      (2 * (RatFunc.C a) ^ 2 * (RatFunc.X : RatFunc ℚ) ^ 8 +
        10 * RatFunc.C a * (1 : RatFunc ℚ) ^ 4 * (RatFunc.X : RatFunc ℚ) ^ 4 -
        (1 : RatFunc ℚ) ^ 8) /
    (RatFunc.C a * (RatFunc.X : RatFunc ℚ) ^ 4 - 2 * (1 : RatFunc ℚ) ^ 4) ^ 3
  have hns2' : (W.baseChange (RatFunc ℚ)).toAffine.Nonsingular x₂ y₂ := by rwa [hW]
  have hnl := WeierstrassCurve.isInteger_or_order_two_of_torsion_of_squarefree W hns2'
    (isOfFinAddOrder_point_some_congr hW htor2) fun _ p hp _ ↦ by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hunit : IsUnit ((p : ℤ) : Polynomial ℚ) := by
        rw [Int.cast_natCast, ← Polynomial.C_eq_natCast]
        exact Polynomial.isUnit_C.mpr (Ne.isUnit hp_ne)
      exact hunit.squarefree
  have hint4 : IsLocalization.IsInteger (Polynomial ℚ) (4 * x₂) := by
    rcases hnl with ⟨⟨m, hm⟩, _⟩ | ⟨_, hx4, _⟩
    · exact ⟨4 * m, by rw [map_mul, map_ofNat, hm]⟩
    · exact hx4
  rcases hint4 with ⟨m, hm⟩
  set pN : Polynomial ℚ :=
    16 * (7 * (Polynomial.C a) ^ 2 * Polynomial.X ^ 8 +
      26 * Polynomial.C a * Polynomial.X ^ 4 + 1)
  have hx₂_val : 4 * x₂ =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) pN /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (pA ^ 2) := by
    have hmapN : algebraMap (Polynomial ℚ) (RatFunc ℚ) pN =
        16 * (7 * (RatFunc.C a) ^ 2 * (RatFunc.X : RatFunc ℚ) ^ 8 +
          26 * RatFunc.C a * (RatFunc.X : RatFunc ℚ) ^ 4 + 1) := by
      simp only [pN, map_mul, map_pow, map_add, map_one, map_ofNat,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have hmapA2 : algebraMap (Polynomial ℚ) (RatFunc ℚ) (pA ^ 2) =
        (RatFunc.C a * (RatFunc.X : RatFunc ℚ) ^ 4 - 2) ^ 2 := by
      simp only [pA, map_pow, map_sub, map_mul, map_ofNat,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hmapN, hmapA2]; simp only [x₂]; ring
  rw [hx₂_val, eq_div_iff (fun h ↦ pow_ne_zero 2 hpA_ne
    ((injective_iff_map_eq_zero _).mp hinj (pA ^ 2) h)), ← map_mul] at hm
  have hm_poly : m * pA ^ 2 = pN := hinj hm
  have hdvd1 : pA ∣ pN := ⟨m * pA, by rw [← hm_poly]; ring⟩
  have hid : pN = pA * (16 * (7 * Polynomial.C a * Polynomial.X ^ 4 + 40)) + 1296 := by
    simp only [pN, pA]; ring
  rw [hid] at hdvd1
  have hdvd2 : pA ∣ (1296 : Polynomial ℚ) :=
    (dvd_add_right ⟨16 * (7 * Polynomial.C a * Polynomial.X ^ 4 + 40), rfl⟩).mp hdvd1
  have h1296_eq : (1296 : Polynomial ℚ) = Polynomial.C 1296 := rfl
  have h1296_ne : (1296 : Polynomial ℚ) ≠ 0 := by
    rw [h1296_eq]; exact Polynomial.C_ne_zero.mpr (by norm_num)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd2 h1296_ne
  rw [hpA_deg, h1296_eq, Polynomial.natDegree_C] at hdeg_le
  omega

private theorem finite_on_curve_of_Y_eq_zero {K : Type*} [Field K] (a s t : K) :
    {p : K × K | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 = 0}.Finite := by
  classical
  let P : Polynomial K := Polynomial.X ^ 3 - Polynomial.C (4 * s ^ 4) * Polynomial.X ^ 2 +
    Polynomial.C (64 * a * t ^ 4 * s ^ 4) * Polynomial.X -
    Polynomial.C (256 * a * t ^ 4 * s ^ 8)
  have hmonic : P.Monic := by dsimp [P]; monicity!
  refine (P.roots.toFinset.finite_toSet.image fun x ↦ (x, (0 : K))).subset ?_
  rintro ⟨x, y⟩ ⟨hE, rfl⟩
  rw [eulerCurve_equation_iff] at hE
  refine ⟨x, ?_, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot]
  simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -hE

private theorem finite_on_curve_of_eulerQuarticU_eq {K : Type*} [Field K] [NeZero (2 : K)]
    {a s t : K} (hs : s ≠ 0) (U₀ : K) :
    {p : K × K | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
      eulerQuarticU s p.1 p.2 = U₀}.Finite := by
  classical
  by_cases hU₀ : U₀ = 0
  · subst hU₀
    let Q : Polynomial K := Polynomial.X ^ 2 +
      Polynomial.C (-4 * s ^ 2 * (4 * s ^ 4) + 8 * s ^ 2 * a * t ^ 4) * Polynomial.X -
      Polynomial.C ((4 * s ^ 4) ^ 3 - 4 * s ^ 4 * (4 * s ^ 4) ^ 2 +
        64 * a * t ^ 4 * s ^ 4 * (4 * s ^ 4) - 256 * a * t ^ 4 * s ^ 8)
    have hmonic : Q.Monic := by dsimp [Q]; monicity!
    refine (Q.roots.toFinset.finite_toSet.image fun y ↦ (4 * s ^ 4, y)).subset ?_
    rintro ⟨x, y⟩ ⟨hE, hY, hU⟩
    rw [eulerQuarticU_def, div_eq_zero_iff] at hU
    have hx : x = 4 * s ^ 4 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (hU.resolve_right hY)).resolve_left
        (mul_ne_zero (NeZero.ne 2) (pow_ne_zero 2 hs)))
    subst hx
    rw [eulerCurve_equation_iff] at hE
    refine ⟨y, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero,
      Polynomial.IsRoot]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    linear_combination hE
  · set c := 2 * s ^ 2 / U₀
    let P : Polynomial K := Polynomial.X ^ 3 -
      Polynomial.C (4 * s ^ 4 + c ^ 2 - 4 * s ^ 2 * c) * Polynomial.X ^ 2 +
      Polynomial.C (64 * a * t ^ 4 * s ^ 4 + 8 * s ^ 4 * c ^ 2 -
        16 * s ^ 6 * c - 8 * s ^ 2 * a * t ^ 4 * c) * Polynomial.X -
      Polynomial.C (256 * a * t ^ 4 * s ^ 8 + 16 * s ^ 8 * c ^ 2 -
        32 * s ^ 6 * a * t ^ 4 * c)
    have hmonic : P.Monic := by dsimp [P]; monicity!
    refine (P.roots.toFinset.finite_toSet.image
      fun x ↦ (x, 2 * s ^ 2 * (x - 4 * s ^ 4) / U₀)).subset ?_
    rintro ⟨x, y⟩ ⟨hE, hY, hU⟩
    rw [eulerQuarticU_def] at hU
    have hy : y = 2 * s ^ 2 * (x - 4 * s ^ 4) / U₀ := by
      rw [div_eq_iff hY] at hU; rw [eq_div_iff hU₀]; linear_combination hU.symm
    rw [eulerCurve_equation_iff, hy] at hE
    refine ⟨x, ?_, Prod.ext rfl hy.symm⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero,
      Polynomial.IsRoot]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, c]
    linear_combination -hE

private theorem finite_on_curve_of_eulerQuarticV_eq_zero {K : Type*} [Field K]
    [NeZero (2 : K)] {a s t : K} (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    {p : K × K | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
      eulerQuarticV a s t p.1 p.2 = 0}.Finite := by
  classical
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = (2 : K) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 (NeZero.ne 2)
  let R : Polynomial K := Polynomial.C (-16 * a * t ^ 4) * Polynomial.X ^ 4 +
    Polynomial.C (4 * a * t ^ 4) * Polynomial.X ^ 3 -
    Polynomial.C (4 * s ^ 4) * Polynomial.X + Polynomial.C (s ^ 4)
  have hR_ne : R ≠ 0 := by
    intro h
    have hcoeff : R.coeff 4 = 0 := by rw [h, Polynomial.coeff_zero]
    simp only [R, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
    norm_num at hcoeff
    rcases hcoeff with (h16z | haz) | htz
    · exact h16 h16z
    · exact ha haz
    · exact ht htz
  refine (R.roots.toFinset.finite_toSet.biUnion fun U₀ _ ↦
    finite_on_curve_of_eulerQuarticU_eq (a := a) (t := t) hs U₀).subset ?_
  rintro ⟨x, y⟩ ⟨hE, hY, hV⟩
  have hQ := eulerQuartic_of_eulerCurve hE hY
  rw [eulerQuarticEq_iff, hV] at hQ
  refine Set.mem_iUnion₂.mpr ⟨eulerQuarticU s x y, ?_, hE, hY, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot]
  simp only [R, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination -hQ

private theorem good_point_nonvanishing {K : Type*} [Field K] [NeZero (2 : K)] [NeZero (3 : K)]
    {a s t X Y : K} (hs : s ≠ 0) (hE : (eulerCurve a s t).toAffine.Equation X Y)
    (hnot : (X, Y) ∉
      ({p : K × K | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 = 0} ∪
        {p | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧ eulerQuarticU s p.1 p.2 = 0} ∪
        {p | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
          eulerQuarticU s p.1 p.2 = 1 / 4} ∪
        {p | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
          eulerQuarticV a s t p.1 p.2 = 0})) :
    Y ≠ 0 ∧ eulerQuarticU s X Y ≠ 0 ∧ 1 - 4 * eulerQuarticU s X Y ≠ 0 ∧
      eulerQuarticV a s t X Y ≠ 0 ∧
      3 * s ^ 2 * eulerQuarticV a s t X Y / (1 - 4 * eulerQuarticU s X Y) ≠ 0 := by
  have hY : Y ≠ 0 := fun h ↦ hnot (Or.inl (Or.inl (Or.inl ⟨hE, h⟩)))
  have hU : eulerQuarticU s X Y ≠ 0 := fun h ↦ hnot (Or.inl (Or.inl (Or.inr ⟨hE, hY, h⟩)))
  have h14U : 1 - 4 * eulerQuarticU s X Y ≠ 0 := by
    intro h
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = (2 : K) ^ 2 := by norm_num
      rw [this]; exact pow_ne_zero 2 (NeZero.ne 2)
    have hU4 : eulerQuarticU s X Y = 1 / 4 := by rw [eq_div_iff h4]; linear_combination -h
    exact hnot (Or.inl (Or.inr ⟨hE, hY, hU4⟩))
  have hV : eulerQuarticV a s t X Y ≠ 0 := fun h ↦ hnot (Or.inr ⟨hE, hY, h⟩)
  exact ⟨hY, hU, h14U, hV,
    div_ne_zero (mul_ne_zero (mul_ne_zero (NeZero.ne 3) (pow_ne_zero 2 hs)) hV) h14U⟩

/-- Whenever the base point `P₁` on `eulerCurve a s t` has infinite additive order, Euler's
family `InEulerFamily a s t` contains infinitely many distinct solutions. -/
theorem infinite_inEulerFamily_of_not_isOfFinAddOrder {K : Type*} [Field K] [DecidableEq K]
    [NeZero (2 : K)] [NeZero (3 : K)] {a s t : K}
    (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (hinf : ¬ IsOfFinAddOrder (eulerBasePoint (a := a) (t := t) hs)) :
    {sol : K × K × K | InEulerFamily a s t sol.1 sol.2.1 sol.2.2}.Infinite := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h3 : (3 : K) ≠ 0 := NeZero.ne 3
  set P₁ := eulerBasePoint (a := a) (t := t) hs
  have hmul_ne : ∀ n : ℕ, (n + 1) • P₁ ≠ 0 := fun n h ↦
    hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n + 1, Nat.succ_pos n, h⟩)
  have hmul_le : ∀ {m n : ℕ}, m ≤ n → (m + 1) • P₁ = (n + 1) • P₁ → m = n := by
    intro m n hle hmn
    have hdiff : (n - m) • P₁ = 0 := by
      have hadd : (n - m) • P₁ + (m + 1) • P₁ = (m + 1) • P₁ := by
        rw [← add_nsmul, show n - m + (m + 1) = n + 1 by omega, hmn]
      exact add_right_cancel (hadd.trans (zero_add _).symm)
    by_contra hne
    exact hinf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n - m, Nat.sub_pos_of_lt (lt_of_le_of_ne hle hne), hdiff⟩)
  have hmul_inj : Function.Injective (fun n : ℕ ↦ (n + 1) • P₁) := fun m n hmn ↦ by
    rcases le_total m n with hle | hle
    · exact hmul_le hle hmn
    · exact (hmul_le hle hmn.symm).symm
  have hex : ∀ n : ℕ, ∃ x y, ∃ hns : (eulerCurve a s t).toAffine.Nonsingular x y,
      (n + 1) • P₁ = Point.some _ _ hns := fun n ↦ by
    rcases hpt : (n + 1) • P₁ with _ | ⟨x, y, hns⟩
    · exact absurd hpt (hmul_ne n)
    · exact ⟨x, y, hns, rfl⟩
  choose x_n y_n hns_n hpt_n using hex
  let pts : ℕ → K × K := fun n ↦ (x_n n, y_n n)
  have hpts_inj : Function.Injective pts := fun m n hmn ↦ by
    apply hmul_inj; dsimp only; rw [hpt_n m, hpt_n n, Point.some.injEq]
    exact ⟨congrArg Prod.fst hmn, congrArg Prod.snd hmn⟩
  let bad : Set (K × K) :=
    {p | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 = 0} ∪
    {p | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧ eulerQuarticU s p.1 p.2 = 0} ∪
    {p | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
      eulerQuarticU s p.1 p.2 = 1 / 4} ∪
    {p | (eulerCurve a s t).toAffine.Equation p.1 p.2 ∧ p.2 ≠ 0 ∧
      eulerQuarticV a s t p.1 p.2 = 0}
  have hbad_fin : bad.Finite :=
    (((finite_on_curve_of_Y_eq_zero a s t).union
      (finite_on_curve_of_eulerQuarticU_eq (a := a) (t := t) hs 0)).union
      (finite_on_curve_of_eulerQuarticU_eq (a := a) (t := t) hs (1 / 4))).union
      (finite_on_curve_of_eulerQuarticV_eq_zero ha hs ht)
  let good : Set (K × K) := Set.range pts \ bad
  have hgood_inf : good.Infinite := (Set.infinite_range_of_injective hpts_inj).sdiff hbad_fin
  let φ : K × K → K × K × K := fun p ↦
    let U := eulerQuarticU s p.1 p.2
    let V := eulerQuarticV a s t p.1 p.2
    eulerAnsatz a s t U 1 (3 * s ^ 2 * V / (1 - 4 * U))
  have hgood_maps : Set.MapsTo φ good {sol | InEulerFamily a s t sol.1 sol.2.1 sol.2.2} := by
    rintro p ⟨⟨n, rfl⟩, hp_not_bad⟩
    have hE : (eulerCurve a s t).toAffine.Equation (x_n n) (y_n n) := (hns_n n).1
    obtain ⟨hY, hU, h14U, _, hC⟩ := good_point_nonvanishing hs hE hp_not_bad
    have hQ := eulerQuartic_of_eulerCurve hE hY
    have hcub := (eulerCubicCond_iff _ _ _ _ _ _).mp
      (eulerCubic_of_eulerQuartic (B := 1) hQ h14U)
    set U := eulerQuarticU s (x_n n) (y_n n)
    set V := eulerQuarticV a s t (x_n n) (y_n n)
    set C := 3 * s ^ 2 * V / (1 - 4 * U)
    have hcub' : 36 * a * s ^ 4 * t ^ 4 * U ^ 3 + 9 * s ^ 8 * 1 ^ 3 + 4 * C ^ 2 * U =
        C ^ 2 * 1 := by simpa only [U, V, C, mul_one] using hcub
    refine ⟨U, 1, C, hU, one_ne_zero, hC, rfl, ?_⟩
    rw [isEulerThreeSol_iff, eulerAnsatz_eq hs ht hU one_ne_zero hC, hcub',
      mul_div_cancel_right₀ a (mul_ne_zero (pow_ne_zero 2 hC) one_ne_zero)]
  intro hfin
  let S := {sol : K × K × K | InEulerFamily a s t sol.1 sol.2.1 sol.2.2}
  have hfiber : ∀ sol ∈ S, (good ∩ φ ⁻¹' {sol}).Finite := by
    rintro ⟨x, y, z⟩ _
    by_cases hyz : y * z = 0
    · refine Set.Finite.subset Set.finite_empty ?_
      rintro p ⟨⟨⟨n, rfl⟩, hp_not_bad⟩, hφ⟩
      have hE : (eulerCurve a s t).toAffine.Equation (x_n n) (y_n n) := (hns_n n).1
      obtain ⟨_, hU, _, _, hC⟩ := good_point_nonvanishing hs hE hp_not_bad
      set U := eulerQuarticU s (x_n n) (y_n n)
      set C := 3 * s ^ 2 * eulerQuarticV a s t (x_n n) (y_n n) / (1 - 4 * U)
      have hy_eq : (eulerAnsatz a s t U 1 C).2.1 = y := congrArg (fun q ↦ q.2.1) hφ
      have hz_eq : (eulerAnsatz a s t U 1 C).2.2 = z := congrArg (fun q ↦ q.2.2) hφ
      simp only [eulerAnsatz_snd_fst, eulerAnsatz_snd_snd] at hy_eq hz_eq
      have hyz_val : y * z = s ^ 2 / (t ^ 2 * U) := by
        rw [← hy_eq, ← hz_eq]; field_simp
      exact div_ne_zero (pow_ne_zero 2 hs) (mul_ne_zero (pow_ne_zero 2 ht) hU)
        (hyz_val.symm.trans hyz)
    · refine (finite_on_curve_of_eulerQuarticU_eq (a := a) (t := t)
        hs (s ^ 2 / (t ^ 2 * y * z))).subset ?_
      rintro p ⟨⟨⟨n, rfl⟩, hp_not_bad⟩, hφ⟩
      have hE : (eulerCurve a s t).toAffine.Equation (x_n n) (y_n n) := (hns_n n).1
      obtain ⟨hY, hU, _, _, hC⟩ := good_point_nonvanishing hs hE hp_not_bad
      set U := eulerQuarticU s (x_n n) (y_n n)
      set C := 3 * s ^ 2 * eulerQuarticV a s t (x_n n) (y_n n) / (1 - 4 * U)
      have hy_eq : (eulerAnsatz a s t U 1 C).2.1 = y := congrArg (fun q ↦ q.2.1) hφ
      have hz_eq : (eulerAnsatz a s t U 1 C).2.2 = z := congrArg (fun q ↦ q.2.2) hφ
      simp only [eulerAnsatz_snd_fst, eulerAnsatz_snd_snd] at hy_eq hz_eq
      refine ⟨hE, hY, ?_⟩
      change U = s ^ 2 / (t ^ 2 * y * z)
      rw [← hy_eq, ← hz_eq]
      field_simp
  exact hgood_inf ((hfin.biUnion hfiber).subset fun p hp ↦
    Set.mem_iUnion₂.mpr ⟨φ p, hgood_maps hp, hp, rfl⟩)

/-- For `a = 0`, Euler's solution family over `ℚ` contains infinitely many distinct rational
solutions. -/
theorem infinite_eulerFamily_rat_solutions_zero :
    {sol : ℚ × ℚ × ℚ | InEulerFamily (0 : ℚ) 1 1 sol.1 sol.2.1 sol.2.2}.Infinite := by
  let f : ℕ → ℚ × ℚ × ℚ := fun n ↦ eulerAnsatz 0 1 1 1 1 ((n : ℚ) + 1)
  have hinj : Function.Injective f := by
    intro m n hmn
    have hz := congrArg (fun q ↦ q.2.2) hmn
    simp only [f, eulerAnsatz_snd_snd] at hz
    have hrat : (m : ℚ) = (n : ℚ) := by linarith
    exact Nat.cast_injective hrat
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  have hC : ((n : ℚ) + 1) ≠ 0 := by positivity
  refine ⟨1, 1, (n : ℚ) + 1, one_ne_zero, one_ne_zero, hC, rfl, ?_⟩
  simp [f, isEulerThreeSol_iff, eulerAnsatz_def]

/-- For any nonzero rational `a : ℚ`, Euler's solution family contains infinitely many distinct
rational solutions `(x, y, z) : ℚ × ℚ × ℚ`. -/
theorem infinite_eulerFamily_rat_solutions {a : ℚ} (ha : a ≠ 0) :
    {sol : ℚ × ℚ × ℚ | InEulerFamily a 1 (10 * a.den) sol.1 sol.2.1 sol.2.2}.Infinite :=
  infinite_inEulerFamily_of_not_isOfFinAddOrder ha one_ne_zero
    (by positivity : (10 * a.den : ℚ) ≠ 0) (eulerBasePoint_not_isOfFinAddOrder ha)

/-- For an arbitrary rational number `a : ℚ`, there exist nonzero parameters `s, t : ℚ` for
which Euler's solution family contains infinitely many distinct rational solutions. -/
theorem exists_infinite_eulerFamily_rat_solutions (a : ℚ) :
    ∃ s t : ℚ, s ≠ 0 ∧ t ≠ 0 ∧
      {sol : ℚ × ℚ × ℚ | InEulerFamily a s t sol.1 sol.2.1 sol.2.2}.Infinite := by
  by_cases ha : a = 0
  · subst ha
    exact ⟨1, 1, one_ne_zero, one_ne_zero, infinite_eulerFamily_rat_solutions_zero⟩
  · exact ⟨1, 10 * a.den, one_ne_zero, by positivity, infinite_eulerFamily_rat_solutions ha⟩

/-- For an arbitrary rational `a : ℚ`, Euler's solution family over `ℚ(t)` contains infinitely
many distinct parametric solutions `(x(t), y(t), z(t))`. -/
theorem infinite_eulerFamily_parametric_solutions (a : ℚ) :
    {sol : RatFunc ℚ × RatFunc ℚ × RatFunc ℚ |
      InEulerFamily (RatFunc.C a) 1 RatFunc.X sol.1 sol.2.1 sol.2.2}.Infinite := by
  classical
  by_cases ha : a = 0
  · subst ha
    let f : ℕ → RatFunc ℚ × RatFunc ℚ × RatFunc ℚ :=
      fun n ↦ eulerAnsatz (RatFunc.C 0) 1 RatFunc.X 1 1 (RatFunc.X ^ (n + 1))
    have hinj : Function.Injective f := by
      intro m n hmn
      have hz := congrArg (fun q ↦ q.2.2) hmn
      simp only [f, eulerAnsatz_snd_snd] at hz
      have h2 : (2 : RatFunc ℚ) ≠ 0 := by norm_num
      have h3 : (3 : RatFunc ℚ) ≠ 0 := by norm_num
      have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
      have hpow : (RatFunc.X : RatFunc ℚ) ^ (m + 1) = (RatFunc.X : RatFunc ℚ) ^ (n + 1) := by
        field_simp at hz
        exact hz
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
    simp [f, isEulerThreeSol_iff, eulerAnsatz_def]
  · exact @infinite_inEulerFamily_of_not_isOfFinAddOrder (RatFunc ℚ) _ _
      ⟨by norm_num⟩ ⟨by norm_num⟩ (RatFunc.C a) 1 RatFunc.X
      (ratFunc_C_ne_zero ha) one_ne_zero (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0)
      (eulerBasePoint_ratFunc_not_isOfFinAddOrder ha)

end Papers.arxiv_2209_08157
