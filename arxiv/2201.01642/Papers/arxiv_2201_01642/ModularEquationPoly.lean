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

public import Papers.arxiv_2201_01642.KroneckerPoly

/-!
# Polynomial Identities and Power-Series Expansion Helpers for `\eqref{Mod-eq-CH}`

This module supplies the power-series `expand`/`rescale` identities, Vieta's fifth-degree Newton
power-sum relation, and the four bivariate modular polynomial identities (`poly2_id_m1`–
`poly2_id_m4`, certified via `BivExpr.eval_eq_of_kroneckerCheck`) used in `ModularEquationCH` to
prove the Chern–Hirschhorn modular equation `\eqref{Mod-eq-CH}`.

## Main declarations

* `prod_rescale_primitive_fifth_expand_two_pentagonalSeries`: Galois norm of $E(X^2)$ at a
  primitive fifth root of unity.
* `poly2_id_m1`–`poly2_id_m4`: bivariate polynomial identities for the $m = 1, 2, 3, 4$ Newton
  power sums of $\xi$.
* `vieta_fifth_from_power_sums`: Vieta's fifth-degree identity expressing
  $\prod_{k=0}^4 (x_0 - x_k)$ in terms of Newton power sums.

## Source correspondence

Supports Section 2 (`\eqref{Mod-eq-CH}`, lines 243–250) of Dazhao Tang, *A conjecture of Baruah
and Begum on the smallest parts function of restricted overpartitions*, `arXiv:2201.01642v1`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open PowerSeries

section ModularEquationPolynomials

lemma cancel_X_pow {R : Type*} [CommSemiring R] (k : ℕ) {f g : R⟦X⟧}
    (h : (X : R⟦X⟧) ^ k * f = (X : R⟦X⟧) ^ k * g) : f = g := by
  ext d
  have hd := congrArg (coeff (d + k)) h
  rw [mul_comm ((X : R⟦X⟧) ^ k) f, mul_comm ((X : R⟦X⟧) ^ k) g,
    coeff_mul_X_pow, coeff_mul_X_pow] at hd
  exact hd

lemma expand_five_expand_two {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 5 (NeZero.ne 5) (expand 2 (NeZero.ne 2) f) = expand 10 (NeZero.ne 10) f := by
  ext d; by_cases h5d : 5 ∣ d
  · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
    by_cases h2q : 2 ∣ q
    · obtain ⟨r, rfl⟩ := h2q
      rw [show 5 * (2 * r) = 10 * r by ring, coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2q,
        coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h2q ⟨r, by omega⟩]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
      coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h5d ⟨2 * r, by omega⟩]

lemma expand_two_expand_five {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 2 (NeZero.ne 2) (expand 5 (NeZero.ne 5) f) = expand 10 (NeZero.ne 10) f := by
  ext d; by_cases h2d : 2 ∣ d
  · obtain ⟨q, rfl⟩ := h2d; rw [coeff_expand_mul]
    by_cases h5q : 5 ∣ q
    · obtain ⟨r, rfl⟩ := h5q
      rw [show 2 * (5 * r) = 10 * r by ring, coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
        coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2d,
      coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ fun ⟨r, hr⟩ ↦ h2d ⟨5 * r, by omega⟩]

lemma expand_two_expand_twentyFive {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 2 (NeZero.ne 2) (expand 25 (NeZero.ne 25) f) = expand 50 (NeZero.ne 50) f := by
  ext d; by_cases h2d : 2 ∣ d
  · obtain ⟨q, rfl⟩ := h2d; rw [coeff_expand_mul]
    by_cases h25q : 25 ∣ q
    · obtain ⟨r, rfl⟩ := h25q
      rw [show 2 * (25 * r) = 50 * r by ring, coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ h25q,
        coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h25q ⟨r, by omega⟩]
  · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2d,
      coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h2d ⟨25 * r, by omega⟩]

lemma expand_five_expand_five {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 5 (NeZero.ne 5) (expand 5 (NeZero.ne 5) f) = expand 25 (NeZero.ne 25) f := by
  ext d; by_cases h5d : 5 ∣ d
  · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
    by_cases h5q : 5 ∣ q
    · obtain ⟨r, rfl⟩ := h5q
      rw [show 5 * (5 * r) = 25 * r by ring, coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
        coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
      coeff_expand_of_not_dvd 25 (NeZero.ne 25) _ fun ⟨r, hr⟩ ↦ h5d ⟨5 * r, by omega⟩]

lemma expand_five_expand_ten {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 5 (NeZero.ne 5) (expand 10 (NeZero.ne 10) f) = expand 50 (NeZero.ne 50) f := by
  ext d; by_cases h5d : 5 ∣ d
  · obtain ⟨q, rfl⟩ := h5d; rw [coeff_expand_mul]
    by_cases h10q : 10 ∣ q
    · obtain ⟨r, rfl⟩ := h10q
      rw [show 5 * (10 * r) = 50 * r by ring, coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ h10q,
        coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h10q ⟨r, by omega⟩]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d,
      coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h5d ⟨10 * r, by omega⟩]

lemma expand_ten_expand_five {R : Type*} [CommRing R] (f : R⟦X⟧) :
    expand 10 (NeZero.ne 10) (expand 5 (NeZero.ne 5) f) = expand 50 (NeZero.ne 50) f := by
  ext d; by_cases h10d : 10 ∣ d
  · obtain ⟨q, rfl⟩ := h10d; rw [coeff_expand_mul]
    by_cases h5q : 5 ∣ q
    · obtain ⟨r, rfl⟩ := h5q
      rw [show 10 * (5 * r) = 50 * r by ring, coeff_expand_mul, coeff_expand_mul]
    · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5q,
        coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h5q ⟨r, by omega⟩]
  · rw [coeff_expand_of_not_dvd 10 (NeZero.ne 10) _ h10d,
      coeff_expand_of_not_dvd 50 (NeZero.ne 50) _ fun ⟨r, hr⟩ ↦ h10d ⟨5 * r, by omega⟩]

lemma expand_ringInverse_of_isUnit {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    {u : R⟦X⟧} (hu : IsUnit u) :
    expand m hm (Ring.inverse u) = Ring.inverse (expand m hm u) := by
  have hum : IsUnit (expand m hm u) := (expand m hm).isUnit_map hu
  refine hum.mul_left_cancel ?_
  have h1 := congrArg (expand m hm) (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h1; rwa [Ring.mul_inverse_cancel _ hum]

lemma rescale_invariant_of_five_dvd {K : Type*} [Field K] {ζ : K} (hζ5 : ζ ^ 5 = 1)
    (k : ℕ) (f : K⟦X⟧) :
    rescale (ζ ^ k) (expand 5 (NeZero.ne 5) f) = expand 5 (NeZero.ne 5) f := by
  ext d; rw [coeff_rescale]
  by_cases h5d : 5 ∣ d
  · obtain ⟨q, rfl⟩ := h5d
    have hpow : (ζ ^ k) ^ (5 * q) = 1 := by
      rw [← pow_mul, show k * (5 * q) = 5 * (k * q) by ring, pow_mul, hζ5, one_pow]
    rw [hpow, one_mul]
  · rw [coeff_expand_of_not_dvd 5 (NeZero.ne 5) _ h5d, mul_zero]

lemma prod_rescale_primitive_fifth_expand_two_pentagonalSeries
    {K : Type*} [Field K] {ζ : K} (h5 : ζ ^ 5 = 1)
    (hprim : ∀ m : ℕ, ¬ 5 ∣ m → ζ ^ (4 * m) + ζ ^ (3 * m) + ζ ^ (2 * m) + ζ ^ m + 1 = 0) :
    (∏ k ∈ Finset.range 5, rescale (ζ ^ k) (expand 2 (NeZero.ne 2) (pentagonalSeries K))) *
        expand 50 (NeZero.ne 50) (pentagonalSeries K) =
      expand 10 (NeZero.ne 10) (pentagonalSeries K) ^ 6 := by
  have hζ2_5 : (ζ ^ 2) ^ 5 = 1 := by rw [← pow_mul, mul_comm 2 5, pow_mul, h5, one_pow]
  have hprim2 : ∀ m : ℕ, ¬ 5 ∣ m →
      (ζ ^ 2) ^ (4 * m) + (ζ ^ 2) ^ (3 * m) + (ζ ^ 2) ^ (2 * m) + (ζ ^ 2) ^ m + 1 = 0 := by
    intro m hm
    have h2m : ¬ 5 ∣ 2 * m := fun ⟨r, hr⟩ ↦ hm ⟨r, by omega⟩
    have h := hprim (2 * m) h2m
    simp only [← pow_mul, show 2 * (4 * m) = 4 * (2 * m) by ring,
      show 2 * (3 * m) = 3 * (2 * m) by ring] at h ⊢
    exact h
  have hbase := congrArg (expand 2 (NeZero.ne 2))
    (prod_rescale_primitive_fifth_pentagonalSeries hζ2_5 hprim2)
  rw [map_mul, map_prod, map_pow, expand_two_expand_twentyFive, expand_two_expand_five] at hbase
  have hterm : ∀ k ∈ Finset.range 5,
      expand 2 (NeZero.ne 2) (rescale ((ζ ^ 2) ^ k) (pentagonalSeries K)) =
        rescale (ζ ^ k) (expand 2 (NeZero.ne 2) (pentagonalSeries K)) := by
    intro k _; ext d; rw [coeff_rescale]
    by_cases h2d : 2 ∣ d
    · obtain ⟨q, rfl⟩ := h2d
      rw [coeff_expand_mul, coeff_rescale, coeff_expand_mul]; ring
    · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2d,
        coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ h2d, mul_zero]
  rw [Finset.prod_congr rfl hterm] at hbase
  exact hbase

private lemma chern_hirschhorn_vieta {R : Type*} [CommRing R] (x0 x1 x2 x3 x4 : R) :
    let s1 := x0 + x1 + x2 + x3 + x4
    let s2 := x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2
    let s3 := x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3
    let s4 := x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4
    let e5 := x0 * x1 * x2 * x3 * x4
    24 * x0 ^ 5 - 24 * s1 * x0 ^ 4 + 12 * (s1 ^ 2 - s2) * x0 ^ 3 -
      4 * (s1 ^ 3 - 3 * s1 * s2 + 2 * s3) * x0 ^ 2 +
      (s1 ^ 4 - 6 * s1 ^ 2 * s2 + 8 * s1 * s3 + 3 * s2 ^ 2 - 6 * s4) * x0 -
      24 * e5 = 24 * ((x0 - x0) * (x0 - x1) * (x0 - x2) * (x0 - x3) * (x0 - x4)) := by
  dsimp only; ring

/-- Homogeneous degree-5 expression `∑_{k=1}^5 c_k Nxi^k Dxi^{5-k}` in `BivExpr`. -/
private def chPeExpr (c1 c2 c3 c4 c5 : ℤ) : BivExpr :=
  .mul (.poly2 pNxi) (.evalHom [c1, c2, c3, c4, c5] (.poly2 pNxi) (.poly2 pDxi))

private def chPe1Expr : BivExpr := chPeExpr 205 4300 34000 120000 160000
private def chPe2Expr : BivExpr := chPeExpr 215 4475 35000 122000 160000
private def chPe3Expr : BivExpr := chPeExpr 85 1750 13525 46500 60000
private def chPe4Expr : BivExpr := chPeExpr 15 305 2325 7875 10000

private def chP1Expr : BivExpr := chPe1Expr

private def chP2Expr : BivExpr :=
  .add (.pow chPe1Expr 2) (.mul (.const 2) (.mul chPe2Expr (.pow (.poly2 pDxi) 5)))

private def chP3Expr : BivExpr :=
  .add
    (.add (.pow chPe1Expr 3)
      (.mul (.const 3) (.mul chPe1Expr (.mul chPe2Expr (.pow (.poly2 pDxi) 5)))))
    (.mul (.const 3) (.mul chPe3Expr (.pow (.poly2 pDxi) 10)))

private def chP4Expr : BivExpr :=
  .add
    (.add
      (.add
        (.add (.pow chPe1Expr 4)
          (.mul (.const 4) (.mul (.pow chPe1Expr 2)
            (.mul chPe2Expr (.pow (.poly2 pDxi) 5)))))
        (.mul (.const 4) (.mul chPe1Expr (.mul chPe3Expr (.pow (.poly2 pDxi) 10)))))
      (.mul (.const 2) (.mul (.pow chPe2Expr 2) (.pow (.poly2 pDxi) 10))))
    (.mul (.const 4) (.mul chPe4Expr (.pow (.poly2 pDxi) 15)))

private lemma eval_chPeExpr_of_rel {R : Type*} [CommRing R] (c1 c2 c3 c4 c5 : ℤ)
    {u v y : R} (hy : Poly2.eval pDxi u v * y = Poly2.eval pNxi u v) :
    (chPeExpr c1 c2 c3 c4 c5).eval u v =
      ((c1 : R) * y + (c2 : R) * y ^ 2 + (c3 : R) * y ^ 3 + (c4 : R) * y ^ 4 +
        (c5 : R) * y ^ 5) * Poly2.eval pDxi u v ^ 5 := by
  dsimp only [chPeExpr]
  simp only [BivExpr.eval_mul, BivExpr.eval_poly2, BivExpr.eval_evalHom,
    evalHomRing_cons, evalHomRing_nil, List.length_cons, List.length_nil]
  rw [← hy]
  ring

private def lhsExpr1 : BivExpr :=
  .mul (.const 5) (.mul (.poly2 pN14) (.mul (.poly2 pNxi)
    (.mul (.pow (.poly2 pDxi) 3)
      (.dissect 1 0 (.pow (.lit q1Poly1) 3) (.lit p2Poly1)))))

private def rhsExpr1 : BivExpr :=
  .mul chP1Expr (.mul (.poly2 pNX) (.mul (.pow .varU 7) (.mul (.pow .varV 3)
    (.mul (.poly2 pVP) (.pow (.poly2 pNA1) 2)))))

private def lhsExpr2 : BivExpr :=
  .mul (.const 5) (.mul (.poly2 pNxi) (.mul (.poly2 pN15)
    (.mul (.pow (.poly2 pDxi) 8)
      (.dissect 2 0 (.pow (.lit q1Poly1) 6) (.pow (.lit p2Poly1) 2)))))

private def rhsExpr2 : BivExpr :=
  .mul chP2Expr (.mul (.poly2 pNX) (.mul (.pow .varU 10) (.mul (.pow .varV 4)
    (.mul (.poly2 pVP) (.pow (.poly2 pNA1) 5)))))

private def lhsExpr3 : BivExpr :=
  .mul (.const 5) (.mul (.pow (.poly2 pN15) 3)
    (.mul (.pow (.poly2 pDxi) 12)
      (.dissect 3 0 (.pow (.lit q1Poly1) 9) (.pow (.lit p2Poly1) 3))))

private def rhsExpr3 : BivExpr :=
  .mul chP3Expr (.mul (.pow .varU 15) (.mul (.pow .varV 6)
    (.mul (.pow (.poly2 pNA1) 7) (.poly2 pNA2))))

private def lhsExpr4 : BivExpr :=
  .mul (.const 5) (.mul (.pow (.poly2 pNxi) 2) (.mul (.pow (.poly2 pN15) 2)
    (.mul (.pow (.poly2 pDxi) 16)
      (.dissect 4 0 (.pow (.lit q1Poly1) 12) (.pow (.lit p2Poly1) 4)))))

private def rhsExpr4 : BivExpr :=
  .mul chP4Expr (.mul (.pow (.poly2 pNX) 2) (.mul (.pow .varU 19) (.mul (.pow .varV 6)
    (.mul (.poly2 pVP) (.pow (.poly2 pNA1) 10)))))

private lemma chPoly1_cert : kroneckerCheck lhsExpr1 rhsExpr1 = true := by decide
private lemma chPoly2_cert : kroneckerCheck lhsExpr2 rhsExpr2 = true := by decide
private lemma chPoly3_cert : kroneckerCheck lhsExpr3 rhsExpr3 = true := by decide
private lemma chPoly4_cert : kroneckerCheck lhsExpr4 rhsExpr4 = true := by decide

/-- Polynomial identity for the $m = 1$ Newton power sum of $\xi$. -/
lemma poly2_id_m1 {R : Type*} [CommRing R] {u v y : R}
    (hy : Poly2.eval pDxi u v * y = Poly2.eval pNxi u v) :
    let c1 := 205 * y + 4300 * y ^ 2 + 34000 * y ^ 3 + 120000 * y ^ 4 + 160000 * y ^ 5
    5 * Poly2.eval pN14 u v * Poly2.eval pNxi u v * Poly2.eval pDxi u v ^ 3 *
        Poly2.eval (dissectPoly2 1 0 (q1Poly1.pow 3) p2Poly1) u v =
      (c1 * Poly2.eval pDxi u v ^ 5) * Poly2.eval pNX u v * u ^ 7 * v ^ 3 *
        Poly2.eval pVP u v * Poly2.eval pNA1 u v ^ 2 := by
  dsimp only
  have h := BivExpr.eval_eq_of_kroneckerCheck chPoly1_cert u v
  dsimp only [lhsExpr1, rhsExpr1, chP1Expr, chPe1Expr] at h
  simp only [BivExpr.eval_mul, BivExpr.eval_const, BivExpr.eval_poly2, BivExpr.eval_pow,
    BivExpr.eval_varU, BivExpr.eval_varV, BivExpr.eval_dissect,
    UniExpr.toPoly1_pow, UniExpr.toPoly1_lit, Int.cast_ofNat] at h
  rw [eval_chPeExpr_of_rel 205 4300 34000 120000 160000 hy] at h
  push_cast at h
  linear_combination h

/-- Polynomial identity for the $m = 2$ Newton power sum of $\xi$. -/
lemma poly2_id_m2 {R : Type*} [CommRing R] {u v y : R}
    (hy : Poly2.eval pDxi u v * y = Poly2.eval pNxi u v) :
    let c1 := 205 * y + 4300 * y ^ 2 + 34000 * y ^ 3 + 120000 * y ^ 4 + 160000 * y ^ 5
    let c2 := 215 * y + 4475 * y ^ 2 + 35000 * y ^ 3 + 122000 * y ^ 4 + 160000 * y ^ 5
    5 * Poly2.eval pNxi u v * Poly2.eval pN15 u v * Poly2.eval pDxi u v ^ 8 *
        Poly2.eval (dissectPoly2 2 0 (q1Poly1.pow 6) (p2Poly1.pow 2)) u v =
      ((c1 ^ 2 + 2 * c2) * Poly2.eval pDxi u v ^ 10) * Poly2.eval pNX u v *
        u ^ 10 * v ^ 4 * Poly2.eval pVP u v * Poly2.eval pNA1 u v ^ 5 := by
  dsimp only
  have h := BivExpr.eval_eq_of_kroneckerCheck chPoly2_cert u v
  dsimp only [lhsExpr2, rhsExpr2, chP2Expr, chPe1Expr, chPe2Expr] at h
  simp only [BivExpr.eval_add, BivExpr.eval_mul, BivExpr.eval_const, BivExpr.eval_poly2,
    BivExpr.eval_pow, BivExpr.eval_varU, BivExpr.eval_varV, BivExpr.eval_dissect,
    UniExpr.toPoly1_pow, UniExpr.toPoly1_lit, Int.cast_ofNat] at h
  rw [eval_chPeExpr_of_rel 205 4300 34000 120000 160000 hy,
    eval_chPeExpr_of_rel 215 4475 35000 122000 160000 hy] at h
  push_cast at h
  linear_combination h

/-- Polynomial identity for the $m = 3$ Newton power sum of $\xi$. -/
lemma poly2_id_m3 {R : Type*} [CommRing R] {u v y : R}
    (hy : Poly2.eval pDxi u v * y = Poly2.eval pNxi u v) :
    let c1 := 205 * y + 4300 * y ^ 2 + 34000 * y ^ 3 + 120000 * y ^ 4 + 160000 * y ^ 5
    let c2 := 215 * y + 4475 * y ^ 2 + 35000 * y ^ 3 + 122000 * y ^ 4 + 160000 * y ^ 5
    let c3 := 85 * y + 1750 * y ^ 2 + 13525 * y ^ 3 + 46500 * y ^ 4 + 60000 * y ^ 5
    5 * Poly2.eval pN15 u v ^ 3 * Poly2.eval pDxi u v ^ 12 *
        Poly2.eval (dissectPoly2 3 0 (q1Poly1.pow 9) (p2Poly1.pow 3)) u v =
      ((c1 ^ 3 + 3 * c1 * c2 + 3 * c3) * Poly2.eval pDxi u v ^ 15) *
        u ^ 15 * v ^ 6 * Poly2.eval pNA1 u v ^ 7 * Poly2.eval pNA2 u v := by
  dsimp only
  have h := BivExpr.eval_eq_of_kroneckerCheck chPoly3_cert u v
  dsimp only [lhsExpr3, rhsExpr3, chP3Expr, chPe1Expr, chPe2Expr, chPe3Expr] at h
  simp only [BivExpr.eval_add, BivExpr.eval_mul, BivExpr.eval_const, BivExpr.eval_poly2,
    BivExpr.eval_pow, BivExpr.eval_varU, BivExpr.eval_varV, BivExpr.eval_dissect,
    UniExpr.toPoly1_pow, UniExpr.toPoly1_lit, Int.cast_ofNat] at h
  rw [eval_chPeExpr_of_rel 205 4300 34000 120000 160000 hy,
    eval_chPeExpr_of_rel 215 4475 35000 122000 160000 hy,
    eval_chPeExpr_of_rel 85 1750 13525 46500 60000 hy] at h
  push_cast at h
  linear_combination h

/-- Polynomial identity for the $m = 4$ Newton power sum of $\xi$. -/
lemma poly2_id_m4 {R : Type*} [CommRing R] {u v y : R}
    (hy : Poly2.eval pDxi u v * y = Poly2.eval pNxi u v) :
    let c1 := 205 * y + 4300 * y ^ 2 + 34000 * y ^ 3 + 120000 * y ^ 4 + 160000 * y ^ 5
    let c2 := 215 * y + 4475 * y ^ 2 + 35000 * y ^ 3 + 122000 * y ^ 4 + 160000 * y ^ 5
    let c3 := 85 * y + 1750 * y ^ 2 + 13525 * y ^ 3 + 46500 * y ^ 4 + 60000 * y ^ 5
    let c4 := 15 * y + 305 * y ^ 2 + 2325 * y ^ 3 + 7875 * y ^ 4 + 10000 * y ^ 5
    5 * Poly2.eval pNxi u v ^ 2 * Poly2.eval pN15 u v ^ 2 * Poly2.eval pDxi u v ^ 16 *
        Poly2.eval (dissectPoly2 4 0 (q1Poly1.pow 12) (p2Poly1.pow 4)) u v =
      ((c1 ^ 4 + 4 * c1 ^ 2 * c2 + 4 * c1 * c3 + 2 * c2 ^ 2 + 4 * c4) *
          Poly2.eval pDxi u v ^ 20) * Poly2.eval pNX u v ^ 2 * u ^ 19 * v ^ 6 *
        Poly2.eval pVP u v * Poly2.eval pNA1 u v ^ 10 := by
  dsimp only
  have h := BivExpr.eval_eq_of_kroneckerCheck chPoly4_cert u v
  dsimp only [lhsExpr4, rhsExpr4, chP4Expr, chPe1Expr, chPe2Expr, chPe3Expr, chPe4Expr] at h
  simp only [BivExpr.eval_add, BivExpr.eval_mul, BivExpr.eval_const, BivExpr.eval_poly2,
    BivExpr.eval_pow, BivExpr.eval_varU, BivExpr.eval_varV, BivExpr.eval_dissect,
    UniExpr.toPoly1_pow, UniExpr.toPoly1_lit, Int.cast_ofNat] at h
  rw [eval_chPeExpr_of_rel 205 4300 34000 120000 160000 hy,
    eval_chPeExpr_of_rel 215 4475 35000 122000 160000 hy,
    eval_chPeExpr_of_rel 85 1750 13525 46500 60000 hy,
    eval_chPeExpr_of_rel 15 305 2325 7875 10000 hy] at h
  push_cast at h
  linear_combination h

lemma vieta_fifth_from_power_sums {R : Type*} [CommRing R]
    (x0 x1 x2 x3 x4 c1 c2 c3 c4 c5 : R)
    (hs1 : x0 + x1 + x2 + x3 + x4 = c1)
    (hs2 : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2 = c1 ^ 2 + 2 * c2)
    (hs3 : x0 ^ 3 + x1 ^ 3 + x2 ^ 3 + x3 ^ 3 + x4 ^ 3 = c1 ^ 3 + 3 * c1 * c2 + 3 * c3)
    (hs4 : x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4 + x4 ^ 4 =
      c1 ^ 4 + 4 * c1 ^ 2 * c2 + 4 * c1 * c3 + 2 * c2 ^ 2 + 4 * c4)
    (he5 : x0 * x1 * x2 * x3 * x4 = c5) :
    (24 : R) * (x0 ^ 5 - c1 * x0 ^ 4 - c2 * x0 ^ 3 - c3 * x0 ^ 2 - c4 * x0 - c5) = 0 := by
  have hv := chern_hirschhorn_vieta x0 x1 x2 x3 x4
  dsimp only at hv
  rw [hs1, hs2, hs3, hs4, he5, sub_self, zero_mul, zero_mul, zero_mul, zero_mul, mul_zero] at hv
  linear_combination hv

end ModularEquationPolynomials

end Papers.arxiv_2201_01642
