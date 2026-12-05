module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "Classical
   continued fractions for some multivariate polynomials generalizing the Genocchi and median
   Genocchi numbers", arXiv:2212.07232, https://arxiv.org/abs/2212.07232, DOI:
   https://doi.org/10.1016/j.aam.2024.102756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Basic
public import Papers.arxiv_2212_07232.ContinuedFractions
public import Papers.arxiv_2212_07232.AppendixJFractionDP

/-!
# J-Fraction Analysis of `P_n(x, y, λ)` (§4 Opening & Appendix A)

Formalizes §4 opening + Footnote 7 (`L4136--4177`) and Appendix A (`L12061--12140`,
`L12191--12232`) of Deb and Sokal (`arXiv:2212.07232v1`): initial coefficients through `n = 5`,
non-polynomiality of J- and T-fractions over `R[x, y, λ]`, Footnote 7
`existsUnique_tFraction_delta`, the 8-row specialization table and sharp real divisibility `iff`s
(with counterexample on `x + y = -1/2, x y = -1`), and `λ = -1`, `x = 0`, `y = 0` specializations.
-/

namespace Papers.arxiv_2212_07232

open Equiv PowerSeries

public section

private theorem ite_t {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
private theorem ite_f {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-! ### Initial J-fraction coefficient match, non-polynomiality, and T-fraction Footnote 7 -/

section JFractionMatch

private theorem jFrac_shift_mul {R : Type*} [CommRing R] (β γ : ℕ → R) :
    jFraction β γ - C (γ 0) * (X * jFraction β γ) - C (β 1) * (X ^ 2 *
      (jFraction (fun k ↦ β (k + 1)) (fun k ↦ γ (k + 1)) * jFraction β γ)) = 1 := by
  have h := mul_jFraction_eq_one β γ; linear_combination h

/-- Order-1 coefficient of any J-fraction: `coeff 1 (jFraction β γ) = γ 0`. -/
theorem coeff_one_jFraction {R : Type*} [CommRing R] (β γ : ℕ → R) :
    coeff 1 (jFraction β γ) = γ 0 := by
  have h := congrArg (coeff 1) (jFrac_shift_mul β γ)
  rw [map_sub, map_sub, coeff_one, ite_f one_ne_zero, coeff_C_mul, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_jFraction, coeff_C_mul,
    sq, mul_assoc, coeff_succ_X_mul] at h
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul, mul_zero] at h
  linear_combination h

/-- Order `n + 2` recurrence for J-fraction coefficients. -/
theorem coeff_add_two_jFraction {R : Type*} [CommRing R] (β γ : ℕ → R) (n : ℕ) :
    coeff (n + 2) (jFraction β γ) = γ 0 * coeff (n + 1) (jFraction β γ) +
      β 1 * ∑ k ∈ Finset.range (n + 1),
        coeff k (jFraction (fun j ↦ β (j + 1)) (fun j ↦ γ (j + 1))) *
          coeff (n - k) (jFraction β γ) := by
  have h := congrArg (coeff (n + 2)) (jFrac_shift_mul β γ)
  rw [map_sub, map_sub, coeff_one, ite_f (Nat.succ_ne_zero _), coeff_C_mul, coeff_succ_X_mul,
    coeff_C_mul, sq, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  linear_combination h

private theorem coeff_two_jFraction {R : Type*} [CommRing R] (β γ : ℕ → R) :
    coeff 2 (jFraction β γ) = γ 0 ^ 2 + β 1 := by
  rw [coeff_add_two_jFraction, coeff_one_jFraction]; simp [coeff_zero_eq_constantCoeff_apply]; ring
private theorem coeff_three_jFraction {R : Type*} [CommRing R] (β γ : ℕ → R) :
    coeff 3 (jFraction β γ) = γ 0 ^ 3 + 2 * γ 0 * β 1 + β 1 * γ 1 := by
  rw [coeff_add_two_jFraction, coeff_two_jFraction, Finset.sum_range_succ, Finset.sum_range_one]
  simp [coeff_zero_eq_constantCoeff_apply, coeff_one_jFraction]; ring

/-- Explicit J-fraction coefficients at orders `0 ≤ n ≤ 5`. -/
theorem coeff_jFraction_le_five {R : Type*} [CommRing R] (β γ : ℕ → R) :
    coeff 0 (jFraction β γ) = 1 ∧ coeff 1 (jFraction β γ) = γ 0 ∧
    coeff 2 (jFraction β γ) = γ 0 ^ 2 + β 1 ∧
    coeff 3 (jFraction β γ) = γ 0 ^ 3 + 2 * γ 0 * β 1 + β 1 * γ 1 ∧
    coeff 4 (jFraction β γ) = γ 0 ^ 4 + 3 * γ 0 ^ 2 * β 1 + 2 * γ 0 * β 1 * γ 1 +
      β 1 ^ 2 + β 1 * γ 1 ^ 2 + β 1 * β 2 ∧
    coeff 5 (jFraction β γ) = γ 0 ^ 5 + 4 * γ 0 ^ 3 * β 1 + 3 * γ 0 ^ 2 * β 1 * γ 1 +
      3 * γ 0 * β 1 ^ 2 + 2 * γ 0 * β 1 * γ 1 ^ 2 + 2 * γ 0 * β 1 * β 2 +
      2 * β 1 ^ 2 * γ 1 + β 1 * γ 1 ^ 3 + 2 * β 1 * γ 1 * β 2 + β 1 * β 2 * γ 2 := by
  have hc4 : coeff 4 (jFraction β γ) = γ 0 ^ 4 + 3 * γ 0 ^ 2 * β 1 + 2 * γ 0 * β 1 * γ 1 +
      β 1 ^ 2 + β 1 * γ 1 ^ 2 + β 1 * β 2 := by
    rw [coeff_add_two_jFraction, coeff_three_jFraction, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff_apply, coeff_one_jFraction, coeff_two_jFraction]; ring
  have hc5 : coeff 5 (jFraction β γ) = γ 0 ^ 5 + 4 * γ 0 ^ 3 * β 1 + 3 * γ 0 ^ 2 * β 1 * γ 1 +
      3 * γ 0 * β 1 ^ 2 + 2 * γ 0 * β 1 * γ 1 ^ 2 + 2 * γ 0 * β 1 * β 2 + 2 * β 1 ^ 2 * γ 1 +
      β 1 * γ 1 ^ 3 + 2 * β 1 * γ 1 * β 2 + β 1 * β 2 * γ 2 := by
    rw [coeff_add_two_jFraction, hc4, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp [coeff_zero_eq_constantCoeff_apply, coeff_one_jFraction, coeff_two_jFraction,
      coeff_three_jFraction]; ring
  exact ⟨by simp, coeff_one_jFraction β γ, coeff_two_jFraction β γ,
    coeff_three_jFraction β γ, hc4, hc5⟩

/-- Initial J-fraction match through `n = 5` (Appendix A, L12075--12111). -/
theorem xylamPoly_jFraction_coeff_match {R : Type*} [CommRing R] (x y lam : R) (β γ : ℕ → R)
    (hγ0 : γ 0 = xylamGamma0 x y lam) (hβ1 : β 1 = xylamBeta1 x y lam)
    (hγ1 : γ 1 = xylamGamma1 x y lam) (hβ2 : β 2 = xylamDenD x y lam)
    (hγ2 : xylamDenD x y lam * γ 2 = xylamNumN x y lam) :
    ∀ n ≤ 5, coeff n (jFraction β γ) = xylamPoly x y lam n := by
  have hc := coeff_jFraction_le_five β γ; intro n hn
  rcases n with _ | _ | _ | _ | _ | _ | _ <;>
    [rw [hc.1, xylamPoly_zero]; rw [hc.2.1, hγ0, xylamPoly_one];
      rw [hc.2.2.1, hγ0, hβ1, xylamPoly_two]; rw [hc.2.2.2.1, hγ0, hβ1, hγ1, xylamPoly_three];
      rw [hc.2.2.2.2.1, hγ0, hβ1, hγ1, hβ2, xylamPoly_four];
      (rw [hc.2.2.2.2.2, hγ0, hβ1, hγ1, hβ2, xylamPoly_five]
       linear_combination xylamBeta1 x y lam * hγ2); omega]

/-- Uniqueness of the initial J-fraction parameters through `γ_2` over a domain. -/
theorem xylamPoly_jFraction_unique_coeffs {R : Type*} [CommRing R] [IsDomain R]
    (x y lam : R) (β γ : ℕ → R) (h : ∀ n ≤ 5, coeff n (jFraction β γ) = xylamPoly x y lam n) :
    γ 0 = xylamGamma0 x y lam ∧ β 1 = xylamBeta1 x y lam ∧
      (xylamBeta1 x y lam ≠ 0 → γ 1 = xylamGamma1 x y lam ∧ β 2 = xylamDenD x y lam ∧
        xylamDenD x y lam * γ 2 = xylamNumN x y lam) := by
  have hc := coeff_jFraction_le_five β γ
  have h1 := (hc.2.1.symm.trans (h 1 (by omega))).trans (xylamPoly_one x y lam)
  have h2 := (hc.2.2.1.symm.trans (h 2 (by omega))).trans (xylamPoly_two x y lam)
  have hb1 : β 1 = xylamBeta1 x y lam := by linear_combination h2 - (γ 0 + xylamGamma0 x y lam) * h1
  refine ⟨h1, hb1, fun hnz ↦ ?_⟩
  have h3 := (hc.2.2.2.1.symm.trans (h 3 (by omega))).trans (xylamPoly_three x y lam)
  have hγ1 : γ 1 = xylamGamma1 x y lam := mul_left_cancel₀ hnz
    (show xylamBeta1 x y lam * γ 1 = xylamBeta1 x y lam * xylamGamma1 x y lam by
      rw [h1, hb1] at h3; linear_combination h3)
  have h4 := (hc.2.2.2.2.1.symm.trans (h 4 (by omega))).trans (xylamPoly_four x y lam)
  have hβ2 : β 2 = xylamDenD x y lam := mul_left_cancel₀ hnz
    (show xylamBeta1 x y lam * β 2 = xylamBeta1 x y lam * xylamDenD x y lam by
      rw [h1, hb1, hγ1] at h4; linear_combination h4)
  have h5 := (hc.2.2.2.2.2.symm.trans (h 5 (by omega))).trans (xylamPoly_five x y lam)
  exact ⟨hγ1, hβ2, mul_left_cancel₀ hnz
    (show xylamBeta1 x y lam * (xylamDenD x y lam * γ 2) =
        xylamBeta1 x y lam * xylamNumN x y lam by
      rw [h1, hb1, hγ1, hβ2] at h5; linear_combination h5)⟩

/-- Section 4 opening (`L4149--4150`): `P_n(x, y, λ)` has no J-fraction with polynomial
coefficients in `R[x, y, λ]` over any characteristic-zero integral domain `R`. -/
theorem not_exists_mvPolynomial_jFraction_xylamPoly {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] : ¬ ∃ β γ : ℕ → MvPolynomial (Fin 3) R,
      PowerSeries.mk (xylamPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) =
        jFraction β γ := by
  rintro ⟨β, γ, h⟩
  let φ : MvPolynomial (Fin 3) R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C ![(Polynomial.X : Polynomial R),
      (Polynomial.C 2 : Polynomial R), (Polynomial.C 2 : Polynomial R)]
  have hφX : ∀ i : Fin 3, φ (MvPolynomial.X i) =
      ![(Polynomial.X : Polynomial R), Polynomial.C 2, Polynomial.C 2] i :=
    MvPolynomial.eval₂Hom_X' _ _
  have hm : ∀ n ≤ 5, coeff n (jFraction (φ ∘ β) (φ ∘ γ)) =
      xylamPoly (Polynomial.X : Polynomial R) (Polynomial.C 2 : Polynomial R)
        (Polynomial.C 2 : Polynomial R) n := fun n _ ↦ by
    have hc := congrArg (coeff n ∘ PowerSeries.map φ) h
    simp only [Function.comp_apply, map_jFraction, coeff_map, coeff_mk, xylamPoly_def,
      map_sum, map_mul, map_pow] at hc
    rw [← hc, xylamPoly_def]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [hφX, Fin.isValue, Matrix.cons_val_zero]
  have hβ1_ne : xylamBeta1 (Polynomial.X : Polynomial R) (Polynomial.C 2) (Polynomial.C 2) ≠ 0 := by
    intro h0; have hc := congrArg (Polynomial.eval 1) h0
    simp only [xylamBeta1_def, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_zero] at hc
    exact Nat.cast_ne_zero.mpr (by decide) (show (48 : R) = 0 by linear_combination hc)
  obtain ⟨-, -, hdvd⟩ := (xylamPoly_jFraction_unique_coeffs _ _ _ _ _ hm).2.2 hβ1_ne
  let Dx := xylamDenD (Polynomial.X : Polynomial R) (Polynomial.C 2) (Polynomial.C 2)
  let Nx := xylamNumN (Polynomial.X : Polynomial R) (Polynomial.C 2) (Polynomial.C 2)
  have hrem : Polynomial.C (20736 : R) * Polynomial.X + Polynomial.C 15444 =
      Dx * (Polynomial.C 1254 * Polynomial.X + Polynomial.C 3303) - 121 * Nx := by
    dsimp only [Dx, Nx]; simp only [xylamDenD_def, xylamNumN_def, map_ofNat]; ring
  have hdvd_lin : Dx ∣ Polynomial.C (20736 : R) * Polynomial.X + Polynomial.C 15444 := by
    rw [hrem]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right ⟨φ (γ 2), hdvd.symm⟩ _)
  have hlin_ne : (Polynomial.C (20736 : R) * Polynomial.X + Polynomial.C 15444) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (Polynomial.eval 0) h0
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero] at hc
    exact Nat.cast_ne_zero.mpr (by decide) (show (15444 : R) = 0 by linear_combination hc)
  have hdx_eq : Dx = Polynomial.C 22 * Polynomial.X ^ 2 + Polynomial.C 92 * Polynomial.X +
      Polynomial.C 66 := by dsimp [Dx]; simp only [xylamDenD_def, map_ofNat]; ring
  have hdeg_dx : 2 ≤ Dx.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hdx_eq]; simp)
  have hdeg_lin : (Polynomial.C (20736 : R) * Polynomial.X + Polynomial.C 15444).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
  have hle := Polynomial.natDegree_le_of_dvd hdvd_lin hlin_ne; omega

/-- Specialization over `ℤ[x, y, λ]`. -/
theorem not_exists_mvPolynomial_jFraction_xylamPoly_int :
    ¬ ∃ β γ : ℕ → MvPolynomial (Fin 3) ℤ,
      PowerSeries.mk (xylamPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) =
        jFraction β γ := not_exists_mvPolynomial_jFraction_xylamPoly

/-- Specialization over `ℚ[x, y, λ]`. -/
theorem not_exists_mvPolynomial_jFraction_xylamPoly_rat :
    ¬ ∃ β γ : ℕ → MvPolynomial (Fin 3) ℚ,
      PowerSeries.mk (xylamPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) =
        jFraction β γ := not_exists_mvPolynomial_jFraction_xylamPoly

/-- Section 4 opening (`L4153--4156`): by Proposition 2.1 (`tFraction_even_contraction`),
`P_n(x, y, λ)` has no T-fraction with polynomial coefficients and `δ_{2k} = 0` (`k ≥ 1`). -/
theorem not_exists_mvPolynomial_even_zero_tFraction_xylamPoly {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] : ¬ ∃ α δ : ℕ → MvPolynomial (Fin 3) R, (∀ k, δ (2 * (k + 1)) = 0) ∧
      PowerSeries.mk (xylamPoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)) =
        tFraction α δ := by
  rintro ⟨α, δ, hδ, ht⟩
  exact not_exists_mvPolynomial_jFraction_xylamPoly
    ⟨fun | 0 => 0 | m + 1 => α (2 * m + 1) * α (2 * m + 2),
      fun | 0 => α 1 + δ 1 | m + 1 => α (2 * m + 2) + α (2 * m + 3) + δ (2 * m + 3),
      ht.trans (tFraction_even_contraction hδ rfl (fun _ ↦ rfl) (fun _ ↦ rfl))⟩

private noncomputable def tailSeries {R : Type*} [CommRing R] (u : Rˣ) (G : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else ((u⁻¹ : Rˣ) : R) * (-coeff (n + 1) (Ring.inverse G))
private theorem tailSeries_spec {R : Type*} [CommRing R] (u : Rˣ) (G : R⟦X⟧)
    (hG : constantCoeff G = 1) :
    (1 - C (coeff 1 G - (u : R)) * X - C (u : R) * X * tailSeries u G) * G = 1 ∧
      constantCoeff (tailSeries u G) = 1 := by
  have huG : IsUnit G := isUnit_iff_constantCoeff.mpr (hG ▸ isUnit_one)
  have hinv := Ring.mul_inverse_cancel _ huG
  have hc1_inv : coeff 1 (Ring.inverse G) = -coeff 1 G := by
    have hc := congrArg (coeff 1) hinv
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_one] at hc
    simp only [Nat.sub_zero, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hG, one_mul,
      show constantCoeff (Ring.inverse G) = 1 by
        simpa [hG] using congrArg constantCoeff hinv, mul_one, coeff_one, one_ne_zero, ↓reduceIte]
      at hc
    linear_combination hc
  have hid : 1 - C (coeff 1 G - (u : R)) * X - C (u : R) * X * tailSeries u G = Ring.inverse G := by
    ext k; rcases k with _ | (_ | m)
    · simp only [map_sub, constantCoeff_one, coeff_zero_eq_constantCoeff_apply, map_mul,
        constantCoeff_C, constantCoeff_X, mul_zero, sub_zero]
      simpa [hG] using (congrArg constantCoeff hinv).symm
    · rw [map_sub, map_sub, coeff_one, ite_f (Nat.succ_ne_zero _), coeff_C_mul,
        show coeff (0 + 1) (X : R⟦X⟧) = 1 from by simp [coeff_X], mul_one, mul_assoc,
        coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
      simp only [Nat.zero_add, tailSeries, constantCoeff_mk, ↓reduceIte, hc1_inv]; ring
    · rw [map_sub, map_sub, coeff_one, ite_f (Nat.succ_ne_zero _), coeff_C_mul,
        show coeff (m + 2) (X : R⟦X⟧) = 0 from by simp [coeff_X], mul_zero, sub_zero, mul_assoc,
        coeff_C_mul, coeff_succ_X_mul]
      simp only [tailSeries, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
      rw [zero_sub, mul_neg, mul_neg, neg_neg, ← mul_assoc, Units.mul_inv, one_mul]
  rw [hid, Ring.inverse_mul_cancel _ huG]; exact ⟨rfl, by simp [tailSeries]⟩
private noncomputable def iterSeries {R : Type*} [CommRing R] (α : ℕ → R)
    (hα : ∀ k, 1 ≤ k → IsUnit (α k)) (G : R⟦X⟧) : ℕ → R⟦X⟧
  | 0 => G
  | k + 1 => tailSeries (hα (k + 1) (Nat.succ_pos k)).unit (iterSeries α hα G k)
private theorem iterSeries_constantCoeff {R : Type*} [CommRing R] (α : ℕ → R)
    (hα : ∀ k, 1 ≤ k → IsUnit (α k)) (G : R⟦X⟧) (hG : constantCoeff G = 1) (k : ℕ) :
    constantCoeff (iterSeries α hα G k) = 1 := by
  induction k with | zero => exact hG | succ k _ => simp [iterSeries, tailSeries]

/-- Section 4 Footnote 7 (`L4159--4166`): over any commutative ring `R`, for any `a` with
`a 0 = 1` and any sequence `α` of units (`k ≥ 1`), there is a unique sequence `δ` (normalized by
`δ 0 = 0`) with `tFraction α δ = PowerSeries.mk a`. -/
theorem existsUnique_tFraction_delta {R : Type*} [CommRing R] (a α : ℕ → R)
    (ha0 : a 0 = 1) (hα : ∀ k, 1 ≤ k → IsUnit (α k)) :
    ∃! δ : ℕ → R, δ 0 = 0 ∧ tFraction α δ = PowerSeries.mk a := by
  let G := PowerSeries.mk a
  have hG0 : constantCoeff G = 1 := by simp [G, ha0]
  let δ : ℕ → R := fun | 0 => 0 | k + 1 => coeff 1 (iterSeries α hα G k) - α (k + 1)
  refine ⟨δ, ⟨rfl, ?_⟩, fun δ' ⟨hδ'0, hδ'⟩ ↦ ?_⟩
  · have hshift : ∀ k, (1 - C (δ (k + 1)) * X - C (α (k + 1)) * X *
        iterSeries α hα G (k + 1)) * iterSeries α hα G k = 1 := fun k ↦ by
      have hs := (tailSeries_spec (hα (k + 1) (Nat.succ_pos k)).unit (iterSeries α hα G k)
        (iterSeries_constantCoeff α hα G hG0 k)).1
      simpa [δ, iterSeries, IsUnit.unit_spec] using hs
    exact (eq_tFraction_of_shift hshift).symm
  · have hstep : ∀ k, tFraction (fun j ↦ α (j + k)) (fun j ↦ δ' (j + k)) =
        iterSeries α hα G k := fun k ↦ by
      induction k with
      | zero => simpa [iterSeries] using hδ'
      | succ k ih =>
        let F := iterSeries α hα G k
        let F1 := tFraction (fun j ↦ α (j + (k + 1))) (fun j ↦ δ' (j + (k + 1)))
        have huF : IsUnit F :=
          isUnit_iff_constantCoeff.mpr ((iterSeries_constantCoeff α hα G hG0 k) ▸ isUnit_one)
        have hmul := mul_tFraction_eq_one (fun j ↦ α (j + k)) (fun j ↦ δ' (j + k))
        simp only [show ∀ j, j + 1 + k = j + (k + 1) from fun j ↦ by omega, zero_add] at hmul
        rw [ih] at hmul
        have heq_inv : 1 - C (δ' (k + 1)) * X - C (α (k + 1)) * X * F1 = Ring.inverse F :=
          huF.mul_right_cancel (hmul.trans (Ring.inverse_mul_cancel _ huF).symm)
        ext n; rcases n with _ | m
        · simp [iterSeries, tailSeries]
        · have hc := congrArg (coeff (m + 2)) heq_inv
          let hu := (hα (k + 1) (Nat.succ_pos k)).unit
          rw [map_sub, map_sub, coeff_one, ite_f (Nat.succ_ne_zero _), coeff_C_mul,
            show coeff (m + 2) (X : R⟦X⟧) = 0 from by simp [coeff_X], mul_zero, sub_zero,
            mul_assoc, coeff_C_mul, coeff_succ_X_mul] at hc
          have hmul_u := congrArg (fun z ↦ ((hu⁻¹ : Rˣ) : R) * (-z)) hc
          rw [show α (k + 1) = (hu : R) from (IsUnit.unit_spec _).symm] at hmul_u
          simp only [zero_sub, neg_neg, ← mul_assoc, Units.inv_mul, one_mul] at hmul_u
          simpa [iterSeries, tailSeries, F1, F, hu] using hmul_u
    ext n; rcases n with _ | k
    · exact hδ'0
    · have hc := congrArg (coeff 1) (hstep k)
      rw [coeff_one_tFraction, show 1 + k = k + 1 by omega] at hc
      dsimp only [δ]; linear_combination hc

end JFractionMatch

/-! ### Specialization table and sharp real polynomiality classification `(a), (b), (c)` -/

section RealPolynomiality

section Table
variable {R : Type*} [CommRing R]

/-- Table row 1 (`L12128`): `γ_2(x, y, 1) = 2 (2 + x) (2 + y)`. -/
theorem xylamNumN_lam_one (x y : R) :
    xylamNumN x y 1 = 2 * (2 + x) * (2 + y) * xylamDenD x y 1 := by
  simp only [xylamNumN_def, xylamDenD_def]; ring

/-- Table row 2 (`L12129`): `γ_2(x, y, -1) = 0`. -/
theorem xylamNumN_lam_neg_one (x y : R) : xylamNumN x y (-1) = 0 := by
  simp only [xylamNumN_def]; ring

/-- Table row 3 (`L12130`): `2 N(x, y, -2) = (-2 + 2 x + 2 y + x y) D(x, y, -2)`. -/
theorem xylamNumN_lam_neg_two (x y : R) :
    2 * xylamNumN x y (-2) = (-2 + 2 * x + 2 * y + x * y) * xylamDenD x y (-2) := by
  simp only [xylamNumN_def, xylamDenD_def]; ring

/-- Table row 3 over a characteristic-zero field (`L12130`). -/
theorem xylamNumN_lam_neg_two_field {K : Type*} [Field K] [CharZero K] (x y : K) :
    xylamNumN x y (-2) = (-1 + x + y + x * y / 2) * xylamDenD x y (-2) := by
  have h := xylamNumN_lam_neg_two x y; linear_combination h / 2

/-- Table row 4 (`L12131`): `γ_2(1, y, λ) = (2 + λ) (3 + λ + 2 y)`. -/
theorem xylamNumN_x_one (y lam : R) :
    xylamNumN 1 y lam = (2 + lam) * (3 + lam + 2 * y) * xylamDenD 1 y lam := by
  simp only [xylamNumN_def, xylamDenD_def]; ring

/-- Table row 5 (`L12132`): `γ_2(-1, y, λ) = (1 + λ) (4 + λ - 2 y)`. -/
theorem xylamNumN_x_neg_one (y lam : R) :
    xylamNumN (-1) y lam = (1 + lam) * (4 + lam - 2 * y) * xylamDenD (-1) y lam := by
  simp only [xylamNumN_def, xylamDenD_def]; ring

/-- Table row 6 (`L12133`): `γ_2(x, 1, λ) = (2 + λ) (3 + λ + 2 x)`. -/
theorem xylamNumN_y_one (x lam : R) :
    xylamNumN x 1 lam = (2 + lam) * (3 + lam + 2 * x) * xylamDenD x 1 lam := by
  simp only [xylamNumN_def, xylamDenD_def]; ring

/-- Table row 7 (`L12134`): `γ_2(x, -1, λ) = (1 + λ) (4 + λ - 2 x)`. -/
theorem xylamNumN_y_neg_one (x lam : R) :
    xylamNumN x (-1) lam = (1 + lam) * (4 + lam - 2 * x) * xylamDenD x (-1) lam := by
  simp only [xylamNumN_def, xylamDenD_def]; ring

/-- Table row 8 (`L12135`): `γ_2(0, 0, λ) = (1 + λ) (3 + λ)`. -/
theorem xylamNumN_zero_zero (lam : R) :
    xylamNumN 0 0 lam = (1 + lam) * (3 + lam) * xylamDenD 0 0 lam := by
  simp only [xylamNumN_def, xylamDenD_def]; ring

end Table

private noncomputable abbrev pC : ℝ → Polynomial ℝ := Polynomial.C
private noncomputable abbrev pX : Polynomial ℝ := Polynomial.X
private theorem map_xylamDenD {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (x y lam : A) : φ (xylamDenD x y lam) = xylamDenD (φ x) (φ y) (φ lam) := by
  simp only [xylamDenD_def, map_add, map_mul, map_pow, map_one, map_ofNat]
private theorem map_xylamNumN {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (x y lam : A) : φ (xylamNumN x y lam) = xylamNumN (φ x) (φ y) (φ lam) := by
  simp only [xylamNumN_def, map_add, map_mul, map_pow, map_one, map_ofNat]

/-- Univariate real polynomial `D(x, y, ·) ∈ ℝ[λ]`. -/
noncomputable def xylamDenPolyLam (x y : ℝ) : Polynomial ℝ := xylamDenD (pC x) (pC y) pX
theorem xylamDenPolyLam_def (x y : ℝ) :
    xylamDenPolyLam x y = xylamDenD (Polynomial.C x) (Polynomial.C y) Polynomial.X := by rfl
/-- Univariate real polynomial `N(x, y, ·) ∈ ℝ[λ]`. -/
noncomputable def xylamNumPolyLam (x y : ℝ) : Polynomial ℝ := xylamNumN (pC x) (pC y) pX
theorem xylamNumPolyLam_def (x y : ℝ) :
    xylamNumPolyLam x y = xylamNumN (Polynomial.C x) (Polynomial.C y) Polynomial.X := by rfl
/-- Univariate real polynomial `D(·, y, λ) ∈ ℝ[x]`. -/
noncomputable def xylamDenPolyX (y lam : ℝ) : Polynomial ℝ := xylamDenD pX (pC y) (pC lam)
theorem xylamDenPolyX_def (y lam : ℝ) :
    xylamDenPolyX y lam = xylamDenD Polynomial.X (Polynomial.C y) (Polynomial.C lam) := by rfl
/-- Univariate real polynomial `N(·, y, λ) ∈ ℝ[x]`. -/
noncomputable def xylamNumPolyX (y lam : ℝ) : Polynomial ℝ := xylamNumN pX (pC y) (pC lam)
theorem xylamNumPolyX_def (y lam : ℝ) :
    xylamNumPolyX y lam = xylamNumN Polynomial.X (Polynomial.C y) (Polynomial.C lam) := by rfl
/-- Univariate real polynomial `D(x, ·, λ) ∈ ℝ[y]` (symmetric to `xylamDenPolyX`). -/
noncomputable def xylamDenPolyY (x lam : ℝ) : Polynomial ℝ := xylamDenPolyX x lam
theorem xylamDenPolyY_def (x lam : ℝ) : xylamDenPolyY x lam = xylamDenPolyX x lam := by rfl
/-- Univariate real polynomial `N(x, ·, λ) ∈ ℝ[y]` (symmetric to `xylamNumPolyX`). -/
noncomputable def xylamNumPolyY (x lam : ℝ) : Polynomial ℝ := xylamNumPolyX x lam
theorem xylamNumPolyY_def (x lam : ℝ) : xylamNumPolyY x lam = xylamNumPolyX x lam := by rfl

@[simp] theorem eval_xylamDenPolyLam (x y lam : ℝ) :
    (xylamDenPolyLam x y).eval lam = xylamDenD x y lam := by
  simpa [xylamDenPolyLam_def] using map_xylamDenD (Polynomial.evalRingHom lam) (pC x) (pC y) pX
@[simp] theorem eval_xylamNumPolyLam (x y lam : ℝ) :
    (xylamNumPolyLam x y).eval lam = xylamNumN x y lam := by
  simpa [xylamNumPolyLam_def] using map_xylamNumN (Polynomial.evalRingHom lam) (pC x) (pC y) pX
@[simp] theorem eval_xylamDenPolyX (x y lam : ℝ) :
    (xylamDenPolyX y lam).eval x = xylamDenD x y lam := by
  simpa [xylamDenPolyX_def] using map_xylamDenD (Polynomial.evalRingHom x) pX (pC y) (pC lam)
@[simp] theorem eval_xylamNumPolyX (x y lam : ℝ) :
    (xylamNumPolyX y lam).eval x = xylamNumN x y lam := by
  simpa [xylamNumPolyX_def] using map_xylamNumN (Polynomial.evalRingHom x) pX (pC y) (pC lam)
@[simp] theorem eval_xylamDenPolyY (x y lam : ℝ) :
    (xylamDenPolyY x lam).eval y = xylamDenD x y lam := by
  simp only [xylamDenPolyY_def, eval_xylamDenPolyX, xylamDenD_def]; ring
@[simp] theorem eval_xylamNumPolyY (x y lam : ℝ) :
    (xylamNumPolyY x lam).eval y = xylamNumN x y lam := by
  simp only [xylamNumPolyY_def, eval_xylamNumPolyX, xylamNumN_def]; ring

private theorem xylam_quad_locus_identities (x y lam : ℝ)
    (h2s : 2 * (x + y) + 1 = 0) (hp1 : x * y + 1 = 0) :
    xylamBeta1 x y lam = -(lam * (lam ^ 2 - lam / 2 - 1)) ∧
    xylamDenD x y lam = -(1 / 4 : ℝ) * lam * (lam + 3) ∧
    xylamNumN x y lam = (2 * lam + 2) * xylamDenD x y lam := by
  have hy : y = -1 / 2 - x := by linarith
  have hx : 4 * x ^ 2 + 2 * x - 4 = 0 := by rw [hy] at hp1; linarith
  rw [xylamBeta1_def, xylamDenD_def, xylamNumN_def]; refine ⟨?_, ?_, ?_⟩ <;> rw [hy]
  · linear_combination (-lam ^ 3 / 4 + lam ^ 2 / 8 + lam * (x ^ 2 / 4 + x / 8 + 1 / 4)) * hx
  · linear_combination
      (-lam ^ 3 / 4 - lam ^ 2 / 2 + lam * (x ^ 2 / 4 + x / 8 - 1 / 8) + 1 / 4) * hx
  · linear_combination (-lam ^ 5 / 4 + lam ^ 4 * (x ^ 2 / 4 + x / 8 - 1) +
      lam ^ 3 * (x ^ 2 + x / 2 - 9 / 8) + lam ^ 2 * (7 * x ^ 2 / 8 + 7 * x / 16 + 3 / 16) +
      lam * (-x ^ 4 / 4 - x ^ 3 / 4 - 3 * x ^ 2 / 16 - x / 16 + 1) -
      x ^ 4 / 4 - x ^ 3 / 4 - 5 * x ^ 2 / 16 - x / 8 + 7 / 16) * hx

/-- Counterexample on `{x, y} = {(-1 ± √17) / 4}` where `1 + x y = 0` drops the degree of
`D(x, y, ·)` from `3` to `2` (`-(1/4) λ (λ + 3)`) and `γ₂(λ) = 2λ + 2` is a polynomial in `λ`
while `x ∉ {-1, 1}`, `y ∉ {-1, 1}`, `¬(x = 0 ∧ y = 0)`, and `β₁ ≠ 0`. -/
theorem xylam_gamma2_poly_lam_counterexample :
    let x₀ : ℝ := (-1 + Real.sqrt 17) / 4
    let y₀ : ℝ := (-1 - Real.sqrt 17) / 4
    x₀ ≠ -1 ∧ x₀ ≠ 1 ∧ y₀ ≠ -1 ∧ y₀ ≠ 1 ∧ ¬ (x₀ = 0 ∧ y₀ = 0) ∧
      (∀ lam : ℝ, xylamBeta1 x₀ y₀ lam = -(lam * (lam ^ 2 - lam / 2 - 1))) ∧
      xylamBeta1 x₀ y₀ 1 ≠ 0 ∧
      xylamDenPolyLam x₀ y₀ = -Polynomial.C (1 / 4 : ℝ) * Polynomial.X * (Polynomial.X + 3) ∧
      xylamDenPolyLam x₀ y₀ ≠ 0 ∧
      xylamNumPolyLam x₀ y₀ = (2 * Polynomial.X + 2) * xylamDenPolyLam x₀ y₀ := by
  intro x₀ y₀
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hne : ∀ r : ℝ, r ^ 2 ≠ 17 → Real.sqrt 17 ≠ r := fun r hr h ↦ hr (h ▸ h17)
  have hp : x₀ * y₀ = -1 := by dsimp [x₀, y₀]; linear_combination -h17 / 16
  have hnot0 : ¬ (x₀ = 0 ∧ y₀ = 0) := fun ⟨h1, _⟩ ↦ by rw [h1, zero_mul] at hp; norm_num at hp
  have hq : ∀ lam, _ := fun lam ↦ xylam_quad_locus_identities x₀ y₀ lam
    (by dsimp [x₀, y₀]; ring) (by linarith)
  have hden : xylamDenPolyLam x₀ y₀ = -pC (1 / 4) * pX * (pX + 3) := Polynomial.funext fun lam ↦ by
    simp only [eval_xylamDenPolyLam, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_ofNat, (hq lam).2.1]
  have hden_ne : xylamDenPolyLam x₀ y₀ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (Polynomial.eval 1) h0; rw [hden] at hc; norm_num at hc
  have hnum : xylamNumPolyLam x₀ y₀ = (2 * pX + 2) * xylamDenPolyLam x₀ y₀ :=
    Polynomial.funext fun lam ↦ by
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X,
        eval_xylamNumPolyLam, eval_xylamDenPolyLam]; exact (hq lam).2.2
  exact ⟨fun h ↦ hne (-3) (by norm_num) (by dsimp [x₀] at h; linarith),
    fun h ↦ hne 5 (by norm_num) (by dsimp [x₀] at h; linarith),
    fun h ↦ hne 3 (by norm_num) (by dsimp [y₀] at h; linarith),
    fun h ↦ hne (-5) (by norm_num) (by dsimp [y₀] at h; linarith),
    hnot0, fun lam ↦ (hq lam).1, by rw [(hq 1).1]; norm_num, hden, hden_ne, hnum⟩

private theorem poly_rem_zero {D Q N R : Polynomial ℝ} {a : ℝ} (hdiv : D ∣ N)
    (hid : pC a * N = D * Q + R) (hdeg : R ≠ 0 → D.natDegree ≤ R.natDegree → False) : R = 0 := by
  by_contra hR
  have hdvdR : D ∣ R := by
    rw [eq_sub_of_add_eq' hid.symm]; exact dvd_sub (dvd_mul_of_dvd_right hdiv _) (dvd_mul_right _ _)
  exact hdeg hR (Polynomial.natDegree_le_of_dvd hdvdR hR)

private theorem poly_rem_lin_zero {D Q N : Polynomial ℝ} {k a b : ℝ} (hdiv : D ∣ N)
    (hD : 2 ≤ D.natDegree) (hid : pC k * N = D * Q + (pC a * pX + pC b)) : a = 0 ∧ b = 0 := by
  have hR0 : pC a * pX + pC b = 0 := poly_rem_zero hdiv hid fun _ hle ↦ by
    have h1 : (pC a * pX + pC b).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp [pC, pX])) (by simp [pC]))
    omega
  have hev : ∀ t : ℝ, a * t + b = 0 := fun t ↦ by
    simpa [pC, pX] using congrArg (Polynomial.eval t) hR0
  have hb := hev 0; have ha := hev 1; constructor <;> linarith

private theorem poly_rem_quad_zero {D Q N : Polynomial ℝ} {k c2 c1 c0 : ℝ} (hdiv : D ∣ N)
    (hD : 3 ≤ D.natDegree) (hid : pC k * N = D * Q + (pC c2 * pX ^ 2 + pC c1 * pX + pC c0)) :
    c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have hR0 : pC c2 * pX ^ 2 + pC c1 * pX + pC c0 = 0 := poly_rem_zero hdiv hid fun _ hle ↦ by
    have hp : (pX ^ 2).natDegree ≤ 2 := Polynomial.natDegree_pow_le.trans (by simp [pX])
    have h2 : (pC c2 * pX ^ 2 + pC c1 * pX + pC c0).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by
            simp only [pC, Polynomial.natDegree_C, zero_add]; exact hp))
          (Polynomial.natDegree_mul_le.trans (by simp [pC, pX]))))
        (by simp [pC]))
    omega
  have hev : ∀ t : ℝ, c2 * t ^ 2 + c1 * t + c0 = 0 := fun t ↦ by
    simpa [pC, pX] using congrArg (Polynomial.eval t) hR0
  have h0 := hev 0; have hp := hev 1; have hm := hev (-1); refine ⟨?_, ?_, ?_⟩ <;> linarith

private theorem poly_dvd_of_eval {D N q : Polynomial ℝ}
    (h : ∀ t : ℝ, N.eval t = q.eval t * D.eval t) : D ∣ N :=
  ⟨q, Polynomial.funext fun t ↦ by simpa [mul_comm] using h t⟩

/-- Sharp characterization of when `D(x, y, ·) ∣ N(x, y, ·)` in `ℝ[λ]` (repaired Appendix A(c),
`L12118`, including the real quadratic locus `x + y = -1/2 ∧ x * y = -1`). -/
theorem xylamDenPolyLam_dvd_iff (x y : ℝ) :
    xylamDenPolyLam x y ∣ xylamNumPolyLam x y ↔
      x = -1 ∨ x = 1 ∨ y = -1 ∨ y = 1 ∨ (x = 0 ∧ y = 0) ∨ (x + y = -1 / 2 ∧ x * y = -1) := by
  constructor
  · intro hdiv
    by_cases hxm1 : x = -1; · exact Or.inl hxm1
    by_cases hx1 : x = 1; · exact Or.inr (Or.inl hx1)
    by_cases hym1 : y = -1; · exact Or.inr (Or.inr (Or.inl hym1))
    by_cases hy1 : y = 1; · exact Or.inr (Or.inr (Or.inr (Or.inl hy1)))
    let s := x + y; let p := x * y; let g := (x - 1) * (x + 1) * (y - 1) * (y + 1)
    have hg_ne : g ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx1)
      (fun h ↦ hxm1 (by linarith))) (sub_ne_zero.mpr hy1)) (fun h ↦ hym1 (by linarith))
    by_cases hp1 : 1 + p = 0
    · have hs_ne : s ≠ 0 := fun hs0 ↦ hg_ne (by
        have hge : g = (1 + p) ^ 2 - s ^ 2 := by dsimp [g, s, p]; ring
        rw [hge, hp1, hs0]; norm_num)
      have hX_D : pX ∣ xylamDenPolyLam x y := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_xylamDenPolyLam,
          xylamDenD_def]; linear_combination 2 * (x + y) * hp1
      have hN0 : (xylamNumPolyLam x y).eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff]; exact dvd_trans hX_D hdiv
      simp only [eval_xylamNumPolyLam, xylamNumN_def] at hN0
      have hrem : s ^ 2 * (2 * s + 1) = 0 := by
        dsimp [s]; linear_combination hN0 - (x ^ 2 * y ^ 2 + 4 * x ^ 2 * y + x ^ 2 +
          4 * x * y ^ 2 + 3 * x * y + 8 * x + y ^ 2 + 8 * y) * hp1
      have h2s1 : 2 * s + 1 = 0 := (mul_eq_zero.mp hrem).resolve_left (pow_ne_zero 2 hs_ne)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp [s] at h2s1; linarith,
        by dsimp [p] at hp1; linarith⟩))))
    · have hD_eq : xylamDenPolyLam x y = pC (1 + x * y) * pX ^ 3 +
          pC (2 + x + x ^ 2 + y + 4 * x * y + y ^ 2) * pX ^ 2 +
          pC (1 + 3 * x + x ^ 2 + 3 * y + 4 * x * y + x ^ 2 * y + y ^ 2 + x * y ^ 2 +
            x ^ 2 * y ^ 2) * pX + pC (2 * (x + y) * (1 + x * y)) := Polynomial.funext fun lam ↦ by
          simp only [eval_xylamDenPolyLam, xylamDenD_def, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, pC, pX]; ring
      have hdegD : 3 ≤ (xylamDenPolyLam x y).natDegree := Polynomial.le_natDegree_of_ne_zero (by
        rw [hD_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, pC, pX]
        norm_num; exact hp1)
      let H0 := s ^ 4 + 2 * s ^ 3 - p * s ^ 2 - 2 * p * s - 2 * s + p ^ 3 + 2 * p ^ 2 + p
      let H1 := s ^ 3 + p * s ^ 2 + 4 * s ^ 2 + p ^ 2 * s + p * s + 2 * s - 4 * p - 4
      let H2 := 2 * s ^ 3 + 2 * s ^ 2 - 2 * p * s - 2 * s - p ^ 2 - p
      let Q2 := pC ((p + 1) ^ 2) * pX ^ 2 +
        pC (s ^ 2 * p + s ^ 2 + p ^ 3 + 6 * p ^ 2 + 9 * p + 4) * pX +
        pC (-s ^ 4 - s ^ 3 + s ^ 2 * p ^ 2 + 4 * s ^ 2 * p + 3 * s ^ 2 +
          2 * s * p ^ 2 + 4 * s * p + 2 * s + p ^ 3 + 5 * p ^ 2 + 7 * p + 3)
      have hid : pC ((1 + p) ^ 2) * xylamNumPolyLam x y = xylamDenPolyLam x y * Q2 +
          (pC (-g * H0) * pX ^ 2 + pC (-g * s * H1) * pX + pC (-g * (1 + p) * H2)) :=
        Polynomial.funext fun lam ↦ by
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X, eval_xylamNumPolyLam, eval_xylamDenPolyLam,
            xylamNumN_def, xylamDenD_def, pC, pX, Q2, H0, H1, H2, g, s, p]; ring
      obtain ⟨hc2, hc1, hc0⟩ := poly_rem_quad_zero hdiv hdegD hid
      have hH2 : H2 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (by
        linear_combination hc0))).resolve_left (mul_ne_zero hg_ne hp1)
      have hH0 : H0 = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination hc2))).resolve_left hg_ne
      have hsH1 : s * H1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (by
        linear_combination hc1))).resolve_left hg_ne
      by_cases hs0 : s = 0
      · have hp0 : p = 0 := (mul_eq_zero.mp (neg_eq_zero.mp (show -(p * (1 + p)) = 0 by
          linear_combination hH2 - (2 * s ^ 2 + 2 * s - 2 * p - 2) * hs0))).resolve_right hp1
        have hsq : x ^ 2 + y ^ 2 = 0 := by
          dsimp [s, p] at hs0 hp0; linear_combination (x + y) * hs0 - 2 * hp0
        have hx0 : x = 0 := by nlinarith [sq_nonneg y]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx0, by linarith⟩))))
      · have hH1 : H1 = 0 := (mul_eq_zero.mp hsH1).resolve_left hs0
        let L1 := s * H2 + H1; let L2 := H0 + (p - 2 * s + 1) * H2
        let A := 4 * s ^ 4 + 9 * s ^ 3 + 2 * s ^ 2 - 6 * s - 4
        let B := 4 * s ^ 6 + 10 * s ^ 5 + 13 * s ^ 4 + 16 * s ^ 3 + 6 * s ^ 2 - 16 * s - 8
        have hL1 : L1 = 0 := by dsimp [L1]; rw [hH2, hH1]; ring
        have hL2 : L2 = 0 := by dsimp [L2]; rw [hH0, hH2]; ring
        have hA : s ^ 2 * (s + 1) * A = 0 := by
          dsimp [A, L1, L2, H0, H1, H2] at hL1 hL2 ⊢
          linear_combination (2 * s ^ 3 + 5 * s ^ 2 - 4 * s) * hL1 + (s ^ 2 + 4) * hL2
        have hB : s * (s + 1) * B = 0 := by
          dsimp [B, L1, H1, H2] at hH2 hL1 ⊢; linear_combination -((s ^ 2 + 4) ^ 2 * hH2 -
            (p * s ^ 2 + 4 * p + 2 * s ^ 4 + 5 * s ^ 3 + 3 * s ^ 2 + 10 * s) * hL1)
        have hs1 : s + 1 = 0 := by
          by_contra hs1_ne
          have hA0 : A = 0 :=
            (mul_eq_zero.mp hA).resolve_left (mul_ne_zero (pow_ne_zero 2 hs0) hs1_ne)
          have hB0 : B = 0 := (mul_eq_zero.mp hB).resolve_left (mul_ne_zero hs0 hs1_ne)
          have hc : (6400 : ℝ) = 0 := by
            dsimp [A, B] at hA0 hB0
            linear_combination (764 * s ^ 5 + 1454 * s ^ 4 + 1167 * s ^ 3 + 1038 * s ^ 2 -
              1106 * s - 5332) * hA0 + (-764 * s ^ 3 - 1263 * s ^ 2 + 820 * s + 1866) * hB0
          norm_num at hc
        have hs_eq : s = -1 := by linarith
        have hp_zero : 1 + p = 0 := by
          dsimp only [L1, H1, H2] at hL1; rw [hs_eq] at hL1; linarith
        exact absurd hp_zero hp1
  · rintro (rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩ | ⟨hsum, hprod⟩)
    · exact poly_dvd_of_eval (q := (1 + pX) * (pX + pC (4 - 2 * y))) fun lam ↦ by
        simp only [eval_xylamNumPolyLam, eval_xylamDenPolyLam, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, pC, pX]
        rw [xylamNumN_x_neg_one]; ring
    · exact poly_dvd_of_eval (q := (pX + 2) * (pX + pC (3 + 2 * y))) fun lam ↦ by
        simp only [eval_xylamNumPolyLam, eval_xylamDenPolyLam, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X, pC, pX]
        rw [xylamNumN_x_one]; ring
    · exact poly_dvd_of_eval (q := (1 + pX) * (pX + pC (4 - 2 * x))) fun lam ↦ by
        simp only [eval_xylamNumPolyLam, eval_xylamDenPolyLam, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X, pC, pX]
        rw [xylamNumN_y_neg_one]; ring
    · exact poly_dvd_of_eval (q := (pX + 2) * (pX + pC (3 + 2 * x))) fun lam ↦ by
        simp only [eval_xylamNumPolyLam, eval_xylamDenPolyLam, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_C, Polynomial.eval_X, pC, pX]
        rw [xylamNumN_y_one]; ring
    · exact poly_dvd_of_eval (q := (1 + pX) * (pX + 3)) fun lam ↦ by
        simp only [eval_xylamNumPolyLam, eval_xylamDenPolyLam, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X, pX]
        rw [xylamNumN_zero_zero]; ring
    · exact poly_dvd_of_eval (q := 2 * pX + 2) fun lam ↦ by
        simp only [eval_xylamNumPolyLam, eval_xylamDenPolyLam, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, pX]
        rw [(xylam_quad_locus_identities x y lam (by linarith) (by linarith)).2.2]

/-- Sharp characterization of when `D(·, y, λ) ∣ N(·, y, λ)` in `ℝ[x]` (Appendix A(a), `L12114`,
including the terminating locus `y = 0 ∧ λ = 0` where `β₁ = 0`). -/
theorem xylamDenPolyX_dvd_iff (y lam : ℝ) :
    xylamDenPolyX y lam ∣ xylamNumPolyX y lam ↔
      lam = -2 ∨ lam = -1 ∨ lam = 1 ∨ y = -1 ∨ y = 1 ∨ (y = 0 ∧ lam = 0) := by
  constructor
  · intro hdiv
    by_cases hlm2 : lam = -2; · exact Or.inl hlm2
    by_cases hlm1 : lam = -1; · exact Or.inr (Or.inl hlm1)
    by_cases hl1 : lam = 1; · exact Or.inr (Or.inr (Or.inl hl1))
    by_cases hym1 : y = -1; · exact Or.inr (Or.inr (Or.inr (Or.inl hym1)))
    by_cases hy1 : y = 1; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hy1))))
    let lcDx := lam ^ 2 + lam * y ^ 2 + lam * y + lam + 2 * y
    let gx := (lam - 1) * (lam + 1) * (lam + 2) * (y - 1) * (y + 1)
    have hgx_ne : gx ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr hl1) (fun h ↦ hlm1 (by linarith))) (fun h ↦ hlm2 (by linarith)))
      (sub_ne_zero.mpr hy1)) (fun h ↦ hym1 (by linarith))
    by_cases hlc : lcDx = 0
    · have hX_D : pX ∣ xylamDenPolyX y lam := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, eval_xylamDenPolyX,
          xylamDenD_def]; linear_combination (lam + 1) * hlc
      have hN0 : (xylamNumPolyX y lam).eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.X_dvd_iff]; exact dvd_trans hX_D hdiv
      simp only [eval_xylamNumPolyX, xylamNumN_def] at hN0
      let Nx0 := lam ^ 3 + 2 * lam ^ 2 * y ^ 2 + lam ^ 2 * y + 4 * lam ^ 2 +
        6 * lam * y ^ 2 + 7 * lam * y + 3 * lam + 2 * y ^ 3 + 2 * y ^ 2 + 8 * y
      have hfac : Nx0 = 0 := (mul_eq_zero.mp (show (lam + 1) ^ 2 * Nx0 = 0 by
        dsimp [Nx0]; linear_combination hN0)).resolve_left
        (pow_ne_zero 2 fun h ↦ hlm1 (by linarith))
      let lin2 := lam * (y ^ 2 - 2) - 2
      have hlin2 : y * (y + 1) * lin2 = 0 := by
        dsimp [lin2, Nx0, lcDx] at hlc hfac ⊢; linear_combination (lam + y ^ 2 + 3) * hlc - hfac
      have hy_or : y = 0 ∨ y = -2 := by
        by_cases hy0 : y = 0; · exact Or.inl hy0
        have hlin2_0 : lin2 = 0 :=
          (mul_eq_zero.mp hlin2).resolve_left (mul_ne_zero hy0 fun h ↦ hym1 (by linarith))
        have hpoly : 2 * y * (y - 1) ^ 2 * (y + 1) * (y + 2) = 0 := by
          dsimp [lin2, lcDx] at hlc hlin2_0 ⊢
          linear_combination (y ^ 2 - 2) ^ 2 * hlc -
            (lam * y ^ 2 - 2 * lam + y ^ 4 + y ^ 3 - y ^ 2 - 2 * y) * hlin2_0
        simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sq_eq_zero_iff] at hpoly
        rcases hpoly with ((h0 | hym1') | hyp1) | hy2
        · exact absurd h0 hy0
        · exact absurd (sub_eq_zero.mp hym1') hy1
        · exact absurd (by linarith : y = -1) hym1
        · exact Or.inr (by linarith)
      rcases hy_or with rfl | rfl
      · have hlam0 : lam = 0 := (mul_eq_zero.mp (show lam * (lam + 1) = 0 by
          dsimp [lcDx] at hlc; linear_combination hlc)).resolve_right fun h ↦ hlm1 (by linarith)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hlam0⟩))))
      · exfalso; dsimp [lcDx, Nx0] at hlc hfac
        have hlf : (lam - 1) * (lam + 4) = 0 := by linear_combination hlc
        have hlam4 : lam = -4 := by
          linarith [(mul_eq_zero.mp hlf).resolve_left (sub_ne_zero.mpr hl1)]
        rw [hlam4] at hfac; norm_num at hfac
    · exfalso
      have hDx_eq : xylamDenPolyX y lam = pC lcDx * pX ^ 2 +
          pC ((lam + 2) * (lam ^ 2 * y + 2 * lam * y + lam + y ^ 2 + 1)) * pX +
          pC ((lam + 1) * lcDx) := Polynomial.funext fun x ↦ by
        simp only [eval_xylamDenPolyX, xylamDenD_def, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, pC, pX, lcDx]; ring
      have hdegD : 2 ≤ (xylamDenPolyX y lam).natDegree := Polynomial.le_natDegree_of_ne_zero (by
        rw [hDx_eq]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, pC, pX]
        norm_num; exact hlc)
      let cub := lam ^ 3 - lam ^ 2 * y ^ 2 + 4 * lam ^ 2 - 3 * lam * y ^ 2 - lam * y +
        5 * lam - y ^ 3 - 2 * y ^ 2 - y + 2
      let q_r1 := lam ^ 3 * y + 3 * lam ^ 2 * y + lam ^ 2 - 2 * lam * y ^ 3 + 4 * lam * y +
        3 * lam - 2 * y ^ 5 - y ^ 4 + 4 * y ^ 3 + y ^ 2 - 2 * y + 2
      let rc := -2 * lam ^ 2 * y ^ 4 - lam ^ 2 * y ^ 3 + 6 * lam ^ 2 * y ^ 2 - lam ^ 2 * y -
        4 * lam ^ 2 - 6 * lam * y ^ 4 - 7 * lam * y ^ 3 + 12 * lam * y ^ 2 + 3 * lam * y -
        8 * lam - 2 * y ^ 5 - 5 * y ^ 4 - 2 * y ^ 3 + 5 * y ^ 2 + 4 * y - 4
      let Qx := pC (2 * lam ^ 5 * y + 2 * lam ^ 4 * y ^ 3 + 3 * lam ^ 4 * y ^ 2 +
        9 * lam ^ 4 * y + 2 * lam ^ 4 + lam ^ 3 * y ^ 4 + 9 * lam ^ 3 * y ^ 3 +
        19 * lam ^ 3 * y ^ 2 + 15 * lam ^ 3 * y + 6 * lam ^ 3 + lam ^ 2 * y ^ 5 +
        6 * lam ^ 2 * y ^ 4 + 15 * lam ^ 2 * y ^ 3 + 33 * lam ^ 2 * y ^ 2 + 15 * lam ^ 2 * y +
        6 * lam ^ 2 + lam * y ^ 5 + 7 * lam * y ^ 4 + 16 * lam * y ^ 3 + 19 * lam * y ^ 2 +
        11 * lam * y + 2 * lam + 2 * y ^ 4 + 8 * y ^ 3 + 2 * y ^ 2 + 4 * y) * pX +
        pC (-lam ^ 6 * y ^ 2 + 2 * lam ^ 6 + lam ^ 5 * y ^ 4 - 4 * lam ^ 5 * y ^ 2 +
          2 * lam ^ 5 * y + 12 * lam ^ 5 + 7 * lam ^ 4 * y ^ 4 + 4 * lam ^ 4 * y ^ 3 -
          lam ^ 4 * y ^ 2 + 15 * lam ^ 4 * y + 24 * lam ^ 4 + lam ^ 3 * y ^ 5 +
          15 * lam ^ 3 * y ^ 4 + 24 * lam ^ 3 * y ^ 3 + 20 * lam ^ 3 * y ^ 2 +
          37 * lam ^ 3 * y + 16 * lam ^ 3 + 4 * lam ^ 2 * y ^ 5 + 9 * lam ^ 2 * y ^ 4 +
          42 * lam ^ 2 * y ^ 3 + 54 * lam ^ 2 * y ^ 2 + 39 * lam ^ 2 * y - 6 * lam ^ 2 +
          lam * y ^ 5 + 26 * lam * y ^ 3 + 60 * lam * y ^ 2 + 17 * lam * y - 12 * lam -
          2 * y ^ 5 + 4 * y ^ 3 + 24 * y ^ 2 + 2 * y - 4)
      have hid : pC (lcDx ^ 2) * xylamNumPolyX y lam = xylamDenPolyX y lam * Qx +
          (pC (gx * (q_r1 * cub + y * (y - 1) * (y + 1) * rc)) * pX +
            pC (gx * (lam + 1) * lcDx * cub)) := Polynomial.funext fun x ↦ by
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          eval_xylamNumPolyX, eval_xylamDenPolyX, xylamNumN_def, xylamDenD_def, pC, pX, Qx, gx,
          lcDx, cub, q_r1, rc]; ring
      obtain ⟨hr1, hr0⟩ := poly_rem_lin_zero hdiv hdegD hid
      have hcub : cub = 0 := (mul_eq_zero.mp hr0).resolve_left
        (mul_ne_zero (mul_ne_zero hgx_ne fun h ↦ hlm1 (by linarith)) hlc)
      have hyrc : y * rc = 0 := (mul_eq_zero.mp (show (gx * ((y - 1) * (y + 1))) * (y * rc) = 0 by
        linear_combination hr1 - gx * q_r1 * hcub)).resolve_left
        (mul_ne_zero hgx_ne (mul_ne_zero (sub_ne_zero.mpr hy1) (fun h ↦ hym1 (by linarith))))
      have hy_ne : y ≠ 0 := fun hy0 ↦ by
        dsimp only [cub] at hcub; rw [hy0] at hcub
        have hfac : (lam + 1) ^ 2 * (lam + 2) = 0 := by linear_combination hcub
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact hlm1 (by linarith [eq_zero_of_pow_eq_zero h1])
        · exact hlm2 (by linarith)
      have hrc : rc = 0 := (mul_eq_zero.mp hyrc).resolve_left hy_ne
      let Ax := lam * (-8 * y ^ 11 - 24 * y ^ 10 + 14 * y ^ 9 + 72 * y ^ 8 - 12 * y ^ 7 -
        69 * y ^ 6 - 4 * y ^ 5 - 18 * y ^ 4 + 24 * y ^ 3 + 43 * y ^ 2 - 6 * y - 8) +
        4 * y ^ 12 - 4 * y ^ 11 - 75 * y ^ 10 - 90 * y ^ 9 + 119 * y ^ 8 + 195 * y ^ 7 -
        47 * y ^ 6 - 128 * y ^ 5 - 19 * y ^ 4 + 27 * y ^ 3 + 34 * y ^ 2 - 4 * y - 8
      let Bx := lam ^ 2 * (-4 * y ^ 7 - 10 * y ^ 6 + 8 * y ^ 4 + 3 * y ^ 3 + 8 * y ^ 2 -
        y - 2) + lam * (4 * y ^ 9 + 12 * y ^ 8 - 7 * y ^ 7 - 40 * y ^ 6 - 15 * y ^ 5 +
        15 * y ^ 4 + 21 * y ^ 3 + 23 * y ^ 2 - 5 * y - 6) - 2 * y ^ 10 + 3 * y ^ 9 +
        32 * y ^ 8 + 25 * y ^ 7 - 47 * y ^ 6 - 47 * y ^ 5 + 10 * y ^ 4 + 19 * y ^ 3 +
        13 * y ^ 2 - 4 * y - 4
      let h := 2 * y ^ 2 + 5 * y - 6
      have hbez : 2 * y ^ 7 * (y - 1) * (y + 1) * (y + 2) ^ 2 * h = 0 := by
        dsimp [h, Ax, Bx, cub, rc] at hcub hrc ⊢; linear_combination Ax * hcub + Bx * hrc
      have hh : h = 0 := by
        simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
          pow_eq_zero_iff (by norm_num : 7 ≠ 0), sq_eq_zero_iff] at hbez
        rcases hbez with (((h0 | hm1') | hp1) | hy2) | hh0
        · exact absurd h0 hy_ne
        · exact absurd (sub_eq_zero.mp hm1') hy1
        · exact absurd (by linarith : y = -1) hym1
        · exfalso; have hy_eq : y = -2 := by linarith
          apply hlc; dsimp [lcDx]; dsimp [rc] at hrc; rw [hy_eq] at hrc ⊢
          linear_combination -hrc / 2
        · exact hh0
      let f := 2 * lam + y + 2
      have hf0 : f = 0 := by
        by_contra hf_ne
        let qc_h := lam ^ 2 + 2 * y * lam + 7 * y - 7
        let qr_h := (17 - 18 * y) * lam + (53 - 59 * y)
        have hqc : qc_h = 0 := (mul_eq_zero.mp (show f * qc_h = 0 by
          dsimp [f, qc_h, h, cub] at hcub hh ⊢
          linear_combination 2 * hcub + (lam ^ 2 + 4 * lam + y + 3) * hh)).resolve_left hf_ne
        have hqr : qr_h = 0 := (mul_eq_zero.mp (show f * qr_h = 0 by
          dsimp [f, qr_h, h, rc] at hrc hh ⊢
          linear_combination -hrc + (-5 * lam ^ 2 - 22 * lam - y ^ 3 - y ^ 2 * (lam ^ 2 + 3 * lam) +
            y * (2 * lam ^ 2 + 4 * lam - 4) - 17) * hh)).resolve_left hf_ne
        have hlin_y : 1683 * y - 1490 = 0 := by
          dsimp [qc_h, qr_h, h] at hqc hqr hh ⊢
          linear_combination (-2 * (17 - 18 * y) ^ 2 * hqc +
            2 * (-18 * lam * y + 17 * lam - 36 * y ^ 2 + 93 * y - 53) * hqr +
            (144 * y + 483) * hh) / 3
        have hbad : (-16384 : ℝ) = 0 := by
          dsimp [h] at hh; linear_combination 1683 ^ 2 * hh - (3366 * y + 11395) * hlin_y
        norm_num at hbad
      exact hlc (by dsimp [lcDx, f, h] at hf0 hh ⊢
                    linear_combination ((2 * lam - 4 * y + 6) * hf0 + (2 * lam + 2) * hh) / 4)
  · rintro (rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩)
    · exact poly_dvd_of_eval (q := pC (1 / 2) * (pC (-2 + 2 * y) + pC (2 + y) * pX)) fun x ↦ by
        have h := xylamNumN_lam_neg_two x y
        simp only [eval_xylamNumPolyX, eval_xylamDenPolyX, Polynomial.eval_mul,
          Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, pC, pX]
        linear_combination h / 2
    · exact poly_dvd_of_eval (q := 0) fun x ↦ by simp [xylamNumN_lam_neg_one]
    · exact poly_dvd_of_eval (q := pC (2 * (2 + y)) * (pX + 2)) fun x ↦ by
        simp only [eval_xylamNumPolyX, eval_xylamDenPolyX, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, pC, pX]
        rw [xylamNumN_lam_one]; ring
    · exact poly_dvd_of_eval (q := pC (1 + lam) * (pC (4 + lam) - 2 * pX)) fun x ↦ by
        simp only [eval_xylamNumPolyX, eval_xylamDenPolyX, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, pC, pX]
        rw [xylamNumN_y_neg_one]
    · exact poly_dvd_of_eval (q := pC (2 + lam) * (pC (3 + lam) + 2 * pX)) fun x ↦ by
        simp only [eval_xylamNumPolyX, eval_xylamDenPolyX, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat, pC, pX]
        rw [xylamNumN_y_one]
    · exact poly_dvd_of_eval (q := pX ^ 2 + pX + 4) fun x ↦ by
        simp [xylamNumN_def, xylamDenD_def, pX]; ring

/-- Sharp characterization of when `D(x, ·, λ) ∣ N(x, ·, λ)` in `ℝ[y]` (Appendix A(b), `L12116`),
by `(x, y)`-symmetry. -/
theorem xylamDenPolyY_dvd_iff (x lam : ℝ) :
    xylamDenPolyY x lam ∣ xylamNumPolyY x lam ↔
      lam = -2 ∨ lam = -1 ∨ lam = 1 ∨ x = -1 ∨ x = 1 ∨ (x = 0 ∧ lam = 0) := by
  rw [xylamDenPolyY_def, xylamNumPolyY_def, xylamDenPolyX_dvd_iff]

end RealPolynomiality

/-! ### Remaining Appendix A specializations (`λ = -1`, `x = 0`, `y = 0`) -/

section AppendixASpecializations

universe u

/-- Appendix A `λ = -1` conjecture (`L12191--12195`): for every commutative ring `R` and
`x, y : R`, `P_n(x, y, -1)` has J-fraction `γ_0 = x (x - y)`, `γ_n = 0` (`n ≥ 1`), and
`β_n = -x y (1 - x) (1 - y)`. -/
def xylamMinusOneConjecture : Prop :=
  ∀ {R : Type u} [CommRing R] (x y : R), PowerSeries.mk (xylamPoly x y (-1)) =
    jFraction (fun _ ↦ -x * y * (1 - x) * (1 - y)) (fun n ↦ if n = 0 then x * (x - y) else 0)
theorem xylamMinusOneConjecture_def : xylamMinusOneConjecture.{u} =
    ∀ {R : Type u} [CommRing R] (x y : R), PowerSeries.mk (xylamPoly x y (-1)) =
      jFraction (fun _ ↦ -x * y * (1 - x) * (1 - y))
        (fun n ↦ if n = 0 then x * (x - y) else 0) := by rfl

/-- Verification of `xylamMinusOneConjecture` through order `n = 5` (`γ_2`, `β_3`, `L12195`). -/
theorem xylamMinusOneConjecture_le_five {R : Type*} [CommRing R] (x y : R) :
    ∀ n ≤ 5, coeff n (jFraction (fun _ ↦ -x * y * (1 - x) * (1 - y))
      (fun k ↦ if k = 0 then x * (x - y) else 0)) = xylamPoly x y (-1) n :=
  xylamPoly_jFraction_coeff_match x y (-1) _ _ (by simp [xylamGamma0_def]; ring)
    (by simp [xylamBeta1_def]; ring) (by simp [xylamGamma1_def])
    (by simp [xylamDenD_def]; ring) (by simp [xylamDenD_def, xylamNumN_def])

/-- For every `m` and `σ : Perm (Fin (m + 1))`, the last position is always an antirecord. -/
theorem isAntirecord_last {m : ℕ} (σ : Perm (Fin (m + 1))) : IsAntirecord σ (Fin.last m) := by
  rw [isAntirecord_iff]; intro j hj; exact absurd hj (not_lt.mpr (Fin.le_last j))

/-- Every permutation of `Fin (2 * n)` (`n ≥ 1`) has at least one antirecord (`L12208--12209`). -/
theorem arecCount_pos {n : ℕ} (hn : 1 ≤ n) (σ : Perm (Fin (2 * n))) : 0 < arecCount σ := by
  rw [arecCount_def]; refine Finset.card_pos.mpr ⟨⟨2 * n - 1, by omega⟩, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isAntirecord_iff]
  intro j hj; have hj_lt := j.isLt; have hj_gt : 2 * n - 1 < j.val := hj; omega

/-- Specialization `x = 0` (`L12207--12214`): `P_n(0, y, λ) = δ_{n,0}`. -/
theorem xylamPoly_zero_left {R : Type*} [CommRing R] (y lam : R) (n : ℕ) :
    xylamPoly 0 y lam n = if n = 0 then 1 else 0 := by
  rcases n with _ | k
  · simp [xylamPoly_zero]
  · rw [ite_f (Nat.succ_ne_zero k), xylamPoly_def]
    exact Finset.sum_eq_zero fun σ _ ↦ by
      rw [zero_pow (arecCount_pos (Nat.succ_pos k) σ.1).ne', zero_mul, zero_mul]

/-- Generating series form of `x = 0`: `∑ P_n(0, y, λ) t^n = 1`. -/
theorem mk_xylamPoly_zero_left {R : Type*} [CommRing R] (y lam : R) :
    PowerSeries.mk (xylamPoly 0 y lam) = 1 := by
  ext n; simp [coeff_mk, coeff_one, xylamPoly_zero_left]

/-- Appendix A (`L12218--12223`): the only permutation with no exclusive records is `1`. -/
theorem erecCount_eq_zero_iff {N : ℕ} (σ : Perm (Fin N)) : erecCount σ = 0 ↔ σ = 1 := by
  constructor
  · intro h; rw [erecCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h
    have hfix : ∀ k : ℕ, ∀ hk : k < N, σ ⟨k, hk⟩ = ⟨k, hk⟩ := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk; let i : Fin N := ⟨k, hk⟩
        have hrec : IsRecord σ i := (isRecord_iff σ i).mpr fun j hj ↦ by
          have hge : i ≤ σ i := by
            by_contra hlt; have hlt' : (σ i).val < k := not_le.mp hlt
            exact ne_of_lt (Fin.lt_def.mpr hlt') (σ.injective (ih (σ i).val hlt' (σ i).isLt))
          exact lt_of_lt_of_le (by rw [ih j.val hj j.isLt]; exact hj) hge
        have hi_not := h i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isExclRecord_iff,
          not_and, not_not] at hi_not
        exact le_antisymm (apply_le_of_isAntirecord σ (hi_not hrec)) (le_apply_of_isRecord σ hrec)
    ext i; exact congrArg Fin.val (hfix i.val i.isLt)
  · rintro rfl; rw [erecCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact absurd (lt_apply_of_isExclRecord 1 hi) (lt_irrefl i)

/-- Specialization `y = 0` (`L12224`): `P_n(x, 0, λ) = (λ x)^{2n}`. -/
theorem xylamPoly_zero_mid {R : Type*} [CommRing R] (x lam : R) (n : ℕ) :
    xylamPoly x 0 lam n = (lam * x) ^ (2 * n) := by
  rw [xylamPoly_def]; let oneD : DPerm n := ⟨1, isDPerm_one (2 * n)⟩
  rw [Finset.sum_eq_single oneD (fun σ _ hne ↦ by
      rw [zero_pow fun h0 ↦ hne (Subtype.ext ((erecCount_eq_zero_iff σ.1).mp h0)), mul_zero,
        zero_mul])
    (fun h ↦ absurd (Finset.mem_univ oneD) h)]
  have harec : arecCount (1 : Perm (Fin (2 * n))) = 2 * n := by
    rw [arecCount_def, show Finset.univ.filter (IsAntirecord (1 : Perm (Fin (2 * n)))) = Finset.univ
      from by ext i; simp [isAntirecord_iff], Finset.card_univ, Fintype.card_fin]
  have hcyc : cycCount (1 : Perm (Fin (2 * n))) = 2 * n := by
    rw [cycCount_def, fixCount_def, Perm.cycleType_one, Multiset.card_zero, zero_add,
      show fixSet (1 : Perm (Fin (2 * n))) = Finset.univ from by ext i; simp, Finset.card_univ,
      Fintype.card_fin]
  have herec1 : erecCount (1 : Perm (Fin (2 * n))) = 0 := (erecCount_eq_zero_iff 1).mpr rfl
  change x ^ arecCount (1 : Perm (Fin (2 * n))) * 0 ^ erecCount (1 : Perm (Fin (2 * n))) *
    lam ^ cycCount (1 : Perm (Fin (2 * n))) = (lam * x) ^ (2 * n)
  rw [harec, herec1, hcyc, pow_zero, mul_one]; ring

/-- S-fraction at `y = 0` (`L12225--12226`): `α₁ = λ² x²`, `α_n = 0` (`n ≥ 2`). -/
theorem xylamPoly_zero_mid_sFraction {R : Type*} [CommRing R] (x lam : R) :
    PowerSeries.mk (xylamPoly x 0 lam) =
      sFraction (fun k ↦ if k = 1 then (lam * x) ^ 2 else 0) := by
  let α : ℕ → R := fun k ↦ if k = 1 then (lam * x) ^ 2 else 0
  have hs : sFraction α = Ring.inverse (1 - C ((lam * x) ^ 2) * X) := by
    rw [sFraction_eq, show sFraction (fun k ↦ α (k + 1)) = 1 from by rw [sFraction_eq]; simp [α],
      mul_one]; simp [α]
  have hmul : (1 - C ((lam * x) ^ 2) * X) * PowerSeries.mk (xylamPoly x 0 lam) = 1 := by
    ext n; rcases n with _ | k
    · simp [coeff_one, xylamPoly_zero_mid]
    · rw [sub_mul, one_mul, map_sub, coeff_one, ite_f (Nat.succ_ne_zero k), mul_assoc,
        coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_mk, xylamPoly_zero_mid, xylamPoly_zero_mid,
        show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, sub_self]
  have hu : IsUnit (1 - C ((lam * x) ^ 2) * X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
  exact hu.mul_left_cancel (hmul.trans (by rw [hs, Ring.mul_inverse_cancel _ hu]))

/-- J-fraction at `y = 0` (`L12227--12228`): `γ₀ = λ² x²`, `γ_n = 0` (`n ≥ 1`), `β_n = 0`. -/
theorem xylamPoly_zero_mid_jFraction {R : Type*} [CommRing R] (x lam : R) :
    PowerSeries.mk (xylamPoly x 0 lam) =
      jFraction 0 (fun k ↦ if k = 0 then (lam * x) ^ 2 else 0) := by
  rw [xylamPoly_zero_mid_sFraction, sFraction_def]
  exact tFraction_even_contraction (fun _ ↦ rfl) (by simp) (fun n ↦ by simp) (fun n ↦ by simp)

end AppendixASpecializations

end

end Papers.arxiv_2212_07232

