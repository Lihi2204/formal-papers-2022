module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Maciej Ulas, "Solutions
   of certain meta-Fibonacci recurrences", arXiv:2204.04011, https://arxiv.org/abs/2204.04011,
   DOI: https://doi.org/10.4064/aa220613-19-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.PowerSeries.MahlerTranscendence
public import Papers.arxiv_2204_04011.GeneralRecurrence
public import Papers.arxiv_2204_04011.H11Sequence
public import Papers.arxiv_2204_04011.H1BSequence

import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
import PaperLib.Computability.AutomaticSequence.Decimation
import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2204_04011.GSequence

/-!
# Mahler Transcendence, Non-C-Finiteness, and Main Question Resolution (`arXiv:2204.04011`)

Mahler transcendence, non-rationality, non-C-finiteness, modulo-`2` automaticity, and open-question
implications from Bartosz Sobolewski and Maciej Ulas, *Solutions of certain meta-Fibonacci
recurrences* (`arXiv:2204.04011`, DOI `10.4064/aa220613-19-1`, *Acta Arithmetica*, 2023), formalized
in `namespace Papers.arxiv_2204_04011` under standard Lean axioms.

## Source correspondence

- ,  (`main.tex:332-345`): `h_{1,1}` transcendence.
-  and `main.tex:495, 537-549`: `h_{1,b}` transcendence and mod-`2` automaticity.
- ,  (`main.tex:101-103, 137, 852-875`):
  resolution of `MainQuestionProp` and Section 7 question implications.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04011

open scoped Polynomial PowerSeries LaurentSeries RatFunc

private lemma poly_eq_C_mul_X_add_C {R : Type*} [Semiring R] {p : R[X]} (hp : p.natDegree ≤ 1) :
    p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n; rcases n with _ | _ | k <;>
    [simp; simp; simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 2)]]

private lemma irreducible_quadratic_of_no_coprime_root {R : Type*} [CommRing R] [IsDomain R]
    {A B D : R} (hA : A ≠ 0) (hcop_AD : IsCoprime A D)
    (hno : ∀ P Q : R, Q ≠ 0 → IsCoprime P Q → A * P ^ 2 + B * P * Q + D * Q ^ 2 ≠ 0) :
    Irreducible (Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X +
      Polynomial.C D : R[X]) := by
  set F : R[X] := Polynomial.C A * Polynomial.X ^ 2 + Polynomial.C B * Polynomial.X + Polynomial.C D
  have hF0 : F.coeff 0 = D := by simp [F]
  have hF1 : F.coeff 1 = B := by simp [F]
  have hF2 : F.coeff 2 = A := by simp [F]
  have hF_deg : F.natDegree = 2 := le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rcases n with _ | _ | _ | k <;> [omega; omega; omega; simp [F]])
    (Polynomial.le_natDegree_of_ne_zero (hF2 ▸ hA))
  have hdvd : ∀ (c : R) (H : R[X]), F = Polynomial.C c * H → IsUnit (Polynomial.C c) :=
    fun c H hcH ↦ (hcop_AD.isUnit_of_dvd'
      ⟨H.coeff 2, by simpa [Polynomial.coeff_C_mul, hF2] using congrArg (·.coeff 2) hcH⟩
      ⟨H.coeff 0, by simpa [Polynomial.coeff_C_mul, hF0] using congrArg (·.coeff 0) hcH⟩).map _
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun G H hGH ↦ ?_⟩
  have hF_ne : F ≠ 0 := fun h0 ↦ by simp [h0] at hF_deg
  have hG_ne : G ≠ 0 := fun h0 ↦ hF_ne (by simp [hGH, h0])
  have hH_ne : H ≠ 0 := fun h0 ↦ hF_ne (by simp [hGH, h0])
  have hdeg_sum : G.natDegree + H.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hG_ne hH_ne, ← hGH, hF_deg]
  rcases (by omega : G.natDegree = 0 ∨ H.natDegree = 0 ∨ (G.natDegree = 1 ∧ H.natDegree = 1)) with
      hG0 | hH0 | ⟨hG1, hH1⟩
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hG0] at hGH ⊢; exact hdvd _ H hGH
  · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hH0] at hGH ⊢
    exact hdvd _ G (mul_comm G _ ▸ hGH)
  · exfalso
    set u : R := G.coeff 1; set v : R := G.coeff 0; set w : R := H.coeff 1; set z : R := H.coeff 0
    have hu_ne : u ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hG_ne; rwa [Polynomial.leadingCoeff, hG1] at this
    have hprod : F = Polynomial.C (u * w) * Polynomial.X ^ 2 +
        Polynomial.C (u * z + v * w) * Polynomial.X + Polynomial.C (v * z) := by
      rw [hGH, poly_eq_C_mul_X_add_C hG1.le, poly_eq_C_mul_X_add_C hH1.le]
      exact (by simp only [map_mul, map_add]; ring : _ =
        (Polynomial.C u * Polynomial.X + Polynomial.C v) *
          (Polynomial.C w * Polynomial.X + Polynomial.C z)).symm
    have hA_eq : A = u * w := by
      simpa only [hF2, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte, mul_one, mul_zero, add_zero,
        OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero] using congrArg (·.coeff 2) hprod
    have hB_eq : B = u * z + v * w := by
      simpa only [hF1, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero,
        OfNat.one_ne_ofNat, one_ne_zero] using congrArg (·.coeff 1) hprod
    have hD_eq : D = v * z := by simpa [hF0] using congrArg (·.coeff 0) hprod
    obtain ⟨s, t, hst⟩ := hcop_AD
    exact hno (-v) u hu_ne ⟨-t * z, s * w, by rw [hA_eq, hD_eq] at hst; linear_combination hst⟩
      (by rw [hA_eq, hB_eq, hD_eq]; ring)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩; interval_cases v <;> [left; right] <;> rfl

private lemma neg_eq_self_zmod2_poly (p : (ZMod 2)[X]) : -p = p := by
  rw [← neg_one_mul, show (-1 : (ZMod 2)[X]) = 1 by rw [← map_one Polynomial.C, ← map_neg]; rfl,
    one_mul]

private lemma one_sub_X_sq_zmod2_poly :
    (1 - Polynomial.X ^ 2 : (ZMod 2)[X]) = (Polynomial.X + 1) ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by rw [← map_ofNat Polynomial.C 2]; exact map_zero _
  rw [sub_eq_add_neg, neg_eq_self_zmod2_poly, show (1 + Polynomial.X ^ 2 : (ZMod 2)[X]) =
    Polynomial.X ^ 2 + 2 * Polynomial.X + 1 by rw [h2]; ring]; ring

private lemma X_add_one_ne_zero_zmod2 : (Polynomial.X + 1 : (ZMod 2)[X]) ≠ 0 := fun h0 ↦ by
  have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h0; simp at hc

private lemma X_add_one_dvd_of_eval_one_eq_zero {p : (ZMod 2)[X]} (hp : p.eval 1 = 0) :
    Polynomial.X + 1 ∣ p := by
  have hdvd : Polynomial.X - Polynomial.C (1 : ZMod 2) ∣ p := Polynomial.dvd_iff_isRoot.mpr hp
  rwa [Polynomial.C_1, sub_eq_add_neg, neg_eq_self_zmod2_poly] at hdvd

private lemma zmod2_quad_coprime_descent {A B D P Q : (ZMod 2)[X]} (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) (hA1 : A.eval 1 = 0) (hB1 : B.eval 1 = 0) (hD1 : D.eval 1 = 1)
    (heq : A * P ^ 2 + B * P * Q + D * Q ^ 2 = 0) :
    ∃ Q₁ : (ZMod 2)[X], Q = (Polynomial.X + 1) * Q₁ ∧ Q₁ ≠ 0 ∧ P ≠ 0 ∧ P.eval 1 = 1 ∧
      Q ∣ A ∧ P ∣ D := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hevQ1 : Q.eval 1 = 0 := eq_zero_of_pow_eq_zero (n := 2) <| by
    simpa [hA1, hB1, hD1] using congrArg (Polynomial.eval (1 : ZMod 2)) heq
  obtain ⟨Q₁, hQ_eq⟩ := X_add_one_dvd_of_eval_one_eq_zero hevQ1
  have hevP1 : P.eval 1 = 1 := (zmod2_cases _).resolve_left fun hp0 ↦ by
    have hd0 := Polynomial.natDegree_eq_zero_of_isUnit
      (hcop.isUnit_of_dvd' (X_add_one_dvd_of_eval_one_eq_zero hp0) ⟨Q₁, hQ_eq⟩)
    have hd1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    omega
  exact ⟨Q₁, hQ_eq, fun h0 ↦ hQ (by simp [hQ_eq, h0]),
    fun h0 ↦ one_ne_zero (α := ZMod 2) (by simpa [h0] using hevP1.symm), hevP1,
    (show IsCoprime (P ^ 2) Q from hcop.pow_left).symm.dvd_of_dvd_mul_right
      ⟨-(B * P + D * Q), by linear_combination heq⟩,
    (show IsCoprime P (Q ^ 2) from hcop.pow_right).dvd_of_dvd_mul_right
      ⟨-(A * P + B * Q), by linear_combination heq⟩⟩

private lemma not_isCFinite_of_not_isRational {u : ℕ → ℕ}
    (hnr : ¬ (PowerSeries.mk fun n : ℕ ↦ (u n : ℚ)).IsRational) :
    ¬ LinearRecurrence.IsCFinite fun n : ℕ ↦ (u n : ℤ) := by
  intro hc
  have hq : LinearRecurrence.IsCFinite fun n ↦ (u n : ℚ) := by
    simpa [Function.comp_def] using hc.map (Int.castRingHom ℚ)
  obtain ⟨P, Q, hQ0, hmul⟩ :=
    (LinearRecurrence.exists_isSolution_iff_exists_coeff_zero_eq_one_mul_mk_eq _).mp
      ((LinearRecurrence.isCFinite_iff _).mp hq)
  exact hnr (PowerSeries.isRational_def.mpr
    ⟨P, Q, fun h0 ↦ one_ne_zero (α := ℚ) (by simpa [h0] using hQ0.symm), hmul⟩)

private lemma not_isCFinite_complex_of_not_isRational {u : ℕ → ℕ}
    (hnr : ¬ (PowerSeries.mk fun n : ℕ ↦ (u n : ℚ)).IsRational) :
    ¬ LinearRecurrence.IsCFinite fun n : ℕ ↦ (u n : ℂ) := by
  intro hc
  obtain ⟨P, Q, hQ0, hmul⟩ :=
    (LinearRecurrence.exists_isSolution_iff_exists_coeff_zero_eq_one_mul_mk_eq _).mp
      ((LinearRecurrence.isCFinite_iff _).mp hc)
  have hratC : (PowerSeries.mk fun n : ℕ ↦ (u n : ℂ)).IsRational :=
    PowerSeries.isRational_def.mpr
      ⟨P, Q, fun h0 ↦ one_ne_zero (α := ℂ) (by simpa [h0] using hQ0.symm), hmul⟩
  have hmap : (PowerSeries.mk fun n : ℕ ↦ (u n : ℚ)).map (algebraMap ℚ ℂ) =
      PowerSeries.mk fun n : ℕ ↦ (u n : ℂ) := by
    ext n; simp
  rw [← hmap, PowerSeries.isRational_map_iff] at hratC
  exact hnr hratC

private lemma one_sub_ratFunc_X_sq_ne_zero (K : Type*) [Field K] :
    (1 - RatFunc.X ^ 2 : RatFunc K) ≠ 0 := by
  rw [← map_one (algebraMap K[X] (RatFunc K)), ← RatFunc.algebraMap_X, ← map_pow, ← map_sub]
  exact RatFunc.algebraMap_ne_zero fun h0 ↦ by
    have hc := congrArg (fun p : K[X] ↦ p.coeff 0) h0; simp at hc

/-! ### Transcendence and non-C-finiteness of `h_{1,1}` -/

/-- Quadratic algebraic equation satisfied by `G(X) = H(X) mod 2` in `(ZMod 2)⟦X⟧`:
`(1 - X^2) G(X)^2 + (1 - X^2)^2 G(X) + X = 0`. -/
theorem h11Series_zmod2_algebraic_eq :
    (1 - PowerSeries.X ^ 2) * (h11Series (ZMod 2)) ^ 2 +
        (1 - PowerSeries.X ^ 2) ^ 2 * h11Series (ZMod 2) + PowerSeries.X = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hexp : PowerSeries.expand 2 (by decide) (h11Series (ZMod 2)) = (h11Series (ZMod 2)) ^ 2 := by
    simpa [ZMod.card 2] using FiniteField.PowerSeries.expand_card (h11Series (ZMod 2))
  have hfe := h11Series_functional_eq_cleared (ZMod 2)
  have hneg : ∀ s : (ZMod 2)⟦X⟧, -s = s := fun s ↦ by
    rw [← neg_one_mul, show (-1 : (ZMod 2)⟦X⟧) = 1 by rw [← map_one PowerSeries.C, ← map_neg]; rfl,
      one_mul]
  rwa [hexp, sub_eq_add_neg, hneg ((1 - PowerSeries.X ^ 2) ^ 2 * h11Series (ZMod 2))] at hfe

/-- The bivariate polynomial `P(X, Y) = (1 - X^2) Y^2 + (1 - X^2)^2 Y + X` in `((ZMod 2)[X])[Y]`. -/
noncomputable def h11Mod2Poly : Polynomial (ZMod 2)[X] :=
  Polynomial.C (1 - Polynomial.X ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C ((1 - Polynomial.X ^ 2) ^ 2) * Polynomial.X + Polynomial.C Polynomial.X

/-- Unfolding identity for `h11Mod2Poly`. -/
theorem h11Mod2Poly_def :
    h11Mod2Poly = Polynomial.C (1 - Polynomial.X ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C ((1 - Polynomial.X ^ 2) ^ 2) * Polynomial.X + Polynomial.C Polynomial.X := by
  rw [h11Mod2Poly]

/-- Evaluating `h11Mod2Poly` at `h11Series (ZMod 2)` yields `0` in `(ZMod 2)⟦X⟧`. -/
theorem aeval_h11Series_zmod2_h11Mod2Poly :
    Polynomial.aeval (h11Series (ZMod 2)) h11Mod2Poly = 0 := by
  rw [h11Mod2Poly_def]
  simp only [map_add, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [show algebraMap (ZMod 2)[X] (ZMod 2)⟦X⟧ Polynomial.X = PowerSeries.X from Polynomial.coe_X]
  exact h11Series_zmod2_algebraic_eq

private lemma h11_zmod2_no_coprime_solution (P Q : (ZMod 2)[X]) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) :
    (1 - Polynomial.X ^ 2) * P ^ 2 + (1 - Polynomial.X ^ 2) ^ 2 * P * Q +
      Polynomial.X * Q ^ 2 ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro heq
  obtain ⟨Q₁, hQ_eq, hQ₁_ne, hP_ne, _, hQ_dvd, hP_dvd⟩ :=
    zmod2_quad_coprime_descent hQ hcop (by simp) (by simp) (by simp) heq
  have hX1_ne := X_add_one_ne_zero_zmod2
  have hdegX1 : (Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  rw [one_sub_X_sq_zmod2_poly, hQ_eq, sq] at hQ_dvd
  have hQ₁_deg : Q₁.natDegree ≤ 1 := by
    simpa [hdegX1] using
      Polynomial.natDegree_le_of_dvd ((mul_dvd_mul_iff_left hX1_ne).mp hQ_dvd) hX1_ne
  have hP_deg : P.natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_le_of_dvd hP_dvd Polynomial.X_ne_zero
  rw [one_sub_X_sq_zmod2_poly, hQ_eq] at heq
  have hfac : (Polynomial.X + 1) ^ 2 *
      (P ^ 2 + (Polynomial.X + 1) ^ 3 * P * Q₁ + Polynomial.X * Q₁ ^ 2) = 0 := by
    linear_combination heq
  have heq₁ := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hX1_ne)
  have hmid_eq : (Polynomial.X + 1) ^ 3 * P * Q₁ = P ^ 2 + Polynomial.X * Q₁ ^ 2 := by
    rw [← neg_eq_self_zmod2_poly (P ^ 2 + Polynomial.X * Q₁ ^ 2)]; linear_combination heq₁
  have hlhs_deg : ((Polynomial.X + 1) ^ 3 * P * Q₁).natDegree = 3 + P.natDegree + Q₁.natDegree := by
    rw [Polynomial.natDegree_mul (mul_ne_zero (pow_ne_zero 3 hX1_ne) hP_ne) hQ₁_ne,
      Polynomial.natDegree_mul (pow_ne_zero 3 hX1_ne) hP_ne, Polynomial.natDegree_pow, hdegX1,
      mul_one]
  have hrhs_deg : (P ^ 2 + Polynomial.X * Q₁ ^ 2).natDegree ≤
      max (2 * P.natDegree) (1 + 2 * Q₁.natDegree) :=
    (Polynomial.natDegree_add_le _ _).trans (max_le_max (by rw [Polynomial.natDegree_pow])
      (by rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hQ₁_ne),
            Polynomial.natDegree_X, Polynomial.natDegree_pow]))
  rw [hmid_eq] at hlhs_deg; omega

/-- The polynomial `h11Mod2Poly` is irreducible in `((ZMod 2)[X])[Y]`. -/
theorem irreducible_h11Mod2Poly : Irreducible h11Mod2Poly := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [h11Mod2Poly_def]
  refine irreducible_quadratic_of_no_coprime_root ?_ ⟨1, Polynomial.X, by ring⟩
    h11_zmod2_no_coprime_solution
  rw [one_sub_X_sq_zmod2_poly]; exact pow_ne_zero 2 X_add_one_ne_zero_zmod2

/-- The modulo-`2` generating series `h11Series (ZMod 2)` is not rational over `(ZMod 2)(X)`. -/
theorem not_isRational_h11Series_zmod2 : ¬ (h11Series (ZMod 2)).IsRational := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hrat
  have heq : ((1 - Polynomial.X ^ 2 : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) * (h11Series (ZMod 2)) ^ 2 +
      (((1 - Polynomial.X ^ 2) ^ 2 : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) * h11Series (ZMod 2) +
      ((Polynomial.X : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) = 0 := by
    simpa [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_one, Polynomial.coe_X] using
      h11Series_zmod2_algebraic_eq
  obtain ⟨P, Q, hQ, hcop, _, hpoly, _, _⟩ := hrat.exists_coprime_of_quadratic heq
  exact h11_zmod2_no_coprime_solution P Q hQ hcop hpoly

/-- The rational generating series `h11Series ℚ` is not a rational power series. -/
theorem not_isRational_h11Series_rat : ¬ (h11Series ℚ).IsRational := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hrat; rw [← map_h11Series (Int.castRingHom ℚ)] at hrat
  have hzmod := hrat.map_zmod_of_map_rat 2; rw [map_h11Series] at hzmod
  exact not_isRational_h11Series_zmod2 hzmod

/-- The generating series `h11Series ℚ` in `ℚ⟦X⟧` is transcendental over `ℚ[X]`. -/
theorem transcendental_h11Series_rat : Transcendental ℚ[X] (h11Series ℚ) :=
  PowerSeries.transcendental_of_not_isRational_expand_eq (d := ⟨2, by decide⟩) (by decide)
    (one_sub_ratFunc_X_sq_ne_zero ℚ) h11Series_expand_two_laurent_rat not_isRational_h11Series_rat

/-- The generating series `h11Series ℚ` viewed in `ℚ⸨X⸩` is transcendental over `RatFunc ℚ`. -/
theorem transcendental_h11Series_ratFunc : Transcendental (RatFunc ℚ) (h11Series ℚ : ℚ⸨X⸩) :=
  PowerSeries.transcendental_coe_of_not_isRational_expand_eq (d := ⟨2, by decide⟩) (by decide)
    (one_sub_ratFunc_X_sq_ne_zero ℚ) h11Series_expand_two_laurent_rat not_isRational_h11Series_rat

/-- The complex generating series `h11Series ℂ` viewed in `ℂ⸨X⸩` is transcendental over
`RatFunc ℂ`. -/
theorem transcendental_h11Series_complex_ratFunc :
    Transcendental (RatFunc ℂ) (h11Series ℂ : ℂ⸨X⸩) := by
  have hnotC : ¬ (h11Series ℂ).IsRational := by
    rw [← map_h11Series (algebraMap ℚ ℂ), PowerSeries.isRational_map_iff]
    exact not_isRational_h11Series_rat
  exact PowerSeries.transcendental_coe_of_not_isRational_expand_eq (d := ⟨2, by decide⟩)
    (by decide) (one_sub_ratFunc_X_sq_ne_zero ℂ) (h11Series_expand_two_laurent ℂ) hnotC

/-- The sequence `n ↦ (h_{1,1}(n) : ℤ)` does not satisfy a linear recurrence over `ℤ`. -/
theorem not_isCFinite_h11 : ¬ LinearRecurrence.IsCFinite fun n : ℕ ↦ (metaH 1 1 (n : ℤ) : ℤ) :=
  not_isCFinite_of_not_isRational (h11Series_def ℚ ▸ not_isRational_h11Series_rat)

private lemma not_isRational_h11_two_mul :
    ¬ (PowerSeries.mk fun n : ℕ ↦ (metaH 1 1 (2 * n : ℤ) : ℚ)).IsRational := by
  intro hrat
  set E : ℚ⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ (metaH 1 1 (2 * (n : ℤ)) : ℚ)
  have heq : (((1 - Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * E) = h11Series ℚ := by
    ext n; rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul, map_sub,
      coeff_h11Series]
    rcases n with _ | m
    · simp [E, PowerSeries.coeff_zero_X_mul]
    · rw [PowerSeries.coeff_succ_X_mul]; simp only [E, PowerSeries.coeff_mk]
      rw [show 2 * ((m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 2 by push_cast; ring, h11_two_mul_add_two m]
      push_cast; ring
  exact not_isRational_h11Series_rat (heq ▸ (PowerSeries.isRational_polynomial _).mul hrat)

/-- The even subsequence `n ↦ (h_{1,1}(2n) : ℤ)` does not satisfy a linear recurrence over `ℤ`. -/
theorem not_isCFinite_h11_two_mul :
    ¬ LinearRecurrence.IsCFinite fun n : ℕ ↦ (metaH 1 1 (2 * n : ℤ) : ℤ) :=
  not_isCFinite_of_not_isRational not_isRational_h11_two_mul

/-! ### Transcendence, non-C-finiteness, and mod-`2` automaticity of `h_{1,b}` -/

/-- At `b = 1`, `h1bSeries R 1` coincides with `h11Series R`. -/
@[simp]
theorem h1bSeries_one (R : Type*) [Semiring R] : h1bSeries R 1 = h11Series R := by ext n; simp

/-- The bivariate polynomial
`f_b(X, Y) = X(1 - X^2) Y^2 - (1 - X^2)^2 Y + (b - 1) X(1 - X^2) + 1` in `((ZMod 2)[X])[Y]`. -/
noncomputable def h1bMod2Poly (b : ℕ) : Polynomial (ZMod 2)[X] :=
  Polynomial.C (Polynomial.X * (1 - Polynomial.X ^ 2)) * Polynomial.X ^ 2 -
    Polynomial.C ((1 - Polynomial.X ^ 2) ^ 2) * Polynomial.X +
    Polynomial.C (Polynomial.C ((b : ZMod 2) - 1) * (Polynomial.X * (1 - Polynomial.X ^ 2)) + 1)

/-- Unfolding identity for `h1bMod2Poly`. -/
theorem h1bMod2Poly_def (b : ℕ) :
    h1bMod2Poly b = Polynomial.C (Polynomial.X * (1 - Polynomial.X ^ 2)) * Polynomial.X ^ 2 -
      Polynomial.C ((1 - Polynomial.X ^ 2) ^ 2) * Polynomial.X +
      Polynomial.C
        (Polynomial.C ((b : ZMod 2) - 1) * (Polynomial.X * (1 - Polynomial.X ^ 2)) + 1) := by
  rw [h1bMod2Poly]

/-- For `b ≥ 2`, evaluating `h1bMod2Poly b` at `h1bMod2Series b` yields `0` in `(ZMod 2)⟦X⟧`. -/
theorem aeval_h1bMod2Series_h1bMod2Poly {b : ℕ} (hb : 2 ≤ b) :
    Polynomial.aeval (h1bMod2Series b) (h1bMod2Poly b) = 0 := by
  rw [h1bMod2Poly_def, ← Nat.cast_one (R := ZMod 2), ← Nat.cast_sub (by omega : 1 ≤ b)]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
  rw [show algebraMap (ZMod 2)[X] (ZMod 2)⟦X⟧ Polynomial.X = PowerSeries.X from Polynomial.coe_X,
    show algebraMap (ZMod 2)[X] (ZMod 2)⟦X⟧ (Polynomial.C ((b - 1 : ℕ) : ZMod 2)) =
      PowerSeries.C ((b - 1 : ℕ) : ZMod 2) from Polynomial.coe_C _]
  have halg := h1bMod2Series_algebraic_eq hb
  rw [Algebra.smul_def, PowerSeries.algebraMap_eq] at halg; linear_combination halg

private lemma eq_one_or_X_of_dvd_X_zmod2 {q : (ZMod 2)[X]} (hev1 : q.eval 1 = 1)
    (hdvd : q ∣ Polynomial.X) : q = 1 ∨ q = Polynomial.X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := hdvd
  have ht1 : t.eval 1 = 1 := by
    have h := congrArg (Polynomial.eval 1) ht
    simp only [Polynomial.eval_X, Polynomial.eval_mul, hev1, one_mul] at h; exact h.symm
  have hdeg : q.natDegree + t.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul (fun h ↦ Polynomial.X_ne_zero (by rw [ht, h, zero_mul]))
      (fun h ↦ Polynomial.X_ne_zero (by rw [ht, h, mul_zero])), ← ht, Polynomial.natDegree_X]
  rcases (by omega : q.natDegree = 0 ∨ t.natDegree = 0) with hq0 | ht0
  · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hq0] at hev1 ⊢
    rw [Polynomial.eval_C] at hev1; rw [hev1, map_one]
  · right; rw [Polynomial.eq_C_of_natDegree_eq_zero ht0] at ht1 ht
    rw [Polynomial.eval_C] at ht1; rw [ht1, map_one, mul_one] at ht; exact ht.symm

private lemma not_natDegree_eq_one_of_eval_zero_one {s : (ZMod 2)[X]} (hs0 : s.eval 0 = 1)
    (hs1 : s.eval 1 = 1) : s.natDegree ≠ 1 := fun hs ↦ by
  have hslin := poly_eq_C_mul_X_add_C hs.le
  have hs_lead : s.coeff 1 ≠ 0 := by
    have := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 : s = 0 ↦ by simp [h0] at hs)
    rwa [Polynomial.leadingCoeff, hs] at this
  rw [hslin, (zmod2_cases _).resolve_left hs_lead] at hs0 hs1
  simp only [map_one, one_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    zero_add] at hs0 hs1
  exact one_ne_zero (α := ZMod 2) (hs0 ▸ hs1).symm

private lemma no_factor_add_eq_X_add_one_cube (c : ZMod 2) (U V : (ZMod 2)[X])
    (hUV : U * V = Polynomial.C c * (Polynomial.X * (1 - Polynomial.X ^ 2)) + 1) :
    Polynomial.X * U + V ≠ (Polynomial.X + 1) ^ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hsum
  set D : (ZMod 2)[X] := Polynomial.C c * (Polynomial.X * (1 - Polynomial.X ^ 2)) + 1
  have hev : ∀ x : ZMod 2, U.eval x = 1 ∧ V.eval x = 1 := fun x ↦ by
    have hx : U.eval x * V.eval x = 1 := by
      have h := congrArg (Polynomial.eval x) hUV
      rcases zmod2_cases x with rfl | rfl <;> simpa [D] using h
    exact ⟨(zmod2_cases _).resolve_left fun h ↦ by simp [h] at hx,
      (zmod2_cases _).resolve_left fun h ↦ by simp [h] at hx⟩
  have hU_ne : U ≠ 0 := fun h ↦ one_ne_zero (α := ZMod 2) (by simpa [h] using (hev 0).1.symm)
  have hV_ne : V ≠ 0 := fun h ↦ one_ne_zero (α := ZMod 2) (by simpa [h] using (hev 0).2.symm)
  have hD_deg : D.natDegree ≤ 3 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    have hDc : D = -Polynomial.C c * Polynomial.X ^ 3 + Polynomial.C c * Polynomial.X + 1 := by
      dsimp only [D]; ring
    rcases n with _ | _ | _ | _ | k <;> [omega; omega; omega; omega;
      simp [hDc, Polynomial.coeff_one]]
  have hdeg_sum := (Polynomial.natDegree_mul hU_ne hV_ne).symm.trans (congrArg (·.natDegree) hUV)
  have hU_nu1 := not_natDegree_eq_one_of_eval_zero_one (hev 0).1 (hev 1).1
  have hV_nu1 := not_natDegree_eq_one_of_eval_zero_one (hev 0).2 (hev 1).2
  have hcube : (Polynomial.X + 1 : (ZMod 2)[X]) ^ 3 = Polynomial.X ^ 3 +
      Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X + 1 := by
    simp only [map_ofNat]; ring
  rcases (by omega : U.natDegree = 0 ∨ V.natDegree = 0) with hU0 | hV0
  · have hU1 : U = 1 := by
      have h0 := (hev 0).1; rw [Polynomial.eq_C_of_natDegree_eq_zero hU0] at h0 ⊢
      simpa using congrArg Polynomial.C h0
    rw [hU1, one_mul] at hUV; rw [hU1, mul_one, hUV, hcube] at hsum
    have hc2 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) (hsum.symm.trans
      (by simp only [D, map_add, map_one]; ring : Polynomial.X + D =
        -Polynomial.C c * Polynomial.X ^ 3 + Polynomial.C (c + 1) * Polynomial.X + 1))
    have hc2' : (3 : ZMod 2) = 0 := by simpa [Polynomial.coeff_one] using hc2
    exact one_ne_zero (α := ZMod 2) hc2'
  · have hV1 : V = 1 := by
      have h0 := (hev 0).2; rw [Polynomial.eq_C_of_natDegree_eq_zero hV0] at h0 ⊢
      simpa using congrArg Polynomial.C h0
    rw [hV1, mul_one] at hUV; rw [hV1, hUV, hcube] at hsum
    have hX1 : Polynomial.X * D + 1 = -Polynomial.C c * Polynomial.X ^ 4 +
        Polynomial.C c * Polynomial.X ^ 2 + Polynomial.X + 1 := by dsimp only [D]; ring
    have hc3 := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 3) (hsum.symm.trans hX1)
    simp [Polynomial.coeff_X, Polynomial.coeff_one] at hc3

private lemma h1b_zmod2_no_coprime_solution (c : ZMod 2) (P Q : (ZMod 2)[X]) (hQ : Q ≠ 0)
    (hcop : IsCoprime P Q) :
    Polynomial.X * (1 - Polynomial.X ^ 2) * P ^ 2 - (1 - Polynomial.X ^ 2) ^ 2 * P * Q +
      (Polynomial.C c * (Polynomial.X * (1 - Polynomial.X ^ 2)) + 1) * Q ^ 2 ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro heq
  set A : (ZMod 2)[X] := Polynomial.X * (1 - Polynomial.X ^ 2)
  set D : (ZMod 2)[X] := Polynomial.C c * (Polynomial.X * (1 - Polynomial.X ^ 2)) + 1
  have heq' : A * P ^ 2 + -((1 - Polynomial.X ^ 2) ^ 2) * P * Q + D * Q ^ 2 = 0 := by
    dsimp only [A, D]; linear_combination heq
  obtain ⟨Q₁, hQ_eq, _, hP_ne, hevP1, hQ_dvd, ⟨R, hD_eq⟩⟩ :=
    zmod2_quad_coprime_descent hQ hcop (by simp [A]) (by simp) (by simp [D]) heq'
  have hX1_ne := X_add_one_ne_zero_zmod2
  have hA_eq : A = Polynomial.X * (Polynomial.X + 1) ^ 2 := by
    dsimp only [A]; rw [one_sub_X_sq_zmod2_poly]
  have hfac : (Polynomial.X + 1) ^ 2 *
      (Polynomial.X * P ^ 2 + (Polynomial.X + 1) ^ 3 * P * Q₁ + D * Q₁ ^ 2) = 0 := by
    rw [hA_eq, show -((1 - Polynomial.X ^ 2 : (ZMod 2)[X]) ^ 2) = (Polynomial.X + 1) ^ 4 by
        rw [neg_eq_self_zmod2_poly, one_sub_X_sq_zmod2_poly]; ring, hQ_eq] at heq'
    linear_combination heq'
  have heq₁ := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hX1_ne)
  have hevQ₁ : Q₁.eval 1 = 1 := (zmod2_cases _).resolve_left fun hq0 ↦ by
    simpa [hevP1, hq0] using congrArg (Polynomial.eval (1 : ZMod 2)) heq₁
  have hQ₁_dvd_prod : Q₁ ∣ (Polynomial.X + 1) * Polynomial.X := by
    rw [hQ_eq, hA_eq, show (Polynomial.X : (ZMod 2)[X]) * (Polynomial.X + 1) ^ 2 =
      (Polynomial.X + 1) * ((Polynomial.X + 1) * Polynomial.X) by ring] at hQ_dvd
    exact (mul_dvd_mul_iff_left hX1_ne).mp hQ_dvd
  have hcop_Q₁ : IsCoprime Q₁ (Polynomial.X + 1) := by
    obtain ⟨t, ht⟩ := X_add_one_dvd_of_eval_one_eq_zero (p := Q₁ - 1) (by simp [hevQ₁])
    exact ⟨1, -t, by linear_combination ht⟩
  rcases eq_one_or_X_of_dvd_X_zmod2 hevQ₁ (hcop_Q₁.dvd_of_dvd_mul_left hQ₁_dvd_prod) with rfl | rfl
  · rw [hD_eq] at heq₁
    have hm : P * (Polynomial.X * P + R + (Polynomial.X + 1) ^ 3) = 0 := by linear_combination heq₁
    refine no_factor_add_eq_X_add_one_cube c P R hD_eq.symm ?_
    rw [← neg_eq_self_zmod2_poly ((Polynomial.X + 1) ^ 3)]
    linear_combination (mul_eq_zero.mp hm).resolve_left hP_ne
  · rw [hD_eq] at heq₁
    have hm : (P * Polynomial.X) * (Polynomial.X * R + P + (Polynomial.X + 1) ^ 3) = 0 := by
      linear_combination heq₁
    refine no_factor_add_eq_X_add_one_cube c R P (mul_comm R P ▸ hD_eq.symm) ?_
    rw [← neg_eq_self_zmod2_poly ((Polynomial.X + 1) ^ 3)]
    linear_combination (mul_eq_zero.mp hm).resolve_left (mul_ne_zero hP_ne Polynomial.X_ne_zero)

/-- For every `b : ℕ`, the polynomial `h1bMod2Poly b` is irreducible in `((ZMod 2)[X])[Y]`. -/
theorem irreducible_h1bMod2Poly (b : ℕ) : Irreducible (h1bMod2Poly b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set c : ZMod 2 := (b : ZMod 2) - 1
  rw [show h1bMod2Poly b =
      Polynomial.C (Polynomial.X * (1 - Polynomial.X ^ 2)) * Polynomial.X ^ 2 +
        Polynomial.C (-((1 - Polynomial.X ^ 2) ^ 2)) * Polynomial.X +
        Polynomial.C (Polynomial.C c * (Polynomial.X * (1 - Polynomial.X ^ 2)) + 1) by
    rw [h1bMod2Poly_def, map_neg]; ring]
  refine irreducible_quadratic_of_no_coprime_root ?_ ⟨-Polynomial.C c, 1, by ring⟩ fun P Q hQ hc ↦
    by simpa [sub_eq_add_neg, mul_assoc] using h1b_zmod2_no_coprime_solution c P Q hQ hc
  rw [one_sub_X_sq_zmod2_poly]
  exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 X_add_one_ne_zero_zmod2)

/-- For `b ≥ 2`, the modulo-`2` series `h1bMod2Series b` is not rational over `(ZMod 2)(X)`. -/
theorem not_isRational_h1bMod2Series {b : ℕ} (hb : 2 ≤ b) : ¬ (h1bMod2Series b).IsRational := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hrat; set c : ZMod 2 := (b : ZMod 2) - 1
  have hc_eq : ((b - 1 : ℕ) : ZMod 2) = c := by
    dsimp only [c]; rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
  have heq : ((Polynomial.X * (1 - Polynomial.X ^ 2) : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) *
        (h1bMod2Series b) ^ 2 +
      ((-((1 - Polynomial.X ^ 2) ^ 2) : (ZMod 2)[X]) : (ZMod 2)⟦X⟧) * h1bMod2Series b +
      ((Polynomial.C c * (Polynomial.X * (1 - Polynomial.X ^ 2)) + 1 :
        (ZMod 2)[X]) : (ZMod 2)⟦X⟧) = 0 := by
    have halg := h1bMod2Series_algebraic_eq hb
    rw [hc_eq, Algebra.smul_def, PowerSeries.algebraMap_eq] at halg; push_cast
    linear_combination halg
  obtain ⟨P, Q, hQ, hcop, _, hpoly, _, _⟩ := hrat.exists_coprime_of_quadratic heq
  exact h1b_zmod2_no_coprime_solution c P Q hQ hcop (by linear_combination hpoly)

/-- For `b ≥ 2`, the rational generating series `h1bSeries ℚ b` is not rational. -/
theorem not_isRational_h1bSeries_rat {b : ℕ} (hb : 2 ≤ b) : ¬ (h1bSeries ℚ b).IsRational := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hrat; rw [← map_h1bSeries (Int.castRingHom ℚ) b] at hrat
  have hzmod := hrat.map_zmod_of_map_rat 2; rw [← h1bMod2Series_def] at hzmod
  exact not_isRational_h1bMod2Series hb hzmod

private lemma expand_two_h1bSeries_mahler_form (K : Type*) [Field K] {b : ℕ} (hb : 2 ≤ b) :
    (PowerSeries.expand 2 two_ne_zero (h1bSeries K b) : K⸨X⸩) =
      algebraMap (RatFunc K) K⸨X⸩ ((1 - RatFunc.X ^ 2) / RatFunc.X) * (h1bSeries K b : K⸨X⸩) +
        algebraMap (RatFunc K) K⸨X⸩
          ((1 - (b : RatFunc K)) - 1 / (RatFunc.X * (1 - RatFunc.X ^ 2))) := by
  have hrx : algebraMap (RatFunc K) K⸨X⸩ RatFunc.X = ((PowerSeries.X : K⟦X⟧) : K⸨X⸩) := by
    change ((RatFunc.X : RatFunc K) : K⸨X⸩) = ((PowerSeries.X : K⟦X⟧) : K⸨X⸩)
    rw [RatFunc.coe_X, PowerSeries.coe_X]
  simp only [map_sub, map_div₀, map_mul, map_pow, map_one, map_natCast, hrx]
  linear_combination expand_two_h1bSeries_laurent_eq K hb

/-- For `b ≥ 2`, `h1bSeries ℚ b` in `ℚ⟦X⟧` is transcendental over `ℚ[X]`. -/
theorem transcendental_h1bSeries_rat {b : ℕ} (hb : 2 ≤ b) : Transcendental ℚ[X] (h1bSeries ℚ b) :=
  PowerSeries.transcendental_of_not_isRational_expand_eq (d := ⟨2, by decide⟩) (by decide)
    (div_ne_zero (one_sub_ratFunc_X_sq_ne_zero ℚ) RatFunc.X_ne_zero)
    (expand_two_h1bSeries_mahler_form ℚ hb) (not_isRational_h1bSeries_rat hb)

/-- For `b ≥ 1`, `h1bSeries ℚ b` viewed in `ℚ⸨X⸩` is transcendental over `RatFunc ℚ`. -/
theorem transcendental_h1bSeries_ratFunc_of_pos {b : ℕ} (hb : 1 ≤ b) :
    Transcendental (RatFunc ℚ) (h1bSeries ℚ b : ℚ⸨X⸩) := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simpa using transcendental_h11Series_ratFunc
  · exact PowerSeries.transcendental_coe_of_not_isRational_expand_eq (d := ⟨2, by decide⟩)
      (by decide) (div_ne_zero (one_sub_ratFunc_X_sq_ne_zero ℚ) RatFunc.X_ne_zero)
      (expand_two_h1bSeries_mahler_form ℚ hb2) (not_isRational_h1bSeries_rat hb2)

/-- For `b ≥ 1`, `h1bSeries ℂ b` viewed in `ℂ⸨X⸩` is transcendental over `RatFunc ℂ`. -/
theorem transcendental_h1bSeries_complex_ratFunc {b : ℕ} (hb : 1 ≤ b) :
    Transcendental (RatFunc ℂ) (h1bSeries ℂ b : ℂ⸨X⸩) := by
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simpa using transcendental_h11Series_complex_ratFunc
  · have hnotC : ¬ (h1bSeries ℂ b).IsRational := by
      rw [← map_h1bSeries (algebraMap ℚ ℂ) b, PowerSeries.isRational_map_iff]
      exact not_isRational_h1bSeries_rat hb2
    exact PowerSeries.transcendental_coe_of_not_isRational_expand_eq (d := ⟨2, by decide⟩)
      (by decide) (div_ne_zero (one_sub_ratFunc_X_sq_ne_zero ℂ) RatFunc.X_ne_zero)
      (expand_two_h1bSeries_mahler_form ℂ hb2) hnotC

/-- For `b ≥ 1`, `n ↦ (h_{1,b}(n) : ℤ)` does not satisfy a linear recurrence over `ℤ`. -/
theorem not_isCFinite_h1b {b : ℕ} (hb : 1 ≤ b) :
    ¬ LinearRecurrence.IsCFinite fun n : ℕ ↦ (metaH 1 b (n : ℤ) : ℤ) := by
  have hnr : ¬ (h1bSeries ℚ b).IsRational := by
    rcases eq_or_lt_of_le hb with rfl | hb2
    · simpa using not_isRational_h11Series_rat
    · exact not_isRational_h1bSeries_rat hb2
  exact not_isCFinite_of_not_isRational (h1bSeries_def ℚ b ▸ hnr)

/-- For `b ≥ 2`, `n ↦ (h_{1,b}(2n + 1) : ℤ)` does not satisfy a linear recurrence over `ℤ`. -/
theorem not_isCFinite_h1b_odd {b : ℕ} (hb : 2 ≤ b) :
    ¬ LinearRecurrence.IsCFinite fun n : ℕ ↦ (metaH 1 b (2 * n + 1 : ℤ) : ℤ) := by
  refine not_isCFinite_of_not_isRational (u := fun n ↦ metaH 1 b (2 * (n : ℤ) + 1)) fun hr ↦ ?_
  set O : ℚ⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ (metaH 1 b (2 * (n : ℤ) + 1) : ℚ)
  have heq : (((1 - Polynomial.X : ℚ[X]) : ℚ⟦X⟧) * O) - PowerSeries.C ((b : ℚ) - 1) =
      h1bSeries ℚ b := by
    ext n; rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, sub_mul, one_mul, map_sub,
      map_sub, coeff_h1bSeries]
    rcases n with _ | m
    · simp only [O, PowerSeries.coeff_mk, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_C,
        Int.ofNat_zero, mul_zero, zero_add, metaH_one, metaH_zero, Nat.cast_one]; ring
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m),
        sub_zero]; simp only [O, PowerSeries.coeff_mk]
      rw [show 2 * ((m + 1 : ℕ) : ℤ) + 1 = 2 * (m : ℤ) + 3 by push_cast; ring,
        h1b_two_mul_add_three_rec hb m]; push_cast; ring
  exact not_isRational_h1bSeries_rat hb
    (heq ▸ ((PowerSeries.isRational_polynomial _).mul hr).sub (PowerSeries.isRational_C _))

/-- For `b ≥ 1`, `n ↦ (h_{1,b}(n) : ZMod 2)` is `2`-automatic by Christol's theorem. -/
theorem isAutomatic_h1bMod2 {b : ℕ} (hb : 1 ≤ b) :
    TauCeti.IsAutomatic 2 fun n : ℕ ↦ (metaH 1 b (n : ℤ) : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have halg : IsAlgebraic (ZMod 2)[X] (h1bSeries (ZMod 2) b) := by
    rcases eq_or_lt_of_le hb with rfl | hb2
    · rw [h1bSeries_one]
      exact ⟨h11Mod2Poly, irreducible_h11Mod2Poly.ne_zero, aeval_h11Series_zmod2_h11Mod2Poly⟩
    · rw [← h1bMod2Series_eq_h1bSeries]
      exact ⟨h1bMod2Poly b, (irreducible_h1bMod2Poly b).ne_zero,
        aeval_h1bMod2Series_h1bMod2Poly hb2⟩
  simpa [coeff_h1bSeries] using
    (PowerSeries.isAlgebraic_iff_isAutomatic_char_coeff (K := ZMod 2) 2).mp halg

/-- For `b ≥ 1`, the `ℕ`-valued parity sequence `n ↦ h_{1,b}(n) % 2` is `2`-automatic. -/
theorem isAutomatic_h1b_mod_two {b : ℕ} (hb : 1 ≤ b) :
    TauCeti.IsAutomatic 2 fun n : ℕ ↦ metaH 1 b (n : ℤ) % 2 := by
  simpa [ZMod.val_natCast] using (isAutomatic_h1bMod2 hb).map ZMod.val

/-! ### Resolution of `MainQuestionProp` and open-question implications -/

private lemma eq_on_int_of_neg_of_strong {f g : ℤ → ℕ} (hneg : ∀ n < 0, f n = g n)
    (hstep : ∀ m : ℕ, (∀ z : ℤ, z < m → f z = g z) → f m = g m) (n : ℤ) : f n = g n := by
  have hnat : ∀ m : ℕ, f m = g m := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
    exact hstep m fun z hz ↦ by
      rcases lt_or_ge z 0 with h | h
      · exact hneg z h
      · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact ih r (by omega)
  rcases lt_or_ge n 0 with hn | hn
  · exact hneg n hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn; exact hnat m

/-- Realization of `metaH a b` as an instance of `metaUV 1 2 a _ 2` for all `n : ℤ`. -/
theorem metaH_eq_metaUV (a b : ℕ) (n : ℤ) :
    metaH a b n = metaUV 1 2 a (fun i ↦ if i = 0 then a else b) 2 n :=
  eq_on_int_of_neg_of_strong
    (fun z hz ↦ by rw [metaH_of_le_zero a b hz.le, metaUV_of_neg 1 2 a _ 2 hz])
    (fun m ihz ↦ by
      rcases m with _ | _ | k
      · rw [Int.ofNat_zero, metaH_zero, metaUV_of_nonneg_lt 1 2 a _ 2 le_rfl (by omega)]; simp
      · rw [Nat.cast_one, metaH_one, metaUV_of_nonneg_lt 1 2 a _ 2 (by omega) (by omega)]; simp
      · rw [metaH_gt_one a b (by omega), metaUV_ge le_rfl (by omega) a _ (by omega) (by omega)
          (by omega), Nat.cast_one, Nat.cast_ofNat, ihz _ (by omega), ihz _ (by omega)]
        have : 1 ≤ max 1 (metaUV 1 2 a (fun i ↦ if i = 0 then a else b) 2 (k + 1 : ℤ)) :=
          le_max_left _ _
        rw [show ((k + 2 : ℕ) : ℤ) - 1 = (k + 1 : ℤ) by omega, ihz _ (by omega)]) n

/-- For `1 ≤ a` and `1 ≤ b`, `n ↦ h_{a,b}(n)` is a `(u, v)` meta-Fibonacci sequence. -/
theorem isUVMetaFibonacci_metaH {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsUVMetaFibonacci fun n : ℕ ↦ metaH a b (n : ℤ) :=
  (isUVMetaFibonacci_iff _).mpr ⟨1, 2, a, fun i ↦ if i = 0 then a else b, 2, le_rfl, by omega,
    by omega, fun i _ ↦ by dsimp only; split_ifs <;> assumption,
    fun _ _ ↦ by rw [← metaH_eq_metaUV]; exact metaH_pos ha hb _,
    fun n ↦ metaH_eq_metaUV a b n⟩

/-- Realization of `metaG a b` as an instance of `metaUV 1 2 0 _ 2` for all `n : ℤ`. -/
theorem metaG_eq_metaUV (a b : ℕ) (n : ℤ) :
    metaG a b n = metaUV 1 2 0 (fun i ↦ if i = 0 then a else b) 2 n :=
  eq_on_int_of_neg_of_strong
    (fun z hz ↦ by rw [metaG_of_neg a b hz, metaUV_of_neg 1 2 0 _ 2 hz])
    (fun m ihz ↦ by
      rcases m with _ | _ | k
      · rw [Int.ofNat_zero, metaG_zero, metaUV_of_nonneg_lt 1 2 0 _ 2 le_rfl (by omega)]; simp
      · rw [Nat.cast_one, metaG_one, metaUV_of_nonneg_lt 1 2 0 _ 2 (by omega) (by omega)]; simp
      · rw [metaG_gt_one a b (by omega), metaUV_ge le_rfl (by omega) 0 _ (by omega) (by omega)
          (by omega), Nat.cast_one, Nat.cast_ofNat, ihz _ (by omega), ihz _ (by omega)]
        have : 1 ≤ max 1 (metaUV 1 2 0 (fun i ↦ if i = 0 then a else b) 2 (k + 1 : ℤ)) :=
          le_max_left _ _
        rw [show ((k + 2 : ℕ) : ℤ) - 1 = (k + 1 : ℤ) by omega, ihz _ (by omega)]) n

/-- For `1 ≤ a` and `1 ≤ b`, `n ↦ g_{a,b}(n)` is a `(u, v)` meta-Fibonacci sequence. -/
theorem isUVMetaFibonacci_metaG {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IsUVMetaFibonacci fun n : ℕ ↦ metaG a b (n : ℤ) :=
  (isUVMetaFibonacci_iff _).mpr ⟨1, 2, 0, fun i ↦ if i = 0 then a else b, 2, le_rfl, by omega,
    by omega, fun i _ ↦ by dsimp only; split_ifs <;> assumption,
    fun n hn ↦ by rw [← metaG_eq_metaUV]; exact metaG_pos ha hb (by omega),
    fun n ↦ metaG_eq_metaUV a b n⟩

/-- For `b ≥ 2`, the odd subsequence `n ↦ h_{1,b}(2n + 1)` is not slow. -/
theorem not_isSlow_h1b_odd {b : ℕ} (hb : 2 ≤ b) :
    ¬ IsSlow fun n : ℕ ↦ metaH 1 b (2 * n + 1 : ℤ) := by
  intro hslow; have hstep := ((isSlow_iff _).mp hslow 0).2
  have h1 : metaH 1 b (2 * (0 : ℕ) + 1 : ℤ) = b := by simp
  have h3 : metaH 1 b (2 * ((0 + 1 : ℕ) : ℤ) + 1) = 2 * b := by
    simpa [two_mul] using h1b_two_mul_add_three_rec hb 0
  rw [h1, h3] at hstep; omega

/-- Every sequence `n ↦ h_{1,b}(n)` with `b ≥ 1` is a `(u, v)` meta-Fibonacci sequence whose
modulo-`2` reduction is `2`-automatic, yet possesses an arithmetic-progression subsequence that is
neither C-finite, nor slow, nor `k`-regular for any `k ≥ 2`. -/
theorem h1b_satisfies_mainQuestion {b : ℕ} (hb : 1 ≤ b) :
    IsUVMetaFibonacci (fun n : ℕ ↦ metaH 1 b (n : ℤ)) ∧
      TauCeti.IsAutomatic 2 (fun n : ℕ ↦ (metaH 1 b (n : ℤ) : ZMod 2)) ∧
      ∃ d e : ℕ, 1 ≤ d ∧
        ¬ LinearRecurrence.IsCFinite (fun n : ℕ ↦ (metaH 1 b (d * n + e : ℤ) : ℤ)) ∧
        ¬ IsSlow (fun n : ℕ ↦ metaH 1 b (d * n + e : ℤ)) ∧
        ∀ k : ℕ, 2 ≤ k →
          ¬ TauCeti.IsKRegular ℤ k (fun n : ℕ ↦ (metaH 1 b (d * n + e : ℤ) : ℤ)) := by
  refine ⟨isUVMetaFibonacci_metaH le_rfl hb, isAutomatic_h1bMod2 hb, ?_⟩
  rcases eq_or_lt_of_le hb with rfl | hb2
  · refine ⟨2, 0, by omega, by simpa using not_isCFinite_h11_two_mul,
      by simpa using not_isSlow_h11_two_mul, ?_⟩
    exact fun k hk ↦ by simpa using not_isKRegular_h11_two_mul hk
  · exact ⟨2, 1, by omega, by simpa using not_isCFinite_h1b_odd hb2,
      by simpa using not_isSlow_h1b_odd hb2,
      fun k hk ↦ by simpa using not_isKRegular_h1b_odd hb2 hk⟩

/-- Affirmative resolution of `MainQuestionProp`: there exists a `(u, v)` meta-Fibonacci sequence
with an arithmetic-progression subsequence that is neither C-finite nor slow. -/
theorem mainQuestionProp_holds : MainQuestionProp := by
  rw [mainQuestionProp_def]
  exact ⟨fun n : ℕ ↦ metaH 1 1 (n : ℤ), isUVMetaFibonacci_metaH le_rfl le_rfl, 2, 0, by omega,
    by simpa [add_zero, Nat.cast_mul, Nat.cast_ofNat] using
      not_isCFinite_complex_of_not_isRational not_isRational_h11_two_mul,
    by simpa using not_isSlow_h11_two_mul⟩

/-- Singleton-list specialization: `metaMultiUV [u₀] [v₀] c init k` agrees identically with
`metaUV u₀ v₀ c init k` whenever `1 ≤ u₀`, `1 ≤ v₀`, and `1 ≤ k`. -/
theorem metaMultiUV_singleton {u₀ v₀ : ℕ} (hu : 1 ≤ u₀) (hv : 1 ≤ v₀) (c : ℕ) (init : ℕ → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (n : ℤ) :
    metaMultiUV [u₀] [v₀] c init k n = metaUV u₀ v₀ c init k n :=
  eq_on_int_of_neg_of_strong
    (fun z hz ↦ by rw [metaMultiUV_of_neg _ _ _ _ _ hz, metaUV_of_neg _ _ _ _ _ hz])
    (fun m ihz ↦ by
      by_cases hmk : m < k
      · rw [metaMultiUV_of_nonneg_lt _ _ _ _ _ (by omega) (by omega),
          metaUV_of_nonneg_lt _ _ _ _ _ (by omega) (by omega)]
      · rw [metaMultiUV_ge (by simp [hu]) (by simp [hv]) c init hk (by omega) (by omega),
          metaUV_ge hu hv c init hk (by omega) (by omega)]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [ihz ((m : ℤ) - u₀) (by omega), ihz ((m : ℤ) - v₀) (by omega)]
        have : 1 ≤ max 1 (metaUV u₀ v₀ c init k ((m : ℤ) - u₀)) := le_max_left _ _
        rw [ihz ((m : ℤ) - ((max 1 (metaUV u₀ v₀ c init k ((m : ℤ) - u₀)) : ℕ) : ℤ)) (by omega)]) n

/-- An affirmative answer to `BinSubseqMetaQuestionProp` implies an affirmative answer to the
multi-term generalization `BinSubseqMultiMetaQuestionProp`. -/
theorem binSubseqMetaQuestionProp_imp_binSubseqMultiMetaQuestionProp :
    BinSubseqMetaQuestionProp → BinSubseqMultiMetaQuestionProp := by
  rw [binSubseqMetaQuestionProp_def, binSubseqMultiMetaQuestionProp_def]
  rintro ⟨f, hmeta, d, e, hd, hbin⟩
  obtain ⟨u₀, v₀, c, init, k, hu, hv, hk, hinit, hpos, hf⟩ := (isUVMetaFibonacci_iff f).mp hmeta
  refine ⟨[u₀], [v₀], c, init, k, d, e, by simp, by simp, by simp [hu], by simp [hv], hk, hinit,
    fun n hn i hi ↦ ?_, hd, fun n ↦ ?_⟩
  · obtain rfl : i = u₀ := by simpa using hi
    rw [metaMultiUV_singleton hu hv c init hk]
    exact hpos n hn
  · rw [hbin n, hf (d * n + e), ← metaMultiUV_singleton hu hv c init hk]; push_cast; rfl

private lemma metaH_sub_one_eq_metaUV {b : ℕ} (hb : 1 ≤ b) (n : ℤ) :
    metaH 1 b (n - 1) = metaUV 1 2 1 (fun i ↦ if i < 2 then 1 else b) 3 n :=
  eq_on_int_of_neg_of_strong (f := fun z ↦ metaH 1 b (z - 1))
    (fun z hz ↦ by rw [metaH_of_le_zero 1 b (by omega), metaUV_of_neg 1 2 1 _ 3 hz])
    (fun m ihz ↦ by
      rcases m with _ | _ | _ | k
      · rw [Int.ofNat_zero, metaH_of_le_zero 1 b (by omega),
          metaUV_of_nonneg_lt 1 2 1 _ 3 le_rfl (by omega)]; simp
      · rw [show ((1 : ℕ) : ℤ) - 1 = 0 by omega, metaH_zero,
          metaUV_of_nonneg_lt 1 2 1 _ 3 (by omega) (by omega)]; simp
      · rw [show ((2 : ℕ) : ℤ) - 1 = 1 by omega, metaH_one,
          metaUV_of_nonneg_lt 1 2 1 _ 3 (by omega) (by omega)]; simp
      · rw [metaH_rec le_rfl hb (by omega : 1 < ((k + 3 : ℕ) : ℤ) - 1),
          metaUV_ge le_rfl (by omega) 1 _ (by omega) (by omega) (by omega), Nat.cast_one,
          Nat.cast_ofNat]
        have hu1 := ihz (k + 2 : ℤ) (by omega)
        have hpos : 1 ≤ metaUV 1 2 1 (fun i ↦ if i < 2 then 1 else b) 3 (k + 2 : ℤ) := by
          rw [← hu1]; exact metaH_pos le_rfl hb _
        have hsub : ((k + 3 : ℕ) : ℤ) - 1 = (k + 2 : ℤ) := by omega
        rw [hsub, hu1, max_eq_right hpos]
        have hsub1 : (k + 2 : ℤ) -
            (metaUV 1 2 1 (fun i ↦ if i < 2 then 1 else b) 3 (k + 2 : ℤ) : ℤ) =
            (((k + 1 + 1 + 1 : ℕ) : ℤ) -
              (metaUV 1 2 1 (fun i ↦ if i < 2 then 1 else b) 3 (k + 2 : ℤ) : ℤ)) - 1 := by
          omega
        have hsub2 : (k + 2 : ℤ) - 2 = (((k + 1 + 1 + 1 : ℕ) : ℤ) - 2) - 1 := by omega
        rw [hsub1, ihz _ (by omega), hsub2, ihz _ (by omega)]) n

private lemma isUVMetaFibonacci_metaH_sub_one {b : ℕ} (hb : 1 ≤ b) :
    IsUVMetaFibonacci fun n : ℕ ↦ metaH 1 b ((n : ℤ) - 1) :=
  (isUVMetaFibonacci_iff _).mpr ⟨1, 2, 1, fun i ↦ if i < 2 then 1 else b, 3, le_rfl, by omega,
    by omega, fun i _ ↦ by dsimp only; split_ifs <;> [exact le_rfl; exact hb],
    fun _ _ ↦ by rw [← metaH_sub_one_eq_metaUV hb]; exact metaH_pos le_rfl hb _,
    fun n ↦ metaH_sub_one_eq_metaUV hb (n : ℤ)⟩

private def zeroFixSeq (a n : ℕ) : ℕ :=
  metaUV 1 2 0 (fun i ↦ if i = 0 then a else if i = 1 then 3 else 2) 3 (n : ℤ)

private lemma zeroFixSeq_closed_form (a k : ℕ) :
    zeroFixSeq a (2 * k + 1) = 3 * 2 ^ k ∧ zeroFixSeq a (2 * (k + 1)) = 2 := by
  induction k with
  | zero =>
    dsimp only [zeroFixSeq]
    exact ⟨by rw [show ((2 * 0 + 1 : ℕ) : ℤ) = 1 from rfl,
                metaUV_of_nonneg_lt 1 2 0 _ 3 (by omega) (by omega)]; simp,
      by rw [show ((2 * (0 + 1) : ℕ) : ℤ) = 2 from rfl,
             metaUV_of_nonneg_lt 1 2 0 _ 3 (by omega) (by omega)]; simp⟩
  | succ k ih =>
    obtain ⟨ih_odd, ih_even⟩ := ih
    have hodd : zeroFixSeq a (2 * (k + 1) + 1) = 3 * 2 ^ (k + 1) := by
      dsimp only [zeroFixSeq] at ih_odd ih_even ⊢
      rw [metaUV_ge le_rfl (by omega) 0 _ (by omega) (by omega) (by omega),
        show ((2 * (k + 1) + 1 : ℕ) : ℤ) - (1 : ℕ) = ((2 * (k + 1) : ℕ) : ℤ) by omega,
        show ((2 * (k + 1) + 1 : ℕ) : ℤ) - (2 : ℕ) = ((2 * k + 1 : ℕ) : ℤ) by omega,
        ih_even, ih_odd, show max 1 2 = 2 from rfl,
        show ((2 * (k + 1) + 1 : ℕ) : ℤ) - (2 : ℕ) = ((2 * k + 1 : ℕ) : ℤ) by omega, ih_odd]; ring
    refine ⟨hodd, ?_⟩; dsimp only [zeroFixSeq] at hodd ih_even ⊢
    rw [metaUV_ge le_rfl (by omega) 0 _ (by omega) (by omega) (by omega),
      show ((2 * (k + 1 + 1) : ℕ) : ℤ) - (1 : ℕ) = ((2 * (k + 1) + 1 : ℕ) : ℤ) by omega,
      show ((2 * (k + 1 + 1) : ℕ) : ℤ) - (2 : ℕ) = ((2 * (k + 1) : ℕ) : ℤ) by omega, hodd, ih_even]
    have hlt : ∀ m : ℕ, 2 * m + 4 < 3 * 2 ^ (m + 1) := fun m ↦ by
      induction m with | zero => omega | succ j hj => rw [pow_succ]; omega
    have h1 := hlt k; rw [max_eq_right (by omega), metaUV_of_neg 1 2 0 _ 3 (by omega), zero_add]

private lemma isUVMetaFibonacci_zeroFixSeq {a : ℕ} (ha : 1 ≤ a) :
    IsUVMetaFibonacci (zeroFixSeq a) :=
  (isUVMetaFibonacci_iff _).mpr ⟨1, 2, 0, fun i ↦ if i = 0 then a else if i = 1 then 3 else 2, 3,
    le_rfl, by omega, by omega, fun i _ ↦ by dsimp only; split_ifs <;> omega,
    fun n hn ↦ by
      have hpos : ∀ m : ℕ, 1 ≤ m → 1 ≤ zeroFixSeq a m := fun m hm ↦ by
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
          rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega, (zeroFixSeq_closed_form a k).2]
          omega
        · rw [(zeroFixSeq_closed_form a r).1]
          have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
          omega
      rw [show (n : ℤ) - (1 : ℕ) = ((n - 1 : ℕ) : ℤ) by omega]
      exact hpos (n - 1) (by omega),
    fun _ ↦ rfl⟩

private lemma zeroFixSeq_eq_of_pos (a₁ a₂ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    zeroFixSeq a₁ n = zeroFixSeq a₂ n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega, (zeroFixSeq_closed_form a₁ k).2,
      (zeroFixSeq_closed_form a₂ k).2]
  · rw [(zeroFixSeq_closed_form a₁ m).1, (zeroFixSeq_closed_form a₂ m).1]

/-- An affirmative answer to `LinearCombinationQuestionProp` implies an affirmative answer to
`BinSubseqMetaQuestionProp`, realizing Euler's binary partition sequence `(bin(n))_{n ∈ ℕ}` as
the even-indexed subsequence of a positive-valued `ℤ`-linear combination of `(u, v)`
meta-Fibonacci sequences. -/
theorem linearCombinationQuestionProp_imp_binSubseqMetaQuestionProp :
    LinearCombinationQuestionProp → BinSubseqMetaQuestionProp := by
  rw [linearCombinationQuestionProp_def, binSubseqMetaQuestionProp_def]; intro hlin
  let g : Fin 6 → ℕ → ℕ :=
    ![fun n ↦ metaH 1 3 ((n : ℤ) - 1), fun n ↦ metaH 1 2 ((n : ℤ) - 1),
      zeroFixSeq 2, zeroFixSeq 1, fun n ↦ metaG 2 4 (n : ℤ), fun n ↦ metaG 2 3 (n : ℤ)]
  let coeff : Fin 6 → ℤ := ![1, -1, 1, -1, 1, -1]
  let f : ℕ → ℕ := fun n ↦
    if Even n then PaperLib.Nat.binaryPartition (n / 2) else 2 ^ (n / 2)
  have hg : ∀ i : Fin 6, IsUVMetaFibonacci (g i) := fun i ↦ by
    fin_cases i <;>
      [exact isUVMetaFibonacci_metaH_sub_one (by omega);
       exact isUVMetaFibonacci_metaH_sub_one (by omega);
       exact isUVMetaFibonacci_zeroFixSeq (by omega); exact isUVMetaFibonacci_zeroFixSeq le_rfl;
       exact isUVMetaFibonacci_metaG (by omega) (by omega);
       exact isUVMetaFibonacci_metaG (by omega) (by omega)]
  have hf_pos : ∀ n : ℕ, 1 ≤ f n := fun n ↦ by
    dsimp only [f]; split_ifs
    · exact PaperLib.Nat.binaryPartition_pos (n / 2)
    · exact Nat.one_le_pow (n / 2) 2 (by omega)
  have hf_sum : ∀ n : ℕ, (f n : ℤ) = ∑ i : Fin 6, coeff i * (g i n : ℤ) := fun n ↦ by
    rw [Fin.sum_univ_six]
    dsimp only [coeff, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hg24_cond : (4 = 2 ∧ 3 ≤ 4 ∧ Odd 4) ∨ (2 < 4 ∧ 2 ≤ 2) := Or.inr ⟨by omega, le_rfl⟩
    have hg23_cond : (3 = 2 ∧ 3 ≤ 3 ∧ Odd 3) ∨ (2 < 3 ∧ 2 ≤ 2) := Or.inr ⟨by omega, le_rfl⟩
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have he : Even (m + m) := ⟨m, rfl⟩
      have hg_even : metaG 2 4 ((m + m : ℕ) : ℤ) = 2 ∧ metaG 2 3 ((m + m : ℕ) : ℤ) = 2 := by
        rw [show ((m + m : ℕ) : ℤ) = 2 * (m : ℤ) by omega]
        exact ⟨g_two_mul_eq_of_lt hg24_cond m, g_two_mul_eq_of_lt hg23_cond m⟩
      dsimp only [f]
      simp only [he, ↓reduceIte, show (m + m) / 2 = m by omega, hg_even.1, hg_even.2]
      rcases m with _ | k
      · dsimp only [zeroFixSeq]
        rw [Int.ofNat_zero, metaUV_of_nonneg_lt 1 2 0 _ 3 le_rfl (by omega),
          metaUV_of_nonneg_lt 1 2 0 _ 3 le_rfl (by omega)]; simp
      · rw [zeroFixSeq_eq_of_pos 2 1 (n := (k + 1) + (k + 1)) (by omega),
          show (((k + 1) + (k + 1) : ℕ) : ℤ) - 1 = 2 * (k : ℤ) + 1 by omega,
          h1b_succ_odd_eq_add_bin (b := 2) le_rfl k]; push_cast; ring
    · have hne : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
      have hh_eq : metaH 1 3 (((2 * m + 1 : ℕ) : ℤ) - 1) = m + 1 ∧
          metaH 1 2 (((2 * m + 1 : ℕ) : ℤ) - 1) = m + 1 := by
        rw [show ((2 * m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) by omega]
        exact ⟨h1b_two_mul (by omega) m, h1b_two_mul le_rfl m⟩
      have hg24_odd : metaG 2 4 ((2 * m + 1 : ℕ) : ℤ) = 2 ^ m * 4 := by
        simpa [Nat.cast_add, Nat.cast_mul] using g_two_mul_add_one_eq_of_a_eq_two hg24_cond rfl m
      have hg23_odd : metaG 2 3 ((2 * m + 1 : ℕ) : ℤ) = 2 ^ m * 3 := by
        simpa [Nat.cast_add, Nat.cast_mul] using g_two_mul_add_one_eq_of_a_eq_two hg23_cond rfl m
      dsimp only [f]
      simp only [hne, ↓reduceIte, show (2 * m + 1) / 2 = m by omega,
        zeroFixSeq_eq_of_pos 2 1 (n := 2 * m + 1) (by omega), hh_eq.1, hh_eq.2, hg24_odd, hg23_odd]
      push_cast; ring
  refine ⟨f, hlin 6 coeff g f hg hf_pos hf_sum, 2, 0, by omega, fun n ↦ ?_⟩; dsimp only [f]
  simp only [show Even (2 * n + 0) from ⟨n, by omega⟩, ↓reduceIte,
    show (2 * n + 0) / 2 = n by omega]

end Papers.arxiv_2204_04011
