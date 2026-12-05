module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.Example3TodaComm
import Mathlib.Tactic.FieldSimp

/-!
# Example 3: Toda Symmetry Commutator `[todaSym3, todaSym4]`

Continuation of `Papers.arxiv_2209_00524.Example3TodaComm`, proving `[todaSym3, todaSym4] = 0`
on regular jets `IsTodaSymmRegJet` (Section 3.2.2, line 676 of `arXiv:2209.00524v1`) under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2209_00524

open scoped BigOperators

section Commutativity

private lemma sum_five_stencil (f : ℤ × ℤ → ℝ) :
    ∑ p ∈ ({(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} : Finset (ℤ × ℤ)), f p =
      f (-2, 0) + f (-1, 0) + f (0, 0) + f (1, 0) + f (2, 0) := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Finset.sum_singleton, and_true, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, zero_ne_one,
    one_ne_zero, neg_eq_zero, or_self, not_false_eq_true, Int.reduceNeg, Int.reduceEq]
  ring

private lemma stencil_union_subset_five {s1 s2 : Finset (ℤ × ℤ)}
    (h1 : s1 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)})
    (h2 : s2 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)}) :
    s1 ∪ s2 ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
  Finset.union_subset h1 h2

private lemma five_buckets_zero {d1 dm1 A B C D E : ℝ}
    (hA : A = 0) (hB : B = 0) (hC : C = 0) (hD : D = 0) (hE : E = 0) :
    A / d1 ^ 2 + B / d1 + C / dm1 ^ 2 + D / dm1 + E = 0 := by
  rw [hA, hB, hC, hD, hE]
  simp only [zero_div, add_zero]

private lemma bracket_g34_0_eq_zero {a0 a1 a2 bm2 bm1 b0 b1 b2 : ℝ}
    (r0 ap sm2 sm1 s0 s1 s2 : ℝ)
    (hr0 : a0 = r0) (hap : a1 + a2 = ap) (hsm2 : -bm2 = sm2) (hsm1 : -bm1 = sm1)
    (hs0 : -b0 = s0) (hs1 : -b1 = s1) (hs2 : -b2 = s2)
    (hsum : r0 + ap + sm2 + sm1 + s0 + s1 + s2 = 0) :
    a0 + a1 + a2 - (bm2 + bm1 + b0 + b1 + b2) = 0 := by
  linarith

private lemma bracket_g34_1_eq_zero {am2 am1 a0 bm2 bm1 b0 b1 b2 : ℝ}
    (am r0 sm2 sm1 s0 s1 s2 : ℝ)
    (ham : am2 + am1 = am) (hr0 : a0 = r0) (hsm2 : -bm2 = sm2) (hsm1 : -bm1 = sm1)
    (hs0 : -b0 = s0) (hs1 : -b1 = s1) (hs2 : -b2 = s2)
    (hsum : am + r0 + sm2 + sm1 + s0 + s1 + s2 = 0) :
    am2 + am1 + a0 - (bm2 + bm1 + b0 + b1 + b2) = 0 := by
  linarith

private lemma add_eq_of_parts {x y z w t : ℝ}
    (hx : x = z) (hy : y = w) (hs : z + w = t) : x + y = t := by
  rw [hx, hy, hs]

private lemma mul_cube_cancel {d x : ℝ} (hd : d ≠ 0) (h : x * d ^ 3 = 0) : x = 0 :=
  mul_right_cancel₀ (pow_ne_zero 3 hd) (by simpa [zero_mul] using h)

private lemma div_mul_cube {a d : ℝ} (hd : d ≠ 0) : a / d * d ^ 3 = a * d ^ 2 := by
  field_simp [hd]

private lemma div_sq_mul_cube {a d : ℝ} (hd : d ≠ 0) : a / d ^ 2 * d ^ 3 = a * d := by
  field_simp [hd]

private lemma div_cube_mul_cube {a d : ℝ} (hd : d ≠ 0) : a / d ^ 3 * d ^ 3 = a :=
  div_mul_cancel₀ a (pow_ne_zero 3 hd)

private lemma toda_comm_3_4_comp0 (nm : ℤ × ℤ) {J : ℤ × ℤ → Fin 2 → ℝ}
    (hJ : IsTodaSymmRegJet J) :
    (todaSym3.symmBracket todaSym4).toFun nm J 0 = 0 := by
  have hd_m1 := hJ (-1) (by omega) (by omega)
  have hd0 := hJ 0 (by omega) (by omega)
  have hd1 := hJ 1 (by omega) (by omega)
  have hd2 := hJ 2 (by omega) (by omega)
  have hd3 := hJ 3 (by omega) (by omega)
  rw [show (-1 : ℤ) - 1 = -2 by ring, show (-1 : ℤ) + 1 = 0 by ring] at hd_m1
  rw [zero_sub, zero_add] at hd0
  rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring] at hd1
  rw [show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) + 1 = 3 by ring] at hd2
  rw [show (3 : ℤ) - 1 = 2 by ring, show (3 : ℤ) + 1 = 4 by ring] at hd3
  have hd0' : J (1, 0) 1 - J (-1, 0) 0 ≠ 0 := fun h ↦ hd0 (by linarith)
  have h20 : J (2, 0) 1 - J (0, 0) 0 ≠ 0 := fun h ↦ hd1 (by linarith)
  have hm20 : J (0, 0) 1 - J (-2, 0) 0 ≠ 0 := fun h ↦ hd_m1 (by linarith)
  have hsub : todaSym3.stencil ∪ todaSym4.stencil ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
    stencil_union_subset_five (by simp [todaSym3_stencil]) (by simp [todaSym4_stencil])
  rw [symmBracket_eq_sum_of_stencil todaSym3 todaSym4 0 hsub, sum_five_stencil, sum_five_stencil]
  simp only [Fin.sum_univ_two]
  simp only [partialDeriv_todaSym4_0, partialDeriv_todaSym3_0 nm J hd0 h20 hm20]
  simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, neg_eq_zero, Int.reduceNeg, Int.reduceEq,
    and_true, and_false, and_self, ↓reduceIte, mul_zero, zero_add, add_zero]
  simp only [JetFn.shift_toFun, todaSym3_toFun_zero, todaSym3_toFun_one,
    todaSym4_toFun_zero, todaSym4_toFun_one]
  simp only [Int.reduceAdd, Int.reduceNeg, add_zero, zero_add]
  generalize J (-2, 0) 0 = um2 at *; generalize J (-2, 0) 1 = vm2 at *
  generalize J (-1, 0) 0 = um1 at *; generalize J (-1, 0) 1 = vm1 at *
  generalize J (0, 0) 0 = u0 at *; generalize J (0, 0) 1 = v0 at *
  generalize J (1, 0) 0 = u1 at *; generalize J (1, 0) 1 = v1 at *
  generalize J (2, 0) 0 = u2 at *; generalize J (2, 0) 1 = v2 at *
  generalize J (3, 0) 0 = u3 at *; generalize J (3, 0) 1 = v3 at *
  generalize J (4, 0) 1 = v4 at *
  have sd0 : v1 - um1 = -(um1 - v1) := by ring
  have sd1 : v2 - u0 = -(u0 - v2) := by ring
  have sd2 : v0 - um2 = -(um2 - v0) := by ring
  have sd3 : v3 - u1 = -(u1 - v3) := by ring
  have sd4 : v4 - u2 = -(u2 - v4) := by ring
  have hneg3 : ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) := fun x ↦ by ring
  refine bracket_g34_0_eq_zero
    (
      (-(u0 - v1)*(u1*u0^2 + u2*u0^2 - um1*u0^2 - v0*u0^2 + u0*um1*v1 + u1*u2*um1 + u1*v0*v1 -
        u0*u1*u2 - u0*u1*v1 - u0*u2*um1 - u1*um1*v0 - um1*v0*v1 + 2*u0*um1*v0)/(v1 -
        um1)^2) / (u0 - v2) +
      ((u0 - v1)*(v0 - um1)*(u2*v2 + v0*v1 - u0*v0 - u0*v1 - u1*u2 - u1*v2 + 2*u0*u1)/(v1 -
        um1)^2) / (um2 - v0) +
      ((u0 - v1)*(u0*u1 + u0*u2 + u2*v2 + v0*v1 - u0*um1 - u0*v0 - u1*u2 - u1*v1 - u1*v2 -
        u2*um1 + 2*u1*um1)/(v1 - um1)^2)
    )
    (
      (-(u0 - v1)*(u0^2 + u1*u2 + um1*v0 - u0*u2 - u0*um1 - u1*v0)/(v1 - um1)) / (u0 - v2) +
      ((u0 - v1)*(u0 + u1 - u2 - um1)/(v1 - um1))
    )
    (
      ((v0 - um1)^2*(u0 - v1)*(u0 - vm2)*(v0 - vm1)/(v1 - um1)^2) / (um2 - v0) ^ 2 +
      ((u0 - v1)*(v0 - um1)*(u0*v0 + um1*v0 + um1*vm2 + vm1*vm2 - u0*um1 - um1*vm1 -
        2*v0*vm2)/(v1 - um1)^2) / (um2 - v0) +
      ((u0 - v1)*(um1 - vm2)*(v0 - um1)/(v1 - um1)^2)
    )
    (
      ((u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*u0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 -
        u1*v1)/(v1 - um1)^3) / (u0 - v2) +
      (-(u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*v0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 -
        u1*v1)/(v1 - um1)^3) / (um2 - v0) +
      (-2*(u0 - v1)*(v0 - um1)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 - u1*v1)/(v1 - um1)^3)
    )
    (
      (-(u0 - v1)^2*(u0 - u1)*(u0 - um1)*(u2 - v0)/(v1 - um1)^2) / (u0 - v2) ^ 2 +
      (-(u0 - v1)*(u1*u0^2 - 3*u2*u0^2 + 2*v0*u0^2 + u1*um1*v0 + u1*um1*v1 + u1*v0*v1 -
        u0*u1*um1 - u0*u1*v1 - u0*um1*v0 - u0*v0*v1 - u1*u2*um1 - u1*u2*v1 - u2*um1*v1 -
        2*u0*u1*v0 + 2*u0*u1*u2 + 2*u0*u2*um1 + 2*u0*u2*v1)/(v1 - um1)^2) / (u0 - v2) +
      (-(v0 - um1)^2*(u0 - v1)*(u0 - vm2)*(v0 - vm1)/(v1 - um1)^2) / (um2 - v0) ^ 2 +
      (-(u0 - v1)*(v0 - um1)*(u0*u1 + u1*v0 + u2*v2 + um1*vm2 + v0*vm1 + vm1*vm2 - u0*vm1 -
        u1*u2 - u1*v2 - um1*vm1 - 2*v0*vm2)/(v1 - um1)^2) / (um2 - v0) +
      ((u0 - v1)*(u0*u1 + u0*v0 + u1*u2 + u1*v2 + u2*um1 + u2*v1 + um1*vm1 + v0*vm2 - u1*um1 -
        u1*v0 - u1*v1 - u2*v2 - um1*vm2 - v0*vm1 - 2*u0*u2)/(v1 - um1)^2)
    )
    (
      (-(u0 - um1)*(u0 - v1)*(-um1 - v1 + 2*u0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 -
        v0*vm1)/(v1 - um1)^3) / (u0 - v2) +
      ((u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*u0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 -
        v0*vm1)/(v1 - um1)^3) / (um2 - v0) +
      ((u0 - v1)*(-um1 - v1 + 2*u0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 - v0*vm1)/(v1 -
        um1)^3)
    )
    (
      ((u0 - v1)^2*(u0 - u1)*(u0 - um1)*(u2 - v0)/(v1 - um1)^2) / (u0 - v2) ^ 2 +
      (-(u0 - um1)*(u0 - v1)*(u1*v1 + v0*v1 - u0*v0 - u0*v1 - u1*u2 - u2*v1 + 2*u0*u2)/(v1 -
        um1)^2) / (u0 - v2) +
      ((u0 - um1)*(u0 - v1)*(u2 - v1)/(v1 - um1)^2)
    )
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [sd0, sd1, sd2, div_neg, neg_sq]
    field_simp [hd0, hd1, hd_m1]; clear * -; grind
  · refine add_eq_of_parts
      (z := ((u0 - u2) * (u0 - v1) * (u1 - v2)) / ((u0 - v2) * (u1 - v3)) +
        ((-(u0 - v1) * (u0 ^ 2 + u1 * u2 + um1 * v0 - u0 * u2 - u0 * um1 - u1 * v0) /
            (v1 - um1)) / (u0 - v2) +
          (u0 - v1) * (u0 + u1 - u2 - um1) / (v1 - um1)))
      (w := -((u0 - u2) * (u0 - v1) * (u1 - v2)) / ((u0 - v2) * (u1 - v3))) ?_ ?_ (by ring)
    · simp only [sd0, sd3, div_neg]
      field_simp [hd0, hd1, hd2]; clear * -; grind
    · simp only [sd1, sd4, div_neg]
      field_simp [hd1, hd2, hd3]; clear * -; grind
  · simp only [sd0, sd2, neg_sq]
    field_simp [hd0, hd_m1]; clear * -; grind
  · simp only [sd0, sd1, sd2, hneg3, div_neg]
    field_simp [hd0, hd1, hd_m1]; clear * -; grind
  · simp only [sd0, sd1, sd2, div_neg, neg_sq]
    field_simp [hd0, hd1, hd_m1]; clear * -; grind
  · simp only [sd0, sd1, sd2, hneg3, div_neg]
    clear * -; grind
  · simp only [sd0, sd1, neg_sq]
    field_simp [hd0, hd1]; clear * -; grind
  · have hD1_2 :
      (-(u0 - v1)^2*(u0 - u1)*(u0 - um1)*(u2 - v0)/(v1 - um1)^2) +
      ((u0 - v1)^2*(u0 - u1)*(u0 - um1)*(u2 - v0)/(v1 - um1)^2)
      = 0 := by
      ring
    have hD1_1 :
      (-(u0 - v1)*(u1*u0^2 + u2*u0^2 - um1*u0^2 - v0*u0^2 + u0*um1*v1 + u1*u2*um1 + u1*v0*v1 -
        u0*u1*u2 - u0*u1*v1 - u0*u2*um1 - u1*um1*v0 - um1*v0*v1 + 2*u0*um1*v0)/(v1 - um1)^2) +
      (-(u0 - v1)*(u0^2 + u1*u2 + um1*v0 - u0*u2 - u0*um1 - u1*v0)/(v1 - um1)) +
      ((u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*u0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 -
        u1*v1)/(v1 - um1)^3) +
      (-(u0 - v1)*(u1*u0^2 - 3*u2*u0^2 + 2*v0*u0^2 + u1*um1*v0 + u1*um1*v1 + u1*v0*v1 -
        u0*u1*um1 - u0*u1*v1 - u0*um1*v0 - u0*v0*v1 - u1*u2*um1 - u1*u2*v1 - u2*um1*v1 -
        2*u0*u1*v0 + 2*u0*u1*u2 + 2*u0*u2*um1 + 2*u0*u2*v1)/(v1 - um1)^2) +
      (-(u0 - um1)*(u0 - v1)*(-um1 - v1 + 2*u0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 -
        v0*vm1)/(v1 - um1)^3) +
      (-(u0 - um1)*(u0 - v1)*(u1*v1 + v0*v1 - u0*v0 - u0*v1 - u1*u2 - u2*v1 + 2*u0*u2)/(v1 -
        um1)^2)
      = 0 := by
      apply mul_cube_cancel hd0'
      simp only [add_mul, div_mul_cube hd0', div_sq_mul_cube hd0', div_cube_mul_cube hd0']
      clear * -; grind
    have hDm1_2 :
      ((v0 - um1)^2*(u0 - v1)*(u0 - vm2)*(v0 - vm1)/(v1 - um1)^2) +
      (-(v0 - um1)^2*(u0 - v1)*(u0 - vm2)*(v0 - vm1)/(v1 - um1)^2)
      = 0 := by
      ring
    have hDm1_1 :
      ((u0 - v1)*(v0 - um1)*(u2*v2 + v0*v1 - u0*v0 - u0*v1 - u1*u2 - u1*v2 + 2*u0*u1)/(v1 -
        um1)^2) +
      ((u0 - v1)*(v0 - um1)*(u0*v0 + um1*v0 + um1*vm2 + vm1*vm2 - u0*um1 - um1*vm1 -
        2*v0*vm2)/(v1 - um1)^2) +
      (-(u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*v0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 -
        u1*v1)/(v1 - um1)^3) +
      (-(u0 - v1)*(v0 - um1)*(u0*u1 + u1*v0 + u2*v2 + um1*vm2 + v0*vm1 + vm1*vm2 - u0*vm1 -
        u1*u2 - u1*v2 - um1*vm1 - 2*v0*vm2)/(v1 - um1)^2) +
      ((u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*u0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 -
        v0*vm1)/(v1 - um1)^3)
      = 0 := by
      apply mul_cube_cancel hd0'
      simp only [add_mul, div_sq_mul_cube hd0', div_cube_mul_cube hd0']
      clear * -; grind
    have hRest :
      ((u0 - v1)*(u0*u1 + u0*u2 + u2*v2 + v0*v1 - u0*um1 - u0*v0 - u1*u2 - u1*v1 - u1*v2 -
        u2*um1 + 2*u1*um1)/(v1 - um1)^2) +
      ((u0 - v1)*(u0 + u1 - u2 - um1)/(v1 - um1)) +
      ((u0 - v1)*(um1 - vm2)*(v0 - um1)/(v1 - um1)^2) +
      (-2*(u0 - v1)*(v0 - um1)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 - u1*v1)/(v1 -
        um1)^3) +
      ((u0 - v1)*(u0*u1 + u0*v0 + u1*u2 + u1*v2 + u2*um1 + u2*v1 + um1*vm1 + v0*vm2 - u1*um1 -
        u1*v0 - u1*v1 - u2*v2 - um1*vm2 - v0*vm1 - 2*u0*u2)/(v1 - um1)^2) +
      ((u0 - v1)*(-um1 - v1 + 2*u0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 - v0*vm1)/(v1 -
        um1)^3) +
      ((u0 - um1)*(u0 - v1)*(u2 - v1)/(v1 - um1)^2)
      = 0 := by
      apply mul_cube_cancel hd0'
      simp only [add_mul, div_mul_cube hd0', div_sq_mul_cube hd0', div_cube_mul_cube hd0']
      clear * -; grind
    have h5 := five_buckets_zero (d1 := u0 - v2) (dm1 := um2 - v0)
      hD1_2 hD1_1 hDm1_2 hDm1_1 hRest
    simp only [add_div] at h5
    rw [← h5]
    abel

private lemma toda_comm_3_4_comp1 (nm : ℤ × ℤ) {J : ℤ × ℤ → Fin 2 → ℝ}
    (hJ : IsTodaSymmRegJet J) :
    (todaSym3.symmBracket todaSym4).toFun nm J 1 = 0 := by
  have hd_m3 := hJ (-3) (by omega) (by omega)
  have hd_m2 := hJ (-2) (by omega) (by omega)
  have hd_m1 := hJ (-1) (by omega) (by omega)
  have hd0 := hJ 0 (by omega) (by omega)
  have hd1 := hJ 1 (by omega) (by omega)
  rw [show (-3 : ℤ) - 1 = -4 by ring, show (-3 : ℤ) + 1 = -2 by ring] at hd_m3
  rw [show (-2 : ℤ) - 1 = -3 by ring, show (-2 : ℤ) + 1 = -1 by ring] at hd_m2
  rw [show (-1 : ℤ) - 1 = -2 by ring, show (-1 : ℤ) + 1 = 0 by ring] at hd_m1
  rw [zero_sub, zero_add] at hd0
  rw [show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring] at hd1
  have hd0' : J (1, 0) 1 - J (-1, 0) 0 ≠ 0 := fun h ↦ hd0 (by linarith)
  have h20 : J (2, 0) 1 - J (0, 0) 0 ≠ 0 := fun h ↦ hd1 (by linarith)
  have hm20 : J (0, 0) 1 - J (-2, 0) 0 ≠ 0 := fun h ↦ hd_m1 (by linarith)
  have hsub : todaSym3.stencil ∪ todaSym4.stencil ⊆ {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} :=
    stencil_union_subset_five (by simp [todaSym3_stencil]) (by simp [todaSym4_stencil])
  rw [symmBracket_eq_sum_of_stencil todaSym3 todaSym4 1 hsub, sum_five_stencil, sum_five_stencil]
  simp only [Fin.sum_univ_two]
  simp only [partialDeriv_todaSym4_1, partialDeriv_todaSym3_1 nm J hd0 h20 hm20]
  simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, OfNat.ofNat_ne_zero,
    OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, neg_eq_zero, Int.reduceNeg, Int.reduceEq,
    and_true, and_false, and_self, ↓reduceIte, mul_zero, zero_add, add_zero]
  simp only [JetFn.shift_toFun, todaSym3_toFun_zero, todaSym3_toFun_one,
    todaSym4_toFun_zero, todaSym4_toFun_one]
  simp only [Int.reduceAdd, Int.reduceNeg, add_zero, zero_add]
  generalize J (-4, 0) 0 = um4 at *
  generalize J (-3, 0) 0 = um3 at *
  generalize J (-2, 0) 0 = um2 at *; generalize J (-2, 0) 1 = vm2 at *
  generalize J (-1, 0) 0 = um1 at *; generalize J (-1, 0) 1 = vm1 at *
  generalize J (0, 0) 0 = u0 at *; generalize J (0, 0) 1 = v0 at *
  generalize J (1, 0) 0 = u1 at *; generalize J (1, 0) 1 = v1 at *
  generalize J (2, 0) 0 = u2 at *; generalize J (2, 0) 1 = v2 at *
  have sd0 : v1 - um1 = -(um1 - v1) := by ring
  have sd1 : v2 - u0 = -(u0 - v2) := by ring
  have sd2 : v0 - um2 = -(um2 - v0) := by ring
  have sd3 : vm1 - um3 = -(um3 - vm1) := by ring
  have sd4 : vm2 - um4 = -(um4 - vm2) := by ring
  have hneg3 : ∀ x : ℝ, (-x) ^ 3 = -(x ^ 3) := fun x ↦ by ring
  refine bracket_g34_1_eq_zero
    (
      (-(v0 - um1)*(v0^2 + u0*v1 + vm1*vm2 - u0*vm1 - v0*v1 - v0*vm2)/(v1 - um1)) / (um2 - v0) +
      (-(v0 - um1)*(v0 + vm1 - v1 - vm2)/(v1 - um1))
    )
    (
      ((u0 - v1)*(v0 - um1)*(u0*v0 + um1*v0 + um2*vm1 + vm1*vm2 - u0*um1 - um2*vm2 -
        2*v0*vm1)/(v1 - um1)^2) / (u0 - v2) +
      (-(v0 - um1)*(u0*v0^2 + v1*v0^2 - vm1*v0^2 - vm2*v0^2 + u0*um1*v1 + u0*v1*vm1 +
        um1*v0*vm1 + v0*v1*vm2 + v0*vm1*vm2 - u0*um1*vm1 - um1*v0*v1 - v1*vm1*vm2 -
        2*u0*v0*v1)/(v1 - um1)^2) / (um2 - v0) +
      (-(v0 - um1)*(u0*v0 + um1*vm1 + um2*vm1 + v0*v1 + v1*vm2 + vm1*vm2 - u0*um1 - um2*vm2 -
        v0*vm1 - v0*vm2 - 2*v1*vm1)/(v1 - um1)^2)
    )
    (
      (-(v0 - um1)^2*(u0 - vm2)*(v0 - v1)*(v0 - vm1)/(v1 - um1)^2) / (um2 - v0) ^ 2 +
      (-(v0 - um1)*(v0 - v1)*(u0*v0 + um1*v0 + um1*vm2 + vm1*vm2 - u0*um1 - um1*vm1 -
        2*v0*vm2)/(v1 - um1)^2) / (um2 - v0) +
      (-(um1 - vm2)*(v0 - um1)*(v0 - v1)/(v1 - um1)^2)
    )
    (
      (-(u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*v0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 -
        u1*v1)/(v1 - um1)^3) / (u0 - v2) +
      ((v0 - um1)*(v0 - v1)*(-um1 - v1 + 2*v0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 -
        u1*v1)/(v1 - um1)^3) / (um2 - v0) +
      ((v0 - um1)*(-um1 - v1 + 2*v0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 - u1*v1)/(v1 -
        um1)^3)
    )
    (
      ((u0 - v1)^2*(u0 - u1)*(u2 - v0)*(v0 - um1)/(v1 - um1)^2) / (u0 - v2) ^ 2 +
      ((u0 - v1)*(v0 - um1)*(u0*u1 + u0*vm1 + u1*u2 + u2*v1 + um2*vm2 + v0*vm1 - u1*v0 -
        u1*v1 - um2*vm1 - vm1*vm2 - 2*u0*u2)/(v1 - um1)^2) / (u0 - v2) +
      ((v0 - um1)^2*(u0 - vm2)*(v0 - v1)*(v0 - vm1)/(v1 - um1)^2) / (um2 - v0) ^ 2 +
      ((v0 - um1)*(vm1*v0^2 - 3*vm2*v0^2 + 2*u0*v0^2 + u0*um1*vm1 + u0*v1*vm1 + um1*v1*vm1 -
        u0*um1*v0 - u0*v0*v1 - um1*v0*vm1 - um1*v1*vm2 - um1*vm1*vm2 - v0*v1*vm1 - v1*vm1*vm2 -
        2*u0*v0*vm1 + 2*um1*v0*vm2 + 2*v0*v1*vm2 + 2*v0*vm1*vm2)/(v1 - um1)^2) / (um2 - v0) +
      (-(v0 - um1)*(u0*u1 + u0*vm1 + u2*v1 + um1*vm1 + um2*vm2 + v1*vm1 - u0*u2 - u0*v0 -
        u1*v1 - um1*vm2 - um2*vm1 - v0*vm1 - v1*vm2 - vm1*vm2 + 2*v0*vm2)/(v1 - um1)^2)
    )
    (
      ((u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*u0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 -
        v0*vm1)/(v1 - um1)^3) / (u0 - v2) +
      (-(u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*v0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 -
        v0*vm1)/(v1 - um1)^3) / (um2 - v0) +
      (-2*(u0 - v1)*(v0 - um1)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 - v0*vm1)/(v1 - um1)^3)
    )
    (
      (-(u0 - v1)^2*(u0 - u1)*(u2 - v0)*(v0 - um1)/(v1 - um1)^2) / (u0 - v2) ^ 2 +
      ((u0 - v1)*(v0 - um1)*(u1*v1 + v0*v1 - u0*v0 - u0*v1 - u1*u2 - u2*v1 + 2*u0*u2)/(v1 -
        um1)^2) / (u0 - v2) +
      (-(u0 - v1)*(u2 - v1)*(v0 - um1)/(v1 - um1)^2)
    )
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine add_eq_of_parts
      (z := ((v0 - um1) * (um2 - vm1) * (v0 - vm2)) / ((um2 - v0) * (um3 - vm1)))
      (w := -(((v0 - um1) * (um2 - vm1) * (v0 - vm2)) / ((um2 - v0) * (um3 - vm1))) +
        ((-(v0 - um1) * (v0 ^ 2 + u0 * v1 + vm1 * vm2 - u0 * vm1 - v0 * v1 - v0 * vm2) /
            (v1 - um1)) / (um2 - v0) +
          -(v0 - um1) * (v0 + vm1 - v1 - vm2) / (v1 - um1))) ?_ ?_ (by ring)
    · simp only [sd2, sd4, div_neg]
      field_simp [hd_m1, hd_m2, hd_m3]; clear * -; grind
    · simp only [sd0, sd2, sd3, div_neg]
      field_simp [hd0, hd_m1, hd_m2]; clear * -; grind
  · simp only [sd0, sd1, sd2, div_neg, neg_sq]
    field_simp [hd0, hd1, hd_m1]; clear * -; grind
  · simp only [sd0, sd2, neg_sq]
    field_simp [hd0, hd_m1]; clear * -; grind
  · simp only [sd0, sd1, sd2, hneg3, div_neg]
    clear * -; grind
  · simp only [sd0, sd1, sd2, div_neg, neg_sq]
    field_simp [hd0, hd1, hd_m1]; clear * -; grind
  · simp only [sd0, sd1, sd2, hneg3, div_neg]
    field_simp [hd0, hd1, hd_m1]; clear * -; grind
  · simp only [sd0, sd1, neg_sq]
    field_simp [hd0, hd1]; clear * -; grind
  · have hD1_2 :
      ((u0 - v1)^2*(u0 - u1)*(u2 - v0)*(v0 - um1)/(v1 - um1)^2) +
      (-(u0 - v1)^2*(u0 - u1)*(u2 - v0)*(v0 - um1)/(v1 - um1)^2)
      = 0 := by
      ring
    have hD1_1 :
      ((u0 - v1)*(v0 - um1)*(u0*v0 + um1*v0 + um2*vm1 + vm1*vm2 - u0*um1 - um2*vm2 -
        2*v0*vm1)/(v1 - um1)^2) +
      (-(u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*v0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 -
        u1*v1)/(v1 - um1)^3) +
      ((u0 - v1)*(v0 - um1)*(u0*u1 + u0*vm1 + u1*u2 + u2*v1 + um2*vm2 + v0*vm1 - u1*v0 -
        u1*v1 - um2*vm1 - vm1*vm2 - 2*u0*u2)/(v1 - um1)^2) +
      ((u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*u0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 -
        v0*vm1)/(v1 - um1)^3) +
      ((u0 - v1)*(v0 - um1)*(u1*v1 + v0*v1 - u0*v0 - u0*v1 - u1*u2 - u2*v1 + 2*u0*u2)/(v1 -
        um1)^2)
      = 0 := by
      apply mul_cube_cancel hd0'
      simp only [add_mul, div_sq_mul_cube hd0', div_cube_mul_cube hd0']
      clear * -; grind
    have hDm1_2 :
      (-(v0 - um1)^2*(u0 - vm2)*(v0 - v1)*(v0 - vm1)/(v1 - um1)^2) +
      ((v0 - um1)^2*(u0 - vm2)*(v0 - v1)*(v0 - vm1)/(v1 - um1)^2)
      = 0 := by
      ring
    have hDm1_1 :
      (-(v0 - um1)*(v0^2 + u0*v1 + vm1*vm2 - u0*vm1 - v0*v1 - v0*vm2)/(v1 - um1)) +
      (-(v0 - um1)*(u0*v0^2 + v1*v0^2 - vm1*v0^2 - vm2*v0^2 + u0*um1*v1 + u0*v1*vm1 +
        um1*v0*vm1 + v0*v1*vm2 + v0*vm1*vm2 - u0*um1*vm1 - um1*v0*v1 - v1*vm1*vm2 -
        2*u0*v0*v1)/(v1 - um1)^2) +
      (-(v0 - um1)*(v0 - v1)*(u0*v0 + um1*v0 + um1*vm2 + vm1*vm2 - u0*um1 - um1*vm1 -
        2*v0*vm2)/(v1 - um1)^2) +
      ((v0 - um1)*(v0 - v1)*(-um1 - v1 + 2*v0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 -
        u1*v1)/(v1 - um1)^3) +
      ((v0 - um1)*(vm1*v0^2 - 3*vm2*v0^2 + 2*u0*v0^2 + u0*um1*vm1 + u0*v1*vm1 + um1*v1*vm1 -
        u0*um1*v0 - u0*v0*v1 - um1*v0*vm1 - um1*v1*vm2 - um1*vm1*vm2 - v0*v1*vm1 - v1*vm1*vm2 -
        2*u0*v0*vm1 + 2*um1*v0*vm2 + 2*v0*v1*vm2 + 2*v0*vm1*vm2)/(v1 - um1)^2) +
      (-(u0 - v1)*(v0 - um1)*(-um1 - v1 + 2*v0)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 -
        v0*vm1)/(v1 - um1)^3)
      = 0 := by
      apply mul_cube_cancel hd0'
      simp only [add_mul, div_mul_cube hd0', div_sq_mul_cube hd0', div_cube_mul_cube hd0']
      clear * -; grind
    have hRest :
      (-(v0 - um1)*(v0 + vm1 - v1 - vm2)/(v1 - um1)) +
      (-(v0 - um1)*(u0*v0 + um1*vm1 + um2*vm1 + v0*v1 + v1*vm2 + vm1*vm2 - u0*um1 - um2*vm2 -
        v0*vm1 - v0*vm2 - 2*v1*vm1)/(v1 - um1)^2) +
      (-(um1 - vm2)*(v0 - um1)*(v0 - v1)/(v1 - um1)^2) +
      ((v0 - um1)*(-um1 - v1 + 2*v0)*(u0*u1 + u0*v1 + um1*vm1 - u0*um1 - u0*vm1 - u1*v1)/(v1 -
        um1)^3) +
      (-(v0 - um1)*(u0*u1 + u0*vm1 + u2*v1 + um1*vm1 + um2*vm2 + v1*vm1 - u0*u2 - u0*v0 -
        u1*v1 - um1*vm2 - um2*vm1 - v0*vm1 - v1*vm2 - vm1*vm2 + 2*v0*vm2)/(v1 - um1)^2) +
      (-2*(u0 - v1)*(v0 - um1)*(u1*v0 + um1*vm1 + v0*v1 - u1*v1 - um1*v0 - v0*vm1)/(v1 -
        um1)^3) +
      (-(u0 - v1)*(u2 - v1)*(v0 - um1)/(v1 - um1)^2)
      = 0 := by
      apply mul_cube_cancel hd0'
      simp only [add_mul, div_mul_cube hd0', div_sq_mul_cube hd0', div_cube_mul_cube hd0']
      clear * -; grind
    have h5 := five_buckets_zero (d1 := u0 - v2) (dm1 := um2 - v0)
      hD1_2 hD1_1 hDm1_2 hDm1_1 hRest
    simp only [add_div] at h5
    rw [← h5]
    abel

/-- Commutator `[todaSym3, todaSym4] = 0` on regular jets (Section 3.2.2, line 676). -/
theorem toda_comm_3_4 (nm : ℤ × ℤ) {J : ℤ × ℤ → Fin 2 → ℝ} (hJ : IsTodaSymmRegJet J) :
    (todaSym3.symmBracket todaSym4).toFun nm J = 0 :=
  symmBracket_eq_zero_of_components (toda_comm_3_4_comp0 nm hJ) (toda_comm_3_4_comp1 nm hJ)


end Commutativity

end Papers.arxiv_2209_00524
