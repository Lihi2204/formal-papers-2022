module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Chamizo, Jorge Jiménez-Urroz,
   "Extendable orthogonal sets of integral vectors", arXiv:2203.10635,
   https://arxiv.org/abs/2203.10635, DOI: https://doi.org/10.1007/s40687-022-00357-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import PaperLib.NumberTheory.QuadraticForm.LipschitzQuaternion
public import Papers.arxiv_2203_10635.Defs

import Mathlib.NumberTheory.SumTwoSquares

/-!
# Integer Quaternions and Orthogonal Vector Geometry (`arXiv:2203.10635`, Section 3)

Formalization of Section 3 (`main.tex`, lines 314–475) of
Fernando Chamizo and Jorge Jiménez Urroz, *Extendable orthogonal sets of integral vectors*:
1. Canonical embeddings `vecToQuat`, `quatToVec3`, `vec4ToQuat`, and `quatToVec4` identifying
   `R^3` with pure quaternions and `R^4` with `ℍ[R]`, together with inner-product and left-action
   identities needed in dimensions `3` and `4`.
2. Pure-quaternion multiplication identity:
   `vecToQuat a * vecToQuat b = -(a ⬝ᵥ b : ℍ[R]) + vecToQuat (a ⨯₃ b)`.
3. Conjugation action on pure quaternions ( and ):
   `q * vecToQuat a * star q = vecToQuat (conjVec q a)` and the orthogonal frame
   `{q i q̄, q j q̄, q k q̄}`.
4. Primitive Lipschitz quaternions (`IsPrimitive`), cyclic unit-basis permutations
   (`cyclicPermRingEquiv`), Cremona–Spira representation of primitive Pythagorean quadruples,
   and right-coprimality Bézout identity `q₁ * q + q₂ * q * u = 2`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2203_10635`:
- `vecToQuat`, `quatToVec3`, `vec4ToQuat`, `quatToVec4`
- `dotProduct_quatToVec4`, `leftMulBasis_mem_orthogonalIntSet`
- `vecToQuat_mul_vecToQuat`
- `conjVec`, `vecToQuat_conjVec`, `exists_vecToQuat_eq_conj`
- `conjBasisI`, `conjBasisJ`, `conjBasisK`,
  `conj_ijk_mem_orthogonalIntSet`
- `IsPrimitive`, `exists_primitive_div_of_dotProduct_eq_sq`
- `cyclicPermRingEquiv`
- `exists_conj_unit_eq_vecToQuat`,
  `exists_conj_unit_eq_vecToQuat_of_dotProduct`
- `exists_quat_bezout_two`

## Source correspondence

Specification file: `main.tex` (Section 3, lines 314–475):
- Embedding `ℤ^3 ↪ ℍ_ℤ` (lines 347–357): `vecToQuat`.
-  (lines 360–365): `vecToQuat_mul_vecToQuat`.
-  (lines 372–375): `conjVec`, `vecToQuat_conjVec`,
  `exists_vecToQuat_eq_conj`.
-  (lines 386–393): `conjBasisI`, `conjBasisJ`,
  `conjBasisK`, `conj_ijk_mem_orthogonalIntSet`.
- Primitivity (lines 406–407): `IsPrimitive`.
-  (lines 411–414): `exists_conj_unit_eq_vecToQuat`,
  `exists_conj_unit_eq_vecToQuat_of_dotProduct`.
-  (lines 424–429): `exists_quat_bezout_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Quaternion

namespace Papers.arxiv_2203_10635

open Quaternion

/-! ### Vector–quaternion embeddings in dimensions 3 and 4 -/

section VectorEmbeddings

section Basic

variable {R : Type*} [Zero R] [One R] [Neg R]

/-- Embed a 3-dimensional vector `(a₀, a₁, a₂)` as the pure quaternion `a₀ i + a₁ j + a₂ k`. -/
def vecToQuat (a : Fin 3 → R) : ℍ[R] :=
  ⟨0, a 0, a 1, a 2⟩

/-- Defining formula for `vecToQuat`. -/
theorem vecToQuat_def (a : Fin 3 → R) :
    vecToQuat a = ⟨0, a 0, a 1, a 2⟩ := by
  rfl

@[simp, grind =] theorem re_vecToQuat (a : Fin 3 → R) : (vecToQuat a).re = 0 := rfl
@[simp, grind =] theorem imI_vecToQuat (a : Fin 3 → R) : (vecToQuat a).imI = a 0 := rfl
@[simp, grind =] theorem imJ_vecToQuat (a : Fin 3 → R) : (vecToQuat a).imJ = a 1 := rfl
@[simp, grind =] theorem imK_vecToQuat (a : Fin 3 → R) : (vecToQuat a).imK = a 2 := rfl

/-- Extract the 3-dimensional imaginary vector `(q.imI, q.imJ, q.imK)` of a quaternion `q`. -/
def quatToVec3 (q : ℍ[R]) : Fin 3 → R :=
  ![q.imI, q.imJ, q.imK]

/-- Defining formula for `quatToVec3`. -/
theorem quatToVec3_def (q : ℍ[R]) :
    quatToVec3 q = ![q.imI, q.imJ, q.imK] := by
  rfl

@[simp, grind =]
theorem quatToVec3_vecToQuat (a : Fin 3 → R) : quatToVec3 (vecToQuat a) = a := by
  ext i
  fin_cases i <;> simp [quatToVec3, vecToQuat]

@[simp, grind =]
theorem vecToQuat_quatToVec3_of_re_eq_zero {q : ℍ[R]} (hq : q.re = 0) :
    vecToQuat (quatToVec3 q) = q := by
  cases q
  dsimp at hq
  subst hq
  rfl

/-- `vecToQuat` is injective on `Fin 3 → R`. -/
theorem vecToQuat_injective : Function.Injective (vecToQuat (R := R)) := by
  intro a b hab
  have h := congrArg (quatToVec3 (R := R)) hab
  simpa only [quatToVec3_vecToQuat] using h

@[simp]
theorem vecToQuat_inj {a b : Fin 3 → R} : vecToQuat a = vecToQuat b ↔ a = b :=
  vecToQuat_injective.eq_iff

@[simp]
theorem vecToQuat_zero : vecToQuat (0 : Fin 3 → R) = 0 := by
  ext <;> rfl

/-- Embed a 4-dimensional vector `(v₀, v₁, v₂, v₃)` as the quaternion `v₀ + v₁ i + v₂ j + v₃ k`. -/
def vec4ToQuat (v : Fin 4 → R) : ℍ[R] :=
  ⟨v 0, v 1, v 2, v 3⟩

/-- Extract the 4-dimensional coordinate vector `(q.re, q.imI, q.imJ, q.imK)` of a quaternion. -/
def quatToVec4 (q : ℍ[R]) : Fin 4 → R :=
  ![q.re, q.imI, q.imJ, q.imK]

/-- Defining formula for `vec4ToQuat`. -/
theorem vec4ToQuat_def (v : Fin 4 → R) : vec4ToQuat v = ⟨v 0, v 1, v 2, v 3⟩ := rfl

/-- Defining formula for `quatToVec4`. -/
theorem quatToVec4_def (q : ℍ[R]) : quatToVec4 q = ![q.re, q.imI, q.imJ, q.imK] := rfl

@[simp, grind =]
theorem quatToVec4_vec4ToQuat (v : Fin 4 → R) : quatToVec4 (vec4ToQuat v) = v := by
  ext i
  fin_cases i <;> simp [quatToVec4, vec4ToQuat]

@[simp, grind =]
theorem vec4ToQuat_quatToVec4 (q : ℍ[R]) : vec4ToQuat (quatToVec4 q) = q := by
  cases q; rfl

/-- `vec4ToQuat` is injective on `Fin 4 → R`. -/
theorem vec4ToQuat_injective : Function.Injective (vec4ToQuat (R := R)) := by
  intro u v huv
  have h := congrArg (quatToVec4 (R := R)) huv
  simpa only [quatToVec4_vec4ToQuat] using h

/-- `quatToVec4` is injective on `ℍ[R]`. -/
theorem quatToVec4_injective : Function.Injective (quatToVec4 (R := R)) := by
  intro p q hpq
  have h := congrArg (vec4ToQuat (R := R)) hpq
  simpa only [vec4ToQuat_quatToVec4] using h

@[simp]
theorem quatToVec4_inj {p q : ℍ[R]} : quatToVec4 p = quatToVec4 q ↔ p = q :=
  quatToVec4_injective.eq_iff

@[simp]
theorem vec4ToQuat_zero : vec4ToQuat (0 : Fin 4 → R) = 0 := by
  ext <;> rfl

@[simp]
theorem quatToVec4_zero : quatToVec4 (0 : ℍ[R]) = 0 := by
  ext i
  fin_cases i <;> simp [quatToVec4]

end Basic

section RingOps

variable {R : Type*} [Ring R]

@[simp]
theorem vecToQuat_add (a b : Fin 3 → R) :
    vecToQuat (a + b) = vecToQuat a + vecToQuat b := by
  ext <;> simp [vecToQuat]

@[simp]
theorem vecToQuat_neg (a : Fin 3 → R) :
    vecToQuat (-a) = -vecToQuat a := by
  ext <;> simp [vecToQuat]

@[simp]
theorem vecToQuat_sub (a b : Fin 3 → R) :
    vecToQuat (a - b) = vecToQuat a - vecToQuat b := by
  ext <;> simp [vecToQuat]

@[simp]
theorem quatToVec4_add (p q : ℍ[R]) :
    quatToVec4 (p + q) = quatToVec4 p + quatToVec4 q := by
  ext i
  fin_cases i <;> simp [quatToVec4]

@[simp]
theorem quatToVec4_neg (p : ℍ[R]) :
    quatToVec4 (-p) = -quatToVec4 p := by
  ext i
  fin_cases i <;> simp [quatToVec4]

@[simp]
theorem vec4ToQuat_add (u v : Fin 4 → R) :
    vec4ToQuat (u + v) = vec4ToQuat u + vec4ToQuat v := by
  ext <;> rfl

end RingOps

section CommRingOps

variable {R : Type*} [CommRing R]

@[simp]
theorem star_vecToQuat (a : Fin 3 → R) :
    star (vecToQuat a) = -vecToQuat a := by
  ext <;> simp [vecToQuat]

@[simp]
theorem vecToQuat_smul (c : R) (a : Fin 3 → R) :
    vecToQuat (c • a) = c • vecToQuat a := by
  ext <;> simp [vecToQuat]

@[simp]
theorem quatToVec4_smul (c : R) (p : ℍ[R]) :
    quatToVec4 (c • p) = c • quatToVec4 p := by
  ext i
  fin_cases i <;> simp [quatToVec4]

@[simp]
theorem vec4ToQuat_smul (c : R) (v : Fin 4 → R) :
    vec4ToQuat (c • v) = c • vec4ToQuat v := by
  ext <;> rfl

@[simp]
theorem normSq_vecToQuat (a : Fin 3 → R) :
    (vecToQuat a).normSq = a ⬝ᵥ a := by
  rw [normSq_def', dotProduct, Fin.sum_univ_three]
  simp only [re_vecToQuat, imI_vecToQuat, imJ_vecToQuat, imK_vecToQuat]
  ring

@[simp]
theorem normSq_vec4ToQuat (v : Fin 4 → R) :
    (vec4ToQuat v).normSq = v ⬝ᵥ v := by
  rw [normSq_def', dotProduct, Fin.sum_univ_four]
  simp only [vec4ToQuat]
  ring

/-- The standard 4-dimensional dot product matches `(p * star q).re`. -/
theorem dotProduct_quatToVec4 (p q : ℍ[R]) :
    quatToVec4 p ⬝ᵥ quatToVec4 q = (p * star q).re := by
  rw [dotProduct, Fin.sum_univ_four]
  simp [quatToVec4]

/-- The self-dot product of `quatToVec4 q` is `q.normSq`. -/
@[simp]
theorem dotProduct_self_quatToVec4 (q : ℍ[R]) :
    quatToVec4 q ⬝ᵥ quatToVec4 q = q.normSq := by
  rw [dotProduct_quatToVec4, self_mul_star, re_coe]

/-- Left multiplication preserves and scales quaternion inner products by `q.normSq`. -/
theorem dotProduct_quatToVec4_mul_right (p r q : ℍ[R]) :
    quatToVec4 (p * q) ⬝ᵥ quatToVec4 (r * q) = q.normSq * (quatToVec4 p ⬝ᵥ quatToVec4 r) := by
  rw [dotProduct_quatToVec4, dotProduct_quatToVec4, star_mul, mul_assoc, ← mul_assoc q (star q),
    self_mul_star, coe_mul_eq_smul, mul_smul_comm, re_smul, smul_eq_mul]

/-- The real vector `quatToVec4 q` is orthogonal to `quatToVec4 (vecToQuat ℓ * q)` for any
pure vector `ℓ : Fin 3 → R`. -/
theorem dotProduct_quatToVec4_vecToQuat_mul (ℓ : Fin 3 → R) (q : ℍ[R]) :
    quatToVec4 q ⬝ᵥ quatToVec4 (vecToQuat ℓ * q) = (0 : R) := by
  calc
    quatToVec4 q ⬝ᵥ quatToVec4 (vecToQuat ℓ * q)
        = quatToVec4 (1 * q) ⬝ᵥ quatToVec4 (vecToQuat ℓ * q) := by rw [one_mul]
    _ = q.normSq * (quatToVec4 1 ⬝ᵥ quatToVec4 (vecToQuat ℓ)) :=
        dotProduct_quatToVec4_mul_right 1 (vecToQuat ℓ) q
    _ = (0 : R) := by
        rw [dotProduct_quatToVec4, one_mul, star_vecToQuat, re_neg, re_vecToQuat, neg_zero,
          mul_zero]

end CommRingOps

/-- For an integral vector `v : Fin 4 → ℤ` with `v ⬝ᵥ v = N` and `0 < N`, left multiplication by
`{1, i, j, k}` produces a 4-element orthogonal basis set in `O_4(N, 4)`. -/
theorem leftMulBasis_mem_orthogonalIntSet {N : ℕ} (hN : 0 < N) {v : Fin 4 → ℤ}
    (hv : v ⬝ᵥ v = (N : ℤ)) :
    let q := vec4ToQuat v
    ({quatToVec4 q, quatToVec4 (basisI ℤ * q), quatToVec4 (basisJ ℤ * q),
      quatToVec4 (basisK ℤ * q)} : Finset (Fin 4 → ℤ)) ∈
      orthogonalIntSet 4 N 4 := by
  intro q
  have hq : q.normSq = (N : ℤ) := by rw [normSq_vec4ToQuat, hv]
  have hi_norm : (basisI ℤ).normSq = 1 := by simp [normSq_def']
  have hj_norm : (basisJ ℤ).normSq = 1 := by simp [normSq_def']
  have hk_norm : (basisK ℤ).normSq = 1 := by simp [normSq_def']
  have hnorm : ∀ u : ℍ[ℤ], u.normSq = 1 →
      quatToVec4 (u * q) ⬝ᵥ quatToVec4 (u * q) = (N : ℤ) := fun u hu ↦ by
    rw [dotProduct_self_quatToVec4, map_mul normSq, hu, one_mul, hq]
  have horth : ∀ u w : ℍ[ℤ], u.re = 0 → w.re = 0 →
      (u * star w).re = 0 → quatToVec4 (u * q) ⬝ᵥ quatToVec4 (w * q) = 0 := by
    intro u w _ _ huw
    rw [dotProduct_quatToVec4_mul_right, dotProduct_quatToVec4, huw, mul_zero]
  have hre0 : ∀ w : ℍ[ℤ], w.re = 0 → quatToVec4 q ⬝ᵥ quatToVec4 (w * q) = 0 := fun w hw ↦ by
    have h1 := dotProduct_quatToVec4_vecToQuat_mul (quatToVec3 w) q
    rwa [vecToQuat_quatToVec3_of_re_eq_zero hw] at h1
  have hneq : ∀ u w : ℍ[ℤ], quatToVec4 (u * q) ⬝ᵥ quatToVec4 (w * q) = 0 →
      u.normSq = 1 → quatToVec4 (u * q) ≠ quatToVec4 (w * q) := by
    intro u w hdot hu h
    rw [← h] at hdot
    rw [dotProduct_self_quatToVec4, map_mul normSq, hu, one_mul, hq] at hdot
    exact (Nat.cast_ne_zero (R := ℤ)).mpr hN.ne' hdot
  have hi0 : quatToVec4 q ≠ quatToVec4 (basisI ℤ * q) := by
    simpa only [one_mul] using hneq 1 (basisI ℤ) (by simpa [one_mul] using hre0 (basisI ℤ) rfl)
      (by simp)
  have hj0 : quatToVec4 q ≠ quatToVec4 (basisJ ℤ * q) := by
    simpa only [one_mul] using hneq 1 (basisJ ℤ) (by simpa [one_mul] using hre0 (basisJ ℤ) rfl)
      (by simp)
  have hk0 : quatToVec4 q ≠ quatToVec4 (basisK ℤ * q) := by
    simpa only [one_mul] using hneq 1 (basisK ℤ) (by simpa [one_mul] using hre0 (basisK ℤ) rfl)
      (by simp)
  have hij : quatToVec4 (basisI ℤ * q) ≠ quatToVec4 (basisJ ℤ * q) :=
    hneq (basisI ℤ) (basisJ ℤ) (horth _ _ rfl rfl (by simp)) hi_norm
  have hik : quatToVec4 (basisI ℤ * q) ≠ quatToVec4 (basisK ℤ * q) :=
    hneq (basisI ℤ) (basisK ℤ) (horth _ _ rfl rfl (by simp)) hi_norm
  have hjk : quatToVec4 (basisJ ℤ * q) ≠ quatToVec4 (basisK ℤ * q) :=
    hneq (basisJ ℤ) (basisK ℤ) (horth _ _ rfl rfl (by simp)) hj_norm
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hi0, hj0, hk0]),
      Finset.card_insert_of_notMem (by simp [hij, hik]),
      Finset.card_insert_of_notMem (by simp [hjk]),
      Finset.card_singleton]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simpa [dotProduct_self_quatToVec4] using hq
    · exact hnorm (basisI ℤ) hi_norm
    · exact hnorm (basisJ ℤ) hj_norm
    · exact hnorm (basisK ℤ) hk_norm
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    all_goals first
      | exact False.elim (hxy rfl)
      | exact hre0 _ rfl
      | exact (dotProduct_comm _ _).trans (hre0 _ rfl)
      | exact horth _ _ rfl rfl (by simp)

end VectorEmbeddings

/-! ### Multiplication, conjugation, and orthogonal frames (–) -/

section ConjugationAndFrame

variable {R : Type*} [CommRing R]

/-- Multiplication of two pure quaternions expresses the dot and cross products: `q_a * q_b =
-(a ⬝ᵥ b) + q_{a × b}`. -/
theorem vecToQuat_mul_vecToQuat (a b : Fin 3 → R) :
    vecToQuat a * vecToQuat b = -((a ⬝ᵥ b : R) : ℍ[R]) + vecToQuat (a ⨯₃ b) := by
  ext <;> simp [vecToQuat, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- Action of quaternion conjugation `a ↦ q * q_a * q̄` on 3-vectors. -/
def conjVec (q : ℍ[R]) (a : Fin 3 → R) : Fin 3 → R :=
  quatToVec3 (q * vecToQuat a * star q)

/-- Defining formula for `conjVec`. -/
theorem conjVec_def (q : ℍ[R]) (a : Fin 3 → R) :
    conjVec q a = quatToVec3 (q * vecToQuat a * star q) := by
  rfl

/-- Conjugating a pure quaternion `vecToQuat a` by `q` yields a pure quaternion with real part `0`
and imaginary part `conjVec q a`. -/
theorem re_mul_vecToQuat_mul_star (q : ℍ[R]) (a : Fin 3 → R) :
    (q * vecToQuat a * star q).re = 0 := by
  simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    re_vecToQuat, imI_vecToQuat, imJ_vecToQuat, imK_vecToQuat]
  ring

/-- Conjugating `vecToQuat a` by `q` recovers `vecToQuat (conjVec q a)`. -/
theorem vecToQuat_conjVec (q : ℍ[R]) (a : Fin 3 → R) :
    vecToQuat (conjVec q a) = q * vecToQuat a * star q :=
  vecToQuat_quatToVec3_of_re_eq_zero (re_mul_vecToQuat_mul_star q a)

/-- `conjVec q` preserves dot products up to the square of `q.normSq`. -/
theorem conjVec_dotProduct_conjVec (q : ℍ[R]) (a b : Fin 3 → R) :
    conjVec q a ⬝ᵥ conjVec q b = q.normSq ^ 2 * (a ⬝ᵥ b) := by
  have hmul : vecToQuat (conjVec q a) * vecToQuat (conjVec q b) =
      q.normSq • (q * (vecToQuat a * vecToQuat b) * star q) := by
    rw [vecToQuat_conjVec, vecToQuat_conjVec]
    simp only [mul_assoc]
    rw [← mul_assoc (star q) q, star_mul_self, coe_mul_eq_smul, mul_smul_comm, mul_smul_comm]
  have h1 : q * (-((a ⬝ᵥ b : R) : ℍ[R]) + vecToQuat (a ⨯₃ b)) * star q =
      -((a ⬝ᵥ b) • (q * star q)) + q * vecToQuat (a ⨯₃ b) * star q := by
    rw [mul_add, add_mul, mul_neg, neg_mul, mul_coe_eq_smul, smul_mul_assoc]
  have hre := congrArg QuaternionAlgebra.re hmul
  rw [vecToQuat_mul_vecToQuat, vecToQuat_mul_vecToQuat, h1, re_add, re_neg, re_coe, re_vecToQuat,
    add_zero, re_smul, smul_eq_mul, re_add, re_neg, re_smul, smul_eq_mul, self_mul_star, re_coe,
    re_mul_vecToQuat_mul_star, add_zero, mul_neg] at hre
  have hpos := neg_inj.mp hre
  calc
    conjVec q a ⬝ᵥ conjVec q b = q.normSq * (a ⬝ᵥ b * q.normSq) := hpos
    _ = q.normSq ^ 2 * (a ⬝ᵥ b) := by ring

/-- Lemma  (`main.tex` lines 372–375): for `a ∈ ℤ^3` and `q ∈ ℍ[ℤ]`,
`q * q_a * q̄ = q_b` for some `b ∈ ℤ^3` with `b ⬝ᵥ b = (q.normSq)^2 * (a ⬝ᵥ a)` and
`‖b‖ = ‖q‖^2 * ‖a‖`. -/
theorem exists_vecToQuat_eq_conj (a : Fin 3 → ℤ) (q : ℍ[ℤ]) :
    ∃ b : Fin 3 → ℤ, q * vecToQuat a * star q = vecToQuat b ∧
      b ⬝ᵥ b = q.normSq ^ 2 * (a ⬝ᵥ a) ∧
      ‖intVecToEuclidean b‖ =
        (q.normSq : ℝ) * ‖intVecToEuclidean a‖ := by
  refine ⟨conjVec q a, (vecToQuat_conjVec q a).symm, ?_, ?_⟩
  · exact conjVec_dotProduct_conjVec q a a
  · have hqnn : (0 : ℝ) ≤ (q.normSq : ℝ) := by
      exact_mod_cast (normSq_nonneg (a := q))
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hqnn (norm_nonneg _)), mul_pow,
      norm_sq_intVecToEuclidean, norm_sq_intVecToEuclidean,
      conjVec_dotProduct_conjVec]
    push_cast
    ring

/-- The 3-vector corresponding to `q * i * q̄`. -/
def conjBasisI (q : ℍ[R]) : Fin 3 → R := quatToVec3 (q * basisI R * star q)
/-- The 3-vector corresponding to `q * j * q̄`. -/
def conjBasisJ (q : ℍ[R]) : Fin 3 → R := quatToVec3 (q * basisJ R * star q)
/-- The 3-vector corresponding to `q * k * q̄`. -/
def conjBasisK (q : ℍ[R]) : Fin 3 → R := quatToVec3 (q * basisK R * star q)

/-- `conjBasisI q` equals `conjVec q ![1, 0, 0]`. -/
theorem conjBasisI_eq_conjVec (q : ℍ[R]) : conjBasisI q = conjVec q ![1, 0, 0] := rfl
/-- `conjBasisJ q` equals `conjVec q ![0, 1, 0]`. -/
theorem conjBasisJ_eq_conjVec (q : ℍ[R]) : conjBasisJ q = conjVec q ![0, 1, 0] := rfl
/-- `conjBasisK q` equals `conjVec q ![0, 0, 1]`. -/
theorem conjBasisK_eq_conjVec (q : ℍ[R]) : conjBasisK q = conjVec q ![0, 0, 1] := rfl

@[simp]
theorem vecToQuat_conjBasisI (q : ℍ[R]) : vecToQuat (conjBasisI q) = q * basisI R * star q :=
  vecToQuat_conjVec q ![1, 0, 0]

@[simp]
theorem vecToQuat_conjBasisJ (q : ℍ[R]) : vecToQuat (conjBasisJ q) = q * basisJ R * star q :=
  vecToQuat_conjVec q ![0, 1, 0]

@[simp]
theorem vecToQuat_conjBasisK (q : ℍ[R]) : vecToQuat (conjBasisK q) = q * basisK R * star q :=
  vecToQuat_conjVec q ![0, 0, 1]

/-- Squared norm of `conjBasisI q` equals `q.normSq ^ 2`. -/
theorem conjBasisI_dotProduct_self (q : ℍ[R]) : conjBasisI q ⬝ᵥ conjBasisI q = q.normSq ^ 2 := by
  rw [conjBasisI_eq_conjVec, conjVec_dotProduct_conjVec]
  simp [dotProduct, Fin.sum_univ_three]

/-- Squared norm of `conjBasisJ q` equals `q.normSq ^ 2`. -/
theorem conjBasisJ_dotProduct_self (q : ℍ[R]) : conjBasisJ q ⬝ᵥ conjBasisJ q = q.normSq ^ 2 := by
  rw [conjBasisJ_eq_conjVec, conjVec_dotProduct_conjVec]
  simp [dotProduct, Fin.sum_univ_three]

/-- Squared norm of `conjBasisK q` equals `q.normSq ^ 2`. -/
theorem conjBasisK_dotProduct_self (q : ℍ[R]) : conjBasisK q ⬝ᵥ conjBasisK q = q.normSq ^ 2 := by
  rw [conjBasisK_eq_conjVec, conjVec_dotProduct_conjVec]
  simp [dotProduct, Fin.sum_univ_three]

/-- `conjBasisI q` and `conjBasisJ q` are orthogonal. -/
theorem conjBasisI_dotProduct_conjBasisJ (q : ℍ[R]) : conjBasisI q ⬝ᵥ conjBasisJ q = 0 := by
  rw [conjBasisI_eq_conjVec, conjBasisJ_eq_conjVec, conjVec_dotProduct_conjVec]
  simp [dotProduct, Fin.sum_univ_three]

/-- `conjBasisI q` and `conjBasisK q` are orthogonal. -/
theorem conjBasisI_dotProduct_conjBasisK (q : ℍ[R]) : conjBasisI q ⬝ᵥ conjBasisK q = 0 := by
  rw [conjBasisI_eq_conjVec, conjBasisK_eq_conjVec, conjVec_dotProduct_conjVec]
  simp [dotProduct, Fin.sum_univ_three]

/-- `conjBasisJ q` and `conjBasisK q` are orthogonal. -/
theorem conjBasisJ_dotProduct_conjBasisK (q : ℍ[R]) : conjBasisJ q ⬝ᵥ conjBasisK q = 0 := by
  rw [conjBasisJ_eq_conjVec, conjBasisK_eq_conjVec, conjVec_dotProduct_conjVec]
  simp [dotProduct, Fin.sum_univ_three]

/-- Lemma  (`main.tex` lines 386–393): for any nonzero Lipschitz quaternion `q`, the
vectors `{conjBasisI q, conjBasisJ q, conjBasisK q}` form an orthogonal set in
`orthogonalIntSet 3 (q.normSq.natAbs ^ 2) 3`. -/
theorem conj_ijk_mem_orthogonalIntSet {q : ℍ[ℤ]} (hq : q ≠ 0) :
    ({conjBasisI q, conjBasisJ q, conjBasisK q} : Finset (Fin 3 → ℤ)) ∈
      orthogonalIntSet 3 (q.normSq.natAbs ^ 2) 3 := by
  have hnormpos : 0 < q.normSq := by
    rw [normSq_def']
    have hnn : 0 ≤ q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by positivity
    rcases hnn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hq
      ext <;> simp only [QuaternionAlgebra.re_zero, QuaternionAlgebra.imI_zero,
        QuaternionAlgebra.imJ_zero, QuaternionAlgebra.imK_zero] <;>
        nlinarith [sq_nonneg q.re, sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]
  have hnormNat : ((q.normSq.natAbs ^ 2 : ℕ) : ℤ) = q.normSq ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_of_nonneg hnormpos.le]
  have hne_ij : conjBasisI q ≠ conjBasisJ q := by
    intro h
    have hdot := conjBasisI_dotProduct_conjBasisJ q
    rw [h, conjBasisJ_dotProduct_self] at hdot
    nlinarith
  have hne_ik : conjBasisI q ≠ conjBasisK q := by
    intro h
    have hdot := conjBasisI_dotProduct_conjBasisK q
    rw [h, conjBasisK_dotProduct_self] at hdot
    nlinarith
  have hne_jk : conjBasisJ q ≠ conjBasisK q := by
    intro h
    have hdot := conjBasisJ_dotProduct_conjBasisK q
    rw [h, conjBasisK_dotProduct_self] at hdot
    nlinarith
  rw [mem_orthogonalIntSet_iff_dotProduct]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hne_ij, hne_ik]),
      Finset.card_insert_of_notMem (by simp [hne_jk]), Finset.card_singleton]
  · intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · rw [hnormNat]; exact conjBasisI_dotProduct_self q
    · rw [hnormNat]; exact conjBasisJ_dotProduct_self q
    · rw [hnormNat]; exact conjBasisK_dotProduct_self q
  · intro u hu v hv huv
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact absurd rfl huv
    · exact conjBasisI_dotProduct_conjBasisJ q
    · exact conjBasisI_dotProduct_conjBasisK q
    · rw [dotProduct_comm]; exact conjBasisI_dotProduct_conjBasisJ q
    · exact absurd rfl huv
    · exact conjBasisJ_dotProduct_conjBasisK q
    · rw [dotProduct_comm]; exact conjBasisI_dotProduct_conjBasisK q
    · rw [dotProduct_comm]; exact conjBasisJ_dotProduct_conjBasisK q
    · exact absurd rfl huv

end ConjugationAndFrame

/-! ### Primitivity, cyclic symmetries, and Pythagorean quadruples -/

section PrimitivityAndPyth

/-- A Lipschitz quaternion `q : ℍ[ℤ]` is primitive if it has no positive integer divisor `m > 1`
in `ℍ[ℤ]`. -/
def IsPrimitive (q : ℍ[ℤ]) : Prop :=
  ∀ m : ℕ, 0 < m → (∃ q' : ℍ[ℤ], q = (m : ℤ) • q') → m = 1

theorem isPrimitive_def (q : ℍ[ℤ]) :
    IsPrimitive q = ∀ m : ℕ, 0 < m → (∃ q' : ℍ[ℤ], q = (m : ℤ) • q') → m = 1 := by
  rfl

theorem isPrimitive_iff {q : ℍ[ℤ]} :
    IsPrimitive q ↔ ∀ m : ℕ, 0 < m → (∃ q' : ℍ[ℤ], q = (m : ℤ) • q') → m = 1 :=
  Iff.rfl

theorem not_isPrimitive_zero : ¬ IsPrimitive (0 : ℍ[ℤ]) := by
  intro h
  have := h 2 (by omega) ⟨0, by simp⟩
  omega

/-- Primitivity in terms of divisibility of all four integer coordinates. -/
theorem isPrimitive_iff_dvd {q : ℍ[ℤ]} :
    IsPrimitive q ↔
      ∀ m : ℕ, 0 < m →
        ((m : ℤ) ∣ q.re ∧ (m : ℤ) ∣ q.imI ∧ (m : ℤ) ∣ q.imJ ∧ (m : ℤ) ∣ q.imK) → m = 1 := by
  rw [isPrimitive_iff]
  constructor
  · intro h m hm ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩⟩
    exact h m hm ⟨⟨r0, r1, r2, r3⟩, by ext <;> simp [hr0, hr1, hr2, hr3]⟩
  · intro h m hm ⟨q', hq'⟩
    refine h m hm ⟨⟨q'.re, ?_⟩, ⟨q'.imI, ?_⟩, ⟨q'.imJ, ?_⟩, ⟨q'.imK, ?_⟩⟩
    · simpa using congrArg QuaternionAlgebra.re hq'
    · simpa using congrArg QuaternionAlgebra.imI hq'
    · simpa using congrArg QuaternionAlgebra.imJ hq'
    · simpa using congrArg QuaternionAlgebra.imK hq'

/-- Primitivity of `q` is equivalent to having coordinate gcd equal to `1`. -/
theorem isPrimitive_iff_gcd {q : ℍ[ℤ]} :
    IsPrimitive q ↔
      Nat.gcd (Nat.gcd q.re.natAbs q.imI.natAbs) (Nat.gcd q.imJ.natAbs q.imK.natAbs) = 1 := by
  rw [isPrimitive_iff_dvd]
  set g := Nat.gcd (Nat.gcd q.re.natAbs q.imI.natAbs) (Nat.gcd q.imJ.natAbs q.imK.natAbs)
  have hg0 : (g : ℤ) ∣ q.re := Int.natCast_dvd.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hg1 : (g : ℤ) ∣ q.imI := Int.natCast_dvd.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hg2 : (g : ℤ) ∣ q.imJ := Int.natCast_dvd.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hg3 : (g : ℤ) ∣ q.imK := Int.natCast_dvd.mpr
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos g with hgzero | hgpos
    · have h0 : q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0 := by
        have h12 : Nat.gcd q.re.natAbs q.imI.natAbs = 0 :=
          Nat.eq_zero_of_gcd_eq_zero_left hgzero
        have h34 : Nat.gcd q.imJ.natAbs q.imK.natAbs = 0 :=
          Nat.eq_zero_of_gcd_eq_zero_right hgzero
        exact ⟨Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h12),
          Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h12),
          Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h34),
          Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h34)⟩
      have h2 := h 2 (by omega) ⟨⟨0, by simp [h0.1]⟩, ⟨0, by simp [h0.2.1]⟩,
        ⟨0, by simp [h0.2.2.1]⟩, ⟨0, by simp [h0.2.2.2]⟩⟩
      omega
    · exact h g hgpos ⟨hg0, hg1, hg2, hg3⟩
  · intro hg1' m _ hm
    have hdvd : m ∣ g := Nat.dvd_gcd
      (Nat.dvd_gcd (Int.natCast_dvd.mp hm.1) (Int.natCast_dvd.mp hm.2.1))
      (Nat.dvd_gcd (Int.natCast_dvd.mp hm.2.2.1) (Int.natCast_dvd.mp hm.2.2.2))
    rw [hg1'] at hdvd
    exact Nat.dvd_one.mp hdvd

theorem isPrimitive_neg_iff {q : ℍ[ℤ]} : IsPrimitive (-q) ↔ IsPrimitive q := by
  simp [isPrimitive_iff_gcd]

theorem isPrimitive_vecToQuat_iff {a : Fin 3 → ℤ} :
    IsPrimitive (vecToQuat a) ↔
      Nat.gcd (a 0).natAbs (Nat.gcd (a 1).natAbs (a 2).natAbs) = 1 := by
  rw [isPrimitive_iff_gcd]
  simp [vecToQuat, Nat.gcd_zero_left]

/-- Any integral vector `a : Fin 3 → ℤ` with `a ⬝ᵥ a = N^2` (`0 < N`) splits as `a = g • a'` with
`a' ⬝ᵥ a' = Q^2`, `N = g * Q`, and `vecToQuat a'` primitive. -/
theorem exists_primitive_div_of_dotProduct_eq_sq {a : Fin 3 → ℤ} {N : ℕ} (hN : 0 < N)
    (ha : a ⬝ᵥ a = (N : ℤ) ^ 2) :
    ∃ (g Q : ℕ) (a' : Fin 3 → ℤ), 0 < g ∧ 0 < Q ∧ N = g * Q ∧
      IsPrimitive (vecToQuat a') ∧ a = (g : ℤ) • a' ∧ a' ⬝ᵥ a' = (Q : ℤ) ^ 2 := by
  let g := Nat.gcd (a 0).natAbs (Nat.gcd (a 1).natAbs (a 2).natAbs)
  have hgpos : 0 < g := by
    by_contra h
    have hg0 : g = 0 := by omega
    have h0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
    have h12 := Nat.eq_zero_of_gcd_eq_zero_right hg0
    have ha0 : a 0 = 0 := Int.natAbs_eq_zero.mp h0
    have ha1 : a 1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h12)
    have ha2 : a 2 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h12)
    rw [dotProduct, Fin.sum_univ_three, ha0, ha1, ha2] at ha
    simp only [zero_mul, add_zero] at ha
    have hNz : (N : ℤ) = 0 := by nlinarith
    exact hN.ne' (Int.natCast_eq_zero.mp hNz)
  have hdvd : ∀ i : Fin 3, (g : ℤ) ∣ a i := fun i ↦ by
    fin_cases i
    · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    · exact Int.natCast_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    · exact Int.natCast_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  let a' : Fin 3 → ℤ := fun i ↦ a i / (g : ℤ)
  have hmul : a = (g : ℤ) • a' := by
    ext i
    simp [a', Int.mul_ediv_cancel' (hdvd i)]
  have hg_sq : g ^ 2 ∣ N ^ 2 := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [← ha, hmul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    exact dvd_mul_right _ _
  have hg_dvd_N : g ∣ N := (Nat.pow_dvd_pow_iff two_ne_zero).mp hg_sq
  let Q := N / g
  have hNQ : N = g * Q := (Nat.mul_div_cancel' hg_dvd_N).symm
  have hQpos : 0 < Q := Nat.div_pos (Nat.le_of_dvd hN hg_dvd_N) hgpos
  refine ⟨g, Q, a', hgpos, hQpos, hNQ, ?_, hmul, ?_⟩
  · rw [isPrimitive_vecToQuat_iff]
    by_contra hne1
    set d := Nat.gcd (a' 0).natAbs (Nat.gcd (a' 1).natAbs (a' 2).natAbs)
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd0' : d = 0 := by omega
      have ha'0 : a' 0 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left hd0')
      have h12 := Nat.eq_zero_of_gcd_eq_zero_right hd0'
      have ha'1 : a' 1 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_left h12)
      have ha'2 : a' 2 = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_gcd_eq_zero_right h12)
      have hall0 : a = 0 := by rw [hmul]; ext i; fin_cases i <;> simp [ha'0, ha'1, ha'2]
      rw [hall0, dotProduct_zero] at ha
      exact (Nat.cast_ne_zero (R := ℤ)).mpr (pow_ne_zero 2 hN.ne') ha.symm
    have hd_dvd : ∀ i : Fin 3, (d : ℤ) ∣ a' i := fun i ↦ by
      fin_cases i
      · exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      · exact Int.natCast_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
      · exact Int.natCast_dvd.mpr (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    have hgd_dvd : ∀ i : Fin 3, g * d ∣ (a i).natAbs := fun i ↦ by
      rw [hmul, Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_dvd_mul_left g (Int.natCast_dvd.mp (hd_dvd i))
    have hgd_dvd_g : g * d ∣ g :=
      Nat.dvd_gcd (hgd_dvd 0) (Nat.dvd_gcd (hgd_dvd 1) (hgd_dvd 2))
    have hd1 : d ∣ 1 := by
      rcases hgd_dvd_g with ⟨k, hk⟩
      have hk1 : d * k = 1 := Nat.eq_of_mul_eq_mul_left hgpos (by linarith)
      exact ⟨k, hk1.symm⟩
    exact hne1 (Nat.dvd_one.mp hd1)
  · have hg2 : (g : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hgpos.ne')
    refine mul_left_cancel₀ hg2 ?_
    calc
      (g : ℤ) ^ 2 * (a' ⬝ᵥ a') = ((g : ℤ) • a') ⬝ᵥ ((g : ℤ) • a') := by
        simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
        ring
      _ = (N : ℤ) ^ 2 := by rw [← hmul, ha]
      _ = (g : ℤ) ^ 2 * (Q : ℤ) ^ 2 := by rw [hNQ]; push_cast; ring

variable (R) in
/-- Cyclic permutation automorphism of `ℍ[R]` sending `i ↦ j ↦ k ↦ i`. -/
def cyclicPermRingEquiv [CommRing R] : ℍ[R] ≃+* ℍ[R] where
  toFun q := ⟨q.re, q.imK, q.imI, q.imJ⟩
  invFun q := ⟨q.re, q.imJ, q.imK, q.imI⟩
  left_inv q := by cases q; rfl
  right_inv q := by cases q; rfl
  map_mul' p q := by ext <;> simp <;> ring
  map_add' p q := by ext <;> rfl

section CyclicPerm

variable {R : Type*} [CommRing R]

@[simp]
theorem cyclicPermRingEquiv_basisI :
    cyclicPermRingEquiv R (basisI R) = basisJ R := rfl

@[simp]
theorem cyclicPermRingEquiv_basisJ :
    cyclicPermRingEquiv R (basisJ R) = basisK R := rfl

@[simp]
theorem cyclicPermRingEquiv_basisK :
    cyclicPermRingEquiv R (basisK R) = basisI R := rfl

@[simp]
theorem cyclicPermRingEquiv_symm_basisJ :
    (cyclicPermRingEquiv R).symm (basisJ R) = basisI R := rfl

@[simp]
theorem cyclicPermRingEquiv_symm_basisK :
    (cyclicPermRingEquiv R).symm (basisK R) = basisJ R := rfl

@[simp]
theorem cyclicPermRingEquiv_symm_basisI :
    (cyclicPermRingEquiv R).symm (basisI R) = basisK R := rfl

@[simp]
theorem cyclicPermRingEquiv_star (q : ℍ[R]) :
    cyclicPermRingEquiv R (star q) = star (cyclicPermRingEquiv R q) := by
  ext <;> simp [cyclicPermRingEquiv]

@[simp]
theorem cyclicPermRingEquiv_symm_star (q : ℍ[R]) :
    (cyclicPermRingEquiv R).symm (star q) = star ((cyclicPermRingEquiv R).symm q) := by
  ext <;> simp [cyclicPermRingEquiv]

/-- Cyclic permutation acts on pure quaternions by permuting coordinates `(a₂, a₀, a₁)`. -/
theorem cyclicPermRingEquiv_vecToQuat (a : Fin 3 → R) :
    cyclicPermRingEquiv R (vecToQuat a) = vecToQuat ![a 2, a 0, a 1] := rfl

/-- Inverse cyclic permutation acts on pure quaternions by permuting coordinates `(a₁, a₂, a₀)`. -/
theorem cyclicPermRingEquiv_symm_vecToQuat (a : Fin 3 → R) :
    (cyclicPermRingEquiv R).symm (vecToQuat a) = vecToQuat ![a 1, a 2, a 0] := rfl

end CyclicPerm

theorem isPrimitive_cyclicPermRingEquiv {q : ℍ[ℤ]} :
    IsPrimitive (cyclicPermRingEquiv ℤ q) ↔ IsPrimitive q := by
  rw [isPrimitive_iff_dvd, isPrimitive_iff_dvd]
  constructor <;> intro h m hm hdiv
  · exact h m hm ⟨hdiv.1, hdiv.2.2.2, hdiv.2.1, hdiv.2.2.1⟩
  · exact h m hm ⟨hdiv.1, hdiv.2.2.1, hdiv.2.2.2, hdiv.2.1⟩

private lemma gaussianInt_factor_norm_eq_mul (m n : ℕ) (hm : 0 < m)
    (z : GaussianInt) (hz : z.norm = (m : ℤ) * n)
    (hcop : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n → ¬ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im)) :
    ∃ α β : GaussianInt, α.norm = n ∧ β.norm = m ∧ α * β = z := by
  induction m using Nat.strong_induction_on generalizing z with
  | ind m ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl | hm1
    · exact ⟨z, 1, by simpa using hz, by simp, mul_one z⟩
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      rcases eq_or_ne (p % 4) 3 with hp3 | hp3
      · have hp_dvd_z : (p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im := by
          obtain ⟨m₀, hm₀⟩ := hpm
          have hpz : (p : GaussianInt) ∣ z * star z := by
            have hnorm : z * star z = ((m * n : ℕ) : GaussianInt) := by
              rw [← Zsqrtd.norm_eq_mul_conj]
              ext <;> simp [hz]
            rw [hnorm, hm₀]
            refine ⟨((m₀ * n : ℕ) : GaussianInt), ?_⟩
            push_cast
            ring
          have : Fact p.Prime := ⟨hp⟩
          have hp_prime : Prime (p : GaussianInt) :=
            GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
          have hdiv : (p : GaussianInt) ∣ z ∨ (p : GaussianInt) ∣ star z :=
            hp_prime.dvd_or_dvd hpz
          have hdz : (p : GaussianInt) ∣ z := by
            rcases hdiv with h | ⟨w, hw⟩
            · exact h
            · refine ⟨star w, ?_⟩
              have hstar := congrArg star hw
              simpa [star_mul, star_natCast, mul_comm] using hstar
          rcases hdz with ⟨w, rfl⟩
          exact ⟨⟨w.re, by simp⟩, ⟨w.im, by simp⟩⟩
        have hpn : ¬ p ∣ n := fun hdiv ↦ hcop p hp hpm hdiv hp_dvd_z
        have hp_sq_mn : p ^ 2 ∣ m * n := by
          rw [← Int.natCast_dvd_natCast]
          push_cast
          rw [← hz, Zsqrtd.norm_def]
          rcases hp_dvd_z with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
          refine ⟨x ^ 2 + y ^ 2, ?_⟩
          rw [hx, hy]
          ring
        have hp_sq_m : p ^ 2 ∣ m :=
          ((hp.coprime_iff_not_dvd.mpr hpn).pow_left 2).dvd_of_dvd_mul_right hp_sq_mn
        obtain ⟨m', hm'⟩ := hp_sq_m
        have hm'pos : 0 < m' := by
          by_contra h0
          have : m' = 0 := by omega
          rw [this, mul_zero] at hm'
          omega
        have hm'lt : m' < m := by
          have hp1 : 1 < p := hp.one_lt
          have hp2 : 1 < p ^ 2 := by nlinarith
          nlinarith
        rcases hp_dvd_z with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        let z' : GaussianInt := ⟨x, y⟩
        have hz_eq : z = (p : GaussianInt) * z' := by
          ext <;> simp [z', hx, hy, mul_comm]
        have hz'norm : z'.norm = (m' : ℤ) * n := by
          have hp2ne : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.natCast_ne_zero.mpr hp.ne_zero)
          refine mul_left_cancel₀ hp2ne ?_
          have hnorm := congrArg Zsqrtd.norm hz_eq
          rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast] at hnorm
          calc
            (p : ℤ) ^ 2 * z'.norm = (p : ℤ) * (p : ℤ) * z'.norm := by ring
            _ = z.norm := hnorm.symm
            _ = (m : ℤ) * n := hz
            _ = (p : ℤ) ^ 2 * ((m' : ℤ) * n) := by rw [hm']; push_cast; ring
        have hcop' : ∀ q : ℕ, q.Prime → q ∣ m' → q ∣ n →
            ¬ ((q : ℤ) ∣ z'.re ∧ (q : ℤ) ∣ z'.im) := by
          intro q hq hqm' hqn ⟨hqx, hqy⟩
          refine hcop q hq (dvd_trans hqm' ⟨p ^ 2, by rw [hm', mul_comm]⟩) hqn ⟨?_, ?_⟩
          · rw [hx]; exact dvd_mul_of_dvd_right hqx _
          · rw [hy]; exact dvd_mul_of_dvd_right hqy _
        obtain ⟨α, β', hα, hβ', hmul'⟩ := ih m' hm'lt hm'pos z' hz'norm hcop'
        refine ⟨α, (p : GaussianInt) * β', hα, ?_, ?_⟩
        · rw [Zsqrtd.norm_mul, Zsqrtd.norm_natCast, hβ', hm']
          push_cast; ring
        · rw [hz_eq, ← hmul']
          ring
      · have : Fact p.Prime := ⟨hp⟩
        obtain ⟨x, y, hxy⟩ := Nat.Prime.sq_add_sq hp3
        let γ : GaussianInt := ⟨(x : ℤ), (y : ℤ)⟩
        have hγnorm : γ.norm = (p : ℤ) := by
          simp [γ, Zsqrtd.norm_def, ← hxy]
          ring
        have hγirred : Irreducible γ := by
          refine ⟨fun hunit ↦ ?_, fun a b hab ↦ ?_⟩
          · rw [← Zsqrtd.norm_eq_one_iff' (by omega) γ, hγnorm] at hunit
            have : p = 1 := by omega
            exact hp.ne_one this
          · have hnorm := congrArg Zsqrtd.norm hab
            rw [hγnorm, Zsqrtd.norm_mul] at hnorm
            have hp_nat : p = a.norm.natAbs * b.norm.natAbs := by
              rw [← Int.natAbs_natCast p, hnorm, Int.natAbs_mul]
            rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, hp_nat⟩ with h1 | hp'
            · left
              rw [← Zsqrtd.norm_eq_one_iff, h1]
            · right
              have hb1 : b.norm.natAbs = 1 := by
                have hppos : 0 < p := hp.pos
                nlinarith
              rw [← Zsqrtd.norm_eq_one_iff, hb1]
        have hγprime : Prime γ := _root_.irreducible_iff_prime.mp hγirred
        have hγ_dvd : γ ∣ z * star z := by
          obtain ⟨m₀, hm₀⟩ := hpm
          have hnorm : z * star z = ((m * n : ℕ) : GaussianInt) := by
            rw [← Zsqrtd.norm_eq_mul_conj]
            ext <;> simp [hz]
          rw [hnorm, hm₀]
          have hp_fac : (p : GaussianInt) = γ * star γ := by
            rw [← Zsqrtd.norm_eq_mul_conj, hγnorm]
            norm_cast
          refine ⟨star γ * ((m₀ * n : ℕ) : GaussianInt), ?_⟩
          calc
            ((p * m₀ * n : ℕ) : GaussianInt) =
                (p : GaussianInt) * ((m₀ * n : ℕ) : GaussianInt) := by
              push_cast; ring
            _ = γ * (star γ * ((m₀ * n : ℕ) : GaussianInt)) := by rw [hp_fac, mul_assoc]
        obtain ⟨γ₀, hγ₀norm, hγ₀dvd⟩ : ∃ γ₀ : GaussianInt, γ₀.norm = p ∧ γ₀ ∣ z := by
          rcases hγprime.dvd_or_dvd hγ_dvd with h | ⟨w, hw⟩
          · exact ⟨γ, hγnorm, h⟩
          · refine ⟨star γ, ?_, star w, ?_⟩
            · calc
                (star γ).norm = γ.norm := by simp [Zsqrtd.norm_def]
                _ = p := hγnorm
            · have hstar := congrArg star hw
              simpa [star_mul, star_star, mul_comm] using hstar
        obtain ⟨z', hz'⟩ := hγ₀dvd
        obtain ⟨m', hm'⟩ := hpm
        have hm'pos : 0 < m' := by
          by_contra h0
          have : m' = 0 := by omega
          rw [this, mul_zero] at hm'
          omega
        have hm'lt : m' < m := by
          have hp1 : 1 < p := hp.one_lt
          calc
            m' = 1 * m' := (one_mul m').symm
            _ < p * m' := Nat.mul_lt_mul_of_pos_right hp1 hm'pos
            _ = m := hm'.symm
        have hz'norm : z'.norm = (m' : ℤ) * n := by
          have hpne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
          refine mul_left_cancel₀ hpne ?_
          have hnorm := congrArg Zsqrtd.norm hz'
          rw [Zsqrtd.norm_mul, hγ₀norm] at hnorm
          rw [← hnorm, hz, hm']
          push_cast
          ring
        have hcop' : ∀ q : ℕ, q.Prime → q ∣ m' → q ∣ n →
            ¬ ((q : ℤ) ∣ z'.re ∧ (q : ℤ) ∣ z'.im) := by
          intro q hq hqm' hqn ⟨hqre, hqim⟩
          refine hcop q hq (dvd_trans hqm' ⟨p, by rw [hm', mul_comm]⟩) hqn ⟨?_, ?_⟩
          · rw [hz', Zsqrtd.re_mul]
            refine dvd_add (dvd_mul_of_dvd_right hqre _) ?_
            exact dvd_mul_of_dvd_right hqim _
          · rw [hz', Zsqrtd.im_mul]
            exact dvd_add (dvd_mul_of_dvd_right hqim _) (dvd_mul_of_dvd_right hqre _)
        obtain ⟨α, β', hα, hβ', hmul'⟩ := ih m' hm'lt hm'pos z' hz'norm hcop'
        refine ⟨α, γ₀ * β', hα, ?_, ?_⟩
        · rw [Zsqrtd.norm_mul, hγ₀norm, hβ', hm']
          push_cast; ring
        · rw [hz', ← hmul']
          ring

private lemma exists_conj_basisI_of_odd_first {a : Fin 3 → ℤ} {r : ℕ} (hr : 0 < r)
    (ha : a ⬝ᵥ a = (r : ℤ) ^ 2) (hodd : Odd (a 0)) (heven1 : Even (a 1)) (heven2 : Even (a 2))
    (hprim : IsPrimitive (vecToQuat a)) :
    ∃ q : ℍ[ℤ], q.normSq = (r : ℤ) ∧ q * basisI ℤ * star q = vecToQuat a := by
  have ha0 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = (r : ℤ) ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using ha
  have hsq_le : a 0 ^ 2 ≤ (r : ℤ) ^ 2 := by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2)]
  obtain ⟨hr_ge, hr_le'⟩ := abs_le_of_sq_le_sq' hsq_le (by omega)
  rcases heven1 with ⟨b₁, hb₁⟩
  rcases heven2 with ⟨b₂, hb₂⟩
  have ha1 : a 1 = 2 * b₁ := by omega
  have ha2 : a 2 = 2 * b₂ := by omega
  by_cases hbzero : b₁ = 0 ∧ b₂ = 0
  · have ha1z : a 1 = 0 := by omega
    have ha2z : a 2 = 0 := by omega
    have hsq1 : a 0 ^ 2 = (r : ℤ) ^ 2 := by
      rw [ha1z, ha2z] at ha0
      nlinarith
    have ha0_abs : (a 0).natAbs = r := by
      have : (a 0).natAbs ^ 2 = r ^ 2 := by zify; simpa [sq] using hsq1
      exact (Nat.pow_left_inj two_ne_zero).mp this
    have hr1 : r = 1 := by
      by_contra hr1'
      have hgt : 0 < r := hr
      have hdiv := (isPrimitive_iff_dvd.mp hprim) r hgt ⟨⟨0, by simp⟩,
        ⟨if a 0 = (r : ℤ) then 1 else -1, by
          simp only [vecToQuat]
          rcases Int.natAbs_eq (a 0) with hpos | hneg
          · have h1 : a 0 = (r : ℤ) := by rw [hpos, ha0_abs]
            simp [h1]
          · have h1 : a 0 = -(r : ℤ) := by rw [hneg, ha0_abs]
            simp [h1]⟩,
        ⟨0, by simp [ha1z]⟩, ⟨0, by simp [ha2z]⟩⟩
      exact hr1' hdiv
    subst hr1
    rcases Int.natAbs_eq (a 0) with hpos | hneg
    · have h1 : a 0 = 1 := by omega
      refine ⟨1, by simp, ?_⟩
      ext <;> simp [vecToQuat, h1, ha1z, ha2z]
    · have h1 : a 0 = -1 := by omega
      refine ⟨basisJ ℤ, by simp, ?_⟩
      ext <;> simp [vecToQuat, h1, ha1z, ha2z]
  · have hposprod : 0 < ((r : ℤ) - a 0) * ((r : ℤ) + a 0) := by
      have heq : ((r : ℤ) - a 0) * ((r : ℤ) + a 0) = 4 * (b₁ ^ 2 + b₂ ^ 2) := by
        calc
          ((r : ℤ) - a 0) * ((r : ℤ) + a 0) = (r : ℤ) ^ 2 - a 0 ^ 2 := by ring
          _ = a 1 ^ 2 + a 2 ^ 2 := by linarith
          _ = 4 * (b₁ ^ 2 + b₂ ^ 2) := by rw [ha1, ha2]; ring
      rw [heq]
      have hsqpos : 0 < b₁ ^ 2 + b₂ ^ 2 := by
        by_contra hle
        have hb1z : b₁ = 0 := by nlinarith [sq_nonneg b₂]
        have hb2z : b₂ = 0 := by nlinarith [sq_nonneg b₁]
        exact hbzero ⟨hb1z, hb2z⟩
      omega
    have hrm_pos : 0 < (r : ℤ) - a 0 := by nlinarith [show 0 ≤ (r : ℤ) + a 0 by omega]
    have hrp_pos : 0 < (r : ℤ) + a 0 := by nlinarith [show 0 ≤ (r : ℤ) - a 0 by omega]
    have hpar_r : Odd (r : ℤ) := by
      rcases Int.even_or_odd (r : ℤ) with ⟨k, hk⟩ | hr_odd
      · have : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) % 4 = ((r : ℤ) ^ 2) % 4 := by rw [ha0]
        rcases hodd with ⟨s, hs⟩
        have h2s : (2 * s + 1) ^ 2 % 4 = 1 := by ring_nf; omega
        have h4b1 : (2 * b₁) ^ 2 % 4 = 0 := by ring_nf; omega
        have h4b2 : (2 * b₂) ^ 2 % 4 = 0 := by ring_nf; omega
        have h4k : (k + k) ^ 2 % 4 = 0 := by ring_nf; omega
        rw [hs, ha1, ha2, hk] at ha0
        omega
      · exact hr_odd
    have hm_even : Even ((r : ℤ) - a 0) := by
      rcases hodd with ⟨s, hs⟩
      rcases hpar_r with ⟨t, ht⟩
      exact ⟨t - s, by omega⟩
    have hn_even : Even ((r : ℤ) + a 0) := by
      rcases hodd with ⟨s, hs⟩
      rcases hpar_r with ⟨t, ht⟩
      exact ⟨t + s + 1, by omega⟩
    let m := (((r : ℤ) - a 0) / 2).toNat
    let n := (((r : ℤ) + a 0) / 2).toNat
    have hm_cast : (m : ℤ) = ((r : ℤ) - a 0) / 2 := Int.toNat_of_nonneg (by omega)
    have hn_cast : (n : ℤ) = ((r : ℤ) + a 0) / 2 := Int.toNat_of_nonneg (by omega)
    have hm2 : 2 * (m : ℤ) = (r : ℤ) - a 0 := by
      rcases hm_even with ⟨k, hk⟩
      omega
    have hn2 : 2 * (n : ℤ) = (r : ℤ) + a 0 := by
      rcases hn_even with ⟨k, hk⟩
      omega
    have hmpos : 0 < m := by omega
    have hnpos : 0 < n := by omega
    let z : GaussianInt := ⟨b₁, b₂⟩
    have hznorm : z.norm = (m : ℤ) * n := by
      rw [Zsqrtd.norm_def]
      dsimp [z]
      have h4 : 4 * (b₁ ^ 2 + b₂ ^ 2) = (2 * (m : ℤ)) * (2 * (n : ℤ)) := by
        rw [hm2, hn2]
        calc
          4 * (b₁ ^ 2 + b₂ ^ 2) = a 1 ^ 2 + a 2 ^ 2 := by rw [ha1, ha2]; ring
          _ = (r : ℤ) ^ 2 - a 0 ^ 2 := by linarith
          _ = ((r : ℤ) - a 0) * ((r : ℤ) + a 0) := by ring
      linarith
    have hcop : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ n → ¬ ((p : ℤ) ∣ z.re ∧ (p : ℤ) ∣ z.im) := by
      intro p hp hpm hpn ⟨hzre, hzim⟩
      have hpm' : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpn' : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
      have hpa0 : (p : ℤ) ∣ a 0 := by
        have ha0eq : a 0 = (n : ℤ) - m := by linarith
        rw [ha0eq]
        exact dvd_sub hpn' hpm'
      have hpa1 : (p : ℤ) ∣ a 1 := by rw [ha1]; exact dvd_mul_of_dvd_right hzre 2
      have hpa2 : (p : ℤ) ∣ a 2 := by rw [ha2]; exact dvd_mul_of_dvd_right hzim 2
      have hp1 : p = 1 := isPrimitive_iff_dvd.mp hprim p hp.pos
        ⟨⟨0, by simp⟩, hpa0, hpa1, hpa2⟩
      exact hp.ne_one hp1
    obtain ⟨α, β, hαnorm, hβnorm, hmul⟩ :=
      gaussianInt_factor_norm_eq_mul m n hmpos z hznorm hcop
    let q : ℍ[ℤ] := ⟨α.re, α.im, -β.im, β.re⟩
    have hα_sq : α.re ^ 2 + α.im ^ 2 = (n : ℤ) := by
      rw [← hαnorm, Zsqrtd.norm_def]
      ring
    have hβ_sq : β.re ^ 2 + β.im ^ 2 = (m : ℤ) := by
      rw [← hβnorm, Zsqrtd.norm_def]
      ring
    refine ⟨q, ?_, ?_⟩
    · rw [normSq_def']
      dsimp [q]
      linarith
    · have hre_mul : α.re * β.re - α.im * β.im = b₁ := by
        have h1 := congrArg Zsqrtd.re hmul
        simp [z, Zsqrtd.re_mul] at h1
        linarith
      have him_mul : α.re * β.im + α.im * β.re = b₂ := by
        have h1 := congrArg Zsqrtd.im hmul
        simp [z, Zsqrtd.im_mul] at h1
        linarith
      have h0_eq : (q * basisI ℤ * star q).re = 0 := by
        simp [q]; ring
      have h1_eq : (q * basisI ℤ * star q).imI =
          (α.re ^ 2 + α.im ^ 2) - (β.re ^ 2 + β.im ^ 2) := by
        simp [q]; ring
      have h2_eq : (q * basisI ℤ * star q).imJ = 2 * (α.re * β.re - α.im * β.im) := by
        simp [q]; ring
      have h3_eq : (q * basisI ℤ * star q).imK = 2 * (α.re * β.im + α.im * β.re) := by
        simp [q]; ring
      ext
      · rw [h0_eq, re_vecToQuat]
      · rw [h1_eq, imI_vecToQuat]
        linarith
      · rw [h2_eq, imJ_vecToQuat, ha1]
        linarith
      · rw [h3_eq, imK_vecToQuat, ha2]
        linarith

/-- Dot-product form of Proposition  (`main.tex` lines 411–414): if `a ∈ ℤ^3`
satisfies `a ⬝ᵥ a = r^2` with `r > 0` and `vecToQuat a` is primitive, then there exists
`q ∈ ℍ[ℤ]` with `q.normSq = r` and `vecToQuat a ∈ {q i q̄, q j q̄, q k q̄}`. -/
theorem exists_conj_unit_eq_vecToQuat_of_dotProduct {a : Fin 3 → ℤ} {r : ℕ} (hr : 0 < r)
    (ha : a ⬝ᵥ a = (r : ℤ) ^ 2) (hprim : IsPrimitive (vecToQuat a)) :
    ∃ q : ℍ[ℤ], q.normSq = (r : ℤ) ∧
      vecToQuat a ∈ ({q * basisI ℤ * star q, q * basisJ ℤ * star q, q * basisK ℤ * star q} :
        Set ℍ[ℤ]) := by
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = (r : ℤ) ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using ha
  have hmod : ∀ x : ℤ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := fun x ↦ by
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · left; rw [hk]; ring_nf; omega
    · right; rw [hk]; ring_nf; omega
  have hpar0 : ∀ x : ℤ, x ^ 2 % 4 = 0 ↔ Even x := fun x ↦ by
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨fun _ ↦ ⟨k, hk⟩, fun _ ↦ ?_⟩; rw [hk]; ring_nf; omega
    · refine ⟨fun h ↦ ?_, fun he ↦ ?_⟩
      · rw [hk] at h; ring_nf at h; omega
      · exfalso; rcases he with ⟨t, ht⟩; omega
  have hpar1 : ∀ x : ℤ, x ^ 2 % 4 = 1 ↔ Odd x := fun x ↦ by
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨fun h ↦ ?_, fun ho ↦ ?_⟩
      · rw [hk] at h; ring_nf at h; omega
      · exfalso; rcases ho with ⟨t, ht⟩; omega
    · refine ⟨fun _ ↦ ⟨k, hk⟩, fun _ ↦ ?_⟩; rw [hk]; ring_nf; omega
  have hr_odd : Odd (r : ℤ) := by
    by_contra hne
    have hre : Even (r : ℤ) := Int.not_odd_iff_even.mp hne
    have hr4 : ((r : ℤ) ^ 2) % 4 = 0 := (hpar0 _).mpr hre
    have h0 := hmod (a 0)
    have h1 := hmod (a 1)
    have h2 := hmod (a 2)
    have hsum : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) % 4 = 0 := by rw [ha_sq, hr4]
    have hall0 : a 0 ^ 2 % 4 = 0 ∧ a 1 ^ 2 % 4 = 0 ∧ a 2 ^ 2 % 4 = 0 := by omega
    obtain ⟨b0, hb0⟩ := (hpar0 _).mp hall0.1
    obtain ⟨b1, hb1⟩ := (hpar0 _).mp hall0.2.1
    obtain ⟨b2, hb2⟩ := (hpar0 _).mp hall0.2.2
    have hdiv := isPrimitive_iff_dvd.mp hprim 2 (by omega)
      ⟨⟨0, by simp⟩, ⟨b0, by simp; omega⟩, ⟨b1, by simp; omega⟩, ⟨b2, by simp; omega⟩⟩
    omega
  have hr1 : ((r : ℤ) ^ 2) % 4 = 1 := (hpar1 _).mpr hr_odd
  have h0 := hmod (a 0)
  have h1 := hmod (a 1)
  have h2 := hmod (a 2)
  have hsum : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) % 4 = 1 := by rw [ha_sq, hr1]
  have hcases : (Odd (a 0) ∧ Even (a 1) ∧ Even (a 2)) ∨
      (Even (a 0) ∧ Odd (a 1) ∧ Even (a 2)) ∨
      (Even (a 0) ∧ Even (a 1) ∧ Odd (a 2)) := by
    rcases h0 with h00 | h01 <;> rcases h1 with h10 | h11 <;> rcases h2 with h20 | h21
    all_goals try omega
    · exact Or.inr (Or.inr ⟨(hpar0 _).mp h00, (hpar0 _).mp h10, (hpar1 _).mp h21⟩)
    · exact Or.inr (Or.inl ⟨(hpar0 _).mp h00, (hpar1 _).mp h11, (hpar0 _).mp h20⟩)
    · exact Or.inl ⟨(hpar1 _).mp h01, (hpar0 _).mp h10, (hpar0 _).mp h20⟩
  rcases hcases with ⟨ho0, he1, he2⟩ | ⟨he0, ho1, he2⟩ | ⟨he0, he1, ho2⟩
  · obtain ⟨q, hqn, hqeq⟩ := exists_conj_basisI_of_odd_first hr ha ho0 he1 he2 hprim
    exact ⟨q, hqn, Or.inl hqeq.symm⟩
  · let a' : Fin 3 → ℤ := ![a 1, a 2, a 0]
    have ha' : a' ⬝ᵥ a' = (r : ℤ) ^ 2 := by
      calc
        a' ⬝ᵥ a' = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
          simp [a', dotProduct, Fin.sum_univ_three]
          ring
        _ = (r : ℤ) ^ 2 := ha_sq
    have hprim' : IsPrimitive (vecToQuat a') := by
      rwa [show vecToQuat a' = (cyclicPermRingEquiv ℤ).symm (vecToQuat a) from rfl,
        ← isPrimitive_cyclicPermRingEquiv, RingEquiv.apply_symm_apply]
    obtain ⟨q₀, hqn, hqeq⟩ := exists_conj_basisI_of_odd_first hr ha' ho1 he2 he0 hprim'
    let q := cyclicPermRingEquiv ℤ q₀
    refine ⟨q, ?_, Or.inr (Or.inl ?_)⟩
    · calc
        q.normSq = q₀.normSq := by simp [q, cyclicPermRingEquiv, normSq_def']; ring
        _ = (r : ℤ) := hqn
    · have hmap := congrArg (cyclicPermRingEquiv ℤ) hqeq
      simp only [map_mul, cyclicPermRingEquiv_basisI, cyclicPermRingEquiv_star,
        cyclicPermRingEquiv_vecToQuat] at hmap
      have ha'_perm : ![a' 2, a' 0, a' 1] = a := by ext i; fin_cases i <;> rfl
      rw [ha'_perm] at hmap
      exact hmap.symm
  · let a' : Fin 3 → ℤ := ![a 2, a 0, a 1]
    have ha' : a' ⬝ᵥ a' = (r : ℤ) ^ 2 := by
      calc
        a' ⬝ᵥ a' = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
          simp [a', dotProduct, Fin.sum_univ_three]
          ring
        _ = (r : ℤ) ^ 2 := ha_sq
    have hprim' : IsPrimitive (vecToQuat a') := by
      rwa [show vecToQuat a' = cyclicPermRingEquiv ℤ (vecToQuat a) from rfl,
        isPrimitive_cyclicPermRingEquiv]
    obtain ⟨q₀, hqn, hqeq⟩ := exists_conj_basisI_of_odd_first hr ha' ho2 he0 he1 hprim'
    let q := (cyclicPermRingEquiv ℤ).symm q₀
    refine ⟨q, ?_, Or.inr (Or.inr ?_)⟩
    · calc
        q.normSq = q₀.normSq := by simp [q, cyclicPermRingEquiv, normSq_def']; ring
        _ = (r : ℤ) := hqn
    · have hmap := congrArg (cyclicPermRingEquiv ℤ).symm hqeq
      simp only [map_mul, cyclicPermRingEquiv_symm_basisI, cyclicPermRingEquiv_symm_star,
        cyclicPermRingEquiv_symm_vecToQuat] at hmap
      have ha'_perm : ![a' 1, a' 2, a' 0] = a := by ext i; fin_cases i <;> rfl
      rw [ha'_perm] at hmap
      exact hmap.symm

/-- Proposition  (`main.tex` lines 411–414): if `a ∈ ℤ^3`,
`‖intVecToEuclidean a‖ = r` for a positive integer `r`, and `vecToQuat a` is primitive, then
`vecToQuat a ∈ {q i q̄, q j q̄, q k q̄}` for some `q ∈ ℍ[ℤ]`. -/
theorem exists_conj_unit_eq_vecToQuat {a : Fin 3 → ℤ} {r : ℕ} (hr : 0 < r)
    (ha : ‖intVecToEuclidean a‖ = (r : ℝ)) (hprim : IsPrimitive (vecToQuat a)) :
    ∃ q : ℍ[ℤ],
      vecToQuat a ∈ ({q * basisI ℤ * star q, q * basisJ ℤ * star q, q * basisK ℤ * star q} :
        Set ℍ[ℤ]) := by
  have hsq : a ⬝ᵥ a = (r : ℤ) ^ 2 := by
    have hr2 : (r : ℝ) = Real.sqrt ((r ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg r)]
    have hmem :=
      (norm_intVecToEuclidean_eq_sqrt_iff a (r ^ 2)).mp (ha.trans hr2)
    simpa [Nat.cast_pow] using hmem
  obtain ⟨q, _, hmem⟩ := exists_conj_unit_eq_vecToQuat_of_dotProduct hr hsq hprim
  exact ⟨q, hmem⟩

end PrimitivityAndPyth

/-! ### Right-coprime Bézout relation -/

section QuatGCD

private def gaussianIntToQuatHom : GaussianInt →+* ℍ[ℤ] where
  toFun z := (z.re : ℍ[ℤ]) + z.im • basisI ℤ
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp [mul_comm]; ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

private lemma exists_quat_bezout_two_basisI {q : ℍ[ℤ]}
    (hprim : IsPrimitive (q * basisI ℤ * star q)) :
    ∃ q₁ q₂ : ℍ[ℤ], q₁ * q + q₂ * q * basisI ℤ = 2 := by
  let x : GaussianInt := ⟨q.re, q.imI⟩
  let y : GaussianInt := ⟨q.imJ, -q.imK⟩
  let g : GaussianInt := EuclideanDomain.gcd x y
  have hgx : g ∣ x := EuclideanDomain.gcd_dvd_left x y
  have hgy : g ∣ y := EuclideanDomain.gcd_dvd_right x y
  obtain ⟨u, hu⟩ := hgx
  obtain ⟨v, hv⟩ := hgy
  have hgnorm_nn : 0 ≤ g.norm := Zsqrtd.norm_nonneg (by omega) g
  have hgnorm_pos : 0 < g.norm := by
    by_contra hle
    have hg0_norm : g.norm = 0 := by omega
    rw [Zsqrtd.norm_def] at hg0_norm
    have hgre0 : g.re = 0 := by nlinarith [sq_nonneg g.im]
    have hgim0 : g.im = 0 := by nlinarith [sq_nonneg g.re]
    have hg0 : g = 0 := by ext <;> assumption
    rw [hg0, zero_mul] at hu hv
    have hxre : q.re = 0 := by simpa [x] using congrArg Zsqrtd.re hu
    have hxim : q.imI = 0 := by simpa [x] using congrArg Zsqrtd.im hu
    have hyre : q.imJ = 0 := by simpa [y] using congrArg Zsqrtd.re hv
    have hyim : q.imK = 0 := by
      have := congrArg Zsqrtd.im hv
      dsimp [y] at this
      omega
    have hq0 : q = 0 := by ext <;> assumption
    rw [hq0, zero_mul, zero_mul] at hprim
    exact not_isPrimitive_zero hprim
  have h_ab : g.norm ∣ q.re ^ 2 + q.imI ^ 2 := by
    have hn : x.norm = g.norm * u.norm := by rw [hu, Zsqrtd.norm_mul]
    have hx : x.norm = q.re ^ 2 + q.imI ^ 2 := by simp [x, Zsqrtd.norm_def]; ring
    exact ⟨u.norm, by linarith⟩
  have h_cd : g.norm ∣ q.imJ ^ 2 + q.imK ^ 2 := by
    have hn : y.norm = g.norm * v.norm := by rw [hv, Zsqrtd.norm_mul]
    have hy : y.norm = q.imJ ^ 2 + q.imK ^ 2 := by simp [y, Zsqrtd.norm_def]; ring
    exact ⟨v.norm, by linarith⟩
  have h_xy : x * star y = ⟨g.norm, 0⟩ * (u * star v) := by
    calc
      x * star y = (g * u) * star (g * v) := by rw [hu, hv]
      _ = (g * star g) * (u * star v) := by rw [star_mul]; ring
      _ = ⟨g.norm, 0⟩ * (u * star v) := by
        rw [← Zsqrtd.norm_eq_mul_conj]
        congr 1
  have h_re_xy : g.norm ∣ q.imI * q.imK - q.re * q.imJ := by
    refine ⟨-(u * star v).re, ?_⟩
    calc
      q.imI * q.imK - q.re * q.imJ = -(x * star y).re := by
        simp [x, y, Zsqrtd.re_mul]; ring
      _ = -((⟨g.norm, 0⟩ * (u * star v) : GaussianInt).re) := by rw [h_xy]
      _ = g.norm * -(u * star v).re := by
        simp [Zsqrtd.re_mul]; ring
  have h_im_xy : g.norm ∣ q.re * q.imK + q.imI * q.imJ := by
    refine ⟨(u * star v).im, ?_⟩
    calc
      q.re * q.imK + q.imI * q.imJ = (x * star y).im := by
        simp [x, y, Zsqrtd.im_mul]
      _ = (⟨g.norm, 0⟩ * (u * star v) : GaussianInt).im := by rw [h_xy]
      _ = g.norm * (u * star v).im := by
        simp [Zsqrtd.im_mul]
  have h_imI : (q * basisI ℤ * star q).imI =
      (q.re ^ 2 + q.imI ^ 2) - (q.imJ ^ 2 + q.imK ^ 2) := by
    simp; ring
  have h_imJ : (q * basisI ℤ * star q).imJ = 2 * (q.re * q.imK + q.imI * q.imJ) := by
    simp; ring
  have h_imK : (q * basisI ℤ * star q).imK = 2 * (q.imI * q.imK - q.re * q.imJ) := by
    simp; ring
  have h_re : (q * basisI ℤ * star q).re = 0 := by
    simp; ring
  have h_norm1 : g.norm.natAbs = 1 := by
    refine isPrimitive_iff_dvd.mp hprim g.norm.natAbs
      (Int.natAbs_pos.mpr hgnorm_pos.ne') ⟨⟨0, by rw [h_re, mul_zero]⟩, ?_, ?_, ?_⟩
    · rw [Int.natAbs_of_nonneg hgnorm_nn, h_imI]
      exact dvd_sub h_ab h_cd
    · rw [Int.natAbs_of_nonneg hgnorm_nn, h_imJ]
      exact dvd_mul_of_dvd_right h_im_xy 2
    · rw [Int.natAbs_of_nonneg hgnorm_nn, h_imK]
      exact dvd_mul_of_dvd_right h_re_xy 2
  have hg_unit : IsUnit g := Zsqrtd.norm_eq_one_iff.mp h_norm1
  obtain ⟨ug, hug⟩ := hg_unit
  let α : GaussianInt := ((ug⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdA x y
  let β : GaussianInt := ((ug⁻¹ : GaussianIntˣ) : GaussianInt) * EuclideanDomain.gcdB x y
  have hbez : α * x + β * y = 1 := by
    calc
      α * x + β * y = ((ug⁻¹ : GaussianIntˣ) : GaussianInt) *
          (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) := by ring
      _ = ((ug⁻¹ : GaussianIntˣ) : GaussianInt) * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
      _ = ((ug⁻¹ * ug : GaussianIntˣ) : GaussianInt) := by rw [← hug]; push_cast; rfl
      _ = 1 := by simp
  have hq1 : q - basisI ℤ * q * basisI ℤ = 2 * gaussianIntToQuatHom x := by
    rw [two_mul]
    ext <;> simp [gaussianIntToQuatHom, x]
  have hq2 : -basisJ ℤ * q + basisK ℤ * q * basisI ℤ = 2 * gaussianIntToQuatHom y := by
    rw [two_mul]
    ext <;> simp [gaussianIntToQuatHom, y]
  refine ⟨gaussianIntToQuatHom α - gaussianIntToQuatHom β * basisJ ℤ,
    -(gaussianIntToQuatHom α * basisI ℤ) + gaussianIntToQuatHom β * basisK ℤ, ?_⟩
  calc
    (gaussianIntToQuatHom α - gaussianIntToQuatHom β * basisJ ℤ) * q +
        (-(gaussianIntToQuatHom α * basisI ℤ) + gaussianIntToQuatHom β * basisK ℤ) * q *
          basisI ℤ =
        gaussianIntToQuatHom α * (q - basisI ℤ * q * basisI ℤ) +
          gaussianIntToQuatHom β * (-basisJ ℤ * q + basisK ℤ * q * basisI ℤ) := by
      noncomm_ring
    _ = gaussianIntToQuatHom α * (2 * gaussianIntToQuatHom x) +
          gaussianIntToQuatHom β * (2 * gaussianIntToQuatHom y) := by rw [hq1, hq2]
    _ = (2 : ℍ[ℤ]) * gaussianIntToQuatHom (α * x + β * y) := by
      simp only [map_add, map_mul]
      have h2comm : ∀ r : ℍ[ℤ], r * (2 : ℍ[ℤ]) = 2 * r := fun r ↦ by
        rw [← one_add_one_eq_two]
        noncomm_ring
      calc
        gaussianIntToQuatHom α * (2 * gaussianIntToQuatHom x) +
            gaussianIntToQuatHom β * (2 * gaussianIntToQuatHom y) =
          (gaussianIntToQuatHom α * 2) * gaussianIntToQuatHom x +
            (gaussianIntToQuatHom β * 2) * gaussianIntToQuatHom y := by simp only [mul_assoc]
        _ = (2 * gaussianIntToQuatHom α) * gaussianIntToQuatHom x +
            (2 * gaussianIntToQuatHom β) * gaussianIntToQuatHom y := by rw [h2comm, h2comm]
        _ = 2 * (gaussianIntToQuatHom α * gaussianIntToQuatHom x +
            gaussianIntToQuatHom β * gaussianIntToQuatHom y) := by noncomm_ring
    _ = 2 := by rw [hbez, map_one, mul_one]

/-- Proposition  (`main.tex` lines 424–429): for any unit `u ∈ {i, j, k}` and
`q ∈ ℍ[ℤ]`, if `q * u * q̄` is primitive, there exist `q₁, q₂ ∈ ℍ[ℤ]` such that
`q₁ * q + q₂ * q * u = 2`. -/
theorem exists_quat_bezout_two {u q : ℍ[ℤ]}
    (hu : u = basisI ℤ ∨ u = basisJ ℤ ∨ u = basisK ℤ)
    (hprim : IsPrimitive (q * u * star q)) :
    ∃ q₁ q₂ : ℍ[ℤ], q₁ * q + q₂ * q * u = 2 := by
  rcases hu with rfl | rfl | rfl
  · exact exists_quat_bezout_two_basisI hprim
  · let q' := (cyclicPermRingEquiv ℤ).symm q
    have hprim' : IsPrimitive (q' * basisI ℤ * star q') := by
      rw [← isPrimitive_cyclicPermRingEquiv]
      simpa [q'] using hprim
    obtain ⟨p₁, p₂, hp⟩ := exists_quat_bezout_two_basisI hprim'
    refine ⟨cyclicPermRingEquiv ℤ p₁, cyclicPermRingEquiv ℤ p₂, ?_⟩
    have hmap := congrArg (cyclicPermRingEquiv ℤ) hp
    have h2 : (cyclicPermRingEquiv ℤ) 2 = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one]
    simpa [q', map_add, map_mul, h2] using hmap
  · let q' := cyclicPermRingEquiv ℤ q
    have hprim' : IsPrimitive (q' * basisI ℤ * star q') := by
      have hiff : ∀ x : ℍ[ℤ], IsPrimitive ((cyclicPermRingEquiv ℤ).symm x) ↔ IsPrimitive x :=
        fun x ↦ by
          have := isPrimitive_cyclicPermRingEquiv (q := (cyclicPermRingEquiv ℤ).symm x)
          simpa using this.symm
      rw [← hiff]
      simpa [q'] using hprim
    obtain ⟨p₁, p₂, hp⟩ := exists_quat_bezout_two_basisI hprim'
    refine ⟨(cyclicPermRingEquiv ℤ).symm p₁, (cyclicPermRingEquiv ℤ).symm p₂, ?_⟩
    have hmap := congrArg (cyclicPermRingEquiv ℤ).symm hp
    have h2 : (cyclicPermRingEquiv ℤ).symm 2 = 2 := by
      rw [← one_add_one_eq_two, map_add, map_one]
    simpa [q', map_add, map_mul, h2] using hmap

end QuatGCD

end Papers.arxiv_2203_10635

end
