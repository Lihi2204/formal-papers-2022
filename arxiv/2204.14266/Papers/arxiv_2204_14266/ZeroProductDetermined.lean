module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Farhadi, "Left or right centralizers
   on $ \star $-algebras through orthogonal elements", arXiv:2204.14266 (v1),
   https://arxiv.org/abs/2204.14266. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_14266.Defs

/-!
# Centralizers at Orthogonal Elements on Zero Product Determined $\star$-Algebras

This module formalizes Section 2 (`main.tex`, lines 98–147) of Hamid Farhadi, *Left or right
centralizers on $\star$-algebras through orthogonal elements* (`arXiv:2204.14266v1`), under
standard Lean axioms:

1. **Characterization of left centralizers**: on a unital zero product determined complex
   $\star$-algebra `A`, a `ℂ`-linear map `φ : A →ₗ[ℂ] A` is a left centralizer if and only if
   `a * star b = 0 → a * star (φ b) = 0` for all `a, b : A`.
2. **Characterization of right centralizers**: symmetrically, `φ : A →ₗ[ℂ] A` is a right
   centralizer if and only if `star a * b = 0 → star (φ a) * b = 0` for all `a, b : A`.
3. **Corollaries for idempotent-spanned and simple algebras**: both characterizations specialize
   immediately to unital complex $\star$-algebras linearly spanned by their idempotents and to
   simple unital complex $\star$-algebras containing a nontrivial idempotent.

## Main declarations

* `Papers.arxiv_2204_14266.isLeftCentralizer_iff_mul_star_eq_zero`: characterization of left
  centralizers via right $\star$-orthogonality `a * star b = 0`.
* `Papers.arxiv_2204_14266.isRightCentralizer_iff_star_mul_eq_zero`: characterization of right
  centralizers via left $\star$-orthogonality `star a * b = 0`.
* `Papers.arxiv_2204_14266.isLeftCentralizer_iff_mul_star_eq_zero_of_span_idempotentElem`:
  specialization of the left centralizer characterization to algebras spanned by idempotents.
* `Papers.arxiv_2204_14266.isRightCentralizer_iff_star_mul_eq_zero_of_span_idempotentElem`:
  specialization of the right centralizer characterization to algebras spanned by idempotents.
* `Papers.arxiv_2204_14266.isLeftCentralizer_iff_mul_star_eq_zero_of_isSimpleRing`:
  specialization of the left centralizer characterization to simple unital algebras with a
  nontrivial idempotent.
* `Papers.arxiv_2204_14266.isRightCentralizer_iff_star_mul_eq_zero_of_isSimpleRing`:
  specialization of the right centralizer characterization to simple unital algebras with a
  nontrivial idempotent.

## Source correspondence

* Theorem 2.1 (, `main.tex`, lines 101–119):
  `isLeftCentralizer_iff_mul_star_eq_zero`.
* Theorem 2.2 (, `main.tex`, lines 120–138):
  `isRightCentralizer_iff_star_mul_eq_zero`.
* Remark 2.3 (`main.tex`, lines 139–147):
  `isLeftCentralizer_iff_mul_star_eq_zero_of_span_idempotentElem`,
  `isRightCentralizer_iff_star_mul_eq_zero_of_span_idempotentElem`,
  `isLeftCentralizer_iff_mul_star_eq_zero_of_isSimpleRing`, and
  `isRightCentralizer_iff_star_mul_eq_zero_of_isSimpleRing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_14266

/-! ### Auxiliary bilinear maps -/

section BilinearMaps

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The `ℂ`-bilinear map `(a, b) ↦ a * star (φ (star b))` used to deduce the left centralizer
property from preservation of right $\star$-orthogonality. -/
private def leftStarOrthoBilin (φ : A →ₗ[ℂ] A) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ (fun a b ↦ a * star (φ (star b)))
    (fun a₁ a₂ b ↦ by rw [add_mul])
    (fun c a b ↦ by rw [smul_mul_assoc])
    (fun a b₁ b₂ ↦ by rw [star_add, map_add, star_add, mul_add])
    (fun c a b ↦ by rw [star_smul, map_smul, star_smul, star_star, mul_smul_comm])

private lemma leftStarOrthoBilin_apply (φ : A →ₗ[ℂ] A) (a b : A) :
    leftStarOrthoBilin φ a b = a * star (φ (star b)) :=
  rfl

/-- The `ℂ`-bilinear map `(a, b) ↦ star (φ (star a)) * b` used to deduce the right centralizer
property from preservation of left $\star$-orthogonality. -/
private def rightStarOrthoBilin (φ : A →ₗ[ℂ] A) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  LinearMap.mk₂ ℂ (fun a b ↦ star (φ (star a)) * b)
    (fun a₁ a₂ b ↦ by rw [star_add, map_add, star_add, add_mul])
    (fun c a b ↦ by rw [star_smul, map_smul, star_smul, star_star, smul_mul_assoc])
    (fun a b₁ b₂ ↦ by rw [mul_add])
    (fun c a b ↦ by rw [mul_smul_comm])

private lemma rightStarOrthoBilin_apply (φ : A →ₗ[ℂ] A) (a b : A) :
    rightStarOrthoBilin φ a b = star (φ (star a)) * b :=
  rfl

end BilinearMaps

/-! ### Characterization of left and right centralizers on zero product determined algebras -/

section MainTheorems

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- A `ℂ`-linear map `φ : A →ₗ[ℂ] A` on a unital zero product determined complex $\star$-algebra
`A` is a left centralizer if and only if `a * star b = 0` implies `a * star (φ b) = 0` for all
`a, b : A`. -/
theorem isLeftCentralizer_iff_mul_star_eq_zero [Algebra.IsZeroProductDetermined ℂ A]
    (φ : A →ₗ[ℂ] A) :
    Ring.IsLeftCentralizer φ.toAddMonoidHom ↔
      ∀ a b : A, a * star b = 0 → a * star (φ b) = 0 := by
  refine ⟨fun hL a b hab ↦ ?_, fun horth ↦ ?_⟩
  · have h1 : ∀ x : A, φ x = φ 1 * x :=
      (isLeftCentralizer_iff_apply_eq_apply_one_mul φ.toAddMonoidHom).mp hL
    calc
      a * star (φ b) = a * star (φ 1 * b) := by rw [h1 b]
      _ = a * (star b * star (φ 1)) := by rw [star_mul]
      _ = (a * star b) * star (φ 1) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hab, zero_mul]
  · have hΦ : ∀ a b : A, a * b = 0 → leftStarOrthoBilin φ a b = 0 := fun a b hab ↦ by
      rw [leftStarOrthoBilin_apply]
      apply horth a (star b)
      rw [star_star]
      exact hab
    have hdet := apply_eq_apply_mul_one_of_isZeroProductDetermined (leftStarOrthoBilin φ) hΦ
    have hstar_apply : ∀ b : A, star (φ (star b)) = b * star (φ 1) := fun b ↦ by
      have h := hdet 1 b
      simp only [leftStarOrthoBilin_apply, one_mul, star_one] at h
      exact h
    have h1 : ∀ x : A, φ x = φ 1 * x := fun x ↦ by
      have h := congrArg star (hstar_apply (star x))
      simp only [star_star, star_mul] at h
      exact h
    exact (isLeftCentralizer_iff_apply_eq_apply_one_mul φ.toAddMonoidHom).mpr h1

/-- A `ℂ`-linear map `φ : A →ₗ[ℂ] A` on a unital zero product determined complex $\star$-algebra
`A` is a right centralizer if and only if `star a * b = 0` implies `star (φ a) * b = 0` for all
`a, b : A`. -/
theorem isRightCentralizer_iff_star_mul_eq_zero [Algebra.IsZeroProductDetermined ℂ A]
    (φ : A →ₗ[ℂ] A) :
    Ring.IsRightCentralizer φ.toAddMonoidHom ↔
      ∀ a b : A, star a * b = 0 → star (φ a) * b = 0 := by
  refine ⟨fun hR a b hab ↦ ?_, fun horth ↦ ?_⟩
  · have h1 : ∀ x : A, φ x = x * φ 1 :=
      (isRightCentralizer_iff_apply_eq_mul_apply_one φ.toAddMonoidHom).mp hR
    calc
      star (φ a) * b = star (a * φ 1) * b := by rw [h1 a]
      _ = (star (φ 1) * star a) * b := by rw [star_mul]
      _ = star (φ 1) * (star a * b) := mul_assoc _ _ _
      _ = 0 := by rw [hab, mul_zero]
  · have hΦ : ∀ a b : A, a * b = 0 → rightStarOrthoBilin φ a b = 0 := fun a b hab ↦ by
      rw [rightStarOrthoBilin_apply]
      apply horth (star a) b
      rw [star_star]
      exact hab
    have hdet := apply_eq_apply_mul_one_of_isZeroProductDetermined (rightStarOrthoBilin φ) hΦ
    have hsym := apply_one_eq_one_apply_of_isZeroProductDetermined (rightStarOrthoBilin φ) hΦ
    have hstar_apply : ∀ a : A, star (φ (star a)) = star (φ 1) * a := fun a ↦ by
      have h := (hdet a 1).trans (hsym (a * 1))
      simp only [rightStarOrthoBilin_apply, mul_one, star_one] at h
      exact h
    have h1 : ∀ x : A, φ x = x * φ 1 := fun x ↦ by
      have h := congrArg star (hstar_apply (star x))
      simp only [star_star, star_mul] at h
      exact h
    exact (isRightCentralizer_iff_apply_eq_mul_apply_one φ.toAddMonoidHom).mpr h1

end MainTheorems

/-! ### Corollaries for idempotent-spanned and simple $\star$-algebras -/

section Corollaries

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- On a unital complex $\star$-algebra `A` linearly spanned by its idempotents, a `ℂ`-linear map
`φ : A →ₗ[ℂ] A` is a left centralizer if and only if `a * star b = 0` implies
`a * star (φ b) = 0` for all `a, b : A`. -/
theorem isLeftCentralizer_iff_mul_star_eq_zero_of_span_idempotentElem
    (hspan : Submodule.span ℂ {e : A | IsIdempotentElem e} = ⊤) (φ : A →ₗ[ℂ] A) :
    Ring.IsLeftCentralizer φ.toAddMonoidHom ↔
      ∀ a b : A, a * star b = 0 → a * star (φ b) = 0 := by
  have : Algebra.IsZeroProductDetermined ℂ A :=
    isZeroProductDetermined_of_span_idempotentElem_eq_top hspan
  exact isLeftCentralizer_iff_mul_star_eq_zero φ

/-- On a unital complex $\star$-algebra `A` linearly spanned by its idempotents, a `ℂ`-linear map
`φ : A →ₗ[ℂ] A` is a right centralizer if and only if `star a * b = 0` implies
`star (φ a) * b = 0` for all `a, b : A`. -/
theorem isRightCentralizer_iff_star_mul_eq_zero_of_span_idempotentElem
    (hspan : Submodule.span ℂ {e : A | IsIdempotentElem e} = ⊤) (φ : A →ₗ[ℂ] A) :
    Ring.IsRightCentralizer φ.toAddMonoidHom ↔
      ∀ a b : A, star a * b = 0 → star (φ a) * b = 0 := by
  have : Algebra.IsZeroProductDetermined ℂ A :=
    isZeroProductDetermined_of_span_idempotentElem_eq_top hspan
  exact isRightCentralizer_iff_star_mul_eq_zero φ

/-- On a simple unital complex $\star$-algebra `A` containing a nontrivial idempotent, a
`ℂ`-linear map `φ : A →ₗ[ℂ] A` is a left centralizer if and only if `a * star b = 0` implies
`a * star (φ b) = 0` for all `a, b : A`. -/
theorem isLeftCentralizer_iff_mul_star_eq_zero_of_isSimpleRing [IsSimpleRing A]
    (hex : ∃ e : A, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) (φ : A →ₗ[ℂ] A) :
    Ring.IsLeftCentralizer φ.toAddMonoidHom ↔
      ∀ a b : A, a * star b = 0 → a * star (φ b) = 0 := by
  have : Algebra.IsZeroProductDetermined ℂ A :=
    (isIdempotentGenerated_of_isSimpleRing_of_exists_idempotentElem hex).isZeroProductDetermined
  exact isLeftCentralizer_iff_mul_star_eq_zero φ

/-- On a simple unital complex $\star$-algebra `A` containing a nontrivial idempotent, a
`ℂ`-linear map `φ : A →ₗ[ℂ] A` is a right centralizer if and only if `star a * b = 0` implies
`star (φ a) * b = 0` for all `a, b : A`. -/
theorem isRightCentralizer_iff_star_mul_eq_zero_of_isSimpleRing [IsSimpleRing A]
    (hex : ∃ e : A, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) (φ : A →ₗ[ℂ] A) :
    Ring.IsRightCentralizer φ.toAddMonoidHom ↔
      ∀ a b : A, star a * b = 0 → star (φ a) * b = 0 := by
  have : Algebra.IsZeroProductDetermined ℂ A :=
    (isIdempotentGenerated_of_isSimpleRing_of_exists_idempotentElem hex).isZeroProductDetermined
  exact isRightCentralizer_iff_star_mul_eq_zero φ

end Corollaries

end Papers.arxiv_2204_14266
