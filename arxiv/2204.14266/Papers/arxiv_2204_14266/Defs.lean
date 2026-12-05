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

public import PaperLib.Algebra.Algebra.ZeroProductDetermined.Basic
public import PaperLib.RingTheory.Noncommutative.TriangularRing.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.Algebra.Module.LinearMap.FiniteRank

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Definitions and Preliminaries for Centralizers via Orthogonal Elements

This module provides the foundational definitions and unital characterizations used to formalize
Hamid Farhadi, *Left or right centralizers on $\star$-algebras through orthogonal elements*
(`arXiv:2204.14266v1`):

1. **Unital centralizer characterizations**: equivalence of `Ring.IsLeftCentralizer`,
   `Ring.IsRightCentralizer`, and `Ring.IsCentralizer` (from
   `PaperLib.RingTheory.TriangularRing.Defs`) with multiplication by `φ 1` on unital rings.
2. **Vector-space-valued zero product determinacy and idempotent generation**: lifting scalar-valued
   `Algebra.IsZeroProductDetermined` (from `PaperLib.Algebra.ZeroProductDetermined.Basic`) to
   vector-space-valued bilinear maps on unital complex algebras, and proving zero product
   determinacy for algebras linearly spanned by idempotents or simple unital rings with a
   nontrivial idempotent.
3. **Standard operator algebras**: `IsStandardOperatorAlgebra`, characterizing unital
   $\star$-subalgebras of `H →L[ℂ] H` containing all finite-rank operators (`LinearMap.IsFiniteRank`
   from `TauCeti.Algebra.Module.LinearMap.FiniteRank`).

## Main declarations

* `Papers.arxiv_2204_14266.isLeftCentralizer_iff_apply_eq_apply_one_mul`: unital left
  centralizer characterization `φ a = φ 1 * a`.
* `Papers.arxiv_2204_14266.isRightCentralizer_iff_apply_eq_mul_apply_one`: unital right
  centralizer characterization `φ a = a * φ 1`.
* `Papers.arxiv_2204_14266.isCentralizer_iff_apply_eq_mul_apply_one`: unital two-sided
  centralizer characterization `φ a = a * φ 1 ∧ φ a = φ 1 * a`.
* `Papers.arxiv_2204_14266.isZeroProductDetermined_of_span_idempotentElem_eq_top`: any unital
  algebra linearly spanned by its idempotents is zero product determined.
* `Papers.arxiv_2204_14266.isIdempotentGenerated_of_isSimpleRing_of_exists_idempotentElem`: any
  simple unital algebra containing a nontrivial idempotent is idempotent-generated.
* `Papers.arxiv_2204_14266.IsStandardOperatorAlgebra`: predicate that a `StarSubalgebra` of
  `H →L[ℂ] H` contains every finite-rank bounded operator.

## Source correspondence

* Section 1 (`main.tex`, lines 73–90): unital characterizations of left, right, and two-sided
  centralizers; vector-space-valued characterization of zero product determined algebras; standard
  operator algebras containing $F(H)$.
* Section 2, Remark 2.3 (`main.tex`, lines 139–147): algebras linearly spanned by idempotents and
  simple unital algebras with a nontrivial idempotent are zero product determined.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_14266

namespace Ring
export PaperLib.AddMonoidHom (IsLeftCentralizer IsRightCentralizer)
export PaperLib.Ring (IsCentralizer)
end Ring

namespace Algebra
export PaperLib.Algebra (IsZeroProductDetermined
  isZeroProductDetermined_iff_apply_one_eq_one_apply
  IsIdempotentGenerated isIdempotentGenerated_iff)
end Algebra

/-! ### 1. Unital characterizations of left, right, and two-sided centralizers -/

section UnitalCentralizers

variable {R : Type*} [Ring R]

/-- On a unital ring `R`, an additive endomorphism `φ : R →+ R` is a left centralizer if and only
if `φ a = φ 1 * a` for every `a : R`. -/
theorem isLeftCentralizer_iff_apply_eq_apply_one_mul (φ : R →+ R) :
    Ring.IsLeftCentralizer φ ↔ ∀ a : R, φ a = φ 1 * a := by
  refine ⟨fun h a ↦ ?_, fun h a b ↦ ?_⟩
  · simpa only [one_mul] using h 1 a
  · rw [h (a * b), h a, mul_assoc]

/-- On a unital ring `R`, an additive endomorphism `φ : R →+ R` is a right centralizer if and only
if `φ a = a * φ 1` for every `a : R`. -/
theorem isRightCentralizer_iff_apply_eq_mul_apply_one (φ : R →+ R) :
    Ring.IsRightCentralizer φ ↔ ∀ a : R, φ a = a * φ 1 := by
  refine ⟨fun h a ↦ ?_, fun h a b ↦ ?_⟩
  · simpa only [mul_one] using h a 1
  · rw [h (a * b), h b, mul_assoc]

/-- On a unital ring `R`, an additive endomorphism `φ : R →+ R` is a two-sided centralizer if and
only if `φ a = a * φ 1` and `φ a = φ 1 * a` for every `a : R`. -/
theorem isCentralizer_iff_apply_eq_mul_apply_one (φ : R →+ R) :
    Ring.IsCentralizer φ ↔ ∀ a : R, φ a = a * φ 1 ∧ φ a = φ 1 * a :=
  ⟨fun ⟨hL, hR⟩ a ↦
      ⟨(isRightCentralizer_iff_apply_eq_mul_apply_one φ).mp hR a,
       (isLeftCentralizer_iff_apply_eq_apply_one_mul φ).mp hL a⟩,
   fun h ↦
      ⟨(isLeftCentralizer_iff_apply_eq_apply_one_mul φ).mpr fun a ↦ (h a).2,
       (isRightCentralizer_iff_apply_eq_mul_apply_one φ).mpr fun a ↦ (h a).1⟩⟩

end UnitalCentralizers

/-! ### 2. Vector-space-valued zero product determinacy and idempotent generation -/

section ZeroProductDetermined

/-- For a unital zero product determined `ℂ`-algebra `A`, any `ℂ`-bilinear map
`φ : A →ₗ[ℂ] A →ₗ[ℂ] X` vanishing whenever `a * b = 0` satisfies `φ a 1 = φ 1 a` for all
`a : A`. -/
theorem apply_one_eq_one_apply_of_isZeroProductDetermined {A X : Type*} [Semiring A] [Algebra ℂ A]
    [Algebra.IsZeroProductDetermined ℂ A] [AddCommGroup X] [Module ℂ X]
    (φ : A →ₗ[ℂ] A →ₗ[ℂ] X) (hφ : ∀ a b : A, a * b = 0 → φ a b = 0) (a : A) :
    φ a 1 = φ 1 a := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro f
  rw [map_sub, sub_eq_zero]
  let ψ : LinearMap.BilinForm ℂ A := φ.compr₂ f
  have hψ : ∀ x y : A, x * y = 0 → ψ x y = 0 := fun x y hxy ↦ by
    simp only [ψ, LinearMap.compr₂_apply, hφ x y hxy, map_zero]
  exact (Algebra.isZeroProductDetermined_iff_apply_one_eq_one_apply.mp ‹_›) ψ hψ a

/-- For a unital zero product determined `ℂ`-algebra `A`, any `ℂ`-bilinear map
`φ : A →ₗ[ℂ] A →ₗ[ℂ] X` vanishing whenever `a * b = 0` satisfies `φ a b = φ (a * b) 1` for all
`a, b : A`. -/
theorem apply_eq_apply_mul_one_of_isZeroProductDetermined {A X : Type*} [Semiring A] [Algebra ℂ A]
    [Algebra.IsZeroProductDetermined ℂ A] [AddCommGroup X] [Module ℂ X]
    (φ : A →ₗ[ℂ] A →ₗ[ℂ] X) (hφ : ∀ a b : A, a * b = 0 → φ a b = 0) (a b : A) :
    φ a b = φ (a * b) 1 := by
  let ψ : A →ₗ[ℂ] A →ₗ[ℂ] X := φ.compl₁₂ (LinearMap.mul ℂ A a) LinearMap.id
  have hψ : ∀ x y : A, x * y = 0 → ψ x y = 0 := fun x y hxy ↦ by
    apply hφ
    simp only [LinearMap.mul_apply', mul_assoc, hxy, mul_zero]
  have hsym := apply_one_eq_one_apply_of_isZeroProductDetermined ψ hψ b
  simpa [ψ] using hsym.symm

/-- Every unital `R`-algebra linearly spanned by its idempotents is idempotent-generated. -/
theorem isIdempotentGenerated_of_span_idempotentElem_eq_top {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] (hspan : Submodule.span R {e : A | IsIdempotentElem e} = ⊤) :
    Algebra.IsIdempotentGenerated R A := by
  rw [Algebra.isIdempotentGenerated_iff, eq_top_iff]
  intro a _
  have ha : a ∈ Submodule.span R {e : A | IsIdempotentElem e} := by rw [hspan]; trivial
  refine Submodule.span_induction (fun e he ↦ Algebra.subset_adjoin he) (zero_mem _)
    (fun x y _ _ hx hy ↦ add_mem hx hy) (fun r x _ hx ↦ ?_) ha
  rw [Algebra.smul_def]
  exact mul_mem (algebraMap_mem _ r) hx

/-- Every unital `R`-algebra linearly spanned by its idempotents over a commutative ring `R` is
zero product determined. -/
theorem isZeroProductDetermined_of_span_idempotentElem_eq_top {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] (hspan : Submodule.span R {e : A | IsIdempotentElem e} = ⊤) :
    Algebra.IsZeroProductDetermined R A :=
  (isIdempotentGenerated_of_span_idempotentElem_eq_top hspan).isZeroProductDetermined

private lemma isIdempotentElem_add_mul_sub_one {A : Type*} [Ring A] {e : A}
    (he : IsIdempotentElem e) (y : A) : IsIdempotentElem (e + e * y * (1 - e)) := by
  have h1 : (1 - e) * e = 0 := by
    rw [sub_mul, one_mul, he.eq, sub_self]
  calc
    (e + e * y * (1 - e)) * (e + e * y * (1 - e))
      = e * e + e * e * y * (1 - e) + e * y * ((1 - e) * e) +
          e * y * ((1 - e) * e) * y * (1 - e) := by noncomm_ring
    _ = e + e * y * (1 - e) := by rw [he.eq, h1]; noncomm_ring

private lemma isIdempotentElem_add_one_sub_mul {A : Type*} [Ring A] {e : A}
    (he : IsIdempotentElem e) (y : A) : IsIdempotentElem (e + (1 - e) * y * e) := by
  have h1 : e * (1 - e) = 0 := by
    rw [mul_sub, mul_one, he.eq, sub_self]
  calc
    (e + (1 - e) * y * e) * (e + (1 - e) * y * e)
      = e * e + e * (1 - e) * y * e + (1 - e) * y * (e * e) +
          (1 - e) * y * (e * (1 - e)) * y * e := by noncomm_ring
    _ = e + (1 - e) * y * e := by rw [he.eq, h1]; noncomm_ring

/-- **Herstein's theorem**: every simple unital `R`-algebra containing a nontrivial idempotent is
generated as an `R`-algebra by its idempotents. -/
theorem isIdempotentGenerated_of_isSimpleRing_of_exists_idempotentElem {R A : Type*}
    [CommRing R] [Ring A] [IsSimpleRing A] [Algebra R A]
    (hex : ∃ e : A, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1) :
    Algebra.IsIdempotentGenerated R A := by
  obtain ⟨e, he, he0, he1⟩ := hex
  rw [Algebra.isIdempotentGenerated_iff]
  let S : Subalgebra R A := Algebra.adjoin R {p : A | IsIdempotentElem p}
  have heS : e ∈ S := Algebra.subset_adjoin he
  have hL : ∀ y : A, e * y * (1 - e) ∈ S := fun y ↦ by
    have hmem : e + e * y * (1 - e) ∈ S :=
      Algebra.subset_adjoin (isIdempotentElem_add_mul_sub_one he y)
    simpa only [add_sub_cancel_left] using sub_mem hmem heS
  have hR : ∀ y : A, (1 - e) * y * e ∈ S := fun y ↦ by
    have hmem : e + (1 - e) * y * e ∈ S :=
      Algebra.subset_adjoin (isIdempotentElem_add_one_sub_mul he y)
    simpa only [add_sub_cancel_left] using sub_mem hmem heS
  have hee : ∀ x : A, e * (e * x) = e * x := fun x ↦ by rw [← mul_assoc, he.eq]
  have hLR : ∀ z w : A, e * z * (1 - e) * w * e ∈ S := fun z w ↦ by
    have heq : (e * z * (1 - e)) * ((1 - e) * w * e) = e * z * (1 - e) * w * e := by
      rw [← sub_eq_zero]
      noncomm_ring
      simp only [hee]
      abel
    rw [← heq]
    exact mul_mem (hL z) (hR w)
  have hRL : ∀ z w : A, (1 - e) * z * e * w * (1 - e) ∈ S := fun z w ↦ by
    have heq : ((1 - e) * z * e) * (e * w * (1 - e)) = (1 - e) * z * e * w * (1 - e) := by
      rw [← sub_eq_zero]
      noncomm_ring
      simp only [hee]
      abel
    rw [← heq]
    exact mul_mem (hR z) (hL w)
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' {x : A | ∀ a b : A, a * x * b ∈ S}
    (fun a b ↦ by simp only [mul_zero, zero_mul, zero_mem])
    (fun {x y} hx hy a b ↦ by
      have heq : a * (x + y) * b = a * x * b + a * y * b := by noncomm_ring
      rw [heq]
      exact add_mem (hx a b) (hy a b))
    (fun {x} hx a b ↦ by
      have heq : a * (-x) * b = -(a * x * b) := by noncomm_ring
      rw [heq]
      exact neg_mem (hx a b))
    (fun {c x} hx a b ↦ by
      have heq : a * (c * x) * b = (a * c) * x * b := by noncomm_ring
      rw [heq]
      exact hx (a * c) b)
    (fun {x c} hx a b ↦ by
      have heq : a * (x * c) * b = a * x * (c * b) := by noncomm_ring
      rw [heq]
      exact hx a (c * b))
  have hI_top : I = ⊤ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top I).resolve_left fun hbot ↦ ?_
    have hcomm : ∀ y : A, e * y = y * e := fun y ↦ by
      have h1 : e * y * (1 - e) = 0 := by
        have hmem : e * y * (1 - e) ∈ I := by
          dsimp only [I]
          rw [TwoSidedIdeal.mem_mk']
          intro a b
          have hdecomp : a * (e * y * (1 - e)) * b =
              e * (a * e * y) * (1 - e) * b * e +
              e * (a * e * y * (1 - e) * b) * (1 - e) +
              (1 - e) * (a * e * y * (1 - e) * b) * e +
              (1 - e) * a * e * (y * (1 - e) * b) * (1 - e) := by
            rw [← sub_eq_zero]
            noncomm_ring
          rw [hdecomp]
          exact add_mem (add_mem (add_mem (hLR _ _) (hL _)) (hR _)) (hRL _ _)
        rw [hbot] at hmem
        exact hmem
      have h2 : (1 - e) * y * e = 0 := by
        have hmem : (1 - e) * y * e ∈ I := by
          dsimp only [I]
          rw [TwoSidedIdeal.mem_mk']
          intro a b
          have hdecomp : a * ((1 - e) * y * e) * b =
              e * a * (1 - e) * (y * e * b) * e +
              e * (a * (1 - e) * y * e * b) * (1 - e) +
              (1 - e) * (a * (1 - e) * y * e * b) * e +
              (1 - e) * (a * (1 - e) * y) * e * b * (1 - e) := by
            rw [← sub_eq_zero]
            noncomm_ring
          rw [hdecomp]
          exact add_mem (add_mem (add_mem (hLR _ _) (hL _)) (hR _)) (hRL _ _)
        rw [hbot] at hmem
        exact hmem
      have hsub1 : e * y - e * y * e = 0 := by
        calc
          e * y - e * y * e = e * y * (1 - e) := by noncomm_ring
          _ = 0 := h1
      have hsub2 : y * e - e * y * e = 0 := by
        calc
          y * e - e * y * e = (1 - e) * y * e := by noncomm_ring
          _ = 0 := h2
      exact (sub_eq_zero.mp hsub1).trans (sub_eq_zero.mp hsub2).symm
    let J : TwoSidedIdeal A := TwoSidedIdeal.mk' {z : A | ∃ x : A, z = e * x}
      ⟨0, by rw [mul_zero]⟩
      (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by rw [mul_add]⟩)
      (by rintro _ ⟨x, rfl⟩; exact ⟨-x, by rw [mul_neg]⟩)
      (by rintro c _ ⟨x, rfl⟩; exact ⟨c * x, by rw [← mul_assoc, (hcomm c).symm, mul_assoc]⟩)
      (by rintro _ c ⟨x, rfl⟩; exact ⟨x * c, by rw [mul_assoc]⟩)
    have hJ_top : J = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top J).resolve_left fun hJbot ↦ by
      have heJ : e ∈ J := by
        dsimp only [J]
        rw [TwoSidedIdeal.mem_mk']
        exact ⟨1, (mul_one e).symm⟩
      rw [hJbot] at heJ
      exact he0 heJ
    have h1J : (1 : A) ∈ J := by rw [hJ_top]; trivial
    dsimp only [J] at h1J
    rw [TwoSidedIdeal.mem_mk'] at h1J
    obtain ⟨x, hx⟩ := h1J
    have heq1 : e = 1 := by
      calc
        e = e * 1 := (mul_one e).symm
        _ = e * (e * x) := by rw [← hx]
        _ = (e * e) * x := (mul_assoc e e x).symm
        _ = e * x := by rw [he.eq]
        _ = 1 := hx.symm
    exact he1 heq1
  have h1I : (1 : A) ∈ I := by rw [hI_top]; trivial
  dsimp only [I] at h1I
  rw [TwoSidedIdeal.mem_mk'] at h1I
  rw [eq_top_iff]
  intro a _
  simpa only [mul_one] using h1I a 1

end ZeroProductDetermined

/-! ### 3. Standard operator algebras on a Hilbert space -/

section StandardOperatorAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unital $\star$-subalgebra `𝒜` of bounded linear operators `H →L[ℂ] H` on a complex Hilbert
space `H` is a **standard operator algebra** if it contains every finite-rank bounded linear
operator on `H`. -/
@[expose] def IsStandardOperatorAlgebra (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ T : H →L[ℂ] H, T.toLinearMap.IsFiniteRank → T ∈ 𝒜

/-- Definitional unfolding of `IsStandardOperatorAlgebra`. -/
theorem isStandardOperatorAlgebra_def (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) :
    IsStandardOperatorAlgebra 𝒜 = ∀ T : H →L[ℂ] H, T.toLinearMap.IsFiniteRank → T ∈ 𝒜 :=
  rfl

/-- Characterization of `IsStandardOperatorAlgebra`. -/
@[simp, grind =]
theorem isStandardOperatorAlgebra_iff {𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)} :
    IsStandardOperatorAlgebra 𝒜 ↔ ∀ T : H →L[ℂ] H, T.toLinearMap.IsFiniteRank → T ∈ 𝒜 :=
  Iff.rfl

/-- The full algebra `⊤ : StarSubalgebra ℂ (H →L[ℂ] H)` of all bounded operators on `H` is a
standard operator algebra. -/
theorem isStandardOperatorAlgebra_top :
    IsStandardOperatorAlgebra (⊤ : StarSubalgebra ℂ (H →L[ℂ] H)) :=
  fun _ _ ↦ trivial

end StandardOperatorAlgebra

end Papers.arxiv_2204_14266
