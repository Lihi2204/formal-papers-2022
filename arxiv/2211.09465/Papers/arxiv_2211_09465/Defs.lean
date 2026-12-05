module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audie Warren, "Incidences of Cubic Curves
   in Finite Fields", arXiv:2211.09465, https://arxiv.org/abs/2211.09465. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FiniteFieldIncidence.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Canonical Affine Plane Algebraic Curve Carrier and Line Equivalence

This module defines the canonical affine plane algebraic curve carrier `AffinePlaneCurve F` over an
arbitrary field `F` together with its degree, irreducibility, and parameterized affine line bridge
used throughout the formalization of Audie Warren's *Incidences of Cubic Curves in Finite Fields*
(`arxiv-2211.09465`):

1. **Canonical curve carrier (`AffinePlaneCurve F`)**: nonzero bivariate polynomials in
   `MvPolynomial (Fin 2) F` up to nonzero scalar multiple (`Projectivization F`), with
   principal-ideal characterization, point–curve membership, scalar-invariant total degree and
   irreducibility, and predicates `IsLine`, `IsConic`, and `IsCubic`.
2. **Affine line equivalence**: the polynomial embedding `linePoly` and canonical equivalence
   `affineLineEquiv F : FiniteFieldIncidence.AffineLine F ≃ {γ : AffinePlaneCurve F // γ.IsLine}`.

## Main declarations

- `AffinePlaneCurve`, `AffinePlaneCurve.ofPoly`, `AffinePlaneCurve.span_rep_eq_iff`,
  `AffinePlaneCurve.instMembership`, `AffinePlaneCurve.degree`, `AffinePlaneCurve.IsIrreducible`,
  `AffinePlaneCurve.IsLine`, `AffinePlaneCurve.IsConic`, `AffinePlaneCurve.IsCubic`.
- `AffinePlaneCurve.linePoly`, `AffinePlaneCurve.ofAffineLine`, `AffinePlaneCurve.affineLineEquiv`.

## Source correspondence

`cubicpaper.tex`:
- Section 1, line 46–47 & Section 2.2, lines 99–101 (affine plane curves as bivariate equations
  $f(x, y) = 0$ modulo nonzero scalar multiples, irreducibility, lines, conics, and cubics):
  `AffinePlaneCurve`, `AffinePlaneCurve.IsIrreducible`, `AffinePlaneCurve.IsLine`,
  `AffinePlaneCurve.IsConic`, `AffinePlaneCurve.IsCubic`, `AffinePlaneCurve.affineLineEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_09465

/-- An affine plane algebraic curve over a field `F`, represented canonically as a nonzero bivariate
polynomial in `MvPolynomial (Fin 2) F` up to nonzero scalar multiple (`Fˣ`). -/
@[ext]
structure AffinePlaneCurve (F : Type*) [Field F] where
  /-- Underlying point in the projectivization of `MvPolynomial (Fin 2) F`. -/
  projPoly : Projectivization F (MvPolynomial (Fin 2) F)

namespace AffinePlaneCurve

/-! ### 1. Canonical Carrier, Membership, Degree, and Irreducibility -/

section Basic

variable {F : Type*} [Field F]

/-- Constructs the affine plane curve defined by a nonzero bivariate polynomial `f ≠ 0`. -/
noncomputable def ofPoly (f : MvPolynomial (Fin 2) F) (hf : f ≠ 0) : AffinePlaneCurve F :=
  ⟨Projectivization.mk F f hf⟩

/-- Definitional expansion of `AffinePlaneCurve.ofPoly`. -/
theorem ofPoly_def (f : MvPolynomial (Fin 2) F) (hf : f ≠ 0) :
    ofPoly f hf = ⟨Projectivization.mk F f hf⟩ := rfl

@[simp, grind =] theorem projPoly_ofPoly (f : MvPolynomial (Fin 2) F) (hf : f ≠ 0) :
    (ofPoly f hf).projPoly = Projectivization.mk F f hf := rfl

@[simp, grind =] theorem ofPoly_rep (γ : AffinePlaneCurve F) :
    ofPoly γ.projPoly.rep γ.projPoly.rep_ne_zero = γ := by ext; exact γ.projPoly.mk_rep

/-- Every affine plane curve `γ` is represented via `ofPoly` by `γ.projPoly.rep`. -/
theorem ofPoly_surjective (γ : AffinePlaneCurve F) :
    ∃ (f : MvPolynomial (Fin 2) F) (hf : f ≠ 0), ofPoly f hf = γ :=
  ⟨γ.projPoly.rep, γ.projPoly.rep_ne_zero, ofPoly_rep γ⟩

/-- Two nonzero bivariate polynomials define the same `AffinePlaneCurve` if and only if they differ
by a nonzero scalar factor in `Fˣ`. -/
theorem ofPoly_eq_ofPoly_iff {f g : MvPolynomial (Fin 2) F} (hf : f ≠ 0) (hg : g ≠ 0) :
    ofPoly f hf = ofPoly g hg ↔ ∃ u : Fˣ, u • f = g := by
  rw [AffinePlaneCurve.ext_iff, projPoly_ofPoly, projPoly_ofPoly,
    Projectivization.mk_eq_mk_iff F f g hf hg]
  exact ⟨fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩,
    fun ⟨u, hu⟩ ↦ ⟨u⁻¹, by rw [← hu, inv_smul_smul]⟩⟩

private lemma exists_unit_smul_eq_rep_ofPoly (f : MvPolynomial (Fin 2) F) (hf : f ≠ 0) :
    ∃ u : Fˣ, u • f = (ofPoly f hf).projPoly.rep :=
  Projectivization.exists_smul_eq_mk_rep F f hf

/-- Two affine plane curves are equal if and only if their chosen polynomial representatives span
the same principal ideal in `MvPolynomial (Fin 2) F`. -/
theorem span_rep_eq_iff {γ₁ γ₂ : AffinePlaneCurve F} :
    Ideal.span {γ₁.projPoly.rep} = Ideal.span {γ₂.projPoly.rep} ↔ γ₁ = γ₂ := by
  refine ⟨fun hspan ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hspan
  have hu_C :
      (u : MvPolynomial (Fin 2) F) = MvPolynomial.C ((u : MvPolynomial (Fin 2) F).coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit)
  set c : F := (u : MvPolynomial (Fin 2) F).coeff 0
  have hc : c ≠ 0 := fun h0 ↦ u.ne_zero (by rw [hu_C, h0, map_zero])
  rw [← ofPoly_rep γ₁, ← ofPoly_rep γ₂, ofPoly_eq_ofPoly_iff]
  refine ⟨Units.mk0 c hc, ?_⟩
  rw [Units.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, Units.val_mk0, mul_comm,
    ← hu_C, hu]

/-- Point–curve incidence relation on `F × F`: `p ∈ γ` holds when `γ`'s defining polynomial
vanishes at `(p.1, p.2)`. -/
instance instMembership : Membership (F × F) (AffinePlaneCurve F) where
  mem γ p := MvPolynomial.eval ![p.1, p.2] γ.projPoly.rep = 0

/-- Definitional expansion of point–curve membership `p ∈ γ`. -/
theorem mem_def (p : F × F) (γ : AffinePlaneCurve F) :
    p ∈ γ ↔ MvPolynomial.eval ![p.1, p.2] γ.projPoly.rep = 0 := Iff.rfl

/-- Evaluation of `γ.projPoly.rep` at `![p.1, p.2]` vanishes if and only if `p ∈ γ`. -/
theorem eval_rep_eq_zero_iff {p : F × F} {γ : AffinePlaneCurve F} :
    MvPolynomial.eval ![p.1, p.2] γ.projPoly.rep = 0 ↔ p ∈ γ := Iff.rfl

@[simp, grind =] theorem mem_ofPoly_iff {p : F × F} {f : MvPolynomial (Fin 2) F} (hf : f ≠ 0) :
    p ∈ ofPoly f hf ↔ MvPolynomial.eval ![p.1, p.2] f = 0 := by
  obtain ⟨u, hu⟩ := exists_unit_smul_eq_rep_ofPoly f hf
  rw [mem_def, ← hu, Units.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
    MvPolynomial.eval_C, mul_eq_zero, or_iff_right u.ne_zero]

/-- Total degree of an affine plane curve `γ`, well-defined independent of scalar multiple. -/
noncomputable def degree (γ : AffinePlaneCurve F) : ℕ := γ.projPoly.rep.totalDegree

/-- Definitional expansion of `AffinePlaneCurve.degree`. -/
theorem degree_def (γ : AffinePlaneCurve F) : γ.degree = γ.projPoly.rep.totalDegree := rfl

@[simp, grind =] theorem degree_ofPoly (f : MvPolynomial (Fin 2) F) (hf : f ≠ 0) :
    (ofPoly f hf).degree = f.totalDegree := by
  obtain ⟨u, hu⟩ := exists_unit_smul_eq_rep_ofPoly f hf
  rw [degree_def, ← hu, Units.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq,
    MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr u.ne_zero) hf,
    MvPolynomial.totalDegree_C, zero_add]

/-- An affine plane curve over `F` is `F`-irreducible when its defining bivariate polynomial is
irreducible in `MvPolynomial (Fin 2) F`. -/
def IsIrreducible (γ : AffinePlaneCurve F) : Prop := Irreducible γ.projPoly.rep

/-- Definitional expansion of `AffinePlaneCurve.IsIrreducible`. -/
theorem isIrreducible_def (γ : AffinePlaneCurve F) :
    γ.IsIrreducible ↔ Irreducible γ.projPoly.rep := Iff.rfl

@[simp, grind =] theorem isIrreducible_ofPoly_iff {f : MvPolynomial (Fin 2) F} (hf : f ≠ 0) :
    (ofPoly f hf).IsIrreducible ↔ Irreducible f := by
  obtain ⟨u, hu⟩ := exists_unit_smul_eq_rep_ofPoly f hf
  refine (Associated.irreducible_iff ⟨(u.isUnit.map MvPolynomial.C).unit, ?_⟩).symm
  rw [IsUnit.unit_spec, mul_comm, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def,
    ← Units.smul_def, hu]

/-- Predicate asserting that an affine plane curve has degree `1` (an affine line). -/
def IsLine (γ : AffinePlaneCurve F) : Prop := γ.degree = 1

/-- Definitional expansion of `AffinePlaneCurve.IsLine`. -/
theorem isLine_def (γ : AffinePlaneCurve F) : γ.IsLine = (γ.degree = 1) := rfl

@[simp, grind =] theorem isLine_iff {γ : AffinePlaneCurve F} : γ.IsLine ↔ γ.degree = 1 := Iff.rfl

/-- Predicate asserting that an affine plane curve has degree `2` (a conic). -/
def IsConic (γ : AffinePlaneCurve F) : Prop := γ.degree = 2

/-- Definitional expansion of `AffinePlaneCurve.IsConic`. -/
theorem isConic_def (γ : AffinePlaneCurve F) : γ.IsConic = (γ.degree = 2) := rfl

@[simp, grind =] theorem isConic_iff {γ : AffinePlaneCurve F} : γ.IsConic ↔ γ.degree = 2 := Iff.rfl

/-- Predicate asserting that an affine plane curve has degree `3` (a cubic curve). -/
def IsCubic (γ : AffinePlaneCurve F) : Prop := γ.degree = 3

/-- Definitional expansion of `AffinePlaneCurve.IsCubic`. -/
theorem isCubic_def (γ : AffinePlaneCurve F) : γ.IsCubic = (γ.degree = 3) := rfl

@[simp, grind =] theorem isCubic_iff {γ : AffinePlaneCurve F} : γ.IsCubic ↔ γ.degree = 3 := Iff.rfl

private lemma irreducible_of_totalDegree_eq_one {f : MvPolynomial (Fin 2) F}
    (hdeg : f.totalDegree = 1) : Irreducible f := by
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  refine ⟨fun hu ↦ by have := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hf0).mp hu; omega,
    fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf0)
  have hsum : a.totalDegree + b.totalDegree = 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, hdeg]
  rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with ha | hb
  · exact Or.inl ((MvPolynomial.isUnit_iff_totalDegree_eq_zero ha0).mpr ha)
  · exact Or.inr ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hb0).mpr hb)

/-- Every affine line (`γ.degree = 1`) is irreducible. -/
theorem IsLine.isIrreducible {γ : AffinePlaneCurve F} (h : γ.IsLine) : γ.IsIrreducible :=
  irreducible_of_totalDegree_eq_one h

end Basic

/-! ### 2. Bridge to `FiniteFieldIncidence.AffineLine` -/

section LinePolyAPI

variable {F : Type*} [Field F]

/-- Canonical defining bivariate polynomial of a parameterized `FiniteFieldIncidence.AffineLine`:
`X_0 - x_0` for `.vertical x_0` and `X_1 - m X_0 - b` for `.nonVertical m b`. -/
noncomputable def linePoly : FiniteFieldIncidence.AffineLine F → MvPolynomial (Fin 2) F
  | .vertical x₀ => MvPolynomial.X 0 - MvPolynomial.C x₀
  | .nonVertical m b => MvPolynomial.X 1 - MvPolynomial.C m * MvPolynomial.X 0 - MvPolynomial.C b

/-- Definitional expansion of `AffinePlaneCurve.linePoly` on vertical lines. -/
theorem linePoly_vertical (x₀ : F) :
    linePoly (.vertical x₀) = MvPolynomial.X 0 - MvPolynomial.C x₀ := rfl

/-- Definitional expansion of `AffinePlaneCurve.linePoly` on non-vertical lines. -/
theorem linePoly_nonVertical (m b : F) :
    linePoly (.nonVertical m b) =
      MvPolynomial.X 1 - MvPolynomial.C m * MvPolynomial.X 0 - MvPolynomial.C b := rfl

@[simp, grind =] theorem totalDegree_linePoly (ℓ : FiniteFieldIncidence.AffineLine F) :
    (linePoly ℓ).totalDegree = 1 := by
  cases ℓ with
  | vertical x₀ =>
    rw [linePoly_vertical, sub_eq_add_neg, MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt]
    · exact MvPolynomial.totalDegree_X 0
    · simp
  | nonVertical m b =>
    refine le_antisymm ((MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))) (by simp))) ?_
    have hcoeff : (linePoly (.nonVertical m b)).coeff (Finsupp.single 1 1) ≠ 0 := by
      rw [linePoly_nonVertical, MvPolynomial.coeff_sub, MvPolynomial.coeff_sub,
        MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_C]
      simp [show Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 from fun h ↦ by
        simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h,
        show (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 from fun h ↦ by
        simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h]
    simpa [Finsupp.sum_single_index] using
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)

/-- The defining bivariate polynomial `linePoly ℓ` of any affine line is nonzero. -/
theorem linePoly_ne_zero (ℓ : FiniteFieldIncidence.AffineLine F) : linePoly ℓ ≠ 0 := fun h0 ↦ by
  have h := totalDegree_linePoly ℓ; rw [h0, MvPolynomial.totalDegree_zero] at h; omega

/-- The defining bivariate polynomial `linePoly ℓ` of any affine line is irreducible. -/
theorem irreducible_linePoly (ℓ : FiniteFieldIncidence.AffineLine F) : Irreducible (linePoly ℓ) :=
  irreducible_of_totalDegree_eq_one (totalDegree_linePoly ℓ)

@[simp, grind =]
theorem eval_linePoly_eq_zero_iff {p : F × F} {ℓ : FiniteFieldIncidence.AffineLine F} :
    MvPolynomial.eval ![p.1, p.2] (linePoly ℓ) = 0 ↔ ℓ.mem p := by
  cases ℓ with
  | vertical x₀ => simp [linePoly_vertical, sub_eq_zero]
  | nonVertical m b =>
    simp only [linePoly_nonVertical, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, FiniteFieldIncidence.AffineLine.mem_nonVertical]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Embeds a parameterized `FiniteFieldIncidence.AffineLine F` as an `AffinePlaneCurve F`. -/
noncomputable def ofAffineLine (ℓ : FiniteFieldIncidence.AffineLine F) : AffinePlaneCurve F :=
  ofPoly (linePoly ℓ) (linePoly_ne_zero ℓ)

/-- Definitional expansion of `AffinePlaneCurve.ofAffineLine`. -/
theorem ofAffineLine_def (ℓ : FiniteFieldIncidence.AffineLine F) :
    ofAffineLine ℓ = ofPoly (linePoly ℓ) (linePoly_ne_zero ℓ) := rfl

@[simp, grind =] theorem mem_ofAffineLine_iff {p : F × F} {ℓ : FiniteFieldIncidence.AffineLine F} :
    p ∈ ofAffineLine ℓ ↔ ℓ.mem p := by
  rw [ofAffineLine_def, mem_ofPoly_iff, eval_linePoly_eq_zero_iff]

@[simp, grind =] theorem degree_ofAffineLine (ℓ : FiniteFieldIncidence.AffineLine F) :
    (ofAffineLine ℓ).degree = 1 := by rw [ofAffineLine_def, degree_ofPoly, totalDegree_linePoly]

/-- Every embedded `AffineLine` has degree `1` (`IsLine`). -/
theorem isLine_ofAffineLine (ℓ : FiniteFieldIncidence.AffineLine F) : (ofAffineLine ℓ).IsLine := by
  rw [isLine_iff, degree_ofAffineLine]

/-- Every embedded `AffineLine` is irreducible (`IsIrreducible`). -/
theorem isIrreducible_ofAffineLine (ℓ : FiniteFieldIncidence.AffineLine F) :
    (ofAffineLine ℓ).IsIrreducible := (isLine_ofAffineLine ℓ).isIrreducible

/-- The embedding `ofAffineLine` from `FiniteFieldIncidence.AffineLine F` into `AffinePlaneCurve F`
is injective over every field `F`. -/
theorem ofAffineLine_injective : Function.Injective (ofAffineLine (F := F)) := by
  intro ℓ₁ ℓ₂ heq
  have hmem : ∀ p : F × F, ℓ₁.mem p ↔ ℓ₂.mem p := fun p ↦ by
    rw [← mem_ofAffineLine_iff, ← mem_ofAffineLine_iff, heq]
  cases ℓ₁ with
  | vertical x₀ =>
    exact FiniteFieldIncidence.eq_of_mem_of_mem_of_ne
      (show ((x₀, (0 : F)) : F × F) ≠ (x₀, 1) from fun h ↦ zero_ne_one (Prod.mk.inj h).2)
      rfl rfl ((hmem _).mp rfl) ((hmem _).mp rfl)
  | nonVertical m b =>
    have hx₁ : (FiniteFieldIncidence.AffineLine.nonVertical m b).mem (0, b) := by simp
    exact FiniteFieldIncidence.eq_of_mem_of_mem_of_ne
      (show (((0 : F), b) : F × F) ≠ (1, m * 1 + b) from fun h ↦ zero_ne_one (Prod.mk.inj h).1)
      hx₁ rfl ((hmem _).mp hx₁) ((hmem _).mp rfl)

private lemma eq_linear_of_totalDegree_le_one {f : MvPolynomial (Fin 2) F}
    (hf : f.totalDegree ≤ 1) :
    f = MvPolynomial.C (f.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (f.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (f.coeff 0) := by
  ext s
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, MvPolynomial.coeff_C, mul_ite, mul_one, mul_zero]
  have hs_sum : s.sum (fun _ e ↦ e) = s 0 + s 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  have h10 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
  have h0_s0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
    simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
  have h0_s1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
    simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) h
  by_cases hle : s 0 + s 1 ≤ 1
  · rcases (by omega : (s 0 = 0 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · obtain rfl : s = 0 := by ext i; fin_cases i <;> simp_all
      simp [Finsupp.single_eq_zero]
    · obtain rfl : s = Finsupp.single 0 1 := by ext i; fin_cases i <;> simp_all
      simp [h10, h0_s0]
    · obtain rfl : s = Finsupp.single 1 1 := by ext i; fin_cases i <;> simp_all
      simp [h10.symm, h0_s1]
  · have hcoeff0 : f.coeff s = 0 := by
      by_contra hne
      have htot := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      rw [hs_sum] at htot; omega
    simp [hcoeff0, show Finsupp.single (0 : Fin 2) 1 ≠ s from fun h ↦ hle (by rw [← h]; simp),
      show Finsupp.single (1 : Fin 2) 1 ≠ s from fun h ↦ hle (by rw [← h]; simp),
      show (0 : Fin 2 →₀ ℕ) ≠ s from fun h ↦ hle (by rw [← h]; simp)]

/-- Every degree-`1` affine plane curve arises as `ofAffineLine ℓ` for some `AffineLine F`. -/
theorem exists_ofAffineLine_of_isLine {γ : AffinePlaneCurve F} (hγ : γ.IsLine) :
    ∃ ℓ : FiniteFieldIncidence.AffineLine F, ofAffineLine ℓ = γ := by
  have hf_deg : γ.projPoly.rep.totalDegree = 1 := hγ
  let a := γ.projPoly.rep.coeff (Finsupp.single 0 1)
  let b := γ.projPoly.rep.coeff (Finsupp.single 1 1)
  let c := γ.projPoly.rep.coeff 0
  have hrep : γ.projPoly.rep = MvPolynomial.C a * MvPolynomial.X 0 +
      MvPolynomial.C b * MvPolynomial.X 1 + MvPolynomial.C c :=
    eq_linear_of_totalDegree_le_one hf_deg.le
  by_cases hb : b = 0
  · have ha : a ≠ 0 := fun ha0 ↦ by
      have hfC : γ.projPoly.rep = MvPolynomial.C c := by rw [hrep]; simp [ha0, hb]
      rw [hfC, MvPolynomial.totalDegree_C] at hf_deg; omega
    refine ⟨.vertical (-c / a), ?_⟩
    rw [ofAffineLine_def, ← ofPoly_rep γ, ofPoly_eq_ofPoly_iff]
    refine ⟨Units.mk0 a ha, ?_⟩
    rw [Units.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, Units.val_mk0,
      linePoly_vertical, hrep]
    have hac : (MvPolynomial.C (σ := Fin 2) a) * MvPolynomial.C (-c / a) = -MvPolynomial.C c := by
      rw [← map_mul, neg_div, mul_neg, mul_div_cancel₀ _ ha, map_neg]
    rw [hb, map_zero, zero_mul, add_zero, mul_sub, hac, sub_neg_eq_add]
  · refine ⟨.nonVertical (-a / b) (-c / b), ?_⟩
    rw [ofAffineLine_def, ← ofPoly_rep γ, ofPoly_eq_ofPoly_iff]
    refine ⟨Units.mk0 b hb, ?_⟩
    rw [Units.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, Units.val_mk0,
      linePoly_nonVertical, hrep]
    have hbc : (MvPolynomial.C (σ := Fin 2) b) * MvPolynomial.C (-c / b) = -MvPolynomial.C c := by
      rw [← map_mul, neg_div, mul_neg, mul_div_cancel₀ _ hb, map_neg]
    have hba : (MvPolynomial.C (σ := Fin 2) b) * MvPolynomial.C (-a / b) = -MvPolynomial.C a := by
      rw [← map_mul, neg_div, mul_neg, mul_div_cancel₀ _ hb, map_neg]
    linear_combination -(MvPolynomial.X (R := F) (0 : Fin 2)) * hba - hbc

end LinePolyAPI

/-- Canonical equivalence between parameterized affine lines `FiniteFieldIncidence.AffineLine F` and
degree-`1` affine plane curves `{γ : AffinePlaneCurve F // γ.IsLine}`. -/
noncomputable def affineLineEquiv (F : Type*) [Field F] :
    FiniteFieldIncidence.AffineLine F ≃ {γ : AffinePlaneCurve F // γ.IsLine} :=
  Equiv.ofBijective (fun ℓ ↦ ⟨ofAffineLine ℓ, isLine_ofAffineLine ℓ⟩)
    ⟨fun _ _ h ↦ ofAffineLine_injective (Subtype.ext_iff.mp h),
     fun ⟨_, hγ⟩ ↦ let ⟨ℓ, hℓ⟩ := exists_ofAffineLine_of_isLine hγ; ⟨ℓ, Subtype.ext hℓ⟩⟩

@[simp, grind =]
theorem affineLineEquiv_apply (F : Type*) [Field F] (ℓ : FiniteFieldIncidence.AffineLine F) :
    (affineLineEquiv F ℓ : AffinePlaneCurve F) = ofAffineLine ℓ := rfl

@[simp, grind =]
theorem ofAffineLine_affineLineEquiv_symm {F : Type*} [Field F]
    (γ : {γ : AffinePlaneCurve F // γ.IsLine}) :
    ofAffineLine ((affineLineEquiv F).symm γ) = (γ : AffinePlaneCurve F) :=
  congrArg Subtype.val ((affineLineEquiv F).apply_symm_apply γ)

@[simp, grind =] theorem mem_affineLineEquiv_symm_iff {F : Type*} [Field F]
    (γ : {γ : AffinePlaneCurve F // γ.IsLine}) (p : F × F) :
    ((affineLineEquiv F).symm γ).mem p ↔ p ∈ (γ : AffinePlaneCurve F) := by
  rw [← mem_ofAffineLine_iff, ofAffineLine_affineLineEquiv_symm]

end AffinePlaneCurve

end Papers.arxiv_2211_09465
