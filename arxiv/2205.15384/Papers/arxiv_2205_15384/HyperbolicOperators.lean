module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Tlyustangelov, "Proper symmetries of
   3-dimensional continued fractions", arXiv:2205.15384, https://arxiv.org/abs/2205.15384.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Papers.arxiv_2205_15384.KleinPolyhedron

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Norm.Defs
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Hyperbolic Operators, Eigenspace Families, and Totally Real Number Fields

This module formalizes hyperbolic operators in `GLₙ(ℤ)` and `SLₙ(ℤ)`, their eigenspace line
families, and Proposition 1 from Section 1 of
I. A. Tlyustangelov, *Proper symmetries of 3-dimensional continued fractions*
(`arXiv:2205.15384v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_15384.IsHyperbolicGL`, `Papers.arxiv_2205_15384.slToGL`,
  `Papers.arxiv_2205_15384.IsHyperbolicSL`, and `Papers.arxiv_2205_15384.IsEigenspaceFamily`:
  hyperbolic operators in `GLₙ(ℤ)` and `SLₙ(ℤ)` and their invariant spanning eigenspace families.
* `Papers.arxiv_2205_15384.isHyperbolicGL_conj`,
  `Papers.arxiv_2205_15384.pos_of_isHyperbolicGL`, and
  `Papers.arxiv_2205_15384.existsUnique_cons_one_mem_line`: conjugation invariance,
  positive dimension, and unique normalized eigenvector `(1, α₁, …, αₘ)` on each invariant line.
* `Papers.arxiv_2205_15384.exists_totallyReal_basis_iff_exists_isHyperbolicSL`: equivalence
  between totally real number field bases `(1, α₁, …, αₘ)` over `ℚ` and eigenvectors of
  hyperbolic operators in `SLₘ₊₁(ℤ)`.
* `Papers.arxiv_2205_15384.eigenbasis_of_isHyperbolicGL`: identification of the number field
  `ℚ(α₁, …, αₘ)` and the bijection between its real embeddings and the eigenspace lines.

## Source correspondence

* Section 1, lines 169–177 & Proposition 1:
  `IsHyperbolicGL`, `IsHyperbolicSL`, `IsEigenspaceFamily`, `existsUnique_cons_one_mem_line`,
  `exists_totallyReal_basis_iff_exists_isHyperbolicSL`, `eigenbasis_of_isHyperbolicGL`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### Hyperbolic operators and eigenspace line families -/

/-- An operator `A ∈ GLₙ(ℤ)` is hyperbolic if its characteristic polynomial is irreducible over `ℚ`
and splits into linear factors over `ℝ`. -/
def IsHyperbolicGL {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  Irreducible ((A.1.map (Int.cast : ℤ → ℚ)).charpoly) ∧
    ((A.1.map (Int.cast : ℤ → ℝ)).charpoly).Splits

/-- Unfolding lemma for `IsHyperbolicGL`. -/
theorem isHyperbolicGL_def {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsHyperbolicGL A =
      (Irreducible ((A.1.map (Int.cast : ℤ → ℚ)).charpoly) ∧
        ((A.1.map (Int.cast : ℤ → ℝ)).charpoly).Splits) := by
  rfl

/-- Characterization of `IsHyperbolicGL`. -/
@[simp, grind =]
theorem isHyperbolicGL_iff {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ} :
    IsHyperbolicGL A ↔
      Irreducible ((A.1.map (Int.cast : ℤ → ℚ)).charpoly) ∧
        ((A.1.map (Int.cast : ℤ → ℝ)).charpoly).Splits :=
  Iff.rfl

private theorem map_intCast_charpoly_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {R : Type*} [CommRing R] :
    (M.map (Int.cast : ℤ → R)).charpoly = M.charpoly.map (Int.castRingHom R) := by
  simpa using Matrix.charpoly_map M (Int.castRingHom R)

/-- The real characteristic polynomial of an integer matrix equals the base-changed rational
characteristic polynomial. -/
theorem real_charpoly_eq_map_rat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → ℝ)).charpoly =
      ((M.map (Int.cast : ℤ → ℚ)).charpoly).map (algebraMap ℚ ℝ) := by
  rw [map_intCast_charpoly_eq, map_intCast_charpoly_eq, Polynomial.map_map]
  congr 1

/-- Hyperbolicity in `GLₙ(ℤ)` is invariant under conjugation by any `X ∈ GLₙ(ℤ)`. -/
theorem isHyperbolicGL_conj {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hA : IsHyperbolicGL A) (X : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsHyperbolicGL (X * A * X⁻¹) := by
  have hchar : (X * A * X⁻¹).1.charpoly = A.1.charpoly := by
    change (X.1 * A.1 * (X⁻¹).1).charpoly = A.1.charpoly
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    have hinv : (X⁻¹).1 * X.1 = 1 := by simp
    rw [hinv, Matrix.one_mul]
  rcases hA with ⟨hirr, hsplit⟩
  refine ⟨?_, ?_⟩
  · rw [map_intCast_charpoly_eq, hchar, ← map_intCast_charpoly_eq]
    exact hirr
  · rw [map_intCast_charpoly_eq, hchar, ← map_intCast_charpoly_eq]
    exact hsplit

/-- Hyperbolicity conjugation invariance as an equivalence. -/
theorem isHyperbolicGL_conj_iff {n : ℕ} (A X : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsHyperbolicGL (X * A * X⁻¹) ↔ IsHyperbolicGL A := by
  refine ⟨fun h ↦ ?_, fun h ↦ isHyperbolicGL_conj h X⟩
  have h' := isHyperbolicGL_conj h X⁻¹
  simpa [mul_assoc] using h'

/-- Any hyperbolic operator acts on a positive-dimensional space (`0 < n`). -/
theorem pos_of_isHyperbolicGL {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    (hA : IsHyperbolicGL A) : 0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst hn0
  have h1 : (A.1.map (Int.cast : ℤ → ℚ)).charpoly = 1 := by simp
  exact hA.1.not_isUnit (h1 ▸ isUnit_one)

/-- Canonical group homomorphism embedding `SLₙ(ℤ)` into `GLₙ(ℤ)`. -/
def slToGL {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    Matrix.GeneralLinearGroup (Fin n) ℤ :=
  Matrix.SpecialLinearGroup.toGL A

/-- Unfolding lemma for `slToGL`. -/
theorem slToGL_def {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    slToGL A = Matrix.SpecialLinearGroup.toGL A := by
  rfl

/-- Underlying matrix of `slToGL A`. -/
@[simp, grind =]
theorem slToGL_val {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    (slToGL A).1 = A.1 := by
  rfl

/-- `slToGL` preserves `1`. -/
@[simp, grind =]
theorem slToGL_one {n : ℕ} :
    slToGL (1 : Matrix.SpecialLinearGroup (Fin n) ℤ) = 1 :=
  Matrix.SpecialLinearGroup.toGL.map_one

/-- `slToGL` preserves multiplication. -/
@[simp, grind =]
theorem slToGL_mul {n : ℕ} (A B : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    slToGL (A * B) = slToGL A * slToGL B :=
  Matrix.SpecialLinearGroup.toGL.map_mul A B

/-- An operator `A ∈ SLₙ(ℤ)` is hyperbolic if its image in `GLₙ(ℤ)` is hyperbolic. -/
def IsHyperbolicSL {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) : Prop :=
  IsHyperbolicGL (slToGL A)

/-- Unfolding lemma for `IsHyperbolicSL`. -/
theorem isHyperbolicSL_def {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    IsHyperbolicSL A = IsHyperbolicGL (slToGL A) := by
  rfl

/-- Characterization of `IsHyperbolicSL`. -/
@[simp, grind =]
theorem isHyperbolicSL_iff {n : ℕ} {A : Matrix.SpecialLinearGroup (Fin n) ℤ} :
    IsHyperbolicSL A ↔
      Irreducible ((A.1.map (Int.cast : ℤ → ℚ)).charpoly) ∧
        ((A.1.map (Int.cast : ℤ → ℝ)).charpoly).Splits :=
  Iff.rfl

/-- A family `l` of `n` lines in `ℝⁿ` is an eigenspace family of `A ∈ GLₙ(ℤ)` if it is a spanning
line family and every line `l i` is invariant under `glLinearEquiv A`. -/
def IsEigenspaceFamily {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Prop :=
  IsSpanningLineFamily l ∧ ∀ i, ∀ x ∈ l i, glLinearEquiv A x ∈ l i

/-- Unfolding lemma for `IsEigenspaceFamily`. -/
theorem isEigenspaceFamily_def {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsEigenspaceFamily A l =
      (IsSpanningLineFamily l ∧ ∀ i, ∀ x ∈ l i, glLinearEquiv A x ∈ l i) := by
  rfl

/-- Characterization of `IsEigenspaceFamily`. -/
@[simp, grind =]
theorem isEigenspaceFamily_iff {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} :
    IsEigenspaceFamily A l ↔
      IsSpanningLineFamily l ∧ ∀ i, ∀ x ∈ l i, glLinearEquiv A x ∈ l i :=
  Iff.rfl

/-- `IsEigenspaceFamily` is invariant under permuting the lines. -/
theorem IsEigenspaceFamily.comp_perm {n : ℕ} {A : Matrix.GeneralLinearGroup (Fin n) ℤ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsEigenspaceFamily A l)
    (σ : Equiv.Perm (Fin n)) :
    IsEigenspaceFamily A (l ∘ σ) :=
  ⟨hl.1.comp_perm σ, fun i x hx ↦ hl.2 (σ i) x hx⟩

/-- `IsEigenspaceFamily` is equivariant under `GLₙ(ℤ)` conjugation. -/
theorem IsEigenspaceFamily.map_glLinearEquiv {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsEigenspaceFamily A l) (X : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsEigenspaceFamily (X * A * X⁻¹) (mapLineFamily X l) := by
  refine ⟨hl.1.map_glLinearEquiv X, fun i y hy ↦ ?_⟩
  rw [mapLineFamily_apply, Submodule.mem_map] at hy ⊢
  rcases hy with ⟨x, hx, rfl⟩
  refine ⟨glLinearEquiv A x, hl.2 i x hx, ?_⟩
  change glLinearEquiv X (glLinearEquiv A x) = glLinearEquiv (X * A * X⁻¹) (glLinearEquiv X x)
  rw [← glLinearEquiv_mul_apply, ← glLinearEquiv_mul_apply, mul_assoc, mul_assoc, inv_mul_cancel,
    mul_one]

/-- `GLₙ(ℤ)` conjugation equivariance of `IsEigenspaceFamily` as an equivalence. -/
theorem isEigenspaceFamily_conj_iff {n : ℕ}
    (A X : Matrix.GeneralLinearGroup (Fin n) ℤ) (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsEigenspaceFamily (X * A * X⁻¹) (mapLineFamily X l) ↔ IsEigenspaceFamily A l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_glLinearEquiv X⟩
  have h' := h.map_glLinearEquiv X⁻¹
  simpa [mul_assoc, ← mapLineFamily_mul] using h'

/-- Every nonzero vector in an invariant line of `glLinearEquiv A` is an eigenvector of `A`. -/
theorem exists_eigenvalue_of_mem_invt_line {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) ℤ) {L : Submodule ℝ (Fin n → ℝ)}
    (hL1 : Module.finrank ℝ L = 1) (hLinv : ∀ x ∈ L, glLinearEquiv A x ∈ L)
    {v : Fin n → ℝ} (hvL : v ∈ L) (hv0 : v ≠ 0) :
    ∃ μ : ℝ, glLinearEquiv A v = μ • v := by
  have hspan := span_singleton_eq_of_finrank_eq_one hL1 hvL hv0
  have hAv : glLinearEquiv A v ∈ Submodule.span ℝ {v} := by
    rw [hspan]
    exact hLinv v hvL
  rw [Submodule.mem_span_singleton] at hAv
  rcases hAv with ⟨μ, hμ⟩
  exact ⟨μ, hμ.symm⟩

/-- For any nonzero vector `v : Fin n → ℝ` which is an eigenvector of a hyperbolic `A ∈ GLₙ(ℤ)`,
the coordinates of `v` are `ℚ`-linearly independent in `ℝ` (and in particular nonzero). -/
theorem linearIndependent_rat_of_eigenvector_isHyperbolicGL {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ} (hA : IsHyperbolicGL A)
    {v : Fin n → ℝ} (hv0 : v ≠ 0) {μ : ℝ} (hAv : glLinearEquiv A v = μ • v) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro q hq
  let AQ : Matrix (Fin n) (Fin n) ℚ := A.1.map (Int.cast : ℤ → ℚ)
  let fT : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin AQᵀ
  let W : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { r : Fin n → ℚ | ∑ i, (r i : ℝ) * v i = 0 }
      zero_mem' := by simp
      add_mem' := fun {r₁ r₂} h₁ h₂ ↦ by
        change ∑ i, ((r₁ i + r₂ i : ℚ) : ℝ) * v i = 0
        simp only [Rat.cast_add, add_mul, Finset.sum_add_distrib]
        have h₁' : ∑ i, (r₁ i : ℝ) * v i = 0 := h₁
        have h₂' : ∑ i, (r₂ i : ℝ) * v i = 0 := h₂
        rw [h₁', h₂', add_zero]
      smul_mem' := fun c {r} hr ↦ by
        change ∑ i, ((c * r i : ℚ) : ℝ) * v i = 0
        simp only [Rat.cast_mul, mul_assoc, ← Finset.mul_sum]
        have hr' : ∑ i, (r i : ℝ) * v i = 0 := hr
        rw [hr', mul_zero] }
  have hAT_irr : Irreducible AQᵀ.charpoly := by
    rw [Matrix.charpoly_transpose]
    exact hA.1
  have hWinv : W ≤ W.comap fT := by
    intro r hr
    change ∑ i, ((AQᵀ *ᵥ r) i : ℝ) * v i = 0
    have hcast :
        (∑ i, ((AQᵀ *ᵥ r) i : ℝ) * v i) =
          (fun i ↦ (r i : ℝ)) ⬝ᵥ ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
      simp only [AQ, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
        Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcast]
    have hAv' : (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v = μ • v := by
      simpa [glLinearEquiv_apply] using hAv
    rw [hAv', dotProduct_smul]
    have hr' : (fun i ↦ (r i : ℝ)) ⬝ᵥ v = 0 := hr
    rw [hr', smul_zero]
  have hfac := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W fT hWinv
  rw [Matrix.charpoly_mulVecLin] at hfac
  rcases hAT_irr.isUnit_or_isUnit hfac with hu | hu
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [LinearMap.charpoly_natDegree] at hdeg
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hdeg
    have hqW : q ∈ W := by
      change ∑ i, (q i : ℝ) * v i = 0
      simpa [Algebra.smul_def] using hq
    rw [hbot, Submodule.mem_bot] at hqW
    exact fun i ↦ congr_fun hqW i
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [LinearMap.charpoly_natDegree] at hdeg
    have htot := Submodule.finrank_quotient_add_finrank W
    rw [hdeg, zero_add] at htot
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq htot
    exfalso
    apply hv0
    ext j
    let ej : Fin n → ℚ := fun i ↦ if i = j then 1 else 0
    have hej : ej ∈ W := by
      rw [htop]
      trivial
    have hej' : ∑ i, (ej i : ℝ) * v i = 0 := hej
    have hsingle : (∑ i, (ej i : ℝ) * v i) = v j := by
      rw [Finset.sum_eq_single j]
      · simp [ej]
      · intro i _ hij
        simp [ej, hij]
      · simp
    exact hsingle ▸ hej'

theorem coord_ne_zero_of_eigenvector_isHyperbolicGL {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) ℤ} (hA : IsHyperbolicGL A)
    {v : Fin n → ℝ} (hv0 : v ≠ 0) {μ : ℝ} (hAv : glLinearEquiv A v = μ • v) (k : Fin n) :
    v k ≠ 0 := by
  have hli := linearIndependent_rat_of_eigenvector_isHyperbolicGL hA hv0 hAv
  exact hli.ne_zero k

/-- Every invariant line `l i` in an eigenspace family of a hyperbolic operator `A ∈ GLₘ₊₁(ℤ)`
contains a unique vector whose initial coordinate is `1`, i.e. of the form `Fin.cons 1 α`. -/
theorem existsUnique_cons_one_mem_line {m : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ} (hA : IsHyperbolicGL A)
    {l : Fin (m + 1) → Submodule ℝ (Fin (m + 1) → ℝ)} (hl : IsEigenspaceFamily A l)
    (i : Fin (m + 1)) :
    ∃! α : Fin m → ℝ, (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) ∈ l i := by
  have hl_span : IsSpanningLineFamily l := hl.1
  have hl_dim : ∀ k, Module.finrank ℝ (l k) = 1 :=
    (isSpanningLineFamily_iff.mp hl_span).1
  obtain ⟨v, hvL, hv0⟩ := hl_span.exists_ne_zero_mem i
  obtain ⟨μ, hAv⟩ := exists_eigenvalue_of_mem_invt_line A (hl_dim i) (hl.2 i) hvL hv0
  have hv0_ne : v 0 ≠ 0 := coord_ne_zero_of_eigenvector_isHyperbolicGL hA hv0 hAv 0
  let w : Fin (m + 1) → ℝ := (v 0)⁻¹ • v
  have hw_mem : w ∈ l i := Submodule.smul_mem _ _ hvL
  have hw0 : w 0 = 1 := by simp [w, inv_mul_cancel₀ hv0_ne]
  have hw_cons : (Fin.cons (1 : ℝ) (Fin.tail w) : Fin (m + 1) → ℝ) = w := by
    rw [← hw0]
    exact Fin.cons_self_tail w
  refine ⟨Fin.tail w, hw_cons.symm ▸ hw_mem, ?_⟩
  intro β hβ
  have hspan := span_singleton_eq_of_finrank_eq_one (hl_dim i) hvL hv0
  have hβ_span : (Fin.cons (1 : ℝ) β : Fin (m + 1) → ℝ) ∈ Submodule.span ℝ {v} := by
    rw [hspan]
    exact hβ
  rw [Submodule.mem_span_singleton] at hβ_span
  rcases hβ_span with ⟨c, hc⟩
  have hc0 : c * v 0 = 1 := by
    simpa using congr_fun hc 0
  have hc_eq : c = (v 0)⁻¹ := eq_inv_of_mul_eq_one_left hc0
  have hcons_eq : (Fin.cons (1 : ℝ) β : Fin (m + 1) → ℝ) = w := by
    rw [← hc, hc_eq]
  ext j
  simpa [Fin.tail] using congr_fun hcons_eq j.succ

/-- For a totally real number field `K`, the cardinality of its real embeddings `K →+* ℝ` equals
its degree `[K : ℚ]`. -/
theorem card_real_ringHom_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] :
    Fintype.card (K →+* ℝ) = Module.finrank ℚ K := by
  classical
  let e1 : (K →+* ℝ) ≃ {φ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
    { toFun := fun σ ↦ ⟨Complex.ofRealHom.comp σ, by
        ext x
        simp [NumberField.ComplexEmbedding.conjugate_coe_eq]⟩
      invFun := fun φ ↦ NumberField.ComplexEmbedding.IsReal.embedding φ.2
      left_inv := fun σ ↦ by
        ext x
        simp [NumberField.ComplexEmbedding.IsReal.embedding]
      right_inv := fun φ ↦ by
        ext x
        exact NumberField.ComplexEmbedding.IsReal.coe_embedding_apply φ.2 x }
  have hcard1 : Fintype.card (K →+* ℝ) =
      Fintype.card {φ : K →+* ℂ // NumberField.ComplexEmbedding.IsReal φ} :=
    Fintype.card_congr e1
  rw [hcard1, NumberField.InfinitePlace.card_real_embeddings, NumberField.IsTotallyReal.finrank]

private theorem isTotallyReal_adjoin_of_irreducible_splits {p : Polynomial ℚ}
    (hp_irr : Irreducible p) (hp_split : (p.map (algebraMap ℚ ℝ)).Splits)
    {μ : ℝ} (hμ : Polynomial.aeval μ p = 0) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {μ}
    NumberField K ∧ NumberField.IsTotallyReal K ∧ Module.finrank ℚ K = p.natDegree := by
  intro K
  have hp_ne : p ≠ 0 := hp_irr.ne_zero
  let p_monic : Polynomial ℚ := Polynomial.C p.leadingCoeff⁻¹ * p
  have hpm_monic : p_monic.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)]
  have hpm_irr : Irreducible p_monic := by
    have hu : IsUnit (Polynomial.C p.leadingCoeff⁻¹) :=
      Polynomial.isUnit_C.mpr
        (IsUnit.mk0 _ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)))
    dsimp [p_monic]
    rw [mul_comm]
    exact (irreducible_mul_isUnit hu).mpr hp_irr
  have hpm_aeval : Polynomial.aeval μ p_monic = 0 := by
    simp [p_monic, hμ]
  have hmin : minpoly ℚ μ = p_monic := (minpoly.eq_of_irreducible_of_monic hpm_irr hpm_aeval
    hpm_monic).symm
  have hint : IsIntegral ℚ μ := ⟨p_monic, hpm_monic, hpm_aeval⟩
  have hfin : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hint
  have hNF : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  have hdeg : Module.finrank ℚ K = p.natDegree := by
    rw [IntermediateField.adjoin.finrank hint, hmin]
    simp [p_monic,
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne))]
  have hpm_split : (p_monic.map (algebraMap ℚ ℝ)).Splits := by
    simp only [p_monic, Polynomial.map_mul, Polynomial.map_C]
    exact (Polynomial.Splits.C _).mul hp_split
  have hTR : NumberField.IsTotallyReal K := by
    let _ := hNF
    rw [NumberField.isTotallyReal_iff]
    intro w
    rw [NumberField.InfinitePlace.isReal_iff]
    let φ : K →+* ℂ := w.embedding
    let μK : K := IntermediateField.AdjoinSimple.gen ℚ μ
    have hμK_min : minpoly ℚ μK = p_monic := by
      rw [← hmin]
      exact (minpoly.algebraMap_eq K.val.injective μK).symm
    have hφμ_root : Polynomial.aeval (φ μK) p_monic = 0 := by
      have h1 : Polynomial.aeval μK p_monic = 0 := hμK_min ▸ minpoly.aeval ℚ μK
      have h2 := congr_arg φ h1
      rw [map_zero, Polynomial.aeval_def] at h2
      rw [Polynomial.aeval_def]
      have hcomp : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := RingHom.ext fun q ↦ by simp
      rw [← hcomp, ← Polynomial.hom_eval₂]
      exact h2
    have hφμ_real : (NumberField.ComplexEmbedding.conjugate φ) μK = φ μK := by
      have hmemC : φ μK ∈ p_monic.rootSet ℂ :=
        (Polynomial.mem_rootSet_of_ne hpm_monic.ne_zero).mpr hφμ_root
      have himg : (IsScalarTower.toAlgHom ℚ ℝ ℂ) '' p_monic.rootSet ℝ = p_monic.rootSet ℂ :=
        hpm_split.image_rootSet_of_map_ne_zero (IsScalarTower.toAlgHom ℚ ℝ ℂ)
          (Polynomial.map_ne_zero hpm_monic.ne_zero)
      rw [← himg] at hmemC
      rcases hmemC with ⟨r, _, hr⟩
      have hr' : (r : ℂ) = φ μK := hr
      simp [NumberField.ComplexEmbedding.conjugate_coe_eq, ← hr']
    rw [NumberField.ComplexEmbedding.isReal_iff]
    let pb := IntermediateField.adjoin.powerBasis hint
    have hgen : IntermediateField.adjoin ℚ ({μK} : Set K) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      rw [← pb.basis.sum_repr y]
      refine sum_mem fun i _ ↦ ?_
      refine Subalgebra.smul_mem (IntermediateField.adjoin ℚ ({μK} : Set K)).toSubalgebra ?_ _
      have hbi : pb.basis i = μK ^ (i : ℕ) := by
        simp [pb, μK]
      rw [hbi]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ μK) _
    have halg_eq : (NumberField.ComplexEmbedding.conjugate φ).toRatAlgHom = φ.toRatAlgHom := by
      have hcomp :
          (NumberField.ComplexEmbedding.conjugate φ).toRatAlgHom.comp
              (IntermediateField.adjoin ℚ ({μK} : Set K)).val =
            φ.toRatAlgHom.comp (IntermediateField.adjoin ℚ ({μK} : Set K)).val := by
        apply IntermediateField.adjoin_algHom_ext ℚ
        rintro y rfl
        exact hφμ_real
      ext x
      have hx : x ∈ IntermediateField.adjoin ℚ ({μK} : Set K) := by
        rw [hgen]
        trivial
      exact AlgHom.congr_fun hcomp ⟨x, hx⟩
    ext x
    exact AlgHom.congr_fun halg_eq x
  exact ⟨hNF, hTR, hdeg⟩

private theorem eigenvector_mem_subfield_of_simple_root {n : ℕ}
    (K : IntermediateField ℚ ℝ)
    (MQ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hMQ_sep : MQ.charpoly.Separable)
    {μK : K} (hμK : Polynomial.aeval μK MQ.charpoly = 0)
    {v : Fin (n + 1) → ℝ} (hv0 : v 0 = 1)
    (hMv : (MQ.map (algebraMap ℚ ℝ)) *ᵥ v = (μK : ℝ) • v) :
    ∀ j, v j ∈ K := by
  let MK : Matrix (Fin (n + 1)) (Fin (n + 1)) K := MQ.map (algebraMap ℚ K)
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) K := Matrix.scalar (Fin (n + 1)) μK - MK
  have hdetB : B.det = 0 := by
    have heval : MK.charpoly.eval μK = B.det := Matrix.eval_charpoly MK μK
    rw [← heval, Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hμK
  obtain ⟨u, hu_ne, hBu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetB
  have hMu : MK *ᵥ u = μK • u := by
    ext i
    have hi := congr_fun hBu i
    simp only [B, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply,
      Matrix.scalar_apply, Matrix.mulVec_diagonal] at hi
    change μK * u i - (MK *ᵥ u) i = 0 at hi
    exact congr_arg Subtype.val (sub_eq_zero.mp hi).symm
  let uR : Fin (n + 1) → ℝ := fun i ↦ (u i : ℝ)
  have huR_ne : uR ≠ 0 := by
    intro h0
    apply hu_ne
    ext i
    have h0i : (u i : ℝ) = 0 := congr_fun h0 i
    exact congr_arg Subtype.val (K.val.injective (h0i.trans (map_zero K.val).symm))
  have hMuR : (MQ.map (algebraMap ℚ ℝ)) *ᵥ uR = (μK : ℝ) • uR := by
    ext i
    have hi := congr_arg (algebraMap K ℝ) (congr_fun hMu i)
    have hmap : (algebraMap K ℝ) ((MK *ᵥ u) i) = ((MQ.map (algebraMap ℚ ℝ)) *ᵥ uR) i := by
      simp [MK, uR, Matrix.mulVec, dotProduct]
    rw [hmap] at hi
    simpa [uR, Algebra.smul_def] using hi
  let fR : Module.End ℝ (Fin (n + 1) → ℝ) := Matrix.mulVecLin (MQ.map (algebraMap ℚ ℝ))
  let gR : Module.End ℝ (Fin (n + 1) → ℝ) := fR - (μK : ℝ) • 1
  have hker_dim : Module.finrank ℝ (LinearMap.ker gR) ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker gR) := hgt
    have hinv : ∀ x ∈ LinearMap.ker gR, gR x ∈ LinearMap.ker gR := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      rw [hx, map_zero]
    have hfac := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (LinearMap.ker gR) gR
      hinv
    have hres0 : gR.restrict hinv = 0 :=
      LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext (LinearMap.mem_ker.mp hx)
    rw [hres0, LinearMap.charpoly_zero] at hfac
    have hdvd : (Polynomial.X : Polynomial ℝ) ^ 2 ∣ gR.charpoly := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
      rw [hfac, hk, pow_add, mul_assoc]
      exact dvd_mul_right _ _
    have hgchar : gR.charpoly = fR.charpoly.comp (Polynomial.X + Polynomial.C (μK : ℝ)) :=
      LinearMap.charpoly_sub_smul fR (μK : ℝ)
    have hfchar : fR.charpoly = MQ.charpoly.map (algebraMap ℚ ℝ) := by
      rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_map]
    have hsepR : fR.charpoly.Separable := by
      rw [hfchar]
      exact hMQ_sep.map
    have hdvd' : (Polynomial.X - Polynomial.C (μK : ℝ)) ^ 2 ∣ fR.charpoly := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q.comp (Polynomial.X - Polynomial.C (μK : ℝ)), ?_⟩
      have hcomp :=
        congr_arg (fun P : Polynomial ℝ ↦ P.comp (Polynomial.X - Polynomial.C (μK : ℝ)))
          (hgchar.symm.trans hq)
      simpa [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
        Polynomial.comp_assoc] using hcomp
    have hroot2 : ¬ fR.charpoly.Separable := by
      intro hs
      have hnd := Polynomial.Separable.squarefree hs (Polynomial.X - Polynomial.C (μK : ℝ))
        (by simpa [sq] using hdvd')
      exact (Polynomial.not_isUnit_X_sub_C (μK : ℝ)) hnd
    exact hroot2 hsepR
  have huR_ker : uR ∈ LinearMap.ker gR := by
    rw [LinearMap.mem_ker]
    ext i
    simpa [gR, fR, sub_eq_zero] using congr_fun hMuR i
  have hv_ker : v ∈ LinearMap.ker gR := by
    rw [LinearMap.mem_ker]
    ext i
    simpa [gR, fR, sub_eq_zero] using congr_fun hMv i
  have hdim1 : Module.finrank ℝ (LinearMap.ker gR) = 1 := by
    have hnt : Nontrivial (LinearMap.ker gR) :=
      ⟨⟨⟨uR, huR_ker⟩, 0, fun h ↦ huR_ne (congr_arg Subtype.val h)⟩⟩
    have hpos : 0 < Module.finrank ℝ (LinearMap.ker gR) := Module.finrank_pos
    omega
  have hspan := span_singleton_eq_of_finrank_eq_one hdim1 huR_ker huR_ne
  have hv_span : v ∈ Submodule.span ℝ {uR} := by
    rw [hspan]
    exact hv_ker
  rw [Submodule.mem_span_singleton] at hv_span
  rcases hv_span with ⟨c, hc⟩
  have hc0 : c * (u 0 : ℝ) = 1 := by
    simpa [uR, hv0] using congr_fun hc 0
  have hu0_ne : u 0 ≠ 0 := by
    intro h0
    rw [h0] at hc0
    simp at hc0
  have hc_mem : c = ((u 0)⁻¹ : K) := by
    have h1 : (((u 0)⁻¹ : K) : ℝ) * (u 0 : ℝ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ hu0_ne
    exact mul_right_cancel₀ (by exact_mod_cast hu0_ne) (hc0.trans h1.symm)
  intro j
  have hvj : v j = (((u 0)⁻¹ * u j : K) : ℝ) := by
    have hj := (congr_fun hc j).symm
    simpa [uR, hc_mem] using hj
  rw [hvj]
  exact ((u 0)⁻¹ * u j).2

private theorem exists_hyperbolic_matrix_of_totallyReal_basis {m : ℕ} {α : Fin m → ℝ}
    (K : IntermediateField ℚ ℝ) [NumberField K] [NumberField.IsTotallyReal K]
    (b : Module.Basis (Fin (m + 1)) ℚ K)
    (hb : ∀ j, (b j : ℝ) = (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) j) :
    ∃ A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
      IsHyperbolicSL A ∧
        ∃ μ : ℝ, (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) =
          μ • (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) := by
  have hfinrank : Module.finrank ℚ K = m + 1 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨1, ?_, 1, by
      ext i
      fin_cases i
      simp [Matrix.mulVec, dotProduct]⟩
    rw [isHyperbolicSL_iff]
    have hcharQ : (((1 : Matrix.SpecialLinearGroup (Fin 1) ℤ).1).map (Int.cast : ℤ → ℚ)).charpoly =
        Polynomial.X - 1 := by
      have h1 : (((1 : Matrix.SpecialLinearGroup (Fin 1) ℤ).1).map (Int.cast : ℤ → ℚ)) = 1 := by
        ext i j
        fin_cases i
        fin_cases j
        simp
      rw [h1, Matrix.charpoly_one, Fintype.card_fin, pow_one]
    have hcharR : (((1 : Matrix.SpecialLinearGroup (Fin 1) ℤ).1).map (Int.cast : ℤ → ℝ)).charpoly =
        Polynomial.X - 1 := by
      have h1 : (((1 : Matrix.SpecialLinearGroup (Fin 1) ℤ).1).map (Int.cast : ℤ → ℝ)) = 1 := by
        ext i j
        fin_cases i
        fin_cases j
        simp
      rw [h1, Matrix.charpoly_one, Fintype.card_fin, pow_one]
    refine ⟨?_, ?_⟩
    · rw [hcharQ]
      simpa using Polynomial.irreducible_X_sub_C (1 : ℚ)
    · rw [hcharR]
      simpa using Polynomial.Splits.X_sub_C (1 : ℝ)
  · classical
    let subZ : Submonoid (NumberField.RingOfIntegers K) :=
      Algebra.algebraMapSubmonoid (NumberField.RingOfIntegers K) (nonZeroDivisors ℤ)
    have hden_b : ∀ j : Fin (m + 1), ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℤ) • b j) := by
      intro j
      obtain ⟨⟨s, hs⟩, y, hy⟩ := IsLocalization.exists_integer_multiple subZ (b j)
      rcases hs with ⟨d, hd_mem, rfl⟩
      have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd_mem
      refine ⟨d.natAbs, Int.natAbs_pos.mpr hd0, ?_⟩
      have hy_int : IsIntegral ℤ (d • b j) := by
        have heq : d • b j = (y : K) := by
          simpa [Algebra.smul_def] using hy.symm
        rw [heq]
        exact y.2
      rcases Int.natAbs_eq d with hd_eq | hd_eq
      · have hcast : ((d.natAbs : ℤ) • b j) = d • b j := by rw [← hd_eq]
        rwa [hcast]
      · have hcast : ((d.natAbs : ℤ) • b j) = -(d • b j) := by
          have hd' : (d.natAbs : ℤ) = -d := by omega
          rw [hd', neg_smul]
        rw [hcast]
        exact hy_int.neg
    choose db hdb_pos hdb_int using hden_b
    let D₁ : ℕ := ∏ j : Fin (m + 1), db j
    have hD₁_pos : 0 < D₁ := Finset.prod_pos fun j _ ↦ hdb_pos j
    have hD₁_int : ∀ j : Fin (m + 1), IsIntegral ℤ ((D₁ : ℤ) • b j) := by
      intro j
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem db (Finset.mem_univ j)
      dsimp only [D₁]
      rw [hq, Nat.cast_mul, mul_comm, mul_smul]
      exact Subalgebra.smul_mem (integralClosure ℤ K) (hdb_int j) (q : ℤ)
    let ib := NumberField.RingOfIntegers.basis K
    have hden_ib : ∀ idx, ∃ c : ℕ, 0 < c ∧
        ((c : ℤ) • (ib idx : K)) ∈ Submodule.span ℤ (Set.range b) := by
      intro idx
      let coeff : Fin (m + 1) → ℚ := fun j ↦ b.repr (ib idx : K) j
      let C : ℕ := ∏ j : Fin (m + 1), (coeff j).den
      have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ (coeff j).pos
      refine ⟨C, hC_pos, ?_⟩
      rw [Submodule.mem_span_range_iff_exists_fun]
      have hdiv : ∀ j, ∃ z : ℤ, (C : ℚ) * coeff j = z := by
        intro j
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k ↦ (coeff k).den) (Finset.mem_univ j)
        refine ⟨(q : ℤ) * (coeff j).num, ?_⟩
        dsimp only [C]
        rw [hq, Nat.cast_mul, mul_comm ((coeff j).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
        push_cast
        ring
      choose z hz using hdiv
      refine ⟨z, ?_⟩
      have hsum := b.sum_repr (ib idx : K)
      have hsmul := congr_arg ((C : ℚ) • ·) hsum
      simp only [Finset.smul_sum, smul_smul] at hsmul
      calc
        ∑ j, z j • b j = ∑ j, ((z j : ℚ) • b j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [zsmul_eq_mul, Algebra.smul_def]
          rfl
        _ = ∑ j, ((C : ℚ) * coeff j) • b j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hz j]
        _ = (C : ℚ) • (ib idx : K) := hsmul
        _ = (C : ℤ) • (ib idx : K) := by
          rw [zsmul_eq_mul, Algebra.smul_def]
          rfl
    choose cib hcib_pos hcib_mem using hden_ib
    let D₂ : ℕ := ∏ idx, cib idx
    have hD₂_pos : 0 < D₂ := Finset.prod_pos fun idx _ ↦ hcib_pos idx
    have hD₂_mem : ∀ y : NumberField.RingOfIntegers K,
        ((D₂ : ℤ) • (y : K)) ∈ Submodule.span ℤ (Set.range b) := by
      intro y
      have hy_sum := (ib.sum_repr y).symm
      have hy_coe : (y : K) = ∑ idx, (ib.repr y idx) • (ib idx : K) := by
        conv_lhs => rw [hy_sum]
        simp [map_sum]
      rw [hy_coe, Finset.smul_sum]
      refine Submodule.sum_mem _ fun idx _ ↦ ?_
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem cib (Finset.mem_univ idx)
      have hterm :
          (D₂ : ℤ) • (ib.repr y idx • (ib idx : K)) =
            (q : ℤ) • (ib.repr y idx • ((cib idx : ℤ) • (ib idx : K))) := by
        dsimp only [D₂]
        simp only [zsmul_eq_mul]
        rw [hq]
        push_cast
        ring
      rw [hterm]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hcib_mem idx))
    let N : ℕ := D₁ * D₂
    have hN_pos : 0 < N := Nat.mul_pos hD₁_pos hD₂_pos
    have hN_ne : (N : NumberField.RingOfIntegers K) ≠ 0 := by exact_mod_cast hN_pos.ne'
    have hstab : ∀ (z : NumberField.RingOfIntegers K) (j : Fin (m + 1)),
        ((1 + (N : NumberField.RingOfIntegers K) * z : NumberField.RingOfIntegers K) : K) * b j ∈
          Submodule.span ℤ (Set.range b) := by
      intro z j
      let y_int : NumberField.RingOfIntegers K := ⟨(D₁ : ℤ) • b j, hD₁_int j⟩
      have hexp :
          ((1 + (N : NumberField.RingOfIntegers K) * z : NumberField.RingOfIntegers K) : K) *
              b j =
            b j + (D₂ : ℤ) • ((z * y_int : NumberField.RingOfIntegers K) : K) := by
        have hN_eq : (N : K) = (D₁ : K) * (D₂ : K) := by simp [N]
        have hy_eq : (y_int : K) = (D₁ : K) * b j := by simp [y_int, zsmul_eq_mul]
        have hcoeN : ((1 + (N : NumberField.RingOfIntegers K) * z :
            NumberField.RingOfIntegers K) : K) = 1 + (N : K) * (z : K) := by
          push_cast
          rfl
        rw [hcoeN, hN_eq, zsmul_eq_mul]
        push_cast
        change (1 + (D₁ : K) * (D₂ : K) * (z : K)) * b j =
          b j + (D₂ : K) * ((z : K) * (y_int : K))
        rw [hy_eq]
        ring
      rw [hexp]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨j, rfl⟩) (hD₂_mem (z * y_int))
    let IN : Ideal (NumberField.RingOfIntegers K) :=
      Ideal.span {(N : NumberField.RingOfIntegers K)}
    have hIN_ne : IN ≠ ⊥ := by simp [IN, hN_ne]
    have _ : Finite (NumberField.RingOfIntegers K ⧸ IN) :=
      Ring.HasFiniteQuotients.finiteQuotient hIN_ne
    have _ : Finite (NumberField.RingOfIntegers K ⧸ IN)ˣ :=
      Finite.of_injective Units.val Units.val_injective
    let _ := Fintype.ofFinite (NumberField.RingOfIntegers K ⧸ IN)ˣ
    let M_card : ℕ := Fintype.card (NumberField.RingOfIntegers K ⧸ IN)ˣ
    have hM_pos : 0 < M_card := Fintype.card_pos
    have hu_mod : ∀ u : (NumberField.RingOfIntegers K)ˣ,
        ∃ z : NumberField.RingOfIntegers K,
          (u ^ M_card : (NumberField.RingOfIntegers K)ˣ).1 =
            1 + (N : NumberField.RingOfIntegers K) * z := by
      intro u
      let qmap : NumberField.RingOfIntegers K →+* (NumberField.RingOfIntegers K ⧸ IN) :=
        Ideal.Quotient.mk IN
      let ubar : (NumberField.RingOfIntegers K ⧸ IN)ˣ := Units.map qmap.toMonoidHom u
      have hubar : ubar ^ M_card = 1 := pow_card_eq_one
      have hq : qmap ((u ^ M_card).1 - 1) = 0 := by
        rw [map_sub, map_one]
        have hval : qmap (u ^ M_card).1 = (ubar ^ M_card).1 := by simp [ubar]
        rw [hval, hubar, Units.val_one, sub_self]
      have hmemI : (u ^ M_card).1 - 1 ∈ IN := Ideal.Quotient.eq_zero_iff_mem.mp hq
      rw [Ideal.mem_span_singleton] at hmemI
      rcases hmemI with ⟨z, hz⟩
      exact ⟨z, eq_add_of_sub_eq' hz⟩
    let w₀ := NumberField.Units.dirichletUnitTheorem.w₀ (K := K)
    let evalPlace :
        NumberField.InfinitePlace K →
          (NumberField.Units.dirichletUnitTheorem.logSpace K →ₗ[ℝ] ℝ) :=
      fun w ↦ if hw : w = w₀ then
        -(∑ u : {w' : NumberField.InfinitePlace K // w' ≠ w₀}, LinearMap.proj u)
      else
        LinearMap.proj ⟨w, hw⟩
    have heval_log : ∀ (u : (NumberField.RingOfIntegers K)ˣ) (w : NumberField.InfinitePlace K),
        evalPlace w (NumberField.Units.logEmbedding K (Additive.ofMul u)) = Real.log (w u) := by
      intro u w
      by_cases hw : w = w₀
      · subst hw
        simp only [evalPlace, ↓reduceDIte, LinearMap.neg_apply, LinearMap.sum_apply,
          LinearMap.proj_apply]
        have hsum := NumberField.Units.dirichletUnitTheorem.sum_logEmbedding_component (K := K) u
        rw [NumberField.IsTotallyReal.mult_eq] at hsum
        simp only [Nat.cast_one, neg_mul, one_mul] at hsum
        linarith
      · simp [evalPlace, hw, NumberField.Units.dirichletUnitTheorem.logEmbedding_component]
    let PairIdx := { p : NumberField.InfinitePlace K × NumberField.InfinitePlace K // p.1 ≠ p.2 }
    let kerPair : PairIdx → Submodule ℝ (NumberField.Units.dirichletUnitTheorem.logSpace K) :=
      fun p ↦ LinearMap.ker (evalPlace p.1.1 - evalPlace p.1.2)
    have hker_ne_top : ∀ p : PairIdx, kerPair p ≠ ⊤ := by
      intro ⟨⟨w₁, w₂⟩, hne⟩ htop
      have heq : evalPlace w₁ = evalPlace w₂ := sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)
      by_cases hw₁ : w₁ = w₀
      · subst hw₁
        have hw₂ : w₂ ≠ w₀ := hne.symm
        let f : NumberField.Units.dirichletUnitTheorem.logSpace K := Pi.single ⟨w₂, hw₂⟩ 1
        have hf := LinearMap.congr_fun heq f
        simp only [evalPlace, ↓reduceDIte, hw₂, LinearMap.neg_apply, LinearMap.sum_apply,
          LinearMap.proj_apply, f] at hf
        rw [Finset.sum_eq_single ⟨w₂, hw₂⟩ (fun b _ hb ↦ Pi.single_eq_of_ne hb 1) (by simp)] at hf
        simp only [Pi.single_eq_same] at hf
        linarith
      · by_cases hw₂ : w₂ = w₀
        · subst hw₂
          let f : NumberField.Units.dirichletUnitTheorem.logSpace K := Pi.single ⟨w₁, hw₁⟩ 1
          have hf := LinearMap.congr_fun heq f
          simp only [evalPlace, ↓reduceDIte, hw₁, LinearMap.neg_apply, LinearMap.sum_apply,
            LinearMap.proj_apply, f] at hf
          rw [Finset.sum_eq_single ⟨w₁, hw₁⟩ (fun b _ hb ↦ Pi.single_eq_of_ne hb 1) (by simp)] at hf
          simp only [Pi.single_eq_same] at hf
          linarith
        · let f : NumberField.Units.dirichletUnitTheorem.logSpace K := Pi.single ⟨w₁, hw₁⟩ 1
          have hf := LinearMap.congr_fun heq f
          have hne_sub : (⟨w₁, hw₁⟩ : {w // w ≠ w₀}) ≠ ⟨w₂, hw₂⟩ :=
            fun h ↦ hne (congr_arg Subtype.val h)
          simp only [evalPlace, hw₁, hw₂, ↓reduceDIte, LinearMap.proj_apply, f] at hf
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hne_sub.symm] at hf
          exact one_ne_zero hf
    let bU := NumberField.Units.basisUnitLattice K
    let pullSub : PairIdx → Submodule ℚ (Fin (NumberField.Units.rank K) → ℚ) :=
      fun p ↦
        { carrier :=
            { q | (∑ i, (q i : ℝ) •
                (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K)) ∈ kerPair p }
          zero_mem' := by simp
          add_mem' := fun {q₁ q₂} h₁ h₂ ↦ by
            change (∑ i, ((q₁ i + q₂ i : ℚ) : ℝ) •
                (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K)) ∈ kerPair p
            simp only [Rat.cast_add, add_smul, Finset.sum_add_distrib]
            exact Submodule.add_mem _ h₁ h₂
          smul_mem' := fun c {q} hq ↦ by
            change (∑ i, ((c * q i : ℚ) : ℝ) •
                (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K)) ∈ kerPair p
            have hsmul :
                (∑ i, ((c * q i : ℚ) : ℝ) •
                    (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K)) =
                  (c : ℝ) • ∑ i, (q i : ℝ) •
                    (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Rat.cast_mul, mul_smul]
            rw [hsmul]
            exact Submodule.smul_mem _ _ hq }
    have hpull_ne_top : ∀ p : PairIdx, pullSub p ≠ ⊤ := by
      intro p htop
      apply hker_ne_top p
      rw [eq_top_iff, ← NumberField.Units.dirichletUnitTheorem.unitLattice_span_eq_top (K := K),
        Submodule.span_le]
      rintro y (hy : y ∈ NumberField.Units.unitLattice K)
      let yL : NumberField.Units.unitLattice K := ⟨y, hy⟩
      have hysum : y = ∑ i, ((bU.repr yL i : ℤ) : ℝ) •
          (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K) := by
        have hcoe := congr_arg Subtype.val (bU.sum_repr yL).symm
        change y = ((∑ i, bU.repr yL i • bU i : NumberField.Units.unitLattice K) :
          NumberField.Units.dirichletUnitTheorem.logSpace K) at hcoe
        rw [hcoe, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ext w
        simp [SetLike.val_smul, zsmul_eq_mul]
      rw [hysum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      let ei : Fin (NumberField.Units.rank K) → ℚ := fun j ↦ if j = i then 1 else 0
      have hi_mem : ei ∈ pullSub p := by
        rw [htop]
        trivial
      have hi_ker :
          (∑ j, (ei j : ℝ) •
              (bU j : NumberField.Units.dirichletUnitTheorem.logSpace K)) ∈ kerPair p := hi_mem
      have hi_single :
          (∑ j, (ei j : ℝ) • (bU j : NumberField.Units.dirichletUnitTheorem.logSpace K)) =
            (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K) := by
        rw [Finset.sum_eq_single i]
        · simp [ei]
        · intro j _ hji
          simp [ei, hji]
        · simp
      rw [hi_single] at hi_ker
      exact Submodule.smul_mem _ _ hi_ker
    obtain ⟨q, hq_avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top pullSub hpull_ne_top
    let Dq : ℕ := ∏ i, (q i).den
    have hDq_pos : 0 < Dq := Finset.prod_pos fun i _ ↦ (q i).pos
    let e_int : Fin (NumberField.Units.rank K) → ℤ := fun i ↦ ((Dq : ℚ) * q i).num
    have he_int : ∀ i, (e_int i : ℚ) = (Dq : ℚ) * q i := by
      intro i
      obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun k ↦ (q k).den) (Finset.mem_univ i)
      have hrat : (Dq : ℚ) * q i = ((r : ℤ) * (q i).num : ℤ) := by
        dsimp only [Dq]
        rw [hr, Nat.cast_mul, mul_comm ((q i).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
        push_cast
        ring
      simp only [e_int, hrat, Rat.num_intCast]
    let u0 : (NumberField.RingOfIntegers K)ˣ := ∏ i, NumberField.Units.fundSystem K i ^ e_int i
    let u : (NumberField.RingOfIntegers K)ˣ := u0 ^ (2 * M_card)
    have hlog_u0 : NumberField.Units.logEmbedding K (Additive.ofMul u0) =
        (Dq : ℝ) • ∑ i, (q i : ℝ) •
          (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K) := by
      have hof : Additive.ofMul u0 =
          ∑ i, e_int i • Additive.ofMul (NumberField.Units.fundSystem K i) := by
        simp [u0, ofMul_prod, ofMul_zpow]
      rw [hof, map_sum]
      simp_rw [map_zsmul, NumberField.Units.logEmbedding_fundSystem, bU]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsm :
          e_int i • (NumberField.Units.basisUnitLattice K i :
            NumberField.Units.dirichletUnitTheorem.logSpace K) =
            ((e_int i : ℝ) • (NumberField.Units.basisUnitLattice K i :
              NumberField.Units.dirichletUnitTheorem.logSpace K)) := by
        ext w
        simp [zsmul_eq_mul]
      rw [hsm, smul_smul, ← Rat.cast_intCast, he_int i, Rat.cast_mul, Rat.cast_natCast]
    have hlog_u : ∀ w : NumberField.InfinitePlace K,
        Real.log (w u) = (2 * M_card : ℝ) * (Dq : ℝ) *
          evalPlace w
            (∑ i, (q i : ℝ) • (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K)) := by
      intro w
      rw [← heval_log u w]
      have hu_add : Additive.ofMul u = (2 * M_card : ℕ) • Additive.ofMul u0 := rfl
      rw [hu_add, map_nsmul, map_nsmul, hlog_u0, map_smul, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hu_inj_place : Function.Injective (fun w : NumberField.InfinitePlace K ↦ w u) := by
      intro w₁ w₂ hw
      by_contra hne
      have hlog_eq : Real.log (w₁ u) = Real.log (w₂ u) := congr_arg Real.log hw
      rw [hlog_u w₁, hlog_u w₂] at hlog_eq
      have heval_eq := mul_left_cancel₀ (by positivity : (2 * M_card : ℝ) * Dq ≠ 0) hlog_eq
      apply hq_avoid ⟨(w₁, w₂), hne⟩
      change (∑ i, (q i : ℝ) • (bU i : NumberField.Units.dirichletUnitTheorem.logSpace K)) ∈
        kerPair ⟨(w₁, w₂), hne⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact heval_eq
    let ε : K := (u : K)
    have hε_norm : Algebra.norm ℚ ε = 1 := by
      have hpow : ε = (((u0 ^ M_card : (NumberField.RingOfIntegers K)ˣ) : K)) ^ 2 := by
        simp [ε, u, mul_comm 2 M_card, pow_mul, NumberField.Units.coe_pow]
      have habs : |Algebra.norm ℚ (((u0 ^ M_card : (NumberField.RingOfIntegers K)ˣ) : K))| = 1 :=
        NumberField.Units.norm K (u0 ^ M_card)
      have hsq1 :
          (Algebra.norm ℚ (((u0 ^ M_card : (NumberField.RingOfIntegers K)ˣ) : K))) ^ 2 = 1 := by
        rcases abs_eq (zero_le_one' ℚ) |>.mp habs with h1 | h1 <;> rw [h1] <;> norm_num
      rw [hpow, map_pow, hsq1]
    have hε_stab : ∀ j : Fin (m + 1), ε * b j ∈ Submodule.span ℤ (Set.range b) := by
      obtain ⟨z, hz⟩ := hu_mod (u0 ^ 2)
      have hu_eq : (u : NumberField.RingOfIntegers K) =
          1 + (N : NumberField.RingOfIntegers K) * z := by
        have hpow : u = (u0 ^ 2) ^ M_card := by simp [u, pow_mul]
        rw [hpow]
        exact hz
      intro j
      change ((u : NumberField.RingOfIntegers K) : K) * b j ∈ Submodule.span ℤ (Set.range b)
      rw [hu_eq]
      exact hstab z j
    have hex_A : ∀ j : Fin (m + 1), ∃ c : Fin (m + 1) → ℤ, ε * b j = ∑ i, c i • b i := by
      intro j
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hε_stab j)
      exact ⟨c, hc.symm⟩
    choose cA hcA using hex_A
    let AZ' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := fun i j ↦ cA i j
    have hAZ_rat : AZ'.map (Int.cast : ℤ → ℚ) = (Algebra.leftMulMatrix b ε)ᵀ := by
      ext i j
      rw [Matrix.map_apply, Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul]
      have hce : ε * b i = ∑ k, ((cA i k : ℚ) • b k) := by
        rw [hcA i]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [zsmul_eq_mul, Algebra.smul_def]
        rfl
      have hrepr := congr_arg (fun x ↦ b.repr x j) hce
      rw [congr_fun (b.repr_sum_self fun k ↦ (cA i k : ℚ)) j] at hrepr
      exact hrepr.symm
    have hdetAZ' : AZ'.det = 1 := by
      have hdet1 : ((Int.castRingHom ℚ).mapMatrix AZ').det = 1 := by
        rw [show (Int.castRingHom ℚ).mapMatrix AZ' = AZ'.map (Int.cast : ℤ → ℚ) from rfl,
          hAZ_rat, Matrix.det_transpose, ← Algebra.norm_eq_matrix_det b ε, hε_norm]
      have hdetQ : (AZ'.det : ℚ) = 1 := by
        rw [← RingHom.map_det (Int.castRingHom ℚ)] at hdet1
        exact hdet1
      exact Int.cast_injective hdetQ
    let A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ := ⟨AZ', hdetAZ'⟩
    have hσ_inj : Function.Injective (fun σ : K →+* ℝ ↦ σ ε) := by
      intro σ₁ σ₂ h
      have hpos : ∀ σ : K →+* ℝ, 0 < σ ε := by
        intro σ
        have hsq : ε = (((u0 ^ M_card : (NumberField.RingOfIntegers K)ˣ) : K)) ^ 2 := by
          simp [ε, u, mul_comm 2 M_card, pow_mul, NumberField.Units.coe_pow]
        rw [hsq, map_pow]
        have hne : σ ((u0 ^ M_card : (NumberField.RingOfIntegers K)ˣ) : K) ≠ 0 :=
          (map_ne_zero σ).mpr (NumberField.Units.coe_ne_zero _)
        exact sq_pos_of_ne_zero hne
      let mkPlace : (K →+* ℝ) → NumberField.InfinitePlace K :=
        fun σ ↦ NumberField.InfinitePlace.mk (Complex.ofRealHom.comp σ)
      have hmkPlace_inj : Function.Injective mkPlace := by
        intro τ₁ τ₂ hτ
        rw [NumberField.InfinitePlace.mk_eq_iff] at hτ
        have hconj :
            NumberField.ComplexEmbedding.conjugate (Complex.ofRealHom.comp τ₁) =
              Complex.ofRealHom.comp τ₁ := by
          ext x
          simp [NumberField.ComplexEmbedding.conjugate_coe_eq]
        rw [hconj, or_self] at hτ
        ext x
        exact Complex.ofReal_injective (RingHom.congr_fun hτ x)
      have hplace_eq : mkPlace σ₁ u = mkPlace σ₂ u := by
        have ha₁ : mkPlace σ₁ u = |σ₁ ε| := by simp [mkPlace, ε]
        have ha₂ : mkPlace σ₂ u = |σ₂ ε| := by simp [mkPlace, ε]
        rw [ha₁, ha₂, abs_of_pos (hpos σ₁), abs_of_pos (hpos σ₂)]
        exact h
      exact hmkPlace_inj (hu_inj_place hplace_eq)
    have hmap_comp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
      ext q
      simp
    have hprim : IntermediateField.adjoin ℚ ({ε} : Set K) = ⊤ := by
      have hsplits : ∀ x : K, ((minpoly ℚ x).map (algebraMap ℚ ℝ)).Splits := by
        intro x
        have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
        have hC : ((minpoly ℚ x).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
        have hCR : (((minpoly ℚ x).map (algebraMap ℚ ℝ)).map Complex.ofRealHom).Splits := by
          rw [Polynomial.map_map, hmap_comp]
          exact hC
        apply hCR.of_splits_map_of_injective Complex.ofRealHom.injective
        intro z hz
        rw [Polynomial.map_map, hmap_comp] at hz
        have hroot : Polynomial.aeval z (minpoly ℚ x) = 0 := by
          have hr := Polynomial.isRoot_of_mem_roots hz
          rwa [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hr
        have hz' : z ∈ (minpoly ℚ x).rootSet ℂ :=
          (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hx_int)).mpr hroot
        rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ x] at hz'
        rcases hz' with ⟨φ, rfl⟩
        have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal φ
        exact ⟨hreal.embedding x, NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hreal x⟩
      rw [Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℝ hsplits ε]
      intro τ₁ τ₂ hτ
      have hring := hσ_inj hτ
      ext x
      exact RingHom.congr_fun hring x
    have hmin_irr : Irreducible (minpoly ℚ ε) :=
      minpoly.irreducible (Algebra.IsIntegral.isIntegral ε)
    have hchar_eq : (A.1.map (Int.cast : ℤ → ℚ)).charpoly = minpoly ℚ ε := by
      have hlmul : (A.1.map (Int.cast : ℤ → ℚ)).charpoly = (Algebra.lmul ℚ K ε).charpoly := by
        change (AZ'.map (Int.cast : ℤ → ℚ)).charpoly = (Algebra.lmul ℚ K ε).charpoly
        rw [hAZ_rat, Matrix.charpoly_transpose, Algebra.leftMulMatrix_apply,
          LinearMap.charpoly_toMatrix]
      rw [hlmul]
      have haeval : Polynomial.aeval ε (Algebra.lmul ℚ K ε).charpoly = 0 := by
        have hch := LinearMap.aeval_self_charpoly (Algebra.lmul ℚ K ε)
        have h1 := LinearMap.congr_fun hch 1
        rw [LinearMap.zero_apply] at h1
        have heval1 :
            (Polynomial.aeval (Algebra.lmul ℚ K ε) (Algebra.lmul ℚ K ε).charpoly) 1 =
              Polynomial.aeval ε (Algebra.lmul ℚ K ε).charpoly := by
          let P := (Algebra.lmul ℚ K ε).charpoly
          change (Polynomial.aeval (Algebra.lmul ℚ K ε) P) 1 = Polynomial.aeval ε P
          rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
            Polynomial.eval₂_eq_sum]
          change (P.sum fun e a ↦
              ((algebraMap ℚ (Module.End ℚ K) a) * (Algebra.lmul ℚ K ε) ^ e)) 1 =
            P.sum fun e a ↦ algebraMap ℚ K a * ε ^ e
          simp only [Polynomial.sum_def, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hpow : ∀ n : ℕ, ((Algebra.lmul ℚ K ε) ^ n) 1 = ε ^ n := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ', mul_apply_eq_comp, ih, Algebra.coe_lmul_eq_mul,
                LinearMap.mul_apply', pow_succ']
          rw [mul_apply_eq_comp, hpow k, Module.algebraMap_end_apply, Algebra.smul_def]
        rwa [heval1] at h1
      have hdvd : minpoly ℚ ε ∣ (Algebra.lmul ℚ K ε).charpoly := minpoly.dvd ℚ ε haeval
      have hdeg_le : (Algebra.lmul ℚ K ε).charpoly.natDegree ≤ (minpoly ℚ ε).natDegree := by
        rw [LinearMap.charpoly_natDegree, hfinrank,
          (Field.primitive_element_iff_minpoly_natDegree_eq ℚ ε).mp hprim, hfinrank]
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic (Algebra.IsIntegral.isIntegral ε)) (LinearMap.charpoly_monic _) hdvd
        hdeg_le
    have hsplits_min : ((minpoly ℚ ε).map (algebraMap ℚ ℝ)).Splits := by
      have hC : ((minpoly ℚ ε).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
      have hCR : (((minpoly ℚ ε).map (algebraMap ℚ ℝ)).map Complex.ofRealHom).Splits := by
        rw [Polynomial.map_map, hmap_comp]
        exact hC
      apply hCR.of_splits_map_of_injective Complex.ofRealHom.injective
      intro z hz
      rw [Polynomial.map_map, hmap_comp] at hz
      have hroot : Polynomial.aeval z (minpoly ℚ ε) = 0 := by
        have hr := Polynomial.isRoot_of_mem_roots hz
        rwa [Polynomial.IsRoot, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hr
      have hz' : z ∈ (minpoly ℚ ε).rootSet ℂ :=
        (Polynomial.mem_rootSet_of_ne
          (minpoly.ne_zero (Algebra.IsIntegral.isIntegral ε))).mpr hroot
      rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ ε] at hz'
      rcases hz' with ⟨φ, rfl⟩
      have hreal := NumberField.IsTotallyReal.complexEmbedding_isReal φ
      exact ⟨hreal.embedding ε, NumberField.ComplexEmbedding.IsReal.coe_embedding_apply hreal ε⟩
    refine ⟨A, ?_, (ε : ℝ), ?_⟩
    · rw [isHyperbolicSL_iff, hchar_eq, real_charpoly_eq_map_rat, hchar_eq]
      exact ⟨hmin_irr, hsplits_min⟩
    · ext i
      have hi := congr_arg (algebraMap K ℝ) (hcA i)
      have hmul :
          (A.1.map (Int.cast : ℤ → ℝ) *ᵥ (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ)) i =
            ∑ k, ((AZ' i k : ℤ) : ℝ) * (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) k := by
        simp [Matrix.mulVec, dotProduct, A]
      rw [hmul]
      simpa [← hb, AZ', smul_eq_mul, map_sum, map_zsmul] using hi.symm

/-- Equivalence between totally real number field bases `(1, α₁, …, αₘ)` over `ℚ` and eigenvectors
of hyperbolic operators in `SLₘ₊₁(ℤ)`. -/
theorem exists_totallyReal_basis_iff_exists_isHyperbolicSL {m : ℕ} (α : Fin m → ℝ) :
    (∃ (K : IntermediateField ℚ ℝ) (_ : NumberField K) (_ : NumberField.IsTotallyReal K)
        (b : Module.Basis (Fin (m + 1)) ℚ K),
        ∀ j, (b j : ℝ) = (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) j) ↔
      ∃ A : Matrix.SpecialLinearGroup (Fin (m + 1)) ℤ,
        IsHyperbolicSL A ∧
          ∃ μ : ℝ, (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) =
            μ • (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) := by
  constructor
  · rintro ⟨K, _, _, b, hb⟩
    exact exists_hyperbolic_matrix_of_totallyReal_basis K b hb
  · rintro ⟨A, hA, μ, hAv⟩
    let v : Fin (m + 1) → ℝ := Fin.cons (1 : ℝ) α
    have hv0 : v ≠ 0 := fun h0 ↦ by simpa [v] using congr_fun h0 0
    let AQ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := A.1.map (Int.cast : ℤ → ℚ)
    let p : Polynomial ℚ := AQ.charpoly
    have hp_irr : Irreducible p := hA.1
    have hp_deg : p.natDegree = m + 1 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hp_split : (p.map (algebraMap ℚ ℝ)).Splits :=
      (real_charpoly_eq_map_rat A.1) ▸ hA.2
    have hμ_root : Polynomial.aeval μ p = 0 := by
      have hB : (Matrix.scalar (Fin (m + 1)) μ - A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v = 0 := by
        ext i
        have hi := congr_fun hAv i
        simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply,
          Matrix.mulVec_diagonal, Pi.zero_apply]
        exact sub_eq_zero.mpr hi.symm
      have hdet : (Matrix.scalar (Fin (m + 1)) μ - A.1.map (Int.cast : ℤ → ℝ)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, hB⟩
      rw [← Matrix.eval_charpoly (A.1.map (Int.cast : ℤ → ℝ)) μ,
        real_charpoly_eq_map_rat A.1, Polynomial.eval_map, ← Polynomial.aeval_def] at hdet
      exact hdet
    obtain ⟨hNF, hTR, hdeg⟩ := isTotallyReal_adjoin_of_irreducible_splits hp_irr hp_split hμ_root
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {μ}
    have _ : FiniteDimensional ℚ K := hNF.to_finiteDimensional
    let μK : K := IntermediateField.AdjoinSimple.gen ℚ μ
    have hμK_root : Polynomial.aeval μK p = 0 := by
      apply K.val.injective
      change K.val (Polynomial.aeval μK p) = 0
      rw [← Polynomial.aeval_algHom_apply K.val μK p]
      exact hμ_root
    have hAv_gl : glLinearEquiv (slToGL A) v = μ • v :=
      (glLinearEquiv_apply (slToGL A) v).trans hAv
    have hAv_rat : (AQ.map (algebraMap ℚ ℝ)) *ᵥ v = (μK : ℝ) • v := by
      have hmap : AQ.map (algebraMap ℚ ℝ) = A.1.map (Int.cast : ℤ → ℝ) := by ext r s; simp [AQ]
      exact (congr_arg (· *ᵥ v) hmap).trans hAv
    have hv_mem : ∀ j, v j ∈ K :=
      eigenvector_mem_subfield_of_simple_root K AQ hp_irr.separable hμK_root (by simp [v]) hAv_rat
    let bvec : Fin (m + 1) → K := fun j ↦ ⟨v j, hv_mem j⟩
    have hli_R : LinearIndependent ℚ v :=
      linearIndependent_rat_of_eigenvector_isHyperbolicGL hA hv0 hAv_gl
    have hli_K : LinearIndependent ℚ bvec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hli_R c
      simpa [bvec, map_sum, map_smul] using congr_arg K.val hc
    have htop_span : Submodule.span ℚ (Set.range bvec) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hli_K, Fintype.card_fin, hdeg, hp_deg]
    let b : Module.Basis (Fin (m + 1)) ℚ K :=
      basisOfTopLeSpanOfCardEqFinrank bvec (le_of_eq htop_span.symm)
        (by rw [hdeg, hp_deg, Fintype.card_fin])
    refine ⟨K, hNF, hTR, b, fun j ↦ ?_⟩
    simp [b, bvec, v, coe_basisOfTopLeSpanOfCardEqFinrank]

/-- Eigenbasis theorem (Proposition 1, part 2) for any hyperbolic operator `A ∈ GLₘ₊₁(ℤ)` and any
eigenspace family `l` of `A`. -/
theorem eigenbasis_of_isHyperbolicGL {m : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ} (hA : IsHyperbolicGL A)
    {l : Fin (m + 1) → Submodule ℝ (Fin (m + 1) → ℝ)} (hl : IsEigenspaceFamily A l)
    {α : Fin m → ℝ} (hα : (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) ∈ l 0) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range α)
    NumberField K ∧ NumberField.IsTotallyReal K ∧ Module.finrank ℚ K = m + 1 ∧
      (∃ b : Module.Basis (Fin (m + 1)) ℚ K,
        ∀ j, (b j : ℝ) = (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) j) ∧
      ∃ σ : Fin (m + 1) ≃ (K →+* ℝ),
        σ 0 = K.val.toRingHom ∧
        ∀ i : Fin (m + 1),
          l i = Submodule.span ℝ
            {(Fin.cons (1 : ℝ)
              (fun j ↦ σ i ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩) :
                Fin (m + 1) → ℝ)} := by
  intro K
  let v₀ : Fin (m + 1) → ℝ := Fin.cons (1 : ℝ) α
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h00 : v₀ 0 = 0 := congr_fun h0 0
    simp [v₀] at h00
  have hl_span : IsSpanningLineFamily l := hl.1
  have hl_dim : ∀ i, Module.finrank ℝ (l i) = 1 :=
    (isSpanningLineFamily_iff.mp hl_span).1
  obtain ⟨μ₀, hAv₀⟩ := exists_eigenvalue_of_mem_invt_line A (hl_dim 0) (hl.2 0) hα hv₀_ne
  let AQ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := A.1.map (Int.cast : ℤ → ℚ)
  let p : Polynomial ℚ := AQ.charpoly
  have hp_irr : Irreducible p := hA.1
  have hp_deg : p.natDegree = m + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hp_split : (p.map (algebraMap ℚ ℝ)).Splits := by
    rw [← real_charpoly_eq_map_rat A.1]
    exact hA.2
  have hμ₀_root : Polynomial.aeval μ₀ p = 0 := by
    have hAv₀' : (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v₀ = μ₀ • v₀ := by
      simpa [glLinearEquiv_apply] using hAv₀
    have hB : (Matrix.scalar (Fin (m + 1)) μ₀ - A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v₀ = 0 := by
      ext i
      have hi := congr_fun hAv₀' i
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply,
        Matrix.mulVec_diagonal, Pi.zero_apply]
      rw [sub_eq_zero]
      exact hi.symm
    have hdet : (Matrix.scalar (Fin (m + 1)) μ₀ - A.1.map (Int.cast : ℤ → ℝ)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₀, hv₀_ne, hB⟩
    rw [← Matrix.eval_charpoly (A.1.map (Int.cast : ℤ → ℝ)) μ₀,
      real_charpoly_eq_map_rat A.1, Polynomial.eval_map, ← Polynomial.aeval_def] at hdet
    exact hdet
  obtain ⟨hNF0, hTR0, hdeg0⟩ := isTotallyReal_adjoin_of_irreducible_splits hp_irr hp_split hμ₀_root
  let K₀ : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {μ₀}
  have _ : FiniteDimensional ℚ K₀ := hNF0.to_finiteDimensional
  let μ₀K : K₀ := IntermediateField.AdjoinSimple.gen ℚ μ₀
  have hμ₀K_root : Polynomial.aeval μ₀K p = 0 := by
    apply K₀.val.injective
    change K₀.val (Polynomial.aeval μ₀K p) = 0
    rw [← Polynomial.aeval_algHom_apply K₀.val μ₀K p]
    exact hμ₀_root
  have hAv₀_rat : (AQ.map (algebraMap ℚ ℝ)) *ᵥ v₀ = (μ₀K : ℝ) • v₀ := by
    have hmap : AQ.map (algebraMap ℚ ℝ) = A.1.map (Int.cast : ℤ → ℝ) := by
      ext r s
      simp [AQ]
    rw [hmap]
    exact (glLinearEquiv_apply A v₀).symm.trans hAv₀
  have hv_mem0 : ∀ j, v₀ j ∈ K₀ :=
    eigenvector_mem_subfield_of_simple_root K₀ AQ hp_irr.separable hμ₀K_root (by simp [v₀])
      hAv₀_rat
  have hK_le : K ≤ K₀ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x ⟨j, rfl⟩
    exact hv_mem0 j.succ
  have hli_v₀ : LinearIndependent ℚ v₀ :=
    linearIndependent_rat_of_eigenvector_isHyperbolicGL hA hv₀_ne hAv₀
  let bK₀ : Fin (m + 1) → K₀ := fun j ↦ ⟨v₀ j, hv_mem0 j⟩
  have hK_eq_K₀ : K = K₀ := by
    apply le_antisymm hK_le
    let bK : Fin (m + 1) → K := fun j ↦
      ⟨v₀ j, Fin.cases K.one_mem (fun i ↦ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) j⟩
    have hli_bK : LinearIndependent ℚ bK := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hli_v₀ c
      have hcR := congr_arg K.val hc
      simpa [bK, map_sum, map_smul] using hcR
    have _ : FiniteDimensional ℚ K :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hK_le).toLinearMap
        (IntermediateField.inclusion hK_le).injective
    have hrank_le : Module.finrank ℚ K₀ ≤ Module.finrank ℚ K := by
      rw [hdeg0, hp_deg]
      have hc := hli_bK.cardinal_le_rank
      change (Cardinal.mk (Fin (m + 1))) ≤ Module.rank ℚ K at hc
      rw [Cardinal.mk_fintype, Fintype.card_fin, ← Module.finrank_eq_rank ℚ K] at hc
      exact_mod_cast hc
    have hrange_fin :
        Module.finrank ℚ (LinearMap.range (IntermediateField.inclusion hK_le).toLinearMap) =
          Module.finrank ℚ K :=
      LinearMap.finrank_range_of_inj (IntermediateField.inclusion hK_le).injective
    have htop_inc : LinearMap.range (IntermediateField.inclusion hK_le).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (le_antisymm (Submodule.finrank_le _) (hrange_fin.symm ▸ hrank_le))
    intro x hx
    have hx' : (⟨x, hx⟩ : K₀) ∈
        LinearMap.range (IntermediateField.inclusion hK_le).toLinearMap := by
      rw [htop_inc]
      trivial
    rcases hx' with ⟨y, hy⟩
    have hyx : (y : ℝ) = x := congr_arg K₀.val hy
    rw [← hyx]
    exact y.2
  have hNF : NumberField K := by rw [hK_eq_K₀]; exact hNF0
  have hTR : NumberField.IsTotallyReal K := by rw [hK_eq_K₀]; exact hTR0
  have hdeg : Module.finrank ℚ K = m + 1 := by rw [hK_eq_K₀, hdeg0, hp_deg]
  let bK : Fin (m + 1) → K := fun j ↦
    ⟨v₀ j, Fin.cases K.one_mem (fun i ↦ IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) j⟩
  have hli_bK : LinearIndependent ℚ bK := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hli_v₀ c
    have hcR := congr_arg K.val hc
    simpa [bK, map_sum, map_smul] using hcR
  let b : Module.Basis (Fin (m + 1)) ℚ K :=
    basisOfTopLeSpanOfCardEqFinrank bK
      (le_of_eq (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hli_bK, Fintype.card_fin, hdeg])).symm)
      (by rw [hdeg, Fintype.card_fin])
  have hb : ∀ j, (b j : ℝ) = v₀ j := fun j ↦ by
    simp [b, bK, coe_basisOfTopLeSpanOfCardEqFinrank]
  have hvec : ∀ i : Fin (m + 1),
      ∃ α_i : Fin m → ℝ, (Fin.cons (1 : ℝ) α_i : Fin (m + 1) → ℝ) ∈ l i := fun i ↦
    (existsUnique_cons_one_mem_line hA hl i).exists
  choose α_vec hα_vec using hvec
  let w : Fin (m + 1) → (Fin (m + 1) → ℝ) := fun i ↦ Fin.cons (1 : ℝ) (α_vec i)
  have hw0 : ∀ i, w i ≠ 0 := fun i h0 ↦ by
    have h00 : w i 0 = 0 := congr_fun h0 0
    simp [w] at h00
  have heig_w : ∀ i, ∃ μ_i : ℝ, glLinearEquiv A (w i) = μ_i • w i := fun i ↦
    exists_eigenvalue_of_mem_invt_line A (hl_dim i) (hl.2 i) (hα_vec i) (hw0 i)
  choose μ_vec hμ_vec using heig_w
  have hσ_of_i : ∀ i : Fin (m + 1), ∃ σ : K →+* ℝ, ∀ j, (σ (b j)) = w i j := by
    intro i
    have hμi_root : Polynomial.aeval (μ_vec i) p = 0 := by
      have hwi' : (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ w i = μ_vec i • w i := by
        simpa [glLinearEquiv_apply] using hμ_vec i
      have hB : (Matrix.scalar (Fin (m + 1)) (μ_vec i) - A.1.map (Int.cast : ℤ → ℝ)) *ᵥ w i =
          0 := by
        ext r
        have hr := congr_fun hwi' r
        simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply,
          Matrix.mulVec_diagonal, Pi.zero_apply]
        rw [sub_eq_zero]
        exact hr.symm
      have hdet : (Matrix.scalar (Fin (m + 1)) (μ_vec i) - A.1.map (Int.cast : ℤ → ℝ)).det = 0 :=
        Matrix.exists_mulVec_eq_zero_iff.mp ⟨w i, hw0 i, hB⟩
      rw [← Matrix.eval_charpoly (A.1.map (Int.cast : ℤ → ℝ)) (μ_vec i),
        real_charpoly_eq_map_rat A.1, Polynomial.eval_map, ← Polynomial.aeval_def] at hdet
      exact hdet
    have hp_monic : p.Monic := Matrix.charpoly_monic AQ
    have hmin_μ₀ : minpoly ℚ μ₀ = p :=
      (minpoly.eq_of_irreducible_of_monic hp_irr hμ₀_root hp_monic).symm
    have hμ₀_int : IsIntegral ℚ μ₀ := ⟨p, hp_monic, hμ₀_root⟩
    let pb₀ : PowerBasis ℚ K₀ := IntermediateField.adjoin.powerBasis hμ₀_int
    have hpb₀_lift : ∃ σ₀ : K₀ →ₐ[ℚ] ℝ, σ₀ μ₀K = μ_vec i := by
      have hmin_pb₀ : minpoly ℚ pb₀.gen = p := by
        have h1 : minpoly ℚ ((algebraMap K₀ ℝ) pb₀.gen) = minpoly ℚ pb₀.gen :=
          minpoly.algebraMap_eq K₀.val.injective pb₀.gen
        have h2 : (algebraMap K₀ ℝ) pb₀.gen = μ₀ := rfl
        rw [← h1, h2]
        exact hmin_μ₀
      let φ : K₀ →ₐ[ℚ] ℝ :=
        pb₀.lift (μ_vec i) (by rw [hmin_pb₀]; exact hμi_root)
      exact ⟨φ, pb₀.lift_gen _ _⟩
    rcases hpb₀_lift with ⟨σ₀, hσ₀⟩
    let σK : K →ₐ[ℚ] ℝ := σ₀.comp (IntermediateField.equivOfEq hK_eq_K₀).toAlgHom
    have hAbK₀ : ∀ r, ∑ s, (AQ r s : K₀) * bK₀ s = μ₀K * bK₀ r := by
      intro r
      apply K₀.val.injective
      have hr := congr_fun hAv₀ r
      simpa [Matrix.mulVec, dotProduct, bK₀, AQ, μ₀K] using hr
    have hAσb : (A.1.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ σ₀ (bK₀ j)) =
        (μ_vec i) • (fun j ↦ σ₀ (bK₀ j)) := by
      ext r
      have hr := congr_arg σ₀ (hAbK₀ r)
      simpa [Matrix.mulVec, dotProduct, AQ, hσ₀] using hr
    have hσ0 : σ₀ (bK₀ 0) = 1 := by
      have hb0 : bK₀ 0 = 1 := Subtype.ext (by simp [bK₀, v₀])
      rw [hb0, map_one]
    let fR : Module.End ℝ (Fin (m + 1) → ℝ) := Matrix.mulVecLin (A.1.map (Int.cast : ℤ → ℝ))
    let gR : Module.End ℝ (Fin (m + 1) → ℝ) := fR - μ_vec i • 1
    have hker_dim : Module.finrank ℝ (LinearMap.ker gR) = 1 := by
      have hle : Module.finrank ℝ (LinearMap.ker gR) ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker gR) := hgt
        have hinv : ∀ x ∈ LinearMap.ker gR, gR x ∈ LinearMap.ker gR := fun x hx ↦ by
          rw [LinearMap.mem_ker] at hx ⊢
          rw [hx, map_zero]
        have hfac := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (LinearMap.ker gR)
          gR hinv
        have hres0 : gR.restrict hinv = 0 :=
          LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext (LinearMap.mem_ker.mp hx)
        rw [hres0, LinearMap.charpoly_zero] at hfac
        have hdvd : (Polynomial.X : Polynomial ℝ) ^ 2 ∣ gR.charpoly := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
          rw [hfac, hk, pow_add, mul_assoc]
          exact dvd_mul_right _ _
        have hgchar : gR.charpoly = fR.charpoly.comp (Polynomial.X + Polynomial.C (μ_vec i)) :=
          LinearMap.charpoly_sub_smul fR (μ_vec i)
        have hfchar : fR.charpoly = p.map (algebraMap ℚ ℝ) := by
          rw [Matrix.charpoly_mulVecLin, real_charpoly_eq_map_rat]
        have hsepR : fR.charpoly.Separable := by
          rw [hfchar]
          exact hp_irr.separable.map
        have hdvd' : (Polynomial.X - Polynomial.C (μ_vec i)) ^ 2 ∣ fR.charpoly := by
          rcases hdvd with ⟨q, hq⟩
          refine ⟨q.comp (Polynomial.X - Polynomial.C (μ_vec i)), ?_⟩
          have hcomp :=
            congr_arg (fun P : Polynomial ℝ ↦ P.comp (Polynomial.X - Polynomial.C (μ_vec i)))
              (hgchar.symm.trans hq)
          simpa [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
            Polynomial.comp_assoc] using hcomp
        have hnd := Polynomial.Separable.squarefree hsepR (Polynomial.X - Polynomial.C (μ_vec i))
          (by simpa [sq] using hdvd')
        exact (Polynomial.not_isUnit_X_sub_C (μ_vec i)) hnd
      have hnt : Nontrivial (LinearMap.ker gR) :=
        ⟨⟨⟨w i, by
          rw [LinearMap.mem_ker]
          ext r
          simpa [gR, fR, sub_eq_zero] using congr_fun (hμ_vec i) r⟩,
          0, fun h ↦ hw0 i (congr_arg Subtype.val h)⟩⟩
      have hpos : 0 < Module.finrank ℝ (LinearMap.ker gR) := Module.finrank_pos
      omega
    have hw_ker : w i ∈ LinearMap.ker gR := by
      rw [LinearMap.mem_ker]
      ext r
      simpa [gR, fR, sub_eq_zero] using congr_fun (hμ_vec i) r
    have hσb_ker : (fun j ↦ σ₀ (bK₀ j)) ∈ LinearMap.ker gR := by
      rw [LinearMap.mem_ker]
      ext r
      simpa [gR, fR, sub_eq_zero] using congr_fun hAσb r
    have hspan := span_singleton_eq_of_finrank_eq_one hker_dim hw_ker (hw0 i)
    have hσb_span : (fun j ↦ σ₀ (bK₀ j)) ∈ Submodule.span ℝ {w i} := by
      rw [hspan]
      exact hσb_ker
    rw [Submodule.mem_span_singleton] at hσb_span
    rcases hσb_span with ⟨c, hc⟩
    have hc1 : c = 1 := by
      have hc0 := congr_fun hc 0
      simpa [w, hσ0] using hc0
    subst hc1
    refine ⟨σK.toRingHom, fun j ↦ ?_⟩
    have hj := (congr_fun hc j).symm
    have hbj : IntermediateField.equivOfEq hK_eq_K₀ (b j) = bK₀ j := by
      apply K₀.val.injective
      simpa [bK₀] using hb j
    simpa [σK, hbj] using hj
  choose σ_fun hσ_fun using hσ_of_i
  have hσ_inj : Function.Injective σ_fun := by
    intro i₁ i₂ h
    apply hl_span.injective
    have hw_eq : (Fin.cons (1 : ℝ) (α_vec i₁) : Fin (m + 1) → ℝ) =
        Fin.cons (1 : ℝ) (α_vec i₂) := by
      ext j
      change w i₁ j = w i₂ j
      rw [← hσ_fun i₁ j, ← hσ_fun i₂ j, h]
    have hspan₁ := span_singleton_eq_of_finrank_eq_one (hl_dim i₁) (hα_vec i₁) (hw0 i₁)
    have hspan₂ := span_singleton_eq_of_finrank_eq_one (hl_dim i₂) (hα_vec i₂) (hw0 i₂)
    rw [← hspan₁, ← hspan₂, hw_eq]
  have hw_0 : w 0 = v₀ := by
    have hα0 : α_vec 0 = α := (existsUnique_cons_one_mem_line hA hl 0).unique (hα_vec 0) hα
    simp [w, v₀, hα0]
  have hσ0_eq : σ_fun 0 = K.val.toRingHom := by
    have hrat : (σ_fun 0).toRatAlgHom = K.val := by
      apply AlgHom.toLinearMap_injective
      apply b.ext
      intro j
      change σ_fun 0 (b j) = (b j : ℝ)
      rw [hσ_fun 0 j, hw_0, hb j]
    ext x
    exact AlgHom.congr_fun hrat x
  let _ := hNF
  let _ := hTR
  have hcard : Fintype.card (Fin (m + 1)) = Fintype.card (K →+* ℝ) := by
    rw [Fintype.card_fin, card_real_ringHom_of_isTotallyReal, hdeg]
  have hbij : Function.Bijective σ_fun :=
    (Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, hcard⟩
  refine ⟨hNF, hTR, hdeg, ⟨b, hb⟩, Equiv.ofBijective σ_fun hbij, hσ0_eq, fun i ↦ ?_⟩
  rw [← span_singleton_eq_of_finrank_eq_one (hl_dim i) (hα_vec i) (hw0 i)]
  congr 1
  rw [Set.singleton_eq_singleton_iff]
  ext k
  refine Fin.cases (by simp) (fun j ↦ ?_) k
  have hbj : b j.succ = ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩ :=
    Subtype.ext (by simpa [v₀] using hb j.succ)
  have hσj' := hσ_fun i j.succ
  rw [hbj] at hσj'
  simpa [w] using hσj'.symm

end Papers.arxiv_2205_15384
