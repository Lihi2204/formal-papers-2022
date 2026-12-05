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

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Papers.arxiv_2205_15384.LowDimensions

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Symmetries, Projective Equivalence, Integer Lattice Bases, and Eigenbases

This module formalizes Dirichlet, palindromic, proper, improper, and cyclic symmetries of algebraic
continued fractions, projective `GLₙ(ℤ)`-equivalence `v₁ ~ v₂`, standard `ℤⁿ` lattice bases inside
`ℝⁿ`, and the standalone eigenbasis construction of Proposition 1 from Sections 1 and 2 of I. A.
Tlyustangelov,
*Proper symmetries of 3-dimensional continued fractions* (`arXiv:2205.15384v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2205_15384.IsDirichletSymmetry`: symmetry `G ∈ Sym_ℤ(CF(l))` with `σ_G = 1`
  (Definition 3).
* `Papers.arxiv_2205_15384.IsPalindromicSymmetry` and
  `Papers.arxiv_2205_15384.IsPalindromicCF`: symmetry `G ∈ Sym_ℤ(CF(l))` with `σ_G ≠ 1`, and
  palindromic continued fractions (Definition 4).
* `Papers.arxiv_2205_15384.IsProperSymmetry` and `Papers.arxiv_2205_15384.IsImproperSymmetry`:
  proper and improper palindromic symmetries (Definition 5).
* `Papers.arxiv_2205_15384.IsCyclicSymmetry` and
  `Papers.arxiv_2205_15384.IsProperCyclicSymmetry`: cyclic and proper cyclic symmetries
  permuting all `n` directions in a single cycle (Section 2).
* `Papers.arxiv_2205_15384.VecEquiv`: `GLₙ(ℤ)`-projective equivalence `v₁ ~ v₂` (Section 1).
* `Papers.arxiv_2205_15384.intLattice` and `Papers.arxiv_2205_15384.IsZLatticeBasis`: the
  integer lattice `ℤⁿ ⊆ ℝⁿ` and its `ℤ`-bases (Section 4).
* `Papers.arxiv_2205_15384.exists_eigenspaceFamily_of_isHyperbolicGL` and
  `Papers.arxiv_2205_15384.exists_eigenbasis_of_isHyperbolicGL`: standalone construction of the
  eigenspace line family and Galois-conjugate eigenbasis for any hyperbolic operator (Section 1,
  Proposition 1, ).

## Source correspondence

* Section 1, Proposition 1, Definitions 3–5, and `v₁ ~ v₂`:
  `exists_eigenbasis_of_isHyperbolicGL`, `IsDirichletSymmetry`, `IsPalindromicSymmetry`,
  `IsPalindromicCF`, `IsProperSymmetry`, `IsImproperSymmetry`, `VecEquiv`.
* Section 2, cyclic symmetries (lines 303–307): `IsCyclicSymmetry`, `IsProperCyclicSymmetry`.
* Section 4, bases of `ℤ⁴` (lines 578–598): `intLattice`, `IsZLatticeBasis`,
  `isZLatticeBasis_iff_exists_gl`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### Dirichlet, palindromic, proper, improper, and cyclic symmetries -/

/-- A symmetry `G ∈ symGroup l` is a Dirichlet symmetry if its induced line permutation
`permOfSym hl G` is the identity (Definition 3). -/
def IsDirichletSymmetry {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  ∃ hG : G ∈ symGroup l, permOfSym hl ⟨G, hG⟩ = 1

/-- Unfolding lemma for `IsDirichletSymmetry`. -/
theorem isDirichletSymmetry_def {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsDirichletSymmetry hl G = (∃ hG : G ∈ symGroup l, permOfSym hl ⟨G, hG⟩ = 1) :=
  rfl

/-- Characterization of `IsDirichletSymmetry`. -/
@[simp, grind =]
theorem isDirichletSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsDirichletSymmetry hl G ↔
      G ∈ symGroup l ∧ ∀ i, Submodule.map (glLinearEquiv G).toLinearMap (l i) = l i := by
  constructor
  · rintro ⟨hG, h1⟩
    refine ⟨hG, fun i ↦ ?_⟩
    simpa [h1] using map_eq_apply_permOfSym hl ⟨G, hG⟩ i
  · rintro ⟨hG, hi⟩
    exact ⟨hG, permOfSym_eq_of_forall_map_eq hl ⟨G, hG⟩ hi⟩

/-- A symmetry `G ∈ symGroup l` is a palindromic symmetry if it is not a Dirichlet symmetry,
equivalently `permOfSym hl ⟨G, hG⟩ ≠ 1` (Definition 4). -/
def IsPalindromicSymmetry {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  G ∈ symGroup l ∧ ¬ IsDirichletSymmetry hl G

/-- Unfolding lemma for `IsPalindromicSymmetry`. -/
theorem isPalindromicSymmetry_def {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsPalindromicSymmetry hl G = (G ∈ symGroup l ∧ ¬ IsDirichletSymmetry hl G) :=
  rfl

/-- Characterization of `IsPalindromicSymmetry`. -/
@[simp, grind =]
theorem isPalindromicSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsPalindromicSymmetry hl G ↔ ∃ hG : G ∈ symGroup l, permOfSym hl ⟨G, hG⟩ ≠ 1 := by
  constructor
  · rintro ⟨hG, hnot⟩
    exact ⟨hG, fun h1 ↦ hnot ⟨hG, h1⟩⟩
  · rintro ⟨hG, hne⟩
    refine ⟨hG, fun ⟨_, h1⟩ ↦ hne h1⟩

/-- A continued fraction `CF(l)` is palindromic if it admits at least one palindromic symmetry
(Definition 4). -/
def IsPalindromicCF {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l) : Prop :=
  ∃ G : Matrix.GeneralLinearGroup (Fin n) ℤ, IsPalindromicSymmetry hl G

/-- Unfolding lemma for `IsPalindromicCF`. -/
theorem isPalindromicCF_def {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) :
    IsPalindromicCF hl =
      (∃ G : Matrix.GeneralLinearGroup (Fin n) ℤ, IsPalindromicSymmetry hl G) :=
  rfl

/-- Characterization of `IsPalindromicCF`. -/
@[simp, grind =]
theorem isPalindromicCF_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) :
    IsPalindromicCF hl ↔ ∃ G : Matrix.GeneralLinearGroup (Fin n) ℤ, IsPalindromicSymmetry hl G :=
  Iff.rfl

/-- A palindromic symmetry `G ∈ symGroup l` is proper if it fixes at least one point on some Klein
sail `kleinSail C` (`C ∈ simplicialCones l`) of `continuedFraction l` (Definition 5). -/
def IsProperSymmetry {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  IsPalindromicSymmetry hl G ∧
    ∃ C ∈ simplicialCones l, ∃ x ∈ kleinSail C, glLinearEquiv G x = x

/-- Unfolding lemma for `IsProperSymmetry`. -/
theorem isProperSymmetry_def {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperSymmetry hl G =
      (IsPalindromicSymmetry hl G ∧
        ∃ C ∈ simplicialCones l, ∃ x ∈ kleinSail C, glLinearEquiv G x = x) :=
  rfl

/-- Characterization of `IsProperSymmetry`. -/
@[simp, grind =]
theorem isProperSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperSymmetry hl G ↔
      IsPalindromicSymmetry hl G ∧
        ∃ x ∈ continuedFraction l, glLinearEquiv G x = x := by
  refine and_congr Iff.rfl ?_
  simp only [mem_continuedFraction_iff]
  constructor
  · rintro ⟨C, hC, x, hx, hfix⟩
    exact ⟨x, ⟨C, hC, hx⟩, hfix⟩
  · rintro ⟨x, ⟨C, hC, hx⟩, hfix⟩
    exact ⟨C, hC, x, hx, hfix⟩

/-- A palindromic symmetry `G ∈ symGroup l` is improper if it is not proper, i.e., it has no fixed
point on any Klein sail of `continuedFraction l` (Definition 5). -/
def IsImproperSymmetry {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  IsPalindromicSymmetry hl G ∧ ¬ IsProperSymmetry hl G

/-- Unfolding lemma for `IsImproperSymmetry`. -/
theorem isImproperSymmetry_def {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsImproperSymmetry hl G = (IsPalindromicSymmetry hl G ∧ ¬ IsProperSymmetry hl G) :=
  rfl

/-- Characterization of `IsImproperSymmetry`. -/
@[simp, grind =]
theorem isImproperSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsImproperSymmetry hl G ↔
      IsPalindromicSymmetry hl G ∧ ∀ x ∈ continuedFraction l, glLinearEquiv G x ≠ x := by
  rw [isImproperSymmetry_def, isProperSymmetry_iff]
  constructor
  · rintro ⟨hpal, hnp⟩
    exact ⟨hpal, fun x hx hfix ↦ hnp ⟨hpal, x, hx, hfix⟩⟩
  · rintro ⟨hpal, hall⟩
    exact ⟨hpal, fun ⟨_, x, hx, hfix⟩ ↦ hall x hx hfix⟩

/-- A symmetry `G ∈ symGroup l` is cyclic if its induced permutation `permOfSym hl ⟨G, hG⟩` is a
single full cycle moving all `n` eigenlines `l₀, …, lₙ₋₁` (Section 2). -/
def IsCyclicSymmetry {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  ∃ hG : G ∈ symGroup l,
    (permOfSym hl ⟨G, hG⟩).IsCycle ∧ (permOfSym hl ⟨G, hG⟩).support = Finset.univ

/-- Unfolding lemma for `IsCyclicSymmetry`. -/
theorem isCyclicSymmetry_def {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsCyclicSymmetry hl G =
      (∃ hG : G ∈ symGroup l,
        (permOfSym hl ⟨G, hG⟩).IsCycle ∧ (permOfSym hl ⟨G, hG⟩).support = Finset.univ) :=
  rfl

/-- Characterization of `IsCyclicSymmetry`. -/
@[simp, grind =]
theorem isCyclicSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsCyclicSymmetry hl G ↔
      ∃ hG : G ∈ symGroup l,
        (permOfSym hl ⟨G, hG⟩).IsCycle ∧ (permOfSym hl ⟨G, hG⟩).support = Finset.univ :=
  Iff.rfl

/-- A symmetry `G ∈ symGroup l` is a proper cyclic symmetry if it is both a proper symmetry and a
cyclic symmetry (Section 2). -/
def IsProperCyclicSymmetry {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) : Prop :=
  IsProperSymmetry hl G ∧ IsCyclicSymmetry hl G

/-- Unfolding lemma for `IsProperCyclicSymmetry`. -/
theorem isProperCyclicSymmetry_def {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperCyclicSymmetry hl G = (IsProperSymmetry hl G ∧ IsCyclicSymmetry hl G) :=
  rfl

/-- Characterization of `IsProperCyclicSymmetry`. -/
@[simp, grind =]
theorem isProperCyclicSymmetry_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsAlgebraicCF l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperCyclicSymmetry hl G ↔ IsProperSymmetry hl G ∧ IsCyclicSymmetry hl G :=
  Iff.rfl

/-- Existence of a fixed point on `continuedFraction l` is invariant under conjugation by
`X ∈ GLₙ(ℤ)` (changing coordinates via `mapLineFamily X l`). -/
theorem isProperSymmetry_mapLineFamily_iff {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsAlgebraicCF l)
    (X G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsProperSymmetry ((isAlgebraicCF_mapLineFamily_iff X l).mpr hl) (X * G * X⁻¹) ↔
      IsProperSymmetry hl G := by
  have hlX := (isAlgebraicCF_mapLineFamily_iff X l).mpr hl
  have hlin : (glLinearEquiv (X * G * X⁻¹)).toLinearMap.comp (glLinearEquiv X).toLinearMap =
      (glLinearEquiv X).toLinearMap.comp (glLinearEquiv G).toLinearMap :=
    LinearMap.ext fun x ↦ by
      change glLinearEquiv (X * G * X⁻¹) (glLinearEquiv X x) = glLinearEquiv X (glLinearEquiv G x)
      rw [← glLinearEquiv_mul_apply, ← glLinearEquiv_mul_apply]
      simp [mul_assoc]
  have hsym : X * G * X⁻¹ ∈ symGroup (mapLineFamily X l) ↔ G ∈ symGroup l := by
    simp only [mem_symGroup_iff, image_glLinearEquiv_continuedFraction]
    have hcomp : mapLineFamily (X * G * X⁻¹) (mapLineFamily X l) =
        mapLineFamily X (mapLineFamily G l) := by
      simp [← mapLineFamily_mul, mul_assoc]
    rw [hcomp]
    constructor
    · intro h
      have himg : glLinearEquiv X '' continuedFraction (mapLineFamily G l) =
          glLinearEquiv X '' continuedFraction l := by
        rwa [image_glLinearEquiv_continuedFraction, image_glLinearEquiv_continuedFraction]
      exact (glLinearEquiv X).injective.image_injective himg
    · intro h
      rw [← image_glLinearEquiv_continuedFraction, h, image_glLinearEquiv_continuedFraction]
  have hdir : IsDirichletSymmetry hlX (X * G * X⁻¹) ↔ IsDirichletSymmetry hl G := by
    rw [isDirichletSymmetry_iff, isDirichletSymmetry_iff, hsym]
    constructor
    · rintro ⟨hG, hfix⟩
      refine ⟨hG, fun i ↦ ?_⟩
      have hi := hfix i
      rw [mapLineFamily_apply, ← Submodule.map_comp, hlin, Submodule.map_comp] at hi
      exact Submodule.map_injective_of_injective (glLinearEquiv X).injective hi
    · rintro ⟨hG, hfix⟩
      refine ⟨hG, fun i ↦ ?_⟩
      rw [mapLineFamily_apply, ← Submodule.map_comp, hlin, Submodule.map_comp, hfix i]
  rw [isProperSymmetry_iff, isProperSymmetry_iff, isPalindromicSymmetry_def,
    isPalindromicSymmetry_def, hsym, hdir]
  refine and_congr Iff.rfl ?_
  rw [← image_glLinearEquiv_continuedFraction]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨x, hx, (glLinearEquiv X).injective ?_⟩
    have hact : glLinearEquiv (X * G * X⁻¹) (glLinearEquiv X x) =
        glLinearEquiv X (glLinearEquiv G x) := by
      rw [← glLinearEquiv_mul_apply, ← glLinearEquiv_mul_apply]
      simp [mul_assoc]
    exact hact.symm.trans hy
  · rintro ⟨x, hx, hx_fix⟩
    refine ⟨glLinearEquiv X x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← glLinearEquiv_mul_apply, mul_assoc (X * G), inv_mul_cancel, mul_one,
      glLinearEquiv_mul_apply, hx_fix]

/-! ### Projective `GLₙ(ℤ)`-equivalence of vectors -/

/-- Projective `GLₙ(ℤ)`-equivalence `v₁ ~ v₂` between vectors in `ℝⁿ`: there exist
`X ∈ GLₙ(ℤ)` and `μ : ℝ` with `μ ≠ 0` such that `X v₁ = μ • v₂` (Section 1). -/
def VecEquiv {n : ℕ} (v₁ v₂ : Fin n → ℝ) : Prop :=
  ∃ (X : Matrix.GeneralLinearGroup (Fin n) ℤ) (μ : ℝ),
    μ ≠ 0 ∧ glLinearEquiv X v₁ = μ • v₂

/-- Unfolding lemma for `VecEquiv`. -/
theorem vecEquiv_def {n : ℕ} (v₁ v₂ : Fin n → ℝ) :
    VecEquiv v₁ v₂ =
      (∃ (X : Matrix.GeneralLinearGroup (Fin n) ℤ) (μ : ℝ),
        μ ≠ 0 ∧ glLinearEquiv X v₁ = μ • v₂) :=
  rfl

/-- Characterization of `VecEquiv`. -/
@[simp, grind =]
theorem vecEquiv_iff {n : ℕ} {v₁ v₂ : Fin n → ℝ} :
    VecEquiv v₁ v₂ ↔
      ∃ (X : Matrix.GeneralLinearGroup (Fin n) ℤ) (μ : ℝ),
        μ ≠ 0 ∧ glLinearEquiv X v₁ = μ • v₂ :=
  Iff.rfl

/-- `VecEquiv` is reflexive. -/
theorem vecEquiv_refl {n : ℕ} (v : Fin n → ℝ) : VecEquiv v v :=
  ⟨1, 1, one_ne_zero, by simp⟩

/-- `VecEquiv` is symmetric. -/
theorem vecEquiv_symm {n : ℕ} {v₁ v₂ : Fin n → ℝ} (h : VecEquiv v₁ v₂) : VecEquiv v₂ v₁ := by
  rcases h with ⟨X, μ, hμ, hX⟩
  refine ⟨X⁻¹, μ⁻¹, inv_ne_zero hμ, ?_⟩
  have h1 := congr_arg (glLinearEquiv X⁻¹) hX
  rw [← glLinearEquiv_mul_apply, inv_mul_cancel, glLinearEquiv_one, map_smul] at h1
  change v₁ = μ • glLinearEquiv X⁻¹ v₂ at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hμ, one_smul]

/-- `VecEquiv` is transitive. -/
theorem vecEquiv_trans {n : ℕ} {v₁ v₂ v₃ : Fin n → ℝ}
    (h₁₂ : VecEquiv v₁ v₂) (h₂₃ : VecEquiv v₂ v₃) : VecEquiv v₁ v₃ := by
  rcases h₁₂ with ⟨X₁, μ₁, hμ₁, h1⟩
  rcases h₂₃ with ⟨X₂, μ₂, hμ₂, h2⟩
  refine ⟨X₂ * X₁, μ₂ * μ₁, mul_ne_zero hμ₂ hμ₁, ?_⟩
  rw [glLinearEquiv_mul_apply, h1, map_smul, h2, smul_smul, mul_comm μ₁ μ₂]

/-- `VecEquiv` is an equivalence relation on `Fin n → ℝ`. -/
theorem vecEquiv_equivalence (n : ℕ) : Equivalence (@VecEquiv n) :=
  ⟨vecEquiv_refl, fun h ↦ vecEquiv_symm h, fun h₁ h₂ ↦ vecEquiv_trans h₁ h₂⟩

/-! ### Standard integer lattice `ℤⁿ ⊆ ℝⁿ` and its `ℤ`-bases -/

/-- `ℤ`-linear embedding `(Fin n → ℤ) →ₗ[ℤ] (Fin n → ℝ)` induced by `intCastVec`. -/
def intCastLinearMap (n : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℝ) where
  toFun := intCastVec
  map_add' := intCastVec_add
  map_smul' c z := by ext i; simp

/-- Evaluation of `intCastLinearMap`. -/
@[simp, grind =]
theorem intCastLinearMap_apply {n : ℕ} (z : Fin n → ℤ) :
    intCastLinearMap n z = intCastVec z :=
  rfl

/-- The standard integer lattice `ℤⁿ` inside `ℝⁿ`, realized as a `ℤ`-submodule of `Fin n → ℝ`. -/
def intLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) :=
  LinearMap.range (intCastLinearMap n)

/-- Membership in `intLattice n` means being the real cast of an integer vector `z : Fin n → ℤ`. -/
@[simp, grind =]
theorem mem_intLattice_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ intLattice n ↔ ∃ z : Fin n → ℤ, intCastVec z = x :=
  Iff.rfl

/-- Canonical `ℤ`-linear equivalence `(Fin n → ℤ) ≃ₗ[ℤ] intLattice n`. -/
def intLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ₗ[ℤ] intLattice n :=
  LinearEquiv.ofInjective (intCastLinearMap n) intCastVec_injective

/-- Coercion to `Fin n → ℝ` of `intLatticeEquiv n z`. -/
@[simp, grind =]
theorem coe_intLatticeEquiv_apply {n : ℕ} (z : Fin n → ℤ) :
    (intLatticeEquiv n z : Fin n → ℝ) = intCastVec z :=
  rfl

/-- A family of `n` vectors `v : Fin n → (Fin n → ℝ)` forms a basis of the integer lattice `ℤⁿ`
if it is the underlying vector family of a `ℤ`-basis of `intLattice n`. -/
def IsZLatticeBasis {n : ℕ} (v : Fin n → (Fin n → ℝ)) : Prop :=
  ∃ b : Module.Basis (Fin n) ℤ (intLattice n), ∀ j : Fin n, (b j : Fin n → ℝ) = v j

/-- Unfolding lemma for `IsZLatticeBasis`. -/
theorem isZLatticeBasis_def {n : ℕ} (v : Fin n → (Fin n → ℝ)) :
    IsZLatticeBasis v =
      (∃ b : Module.Basis (Fin n) ℤ (intLattice n), ∀ j : Fin n, (b j : Fin n → ℝ) = v j) :=
  rfl

/-- A family `v : Fin n → (Fin n → ℝ)` is a `ℤ`-basis of `ℤⁿ ⊆ ℝⁿ` if and only if its columns
are the real casts of the columns of some matrix `M ∈ GLₙ(ℤ)`. -/
theorem isZLatticeBasis_iff_exists_gl {n : ℕ} {v : Fin n → (Fin n → ℝ)} :
    IsZLatticeBasis v ↔
      ∃ M : Matrix.GeneralLinearGroup (Fin n) ℤ,
        ∀ j : Fin n, v j = intCastVec (fun i ↦ M.1 i j) := by
  constructor
  · rintro ⟨b, hb⟩
    let bZ : Module.Basis (Fin n) ℤ (Fin n → ℤ) := b.map (intLatticeEquiv n).symm
    have hbZ : ∀ j : Fin n, intCastVec (bZ j) = v j := fun j ↦ by
      have h1 : intLatticeEquiv n (bZ j) = b j := by simp [bZ]
      rw [← coe_intLatticeEquiv_apply, h1, hb j]
    let M_mat : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ bZ j i
    let M_inv : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun j k ↦ bZ.repr (Pi.single k 1) j
    have hmul1 : M_mat * M_inv = 1 := by
      ext i k
      rw [Matrix.mul_apply]
      have hrepr := congr_fun (bZ.sum_repr (Pi.single k (1 : ℤ))) i
      rw [Finset.sum_apply] at hrepr
      calc ∑ j : Fin n, M_mat i j * M_inv j k
          = ∑ j : Fin n, (bZ.repr (Pi.single k 1) j • bZ j) i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [M_mat, M_inv, mul_comm]
        _ = (Pi.single k (1 : ℤ) : Fin n → ℤ) i := hrepr
        _ = (1 : Matrix (Fin n) (Fin n) ℤ) i k := by
            by_cases hik : i = k <;> simp [Matrix.one_apply, hik]
    have hmul2 : M_inv * M_mat = 1 := by
      ext j m
      rw [Matrix.mul_apply]
      have hvec : bZ m = ∑ k : Fin n, bZ m k • (Pi.single k 1 : Fin n → ℤ) := by
        ext r
        simp [Finset.sum_apply, Pi.single_apply]
      have hrepr := congr_arg (fun w ↦ bZ.repr w j) hvec
      rw [bZ.repr_self, map_sum] at hrepr
      calc ∑ k : Fin n, M_inv j k * M_mat k m
          = ∑ k : Fin n, (bZ.repr (bZ m k • Pi.single k 1)) j := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            simp [M_mat, M_inv, mul_comm]
        _ = (Finsupp.single m (1 : ℤ)) j := by
            simpa [Finsupp.sum_fintype] using hrepr.symm
        _ = (1 : Matrix (Fin n) (Fin n) ℤ) j m := by
            by_cases hjm : j = m <;> simp [Matrix.one_apply, hjm]
    refine ⟨⟨M_mat, M_inv, hmul1, hmul2⟩, fun j ↦ ?_⟩
    rw [← hbZ j]
    rfl
  · rintro ⟨M, hM⟩
    let eZ : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun x ↦ M.1 *ᵥ x
        map_add' := fun x y ↦ Matrix.mulVec_add M.1 x y
        map_smul' := fun c x ↦ Matrix.mulVec_smul M.1 c x
        invFun := fun y ↦ (M⁻¹).1 *ᵥ y
        left_inv := fun x ↦ by
          change (M⁻¹).1 *ᵥ (M.1 *ᵥ x) = x
          rw [Matrix.mulVec_mulVec]
          have h : (M⁻¹).1 * M.1 = 1 := by change (M⁻¹ * M).1 = 1; simp
          rw [h, Matrix.one_mulVec]
        right_inv := fun y ↦ by
          change M.1 *ᵥ ((M⁻¹).1 *ᵥ y) = y
          rw [Matrix.mulVec_mulVec]
          have h : M.1 * (M⁻¹).1 = 1 := by change (M * M⁻¹).1 = 1; simp
          rw [h, Matrix.one_mulVec] }
    let b : Module.Basis (Fin n) ℤ (intLattice n) :=
      (Pi.basisFun ℤ (Fin n)).map (eZ.trans (intLatticeEquiv n))
    refine ⟨b, fun j ↦ ?_⟩
    rw [hM j]
    have hcol : M.1 *ᵥ (Pi.basisFun ℤ (Fin n) j) = fun i ↦ M.1 i j := by
      ext i
      rw [Pi.basisFun_apply, Matrix.mulVec_single_one, Matrix.col_apply]
    simpa [b, eZ] using congr_arg intCastVec hcol

/-! ### Standalone eigenbasis construction for hyperbolic operators (Proposition 1) -/

/-- Every hyperbolic operator `A ∈ GLₘ₊₁(ℤ)` with normalized eigenvector `(1, α₁, …, αₘ)` admits an
eigenspace line family `l` (hence an algebraic continued fraction `IsAlgebraicCF l`) with
`l 0 = ℝ ∙ (1, α₁, …, αₘ)`. -/
theorem exists_eigenspaceFamily_of_isHyperbolicGL {m : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ} (hA : IsHyperbolicGL A)
    {α : Fin m → ℝ} {μ₀ : ℝ}
    (hAv₀ : glLinearEquiv A (Fin.cons (1 : ℝ) α) = μ₀ • (Fin.cons (1 : ℝ) α)) :
    ∃ l : Fin (m + 1) → Submodule ℝ (Fin (m + 1) → ℝ),
      IsEigenspaceFamily A l ∧ IsAlgebraicCF l ∧
        l 0 = Submodule.span ℝ {(Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ)} := by
  obtain ⟨hp_irr, hA_splits⟩ := isHyperbolicGL_iff.mp hA
  let v₀ : Fin (m + 1) → ℝ := Fin.cons (1 : ℝ) α
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simpa [v₀] using congr_fun h0 0
  let AQ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := A.1.map (Int.cast : ℤ → ℚ)
  let AR : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.1.map (Int.cast : ℤ → ℝ)
  let p : Polynomial ℚ := AQ.charpoly
  have hp_deg : p.natDegree = m + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hpR_eq : AR.charpoly = p.map (algebraMap ℚ ℝ) := real_charpoly_eq_map_rat A.1
  have hpR_splits : (p.map (algebraMap ℚ ℝ)).Splits := hpR_eq ▸ hA_splits
  have hpR_sep : (p.map (algebraMap ℚ ℝ)).Separable := hp_irr.separable.map
  have hpR_nodup : (p.map (algebraMap ℚ ℝ)).roots.Nodup := Polynomial.nodup_roots hpR_sep
  have hpR_card : (p.map (algebraMap ℚ ℝ)).roots.toFinset.card = m + 1 := by
    rw [Multiset.toFinset_card_of_nodup hpR_nodup, hpR_splits.natDegree_eq_card_roots.symm,
      Polynomial.natDegree_map, hp_deg]
  have hμ₀_mem : μ₀ ∈ (p.map (algebraMap ℚ ℝ)).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp_irr.ne_zero),
      Polynomial.IsRoot.def, ← hpR_eq, Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v₀, hv₀_ne, ?_⟩
    ext i
    have hi := congr_fun ((glLinearEquiv_apply A v₀).symm.trans hAv₀) i
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply]
    exact sub_eq_zero.mpr hi.symm
  let S := (p.map (algebraMap ℚ ℝ)).roots.toFinset
  have hcardS : Fintype.card S = Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_coe, hpR_card, Fintype.card_fin]
  let e0 : Fin (m + 1) ≃ S := (Fintype.equivOfCardEq hcardS).symm
  let idx₀ : Fin (m + 1) := e0.symm ⟨μ₀, hμ₀_mem⟩
  let e : Fin (m + 1) ≃ S := (Equiv.swap 0 idx₀).trans e0
  have he0 : (e 0 : ℝ) = μ₀ := by
    simp [e, idx₀]
  let fR : Module.End ℝ (Fin (m + 1) → ℝ) := (glLinearEquiv A).toLinearMap
  let l : Fin (m + 1) → Submodule ℝ (Fin (m + 1) → ℝ) := fun i ↦ fR.eigenspace (e i : ℝ)
  have hl_nonempty : ∀ i : Fin (m + 1), ∃ w : Fin (m + 1) → ℝ, w ∈ l i ∧ w ≠ 0 := fun i ↦ by
    have hmemS : (e i : ℝ) ∈ S := (e i).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp_irr.ne_zero),
      Polynomial.IsRoot.def, ← hpR_eq, Matrix.eval_charpoly] at hmemS
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hmemS
    refine ⟨w, ?_, hw_ne⟩
    rw [Module.End.mem_eigenspace_iff]
    ext r
    have hr := congr_fun hw0 r
    simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply] at hr
    simpa [fR, AR] using (sub_eq_zero.mp hr).symm
  choose w hw_mem hw_ne using hl_nonempty
  have hindep_l : iSupIndep l := by
    have hind := Module.End.eigenspaces_iSupIndep fR
    exact hind.comp (fun i j hij ↦ e.injective (Subtype.ext hij))
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    have hmem_i : c i • w i ∈ l i := Submodule.smul_mem (l i) (c i) (hw_mem i)
    have hmem_sup : c i • w i ∈ ⨆ (j : Fin (m + 1)) (_ : j ≠ i), l j := by
      have heq : c i • w i = - ∑ j ∈ Finset.univ.erase i, c j • w j := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ c j • w j) (Finset.mem_univ i)
        rw [hc] at hsplit
        exact eq_neg_of_add_eq_zero_left hsplit
      rw [heq]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
      have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj_ne
        (Submodule.smul_mem (l j) (c j) (hw_mem j)))
    have hzero : c i • w i = 0 := Submodule.disjoint_def.mp (hindep_l i) _ hmem_i hmem_sup
    exact hw_ne i ((smul_eq_zero.mp hzero).resolve_left hci)
  have htop_w : Submodule.span ℝ (Set.range w) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hw_li, Fintype.card_fin, Module.finrank_fin_fun]
  have hl_sup : (⨆ i, l i) = ⊤ := by
    apply top_unique
    rw [← htop_w, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.mem_iSup_of_mem i (hw_mem i)
  have hl_eq_span : ∀ i : Fin (m + 1), l i = Submodule.span ℝ {w i} := fun i ↦ by
    let bw : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ) :=
      Module.Basis.mk hw_li (le_of_eq htop_w.symm)
    have hbw : ∀ j, bw j = w j := fun j ↦ Module.Basis.mk_apply hw_li (le_of_eq htop_w.symm) j
    apply le_antisymm
    · intro u hu
      let c : Fin (m + 1) → ℝ := fun j ↦ bw.repr u j
      have hu_eq : ∑ j, c j • w j = u := by
        simpa [c, hbw] using bw.sum_repr u
      rw [← hu_eq] at hu ⊢
      have hdiff_i : (∑ j, c j • w j) - c i • w i ∈ l i :=
        Submodule.sub_mem (l i) hu (Submodule.smul_mem (l i) (c i) (hw_mem i))
      have hdiff_eq : (∑ j, c j • w j) - c i • w i =
          ∑ j ∈ Finset.univ.erase i, c j • w j := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ c j • w j) (Finset.mem_univ i)
        exact sub_eq_of_eq_add' hsplit.symm
      have hdiff_sup : (∑ j, c j • w j) - c i • w i ∈
          ⨆ (j : Fin (m + 1)) (_ : j ≠ i), l j := by
        rw [hdiff_eq]
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
        exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj_ne
          (Submodule.smul_mem (l j) (c j) (hw_mem j)))
      have hzero : (∑ j, c j • w j) - c i • w i = 0 :=
        Submodule.disjoint_def.mp (hindep_l i) _ hdiff_i hdiff_sup
      rw [sub_eq_zero.mp hzero, Submodule.mem_span_singleton]
      exact ⟨c i, rfl⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hw_mem i
  have hl_dim : ∀ i : Fin (m + 1), Module.finrank ℝ (l i) = 1 := fun i ↦ by
    rw [hl_eq_span i, finrank_span_singleton (hw_ne i)]
  have hl_eig : IsEigenspaceFamily A l := by
    rw [isEigenspaceFamily_iff, isSpanningLineFamily_iff]
    refine ⟨⟨hl_dim, hl_sup⟩, fun i x hx ↦ ?_⟩
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change fR (fR x) = (e i : ℝ) • fR x
    rw [hx, map_smul, hx]
  have hv₀_l0 : v₀ ∈ l 0 := by
    rw [Module.End.mem_eigenspace_iff, he0]
    exact hAv₀
  have hl0_eq : l 0 = Submodule.span ℝ {v₀} :=
    (span_singleton_eq_of_finrank_eq_one (hl_dim 0) hv₀_l0 hv₀_ne).symm
  exact ⟨l, hl_eig, ⟨A, hA, hl_eig⟩, hl0_eq⟩

/-- Proposition 1, part 2 (standalone form): for any hyperbolic operator `A ∈ GLₘ₊₁(ℤ)` with
eigenvector `(1, α₁, …, αₘ)`, the `m + 1` Galois-conjugate vectors
`(1, σᵢ(α₁), …, σᵢ(αₘ))` (as `σᵢ` ranges over all real embeddings of `K = ℚ(α₁, …, αₘ)`) form a
real eigenbasis of `A`. -/
theorem exists_eigenbasis_of_isHyperbolicGL {m : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin (m + 1)) ℤ} (hA : IsHyperbolicGL A)
    {α : Fin m → ℝ} {μ₀ : ℝ}
    (hAv₀ : glLinearEquiv A (Fin.cons (1 : ℝ) α) = μ₀ • (Fin.cons (1 : ℝ) α)) :
    let K : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ (Set.range α)
    NumberField K ∧ NumberField.IsTotallyReal K ∧ Module.finrank ℚ K = m + 1 ∧
      ∃ (σ : Fin (m + 1) ≃ (K →+* ℝ)) (bR : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ)),
        σ 0 = K.val.toRingHom ∧
        (∀ i : Fin (m + 1),
          bR i = Fin.cons (1 : ℝ)
            (fun j ↦ σ i ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩)) ∧
        (∀ i : Fin (m + 1), ∃ μ : ℝ, glLinearEquiv A (bR i) = μ • bR i) := by
  intro K
  obtain ⟨l, hl_eig, _, hl0⟩ := exists_eigenspaceFamily_of_isHyperbolicGL hA hAv₀
  obtain ⟨hl_span, hl_inv⟩ := isEigenspaceFamily_iff.mp hl_eig
  have hv₀_mem : (Fin.cons (1 : ℝ) α : Fin (m + 1) → ℝ) ∈ l 0 := by
    rw [hl0]
    exact Submodule.subset_span rfl
  obtain ⟨hNF, hTR, hdeg, _, ⟨σ, hσ0, hσl⟩⟩ := eigenbasis_of_isHyperbolicGL hA hl_eig hv₀_mem
  let v : Fin (m + 1) → (Fin (m + 1) → ℝ) := fun i ↦
    Fin.cons (1 : ℝ) (fun j ↦ σ i ⟨α j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩)
  have hv_mem : ∀ i, v i ∈ l i ∧ v i ≠ 0 := fun i ↦ by
    refine ⟨?_, fun h0 ↦ by simpa [v] using congr_fun h0 0⟩
    rw [hσl i]
    exact Submodule.subset_span rfl
  let bR : Module.Basis (Fin (m + 1)) ℝ (Fin (m + 1) → ℝ) :=
    hl_span.basisOfVectors v hv_mem
  have hbR : ∀ i, bR i = v i := fun i ↦ IsSpanningLineFamily.basisOfVectors_apply hl_span v hv_mem i
  refine ⟨hNF, hTR, hdeg, σ, bR, hσ0, hbR, fun i ↦ ?_⟩
  exact exists_eigenvalue_of_mem_invt_line A ((isSpanningLineFamily_iff.mp hl_span).1 i)
    (hl_inv i) (hbR i ▸ (hv_mem i).1) (hbR i ▸ (hv_mem i).2)

end Papers.arxiv_2205_15384
