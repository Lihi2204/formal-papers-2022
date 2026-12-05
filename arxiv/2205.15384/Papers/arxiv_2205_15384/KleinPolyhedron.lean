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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Klein Polyhedra, Simplicial Cones, and Multidimensional Continued Fractions

This module formalizes the geometric foundations of multidimensional continued fractions under
standard Lean axioms, following Section 1 of I. A. Tlyustangelov,
*Proper symmetries of 3-dimensional continued fractions* (`arXiv:2205.15384v1`).

## Main declarations

* `Papers.arxiv_2205_15384.intCastVec` and `Papers.arxiv_2205_15384.glLinearEquiv`: the integer
  lattice embedding `(Fin n → ℤ) → (Fin n → ℝ)` and the continuous linear action of
  `Matrix.GeneralLinearGroup (Fin n) ℤ` on `Fin n → ℝ`.
* `Papers.arxiv_2205_15384.IsSpanningLineFamily` and `Papers.arxiv_2205_15384.mapLineFamily`:
  spanning families of `n` one-dimensional subspaces in `ℝⁿ` and their transport under `GLₙ(ℤ)`.
* `Papers.arxiv_2205_15384.simplicialCone`, `Papers.arxiv_2205_15384.simplicialCones`,
  `Papers.arxiv_2205_15384.ncard_simplicialCones`, and
  `Papers.arxiv_2205_15384.IsIrrationalSimplicialCone`: simplicial cones, the proof that a
  spanning family of `n` lines determines `2ⁿ` simplicial cones, and irrational simplicial cones.
* `Papers.arxiv_2205_15384.kleinPolyhedron`, `Papers.arxiv_2205_15384.kleinSail`, and
  `Papers.arxiv_2205_15384.continuedFraction`: Klein polyhedra, Klein sails, and `(n - 1)`-
  dimensional continued fractions, together with their `GLₙ(ℤ)` equivariance and permutation
  invariance.

## Source correspondence

* Section 1, lines 158–167: `IsSpanningLineFamily`, `simplicialCone`,
  `simplicialCones`, `ncard_simplicialCones`, `IsIrrationalSimplicialCone`, Definition 1
  (`kleinPolyhedron`, `kleinSail`, `continuedFraction`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2205_15384

/-! ### Integer lattice and `GLₙ(ℤ)` action on `ℝⁿ` -/

/-- Embedding of an integer coordinate vector `z : Fin n → ℤ` into `Fin n → ℝ`. -/
def intCastVec {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ :=
  fun i ↦ (z i : ℝ)

/-- Unfolding lemma for `intCastVec`. -/
theorem intCastVec_def {n : ℕ} (z : Fin n → ℤ) :
    intCastVec z = fun i ↦ (z i : ℝ) := by
  rfl

/-- Coordinatewise evaluation of `intCastVec`. -/
@[simp, grind =]
theorem intCastVec_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intCastVec z i = (z i : ℝ) := by
  rfl

/-- `intCastVec` maps the zero integer vector to `0`. -/
@[simp, grind =]
theorem intCastVec_zero {n : ℕ} :
    intCastVec (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

/-- `intCastVec` preserves vector addition. -/
@[simp, grind =]
theorem intCastVec_add {n : ℕ} (z₁ z₂ : Fin n → ℤ) :
    intCastVec (z₁ + z₂) = intCastVec z₁ + intCastVec z₂ := by
  ext i
  simp

/-- `intCastVec` preserves vector subtraction. -/
@[simp, grind =]
theorem intCastVec_sub {n : ℕ} (z₁ z₂ : Fin n → ℤ) :
    intCastVec (z₁ - z₂) = intCastVec z₁ - intCastVec z₂ := by
  ext i
  simp

/-- `intCastVec` preserves negation. -/
@[simp, grind =]
theorem intCastVec_neg {n : ℕ} (z : Fin n → ℤ) :
    intCastVec (-z) = -intCastVec z := by
  ext i
  simp

/-- `intCastVec` intertwines `ℤ`-scalar multiplication with real scalar multiplication. -/
theorem intCastVec_smul {n : ℕ} (c : ℤ) (z : Fin n → ℤ) :
    intCastVec (c • z) = (c : ℝ) • intCastVec z := by
  ext i
  simp

/-- The integer lattice embedding `intCastVec` is injective. -/
theorem intCastVec_injective {n : ℕ} :
    Function.Injective (intCastVec (n := n)) := by
  intro z₁ z₂ h
  ext i
  exact Int.cast_injective (congr_fun h i)

/-- Two integer vectors have equal real casts if and only if they are equal. -/
@[simp, grind =]
theorem intCastVec_inj {n : ℕ} {z₁ z₂ : Fin n → ℤ} :
    intCastVec z₁ = intCastVec z₂ ↔ z₁ = z₂ :=
  intCastVec_injective.eq_iff

/-- An integer vector casts to `0` in `Fin n → ℝ` if and only if it is `0`. -/
@[simp, grind =]
theorem intCastVec_eq_zero_iff {n : ℕ} {z : Fin n → ℤ} :
    intCastVec z = 0 ↔ z = 0 := by
  rw [← intCastVec_zero, intCastVec_inj]

/-- Continuous linear equivalence on `Fin n → ℝ` induced by `G ∈ GLₙ(ℤ)` acting by matrix-vector
multiplication. -/
def glLinearEquiv {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  let e := Matrix.GeneralLinearGroup.toLin (G.map (Int.castRingHom ℝ))
  e.toLinearEquiv.toContinuousLinearEquiv

/-- Action of `glLinearEquiv G` on a vector `x : Fin n → ℝ`. -/
@[simp, grind =]
theorem glLinearEquiv_apply {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ) (x : Fin n → ℝ) :
    glLinearEquiv G x = (G.1.map (Int.cast : ℤ → ℝ)) *ᵥ x := by
  rfl

/-- The inverse of `glLinearEquiv G` is `glLinearEquiv G⁻¹`. -/
@[simp, grind =]
theorem glLinearEquiv_symm {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    (glLinearEquiv G).symm = glLinearEquiv G⁻¹ := by
  ext x i
  rfl

/-- Evaluation of `(glLinearEquiv G).symm` on `x : Fin n → ℝ`. -/
theorem glLinearEquiv_symm_apply {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Fin n → ℝ) :
    (glLinearEquiv G).symm x = ((G⁻¹).1.map (Int.cast : ℤ → ℝ)) *ᵥ x := by
  rfl

/-- The identity matrix in `GLₙ(ℤ)` induces the identity continuous linear equivalence. -/
@[simp, grind =]
theorem glLinearEquiv_one {n : ℕ} :
    glLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) ℤ) = ContinuousLinearEquiv.refl ℝ _ := by
  ext x i
  have h1 : ((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) = 1 := by
    ext r s
    by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
  change (((1 : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ x) i = x i
  rw [h1, Matrix.one_mulVec]

/-- Multiplication in `GLₙ(ℤ)` corresponds to composition of `glLinearEquiv`. -/
theorem glLinearEquiv_mul {n : ℕ} (G₁ G₂ : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    glLinearEquiv (G₁ * G₂) = (glLinearEquiv G₂).trans (glLinearEquiv G₁) := by
  ext x i
  have hmul :
      (G₁.1 * G₂.1).map (Int.cast : ℤ → ℝ) =
        G₁.1.map (Int.cast : ℤ → ℝ) * G₂.1.map (Int.cast : ℤ → ℝ) := by
    ext r s
    simp [Matrix.mul_apply]
  change (((G₁.1 * G₂.1).map (Int.cast : ℤ → ℝ)) *ᵥ x) i =
    (G₁.1.map (Int.cast : ℤ → ℝ) *ᵥ (G₂.1.map (Int.cast : ℤ → ℝ) *ᵥ x)) i
  rw [hmul, Matrix.mulVec_mulVec]

/-- Applying `glLinearEquiv (G₁ * G₂)` applies `G₂` followed by `G₁`. -/
theorem glLinearEquiv_mul_apply {n : ℕ} (G₁ G₂ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : Fin n → ℝ) :
    glLinearEquiv (G₁ * G₂) x = glLinearEquiv G₁ (glLinearEquiv G₂ x) := by
  rw [glLinearEquiv_mul, ContinuousLinearEquiv.trans_apply]

/-- `glLinearEquiv` is equivariant with respect to `intCastVec`. -/
theorem glLinearEquiv_intCastVec {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (z : Fin n → ℤ) :
    glLinearEquiv G (intCastVec z) = intCastVec (G.1 *ᵥ z) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private theorem exists_intCastVec_glLinearEquiv_iff {n : ℕ}
    (G : Matrix.GeneralLinearGroup (Fin n) ℤ) (x : Fin n → ℝ) :
    (∃ z : Fin n → ℤ, glLinearEquiv G x = intCastVec z) ↔ ∃ z : Fin n → ℤ, x = intCastVec z := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨G⁻¹.1 *ᵥ z, ?_⟩
    have h : glLinearEquiv G⁻¹ (glLinearEquiv G x) = glLinearEquiv G⁻¹ (intCastVec z) :=
      congr_arg (glLinearEquiv G⁻¹) hz
    rw [← glLinearEquiv_mul_apply, inv_mul_cancel, glLinearEquiv_one,
      ContinuousLinearEquiv.refl_apply, glLinearEquiv_intCastVec] at h
    exact h
  · rintro ⟨z, rfl⟩
    exact ⟨G.1 *ᵥ z, glLinearEquiv_intCastVec G z⟩

/-! ### Line families, simplicial cones, and irrational cones -/

/-- A family `l` of `n` subspaces of `Fin n → ℝ` is a spanning line family if every `l i` is
one-dimensional and their supremum is the whole space `⊤`. -/
def IsSpanningLineFamily {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Prop :=
  (∀ i, Module.finrank ℝ (l i) = 1) ∧ ⨆ i, l i = ⊤

/-- Unfolding lemma for `IsSpanningLineFamily`. -/
theorem isSpanningLineFamily_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsSpanningLineFamily l = ((∀ i, Module.finrank ℝ (l i) = 1) ∧ ⨆ i, l i = ⊤) := by
  rfl

/-- Characterization of `IsSpanningLineFamily`. -/
@[simp, grind =]
theorem isSpanningLineFamily_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)} :
    IsSpanningLineFamily l ↔ (∀ i, Module.finrank ℝ (l i) = 1) ∧ ⨆ i, l i = ⊤ :=
  Iff.rfl

/-- Transport of a family of subspaces of `Fin n → ℝ` under `G ∈ GLₙ(ℤ)`. -/
def mapLineFamily {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Fin n → Submodule ℝ (Fin n → ℝ) :=
  fun i ↦ Submodule.map (glLinearEquiv G).toLinearMap (l i)

/-- Unfolding lemma for `mapLineFamily`. -/
theorem mapLineFamily_def {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    mapLineFamily G l = fun i ↦ Submodule.map (glLinearEquiv G).toLinearMap (l i) := by
  rfl

/-- Evaluation of `mapLineFamily` at index `i`. -/
@[simp, grind =]
theorem mapLineFamily_apply {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) (i : Fin n) :
    mapLineFamily G l i = Submodule.map (glLinearEquiv G).toLinearMap (l i) := by
  rfl

/-- `mapLineFamily` under `1` is the identity. -/
@[simp, grind =]
theorem mapLineFamily_one {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    mapLineFamily 1 l = l := by
  ext i x
  simp only [mapLineFamily_apply, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyx : (glLinearEquiv (1 : Matrix.GeneralLinearGroup (Fin n) ℤ)).toLinearMap y = y := by
      change glLinearEquiv 1 y = y
      simp
    rwa [hyx]
  · intro hx
    refine ⟨x, hx, ?_⟩
    change glLinearEquiv 1 x = x
    simp

/-- `mapLineFamily` is a group action of `GLₙ(ℤ)` on subspace families. -/
@[simp, grind =]
theorem mapLineFamily_mul {n : ℕ} (G₁ G₂ : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    mapLineFamily (G₁ * G₂) l = mapLineFamily G₁ (mapLineFamily G₂ l) := by
  ext i x
  simp only [mapLineFamily_apply, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨glLinearEquiv G₂ y, ⟨y, hy, rfl⟩, ?_⟩
    change glLinearEquiv G₁ (glLinearEquiv G₂ y) = glLinearEquiv (G₁ * G₂) y
    rw [glLinearEquiv_mul_apply]
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨y, hy, ?_⟩
    change glLinearEquiv (G₁ * G₂) y = glLinearEquiv G₁ (glLinearEquiv G₂ y)
    rw [glLinearEquiv_mul_apply]

/-- `IsSpanningLineFamily` is invariant under index permutations. -/
theorem IsSpanningLineFamily.comp_perm {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsSpanningLineFamily l) (σ : Equiv.Perm (Fin n)) :
    IsSpanningLineFamily (l ∘ σ) := by
  refine ⟨fun i ↦ hl.1 (σ i), ?_⟩
  rw [← hl.2]
  exact σ.iSup_comp (g := l)

/-- Permutation invariance of `IsSpanningLineFamily` as an equivalence. -/
theorem isSpanningLineFamily_comp_perm_iff {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    IsSpanningLineFamily (l ∘ σ) ↔ IsSpanningLineFamily l :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_perm σ.symm, fun h ↦ h.comp_perm σ⟩

/-- `IsSpanningLineFamily` is preserved by `GLₙ(ℤ)` transformations. -/
theorem IsSpanningLineFamily.map_glLinearEquiv {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsSpanningLineFamily l) (G : Matrix.GeneralLinearGroup (Fin n) ℤ) :
    IsSpanningLineFamily (mapLineFamily G l) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [mapLineFamily_apply, LinearEquiv.finrank_map_eq, hl.1 i]
  · simp only [mapLineFamily, ← Submodule.map_iSup, hl.2]
    rw [Submodule.map_top, LinearMap.range_eq_top]
    exact (glLinearEquiv G).surjective

/-- `GLₙ(ℤ)` invariance of `IsSpanningLineFamily` as an equivalence. -/
theorem isSpanningLineFamily_mapLineFamily_iff {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    IsSpanningLineFamily (mapLineFamily G l) ↔ IsSpanningLineFamily l := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_glLinearEquiv G⟩
  have h' := h.map_glLinearEquiv G⁻¹
  simpa [← mapLineFamily_mul] using h'

/-- Any nonzero vector in a one-dimensional subspace of a finite-dimensional real space spans that
subspace. -/
theorem span_singleton_eq_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {L : Submodule ℝ V} (hL : Module.finrank ℝ L = 1) {v : V}
    (hvL : v ∈ L) (hv0 : v ≠ 0) :
    Submodule.span ℝ {v} = L := by
  have hv_sub : (⟨v, hvL⟩ : L) ≠ 0 := by
    intro h
    exact hv0 (congr_arg Subtype.val h)
  have hspanL : Submodule.span ℝ ({(⟨v, hvL⟩ : L)} : Set L) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_singleton hv_sub, hL]
  apply le_antisymm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hvL
  · intro x hx
    have hx' : (⟨x, hx⟩ : L) ∈ Submodule.span ℝ ({(⟨v, hvL⟩ : L)} : Set L) := by
      rw [hspanL]
      trivial
    rw [Submodule.mem_span_singleton] at hx' ⊢
    rcases hx' with ⟨r, hr⟩
    exact ⟨r, congr_arg Subtype.val hr⟩

/-- Choosing one nonzero vector from each line of a spanning line family yields an `ℝ`-basis of
`Fin n → ℝ`. -/
def IsSpanningLineFamily.basisOfVectors {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsSpanningLineFamily l) (v : Fin n → (Fin n → ℝ))
    (hv : ∀ i, v i ∈ l i ∧ v i ≠ 0) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  basisOfTopLeSpanOfCardEqFinrank v
    (by
      have hsup : Submodule.span ℝ (Set.range v) = ⨆ i, l i := by
        rw [Submodule.span_range_eq_iSup]
        refine iSup_congr fun i ↦ ?_
        exact span_singleton_eq_of_finrank_eq_one (hl.1 i) (hv i).1 (hv i).2
      rw [hsup, hl.2])
    (by simp)

/-- Evaluation of `IsSpanningLineFamily.basisOfVectors` at index `i`. -/
@[simp, grind =]
theorem IsSpanningLineFamily.basisOfVectors_apply {n : ℕ}
    {l : Fin n → Submodule ℝ (Fin n → ℝ)} (hl : IsSpanningLineFamily l)
    (v : Fin n → (Fin n → ℝ)) (hv : ∀ i, v i ∈ l i ∧ v i ≠ 0) (i : Fin n) :
    hl.basisOfVectors v hv i = v i := by
  simp [basisOfVectors, coe_basisOfTopLeSpanOfCardEqFinrank]

/-- Every line in a spanning line family contains a nonzero vector. -/
theorem IsSpanningLineFamily.exists_ne_zero_mem {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsSpanningLineFamily l) (i : Fin n) :
    ∃ v : Fin n → ℝ, v ∈ l i ∧ v ≠ 0 := by
  have hnt : Nontrivial (l i) := Module.nontrivial_of_finrank_eq_succ (hl.1 i)
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : l i)
  exact ⟨v, hv, fun h ↦ hv0 (Subtype.ext h)⟩

/-- A spanning line family is injective on indices. -/
theorem IsSpanningLineFamily.injective {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsSpanningLineFamily l) :
    Function.Injective l := by
  choose v hv using hl.exists_ne_zero_mem
  let b := hl.basisOfVectors v hv
  intro i j hij
  by_contra hne
  have hv_mem : b i ∈ l j := by
    rw [← hij]
    simpa [b] using (hv i).1
  rw [← span_singleton_eq_of_finrank_eq_one (hl.1 j) (hv j).1 (hv j).2,
    Submodule.mem_span_singleton] at hv_mem
  rcases hv_mem with ⟨r, hr⟩
  have hbj : v j = b j := (hl.basisOfVectors_apply v hv j).symm
  rw [hbj] at hr
  have hrepr := congr_arg (fun x ↦ b.repr x i) hr
  rw [map_smul, b.repr_self, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_of_ne hne, Finsupp.single_eq_same] at hrepr
  exact zero_ne_one hrepr

/-- The simplicial cone generated by an `n`-tuple of vectors `v : Fin n → (Fin n → ℝ)`, consisting
of all nonnegative real linear combinations `∑ i, c i • v i`. -/
def simplicialCone {n : ℕ} (v : Fin n → (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  { x | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i }

/-- Unfolding lemma for `simplicialCone`. -/
theorem simplicialCone_def {n : ℕ} (v : Fin n → (Fin n → ℝ)) :
    simplicialCone v = { x | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i } := by
  rfl

/-- Membership in `simplicialCone v`. -/
@[simp, grind =]
theorem mem_simplicialCone_iff {n : ℕ} {v : Fin n → (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ simplicialCone v ↔ ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i :=
  Iff.rfl

/-- Membership in `simplicialCone b` for a basis `b` via nonnegativity of basis coordinates. -/
theorem mem_simplicialCone_basis_iff {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ simplicialCone b ↔ ∀ i, 0 ≤ b.repr x i := by
  rw [mem_simplicialCone_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    rw [congr_fun (b.repr_sum_self c) i]
    exact hc i
  · intro hx
    exact ⟨fun i ↦ b.repr x i, hx, (b.sum_repr x).symm⟩

/-- `simplicialCone` is invariant under permuting its generating vectors. -/
@[simp, grind =]
theorem simplicialCone_comp_perm {n : ℕ} (v : Fin n → (Fin n → ℝ)) (σ : Equiv.Perm (Fin n)) :
    simplicialCone (v ∘ σ) = simplicialCone v := by
  ext x
  simp only [mem_simplicialCone_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ σ.symm, fun i ↦ hc (σ.symm i), ?_⟩
    simpa [Function.comp_def] using (Equiv.sum_comp σ (fun i ↦ c (σ.symm i) • v i))
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ σ, fun i ↦ hc (σ i), ?_⟩
    exact (Equiv.sum_comp σ (fun i ↦ c i • v i)).symm

/-- Rescaling each generator of a simplicial cone by a positive scalar leaves the cone unchanged. -/
theorem simplicialCone_smul_pos {n : ℕ} (v : Fin n → (Fin n → ℝ)) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) :
    simplicialCone (fun i ↦ r i • v i) = simplicialCone v := by
  ext x
  simp only [mem_simplicialCone_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨fun i ↦ c i * r i, fun i ↦ mul_nonneg (hc i) (hr i).le, by simp [mul_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ c i / r i, fun i ↦ div_nonneg (hc i) (hr i).le, ?_⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, div_mul_cancel₀ _ (hr i).ne']

/-- Image of `simplicialCone v` under `glLinearEquiv G`. -/
theorem image_glLinearEquiv_simplicialCone {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (v : Fin n → (Fin n → ℝ)) :
    glLinearEquiv G '' simplicialCone v = simplicialCone (fun i ↦ glLinearEquiv G (v i)) := by
  ext y
  simp only [Set.mem_image, mem_simplicialCone_iff]
  constructor
  · rintro ⟨x, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, by simp [map_sum, map_smul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨∑ i, c i • v i, ⟨c, hc, rfl⟩, by simp [map_sum, map_smul]⟩

/-- The interior of the simplicial cone spanned by a basis `b` consists of strictly positive linear
combinations of `b`. -/
theorem interior_simplicialCone {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) :
    interior (simplicialCone b) =
      { x | ∃ c : Fin n → ℝ, (∀ i, 0 < c i) ∧ x = ∑ i, c i • b i } := by
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hcone :
      simplicialCone b = e.symm.toHomeomorph '' (Set.univ.pi fun _ : Fin n ↦ Set.Ici (0 : ℝ)) := by
    ext x
    rw [mem_simplicialCone_basis_iff]
    simp only [ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_image, Set.mem_pi, Set.mem_univ,
      Set.mem_Ici, forall_true_left]
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨c, hc, rfl⟩ i
      have hec : e (e.symm c) = c := e.apply_symm_apply c
      have hi : b.repr (e.symm c) i = c i := congr_fun hec i
      rw [hi]
      exact hc i
  rw [hcone, ← e.symm.toHomeomorph.image_interior, interior_pi_set Set.finite_univ]
  ext x
  simp only [ContinuousLinearEquiv.coe_toHomeomorph, Set.mem_image, Set.mem_pi, Set.mem_univ,
    interior_Ici, Set.mem_Ioi, forall_true_left, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    change (b.equivFun.symm c : Fin n → ℝ) = ∑ i, c i • b i
    rw [Module.Basis.equivFun_symm_apply]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c, hc, ?_⟩
    change (b.equivFun.symm c : Fin n → ℝ) = ∑ i, c i • b i
    rw [Module.Basis.equivFun_symm_apply]

/-- Membership in `interior (simplicialCone b)` via strict positivity of basis coordinates. -/
theorem mem_interior_simplicialCone_iff {n : ℕ} (b : Module.Basis (Fin n) ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ interior (simplicialCone b) ↔ ∀ i, 0 < b.repr x i := by
  rw [interior_simplicialCone]
  constructor
  · rintro ⟨c, hc, rfl⟩ i
    rw [congr_fun (b.repr_sum_self c) i]
    exact hc i
  · intro hx
    exact ⟨fun i ↦ b.repr x i, hx, (b.sum_repr x).symm⟩

/-- The set of simplicial cones determined by a family of `n` lines `l` in `Fin n → ℝ`. -/
def simplicialCones {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Set (Set (Fin n → ℝ)) :=
  { C | ∃ v : Fin n → (Fin n → ℝ), (∀ i, v i ∈ l i ∧ v i ≠ 0) ∧ C = simplicialCone v }

/-- Unfolding lemma for `simplicialCones`. -/
theorem simplicialCones_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    simplicialCones l =
      { C | ∃ v : Fin n → (Fin n → ℝ), (∀ i, v i ∈ l i ∧ v i ≠ 0) ∧ C = simplicialCone v } := by
  rfl

/-- Membership in `simplicialCones l`. -/
@[simp, grind =]
theorem mem_simplicialCones_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {C : Set (Fin n → ℝ)} :
    C ∈ simplicialCones l ↔
      ∃ v : Fin n → (Fin n → ℝ), (∀ i, v i ∈ l i ∧ v i ≠ 0) ∧ C = simplicialCone v :=
  Iff.rfl

/-- `simplicialCones l` is invariant under permuting the line family `l`. -/
@[simp, grind =]
theorem simplicialCones_comp_perm {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    simplicialCones (l ∘ σ) = simplicialCones l := by
  ext C
  simp only [mem_simplicialCones_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨v ∘ σ.symm, fun i ↦ by simpa using hv (σ.symm i), ?_⟩
    have hcomp : (v ∘ σ.symm) ∘ σ = v := by
      ext i
      simp
    rw [← simplicialCone_comp_perm (v ∘ σ.symm) σ, hcomp]
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v ∘ σ, fun i ↦ hv (σ i), (simplicialCone_comp_perm v σ).symm⟩

/-- Action of `glLinearEquiv G` on `simplicialCones l`. -/
theorem simplicialCones_mapLineFamily {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    simplicialCones (mapLineFamily G l) = (fun C ↦ glLinearEquiv G '' C) '' simplicialCones l := by
  ext C
  simp only [mem_simplicialCones_iff, Set.mem_image, mapLineFamily_apply, Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨simplicialCone (fun i ↦ (glLinearEquiv G).symm (w i)),
      ⟨fun i ↦ (glLinearEquiv G).symm (w i), fun i ↦ ?_, rfl⟩, ?_⟩
    · rcases hw i with ⟨⟨u, hu, hwu⟩, hw0⟩
      have hu_eq : (glLinearEquiv G).symm (w i) = u := by
        rw [← hwu]
        exact (glLinearEquiv G).symm_apply_apply u
      refine ⟨?_, ?_⟩
      · change (glLinearEquiv G).symm (w i) ∈ l i
        rwa [hu_eq]
      · intro h0
        apply hw0
        have h1 : glLinearEquiv G ((glLinearEquiv G).symm (w i)) = glLinearEquiv G 0 :=
          congr_arg (glLinearEquiv G) h0
        rwa [(glLinearEquiv G).apply_symm_apply, map_zero] at h1
    · rw [image_glLinearEquiv_simplicialCone]
      congr 1
      ext i k
      rw [(glLinearEquiv G).apply_symm_apply]
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨fun i ↦ glLinearEquiv G (v i), fun i ↦ ?_, image_glLinearEquiv_simplicialCone G v⟩
    refine ⟨⟨v i, (hv i).1, rfl⟩, ?_⟩
    intro h0
    exact (hv i).2 ((glLinearEquiv G).map_eq_zero_iff.mp h0)

/-- A spanning family of `n` lines in `ℝⁿ` determines exactly `2ⁿ` simplicial cones. -/
theorem ncard_simplicialCones {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    (hl : IsSpanningLineFamily l) :
    (simplicialCones l).ncard = 2 ^ n := by
  choose v₀ hv₀ using hl.exists_ne_zero_mem
  let b := hl.basisOfVectors v₀ hv₀
  let φ : (Fin n → Bool) → Set (Fin n → ℝ) :=
    fun ε ↦ simplicialCone (fun i ↦ (if ε i then (1 : ℝ) else -1) • b i)
  have hrange : Set.range φ = simplicialCones l := by
    ext C
    simp only [Set.mem_range, mem_simplicialCones_iff]
    constructor
    · rintro ⟨ε, rfl⟩
      refine ⟨fun i ↦ (if ε i then (1 : ℝ) else -1) • b i, fun i ↦ ?_, rfl⟩
      have hb_mem : b i ∈ l i := by simpa [b] using (hv₀ i).1
      have hb_ne : b i ≠ 0 := by simpa [b] using (hv₀ i).2
      refine ⟨Submodule.smul_mem _ _ hb_mem, ?_⟩
      by_cases hεi : ε i <;> simp [hεi, hb_ne]
    · rintro ⟨v, hv, rfl⟩
      have hex : ∀ i, ∃ t : ℝ, t ≠ 0 ∧ v i = t • b i := by
        intro i
        have hb_mem : b i ∈ l i := by simpa [b] using (hv₀ i).1
        have hb_ne : b i ≠ 0 := by simpa [b] using (hv₀ i).2
        have hmem : v i ∈ Submodule.span ℝ {b i} := by
          rw [span_singleton_eq_of_finrank_eq_one (hl.1 i) hb_mem hb_ne]
          exact (hv i).1
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨t, ht⟩
        refine ⟨t, ?_, ht.symm⟩
        rintro rfl
        exact (hv i).2 (by simp [← ht])
      choose t ht_ne htv using hex
      refine ⟨fun i ↦ decide (0 < t i), ?_⟩
      dsimp only [φ]
      have hv_eq : v = fun i ↦ |t i| • ((if decide (0 < t i) then (1 : ℝ) else -1) • b i) := by
        ext i k
        rw [htv i, smul_smul]
        by_cases hpos : 0 < t i
        · simp [hpos, abs_of_pos hpos]
        · have hneg : t i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (ht_ne i)
          simp [hpos, abs_of_neg hneg]
      rw [hv_eq]
      exact (simplicialCone_smul_pos _ fun i ↦ abs_pos.mpr (ht_ne i)).symm
  have hinj : Function.Injective φ := by
    intro ε₁ ε₂ hε
    ext i
    let x : Fin n → ℝ := ∑ j, (if ε₁ j then (1 : ℝ) else -1) • b j
    have hx₁ : x ∈ φ ε₁ := ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp [x]⟩
    have hx₂ : x ∈ φ ε₂ := hε ▸ hx₁
    rcases hx₂ with ⟨c, hc, hxc⟩
    have hxc' : x = ∑ j, (c j * (if ε₂ j then (1 : ℝ) else -1)) • b j := by
      simpa [smul_smul] using hxc
    have hcoord : b.repr x i = c i * (if ε₂ i then 1 else -1) := by
      rw [hxc']
      simpa using congr_fun (b.repr_sum_self fun j ↦ c j * (if ε₂ j then (1 : ℝ) else -1)) i
    have hleft : b.repr x i = if ε₁ i then 1 else -1 := by
      simpa [x] using congr_fun (b.repr_sum_self fun j ↦ if ε₁ j then (1 : ℝ) else -1) i
    rw [hleft] at hcoord
    cases h₁ : ε₁ i <;> cases h₂ : ε₂ i
    · rfl
    · rw [h₁, h₂] at hcoord
      norm_num at hcoord
      linarith [hc i]
    · rw [h₁, h₂] at hcoord
      norm_num at hcoord
      linarith [hc i]
    · rfl
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp

/-- A simplicial cone `C` in `Fin n → ℝ` is irrational if it is generated by a basis `b` of `ℝⁿ`
whose `(n - 1)`-dimensional facet hyperplanes contain no nonzero integer lattice points. -/
def IsIrrationalSimplicialCone {n : ℕ} (C : Set (Fin n → ℝ)) : Prop :=
  ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ),
    C = simplicialCone b ∧
      ∀ j : Fin n, ∀ z : Fin n → ℤ, intCastVec z ∈ Submodule.span ℝ (b '' {i | i ≠ j}) → z = 0

/-- Unfolding lemma for `IsIrrationalSimplicialCone`. -/
theorem isIrrationalSimplicialCone_def {n : ℕ} (C : Set (Fin n → ℝ)) :
    IsIrrationalSimplicialCone C =
      (∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ),
        C = simplicialCone b ∧
          ∀ j : Fin n, ∀ z : Fin n → ℤ,
            intCastVec z ∈ Submodule.span ℝ (b '' {i | i ≠ j}) → z = 0) := by
  rfl

/-- Characterization of `IsIrrationalSimplicialCone`. -/
@[simp, grind =]
theorem isIrrationalSimplicialCone_iff {n : ℕ} {C : Set (Fin n → ℝ)} :
    IsIrrationalSimplicialCone C ↔
      ∃ b : Module.Basis (Fin n) ℝ (Fin n → ℝ),
        C = simplicialCone b ∧
          ∀ j : Fin n, ∀ z : Fin n → ℤ,
            intCastVec z ∈ Submodule.span ℝ (b '' {i | i ≠ j}) → z = 0 :=
  Iff.rfl

/-! ### Klein polyhedra, Klein sails, and multidimensional continued fractions -/

/-- The Klein polyhedron `𝓚(C)` associated with a cone `C ⊆ ℝⁿ`, defined as the convex hull of the
nonzero integer lattice points contained in `C`. -/
def kleinPolyhedron {n : ℕ} (C : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ { x ∈ C | (∃ z : Fin n → ℤ, x = intCastVec z) ∧ x ≠ 0 }

/-- Unfolding lemma for `kleinPolyhedron`. -/
theorem kleinPolyhedron_def {n : ℕ} (C : Set (Fin n → ℝ)) :
    kleinPolyhedron C = convexHull ℝ { x ∈ C | (∃ z : Fin n → ℤ, x = intCastVec z) ∧ x ≠ 0 } := by
  rfl

/-- The Klein sail `∂𝓚(C)` associated with a cone `C ⊆ ℝⁿ`, defined as the topological frontier of
its Klein polyhedron. -/
def kleinSail {n : ℕ} (C : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  frontier (kleinPolyhedron C)

/-- Unfolding lemma for `kleinSail`. -/
theorem kleinSail_def {n : ℕ} (C : Set (Fin n → ℝ)) :
    kleinSail C = frontier (kleinPolyhedron C) := by
  rfl

/-- The `(n - 1)`-dimensional continued fraction `CF(l₁, …, lₙ)` associated with a family of `n`
lines `l` in `ℝⁿ`, defined as the union of the Klein sails of all cones in `simplicialCones l`. -/
def continuedFraction {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  ⋃ C ∈ simplicialCones l, kleinSail C

/-- Unfolding lemma for `continuedFraction`. -/
theorem continuedFraction_def {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    continuedFraction l = ⋃ C ∈ simplicialCones l, kleinSail C := by
  rfl

/-- Membership in `continuedFraction l`. -/
@[simp, grind =]
theorem mem_continuedFraction_iff {n : ℕ} {l : Fin n → Submodule ℝ (Fin n → ℝ)}
    {x : Fin n → ℝ} :
    x ∈ continuedFraction l ↔ ∃ C ∈ simplicialCones l, x ∈ kleinSail C := by
  simp [continuedFraction]

/-- `GLₙ(ℤ)` equivariance of `kleinPolyhedron`. -/
theorem image_glLinearEquiv_kleinPolyhedron {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (C : Set (Fin n → ℝ)) :
    glLinearEquiv G '' kleinPolyhedron C = kleinPolyhedron (glLinearEquiv G '' C) := by
  simp only [kleinPolyhedron]
  change (glLinearEquiv G).toLinearMap '' convexHull ℝ _ = convexHull ℝ _
  rw [LinearMap.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, ⟨hxC, hxz, hx0⟩, rfl⟩
    refine ⟨⟨x, hxC, rfl⟩, (exists_intCastVec_glLinearEquiv_iff G x).mpr hxz, ?_⟩
    exact (glLinearEquiv G).map_ne_zero_iff.mpr hx0
  · rintro ⟨⟨x, hxC, rfl⟩, hyz, hy0⟩
    exact ⟨x, ⟨hxC, (exists_intCastVec_glLinearEquiv_iff G x).mp hyz,
      (glLinearEquiv G).map_ne_zero_iff.mp hy0⟩, rfl⟩

/-- `GLₙ(ℤ)` equivariance of `kleinSail`. -/
theorem image_glLinearEquiv_kleinSail {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (C : Set (Fin n → ℝ)) :
    glLinearEquiv G '' kleinSail C = kleinSail (glLinearEquiv G '' C) := by
  rw [kleinSail, kleinSail]
  have hf :
      glLinearEquiv G '' frontier (kleinPolyhedron C) =
        frontier (glLinearEquiv G '' kleinPolyhedron C) :=
    (glLinearEquiv G).toHomeomorph.image_frontier (kleinPolyhedron C)
  rw [hf, image_glLinearEquiv_kleinPolyhedron]

/-- `GLₙ(ℤ)` equivariance of `continuedFraction`. -/
theorem image_glLinearEquiv_continuedFraction {n : ℕ} (G : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (l : Fin n → Submodule ℝ (Fin n → ℝ)) :
    glLinearEquiv G '' continuedFraction l = continuedFraction (mapLineFamily G l) := by
  ext y
  simp only [mem_continuedFraction_iff, simplicialCones_mapLineFamily, Set.mem_image]
  constructor
  · rintro ⟨x, ⟨C, hC, hxC⟩, rfl⟩
    exact ⟨glLinearEquiv G '' C, ⟨C, hC, rfl⟩,
      image_glLinearEquiv_kleinSail G C ▸ ⟨x, hxC, rfl⟩⟩
  · rintro ⟨_, ⟨C, hC, rfl⟩, hy⟩
    rw [← image_glLinearEquiv_kleinSail G C] at hy
    rcases hy with ⟨x, hxC, rfl⟩
    exact ⟨x, ⟨C, hC, hxC⟩, rfl⟩

/-- `continuedFraction` is invariant under permuting the line family `l`. -/
@[simp, grind =]
theorem continuedFraction_comp_perm {n : ℕ} (l : Fin n → Submodule ℝ (Fin n → ℝ))
    (σ : Equiv.Perm (Fin n)) :
    continuedFraction (l ∘ σ) = continuedFraction l := by
  simp [continuedFraction]

end Papers.arxiv_2205_15384
