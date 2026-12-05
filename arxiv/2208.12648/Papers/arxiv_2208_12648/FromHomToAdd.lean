/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aslanbek Naziev, "On the independence of
   conditions in the linear mapping definition (revised)", arXiv:2208.12648 (v3),
   https://arxiv.org/abs/2208.12648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12648.Defs

/-!
# From Homogeneity to Additivity

This module formalizes Section 2.2 ("From (H) to (A)") of Aslanbek Naziev's paper *On the
dependence of conditions in the linear mapping definition* (`arXiv:2208.12648v3`), showing that
degree-`1` homogeneity `(H)` never implies additivity `(A)` over any field `F`, in Lean with
standard axioms.

Given an arbitrary field `F`, let `U = V = F × F` with standard basis vectors `e₁ = (1, 0)` and
`e₂ = (0, 1)`, and let `axesUnion F` be the union `F • {e₁, e₂}` of the two coordinate axes. The
axes projection map `axesProjectionMap F : F × F → F × F`, sending `u ∈ axesUnion F` to `u` and
every off-axis pair to `0`, is `F`-homogeneous (`axesProjectionMap_isHomogeneous`) yet fails to be
additive at `e₁ + e₂ = (1, 1)` (`axesProjectionMap_not_additive`).

## Main definitions

- `Papers.«arxiv-2208.12648».axesUnion`: the union `F • {(1, 0), (0, 1)}` of the coordinate axes
  in `F × F`.
- `Papers.«arxiv-2208.12648».axesProjectionMap`: the map `F × F → F × F` acting as the identity on
  `axesUnion F` and `0` elsewhere.
- `Papers.«arxiv-2208.12648».axesHomogeneousMap`: `axesProjectionMap F` bundled as a
  `HomogeneousMap F (F × F) (F × F)`.

## Main results

- `Papers.«arxiv-2208.12648».mem_axesUnion_iff`: `u ∈ axesUnion F ↔ u.1 = 0 ∨ u.2 = 0`.
- `Papers.«arxiv-2208.12648».mem_axesUnion_iff_mul_eq_zero`: `u ∈ axesUnion F ↔ u.1 * u.2 = 0`.
- `Papers.«arxiv-2208.12648».axesProjectionMap_isHomogeneous`: `axesProjectionMap F` is
  `F`-homogeneous over every field `F`.
- `Papers.«arxiv-2208.12648».axesProjectionMap_not_additive`: `axesProjectionMap F` is not
  additive over any field `F`.
- `Papers.«arxiv-2208.12648».axesHomogeneousMap_notMem_linearSubmodule`: `axesHomogeneousMap F`
  does not lie in `HomogeneousMap.linearSubmodule F (F × F) (F × F)`.
- `Papers.«arxiv-2208.12648».exists_homogeneous_not_additive`: for every field `F`, there exist
  `F`-vector spaces `U` and `V` and an `F`-homogeneous map `φ : U → V` that is neither additive
  nor `F`-linear.
- `Papers.«arxiv-2208.12648».not_impliesHomToAdd`: `¬ ImpliesHomToAdd F` for every field `F`.

## References

- Aslanbek Naziev, *On the dependence of conditions in the linear mapping definition* (arXiv
  metadata title: *On the independence of conditions in the linear mapping definition (revised)*),
  `arXiv:2208.12648v3` (`main.tex`, Section 2.2 "From (H) to (A)").
-/

public section

namespace Papers.arxiv_2208_12648

universe u

/-! ### Coordinate Axes Union -/

section AxesUnion

/-- The union `F • {e₁, e₂}` of the two coordinate axes in `F × F`, where `e₁ = (1, 0)` and
`e₂ = (0, 1)`. -/
@[expose] def axesUnion (F : Type*) [Field F] : Set (F × F) :=
  {u : F × F | ∃ c : F, u = c • ((1 : F), (0 : F)) ∨ u = c • ((0 : F), (1 : F))}

/-- A pair `u : F × F` belongs to `axesUnion F` if and only if at least one coordinate vanishes. -/
theorem mem_axesUnion_iff (F : Type*) [Field F] (u : F × F) :
    u ∈ axesUnion F ↔ u.1 = 0 ∨ u.2 = 0 := by
  constructor
  · rintro ⟨c, rfl | rfl⟩
    · exact Or.inr (smul_zero c)
    · exact Or.inl (smul_zero c)
  · rintro (hu1 | hu2)
    · refine ⟨u.2, Or.inr ?_⟩
      ext
      · simp [hu1]
      · simp
    · refine ⟨u.1, Or.inl ?_⟩
      ext
      · simp
      · simp [hu2]

/-- A pair `u : F × F` belongs to `axesUnion F` if and only if the product of its coordinates
is zero. -/
theorem mem_axesUnion_iff_mul_eq_zero (F : Type*) [Field F] (u : F × F) :
    u ∈ axesUnion F ↔ u.1 * u.2 = 0 := by
  rw [mem_axesUnion_iff, mul_eq_zero]

/-- Scalar multiples of points in `axesUnion F` remain in `axesUnion F`. -/
theorem smul_mem_axesUnion {F : Type*} [Field F] {u : F × F} (c : F)
    (hu : u ∈ axesUnion F) : c • u ∈ axesUnion F := by
  obtain ⟨a, rfl | rfl⟩ := hu
  · exact ⟨c * a, Or.inl (smul_smul c a _)⟩
  · exact ⟨c * a, Or.inr (smul_smul c a _)⟩

/-- The origin `(0, 0)` belongs to `axesUnion F`. -/
@[simp]
theorem zero_mem_axesUnion (F : Type*) [Field F] : (0 : F × F) ∈ axesUnion F :=
  (mem_axesUnion_iff F 0).mpr (Or.inl rfl)

/-- The first standard basis vector `(1, 0)` belongs to `axesUnion F`. -/
@[simp]
theorem one_zero_mem_axesUnion (F : Type*) [Field F] : ((1 : F), (0 : F)) ∈ axesUnion F :=
  (mem_axesUnion_iff F (1, 0)).mpr (Or.inr rfl)

/-- The second standard basis vector `(0, 1)` belongs to `axesUnion F`. -/
@[simp]
theorem zero_one_mem_axesUnion (F : Type*) [Field F] : ((0 : F), (1 : F)) ∈ axesUnion F :=
  (mem_axesUnion_iff F (0, 1)).mpr (Or.inl rfl)

/-- The vector `(1, 1) = e₁ + e₂` does not belong to `axesUnion F`. -/
@[simp]
theorem one_one_notMem_axesUnion (F : Type*) [Field F] : ((1 : F), (1 : F)) ∉ axesUnion F := by
  rw [mem_axesUnion_iff]
  rintro (h | h) <;> exact one_ne_zero h

end AxesUnion

/-! ### Axes Projection Map -/

section AxesProjectionMap

/-- Counterexample map `F × F → F × F` acting as the identity on `axesUnion F` and sending every
off-axis vector to `(0, 0)`. -/
noncomputable def axesProjectionMap (F : Type*) [Field F] : F × F → F × F :=
  fun u ↦ by
    classical
    exact if u ∈ axesUnion F then u else 0

/-- Pointwise defining formula for `axesProjectionMap F`. -/
theorem axesProjectionMap_def (F : Type*) [Field F] (u : F × F)
    [Decidable (u ∈ axesUnion F)] :
    axesProjectionMap F u = if u ∈ axesUnion F then u else 0 := by
  dsimp only [axesProjectionMap]
  congr 1

/-- On `axesUnion F`, `axesProjectionMap F` acts as the identity. -/
@[simp]
theorem axesProjectionMap_of_mem {F : Type*} [Field F] {u : F × F}
    (hu : u ∈ axesUnion F) :
    axesProjectionMap F u = u := by
  classical
  simp [axesProjectionMap_def, hu]

/-- Outside `axesUnion F`, `axesProjectionMap F` vanishes. -/
@[simp]
theorem axesProjectionMap_of_notMem {F : Type*} [Field F] {u : F × F}
    (hu : u ∉ axesUnion F) :
    axesProjectionMap F u = 0 := by
  classical
  simp [axesProjectionMap_def, hu]

/-- Evaluating `axesProjectionMap F` at the origin yields `0`. -/
theorem axesProjectionMap_zero (F : Type*) [Field F] :
    axesProjectionMap F 0 = 0 :=
  axesProjectionMap_of_mem (zero_mem_axesUnion F)

/-- Evaluating `axesProjectionMap F` at `e₁ = (1, 0)` yields `(1, 0)`. -/
theorem axesProjectionMap_one_zero (F : Type*) [Field F] :
    axesProjectionMap F ((1 : F), (0 : F)) = (1, 0) :=
  axesProjectionMap_of_mem (one_zero_mem_axesUnion F)

/-- Evaluating `axesProjectionMap F` at `e₂ = (0, 1)` yields `(0, 1)`. -/
theorem axesProjectionMap_zero_one (F : Type*) [Field F] :
    axesProjectionMap F ((0 : F), (1 : F)) = (0, 1) :=
  axesProjectionMap_of_mem (zero_one_mem_axesUnion F)

/-- Evaluating `axesProjectionMap F` at `e₁ + e₂ = (1, 1)` yields `(0, 0)`. -/
theorem axesProjectionMap_one_one (F : Type*) [Field F] :
    axesProjectionMap F ((1 : F), (1 : F)) = 0 :=
  axesProjectionMap_of_notMem (one_one_notMem_axesUnion F)

/-- Over every field `F`, `axesProjectionMap F` is `F`-homogeneous of degree `1`. -/
theorem axesProjectionMap_isHomogeneous (F : Type*) [Field F] :
    IsHomogeneousMap F (axesProjectionMap F) := by
  intro c u
  by_cases hu : u ∈ axesUnion F
  · have hcu : c • u ∈ axesUnion F := smul_mem_axesUnion c hu
    rw [axesProjectionMap_of_mem hcu, axesProjectionMap_of_mem hu]
  · have hu_mul : u.1 * u.2 ≠ 0 := (mem_axesUnion_iff_mul_eq_zero F u).not.mp hu
    rw [axesProjectionMap_of_notMem hu]
    by_cases hc : c = 0
    · subst hc
      have h0 : (0 : F) • u = 0 := zero_smul F u
      rw [h0, axesProjectionMap_zero, zero_smul]
    · have hc_sq : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
      have hcu_mul : (c • u).1 * (c • u).2 ≠ 0 := by
        have hmul : (c • u).1 * (c • u).2 = c ^ 2 * (u.1 * u.2) := by
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, sq]
          exact mul_mul_mul_comm c u.1 c u.2
        rw [hmul]
        exact mul_ne_zero hc_sq hu_mul
      have hcu : c • u ∉ axesUnion F :=
        (mem_axesUnion_iff_mul_eq_zero F (c • u)).not.mpr hcu_mul
      rw [axesProjectionMap_of_notMem hcu, smul_zero]

/-- Over every field `F`, `axesProjectionMap F` is not additive. -/
theorem axesProjectionMap_not_additive (F : Type*) [Field F] :
    ¬ IsAdditive (axesProjectionMap F) := by
  intro hadd
  have hsum := hadd ((1 : F), (0 : F)) ((0 : F), (1 : F))
  have hpair : ((1 : F), (0 : F)) + ((0 : F), (1 : F)) = ((1 : F), (1 : F)) := by
    ext <;> simp
  rw [hpair, axesProjectionMap_one_one, axesProjectionMap_one_zero,
    axesProjectionMap_zero_one] at hsum
  have hfst := congrArg Prod.fst hsum
  simp only [Prod.fst_zero, Prod.fst_add] at hfst
  rw [add_zero] at hfst
  exact zero_ne_one hfst

/-- Bundle `axesProjectionMap F` as a `HomogeneousMap F (F × F) (F × F)`. -/
noncomputable def axesHomogeneousMap (F : Type*) [Field F] :
    HomogeneousMap F (F × F) (F × F) where
  toFun := axesProjectionMap F
  map_smul' := axesProjectionMap_isHomogeneous F

/-- Evaluation of `axesHomogeneousMap F` agrees with `axesProjectionMap F`. -/
@[simp]
theorem axesHomogeneousMap_apply (F : Type*) [Field F] (u : F × F) :
    axesHomogeneousMap F u = axesProjectionMap F u := by
  unfold axesHomogeneousMap
  rfl

/-- `axesHomogeneousMap F` does not belong to the submodule of linear maps inside
`HomogeneousMap F (F × F) (F × F)`. -/
theorem axesHomogeneousMap_notMem_linearSubmodule (F : Type*) [Field F] :
    axesHomogeneousMap F ∉ HomogeneousMap.linearSubmodule F (F × F) (F × F) := by
  rw [HomogeneousMap.mem_linearSubmodule_iff_isAdditive]
  intro hadd
  apply axesProjectionMap_not_additive F
  intro u₁ u₂
  simpa only [axesHomogeneousMap_apply] using hadd u₁ u₂

/-- Over every field `F`, there exist `F`-vector spaces `U` and `V` and a map `φ : U → V` that is
`F`-homogeneous but neither additive nor `F`-linear. -/
theorem exists_homogeneous_not_additive (F : Type u) [Field F] :
    ∃ (U V : Type u) (_ : AddCommGroup U) (_ : Module F U)
      (_ : AddCommGroup V) (_ : Module F V) (φ : U → V),
      IsHomogeneousMap F φ ∧ ¬ IsAdditive φ ∧ ¬ IsLinearMap F φ := by
  refine ⟨F × F, F × F, inferInstance, inferInstance, inferInstance, inferInstance,
    axesProjectionMap F, axesProjectionMap_isHomogeneous F,
    axesProjectionMap_not_additive F, ?_⟩
  rw [isLinearMap_iff_isAdditive_and_isHomogeneous]
  rintro ⟨hadd, _⟩
  exact axesProjectionMap_not_additive F hadd

/-- Over every field `F`, homogeneity does not imply additivity (`¬ ImpliesHomToAdd F`). -/
theorem not_impliesHomToAdd (F : Type*) [Field F] : ¬ ImpliesHomToAdd F := by
  intro himp
  exact axesProjectionMap_not_additive F
    (himp (axesProjectionMap F) (axesProjectionMap_isHomogeneous F))

end AxesProjectionMap

end Papers.arxiv_2208_12648

end
