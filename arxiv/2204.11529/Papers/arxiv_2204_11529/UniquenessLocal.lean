/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Führer, "Filling space with
   hypercubes of two sizes -- The pythagorean tiling in higher dimensions", arXiv:2204.11529v2,
   https://arxiv.org/abs/2204.11529v2, DOI: https://doi.org/10.1112/mtk.12152. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.HypercubeTiling.Basic

import Papers.arxiv_2204_11529.Defs

/-!
# Section 4 (Part 1): Local Uniqueness for Two-Size Lattice Hypercube Tilings

Formalization of the first half of Section 4 of Jakob Führer, *Filling space with hypercubes of
two sizes -- The pythagorean tiling in higher dimensions* (`arXiv:2204.11529v2`):

- **Symmetry & lattice helpers**: `mkSignedPerm`, `isLatticeHypercubeTiling_symmetry`,
  `lattice_translate_mem`, `lattice_sub_translate_mem` (alongside `IsHypercubeTiling.symmetry` and
  `IsUnilateralHypercubeTiling.symmetry`).
- **Lemma 3 (`lemma3_small_cubes_disjoint`)**: two distinct small cubes are completely disjoint.
- **Octant covering & narrow-gap helpers**: `OctantInTile`, `exists_tile_covering_octant`,
  `upper_bound_of_adjacent_tile`, `octant_lower_face_eq`, `no_narrow_gap_pos`.
- **Lemma 4 (`lemma4_small_big_shareCorner`, `coords_of_small_big_properlyTouch`)**: a small cube
  and a big cube that properly touch share a corner.
- **Facet enumeration & Lemma 5 (`existsUnique_bigCube_touching_small_facet`,
  `lemma5_opposite_big_cube`, `pointReflection_mem_tiling`)**: each of the `2n` facets of a small
  cube is touched by a unique big cube, opposite facets carry point-reflected big cubes, and the
  tiling is invariant under point reflection in any small cube center.

The complementarity relation, Lemma 6, and the coordinate-free neighbour relation `IsNuNeighbour`
are continued in `Papers.arxiv_2204_11529.UniquenessNeighbour`. All results in this module
require only `IsLatticeHypercubeTiling` with side lengths in `{p, q}` and both sizes occurring,
and are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_11529.mkSignedPerm`,
  `Papers.arxiv_2204_11529.isLatticeHypercubeTiling_symmetry`,
  `Papers.arxiv_2204_11529.lattice_translate_mem`
- `Papers.arxiv_2204_11529.lemma3_small_cubes_disjoint`
- `Papers.arxiv_2204_11529.OctantInTile`,
  `Papers.arxiv_2204_11529.exists_tile_covering_octant`
- `Papers.arxiv_2204_11529.lemma4_small_big_shareCorner`,
  `Papers.arxiv_2204_11529.coords_of_small_big_properlyTouch`
- `Papers.arxiv_2204_11529.existsUnique_bigCube_touching_small_facet`,
  `Papers.arxiv_2204_11529.lemma5_opposite_big_cube`,
  `Papers.arxiv_2204_11529.pointReflection_mem_tiling`

## Source correspondence

- `paper.tex`: Section 4 (Lemma 3, Lemma 4,
  and Lemma 5).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_11529

open EuclideanGeometry Set
open scoped Matrix Pointwise

variable {n : ℕ}

/-! ### Symmetry invariance and lattice translation helpers -/

/-- Explicit signed-permutation matrix associated to a permutation `σ` and sign map `ε`. -/
@[expose] def mkSignedPerm (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = σ j then (if ε j then -1 else 1) else 0

theorem mkSignedPerm_def (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    mkSignedPerm σ ε =
      Matrix.of fun i j ↦ if i = σ j then (if ε j then -1 else 1) else 0 := rfl

/-- Every matrix constructed by `mkSignedPerm` is a signed-permutation matrix. -/
theorem isSignedPermMatrix_mkSignedPerm (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    IsSignedPermMatrix (mkSignedPerm σ ε) := ⟨σ, ε, fun _ _ ↦ rfl⟩

/-- Coordinate formula for `mkSignedPerm σ ε *ᵥ x`. -/
theorem mkSignedPerm_mulVec_apply (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (x : Fin n → ℝ) (i : Fin n) :
    (mkSignedPerm σ ε *ᵥ x) i = (if ε (σ.symm i) then -1 else 1) * x (σ.symm i) :=
  IsSignedPermMatrix.mulVec_apply_of_spec (fun _ _ ↦ rfl) x i

/-- Applying a signed-permutation affine symmetry `(S, v)` preserves `IsLatticeHypercubeTiling`. -/
theorem isLatticeHypercubeTiling_symmetry {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (hlat : IsLatticeHypercubeTiling 𝒯) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsSignedPermMatrix S) (v : Fin n → ℝ) :
    IsLatticeHypercubeTiling (hypercubeTilingSymmetry S v 𝒯) := by
  rcases isLatticeHypercubeTiling_iff.mp hlat with ⟨h𝒯, B, hB, hcosets⟩
  refine isLatticeHypercubeTiling_iff.mpr ⟨h𝒯.symmetry hS v, S * B, ?_, fun r ↦ ?_⟩
  · rw [Matrix.det_mul]; exact mul_ne_zero hS.det_ne_zero hB
  · rcases hcosets r with hempty | ⟨c₀, hcoset⟩
    · refine Or.inl ?_; ext c
      simp only [Set.mem_ofPred_eq, mem_hypercubeTilingSymmetry_iff, Set.mem_empty_iff_false,
        iff_false, not_exists, not_and]
      rintro ⟨c', r'⟩ hq hEq; rcases Prod.mk.inj hEq with ⟨_, rfl⟩
      exact Set.notMem_empty c' (hempty ▸ hq)
    · refine Or.inr ⟨S *ᵥ c₀ + v, ?_⟩; ext c
      simp only [Set.mem_ofPred_eq, mem_hypercubeTilingSymmetry_iff, Set.mem_vadd_set,
        SetLike.mem_coe, mem_matrixLattice_iff, vadd_eq_add]
      constructor
      · rintro ⟨⟨c', r'⟩, hq, hEq⟩; rcases Prod.mk.inj hEq with ⟨hc, rfl⟩
        rcases (hcoset ▸ hq : c' ∈ c₀ +ᵥ (matrixLattice B : Set (Fin n → ℝ))) with
          ⟨w, ⟨z, rfl⟩, rfl⟩
        refine ⟨(S * B) *ᵥ fun i ↦ (z i : ℝ), ⟨z, rfl⟩, ?_⟩
        dsimp only at hc ⊢
        rw [← hc, vadd_eq_add, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; abel
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
        refine ⟨(c₀ + B *ᵥ fun i ↦ (z i : ℝ), r), ?_, ?_⟩
        · change c₀ + B *ᵥ (fun i ↦ (z i : ℝ)) ∈ {c | (c, r) ∈ 𝒯}
          rw [hcoset]; exact ⟨B *ᵥ fun i ↦ (z i : ℝ), ⟨z, rfl⟩, rfl⟩
        · simp only [Prod.mk.injEq, and_true, Matrix.mulVec_add, ← Matrix.mulVec_mulVec]; abel

/-- Applying a signed-permutation affine symmetry preserves the set of tile side lengths. -/
theorem sides_mem_hypercubeTilingSymmetry {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∀ t ∈ hypercubeTilingSymmetry S v 𝒯, t.2 = p ∨ t.2 = q := by
  rintro _ ⟨t, ht, rfl⟩; exact hsides t ht

/-- Applying a signed-permutation affine symmetry preserves the existence of tiles of side `r`. -/
theorem exists_side_hypercubeTilingSymmetry {𝒯 : Set ((Fin n → ℝ) × ℝ)} {r : ℝ}
    (hex : ∃ c, (c, r) ∈ 𝒯) (S : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ∃ c, (c, r) ∈ hypercubeTilingSymmetry S v 𝒯 :=
  let ⟨c, hc⟩ := hex; ⟨S *ᵥ c + v, (c, r), hc, rfl⟩

/-- In a lattice hypercube tiling, the difference of two centers of the same side length translates
any tile center into another tile center of the same size. -/
theorem lattice_translate_mem {𝒯 : Set ((Fin n → ℝ) × ℝ)} (hlat : IsLatticeHypercubeTiling 𝒯)
    {c₁ c₂ c₃ : Fin n → ℝ} {r₁ r₂ : ℝ}
    (h₁ : (c₁, r₁) ∈ 𝒯) (h₂ : (c₂, r₁) ∈ 𝒯) (h₃ : (c₃, r₂) ∈ 𝒯) :
    (c₃ + (c₂ - c₁), r₂) ∈ 𝒯 := by
  rcases isLatticeHypercubeTiling_iff.mp hlat with ⟨_, B, _, hcosets⟩
  rcases hcosets r₁ with hempty₁ | ⟨a₁, hcoset₁⟩
  · exact (Set.notMem_empty c₁ (hempty₁ ▸ h₁)).elim
  rcases hcosets r₂ with hempty₂ | ⟨a₂, hcoset₂⟩
  · exact (Set.notMem_empty c₃ (hempty₂ ▸ h₃)).elim
  rcases (hcoset₁ ▸ h₁ : c₁ ∈ a₁ +ᵥ (matrixLattice B : Set (Fin n → ℝ))) with ⟨w₁, hw₁, rfl⟩
  rcases (hcoset₁ ▸ h₂ : c₂ ∈ a₁ +ᵥ (matrixLattice B : Set (Fin n → ℝ))) with ⟨w₂, hw₂, rfl⟩
  rcases (hcoset₂ ▸ h₃ : c₃ ∈ a₂ +ᵥ (matrixLattice B : Set (Fin n → ℝ))) with ⟨w₃, hw₃, rfl⟩
  have heq : (a₂ +ᵥ w₃) + ((a₁ +ᵥ w₂) - (a₁ +ᵥ w₁)) = a₂ +ᵥ (w₃ + (w₂ - w₁)) := by
    simp only [vadd_eq_add]; abel
  rw [heq]; change a₂ +ᵥ (w₃ + (w₂ - w₁)) ∈ {c | (c, r₂) ∈ 𝒯}; rw [hcoset₂]
  exact ⟨w₃ + (w₂ - w₁), (matrixLattice B).add_mem hw₃ ((matrixLattice B).sub_mem hw₂ hw₁), rfl⟩

/-- Subtracting the difference of two equal-size tile centers also stays in a lattice tiling. -/
theorem lattice_sub_translate_mem {𝒯 : Set ((Fin n → ℝ) × ℝ)} (hlat : IsLatticeHypercubeTiling 𝒯)
    {c₁ c₂ c₃ : Fin n → ℝ} {r₁ r₂ : ℝ}
    (h₁ : (c₁, r₁) ∈ 𝒯) (h₂ : (c₂, r₁) ∈ 𝒯) (h₃ : (c₃, r₂) ∈ 𝒯) :
    (c₃ - (c₂ - c₁), r₂) ∈ 𝒯 := by
  simpa [sub_eq_add_neg, neg_sub] using lattice_translate_mem hlat h₂ h₁ h₃

/-! ### Lemma 3: Two small cubes cannot touch -/

/-- In a lattice hypercube tiling containing a cube of side `q > p > 0`, any two distinct closed
cubes of side `p` are disjoint. -/
theorem lemma3_small_cubes_disjoint {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hp : 0 < p) (hpq : p < q)
    (hbig : ∃ c, (c, q) ∈ 𝒯) {c₁ c₂ : Fin n → ℝ}
    (hc₁ : (c₁, p) ∈ 𝒯) (hc₂ : (c₂, p) ∈ 𝒯) (hne : c₁ ≠ c₂) :
    Disjoint (closedHypercube c₁ p) (closedHypercube c₂ p) := by
  rcases hbig with ⟨b, hb⟩
  have hb' : (b + (c₂ - c₁), q) ∈ 𝒯 := lattice_translate_mem hlat hc₁ hc₂ hb
  have hbne : (b, q) ≠ (b + (c₂ - c₁), q) := fun h ↦
    hne (sub_eq_zero.mp (by simpa using (congr_arg (· - b) (congr_arg Prod.fst h)).symm)).symm
  obtain ⟨i, hi⟩ := (disjoint_openHypercube_iff (by linarith) (by linarith)).mp
    (hlat.1.disjoint_openHypercube hb hb' hbne)
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have h1 := mem_closedHypercube_iff.mp hx₁ i; have h2 := mem_closedHypercube_iff.mp hx₂ i
  rw [show b i - (b + (c₂ - c₁)) i = c₁ i - c₂ i by simp] at hi
  linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |c₁ i - c₂ i| ≤ p)]

/-! ### Local-finiteness octant covering and narrow-gap obstruction helpers -/

/-- Two distinct tiles in a hypercube tiling have disjoint open interiors. -/
private lemma disjoint_open_of_mem {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯)
    {t₁ t₂ : (Fin n → ℝ) × ℝ} (h₁ : t₁ ∈ 𝒯) (h₂ : t₂ ∈ 𝒯) (hne : t₁ ≠ t₂) (x : Fin n → ℝ)
    (hx₁ : x ∈ openHypercube t₁.1 t₁.2) (hx₂ : x ∈ openHypercube t₂.1 t₂.2) : False :=
  Set.disjoint_left.mp (h𝒯.disjoint_openHypercube h₁ h₂ hne) hx₁ hx₂

/-- Multiplying a real number `a` by `-1` when `a < 0` and `1` otherwise yields `|a|`. -/
theorem sign_mul_decide_lt_zero (a : ℝ) :
    (if decide (a < 0) then (-1 : ℝ) else 1) * a = |a| := by
  rcases lt_or_ge a 0 with h | h
  · rw [decide_eq_true h, ite_eq_left rfl, abs_of_neg h]; ring
  · rw [decide_eq_false (not_lt.mpr h), ite_eq_right Bool.false_ne_true, abs_of_nonneg h]; ring

/-- Multiplying a real number `a` by `-1` when `0 < a` and `1` otherwise yields `-|a|`. -/
theorem sign_mul_decide_gt_zero (a : ℝ) :
    (if decide (0 < a) then (-1 : ℝ) else 1) * a = -|a| := by
  rcases lt_or_ge 0 a with h | h
  · rw [decide_eq_true h, ite_eq_left rfl, abs_of_pos h]; ring
  · rw [decide_eq_false (not_lt.mpr h), ite_eq_right Bool.false_ne_true, abs_of_nonpos h]; ring

/-- Every strictly positive function on a finite type admits a positive strict lower bound. -/
theorem exists_pos_forall_lt {α : Type*} [Finite α] (f : α → ℝ) (hf : ∀ a, 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a, ε < f a := by
  cases nonempty_fintype α
  rcases isEmpty_or_nonempty α with h | h
  · exact ⟨1, zero_lt_one, fun a ↦ isEmptyElim a⟩
  · have hpos := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hf a
    exact ⟨(Finset.univ.inf' Finset.univ_nonempty f) / 2, half_pos hpos,
      fun a ↦ by linarith [Finset.inf'_le f (Finset.mem_univ a)]⟩

/-- In a two-size tiling with side lengths in `{p, q}` and `p < q`, every tile has side `≥ p`. -/
theorem min_side_ge_p {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q) (hpq : p < q) : ∀ t ∈ 𝒯, p ≤ t.2 :=
  fun t ht ↦ (hsides t ht).elim (fun h ↦ h.symm.le) (fun h ↦ h ▸ hpq.le)

private lemma big_of_touching_small_ne {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯)
    {s : Fin n → ℝ} (hs : (s, p) ∈ 𝒯) {t : (Fin n → ℝ) × ℝ} (ht : t ∈ 𝒯)
    (hne : t ≠ (s, p)) {y : Fin n → ℝ} (hyt : y ∈ closedHypercube t.1 t.2)
    (hys : y ∈ closedHypercube s p) : t.2 = q :=
  (hsides t ht).resolve_left fun htp ↦ by
    have ht' : (t.1, p) ∈ 𝒯 := by rwa [show (t.1, p) = t from Prod.ext rfl htp.symm]
    exact Set.disjoint_left.mp
      (lemma3_small_cubes_disjoint hlat hp hpq hbig ht' hs (fun h ↦ hne (Prod.ext h htp)))
      (htp ▸ hyt) hys

private lemma isBounded_closedHypercube (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Bornology.IsBounded (closedHypercube c r) :=
  (Metric.isBounded_closedBall (x := c) (r := r / 2)).subset fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)]
    intro i; rw [Real.dist_eq, abs_le]
    have := mem_closedHypercube_iff.mp hx i; exact ⟨by linarith, by linarith⟩

private lemma update_mem_closed_small {x : Fin n → ℝ} {p : ℝ} (hp : 0 < p) {idx : Fin n}
    {val : ℝ} (hlo : x idx ≤ val) (hhi : val ≤ x idx + p) :
    Function.update x idx val ∈ closedHypercube (fun j ↦ x j + p / 2) p :=
  mem_closedHypercube_iff.mpr fun j ↦ by
    by_cases h : j = idx
    · subst h; rw [Function.update_self]; exact ⟨by linarith, by linarith⟩
    · rw [Function.update_of_ne h]; exact ⟨by linarith, by linarith⟩

/-- Predicate stating that an open octant anchored at `y` in sign direction `σ` stays inside the
tile `t'` along coordinate `j`. -/
@[expose] def OctantInTile (y σ : Fin n → ℝ) (t' : (Fin n → ℝ) × ℝ) (j : Fin n) : Prop :=
  (σ j = 1 → t'.1 j - t'.2 / 2 ≤ y j ∧ y j < t'.1 j + t'.2 / 2) ∧
  (σ j = -1 → t'.1 j - t'.2 / 2 < y j ∧ y j ≤ t'.1 j + t'.2 / 2)

/-- Definitional equality for `OctantInTile`. -/
theorem octantInTile_def (y σ : Fin n → ℝ) (t' : (Fin n → ℝ) × ℝ) (j : Fin n) :
    OctantInTile y σ t' j =
      ((σ j = 1 → t'.1 j - t'.2 / 2 ≤ y j ∧ y j < t'.1 j + t'.2 / 2) ∧
      (σ j = -1 → t'.1 j - t'.2 / 2 < y j ∧ y j ≤ t'.1 j + t'.2 / 2)) := rfl

/-- Unfolding equivalence for `OctantInTile`. -/
@[simp, grind =]
theorem octantInTile_iff {y σ : Fin n → ℝ} {t' : (Fin n → ℝ) × ℝ} {j : Fin n} :
    OctantInTile y σ t' j ↔
      (σ j = 1 → t'.1 j - t'.2 / 2 ≤ y j ∧ y j < t'.1 j + t'.2 / 2) ∧
      (σ j = -1 → t'.1 j - t'.2 / 2 < y j ∧ y j ≤ t'.1 j + t'.2 / 2) := Iff.rfl

/-- Constructor for `OctantInTile` in the positive coordinate direction `σ j = 1`. -/
theorem octantInTile_pos {y σ : Fin n → ℝ} {t' : (Fin n → ℝ) × ℝ} {j : Fin n}
    (hσ : σ j = 1) (h : t'.1 j - t'.2 / 2 ≤ y j ∧ y j < t'.1 j + t'.2 / 2) :
    OctantInTile y σ t' j := ⟨fun _ ↦ h, fun h' ↦ by linarith⟩

/-- Constructor for `OctantInTile` in the negative coordinate direction `σ j = -1`. -/
theorem octantInTile_neg {y σ : Fin n → ℝ} {t' : (Fin n → ℝ) × ℝ} {j : Fin n}
    (hσ : σ j = -1) (h : t'.1 j - t'.2 / 2 < y j ∧ y j ≤ t'.1 j + t'.2 / 2) :
    OctantInTile y σ t' j := ⟨fun h' ↦ by linarith, fun _ ↦ h⟩

private lemma exists_pos_of_octantInTile {y σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {t' : (Fin n → ℝ) × ℝ} {k : Fin n} (h : ∀ j ≠ k, OctantInTile y σ t' j) :
    ∃ ε > 0, ∀ η, 0 < η → η < ε → ∀ j ≠ k,
      t'.1 j - t'.2 / 2 < y j + σ j * η ∧ y j + σ j * η < t'.1 j + t'.2 / 2 := by
  obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_forall_lt
    (fun j : Fin n ↦ if hj : j ≠ k then
        if σ j = 1 then t'.1 j + t'.2 / 2 - y j else y j - (t'.1 j - t'.2 / 2)
      else 1) fun j ↦ by
    split_ifs with hj h1
    · linarith [(h j hj).1 h1]
    · linarith [(h j hj).2 ((hσ j).resolve_left h1)]
    · exact zero_lt_one
  refine ⟨ε, hε_pos, fun η hη_pos hη_lt j hjk ↦ ?_⟩
  have hlt := hη_lt.trans (hε_lt j); rw [dite_eq_left hjk] at hlt
  by_cases h1 : σ j = 1
  · rw [ite_eq_left h1] at hlt; have := (h j hjk).1 h1; rw [h1]; exact ⟨by linarith, by linarith⟩
  · rw [ite_eq_right h1] at hlt; have h2 := (hσ j).resolve_left h1
    have := (h j hjk).2 h2; rw [h2]; exact ⟨by linarith, by linarith⟩

/-- In a hypercube tiling whose tile side lengths are bounded below by `r₀ > 0`, for any point
`y`, sign vector `σ : Fin n → {±1}`, and `δ₀ > 0`, some tile `t ∈ 𝒯` contains `y` together with
an open octant of radius `δ ∈ (0, δ₀]` at `y` in direction `σ`. -/
theorem exists_tile_covering_octant {𝒯 : Set ((Fin n → ℝ) × ℝ)}
    (h𝒯 : IsHypercubeTiling 𝒯) {r₀ : ℝ} (hr₀ : 0 < r₀) (hmin : ∀ t ∈ 𝒯, r₀ ≤ t.2)
    (y : Fin n → ℝ) (σ : Fin n → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ t ∈ 𝒯, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ i, if σ i = 1 then t.1 i - t.2 / 2 ≤ y i ∧ y i + δ < t.1 i + t.2 / 2
            else t.1 i - t.2 / 2 < y i - δ ∧ y i ≤ t.1 i + t.2 / 2) := by
  classical
  have hfin := h𝒯.finite_inter_bounded hr₀ hmin
    (isBounded_closedHypercube y (by linarith : 0 ≤ 2 * δ₀))
  let F : Finset ((Fin n → ℝ) × ℝ) := hfin.toFinset
  let f : (F ×ˢ (Finset.univ : Finset (Fin n))) → ℝ := fun a ↦
    min δ₀ (min (if a.1.1.1 a.1.2 - a.1.1.2 / 2 = y a.1.2 then 1
        else |a.1.1.1 a.1.2 - a.1.1.2 / 2 - y a.1.2|)
      (if a.1.1.1 a.1.2 + a.1.1.2 / 2 = y a.1.2 then 1
        else |a.1.1.1 a.1.2 + a.1.1.2 / 2 - y a.1.2|))
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_pos_forall_lt f fun a ↦ by
    refine lt_min hδ₀ (lt_min ?_ ?_) <;> split_ifs with h
    · exact zero_lt_one
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
    · exact zero_lt_one
    · exact abs_pos.mpr (sub_ne_zero.mpr h)
  let δ' : ℝ := min δ δ₀
  have hδ'_pos : 0 < δ' := lt_min hδ_pos hδ₀
  have hδ'_le : δ' ≤ δ₀ := min_le_right δ δ₀
  let z : Fin n → ℝ := fun i ↦ y i + σ i * (δ' / 2)
  have hzK : z ∈ closedHypercube y (2 * δ₀) := mem_closedHypercube_iff.mpr fun i ↦ by
    dsimp only [z]
    rcases hσ i with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, hzt⟩ := h𝒯.covers z
  have htF : t ∈ F := hfin.mem_toFinset.mpr ⟨ht, z, hzt, hzK⟩
  refine ⟨t, ht, δ', hδ'_pos, hδ'_le, fun i ↦ ?_⟩
  have hzi := mem_closedHypercube_iff.mp hzt i
  have hlt := (min_le_left δ δ₀).trans_lt
    (hδ_lt ⟨(t, i), Finset.mem_product.mpr ⟨htF, Finset.mem_univ i⟩⟩)
  simp only [f, lt_min_iff] at hlt
  have hd1 : t.1 i - t.2 / 2 ≠ y i → δ' < |t.1 i - t.2 / 2 - y i| := fun hne ↦ by
    have := hlt.2.1; rwa [ite_eq_right hne] at this
  have hd2 : t.1 i + t.2 / 2 ≠ y i → δ' < |t.1 i + t.2 / 2 - y i| := fun hne ↦ by
    have := hlt.2.2; rwa [ite_eq_right hne] at this
  dsimp only [z] at hzi
  by_cases h1 : σ i = 1
  · rw [ite_eq_left h1]; rw [h1, one_mul] at hzi; refine ⟨?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have hd := hd1 (ne_of_gt hgt); rw [abs_of_pos (sub_pos.mpr hgt)] at hd; linarith
    · have hgt : y i < t.1 i + t.2 / 2 := by linarith
      have hd := hd2 (ne_of_gt hgt); rw [abs_of_pos (sub_pos.mpr hgt)] at hd; linarith
  · rw [ite_eq_right h1]; rw [(hσ i).resolve_left h1] at hzi; refine ⟨?_, ?_⟩
    · have hlt' : t.1 i - t.2 / 2 < y i := by linarith
      have hd := hd1 (ne_of_lt hlt'); rw [abs_of_neg (sub_neg.mpr hlt')] at hd; linarith
    · by_contra hlt'; push Not at hlt'
      have hd := hd2 (ne_of_lt hlt'); rw [abs_of_neg (sub_neg.mpr hlt')] at hd; linarith

private lemma mem_closed_of_octant {t : (Fin n → ℝ) × ℝ} {y σ : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hoct : ∀ i, if σ i = 1 then t.1 i - t.2 / 2 ≤ y i ∧ y i + δ < t.1 i + t.2 / 2
                 else t.1 i - t.2 / 2 < y i - δ ∧ y i ≤ t.1 i + t.2 / 2) :
    y ∈ closedHypercube t.1 t.2 :=
  mem_closedHypercube_iff.mpr fun i ↦ by
    have hi := hoct i; split_ifs at hi <;> exact ⟨by linarith, by linarith⟩

private lemma midpoint_mem_open_of_octant {t : (Fin n → ℝ) × ℝ} {y σ : Fin n → ℝ} {δ : ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hoct : ∀ i, if σ i = 1 then t.1 i - t.2 / 2 ≤ y i ∧ y i + δ < t.1 i + t.2 / 2
                 else t.1 i - t.2 / 2 < y i - δ ∧ y i ≤ t.1 i + t.2 / 2)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ δ) :
    (fun i ↦ y i + σ i * η) ∈ openHypercube t.1 t.2 :=
  mem_openHypercube_iff.mpr fun i ↦ by
    have hi := hoct i; by_cases h1 : σ i = 1
    · rw [ite_eq_left h1] at hi; rw [h1]; exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right h1] at hi; rw [(hσ i).resolve_left h1]; exact ⟨by linarith, by linarith⟩

private lemma lower_bound_of_adjacent_tile {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯)
    {t t' : (Fin n → ℝ) × ℝ} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ openHypercube t.1 t.2) (k : Fin n) (habove : t'.1 k + t'.2 / 2 < x₀ k)
    (hother : ∀ j ≠ k, t'.1 j - t'.2 / 2 < x₀ j ∧ x₀ j < t'.1 j + t'.2 / 2) :
    t ≠ t' ∧ t'.1 k + t'.2 / 2 ≤ t.1 k - t.2 / 2 := by
  have hne : t ≠ t' := fun h ↦ by subst h; linarith [(mem_openHypercube_iff.mp hx₀ k).2]
  refine ⟨hne, ?_⟩; by_contra hlt; push Not at hlt
  have hpos := h𝒯.pos ht'
  let wk : ℝ := (max (t.1 k - t.2 / 2) (t'.1 k - t'.2 / 2) + (t'.1 k + t'.2 / 2)) / 2
  have hmax := max_lt hlt (by linarith : t'.1 k - t'.2 / 2 < t'.1 k + t'.2 / 2)
  have hlo1 := le_max_left (t.1 k - t.2 / 2) (t'.1 k - t'.2 / 2)
  have hlo2 := le_max_right (t.1 k - t.2 / 2) (t'.1 k - t'.2 / 2)
  refine disjoint_open_of_mem h𝒯 ht ht' hne (Function.update x₀ k wk)
    (mem_openHypercube_iff.mpr fun j ↦ ?_) (mem_openHypercube_iff.mpr fun j ↦ ?_)
  · by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self]; have := (mem_openHypercube_iff.mp hx₀ j).2
      exact ⟨by dsimp only [wk]; linarith, by dsimp only [wk]; linarith⟩
    · simp only [Function.update_of_ne hjk]; exact mem_openHypercube_iff.mp hx₀ j
  · by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self]
      exact ⟨by dsimp only [wk]; linarith, by dsimp only [wk]; linarith⟩
    · simp only [Function.update_of_ne hjk]; exact hother j hjk

/-- If an open point `x₀` of tile `t` lies strictly below the lower `k`-face of `t'` while sitting
strictly inside `t'` along every other coordinate, then `t ≠ t'` and `t`'s upper `k`-face lies at
or below `t'`'s lower `k`-face. -/
theorem upper_bound_of_adjacent_tile {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯)
    {t t' : (Fin n → ℝ) × ℝ} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯) {x₀ : Fin n → ℝ}
    (hx₀ : x₀ ∈ openHypercube t.1 t.2) (k : Fin n) (hbelow : x₀ k < t'.1 k - t'.2 / 2)
    (hother : ∀ j ≠ k, t'.1 j - t'.2 / 2 < x₀ j ∧ x₀ j < t'.1 j + t'.2 / 2) :
    t ≠ t' ∧ t.1 k + t.2 / 2 ≤ t'.1 k - t'.2 / 2 := by
  have hne : t ≠ t' := fun h ↦ by subst h; linarith [(mem_openHypercube_iff.mp hx₀ k).1]
  refine ⟨hne, ?_⟩; by_contra hgt; push Not at hgt
  have hpos := h𝒯.pos ht'
  let wk : ℝ := ((t'.1 k - t'.2 / 2) + min (t.1 k + t.2 / 2) (t'.1 k + t'.2 / 2)) / 2
  have hmin := lt_min hgt (by linarith : t'.1 k - t'.2 / 2 < t'.1 k + t'.2 / 2)
  have hhi1 := min_le_left (t.1 k + t.2 / 2) (t'.1 k + t'.2 / 2)
  have hhi2 := min_le_right (t.1 k + t.2 / 2) (t'.1 k + t'.2 / 2)
  refine disjoint_open_of_mem h𝒯 ht ht' hne (Function.update x₀ k wk)
    (mem_openHypercube_iff.mpr fun j ↦ ?_) (mem_openHypercube_iff.mpr fun j ↦ ?_)
  · by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self]; have := (mem_openHypercube_iff.mp hx₀ j).1
      exact ⟨by dsimp only [wk]; linarith, by dsimp only [wk]; linarith⟩
    · simp only [Function.update_of_ne hjk]; exact mem_openHypercube_iff.mp hx₀ j
  · by_cases hjk : j = k
    · subst hjk; simp only [Function.update_self]
      exact ⟨by dsimp only [wk]; linarith, by dsimp only [wk]; linarith⟩
    · simp only [Function.update_of_ne hjk]; exact hother j hjk

/-- If tile `t` covers an open octant anchored at `y` pointing in direction `+e_k`, and tile `t'`
has upper `k`-face `y k` while containing the octant along all other coordinates, then `t ≠ t'`
and `t`'s lower `k`-face equals `y k`. -/
theorem octant_lower_face_eq {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯)
    {t t' : (Fin n → ℝ) × ℝ} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {y σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {δ : ℝ} (hδ : 0 < δ)
    (hoct : ∀ i, if σ i = 1 then t.1 i - t.2 / 2 ≤ y i ∧ y i + δ < t.1 i + t.2 / 2
                 else t.1 i - t.2 / 2 < y i - δ ∧ y i ≤ t.1 i + t.2 / 2)
    (k : Fin n) (hσk : σ k = 1) (ht'_ub : t'.1 k + t'.2 / 2 = y k)
    (ht'_other : ∀ j ≠ k, OctantInTile y σ t' j) : t ≠ t' ∧ t.1 k - t.2 / 2 = y k := by
  have hk := hoct k; rw [ite_eq_left hσk] at hk
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_of_octantInTile hσ ht'_other
  have h := lower_bound_of_adjacent_tile h𝒯 ht ht'
    (midpoint_mem_open_of_octant hσ hoct (lt_min hδ (half_pos hε_pos)) (min_le_left _ _)) k
    (by rw [hσk]; linarith [lt_min hδ (half_pos hε_pos)])
    (hε (min δ (ε / 2)) (lt_min hδ (half_pos hε_pos)) (by linarith [min_le_right δ (ε / 2)]))
  exact ⟨h.1, le_antisymm hk.1 (ht'_ub ▸ h.2)⟩

private lemma octant_upper_face_eq {𝒯 : Set ((Fin n → ℝ) × ℝ)} (h𝒯 : IsHypercubeTiling 𝒯)
    {t t' : (Fin n → ℝ) × ℝ} (ht : t ∈ 𝒯) (ht' : t' ∈ 𝒯)
    {y σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {δ : ℝ} (hδ : 0 < δ)
    (hoct : ∀ i, if σ i = 1 then t.1 i - t.2 / 2 ≤ y i ∧ y i + δ < t.1 i + t.2 / 2
                 else t.1 i - t.2 / 2 < y i - δ ∧ y i ≤ t.1 i + t.2 / 2)
    (k : Fin n) (hσk : σ k = -1) (ht'_lb : t'.1 k - t'.2 / 2 = y k)
    (ht'_other : ∀ j ≠ k, OctantInTile y σ t' j) : t ≠ t' ∧ t.1 k + t.2 / 2 = y k := by
  have hk := hoct k; rw [ite_eq_right (by linarith : σ k ≠ 1)] at hk
  obtain ⟨ε, hε_pos, hε⟩ := exists_pos_of_octantInTile hσ ht'_other
  have h := upper_bound_of_adjacent_tile h𝒯 ht ht'
    (midpoint_mem_open_of_octant hσ hoct (lt_min hδ (half_pos hε_pos)) (min_le_left _ _)) k
    (by rw [hσk]; linarith [lt_min hδ (half_pos hε_pos)])
    (hε (min δ (ε / 2)) (lt_min hδ (half_pos hε_pos)) (by linarith [min_le_right δ (ε / 2)]))
  exact ⟨h.1, le_antisymm (ht'_lb ▸ h.2) hk.2⟩

/-- In a two-size lattice hypercube tiling with side lengths `0 < p < q` in which side `q` occurs,
an open octant anchored at `y ∈ closedHypercube s p` pointing outward from a small cube `(s, p)`
cannot lie between two tiles whose `k`-th face separation is strictly less than `q`. -/
private lemma no_narrow_gap_touching_small {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯)
    {s : Fin n → ℝ} (hs : (s, p) ∈ 𝒯) (k : Fin n)
    {t_lo t_hi : (Fin n → ℝ) × ℝ} (hlo_mem : t_lo ∈ 𝒯) (hhi_mem : t_hi ∈ 𝒯)
    (hgap : (t_hi.1 k - t_hi.2 / 2) - (t_lo.1 k + t_lo.2 / 2) < q)
    {y σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hσk : σ k = 1)
    (hyS : y ∈ closedHypercube s p)
    (hk_lo : t_lo.1 k + t_lo.2 / 2 ≤ y k) (hk_hi : y k < t_hi.1 k - t_hi.2 / 2)
    (hlo_other : ∀ j ≠ k, OctantInTile y σ t_lo j)
    (hhi_other : ∀ j ≠ k, OctantInTile y σ t_hi j)
    (hout : ∃ m : Fin n, (σ m = 1 ∧ y m = s m + p / 2) ∨ (σ m = -1 ∧ y m = s m - p / 2)) :
    False := by
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_pos_of_octantInTile hσ hlo_other
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := exists_pos_of_octantInTile hσ hhi_other
  let δ₀ : ℝ := min ((t_hi.1 k - t_hi.2 / 2) - y k) (min ε₁ ε₂)
  obtain ⟨t, ht, δ, hδ_pos, hδ_le, hoct⟩ := exists_tile_covering_octant hlat.1 hp
    (min_side_ge_p hsides hpq) y σ hσ
    (show 0 < δ₀ from lt_min (by linarith) (lt_min hε₁_pos hε₂_pos))
  have hη_pos : 0 < δ / 2 := half_pos hδ_pos
  have hη_lt : δ / 2 < δ₀ := by linarith
  simp only [δ₀, lt_min_iff] at hη_lt
  have hx₀ := midpoint_mem_open_of_octant hσ hoct hη_pos (by linarith)
  have hlb := (lower_bound_of_adjacent_tile hlat.1 ht hlo_mem hx₀ k
    (by rw [hσk]; linarith) (hε₁ (δ / 2) hη_pos hη_lt.2.1)).2
  have hub := (upper_bound_of_adjacent_tile hlat.1 ht hhi_mem hx₀ k
    (by rw [hσk]; linarith) (hε₂ (δ / 2) hη_pos hη_lt.2.2)).2
  have hne : t ≠ (s, p) := fun h ↦ by
    rw [h] at hx₀; rcases hout with ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have := (mem_openHypercube_iff.mp hx₀ m).2; rw [h1, h2] at this; linarith
    · have := (mem_openHypercube_iff.mp hx₀ m).1; rw [h1, h2] at this; linarith
  have hbig_t := big_of_touching_small_ne hlat hsides hp hpq hbig hs ht hne
    (mem_closed_of_octant hδ_pos hoct) hyS
  linarith

/-- Positive-octant specialization of the narrow-gap obstruction: an all-positive open octant
anchored at `y ∈ closedHypercube s p` on the upper `m`-face of `s` cannot sit between two tiles
whose `k`-th separation is `< q`. -/
theorem no_narrow_gap_pos {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯)
    {s : Fin n → ℝ} (hs : (s, p) ∈ 𝒯) (k m : Fin n)
    {t_lo t_hi : (Fin n → ℝ) × ℝ} (hlo_mem : t_lo ∈ 𝒯) (hhi_mem : t_hi ∈ 𝒯)
    (hgap : (t_hi.1 k - t_hi.2 / 2) - (t_lo.1 k + t_lo.2 / 2) < q)
    {y : Fin n → ℝ} (hyS : y ∈ closedHypercube s p) (hym : y m = s m + p / 2)
    (hk_lo : t_lo.1 k + t_lo.2 / 2 ≤ y k) (hk_hi : y k < t_hi.1 k - t_hi.2 / 2)
    (hlo_other : ∀ j ≠ k, t_lo.1 j - t_lo.2 / 2 ≤ y j ∧ y j < t_lo.1 j + t_lo.2 / 2)
    (hhi_other : ∀ j ≠ k, t_hi.1 j - t_hi.2 / 2 ≤ y j ∧ y j < t_hi.1 j + t_hi.2 / 2) : False :=
  no_narrow_gap_touching_small hlat hsides hp hpq hbig hs k hlo_mem hhi_mem hgap
    (σ := fun _ ↦ 1) (fun _ ↦ Or.inl rfl) rfl hyS hk_lo hk_hi
    (fun j hjk ↦ octantInTile_pos rfl (hlo_other j hjk))
    (fun j hjk ↦ octantInTile_pos rfl (hhi_other j hjk)) ⟨m, Or.inl ⟨rfl, hym⟩⟩

/-! ### Lemma 4: A small and a big cube that properly touch share a corner -/

private lemma lemma4_case1 {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) {x : Fin n → ℝ} {i₀ k : Fin n} (hki₀ : k ≠ i₀)
    (hT : (fun _ : Fin n ↦ q / 2, q) ∈ 𝒯) (hS : (fun j ↦ x j + p / 2, p) ∈ 𝒯)
    (hxi₀ : x i₀ = q) (hx_all : ∀ j ≠ i₀, 0 ≤ x j ∧ x j ≤ q - p)
    (hxk_lo : 0 < x k) (hxk_hi : x k < q - p) : False := by
  let s : Fin n → ℝ := fun j ↦ x j + p / 2
  let t0 : Fin n → ℝ := fun _ ↦ q / 2
  have hbig : ∃ c, (c, q) ∈ 𝒯 := ⟨t0, hT⟩
  have hmin := min_side_ge_p hsides hpq
  let σ₁ : Fin n → ℝ := fun j ↦ if j = k then -1 else 1
  have hσ₁ : ∀ j, σ₁ j = 1 ∨ σ₁ j = -1 := fun j ↦ by dsimp only [σ₁]; split_ifs <;> simp
  obtain ⟨T₁, hT₁, δ₁, hδ₁_pos, _, hoct₁⟩ := exists_tile_covering_octant hlat.1 hp hmin x σ₁ hσ₁ hp
  have hT₁_k := octant_upper_face_eq hlat.1 hT₁ hS hσ₁ hδ₁_pos hoct₁ k (by simp [σ₁])
    (by dsimp only [s]; ring) fun j hjk ↦
      octantInTile_pos (by simp [σ₁, hjk]) (by dsimp only [s]; exact ⟨by linarith, by linarith⟩)
  have hT₁_big : T₁.2 = q := big_of_touching_small_ne hlat hsides hp hpq hbig hS hT₁ hT₁_k.1
    (mem_closed_of_octant hδ₁_pos hoct₁)
    (mem_closedHypercube_iff.mpr fun j ↦ ⟨by linarith, by linarith⟩)
  have hT₁_i₀ := octant_lower_face_eq hlat.1 hT₁ hT hσ₁ hδ₁_pos hoct₁ i₀
    (by simp [σ₁, Ne.symm hki₀]) (by dsimp only [t0]; rw [hxi₀]; ring) fun j hji₀ ↦ by
      have := hx_all j hji₀; by_cases hjk : j = k
      · subst hjk
        exact octantInTile_neg (by simp [σ₁])
          (by dsimp only [t0]; exact ⟨by linarith, by linarith⟩)
      · exact octantInTile_pos (by simp [σ₁, hjk])
          (by dsimp only [t0]; exact ⟨by linarith, by linarith⟩)
  let y₂ : Fin n → ℝ := Function.update x k (x k + p)
  obtain ⟨T₂, hT₂, δ₂, hδ₂_pos, _, hoct₂⟩ :=
    exists_tile_covering_octant hlat.1 hp hmin y₂ (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) hp
  have hT₂_k : T₂ ≠ (s, p) ∧ T₂.1 k - T₂.2 / 2 = x k + p := by
    simpa [y₂] using octant_lower_face_eq hlat.1 hT₂ hS (fun _ ↦ Or.inl rfl) hδ₂_pos hoct₂ k rfl
      (by dsimp only [s, y₂]; rw [Function.update_self]; ring) fun j hjk ↦
        octantInTile_pos rfl (by
          dsimp only [s, y₂]; rw [Function.update_of_ne hjk]; exact ⟨by linarith, by linarith⟩)
  have hT₂_big : T₂.2 = q := big_of_touching_small_ne hlat hsides hp hpq hbig hS hT₂ hT₂_k.1
    (mem_closed_of_octant hδ₂_pos hoct₂) (update_mem_closed_small hp (by linarith) le_rfl)
  have hT₂_i₀ : T₂ ≠ (t0, q) ∧ T₂.1 i₀ - T₂.2 / 2 = q := by
    simpa [y₂, Function.update_of_ne (Ne.symm hki₀), hxi₀] using
      octant_lower_face_eq hlat.1 hT₂ hT (fun _ ↦ Or.inl rfl) hδ₂_pos hoct₂ i₀ rfl
        (by dsimp only [t0, y₂]; rw [Function.update_of_ne (Ne.symm hki₀), hxi₀]; ring)
        fun j hji₀ ↦ octantInTile_pos rfl (by
          dsimp only [t0, y₂]; have := hx_all j hji₀; by_cases hjk : j = k
          · subst hjk; rw [Function.update_self]; exact ⟨by linarith, by linarith⟩
          · rw [Function.update_of_ne hjk]; exact ⟨by linarith, by linarith⟩)
  let y : Fin n → ℝ := Function.update x i₀ (q + p)
  refine no_narrow_gap_pos hlat hsides hp hpq hbig hS k i₀ hT₁ hT₂
    (by linarith [hT₁_k.2, hT₂_k.2]) (y := y)
    (update_mem_closed_small hp (by linarith) (by linarith))
    (by dsimp only [y, s]; rw [Function.update_self, hxi₀]; ring)
    (by dsimp only [y]; rw [Function.update_of_ne hki₀]; linarith [hT₁_k.2])
    (by dsimp only [y]; rw [Function.update_of_ne hki₀]; linarith [hT₂_k.2])
    (fun j hjk ↦ by
      dsimp only [y]; by_cases hji₀ : j = i₀
      · subst hji₀; rw [Function.update_self]
        exact ⟨by linarith [hT₁_i₀.2], by linarith [hT₁_i₀.2]⟩
      · rw [Function.update_of_ne hji₀]; have hj := hoct₁ j
        rw [ite_eq_left (by simp [σ₁, hjk])] at hj; exact ⟨hj.1, by linarith⟩)
    (fun j hjk ↦ by
      dsimp only [y]; by_cases hji₀ : j = i₀
      · subst hji₀; rw [Function.update_self]
        exact ⟨by linarith [hT₂_i₀.2], by linarith [hT₂_i₀.2]⟩
      · rw [Function.update_of_ne hji₀]; have hj := hoct₂ j; rw [ite_eq_left rfl] at hj
        simp only [y₂, Function.update_of_ne hjk] at hj; exact ⟨hj.1, by linarith⟩)

private lemma lemma4_case2 {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) {x : Fin n → ℝ} {i₀ k : Fin n} (hki₀ : k ≠ i₀)
    (hT : (fun _ : Fin n ↦ q / 2, q) ∈ 𝒯) (hS : (fun j ↦ x j + p / 2, p) ∈ 𝒯)
    (hxi₀ : x i₀ = q) (hx_all : ∀ j ≠ i₀, 0 ≤ x j ∧ x j < q) (hxk_gt : q - p < x k) : False := by
  let s : Fin n → ℝ := fun j ↦ x j + p / 2
  let t0 : Fin n → ℝ := fun _ ↦ q / 2
  have hbig : ∃ c, (c, q) ∈ 𝒯 := ⟨t0, hT⟩
  have hmin := min_side_ge_p hsides hpq
  have hxk_lt : x k < q := (hx_all k hki₀).2
  let y₃ : Fin n → ℝ := Function.update x k q
  let σ₃ : Fin n → ℝ := fun j ↦ if j = i₀ then -1 else 1
  have hσ₃ : ∀ j, σ₃ j = 1 ∨ σ₃ j = -1 := fun j ↦ by dsimp only [σ₃]; split_ifs <;> simp
  obtain ⟨T₃, hT₃, δ₃, hδ₃_pos, _, hoct₃⟩ :=
    exists_tile_covering_octant hlat.1 hp hmin y₃ σ₃ hσ₃ hp
  have hT₃_i₀ : T₃ ≠ (s, p) ∧ T₃.1 i₀ + T₃.2 / 2 = q := by
    simpa [y₃, Function.update_of_ne (Ne.symm hki₀), hxi₀] using
      octant_upper_face_eq hlat.1 hT₃ hS hσ₃ hδ₃_pos hoct₃ i₀ (by simp [σ₃])
        (by dsimp only [s, y₃]; rw [Function.update_of_ne (Ne.symm hki₀), hxi₀]; ring)
        fun j hji₀ ↦ octantInTile_pos (by simp [σ₃, hji₀]) (by
          dsimp only [s, y₃]; by_cases hjk : j = k
          · subst hjk; rw [Function.update_self]; exact ⟨by linarith, by linarith⟩
          · rw [Function.update_of_ne hjk]; exact ⟨by linarith, by linarith⟩)
  have hT₃_big : T₃.2 = q := big_of_touching_small_ne hlat hsides hp hpq hbig hS hT₃ hT₃_i₀.1
    (mem_closed_of_octant hδ₃_pos hoct₃) (update_mem_closed_small hp hxk_lt.le (by linarith))
  have hT₃_k : T₃ ≠ (t0, q) ∧ T₃.1 k - T₃.2 / 2 = q := by
    simpa [y₃] using octant_lower_face_eq hlat.1 hT₃ hT hσ₃ hδ₃_pos hoct₃ k (by simp [σ₃, hki₀])
      (by dsimp only [t0, y₃]; rw [Function.update_self]; ring) fun j hjk ↦ by
        by_cases hji₀ : j = i₀
        · subst hji₀; exact octantInTile_neg (by simp [σ₃]) (by
            dsimp only [t0, y₃]; rw [Function.update_of_ne hjk, hxi₀]
            exact ⟨by linarith, by linarith⟩)
        · have := hx_all j hji₀; exact octantInTile_pos (by simp [σ₃, hji₀]) (by
            dsimp only [t0, y₃]; rw [Function.update_of_ne hjk]
            exact ⟨by linarith, by linarith⟩)
  let y₄ : Fin n → ℝ := Function.update x i₀ (q + p)
  obtain ⟨T₄, hT₄, δ₄, hδ₄_pos, _, hoct₄⟩ :=
    exists_tile_covering_octant hlat.1 hp hmin y₄ (fun _ ↦ 1) (fun _ ↦ Or.inl rfl) hp
  have hT₄_i₀ : T₄ ≠ (s, p) ∧ T₄.1 i₀ - T₄.2 / 2 = q + p := by
    simpa [y₄] using octant_lower_face_eq hlat.1 hT₄ hS (fun _ ↦ Or.inl rfl) hδ₄_pos hoct₄ i₀ rfl
      (by dsimp only [s, y₄]; rw [Function.update_self, hxi₀]; ring) fun j hji₀ ↦
        octantInTile_pos rfl
          (by dsimp only [s, y₄]; rw [Function.update_of_ne hji₀]; exact ⟨by linarith, by linarith⟩)
  have hT₄_big : T₄.2 = q := big_of_touching_small_ne hlat hsides hp hpq hbig hS hT₄ hT₄_i₀.1
    (mem_closed_of_octant hδ₄_pos hoct₄) (update_mem_closed_small hp (by linarith) (by linarith))
  have hT₄_k_oct := hoct₄ k; rw [ite_eq_left rfl] at hT₄_k_oct
  simp only [y₄, Function.update_of_ne hki₀] at hT₄_k_oct
  let wk : ℝ := T₄.1 k - T₄.2 / 2
  have hwk_ub : x k + δ₄ < wk + q := by dsimp only [wk]; linarith [hT₄_k_oct.2]
  by_cases hwk_lt : wk < x k
  · let σ : Fin n → ℝ := fun j ↦ if j = k then -1 else 1
    refine no_narrow_gap_touching_small hlat hsides hp hpq hbig hS i₀ hT hT₄
      (by dsimp only [t0]; linarith [hT₄_i₀.2]) (y := x) (σ := σ)
      (fun j ↦ by dsimp only [σ]; split_ifs <;> simp) (by simp [σ, Ne.symm hki₀])
      (mem_closedHypercube_iff.mpr fun j ↦ ⟨by linarith, by linarith⟩)
      (by dsimp only [t0]; rw [hxi₀]; linarith) (by rw [hxi₀]; linarith [hT₄_i₀.2])
      (fun j hji₀ ↦ by
        have := hx_all j hji₀; by_cases hjk : j = k
        · subst hjk
          exact octantInTile_neg (by simp [σ])
            (by dsimp only [t0]; exact ⟨by linarith, by linarith⟩)
        · exact octantInTile_pos (by simp [σ, hjk])
            (by dsimp only [t0]; exact ⟨by linarith, by linarith⟩))
      (fun j hji₀ ↦ by
        by_cases hjk : j = k
        · subst hjk
          exact octantInTile_neg (by simp [σ]) ⟨hwk_lt, by dsimp only [wk] at hwk_ub; linarith⟩
        · have hj := hoct₄ j; rw [ite_eq_left rfl] at hj
          simp only [y₄, Function.update_of_ne hji₀] at hj
          exact octantInTile_pos (by simp [σ, hjk]) ⟨hj.1, by linarith⟩)
      ⟨k, Or.inr ⟨by simp [σ], by ring⟩⟩
  · have hwk_eq : wk = x k := le_antisymm hT₄_k_oct.1 (not_lt.mp hwk_lt)
    let y : Fin n → ℝ := Function.update x k (x k + p)
    refine no_narrow_gap_pos hlat hsides hp hpq hbig hS i₀ k hT₃ hT₄
      (by linarith [hT₃_i₀.2, hT₄_i₀.2]) (y := y)
      (update_mem_closed_small hp (by linarith) le_rfl)
      (by dsimp only [y, s]; rw [Function.update_self]; ring)
      (by dsimp only [y]; rw [Function.update_of_ne (Ne.symm hki₀), hxi₀]; linarith [hT₃_i₀.2])
      (by dsimp only [y]; rw [Function.update_of_ne (Ne.symm hki₀), hxi₀]; linarith [hT₄_i₀.2])
      (fun j hji₀ ↦ by
        dsimp only [y]; by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]; exact ⟨by linarith [hT₃_k.2], by linarith [hT₃_k.2]⟩
        · rw [Function.update_of_ne hjk]; have hj := hoct₃ j
          rw [ite_eq_left (by simp [σ₃, hji₀])] at hj
          simp only [y₃, Function.update_of_ne hjk] at hj; exact ⟨hj.1, by linarith⟩)
      (fun j hji₀ ↦ by
        dsimp only [y]; by_cases hjk : j = k
        · subst hjk; rw [Function.update_self]; dsimp only [wk] at hwk_eq
          exact ⟨by linarith, by linarith⟩
        · rw [Function.update_of_ne hjk]; have hj := hoct₄ j; rw [ite_eq_left rfl] at hj
          simp only [y₄, Function.update_of_ne hji₀] at hj; exact ⟨hj.1, by linarith⟩)

/-- In a lattice hypercube tiling whose tiles all have side length `p` or `q` with `0 < p < q`,
any cube of side `p` and cube of side `q` that properly touch share a corner. -/
theorem lemma4_small_big_shareCorner {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) {s b : Fin n → ℝ}
    (hs : (s, p) ∈ 𝒯) (hb : (b, q) ∈ 𝒯) (htouch : HypercubesProperlyTouch s p b q) :
    HypercubesShareCorner s p b q := by
  obtain ⟨i₀, hi₀, hother⟩ := hypercubesProperlyTouch_iff.mp htouch
  let ε : Fin n → Bool := fun j ↦
    if j = i₀ then decide (s j - b j < 0) else decide (s j - p / 2 < b j - q / 2)
  let M : Matrix (Fin n) (Fin n) ℝ := mkSignedPerm 1 ε
  have hM : IsSignedPermMatrix M := isSignedPermMatrix_mkSignedPerm 1 ε
  let v : Fin n → ℝ := (fun _ ↦ q / 2) - M *ᵥ b
  let 𝒯' := hypercubeTilingSymmetry M v 𝒯
  have hlat' := isLatticeHypercubeTiling_symmetry hlat hM v
  have hsides' := sides_mem_hypercubeTilingSymmetry hsides M v
  have hT' : (fun _ : Fin n ↦ q / 2, q) ∈ 𝒯' :=
    ⟨(b, q), hb, Prod.ext (by dsimp only [v]; abel) rfl⟩
  let s' : Fin n → ℝ := M *ᵥ s + v
  have hS' : (s', p) ∈ 𝒯' := ⟨(s, p), hs, rfl⟩
  let x : Fin n → ℝ := fun j ↦ s' j - p / 2
  have hs'_eq : s' = fun j ↦ x j + p / 2 := by ext j; dsimp only [x]; ring
  have hs'_coord : ∀ j, s' j = q / 2 + (if ε j then -1 else 1) * (s j - b j) := fun j ↦ by
    dsimp only [s', v, M]; simp only [Pi.add_apply, Pi.sub_apply, mkSignedPerm_mulVec_apply]
    change (if ε j then -1 else 1) * s j + (q / 2 - (if ε j then -1 else 1) * b j) = _; ring
  have hxi₀ : x i₀ = q := by
    dsimp only [x]; rw [hs'_coord i₀,
      show ε i₀ = decide (s i₀ - b i₀ < 0) by dsimp only [ε]; rw [ite_eq_left rfl],
      sign_mul_decide_lt_zero, hi₀]; ring
  have hx_all : ∀ j ≠ i₀, 0 ≤ x j ∧ x j < q := fun j hji₀ ↦ by
    dsimp only [x]; rw [hs'_coord j]; have hj := abs_lt.mp (hother j hji₀)
    rw [show ε j = decide (s j - p / 2 < b j - q / 2) by dsimp only [ε]; rw [ite_eq_right hji₀]]
    rcases lt_or_ge (s j - p / 2) (b j - q / 2) with hlt | hge
    · rw [decide_eq_true hlt, ite_eq_left rfl]; exact ⟨by linarith, by linarith⟩
    · rw [decide_eq_false (not_lt.mpr hge), ite_eq_right Bool.false_ne_true]
      exact ⟨by linarith, by linarith⟩
  suffices hshare' : HypercubesShareCorner s' p (fun _ ↦ q / 2) q by
    rw [show (fun _ : Fin n ↦ q / 2) = M *ᵥ b + v by dsimp only [v]; abel] at hshare'
    rwa [hypercubesShareCorner_vadd_iff, hM.hypercubesShareCorner_iff] at hshare'
  by_cases hcorner : ∀ j ≠ i₀, x j = 0 ∨ x j = q - p
  · refine hypercubesShareCorner_iff.mpr
      ⟨fun j ↦ if j = i₀ then q else if x j = 0 then 0 else q, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [hs'_eq]; dsimp only; by_cases hji₀ : j = i₀
      · subst hji₀; rw [ite_eq_left rfl, hxi₀]; exact Or.inl (by ring)
      · rw [ite_eq_right hji₀]; rcases hcorner j hji₀ with h0 | hqp
        · rw [ite_eq_left h0, h0]; exact Or.inl (by ring)
        · rw [ite_eq_right (by linarith), hqp]; exact Or.inr (by ring)
    · dsimp only; split_ifs
      · exact Or.inr (by ring)
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)
  · exfalso; push Not at hcorner; obtain ⟨k, hki₀, hxk0, hxkqp⟩ := hcorner
    by_cases hcase1 : ∀ j ≠ i₀, x j ≤ q - p
    · exact lemma4_case1 hlat' hsides' hp hpq hki₀ hT' (hs'_eq ▸ hS') hxi₀
        (fun j hji₀ ↦ ⟨(hx_all j hji₀).1, hcase1 j hji₀⟩)
        (lt_of_le_of_ne (hx_all k hki₀).1 (Ne.symm hxk0))
        (lt_of_le_of_ne (hcase1 k hki₀) hxkqp)
    · push Not at hcase1; obtain ⟨k', hk'i₀, hxk'⟩ := hcase1
      exact lemma4_case2 hlat' hsides' hp hpq hk'i₀ hT' (hs'_eq ▸ hS') hxi₀ hx_all hxk'

/-- In a lattice hypercube tiling with side lengths in `{p, q}` (`0 < p < q`), if `(s, p) ∈ 𝒯`
and `(b, q) ∈ 𝒯` properly touch, then `|b i - s i| = (p + q) / 2` along the touching axis `i`
and `|b j - s j| = (q - p) / 2` for every `j ≠ i`. -/
theorem coords_of_small_big_properlyTouch {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) {s b : Fin n → ℝ}
    (hs : (s, p) ∈ 𝒯) (hb : (b, q) ∈ 𝒯) (htouch : HypercubesProperlyTouch s p b q) :
    ∃ i : Fin n, |b i - s i| = (p + q) / 2 ∧ ∀ j ≠ i, |b j - s j| = (q - p) / 2 := by
  obtain ⟨i, hi, hother⟩ := hypercubesProperlyTouch_iff.mp htouch
  obtain ⟨v, hvs, hvb⟩ :=
    hypercubesShareCorner_iff.mp (lemma4_small_big_shareCorner hlat hsides hp hpq hs hb htouch)
  refine ⟨i, by rw [abs_sub_comm]; exact hi, fun j hji ↦ ?_⟩
  have hj := abs_lt.mp (hother j hji)
  rcases hvs j with h1 | h1 <;> rcases hvb j with h2 | h2
  · rw [show b j - s j = (q - p) / 2 by linarith, abs_of_pos (by linarith)]
  · exfalso; linarith
  · exfalso; linarith
  · rw [show b j - s j = -((q - p) / 2) by linarith, abs_neg, abs_of_pos (by linarith)]

/-! ### Exact `2n`-facet enumeration, Lemma 5, and point-reflection symmetry -/

/-- Every one of the `2n` facets `(i, sgn)` of a small cube `(s, p) ∈ 𝒯` is properly touched by a
unique big cube `(b, q) ∈ 𝒯`. -/
theorem existsUnique_bigCube_touching_small_facet {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯)
    {s : Fin n → ℝ} (hs : (s, p) ∈ 𝒯) (i : Fin n) (sgn : Bool) :
    ∃! b : Fin n → ℝ,
      (b, q) ∈ 𝒯 ∧ HypercubesProperlyTouch s p b q ∧
        b i - s i = (if sgn then (1 : ℝ) else -1) * (p + q) / 2 := by
  let e : ℝ := if sgn then 1 else -1
  have he : e = 1 ∨ e = -1 := by cases sgn <;> simp [e]
  let y : Fin n → ℝ := fun j ↦ if j = i then s i + e * (p / 2) else s j - p / 2
  let σ : Fin n → ℝ := fun j ↦ if j = i then e else 1
  have hσ : ∀ j, σ j = 1 ∨ σ j = -1 := fun j ↦ by
    dsimp only [σ]; split_ifs
    · exact he
    · exact Or.inl rfl
  obtain ⟨T, hT, δ, hδ_pos, _, hoct⟩ :=
    exists_tile_covering_octant hlat.1 hp (min_side_ge_p hsides hpq) y σ hσ hp
  have hS_other : ∀ j ≠ i, OctantInTile y σ (s, p) j := fun j hji ↦
    octantInTile_pos (by simp [σ, hji])
      (by dsimp only [y]; rw [ite_eq_right hji]; exact ⟨le_rfl, by linarith⟩)
  have hT_face : T ≠ (s, p) ∧
      (if sgn then T.1 i - T.2 / 2 = s i + p / 2 else T.1 i + T.2 / 2 = s i - p / 2) := by
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simpa [y, e, sub_eq_add_neg] using octant_upper_face_eq hlat.1 hT hs hσ hδ_pos hoct i
        (by simp [σ, e])
        (by dsimp only [y, e]; rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]; ring) hS_other
    · simp only [↓reduceIte]
      simpa [y, e] using octant_lower_face_eq hlat.1 hT hs hσ hδ_pos hoct i (by simp [σ, e])
        (by dsimp only [y, e]; rw [ite_eq_left rfl, ite_eq_left rfl]; ring) hS_other
  have hT_big : T.2 = q := big_of_touching_small_ne hlat hsides hp hpq hbig hs hT hT_face.1
    (mem_closed_of_octant hδ_pos hoct) (mem_closedHypercube_iff.mpr fun j ↦ by
      dsimp only [y]; split_ifs with hji
      · subst hji; rcases he with h | h <;> rw [h] <;> exact ⟨by linarith, by linarith⟩
      · exact ⟨by linarith, by linarith⟩)
  have hT_mem : (T.1, q) ∈ 𝒯 := by rwa [show (T.1, q) = T from Prod.ext rfl hT_big.symm]
  have hT_i : T.1 i - s i = e * (p + q) / 2 := by
    have hf := hT_face.2; rw [hT_big] at hf
    cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte, e] at hf ⊢ <;> linarith
  have hT_touch : HypercubesProperlyTouch s p T.1 q := hypercubesProperlyTouch_iff.mpr ⟨i, by
    rw [abs_sub_comm, hT_i]; rcases he with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [neg_one_mul, neg_div, abs_neg, abs_of_pos (by linarith)],
    fun j hji ↦ by
      have hj := hoct j; rw [ite_eq_left (by simp [σ, hji])] at hj
      dsimp only [y] at hj; rw [ite_eq_right hji, hT_big] at hj
      exact abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨T.1, ⟨hT_mem, hT_touch, hT_i⟩, fun b' ⟨hb'_mem, hb'_touch, hb'_i⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨k₁, _, hother₁⟩ :=
    coords_of_small_big_properlyTouch hlat hsides hp hpq hs hT_mem hT_touch
  obtain ⟨k₂, _, hother₂⟩ :=
    coords_of_small_big_properlyTouch hlat hsides hp hpq hs hb'_mem hb'_touch
  have haxis : ∀ (c : Fin n → ℝ) (k : Fin n), c i - s i = e * (p + q) / 2 →
      (∀ j ≠ k, |c j - s j| = (q - p) / 2) → k = i := fun c k hci hco ↦ by
    by_contra hki; have := hco i (Ne.symm hki); rw [hci] at this
    rcases he with h | h <;> rw [h] at this
    · rw [one_mul, abs_of_pos (by linarith)] at this; linarith
    · rw [neg_one_mul, neg_div, abs_neg, abs_of_pos (by linarith)] at this; linarith
  rcases (haxis T.1 k₁ hT_i hother₁).symm with rfl
  rcases (haxis b' k₂ hb'_i hother₂).symm with rfl
  let w : Fin n → ℝ := fun j ↦ if j = i then s i + e * ((p + q) / 2) else s j
  have hw_mem : ∀ c : Fin n → ℝ, c i - s i = e * (p + q) / 2 →
      (∀ j ≠ i, |c j - s j| = (q - p) / 2) → w ∈ openHypercube c q := fun c hci hco ↦
    mem_openHypercube_iff.mpr fun j ↦ by
      dsimp only [w]; by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl]; exact ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hji]
        rcases (abs_eq (by linarith : 0 ≤ (q - p) / 2)).mp (hco j hji) with h | h <;>
          exact ⟨by linarith, by linarith⟩
  exact disjoint_open_of_mem hlat.1 hb'_mem hT_mem (fun h ↦ hne (congr_arg Prod.fst h)) w
    (hw_mem b' hb'_i hother₂) (hw_mem T.1 hT_i hother₁)

/-- In a lattice hypercube tiling with side lengths in `{p, q}` (`0 < p < q`), if a cube of side
`q` centered at `s + t` properly touches a cube of side `p` centered at `s`, then `(s - t, q)`
also belongs to the tiling. -/
theorem lemma5_opposite_big_cube {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) {s t : Fin n → ℝ}
    (hs : (s, p) ∈ 𝒯) (hb : (s + t, q) ∈ 𝒯) (htouch : HypercubesProperlyTouch s p (s + t) q) :
    (s - t, q) ∈ 𝒯 := by
  obtain ⟨i₀, hi₀, hother⟩ := coords_of_small_big_properlyTouch hlat hsides hp hpq hs hb htouch
  simp only [Pi.add_apply, add_sub_cancel_left] at hi₀ hother
  let ε : Fin n → Bool := fun j ↦ if j = i₀ then decide (0 < t j) else decide (t j < 0)
  let M : Matrix (Fin n) (Fin n) ℝ := mkSignedPerm 1 ε
  have hM : IsSignedPermMatrix M := isSignedPermMatrix_mkSignedPerm 1 ε
  let v : Fin n → ℝ := (fun _ ↦ p / 2) - M *ᵥ s
  let 𝒯' := hypercubeTilingSymmetry M v 𝒯
  have hlat' := isLatticeHypercubeTiling_symmetry hlat hM v
  have hsides' := sides_mem_hypercubeTilingSymmetry hsides M v
  let s' : Fin n → ℝ := fun _ ↦ p / 2
  have hS' : (s', p) ∈ 𝒯' := ⟨(s, p), hs, Prod.ext (by dsimp only [v, s']; abel) rfl⟩
  let t' : Fin n → ℝ := M *ᵥ t
  have hT' : (s' + t', q) ∈ 𝒯' := ⟨(s + t, q), hb, Prod.ext (by
    dsimp only [v, s', t']; rw [Matrix.mulVec_add]; abel) rfl⟩
  have hM_apply : ∀ j, t' j = (if ε j then -1 else 1) * t j := fun j ↦ by
    dsimp only [t', M]; rw [mkSignedPerm_mulVec_apply]; rfl
  have ht'_i₀ : t' i₀ = -(p + q) / 2 := by
    rw [hM_apply i₀, show ε i₀ = decide (0 < t i₀) by dsimp only [ε]; rw [ite_eq_left rfl],
      sign_mul_decide_gt_zero, hi₀]; ring
  have ht'_other : ∀ j ≠ i₀, t' j = (q - p) / 2 := fun j hji₀ ↦ by
    rw [hM_apply j, show ε j = decide (t j < 0) by dsimp only [ε]; rw [ite_eq_right hji₀],
      sign_mul_decide_lt_zero, hother j hji₀]
  obtain ⟨c_opp, ⟨hc_opp, htouch_opp, hi_opp⟩, _⟩ :=
    existsUnique_bigCube_touching_small_facet hlat' hsides' hp hpq ⟨s' + t', hT'⟩ hS' i₀ true
  simp only [↓reduceIte, one_mul, s'] at hi_opp
  obtain ⟨k, _, hother_opp⟩ :=
    coords_of_small_big_properlyTouch hlat' hsides' hp hpq hS' hc_opp htouch_opp
  simp only [s'] at hother_opp
  have hk_eq : k = i₀ := by
    by_contra hki; have := hother_opp i₀ (Ne.symm hki)
    rw [hi_opp, abs_of_pos (by linarith)] at this; linarith
  rcases hk_eq.symm with rfl
  have hc_other : ∀ j ≠ i₀, c_opp j - p / 2 = -((q - p) / 2) := fun j hji₀ ↦ by
    rcases (abs_eq (by linarith : 0 ≤ (q - p) / 2)).mp (hother_opp j hji₀) with hpos | hneg
    · exfalso; let y : Fin n → ℝ := fun m ↦ if m = j then p else 0
      refine no_narrow_gap_pos hlat' hsides' hp hpq ⟨s' + t', hT'⟩ hS' i₀ j hT' hc_opp
        (by dsimp only [s']; simp only [Pi.add_apply, ht'_i₀]; linarith) (y := y)
        (mem_closedHypercube_iff.mpr fun m ↦ by
          dsimp only [y, s']; split_ifs <;> exact ⟨by linarith, by linarith⟩)
        (by dsimp only [y, s']; rw [ite_eq_left rfl]; ring)
        (by dsimp only [y, s']; rw [ite_eq_right (Ne.symm hji₀)]
            simp only [Pi.add_apply, ht'_i₀]; linarith)
        (by dsimp only [y]; rw [ite_eq_right (Ne.symm hji₀)]; linarith)
        (fun m hmi₀ ↦ by
          dsimp only [y, s']; simp only [Pi.add_apply, ht'_other m hmi₀]
          split_ifs <;> exact ⟨by linarith, by linarith⟩)
        (fun m hmi₀ ↦ by
          dsimp only [y]; by_cases hmj : m = j
          · subst hmj; rw [ite_eq_left rfl]; exact ⟨by linarith, by linarith⟩
          · rw [ite_eq_right hmj]
            rcases (abs_eq (by linarith : 0 ≤ (q - p) / 2)).mp (hother_opp m hmi₀) with hm | hm <;>
              exact ⟨by linarith, by linarith⟩)
    · exact hneg
  have hc_eq : c_opp = s' - t' := by
    ext j; by_cases hji₀ : j = i₀
    · subst hji₀; simp only [Pi.sub_apply, s', ht'_i₀]; linarith
    · have := hc_other j hji₀; simp only [Pi.sub_apply, s', ht'_other j hji₀]; linarith
  rw [hc_eq] at hc_opp
  rcases hc_opp with ⟨⟨c, r⟩, hcr, hEq⟩; rcases Prod.mk.inj hEq with ⟨hc, rfl⟩
  have h1 : M *ᵥ c = M *ᵥ (s - t) := by
    dsimp only [v, s', t'] at hc; rw [Matrix.mulVec_sub]
    calc M *ᵥ c = (M *ᵥ c + ((fun _ ↦ p / 2) - M *ᵥ s)) - ((fun _ ↦ p / 2) - M *ᵥ s) := by abel
      _ = ((fun _ ↦ p / 2) - M *ᵥ t) - ((fun _ ↦ p / 2) - M *ᵥ s) := by rw [hc]
      _ = M *ᵥ s - M *ᵥ t := by abel
  have hc_val : c = s - t := by
    simpa [Matrix.mulVec_mulVec, hM.transpose_mul_eq_one] using congr_arg (Mᵀ *ᵥ ·) h1
  rwa [← hc_val]

/-- A lattice hypercube tiling with side lengths in `{p, q}` (`0 < p < q`) containing at least
one cube of side `q` is invariant under point reflection `x ↦ 2 • s - x` across the center `s`
of any cube `(s, p) ∈ 𝒯`. -/
theorem pointReflection_mem_tiling {𝒯 : Set ((Fin n → ℝ) × ℝ)} {p q : ℝ}
    (hlat : IsLatticeHypercubeTiling 𝒯) (hsides : ∀ t ∈ 𝒯, t.2 = p ∨ t.2 = q)
    (hp : 0 < p) (hpq : p < q) (hbig : ∃ c, (c, q) ∈ 𝒯)
    {s : Fin n → ℝ} (hs : (s, p) ∈ 𝒯) {u : (Fin n → ℝ) × ℝ} (hu : u ∈ 𝒯) :
    (2 • s - u.1, u.2) ∈ 𝒯 := by
  by_cases hn0 : n = 0
  · subst hn0; rwa [show 2 • s - u.1 = u.1 from Subsingleton.elim _ _]
  · rcases hsides u hu with hup | huq
    · have hu' : (u.1, p) ∈ 𝒯 := by rwa [show (u.1, p) = u from Prod.ext rfl hup.symm]
      have hsub := lattice_sub_translate_mem hlat hs hu' hs
      rw [show s - (u.1 - s) = 2 • s - u.1 by rw [two_nsmul]; abel] at hsub; rwa [hup]
    · obtain ⟨b, ⟨hb, htouch, _⟩, _⟩ := existsUnique_bigCube_touching_small_facet hlat hsides hp
        hpq hbig hs ⟨0, Nat.pos_of_ne_zero hn0⟩ true
      have hopp := lemma5_opposite_big_cube hlat hsides hp hpq hs
        (show (s + (b - s), q) ∈ 𝒯 by simpa using hb)
        (show HypercubesProperlyTouch s p (s + (b - s)) q by simpa using htouch)
      have hu' : (u.1, q) ∈ 𝒯 := by rwa [show (u.1, q) = u from Prod.ext rfl huq.symm]
      have hsub := lattice_sub_translate_mem hlat hb hu' hopp
      rw [show s - (b - s) - (u.1 - b) = 2 • s - u.1 by rw [two_nsmul]; abel] at hsub; rwa [huq]

end Papers.arxiv_2204_11529
