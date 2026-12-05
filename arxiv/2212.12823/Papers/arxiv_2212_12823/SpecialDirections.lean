module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabor Somlai, "A new proof of R\'edei's
   theorem on the number of directions", arXiv:2212.12823 (v1),
   https://arxiv.org/abs/2212.12823. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_12823.AffineDirections
public import Mathlib.Algebra.Field.ZMod

import PaperLib.FieldTheory.FiniteDirection.Defs
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Special Directions, Collinearity, and Plane Witnesses

This module formalizes `k`-special projective directions `specialDirs F k A`, vertical projection
counts `verticalProjCount A i`, affine equivariance of special directions, the characterization of
collinearity via direction counts, and concrete `ZMod 5` plane witnesses for Gábor Somlai,
*A new proof of Rédei's theorem on the number of directions*
(`main.tex`, `arXiv:2212.12823`).

## Main declarations

* `Papers.arxiv_2212_12823.IsSpecialDir`,
  `Papers.arxiv_2212_12823.isSpecialDir_def`,
  `Papers.arxiv_2212_12823.isSpecialDir_iff`,
  `Papers.arxiv_2212_12823.specialDirs`,
  `Papers.arxiv_2212_12823.specialDirs_def`,
  `Papers.arxiv_2212_12823.mem_specialDirs_iff`,
  `Papers.arxiv_2212_12823.specialDirs_image_affineEquiv`,
  `Papers.arxiv_2212_12823.ncard_specialDirs_image_affineEquiv`:
  `k`-special projective directions and their invariance under affine equivalences.
* `Papers.arxiv_2212_12823.verticalProjCount`,
  `Papers.arxiv_2212_12823.verticalProjCount_def`,
  `Papers.arxiv_2212_12823.verticalProjCount_eq_line_ncard`,
  `Papers.arxiv_2212_12823.sum_verticalProjCount`,
  `Papers.arxiv_2212_12823.verticalProjCount_le_card`,
  `Papers.arxiv_2212_12823.notMem_specialDirs_slopeDir_iff`,
  `Papers.arxiv_2212_12823.verticalDir_mem_specialDirs_of_verticalProjCount_ne`,
  `Papers.arxiv_2212_12823.specialDirs_one_eq_projDirs`:
  vertical fiber counts, line-intersection criteria, and coincidence of `1`-special directions
  with `Papers.arxiv_2212_12823.projDirs` when `A.ncard = Nat.card F`.
* `Papers.arxiv_2212_12823.collinear_iff_exists_affineSubspace_finrank_eq_one`,
  `Papers.arxiv_2212_12823.affineLine_ncard_eq_natCard`,
  `Papers.arxiv_2212_12823.eq_affineLine_iff_collinear`,
  `Papers.arxiv_2212_12823.two_le_ncard_projDirs_of_not_collinear`,
  `Papers.arxiv_2212_12823.ncard_projDirs_le_one_iff_collinear`,
  `Papers.arxiv_2212_12823.collinear_of_ncard_eq_two`:
  affine lines, collinearity, and direction-count lower bounds.
* `Papers.arxiv_2212_12823.ncard_range_zmod`,
  `Papers.arxiv_2212_12823.ncard_eq_finset_card`:
  finite cardinality helpers for `ZMod p` ranges and `Finset` membership equivalences.
* `Papers.arxiv_2212_12823.witness_line_zmod_five`,
  `Papers.arxiv_2212_12823.witness_parabola_zmod_five`:
  concrete line and parabola witnesses over `ZMod 5`.

## Source correspondence

* `main.tex` (`arXiv:2212.12823`):
  * Section 2 (`\label{lem:kissomlai}`, lines 281–285): `Papers.arxiv_2212_12823.IsSpecialDir`,
    `Papers.arxiv_2212_12823.specialDirs`, `Papers.arxiv_2212_12823.verticalProjCount`, and
    `Papers.arxiv_2212_12823.specialDirs_one_eq_projDirs`.
  * Section 3 (`\label{thm:redei}`, lines 357–362):
    `Papers.arxiv_2212_12823.collinear_iff_exists_affineSubspace_finrank_eq_one`,
    `Papers.arxiv_2212_12823.eq_affineLine_iff_collinear`,
    `Papers.arxiv_2212_12823.ncard_projDirs_le_one_iff_collinear`, and
    `Papers.arxiv_2212_12823.two_le_ncard_projDirs_of_not_collinear`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_12823

open FiniteField
open scoped LinearAlgebra.Projectivization

/-! ### 1. Cardinality Helpers -/

section CardinalityHelpers

/-- The cardinality of the range of an injective map `f : ZMod p → α` equals `p`. -/
theorem ncard_range_zmod {α : Type*} {p : ℕ} {f : ZMod p → α} (hf : Function.Injective f) :
    (Set.range f).ncard = p := by
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_zmod]

/-- If a set `S : Set α` has the same membership as a finite set `F : Finset α`, then
`S.ncard = F.card`. -/
theorem ncard_eq_finset_card {α : Type*} {S : Set α} {F : Finset α}
    (h : ∀ x : α, x ∈ S ↔ x ∈ F) : S.ncard = F.card := by
  rw [Set.ext h, Set.ncard_coe_finset]

end CardinalityHelpers

/-! ### 2. Special Directions and Vertical Projection Counts -/

section SpecialDirs

/-- A direction `d : ℙ F (F × F)` is `k`-special for `A : Set (F × F)` if some affine line with
direction `d.submodule` intersects `A` in a number of points different from `k`. -/
def IsSpecialDir (F : Type*) [Field F] (k : ℕ) (A : Set (F × F)) (d : ℙ F (F × F)) : Prop :=
  ∃ L : AffineSubspace F (F × F),
    L.direction = d.submodule ∧ (A ∩ (L : Set (F × F))).ncard ≠ k

/-- Definitional unfolding of `Papers.arxiv_2212_12823.IsSpecialDir`. -/
theorem isSpecialDir_def (F : Type*) [Field F] (k : ℕ) (A : Set (F × F)) (d : ℙ F (F × F)) :
    IsSpecialDir F k A d =
      ∃ L : AffineSubspace F (F × F),
        L.direction = d.submodule ∧ (A ∩ (L : Set (F × F))).ncard ≠ k :=
  rfl

@[simp, grind =]
theorem isSpecialDir_iff {F : Type*} [Field F] {k : ℕ} {A : Set (F × F)} {d : ℙ F (F × F)} :
    IsSpecialDir F k A d ↔
      ∃ L : AffineSubspace F (F × F),
        L.direction = d.submodule ∧ (A ∩ (L : Set (F × F))).ncard ≠ k :=
  Iff.rfl

/-- The set of `k`-special projective directions of `A : Set (F × F)`. -/
def specialDirs (F : Type*) [Field F] (k : ℕ) (A : Set (F × F)) : Set (ℙ F (F × F)) :=
  {d | IsSpecialDir F k A d}

/-- Definitional unfolding of `Papers.arxiv_2212_12823.specialDirs`. -/
theorem specialDirs_def (F : Type*) [Field F] (k : ℕ) (A : Set (F × F)) :
    specialDirs F k A = {d | IsSpecialDir F k A d} :=
  rfl

@[simp, grind =]
theorem mem_specialDirs_iff {F : Type*} [Field F] {k : ℕ} {A : Set (F × F)} {d : ℙ F (F × F)} :
    d ∈ specialDirs F k A ↔ IsSpecialDir F k A d :=
  Iff.rfl

/-- Helper lemma: an affine equivalence transports intersection cardinalities with affine
subspaces of matching direction. -/
private lemma isSpecialDir_image_affineEquiv_iff {F : Type*} [Field F] (k : ℕ)
    (e : (F × F) ≃ᵃ[F] (F × F)) (A : Set (F × F)) (d : ℙ F (F × F)) :
    IsSpecialDir F k (e '' A) (affineProjDirEquiv e d) ↔ IsSpecialDir F k A d := by
  constructor
  · rintro ⟨L, hLdir, hLcard⟩
    refine ⟨L.map e.symm.toAffineMap, ?_, ?_⟩
    · rw [AffineSubspace.map_direction, AffineEquiv.coe_linear, hLdir,
        affineProjDirEquiv_submodule, ← Submodule.map_comp]
      have hcomp : e.symm.linear.toLinearMap.comp e.linear.toLinearMap = LinearMap.id :=
        LinearMap.ext fun p ↦ by simp
      rw [hcomp, Submodule.map_id]
    · have himg : (e '' A) ∩ (L : Set (F × F)) =
          e '' (A ∩ ((L.map e.symm.toAffineMap : AffineSubspace F (F × F)) : Set (F × F))) := by
        rw [AffineSubspace.coe_map, AffineEquiv.coe_coe, Set.image_inter e.injective]
        congr 1
        ext p
        constructor
        · intro hp
          exact ⟨e.symm p, ⟨p, hp, rfl⟩, e.apply_symm_apply p⟩
        · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
          simpa using hq
      rw [himg, Set.ncard_image_of_injective _ e.injective] at hLcard
      exact hLcard
  · rintro ⟨L, hLdir, hLcard⟩
    refine ⟨L.map e.toAffineMap, ?_, ?_⟩
    · rw [AffineSubspace.map_direction, AffineEquiv.coe_linear, hLdir,
        affineProjDirEquiv_submodule]
    · have himg : (e '' A) ∩ ((L.map e.toAffineMap : AffineSubspace F (F × F)) : Set (F × F)) =
          e '' (A ∩ (L : Set (F × F))) := by
        rw [AffineSubspace.coe_map, AffineEquiv.coe_coe, Set.image_inter e.injective]
      rw [himg, Set.ncard_image_of_injective _ e.injective]
      exact hLcard

/-- `Papers.arxiv_2212_12823.specialDirs` transforms equivariantly under affine
equivalences. -/
theorem specialDirs_image_affineEquiv {F : Type*} [Field F] (k : ℕ)
    (e : (F × F) ≃ᵃ[F] (F × F)) (A : Set (F × F)) :
    specialDirs F k (e '' A) = affineProjDirEquiv e '' specialDirs F k A := by
  ext d
  rw [mem_specialDirs_iff, Set.mem_image]
  constructor
  · intro hd
    refine ⟨(affineProjDirEquiv e).symm d, ?_, (affineProjDirEquiv e).apply_symm_apply d⟩
    rw [mem_specialDirs_iff,
      ← isSpecialDir_image_affineEquiv_iff k e A ((affineProjDirEquiv e).symm d),
      (affineProjDirEquiv e).apply_symm_apply]
    exact hd
  · rintro ⟨d₀, hd₀, rfl⟩
    exact (isSpecialDir_image_affineEquiv_iff k e A d₀).mpr hd₀

/-- The number of `k`-special directions is invariant under affine equivalences. -/
theorem ncard_specialDirs_image_affineEquiv {F : Type*} [Field F] (k : ℕ)
    (e : (F × F) ≃ᵃ[F] (F × F)) (A : Set (F × F)) :
    (specialDirs F k (e '' A)).ncard = (specialDirs F k A).ncard := by
  rw [specialDirs_image_affineEquiv,
    Set.ncard_image_of_injective _ (affineProjDirEquiv e).injective]

/-- The vertical projection count `verticalProjCount A i` is the number of points `(i, j) ∈ A`
with first coordinate `i`. -/
noncomputable def verticalProjCount {F : Type*} (A : Set (F × F)) (i : F) : ℕ :=
  {j : F | (i, j) ∈ A}.ncard

/-- Definitional unfolding of `Papers.arxiv_2212_12823.verticalProjCount`. -/
theorem verticalProjCount_def {F : Type*} (A : Set (F × F)) (i : F) :
    verticalProjCount A i = {j : F | (i, j) ∈ A}.ncard := rfl

/-- `verticalProjCount A i` equals the cardinality of the intersection of `A` with the vertical
line through `(i, 0)`. -/
theorem verticalProjCount_eq_line_ncard {F : Type*} [Field F] (A : Set (F × F)) (i : F) :
    verticalProjCount A i =
      (A ∩ (AffineSubspace.mk' (i, (0 : F)) (verticalDir F).submodule : Set (F × F))).ncard := by
  have himg : (fun j : F ↦ (i, j)) '' {j : F | (i, j) ∈ A} =
      A ∩ (AffineSubspace.mk' (i, (0 : F)) (verticalDir F).submodule : Set (F × F)) := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
      AffineSubspace.mem_mk', vsub_eq_sub, mem_submodule_verticalDir_iff, Prod.fst_sub, sub_eq_zero]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, rfl⟩
    · rintro ⟨hp, hp1⟩
      have hp' : (i, p.2) ∈ A := by
        rw [← hp1]
        exact hp
      exact ⟨p.2, hp', Prod.ext hp1.symm rfl⟩
  rw [verticalProjCount_def, ← himg, Set.ncard_image_of_injective]
  intro j₁ j₂ hj
  exact congrArg Prod.snd hj

/-- For a finite type `F`, the vertical projection counts sum to `A.ncard`. -/
theorem sum_verticalProjCount {F : Type*} [Fintype F] (A : Set (F × F)) :
    ∑ i : F, verticalProjCount A i = A.ncard := by
  classical
  have hterm : ∀ i : F, verticalProjCount A i =
      (Finset.univ.filter fun p : F × F ↦ p ∈ A ∧ p.1 = i).card := by
    intro i
    rw [verticalProjCount_def, ← Set.ncard_coe_finset]
    have himg : (fun j : F ↦ (i, j)) '' ({j : F | (i, j) ∈ A} : Set F) =
        ((Finset.univ.filter fun p : F × F ↦ p ∈ A ∧ p.1 = i : Finset (F × F)) : Set (F × F)) := by
      ext p
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj, rfl⟩
      · rintro ⟨hp, hp1⟩
        have hp' : (i, p.2) ∈ A := by
          rw [← hp1]
          exact hp
        exact ⟨p.2, hp', Prod.ext hp1.symm rfl⟩
    rw [← himg, Set.ncard_image_of_injective]
    intro j₁ j₂ hj
    exact congrArg Prod.snd hj
  simp_rw [hterm]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion
        (fun i : F ↦ Finset.univ.filter fun p : F × F ↦ p ∈ A ∧ p.1 = i) =
        Finset.univ.filter (fun p : F × F ↦ p ∈ A) := by
      ext p
      simp
    rw [huniv, ← Set.ncard_coe_finset]
    congr 1
    ext p
    simp
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.2.symm.trans hp₂.2)

/-- For a finite type `F`, `verticalProjCount A i ≤ Nat.card F`. -/
theorem verticalProjCount_le_card {F : Type*} [Finite F] (A : Set (F × F)) (i : F) :
    verticalProjCount A i ≤ Nat.card F := by
  rw [verticalProjCount_def, ← Set.ncard_univ F]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- A non-vertical direction `slopeDir F m` is NOT `k`-special for `A` if and only if every line
of slope `m` meets `A` in exactly `k` points. -/
theorem notMem_specialDirs_slopeDir_iff {F : Type*} [Field F] (k : ℕ) (A : Set (F × F)) (m : F) :
    slopeDir F m ∉ specialDirs F k A ↔ ∀ c : F, {ab ∈ A | ab.1 * m - ab.2 = c}.ncard = k := by
  rw [mem_specialDirs_iff, isSpecialDir_iff]
  push Not
  constructor
  · intro h c
    have hL := h (AffineSubspace.mk' (0, -c) (slopeDir F m).submodule)
      (AffineSubspace.direction_mk' _ _)
    rw [← hL]
    congr 1
    ext ab
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
      vsub_eq_sub, mem_submodule_slopeDir_iff, Prod.snd_sub, Prod.fst_sub, sub_zero, sub_neg_eq_add]
    refine and_congr_right fun _ ↦ ?_
    constructor <;> intro heq <;> linear_combination -heq
  · intro h L hLdir
    have hne : L ≠ ⊥ := by
      intro hbot
      rw [hbot, AffineSubspace.direction_bot] at hLdir
      have hrank := congrArg (fun S : Submodule F (F × F) ↦ Module.finrank F S) hLdir
      rw [finrank_bot, Projectivization.finrank_submodule] at hrank
      omega
    obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot L).mpr hne
    have hLeq : L = AffineSubspace.mk' p₀ (slopeDir F m).submodule := by
      rw [← hLdir]
      exact (AffineSubspace.mk'_eq hp₀).symm
    rw [hLeq]
    have hset : A ∩ (AffineSubspace.mk' p₀ (slopeDir F m).submodule : Set (F × F)) =
        {ab ∈ A | ab.1 * m - ab.2 = p₀.1 * m - p₀.2} := by
      ext ab
      simp only [Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        mem_submodule_slopeDir_iff, Prod.snd_sub, Prod.fst_sub, Set.mem_ofPred_eq]
      refine and_congr_right fun _ ↦ ?_
      constructor <;> intro heq <;> linear_combination -heq
    rw [hset]
    exact h (p₀.1 * m - p₀.2)

/-- If two vertical fibers of `A` have different cardinalities, then `verticalDir F` is
`k`-special for `A` for every `k : ℕ`. -/
theorem verticalDir_mem_specialDirs_of_verticalProjCount_ne {F : Type*} [Field F] {k : ℕ}
    {A : Set (F × F)} {i₁ i₂ : F} (h : verticalProjCount A i₁ ≠ verticalProjCount A i₂) :
    verticalDir F ∈ specialDirs F k A := by
  rw [mem_specialDirs_iff, isSpecialDir_iff]
  by_cases hk : verticalProjCount A i₁ = k
  · refine ⟨AffineSubspace.mk' (i₂, (0 : F)) (verticalDir F).submodule,
      AffineSubspace.direction_mk' _ _, ?_⟩
    rw [← verticalProjCount_eq_line_ncard]
    intro hk2
    exact h (hk.trans hk2.symm)
  · refine ⟨AffineSubspace.mk' (i₁, (0 : F)) (verticalDir F).submodule,
      AffineSubspace.direction_mk' _ _, ?_⟩
    rw [← verticalProjCount_eq_line_ncard]
    exact hk

/-- Over a finite field `F`, for any subset `A ⊆ F × F` of cardinality `Nat.card F`, the
`1`-special directions of `A` coincide with the determined directions `projDirs F A`. -/
theorem specialDirs_one_eq_projDirs {F : Type*} [Field F] [Finite F] {A : Set (F × F)}
    (hA : A.ncard = Nat.card F) :
    specialDirs F 1 A = projDirs F A := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro d hd
    by_contra hdnot
    obtain ⟨e, he⟩ := exists_affineEquiv_map_eq_verticalDir d
    let B : Set (F × F) := e '' A
    have hB : B.ncard = Nat.card F := by
      simpa [B, Set.ncard_image_of_injective _ e.injective] using hA
    have hBvspec : verticalDir F ∈ specialDirs F 1 B := by
      rw [← he, specialDirs_image_affineEquiv]
      exact Set.mem_image_of_mem _ hd
    have hBvnot : verticalDir F ∉ projDirs F B := by
      intro hmem
      rw [projDirs_image_affineEquiv, ← he, (affineProjDirEquiv e).injective.mem_set_image] at hmem
      exact hdnot hmem
    have hle1 : ∀ i : F, verticalProjCount B i ≤ 1 := by
      intro i
      by_contra hgt
      have h2 : 1 < ({j : F | (i, j) ∈ B}).ncard := by
        rw [← verticalProjCount_def]
        omega
      obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp h2
      apply hBvnot
      rw [verticalDir_mem_projDirs_iff]
      exact ⟨(i, j₁), hj₁, (i, j₂), hj₂, rfl, hjne⟩
    rw [mem_specialDirs_iff, isSpecialDir_iff] at hBvspec
    obtain ⟨L, hLdir, hLne⟩ := hBvspec
    have hLbot : L ≠ ⊥ := by
      intro hbot
      rw [hbot, AffineSubspace.direction_bot] at hLdir
      have hrank := congrArg (fun S : Submodule F (F × F) ↦ Module.finrank F S) hLdir
      rw [finrank_bot, Projectivization.finrank_submodule] at hrank
      omega
    obtain ⟨⟨i₀, j₀⟩, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot L).mpr hLbot
    have hLeq : L = AffineSubspace.mk' (i₀, (0 : F)) (verticalDir F).submodule := by
      have hsub : (i₀, j₀) -ᵥ (i₀, (0 : F)) ∈ (verticalDir F).submodule := by
        rw [vsub_eq_sub, mem_submodule_verticalDir_iff, Prod.fst_sub, sub_self]
      rw [← AffineSubspace.mk'_eq hp₀, hLdir, AffineSubspace.mk'_eq_mk'_iff]
      exact hsub
    rw [hLeq, ← verticalProjCount_eq_line_ncard] at hLne
    have h0 : verticalProjCount B i₀ = 0 := by
      have hle := hle1 i₀
      omega
    let _ := Fintype.ofFinite F
    have hsum : ∑ i : F, verticalProjCount B i = Fintype.card F := by
      rw [sum_verticalProjCount, hB, Nat.card_eq_fintype_card]
    have hsum_le : ∑ i : F, verticalProjCount B i ≤ Fintype.card F - 1 := by
      calc ∑ i : F, verticalProjCount B i
          = verticalProjCount B i₀ + ∑ i ∈ Finset.univ.erase i₀, verticalProjCount B i := by
              rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        _ = ∑ i ∈ Finset.univ.erase i₀, verticalProjCount B i := by rw [h0, zero_add]
        _ ≤ ∑ _i ∈ Finset.univ.erase i₀, 1 := Finset.sum_le_sum fun i _ ↦ hle1 i
        _ = (Finset.univ.erase i₀).card := by simp
        _ = Fintype.card F - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ]
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    omega
  · intro d hd
    rw [mem_projDirs_iff_submodule] at hd
    obtain ⟨u, hu, v, hv, huv, hmem⟩ := hd
    rw [mem_specialDirs_iff, isSpecialDir_iff]
    refine ⟨AffineSubspace.mk' v d.submodule, AffineSubspace.direction_mk' _ _, ?_⟩
    have hsub : ({u, v} : Set (F × F)) ⊆ A ∩ (AffineSubspace.mk' v d.submodule : Set (F × F)) := by
      intro w hw
      rcases hw with hw | hw
      · rw [hw]
        exact ⟨hu, hmem⟩
      · rw [hw]
        exact ⟨hv, AffineSubspace.self_mem_mk' v d.submodule⟩
    have hle : 2 ≤ (A ∩ (AffineSubspace.mk' v d.submodule : Set (F × F))).ncard := by
      rw [← Set.ncard_pair huv]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    omega

end SpecialDirs

/-! ### 3. Affine Lines, Collinearity, and Direction-Count Lower Bounds -/

section Collinearity

/-- A subset `H ⊆ F × F` is collinear if and only if it is contained in an affine subspace of
direction dimension `1`. -/
theorem collinear_iff_exists_affineSubspace_finrank_eq_one {F : Type*} [Field F]
    (H : Set (F × F)) :
    Collinear F H ↔
      ∃ L : AffineSubspace F (F × F), Module.finrank F L.direction = 1 ∧ H ⊆ (L : Set (F × F)) := by
  constructor
  · intro hcol
    rcases H.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · refine ⟨AffineSubspace.mk' (0 : F × F) (verticalDir F).submodule, ?_, Set.empty_subset _⟩
      rw [AffineSubspace.direction_mk', Projectivization.finrank_submodule]
    · rw [collinear_iff_of_mem hp₀] at hcol
      obtain ⟨v, hv⟩ := hcol
      by_cases hv0 : v = 0
      · subst hv0
        refine ⟨AffineSubspace.mk' p₀ (verticalDir F).submodule, ?_, fun p hp ↦ ?_⟩
        · rw [AffineSubspace.direction_mk', Projectivization.finrank_submodule]
        · obtain ⟨r, rfl⟩ := hv p hp
          simp
      · refine ⟨AffineSubspace.mk' p₀ (F ∙ v), ?_, fun p hp ↦ ?_⟩
        · rw [AffineSubspace.direction_mk', finrank_span_singleton hv0]
        · obtain ⟨r, rfl⟩ := hv p hp
          rw [SetLike.mem_coe, AffineSubspace.mem_mk', vadd_vsub, Submodule.mem_span_singleton]
          exact ⟨r, rfl⟩
  · rintro ⟨L, hL, hsub⟩
    have hfinL : FiniteDimensional F L.direction :=
      FiniteDimensional.of_finrank_pos (by omega)
    have hle : vectorSpan F H ≤ L.direction := by
      rw [AffineSubspace.direction_eq_vectorSpan]
      exact vectorSpan_mono F hsub
    have hfinH : FiniteDimensional F (vectorSpan F H) := Submodule.finiteDimensional_of_le hle
    rw [collinear_iff_finrank_le_one]
    exact (Submodule.finrank_mono hle).trans_eq hL

/-- Any affine line in `F × F` (an affine subspace whose direction has `finrank = 1`) has
cardinality `Nat.card F`. -/
theorem affineLine_ncard_eq_natCard {F : Type*} [Field F]
    {L : AffineSubspace F (F × F)} (hL : Module.finrank F L.direction = 1) :
    (L : Set (F × F)).ncard = Nat.card F := by
  have hLne : L ≠ ⊥ := by
    intro hbot
    rw [hbot, AffineSubspace.direction_bot, finrank_bot] at hL
    omega
  obtain ⟨p₀, hp₀⟩ := (AffineSubspace.nonempty_iff_ne_bot L).mpr hLne
  let e : (L : Set (F × F)) ≃ L.direction :=
    { toFun := fun p ↦ ⟨p.1 -ᵥ p₀, AffineSubspace.vsub_mem_direction p.2 hp₀⟩
      invFun := fun v ↦ ⟨v.1 +ᵥ p₀, AffineSubspace.vadd_mem_of_mem_direction v.2 hp₀⟩
      left_inv := fun p ↦ Subtype.ext (vsub_vadd p.1 p₀)
      right_inv := fun v ↦ Subtype.ext (vadd_vsub v.1 p₀) }
  have hfin : FiniteDimensional F L.direction := FiniteDimensional.of_finrank_pos (by omega)
  rw [← Nat.card_coe_set_eq (L : Set (F × F)), Nat.card_congr e,
    Module.natCard_eq_pow_finrank (K := F) (V := L.direction), hL, pow_one]

/-- Over a finite field `F`, a subset `H ⊆ F × F` of cardinality `Nat.card F` is an affine line
if and only if `Collinear F H`. -/
theorem eq_affineLine_iff_collinear {F : Type*} [Field F] [Finite F] {H : Set (F × F)}
    (hcard : H.ncard = Nat.card F) :
    (∃ L : AffineSubspace F (F × F),
        Module.finrank F L.direction = 1 ∧ H = (L : Set (F × F))) ↔
      Collinear F H := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    rw [collinear_iff_exists_affineSubspace_finrank_eq_one]
    exact ⟨L, hL, Set.Subset.rfl⟩
  · intro hcol
    rw [collinear_iff_exists_affineSubspace_finrank_eq_one] at hcol
    obtain ⟨L, hL, hsub⟩ := hcol
    refine ⟨L, hL, ?_⟩
    have hLcard : (L : Set (F × F)).ncard = Nat.card F := affineLine_ncard_eq_natCard hL
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)

/-- Over a finite field `F`, a non-collinear set `H ⊆ F × F` determines at least `2` projective
directions. -/
theorem two_le_ncard_projDirs_of_not_collinear {F : Type*} [Field F] [Finite F]
    {H : Set (F × F)} (h : ¬ Collinear F H) :
    2 ≤ (projDirs F H).ncard := by
  have hne : H.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    exact h (collinear_empty F (F × F))
  obtain ⟨p₁, hp₁⟩ := hne
  have hnot_sub : ¬ H ⊆ {p₁} := by
    intro hsub
    exact h ((collinear_singleton F p₁).subset hsub)
  obtain ⟨p₂, hp₂, hp₂₁⟩ := Set.not_subset.mp hnot_sub
  rw [Set.mem_singleton_iff] at hp₂₁
  have hnot_col := h
  rw [collinear_iff_of_mem hp₁] at hnot_col
  push Not at hnot_col
  obtain ⟨p₃, hp₃, hp₃_not⟩ := hnot_col (p₂ -ᵥ p₁)
  have hp₃₁ : p₃ ≠ p₁ := by
    intro h31
    exact hp₃_not 0 (by simp [h31])
  let d₁ : ℙ F (F × F) := Projectivization.mk F (p₂ - p₁) (sub_ne_zero.mpr hp₂₁)
  let d₂ : ℙ F (F × F) := Projectivization.mk F (p₃ - p₁) (sub_ne_zero.mpr hp₃₁)
  have hd₁ : d₁ ∈ projDirs F H := by
    rw [mem_projDirs_iff]
    exact ⟨p₂, hp₂, p₁, hp₁, hp₂₁, rfl⟩
  have hd₂ : d₂ ∈ projDirs F H := by
    rw [mem_projDirs_iff]
    exact ⟨p₃, hp₃, p₁, hp₁, hp₃₁, rfl⟩
  have hd₁₂ : d₁ ≠ d₂ := by
    intro heq
    rw [Projectivization.mk_eq_mk_iff'] at heq
    obtain ⟨r, hr⟩ := heq
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hr
      exact sub_ne_zero.mpr hp₂₁ hr.symm
    have hr' : r • (p₃ -ᵥ p₁) = p₂ -ᵥ p₁ := hr
    have hsub : p₃ -ᵥ p₁ = r⁻¹ • (p₂ -ᵥ p₁) := by
      rw [← hr', smul_smul, inv_mul_cancel₀ hr0, one_smul]
    exact hp₃_not r⁻¹ (by rw [← hsub, vsub_vadd])
  have hpair_sub : ({d₁, d₂} : Set (ℙ F (F × F))) ⊆ projDirs F H := by
    intro d hd
    rcases hd with rfl | rfl
    · exact hd₁
    · exact hd₂
  rw [← Set.ncard_pair hd₁₂]
  exact Set.ncard_le_ncard hpair_sub (Set.toFinite _)

/-- Over a finite field `F`, `H ⊆ F × F` determines at most `1` projective direction if and only
if `H` is collinear. -/
theorem ncard_projDirs_le_one_iff_collinear {F : Type*} [Field F] [Finite F]
    (H : Set (F × F)) :
    (projDirs F H).ncard ≤ 1 ↔ Collinear F H := by
  constructor
  · intro hle
    by_contra hnot
    have h2 := two_le_ncard_projDirs_of_not_collinear hnot
    omega
  · intro hcol
    by_cases hsub : H.Subsingleton
    · have hempty : projDirs F H = ∅ := by
        ext d
        simp only [mem_projDirs_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨u, hu, v, hv, huv, _⟩
        exact huv (hsub hu hv)
      rw [hempty, Set.ncard_empty]
      exact zero_le_one
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁₂⟩ := hsub
      let d₀ : ℙ F (F × F) := Projectivization.mk F (p₁ - p₂) (sub_ne_zero.mpr hp₁₂)
      have hsubset : projDirs F H ⊆ {d₀} := by
        intro d hd
        rw [mem_projDirs_iff] at hd
        obtain ⟨u, hu, v, hv, huv, rfl⟩ := hd
        rw [Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff']
        rw [collinear_iff_of_mem hp₁] at hcol
        obtain ⟨w, hw⟩ := hcol
        obtain ⟨r₂, hr₂⟩ := hw p₂ hp₂
        obtain ⟨ru, hru⟩ := hw u hu
        obtain ⟨rv, hrv⟩ := hw v hv
        have hr₂0 : r₂ ≠ 0 := by
          intro h0
          apply hp₁₂
          rw [hr₂, h0, zero_smul, zero_vadd]
        have h12 : p₁ - p₂ = (-r₂) • w := by
          rw [hr₂, vadd_eq_add, neg_smul]
          abel
        have huv_eq : u - v = (ru - rv) • w := by
          rw [hru, hrv, vadd_eq_add, vadd_eq_add, sub_smul]
          abel
        refine ⟨(ru - rv) / (-r₂), ?_⟩
        rw [h12, huv_eq, smul_smul, div_mul_cancel₀ _ (neg_ne_zero.mpr hr₂0)]
      calc (projDirs F H).ncard ≤ ({d₀} : Set (ℙ F (F × F))).ncard :=
            Set.ncard_le_ncard hsubset (Set.toFinite _)
        _ = 1 := Set.ncard_singleton d₀

/-- Any 2-element subset of `F × F` is collinear. -/
theorem collinear_of_ncard_eq_two {F : Type*} [Field F] {H : Set (F × F)} (h : H.ncard = 2) :
    Collinear F H := by
  obtain ⟨x, y, _, rfl⟩ := Set.ncard_eq_two.mp h
  exact collinear_pair F x y

end Collinearity

/-! ### 4. Concrete Witnesses on `ZMod 5` -/

section Witnesses

/-- Local primality witness `Nat.Prime 5` for concrete `ZMod 5` witnesses in this section. -/
@[local instance]
private lemma fact_prime_five_affine : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Positive witness on `ZMod 5`: the horizontal line `{(i, 0) | i : ZMod 5}` is collinear and
determines a single direction `slopeDir (ZMod 5) 0`, which coincides with its `1`-special
directions. -/
theorem witness_line_zmod_five :
    (@projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
      (Set.range fun i : ZMod 5 ↦ (i, (0 : ZMod 5)))).ncard = 1 ∧
      @Collinear (ZMod 5) _ _ (@ZMod.instField 5 ⟨Nat.prime_five⟩).toDivisionRing _ _ _
        (Set.range fun i : ZMod 5 ↦ (i, (0 : ZMod 5))) ∧
      @specialDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩) 1
          (Set.range fun i : ZMod 5 ↦ (i, (0 : ZMod 5))) =
        {@slopeDir (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩) 0} := by
  have hproj : projDirs (ZMod 5) (Set.range fun i : ZMod 5 ↦ (i, (0 : ZMod 5))) =
      {slopeDir (ZMod 5) 0} := by
    rw [projDirs_graph_eq (fun _ : ZMod 5 ↦ (0 : ZMod 5)), directionSet_const, Set.image_singleton]
  have hcard : (Set.range fun i : ZMod 5 ↦ (i, (0 : ZMod 5))).ncard = Nat.card (ZMod 5) := by
    have hinj : Function.Injective (fun i : ZMod 5 ↦ (i, (0 : ZMod 5))) := fun a b h ↦
      congrArg Prod.fst h
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  have hncard : (projDirs (ZMod 5) (Set.range fun i : ZMod 5 ↦ (i, (0 : ZMod 5)))).ncard = 1 := by
    rw [hproj, Set.ncard_singleton]
  have hcol : Collinear (ZMod 5) (Set.range fun i : ZMod 5 ↦ (i, (0 : ZMod 5))) :=
    (ncard_projDirs_le_one_iff_collinear _).mp (by omega)
  have hspec : specialDirs (ZMod 5) 1 (Set.range fun i : ZMod 5 ↦ (i, (0 : ZMod 5))) =
      {slopeDir (ZMod 5) 0} := by
    rw [specialDirs_one_eq_projDirs hcard, hproj]
  exact ⟨hncard, hcol, hspec⟩

/-- Negative witness on `ZMod 5`: the parabola `{(x, x ^ 2) | x : ZMod 5}` is not collinear and
determines all `5` non-vertical directions (hence `≥ 2` directions). -/
theorem witness_parabola_zmod_five :
    ¬ @Collinear (ZMod 5) _ _ (@ZMod.instField 5 ⟨Nat.prime_five⟩).toDivisionRing _ _ _
        (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)) ∧
      (@projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
        (Set.range fun x : ZMod 5 ↦ (x, x ^ 2))).ncard = 5 ∧
      2 ≤ (@projDirs (ZMod 5) (@ZMod.instField 5 ⟨Nat.prime_five⟩)
        (Set.range fun x : ZMod 5 ↦ (x, x ^ 2))).ncard := by
  have hdir : directionSet (fun x : ZMod 5 ↦ x ^ 2) = Set.univ := by
    ext d
    simp only [mem_directionSet, Set.mem_univ, iff_true]
    by_cases hd : d = 0
    · subst hd
      refine ⟨1, -1, by decide, ?_⟩
      simp
    · refine ⟨d, 0, hd, ?_⟩
      rw [zero_pow two_ne_zero, sub_zero, sub_zero, sq, mul_div_cancel_right₀ d hd]
  have hproj : projDirs (ZMod 5) (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)) =
      Set.range (slopeDir (ZMod 5)) := by
    rw [projDirs_graph_eq (fun x : ZMod 5 ↦ x ^ 2), hdir, Set.image_univ]
  have hncard : (projDirs (ZMod 5) (Set.range fun x : ZMod 5 ↦ (x, x ^ 2))).ncard = 5 := by
    rw [hproj, ← Set.image_univ, Set.ncard_image_of_injective _ (slopeDir_injective (ZMod 5)),
      Set.ncard_univ, Nat.card_zmod]
  have hnotcol : ¬ Collinear (ZMod 5) (Set.range fun x : ZMod 5 ↦ (x, x ^ 2)) := by
    intro hcol
    have hle := (ncard_projDirs_le_one_iff_collinear _).mpr hcol
    omega
  exact ⟨hnotcol, hncard, by omega⟩

end Witnesses

end Papers.arxiv_2212_12823
