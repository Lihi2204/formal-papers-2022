module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Chistov, Ruslan Magdiev, "Geodesic
   words in central extension of the Klein bottle group", arXiv:2204.07383 (v1),
   https://arxiv.org/abs/2204.07383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import Papers.arxiv_2204_07383.EvenRelators
public import Papers.arxiv_2204_07383.Model

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Cayley Isometries, Even-Relator Bridge, Dehn Area, and Rectangular Contours in `cK`

This module connects the central extension $cK$ (`CentralKleinGroup`) and Klein bottle group
$\pi_1(K)$ (`KleinBottleGroup`) from `Model.lean` to the Cayley-graph infrastructure of
`PaperLib` and the evenly-presented-group, tuple-normal-form, and Dehn-derivation framework of
`EvenRelators.lean`, establishing the Cayley-graph projection, coordinate reflection isometries,
signed Dehn area bounds, and rectangular contour identities studied by Oleg Chistov and Ruslan
Magdiev (`arXiv:2204.07383v1`) under standard Lean axioms.

## Main declarations

* `kleinTupleNormalForm`, `ckTupleNormalForm`: concrete rank-`2` and rank-`3` instantiations of
  `TupleNormalForm` on `KleinBottleGroup` and `CentralKleinGroup`.
* `ckSymmGenSet`, `kleinSymmGenSet`, `ckProjCayleyHom`, `wordLength_ckProj_le`: standard symmetric
  generating sets $\{a, a^{-1}, b, b^{-1}\}$, the induced Cayley-graph projection homomorphism, and
  its `1`-Lipschitz word-length inequality.
* `ckNegNAut`, `ckNegNCayleyIso`, `wordLength_ckNegNAut`, `ckNegAllAut`, `ckNegAllCayleyIso`,
  `wordLength_ckNegAllAut`, `ckNegKMAut`, `ckNegKMCayleyIso`, `wordLength_ckNegKMAut`: normal-form
  coordinate reflection automorphisms and their Cayley-graph isometries.
* `ckEval`, `kleinEval`, `ckGenerators`, `kleinGenerators`, `ckGenerators_wordProd_eq_ckEval`,
  `ckGenerators_wordLength_eq`, `ckGenerators_isGeodesic_iff`, `hasEvenRelators_klein`,
  `hasEvenRelators_ckRelators`, `ck_wordLength_modeq_two`, `ck_wordLength_mul_letter_dichotomy`,
  `ck_isDeadEndElement_iff_isStrictDeadEndElement`, `ck_isGeodesic_append_singleton_iff`,
  `ck_isDeadEndElement_iff_forall_lastLetter`: signed word evaluation and complete bridge to the
  `presentedGenerators` / `HasEvenRelators` geodesic and dead-end criteria.
* `ckSignedArea`, `natAbs_ckSignedArea_le_dehnArea`, `rectContourAt`, `basedRectContour`,
  `ckEval_basedRectContour_of_even`, `ckSignedArea_basedRectContour_of_even`,
  `ckSignedArea_basedRectContour_of_odd`, `ckEval_unitRect_pos`, `ckEval_unitRect_neg`,
  `dehnArea_unitRect_neg`: signed algebraic Dehn area, lower bound on combinatorial `dehnArea`,
  vanishing area on even-width rectangular contours, and tightness/sharpness on unit cells.

## Source correspondence

Corresponds to `main.tex`:
* Section 1 (lines 113–132): interpretation of the central coordinate in $cK$ via signed Dehn area
  of closed $\pi_1(K)$-loops (`ckSignedArea`, `ckEval_eq_ckT_zpow_ckSignedArea`,
  `natAbs_ckSignedArea_le_dehnArea`, `dehnArea_unitRect_neg`).
* Section 3 & Section 4 (lines 160–240): verification that $cK$ and $\pi_1(K)$ are evenly presented
  with tuple normal forms of ranks `3` and `2`, and specialization of the geodesic continuation and
  dead-end criteria to $cK$ (`kleinTupleNormalForm`, `ckTupleNormalForm`, `hasEvenRelators_klein`,
  `hasEvenRelators_ckRelators`, `ckProjCayleyHom`, `ck_isGeodesic_append_singleton_iff`,
  `ck_isDeadEndElement_iff_forall_lastLetter`).
* Subsection 4.1 (lines 242–271): Cayley-graph reflection isometries $(k, m, n) \mapsto (k, m, -n)$
  and $(k, m, n) \mapsto (-k, -m, -n)$ (`ckNegNAut`, `ckNegNCayleyIso`, `ckNegAllAut`,
  `ckNegAllCayleyIso`, `ckNegKMAut`, `ckNegKMCayleyIso`).
* Lemma 4.2, `\label{cut}` (lines 273–280): vanishing signed Dehn area of closed rectangular
  contours of even width (`ckA_zpow_mul_ckB_zpow_comm_of_even`, `ckEval_rectContourAt_of_even`,
  `ckEval_basedRectContour_of_even`, `ckSignedArea_basedRectContour_of_even`), together with
  odd-width area evaluation and unit-cell sharpness (`ckSignedArea_basedRectContour_of_odd`,
  `ckEval_unitRect_pos`, `ckEval_unitRect_neg`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2204_07383

/-! ### Concrete Tuple Normal Form Instantiations -/

/-- Coordinate equivalence `KleinNormalForm ≃ (Fin 2 → ℤ)` sending `⟨m, n⟩ ↦ (m, n)`. -/
def kleinNormalFormTupleEquiv : KleinNormalForm ≃ (Fin 2 → ℤ) where
  toFun x
    | ⟨0, _⟩ => x.m
    | ⟨1, _⟩ => x.n
  invFun f := ⟨f 0, f 1⟩
  left_inv _ := rfl
  right_inv _ := funext fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Rank-`2` `TupleNormalForm` instantiation on `KleinBottleGroup` via `kleinNormalFormEquiv`. -/
def kleinTupleNormalForm : TupleNormalForm KleinBottleGroup 2 where
  Carrier := KleinNormalForm
  mulEquiv := kleinNormalFormEquiv
  toTuple := kleinNormalFormTupleEquiv

@[simp, grind =] theorem kleinTupleNormalForm_coords_zero (g : KleinBottleGroup) :
    kleinTupleNormalForm.coords g 0 = (kleinNormalFormEquiv g).m := rfl
@[simp, grind =] theorem kleinTupleNormalForm_coords_one (g : KleinBottleGroup) :
    kleinTupleNormalForm.coords g 1 = (kleinNormalFormEquiv g).n := rfl

/-- Coordinate equivalence `CKNormalForm ≃ (Fin 3 → ℤ)` sending `⟨k, m, n⟩ ↦ (k, m, n)`. -/
def ckNormalFormTupleEquiv : CKNormalForm ≃ (Fin 3 → ℤ) where
  toFun x
    | ⟨0, _⟩ => x.k
    | ⟨1, _⟩ => x.m
    | ⟨2, _⟩ => x.n
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv _ := rfl
  right_inv _ := funext fun
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

/-- Rank-`3` `TupleNormalForm` instantiation on `CentralKleinGroup` via `ckNormalFormEquiv`. -/
def ckTupleNormalForm : TupleNormalForm CentralKleinGroup 3 where
  Carrier := CKNormalForm
  mulEquiv := ckNormalFormEquiv
  toTuple := ckNormalFormTupleEquiv

@[simp, grind =] theorem ckTupleNormalForm_coords_zero (g : CentralKleinGroup) :
    ckTupleNormalForm.coords g 0 = (ckNormalFormEquiv g).k := rfl
@[simp, grind =] theorem ckTupleNormalForm_coords_one (g : CentralKleinGroup) :
    ckTupleNormalForm.coords g 1 = (ckNormalFormEquiv g).m := rfl
@[simp, grind =] theorem ckTupleNormalForm_coords_two (g : CentralKleinGroup) :
    ckTupleNormalForm.coords g 2 = (ckNormalFormEquiv g).n := rfl

/-! ### Standard Symmetric Generating Sets, Cayley Graph Projection, and Isometries -/

/-- Standard symmetric generating set $\{a, a^{-1}, b, b^{-1}\}$ of `CentralKleinGroup`. -/
def ckSymmGenSet : Set CentralKleinGroup := {ckA, ckA⁻¹, ckB, ckB⁻¹}
theorem ckSymmGenSet_def : ckSymmGenSet = {ckA, ckA⁻¹, ckB, ckB⁻¹} := rfl
@[simp, grind =] theorem mem_ckSymmGenSet_iff {g : CentralKleinGroup} :
    g ∈ ckSymmGenSet ↔ g = ckA ∨ g = ckA⁻¹ ∨ g = ckB ∨ g = ckB⁻¹ := by simp [ckSymmGenSet_def]

/-- `ckSymmGenSet` is finite. -/
theorem finite_ckSymmGenSet : ckSymmGenSet.Finite := by
  rw [ckSymmGenSet_def]; exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- The identity element does not belong to `ckSymmGenSet`. -/
theorem one_notMem_ckSymmGenSet : (1 : CentralKleinGroup) ∉ ckSymmGenSet := by
  rw [mem_ckSymmGenSet_iff]; rintro (h | h | h | h) <;>
  · have h' := congrArg ckNormalFormEquiv h
    simp only [map_one, map_inv, ckNormalFormEquiv_ckA, ckNormalFormEquiv_ckB] at h'
    revert h'; decide

/-- `ckSymmGenSet` is a symmetric generating set of `CentralKleinGroup`. -/
theorem isSymmetricGeneratingSet_ckSymmGenSet : Group.IsSymmetricGeneratingSet ckSymmGenSet := by
  refine ⟨?_, eq_top_iff.mpr ?_⟩
  · ext g; simp only [Set.mem_inv, mem_ckSymmGenSet_iff, inv_eq_iff_eq_inv, inv_inv]; tauto
  · have hrange : Set.range (PresentedGroup.of : Gen → CentralKleinGroup) ⊆ ckSymmGenSet := by
      rintro _ ⟨_ | _, rfl⟩
      · exact mem_ckSymmGenSet_iff.mpr (Or.inl ckA_def.symm)
      · exact mem_ckSymmGenSet_iff.mpr (Or.inr (Or.inr (Or.inl ckB_def.symm)))
    rw [← PresentedGroup.closure_range_of ckRelators]; exact Subgroup.closure_mono hrange

/-- Word length over `{ckA, ckB}` coincides with word length over `ckSymmGenSet`. -/
theorem wordLength_pair_eq_ckSymmGenSet (g : CentralKleinGroup) :
    Group.wordLength ({ckA, ckB} : Set CentralKleinGroup) g =
      Group.wordLength ckSymmGenSet g := by
  have hsymm : Group.symmUnit ({ckA, ckB} : Set CentralKleinGroup) =
      Group.symmUnit ckSymmGenSet := by
    ext x; simp only [Group.mem_symmUnit_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_ckSymmGenSet_iff, inv_eq_iff_eq_inv, inv_inv]; tauto
  rw [Group.wordLength_def, Group.wordLength_def, hsymm]

/-- Standard symmetric generating set $\{a, a^{-1}, b, b^{-1}\}$ of `KleinBottleGroup`. -/
def kleinSymmGenSet : Set KleinBottleGroup := {kleinA, kleinA⁻¹, kleinB, kleinB⁻¹}
theorem kleinSymmGenSet_def : kleinSymmGenSet = {kleinA, kleinA⁻¹, kleinB, kleinB⁻¹} := rfl
@[simp, grind =] theorem mem_kleinSymmGenSet_iff {g : KleinBottleGroup} :
    g ∈ kleinSymmGenSet ↔ g = kleinA ∨ g = kleinA⁻¹ ∨ g = kleinB ∨ g = kleinB⁻¹ := by
  simp [kleinSymmGenSet_def]

/-- `kleinSymmGenSet` is finite. -/
theorem finite_kleinSymmGenSet : kleinSymmGenSet.Finite := by
  rw [kleinSymmGenSet_def]; exact (((Set.finite_singleton _).insert _).insert _).insert _

/-- The identity element does not belong to `kleinSymmGenSet`. -/
theorem one_notMem_kleinSymmGenSet : (1 : KleinBottleGroup) ∉ kleinSymmGenSet := by
  rw [mem_kleinSymmGenSet_iff]; rintro (h | h | h | h) <;>
  · have h' := congrArg kleinNormalFormEquiv h
    simp only [map_one, map_inv, kleinNormalFormEquiv_kleinA, kleinNormalFormEquiv_kleinB] at h'
    revert h'; decide

/-- `kleinSymmGenSet` is a symmetric generating set of `KleinBottleGroup`. -/
theorem isSymmetricGeneratingSet_kleinSymmGenSet :
    Group.IsSymmetricGeneratingSet kleinSymmGenSet := by
  refine ⟨?_, eq_top_iff.mpr ?_⟩
  · ext g; simp only [Set.mem_inv, mem_kleinSymmGenSet_iff, inv_eq_iff_eq_inv, inv_inv]; tauto
  · have hrange : Set.range (PresentedGroup.of : Gen → KleinBottleGroup) ⊆ kleinSymmGenSet := by
      rintro _ ⟨_ | _, rfl⟩
      · exact mem_kleinSymmGenSet_iff.mpr (Or.inl kleinA_def.symm)
      · exact mem_kleinSymmGenSet_iff.mpr (Or.inr (Or.inr (Or.inl kleinB_def.symm)))
    rw [← PresentedGroup.closure_range_of ({kleinRelWord} : Set (FreeGroup Gen))]
    exact Subgroup.closure_mono hrange

/-- Word length over `{kleinA, kleinB}` coincides with word length over `kleinSymmGenSet`. -/
theorem wordLength_pair_eq_kleinSymmGenSet (g : KleinBottleGroup) :
    Group.wordLength ({kleinA, kleinB} : Set KleinBottleGroup) g =
      Group.wordLength kleinSymmGenSet g := by
  have hsymm : Group.symmUnit ({kleinA, kleinB} : Set KleinBottleGroup) =
      Group.symmUnit kleinSymmGenSet := by
    ext x; simp only [Group.mem_symmUnit_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      mem_kleinSymmGenSet_iff, inv_eq_iff_eq_inv, inv_inv]; tauto
  rw [Group.wordLength_def, Group.wordLength_def, hsymm]

/-- `ckProj` maps `ckSymmGenSet` onto `kleinSymmGenSet`. -/
@[simp, grind =] theorem ckProj_image_ckSymmGenSet : ckProj '' ckSymmGenSet = kleinSymmGenSet := by
  ext y; simp only [Set.mem_image, mem_ckSymmGenSet_iff, mem_kleinSymmGenSet_iff]
  refine ⟨by rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> simp, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨ckA, Or.inl rfl, ckProj_ckA⟩
  · exact ⟨ckA⁻¹, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨ckB, Or.inr (Or.inr (Or.inl rfl)), ckProj_ckB⟩
  · exact ⟨ckB⁻¹, Or.inr (Or.inr (Or.inr rfl)), by simp⟩

/-- Graph homomorphism `SimpleGraph.rightCayley ckSymmGenSet →g SimpleGraph.rightCayley
kleinSymmGenSet` induced by the canonical projection $\pi \colon cK \to \pi_1(K)$. -/
def ckProjCayleyHom :
    SimpleGraph.rightCayley ckSymmGenSet →g SimpleGraph.rightCayley kleinSymmGenSet where
  toFun := ckProj
  map_rel' {u v} hadj := by
    rw [SimpleGraph.rightCayley_adj_of_symm isSymmetricGeneratingSet_ckSymmGenSet.inv_eq] at hadj
    rw [SimpleGraph.rightCayley_adj_of_symm isSymmetricGeneratingSet_kleinSymmGenSet.inv_eq]
    have hmem : ckProj (v * u⁻¹) ∈ kleinSymmGenSet :=
      ckProj_image_ckSymmGenSet ▸ ⟨v * u⁻¹, hadj.2, rfl⟩
    refine ⟨fun heq ↦ one_notMem_kleinSymmGenSet ?_, by simpa [map_mul, map_inv] using hmem⟩
    have h1 : ckProj (v * u⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
    exact h1 ▸ hmem

@[simp, grind =] theorem ckProjCayleyHom_apply (g : CentralKleinGroup) :
    ckProjCayleyHom g = ckProj g := rfl
@[simp, grind =] theorem length_map_ckProjCayleyHom {u v : CentralKleinGroup}
    (p : (SimpleGraph.rightCayley ckSymmGenSet).Walk u v) :
    (p.map ckProjCayleyHom).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-- Projection to `KleinBottleGroup` is 1-Lipschitz with respect to standard word lengths. -/
theorem wordLength_ckProj_le (g : CentralKleinGroup) :
    Group.wordLength kleinSymmGenSet (ckProj g) ≤ Group.wordLength ckSymmGenSet g := by
  have h1 :=
    SimpleGraph.dist_rightCayley_eq_wordLength isSymmetricGeneratingSet_ckSymmGenSet 1 g
  have h2 := SimpleGraph.dist_rightCayley_eq_wordLength isSymmetricGeneratingSet_kleinSymmGenSet
    1 (ckProj g)
  simp only [inv_one, mul_one] at h1 h2; rw [← h1, ← h2]
  obtain ⟨p, hp⟩ := (SimpleGraph.connected_rightCayley
    isSymmetricGeneratingSet_ckSymmGenSet).exists_walk_length_eq_dist 1 g
  calc (SimpleGraph.rightCayley kleinSymmGenSet).dist 1 (ckProj g)
      = (SimpleGraph.rightCayley kleinSymmGenSet).dist (ckProjCayleyHom 1)
          (ckProjCayleyHom g) := by rw [ckProjCayleyHom_apply, map_one]; rfl
    _ ≤ (p.map ckProjCayleyHom).length := SimpleGraph.dist_le _
    _ = (SimpleGraph.rightCayley ckSymmGenSet).dist 1 g :=
          (length_map_ckProjCayleyHom p).trans hp

/-- Cayley-graph automorphism of `SimpleGraph.rightCayley ckSymmGenSet` induced by any group
automorphism `α` preserving `ckSymmGenSet`. -/
def ckSymmCayleyIsoOfAut (α : CentralKleinGroup ≃* CentralKleinGroup)
    (himg : α '' ckSymmGenSet = ckSymmGenSet) :
    SimpleGraph.rightCayley ckSymmGenSet ≃g SimpleGraph.rightCayley ckSymmGenSet where
  toEquiv := α.toEquiv
  map_rel_iff' {u v} := by
    change (SimpleGraph.rightCayley ckSymmGenSet).Adj (α u) (α v) ↔
      (SimpleGraph.rightCayley ckSymmGenSet).Adj u v
    conv_lhs => rw [← himg]
    exact (α.rightCayleyIso ckSymmGenSet).map_rel_iff

private lemma wordLength_eq_of_ckSymmAut (α : CentralKleinGroup ≃* CentralKleinGroup)
    (himg : α '' ckSymmGenSet = ckSymmGenSet) (g : CentralKleinGroup) :
    Group.wordLength ckSymmGenSet (α g) = Group.wordLength ckSymmGenSet g := by
  have hd := (ckSymmCayleyIsoOfAut α himg).dist_eq 1 g
  change (SimpleGraph.rightCayley ckSymmGenSet).dist (α 1) (α g) =
    (SimpleGraph.rightCayley ckSymmGenSet).dist 1 g at hd
  have h1 :=
    SimpleGraph.dist_rightCayley_eq_wordLength isSymmetricGeneratingSet_ckSymmGenSet 1 (α g)
  have h2 := SimpleGraph.dist_rightCayley_eq_wordLength isSymmetricGeneratingSet_ckSymmGenSet 1 g
  simp only [inv_one, mul_one] at h1 h2; rwa [map_one, h1, h2] at hd

/-- Normal-form coordinate reflection $(k, m, n) \mapsto (k, m, -n)$ as a group automorphism of
`CKNormalForm`. -/
def CKNormalForm.negNAut : CKNormalForm ≃* CKNormalForm where
  toFun x := ⟨x.k, x.m, -x.n⟩
  invFun x := ⟨x.k, x.m, -x.n⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · simp only [CKNormalForm.mul_k_eq_ite, even_neg]
    · simp only [CKNormalForm.mul_m, even_neg]
    · simp only [CKNormalForm.mul_n]; ring

/-- Normal-form coordinate inversion $(k, m, n) \mapsto (-k, -m, -n)$ as a group automorphism of
`CKNormalForm`. -/
def CKNormalForm.negAllAut : CKNormalForm ≃* CKNormalForm where
  toFun x := ⟨-x.k, -x.m, -x.n⟩
  invFun x := ⟨-x.k, -x.m, -x.n⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' x y := by
    ext
    · simp only [CKNormalForm.mul_k_eq_ite, even_neg]; split_ifs <;> ring
    · simp only [CKNormalForm.mul_m, even_neg]; split_ifs <;> ring
    · simp only [CKNormalForm.mul_n]; ring

/-- Group automorphism of `CentralKleinGroup` induced by $a \mapsto a^{-1}$, $b \mapsto b$, acting
on normal forms as $(k, m, n) \mapsto (k, m, -n)$. -/
def ckNegNAut : CentralKleinGroup ≃* CentralKleinGroup :=
  ckNormalFormEquiv.trans (CKNormalForm.negNAut.trans ckNormalFormEquiv.symm)

@[simp, grind =] theorem ckNormalFormEquiv_ckNegNAut (g : CentralKleinGroup) :
    ckNormalFormEquiv (ckNegNAut g) =
      ⟨(ckNormalFormEquiv g).k, (ckNormalFormEquiv g).m, -(ckNormalFormEquiv g).n⟩ := by
  change
    ckNormalFormEquiv (ckNormalFormEquiv.symm (CKNormalForm.negNAut (ckNormalFormEquiv g))) = _
  rw [ckNormalFormEquiv.apply_symm_apply]; rfl
@[simp, grind =] theorem ckNegNAut_ckA : ckNegNAut ckA = ckA⁻¹ := by
  apply ckNormalFormEquiv.injective
  rw [ckNormalFormEquiv_ckNegNAut, map_inv, ckNormalFormEquiv_ckA]; decide
@[simp, grind =] theorem ckNegNAut_ckB : ckNegNAut ckB = ckB := by
  apply ckNormalFormEquiv.injective; rw [ckNormalFormEquiv_ckNegNAut, ckNormalFormEquiv_ckB]; decide
@[simp, grind =] theorem ckNegNAut_ckT : ckNegNAut ckT = ckT := by
  apply ckNormalFormEquiv.injective; rw [ckNormalFormEquiv_ckNegNAut, ckNormalFormEquiv_ckT]; decide
theorem ckNegNAut_involutive : Function.Involutive ckNegNAut := fun g ↦ by
  apply ckNormalFormEquiv.injective; simp
@[simp, grind =] theorem ckNegNAut_symm : ckNegNAut.symm = ckNegNAut := by
  ext g; exact ckNegNAut.symm_apply_eq.mpr (ckNegNAut_involutive g).symm
@[simp, grind =] theorem ckNegNAut_image_ckSymmGenSet :
    ckNegNAut '' ckSymmGenSet = ckSymmGenSet := by
  ext g; simp only [Set.mem_image, mem_ckSymmGenSet_iff]
  refine ⟨by rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> simp, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨ckA⁻¹, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨ckA, Or.inl rfl, by simp⟩
  · exact ⟨ckB, Or.inr (Or.inr (Or.inl rfl)), by simp⟩
  · exact ⟨ckB⁻¹, Or.inr (Or.inr (Or.inr rfl)), by simp⟩

/-- Cayley-graph automorphism of `SimpleGraph.rightCayley ckSymmGenSet` induced by `ckNegNAut`. -/
def ckNegNCayleyIso :
    SimpleGraph.rightCayley ckSymmGenSet ≃g SimpleGraph.rightCayley ckSymmGenSet :=
  ckSymmCayleyIsoOfAut ckNegNAut ckNegNAut_image_ckSymmGenSet
@[simp, grind =] theorem ckNegNCayleyIso_apply (g : CentralKleinGroup) :
    ckNegNCayleyIso g = ckNegNAut g := rfl
@[simp, grind =] theorem wordLength_ckNegNAut (g : CentralKleinGroup) :
    Group.wordLength ckSymmGenSet (ckNegNAut g) = Group.wordLength ckSymmGenSet g :=
  wordLength_eq_of_ckSymmAut ckNegNAut ckNegNAut_image_ckSymmGenSet g

/-- Group automorphism of `CentralKleinGroup` induced by $a \mapsto a^{-1}$, $b \mapsto b^{-1}$,
acting on normal forms as $(k, m, n) \mapsto (-k, -m, -n)$. -/
def ckNegAllAut : CentralKleinGroup ≃* CentralKleinGroup :=
  ckNormalFormEquiv.trans (CKNormalForm.negAllAut.trans ckNormalFormEquiv.symm)

@[simp, grind =] theorem ckNormalFormEquiv_ckNegAllAut (g : CentralKleinGroup) :
    ckNormalFormEquiv (ckNegAllAut g) =
      ⟨-(ckNormalFormEquiv g).k, -(ckNormalFormEquiv g).m, -(ckNormalFormEquiv g).n⟩ := by
  change
    ckNormalFormEquiv (ckNormalFormEquiv.symm (CKNormalForm.negAllAut (ckNormalFormEquiv g))) = _
  rw [ckNormalFormEquiv.apply_symm_apply]; rfl
@[simp, grind =] theorem ckNegAllAut_ckA : ckNegAllAut ckA = ckA⁻¹ := by
  apply ckNormalFormEquiv.injective
  rw [ckNormalFormEquiv_ckNegAllAut, map_inv, ckNormalFormEquiv_ckA]; decide
@[simp, grind =] theorem ckNegAllAut_ckB : ckNegAllAut ckB = ckB⁻¹ := by
  apply ckNormalFormEquiv.injective
  rw [ckNormalFormEquiv_ckNegAllAut, map_inv, ckNormalFormEquiv_ckB]; decide
@[simp, grind =] theorem ckNegAllAut_ckT : ckNegAllAut ckT = ckT⁻¹ := by
  apply ckNormalFormEquiv.injective
  rw [ckNormalFormEquiv_ckNegAllAut, map_inv, ckNormalFormEquiv_ckT]; decide
theorem ckNegAllAut_involutive : Function.Involutive ckNegAllAut := fun g ↦ by
  apply ckNormalFormEquiv.injective; simp
@[simp, grind =] theorem ckNegAllAut_symm : ckNegAllAut.symm = ckNegAllAut := by
  ext g; exact ckNegAllAut.symm_apply_eq.mpr (ckNegAllAut_involutive g).symm
@[simp, grind =] theorem ckNegAllAut_image_ckSymmGenSet :
    ckNegAllAut '' ckSymmGenSet = ckSymmGenSet := by
  ext g; simp only [Set.mem_image, mem_ckSymmGenSet_iff]
  refine ⟨by rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> simp, fun h ↦ ?_⟩
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨ckA⁻¹, Or.inr (Or.inl rfl), by simp⟩
  · exact ⟨ckA, Or.inl rfl, by simp⟩
  · exact ⟨ckB⁻¹, Or.inr (Or.inr (Or.inr rfl)), by simp⟩
  · exact ⟨ckB, Or.inr (Or.inr (Or.inl rfl)), by simp⟩

/-- Cayley-graph automorphism of `SimpleGraph.rightCayley ckSymmGenSet` induced by
`ckNegAllAut`. -/
def ckNegAllCayleyIso :
    SimpleGraph.rightCayley ckSymmGenSet ≃g SimpleGraph.rightCayley ckSymmGenSet :=
  ckSymmCayleyIsoOfAut ckNegAllAut ckNegAllAut_image_ckSymmGenSet
@[simp, grind =] theorem ckNegAllCayleyIso_apply (g : CentralKleinGroup) :
    ckNegAllCayleyIso g = ckNegAllAut g := rfl
@[simp, grind =] theorem wordLength_ckNegAllAut (g : CentralKleinGroup) :
    Group.wordLength ckSymmGenSet (ckNegAllAut g) = Group.wordLength ckSymmGenSet g :=
  wordLength_eq_of_ckSymmAut ckNegAllAut ckNegAllAut_image_ckSymmGenSet g

/-- Composite automorphism `ckNegNAut.trans ckNegAllAut` ($a \mapsto a$, $b \mapsto b^{-1}$),
acting on normal forms as $(k, m, n) \mapsto (-k, -m, n)$. -/
def ckNegKMAut : CentralKleinGroup ≃* CentralKleinGroup := ckNegNAut.trans ckNegAllAut
theorem ckNegKMAut_def : ckNegKMAut = ckNegNAut.trans ckNegAllAut := rfl
@[simp, grind =] theorem ckNormalFormEquiv_ckNegKMAut (g : CentralKleinGroup) :
    ckNormalFormEquiv (ckNegKMAut g) =
      ⟨-(ckNormalFormEquiv g).k, -(ckNormalFormEquiv g).m, (ckNormalFormEquiv g).n⟩ := by
  simp [ckNegKMAut_def]
@[simp, grind =] theorem ckNegKMAut_ckA : ckNegKMAut ckA = ckA := by simp [ckNegKMAut_def]
@[simp, grind =] theorem ckNegKMAut_ckB : ckNegKMAut ckB = ckB⁻¹ := by simp [ckNegKMAut_def]
@[simp, grind =] theorem ckNegKMAut_ckT : ckNegKMAut ckT = ckT⁻¹ := by simp [ckNegKMAut_def]
theorem ckNegKMAut_involutive : Function.Involutive ckNegKMAut := fun g ↦ by
  apply ckNormalFormEquiv.injective; simp
@[simp, grind =] theorem ckNegKMAut_symm : ckNegKMAut.symm = ckNegKMAut := by
  ext g; exact ckNegKMAut.symm_apply_eq.mpr (ckNegKMAut_involutive g).symm
@[simp, grind =] theorem ckNegKMAut_image_ckSymmGenSet :
    ckNegKMAut '' ckSymmGenSet = ckSymmGenSet := by
  rw [ckNegKMAut_def, MulEquiv.coe_trans, Set.image_comp, ckNegNAut_image_ckSymmGenSet,
    ckNegAllAut_image_ckSymmGenSet]

/-- Cayley-graph automorphism of `SimpleGraph.rightCayley ckSymmGenSet` induced by `ckNegKMAut`. -/
def ckNegKMCayleyIso :
    SimpleGraph.rightCayley ckSymmGenSet ≃g SimpleGraph.rightCayley ckSymmGenSet :=
  ckSymmCayleyIsoOfAut ckNegKMAut ckNegKMAut_image_ckSymmGenSet
@[simp, grind =] theorem ckNegKMCayleyIso_apply (g : CentralKleinGroup) :
    ckNegKMCayleyIso g = ckNegKMAut g := rfl
@[simp, grind =] theorem wordLength_ckNegKMAut (g : CentralKleinGroup) :
    Group.wordLength ckSymmGenSet (ckNegKMAut g) = Group.wordLength ckSymmGenSet g :=
  wordLength_eq_of_ckSymmAut ckNegKMAut ckNegKMAut_image_ckSymmGenSet g

/-! ### Signed Word Evaluation and Even-Relator Presentation Bridge -/

/-- Evaluation of a signed generator word `w : List (Gen × Bool)` in `CentralKleinGroup`. -/
def ckEval (w : List (Gen × Bool)) : CentralKleinGroup :=
  PresentedGroup.mk ckRelators (FreeGroup.mk w)
theorem ckEval_def (w : List (Gen × Bool)) :
    ckEval w = PresentedGroup.mk ckRelators (FreeGroup.mk w) := rfl

/-- Evaluation of a signed generator word `w : List (Gen × Bool)` in `KleinBottleGroup`. -/
def kleinEval (w : List (Gen × Bool)) : KleinBottleGroup :=
  PresentedGroup.mk ({kleinRelWord} : Set (FreeGroup Gen)) (FreeGroup.mk w)
theorem kleinEval_def (w : List (Gen × Bool)) :
    kleinEval w = PresentedGroup.mk ({kleinRelWord} : Set (FreeGroup Gen)) (FreeGroup.mk w) := rfl

@[simp, grind =] theorem ckEval_nil : ckEval [] = 1 := rfl
@[simp, grind =] theorem kleinEval_nil : kleinEval [] = 1 := rfl
@[simp, grind =] theorem ckEval_append (w₁ w₂ : List (Gen × Bool)) :
    ckEval (w₁ ++ w₂) = ckEval w₁ * ckEval w₂ := by
  rw [ckEval_def, ckEval_def, ckEval_def, ← FreeGroup.mul_mk, map_mul]
@[simp, grind =] theorem kleinEval_append (w₁ w₂ : List (Gen × Bool)) :
    kleinEval (w₁ ++ w₂) = kleinEval w₁ * kleinEval w₂ := by
  rw [kleinEval_def, kleinEval_def, kleinEval_def, ← FreeGroup.mul_mk, map_mul]
@[simp, grind =] theorem ckEval_invRev (w : List (Gen × Bool)) :
    ckEval (FreeGroup.invRev w) = (ckEval w)⁻¹ := by
  rw [ckEval_def, ckEval_def, ← FreeGroup.inv_mk, map_inv]
@[simp, grind =] theorem kleinEval_invRev (w : List (Gen × Bool)) :
    kleinEval (FreeGroup.invRev w) = (kleinEval w)⁻¹ := by
  rw [kleinEval_def, kleinEval_def, ← FreeGroup.inv_mk, map_inv]

/-- Single-letter evaluation in `CentralKleinGroup`. -/
def ckLetter : Gen × Bool → CentralKleinGroup
  | (.a, true) => ckA
  | (.a, false) => ckA⁻¹
  | (.b, true) => ckB
  | (.b, false) => ckB⁻¹

/-- Single-letter evaluation in `KleinBottleGroup`. -/
def kleinLetter : Gen × Bool → KleinBottleGroup
  | (.a, true) => kleinA
  | (.a, false) => kleinA⁻¹
  | (.b, true) => kleinB
  | (.b, false) => kleinB⁻¹

theorem ckLetter_mem_ckSymmGenSet (x : Gen × Bool) : ckLetter x ∈ ckSymmGenSet := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [ckLetter]
@[simp, grind =] theorem ckLetter_signedLetterInv (x : Gen × Bool) :
    ckLetter (signedLetterInv x) = (ckLetter x)⁻¹ := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [ckLetter]
@[simp, grind =] theorem kleinLetter_signedLetterInv (x : Gen × Bool) :
    kleinLetter (signedLetterInv x) = (kleinLetter x)⁻¹ := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp [kleinLetter]

@[grind =] theorem ckEval_singleton (x : Gen × Bool) : ckEval [x] = ckLetter x := by
  rcases x with ⟨g, b⟩; cases b
  · have hinv : FreeGroup.mk [(g, false)] = (FreeGroup.of g)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
    cases g <;> simp [ckEval_def, hinv, ckLetter, ckA_def, ckB_def, PresentedGroup.of]
  · cases g
    · exact ckA_def.symm
    · exact ckB_def.symm
@[grind =] theorem kleinEval_singleton (x : Gen × Bool) : kleinEval [x] = kleinLetter x := by
  rcases x with ⟨g, b⟩; cases b
  · have hinv : FreeGroup.mk [(g, false)] = (FreeGroup.of g)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
    cases g <;> simp [kleinEval_def, hinv, kleinLetter, kleinA_def, kleinB_def, PresentedGroup.of]
  · cases g
    · exact kleinA_def.symm
    · exact kleinB_def.symm
@[simp, grind =] theorem ckEval_cons (x : Gen × Bool) (w : List (Gen × Bool)) :
    ckEval (x :: w) = ckLetter x * ckEval w := by
  rw [← List.singleton_append, ckEval_append, ckEval_singleton]
@[simp, grind =] theorem kleinEval_cons (x : Gen × Bool) (w : List (Gen × Bool)) :
    kleinEval (x :: w) = kleinLetter x * kleinEval w := by
  rw [← List.singleton_append, kleinEval_append, kleinEval_singleton]

/-- Canonical projection commutes with signed word evaluation: $\pi(\mathrm{ckEval}(w)) =
\mathrm{kleinEval}(w)$. -/
@[simp, grind =] theorem ckProj_ckEval (w : List (Gen × Bool)) :
    ckProj (ckEval w) = kleinEval w := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [ckEval_cons, kleinEval_cons, map_mul, ih]
    rcases x with ⟨_ | _, _ | _⟩ <;> simp [ckLetter, kleinLetter]

/-- Every signed word `w : List (Gen × Bool)` bounds the word length of `ckEval w` by `w.length`. -/
theorem wordLength_ckEval_le (w : List (Gen × Bool)) :
    Group.wordLength ckSymmGenSet (ckEval w) ≤ w.length := by
  rw [Group.wordLength_eq_setWordLength_of_symm isSymmetricGeneratingSet_ckSymmGenSet.inv_eq]
  have hw : Monoid.IsWordOver ckSymmGenSet (w.map ckLetter) (ckEval w) := by
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · rcases List.mem_map.mp ha with ⟨x, _, rfl⟩; exact ckLetter_mem_ckSymmGenSet x
    · induction w with
      | nil => simp
      | cons x w ih => rw [List.map_cons, List.prod_cons, ckEval_cons, ih]
  exact (Monoid.setWordLength_le_length hw).trans_eq (List.length_map ckLetter)

/-- Every element $g \in cK$ is represented by a signed word `w : List (Gen × Bool)` of minimal
length `Group.wordLength ckSymmGenSet g`. -/
theorem exists_ckEval_length_eq_wordLength (g : CentralKleinGroup) :
    ∃ w : List (Gen × Bool), ckEval w = g ∧ w.length = Group.wordLength ckSymmGenSet g := by
  have hcl : g ∈ Submonoid.closure ckSymmGenSet := by
    rw [show Submonoid.closure ckSymmGenSet = (Subgroup.closure ckSymmGenSet).toSubmonoid by
      rw [Subgroup.closure_toSubmonoid, isSymmetricGeneratingSet_ckSymmGenSet.inv_eq,
        Set.union_self],
      isSymmetricGeneratingSet_ckSymmGenSet.closure_eq_top]; trivial
  obtain ⟨L, hL, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  have hlift : ∀ u : List CentralKleinGroup, (∀ s ∈ u, s ∈ ckSymmGenSet) →
      ∃ w : List (Gen × Bool), ckEval w = u.prod ∧ w.length = u.length := fun u hu ↦ by
    induction u with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons s u ih =>
      obtain ⟨w', hw', hlen'⟩ := ih (fun x hx ↦ hu x (List.mem_cons_of_mem s hx))
      rcases mem_ckSymmGenSet_iff.mp (hu s List.mem_cons_self) with rfl | rfl | rfl | rfl
      · exact ⟨(.a, true) :: w', by simp [ckLetter, hw'], by simp [hlen']⟩
      · exact ⟨(.a, false) :: w', by simp [ckLetter, hw'], by simp [hlen']⟩
      · exact ⟨(.b, true) :: w', by simp [ckLetter, hw'], by simp [hlen']⟩
      · exact ⟨(.b, false) :: w', by simp [ckLetter, hw'], by simp [hlen']⟩
  obtain ⟨w, hw_prod, hw_len⟩ := hlift L hL.1
  refine ⟨w, hw_prod.trans hL.2, ?_⟩
  rw [hw_len, hlen,
    Group.wordLength_eq_setWordLength_of_symm isSymmetricGeneratingSet_ckSymmGenSet.inv_eq]

/-- Canonical `Group.Generators` structure on `CentralKleinGroup` over `Gen`. -/
def ckGenerators : Group.Generators CentralKleinGroup Gen := presentedGenerators ckRelators
theorem ckGenerators_def : ckGenerators = presentedGenerators ckRelators := rfl

/-- Canonical `Group.Generators` structure on `KleinBottleGroup` over `Gen`. -/
def kleinGenerators : Group.Generators KleinBottleGroup Gen :=
  presentedGenerators ({kleinRelWord} : Set (FreeGroup Gen))
theorem kleinGenerators_def :
    kleinGenerators = presentedGenerators ({kleinRelWord} : Set (FreeGroup Gen)) := rfl

@[simp, grind =] theorem ckGenerators_wordProd_eq_ckEval (w : List (Gen × Bool)) :
    ckGenerators.wordProd w = ckEval w := by
  rw [ckGenerators_def, presentedGenerators_wordProd_eq_mk, ckEval_def]

@[simp, grind =] theorem kleinGenerators_wordProd_eq_kleinEval (w : List (Gen × Bool)) :
    kleinGenerators.wordProd w = kleinEval w := by
  rw [kleinGenerators_def, presentedGenerators_wordProd_eq_mk, kleinEval_def]

theorem range_of_ckRelators :
    Set.range (PresentedGroup.of (rels := ckRelators)) = ({ckA, ckB} : Set CentralKleinGroup) := by
  ext g; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_ | _, rfl⟩
    · exact Or.inl ckA_def.symm
    · exact Or.inr ckB_def.symm
  · rcases h with rfl | rfl
    · exact ⟨.a, ckA_def.symm⟩
    · exact ⟨.b, ckB_def.symm⟩

theorem range_of_kleinRelWord :
    Set.range (PresentedGroup.of (rels := ({kleinRelWord} : Set (FreeGroup Gen)))) =
      ({kleinA, kleinB} : Set KleinBottleGroup) := by
  ext g; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨_ | _, rfl⟩
    · exact Or.inl kleinA_def.symm
    · exact Or.inr kleinB_def.symm
  · rcases h with rfl | rfl
    · exact ⟨.a, kleinA_def.symm⟩
    · exact ⟨.b, kleinB_def.symm⟩

@[simp, grind =] theorem ckGenerators_wordLength_eq (g : CentralKleinGroup) :
    ckGenerators.wordLength g = Group.wordLength ckSymmGenSet g := by
  rw [ckGenerators_def, presentedGenerators_wordLength_eq_groupWordLength, range_of_ckRelators,
    wordLength_pair_eq_ckSymmGenSet]

@[simp, grind =] theorem kleinGenerators_wordLength_eq (g : KleinBottleGroup) :
    kleinGenerators.wordLength g = Group.wordLength kleinSymmGenSet g := by
  rw [kleinGenerators_def, presentedGenerators_wordLength_eq_groupWordLength,
    range_of_kleinRelWord, wordLength_pair_eq_kleinSymmGenSet]

/-- `w` is geodesic for `ckGenerators` iff `Group.wordLength ckSymmGenSet (ckEval w) = w.length`. -/
theorem ckGenerators_isGeodesic_iff (w : List (Gen × Bool)) :
    ckGenerators.IsGeodesic w ↔ Group.wordLength ckSymmGenSet (ckEval w) = w.length := by
  change (ckGenerators.wordLength (ckGenerators.wordProd w) = w.length) ↔ _
  rw [ckGenerators_wordProd_eq_ckEval, ckGenerators_wordLength_eq]

/-- `w` is geodesic for `kleinGenerators` iff
`Group.wordLength kleinSymmGenSet (kleinEval w) = w.length`. -/
theorem kleinGenerators_isGeodesic_iff (w : List (Gen × Bool)) :
    kleinGenerators.IsGeodesic w ↔ Group.wordLength kleinSymmGenSet (kleinEval w) = w.length := by
  change (kleinGenerators.wordLength (kleinGenerators.wordProd w) = w.length) ↔ _
  rw [kleinGenerators_wordProd_eq_kleinEval, kleinGenerators_wordLength_eq]

/-- `kleinRelWord` has trivial image under `freeParityHom` (`length ≡ 0 [MOD 2]`). -/
theorem freeParityHom_kleinRelWord : freeParityHom kleinRelWord = 1 := by
  rw [kleinRelWord_def, map_mul, map_mul, map_mul, map_inv, freeParityHom_of, freeParityHom_of,
    ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add, ← ofAdd_add, ← ofAdd_zero]
  exact congrArg Multiplicative.ofAdd (by decide)

/-- The Klein bottle presentation `{kleinRelWord}` satisfies `HasEvenRelatorParity`. -/
theorem hasEvenRelatorParity_klein :
    HasEvenRelatorParity ({kleinRelWord} : Set (FreeGroup Gen)) := by
  rw [hasEvenRelatorParity_def]; intro r hr
  rw [Set.mem_singleton_iff.mp hr]; exact freeParityHom_kleinRelWord

/-- The Klein bottle presentation `{kleinRelWord}` has even-length reduced relators. -/
theorem hasEvenRelators_klein : HasEvenRelators ({kleinRelWord} : Set (FreeGroup Gen)) :=
  hasEvenRelators_iff_hasEvenRelatorParity.mpr hasEvenRelatorParity_klein

/-- The central extension presentation `ckRelators` satisfies `HasEvenRelatorParity`. -/
theorem hasEvenRelatorParity_ckRelators : HasEvenRelatorParity ckRelators := by
  rw [hasEvenRelatorParity_def]; intro r hr
  rcases mem_ckRelators_iff.mp hr with rfl | rfl
  · rw [ckRelWordA_eq, map_mul, map_mul, map_mul, map_inv, map_inv, freeParityHom_kleinRelWord]
    simp
  · rw [ckRelWordB_eq, map_mul, map_mul, map_mul, map_inv, map_inv, freeParityHom_kleinRelWord]
    simp

/-- The central extension presentation `ckRelators` has even-length reduced relators. -/
theorem hasEvenRelators_ckRelators : HasEvenRelators ckRelators :=
  hasEvenRelators_iff_hasEvenRelatorParity.mpr hasEvenRelatorParity_ckRelators

/-- Word length in `CentralKleinGroup` is congruent modulo `2` to representing word length. -/
theorem ck_wordLength_modeq_two (w : List (Gen × Bool)) :
    Group.wordLength ckSymmGenSet (ckEval w) ≡ w.length [MOD 2] := by
  simpa only [← ckGenerators_def, ckGenerators_wordProd_eq_ckEval, ckGenerators_wordLength_eq] using
    wordLength_modeq_two_of_even hasEvenRelators_ckRelators w

/-- Right multiplication by any signed generator changes word length in `CentralKleinGroup`. -/
theorem ck_wordLength_mul_letter_ne (g : CentralKleinGroup) (p : Gen × Bool) :
    Group.wordLength ckSymmGenSet (g * ckLetter p) ≠ Group.wordLength ckSymmGenSet g := by
  rcases p with ⟨i, b⟩
  simpa only [← ckGenerators_def, ckGenerators_wordProd_eq_ckEval, ckEval_singleton,
    ckGenerators_wordLength_eq] using
    wordLength_mul_singleton_ne_of_even hasEvenRelators_ckRelators g i b

/-- Right multiplication by any signed generator shifts word length in `CentralKleinGroup` by
exact `±1`. -/
theorem ck_wordLength_mul_letter_dichotomy (g : CentralKleinGroup) (p : Gen × Bool) :
    Group.wordLength ckSymmGenSet (g * ckLetter p) = Group.wordLength ckSymmGenSet g + 1 ∨
      Group.wordLength ckSymmGenSet g = Group.wordLength ckSymmGenSet (g * ckLetter p) + 1 := by
  rcases p with ⟨i, b⟩
  simpa only [← ckGenerators_def, ckGenerators_wordProd_eq_ckEval, ckEval_singleton,
    ckGenerators_wordLength_eq] using
    wordLength_mul_singleton_dichotomy_of_even hasEvenRelators_ckRelators g i b

/-- Every dead-end element of `CentralKleinGroup` (if any existed) would be a strict dead end. -/
theorem ck_isDeadEndElement_iff_isStrictDeadEndElement (g : CentralKleinGroup) :
    IsDeadEndElement ckGenerators g ↔ IsStrictDeadEndElement ckGenerators g := by
  rw [ckGenerators_def]
  exact isDeadEndElement_iff_isStrictDeadEndElement_of_even hasEvenRelators_ckRelators g

/-- Last-letter geodesic continuation criterion specialized to `CentralKleinGroup`. -/
theorem ck_isGeodesic_append_singleton_iff {w : List (Gen × Bool)} (hw : ckGenerators.IsGeodesic w)
    (p : Gen × Bool) :
    ckGenerators.IsGeodesic (w ++ [p]) ↔
      ¬ ∃ u : List (Gen × Bool), ckGenerators.IsGeodesic u ∧ ckEval u = ckEval w ∧
          ∃ v : List (Gen × Bool), u = v ++ [signedLetterInv p] := by
  have hw' : (presentedGenerators ckRelators).IsGeodesic w := ckGenerators_def ▸ hw
  simpa only [← ckGenerators_def, ckGenerators_wordProd_eq_ckEval] using
    isGeodesic_append_singleton_iff_of_even hasEvenRelators_ckRelators hw' p

/-- Dead-end last-letter criterion specialized to `CentralKleinGroup`. -/
theorem ck_isDeadEndElement_iff_forall_lastLetter (g : CentralKleinGroup) :
    IsDeadEndElement ckGenerators g ↔ ∀ p : Gen × Bool, ∃ u : List (Gen × Bool),
      ckGenerators.IsGeodesic u ∧ ckEval u = g ∧ ∃ v : List (Gen × Bool), u = v ++ [p] := by
  simpa only [← ckGenerators_def, ckGenerators_wordProd_eq_ckEval] using
    isDeadEndElement_iff_forall_lastLetter_of_even hasEvenRelators_ckRelators g

/-! ### Signed Dehn Area, Combinatorial Dehn Area Bound, and Rectangular Contours -/

/-- Signed algebraic Dehn-area coordinate $k \in \mathbb{Z}$ of a word `w : List (Gen × Bool)` in
$cK$. -/
def ckSignedArea (w : List (Gen × Bool)) : ℤ := (ckNormalFormEquiv (ckEval w)).k
theorem ckSignedArea_def (w : List (Gen × Bool)) :
    ckSignedArea w = (ckNormalFormEquiv (ckEval w)).k := rfl

@[simp, grind =] theorem ckSignedArea_nil : ckSignedArea [] = 0 := by
  rw [ckSignedArea_def, ckEval_nil, map_one, CKNormalForm.one_k]

/-- A word `w` represents a closed loop in $\pi_1(K)$ (`kleinEval w = 1`) if and only if both
lattice coordinates $m$ and $n$ of `ckEval w` vanish. -/
theorem kleinEval_eq_one_iff (w : List (Gen × Bool)) :
    kleinEval w = 1 ↔
      (ckNormalFormEquiv (ckEval w)).m = 0 ∧ (ckNormalFormEquiv (ckEval w)).n = 0 := by
  rw [← ckProj_ckEval, ← kleinNormalFormEquiv.map_eq_one_iff, kleinNormalFormEquiv_ckProj,
    KleinNormalForm.ext_iff]; rfl

/-- Every closed $\pi_1(K)$-loop `w` (`kleinEval w = 1`) evaluates in `CentralKleinGroup` to
`ckT ^ ckSignedArea w`. -/
theorem ckEval_eq_ckT_zpow_ckSignedArea {w : List (Gen × Bool)} (hw : kleinEval w = 1) :
    ckEval w = ckT ^ ckSignedArea w := by
  obtain ⟨hm, hn⟩ := (kleinEval_eq_one_iff w).mp hw
  have hword := eq_ckNormalForm_word (ckEval w)
  rw [hm, hn, zpow_zero, zpow_zero, mul_one, mul_one] at hword; exact hword.symm

/-- Conjugating any closed $\pi_1(K)$-loop `w` (`kleinEval w = 1`) by an arbitrary prefix path `u`
leaves its evaluation in `CentralKleinGroup` unchanged. -/
theorem ckEval_conj_of_kleinEval_eq_one (u : List (Gen × Bool)) {w : List (Gen × Bool)}
    (hw : kleinEval w = 1) : ckEval (u ++ w ++ FreeGroup.invRev u) = ckEval w := by
  rw [ckEval_append, ckEval_append, ckEval_invRev, ckEval_eq_ckT_zpow_ckSignedArea hw]
  have hcomm := ckT_zpow_comm (ckSignedArea w) (ckEval u)
  calc ckEval u * ckT ^ ckSignedArea w * (ckEval u)⁻¹
      = (ckT ^ ckSignedArea w * ckEval u) * (ckEval u)⁻¹ := by rw [hcomm]
    _ = ckT ^ ckSignedArea w := by group

/-- Conjugating any closed $\pi_1(K)$-loop `w` (`kleinEval w = 1`) by an arbitrary prefix path `u`
leaves its signed Dehn area `ckSignedArea` unchanged. -/
theorem ckSignedArea_conj_of_kleinEval_eq_one (u : List (Gen × Bool)) {w : List (Gen × Bool)}
    (hw : kleinEval w = 1) : ckSignedArea (u ++ w ++ FreeGroup.invRev u) = ckSignedArea w := by
  rw [ckSignedArea_def, ckEval_conj_of_kleinEval_eq_one u hw, ← ckSignedArea_def]

private lemma ckNormalForm_k_mul_ckT_zpow (s : ℤ) (g : CentralKleinGroup) :
    (ckNormalFormEquiv (ckT ^ s * g)).k = s + (ckNormalFormEquiv g).k := by
  have hev : Even (0 : ℤ) := ⟨0, rfl⟩
  rw [map_mul, ckNormalFormEquiv_ckT_zpow, CKNormalForm.mul_k_eq_ite]
  simp [hev]

private lemma ckEval_eq_ckT_or_inv_of_mem_kleinRelators {r : List (Gen × Bool)}
    (hr : FreeGroup.mk r ∈
      ({kleinRelWord} : Set (FreeGroup Gen)) ∪ ({kleinRelWord} : Set (FreeGroup Gen))⁻¹) :
    ckEval r = ckT ∨ ckEval r = ckT⁻¹ := by
  rcases hr with hr1 | hr2
  · left; rw [ckEval_def, Set.mem_singleton_iff.mp hr1, ← ckT_eq_mk_kleinRelWord]
  · right
    have hinv : (FreeGroup.mk r)⁻¹ = kleinRelWord :=
      Set.mem_singleton_iff.mp (Set.mem_inv.mp hr2)
    rw [ckEval_def, inv_eq_iff_eq_inv.mp hinv, map_inv, ← ckT_eq_mk_kleinRelWord]

/-- Every elementary presentation step in $\pi_1(K) = \langle a, b \mid a b a^{-1} b \rangle$
changes the signed Dehn area `ckSignedArea` in $cK$ by at most `1`. -/
theorem natAbs_ckSignedArea_sub_le_one_of_presentationStep {w₁ w₂ : List (Gen × Bool)}
    (h : PresentationStep ({kleinRelWord} : Set (FreeGroup Gen)) w₁ w₂) :
    (ckSignedArea w₁ - ckSignedArea w₂).natAbs ≤ 1 := by
  cases h with
  | freeInsert u v p | freeReduce u v p =>
    have hred : FreeGroup.Red.Step (u ++ p :: signedLetterInv p :: v) (u ++ v) := by
      rcases p with ⟨i, b⟩; exact FreeGroup.Red.Step.not
    have hmk : FreeGroup.mk (u ++ p :: signedLetterInv p :: v) = FreeGroup.mk (u ++ v) :=
      Quot.sound hred
    have hev : ckSignedArea (u ++ p :: signedLetterInv p :: v) = ckSignedArea (u ++ v) := by
      rw [ckSignedArea_def, ckSignedArea_def, ckEval_def, ckEval_def, hmk]
    rw [hev]; simp
  | relatorInsert u v r hr =>
    rcases ckEval_eq_ckT_or_inv_of_mem_kleinRelators hr with hrT | hrT
    · have heq : ckEval (u ++ r ++ v) = ckT ^ (1 : ℤ) * ckEval (u ++ v) := by
        rw [ckEval_append, ckEval_append, ckEval_append, hrT, zpow_one]
        calc ckEval u * ckT * ckEval v = (ckT * ckEval u) * ckEval v := by rw [ckT_comm]
          _ = ckT * (ckEval u * ckEval v) := by group
      have hk : ckSignedArea (u ++ r ++ v) = 1 + ckSignedArea (u ++ v) := by
        rw [ckSignedArea_def, heq, ckNormalForm_k_mul_ckT_zpow, ← ckSignedArea_def]
      rw [hk]; omega
    · have heq : ckEval (u ++ r ++ v) = ckT ^ (-1 : ℤ) * ckEval (u ++ v) := by
        have hc := ckT_zpow_comm (-1) (ckEval u)
        rw [ckEval_append, ckEval_append, ckEval_append, hrT, ← zpow_neg_one]
        calc ckEval u * ckT ^ (-1 : ℤ) * ckEval v
            = (ckT ^ (-1 : ℤ) * ckEval u) * ckEval v := by rw [hc]
          _ = ckT ^ (-1 : ℤ) * (ckEval u * ckEval v) := by group
      have hk : ckSignedArea (u ++ r ++ v) = -1 + ckSignedArea (u ++ v) := by
        rw [ckSignedArea_def, heq, ckNormalForm_k_mul_ckT_zpow, ← ckSignedArea_def]
      rw [hk]; omega
  | relatorDelete u v r hr =>
    rcases ckEval_eq_ckT_or_inv_of_mem_kleinRelators hr with hrT | hrT
    · have heq : ckEval (u ++ r ++ v) = ckT ^ (1 : ℤ) * ckEval (u ++ v) := by
        rw [ckEval_append, ckEval_append, ckEval_append, hrT, zpow_one]
        calc ckEval u * ckT * ckEval v = (ckT * ckEval u) * ckEval v := by rw [ckT_comm]
          _ = ckT * (ckEval u * ckEval v) := by group
      have hk : ckSignedArea (u ++ r ++ v) = 1 + ckSignedArea (u ++ v) := by
        rw [ckSignedArea_def, heq, ckNormalForm_k_mul_ckT_zpow, ← ckSignedArea_def]
      rw [hk]; omega
    · have heq : ckEval (u ++ r ++ v) = ckT ^ (-1 : ℤ) * ckEval (u ++ v) := by
        have hc := ckT_zpow_comm (-1) (ckEval u)
        rw [ckEval_append, ckEval_append, ckEval_append, hrT, ← zpow_neg_one]
        calc ckEval u * ckT ^ (-1 : ℤ) * ckEval v
            = (ckT ^ (-1 : ℤ) * ckEval u) * ckEval v := by rw [hc]
          _ = ckT ^ (-1 : ℤ) * (ckEval u * ckEval v) := by group
      have hk : ckSignedArea (u ++ r ++ v) = -1 + ckSignedArea (u ++ v) := by
        rw [ckSignedArea_def, heq, ckNormalForm_k_mul_ckT_zpow, ← ckSignedArea_def]
      rw [hk]; omega

/-- An `n`-step `PresentationDerivation` in $\pi_1(K)$ changes `ckSignedArea` by at most `n`. -/
theorem natAbs_ckSignedArea_sub_le_of_presentationDerivation {n : ℕ} {w₁ w₂ : List (Gen × Bool)}
    (h : PresentationDerivation ({kleinRelWord} : Set (FreeGroup Gen)) n w₁ w₂) :
    (ckSignedArea w₁ - ckSignedArea w₂).natAbs ≤ n := by
  induction h with
  | refl => simp
  | step hstep _ ih =>
    have h1 := natAbs_ckSignedArea_sub_le_one_of_presentationStep hstep
    omega

/-- The absolute signed Dehn area `|ckSignedArea w|` in $cK$ is bounded above by the combinatorial
`dehnArea` of any closed $\pi_1(K)$-loop `w`. -/
theorem natAbs_ckSignedArea_le_dehnArea {w : List (Gen × Bool)} (hw : kleinEval w = 1) :
    (ckSignedArea w).natAbs ≤ dehnArea ({kleinRelWord} : Set (FreeGroup Gen)) w := by
  have hmk : PresentedGroup.mk ({kleinRelWord} : Set (FreeGroup Gen)) (FreeGroup.mk w) = 1 := by
    rwa [← kleinEval_def]
  have hbound := natAbs_ckSignedArea_sub_le_of_presentationDerivation (dehnArea_spec hmk)
  rwa [ckSignedArea_nil, sub_zero] at hbound

/-- Signed generator power word representing $g^z$ ($z \in \mathbb{Z}$) with minimal length
$|z|$. -/
def genPowWord (g : Gen) (z : ℤ) : List (Gen × Bool) :=
  if 0 ≤ z then List.replicate z.natAbs (g, true) else List.replicate z.natAbs (g, false)
theorem genPowWord_def (g : Gen) (z : ℤ) :
    genPowWord g z =
      if 0 ≤ z then List.replicate z.natAbs (g, true) else List.replicate z.natAbs (g, false) :=
  rfl
@[simp, grind =] theorem length_genPowWord (g : Gen) (z : ℤ) :
    (genPowWord g z).length = z.natAbs := by rw [genPowWord_def]; split_ifs <;> simp

private lemma ckEval_replicate (x : Gen × Bool) (k : ℕ) :
    ckEval (List.replicate k x) = ckLetter x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, ckEval_cons, ih, pow_succ']

@[simp, grind =] theorem ckEval_genPowWord_a (z : ℤ) : ckEval (genPowWord .a z) = ckA ^ z := by
  rw [genPowWord_def]; split_ifs with hz
  · rw [ckEval_replicate, ckLetter, ← zpow_natCast, Int.natAbs_of_nonneg hz]
  · push Not at hz; have hneg : -((z.natAbs : ℕ) : ℤ) = z := by omega
    rw [ckEval_replicate, ckLetter, inv_pow, ← zpow_natCast, ← zpow_neg, hneg]
@[simp, grind =] theorem ckEval_genPowWord_b (z : ℤ) : ckEval (genPowWord .b z) = ckB ^ z := by
  rw [genPowWord_def]; split_ifs with hz
  · rw [ckEval_replicate, ckLetter, ← zpow_natCast, Int.natAbs_of_nonneg hz]
  · push Not at hz; have hneg : -((z.natAbs : ℕ) : ℤ) = z := by omega
    rw [ckEval_replicate, ckLetter, inv_pow, ← zpow_natCast, ← zpow_neg, hneg]
@[simp, grind =] theorem kleinEval_genPowWord_a (z : ℤ) :
    kleinEval (genPowWord .a z) = kleinA ^ z := by
  rw [← ckProj_ckEval, ckEval_genPowWord_a, map_zpow, ckProj_ckA]
@[simp, grind =] theorem kleinEval_genPowWord_b (z : ℤ) :
    kleinEval (genPowWord .b z) = kleinB ^ z := by
  rw [← ckProj_ckEval, ckEval_genPowWord_b, map_zpow, ckProj_ckB]

/-- Vertical lattice orientation sign $(-1)^n \in \{1, -1\}$ at horizontal column $n \in \mathbb{Z}$
in the Cayley grid of $\pi_1(K)$. -/
def gridStepSign (n : ℤ) : ℤ := if Even n then 1 else -1
theorem gridStepSign_def (n : ℤ) : gridStepSign n = if Even n then 1 else -1 := rfl
theorem gridStepSign_eq_negOnePow (n : ℤ) : gridStepSign n = (n.negOnePow : ℤ) :=
  (int_negOnePow_coe_eq_ite n).symm

/-- Closed axis-aligned rectangular contour word of horizontal width $w \in \mathbb{Z}$ and vertical
grid height $h \in \mathbb{Z}$ starting at horizontal column $n_0 \in \mathbb{Z}$. -/
def rectContourAt (n₀ w h : ℤ) : List (Gen × Bool) :=
  genPowWord .a w ++ genPowWord .b (gridStepSign (n₀ + w) * h) ++
    genPowWord .a (-w) ++ genPowWord .b (-(gridStepSign n₀ * h))
theorem rectContourAt_def (n₀ w h : ℤ) :
    rectContourAt n₀ w h =
      genPowWord .a w ++ genPowWord .b (gridStepSign (n₀ + w) * h) ++
        genPowWord .a (-w) ++ genPowWord .b (-(gridStepSign n₀ * h)) := rfl

/-- Closed rectangular contour based at the origin via an arbitrary prefix path `u`. -/
def basedRectContour (u : List (Gen × Bool)) (w h : ℤ) : List (Gen × Bool) :=
  u ++ rectContourAt (kleinNormalFormEquiv (kleinEval u)).n w h ++ FreeGroup.invRev u
theorem basedRectContour_def (u : List (Gen × Bool)) (w h : ℤ) :
    basedRectContour u w h =
      u ++ rectContourAt (kleinNormalFormEquiv (kleinEval u)).n w h ++ FreeGroup.invRev u := rfl

@[simp, grind =] theorem kleinEval_rectContourAt (n₀ w h : ℤ) :
    kleinEval (rectContourAt n₀ w h) = 1 := by
  apply kleinNormalFormEquiv.injective; rw [rectContourAt_def]
  simp only [kleinEval_append, kleinEval_genPowWord_a, kleinEval_genPowWord_b, map_mul, map_one,
    map_zpow, kleinNormalFormEquiv_kleinA, kleinNormalFormEquiv_kleinB, KleinNormalForm.zpow_genA,
    KleinNormalForm.zpow_genB]
  ext
  · simp only [KleinNormalForm.mul_m, KleinNormalForm.mul_n, KleinNormalForm.one_m,
      gridStepSign_def, Int.even_add, add_zero, zero_add]
    by_cases hn₀ : Even n₀ <;> by_cases hw : Even w <;> simp [hn₀, hw]
  · simp

@[simp, grind =] theorem kleinEval_basedRectContour (u : List (Gen × Bool)) (w h : ℤ) :
    kleinEval (basedRectContour u w h) = 1 := by
  rw [basedRectContour_def, kleinEval_append, kleinEval_append, kleinEval_rectContourAt,
    kleinEval_invRev, mul_one, mul_inv_cancel]

/-- Even-width commutator identity $a^w b^h a^{-w} b^{-h} = 1$ in `CentralKleinGroup` whenever $w$
is even. -/
theorem ckA_zpow_mul_ckB_zpow_comm_of_even {w : ℤ} (hw : Even w) (h : ℤ) :
    ckA ^ w * ckB ^ h * ckA ^ (-w) * ckB ^ (-h) = 1 := by
  have hcomm := ckA_zpow_comm_of_even hw (ckB ^ h)
  calc ckA ^ w * ckB ^ h * ckA ^ (-w) * ckB ^ (-h)
      = ckB ^ h * (ckA ^ w * ckA ^ (-w)) * ckB ^ (-h) := by rw [hcomm]; group
    _ = 1 := by simp

/-- Any conjugate of $a^w b^h a^{-w} b^{-h}$ vanishes in `CentralKleinGroup` when $w$ is even. -/
theorem conj_ckA_zpow_mul_ckB_zpow_comm_of_even (g : CentralKleinGroup) {w : ℤ} (hw : Even w)
    (h : ℤ) : g * (ckA ^ w * ckB ^ h * ckA ^ (-w) * ckB ^ (-h)) * g⁻¹ = 1 := by
  rw [ckA_zpow_mul_ckB_zpow_comm_of_even hw h, mul_one, mul_inv_cancel]

/-- Every closed rectangular contour `rectContourAt n₀ w h` of even width $w$ evaluates to $1$ in
`CentralKleinGroup`. -/
theorem ckEval_rectContourAt_of_even (n₀ : ℤ) {w : ℤ} (hw : Even w) (h : ℤ) :
    ckEval (rectContourAt n₀ w h) = 1 := by
  have hsign : gridStepSign (n₀ + w) = gridStepSign n₀ := by
    simp [gridStepSign_def, Int.even_add, hw]
  rw [rectContourAt_def, hsign]
  simp only [ckEval_append, ckEval_genPowWord_a, ckEval_genPowWord_b]
  exact ckA_zpow_mul_ckB_zpow_comm_of_even hw (gridStepSign n₀ * h)

/-- Every closed rectangular contour `basedRectContour u w h` of even width $w$ based at an
arbitrary prefix path `u` evaluates to $1$ in `CentralKleinGroup`. -/
theorem ckEval_basedRectContour_of_even (u : List (Gen × Bool)) {w : ℤ} (hw : Even w) (h : ℤ) :
    ckEval (basedRectContour u w h) = 1 := by
  rw [basedRectContour_def, ckEval_conj_of_kleinEval_eq_one u (kleinEval_rectContourAt _ w h),
    ckEval_rectContourAt_of_even _ hw h]

/-- Closed rectangular contours of even width have zero signed Dehn area in
`CentralKleinGroup`. -/
theorem ckSignedArea_basedRectContour_of_even (u : List (Gen × Bool)) {w : ℤ} (hw : Even w)
    (h : ℤ) : ckSignedArea (basedRectContour u w h) = 0 := by
  rw [ckSignedArea_def, ckEval_basedRectContour_of_even u hw h, map_one, CKNormalForm.one_k]

/-- Odd-width rectangular contour evaluation: when $w$ is odd, `rectContourAt n₀ w h` evaluates to
`ckT ^ (-(gridStepSign n₀ * h))`. -/
theorem ckEval_rectContourAt_of_odd (n₀ : ℤ) {w : ℤ} (hw : Odd w) (h : ℤ) :
    ckEval (rectContourAt n₀ w h) = ckT ^ (-(gridStepSign n₀ * h)) := by
  have hw_not_even : ¬ Even w := Int.not_even_iff_odd.mpr hw
  have hsign : gridStepSign (n₀ + w) = -gridStepSign n₀ := by
    simp only [gridStepSign_def, Int.even_add]
    by_cases hn₀ : Even n₀ <;> simp [hn₀, hw_not_even]
  rw [rectContourAt_def, hsign, neg_mul]
  simp only [ckEval_append, ckEval_genPowWord_a, ckEval_genPowWord_b]
  set r : ℤ := -(gridStepSign n₀ * h)
  obtain ⟨q, rfl⟩ := hw
  have hev : Even ((2 : ℤ) * q) := ⟨q, two_mul q⟩
  have hcomm1 := ckA_zpow_comm_of_even hev (ckA * ckB ^ r)
  have hcA := ckA_zpow_comm_of_even (even_neg.mpr hev) ckA⁻¹
  have hTcomm := ckT_zpow_comm r ckA
  have hneg : -((2 : ℤ) * q + 1) = -1 + -((2 : ℤ) * q) := by ring
  calc ckA ^ (2 * q + 1) * ckB ^ r * ckA ^ (-(2 * q + 1)) * ckB ^ r
      = (ckA * ckB ^ r) * ckA ^ ((2 : ℤ) * q) *
          (ckA⁻¹ * ckA ^ (-((2 : ℤ) * q))) * ckB ^ r := by
          rw [zpow_add_one, mul_assoc (ckA ^ ((2 : ℤ) * q)), hcomm1, hneg, zpow_add, zpow_neg_one]
    _ = (ckA * ckB ^ r) * (ckA ^ ((2 : ℤ) * q) * ckA ^ (-((2 : ℤ) * q))) * (ckA⁻¹ * ckB ^ r) := by
          rw [← hcA]; group
    _ = ckA * (ckB ^ r * ckA⁻¹ * ckB ^ r) := by
          rw [← zpow_add, add_neg_cancel, zpow_zero, mul_one]; group
    _ = ckT ^ r := by rw [ckB_zpow_mul_ckA_inv_mul_ckB_zpow, ← mul_assoc, ← hTcomm]; group

/-- Signed Dehn area of an odd-width rectangular contour `basedRectContour u w h` equals
`-(gridStepSign n₀ * h)`, which is nonzero whenever $h \neq 0$. -/
theorem ckSignedArea_basedRectContour_of_odd (u : List (Gen × Bool)) {w : ℤ} (hw : Odd w)
    (h : ℤ) : ckSignedArea (basedRectContour u w h) =
      -(gridStepSign (kleinNormalFormEquiv (kleinEval u)).n * h) := by
  rw [basedRectContour_def, ckSignedArea_conj_of_kleinEval_eq_one u (kleinEval_rectContourAt _ w h),
    ckSignedArea_def, ckEval_rectContourAt_of_odd _ hw h, ckNormalFormEquiv_ckT_zpow]

/-- Sharpness witness for odd width $w = 1$, height $h = 1$: the unit cell contour
$a b^{-1} a^{-1} b^{-1}$ at the origin evaluates to $\{a, b\}^{-1} \neq 1$ with signed area $-1$. -/
theorem ckEval_unitRect_pos :
    ckA * ckB⁻¹ * ckA⁻¹ * ckB⁻¹ = ckT⁻¹ ∧ ckT⁻¹ ≠ 1 ∧ ckSignedArea (rectContourAt 0 1 1) = -1 := by
  have h1 : ckA * ckB⁻¹ * ckA⁻¹ * ckB⁻¹ = ckT⁻¹ := by
    have hb := ckB_zpow_mul_ckA_inv_mul_ckB_zpow (-1)
    rw [zpow_neg_one, zpow_neg_one] at hb
    have hc : ckA * ckT⁻¹ = ckT⁻¹ * ckA :=
      Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ ckT_mem_center) ckA
    calc ckA * ckB⁻¹ * ckA⁻¹ * ckB⁻¹ = ckA * (ckB⁻¹ * ckA⁻¹ * ckB⁻¹) := by group
      _ = ckT⁻¹ := by rw [hb, ← mul_assoc, hc]; group
  refine ⟨h1, inv_ne_one.mpr ckT_ne_one, ?_⟩
  have hodd : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hr : ckSignedArea (basedRectContour [] 1 1) = -1 := by
    rw [ckSignedArea_basedRectContour_of_odd [] hodd 1]; simp [gridStepSign_def, hev0]
  simpa [basedRectContour_def] using hr

/-- Sharpness witness for odd width $w = 1$, height $h = -1$: the unit cell contour
$a b a^{-1} b$ evaluates to $\{a, b\} \neq 1$ with signed area $+1$. -/
theorem ckEval_unitRect_neg :
    ckA * ckB * ckA⁻¹ * ckB = ckT ∧ ckT ≠ 1 ∧ ckSignedArea (rectContourAt 0 1 (-1)) = 1 := by
  refine ⟨ckT_def.symm, ckT_ne_one, ?_⟩
  have hodd : Odd (1 : ℤ) := ⟨0, by ring⟩
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hr : ckSignedArea (basedRectContour [] 1 (-1)) = 1 := by
    rw [ckSignedArea_basedRectContour_of_odd [] hodd (-1)]; simp [gridStepSign_def, hev0]
  simpa [basedRectContour_def] using hr

/-- Tightness of `natAbs_ckSignedArea_le_dehnArea`: on the unit cell contour
`rectContourAt 0 1 (-1)` ($a b a^{-1} b$), both the combinatorial `dehnArea` in $\pi_1(K)$ and
`|ckSignedArea|` equal `1`. -/
theorem dehnArea_unitRect_neg :
    dehnArea ({kleinRelWord} : Set (FreeGroup Gen)) (rectContourAt 0 1 (-1)) = 1 ∧
      (ckSignedArea (rectContourAt 0 1 (-1))).natAbs = 1 := by
  have hev0 : Even (0 : ℤ) := ⟨0, rfl⟩
  have hodd1 : ¬ Even (1 : ℤ) := by decide
  have hrect : rectContourAt 0 1 (-1) = [(.a, true), (.b, true), (.a, false), (.b, true)] := by
    simp [rectContourAt_def, gridStepSign_def, hev0, hodd1, genPowWord_def]
  have hmk : FreeGroup.mk [(.a, true), (.b, true), (.a, false), (.b, true)] = kleinRelWord := by
    rw [kleinRelWord_def]
    have hinv : FreeGroup.mk [(Gen.a, false)] = (FreeGroup.of Gen.a)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
    change FreeGroup.mk ([(Gen.a, true)] ++ [(Gen.b, true)] ++ [(Gen.a, false)] ++
      [(Gen.b, true)]) = _
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, hinv]
    rfl
  refine ⟨?_, by rw [ckEval_unitRect_neg.2.2]; rfl⟩
  rw [hrect]
  exact dehnArea_eq_one_of_mem_relators (Or.inl (by simp [hmk])) (by simp)

end Papers.arxiv_2204_07383

end
