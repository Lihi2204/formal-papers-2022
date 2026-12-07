module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ComplexCombinatorics
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph

/-!
# Symmetry-Breaking Subdivision Homeomorphism and Combinatorial Trisection

This module completes the formalization of Section 4 (`cp2NineSubdiv` as a $4$-step sequential
stellar subdivision and its $S, T$-equivariant homeomorphism `cp2SubdivToOrig` to
$|\mathbb{CP}^2_9|$) and formalizes the combinatorial trisection decomposition of Section 5 of
Richard Evan Schwartz's *Trisecting the $9$-vertex complex projective plane* (`arXiv:2205.00595v4`).

## Main declarations

* `CP2Nine.cp2SubdivBase`, `CP2Nine.cp2SubdivStep1`..`CP2Nine.cp2SubdivStep4`,
  `CP2Nine.cp2NineSubdiv_eq_stellarSubdivision`: identification of `cp2NineSubdiv` with the
  $4$-step sequential stellar subdivision starring `{1, 4, 7}`, `{1, 4}`, `{1, 7}`, `{4, 7}`.
* `CP2Nine.cp2SubdivToOrig`: explicit $S, T$-equivariant homeomorphism
  $|\mathrm{subdiv}(\mathbb{CP}^2_9)| \simeq_t |\mathbb{CP}^2_9|$ with exact barycentric formula.
* `CP2Nine.cp2B`, `CP2Nine.cp2BSet`, `CP2Nine.isCone_cp2B`, `CP2Nine.disjoint_interior_cp2BSet`:
  the three $26$-facet cones $B_1, B_4, B_7$, covering $|\mathrm{subdiv}(\mathbb{CP}^2_9)|$
  with pairwise disjoint interiors.
* `CP2Nine.B14`, `CP2Nine.B17`, `CP2Nine.B47`, `CP2Nine.B14Prime`, `CP2Nine.B14DoublePrime`,
  `CP2Nine.link_B14DoublePrime_mid14_counts`, `CP2Nine.link_cp2B_zero`: the $13$-tetrahedron
  intersection $B_{14} = B_{14}' \cup B_{14}''$, the $S$-orbit decomposition of $\partial B_1$,
  and the $10$-triangle $2$-sphere link of `[14]` in $B_{14}''$.
* `CP2Nine.B147`, `CP2Nine.B147Triangles`, `CP2Nine.torus7`,
  `CP2Nine.torus7RealizationHomeomorphB147`: the $14$-triangle central torus
  $B_{147} = \partial B_{14} \cong T^2_7$.

## Source correspondence
* `CP2paper.tex` (`arXiv:2205.00595v4`), Section 4
  (lines 433–454) and Section 5 (lines 455–514, 520–558).
## Formalization Notes
None for the formalized Section 4–5 combinatorial statements.
-/
@[expose] public section
namespace Papers.arxiv_2205_00595.CP2Nine
open Finset
/-! ### Section 4 (cont.): 4-step sequential stellar subdivision and homeomorphism -/
private theorem stellarSubdivision_ofFacetsFinset {ι : Type*} [DecidableEq ι]
    (F : Finset (Finset ι)) (P : Finset ι) (v : ι) (hP : P.Nonempty) (hf : ∀ f ∈ F, v ∉ f) :
    (ofFacetsFinset F).stellarSubdivision P v =
      ofFacetsFinset (F.biUnion fun f =>
        if P ⊆ f then P.image fun a => insert v (f.erase a) else {f}) := by
  refine SetLike.ext fun τ => ?_
  rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff, mem_ofFacetsFinset_iff,
    mem_ofFacetsFinset_iff, mem_ofFacetsFinset_iff]
  simp only [Finset.mem_biUnion]
  constructor
  · rintro (⟨hvτ, ⟨hτ, f, hfF, hτf⟩, hPτ⟩ | ⟨hvτ, hPτ, ⟨_, f, hfF, hτPf⟩⟩)
    · by_cases hPf : P ⊆ f
      · obtain ⟨a, haP, haτ⟩ := Finset.not_subset.mp hPτ
        exact ⟨hτ, insert v (f.erase a),
          ⟨f, hfF, by simp only [hPf, ↓reduceIte, mem_image]; exact ⟨a, haP, rfl⟩⟩,
          (Finset.subset_erase.mpr ⟨hτf, haτ⟩).trans (Finset.subset_insert _ _)⟩
      · exact ⟨hτ, f, ⟨f, hfF, by simp only [hPf, ↓reduceIte, mem_singleton]⟩, hτf⟩
    · obtain ⟨a, haP, haτ⟩ := Finset.not_subset.mp hPτ
      have hPf : P ⊆ f := Finset.subset_union_right.trans hτPf
      refine ⟨⟨v, hvτ⟩, insert v (f.erase a),
        ⟨f, hfF, by simp only [hPf, ↓reduceIte, mem_image]; exact ⟨a, haP, rfl⟩⟩, fun x hx => ?_⟩
      by_cases hxv : x = v
      · subst hxv; exact Finset.mem_insert_self _ _
      · have hx' := Finset.mem_erase.mpr ⟨hxv, hx⟩
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun h => haτ (h ▸ hx'), hτPf (Finset.mem_union_left _ hx')⟩)
  · rintro ⟨hτ, g, ⟨f, hfF, hg⟩, hτg⟩
    by_cases hPf : P ⊆ f
    · simp only [hPf, ↓reduceIte, Finset.mem_image] at hg; obtain ⟨a, haP, rfl⟩ := hg
      have ha_n : a ∉ τ := fun haτ => by
        rcases Finset.mem_insert.mp (hτg haτ) with hav | haf
        · exact hf f hfF (hav ▸ hPf haP)
        · exact (Finset.mem_erase.mp haf).1 rfl
      by_cases hvτ : v ∈ τ
      · right; refine ⟨hvτ, fun hs => ha_n (Finset.mem_erase.mp (hs haP)).2,
          ⟨hP.mono Finset.subset_union_right, f, hfF, Finset.union_subset (fun x hx => ?_) hPf⟩⟩
        rcases Finset.mem_insert.mp (hτg (Finset.mem_erase.mp hx).2) with h | h
        · exact absurd h (Finset.mem_erase.mp hx).1
        · exact (Finset.mem_erase.mp h).2
      · left; refine ⟨hvτ, ⟨hτ, f, hfF, fun x hx => ?_⟩, fun hs => ha_n (hs haP)⟩
        rcases Finset.mem_insert.mp (hτg hx) with rfl | hxf
        · exact absurd hx hvτ
        · exact (Finset.mem_erase.mp hxf).2
    · simp only [hPf, ↓reduceIte, Finset.mem_singleton] at hg; subst hg
      left; exact ⟨fun hv => hf g hfF (hτg hv), ⟨hτ, g, hfF, hτg⟩, fun hs => hPf (hs.trans hτg)⟩
/-- The original $\mathbb{CP}^2_9$ embedded in `CP2SubdivVertex` via `CP2SubdivVertex.orig`. -/
def cp2SubdivBase : PreAbstractSimplicialComplex CP2SubdivVertex :=
  cp2Nine.toPreAbstractSimplicialComplex.map CP2SubdivVertex.orig
/-- Step 1 of the sequential stellar subdivision: star `{1, 4, 7}` at `[147]`. -/
def cp2SubdivStep1 : PreAbstractSimplicialComplex CP2SubdivVertex :=
  cp2SubdivBase.stellarSubdivision {.orig 0, .orig 3, .orig 6} .center147
/-- Step 2 of the sequential stellar subdivision: star `{1, 4}` at `[14]`. -/
def cp2SubdivStep2 : PreAbstractSimplicialComplex CP2SubdivVertex :=
  cp2SubdivStep1.stellarSubdivision {.orig 0, .orig 3} .mid14
/-- Step 3 of the sequential stellar subdivision: star `{1, 7}` at `[17]`. -/
def cp2SubdivStep3 : PreAbstractSimplicialComplex CP2SubdivVertex :=
  cp2SubdivStep2.stellarSubdivision {.orig 0, .orig 6} .mid17
/-- Step 4 of the sequential stellar subdivision: star `{4, 7}` at `[47]`. -/
def cp2SubdivStep4 : PreAbstractSimplicialComplex CP2SubdivVertex :=
  cp2SubdivStep3.stellarSubdivision {.orig 3, .orig 6} .mid47
private def stellarMaskStep (L : List ℕ) (P : List (Fin 13)) (v : Fin 13) : List ℕ :=
  let pm := maskOfFinList P
  L.flatMap fun m =>
    if m &&& pm == pm then P.map fun a => (maskErase m a.val) ||| (2 ^ v.val) else [m]
private lemma stellarStep_masks_eq (L : List ℕ) (_hL : ∀ m ∈ L, m < 2 ^ 13)
    (P : List (Fin 13)) (hP : P ≠ []) (v : Fin 13)
    (hv : L.all (fun m => !m.testBit v.val) = true) :
    (ofFacetsFinset (L.map finsetOfSubdivMask).toFinset).stellarSubdivision
        ((P.map subdivVertexEquivFin13.symm).toFinset) (subdivVertexEquivFin13.symm v) =
      ofFacetsFinset ((stellarMaskStep L P v).map finsetOfSubdivMask).toFinset := by
  let Pv := (P.map subdivVertexEquivFin13.symm).toFinset
  have hPv_eq : Pv = finsetOfSubdivMask (maskOfFinList P) :=
    (finsetOfSubdivMask_maskOfFinList P).symm
  have hPne : Pv.Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil P hP
    exact ⟨subdivVertexEquivFin13.symm a, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩)⟩
  have hf : ∀ f ∈ (L.map finsetOfSubdivMask).toFinset, subdivVertexEquivFin13.symm v ∉ f := by
    intro f hf hm; rw [List.mem_toFinset, List.mem_map] at hf; obtain ⟨m, hmL, rfl⟩ := hf
    rw [mem_finsetOfSubdivMask_iff, subdivVertexEquivFin13.apply_symm_apply] at hm
    have := List.all_eq_true.mp hv m hmL; simp [hm] at this
  have hiff : ∀ m : ℕ, (finsetOfSubdivMask (maskOfFinList P) ⊆ finsetOfSubdivMask m) ↔
      ((m &&& maskOfFinList P == maskOfFinList P) = true) := fun m => by
    rw [finsetOfSubdivMask_subset_iff (maskOfFinList_lt P), Nat.and_comm]
  rw [stellarSubdivision_ofFacetsFinset _ _ _ hPne hf]; congr 1; ext g
  simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map, stellarMaskStep, List.mem_flatMap]
  constructor
  · rintro ⟨_, ⟨m, hmL, rfl⟩, hg⟩; simp only [hPv_eq, hiff] at hg
    by_cases hsub : (m &&& maskOfFinList P == maskOfFinList P) = true
    · simp only [hsub, ↓reduceIte, Finset.mem_image] at hg; obtain ⟨u, huP, rfl⟩ := hg
      have huP' : u ∈ Pv := hPv_eq ▸ huP
      rw [List.mem_toFinset, List.mem_map] at huP'; obtain ⟨a, haP, rfl⟩ := huP'
      refine ⟨(maskErase m a.val) ||| (2 ^ v.val), ⟨m, hmL, ?_⟩, ?_⟩
      · simp only [hsub, ↓reduceIte, List.mem_map]; exact ⟨a, haP, rfl⟩
      · rw [finsetOfSubdivMask_or, finsetOfSubdivMask_erase,
          subdivVertexEquivFin13.apply_symm_apply, finsetOfSubdivMask_singleton_bit,
          Finset.union_comm]
        ext; simp
    · simp only [hsub, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hg; subst hg
      exact ⟨m, ⟨m, hmL, by simp [hsub]⟩, rfl⟩
  · rintro ⟨k, ⟨m, hmL, hk⟩, rfl⟩; refine ⟨finsetOfSubdivMask m, ⟨m, hmL, rfl⟩, ?_⟩
    simp only [hPv_eq, hiff]
    by_cases hsub : (m &&& maskOfFinList P == maskOfFinList P) = true
    · simp only [hsub, ↓reduceIte, List.mem_map] at hk; obtain ⟨a, haP, rfl⟩ := hk
      simp only [hsub, ↓reduceIte, Finset.mem_image]
      refine ⟨subdivVertexEquivFin13.symm a,
        hPv_eq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, haP, rfl⟩), ?_⟩
      rw [finsetOfSubdivMask_or, finsetOfSubdivMask_erase, subdivVertexEquivFin13.apply_symm_apply,
        finsetOfSubdivMask_singleton_bit, Finset.union_comm]; ext; simp
    · simp only [hsub, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hk; subst hk
      simp [hsub]
private def cp2Step1Masks : List ℕ := stellarMaskStep cp2NineFacetMasks [0, 3, 6] 12
private def cp2Step2Masks : List ℕ := stellarMaskStep cp2Step1Masks [0, 3] 9
private def cp2Step3Masks : List ℕ := stellarMaskStep cp2Step2Masks [0, 6] 10
private def cp2Step4Masks : List ℕ := stellarMaskStep cp2Step3Masks [3, 6] 11

private def cp2Step1Lit : List ℕ :=
  [403, 158, 242, 391, 62, 496, 421, 302, 372, 410, 214, 179, 398, 118, 433, 428, 358, 309, 59,
   472, 199, 61, 488, 327, 283, 220, 227, 173, 362, 341, 4202, 4195, 4139, 4440, 4433, 4377, 4300,
   4293, 4237, 4328, 4321, 4265, 4426, 4419, 4363, 4188, 4181, 4125]
private def cp2Step2Lit : List ℕ :=
  [403, 158, 242, 391, 62, 496, 421, 302, 372, 410, 214, 179, 398, 118, 433, 428, 358, 309, 570,
   563, 472, 199, 572, 565, 488, 327, 794, 787, 220, 227, 684, 677, 362, 341, 4202, 4195, 4650,
   4643, 4440, 4433, 4888, 4881, 4300, 4293, 4748, 4741, 4328, 4321, 4776, 4769, 4426, 4419, 4874,
   4867, 4188, 4181, 4636, 4629]
private def cp2Step3Lit : List ℕ :=
  [403, 158, 242, 391, 62, 496, 421, 302, 372, 410, 214, 179, 398, 118, 433, 428, 358, 309, 570,
   563, 472, 1222, 1159, 572, 565, 488, 1350, 1287, 794, 787, 220, 1250, 1187, 684, 677, 362, 1364,
   1301, 4202, 5218, 5155, 4650, 4643, 4440, 5456, 5393, 4888, 4881, 4300, 5316, 5253, 4748, 4741,
   4328, 5344, 5281, 4776, 4769, 4426, 5442, 5379, 4874, 4867, 4188, 5204, 5141, 4636, 4629]
private def cp2Step4Lit : List ℕ :=
  [403, 158, 242, 391, 62, 496, 421, 302, 372, 410, 214, 179, 398, 118, 433, 428, 358, 309, 570,
   563, 2512, 2456, 1222, 1159, 572, 565, 2528, 2472, 1350, 1287, 794, 787, 2260, 2204, 1250, 1187,
   684, 677, 2402, 2346, 1364, 1301, 6242, 6186, 5218, 5155, 4650, 4643, 6480, 6424, 5456, 5393,
   4888, 4881, 6340, 6284, 5316, 5253, 4748, 4741, 6368, 6312, 5344, 5281, 4776, 4769, 6466, 6410,
   5442, 5379, 4874, 4867, 6228, 6172, 5204, 5141, 4636, 4629]
private def cp2SubdivLit : List ℕ :=
  [403, 158, 242, 391, 62, 496, 421, 302, 372, 410, 214, 179, 398, 118, 433, 428, 358, 309, 563,
   570, 2456, 2512, 1159, 1222, 565, 572, 2472, 2528, 1287, 1350, 787, 794, 2204, 2260, 1187, 1250,
   677, 684, 2346, 2402, 1301, 1364, 4643, 5155, 4650, 6186, 5218, 6242, 4881, 5393, 4888, 6424,
   5456, 6480, 4741, 5253, 4748, 6284, 5316, 6340, 4769, 5281, 4776, 6312, 5344, 6368, 4867, 5379,
   4874, 6410, 5442, 6466, 4629, 5141, 4636, 6172, 5204, 6228]

private lemma cp2Step1Masks_eq : cp2Step1Masks = cp2Step1Lit := by decide
private lemma cp2Step2Masks_eq : cp2Step2Masks = cp2Step2Lit := by
  rw [cp2Step2Masks, cp2Step1Masks_eq]; decide
private lemma cp2Step3Masks_eq : cp2Step3Masks = cp2Step3Lit := by
  rw [cp2Step3Masks, cp2Step2Masks_eq]; decide
private lemma cp2Step4Masks_eq : cp2Step4Masks = cp2Step4Lit := by
  rw [cp2Step4Masks, cp2Step3Masks_eq]; decide
private lemma cp2NineSubdivMasks_eq : cp2NineSubdivMasks = cp2SubdivLit := by decide

private lemma cp2SubdivBase_eq_masks :
    cp2SubdivBase = ofFacetsFinset (cp2NineFacetMasks.map finsetOfSubdivMask).toFinset := by
  rw [cp2SubdivBase, cp2Nine_def, map_ofFacetsFinset, cp2NineFacets_eq_masks]
  have heq : ∀ m ∈ cp2NineFacetMasks,
      (finsetOfMask 9 m).image CP2SubdivVertex.orig = finsetOfSubdivMask m := by
    intro m hm; ext v
    simp only [Finset.mem_image, mem_finsetOfSubdivMask_iff, mem_finsetOfMask_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hv; cases v with
      | orig i => exact ⟨i, hv, rfl⟩
      | mid14 =>
        have ht := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (cp2NineFacetMasks_lt hm) (by decide : 2 ^ 9 ≤ 2 ^ 9))
        simp [subdivVertexEquivFin13_mid14, ht] at hv
      | mid17 =>
        have ht := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (cp2NineFacetMasks_lt hm) (by decide : 2 ^ 9 ≤ 2 ^ 10))
        simp [subdivVertexEquivFin13_mid17, ht] at hv
      | mid47 =>
        have ht := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (cp2NineFacetMasks_lt hm) (by decide : 2 ^ 9 ≤ 2 ^ 11))
        simp [subdivVertexEquivFin13_mid47, ht] at hv
      | center147 =>
        have ht := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (cp2NineFacetMasks_lt hm) (by decide : 2 ^ 9 ≤ 2 ^ 12))
        simp [subdivVertexEquivFin13_center147, ht] at hv
  apply congrArg ofFacetsFinset; ext s
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  exact ⟨by rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨m, hm, (heq m hm).symm⟩,
    by rintro ⟨m, hm, rfl⟩; exact ⟨finsetOfMask 9 m, ⟨m, hm, rfl⟩, heq m hm⟩⟩

private lemma cp2Step_eq_masks (K : PreAbstractSimplicialComplex CP2SubdivVertex)
    (L Lit : List ℕ) (P : List (Fin 13)) (v : Fin 13) (Pv : Finset CP2SubdivVertex)
    (hK : K = ofFacetsFinset (L.map finsetOfSubdivMask).toFinset)
    (hL : L = Lit) (hlt : Lit.all (fun x => decide (x < 2 ^ 13)) = true)
    (hP : P ≠ []) (hv : Lit.all (fun m => !m.testBit v.val) = true)
    (hPv : (P.map subdivVertexEquivFin13.symm).toFinset = Pv) :
    K.stellarSubdivision Pv (subdivVertexEquivFin13.symm v) =
      ofFacetsFinset ((stellarMaskStep L P v).map finsetOfSubdivMask).toFinset := by
  have h1 := stellarStep_masks_eq L (fun m hm => of_decide_eq_true (List.all_eq_true.mp hlt m
    (hL ▸ hm))) P hP v (by rw [hL]; exact hv)
  rwa [hPv, ← hK] at h1
private lemma cp2SubdivStep1_eq_masks :
    cp2SubdivStep1 = ofFacetsFinset (cp2Step1Masks.map finsetOfSubdivMask).toFinset :=
  cp2Step_eq_masks _ _ cp2NineFacetMasks [0, 3, 6] 12 _ cp2SubdivBase_eq_masks rfl (by decide)
    (by decide) (by decide) (by
      ext v; rcases v with i | _ | _ | _ | _ <;> [fin_cases i; skip; skip; skip; skip] <;>
        simp [Equiv.eq_symm_apply])
private lemma cp2SubdivStep2_eq_masks :
    cp2SubdivStep2 = ofFacetsFinset (cp2Step2Masks.map finsetOfSubdivMask).toFinset :=
  cp2Step_eq_masks _ _ cp2Step1Lit [0, 3] 9 _ cp2SubdivStep1_eq_masks cp2Step1Masks_eq (by decide)
    (by decide) (by decide) (by
      ext v; rcases v with i | _ | _ | _ | _ <;> [fin_cases i; skip; skip; skip; skip] <;>
        simp [Equiv.eq_symm_apply])
private lemma cp2SubdivStep3_eq_masks :
    cp2SubdivStep3 = ofFacetsFinset (cp2Step3Masks.map finsetOfSubdivMask).toFinset :=
  cp2Step_eq_masks _ _ cp2Step2Lit [0, 6] 10 _ cp2SubdivStep2_eq_masks cp2Step2Masks_eq (by decide)
    (by decide) (by decide) (by
      ext v; rcases v with i | _ | _ | _ | _ <;> [fin_cases i; skip; skip; skip; skip] <;>
        simp [Equiv.eq_symm_apply])
private lemma cp2SubdivStep4_eq_masks :
    cp2SubdivStep4 = ofFacetsFinset (cp2Step4Masks.map finsetOfSubdivMask).toFinset :=
  cp2Step_eq_masks _ _ cp2Step3Lit [3, 6] 11 _ cp2SubdivStep3_eq_masks cp2Step3Masks_eq (by decide)
    (by decide) (by decide) (by
      ext v; rcases v with i | _ | _ | _ | _ <;> [fin_cases i; skip; skip; skip; skip] <;>
        simp [Equiv.eq_symm_apply])

/-- The symmetry-breaking subdivision equals the $4$-step sequential stellar subdivision of
`cp2Nine` embedded via `CP2SubdivVertex.orig`. -/
theorem cp2NineSubdiv_eq_stellarSubdivision :
    cp2NineSubdiv.toPreAbstractSimplicialComplex = cp2SubdivStep4 := by
  rw [cp2NineSubdiv_def, cp2NineSubdivFacets_eq_masks, cp2SubdivStep4_eq_masks,
    cp2Step4Masks_eq, cp2NineSubdivMasks_eq]
  have hf1 : (cp2SubdivLit.take 39).all (fun x => decide (x ∈ cp2Step4Lit)) = true := by decide
  have hf2 : (cp2SubdivLit.drop 39).all (fun x => decide (x ∈ cp2Step4Lit)) = true := by decide
  have hb1 : (cp2Step4Lit.take 39).all (fun x => decide (x ∈ cp2SubdivLit)) = true := by decide
  have hb2 : (cp2Step4Lit.drop 39).all (fun x => decide (x ∈ cp2SubdivLit)) = true := by decide
  have hf : ∀ m ∈ cp2SubdivLit, m ∈ cp2Step4Lit := fun m hm => by
    rw [← List.take_append_drop 39 cp2SubdivLit, List.mem_append] at hm
    exact of_decide_eq_true (hm.elim (List.all_eq_true.mp hf1 m) (List.all_eq_true.mp hf2 m))
  have hb : ∀ m ∈ cp2Step4Lit, m ∈ cp2SubdivLit := fun m hm => by
    rw [← List.take_append_drop 39 cp2Step4Lit, List.mem_append] at hm
    exact of_decide_eq_true (hm.elim (List.all_eq_true.mp hb1 m) (List.all_eq_true.mp hb2 m))
  apply congrArg ofFacetsFinset; ext s; simp only [List.mem_toFinset, List.mem_map]
  exact ⟨by rintro ⟨m, hm, rfl⟩; exact ⟨m, hf m hm, rfl⟩,
    by rintro ⟨m, hm, rfl⟩; exact ⟨m, hb m hm, rfl⟩⟩

private lemma notMem_ofFacetsFinset_singleton {L : List ℕ} (v : Fin 13)
    (hv : L.all (fun m => !m.testBit v.val) = true) :
    ({subdivVertexEquivFin13.symm v} : Finset CP2SubdivVertex) ∉
      ofFacetsFinset (L.map finsetOfSubdivMask).toFinset := by
  rintro ⟨_, f, hf, hsub⟩
  rw [List.mem_toFinset, List.mem_map] at hf; obtain ⟨m, hmL, rfl⟩ := hf
  have hmem := hsub (Finset.mem_singleton_self _)
  rw [mem_finsetOfSubdivMask_iff, subdivVertexEquivFin13.apply_symm_apply] at hmem
  have := List.all_eq_true.mp hv m hmL; simp [hmem] at this

private lemma mem_cp2Subdiv_pair {L : List ℕ} (m : ℕ) (hm : m ∈ L) {a b : Fin 9}
    (ha : m.testBit a.val = true) (hb : m.testBit b.val = true) :
    ({.orig a, .orig b} : Finset CP2SubdivVertex) ∈
      ofFacetsFinset (L.map finsetOfSubdivMask).toFinset := by
  refine ⟨by simp, finsetOfSubdivMask m, List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, hm, rfl⟩),
    fun x hx => ?_⟩
  rw [mem_finsetOfSubdivMask_iff]
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · simpa [subdivVertexEquivFin13_orig] using ha
  · rw [Finset.mem_singleton.mp hx']; simpa [subdivVertexEquivFin13_orig] using hb

/-- The core triangle `{1, 4, 7}` is a face of `CP2Nine.cp2SubdivBase`. -/
theorem mem_cp2SubdivBase_147 :
    ({.orig 0, .orig 3, .orig 6} : Finset CP2SubdivVertex) ∈ cp2SubdivBase := by
  rw [cp2SubdivBase_eq_masks]
  refine ⟨by simp, finsetOfSubdivMask (maskOfFinList ([0, 3, 6, 1, 5] : List (Fin 13))),
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, by decide, rfl⟩), fun x hx => ?_⟩
  rw [mem_finsetOfSubdivMask_iff]
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · decide
  · rcases Finset.mem_insert.mp hx' with rfl | hx'' <;>
      [decide; (rw [Finset.mem_singleton.mp hx'']; decide)]

/-- The barycenter `[147]` is fresh in `CP2Nine.cp2SubdivBase`. -/
theorem center147_notMem_base : ({.center147} : Finset CP2SubdivVertex) ∉ cp2SubdivBase := by
  rw [cp2SubdivBase_eq_masks]; exact notMem_ofFacetsFinset_singleton 12 (by decide)
/-- The core edge `{1, 4}` is a face of `CP2Nine.cp2SubdivStep1`. -/
theorem mem_cp2SubdivStep1_14 : ({.orig 0, .orig 3} : Finset CP2SubdivVertex) ∈ cp2SubdivStep1 := by
  rw [cp2SubdivStep1_eq_masks, cp2Step1Masks_eq]
  exact mem_cp2Subdiv_pair 59 (by decide) (by decide) (by decide)
/-- The midpoint `[14]` is fresh in `CP2Nine.cp2SubdivStep1`. -/
theorem mid14_notMem_step1 : ({.mid14} : Finset CP2SubdivVertex) ∉ cp2SubdivStep1 := by
  rw [cp2SubdivStep1_eq_masks, cp2Step1Masks_eq]
  exact notMem_ofFacetsFinset_singleton 9 (by decide)
/-- The core edge `{1, 7}` is a face of `CP2Nine.cp2SubdivStep2`. -/
theorem mem_cp2SubdivStep2_17 : ({.orig 0, .orig 6} : Finset CP2SubdivVertex) ∈ cp2SubdivStep2 := by
  rw [cp2SubdivStep2_eq_masks, cp2Step2Masks_eq]
  exact mem_cp2Subdiv_pair 4293 (by decide) (by decide) (by decide)
/-- The midpoint `[17]` is fresh in `CP2Nine.cp2SubdivStep2`. -/
theorem mid17_notMem_step2 : ({.mid17} : Finset CP2SubdivVertex) ∉ cp2SubdivStep2 := by
  rw [cp2SubdivStep2_eq_masks, cp2Step2Masks_eq]
  exact notMem_ofFacetsFinset_singleton 10 (by decide)
/-- The core edge `{4, 7}` is a face of `CP2Nine.cp2SubdivStep3`. -/
theorem mem_cp2SubdivStep3_47 : ({.orig 3, .orig 6} : Finset CP2SubdivVertex) ∈ cp2SubdivStep3 := by
  rw [cp2SubdivStep3_eq_masks, cp2Step3Masks_eq]
  exact mem_cp2Subdiv_pair 4328 (by decide) (by decide) (by decide)
/-- The midpoint `[47]` is fresh in `CP2Nine.cp2SubdivStep3`. -/
theorem mid47_notMem_step3 : ({.mid47} : Finset CP2SubdivVertex) ∉ cp2SubdivStep3 := by
  rw [cp2SubdivStep3_eq_masks, cp2Step3Masks_eq]
  exact notMem_ofFacetsFinset_singleton 11 (by decide)

/-- Ambient realization equivalence for `CP2Nine.cp2NineSubdiv`. -/
noncomputable def cp2SubdivAmbientHomeo :
    AbstractSimplicialComplex.Realization cp2NineSubdiv ≃ₜ
      {x : AbstractSimplicialComplex.Realization
        (⊤ : AbstractSimplicialComplex CP2SubdivVertex) // x.1.support ∈ cp2SubdivStep4} :=
  cp2NineSubdiv.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.refl CP2SubdivVertex)
    (by rw [← cp2NineSubdiv_eq_stellarSubdivision]; exact PreAbstractSimplicialComplex.map_id)
    rfl (by rw [← cp2NineSubdiv_eq_stellarSubdivision]; exact PreAbstractSimplicialComplex.le_top _)

/-- Step-4 stellar-subdivision homeomorphism (`{4, 7} ↦ [47]`). -/
noncomputable def cp2SubdivStepHomeo4 :
    {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex CP2SubdivVertex) //
        x.1.support ∈ cp2SubdivStep4} ≃ₜ
      {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex CP2SubdivVertex) //
        x.1.support ∈ cp2SubdivStep3} :=
  (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    mem_cp2SubdivStep3_47 mid47_notMem_step3
    (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose

/-- Step-3 stellar-subdivision homeomorphism (`{1, 7} ↦ [17]`). -/
noncomputable def cp2SubdivStepHomeo3 :
    {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex CP2SubdivVertex) //
        x.1.support ∈ cp2SubdivStep3} ≃ₜ
      {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex CP2SubdivVertex) //
        x.1.support ∈ cp2SubdivStep2} :=
  (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    mem_cp2SubdivStep2_17 mid17_notMem_step2
    (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose

/-- Step-2 stellar-subdivision homeomorphism (`{1, 4} ↦ [14]`). -/
noncomputable def cp2SubdivStepHomeo2 :
    {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex CP2SubdivVertex) //
        x.1.support ∈ cp2SubdivStep2} ≃ₜ
      {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex CP2SubdivVertex) //
        x.1.support ∈ cp2SubdivStep1} :=
  (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    mem_cp2SubdivStep1_14 mid14_notMem_step1
    (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose

/-- Step-1 stellar-subdivision homeomorphism (`{1, 4, 7} ↦ [147]`). -/
noncomputable def cp2SubdivStepHomeo1 :
    {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex CP2SubdivVertex) //
        x.1.support ∈ cp2SubdivStep1} ≃ₜ
      {x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex CP2SubdivVertex) //
        x.1.support ∈ cp2SubdivBase} :=
  (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
    mem_cp2SubdivBase_147 center147_notMem_base
    (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose

/-- Ambient realization equivalence for `CP2Nine.cp2Nine` embedded via `orig`. -/
noncomputable def cp2OrigAmbientHomeo :
    AbstractSimplicialComplex.Realization cp2Nine ≃ₜ
      {y : AbstractSimplicialComplex.Realization
        (⊤ : AbstractSimplicialComplex CP2SubdivVertex) // y.1.support ∈ cp2SubdivBase} :=
  cp2Nine.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    ⟨CP2SubdivVertex.orig, orig_injective⟩ rfl rfl (PreAbstractSimplicialComplex.le_top _)

/-- The explicit homeomorphism $|\mathrm{subdiv}(\mathbb{CP}^2_9)| \simeq_t |\mathbb{CP}^2_9|$
obtained by composing the $4$ stellar-subdivision homeomorphisms. -/
noncomputable def cp2SubdivToOrig :
    AbstractSimplicialComplex.Realization cp2NineSubdiv ≃ₜ
      AbstractSimplicialComplex.Realization cp2Nine :=
  cp2SubdivAmbientHomeo.trans
    (cp2SubdivStepHomeo4.trans
      (cp2SubdivStepHomeo3.trans
        (cp2SubdivStepHomeo2.trans
          (cp2SubdivStepHomeo1.trans cp2OrigAmbientHomeo.symm))))

/-- Exact barycentric coordinate formula for `CP2Nine.cp2SubdivToOrig`. -/
theorem cp2SubdivToOrig_apply_coord
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) (i : Fin 9) :
    (cp2SubdivToOrig x : Fin 9 →₀ ℝ) i =
      x.1 (.orig i) +
        (if i = 0 ∨ i = 3 then x.1 .mid14 / 2 else 0) +
        (if i = 0 ∨ i = 6 then x.1 .mid17 / 2 else 0) +
        (if i = 3 ∨ i = 6 then x.1 .mid47 / 2 else 0) +
        (if i = 0 ∨ i = 3 ∨ i = 6 then x.1 .center147 / 3 else 0) := by
  have hs := PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val
    cp2Nine.toPreAbstractSimplicialComplex ⟨CP2SubdivVertex.orig, orig_injective⟩
    (R := cp2SubdivBase) rfl rfl (PreAbstractSimplicialComplex.le_top _)
  have hbase : ∀ y : {y : AbstractSimplicialComplex.Realization
      (⊤ : AbstractSimplicialComplex CP2SubdivVertex) // y.1.support ∈ cp2SubdivBase},
      (cp2OrigAmbientHomeo.symm y : Fin 9 →₀ ℝ) i = y.1.1 (.orig i) := fun y => by
    rw [cp2OrigAmbientHomeo, hs y]; exact Finsupp.comapDomain_apply _ _ _ _
  have hv4 : ∀ y : {x : AbstractSimplicialComplex.Realization
      (⊤ : AbstractSimplicialComplex CP2SubdivVertex) // x.1.support ∈ cp2SubdivStep4},
      (cp2SubdivStepHomeo4 y).1.1 =
        ({.orig 3, .orig 6} : Finset CP2SubdivVertex).stellarSubdivisionLinearMap
          .mid47 y.1.1 :=
    (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
      mem_cp2SubdivStep3_47 mid47_notMem_step3
      (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose_spec
  have hv3 : ∀ y : {x : AbstractSimplicialComplex.Realization
      (⊤ : AbstractSimplicialComplex CP2SubdivVertex) // x.1.support ∈ cp2SubdivStep3},
      (cp2SubdivStepHomeo3 y).1.1 =
        ({.orig 0, .orig 6} : Finset CP2SubdivVertex).stellarSubdivisionLinearMap
          .mid17 y.1.1 :=
    (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
      mem_cp2SubdivStep2_17 mid17_notMem_step2
      (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose_spec
  have hv2 : ∀ y : {x : AbstractSimplicialComplex.Realization
      (⊤ : AbstractSimplicialComplex CP2SubdivVertex) // x.1.support ∈ cp2SubdivStep2},
      (cp2SubdivStepHomeo2 y).1.1 =
        ({.orig 0, .orig 3} : Finset CP2SubdivVertex).stellarSubdivisionLinearMap
          .mid14 y.1.1 :=
    (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
      mem_cp2SubdivStep1_14 mid14_notMem_step1
      (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose_spec
  have hv1 : ∀ y : {x : AbstractSimplicialComplex.Realization
      (⊤ : AbstractSimplicialComplex CP2SubdivVertex) // x.1.support ∈ cp2SubdivStep1},
      (cp2SubdivStepHomeo1 y).1.1 =
        ({.orig 0, .orig 3, .orig 6} : Finset CP2SubdivVertex).stellarSubdivisionLinearMap
          .center147 y.1.1 :=
    (PreAbstractSimplicialComplex.exists_homeomorph_stellarSubdivision
      mem_cp2SubdivBase_147 center147_notMem_base
      (PreAbstractSimplicialComplex.le_top _) (PreAbstractSimplicialComplex.le_top _)).choose_spec
  have h0 : (cp2SubdivAmbientHomeo x).1.1 = x.1 := by
    rw [cp2SubdivAmbientHomeo, PreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val,
      Function.Embedding.coe_refl, Finsupp.mapDomain_id]
  rw [cp2SubdivToOrig, Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.trans_apply, Homeomorph.trans_apply, hbase, hv1, hv2, hv3, hv4, h0]
  have hc147 : ({.orig 0, .orig 3, .orig 6} : Finset CP2SubdivVertex).card = 3 := by decide
  have hc14 : ({.orig 0, .orig 3} : Finset CP2SubdivVertex).card = 2 := by decide
  have hc17 : ({.orig 0, .orig 6} : Finset CP2SubdivVertex).card = 2 := by decide
  have hc47 : ({.orig 3, .orig 6} : Finset CP2SubdivVertex).card = 2 := by decide
  simp only [Finset.stellarSubdivisionLinearMap_apply, hc147, hc14, hc17, hc47,
    Finset.mem_insert, Finset.mem_singleton, CP2SubdivVertex.orig.injEq]
  norm_num; fin_cases i <;> simp <;> ring

/-- `CP2Nine.cp2SubdivToOrig` fixes every original vertex. -/
@[simp] theorem cp2SubdivToOrig_orig (i : Fin 9) :
    cp2SubdivToOrig (AbstractSimplicialComplex.vertex cp2NineSubdiv (.orig i)) =
      AbstractSimplicialComplex.vertex cp2Nine i := by
  apply Subtype.ext; ext j; rw [cp2SubdivToOrig_apply_coord]
  simp only [AbstractSimplicialComplex.vertex_val, Finsupp.single_apply,
    CP2SubdivVertex.orig.injEq]
  fin_cases i <;> fin_cases j <;> simp

/-- `CP2Nine.cp2SubdivToOrig` maps `[14]` to $(v_1 + v_4)/2$. -/
@[simp] theorem cp2SubdivToOrig_mid14 :
    (cp2SubdivToOrig (AbstractSimplicialComplex.vertex cp2NineSubdiv .mid14) : Fin 9 →₀ ℝ) =
      (1 / 2 : ℝ) • ((AbstractSimplicialComplex.vertex cp2Nine 0 : Fin 9 →₀ ℝ) +
        (AbstractSimplicialComplex.vertex cp2Nine 3 : Fin 9 →₀ ℝ)) := by
  ext j; rw [cp2SubdivToOrig_apply_coord]; simp only [AbstractSimplicialComplex.vertex_val,
    Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, Finsupp.single_apply,
    smul_eq_mul]; fin_cases j <;> norm_num
/-- `CP2Nine.cp2SubdivToOrig` maps `[17]` to $(v_1 + v_7)/2$. -/
@[simp] theorem cp2SubdivToOrig_mid17 :
    (cp2SubdivToOrig (AbstractSimplicialComplex.vertex cp2NineSubdiv .mid17) : Fin 9 →₀ ℝ) =
      (1 / 2 : ℝ) • ((AbstractSimplicialComplex.vertex cp2Nine 0 : Fin 9 →₀ ℝ) +
        (AbstractSimplicialComplex.vertex cp2Nine 6 : Fin 9 →₀ ℝ)) := by
  ext j; rw [cp2SubdivToOrig_apply_coord]; simp only [AbstractSimplicialComplex.vertex_val,
    Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, Finsupp.single_apply,
    smul_eq_mul]; fin_cases j <;> norm_num
/-- `CP2Nine.cp2SubdivToOrig` maps `[47]` to $(v_4 + v_7)/2$. -/
@[simp] theorem cp2SubdivToOrig_mid47 :
    (cp2SubdivToOrig (AbstractSimplicialComplex.vertex cp2NineSubdiv .mid47) : Fin 9 →₀ ℝ) =
      (1 / 2 : ℝ) • ((AbstractSimplicialComplex.vertex cp2Nine 3 : Fin 9 →₀ ℝ) +
        (AbstractSimplicialComplex.vertex cp2Nine 6 : Fin 9 →₀ ℝ)) := by
  ext j; rw [cp2SubdivToOrig_apply_coord]; simp only [AbstractSimplicialComplex.vertex_val,
    Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, Finsupp.single_apply,
    smul_eq_mul]; fin_cases j <;> norm_num
/-- `CP2Nine.cp2SubdivToOrig` maps `[147]` to $(v_1 + v_4 + v_7)/3$. -/
@[simp] theorem cp2SubdivToOrig_center147 :
    (cp2SubdivToOrig (AbstractSimplicialComplex.vertex cp2NineSubdiv .center147) : Fin 9 →₀ ℝ) =
      (1 / 3 : ℝ) • ((AbstractSimplicialComplex.vertex cp2Nine 0 : Fin 9 →₀ ℝ) +
        (AbstractSimplicialComplex.vertex cp2Nine 3 : Fin 9 →₀ ℝ) +
        (AbstractSimplicialComplex.vertex cp2Nine 6 : Fin 9 →₀ ℝ)) := by
  ext j; rw [cp2SubdivToOrig_apply_coord]; simp only [AbstractSimplicialComplex.vertex_val,
    Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, Finsupp.single_apply,
    smul_eq_mul]; fin_cases j <;> norm_num

/-- `CP2Nine.cp2SubdivToOrig` commutes with the $3$-fold symmetry $S$. -/
theorem cp2SubdivToOrig_subdivRealS
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    cp2SubdivToOrig (subdivRealS x) = cp2RealS (cp2SubdivToOrig x) := by
  apply Subtype.ext; ext i; rw [cp2SubdivToOrig_apply_coord, subdivRealS_val, cp2RealS_val]
  have hS9 : ∀ j : Fin 9, Finsupp.mapDomain cp2PermS (cp2SubdivToOrig x).1 j =
      (cp2SubdivToOrig x).1 (cp2PermS.symm j) :=
    fun j => Finsupp.mapDomain_equiv_apply (f := cp2PermS) _ j
  have hS13 : ∀ v : CP2SubdivVertex, Finsupp.mapDomain subdivPermS x.1 v =
      x.1 (subdivPermS.symm v) := fun v => Finsupp.mapDomain_equiv_apply (f := subdivPermS) _ v
  rw [hS9, cp2SubdivToOrig_apply_coord, hS13, hS13, hS13, hS13, hS13]
  fin_cases i <;> simp <;> ring

/-- `CP2Nine.cp2SubdivToOrig` commutes with the involution $T$. -/
theorem cp2SubdivToOrig_subdivRealT
    (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    cp2SubdivToOrig (subdivRealT x) = cp2RealT (cp2SubdivToOrig x) := by
  apply Subtype.ext; ext i; rw [cp2SubdivToOrig_apply_coord, subdivRealT_val, cp2RealT_val]
  have hT9 : ∀ j : Fin 9, Finsupp.mapDomain cp2PermT (cp2SubdivToOrig x).1 j =
      (cp2SubdivToOrig x).1 (cp2PermT.symm j) :=
    fun j => Finsupp.mapDomain_equiv_apply (f := cp2PermT) _ j
  have hT13 : ∀ v : CP2SubdivVertex, Finsupp.mapDomain subdivPermT x.1 v =
      x.1 (subdivPermT.symm v) := fun v => Finsupp.mapDomain_equiv_apply (f := subdivPermT) _ v
  rw [hT9, cp2SubdivToOrig_apply_coord, hT13, hT13, hT13, hT13, hT13]
  simp only [subdivPermT_symm, subdivPermT_orig, subdivPermT_mid14, subdivPermT_mid17,
    subdivPermT_mid47, subdivPermT_center147, cp2PermT_symm, cp2PermT_eq_vec]
  fin_cases i <;> simp

/-! ### Section 5: The three trisection cones $B_1, B_4, B_7$ -/

/-- The $26$ $4$-simplices of `cp2NineSubdivFacets` containing the $j$-th core vertex
(`0 ↦ 1`, `1 ↦ 4`, `2 ↦ 7`). -/
def cp2BFacets (j : Fin 3) : Finset (Finset CP2SubdivVertex) :=
  cp2NineSubdivFacets.filter fun σ => .orig (coreVert j) ∈ σ

private def cp2BMasks (j : Fin 3) : List ℕ :=
  cp2NineSubdivMasks.filter fun m => m.testBit (coreVert j).val

private lemma cp2BFacets_eq_masks (j : Fin 3) :
    cp2BFacets j = ((cp2BMasks j).map finsetOfSubdivMask).toFinset := by
  ext σ; simp only [cp2BFacets, Finset.mem_filter, mem_cp2NineSubdivFacets_iff_mask,
    List.mem_toFinset, List.mem_map, cp2BMasks, List.mem_filter]
  constructor
  · rintro ⟨⟨m, hm, rfl⟩, hmem⟩
    rw [mem_finsetOfSubdivMask_iff] at hmem
    exact ⟨m, ⟨hm, by simpa [subdivVertexEquivFin13_orig] using hmem⟩, rfl⟩
  · rintro ⟨m, ⟨hm, hbit⟩, rfl⟩
    exact ⟨⟨m, hm, rfl⟩, mem_finsetOfSubdivMask_iff.mpr
      (by simpa [subdivVertexEquivFin13_orig] using hbit)⟩

/-- Each cone $B_1, B_4, B_7$ has exactly $26$ $4$-simplices. -/
theorem cp2BFacets_card (j : Fin 3) : (cp2BFacets j).card = 26 := by
  rw [cp2BFacets_eq_masks, List.toFinset_card_of_nodup]
  · rw [List.length_map]; fin_cases j <;> decide
  · exact (cp2NineSubdivMasks_nodup.filter _).map_on fun x hx y hy hxy =>
      finsetOfSubdivMask_injOn (cp2NineSubdivMasks_lt (List.mem_filter.mp hx).1)
        (cp2NineSubdivMasks_lt (List.mem_filter.mp hy).1) hxy

/-- The $j$-th combinatorial trisection piece $B_j$ (`0 ↦ B₁`, `1 ↦ B₄`, `2 ↦ B₇`). -/
def cp2B (j : Fin 3) : PreAbstractSimplicialComplex CP2SubdivVertex := ofFacetsFinset (cp2BFacets j)
/-- Definitional equation for `CP2Nine.cp2B`. -/
theorem cp2B_def (j : Fin 3) : cp2B j = ofFacetsFinset (cp2BFacets j) := rfl
/-- Membership characterization for `CP2Nine.cp2B`. -/
@[simp, grind =] theorem mem_cp2B_iff (j : Fin 3) {σ : Finset CP2SubdivVertex} :
    σ ∈ cp2B j ↔ σ.Nonempty ∧ ∃ τ ∈ cp2BFacets j, σ ⊆ τ := Iff.rfl
/-- Every `cp2B j` is a subprecomplex of `cp2NineSubdiv`. -/
theorem cp2B_le (j : Fin 3) : cp2B j ≤ cp2NineSubdiv.toPreAbstractSimplicialComplex :=
  fun _ ⟨hσ, τ, hτ, hστ⟩ => ⟨hσ, τ, (Finset.mem_filter.mp hτ).1, hστ⟩
/-- Each `cp2B j` is a cone with apex `.orig (coreVert j)`. -/
theorem isCone_cp2B (j : Fin 3) :
    PreAbstractSimplicialComplex.IsCone (cp2B j) (.orig (coreVert j)) where
  apex_mem := by
    obtain ⟨τ, hτ⟩ := Finset.card_pos.mp (by rw [cp2BFacets_card j]; omega)
    exact ⟨Finset.singleton_nonempty _, τ, hτ,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hτ).2⟩
  insert_mem _ := fun ⟨_, τ, hτ, hστ⟩ => ⟨Finset.insert_nonempty _ _, τ, hτ,
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp hτ).2, hστ⟩⟩

/-- Realized subspace $B_j \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def cp2BSet (j : Fin 3) : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  {x | x.1.support ∈ cp2B j}
/-- Definitional equation for `CP2Nine.cp2BSet`. -/
theorem cp2BSet_def (j : Fin 3) :
    cp2BSet j = {x : AbstractSimplicialComplex.Realization cp2NineSubdiv | x.1.support ∈ cp2B j} :=
  rfl
/-- Membership characterization for `CP2Nine.cp2BSet`. -/
@[simp, grind =] theorem mem_cp2BSet_iff (j : Fin 3)
    {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ cp2BSet j ↔ x.1.support ∈ cp2B j := Iff.rfl
/-- Each realized trisection piece $B_j$ is closed in $|\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
theorem isClosed_cp2BSet (j : Fin 3) : IsClosed (cp2BSet j) :=
  AbstractSimplicialComplex.isClosed_setOf_support_mem (cp2B_le j)

/-- The three cones $B_1, B_4, B_7$ cover $|\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
theorem iUnion_cp2BSet : (⋃ j : Fin 3, cp2BSet j) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_cp2BSet_iff, Set.mem_univ, iff_true]
  obtain ⟨hsup, τ, hτ, hsub⟩ :=
    mem_cp2NineSubdiv_iff.mp (AbstractSimplicialComplex.support_mem cp2NineSubdiv x)
  obtain ⟨j, hj, -⟩ := exists_unique_core_of_mem_cp2NineSubdivFacets hτ
  exact ⟨j, hsup, τ, Finset.mem_filter.mpr ⟨hτ, hj⟩, hsub⟩

private lemma cp2BFacets_image_perm {e : Equiv.Perm CP2SubdivVertex} {i j : Fin 3}
    (he_subdiv : cp2NineSubdivFacets.image (Finset.image e) = cp2NineSubdivFacets)
    (he_core : e (.orig (coreVert i)) = .orig (coreVert j)) :
    (cp2BFacets i).image (Finset.image e) = cp2BFacets j := by
  ext τ; simp only [Finset.mem_image, cp2BFacets, Finset.mem_filter]; constructor
  · rintro ⟨σ, ⟨hσ, hcore⟩, rfl⟩
    exact ⟨he_subdiv ▸ Finset.mem_image.mpr ⟨σ, hσ, rfl⟩,
      Finset.mem_image.mpr ⟨_, hcore, he_core⟩⟩
  · rintro ⟨hτ, hcore⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp (he_subdiv.symm ▸ hτ)
    rw [← he_core, Finset.mem_image] at hcore
    obtain ⟨w, hw, hwe⟩ := hcore
    rw [e.injective hwe] at hw
    exact ⟨σ, ⟨hσ, hw⟩, rfl⟩

/-- The symmetry $S$ cyclically permutes the cones $B_1 \mapsto B_4 \mapsto B_7 \mapsto B_1$. -/
theorem cp2B_map_subdivPermS (j : Fin 3) : (cp2B j).map subdivPermS = cp2B (j + 1) := by
  rw [cp2B_def, map_ofFacetsFinset]
  exact congrArg ofFacetsFinset (cp2BFacets_image_perm cp2NineSubdivFacets_image_S
    (by fin_cases j <;> rfl))

/-- The involution $T$ preserves each cone $B_1, B_4, B_7$. -/
theorem cp2B_map_subdivPermT (j : Fin 3) : (cp2B j).map subdivPermT = cp2B j := by
  rw [cp2B_def, map_ofFacetsFinset]
  exact congrArg ofFacetsFinset (cp2BFacets_image_perm cp2NineSubdivFacets_image_T
    (by fin_cases j <;> rfl))

private lemma map_perm_mem_iff {α : Type*} [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) (e : Equiv.Perm α) (σ : Finset α) :
    σ ∈ K.map e ↔ σ.image e.symm ∈ K := by
  rw [PreAbstractSimplicialComplex.mem_map_iff]; constructor
  · rintro ⟨τ, hτ, rfl⟩; rwa [Finset.image_image, show (⇑e.symm ∘ ⇑e) = _root_.id from by
      funext x; simp, Finset.image_id]
  · intro h; refine ⟨σ.image e.symm, h, ?_⟩
    rw [Finset.image_image, show (⇑e ∘ ⇑e.symm) = _root_.id from by funext x; simp,
      Finset.image_id]

private lemma support_subdivRealS_symm (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    (subdivRealS.symm x).1.support = x.1.support.image subdivPermS.symm := by
  ext v; simp only [Finsupp.mem_support_iff, Finset.mem_image, subdivRealS_symm_val]
  rw [Finsupp.mapDomain_equiv_apply (f := subdivPermS.symm)]
  exact ⟨fun h => ⟨subdivPermS v, h, by simp⟩, by rintro ⟨u, hu, rfl⟩; simpa using hu⟩

private lemma support_subdivRealT (x : AbstractSimplicialComplex.Realization cp2NineSubdiv) :
    (subdivRealT x).1.support = x.1.support.image subdivPermT := by
  have hT2 : ∀ v : CP2SubdivVertex, subdivPermT (subdivPermT v) = v := fun v => by
    cases v with
    | orig i => simp only [subdivPermT_orig, cp2PermT_apply]; congr 1; fin_cases i <;> rfl
    | _ => rfl
  ext v; simp only [Finsupp.mem_support_iff, Finset.mem_image, subdivRealT_val]
  rw [Finsupp.mapDomain_equiv_apply (f := subdivPermT), subdivPermT_symm]
  exact ⟨fun h => ⟨subdivPermT v, h, hT2 v⟩, by rintro ⟨u, hu, rfl⟩; rwa [hT2]⟩

/-- The realized symmetry `subdivRealS` cyclically permutes the three sets $B_1, B_4, B_7$. -/
theorem subdivRealS_image_cp2BSet (j : Fin 3) : subdivRealS '' cp2BSet j = cp2BSet (j + 1) := by
  ext y; rw [subdivRealS.image_eq_preimage_symm]
  change (subdivRealS.symm y).1.support ∈ cp2B j ↔ y.1.support ∈ cp2B (j + 1)
  rw [support_subdivRealS_symm, ← map_perm_mem_iff, cp2B_map_subdivPermS]

/-- The realized involution `subdivRealT` preserves each set $B_1, B_4, B_7$. -/
theorem subdivRealT_image_cp2BSet (j : Fin 3) : subdivRealT '' cp2BSet j = cp2BSet j := by
  ext y; rw [subdivRealT.image_eq_preimage_symm]
  change (subdivRealT.symm y).1.support ∈ cp2B j ↔ y.1.support ∈ cp2B j
  have hsym : subdivRealT.symm = subdivRealT := by
    ext x v; rw [← subdivRealT.eq_symm_apply.mpr (subdivRealT_involutive x)]
  rw [hsym, support_subdivRealT, show subdivPermT = subdivPermT.symm from rfl,
    ← map_perm_mem_iff, cp2B_map_subdivPermT]

/-- Distinct trisection cones have disjoint interiors (`interior Bᵢ` is disjoint from `Bⱼ`). -/
theorem disjoint_interior_cp2BSet {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (interior (cp2BSet i)) (cp2BSet j) := by
  classical
  rw [Set.disjoint_left]
  intro x hxi hxj
  obtain ⟨_, τ, hτ, hστ⟩ := hxj
  have hvτ : .orig (coreVert j) ∈ τ := (Finset.mem_filter.mp hτ).2
  have hτsub : τ ∈ cp2NineSubdiv :=
    cp2NineSubdivFacets_mem_cp2NineSubdiv (Finset.mem_filter.mp hτ).1
  let v := CP2SubdivVertex.orig (coreVert j)
  let x₀ : AbstractSimplicialComplex.StandardSimplex τ :=
    ⟨x.1, by simpa only [Finset.coe_image] using
      (AbstractSimplicialComplex.mem_standardSimplex_iff.mpr
        ⟨AbstractSimplicialComplex.Realization.nonneg _ x,
          AbstractSimplicialComplex.Realization.sum_eq_one _ x, hστ⟩)⟩
  let γ : unitInterval → AbstractSimplicialComplex.Realization cp2NineSubdiv := fun t =>
    AbstractSimplicialComplex.faceInclusion cp2NineSubdiv ⟨τ, hτsub⟩
      ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • Finsupp.single v 1, by
        have hmem := x₀.smul_add_single_mem v t
        rw [Finset.insert_eq_of_mem hvτ] at hmem
        simpa only [Finset.coe_image] using hmem⟩
  have hγ_cont : Continuous γ := by
    refine (AbstractSimplicialComplex.continuous_faceInclusion cp2NineSubdiv ⟨τ, hτsub⟩).comp ?_
    refine continuous_induced_rng.mpr (continuous_pi fun w => ?_)
    have hh : Continuous (fun t : unitInterval =>
        (1 - (t : ℝ)) * x.1 w + (t : ℝ) * (Finsupp.single v 1) w) := by fun_prop
    exact hh.congr fun t => by simp [Finsupp.single_apply]
  have hγ0 : γ 0 = x := by apply Subtype.ext; ext w; simp [γ]
  have hopen : IsOpen (γ ⁻¹' interior (cp2BSet i)) := isOpen_interior.preimage hγ_cont
  have h0in : (0 : unitInterval) ∈ γ ⁻¹' interior (cp2BSet i) := by simpa [hγ0] using hxi
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0in
  let t : unitInterval := ⟨min (δ / 2) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have htpos : (0 : ℝ) < (t : ℝ) := lt_min (half_pos hδpos) zero_lt_one
  have htdist : dist t 0 < δ := by
    change |(t : ℝ) - 0| < δ
    rw [sub_zero, abs_of_nonneg t.2.1]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδpos)
  have hγt : γ t ∈ cp2BSet i := interior_subset (hball htdist)
  obtain ⟨_, ω, hω, hωsub⟩ := hγt
  have hvi : .orig (coreVert i) ∈ ω := (Finset.mem_filter.mp hω).2
  have hvj : v ∈ ω := hωsub (Finsupp.mem_support_iff.mpr <| by
    have h1m : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hxv : 0 ≤ x.1 v := AbstractSimplicialComplex.Realization.nonneg _ x v
    simp only [γ, AbstractSimplicialComplex.faceInclusion_val, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one]
    linarith [mul_nonneg h1m hxv])
  obtain ⟨k, _, hkuniq⟩ := exists_unique_core_of_mem_cp2NineSubdivFacets (Finset.mem_filter.mp hω).1
  exact hij ((hkuniq i hvi).trans (hkuniq j hvj).symm)

/-- The interiors of distinct trisection pieces $B_i$ and $B_j$ are disjoint. -/
theorem interior_cp2BSet_inter_eq_empty {i j : Fin 3} (hij : i ≠ j) :
    interior (cp2BSet i) ∩ interior (cp2BSet j) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ =>
    (Set.disjoint_left.mp (disjoint_interior_cp2BSet hij)) h1 (interior_subset h2)

/-! ### Section 5 (cont.): Pairwise intersections and $B_{14}' \cup B_{14}''$ -/

/-- The pairwise intersection subprecomplex $B_{14} = B_1 \cap B_4$. -/
def B14 : PreAbstractSimplicialComplex CP2SubdivVertex := cp2B 0 ⊓ cp2B 1
/-- The pairwise intersection subprecomplex $B_{17} = B_1 \cap B_7$. -/
def B17 : PreAbstractSimplicialComplex CP2SubdivVertex := cp2B 0 ⊓ cp2B 2
/-- The pairwise intersection subprecomplex $B_{47} = B_4 \cap B_7$. -/
def B47 : PreAbstractSimplicialComplex CP2SubdivVertex := cp2B 1 ⊓ cp2B 2
/-- The triple intersection subprecomplex $B_{147} = B_1 \cap B_4 \cap B_7$. -/
def B147 : PreAbstractSimplicialComplex CP2SubdivVertex := cp2B 0 ⊓ cp2B 1 ⊓ cp2B 2
/-- Definitional equation for `CP2Nine.B14`. -/
theorem B14_def : B14 = cp2B 0 ⊓ cp2B 1 := rfl
/-- Definitional equation for `CP2Nine.B17`. -/
theorem B17_def : B17 = cp2B 0 ⊓ cp2B 2 := rfl
/-- Definitional equation for `CP2Nine.B47`. -/
theorem B47_def : B47 = cp2B 1 ⊓ cp2B 2 := rfl
/-- Definitional equation for `CP2Nine.B147`. -/
theorem B147_def : B147 = cp2B 0 ⊓ cp2B 1 ⊓ cp2B 2 := rfl
/-- Membership in `CP2Nine.B14`. -/
@[simp, grind =] theorem mem_B14_iff {σ : Finset CP2SubdivVertex} :
    σ ∈ B14 ↔ σ ∈ cp2B 0 ∧ σ ∈ cp2B 1 := Iff.rfl
/-- Membership in `CP2Nine.B17`. -/
@[simp, grind =] theorem mem_B17_iff {σ : Finset CP2SubdivVertex} :
    σ ∈ B17 ↔ σ ∈ cp2B 0 ∧ σ ∈ cp2B 2 := Iff.rfl
/-- Membership in `CP2Nine.B47`. -/
@[simp, grind =] theorem mem_B47_iff {σ : Finset CP2SubdivVertex} :
    σ ∈ B47 ↔ σ ∈ cp2B 1 ∧ σ ∈ cp2B 2 := Iff.rfl
/-- Membership in `CP2Nine.B147`. -/
@[simp, grind =] theorem mem_B147_iff {σ : Finset CP2SubdivVertex} :
    σ ∈ B147 ↔ σ ∈ cp2B 0 ∧ σ ∈ cp2B 1 ∧ σ ∈ cp2B 2 := by
  simp only [B147, PreAbstractSimplicialComplex.mem_inf, and_assoc]
/-- Realized pairwise intersection $B_{14} \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def B14Set : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) := cp2BSet 0 ∩ cp2BSet 1
/-- Realized pairwise intersection $B_{17} \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def B17Set : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) := cp2BSet 0 ∩ cp2BSet 2
/-- Realized pairwise intersection $B_{47} \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def B47Set : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) := cp2BSet 1 ∩ cp2BSet 2
/-- Realized triple intersection $B_{147} \subseteq |\mathrm{subdiv}(\mathbb{CP}^2_9)|$. -/
def B147Set : Set (AbstractSimplicialComplex.Realization cp2NineSubdiv) :=
  cp2BSet 0 ∩ cp2BSet 1 ∩ cp2BSet 2
/-- Membership in `CP2Nine.B14Set`. -/
@[simp, grind =] theorem mem_B14Set_iff {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ B14Set ↔ x.1.support ∈ B14 := Iff.rfl
/-- Membership in `CP2Nine.B17Set`. -/
@[simp, grind =] theorem mem_B17Set_iff {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ B17Set ↔ x.1.support ∈ B17 := Iff.rfl
/-- Membership in `CP2Nine.B47Set`. -/
@[simp, grind =] theorem mem_B47Set_iff {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ B47Set ↔ x.1.support ∈ B47 := Iff.rfl
/-- Membership in `CP2Nine.B147Set`. -/
@[simp, grind =] theorem mem_B147Set_iff {x : AbstractSimplicialComplex.Realization cp2NineSubdiv} :
    x ∈ B147Set ↔ x.1.support ∈ B147 := by
  simp only [B147Set, Set.mem_inter_iff, mem_cp2BSet_iff, mem_B147_iff, and_assoc]

/-- The $3$ tetrahedra of $B_{14}'$ (`5289`, `2389`, `3689` in 1-based notation). -/
def B14PrimeFacets : Finset (Finset CP2SubdivVertex) :=
  { {.orig 4, .orig 1, .orig 7, .orig 8},
    {.orig 1, .orig 2, .orig 7, .orig 8},
    {.orig 2, .orig 5, .orig 7, .orig 8} }

/-- The $10$ tetrahedra of $B_{14}''$ containing `[14]` listed in Section 5. -/
def B14DoublePrimeFacets : Finset (Finset CP2SubdivVertex) :=
  { {.mid14, .orig 1, .orig 4, .orig 5}, {.mid14, .orig 2, .orig 4, .orig 5},
    {.mid14, .orig 1, .orig 4, .orig 8}, {.mid14, .orig 2, .orig 5, .orig 7},
    {.mid14, .center147, .orig 1, .orig 5}, {.mid14, .center147, .orig 5, .orig 7},
    {.mid14, .center147, .orig 7, .orig 2}, {.mid14, .center147, .orig 2, .orig 4},
    {.mid14, .center147, .orig 4, .orig 8}, {.mid14, .center147, .orig 8, .orig 1} }

/-- All $13$ tetrahedra of $B_{14} = B_{14}' \cup B_{14}''$. -/
def B14Facets : Finset (Finset CP2SubdivVertex) := B14PrimeFacets ∪ B14DoublePrimeFacets

/-- The subcomplex $B_{14}'$ of $B_{14}$ ($3$ tetrahedra). -/
def B14Prime : PreAbstractSimplicialComplex CP2SubdivVertex := ofFacetsFinset B14PrimeFacets
/-- The subcomplex $B_{14}''$ of $B_{14}$ ($10$ tetrahedra). -/
def B14DoublePrime : PreAbstractSimplicialComplex CP2SubdivVertex :=
  ofFacetsFinset B14DoublePrimeFacets

/-- Definitional equation for `CP2Nine.B14Prime`. -/
theorem B14Prime_def : B14Prime = ofFacetsFinset B14PrimeFacets := rfl
/-- Definitional equation for `CP2Nine.B14DoublePrime`. -/
theorem B14DoublePrime_def : B14DoublePrime = ofFacetsFinset B14DoublePrimeFacets := rfl

private def B14PrimeMasks : List ℕ := [402, 390, 420]
private def B14DoublePrimeMasks : List ℕ :=
  [562, 564, 786, 676, 4642, 4768, 4740, 4628, 4880, 4866]
private def B14Masks : List ℕ := B14PrimeMasks ++ B14DoublePrimeMasks
private def B17Masks : List ℕ :=
  [178, 432, 308, 1158, 1286, 1186, 1300, 5252, 5140, 5392, 5378, 5154, 5280]

private lemma B14Masks_lt : ∀ m ∈ B14Masks, m < 2 ^ 13 :=
  fun m hm => of_decide_eq_true (List.all_eq_true.mp (by
    decide : B14Masks.all (fun x => decide (x < 2 ^ 13)) = true) m hm)

private lemma list13_toFinset_eq_mask (l : List (Fin 13)) :
    (l.map subdivVertexEquivFin13.symm).toFinset = finsetOfSubdivMask (maskOfFinList l) :=
  (finsetOfSubdivMask_maskOfFinList l).symm

private lemma B14PrimeFacets_eq_masks :
    B14PrimeFacets = (B14PrimeMasks.map finsetOfSubdivMask).toFinset := by
  have h1 : maskOfFinList ([4, 1, 7, 8] : List (Fin 13)) = 402 := by decide
  have h2 : maskOfFinList ([1, 2, 7, 8] : List (Fin 13)) = 390 := by decide
  have h3 : maskOfFinList ([2, 5, 7, 8] : List (Fin 13)) = 420 := by decide
  simp only [B14PrimeMasks, List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq]
  rw [← h1, ← h2, ← h3, ← list13_toFinset_eq_mask, ← list13_toFinset_eq_mask,
    ← list13_toFinset_eq_mask]; rfl

private lemma B14DoublePrimeFacets_eq_masks :
    B14DoublePrimeFacets = (B14DoublePrimeMasks.map finsetOfSubdivMask).toFinset := by
  have h : B14DoublePrimeMasks =
      ([[9, 1, 4, 5], [9, 2, 4, 5], [9, 1, 4, 8], [9, 2, 5, 7], [9, 12, 1, 5], [9, 12, 5, 7],
        [9, 12, 7, 2], [9, 12, 2, 4], [9, 12, 4, 8], [9, 12, 8, 1]] :
        List (List (Fin 13))).map maskOfFinList := by decide
  rw [h]; simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq]
  rw [← list13_toFinset_eq_mask [9, 1, 4, 5], ← list13_toFinset_eq_mask [9, 2, 4, 5],
    ← list13_toFinset_eq_mask [9, 1, 4, 8], ← list13_toFinset_eq_mask [9, 2, 5, 7],
    ← list13_toFinset_eq_mask [9, 12, 1, 5], ← list13_toFinset_eq_mask [9, 12, 5, 7],
    ← list13_toFinset_eq_mask [9, 12, 7, 2], ← list13_toFinset_eq_mask [9, 12, 2, 4],
    ← list13_toFinset_eq_mask [9, 12, 4, 8], ← list13_toFinset_eq_mask [9, 12, 8, 1]]; rfl

private lemma B14Facets_eq_masks : B14Facets = (B14Masks.map finsetOfSubdivMask).toFinset := by
  rw [B14Facets, B14PrimeFacets_eq_masks, B14DoublePrimeFacets_eq_masks, B14Masks,
    List.map_append, List.toFinset_append]

private lemma inf_ofFacets_masks_le {A B C : List ℕ} {σ : Finset CP2SubdivVertex}
    (hpair : A.all (fun a => B.all fun b =>
      (a &&& b == 0) || C.any fun c => (a &&& b) &&& c == (a &&& b)) = true)
    (hA : σ ∈ ofFacetsFinset (A.map finsetOfSubdivMask).toFinset)
    (hB : σ ∈ ofFacetsFinset (B.map finsetOfSubdivMask).toFinset) :
    σ ∈ ofFacetsFinset (C.map finsetOfSubdivMask).toFinset := by
  rw [mem_ofFacetsFinset_iff] at hA hB
  rcases hA with ⟨hσne, _, ha, hσa⟩; rcases hB with ⟨_, _, hb, hσb⟩
  rw [List.mem_toFinset, List.mem_map] at ha hb
  obtain ⟨ma, hma, rfl⟩ := ha; obtain ⟨mb, hmb, rfl⟩ := hb
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpair ma hma) mb hmb
  obtain ⟨x, hx⟩ := hσne
  have hxb : (ma &&& mb).testBit (subdivVertexEquivFin13 x).val = true := by
    rw [Nat.testBit_and, mem_finsetOfSubdivMask_iff.mp (hσa hx),
      mem_finsetOfSubdivMask_iff.mp (hσb hx)]; rfl
  have hnz : (ma &&& mb == 0) = false := beq_false_of_ne fun he => by
    have := congrArg (fun n => n.testBit (subdivVertexEquivFin13 x).val) he
    simp [hxb] at this
  rw [hnz, Bool.false_or, List.any_eq_true] at h1
  obtain ⟨c, hc, hsub⟩ := h1
  refine ⟨⟨x, hx⟩, finsetOfSubdivMask c,
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩), fun y hy => ?_⟩
  rw [mem_finsetOfSubdivMask_iff]
  have htb := congrArg (fun n => n.testBit (subdivVertexEquivFin13 y).val) (beq_iff_eq.mp hsub)
  rw [Nat.testBit_and, Nat.testBit_and, mem_finsetOfSubdivMask_iff.mp (hσa hy),
    mem_finsetOfSubdivMask_iff.mp (hσb hy)] at htb
  simpa using htb.symm

/-- $B_{14}'$ consists of $3$ tetrahedra. -/
theorem B14PrimeFacets_card : B14PrimeFacets.card = 3 := by decide
/-- $B_{14}''$ consists of $10$ tetrahedra. -/
theorem B14DoublePrimeFacets_card : B14DoublePrimeFacets.card = 10 := by decide
/-- $B_{14}$ consists of $13$ tetrahedra. -/
theorem B14Facets_card : B14Facets.card = 13 := by decide

/-- Combinatorial identification $B_{14} = \mathrm{ofFacetsFinset}(B_{14}\text{-tetrahedra})$. -/
theorem B14_eq_ofFacets : B14 = ofFacetsFinset B14Facets := by
  refine SetLike.ext fun σ => ?_
  rw [mem_B14_iff, mem_cp2B_iff, mem_cp2B_iff, mem_ofFacetsFinset_iff,
    cp2BFacets_eq_masks 0, cp2BFacets_eq_masks 1, B14Facets_eq_masks]
  constructor
  · rintro ⟨⟨hσne, _, h0, hσ0⟩, _, _, h1, hσ1⟩
    rw [List.mem_toFinset, List.mem_map] at h0 h1
    obtain ⟨m0, hm0, rfl⟩ := h0; obtain ⟨m1, hm1, rfl⟩ := h1
    by_cases hA : (maskErase m0 0 ∈ B14Masks)
    · refine ⟨hσne, finsetOfSubdivMask (maskErase m0 0),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hA, rfl⟩), fun x hx => ?_⟩
      have he0 := finsetOfSubdivMask_erase m0 (.orig 0)
      rw [show (subdivVertexEquivFin13 (.orig 0)).val = 0 from rfl] at he0
      rw [← he0]; refine Finset.mem_erase.mpr ⟨?_, hσ0 hx⟩
      rintro rfl
      have hm1_0 : m1.testBit 0 = true := by
        simpa [mem_finsetOfSubdivMask_iff, subdivVertexEquivFin13_orig] using hσ1 hx
      have hbad := List.all_eq_true.mp (by
        decide : (cp2BMasks 1).all (fun m => !m.testBit 0) = true) m1 hm1
      simp [hm1_0] at hbad
    · by_cases hB : (maskErase m1 3 ∈ B14Masks)
      · refine ⟨hσne, finsetOfSubdivMask (maskErase m1 3),
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hB, rfl⟩), fun x hx => ?_⟩
        have he3 := finsetOfSubdivMask_erase m1 (.orig 3)
        rw [show (subdivVertexEquivFin13 (.orig 3)).val = 3 from rfl] at he3
        rw [← he3]; refine Finset.mem_erase.mpr ⟨?_, hσ1 hx⟩
        rintro rfl
        have hm0_3 : m0.testBit 3 = true := by
          simpa [mem_finsetOfSubdivMask_iff, subdivVertexEquivFin13_orig] using hσ0 hx
        have hbad := List.all_eq_true.mp (by
          decide : (cp2BMasks 0).all (fun m => !m.testBit 3) = true) m0 hm0
        simp [hm0_3] at hbad
      · exact inf_ofFacets_masks_le (by
          decide : ((cp2BMasks 0).filter fun m => !(maskErase m 0 ∈ B14Masks)).all (fun a =>
            ((cp2BMasks 1).filter fun m => !(maskErase m 3 ∈ B14Masks)).all fun b =>
              (a &&& b == 0) || B14Masks.any fun c => (a &&& b) &&& c == (a &&& b)) = true)
          ⟨hσne, _, List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨m0, List.mem_filter.mpr ⟨hm0, by simp [hA]⟩, rfl⟩), hσ0⟩
          ⟨hσne, _, List.mem_toFinset.mpr (List.mem_map.mpr
            ⟨m1, List.mem_filter.mpr ⟨hm1, by simp [hB]⟩, rfl⟩), hσ1⟩
  · rintro ⟨hσne, _, hb, hσb⟩
    rw [List.mem_toFinset, List.mem_map] at hb; obtain ⟨b, hbB, rfl⟩ := hb
    have h0 : (b ||| 1) ∈ cp2BMasks 0 := of_decide_eq_true (List.all_eq_true.mp (by
      decide : B14Masks.all (fun x => decide ((x ||| 1) ∈ cp2BMasks 0)) = true) b hbB)
    have h1 : (b ||| 8) ∈ cp2BMasks 1 := of_decide_eq_true (List.all_eq_true.mp (by
      decide : B14Masks.all (fun x => decide ((x ||| 8) ∈ cp2BMasks 1)) = true) b hbB)
    refine ⟨⟨hσne, finsetOfSubdivMask (b ||| 1),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h0, rfl⟩),
        hσb.trans (by rw [finsetOfSubdivMask_or]; exact Finset.subset_union_left)⟩,
      ⟨hσne, finsetOfSubdivMask (b ||| 8),
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h1, rfl⟩),
        hσb.trans (by rw [finsetOfSubdivMask_or]; exact Finset.subset_union_left)⟩⟩

/-- Splitting $B_{14} = B_{14}' \cup B_{14}''$. -/
theorem B14_eq_B14Prime_sup_B14DoublePrime : B14 = B14Prime ⊔ B14DoublePrime := by
  rw [B14_eq_ofFacets, B14Facets, ofFacetsFinset_union]; rfl

/-- The facets of $B_{17}$ obtained as $S^{-1}(B_{14})$. -/
def B17Facets : Finset (Finset CP2SubdivVertex) := B14Facets.image (Finset.image subdivPermS.symm)
/-- The facets of $B_{47}$ obtained as $S(B_{14})$. -/
def B47Facets : Finset (Finset CP2SubdivVertex) := B14Facets.image (Finset.image subdivPermS)

/-- $B_{17}$ has $13$ tetrahedra. -/
theorem B17Facets_card : B17Facets.card = 13 := by
  rw [B17Facets, Finset.card_image_of_injective _
    (Finset.image_injective subdivPermS.symm.injective), B14Facets_card]

/-- $B_{47}$ has $13$ tetrahedra. -/
theorem B47Facets_card : B47Facets.card = 13 := by
  rw [B47Facets, Finset.card_image_of_injective _ (Finset.image_injective subdivPermS.injective),
    B14Facets_card]

/-- $S$ maps $B_{14}$ to $B_{47}$. -/
theorem B14_map_subdivPermS : B14.map subdivPermS = B47 := by
  rw [B14, B47, map_inf_of_equiv, cp2B_map_subdivPermS 0, cp2B_map_subdivPermS 1]; rfl

/-- $S^{-1}$ maps $B_{14}$ to $B_{17}$. -/
theorem B14_map_subdivPermS_symm : B14.map subdivPermS.symm = B17 := by
  have h1 : (cp2B 1).map subdivPermS.symm = cp2B 0 := by
    have h := congrArg (PreAbstractSimplicialComplex.map · subdivPermS.symm)
      (cp2B_map_subdivPermS 0)
    rw [PreAbstractSimplicialComplex.map_map, show ⇑subdivPermS.symm ∘ ⇑subdivPermS = _root_.id
      from by funext x; simp, PreAbstractSimplicialComplex.map_id] at h
    exact h.symm
  have h0 : (cp2B 0).map subdivPermS.symm = cp2B 2 := by
    have h := congrArg (PreAbstractSimplicialComplex.map · subdivPermS.symm)
      (cp2B_map_subdivPermS 2)
    rw [PreAbstractSimplicialComplex.map_map, show ⇑subdivPermS.symm ∘ ⇑subdivPermS = _root_.id
      from by funext x; simp, PreAbstractSimplicialComplex.map_id] at h
    exact h.symm
  rw [B14, B17, map_inf_of_equiv, h0, h1, inf_comm]

/-- $B_{17} = \mathrm{ofFacetsFinset}(B_{17}\text{-tetrahedra})$. -/
theorem B17_eq_ofFacets : B17 = ofFacetsFinset B17Facets := by
  rw [← B14_map_subdivPermS_symm, B14_eq_ofFacets, map_ofFacetsFinset]; rfl

/-- $B_{47} = \mathrm{ofFacetsFinset}(B_{47}\text{-tetrahedra})$. -/
theorem B47_eq_ofFacets : B47 = ofFacetsFinset B47Facets := by
  rw [← B14_map_subdivPermS, B14_eq_ofFacets, map_ofFacetsFinset]; rfl

private lemma B17Facets_eq_masks : B17Facets = (B17Masks.map finsetOfSubdivMask).toFinset := by
  have hB17 : B14Masks.map (maskMap (subdivVertexEquivFin13 ∘ ⇑subdivPermS.symm ∘
      subdivVertexEquivFin13.symm)) = B17Masks := by decide
  rw [B17Facets, B14Facets_eq_masks, ← hB17]; ext s
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  exact ⟨by rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨_, ⟨m, hm, rfl⟩,
      (finsetOfSubdivMask_image _ _).symm⟩,
    by rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; exact ⟨finsetOfSubdivMask m, ⟨m, hm, rfl⟩,
      finsetOfSubdivMask_image _ _⟩⟩

private lemma mask_or_1_erase_zero {M : List ℕ} (hb0 : finsetOfSubdivMask 1 = {.orig 0})
    (hmem : M.all (fun m => decide ((m ||| 1) ∈ cp2BMasks 0)) = true)
    (hne : M.all (fun m => !m.testBit 0) = true) {m : ℕ} (hm : m ∈ M) :
    ∃ τ ∈ cp2BFacets 0, τ.erase (.orig 0) = finsetOfSubdivMask m := by
  have hm0 : (m ||| 1) ∈ cp2BMasks 0 := of_decide_eq_true (List.all_eq_true.mp hmem m hm)
  have hnb : m.testBit 0 = false := by have := List.all_eq_true.mp hne m hm; simpa using this
  refine ⟨finsetOfSubdivMask (m ||| 1),
    by rw [cp2BFacets_eq_masks 0, List.mem_toFinset, List.mem_map]; exact ⟨_, hm0, rfl⟩, ?_⟩
  rw [finsetOfSubdivMask_or, hb0]; ext v
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hv0, hv | rfl⟩
    · exact hv
    · exact absurd rfl hv0
  · intro hv; refine ⟨?_, Or.inl hv⟩; rintro rfl
    rw [mem_finsetOfSubdivMask_iff] at hv
    simp [subdivVertexEquivFin13_orig, hnb] at hv

/-- The link of vertex $1$ (`orig 0`) in $B_1$ decomposes as $B_{14} \cup B_{17}$. -/
theorem link_cp2B_zero : PreAbstractSimplicialComplex.link (cp2B 0) {.orig 0} = B14 ⊔ B17 := by
  have hb0 : finsetOfSubdivMask 1 = {.orig 0} := finsetOfSubdivMask_singleton_bit 0
  have hlink : (cp2BFacets 0).image (fun τ => τ.erase (.orig 0)) = B14Facets ∪ B17Facets := by
    rw [B14Facets_eq_masks, B17Facets_eq_masks]; ext s
    simp only [Finset.mem_image, Finset.mem_union, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      rw [cp2BFacets_eq_masks 0, List.mem_toFinset, List.mem_map] at hτ
      obtain ⟨m, hm, rfl⟩ := hτ; rw [finsetOfSubdivMask_erase]
      rcases of_decide_eq_true (List.all_eq_true.mp (by
        decide : (cp2BMasks 0).all (fun m =>
          decide (maskErase m 0 ∈ B14Masks ∨ maskErase m 0 ∈ B17Masks)) = true) m hm) with
        h14 | h17
      · exact Or.inl ⟨_, h14, rfl⟩
      · exact Or.inr ⟨_, h17, rfl⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
      · exact mask_or_1_erase_zero hb0 (by decide) (by decide) hm
      · exact mask_or_1_erase_zero hb0 (by decide) (by decide) hm
  rw [B14_eq_ofFacets, B17_eq_ofFacets, ← ofFacetsFinset_union, ← hlink]
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, mem_ofFacetsFinset_iff, mem_cp2B_iff]
  simp only [Finset.disjoint_singleton_right, Finset.mem_image]
  constructor
  · rintro ⟨hσne, h0n, _, τ, hτ, hsub⟩
    exact ⟨hσne, τ.erase (.orig 0), ⟨τ, hτ, rfl⟩,
      Finset.subset_erase.mpr ⟨Finset.subset_union_left.trans hsub, h0n⟩⟩
  · rintro ⟨hσne, _, ⟨τ, hτ, rfl⟩, hsub⟩
    exact ⟨hσne, fun h0 => (Finset.mem_erase.mp (hsub h0)).1 rfl,
      Finset.union_nonempty.mpr (Or.inl hσne), τ, hτ,
      Finset.union_subset (hsub.trans (Finset.erase_subset _ _))
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hτ).2)⟩

/-- $B_{14}' \cap B_{14}''$ is the union of the two disjoint triangles `259` and `368`. -/
theorem B14Prime_inf_B14DoublePrime_eq :
    B14Prime ⊓ B14DoublePrime =
      ofFacetsFinset {{.orig 1, .orig 4, .orig 8}, {.orig 2, .orig 5, .orig 7}} := by
  have hg1 : maskOfFinList ([1, 4, 8] : List (Fin 13)) = 274 := by decide
  have hg2 : maskOfFinList ([2, 5, 7] : List (Fin 13)) = 164 := by decide
  have h274 : ({.orig 1, .orig 4, .orig 8} : Finset CP2SubdivVertex) = finsetOfSubdivMask 274 := by
    rw [← hg1, ← list13_toFinset_eq_mask]; rfl
  have h164 : ({.orig 2, .orig 5, .orig 7} : Finset CP2SubdivVertex) = finsetOfSubdivMask 164 := by
    rw [← hg2, ← list13_toFinset_eq_mask]; rfl
  have hg_eq : ({{.orig 1, .orig 4, .orig 8}, {.orig 2, .orig 5, .orig 7}} :
        Finset (Finset CP2SubdivVertex)) =
      (([274, 164] : List ℕ).map finsetOfSubdivMask).toFinset := by
    rw [h274, h164]; simp
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_inf, B14Prime_def, B14DoublePrime_def,
    B14PrimeFacets_eq_masks, B14DoublePrimeFacets_eq_masks, hg_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact inf_ofFacets_masks_le (by
      decide : B14PrimeMasks.all (fun a => B14DoublePrimeMasks.all fun b =>
        (a &&& b == 0) || [274, 164].any fun c => (a &&& b) &&& c == (a &&& b)) = true) h1 h2
  · rintro ⟨hσne, _, ht, hσt⟩
    rw [List.mem_toFinset, List.mem_map] at ht; obtain ⟨c, hc, rfl⟩ := ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨⟨hσne, _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨402, by decide, rfl⟩),
          hσt.trans ((finsetOfSubdivMask_subset_iff (by decide)).mpr (by decide))⟩,
        ⟨hσne, _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨786, by decide, rfl⟩),
          hσt.trans ((finsetOfSubdivMask_subset_iff (by decide)).mpr (by decide))⟩⟩
    · exact ⟨⟨hσne, _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨420, by decide, rfl⟩),
          hσt.trans ((finsetOfSubdivMask_subset_iff (by decide)).mpr (by decide))⟩,
        ⟨hσne, _, List.mem_toFinset.mpr (List.mem_map.mpr ⟨676, by decide, rfl⟩),
          hσt.trans ((finsetOfSubdivMask_subset_iff (by decide)).mpr (by decide))⟩⟩

/-- $B_{14}''$ is a cone with apex `[14]` (`CP2SubdivVertex.mid14`). -/
theorem isCone_B14DoublePrime : PreAbstractSimplicialComplex.IsCone B14DoublePrime .mid14 where
  apex_mem := ⟨Finset.singleton_nonempty _, {.mid14, .orig 1, .orig 4, .orig 5},
    by simp [B14DoublePrimeFacets], by simp⟩
  insert_mem _ := fun ⟨_, τ, hτ, hστ⟩ => ⟨Finset.insert_nonempty _ _, τ, hτ,
    Finset.insert_subset_iff.mpr ⟨by
      simp only [B14DoublePrimeFacets, Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp, hστ⟩⟩

/-- The $10$ triangles of the link of `[14]` in $B_{14}''$. -/
def L14Triangles : Finset (Finset CP2SubdivVertex) :=
  B14DoublePrimeFacets.image fun τ => τ.erase .mid14

private def L14Masks : List ℕ := [50, 52, 274, 164, 4130, 4256, 4228, 4116, 4368, 4354]
private def L14EdgeMasks : List ℕ :=
  [18, 20, 34, 36, 48, 132, 160, 258, 272, 4098, 4100, 4112, 4128, 4224, 4352]
private lemma L14Masks_nodup : L14Masks.Nodup := by decide
private lemma L14Masks_lt : ∀ m ∈ L14Masks, m < 2 ^ 13 := fun m hm =>
  of_decide_eq_true (List.all_eq_true.mp (by
    decide : L14Masks.all (fun x => decide (x < 2 ^ 13)) = true) m hm)
private lemma L14EdgeMasks_lt : ∀ m ∈ L14EdgeMasks, m < 2 ^ 13 := fun m hm =>
  of_decide_eq_true (List.all_eq_true.mp (by
    decide : L14EdgeMasks.all (fun x => decide (x < 2 ^ 13)) = true) m hm)

private lemma L14Triangles_eq_masks :
    L14Triangles = (L14Masks.map finsetOfSubdivMask).toFinset := by
  rw [L14Triangles, B14DoublePrimeFacets_eq_masks]; ext s
  simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩; rw [finsetOfSubdivMask_erase]
    exact ⟨_, of_decide_eq_true (List.all_eq_true.mp (by
      decide : B14DoublePrimeMasks.all (fun x => decide (maskErase x 9 ∈ L14Masks)) = true)
      m hm), rfl⟩
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨x, hx, hxy⟩ := List.any_eq_true.mp (List.all_eq_true.mp (by
      decide : L14Masks.all (fun y => B14DoublePrimeMasks.any fun x =>
        decide (maskErase x 9 = y)) = true) m hm)
    exact ⟨finsetOfSubdivMask x, ⟨x, hx, rfl⟩, by
      rw [finsetOfSubdivMask_erase, show (subdivVertexEquivFin13 .mid14).val = 9 from rfl,
        of_decide_eq_true hxy]⟩

private lemma L14Edges_eq_masks :
    (L14Triangles.biUnion fun t => t.powersetCard 2) =
      (L14EdgeMasks.map finsetOfSubdivMask).toFinset := by
  rw [L14Triangles_eq_masks]; ext e
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, hesub, hecard⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hecard
    let ku := subdivVertexEquivFin13 u; let kv := subdivVertexEquivFin13 v
    have hum : m.testBit ku.val = true := mem_finsetOfSubdivMask_iff.mp (hesub (by simp))
    have hvm : m.testBit kv.val = true := mem_finsetOfSubdivMask_iff.mp (hesub (by simp))
    have hne : (ku != kv) = true := bne_iff_ne.mpr fun h => huv (subdivVertexEquivFin13.injective h)
    have hmem := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (by
      decide : L14Masks.all (fun a => (List.finRange 13).all fun i =>
        (List.finRange 13).all fun j =>
          !(i != j && a.testBit i.val && a.testBit j.val) ||
            decide ((2 ^ i.val ||| 2 ^ j.val) ∈ L14EdgeMasks)) = true) m hm)
      ku (List.mem_finRange _)) kv (List.mem_finRange _)
    have hmem' : (2 ^ ku.val ||| 2 ^ kv.val) ∈ L14EdgeMasks := by
      simp only [hne, hum, hvm, Bool.and_self, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at hmem
      exact hmem
    refine ⟨_, hmem', ?_⟩
    rw [finsetOfSubdivMask_or, finsetOfSubdivMask_singleton_bit, finsetOfSubdivMask_singleton_bit,
      subdivVertexEquivFin13.symm_apply_apply, subdivVertexEquivFin13.symm_apply_apply]
    ext; simp
  · rintro ⟨em, hem, rfl⟩
    have hc : maskCard 13 em = 2 := of_decide_eq_true (List.all_eq_true.mp (by
      decide : L14EdgeMasks.all (fun x => decide (maskCard 13 x = 2)) = true) em hem)
    obtain ⟨m, hm, hsub⟩ := List.any_eq_true.mp (List.all_eq_true.mp (by
      decide : L14EdgeMasks.all (fun x => L14Masks.any fun m => x &&& m == x) = true) em hem)
    exact ⟨finsetOfSubdivMask m, ⟨m, hm, rfl⟩,
      (finsetOfSubdivMask_subset_iff (L14EdgeMasks_lt em hem)).mpr hsub,
      by rw [finsetOfSubdivMask_card, hc]⟩

/-- The link of `[14]` in $B_{14}''$ is generated by `CP2Nine.L14Triangles`. -/
theorem link_B14DoublePrime_mid14_eq :
    PreAbstractSimplicialComplex.link B14DoublePrime {.mid14} = ofFacetsFinset L14Triangles := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, mem_ofFacetsFinset_iff, B14DoublePrime_def,
    mem_ofFacetsFinset_iff, L14Triangles]
  simp only [Finset.disjoint_singleton_right, Finset.mem_image]
  constructor
  · rintro ⟨hσne, hm, _, τ, hτ, hsub⟩
    exact ⟨hσne, τ.erase .mid14, ⟨τ, hτ, rfl⟩,
      Finset.subset_erase.mpr ⟨Finset.subset_union_left.trans hsub, hm⟩⟩
  · rintro ⟨hσne, _, ⟨τ, hτ, rfl⟩, hsub⟩
    have hmτ : .mid14 ∈ τ := by
      simp only [B14DoublePrimeFacets, Finset.mem_insert, Finset.mem_singleton] at hτ
      rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact ⟨hσne, fun h => (Finset.mem_erase.mp (hsub h)).1 rfl,
      Finset.union_nonempty.mpr (Or.inl hσne), τ, hτ,
      Finset.union_subset (hsub.trans (Finset.erase_subset _ _))
        (Finset.singleton_subset_iff.mpr hmτ)⟩

/-- Face counts $(V, E, F) = (7, 15, 10)$ for the $2$-sphere link of `[14]` in $B_{14}''$. -/
theorem link_B14DoublePrime_mid14_counts :
    (L14Triangles.biUnion id).card = 7 ∧
      (L14Triangles.biUnion fun t => t.powersetCard 2).card = 15 ∧
      L14Triangles.card = 10 := by
  have hv : L14Triangles.biUnion id = finsetOfSubdivMask 4534 := by
    rw [L14Triangles_eq_masks]; ext v
    simp only [Finset.mem_biUnion, id_eq, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, hvm⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp (by
        decide : L14Masks.all (fun a => (List.finRange 13).all fun j =>
          !(a.testBit j.val) || (4534 : ℕ).testBit j.val) = true) m hm)
        (subdivVertexEquivFin13 v) (List.mem_finRange _)
      rw [mem_finsetOfSubdivMask_iff.mp hvm] at h
      exact mem_finsetOfSubdivMask_iff.mpr (by simpa using h)
    · intro hvm
      have h := List.all_eq_true.mp (by
        decide : (List.finRange 13).all (fun j =>
          !((4534 : ℕ).testBit j.val) || L14Masks.any fun a => a.testBit j.val) = true)
        (subdivVertexEquivFin13 v) (List.mem_finRange _)
      rw [mem_finsetOfSubdivMask_iff.mp hvm] at h
      obtain ⟨m, hm, hbm⟩ := List.any_eq_true.mp (by simpa using h)
      exact ⟨finsetOfSubdivMask m, ⟨m, hm, rfl⟩, mem_finsetOfSubdivMask_iff.mpr hbm⟩
  have h15nd : L14EdgeMasks.Nodup := by decide
  refine ⟨by rw [hv, finsetOfSubdivMask_card]; decide, ?_, ?_⟩
  · rw [L14Edges_eq_masks, List.toFinset_card_of_nodup (h15nd.map_on fun x hx y hy hxy =>
      finsetOfSubdivMask_injOn (L14EdgeMasks_lt x hx) (L14EdgeMasks_lt y hy) hxy)]
    decide
  · rw [L14Triangles_eq_masks, List.toFinset_card_of_nodup (L14Masks_nodup.map_on fun x hx y hy h =>
      finsetOfSubdivMask_injOn (L14Masks_lt x hx) (L14Masks_lt y hy) h)]
    decide

/-- Every edge of the link of `[14]` in $B_{14}''$ lies in exactly $2$ of the $10$ triangles. -/
theorem link_B14DoublePrime_mid14_ridge_degree :
    ∀ e ∈ L14Triangles.biUnion fun t => t.powersetCard 2,
      (L14Triangles.filter fun t => e ⊆ t).card = 2 := by
  intro e he; rw [L14Edges_eq_masks, List.mem_toFinset, List.mem_map] at he
  obtain ⟨em, hem, rfl⟩ := he; rw [L14Triangles_eq_masks]
  have heq :
      (L14Masks.map finsetOfSubdivMask).toFinset.filter (fun t => finsetOfSubdivMask em ⊆ t) =
      ((L14Masks.filter fun m => em &&& m == em).map finsetOfSubdivMask).toFinset := by
    ext t; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨by rintro ⟨⟨m, hm, rfl⟩, hs⟩
              exact ⟨m, ⟨hm, (finsetOfSubdivMask_subset_iff (L14EdgeMasks_lt em hem)).mp hs⟩, rfl⟩,
      by rintro ⟨m, ⟨hm, hs⟩, rfl⟩
         exact ⟨⟨m, hm, rfl⟩, (finsetOfSubdivMask_subset_iff (L14EdgeMasks_lt em hem)).mpr hs⟩⟩
  rw [heq, List.toFinset_card_of_nodup ((L14Masks_nodup.filter _).map_on fun x hx y hy hxy =>
    finsetOfSubdivMask_injOn (L14Masks_lt x (List.mem_filter.mp hx).1)
      (L14Masks_lt y (List.mem_filter.mp hy).1) hxy), List.length_map]
  exact of_decide_eq_true (List.all_eq_true.mp (by
    decide : L14EdgeMasks.all (fun x =>
      decide ((L14Masks.filter fun m => x &&& m == x).length = 2)) = true) em hem)

/-! ### Section 5 (cont.): The central torus $B_{147} = \partial B_{14} \cong T^2_7$ -/

/-- The $14$ triangles comprising $B_{147} = \partial B_{14}$. -/
def B147Triangles : Finset (Finset CP2SubdivVertex) :=
  { {.orig 1, .orig 4, .orig 5}, {.orig 2, .orig 4, .orig 5},
    {.orig 1, .orig 2, .orig 7}, {.orig 1, .orig 4, .orig 7},
    {.orig 1, .orig 2, .orig 8}, {.orig 2, .orig 5, .orig 8},
    {.orig 4, .orig 7, .orig 8}, {.orig 5, .orig 7, .orig 8},
    {.orig 2, .orig 4, .center147}, {.orig 1, .orig 5, .center147},
    {.orig 2, .orig 7, .center147}, {.orig 5, .orig 7, .center147},
    {.orig 1, .orig 8, .center147}, {.orig 4, .orig 8, .center147} }

/-- `CP2Nine.B147Triangles` has cardinality $14$. -/
theorem B147Triangles_card : B147Triangles.card = 14 := by decide

private def B147Masks : List ℕ :=
  [50, 52, 134, 146, 262, 292, 400, 416, 4116, 4130, 4228, 4256, 4354, 4368]

private lemma B147Triangles_eq_masks :
    B147Triangles = (B147Masks.map finsetOfSubdivMask).toFinset := by
  have h : B147Masks = ([[1, 4, 5], [2, 4, 5], [1, 2, 7], [1, 4, 7], [1, 2, 8], [2, 5, 8],
      [4, 7, 8], [5, 7, 8], [2, 4, 12], [1, 5, 12], [2, 7, 12], [5, 7, 12], [1, 8, 12],
      [4, 8, 12]] : List (List (Fin 13))).map maskOfFinList := by decide
  rw [h]; simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq]
  rw [← list13_toFinset_eq_mask [1, 4, 5], ← list13_toFinset_eq_mask [2, 4, 5],
    ← list13_toFinset_eq_mask [1, 2, 7], ← list13_toFinset_eq_mask [1, 4, 7],
    ← list13_toFinset_eq_mask [1, 2, 8], ← list13_toFinset_eq_mask [2, 5, 8],
    ← list13_toFinset_eq_mask [4, 7, 8], ← list13_toFinset_eq_mask [5, 7, 8],
    ← list13_toFinset_eq_mask [2, 4, 12], ← list13_toFinset_eq_mask [1, 5, 12],
    ← list13_toFinset_eq_mask [2, 7, 12], ← list13_toFinset_eq_mask [5, 7, 12],
    ← list13_toFinset_eq_mask [1, 8, 12], ← list13_toFinset_eq_mask [4, 8, 12]]; rfl

/-- $B_{14} \cap B_{17} = B_{147}$. -/
theorem B14_inf_B17 : B14 ⊓ B17 = B147 := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_inf, mem_B14_iff, mem_B17_iff, mem_B147_iff]
  exact ⟨fun ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩ => ⟨h0, h1, h2⟩, fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩⟩

/-- Realized set identity $B_{14} \cap B_{17} = B_{147}$. -/
theorem B14Set_inter_B17Set : B14Set ∩ B17Set = B147Set := by
  ext x; simp only [Set.mem_inter_iff, B14Set, B17Set, B147Set]
  exact ⟨fun ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩ => ⟨⟨h0, h1⟩, h2⟩,
    fun ⟨⟨h0, h1⟩, h2⟩ => ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩⟩

/-- $B_{147}$ is generated by the $14$ triangles `CP2Nine.B147Triangles`. -/
theorem B147_eq_ofFacets : B147 = ofFacetsFinset B147Triangles := by
  rw [← B14_inf_B17, B14_eq_ofFacets, B17_eq_ofFacets]
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_inf, B14Facets_eq_masks, B17Facets_eq_masks,
    B147Triangles_eq_masks]
  constructor
  · rintro ⟨h1, h2⟩
    exact inf_ofFacets_masks_le (by
      decide : B14Masks.all (fun a => B17Masks.all fun b =>
        (a &&& b == 0) || B147Masks.any fun c => (a &&& b) &&& c == (a &&& b)) = true) h1 h2
  · rintro ⟨hσne, _, ht, hσt⟩
    rw [List.mem_toFinset, List.mem_map] at ht; obtain ⟨m, hm, rfl⟩ := ht
    obtain ⟨a, ha, ha_sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp (by
      decide : B147Masks.all (fun c => B14Masks.any fun a => c &&& a == c) = true) m hm)
    obtain ⟨b, hb, hb_sub⟩ := List.any_eq_true.mp (List.all_eq_true.mp (by
      decide : B147Masks.all (fun c => B17Masks.any fun b => c &&& b == c) = true) m hm)
    have hm_lt : m < 2 ^ 13 := of_decide_eq_true (List.all_eq_true.mp (by
      decide : B147Masks.all (fun x => decide (x < 2 ^ 13)) = true) m hm)
    exact ⟨⟨hσne, finsetOfSubdivMask a, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩),
        hσt.trans ((finsetOfSubdivMask_subset_iff hm_lt).mpr ha_sub)⟩,
      ⟨hσne, finsetOfSubdivMask b, List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hb, rfl⟩),
        hσt.trans ((finsetOfSubdivMask_subset_iff hm_lt).mpr hb_sub)⟩⟩

private lemma B14Facets_filter_card {c : ℕ} (hc : c < 2 ^ 13) :
    (B14Facets.filter fun t => finsetOfSubdivMask c ⊆ t).card =
      (B14Masks.filter fun x => c &&& x == c).length := by
  have h14nd : B14Masks.Nodup := by decide
  rw [B14Facets_eq_masks]
  have heq : (B14Masks.map finsetOfSubdivMask).toFinset.filter (fun t => finsetOfSubdivMask c ⊆ t) =
      ((B14Masks.filter fun x => c &&& x == c).map finsetOfSubdivMask).toFinset := by
    ext s; simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
    exact ⟨by rintro ⟨⟨m, hm, rfl⟩, hs⟩; exact ⟨m, ⟨hm, (finsetOfSubdivMask_subset_iff hc).mp hs⟩,
        rfl⟩,
      by rintro ⟨m, ⟨hm, hs⟩, rfl⟩; exact ⟨⟨m, hm, rfl⟩, (finsetOfSubdivMask_subset_iff hc).mpr hs⟩⟩
  rw [heq, List.toFinset_card_of_nodup ((h14nd.filter _).map_on fun x hx y hy hxy =>
    finsetOfSubdivMask_injOn (B14Masks_lt x (List.mem_filter.mp hx).1)
      (B14Masks_lt y (List.mem_filter.mp hy).1) hxy), List.length_map]

/-- Boundary characterization $B_{147} = \partial B_{14}$: a triangle of $B_{14}$ lies in
`CP2Nine.B147Triangles` iff it is a face of a unique tetrahedron in `CP2Nine.B14Facets`. -/
theorem B147_eq_bdry_B14 (tri : Finset CP2SubdivVertex) :
    (tri ∈ B14 ∧ tri.card = 3 ∧ (B14Facets.filter fun t => tri ⊆ t).card = 1) ↔
      tri ∈ B147Triangles := by
  constructor
  · rintro ⟨htri14, hcard, huniq⟩
    rw [B14_eq_ofFacets, mem_ofFacetsFinset_iff, B14Facets_eq_masks] at htri14
    obtain ⟨_, _, hm, hsub⟩ := htri14
    rw [List.mem_toFinset, List.mem_map] at hm; obtain ⟨m, hmB, rfl⟩ := hm
    have hcard4 : maskCard 13 m = 4 := of_decide_eq_true (List.all_eq_true.mp (by
      decide : B14Masks.all (fun x => decide (maskCard 13 x = 4)) = true) m hmB)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset hsub, finsetOfSubdivMask_card, hcard4, hcard])
    have htri_eq : tri = (finsetOfSubdivMask m).erase v := by
      rw [← Finset.sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self hsub]
    let k := subdivVertexEquivFin13 v
    have hkbit : m.testBit k.val = true := mem_finsetOfSubdivMask_iff.mp
      (Finset.sdiff_subset (hv ▸ Finset.mem_singleton_self v))
    rw [htri_eq, finsetOfSubdivMask_erase] at huniq ⊢
    rw [B14Facets_filter_card (maskErase_lt (B14Masks_lt m hmB) k)] at huniq
    have hmem147 : maskErase m k.val ∈ B147Masks := by
      have hall := List.all_eq_true.mp (List.all_eq_true.mp (by
        decide : B14Masks.all (fun a => (List.finRange 13).all fun j =>
          !(a.testBit j.val && ((B14Masks.filter fun x =>
            maskErase a j.val &&& x == maskErase a j.val).length == 1)) ||
          decide (maskErase a j.val ∈ B147Masks)) = true) m hmB) k (List.mem_finRange k)
      simp only [hkbit, huniq, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at hall
      exact hall
    rw [B147Triangles_eq_masks, List.mem_toFinset, List.mem_map]; exact ⟨_, hmem147, rfl⟩
  · intro htri
    rw [B147Triangles_eq_masks, List.mem_toFinset, List.mem_map] at htri
    obtain ⟨c, hc147, rfl⟩ := htri
    have hc_lt : c < 2 ^ 13 := of_decide_eq_true (List.all_eq_true.mp (by
      decide : B147Masks.all (fun x => decide (x < 2 ^ 13)) = true) c hc147)
    have hcard : maskCard 13 c = 3 := of_decide_eq_true (List.all_eq_true.mp (by
      decide : B147Masks.all (fun x => decide (maskCard 13 x = 3)) = true) c hc147)
    have hlen : (B14Masks.filter fun x => c &&& x == c).length = 1 :=
      of_decide_eq_true (List.all_eq_true.mp (by
        decide : B147Masks.all (fun x =>
          decide ((B14Masks.filter fun y => x &&& y == x).length = 1)) = true) c hc147)
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (by rw [B14Facets_filter_card hc_lt, hlen]; omega)
    rw [Finset.mem_filter] at ht
    refine ⟨?_, by rw [finsetOfSubdivMask_card, hcard], by rw [B14Facets_filter_card hc_lt, hlen]⟩
    rw [B14_eq_ofFacets, mem_ofFacetsFinset_iff]
    exact ⟨Finset.card_pos.mp (by rw [finsetOfSubdivMask_card, hcard]; omega), t, ht.1, ht.2⟩

/-- $B_{147}$ is invariant under the $3$-fold symmetry $S$. -/
theorem B147_map_subdivPermS : B147.map subdivPermS = B147 := by
  rw [B147_eq_ofFacets, map_ofFacetsFinset, toFinset_image_eq_of_masks B147Triangles B147Masks
    finsetOfSubdivMask B147Triangles_eq_masks subdivPermS
    (maskMap (subdivVertexEquivFin13 ∘ ⇑subdivPermS ∘ subdivVertexEquivFin13.symm))
    (finsetOfSubdivMask_image subdivPermS) (by decide) (by decide)]

/-- $B_{147}$ is invariant under the involution $T$. -/
theorem B147_map_subdivPermT : B147.map subdivPermT = B147 := by
  rw [B147_eq_ofFacets, map_ofFacetsFinset, toFinset_image_eq_of_masks B147Triangles B147Masks
    finsetOfSubdivMask B147Triangles_eq_masks subdivPermT
    (maskMap (subdivVertexEquivFin13 ∘ ⇑subdivPermT ∘ subdivVertexEquivFin13.symm))
    (finsetOfSubdivMask_image subdivPermT) (by decide) (by decide)]

/-- The $14$ triangles of the canonical $7$-vertex Möbius torus triangulation $T^2_7$ on
$\mathbb{Z}/7\mathbb{Z}$. -/
def torus7Triangles : Finset (Finset (Fin 7)) :=
  Finset.univ.biUnion fun i : Fin 7 => {{i, i + 1, i + 3}, {i, i + 2, i + 3}}

/-- The $7$-vertex torus triangulation $T^2_7$. -/
def torus7 : AbstractSimplicialComplex (Fin 7) where
  faces := (ofFacetsFinset torus7Triangles).faces
  isRelLowerSet_faces := (ofFacetsFinset torus7Triangles).isRelLowerSet_faces
  singleton_mem v := ⟨Finset.singleton_nonempty v, {v, v + 1, v + 3},
    Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, by simp⟩, by simp⟩

/-- Definitional equation for `CP2Nine.torus7`. -/
theorem torus7_def : torus7.toPreAbstractSimplicialComplex = ofFacetsFinset torus7Triangles := rfl
/-- Membership characterization for `CP2Nine.torus7`. -/
@[simp, grind =] theorem mem_torus7_iff {σ : Finset (Fin 7)} :
    σ ∈ torus7 ↔ σ.Nonempty ∧ ∃ τ ∈ torus7Triangles, σ ⊆ τ := Iff.rfl
/-- Canonical vertex embedding $\mathrm{Fin}\,7 \hookrightarrow \mathrm{CP2SubdivVertex}$ sending
$(0,\dots,6) \mapsto ([147], 2, 8, 6, 5, 9, 3)$ (0-indexed: `[147], 1, 7, 5, 4, 8, 2`). -/
def b147VertexEmbed : Fin 7 ↪ CP2SubdivVertex where
  toFun := ![.center147, .orig 1, .orig 7, .orig 5, .orig 4, .orig 8, .orig 2]
  inj' a b h := by fin_cases a <;> fin_cases b <;> cases h <;> rfl
/-- Under `CP2Nine.b147VertexEmbed`, `CP2Nine.torus7` maps isomorphically onto `CP2Nine.B147`. -/
theorem torus7_map_eq_B147 :
    torus7.toPreAbstractSimplicialComplex.map b147VertexEmbed = B147 := by
  rw [torus7_def, map_ofFacetsFinset, B147_eq_ofFacets]
  let f7 : Fin 7 → Fin 13 := ![12, 1, 7, 5, 4, 8, 2]
  have hf7 : ∀ i : Fin 7, b147VertexEmbed i = subdivVertexEquivFin13.symm (f7 i) := fun i => by
    fin_cases i <;> rfl
  let T7Lit : List ℕ := [4130, 4256, 146, 50, 416, 400, 52, 292, 4368, 4116, 262, 4354, 4228, 134]
  have hT7 : (List.finRange 7).flatMap (fun i : Fin 7 =>
      [maskOfFinList [f7 i, f7 (i + 1), f7 (i + 3)],
       maskOfFinList [f7 i, f7 (i + 2), f7 (i + 3)]]) = T7Lit := by decide
  have hT7_eq : torus7Triangles.image (Finset.image b147VertexEmbed) =
      (T7Lit.map finsetOfSubdivMask).toFinset := by
    rw [← hT7]; ext s
    simp only [torus7Triangles, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_map,
      List.mem_flatMap, List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨_, ⟨i, rfl | rfl⟩, rfl⟩
      · exact ⟨_, ⟨i, Or.inl rfl⟩, by rw [← list13_toFinset_eq_mask]; ext v; simp [hf7]⟩
      · exact ⟨_, ⟨i, Or.inr rfl⟩, by rw [← list13_toFinset_eq_mask]; ext v; simp [hf7]⟩
    · rintro ⟨m, ⟨i, rfl | rfl⟩, rfl⟩
      · exact ⟨_, ⟨i, Or.inl rfl⟩, by rw [← list13_toFinset_eq_mask]; ext v; simp [hf7]⟩
      · exact ⟨_, ⟨i, Or.inr rfl⟩, by rw [← list13_toFinset_eq_mask]; ext v; simp [hf7]⟩
  rw [hT7_eq, B147Triangles_eq_masks]
  have hf : ∀ m ∈ T7Lit, m ∈ B147Masks := fun m hm => of_decide_eq_true (List.all_eq_true.mp (by
    decide : T7Lit.all (fun x => decide (x ∈ B147Masks)) = true) m hm)
  have hb : ∀ m ∈ B147Masks, m ∈ T7Lit := fun m hm => of_decide_eq_true (List.all_eq_true.mp (by
    decide : B147Masks.all (fun x => decide (x ∈ T7Lit)) = true) m hm)
  apply congrArg ofFacetsFinset; ext s; simp only [List.mem_toFinset, List.mem_map]
  exact ⟨by rintro ⟨m, hm, rfl⟩; exact ⟨m, hf m hm, rfl⟩,
    by rintro ⟨m, hm, rfl⟩; exact ⟨m, hb m hm, rfl⟩⟩
theorem B147_le_cp2NineSubdiv : B147 ≤ cp2NineSubdiv.toPreAbstractSimplicialComplex := by
  intro σ hσ; exact cp2B_le 0 (mem_B147_iff.mp hσ).1
/-- Realization homeomorphism `|torus7| ≃ₜ B147Set` induced by `CP2Nine.b147VertexEmbed`. -/
noncomputable def torus7RealizationHomeomorphB147 :
    AbstractSimplicialComplex.Realization torus7 ≃ₜ B147Set :=
  (torus7.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    b147VertexEmbed torus7_map_eq_B147 rfl B147_le_cp2NineSubdiv).trans
    (Homeomorph.setCongr (s := {x | x.1.support ∈ B147}) (t := B147Set) (by ext x; simp))
theorem B14PrimeFacets_def : B14PrimeFacets =
    { {.orig 4, .orig 1, .orig 7, .orig 8}, {.orig 1, .orig 2, .orig 7, .orig 8},
      {.orig 2, .orig 5, .orig 7, .orig 8} } := rfl
theorem B14DoublePrimeFacets_def : B14DoublePrimeFacets =
    { {.mid14, .orig 1, .orig 4, .orig 5}, {.mid14, .orig 2, .orig 4, .orig 5},
      {.mid14, .orig 1, .orig 4, .orig 8}, {.mid14, .orig 2, .orig 5, .orig 7},
      {.mid14, .center147, .orig 1, .orig 5}, {.mid14, .center147, .orig 5, .orig 7},
      {.mid14, .center147, .orig 7, .orig 2}, {.mid14, .center147, .orig 2, .orig 4},
      {.mid14, .center147, .orig 4, .orig 8}, {.mid14, .center147, .orig 8, .orig 1} } := rfl
theorem B147Triangles_def : B147Triangles =
    { {.orig 1, .orig 4, .orig 5}, {.orig 2, .orig 4, .orig 5}, {.orig 1, .orig 2, .orig 7},
      {.orig 1, .orig 4, .orig 7}, {.orig 1, .orig 2, .orig 8}, {.orig 2, .orig 5, .orig 8},
      {.orig 4, .orig 7, .orig 8}, {.orig 5, .orig 7, .orig 8}, {.orig 2, .orig 4, .center147},
      {.orig 1, .orig 5, .center147}, {.orig 2, .orig 7, .center147},
      {.orig 5, .orig 7, .center147}, {.orig 1, .orig 8, .center147},
      {.orig 4, .orig 8, .center147} } := rfl
theorem torus7RealizationHomeomorphB147_apply
    (x : AbstractSimplicialComplex.Realization torus7) :
    (torus7RealizationHomeomorphB147 x : AbstractSimplicialComplex.Realization cp2NineSubdiv).1 =
      Finsupp.mapDomain b147VertexEmbed x.1 :=
  torus7.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val (L := cp2NineSubdiv)
    b147VertexEmbed torus7_map_eq_B147 rfl B147_le_cp2NineSubdiv x
end Papers.arxiv_2205_00595.CP2Nine
