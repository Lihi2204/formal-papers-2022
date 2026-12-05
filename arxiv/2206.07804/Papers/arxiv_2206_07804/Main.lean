module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Osajda, Piotr Przytycki, "Coxeter
   groups are biautomatic", arXiv:2206.07804, https://arxiv.org/abs/2206.07804. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07804.FellowTraveller
public import Papers.arxiv_2206_07804.Regularity
public import PaperLib.Geometry.Building.Swiatkowski

/-!
# Biautomaticity of Coxeter Groups and Uniform Building Lattices

This module formalizes the two headline theorems of Section 1 (Introduction) of Damian Osajda and
Piotr Przytycki, *"Coxeter groups are biautomatic"* (`arXiv:2206.07804`):

* `coxeterGroup_isBiautomatic` (Main Theorem): every finitely generated Coxeter group $W$ is
  biautomatic, witnessed by the voracious language $\mathcal{V}$ over the simple generating set
  $S = \mathrm{range}(\mathrm{cs.simple})$.
* `uniformBuildingLattice_isBiautomatic` (Main Corollary): every group $\Gamma$ acting properly
  and cocompactly by (possibly type-permuting) building automorphisms on a nonempty Weyl-distance
  building $(C, \delta)$ of finite rank is biautomatic, via Świątkowski's transfer theorem
  (`Swiatkowski_2006, Thm 6.7`) applied to the diagram-automorphism-invariant geodesic regular
  language $\mathcal{V}$.

## Source correspondence

* Section 1 (`sec:introd`), Main Theorem: `coxeterGroup_isBiautomatic`.
* Section 1 (`sec:introd`), Main Corollary: `uniformBuildingLattice_isBiautomatic`.
-/

public section

namespace Papers.arxiv_2206_07804

section MainTheorems

private lemma prod_map_simple {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (v : List B) : (v.map cs.simple).prod = cs.wordProd v := by
  induction v with
  | nil => simp [cs.wordProd_nil]
  | cons i v ih => simp [cs.wordProd_cons, ih]

private lemma isSymmetricGeneratingSet_range_simple {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    Group.IsSymmetricGeneratingSet (Set.range cs.simple) := by
  rw [Group.isSymmetricGeneratingSet_iff]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_inv, Set.mem_range]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i, ?_⟩
      have h := congrArg Inv.inv hi
      simpa [cs.inv_simple] using h
    · rintro ⟨i, rfl⟩
      exact ⟨i, (cs.inv_simple i).symm⟩
  · rw [eq_top_iff]
    intro w _
    obtain ⟨ω, _, hprod⟩ := cs.exists_isReduced w
    rw [hprod]
    have hcl : ∀ l : List B, cs.wordProd l ∈ Subgroup.closure (Set.range cs.simple) := by
      intro l
      induction l with
      | nil => simp [cs.wordProd_nil]
      | cons i l ih =>
        rw [cs.wordProd_cons]
        exact mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) ih
    exact hcl ω

private lemma wordLength_range_simple_le_length {B W : Type*} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x : W) :
    Group.wordLength (Set.range cs.simple) x ≤ cs.length x := by
  rw [Group.wordLength_eq_setWordLength_of_symm (isSymmetricGeneratingSet_range_simple cs).inv_eq]
  obtain ⟨ω, hω, hprod⟩ := cs.exists_isReduced x
  have hword : Monoid.IsWordOver (Set.range cs.simple) (ω.map cs.simple) x := by
    refine ⟨fun a ha ↦ ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact ⟨i, rfl⟩
    · rw [prod_map_simple, ← hprod]
  calc
    Monoid.setWordLength (Set.range cs.simple) x
      ≤ (ω.map cs.simple).length := Monoid.setWordLength_le_length hword
    _ = ω.length := List.length_map _
    _ = cs.length x := by rw [hprod, hω.eq]

/-- **Main Theorem (Section 1)**: every finitely generated Coxeter group is biautomatic. -/
theorem coxeterGroup_isBiautomatic {B W : Type*} [Group W] [Finite B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Group.IsBiautomatic W := by
  obtain ⟨K₁, hK₁⟩ := voraciousLanguage_right_fellow_traveller cs
  obtain ⟨K₂, hK₂⟩ := voraciousLanguage_left_fellow_traveller cs
  refine Group.isBiautomatic_of_alphabet cs.simple
    (isSymmetricGeneratingSet_range_simple cs)
    (isRegular_voraciousLanguage cs)
    (fun g ↦ by
      obtain ⟨v, hv, hvg⟩ := exists_mem_voraciousLanguage_wordProd_eq cs g
      exact ⟨v, hv, (prod_map_simple cs v).trans hvg⟩)
    (fun g ↦ by
      simpa only [prod_map_simple] using finite_voraciousLanguage_fiber cs g)
    (C := K₁) (C' := K₂)
    (fun s g g' hg' v hv hvg v' hv' hv'g i ↦ ?_)
    (fun s g g' hg' v hv hvg v' hv' hv'g i ↦ ?_)
  · obtain ⟨j, hj⟩ := s.2
    have hrel : g' = g * cs.simple j := by rw [hg', ← hj]
    rw [prod_map_simple, prod_map_simple]
    exact (wordLength_range_simple_le_length cs _).trans
      (hK₁ j g g' hrel v hv ((prod_map_simple cs v).symm.trans hvg)
        v' hv' ((prod_map_simple cs v').symm.trans hv'g) i)
  · obtain ⟨j, hj⟩ := s.2
    have hrel : g' = cs.simple j * g := by rw [hg', ← hj]
    have hinv : s.1⁻¹ = cs.simple j := by
      have h := congrArg Inv.inv hj
      simpa [cs.inv_simple] using h.symm
    rw [prod_map_simple, hinv, prod_map_simple]
    exact (wordLength_range_simple_le_length cs _).trans
      (hK₂ j g g' hrel v hv ((prod_map_simple cs v).symm.trans hvg)
        v' hv' ((prod_map_simple cs v').symm.trans hv'g) i)

/-- **Main Corollary (Section 1)**: every uniform lattice $\Gamma$ in the automorphism group of a
nonempty Weyl-distance building $(C, \delta)$ of finite rank is biautomatic. -/
theorem uniformBuildingLattice_isBiautomatic {B W C Γ : Type*} [Group W] [Finite B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {δ : C → C → W} [cs.IsWeylBuilding δ]
    [Nonempty C] [Group Γ] [MulAction Γ C] (hΓ : cs.IsUniformBuildingLattice δ Γ) :
    Group.IsBiautomatic Γ := by
  obtain ⟨K₁, hK₁⟩ := voraciousLanguage_right_fellow_traveller cs
  obtain ⟨K₂, hK₂⟩ := voraciousLanguage_left_fellow_traveller cs
  exact cs.isBiautomatic_of_isUniformBuildingLattice_of_diagramAut_invariant hΓ
    (isRegular_voraciousLanguage cs)
    (fun _ hv ↦ isReduced_of_mem_voraciousLanguage cs hv)
    (exists_mem_voraciousLanguage_wordProd_eq cs)
    (fun _ hθ _ hv ↦ map_mem_voraciousLanguage_of_isDiagramAutomorphism cs hθ hv)
    hK₁ hK₂

end MainTheorems

end Papers.arxiv_2206_07804
