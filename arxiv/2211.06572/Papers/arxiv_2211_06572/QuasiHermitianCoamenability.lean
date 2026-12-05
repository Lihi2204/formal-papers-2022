module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bat-Od Battseren, "Quasi-Hermitian pair and
   co-amenability", arXiv:2211.06572, https://arxiv.org/abs/2211.06572. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06572.QuasiHermitianChar
public import Papers.arxiv_2211_06572.Coamenability

/-!
# Quasi-Hermitian Pairs Imply Co-Amenability

This module proves the main theorem of Battseren's *"Quasi-Hermitian pair and co-amenability"*
(`arXiv:2211.06572v1`) together with its corollaries and concrete examples:

1. **Main Theorem**: Every quasi-Hermitian pair `(G, H)` has `H` co-amenable in `G`
   (`isCoamenable_of_isQuasiHermitianPair`).
2. **Discrete-Group Corollary**: Every quasi-Hermitian discrete group is amenable
   (`hasFoelnerSets_of_isQuasiHermitianGroup`, `amenable_of_isQuasiHermitianGroup`).
3. **Normal Non-Amenable Subgroup Example**: If `H ◁ G` is non-amenable and `G ⧸ H` is
   quasi-Hermitian, then `G` is not quasi-Hermitian while `(G, H)` is quasi-Hermitian
   (`example_normal_nonamenable_quasiHermitian_quotient`), illustrated concretely on
   `(FreeGroup (Fin 2), Subgroup.freeGroupParitySubgroup)` (`freeGroupParitySubgroup_example`).
4. **Counterexample to Literal Condition `(vi)`**: On `(FreeGroup (Fin 2), ⊥)`, the literal
   `p`-independent `PF^*_1` condition holds trivially while the pair is not quasi-Hermitian
   (`free_group_two_literal_vi_counterexample`).

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06572

/-! ## Canonical Enveloping Identification for Quasi-Hermitian Pairs -/

section MainTheorem

variable {G : Type*} [Group G]

/-- The `p = 1` specialization of `pfToReduced` coincides with `pfOneToReduced`. -/
theorem pfToReduced_one_eq_pfOneToReduced (H : Subgroup G) :
    pfToReduced H 1 one_mem_pfIcc = pfOneToReduced H := by
  refine StarAlgHom.ext <| congrFun <| (denseRange_toPF H 1 one_mem_pfIcc).equalizer
    (continuous_pfToReduced H 1 one_mem_pfIcc) (continuous_pfOneToReduced H) ?_
  ext a
  simp

/-- When `(G, H)` is quasi-Hermitian, the enveloping $C^*$-algebra of $PF^*_1(G:H)$ is canonically
$*$-isomorphic to $C^*_{\lambda_{G/H}}(G)$. -/
def envelopingPFOneEquivReducedOfIsQuasiHermitianPair (H : Subgroup G)
    (h : IsQuasiHermitianPair G H) :
    StarAlgebra.EnvelopingCStarAlgebra (PseudoFunctionAlgebra G H 1 one_mem_pfIcc) ≃⋆ₐ[ℂ]
      ReducedCosetCStarAlgebra G H :=
  cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius
    (pfToReduced H 1 one_mem_pfIcc)
    (isNestedPair_pfToReduced H 1 one_mem_pfIcc)
    (pfGroupAlgebra H 1 one_mem_pfIcc)
    (dense_pfGroupAlgebra H 1 one_mem_pfIcc)
    h.hasInvariantSpectralRadius_pfOne_to_reduced

/-- Under `IsQuasiHermitianPair G H`, `envelopingPFOneToReduced H` coincides with the canonical
$*$-isomorphism `envelopingPFOneEquivReducedOfIsQuasiHermitianPair H h`. -/
theorem envelopingPFOneToReduced_eq_equiv (H : Subgroup G) (h : IsQuasiHermitianPair G H) :
    envelopingPFOneToReduced H =
      (envelopingPFOneEquivReducedOfIsQuasiHermitianPair H h).toStarAlgHom := by
  apply StarAlgebra.enveloping_hom_ext
  refine StarAlgHom.ext fun T ↦ ?_
  change envelopingPFOneToReduced H (StarAlgebra.toEnveloping _ T) =
    cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius
      (pfToReduced H 1 one_mem_pfIcc)
      (isNestedPair_pfToReduced H 1 one_mem_pfIcc)
      (pfGroupAlgebra H 1 one_mem_pfIcc)
      (dense_pfGroupAlgebra H 1 one_mem_pfIcc)
      h.hasInvariantSpectralRadius_pfOne_to_reduced
      (StarAlgebra.toEnveloping _ T)
  rw [envelopingPFOneToReduced_toEnveloping,
    cstarAlgebraEquivEnvelopingOfInvariantSpectralRadius_toEnveloping,
    pfToReduced_one_eq_pfOneToReduced]

/-- If `(G, H)` is quasi-Hermitian, then the canonical quotient homomorphism
$C^*(PF^*_1(G:H)) \twoheadrightarrow C^*_{\lambda_{G/H}}(G)$ is injective. -/
theorem injective_envelopingPFOneToReduced_of_isQuasiHermitianPair (H : Subgroup G)
    (h : IsQuasiHermitianPair G H) :
    Function.Injective (envelopingPFOneToReduced H) := by
  rw [envelopingPFOneToReduced_eq_equiv H h]
  exact (envelopingPFOneEquivReducedOfIsQuasiHermitianPair H h).injective

/-- **Theorem A** (`arXiv:2211.06572v1`, Theorem 1): If `(G, H)` is a quasi-Hermitian pair, then
`H` is co-amenable in `G`. -/
theorem isCoamenable_of_isQuasiHermitianPair (H : Subgroup G)
    (h : IsQuasiHermitianPair G H) : H.IsCoamenable :=
  isCoamenable_of_injective_envelopingPFOneToReduced H
    (injective_envelopingPFOneToReduced_of_isQuasiHermitianPair H h)

/-- **Corollary 13** (Følner formulation): Every quasi-Hermitian discrete group admits Følner
sets. -/
theorem hasFoelnerSets_of_isQuasiHermitianGroup (h : IsQuasiHermitianGroup G) :
    TauCeti.HasFoelnerSets G :=
  (Subgroup.isCoamenable_bot_iff_hasFoelnerSets (G := G)).mp
    (isCoamenable_of_isQuasiHermitianPair (⊥ : Subgroup G) h)

/-- **Corollary 13** (topological discrete-group formulation): Every quasi-Hermitian discrete group
is amenable. -/
theorem amenable_of_isQuasiHermitianGroup [TopologicalSpace G] [IsTopologicalGroup G]
    [DiscreteTopology G] (h : IsQuasiHermitianGroup G) :
    TauCeti.Amenable G :=
  (Subgroup.isCoamenable_bot_iff_amenable (G := G)).mp
    (isCoamenable_of_isQuasiHermitianPair (⊥ : Subgroup G) h)

end MainTheorem

/-! ## Examples, Separation Witnesses, and Erratum Counterexample -/

section Examples

variable {G : Type*} [Group G]

/-- **Example 8**: If $H \trianglelefteq G$ is a non-amenable normal subgroup
whose quotient $G / H$ is quasi-Hermitian, then $G$ is not quasi-Hermitian while $(G, H)$ is
quasi-Hermitian. -/
theorem example_normal_nonamenable_quasiHermitian_quotient (H : Subgroup G) [H.Normal]
    (hH : ¬ TauCeti.HasFoelnerSets H) (hQ : IsQuasiHermitianGroup (G ⧸ H)) :
    ¬ IsQuasiHermitianGroup G ∧ IsQuasiHermitianPair G H := by
  have hQH : IsQuasiHermitianPair G H := (isQuasiHermitianPair_iff_normal H).mpr hQ
  have hco : H.IsCoamenable := isCoamenable_of_isQuasiHermitianPair H hQH
  refine ⟨fun hG ↦ ?_, hQH⟩
  exact hH (hco.hasFoelnerSets_iff.mp (hasFoelnerSets_of_isQuasiHermitianGroup hG))

/-- Concrete instantiation of Example 8 on `G = FreeGroup (Fin 2)` and its index-2 parity subgroup
`H = Subgroup.freeGroupParitySubgroup`: `H` is a proper nontrivial non-amenable normal subgroup
with quasi-Hermitian quotient `G ⧸ H`, so `G` is not quasi-Hermitian whereas `(G, H)` is
quasi-Hermitian and `H` is co-amenable in `G`. -/
theorem freeGroupParitySubgroup_example :
    let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.freeGroupParityHom.ker
    H = Subgroup.freeGroupParitySubgroup ∧
      H.Normal ∧
      H ≠ ⊥ ∧
      H ≠ ⊤ ∧
      ¬ TauCeti.HasFoelnerSets H ∧
      IsQuasiHermitianGroup (FreeGroup (Fin 2) ⧸ H) ∧
      ¬ IsQuasiHermitianGroup (FreeGroup (Fin 2)) ∧
      IsQuasiHermitianPair (FreeGroup (Fin 2)) H ∧
      H.IsCoamenable ∧
      ¬ (⊥ : Subgroup (FreeGroup (Fin 2))).IsCoamenable := by
  dsimp only
  set H : Subgroup (FreeGroup (Fin 2)) := Subgroup.freeGroupParityHom.ker
  have hdef : H = Subgroup.freeGroupParitySubgroup := Subgroup.freeGroupParitySubgroup_def.symm
  have hnorm : H.Normal := inferInstance
  have hfi : H.FiniteIndex := hdef.symm ▸ Subgroup.instFiniteIndexFreeGroupParitySubgroup
  have hco : H.IsCoamenable := hdef.symm ▸ Subgroup.isCoamenable_freeGroupParitySubgroup
  have hnotBot : ¬ (⊥ : Subgroup (FreeGroup (Fin 2))).IsCoamenable :=
    Subgroup.not_isCoamenable_bot_freeGroup
  have hnotF : ¬ TauCeti.HasFoelnerSets H := by
    intro hH
    have hFG : TauCeti.HasFoelnerSets (FreeGroup (Fin 2)) := hco.hasFoelnerSets_iff.mpr hH
    exact hnotBot ((Subgroup.isCoamenable_bot_iff_hasFoelnerSets (G := FreeGroup (Fin 2))).mpr hFG)
  have hQH : IsQuasiHermitianPair (FreeGroup (Fin 2)) H := isQuasiHermitianPair_of_finiteIndex H
  have hQ : IsQuasiHermitianGroup (FreeGroup (Fin 2) ⧸ H) :=
    (isQuasiHermitianPair_iff_normal H).mp hQH
  have hex := example_normal_nonamenable_quasiHermitian_quotient H hnotF hQ
  exact ⟨hdef, hnorm,
    Subgroup.freeGroupParitySubgroup_def ▸ Subgroup.freeGroupParitySubgroup_ne_bot_and_ne_top.1,
    Subgroup.freeGroupParitySubgroup_def ▸ Subgroup.freeGroupParitySubgroup_ne_bot_and_ne_top.2,
    hnotF, hQ, hex.1, hex.2,
    isCoamenable_of_isQuasiHermitianPair H hex.2,
    hnotBot⟩

/-- Counterexample to the literal wording of condition `(vi)` in the characterization theorem
(`arXiv:2211.06572v1`, Theorem 10 `(vi)`), which asks that `Sp([f], PF^*_1(G:H))` (rather than
`Sp([f], PF^*_p(G:H))`) be independent of `p ∈ [1, 2]`: on `(FreeGroup (Fin 2), ⊥)` the literal
condition holds trivially for every `f`, whereas `(FreeGroup (Fin 2), ⊥)` is not
quasi-Hermitian. -/
theorem free_group_two_literal_vi_counterexample :
    (∀ (f : CStarAlgebra.GroupAlgebra (FreeGroup (Fin 2)))
        (p₁ : ℝ) (_ : p₁ ∈ Set.Icc (1 : ℝ) 2)
        (p₂ : ℝ) (_ : p₂ ∈ Set.Icc (1 : ℝ) 2),
        spectrum ℂ (groupAlgebraToPF (⊥ : Subgroup (FreeGroup (Fin 2))) 1 one_mem_pfIcc f) =
          spectrum ℂ (groupAlgebraToPF (⊥ : Subgroup (FreeGroup (Fin 2))) 1 one_mem_pfIcc f)) ∧
      ¬ IsQuasiHermitianPair (FreeGroup (Fin 2)) (⊥ : Subgroup (FreeGroup (Fin 2))) := by
  refine ⟨fun _ _ _ _ _ ↦ rfl, fun hQH ↦ ?_⟩
  exact Subgroup.not_isCoamenable_bot_freeGroup
    (isCoamenable_of_isQuasiHermitianPair (⊥ : Subgroup (FreeGroup (Fin 2))) hQH)

end Examples

end Papers.arxiv_2211_06572

end
