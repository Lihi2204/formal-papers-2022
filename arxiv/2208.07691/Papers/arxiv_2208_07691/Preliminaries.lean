module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samer Al Ghour, Zanyar A. Ameen, "Soft
   Maximal Topologies", arXiv:2208.07691, https://arxiv.org/abs/2208.07691. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.SoftTopology.Compact
public import PaperLib.Topology.SoftTopology.Connected

/-!
# Preliminaries on Soft Sets, Soft Topologies, and the Lattice of Soft Topologies

Formalization of Section 2 and the lattice-theoretic results of Section 3 of
Samer Al Ghour and Zanyar A. Ameen, *Soft Maximal Topologies* (`arXiv:2208.07691v2`), built on the
canonical `SoftPoint`, `SoftSet`, `SoftTopology`, `SoftSubtopology`, and `SoftMap` carriers.

## Main declarations

- **Section 2**: `softIntersection_apply`, `softUnion_apply`,
  `softTopology_axioms_iff`, `softBase_iff`, `softSubspace_isOpen_iff`,
  `softInterior_characterization`, `softClosure_characterization`,
  `subspace_interior_closure_characterization`, `interior_compl_eq_compl_closure`,
  `closure_compl_eq_compl_interior`, `softImage_apply_piecewise`, `softPreimage_apply`,
  `softBijective_iff`, `image_compl_of_bijective`, `softContinuous_iff`, `softOpenMap_iff`,
  `softHomeomorph_iff`.
- **Section 3 (lattice and `Γ`-maximality)**: `coarser_iff_le`, `iInf_softTopology_isOpen_iff`,
  `sInf_softTopology_isOpen_iff`, `existsUnique_smallest_softTopology`,
  `generateFrom_isOpen_of_mem`, `generateFrom_le_iff`, `sup_eq_generateFrom_union`,
  `sup_eq_generateFrom_inter`, `softTopology_completeLattice_summary`,
  `indiscrete_isLeast`, `discrete_isGreatest`, `discrete_isMaximalWith_isT2`,
  `indiscrete_isMinimalCompact`, `indiscrete_isMinimalConnected`, `isMaximalWith_iff`.

## Source correspondence

- Soft intersections and unions (, `main.tex:83-89`): `softIntersection_apply`,
  `softUnion_apply`.
- Soft topologies, closed sets, bases, subspaces, interior, and closure (,
  `main.tex:92-113`): `softTopology_axioms_iff`, `softBase_iff`, `softSubspace_isOpen_iff`,
  `softInterior_characterization`, `softClosure_characterization`,
  `subspace_interior_closure_characterization`.
- Complement duality between soft interior and closure (, `main.tex:115-117`):
  `interior_compl_eq_compl_closure`, `closure_compl_eq_compl_interior`.
- Soft functions, piecewise image/preimage, bijections, complement preservation (,
  , `main.tex:120-145`), and soft continuity, openness, and homeomorphisms
  (`main.tex:150-157`): `softImage_apply_piecewise`, `softPreimage_apply`, `softBijective_iff`,
  `image_compl_of_bijective`, `softContinuous_iff`, `softOpenMap_iff`, `softHomeomorph_iff`.
- Coarser/finer order, arbitrary meets, unique smallest generated soft topology, joins, and the
  complete lattice of soft topologies (, ,
  , , `main.tex:161-198`): `coarser_iff_le`,
  `iInf_softTopology_isOpen_iff`, `sInf_softTopology_isOpen_iff`,
  `existsUnique_smallest_softTopology`, `generateFrom_isOpen_of_mem`, `generateFrom_le_iff`,
  `sup_eq_generateFrom_union`, `sup_eq_generateFrom_inter`,
  `softTopology_completeLattice_summary`.
- Extremal soft topologies (, `main.tex:200-202`) and `Γ`-maximal soft topologies
  (, `main.tex:206-208`): `indiscrete_isLeast`, `discrete_isGreatest`,
  `discrete_isMaximalWith_isT2`, `indiscrete_isMinimalCompact`, `indiscrete_isMinimalConnected`,
  `isMaximalWith_iff`.
-/

namespace Papers.arxiv_2208_07691

public section

open Set

universe u v u₁ u₂ v₁ v₂

/-! ### Section 2: Soft Sets, Soft Topologies, and Soft Functions -/

section Section2

variable {Z : Type u} {E : Type v}

/-- The intersection `⨅ i, Y i` of an indexed family of soft sets over `(Z, E)` has parameter
fibers given by the pointwise intersections `⋂ i, Y i e`. -/
theorem softIntersection_apply {ι : Sort*} (Y : ι → SoftSet Z E) (e : E) :
    (⨅ i, Y i) e = ⋂ i, Y i e :=
  SoftSet.iInf_apply Y e

/-- The union `⨆ i, Y i` of an indexed family of soft sets over `(Z, E)` has parameter fibers
given by the pointwise unions `⋃ i, Y i e`. -/
theorem softUnion_apply {ι : Sort*} (Y : ι → SoftSet Z E) (e : E) :
    (⨆ i, Y i) e = ⋃ i, Y i e :=
  SoftSet.iSup_apply Y e

/-- A family of soft sets `P : SoftSet Z E → Prop` arises as the open soft sets of a soft
topology on `(Z, E)` if and only if it contains `⊥` and `⊤` and is closed under binary meets and
arbitrary suprema. -/
theorem softTopology_axioms_iff (P : SoftSet Z E → Prop) :
    (∃ τ : SoftTopology Z E, τ.IsOpen = P) ↔
      P ⊥ ∧ P ⊤ ∧ (∀ U V, P U → P V → P (U ⊓ V)) ∧
        (∀ S : Set (SoftSet Z E), (∀ U ∈ S, P U) → P (sSup S)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, rfl⟩
    exact ⟨τ.isOpen_bot, τ.isOpen_top, fun _ _ hU hV ↦ τ.isOpen_inter hU hV,
      fun _ hS ↦ τ.isOpen_sSup hS⟩
  · rintro ⟨hbot, htop, hinter, hsSup⟩
    exact ⟨SoftTopology.mk P hbot htop (fun hU hV ↦ hinter _ _ hU hV)
      (fun hS ↦ hsSup _ hS), rfl⟩

/-- A soft set `F` is soft closed in `τ` if and only if its complement `Fᶜ` is soft open in `τ`. -/
theorem softClosed_iff (τ : SoftTopology Z E) (F : SoftSet Z E) :
    τ.IsClosed F ↔ τ.IsOpen Fᶜ :=
  Iff.rfl

/-- A subcollection `B : Set (SoftSet Z E)` is a soft base for `τ` if and only if every member of
`B` is `τ`-open and every `τ`-open soft set is a supremum of members of `B`. -/
theorem softBase_iff (τ : SoftTopology Z E) (B : Set (SoftSet Z E)) :
    τ.IsBase B ↔ (∀ U ∈ B, τ.IsOpen U) ∧ ∀ U, τ.IsOpen U → ∃ S ⊆ B, U = sSup S :=
  SoftTopology.isBase_iff τ

/-- For any soft subset `Y : SoftSet Z E`, the open soft sets of the soft relative topology
`τ.subspace Y` are precisely the intersections `G ⊓ Y` with `G` `τ`-open. -/
theorem softSubspace_isOpen_iff (τ : SoftTopology Z E) (Y U : SoftSet Z E) :
    (τ.subspace Y).IsOpen U ↔ ∃ G, τ.IsOpen G ∧ U = G ⊓ Y :=
  SoftTopology.isOpen_subspace_iff τ Y U

/-- The soft interior `τ.interior Y` is the largest `τ`-open soft set contained in `Y`. -/
theorem softInterior_characterization (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    τ.IsOpen (τ.interior Y) ∧ τ.interior Y ≤ Y ∧
      ∀ U, τ.IsOpen U → U ≤ Y → U ≤ τ.interior Y :=
  ⟨τ.isOpen_interior Y, τ.interior_le Y, fun _ hU hUY ↦ SoftTopology.interior_maximal hUY hU⟩

/-- The soft closure `τ.closure Y` is the smallest `τ`-closed soft set containing `Y`. -/
theorem softClosure_characterization (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    τ.IsClosed (τ.closure Y) ∧ Y ≤ τ.closure Y ∧
      ∀ F, τ.IsClosed F → Y ≤ F → τ.closure Y ≤ F :=
  ⟨τ.isClosed_closure Y, τ.le_closure Y, fun _ hF hYF ↦ SoftTopology.closure_minimal hYF hF⟩

/-- In a soft subspace `(X, τ.subspace X)`, the relative interior and relative closure of a soft
subset `Y ≤ X` are respectively the largest `(τ.subspace X)`-open soft set contained in `Y` and
the smallest `(τ.subspace X)`-closed soft set containing `Y`. -/
theorem subspace_interior_closure_characterization (τ : SoftTopology Z E)
    {X Y : SoftSet Z E} (hYX : Y ≤ X) :
    ((τ.subspace X).IsOpen ((τ.subspace X).interior Y) ∧
        (τ.subspace X).interior Y ≤ Y ∧
        ∀ U, (τ.subspace X).IsOpen U → U ≤ Y → U ≤ (τ.subspace X).interior Y) ∧
      ((τ.subspace X).IsClosed ((τ.subspace X).closure Y) ∧
        Y ≤ (τ.subspace X).closure Y ∧
        ∀ F, (τ.subspace X).IsClosed F → Y ≤ F → (τ.subspace X).closure Y ≤ F) :=
  ⟨⟨(τ.subspace X).isOpen_interior Y, (τ.subspace X).interior_le Y,
      fun _ hU hUY ↦ SoftSubtopology.interior_maximal hUY hU⟩,
    ⟨(τ.subspace X).isClosed_closure Y, (τ.subspace X).le_closure hYX,
      fun _ hF hYF ↦ SoftSubtopology.closure_minimal (inf_le_left.trans hYF) hF⟩⟩

/-- Soft interior of a complement equals the complement of the soft closure. -/
theorem interior_compl_eq_compl_closure (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    τ.interior Yᶜ = (τ.closure Y)ᶜ :=
  τ.interior_compl Y

/-- Soft closure of a complement equals the complement of the soft interior. -/
theorem closure_compl_eq_compl_interior (τ : SoftTopology Z E) (Y : SoftSet Z E) :
    τ.closure Yᶜ = (τ.interior Y)ᶜ :=
  τ.closure_compl Y

/-- Piecewise fiber formula for the soft image `f.image A` under a soft function
`f : SoftMap Z E Y' E'`. -/
theorem softImage_apply_piecewise {Y' : Type u₂} {E' : Type v₂}
    (f : SoftMap Z E Y' E') (A : SoftSet Z E) (e' : E')
    [Decidable (f.paramMap ⁻¹' {e'}).Nonempty] :
    f.image A e' =
      if (f.paramMap ⁻¹' {e'}).Nonempty then
        ⋃ e ∈ f.paramMap ⁻¹' {e'}, f.pointMap '' A e
      else ∅ := by
  rw [SoftMap.image_apply]
  split_ifs with hne
  · rfl
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Fiber formula for the soft preimage `f.preimage B` under a soft function
`f : SoftMap Z E Y' E'`. -/
theorem softPreimage_apply {Y' : Type u₂} {E' : Type v₂}
    (f : SoftMap Z E Y' E') (B : SoftSet Y' E') (e : E) :
    f.preimage B e = f.pointMap ⁻¹' B (f.paramMap e) :=
  SoftMap.preimage_apply f B e

/-- A soft function `f` is bijective if and only if both `f.pointMap` and `f.paramMap` are
bijective. -/
theorem softBijective_iff {Y' : Type u₂} {E' : Type v₂} (f : SoftMap Z E Y' E') :
    f.Bijective ↔ Function.Bijective f.pointMap ∧ Function.Bijective f.paramMap :=
  SoftMap.bijective_iff

/-- A bijective soft function preserves soft complements under `SoftMap.image`. -/
theorem image_compl_of_bijective {Y' : Type u₂} {E' : Type v₂}
    {f : SoftMap Z E Y' E'} (hf : f.Bijective) (A : SoftSet Z E) :
    f.image Aᶜ = (f.image A)ᶜ :=
  SoftMap.image_compl_of_bijective hf A

/-- A soft function `f` is soft continuous from `τ` to `σ` if and only if the soft preimage of
every `σ`-open soft set is `τ`-open. -/
theorem softContinuous_iff {Y' : Type u₂} {E' : Type v₂}
    (τ : SoftTopology Z E) (σ : SoftTopology Y' E') (f : SoftMap Z E Y' E') :
    f.IsContinuous τ σ ↔ ∀ U, σ.IsOpen U → τ.IsOpen (f.preimage U) :=
  SoftMap.isContinuous_iff

/-- A soft function `f` is soft open from `τ` to `σ` if and only if the soft image of every
`τ`-open soft set is `σ`-open. -/
theorem softOpenMap_iff {Y' : Type u₂} {E' : Type v₂}
    (τ : SoftTopology Z E) (σ : SoftTopology Y' E') (f : SoftMap Z E Y' E') :
    f.IsOpenMap τ σ ↔ ∀ U, τ.IsOpen U → σ.IsOpen (f.image U) :=
  SoftMap.isOpenMap_iff

/-- A soft function `f` is a soft homeomorphism from `τ` to `σ` if and only if it is soft
continuous, soft open, and bijective. -/
theorem softHomeomorph_iff {Y' : Type u₂} {E' : Type v₂}
    (τ : SoftTopology Z E) (σ : SoftTopology Y' E') (f : SoftMap Z E Y' E') :
    f.IsHomeomorph τ σ ↔ f.IsContinuous τ σ ∧ f.IsOpenMap τ σ ∧ f.Bijective :=
  SoftMap.isHomeomorph_iff

end Section2

/-! ### Section 3: Lattice of Soft Topologies and `Γ`-Maximality -/

section Section3Lattice

variable {Z : Type u} {E : Type v}

/-- `τ₁` is coarser than `τ₂` (equivalently, `τ₂` is finer than `τ₁`) if and only if every
`τ₁`-open soft set is `τ₂`-open. -/
theorem coarser_iff_le (τ₁ τ₂ : SoftTopology Z E) :
    τ₁ ≤ τ₂ ↔ ∀ U, τ₁.IsOpen U → τ₂.IsOpen U :=
  SoftTopology.le_iff

/-- The intersection `⨅ α, τ α` of an indexed family of soft topologies on `(Z, E)` is a soft
topology whose open soft sets are those open in every `τ α`. -/
theorem iInf_softTopology_isOpen_iff {α : Sort*} (τ : α → SoftTopology Z E) (U : SoftSet Z E) :
    (⨅ α, τ α).IsOpen U ↔ ∀ a, (τ a).IsOpen U :=
  SoftTopology.iInf_isOpen_iff

/-- The intersection `sInf ℱ` of a set of soft topologies on `(Z, E)` is a soft topology whose
open soft sets are those open in every `τ ∈ ℱ`. -/
theorem sInf_softTopology_isOpen_iff (ℱ : Set (SoftTopology Z E)) (U : SoftSet Z E) :
    (sInf ℱ).IsOpen U ↔ ∀ τ ∈ ℱ, τ.IsOpen U :=
  SoftTopology.sInf_isOpen_iff

/-- For any collection `C : Set (SoftSet Z E)` of soft sets, there exists a unique smallest soft
topology on `(Z, E)` containing `C`. -/
theorem existsUnique_smallest_softTopology (C : Set (SoftSet Z E)) :
    ∃! τ : SoftTopology Z E,
      (∀ U ∈ C, τ.IsOpen U) ∧ ∀ σ : SoftTopology Z E, (∀ U ∈ C, σ.IsOpen U) → τ ≤ σ :=
  SoftTopology.existsUnique_smallest C

/-- Every member of `C` is open in the generated soft topology `SoftTopology.generateFrom C`. -/
theorem generateFrom_isOpen_of_mem {C : Set (SoftSet Z E)} {U : SoftSet Z E} (hU : U ∈ C) :
    (SoftTopology.generateFrom C).IsOpen U :=
  SoftTopology.isOpen_generateFrom_of_mem hU

/-- `SoftTopology.generateFrom C` is coarser than `τ` if and only if every member of `C` is
`τ`-open. -/
theorem generateFrom_le_iff {C : Set (SoftSet Z E)} {τ : SoftTopology Z E} :
    SoftTopology.generateFrom C ≤ τ ↔ ∀ U ∈ C, τ.IsOpen U :=
  SoftTopology.generateFrom_le_iff

/-- The join `τ₁ ⊔ τ₂` of two soft topologies equals the soft topology generated by the union of
their open soft sets. -/
theorem sup_eq_generateFrom_union (τ₁ τ₂ : SoftTopology Z E) :
    τ₁ ⊔ τ₂ = SoftTopology.generateFrom ({U | τ₁.IsOpen U} ∪ {V | τ₂.IsOpen V}) := by
  refine le_antisymm ?_ ?_
  · refine sup_le ?_ ?_
    · exact SoftTopology.le_iff.mpr fun U hU ↦
        SoftTopology.isOpen_generateFrom_of_mem (Or.inl hU)
    · exact SoftTopology.le_iff.mpr fun V hV ↦
        SoftTopology.isOpen_generateFrom_of_mem (Or.inr hV)
  · refine SoftTopology.generateFrom_le_iff.mpr ?_
    rintro U (hU | hU)
    · exact hU.mono le_sup_left
    · exact hU.mono le_sup_right

/-- The join `τ₁ ⊔ τ₂` of two soft topologies equals the soft topology generated by the pairwise
intersections `{U ⊓ V | τ₁.IsOpen U, τ₂.IsOpen V}`. -/
theorem sup_eq_generateFrom_inter (τ₁ τ₂ : SoftTopology Z E) :
    τ₁ ⊔ τ₂ = SoftTopology.generateFrom {U ⊓ V | (U) (V) (_ : τ₁.IsOpen U) (_ : τ₂.IsOpen V)} :=
  SoftTopology.join_eq_generateFrom_inter τ₁ τ₂

/-- The collection `SoftTopology Z E` of all soft topologies on `(Z, E)` is a complete lattice
under inclusion of open soft sets, with greatest lower bound `sInf` and least upper bound `sSup`
(equivalently `SoftTopology.generateFrom (⋃ τ ∈ S, {U | τ.IsOpen U})`). -/
theorem softTopology_completeLattice_summary (S : Set (SoftTopology Z E)) :
    IsGLB S (sInf S) ∧ IsLUB S (sSup S) ∧
      sSup S = SoftTopology.generateFrom (⋃ τ ∈ S, {U | τ.IsOpen U}) :=
  ⟨isGLB_sInf S, isLUB_sSup S, SoftTopology.sSup_eq_generateFrom S⟩

/-- The indiscrete soft topology `SoftTopology.indiscrete` is the least element in the lattice of
soft topologies on `(Z, E)`. -/
theorem indiscrete_isLeast (τ : SoftTopology Z E) :
    (SoftTopology.indiscrete : SoftTopology Z E) ≤ τ :=
  bot_le

/-- The discrete soft topology `SoftTopology.discrete` is the greatest element in the lattice of
soft topologies on `(Z, E)`. -/
theorem discrete_isGreatest (τ : SoftTopology Z E) :
    τ ≤ (SoftTopology.discrete : SoftTopology Z E) :=
  le_top

/-- The discrete soft topology `SoftTopology.discrete` is a maximal soft $T_2$ topology on
`(Z, E)`. -/
theorem discrete_isMaximalWith_isT2 :
    (SoftTopology.discrete : SoftTopology Z E).IsMaximalWith SoftTopology.IsT2 :=
  SoftTopology.isMaximalWith_isT2_discrete

/-- For any base and parameter types `Z` and `E`, the indiscrete soft topology is soft compact
and minimal among soft compact topologies (no strictly coarser soft topology exists). -/
theorem indiscrete_isMinimalCompact :
    (SoftTopology.indiscrete : SoftTopology Z E).IsCompact ∧
      ∀ τ : SoftTopology Z E, τ < SoftTopology.indiscrete → ¬ τ.IsCompact :=
  ⟨SoftTopology.isCompact_indiscrete, fun _ hlt _ ↦ not_lt_bot hlt⟩

/-- Over nonempty base and parameter types `Z` and `E`, the indiscrete soft topology is soft
connected and minimal among soft connected topologies (no strictly coarser soft topology
exists). -/
theorem indiscrete_isMinimalConnected [Nonempty Z] [Nonempty E] :
    (SoftTopology.indiscrete : SoftTopology Z E).IsConnected ∧
      ∀ τ : SoftTopology Z E, τ < SoftTopology.indiscrete → ¬ τ.IsConnected :=
  ⟨SoftTopology.isConnected_indiscrete, fun _ hlt _ ↦ not_lt_bot hlt⟩

/-- A soft topology `τ` is `Γ`-maximal if and only if `τ` satisfies `Γ` and no strictly finer
soft topology `τ < τ'` satisfies `Γ`. -/
theorem isMaximalWith_iff (Γ : SoftTopology Z E → Prop) (τ : SoftTopology Z E) :
    τ.IsMaximalWith Γ ↔ Γ τ ∧ ∀ τ', τ < τ' → ¬ Γ τ' :=
  SoftTopology.isMaximalWith_iff

end Section3Lattice

end

end Papers.arxiv_2208_07691
