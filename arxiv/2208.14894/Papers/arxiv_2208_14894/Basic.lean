module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Phan, "Quasiperfect graph",
   arXiv:2208.14894, https://arxiv.org/abs/2208.14894. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

/-!
# Quasiperfect Graphs: Core Definitions and Basic Properties

This module formalizes the inductive definition of quasiperfect graphs and their fundamental
properties from Sections 1–2 of Veronica Phan, *"Quasiperfect graph"* (`arXiv:2208.14894`,
`main.tex`):

1. **Inductive definition, prime sets, and symmetries**:
   - `Papers.arxiv_2208_14894.IsQuasiperfect`: well-founded inductive predicate on finite simple
     graphs via `Nat.card V`, with base case `IsEmpty V` (`K₀`) and inductive step requiring both
     a prime independent set `PI` and a prime clique `PK` whose complements induce quasiperfect
     subgraphs.
   - `Papers.arxiv_2208_14894.IsPrimeIndepSet`, `Papers.arxiv_2208_14894.IsPrimeClique`:
     prime independent sets and prime cliques with `_def` and `@[simp, grind =] _iff` APIs,
     `isQuasiperfect_of_isEmpty`, and `isQuasiperfect_iff_exists_isPrime`.
   - Graph isomorphism invariance (`Iso.isPrimeIndepSet_iff`, `Iso.isPrimeClique_iff`,
     `Iso.isQuasiperfect_iff`) and complement duality (`isPrimeIndepSet_compl_iff`,
     `isPrimeClique_compl_iff`).
2. **Clique-chromatic equality and concrete witnesses**:
   - `Papers.arxiv_2208_14894.colorable_cliqueNum_of_isQuasiperfect`,
     `Papers.arxiv_2208_14894.chromaticNumber_eq_cliqueNum_of_isQuasiperfect`,
     `Papers.arxiv_2208_14894.toNat_chromaticNumber_eq_cliqueNum_of_isQuasiperfect`.
   - Concrete witnesses `isQuasiperfect_empty`, `isQuasiperfect_bot`, `isQuasiperfect_top`,
     `isQuasiperfect_cycleGraph_four`, and `not_isQuasiperfect_cycleGraph_five`.
3. **Complement closure**:
   - `Papers.arxiv_2208_14894.isQuasiperfect_compl`,
     `Papers.arxiv_2208_14894.isQuasiperfect_compl_iff`, and
     `Papers.arxiv_2208_14894.chromaticNumber_compl_eq_indepNum_of_isQuasiperfect`.

## Main declarations

- `Papers.arxiv_2208_14894.IsQuasiperfect`
- `Papers.arxiv_2208_14894.IsPrimeIndepSet`, `Papers.arxiv_2208_14894.IsPrimeClique`
- `Papers.arxiv_2208_14894.Iso.isQuasiperfect_iff`
- `Papers.arxiv_2208_14894.chromaticNumber_eq_cliqueNum_of_isQuasiperfect`
- `Papers.arxiv_2208_14894.isQuasiperfect_compl`,
  `Papers.arxiv_2208_14894.isQuasiperfect_compl_iff`,
  `Papers.arxiv_2208_14894.chromaticNumber_compl_eq_indepNum_of_isQuasiperfect`

## Source correspondence

- `main.tex`:
  -  (Definition 1, lines 20–28): `IsQuasiperfect`, `IsPrimeIndepSet`,
    `IsPrimeClique`, `isQuasiperfect_of_isEmpty`, `isQuasiperfect_iff_exists_isPrime`.
  -  (Theorem 1, lines 31–41): `chromaticNumber_eq_cliqueNum_of_isQuasiperfect`,
    `colorable_cliqueNum_of_isQuasiperfect`,
    `toNat_chromaticNumber_eq_cliqueNum_of_isQuasiperfect`.
  -  (Theorem 2, lines 43–53): `isQuasiperfect_compl`, `isQuasiperfect_compl_iff`,
    `chromaticNumber_compl_eq_indepNum_of_isQuasiperfect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_14894

open SimpleGraph

section DefinitionAndSymmetries

/-! ### Inductive definition, prime sets, and symmetries -/

private lemma card_compl_lt_of_forall_maximumClique {V : Type*} [Finite V] {G : SimpleGraph V}
    {PI : Finset V} (h : ∀ C : Finset V, G.IsMaximumClique C → ∃ v ∈ PI, v ∈ C) :
    Nat.card ↥((PI : Set V)ᶜ) < Nat.card V := by
  obtain ⟨C, hC⟩ := G.maximumClique_exists
  obtain ⟨v, hv, _⟩ := h C hC
  exact Finite.card_subtype_lt (not_not.mpr hv)

private lemma card_compl_lt_of_forall_maximumIndepSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {PK : Finset V} (h : ∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v ∈ PK, v ∈ I) :
    Nat.card ↥((PK : Set V)ᶜ) < Nat.card V := by
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  obtain ⟨v, hv, _⟩ := h I hI
  exact Finite.card_subtype_lt (not_not.mpr hv)

/-- A finite simple graph `G` is quasiperfect if either its vertex type `V` is empty, or `G`
admits both:
- an independent set `PI` intersecting every maximum clique of `G` and having each vertex contained
  in at least one maximum clique, such that `G.induce (PI : Set V)ᶜ` is quasiperfect; and
- a clique `PK` intersecting every maximum independent set of `G` and having each vertex contained
  in at least one maximum independent set, such that `G.induce (PK : Set V)ᶜ` is quasiperfect. -/
@[nolint defsWithUnderscore]
def IsQuasiperfect {V : Type*} [Finite V] (G : SimpleGraph V) : Prop :=
  let _ := Classical.propDecidable (IsEmpty V)
  if _ : IsEmpty V then True
  else
    (∃ PI : Finset V,
      ∃ _ : G.IsIndepSet (PI : Set V),
      ∃ _ : (∀ C : Finset V, G.IsMaximumClique C → ∃ v ∈ PI, v ∈ C),
      ∃ _ : (∀ v ∈ PI, ∃ C : Finset V, G.IsMaximumClique C ∧ v ∈ C),
      IsQuasiperfect (G.induce (PI : Set V)ᶜ)) ∧
    (∃ PK : Finset V,
      ∃ _ : G.IsClique (PK : Set V),
      ∃ _ : (∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v ∈ PK, v ∈ I),
      ∃ _ : (∀ v ∈ PK, ∃ I : Finset V, G.IsMaximumIndepSet I ∧ v ∈ I),
      IsQuasiperfect (G.induce (PK : Set V)ᶜ))
termination_by Nat.card V
decreasing_by
  · exact card_compl_lt_of_forall_maximumClique ‹_›
  · exact card_compl_lt_of_forall_maximumIndepSet ‹_›

/-- A finite subset `PI` of vertices of a finite simple graph `G` is a prime independent set if
`PI` is an independent set, `PI` intersects every maximum clique of `G`, and each vertex of `PI` is
contained in at least one maximum clique of `G`. -/
@[expose, nolint defsWithUnderscore]
def IsPrimeIndepSet {V : Type*} [Finite V] (G : SimpleGraph V) (PI : Finset V) : Prop :=
  G.IsIndepSet (PI : Set V) ∧
  (∀ C : Finset V, G.IsMaximumClique C → ∃ v ∈ PI, v ∈ C) ∧
  (∀ v ∈ PI, ∃ C : Finset V, G.IsMaximumClique C ∧ v ∈ C)

/-- Definitional expansion of `IsPrimeIndepSet`. -/
lemma isPrimeIndepSet_def {V : Type*} [Finite V] (G : SimpleGraph V) (PI : Finset V) :
    IsPrimeIndepSet G PI =
      (G.IsIndepSet (PI : Set V) ∧
      (∀ C : Finset V, G.IsMaximumClique C → ∃ v ∈ PI, v ∈ C) ∧
      (∀ v ∈ PI, ∃ C : Finset V, G.IsMaximumClique C ∧ v ∈ C)) :=
  rfl

/-- Logical characterization of `IsPrimeIndepSet`. -/
@[simp, grind =]
theorem isPrimeIndepSet_iff {V : Type*} [Finite V] (G : SimpleGraph V) (PI : Finset V) :
    IsPrimeIndepSet G PI ↔
      G.IsIndepSet (PI : Set V) ∧
      (∀ C : Finset V, G.IsMaximumClique C → ∃ v ∈ PI, v ∈ C) ∧
      (∀ v ∈ PI, ∃ C : Finset V, G.IsMaximumClique C ∧ v ∈ C) :=
  Iff.rfl

/-- A finite subset `PK` of vertices of a finite simple graph `G` is a prime clique if `PK` is a
clique, `PK` intersects every maximum independent set of `G`, and each vertex of `PK` is contained
in at least one maximum independent set of `G`. -/
@[expose, nolint defsWithUnderscore]
def IsPrimeClique {V : Type*} [Finite V] (G : SimpleGraph V) (PK : Finset V) : Prop :=
  G.IsClique (PK : Set V) ∧
  (∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v ∈ PK, v ∈ I) ∧
  (∀ v ∈ PK, ∃ I : Finset V, G.IsMaximumIndepSet I ∧ v ∈ I)

/-- Definitional expansion of `IsPrimeClique`. -/
lemma isPrimeClique_def {V : Type*} [Finite V] (G : SimpleGraph V) (PK : Finset V) :
    IsPrimeClique G PK =
      (G.IsClique (PK : Set V) ∧
      (∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v ∈ PK, v ∈ I) ∧
      (∀ v ∈ PK, ∃ I : Finset V, G.IsMaximumIndepSet I ∧ v ∈ I)) :=
  rfl

/-- Logical characterization of `IsPrimeClique`. -/
@[simp, grind =]
theorem isPrimeClique_iff {V : Type*} [Finite V] (G : SimpleGraph V) (PK : Finset V) :
    IsPrimeClique G PK ↔
      G.IsClique (PK : Set V) ∧
      (∀ I : Finset V, G.IsMaximumIndepSet I → ∃ v ∈ PK, v ∈ I) ∧
      (∀ v ∈ PK, ∃ I : Finset V, G.IsMaximumIndepSet I ∧ v ∈ I) :=
  Iff.rfl

/-- Every finite simple graph on an empty vertex type is quasiperfect. -/
@[simp]
theorem isQuasiperfect_of_isEmpty {V : Type*} [Finite V] [IsEmpty V] (G : SimpleGraph V) :
    IsQuasiperfect G := by
  rw [IsQuasiperfect]
  split_ifs

/-- A finite simple graph on a nonempty vertex type is quasiperfect if and only if it admits both
a prime independent set whose complement induces a quasiperfect subgraph and a prime clique whose
complement induces a quasiperfect subgraph. -/
theorem isQuasiperfect_iff_exists_isPrime {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    IsQuasiperfect G ↔
      (∃ PI : Finset V, IsPrimeIndepSet G PI ∧ IsQuasiperfect (G.induce (PI : Set V)ᶜ)) ∧
      (∃ PK : Finset V, IsPrimeClique G PK ∧ IsQuasiperfect (G.induce (PK : Set V)ᶜ)) := by
  rw [IsQuasiperfect]
  split_ifs with hV
  · exact absurd ‹Nonempty V› (not_nonempty_iff.mpr hV)
  · simp only [exists_prop, isPrimeIndepSet_iff, isPrimeClique_iff, and_assoc]

/-- A finite subset of vertices is a prime independent set of `Gᶜ` if and only if it is a prime
clique of `G`. -/
theorem isPrimeIndepSet_compl_iff {V : Type*} [Finite V] (G : SimpleGraph V) (s : Finset V) :
    IsPrimeIndepSet Gᶜ s ↔ IsPrimeClique G s := by
  simp only [isPrimeIndepSet_iff, isPrimeClique_iff, isIndepSet_compl, isMaximumClique_compl]

/-- A finite subset of vertices is a prime clique of `Gᶜ` if and only if it is a prime independent
set of `G`. -/
theorem isPrimeClique_compl_iff {V : Type*} [Finite V] (G : SimpleGraph V) (s : Finset V) :
    IsPrimeClique Gᶜ s ↔ IsPrimeIndepSet G s := by
  simp only [isPrimeClique_iff, isPrimeIndepSet_iff, isClique_compl, isMaximumIndepSet_compl]

private lemma isIndepSet_map_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Finset V) :
    H.IsIndepSet ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
      G.IsIndepSet (s : Set V) := by
  simp only [IsIndepSet, Finset.coe_map, Equiv.coe_toEmbedding]
  constructor
  · intro h a ha b hb hab hadj
    exact h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab) ((e.map_adj_iff).mpr hadj)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab hadj
    exact h ha hb (ne_of_apply_ne e hab) ((e.map_adj_iff).mp hadj)

private lemma isClique_map_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Finset V) :
    H.IsClique ((s.map e.toEquiv.toEmbedding : Finset W) : Set W) ↔
      G.IsClique (s : Set V) := by
  simp only [IsClique, Finset.coe_map, Equiv.coe_toEmbedding]
  constructor
  · intro h a ha b hb hab
    exact (e.map_adj_iff).mp (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (e.injective.ne hab))
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    exact (e.map_adj_iff).mpr (h ha hb (ne_of_apply_ne e hab))

private lemma isMaximumClique_map_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : Finset V) :
    H.IsMaximumClique (s.map e.toEquiv.toEmbedding) ↔ G.IsMaximumClique s := by
  simp only [isMaximumClique_iff, Finset.card_map]
  refine and_congr (isClique_map_iff e s) ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · simpa only [Finset.card_map] using
      h (t.map e.toEquiv.toEmbedding) ((isClique_map_iff e t).mpr ht)
  · simpa only [Finset.card_map] using
      h (t.map e.symm.toEquiv.toEmbedding) ((isClique_map_iff e.symm t).mpr ht)

/-- Graph isomorphisms preserve and reflect prime independent sets. -/
theorem Iso.isPrimeIndepSet_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (PI : Finset V) :
    IsPrimeIndepSet H (PI.map e.toEquiv.toEmbedding) ↔ IsPrimeIndepSet G PI := by
  simp only [Papers.arxiv_2208_14894.isPrimeIndepSet_iff]
  refine and_congr (isIndepSet_map_iff e PI) ⟨fun ⟨h1, h2⟩ ↦ ⟨fun C hC ↦ ?_, fun v hv ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun C' hC' ↦ ?_, fun w hw ↦ ?_⟩⟩
  · obtain ⟨w, hwPI, hwC⟩ :=
      h1 (C.map e.toEquiv.toEmbedding) ((isMaximumClique_map_iff e C).mpr hC)
    rcases Finset.mem_map.mp hwPI with ⟨v, hvPI, rfl⟩
    exact ⟨v, hvPI, (Finset.mem_map' e.toEquiv.toEmbedding).mp hwC⟩
  · obtain ⟨C', hC', hwC'⟩ := h2 (e v) (Finset.mem_map_of_mem e.toEquiv.toEmbedding hv)
    refine ⟨C'.map e.symm.toEquiv.toEmbedding, (isMaximumClique_map_iff e.symm C').mpr hC', ?_⟩
    exact Finset.mem_map.mpr ⟨e v, hwC', e.symm_apply_apply v⟩
  · obtain ⟨v, hvPI, hvC⟩ :=
      h1 (C'.map e.symm.toEquiv.toEmbedding) ((isMaximumClique_map_iff e.symm C').mpr hC')
    refine ⟨e v, Finset.mem_map_of_mem e.toEquiv.toEmbedding hvPI, ?_⟩
    rcases Finset.mem_map.mp hvC with ⟨w, hwC', hweq⟩
    have hvw : w = e v := (Equiv.symm_apply_eq e.toEquiv).mp hweq
    exact hvw ▸ hwC'
  · rcases Finset.mem_map.mp hw with ⟨v, hvPI, rfl⟩
    obtain ⟨C, hC, hvC⟩ := h2 v hvPI
    exact ⟨C.map e.toEquiv.toEmbedding, (isMaximumClique_map_iff e C).mpr hC,
      Finset.mem_map_of_mem e.toEquiv.toEmbedding hvC⟩

private def isoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := e.toEquiv
  map_rel_iff' := by simp [e.injective.eq_iff, e.map_adj_iff]

/-- Graph isomorphisms preserve and reflect prime cliques. -/
theorem Iso.isPrimeClique_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (PK : Finset V) :
    IsPrimeClique H (PK.map e.toEquiv.toEmbedding) ↔ IsPrimeClique G PK := by
  rw [← Papers.arxiv_2208_14894.isPrimeIndepSet_compl_iff,
    ← Papers.arxiv_2208_14894.isPrimeIndepSet_compl_iff]
  exact Iso.isPrimeIndepSet_iff (isoCompl e) PK

private def isoInduceComplMap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (s : Finset V) :
    G.induce (s : Set V)ᶜ ≃g H.induce ((s.map e.toEquiv.toEmbedding : Finset W) : Set W)ᶜ where
  toFun x := ⟨e x.1, fun hx ↦ by
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, hy, hyx⟩
    exact x.2 (e.injective hyx ▸ hy)⟩
  invFun y := ⟨e.symm y.1, fun hy ↦ y.2 (Finset.mem_coe.mpr
    (Finset.mem_map.mpr ⟨e.symm y.1, hy, e.apply_symm_apply y.1⟩))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_adj_iff

private lemma isQuasiperfect_of_iso :
    ∀ n : ℕ, ∀ {V W : Type*} [Finite V] [Finite W]
      {G : SimpleGraph V} {H : SimpleGraph W},
      Nat.card V = n → G ≃g H → IsQuasiperfect G → IsQuasiperfect H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V W _ _ G H hn e hG
    rcases isEmpty_or_nonempty V with hV | hV
    · have : IsEmpty W := e.symm.toEquiv.isEmpty
      exact isQuasiperfect_of_isEmpty H
    · have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
      rw [isQuasiperfect_iff_exists_isPrime] at hG ⊢
      obtain ⟨⟨PI, hPI, hG_PI⟩, ⟨PK, hPK, hG_PK⟩⟩ := hG
      refine ⟨⟨PI.map e.toEquiv.toEmbedding, (Iso.isPrimeIndepSet_iff e PI).mpr hPI, ?_⟩,
        ⟨PK.map e.toEquiv.toEmbedding, (Iso.isPrimeClique_iff e PK).mpr hPK, ?_⟩⟩
      · exact ih (Nat.card ↥((PI : Set V)ᶜ))
          (hn ▸ card_compl_lt_of_forall_maximumClique hPI.2.1)
          rfl (isoInduceComplMap e PI) hG_PI
      · exact ih (Nat.card ↥((PK : Set V)ᶜ))
          (hn ▸ card_compl_lt_of_forall_maximumIndepSet hPK.2.1)
          rfl (isoInduceComplMap e PK) hG_PK

/-- Quasiperfection is invariant under graph isomorphism. -/
theorem Iso.isQuasiperfect_iff {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsQuasiperfect G ↔ IsQuasiperfect H :=
  ⟨isQuasiperfect_of_iso (Nat.card V) rfl e, isQuasiperfect_of_iso (Nat.card W) rfl e.symm⟩

end DefinitionAndSymmetries

section CliqueAndChromaticNumber

/-! ### Clique number, chromatic number, and concrete witnesses -/

private lemma cliqueNum_eq_cliqueNum_induce_add_one {V : Type*} [Finite V]
    {G : SimpleGraph V} {PI : Finset V}
    (hPI : IsPrimeIndepSet G PI) :
    G.cliqueNum = (G.induce (PI : Set V)ᶜ).cliqueNum + 1 := by
  classical
  let H := G.induce (PI : Set V)ᶜ
  apply le_antisymm
  · obtain ⟨C, hC⟩ := G.maximumClique_exists
    obtain ⟨v, hvPI, hvC⟩ := hPI.2.1 C hC
    have hnotmem : ∀ w ∈ C.erase v, w ∈ (PI : Set V)ᶜ := by
      intro w hw hwPI
      rcases Finset.mem_erase.mp hw with ⟨hwne, hwC⟩
      exact hPI.1 hvPI hwPI hwne.symm (hC.isClique hvC hwC hwne.symm)
    let C' : Finset ↥((PI : Set V)ᶜ) := (C.erase v).attach.map
      ⟨fun w ↦ ⟨w.1, hnotmem w.1 w.2⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have hC'cl : H.IsClique (C' : Set ↥((PI : Set V)ᶜ)) := by
      intro x hx y hy hxy
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, _, rfl⟩
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, _, rfl⟩
      exact hC.isClique (Finset.erase_subset v C a.2) (Finset.erase_subset v C b.2)
        (fun h ↦ hxy (Subtype.ext h))
    have hcard : C'.card = G.cliqueNum - 1 := by
      rw [Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem hvC,
        G.maximumClique_card_eq_cliqueNum C hC]
    have hle : C'.card ≤ (G.induce (PI : Set V)ᶜ).cliqueNum := hC'cl.card_le_cliqueNum
    have hpos : 1 ≤ G.cliqueNum := by
      have h1 : ({v} : Finset V).card ≤ G.cliqueNum :=
        (by simp : G.IsClique (({v} : Finset V) : Set V)).card_le_cliqueNum
      simpa using h1
    omega
  · by_contra! hgt
    have hle : G.cliqueNum = H.cliqueNum :=
      le_antisymm (Nat.lt_succ_iff.mp hgt) (G.cliqueNum_induce_le (PI : Set V)ᶜ)
    obtain ⟨C', hC'⟩ := H.exists_isNClique_cliqueNum
    let C₀ : Finset V := C'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hC₀cl : G.IsClique (C₀ : Set V) := by
      have hsub := (isClique_induce_iff (G := G) (s := (PI : Set V)ᶜ) (t := C')).mp hC'.isClique
      simpa [C₀] using hsub
    have hC₀max : G.IsMaximumClique C₀ := by
      refine ⟨hC₀cl, fun t ht ↦ ?_⟩
      rw [Finset.card_map, hC'.card_eq, ← hle]
      exact ht.card_le_cliqueNum
    obtain ⟨v, hvPI, hvC₀⟩ := hPI.2.1 C₀ hC₀max
    rcases Finset.mem_map.mp hvC₀ with ⟨u, _, rfl⟩
    exact u.2 hvPI

private lemma colorable_cliqueNum_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → IsQuasiperfect G → G.Colorable G.cliqueNum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hn hG
    classical
    rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.cliqueNum_of_isEmpty]
      exact Colorable.of_isEmpty 0
    · rw [isQuasiperfect_iff_exists_isPrime] at hG
      obtain ⟨⟨PI, hPI, hG_PI⟩, _⟩ := hG
      have hcard : Nat.card ↥((PI : Set V)ᶜ) < n :=
        hn ▸ card_compl_lt_of_forall_maximumClique hPI.2.1
      obtain ⟨c'⟩ := ih (Nat.card ↥((PI : Set V)ᶜ)) hcard rfl hG_PI
      let k := (G.induce (PI : Set V)ᶜ).cliqueNum
      have hω : G.cliqueNum = k + 1 := cliqueNum_eq_cliqueNum_induce_add_one hPI
      rw [hω]
      refine ⟨Coloring.mk
        (fun x ↦ if hx : x ∈ PI then ⟨k, Nat.lt_succ_self k⟩ else (c' ⟨x, hx⟩).castSucc)
        fun {x y} hxy ↦ ?_⟩
      by_cases hx : x ∈ PI <;> by_cases hy : y ∈ PI
      · exact (hxy.ne (by_contra fun hne ↦ hPI.1 hx hy hne hxy)).elim
      · simp only [hx, ↓reduceDIte, hy]
        intro heq
        exact Nat.ne_of_gt (c' ⟨y, hy⟩).isLt (congrArg Fin.val heq)
      · simp only [hx, ↓reduceDIte, hy]
        intro heq
        exact Nat.ne_of_lt (c' ⟨x, hx⟩).isLt (congrArg Fin.val heq)
      · simp only [hx, hy, ↓reduceDIte]
        exact (Fin.castSucc_injective k).ne (c'.valid hxy)

/-- Every finite quasiperfect graph `G` is `G.cliqueNum`-colorable. -/
theorem colorable_cliqueNum_of_isQuasiperfect {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsQuasiperfect G) : G.Colorable G.cliqueNum :=
  colorable_cliqueNum_aux (Nat.card V) rfl hG

/-- The chromatic number of any finite quasiperfect graph equals its clique number. -/
theorem chromaticNumber_eq_cliqueNum_of_isQuasiperfect {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsQuasiperfect G) :
    G.chromaticNumber = G.cliqueNum :=
  le_antisymm (colorable_cliqueNum_of_isQuasiperfect hG).chromaticNumber_le
    G.cliqueNum_le_chromaticNumber

/-- The natural-number chromatic number of any finite quasiperfect graph equals its clique
number. -/
theorem toNat_chromaticNumber_eq_cliqueNum_of_isQuasiperfect {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsQuasiperfect G) :
    G.chromaticNumber.toNat = G.cliqueNum := by
  rw [chromaticNumber_eq_cliqueNum_of_isQuasiperfect hG, ENat.toNat_natCast]

/-- Any simple graph on `Empty` (the empty graph `K₀`) is quasiperfect. -/
theorem isQuasiperfect_empty {G : SimpleGraph Empty} : IsQuasiperfect G :=
  isQuasiperfect_of_isEmpty G

private lemma isQuasiperfect_bot_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V], Nat.card V = n → IsQuasiperfect (⊥ : SimpleGraph V) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ hn
    classical
    rcases isEmpty_or_nonempty V with hV | hV
    · exact isQuasiperfect_of_isEmpty ⊥
    · have := Fintype.ofFinite V
      rw [isQuasiperfect_iff_exists_isPrime]
      have hmaxK : ∀ C : Finset V, (⊥ : SimpleGraph V).IsMaximumClique C ↔ C.card = 1 := by
        intro C
        rw [isMaximumClique_iff]
        refine ⟨fun ⟨hC1, hCmax⟩ ↦
            le_antisymm (Finset.card_le_one.mpr (isClique_bot_iff.mp hC1)) ?_,
          fun hC1 ↦ ⟨isClique_bot_iff.mpr (Finset.card_le_one.mp hC1.le),
            fun t ht ↦ hC1 ▸ Finset.card_le_one.mpr (isClique_bot_iff.mp ht)⟩⟩
        obtain ⟨v₀⟩ := hV
        simpa using hCmax {v₀} (by simp)
      have hmaxI : ∀ I : Finset V, (⊥ : SimpleGraph V).IsMaximumIndepSet I ↔ I = Finset.univ := by
        intro I
        rw [isMaximumIndepSet_iff]
        have hind : ∀ s : Finset V, (⊥ : SimpleGraph V).IsIndepSet (s : Set V) := by
          intro s a _ b _ _; simp
        simp only [hind, true_and, true_implies]
        refine ⟨fun h ↦ Finset.eq_univ_of_card I (le_antisymm (Finset.card_le_univ I) (h _)),
          fun h t ↦ h ▸ Finset.card_le_univ t⟩
      refine ⟨⟨Finset.univ, ?_, ?_⟩, ⟨{Classical.arbitrary V}, ?_, ?_⟩⟩
      · refine ⟨fun _ _ _ _ ↦ by simp, fun C hC ↦ ?_, fun v _ ↦ ?_⟩
        · obtain ⟨v, hv⟩ := Finset.card_pos.mp (((hmaxK C).mp hC) ▸ Nat.zero_lt_one)
          exact ⟨v, Finset.mem_univ v, hv⟩
        · exact ⟨{v}, (hmaxK {v}).mpr rfl, Finset.mem_singleton_self v⟩
      · have hempty : IsEmpty ↥((Finset.univ : Finset V)ᶜ : Set V) :=
          ⟨fun ⟨v, hv⟩ ↦ hv (Finset.mem_univ v)⟩
        exact isQuasiperfect_of_isEmpty _
      · refine ⟨by simp, fun I hI ↦ ?_, fun v hv ↦ ?_⟩
        · exact ⟨Classical.arbitrary V, Finset.mem_singleton_self _,
            (hmaxI I).mp hI ▸ Finset.mem_univ _⟩
        · rw [Finset.mem_singleton.mp hv]
          exact ⟨Finset.univ, (hmaxI Finset.univ).mpr rfl, Finset.mem_univ _⟩
      · have hlt : Nat.card ↥(({Classical.arbitrary V} : Finset V) : Set V)ᶜ < n :=
          hn ▸ Finite.card_subtype_lt (not_not.mpr (Finset.mem_singleton_self _))
        change IsQuasiperfect ((⊥ : SimpleGraph V).induce _)
        rw [induce_bot]
        exact ih _ hlt rfl

/-- The edgeless graph `⊥` on any finite vertex type is quasiperfect. -/
@[simp]
theorem isQuasiperfect_bot {V : Type*} [Finite V] : IsQuasiperfect (⊥ : SimpleGraph V) :=
  isQuasiperfect_bot_aux (Nat.card V) rfl

private lemma isQuasiperfect_top_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V], Nat.card V = n → IsQuasiperfect (⊤ : SimpleGraph V) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ hn
    classical
    rcases isEmpty_or_nonempty V with hV | hV
    · exact isQuasiperfect_of_isEmpty ⊤
    · have := Fintype.ofFinite V
      rw [isQuasiperfect_iff_exists_isPrime]
      have hmaxK : ∀ C : Finset V, (⊤ : SimpleGraph V).IsMaximumClique C ↔ C = Finset.univ := by
        intro C
        simp only [isMaximumClique_iff, IsClique.top, true_and, true_implies]
        refine ⟨fun h ↦ Finset.eq_univ_of_card C (le_antisymm (Finset.card_le_univ C) (h _)),
          fun h t ↦ h ▸ Finset.card_le_univ t⟩
      have hindep : ∀ I : Finset V, (⊤ : SimpleGraph V).IsIndepSet (I : Set V) ↔ I.card ≤ 1 := by
        intro I
        rw [← isClique_compl, compl_top, isClique_bot_iff]
        exact Finset.card_le_one.symm
      have hmaxI : ∀ I : Finset V, (⊤ : SimpleGraph V).IsMaximumIndepSet I ↔ I.card = 1 := by
        intro I
        simp only [isMaximumIndepSet_iff, hindep]
        refine ⟨fun ⟨hI1, hImax⟩ ↦ le_antisymm hI1 ?_, fun hI1 ↦ ⟨hI1.le, fun t ht ↦ hI1 ▸ ht⟩⟩
        obtain ⟨v₀⟩ := hV
        simpa using hImax {v₀} (Finset.card_singleton v₀).le
      refine ⟨⟨{Classical.arbitrary V}, ?_, ?_⟩, ⟨Finset.univ, ?_, ?_⟩⟩
      · refine ⟨by simp [IsIndepSet], fun C hC ↦ ?_, fun v hv ↦ ?_⟩
        · exact ⟨Classical.arbitrary V, Finset.mem_singleton_self _,
            (hmaxK C).mp hC ▸ Finset.mem_univ _⟩
        · rw [Finset.mem_singleton.mp hv]
          exact ⟨Finset.univ, (hmaxK Finset.univ).mpr rfl, Finset.mem_univ _⟩
      · have hlt : Nat.card ↥(({Classical.arbitrary V} : Finset V) : Set V)ᶜ < n :=
          hn ▸ Finite.card_subtype_lt (not_not.mpr (Finset.mem_singleton_self _))
        rw [induce_top]
        exact ih _ hlt rfl
      · refine ⟨IsClique.top _, fun I hI ↦ ?_, fun v _ ↦ ?_⟩
        · obtain ⟨v, hv⟩ := Finset.card_pos.mp (((hmaxI I).mp hI) ▸ Nat.zero_lt_one)
          exact ⟨v, Finset.mem_univ v, hv⟩
        · exact ⟨{v}, (hmaxI {v}).mpr rfl, Finset.mem_singleton_self v⟩
      · have hempty : IsEmpty ↥((Finset.univ : Finset V)ᶜ : Set V) :=
          ⟨fun ⟨v, hv⟩ ↦ hv (Finset.mem_univ v)⟩
        exact isQuasiperfect_of_isEmpty _

/-- The complete graph `⊤` on any finite vertex type is quasiperfect. -/
@[simp]
theorem isQuasiperfect_top {V : Type*} [Finite V] : IsQuasiperfect (⊤ : SimpleGraph V) :=
  isQuasiperfect_top_aux (Nat.card V) rfl

private lemma cycleGraph_four_isMaximumClique (C : Finset (Fin 4)) :
    (cycleGraph 4).IsMaximumClique C ↔ C = {0, 1} ∨ C = {1, 2} ∨ C = {2, 3} ∨ C = {3, 0} := by
  rw [isMaximumClique_iff]
  have h : ∀ S : Finset (Fin 4),
      ((cycleGraph 4).IsClique (S : Set (Fin 4)) ∧
        ∀ t : Finset (Fin 4), (cycleGraph 4).IsClique (t : Set (Fin 4)) → t.card ≤ S.card) ↔
        S = {0, 1} ∨ S = {1, 2} ∨ S = {2, 3} ∨ S = {3, 0} := by
    decide
  exact h C

private lemma cycleGraph_four_isMaximumIndepSet (I : Finset (Fin 4)) :
    (cycleGraph 4).IsMaximumIndepSet I ↔ I = {0, 2} ∨ I = {1, 3} := by
  rw [isMaximumIndepSet_iff]
  have h : ∀ S : Finset (Fin 4),
      ((cycleGraph 4).IsIndepSet (S : Set (Fin 4)) ∧
        ∀ t : Finset (Fin 4), (cycleGraph 4).IsIndepSet (t : Set (Fin 4)) → t.card ≤ S.card) ↔
        S = {0, 2} ∨ S = {1, 3} := by
    decide
  exact h I

/-- The `4`-cycle `cycleGraph 4` is quasiperfect, providing a non-complete, non-edgeless witness
with non-trivial prime independent set `{0, 2}` and prime clique `{0, 1}`. -/
theorem isQuasiperfect_cycleGraph_four : IsQuasiperfect (cycleGraph 4) := by
  rw [isQuasiperfect_iff_exists_isPrime]
  refine ⟨⟨{0, 2}, ?_, ?_⟩, ⟨{0, 1}, ?_, ?_⟩⟩
  · refine ⟨by decide, fun C hC ↦ ?_, fun v hv ↦ ?_⟩
    · rcases (cycleGraph_four_isMaximumClique C).mp hC with rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    · fin_cases v
      · exact ⟨{0, 1}, (cycleGraph_four_isMaximumClique {0, 1}).mpr (.inl rfl), by decide⟩
      · exact absurd hv (by decide)
      · exact ⟨{1, 2}, (cycleGraph_four_isMaximumClique {1, 2}).mpr (.inr (.inl rfl)), by decide⟩
      · exact absurd hv (by decide)
  · have hbot : (cycleGraph 4).induce (({0, 2} : Finset (Fin 4)) : Set (Fin 4))ᶜ = ⊥ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [induce_adj, bot_adj, iff_false]
      revert hx hy
      fin_cases x <;> fin_cases y <;> decide
    rw [hbot]
    exact isQuasiperfect_bot
  · refine ⟨by decide, fun I hI ↦ ?_, fun v hv ↦ ?_⟩
    · rcases (cycleGraph_four_isMaximumIndepSet I).mp hI with rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    · fin_cases v
      · exact ⟨{0, 2}, (cycleGraph_four_isMaximumIndepSet {0, 2}).mpr (.inl rfl), by decide⟩
      · exact ⟨{1, 3}, (cycleGraph_four_isMaximumIndepSet {1, 3}).mpr (.inr rfl), by decide⟩
      · exact absurd hv (by decide)
      · exact absurd hv (by decide)
  · have htop : (cycleGraph 4).induce (({0, 1} : Finset (Fin 4)) : Set (Fin 4))ᶜ = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
      revert hx hy
      fin_cases x <;> fin_cases y <;> decide
    rw [htop]
    exact isQuasiperfect_top

/-- The `5`-cycle `cycleGraph 5` is not quasiperfect, because its clique number is `2` while its
chromatic number is `3`. -/
theorem not_isQuasiperfect_cycleGraph_five : ¬ IsQuasiperfect (cycleGraph 5) := by
  intro h
  have heq := chromaticNumber_eq_cliqueNum_of_isQuasiperfect h
  rw [chromaticNumber_cycleGraph_five, cliqueNum_cycleGraph_five] at heq
  exact absurd (congrArg ENat.toNat heq) (by decide)

end CliqueAndChromaticNumber

section ComplementClosure

/-! ### Complement closure of quasiperfect graphs -/

private lemma compl_induce_eq {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext u v
  simp [Subtype.coe_ne_coe]

private lemma isQuasiperfect_compl_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Finite V] {G : SimpleGraph V},
      Nat.card V = n → IsQuasiperfect G → IsQuasiperfect Gᶜ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ G hn hG
    rcases isEmpty_or_nonempty V with hV | hV
    · exact isQuasiperfect_of_isEmpty Gᶜ
    · rw [isQuasiperfect_iff_exists_isPrime] at hG ⊢
      obtain ⟨⟨PI, hPI, hG_PI⟩, ⟨PK, hPK, hG_PK⟩⟩ := hG
      refine ⟨⟨PK, (isPrimeIndepSet_compl_iff G PK).mpr hPK, ?_⟩,
        ⟨PI, (isPrimeClique_compl_iff G PI).mpr hPI, ?_⟩⟩
      · rw [← compl_induce_eq]
        exact ih (Nat.card ↥((PK : Set V)ᶜ))
          (hn ▸ card_compl_lt_of_forall_maximumIndepSet hPK.2.1) rfl hG_PK
      · rw [← compl_induce_eq]
        exact ih (Nat.card ↥((PI : Set V)ᶜ))
          (hn ▸ card_compl_lt_of_forall_maximumClique hPI.2.1) rfl hG_PI

/-- The complement of a finite quasiperfect graph is quasiperfect. -/
theorem isQuasiperfect_compl {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : IsQuasiperfect G) : IsQuasiperfect Gᶜ :=
  isQuasiperfect_compl_aux (Nat.card V) rfl hG

/-- A finite simple graph has a quasiperfect complement if and only if it is quasiperfect. -/
@[simp]
theorem isQuasiperfect_compl_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    IsQuasiperfect Gᶜ ↔ IsQuasiperfect G :=
  ⟨fun h ↦ compl_compl G ▸ isQuasiperfect_compl h, isQuasiperfect_compl⟩

/-- For any finite quasiperfect graph `G`, the chromatic number of `Gᶜ` equals the independence
number of `G`. -/
theorem chromaticNumber_compl_eq_indepNum_of_isQuasiperfect {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : IsQuasiperfect G) :
    Gᶜ.chromaticNumber = G.indepNum := by
  rw [chromaticNumber_eq_cliqueNum_of_isQuasiperfect (isQuasiperfect_compl hG), cliqueNum_compl]

end ComplementClosure

end Papers.arxiv_2208_14894
