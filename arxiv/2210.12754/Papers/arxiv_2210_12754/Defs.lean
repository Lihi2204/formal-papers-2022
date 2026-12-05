module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Michael Krivelevich, Wojciech
   Samotij, "Largest subgraph from a hereditary property in a random graph", arXiv:2210.12754v1,
   https://arxiv.org/abs/2210.12754v1 (published version: Discrete Mathematics 346 (2023),
   113480, DOI: https://doi.org/10.1016/j.disc.2023.113480). Original paper copyright (c) 2022
   the author(s) (arXiv preprint; published version (c) 2023), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.SimpleGraph.ColorableSubgraph
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Ramsey
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Hereditary Graph Properties, Extremal Subgraph Counts, and Random Lower Bound

This module formalizes the foundational definitions and asymptotic lower bound of Alon,
Krivelevich, and Samotij, *"Largest subgraph from a hereditary property in a random graph"*
(`arXiv:2210.12754v1`, `exher8.tex` lines 95–162):

1. **Hereditary and non-trivial hereditary graph properties**: `IsHereditaryGraphFamily`,
   `MemGraphFamily`, and `IsNontrivialHereditary`, with isomorphism invariance, induced-subgraph
   closure, edgeless membership, and nonemptiness of excluded finite graphs.
2. **Extremal subgraph edge count and minimum missing chromatic number**: `extremalEdges`
   ($\mathrm{ex}(G, \mathcal{P})$) with attainment and isomorphism invariance, and
   `minMissingChromatic` ($k(\mathcal{P}) \ge 2$) with chromatic attainment and
   $(k - 1)$-colorable membership.
3. **Colorable-subgraph and random-graph lower bounds**: deterministic bound
   `extremalEdges_ge_of_isNontrivialHereditary` and high-probability lower bound
   `tendsto_binomialRandom_extremalEdges_ge` when $p(n) n^2 \to \infty$ via Chebyshev's inequality
   on $|E(G(n, p))|$.
4. **Principal induced-free properties**: `inducedFreeFamily` ($\mathcal{F}_L$) and extremal
   monotonicity `extremalEdges_le_inducedFreeFamily`.

## Main declarations

- `Papers.arxiv_2210_12754.IsHereditaryGraphFamily`,
  `Papers.arxiv_2210_12754.MemGraphFamily`,
  `Papers.arxiv_2210_12754.IsNontrivialHereditary`.
- `Papers.arxiv_2210_12754.extremalEdges`,
  `Papers.arxiv_2210_12754.exists_subgraph_extremalEdges`,
  `Papers.arxiv_2210_12754.Iso.extremalEdges_eq`.
- `Papers.arxiv_2210_12754.minMissingChromatic`,
  `Papers.arxiv_2210_12754.two_le_minMissingChromatic`,
  `Papers.arxiv_2210_12754.exists_notMem_chromaticNumber_eq_minMissingChromatic`,
  `Papers.arxiv_2210_12754.memGraphFamily_of_colorable`.
- `Papers.arxiv_2210_12754.extremalEdges_ge_of_isNontrivialHereditary`,
  `Papers.arxiv_2210_12754.tendsto_binomialRandom_extremalEdges_ge`.
- `Papers.arxiv_2210_12754.inducedFreeFamily`,
  `Papers.arxiv_2210_12754.isNontrivialHereditary_inducedFreeFamily`,
  `Papers.arxiv_2210_12754.extremalEdges_le_inducedFreeFamily`.

## Source correspondence

Corresponds to `exher8.tex` (`arXiv:2210.12754v1`):
- `exher8.tex` lines 95–98: `IsHereditaryGraphFamily`, `MemGraphFamily`, `IsNontrivialHereditary`,
  `extremalEdges`, `exists_subgraph_extremalEdges`.
- `exher8.tex` lines 107–109: `minMissingChromatic`, `two_le_minMissingChromatic`,
  `exists_notMem_chromaticNumber_eq_minMissingChromatic`, `memGraphFamily_of_colorable`.
- `exher8.tex` lines 148–157 (Equation (1)): `extremalEdges_ge_of_isNontrivialHereditary`,
  `tendsto_binomialRandom_extremalEdges_ge`.
- `exher8.tex` lines 160–162: `inducedFreeFamily`, `isHereditaryGraphFamily_inducedFreeFamily`,
  `isNontrivialHereditary_inducedFreeFamily`, `extremalEdges_le_inducedFreeFamily`.
-/

public section

namespace Papers.arxiv_2210_12754

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal Finset ProbabilityTheory SimpleGraph

/-! ### 1. Hereditary and Non-Trivial Hereditary Graph Families -/

private def isoComapSymm {U W : Type*} (H : SimpleGraph U) (e : U ≃ W) :
    H ≃g H.comap e.symm where
  toEquiv := e
  map_rel_iff' := by simp

private lemma edgeSet_ncard_eq_of_iso {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  have himg : Sym2.map e '' G₁.edgeSet = G₂.edgeSet := by
    ext x
    induction x using Sym2.ind with | _ u v =>
    refine ⟨?_, fun huv ↦ ⟨s(e.symm u, e.symm v), e.symm.map_rel_iff.mpr huv, by simp⟩⟩
    rintro ⟨d, hd, hmap⟩
    induction d using Sym2.ind with | _ a b =>
    have heq : s(e a, e b) = s(u, v) := hmap
    exact heq ▸ e.map_rel_iff.mpr hd
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

/-- A family `P` of finite simple graphs on `Fin n` is **hereditary** if it is closed under
induced subgraph containment (`H ⊴ G`). -/
def IsHereditaryGraphFamily (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ ⦃m n : ℕ⦄ {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
    H ⊴ G → ⟨n, G⟩ ∈ P → ⟨m, H⟩ ∈ P

/-- Definitional unfolding of `IsHereditaryGraphFamily`. -/
theorem isHereditaryGraphFamily_def (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    IsHereditaryGraphFamily P =
      ∀ ⦃m n : ℕ⦄ {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
        H ⊴ G → ⟨n, G⟩ ∈ P → ⟨m, H⟩ ∈ P := by rfl

@[simp, grind =]
theorem isHereditaryGraphFamily_iff {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    IsHereditaryGraphFamily P ↔
      ∀ ⦃m n : ℕ⦄ {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
        H ⊴ G → ⟨n, G⟩ ∈ P → ⟨m, H⟩ ∈ P := by rfl

/-- Hereditary graph families on `Fin` vertex types are invariant under graph isomorphism. -/
theorem IsHereditaryGraphFamily.iso_mem_iff {P : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hP : IsHereditaryGraphFamily P) {m n : ℕ} {H : SimpleGraph (Fin m)}
    {G : SimpleGraph (Fin n)} (e : H ≃g G) :
    ⟨m, H⟩ ∈ P ↔ ⟨n, G⟩ ∈ P :=
  ⟨fun hH ↦ hP e.symm.isIndContained hH, fun hG ↦ hP e.isIndContained hG⟩

/-- A simple graph `G` on an arbitrary vertex type `V` belongs to a graph family `P` if `G` is
isomorphic to some member of `P`. -/
def MemGraphFamily {V : Type*} (G : SimpleGraph V)
    (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∃ p ∈ P, Nonempty (G ≃g p.2)

/-- Definitional unfolding of `MemGraphFamily`. -/
theorem memGraphFamily_def {V : Type*} (G : SimpleGraph V)
    (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    MemGraphFamily G P = ∃ p ∈ P, Nonempty (G ≃g p.2) := by rfl

@[simp, grind =]
theorem memGraphFamily_iff {V : Type*} {G : SimpleGraph V}
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    MemGraphFamily G P ↔
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)), ⟨n, H⟩ ∈ P ∧ Nonempty (G ≃g H) :=
  Sigma.exists

/-- For a hereditary family `P` and a graph `G` on `Fin n`, `MemGraphFamily G P` is equivalent to
direct membership `⟨n, G⟩ ∈ P`. -/
theorem IsHereditaryGraphFamily.memGraphFamily_fin_iff
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsHereditaryGraphFamily P)
    {n : ℕ} {G : SimpleGraph (Fin n)} :
    MemGraphFamily G P ↔ ⟨n, G⟩ ∈ P :=
  ⟨fun ⟨⟨_, _⟩, hm, ⟨e⟩⟩ ↦ (hP.iso_mem_iff e).mpr hm, fun hG ↦ ⟨⟨n, G⟩, hG, ⟨Iso.refl⟩⟩⟩

/-- Graph family membership is preserved along graph isomorphisms. -/
theorem MemGraphFamily.of_iso {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (e : G₁ ≃g G₂) (h : MemGraphFamily G₂ P) :
    MemGraphFamily G₁ P :=
  let ⟨p, hp, ⟨e'⟩⟩ := h; ⟨p, hp, ⟨e'.comp e⟩⟩

/-- If `P` is hereditary, `H` on a finite vertex type `U` is an induced subgraph of `G` (`H ⊴ G`),
and `G` belongs to `P`, then `H` belongs to `P`. -/
theorem IsHereditaryGraphFamily.memGraphFamily_of_isIndContained {U V : Type*} [Finite U]
    {H : SimpleGraph U} {G : SimpleGraph V} {P : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hP : IsHereditaryGraphFamily P) (hHG : H ⊴ G) (hG : MemGraphFamily G P) :
    MemGraphFamily H P := by
  obtain ⟨m, ⟨eU⟩⟩ := Finite.exists_equiv_fin U
  obtain ⟨⟨n, G'⟩, hG'P, ⟨eG⟩⟩ := hG
  let eH : H ≃g H.comap eU.symm := isoComapSymm H eU
  exact ⟨⟨m, H.comap eU.symm⟩,
    hP (eH.symm.isIndContained.trans (hHG.trans eG.isIndContained)) hG'P, ⟨eH⟩⟩

/-- Every induced subgraph `G.induce s` of a finite graph `G` in a hereditary family `P` also
belongs to `P`. -/
theorem IsHereditaryGraphFamily.memGraphFamily_induce {V : Type*} [Finite V]
    {G : SimpleGraph V} {P : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hP : IsHereditaryGraphFamily P) (s : Set V) (hG : MemGraphFamily G P) :
    MemGraphFamily (G.induce s) P :=
  hP.memGraphFamily_of_isIndContained (Embedding.induce s).isIndContained hG

/-- A graph family `P` is **non-trivial hereditary** if it is hereditary, contains every edgeless
graph `⟨n, ⊥⟩`, and excludes at least one finite graph. -/
def IsNontrivialHereditary (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  IsHereditaryGraphFamily P ∧ (∀ n : ℕ, ⟨n, ⊥⟩ ∈ P) ∧
    ∃ n : ℕ, ∃ L : SimpleGraph (Fin n), ⟨n, L⟩ ∉ P

/-- Definitional unfolding of `IsNontrivialHereditary`. -/
theorem isNontrivialHereditary_def (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    IsNontrivialHereditary P =
      (IsHereditaryGraphFamily P ∧ (∀ n : ℕ, ⟨n, ⊥⟩ ∈ P) ∧
        ∃ n : ℕ, ∃ L : SimpleGraph (Fin n), ⟨n, L⟩ ∉ P) := by rfl

@[simp, grind =]
theorem isNontrivialHereditary_iff {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    IsNontrivialHereditary P ↔
      (∀ ⦃m n : ℕ⦄ {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)},
        H ⊴ G → ⟨n, G⟩ ∈ P → ⟨m, H⟩ ∈ P) ∧
      (∀ n : ℕ, ⟨n, ⊥⟩ ∈ P) ∧
      ∃ n : ℕ, ∃ L : SimpleGraph (Fin n), ⟨n, L⟩ ∉ P := by rfl

/-- Every non-trivial hereditary graph family is hereditary. -/
theorem IsNontrivialHereditary.isHereditaryGraphFamily
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P) :
    IsHereditaryGraphFamily P :=
  hP.1

/-- Every edgeless graph on a finite vertex type belongs to any non-trivial hereditary family. -/
theorem IsNontrivialHereditary.memGraphFamily_bot {V : Type*} [Finite V]
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P) :
    MemGraphFamily (⊥ : SimpleGraph V) P := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  exact ⟨⟨n, ⊥⟩, hP.2.1 n, ⟨{ toEquiv := e, map_rel_iff' := by simp }⟩⟩

/-- Any finite graph excluded from a non-trivial hereditary family has at least one edge. -/
theorem IsNontrivialHereditary.edgeSet_nonempty_of_not_memGraphFamily {W : Type*} [Finite W]
    {L : SimpleGraph W} {P : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hP : IsNontrivialHereditary P) (hL : ¬ MemGraphFamily L P) :
    L.edgeSet.Nonempty := by
  rw [edgeSet_nonempty]; rintro rfl; exact hL hP.memGraphFamily_bot

/-! ### 2. Extremal Subgraph Edge Count $\mathrm{ex}(G, \mathcal{P})$ -/

/-- The **extremal subgraph edge count** $\mathrm{ex}(G, \mathcal{P})$: the maximum number of
edges among spanning subgraphs `G' ≤ G` belonging to `P`. -/
noncomputable def extremalEdges {V : Type*} (G : SimpleGraph V)
    (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) : ℕ :=
  sSup ((fun G' : SimpleGraph V ↦ G'.edgeSet.ncard) ''
    {G' : SimpleGraph V | G' ≤ G ∧ MemGraphFamily G' P})

/-- Definitional unfolding of `extremalEdges`. -/
theorem extremalEdges_def {V : Type*} (G : SimpleGraph V)
    (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    extremalEdges G P =
      sSup ((fun G' : SimpleGraph V ↦ G'.edgeSet.ncard) ''
        {G' : SimpleGraph V | G' ≤ G ∧ MemGraphFamily G' P}) := by rfl

private lemma bddAbove_extremalEdges_image {V : Type*} [Finite V] (G : SimpleGraph V)
    (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    BddAbove ((fun G' : SimpleGraph V ↦ G'.edgeSet.ncard) ''
      {G' : SimpleGraph V | G' ≤ G ∧ MemGraphFamily G' P}) :=
  ⟨G.edgeSet.ncard, fun _ ⟨_, ⟨hle, _⟩, h⟩ ↦
    h ▸ Set.ncard_le_ncard (edgeSet_mono hle) (Set.toFinite G.edgeSet)⟩

private lemma nonempty_extremalEdges_image {V : Type*} [Finite V] (G : SimpleGraph V)
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P) :
    ((fun G' : SimpleGraph V ↦ G'.edgeSet.ncard) ''
      {G' : SimpleGraph V | G' ≤ G ∧ MemGraphFamily G' P}).Nonempty :=
  ⟨_, ⟨⊥, ⟨bot_le, hP.memGraphFamily_bot⟩, rfl⟩⟩

/-- Every subgraph `G' ≤ G` on a finite vertex set belonging to `P` has at most
`extremalEdges G P` edges. -/
theorem le_extremalEdges_of_le {V : Type*} [Finite V] {G G' : SimpleGraph V}
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hle : G' ≤ G) (hmem : MemGraphFamily G' P) :
    G'.edgeSet.ncard ≤ extremalEdges G P :=
  le_csSup (bddAbove_extremalEdges_image G P) ⟨G', ⟨hle, hmem⟩, rfl⟩

/-- To bound `extremalEdges G P` from above for a non-trivial hereditary family `P`, it suffices
to bound `G'.edgeSet.ncard` for every subgraph `G' ≤ G` belonging to `P`. -/
theorem extremalEdges_le_of_forall {V : Type*} [Finite V] {G : SimpleGraph V}
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P) {m : ℕ}
    (h : ∀ G' ≤ G, MemGraphFamily G' P → G'.edgeSet.ncard ≤ m) :
    extremalEdges G P ≤ m :=
  csSup_le (nonempty_extremalEdges_image G hP) fun _ ⟨G', ⟨hle, hmem⟩, hcard⟩ ↦
    hcard ▸ h G' hle hmem

/-- On a finite vertex type, `extremalEdges G P` never exceeds `G.edgeSet.ncard`. -/
theorem extremalEdges_le_edgeSet_ncard {V : Type*} [Finite V] (G : SimpleGraph V)
    (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    extremalEdges G P ≤ G.edgeSet.ncard := by
  let S := (fun G' : SimpleGraph V ↦ G'.edgeSet.ncard) ''
    {G' : SimpleGraph V | G' ≤ G ∧ MemGraphFamily G' P}
  change sSup S ≤ G.edgeSet.ncard
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · exact csSup_le hS fun _ ⟨_, ⟨hle, _⟩, h⟩ ↦
      h ▸ Set.ncard_le_ncard (edgeSet_mono hle) (Set.toFinite G.edgeSet)

/-- On any finite graph `G` and non-trivial hereditary family `P`, the maximum `extremalEdges G P`
is attained by some spanning subgraph `G' ≤ G` belonging to `P`. -/
theorem exists_subgraph_extremalEdges {V : Type*} [Finite V] (G : SimpleGraph V)
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P) :
    ∃ G' ≤ G, MemGraphFamily G' P ∧ G'.edgeSet.ncard = extremalEdges G P := by
  obtain ⟨G', ⟨hle, hmem⟩, hcard⟩ :=
    Nat.sSup_mem (nonempty_extremalEdges_image G hP) (bddAbove_extremalEdges_image G P)
  exact ⟨G', hle, hmem, hcard⟩

private lemma extremalEdges_image_subset_of_iso {U V : Type*} {G₁ : SimpleGraph U}
    {G₂ : SimpleGraph V} {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (e : G₁ ≃g G₂) :
    ((fun G' : SimpleGraph U ↦ G'.edgeSet.ncard) ''
        {G' : SimpleGraph U | G' ≤ G₁ ∧ MemGraphFamily G' P}) ⊆
      (fun G' : SimpleGraph V ↦ G'.edgeSet.ncard) ''
        {G' : SimpleGraph V | G' ≤ G₂ ∧ MemGraphFamily G' P} := by
  rintro _ ⟨G', ⟨hle, hmem⟩, rfl⟩
  let e' : G' ≃g G'.comap e.toEquiv.symm := isoComapSymm G' e.toEquiv
  refine ⟨G'.comap e.toEquiv.symm, ⟨fun x y hxy ↦ ?_, hmem.of_iso e'.symm⟩,
    (edgeSet_ncard_eq_of_iso e').symm⟩
  exact e.symm.map_rel_iff.mp (hle (comap_adj.mp hxy))

/-- Isomorphic graphs have equal extremal subgraph edge counts `extremalEdges`. -/
theorem Iso.extremalEdges_eq {U V : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph V}
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (e : G₁ ≃g G₂) :
    extremalEdges G₁ P = extremalEdges G₂ P := by
  rw [extremalEdges_def, extremalEdges_def]
  exact congrArg sSup (Set.Subset.antisymm (extremalEdges_image_subset_of_iso e)
    (extremalEdges_image_subset_of_iso e.symm))

/-! ### 3. Minimum Missing Chromatic Number $k(\mathcal{P})$ -/

/-- The **minimum missing chromatic number** $k(\mathcal{P})$: the smallest chromatic number among
finite graphs excluded from `P`. -/
noncomputable def minMissingChromatic (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) : ℕ :=
  sInf ((fun p : Σ n : ℕ, SimpleGraph (Fin n) ↦ p.2.chromaticNumber.toNat) '' Pᶜ)

/-- Definitional unfolding of `minMissingChromatic`. -/
theorem minMissingChromatic_def (P : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    minMissingChromatic P =
      sInf ((fun p : Σ n : ℕ, SimpleGraph (Fin n) ↦ p.2.chromaticNumber.toNat) '' Pᶜ) := by rfl

private lemma chromaticNumber_ne_top_of_finite {W : Type*} [Finite W] (L : SimpleGraph W) :
    L.chromaticNumber ≠ ⊤ := by
  cases nonempty_fintype W
  exact chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card W, L.colorable_of_fintype⟩

private lemma two_le_chromaticNumber_toNat_of_ne_bot {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : L ≠ ⊥) : 2 ≤ L.chromaticNumber.toNat := by
  have h2 : (2 : ℕ∞) ≤ L.chromaticNumber := two_le_chromaticNumber_iff_ne_bot.mpr hL
  rw [← ENat.natCast_toNat (chromaticNumber_ne_top_of_finite L)] at h2
  exact_mod_cast h2

/-- For every non-trivial hereditary graph family `P`, the minimum missing chromatic number
satisfies `2 ≤ minMissingChromatic P`. -/
theorem two_le_minMissingChromatic {P : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hP : IsNontrivialHereditary P) :
    2 ≤ minMissingChromatic P := by
  obtain ⟨n₀, L₀, hL₀⟩ := hP.2.2
  refine le_csInf ⟨_, ⟨⟨n₀, L₀⟩, hL₀, rfl⟩⟩ ?_
  rintro _ ⟨⟨m, L⟩, hnotMem, rfl⟩
  exact two_le_chromaticNumber_toNat_of_ne_bot (L := L) fun hbot ↦ hnotMem (hbot ▸ hP.2.1 m)

/-- For every non-trivial hereditary family `P`, there exists a nonempty graph `L` on some `Fin m`
with `⟨m, L⟩ ∉ P` attaining `L.chromaticNumber.toNat = minMissingChromatic P`. -/
theorem exists_notMem_chromaticNumber_eq_minMissingChromatic
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P) :
    ∃ (m : ℕ) (L : SimpleGraph (Fin m)),
      ⟨m, L⟩ ∉ P ∧ L.edgeSet.Nonempty ∧ L.chromaticNumber.toNat = minMissingChromatic P := by
  obtain ⟨n₀, L₀, hL₀⟩ := hP.2.2
  obtain ⟨⟨m, L⟩, hnotMem, hchrom⟩ :=
    Nat.sInf_mem (s := (fun p : Σ n : ℕ, SimpleGraph (Fin n) ↦ p.2.chromaticNumber.toNat) '' Pᶜ)
      ⟨_, ⟨⟨n₀, L₀⟩, hL₀, rfl⟩⟩
  exact ⟨m, L, hnotMem, edgeSet_nonempty.mpr fun hbot ↦ hnotMem (hbot ▸ hP.2.1 m), hchrom⟩

/-- Every finite graph `L` excluded from a non-trivial hereditary family `P` has chromatic number
at least `minMissingChromatic P`. -/
theorem minMissingChromatic_le_of_not_memGraphFamily {W : Type*} [Finite W] {L : SimpleGraph W}
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    (hL : ¬ MemGraphFamily L P) :
    minMissingChromatic P ≤ L.chromaticNumber.toNat := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  let eL : L ≃g L.comap e.symm := isoComapSymm L e
  have hnotMem : ⟨m, L.comap e.symm⟩ ∉ P :=
    mt hP.isHereditaryGraphFamily.memGraphFamily_fin_iff.mpr fun h ↦ hL (h.of_iso eL)
  exact Nat.sInf_le ⟨⟨m, L.comap e.symm⟩, hnotMem,
    congrArg ENat.toNat (chromaticNumber_congr eL.symm)⟩

/-- Every finite `(minMissingChromatic P - 1)`-colorable graph belongs to a non-trivial hereditary
family `P`. -/
theorem memGraphFamily_of_colorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    (hcol : G.Colorable (minMissingChromatic P - 1)) :
    MemGraphFamily G P := by
  by_contra hnot
  have hmin := minMissingChromatic_le_of_not_memGraphFamily hP hnot
  have hle : G.chromaticNumber ≤ (minMissingChromatic P - 1 : ℕ) := hcol.chromaticNumber_le
  rw [← ENat.natCast_toNat (chromaticNumber_ne_top_of_finite G)] at hle
  have htoNat : G.chromaticNumber.toNat ≤ minMissingChromatic P - 1 := by exact_mod_cast hle
  have h2 := two_le_minMissingChromatic hP
  omega

/-! ### 4. Colorable-Subgraph Lower Bound and Random Graph Concentration -/

/-- Every finite graph `G` and non-trivial hereditary family `P` with minimum missing chromatic
number $k = k(\mathcal{P})$ satisfies
$(1 - \frac{1}{k - 1}) |E(G)| \le \mathrm{ex}(G, \mathcal{P})$. -/
theorem extremalEdges_ge_of_isNontrivialHereditary {V : Type*} [Finite V] (G : SimpleGraph V)
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P) :
    (1 - 1 / ((minMissingChromatic P : ℝ) - 1)) * (G.edgeSet.ncard : ℝ) ≤
      (extremalEdges G P : ℝ) := by
  have hk2 : 2 ≤ minMissingChromatic P := two_le_minMissingChromatic hP
  obtain ⟨G', hle, hcol, hcard⟩ :=
    PaperLib.SimpleGraph.exists_colorable_le_and_ncard_edgeSet_ge G
      (r := minMissingChromatic P - 1) (by omega)
  have hex : (G'.edgeSet.ncard : ℝ) ≤ (extremalEdges G P : ℝ) := by
    exact_mod_cast le_extremalEdges_of_le hle (memGraphFamily_of_colorable hP hcol)
  rw [show ((minMissingChromatic P : ℝ) - 1) = ((minMissingChromatic P - 1 : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega), Nat.cast_one]]
  exact hcard.trans hex

private lemma mul_choose_two_ge_quarter_sq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ (n.choose 2 : ℝ) := by
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  have hnat : n * n ≤ 4 * n.choose 2 := by
    calc n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n (by omega)
      _ = 2 * (n * (n - 1)) := by ring
      _ = 4 * n.choose 2 := by omega
  have hreal : ((n * n : ℕ) : ℝ) ≤ ((4 * n.choose 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith [sq (n : ℝ)]

private lemma tendsto_binomialRandom_edgeSet_ncard_ge {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          (1 - ε) * ((p n : ℝ) * (n.choose 2 : ℝ)) ≤ (G.edgeSet.ncard : ℝ)})
      Filter.atTop (nhds 1) := by
  let m : ℕ → ℝ := fun n ↦ (p n : ℝ) * (n.choose 2 : ℝ)
  have hm_atTop : Filter.Tendsto m Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2 / 4)
      ?_ (hp.atTop_div_const (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    linarith [mul_le_mul_of_nonneg_left (mul_choose_two_ge_quarter_sq hn)
      (unitInterval.nonneg (p n))]
  let E : (n : ℕ) → Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) | (1 - ε) * m n ≤ (G.edgeSet.ncard : ℝ)}
  have hcompl : Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (E n)ᶜ)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (Filter.Tendsto.inv_tendsto_atTop
        (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hε) hm_atTop))
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hm_atTop.eventually_gt_atTop 0] with n hmn_pos
    let X : SimpleGraph (Fin n) → ℝ := fun G ↦ (G.edgeSet.ncard : ℝ)
    have hX_meas : Measurable X := fun s _ ↦ (Set.toFinite (X ⁻¹' s)).measurableSet
    have hX_lp : MemLp X 2 (G(Fin n, p n)) :=
      MemLp.of_bound hX_meas.aestronglyMeasurable (∑ G' : SimpleGraph (Fin n), X G')
        (Filter.Eventually.of_forall fun G ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact Finset.single_le_sum (f := X) (fun G' _ ↦ Nat.cast_nonneg G'.edgeSet.ncard)
            (Finset.mem_univ G))
    have hexp : (G(Fin n, p n))[X] = m n := by
      rw [integral_edgeSet_ncard_binomialRandom, Fintype.card_fin, mul_comm]
    have hvar : Var[X; G(Fin n, p n)] ≤ m n := by
      rw [variance_edgeSet_ncard_binomialRandom, Fintype.card_fin]
      nlinarith [unitInterval.nonneg (p n)]
    have hsub : (E n)ᶜ ⊆ {G : SimpleGraph (Fin n) | ε * m n ≤ |X G - (G(Fin n, p n))[X]|} := by
      intro G hG
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
      rw [Set.mem_ofPred_eq, hexp]
      exact (by linarith : ε * m n ≤ m n - X G).trans
        (by rw [show m n - X G = -(X G - m n) by ring]; exact neg_le_abs _)
    have hmeas_le :=
      (measure_mono hsub).trans (meas_ge_le_variance_div_sq hX_lp (mul_pos hε hmn_pos))
    have hprob_le : (G(Fin n, p n)).real (E n)ᶜ ≤ Var[X; G(Fin n, p n)] / (ε * m n) ^ 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
    have hdiv_eq : m n / (ε * m n) ^ 2 = (ε ^ 2 * m n)⁻¹ := by
      field_simp [hε.ne', hmn_pos.ne']
    exact hprob_le.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg _)).trans_eq hdiv_eq)
  have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (E n)) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (E n)ᶜ := by
    ext n; rw [probReal_compl_eq_one_sub (Set.toFinite (E n)).measurableSet]; ring
  rw [show (fun n : ℕ ↦ (G(Fin n, p n)).real
      {G : SimpleGraph (Fin n) |
        (1 - ε) * ((p n : ℝ) * (n.choose 2 : ℝ)) ≤ (G.edgeSet.ncard : ℝ)}) =
    fun n : ℕ ↦ (G(Fin n, p n)).real (E n) from rfl, heq]
  simpa using tendsto_const_nhds.sub hcompl

/-- For every non-trivial hereditary graph family `P`, edge-probability sequence `p` satisfying
$p(n) n^2 \to \infty$, and $\varepsilon > 0$, the random graph `G(Fin n, p n)` satisfies
$\mathrm{ex}(G, \mathcal{P}) \ge
(1 - \frac{1}{k(\mathcal{P}) - 1} - \varepsilon) p(n) \binom{n}{2}$ with probability tending to
`1`. -/
theorem tendsto_binomialRandom_extremalEdges_ge
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2) Filter.atTop Filter.atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          (1 - 1 / ((minMissingChromatic P : ℝ) - 1) - ε) * (p n : ℝ) * (n.choose 2 : ℝ) ≤
            (extremalEdges G P : ℝ)})
      Filter.atTop (nhds 1) := by
  set α : ℝ := 1 - 1 / ((minMissingChromatic P : ℝ) - 1)
  have hk2 : (2 : ℝ) ≤ (minMissingChromatic P : ℝ) := by
    exact_mod_cast two_le_minMissingChromatic hP
  have hdiv_nn : 0 ≤ 1 / ((minMissingChromatic P : ℝ) - 1) :=
    div_nonneg zero_le_one (by linarith)
  have hdiv_le : 1 / ((minMissingChromatic P : ℝ) - 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have hα_nn : 0 ≤ α := by dsimp [α]; linarith
  have hα_le : α ≤ 1 := by dsimp [α]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_binomialRandom_edgeSet_ncard_ge hp hε) tendsto_const_nhds (fun n ↦ ?_)
    (fun _ ↦ (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  rw [Set.mem_ofPred_eq] at hG ⊢
  have hex := extremalEdges_ge_of_isNontrivialHereditary G hP
  have hmn_nn : 0 ≤ (p n : ℝ) * (n.choose 2 : ℝ) :=
    mul_nonneg (unitInterval.nonneg (p n)) (Nat.cast_nonneg _)
  calc
    (α - ε) * (p n : ℝ) * (n.choose 2 : ℝ)
        = (α - ε) * ((p n : ℝ) * (n.choose 2 : ℝ)) := by ring
    _ ≤ (α * (1 - ε)) * ((p n : ℝ) * (n.choose 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hmn_nn
    _ = α * ((1 - ε) * ((p n : ℝ) * (n.choose 2 : ℝ))) := by ring
    _ ≤ α * (G.edgeSet.ncard : ℝ) := mul_le_mul_of_nonneg_left hG hα_nn
    _ ≤ (extremalEdges G P : ℝ) := hex

/-! ### 5. Principal Induced-$L$-Free Graph Families $\mathcal{F}_L$ -/

/-- The **induced-`L`-free graph family** $\mathcal{F}_L$: the family of finite graphs on `Fin n`
not containing `L` as an induced subgraph (`¬ (L ⊴ G)`). -/
def inducedFreeFamily {W : Type*} (L : SimpleGraph W) :
    Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  {p | ¬ (L ⊴ p.2)}

/-- Definitional unfolding of `inducedFreeFamily`. -/
theorem inducedFreeFamily_def {W : Type*} (L : SimpleGraph W) :
    inducedFreeFamily L = {p | ¬ (L ⊴ p.2)} := by rfl

@[simp, grind =]
theorem mem_inducedFreeFamily_iff {W : Type*} {L : SimpleGraph W}
    {p : Σ n : ℕ, SimpleGraph (Fin n)} :
    p ∈ inducedFreeFamily L ↔ ¬ (L ⊴ p.2) := by rfl

/-- For every graph `L`, the induced-`L`-free family `inducedFreeFamily L` is hereditary. -/
theorem isHereditaryGraphFamily_inducedFreeFamily {W : Type*} (L : SimpleGraph W) :
    IsHereditaryGraphFamily (inducedFreeFamily L) :=
  fun _ _ _ _ hHG hnot hLH ↦ hnot (hLH.trans hHG)

/-- On a finite vertex type `V`, a graph `G` belongs to `inducedFreeFamily L` if and only if `G`
does not contain `L` as an induced subgraph (`¬ (L ⊴ G)`). -/
theorem memGraphFamily_inducedFreeFamily_iff {V W : Type*} [Finite V] {G : SimpleGraph V}
    {L : SimpleGraph W} :
    MemGraphFamily G (inducedFreeFamily L) ↔ ¬ (L ⊴ G) := by
  refine ⟨fun ⟨⟨_, _⟩, hH, ⟨e⟩⟩ hLG ↦ hH (hLG.trans e.isIndContained), fun hLG ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  let eG : G ≃g G.comap e.symm := isoComapSymm G e
  exact ⟨⟨n, G.comap e.symm⟩, fun hLH ↦ hLG (hLH.trans eG.symm.isIndContained), ⟨eG⟩⟩

/-- For every finite graph `L` with at least one edge, `inducedFreeFamily L` is a non-trivial
hereditary graph family. -/
theorem isNontrivialHereditary_inducedFreeFamily {W : Type*} [Finite W] {L : SimpleGraph W}
    (hL : L.edgeSet.Nonempty) :
    IsNontrivialHereditary (inducedFreeFamily L) := by
  refine ⟨isHereditaryGraphFamily_inducedFreeFamily L, fun n ⟨f⟩ ↦ ?_, ?_⟩
  · obtain ⟨e, he⟩ := hL
    exact Set.notMem_empty _ (edgeSet_bot (V := Fin n) ▸ f.toHom.map_mem_edgeSet he)
  · obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin W
    exact ⟨m, L.comap e.symm, not_not.mpr (isoComapSymm L e).isIndContained⟩

/-- For any finite graph `G`, non-trivial hereditary family `P`, and finite graph `L` excluded
from `P`, every subgraph of `G` in `P` is induced-`L`-free, so
$\mathrm{ex}(G, \mathcal{P}) \le \mathrm{ex}(G, \mathcal{F}_L)$. -/
theorem extremalEdges_le_inducedFreeFamily {V W : Type*} [Finite V] [Finite W] (G : SimpleGraph V)
    {P : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hP : IsNontrivialHereditary P)
    {L : SimpleGraph W} (hL : ¬ MemGraphFamily L P) :
    extremalEdges G P ≤ extremalEdges G (inducedFreeFamily L) := by
  refine extremalEdges_le_of_forall hP fun G' hle hG'P ↦ le_extremalEdges_of_le hle ?_
  rw [memGraphFamily_inducedFreeFamily_iff]
  exact fun hLG' ↦ hL (hP.isHereditaryGraphFamily.memGraphFamily_of_isIndContained hLG' hG'P)

end Papers.arxiv_2210_12754
