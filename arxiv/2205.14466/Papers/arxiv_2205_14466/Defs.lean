module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuya Chiba and Michitaka Furuya,
"Ramsey-type problems on induced covers and induced partitions toward the Gyárfás–Sumner
conjecture", arXiv:2205.14466 (v2; Journal of Graph Theory, 2024,
https://doi.org/10.1002/jgt.23124), https://arxiv.org/abs/2205.14466. Original paper copyright (c)
2022–2024 Shuya Chiba and Michitaka Furuya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth
import Mathlib.Order.Lattice.Nat
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Foundations, Forbidden Families, and Induced Covers/Partitions (`arXiv:2205.14466`)

Core definitions, induced-cover and induced-partition invariants, and equivalence between the
connected-Ramsey formulation of the Gyárfás–Sumner conjecture and
`SimpleGraph.GyarfasSumnerConjecture` for the formalization of Chiba–Furuya (`arXiv:2205.14466v2`).

## Main declarations

* **Finite graph packaging and forbidden families (Section 1)**:
  `FinGraph`, `FinGraph.ofSimpleGraph`, `FinGraph.isoOfSimpleGraph`, `FinGraph.Connected`,
  `FinGraph.order`, `FinGraph.complete`, `FinGraph.star`, `FinGraph.path`, `IsFamilyFree`,
  `GraphFamilyLE`, `IsRamseyBoundedFor`, `IsENatRamseyBoundedFor`.
* **Conjecture 1**:
  `ChibaFuruyaGSConjecture`, `chibaFuruyaGSConjecture_iff_gyarfasSumnerConjecture`.
* **Induced stars, paths, SP-sets, isometric paths, covers, partitions, and invariants**:
  `IsInducedStarSet`, `IsInducedPathSet`, `IsInducedSPSet`, `IsIsometricPathSet`,
  `IsIsometricPathSet.isInducedPathSet`, `IsInducedFamilySet`, `IsVertexCoverBy`,
  `IsVertexPartitionBy`, `IsInducedCover`, `IsInducedPartition`, `familyStar`, `familyPath`,
  `familySP`, `minVertexCoverCard`, `minVertexPartitionCard`, and the eight invariants `inspc`,
  `inspp`, `insc`, `insp`, `inpc`, `inpp`, `ispc`, `ispp`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.14466v2`):
* Sections 1 and 1.1: `FinGraph`, `IsFamilyFree`, `GraphFamilyLE`,
  `IsRamseyBoundedFor`, `IsENatRamseyBoundedFor`, induced covers/partitions, and the invariants
  `inspc`, `inspp`, `insc`, `insp`, `inpc`, `inpp`.
* Conjecture 1: `ChibaFuruyaGSConjecture`,
  `chibaFuruyaGSConjecture_iff_gyarfasSumnerConjecture`.
* Remark 1, Section 5: `IsIsometricPathSet`, `ispc`, `ispp`.
-/

public section

namespace Papers.arxiv_2205_14466

open SimpleGraph

/-! ### 1. Finite Graph Packaging, Forbidden Families, and Ramsey Boundedness -/

section ForbiddenFamilies

/-- Canonical finite simple graph packaged on `Fin m`. -/
abbrev FinGraph : Type := Σ m : ℕ, SimpleGraph (Fin m)

/-- Package any finite simple graph `H` into `FinGraph` via `Finite.equivFin`. -/
@[expose]
noncomputable def FinGraph.ofSimpleGraph {W : Type*} [Finite W] (H : SimpleGraph W) : FinGraph :=
  ⟨Nat.card W, H.comap (Finite.equivFin W).symm⟩

/-- Canonical graph isomorphism between `FinGraph.ofSimpleGraph H` and `H`. -/
@[expose]
noncomputable def FinGraph.isoOfSimpleGraph {W : Type*} [Finite W] (H : SimpleGraph W) :
    (FinGraph.ofSimpleGraph H).2 ≃g H :=
  Iso.comap (Finite.equivFin W).symm H

/-- Connectedness predicate on `FinGraph`. -/
@[expose]
def FinGraph.Connected (H : FinGraph) : Prop := H.2.Connected

@[simp] lemma FinGraph.connected_iff (H : FinGraph) : H.Connected ↔ H.2.Connected := Iff.rfl

/-- Number of vertices of a `FinGraph`. -/
@[expose]
def FinGraph.order (H : FinGraph) : ℕ := H.1

@[simp] lemma FinGraph.order_eq (H : FinGraph) : H.order = H.1 := rfl

lemma FinGraph.connected_ofSimpleGraph {W : Type*} [Finite W] {H : SimpleGraph W} :
    (FinGraph.ofSimpleGraph H).Connected ↔ H.Connected :=
  (FinGraph.isoOfSimpleGraph H).connected_iff

/-- Complete graph $K_n$ packaged as a `FinGraph`. -/
@[expose]
def FinGraph.complete (n : ℕ) : FinGraph := ⟨n, ⊤⟩

@[simp] lemma FinGraph.complete_fst (n : ℕ) : (FinGraph.complete n).1 = n := rfl
@[simp] lemma FinGraph.complete_snd (n : ℕ) :
    (FinGraph.complete n).2 = (⊤ : SimpleGraph (Fin n)) := rfl

/-- Connectedness of `FinGraph.complete n` for `1 ≤ n`. -/
lemma FinGraph.connected_complete {n : ℕ} (hn : 1 ≤ n) : (FinGraph.complete n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  change (⊤ : SimpleGraph (Fin n)).Connected
  exact connected_top

/-- Explicit equivalence `Fin (n + 1) ≃ Option (Fin n)`. -/
@[expose]
def finSuccOptionEquiv (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun
    | ⟨0, _⟩ => none
    | ⟨k + 1, hk⟩ => some ⟨k, by omega⟩
  invFun
    | none => 0
    | some i => i.succ
  left_inv x := by
    rcases x with ⟨_ | k, hk⟩ <;> rfl
  right_inv x := by
    rcases x with _ | ⟨k, hk⟩ <;> rfl

/-- Star graph $K_{1,n}$ on `Fin (n + 1)` centered at `0`, packaged as a `FinGraph`. -/
@[expose]
def FinGraph.star (n : ℕ) : FinGraph := ⟨n + 1, starGraph (0 : Fin (n + 1))⟩

@[simp] lemma FinGraph.star_fst (n : ℕ) : (FinGraph.star n).1 = n + 1 := rfl
@[simp] lemma FinGraph.star_snd (n : ℕ) :
    (FinGraph.star n).2 = starGraph (0 : Fin (n + 1)) := rfl

/-- Canonical graph isomorphism between `FinGraph.star n` and `optionStarGraph n`. -/
@[expose]
def FinGraph.starIsoOptionStarGraph (n : ℕ) :
    starGraph (0 : Fin (n + 1)) ≃g optionStarGraph n where
  toEquiv := finSuccOptionEquiv n
  map_rel_iff' {u v} := by
    rcases u with ⟨_ | i, hi⟩ <;> rcases v with ⟨_ | j, hj⟩
    · simp [finSuccOptionEquiv]
    · simp [starGraph_adj, optionStarGraph_adj, finSuccOptionEquiv, Fin.ext_iff]; rfl
    · simp [starGraph_adj, optionStarGraph_adj, finSuccOptionEquiv, Fin.ext_iff]; rfl
    · simp [starGraph_adj, optionStarGraph_adj, finSuccOptionEquiv, Fin.ext_iff]

/-- Connectedness of `FinGraph.star n` for every `n : ℕ`. -/
lemma FinGraph.connected_star (n : ℕ) : (FinGraph.star n).Connected :=
  connected_starGraph (0 : Fin (n + 1))

/-- Path graph $P_n$ on `Fin n`, packaged as a `FinGraph`. -/
@[expose]
def FinGraph.path (n : ℕ) : FinGraph := ⟨n, pathGraph n⟩

@[simp] lemma FinGraph.path_fst (n : ℕ) : (FinGraph.path n).1 = n := rfl
@[simp] lemma FinGraph.path_snd (n : ℕ) : (FinGraph.path n).2 = pathGraph n := rfl

/-- Connectedness of `FinGraph.path n` for `1 ≤ n`. -/
lemma FinGraph.connected_path {n : ℕ} (hn : 1 ≤ n) : (FinGraph.path n).Connected :=
  connected_pathGraph.mpr (by omega)

variable {V W : Type*}

/-- A graph `G` is **$\mathcal{H}$-free** if it contains no member of `ℋ` as an induced
subgraph. -/
@[expose]
def IsFamilyFree (G : SimpleGraph V) (ℋ : Set FinGraph) : Prop :=
  ∀ H ∈ ℋ, G.IsInducedSubgraphFree H.2

lemma isFamilyFree_def (G : SimpleGraph V) (ℋ : Set FinGraph) :
    IsFamilyFree G ℋ = ∀ H ∈ ℋ, G.IsInducedSubgraphFree H.2 := rfl

@[grind =] lemma isFamilyFree_iff (G : SimpleGraph V) (ℋ : Set FinGraph) :
    IsFamilyFree G ℋ ↔ ∀ H ∈ ℋ, G.IsInducedSubgraphFree H.2 := Iff.rfl

@[simp] lemma isFamilyFree_empty (G : SimpleGraph V) : IsFamilyFree G ∅ :=
  fun _ h ↦ h.elim

@[simp] lemma isFamilyFree_insert (G : SimpleGraph V) (H : FinGraph) (ℋ : Set FinGraph) :
    IsFamilyFree G (insert H ℋ) ↔ G.IsInducedSubgraphFree H.2 ∧ IsFamilyFree G ℋ := by
  simp [isFamilyFree_iff]

@[simp] lemma isFamilyFree_singleton (G : SimpleGraph V) (H : FinGraph) :
    IsFamilyFree G {H} ↔ G.IsInducedSubgraphFree H.2 := by
  simp [isFamilyFree_iff]

lemma IsFamilyFree.mono_left {G : SimpleGraph V} {ℋ₁ ℋ₂ : Set FinGraph} (h : ℋ₁ ⊆ ℋ₂)
    (hfree : IsFamilyFree G ℋ₂) : IsFamilyFree G ℋ₁ :=
  fun H hH ↦ hfree H (h hH)

lemma IsFamilyFree.of_embedding {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {ℋ : Set FinGraph}
    (hG₂ : IsFamilyFree G₂ ℋ) (f : G₁ ↪g G₂) : IsFamilyFree G₁ ℋ :=
  fun H hH ↦ (hG₂ H hH).of_embedding f

lemma IsFamilyFree.induce {G : SimpleGraph V} {ℋ : Set FinGraph}
    (hG : IsFamilyFree G ℋ) (s : Set V) : IsFamilyFree (G.induce s) ℋ :=
  hG.of_embedding (Embedding.induce s)

lemma Iso.isFamilyFree_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂)
    (ℋ : Set FinGraph) : IsFamilyFree G₁ ℋ ↔ IsFamilyFree G₂ ℋ :=
  ⟨fun h ↦ h.of_embedding e.symm.toEmbedding, fun h ↦ h.of_embedding e.toEmbedding⟩

/-- Preorder on forbidden graph families: `ℋ₁ ≤ ℋ₂` iff every `H₂ ∈ ℋ₂` contains some `H₁ ∈ ℋ₁`
as an induced subgraph. -/
@[expose]
def GraphFamilyLE (ℋ₁ ℋ₂ : Set FinGraph) : Prop :=
  ∀ H₂ ∈ ℋ₂, ∃ H₁ ∈ ℋ₁, H₁.2 ⊴ H₂.2

lemma graphFamilyLE_def (ℋ₁ ℋ₂ : Set FinGraph) :
    GraphFamilyLE ℋ₁ ℋ₂ = ∀ H₂ ∈ ℋ₂, ∃ H₁ ∈ ℋ₁, H₁.2 ⊴ H₂.2 := rfl

@[grind =] lemma graphFamilyLE_iff (ℋ₁ ℋ₂ : Set FinGraph) :
    GraphFamilyLE ℋ₁ ℋ₂ ↔ ∀ H₂ ∈ ℋ₂, ∃ H₁ ∈ ℋ₁, H₁.2 ⊴ H₂.2 := Iff.rfl

@[refl] lemma GraphFamilyLE.refl (ℋ : Set FinGraph) : GraphFamilyLE ℋ ℋ :=
  fun H hH ↦ ⟨H, hH, IsIndContained.rfl⟩

lemma GraphFamilyLE.rfl {ℋ : Set FinGraph} : GraphFamilyLE ℋ ℋ := .refl ℋ

@[trans] lemma GraphFamilyLE.trans {ℋ₁ ℋ₂ ℋ₃ : Set FinGraph}
    (h₁₂ : GraphFamilyLE ℋ₁ ℋ₂) (h₂₃ : GraphFamilyLE ℋ₂ ℋ₃) : GraphFamilyLE ℋ₁ ℋ₃ := by
  intro H₃ hH₃
  obtain ⟨H₂, hH₂, h23⟩ := h₂₃ H₃ hH₃
  obtain ⟨H₁, hH₁, h12⟩ := h₁₂ H₂ hH₂
  exact ⟨H₁, hH₁, h12.trans h23⟩

lemma GraphFamilyLE.of_subset {ℋ₁ ℋ₂ : Set FinGraph} (h : ℋ₂ ⊆ ℋ₁) :
    GraphFamilyLE ℋ₁ ℋ₂ :=
  fun H hH ↦ ⟨H, h hH, IsIndContained.rfl⟩

lemma GraphFamilyLE.union_right {ℋ₁ ℋ₂ ℋ₃ : Set FinGraph}
    (h₁₂ : GraphFamilyLE ℋ₁ ℋ₂) (h₁₃ : GraphFamilyLE ℋ₁ ℋ₃) :
    GraphFamilyLE ℋ₁ (ℋ₂ ∪ ℋ₃) :=
  fun H hH ↦ hH.elim (h₁₂ H) (h₁₃ H)

/-- If `ℋ₁ ≤ ℋ₂`, then every `ℋ₁`-free graph is also `ℋ₂`-free. -/
lemma IsFamilyFree.of_graphFamilyLE {G : SimpleGraph V} {ℋ₁ ℋ₂ : Set FinGraph}
    (hle : GraphFamilyLE ℋ₁ ℋ₂) (hfree : IsFamilyFree G ℋ₁) : IsFamilyFree G ℋ₂ := by
  intro H₂ hH₂
  obtain ⟨H₁, hH₁, h12⟩ := hle H₂ hH₂
  exact (hfree H₁ hH₁).mono_right h12

/-- Property `(P-μ)` for an `ℕ`-valued graph invariant `μ` and a forbidden family `ℋ`:
there exists a uniform constant `c` bounding `μ G` over all finite connected `ℋ`-free graphs `G`. -/
@[expose]
def IsRamseyBoundedFor (μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ)
    (ℋ : Set FinGraph) : Prop :=
  ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.Connected → IsFamilyFree G ℋ → μ G ≤ c

lemma isRamseyBoundedFor_def (μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ)
    (ℋ : Set FinGraph) :
    IsRamseyBoundedFor μ ℋ ↔
      ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.Connected → IsFamilyFree G ℋ → μ G ≤ c := Iff.rfl

/-- Property `(P-μ)` for an `ℕ∞`-valued graph invariant `μ` and a forbidden family `ℋ`. -/
@[expose]
def IsENatRamseyBoundedFor (μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ∞)
    (ℋ : Set FinGraph) : Prop :=
  ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    G.Connected → IsFamilyFree G ℋ → μ G ≤ (c : ℕ∞)

lemma isENatRamseyBoundedFor_def (μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ∞)
    (ℋ : Set FinGraph) :
    IsENatRamseyBoundedFor μ ℋ ↔
      ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.Connected → IsFamilyFree G ℋ → μ G ≤ (c : ℕ∞) := Iff.rfl

/-- Equivalence between `ℕ`-valued and coerced `ℕ∞`-valued Ramsey boundedness. -/
lemma isRamseyBoundedFor_iff_isENatRamseyBoundedFor
    (μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ) (ℋ : Set FinGraph) :
    IsRamseyBoundedFor μ ℋ ↔ IsENatRamseyBoundedFor (fun G ↦ (μ G : ℕ∞)) ℋ := by
  simp [isRamseyBoundedFor_def, isENatRamseyBoundedFor_def]

/-- Anti-monotonicity of `IsRamseyBoundedFor` with respect to `GraphFamilyLE`:
if `ℋ₁ ≤ ℋ₂` and `ℋ₂` satisfies `(P-μ)`, then `ℋ₁` satisfies `(P-μ)`. -/
lemma IsRamseyBoundedFor.anti_graphFamilyLE
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ} {ℋ₁ ℋ₂ : Set FinGraph}
    (hle : GraphFamilyLE ℋ₁ ℋ₂) (h : IsRamseyBoundedFor μ ℋ₂) :
    IsRamseyBoundedFor μ ℋ₁ :=
  let ⟨c, hc⟩ := h
  ⟨c, fun V _ G hconn hfree ↦ hc V G hconn (hfree.of_graphFamilyLE hle)⟩

/-- Anti-monotonicity of `IsENatRamseyBoundedFor` with respect to `GraphFamilyLE`. -/
lemma IsENatRamseyBoundedFor.anti_graphFamilyLE
    {μ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ∞} {ℋ₁ ℋ₂ : Set FinGraph}
    (hle : GraphFamilyLE ℋ₁ ℋ₂) (h : IsENatRamseyBoundedFor μ ℋ₂) :
    IsENatRamseyBoundedFor μ ℋ₁ :=
  let ⟨c, hc⟩ := h
  ⟨c, fun V _ G hconn hfree ↦ hc V G hconn (hfree.of_graphFamilyLE hle)⟩

/-- Monotonicity of `IsRamseyBoundedFor` in the graph invariant `μ`. -/
lemma IsRamseyBoundedFor.mono_invariant
    {μ₁ μ₂ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ}
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), μ₁ G ≤ μ₂ G)
    {ℋ : Set FinGraph} (h : IsRamseyBoundedFor μ₂ ℋ) :
    IsRamseyBoundedFor μ₁ ℋ :=
  let ⟨c, hc⟩ := h
  ⟨c, fun V _ G hconn hfree ↦ (hμ V G).trans (hc V G hconn hfree)⟩

/-- Monotonicity of `IsENatRamseyBoundedFor` in the `ℕ∞`-valued graph invariant `μ`. -/
lemma IsENatRamseyBoundedFor.mono_invariant
    {μ₁ μ₂ : ∀ {V : Type}, [Finite V] → SimpleGraph V → ℕ∞}
    (hμ : ∀ (V : Type) [Finite V] (G : SimpleGraph V), μ₁ G ≤ μ₂ G)
    {ℋ : Set FinGraph} (h : IsENatRamseyBoundedFor μ₂ ℋ) :
    IsENatRamseyBoundedFor μ₁ ℋ :=
  let ⟨c, hc⟩ := h
  ⟨c, fun V _ G hconn hfree ↦ (hμ V G).trans (hc V G hconn hfree)⟩

end ForbiddenFamilies

/-! ### 2. Conjecture 1 and Equivalence to the Gyárfás–Sumner Conjecture -/

section GyarfasSumnerEquiv

/-- Conjecture 1 (connected-Ramsey formulation of the Gyárfás–Sumner conjecture):
a finite family `ℋ` of connected graphs satisfies `(P-χ)` if and only if `ℋ ≤ {K_n, T}` for some
integer `n ≥ 1` and tree `T`. -/
@[expose]
def ChibaFuruyaGSConjecture : Prop :=
  ∀ ℋ : Set FinGraph, ℋ.Finite → (∀ H ∈ ℋ, H.Connected) →
    (IsENatRamseyBoundedFor (fun G ↦ G.chromaticNumber) ℋ ↔
      ∃ (n : ℕ) (T : FinGraph), 1 ≤ n ∧ T.2.IsTree ∧ GraphFamilyLE ℋ {FinGraph.complete n, T})

lemma chibaFuruyaGSConjecture_def :
    ChibaFuruyaGSConjecture ↔
      ∀ ℋ : Set FinGraph, ℋ.Finite → (∀ H ∈ ℋ, H.Connected) →
        (IsENatRamseyBoundedFor (fun G ↦ G.chromaticNumber) ℋ ↔
          ∃ (n : ℕ) (T : FinGraph),
            1 ≤ n ∧ T.2.IsTree ∧ GraphFamilyLE ℋ {FinGraph.complete n, T}) :=
  Iff.rfl

lemma isInducedSubgraphFree_top_iff_cliqueFree_fin {V : Type*} {G : SimpleGraph V}
    (n : ℕ) : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin n)) ↔ G.CliqueFree n := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ⟨fun f ↦ ?_⟩⟩
  · classical
    obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq (by simp [hs.2] : Fintype.card s = n)
    refine h.false ⟨⟨fun i ↦ (e.symm i).1, fun _ _ hij ↦ e.symm.injective (Subtype.ext hij)⟩,
      fun {i j} ↦ ⟨fun hadj hij ↦ G.loopless.irrefl _ (hij ▸ hadj), fun hne ↦
        hs.1 (e.symm i).2 (e.symm j).2 (fun heq ↦ hne (e.symm.injective (Subtype.ext heq)))⟩⟩
  · classical
    let s : Finset V := Finset.univ.image f
    have hcl : G.IsClique (s : Set V) := by
      rintro _ ha _ hb hab
      simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      exact f.map_rel_iff'.mpr fun hij ↦ hab (congrArg f hij)
    exact h s ⟨hcl, by rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]⟩

private lemma isAcyclic_of_lt_egirth {W : Type*} [Fintype W] {H : SimpleGraph W} {m : ℕ}
    (hord : Fintype.card W < m) (hm : (m : ℕ∞) ≤ H.egirth) : H.IsAcyclic := by
  by_contra hna
  obtain ⟨a, w, hw⟩ := not_isAcyclic_iff_exists_isCycle.mp hna
  have hlen_le : w.length ≤ Fintype.card W := by
    have hnd : w.support.tail.length ≤ Fintype.card W :=
      List.Nodup.length_le_card hw.support_nodup
    have hlen_supp := w.length_support
    have hlen_tail : w.support.tail.length + 1 = w.support.length := by
      cases w with
      | nil => exact (hw.not_nil Walk.Nil.nil).elim
      | cons _ _ => simp
    omega
  have heg : H.egirth ≤ (w.length : ℕ∞) := hw.egirth_le_length
  have hle : m ≤ Fintype.card W :=
    Nat.cast_le.mp (hm.trans (heg.trans (Nat.cast_le.mpr hlen_le)))
  omega

/-- Equivalence between Conjecture 1 (`ChibaFuruyaGSConjecture`) and
`SimpleGraph.GyarfasSumnerConjecture`. -/
theorem chibaFuruyaGSConjecture_iff_gyarfasSumnerConjecture :
    ChibaFuruyaGSConjecture ↔ GyarfasSumnerConjecture := by
  constructor
  · intro hCF W _ T hT
    have hTconn : T.Connected := hT.connected
    let T₀ : FinGraph := FinGraph.ofSimpleGraph T
    have hT₀_iso : T₀.2 ≃g T := FinGraph.isoOfSimpleGraph T
    have hT₀_tree : T₀.2.IsTree := hT₀_iso.isTree_iff.mpr hT
    have hT₀_conn : T₀.Connected := hT₀_tree.connected
    have hbound : ∀ ω : ℕ, ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree T → G.CliqueFree (ω + 1) → G.Colorable c := by
      intro ω
      let ℋ : Set FinGraph := {FinGraph.complete (ω + 1), T₀}
      have hℋ_fin : ℋ.Finite := (Set.finite_singleton T₀).insert (FinGraph.complete (ω + 1))
      have hℋ_conn : ∀ H ∈ ℋ, H.Connected := by
        rintro H (rfl | rfl)
        · exact FinGraph.connected_complete (by omega)
        · exact hT₀_conn
      have hram : IsENatRamseyBoundedFor (fun G ↦ G.chromaticNumber) ℋ :=
        (hCF ℋ hℋ_fin hℋ_conn).mpr
          ⟨ω + 1, T₀, by omega, hT₀_tree, GraphFamilyLE.refl ℋ⟩
      obtain ⟨c, hc⟩ := hram
      refine ⟨c, fun V _ G hTfree hcf ↦ ?_⟩
      have hℋ_free : IsFamilyFree G ℋ := by
        rintro H (rfl | rfl)
        · exact (isInducedSubgraphFree_top_iff_cliqueFree_fin (ω + 1)).mpr hcf
        · exact (hT₀_iso.isInducedSubgraphFree_iff_right G).mpr hTfree
      rw [colorable_iff_forall_connectedComponent]
      intro C
      rw [← chromaticNumber_le_iff_colorable]
      exact hc (↥C.supp) C.toSimpleGraph C.connected_toSimpleGraph (hℋ_free.induce C.supp)
    exact ⟨fun ω ↦ (hbound ω).choose,
      IsChiBoundedForWith.of_forall_cliqueFree_colorable
        fun V _ G ω hTfree hcf ↦ (hbound ω).choose_spec V G hTfree hcf⟩
  · intro hGS ℋ hℋ_fin hℋ_conn
    constructor
    · rintro ⟨c, hc⟩
      classical
      let F : Finset FinGraph := hℋ_fin.toFinset
      let m : ℕ := 1 + F.sup FinGraph.order
      obtain ⟨N, G, hgirth, hchrom⟩ := exists_egirth_ge_and_chromaticNumber_ge m (c + 1)
      have hnot_col : ¬ G.Colorable c := by
        rw [← chromaticNumber_le_iff_colorable]
        intro hle
        have h1 : (c + 1 : ℕ∞) ≤ (c : ℕ∞) := hchrom.trans hle
        have h1' : ((c + 1 : ℕ) : ℕ∞) ≤ (c : ℕ∞) := by simpa using h1
        exact absurd (Nat.cast_le.mp h1') (by omega)
      have hcomp_exists : ∃ C : G.ConnectedComponent, ¬ C.toSimpleGraph.Colorable c := by
        by_contra! hall
        exact hnot_col (colorable_iff_forall_connectedComponent.mpr hall)
      obtain ⟨C, hC_nc⟩ := hcomp_exists
      have hC_nfree : ¬ IsFamilyFree C.toSimpleGraph ℋ := by
        intro hfree
        have hle := hc (↥C.supp) C.toSimpleGraph C.connected_toSimpleGraph hfree
        exact hC_nc (chromaticNumber_le_iff_colorable.mp hle)
      simp only [isFamilyFree_iff, not_forall] at hC_nfree
      obtain ⟨T, hTℋ, hTemb⟩ := hC_nfree
      rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hTemb
      obtain ⟨fT⟩ := hTemb
      have hT_eg : (m : ℕ∞) ≤ T.2.egirth := by
        have h1 : G.egirth ≤ C.toSimpleGraph.egirth :=
          (Embedding.induce C.supp).isContained.egirth_le
        have h2 : C.toSimpleGraph.egirth ≤ T.2.egirth := fT.isContained.egirth_le
        exact hgirth.trans (h1.trans h2)
      have hT_ord : T.order < m := by
        have hmem : T ∈ F := hℋ_fin.mem_toFinset.mpr hTℋ
        have hle : T.order ≤ F.sup FinGraph.order := Finset.le_sup (f := FinGraph.order) hmem
        omega
      have hT_acyc : T.2.IsAcyclic :=
        isAcyclic_of_lt_egirth (by simpa [FinGraph.order] using hT_ord) hT_eg
      have hT_tree : T.2.IsTree := ⟨hℋ_conn T hTℋ, hT_acyc⟩
      have hKn_nfree : ¬ IsFamilyFree (⊤ : SimpleGraph (Fin (c + 1))) ℋ := by
        intro hfree
        have hconn : (⊤ : SimpleGraph (Fin (c + 1))).Connected :=
          FinGraph.connected_complete (by omega)
        have hle : (⊤ : SimpleGraph (Fin (c + 1))).chromaticNumber ≤ (c : ℕ∞) :=
          hc (Fin (c + 1)) ⊤ hconn hfree
        rw [chromaticNumber_top, Fintype.card_fin] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
      simp only [isFamilyFree_iff, not_forall] at hKn_nfree
      obtain ⟨H₁, hH₁ℋ, hH₁emb⟩ := hKn_nfree
      rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hH₁emb
      refine ⟨c + 1, T, by omega, hT_tree, ?_⟩
      rintro H₂ (hH₂ | hH₂)
      · rw [hH₂]; exact ⟨H₁, hH₁ℋ, hH₁emb⟩
      · rw [hH₂]; exact ⟨T, hTℋ, IsIndContained.rfl⟩
    · rintro ⟨n, T, hn, hT_tree, hle⟩
      have hT_chi : T.2.IsChiBoundedFor := hGS.isChiBoundedFor hT_tree
      obtain ⟨f, hf_mono, hf_bound⟩ := hT_chi.exists_monotone_chiBound
      refine ⟨f (n - 1), fun V _ G _ hfree ↦ ?_⟩
      have hfree_pair : IsFamilyFree G {FinGraph.complete n, T} :=
        hfree.of_graphFamilyLE hle
      have hKn_free : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin n)) :=
        hfree_pair (FinGraph.complete n) (Set.mem_insert _ _)
      have hT_free : G.IsInducedSubgraphFree T.2 :=
        hfree_pair T (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hcf : G.CliqueFree n :=
        (isInducedSubgraphFree_top_iff_cliqueFree_fin n).mp hKn_free
      have hcl_lt : G.cliqueNum < n := by
        by_contra! hge
        obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
        exact hcf.mono hge s hs
      have hchi := hf_bound.chromaticNumber_le hT_free
      exact hchi.trans (Nat.cast_le.mpr (hf_mono (by omega)))

end GyarfasSumnerEquiv

/-! ### 3. Induced Stars, Paths, SP-Sets, Isometric Paths, Covers, and Partitions -/

section CoversAndPartitions

variable {V W : Type*}

/-- A vertex subset `S : Set V` is an **induced star set** of `G` if `G.induce S` is isomorphic to
`optionStarGraph k` for some `k : ℕ` (including `k = 0`, i.e., `K_1`). -/
@[expose]
def IsInducedStarSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ k : ℕ, Nonempty (G.induce S ≃g optionStarGraph k)

lemma isInducedStarSet_def (G : SimpleGraph V) (S : Set V) :
    IsInducedStarSet G S = ∃ k : ℕ, Nonempty (G.induce S ≃g optionStarGraph k) := rfl

@[grind =] lemma isInducedStarSet_iff (G : SimpleGraph V) (S : Set V) :
    IsInducedStarSet G S ↔ ∃ k : ℕ, Nonempty (G.induce S ≃g optionStarGraph k) := Iff.rfl

/-- A vertex subset `S : Set V` is an **induced path set** of `G` if `G.induce S` is isomorphic to
`pathGraph k` for some `k ≥ 1`. -/
@[expose]
def IsInducedPathSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G.induce S ≃g pathGraph k)

lemma isInducedPathSet_def (G : SimpleGraph V) (S : Set V) :
    IsInducedPathSet G S = ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G.induce S ≃g pathGraph k) := rfl

@[grind =] lemma isInducedPathSet_iff (G : SimpleGraph V) (S : Set V) :
    IsInducedPathSet G S ↔ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G.induce S ≃g pathGraph k) := Iff.rfl

/-- A vertex subset `S : Set V` is an **induced SP-set** of `G` if `G.induce S` is an induced star
or an induced path. -/
@[expose]
def IsInducedSPSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsInducedStarSet G S ∨ IsInducedPathSet G S

lemma isInducedSPSet_def (G : SimpleGraph V) (S : Set V) :
    IsInducedSPSet G S = (IsInducedStarSet G S ∨ IsInducedPathSet G S) := rfl

@[grind =] lemma isInducedSPSet_iff (G : SimpleGraph V) (S : Set V) :
    IsInducedSPSet G S ↔ IsInducedStarSet G S ∨ IsInducedPathSet G S := Iff.rfl

lemma IsInducedStarSet.isInducedSPSet {G : SimpleGraph V} {S : Set V}
    (h : IsInducedStarSet G S) : IsInducedSPSet G S := Or.inl h

lemma IsInducedPathSet.isInducedSPSet {G : SimpleGraph V} {S : Set V}
    (h : IsInducedPathSet G S) : IsInducedSPSet G S := Or.inr h

private def optionStarGraphZeroIsoPathGraphOne : optionStarGraph 0 ≃g pathGraph 1 where
  toFun
    | none => 0
    | some i => i.elim0
  invFun _ := none
  left_inv x := by
    rcases x with _ | i
    · rfl
    · exact i.elim0
  right_inv x := Subsingleton.elim _ _
  map_rel_iff' {u v} := by
    rcases u with _ | i
    · rcases v with _ | j
      · simp
      · exact j.elim0
    · exact i.elim0

/-- Equivalence between `IsInducedSPSet` and the paper's
`𝒜_sp = {K_{1,n} : n ≥ 1} ∪ {P_n : n ≥ 1}` convention (since `K_1 ≃g P_1`). -/
theorem isInducedSPSet_iff_one_le (G : SimpleGraph V) (S : Set V) :
    IsInducedSPSet G S ↔
      (∃ k : ℕ, 1 ≤ k ∧ Nonempty (G.induce S ≃g optionStarGraph k)) ∨
        (∃ k : ℕ, 1 ≤ k ∧ Nonempty (G.induce S ≃g pathGraph k)) := by
  constructor
  · rintro (⟨_ | k, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩)
    · exact Or.inr ⟨1, le_rfl, ⟨e.trans optionStarGraphZeroIsoPathGraphOne⟩⟩
    · exact Or.inl ⟨k + 1, by omega, ⟨e⟩⟩
    · exact Or.inr ⟨k, hk, ⟨e⟩⟩
  · rintro (⟨k, -, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩)
    · exact Or.inl ⟨k, ⟨e⟩⟩
    · exact Or.inr ⟨k, hk, ⟨e⟩⟩

/-- A vertex subset `S : Set V` is an **isometric path set** of `G` if `S` is the vertex support
of some geodesic walk `w : G.Walk x y` in `G`. -/
@[expose]
def IsIsometricPathSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ (x y : V) (w : G.Walk x y), w.IsGeodesic ∧ {v : V | v ∈ w.support} = S

lemma isIsometricPathSet_def (G : SimpleGraph V) (S : Set V) :
    IsIsometricPathSet G S =
      ∃ (x y : V) (w : G.Walk x y), w.IsGeodesic ∧ {v : V | v ∈ w.support} = S := rfl

@[grind =] lemma isIsometricPathSet_iff (G : SimpleGraph V) (S : Set V) :
    IsIsometricPathSet G S ↔
      ∃ (x y : V) (w : G.Walk x y), w.IsGeodesic ∧ {v : V | v ∈ w.support} = S := Iff.rfl

/-- Every isometric path set in `G` is an induced path set of `G`. -/
theorem IsIsometricPathSet.isInducedPathSet {G : SimpleGraph V} {S : Set V}
    (h : IsIsometricPathSet G S) : IsInducedPathSet G S := by
  classical
  obtain ⟨x, y, w, hw, rfl⟩ := h
  have hpath : w.IsPath := hw.isPath
  have hadj_get : ∀ {i j : ℕ}, i ≤ w.length → j ≤ w.length →
      G.Adj (w.getVert i) (w.getVert j) → i + 1 = j ∨ j + 1 = i := by
    intro i j hi hj hadj
    have hdist : G.dist (w.getVert i) (w.getVert j) = 1 := dist_eq_one_iff_adj.mpr hadj
    rcases le_total i j with hij | hji
    · have hd := hw.dist_getVert hij hj
      rw [hdist] at hd
      exact Or.inl (by omega)
    · have hd := hw.dist_getVert hji hi
      rw [dist_comm, hdist] at hd
      exact Or.inr (by omega)
  let f : Fin (w.length + 1) → {v : V // v ∈ w.support} :=
    fun i ↦ ⟨w.getVert i.val, w.getVert_mem_support i.val⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext <| hpath.getVert_injOn
    (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega)
    (congrArg Subtype.val hij)
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
  let e : pathGraph (w.length + 1) ≃g G.induce {v : V | v ∈ w.support} :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (w.getVert i.val) (w.getVert j.val) ↔ (pathGraph (w.length + 1)).Adj i j
        rw [pathGraph_adj]
        refine ⟨hadj_get (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt), ?_⟩
        rintro (h | h)
        · rw [← h]
          exact w.adj_getVert_succ (by omega)
        · rw [← h]
          exact (w.adj_getVert_succ (by omega)).symm }
  exact ⟨w.length + 1, by omega, ⟨e.symm⟩⟩

private def isoInduceSingleton {G : SimpleGraph V} (v : V) :
    G.induce ({v} : Set V) ≃g (⊥ : SimpleGraph (Fin 1)) where
  toFun _ := 0
  invFun _ := ⟨v, Set.mem_singleton v⟩
  left_inv x := Subtype.ext (Set.mem_singleton_iff.mp x.2).symm
  right_inv x := Subsingleton.elim _ _
  map_rel_iff' {x y} := by
    have hx : x = ⟨v, Set.mem_singleton v⟩ := Subtype.ext (Set.mem_singleton_iff.mp x.2)
    have hy : y = ⟨v, Set.mem_singleton v⟩ := Subtype.ext (Set.mem_singleton_iff.mp y.2)
    subst hx hy
    simp

private def optionStarGraphZeroIsoBotOne : optionStarGraph 0 ≃g (⊥ : SimpleGraph (Fin 1)) where
  toFun _ := 0
  invFun _ := none
  left_inv x := by
    rcases x with _ | i
    · rfl
    · exact i.elim0
  right_inv x := Subsingleton.elim _ _
  map_rel_iff' {u v} := by
    rcases u with _ | i
    · rcases v with _ | j
      · simp
      · exact j.elim0
    · exact i.elim0

lemma isInducedStarSet_singleton (G : SimpleGraph V) (v : V) : IsInducedStarSet G {v} :=
  ⟨0, ⟨(isoInduceSingleton v).trans optionStarGraphZeroIsoBotOne.symm⟩⟩

lemma isIsometricPathSet_singleton (G : SimpleGraph V) (v : V) : IsIsometricPathSet G {v} :=
  ⟨v, v, .nil, by simp [Walk.isGeodesic_iff], by ext; simp⟩

lemma isInducedPathSet_singleton (G : SimpleGraph V) (v : V) : IsInducedPathSet G {v} :=
  (isIsometricPathSet_singleton G v).isInducedPathSet

lemma isInducedSPSet_singleton (G : SimpleGraph V) (v : V) : IsInducedSPSet G {v} :=
  (isInducedStarSet_singleton G v).isInducedSPSet

lemma isInducedStarSet_of_center {G : SimpleGraph V} {c : V} {S : Set V} [Finite S]
    (hc : c ∈ S) (hadj : ∀ u ∈ S, u ≠ c → G.Adj c u)
    (hind : ∀ u ∈ S, u ≠ c → ∀ v ∈ S, v ≠ c → ¬ G.Adj u v) :
    IsInducedStarSet G S := by
  classical
  let L := {x : S // x.1 ≠ c}
  have : Fintype L := Fintype.ofFinite L
  let k : ℕ := Fintype.card L
  let eL : L ≃ Fin k := Fintype.equivFin L
  let toFun : S → Option (Fin k) := fun x ↦ if hx : x.1 = c then none else some (eL ⟨x, hx⟩)
  let e : S ≃ Option (Fin k) :=
    { toFun := toFun
      invFun := fun
        | none => ⟨c, hc⟩
        | some i => (eL.symm i).1
      left_inv := fun x ↦ by
        dsimp only [toFun]
        by_cases hx : x.1 = c
        · simp only [hx, ↓reduceDIte]
          exact Subtype.ext hx.symm
        · simp [hx]
      right_inv := by
        rintro (_ | i)
        · simp [toFun]
        · have hne : (eL.symm i).1.1 ≠ c := (eL.symm i).2
          simp [toFun, hne] }
  refine ⟨k, ⟨⟨e, fun {x y} ↦ ?_⟩⟩⟩
  change (optionStarGraph k).Adj (toFun x) (toFun y) ↔ G.Adj x.1 y.1
  dsimp only [toFun]
  by_cases hx : x.1 = c <;> by_cases hy : y.1 = c
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceDIte, optionStarGraph_adj_none_some, true_iff]
    exact hx ▸ hadj y.1 y.2 hy
  · simp only [hx, hy, ↓reduceDIte, optionStarGraph_adj_some_none, true_iff]
    exact hy ▸ (hadj x.1 x.2 hx).symm
  · simp only [hx, hy, ↓reduceDIte, not_optionStarGraph_adj_some_some, false_iff]
    exact hind x.1 x.2 hx y.1 y.2 hy

private lemma connected_optionStarGraph (k : ℕ) : (optionStarGraph k).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ x : Option (Fin k), (optionStarGraph k).Reachable none x := by
    rintro (_ | i)
    · exact Reachable.rfl
    · exact (optionStarGraph_adj_none_some k i).reachable
  exact (h0 u).symm.trans (h0 v)

lemma IsInducedStarSet.connected {G : SimpleGraph V} {S : Set V} (h : IsInducedStarSet G S) :
    (G.induce S).Connected := by
  obtain ⟨k, ⟨e⟩⟩ := h
  exact e.symm.connected_iff.mp (connected_optionStarGraph k)

lemma IsInducedPathSet.connected {G : SimpleGraph V} {S : Set V} (h : IsInducedPathSet G S) :
    (G.induce S).Connected := by
  obtain ⟨k, hk, ⟨e⟩⟩ := h
  exact e.symm.connected_iff.mp (connected_pathGraph.mpr (by omega))

lemma IsInducedSPSet.connected {G : SimpleGraph V} {S : Set V} (h : IsInducedSPSet G S) :
    (G.induce S).Connected :=
  h.elim IsInducedStarSet.connected IsInducedPathSet.connected

lemma IsIsometricPathSet.connected {G : SimpleGraph V} {S : Set V} (h : IsIsometricPathSet G S) :
    (G.induce S).Connected :=
  h.isInducedPathSet.connected

lemma IsInducedStarSet.nonempty {G : SimpleGraph V} {S : Set V} (h : IsInducedStarSet G S) :
    S.Nonempty :=
  let ⟨x⟩ := h.connected.nonempty; ⟨x.1, x.2⟩

lemma IsInducedPathSet.nonempty {G : SimpleGraph V} {S : Set V} (h : IsInducedPathSet G S) :
    S.Nonempty :=
  let ⟨x⟩ := h.connected.nonempty; ⟨x.1, x.2⟩

lemma IsInducedSPSet.nonempty {G : SimpleGraph V} {S : Set V} (h : IsInducedSPSet G S) :
    S.Nonempty :=
  let ⟨x⟩ := h.connected.nonempty; ⟨x.1, x.2⟩

lemma IsIsometricPathSet.nonempty {G : SimpleGraph V} {S : Set V} (h : IsIsometricPathSet G S) :
    S.Nonempty :=
  h.isInducedPathSet.nonempty

lemma IsInducedStarSet.isBipartite {G : SimpleGraph V} {S : Set V} (h : IsInducedStarSet G S) :
    (G.induce S).IsBipartite := by
  obtain ⟨k, ⟨e⟩⟩ := h
  exact (IsBipartite.completeBipartiteGraph Unit (Fin k)).of_hom
    ((e.trans (optionStarGraphIsoCompleteBipartite k)).toRelEmbedding.toRelHom)

lemma IsInducedPathSet.isBipartite {G : SimpleGraph V} {S : Set V} (h : IsInducedPathSet G S) :
    (G.induce S).IsBipartite := by
  obtain ⟨k, -, ⟨e⟩⟩ := h
  exact (IsBipartite.pathGraph k).of_hom e.toRelEmbedding.toRelHom

lemma IsInducedSPSet.isBipartite {G : SimpleGraph V} {S : Set V} (h : IsInducedSPSet G S) :
    (G.induce S).IsBipartite :=
  h.elim IsInducedStarSet.isBipartite IsInducedPathSet.isBipartite

lemma IsIsometricPathSet.isBipartite {G : SimpleGraph V} {S : Set V} (h : IsIsometricPathSet G S) :
    (G.induce S).IsBipartite :=
  h.isInducedPathSet.isBipartite

private noncomputable def isoInduceOfEmbedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (S : Set V) : G.induce S ≃g H.induce (f '' S) where
  toFun x := ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  invFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
  left_inv x := Subtype.ext (f.injective (Classical.choose_spec (Set.mem_image_of_mem f x.2)).2)
  right_inv y := Subtype.ext (Classical.choose_spec y.2).2
  map_rel_iff' := f.map_adj_iff

lemma isInducedPathSet_range_of_embedding {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (f : pathGraph k ↪g G) : IsInducedPathSet G (Set.range f) := by
  have himg : f '' Set.univ = Set.range f := Set.image_univ
  refine ⟨k, hk, ⟨?_⟩⟩
  rw [← himg]
  exact (isoInduceOfEmbedding f Set.univ).symm.trans (induceUnivIso (pathGraph k))

lemma Embedding.isInducedStarSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (S : Set V) : IsInducedStarSet H (f '' S) ↔ IsInducedStarSet G S := by
  constructor
  · rintro ⟨k, ⟨e⟩⟩
    exact ⟨k, ⟨(isoInduceOfEmbedding f S).trans e⟩⟩
  · rintro ⟨k, ⟨e⟩⟩
    exact ⟨k, ⟨(isoInduceOfEmbedding f S).symm.trans e⟩⟩

lemma Embedding.isInducedPathSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (S : Set V) : IsInducedPathSet H (f '' S) ↔ IsInducedPathSet G S := by
  constructor
  · rintro ⟨k, hk, ⟨e⟩⟩
    exact ⟨k, hk, ⟨(isoInduceOfEmbedding f S).trans e⟩⟩
  · rintro ⟨k, hk, ⟨e⟩⟩
    exact ⟨k, hk, ⟨(isoInduceOfEmbedding f S).symm.trans e⟩⟩

lemma Embedding.isInducedSPSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (S : Set V) : IsInducedSPSet H (f '' S) ↔ IsInducedSPSet G S :=
  or_congr (Embedding.isInducedStarSet_image_iff f S) (Embedding.isInducedPathSet_image_iff f S)

lemma Iso.isInducedStarSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    IsInducedStarSet H (e '' S) ↔ IsInducedStarSet G S :=
  Embedding.isInducedStarSet_image_iff e.toEmbedding S

lemma Iso.isInducedPathSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    IsInducedPathSet H (e '' S) ↔ IsInducedPathSet G S :=
  Embedding.isInducedPathSet_image_iff e.toEmbedding S

lemma Iso.isInducedSPSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    IsInducedSPSet H (e '' S) ↔ IsInducedSPSet G S :=
  Embedding.isInducedSPSet_image_iff e.toEmbedding S

lemma Iso.isIsometricPathSet_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsIsometricPathSet H (e '' S) ↔ IsIsometricPathSet G S := by
  constructor
  · rintro ⟨x', y', w', hw', hsupp⟩
    let w : G.Walk (e.symm x') (e.symm y') := w'.map e.symm.toHom
    have hw : w.IsGeodesic := by
      rw [Walk.isGeodesic_iff] at hw' ⊢
      have hd : G.dist (e.symm x') (e.symm y') = H.dist x' y' := by
        simp [SimpleGraph.dist, e.symm.edist_eq]
      rw [Walk.length_map, hw', hd]
    refine ⟨e.symm x', e.symm y', w, hw, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, w, Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : u ∈ e '' S := by rw [← hsupp]; exact hu
      obtain ⟨v₀, hv₀, rfl⟩ := hu'
      simpa using hv₀
    · intro hv
      have hev : e v ∈ {z : W | z ∈ w'.support} := hsupp ▸ Set.mem_image_of_mem e hv
      exact ⟨e v, hev, e.symm_apply_apply v⟩
  · rintro ⟨x, y, w, hw, rfl⟩
    refine ⟨e x, e y, w.map e.toHom, ?_, ?_⟩
    · rw [Walk.isGeodesic_iff] at hw ⊢
      have hd : H.dist (e x) (e y) = G.dist x y := by
        simp [SimpleGraph.dist, e.edist_eq]
      rw [Walk.length_map, hw, hd]
    · ext u
      simp [Set.mem_ofPred_eq]

/-- Family $\mathcal{A}_{\mathrm{s}}$ of finite stars $\{K_1\} \cup \{K_{1,n} : n \ge 1\}$. -/
@[expose]
def familyStar : Set FinGraph := {H : FinGraph | ∃ k : ℕ, H = FinGraph.star k}

/-- Family $\mathcal{A}_{\mathrm{p}}$ of finite paths $\{P_n : n \ge 1\}$. -/
@[expose]
def familyPath : Set FinGraph := {H : FinGraph | ∃ k : ℕ, 1 ≤ k ∧ H = FinGraph.path k}

/-- Family $\mathcal{A}_{\mathrm{sp}}$ of finite stars and paths. -/
@[expose]
def familySP : Set FinGraph := familyStar ∪ familyPath

/-- A vertex subset `S` induces a member of a graph family `𝒜` in `G`. -/
@[expose]
def IsInducedFamilySet (G : SimpleGraph V) (𝒜 : Set FinGraph) (S : Set V) : Prop :=
  ∃ H ∈ 𝒜, Nonempty (G.induce S ≃g H.2)

lemma isInducedFamilySet_def (G : SimpleGraph V) (𝒜 : Set FinGraph) (S : Set V) :
    IsInducedFamilySet G 𝒜 S = ∃ H ∈ 𝒜, Nonempty (G.induce S ≃g H.2) := rfl

@[grind =] lemma isInducedFamilySet_iff (G : SimpleGraph V) (𝒜 : Set FinGraph) (S : Set V) :
    IsInducedFamilySet G 𝒜 S ↔ ∃ H ∈ 𝒜, Nonempty (G.induce S ≃g H.2) := Iff.rfl

lemma isInducedFamilySet_familyStar_iff (G : SimpleGraph V) (S : Set V) :
    IsInducedFamilySet G familyStar S ↔ IsInducedStarSet G S := by
  constructor
  · rintro ⟨H, ⟨k, rfl⟩, ⟨e⟩⟩
    exact ⟨k, ⟨e.trans (FinGraph.starIsoOptionStarGraph k)⟩⟩
  · rintro ⟨k, ⟨e⟩⟩
    exact ⟨FinGraph.star k, ⟨k, rfl⟩, ⟨e.trans (FinGraph.starIsoOptionStarGraph k).symm⟩⟩

lemma isInducedFamilySet_familyPath_iff (G : SimpleGraph V) (S : Set V) :
    IsInducedFamilySet G familyPath S ↔ IsInducedPathSet G S := by
  constructor
  · rintro ⟨H, ⟨k, hk, rfl⟩, ⟨e⟩⟩; exact ⟨k, hk, ⟨e⟩⟩
  · rintro ⟨k, hk, ⟨e⟩⟩; exact ⟨FinGraph.path k, ⟨k, hk, rfl⟩, ⟨e⟩⟩

lemma isInducedFamilySet_familySP_iff (G : SimpleGraph V) (S : Set V) :
    IsInducedFamilySet G familySP S ↔ IsInducedSPSet G S := by
  simp only [isInducedFamilySet_iff, familySP, Set.mem_union]
  constructor
  · rintro ⟨H, hH | hH, ⟨e⟩⟩
    · exact Or.inl ((isInducedFamilySet_familyStar_iff G S).mp ⟨H, hH, ⟨e⟩⟩)
    · exact Or.inr ((isInducedFamilySet_familyPath_iff G S).mp ⟨H, hH, ⟨e⟩⟩)
  · rintro (h | h)
    · obtain ⟨H, hH, ⟨e⟩⟩ := (isInducedFamilySet_familyStar_iff G S).mpr h
      exact ⟨H, Or.inl hH, ⟨e⟩⟩
    · obtain ⟨H, hH, ⟨e⟩⟩ := (isInducedFamilySet_familyPath_iff G S).mpr h
      exact ⟨H, Or.inr hH, ⟨e⟩⟩

/-- A finite family `fam : Finset (Set V)` is a **vertex cover** of `V` by sets satisfying `P`
if every `S ∈ fam` satisfies `P` and every vertex `v : V` belongs to some `S ∈ fam`. -/
@[expose]
def IsVertexCoverBy (P : Set V → Prop) (fam : Finset (Set V)) : Prop :=
  (∀ S ∈ fam, P S) ∧ ∀ v : V, ∃ S ∈ fam, v ∈ S

lemma isVertexCoverBy_def (P : Set V → Prop) (fam : Finset (Set V)) :
    IsVertexCoverBy P fam = ((∀ S ∈ fam, P S) ∧ ∀ v : V, ∃ S ∈ fam, v ∈ S) := rfl

@[grind =] lemma isVertexCoverBy_iff (P : Set V → Prop) (fam : Finset (Set V)) :
    IsVertexCoverBy P fam ↔ (∀ S ∈ fam, P S) ∧ ∀ v : V, ∃ S ∈ fam, v ∈ S := Iff.rfl

/-- A finite family `fam : Finset (Set V)` is a **vertex partition** of `V` by sets satisfying `P`
if it is a vertex cover by `P` and its members are pairwise disjoint. -/
@[expose]
def IsVertexPartitionBy (P : Set V → Prop) (fam : Finset (Set V)) : Prop :=
  IsVertexCoverBy P fam ∧ (fam : Set (Set V)).PairwiseDisjoint id

lemma isVertexPartitionBy_def (P : Set V → Prop) (fam : Finset (Set V)) :
    IsVertexPartitionBy P fam =
      (IsVertexCoverBy P fam ∧ (fam : Set (Set V)).PairwiseDisjoint id) := rfl

@[grind =] lemma isVertexPartitionBy_iff (P : Set V → Prop) (fam : Finset (Set V)) :
    IsVertexPartitionBy P fam ↔
      IsVertexCoverBy P fam ∧ (fam : Set (Set V)).PairwiseDisjoint id := Iff.rfl

/-- An **induced `𝒜`-cover** of `G` is a finite family `fam` of subsets of `V`, each inducing a
graph isomorphic to an element of `𝒜`, whose union is `V`. -/
@[expose]
def IsInducedCover (G : SimpleGraph V) (𝒜 : Set FinGraph) (fam : Finset (Set V)) : Prop :=
  (∀ S ∈ fam, IsInducedFamilySet G 𝒜 S) ∧ (⋃ S ∈ fam, S) = Set.univ

lemma isInducedCover_def (G : SimpleGraph V) (𝒜 : Set FinGraph) (fam : Finset (Set V)) :
    IsInducedCover G 𝒜 fam =
      ((∀ S ∈ fam, IsInducedFamilySet G 𝒜 S) ∧ (⋃ S ∈ fam, S) = Set.univ) := rfl

@[grind =] lemma isInducedCover_iff (G : SimpleGraph V) (𝒜 : Set FinGraph)
    (fam : Finset (Set V)) :
    IsInducedCover G 𝒜 fam ↔
      (∀ S ∈ fam, IsInducedFamilySet G 𝒜 S) ∧ (⋃ S ∈ fam, S) = Set.univ := Iff.rfl

/-- An **induced `𝒜`-partition** of `G` is a pairwise disjoint induced `𝒜`-cover of `G`. -/
@[expose]
def IsInducedPartition (G : SimpleGraph V) (𝒜 : Set FinGraph) (fam : Finset (Set V)) : Prop :=
  IsInducedCover G 𝒜 fam ∧ (fam : Set (Set V)).PairwiseDisjoint id

lemma isInducedPartition_def (G : SimpleGraph V) (𝒜 : Set FinGraph) (fam : Finset (Set V)) :
    IsInducedPartition G 𝒜 fam =
      (IsInducedCover G 𝒜 fam ∧ (fam : Set (Set V)).PairwiseDisjoint id) := rfl

@[grind =] lemma isInducedPartition_iff (G : SimpleGraph V) (𝒜 : Set FinGraph)
    (fam : Finset (Set V)) :
    IsInducedPartition G 𝒜 fam ↔
      IsInducedCover G 𝒜 fam ∧ (fam : Set (Set V)).PairwiseDisjoint id := Iff.rfl

lemma isInducedCover_iff_isVertexCoverBy (G : SimpleGraph V) (𝒜 : Set FinGraph)
    (fam : Finset (Set V)) :
    IsInducedCover G 𝒜 fam ↔ IsVertexCoverBy (IsInducedFamilySet G 𝒜) fam := by
  simp [IsInducedCover, isVertexCoverBy_iff, Set.eq_univ_iff_forall]

lemma isInducedPartition_iff_isVertexPartitionBy (G : SimpleGraph V) (𝒜 : Set FinGraph)
    (fam : Finset (Set V)) :
    IsInducedPartition G 𝒜 fam ↔ IsVertexPartitionBy (IsInducedFamilySet G 𝒜) fam := by
  simp [IsInducedPartition, isVertexPartitionBy_iff, isInducedCover_iff_isVertexCoverBy]

lemma isInducedCover_familyStar_iff (G : SimpleGraph V) (fam : Finset (Set V)) :
    IsInducedCover G familyStar fam ↔ IsVertexCoverBy (IsInducedStarSet G) fam := by
  simp [isInducedCover_iff_isVertexCoverBy, isVertexCoverBy_iff, isInducedFamilySet_familyStar_iff]

lemma isInducedCover_familyPath_iff (G : SimpleGraph V) (fam : Finset (Set V)) :
    IsInducedCover G familyPath fam ↔ IsVertexCoverBy (IsInducedPathSet G) fam := by
  simp [isInducedCover_iff_isVertexCoverBy, isVertexCoverBy_iff, isInducedFamilySet_familyPath_iff]

lemma isInducedCover_familySP_iff (G : SimpleGraph V) (fam : Finset (Set V)) :
    IsInducedCover G familySP fam ↔ IsVertexCoverBy (IsInducedSPSet G) fam := by
  simp [isInducedCover_iff_isVertexCoverBy, isVertexCoverBy_iff, isInducedFamilySet_familySP_iff]

lemma isInducedPartition_familyStar_iff (G : SimpleGraph V) (fam : Finset (Set V)) :
    IsInducedPartition G familyStar fam ↔ IsVertexPartitionBy (IsInducedStarSet G) fam := by
  simp [isInducedPartition_iff_isVertexPartitionBy, isVertexPartitionBy_iff, isVertexCoverBy_iff,
    isInducedFamilySet_familyStar_iff]

lemma isInducedPartition_familyPath_iff (G : SimpleGraph V) (fam : Finset (Set V)) :
    IsInducedPartition G familyPath fam ↔ IsVertexPartitionBy (IsInducedPathSet G) fam := by
  simp [isInducedPartition_iff_isVertexPartitionBy, isVertexPartitionBy_iff, isVertexCoverBy_iff,
    isInducedFamilySet_familyPath_iff]

lemma isInducedPartition_familySP_iff (G : SimpleGraph V) (fam : Finset (Set V)) :
    IsInducedPartition G familySP fam ↔ IsVertexPartitionBy (IsInducedSPSet G) fam := by
  simp [isInducedPartition_iff_isVertexPartitionBy, isVertexPartitionBy_iff, isVertexCoverBy_iff,
    isInducedFamilySet_familySP_iff]

/-- Minimum cardinality of a finite vertex cover of `V` by sets satisfying `P`. -/
@[expose]
noncomputable def minVertexCoverCard (P : Set V → Prop) : ℕ :=
  sInf {k : ℕ | ∃ fam : Finset (Set V), fam.card = k ∧ IsVertexCoverBy P fam}

/-- Minimum cardinality of a finite vertex partition of `V` by sets satisfying `P`. -/
@[expose]
noncomputable def minVertexPartitionCard (P : Set V → Prop) : ℕ :=
  sInf {k : ℕ | ∃ fam : Finset (Set V), fam.card = k ∧ IsVertexPartitionBy P fam}

private lemma isVertexPartitionBy_singletons [Finite V] {P : Set V → Prop}
    (hsing : ∀ v : V, P {v}) :
    ∃ fam : Finset (Set V), IsVertexPartitionBy P fam := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine ⟨Finset.univ.image (fun v : V ↦ ({v} : Set V)), ⟨fun S hS ↦ ?_, fun v ↦ ?_⟩, ?_⟩
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hS
    exact hsing v
  · exact ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Set.mem_singleton v⟩
  · intro S hS T hT hne
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hT
    have huv : u ≠ v := fun h ↦ hne (by subst h; rfl)
    exact Set.disjoint_singleton.mpr huv

lemma exists_isVertexCoverBy_card_eq_minVertexCoverCard [Finite V] {P : Set V → Prop}
    (hsing : ∀ v : V, P {v}) :
    ∃ fam : Finset (Set V), fam.card = minVertexCoverCard P ∧ IsVertexCoverBy P fam := by
  obtain ⟨fam, hfam⟩ := isVertexPartitionBy_singletons hsing
  have hne :
      {k : ℕ | ∃ fam' : Finset (Set V), fam'.card = k ∧ IsVertexCoverBy P fam'}.Nonempty :=
    ⟨fam.card, fam, rfl, hfam.1⟩
  exact Nat.sInf_mem hne

lemma exists_isVertexPartitionBy_card_eq_minVertexPartitionCard [Finite V] {P : Set V → Prop}
    (hsing : ∀ v : V, P {v}) :
    ∃ fam : Finset (Set V), fam.card = minVertexPartitionCard P ∧ IsVertexPartitionBy P fam := by
  obtain ⟨fam, hfam⟩ := isVertexPartitionBy_singletons hsing
  have hne :
      {k : ℕ | ∃ fam' : Finset (Set V), fam'.card = k ∧ IsVertexPartitionBy P fam'}.Nonempty :=
    ⟨fam.card, fam, rfl, hfam⟩
  exact Nat.sInf_mem hne

lemma minVertexCoverCard_le_of_isVertexCoverBy {P : Set V → Prop} {fam : Finset (Set V)}
    (h : IsVertexCoverBy P fam) : minVertexCoverCard P ≤ fam.card :=
  Nat.sInf_le ⟨fam, rfl, h⟩

lemma minVertexPartitionCard_le_of_isVertexPartitionBy {P : Set V → Prop} {fam : Finset (Set V)}
    (h : IsVertexPartitionBy P fam) : minVertexPartitionCard P ≤ fam.card :=
  Nat.sInf_le ⟨fam, rfl, h⟩

lemma minVertexCoverCard_le_minVertexPartitionCard [Finite V] {P : Set V → Prop}
    (hsing : ∀ v : V, P {v}) :
    minVertexCoverCard P ≤ minVertexPartitionCard P := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isVertexPartitionBy_card_eq_minVertexPartitionCard hsing
  exact hcard ▸ minVertexCoverCard_le_of_isVertexCoverBy hpart.1

lemma minVertexCoverCard_mono [Finite V] {P Q : Set V → Prop} (hsing : ∀ v : V, Q {v})
    (hPQ : ∀ S, Q S → P S) : minVertexCoverCard P ≤ minVertexCoverCard Q := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isVertexCoverBy_card_eq_minVertexCoverCard hsing
  exact hcard ▸ minVertexCoverCard_le_of_isVertexCoverBy ⟨fun S hS ↦ hPQ S (hcov.1 S hS), hcov.2⟩

lemma minVertexPartitionCard_mono [Finite V] {P Q : Set V → Prop} (hsing : ∀ v : V, Q {v})
    (hPQ : ∀ S, Q S → P S) : minVertexPartitionCard P ≤ minVertexPartitionCard Q := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isVertexPartitionBy_card_eq_minVertexPartitionCard hsing
  exact hcard ▸ minVertexPartitionCard_le_of_isVertexPartitionBy
    ⟨⟨fun S hS ↦ hPQ S (hpart.1.1 S hS), hpart.1.2⟩, hpart.2⟩

lemma minVertexCoverCard_congr {P : Set V → Prop} {Q : Set W → Prop} (e : V ≃ W)
    (he : ∀ S : Set V, Q (e '' S) ↔ P S) :
    minVertexCoverCard P = minVertexCoverCard Q := by
  classical
  have hset :
      {k : ℕ | ∃ fam : Finset (Set V), fam.card = k ∧ IsVertexCoverBy P fam} =
        {k : ℕ | ∃ fam' : Finset (Set W), fam'.card = k ∧ IsVertexCoverBy Q fam'} := by
    ext k
    constructor
    · rintro ⟨fam, rfl, hP, hcov⟩
      refine ⟨fam.image (fun S ↦ e '' S),
        Finset.card_image_of_injective _ (Set.image_injective.mpr e.injective), ?_, ?_⟩
      · intro T hT
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
        exact (he S).mpr (hP S hS)
      · intro w
        obtain ⟨S, hS, hw⟩ := hcov (e.symm w)
        exact ⟨e '' S, Finset.mem_image_of_mem _ hS, e.symm w, hw, e.apply_symm_apply w⟩
    · rintro ⟨fam', rfl, hQ, hcov⟩
      refine ⟨fam'.image (fun T ↦ e.symm '' T),
        Finset.card_image_of_injective _ (Set.image_injective.mpr e.symm.injective), ?_, ?_⟩
      · intro S hS
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
        have himg : e '' (e.symm '' T) = T := by
          ext w
          simp
        rw [← he (e.symm '' T), himg]
        exact hQ T hT
      · intro v
        obtain ⟨T, hT, hv⟩ := hcov (e v)
        exact ⟨e.symm '' T, Finset.mem_image_of_mem _ hT, e v, hv, e.symm_apply_apply v⟩
  simp only [minVertexCoverCard, hset]

lemma minVertexPartitionCard_congr {P : Set V → Prop} {Q : Set W → Prop} (e : V ≃ W)
    (he : ∀ S : Set V, Q (e '' S) ↔ P S) :
    minVertexPartitionCard P = minVertexPartitionCard Q := by
  classical
  have hset :
      {k : ℕ | ∃ fam : Finset (Set V), fam.card = k ∧ IsVertexPartitionBy P fam} =
        {k : ℕ | ∃ fam' : Finset (Set W), fam'.card = k ∧ IsVertexPartitionBy Q fam'} := by
    ext k
    constructor
    · rintro ⟨fam, rfl, ⟨hP, hcov⟩, hdisj⟩
      refine ⟨fam.image (fun S ↦ e '' S),
        Finset.card_image_of_injective _ (Set.image_injective.mpr e.injective), ⟨?_, ?_⟩, ?_⟩
      · intro T hT
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
        exact (he S).mpr (hP S hS)
      · intro w
        obtain ⟨S, hS, hw⟩ := hcov (e.symm w)
        exact ⟨e '' S, Finset.mem_image_of_mem _ hS, e.symm w, hw, e.apply_symm_apply w⟩
      · intro T₁ hT₁ T₂ hT₂ hne
        obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hT₁
        obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hT₂
        exact Set.disjoint_image_of_injective e.injective
          (hdisj hS₁ hS₂ (fun h ↦ hne (by subst h; rfl)))
    · rintro ⟨fam', rfl, ⟨hQ, hcov⟩, hdisj⟩
      refine ⟨fam'.image (fun T ↦ e.symm '' T),
        Finset.card_image_of_injective _ (Set.image_injective.mpr e.symm.injective), ⟨?_, ?_⟩, ?_⟩
      · intro S hS
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
        have himg : e '' (e.symm '' T) = T := by
          ext w
          simp
        rw [← he (e.symm '' T), himg]
        exact hQ T hT
      · intro v
        obtain ⟨T, hT, hv⟩ := hcov (e v)
        exact ⟨e.symm '' T, Finset.mem_image_of_mem _ hT, e v, hv, e.symm_apply_apply v⟩
      · intro S₁ hS₁ S₂ hS₂ hne
        obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hS₁
        obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.mp hS₂
        exact Set.disjoint_image_of_injective e.symm.injective
          (hdisj hT₁ hT₂ (fun h ↦ hne (by subst h; rfl)))
  simp only [minVertexPartitionCard, hset]

section EightInvariants

/-- Induced SP-cover number $\mathrm{inspc}(G)$: minimum cardinality of an induced SP-cover of
`G`. -/
@[expose]
noncomputable def inspc (G : SimpleGraph V) : ℕ := minVertexCoverCard (IsInducedSPSet G)

/-- Induced SP-partition number $\mathrm{inspp}(G)$: minimum cardinality of an induced SP-partition
of `G`. -/
@[expose]
noncomputable def inspp (G : SimpleGraph V) : ℕ := minVertexPartitionCard (IsInducedSPSet G)

/-- Induced star cover number $\mathrm{insc}(G)$: minimum cardinality of an induced star cover of
`G`. -/
@[expose]
noncomputable def insc (G : SimpleGraph V) : ℕ := minVertexCoverCard (IsInducedStarSet G)

/-- Induced star partition number $\mathrm{insp}(G)$: minimum cardinality of an induced star
partition of `G`. -/
@[expose]
noncomputable def insp (G : SimpleGraph V) : ℕ := minVertexPartitionCard (IsInducedStarSet G)

/-- Induced path cover number $\mathrm{inpc}(G)$: minimum cardinality of an induced path cover of
`G`. -/
@[expose]
noncomputable def inpc (G : SimpleGraph V) : ℕ := minVertexCoverCard (IsInducedPathSet G)

/-- Induced path partition number $\mathrm{inpp}(G)$: minimum cardinality of an induced path
partition of `G`. -/
@[expose]
noncomputable def inpp (G : SimpleGraph V) : ℕ := minVertexPartitionCard (IsInducedPathSet G)

/-- Isometric path cover number $\mathrm{ispc}(G)$: minimum cardinality of an isometric path cover
of `G`. -/
@[expose]
noncomputable def ispc (G : SimpleGraph V) : ℕ := minVertexCoverCard (IsIsometricPathSet G)

/-- Isometric path partition number $\mathrm{ispp}(G)$: minimum cardinality of an isometric path
partition of `G`. -/
@[expose]
noncomputable def ispp (G : SimpleGraph V) : ℕ := minVertexPartitionCard (IsIsometricPathSet G)

lemma exists_isInducedSPCover_card_eq_inspc [Finite V] (G : SimpleGraph V) :
    ∃ fam : Finset (Set V), fam.card = inspc G ∧ IsInducedCover G familySP fam := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isVertexCoverBy_card_eq_minVertexCoverCard
    (isInducedSPSet_singleton G)
  exact ⟨fam, hcard, (isInducedCover_familySP_iff G fam).mpr hcov⟩

lemma exists_isInducedSPPartition_card_eq_inspp [Finite V] (G : SimpleGraph V) :
    ∃ fam : Finset (Set V), fam.card = inspp G ∧ IsInducedPartition G familySP fam := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isVertexPartitionBy_card_eq_minVertexPartitionCard
    (isInducedSPSet_singleton G)
  exact ⟨fam, hcard, (isInducedPartition_familySP_iff G fam).mpr hpart⟩

lemma exists_isInducedStarCover_card_eq_insc [Finite V] (G : SimpleGraph V) :
    ∃ fam : Finset (Set V), fam.card = insc G ∧ IsInducedCover G familyStar fam := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isVertexCoverBy_card_eq_minVertexCoverCard
    (isInducedStarSet_singleton G)
  exact ⟨fam, hcard, (isInducedCover_familyStar_iff G fam).mpr hcov⟩

lemma exists_isInducedStarPartition_card_eq_insp [Finite V] (G : SimpleGraph V) :
    ∃ fam : Finset (Set V), fam.card = insp G ∧ IsInducedPartition G familyStar fam := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isVertexPartitionBy_card_eq_minVertexPartitionCard
    (isInducedStarSet_singleton G)
  exact ⟨fam, hcard, (isInducedPartition_familyStar_iff G fam).mpr hpart⟩

lemma exists_isInducedPathCover_card_eq_inpc [Finite V] (G : SimpleGraph V) :
    ∃ fam : Finset (Set V), fam.card = inpc G ∧ IsInducedCover G familyPath fam := by
  obtain ⟨fam, hcard, hcov⟩ := exists_isVertexCoverBy_card_eq_minVertexCoverCard
    (isInducedPathSet_singleton G)
  exact ⟨fam, hcard, (isInducedCover_familyPath_iff G fam).mpr hcov⟩

lemma exists_isInducedPathPartition_card_eq_inpp [Finite V] (G : SimpleGraph V) :
    ∃ fam : Finset (Set V), fam.card = inpp G ∧ IsInducedPartition G familyPath fam := by
  obtain ⟨fam, hcard, hpart⟩ := exists_isVertexPartitionBy_card_eq_minVertexPartitionCard
    (isInducedPathSet_singleton G)
  exact ⟨fam, hcard, (isInducedPartition_familyPath_iff G fam).mpr hpart⟩

lemma exists_isIsometricPathCover_card_eq_ispc [Finite V] (G : SimpleGraph V) :
    ∃ fam : Finset (Set V), fam.card = ispc G ∧ IsVertexCoverBy (IsIsometricPathSet G) fam :=
  exists_isVertexCoverBy_card_eq_minVertexCoverCard (isIsometricPathSet_singleton G)

lemma exists_isIsometricPathPartition_card_eq_ispp [Finite V] (G : SimpleGraph V) :
    ∃ fam : Finset (Set V), fam.card = ispp G ∧ IsVertexPartitionBy (IsIsometricPathSet G) fam :=
  exists_isVertexPartitionBy_card_eq_minVertexPartitionCard (isIsometricPathSet_singleton G)

lemma inspc_le_of_isInducedCover {G : SimpleGraph V} {fam : Finset (Set V)}
    (h : IsInducedCover G familySP fam) : inspc G ≤ fam.card :=
  minVertexCoverCard_le_of_isVertexCoverBy ((isInducedCover_familySP_iff G fam).mp h)

lemma inspp_le_of_isInducedPartition {G : SimpleGraph V} {fam : Finset (Set V)}
    (h : IsInducedPartition G familySP fam) : inspp G ≤ fam.card :=
  minVertexPartitionCard_le_of_isVertexPartitionBy ((isInducedPartition_familySP_iff G fam).mp h)

lemma insc_le_of_isInducedCover {G : SimpleGraph V} {fam : Finset (Set V)}
    (h : IsInducedCover G familyStar fam) : insc G ≤ fam.card :=
  minVertexCoverCard_le_of_isVertexCoverBy ((isInducedCover_familyStar_iff G fam).mp h)

lemma insp_le_of_isInducedPartition {G : SimpleGraph V} {fam : Finset (Set V)}
    (h : IsInducedPartition G familyStar fam) : insp G ≤ fam.card :=
  minVertexPartitionCard_le_of_isVertexPartitionBy ((isInducedPartition_familyStar_iff G fam).mp h)

lemma inpc_le_of_isInducedCover {G : SimpleGraph V} {fam : Finset (Set V)}
    (h : IsInducedCover G familyPath fam) : inpc G ≤ fam.card :=
  minVertexCoverCard_le_of_isVertexCoverBy ((isInducedCover_familyPath_iff G fam).mp h)

lemma inpp_le_of_isInducedPartition {G : SimpleGraph V} {fam : Finset (Set V)}
    (h : IsInducedPartition G familyPath fam) : inpp G ≤ fam.card :=
  minVertexPartitionCard_le_of_isVertexPartitionBy ((isInducedPartition_familyPath_iff G fam).mp h)

lemma ispc_le_of_isVertexCoverBy {G : SimpleGraph V} {fam : Finset (Set V)}
    (h : IsVertexCoverBy (IsIsometricPathSet G) fam) : ispc G ≤ fam.card :=
  minVertexCoverCard_le_of_isVertexCoverBy h

lemma ispp_le_of_isVertexPartitionBy {G : SimpleGraph V} {fam : Finset (Set V)}
    (h : IsVertexPartitionBy (IsIsometricPathSet G) fam) : ispp G ≤ fam.card :=
  minVertexPartitionCard_le_of_isVertexPartitionBy h

lemma Iso.inspc_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : inspc G = inspc H :=
  minVertexCoverCard_congr e.toEquiv (Iso.isInducedSPSet_iff e)

lemma Iso.inspp_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : inspp G = inspp H :=
  minVertexPartitionCard_congr e.toEquiv (Iso.isInducedSPSet_iff e)

lemma Iso.insc_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : insc G = insc H :=
  minVertexCoverCard_congr e.toEquiv (Iso.isInducedStarSet_iff e)

lemma Iso.insp_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : insp G = insp H :=
  minVertexPartitionCard_congr e.toEquiv (Iso.isInducedStarSet_iff e)

lemma Iso.inpc_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : inpc G = inpc H :=
  minVertexCoverCard_congr e.toEquiv (Iso.isInducedPathSet_iff e)

lemma Iso.inpp_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : inpp G = inpp H :=
  minVertexPartitionCard_congr e.toEquiv (Iso.isInducedPathSet_iff e)

lemma Iso.ispc_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : ispc G = ispc H :=
  minVertexCoverCard_congr e.toEquiv (Iso.isIsometricPathSet_iff e)

lemma Iso.ispp_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) : ispp G = ispp H :=
  minVertexPartitionCard_congr e.toEquiv (Iso.isIsometricPathSet_iff e)

end EightInvariants

end CoversAndPartitions

end Papers.arxiv_2205_14466
