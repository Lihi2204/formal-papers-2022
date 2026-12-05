/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Definitions and Structural Graph Constructions for `K_{1,t}`-Minor-Free Q-Index Extrema

This module introduces the paper-specific definitions, minor-freeness criteria, and extremal
graph families for Yanting Zhang and Zhenzhen Lou, *"Maxima of the Q-index: Graphs with no
$K_{1,t}$-minor"* (`arXiv:2202.09569`).

## Main declarations

- `Papers.arxiv_2202_09569.IsStarMinorFree`: predicate asserting that a simple graph contains
  no `K_{1,t}` minor (`completeBipartiteGraph Unit (Fin t)`), with equivalence to `starGraph`.
- `Papers.arxiv_2202_09569.neighborBoundary`: external vertex neighborhood boundary `N_G(C) \ C`,
  giving the exact connected-set boundary characterization of `IsStarMinorFree`.
- `Papers.arxiv_2202_09569.completeMinusEdge`: `K_n - e` on `Fin n`.
- `Papers.arxiv_2202_09569.doublePendantComplete`: `G_n^e` on `Fin n ⊕ Fin 2`.
- `Papers.arxiv_2202_09569.completeMinusMatching`: `K_n \ ⌊n/2⌋ K_{1,1}` on `Fin n`, shown
  `(n - 1)`-regular and `K_{1,n-1}`-minor free for even `n ≥ 4`, and containing a degree-`(n-1)`
  vertex (hence a `K_{1,n-1}`-minor) for odd `n ≥ 3`.
- `Papers.arxiv_2202_09569.completeMinusStarAndMatching`: repaired odd extremal graph
  `K_n \ (K_{1,2} ⊔ ((n - 3) / 2) K_{1,1})` on `Fin n` (`n ≥ 5` odd), proved connected and
  `K_{1,n-1}`-minor free.
- `Papers.arxiv_2202_09569.subdividedCompleteGraph`: `S^{n-t}(K_t)` on `Fin t ⊕ Fin (n - t)`,
  proved connected, `K_{1,t}`-minor free for `t ≥ 3` and `n ≥ t + 1`, and containing
  `completeMinusEdge t` (`n ≥ t + 1`) and `doublePendantComplete t` (`n ≥ t + 2`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `IsStarMinorFree`: `main.tex:70, 91-93`.
- `completeMinusMatching`: `main.tex:129, 295, 342`.
- `completeMinusStarAndMatching`: repaired odd `n = t + 1` extremal graph
  (`README.md#formalization-notes`).
- `completeMinusEdge`: `lem::2.3` (`main.tex:163-168`).
- `doublePendantComplete`: `lem::2.4` (`main.tex:170-175`).
- `subdividedCompleteGraph`: `main.tex:88-89, 130`.

## Formalization Notes

See `README.md#formalization-notes`: for odd `n = t + 1` (`t ≥ 4` even),
`K_n \ ⌊n/2⌋ K_{1,1}` (`completeMinusMatching n`) has a vertex of degree `n - 1 = t` and fails
`IsStarMinorFree (n - 1)`; the sharp extremal graph is `completeMinusStarAndMatching n`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2202_09569

open SimpleGraph

/-! ### 1. `K_{1,t}`-Minor Freeness and Boundary Characterization -/

section StarMinorFree

variable {V : Type*}

/-- A graph `G` is `K_{1,t}`-minor free if it does not contain `completeBipartiteGraph Unit (Fin t)`
as a minor. -/
def IsStarMinorFree (t : ℕ) (G : SimpleGraph V) : Prop :=
  ¬ SimpleGraph.IsMinor (completeBipartiteGraph Unit (Fin t)) G

@[simp]
lemma isStarMinorFree_iff (t : ℕ) (G : SimpleGraph V) :
    IsStarMinorFree t G ↔ ¬ SimpleGraph.IsMinor (completeBipartiteGraph Unit (Fin t)) G :=
  Iff.rfl

lemma isStarMinorFree_def (t : ℕ) (G : SimpleGraph V) :
    IsStarMinorFree t G = ¬ SimpleGraph.IsMinor (completeBipartiteGraph Unit (Fin t)) G :=
  propext (isStarMinorFree_iff t G)

/-- `IsStarMinorFree t G` is equivalent to forbidding `starGraph (none : Option (Fin t))` as a
minor. -/
theorem isStarMinorFree_iff_not_isMinor_starGraph_option (t : ℕ) (G : SimpleGraph V) :
    IsStarMinorFree t G ↔ ¬ SimpleGraph.IsMinor (starGraph (none : Option (Fin t))) G := by
  let e : Option (Fin t) ≃ Unit ⊕ Fin t :=
    ⟨fun x ↦ Option.elim x (Sum.inl ()) Sum.inr,
      Sum.elim (fun _ ↦ (none : Option (Fin t))) some,
      by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩
  let ge : starGraph (none : Option (Fin t)) ≃g completeBipartiteGraph Unit (Fin t) :=
    { toEquiv := e
      map_rel_iff' := by
        rintro (_ | a) (_ | b) <;> simp [e, starGraph_adj, completeBipartiteGraph_adj] }
  rw [isStarMinorFree_iff, Iso.isMinor_congr_left ge]

/-- `IsStarMinorFree t G` is equivalent to forbidding `starGraph (0 : Fin (t + 1))` as a minor. -/
theorem isStarMinorFree_iff_not_isMinor_starGraph_fin (t : ℕ) (G : SimpleGraph V) :
    IsStarMinorFree t G ↔ ¬ SimpleGraph.IsMinor (starGraph (0 : Fin (t + 1))) G := by
  let e : Fin (t + 1) ≃ Option (Fin t) :=
    ⟨Fin.cases none some, fun x ↦ Option.elim x (0 : Fin (t + 1)) Fin.succ,
      by intro i; refine Fin.cases rfl (fun _ ↦ rfl) i,
      by rintro (_ | j) <;> rfl⟩
  let ge : starGraph (0 : Fin (t + 1)) ≃g starGraph (none : Option (Fin t)) :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;>
          simp [e, starGraph_adj, Fin.ext_iff] }
  rw [isStarMinorFree_iff_not_isMinor_starGraph_option, Iso.isMinor_congr_left ge]

/-- Graph isomorphism invariance of `IsStarMinorFree`. -/
theorem Iso.isStarMinorFree_iff {W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (t : ℕ) :
    IsStarMinorFree t G₁ ↔ IsStarMinorFree t G₂ := by
  simp only [Papers.arxiv_2202_09569.isStarMinorFree_iff, SimpleGraph.Iso.isMinor_congr_right e]

/-- Taking a spanning subgraph preserves `IsStarMinorFree`. -/
theorem IsStarMinorFree.of_le {t : ℕ} {H G : SimpleGraph V} (hHG : H ≤ G)
    (hG : IsStarMinorFree t G) : IsStarMinorFree t H :=
  fun hH ↦ hG (hH.trans (IsMinor.of_le hHG))

/-- An injective graph homomorphism reflects `IsStarMinorFree`. -/
theorem IsStarMinorFree.of_hom_injective {W : Type*} {t : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph V} (f : H →g G) (hf : Function.Injective f) (hG : IsStarMinorFree t G) :
    IsStarMinorFree t H :=
  fun hH ↦ hG (hH.trans (IsMinor.of_injective_of_adj hf fun _ _ hadj ↦ f.map_adj hadj))

/-- The external neighbor boundary `N_G(C) \ C` of a vertex subset `C`. -/
def neighborBoundary (G : SimpleGraph V) (C : Set V) : Set V :=
  (⋃ c ∈ C, G.neighborSet c) \ C

@[simp]
lemma mem_neighborBoundary_iff {G : SimpleGraph V} {C : Set V} {v : V} :
    v ∈ neighborBoundary G C ↔ v ∉ C ∧ ∃ c ∈ C, G.Adj c v := by
  simp only [neighborBoundary, Set.mem_sdiff, Set.mem_iUnion, mem_neighborSet, exists_prop]
  exact and_comm

lemma neighborBoundary_def (G : SimpleGraph V) (C : Set V) :
    neighborBoundary G C = (⋃ c ∈ C, G.neighborSet c) \ C := by
  ext v
  simp only [mem_neighborBoundary_iff, Set.mem_sdiff, Set.mem_iUnion, mem_neighborSet, exists_prop]
  exact and_comm

@[simp]
lemma neighborBoundary_singleton (G : SimpleGraph V) (v : V) :
    neighborBoundary G {v} = G.neighborSet v := by
  ext w
  simp only [mem_neighborBoundary_iff, Set.mem_singleton_iff, exists_eq_left, mem_neighborSet]
  exact ⟨And.right, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩

/-- Existence of a `K_{1,t}` minor is equivalent to existence of a nonempty connected vertex subset
`C` and an injective family of `t` vertices in `neighborBoundary G C`. -/
theorem isMinor_star_iff_exists_connected_emb (t : ℕ) (G : SimpleGraph V) :
    SimpleGraph.IsMinor (completeBipartiteGraph Unit (Fin t)) G ↔
      ∃ C : Set V, C.Nonempty ∧ (G.induce C).Connected ∧
        ∃ f : Fin t ↪ V, ∀ i : Fin t, f i ∈ neighborBoundary G C := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨B (.inl ()), hB.nonempty (.inl ()), hB.connected (.inl ()), ?_⟩
    have hwit : ∀ i : Fin t, ∃ y ∈ B (.inr i), ∃ c ∈ B (.inl ()), G.Adj c y := fun i ↦ by
      obtain ⟨c, hc, y, hy, hadj⟩ := hB.exists_adj (show (completeBipartiteGraph Unit (Fin t)).Adj
        (.inl ()) (.inr i) by simp [completeBipartiteGraph_adj])
      exact ⟨y, hy, c, hc, hadj⟩
    let f : Fin t → V := fun i ↦ (hwit i).choose
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      by_contra hne
      have hdisj := hB.disjoint (show (Sum.inr i : Unit ⊕ Fin t) ≠ .inr j from
        fun h ↦ hne (Sum.inr.inj h))
      have hi : f i ∈ B (.inr i) := (hwit i).choose_spec.1
      have hj : f j ∈ B (.inr j) := (hwit j).choose_spec.1
      rw [← hij] at hj
      exact Set.disjoint_left.mp hdisj hi hj
    refine ⟨⟨f, hf_inj⟩, fun i ↦ ?_⟩
    rw [mem_neighborBoundary_iff]
    refine ⟨fun hin ↦ ?_, (hwit i).choose_spec.2⟩
    have hdisj := hB.disjoint (show (Sum.inl () : Unit ⊕ Fin t) ≠ .inr i by simp)
    exact Set.disjoint_left.mp hdisj hin (hwit i).choose_spec.1
  · rintro ⟨C, hCne, hCconn, f, hf⟩
    let B : Unit ⊕ Fin t → Set V := Sum.elim (fun _ ↦ C) (fun i ↦ {f i})
    refine ⟨B, fun u ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
    · rcases u with _ | i
      · exact hCne
      · exact Set.singleton_nonempty (f i)
    · rcases u with _ | i
      · exact hCconn
      · rw [connected_iff]
        refine ⟨?_, ⟨⟨f i, Set.mem_singleton (f i)⟩⟩⟩
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        dsimp [B] at ha hb
        rw [Set.mem_singleton_iff] at ha hb
        subst ha; subst hb
        exact Reachable.refl _
    · intro u v hne
      rcases u with _ | i <;> rcases v with _ | j
      · exact absurd rfl hne
      · exact Set.disjoint_singleton_right.mpr ((mem_neighborBoundary_iff.mp (hf j)).1)
      · exact Set.disjoint_singleton_left.mpr ((mem_neighborBoundary_iff.mp (hf i)).1)
      · exact Set.disjoint_singleton.mpr (f.injective.ne (fun h ↦ hne (congrArg Sum.inr h)))
    · rintro (_ | i) (_ | j) hadj <;>
        simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl,
          Sum.isRight_inr, Bool.false_eq_true, and_self, and_true, true_and, or_self] at hadj
      · obtain ⟨_, c, hc, hcy⟩ := mem_neighborBoundary_iff.mp (hf j)
        exact ⟨c, hc, f j, Set.mem_singleton (f j), hcy⟩
      · obtain ⟨_, c, hc, hcy⟩ := mem_neighborBoundary_iff.mp (hf i)
        exact ⟨f i, Set.mem_singleton (f i), c, hc, hcy.symm⟩

/-- Finite-graph characterization of `IsStarMinorFree`: a finite graph `G` is `K_{1,t}`-minor free
if and only if every nonempty connected induced vertex set `C` satisfies
`(neighborBoundary G C).ncard < t`. -/
theorem isStarMinorFree_iff_forall_connected_ncard_neighborBoundary_lt [Finite V] (t : ℕ)
    (G : SimpleGraph V) :
    IsStarMinorFree t G ↔
      ∀ C : Set V, C.Nonempty → (G.induce C).Connected → (neighborBoundary G C).ncard < t := by
  rw [isStarMinorFree_iff, isMinor_star_iff_exists_connected_emb]
  push Not
  refine forall₃_congr fun C _ _ ↦ ?_
  constructor
  · intro h
    by_contra! hle
    let : Fintype (neighborBoundary G C) := Fintype.ofFinite _
    have hcard : Fintype.card (Fin t) ≤ Fintype.card (neighborBoundary G C) := by
      simpa [Set.ncard_def, Nat.card_eq_fintype_card] using hle
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨i, hi⟩ := h ⟨fun i ↦ (g i).1, Subtype.coe_injective.comp g.injective⟩
    exact hi (g i).2
  · intro hlt f
    by_contra! hmem
    have hsub : Set.range f ⊆ neighborBoundary G C := Set.range_subset_iff.mpr hmem
    have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective f.injective, Nat.card_fin] at hcard
    omega

/-- In a `K_{1,t}`-minor-free finite graph, every nonempty connected vertex subset `C` has
`neighborBoundary G C` of cardinality strictly less than `t`. -/
theorem IsStarMinorFree.ncard_neighborBoundary_lt [Finite V] {t : ℕ} {G : SimpleGraph V}
    (hG : IsStarMinorFree t G) {C : Set V} (hCne : C.Nonempty)
    (hCconn : (G.induce C).Connected) :
    (neighborBoundary G C).ncard < t :=
  (isStarMinorFree_iff_forall_connected_ncard_neighborBoundary_lt t G).mp hG C hCne hCconn

/-- Every vertex of a `K_{1,t}`-minor-free graph has degree strictly less than `t`. -/
theorem IsStarMinorFree.degree_lt [Fintype V] {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsStarMinorFree t G) (v : V) :
    G.degree v < t := by
  have hCconn : (G.induce ({v} : Set V)).Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨⟨v, Set.mem_singleton v⟩⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha; subst hb
    exact Reachable.refl _
  have hlt := hG.ncard_neighborBoundary_lt (Set.singleton_nonempty v) hCconn
  rw [neighborBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
    card_neighborFinset_eq_degree] at hlt
  exact hlt

/-- Every nonempty `K_{1,t}`-minor-free finite graph has maximum degree strictly less than `t`. -/
theorem IsStarMinorFree.maxDegree_lt [Fintype V] [Nonempty V] {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsStarMinorFree t G) :
    G.maxDegree < t := by
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
  have hle : G.maxDegree ≤ G.degree u :=
    G.maxDegree_le_of_forall_degree_le (G.degree u) fun w ↦ hu w (Finset.mem_univ w)
  exact hle.trans_lt (hG.degree_lt u)

/-- Any vertex of degree at least `t` witnesses a `K_{1,t}` minor. -/
theorem not_isStarMinorFree_of_degree_ge [Fintype V] {t : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : t ≤ G.degree v) :
    ¬ IsStarMinorFree t G := fun hG ↦
  Nat.not_lt_of_le hv (hG.degree_lt v)

/-- Double-star bound for `K_{1,t}`-minor-free graphs: for any adjacent pair `u, v`,
`|(N_G(u) ∪ N_G(v)) \ {u, v}| < t`, equivalently
`#(G.neighborFinset u ∪ G.neighborFinset v) ≤ t + 1`. -/
theorem IsStarMinorFree.card_union_neighborFinset_le_add_one [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsStarMinorFree t G)
    {u v : V} (huv : G.Adj u v) :
    (G.neighborFinset u ∪ G.neighborFinset v).card ≤ t + 1 := by
  let C : Set V := {u, v}
  have hCconn : (G.induce C).Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨⟨u, Set.mem_insert u {v}⟩⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hadj : (G.induce C).Adj ⟨u, Set.mem_insert u {v}⟩ ⟨v, Set.mem_insert_of_mem u rfl⟩ := huv
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Reachable.refl _
    · exact hadj.reachable
    · exact hadj.symm.reachable
    · exact Reachable.refl _
  have hlt := hG.ncard_neighborBoundary_lt ⟨u, Set.mem_insert u {v}⟩ hCconn
  let S : Finset V := G.neighborFinset u ∪ G.neighborFinset v
  have hbound : (neighborBoundary G C : Set V) = (S \ {u, v} : Finset V) := by
    ext w
    simp only [mem_neighborBoundary_iff, C, Set.mem_insert_iff, Set.mem_singleton_iff,
      exists_eq_or_imp, exists_eq_left, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_union,
      mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, S]
    tauto
  rw [hbound, Set.ncard_coe_finset] at hlt
  have hsub : ({u, v} : Finset V) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hxu | hxv
    · rw [hxu]; exact Finset.mem_union_right _ ((G.mem_neighborFinset v u).mpr huv.symm)
    · rw [hxv]; exact Finset.mem_union_left _ ((G.mem_neighborFinset u v).mpr huv)
  have hcard_uv : ({u, v} : Finset V).card = 2 := Finset.card_pair (G.ne_of_adj huv)
  have hpart := Finset.card_sdiff_add_card_eq_card hsub
  dsimp [S] at hpart hlt
  omega

/-- Any graph on at most `t` vertices is `K_{1,t}`-minor free. -/
theorem isStarMinorFree_of_card_le [Fintype V] {t : ℕ} (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ t) :
    IsStarMinorFree t G := fun hminor ↦ by
  have hle := hminor.card_le
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hle
  omega

/-- Any graph on `t + 1` vertices with maximum degree strictly less than `t` is `K_{1,t}`-minor
free. -/
theorem isStarMinorFree_of_card_eq_add_one_of_forall_degree_lt [Fintype V] {t : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = t + 1)
    (hdeg : ∀ v : V, G.degree v < t) :
    IsStarMinorFree t G := by
  rw [isStarMinorFree_iff_forall_connected_ncard_neighborBoundary_lt]
  intro C hCne hCconn
  by_cases hC1 : C.ncard = 1
  · obtain ⟨v, hv⟩ := Set.ncard_eq_one.mp hC1
    subst hv
    rw [neighborBoundary_singleton, ← coe_neighborFinset, Set.ncard_coe_finset,
      card_neighborFinset_eq_degree]
    exact hdeg v
  · have hC_ge1 : 1 ≤ C.ncard := (Set.ncard_pos (Set.toFinite C)).mpr hCne
    have hC_ge2 : 2 ≤ C.ncard := by omega
    have hdisj : Disjoint (neighborBoundary G C) C := disjoint_sdiff_self_left
    have hunion : (neighborBoundary G C ∪ C).ncard ≤ Fintype.card V := by
      have := Set.ncard_le_ncard (Set.subset_univ (neighborBoundary G C ∪ C)) Set.finite_univ
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using this
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)] at hunion
    omega

end StarMinorFree

/-! ### 2. Concrete Graph Families -/

section ConcreteGraphs

/-- `K_n - e`: complete graph on `Fin n` with the single edge `s(0, 1)` removed. -/
def completeMinusEdge (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))
  symm := ⟨by
    rintro i j ⟨hne, h⟩
    exact ⟨hne.symm, fun h' ↦ h (by tauto)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma completeMinusEdge_adj {n : ℕ} {i j : Fin n} :
    (completeMinusEdge n).Adj i j ↔
      i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) :=
  Iff.rfl

lemma completeMinusEdge_def (n : ℕ) :
    (completeMinusEdge n).Adj = fun i j ↦
      i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)) := by
  funext i j
  exact propext completeMinusEdge_adj

instance instDecidableRelCompleteMinusEdge (n : ℕ) : DecidableRel (completeMinusEdge n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    (i ≠ j ∧ ¬ ((i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0))))

/-- For `n ≥ 3`, `completeMinusEdge n` (`K_n - e`) is connected. -/
theorem connected_completeMinusEdge {n : ℕ} (hn : 3 ≤ n) :
    (completeMinusEdge n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [connected_iff]
  refine ⟨fun i j ↦ ?_, inferInstance⟩
  by_cases hij : (completeMinusEdge n).Adj i j
  · exact hij.reachable
  · let c : Fin n := ⟨2, by omega⟩
    have hic : (completeMinusEdge n).Adj i c ∨ i = c := by
      by_cases h : i = c
      · exact Or.inr h
      · exact Or.inl ⟨h, by simp [c]⟩
    have hcj : (completeMinusEdge n).Adj c j ∨ j = c := by
      by_cases h : j = c
      · exact Or.inr h
      · exact Or.inl ⟨Ne.symm h, by simp [c]⟩
    rcases hic with hic | rfl <;> rcases hcj with hcj | rfl
    · exact hic.reachable.trans hcj.reachable
    · exact hic.reachable
    · exact hcj.reachable
    · exact Reachable.refl _

/-- Degree of a vertex in `completeMinusEdge n` (`K_n - e`) for `n ≥ 2`. -/
theorem degree_completeMinusEdge {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (completeMinusEdge n).degree i = if i.val < 2 then n - 2 else n - 1 := by
  rw [← card_neighborFinset_eq_degree]
  split_ifs with hi
  · let p : Fin n := ⟨1 - i.val, by omega⟩
    have hset : (completeMinusEdge n).neighborFinset i = (Finset.univ.erase i).erase p := by
      ext j
      simp only [mem_neighborFinset, completeMinusEdge_adj, Finset.mem_erase, Finset.mem_univ,
        and_true, ne_eq, Fin.ext_iff, p]
      omega
    have hp_mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr
      ⟨Fin.ext_iff.not.mpr (by simp [p]; omega), Finset.mem_univ _⟩
    rw [hset, Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  · have hset : (completeMinusEdge n).neighborFinset i = Finset.univ.erase i := by
      ext j
      simp only [mem_neighborFinset, completeMinusEdge_adj, Finset.mem_erase, Finset.mem_univ,
        and_true]
      exact ⟨fun h ↦ h.1.symm, fun hne ↦ ⟨hne.symm, by omega⟩⟩
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]

/-- `G_n^e`: graph obtained from `K_n - e` on `Fin n` by attaching pendant leaves `.inr 0` at
`.inl 0` and `.inr 1` at `.inl 1`. -/
def doublePendantComplete (n : ℕ) : SimpleGraph (Fin n ⊕ Fin 2) where
  Adj x y := match x, y with
    | .inl i, .inl j => (completeMinusEdge n).Adj i j
    | .inl i, .inr k => i.val = k.val
    | .inr k, .inl j => j.val = k.val
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | k) (j | l) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | k) h
    · exact (completeMinusEdge n).loopless.irrefl i h
    · exact h⟩

@[simp]
lemma doublePendantComplete_adj_inl_inl {n : ℕ} {i j : Fin n} :
    (doublePendantComplete n).Adj (.inl i) (.inl j) ↔ (completeMinusEdge n).Adj i j :=
  Iff.rfl

@[simp]
lemma doublePendantComplete_adj_inl_inr {n : ℕ} {i : Fin n} {k : Fin 2} :
    (doublePendantComplete n).Adj (.inl i) (.inr k) ↔ i.val = k.val :=
  Iff.rfl

@[simp]
lemma doublePendantComplete_adj_inr_inl {n : ℕ} {k : Fin 2} {j : Fin n} :
    (doublePendantComplete n).Adj (.inr k) (.inl j) ↔ j.val = k.val :=
  Iff.rfl

@[simp]
lemma doublePendantComplete_adj_inr_inr {n : ℕ} {k l : Fin 2} :
    ¬ (doublePendantComplete n).Adj (.inr k) (.inr l) :=
  id

lemma doublePendantComplete_def (n : ℕ) :
    (doublePendantComplete n).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (completeMinusEdge n).Adj i j
      | .inl i, .inr k => i.val = k.val
      | .inr k, .inl j => j.val = k.val
      | .inr _, .inr _ => False := by
  funext x y
  rcases x with i | k <;> rcases y with j | l <;> simp

instance instDecidableRelDoublePendantComplete (n : ℕ) :
    DecidableRel (doublePendantComplete n).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((completeMinusEdge n).Adj i j))
  | .inl i, .inr k => inferInstanceAs (Decidable (i.val = k.val))
  | .inr k, .inl j => inferInstanceAs (Decidable (j.val = k.val))
  | .inr _, .inr _ => Decidable.isFalse doublePendantComplete_adj_inr_inr

/-- For `n ≥ 3`, `doublePendantComplete n` (`G_n^e`) is connected. -/
theorem connected_doublePendantComplete {n : ℕ} (hn : 3 ≤ n) :
    (doublePendantComplete n).Connected := by
  have : Nonempty (Fin n ⊕ Fin 2) := ⟨.inr 0⟩
  rw [connected_iff]
  refine ⟨?_, inferInstance⟩
  have hinl : ∀ i j : Fin n, (doublePendantComplete n).Reachable (.inl i) (.inl j) := fun i j ↦
    ((connected_completeMinusEdge hn).preconnected i j).map
      ⟨Sum.inl, fun {a b} hab ↦ hab⟩
  have htoInl : ∀ k : Fin 2, ∃ i : Fin n,
      (doublePendantComplete n).Reachable (.inr k) (.inl i) := fun k ↦
    ⟨⟨k.val, by omega⟩, Adj.reachable (doublePendantComplete_adj_inr_inl.mpr rfl)⟩
  rintro (i | k) (j | l)
  · exact hinl i j
  · obtain ⟨j₀, hj₀⟩ := htoInl l
    exact (hinl i j₀).trans hj₀.symm
  · obtain ⟨i₀, hi₀⟩ := htoInl k
    exact hi₀.trans (hinl i₀ j)
  · obtain ⟨i₀, hi₀⟩ := htoInl k
    obtain ⟨j₀, hj₀⟩ := htoInl l
    exact hi₀.trans ((hinl i₀ j₀).trans hj₀.symm)

/-- `K_n \ ⌊n/2⌋ K_{1,1}`: complete graph on `Fin n` minus `⌊n/2⌋` independent edges
`{2k, 2k+1}` (`2k + 1 < n`). -/
def completeMinusMatching (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬ ((i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1))
  symm := ⟨by
    rintro i j ⟨hne, h⟩
    exact ⟨hne.symm, fun h' ↦ h (by tauto)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma completeMinusMatching_adj {n : ℕ} {i j : Fin n} :
    (completeMinusMatching n).Adj i j ↔
      i ≠ j ∧ ¬ ((i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1)) :=
  Iff.rfl

lemma completeMinusMatching_def (n : ℕ) :
    (completeMinusMatching n).Adj = fun i j ↦
      i ≠ j ∧ ¬ ((i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1)) := by
  funext i j
  exact propext completeMinusMatching_adj

instance instDecidableRelCompleteMinusMatching (n : ℕ) :
    DecidableRel (completeMinusMatching n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    (i ≠ j ∧ ¬ ((i.val % 2 = 0 ∧ j.val = i.val + 1) ∨ (j.val % 2 = 0 ∧ i.val = j.val + 1))))

/-- For even `n ≥ 2`, `completeMinusMatching n` is `(n - 2)`-regular. -/
theorem isRegularOfDegree_completeMinusMatching {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (completeMinusMatching n).IsRegularOfDegree (n - 2) := by
  intro i
  rw [← card_neighborFinset_eq_degree]
  obtain ⟨m, rfl⟩ := heven
  by_cases hi2 : i.val % 2 = 0
  · let p : Fin (m + m) := ⟨i.val + 1, by omega⟩
    have hne : p ≠ i := Fin.ext_iff.not.mpr (by dsimp [p]; omega)
    have hset : (completeMinusMatching (m + m)).neighborFinset i =
        (Finset.univ.erase i).erase p := by
      ext j
      simp only [mem_neighborFinset, completeMinusMatching_adj, Finset.mem_erase, Finset.mem_univ,
        and_true, ne_eq, Fin.ext_iff, p]
      omega
    have hp_mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [hset, Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega
  · let p : Fin (m + m) := ⟨i.val - 1, by omega⟩
    have hne : p ≠ i := Fin.ext_iff.not.mpr (by dsimp [p]; omega)
    have hset : (completeMinusMatching (m + m)).neighborFinset i =
        (Finset.univ.erase i).erase p := by
      ext j
      simp only [mem_neighborFinset, completeMinusMatching_adj, Finset.mem_erase, Finset.mem_univ,
        and_true, ne_eq, Fin.ext_iff, p]
      omega
    have hp_mem : p ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [hset, Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    omega

/-- For `n ≥ 4`, `completeMinusMatching n` is connected. -/
theorem connected_completeMinusMatching {n : ℕ} (hn : 4 ≤ n) :
    (completeMinusMatching n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [connected_iff]
  refine ⟨fun i j ↦ ?_, inferInstance⟩
  by_cases hij : (completeMinusMatching n).Adj i j
  · exact hij.reachable
  · by_cases hij_eq : i = j
    · subst hij_eq; exact Reachable.refl _
    · have hc_exists : ∃ c : Fin n, c ≠ i ∧ c ≠ j ∧
          (completeMinusMatching n).Adj i c ∧ (completeMinusMatching n).Adj c j := by
        let c0 : Fin n := ⟨0, by omega⟩
        let c2 : Fin n := ⟨2, by omega⟩
        let c3 : Fin n := ⟨3, by omega⟩
        by_cases h0 : (completeMinusMatching n).Adj i c0 ∧
            (completeMinusMatching n).Adj c0 j
        · exact ⟨c0, fun h ↦ by subst h; exact (completeMinusMatching n).loopless.irrefl _ h0.1,
            fun h ↦ by subst h; exact (completeMinusMatching n).loopless.irrefl _ h0.2, h0⟩
        · by_cases h2 : (completeMinusMatching n).Adj i c2 ∧
              (completeMinusMatching n).Adj c2 j
          · exact ⟨c2,
              fun h ↦ by subst h; exact (completeMinusMatching n).loopless.irrefl _ h2.1,
              fun h ↦ by subst h; exact (completeMinusMatching n).loopless.irrefl _ h2.2, h2⟩
          · have hpair : (i.val % 2 = 0 ∧ j.val = i.val + 1) ∨
                (j.val % 2 = 0 ∧ i.val = j.val + 1) := by
              by_contra hnot
              exact hij ⟨hij_eq, hnot⟩
            have hc3 : (completeMinusMatching n).Adj i c3 ∧
                (completeMinusMatching n).Adj c3 j := by
              simp only [completeMinusMatching_adj, ne_eq, Fin.ext_iff, c0, c2, c3] at h0 h2 ⊢
              omega
            exact ⟨c3,
              fun h ↦ by subst h; exact (completeMinusMatching n).loopless.irrefl _ hc3.1,
              fun h ↦ by subst h; exact (completeMinusMatching n).loopless.irrefl _ hc3.2, hc3⟩
      obtain ⟨c, _, _, hic, hcj⟩ := hc_exists
      exact hic.reachable.trans hcj.reachable

/-- For even `n = t + 1 ≥ 4`, `completeMinusMatching n` is `K_{1,t}`-minor free (`t = n - 1`). -/
theorem isStarMinorFree_completeMinusMatching_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    IsStarMinorFree (n - 1) (completeMinusMatching n) := by
  refine isStarMinorFree_of_card_eq_add_one_of_forall_degree_lt _ ?_ fun v ↦ ?_
  · rw [Fintype.card_fin]; omega
  · rw [isRegularOfDegree_completeMinusMatching (by omega) heven v]
    omega

/-- For odd `n = t + 1 ≥ 3`, vertex `n - 1` of `completeMinusMatching n` has degree `n - 1 = t`, so
`completeMinusMatching n` contains a `K_{1,t}` subgraph/minor and is NOT `K_{1,t}`-minor free. -/
theorem not_isStarMinorFree_completeMinusMatching_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ IsStarMinorFree (n - 1) (completeMinusMatching n) := by
  let v : Fin n := ⟨n - 1, by omega⟩
  refine not_isStarMinorFree_of_degree_ge (v := v) ?_
  rw [← card_neighborFinset_eq_degree]
  have hset : (completeMinusMatching n).neighborFinset v = Finset.univ.erase v := by
    ext j
    simp only [mem_neighborFinset, completeMinusMatching_adj, Finset.mem_erase, Finset.mem_univ,
      and_true, v]
    obtain ⟨m, rfl⟩ := hodd
    omega
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

/-- Repaired odd `n = t + 1` extremal graph `K_n \ (K_{1,2} ⊔ ((n - 3) / 2) K_{1,1})` on `Fin n`
for odd `n ≥ 5`: removes the `K_{1,2}` edges `{n - 1, n - 2}` and `{n - 1, n - 3}`, together with
the matching `{2k, 2k + 1}` on `{0, ..., n - 4}`. -/
def completeMinusStarAndMatching (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j :=
    i ≠ j ∧
      ¬ ((i.val = n - 1 ∧ (j.val = n - 2 ∨ j.val = n - 3)) ∨
         (j.val = n - 1 ∧ (i.val = n - 2 ∨ i.val = n - 3))) ∧
      ¬ ((i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ j.val < n - 3) ∨
         (j.val % 2 = 0 ∧ i.val = j.val + 1 ∧ i.val < n - 3))
  symm := ⟨by
    rintro i j ⟨hne, hstar, hmatch⟩
    exact ⟨hne.symm, fun h' ↦ hstar (by tauto), fun h' ↦ hmatch (by tauto)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma completeMinusStarAndMatching_adj {n : ℕ} {i j : Fin n} :
    (completeMinusStarAndMatching n).Adj i j ↔
      i ≠ j ∧
        ¬ ((i.val = n - 1 ∧ (j.val = n - 2 ∨ j.val = n - 3)) ∨
           (j.val = n - 1 ∧ (i.val = n - 2 ∨ i.val = n - 3))) ∧
        ¬ ((i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ j.val < n - 3) ∨
           (j.val % 2 = 0 ∧ i.val = j.val + 1 ∧ i.val < n - 3)) :=
  Iff.rfl

lemma completeMinusStarAndMatching_def (n : ℕ) :
    (completeMinusStarAndMatching n).Adj = fun i j ↦
      i ≠ j ∧
        ¬ ((i.val = n - 1 ∧ (j.val = n - 2 ∨ j.val = n - 3)) ∨
           (j.val = n - 1 ∧ (i.val = n - 2 ∨ i.val = n - 3))) ∧
        ¬ ((i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ j.val < n - 3) ∨
           (j.val % 2 = 0 ∧ i.val = j.val + 1 ∧ i.val < n - 3)) := by
  funext i j
  exact propext completeMinusStarAndMatching_adj

instance instDecidableRelCompleteMinusStarAndMatching (n : ℕ) :
    DecidableRel (completeMinusStarAndMatching n).Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    (i ≠ j ∧
      ¬ ((i.val = n - 1 ∧ (j.val = n - 2 ∨ j.val = n - 3)) ∨
         (j.val = n - 1 ∧ (i.val = n - 2 ∨ i.val = n - 3))) ∧
      ¬ ((i.val % 2 = 0 ∧ j.val = i.val + 1 ∧ j.val < n - 3) ∨
         (j.val % 2 = 0 ∧ i.val = j.val + 1 ∧ i.val < n - 3))))

/-- Vertex degrees of `completeMinusStarAndMatching n` for odd `n ≥ 5`: `n - 3` at `n - 1` and
`n - 2` at all other vertices. -/
theorem degree_completeMinusStarAndMatching {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) (i : Fin n) :
    (completeMinusStarAndMatching n).degree i = if i.val = n - 1 then n - 3 else n - 2 := by
  rw [← card_neighborFinset_eq_degree]
  split_ifs with hi
  · let a : Fin n := ⟨n - 2, by omega⟩
    let b : Fin n := ⟨n - 3, by omega⟩
    have hset : (completeMinusStarAndMatching n).neighborFinset i =
        ((Finset.univ.erase i).erase a).erase b := by
      ext j
      simp only [mem_neighborFinset, completeMinusStarAndMatching_adj, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, a, b]
      omega
    have hab : b ≠ a := Fin.ext_iff.not.mpr (by dsimp [a, b]; omega)
    have hbi : b ≠ i := Fin.ext_iff.not.mpr (by dsimp [b]; omega)
    have hai : a ≠ i := Fin.ext_iff.not.mpr (by dsimp [a]; omega)
    rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab,
      Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  · obtain ⟨m, rfl⟩ := hodd
    by_cases hi_lt : i.val < 2 * m + 1 - 3
    · by_cases hi2 : i.val % 2 = 0
      · let p : Fin (2 * m + 1) := ⟨i.val + 1, by omega⟩
        have hpi : p ≠ i := Fin.ext_iff.not.mpr (by dsimp [p]; omega)
        have hset : (completeMinusStarAndMatching (2 * m + 1)).neighborFinset i =
            (Finset.univ.erase i).erase p := by
          ext j
          simp only [mem_neighborFinset, completeMinusStarAndMatching_adj, Finset.mem_erase,
            Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, p]
          omega
        rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · let p : Fin (2 * m + 1) := ⟨i.val - 1, by omega⟩
        have hpi : p ≠ i := Fin.ext_iff.not.mpr (by dsimp [p]; omega)
        have hset : (completeMinusStarAndMatching (2 * m + 1)).neighborFinset i =
            (Finset.univ.erase i).erase p := by
          ext j
          simp only [mem_neighborFinset, completeMinusStarAndMatching_adj, Finset.mem_erase,
            Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, p]
          omega
        rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
    · let p : Fin (2 * m + 1) := ⟨2 * m + 1 - 1, by omega⟩
      have hpi : p ≠ i := Fin.ext_iff.not.mpr (by dsimp [p]; omega)
      have hset : (completeMinusStarAndMatching (2 * m + 1)).neighborFinset i =
          (Finset.univ.erase i).erase p := by
        ext j
        simp only [mem_neighborFinset, completeMinusStarAndMatching_adj, Finset.mem_erase,
          Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, p]
        omega
      rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega

/-- For odd `n ≥ 5`, `completeMinusStarAndMatching n` is connected and non-regular. -/
theorem connected_completeMinusStarAndMatching {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    (completeMinusStarAndMatching n).Connected ∧ ¬ (completeMinusStarAndMatching n).IsRegular := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · rw [connected_iff]
    refine ⟨fun i j ↦ ?_, inferInstance⟩
    let w : Fin n := ⟨n - 1, by omega⟩
    let v0 : Fin n := ⟨0, by omega⟩
    have hv0_adj_w : (completeMinusStarAndMatching n).Adj v0 w := by
      simp only [completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff, v0, w]
      omega
    have hto_v0_or_w : ∀ x : Fin n,
        (completeMinusStarAndMatching n).Reachable x v0 := fun x ↦ by
      by_cases hxw : x.val = n - 1
      · have hx : x = w := Fin.ext hxw
        rw [hx]
        exact hv0_adj_w.symm.reachable
      · by_cases hx1 : x.val = 1
        · let u2 : Fin n := ⟨n - 2, by omega⟩
          have hx_u2 : (completeMinusStarAndMatching n).Adj x u2 := by
            simp only [completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff, u2]
            omega
          have hu2_v0 : (completeMinusStarAndMatching n).Adj u2 v0 := by
            simp only [completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff, u2, v0]
            omega
          exact hx_u2.reachable.trans hu2_v0.reachable
        · by_cases hx0 : x.val = 0
          · have hx : x = v0 := Fin.ext hx0
            rw [hx]
          · have hx_v0 : (completeMinusStarAndMatching n).Adj x v0 := by
              simp only [completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff, v0]
              omega
            exact hx_v0.reachable
    exact (hto_v0_or_w i).trans (hto_v0_or_w j).symm
  · have h0 := degree_completeMinusStarAndMatching hn hodd ⟨0, by omega⟩
    have hw := degree_completeMinusStarAndMatching hn hodd ⟨n - 1, by omega⟩
    have h0' : (completeMinusStarAndMatching n).degree ⟨0, by omega⟩ = d := hd _
    have hw' : (completeMinusStarAndMatching n).degree ⟨n - 1, by omega⟩ = d := hd _
    simp only [Nat.ne_of_lt (by omega : 0 < n - 1), ↓reduceIte] at h0 hw
    omega

/-- For odd `n = t + 1 ≥ 5`, `completeMinusStarAndMatching n` is `K_{1,t}`-minor free (`t = n - 1`).
-/
theorem isStarMinorFree_completeMinusStarAndMatching {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    IsStarMinorFree (n - 1) (completeMinusStarAndMatching n) := by
  refine isStarMinorFree_of_card_eq_add_one_of_forall_degree_lt _ ?_ fun v ↦ ?_
  · rw [Fintype.card_fin]; omega
  · rw [degree_completeMinusStarAndMatching hn hodd v]
    split_ifs <;> omega

/-- `S^{n-t}(K_t)`: the graph obtained from `K_t` on `Fin t` (`t ≥ 3`) by subdividing the single
edge `{0, 1}` `n - t` times (`n ≥ t + 1`), realized on `Fin t ⊕ Fin (n - t)`. -/
def subdividedCompleteGraph (t n : ℕ) : SimpleGraph (Fin t ⊕ Fin (n - t)) where
  Adj x y := match x, y with
    | .inl i, .inl j => (completeMinusEdge t).Adj i j
    | .inr a, .inr b => a.val + 1 = b.val ∨ b.val + 1 = a.val
    | .inl i, .inr a => (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = n - t)
    | .inr a, .inl i => (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = n - t)
  symm := ⟨by
    rintro (i | a) (j | b) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | a) h
    · exact (completeMinusEdge t).loopless.irrefl i h
    · omega⟩

@[simp]
lemma subdividedCompleteGraph_adj_inl_inl {t n : ℕ} {i j : Fin t} :
    (subdividedCompleteGraph t n).Adj (.inl i) (.inl j) ↔ (completeMinusEdge t).Adj i j :=
  Iff.rfl

@[simp]
lemma subdividedCompleteGraph_adj_inr_inr {t n : ℕ} {a b : Fin (n - t)} :
    (subdividedCompleteGraph t n).Adj (.inr a) (.inr b) ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val :=
  Iff.rfl

@[simp]
lemma subdividedCompleteGraph_adj_inl_inr {t n : ℕ} {i : Fin t} {a : Fin (n - t)} :
    (subdividedCompleteGraph t n).Adj (.inl i) (.inr a) ↔
      (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = n - t) :=
  Iff.rfl

@[simp]
lemma subdividedCompleteGraph_adj_inr_inl {t n : ℕ} {a : Fin (n - t)} {i : Fin t} :
    (subdividedCompleteGraph t n).Adj (.inr a) (.inl i) ↔
      (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = n - t) :=
  Iff.rfl

lemma subdividedCompleteGraph_def (t n : ℕ) :
    (subdividedCompleteGraph t n).Adj = fun x y ↦ match x, y with
      | .inl i, .inl j => (completeMinusEdge t).Adj i j
      | .inr a, .inr b => a.val + 1 = b.val ∨ b.val + 1 = a.val
      | .inl i, .inr a => (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = n - t)
      | .inr a, .inl i => (i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = n - t) := by
  funext x y
  rcases x with i | a <;> rcases y with j | b <;> simp

instance instDecidableRelSubdividedCompleteGraph (t n : ℕ) :
    DecidableRel (subdividedCompleteGraph t n).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((completeMinusEdge t).Adj i j))
  | .inr a, .inr b => inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))
  | .inl i, .inr a => inferInstanceAs
      (Decidable ((i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = n - t)))
  | .inr a, .inl i => inferInstanceAs
      (Decidable ((i.val = 0 ∧ a.val = 0) ∨ (i.val = 1 ∧ a.val + 1 = n - t)))

/-- For `t ≥ 3`, `subdividedCompleteGraph t n` (`S^{n-t}(K_t)`) is connected. -/
theorem connected_subdividedCompleteGraph {t n : ℕ} (ht : 3 ≤ t) :
    (subdividedCompleteGraph t n).Connected := by
  have : Nonempty (Fin t ⊕ Fin (n - t)) := ⟨.inl ⟨0, by omega⟩⟩
  rw [connected_iff]
  refine ⟨?_, inferInstance⟩
  have hinl : ∀ i j : Fin t, (subdividedCompleteGraph t n).Reachable (.inl i) (.inl j) :=
    fun i j ↦ ((connected_completeMinusEdge ht).preconnected i j).map
      ⟨Sum.inl, fun {a b} hab ↦ hab⟩
  have hinr : ∀ a : Fin (n - t),
      (subdividedCompleteGraph t n).Reachable (.inr a) (.inl ⟨0, by omega⟩) := by
    intro a
    induction ha : a.val using Nat.strongRecOn generalizing a with
    | ind k ih =>
      rcases k with _ | k'
      · exact Adj.reachable (subdividedCompleteGraph_adj_inr_inl.mpr (Or.inl ⟨rfl, ha⟩))
      · let a' : Fin (n - t) := ⟨k', by omega⟩
        have hadj : (subdividedCompleteGraph t n).Adj (.inr a) (.inr a') :=
          subdividedCompleteGraph_adj_inr_inr.mpr (Or.inr (by simp [a', ha]))
        exact hadj.reachable.trans (ih k' (by omega) a' rfl)
  rintro (i | a) (j | b)
  · exact hinl i j
  · exact (hinl i ⟨0, by omega⟩).trans (hinr b).symm
  · exact (hinr a).trans (hinl ⟨0, by omega⟩ j)
  · exact (hinr a).trans (hinr b).symm

/-- Canonical injective homomorphism from `K_t - e` (`completeMinusEdge t`) into `S^{n-t}(K_t)`
(`subdividedCompleteGraph t n`) for `n ≥ t + 1`. -/
def completeMinusEdgeToSubdividedHom (t n : ℕ) :
    completeMinusEdge t →g subdividedCompleteGraph t n where
  toFun := Sum.inl
  map_rel' h := h

theorem injective_completeMinusEdgeToSubdividedHom (t n : ℕ) :
    Function.Injective (completeMinusEdgeToSubdividedHom t n) :=
  Sum.inl_injective

theorem not_surjective_completeMinusEdgeToSubdividedHom {t n : ℕ} (hn : t + 1 ≤ n) :
    ¬ Function.Surjective (completeMinusEdgeToSubdividedHom t n) := fun hsurj ↦ by
  obtain ⟨x, hx⟩ := hsurj (.inr ⟨0, by omega⟩)
  cases hx

/-- Canonical injective homomorphism from `G_t^e` (`doublePendantComplete t`) into `S^{n-t}(K_t)`
(`subdividedCompleteGraph t n`) for `t ≥ 3` and `n ≥ t + 2`. -/
def doublePendantToSubdividedHom {t n : ℕ} (hn : t + 2 ≤ n) :
    doublePendantComplete t →g subdividedCompleteGraph t n where
  toFun := Sum.elim Sum.inl (fun k ↦ if k.val = 0 then .inr ⟨0, by omega⟩
    else .inr ⟨n - t - 1, by omega⟩)
  map_rel' := by
    rintro (i | k) (j | l) h
    · exact h
    · simp only [doublePendantComplete_adj_inl_inr] at h
      simp only [Sum.elim_inl, Sum.elim_inr]
      fin_cases l <;> simp only [↓reduceIte, Nat.one_ne_zero, subdividedCompleteGraph_adj_inl_inr]
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr ⟨h, by omega⟩
    · simp only [doublePendantComplete_adj_inr_inl] at h
      simp only [Sum.elim_inl, Sum.elim_inr]
      fin_cases k <;> simp only [↓reduceIte, Nat.one_ne_zero, subdividedCompleteGraph_adj_inr_inl]
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr ⟨h, by omega⟩
    · exact absurd h doublePendantComplete_adj_inr_inr

theorem injective_doublePendantToSubdividedHom {t n : ℕ} (hn : t + 2 ≤ n) :
    Function.Injective (doublePendantToSubdividedHom hn) := by
  rintro (i | k) (j | l) h
  · dsimp [doublePendantToSubdividedHom] at h
    exact congrArg Sum.inl (Sum.inl.inj h)
  · fin_cases l <;> simp [doublePendantToSubdividedHom] at h
  · fin_cases k <;> simp [doublePendantToSubdividedHom] at h
  · dsimp [doublePendantToSubdividedHom] at h
    fin_cases k <;> fin_cases l <;> simp only [↓reduceIte,
      Nat.one_ne_zero, Sum.inr.injEq, Fin.ext_iff] at h ⊢ <;> omega

theorem not_iso_doublePendantToSubdividedHom {t n : ℕ} (hn : t + 2 ≤ n) :
    ¬ (Function.Bijective (doublePendantToSubdividedHom hn) ∧
        ∀ a b, (subdividedCompleteGraph t n).Adj (doublePendantToSubdividedHom hn a)
          (doublePendantToSubdividedHom hn b) → (doublePendantComplete t).Adj a b) := by
  rintro ⟨hbij, hback⟩
  by_cases hn2 : n = t + 2
  · have hadj := hback (.inr 0) (.inr 1) (by
      dsimp [doublePendantToSubdividedHom]
      simp [subdividedCompleteGraph_adj_inr_inr]
      omega)
    exact doublePendantComplete_adj_inr_inr hadj
  · obtain ⟨x, hx⟩ := hbij.2 (.inr ⟨1, by omega⟩)
    rcases x with i | k
    · simp [doublePendantToSubdividedHom] at hx
    · dsimp [doublePendantToSubdividedHom] at hx
      fin_cases k <;> simp only [↓reduceIte, Nat.one_ne_zero,
        Sum.inr.injEq, Fin.ext_iff] at hx <;> omega

private def subdivSpine {t n : ℕ} (ht : 2 ≤ t) (hn : t + 1 ≤ n) (p : Fin (n - t + 2)) :
    Fin t ⊕ Fin (n - t) :=
  if h0 : p.val = 0 then Sum.inl ⟨0, by omega⟩
  else if htop : p.val = n - t + 1 then Sum.inl ⟨1, by omega⟩
  else Sum.inr ⟨p.val - 1, by omega⟩

private lemma subdivSpine_injective {t n : ℕ} (ht : 2 ≤ t) (hn : t + 1 ≤ n) :
    Function.Injective (subdivSpine ht hn) := by
  intro p q hpq
  ext
  dsimp [subdivSpine] at hpq
  split_ifs at hpq <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at hpq <;> omega

private lemma mem_range_subdivSpine_iff {t n : ℕ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    (x : Fin t ⊕ Fin (n - t)) :
    x ∈ Set.range (subdivSpine ht hn) ↔
      ∀ i : Fin t, 2 ≤ i.val → x ≠ Sum.inl i := by
  constructor
  · rintro ⟨p, rfl⟩ i hi heq
    dsimp [subdivSpine] at heq
    split_ifs at heq <;> simp only [Sum.inl.injEq, Fin.ext_iff] at heq <;> omega
  · intro hx
    rcases x with i | a
    · have hi : i.val = 0 ∨ i.val = 1 := by
        by_contra! h
        exact hx i (by omega) rfl
      rcases hi with h0 | h1
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp [subdivSpine, Fin.ext_iff, h0]
      · refine ⟨⟨n - t + 1, by omega⟩, ?_⟩
        simp only [subdivSpine, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext h1.symm)
    · refine ⟨⟨a.val + 1, by omega⟩, ?_⟩
      have ha := a.isLt
      have hne0 : a.val + 1 ≠ 0 := by omega
      have hne : a.val + 1 ≠ n - t + 1 := by omega
      simp only [subdivSpine, hne0, hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

private lemma adj_subdivSpine_iff {t n : ℕ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    {p q : Fin (n - t + 2)} :
    (subdividedCompleteGraph t n).Adj (subdivSpine ht hn p) (subdivSpine ht hn q) ↔
      p.val + 1 = q.val ∨ q.val + 1 = p.val := by
  have hp := p.isLt
  have hq := q.isLt
  dsimp [subdivSpine]
  split_ifs <;> simp [completeMinusEdge_adj, Fin.ext_iff] <;> omega

private lemma adj_subdivSpine_rest_implies {t n : ℕ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    {p : Fin (n - t + 2)} {x : Fin t ⊕ Fin (n - t)}
    (hx : x ∉ Set.range (subdivSpine ht hn))
    (hadj : (subdividedCompleteGraph t n).Adj (subdivSpine ht hn p) x) :
    p.val = 0 ∨ p.val = n - t + 1 := by
  rw [mem_range_subdivSpine_iff] at hx
  push Not at hx
  obtain ⟨i, hi, rfl⟩ := hx
  dsimp [subdivSpine] at hadj
  split_ifs at hadj with h0 htop
  · exact Or.inl h0
  · exact Or.inr htop
  · simp only [subdividedCompleteGraph_adj_inr_inl] at hadj
    omega

private lemma walk_spine_interval {t n : ℕ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    {C : Set (Fin t ⊕ Fin (n - t))} {u v : C}
    (w : ((subdividedCompleteGraph t n).induce C).Walk u v)
    (hC : C ⊆ Set.range (subdivSpine ht hn))
    {p q : Fin (n - t + 2)} (hu : u.1 = subdivSpine ht hn p) (hv : v.1 = subdivSpine ht hn q) :
    ∀ r : Fin (n - t + 2), (p ≤ r ∧ r ≤ q) ∨ (q ≤ r ∧ r ≤ p) →
      subdivSpine ht hn r ∈ C := by
  induction w generalizing p with
  | @nil a =>
    intro r hr
    have hpq : p = q := subdivSpine_injective ht hn (hu.symm.trans hv)
    subst hpq
    have hrp : r = p := by rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact le_antisymm h2 h1
    rw [hrp, ← hu]
    exact a.2
  | @cons a b c hadj w' ih =>
    intro r hr
    obtain ⟨s, hs⟩ := hC b.2
    have hstep : p.val + 1 = s.val ∨ s.val + 1 = p.val :=
      (adj_subdivSpine_iff ht hn).mp (by rw [← hu, hs]; exact hadj)
    have hp_mem : subdivSpine ht hn p ∈ C := hu ▸ a.2
    have ih_r := fun hr' ↦ ih hs.symm hv r hr'
    rcases hr with ⟨hpr, hrq⟩ | ⟨hqr, hrp⟩
    · by_cases hsr : s ≤ r
      · exact ih_r (Or.inl ⟨hsr, hrq⟩)
      · have hrp' : r = p := Fin.ext (by omega)
        exact hrp' ▸ hp_mem
    · by_cases hrs : r ≤ s
      · exact ih_r (Or.inr ⟨hqr, hrs⟩)
      · have hrp' : r = p := Fin.ext (by omega)
        exact hrp' ▸ hp_mem

private lemma walk_spine_to_rest {t n : ℕ} (ht : 2 ≤ t) (hn : t + 1 ≤ n)
    {C : Set (Fin t ⊕ Fin (n - t))} {u v : C}
    (w : ((subdividedCompleteGraph t n).induce C).Walk u v)
    (hv_rest : v.1 ∉ Set.range (subdivSpine ht hn))
    {p : Fin (n - t + 2)} (hu : u.1 = subdivSpine ht hn p) :
    (∀ r : Fin (n - t + 2), r ≤ p → subdivSpine ht hn r ∈ C) ∨
      (∀ r : Fin (n - t + 2), p ≤ r → subdivSpine ht hn r ∈ C) := by
  induction w generalizing p with
  | @nil a =>
    exact absurd (hu ▸ ⟨p, rfl⟩) hv_rest
  | @cons a b c hadj w' ih =>
    have hp_mem : subdivSpine ht hn p ∈ C := hu ▸ a.2
    by_cases hb_rng : b.1 ∈ Set.range (subdivSpine ht hn)
    · obtain ⟨s, hs⟩ := hb_rng
      have hstep : p.val + 1 = s.val ∨ s.val + 1 = p.val :=
        (adj_subdivSpine_iff ht hn).mp (by rw [← hu, hs]; exact hadj)
      rcases ih hv_rest hs.symm with hL | hR
      · refine Or.inl fun r hr ↦ ?_
        by_cases hrs : r ≤ s
        · exact hL r hrs
        · have hrp : r = p := Fin.ext (by omega)
          exact hrp ▸ hp_mem
      · refine Or.inr fun r hr ↦ ?_
        by_cases hsr : s ≤ r
        · exact hR r hsr
        · have hrp : r = p := Fin.ext (by omega)
          exact hrp ▸ hp_mem
    · have hadj' : (subdividedCompleteGraph t n).Adj (subdivSpine ht hn p) b.1 := by
        rw [← hu]; exact hadj
      rcases adj_subdivSpine_rest_implies ht hn hb_rng hadj' with h0 | htop
      · refine Or.inl fun r hr ↦ ?_
        have hrp : r = p := Fin.ext (by
          have : r.val ≤ p.val := hr
          omega)
        exact hrp ▸ hp_mem
      · refine Or.inr fun r hr ↦ ?_
        have hrp : r = p := Fin.ext (by
          have : p.val ≤ r.val := hr
          omega)
        exact hrp ▸ hp_mem

/-- For `t ≥ 3` and `n ≥ t + 1`, `subdividedCompleteGraph t n` (`S^{n-t}(K_t)`) is `K_{1,t}`-minor
free. -/
theorem isStarMinorFree_subdividedCompleteGraph {t n : ℕ} (ht : 3 ≤ t) (hn : t + 1 ≤ n) :
    IsStarMinorFree t (subdividedCompleteGraph t n) := by
  classical
  rw [isStarMinorFree_iff_forall_connected_ncard_neighborBoundary_lt]
  intro C hCne hCconn
  let G := subdividedCompleteGraph t n
  let ht2 : 2 ≤ t := by omega
  let spine := subdivSpine ht2 hn
  let S : Set (Fin t ⊕ Fin (n - t)) := Set.range spine
  let Rest : Set (Fin t ⊕ Fin (n - t)) := (Set.range spine)ᶜ
  have hRest_eq : Rest = (Finset.image (fun i : Fin t ↦ Sum.inl i)
      (Finset.univ.filter fun i : Fin t ↦ 2 ≤ i.val) : Finset (Fin t ⊕ Fin (n - t))) := by
    ext x
    simp only [Rest, spine, Set.mem_compl_iff, mem_range_subdivSpine_iff ht2 hn, not_forall,
      not_not, Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  have hRest_card : Rest.ncard = t - 2 := by
    rw [hRest_eq, Set.ncard_coe_finset, Finset.card_image_of_injective _ Sum.inl_injective]
    have hflt : (Finset.univ.filter fun i : Fin t ↦ 2 ≤ i.val) =
        Finset.univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin t)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hflt]
    have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin t)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
    have hpair : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin t)).card = 2 :=
      Finset.card_pair (Fin.ext_iff.not.mpr (by simp))
    rw [Finset.card_univ, Fintype.card_fin, hpair] at hcard_sdiff
    omega
  change (neighborBoundary G C).ncard < t
  by_cases hC_rest : (C ∩ Rest).Nonempty
  · obtain ⟨v₀, hv₀C, hv₀R⟩ := hC_rest
    have hRest_sdiff_card : (Rest \ C).ncard ≤ t - 3 := by
      have hv₀_not : v₀ ∉ Rest \ C := fun h ↦ h.2 hv₀C
      have hssub : Rest \ C ⊂ Rest := Set.ssubset_iff_subset_ne.mpr
        ⟨Set.sdiff_subset, fun heq ↦ hv₀_not (heq.symm ▸ hv₀R)⟩
      have hlt := Set.ncard_lt_ncard hssub (Set.toFinite _)
      omega
    have hsplit : neighborBoundary G C ⊆ (Rest \ C) ∪ (neighborBoundary G C ∩ S) := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hx, hxS⟩
      · exact Or.inl ⟨hxS, (mem_neighborBoundary_iff.mp hx).1⟩
    have hBnd_S : (neighborBoundary G C ∩ S).ncard ≤ 2 := by
      let PL : Finset (Fin (n - t + 2)) :=
        Finset.univ.filter fun p ↦ ∀ r ≤ p, spine r ∈ C
      let PR : Finset (Fin (n - t + 2)) :=
        Finset.univ.filter fun p ↦ ∀ r, p ≤ r → spine r ∈ C
      let idxL : ℕ := if h : PL.Nonempty then min ((PL.max' h).val + 1) (n - t + 1) else 0
      let idxR : ℕ := if h : PR.Nonempty then (PR.min' h).val - 1 else n - t + 1
      let bL : Fin t ⊕ Fin (n - t) := spine ⟨idxL, by
        dsimp [idxL]; split_ifs <;> omega⟩
      let bR : Fin t ⊕ Fin (n - t) := spine ⟨idxR, by
        dsimp [idxR]; split_ifs <;> omega⟩
      have hsub2 : neighborBoundary G C ∩ S ⊆ ({bL, bR} : Set (Fin t ⊕ Fin (n - t))) := by
        rintro x ⟨hxB, q, rfl⟩
        obtain ⟨hx_notC, c, hcC, hcx⟩ := mem_neighborBoundary_iff.mp hxB
        by_cases hcS : c ∈ S
        · obtain ⟨p, rfl⟩ := hcS
          obtain ⟨w⟩ := hCconn.preconnected ⟨spine p, hcC⟩ ⟨v₀, hv₀C⟩
          rcases walk_spine_to_rest ht2 hn w hv₀R rfl with hL | hR
          · have hpPL : p ∈ PL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩
            have hnePL : PL.Nonempty := ⟨p, hpPL⟩
            have hp_le : p ≤ PL.max' hnePL := Finset.le_max' PL p hpPL
            have hq_gt : PL.max' hnePL < q := by
              by_contra! hle
              have hm := (Finset.mem_filter.mp (Finset.max'_mem PL hnePL)).2 q hle
              exact hx_notC hm
            have hstep : p.val + 1 = q.val ∨ q.val + 1 = p.val :=
              (adj_subdivSpine_iff ht2 hn).mp hcx
            have hq_eq : q = ⟨idxL, by dsimp [idxL]; split_ifs; omega⟩ := by
              ext
              dsimp [idxL]
              simp only [hnePL, ↓reduceDIte]
              omega
            exact Or.inl (congrArg spine hq_eq)
          · have hpPR : p ∈ PR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩
            have hnePR : PR.Nonempty := ⟨p, hpPR⟩
            have hmin_le : PR.min' hnePR ≤ p := Finset.min'_le PR p hpPR
            have hq_lt : q < PR.min' hnePR := by
              by_contra! hle
              have hm := (Finset.mem_filter.mp (Finset.min'_mem PR hnePR)).2 q hle
              exact hx_notC hm
            have hstep : p.val + 1 = q.val ∨ q.val + 1 = p.val :=
              (adj_subdivSpine_iff ht2 hn).mp hcx
            have hq_eq : q = ⟨idxR, by dsimp [idxR]; split_ifs; omega⟩ := by
              ext
              dsimp [idxR]
              simp only [hnePR, ↓reduceDIte]
              omega
            exact Or.inr (congrArg spine hq_eq)
        · have hc_adj := adj_subdivSpine_rest_implies ht2 hn hcS hcx.symm
          rcases hc_adj with hq0 | hqtop
          · have hnPL : ¬ PL.Nonempty := fun ⟨p, hp⟩ ↦ by
              have h0 := (Finset.mem_filter.mp hp).2 ⟨0, by omega⟩ (Fin.zero_le p)
              have h0_eq : spine ⟨0, by omega⟩ = spine q := congrArg spine (Fin.ext hq0.symm)
              exact hx_notC (h0_eq ▸ h0)
            have hq_eq : q = ⟨idxL, by dsimp [idxL]; split_ifs; omega⟩ := by
              ext; dsimp [idxL]; simp only [hnPL, ↓reduceDIte]; exact hq0
            exact Or.inl (congrArg spine hq_eq)
          · have hnPR : ¬ PR.Nonempty := fun ⟨p, hp⟩ ↦ by
              have htop := (Finset.mem_filter.mp hp).2 ⟨n - t + 1, by omega⟩
                (show p ≤ ⟨n - t + 1, by omega⟩ by change p.val ≤ n - t + 1; omega)
              have htop_eq : spine ⟨n - t + 1, by omega⟩ = spine q :=
                congrArg spine (Fin.ext hqtop.symm)
              exact hx_notC (htop_eq ▸ htop)
            have hq_eq : q = ⟨idxR, by dsimp [idxR]; split_ifs; omega⟩ := by
              ext; dsimp [idxR]; simp only [hnPR, ↓reduceDIte]; exact hqtop
            exact Or.inr (congrArg spine hq_eq)
      refine (Set.ncard_le_ncard hsub2 (Set.toFinite _)).trans ?_
      exact (Set.ncard_insert_le bL {bR}).trans (by simp)
    have hle := Set.ncard_le_ncard hsplit (Set.toFinite _)
    have huni := Set.ncard_union_le (Rest \ C) (neighborBoundary G C ∩ S)
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hC_rest
    have hC_sub_S : C ⊆ S := fun x hx ↦ by
      by_contra hxS
      have hmem : x ∈ C ∩ Rest := ⟨hx, hxS⟩
      rw [hC_rest] at hmem
      exact hmem
    let I : Finset (Fin (n - t + 2)) := Finset.univ.filter fun p ↦ spine p ∈ C
    have hIne : I.Nonempty := by
      obtain ⟨x, hx⟩ := hCne
      obtain ⟨p, rfl⟩ := hC_sub_S hx
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    let a := I.min' hIne
    let b := I.max' hIne
    have haC : spine a ∈ C := (Finset.mem_filter.mp (I.min'_mem hIne)).2
    have hbC : spine b ∈ C := (Finset.mem_filter.mp (I.max'_mem hIne)).2
    have hI_eq : ∀ p : Fin (n - t + 2), spine p ∈ C ↔ a ≤ p ∧ p ≤ b := fun p ↦ by
      constructor
      · intro hp
        have hpI : p ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        exact ⟨I.min'_le p hpI, I.le_max' p hpI⟩
      · rintro ⟨hap, hpb⟩
        obtain ⟨w⟩ := hCconn.preconnected ⟨spine a, haC⟩ ⟨spine b, hbC⟩
        exact walk_spine_interval ht2 hn w hC_sub_S rfl rfl p (Or.inl ⟨hap, hpb⟩)
    by_cases ha0 : a.val = 0
    · by_cases hbt : b.val = n - t + 1
      · have hC_eq_S : C = S := by
          ext x
          refine ⟨fun hx ↦ hC_sub_S hx, ?_⟩
          rintro ⟨p, rfl⟩
          exact (hI_eq p).mpr ⟨Fin.le_def.mpr (by omega),
            Fin.le_def.mpr (by have := p.isLt; omega)⟩
        have hsub : neighborBoundary G C ⊆ Rest := fun x hx ↦ by
          have := (mem_neighborBoundary_iff.mp hx).1
          rwa [hC_eq_S] at this
        have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      · have hbnd_S : neighborBoundary G C ∩ S ⊆ {spine ⟨b.val + 1, by omega⟩} := by
          rintro x ⟨hxB, q, rfl⟩
          obtain ⟨hx_notC, c, hcC, hcx⟩ := mem_neighborBoundary_iff.mp hxB
          obtain ⟨p, rfl⟩ := hC_sub_S hcC
          have hp_rng := (hI_eq p).mp hcC
          have hq_out : ¬ (a ≤ q ∧ q ≤ b) := fun h ↦ hx_notC ((hI_eq q).mpr h)
          have hstep : p.val + 1 = q.val ∨ q.val + 1 = p.val := (adj_subdivSpine_iff ht2 hn).mp hcx
          have hq_eq : q = ⟨b.val + 1, by omega⟩ := Fin.ext (by
            have ha_le : a.val ≤ p.val := hp_rng.1
            have hp_le : p.val ≤ b.val := hp_rng.2
            have hq_lt := q.isLt
            have : ¬ (a.val ≤ q.val ∧ q.val ≤ b.val) := hq_out
            dsimp
            omega)
          exact Set.mem_singleton_iff.mpr (congrArg spine hq_eq)
        have hsplit : neighborBoundary G C ⊆ Rest ∪ (neighborBoundary G C ∩ S) := fun x hx ↦ by
          by_cases hxS : x ∈ S
          · exact Or.inr ⟨hx, hxS⟩
          · exact Or.inl hxS
        have hS1 : (neighborBoundary G C ∩ S).ncard ≤ 1 :=
          (Set.ncard_le_ncard hbnd_S (Set.toFinite _)).trans (by simp)
        have hle := Set.ncard_le_ncard hsplit (Set.toFinite _)
        have huni := Set.ncard_union_le Rest (neighborBoundary G C ∩ S)
        omega
    · by_cases hbt : b.val = n - t + 1
      · have hbnd_S : neighborBoundary G C ∩ S ⊆ {spine ⟨a.val - 1, by omega⟩} := by
          rintro x ⟨hxB, q, rfl⟩
          obtain ⟨hx_notC, c, hcC, hcx⟩ := mem_neighborBoundary_iff.mp hxB
          obtain ⟨p, rfl⟩ := hC_sub_S hcC
          have hp_rng := (hI_eq p).mp hcC
          have hq_out : ¬ (a ≤ q ∧ q ≤ b) := fun h ↦ hx_notC ((hI_eq q).mpr h)
          have hstep : p.val + 1 = q.val ∨ q.val + 1 = p.val := (adj_subdivSpine_iff ht2 hn).mp hcx
          have hq_eq : q = ⟨a.val - 1, by omega⟩ := Fin.ext (by
            have ha_le : a.val ≤ p.val := hp_rng.1
            have hp_le : p.val ≤ b.val := hp_rng.2
            have hq_lt := q.isLt
            have : ¬ (a.val ≤ q.val ∧ q.val ≤ b.val) := hq_out
            dsimp
            omega)
          exact Set.mem_singleton_iff.mpr (congrArg spine hq_eq)
        have hsplit : neighborBoundary G C ⊆ Rest ∪ (neighborBoundary G C ∩ S) := fun x hx ↦ by
          by_cases hxS : x ∈ S
          · exact Or.inr ⟨hx, hxS⟩
          · exact Or.inl hxS
        have hS1 : (neighborBoundary G C ∩ S).ncard ≤ 1 :=
          (Set.ncard_le_ncard hbnd_S (Set.toFinite _)).trans (by simp)
        have hle := Set.ncard_le_ncard hsplit (Set.toFinite _)
        have huni := Set.ncard_union_le Rest (neighborBoundary G C ∩ S)
        omega
      · have hsub : neighborBoundary G C ⊆
            {spine ⟨a.val - 1, by omega⟩, spine ⟨b.val + 1, by omega⟩} := by
          intro x hxB
          obtain ⟨hx_notC, c, hcC, hcx⟩ := mem_neighborBoundary_iff.mp hxB
          obtain ⟨p, rfl⟩ := hC_sub_S hcC
          have hp_rng := (hI_eq p).mp hcC
          have hp0 : p.val ≠ 0 := fun h ↦ by
            have : a.val ≤ p.val := hp_rng.1
            omega
          have hp_top : p.val ≠ n - t + 1 := fun h ↦ by
            have : p.val ≤ b.val := hp_rng.2
            omega
          have hxS : x ∈ S := by
            by_contra hx_notS
            exact absurd (adj_subdivSpine_rest_implies ht2 hn hx_notS hcx) (by tauto)
          obtain ⟨q, rfl⟩ := hxS
          have hq_out : ¬ (a ≤ q ∧ q ≤ b) := fun h ↦ hx_notC ((hI_eq q).mpr h)
          have hstep : p.val + 1 = q.val ∨ q.val + 1 = p.val := (adj_subdivSpine_iff ht2 hn).mp hcx
          have ha_le : a.val ≤ p.val := hp_rng.1
          have hp_le : p.val ≤ b.val := hp_rng.2
          have hcases : q.val = a.val - 1 ∨ q.val = b.val + 1 := by omega
          rcases hcases with hql | hqr
          · exact Or.inl (congrArg spine (Fin.ext hql))
          · exact Or.inr (congrArg spine (Fin.ext hqr))
        have hle : (neighborBoundary G C).ncard ≤ 2 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            ((Set.ncard_insert_le _ _).trans (by simp))
        omega

end ConcreteGraphs

end Papers.arxiv_2202_09569
