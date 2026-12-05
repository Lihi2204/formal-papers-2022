module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Adam Osękowski,
   "Contradictory predictions with multiple agents", arXiv:2211.02446,
   https://arxiv.org/abs/2211.02446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_02446.Defs
public import Papers.arxiv_2211_02446.StepFunctions
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Bellman Forest Structure and Canonical Greedy-Prefix Construction

This module defines the inductive Bellman forest structure
`\mathcal{T}_{(H, L)} = (\mathcal{V}_{(H, L)}, \mathcal{E}_{(H, L)})` on half-open intervals,
proves acyclicity of its underlying simple graph, and constructs the canonical Bellman forest
`bellmanForest` for any `(H, L) \in \Lambda^\delta(k)` with `\lambda(H > 1/2) > 0` for
Stanisław Cichomski and Adam Osękowski, *"Contradictory predictions with multiple agents"*
(`arXiv:2211.02446v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.02446».BellmanForest`, `BellmanForest.vertices`, `BellmanForest.edges`,
  `BellmanForest.toSimpleGraph`, `BellmanForest.toSimpleGraph_isForest`: inductive interval
  forest structure and acyclicity of the underlying undirected graph.
- `Papers.«arxiv-2211.02446».bellmanForest`, `bellmanForest_uncovered_nhdsRight`: canonical
  greedy-prefix forest construction on `\Lambda^\delta(k)` and right-openness of any uncovered
  residual point in `\{H > 1/2\}`.

## Source correspondence

- `Contradictory.tex` (`arXiv:2211.02446v1`):
  - Section 3, inductive construction of `\mathcal{T}_{(H, L)}` (`\mathcal{V}_i`,
    `\mathcal{E}_i`): `BellmanForest`, `BellmanForest.toSimpleGraph`,
    `BellmanForest.toSimpleGraph_isForest`, `bellmanForest`, `bellmanForest_uncovered_nhdsRight`.
-/

public section

open MeasureTheory Filter Finset
open scoped BigOperators MeasureTheory ENNReal

namespace Papers.arxiv_2211_02446

/-! ### Classical Finite Interval Operations -/

section Helpers

/-- Classical finite indexed union of `HalfOpenInterval` finsets. -/
@[expose] noncomputable def fBiUnion {α : Type*} (s : Finset α)
    (f : α → Finset HalfOpenInterval) : Finset HalfOpenInterval := by
  classical
  exact s.biUnion f

/-- Membership characterization for `Papers.«arxiv-2211.02446».fBiUnion`. -/
lemma mem_fBiUnion {α : Type*} {s : Finset α} {f : α → Finset HalfOpenInterval}
    {x : HalfOpenInterval} : x ∈ fBiUnion s f ↔ ∃ a ∈ s, x ∈ f a := by
  classical
  exact Finset.mem_biUnion

/-- Agreement of `Papers.«arxiv-2211.02446».fBiUnion` with `Finset.biUnion`. -/
lemma fBiUnion_eq {α : Type*} (s : Finset α) (f : α → Finset HalfOpenInterval)
    [DecidableEq HalfOpenInterval] : fBiUnion s f = s.biUnion f :=
  Finset.ext fun _ ↦ mem_fBiUnion.trans Finset.mem_biUnion.symm

private noncomputable def fUnion (s t : Finset HalfOpenInterval) : Finset HalfOpenInterval := by
  classical
  exact s ∪ t

private lemma mem_fUnion {s t : Finset HalfOpenInterval} {x : HalfOpenInterval} :
    x ∈ fUnion s t ↔ x ∈ s ∨ x ∈ t := by
  classical
  exact Finset.mem_union

private lemma fUnion_eq (s t : Finset HalfOpenInterval) [DecidableEq HalfOpenInterval] :
    fUnion s t = s ∪ t :=
  Finset.ext fun _ ↦ mem_fUnion.trans Finset.mem_union.symm

private noncomputable def fErase (s : Finset HalfOpenInterval) (a : HalfOpenInterval) :
    Finset HalfOpenInterval := by
  classical
  exact s.erase a

private lemma mem_fErase {s : Finset HalfOpenInterval} {a x : HalfOpenInterval} :
    x ∈ fErase s a ↔ x ≠ a ∧ x ∈ s := by
  classical
  exact Finset.mem_erase

private lemma fErase_eq (s : Finset HalfOpenInterval) (a : HalfOpenInterval)
    [DecidableEq HalfOpenInterval] : fErase s a = s.erase a :=
  Finset.ext fun _ ↦ mem_fErase.trans Finset.mem_erase.symm

private noncomputable def fToFinset (l : List HalfOpenInterval) : Finset HalfOpenInterval := by
  classical
  exact l.toFinset

private lemma mem_fToFinset {l : List HalfOpenInterval} {x : HalfOpenInterval} :
    x ∈ fToFinset l ↔ x ∈ l := by
  classical
  exact List.mem_toFinset

private lemma fToFinset_eq (l : List HalfOpenInterval) [DecidableEq HalfOpenInterval] :
    fToFinset l = l.toFinset :=
  Finset.ext fun _ ↦ mem_fToFinset.trans List.mem_toFinset.symm

private lemma ite_zero_eq {α : Type*} [Zero α] {P : Prop} [Decidable P] (h : ¬ P) (a : α) :
    (if P then a else 0) = 0 := by by_cases hp : P <;> [exact absurd hp h; simp [hp]]

private lemma ite_val_eq {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by by_cases hp : P <;> [simp [hp]; exact absurd h hp]

private lemma ite_val_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by by_cases hp : P <;> [exact absurd hp h; simp [hp]]

private lemma halfOpenInterval_lo_mem (I : HalfOpenInterval) : I.lo ∈ I.toSet := by
  rw [HalfOpenInterval.toSet_def]; exact Set.left_mem_Ico.mpr I.lt

private lemma disjoint_finset_of_disjoint_toSet {A B : HalfOpenInterval}
    (h : Disjoint A.toSet B.toSet) : A ≠ B := by
  rintro rfl; exact Set.disjoint_left.mp h (halfOpenInterval_lo_mem A) (halfOpenInterval_lo_mem A)

end Helpers

/-! ### Bellman Forest Structure and Acyclicity -/

section ForestStructure

/-- Inductive forest `\mathcal{T}_{(H, L)} = (\mathcal{V}_{(H, L)}, \mathcal{E}_{(H, L)})` on
half-open intervals associated with `(H, L) \in \Lambda^\delta(k)`. -/
structure BellmanForest (δ : ℝ) (k : ℕ) (H L : ℝ → ℝ) where
  /-- Finite set of half-open intervals at generation `i` (`\mathcal{V}_{i+1}`). -/
  level : ℕ → Finset HalfOpenInterval
  /-- Finite set of child intervals generated by a vertex interval. -/
  children : HalfOpenInterval → Finset HalfOpenInterval
  /-- Nonemptiness of the root generation `level 0`. -/
  level_zero_nonempty : (level 0).Nonempty
  /-- Inductive generation of `level (i + 1)` as the union of children of `level i`. -/
  level_succ : ∀ i, level (i + 1) = fBiUnion (level i) children
  /-- Disjointness of vertex finsets across distinct generations. -/
  disjoint_levels : ∀ i j, i ≠ j → Disjoint (level i) (level j)
  /-- Disjointness of child finsets of distinct parents within the same generation. -/
  disjoint_children : ∀ i,
    Set.Pairwise (level i : Set HalfOpenInterval) (fun I₁ I₂ ↦ Disjoint (children I₁) (children I₂))
  /-- Pairwise geometric disjointness of all vertex intervals across all generations. -/
  pairwiseDisjoint_vertices :
    Set.Pairwise (⋃ i, (level i : Set HalfOpenInterval)) (fun A B ↦ Disjoint A.toSet B.toSet)
  /-- Exact partition of `{x ≥ 0 | H x > 1/2 ∧ L x = 1/2}` by the root generation `level 0`. -/
  biUnion_level_zero :
    (⋃ I ∈ level 0, I.toSet) = {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x ∧ L x = 1 / 2}
  /-- Constancy of `H` with value in `[\delta, 1]` on every vertex interval. -/
  const_on_vertex :
    ∀ i, ∀ I ∈ level i, ∃ x ∈ Set.Icc δ 1, ∀ t ∈ I.toSet, H t = x
  /-- Inclusion in `{t ≥ 0 | L t = 1 - x}` and exact measure balance for children of `I`. -/
  children_spec :
    ∀ i, ∀ I ∈ level i, ∀ x, (∀ t ∈ I.toSet, H t = x) →
      (∀ J ∈ children I, J.toSet ⊆ {t : ℝ | 0 ≤ t ∧ L t = 1 - x}) ∧
      (∑ J ∈ children I, J.len = ((1 - x) / x) * I.len)
  /-- Intervals outside all generations have no children. -/
  children_eq_empty_of_notMem : ∀ I, (∀ i, I ∉ level i) → children I = ∅

/-- Vertex set `\mathcal{V}_{(H, L)}` of a `BellmanForest`. -/
@[expose] def BellmanForest.vertices {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) : Set HalfOpenInterval := ⋃ i, (F.level i : Set HalfOpenInterval)

/-- Unfolding formula for `Papers.«arxiv-2211.02446».BellmanForest.vertices`. -/
lemma BellmanForest.vertices_def {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) : F.vertices = ⋃ i, (F.level i : Set HalfOpenInterval) := rfl

/-- Directed edge set `\mathcal{E}_{(H, L)}` of a `BellmanForest`. -/
@[expose] def BellmanForest.edges {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) : Set (HalfOpenInterval × HalfOpenInterval) :=
  {e | ∃ i, e.1 ∈ F.level i ∧ e.2 ∈ F.children e.1}

/-- Unfolding formula for `Papers.«arxiv-2211.02446».BellmanForest.edges`. -/
lemma BellmanForest.edges_def {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) : F.edges = {e | ∃ i, e.1 ∈ F.level i ∧ e.2 ∈ F.children e.1} := rfl

/-- Undirected simple graph underlying `BellmanForest`. -/
@[expose] def BellmanForest.toSimpleGraph {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) : SimpleGraph (↥F.vertices) where
  Adj u v := (u.1, v.1) ∈ F.edges ∨ (v.1, u.1) ∈ F.edges
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨i, hi, hchild⟩ | ⟨i, hi, hchild⟩ <;>
      exact Finset.disjoint_left.mp (F.disjoint_levels i (i + 1) (by omega)) hi
        (F.level_succ i ▸ mem_fBiUnion.mpr ⟨u.1, hi, hchild⟩)⟩

/-- Adjacency characterization for `Papers.«arxiv-2211.02446».BellmanForest.toSimpleGraph`. -/
lemma BellmanForest.toSimpleGraph_adj {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (u v : ↥F.vertices) :
    F.toSimpleGraph.Adj u v ↔ (u.1, v.1) ∈ F.edges ∨ (v.1, u.1) ∈ F.edges := Iff.rfl

private noncomputable def vertexLevel {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) (u : ↥F.vertices) : ℕ := (Set.mem_iUnion.mp u.2).choose

private lemma vertexLevel_eq_of_mem {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) {u : ↥F.vertices} {i : ℕ} (hi : u.1 ∈ F.level i) :
    vertexLevel F u = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (F.disjoint_levels _ _ hne) (Set.mem_iUnion.mp u.2).choose_spec hi

private lemma vertexLevel_edge {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) {u v : ↥F.vertices} (huv : (u.1, v.1) ∈ F.edges) :
    vertexLevel F v = vertexLevel F u + 1 := by
  obtain ⟨i, hi, hchild⟩ := huv; rw [vertexLevel_eq_of_mem F hi]
  exact vertexLevel_eq_of_mem F (F.level_succ i ▸ mem_fBiUnion.mpr ⟨u.1, hi, hchild⟩)

private lemma parent_unique_of_edge {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) {w v₁ v₂ : ↥F.vertices}
    (h1 : (v₁.1, w.1) ∈ F.edges) (h2 : (v₂.1, w.1) ∈ F.edges) : v₁ = v₂ := by
  obtain ⟨i₁, hi₁, hc₁⟩ := h1; obtain ⟨i₂, hi₂, hc₂⟩ := h2
  have hw₁ := (vertexLevel_edge F ⟨i₁, hi₁, hc₁⟩).trans (by rw [vertexLevel_eq_of_mem F hi₁])
  have hw₂ := (vertexLevel_edge F ⟨i₂, hi₂, hc₂⟩).trans (by rw [vertexLevel_eq_of_mem F hi₂])
  obtain rfl : i₁ = i₂ := by omega
  by_contra hne
  have hdisj := F.disjoint_children i₁ hi₁ hi₂ (Subtype.coe_ne_coe.mpr hne)
  exact Finset.disjoint_left.mp hdisj hc₁ hc₂

/-- The underlying simple graph of a `BellmanForest` is acyclic (a forest). -/
theorem BellmanForest.toSimpleGraph_isForest {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (F : BellmanForest δ k H L) : F.toSimpleGraph.IsAcyclic := by
  classical
  intro v₀ c hc
  obtain ⟨w, hwS, hwmax⟩ := Finset.exists_max_image c.support.toFinset (vertexLevel F)
    ⟨v₀, List.mem_toFinset.mpr c.start_mem_support⟩
  have hw_supp : w ∈ c.support := List.mem_toFinset.mp hwS
  let c' := c.rotate w hw_supp; have hc' : c'.IsCycle := hc.rotate hw_supp
  have mem_rot : ∀ u ∈ c'.support, vertexLevel F u ≤ vertexLevel F w := fun u hu ↦ by
    have hhead : c'.support = w :: c'.support.tail := by cases c' <;> rfl
    rw [hhead, List.mem_cons] at hu
    rcases hu with rfl | htail
    · exact le_rfl
    · exact hwmax u (List.mem_toFinset.mpr
        (List.tail_subset c.support ((c.support_rotate w hw_supp).mem_iff.mp htail)))
  have hle1 : vertexLevel F c'.snd ≤ vertexLevel F w := mem_rot c'.snd (c'.getVert_mem_support 1)
  have hle2 : vertexLevel F c'.penultimate ≤ vertexLevel F w :=
    mem_rot c'.penultimate (c'.getVert_mem_support (c'.length - 1))
  have hedge1 : (c'.snd.1, w.1) ∈ F.edges := by
    rcases (F.toSimpleGraph_adj w c'.snd).mp (c'.adj_snd hc'.not_nil) with h | h
    · exact absurd (vertexLevel_edge F h) (by omega)
    · exact h
  have hedge2 : (c'.penultimate.1, w.1) ∈ F.edges := by
    rcases (F.toSimpleGraph_adj c'.penultimate w).mp (c'.adj_penultimate hc'.not_nil) with h | h
    · exact h
    · exact absurd (vertexLevel_edge F h) (by omega)
  exact hc'.snd_ne_penultimate (parent_unique_of_edge F hedge1 hedge2)

end ForestStructure

/-! ### Canonical Forest Construction -/

section ForestConstruction

private structure LambdaPart (H L : ℝ → ℝ) where
  S₀ : Finset HalfOpenInterval
  M₀ : ℝ
  hM₀ : 0 ≤ M₀
  disj : Set.Pairwise (S₀ : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet)
  union : (⋃ I ∈ S₀, I.toSet) = Set.Ico 0 M₀
  const : ∀ I ∈ S₀, ∃ cH cL, ∀ x ∈ I.toSet, H x = cH ∧ L x = cL
  tail : ∀ x ≥ M₀, H x = 1 / 2 ∧ L x = 1 / 2

private lemma s0_const_of_subset {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L) (P : LambdaPart H L)
    {I : HalfOpenInterval} (hI : ∃ K ∈ P.S₀, I.toSet ⊆ K.toSet) :
    (∀ t ∈ I.toSet, H t = H I.lo ∧ L t = L I.lo) ∧
    (1 / 2 < H I.lo → H I.lo ∈ Set.Icc δ 1) ∧
    (L I.lo < 1 / 2 → 1 / 2 < δ ∧ δ ≤ L I.lo + δ ∧ L I.lo + δ ≤ H I.lo ∧ H I.lo ≤ 1) := by
  obtain ⟨K, hK, hIK⟩ := hI; obtain ⟨cH, cL, hc⟩ := P.const K hK
  obtain ⟨hHlo, hLlo⟩ := hc I.lo (hIK (halfOpenInterval_lo_mem I))
  refine ⟨fun t ht ↦ let ⟨hHt, hLt⟩ := hc t (hIK ht); ⟨hHt.trans hHlo.symm, hLt.trans hLlo.symm⟩,
    fun hHgt ↦ ⟨?_, (hHL.1.1 I.lo I.nonneg).2.2.2⟩, fun hLlt ↦ ?_⟩
  · by_contra hlt; push Not at hlt; exact hHL.2.1 I.lo I.nonneg ⟨hHgt, hlt⟩
  · have hmem : I.lo ∈ {t : ℝ | 0 ≤ t ∧ L t < 1 / 2} := ⟨I.nonneg, hLlt⟩
    rw [← hHL.2.2.2] at hmem
    exact ⟨hδ, by linarith [(hHL.1.1 I.lo I.nonneg).1], hmem.2, (hHL.1.1 I.lo I.nonneg).2.2.2⟩

private lemma volume_real_filter_S0 {H L : ℝ → ℝ}
    (P : LambdaPart H L) (Q : ℝ → Prop) [DecidablePred Q] (hQ_tail : ∀ x ≥ P.M₀, ¬ Q (H x)) :
    {x : ℝ | 0 ≤ x ∧ Q (H x)} = ⋃ I ∈ P.S₀.filter (fun I ↦ Q (H I.lo)), I.toSet ∧
    volume.real {x : ℝ | 0 ≤ x ∧ Q (H x)} = ∑ I ∈ P.S₀.filter (fun I ↦ Q (H I.lo)), I.len := by
  have hset : {x : ℝ | 0 ≤ x ∧ Q (H x)} = ⋃ I ∈ P.S₀.filter (fun I ↦ Q (H I.lo)), I.toSet := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, exists_prop]
    constructor
    · rintro ⟨hx0, hxQ⟩
      have hxM₀ : x < P.M₀ := by by_contra hge; push Not at hge; exact hQ_tail x hge hxQ
      have hx_ico : x ∈ Set.Ico 0 P.M₀ := ⟨hx0, hxM₀⟩; rw [← P.union, Set.mem_iUnion] at hx_ico
      obtain ⟨I, hI⟩ := hx_ico; simp only [Set.mem_iUnion, exists_prop] at hI
      obtain ⟨hIS, hxI⟩ := hI; obtain ⟨cH, _, hc⟩ := P.const I hIS
      exact ⟨I, ⟨hIS, (hc I.lo (halfOpenInterval_lo_mem I)).1.trans (hc x hxI).1.symm ▸ hxQ⟩, hxI⟩
    · rintro ⟨I, ⟨hIS, hHI⟩, hxI⟩; obtain ⟨cH, _, hc⟩ := P.const I hIS
      have hx0 : 0 ≤ x := by
        rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at hxI; exact I.nonneg.trans hxI.1
      exact ⟨hx0, ((hc x hxI).1.trans (hc I.lo (halfOpenInterval_lo_mem I)).1.symm) ▸ hHI⟩
  exact ⟨hset,
    hset ▸ volume_real_biUnion_halfOpenInterval _ _ (P.disj.mono (Finset.filter_subset _ _))⟩

private lemma cond4_S0_eq {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (_ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L) (P : LambdaPart H L)
    {y : ℝ} (hy : y ∈ Set.Icc δ 1) :
    ((1 - y) / y) * (∑ I ∈ P.S₀.filter (fun I ↦ H I.lo = y), I.len) =
    ∑ I ∈ P.S₀.filter (fun I ↦ L I.lo = 1 - y), I.len := by
  let P_L : LambdaPart L H :=
    { S₀ := P.S₀, M₀ := P.M₀, hM₀ := P.hM₀, disj := P.disj, union := P.union,
      const := fun I hI ↦ let ⟨cH, cL, h⟩ := P.const I hI; ⟨cL, cH, fun x hx ↦ (h x hx).symm⟩,
      tail := fun x hx ↦ (P.tail x hx).symm }
  have h4 := hHL.1.2.2.2.2 y ⟨by linarith [hy.1], hy.2⟩
  have hHy := (volume_real_filter_S0 P (fun z ↦ z = y)
    (fun x hx ↦ by rw [(P.tail x hx).1]; linarith [hy.1])).2
  have hLy : {x : ℝ | 0 ≤ x ∧ L x = y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxL⟩ ↦ by linarith [(hHL.1.1 x hx0).2.1, hy.1]
  have hH1y : {x : ℝ | 0 ≤ x ∧ H x = 1 - y} = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨hx0, hxH⟩ ↦ by linarith [(hHL.1.1 x hx0).2.2.1, hy.1]
  have hL1y := (volume_real_filter_S0 P_L (fun z ↦ z = 1 - y)
    (fun x hx ↦ by rw [(P.tail x hx).2]; linarith [hy.1])).2
  rw [hHy, hLy, hH1y, hL1y] at h4; simpa [measureReal_def] using h4

private lemma level_zero_nonempty_of_lambdaDelta
    {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ} (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L)
    (hpos : 0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) (P : LambdaPart H L) :
    (P.S₀.filter (fun I ↦ 1 / 2 < H I.lo ∧ L I.lo = 1 / 2)).Nonempty := by
  classical
  have hH_gt_real := (volume_real_filter_S0 P (fun y ↦ 1 / 2 < y)
    (fun x hx ↦ by rw [(P.tail x hx).1]; exact lt_irrefl _)).2
  have hH_pos_real : 0 < ∑ I ∈ P.S₀.filter (fun I ↦ 1 / 2 < H I.lo), I.len := by
    rw [← hH_gt_real, measureReal_def]; exact ENNReal.toReal_pos hpos.ne' hHL.1.volume_H_gt_ne_top
  let Y : Finset ℝ := (P.S₀.image (fun I ↦ H I.lo)).filter (fun y ↦ 1 / 2 < y)
  have hY_Icc : ∀ y ∈ Y, y ∈ Set.Icc δ 1 := fun y hy ↦ by
    obtain ⟨hmem, hygt⟩ := Finset.mem_filter.mp hy; obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hmem
    exact (s0_const_of_subset hδ hHL P ⟨I, hI, Set.Subset.rfl⟩).2.1 hygt
  have hL_map : ∀ I ∈ P.S₀.filter (fun I ↦ L I.lo < 1 / 2), 1 - L I.lo ∈ Y := fun I hI ↦ by
    obtain ⟨hIS, hLlt⟩ := Finset.mem_filter.mp hI
    have hsub := (s0_const_of_subset hδ hHL P ⟨I, hIS, Set.Subset.rfl⟩).2.2 hLlt
    have hyIcc : 1 - L I.lo ∈ Set.Icc δ 1 :=
      ⟨by linarith [hsub.1, hsub.2.1], by linarith [hsub.2.2]⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ?_, by linarith⟩
    by_contra hno; push Not at hno; have h4 := cond4_S0_eq hδ hHL P hyIcc
    rw [Finset.filter_eq_empty_iff.mpr fun J hJ ↦ hno J hJ, Finset.sum_empty, mul_zero] at h4
    have hle : I.len ≤ ∑ J ∈ P.S₀.filter (fun J ↦ L J.lo = 1 - (1 - L I.lo)), J.len :=
      Finset.single_le_sum (fun J _ ↦ J.len_nonneg) (Finset.mem_filter.mpr ⟨hIS, by ring⟩)
    linarith [I.len_pos]
  have hL_sum_le : ∑ I ∈ P.S₀.filter (fun I ↦ L I.lo < 1 / 2), I.len ≤
      ∑ y ∈ Y, ∑ I ∈ P.S₀.filter (fun I ↦ L I.lo = 1 - y), I.len := by
    have hfib := Finset.sum_fiberwise_of_maps_to (g := fun I ↦ 1 - L I.lo)
      (fun I hI ↦ hL_map I hI) HalfOpenInterval.len
    rw [← hfib]
    refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (fun I hI ↦ ?_)
      (fun I _ _ ↦ I.len_nonneg)
    simp only [Finset.mem_filter] at hI ⊢; exact ⟨hI.1.1, by linarith [hI.2]⟩
  have hY_sum_eq : ∑ y ∈ Y, ∑ I ∈ P.S₀.filter (fun I ↦ H I.lo = y), I.len =
      ∑ I ∈ P.S₀.filter (fun I ↦ 1 / 2 < H I.lo), I.len := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := P.S₀.filter (fun I ↦ 1 / 2 < H I.lo))
      (t := Y) (g := fun I ↦ H I.lo) (fun I hI ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem (fun J : HalfOpenInterval ↦ H J.lo) (Finset.mem_filter.mp hI).1,
          (Finset.mem_filter.mp hI).2⟩) HalfOpenInterval.len
    rw [← hfib]
    refine Finset.sum_congr rfl fun y hy ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext I; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hIS, hEq⟩ ↦ ⟨⟨hIS, hEq ▸ (Finset.mem_filter.mp hy).2⟩, hEq⟩,
      fun ⟨⟨hIS, _⟩, hEq⟩ ↦ ⟨hIS, hEq⟩⟩
  have hL_lt_H : ∑ I ∈ P.S₀.filter (fun I ↦ L I.lo < 1 / 2), I.len <
      ∑ I ∈ P.S₀.filter (fun I ↦ 1 / 2 < H I.lo), I.len := by
    calc ∑ I ∈ P.S₀.filter (fun I ↦ L I.lo < 1 / 2), I.len
        ≤ ∑ y ∈ Y, ∑ I ∈ P.S₀.filter (fun I ↦ L I.lo = 1 - y), I.len := hL_sum_le
      _ = ∑ y ∈ Y, ((1 - y) / y) * ∑ I ∈ P.S₀.filter (fun I ↦ H I.lo = y), I.len :=
          Finset.sum_congr rfl fun y hy ↦ (cond4_S0_eq hδ hHL P (hY_Icc y hy)).symm
      _ ≤ ∑ y ∈ Y, ((1 - δ) / δ) * ∑ I ∈ P.S₀.filter (fun I ↦ H I.lo = y), I.len :=
          Finset.sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_right
            (div_le_div₀ (by linarith [(hY_Icc y hy).1, (hY_Icc y hy).2])
              (by linarith [(hY_Icc y hy).1]) (by linarith) (hY_Icc y hy).1)
            (Finset.sum_nonneg fun I _ ↦ I.len_nonneg)
      _ = ((1 - δ) / δ) * ∑ I ∈ P.S₀.filter (fun I ↦ 1 / 2 < H I.lo), I.len := by
          rw [← Finset.mul_sum, hY_sum_eq]
      _ < ∑ I ∈ P.S₀.filter (fun I ↦ 1 / 2 < H I.lo), I.len := by
          simpa using
            mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr (by linarith)) hH_pos_real
  have hH_split : ∑ I ∈ P.S₀.filter (fun I ↦ 1 / 2 < H I.lo), I.len ≤
      (∑ I ∈ P.S₀.filter (fun I ↦ 1 / 2 < H I.lo ∧ L I.lo = 1 / 2), I.len) +
      (∑ I ∈ P.S₀.filter (fun I ↦ L I.lo < 1 / 2), I.len) := by
    rw [← Finset.sum_union_inter]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg (fun I hI ↦ ?_)
      (fun I _ _ ↦ I.len_nonneg)) (Finset.sum_nonneg fun I _ ↦ I.len_nonneg)
    obtain ⟨hIS, hH⟩ := Finset.mem_filter.mp hI
    rcases lt_or_eq_of_le (hHL.1.1 I.lo I.nonneg).2.1 with hLlt | hLeq
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hIS, hLlt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hIS, hH, hLeq⟩)
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty, zero_add] at hH_split
  linarith

private noncomputable def stepInterval (S₀ : Finset HalfOpenInterval) (H L : ℝ → ℝ)
    (I : HalfOpenInterval) (used : Finset HalfOpenInterval) : Finset HalfOpenInterval := by
  classical
  let y := H I.lo
  exact HalfOpenInterval.selectMeasure
    (HalfOpenInterval.diffFinset (S₀.filter (fun K ↦ L K.lo = 1 - y)) used)
    (((1 - y) / y) * I.len)

private noncomputable def stepList (S₀ : Finset HalfOpenInterval) (H L : ℝ → ℝ) :
    List HalfOpenInterval → Finset HalfOpenInterval →
      Finset HalfOpenInterval × (HalfOpenInterval → Finset HalfOpenInterval)
  | [], used => (used, fun _ ↦ ∅)
  | I :: rest, used => by
      classical
      let C := stepInterval S₀ H L I used
      let res := stepList S₀ H L rest (fUnion used C)
      exact (res.1, fun J ↦ if J = I then C else res.2 J)

private structure MicroInv (S₀ : Finset HalfOpenInterval) (δ : ℝ) (H L : ℝ → ℝ)
    (used pending : Finset HalfOpenInterval) : Prop where
  pending_sub : pending ⊆ used
  used_disj : Set.Pairwise (used : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet)
  used_sub_S0 : ∀ U ∈ used, ∃ K ∈ S₀, U.toSet ⊆ K.toSet
  pending_H_gt : ∀ I ∈ pending, 1 / 2 < H I.lo
  balance : ∀ y ∈ Set.Icc δ 1,
    (∑ U ∈ used.filter (fun U ↦ L U.lo = 1 - y), U.len) +
      ((1 - y) / y) * (∑ I ∈ pending.filter (fun I ↦ H I.lo = y), I.len) =
    ((1 - y) / y) * (∑ U ∈ used.filter (fun U ↦ H U.lo = y), U.len)
  prefix_inv : ∀ K ∈ S₀, ∃ a : ℝ, K.lo ≤ a ∧ a ≤ K.hi ∧
    (⋃ U ∈ used, U.toSet) ∩ K.toSet = Set.Ico K.lo a ∧
    ∀ U ∈ used, Disjoint U.toSet K.toSet ∨ U.toSet ⊆ Set.Ico K.lo a

private lemma prefix_inv_union
    {used C : Finset HalfOpenInterval} {K : HalfOpenInterval}
    (hC_disj : Set.Pairwise (C : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet))
    (hC_disj_used : ∀ J ∈ C, ∀ U ∈ used, Disjoint J.toSet U.toSet)
    {a : ℝ} (ha1 : K.lo ≤ a) (ha2 : a ≤ K.hi)
    (hinter : (⋃ U ∈ used, U.toSet) ∩ K.toSet = Set.Ico K.lo a)
    (hU : ∀ U ∈ used, Disjoint U.toSet K.toSet ∨ U.toSet ⊆ Set.Ico K.lo a)
    (hstep : (∀ J ∈ C, Disjoint J.toSet K.toSet) ∨
      ∃ (A₀ J₀ : HalfOpenInterval), A₀.lo = a ∧ A₀.hi = K.hi ∧
        K.toSet = Set.Ico K.lo a ∪ A₀.toSet ∧
        J₀ ∈ C ∧ J₀.lo = a ∧ J₀.hi ≤ K.hi ∧ (⋃ J ∈ C, J.toSet) ∩ A₀.toSet = J₀.toSet) :
    ∃ a' : ℝ, K.lo ≤ a' ∧ a' ≤ K.hi ∧
      (⋃ U ∈ fUnion used C, U.toSet) ∩ K.toSet = Set.Ico K.lo a' ∧
      ∀ U ∈ fUnion used C, Disjoint U.toSet K.toSet ∨ U.toSet ⊆ Set.Ico K.lo a' := by
  classical
  rw [fUnion_eq]
  have hC_disj_ico : ∀ J ∈ C, Disjoint J.toSet (Set.Ico K.lo a) := fun J hJ ↦
    Disjoint.mono_right (hinter ▸ Set.inter_subset_left) (Set.disjoint_iUnion_right.mpr fun U ↦
      Set.disjoint_iUnion_right.mpr fun hU_mem ↦ hC_disj_used J hJ U hU_mem)
  rcases hstep with hdisjC | ⟨A₀, J₀, hA₀lo, hA₀hi, hK_split, hJ₀, hJ₀lo, hJ₀hi, hinterA₀⟩
  · refine ⟨a, ha1, ha2, ?_,
      fun U hUC ↦ (Finset.mem_union.mp hUC).elim (hU U) (fun h ↦ Or.inl (hdisjC U h))⟩
    ext t; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_union, exists_prop]
    constructor
    · rintro ⟨⟨U, hU_mem | hJ_mem, htU⟩, htK⟩
      · rw [← hinter]; exact ⟨Set.mem_biUnion hU_mem htU, htK⟩
      · exact absurd htK (Set.disjoint_left.mp (hdisjC U hJ_mem) htU)
    · intro ht
      have hmem : t ∈ (⋃ U ∈ used, U.toSet) ∩ K.toSet := hinter ▸ ht
      obtain ⟨⟨U, hU_mem, htU⟩, htK⟩ := by
        simpa only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop] using hmem
      exact ⟨⟨U, Or.inl hU_mem, htU⟩, htK⟩
  · refine ⟨J₀.hi, ha1.trans (hJ₀lo ▸ J₀.lt.le), hJ₀hi, ?_, fun U hUC ↦ ?_⟩
    · ext t; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨⟨U, hUC_mem, htU⟩, htK⟩
        rcases Finset.mem_union.mp hUC_mem with hU_mem | hJ_mem
        · exact Set.Ico_subset_Ico_right (hJ₀lo ▸ J₀.lt.le)
            (hinter ▸ ⟨Set.mem_biUnion hU_mem htU, htK⟩)
        · rcases (hK_split ▸ htK) with ht_ico | ht_A₀
          · exact absurd ht_ico (Set.disjoint_left.mp (hC_disj_ico U hJ_mem) htU)
          · have ht_J₀ : t ∈ J₀.toSet := hinterA₀ ▸ ⟨Set.mem_biUnion hJ_mem htU, ht_A₀⟩
            rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at ht_J₀
            rw [Set.mem_Ico]
            exact ⟨ha1.trans (hJ₀lo ▸ ht_J₀.1), ht_J₀.2⟩
      · intro ht; rw [Set.mem_Ico] at ht
        by_cases hta : t < a
        · have hmem : t ∈ (⋃ U ∈ used, U.toSet) ∩ K.toSet := hinter ▸ ⟨ht.1, hta⟩
          obtain ⟨⟨U, hU_mem, htU⟩, htK⟩ := by
            simpa only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop] using hmem
          exact ⟨⟨U, Finset.mem_union_left C hU_mem, htU⟩, htK⟩
        · have ht_J₀ : t ∈ J₀.toSet := by
            rw [HalfOpenInterval.toSet_def, Set.mem_Ico]; exact ⟨hJ₀lo ▸ (not_lt.mp hta), ht.2⟩
          have ht_A₀ : t ∈ A₀.toSet := by
            rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at ht_J₀ ⊢
            exact ⟨hA₀lo ▸ hJ₀lo ▸ ht_J₀.1, ht_J₀.2.trans_le (hA₀hi ▸ hJ₀hi)⟩
          exact ⟨⟨J₀, Finset.mem_union_right used hJ₀, ht_J₀⟩, hK_split ▸ Or.inr ht_A₀⟩
    · rcases Finset.mem_union.mp hUC with hU_mem | hJ_mem
      · exact (hU U hU_mem).imp_right (·.trans (Set.Ico_subset_Ico_right (hJ₀lo ▸ J₀.lt.le)))
      · by_cases hUJ₀ : U = J₀
        · subst hUJ₀; rw [HalfOpenInterval.toSet_def]
          exact Or.inr (Set.Ico_subset_Ico_left (ha1.trans hJ₀lo.symm.le))
        · refine Or.inl ?_; rw [hK_split, Set.disjoint_union_right]
          exact ⟨hC_disj_ico U hJ_mem, Set.disjoint_left.mpr fun t htU htA₀ ↦
            Set.disjoint_left.mp (hC_disj hJ_mem hJ₀ hUJ₀) htU
              (hinterA₀ ▸ ⟨Set.mem_biUnion hJ_mem htU, htA₀⟩)⟩

private lemma stepInterval_spec {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L) (P : LambdaPart H L)
    {used pending : Finset HalfOpenInterval} (hInv : MicroInv P.S₀ δ H L used pending)
    {I : HalfOpenInterval} (hI : I ∈ pending) :
    let C := stepInterval P.S₀ H L I used
    (∀ J ∈ C, ∃ K ∈ P.S₀, J.toSet ⊆ K.toSet ∧ L J.lo = 1 - H I.lo) ∧
    Set.Pairwise (C : Set HalfOpenInterval) (fun A B ↦ Disjoint A.toSet B.toSet) ∧
    (∀ J ∈ C, ∀ U ∈ used, Disjoint J.toSet U.toSet) ∧
    (∑ J ∈ C, J.len = ((1 - H I.lo) / H I.lo) * I.len) ∧
    MicroInv P.S₀ δ H L (fUnion used C) (fUnion (fErase pending I) C) := by
  classical
  intro C; set y := H I.lo
  have hy_gt : 1 / 2 < y := hInv.pending_H_gt I hI
  have hy_Icc : y ∈ Set.Icc δ 1 :=
    (s0_const_of_subset hδ hHL P (hInv.used_sub_S0 I (hInv.pending_sub hI))).2.1 hy_gt
  let S_L : Finset HalfOpenInterval := P.S₀.filter (fun K ↦ L K.lo = 1 - y)
  let avail : Finset HalfOpenInterval := HalfOpenInterval.diffFinset S_L used
  have havail_disj : Set.Pairwise (avail : Set HalfOpenInterval)
      (fun A B ↦ Disjoint A.toSet B.toSet) :=
    HalfOpenInterval.pairwiseDisjoint_diffFinset (P.disj.mono (Finset.filter_subset _ _))
  have hS_L_sub_used : (⋃ U ∈ used.filter (fun U ↦ L U.lo = 1 - y), U.toSet) ⊆
      ⋃ K ∈ S_L, K.toSet := fun t ht ↦ by
    simp only [S_L, Set.mem_iUnion, Finset.mem_filter, exists_prop] at ht ⊢
    obtain ⟨U, ⟨hU, hLU⟩, htU⟩ := ht; obtain ⟨K, hK, hUK⟩ := hInv.used_sub_S0 U hU
    obtain ⟨_, cL, hc⟩ := P.const K hK
    exact ⟨K, ⟨hK, ((hc K.lo (halfOpenInterval_lo_mem K)).2.trans
      (hc U.lo (hUK (halfOpenInterval_lo_mem U))).2.symm).trans hLU⟩, hUK htU⟩
  have havail_union : (⋃ A ∈ avail, A.toSet) =
      (⋃ K ∈ S_L, K.toSet) \ (⋃ U ∈ used.filter (fun U ↦ L U.lo = 1 - y), U.toSet) := by
    rw [HalfOpenInterval.biUnion_diffFinset]; ext t
    simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨K, hK, htK⟩, hnot⟩
      exact ⟨⟨K, hK, htK⟩, fun ⟨U, hUf, htU⟩ ↦ hnot ⟨U, (Finset.mem_filter.mp hUf).1, htU⟩⟩
    · rintro ⟨⟨K, hK, htK⟩, hnot⟩; obtain ⟨hKS, hLK⟩ := Finset.mem_filter.mp hK
      refine ⟨⟨K, hK, htK⟩, fun ⟨U, hU, htU⟩ ↦ ?_⟩
      obtain ⟨K', hK', hUK'⟩ := hInv.used_sub_S0 U hU
      obtain rfl : K = K' := by
        by_contra hne; exact Set.disjoint_left.mp (P.disj hKS hK' hne) htK (hUK' htU)
      have hLU : L U.lo = 1 - y :=
        ((s0_const_of_subset hδ hHL P ⟨K, hKS, Set.Subset.rfl⟩).1 U.lo
          (hUK' (halfOpenInterval_lo_mem U))).2.trans hLK
      exact hnot ⟨U, Finset.mem_filter.mpr ⟨hU, hLU⟩, htU⟩
  have havail_sum : ∑ A ∈ avail, A.len =
      (∑ K ∈ S_L, K.len) - (∑ U ∈ used.filter (fun U ↦ L U.lo = 1 - y), U.len) := by
    have hne_S_L : volume (⋃ K ∈ S_L, K.toSet) ≠ ⊤ := by
      rw [volume_biUnion_halfOpenInterval _ _ (P.disj.mono (Finset.filter_subset _ _))]
      exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
    have hunion : (⋃ U ∈ used.filter (fun U ↦ L U.lo = 1 - y), U.toSet) ∪
        (⋃ A ∈ avail, A.toSet) = ⋃ K ∈ S_L, K.toSet := by
      rw [havail_union, Set.union_sdiff_cancel hS_L_sub_used]
    have hadd := measureReal_union (by rw [havail_union]; exact disjoint_sdiff_self_right)
      (Finset.measurableSet_biUnion _ fun A _ ↦ HalfOpenInterval.measurableSet A)
      (ne_top_of_le_ne_top hne_S_L (measure_mono hS_L_sub_used))
      (ne_top_of_le_ne_top hne_S_L (by rw [havail_union]; exact measure_mono Set.sdiff_subset))
    rw [hunion, volume_real_biUnion_halfOpenInterval _ _ (P.disj.mono (Finset.filter_subset _ _)),
      volume_real_biUnion_halfOpenInterval _ _ (hInv.used_disj.mono (Finset.filter_subset _ _)),
      volume_real_biUnion_halfOpenInterval _ _ havail_disj] at hadd; linarith
  have husedH_le : ∑ U ∈ used.filter (fun U ↦ H U.lo = y), U.len ≤
      ∑ K ∈ P.S₀.filter (fun K ↦ H K.lo = y), K.len := by
    have hsub : (⋃ U ∈ used.filter (fun U ↦ H U.lo = y), U.toSet) ⊆
        ⋃ K ∈ P.S₀.filter (fun K ↦ H K.lo = y), K.toSet := fun t ht ↦ by
      simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop] at ht ⊢
      obtain ⟨U, ⟨hU, hHU⟩, htU⟩ := ht; obtain ⟨K, hK, hUK⟩ := hInv.used_sub_S0 U hU
      obtain ⟨cH, _, hc⟩ := P.const K hK
      exact ⟨K, ⟨hK, ((hc K.lo (halfOpenInterval_lo_mem K)).1.trans
        (hc U.lo (hUK (halfOpenInterval_lo_mem U))).1.symm).trans hHU⟩, hUK htU⟩
    have hne : volume (⋃ K ∈ P.S₀.filter (fun K ↦ H K.lo = y), K.toSet) ≠ ⊤ := by
      rw [volume_biUnion_halfOpenInterval _ _ (P.disj.mono (Finset.filter_subset _ _))]
      exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.ofReal_ne_top
    have hmono := measureReal_mono hsub hne
    rwa [volume_real_biUnion_halfOpenInterval _ _ (hInv.used_disj.mono (Finset.filter_subset _ _)),
      volume_real_biUnion_halfOpenInterval _ _ (P.disj.mono (Finset.filter_subset _ _))] at hmono
  have hcond4_y := cond4_S0_eq hδ hHL P hy_Icc
  have hM0 : 0 ≤ ((1 - y) / y) * I.len :=
    mul_nonneg (div_nonneg (by linarith [hy_Icc.2]) (by linarith [hy_Icc.1])) I.len_nonneg
  have hMS : ((1 - y) / y) * I.len ≤ ∑ A ∈ avail, A.len := by
    have hI_le : I.len ≤ ∑ J ∈ pending.filter (fun J ↦ H J.lo = y), J.len :=
      Finset.single_le_sum (fun J _ ↦ J.len_nonneg) (Finset.mem_filter.mpr ⟨hI, rfl⟩)
    have hbal := hInv.balance y hy_Icc
    have hq0 : 0 ≤ (1 - y) / y := div_nonneg (by linarith [hy_Icc.2]) (by linarith [hy_Icc.1])
    linarith [mul_le_mul_of_nonneg_left hI_le hq0, mul_le_mul_of_nonneg_left husedH_le hq0]
  have hC_def : C = HalfOpenInterval.selectMeasure avail (((1 - y) / y) * I.len) := rfl
  obtain ⟨hC_sub, hC_disj, hC_sum⟩ :=
    hC_def ▸ HalfOpenInterval.selectMeasure_spec havail_disj hM0 hMS
  have hC_S0 : ∀ J ∈ C, ∃ K ∈ P.S₀, J.toSet ⊆ K.toSet ∧ L J.lo = 1 - y := fun J hJ ↦ by
    obtain ⟨A, hA, hJA⟩ := hC_sub J hJ
    obtain ⟨K, hK, hAK⟩ := HalfOpenInterval.mem_diffFinset_subset hA
    obtain ⟨hKS₀, hLK⟩ := Finset.mem_filter.mp hK
    have hJL : L J.lo = L K.lo :=
      ((s0_const_of_subset hδ hHL P ⟨K, hKS₀, Set.Subset.rfl⟩).1 J.lo
        (hAK (hJA (halfOpenInterval_lo_mem J)))).2
    exact ⟨K, hKS₀, hJA.trans hAK, hJL.trans hLK⟩
  have hC_disj_used : ∀ J ∈ C, ∀ U ∈ used, Disjoint J.toSet U.toSet := fun J hJ U hU ↦ by
    obtain ⟨A, hA, hJA⟩ := hC_sub J hJ; rw [Set.disjoint_left]; intro t htJ htU
    have htA : t ∈ ⋃ A' ∈ avail, A'.toSet := Set.mem_biUnion hA (hJA htJ)
    rw [HalfOpenInterval.biUnion_diffFinset] at htA; exact htA.2 (Set.mem_biUnion hU htU)
  refine ⟨hC_S0, hC_disj, hC_disj_used, hC_sum, ?_⟩
  rw [fUnion_eq, fErase_eq, fUnion_eq]
  have hdisj_uC : Disjoint used C := Finset.disjoint_left.mpr fun U hU hUC ↦
    disjoint_finset_of_disjoint_toSet (hC_disj_used U hUC U hU) rfl
  have hdisj_pC : Disjoint (pending.erase I) C :=
    Disjoint.mono_left ((Finset.erase_subset I pending).trans hInv.pending_sub) hdisj_uC
  refine ⟨Finset.union_subset_union_left ((Finset.erase_subset I pending).trans hInv.pending_sub),
    ?_, fun U hU ↦ (Finset.mem_union.mp hU).elim (hInv.used_sub_S0 U)
      (fun h ↦ let ⟨K, hK, hJK, _⟩ := hC_S0 U h; ⟨K, hK, hJK⟩), fun J hJ ↦ ?_, fun z hz ↦ ?_,
    fun K hK ↦ ?_⟩
  · rw [Finset.coe_union, Set.pairwise_union]
    exact ⟨hInv.used_disj, hC_disj, fun U hU J hJ _ ↦
      ⟨(hC_disj_used J hJ U hU).symm, hC_disj_used J hJ U hU⟩⟩
  · rcases Finset.mem_union.mp hJ with hJ | hJ
    · exact hInv.pending_H_gt J (Finset.erase_subset I pending hJ)
    · obtain ⟨K, hK, hJK, hLJ⟩ := hC_S0 J hJ
      linarith [(s0_const_of_subset hδ hHL P ⟨K, hK, hJK⟩).2.2 (by rw [hLJ]; linarith [hy_Icc.1])]
  · have husedL : ∑ U ∈ (used ∪ C).filter (fun U ↦ L U.lo = 1 - z), U.len =
        (∑ U ∈ used.filter (fun U ↦ L U.lo = 1 - z), U.len) +
        (if z = y then ∑ J ∈ C, J.len else 0) := by
      rw [Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hdisj_uC)]
      congr 1; split_ifs with hzy
      · subst hzy
        rw [Finset.filter_true_of_mem fun J hJ ↦ by obtain ⟨_, _, _, hLJ⟩ := hC_S0 J hJ; exact hLJ]
      · rw [Finset.filter_eq_empty_iff.mpr fun J hJ heq ↦ by
          obtain ⟨_, _, _, hLJ⟩ := hC_S0 J hJ; exact hzy (by linarith)]
        simp
    have husedH : ∑ U ∈ (used ∪ C).filter (fun U ↦ H U.lo = z), U.len =
        (∑ U ∈ used.filter (fun U ↦ H U.lo = z), U.len) +
        (∑ J ∈ C.filter (fun J ↦ H J.lo = z), J.len) := by
      rw [Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hdisj_uC)]
    have hpendH : ∑ J ∈ ((pending.erase I) ∪ C).filter (fun J ↦ H J.lo = z), J.len =
        (∑ J ∈ pending.filter (fun J ↦ H J.lo = z), J.len) -
        (if z = y then I.len else 0) + (∑ J ∈ C.filter (fun J ↦ H J.lo = z), J.len) := by
      rw [Finset.filter_union, Finset.sum_union (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hdisj_pC)]
      congr 1; split_ifs with hzy
      · have hfeq : (pending.erase I).filter (fun J ↦ H J.lo = z) =
            (pending.filter (fun J ↦ H J.lo = z)).erase I := by
          ext J; simp [Finset.mem_erase, Finset.mem_filter]; tauto
        rw [hfeq]; linarith [Finset.add_sum_erase (pending.filter (fun J ↦ H J.lo = z))
          HalfOpenInterval.len (Finset.mem_filter.mpr ⟨hI, hzy.symm⟩)]
      · have hfeq : (pending.erase I).filter (fun J ↦ H J.lo = z) =
            pending.filter (fun J ↦ H J.lo = z) := by
          ext J; simp only [Finset.mem_filter, Finset.mem_erase]
          refine ⟨fun ⟨⟨_, hJp⟩, hJz⟩ ↦ ⟨hJp, hJz⟩, fun ⟨hJp, hJz⟩ ↦ ⟨⟨fun heq ↦ ?_, hJp⟩, hJz⟩⟩
          subst heq
          exact hzy hJz.symm
        rw [hfeq, sub_zero]
    have hz_ne : z ≠ 0 := by linarith [hz.1]
    rw [husedL, husedH, hpendH]; have hbal := hInv.balance z hz
    by_cases hzy : z = y
    · subst hzy; rw [ite_val_eq rfl, ite_val_eq rfl, hC_sum]; field_simp at hbal ⊢; linarith
    · rw [ite_zero_eq hzy, ite_zero_eq hzy]; field_simp at hbal ⊢; linarith
  · obtain ⟨a, ha1, ha2, hinter, hU⟩ := hInv.prefix_inv K hK
    refine prefix_inv_union hC_disj hC_disj_used ha1 ha2 hinter hU ?_
    by_cases hK_match : L K.lo = 1 - y ∧ a < K.hi
    · have hK_SL : K ∈ S_L := Finset.mem_filter.mpr ⟨hK, hK_match.1⟩
      obtain ⟨M, hM_avail, hKM, hMa, hMhi⟩ :=
        HalfOpenInterval.mem_diffFinset_of_prefix hK_SL ha1 hK_match.2 hU
      have hM_sub : M.toSet ⊆ Set.Ico a K.hi := fun t ht ↦ by
        have ht_av := havail_union ▸ Set.mem_biUnion hM_avail ht
        have htK : t ∈ K.toSet := by
          rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at ht ⊢; exact ⟨hKM.trans ht.1, hMhi ▸ ht.2⟩
        rw [HalfOpenInterval.toSet_def] at htK; rw [Set.mem_Ico]
        refine ⟨by_contra fun hta ↦ ?_, htK.2⟩; push Not at hta
        have hmem : t ∈ (⋃ U ∈ used, U.toSet) ∩ K.toSet :=
          hinter ▸ (⟨htK.1, hta⟩ : t ∈ Set.Ico K.lo a)
        obtain ⟨U, hU_mem, htU⟩ := by
          simpa only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop] using hmem.1
        obtain ⟨K', hK', hUK'⟩ := hInv.used_sub_S0 U hU_mem
        obtain rfl : K = K' := by
          by_contra hne; exact Set.disjoint_left.mp (P.disj hK hK' hne) htK (hUK' htU)
        have hLU : L U.lo = 1 - y :=
          ((s0_const_of_subset hδ hHL P ⟨K, hK, Set.Subset.rfl⟩).1 U.lo
            (hUK' (halfOpenInterval_lo_mem U))).2.trans hK_match.1
        exact ht_av.2 (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hU_mem, hLU⟩) htU)
      let A₀ : HalfOpenInterval := ⟨a, K.hi, K.nonneg.trans ha1, hK_match.2⟩
      have hA₀_eq : A₀ = M :=
        HalfOpenInterval.ext (le_antisymm (hM_sub (halfOpenInterval_lo_mem M)).1 hMa) hMhi.symm
      have hA₀_mem : A₀ ∈ avail := hA₀_eq ▸ hM_avail
      have hpref := hC_def ▸ HalfOpenInterval.selectMeasure_prefix
        havail_disj (((1 - y) / y) * I.len) hM0 hMS A₀ hA₀_mem
      have hC_disj_ico : ∀ J ∈ C, Disjoint J.toSet (Set.Ico K.lo a) := fun J hJ ↦
        Disjoint.mono_right (hinter ▸ Set.inter_subset_left) (Set.disjoint_iUnion_right.mpr fun U ↦
          Set.disjoint_iUnion_right.mpr fun hU_mem ↦ hC_disj_used J hJ U hU_mem)
      have hK_split : K.toSet = Set.Ico K.lo a ∪ A₀.toSet := by
        rw [HalfOpenInterval.toSet_def, HalfOpenInterval.toSet_def]
        exact (Set.Ico_union_Ico_eq_Ico ha1 hK_match.2.le).symm
      rcases hpref with hdisjA₀ | ⟨J₀, hJ₀, hJ₀lo, hJ₀hi, hinterA₀⟩
      · exact Or.inl fun J hJ ↦ by
          rw [hK_split, Set.disjoint_union_right]; exact ⟨hC_disj_ico J hJ, hdisjA₀ J hJ⟩
      · exact Or.inr ⟨A₀, J₀, rfl, rfl, hK_split, hJ₀, hJ₀lo, hJ₀hi, hinterA₀⟩
    · refine Or.inl fun J hJ ↦ ?_; obtain ⟨K', hK', hJK', hLJ⟩ := hC_S0 J hJ
      by_cases hKK' : K' = K
      · obtain rfl := hKK'
        have hLK' : L K'.lo = 1 - y :=
          ((s0_const_of_subset hδ hHL P ⟨K', hK', Set.Subset.rfl⟩).1 J.lo
            (hJK' (halfOpenInterval_lo_mem J))).2.symm.trans hLJ
        have ha_eq : a = K'.hi := by
          by_contra hne; exact hK_match ⟨hLK', lt_of_le_of_ne ha2 hne⟩
        rw [Set.disjoint_left]; intro t htJ htK
        have hmem : t ∈ (⋃ U ∈ used, U.toSet) ∩ K'.toSet :=
          hinter ▸ (ha_eq ▸ htK : t ∈ Set.Ico K'.lo a)
        obtain ⟨U, hU_mem, htU⟩ := by
          simpa only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop] using hmem.1
        exact Set.disjoint_left.mp (hC_disj_used J hJ U hU_mem) htJ htU
      · exact (P.disj hK' hK hKK').mono_left hJK'

private lemma stepList_spec_aux {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L) (P : LambdaPart H L)
    (xs : List HalfOpenInterval) (hnd : xs.Nodup)
    (used acc : Finset HalfOpenInterval) (hdisj_acc : Disjoint (fToFinset xs) acc)
    (hInv : MicroInv P.S₀ δ H L used (fUnion (fToFinset xs) acc)) :
    let res := stepList P.S₀ H L xs used
    let nextLevel := fBiUnion (fToFinset xs) res.2
    res.1 = fUnion used nextLevel ∧ Disjoint used nextLevel ∧
    Set.Pairwise (fToFinset xs : Set HalfOpenInterval)
      (fun I₁ I₂ ↦ Disjoint (res.2 I₁) (res.2 I₂)) ∧
    (∀ I, I ∉ fToFinset xs → res.2 I = ∅) ∧
    (∀ I ∈ fToFinset xs,
      (∀ J ∈ res.2 I, J.toSet ⊆ {t : ℝ | 0 ≤ t ∧ L t = 1 - H I.lo}) ∧
      (∑ J ∈ res.2 I, J.len = ((1 - H I.lo) / H I.lo) * I.len)) ∧
    MicroInv P.S₀ δ H L res.1 (fUnion nextLevel acc) := by
  classical
  induction xs generalizing used acc with
  | nil =>
      dsimp only
      rw [fToFinset_eq, fBiUnion_eq, fUnion_eq, fUnion_eq] at *
      simp only [stepList, List.toFinset_nil, Finset.biUnion_empty, Finset.union_empty,
        Finset.empty_union, Finset.coe_empty, Set.pairwise_empty, Finset.disjoint_empty_right,
        Finset.notMem_empty, implies_true, IsEmpty.forall_iff, true_and] at hInv ⊢
      exact hInv
  | @cons I rest ih =>
      dsimp only
      rw [fToFinset_eq] at hdisj_acc
      rw [fToFinset_eq, fUnion_eq] at hInv
      rw [fToFinset_eq, fBiUnion_eq, fUnion_eq, fUnion_eq]
      obtain ⟨hI_not, hnd_rest⟩ := List.nodup_cons.mp hnd
      have hI_mem_cons : I ∈ (I :: rest).toFinset := List.mem_toFinset.mpr List.mem_cons_self
      have hI_mem : I ∈ (I :: rest).toFinset ∪ acc := Finset.mem_union_left _ hI_mem_cons
      have hI_not_fin : I ∉ rest.toFinset := fun h ↦ hI_not (List.mem_toFinset.mp h)
      have hI_not_acc : I ∉ acc := Finset.disjoint_left.mp hdisj_acc hI_mem_cons
      have h_erase : ((I :: rest).toFinset ∪ acc).erase I = rest.toFinset ∪ acc := by
        ext J; simp only [Finset.mem_erase, Finset.mem_union, List.toFinset_cons, Finset.mem_insert]
        constructor
        · rintro ⟨hne, (rfl | hJ) | hJ⟩
          · exact absurd rfl hne
          · exact Or.inl hJ
          · exact Or.inr hJ
        · rintro (hJ | hJ)
          · exact ⟨fun heq ↦ hI_not_fin (heq ▸ hJ), Or.inl (Or.inr hJ)⟩
          · exact ⟨fun heq ↦ hI_not_acc (heq ▸ hJ), Or.inr hJ⟩
      have hspec1 := stepInterval_spec hδ hHL P hInv hI_mem
      dsimp only at hspec1
      rw [fUnion_eq, fErase_eq, fUnion_eq] at hspec1
      obtain ⟨hC_S0, _, hC_disj_used, hC_sum, hInv'⟩ := hspec1
      rw [h_erase, Finset.union_assoc] at hInv'
      let C := stepInterval P.S₀ H L I used
      have hdisj_uC : Disjoint used C := Finset.disjoint_left.mpr fun U hU hUC ↦
        disjoint_finset_of_disjoint_toSet (hC_disj_used U hUC U hU) rfl
      have hrest_sub : rest.toFinset ⊆ (I :: rest).toFinset := fun J hJ ↦
        List.mem_toFinset.mpr (List.mem_cons_of_mem I (List.mem_toFinset.mp hJ))
      have hrest_sub_used : rest.toFinset ⊆ used := fun J hJ ↦
        hInv.pending_sub (Finset.mem_union_left _ (hrest_sub hJ))
      have hdisj_rest_accC : Disjoint (fToFinset rest) (acc ∪ C) := by
        rw [fToFinset_eq, Finset.disjoint_union_right]
        exact ⟨Disjoint.mono_left hrest_sub hdisj_acc,
          Disjoint.mono_left hrest_sub_used hdisj_uC⟩
      have hspec2 := ih hnd_rest (fUnion used C) (acc ∪ C) hdisj_rest_accC
        (by rw [fToFinset_eq, fUnion_eq, fUnion_eq]; exact hInv')
      dsimp only at hspec2
      rw [fToFinset_eq, fBiUnion_eq, fUnion_eq, fUnion_eq, fUnion_eq] at hspec2
      obtain ⟨ih_eq, ih_disj, ih_pair, ih_out, ih_spec, ih_inv⟩ := hspec2
      let res := stepList P.S₀ H L (I :: rest) used
      have h_res1 : res.1 = (stepList P.S₀ H L rest (used ∪ C)).1 := by
        dsimp [res, stepList]; rw [fUnion_eq]
      have h_res2 : ∀ J, res.2 J =
          if J = I then C else (stepList P.S₀ H L rest (used ∪ C)).2 J := fun J ↦ by
        dsimp [res, stepList]; rw [fUnion_eq]
      have h_child_eq : ∀ J ∈ rest.toFinset, res.2 J = (stepList P.S₀ H L rest (used ∪ C)).2 J :=
        fun J hJ ↦ by
          rw [h_res2 J, ite_val_neg (show J ≠ I from fun heq ↦ hI_not_fin (heq ▸ hJ))]
      have h_next_eq : (I :: rest).toFinset.biUnion res.2 =
          C ∪ rest.toFinset.biUnion (stepList P.S₀ H L rest (used ∪ C)).2 := by
        rw [List.toFinset_cons, Finset.biUnion_insert]
        have hI_res : res.2 I = C := by rw [h_res2 I, ite_val_eq rfl]
        rw [hI_res, Finset.biUnion_congr rfl h_child_eq]
      change res.1 = used ∪ (I :: rest).toFinset.biUnion res.2 ∧
        Disjoint used ((I :: rest).toFinset.biUnion res.2) ∧
        Set.Pairwise ((I :: rest).toFinset : Set HalfOpenInterval)
          (fun I₁ I₂ ↦ Disjoint (res.2 I₁) (res.2 I₂)) ∧
        (∀ J, J ∉ (I :: rest).toFinset → res.2 J = ∅) ∧
        (∀ J ∈ (I :: rest).toFinset,
          (∀ K ∈ res.2 J, K.toSet ⊆ {t : ℝ | 0 ≤ t ∧ L t = 1 - H J.lo}) ∧
          (∑ K ∈ res.2 J, K.len = ((1 - H J.lo) / H J.lo) * J.len)) ∧
        MicroInv P.S₀ δ H L res.1 ((I :: rest).toFinset.biUnion res.2 ∪ acc)
      rw [h_next_eq]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h_res1, ih_eq, Finset.union_assoc]
      · exact Finset.disjoint_union_right.mpr
          ⟨hdisj_uC, Disjoint.mono_left Finset.subset_union_left ih_disj⟩
      · intro J₁ hJ₁ J₂ hJ₂ hne
        simp only [Finset.mem_coe, List.toFinset_cons, Finset.mem_insert] at hJ₁ hJ₂
        rcases hJ₁ with rfl | hJ₁ <;> rcases hJ₂ with rfl | hJ₂
        · exact absurd rfl hne
        · have h1 : res.2 J₁ = C := by rw [h_res2 J₁, ite_val_eq rfl]
          rw [h1, h_child_eq J₂ hJ₂]
          exact Disjoint.mono_right (Finset.subset_biUnion_of_mem _ hJ₂)
            (Disjoint.mono_left Finset.subset_union_right ih_disj)
        · have h2 : res.2 J₂ = C := by rw [h_res2 J₂, ite_val_eq rfl]
          rw [h2, h_child_eq J₁ hJ₁]
          exact (Disjoint.mono_right (Finset.subset_biUnion_of_mem _ hJ₁)
            (Disjoint.mono_left Finset.subset_union_right ih_disj)).symm
        · rw [h_child_eq J₁ hJ₁, h_child_eq J₂ hJ₂]; exact ih_pair hJ₁ hJ₂ hne
      · intro J hJ; simp only [List.toFinset_cons, Finset.mem_insert, not_or] at hJ
        rw [h_res2 J, ite_val_neg hJ.1]; exact ih_out J hJ.2
      · intro J hJ; simp only [List.toFinset_cons, Finset.mem_insert] at hJ
        rcases hJ with rfl | hJ
        · have h1 : res.2 J = C := by rw [h_res2 J, ite_val_eq rfl]
          rw [h1]; refine ⟨fun K hK ↦ ?_, hC_sum⟩
          obtain ⟨K₀, hK₀, hKK₀, hLK⟩ := hC_S0 K hK; intro t ht
          have ht0 : 0 ≤ t := by
            have := hKK₀ ht; rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at this
            exact K₀.nonneg.trans this.1
          exact ⟨ht0, ((s0_const_of_subset hδ hHL P ⟨K₀, hK₀, hKK₀⟩).1 t ht).2.trans hLK⟩
        · rw [h_child_eq J hJ]; exact ih_spec J hJ
      · rw [h_res1]
        have hunion_eq :
            C ∪ rest.toFinset.biUnion (stepList P.S₀ H L rest (used ∪ C)).2 ∪ acc =
            rest.toFinset.biUnion (stepList P.S₀ H L rest (used ∪ C)).2 ∪ (acc ∪ C) := by
          ext K; simp only [Finset.mem_union]; tauto
        rw [hunion_eq]; exact ih_inv

private lemma stepList_spec {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L) (P : LambdaPart H L)
    (xs : List HalfOpenInterval) (hnd : xs.Nodup)
    (used : Finset HalfOpenInterval) (hInv : MicroInv P.S₀ δ H L used (fToFinset xs)) :
    let res := stepList P.S₀ H L xs used
    let nextLevel := fBiUnion (fToFinset xs) res.2
    res.1 = fUnion used nextLevel ∧ Disjoint used nextLevel ∧
    Set.Pairwise (fToFinset xs : Set HalfOpenInterval)
      (fun I₁ I₂ ↦ Disjoint (res.2 I₁) (res.2 I₂)) ∧
    (∀ I, I ∉ fToFinset xs → res.2 I = ∅) ∧
    (∀ I ∈ fToFinset xs,
      (∀ J ∈ res.2 I, J.toSet ⊆ {t : ℝ | 0 ≤ t ∧ L t = 1 - H I.lo}) ∧
      (∑ J ∈ res.2 I, J.len = ((1 - H I.lo) / H I.lo) * I.len)) ∧
    MicroInv P.S₀ δ H L res.1 nextLevel := by
  classical
  have haux := stepList_spec_aux hδ hHL P xs hnd used ∅
    (Finset.disjoint_empty_right (fToFinset xs))
    (by rw [fUnion_eq, Finset.union_empty]; exact hInv)
  dsimp only at haux ⊢
  rwa [fUnion_eq _ ∅, Finset.union_empty] at haux

private structure ForestBuildState where
  cur : Finset HalfOpenInterval
  used : Finset HalfOpenInterval
  childMap : HalfOpenInterval → Finset HalfOpenInterval

private noncomputable def buildState
    (S₀ : Finset HalfOpenInterval) (H L : ℝ → ℝ) : ℕ → ForestBuildState
  | 0 => by
      classical
      let l0 := S₀.filter (fun I ↦ 1 / 2 < H I.lo ∧ L I.lo = 1 / 2)
      exact ⟨l0, l0, fun _ ↦ ∅⟩
  | i + 1 =>
      let prev := buildState S₀ H L i
      let res := stepList S₀ H L prev.cur.toList prev.used
      ⟨fBiUnion prev.cur res.2, res.1, res.2⟩

private lemma buildState_spec {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L) (P : LambdaPart H L) (i : ℕ) :
    let st := buildState P.S₀ H L i
    MicroInv P.S₀ δ H L st.used st.cur ∧
    (∀ j < i, (buildState P.S₀ H L j).cur ⊆ st.used) ∧
    (∀ j < i, Disjoint (buildState P.S₀ H L j).cur st.cur) := by
  classical
  induction i with
  | zero =>
      let l0 := P.S₀.filter (fun I ↦ 1 / 2 < H I.lo ∧ L I.lo = 1 / 2)
      refine ⟨⟨Set.Subset.rfl, P.disj.mono (Finset.filter_subset _ _),
        fun U hU ↦ ⟨U, Finset.filter_subset _ _ hU, Set.Subset.rfl⟩,
        fun I hI ↦ (Finset.mem_filter.mp hI).2.1, fun y hy ↦ ?_, fun K hK ↦ ?_⟩,
        fun j hj ↦ absurd hj (Nat.not_lt_zero j), fun j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
      · have h0 : l0.filter (fun U ↦ L U.lo = 1 - y) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun U hU ↦ by
            rw [(Finset.mem_filter.mp hU).2.2]; linarith [hy.1]
        change (∑ U ∈ l0.filter (fun U ↦ L U.lo = 1 - y), U.len) +
            ((1 - y) / y) * (∑ I ∈ l0.filter (fun I ↦ H I.lo = y), I.len) =
          ((1 - y) / y) * (∑ U ∈ l0.filter (fun U ↦ H U.lo = y), U.len)
        rw [h0, Finset.sum_empty, zero_add]
      · by_cases hKl0 : K ∈ l0
        · refine ⟨K.hi, K.lt.le, le_rfl, ?_, fun U hU ↦ ?_⟩
          · ext t
            simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, HalfOpenInterval.toSet_def]
            exact ⟨fun ⟨_, htK⟩ ↦ htK, fun htK ↦ ⟨⟨K, hKl0, htK⟩, htK⟩⟩
          · by_cases hUK : U = K
            · subst hUK; rw [HalfOpenInterval.toSet_def]; exact Or.inr Set.Subset.rfl
            · exact Or.inl (P.disj (Finset.filter_subset _ _ hU) hK hUK)
        · refine ⟨K.lo, le_rfl, K.lt.le, ?_, fun U hU ↦ ?_⟩
          · ext t; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Set.Ico_self,
              Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨U, hU, htU⟩ htK
            exact Set.disjoint_left.mp (P.disj (Finset.filter_subset _ _ hU) hK
              (fun heq ↦ hKl0 (heq ▸ hU))) htU htK
          · exact Or.inl (P.disj (Finset.filter_subset _ _ hU) hK (fun heq ↦ hKl0 (heq ▸ hU)))
  | succ i ih =>
      obtain ⟨ih_inv, ih_sub, ih_disj⟩ := ih; let prev := buildState P.S₀ H L i
      have hspec := stepList_spec hδ hHL P prev.cur.toList (Finset.nodup_toList prev.cur) prev.used
        (by simpa [fToFinset_eq] using ih_inv)
      dsimp only at hspec
      rw [fToFinset_eq, Finset.toList_toFinset, fUnion_eq] at hspec
      obtain ⟨h_eq, h_disj, _, _, _, h_inv'⟩ := hspec
      refine ⟨h_inv', fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · change (buildState P.S₀ H L j).cur ⊆ (stepList P.S₀ H L prev.cur.toList prev.used).1
        rw [h_eq]; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact (ih_sub j hlt).trans Finset.subset_union_left
        · exact ih_inv.pending_sub.trans Finset.subset_union_left
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Disjoint.mono_left (ih_sub j hlt) h_disj
        · exact Disjoint.mono_left ih_inv.pending_sub h_disj

private noncomputable def getLambdaPart {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hHL : IsLambdaDeltaPair δ k H L) : LambdaPart H L :=
  let part := hHL.1.exists_interval_partition
  ⟨part.choose, part.choose_spec.choose, part.choose_spec.choose_spec.1,
    part.choose_spec.choose_spec.2.1, part.choose_spec.choose_spec.2.2.1,
    part.choose_spec.choose_spec.2.2.2.1, part.choose_spec.choose_spec.2.2.2.2⟩

private noncomputable def bellmanForestOfPart
    {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ} (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L)
    (hpos : 0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) (P : LambdaPart H L) :
    BellmanForest δ k H L := by
  classical
  let lvl : ℕ → Finset HalfOpenInterval := fun i ↦ (buildState P.S₀ H L i).cur
  let ch : HalfOpenInterval → Finset HalfOpenInterval := fun I ↦
    if h : ∃ i, I ∈ lvl i then (buildState P.S₀ H L (h.choose + 1)).childMap I else ∅
  have h_disj_lvl : ∀ i j, i ≠ j → Disjoint (lvl i) (lvl j) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (buildState_spec hδ hHL P j).2.2 i hlt
    · exact ((buildState_spec hδ hHL P i).2.2 j hgt).symm
  have h_ch_eq : ∀ i, ∀ I ∈ lvl i, ch I = (buildState P.S₀ H L (i + 1)).childMap I :=
    fun i I hI ↦ by
      have hex : ∃ j, I ∈ lvl j := ⟨i, hI⟩; dsimp only [ch]; split_ifs
      have hij : hex.choose = i := by
        by_contra hne; exact Finset.disjoint_left.mp (h_disj_lvl _ _ hne) hex.choose_spec hI
      rw [hij]
  exact
    { level := lvl, children := ch
      level_zero_nonempty := by
        simpa [lvl, buildState] using level_zero_nonempty_of_lambdaDelta hδ hHL hpos P
      level_succ := fun i ↦ by
        simp only [lvl, buildState, fBiUnion_eq]
        exact Finset.biUnion_congr rfl fun I hI ↦ (h_ch_eq i I hI).symm
      disjoint_levels := h_disj_lvl
      disjoint_children := fun i I₁ hI₁ I₂ hI₂ hne ↦ by
        dsimp only; rw [h_ch_eq i I₁ hI₁, h_ch_eq i I₂ hI₂]
        have hspec := stepList_spec hδ hHL P (lvl i).toList
          (Finset.nodup_toList (lvl i)) (buildState P.S₀ H L i).used
          (by simpa [lvl, fToFinset_eq] using (buildState_spec hδ hHL P i).1)
        dsimp only at hspec
        rw [fToFinset_eq, Finset.toList_toFinset] at hspec
        exact hspec.2.2.1 (by simpa [lvl] using hI₁) (by simpa [lvl] using hI₂) hne
      pairwiseDisjoint_vertices := fun A hA B hB hne ↦ by
        simp only [Set.mem_iUnion, Finset.mem_coe] at hA hB
        obtain ⟨i, hi⟩ := hA; obtain ⟨j, hj⟩ := hB; set m := max i j
        have hA_used : A ∈ (buildState P.S₀ H L m).used := by
          rcases lt_or_eq_of_le (le_max_left i j) with hlt | heq
          · exact (buildState_spec hδ hHL P m).2.1 i hlt hi
          · change A ∈ (buildState P.S₀ H L (max i j)).used
            rw [← heq]; exact (buildState_spec hδ hHL P i).1.pending_sub hi
        have hB_used : B ∈ (buildState P.S₀ H L m).used := by
          rcases lt_or_eq_of_le (le_max_right i j) with hlt | heq
          · exact (buildState_spec hδ hHL P m).2.1 j hlt hj
          · change B ∈ (buildState P.S₀ H L (max i j)).used
            rw [← heq]; exact (buildState_spec hδ hHL P j).1.pending_sub hj
        exact (buildState_spec hδ hHL P m).1.used_disj hA_used hB_used hne
      biUnion_level_zero := by
        ext x
        simp only [lvl, buildState, Set.mem_iUnion, Finset.mem_filter, exists_prop,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨I, ⟨hIS, hHI, hLI⟩, hxI⟩
          obtain ⟨hHx, hLx⟩ := (s0_const_of_subset hδ hHL P ⟨I, hIS, Set.Subset.rfl⟩).1 x hxI
          have hx0 : 0 ≤ x := by
            rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at hxI; exact I.nonneg.trans hxI.1
          exact ⟨hx0, hHx ▸ hHI, hLx.trans hLI⟩
        · rintro ⟨hx0, hHx, hLx⟩
          have hxM₀ : x < P.M₀ := by by_contra hge; push Not at hge; linarith [(P.tail x hge).1]
          have hx_ico : x ∈ Set.Ico 0 P.M₀ := ⟨hx0, hxM₀⟩; rw [← P.union, Set.mem_iUnion] at hx_ico
          obtain ⟨I, hI⟩ := hx_ico; simp only [Set.mem_iUnion, exists_prop] at hI
          obtain ⟨hIS, hxI⟩ := hI
          obtain ⟨hHx', hLx'⟩ := (s0_const_of_subset hδ hHL P ⟨I, hIS, Set.Subset.rfl⟩).1 x hxI
          exact ⟨I, ⟨hIS, hHx' ▸ hHx, hLx'.symm.trans hLx⟩, hxI⟩
      const_on_vertex := fun i I hI ↦ by
        have hInv := (buildState_spec hδ hHL P i).1
        obtain ⟨hconst, hIcc, _⟩ :=
          s0_const_of_subset hδ hHL P (hInv.used_sub_S0 I (hInv.pending_sub hI))
        exact ⟨H I.lo, hIcc (hInv.pending_H_gt I hI), fun t ht ↦ (hconst t ht).1⟩
      children_spec := fun i I hI x hx ↦ by
        rw [h_ch_eq i I hI]
        have hspec := stepList_spec hδ hHL P (lvl i).toList
          (Finset.nodup_toList (lvl i)) (buildState P.S₀ H L i).used
          (by simpa [lvl, fToFinset_eq] using (buildState_spec hδ hHL P i).1)
        dsimp only at hspec
        rw [fToFinset_eq, Finset.toList_toFinset] at hspec
        simpa [buildState, lvl, hx I.lo (halfOpenInterval_lo_mem I)] using
          hspec.2.2.2.2.1 I (by simpa [lvl] using hI)
      children_eq_empty_of_notMem := fun I hnot ↦ by
        dsimp only [ch]; split_ifs with h
        · exact absurd h.choose_spec (hnot h.choose)
        · rfl }

/-- Canonical Bellman forest `\mathcal{T}_{(H, L)}` constructed from `(H, L) \in \Lambda^\delta(k)`
with `\lambda(H > 1/2) > 0` via `HalfOpenInterval.diffFinset` and
`HalfOpenInterval.selectMeasure`. -/
noncomputable def bellmanForest {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L)
    (hpos : 0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) : BellmanForest δ k H L :=
  bellmanForestOfPart hδ hHL hpos (getLambdaPart hHL)

private lemma bellmanForestOfPart_uncovered_nhdsRight
    {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ} (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L)
    (hpos : 0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) (P : LambdaPart H L) {x : ℝ}
    (hx : x ∈ {z : ℝ | 0 ≤ z ∧ 1 / 2 < H z})
    (hx_not : x ∉ ⋃ I ∈ (bellmanForestOfPart hδ hHL hpos P).vertices, I.toSet) :
    ∃ b > x, Set.Ico x b ⊆ {z : ℝ | 0 ≤ z ∧ 1 / 2 < H z} \
      (⋃ I ∈ (bellmanForestOfPart hδ hHL hpos P).vertices, I.toSet) := by
  classical
  let F := bellmanForestOfPart hδ hHL hpos P
  have h_used_sub_V : ∀ m U, U ∈ (buildState P.S₀ H L m).used → U ∈ F.vertices := by
    intro m; induction m with
    | zero => intro U hU; exact Set.mem_iUnion.mpr ⟨0, hU⟩
    | succ m ihm =>
        intro U hU; let prev := buildState P.S₀ H L m
        have hspec := stepList_spec hδ hHL P prev.cur.toList
          (Finset.nodup_toList prev.cur) prev.used
          (by simpa [fToFinset_eq] using (buildState_spec hδ hHL P m).1)
        dsimp only at hspec
        rw [fToFinset_eq, Finset.toList_toFinset, fUnion_eq] at hspec
        have h_eq' : (buildState P.S₀ H L (m + 1)).used =
            prev.used ∪ (buildState P.S₀ H L (m + 1)).cur := hspec.1
        rw [h_eq', Finset.mem_union] at hU
        exact hU.elim (ihm U) (fun h ↦ Set.mem_iUnion.mpr ⟨m + 1, h⟩)
  obtain ⟨hx0, hxH⟩ := hx
  have hxM₀ : x < P.M₀ := by by_contra hge; push Not at hge; linarith [(P.tail x hge).1]
  have hx_ico : x ∈ Set.Ico 0 P.M₀ := ⟨hx0, hxM₀⟩; rw [← P.union, Set.mem_iUnion] at hx_ico
  obtain ⟨K, hK⟩ := hx_ico; simp only [Set.mem_iUnion, exists_prop] at hK
  obtain ⟨hKS, hxK⟩ := hK
  obtain ⟨hconst, _, _⟩ := s0_const_of_subset hδ hHL P ⟨K, hKS, Set.Subset.rfl⟩
  have hx_lt_hi : x < K.hi := by rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at hxK; exact hxK.2
  refine ⟨K.hi, hx_lt_hi, fun z hz_ico ↦ ⟨?_, ?_⟩⟩
  · have hzK : z ∈ K.toSet := by
      rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at hxK ⊢
      exact ⟨hxK.1.trans hz_ico.1, hz_ico.2⟩
    have hz0 : 0 ≤ z := by
      rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at hzK; exact K.nonneg.trans hzK.1
    exact ⟨hz0, by rw [(hconst z hzK).1, ← (hconst x hxK).1]; exact hxH⟩
  · intro hz_V
    simp only [BellmanForest.vertices_def, Set.mem_iUnion, Finset.mem_coe, exists_prop] at hz_V
    obtain ⟨I, ⟨n, hI⟩, hzI⟩ := hz_V
    have hI_used : I ∈ (buildState P.S₀ H L n).used :=
      (buildState_spec hδ hHL P n).1.pending_sub hI
    obtain ⟨a, _, _, hinter, _⟩ := (buildState_spec hδ hHL P n).1.prefix_inv K hKS
    have hxa : a ≤ x := by
      by_contra hax; push Not at hax
      have hx_inter : x ∈ (⋃ U ∈ (buildState P.S₀ H L n).used, U.toSet) ∩ K.toSet := by
        rw [hinter, Set.mem_Ico]; rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at hxK
        exact ⟨hxK.1, hax⟩
      obtain ⟨U, hU_used, hxU⟩ := by
        simpa only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop] using hx_inter.1
      exact hx_not (Set.mem_biUnion (h_used_sub_V n U hU_used) hxU)
    have hzK : z ∈ K.toSet := by
      rw [HalfOpenInterval.toSet_def, Set.mem_Ico] at hxK ⊢
      exact ⟨hxK.1.trans hz_ico.1, hz_ico.2⟩
    have hz_inter : z ∈ (⋃ U ∈ (buildState P.S₀ H L n).used, U.toSet) ∩ K.toSet :=
      ⟨Set.mem_biUnion hI_used hzI, hzK⟩
    rw [hinter, Set.mem_Ico] at hz_inter; linarith [hz_ico.1, hz_inter.2]

/-- Every point of `{x ≥ 0 | H x > 1 / 2}` not covered by `(bellmanForest hδ hHL hpos).vertices`
has a nontrivial right-open interval `[x, b)` (`x < b`) also contained in `{z ≥ 0 | H z > 1 / 2}`
and disjoint from all vertex intervals (by left-prefix greedy selection). -/
theorem bellmanForest_uncovered_nhdsRight {δ : ℝ} {k : ℕ} {H L : ℝ → ℝ}
    (hδ : 1 / 2 < δ) (hHL : IsLambdaDeltaPair δ k H L)
    (hpos : 0 < volume {x : ℝ | 0 ≤ x ∧ 1 / 2 < H x}) {x : ℝ}
    (hx : x ∈ {z : ℝ | 0 ≤ z ∧ 1 / 2 < H z})
    (hx_not : x ∉ ⋃ I ∈ (bellmanForest hδ hHL hpos).vertices, I.toSet) :
    ∃ b > x, Set.Ico x b ⊆ {z : ℝ | 0 ≤ z ∧ 1 / 2 < H z} \
      (⋃ I ∈ (bellmanForest hδ hHL hpos).vertices, I.toSet) :=
  bellmanForestOfPart_uncovered_nhdsRight hδ hHL hpos (getLambdaPart hHL) hx hx_not

end ForestConstruction

end Papers.arxiv_2211_02446
