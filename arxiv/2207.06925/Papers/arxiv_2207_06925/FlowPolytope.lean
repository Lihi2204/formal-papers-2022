module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.PolytopeAdjacency
public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Flow Polytopes of Acyclic Networks: Decomposition, Vertices, Adjacency, and Dimension

Formalization of Sections 2.2, 2.3, and 4 (excluding the cube example) of Jean-Paul Doignon
and Kota Saito, *Adjacencies on random ordering polytopes and flow polytopes*
(`arXiv:2207.06925v1`).

## Main declarations

- `Papers.«arxiv-2207.06925».Arc`, `Papers.«arxiv-2207.06925».arcSetOfWalk`,
  `Papers.«arxiv-2207.06925».IsSTPath`, `Papers.«arxiv-2207.06925».charVec`,
  `Papers.«arxiv-2207.06925».netOutflow`, `Papers.«arxiv-2207.06925».flowPolytope`,
  `Papers.«arxiv-2207.06925».vertexGraph`, `Papers.«arxiv-2207.06925».facetGraph`:
  arcs, `s`–`t` paths, characteristic vectors, flow conservation, value-`1` flow polytope,
  and vertex/facet adjacency graphs.
- `Papers.«arxiv-2207.06925».thm_flow_decomposition`,
  `Papers.«arxiv-2207.06925».isPolytope_flowPolytope`,
  `Papers.«arxiv-2207.06925».thm_geometric_reformulation`: flow decomposition into `s`–`t` paths
  and vertex characterization of $\mathcal{F}(D)$.
- `Papers.«arxiv-2207.06925».lem_smallest_face`, `Papers.«arxiv-2207.06925».prop_path_adj`,
  `Papers.«arxiv-2207.06925».rem_np_mt`: smallest face on a set of paths, path characterization
  of vertex adjacency, and the Naddef–Pulleyblank midpoint property.

## Source correspondence

- `SEC_Basic` (`de_flow_polytope`, `EQ_conservation`, `EQ_at_t`, `EQ_sum_of_conservations`):
  `flowPolytope`, `flowPolytope_netOutflow_sink`, `sum_netOutflow_eq_zero`.
- `thm_flow_decomposition`: `thm_flow_decomposition`.
- `thm_geometric_reformulation`: `thm_geometric_reformulation`, `isPolytope_flowPolytope`.
- `lem_smallest_face`: `lem_smallest_face`.
- `PROP_path_adj`: `prop_path_adj`.
- `REM_NP_MT`: `rem_np_mt`.

## Formalization notes

None.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Digraph networks, `s`–`t` paths, and flow polytopes -/

section NetworkFlows

variable {N : Type*}

/-- The vertex-adjacency graph of a subset `P` (extreme points joined by `IsAdjacentVertices`). -/
def vertexGraph {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) :
    SimpleGraph (P.extremePoints ℝ) where
  Adj u v := IsAdjacentVertices P u.1 v.1
  symm := ⟨fun _ _ h ↦ isAdjacentVertices_symm h⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- The facet-adjacency graph of a subset `P` (`IsPaperFacet`s joined by `IsAdjacentFacets`). -/
def facetGraph {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (P : Set E) :
    SimpleGraph {F : Set E // IsPaperFacet P F} where
  Adj F G := IsAdjacentFacets P F.1 G.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Set.inter_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2.1 rfl⟩

/-- The type of directed arcs `(u, v)` of a digraph `D`. -/
abbrev Arc (D : Digraph N) : Type _ := {a : N × N // D.Adj a.1 a.2}

/-- The set of arcs traversed by an `ArrowWalk`. -/
def arcSetOfWalk {D : Digraph N} {u v : N} (p : ArrowWalk D.AdjHom u v) : Set (Arc D) :=
  {a | ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ ∈ p.arrows}

lemma arcSetOfWalk_def {D : Digraph N} {u v : N} (p : ArrowWalk D.AdjHom u v) :
    arcSetOfWalk p = {a : Arc D | ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ ∈ p.arrows} := rfl

@[simp] theorem mem_arcSetOfWalk_iff {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) (a : Arc D) :
    a ∈ arcSetOfWalk p ↔ ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ ∈ p.arrows := Iff.rfl

@[simp] theorem arcSetOfWalk_nil {D : Digraph N} (u : N) :
    arcSetOfWalk (ArrowWalk.nil u : ArrowWalk D.AdjHom u u) = ∅ := by
  ext a; simp

theorem arcSetOfWalk_cons {D : Digraph N} {u v w : N}
    (p : ArrowWalk D.AdjHom u v) (e : D.AdjHom v w) :
    arcSetOfWalk (p.cons e) = insert ⟨(v, w), e.down⟩ (arcSetOfWalk p) := by
  ext ⟨⟨x, y⟩, hxy⟩
  simp only [mem_arcSetOfWalk_iff, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton,
    Set.mem_insert_iff, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro (h | h)
    · exact Or.inr h
    · have h1 : x = v := (Sigma.mk.inj_iff.mp h).1
      have h21 : y = w := by
        subst h1
        exact (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).1
      exact Or.inl ⟨h1, h21⟩
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inr (by simp)
    · exact Or.inl h

theorem arcSetOfWalk_comp {D : Digraph N} {u v w : N}
    (p : ArrowWalk D.AdjHom u v) (q : ArrowWalk D.AdjHom v w) :
    arcSetOfWalk (p.comp q) = arcSetOfWalk p ∪ arcSetOfWalk q := by
  ext a; simp [ArrowWalk.arrows_comp]

/-- An `s`–`t` path in `D`, represented as a set of arcs of a positive-length simple directed walk
from `s` to `t`. -/
def IsSTPath (D : Digraph N) (s t : N) (P : Set (Arc D)) : Prop :=
  ∃ p : ArrowWalk D.AdjHom s t, 0 < p.length ∧ p.IsPath ∧ P = arcSetOfWalk p

lemma isSTPath_def (D : Digraph N) (s t : N) (P : Set (Arc D)) :
    IsSTPath D s t P =
      (∃ p : ArrowWalk D.AdjHom s t, 0 < p.length ∧ p.IsPath ∧ P = arcSetOfWalk p) := rfl

/-- In an acyclic digraph, any `ArrowWalk` between distinct vertices yields an `IsSTPath`. -/
theorem isSTPath_arcSetOfWalk {D : Digraph N} (hD : D.IsAcyclic) {s t : N} (hst : s ≠ t)
    (p : ArrowWalk D.AdjHom s t) : IsSTPath D s t (arcSetOfWalk p) :=
  ⟨p, Nat.pos_of_ne_zero fun h ↦ hst (@Quiver.Path.eq_of_length_zero N ⟨D.AdjHom⟩ s t p h),
    hD.isPath_arrowWalk p, rfl⟩

/-- Characteristic vector $\chi^S \in \mathbb{R}^A$ of a subset of arcs `S`. -/
noncomputable def charVec {α : Type*} (S : Set α) : α → ℝ := S.indicator 1

lemma charVec_def {α : Type*} (S : Set α) : charVec S = S.indicator 1 := rfl

@[simp] theorem charVec_apply {α : Type*} (S : Set α) (a : α) :
    charVec S a = @ite ℝ (a ∈ S) (Classical.propDecidable _) 1 0 := by
  classical simp [charVec, Set.indicator_apply]

theorem charVec_nonneg {α : Type*} (S : Set α) (a : α) : 0 ≤ charVec S a := by
  classical rw [charVec_apply]; split_ifs <;> norm_num

theorem charVec_le_one {α : Type*} (S : Set α) (a : α) : charVec S a ≤ 1 := by
  classical rw [charVec_apply]; split_ifs <;> norm_num

theorem charVec_injective {α : Type*} : Injective (charVec (α := α)) := by
  classical
  intro S T h
  ext a
  have ha := congrFun h a
  simp only [charVec_apply] at ha
  by_cases hS : a ∈ S <;> by_cases hT : a ∈ T <;> simp [hS, hT] at ha ⊢

/-- Net outflow $x(\delta^+(v)) - x(\delta^-(v))$ at node `v`. -/
noncomputable def netOutflow [Fintype N] {D : Digraph N} (x : Arc D → ℝ) (v : N) : ℝ := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  exact (∑ a : Arc D, if a.1.1 = v then x a else 0) -
    (∑ a : Arc D, if a.1.2 = v then x a else 0)

theorem sum_netOutflow_eq_zero [Fintype N] {D : Digraph N} (x : Arc D → ℝ) :
    ∑ v : N, netOutflow x v = 0 := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  change ∑ v : N, ((∑ a : Arc D, if a.1.1 = v then x a else 0) -
    (∑ a : Arc D, if a.1.2 = v then x a else 0)) = 0
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset N)),
    Finset.sum_comm (s := (Finset.univ : Finset N))]
  simp

theorem netOutflow_add [Fintype N] {D : Digraph N} (x y : Arc D → ℝ) (v : N) :
    netOutflow (x + y) v = netOutflow x v + netOutflow y v := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  change (∑ a : Arc D, if a.1.1 = v then x a + y a else 0) -
    (∑ a : Arc D, if a.1.2 = v then x a + y a else 0) = _
  have h1 : ∀ a : Arc D, (if a.1.1 = v then x a + y a else (0 : ℝ)) =
      (if a.1.1 = v then x a else 0) + (if a.1.1 = v then y a else 0) := by
    intro a; split_ifs <;> ring
  have h2 : ∀ a : Arc D, (if a.1.2 = v then x a + y a else (0 : ℝ)) =
      (if a.1.2 = v then x a else 0) + (if a.1.2 = v then y a else 0) := by
    intro a; split_ifs <;> ring
  simp only [h1, h2, Finset.sum_add_distrib]
  change _ = ((∑ a : Arc D, if a.1.1 = v then x a else 0) -
    (∑ a : Arc D, if a.1.2 = v then x a else 0)) +
    ((∑ a : Arc D, if a.1.1 = v then y a else 0) -
    (∑ a : Arc D, if a.1.2 = v then y a else 0))
  ring

theorem netOutflow_smul [Fintype N] {D : Digraph N} (c : ℝ) (x : Arc D → ℝ) (v : N) :
    netOutflow (c • x) v = c * netOutflow x v := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  change (∑ a : Arc D, if a.1.1 = v then c * x a else 0) -
    (∑ a : Arc D, if a.1.2 = v then c * x a else 0) = _
  have h1 : ∀ a : Arc D, (if a.1.1 = v then c * x a else (0 : ℝ)) =
      c * (if a.1.1 = v then x a else 0) := fun a ↦ by split_ifs <;> ring
  have h2 : ∀ a : Arc D, (if a.1.2 = v then c * x a else (0 : ℝ)) =
      c * (if a.1.2 = v then x a else 0) := fun a ↦ by split_ifs <;> ring
  simp only [h1, h2, ← Finset.mul_sum]
  change _ = c * ((∑ a : Arc D, if a.1.1 = v then x a else 0) -
    (∑ a : Arc D, if a.1.2 = v then x a else 0))
  ring

theorem netOutflow_sub [Fintype N] {D : Digraph N} (x y : Arc D → ℝ) (v : N) :
    netOutflow (x - y) v = netOutflow x v - netOutflow y v := by
  rw [sub_eq_add_neg, netOutflow_add, show (-y : Arc D → ℝ) = (-1 : ℝ) • y from by ext; simp,
    netOutflow_smul]
  ring

theorem netOutflow_charVec_singleton [Fintype N] {D : Digraph N} (a : Arc D) (v : N) :
    netOutflow (charVec ({a} : Set (Arc D))) v =
      (@ite ℝ (a.1.1 = v) (Classical.propDecidable _) 1 0) -
        (@ite ℝ (a.1.2 = v) (Classical.propDecidable _) 1 0) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  change (∑ b : Arc D, if b.1.1 = v then charVec ({a} : Set (Arc D)) b else 0) -
    (∑ b : Arc D, if b.1.2 = v then charVec ({a} : Set (Arc D)) b else 0) = _
  have h1 : (∑ b : Arc D, if b.1.1 = v then charVec ({a} : Set (Arc D)) b else 0) =
      if a.1.1 = v then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · simp only [charVec_apply, Set.mem_singleton_iff, ↓reduceIte]
    · intro b _ hba; simp only [charVec_apply, Set.mem_singleton_iff, hba, ↓reduceIte, ite_self]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have h2 : (∑ b : Arc D, if b.1.2 = v then charVec ({a} : Set (Arc D)) b else 0) =
      if a.1.2 = v then 1 else 0 := by
    rw [Finset.sum_eq_single a]
    · simp only [charVec_apply, Set.mem_singleton_iff, ↓reduceIte]
    · intro b _ hba; simp only [charVec_apply, Set.mem_singleton_iff, hba, ↓reduceIte, ite_self]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [h1, h2]

theorem netOutflow_charVec_arrowWalk [Fintype N] {D : Digraph N} {u v : N}
    (p : ArrowWalk D.AdjHom u v) (hnodup : p.arrows.Nodup) (w : N) :
    netOutflow (charVec (arcSetOfWalk p)) w =
      (@ite ℝ (u = w) (Classical.propDecidable _) 1 0) -
        (@ite ℝ (v = w) (Classical.propDecidable _) 1 0) := by
  classical
  induction p with
  | nil =>
    have hempty : arcSetOfWalk (ArrowWalk.nil u : ArrowWalk D.AdjHom u u) = ∅ := arcSetOfWalk_nil u
    rw [hempty]
    have h0 : charVec (∅ : Set (Arc D)) = 0 := by ext; rw [charVec_apply]; simp
    rw [h0, show (0 : Arc D → ℝ) = (0 : ℝ) • (0 : Arc D → ℝ) from by ext; simp,
      netOutflow_smul, zero_mul, sub_self]
  | @cons x y p e ih =>
    change ArrowWalk D.AdjHom u x at p
    change D.AdjHom x y at e
    rw [ArrowWalk.arrows_cons, List.nodup_append] at hnodup
    obtain ⟨hnodup_p, _, hdisj⟩ := hnodup
    have hnot : ⟨(x, y), e.down⟩ ∉ arcSetOfWalk p := by
      intro hmem
      exact hdisj ⟨x, y, e⟩ hmem ⟨x, y, e⟩ (List.mem_singleton.mpr rfl) rfl
    have hsplit : charVec (arcSetOfWalk (p.cons e)) =
        charVec (arcSetOfWalk p) + charVec ({⟨(x, y), e.down⟩} : Set (Arc D)) := by
      ext a
      rw [Pi.add_apply, charVec_apply, charVec_apply, charVec_apply, arcSetOfWalk_cons]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases ha : a = ⟨(x, y), e.down⟩
      · subst ha; simp [hnot]
      · simp [ha]
    rw [hsplit, netOutflow_add, ih hnodup_p, netOutflow_charVec_singleton]
    ring

/-- The value-`1` flow polytope $\mathcal{F}(D) \subseteq \mathbb{R}^A$ of a network
$D = (N, A, s, t)$. -/
noncomputable def flowPolytope [Fintype N] (D : Digraph N) (s t : N) : Set (Arc D → ℝ) :=
  {x | (∀ a, 0 ≤ x a) ∧ (∀ v, v ≠ s → v ≠ t → netOutflow x v = 0) ∧ netOutflow x s = 1}

lemma flowPolytope_def [Fintype N] (D : Digraph N) (s t : N) :
    flowPolytope D s t =
      {x : Arc D → ℝ |
        (∀ a, 0 ≤ x a) ∧ (∀ v, v ≠ s → v ≠ t → netOutflow x v = 0) ∧ netOutflow x s = 1} := rfl

theorem flowPolytope_ne_of_nonempty [Fintype N] {D : Digraph N} {s t : N}
    (hx : (flowPolytope D s t).Nonempty) : s ≠ t := by
  rintro rfl
  obtain ⟨x, _, h0, hs⟩ := hx
  have hsum := sum_netOutflow_eq_zero x
  rw [Finset.sum_eq_single s] at hsum
  · linarith
  · intro v _ hvs; exact h0 v hvs hvs
  · intro hs'; exact (hs' (Finset.mem_univ s)).elim

theorem flowPolytope_netOutflow_sink [Fintype N] {D : Digraph N} {s t : N}
    {x : Arc D → ℝ} (hx : x ∈ flowPolytope D s t) : netOutflow x t = -1 := by
  classical
  have hst : s ≠ t := flowPolytope_ne_of_nonempty ⟨x, hx⟩
  have hsum := sum_netOutflow_eq_zero x
  have hsum' : netOutflow x s + netOutflow x t = 0 := by
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩)]
    have hrest : ∑ v ∈ (Finset.univ.erase s).erase t, netOutflow x v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hv
        exact hx.2.1 v hv.2.1 hv.1
    rw [hrest, add_zero]
  linarith [hx.2.2]

theorem isSTPath_ne {D : Digraph N} {s t : N} {P : Set (Arc D)}
    (hP : IsSTPath D s t P) : s ≠ t := by
  obtain ⟨p, hp_pos, hp_path, _⟩ := hP
  rintro rfl
  cases hp : p with
  | nil => rw [hp] at hp_pos; simp at hp_pos
  | @cons w _ p' e =>
    change ArrowWalk D.AdjHom s w at p'
    change D.AdjHom w s at e
    have hnot : s ∉ p'.vertices := (hp ▸ hp_path).target_notMem_vertices_of_cons
    exact hnot (@Quiver.Path.start_mem_vertices N ⟨D.AdjHom⟩ _ _ p')

theorem charVec_mem_flowPolytope [Fintype N] {D : Digraph N} {s t : N} {P : Set (Arc D)}
    (hP : IsSTPath D s t P) : charVec P ∈ flowPolytope D s t := by
  classical
  have hst : s ≠ t := isSTPath_ne hP
  obtain ⟨p, _, hp_path, rfl⟩ := hP
  refine ⟨fun a ↦ charVec_nonneg _ a, fun v hvs hvt ↦ ?_, ?_⟩
  · rw [netOutflow_charVec_arrowWalk p hp_path.nodup_arrows v]
    simp [hvs.symm, hvt.symm]
  · rw [netOutflow_charVec_arrowWalk p hp_path.nodup_arrows s]
    simp [hst.symm]

/-! ### Flow decomposition and vertex characterization -/

/-- In a finite acyclic digraph, any positive-length reachability witnesses a reachable sink. -/
private lemma exists_sink_reachable [Finite N] {D : Digraph N} (hD : D.IsAcyclic) (s : N)
    (hs : ∃ u, D.Adj s u) : ∃ v : N, Relation.TransGen D.Adj s v ∧ ¬ ∃ w, D.Adj v w := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  let R : Finset N := Finset.univ.filter (fun v ↦ Relation.TransGen D.Adj s v)
  have hRne : R.Nonempty := by
    obtain ⟨u, hsu⟩ := hs
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.TransGen.single hsu⟩⟩
  let depth (v : N) : ℕ :=
    sSup {n : ℕ | ∃ p : ArrowWalk D.AdjHom s v, p.length = n}
  have hbdd (v : N) : BddAbove {n : ℕ | ∃ p : ArrowWalk D.AdjHom s v, p.length = n} := by
    refine ⟨Fintype.card N, fun n ⟨p, hn⟩ ↦ ?_⟩
    have hnodup : p.vertices.Nodup := (ArrowWalk.isPath_def p).mp (hD.isPath_arrowWalk p)
    have hle : p.vertices.length ≤ Fintype.card N := hnodup.length_le_card
    have hlen : p.vertices.length = p.length + 1 := by simp [ArrowWalk.vertices]
    omega
  obtain ⟨v₀, hv₀R, hv₀max⟩ := Finset.exists_max_image R depth hRne
  refine ⟨v₀, (Finset.mem_filter.mp hv₀R).2, ?_⟩
  rintro ⟨w, hvw⟩
  have htrans : Relation.TransGen D.Adj s v₀ := (Finset.mem_filter.mp hv₀R).2
  have hne : {n : ℕ | ∃ p : ArrowWalk D.AdjHom s v₀, p.length = n}.Nonempty := by
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr htrans.to_reflTransGen
    exact ⟨p.length, p, rfl⟩
  obtain ⟨p, hp⟩ := Nat.sSup_mem hne (hbdd v₀)
  have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ w, htrans.tail hvw⟩
  have hle : p.length + 1 ≤ depth w := le_csSup (hbdd w) ⟨p.cons ⟨hvw⟩, by simp⟩
  have hmax : depth w ≤ depth v₀ := hv₀max w hwR
  have hp_eq : depth v₀ = p.length := hp.symm
  omega

/-- A nonnegative circulation on an acyclic digraph vanishes identically. -/
private lemma eq_zero_of_netOutflow_eq_zero [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {y : Arc D → ℝ} (hy_nn : ∀ a, 0 ≤ y a) (hflow : ∀ v, netOutflow y v = 0) :
    ∀ a, y a = 0 := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  by_contra hex
  push Not at hex
  obtain ⟨a₀, ha₀⟩ := hex
  have ha₀_pos : 0 < y a₀ := lt_of_le_of_ne (hy_nn a₀) (Ne.symm ha₀)
  let Dpos : Digraph N := ⟨fun u v ↦ ∃ h : D.Adj u v, 0 < y ⟨(u, v), h⟩⟩
  have hDpos_acyc : Dpos.IsAcyclic := hD.anti fun _ _ h ↦ h.1
  obtain ⟨v, htrans, hno⟩ := exists_sink_reachable hDpos_acyc a₀.1.1 ⟨a₀.1.2, a₀.2, ha₀_pos⟩
  obtain ⟨u, _, huv⟩ := Relation.TransGen.tail'_iff.mp htrans
  have hin : 0 < ∑ a : Arc D, if a.1.2 = v then y a else 0 := by
    have hle : (if (⟨(u, v), huv.1⟩ : Arc D).1.2 = v then y ⟨(u, v), huv.1⟩ else 0) ≤
        ∑ a : Arc D, if a.1.2 = v then y a else 0 :=
      Finset.single_le_sum (f := fun a : Arc D ↦ if a.1.2 = v then y a else 0)
        (fun a _ ↦ by split_ifs <;> [exact hy_nn a; exact le_rfl])
        (Finset.mem_univ (⟨(u, v), huv.1⟩ : Arc D))
    rw [ite_eq_left rfl] at hle
    linarith [huv.2]
  have hnet := hflow v
  have hout : 0 < ∑ a : Arc D, if a.1.1 = v then y a else 0 := by
    change (∑ a : Arc D, if a.1.1 = v then y a else 0) -
      (∑ a : Arc D, if a.1.2 = v then y a else 0) = 0 at hnet
    linarith
  have hout_ne : ∃ a ∈ (Finset.univ : Finset (Arc D)),
      (if a.1.1 = v then y a else 0) ≠ 0 := by
    by_contra hall; push Not at hall
    rw [Finset.sum_eq_zero hall] at hout
    exact lt_irrefl 0 hout
  obtain ⟨a, _, ha_ne⟩ := hout_ne
  split_ifs at ha_ne with heq
  · refine hno ⟨a.1.2, heq ▸ a.2, ?_⟩
    have ha_eq : (⟨(v, a.1.2), heq ▸ a.2⟩ : Arc D) = a := Subtype.ext (Prod.ext heq.symm rfl)
    rw [ha_eq]
    exact lt_of_le_of_ne (hy_nn a) (Ne.symm ha_ne)
  · exact ha_ne rfl

/-- Auxiliary cone-level flow decomposition by strong induction on positive-support size. -/
private lemma flow_cone_decomposition [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} (hst : s ≠ t) :
    ∀ (k : ℕ) (val : ℝ) (y : Arc D → ℝ),
      0 ≤ val → (∀ a, 0 ≤ y a) →
      (∀ v, netOutflow y v =
        (@ite ℝ (v = s) (Classical.propDecidable _) val 0) -
          (@ite ℝ (v = t) (Classical.propDecidable _) val 0)) →
      ({a : Arc D | 0 < y a}.ncard ≤ k) →
      ∃ (S : Finset (Set (Arc D))) (w : Set (Arc D) → ℝ),
        (∀ P ∈ S, IsSTPath D s t P ∧ 0 ≤ w P) ∧
        (∑ P ∈ S, w P = val) ∧
        (∀ a, y a = ∑ P ∈ S, w P * charVec P a) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro val y hval hy_nn hflow hk
    by_cases hval0 : val = 0
    · subst hval0
      have hy0 := eq_zero_of_netOutflow_eq_zero hD hy_nn (fun v ↦ by simpa using hflow v)
      refine ⟨∅, fun _ ↦ 0, by simp, by simp, fun a ↦ by simp [hy0 a]⟩
    · have hval_pos : 0 < val := lt_of_le_of_ne hval (Ne.symm hval0)
      let Dpos : Digraph N := ⟨fun u v ↦ ∃ h : D.Adj u v, 0 < y ⟨(u, v), h⟩⟩
      have hDpos_acyc : Dpos.IsAcyclic := hD.anti fun _ _ h ↦ h.1
      have hstart : ∃ u, Dpos.Adj s u := by
        have hnet := hflow s
        simp only [hst, ↓reduceIte, sub_zero] at hnet
        have hout : 0 < ∑ a : Arc D, if a.1.1 = s then y a else 0 := by
          have hnn : 0 ≤ ∑ a : Arc D, if a.1.2 = s then y a else 0 :=
            Finset.sum_nonneg fun a _ ↦ by split_ifs <;> [exact hy_nn a; exact le_rfl]
          change (∑ a : Arc D, if a.1.1 = s then y a else 0) -
            (∑ a : Arc D, if a.1.2 = s then y a else 0) = val at hnet
          linarith
        have hout_ne : ∃ a ∈ (Finset.univ : Finset (Arc D)),
            (if a.1.1 = s then y a else 0) ≠ 0 := by
          by_contra hall; push Not at hall
          rw [Finset.sum_eq_zero hall] at hout
          exact lt_irrefl 0 hout
        obtain ⟨a, _, ha_ne⟩ := hout_ne
        split_ifs at ha_ne with heq
        · refine ⟨a.1.2, heq ▸ a.2, ?_⟩
          have ha_eq : (⟨(s, a.1.2), heq ▸ a.2⟩ : Arc D) = a :=
            Subtype.ext (Prod.ext heq.symm rfl)
          rw [ha_eq]
          exact lt_of_le_of_ne (hy_nn a) (Ne.symm ha_ne)
        · exact absurd rfl ha_ne
      obtain ⟨v₀, htrans, hno⟩ := exists_sink_reachable hDpos_acyc s hstart
      have hv₀t : v₀ = t := by
        by_contra hvt
        obtain ⟨u, _, huv⟩ := Relation.TransGen.tail'_iff.mp htrans
        have hin : 0 < ∑ a : Arc D, if a.1.2 = v₀ then y a else 0 := by
          have hle : (if (⟨(u, v₀), huv.1⟩ : Arc D).1.2 = v₀ then y ⟨(u, v₀), huv.1⟩ else 0) ≤
              ∑ a : Arc D, if a.1.2 = v₀ then y a else 0 :=
            Finset.single_le_sum (f := fun a : Arc D ↦ if a.1.2 = v₀ then y a else 0)
              (fun a _ ↦ by split_ifs <;> [exact hy_nn a; exact le_rfl])
              (Finset.mem_univ (⟨(u, v₀), huv.1⟩ : Arc D))
          rw [ite_eq_left rfl] at hle; linarith [huv.2]
        have hout : 0 < ∑ a : Arc D, if a.1.1 = v₀ then y a else 0 := by
          have hnet := hflow v₀
          by_cases hvs : v₀ = s
          · subst hvs
            simp only [hst, ↓reduceIte, sub_zero] at hnet
            change (∑ a : Arc D, if a.1.1 = v₀ then y a else 0) -
              (∑ a : Arc D, if a.1.2 = v₀ then y a else 0) = val at hnet
            linarith
          · simp only [hvs, hvt, ↓reduceIte, sub_self] at hnet
            change (∑ a : Arc D, if a.1.1 = v₀ then y a else 0) -
              (∑ a : Arc D, if a.1.2 = v₀ then y a else 0) = 0 at hnet
            linarith
        have hout_ne : ∃ a ∈ (Finset.univ : Finset (Arc D)),
            (if a.1.1 = v₀ then y a else 0) ≠ 0 := by
          by_contra hall; push Not at hall
          rw [Finset.sum_eq_zero hall] at hout
          exact lt_irrefl 0 hout
        obtain ⟨a, _, ha_ne⟩ := hout_ne
        split_ifs at ha_ne with heq
        · refine hno ⟨a.1.2, heq ▸ a.2, ?_⟩
          have ha_eq : (⟨(v₀, a.1.2), heq ▸ a.2⟩ : Arc D) = a :=
            Subtype.ext (Prod.ext heq.symm rfl)
          rw [ha_eq]
          exact lt_of_le_of_ne (hy_nn a) (Ne.symm ha_ne)
        · exact absurd rfl ha_ne
      rw [hv₀t] at htrans
      obtain ⟨p_pos⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr htrans.to_reflTransGen
      let φ : Dpos.Hom D := ⟨id, fun h ↦ h.1⟩
      let q : ArrowWalk D.AdjHom s t := φ.mapArrowWalk p_pos
      have hP : IsSTPath D s t (arcSetOfWalk q) := isSTPath_arcSetOfWalk hD hst q
      let P : Set (Arc D) := arcSetOfWalk q
      have hP_pos : ∀ a ∈ P, 0 < y a := by
        intro a ha
        have hmem_p : ∀ {u v : N} (r : ArrowWalk Dpos.AdjHom u v) (a : Arc D),
            a ∈ arcSetOfWalk (φ.mapArrowWalk r) → 0 < y a := by
          intro u v r a ha
          induction r with
          | nil =>
            have hnil : φ.mapArrowWalk (ArrowWalk.nil u) = ArrowWalk.nil (φ u) := rfl
            rw [hnil, arcSetOfWalk_nil] at ha
            exact ha.elim
          | @cons x' y' r e ihr =>
            change ArrowWalk Dpos.AdjHom u x' at r
            change Dpos.AdjHom x' y' at e
            have hcons : φ.mapArrowWalk (ArrowWalk.cons r e) =
                ArrowWalk.cons (φ.mapArrowWalk r) (⟨φ.map_rel e.down⟩ : D.AdjHom x' y') := rfl
            rw [hcons, arcSetOfWalk_cons, Set.mem_insert_iff] at ha
            rcases ha with rfl | ha
            · exact e.down.2
            · exact ihr ha
        exact hmem_p p_pos a ha
      let Pfin : Finset (Arc D) := Finset.univ.filter (· ∈ P)
      have hPfin_ne : Pfin.Nonempty := by
        obtain ⟨x, z, e, ha, _, _⟩ :=
          ArrowWalk.exists_mem_arrows_source_mem_target_notMem q (Set.mem_singleton s)
            (by simpa [Set.mem_singleton_iff] using hst.symm)
        exact ⟨⟨(x, z), e.down⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      let mP : ℝ := Pfin.inf' hPfin_ne y
      have hmP_pos : 0 < mP := (Finset.lt_inf'_iff hPfin_ne).mpr fun a ha ↦
        hP_pos a (Finset.mem_filter.mp ha).2
      have hmP_le : ∀ a ∈ P, mP ≤ y a := fun a ha ↦
        Finset.inf'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      obtain ⟨a_min, ha_min_mem, ha_min_eq⟩ := Finset.exists_mem_eq_inf' hPfin_ne y
      have ha_min_P : a_min ∈ P := (Finset.mem_filter.mp ha_min_mem).2
      let ε : ℝ := min val mP
      have hε_pos : 0 < ε := lt_min hval_pos hmP_pos
      let y' : Arc D → ℝ := y - ε • charVec P
      have hy'_nn : ∀ a, 0 ≤ y' a := fun a ↦ by
        simp only [y', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, charVec_apply]
        split_ifs with haP
        · have : ε ≤ mP := min_le_right _ _; linarith [hmP_le a haP]
        · linarith [hy_nn a]
      have hflow' : ∀ v, netOutflow y' v =
          (@ite ℝ (v = s) (Classical.propDecidable _) (val - ε) 0) -
            (@ite ℝ (v = t) (Classical.propDecidable _) (val - ε) 0) := by
        intro v
        simp only [y', netOutflow_sub, netOutflow_smul, hflow v]
        obtain ⟨q', _, hq'_path, hq'_eq⟩ := hP
        have hnetP : netOutflow (charVec P) v =
            (@ite ℝ (s = v) (Classical.propDecidable _) 1 0) -
              (@ite ℝ (t = v) (Classical.propDecidable _) 1 0) := by
          change netOutflow (charVec (arcSetOfWalk q)) v = _
          rw [hq'_eq, netOutflow_charVec_arrowWalk q' hq'_path.nodup_arrows v]
        rw [hnetP]
        by_cases hvs : v = s <;> by_cases hvt : v = t
        · subst hvs; exact absurd hvt hst
        · subst hvs; simp [hst, hst.symm]
        · subst hvt; simp [hst, hst.symm]; ring
        · simp [hvs, hvt, Ne.symm hvs, Ne.symm hvt]
      by_cases hhit : val ≤ mP
      · have hε_eq : ε = val := min_eq_left hhit
        have hflow0 : ∀ v, netOutflow y' v = 0 := fun v ↦ by rw [hflow', hε_eq, sub_self]; simp
        have hy'0 := eq_zero_of_netOutflow_eq_zero hD hy'_nn hflow0
        refine ⟨{P}, fun Q ↦ if Q = P then val else 0, ?_, by simp, fun a ↦ ?_⟩
        · intro Q hQ; rw [Finset.mem_singleton] at hQ; subst hQ
          simp only [↓reduceIte]; exact ⟨hP, hval⟩
        · have ha0 := hy'0 a
          simp only [y', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hε_eq] at ha0
          simp only [Finset.sum_singleton, ↓reduceIte]; linarith
      · have hmP_lt : mP < val := lt_of_not_ge hhit
        have hε_eq : ε = mP := min_eq_right hmP_lt.le
        have ha_min_zero : y' a_min = 0 := by
          simp only [y', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, charVec_apply, ha_min_P,
            ↓reduceIte, mul_one, hε_eq]
          linarith [ha_min_eq]
        have ha_min_pos : 0 < y a_min := hP_pos a_min ha_min_P
        have hss : {a : Arc D | 0 < y' a} ⊂ {a : Arc D | 0 < y a} := by
          refine Set.ssubset_iff_subset_ne.mpr ⟨fun a ha ↦ ?_, fun heq ↦ ?_⟩
          · have hle : y' a ≤ y a := by
              simp only [y', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              linarith [mul_nonneg hε_pos.le (charVec_nonneg P a)]
            exact lt_of_lt_of_le ha hle
          · have hmem : a_min ∈ {a : Arc D | 0 < y' a} := by
              rw [heq]; exact ha_min_pos
            change 0 < y' a_min at hmem
            linarith [ha_min_zero]
        have hcard_lt : {a : Arc D | 0 < y' a}.ncard < k := by
          have hlt := Set.ncard_lt_ncard hss (Set.toFinite _)
          omega
        obtain ⟨S', w', hw'_mem, hw'_sum, hw'_eq⟩ :=
          ih ({a : Arc D | 0 < y' a}.ncard) hcard_lt (val - ε) y'
            (by linarith [hε_eq]) hy'_nn hflow' le_rfl
        let w : Set (Arc D) → ℝ := fun Q ↦ (if Q = P then ε else 0) + (if Q ∈ S' then w' Q else 0)
        refine ⟨insert P S', w, ?_, ?_, ?_⟩
        · intro Q hQ
          rcases Finset.mem_insert.mp hQ with rfl | hQS'
          · refine ⟨hP, ?_⟩
            by_cases hPS' : P ∈ S'
            · simp only [w, ↓reduceIte, hPS']; linarith [(hw'_mem P hPS').2]
            · simp only [w, ↓reduceIte, hPS', add_zero]; exact hε_pos.le
          · refine ⟨(hw'_mem Q hQS').1, ?_⟩
            simp only [w, hQS', ↓reduceIte]
            split_ifs <;> linarith [(hw'_mem Q hQS').2]
        · have hsum_w : ∑ Q ∈ insert P S', w Q =
              (∑ Q ∈ insert P S', if Q = P then ε else 0) +
              (∑ Q ∈ insert P S', if Q ∈ S' then w' Q else 0) := by
            simp only [w, Finset.sum_add_distrib]
          have hs1 : ∑ Q ∈ insert P S', (if Q = P then ε else 0) = ε := by
            rw [Finset.sum_ite_eq']; simp
          have hs2 : ∑ Q ∈ insert P S', (if Q ∈ S' then w' Q else 0) = ∑ Q ∈ S', w' Q := by
            by_cases hPS' : P ∈ S'
            · rw [Finset.insert_eq_of_mem hPS']
              exact Finset.sum_congr rfl fun Q hQ ↦ by simp [hQ]
            · rw [Finset.sum_insert hPS', ite_eq_right hPS', zero_add]
              exact Finset.sum_congr rfl fun Q hQ ↦ by simp [hQ]
          rw [hsum_w, hs1, hs2, hw'_sum]; ring
        · intro a
          have hy_split : y a = ε * charVec P a + y' a := by
            simp only [y', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hy_split, hw'_eq a]
          have hsum_w : ∑ Q ∈ insert P S', w Q * charVec Q a =
              (∑ Q ∈ insert P S', (if Q = P then ε else 0) * charVec Q a) +
              (∑ Q ∈ insert P S', (if Q ∈ S' then w' Q else 0) * charVec Q a) := by
            simp only [w, add_mul, Finset.sum_add_distrib]
          have hs1 : ∑ Q ∈ insert P S', (if Q = P then ε else 0) * charVec Q a =
              ε * charVec P a := by
            simp only [ite_mul, zero_mul]
            rw [Finset.sum_ite_eq']; simp
          have hs2 : ∑ Q ∈ insert P S', (if Q ∈ S' then w' Q else 0) * charVec Q a =
              ∑ Q ∈ S', w' Q * charVec Q a := by
            by_cases hPS' : P ∈ S'
            · rw [Finset.insert_eq_of_mem hPS']
              exact Finset.sum_congr rfl fun Q hQ ↦ by simp [hQ]
            · rw [Finset.sum_insert hPS', ite_eq_right hPS', zero_mul, zero_add]
              exact Finset.sum_congr rfl fun Q hQ ↦ by simp [hQ]
          rw [hsum_w, hs1, hs2]

/-- **Flow Decomposition Theorem** (Theorem `thm_flow_decomposition`): every flow `x ∈ F(D)` of
an acyclic network `D = (N, A, s, t)` is a convex combination of characteristic vectors `χ^P` of
`s`–`t` paths `P` of `D`. -/
theorem thm_flow_decomposition [Fintype N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {x : Arc D → ℝ} (hx : x ∈ flowPolytope D s t) :
    x ∈ convexHull ℝ {charVec P | (P : Set (Arc D)) (_ : IsSTPath D s t P)} := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  have hst : s ≠ t := flowPolytope_ne_of_nonempty ⟨x, hx⟩
  have hsink := flowPolytope_netOutflow_sink hx
  have hflow : ∀ v, netOutflow x v =
      (@ite ℝ (v = s) (Classical.propDecidable _) 1 0) -
        (@ite ℝ (v = t) (Classical.propDecidable _) 1 0) :=
    fun v ↦ by
      by_cases hvs : v = s
      · subst hvs; simp [hst, hx.2.2]
      · by_cases hvt : v = t
        · subst hvt; simp [hst.symm, hsink]
        · simp [hvs, hvt, hx.2.1 v hvs hvt]
  obtain ⟨S, w, hw_mem, hw_sum, hw_eq⟩ := flow_cone_decomposition hD hst
    ({a : Arc D | 0 < x a}.ncard) 1 x zero_le_one hx.1 hflow le_rfl
  refine mem_convexHull_of_exists_fintype (ι := ↥S) (fun P ↦ w P.1) (fun P ↦ charVec P.1)
    (fun P ↦ (hw_mem P.1 P.2).2) ?_ (fun P ↦ ⟨P.1, (hw_mem P.1 P.2).1, rfl⟩) ?_
  · simpa [Finset.univ_eq_attach, Finset.sum_attach] using hw_sum
  · ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.univ_eq_attach]
    rw [Finset.sum_attach (f := fun P ↦ w P * charVec P a), hw_eq a]

/-- The flow polytope `F(D)` equals the convex hull of characteristic vectors of `s`–`t` paths. -/
theorem flowPolytope_eq_convexHull [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) (s t : N) :
    flowPolytope D s t = convexHull ℝ {charVec P | (P : Set (Arc D)) (_ : IsSTPath D s t P)} := by
  refine Subset.antisymm (fun _ hx ↦ thm_flow_decomposition hD hx) ?_
  refine convexHull_min ?_ ?_
  · rintro _ ⟨P, hP, rfl⟩; exact charVec_mem_flowPolytope hP
  · intro x hx y hy a b ha hb _
    refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hx.1 e)) (mul_nonneg hb (hy.1 e)),
      fun v hvs hvt ↦ ?_, ?_⟩
    · simp only [netOutflow_add, netOutflow_smul, hx.2.1 v hvs hvt, hy.2.1 v hvs hvt,
        mul_zero, add_zero]
    · simp only [netOutflow_add, netOutflow_smul, hx.2.2, hy.2.2]
      linarith

/-- Every flow polytope `F(D)` of a finite acyclic network is a convex polytope. -/
theorem isPolytope_flowPolytope [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) (s t : N) :
    Convex.IsPolytope (flowPolytope D s t) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  let F : Finset (Finset (Arc D)) :=
    Finset.univ.filter fun P : Finset (Arc D) ↦ IsSTPath D s t (P : Set (Arc D))
  let S : Finset (Arc D → ℝ) := F.image fun P : Finset (Arc D) ↦ charVec (P : Set (Arc D))
  refine ⟨S, ?_⟩
  rw [flowPolytope_eq_convexHull hD]
  congr 1
  ext x
  simp only [S, F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨(P : Set (Arc D)), hP, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    let Pfin : Finset (Arc D) := Finset.univ.filter (· ∈ P)
    have hPeq : (Pfin : Set (Arc D)) = P := by ext a; simp [Pfin]
    exact ⟨Pfin, hPeq ▸ hP, congrArg charVec hPeq⟩

/-- **Geometric Reformulation** (Theorem `thm_geometric_reformulation`): the vertices (extreme
points) of `F(D)` are precisely the characteristic vectors `χ^P` of the `s`–`t` paths `P` of `D`.
-/
theorem thm_geometric_reformulation [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) (s t : N) :
    (flowPolytope D s t).extremePoints ℝ =
      {charVec P | (P : Set (Arc D)) (_ : IsSTPath D s t P)} := by
  classical
  ext x
  constructor
  · intro hx
    have hx' : x ∈ (convexHull ℝ
        {charVec P | (P : Set (Arc D)) (_ : IsSTPath D s t P)}).extremePoints ℝ := by
      rwa [← flowPolytope_eq_convexHull hD]
    exact extremePoints_convexHull_subset hx'
  · rintro ⟨P, hP, rfl⟩
    refine ⟨charVec_mem_flowPolytope hP, fun y hy z hz hopen ↦ ?_⟩
    rw [flowPolytope_eq_convexHull hD] at hy hz
    have hconv_b : Convex ℝ {w : Arc D → ℝ | ∀ a : Arc D, 0 ≤ w a ∧ w a ≤ 1} := by
      intro u hu v hv c d hc hd hcd a
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
      exact ⟨add_nonneg (mul_nonneg hc (hu a).1) (mul_nonneg hd (hv a).1),
        by nlinarith [(hu a).2, (hv a).2]⟩
    have hsub_b : convexHull ℝ {charVec Q | (Q : Set (Arc D)) (_ : IsSTPath D s t Q)} ⊆
        {w : Arc D → ℝ | ∀ a : Arc D, 0 ≤ w a ∧ w a ≤ 1} :=
      convexHull_min (by rintro _ ⟨Q, _, rfl⟩ a; exact ⟨charVec_nonneg Q a, charVec_le_one Q a⟩)
        hconv_b
    obtain ⟨c, d, hc, hd, hcd, hcomb⟩ := hopen
    have hyb := hsub_b hy
    have hzb := hsub_b hz
    exact funext fun a ↦ by
      have ha := congrFun hcomb a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha
      rw [charVec_apply] at ha ⊢
      by_cases haP : a ∈ P
      · simp only [haP, ↓reduceIte] at ha ⊢
        nlinarith [(hyb a).1, (hyb a).2, (hzb a).1, (hzb a).2]
      · simp only [haP, ↓reduceIte] at ha ⊢
        nlinarith [(hyb a).1, (hyb a).2, (hzb a).1, (hzb a).2]

/-! ### Smallest face, vertex adjacency, and Naddef–Pulleyblank midpoint property -/

/-- **Smallest face on a family of paths** (Lemma `lem_smallest_face`): the vertices of the
smallest face of `F(D)` containing `χ^{P₁}, ..., χ^{P_k}` are precisely the characteristic vectors
`χ^R` of `s`–`t` paths `R ⊆ P₁ ∪ ... ∪ P_k`. -/
theorem lem_smallest_face [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {k : ℕ} (P : Fin k → Set (Arc D)) (hP : ∀ i, IsSTPath D s t (P i)) :
    let U : Set (Arc D) := ⋃ i, P i
    let F : Set (Arc D → ℝ) := {x ∈ flowPolytope D s t | ∀ a, a ∉ U → x a = 0}
    Convex.IsFace (flowPolytope D s t) F ∧
      (∀ i, charVec (P i) ∈ F) ∧
      (∀ G, Convex.IsFace (flowPolytope D s t) G → (∀ i, charVec (P i) ∈ G) → F ⊆ G) ∧
      (F.extremePoints ℝ = {charVec R | (R : Set (Arc D)) (_ : IsSTPath D s t R) (_ : R ⊆ U)}) := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  let U : Set (Arc D) := ⋃ i, P i
  let F : Set (Arc D → ℝ) := {x ∈ flowPolytope D s t | ∀ a, a ∉ U → x a = 0}
  have hF_face : Convex.IsFace (flowPolytope D s t) F := by
    rintro ⟨x₀, hx₀P, hx₀U⟩
    have hcont_sum : Continuous fun x : Arc D → ℝ ↦ ∑ a : Arc D, if a ∉ U then x a else 0 := by
      have hterm : ∀ S : Finset (Arc D),
          Continuous fun x : Arc D → ℝ ↦ ∑ a ∈ S, if a ∉ U then x a else 0 := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuous_const
        | @insert a S ha ih =>
          simp_rw [Finset.sum_insert ha]
          refine Continuous.add ?_ ih
          by_cases haU : a ∉ U
          · simp only [haU]; exact continuous_apply a
          · simp only [haU, ↓reduceIte]; exact continuous_const
      exact hterm Finset.univ
    let l : StrongDual ℝ (Arc D → ℝ) :=
      { toFun := fun x ↦ - ∑ a : Arc D, if a ∉ U then x a else 0
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply]
          have : ∀ a : Arc D, (if a ∉ U then x a + y a else (0 : ℝ)) =
              (if a ∉ U then x a else 0) + (if a ∉ U then y a else 0) := fun a ↦ by
            split_ifs <;> ring
          simp only [this, Finset.sum_add_distrib]; ring
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have : ∀ a : Arc D, (if a ∉ U then c * x a else (0 : ℝ)) =
              c * (if a ∉ U then x a else 0) := fun a ↦ by
            split_ifs <;> ring
          simp only [this, ← Finset.mul_sum]; ring
        cont := hcont_sum.neg }
    have hl_zero : ∀ x ∈ F, l x = 0 := fun x hx ↦ by
      change - ∑ a : Arc D, (if a ∉ U then x a else 0) = 0
      rw [Finset.sum_eq_zero fun a _ ↦ ?_, neg_zero]
      by_cases ha : a ∉ U
      · simp [ha, hx.2 a ha]
      · simp [ha]
    have hl_nonpos : ∀ y ∈ flowPolytope D s t, l y ≤ 0 := fun y hy ↦ by
      change - ∑ a : Arc D, (if a ∉ U then y a else 0) ≤ 0
      have : 0 ≤ ∑ a : Arc D, if a ∉ U then y a else 0 :=
        Finset.sum_nonneg fun a _ ↦ by
          by_cases ha : a ∉ U <;> simp [ha, hy.1 a]
      linarith
    refine ⟨l, ?_⟩
    ext x
    refine ⟨fun hxF ↦ ⟨hxF.1, fun y hy ↦ (hl_zero x hxF).symm ▸ hl_nonpos y hy⟩, ?_⟩
    rintro ⟨hxP, hmax⟩
    refine ⟨hxP, fun a ha ↦ ?_⟩
    have hge : 0 ≤ l x := (hl_zero x₀ ⟨hx₀P, hx₀U⟩) ▸ hmax x₀ hx₀P
    change 0 ≤ - ∑ b : Arc D, (if b ∉ U then x b else 0) at hge
    have hsum0 : ∑ b : Arc D, (if b ∉ U then x b else 0) = 0 := by
      have hnn : 0 ≤ ∑ b : Arc D, if b ∉ U then x b else 0 :=
        Finset.sum_nonneg fun b _ ↦ by
          by_cases hb : b ∉ U <;> simp [hb, hxP.1 b]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by
      by_cases hb : b ∉ U <;> simp [hb, hxP.1 b]).mp hsum0 a (Finset.mem_univ a)
    simpa [ha] using h0
  have hP_in_F : ∀ i, charVec (P i) ∈ F := fun i ↦
    ⟨charVec_mem_flowPolytope (hP i), fun a ha ↦ by
      have haPi : a ∉ P i := fun h ↦ ha (Set.mem_iUnion.mpr ⟨i, h⟩)
      simp [charVec_apply, haPi]⟩
  have hF_ext : F.extremePoints ℝ =
      {charVec R | (R : Set (Arc D)) (_ : IsSTPath D s t R) (_ : R ⊆ U)} := by
    rw [hF_face.extremePoints_eq, thm_geometric_reformulation hD]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, F]
    constructor
    · rintro ⟨⟨R, hR, rfl⟩, _, hzero⟩
      refine ⟨R, hR, fun a haR ↦ ?_, rfl⟩
      by_contra haU
      have := hzero a haU
      simp [charVec_apply, haR] at this
    · rintro ⟨R, hR, hRU, rfl⟩
      refine ⟨⟨R, hR, rfl⟩, charVec_mem_flowPolytope hR, fun a haU ↦ ?_⟩
      have haR : a ∉ R := fun h ↦ haU (hRU h)
      simp [charVec_apply, haR]
  have hF_min : ∀ G, Convex.IsFace (flowPolytope D s t) G → (∀ i, charVec (P i) ∈ G) → F ⊆ G := by
    intro G hG hPG
    cases k with
    | zero =>
      intro x hxF
      exfalso
      have hsub : F ⊆ ∅ := by
        have hFpoly := (isPolytope_flowPolytope hD s t).of_isFace hF_face
        rw [hFpoly.convexHull_extremePoints, hF_ext]
        have hempty : {charVec R | (R : Set (Arc D)) (_ : IsSTPath D s t R) (_ : R ⊆ U)} = ∅ := by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨R, hR, hRU, _⟩
          have hU_emp : U = ∅ := by simp [U]
          rw [hU_emp, Set.subset_empty_iff] at hRU
          have hst : s ≠ t := isSTPath_ne hR
          obtain ⟨p, _, _, hp_eq⟩ := hR
          obtain ⟨u, v, e, ha, _, _⟩ :=
            ArrowWalk.exists_mem_arrows_source_mem_target_notMem p (Set.mem_singleton s)
              (by simpa [Set.mem_singleton_iff] using hst.symm)
          have hin : ⟨(u, v), e.down⟩ ∈ R := by rw [hp_eq, mem_arcSetOfWalk_iff]; exact ha
          rw [hRU] at hin; exact hin
        rw [hempty, convexHull_empty]
      exact hsub hxF
    | succ k' =>
      have hk_pos : (0 : ℝ) < (k' + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      let m : Arc D → ℝ := ((k' + 1 : ℕ) : ℝ)⁻¹ • ∑ i : Fin (k' + 1), charVec (P i)
      have hm_in_G : m ∈ G := by
        have hsum1 : ∑ _i : Fin (k' + 1), (((k' + 1 : ℕ) : ℝ)⁻¹) = 1 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hk_pos.ne']
        have hm_eq : m = ∑ i : Fin (k' + 1), (((k' + 1 : ℕ) : ℝ)⁻¹) • charVec (P i) := by
          simp [m, Finset.smul_sum]
        rw [hm_eq]
        exact (hG.convex (isPolytope_flowPolytope hD s t).convex).sum_mem
          (fun _ _ ↦ inv_nonneg.mpr hk_pos.le) hsum1 (fun i _ ↦ hPG i)
      have hm_in_P : m ∈ flowPolytope D s t := hG.subset hm_in_G
      have hvert_in_G : ∀ R, IsSTPath D s t R → R ⊆ U → charVec R ∈ G := by
        intro R hR hRU
        let ε : ℝ := (2 * ((k' + 1 : ℕ) : ℝ))⁻¹
        have hε_pos : 0 < ε := by positivity
        have hε_lt1 : ε < 1 := by
          dsimp [ε]; rw [inv_lt_one_iff₀]; right
          linarith [show (1 : ℝ) ≤ (k' + 1 : ℕ) by exact_mod_cast Nat.succ_pos _]
        let z : Arc D → ℝ := (1 - ε)⁻¹ • (m - ε • charVec R)
        have hz_in_P : z ∈ flowPolytope D s t := by
          refine ⟨fun a ↦ ?_, fun v hvs hvt ↦ ?_, ?_⟩
          · simp only [z, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
            refine mul_nonneg (inv_nonneg.mpr (by linarith)) ?_
            by_cases haR : a ∈ R
            · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hRU haR)
              have hma : ((k' + 1 : ℕ) : ℝ)⁻¹ ≤ m a := by
                simp only [m, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
                have hle : (1 : ℝ) ≤ ∑ j : Fin (k' + 1), charVec (P j) a := by
                  have hle' := Finset.single_le_sum (fun j _ ↦ charVec_nonneg (P j) a)
                    (Finset.mem_univ i)
                  simpa [charVec_apply, hi] using hle'
                calc ((k' + 1 : ℕ) : ℝ)⁻¹ = ((k' + 1 : ℕ) : ℝ)⁻¹ * 1 := (mul_one _).symm
                  _ ≤ ((k' + 1 : ℕ) : ℝ)⁻¹ * ∑ j : Fin (k' + 1), charVec (P j) a :=
                    mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hk_pos.le)
              have hε_le : ε ≤ ((k' + 1 : ℕ) : ℝ)⁻¹ := by
                dsimp [ε]; rw [inv_le_inv₀ (by positivity) hk_pos]; linarith
              simp only [charVec_apply, haR, ↓reduceIte, mul_one]; linarith
            · simp only [charVec_apply, haR, ↓reduceIte, mul_zero, sub_zero]
              exact hm_in_P.1 a
          · simp only [z, netOutflow_smul, netOutflow_sub, hm_in_P.2.1 v hvs hvt,
              (charVec_mem_flowPolytope hR).2.1 v hvs hvt, mul_zero, sub_self]
          · simp only [z, netOutflow_smul, netOutflow_sub, hm_in_P.2.2,
              (charVec_mem_flowPolytope hR).2.2]
            have h1e : 1 - ε ≠ 0 := by linarith
            field_simp
        have hm_comb : m = (1 - ε) • z + ε • charVec R := by
          ext a
          simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1e : 1 - ε ≠ 0 := by linarith
          change m a = (1 - ε) * ((1 - ε)⁻¹ * (m a - ε * charVec R a)) + ε * charVec R a
          field_simp; ring
        exact hG.isExtreme.right_mem_of_mem_openSegment hz_in_P (charVec_mem_flowPolytope hR)
          hm_in_G ⟨1 - ε, ε, by linarith, hε_pos, by ring, hm_comb.symm⟩
      have hFpoly := (isPolytope_flowPolytope hD s t).of_isFace hF_face
      rw [hFpoly.convexHull_extremePoints, hF_ext]
      refine convexHull_min ?_ (hG.convex (isPolytope_flowPolytope hD s t).convex)
      rintro _ ⟨R, hR, hRU, rfl⟩
      exact hvert_in_G R hR hRU
  exact ⟨hF_face, hP_in_F, hF_min, hF_ext⟩

/-- Condition `(*)` from Proposition `PROP_path_adj`: whenever `P` and `Q` pass through a common
internal node `v`, they coincide either before `v` or after `v`. -/
def PathAdjCond (D : Digraph N) (s t : N) (P Q : Set (Arc D)) : Prop :=
  ∀ v : N, v ≠ s → v ≠ t →
    (∃ a ∈ P, a.1.1 = v ∨ a.1.2 = v) →
    (∃ b ∈ Q, b.1.1 = v ∨ b.1.2 = v) →
    (∀ a : Arc D, Relation.ReflTransGen D.Adj a.1.2 v → (a ∈ P ↔ a ∈ Q)) ∨
      (∀ a : Arc D, Relation.ReflTransGen D.Adj v a.1.1 → (a ∈ P ↔ a ∈ Q))

lemma pathAdjCond_def (D : Digraph N) (s t : N) (P Q : Set (Arc D)) :
    PathAdjCond D s t P Q =
      (∀ v : N, v ≠ s → v ≠ t →
        (∃ a ∈ P, a.1.1 = v ∨ a.1.2 = v) →
        (∃ b ∈ Q, b.1.1 = v ∨ b.1.2 = v) →
        (∀ a : Arc D, Relation.ReflTransGen D.Adj a.1.2 v → (a ∈ P ↔ a ∈ Q)) ∨
          (∀ a : Arc D, Relation.ReflTransGen D.Adj v a.1.1 → (a ∈ P ↔ a ∈ Q))) := rfl

/-- Helper: every arc on a path `p : ArrowWalk D.AdjHom s t` has endpoints on `p.vertices`,
and splitting `p` at `v ∈ p.vertices` separates arcs before `v` from arcs after `v`. -/
private lemma arcSetOfWalk_split_at {D : Digraph N} (hD : D.IsAcyclic)
    {s t v : N} {p₁ : ArrowWalk D.AdjHom s v} {p₂ : ArrowWalk D.AdjHom v t} :
    (∀ a ∈ arcSetOfWalk p₁,
        Relation.ReflTransGen D.Adj a.1.2 v ∧ ¬ Relation.ReflTransGen D.Adj v a.1.1) ∧
      (∀ a ∈ arcSetOfWalk p₂,
        Relation.ReflTransGen D.Adj v a.1.1 ∧ ¬ Relation.ReflTransGen D.Adj a.1.2 v) := by
  constructor
  · intro a ha
    rw [mem_arcSetOfWalk_iff] at ha
    obtain ⟨q₁, q₂, hq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
    have h2v : Relation.ReflTransGen D.Adj a.1.2 v :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
    have hv1 : ¬ Relation.ReflTransGen D.Adj v a.1.1 := fun hv ↦
      hD.not_transGen_self a.1.1 (Relation.TransGen.head' a.2 (h2v.trans hv))
    exact ⟨h2v, hv1⟩
  · intro a ha
    rw [mem_arcSetOfWalk_iff] at ha
    obtain ⟨q₁, q₂, hq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
    have hv1 : Relation.ReflTransGen D.Adj v a.1.1 :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩
    have h2v : ¬ Relation.ReflTransGen D.Adj a.1.2 v := fun h2 ↦
      hD.not_transGen_self a.1.1 (Relation.TransGen.head' a.2 (h2.trans hv1))
    exact ⟨hv1, h2v⟩

/-- Helper: if `a ∈ arcSetOfWalk p`, then `a.1.1` and `a.1.2` appear in `p.vertices`. -/
private lemma endpoints_mem_vertices_of_mem_arcSetOfWalk {D : Digraph N} {u v : N}
    {p : ArrowWalk D.AdjHom u v} {a : Arc D} (ha : a ∈ arcSetOfWalk p) :
    a.1.1 ∈ p.vertices ∧ a.1.2 ∈ p.vertices := by
  rw [mem_arcSetOfWalk_iff] at ha
  refine ⟨ArrowWalk.source_mem_vertices_of_mem_arrows p ha, ?_⟩
  rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) ha)

/-- Helper: if `v` appears on an endpoint of some arc in `arcSetOfWalk p`, then `v ∈ p.vertices`. -/
private lemma mem_vertices_of_exists_arc {D : Digraph N} {s t v : N}
    {p : ArrowWalk D.AdjHom s t} (h : ∃ a ∈ arcSetOfWalk p, a.1.1 = v ∨ a.1.2 = v) :
    v ∈ p.vertices := by
  obtain ⟨a, ha, rfl | rfl⟩ := h
  · exact (endpoints_mem_vertices_of_mem_arcSetOfWalk ha).1
  · exact (endpoints_mem_vertices_of_mem_arcSetOfWalk ha).2

/-- Helper: in an acyclic digraph, no `s`–`t` path is a proper subset of another `s`–`t` path. -/
private lemma eq_of_isSTPath_subset [Finite N] {D : Digraph N} (hD : D.IsAcyclic)
    {s t : N} {P Q : Set (Arc D)} (hP : IsSTPath D s t P) (hQ : IsSTPath D s t Q)
    (hPQ : P ⊆ Q) : P = Q := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  by_contra hne
  have hdiff : ∃ a ∈ Q, a ∉ P := by
    by_contra hall; push Not at hall
    exact hne (Subset.antisymm hPQ hall)
  have hyx_nn : ∀ a, 0 ≤ charVec Q a - charVec P a := fun a ↦ by
    simp only [charVec_apply]
    by_cases haP : a ∈ P
    · simp [haP, hPQ haP]
    · simp [haP]; split_ifs <;> norm_num
  have hflow0 : ∀ v, netOutflow (charVec Q - charVec P) v = 0 := fun v ↦ by
    rw [netOutflow_sub]
    obtain ⟨p, _, hp_path, rfl⟩ := hP
    obtain ⟨q, _, hq_path, rfl⟩ := hQ
    rw [netOutflow_charVec_arrowWalk q hq_path.nodup_arrows v,
      netOutflow_charVec_arrowWalk p hp_path.nodup_arrows v]
    ring
  have h0 := eq_zero_of_netOutflow_eq_zero hD hyx_nn hflow0
  obtain ⟨a, haQ, haP⟩ := hdiff
  have ha0 := h0 a
  simp [charVec_apply, haQ, haP] at ha0

/-- **Vertex adjacency on flow polytopes** (Proposition `PROP_path_adj`): for two distinct
`s`–`t` paths `P` and `Q`, the vertices `χ^P` and `χ^Q` of `F(D)` are adjacent if and only if
whenever `P` and `Q` pass through a common internal node `v`, they coincide either before `v` or
after `v`. -/
theorem prop_path_adj [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {P Q : Set (Arc D)} (hP : IsSTPath D s t P) (hQ : IsSTPath D s t Q) (hPQ : P ≠ Q) :
    IsAdjacentVertices (flowPolytope D s t) (charVec P) (charVec Q) ↔
      PathAdjCond D s t P Q := by
  classical
  let _ : Fintype (Arc D) := Fintype.ofFinite _
  have hpoly := isPolytope_flowPolytope hD s t
  have hPx : charVec P ∈ (flowPolytope D s t).extremePoints ℝ := by
    rw [thm_geometric_reformulation hD]; exact ⟨P, hP, rfl⟩
  have hQx : charVec Q ∈ (flowPolytope D s t).extremePoints ℝ := by
    rw [thm_geometric_reformulation hD]; exact ⟨Q, hQ, rfl⟩
  have hne : charVec P ≠ charVec Q := fun h ↦ hPQ (charVec_injective h)
  rw [isAdjacentVertices_iff_smallest_face hpoly hPx hQx hne]
  have hsmallest := lem_smallest_face hD ![P, Q] fun i ↦ by fin_cases i <;> assumption
  dsimp only at hsmallest
  obtain ⟨hF_face, hF_in, hF_min, hF_ext⟩ := hsmallest
  have hU_eq : (⋃ i : Fin 2, ![P, Q] i) = P ∪ Q := by
    ext a; simp [Fin.exists_fin_two]
  have hsmallest_iff : (∀ r ∈ (flowPolytope D s t).extremePoints ℝ,
      (∀ G, Convex.IsFace (flowPolytope D s t) G → charVec P ∈ G → charVec Q ∈ G → r ∈ G) →
      r = charVec P ∨ r = charVec Q) ↔
      (∀ R : Set (Arc D), IsSTPath D s t R → R ⊆ P ∪ Q → R = P ∨ R = Q) := by
    constructor
    · intro h r hr hsub
      have hrmem : charVec r ∈ {x ∈ flowPolytope D s t | ∀ a, a ∉ ⋃ i, ![P, Q] i → x a = 0} := by
        refine ⟨charVec_mem_flowPolytope hr, fun a ha ↦ ?_⟩
        rw [hU_eq] at ha
        have har : a ∉ r := fun har ↦ ha (hsub har)
        simp [charVec_apply, har]
      have hrext : charVec r ∈ (flowPolytope D s t).extremePoints ℝ := by
        rw [thm_geometric_reformulation hD]; exact ⟨r, hr, rfl⟩
      have hres := h (charVec r) hrext fun G hG hpG hqG ↦
        hF_min G hG (fun i ↦ by fin_cases i <;> assumption) hrmem
      exact hres.imp (fun hx ↦ charVec_injective hx) (fun hx ↦ charVec_injective hx)
    · intro h r hr hmin
      have hrmem : r ∈ {x ∈ flowPolytope D s t | ∀ a, a ∉ ⋃ i, ![P, Q] i → x a = 0} :=
        hmin _ hF_face (hF_in 0) (hF_in 1)
      rw [thm_geometric_reformulation hD] at hr
      obtain ⟨R, hR, rfl⟩ := hr
      have hRU : R ⊆ P ∪ Q := fun a ha ↦ by
        by_contra haU
        have := hrmem.2 a (by rwa [hU_eq])
        simp [charVec_apply, ha] at this
      exact (h R hR hRU).imp (congrArg charVec) (congrArg charVec)
  rw [hsmallest_iff]
  constructor
  · intro hno3 v hvs hvt hvP hvQ
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨a₁, ha₁_le, ha₁_diff⟩, ⟨a₂, ha₂_le, ha₂_diff⟩⟩ := hnot
    have hst : s ≠ t := isSTPath_ne hP
    obtain ⟨p, _, _, rfl⟩ := hP
    obtain ⟨q, _, _, rfl⟩ := hQ
    have hvp : v ∈ p.vertices := mem_vertices_of_exists_arc hvP
    have hvq : v ∈ q.vertices := mem_vertices_of_exists_arc hvQ
    obtain ⟨p₁, p₂, hp_eq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ _ _ p _ hvp
    obtain ⟨q₁, q₂, hq_eq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ _ _ q _ hvq
    let r : ArrowWalk D.AdjHom s t := ArrowWalk.comp p₁ q₂
    have hR : IsSTPath D s t (arcSetOfWalk r) := isSTPath_arcSetOfWalk hD hst r
    have hR_sub : arcSetOfWalk r ⊆ arcSetOfWalk p ∪ arcSetOfWalk q := by
      intro a ha
      rw [arcSetOfWalk_comp] at ha
      rcases ha with ha | ha
      · exact Or.inl (by rw [hp_eq, arcSetOfWalk_comp]; exact Or.inl ha)
      · exact Or.inr (by rw [hq_eq, arcSetOfWalk_comp]; exact Or.inr ha)
    rcases hno3 (arcSetOfWalk r) hR hR_sub with hrp | hrq
    · have hp₁_split := arcSetOfWalk_split_at hD (p₁ := p₁) (p₂ := p₂)
      have hq₁_split := arcSetOfWalk_split_at hD (p₁ := q₁) (p₂ := q₂)
      have hp_eq' : arcSetOfWalk p = arcSetOfWalk p₁ ∪ arcSetOfWalk p₂ := by
        rw [hp_eq, arcSetOfWalk_comp]
      have hq_eq' : arcSetOfWalk q = arcSetOfWalk q₁ ∪ arcSetOfWalk q₂ := by
        rw [hq_eq, arcSetOfWalk_comp]
      have hr_eq' : arcSetOfWalk r = arcSetOfWalk p₁ ∪ arcSetOfWalk q₂ := arcSetOfWalk_comp p₁ q₂
      have ha₂_eq : a₂ ∈ arcSetOfWalk p ↔ a₂ ∈ arcSetOfWalk q := by
        have ha₂p : a₂ ∈ arcSetOfWalk p ↔ a₂ ∈ arcSetOfWalk p₂ := by
          rw [hp_eq', Set.mem_union]
          exact ⟨fun h ↦ h.resolve_left fun h1 ↦ (hp₁_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
        have ha₂q : a₂ ∈ arcSetOfWalk q ↔ a₂ ∈ arcSetOfWalk q₂ := by
          rw [hq_eq', Set.mem_union]
          exact ⟨fun h ↦ h.resolve_left fun h1 ↦ (hq₁_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
        have ha₂r : a₂ ∈ arcSetOfWalk r ↔ a₂ ∈ arcSetOfWalk q₂ := by
          rw [hr_eq', Set.mem_union]
          exact ⟨fun h ↦ h.resolve_left fun h1 ↦ (hp₁_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
        rw [ha₂p, ha₂q, ← ha₂r, hrp, ha₂p]
      exact (ha₂_diff.elim (fun h ↦ h.2 (ha₂_eq.mp h.1)) (fun h ↦ h.1 (ha₂_eq.mpr h.2)))
    · have hp₁_split := arcSetOfWalk_split_at hD (p₁ := p₁) (p₂ := p₂)
      have hq₁_split := arcSetOfWalk_split_at hD (p₁ := q₁) (p₂ := q₂)
      have hp_eq' : arcSetOfWalk p = arcSetOfWalk p₁ ∪ arcSetOfWalk p₂ := by
        rw [hp_eq, arcSetOfWalk_comp]
      have hq_eq' : arcSetOfWalk q = arcSetOfWalk q₁ ∪ arcSetOfWalk q₂ := by
        rw [hq_eq, arcSetOfWalk_comp]
      have hr_eq' : arcSetOfWalk r = arcSetOfWalk p₁ ∪ arcSetOfWalk q₂ := arcSetOfWalk_comp p₁ q₂
      have ha₁_eq : a₁ ∈ arcSetOfWalk p ↔ a₁ ∈ arcSetOfWalk q := by
        have ha₁p : a₁ ∈ arcSetOfWalk p ↔ a₁ ∈ arcSetOfWalk p₁ := by
          rw [hp_eq', Set.mem_union]
          exact ⟨fun h ↦ h.resolve_right fun h2 ↦ (hp₁_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
        have ha₁q : a₁ ∈ arcSetOfWalk q ↔ a₁ ∈ arcSetOfWalk q₁ := by
          rw [hq_eq', Set.mem_union]
          exact ⟨fun h ↦ h.resolve_right fun h2 ↦ (hq₁_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
        have ha₁r : a₁ ∈ arcSetOfWalk r ↔ a₁ ∈ arcSetOfWalk p₁ := by
          rw [hr_eq', Set.mem_union]
          exact ⟨fun h ↦ h.resolve_right fun h2 ↦ (hq₁_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
        rw [ha₁p, ha₁q, ← ha₁r, hrq, ha₁q]
      exact (ha₁_diff.elim (fun h ↦ h.2 (ha₁_eq.mp h.1)) (fun h ↦ h.1 (ha₁_eq.mpr h.2)))
  · intro hcond R hR hR_sub
    by_contra hneither
    push Not at hneither
    obtain ⟨hRP, hRQ⟩ := hneither
    have hnot_sub_P : ¬ R ⊆ P := fun hsub ↦ hRP (eq_of_isSTPath_subset hD hR hP hsub)
    have hnot_sub_Q : ¬ R ⊆ Q := fun hsub ↦ hRQ (eq_of_isSTPath_subset hD hR hQ hsub)
    obtain ⟨r, _, hr_path, rfl⟩ := hR
    have hex_out : ∃ b ∈ r.arrows, (⟨(b.1, b.2.1), b.2.2.down⟩ : Arc D) ∉ P ∩ Q := by
      by_contra hall; push Not at hall
      exact hnot_sub_P fun a ha ↦ (hall ⟨a.1.1, a.1.2, ⟨a.2⟩⟩ ha).1
    have hlist_split : ∀ (l : List (Σ x y, D.AdjHom x y)),
        (∃ b ∈ l, (⟨(b.1, b.2.1), b.2.2.down⟩ : Arc D) ∉ P ∩ Q) →
        ∃ (l₁ : List (Σ x y, D.AdjHom x y)) (b : Σ x y, D.AdjHom x y)
          (l₂ : List (Σ x y, D.AdjHom x y)),
          l = l₁ ++ b :: l₂ ∧
          (∀ c ∈ l₁, (⟨(c.1, c.2.1), c.2.2.down⟩ : Arc D) ∈ P ∩ Q) ∧
          (⟨(b.1, b.2.1), b.2.2.down⟩ : Arc D) ∉ P ∩ Q := by
      intro l hl
      induction l with
      | nil => obtain ⟨_, h, _⟩ := hl; simp at h
      | cons x xs ih =>
        by_cases hx : (⟨(x.1, x.2.1), x.2.2.down⟩ : Arc D) ∈ P ∩ Q
        · obtain ⟨b, hb, hbout⟩ := hl
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact (hbout hx).elim
          · obtain ⟨l₁, b', l₂, hEq, hpref, hbout'⟩ := ih ⟨b, hb, hbout⟩
            refine ⟨x :: l₁, b', l₂, by rw [hEq]; rfl, ?_, hbout'⟩
            intro c hc; rw [List.mem_cons] at hc
            exact hc.elim (fun h ↦ h ▸ hx) (hpref c)
        · exact ⟨[], x, xs, rfl, by simp, hx⟩
    obtain ⟨l₁, a₁, l₂, hl_eq, hl₁_in, ha₁_not⟩ := hlist_split r.arrows hex_out
    let arc₁ : Arc D := ⟨(a₁.1, a₁.2.1), a₁.2.2.down⟩
    have ha₁_R : arc₁ ∈ arcSetOfWalk r := by
      rw [mem_arcSetOfWalk_iff, hl_eq]
      exact List.mem_append_right _ (List.mem_cons_self)
    have hcase : ∀ (P' Q' : Set (Arc D)), IsSTPath D s t P' → IsSTPath D s t Q' →
        arcSetOfWalk r ⊆ P' ∪ Q' → PathAdjCond D s t P' Q' →
        (¬ arcSetOfWalk r ⊆ P') → arc₁ ∈ P' → arc₁ ∉ Q' →
        (∀ c ∈ l₁, (⟨(c.1, c.2.1), c.2.2.down⟩ : Arc D) ∈ P' ∩ Q') → False := by
      intro P' Q' hP' hQ' hsub' hcond' hnotP' ha₁P' ha₁nQ' hl₁'
      have hex_l₂ : ∃ c ∈ l₂, (⟨(c.1, c.2.1), c.2.2.down⟩ : Arc D) ∉ P' := by
        by_contra hall; push Not at hall
        apply hnotP'
        intro a ha
        rw [mem_arcSetOfWalk_iff, hl_eq, List.mem_append, List.mem_cons] at ha
        rcases ha with h | h | h
        · exact (hl₁' _ h).1
        · have hpair : a.1 = arc₁.1 :=
            Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ x y, D.AdjHom x y ↦ z.2.1) h)
          have ha_eq : a = arc₁ := Subtype.ext hpair
          exact ha_eq ▸ ha₁P'
        · exact hall _ h
      have hsplit_l₂ : ∀ (xs : List (Σ x y, D.AdjHom x y)),
          (∃ c ∈ xs, (⟨(c.1, c.2.1), c.2.2.down⟩ : Arc D) ∉ P') →
          ∃ (m₁ : List (Σ x y, D.AdjHom x y)) (a₂ : Σ x y, D.AdjHom x y)
            (m₂ : List (Σ x y, D.AdjHom x y)),
            xs = m₁ ++ a₂ :: m₂ ∧
            (∀ c ∈ m₁, (⟨(c.1, c.2.1), c.2.2.down⟩ : Arc D) ∈ P') ∧
            (⟨(a₂.1, a₂.2.1), a₂.2.2.down⟩ : Arc D) ∉ P' := by
        intro xs hxs
        induction xs with
        | nil => obtain ⟨_, h, _⟩ := hxs; simp at h
        | cons x xs ih =>
          by_cases hx : (⟨(x.1, x.2.1), x.2.2.down⟩ : Arc D) ∈ P'
          · obtain ⟨c, hc, hcout⟩ := hxs
            rw [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact (hcout hx).elim
            · obtain ⟨m₁, a₂, m₂, hEq, hpref, hout⟩ := ih ⟨c, hc, hcout⟩
              refine ⟨x :: m₁, a₂, m₂, by rw [hEq]; rfl, ?_, hout⟩
              intro y hy; rw [List.mem_cons] at hy
              exact hy.elim (fun h ↦ h ▸ hx) (hpref y)
          · exact ⟨[], x, xs, rfl, by simp, hx⟩
      obtain ⟨m₁, a₂, m₂, hl₂_eq, hm₁_in, ha₂_not⟩ := hsplit_l₂ l₂ hex_l₂
      let arc₂ : Arc D := ⟨(a₂.1, a₂.2.1), a₂.2.2.down⟩
      have ha₂_R : arc₂ ∈ arcSetOfWalk r := by
        rw [mem_arcSetOfWalk_iff, hl_eq, hl₂_eq]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          List.mem_cons_self))
      have ha₂_Q' : arc₂ ∈ Q' := (hsub' ha₂_R).resolve_left ha₂_not
      have ha₂_mem : ⟨a₂.1, a₂.2.1, a₂.2.2⟩ ∈ r.arrows := by
        rw [hl_eq, hl₂_eq]; simp
      obtain ⟨r₁, r₂, hr_split⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha₂_mem
      have hr₁_eq : l₁ ++ a₁ :: m₁ = r₁.arrows := by
        have hcomp : r.arrows = r₁.arrows ++ a₂ :: r₂.arrows := by
          have ha₂_sig : (⟨a₂.1, a₂.2.1, a₂.2.2⟩ : Σ x y, D.AdjHom x y) = a₂ := rfl
          rw [hr_split, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
            ArrowWalk.arrows_nil, List.nil_append, List.singleton_append, ha₂_sig]
        have hl_cat : (l₁ ++ a₁ :: m₁) ++ a₂ :: m₂ = r₁.arrows ++ a₂ :: r₂.arrows := by
          rw [← hcomp, hl_eq, hl₂_eq]; simp [List.append_assoc]
        have hnodup' : ((l₁ ++ a₁ :: m₁) ++ a₂ :: m₂).Nodup := by
          rw [hl_cat, ← hcomp]; exact hr_path.nodup_arrows
        have hmem_l : ∀ {L₁ L₂ R₁ R₂ : List (Σ x y, D.AdjHom x y)} {x : Σ x y, D.AdjHom x y},
            (L₁ ++ x :: L₂).Nodup → L₁ ++ x :: L₂ = R₁ ++ x :: R₂ → L₁ = R₁ := by
          intro L₁ L₂ R₁ R₂ x hnd heq
          induction L₁ generalizing R₁ with
          | nil =>
            cases R₁ with
            | nil => rfl
            | cons y ys =>
              simp only [List.nil_append] at heq
              cases heq
              exact ((List.nodup_cons.mp hnd).1 (by simp)).elim
          | cons z zs ih =>
            cases R₁ with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, _⟩
              exact ((List.nodup_cons.mp hnd).1 (by simp)).elim
            | cons y ys =>
              simp only [List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, heq'⟩
              congr 1; exact ih (List.nodup_cons.mp hnd).2 heq'
        exact hmem_l hnodup' hl_cat
      have ha₁_mem_r₁ : a₁ ∈ r₁.arrows := by rw [← hr₁_eq]; simp
      let v : N := a₂.1
      have hv_ne_s : v ≠ s := by
        rintro rfl
        have hcy : Relation.TransGen D.Adj v v := by
          obtain ⟨q₁, q₂, _⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha₁_mem_r₁
          have ha₁_trans : Relation.TransGen D.Adj a₁.1 a₁.2.1 :=
            Relation.TransGen.single a₁.2.2.down
          have h1 : Relation.ReflTransGen D.Adj v a₁.1 :=
            Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₁⟩
          have h2 : Relation.ReflTransGen D.Adj a₁.2.1 v :=
            Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
          exact (Relation.TransGen.trans_right h1 ha₁_trans).trans_left h2
        exact hD.not_transGen_self v hcy
      have hv_ne_t : v ≠ t := by
        rintro rfl
        exact hD.not_transGen_self v (Relation.TransGen.head' a₂.2.2.down
          (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r₂⟩))
      have hv_on_P' : ∃ a ∈ P', a.1.1 = v ∨ a.1.2 = v := by
        have hlast_eq : ∃ c ∈ r₁.arrows, c.2.1 = v := by
          cases hr1 : r₁ with
          | nil =>
            rw [hr1] at ha₁_mem_r₁; simp at ha₁_mem_r₁
          | cons r₁' e' =>
            rename_i z
            exact ⟨⟨z, v, e'⟩, by
              rw [ArrowWalk.arrows_cons]
              exact List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
        obtain ⟨c, hc_mem, hc_tgt⟩ := hlast_eq
        have hc_in_P' : (⟨(c.1, c.2.1), c.2.2.down⟩ : Arc D) ∈ P' := by
          rw [← hr₁_eq, List.mem_append, List.mem_cons] at hc_mem
          rcases hc_mem with hx | rfl | hx
          · exact (hl₁' c hx).1
          · exact ha₁P'
          · exact hm₁_in c hx
        exact ⟨⟨(c.1, c.2.1), c.2.2.down⟩, hc_in_P', Or.inr hc_tgt⟩
      have hv_on_Q' : ∃ b ∈ Q', b.1.1 = v ∨ b.1.2 = v := ⟨arc₂, ha₂_Q', Or.inl rfl⟩
      rcases hcond' v hv_ne_s hv_ne_t hv_on_P' hv_on_Q' with hbef | haft
      · have hsplit := arcSetOfWalk_split_at hD
          (p₁ := r₁) (p₂ := ((ArrowWalk.nil v).cons a₂.2.2).comp r₂)
        have ha₁_r1 : arc₁ ∈ arcSetOfWalk r₁ := by
          rw [mem_arcSetOfWalk_iff]; exact ha₁_mem_r₁
        have ha₁_le := (hsplit.1 arc₁ ha₁_r1).1
        exact ha₁nQ' ((hbef arc₁ ha₁_le).mp ha₁P')
      · exact ha₂_not ((haft arc₂ Relation.ReflTransGen.refl).mpr ha₂_Q')
    by_cases ha₁P : arc₁ ∈ P
    · have ha₁nQ : arc₁ ∉ Q := fun h ↦ ha₁_not ⟨ha₁P, h⟩
      exact hcase P Q hP hQ hR_sub hcond hnot_sub_P ha₁P ha₁nQ hl₁_in
    · have ha₁Q : arc₁ ∈ Q := (hR_sub ha₁_R).resolve_left ha₁P
      have hcond_sym : PathAdjCond D s t Q P := fun v h1 h2 hq hp ↦ by
        rcases hcond v h1 h2 hp hq with h | h
        · exact Or.inl fun a ha ↦ (h a ha).symm
        · exact Or.inr fun a ha ↦ (h a ha).symm
      exact hcase Q P hQ hP (Set.union_comm P Q ▸ hR_sub) hcond_sym hnot_sub_Q ha₁Q ha₁P
        fun c hc ↦ ⟨(hl₁_in c hc).2, (hl₁_in c hc).1⟩

/-- **Naddef–Pulleyblank combinatorial polytope / midpoint property** (Remark `REM_NP_MT`):
for any two distinct non-adjacent vertices `χ^P` and `χ^Q` of `F(D)`, there exist two `s`–`t` paths
`R` and `S` (distinct from `P` and `Q`) with `(χ^P + χ^Q) / 2 = (χ^R + χ^S) / 2`. -/
theorem rem_np_mt [Fintype N] {D : Digraph N} (hD : D.IsAcyclic) {s t : N}
    {P Q : Set (Arc D)} (hP : IsSTPath D s t P) (hQ : IsSTPath D s t Q) (hPQ : P ≠ Q)
    (hnadj : ¬ IsAdjacentVertices (flowPolytope D s t) (charVec P) (charVec Q)) :
    ∃ R S : Set (Arc D), IsSTPath D s t R ∧ IsSTPath D s t S ∧
      R ≠ P ∧ R ≠ Q ∧ S ≠ P ∧ S ≠ Q ∧
      (2 : ℝ)⁻¹ • (charVec P + charVec Q) = (2 : ℝ)⁻¹ • (charVec R + charVec S) := by
  classical
  have hst : s ≠ t := isSTPath_ne hP
  have hnot := (prop_path_adj hD hP hQ hPQ).not.mp hnadj
  simp only [PathAdjCond] at hnot
  push Not at hnot
  obtain ⟨v, _, _, hvP, hvQ, ⟨a₁, ha₁_le, ha₁_diff⟩, ⟨a₂, ha₂_le, ha₂_diff⟩⟩ := hnot
  obtain ⟨p, _, _, rfl⟩ := hP
  obtain ⟨q, _, _, rfl⟩ := hQ
  have hvp : v ∈ p.vertices := mem_vertices_of_exists_arc hvP
  have hvq : v ∈ q.vertices := mem_vertices_of_exists_arc hvQ
  obtain ⟨p₁, p₂, hp_eq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ _ _ p _ hvp
  obtain ⟨q₁, q₂, hq_eq⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices N ⟨D.AdjHom⟩ _ _ q _ hvq
  let r : ArrowWalk D.AdjHom s t := ArrowWalk.comp p₁ q₂
  let s' : ArrowWalk D.AdjHom s t := ArrowWalk.comp q₁ p₂
  let R : Set (Arc D) := arcSetOfWalk r
  let S : Set (Arc D) := arcSetOfWalk s'
  have hR : IsSTPath D s t R := isSTPath_arcSetOfWalk hD hst r
  have hS : IsSTPath D s t S := isSTPath_arcSetOfWalk hD hst s'
  have hp_split := arcSetOfWalk_split_at hD (p₁ := p₁) (p₂ := p₂)
  have hq_split := arcSetOfWalk_split_at hD (p₁ := q₁) (p₂ := q₂)
  have hp_eq' : arcSetOfWalk p = arcSetOfWalk p₁ ∪ arcSetOfWalk p₂ := by
    rw [hp_eq, arcSetOfWalk_comp]
  have hq_eq' : arcSetOfWalk q = arcSetOfWalk q₁ ∪ arcSetOfWalk q₂ := by
    rw [hq_eq, arcSetOfWalk_comp]
  have hr_eq' : R = arcSetOfWalk p₁ ∪ arcSetOfWalk q₂ := arcSetOfWalk_comp p₁ q₂
  have hs_eq' : S = arcSetOfWalk q₁ ∪ arcSetOfWalk p₂ := arcSetOfWalk_comp q₁ p₂
  have hRP : R ≠ arcSetOfWalk p := fun h ↦ by
    have hp2 : a₂ ∈ arcSetOfWalk p ↔ a₂ ∈ arcSetOfWalk p₂ := by
      rw [hp_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_left fun h1 ↦ (hp_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
    have hq2 : a₂ ∈ arcSetOfWalk q ↔ a₂ ∈ arcSetOfWalk q₂ := by
      rw [hq_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_left fun h1 ↦ (hq_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
    have hr2 : a₂ ∈ R ↔ a₂ ∈ arcSetOfWalk q₂ := by
      rw [hr_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_left fun h1 ↦ (hp_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
    have ha₂_eq : a₂ ∈ arcSetOfWalk p ↔ a₂ ∈ arcSetOfWalk q := by
      rw [hp2, hq2, ← hr2, h, hp2]
    exact ha₂_diff.elim (fun h' ↦ h'.2 (ha₂_eq.mp h'.1)) (fun h' ↦ h'.1 (ha₂_eq.mpr h'.2))
  have hRQ : R ≠ arcSetOfWalk q := fun h ↦ by
    have hp1 : a₁ ∈ arcSetOfWalk p ↔ a₁ ∈ arcSetOfWalk p₁ := by
      rw [hp_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_right fun h2 ↦ (hp_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
    have hq1 : a₁ ∈ arcSetOfWalk q ↔ a₁ ∈ arcSetOfWalk q₁ := by
      rw [hq_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_right fun h2 ↦ (hq_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
    have hr1 : a₁ ∈ R ↔ a₁ ∈ arcSetOfWalk p₁ := by
      rw [hr_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_right fun h2 ↦ (hq_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
    have ha₁_eq : a₁ ∈ arcSetOfWalk p ↔ a₁ ∈ arcSetOfWalk q := by
      rw [hp1, hq1, ← hr1, h, hq1]
    exact ha₁_diff.elim (fun h' ↦ h'.2 (ha₁_eq.mp h'.1)) (fun h' ↦ h'.1 (ha₁_eq.mpr h'.2))
  have hSP : S ≠ arcSetOfWalk p := fun h ↦ by
    have hp1 : a₁ ∈ arcSetOfWalk p ↔ a₁ ∈ arcSetOfWalk p₁ := by
      rw [hp_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_right fun h2 ↦ (hp_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
    have hq1 : a₁ ∈ arcSetOfWalk q ↔ a₁ ∈ arcSetOfWalk q₁ := by
      rw [hq_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_right fun h2 ↦ (hq_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
    have hs1 : a₁ ∈ S ↔ a₁ ∈ arcSetOfWalk q₁ := by
      rw [hs_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_right fun h2 ↦ (hp_split.2 a₁ h2).2 ha₁_le, Or.inl⟩
    have ha₁_eq : a₁ ∈ arcSetOfWalk p ↔ a₁ ∈ arcSetOfWalk q := by
      rw [hp1, hq1, ← hs1, h, hp1]
    exact ha₁_diff.elim (fun h' ↦ h'.2 (ha₁_eq.mp h'.1)) (fun h' ↦ h'.1 (ha₁_eq.mpr h'.2))
  have hSQ : S ≠ arcSetOfWalk q := fun h ↦ by
    have hp2 : a₂ ∈ arcSetOfWalk p ↔ a₂ ∈ arcSetOfWalk p₂ := by
      rw [hp_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_left fun h1 ↦ (hp_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
    have hq2 : a₂ ∈ arcSetOfWalk q ↔ a₂ ∈ arcSetOfWalk q₂ := by
      rw [hq_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_left fun h1 ↦ (hq_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
    have hs2 : a₂ ∈ S ↔ a₂ ∈ arcSetOfWalk p₂ := by
      rw [hs_eq', Set.mem_union]
      exact ⟨fun hm ↦ hm.resolve_left fun h1 ↦ (hq_split.1 a₂ h1).2 ha₂_le, Or.inr⟩
    have ha₂_eq : a₂ ∈ arcSetOfWalk p ↔ a₂ ∈ arcSetOfWalk q := by
      rw [hp2, hq2, ← hs2, h, hq2]
    exact ha₂_diff.elim (fun h' ↦ h'.2 (ha₂_eq.mp h'.1)) (fun h' ↦ h'.1 (ha₂_eq.mpr h'.2))
  refine ⟨R, S, hR, hS, hRP, hRQ, hSP, hSQ, ?_⟩
  congr 1
  ext a
  simp only [Pi.add_apply, charVec_apply, hp_eq', hq_eq', hr_eq', hs_eq', Set.mem_union]
  by_cases hp1 : a ∈ arcSetOfWalk p₁ <;> by_cases hp2 : a ∈ arcSetOfWalk p₂ <;>
    by_cases hq1 : a ∈ arcSetOfWalk q₁ <;> by_cases hq2 : a ∈ arcSetOfWalk q₂
  all_goals
    try exact absurd (hp_split.2 a hp2).2 (fun h ↦ h (hp_split.1 a hp1).1)
  all_goals
    try exact absurd (hq_split.2 a hq2).2 (fun h ↦ h (hq_split.1 a hq1).1)
  all_goals
    try exact absurd (hq_split.2 a hq2).2 (fun h ↦ h (hp_split.1 a hp1).1)
  all_goals
    try exact absurd (hp_split.2 a hp2).2 (fun h ↦ h (hq_split.1 a hq1).1)
  all_goals simp [hp1, hp2, hq1, hq2]

end NetworkFlows

end Papers.arxiv_2207_06925
