module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v1),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.LowerBound
public import Papers.arxiv_2207_02664.SpanningHyperforest

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pair-Difference Quadratic Forms and Lemma 5.10

This module formalizes Lemma 5.8 extended to arbitrary finite Berge-acyclic hyperforests
(`hyperforest_starDiff_linearIndependent`), pair-difference quadratic forms `symmPairMatrix`
together with their `2`-uniform support hypergraphs `suppSignedHypergraph` and
`posSignedHypergraph`, `2`-uniform Lemma 5.10 (`twoUniform_quadratic_inertia_bounds`), and a
concrete rank-`3` counterexample (`quadratic_inertia_rank3_counterexample`) showing that Lemma 5.10
requires `2`-uniformity (Zhang–Hou, `arXiv:2207.02664v1`).

## Main declarations

- `SignedHypergraph.hyperforest_starDiff_linearIndependent`: linear independence of
  `∑_{e ∈ T_H} (|e| - 1)` edge-difference linear forms on a finite Berge-acyclic hypergraph.
- `SignedHypergraph.symmPairMatrix`, `SignedHypergraph.suppSignedHypergraph`,
  `SignedHypergraph.posSignedHypergraph`: symmetric matrix and support hypergraphs for
  `∑_{i, j} a_{ij} (x_i - x_j)^2`.
- `SignedHypergraph.twoUniform_quadratic_inertia_bounds`,
  `SignedHypergraph.quadratic_inertia_bounds_of_symmPairMatrix`: `2`-uniform Lemma 5.10.
- `SignedHypergraph.quadratic_inertia_rank3_counterexample`: rank-`3` failure of Lemma 5.10.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v1`):
  - Lemma 5.8: `SignedHypergraph.hyperforest_starDiff_linearIndependent`.
  - Lemma 5.10: `SignedHypergraph.twoUniform_quadratic_inertia_bounds`,
    `SignedHypergraph.quadratic_inertia_bounds_of_symmPairMatrix`,
    `SignedHypergraph.quadratic_inertia_rank3_counterexample`.
-/

public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset InnerProductSpace Matrix

namespace SignedHypergraph

/-! ### 1. Hyperforest Edge-Difference Linear Independence and Pair-Difference Quadratic Forms -/

section Lemma510

private lemma image_val_subtype_eq {V : Type*} [DecidableEq V] {p : V → Prop}
    [DecidablePred p] {e : Finset V} (hp : ∀ x ∈ e, p x) :
    (e.subtype p).image Subtype.val = e := by
  ext z
  simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hp z hz, hz⟩⟩

private def strictSubWalkMap {V : Type*} [DecidableEq V] (H : SignedHypergraph V) (A : Finset V) :
    ∀ {a b : {v : V // v ∈ A}}, (H.strictSub A).toHypergraph.Walk a b →
      H.toHypergraph.Walk a.1 b.1
  | _, _, .nil _ => .nil (by simp [toHypergraph_vertexSet])
  | a, _, @Hypergraph.Walk.cons _ _ _ b _ s hs ha hb hab p =>
    let hs' : (Subtype.val '' s) ∈ H.toHypergraph.edgeSet := by
      obtain ⟨e', he', rfl⟩ := hs
      exact ⟨e'.image Subtype.val, (mem_strictSub_edges_iff H A).mp he', by simp⟩
    .cons (Subtype.val '' s) hs' ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      (fun h ↦ hab (Subtype.ext h)) (strictSubWalkMap H A p)

private lemma strictSubWalkMap_length {V : Type*} [DecidableEq V] (H : SignedHypergraph V)
    (A : Finset V) {a b : {v : V // v ∈ A}} (p : (H.strictSub A).toHypergraph.Walk a b) :
    (strictSubWalkMap H A p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (· + 1) ih

private lemma strictSubWalkMap_vertices {V : Type*} [DecidableEq V] (H : SignedHypergraph V)
    (A : Finset V) {a b : {v : V // v ∈ A}} (p : (H.strictSub A).toHypergraph.Walk a b) :
    (strictSubWalkMap H A p).vertices = p.vertices.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) ih

private lemma strictSubWalkMap_edges {V : Type*} [DecidableEq V] (H : SignedHypergraph V)
    (A : Finset V) {a b : {v : V // v ∈ A}} (p : (H.strictSub A).toHypergraph.Walk a b) :
    (strictSubWalkMap H A p).edges = p.edges.map (Set.image Subtype.val) := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) ih

private def pairGraph {V : Type*} [Fintype V] [DecidableEq V] (p : V → V → Prop) [DecidableRel p] :
    SignedHypergraph V :=
  let E : Finset (Finset V) :=
    (Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ p q.1 q.2)).image fun q ↦ {q.1, q.2}
  { edges := E
    incidenceSign := fun v e ↦ if e ∈ E ∧ v ∈ e then 1 else 0
    incidenceSign_mem := fun _ he _ hv ↦
      Or.inl (ite_eq_left_iff.mpr (fun h ↦ (h ⟨he, hv⟩).elim))
    incidenceSign_eq_zero_of_notMem := fun _ _ h ↦
      ite_eq_right_iff.mpr (fun h' ↦ (h h').elim) }

private lemma mem_pairGraph_edges_iff {V : Type*} [Fintype V] [DecidableEq V] {p : V → V → Prop}
    [DecidableRel p] (hp : ∀ i j, p i j ↔ p j i) {i j : V} (hij : i ≠ j) :
    ({i, j} : Finset V) ∈ (pairGraph p).edges ↔ p i j := by
  change ({i, j} : Finset V) ∈
    (Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ p q.1 q.2)).image (fun q ↦ {q.1, q.2}) ↔ _
  rw [Finset.mem_image]
  refine ⟨?_, fun h ↦ ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, h⟩, rfl⟩⟩
  rintro ⟨⟨q1, q2⟩, hq, hEq⟩; rw [Finset.mem_filter] at hq
  have h1 : q1 ∈ ({i, j} : Finset V) := hEq ▸ Finset.mem_insert_self _ _
  have h2 : q2 ∈ ({i, j} : Finset V) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd rfl hq.2.1
  · exact hq.2.2
  · exact (hp q1 q2).mp hq.2.2
  · exact absurd rfl hq.2.1

private lemma pairGraph_twoUniform {V : Type*} [Fintype V] [DecidableEq V] (p : V → V → Prop)
    [DecidableRel p] : ∀ e ∈ (pairGraph p).edges, e.card = 2 := by
  intro e he
  change e ∈ (Finset.univ.filter (fun q : V × V ↦ q.1 ≠ q.2 ∧ p q.1 q.2)).image _ at he
  rw [Finset.mem_image] at he; obtain ⟨q, hq, rfl⟩ := he
  exact Finset.card_pair (Finset.mem_filter.mp hq).2.1

private lemma pairGraph_mono {V : Type*} [Fintype V] [DecidableEq V] {p₁ p₂ : V → V → Prop}
    [DecidableRel p₁] [DecidableRel p₂] (hp : ∀ i j, p₁ i j → p₂ i j) :
    (pairGraph p₁).edges ⊆ (pairGraph p₂).edges := by
  intro e he
  change e ∈ (Finset.univ.filter _).image _ at he ⊢
  rw [Finset.mem_image] at he ⊢; obtain ⟨q, hq, rfl⟩ := he; rw [Finset.mem_filter] at hq
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2.1, hp _ _ hq.2.2⟩, rfl⟩

/-- **Hyperforest Lemma 5.8**: in any finite Berge-acyclic signed hypergraph `T_H` with nonempty
hyperedges, choosing one root vertex `root e ∈ e` per edge yields `∑_{e ∈ T_H} (|e| - 1)` linearly
independent edge-difference linear forms (via Lemma 5.8 `supertree_starDiff_linearIndependent` on
each connected component). -/
theorem hyperforest_starDiff_linearIndependent {V : Type*} [Finite V] [DecidableEq V]
    (T_H : SignedHypergraph V) (hne : ∀ e ∈ T_H.edges, e.Nonempty)
    (hacyc : T_H.toHypergraph.IsAcyclic) (root : T_H.edges → V)
    (hroot : ∀ e : T_H.edges, root e ∈ e.1) :
    LinearIndependent ℝ
      (fun (p : Σ e : T_H.edges, {w : V // w ∈ e.1.erase (root e)}) ↦
        (LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (root p.1) -
          LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) p.2.1)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨e₀, w₀⟩
  let C : Set V := T_H.toHypergraph.componentOf (root e₀)
  let A : Finset V := Finset.univ.filter (· ∈ C)
  let S : SignedHypergraph {v : V // v ∈ A} := T_H.strictSub A
  have hC_sub : ∀ e : T_H.edges, root e ∈ C ↔ e.1 ⊆ A := fun e ↦ by
    refine ⟨fun hm z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      fun hs ↦ (Finset.mem_filter.mp (hs (hroot e))).2⟩
    have hsub := T_H.toHypergraph.subset_componentOf_of_mem_edgeSet
      ((T_H.coe_mem_toHypergraph_edgeSet_iff e.1).mpr e.2) (hroot e) hz
    have hcomp := T_H.toHypergraph.componentOf_eq_of_mem_components
      (T_H.toHypergraph.componentOf_mem_components (by simp [toHypergraph_vertexSet])) hm
    change z ∈ T_H.toHypergraph.componentOf (root e₀); rwa [← hcomp]
  have hS_conn : S.IsConnected := by
    rw [isConnected_def, Hypergraph.isConnected_def]
    have hroot_A : root e₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      T_H.toHypergraph.mem_componentOf_self (by simp [toHypergraph_vertexSet])⟩
    refine ⟨⟨⟨root e₀, hroot_A⟩, by simp [toHypergraph_vertexSet]⟩, fun u _ v _ ↦ ?_⟩
    have huv : T_H.toHypergraph.VertReachable u.1 v.1 :=
      (Hypergraph.mem_componentOf_iff.mp (Finset.mem_filter.mp u.2).2).symm.trans
        (Hypergraph.mem_componentOf_iff.mp (Finset.mem_filter.mp v.2).2)
    refine ⟨by simp [toHypergraph_vertexSet], by simp [toHypergraph_vertexSet], ?_⟩
    suffices key : ∀ {a b : V}, Relation.ReflTransGen T_H.toHypergraph.Adj a b →
        ∀ (ha : a ∈ A) (hb : b ∈ A),
        Relation.ReflTransGen S.toHypergraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ from key huv.2.2 u.2 v.2
    intro a b hr; induction hr with
    | refl => exact fun _ _ ↦ .refl
    | @tail b d _ hadj ih =>
      intro ha hd; obtain ⟨e, he, hb_e, hd_e⟩ := T_H.toHypergraph_adj_iff.mp hadj
      have hdC : d ∈ C := (Finset.mem_filter.mp hd).2
      have hbC : b ∈ C := Hypergraph.mem_componentOf_iff.mpr
        ((Hypergraph.mem_componentOf_iff.mp hdC).trans (Hypergraph.VertReachable.of_mem_edgeSet
          ((T_H.coe_mem_toHypergraph_edgeSet_iff e).mpr he) hb_e hd_e).symm)
      have he_sub : e ⊆ A := fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Hypergraph.mem_componentOf_iff.mpr ((Hypergraph.mem_componentOf_iff.mp hbC).trans
          (Hypergraph.VertReachable.of_mem_edgeSet
            ((T_H.coe_mem_toHypergraph_edgeSet_iff e).mpr he) hb_e hz))⟩
      have he' : e.subtype (· ∈ A) ∈ S.edges := by
        rw [mem_strictSub_edges_iff, image_val_subtype_eq he_sub]; exact he
      exact (ih ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbC⟩)).tail
        (S.toHypergraph_adj_iff.mpr ⟨e.subtype (· ∈ A), he',
          Finset.mem_subtype.mpr hb_e, Finset.mem_subtype.mpr hd_e⟩)
  have hS_ne : S.toHypergraph.HasNonemptyEdges := by
    rintro _ ⟨e', he', rfl⟩
    obtain ⟨w, hw⟩ := hne _ ((mem_strictSub_edges_iff T_H A).mp he')
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw; exact ⟨w', hw'⟩
  have hS_acyc : S.toHypergraph.IsAcyclic := by
    rw [Hypergraph.isAcyclic_def]; intro u w hcyc; rw [Hypergraph.Walk.isCycle_iff] at hcyc
    exact hacyc (strictSubWalkMap T_H A w) ((Hypergraph.Walk.isCycle_iff).mpr
      ⟨by rw [strictSubWalkMap_length]; exact hcyc.1,
       by rw [strictSubWalkMap_vertices, ← List.map_tail]; exact hcyc.2.1.map Subtype.val_injective,
       by rw [strictSubWalkMap_edges]
          exact hcyc.2.2.map (Set.image_injective.mpr Subtype.val_injective)⟩)
  let rootS : S.edges → {v : V // v ∈ A} := fun e' ↦
    ⟨root ⟨e'.1.image Subtype.val, (mem_strictSub_edges_iff T_H A).mp e'.2⟩, by
      obtain ⟨w, -, hw⟩ := Finset.mem_image.mp (hroot ⟨e'.1.image Subtype.val,
        (mem_strictSub_edges_iff T_H A).mp e'.2⟩)
      exact hw ▸ w.2⟩
  have hrootS : ∀ e' : S.edges, rootS e' ∈ e'.1 := fun e' ↦ by
    obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp (hroot ⟨e'.1.image Subtype.val,
      (mem_strictSub_edges_iff T_H A).mp e'.2⟩)
    exact (show rootS e' = w from Subtype.ext hweq.symm) ▸ hw
  let pairS := Σ e' : S.edges, {w : {v : V // v ∈ A} // w ∈ e'.1.erase (rootS e')}
  let cS : pairS → ℝ := fun ⟨e', w⟩ ↦
    c ⟨⟨e'.1.image Subtype.val, (mem_strictSub_edges_iff T_H A).mp e'.2⟩,
      ⟨w.1.1, Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp w.2).1 (Subtype.ext h),
          Finset.mem_image_of_mem _ (Finset.mem_erase.mp w.2).2⟩⟩⟩
  have hcS_zero : ∑ q : pairS, cS q •
      (LinearMap.proj (R := ℝ) (φ := fun _ : {v : V // v ∈ A} ↦ ℝ) (rootS q.1) -
        LinearMap.proj (R := ℝ) (φ := fun _ : {v : V // v ∈ A} ↦ ℝ) q.2.1) = 0 := by
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.zero_apply]
    let extY : V → ℝ := fun v ↦ if hv : v ∈ A then y ⟨v, hv⟩ else 0
    have heval := congrArg (fun φ : (V → ℝ) →ₗ[ℝ] ℝ ↦ φ extY) hc
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.zero_apply] at heval
    rw [Fintype.sum_sigma,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : T_H.edges ↦ e.1 ⊆ A)] at heval
    have hzero : ∑ e ∈ Finset.univ.filter (fun e : T_H.edges ↦ ¬ e.1 ⊆ A),
        ∑ w : {w : V // w ∈ e.1.erase (root e)}, c ⟨e, w⟩ * (extY (root e) - extY w.1) = 0 :=
      Finset.sum_eq_zero fun e he ↦ Finset.sum_eq_zero fun w _ ↦ by
        have hnot : ¬ e.1 ⊆ A := (Finset.mem_filter.mp he).2
        have hr_not : root e ∉ A := fun hm ↦ hnot ((hC_sub e).mp (Finset.mem_filter.mp hm).2)
        have hw_not : w.1 ∉ A := fun hm ↦ hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Hypergraph.mem_componentOf_iff.mpr ((Hypergraph.mem_componentOf_iff.mp
            (Finset.mem_filter.mp hm).2).trans (Hypergraph.VertReachable.of_mem_edgeSet
              ((T_H.coe_mem_toHypergraph_edgeSet_iff e.1).mpr e.2)
              (Finset.mem_erase.mp w.2).2 (hroot e)))⟩)
        simp [extY, hr_not, hw_not]
    rw [hzero, add_zero] at heval; rw [Fintype.sum_sigma, ← heval]
    refine Finset.sum_bij
      (fun e' _ ↦ ⟨e'.1.image Subtype.val, (mem_strictSub_edges_iff T_H A).mp e'.2⟩)
      (fun e' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz ↦ by
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hz; exact u.2⟩)
      (fun e₁ _ e₂ _ heq ↦ Subtype.ext (by
        have h1 : e₁.1.image Subtype.val = e₂.1.image Subtype.val := congrArg Subtype.val heq
        ext x; have hx := Finset.ext_iff.mp h1 x.1; simpa using hx))
      (fun e he ↦ by
        have hsub : e.1 ⊆ A := (Finset.mem_filter.mp he).2
        exact ⟨⟨e.1.subtype (· ∈ A),
          (mem_strictSub_edges_iff T_H A).mpr (by rw [image_val_subtype_eq hsub]; exact e.2)⟩,
          Finset.mem_univ _, Subtype.ext (image_val_subtype_eq hsub)⟩)
      (fun e' _ ↦ Finset.sum_bij
        (fun w' _ ↦ ⟨w'.1.1, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp w'.2).1 (Subtype.ext h),
            Finset.mem_image_of_mem _ (Finset.mem_erase.mp w'.2).2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ hw ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) hw)))
        (fun w _ ↦ by
          obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp (Finset.mem_erase.mp w.2).2
          exact ⟨⟨u, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp w.2).1
            (by rw [← huw]; exact congrArg Subtype.val h), hu⟩⟩,
            Finset.mem_univ _, Subtype.ext huw⟩)
        (fun w' _ ↦ by
          have hrA : root ⟨e'.1.image Subtype.val,
              (mem_strictSub_edges_iff T_H A).mp e'.2⟩ ∈ A := (rootS e').2
          simp only [cS, extY, hrA, w'.1.2, ↓reduceDIte]; rfl))
  have hcS_all := (Fintype.linearIndependent_iff.mp
    (S.supertree_starDiff_linearIndependent ⟨hS_conn, hS_ne, hS_acyc⟩ rootS hrootS)) cS hcS_zero
  have he₀_sub : e₀.1 ⊆ A := (hC_sub e₀).mp
    (T_H.toHypergraph.mem_componentOf_self (by simp [toHypergraph_vertexSet]))
  have him₀ := image_val_subtype_eq he₀_sub
  let e₀' : S.edges := ⟨e₀.1.subtype (· ∈ A),
    (mem_strictSub_edges_iff T_H A).mpr (by rw [him₀]; exact e₀.2)⟩
  have hw₀' : (⟨w₀.1, he₀_sub (Finset.mem_erase.mp w₀.2).2⟩ : {v : V // v ∈ A}) ∈
      e₀'.1.erase (rootS e₀') := Finset.mem_erase.mpr ⟨fun h ↦ by
    have hr_eq : (rootS e₀').1 = root e₀ := by dsimp [rootS]; congr 1; exact Subtype.ext him₀
    exact (Finset.mem_erase.mp w₀.2).1 ((congrArg Subtype.val h).trans hr_eq),
    Finset.mem_subtype.mpr (Finset.mem_erase.mp w₀.2).2⟩
  have h0 := hcS_all ⟨e₀', ⟨⟨w₀.1, he₀_sub (Finset.mem_erase.mp w₀.2).2⟩, hw₀'⟩⟩
  have hc_congr : ∀ {e₁ e₂ : T_H.edges}, e₁ = e₂ →
      ∀ {w₁ : {w : V // w ∈ e₁.1.erase (root e₁)}}
        {w₂ : {w : V // w ∈ e₂.1.erase (root e₂)}}, w₁.1 = w₂.1 → c ⟨e₁, w₁⟩ = c ⟨e₂, w₂⟩ := by
    rintro e₁ _ rfl w₁ w₂ hw; rw [Subtype.ext hw]
  exact (hc_congr (e₁ := ⟨e₀'.1.image Subtype.val, (mem_strictSub_edges_iff T_H A).mp e₀'.2⟩)
    (e₂ := e₀) (Subtype.ext him₀) rfl).symm.trans h0

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetric matrix representing `B(x) = ∑_{i, j} a_{ij} (x_i - x_j)^2` (`M_{ij} = -2 a_{ij}`
for `i ≠ j` and `M_{ii} = ∑_{k ≠ i} 2 a_{ik}`). -/
def symmPairMatrix (a : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k : V, if k = i then 0 else 2 * a i k else -(2 * a i j)

lemma symmPairMatrix_def (a : V → V → ℝ) (i j : V) :
    symmPairMatrix a i j =
      if i = j then ∑ k : V, if k = i then 0 else 2 * a i k else -(2 * a i j) := by rfl

@[simp]
theorem symmPairMatrix_apply_self (a : V → V → ℝ) (i : V) :
    symmPairMatrix a i i = ∑ k : V, if k = i then 0 else 2 * a i k := by
  simp [symmPairMatrix_def]

theorem symmPairMatrix_apply_of_ne (a : V → V → ℝ) {i j : V} (hij : i ≠ j) :
    symmPairMatrix a i j = -(2 * a i j) := by
  simp [symmPairMatrix_def, hij]

theorem isHermitian_symmPairMatrix (a : V → V → ℝ) (ha : ∀ i j, a i j = a j i) :
    (symmPairMatrix a).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j; simp only [Matrix.transpose_apply, symmPairMatrix_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, ha j i]

theorem dotProduct_symmPairMatrix_mulVec (a : V → V → ℝ) (ha : ∀ i j, a i j = a j i)
    (x : V → ℝ) :
    x ⬝ᵥ (symmPairMatrix a *ᵥ x) = ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2 := by
  have hswap : ∑ i : V, ∑ j : V, a i j * (x j) ^ 2 = ∑ i : V, ∑ j : V, a i j * (x i) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ha j i]
  have hquad : ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2 =
      (∑ i : V, ∑ j : V, 2 * a i j * (x i) ^ 2) - ∑ i : V, ∑ j : V, 2 * a i j * x i * x j := by
    have hexp : ∑ i : V, ∑ j : V, a i j * (x i - x j) ^ 2 =
        ∑ i : V, ∑ j : V, (a i j * (x i) ^ 2 + a i j * (x j) ^ 2 - 2 * a i j * x i * x j) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap]
    have h2 : ∑ i : V, ∑ j : V, 2 * a i j * (x i) ^ 2 =
        (∑ i : V, ∑ j : V, a i j * (x i) ^ 2) + ∑ i : V, ∑ j : V, a i j * (x i) ^ 2 := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hquad]; simp only [dotProduct, Matrix.mulVec, symmPairMatrix_def]
  have hrow : ∀ i : V,
      x i * ∑ j : V,
        (if i = j then ∑ k : V, if k = i then 0 else 2 * a i k else -(2 * a i j)) * x j =
      (∑ j : V, 2 * a i j * (x i) ^ 2) - ∑ j : V, 2 * a i j * x i * x j := fun i ↦ by
    have hsplit : ∑ j : V,
        (if i = j then ∑ k : V, if k = i then 0 else 2 * a i k else -(2 * a i j)) * x j =
        (∑ k : V, if k = i then 0 else 2 * a i k) * x i +
        ∑ j : V, if j = i then 0 else -(2 * a i j) * x j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j : V ↦ if j = i then 0 else -(2 * a i j) * x j)
          (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj; simp [hji, hji.symm]
    rw [hsplit, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp; ring
    · simp only [hji, ↓reduceIte]; ring
  simp_rw [hrow, Finset.sum_sub_distrib]

/-- Support `2`-uniform hypergraph `H` associated with symmetric coefficients `a` (`edges` are
`{i, j}` with `i ≠ j` and `a i j ≠ 0`). -/
noncomputable def suppSignedHypergraph (a : V → V → ℝ) : SignedHypergraph V := by
  classical exact pairGraph (fun i j ↦ a i j ≠ 0)

/-- Positive-support `2`-uniform hypergraph `H'` associated with symmetric coefficients `a` (`edges`
are `{i, j}` with `i ≠ j` and `0 < a i j`). -/
noncomputable def posSignedHypergraph (a : V → V → ℝ) : SignedHypergraph V := by
  classical exact pairGraph (fun i j ↦ 0 < a i j)

lemma mem_suppSignedHypergraph_edges_iff (a : V → V → ℝ) (ha : ∀ i j, a i j = a j i)
    {i j : V} (hij : i ≠ j) :
    ({i, j} : Finset V) ∈ (suppSignedHypergraph a).edges ↔ a i j ≠ 0 := by
  rw [suppSignedHypergraph]; exact mem_pairGraph_edges_iff (fun x y ↦ by rw [ha x y]) hij

lemma mem_posSignedHypergraph_edges_iff (a : V → V → ℝ) (ha : ∀ i j, a i j = a j i)
    {i j : V} (hij : i ≠ j) :
    ({i, j} : Finset V) ∈ (posSignedHypergraph a).edges ↔ 0 < a i j := by
  rw [posSignedHypergraph]; exact mem_pairGraph_edges_iff (fun x y ↦ by rw [ha x y]) hij

lemma suppSignedHypergraph_twoUniform (a : V → V → ℝ) :
    ∀ e ∈ (suppSignedHypergraph a).edges, e.card = 2 := by
  rw [suppSignedHypergraph]; exact pairGraph_twoUniform _

lemma posSignedHypergraph_edges_subset (a : V → V → ℝ) :
    (posSignedHypergraph a).edges ⊆ (suppSignedHypergraph a).edges := by
  rw [posSignedHypergraph, suppSignedHypergraph]; exact pairGraph_mono fun _ _ h ↦ h.ne'

private lemma toEuclideanLin_eigenvector_sum {M : Matrix V V ℝ} (hM : M.IsHermitian) (x : V → ℝ) :
    M.toEuclideanLin (WithLp.toLp 2 x) =
      ∑ k : V, (hM.eigenvalues k * ⟪hM.eigenvectorBasis k, WithLp.toLp 2 x⟫_ℝ) •
        hM.eigenvectorBasis k := by
  let b := hM.eigenvectorBasis; let xLp : EuclideanSpace ℝ V := WithLp.toLp 2 x
  change M.toEuclideanLin xLp = _
  conv_lhs => rw [← b.sum_repr' xLp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, show M.toEuclideanLin (b k) = hM.eigenvalues k • b k from
    WithLp.ofLp_injective 2 (hM.mulVec_eigenvectorBasis k), smul_smul, mul_comm]

private lemma spectral_quad_form {M : Matrix V V ℝ} (hM : M.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (M *ᵥ x) =
      ∑ k : V, hM.eigenvalues k * ((hM.eigenvectorBasis k).ofLp ⬝ᵥ x) ^ 2 := by
  let b := hM.eigenvectorBasis; let xLp : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hinner_eval : x ⬝ᵥ (M *ᵥ x) = ⟪xLp, M.toEuclideanLin xLp⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hinner_eval, toEuclideanLin_eigenvector_sum hM x]
  conv_lhs => rw [← b.sum_repr' xLp]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
      rw [orthonormal_iff_ite.mp b.orthonormal j k,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  have hdot : ⟪b k, xLp⟫_ℝ = (b k).ofLp ⬝ᵥ x := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, xLp, dotProduct_comm]
  rw [orthonormal_iff_ite.mp b.orthonormal k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    mul_one, hdot]
  ring

private lemma ker_mulVec_iff_eigen_dot {M : Matrix V V ℝ} (hM : M.IsHermitian) (x : V → ℝ) :
    M *ᵥ x = 0 ↔ ∀ k : V, hM.eigenvalues k ≠ 0 → (hM.eigenvectorBasis k).ofLp ⬝ᵥ x = 0 := by
  let b := hM.eigenvectorBasis; let xLp : EuclideanSpace ℝ V := WithLp.toLp 2 x
  have hdot : ∀ k : V, ⟪b k, xLp⟫_ℝ = (b k).ofLp ⬝ᵥ x := fun k ↦ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, xLp, dotProduct_comm]
  constructor
  · intro h0 k hk
    have hbk : ⟪b k, M.toEuclideanLin xLp⟫_ℝ = 0 := by
      rw [show M.toEuclideanLin xLp = 0 from WithLp.ofLp_injective 2 h0, inner_zero_right]
    rw [toEuclideanLin_eigenvector_sum hM x, inner_sum] at hbk
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
        rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k j,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hjk), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ k) h), inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      mul_one, mul_eq_zero] at hbk
    exact hdot k ▸ hbk.resolve_left hk
  · intro h0
    have hM0 : M.toEuclideanLin xLp = 0 := by
      rw [toEuclideanLin_eigenvector_sum hM x]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : hM.eigenvalues k = 0
      · simp [hk]
      · have hd := h0 k hk; rw [← hdot k] at hd; dsimp only [b, xLp] at hd
        rw [hd, mul_zero, zero_smul]
    exact congrArg WithLp.ofLp hM0

private lemma ker_eigen_edgeConst_finrank_le {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (P : V → Prop) [DecidablePred P] (E₀ : Finset (Finset V)) (hE₀ : ∀ e ∈ E₀, e.card = 2) :
    let K : Submodule ℝ (V → ℝ) :=
      { carrier := {x | (∀ k, P k → (hM.eigenvectorBasis k).ofLp ⬝ᵥ x = 0) ∧
          (∀ e ∈ E₀, ∀ i ∈ e, ∀ j ∈ e, x i = x j)}
        add_mem' := fun hx hy ↦ ⟨fun k hk ↦ by rw [dotProduct_add, hx.1 k hk, hy.1 k hk, add_zero],
          fun e he i hi j hj ↦ by simp [hx.2 e he i hi j hj, hy.2 e he i hi j hj]⟩
        zero_mem' := ⟨fun _ _ ↦ dotProduct_zero _, fun _ _ _ _ _ _ ↦ rfl⟩
        smul_mem' := fun c _ hx ↦ ⟨fun k hk ↦ by rw [dotProduct_smul, hx.1 k hk, smul_zero],
          fun e he i hi j hj ↦ by simp [hx.2 e he i hi j hj]⟩ }
    Fintype.card V ≤ #{k : V | P k} + E₀.card + Module.finrank ℝ K := by
  classical
  intro K
  let pairOf : E₀ → V × V := fun e ↦
    let hex := Finset.card_eq_two.mp (hE₀ e.1 e.2); (hex.choose, hex.choose_spec.choose)
  have hpair_eq : ∀ e : E₀, e.1 = {(pairOf e).1, (pairOf e).2} := fun e ↦
    (Finset.card_eq_two.mp (hE₀ e.1 e.2)).choose_spec.choose_spec.2
  let Φ : (V → ℝ) →ₗ[ℝ] ({k : V // P k} → ℝ) × (E₀ → ℝ) :=
    { toFun := fun x ↦
        (fun k ↦ (hM.eigenvectorBasis k.1).ofLp ⬝ᵥ x, fun e ↦ x (pairOf e).1 - x (pairOf e).2)
      map_add' := fun x y ↦ by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add]; ring
      map_smul' := fun c x ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, dotProduct_smul]; ring }
  have hle : LinearMap.ker Φ ≤ K := fun x hx ↦ by
    have h1 := congrFun (congrArg Prod.fst (LinearMap.mem_ker.mp hx))
    have h2 := congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp hx))
    refine ⟨fun k hk ↦ h1 ⟨k, hk⟩, fun e he i hi j hj ↦ ?_⟩
    have hsub := sub_eq_zero.mp (h2 ⟨e, he⟩)
    have hpe := hpair_eq ⟨e, he⟩; dsimp only at hpe; rw [hpe] at hi hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [hsub]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 := Submodule.finrank_le (LinearMap.range Φ)
  have h3 := Submodule.finrank_mono hle
  rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at h2
  have hPc : Fintype.card {k : V // P k} = #{k : V | P k} := by
    convert Fintype.card_subtype P
  rw [hPc] at h2; rw [Module.finrank_pi] at h1; omega

/-- **Lemma 5.10 (`2`-uniform quadratic inertia bounds)**: for a symmetric quadratic form
`B(x) = ∑_{i, j} a_{ij} (x_i - x_j)^2` represented by `M = symmPairMatrix a` with positive index
of inertia `p = posInertia hM`, if `H` and `H'` are `2`-uniform signed hypergraphs capturing
`a_{ij} ≠ 0` and `0 < a_{ij}` respectively, and `T` is any spanning subhypergraph of `H'` (in
particular, any spanning hyperforest of `H'`), then
`p ≤ ∑_{e ∈ T} (|e| - 1) ≤ ∑_{e ∈ H'} (|e| - 1) ≤ p + l(H)`. -/
theorem twoUniform_quadratic_inertia_bounds (a : V → V → ℝ) (ha_symm : ∀ i j, a i j = a j i)
    (H H' T : SignedHypergraph V)
    (hH2 : ∀ e ∈ H.edges, e.card = 2)
    (hH_edges : ∀ {i j : V}, i ≠ j → (({i, j} : Finset V) ∈ H.edges ↔ a i j ≠ 0))
    (hH'_sub : H'.edges ⊆ H.edges)
    (hH'_edges : ∀ {i j : V}, i ≠ j → (({i, j} : Finset V) ∈ H'.edges ↔ 0 < a i j))
    (hT_sub : T.edges ⊆ H'.edges)
    (hT_cc : T.componentCount = H'.componentCount) :
    let hM := isHermitian_symmPairMatrix a ha_symm
    (posInertia hM : ℤ) ≤ ∑ e ∈ T.edges, ((e.card : ℤ) - 1) ∧
    ∑ e ∈ T.edges, ((e.card : ℤ) - 1) ≤ ∑ e ∈ H'.edges, ((e.card : ℤ) - 1) ∧
    ∑ e ∈ H'.edges, ((e.card : ℤ) - 1) ≤ (posInertia hM : ℤ) + H.cyclomaticNum := by
  classical
  intro hM
  let M := symmPairMatrix a
  let b := hM.eigenvectorBasis
  have hmid : ∑ e ∈ T.edges, ((e.card : ℤ) - 1) ≤ ∑ e ∈ H'.edges, ((e.card : ℤ) - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun e he _ ↦ by rw [hH2 e (hH'_sub he)]; norm_num
  have sum_two_edges : ∀ {E : Finset (Finset V)}, (∀ e ∈ E, e.card = 2) →
      ∑ e ∈ E, ((e.card : ℤ) - 1) = (E.card : ℤ) := fun {E} hE ↦ by
    have hc : ∀ e ∈ E, ((e.card : ℤ) - 1) = 1 := fun e he ↦ by rw [hE e he]; norm_num
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hT_sum := sum_two_edges fun e he ↦ hH2 e (hH'_sub (hT_sub he))
  have hH'_sum := sum_two_edges fun e he ↦ hH2 e (hH'_sub he)
  have hH_sum := sum_two_edges hH2
  have hlow : (posInertia hM : ℤ) ≤ ∑ e ∈ T.edges, ((e.card : ℤ) - 1) := by
    rw [hT_sum]; by_contra hlt; push Not at hlt
    let K₀ : Submodule ℝ (V → ℝ) :=
      { carrier := {x | (∀ k, hM.eigenvalues k < 0 → (b k).ofLp ⬝ᵥ x = 0) ∧
          (∀ e ∈ T.edges, ∀ i ∈ e, ∀ j ∈ e, x i = x j)}
        add_mem' := fun hx hy ↦ ⟨fun k hk ↦ by rw [dotProduct_add, hx.1 k hk, hy.1 k hk, add_zero],
          fun e he i hi j hj ↦ by simp [hx.2 e he i hi j hj, hy.2 e he i hi j hj]⟩
        zero_mem' := ⟨fun _ _ ↦ dotProduct_zero _, fun _ _ _ _ _ _ ↦ rfl⟩
        smul_mem' := fun c _ hx ↦ ⟨fun k hk ↦ by rw [dotProduct_smul, hx.1 k hk, smul_zero],
          fun e he i hi j hj ↦ by simp [hx.2 e he i hi j hj]⟩ }
    have hdimK : Fintype.card V ≤
        #{k : V | hM.eigenvalues k < 0} + T.edges.card + Module.finrank ℝ K₀ :=
      ker_eigen_edgeConst_finrank_le hM (fun k ↦ hM.eigenvalues k < 0) T.edges
        fun e he ↦ hH2 e (hH'_sub (hT_sub he))
    have hneg_card : #{k : V | hM.eigenvalues k < 0} = negInertia hM := by rw [negInertia_def]
    have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hrk : Module.finrank ℝ (LinearMap.range M.mulVecLin) = M.rank := rfl
    rw [hrk, ← posInertia_add_negInertia_eq_rank hM, Module.finrank_pi] at h1
    have hnot_le : ¬ K₀ ≤ LinearMap.ker M.mulVecLin := fun hle ↦ by
      have hfin := Submodule.finrank_mono hle; omega
    obtain ⟨x₀, ⟨hx₀_neg, hx₀_T⟩, hx₀W⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hx₀_pos_quad : 0 < x₀ ⬝ᵥ (M *ᵥ x₀) := by
      rw [spectral_quad_form hM x₀]
      have hne_pos : ∃ k : V, 0 < hM.eigenvalues k ∧ (b k).ofLp ⬝ᵥ x₀ ≠ 0 := by
        by_contra hno; push Not at hno; apply hx₀W
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ker_mulVec_iff_eigen_dot hM]
        intro k hk
        rcases lt_trichotomy (hM.eigenvalues k) 0 with hlt | heq | hgt
        · exact hx₀_neg k hlt
        · exact absurd heq hk
        · exact hno k hgt
      obtain ⟨k₀, hk₀_pos, hk₀_ne⟩ := hne_pos
      refine Finset.sum_pos' (fun k _ ↦ ?_)
        ⟨k₀, Finset.mem_univ _, mul_pos hk₀_pos (sq_pos_of_ne_zero hk₀_ne)⟩
      rcases lt_trichotomy (hM.eigenvalues k) 0 with hlt | heq | hgt
      · rw [hx₀_neg k hlt]; simp
      · simp [heq]
      · exact mul_nonneg hgt.le (sq_nonneg _)
    have hx₀_nonpos_quad : x₀ ⬝ᵥ (M *ᵥ x₀) ≤ 0 := by
      rw [dotProduct_symmPairMatrix_mulVec a ha_symm x₀]
      refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hpos : 0 < a i j
        · have hr_T := (vertReachable_iff_of_edges_subset_of_componentCount_eq hT_sub hT_cc i j).mpr
            (Hypergraph.VertReachable.of_mem_edgeSet
              ((H'.coe_mem_toHypergraph_edgeSet_iff {i, j}).mpr ((hH'_edges hij).mpr hpos))
              (by simp) (by simp))
          have hx_eq : x₀ i = x₀ j := by
            suffices key : ∀ {u v : V}, Relation.ReflTransGen T.toHypergraph.Adj u v →
                x₀ u = x₀ v from key hr_T.2.2
            intro u v hr; induction hr with
            | refl => rfl
            | @tail b c _ hadj ih =>
              obtain ⟨e, he, hb, hc⟩ := T.toHypergraph_adj_iff.mp hadj
              exact ih.trans (hx₀_T e he b hb c hc)
          simp [hx_eq]
        · push Not at hpos; exact mul_nonpos_of_nonpos_of_nonneg hpos (sq_nonneg _)
    linarith
  have hupp : ∑ e ∈ H'.edges, ((e.card : ℤ) - 1) ≤ (posInertia hM : ℤ) + H.cyclomaticNum := by
    rw [hH'_sum]; by_contra hlt; push Not at hlt
    obtain ⟨T_H, hTH_sub, -, hTH_cc, hTH_acyc, hTH_cyc, -⟩ :=
      exists_spanningHyperforest_of_twoUniform H hH2
    let E_diff := H.edges \ H'.edges
    have hdiff_card : E_diff.card = H.edges.card - H'.edges.card :=
      Finset.card_sdiff_of_subset hH'_sub
    have hH_cc_le : H.componentCount ≤ Fintype.card V := by
      rw [componentCount_def, Hypergraph.componentCount_def, Hypergraph.components_def,
        toHypergraph_vertexSet]
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_image_le (f := H.toHypergraph.componentOf) (Set.finite_univ (α := V))
    have hcard_lt : posInertia hM + E_diff.card + H.componentCount < Fintype.card V := by
      have hH'_le : H'.edges.card ≤ H.edges.card := Finset.card_le_card hH'_sub
      rw [cyclomaticNum_def, hH_sum] at hlt; omega
    let K₁ : Submodule ℝ (V → ℝ) :=
      { carrier := {x | (∀ k, 0 < hM.eigenvalues k → (b k).ofLp ⬝ᵥ x = 0) ∧
          (∀ e ∈ E_diff, ∀ i ∈ e, ∀ j ∈ e, x i = x j)}
        add_mem' := fun hx hy ↦ ⟨fun k hk ↦ by rw [dotProduct_add, hx.1 k hk, hy.1 k hk, add_zero],
          fun e he i hi j hj ↦ by simp [hx.2 e he i hi j hj, hy.2 e he i hi j hj]⟩
        zero_mem' := ⟨fun _ _ ↦ dotProduct_zero _, fun _ _ _ _ _ _ ↦ rfl⟩
        smul_mem' := fun c _ hx ↦ ⟨fun k hk ↦ by rw [dotProduct_smul, hx.1 k hk, smul_zero],
          fun e he i hi j hj ↦ by simp [hx.2 e he i hi j hj]⟩ }
    have hdimK₁ : Fintype.card V ≤
        #{k : V | 0 < hM.eigenvalues k} + E_diff.card + Module.finrank ℝ K₁ :=
      ker_eigen_edgeConst_finrank_le hM (fun k ↦ 0 < hM.eigenvalues k) E_diff
        fun e he ↦ hH2 e (Finset.sdiff_subset he)
    have hpos_card : #{k : V | 0 < hM.eigenvalues k} = posInertia hM := by rw [posInertia_def]
    let rootH : T_H.edges → V := fun e ↦
      (Finset.card_pos.mp (by rw [hH2 e.1 (hTH_sub e.2)]; decide)).choose
    have hrootH : ∀ e : T_H.edges, rootH e ∈ e.1 := fun e ↦
      (Finset.card_pos.mp (by rw [hH2 e.1 (hTH_sub e.2)]; decide)).choose_spec
    have hli := hyperforest_starDiff_linearIndependent T_H
      (fun e he ↦ ⟨rootH ⟨e, he⟩, hrootH ⟨e, he⟩⟩) hTH_acyc rootH hrootH
    let StarIdx := Σ e : T_H.edges, {w : V // w ∈ e.1.erase (rootH e)}
    let φ_Lp : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ StarIdx :=
      { toFun := fun x ↦ WithLp.toLp 2 (fun p ↦ x (rootH p.1) - x p.2.1)
        map_add' := fun x y ↦ WithLp.ofLp_injective 2 (by ext p; simp; ring)
        map_smul' := fun c x ↦ WithLp.ofLp_injective 2 (by ext p; simp; ring) }
    have hrange_top : LinearMap.range φ_Lp = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro cLp hcLp
      have hc_lin : ∑ p : StarIdx, cLp.ofLp p •
          (LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (rootH p.1) -
            LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) p.2.1) = 0 := by
        refine LinearMap.ext fun x ↦ ?_
        have hmem := (Submodule.mem_orthogonal (K := LinearMap.range φ_Lp) cLp).mp hcLp
          (φ_Lp x) ⟨x, rfl⟩
        have hdot : ⟪φ_Lp x, cLp⟫_ℝ = ∑ p : StarIdx, cLp.ofLp p * (x (rootH p.1) - x p.2.1) := by
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
          rfl
        simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.zero_apply]
        rw [← hdot]; exact hmem
      exact WithLp.ofLp_injective 2 (funext (Fintype.linearIndependent_iff.mp hli cLp.ofLp hc_lin))
    have hstar_card : Fintype.card StarIdx = T_H.edges.card := by
      rw [Fintype.card_sigma]
      have hcard_e : ∀ e : T_H.edges,
          Fintype.card {w : V // w ∈ e.1.erase (rootH e)} = 1 := fun e ↦ by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (hrootH e), hH2 e.1 (hTH_sub e.2)]
      simp_rw [hcard_e, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
    have hTH_edges_card : T_H.edges.card = Fintype.card V - H.componentCount := by
      have hsum_T := sum_two_edges fun e he ↦ hH2 e (hTH_sub he)
      rw [cyclomaticNum_def, hsum_T, hTH_cc] at hTH_cyc; omega
    have hker_φ_dim : Module.finrank ℝ (LinearMap.ker φ_Lp) = H.componentCount := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ_Lp
      rw [hrange_top, finrank_top, finrank_euclideanSpace, hstar_card, hTH_edges_card,
        Module.finrank_pi] at h1; omega
    let W₁ : Submodule ℝ (V → ℝ) :=
      { carrier := {x : V → ℝ | ∀ e ∈ H.edges, ∀ i ∈ e, ∀ j ∈ e, x i = x j}
        add_mem' := fun hx hy e he i hi j hj ↦ by simp [hx e he i hi j hj, hy e he i hi j hj]
        zero_mem' := fun _ _ _ _ _ _ ↦ rfl
        smul_mem' := fun _ _ hx e he i hi j hj ↦ by simp [hx e he i hi j hj] }
    have hW₁_le : W₁ ≤ LinearMap.ker φ_Lp := fun x hx ↦ LinearMap.mem_ker.mpr
      (WithLp.ofLp_injective 2 (by
        ext p; simp [φ_Lp, hx p.1.1 (hTH_sub p.1.2) (rootH p.1) (hrootH p.1) p.2.1
          (Finset.mem_erase.mp p.2.2).2]))
    have hdimW₁ := (Submodule.finrank_mono hW₁_le).trans_eq hker_φ_dim
    have hnot_le : ¬ K₁ ≤ W₁ := fun hle ↦ by have hfin := Submodule.finrank_mono hle; omega
    obtain ⟨x₀, ⟨hx₀_pos, hx₀_diff⟩, hx₀W⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hx₀_nonpos_spec : x₀ ⬝ᵥ (M *ᵥ x₀) ≤ 0 := by
      rw [spectral_quad_form hM x₀]
      refine Finset.sum_nonpos fun k _ ↦ ?_
      by_cases hk : 0 < hM.eigenvalues k
      · rw [hx₀_pos k hk]; simp
      · push Not at hk; exact mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
    have hx₀_pos_quad : 0 < x₀ ⬝ᵥ (M *ᵥ x₀) := by
      rw [dotProduct_symmPairMatrix_mulVec a ha_symm x₀]
      have hnonneg : ∀ i ∈ (Finset.univ : Finset V), ∀ j ∈ (Finset.univ : Finset V),
          0 ≤ a i j * (x₀ i - x₀ j) ^ 2 := fun i _ j _ ↦ by
        by_cases hij : i = j
        · subst hij; simp
        · by_cases hpos : 0 < a i j
          · exact mul_nonneg hpos.le (sq_nonneg _)
          · by_cases ha0 : a i j = 0
            · simp [ha0]
            · have he_diff : ({i, j} : Finset V) ∈ E_diff := Finset.mem_sdiff.mpr
                ⟨(hH_edges hij).mpr ha0, fun h ↦ hpos ((hH'_edges hij).mp h)⟩
              simp [hx₀_diff {i, j} he_diff i (by simp) j (by simp)]
      have hex_neg : ∃ e₀ ∈ H.edges, ∃ i₀ ∈ e₀, ∃ j₀ ∈ e₀, x₀ i₀ ≠ x₀ j₀ := by
        by_contra hno; apply hx₀W; intro e he i hi j hj
        by_contra hne; exact hno ⟨e, he, i, hi, j, hj, hne⟩
      obtain ⟨e₀, he₀, i₀, hi₀, j₀, hj₀, hne₀⟩ := hex_neg
      have hij₀ : i₀ ≠ j₀ := fun h ↦ hne₀ (h ▸ rfl)
      have he₀_eq : e₀ = {i₀, j₀} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hi₀, Finset.singleton_subset_iff.mpr hj₀⟩)
        (by rw [hH2 e₀ he₀, Finset.card_pair hij₀])).symm
      have ha_pos : 0 < a i₀ j₀ := by
        by_contra hle
        exact hne₀ (hx₀_diff {i₀, j₀} (Finset.mem_sdiff.mpr ⟨he₀_eq ▸ he₀,
          fun h ↦ hle ((hH'_edges hij₀).mp h)⟩) i₀ (by simp) j₀ (by simp))
      exact Finset.sum_pos' (fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hnonneg i hi j hj)
        ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j hj ↦ hnonneg i₀ (Finset.mem_univ _) j hj)
          ⟨j₀, Finset.mem_univ _, mul_pos ha_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne₀))⟩⟩
    linarith
  exact ⟨hlow, hmid, hupp⟩

/-- Specialization of `twoUniform_quadratic_inertia_bounds` (Lemma 5.10) to
`suppSignedHypergraph a` and `posSignedHypergraph a`. -/
theorem quadratic_inertia_bounds_of_symmPairMatrix (a : V → V → ℝ) (ha_symm : ∀ i j, a i j = a j i)
    (T : SignedHypergraph V)
    (hT_sub : T.edges ⊆ (posSignedHypergraph a).edges)
    (hT_cc : T.componentCount = (posSignedHypergraph a).componentCount) :
    let hM := isHermitian_symmPairMatrix a ha_symm
    (posInertia hM : ℤ) ≤ ∑ e ∈ T.edges, ((e.card : ℤ) - 1) ∧
    ∑ e ∈ T.edges, ((e.card : ℤ) - 1) ≤
      ∑ e ∈ (posSignedHypergraph a).edges, ((e.card : ℤ) - 1) ∧
    ∑ e ∈ (posSignedHypergraph a).edges, ((e.card : ℤ) - 1) ≤
      (posInertia hM : ℤ) + (suppSignedHypergraph a).cyclomaticNum :=
  twoUniform_quadratic_inertia_bounds a ha_symm (suppSignedHypergraph a)
    (posSignedHypergraph a) T (suppSignedHypergraph_twoUniform a)
    (fun hij ↦ mem_suppSignedHypergraph_edges_iff a ha_symm hij)
    (posSignedHypergraph_edges_subset a)
    (fun hij ↦ mem_posSignedHypergraph_edges_iff a ha_symm hij)
    hT_sub hT_cc

/-- **Lemma 5.10 rank-3 counterexample**: allowing a rank-`3` edge `singleThreeEdgePos` (`{0,1,2}`)
for `B(x) = (x 0 - x 1)^2` (`a_{01} = a_{10} = 1/2`, others `0`) yields `p_B = 1` and `l(H) = 0`,
yet `∑_{e ∈ H'} (|e| - 1) = 2 > 1 = p_B + l(H)`. -/
theorem quadratic_inertia_rank3_counterexample :
    let a : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 / 2 else 0
    have ha_symm : ∀ i j, a i j = a j i := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [a]
    let hM := isHermitian_symmPairMatrix a ha_symm
    (∀ x : Fin 3 → ℝ, x ⬝ᵥ (symmPairMatrix a *ᵥ x) = (x 0 - x 1) ^ 2) ∧
    (∀ i j : Fin 3, a i j ≠ 0 → ∃ e ∈ singleThreeEdgePos.edges, i ∈ e ∧ j ∈ e) ∧
    singleThreeEdgePos.cyclomaticNum = 0 ∧
    posInertia hM = 1 ∧
    (posInertia hM : ℤ) + singleThreeEdgePos.cyclomaticNum <
      ∑ e ∈ singleThreeEdgePos.edges, ((e.card : ℤ) - 1) := by
  intro a ha_symm hM
  have hB : ∀ x : Fin 3 → ℝ, x ⬝ᵥ (symmPairMatrix a *ᵥ x) = (x 0 - x 1) ^ 2 := fun x ↦ by
    rw [dotProduct_symmPairMatrix_mulVec a ha_symm x, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, a]; norm_num; ring
  have hcc : singleThreeEdgePos.componentCount = 1 := by
    rw [componentCount_def, ← Hypergraph.isConnected_iff_componentCount_eq_one,
      Hypergraph.isConnected_def]
    refine ⟨⟨0, by simp [toHypergraph_vertexSet]⟩, fun u _ v _ ↦ ?_⟩
    exact Hypergraph.VertReachable.of_mem_edgeSet
      ((singleThreeEdgePos.coe_mem_toHypergraph_edgeSet_iff Finset.univ).mpr (by simp))
      (Finset.mem_univ u) (Finset.mem_univ v)
  have hcyc : singleThreeEdgePos.cyclomaticNum = 0 := by
    rw [cyclomaticNum_def, singleThreeEdgePos_edges, Finset.sum_singleton, Fintype.card_fin, hcc]
    norm_num
  have hp : posInertia hM = 1 := by
    let Q : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 0, 1; 0, 1, 0]
    have hQ_det : IsUnit Q.det := by
      rw [Matrix.det_fin_three]; norm_num [Q]
    let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![0, 0, 1]
    have hD : D.IsHermitian := Matrix.isHermitian_diagonal _
    have hQMQ : Qᴴ * symmPairMatrix a * Q = D := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_three,
        symmPairMatrix_def, a, D, Matrix.diagonal_apply]
      fin_cases i <;> fin_cases j <;> simp [Q]
    rw [← posInertia_congr_left_transpose hQ_det hM,
      posInertia_congr_eq hQMQ (Matrix.isHermitian_conjTranspose_mul_mul Q hM) hD,
      posInertia_eq_card_eigenvaluesInc]
    have hd : Monotone (![0, 0, 1] : Fin 3 → ℝ) := Fin.monotone_iff_le_succ.mpr fun i ↦ by
      fin_cases i <;> norm_num
    have hinc := hD.eigenvaluesInc_diagonal hd
    have hfilt : Finset.univ.filter (fun i : Fin (Fintype.card (Fin 3)) ↦
        0 < hD.eigenvaluesInc i) = {⟨2, by decide⟩} := by
      ext i; fin_cases i
      · simp [hinc]
      · simp [hinc]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, iff_true,
          hinc]
        change (0 : ℝ) < (![0, 0, 1] : Fin 3 → ℝ) 2
        norm_num
    rw [hfilt, Finset.card_singleton]
  refine ⟨hB, fun _ _ _ ↦ ⟨Finset.univ, by simp, Finset.mem_univ _, Finset.mem_univ _⟩,
    hcyc, hp, ?_⟩
  rw [singleThreeEdgePos_edges, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, hcyc, hp]
  norm_num

end Lemma510

end SignedHypergraph

end Papers.arxiv_2207_02664
