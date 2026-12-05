module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domagoj Vrgoč, "Evaluating regular path
   queries under the all-shortest paths semantics", arXiv:2204.11137,
   https://arxiv.org/abs/2204.11137. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11137.Defs
public import Papers.arxiv_2204_11137.LabelledBFS
public import Papers.arxiv_2204_11137.RPQEval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Two-Way Regular Path Queries (2RPQ) Extension (§4.3 `main.tex:516`)

Formalizes the backward-edge extension to two-way regular path queries (2RPQs) mentioned at the end
of Section 4.3 (`main.tex:516`):

- `twoWayGraph`: constructs the two-way completion `G^± : GraphDB V (α ⊕ α)` adding backward
  edges `(Sum.inr a, u)` for every `(u, a, w) ∈ E`.
- `twoWayGraph_tr_inl`, `twoWayGraph_tr_inr`: exact forward and backward transition semantics.
- `twoWayGraph_edgeCount`: proves `|E^±| = 2 |E|`.
- `theorem_2rpq_all_shortest`: all-shortest-path 2RPQ evaluation in
  `≤ 10 |A| (|V| + |E|) + 1` preprocessing steps and output-linear delay `≤ 2 · π.outputSize + 2`.
-/

public section

namespace Papers.arxiv_2204_11137

/-- The two-way completion `G^±` of a graph database `G` over alphabet `α ⊕ α`, where
`Sum.inl a` traverses an `a`-edge forward and `Sum.inr a` traverses an `a`-edge backward
(`main.tex:516`). -/
noncomputable def twoWayGraph {V α : Type*} [Fintype V] [DecidableEq V] (G : GraphDB V α) :
    GraphDB V (α ⊕ α) where
  adj u :=
    ((G.adj u).map fun e ↦ (Sum.inl e.1, e.2)) ++
    (Finset.univ.toList.flatMap fun w ↦
      ((G.adj w).filter fun e ↦ e.2 == u).map fun e ↦ (Sum.inr e.1, w))
  nodup u := by
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine (G.nodup u).map ?_
      intro e₁ e₂ h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2
    · rw [List.nodup_flatMap]
      refine ⟨fun w _ ↦ ?_, ?_⟩
      · refine ((G.nodup w).filter _).map_on ?_
        intro e₁ he₁ e₂ he₂ h
        have hu₁ : e₁.2 = u := by simpa using (List.mem_filter.mp he₁).2
        have hu₂ : e₂.2 = u := by simpa using (List.mem_filter.mp he₂).2
        simp only [Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 (hu₁.trans hu₂.symm)
      · refine (Finset.nodup_toList (Finset.univ : Finset V)).imp fun hne x hx₁ hx₂ ↦ ?_
        rw [List.mem_map] at hx₁ hx₂
        obtain ⟨_, _, rfl⟩ := hx₁
        obtain ⟨_, _, hEq⟩ := hx₂
        exact hne (congrArg Prod.snd hEq).symm
    · intro x hx₁ y hx₂ hEq
      subst hEq
      rw [List.mem_map] at hx₁
      rw [List.mem_flatMap] at hx₂
      obtain ⟨_, _, rfl⟩ := hx₁
      obtain ⟨_, _, hx₂⟩ := hx₂
      rw [List.mem_map] at hx₂
      obtain ⟨_, _, hcontra⟩ := hx₂
      simp at hcontra

theorem twoWayGraph_tr_inl {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (u w : V) (a : α) :
    (twoWayGraph G).toLTS.Tr u (Sum.inl a) w ↔ G.toLTS.Tr u a w := by
  simp only [GraphDB.toLTS_tr, twoWayGraph, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter]
  constructor
  · rintro (⟨⟨a', w'⟩, hmem, hEq⟩ | ⟨_, _, ⟨_, _, hEq⟩⟩)
    · simp only [Prod.mk.injEq, Sum.inl.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact hmem
    · simp at hEq
  · intro h
    exact Or.inl ⟨(a, w), h, rfl⟩

theorem twoWayGraph_tr_inr {V α : Type*} [Fintype V] [DecidableEq V]
    (G : GraphDB V α) (u w : V) (a : α) :
    (twoWayGraph G).toLTS.Tr u (Sum.inr a) w ↔ G.toLTS.Tr w a u := by
  simp only [GraphDB.toLTS_tr, twoWayGraph, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, beq_iff_eq]
  constructor
  · rintro (⟨_, _, hEq⟩ | ⟨w', _, ⟨⟨a', u'⟩, ⟨hmem, rfl⟩, hEq⟩⟩)
    · simp at hEq
    · simp only [Prod.mk.injEq, Sum.inr.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact hmem
  · intro h
    exact Or.inr ⟨w, Finset.mem_toList.mpr (Finset.mem_univ w), (a, u), ⟨h, rfl⟩, rfl⟩

/-- `twoWayGraph G` has exactly twice as many directed labelled edges as `G`:
`|E^±| = 2 |E|`. -/
theorem twoWayGraph_edgeCount {V α : Type*} [Fintype V] [DecidableEq V] (G : GraphDB V α) :
    (twoWayGraph G).edgeCount = 2 * G.edgeCount := by
  rw [GraphDB.edgeCount_eq_sum, GraphDB.edgeCount_eq_sum]
  have hsum_adj : ∀ u : V, ((twoWayGraph G).adj u).length =
      (G.adj u).length + ∑ w : V, ((G.adj w).filter fun e ↦ e.2 == u).length := by
    intro u
    simp only [twoWayGraph, List.length_append, List.length_map, List.length_flatMap]
    congr 1
    simp
  calc
    ∑ u : V, ((twoWayGraph G).adj u).length
        = ∑ u : V, ((G.adj u).length + ∑ w : V, ((G.adj w).filter fun e ↦ e.2 == u).length) := by
          refine Finset.sum_congr rfl fun u _ ↦ hsum_adj u
    _ = (∑ u : V, (G.adj u).length) +
          ∑ u : V, ∑ w : V, ((G.adj w).filter fun e ↦ e.2 == u).length :=
          Finset.sum_add_distrib
    _ = (∑ u : V, (G.adj u).length) +
          ∑ w : V, ∑ u : V, ((G.adj w).filter fun e ↦ e.2 == u).length := by
          rw [Finset.sum_comm]
    _ = (∑ u : V, (G.adj u).length) + ∑ w : V, (G.adj w).length := by
          congr 1
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          induction G.adj w with
          | nil => simp
          | cons e es ih =>
            simp only [List.filter_cons, List.length_cons]
            have hstep : ∀ u : V,
                (if (e.2 == u) = true then e :: es.filter (fun x ↦ x.2 == u)
                  else es.filter (fun x ↦ x.2 == u)).length =
                (if u = e.2 then 1 else 0) + (es.filter fun x ↦ x.2 == u).length := by
              intro u
              by_cases hu : u = e.2
              · subst hu; simp; omega
              · have hne : (e.2 == u) = false := beq_false_of_ne (Ne.symm hu)
                simp [hu, hne]
            calc
              ∑ u : V, (if (e.2 == u) = true then e :: es.filter (fun x ↦ x.2 == u)
                  else es.filter (fun x ↦ x.2 == u)).length
                  = ∑ u : V, ((if u = e.2 then 1 else 0) +
                      (es.filter fun x ↦ x.2 == u).length) :=
                    Finset.sum_congr rfl fun u _ ↦ hstep u
              _ = (∑ u : V, if u = e.2 then 1 else 0) +
                    ∑ u : V, (es.filter fun x ↦ x.2 == u).length := Finset.sum_add_distrib
              _ = 1 + es.length := by simp [ih]
              _ = es.length + 1 := Nat.add_comm 1 _
    _ = 2 * ∑ u : V, (G.adj u).length := by omega

/-- **2RPQ Evaluation Corollary** (`main.tex:516`): all-shortest-path evaluation of a two-way RPQ
`q : RPQ V (α ⊕ α)` via an unambiguous automaton `A` runs on `twoWayGraph G` with preprocessing
`≤ 10 |A| (|V| + |E|) + 1`, output-linear delay `≤ 2 · π.outputSize + 2`, and total steps
`≤ 10 |A| (|V| + |E|) + 4 |O| + 2`. -/
theorem theorem_2rpq_all_shortest {V Q α : Type*} [Fintype V] [Fintype Q] [Fintype α]
    [DecidableEq V] [DecidableEq Q]
    (G : GraphDB V α) (A : FinNFA Q (α ⊕ α)) (q : RPQ V (α ⊕ α))
    (hacc : A.accepts = q.regex.matches') (hunamb : A.IsUnambiguous) :
    let G2 := twoWayGraph G
    let s := alg4BfsState G2 A q
    let preSteps := s.steps + (Fintype.card V + (lBfsReachedList s).length)
    let paths := alg4MultiPaths G2 A q
    preSteps ≤ 10 * A.size * (Fintype.card V + G.edgeCount) + 1 ∧
    paths.Nodup ∧
    (∀ π : LPathSeq V (α ⊕ α), π ∈ paths ↔
      IsShortestMatchingPathSeq G2.toLTS q.regex.matches' q.source π) ∧
    ∃ (bursts : List (LPathSeq V (α ⊕ α) × ℕ)),
      bursts.map Prod.fst = paths ∧
      (∀ b ∈ bursts, b.2 ≤ 2 * b.1.outputSize + 2) ∧
      preSteps + ((bursts.map Prod.snd).sum + 1) ≤
        10 * A.size * (Fintype.card V + G.edgeCount) + 4 * LPathSeq.totalOutputSize paths + 2 := by
  obtain ⟨hpre, hnodup, hmem, bursts, hmap, hdel, htot⟩ :=
    theorem_rpq_complexity_unambiguous (twoWayGraph G) A q hacc hunamb
  rw [twoWayGraph_edgeCount] at hpre htot
  refine ⟨by nlinarith, hnodup, hmem, bursts, hmap, hdel, by nlinarith⟩

end Papers.arxiv_2204_11137

end
