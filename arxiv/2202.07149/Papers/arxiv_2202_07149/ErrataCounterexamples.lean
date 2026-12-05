module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean English, Alexandr Kostochka, Dara
   Zirlin, "Saturation for the 3-uniform loose 3-cycle", arXiv:2202.07149,
   https://arxiv.org/abs/2202.07149, DOI: https://doi.org/10.1016/j.disc.2023.113504. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07149.EarlyGarbageBounds

/-!
# Errata Counterexample for Unrepaired `R₅` Without `G.codegree {u, t} = 1`

Explicit counterexample showing that the literal printed definition of `R₅` in Section 4.2
(lines 590–596 of `saturation_for_3uniform_loose_3cycle.tex`)
without the implicit `G.codegree {u, t} = 1` requirement admits `C_3^{(3)}`-saturated hypergraphs
with `#G.edges ≤ 2 * |V|`, `9 ≤ l`, `l ^ 3 ≤ |V|`, `bfR4' G l = ∅`, and
`2000 * |V| < #(unrepairedGarbageR5 G l) * l` (`exists_isSaturated_unrepairedGarbageR5_gt`).

## Main declarations

- `Papers.arxiv_2202_07149.unrepairedGarbageR5`
- `Papers.arxiv_2202_07149.unrepairedGarbageR5_def`
- `Papers.arxiv_2202_07149.mem_unrepairedGarbageR5_iff`
- `Papers.arxiv_2202_07149.exists_isSaturated_unrepairedGarbageR5_gt`

## Source correspondence

All references below are to
`saturation_for_3uniform_loose_3cycle.tex` (`arXiv:2202.07149`):

- Section 4.2, `R₅` definition & Lemma 4.10 (, lines 590–620):
  `unrepairedGarbageR5`, `exists_isSaturated_unrepairedGarbageR5_gt`.

## Formalization Notes

Documents and formalizes the counterexample showing that omitting `G.codegree {u, t} = 1` from `R₅`
falsifies Lemma 4.10. Every downstream use of `R₅` in the paper independently
supplies `G.codegree {u, t} = 1`, justifying the faithful repaired `garbageR5` in
`Papers.arxiv_2202_07149.GarbageSets`.
-/

public section

namespace Papers.arxiv_2202_07149

open Finset TauCeti TauCeti.UniformHypergraph

section UnrepairedR5Counterexample

/-- Literal definition of `R₅` without the implicit `G.codegree {u, t} = 1` condition:
vertices `u ∈ L_8 \ 𝐑₄'` lying in `{h, u, t} ∈ G.edges` with `h ∈ M`, `d(t) = 2`, `hu` and `ht`
bad pairs, and no `{u, a, b}, {t, a, b} ∈ G.edges` with `a, b ∉ {h, u, t}`. -/
noncomputable def unrepairedGarbageR5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) : Finset V := by
  classical
  exact (degAtMost G 8 \ bfR4' G l).filter fun u ↦
    ∃ h ∈ nonLowVertices G l, ∃ t : V,
      u ≠ t ∧ ({h, u, t} : Finset V) ∈ G.edges ∧ G.degree t = 2 ∧
        IsBadPair G h u ∧ IsBadPair G h t ∧
        ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
          ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges

/-- Definitional unfolding of `unrepairedGarbageR5 G l`. -/
lemma unrepairedGarbageR5_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph 3 V) (l : ℕ) :
    unrepairedGarbageR5 G l = by
      classical
      exact (degAtMost G 8 \ bfR4' G l).filter fun u ↦
        ∃ h ∈ nonLowVertices G l, ∃ t : V,
          u ≠ t ∧ ({h, u, t} : Finset V) ∈ G.edges ∧ G.degree t = 2 ∧
            IsBadPair G h u ∧ IsBadPair G h t ∧
            ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
              ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges := by
  rfl

/-- Membership characterization for `unrepairedGarbageR5 G l`. -/
@[simp, grind =] lemma mem_unrepairedGarbageR5_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : UniformHypergraph 3 V} {l : ℕ} {u : V} :
    u ∈ unrepairedGarbageR5 G l ↔
      G.degree u ≤ 8 ∧ u ∉ bfR4' G l ∧
        ∃ h ∈ nonLowVertices G l, ∃ t : V,
          u ≠ t ∧ ({h, u, t} : Finset V) ∈ G.edges ∧ G.degree t = 2 ∧
            IsBadPair G h u ∧ IsBadPair G h t ∧
            ¬ ∃ a b : V, a ≠ b ∧ a ∉ ({h, u, t} : Finset V) ∧ b ∉ ({h, u, t} : Finset V) ∧
              ({u, a, b} : Finset V) ∈ G.edges ∧ ({t, a, b} : Finset V) ∈ G.edges := by
  classical rw [unrepairedGarbageR5_def, mem_filter, mem_sdiff, mem_degAtMost_iff, and_assoc]

private abbrev R5Vert (k : ℕ) := Fin 4 ⊕ (Fin k × Bool)

private def r5CexEdges (k : ℕ) : Finset (Finset (R5Vert k)) :=
  insert {Sum.inl 1, Sum.inl 2, Sum.inl 3}
    ((univ : Finset (Fin k)).biUnion fun i ↦
      { {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)},
        {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)},
        {Sum.inl 1, Sum.inr (i, false), Sum.inl 2},
        {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} })

private lemma mem_r5CexEdges_iff {k : ℕ} {e : Finset (R5Vert k)} :
    e ∈ r5CexEdges k ↔
      e = {Sum.inl 1, Sum.inl 2, Sum.inl 3} ∨
      ∃ i : Fin k,
        e = {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} ∨
        e = {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)} ∨
        e = {Sum.inl 1, Sum.inr (i, false), Sum.inl 2} ∨
        e = {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} := by
  simp only [r5CexEdges, mem_insert, mem_biUnion, mem_univ, true_and, mem_singleton]

private def r5CexGraph (k : ℕ) : UniformHypergraph 3 (R5Vert k) where
  edges := r5CexEdges k
  edge_card e he := by
    rcases mem_r5CexEdges_iff.mp he with rfl | ⟨i, h | h | h | h⟩
    · rw [card_insert_of_notMem (by simp), card_pair (by simp)]
    · subst h; rw [card_insert_of_notMem (by simp), card_pair (by simp)]
    · subst h; rw [card_insert_of_notMem (by simp), card_pair (by simp)]
    · subst h; rw [card_insert_of_notMem (by simp), card_pair (by simp)]
    · subst h; rw [card_insert_of_notMem (by simp), card_pair (by simp)]

private lemma mem_r5CexGraph_edges_iff {k : ℕ} {e : Finset (R5Vert k)} :
    e ∈ (r5CexGraph k).edges ↔
      e = {Sum.inl 1, Sum.inl 2, Sum.inl 3} ∨
      ∃ i : Fin k,
        e = {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} ∨
        e = {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)} ∨
        e = {Sum.inl 1, Sum.inr (i, false), Sum.inl 2} ∨
        e = {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} :=
  mem_r5CexEdges_iff

private lemma r5CexGraph_edges_card_le (k : ℕ) :
    #(r5CexGraph k).edges ≤ 4 * k + 1 := by
  change #(r5CexEdges k) ≤ 4 * k + 1
  have hle1 : ∀ i : Fin k,
      #({ ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} : Finset (R5Vert k)),
          {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)},
          {Sum.inl 1, Sum.inr (i, false), Sum.inl 2},
          {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} } :
        Finset (Finset (R5Vert k))) ≤ 4 := fun i ↦ by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact (card_insert_le _ _).trans (by simp)
  calc #(r5CexEdges k)
      ≤ 1 + #((univ : Finset (Fin k)).biUnion fun i ↦
          { ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} : Finset (R5Vert k)),
            {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)},
            {Sum.inl 1, Sum.inr (i, false), Sum.inl 2},
            {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} }) := by
          rw [r5CexEdges, Nat.add_comm]
          exact card_insert_le _ _
    _ ≤ 1 + ∑ _i ∈ (univ : Finset (Fin k)), 4 :=
          Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun i _ ↦ hle1 i)) 1
    _ = 4 * k + 1 := by simp [Nat.mul_comm, Nat.add_comm]

private lemma r5CexGraph_inl1_mem {k : ℕ} {e : Finset (R5Vert k)}
    (he : e ∈ (r5CexGraph k).edges) (h0 : Sum.inl 0 ∉ e) : Sum.inl 1 ∈ e := by
  rcases mem_r5CexGraph_edges_iff.mp he with rfl | ⟨i, rfl | rfl | rfl | rfl⟩
  · simp
  · exact absurd (by simp : Sum.inl 0 ∈ ({Sum.inl 0, Sum.inr (i, false),
      Sum.inr (i, true)} : Finset (R5Vert k))) h0
  · simp
  · simp
  · simp

private lemma r5CexGraph_inl1_or_inl0 {k : ℕ} {e : Finset (R5Vert k)}
    (he : e ∈ (r5CexGraph k).edges) :
    Sum.inl 1 ∈ e ∨ Sum.inl 0 ∈ e := by
  by_cases h0 : Sum.inl 0 ∈ e
  · exact Or.inr h0
  · exact Or.inl (r5CexGraph_inl1_mem he h0)

private lemma r5CexGraph_inl0_mem_uniq {k : ℕ} {e : Finset (R5Vert k)}
    (he : e ∈ (r5CexGraph k).edges) (h0 : Sum.inl 0 ∈ e) :
    ∃ i : Fin k, e = {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} := by
  rcases mem_r5CexGraph_edges_iff.mp he with rfl | ⟨i, rfl | rfl | rfl | rfl⟩
  · simp at h0
  · exact ⟨i, rfl⟩
  · simp at h0
  · simp at h0
  · simp at h0

private lemma r5CexGraph_inl1_has_atMostOne_inr_idx {k : ℕ} {e : Finset (R5Vert k)}
    (he : e ∈ (r5CexGraph k).edges) (h1 : Sum.inl 1 ∈ e)
    {i j : Fin k} {b₁ b₂ : Bool} (hi : Sum.inr (i, b₁) ∈ e) (hj : Sum.inr (j, b₂) ∈ e) :
    i = j := by
  rcases mem_r5CexGraph_edges_iff.mp he with rfl | ⟨m, rfl | rfl | rfl | rfl⟩
  · simp at hi
  · simp at h1
  · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
      false_or] at hi hj
    rcases hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hj with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
      false_or, or_false] at hi hj
    exact hi.1.trans hj.1.symm
  · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
      false_or, or_false] at hi hj
    exact hi.1.trans hj.1.symm

private lemma r5CexGraph_inl1_inr_true_mem_false {k : ℕ} {e : Finset (R5Vert k)}
    (he : e ∈ (r5CexGraph k).edges) (h1 : Sum.inl 1 ∈ e) {i : Fin k}
    (ht : Sum.inr (i, true) ∈ e) : Sum.inr (i, false) ∈ e := by
  rcases mem_r5CexGraph_edges_iff.mp he with rfl | ⟨j, rfl | rfl | rfl | rfl⟩
  · simp at ht
  · simp at h1
  · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
      Bool.true_eq_false, and_false, false_or] at ht
    rcases ht with ⟨rfl, _⟩
    simp
  · simp at ht
  · simp at ht

private lemma r5CexGraph_inr_eq_idx_of_two_mem {k : ℕ} {i j : Fin k} {a : R5Vert k}
    (ha1 : a ∈ ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} : Finset (R5Vert k)))
    (ha2 : a ∈ ({Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} : Finset (R5Vert k)))
    (ha0 : a ≠ Sum.inl 0) : i = j := by
  simp only [mem_insert, mem_singleton, ha0, false_or] at ha1 ha2
  rcases ha1 with rfl | rfl <;> rcases ha2 with h2 | h2
  · injection h2 with h'; exact (Prod.ext_iff.mp h').1
  · injection h2 with h'; simp at h'
  · injection h2 with h'; simp at h'
  · injection h2 with h'; exact (Prod.ext_iff.mp h').1

private lemma pairwise_six_iff_local {α : Type*} (a b c d e f : α) :
    List.Pairwise (· ≠ ·) [a, b, c, d, e, f] ↔
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f) ∧
      (b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) ∧
      (c ≠ d ∧ c ≠ e ∧ c ≠ f) ∧ (d ≠ e ∧ d ≠ f) ∧ e ≠ f := by
  simp [List.pairwise_cons]

private lemma r5CexGraph_two_inl0_avoid_absurd {k : ℕ}
    {x y z p q r : R5Vert k}
    (hp' : List.Pairwise (· ≠ ·) [x, y, z, p, q, r])
    (hf1 : ({x, y, p} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (hf2 : ({y, z, q} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (hf3 : ({z, x, r} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (h11 : Sum.inl 1 ∈ ({x, y, p} : Finset (R5Vert k)))
    (h12 : Sum.inl 1 ∉ ({y, z, q} : Finset (R5Vert k)))
    (h13 : Sum.inl 1 ∉ ({z, x, r} : Finset (R5Vert k))) : False := by
  have h02 : Sum.inl 0 ∈ ({y, z, q} : Finset (R5Vert k)) :=
    (r5CexGraph_inl1_or_inl0 hf2).resolve_left h12
  have h03 : Sum.inl 0 ∈ ({z, x, r} : Finset (R5Vert k)) :=
    (r5CexGraph_inl1_or_inl0 hf3).resolve_left h13
  rcases r5CexGraph_inl0_mem_uniq hf2 h02 with ⟨i, hiEq⟩
  rcases r5CexGraph_inl0_mem_uniq hf3 h03 with ⟨j, hjEq⟩
  rw [pairwise_six_iff_local] at hp'
  rcases hp' with ⟨⟨hxy, hxz, hxp, hxq, hxr⟩, ⟨hyz, hyp, hyq, hyr⟩,
    ⟨hzp, hzq, hzr⟩, ⟨hpq, hpr⟩, hqr⟩
  have hz0 : z = Sum.inl 0 := by
    by_contra hne
    have hm1 : z ∈ ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} :
        Finset (R5Vert k)) := hiEq ▸ by simp
    have hm2 : z ∈ ({Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} :
        Finset (R5Vert k)) := hjEq ▸ by simp
    have hij := r5CexGraph_inr_eq_idx_of_two_mem hm1 hm2 hne
    subst hij
    have heq23 : ({y, z, q} : Finset (R5Vert k)) = {z, x, r} := hiEq.trans hjEq.symm
    have hxin : x ∈ ({y, z, q} : Finset (R5Vert k)) := heq23 ▸ by simp
    simp [hxy, hxz, hxq] at hxin
  subst hz0
  have hy_in : y ∈ ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} :
      Finset (R5Vert k)) := hiEq ▸ by simp
  have hx_in : x ∈ ({Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} :
      Finset (R5Vert k)) := hjEq ▸ by simp
  simp only [mem_insert, mem_singleton, hyz, hxz, false_or] at hy_in hx_in
  have hij : i = j := by
    rcases hy_in with rfl | rfl <;> rcases hx_in with rfl | rfl
    · exact r5CexGraph_inl1_has_atMostOne_inr_idx hf1 h11
        (b₁ := false) (b₂ := false) (by simp) (by simp)
    · exact r5CexGraph_inl1_has_atMostOne_inr_idx hf1 h11
        (b₁ := false) (b₂ := true) (by simp) (by simp)
    · exact r5CexGraph_inl1_has_atMostOne_inr_idx hf1 h11
        (b₁ := true) (b₂ := false) (by simp) (by simp)
    · exact r5CexGraph_inl1_has_atMostOne_inr_idx hf1 h11
        (b₁ := true) (b₂ := true) (by simp) (by simp)
  subst hij
  have heq23 : ({y, Sum.inl 0, q} : Finset (R5Vert k)) = {Sum.inl 0, x, r} :=
    hiEq.trans hjEq.symm
  have hxin : x ∈ ({y, Sum.inl 0, q} : Finset (R5Vert k)) := heq23 ▸ by simp
  simp [hxy, hxz, hxq] at hxin

private lemma r5CexGraph_inl1_two_avoid_absurd {k : ℕ}
    {a b c s t u : R5Vert k}
    (hpa : List.Pairwise (· ≠ ·) [a, b, c, s, t, u])
    (ha1 : ({a, b, s} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (ha2 : ({b, c, t} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (ha3 : ({c, a, u} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (h11 : Sum.inl 1 ∈ ({a, b, s} : Finset (R5Vert k)))
    (h12 : Sum.inl 1 ∈ ({b, c, t} : Finset (R5Vert k))) : False := by
  rw [pairwise_six_iff_local] at hpa
  rcases hpa with ⟨⟨hab, hac, has, hat, hau⟩, ⟨hbc, hbs, hbt, hbu⟩,
    ⟨hcs, hct, hcu⟩, ⟨hst, hsu⟩, htu⟩
  simp only [mem_insert, mem_singleton] at h11 h12
  have hbeq : b = Sum.inl 1 := by
    rcases h11 with h1 | h1 | h1
    · rcases h12 with h2 | h2 | h2
      · exact h2.symm
      · exact absurd (h1.symm.trans h2) hac
      · exact absurd (h1.symm.trans h2) hat
    · exact h1.symm
    · rcases h12 with h2 | h2 | h2
      · exact h2.symm
      · exact absurd (h1.symm.trans h2) hcs.symm
      · exact absurd (h1.symm.trans h2) hst
  subst hbeq
  have h1_not3 : Sum.inl 1 ∉ ({c, a, u} : Finset (R5Vert k)) := by
    simp [hab.symm, hbc, hbu]
  have h03 : Sum.inl 0 ∈ ({c, a, u} : Finset (R5Vert k)) :=
    (r5CexGraph_inl1_or_inl0 ha3).resolve_left h1_not3
  rcases r5CexGraph_inl0_mem_uniq ha3 h03 with ⟨i, hiEq⟩
  simp only [mem_insert, mem_singleton] at h03
  rcases h03 with h0c | h0a | h0u
  · rw [← h0c] at ha2
    rcases r5CexGraph_inl0_mem_uniq ha2 (by simp) with ⟨j, hjEq⟩
    have hm1 : Sum.inl 1 ∈ ({Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} :
        Finset (R5Vert k)) := hjEq ▸ by simp
    simp at hm1
  · rw [← h0a] at ha1
    rcases r5CexGraph_inl0_mem_uniq ha1 (by simp) with ⟨j, hjEq⟩
    have hm1 : Sum.inl 1 ∈ ({Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} :
        Finset (R5Vert k)) := hjEq ▸ by simp
    simp at hm1
  · have hcin : c ∈ ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} :
        Finset (R5Vert k)) := hiEq ▸ by simp
    have hain : a ∈ ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} :
        Finset (R5Vert k)) := hiEq ▸ by simp
    simp only [mem_insert, mem_singleton, h0u.symm ▸ hcu, h0u.symm ▸ hau, false_or] at hcin hain
    rcases hcin with rfl | rfl <;> rcases hain with rfl | rfl
    · exact hac rfl
    · have hf := r5CexGraph_inl1_inr_true_mem_false ha1 (i := i) (by simp) (by simp)
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with h1 | h2 | h3
      · simp at h1
      · simp at h2
      · exact hcs h3
    · have hf := r5CexGraph_inl1_inr_true_mem_false ha2 (i := i) (by simp) (by simp)
      simp only [mem_insert, mem_singleton] at hf
      rcases hf with h1 | h2 | h3
      · simp at h1
      · simp at h2
      · exact hat h3
    · exact hac rfl

private lemma r5CexGraph_none_inl1_absurd {k : ℕ}
    {v₀ v₁ v₂ w₁ w₂ w₃ : R5Vert k}
    (hp : List.Pairwise (· ≠ ·) [v₀, v₁, v₂, w₁, w₂, w₃])
    (he1 : ({v₀, v₁, w₁} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (he2 : ({v₁, v₂, w₂} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (he3 : ({v₂, v₀, w₃} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (h11 : Sum.inl 1 ∉ ({v₀, v₁, w₁} : Finset (R5Vert k)))
    (h12 : Sum.inl 1 ∉ ({v₁, v₂, w₂} : Finset (R5Vert k)))
    (h13 : Sum.inl 1 ∉ ({v₂, v₀, w₃} : Finset (R5Vert k))) : False := by
  have h01 := (r5CexGraph_inl1_or_inl0 he1).resolve_left h11
  have h02 := (r5CexGraph_inl1_or_inl0 he2).resolve_left h12
  have h03 := (r5CexGraph_inl1_or_inl0 he3).resolve_left h13
  rw [pairwise_six_iff_local] at hp
  rcases r5CexGraph_inl0_mem_uniq he1 h01 with ⟨i1, eq1⟩
  rcases r5CexGraph_inl0_mem_uniq he2 h02 with ⟨i2, eq2⟩
  rcases r5CexGraph_inl0_mem_uniq he3 h03 with ⟨i3, eq3⟩
  have hv0_0 : v₀ ≠ Sum.inl 0 → i1 = i3 := fun hv0 ↦
    r5CexGraph_inr_eq_idx_of_two_mem (eq1 ▸ by simp) (eq3 ▸ by simp) hv0
  have hv1_0 : v₁ ≠ Sum.inl 0 → i1 = i2 := fun hv1 ↦
    r5CexGraph_inr_eq_idx_of_two_mem (eq1 ▸ by simp) (eq2 ▸ by simp) hv1
  have hv2_0 : v₂ ≠ Sum.inl 0 → i2 = i3 := fun hv2 ↦
    r5CexGraph_inr_eq_idx_of_two_mem (eq2 ▸ by simp) (eq3 ▸ by simp) hv2
  by_cases h0 : v₀ = Sum.inl 0
  · have hi23 := hv2_0 (fun h ↦ hp.1.2.1 (h0.trans h.symm))
    subst hi23
    have hm : v₁ ∈ ({v₂, v₀, w₃} : Finset (R5Vert k)) := (eq2.trans eq3.symm) ▸ by simp
    simp [hp.2.1.1, hp.1.1.symm, hp.2.1.2.2.2] at hm
  · by_cases h1 : v₁ = Sum.inl 0
    · have hi13 := hv0_0 h0
      subst hi13
      have hm : v₁ ∈ ({v₂, v₀, w₃} : Finset (R5Vert k)) := (eq1.trans eq3.symm) ▸ by simp
      simp [hp.2.1.1, hp.1.1.symm, hp.2.1.2.2.2] at hm
    · have hi12 := hv1_0 h1
      subst hi12
      have hm : v₀ ∈ ({v₁, v₂, w₂} : Finset (R5Vert k)) := (eq1.trans eq2.symm) ▸ by simp
      simp [hp.1.1, hp.1.2.1, hp.1.2.2.2.1] at hm

private lemma r5CexGraph_not_embeds {k : ℕ} :
    ¬ (looseCycle 3 3).Embeds (r5CexGraph k) := by
  intro hemb
  rcases looseCycle_three_three_embeds_iff_six_vertices.mp hemb with
    ⟨v₀, v₁, v₂, w₁, w₂, w₃, hp, he1, he2, he3⟩
  have hp2 : List.Pairwise (· ≠ ·) [v₁, v₂, v₀, w₂, w₃, w₁] := by
    rw [pairwise_six_iff_local] at hp ⊢
    rcases hp with ⟨⟨ab, ac, aw1, aw2, aw3⟩, ⟨bc, bw1, bw2, bw3⟩,
      ⟨cw1, cw2, cw3⟩, ⟨w12, w13⟩, w23⟩
    exact ⟨⟨bc, ab.symm, bw2, bw3, bw1⟩, ⟨ac.symm, cw2, cw3, cw1⟩,
      ⟨aw2, aw3, aw1⟩, ⟨w23, w12.symm⟩, w13.symm⟩
  have hp3 : List.Pairwise (· ≠ ·) [v₂, v₀, v₁, w₃, w₁, w₂] := by
    rw [pairwise_six_iff_local] at hp ⊢
    rcases hp with ⟨⟨ab, ac, aw1, aw2, aw3⟩, ⟨bc, bw1, bw2, bw3⟩,
      ⟨cw1, cw2, cw3⟩, ⟨w12, w13⟩, w23⟩
    exact ⟨⟨ac.symm, bc.symm, cw3, cw1, cw2⟩, ⟨ab, aw3, aw1, aw2⟩,
      ⟨bw3, bw1, bw2⟩, ⟨w13.symm, w23.symm⟩, w12⟩
  by_cases h11 : Sum.inl 1 ∈ ({v₀, v₁, w₁} : Finset (R5Vert k))
  · by_cases h12 : Sum.inl 1 ∈ ({v₁, v₂, w₂} : Finset (R5Vert k))
    · exact r5CexGraph_inl1_two_avoid_absurd hp he1 he2 he3 h11 h12
    · by_cases h13 : Sum.inl 1 ∈ ({v₂, v₀, w₃} : Finset (R5Vert k))
      · exact r5CexGraph_inl1_two_avoid_absurd hp3 he3 he1 he2 h13 h11
      · exact r5CexGraph_two_inl0_avoid_absurd hp he1 he2 he3 h11 h12 h13
  · by_cases h12 : Sum.inl 1 ∈ ({v₁, v₂, w₂} : Finset (R5Vert k))
    · by_cases h13 : Sum.inl 1 ∈ ({v₂, v₀, w₃} : Finset (R5Vert k))
      · exact r5CexGraph_inl1_two_avoid_absurd hp2 he2 he3 he1 h12 h13
      · exact r5CexGraph_two_inl0_avoid_absurd hp2 he2 he3 he1 h12 h13 h11
    · by_cases h13 : Sum.inl 1 ∈ ({v₂, v₀, w₃} : Finset (R5Vert k))
      · exact r5CexGraph_two_inl0_avoid_absurd hp3 he3 he1 he2 h13 h11 h12
      · exact r5CexGraph_none_inl1_absurd hp he1 he2 he3 h11 h12 h13

private lemma r5CexGraph_embed_cycle {k : ℕ}
    {e : Finset (R5Vert k)} {he_card : #e = 3} {a b c d f g : R5Vert k}
    (hp : List.Pairwise (· ≠ ·) [a, b, c, d, f, g])
    (he1 : ({a, b, d} : Finset (R5Vert k)) = e)
    (he2 : ({b, c, f} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (he3 : ({c, a, g} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  refine looseCycle_three_three_embeds_iff_six_vertices.mpr ⟨a, b, c, d, f, g, hp, ?_, ?_, ?_⟩
  · rw [mem_insertEdge_edges_iff]; exact Or.inl he1
  · rw [mem_insertEdge_edges_iff]; exact Or.inr he2
  · rw [mem_insertEdge_edges_iff]; exact Or.inr he3

private lemma r5CexGraph_embed_avoid {k : ℕ}
    {e : Finset (R5Vert k)} {he_card : #e = 3} {u v z c w₁ w₂ : R5Vert k}
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (he_eq : ({u, v, z} : Finset (R5Vert k)) = e)
    (hcu : c ≠ u) (hcv : c ≠ v) (hcz : c ≠ z)
    (hw1u : w₁ ≠ u) (hw1v : w₁ ≠ v) (hw1z : w₁ ≠ z)
    (hw2u : w₂ ≠ u) (hw2v : w₂ ≠ v) (hw2z : w₂ ≠ z)
    (hcw1 : c ≠ w₁) (hcw2 : c ≠ w₂) (hw12 : w₁ ≠ w₂)
    (hf1 : ({u, c, w₁} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (hf2 : ({c, v, w₂} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  refine r5CexGraph_embed_cycle
    (a := v) (b := u) (c := c) (d := z) (f := w₁) (g := w₂) ?_ ?_ hf1 hf2
  · rw [pairwise_six_iff_local]
    exact ⟨⟨huv.symm, hcv.symm, hvz, hw1v.symm, hw2v.symm⟩,
      ⟨hcu.symm, huz, hw1u.symm, hw2u.symm⟩, ⟨hcz, hcw1, hcw2⟩, ⟨hw1z.symm, hw2z.symm⟩, hw12⟩
  · rw [← he_eq]; ext x; simp; tauto

private lemma r5CexGraph_mem_123 {k : ℕ} :
    ({Sum.inl 1, Sum.inl 2, Sum.inl 3} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges :=
  mem_r5CexGraph_edges_iff.mpr (Or.inl rfl)

private lemma r5CexGraph_mem_0ft {k : ℕ} (i : Fin k) :
    ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} : Finset (R5Vert k)) ∈
      (r5CexGraph k).edges :=
  mem_r5CexGraph_edges_iff.mpr (Or.inr ⟨i, Or.inl rfl⟩)

private lemma r5CexGraph_mem_1ft {k : ℕ} (i : Fin k) :
    ({Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)} : Finset (R5Vert k)) ∈
      (r5CexGraph k).edges :=
  mem_r5CexGraph_edges_iff.mpr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)

private lemma r5CexGraph_mem_1f2 {k : ℕ} (i : Fin k) :
    ({Sum.inl 1, Sum.inr (i, false), Sum.inl 2} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges :=
  mem_r5CexGraph_edges_iff.mpr (Or.inr ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩)

private lemma r5CexGraph_mem_1f3 {k : ℕ} (i : Fin k) :
    ({Sum.inl 1, Sum.inr (i, false), Sum.inl 3} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges :=
  mem_r5CexGraph_edges_iff.mpr (Or.inr ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩)

private lemma r5CexGraph_next_idx {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    ∃ j : Fin k, j ≠ i := by
  let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  refine ⟨j, fun hEq ↦ ?_⟩
  have hm := congrArg Fin.val hEq
  dsimp only [j] at hm
  have hi_lt : i.1 < k := i.isLt
  rcases Nat.lt_or_ge (i.1 + 1) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hm; omega
  · have h1 : i.1 + 1 = k := by omega
    rw [h1, Nat.mod_self] at hm; omega

private lemma r5CexGraph_mem_12_partner {k : ℕ} (j : Fin k) :
    ({Sum.inl 2, Sum.inl 1, Sum.inr (j, false)} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges := by
  convert r5CexGraph_mem_1f2 j using 1; ext w; simp; tauto

private lemma r5CexGraph_mem_13_partner {k : ℕ} (j : Fin k) :
    ({Sum.inl 3, Sum.inl 1, Sum.inr (j, false)} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges := by
  convert r5CexGraph_mem_1f3 j using 1; ext w; simp; tauto

private lemma r5CexGraph_mem_1_23 {k : ℕ} :
    ({Sum.inl 2, Sum.inl 1, Sum.inl 3} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges ∧
    ({Sum.inl 3, Sum.inl 1, Sum.inl 2} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges :=
  ⟨by convert r5CexGraph_mem_123 using 1; ext w; simp; tauto,
   by convert r5CexGraph_mem_123 using 1; ext w; simp; tauto⟩

private lemma r5CexGraph_mem_inr_false_23 {k : ℕ} (i : Fin k) {a : R5Vert k}
    (ha : a = Sum.inl 2 ∨ a = Sum.inl 3) :
    ({Sum.inr (i, false), Sum.inl 1, a} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges := by
  rcases ha with rfl | rfl
  · convert r5CexGraph_mem_1f2 i using 1; ext w; simp; tauto
  · convert r5CexGraph_mem_1f3 i using 1; ext w; simp; tauto

private lemma r5CexGraph_mem_inr_true_1 {k : ℕ} (i : Fin k) :
    ({Sum.inr (i, true), Sum.inl 1, Sum.inr (i, false)} : Finset (R5Vert k)) ∈
      (r5CexGraph k).edges := by
  convert r5CexGraph_mem_1ft i using 1; ext w; simp; tauto

private lemma r5CexGraph_mem_1_inr_true {k : ℕ} (i : Fin k) :
    ({Sum.inl 1, Sum.inr (i, true), Sum.inr (i, false)} : Finset (R5Vert k)) ∈
      (r5CexGraph k).edges := by
  convert r5CexGraph_mem_1ft i using 1; ext w; simp; tauto

private lemma r5CexGraph_mem_1_inr_false {k : ℕ} (i : Fin k) {a : R5Vert k}
    (ha : a = Sum.inl 2 ∨ a = Sum.inl 3) :
    ({Sum.inl 1, Sum.inr (i, false), a} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges := by
  rcases ha with rfl | rfl
  · exact r5CexGraph_mem_1f2 i
  · exact r5CexGraph_mem_1f3 i

private lemma r5CexGraph_mem_inl_1_partner {k : ℕ} (j : Fin k) {a : R5Vert k}
    (ha : a = Sum.inl 2 ∨ a = Sum.inl 3) :
    ({Sum.inl 1, a, Sum.inr (j, false)} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges := by
  rcases ha with rfl | rfl
  · convert r5CexGraph_mem_1f2 j using 1; ext w; simp; tauto
  · convert r5CexGraph_mem_1f3 j using 1; ext w; simp; tauto

private lemma r5CexGraph_embed_avoid_perm {k : ℕ}
    {e : Finset (R5Vert k)} {he_card : #e = 3} {a b d : R5Vert k}
    (he_perm : ({a, b, d} : Finset (R5Vert k)) = e)
    (c w₁ w₂ : R5Vert k)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hca : c ≠ a) (hcb : c ≠ b) (hcd : c ≠ d)
    (hw1a : w₁ ≠ a) (hw1b : w₁ ≠ b) (hw1d : w₁ ≠ d)
    (hw2a : w₂ ≠ a) (hw2b : w₂ ≠ b) (hw2d : w₂ ≠ d)
    (hcw1 : c ≠ w₁) (hcw2 : c ≠ w₂) (hw12 : w₁ ≠ w₂)
    (hf1 : ({a, c, w₁} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges)
    (hf2 : ({c, b, w₂} : Finset (R5Vert k)) ∈ (r5CexGraph k).edges) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) :=
  r5CexGraph_embed_avoid hab had hbd he_perm hca hcb hcd
    hw1a hw1b hw1d hw2a hw2b hw2d hcw1 hcw2 hw12 hf1 hf2

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma r5CexGraph_embed_ordered_inr_inr {k : ℕ}
    {e : Finset (R5Vert k)} {he_card : #e = 3}
    {i j : Fin k} {b1 b2 : Bool} {z : R5Vert k}
    (hij : i ≠ j) (huz : Sum.inr (i, b1) ≠ z) (hvz : Sum.inr (j, b2) ≠ z)
    (he_eq : ({Sum.inr (i, b1), Sum.inr (j, b2), z} : Finset (R5Vert k)) = e)
    (hz1 : z ≠ Sum.inl 1)
    (hz_ft : ¬ (b1 = false ∧ b2 = true ∧ z = Sum.inr (j, false)))
    (hz_tf : ¬ (b1 = true ∧ b2 = false ∧ z = Sum.inr (i, false)))
    (hz_tt : ¬ (b1 = true ∧ b2 = true ∧ (z = Sum.inr (i, false) ∨ z = Sum.inr (j, false)))) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  have huv : (Sum.inr (i, b1) : R5Vert k) ≠ Sum.inr (j, b2) := fun h ↦ by
    injection h with hp; exact hij (Prod.ext_iff.mp hp).1
  cases b1 <;> cases b2
  · by_cases hz2 : z = Sum.inl 2
    · refine r5CexGraph_embed_avoid huv huz hvz he_eq
        (c := Sum.inl 1) (w₁ := Sum.inl 3) (w₂ := Sum.inr (j, true))
        (by simp) (by simp) hz1.symm (by simp) (by simp) (by rw [hz2]; simp)
        (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1.symm)
        (by simp) (by rw [hz2]; simp) (by simp) (by simp) (by simp)
        (r5CexGraph_mem_inr_false_23 i (Or.inr rfl)) (r5CexGraph_mem_1ft j)
    · by_cases hz3 : z = Sum.inl 3
      · refine r5CexGraph_embed_avoid huv huz hvz he_eq
          (c := Sum.inl 1) (w₁ := Sum.inl 2) (w₂ := Sum.inr (j, true))
          (by simp) (by simp) hz1.symm (by simp) (by simp) (by rw [hz3]; simp)
          (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1.symm)
          (by simp) (by rw [hz3]; simp) (by simp) (by simp) (by simp)
          (r5CexGraph_mem_inr_false_23 i (Or.inl rfl)) (r5CexGraph_mem_1ft j)
      · refine r5CexGraph_embed_avoid huv huz hvz he_eq
          (c := Sum.inl 1) (w₁ := Sum.inl 2) (w₂ := Sum.inl 3)
          (by simp) (by simp) hz1.symm (by simp) (by simp) (Ne.symm hz2)
          (by simp) (by simp) (Ne.symm hz3) (by simp) (by simp) (by simp)
          (r5CexGraph_mem_inr_false_23 i (Or.inl rfl))
          (r5CexGraph_mem_1_inr_false j (Or.inr rfl))
  · have hzj : z ≠ Sum.inr (j, false) := fun h ↦ hz_ft ⟨rfl, rfl, h⟩
    have hz_a : z ≠ Sum.inl 2 ∨ z ≠ Sum.inl 3 := by
      by_cases h2 : z = Sum.inl 2
      · right; rw [h2]; simp
      · left; exact h2
    rcases hz_a with hna | hna
    · refine r5CexGraph_embed_avoid huv huz hvz he_eq
        (c := Sum.inl 1) (w₁ := Sum.inl 2) (w₂ := Sum.inr (j, false))
        (by simp) (by simp) hz1.symm (by simp) (by simp) hna.symm
        (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1.symm)
        (by simp) hzj.symm (by simp) (by simp) (by simp)
        (r5CexGraph_mem_inr_false_23 i (Or.inl rfl)) (r5CexGraph_mem_1_inr_true j)
    · refine r5CexGraph_embed_avoid huv huz hvz he_eq
        (c := Sum.inl 1) (w₁ := Sum.inl 3) (w₂ := Sum.inr (j, false))
        (by simp) (by simp) hz1.symm (by simp) (by simp) hna.symm
        (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1.symm)
        (by simp) hzj.symm (by simp) (by simp) (by simp)
        (r5CexGraph_mem_inr_false_23 i (Or.inr rfl)) (r5CexGraph_mem_1_inr_true j)
  · have hzi : z ≠ Sum.inr (i, false) := fun h ↦ hz_tf ⟨rfl, rfl, h⟩
    have hz_a : z ≠ Sum.inl 2 ∨ z ≠ Sum.inl 3 := by
      by_cases h2 : z = Sum.inl 2
      · right; rw [h2]; simp
      · left; exact h2
    rcases hz_a with hna | hna
    · refine r5CexGraph_embed_avoid huv huz hvz he_eq
        (c := Sum.inl 1) (w₁ := Sum.inr (i, false)) (w₂ := Sum.inl 2)
        (by simp) (by simp) hz1.symm (by simp)
        (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1)
        hzi.symm (by simp) (by simp) hna.symm (by simp) (by simp) (by simp)
        (r5CexGraph_mem_inr_true_1 i) (r5CexGraph_mem_1_inr_false j (Or.inl rfl))
    · refine r5CexGraph_embed_avoid huv huz hvz he_eq
        (c := Sum.inl 1) (w₁ := Sum.inr (i, false)) (w₂ := Sum.inl 3)
        (by simp) (by simp) hz1.symm (by simp)
        (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1)
        hzi.symm (by simp) (by simp) hna.symm (by simp) (by simp) (by simp)
        (r5CexGraph_mem_inr_true_1 i) (r5CexGraph_mem_1_inr_false j (Or.inr rfl))
  · have hzi : z ≠ Sum.inr (i, false) := fun h ↦ hz_tt ⟨rfl, rfl, Or.inl h⟩
    have hzj : z ≠ Sum.inr (j, false) := fun h ↦ hz_tt ⟨rfl, rfl, Or.inr h⟩
    refine r5CexGraph_embed_avoid huv huz hvz he_eq
      (c := Sum.inl 1) (w₁ := Sum.inr (i, false)) (w₂ := Sum.inr (j, false))
      (by simp) (by simp) hz1.symm (by simp)
      (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1) hzi.symm
      (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1.symm)
      (by simp) hzj.symm (by simp) (by simp)
      (fun h ↦ by injection h with hp; exact hij (Prod.ext_iff.mp hp).1)
      (r5CexGraph_mem_inr_true_1 i) (r5CexGraph_mem_1_inr_true j)

private lemma r5CexGraph_embed_same23 {k : ℕ} (hk : 2 ≤ k)
    {e : Finset (R5Vert k)} {he_card : #e = 3} {iw : Fin k} {bw : Bool}
    (he' : ({Sum.inl 2, Sum.inl 3, Sum.inr (iw, bw)} : Finset (R5Vert k)) = e) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  obtain ⟨j', hj'⟩ := r5CexGraph_next_idx hk iw
  have hneq_j : (Sum.inr (j', false) : R5Vert k) ≠ Sum.inr (iw, bw) := fun h ↦
    hj' (by injection h with p; exact (Prod.ext_iff.mp p).1)
  cases bw
  · refine r5CexGraph_embed_avoid_perm (a := Sum.inr (iw, false)) (b := Sum.inl 3) (d := Sum.inl 2)
      (by rw [← he']; ext a; simp; tauto)
      (Sum.inl 1) (Sum.inr (iw, true)) (Sum.inr (j', false))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) hneq_j (by simp) (by simp)
      (by simp) (by simp)
      (fun h ↦ hj' (by injection h with p; exact (Prod.ext_iff.mp p).1.symm))
      (by rw [show ({Sum.inr (iw, false), Sum.inl 1, Sum.inr (iw, true)} : Finset (R5Vert k)) =
            {Sum.inl 1, Sum.inr (iw, false), Sum.inr (iw, true)} by ext a; simp; tauto]
          exact r5CexGraph_mem_1ft iw)
      (r5CexGraph_mem_inl_1_partner j' (Or.inr rfl))
  · refine r5CexGraph_embed_avoid_perm (a := Sum.inr (iw, true)) (b := Sum.inl 3) (d := Sum.inl 2)
      (by rw [← he']; ext a; simp; tauto)
      (Sum.inl 1) (Sum.inr (iw, false)) (Sum.inr (j', false))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) hneq_j (by simp) (by simp)
      (by simp) (by simp)
      (fun h ↦ hj' (by injection h with p; exact (Prod.ext_iff.mp p).1.symm))
      (r5CexGraph_mem_inr_true_1 iw) (r5CexGraph_mem_inl_1_partner j' (Or.inr rfl))

private lemma r5CexGraph_embed_inl23_pair_iv {k : ℕ} (hk : 2 ≤ k)
    {e : Finset (R5Vert k)} {he_card : #e = 3} {a b : R5Vert k} (iv : Fin k)
    (ha : a = Sum.inl 2 ∨ a = Sum.inl 3) (hb : b = Sum.inl 2 ∨ b = Sum.inl 3) (hab : a ≠ b)
    (he_eq : ({Sum.inr (iv, false), a, Sum.inr (iv, true)} : Finset (R5Vert k)) = e) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  obtain ⟨j', hj'⟩ := r5CexGraph_next_idx hk iv
  have hj2 : (Sum.inr (j', false) : R5Vert k) ≠ Sum.inr (iv, true) := fun h ↦
    hj' (by injection h with p; exact (Prod.ext_iff.mp p).1)
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · refine r5CexGraph_embed_avoid_perm he_eq (Sum.inl 1) (Sum.inl 3) (Sum.inr (j', false))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun h ↦ hj' (by injection h with p; exact (Prod.ext_iff.mp p).1)) (by simp) hj2
      (by simp) (by simp) (by simp)
      (r5CexGraph_mem_inr_false_23 iv (Or.inr rfl))
      (r5CexGraph_mem_inl_1_partner j' (Or.inl rfl))
  · refine r5CexGraph_embed_avoid_perm he_eq (Sum.inl 1) (Sum.inl 2) (Sum.inr (j', false))
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun h ↦ hj' (by injection h with p; exact (Prod.ext_iff.mp p).1)) (by simp) hj2
      (by simp) (by simp) (by simp)
      (r5CexGraph_mem_inr_false_23 iv (Or.inl rfl))
      (r5CexGraph_mem_inl_1_partner j' (Or.inr rfl))
  · exact absurd rfl hab

private lemma r5CexGraph_embed_inl23_two {k : ℕ} (hk : 2 ≤ k)
    {e : Finset (R5Vert k)} {he_card : #e = 3} {u v w : R5Vert k}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he_eq : ({u, v, w} : Finset (R5Vert k)) = e)
    (hu0 : u ≠ Sum.inl 0) (hv0 : v ≠ Sum.inl 0) (hw0 : w ≠ Sum.inl 0)
    (hu1 : u ≠ Sum.inl 1) (hv1 : v ≠ Sum.inl 1) (hw1 : w ≠ Sum.inl 1)
    (hu23 : u = Sum.inl 2 ∨ u = Sum.inl 3) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  rcases hu23 with rfl | rfl
  · rcases v with xv | ⟨iv, bv⟩
    · rcases fin4_cases xv with rfl | rfl | rfl | rfl
      · exact absurd rfl hv0
      · exact absurd rfl hv1
      · exact absurd rfl huv
      · rcases w with xw | ⟨iw, bw⟩
        · rcases fin4_cases xw with rfl | rfl | rfl | rfl
          · exact absurd rfl hw0
          · exact absurd rfl hw1
          · exact absurd rfl huw
          · exact absurd rfl hvw
        · exact r5CexGraph_embed_same23 hk he_eq
    · cases bv
      · by_cases hw3 : w = Sum.inl 3
        · subst hw3
          exact r5CexGraph_embed_same23 hk (by rw [← he_eq]; ext a; simp; tauto)
        · by_cases hw_it : w = Sum.inr (iv, true)
          · subst hw_it
            exact r5CexGraph_embed_inl23_pair_iv hk iv (Or.inl rfl) (Or.inr rfl) (by simp)
              (by rw [← he_eq]; ext a; simp; tauto)
          · refine r5CexGraph_embed_avoid_perm he_eq
              (Sum.inl 1) (Sum.inl 3) (Sum.inr (iv, true))
              huv huw hvw (by simp) (by simp) hw1.symm
              (by simp) (by simp) (Ne.symm hw3) (by simp) (by simp) (Ne.symm hw_it)
              (by simp) (by simp) (by simp)
              r5CexGraph_mem_1_23.1 (r5CexGraph_mem_1ft iv)
      · by_cases hw3 : w = Sum.inl 3
        · subst hw3
          exact r5CexGraph_embed_same23 hk (by rw [← he_eq]; ext a; simp; tauto)
        · by_cases hw_if : w = Sum.inr (iv, false)
          · subst hw_if
            exact r5CexGraph_embed_inl23_pair_iv hk iv (Or.inl rfl) (Or.inr rfl) (by simp)
              (by rw [← he_eq]; ext a; simp; tauto)
          · refine r5CexGraph_embed_avoid_perm he_eq
              (Sum.inl 1) (Sum.inl 3) (Sum.inr (iv, false))
              huv huw hvw (by simp) (by simp) hw1.symm
              (by simp) (by simp) (Ne.symm hw3) (by simp) (by simp) (Ne.symm hw_if)
              (by simp) (by simp) (by simp)
              r5CexGraph_mem_1_23.1 (r5CexGraph_mem_1_inr_true iv)
  · rcases v with xv | ⟨iv, bv⟩
    · rcases fin4_cases xv with rfl | rfl | rfl | rfl
      · exact absurd rfl hv0
      · exact absurd rfl hv1
      · rcases w with xw | ⟨iw, bw⟩
        · rcases fin4_cases xw with rfl | rfl | rfl | rfl
          · exact absurd rfl hw0
          · exact absurd rfl hw1
          · exact absurd rfl hvw
          · exact absurd rfl huw
        · exact r5CexGraph_embed_same23 hk (by rw [← he_eq]; ext a; simp; tauto)
      · exact absurd rfl huv
    · cases bv
      · by_cases hw2 : w = Sum.inl 2
        · subst hw2
          exact r5CexGraph_embed_same23 hk (by rw [← he_eq]; ext a; simp; tauto)
        · by_cases hw_it : w = Sum.inr (iv, true)
          · subst hw_it
            exact r5CexGraph_embed_inl23_pair_iv hk iv (Or.inr rfl) (Or.inl rfl) (by simp)
              (by rw [← he_eq]; ext a; simp; tauto)
          · refine r5CexGraph_embed_avoid_perm he_eq
              (Sum.inl 1) (Sum.inl 2) (Sum.inr (iv, true))
              huv huw hvw (by simp) (by simp) hw1.symm
              (by simp) (by simp) (Ne.symm hw2) (by simp) (by simp) (Ne.symm hw_it)
              (by simp) (by simp) (by simp)
              r5CexGraph_mem_1_23.2 (r5CexGraph_mem_1ft iv)
      · by_cases hw2 : w = Sum.inl 2
        · subst hw2
          exact r5CexGraph_embed_same23 hk (by rw [← he_eq]; ext a; simp; tauto)
        · by_cases hw_if : w = Sum.inr (iv, false)
          · subst hw_if
            exact r5CexGraph_embed_inl23_pair_iv hk iv (Or.inr rfl) (Or.inl rfl) (by simp)
              (by rw [← he_eq]; ext a; simp; tauto)
          · refine r5CexGraph_embed_avoid_perm he_eq
              (Sum.inl 1) (Sum.inl 2) (Sum.inr (iv, false))
              huv huw hvw (by simp) (by simp) hw1.symm
              (by simp) (by simp) (Ne.symm hw2) (by simp) (by simp) (Ne.symm hw_if)
              (by simp) (by simp) (by simp)
              r5CexGraph_mem_1_23.2 (r5CexGraph_mem_1_inr_true iv)

private lemma r5CexGraph_embed_same_pair {k : ℕ}
    {e : Finset (R5Vert k)} {he_card : #e = 3} {i j : Fin k} (b : Bool) (hij : i ≠ j)
    (he_eq : ({Sum.inr (i, false), Sum.inr (i, true), Sum.inr (j, b)} : Finset (R5Vert k)) = e) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) :=
  r5CexGraph_embed_ordered_inr_inr (i := i) (j := j) (b1 := false) (b2 := b)
    (z := Sum.inr (i, true)) hij (by simp)
    (fun h ↦ by injection h with p; exact hij (Prod.ext_iff.mp p).1.symm)
    (by rw [← he_eq]; ext a; simp; tauto) (by simp)
    (fun ⟨_, _, hEq⟩ ↦ by injection hEq with p; have hp := (Prod.ext_iff.mp p).2; simp at hp)
    (fun ⟨h, _⟩ ↦ by simp at h) (fun ⟨h, _⟩ ↦ by simp at h)

private lemma r5CexGraph_no_0_no_1_embed {k : ℕ} (hk : 2 ≤ k)
    {e : Finset (R5Vert k)} {he_card : #e = 3} {x y z : R5Vert k}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he_eq : ({x, y, z} : Finset (R5Vert k)) = e)
    (hx0 : x ≠ Sum.inl 0) (hy0 : y ≠ Sum.inl 0) (hz0 : z ≠ Sum.inl 0)
    (hx1 : x ≠ Sum.inl 1) (hy1 : y ≠ Sum.inl 1) (hz1 : z ≠ Sum.inl 1) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  by_cases hx23 : x = Sum.inl 2 ∨ x = Sum.inl 3
  · exact r5CexGraph_embed_inl23_two hk hxy hxz hyz he_eq hx0 hy0 hz0 hx1 hy1 hz1 hx23
  by_cases hy23 : y = Sum.inl 2 ∨ y = Sum.inl 3
  · exact r5CexGraph_embed_inl23_two hk hxy.symm hyz hxz
      (by rw [← he_eq]; ext a; simp; tauto) hy0 hx0 hz0 hy1 hx1 hz1 hy23
  by_cases hz23 : z = Sum.inl 2 ∨ z = Sum.inl 3
  · exact r5CexGraph_embed_inl23_two hk hxz.symm hyz.symm hxy
      (by rw [← he_eq]; ext a; simp; tauto) hz0 hx0 hy0 hz1 hx1 hy1 hz23
  rcases x with xx | ⟨ix, bx⟩
  · rcases fin4_cases xx with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hx0 | exact absurd rfl hx1 |
        exact absurd (Or.inl rfl) hx23 | exact absurd (Or.inr rfl) hx23
  rcases y with xy | ⟨iy, by_⟩
  · rcases fin4_cases xy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hy0 | exact absurd rfl hy1 |
        exact absurd (Or.inl rfl) hy23 | exact absurd (Or.inr rfl) hy23
  rcases z with xz | ⟨iz, bz⟩
  · rcases fin4_cases xz with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hz0 | exact absurd rfl hz1 |
        exact absurd (Or.inl rfl) hz23 | exact absurd (Or.inr rfl) hz23
  by_cases hixy : ix = iy
  · subst hixy
    have hixz : ix ≠ iz := fun h ↦ by
      subst h
      cases bx <;> cases by_ <;> cases bz <;>
        first | exact hxy rfl | exact hxz rfl | exact hyz rfl
    cases bx <;> cases by_
    · exact absurd rfl hxy
    · exact r5CexGraph_embed_same_pair bz hixz he_eq
    · exact r5CexGraph_embed_same_pair bz hixz
        (by rw [← he_eq, insert_comm (Sum.inr (ix, true)) (Sum.inr (ix, false))])
    · exact absurd rfl hxy
  · by_cases hixz : ix = iz
    · subst hixz
      cases bx <;> cases bz
      · exact absurd rfl hxz
      · exact r5CexGraph_embed_same_pair by_ hixy
          (by rw [← he_eq]; ext a; simp only [mem_insert, mem_singleton]; tauto)
      · exact r5CexGraph_embed_same_pair by_ hixy
          (by rw [← he_eq]; ext a; simp only [mem_insert, mem_singleton]; tauto)
      · exact absurd rfl hxz
    · by_cases hiyz : iy = iz
      · subst hiyz
        cases by_ <;> cases bz
        · exact absurd rfl hyz
        · exact r5CexGraph_embed_same_pair bx (Ne.symm hixy)
            (by rw [← he_eq]; ext a; simp only [mem_insert, mem_singleton]; tauto)
        · exact r5CexGraph_embed_same_pair bx (Ne.symm hixy)
            (by rw [← he_eq]; ext a; simp only [mem_insert, mem_singleton]; tauto)
        · exact absurd rfl hyz
      · exact r5CexGraph_embed_ordered_inr_inr (i := ix) (j := iy) (b1 := bx) (b2 := by_)
          (z := Sum.inr (iz, bz)) hixy hxz hyz he_eq (by simp)
          (fun ⟨_, _, hEq⟩ ↦ by injection hEq with p; exact hiyz (Prod.ext_iff.mp p).1.symm)
          (fun ⟨_, _, hEq⟩ ↦ by injection hEq with p; exact hixz (Prod.ext_iff.mp p).1.symm)
          (fun ⟨_, _, hEq⟩ ↦ by
            rcases hEq with hEq | hEq
            · injection hEq with p; exact hixz (Prod.ext_iff.mp p).1.symm
            · injection hEq with p; exact hiyz (Prod.ext_iff.mp p).1.symm)

private lemma r5CexGraph_inl23_avoid_inl0_embed {k : ℕ} (hk : 2 ≤ k)
    {e : Finset (R5Vert k)} {he_card : #e = 3} {u v : R5Vert k}
    (huv : u ≠ v) (hu0 : u ≠ Sum.inl 0) (hv0 : v ≠ Sum.inl 0)
    (hv1 : v ≠ Sum.inl 1)
    (he_eq : ({u, v, Sum.inl 0} : Finset (R5Vert k)) = e)
    (hu23 : u = Sum.inl 2 ∨ u = Sum.inl 3) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  let j0 : Fin k := ⟨0, by omega⟩
  have hex : ∃ j : Fin k, v ≠ Sum.inr (j, false) ∧ v ≠ Sum.inr (j, true) := by
    rcases v with xv | ⟨iv, bv⟩
    · exact ⟨j0, by simp, by simp⟩
    · obtain ⟨j, hj⟩ := r5CexGraph_next_idx hk iv
      exact ⟨j, fun h ↦ hj (by injection h with p; exact (Prod.ext_iff.mp p).1.symm),
        fun h ↦ hj (by injection h with p; exact (Prod.ext_iff.mp p).1.symm)⟩
  rcases hex with ⟨j, hvjf, hvjt⟩
  rcases hu23 with rfl | rfl
  · refine r5CexGraph_embed_avoid_perm (a := Sum.inl 2) (b := Sum.inl 0) (d := v)
      (by rw [← he_eq]; ext a; simp; tauto)
      (Sum.inr (j, false)) (Sum.inl 1) (Sum.inr (j, true))
      (by simp) huv hv0.symm (by simp) (by simp) hvjf.symm
      (by simp) (by simp) hv1.symm (by simp) (by simp) hvjt.symm (by simp) (by simp) (by simp)
      (by rw [show ({Sum.inl 2, Sum.inr (j, false), Sum.inl 1} : Finset (R5Vert k)) =
            {Sum.inl 2, Sum.inl 1, Sum.inr (j, false)} by ext a; simp; tauto]
          exact r5CexGraph_mem_12_partner j)
      (by rw [show ({Sum.inr (j, false), Sum.inl 0, Sum.inr (j, true)} : Finset (R5Vert k)) =
            {Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} by ext a; simp; tauto]
          exact r5CexGraph_mem_0ft j)
  · refine r5CexGraph_embed_avoid_perm (a := Sum.inl 3) (b := Sum.inl 0) (d := v)
      (by rw [← he_eq]; ext a; simp; tauto)
      (Sum.inr (j, false)) (Sum.inl 1) (Sum.inr (j, true))
      (by simp) huv hv0.symm (by simp) (by simp) hvjf.symm
      (by simp) (by simp) hv1.symm (by simp) (by simp) hvjt.symm (by simp) (by simp) (by simp)
      (by rw [show ({Sum.inl 3, Sum.inr (j, false), Sum.inl 1} : Finset (R5Vert k)) =
            {Sum.inl 3, Sum.inl 1, Sum.inr (j, false)} by ext a; simp; tauto]
          exact r5CexGraph_mem_13_partner j)
      (by rw [show ({Sum.inr (j, false), Sum.inl 0, Sum.inr (j, true)} : Finset (R5Vert k)) =
            {Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} by ext a; simp; tauto]
          exact r5CexGraph_mem_0ft j)

private lemma r5CexGraph_inr_pair_avoid_inl0_embed {k : ℕ}
    {e : Finset (R5Vert k)} {he_card : #e = 3} {i j : Fin k} {bi bj : Bool}
    (hij : i ≠ j)
    (he_eq : ({Sum.inr (i, bi), Sum.inr (j, bj), Sum.inl 0} : Finset (R5Vert k)) = e) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) :=
  r5CexGraph_embed_ordered_inr_inr (i := i) (j := j) (b1 := bi) (b2 := bj)
    (z := Sum.inl 0) hij (by simp) (by simp) he_eq (by simp)
    (fun ⟨_, _, h⟩ ↦ by simp at h) (fun ⟨_, _, h⟩ ↦ by simp at h)
    (fun ⟨_, _, h⟩ ↦ by rcases h with h | h <;> simp at h)

private lemma r5CexGraph_same_idx_inl0_embed {k : ℕ} (hk : 2 ≤ k)
    {e : Finset (R5Vert k)} {he_card : #e = 3}
    {u v : R5Vert k} (huv : u ≠ v) (hu0 : u ≠ Sum.inl 0) (hv0 : v ≠ Sum.inl 0)
    (hu1 : u ≠ Sum.inl 1) (hv1 : v ≠ Sum.inl 1)
    (he_eq : ({u, v, Sum.inl 0} : Finset (R5Vert k)) = e)
    (hnot : e ∉ (r5CexGraph k).edges) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  by_cases hu23 : u = Sum.inl 2 ∨ u = Sum.inl 3
  · exact r5CexGraph_inl23_avoid_inl0_embed hk huv hu0 hv0 hv1 he_eq hu23
  by_cases hv23 : v = Sum.inl 2 ∨ v = Sum.inl 3
  · exact r5CexGraph_inl23_avoid_inl0_embed hk huv.symm hv0 hu0 hu1
      (by rw [← he_eq]; ext a; simp; tauto) hv23
  rcases u with xu | ⟨i, bi⟩
  · rcases fin4_cases xu with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hu0 | exact absurd rfl hu1 |
        exact absurd (Or.inl rfl) hu23 | exact absurd (Or.inr rfl) hu23
  rcases v with xv | ⟨j, bj⟩
  · rcases fin4_cases xv with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hv0 | exact absurd rfl hv1 |
        exact absurd (Or.inl rfl) hv23 | exact absurd (Or.inr rfl) hv23
  by_cases hij : i = j
  · subst hij
    exfalso; apply hnot; rw [← he_eq]
    cases bi <;> cases bj
    · exact absurd rfl huv
    · rw [show ({Sum.inr (i, false), Sum.inr (i, true), Sum.inl 0} : Finset (R5Vert k)) =
        {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} by ext a; simp; tauto]
      exact r5CexGraph_mem_0ft i
    · rw [show ({Sum.inr (i, true), Sum.inr (i, false), Sum.inl 0} : Finset (R5Vert k)) =
        {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} by ext a; simp; tauto]
      exact r5CexGraph_mem_0ft i
    · exact absurd rfl huv
  · exact r5CexGraph_inr_pair_avoid_inl0_embed hij he_eq

private lemma r5CexGraph_inl1_inl0_embed {k : ℕ} (hk : 2 ≤ k)
    {e : Finset (R5Vert k)} {he_card : #e = 3} {w : R5Vert k}
    (hw0 : w ≠ Sum.inl 0) (hw1 : w ≠ Sum.inl 1)
    (he_eq : ({Sum.inl 1, Sum.inl 0, w} : Finset (R5Vert k)) = e) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  let j0 : Fin k := ⟨0, by omega⟩
  rcases w with x | ⟨iw, bw⟩
  · rcases fin4_cases x with rfl | rfl | rfl | rfl
    · exact absurd rfl hw0
    · exact absurd rfl hw1
    · exact r5CexGraph_embed_avoid_perm (a := Sum.inl 0) (b := Sum.inl 1) (d := Sum.inl 2)
        (by rw [← he_eq]; ext a; simp; tauto)
        (Sum.inr (j0, false)) (Sum.inr (j0, true)) (Sum.inl 3)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (r5CexGraph_mem_0ft j0)
        (by rw [show ({Sum.inr (j0, false), Sum.inl 1, Sum.inl 3} : Finset (R5Vert k)) =
              {Sum.inl 1, Sum.inr (j0, false), Sum.inl 3} by ext a; simp; tauto]
            exact r5CexGraph_mem_1f3 j0)
    · exact r5CexGraph_embed_avoid_perm (a := Sum.inl 0) (b := Sum.inl 1) (d := Sum.inl 3)
        (by rw [← he_eq]; ext a; simp; tauto)
        (Sum.inr (j0, false)) (Sum.inr (j0, true)) (Sum.inl 2)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (r5CexGraph_mem_0ft j0)
        (by rw [show ({Sum.inr (j0, false), Sum.inl 1, Sum.inl 2} : Finset (R5Vert k)) =
              {Sum.inl 1, Sum.inr (j0, false), Sum.inl 2} by ext a; simp; tauto]
            exact r5CexGraph_mem_1f2 j0)
  · obtain ⟨j', hjw⟩ := r5CexGraph_next_idx hk iw
    exact r5CexGraph_embed_avoid_perm (a := Sum.inl 0) (b := Sum.inl 1) (d := Sum.inr (iw, bw))
      (by rw [← he_eq]; ext a; simp; tauto)
      (Sum.inr (j', false)) (Sum.inr (j', true)) (Sum.inl 2)
      (by simp) (by simp) (by simp)
      (by simp) (by simp) (fun h ↦ hjw (by injection h with p; exact (Prod.ext_iff.mp p).1))
      (by simp) (by simp) (fun h ↦ hjw (by injection h with p; exact (Prod.ext_iff.mp p).1))
      (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
      (r5CexGraph_mem_0ft j')
      (by rw [show ({Sum.inr (j', false), Sum.inl 1, Sum.inl 2} : Finset (R5Vert k)) =
            {Sum.inl 1, Sum.inr (j', false), Sum.inl 2} by ext a; simp; tauto]
          exact r5CexGraph_mem_1f2 j')

private lemma r5CexGraph_inl1_23_inr_embed {k : ℕ}
    {e : Finset (R5Vert k)} {he_card : #e = 3} {a : R5Vert k} (ha : a = Sum.inl 2 ∨ a = Sum.inl 3)
    (i : Fin k) (b : Bool) (he_eq : ({Sum.inl 1, a, Sum.inr (i, b)} : Finset (R5Vert k)) = e)
    (hnot : e ∉ (r5CexGraph k).edges) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  cases b
  · exact absurd (by rw [← he_eq]; exact r5CexGraph_mem_inl_1_partner i ha) hnot
  · rcases ha with rfl | rfl
    · exact r5CexGraph_embed_avoid_perm (a := Sum.inl 1) (b := Sum.inr (i, true))
        (d := Sum.inl 2) (by rw [← he_eq]; ext w; simp; tauto)
        (Sum.inr (i, false)) (Sum.inl 3) (Sum.inl 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (r5CexGraph_mem_1f3 i)
        (by rw [show ({Sum.inr (i, false), Sum.inr (i, true), Sum.inl 0} : Finset (R5Vert k)) =
              {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} by ext w; simp; tauto]
            exact r5CexGraph_mem_0ft i)
    · exact r5CexGraph_embed_avoid_perm (a := Sum.inl 1) (b := Sum.inr (i, true))
        (d := Sum.inl 3) (by rw [← he_eq]; ext w; simp; tauto)
        (Sum.inr (i, false)) (Sum.inl 2) (Sum.inl 0)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        (r5CexGraph_mem_1f2 i)
        (by rw [show ({Sum.inr (i, false), Sum.inr (i, true), Sum.inl 0} : Finset (R5Vert k)) =
              {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} by ext w; simp; tauto]
            exact r5CexGraph_mem_0ft i)

private lemma r5CexGraph_inl1_embed {k : ℕ} (hk : 2 ≤ k)
    {e : Finset (R5Vert k)} {he_card : #e = 3} {y z : R5Vert k}
    (h1y : Sum.inl 1 ≠ y) (h1z : Sum.inl 1 ≠ z) (hyz : y ≠ z)
    (he_eq : ({Sum.inl 1, y, z} : Finset (R5Vert k)) = e)
    (hnot : e ∉ (r5CexGraph k).edges) :
    (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) := by
  by_cases hy0 : y = Sum.inl 0
  · subst hy0; exact r5CexGraph_inl1_inl0_embed hk hyz.symm h1z.symm he_eq
  by_cases hz0 : z = Sum.inl 0
  · subst hz0
    exact r5CexGraph_inl1_inl0_embed hk hyz h1y.symm (by rw [← he_eq]; ext a; simp; tauto)
  rcases y with xy | ⟨iy, by_⟩ <;> rcases z with xz | ⟨iz, bz⟩
  · rcases fin4_cases xy with rfl | rfl | rfl | rfl <;>
      rcases fin4_cases xz with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hy0 | exact absurd rfl h1y
      | exact absurd rfl hz0 | exact absurd rfl h1z | exact absurd rfl hyz
      | exact absurd (by rw [← he_eq]; exact r5CexGraph_mem_123) hnot
      | exact absurd (by
          rw [← he_eq, show ({Sum.inl 1, Sum.inl 3, Sum.inl 2} : Finset (R5Vert k)) =
            {Sum.inl 1, Sum.inl 2, Sum.inl 3} by ext a; simp; tauto]
          exact r5CexGraph_mem_123) hnot
  · rcases fin4_cases xy with rfl | rfl | rfl | rfl
    · exact absurd rfl hy0
    · exact absurd rfl h1y
    · exact r5CexGraph_inl1_23_inr_embed (Or.inl rfl) iz bz he_eq hnot
    · exact r5CexGraph_inl1_23_inr_embed (Or.inr rfl) iz bz he_eq hnot
  · rcases fin4_cases xz with rfl | rfl | rfl | rfl
    · exact absurd rfl hz0
    · exact absurd rfl h1z
    · exact r5CexGraph_inl1_23_inr_embed (Or.inl rfl) iy by_
        (by rw [← he_eq]; ext a; simp; tauto) hnot
    · exact r5CexGraph_inl1_23_inr_embed (Or.inr rfl) iy by_
        (by rw [← he_eq]; ext a; simp; tauto) hnot
  · by_cases hij : iy = iz
    · subst hij
      exfalso; apply hnot; rw [← he_eq]
      cases by_ <;> cases bz
      · exact absurd rfl hyz
      · exact r5CexGraph_mem_1ft iy
      · rw [show ({Sum.inl 1, Sum.inr (iy, true), Sum.inr (iy, false)} : Finset (R5Vert k)) =
          {Sum.inl 1, Sum.inr (iy, false), Sum.inr (iy, true)} by ext a; simp; tauto]
        exact r5CexGraph_mem_1ft iy
      · exact absurd rfl hyz
    · refine r5CexGraph_embed_avoid_perm (a := Sum.inr (iy, by_)) (b := Sum.inr (iz, bz))
        (d := Sum.inl 1) (by rw [← he_eq]; ext a; simp; tauto)
        (Sum.inl 0) (Sum.inr (iy, !by_)) (Sum.inr (iz, !bz))
        hyz (by simp) (by simp)
        (by simp) (by simp) (by simp)
        (fun h ↦ by injection h with p; cases by_ <;> simp at p)
        (fun h ↦ by injection h with p; exact hij (Prod.ext_iff.mp p).1)
        (by simp)
        (fun h ↦ by injection h with p; exact hij (Prod.ext_iff.mp p).1.symm)
        (fun h ↦ by injection h with p; cases bz <;> simp at p)
        (by simp)
        (by simp) (by simp)
        (fun h ↦ by injection h with p; exact hij (Prod.ext_iff.mp p).1)
        ?_ ?_
      · cases by_
        · rw [show ({Sum.inr (iy, false), Sum.inl 0, Sum.inr (iy, !false)} : Finset (R5Vert k)) =
              {Sum.inl 0, Sum.inr (iy, false), Sum.inr (iy, true)} by ext a; simp; tauto]
          exact r5CexGraph_mem_0ft iy
        · rw [show ({Sum.inr (iy, true), Sum.inl 0, Sum.inr (iy, !true)} : Finset (R5Vert k)) =
              {Sum.inl 0, Sum.inr (iy, false), Sum.inr (iy, true)} by ext a; simp; tauto]
          exact r5CexGraph_mem_0ft iy
      · cases bz
        · exact r5CexGraph_mem_0ft iz
        · rw [show ({Sum.inl 0, Sum.inr (iz, true), Sum.inr (iz, !true)} : Finset (R5Vert k)) =
              {Sum.inl 0, Sum.inr (iz, false), Sum.inr (iz, true)} by ext a; simp; tauto]
          exact r5CexGraph_mem_0ft iz

private lemma r5CexGraph_isSaturated {k : ℕ} (hk : 2 ≤ k) :
    (r5CexGraph k).IsSaturated (looseCycle 3 3) := by
  rw [isSaturated_iff_maximal_not_embeds]
  refine ⟨r5CexGraph_not_embeds, ?_⟩
  intro H' hssub
  rcases Finset.exists_of_ssubset hssub with ⟨e, heH', he_not⟩
  have he_card : #e = 3 := H'.edge_card e heH'
  suffices h : (looseCycle 3 3).Embeds ((r5CexGraph k).insertEdge e he_card) by
    rcases embeds_iff.mp h with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, hfhom.mono_right fun g hg ↦ ?_⟩⟩
    rw [mem_insertEdge_edges_iff] at hg
    rcases hg with rfl | hgH
    · exact heH'
    · exact hssub.subset hgH
  rcases card_eq_three.mp he_card with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  by_cases hx1 : x = Sum.inl 1
  · subst hx1; exact r5CexGraph_inl1_embed hk hxy hxz hyz rfl he_not
  by_cases hy1 : y = Sum.inl 1
  · subst hy1
    exact r5CexGraph_inl1_embed hk hxy.symm hyz hxz (by ext a; simp; tauto) he_not
  by_cases hz1 : z = Sum.inl 1
  · subst hz1
    exact r5CexGraph_inl1_embed hk hxz.symm hyz.symm hxy (by ext a; simp; tauto) he_not
  by_cases hx0 : x = Sum.inl 0
  · subst hx0
    exact r5CexGraph_same_idx_inl0_embed hk hyz hxy.symm hxz.symm hy1 hz1
      (by ext a; simp; tauto) he_not
  by_cases hy0 : y = Sum.inl 0
  · subst hy0
    exact r5CexGraph_same_idx_inl0_embed hk hxz hxy hyz.symm hx1 hz1
      (by ext a; simp; tauto) he_not
  by_cases hz0 : z = Sum.inl 0
  · subst hz0
    exact r5CexGraph_same_idx_inl0_embed hk hxy hx0 hy0 hx1 hy1 rfl he_not
  exact r5CexGraph_no_0_no_1_embed hk hxy hxz hyz rfl hx0 hy0 hz0 hx1 hy1 hz1

private lemma r5CexGraph_card_vert (k : ℕ) :
    Fintype.card (R5Vert k) = 2 * k + 4 := by
  simp [Fintype.card_sum, Fintype.card_prod]; ring

private lemma r5CexGraph_degree_inr_true {k : ℕ} (i : Fin k) :
    (r5CexGraph k).degree (Sum.inr (i, true)) = 2 := by
  rw [degree_def]
  refine card_eq_two.mpr ⟨{Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)},
    {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)}, ?_, ?_⟩
  · intro h
    have : Sum.inl 0 ∈ ({Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)} :
        Finset (R5Vert k)) := h ▸ by simp
    simp at this
  · ext e
    rw [mem_incEdges_iff, mem_r5CexGraph_edges_iff]
    constructor
    · rintro ⟨rfl | ⟨j, rfl | rfl | rfl | rfl⟩, hmem⟩
      · simp at hmem
      · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          Bool.true_eq_false, and_false, false_or] at hmem
        rcases hmem with ⟨rfl, _⟩; simp
      · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          Bool.true_eq_false, and_false, false_or] at hmem
        rcases hmem with ⟨rfl, _⟩; simp
      · simp at hmem
      · simp at hmem
    · rintro hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨Or.inr ⟨i, Or.inl rfl⟩, by simp⟩
      · exact ⟨Or.inr ⟨i, Or.inr (Or.inl rfl)⟩, by simp⟩

private lemma r5CexGraph_degree_inr_false {k : ℕ} (i : Fin k) :
    (r5CexGraph k).degree (Sum.inr (i, false)) = 4 := by
  rw [degree_def]
  let S : Finset (Finset (R5Vert k)) :=
    { {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)},
      {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)},
      {Sum.inl 1, Sum.inr (i, false), Sum.inl 2},
      {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} }
  have hEq : (r5CexGraph k).incEdges (Sum.inr (i, false)) = S := by
    ext e
    rw [mem_incEdges_iff, mem_r5CexGraph_edges_iff]
    constructor
    · rintro ⟨rfl | ⟨j, rfl | rfl | rfl | rfl⟩, hmem⟩
      · simp at hmem
      · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          Bool.false_eq_true, and_false, or_false, false_or, and_true] at hmem
        subst hmem; simp [S]
      · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          Bool.false_eq_true, and_false, or_false, false_or, and_true] at hmem
        subst hmem; simp [S]
      · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          and_true, or_false, false_or] at hmem
        subst hmem; simp [S]
      · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
          and_true, or_false, false_or] at hmem
        subst hmem; simp [S]
    · intro hmem
      simp only [S, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> exact ⟨Or.inr ⟨i, by tauto⟩, by simp⟩
  rw [hEq]
  have h1 : ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} : Finset (R5Vert k)) ∉
      ({ {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)},
         {Sum.inl 1, Sum.inr (i, false), Sum.inl 2},
         {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} } : Finset (Finset (R5Vert k))) := by
    intro h; simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h <;>
      exact absurd (h ▸ (by simp : Sum.inl 0 ∈ ({Sum.inl 0, Sum.inr (i, false),
        Sum.inr (i, true)} : Finset (R5Vert k)))) (by simp)
  have h2 : ({Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)} : Finset (R5Vert k)) ∉
      ({ {Sum.inl 1, Sum.inr (i, false), Sum.inl 2},
         {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} } : Finset (Finset (R5Vert k))) := by
    intro h; simp only [mem_insert, mem_singleton] at h
    rcases h with h | h <;>
      exact absurd (h ▸ (by simp : Sum.inr (i, true) ∈ ({Sum.inl 1, Sum.inr (i, false),
        Sum.inr (i, true)} : Finset (R5Vert k)))) (by simp)
  have h3 : ({Sum.inl 1, Sum.inr (i, false), Sum.inl 2} : Finset (R5Vert k)) ≠
      {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} := fun h ↦
    absurd (h ▸ (by simp : Sum.inl 2 ∈ ({Sum.inl 1, Sum.inr (i, false), Sum.inl 2} :
      Finset (R5Vert k)))) (by simp)
  rw [show S = insert {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)}
      (insert {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)}
        { {Sum.inl 1, Sum.inr (i, false), Sum.inl 2},
          {Sum.inl 1, Sum.inr (i, false), Sum.inl 3} }) from rfl,
    card_insert_of_notMem h1, card_insert_of_notMem h2, card_pair h3]

private lemma r5CexGraph_le_degree_inl {k : ℕ} (x : Fin 4) :
    k ≤ (r5CexGraph k).degree (Sum.inl x) := by
  have himg : ∀ f : Fin k → Finset (R5Vert k), Function.Injective f →
      (∀ i, f i ∈ (r5CexGraph k).edges ∧ Sum.inl x ∈ f i) →
      k ≤ (r5CexGraph k).degree (Sum.inl x) := fun f hfinj hf ↦ by
    have hsub : (univ : Finset (Fin k)).image f ⊆ (r5CexGraph k).incEdges (Sum.inl x) :=
      fun e he ↦ let ⟨i, _, hi⟩ := mem_image.mp he; hi ▸ mem_incEdges_iff.mpr (hf i)
    have hc := card_le_card hsub
    rwa [card_image_of_injective _ hfinj, card_univ, Fintype.card_fin, ← degree_def] at hc
  have hinj : ∀ (a : R5Vert k) (b : Fin k → R5Vert k),
      (∀ i j : Fin k, Sum.inr (i, false) ≠ a ∧ Sum.inr (i, false) ≠ b j) →
      Function.Injective fun i : Fin k ↦ ({a, Sum.inr (i, false), b i} : Finset (R5Vert k)) := by
    intro a b hab i j hEq
    dsimp only at hEq
    have hm : Sum.inr (i, false) ∈ ({a, Sum.inr (j, false), b j} : Finset (R5Vert k)) :=
      hEq ▸ by simp
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with h | h | h
    · exact absurd h (hab i j).1
    · injection h with p; exact (Prod.ext_iff.mp p).1
    · exact absurd h (hab i j).2
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact himg _ (hinj (Sum.inl 0) (fun i ↦ Sum.inr (i, true)) fun _ _ ↦ ⟨by simp, by simp⟩)
      fun i ↦ ⟨r5CexGraph_mem_0ft i, by simp⟩
  · exact himg _ (hinj (Sum.inl 1) (fun i ↦ Sum.inr (i, true)) fun _ _ ↦ ⟨by simp, by simp⟩)
      fun i ↦ ⟨r5CexGraph_mem_1ft i, by simp⟩
  · exact himg _ (hinj (Sum.inl 1) (fun _ ↦ Sum.inl 2) fun _ _ ↦ ⟨by simp, by simp⟩) fun i ↦
      ⟨r5CexGraph_mem_1f2 i, by simp⟩
  · exact himg _ (hinj (Sum.inl 1) (fun _ ↦ Sum.inl 3) fun _ _ ↦ ⟨by simp, by simp⟩) fun i ↦
      ⟨r5CexGraph_mem_1f3 i, by simp⟩

private lemma r5CexGraph_bfR4'_eq_empty {l : ℕ} (hl : 4001 ≤ l) :
    bfR4' (r5CexGraph (l ^ 3)) l = ∅ := by
  set k := l ^ 3
  have hcardV : Fintype.card (R5Vert k) = 2 * k + 4 := r5CexGraph_card_vert k
  have hk_gt : 2 * k + 4 ≤ l ^ 2 * k := by
    have h4 : 4 ≤ k := by
      have : 2 ≤ l := by omega
      calc 4 ≤ 2 ^ 3 := by decide
        _ ≤ l ^ 3 := Nat.pow_le_pow_left this 3
    have hl2 : 4 ≤ l ^ 2 := by nlinarith
    nlinarith
  have hinl_H : ∀ x : Fin 4, Sum.inl x ∈ highVertices (r5CexGraph k) l := by
    intro x
    rw [mem_highVertices_iff_nat (by omega), hcardV]
    exact hk_gt.trans (Nat.mul_le_mul_left (l ^ 2) (r5CexGraph_le_degree_inl x))
  have hinl_M : ∀ x : Fin 4, Sum.inl x ∈ nonLowVertices (r5CexGraph k) l := fun x ↦
    highVertices_subset_nonLowVertices (r5CexGraph k) (by omega)
      (by rw [hcardV]; omega) (hinl_H x)
  have hinl_notL : ∀ x : Fin 4, Sum.inl x ∉ lowVertices (r5CexGraph k) l := fun x hm ↦
    disjoint_left.mp (disjoint_lowVertices_nonLowVertices (r5CexGraph k) l) hm (hinl_M x)
  have hS_empty : singleHighComplement (r5CexGraph k) l = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun v hv ↦ ?_
    rcases mem_singleHighComplement_iff.mp hv with ⟨hvH, hle⟩
    rcases v with x | ⟨i, b⟩
    · exact hvH (hinl_H x)
    · have h0 : Sum.inl 0 ∈ openNhbd (r5CexGraph k) {Sum.inr (i, b)} ∩
          highVertices (r5CexGraph k) l := mem_inter.mpr ⟨mem_openNhbd_singleton_iff.mpr
        ⟨by simp, {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)}, r5CexGraph_mem_0ft i,
          by simp, by cases b <;> simp⟩, hinl_H 0⟩
      have h1 : Sum.inl 1 ∈ openNhbd (r5CexGraph k) {Sum.inr (i, b)} ∩
          highVertices (r5CexGraph k) l := mem_inter.mpr ⟨mem_openNhbd_singleton_iff.mpr
        ⟨by simp, {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)}, r5CexGraph_mem_1ft i,
          by simp, by cases b <;> simp⟩, hinl_H 1⟩
      have h2le := one_lt_card.mpr ⟨Sum.inl 0, h0, Sum.inl 1, h1, by simp⟩
      omega
  have hR1'_empty : bfR1' (r5CexGraph k) l = ∅ := by
    have hR1 : garbageR1 (r5CexGraph k) l = ∅ := by rw [garbageR1_def, hS_empty]; simp
    have hbf1 : bfR1 (r5CexGraph k) l = ∅ := by rw [bfR1_def, hR1]
    rw [bfR1'_def, hbf1, closedNhbd_def, openNhbd_def]; ext v; simp
  have hR2_empty : garbageR2 (r5CexGraph k) l = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
    rcases mem_garbageR2_iff.mp hz with ⟨hz8, _, h, _, _, hother⟩
    rcases z with x | ⟨i, b⟩
    · exact hinl_notL x (mem_lowVertices_iff.mpr (by omega))
    · by_cases hh0 : h = Sum.inl 0
      · subst hh0
        have h1N : Sum.inl 1 ∈ openNhbd (r5CexGraph k) {Sum.inr (i, b)} \ {Sum.inl 0} :=
          mem_sdiff.mpr ⟨mem_openNhbd_singleton_iff.mpr ⟨by simp,
            {Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)}, r5CexGraph_mem_1ft i,
            by simp, by cases b <;> simp⟩, by simp⟩
        exact disjoint_left.mp (disjoint_lowVertices_nonLowVertices (r5CexGraph k) l)
          (hother h1N) (hinl_M 1)
      · have h0N : Sum.inl 0 ∈ openNhbd (r5CexGraph k) {Sum.inr (i, b)} \ {h} :=
          mem_sdiff.mpr ⟨mem_openNhbd_singleton_iff.mpr ⟨by simp,
            {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)}, r5CexGraph_mem_0ft i,
            by simp, by cases b <;> simp⟩, by simp [Ne.symm hh0]⟩
        exact disjoint_left.mp (disjoint_lowVertices_nonLowVertices (r5CexGraph k) l)
          (hother h0N) (hinl_M 0)
  have hR2'_empty : bfR2' (r5CexGraph k) l = ∅ := by
    have : bfR2 (r5CexGraph k) l = ∅ := by rw [bfR2_def, hR2_empty, hR1'_empty]; simp
    rw [bfR2'_def, this, expandGarbage_def, openNhbd_def]; ext v; simp
  have hR3_empty : garbageR3 (r5CexGraph k) l = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
    rcases mem_garbageR3_iff.mp hu with ⟨hu8, _, hu1flat, _⟩
    rcases u with x | ⟨i, b⟩
    · exact hinl_notL x (mem_lowVertices_iff.mpr (by omega))
    · have h2le : 2 ≤ mWeight (r5CexGraph k) l (Sum.inr (i, b)) := by
        rw [mWeight_eq_sum_codegree]
        have hcod0 : 1 ≤ (r5CexGraph k).codegree {Sum.inl 0, Sum.inr (i, b)} := by
          rw [codegree_def]
          exact card_pos.mpr ⟨{Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)},
            mem_filter.mpr ⟨r5CexGraph_mem_0ft i, by cases b <;> simp [insert_subset_iff]⟩⟩
        have hcod1 : 1 ≤ (r5CexGraph k).codegree {Sum.inl 1, Sum.inr (i, b)} := by
          rw [codegree_def]
          exact card_pos.mpr ⟨{Sum.inl 1, Sum.inr (i, false), Sum.inr (i, true)},
            mem_filter.mpr ⟨r5CexGraph_mem_1ft i, by cases b <;> simp [insert_subset_iff]⟩⟩
        have hs := add_le_sum (f := fun h ↦ (r5CexGraph k).codegree {h, Sum.inr (i, b)})
          (fun _ _ ↦ Nat.zero_le _) (hinl_M 0) (hinl_M 1) (by simp)
        omega
      have h1eq := (isKFlat_iff.mp hu1flat).2
      omega
  have hR3'_empty : bfR3' (r5CexGraph k) l = ∅ := by
    have : bfR3 (r5CexGraph k) l = ∅ := by rw [bfR3_def, hR3_empty, hR2'_empty]; simp
    rw [bfR3'_def, this, expandGarbage_def, openNhbd_def]; ext v; simp
  have hR4_empty : garbageR4 (r5CexGraph k) l = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_
    rcases mem_garbageR4_iff.mp hu with ⟨hu8, _, h, hhM, hcod⟩
    rcases u with x | ⟨i, b⟩
    · exact hinl_notL x (mem_lowVertices_iff.mpr (by omega))
    · have hcod_le1 : ∀ e₁ e₂ : Finset (R5Vert k),
          e₁ ∈ ((r5CexGraph k).edges.filter ({h, Sum.inr (i, b)} ⊆ ·)) →
          e₂ ∈ ((r5CexGraph k).edges.filter ({h, Sum.inr (i, b)} ⊆ ·)) →
          h = Sum.inl 0 → e₁ = e₂ := fun e₁ e₂ he₁ he₂ hh0 ↦ by
        subst hh0
        rcases mem_filter.mp he₁ with ⟨he₁G, hsub₁⟩
        rcases mem_filter.mp he₂ with ⟨he₂G, hsub₂⟩
        rcases r5CexGraph_inl0_mem_uniq he₁G (hsub₁ (by simp)) with ⟨j₁, rfl⟩
        rcases r5CexGraph_inl0_mem_uniq he₂G (hsub₂ (by simp)) with ⟨j₂, rfl⟩
        have hm₁ := hsub₁ (by simp : Sum.inr (i, b) ∈ _)
        have hm₂ := hsub₂ (by simp : Sum.inr (i, b) ∈ _)
        have hij : j₁ = j₂ := by
          simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
            false_or] at hm₁ hm₂
          rcases hm₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hm₂ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        subst hij; rfl
      have h0_not : ∀ e ∈ (r5CexGraph k).edges, Sum.inl 0 ∈ e →
          h ≠ Sum.inl 0 → ¬ ({h, Sum.inr (i, b)} ⊆ e) := fun e he h0 hh0 hsub ↦ by
        rcases r5CexGraph_inl0_mem_uniq he h0 with ⟨j, rfl⟩
        have hm_h : h ∈ ({Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} :
            Finset (R5Vert k)) := hsub (by simp)
        have hm_i : Sum.inr (i, b) ∈
            ({Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} : Finset (R5Vert k)) :=
          hsub (by simp)
        have hij : i = j := by
          simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
            false_or] at hm_i
          rcases hm_i with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        subst hij
        simp only [mem_insert, mem_singleton, hh0, false_or] at hm_h
        rcases hm_h with rfl | rfl
        · exact (mem_nonLowVertices_iff.mp hhM).not_gt
            (by rw [r5CexGraph_degree_inr_false]; omega)
        · exact (mem_nonLowVertices_iff.mp hhM).not_gt
            (by rw [r5CexGraph_degree_inr_true]; omega)
      have hdeg_ge2 : 2 ≤ (r5CexGraph k).degree (Sum.inr (i, b)) := by
        cases b
        · rw [r5CexGraph_degree_inr_false]; omega
        · rw [r5CexGraph_degree_inr_true]
      by_cases hh0 : h = Sum.inl 0
      · have hle1 : (r5CexGraph k).codegree {h, Sum.inr (i, b)} ≤ 1 := by
          rw [codegree_def]
          exact card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ hcod_le1 e₁ e₂ he₁ he₂ hh0
        omega
      · have hsub : ((r5CexGraph k).edges.filter ({h, Sum.inr (i, b)} ⊆ ·)) ⊆
            ((r5CexGraph k).incEdges (Sum.inr (i, b))).erase
              {Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} := by
          intro e he
          rcases mem_filter.mp he with ⟨heG, hsub⟩
          refine mem_erase.mpr ⟨fun hEq ↦ h0_not e heG (hEq ▸ by simp) hh0 hsub,
            mem_incEdges_iff.mpr ⟨heG, hsub (by simp)⟩⟩
        have hlt := (card_le_card hsub).trans_lt (card_erase_lt_of_mem
          (mem_incEdges_iff.mpr ⟨r5CexGraph_mem_0ft i, by cases b <;> simp⟩))
        rw [← codegree_def, ← degree_def] at hlt
        omega
  have hbfR4 : bfR4 (r5CexGraph k) l = ∅ := by rw [bfR4_def, hR4_empty, hR3'_empty]; simp
  rw [bfR4'_def, hbfR4, expandGarbage_def, openNhbd_def]; ext v; simp

private lemma r5CexGraph_badPair_inl0_inr {k : ℕ} (i : Fin k) (b : Bool) :
    IsBadPair (r5CexGraph k) (Sum.inl 0) (Sum.inr (i, b)) := by
  rw [isBadPair_iff]
  refine ⟨by simp, ?_⟩
  intro hgood
  rcases isGoodPair_iff.mp hgood with ⟨e₁, e₂, c, hlink⟩
  rw [isLink_iff] at hlink
  rcases hlink with ⟨_, he₁, he₂, h01, h0_not2, hiv2, hnot1, hinter⟩
  rcases r5CexGraph_inl0_mem_uniq he₁ h01 with ⟨j, rfl⟩
  have hij : i ≠ j := by
    intro hEq
    subst hEq
    have : Sum.inr (i, b) ∈ ({Sum.inl 0, Sum.inr (i, false), Sum.inr (i, true)} :
        Finset (R5Vert k)) := by cases b <;> simp
    exact hnot1 this
  have h1_in2 : Sum.inl 1 ∈ e₂ := r5CexGraph_inl1_mem he₂ h0_not2
  have hc_mem := hinter ▸ mem_singleton_self c
  rcases mem_inter.mp hc_mem with ⟨hc1, hc2⟩
  have hc_not0 : c ≠ Sum.inl 0 := fun h ↦ h0_not2 (h ▸ hc2)
  have hm_c1 : c ∈ ({Sum.inl 0, Sum.inr (j, false), Sum.inr (j, true)} :
      Finset (R5Vert k)) := hc1
  simp only [mem_insert, mem_singleton, hc_not0, false_or] at hm_c1
  rcases hm_c1 with rfl | rfl
  · exact hij (r5CexGraph_inl1_has_atMostOne_inr_idx he₂ h1_in2 hiv2 hc2)
  · exact hij (r5CexGraph_inl1_has_atMostOne_inr_idx he₂ h1_in2 hiv2 hc2)

private lemma r5CexGraph_witness_for_param (l : ℕ) (hl : 4001 ≤ l) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : UniformHypergraph 3 V) (l₀ : ℕ),
      G.IsSaturated (looseCycle 3 3) ∧ #G.edges ≤ 2 * Fintype.card V ∧ 9 ≤ l₀ ∧
      l₀ ^ 3 ≤ Fintype.card V ∧ bfR4' G l₀ = ∅ ∧
      2000 * Fintype.card V < #(unrepairedGarbageR5 G l₀) * l₀ := by
  let k : ℕ := l ^ 3
  have hk : 2 ≤ k := by
    have : 2 ≤ l := by omega
    calc 2 ≤ 2 ^ 3 := by decide
      _ ≤ l ^ 3 := Nat.pow_le_pow_left this 3
  have hE : #(r5CexGraph k).edges ≤ 2 * Fintype.card (R5Vert k) := by
    have h1 := r5CexGraph_edges_card_le k
    rw [r5CexGraph_card_vert]
    omega
  have hcube : l ^ 3 ≤ Fintype.card (R5Vert k) := by
    rw [r5CexGraph_card_vert]
    change k ≤ 2 * k + 4
    omega
  have hlt : 2000 * Fintype.card (R5Vert k) <
      #(unrepairedGarbageR5 (r5CexGraph k) l) * l := by
    have hsub : (univ : Finset (Fin k)).image (fun i ↦ Sum.inr (i, false)) ⊆
        unrepairedGarbageR5 (r5CexGraph k) l := by
      intro u hu
      rcases mem_image.mp hu with ⟨i, _, rfl⟩
      refine mem_unrepairedGarbageR5_iff.mpr ⟨by rw [r5CexGraph_degree_inr_false]; omega,
        by rw [r5CexGraph_bfR4'_eq_empty hl]; simp,
        Sum.inl 0, mem_nonLowVertices_iff.mpr ?_,
        Sum.inr (i, true), by simp, r5CexGraph_mem_0ft i, r5CexGraph_degree_inr_true i,
        r5CexGraph_badPair_inl0_inr i false, r5CexGraph_badPair_inl0_inr i true, ?_⟩
      · have hk_ge_l : l ≤ k := by
          have : 1 ≤ l ^ 2 := by nlinarith
          calc l = l * 1 := by ring
            _ ≤ l * l ^ 2 := Nat.mul_le_mul_left l this
            _ = k := by change l * l ^ 2 = l ^ 3; ring
        exact hk_ge_l.trans (r5CexGraph_le_degree_inl 0)
      · rintro ⟨a, b, hab, ha_out, hb_out, _, htab⟩
        have hfalse_mem : Sum.inr (i, false) ∈
            ({Sum.inr (i, true), a, b} : Finset (R5Vert k)) := by
          have ht_mem : Sum.inr (i, true) ∈
              ({Sum.inr (i, true), a, b} : Finset (R5Vert k)) := by simp
          rcases mem_r5CexGraph_edges_iff.mp htab with hEq | ⟨j, hEq | hEq | hEq | hEq⟩ <;>
            rw [hEq] at ht_mem ⊢
          · simp at ht_mem
          · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
              Bool.true_eq_false, and_false, false_or] at ht_mem
            rcases ht_mem with ⟨rfl, _⟩; simp
          · simp only [mem_insert, mem_singleton, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq,
              Bool.true_eq_false, and_false, false_or] at ht_mem
            rcases ht_mem with ⟨rfl, _⟩; simp
          · simp at ht_mem
          · simp at ht_mem
        simp only [mem_insert, mem_singleton] at hfalse_mem
        rcases hfalse_mem with h1 | h1 | h1
        · simp at h1
        · exact ha_out (h1 ▸ by simp)
        · exact hb_out (h1 ▸ by simp)
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ (fun i j h ↦ by
        injection h with p; exact (Prod.ext_iff.mp p).1),
      card_univ, Fintype.card_fin] at hcard
    rw [r5CexGraph_card_vert]
    have hgt : 2000 * (2 * k + 4) < k * l := by
      have hk_gt : 8000 < k := by
        have h21 : 21 ≤ l := by omega
        have h3 : 21 ^ 3 ≤ l ^ 3 := Nat.pow_le_pow_left h21 3
        change 8000 < l ^ 3
        calc 8000 < 21 ^ 3 := by decide
          _ ≤ l ^ 3 := h3
      have h4001 : 4001 * k ≤ k * l := (Nat.mul_le_mul_right k hl).trans (Nat.mul_comm l k).le
      omega
    exact hgt.trans_le (Nat.mul_le_mul_right l hcard)
  exact ⟨R5Vert k, inferInstance, inferInstance, r5CexGraph k, l,
    r5CexGraph_isSaturated hk, hE, by omega, hcube, r5CexGraph_bfR4'_eq_empty hl, hlt⟩

/-- Literal `R₅` counterexample: without requiring `G.codegree {u, t} = 1`, there exists a
`C_3^{(3)}`-saturated `3`-uniform hypergraph `G` on `V` with `#G.edges ≤ 2 * |V|`, `9 ≤ l`,
`l ^ 3 ≤ |V|`, `bfR4' G l = ∅`, and `2000 * |V| < #(unrepairedGarbageR5 G l) * l`. -/
theorem exists_isSaturated_unrepairedGarbageR5_gt :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : UniformHypergraph 3 V) (l : ℕ),
      G.IsSaturated (looseCycle 3 3) ∧ #G.edges ≤ 2 * Fintype.card V ∧ 9 ≤ l ∧
      l ^ 3 ≤ Fintype.card V ∧ bfR4' G l = ∅ ∧
      2000 * Fintype.card V < #(unrepairedGarbageR5 G l) * l :=
  r5CexGraph_witness_for_param 4001 le_rfl

end UnrepairedR5Counterexample

end Papers.arxiv_2202_07149
