module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.CubicHamPath.Pearls
import Mathlib.Data.Finset.Card

/-!
# Exact Neighborhood Characterizations and 3-Regularity of `validCubicGraph`

This module characterizes the exact 3-element neighborhood of every vertex in `validCubicGraph φ`
(for a nonempty well-formed `PositiveOneInExactThreeSAT` formula `φ`) and concludes that
`validCubicGraph φ` is 3-regular.

## Main definitions

- `xorIntNeighbors`: internal neighbor list of local vertex `loc ∈ {0, …, 17}` in an 18-vertex
  XOR gadget.
- `clauseXorPortExt`, `consXorPortExt`: external port attachments of clause-XOR and
  consistency-XOR gadgets.

## Main results

- `validCubicGraph_adj_vS`, `validCubicGraph_adj_vCapS`, `validCubicGraph_adj_vT`,
  `validCubicGraph_adj_vCapT`, `validCubicGraph_adj_vJO`, `validCubicGraph_adj_vJI`,
  `validCubicGraph_adj_vCL`, `validCubicGraph_adj_vXOR_clause`, `validCubicGraph_adj_vXOR_cons`.
- `validCubicGraph_isRegular`: `(validCubicGraph φ).induced.IsRegularOfDegree 3`.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Complexity Cslib.Logic.PL

/-! ### Fast edge-endpoint classifiers -/

private theorem adj_iff_mem_edges {φ : CNF ℕ} {u v : ℕ} :
    (validCubicGraph φ).toSimpleGraph.Adj u v ↔
      u ≠ v ∧ ((u, v) ∈ validCubicEdges φ ∨ (v, u) ∈ validCubicEdges φ) :=
  Graph.toSimpleGraph_adj

/-- Local edge list of the 18-vertex 3-regular XOR gadget. -/
private def xorLocalEdges : List (ℕ × ℕ) :=
  [(0, 6), (7, 1), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9),
   (2, 10), (11, 3), (10, 12), (10, 13), (11, 12), (11, 13), (12, 13),
   (4, 14), (15, 5), (14, 16), (14, 17), (15, 16), (15, 17), (16, 17),
   (1, 2), (3, 4), (5, 2), (3, 0)]

private theorem xorEdges_eq_map (xid : ℕ) :
    xorEdges xid = xorLocalEdges.map fun p ↦ (vXOR xid p.1, vXOR xid p.2) := by
  rfl

private theorem mem_xorEdges_iff_local {xid x y : ℕ} :
    (x, y) ∈ xorEdges xid ↔
      ∃ l1 l2 : ℕ, l1 < 18 ∧ l2 < 18 ∧ x = vXOR xid l1 ∧ y = vXOR xid l2 ∧
        (l1, l2) ∈ xorLocalEdges := by
  rw [xorEdges_eq_map, List.mem_map]
  constructor
  · rintro ⟨⟨l1, l2⟩, hmem, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    have hb : ∀ p ∈ xorLocalEdges, p.1 < 18 ∧ p.2 < 18 := by decide
    exact ⟨l1, l2, (hb _ hmem).1, (hb _ hmem).2, rfl, rfl, hmem⟩
  · rintro ⟨l1, l2, _, _, rfl, rfl, hmem⟩
    exact ⟨(l1, l2), hmem, rfl⟩

private theorem mem_xorEdges_endpoints {xid x y : ℕ} (h : (x, y) ∈ xorEdges xid) :
    (∃ l1 < 18, x = vXOR xid l1) ∧ (∃ l2 < 18, y = vXOR xid l2) := by
  obtain ⟨l1, l2, hl1, hl2, rfl, rfl, _⟩ := mem_xorEdges_iff_local.1 h
  exact ⟨⟨l1, hl1, rfl⟩, ⟨l2, hl2, rfl⟩⟩

private theorem mem_clauseBlockEdges_ge10 {ci x y : ℕ} (h : (x, y) ∈ clauseBlockEdges ci) :
    10 ≤ x ∧ 10 ≤ y := by
  rcases mem_clauseBlockEdges_iff.1 h with hplain | ⟨si, _, hslot⟩
  · rcases hplain with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨vCL_ge_ten _ _, vCL_ge_ten _ _⟩
  · rcases hslot with hxor | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ := mem_xorEdges_endpoints hxor
      exact ⟨vXOR_ge_ten _ _, vXOR_ge_ten _ _⟩
    · exact ⟨clausePortVert_ge_ten _ _, vXOR_ge_ten _ _⟩
    · exact ⟨vXOR_ge_ten _ _, vCL_ge_ten _ _⟩

private theorem mem_pearlBlockEdges_lt10 {q : PearlDesc} {p x y : ℕ}
    (h : (x, y) ∈ pearlBlockEdges (q, p)) (hlt : x < 10 ∨ y < 10) :
    p = 0 ∧ x = vS ∧ y = vJO 0 := by
  rcases mem_pearlBlockEdges_iff.1 h with
    ⟨rfl, rfl⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, rfl, rfl⟩
  · by_cases hp : p = 0
    · subst hp; exact ⟨rfl, rfl, rfl⟩
    · simp only [hp, ↓reduceIte] at hlt
      rcases hlt with h1 | h2
      · have := vJI_ge_ten (p - 1); omega
      · have := vJO_ge_ten p; omega
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hlt with h1 | h2
      · have := vJO_ge_ten p; omega
      · have := vXOR_ge_ten (consXorId (p - 1)) 0; omega
    · rcases hlt with h1 | h2
      · have := vXOR_ge_ten (consXorId (p - 1)) 5; omega
      · have := vXOR_ge_ten (clauseXorId q.1.1 q.1.2) 0; omega
    · rcases hlt with h1 | h2
      · have := vXOR_ge_ten (clauseXorId q.1.1 q.1.2) 5; omega
      · have := vJI_ge_ten p; omega
  · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hlt with h1 | h2
      · have := vJO_ge_ten p; omega
      · have := vXOR_ge_ten (clauseXorId q.1.1 q.1.2) 0; omega
    · rcases hlt with h1 | h2
      · have := vXOR_ge_ten (clauseXorId q.1.1 q.1.2) 5; omega
      · have := vJI_ge_ten p; omega
  · rcases h4 with hxor | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨⟨l1, _, rfl⟩, ⟨l2, _, rfl⟩⟩ := mem_xorEdges_endpoints hxor
      rcases hlt with h1 | h2
      · have := vXOR_ge_ten (consXorId p) l1; omega
      · have := vXOR_ge_ten (consXorId p) l2; omega
    · rcases hlt with h1 | h2
      · have := vJO_ge_ten p; omega
      · have := vXOR_ge_ten (consXorId p) 4; omega
    · rcases hlt with h1 | h2
      · have := vXOR_ge_ten (consXorId p) 1; omega
      · have := vJI_ge_ten p; omega
  · rcases hlt with h1 | h2
    · have := vJO_ge_ten p; omega
    · have := vJI_ge_ten p; omega

private theorem mem_clauseBlockEdges_mod4 {ci x y : ℕ} (h : (x, y) ∈ clauseBlockEdges ci) :
    ((x - 10) % 4 = 2 ∨ (x - 10) % 4 = 3) ∧
    ((y - 10) % 4 = 2 ∨ (y - 10) % 4 = 3) := by
  rcases mem_clauseBlockEdges_iff.1 h with hplain | ⟨si, _, hslot⟩
  · rcases hplain with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨Or.inl (vCL_mod4 _ _), Or.inl (vCL_mod4 _ _)⟩
  · rcases hslot with hxor | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ := mem_xorEdges_endpoints hxor
      exact ⟨Or.inr (vXOR_mod4 _ _), Or.inr (vXOR_mod4 _ _)⟩
    · exact ⟨Or.inl (clausePortVert_mod4 _ _), Or.inr (vXOR_mod4 _ _)⟩
    · exact ⟨Or.inr (vXOR_mod4 _ _), Or.inl (vCL_mod4 _ _)⟩

private theorem mem_pearlBlockEdges_ne_vCL {q : PearlDesc} {p x y ci r : ℕ}
    (h : (x, y) ∈ pearlBlockEdges (q, p)) : x ≠ vCL ci r ∧ y ≠ vCL ci r := by
  rcases mem_pearlBlockEdges_iff.1 h with
    ⟨rfl, rfl⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, rfl, rfl⟩
  · split_ifs
    · exact ⟨vS_ne_vCL _ _, vJO_ne_vCL _ _ _⟩
    · exact ⟨vJI_ne_vCL _ _ _, vJO_ne_vCL _ _ _⟩
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨vJO_ne_vCL _ _ _, (vCL_ne_vXOR _ _ _ _).symm⟩
    · exact ⟨(vCL_ne_vXOR _ _ _ _).symm, (vCL_ne_vXOR _ _ _ _).symm⟩
    · exact ⟨(vCL_ne_vXOR _ _ _ _).symm, vJI_ne_vCL _ _ _⟩
  · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨vJO_ne_vCL _ _ _, (vCL_ne_vXOR _ _ _ _).symm⟩
    · exact ⟨(vCL_ne_vXOR _ _ _ _).symm, vJI_ne_vCL _ _ _⟩
  · rcases h4 with hxor | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩ := mem_xorEdges_endpoints hxor
      exact ⟨(vCL_ne_vXOR _ _ _ _).symm, (vCL_ne_vXOR _ _ _ _).symm⟩
    · exact ⟨vJO_ne_vCL _ _ _, (vCL_ne_vXOR _ _ _ _).symm⟩
    · exact ⟨(vCL_ne_vXOR _ _ _ _).symm, vJI_ne_vCL _ _ _⟩
  · exact ⟨vJO_ne_vCL _ _ _, vJI_ne_vCL _ _ _⟩

/-! ### Exact 3-neighbor characterizations for every vertex class -/

theorem validCubicGraph_adj_vS {φ : CNF ℕ} (hWF : WellFormedPos3 φ) (w : ℕ) :
    (validCubicGraph φ).toSimpleGraph.Adj vS w ↔ w = vCapS 0 ∨ w = vCapS 1 ∨ w = vJO 0 := by
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · rcases mem_cap5S_vS_iff.1 (Or.inl h1) with rfl | rfl <;> simp
      · have := (mem_cap5T_bounds h2).1; have := vS_lt_five; omega
      · have := (mem_clauseBlockEdges_ge10 h3).1; have := vS_lt_ten; omega
      · obtain ⟨_, _, rfl⟩ := mem_pearlBlockEdges_lt10 h4 (Or.inl vS_lt_ten)
        exact Or.inr (Or.inr rfl)
      · exact absurd (Prod.mk.inj h5).1 (vS_ne_vJI _)
      · exact absurd (Prod.mk.inj h6).1 (vS_ne_vCL _ _)
      · exact absurd (Prod.mk.inj h7).1 (vS_ne_vCL _ _)
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · rcases mem_cap5S_vS_iff.1 (Or.inr h1) with rfl | rfl <;> simp
      · have := (mem_cap5T_bounds h2).2.2.1; have := vS_lt_five; omega
      · have := (mem_clauseBlockEdges_ge10 h3).2; have := vS_lt_ten; omega
      · obtain ⟨_, _, hy⟩ := mem_pearlBlockEdges_lt10 h4 (Or.inr vS_lt_ten)
        exact absurd hy (vS_ne_vJO _)
      · exact absurd (Prod.mk.inj h5).2 (vS_ne_vCL _ _)
      · exact absurd (Prod.mk.inj h6).2 (vS_ne_vCL _ _)
      · exact absurd (Prod.mk.inj h7).2 vS_ne_vT
  · rintro (rfl | rfl | rfl)
    · exact ⟨vS_ne_vCapS 0, Or.inl (mem_validCubicEdges_iff.2 (Or.inl (mem_cap5Edges_iff.2
        (Or.inl rfl))))⟩
    · exact ⟨vS_ne_vCapS 1, Or.inl (mem_validCubicEdges_iff.2 (Or.inl (mem_cap5Edges_iff.2
        (Or.inr (Or.inl rfl)))))⟩
    · exact ⟨vS_ne_vJO 0, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨0, pearlList_length_pos hWF,
          mem_pearlBlockEdges_iff.2 (Or.inl ⟨rfl, rfl⟩)⟩)))))⟩

theorem validCubicGraph_adj_vCapS {φ : CNF ℕ} {r : ℕ} (hr : r < 4) (w : ℕ) :
    (validCubicGraph φ).toSimpleGraph.Adj (vCapS r) w ↔
      (r = 0 ∧ (w = vS ∨ w = vCapS 2 ∨ w = vCapS 3)) ∨
      (r = 1 ∧ (w = vS ∨ w = vCapS 2 ∨ w = vCapS 3)) ∨
      (r = 2 ∧ (w = vCapS 0 ∨ w = vCapS 1 ∨ w = vCapS 3)) ∨
      (r = 3 ∧ (w = vCapS 0 ∨ w = vCapS 1 ∨ w = vCapS 2)) := by
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · exact (mem_cap5S_vCapS_iff hr).1 (Or.inl h1)
      · have := (mem_cap5T_bounds h2).1; have := vCapS_lt_five hr; omega
      · have := (mem_clauseBlockEdges_ge10 h3).1; have := vCapS_lt_ten hr; omega
      · obtain ⟨_, hx, _⟩ := mem_pearlBlockEdges_lt10 h4 (Or.inl (vCapS_lt_ten hr))
        exact absurd hx.symm (vS_ne_vCapS r)
      · exact absurd (Prod.mk.inj h5).1 (vCapS_ne_vJI hr _)
      · exact absurd (Prod.mk.inj h6).1 (vCapS_ne_vCL hr _ _)
      · exact absurd (Prod.mk.inj h7).1 (vCapS_ne_vCL hr _ _)
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · exact (mem_cap5S_vCapS_iff hr).1 (Or.inr h1)
      · have := (mem_cap5T_bounds h2).2.2.1; have := vCapS_lt_five hr; omega
      · have := (mem_clauseBlockEdges_ge10 h3).2; have := vCapS_lt_ten hr; omega
      · obtain ⟨_, _, hy⟩ := mem_pearlBlockEdges_lt10 h4 (Or.inr (vCapS_lt_ten hr))
        exact absurd hy (vCapS_ne_vJO hr _)
      · exact absurd (Prod.mk.inj h5).2 (vCapS_ne_vCL hr _ _)
      · exact absurd (Prod.mk.inj h6).2 (vCapS_ne_vCL hr _ _)
      · exact absurd (Prod.mk.inj h7).2 (vCapS_ne_vT hr)
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
            ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩)
    all_goals refine ⟨by first | exact (vS_ne_vCapS _).symm | exact vCapS_ne_of_ne (by omega), ?_⟩
    all_goals first
      | exact Or.inl (mem_validCubicEdges_iff.2 (Or.inl (by decide)))
      | exact Or.inr (mem_validCubicEdges_iff.2 (Or.inl (by decide)))

theorem validCubicGraph_adj_vT {φ : CNF ℕ} (w : ℕ) :
    (validCubicGraph φ).toSimpleGraph.Adj vT w ↔
      w = vCapT 0 ∨ w = vCapT 1 ∨ w = vCL (φ.length - 1) 5 := by
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).1; have := vT_ge_five; omega
      · rcases mem_cap5T_vT_iff.1 (Or.inl h2) with rfl | rfl <;> simp
      · have := (mem_clauseBlockEdges_ge10 h3).1; have := vT_lt_ten; omega
      · obtain ⟨_, hx, _⟩ := mem_pearlBlockEdges_lt10 h4 (Or.inl vT_lt_ten)
        exact absurd hx.symm vS_ne_vT
      · exact absurd (Prod.mk.inj h5).1 (vT_ne_vJI _)
      · exact absurd (Prod.mk.inj h6).1 (vT_ne_vCL _ _)
      · exact absurd (Prod.mk.inj h7).1 (vT_ne_vCL _ _)
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).2; have := vT_ge_five; omega
      · rcases mem_cap5T_vT_iff.1 (Or.inr h2) with rfl | rfl <;> simp
      · have := (mem_clauseBlockEdges_ge10 h3).2; have := vT_lt_ten; omega
      · obtain ⟨_, _, hy⟩ := mem_pearlBlockEdges_lt10 h4 (Or.inr vT_lt_ten)
        exact absurd hy (vT_ne_vJO _)
      · exact absurd (Prod.mk.inj h5).2 (vT_ne_vCL _ _)
      · exact absurd (Prod.mk.inj h6).2 (vT_ne_vCL _ _)
      · exact Or.inr (Or.inr (Prod.mk.inj h7).1)
  · rintro (rfl | rfl | rfl)
    · exact ⟨vT_ne_vCapT 0, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inl (by decide))))⟩
    · exact ⟨vT_ne_vCapT 1, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inl (by decide))))⟩
    · exact ⟨vT_ne_vCL _ _, Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))⟩

theorem validCubicGraph_adj_vCapT {φ : CNF ℕ} {r : ℕ} (hr : r < 4) (w : ℕ) :
    (validCubicGraph φ).toSimpleGraph.Adj (vCapT r) w ↔
      (r = 0 ∧ (w = vT ∨ w = vCapT 2 ∨ w = vCapT 3)) ∨
      (r = 1 ∧ (w = vT ∨ w = vCapT 2 ∨ w = vCapT 3)) ∨
      (r = 2 ∧ (w = vCapT 0 ∨ w = vCapT 1 ∨ w = vCapT 3)) ∨
      (r = 3 ∧ (w = vCapT 0 ∨ w = vCapT 1 ∨ w = vCapT 2)) := by
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).1; have := vCapT_ge_six r; omega
      · exact (mem_cap5T_vCapT_iff hr).1 (Or.inl h2)
      · have := (mem_clauseBlockEdges_ge10 h3).1; have := vCapT_lt_ten hr; omega
      · obtain ⟨_, hx, _⟩ := mem_pearlBlockEdges_lt10 h4 (Or.inl (vCapT_lt_ten hr))
        exact absurd hx.symm (vS_ne_vCapT r)
      · exact absurd (Prod.mk.inj h5).1 (vCapT_ne_vJI hr _)
      · exact absurd (Prod.mk.inj h6).1 (vCapT_ne_vCL hr _ _)
      · exact absurd (Prod.mk.inj h7).1 (vCapT_ne_vCL hr _ _)
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).2; have := vCapT_ge_six r; omega
      · exact (mem_cap5T_vCapT_iff hr).1 (Or.inr h2)
      · have := (mem_clauseBlockEdges_ge10 h3).2; have := vCapT_lt_ten hr; omega
      · obtain ⟨_, _, hy⟩ := mem_pearlBlockEdges_lt10 h4 (Or.inr (vCapT_lt_ten hr))
        exact absurd hy (vCapT_ne_vJO hr _)
      · exact absurd (Prod.mk.inj h5).2 (vCapT_ne_vCL hr _ _)
      · exact absurd (Prod.mk.inj h6).2 (vCapT_ne_vCL hr _ _)
      · exact absurd (Prod.mk.inj h7).2 (vT_ne_vCapT r).symm
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
            ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩)
    all_goals refine ⟨by first | exact (vT_ne_vCapT _).symm | exact vCapT_ne_of_ne (by omega), ?_⟩
    all_goals first
      | exact Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inl (by decide))))
      | exact Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inl (by decide))))

theorem validCubicGraph_adj_vJO {φ : CNF ℕ} {p : ℕ} (hp : p < (pearlList φ).length) (w : ℕ) :
    let q := (pearlList φ)[p]'hp
    (validCubicGraph φ).toSimpleGraph.Adj (vJO p) w ↔
      w = (if p = 0 then vS else vJI (p - 1)) ∨
      w = (if q.2.1 then vXOR (consXorId (p - 1)) 0 else vXOR (clauseXorId q.1.1 q.1.2) 0) ∨
      w = (if q.2.2 then vXOR (consXorId p) 4 else vJI p) := by
  intro q
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨p', hp', h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).1; have := vJO_ge_ten p; omega
      · have := (mem_cap5T_bounds h2).2.1; have := vJO_ge_ten p; omega
      · have := (mem_clauseBlockEdges_mod4 h3).1; have := vJO_mod4 p; omega
      · rcases mem_pearlBlockEdges_iff.1 h4 with
          ⟨hx, _⟩ | ⟨hprev, h2⟩ | ⟨hprev, h2⟩ | ⟨hnext, h2⟩ | ⟨hnext, hx, rfl⟩
        · split_ifs at hx
          · exact absurd hx (vS_ne_vJO p).symm
          · exact absurd hx (vJO_ne_vJI p _)
        · rcases h2 with ⟨hx, rfl⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
          · obtain rfl : p = p' := vJO_inj hx
            exact Or.inr (Or.inl (by simp [q, hprev]))
          · exact absurd hx (vJO_ne_vXOR _ _ _)
          · exact absurd hx (vJO_ne_vXOR _ _ _)
        · rcases h2 with ⟨hx, rfl⟩ | ⟨hx, _⟩
          · obtain rfl : p = p' := vJO_inj hx
            exact Or.inr (Or.inl (by simp [q, hprev]))
          · exact absurd hx (vJO_ne_vXOR _ _ _)
        · rcases h2 with hxor | ⟨hx, rfl⟩ | ⟨hx, _⟩
          · obtain ⟨⟨_, _, hx⟩, _⟩ := mem_xorEdges_endpoints hxor
            exact absurd hx (vJO_ne_vXOR _ _ _)
          · obtain rfl : p = p' := vJO_inj hx
            exact Or.inr (Or.inr (by simp [q, hnext]))
          · exact absurd hx (vJO_ne_vXOR _ _ _)
        · obtain rfl : p = p' := vJO_inj hx
          exact Or.inr (Or.inr (by simp [q, hnext]))
      · exact absurd (Prod.mk.inj h5).1 (vJO_ne_vJI _ _)
      · exact absurd (Prod.mk.inj h6).1 (vJO_ne_vCL _ _ _)
      · exact absurd (Prod.mk.inj h7).1 (vJO_ne_vCL _ _ _)
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨p', hp', h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).2; have := vJO_ge_ten p; omega
      · have := (mem_cap5T_bounds h2).2.2.2; have := vJO_ge_ten p; omega
      · have := (mem_clauseBlockEdges_mod4 h3).2; have := vJO_mod4 p; omega
      · rcases mem_pearlBlockEdges_iff.1 h4 with
          ⟨rfl, hy⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, hy⟩
        · obtain rfl : p = p' := vJO_inj hy
          exact Or.inl rfl
        · rcases h2 with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
          · exact absurd hy (vJO_ne_vXOR _ _ _)
          · exact absurd hy (vJO_ne_vXOR _ _ _)
          · exact absurd hy (vJO_ne_vJI _ _)
        · rcases h2 with ⟨_, hy⟩ | ⟨_, hy⟩
          · exact absurd hy (vJO_ne_vXOR _ _ _)
          · exact absurd hy (vJO_ne_vJI _ _)
        · rcases h2 with hxor | ⟨_, hy⟩ | ⟨_, hy⟩
          · obtain ⟨_, ⟨_, _, hy⟩⟩ := mem_xorEdges_endpoints hxor
            exact absurd hy (vJO_ne_vXOR _ _ _)
          · exact absurd hy (vJO_ne_vXOR _ _ _)
          · exact absurd hy (vJO_ne_vJI _ _)
        · exact absurd hy (vJO_ne_vJI _ _)
      · exact absurd (Prod.mk.inj h5).2 (vJO_ne_vCL _ _ _)
      · exact absurd (Prod.mk.inj h6).2 (vJO_ne_vCL _ _ _)
      · exact absurd (Prod.mk.inj h7).2 (vT_ne_vJO p).symm
  · rintro (rfl | rfl | rfl)
    · refine ⟨by split_ifs <;> first | exact (vS_ne_vJO _).symm | exact vJO_ne_vJI _ _,
        Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp,
          mem_pearlBlockEdges_iff.2 (Or.inl ⟨rfl, rfl⟩)⟩)))))⟩
    · refine ⟨by split_ifs <;> exact vJO_ne_vXOR _ _ _,
        Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, ?_⟩)))))⟩
      cases hq1 : q.2.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mem_pearlBlockEdges_iff.2 (Or.inr (Or.inr (Or.inl ⟨hq1, Or.inl ⟨rfl, rfl⟩⟩)))
      · simp only [↓reduceIte]
        exact mem_pearlBlockEdges_iff.2 (Or.inr (Or.inl ⟨hq1, Or.inl ⟨rfl, rfl⟩⟩))
    · refine ⟨by split_ifs <;> first | exact vJO_ne_vXOR _ _ _ | exact vJO_ne_vJI _ _,
        Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, ?_⟩)))))⟩
      cases hq2 : q.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mem_pearlBlockEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq2, rfl, rfl⟩))))
      · simp only [↓reduceIte]
        exact mem_pearlBlockEdges_iff.2
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))

theorem validCubicGraph_adj_vJI {φ : CNF ℕ} {p : ℕ} (hp : p < (pearlList φ).length) (w : ℕ) :
    let q := (pearlList φ)[p]'hp
    (validCubicGraph φ).toSimpleGraph.Adj (vJI p) w ↔
      w = (if p + 1 < (pearlList φ).length then vJO (p + 1) else vCL 0 0) ∨
      w = vXOR (clauseXorId q.1.1 q.1.2) 5 ∨
      w = (if q.2.2 then vXOR (consXorId p) 1 else vJO p) := by
  intro q
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨p', hp', h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).1; have := vJI_ge_ten p; omega
      · have := (mem_cap5T_bounds h2).2.1; have := vJI_ge_ten p; omega
      · have := (mem_clauseBlockEdges_mod4 h3).1; have := vJI_mod4 p; omega
      · rcases mem_pearlBlockEdges_iff.1 h4 with
          ⟨hx, rfl⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, hx, _⟩
        · by_cases hp'0 : p' = 0
          · simp only [hp'0, ↓reduceIte] at hx; exact absurd hx.symm (vS_ne_vJI p)
          · simp only [hp'0, ↓reduceIte] at hx
            have hp_eq : p = p' - 1 := vJI_inj hx
            have hp1 : p' = p + 1 := by omega
            subst hp1
            exact Or.inl (by simp [hp'])
        · rcases h2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩
          · exact absurd hx.symm (vJO_ne_vJI _ _)
          · exact absurd hx (vJI_ne_vXOR _ _ _)
          · exact absurd hx (vJI_ne_vXOR _ _ _)
        · rcases h2 with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact absurd hx.symm (vJO_ne_vJI _ _)
          · exact absurd hx (vJI_ne_vXOR _ _ _)
        · rcases h2 with hxor | ⟨hx, _⟩ | ⟨hx, _⟩
          · obtain ⟨⟨_, _, hx⟩, _⟩ := mem_xorEdges_endpoints hxor
            exact absurd hx (vJI_ne_vXOR _ _ _)
          · exact absurd hx.symm (vJO_ne_vJI _ _)
          · exact absurd hx (vJI_ne_vXOR _ _ _)
        · exact absurd hx.symm (vJO_ne_vJI _ _)
      · obtain ⟨hx, rfl⟩ := Prod.mk.inj h5
        have hp_last : p = (pearlList φ).length - 1 := vJI_inj hx
        exact Or.inl (by simp [show ¬(p + 1 < (pearlList φ).length) by omega])
      · exact absurd (Prod.mk.inj h6).1 (vJI_ne_vCL _ _ _)
      · exact absurd (Prod.mk.inj h7).1 (vJI_ne_vCL _ _ _)
    · rcases h with h1 | h2 | ⟨_, _, h3⟩ | ⟨p', hp', h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).2; have := vJI_ge_ten p; omega
      · have := (mem_cap5T_bounds h2).2.2.2; have := vJI_ge_ten p; omega
      · have := (mem_clauseBlockEdges_mod4 h3).2; have := vJI_mod4 p; omega
      · rcases mem_pearlBlockEdges_iff.1 h4 with
          ⟨_, hy⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨hnext, h2⟩ | ⟨hnext, rfl, hy⟩
        · exact absurd hy.symm (vJO_ne_vJI _ _)
        · rcases h2 with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨rfl, hy⟩
          · exact absurd hy (vJI_ne_vXOR _ _ _)
          · exact absurd hy (vJI_ne_vXOR _ _ _)
          · obtain rfl : p = p' := vJI_inj hy
            exact Or.inr (Or.inl rfl)
        · rcases h2 with ⟨_, hy⟩ | ⟨rfl, hy⟩
          · exact absurd hy (vJI_ne_vXOR _ _ _)
          · obtain rfl : p = p' := vJI_inj hy
            exact Or.inr (Or.inl rfl)
        · rcases h2 with hxor | ⟨_, hy⟩ | ⟨rfl, hy⟩
          · obtain ⟨_, ⟨_, _, hy⟩⟩ := mem_xorEdges_endpoints hxor
            exact absurd hy (vJI_ne_vXOR _ _ _)
          · exact absurd hy (vJI_ne_vXOR _ _ _)
          · obtain rfl : p = p' := vJI_inj hy
            exact Or.inr (Or.inr (by simp [q, hnext]))
        · obtain rfl : p = p' := vJI_inj hy
          exact Or.inr (Or.inr (by simp [q, hnext]))
      · exact absurd (Prod.mk.inj h5).2 (vJI_ne_vCL _ _ _)
      · exact absurd (Prod.mk.inj h6).2 (vJI_ne_vCL _ _ _)
      · exact absurd (Prod.mk.inj h7).2 (vT_ne_vJI p).symm
  · rintro (rfl | rfl | rfl)
    · by_cases hp1 : p + 1 < (pearlList φ).length
      · simp only [hp1, ↓reduceIte]
        exact ⟨(vJO_ne_vJI _ _).symm,
          Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p + 1, hp1,
            mem_pearlBlockEdges_iff.2 (Or.inl ⟨by simp, rfl⟩)⟩)))))⟩
      · simp only [hp1, ↓reduceIte]
        have hp_last : p = (pearlList φ).length - 1 := by omega
        refine ⟨vJI_ne_vCL _ _ _,
          Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))⟩
        rw [hp_last]
    · refine ⟨vJI_ne_vXOR _ _ _,
        Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, ?_⟩)))))⟩
      cases hq1 : q.2.1
      · exact mem_pearlBlockEdges_iff.2 (Or.inr (Or.inr (Or.inl ⟨hq1, Or.inr ⟨rfl, rfl⟩⟩)))
      · exact mem_pearlBlockEdges_iff.2 (Or.inr (Or.inl ⟨hq1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))
    · refine ⟨by split_ifs <;> first | exact vJI_ne_vXOR _ _ _ | exact (vJO_ne_vJI _ _).symm,
        Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, ?_⟩)))))⟩
      cases hq2 : q.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact mem_pearlBlockEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hq2, rfl, rfl⟩))))
      · simp only [↓reduceIte]
        exact mem_pearlBlockEdges_iff.2
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))))

theorem validCubicGraph_adj_vCL {φ : CNF ℕ} (hWF : WellFormedPos3 φ)
    {ci r : ℕ} (hci : ci < φ.length) (hr : r < 6) (w : ℕ) :
    (validCubicGraph φ).toSimpleGraph.Adj (vCL ci r) w ↔
      (r = 0 ∧ (w = (if ci = 0 then vJI ((pearlList φ).length - 1) else vCL (ci - 1) 5) ∨
                w = vCL ci 1 ∨ w = vXOR (clauseXorId ci 0) 4)) ∨
      (r = 1 ∧ (w = vCL ci 0 ∨ w = vCL ci 2 ∨ w = vCL ci 3)) ∨
      (r = 2 ∧ (w = vCL ci 1 ∨ w = vCL ci 5 ∨ w = vXOR (clauseXorId ci 1) 4)) ∨
      (r = 3 ∧ (w = vCL ci 1 ∨ w = vCL ci 5 ∨ w = vXOR (clauseXorId ci 2) 4)) ∨
      (r = 4 ∧ (w = vXOR (clauseXorId ci 0) 1 ∨ w = vXOR (clauseXorId ci 1) 1 ∨
                w = vXOR (clauseXorId ci 2) 1)) ∨
      (r = 5 ∧ (w = vCL ci 2 ∨ w = vCL ci 3 ∨
                w = (if ci + 1 < φ.length then vCL (ci + 1) 0 else vT))) := by
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨ci', _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨ci', hci', h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).1; have := vCL_ge_ten ci r; omega
      · have := (mem_cap5T_bounds h2).2.1; have := vCL_ge_ten ci r; omega
      · rcases mem_clauseBlockEdges_iff.1 h3 with hplain | ⟨si, hsi, hslot⟩
        · rcases hplain with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩ | ⟨hx, rfl⟩
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx; simp
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx; simp
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx; simp
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx; simp
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx; simp
        · rcases hslot with hxor | ⟨hx, rfl⟩ | ⟨hx, _⟩
          · obtain ⟨⟨_, _, hx⟩, _⟩ := mem_xorEdges_endpoints hxor
            exact absurd hx (vCL_ne_vXOR _ _ _ _)
          · have hsi3 : si = 0 ∨ si = 1 ∨ si = 2 := by omega
            rcases hsi3 with rfl | rfl | rfl
            · rw [clausePortVert_zero] at hx; obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx; simp
            · rw [clausePortVert_one] at hx; obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx; simp
            · rw [clausePortVert_two] at hx; obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx; simp
          · exact absurd hx (vCL_ne_vXOR _ _ _ _)
      · exact absurd rfl (mem_pearlBlockEdges_ne_vCL h4).1
      · exact absurd (Prod.mk.inj h5).1.symm (vJI_ne_vCL _ _ _)
      · obtain ⟨hx, rfl⟩ := Prod.mk.inj h6
        obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx
        have hlt : ci + 1 < φ.length := by omega
        simp [hlt]
      · obtain ⟨hx, rfl⟩ := Prod.mk.inj h7
        obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hx
        have hnotlt : ¬(φ.length - 1 + 1 < φ.length) := by have := hWF.length_pos; omega
        simp [hnotlt]
    · rcases h with h1 | h2 | ⟨ci', _, h3⟩ | ⟨_, _, h4⟩ | h5 | ⟨ci', hci', h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).2; have := vCL_ge_ten ci r; omega
      · have := (mem_cap5T_bounds h2).2.2.2; have := vCL_ge_ten ci r; omega
      · rcases mem_clauseBlockEdges_iff.1 h3 with hplain | ⟨si, hsi, hslot⟩
        · rcases hplain with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | ⟨rfl, hy⟩
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hy; simp
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hy; simp
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hy; simp
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hy; simp
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hy; simp
        · rcases hslot with hxor | ⟨_, hy⟩ | ⟨rfl, hy⟩
          · obtain ⟨_, ⟨_, _, hy⟩⟩ := mem_xorEdges_endpoints hxor
            exact absurd hy (vCL_ne_vXOR _ _ _ _)
          · exact absurd hy (vCL_ne_vXOR _ _ _ _)
          · obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hy
            have hsi3 : si = 0 ∨ si = 1 ∨ si = 2 := by omega
            rcases hsi3 with rfl | rfl | rfl <;> simp
      · exact absurd rfl (mem_pearlBlockEdges_ne_vCL h4).2
      · obtain ⟨rfl, hy⟩ := Prod.mk.inj h5
        obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hy; simp
      · obtain ⟨rfl, hy⟩ := Prod.mk.inj h6
        obtain ⟨rfl, rfl⟩ := vCL_inj hr (by omega) hy; simp
      · exact absurd (Prod.mk.inj h7).2.symm (vT_ne_vCL _ _)
  · rintro (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
            ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
            ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩)
    · by_cases hci0 : ci = 0
      · subst hci0
        exact ⟨(vJI_ne_vCL _ _ _).symm, Or.inr (mem_validCubicEdges_iff.2 (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))⟩
      · simp only [hci0, ↓reduceIte]
        refine ⟨fun h ↦ by have := (vCL_inj (by omega) (by omega) h).2; omega,
          Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ci - 1, by omega, ?_⟩)))))))⟩
        have : ci - 1 + 1 = ci := by omega
        simp [this]
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2 (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩))))⟩
    · exact ⟨vCL_ne_vXOR _ _ _ _, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inr ⟨0, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2 (Or.inl (Or.inl ⟨rfl, rfl⟩))⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2 (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2 (Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩))))⟩
    · exact ⟨vCL_ne_vXOR _ _ _ _, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inr ⟨1, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩))))⟩
    · exact ⟨vCL_ne_vXOR _ _ _ _, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inr ⟨2, by omega, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩))))⟩
    · exact ⟨vCL_ne_vXOR _ _ _ _, Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inr ⟨0, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)⟩))))⟩
    · exact ⟨vCL_ne_vXOR _ _ _ _, Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inr ⟨1, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)⟩))))⟩
    · exact ⟨vCL_ne_vXOR _ _ _ _, Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inr ⟨2, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩))))⟩
    · exact ⟨vCL_ne_of_ne_slot (by omega) (by omega) (by omega),
        Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
        (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
          (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩))))⟩
    · by_cases hci1 : ci + 1 < φ.length
      · simp only [hci1, ↓reduceIte]
        exact ⟨fun h ↦ by have := (vCL_inj (by omega) (by omega) h).2; omega,
          Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨ci, by omega, rfl⟩)))))))⟩
      · simp only [hci1, ↓reduceIte]
        have heq : ci = φ.length - 1 := by omega
        exact ⟨(vT_ne_vCL _ _).symm, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (by rw [heq]))))))))⟩

/-- Exact list of internal XOR neighbors of local vertex `loc ∈ {0, …, 17}`. -/
@[expose] def xorIntNeighbors (loc : ℕ) : List ℕ :=
  match loc with
  | 0 => [6, 3]
  | 1 => [7, 2]
  | 2 => [10, 1, 5]
  | 3 => [11, 4, 0]
  | 4 => [14, 3]
  | 5 => [15, 2]
  | 6 => [0, 8, 9]
  | 7 => [1, 8, 9]
  | 8 => [6, 7, 9]
  | 9 => [6, 7, 8]
  | 10 => [2, 12, 13]
  | 11 => [3, 12, 13]
  | 12 => [10, 11, 13]
  | 13 => [10, 11, 12]
  | 14 => [4, 16, 17]
  | 15 => [5, 16, 17]
  | 16 => [14, 15, 17]
  | 17 => [14, 15, 16]
  | _ => []

theorem xorIntNeighbors_0 : xorIntNeighbors 0 = [6, 3] := rfl
theorem xorIntNeighbors_1 : xorIntNeighbors 1 = [7, 2] := rfl
theorem xorIntNeighbors_2 : xorIntNeighbors 2 = [10, 1, 5] := rfl
theorem xorIntNeighbors_3 : xorIntNeighbors 3 = [11, 4, 0] := rfl
theorem xorIntNeighbors_4 : xorIntNeighbors 4 = [14, 3] := rfl
theorem xorIntNeighbors_5 : xorIntNeighbors 5 = [15, 2] := rfl
theorem xorIntNeighbors_6 : xorIntNeighbors 6 = [0, 8, 9] := rfl
theorem xorIntNeighbors_7 : xorIntNeighbors 7 = [1, 8, 9] := rfl
theorem xorIntNeighbors_8 : xorIntNeighbors 8 = [6, 7, 9] := rfl
theorem xorIntNeighbors_9 : xorIntNeighbors 9 = [6, 7, 8] := rfl
theorem xorIntNeighbors_10 : xorIntNeighbors 10 = [2, 12, 13] := rfl
theorem xorIntNeighbors_11 : xorIntNeighbors 11 = [3, 12, 13] := rfl
theorem xorIntNeighbors_12 : xorIntNeighbors 12 = [10, 11, 13] := rfl
theorem xorIntNeighbors_13 : xorIntNeighbors 13 = [10, 11, 12] := rfl
theorem xorIntNeighbors_14 : xorIntNeighbors 14 = [4, 16, 17] := rfl
theorem xorIntNeighbors_15 : xorIntNeighbors 15 = [5, 16, 17] := rfl
theorem xorIntNeighbors_16 : xorIntNeighbors 16 = [14, 15, 17] := rfl
theorem xorIntNeighbors_17 : xorIntNeighbors 17 = [14, 15, 16] := rfl

private theorem xorIntNeighbors_iff {a b : ℕ} (ha : a < 18) (hb : b < 18) :
    b ∈ xorIntNeighbors a ↔ (a, b) ∈ xorLocalEdges ∨ (b, a) ∈ xorLocalEdges := by
  have hfin : ∀ x ∈ List.range 18, ∀ y ∈ List.range 18,
      y ∈ xorIntNeighbors x ↔ (x, y) ∈ xorLocalEdges ∨ (y, x) ∈ xorLocalEdges := by decide
  exact hfin a (List.mem_range.2 ha) b (List.mem_range.2 hb)

private theorem xorIntNeighbors_lt18 {a b : ℕ} (ha : a < 18) (hb : b ∈ xorIntNeighbors a) :
    b < 18 ∧ a ≠ b := by
  have hfin : ∀ x ∈ List.range 18, ∀ y ∈ xorIntNeighbors x, y < 18 ∧ x ≠ y := by decide
  exact hfin a (List.mem_range.2 ha) b hb

private theorem mem_xorEdges_loc_iff {xid loc : ℕ} (hloc : loc < 18) (w : ℕ) :
    ((vXOR xid loc, w) ∈ xorEdges xid ∨ (w, vXOR xid loc) ∈ xorEdges xid) ↔
      ∃ loc2 ∈ xorIntNeighbors loc, w = vXOR xid loc2 := by
  constructor
  · rintro (h | h)
    · obtain ⟨l1, l2, hl1, hl2, hx, rfl, hm⟩ := mem_xorEdges_iff_local.1 h
      obtain ⟨_, rfl⟩ := vXOR_inj hloc hl1 hx
      exact ⟨l2, (xorIntNeighbors_iff hloc hl2).2 (Or.inl hm), rfl⟩
    · obtain ⟨l2, l1, hl2, hl1, rfl, hx, hm⟩ := mem_xorEdges_iff_local.1 h
      obtain ⟨_, rfl⟩ := vXOR_inj hloc hl1 hx
      exact ⟨l2, (xorIntNeighbors_iff hloc hl2).2 (Or.inr hm), rfl⟩
  · rintro ⟨l2, hl2, rfl⟩
    have hl2_lt := (xorIntNeighbors_lt18 hloc hl2).1
    rcases (xorIntNeighbors_iff hloc hl2_lt).1 hl2 with hm | hm
    · exact Or.inl (mem_xorEdges_iff_local.2 ⟨loc, l2, hloc, hl2_lt, rfl, rfl, hm⟩)
    · exact Or.inr (mem_xorEdges_iff_local.2 ⟨l2, loc, hl2_lt, hloc, rfl, rfl, hm⟩)

/-- External neighbor of port `loc ∈ {0, 1, 4, 5}` of a clause-XOR gadget `clauseXorId ci si`,
given its unique pearl index `p`. -/
@[expose] def clauseXorPortExt (φ : CNF ℕ) (ci si p loc : ℕ) (hp : p < (pearlList φ).length) :
    Option ℕ :=
  match loc with
  | 0 => some (if ((pearlList φ)[p]'hp).2.1 then vXOR (consXorId (p - 1)) 5 else vJO p)
  | 1 => some (vCL ci 4)
  | 4 => some (clausePortVert ci si)
  | 5 => some (vJI p)
  | _ => none

theorem clauseXorPortExt_0 (φ : CNF ℕ) (ci si p : ℕ) (hp : p < (pearlList φ).length) :
    clauseXorPortExt φ ci si p 0 hp =
      some (if ((pearlList φ)[p]'hp).2.1 then vXOR (consXorId (p - 1)) 5 else vJO p) := rfl

theorem clauseXorPortExt_eq_some_iff {φ : CNF ℕ} {ci si p loc w : ℕ}
    (hp : p < (pearlList φ).length) :
    clauseXorPortExt φ ci si p loc hp = some w ↔
      (loc = 0 ∧ w = if ((pearlList φ)[p]'hp).2.1 then vXOR (consXorId (p - 1)) 5 else vJO p) ∨
      (loc = 1 ∧ w = vCL ci 4) ∨
      (loc = 4 ∧ w = clausePortVert ci si) ∨
      (loc = 5 ∧ w = vJI p) := by
  unfold clauseXorPortExt
  split <;> (constructor <;> intro h <;> simp_all)

theorem validCubicGraph_adj_vXOR_clause {φ : CNF ℕ}
    {ci si p loc : ℕ} (hci : ci < φ.length) (hsi : si < 3)
    (hp : p < (pearlList φ).length) (hpeq : ((pearlList φ)[p]'hp).1 = (ci, si))
    (hloc : loc < 18) (w : ℕ) :
    (validCubicGraph φ).toSimpleGraph.Adj (vXOR (clauseXorId ci si) loc) w ↔
      (∃ loc2 ∈ xorIntNeighbors loc, w = vXOR (clauseXorId ci si) loc2) ∨
      clauseXorPortExt φ ci si p loc hp = some w := by
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨ci', _, h3⟩ | ⟨p', hp', h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).1; have := vXOR_ge_ten (clauseXorId ci si) loc; omega
      · have := (mem_cap5T_bounds h2).2.1; have := vXOR_ge_ten (clauseXorId ci si) loc; omega
      · rcases mem_clauseBlockEdges_iff.1 h3 with hplain | ⟨si', hsi', hslot⟩
        · rcases hplain with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
            exact absurd hx.symm (vCL_ne_vXOR _ _ _ _)
        · rcases hslot with hxor | ⟨hx, _⟩ | ⟨hx, rfl⟩
          · obtain ⟨⟨l1, hl1, hx⟩, _⟩ := mem_xorEdges_endpoints hxor
            obtain ⟨hxid, _⟩ := vXOR_inj hloc hl1 hx
            rw [hxid] at hxor ⊢
            exact Or.inl ((mem_xorEdges_loc_iff hloc w).1 (Or.inl hxor))
          · exact absurd hx.symm (clausePortVert_ne_vXOR _ _ _ _)
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hx
            obtain ⟨rfl, rfl⟩ := clauseXorId_inj hsi hsi' hxid
            exact Or.inr rfl
      · rcases mem_pearlBlockEdges_iff.1 h4 with
          ⟨hx, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, hx, _⟩
        · split_ifs at hx
          · exact absurd hx.symm (vS_ne_vXOR _ _)
          · exact absurd hx.symm (vJI_ne_vXOR _ _ _)
        · rcases h2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, rfl⟩
          · exact absurd hx.symm (vJO_ne_vXOR _ _ _)
          · exact absurd (vXOR_inj hloc (by omega) hx).1 (clauseXorId_ne_consXorId ci si _)
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hx
            obtain ⟨hc, hs⟩ := clauseXorId_inj hsi (pearlList_slot_lt hp').2 hxid
            obtain rfl : p = p' := pearlList_fst_inj hp hp' (hpeq.trans (Prod.ext hc hs))
            exact Or.inr rfl
        · rcases h2 with ⟨hx, _⟩ | ⟨hx, rfl⟩
          · exact absurd hx.symm (vJO_ne_vXOR _ _ _)
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hx
            obtain ⟨hc, hs⟩ := clauseXorId_inj hsi (pearlList_slot_lt hp').2 hxid
            obtain rfl : p = p' := pearlList_fst_inj hp hp' (hpeq.trans (Prod.ext hc hs))
            exact Or.inr rfl
        · rcases h2 with hxor | ⟨hx, _⟩ | ⟨hx, _⟩
          · obtain ⟨⟨l1, hl1, hx⟩, _⟩ := mem_xorEdges_endpoints hxor
            exact absurd (vXOR_inj hloc hl1 hx).1 (clauseXorId_ne_consXorId ci si _)
          · exact absurd hx.symm (vJO_ne_vXOR _ _ _)
          · exact absurd (vXOR_inj hloc (by omega) hx).1 (clauseXorId_ne_consXorId ci si _)
        · exact absurd hx.symm (vJO_ne_vXOR _ _ _)
      · exact absurd (Prod.mk.inj h5).1.symm (vJI_ne_vXOR _ _ _)
      · exact absurd (Prod.mk.inj h6).1.symm (vCL_ne_vXOR _ _ _ _)
      · exact absurd (Prod.mk.inj h7).1.symm (vCL_ne_vXOR _ _ _ _)
    · rcases h with h1 | h2 | ⟨ci', _, h3⟩ | ⟨p', hp', h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).2; have := vXOR_ge_ten (clauseXorId ci si) loc; omega
      · have := (mem_cap5T_bounds h2).2.2.2; have := vXOR_ge_ten (clauseXorId ci si) loc; omega
      · rcases mem_clauseBlockEdges_iff.1 h3 with hplain | ⟨si', hsi', hslot⟩
        · rcases hplain with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ <;>
            exact absurd hy.symm (vCL_ne_vXOR _ _ _ _)
        · rcases hslot with hxor | ⟨rfl, hy⟩ | ⟨_, hy⟩
          · obtain ⟨_, ⟨l2, hl2, hy⟩⟩ := mem_xorEdges_endpoints hxor
            obtain ⟨hxid, _⟩ := vXOR_inj hloc hl2 hy
            rw [hxid] at hxor ⊢
            exact Or.inl ((mem_xorEdges_loc_iff hloc w).1 (Or.inr hxor))
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hy
            obtain ⟨rfl, rfl⟩ := clauseXorId_inj hsi hsi' hxid
            exact Or.inr rfl
          · exact absurd hy.symm (vCL_ne_vXOR _ _ _ _)
      · rcases mem_pearlBlockEdges_iff.1 h4 with
          ⟨_, hy⟩ | ⟨hprev, h2⟩ | ⟨hprev, h2⟩ | ⟨_, h2⟩ | ⟨_, _, hy⟩
        · exact absurd hy.symm (vJO_ne_vXOR _ _ _)
        · rcases h2 with ⟨_, hy⟩ | ⟨rfl, hy⟩ | ⟨_, hy⟩
          · exact absurd (vXOR_inj hloc (by omega) hy).1 (clauseXorId_ne_consXorId ci si _)
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hy
            obtain ⟨hc, hs⟩ := clauseXorId_inj hsi (pearlList_slot_lt hp').2 hxid
            obtain rfl : p = p' := pearlList_fst_inj hp hp' (hpeq.trans (Prod.ext hc hs))
            exact Or.inr (by simp [clauseXorPortExt, hprev])
          · exact absurd hy.symm (vJI_ne_vXOR _ _ _)
        · rcases h2 with ⟨rfl, hy⟩ | ⟨_, hy⟩
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hy
            obtain ⟨hc, hs⟩ := clauseXorId_inj hsi (pearlList_slot_lt hp').2 hxid
            obtain rfl : p = p' := pearlList_fst_inj hp hp' (hpeq.trans (Prod.ext hc hs))
            exact Or.inr (by simp [clauseXorPortExt, hprev])
          · exact absurd hy.symm (vJI_ne_vXOR _ _ _)
        · rcases h2 with hxor | ⟨_, hy⟩ | ⟨_, hy⟩
          · obtain ⟨_, ⟨l2, hl2, hy⟩⟩ := mem_xorEdges_endpoints hxor
            exact absurd (vXOR_inj hloc hl2 hy).1 (clauseXorId_ne_consXorId ci si _)
          · exact absurd (vXOR_inj hloc (by omega) hy).1 (clauseXorId_ne_consXorId ci si _)
          · exact absurd hy.symm (vJI_ne_vXOR _ _ _)
        · exact absurd hy.symm (vJI_ne_vXOR _ _ _)
      · exact absurd (Prod.mk.inj h5).2.symm (vCL_ne_vXOR _ _ _ _)
      · exact absurd (Prod.mk.inj h6).2.symm (vCL_ne_vXOR _ _ _ _)
      · exact absurd (Prod.mk.inj h7).2.symm (vT_ne_vXOR _ _)
  · rintro (⟨l2, hl2, rfl⟩ | hext)
    · obtain ⟨hl2_lt, hne_loc⟩ := xorIntNeighbors_lt18 hloc hl2
      refine ⟨fun h ↦ hne_loc (vXOR_inj hloc hl2_lt h).2, ?_⟩
      rcases (mem_xorEdges_loc_iff hloc (vXOR (clauseXorId ci si) l2)).2 ⟨l2, hl2, rfl⟩ with h | h
      · exact Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inl ⟨ci, hci,
          mem_clauseBlockEdges_iff.2 (Or.inr ⟨si, hsi, Or.inl h⟩)⟩))))
      · exact Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inl ⟨ci, hci,
          mem_clauseBlockEdges_iff.2 (Or.inr ⟨si, hsi, Or.inl h⟩)⟩))))
    · unfold clauseXorPortExt at hext
      split at hext <;> simp only [Option.some.injEq, reduceCtorEq] at hext
      · subst hext
        refine ⟨?_, Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨p, hp, ?_⟩)))))⟩
        · split_ifs
          · intro h
            exact clauseXorId_ne_consXorId ci si (p - 1) (vXOR_inj (by omega) (by omega) h).1
          · exact (vJO_ne_vXOR _ _ _).symm
        · cases hq1 : ((pearlList φ)[p]'hp).2.1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact mem_pearlBlockEdges_iff.2
              (Or.inr (Or.inr (Or.inl ⟨hq1, Or.inl ⟨rfl, by rw [hpeq]⟩⟩)))
          · simp only [↓reduceIte]
            exact mem_pearlBlockEdges_iff.2
              (Or.inr (Or.inl ⟨hq1, Or.inr (Or.inl ⟨rfl, by rw [hpeq]⟩)⟩))
      · subst hext
        exact ⟨(vCL_ne_vXOR _ _ _ _).symm, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
          (Or.inl ⟨ci, hci, mem_clauseBlockEdges_iff.2
            (Or.inr ⟨si, hsi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)⟩))))⟩
      · subst hext
        exact ⟨(clausePortVert_ne_vXOR _ _ _ _).symm,
          Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inl ⟨ci, hci,
            mem_clauseBlockEdges_iff.2 (Or.inr ⟨si, hsi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)⟩))))⟩
      · subst hext
        refine ⟨(vJI_ne_vXOR _ _ _).symm, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨p, hp, ?_⟩)))))⟩
        cases hq1 : ((pearlList φ)[p]'hp).2.1
        · exact mem_pearlBlockEdges_iff.2
            (Or.inr (Or.inr (Or.inl ⟨hq1, Or.inr ⟨by rw [hpeq], rfl⟩⟩)))
        · exact mem_pearlBlockEdges_iff.2
            (Or.inr (Or.inl ⟨hq1, Or.inr (Or.inr ⟨by rw [hpeq], rfl⟩)⟩))

/-- External neighbor of port `loc ∈ {0, 1, 4, 5}` of a consistency-XOR gadget `consXorId p`. -/
@[expose] def consXorPortExt (φ : CNF ℕ) (p loc : ℕ) (hp1 : p + 1 < (pearlList φ).length) :
    Option ℕ :=
  let q1 := (pearlList φ)[p + 1]'hp1
  match loc with
  | 0 => some (vJO (p + 1))
  | 1 => some (vJI p)
  | 4 => some (vJO p)
  | 5 => some (vXOR (clauseXorId q1.1.1 q1.1.2) 0)
  | _ => none

theorem consXorPortExt_eq_some_iff {φ : CNF ℕ} {p loc w : ℕ}
    (hp1 : p + 1 < (pearlList φ).length) :
    consXorPortExt φ p loc hp1 = some w ↔
      (loc = 0 ∧ w = vJO (p + 1)) ∨
      (loc = 1 ∧ w = vJI p) ∨
      (loc = 4 ∧ w = vJO p) ∨
      (loc = 5 ∧ w = vXOR (clauseXorId ((pearlList φ)[p + 1]'hp1).1.1
        ((pearlList φ)[p + 1]'hp1).1.2) 0) := by
  unfold consXorPortExt
  split <;> (constructor <;> intro h <;> simp_all)

theorem validCubicGraph_adj_vXOR_cons {φ : CNF ℕ}
    {p loc : ℕ} (hp : p < (pearlList φ).length)
    (hnext : ((pearlList φ)[p]'hp).2.2 = true) (hloc : loc < 18) (w : ℕ) :
    have hp1 : p + 1 < (pearlList φ).length := by
      by_contra hge
      have hlast : p = (pearlList φ).length - 1 := by omega
      have hfalse := pearlList_hasNext_last (φ := φ) (by omega)
      simp [← hlast, hnext] at hfalse
    (validCubicGraph φ).toSimpleGraph.Adj (vXOR (consXorId p) loc) w ↔
      (∃ loc2 ∈ xorIntNeighbors loc, w = vXOR (consXorId p) loc2) ∨
      consXorPortExt φ p loc hp1 = some w := by
  intro hp1
  have hprev1 : ((pearlList φ)[p + 1]'hp1).2.1 = true := by
    rw [(pearlList_step_properties hp1).1, hnext]
  rw [adj_iff_mem_edges]
  constructor
  · rintro ⟨_, h | h⟩ <;> rw [mem_validCubicEdges_iff] at h
    · rcases h with h1 | h2 | ⟨ci', _, h3⟩ | ⟨p', hp', h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).1; have := vXOR_ge_ten (consXorId p) loc; omega
      · have := (mem_cap5T_bounds h2).2.1; have := vXOR_ge_ten (consXorId p) loc; omega
      · rcases mem_clauseBlockEdges_iff.1 h3 with hplain | ⟨si', _, hslot⟩
        · rcases hplain with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ <;>
            exact absurd hx.symm (vCL_ne_vXOR _ _ _ _)
        · rcases hslot with hxor | ⟨hx, _⟩ | ⟨hx, _⟩
          · obtain ⟨⟨l1, hl1, hx⟩, _⟩ := mem_xorEdges_endpoints hxor
            exact absurd (vXOR_inj hloc hl1 hx).1.symm (clauseXorId_ne_consXorId ci' si' p)
          · exact absurd hx.symm (clausePortVert_ne_vXOR _ _ _ _)
          · exact absurd (vXOR_inj hloc (by omega) hx).1.symm (clauseXorId_ne_consXorId ci' si' p)
      · rcases mem_pearlBlockEdges_iff.1 h4 with
          ⟨hx, _⟩ | ⟨hprev', h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, hx, _⟩
        · split_ifs at hx
          · exact absurd hx.symm (vS_ne_vXOR _ _)
          · exact absurd hx.symm (vJI_ne_vXOR _ _ _)
        · rcases h2 with ⟨hx, _⟩ | ⟨hx, rfl⟩ | ⟨hx, _⟩
          · exact absurd hx.symm (vJO_ne_vXOR _ _ _)
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hx
            have hp'_pos : 0 < p' := by
              by_contra h0; have hp'0 : p' = 0 := by omega
              have hf := pearlList_hasPrev_zero (φ := φ) (by omega)
              simp [← hp'0, hprev'] at hf
            have hp_eq : p = p' - 1 := consXorId_inj hxid
            have hp'eq : p' = p + 1 := by omega
            subst hp'eq; exact Or.inr rfl
          · exact absurd (vXOR_inj hloc (by omega) hx).1.symm (clauseXorId_ne_consXorId _ _ p)
        · rcases h2 with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact absurd hx.symm (vJO_ne_vXOR _ _ _)
          · exact absurd (vXOR_inj hloc (by omega) hx).1.symm (clauseXorId_ne_consXorId _ _ p)
        · rcases h2 with hxor | ⟨hx, _⟩ | ⟨hx, rfl⟩
          · obtain ⟨⟨l1, hl1, hx⟩, _⟩ := mem_xorEdges_endpoints hxor
            obtain ⟨hxid, _⟩ := vXOR_inj hloc hl1 hx
            rw [hxid] at hxor ⊢
            exact Or.inl ((mem_xorEdges_loc_iff hloc w).1 (Or.inl hxor))
          · exact absurd hx.symm (vJO_ne_vXOR _ _ _)
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hx
            obtain rfl : p = p' := consXorId_inj hxid
            exact Or.inr rfl
        · exact absurd hx.symm (vJO_ne_vXOR _ _ _)
      · exact absurd (Prod.mk.inj h5).1.symm (vJI_ne_vXOR _ _ _)
      · exact absurd (Prod.mk.inj h6).1.symm (vCL_ne_vXOR _ _ _ _)
      · exact absurd (Prod.mk.inj h7).1.symm (vCL_ne_vXOR _ _ _ _)
    · rcases h with h1 | h2 | ⟨ci', _, h3⟩ | ⟨p', hp', h4⟩ | h5 | ⟨_, _, h6⟩ | h7
      · have := (mem_cap5S_lt5 h1).2; have := vXOR_ge_ten (consXorId p) loc; omega
      · have := (mem_cap5T_bounds h2).2.2.2; have := vXOR_ge_ten (consXorId p) loc; omega
      · rcases mem_clauseBlockEdges_iff.1 h3 with hplain | ⟨si', _, hslot⟩
        · rcases hplain with ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ <;>
            exact absurd hy.symm (vCL_ne_vXOR _ _ _ _)
        · rcases hslot with hxor | ⟨_, hy⟩ | ⟨_, hy⟩
          · obtain ⟨_, ⟨l2, hl2, hy⟩⟩ := mem_xorEdges_endpoints hxor
            exact absurd (vXOR_inj hloc hl2 hy).1.symm (clauseXorId_ne_consXorId ci' si' p)
          · exact absurd (vXOR_inj hloc (by omega) hy).1.symm (clauseXorId_ne_consXorId ci' si' p)
          · exact absurd hy.symm (vCL_ne_vXOR _ _ _ _)
      · rcases mem_pearlBlockEdges_iff.1 h4 with
          ⟨_, hy⟩ | ⟨hprev', h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, hy⟩
        · exact absurd hy.symm (vJO_ne_vXOR _ _ _)
        · rcases h2 with ⟨rfl, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hy
            have hp'_pos : 0 < p' := by
              by_contra h0; have hp'0 : p' = 0 := by omega
              have hf := pearlList_hasPrev_zero (φ := φ) (by omega)
              simp [← hp'0, hprev'] at hf
            have hp_eq : p = p' - 1 := consXorId_inj hxid
            have hp'eq : p' = p + 1 := by omega
            subst hp'eq; exact Or.inr rfl
          · exact absurd (vXOR_inj hloc (by omega) hy).1.symm (clauseXorId_ne_consXorId _ _ p)
          · exact absurd hy.symm (vJI_ne_vXOR _ _ _)
        · rcases h2 with ⟨_, hy⟩ | ⟨_, hy⟩
          · exact absurd (vXOR_inj hloc (by omega) hy).1.symm (clauseXorId_ne_consXorId _ _ p)
          · exact absurd hy.symm (vJI_ne_vXOR _ _ _)
        · rcases h2 with hxor | ⟨rfl, hy⟩ | ⟨_, hy⟩
          · obtain ⟨_, ⟨l2, hl2, hy⟩⟩ := mem_xorEdges_endpoints hxor
            obtain ⟨hxid, _⟩ := vXOR_inj hloc hl2 hy
            rw [hxid] at hxor ⊢
            exact Or.inl ((mem_xorEdges_loc_iff hloc w).1 (Or.inr hxor))
          · obtain ⟨hxid, rfl⟩ := vXOR_inj hloc (by omega) hy
            obtain rfl : p = p' := consXorId_inj hxid
            exact Or.inr rfl
          · exact absurd hy.symm (vJI_ne_vXOR _ _ _)
        · exact absurd hy.symm (vJI_ne_vXOR _ _ _)
      · exact absurd (Prod.mk.inj h5).2.symm (vCL_ne_vXOR _ _ _ _)
      · exact absurd (Prod.mk.inj h6).2.symm (vCL_ne_vXOR _ _ _ _)
      · exact absurd (Prod.mk.inj h7).2.symm (vT_ne_vXOR _ _)
  · rintro (⟨l2, hl2, rfl⟩ | hext)
    · obtain ⟨hl2_lt, hne_loc⟩ := xorIntNeighbors_lt18 hloc hl2
      refine ⟨fun h ↦ hne_loc (vXOR_inj hloc hl2_lt h).2, ?_⟩
      rcases (mem_xorEdges_loc_iff hloc (vXOR (consXorId p) l2)).2 ⟨l2, hl2, rfl⟩ with h | h
      · exact Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp,
          mem_pearlBlockEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnext, Or.inl h⟩))))⟩)))))
      · exact Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp,
          mem_pearlBlockEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnext, Or.inl h⟩))))⟩)))))
    · unfold consXorPortExt at hext
      split at hext <;> simp only [Option.some.injEq, reduceCtorEq] at hext
      · subst hext
        exact ⟨(vJO_ne_vXOR _ _ _).symm, Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨p + 1, hp1,
            mem_pearlBlockEdges_iff.2 (Or.inr (Or.inl ⟨hprev1, Or.inl ⟨rfl, by simp⟩⟩))⟩)))))⟩
      · subst hext
        exact ⟨(vJI_ne_vXOR _ _ _).symm, Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨p, hp,
            mem_pearlBlockEdges_iff.2
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnext, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))))⟩)))))⟩
      · subst hext
        exact ⟨(vJO_ne_vXOR _ _ _).symm, Or.inr (mem_validCubicEdges_iff.2 (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨p, hp,
            mem_pearlBlockEdges_iff.2
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnext, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))⟩)))))⟩
      · subst hext
        exact ⟨fun h ↦ (clauseXorId_ne_consXorId _ _ p) (vXOR_inj (by omega) (by omega) h).1.symm,
          Or.inl (mem_validCubicEdges_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨p + 1, hp1,
            mem_pearlBlockEdges_iff.2
              (Or.inr (Or.inl ⟨hprev1, Or.inr (Or.inl ⟨by simp, rfl⟩)⟩))⟩)))))⟩

/-! ### 3-regularity of `validCubicGraph φ` -/

private theorem degree_eq_three_of_adj_triple {G : Graph} {u : {x // x ∈ G.vertices}}
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ G.vertices) (hb : b ∈ G.vertices) (hc : c ∈ G.vertices)
    (hadj : ∀ w, G.toSimpleGraph.Adj u.1 w ↔ w = a ∨ w = b ∨ w = c) :
    G.induced.degree u = 3 := by
  classical
  have hfin : G.induced.neighborFinset u = {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} := by
    ext ⟨w, hw⟩
    simp only [SimpleGraph.mem_neighborFinset, Graph.induced_adj, hadj, Finset.mem_insert,
      Finset.mem_singleton, Subtype.mk.injEq]
  rw [SimpleGraph.degree, hfin]
  have hab' : (⟨a, ha⟩ : {x // x ∈ G.vertices}) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Subtype.val h)
  have hac' : (⟨a, ha⟩ : {x // x ∈ G.vertices}) ≠ ⟨c, hc⟩ := fun h ↦ hac (congrArg Subtype.val h)
  have hbc' : (⟨b, hb⟩ : {x // x ∈ G.vertices}) ≠ ⟨c, hc⟩ := fun h ↦ hbc (congrArg Subtype.val h)
  simp [hab', hac', hbc']

private theorem xorIntNeighbors_shape {loc : ℕ} (hloc : loc < 18) :
    ((loc = 0 ∨ loc = 1 ∨ loc = 4 ∨ loc = 5) ∧ (xorIntNeighbors loc).length = 2 ∧
      (xorIntNeighbors loc).Nodup) ∨
    (¬(loc = 0 ∨ loc = 1 ∨ loc = 4 ∨ loc = 5) ∧ (xorIntNeighbors loc).length = 3 ∧
      (xorIntNeighbors loc).Nodup) := by
  have hfin : ∀ a ∈ List.range 18,
      ((a = 0 ∨ a = 1 ∨ a = 4 ∨ a = 5) ∧ (xorIntNeighbors a).length = 2 ∧
        (xorIntNeighbors a).Nodup) ∨
      (¬(a = 0 ∨ a = 1 ∨ a = 4 ∨ a = 5) ∧ (xorIntNeighbors a).length = 3 ∧
        (xorIntNeighbors a).Nodup) := by decide
  exact hfin loc (List.mem_range.2 hloc)

private theorem xor_degree_three_of_adj {G : Graph} {u : {x // x ∈ G.vertices}}
    {xid loc : ℕ} (hloc : loc < 18) (hu : u.1 = vXOR xid loc)
    (hint_mem : ∀ l2 < 18, vXOR xid l2 ∈ G.vertices)
    {ext : Option ℕ}
    (hext_spec : (loc = 0 ∨ loc = 1 ∨ loc = 4 ∨ loc = 5) ↔ ext.isSome)
    (hext_mem : ∀ y, ext = some y → y ∈ G.vertices ∧ ∀ l2 < 18, y ≠ vXOR xid l2)
    (hadj : ∀ w, G.toSimpleGraph.Adj (vXOR xid loc) w ↔
      (∃ l2 ∈ xorIntNeighbors loc, w = vXOR xid l2) ∨ ext = some w) :
    G.induced.degree u = 3 := by
  rcases xorIntNeighbors_shape hloc with ⟨hport, hlen, hnd⟩ | ⟨hnport, hlen, hnd⟩
  · rcases hlist : xorIntNeighbors loc with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (hext_spec.1 hport)
      obtain ⟨hyV, hyne⟩ := hext_mem y hy
      have ha_lt : a < 18 := (xorIntNeighbors_lt18 hloc (by simp [hlist])).1
      have hb_lt : b < 18 := (xorIntNeighbors_lt18 hloc (by simp [hlist])).1
      have hab : a ≠ b := by simpa [hlist] using hnd
      refine degree_eq_three_of_adj_triple
        (fun h ↦ hab (vXOR_inj ha_lt hb_lt h).2)
        (fun h ↦ hyne a ha_lt h.symm) (fun h ↦ hyne b hb_lt h.symm)
        (hint_mem a ha_lt) (hint_mem b hb_lt) hyV fun w ↦ ?_
      rw [hu, hadj, hlist, hy]
      simp [eq_comm, or_assoc]
    · simp [hlist] at hlen
  · rcases hlist : xorIntNeighbors loc with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · simp [hlist] at hlen
    · have hnone : ext = none := Option.not_isSome_iff_eq_none.1 (fun h ↦ hnport (hext_spec.2 h))
      have ha_lt : a < 18 := (xorIntNeighbors_lt18 hloc (by simp [hlist])).1
      have hb_lt : b < 18 := (xorIntNeighbors_lt18 hloc (by simp [hlist])).1
      have hc_lt : c < 18 := (xorIntNeighbors_lt18 hloc (by simp [hlist])).1
      simp only [hlist, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true] at hnd
      refine degree_eq_three_of_adj_triple
        (fun h ↦ hnd.1.1 (vXOR_inj ha_lt hb_lt h).2)
        (fun h ↦ hnd.1.2 (vXOR_inj ha_lt hc_lt h).2)
        (fun h ↦ hnd.2.1 (vXOR_inj hb_lt hc_lt h).2)
        (hint_mem a ha_lt) (hint_mem b hb_lt) (hint_mem c hc_lt) fun w ↦ ?_
      rw [hu, hadj, hlist, hnone]
      simp
    · simp [hlist] at hlen

/-- For every well-formed nonempty positive exact-3-CNF formula `φ`, `validCubicGraph φ` is
3-regular. -/
theorem validCubicGraph_isRegular {φ : CNF ℕ} (hWF : WellFormedPos3 φ) :
    (validCubicGraph φ).induced.IsRegularOfDegree 3 := by
  intro ⟨u, hu⟩
  have hP := pearlList_length_pos hWF
  have hM := hWF.length_pos
  have hu' := mem_validCubicVertices_iff.1 hu
  have hmem_lt10 : ∀ x < 10, x ∈ (validCubicGraph φ).vertices := fun x hx ↦
    mem_validCubicVertices_iff.2 (Or.inl hx)
  have hmem_JO : ∀ p < (pearlList φ).length, vJO p ∈ (validCubicGraph φ).vertices := fun p hp ↦
    mem_validCubicVertices_iff.2 (Or.inr (Or.inl ⟨p, hp, Or.inl rfl⟩))
  have hmem_JI : ∀ p < (pearlList φ).length, vJI p ∈ (validCubicGraph φ).vertices := fun p hp ↦
    mem_validCubicVertices_iff.2 (Or.inr (Or.inl ⟨p, hp, Or.inr rfl⟩))
  have hmem_CL : ∀ ci < φ.length, ∀ r < 6, vCL ci r ∈ (validCubicGraph φ).vertices :=
    fun ci hci r hr ↦ mem_validCubicVertices_iff.2 (Or.inr (Or.inr (Or.inl ⟨ci, hci, r, hr, rfl⟩)))
  have hmem_CX : ∀ ci < φ.length, ∀ si < 3, ∀ loc < 18,
      vXOR (clauseXorId ci si) loc ∈ (validCubicGraph φ).vertices :=
    fun ci hci si hsi loc hloc ↦
      mem_validCubicVertices_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨ci, hci, si, hsi, loc, hloc,
        rfl⟩))))
  have hmem_VX : ∀ (p : ℕ) (hp : p < (pearlList φ).length), ((pearlList φ)[p]'hp).2.2 = true →
      ∀ loc < 18, vXOR (consXorId p) loc ∈ (validCubicGraph φ).vertices :=
    fun p hp hn loc hloc ↦
      mem_validCubicVertices_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hn, loc, hloc, rfl⟩))))
  rcases hu' with hlt10 | ⟨p, hp, rfl | rfl⟩ | ⟨ci, hci, r, hr, rfl⟩ |
    ⟨ci, hci, si, hsi, loc, hloc, rfl⟩ | ⟨p, hp, hnext, loc, hloc, rfl⟩
  · by_cases hlt5 : u < 5
    · rcases (lt_five_iff_capS u).1 hlt5 with rfl | rfl | rfl | rfl | rfl
      · exact degree_eq_three_of_adj_triple (a := vCapS 0) (b := vCapS 1) (c := vJO 0)
          (vCapS_ne_of_ne (by omega))
          (vCapS_ne_vJO (by omega) _) (vCapS_ne_vJO (by omega) _)
          (hmem_lt10 _ (vCapS_lt_ten (by omega))) (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (hmem_JO 0 hP) (validCubicGraph_adj_vS hWF)
      · exact degree_eq_three_of_adj_triple (a := vS) (b := vCapS 2) (c := vCapS 3)
          (vS_ne_vCapS _) (vS_ne_vCapS _) (vCapS_ne_of_ne (by omega))
          (hmem_lt10 _ vS_lt_ten) (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (by simpa using validCubicGraph_adj_vCapS (φ := φ) (r := 0) (by omega))
      · exact degree_eq_three_of_adj_triple (a := vS) (b := vCapS 2) (c := vCapS 3)
          (vS_ne_vCapS _) (vS_ne_vCapS _) (vCapS_ne_of_ne (by omega))
          (hmem_lt10 _ vS_lt_ten) (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (by simpa using validCubicGraph_adj_vCapS (φ := φ) (r := 1) (by omega))
      · exact degree_eq_three_of_adj_triple (a := vCapS 0) (b := vCapS 1) (c := vCapS 3)
          (vCapS_ne_of_ne (by omega))
          (vCapS_ne_of_ne (by omega)) (vCapS_ne_of_ne (by omega))
          (hmem_lt10 _ (vCapS_lt_ten (by omega))) (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (by simpa using validCubicGraph_adj_vCapS (φ := φ) (r := 2) (by omega))
      · exact degree_eq_three_of_adj_triple (a := vCapS 0) (b := vCapS 1) (c := vCapS 2)
          (vCapS_ne_of_ne (by omega))
          (vCapS_ne_of_ne (by omega)) (vCapS_ne_of_ne (by omega))
          (hmem_lt10 _ (vCapS_lt_ten (by omega))) (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (hmem_lt10 _ (vCapS_lt_ten (by omega)))
          (by simpa using validCubicGraph_adj_vCapS (φ := φ) (r := 3) (by omega))
    · rcases (mem_five_ten_iff_capT u).1 ⟨by omega, hlt10⟩ with rfl | rfl | rfl | rfl | rfl
      · exact degree_eq_three_of_adj_triple (a := vCapT 0) (b := vCapT 1)
          (c := vCL (φ.length - 1) 5) (vCapT_ne_of_ne (by omega))
          (vCapT_ne_vCL (by omega) _ _) (vCapT_ne_vCL (by omega) _ _)
          (hmem_lt10 _ (vCapT_lt_ten (by omega))) (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (hmem_CL (φ.length - 1) (by omega) 5 (by omega)) (validCubicGraph_adj_vT)
      · exact degree_eq_three_of_adj_triple (a := vT) (b := vCapT 2) (c := vCapT 3)
          (vT_ne_vCapT _) (vT_ne_vCapT _) (vCapT_ne_of_ne (by omega))
          (hmem_lt10 _ vT_lt_ten) (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (by simpa using validCubicGraph_adj_vCapT (φ := φ) (r := 0) (by omega))
      · exact degree_eq_three_of_adj_triple (a := vT) (b := vCapT 2) (c := vCapT 3)
          (vT_ne_vCapT _) (vT_ne_vCapT _) (vCapT_ne_of_ne (by omega))
          (hmem_lt10 _ vT_lt_ten) (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (by simpa using validCubicGraph_adj_vCapT (φ := φ) (r := 1) (by omega))
      · exact degree_eq_three_of_adj_triple (a := vCapT 0) (b := vCapT 1) (c := vCapT 3)
          (vCapT_ne_of_ne (by omega))
          (vCapT_ne_of_ne (by omega)) (vCapT_ne_of_ne (by omega))
          (hmem_lt10 _ (vCapT_lt_ten (by omega))) (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (by simpa using validCubicGraph_adj_vCapT (φ := φ) (r := 2) (by omega))
      · exact degree_eq_three_of_adj_triple (a := vCapT 0) (b := vCapT 1) (c := vCapT 2)
          (vCapT_ne_of_ne (by omega))
          (vCapT_ne_of_ne (by omega)) (vCapT_ne_of_ne (by omega))
          (hmem_lt10 _ (vCapT_lt_ten (by omega))) (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (hmem_lt10 _ (vCapT_lt_ten (by omega)))
          (by simpa using validCubicGraph_adj_vCapT (φ := φ) (r := 3) (by omega))
  · -- `vJO p`
    have hq_b := pearlList_slot_lt hp
    refine degree_eq_three_of_adj_triple ?_ ?_ ?_ ?_ ?_ ?_ (validCubicGraph_adj_vJO hp)
    · split_ifs <;> first | exact vS_ne_vXOR _ _ | exact vJI_ne_vXOR _ _ _
    · split_ifs <;> first | exact vS_ne_vXOR _ _ | exact vS_ne_vJI _ |
        exact vJI_ne_vXOR _ _ _ | (intro h; have := vJI_inj h; omega)
    · split_ifs <;> first | exact (vJI_ne_vXOR _ _ _).symm |
        exact fun h ↦ clauseXorId_ne_consXorId _ _ _ (vXOR_inj (by omega) (by omega) h).1 |
        exact fun h ↦ by have := (vXOR_inj (by omega) (by omega) h).2; omega
    · split_ifs with hp0
      · exact hmem_lt10 _ vS_lt_ten
      · exact hmem_JI (p - 1) (by omega)
    · split_ifs with hprev
      · have hp_pos : 0 < p := by
          by_contra h0; have hp0 : p = 0 := by omega
          have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, hprev] at this
        have hstep := (pearlList_step_properties (φ := φ) (p := p - 1) (by omega)).1
        have hidx : p - 1 + 1 = p := by omega
        have hn_prev : ((pearlList φ)[p - 1]'(by omega)).2.2 = true := by
          simpa [hidx, hprev] using hstep.symm
        exact hmem_VX (p - 1) (by omega) hn_prev 0 (by omega)
      · exact hmem_CX _ hq_b.1 _ hq_b.2 0 (by omega)
    · split_ifs with hnext
      · exact hmem_VX p hp hnext 4 (by omega)
      · exact hmem_JI p hp
  · -- `vJI p`
    have hq_b := pearlList_slot_lt hp
    refine degree_eq_three_of_adj_triple ?_ ?_ ?_ ?_ ?_ ?_ (validCubicGraph_adj_vJI hp)
    · split_ifs <;> first | exact vJO_ne_vXOR _ _ _ | exact vCL_ne_vXOR _ _ _ _
    · split_ifs <;> first | exact vJO_ne_vXOR _ _ _ | exact vCL_ne_vXOR _ _ _ _ |
        exact (vJO_ne_vCL _ _ _).symm | (intro h; have := vJO_inj h; omega)
    · split_ifs <;> first | exact (vJO_ne_vXOR _ _ _).symm |
        exact fun h ↦ clauseXorId_ne_consXorId _ _ _ (vXOR_inj (by omega) (by omega) h).1
    · split_ifs with hp1
      · exact hmem_JO (p + 1) hp1
      · exact hmem_CL 0 hM 0 (by omega)
    · exact hmem_CX _ hq_b.1 _ hq_b.2 5 (by omega)
    · split_ifs with hnext
      · exact hmem_VX p hp hnext 1 (by omega)
      · exact hmem_JO p hp
  · -- `vCL ci r`
    have hrc : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
    rcases hrc with rfl | rfl | rfl | rfl | rfl | rfl
    · refine degree_eq_three_of_adj_triple ?_ ?_ ?_ ?_ ?_ ?_
        (by simpa using validCubicGraph_adj_vCL hWF hci (r := 0) (by omega))
      · split_ifs
        · exact vJI_ne_vCL _ _ _
        · exact fun h ↦ by have := (vCL_inj (by omega) (by omega) h).2; omega
      · split_ifs
        · exact vJI_ne_vXOR _ _ _
        · exact vCL_ne_vXOR _ _ _ _
      · exact vCL_ne_vXOR _ _ _ _
      · split_ifs with hc0
        · exact hmem_JI ((pearlList φ).length - 1) (by omega)
        · exact hmem_CL (ci - 1) (by omega) 5 (by omega)
      · exact hmem_CL ci hci 1 (by omega)
      · exact hmem_CX ci hci 0 (by omega) 4 (by omega)
    · refine degree_eq_three_of_adj_triple
        (vCL_ne_of_ne_slot (by omega) (by omega) (by omega))
        (vCL_ne_of_ne_slot (by omega) (by omega) (by omega))
        (vCL_ne_of_ne_slot (by omega) (by omega) (by omega))
        (hmem_CL ci hci 0 (by omega)) (hmem_CL ci hci 2 (by omega)) (hmem_CL ci hci 3 (by omega))
        (by simpa using validCubicGraph_adj_vCL hWF hci (r := 1) (by omega))
    · refine degree_eq_three_of_adj_triple
        (vCL_ne_of_ne_slot (by omega) (by omega) (by omega))
        (vCL_ne_vXOR _ _ _ _) (vCL_ne_vXOR _ _ _ _)
        (hmem_CL ci hci 1 (by omega)) (hmem_CL ci hci 5 (by omega))
        (hmem_CX ci hci 1 (by omega) 4 (by omega))
        (by simpa using validCubicGraph_adj_vCL hWF hci (r := 2) (by omega))
    · refine degree_eq_three_of_adj_triple
        (vCL_ne_of_ne_slot (by omega) (by omega) (by omega))
        (vCL_ne_vXOR _ _ _ _) (vCL_ne_vXOR _ _ _ _)
        (hmem_CL ci hci 1 (by omega)) (hmem_CL ci hci 5 (by omega))
        (hmem_CX ci hci 2 (by omega) 4 (by omega))
        (by simpa using validCubicGraph_adj_vCL hWF hci (r := 3) (by omega))
    · refine degree_eq_three_of_adj_triple
        (fun h ↦ by have := (clauseXorId_inj (by omega) (by omega) (vXOR_inj (by omega)
          (by omega) h).1).2; omega)
        (fun h ↦ by have := (clauseXorId_inj (by omega) (by omega) (vXOR_inj (by omega)
          (by omega) h).1).2; omega)
        (fun h ↦ by have := (clauseXorId_inj (by omega) (by omega) (vXOR_inj (by omega)
          (by omega) h).1).2; omega)
        (hmem_CX ci hci 0 (by omega) 1 (by omega)) (hmem_CX ci hci 1 (by omega) 1 (by omega))
        (hmem_CX ci hci 2 (by omega) 1 (by omega))
        (by simpa using validCubicGraph_adj_vCL hWF hci (r := 4) (by omega))
    · refine degree_eq_three_of_adj_triple
        (c := if ci + 1 < φ.length then vCL (ci + 1) 0 else vT)
        (vCL_ne_of_ne_slot (by omega) (by omega) (by omega))
        (by split_ifs
            · exact fun h ↦ by have := (vCL_inj (by omega) (by omega) h).2; omega
            · exact (vT_ne_vCL _ _).symm)
        (by split_ifs
            · exact fun h ↦ by have := (vCL_inj (by omega) (by omega) h).2; omega
            · exact (vT_ne_vCL _ _).symm)
        (hmem_CL ci hci 2 (by omega)) (hmem_CL ci hci 3 (by omega))
        (by split_ifs with h1
            · exact hmem_CL (ci + 1) h1 0 (by omega)
            · exact hmem_lt10 _ vT_lt_ten)
        (by simpa using validCubicGraph_adj_vCL hWF hci (r := 5) (by omega))
  · -- `vXOR (clauseXorId ci si) loc`
    obtain ⟨p, ⟨hp, hpeq⟩, _⟩ := pearlList_occ_bijection hWF hci hsi
    refine xor_degree_three_of_adj hloc rfl (hmem_CX ci hci si hsi)
      (ext := clauseXorPortExt φ ci si p loc hp) ?_ ?_
      (validCubicGraph_adj_vXOR_clause hci hsi hp hpeq hloc)
    · rcases loc with _ | _ | _ | _ | _ | _ | _ <;> simp [clauseXorPortExt]
    · intro y hy
      unfold clauseXorPortExt at hy
      split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy
      · subst hy
        refine ⟨?_, fun l2 hl2 h ↦ ?_⟩
        · split_ifs with hprev
          · have hp_pos : 0 < p := by
              by_contra h0; have hp0 : p = 0 := by omega
              have := pearlList_hasPrev_zero (φ := φ) hP; simp [← hp0, hprev] at this
            have hstep := (pearlList_step_properties (φ := φ) (p := p - 1) (by omega)).1
            have hidx : p - 1 + 1 = p := by omega
            have hn_prev : ((pearlList φ)[p - 1]'(by omega)).2.2 = true := by
              simpa [hidx, hprev] using hstep.symm
            exact hmem_VX (p - 1) (by omega) hn_prev 5 (by omega)
          · exact hmem_JO p hp
        · split_ifs at h
          · exact (clauseXorId_ne_consXorId ci si (p - 1)) (vXOR_inj (by omega) hl2 h).1.symm
          · exact absurd h (vJO_ne_vXOR _ _ _)
      · subst hy
        exact ⟨hmem_CL ci hci 4 (by omega), fun _ _ h ↦ absurd h (vCL_ne_vXOR _ _ _ _)⟩
      · subst hy
        refine ⟨?_, fun _ _ h ↦ absurd h (clausePortVert_ne_vXOR _ _ _ _)⟩
        rcases clausePortVert_cases ci si with h | h | h <;> rw [h] <;>
          exact hmem_CL ci hci _ (by omega)
      · subst hy
        exact ⟨hmem_JI p hp, fun _ _ h ↦ absurd h (vJI_ne_vXOR _ _ _)⟩
  · -- `vXOR (consXorId p) loc`
    have hp1 : p + 1 < (pearlList φ).length := by
      by_contra hge
      have hlast : p = (pearlList φ).length - 1 := by omega
      have hfalse := pearlList_hasNext_last (φ := φ) hP
      simp [← hlast, hnext] at hfalse
    have hq1_b := pearlList_slot_lt hp1
    refine xor_degree_three_of_adj hloc rfl (hmem_VX p hp hnext)
      (ext := consXorPortExt φ p loc hp1) ?_ ?_
      (validCubicGraph_adj_vXOR_cons hp hnext hloc)
    · rcases loc with _ | _ | _ | _ | _ | _ | _ <;> simp [consXorPortExt]
    · intro y hy
      unfold consXorPortExt at hy
      split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hy
      · subst hy
        exact ⟨hmem_JO (p + 1) hp1, fun _ _ h ↦ absurd h (vJO_ne_vXOR _ _ _)⟩
      · subst hy
        exact ⟨hmem_JI p hp, fun _ _ h ↦ absurd h (vJI_ne_vXOR _ _ _)⟩
      · subst hy
        exact ⟨hmem_JO p hp, fun _ _ h ↦ absurd h (vJO_ne_vXOR _ _ _)⟩
      · subst hy
        exact ⟨hmem_CX _ hq1_b.1 _ hq1_b.2 0 (by omega), fun l2 hl2 h ↦
          clauseXorId_ne_consXorId _ _ p (vXOR_inj (by omega) hl2 h).1⟩

end Papers.arxiv_2206_08631
