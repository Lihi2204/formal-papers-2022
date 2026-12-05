module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Meyer, Hung Tran, Konstantinos
   Tsakalidis, "Certifying Induced Subgraphs in Large Graphs", arXiv:2210.13057,
   https://arxiv.org/abs/2210.13057. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.Split

import Mathlib.Tactic.Linarith

/-!
# Combinatorial Foundations: Orderings, Forbidden Embeddings, and Split Graphs

This module establishes the forbidden-induced-subgraph embedding constructors (`P_4`, `C_3`, `C_4`,
`C_5`), lower/higher ranked neighborhoods `L(v_i)` and `H(v_i)`, universal-in-a-component and
nested neighborhood orderings (`IsUCO`, `IsNNO`), and the Section 3.1 split-graph characterizations
underlying Meyer–Tran–Tsakalidis (`arXiv:2210.13057`), including the compiling counterexample to
the literal off-by-two pseudocode of Algorithm 2 (`algo_maximumclique_literal_counterexample`).
-/

public section

open SimpleGraph Finset

namespace Papers.arxiv_2210_13057

/-! ### Explicit induced-subgraph embedding constructors -/

section ForbiddenEmbeddings

variable {V : Type*} {G : SimpleGraph V}

/-- Construct an induced `pathGraph 4 ↪g G` from four vertices `v₀ - v₁ - v₂ - v₃` with no
other edges among them. -/
def pathFourEmbedding {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn13 : ¬ G.Adj v₁ v₃) :
    pathGraph 4 ↪g G where
  toFun
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
  inj' := by
    have h02 : v₀ ≠ v₂ := fun h => hn03 (h ▸ h23)
    have h03 : v₀ ≠ v₃ := fun h => hn13 (h ▸ h01.symm)
    have h13 : v₁ ≠ v₃ := fun h => hn03 (h ▸ h01)
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (by
        first | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
              | exact h23.ne | exact h23.ne.symm | exact h02 | exact h02.symm
              | exact h03 | exact h03.symm | exact h13 | exact h13.symm)
  map_rel_iff' {a b} := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
    have hn20 : ¬ G.Adj v₂ v₀ := fun h => hn02 h.symm
    have hn30 : ¬ G.Adj v₃ v₀ := fun h => hn03 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h => hn13 h.symm
    fin_cases a <;> fin_cases b <;> dsimp only <;>
      simp only [pathGraph_adj] <;>
      first | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)
            | exact iff_of_false (G.loopless.irrefl _) (by decide)

/-- Construct an induced triangle `cycleGraph 3 ↪g G` from three pairwise adjacent vertices. -/
def cycleThreeEmbedding {v₀ v₁ v₂ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h20 : G.Adj v₂ v₀) :
    cycleGraph 3 ↪g G where
  toFun
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (by
        first | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
              | exact h20.ne | exact h20.ne.symm)
  map_rel_iff' {a b} := by
    have h10 := h01.symm; have h21 := h12.symm; have h02 := h20.symm
    fin_cases a <;> fin_cases b <;> dsimp only <;>
      first | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (G.loopless.irrefl _) (by decide)

/-- Construct an induced `cycleGraph 4 ↪g G` from four vertices `v₀ - v₁ - v₂ - v₃ - v₀` with
non-adjacent diagonals `{v₀, v₂}` and `{v₁, v₃}`. -/
def cycleFourEmbedding {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h30 : G.Adj v₃ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn13 : ¬ G.Adj v₁ v₃) (h02 : v₀ ≠ v₂) (h13 : v₁ ≠ v₃) :
    cycleGraph 4 ↪g G where
  toFun
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
  inj' := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (by
        first | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
              | exact h23.ne | exact h23.ne.symm | exact h30.ne | exact h30.ne.symm
              | exact h02 | exact h02.symm | exact h13 | exact h13.symm)
  map_rel_iff' {a b} := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm; have h03 := h30.symm
    have hn20 : ¬ G.Adj v₂ v₀ := fun h => hn02 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h => hn13 h.symm
    fin_cases a <;> fin_cases b <;> dsimp only <;>
      first | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)
            | exact iff_of_false (G.loopless.irrefl _) (by decide)

/-- Construct an induced `cycleGraph 5 ↪g G` from a chordless 5-cycle `v₀-v₁-v₂-v₃-v₄-v₀`. -/
def cycleFiveEmbedding {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃)
    (h34 : G.Adj v₃ v₄) (h40 : G.Adj v₄ v₀)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    cycleGraph 5 ↪g G where
  toFun
    | 0 => v₀
    | 1 => v₁
    | 2 => v₂
    | 3 => v₃
    | 4 => v₄
  inj' := by
    have h02 : v₀ ≠ v₂ := fun h => hn03 (h ▸ h23)
    have h03 : v₀ ≠ v₃ := fun h => hn13 (h ▸ h01.symm)
    have h13 : v₁ ≠ v₃ := fun h => hn14 (h ▸ h34)
    have h14 : v₁ ≠ v₄ := fun h => hn24 (h ▸ h12.symm)
    have h24 : v₂ ≠ v₄ := fun h => hn02 (h ▸ h40.symm)
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab (by
        first | exact h01.ne | exact h01.ne.symm | exact h12.ne | exact h12.ne.symm
              | exact h23.ne | exact h23.ne.symm | exact h34.ne | exact h34.ne.symm
              | exact h40.ne | exact h40.ne.symm | exact h02 | exact h02.symm
              | exact h03 | exact h03.symm | exact h13 | exact h13.symm
              | exact h14 | exact h14.symm | exact h24 | exact h24.symm)
  map_rel_iff' {a b} := by
    have h10 := h01.symm; have h21 := h12.symm; have h32 := h23.symm
    have h43 := h34.symm; have h04 := h40.symm
    have hn20 : ¬ G.Adj v₂ v₀ := fun h => hn02 h.symm
    have hn30 : ¬ G.Adj v₃ v₀ := fun h => hn03 h.symm
    have hn31 : ¬ G.Adj v₃ v₁ := fun h => hn13 h.symm
    have hn41 : ¬ G.Adj v₄ v₁ := fun h => hn14 h.symm
    have hn42 : ¬ G.Adj v₄ v₂ := fun h => hn24 h.symm
    fin_cases a <;> fin_cases b <;> dsimp only <;>
      first | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)
            | exact iff_of_false (G.loopless.irrefl _) (by decide)

/-- Every induced `C_5` contains an induced `P_4`. -/
def pathFourOfCycleFive (f : cycleGraph 5 ↪g G) : pathGraph 4 ↪g G :=
  pathFourEmbedding
    (f.map_adj_iff.mpr (by decide : (cycleGraph 5).Adj 0 1))
    (f.map_adj_iff.mpr (by decide : (cycleGraph 5).Adj 1 2))
    (f.map_adj_iff.mpr (by decide : (cycleGraph 5).Adj 2 3))
    (mt f.map_adj_iff.mp (by decide : ¬ (cycleGraph 5).Adj 0 2))
    (mt f.map_adj_iff.mp (by decide : ¬ (cycleGraph 5).Adj 0 3))
    (mt f.map_adj_iff.mp (by decide : ¬ (cycleGraph 5).Adj 1 3))

/-- Construct an induced `twoK2Graph ↪g G` from two disjoint edges `{v₀, v₁}`, `{v₂, v₃}`
with no cross-edges between them. -/
def twoK2GraphEmbedding {v₀ v₁ v₂ v₃ : V}
    (h01 : G.Adj v₀ v₁) (h23 : G.Adj v₂ v₃)
    (h02 : ¬ G.Adj v₀ v₂) (h03 : ¬ G.Adj v₀ v₃)
    (h12 : ¬ G.Adj v₁ v₂) (h13 : ¬ G.Adj v₁ v₃) :
    twoK2Graph ↪g G where
  toFun
    | .inl 0 => v₀
    | .inl 1 => v₁
    | .inr 0 => v₂
    | .inr 1 => v₃
  inj' := by
    have h02_ne : v₀ ≠ v₂ := fun h => h03 (h ▸ h23)
    have h03_ne : v₀ ≠ v₃ := fun h => h02 (h ▸ h23.symm)
    have h12_ne : v₁ ≠ v₂ := fun h => h13 (h ▸ h23)
    have h13_ne : v₁ ≠ v₃ := fun h => h12 (h ▸ h23.symm)
    rintro (u | u) (v | v) heq <;> fin_cases u <;> fin_cases v <;>
      first | rfl | exact absurd heq (by
        first | exact h01.ne | exact h01.ne.symm | exact h23.ne | exact h23.ne.symm
              | exact h02_ne | exact h02_ne.symm | exact h03_ne | exact h03_ne.symm
              | exact h12_ne | exact h12_ne.symm | exact h13_ne | exact h13_ne.symm)
  map_rel_iff' {x y} := by
    have h10 := h01.symm; have h32 := h23.symm
    have h20 : ¬ G.Adj v₂ v₀ := fun h => h02 h.symm
    have h30 : ¬ G.Adj v₃ v₀ := fun h => h03 h.symm
    have h21 : ¬ G.Adj v₂ v₁ := fun h => h12 h.symm
    have h31 : ¬ G.Adj v₃ v₁ := fun h => h13 h.symm
    rcases x with u | u <;> rcases y with v | v <;> fin_cases u <;> fin_cases v <;> dsimp only <;>
      first | exact iff_of_true (by assumption) (by decide)
            | exact iff_of_false (by assumption) (by decide)
            | exact iff_of_false (G.loopless.irrefl _) (by decide)

end ForbiddenEmbeddings

/-! ### Graph orderings and neighborhood partitions -/

section Orderings

variable {V : Type*} {G : SimpleGraph V}

/-- Lower-ranked neighbors `L(v_i) = {j < i | G.Adj (σ i) (σ j)}` along an ordering `σ`. -/
@[expose]
def lowerNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V)
    (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j < i ∧ G.Adj (σ i) (σ j)

/-- Higher-ranked neighbors `H(v_i) = {j > i | G.Adj (σ i) (σ j)}` along an ordering `σ`. -/
@[expose]
def higherNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V)
    (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => i < j ∧ G.Adj (σ i) (σ j)

theorem mem_lowerNeighbors [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} {i j : Fin n} :
    j ∈ lowerNeighbors G σ i ↔ j < i ∧ G.Adj (σ i) (σ j) := by
  simp [lowerNeighbors]

theorem mem_higherNeighbors [DecidableRel G.Adj] {n : ℕ} {σ : Fin n ≃ V} {i j : Fin n} :
    j ∈ higherNeighbors G σ i ↔ i < j ∧ G.Adj (σ i) (σ j) := by
  simp [higherNeighbors]

theorem card_lower_add_higher [Fintype V] [DecidableRel G.Adj] {n : ℕ} (σ : Fin n ≃ V) (i : Fin n) :
    (lowerNeighbors G σ i).card + (higherNeighbors G σ i).card = G.degree (σ i) := by
  have hdisj : Disjoint (lowerNeighbors G σ i) (higherNeighbors G σ i) := by
    rw [Finset.disjoint_left]
    intro j hjL hjH
    rw [mem_lowerNeighbors] at hjL
    rw [mem_higherNeighbors] at hjH
    exact lt_asymm hjL.1 hjH.1
  rw [← Finset.card_union_of_disjoint hdisj, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_union, mem_lowerNeighbors, mem_higherNeighbors,
      SimpleGraph.mem_neighborFinset] at hj ⊢
    exact hj.elim (fun h => h.2) (fun h => h.2)
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
    simp only [Finset.mem_union, mem_lowerNeighbors, mem_higherNeighbors, σ.apply_symm_apply]
    have hne : σ.symm w ≠ i := fun h => hw.ne (by rw [← h, σ.apply_symm_apply])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨hlt, hw⟩
    · exact Or.inr ⟨hgt, hw⟩

/-- `σ` is a non-decreasing degree ordering of `G`. -/
@[expose]
def IsNonDecreasingDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : Fin n ≃ V) : Prop :=
  Monotone fun i => G.degree (σ i)

/-- `σ` is a non-increasing degree ordering of `G`. -/
@[expose]
def IsNonIncreasingDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (σ : Fin n ≃ V) : Prop :=
  Antitone fun i => G.degree (σ i)

/-- A vertex `v` is universal in `G` if it is adjacent to every other vertex (`N[v] = V`). -/
@[expose]
def IsUniversal (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u : V, u ≠ v → G.Adj v u

/-- A vertex `v` is isolated in `G` if it has no neighbors (`N(v) = ∅`). -/
@[expose]
def IsIsolated (G : SimpleGraph V) (v : V) : Prop :=
  ∀ u : V, ¬ G.Adj v u

/-- `σ` is a universal-in-a-component ordering (uco) of `G` if every `σ i` is universal in its
connected component within `G[{σ i, σ (i+1), ..., σ (n-1)}]`. -/
@[expose]
def IsUCO (G : SimpleGraph V) {n : ℕ} (σ : Fin n ≃ V) : Prop :=
  ∀ (i j : Fin n) (hij : i < j),
    (G.induce {v : V | i ≤ σ.symm v}).Reachable
      ⟨σ i, by simp⟩ ⟨σ j, by simp [le_of_lt hij]⟩ →
    G.Adj (σ i) (σ j)

/-- `β : Fin k ≃ S` is a nested neighborhood ordering (nno) of `S ⊆ V` if
`(N(β i) \ S) ⊆ (N(β j) \ S)` whenever `i ≤ j`. -/
@[expose]
def IsNNO (G : SimpleGraph V) (S : Set V) {k : ℕ} (β : Fin k ≃ S) : Prop :=
  ∀ ⦃i j : Fin k⦄, i ≤ j → G.neighborSet (β i).1 \ S ⊆ G.neighborSet (β j).1 \ S

/-- Basic degree-difference pigeonhole lemma: if `deg(a) ≥ deg(b)`, `a ~ b`, `b ~ c`, `a ≠ c`,
and `¬ (a ~ c)`, then there exists `x ∈ N(a) \ N(b)` with `x ≠ b, a, c`. -/
theorem exists_private_neighbor_of_degree_le [Fintype V] [DecidableRel G.Adj] {a b c : V}
    (hdeg : G.degree b ≤ G.degree a)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) (hac : a ≠ c) :
    ∃ x : V, G.Adj a x ∧ ¬ G.Adj b x ∧ x ≠ b ∧ x ≠ a ∧ x ≠ c := by
  classical
  by_contra! hall
  have hsub : (G.neighborFinset a).erase b ⊂ (G.neighborFinset b).erase a := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx ⊢
      have hxa : x ≠ a := hx.2.ne.symm
      have hxc : x ≠ c := fun h => hnac (h ▸ hx.2)
      exact ⟨hxa, by_contra fun hnbx => hxc (hall x hx.2 hnbx hx.1 hxa)⟩
    · have hcmem : c ∈ (G.neighborFinset b).erase a := by
        simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨hac.symm, hbc⟩
      rw [← heq] at hcmem
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hcmem
      exact hnac hcmem.2
  have hlt := Finset.card_lt_card hsub
  have hb_mem : b ∈ G.neighborFinset a := by simp [hab]
  have ha_mem : a ∈ G.neighborFinset b := by simp [hab.symm]
  have h1 := Finset.card_erase_add_one hb_mem
  have h2 := Finset.card_erase_add_one ha_mem
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1 h2
  omega

end Orderings

/-! ### Section 3.1: Split graphs, PEO verification, and maximum clique size -/

section SplitTheory

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every non-decreasing degree ordering of a split graph is a perfect elimination ordering
(Heggernes–Kratsch 2007). -/
theorem isPerfectElimination_of_isSplit_of_nonDecreasingDeg [Fintype V] {n : ℕ} {σ : Fin n ≃ V}
    (hsplit : G.IsSplit) (hdeg : IsNonDecreasingDeg G σ) :
    G.IsPerfectElimination σ := by
  classical
  obtain ⟨K, I, hKI⟩ := hsplit
  rw [SimpleGraph.isPerfectElimination_iff]
  intro i j k hij hik hjk hadj_ij hadj_ik
  by_contra hnadj_jk
  have hnot_both_K : ¬ (σ j ∈ K ∧ σ k ∈ K) := fun ⟨hjK, hkK⟩ =>
    hnadj_jk (hKI.isClique hjK hkK (fun h => hjk (σ.injective h)))
  have hi_not_I : σ i ∉ I := by
    intro hiI
    have hjK : σ j ∈ K := (hKI.mem_or_mem (σ j)).resolve_right fun hjI =>
      hKI.isIndepSet hiI hjI hadj_ij.ne hadj_ij
    have hkK : σ k ∈ K := (hKI.mem_or_mem (σ k)).resolve_right fun hkI =>
      hKI.isIndepSet hiI hkI hadj_ik.ne hadj_ik
    exact hnot_both_K ⟨hjK, hkK⟩
  have hiK : σ i ∈ K := (hKI.mem_or_mem (σ i)).resolve_right hi_not_I
  -- Helper: if `w ∈ I` is adjacent to `σ i ∈ K` and `deg(σ i) ≤ deg(w)`, then `w` is adjacent to
  -- every vertex of `K` and `σ i` has no other neighbor in `I`.
  have key : ∀ {a b : Fin n}, i < a → a ≠ b → G.Adj (σ i) (σ a) → G.Adj (σ i) (σ b) →
      σ a ∈ I → G.Adj (σ a) (σ b) := by
    intro a b hia hab hadj_ia hadj_ib haI
    let Kf : Finset V := Finset.univ.filter (· ∈ K)
    have hNa_sub : G.neighborFinset (σ a) ⊆ Kf := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hKI.mem_or_mem x).resolve_right fun hxI => hKI.isIndepSet haI hxI hx.ne hx
    have hKi_sub : insert (σ a) (Kf.erase (σ i)) ⊆ G.neighborFinset (σ i) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_erase, Kf, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨hne, hxK⟩
      · exact hadj_ia
      · exact hKI.isClique hiK hxK hne.symm
    have ha_not_Kf : σ a ∉ Kf := by
      simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun haK => Set.disjoint_left.mp hKI.disjoint haK haI
    have hi_Kf : σ i ∈ Kf := by simp [Kf, hiK]
    have hcard_i : Kf.card ≤ G.degree (σ i) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have h1 := Finset.card_le_card hKi_sub
      rw [Finset.card_insert_of_notMem (fun h => ha_not_Kf (Finset.mem_of_mem_erase h)),
        Finset.card_erase_add_one hi_Kf] at h1
      exact h1
    have hcard_a : G.degree (σ a) ≤ Kf.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hNa_sub
    have hdeg_le : G.degree (σ i) ≤ G.degree (σ a) := hdeg (le_of_lt hia)
    have hNa_eq : G.neighborFinset (σ a) = Kf :=
      Finset.eq_of_subset_of_card_le hNa_sub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    have hNi_eq : insert (σ a) (Kf.erase (σ i)) = G.neighborFinset (σ i) :=
      Finset.eq_of_subset_of_card_le hKi_sub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          Finset.card_insert_of_notMem (fun h => ha_not_Kf (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hi_Kf]; omega)
    have hb_mem : σ b ∈ insert (σ a) (Kf.erase (σ i)) := by
      rw [hNi_eq, SimpleGraph.mem_neighborFinset]; exact hadj_ib
    simp only [Finset.mem_insert, Finset.mem_erase] at hb_mem
    rcases hb_mem with hba | ⟨_, hbKf⟩
    · exact absurd (σ.injective hba.symm) hab
    · rw [← SimpleGraph.mem_neighborFinset, hNa_eq]; exact hbKf
  rcases hKI.mem_or_mem (σ j) with hjK | hjI
  · have hkI : σ k ∈ I := (hKI.mem_or_mem (σ k)).resolve_left fun hkK => hnot_both_K ⟨hjK, hkK⟩
    exact hnadj_jk (key hik hjk.symm hadj_ik hadj_ij hkI).symm
  · exact hnadj_jk (key hij hjk hadj_ij hadj_ik hjI)

/-- **Correctness of Algorithm 1 (`algo:peo`) / Golumbic Theorem 4.5**: an ordering `σ` is a
perfect elimination ordering iff for every vertex `i` with `H(v_i) ≠ ∅`, its minimum higher
neighbor `u = min H(v_i)` is adjacent to every other vertex in `H(v_i)`. -/
theorem isPerfectElimination_iff_minHigherAdj {n : ℕ} (σ : Fin n ≃ V) :
    G.IsPerfectElimination σ ↔
      ∀ (i : Fin n) (hne : (higherNeighbors G σ i).Nonempty),
        let u := (higherNeighbors G σ i).min' hne
        ∀ x ∈ higherNeighbors G σ i, x ≠ u → x ∈ higherNeighbors G σ u := by
  constructor
  · intro hpeo i hne u x hx hxu
    have hu : u ∈ higherNeighbors G σ i := Finset.min'_mem _ hne
    have hule : u ≤ x := Finset.min'_le _ x hx
    have hult : u < x := lt_of_le_of_ne hule hxu.symm
    rw [mem_higherNeighbors] at hu hx ⊢
    exact ⟨hult, (SimpleGraph.isPerfectElimination_iff.mp hpeo) hu.1 hx.1 hxu.symm hu.2 hx.2⟩
  · intro hcheck
    -- Prove by downward induction on `i.val` that `H(v_i)` is pairwise adjacent.
    suffices hdown : ∀ (d : ℕ) (i : Fin n), n - i.val = d →
        ∀ ⦃j k : Fin n⦄, j ∈ higherNeighbors G σ i → k ∈ higherNeighbors G σ i → j ≠ k →
          G.Adj (σ j) (σ k) by
      rw [SimpleGraph.isPerfectElimination_iff]
      intro i j k hij hik hjk hadj_ij hadj_ik
      exact hdown (n - i.val) i rfl
        (mem_higherNeighbors.mpr ⟨hij, hadj_ij⟩)
        (mem_higherNeighbors.mpr ⟨hik, hadj_ik⟩) hjk
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
        intro i hd j k hj hk hjk
        have hne : (higherNeighbors G σ i).Nonempty := ⟨j, hj⟩
        set u := (higherNeighbors G σ i).min' hne
        have hu : u ∈ higherNeighbors G σ i := Finset.min'_mem _ hne
        have hiu : i < u := (mem_higherNeighbors.mp hu).1
        by_cases hju : j = u
        · subst hju
          have hk' := hcheck i hne k hk hjk.symm
          exact (mem_higherNeighbors.mp hk').2
        · by_cases hku : k = u
          · subst hku
            have hj' := hcheck i hne j hj hjk
            exact (mem_higherNeighbors.mp hj').2.symm
          · have hj' := hcheck i hne j hj hju
            have hk' := hcheck i hne k hk hku
            have hlt : n - u.val < d := by
              have : i.val < u.val := hiu
              have : u.val < n := u.isLt
              omega
            exact ih (n - u.val) hlt u rfl hj' hk' hjk

/-- **NO-certificate extraction when `α` is not a PEO (Section 3.1, lines 141–150)**:
given a non-decreasing degree ordering `σ` and violating indices `i < j < k` with
`σ i ~ σ j`, `σ i ~ σ k`, `¬ (σ j ~ σ k)`, there exists an induced `C_4`, `C_5`, or `2K_2`. -/
theorem nonPEO_forbidden_split [Fintype V] {n : ℕ} {σ : Fin n ≃ V}
    (hdeg : IsNonDecreasingDeg G σ) {i j k : Fin n}
    (hij : i < j) (hjk : j < k)
    (h_ij : G.Adj (σ i) (σ j)) (h_ik : G.Adj (σ i) (σ k)) (hn_jk : ¬ G.Adj (σ j) (σ k)) :
    Nonempty (cycleGraph 4 ↪g G) ∨ Nonempty (cycleGraph 5 ↪g G) ∨ Nonempty (twoK2Graph ↪g G) := by
  have hne_jk : σ j ≠ σ k := fun h => ne_of_lt hjk (σ.injective h)
  by_cases hC4 : ∃ z : V, z ≠ σ i ∧ G.Adj z (σ j) ∧ G.Adj z (σ k) ∧ ¬ G.Adj z (σ i)
  · obtain ⟨z, hzi, hzj, hzk, hnzi⟩ := hC4
    exact Or.inl ⟨cycleFourEmbedding h_ij hzj.symm hzk h_ik.symm
      (fun h => hnzi h.symm) hn_jk hzi.symm hne_jk⟩
  · push Not at hC4
    obtain ⟨x, hxj, hnxi, hxne_i, _, _⟩ :=
      exists_private_neighbor_of_degree_le (hdeg (le_of_lt hij)) h_ij.symm h_ik
        (fun h => hn_jk h) hne_jk
    have hnxk : ¬ G.Adj x (σ k) := fun hxk =>
      hnxi (hC4 x hxne_i hxj.symm hxk).symm
    obtain ⟨y, hyk, hnyi, hyne_i, _, _⟩ :=
      exists_private_neighbor_of_degree_le (hdeg (le_of_lt (hij.trans hjk))) h_ik.symm h_ij
        (fun h => hn_jk h.symm) hne_jk.symm
    have hnyj : ¬ G.Adj y (σ j) := fun hyj =>
      hnyi (hC4 y hyne_i hyj hyk.symm).symm
    by_cases hxy : G.Adj x y
    · exact Or.inr (Or.inl ⟨cycleFiveEmbedding h_ij.symm h_ik hyk hxy.symm hxj.symm
        hn_jk (fun h => hnyj h.symm) hnyi hnxi (fun h => hnxk h.symm)⟩)
    · exact Or.inr (Or.inr ⟨twoK2GraphEmbedding hxj hyk hn_jk (fun h => hnyj h.symm)
        hnxk hxy⟩)

/-- **Maximum clique size of a chordal graph via a PEO (repaired Algorithm 2 / Golumbic Thm 4.17)**:
for any graph `G` with a PEO `σ : Fin n ≃ V`, `G.cliqueNum` equals `0` if `n = 0`, and otherwise
equals `max_i ((higherNeighbors G σ i).card + 1)`. -/
theorem cliqueNum_eq_sup_higherNeighbors_add_one {n : ℕ} {σ : Fin n ≃ V}
    (hpeo : G.IsPerfectElimination σ) :
    G.cliqueNum = Finset.univ.sup (fun i : Fin n => (higherNeighbors G σ i).card + 1) := by
  classical
  have : Fintype V := Fintype.ofEquiv (Fin n) σ
  apply le_antisymm
  · obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
    by_cases hCempty : C = ∅
    · rw [← hC.card_eq, hCempty, Finset.card_empty]; exact Nat.zero_le _
    · have hCne : (C.image σ.symm).Nonempty :=
        (Finset.nonempty_iff_ne_empty.mpr hCempty).image _
      set i₀ := (C.image σ.symm).min' hCne
      have hi₀_mem : σ i₀ ∈ C := by
        obtain ⟨v, hvC, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hCne)
        have hi₀_eq : i₀ = σ.symm v := hveq.symm
        rw [hi₀_eq, σ.apply_symm_apply]; exact hvC
      have hsub : C ⊆ insert (σ i₀) ((higherNeighbors G σ i₀).image σ) := by
        intro v hvC
        by_cases hveq : v = σ i₀
        · simp [hveq]
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨σ.symm v, ?_,
          σ.apply_symm_apply v⟩)
          rw [mem_higherNeighbors, σ.apply_symm_apply]
          have hle : i₀ ≤ σ.symm v := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hvC)
          have hne : i₀ ≠ σ.symm v := fun h => hveq (by rw [← σ.apply_symm_apply v, ← h])
          exact ⟨lt_of_le_of_ne hle hne, hC.isClique hi₀_mem hvC (Ne.symm hveq)⟩
      have hcard : C.card ≤ (higherNeighbors G σ i₀).card + 1 := by
        calc C.card ≤ (insert (σ i₀) ((higherNeighbors G σ i₀).image σ)).card :=
              Finset.card_le_card hsub
          _ ≤ ((higherNeighbors G σ i₀).image σ).card + 1 := Finset.card_insert_le _ _
          _ = (higherNeighbors G σ i₀).card + 1 := by
              rw [Finset.card_image_of_injective _ σ.injective]
      rw [← hC.card_eq]
      exact hcard.trans (Finset.le_sup (f := fun i : Fin n => (higherNeighbors G σ i).card + 1)
        (Finset.mem_univ i₀))
  · refine Finset.sup_le fun i _ => ?_
    let S : Finset V := insert (σ i) ((higherNeighbors G σ i).image σ)
    have hSclique : G.IsClique (S : Set V) := by
      intro x hx y hy hxy
      simp only [S, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
        Set.mem_image, Finset.mem_coe, mem_higherNeighbors] at hx hy
      rcases hx with rfl | ⟨j, ⟨hij, hadj_ij⟩, rfl⟩
      · rcases hy with rfl | ⟨k, ⟨hik, hadj_ik⟩, rfl⟩
        · exact absurd rfl hxy
        · exact hadj_ik
      · rcases hy with rfl | ⟨k, ⟨hik, hadj_ik⟩, rfl⟩
        · exact hadj_ij.symm
        · exact (SimpleGraph.isPerfectElimination_iff.mp hpeo) hij hik
            (fun h => hxy (congrArg σ h)) hadj_ij hadj_ik
    have hnotmem : σ i ∉ (higherNeighbors G σ i).image σ := by
      simp only [Finset.mem_image, mem_higherNeighbors, not_exists, not_and]
      intro j hj hjeq
      have := σ.injective hjeq
      exact lt_irrefl i (this ▸ hj.1)
    have hcard : S.card = (higherNeighbors G σ i).card + 1 := by
      simp only [S, Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ σ.injective]
    rw [← hcard]
    exact hSclique.card_le_cliqueNum

/-- Literal output of `algo:maximumclique` (`main.tex` L228–250): pushes `|H(v_i)| - 1` whenever
`H(v_i) ≠ ∅` and takes the maximum over received messages (with initial `χ = 0`). -/
def literalAlgo2Output {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (σ : Fin n ≃ Fin n) : ℕ :=
  Finset.univ.sup fun i : Fin n =>
    if (higherNeighbors H σ i).Nonempty then (higherNeighbors H σ i).card - 1 else 0

/-- **Compiling counterexample to literal Algorithm 2 (`main.tex` L228–250)**: on `K_2` (a split
graph with `cliqueNum = 2`), pushing `|H(v_i)| - 1` returns `0 ≠ 2`. -/
theorem algo_maximumclique_literal_counterexample :
    (⊤ : SimpleGraph (Fin 2)).IsSplit ∧
      (⊤ : SimpleGraph (Fin 2)).IsPerfectElimination (Equiv.refl (Fin 2)) ∧
      (⊤ : SimpleGraph (Fin 2)).cliqueNum = 2 ∧
      literalAlgo2Output (⊤ : SimpleGraph (Fin 2)) (Equiv.refl (Fin 2)) = 0 := by
  refine ⟨SimpleGraph.isSplit_top, ?_, ?_, ?_⟩
  · rw [SimpleGraph.isPerfectElimination_iff]
    intro i j k _ _ hjk _ _
    exact hjk
  · have htop : (⊤ : SimpleGraph (Fin 2)).IsNClique 2 Finset.univ := by
      refine ⟨fun x _ y _ hxy => hxy, by simp⟩
    exact le_antisymm
      (by
        obtain ⟨C, hC⟩ := (⊤ : SimpleGraph (Fin 2)).exists_isNClique_cliqueNum
        rw [← hC.card_eq]
        exact le_trans (Finset.card_le_univ C) (by simp))
      (by
        have hle := htop.isClique.card_le_cliqueNum
        rw [htop.card_eq] at hle
        exact hle)
  · decide

/-- In any split graph with non-decreasing degree ordering `σ : Fin n ≃ V` and `k = G.cliqueNum`,
the `k` highest-ranked vertices form a clique and the remaining `n - k` vertices form an
independent set (Section 3.1, lines 153–165). -/
theorem isSplitPartition_top_cliqueNum_of_isSplit [Fintype V] {n : ℕ} {σ : Fin n ≃ V}
    (hsplit : G.IsSplit) (hdeg : IsNonDecreasingDeg G σ) :
    G.IsSplitPartition
      {v : V | n - G.cliqueNum ≤ (σ.symm v).val}
      {v : V | (σ.symm v).val < n - G.cliqueNum} := by
  classical
  set k := G.cliqueNum
  have hk_le : k ≤ n := by
    obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
    calc k = C.card := hC.card_eq.symm
      _ ≤ Fintype.card V := Finset.card_le_univ C
      _ = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr σ.symm
  obtain ⟨K₀, I₀, hKI₀⟩ := hsplit
  -- Obtain a maximum clique `K` of size `k` contained in a split partition `(K, Kᶜ)`.
  have hex_max : ∃ K : Finset V, K.card = k ∧ G.IsSplitPartition (K : Set V) (K : Set V)ᶜ := by
    let K₀f : Finset V := Finset.univ.filter (· ∈ K₀)
    have hK₀_coe : (K₀f : Set V) = K₀ := by ext v; simp [K₀f]
    have hK₀_clq : G.IsClique (K₀f : Set V) := hK₀_coe ▸ hKI₀.isClique
    have hK₀_card : K₀f.card ≤ k := hK₀_clq.card_le_cliqueNum
    by_cases hlt : K₀f.card < k
    · -- Some vertex `w ∈ I₀` must be adjacent to all of `K₀` so `K₀ ∪ {w}` has size `k`.
      obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
      have hC_sub : (C \ K₀f).card ≤ 1 := by
        by_contra hgt
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hgt)
        have huI : u ∈ I₀ := (hKI₀.mem_or_mem u).resolve_left fun h =>
          (Finset.mem_sdiff.mp hu).2 (by simp [K₀f, h])
        have hvI : v ∈ I₀ := (hKI₀.mem_or_mem v).resolve_left fun h =>
          (Finset.mem_sdiff.mp hv).2 (by simp [K₀f, h])
        exact hKI₀.isIndepSet huI hvI huv
          (hC.isClique (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 huv)
      have hC_inter : C.card = (C ∩ K₀f).card + (C \ K₀f).card :=
        (Finset.card_inter_add_card_sdiff C K₀f).symm
      have h1 : (C ∩ K₀f).card ≤ K₀f.card := Finset.card_le_card Finset.inter_subset_right
      have hC_card : C.card = k := hC.card_eq
      have hK₀_eq : K₀f.card = k - 1 := by omega
      have hC_sdiff_one : (C \ K₀f).card = 1 := by omega
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hC_sdiff_one
      have hw_mem : w ∈ C \ K₀f := by simp [hw_eq]
      have hsub_K₀ : K₀f ⊆ C := by
        have hce : (C ∩ K₀f).card = K₀f.card := by omega
        have heq : C ∩ K₀f = K₀f := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hce.ge
        rw [← heq]; exact Finset.inter_subset_left
      refine ⟨C, hC_card, SimpleGraph.isSplitPartition_compl_right_iff.mpr ⟨hC.isClique, ?_⟩⟩
      exact hKI₀.isIndepSet.mono fun x hxC =>
        (hKI₀.mem_or_mem x).resolve_left fun hxK₀ =>
          hxC (Finset.mem_coe.mpr (hsub_K₀ (by simp [K₀f, hxK₀])))
    · refine ⟨K₀f, by omega, ?_⟩
      have hI₀_eq : (K₀f : Set V)ᶜ = I₀ := by rw [hK₀_coe]; exact hKI₀.eq_compl_right.symm
      rw [hI₀_eq, hK₀_coe]; exact hKI₀
  obtain ⟨K, hKcard, hKpart⟩ := hex_max
  -- Every `u ∈ K` has `deg(u) ≥ k - 1`, and every `v ∉ K` has `deg(v) ≤ k - 1`.
  have hdeg_K : ∀ u ∈ K, k - 1 ≤ G.degree u := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : K.erase u ⊆ G.neighborFinset u := fun x hx => by
      rw [SimpleGraph.mem_neighborFinset]
      exact hKpart.isClique hu (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hu, hKcard] at this
    exact this
  have hdeg_I : ∀ v ∉ K, G.degree v ≤ k - 1 := by
    intro v hv
    by_contra hgt
    have hsub : G.neighborFinset v ⊆ K := fun x hx => by
      rw [SimpleGraph.mem_neighborFinset] at hx
      by_contra hxK
      exact hKpart.isIndepSet hv hxK hx.ne hx
    have hle : G.degree v ≤ K.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    have heq : G.neighborFinset v = K := Finset.eq_of_subset_of_card_le hsub (by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; omega)
    have hbig : G.IsClique ((insert v K : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hxK
      · rcases hy with rfl | hyK
        · exact absurd rfl hxy
        · rw [← SimpleGraph.mem_neighborFinset, heq]; exact hyK
      · rcases hy with hvy | hyK
        · subst hvy; exact ((SimpleGraph.mem_neighborFinset G y x).mp (heq.symm ▸ hxK)).symm
        · exact hKpart.isClique hxK hyK hxy
    have hcard_big : (insert v K).card ≤ k := hbig.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem hv, hKcard] at hcard_big
    omega
  let Ktop : Set V := {v : V | n - k ≤ (σ.symm v).val}
  let Ibot : Set V := {v : V | (σ.symm v).val < n - k}
  have hdisj : Disjoint Ktop Ibot := by
    rw [Set.disjoint_left]
    intro v hv1 hv2
    simp only [Ktop, Ibot, Set.mem_ofPred_eq] at hv1 hv2
    omega
  have huniv : Ktop ∪ Ibot = Set.univ := by
    ext v; simp only [Ktop, Ibot, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega
  have hstrict_K : ∀ u ∈ K, k ≤ G.degree u → u ∈ Ktop := by
    intro u hu hdu
    by_contra hu_not
    simp only [Ktop, Set.mem_ofPred_eq, not_le] at hu_not
    let topFin : Finset V := (Finset.univ.filter fun i : Fin n => n - k ≤ i.val).image σ
    have htop_sub : insert u topFin ⊆ K := by
      intro x hx
      simp only [Finset.mem_insert, topFin, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact hu
      · by_contra hxi
        have hle1 : G.degree (σ i) ≤ k - 1 := hdeg_I (σ i) hxi
        have hle2 : G.degree u ≤ G.degree (σ i) := by
          have : σ.symm u ≤ i := Fin.le_def.mpr (by omega)
          have h := hdeg this; dsimp only at h; rwa [σ.apply_symm_apply] at h
        omega
    have hu_not_top : u ∉ topFin := by
      simp only [topFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and]
      intro i hi heq
      have : σ.symm u = i := by rw [← heq, σ.symm_apply_apply]
      omega
    have htop_card : topFin.card = k := by
      rw [Finset.card_image_of_injective _ σ.injective]
      have hbij : (Finset.univ.filter fun i : Fin n => n - k ≤ i.val).card =
          (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun i hi => ⟨i.val - (n - k), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          simp only [Fin.mk.injEq] at hab
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨n - k + j.val, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · ext; simp
      simpa using hbij
    have hcard_le := Finset.card_le_card htop_sub
    rw [Finset.card_insert_of_notMem hu_not_top, htop_card, hKcard] at hcard_le
    omega
  by_cases hKeq : (K : Set V) = Ktop
  · have hIeq : (K : Set V)ᶜ = Ibot := by
      rw [hKeq]; ext v; simp only [Ktop, Ibot, Set.mem_compl_iff, Set.mem_ofPred_eq]; omega
    rw [hIeq, hKeq] at hKpart
    exact hKpart
  · have hKtop_fin_card : (Finset.univ.filter fun v : V => v ∈ Ktop).card = k := by
      have hbij : (Finset.univ.filter fun v : V => v ∈ Ktop).card =
          (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun v hv => ⟨(σ.symm v).val - (n - k), by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ktop, Set.mem_ofPred_eq] at hv
            have := (σ.symm v).isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ktop, Set.mem_ofPred_eq] at ha hb
          simp only [Fin.mk.injEq] at hab
          exact σ.symm.injective (Fin.ext (by omega))
        · intro j _
          refine ⟨σ ⟨n - k + j.val, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Ktop, Set.mem_ofPred_eq,
              σ.symm_apply_apply]; omega
          · ext; simp
      simpa using hbij
    have hex_u₀ : ∃ u₀ ∈ K, u₀ ∉ Ktop := by
      by_contra! hall
      have hsub : K ⊆ Finset.univ.filter (fun v : V => v ∈ Ktop) := fun v hv =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hall v hv⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      apply hKeq
      ext v
      have := congrArg (v ∈ ·) heq
      simpa using this
    obtain ⟨u₀, hu₀K, hu₀_notTop⟩ := hex_u₀
    have hu₀_deg : G.degree u₀ = k - 1 := by
      have h1 := hdeg_K u₀ hu₀K
      have h2 : ¬ k ≤ G.degree u₀ := fun h => hu₀_notTop (hstrict_K u₀ hu₀K h)
      omega
    have hK_others : ∀ u ∈ K, u ≠ u₀ → u ∈ Ktop := by
      intro u hu hne
      by_contra hu_notTop
      have hex_v : ∃ v, v ∈ Ktop ∧ v ∉ K := by
        by_contra! hall
        have hsub : Finset.univ.filter (fun v : V => v ∈ Ktop) ⊆ K := fun v hv =>
          hall v (Finset.mem_filter.mp hv).2
        have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
        apply hKeq
        ext v
        have := congrArg (v ∈ ·) heq
        simpa using this.symm
      obtain ⟨v, hvTop, hvK⟩ := hex_v
      have hv_deg : G.degree v = k - 1 := by
        have h1 := hdeg_I v hvK
        have h2 : G.degree u₀ ≤ G.degree v := by
          simp only [Ktop, Set.mem_ofPred_eq, not_le] at hvTop hu₀_notTop
          have : σ.symm u₀ ≤ σ.symm v := Fin.le_def.mpr (by omega)
          have h := hdeg this; dsimp only at h; rwa [σ.apply_symm_apply, σ.apply_symm_apply] at h
        omega
      have hv_sub : G.neighborFinset v ⊆ K := fun x hx => by
        rw [SimpleGraph.mem_neighborFinset] at hx
        by_contra hxK; exact hKpart.isIndepSet hvK hxK hx.ne hx
      have hdiff_card : (K \ G.neighborFinset v).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hv_sub,
          SimpleGraph.card_neighborFinset_eq_degree, hKcard, hv_deg]
        have : 1 ≤ k := by
          have : 0 < K.card := Finset.card_pos.mpr ⟨u₀, hu₀K⟩; omega
        omega
      -- Neither `u₀` nor `u` can be adjacent to `v` (else its degree would be `≥ k`, placing it in
      -- `Ktop`).
      have hnv : ∀ x ∈ K, x ∉ Ktop → ¬ G.Adj v x := by
        intro x hxK hxnotTop hvx
        have hsubx : insert v (K.erase x) ⊆ G.neighborFinset x := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_erase] at hy
          rcases hy with rfl | ⟨hyne, hyK⟩
          · exact hvx.symm
          · exact hKpart.isClique hxK hyK hyne.symm
        have hv_not : v ∉ K.erase x := fun h => hvK (Finset.mem_of_mem_erase h)
        have hdegx : k ≤ G.degree x := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have := Finset.card_le_card hsubx
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_erase_of_mem hxK, hKcard] at this
          have : 1 ≤ k := by
            have : 0 < K.card := Finset.card_pos.mpr ⟨u₀, hu₀K⟩; omega
          omega
        exact hxnotTop (hstrict_K x hxK hdegx)
      have hu₀_in : u₀ ∈ K \ G.neighborFinset v :=
        Finset.mem_sdiff.mpr ⟨hu₀K, by simp [hnv u₀ hu₀K hu₀_notTop]⟩
      have hu_in : u ∈ K \ G.neighborFinset v :=
        Finset.mem_sdiff.mpr ⟨hu, by simp [hnv u hu hu_notTop]⟩
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff_card
      rw [hz, Finset.mem_singleton] at hu₀_in hu_in
      exact hne (hu_in.trans hu₀_in.symm)
    -- Therefore `K \ {u₀} ⊆ Ktop`! Since `|K \ {u₀}| = k - 1` and `|Ktop| = k`,
    -- `Ktop = insert w₀ (K \ {u₀})` for a unique `w₀ ∈ Ktop \ K`, and `N(w₀) = K \ {u₀}`!
    have hKerase_sub : K.erase u₀ ⊆ Finset.univ.filter (fun v : V => v ∈ Ktop) := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        hK_others u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)⟩
    have hKtop_sdiff : ((Finset.univ.filter (fun v : V => v ∈ Ktop)) \ K.erase u₀).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKerase_sub, hKtop_fin_card,
        Finset.card_erase_of_mem hu₀K, hKcard]
      have : 1 ≤ k := by
        have : 0 < K.card := Finset.card_pos.mpr ⟨u₀, hu₀K⟩; omega
      omega
    obtain ⟨w₀, hw₀_eq⟩ := Finset.card_eq_one.mp hKtop_sdiff
    have hw₀_mem : w₀ ∈ (Finset.univ.filter (fun v : V => v ∈ Ktop)) \ K.erase u₀ := by
      simp [hw₀_eq]
    have hw₀Top : w₀ ∈ Ktop := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₀_mem).1).2
    have hw₀_notK : w₀ ∉ K := fun hwK => by
      by_cases heq : w₀ = u₀
      · exact hu₀_notTop (heq ▸ hw₀Top)
      · exact (Finset.mem_sdiff.mp hw₀_mem).2 (Finset.mem_erase.mpr ⟨heq, hwK⟩)
    have hKtop_eq : Ktop = insert w₀ ((K.erase u₀ : Finset V) : Set V) := by
      ext v
      constructor
      · intro hvTop
        by_cases hv : v ∈ K.erase u₀
        · exact Or.inr hv
        · left
          have hmem : v ∈ (Finset.univ.filter (fun x : V => x ∈ Ktop)) \ K.erase u₀ :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvTop⟩, hv⟩
          rw [hw₀_eq, Finset.mem_singleton] at hmem
          exact hmem
      · rintro (rfl | hv)
        · exact hw₀Top
        · exact (Finset.mem_filter.mp (hKerase_sub hv)).2
    -- Every `v ∈ K \ {u₀}` is adjacent to `w₀` (since `deg(w₀) = k - 1`, `N(w₀) ⊆ K`, and `¬ w₀ ~
    -- u₀`).
    have hnw₀u₀ : ¬ G.Adj w₀ u₀ := by
      intro hadj
      have hsubx : insert w₀ (K.erase u₀) ⊆ G.neighborFinset u₀ := by
        intro y hy
        rw [SimpleGraph.mem_neighborFinset]
        simp only [Finset.mem_insert, Finset.mem_erase] at hy
        rcases hy with rfl | ⟨hyne, hyK⟩
        · exact hadj.symm
        · exact hKpart.isClique hu₀K hyK hyne.symm
      have hw₀_not : w₀ ∉ K.erase u₀ := fun h => hw₀_notK (Finset.mem_of_mem_erase h)
      have hk1 : 1 ≤ k := by
        have : 0 < K.card := Finset.card_pos.mpr ⟨u₀, hu₀K⟩; omega
      have hdeg_ge : k ≤ G.degree u₀ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have := Finset.card_le_card hsubx
        rw [Finset.card_insert_of_notMem hw₀_not, Finset.card_erase_of_mem hu₀K, hKcard] at this
        omega
      omega
    have hw₀_deg : G.degree w₀ = k - 1 := by
      have h1 := hdeg_I w₀ hw₀_notK
      have h2 : G.degree u₀ ≤ G.degree w₀ := by
        simp only [Ktop, Set.mem_ofPred_eq, not_le] at hw₀Top hu₀_notTop
        have : σ.symm u₀ ≤ σ.symm w₀ := Fin.le_def.mpr (by omega)
        have h := hdeg this; dsimp only at h; rwa [σ.apply_symm_apply, σ.apply_symm_apply] at h
      omega
    have hw₀_nbrs : G.neighborFinset w₀ = K.erase u₀ := by
      have hsub : G.neighborFinset w₀ ⊆ K.erase u₀ := fun x hx => by
        rw [SimpleGraph.mem_neighborFinset] at hx
        have hxK : x ∈ K := by
          by_contra hxK; exact hKpart.isIndepSet hw₀_notK hxK hx.ne hx
        exact Finset.mem_erase.mpr ⟨fun h => hnw₀u₀ (h ▸ hx), hxK⟩
      exact Finset.eq_of_subset_of_card_le hsub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu₀K, hKcard,
          hw₀_deg])
    -- Also `u₀` has NO neighbors outside `K` (since `deg(u₀) = k - 1` and `K \ {u₀} ⊆ N(u₀)`).
    have hu₀_nbrs : G.neighborFinset u₀ = K.erase u₀ := by
      have hsub : K.erase u₀ ⊆ G.neighborFinset u₀ := fun x hx => by
        rw [SimpleGraph.mem_neighborFinset]
        exact hKpart.isClique hu₀K (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu₀K, hKcard,
          hu₀_deg])).symm
    refine ⟨hdisj, huniv, ?_, ?_⟩
    · -- `Ktop = insert w₀ (K.erase u₀)` is a clique!
      change G.IsClique Ktop
      rw [hKtop_eq]
      intro x hx y hy hxy
      rcases hx with rfl | hx'
      · rcases hy with rfl | hy'
        · exact absurd rfl hxy
        · rw [← SimpleGraph.mem_neighborFinset, hw₀_nbrs]; exact hy'
      · rcases hy with rfl | hy'
        · exact ((SimpleGraph.mem_neighborFinset G y x).mp (hw₀_nbrs.symm ▸ hx')).symm
        · exact hKpart.isClique (Finset.mem_of_mem_erase hx') (Finset.mem_of_mem_erase hy') hxy
    · -- `Ibot = Ktopᶜ ⊆ insert u₀ Kᶜ` is an independent set!
      intro x hx y hy hxy hadj
      have hx_notTop : x ∉ Ktop := Set.disjoint_right.mp hdisj hx
      have hy_notTop : y ∉ Ktop := Set.disjoint_right.mp hdisj hy
      by_cases hxK : x ∈ K
      · have hxu₀ : x = u₀ := by
          by_contra hne; exact hx_notTop (hK_others x hxK hne)
        subst hxu₀
        have hy_mem : y ∈ K.erase x := by
          rw [← hu₀_nbrs, SimpleGraph.mem_neighborFinset]; exact hadj
        exact hy_notTop (hK_others y (Finset.mem_of_mem_erase hy_mem)
          (Finset.ne_of_mem_erase hy_mem))
      · by_cases hyK : y ∈ K
        · have hyu₀ : y = u₀ := by
            by_contra hne; exact hy_notTop (hK_others y hyK hne)
          subst hyu₀
          have hx_mem : x ∈ K.erase y := by
            rw [← hu₀_nbrs, SimpleGraph.mem_neighborFinset]; exact hadj.symm
          exact hx_notTop (hK_others x (Finset.mem_of_mem_erase hx_mem)
            (Finset.ne_of_mem_erase hx_mem))
        · exact hKpart.isIndepSet hxK hyK hxy hadj

/-- **NO-certificate extraction when the top `ω(G)` vertices do not form a clique (Section 3.1,
lines 156–160)**: if `σ` is a non-decreasing degree PEO and `n - ω(G) ≤ i < j` with
`¬ G.Adj (σ i) (σ j)`, then there exist `x ∈ L(σ i)` and `z < i` with `z ∈ L(σ j)` such that
`{σ i, σ x, σ j, σ z}` induces `2K_2`. -/
theorem nonClique_top_twoK2 [Fintype V] {n : ℕ} {σ : Fin n ≃ V}
    (hpeo : G.IsPerfectElimination σ) (hdeg : IsNonDecreasingDeg G σ)
    {i j : Fin n} (hi : n - G.cliqueNum ≤ i.val) (hij : i < j) (hnadj : ¬ G.Adj (σ i) (σ j)) :
    ∃ x z : Fin n, x < i ∧ z < i ∧ G.Adj (σ i) (σ x) ∧ G.Adj (σ j) (σ z) ∧
      Nonempty (twoK2Graph ↪g G) := by
  classical
  set k := G.cliqueNum
  obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
  -- Every vertex in `C` has degree ≥ `k - 1`, so at least `k` vertices have degree ≥ `k - 1`.
  -- Hence `deg(σ i) ≥ k - 1` and `deg(σ j) ≥ k - 1`.
  have hdeg_ge : ∀ r : Fin n, n - k ≤ r.val → k - 1 ≤ G.degree (σ r) := by
    intro r hr
    by_contra hlt
    have hCsub : C.image σ.symm ⊆ Finset.univ.filter (fun s : Fin n => r < s) := by
      intro s hs
      obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hle
      have hsr : σ.symm v ≤ r := not_lt.mp hle
      have hdv : k - 1 ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : C.erase v ⊆ G.neighborFinset v := fun w hw => by
          rw [SimpleGraph.mem_neighborFinset]
          exact hC.isClique hvC (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hvC, hC.card_eq] at this
        exact this
      have h := hdeg hsr
      dsimp only at h
      rw [σ.apply_symm_apply] at h
      omega
    have hcard_le := Finset.card_le_card hCsub
    rw [Finset.card_image_of_injective _ σ.symm.injective, hC.card_eq] at hcard_le
    have hfilt_le : (Finset.univ.filter fun s : Fin n => r < s).card ≤ n - 1 - r.val := by
      have hbij : (Finset.univ.filter fun s : Fin n => r < s).card ≤
          (Finset.Ioo r.val n).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun s hs => ?_)
          (fun a _ b _ h => Fin.ext h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ioo] at hs ⊢
        exact ⟨hs, s.isLt⟩
      rw [Nat.card_Ioo] at hbij
      omega
    omega
  have hdegi : k - 1 ≤ G.degree (σ i) := hdeg_ge i hi
  have hdegj : k - 1 ≤ G.degree (σ j) := hdeg_ge j (by omega)
  -- `σ i` has at most `k - 2` neighbors in `{i, ..., n - 1}` (excludes `i` and `j`).
  have hHi_le : (higherNeighbors G σ i).card ≤ k - 2 := by
    have hsub : higherNeighbors G σ i ⊆
        (Finset.univ.filter fun s : Fin n => i < s).erase j := by
      intro s hs
      rw [mem_higherNeighbors] at hs
      refine Finset.mem_erase.mpr ⟨fun h => hnadj (h ▸ hs.2), ?_⟩
      simp [hs.1]
    have h1 := Finset.card_le_card hsub
    have hjmem : j ∈ Finset.univ.filter fun s : Fin n => i < s := by simp [hij]
    have h2 : (Finset.univ.filter fun s : Fin n => i < s).card ≤ k - 1 := by
      have hbij : (Finset.univ.filter fun s : Fin n => i < s).card ≤
          (Finset.Ioo i.val n).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun s hs => ?_)
          (fun a _ b _ h => Fin.ext h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ioo] at hs ⊢
        exact ⟨hs, s.isLt⟩
      rw [Nat.card_Ioo] at hbij
      omega
    rw [Finset.card_erase_of_mem hjmem] at h1
    omega
  have hLi_pos : 0 < (lowerNeighbors G σ i).card := by
    have := card_lower_add_higher (G := G) σ i
    have hk2 : 2 ≤ k := by
      have : i.val < j.val := hij
      have : j.val < n := j.isLt
      omega
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hLi_pos
  rw [mem_lowerNeighbors] at hx
  -- Similarly `σ j` has at most `k - 2` neighbors with index `≥ i` (excludes `i` and `j`).
  have hJge_le : (Finset.univ.filter fun s : Fin n => i ≤ s ∧ G.Adj (σ j) (σ s)).card ≤ k - 2 := by
    have hsub : (Finset.univ.filter fun s : Fin n => i ≤ s ∧ G.Adj (σ j) (σ s)) ⊆
        ((Finset.univ.filter fun s : Fin n => i < s).erase j) := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hne_i : s ≠ i := fun h => hnadj (h ▸ hs.2).symm
      have hne_j : s ≠ j := fun h => G.loopless.irrefl (σ j) (h ▸ hs.2)
      exact Finset.mem_erase.mpr ⟨hne_j, by simp [lt_of_le_of_ne hs.1 hne_i.symm]⟩
    have h1 := Finset.card_le_card hsub
    have hjmem : j ∈ Finset.univ.filter fun s : Fin n => i < s := by simp [hij]
    have h2 : (Finset.univ.filter fun s : Fin n => i < s).card ≤ k - 1 := by
      have hbij : (Finset.univ.filter fun s : Fin n => i < s).card ≤
          (Finset.Ioo i.val n).card := by
        refine Finset.card_le_card_of_injOn Fin.val (fun s hs => ?_)
          (fun a _ b _ h => Fin.ext h)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ioo] at hs ⊢
        exact ⟨hs, s.isLt⟩
      rw [Nat.card_Ioo] at hbij
      omega
    rw [Finset.card_erase_of_mem hjmem] at h1
    omega
  have hJz_pos : 0 < (Finset.univ.filter fun s : Fin n => s < i ∧ G.Adj (σ j) (σ s)).card := by
    have hsum : (Finset.univ.filter fun s : Fin n => s < i ∧ G.Adj (σ j) (σ s)).card +
        (Finset.univ.filter fun s : Fin n => i ≤ s ∧ G.Adj (σ j) (σ s)).card = G.degree (σ j) := by
      have hdisj : Disjoint
          (Finset.univ.filter fun s : Fin n => s < i ∧ G.Adj (σ j) (σ s))
          (Finset.univ.filter fun s : Fin n => i ≤ s ∧ G.Adj (σ j) (σ s)) := by
        rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun s _ => σ s) ?_ (fun _ _ _ _ h => σ.injective h) ?_
      · intro s hs; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          SimpleGraph.mem_neighborFinset] at hs ⊢
        exact hs.elim (fun h => h.2) (fun h => h.2)
      · intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          σ.apply_symm_apply]
        rcases lt_or_ge (σ.symm w) i with hlt | hge
        · exact Or.inl ⟨hlt, hw⟩
        · exact Or.inr ⟨hge, hw⟩
    have hk2 : 2 ≤ k := by
      have : i.val < j.val := hij
      have : j.val < n := j.isLt
      omega
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hJz_pos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
  -- Now verify all 4 non-edges of `{σ i, σ x, σ j, σ z}` via the PEO property!
  have hnxj : ¬ G.Adj (σ x) (σ j) := fun hxj =>
    hnadj ((SimpleGraph.isPerfectElimination_iff.mp hpeo)
      hx.1 (hx.1.trans hij) hij.ne hx.2.symm hxj)
  have hnzi : ¬ G.Adj (σ z) (σ i) := fun hzi =>
    hnadj ((SimpleGraph.isPerfectElimination_iff.mp hpeo)
      hz.1 (hz.1.trans hij) hij.ne hzi hz.2.symm)
  have hnxz : ¬ G.Adj (σ x) (σ z) := by
    intro hxz
    rcases lt_trichotomy x z with hlt | rfl | hgt
    · exact hnzi ((SimpleGraph.isPerfectElimination_iff.mp hpeo) hlt hx.1 hz.1.ne hxz hx.2.symm)
    · exact hnxj hz.2.symm
    · exact hnxj ((SimpleGraph.isPerfectElimination_iff.mp hpeo) hgt (hz.1.trans hij)
        (hx.1.trans hij).ne hxz.symm hz.2.symm)
  exact ⟨x, z, hx.1, hz.1, hx.2, hz.2,
    ⟨twoK2GraphEmbedding hx.2 hz.2 hnadj (fun h => hnzi h.symm) hnxj hnxz⟩⟩

/-- **NO-certificate extraction when the bottom `n - ω(G)` vertices are not independent (Sec. 3.1,
lines 164–172)**: if `σ` is a non-decreasing degree PEO, `K = {σ r | n - ω(G) ≤ r}` is a clique of
size `k = ω(G)`, `i < j < n - k` has `G.Adj (σ i) (σ j)`, and `{σ r | i < r < n - k}` is an
independent set, then there exist `y ∈ K \ N(σ j)` and `z ∈ N(y) \ (N(σ j) ∪ N(σ i))` such that
`{σ i, σ j, y, z}` induces `2K_2`. -/
theorem nonIndep_bottom_twoK2 [Fintype V] {n : ℕ} {σ : Fin n ≃ V}
    (hpeo : G.IsPerfectElimination σ) (hdeg : IsNonDecreasingDeg G σ)
    (hKclq : G.IsClique {v : V | n - G.cliqueNum ≤ (σ.symm v).val})
    {i j : Fin n} (hij : i < j) (hj : j.val < n - G.cliqueNum)
    (hadj_ij : G.Adj (σ i) (σ j))
    (hrest_indep : G.IsIndepSet {v : V | i < σ.symm v ∧ (σ.symm v).val < n - G.cliqueNum}) :
    ∃ y z : V, n - G.cliqueNum ≤ (σ.symm y).val ∧ ¬ G.Adj y (σ j) ∧ ¬ G.Adj y (σ i) ∧
      G.Adj y z ∧ ¬ G.Adj z (σ j) ∧ ¬ G.Adj z (σ i) ∧ Nonempty (twoK2Graph ↪g G) := by
  classical
  set k := G.cliqueNum
  let Kf : Finset V := Finset.univ.filter fun v : V => n - k ≤ (σ.symm v).val
  have hKcard : Kf.card = k := by
    have hk_le : k ≤ n := by omega
    have hbij : Kf.card = (Finset.univ : Finset (Fin k)).card := by
      refine Finset.card_bij (fun v hv => ⟨(σ.symm v).val - (n - k), by
          simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have := (σ.symm v).isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro a ha b hb hab
        simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        simp only [Fin.mk.injEq] at hab
        exact σ.symm.injective (Fin.ext (by omega))
      · intro r _
        refine ⟨σ ⟨n - k + r.val, by omega⟩, ?_, ?_⟩
        · simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and, σ.symm_apply_apply]; omega
        · ext; simp
    simpa using hbij
  let M : Finset V := Kf.filter fun y => ¬ G.Adj y (σ j)
  -- Since `Kf` is a clique of size `k = ω(G)` and `σ j ∉ Kf`, `M` is nonempty!
  have hM_ne : M.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall : ∀ y ∈ Kf, G.Adj (σ j) y := fun y hy => by
      by_contra hn
      exact Finset.notMem_empty y (hemp ▸ Finset.mem_filter.mpr ⟨hy, fun h => hn h.symm⟩)
    have hbig : G.IsClique ((insert (σ j) Kf : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | haK
      · rcases hb with rfl | hbK
        · exact absurd rfl hab
        · exact hall b hbK
      · rcases hb with rfl | hbK
        · exact (hall a haK).symm
        · exact hKclq (Finset.mem_filter.mp haK).2 (Finset.mem_filter.mp hbK).2 hab
    have hj_notK : σ j ∉ Kf := by
      simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and, σ.symm_apply_apply]
      omega
    have hle := hbig.card_le_cliqueNum
    rw [Finset.card_insert_of_notMem hj_notK, hKcard] at hle
    omega
  -- Every `y ∈ M` is also non-adjacent to `σ i` (by PEO at `i < j < σ.symm y`).
  have hM_not_i : ∀ y ∈ M, ¬ G.Adj y (σ i) := by
    intro y hy hyi
    obtain ⟨hyK, hnyj⟩ := Finset.mem_filter.mp hy
    have hy_ge : n - k ≤ (σ.symm y).val := (Finset.mem_filter.mp hyK).2
    have hiy : i < σ.symm y := Fin.lt_def.mpr (by omega)
    have hjy : j < σ.symm y := Fin.lt_def.mpr (by omega)
    have hadj := (SimpleGraph.isPerfectElimination_iff.mp hpeo) hij hiy hjy.ne hadj_ij
      (by simpa using hyi.symm)
    rw [σ.apply_symm_apply] at hadj
    exact hnyj hadj.symm
  by_cases hM2 : 2 ≤ M.card
  · -- Pick two distinct `y, z ∈ M`: both are in `K`, hence adjacent and non-adjacent to `σ i, σ j`.
    obtain ⟨y, hyM, z, hzM, hyz⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
    obtain ⟨hyK, hnyj⟩ := Finset.mem_filter.mp hyM
    obtain ⟨hzK, hnzj⟩ := Finset.mem_filter.mp hzM
    have hy_ge : n - k ≤ (σ.symm y).val := (Finset.mem_filter.mp hyK).2
    have hz_ge : n - k ≤ (σ.symm z).val := (Finset.mem_filter.mp hzK).2
    have hadj_yz : G.Adj y z := hKclq hy_ge hz_ge hyz
    have hnyi := hM_not_i y hyM
    have hnzi := hM_not_i z hzM
    exact ⟨y, z, hy_ge, hnyj, hnyi, hadj_yz, hnzj, hnzi,
      ⟨twoK2GraphEmbedding hadj_ij hadj_yz (fun h => hnyi h.symm) (fun h => hnzi h.symm)
        (fun h => hnyj h.symm) (fun h => hnzj h.symm)⟩⟩
  · -- `|M| = 1`: `M = {y}`. Then `σ j` is adjacent to `K \ {y}` (`k - 1` vertices) AND `σ i`,
    -- so `deg(σ j) ≥ k`. Since `j < σ.symm y`, `deg(y) ≥ k`, so `y` has a neighbor `z ∉ K`!
    have hM1 : M.card = 1 := by
      have := Finset.card_pos.mpr hM_ne
      omega
    obtain ⟨y, hMeq⟩ := Finset.card_eq_one.mp hM1
    have hyM : y ∈ M := by simp [hMeq]
    obtain ⟨hyK, hnyj⟩ := Finset.mem_filter.mp hyM
    have hy_ge : n - k ≤ (σ.symm y).val := (Finset.mem_filter.mp hyK).2
    have hnyi := hM_not_i y hyM
    have hsub_j : insert (σ i) (Kf.erase y) ⊆ G.neighborFinset (σ j) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨hxy, hxK⟩
      · exact hadj_ij.symm
      · by_contra hnjx
        have hxM : x ∈ M := Finset.mem_filter.mpr ⟨hxK, fun h => hnjx h.symm⟩
        rw [hMeq, Finset.mem_singleton] at hxM
        exact hxy hxM
    have hi_notK : σ i ∉ Kf.erase y := fun h => by
      have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2
      rw [σ.symm_apply_apply] at this
      have : i.val < j.val := hij
      omega
    have hdeg_j : k ≤ G.degree (σ j) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have := Finset.card_le_card hsub_j
      rw [Finset.card_insert_of_notMem hi_notK, Finset.card_erase_of_mem hyK, hKcard] at this
      have hk1 : 1 ≤ k := by
        have := Finset.card_pos.mpr (show Kf.Nonempty from ⟨y, hyK⟩); omega
      omega
    have hdeg_y : k ≤ G.degree y := by
      have hjy : j ≤ σ.symm y := Fin.le_def.mpr (by omega)
      have h := hdeg hjy
      dsimp only at h
      rw [σ.apply_symm_apply] at h
      omega
    have hNy_sdiff : (G.neighborFinset y \ Kf).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have hsub : G.neighborFinset y ⊆ Kf.erase y := fun w hw =>
        Finset.mem_erase.mpr ⟨(SimpleGraph.mem_neighborFinset G y w).mp hw |>.ne.symm, hemp hw⟩
      have := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem hyK, hKcard] at this
      have hk1 : 1 ≤ k := by
        have := Finset.card_pos.mpr (show Kf.Nonempty from ⟨y, hyK⟩); omega
      omega
    obtain ⟨z, hz⟩ := hNy_sdiff
    obtain ⟨hzy_mem, hz_notK⟩ := Finset.mem_sdiff.mp hz
    have hadj_yz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).mp hzy_mem
    have hz_lt : (σ.symm z).val < n - k := by
      simp only [Kf, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz_notK
      exact hz_notK
    -- Verify `¬ G.Adj z (σ j)` and `¬ G.Adj z (σ i)`!
    have hnzj : ¬ G.Adj z (σ j) := by
      intro hzj
      by_cases hzi_gt : i < σ.symm z
      · have hz_ne_j : z ≠ σ j := fun h => hnyj (h ▸ hadj_yz)
        exact hrest_indep ⟨hzi_gt, hz_lt⟩ ⟨by simpa using hij, by simpa using hj⟩ hz_ne_j hzj
      · have hzr_lt : σ.symm z < j := lt_of_le_of_lt (not_lt.mp hzi_gt) hij
        have hzr_y : σ.symm z < σ.symm y := Fin.lt_def.mpr (by omega)
        have hjy : j < σ.symm y := Fin.lt_def.mpr (by omega)
        have h := (SimpleGraph.isPerfectElimination_iff.mp hpeo) hzr_lt hzr_y hjy.ne
          (by simpa using hzj) (by simpa using hadj_yz.symm)
        rw [σ.apply_symm_apply] at h
        exact hnyj h.symm
    have hnzi : ¬ G.Adj z (σ i) := by
      intro hzi
      by_cases hzi_gt : i < σ.symm z
      · -- `i < σ.symm z < n - k` and `i < j < n - k` both adjacent to `σ i`, so by PEO `z ~ σ j`,
        -- contradicting `hrest_indep`!
        have hz_ne_j : σ.symm z ≠ j :=
          fun h => hnyj (by rw [← h, σ.apply_symm_apply]; exact hadj_yz)
        have hzj := (SimpleGraph.isPerfectElimination_iff.mp hpeo) hzi_gt hij hz_ne_j
          (by simpa using hzi.symm) hadj_ij
        rw [σ.apply_symm_apply] at hzj
        exact hnzj hzj
      · have hz_ne_i : σ.symm z ≠ i :=
        fun h => hnyi (by rw [← h, σ.apply_symm_apply]; exact hadj_yz)
        have hzr_lt : σ.symm z < i := lt_of_le_of_ne (not_lt.mp hzi_gt) hz_ne_i
        have hzr_y : σ.symm z < σ.symm y := Fin.lt_def.mpr (by omega)
        have hiy : i < σ.symm y := Fin.lt_def.mpr (by omega)
        have h := (SimpleGraph.isPerfectElimination_iff.mp hpeo) hzr_lt hzr_y hiy.ne
          (by simpa using hzi) (by simpa using hadj_yz.symm)
        rw [σ.apply_symm_apply] at h
        exact hnyi h.symm
    exact ⟨y, z, hy_ge, hnyj, hnyi, hadj_yz, hnzj, hnzi,
      ⟨twoK2GraphEmbedding hadj_ij hadj_yz (fun h => hnyi h.symm) (fun h => hnzi h.symm)
        (fun h => hnyj h.symm) (fun h => hnzj h.symm)⟩⟩

end SplitTheory

end Papers.arxiv_2210_13057
