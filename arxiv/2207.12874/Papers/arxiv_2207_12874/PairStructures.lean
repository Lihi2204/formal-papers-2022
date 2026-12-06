module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoin Long, Laurentiu Ploscaru, "A bipartite
   version of the Erd\H{o}s $-$ McKay conjecture", arXiv:2207.12874,
   https://arxiv.org/abs/2207.12874v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12874.RichnessDiversity

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-!
# Pair-Stars and Pair-Matchings in Bipartite Ramsey Graphs

This module formalizes Section 3.1 ("Pair-stars and pair-matchings") of Eoin Long and Laurențiu
Ploscaru (`main.tex`, `arXiv:2207.12874v2`) under standard Lean
axioms: `IsPairStar` and `PairStar` (`head`, `verts`, `card_verts`, `take`, `liftLeft`),
`IsPairMatching` and `PairMatching` (`head`, `verts`, `card_head`, `card_verts`, `take`,
`liftLeft`), the Turán independent-set bound `exists_indepSet_turan`, and existence of large
pair-stars or pair-matchings `exists_pairStar_or_pairMatching` (Lemma 3.1).
-/

public section

namespace Papers.arxiv_2207_12874

open Finset SimpleGraph

/-! ### 1. Induced Subgraph Helpers on the Left Vertex Part -/

/-- Diversity in `bipartiteInduce G U₁ Finset.univ` maps via `Subtype.val` to diversity in `G`. -/
theorem bipDiv_bipartiteInduce_univ {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (U₁ : Finset V₁) (u w : U₁) :
    (bipDiv (bipartiteInduce G U₁ Finset.univ) u w).map ⟨Subtype.val, Subtype.val_injective⟩ =
      bipDiv G u.1 w.1 := by
  ext v; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_bipDiv, bipartiteInduce_adj,
    Sum.map_inl, Sum.map_inr]
  exact ⟨by rintro ⟨⟨v, _⟩, h, rfl⟩; exact h, fun h ↦ ⟨⟨v, Finset.mem_univ v⟩, h, rfl⟩⟩

/-- Diversity cardinality in `bipartiteInduce G U₁ Finset.univ` equals `|bipDiv G u.1 w.1|`. -/
theorem card_bipDiv_bipartiteInduce_univ {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (U₁ : Finset V₁) (u w : U₁) :
    (bipDiv (bipartiteInduce G U₁ Finset.univ) u w).card = (bipDiv G u.1 w.1).card := by
  rw [← bipDiv_bipartiteInduce_univ G U₁ u w, Finset.card_map]

private lemma map_sdiff_univ_subtype {V₂ : Type*} [Fintype V₂] [DecidableEq V₂]
    (A B : Finset (Finset.univ : Finset V₂)) :
    (A \ B).map ⟨Subtype.val, Subtype.val_injective⟩ =
      A.map ⟨Subtype.val, Subtype.val_injective⟩ \
        B.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext v; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_sdiff]
  exact ⟨by rintro ⟨⟨v, hv⟩, ⟨hA, hB⟩, rfl⟩; exact ⟨⟨⟨v, hv⟩, hA, rfl⟩,
      by rintro ⟨⟨_, _⟩, hB', rfl⟩; exact hB hB'⟩,
    by rintro ⟨⟨⟨v, hv⟩, hA, rfl⟩, hB⟩; exact ⟨⟨v, hv⟩, ⟨hA, fun h ↦ hB ⟨⟨v, hv⟩, h, rfl⟩⟩, rfl⟩⟩

/-- Biased diversity in `bipartiteInduce G U₁ Finset.univ` maps via `Subtype.val` to `bipDivb`. -/
theorem bipDivb_bipartiteInduce_univ {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (U₁ : Finset V₁) (u w : U₁) :
    (bipDivb (bipartiteInduce G U₁ Finset.univ) u w).map ⟨Subtype.val, Subtype.val_injective⟩ =
      bipDivb G u.1 w.1 := by
  classical
  let ι : (Finset.univ : Finset V₂) ↪ V₂ := ⟨Subtype.val, Subtype.val_injective⟩
  have hsd₁ (a b : Finset (Finset.univ : Finset V₂)) :
      @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) a b = a \ b := by ext x; simp
  have hsd₂ (a b : Finset V₂) :
      @SDiff.sdiff _ (@Finset.instSDiff _ (Classical.decEq _)) a b = a \ b := by ext x; simp
  rw [bipDivb_def, bipDivb_def]; dsimp only; simp_rw [hsd₁, hsd₂]
  have hs (x y : U₁) : (bipNbr (bipartiteInduce G U₁ Finset.univ) Finset.univ x \
      bipNbr (bipartiteInduce G U₁ Finset.univ) Finset.univ y).map ι =
        bipNbr G Finset.univ x.1 \ bipNbr G Finset.univ y.1 := by
    rw [map_sdiff_univ_subtype, bipNbr_bipartiteInduce_univ, bipNbr_bipartiteInduce_univ]
  have hc (x y : U₁) : (bipNbr (bipartiteInduce G U₁ Finset.univ) Finset.univ x \
      bipNbr (bipartiteInduce G U₁ Finset.univ) Finset.univ y).card =
        (bipNbr G Finset.univ x.1 \ bipNbr G Finset.univ y.1).card := by rw [← hs x y, card_map]
  rw [hc w u, hc u w]; split_ifs; exacts [hs u w, hs w u]

/-- Complement degree into `bipDivb` is preserved under `bipartiteInduce G U₁ Finset.univ`. -/
theorem bipDeg_bipartiteCompl_bipDivb_bipartiteInduce_univ {V₁ V₂ : Type*} [Fintype V₂]
    (G : SimpleGraph (V₁ ⊕ V₂)) (U₁ : Finset V₁) (u w z : U₁) :
    bipDeg (bipartiteCompl (bipartiteInduce G U₁ Finset.univ))
        (bipDivb (bipartiteInduce G U₁ Finset.univ) u w) z =
      bipDeg (bipartiteCompl G) (bipDivb G u.1 w.1) z.1 := by
  let ι : (Finset.univ : Finset V₂) ↪ V₂ := ⟨Subtype.val, Subtype.val_injective⟩
  rw [bipDeg_def, bipDeg_def, ← bipDivb_bipartiteInduce_univ G U₁ u w, ← Finset.card_map ι]
  congr 1; ext v; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_bipNbr,
    bipartiteCompl_adj_inl_inr, bipartiteInduce_adj, Sum.map_inl, Sum.map_inr, ι]
  exact ⟨by rintro ⟨y, ⟨hy, hn⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, hn⟩,
    by rintro ⟨⟨y, hy, rfl⟩, hn⟩; exact ⟨y, ⟨hy, hn⟩, rfl⟩⟩

/-! ### 2. Pair-Stars (`PairStar`, `IsPairStar`) -/

/-- Set-level predicate for an `ε`-pair-star of size `k` in `V₁` rooted at `x₀`. -/
@[expose] def IsPairStar {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (ε : ℝ) (k : ℕ) (x₀ : V₁) (S : Finset V₁) : Prop :=
  x₀ ∈ S ∧ S.card = k + 1 ∧
    (∀ x ∈ S, x ≠ x₀ → |(bipDeg G Finset.univ x : ℝ) - (bipDeg G Finset.univ x₀ : ℝ)| ≤
      Real.sqrt (Fintype.card V₂)) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G x y).card : ℝ))
/-- Definitional unfolding of `IsPairStar`. -/
theorem isPairStar_def {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (ε : ℝ) (k : ℕ) (x₀ : V₁) (S : Finset V₁) :
    IsPairStar G ε k x₀ S = (x₀ ∈ S ∧ S.card = k + 1 ∧
      (∀ x ∈ S, x ≠ x₀ → |(bipDeg G Finset.univ x : ℝ) - (bipDeg G Finset.univ x₀ : ℝ)| ≤
        Real.sqrt (Fintype.card V₂)) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G x y).card : ℝ))) := rfl
/-- Logical characterization of `IsPairStar`. -/
theorem isPairStar_iff {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (ε : ℝ) (k : ℕ) (x₀ : V₁) (S : Finset V₁) :
    IsPairStar G ε k x₀ S ↔ x₀ ∈ S ∧ S.card = k + 1 ∧
      (∀ x ∈ S, x ≠ x₀ → |(bipDeg G Finset.univ x : ℝ) - (bipDeg G Finset.univ x₀ : ℝ)| ≤
        Real.sqrt (Fintype.card V₂)) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G x y).card : ℝ)) := Iff.rfl

/-- An `ε`-pair-star of size `k` associated to `V₁`, with `root : V₁` and `leaves : Finset V₁` of
size `k` avoiding `root` such that every leaf has degree within `√|V₂|` of `root` and every
distinct pair in `{root} ∪ leaves` has diversity at least `ε |V₂|`. -/
structure PairStar {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)) (ε : ℝ) (k : ℕ) where
  /-- The central root vertex `x₀ ∈ V₁` of the pair-star. -/
  root : V₁
  /-- The `k` non-root leaf vertices `{x₁, ..., x_k} ⊆ V₁` of the pair-star. -/
  leaves : Finset V₁
  root_notMem : root ∉ leaves
  card_leaves : leaves.card = k
  deg_diff_le : ∀ x ∈ leaves,
    |(bipDeg G Finset.univ x : ℝ) - (bipDeg G Finset.univ root : ℝ)| ≤ Real.sqrt (Fintype.card V₂)
  div_ge : ∀ x y : V₁, (x = root ∨ x ∈ leaves) → (y = root ∨ y ∈ leaves) → x ≠ y →
    ε * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G x y).card : ℝ)

namespace PairStar
variable {V₁ V₂ : Type*} [Fintype V₂] {G : SimpleGraph (V₁ ⊕ V₂)} {ε : ℝ} {k : ℕ}

/-- The head `H(P_S) = {root}` of a pair-star `P`. -/
@[expose] def head (P : PairStar G ε k) : Finset V₁ := {P.root}
/-- Definitional unfolding of `PairStar.head`. -/
theorem head_def (P : PairStar G ε k) : P.head = {P.root} := rfl
@[simp, grind =] theorem mem_head (P : PairStar G ε k) (x : V₁) : x ∈ P.head ↔ x = P.root :=
  Finset.mem_singleton
@[simp] theorem card_head (P : PairStar G ε k) : P.head.card = 1 := Finset.card_singleton P.root
/-- The full vertex set `insert P.root P.leaves` of a pair-star `P`. -/
@[expose] def verts (P : PairStar G ε k) [DecidableEq V₁] : Finset V₁ := insert P.root P.leaves
/-- Definitional unfolding of `PairStar.verts`. -/
theorem verts_def (P : PairStar G ε k) [DecidableEq V₁] : P.verts = insert P.root P.leaves := rfl
@[simp, grind =] theorem mem_verts (P : PairStar G ε k) [DecidableEq V₁] (x : V₁) :
    x ∈ P.verts ↔ x = P.root ∨ x ∈ P.leaves := Finset.mem_insert
/-- A pair-star of size `k` has `k + 1` vertices in total. -/
@[simp] theorem card_verts [DecidableEq V₁] (P : PairStar G ε k) : P.verts.card = k + 1 := by
  rw [verts_def, Finset.card_insert_of_notMem P.root_notMem, P.card_leaves]
/-- The root of `P` belongs to `P.verts`. -/
theorem root_mem_verts [DecidableEq V₁] (P : PairStar G ε k) : P.root ∈ P.verts :=
  Finset.mem_insert_self P.root P.leaves
/-- Every leaf of `P` belongs to `P.verts`. -/
theorem leaves_subset_verts [DecidableEq V₁] (P : PairStar G ε k) : P.leaves ⊆ P.verts :=
  Finset.subset_insert P.root P.leaves
/-- The head `{P.root}` is a subset of `P.verts`. -/
theorem head_subset_verts [DecidableEq V₁] (P : PairStar G ε k) : P.head ⊆ P.verts := by
  intro x hx; rw [(P.mem_head x).mp hx]; exact P.root_mem_verts
/-- Diversity lower bound between any two distinct vertices of `P.verts`. -/
theorem div_ge_verts [DecidableEq V₁] (P : PairStar G ε k) {x y : V₁}
    (hx : x ∈ P.verts) (hy : y ∈ P.verts) (hne : x ≠ y) :
    ε * (Fintype.card V₂ : ℝ) ≤ ((bipDiv G x y).card : ℝ) :=
  P.div_ge x y ((P.mem_verts x).mp hx) ((P.mem_verts y).mp hy) hne
/-- Every `P : PairStar G ε k` satisfies `IsPairStar G ε k P.root P.verts`. -/
theorem isPairStar [DecidableEq V₁] (P : PairStar G ε k) : IsPairStar G ε k P.root P.verts :=
  ⟨P.root_mem_verts, P.card_verts,
    fun x hx hne ↦ P.deg_diff_le x (((P.mem_verts x).mp hx).resolve_left hne),
    fun _ hx _ hy hne ↦ P.div_ge_verts hx hy hne⟩
/-- Decreasing `ε` preserves a `PairStar`. -/
def monoEps {ε' : ℝ} (hε : ε' ≤ ε) (P : PairStar G ε k) : PairStar G ε' k :=
  { P with div_ge x y hx hy hne :=
      (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans (P.div_ge x y hx hy hne) }
/-- Restrict a `PairStar` of size `k` to any smaller size `k' ≤ k` while keeping the same root. -/
noncomputable def take {k' : ℕ} (P : PairStar G ε k) (hk' : k' ≤ k) : PairStar G ε k' :=
  let hsub := Finset.exists_subset_card_eq (hk'.trans P.card_leaves.symm.le)
  { root := P.root, leaves := hsub.choose,
    root_notMem := fun h ↦ P.root_notMem (hsub.choose_spec.1 h),
    card_leaves := hsub.choose_spec.2,
    deg_diff_le := fun x hx ↦ P.deg_diff_le x (hsub.choose_spec.1 hx),
    div_ge := fun x y hx hy hne ↦ P.div_ge x y (hx.imp_right fun h ↦ hsub.choose_spec.1 h)
      (hy.imp_right fun h ↦ hsub.choose_spec.1 h) hne }
@[simp] theorem take_root {k' : ℕ} (P : PairStar G ε k) (hk' : k' ≤ k) :
    (P.take hk').root = P.root := by let _ := P; dsimp [take]
@[simp] theorem take_head {k' : ℕ} (P : PairStar G ε k) (hk' : k' ≤ k) :
    (P.take hk').head = P.head := by rw [head_def, head_def, P.take_root hk']
/-- The leaves of `P.take hk'` form a subset of `P.leaves`. -/
theorem take_leaves_subset {k' : ℕ} (P : PairStar G ε k) (hk' : k' ≤ k) :
    (P.take hk').leaves ⊆ P.leaves :=
  (Finset.exists_subset_card_eq (hk'.trans P.card_leaves.symm.le)).choose_spec.1
/-- The vertices of `P.take hk'` form a subset of `P.verts`. -/
theorem take_verts_subset [DecidableEq V₁] {k' : ℕ} (P : PairStar G ε k) (hk' : k' ≤ k) :
    (P.take hk').verts ⊆ P.verts := fun x hx ↦
  ((mem_verts _ x).mp hx).elim (fun h ↦ h ▸ P.root_mem_verts)
    (fun h ↦ P.leaves_subset_verts (P.take_leaves_subset hk' h))
/-- Lift a `PairStar` from `bipartiteInduce G U₁ Finset.univ` to `G` along `U₁ ⊆ V₁`. -/
def liftLeft {U₁ : Finset V₁} (P : PairStar (bipartiteInduce G U₁ Finset.univ) ε k) :
    PairStar G ε k where
  root := P.root.1
  leaves := P.leaves.map ⟨Subtype.val, Subtype.val_injective⟩
  root_notMem := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.coe_inj, exists_eq_right]
    exact P.root_notMem
  card_leaves := by rw [Finset.card_map, P.card_leaves]
  deg_diff_le x hx := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    simpa only [Function.Embedding.coeFn_mk, bipDeg_bipartiteInduce_univ, Fintype.card_coe,
      Finset.card_univ] using P.deg_diff_le u hu
  div_ge x y hx hy hne := by
    have lm (z : V₁) (hz : z = P.root.1 ∨ z ∈ P.leaves.map ⟨Subtype.val, Subtype.val_injective⟩) :
        ∃ z' : U₁, z'.1 = z ∧ (z' = P.root ∨ z' ∈ P.leaves) := by
      rcases hz with rfl | hz; · exact ⟨P.root, rfl, Or.inl rfl⟩
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz; exact ⟨z', rfl, Or.inr hz'⟩
    obtain ⟨x', rfl, hx'⟩ := lm x hx; obtain ⟨y', rfl, hy'⟩ := lm y hy
    simpa only [card_bipDiv_bipartiteInduce_univ, Fintype.card_coe, Finset.card_univ] using
      P.div_ge x' y' hx' hy' (fun h ↦ hne (congrArg Subtype.val h))
@[simp] theorem liftLeft_root {U₁ : Finset V₁}
    (P : PairStar (bipartiteInduce G U₁ Finset.univ) ε k) : P.liftLeft.root = P.root.1 := by
  let _ := P; dsimp [liftLeft]
@[simp] theorem liftLeft_leaves {U₁ : Finset V₁}
    (P : PairStar (bipartiteInduce G U₁ Finset.univ) ε k) :
    P.liftLeft.leaves = P.leaves.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  let _ := P; dsimp [liftLeft]
@[simp] theorem liftLeft_head {U₁ : Finset V₁}
    (P : PairStar (bipartiteInduce G U₁ Finset.univ) ε k) :
    P.liftLeft.head = P.head.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  let _ := P; ext x; simp [head_def]
/-- Lifting preserves the full vertex finset via `Subtype.val`. -/
theorem liftLeft_verts [DecidableEq V₁] {U₁ : Finset V₁}
    (P : PairStar (bipartiteInduce G U₁ Finset.univ) ε k) :
    P.liftLeft.verts = P.verts.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext x; simp only [mem_verts, liftLeft_root, liftLeft_leaves, Finset.mem_map,
    Function.Embedding.coeFn_mk]
  exact ⟨by rintro (rfl | ⟨u, hu, rfl⟩); exacts [⟨P.root, Or.inl rfl, rfl⟩, ⟨u, Or.inr hu, rfl⟩],
    by rintro ⟨u, rfl | hu, rfl⟩; exacts [Or.inl rfl, Or.inr ⟨u, hu, rfl⟩]⟩
/-- Every vertex of `P.liftLeft` lies in `U₁`. -/
theorem liftLeft_verts_subset [DecidableEq V₁] {U₁ : Finset V₁}
    (P : PairStar (bipartiteInduce G U₁ Finset.univ) ε k) : P.liftLeft.verts ⊆ U₁ := by
  intro x hx; rw [liftLeft_verts, Finset.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx; exact u.2

end PairStar

/-! ### 3. Pair-Matchings (`PairMatching`, `IsPairMatching`) -/

/-- Finset-level predicate for an `ε`-pair-matching of size `k` in `V₁`. -/
@[expose] def IsPairMatching {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (ε : ℝ) (k : ℕ) (M : Finset (V₁ × V₁)) : Prop :=
  M.card = k ∧ (∀ p ∈ M, p.1 ≠ p.2) ∧
    (M : Set (V₁ × V₁)).Pairwise (fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    (∀ p ∈ M, IsOrderedPair G p.1 p.2) ∧
    (∀ p ∈ M, (bipDegDiff G Finset.univ p.1 p.2 : ℝ) ≤ Real.sqrt (Fintype.card V₂)) ∧
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q →
      ε * (Fintype.card V₂ : ℝ) ≤ (bipDeg (bipartiteCompl G) (bipDivb G p.1 p.2) q.1 : ℝ) ∧
      ε * (Fintype.card V₂ : ℝ) ≤ (bipDeg (bipartiteCompl G) (bipDivb G p.1 p.2) q.2 : ℝ))
/-- Definitional unfolding of `IsPairMatching`. -/
theorem isPairMatching_def {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (ε : ℝ) (k : ℕ) (M : Finset (V₁ × V₁)) :
    IsPairMatching G ε k M = (M.card = k ∧ (∀ p ∈ M, p.1 ≠ p.2) ∧
      (M : Set (V₁ × V₁)).Pairwise (fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ p ∈ M, IsOrderedPair G p.1 p.2) ∧
      (∀ p ∈ M, (bipDegDiff G Finset.univ p.1 p.2 : ℝ) ≤ Real.sqrt (Fintype.card V₂)) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q →
        ε * (Fintype.card V₂ : ℝ) ≤ (bipDeg (bipartiteCompl G) (bipDivb G p.1 p.2) q.1 : ℝ) ∧
        ε * (Fintype.card V₂ : ℝ) ≤ (bipDeg (bipartiteCompl G) (bipDivb G p.1 p.2) q.2 : ℝ))) :=
  rfl
/-- Logical characterization of `IsPairMatching`. -/
theorem isPairMatching_iff {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (ε : ℝ) (k : ℕ) (M : Finset (V₁ × V₁)) :
    IsPairMatching G ε k M ↔ M.card = k ∧ (∀ p ∈ M, p.1 ≠ p.2) ∧
      (M : Set (V₁ × V₁)).Pairwise (fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ p ∈ M, IsOrderedPair G p.1 p.2) ∧
      (∀ p ∈ M, (bipDegDiff G Finset.univ p.1 p.2 : ℝ) ≤ Real.sqrt (Fintype.card V₂)) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q →
        ε * (Fintype.card V₂ : ℝ) ≤ (bipDeg (bipartiteCompl G) (bipDivb G p.1 p.2) q.1 : ℝ) ∧
        ε * (Fintype.card V₂ : ℝ) ≤ (bipDeg (bipartiteCompl G) (bipDivb G p.1 p.2) q.2 : ℝ)) :=
  Iff.rfl

/-- An `ε`-pair-matching of size `k` associated to `V₁`, consisting of `k` pairwise
vertex-disjoint ordered pairs `(x_i, y_i)` in `V₁` with `deg-diff(x_i, y_i) ≤ √|V₂|` and
`|divb_G(x_i, y_i) \ N_G(z)| ≥ ε |V₂|` for all `j ≠ i` and `z ∈ {x_j, y_j}`. -/
structure PairMatching {V₁ V₂ : Type*} [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂))
    (ε : ℝ) (k : ℕ) where
  /-- Indexed family `i ↦ (x_i, y_i)` of `k` ordered vertex pairs in `V₁`. -/
  pairs : Fin k → V₁ × V₁
  distinct_pair : ∀ i, (pairs i).1 ≠ (pairs i).2
  pairwise_disjoint : ∀ i j, i ≠ j → (pairs i).1 ≠ (pairs j).1 ∧ (pairs i).1 ≠ (pairs j).2 ∧
    (pairs i).2 ≠ (pairs j).1 ∧ (pairs i).2 ≠ (pairs j).2
  ordered : ∀ i, IsOrderedPair G (pairs i).1 (pairs i).2
  degDiff_le : ∀ i,
    (bipDegDiff G Finset.univ (pairs i).1 (pairs i).2 : ℝ) ≤ Real.sqrt (Fintype.card V₂)
  divb_sdiff_ge : ∀ i j, i ≠ j →
    ε * (Fintype.card V₂ : ℝ) ≤
      (bipDeg (bipartiteCompl G) (bipDivb G (pairs i).1 (pairs i).2) (pairs j).1 : ℝ) ∧
    ε * (Fintype.card V₂ : ℝ) ≤
      (bipDeg (bipartiteCompl G) (bipDivb G (pairs i).1 (pairs i).2) (pairs j).2 : ℝ)

namespace PairMatching
variable {V₁ V₂ : Type*} [Fintype V₂] {G : SimpleGraph (V₁ ⊕ V₂)} {ε : ℝ} {k : ℕ}

/-- The first coordinates `i ↦ (P.pairs i).1` of a pair-matching are pairwise distinct. -/
theorem fst_injective (P : PairMatching G ε k) : Function.Injective fun i ↦ (P.pairs i).1 := by
  intro i j hij; by_contra hne; exact (P.pairwise_disjoint i j hne).1 hij
/-- The second coordinates `i ↦ (P.pairs i).2` of a pair-matching are pairwise distinct. -/
theorem snd_injective (P : PairMatching G ε k) : Function.Injective fun i ↦ (P.pairs i).2 := by
  intro i j hij; by_contra hne; exact (P.pairwise_disjoint i j hne).2.2.2 hij
/-- No first coordinate `(P.pairs i).1` equals any second coordinate `(P.pairs j).2`. -/
theorem fst_ne_snd (P : PairMatching G ε k) (i j : Fin k) : (P.pairs i).1 ≠ (P.pairs j).2 := by
  by_cases h : i = j; · subst h; exact P.distinct_pair i
  · exact (P.pairwise_disjoint i j h).2.1
/-- Set-difference cardinality form of `divb_sdiff_ge`. -/
theorem divb_sdiff_card_ge [DecidableEq V₂] (P : PairMatching G ε k) {i j : Fin k} (hij : i ≠ j) :
    ε * (Fintype.card V₂ : ℝ) ≤
        ((bipDivb G (P.pairs i).1 (P.pairs i).2 \ bipNbr G Finset.univ (P.pairs j).1).card : ℝ) ∧
      ε * (Fintype.card V₂ : ℝ) ≤
        ((bipDivb G (P.pairs i).1 (P.pairs i).2 \ bipNbr G Finset.univ (P.pairs j).2).card : ℝ) :=
  by simpa only [bipDeg_bipartiteCompl_eq_card_sdiff] using P.divb_sdiff_ge i j hij
/-- The head `H(P_M) = {x_i : i ∈ [k]}` of a pair-matching `P`. -/
@[expose] def head (P : PairMatching G ε k) [DecidableEq V₁] : Finset V₁ :=
  Finset.univ.image fun i ↦ (P.pairs i).1
/-- Definitional unfolding of `PairMatching.head`. -/
theorem head_def (P : PairMatching G ε k) [DecidableEq V₁] :
    P.head = Finset.univ.image fun i ↦ (P.pairs i).1 := rfl
@[simp, grind =] theorem mem_head (P : PairMatching G ε k) [DecidableEq V₁] (x : V₁) :
    x ∈ P.head ↔ ∃ i, (P.pairs i).1 = x := by simp [head_def]
/-- The head of a pair-matching of size `k` has cardinality `k`. -/
@[simp] theorem card_head [DecidableEq V₁] (P : PairMatching G ε k) : P.head.card = k := by
  rw [head_def, Finset.card_image_of_injective _ P.fst_injective, Finset.card_univ,
    Fintype.card_fin]
/-- Each first coordinate `(P.pairs i).1` belongs to `P.head`. -/
theorem fst_mem_head [DecidableEq V₁] (P : PairMatching G ε k) (i : Fin k) :
    (P.pairs i).1 ∈ P.head := (P.mem_head _).mpr ⟨i, rfl⟩
/-- No second coordinate `(P.pairs i).2` belongs to `P.head`. -/
theorem snd_notMem_head [DecidableEq V₁] (P : PairMatching G ε k) (i : Fin k) :
    (P.pairs i).2 ∉ P.head := by rw [mem_head]; rintro ⟨j, hj⟩; exact P.fst_ne_snd j i hj
/-- The full vertex set `{x_i : i ∈ [k]} ∪ {y_i : i ∈ [k]}` of a pair-matching `P`. -/
@[expose] def verts (P : PairMatching G ε k) [DecidableEq V₁] : Finset V₁ :=
  (Finset.univ.image fun i ↦ (P.pairs i).1) ∪ (Finset.univ.image fun i ↦ (P.pairs i).2)
/-- Definitional unfolding of `PairMatching.verts`. -/
theorem verts_def (P : PairMatching G ε k) [DecidableEq V₁] : P.verts =
    (Finset.univ.image fun i ↦ (P.pairs i).1) ∪ (Finset.univ.image fun i ↦ (P.pairs i).2) := rfl
@[simp, grind =] theorem mem_verts (P : PairMatching G ε k) [DecidableEq V₁] (x : V₁) :
    x ∈ P.verts ↔ (∃ i, (P.pairs i).1 = x) ∨ (∃ i, (P.pairs i).2 = x) := by simp [verts_def]
/-- The head of `P` is a subset of `P.verts`. -/
theorem head_subset_verts [DecidableEq V₁] (P : PairMatching G ε k) : P.head ⊆ P.verts := by
  rw [P.head_def, P.verts_def]; exact Finset.subset_union_left
/-- A pair-matching of size `k` spans `2 * k` distinct vertices. -/
@[simp] theorem card_verts [DecidableEq V₁] (P : PairMatching G ε k) : P.verts.card = 2 * k := by
  rw [verts_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ P.fst_injective,
      Finset.card_image_of_injective _ P.snd_injective, Finset.card_univ, Fintype.card_fin]; omega
  · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx₁; obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx₂
    exact P.fst_ne_snd i j hj.symm
/-- Every `P : PairMatching G ε k` induces a finset satisfying `IsPairMatching`. -/
theorem isPairMatching [DecidableEq V₁] (P : PairMatching G ε k) :
    IsPairMatching G ε k (Finset.univ.image P.pairs) := by
  have hinj : Function.Injective P.pairs := fun _ _ h ↦ P.fst_injective (congrArg Prod.fst h)
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin],
    fun p hp ↦ ?_, fun p hp q hq hne ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp q hq hne ↦ ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact P.distinct_pair i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    exact P.pairwise_disjoint i j fun h ↦ hne (congrArg P.pairs h)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact P.ordered i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; exact P.degDiff_le i
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
    exact P.divb_sdiff_ge i j fun h ↦ hne (congrArg P.pairs h)
/-- Decreasing `ε` preserves a `PairMatching`. -/
def monoEps {ε' : ℝ} (hε : ε' ≤ ε) (P : PairMatching G ε k) : PairMatching G ε' k :=
  { P with divb_sdiff_ge i j hij :=
      let h := P.divb_sdiff_ge i j hij
      ⟨(mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans h.1,
        (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _)).trans h.2⟩ }
/-- Restrict a `PairMatching` of size `k` to its first `k' ≤ k` pairs. -/
def take {k' : ℕ} (P : PairMatching G ε k) (hk' : k' ≤ k) : PairMatching G ε k' where
  pairs i := P.pairs (Fin.castLE hk' i)
  distinct_pair i := P.distinct_pair (Fin.castLE hk' i)
  pairwise_disjoint _ _ hij := P.pairwise_disjoint _ _ ((Fin.castLE_injective hk').ne hij)
  ordered i := P.ordered (Fin.castLE hk' i)
  degDiff_le i := P.degDiff_le (Fin.castLE hk' i)
  divb_sdiff_ge _ _ hij := P.divb_sdiff_ge _ _ ((Fin.castLE_injective hk').ne hij)
@[simp] theorem take_pairs {k' : ℕ} (P : PairMatching G ε k) (hk' : k' ≤ k) (i : Fin k') :
    (P.take hk').pairs i = P.pairs (Fin.castLE hk' i) := by let _ := P; dsimp [take]
/-- The head of `P.take hk'` is a subset of `P.head`. -/
theorem take_head_subset [DecidableEq V₁] {k' : ℕ} (P : PairMatching G ε k) (hk' : k' ≤ k) :
    (P.take hk').head ⊆ P.head := by
  intro x hx; obtain ⟨i, rfl⟩ := (mem_head _ x).mp hx; simp [P.fst_mem_head]
/-- The vertices of `P.take hk'` form a subset of `P.verts`. -/
theorem take_verts_subset [DecidableEq V₁] {k' : ℕ} (P : PairMatching G ε k) (hk' : k' ≤ k) :
    (P.take hk').verts ⊆ P.verts := by
  intro x hx; rw [mem_verts] at hx ⊢; rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
  exacts [Or.inl ⟨Fin.castLE hk' i, rfl⟩, Or.inr ⟨Fin.castLE hk' i, rfl⟩]
/-- Lift a `PairMatching` from `bipartiteInduce G U₁ Finset.univ` to `G` along `U₁ ⊆ V₁`. -/
def liftLeft {U₁ : Finset V₁} (P : PairMatching (bipartiteInduce G U₁ Finset.univ) ε k) :
    PairMatching G ε k where
  pairs i := ((P.pairs i).1.1, (P.pairs i).2.1)
  distinct_pair i := Subtype.val_injective.ne (P.distinct_pair i)
  pairwise_disjoint i j hij :=
    let h := P.pairwise_disjoint i j hij
    ⟨Subtype.val_injective.ne h.1, Subtype.val_injective.ne h.2.1,
      Subtype.val_injective.ne h.2.2.1, Subtype.val_injective.ne h.2.2.2⟩
  ordered i := by simpa only [isOrderedPair_iff, bipDeg_bipartiteInduce_univ] using P.ordered i
  degDiff_le i := by
    simpa only [bipDegDiff_def, bipDeg_bipartiteInduce_univ, Fintype.card_coe,
      Finset.card_univ] using P.degDiff_le i
  divb_sdiff_ge i j hij := by
    simpa only [bipDeg_bipartiteCompl_bipDivb_bipartiteInduce_univ, Fintype.card_coe,
      Finset.card_univ] using P.divb_sdiff_ge i j hij
@[simp] theorem liftLeft_pairs {U₁ : Finset V₁}
    (P : PairMatching (bipartiteInduce G U₁ Finset.univ) ε k) (i : Fin k) :
    P.liftLeft.pairs i = ((P.pairs i).1.1, (P.pairs i).2.1) := by let _ := P; dsimp [liftLeft]
/-- Lifting maps `P.head` via `Subtype.val`. -/
theorem liftLeft_head [DecidableEq V₁] {U₁ : Finset V₁}
    (P : PairMatching (bipartiteInduce G U₁ Finset.univ) ε k) :
    P.liftLeft.head = P.head.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext x; simp only [mem_head, liftLeft_pairs, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨(P.pairs i).1, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, hx⟩⟩
/-- Lifting maps `P.verts` via `Subtype.val`. -/
theorem liftLeft_verts [DecidableEq V₁] {U₁ : Finset V₁}
    (P : PairMatching (bipartiteInduce G U₁ Finset.univ) ε k) :
    P.liftLeft.verts = P.verts.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext x; simp only [mem_verts, liftLeft_pairs, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [⟨(P.pairs i).1, Or.inl ⟨i, rfl⟩, rfl⟩,
      ⟨(P.pairs i).2, Or.inr ⟨i, rfl⟩, rfl⟩],
    by rintro ⟨_, ⟨i, rfl⟩ | ⟨i, rfl⟩, rfl⟩; exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩]⟩
/-- Every vertex of `P.liftLeft` lies in `U₁`. -/
theorem liftLeft_verts_subset [DecidableEq V₁] {U₁ : Finset V₁}
    (P : PairMatching (bipartiteInduce G U₁ Finset.univ) ε k) : P.liftLeft.verts ⊆ U₁ := by
  intro x hx; rw [liftLeft_verts, Finset.mem_map] at hx; obtain ⟨u, _, rfl⟩ := hx; exact u.2

end PairMatching

/-! ### 4. Turán Independent-Set Bound (`exists_indepSet_turan`) -/

/-- **Turán Independent-Set Bound**: every finite simple graph `H` contains an independent set
`I : Finset V` satisfying `|V|^2 ≤ (2 |E(H)| + |V|) |I|`. -/
theorem exists_indepSet_turan {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧
      (Fintype.card V) ^ 2 ≤ (2 * H.edgeFinset.card + Fintype.card V) * I.card := by
  classical
  let n := Fintype.card V
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨∅, by simp, ?_⟩; change n ^ 2 ≤ _; simp [hn]
  · obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum; let r := H.indepNum
    have hr_pos : 1 ≤ r := by
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
      simpa using (show H.IsIndepSet (({v} : Finset V) : Set V) by simp).card_le_indepNum
    have hcf : Hᶜ.CliqueFree (r + 1) := fun t ht ↦ by
      rw [isNClique_compl] at ht; have := ht.isIndepSet.card_le_indepNum; rw [ht.card_eq] at this
      omega
    have hturan_mul : 2 * r * Hᶜ.edgeFinset.card ≤ (r - 1) * n ^ 2 :=
      (Nat.mul_le_mul_left (2 * r) hcf.card_edgeFinset_le).trans (mul_turanNumber_le (n := n))
    have hdeg_sum (v : V) : H.degree v + Hᶜ.degree v = n - 1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      have hdisj : Disjoint (H.neighborFinset v) (Hᶜ.neighborFinset v) := Finset.disjoint_left.mpr
        fun _ h₁ h₂ ↦ ((mem_neighborFinset _ _ _).mp h₂).2 ((mem_neighborFinset _ _ _).mp h₁)
      have hunion : H.neighborFinset v ∪ Hᶜ.neighborFinset v = Finset.univ.erase v := by
        ext w; by_cases h : v = w; · subst h; simp
        · have hne : w ≠ v := Ne.symm h; by_cases hadj : H.Adj v w <;> simp [h, hne, hadj]
      have hc := Finset.card_union_of_disjoint hdisj
      rwa [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, eq_comm] at hc
    have hedges_sum : 2 * H.edgeFinset.card + 2 * Hᶜ.edgeFinset.card = n * (n - 1) := by
      rw [← H.sum_degrees_eq_twice_card_edges, ← Hᶜ.sum_degrees_eq_twice_card_edges,
        ← Finset.sum_add_distrib]
      simp_rw [hdeg_sum]; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    refine ⟨I, hI.isIndepSet, ?_⟩; rw [hI.card_eq]; change n ^ 2 ≤ (2 * H.edgeFinset.card + n) * r
    zify [hn, hr_pos] at hturan_mul hedges_sum ⊢; nlinarith

/-! ### 5. Existence of Pair-Stars or Pair-Matchings (`exists_pairStar_or_pairMatching`) -/

private lemma exists_matching_or_vertexCover {V : Type*} (H : SimpleGraph V) (m : ℕ) :
    (∃ p : Fin m → V × V, (∀ i, H.Adj (p i).1 (p i).2) ∧
      (∀ i j, i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).1 ≠ (p j).2 ∧
        (p i).2 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2)) ∨
    (∃ r < m, ∃ C : Finset V, C.card ≤ 2 * r ∧ ∀ u v, H.Adj u v → u ∈ C ∨ v ∈ C) := by
  classical
  induction m with
  | zero => exact Or.inl ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    rcases ih with ⟨p, hadj, hdisj⟩ | ⟨r, hr, C, hC_card, hcov⟩
    · let C : Finset V :=
        (Finset.univ.image fun i ↦ (p i).1) ∪ (Finset.univ.image fun i ↦ (p i).2)
      have hC_le : C.card ≤ 2 * k := by
        dsimp [C]; have h1 := (Finset.card_union_le _ _).trans (Nat.add_le_add
          (Finset.card_image_le (f := fun i : Fin k ↦ (p i).1) (s := Finset.univ))
          (Finset.card_image_le (f := fun i : Fin k ↦ (p i).2) (s := Finset.univ)))
        rw [Finset.card_univ, Fintype.card_fin] at h1; omega
      by_cases hex : ∃ u v : V, u ∉ C ∧ v ∉ C ∧ H.Adj u v
      · obtain ⟨u, v, hu, hv, huv⟩ := hex; let p' : Fin (k + 1) → V × V := Fin.snoc p (u, v)
        have m1 (a : Fin k) : (p a).1 ∈ C := Finset.mem_union_left _ (by simp)
        have m2 (a : Fin k) : (p a).2 ∈ C := Finset.mem_union_right _ (by simp)
        refine Or.inl ⟨p', fun i ↦ Fin.lastCases (by simp [p', huv])
          (fun j ↦ by simp [p', hadj j]) i, fun i j hij ↦ ?_⟩
        revert hij; refine Fin.lastCases ?_ (fun a ↦ ?_) i <;>
          refine Fin.lastCases ?_ (fun b ↦ ?_) j <;> intro hij
        · exact absurd rfl hij
        · simp only [p', Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨fun h ↦ hu (h ▸ m1 b), fun h ↦ hu (h ▸ m2 b),
            fun h ↦ hv (h ▸ m1 b), fun h ↦ hv (h ▸ m2 b)⟩
        · simp only [p', Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨fun h ↦ hu (h ▸ m1 a), fun h ↦ hv (h ▸ m1 a),
            fun h ↦ hu (h ▸ m2 a), fun h ↦ hv (h ▸ m2 a)⟩
        · simp only [p', Fin.snoc_castSucc]; exact hdisj a b fun h ↦ hij (congrArg Fin.castSucc h)
      · push Not at hex; refine Or.inr ⟨k, Nat.lt_succ_self k, C, hC_le, fun u v huv ↦ ?_⟩
        by_contra hnor; push Not at hnor; exact hex u v hnor.1 hnor.2 huv
    · exact Or.inr ⟨r, Nat.lt_succ_of_lt hr, C, hC_card, hcov⟩

private lemma exists_highDeg_or_matching {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {m : ℕ} (hedges : 2 * m ^ 2 ≤ H.edgeFinset.card) :
    (∃ v : V, m + 1 ≤ H.degree v) ∨
      (∃ p : Fin m → V × V, (∀ i, H.Adj (p i).1 (p i).2) ∧
        (∀ i j, i ≠ j → (p i).1 ≠ (p j).1 ∧ (p i).1 ≠ (p j).2 ∧
          (p i).2 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2)) := by
  classical
  by_cases hdeg : ∃ v : V, m + 1 ≤ H.degree v; · exact Or.inl hdeg
  push Not at hdeg
  rcases exists_matching_or_vertexCover H m with hmatch | ⟨r, hr, C, hC_card, hc⟩
  · exact Or.inr hmatch
  · exfalso; let D : Finset (V × V) := (C ×ˢ Finset.univ).filter fun q ↦ H.Adj q.1 q.2
    have hsub : H.edgeFinset ⊆ D.image fun q ↦ s(q.1, q.2) := by
      intro e he; rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeSet] at he; rcases hc u v he with hu | hv
        · exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_univ v⟩, he⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(v, u), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hv, Finset.mem_univ u⟩, he.symm⟩, Sym2.eq_swap⟩
    have hD_card : D.card = ∑ u ∈ C, H.degree u := by
      simp only [D, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter, ← card_neighborFinset_eq_degree]; congr 1; ext v
      simp [mem_neighborFinset]
    have hD_le : D.card ≤ C.card * m := hD_card ▸
      (Finset.sum_le_sum fun u _ ↦ Nat.lt_succ_iff.mp (hdeg u)).trans
        (by rw [Finset.sum_const, smul_eq_mul])
    have hedge_le : H.edgeFinset.card ≤ 2 * r * m :=
      ((Finset.card_le_card hsub).trans Finset.card_image_le).trans
        (hD_le.trans (Nat.mul_le_mul_right m hC_card))
    nlinarith

private lemma exists_indepSet_card_ge {α : Type*} [Fintype α] (B : SimpleGraph α)
    [DecidableRel B.Adj] {M k : ℕ} {D : ℝ} (hM_pos : 1 ≤ M) (hM : Fintype.card α = M)
    (hD : 0 ≤ D) (hedges : 2 * (B.edgeFinset.card : ℝ) ≤ (M : ℝ) * D)
    (hk : (D + 1) * (k : ℝ) ≤ (M : ℝ)) :
    ∃ I : Finset α, B.IsIndepSet (I : Set α) ∧ k ≤ I.card := by
  obtain ⟨I, hI_indep, hI_turan⟩ := exists_indepSet_turan B
  have hI_real : (M : ℝ) ^ 2 ≤ (2 * (B.edgeFinset.card : ℝ) + (M : ℝ)) * (I.card : ℝ) := by
    rw [← hM]; exact_mod_cast hI_turan
  have hstep : (M : ℝ) * (M : ℝ) ≤ (M : ℝ) * ((D + 1) * (I.card : ℝ)) := by
    calc (M : ℝ) * (M : ℝ) = (M : ℝ) ^ 2 := (sq _).symm
      _ ≤ ((M : ℝ) * D + (M : ℝ)) * (I.card : ℝ) := hI_real.trans
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      _ = (M : ℝ) * ((D + 1) * (I.card : ℝ)) := by ring
  have hge := hk.trans (le_of_mul_le_mul_left hstep (by exact_mod_cast hM_pos))
  exact ⟨I, hI_indep, by exact_mod_cast le_of_mul_le_mul_left hge (by positivity)⟩

/-- **Existence of Pair-Stars or Pair-Matchings** (Lemma 3.1): for every
`C > 1`, there exist `ε > 0` and `n_C : ℕ` such that every `C`-bipartite-Ramsey graph `G` with
`|V₁| ≥ |V₂| / 2 ≥ n_C` contains either an `ε`-pair-star of size `⌈√|V₁|⌉₊` or an
`ε`-pair-matching of size `⌈√|V₁|⌉₊` in `V₁`. -/
theorem exists_pairStar_or_pairMatching {C : ℝ} (hC : 1 < C) :
    ∃ ε > 0, ∃ n_C : ℕ, ∀ {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] (G : SimpleGraph (V₁ ⊕ V₂)),
      G ≤ completeBipartiteGraph V₁ V₂ → IsBipartiteRamsey G C →
      (n_C : ℝ) ≤ (Fintype.card V₂ : ℝ) / 2 → (Fintype.card V₂ : ℝ) / 2 ≤ (Fintype.card V₁ : ℝ) →
      Nonempty (PairStar G ε ⌈Real.sqrt (Fintype.card V₁)⌉₊) ∨
        Nonempty (PairMatching G ε ⌈Real.sqrt (Fintype.card V₁)⌉₊) := by
  obtain ⟨ε_rich, hε_rich_pos, hrich_unif⟩ := rich_lemma_uniform (by positivity : 0 < C)
  let ε₀ : ℝ := ε_rich / 2; have hε₀_pos : 0 < ε₀ := by positivity
  let δ : ℝ := min (1 / 2) (ε₀ / 2)
  obtain ⟨n_rich, hn_rich⟩ := hrich_unif (by positivity : 0 < δ)
  let ε_pm : ℝ := ε₀ * ε_rich / 2; let n_C : ℕ := max n_rich ((28 : ℕ) ^ 20)
  refine ⟨min ε₀ ε_pm, lt_min hε₀_pos (by positivity), n_C,
    fun {V₁ V₂} _ _ G hG_le hG_ram hn_V₂ hV₂_V₁ ↦ ?_⟩
  classical
  set N₁ := Fintype.card V₁; set N₂ := Fintype.card V₂
  have hn_N₁ : n_C ≤ N₁ := by exact_mod_cast hn_V₂.trans hV₂_V₁
  have hn_N₂ : n_C ≤ N₂ := by exact_mod_cast (show (n_C : ℝ) ≤ (N₂ : ℝ) by linarith)
  have hprops := rich_properties (min_le_left _ _) hε_rich_pos.le
    (hn_rich G hG_le hG_ram ((le_max_left _ _).trans hn_N₁) ((le_max_left _ _).trans hn_N₂))
  have hG_div : IsBipartiteDiverseOneSide G ε₀ := hprops.1.1
  have hδ_le : δ ≤ ε₀ / 2 := min_le_right _ _
  have hG_pdiv : IsPairDiverseOneSide G ε_pm ε₀ := (hprops.2 (by linarith)).1
  set u : ℝ := (N₁ : ℝ) ^ ((1 : ℝ) / 20)
  have hu_ge : (28 : ℝ) ≤ u := by
    have hpow : ((28 : ℝ) ^ (20 : ℕ)) ≤ (N₁ : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans hn_N₁)
    have hr := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / 20)
    have hlhs : ((28 : ℝ) ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) = 28 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hlhs] at hr
  have hu1_ge : (1 : ℝ) ≤ u := by linarith
  have pow_u_ge (a : ℕ) (ha : 1 ≤ a) : (28 : ℝ) ≤ u ^ a :=
    hu_ge.trans ((pow_one u).symm.le.trans (pow_le_pow_right₀ hu1_ge ha))
  have hu4 : u ^ 4 = (N₁ : ℝ) ^ ((1 : ℝ) / 5) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N₁)]; norm_num
  have hu10 : u ^ 10 = Real.sqrt N₁ := by
    rw [Real.sqrt_eq_rpow]; dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N₁)]; norm_num
  have hu20 : u ^ 20 = (N₁ : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N₁)]; norm_num
  set w := Nat.sqrt N₂
  have hw_pos : 0 < w := Nat.sqrt_pos.mpr
    (((one_le_pow₀ (by omega : 1 ≤ 28)).trans (le_max_right _ _)).trans hn_N₂)
  let G_deg : SimpleGraph V₁ :=
    { Adj := fun x y ↦ x ≠ y ∧ bipDeg G Finset.univ x / w = bipDeg G Finset.univ y / w,
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hdeg_edges : u ^ 30 / 4 ≤ (G_deg.edgeFinset.card : ℝ) := by
    let B (j : ℕ) : Finset V₁ := Finset.univ.filter fun x : V₁ ↦ bipDeg G Finset.univ x / w = j
    have hcover : (Finset.range (w + 3)).biUnion B = Finset.univ := by
      ext x; simp only [mem_biUnion, mem_univ, iff_true, B, mem_filter, mem_range, true_and]
      refine ⟨bipDeg G Finset.univ x / w, (Nat.div_lt_iff_lt_mul hw_pos).mpr ?_, rfl⟩
      have hdeg_le : bipDeg G Finset.univ x ≤ N₂ := by simpa using bipDeg_le_card G Finset.univ x
      have hN₂_lt : N₂ < (w + 1) * (w + 1) := Nat.lt_succ_sqrt N₂; nlinarith
    have hdisj : (Finset.range (w + 3) : Set ℕ).PairwiseDisjoint B := fun _ _ _ _ hij ↦
      disjoint_left.mpr fun _ h₁ h₂ ↦ hij ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    have hsum_B : ∑ j ∈ Finset.range (w + 3), (B j).card = N₁ := by
      have hc := Finset.card_biUnion hdisj; rwa [hcover, Finset.card_univ, eq_comm] at hc
    have hsum_sq :
        ∑ j ∈ Finset.range (w + 3), (B j).card ^ 2 = 2 * G_deg.edgeFinset.card + N₁ := by
      have h1 : ∑ x : V₁, (G_deg.degree x + 1) = 2 * G_deg.edgeFinset.card + N₁ := by
        rw [sum_add_distrib, G_deg.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
          smul_eq_mul, mul_one]
      rw [← h1, ← hcover, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hinner : ∑ x ∈ B j, (G_deg.degree x + 1) = ∑ _x ∈ B j, (B j).card := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hj : bipDeg G Finset.univ x / w = j := (Finset.mem_filter.mp hx).2
        have hnbr : G_deg.neighborFinset x = (B j).erase x := by
          ext y; simp only [G_deg, B, mem_neighborFinset, mem_erase, mem_filter, mem_univ,
            true_and, hj, ne_comm, eq_comm]
        rw [← card_neighborFinset_eq_degree, hnbr]
        have := Finset.card_erase_of_mem hx; have := Finset.card_pos.mpr ⟨x, hx⟩; omega
      rw [hinner, Finset.sum_const, smul_eq_mul, sq]
    have hcs : N₁ ^ 2 ≤ (w + 3) * (2 * G_deg.edgeFinset.card + N₁) := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (w + 3)) (f := fun j ↦ (B j).card)
      rwa [hsum_B, Finset.card_range, hsum_sq] at h
    have hcs_real : u ^ 40 ≤ ((w : ℝ) + 3) * (2 * (G_deg.edgeFinset.card : ℝ) + u ^ 20) := by
      have hc : ((N₁ : ℝ)) ^ 2 ≤ ((w : ℝ) + 3) * (2 * (G_deg.edgeFinset.card : ℝ) + (N₁ : ℝ)) :=
        by exact_mod_cast hcs
      rwa [← show u ^ 40 = (N₁ : ℝ) ^ 2 by rw [← hu20]; ring, ← hu20] at hc
    have hw_le : (w : ℝ) ≤ (3 / 2 : ℝ) * u ^ 10 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 : (w : ℝ) ^ 2 ≤ (N₂ : ℝ) := by rw [sq]; exact_mod_cast Nat.sqrt_le N₂
      linarith [hu20, show (0 : ℝ) ≤ u ^ 20 by positivity,
        show ((3 / 2 : ℝ) * u ^ 10) ^ 2 = (9 / 4 : ℝ) * u ^ 20 by ring]
    have hu10_ge : (28 : ℝ) ≤ u ^ 10 := pow_u_ge 10 (by omega)
    have hmul_le : u ^ 40 ≤ (7 / 4 : ℝ) * u ^ 10 * (2 * (G_deg.edgeFinset.card : ℝ) + u ^ 20) :=
      hcs_real.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hcancel : u ^ 30 ≤ (7 / 4 : ℝ) * (2 * (G_deg.edgeFinset.card : ℝ) + u ^ 20) :=
      le_of_mul_le_mul_right (by linarith [show u ^ 30 * u ^ 10 = u ^ 40 by ring,
        show ((7 / 4 : ℝ) * (2 * (G_deg.edgeFinset.card : ℝ) + u ^ 20)) * u ^ 10 =
          (7 / 4 : ℝ) * u ^ 10 * (2 * (G_deg.edgeFinset.card : ℝ) + u ^ 20) by ring])
        (by positivity : 0 < u ^ 10)
    have hu30_20 : 28 * u ^ 20 ≤ u ^ 30 :=
      (mul_le_mul_of_nonneg_right hu10_ge (by positivity)).trans_eq (by ring)
    linarith
  let H : SimpleGraph V₁ :=
    { Adj := fun x y ↦ x ≠ y ∧ bipDeg G Finset.univ x / w = bipDeg G Finset.univ y / w ∧
        ε₀ * (N₂ : ℝ) ≤ ((bipDiv G x y).card : ℝ),
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, by rw [bipDiv_comm]; exact h.2.2⟩⟩,
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let H_bad : SimpleGraph V₁ :=
    { Adj := fun x y ↦ x ≠ y ∧ ((bipDiv G x y).card : ℝ) ≤ ε₀ * (N₂ : ℝ),
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [bipDiv_comm]; exact h.2⟩⟩,
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hbad_edges : (H_bad.edgeFinset.card : ℝ) ≤ u ^ 24 / 2 := by
    have hdeg_bad (v : V₁) : (H_bad.degree v : ℝ) ≤ (N₁ : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← card_neighborFinset_eq_degree]
      exact hG_div v (H_bad.neighborFinset v) fun _ hy ↦ ((mem_neighborFinset _ _ _).mp hy).2
    have hsum : 2 * (H_bad.edgeFinset.card : ℝ) = ∑ v : V₁, (H_bad.degree v : ℝ) := by
      exact_mod_cast H_bad.sum_degrees_eq_twice_card_edges.symm
    have hsum_le : ∑ v : V₁, (H_bad.degree v : ℝ) ≤ u ^ 24 :=
      (sum_le_sum fun v _ ↦ hdeg_bad v).trans
        (by rw [sum_const, card_univ, nsmul_eq_mul, ← hu4, ← hu20]; ring_nf; rfl)
    linarith
  have hG_deg_sub : G_deg.edgeFinset ⊆ H.edgeFinset ∪ H_bad.edgeFinset := by
    intro e he; rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ x y =>
      rw [mem_edgeSet] at he
      rcases le_or_gt (ε₀ * (N₂ : ℝ)) ((bipDiv G x y).card : ℝ) with hdiv | hndiv
      exacts [mem_union_left _ (mem_edgeFinset.mpr ⟨he.1, he.2, hdiv⟩),
        mem_union_right _ (mem_edgeFinset.mpr ⟨he.1, hndiv.le⟩)]
  have hu6_ge : (64 : ℝ) ≤ u ^ 6 := by
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2) (by linarith : (2 : ℝ) ≤ u) 6
    norm_num at hp; exact hp
  have hu24_30 : 64 * u ^ 24 ≤ u ^ 30 :=
    (mul_le_mul_of_nonneg_right hu6_ge (by positivity)).trans_eq (by ring)
  have hH_edges : u ^ 30 / 8 ≤ (H.edgeFinset.card : ℝ) := by
    have hc : (G_deg.edgeFinset.card : ℝ) ≤
        (H.edgeFinset.card : ℝ) + (H_bad.edgeFinset.card : ℝ) := by
      exact_mod_cast (card_le_card hG_deg_sub).trans (card_union_le _ _)
    linarith
  let m : ℕ := ⌊u ^ 15 / 4⌋₊
  have hm_pos : 1 ≤ m := Nat.le_floor (by linarith [pow_u_ge 15 (by omega)])
  have hm_edges : 2 * m ^ 2 ≤ H.edgeFinset.card := by
    have hm_le : (m : ℝ) ≤ u ^ 15 / 4 := Nat.floor_le (by positivity)
    have hsq : 2 * (m : ℝ) ^ 2 ≤ u ^ 30 / 8 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2; linarith
    exact_mod_cast hsq.trans hH_edges
  have hH_deg_diff (x y : V₁) (hadj : H.Adj x y) :
      |(bipDeg G Finset.univ x : ℝ) - (bipDeg G Finset.univ y : ℝ)| ≤ Real.sqrt N₂ := by
    have bnd (z : V₁) :
        (w : ℝ) * ((bipDeg G Finset.univ z / w : ℕ) : ℝ) ≤ (bipDeg G Finset.univ z : ℝ) ∧
          (bipDeg G Finset.univ z : ℝ) ≤ (w : ℝ) * (((bipDeg G Finset.univ z / w : ℕ) : ℝ) + 1) :=
      ⟨by exact_mod_cast Nat.mul_div_le _ _, by
        have hlt : bipDeg G Finset.univ z < w * (bipDeg G Finset.univ z / w + 1) := by
          rw [mul_comm w, add_mul, one_mul]; exact Nat.lt_div_mul_add hw_pos
        exact_mod_cast hlt.le⟩
    have bx := bnd x; have by_ := bnd y; rw [← hadj.2.1] at by_
    exact (abs_le.mpr ⟨by linarith, by linarith⟩ : _ ≤ (w : ℝ)).trans
      (Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le N₂))
  have hm_bound : (2 * (N₁ : ℝ) ^ ((1 : ℝ) / 5) + 1) * (⌈Real.sqrt N₁⌉₊ : ℝ) ≤ (m : ℝ) := by
    rw [← hu4, ← hu10]
    have hceil_le : (⌈u ^ 10⌉₊ : ℝ) ≤ 2 * u ^ 10 := by
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ u ^ 10),
        one_le_pow₀ hu1_ge (n := 10)]
    have hprod_le : (2 * u ^ 4 + 1) * (⌈u ^ 10⌉₊ : ℝ) ≤ 6 * u ^ 14 :=
      (mul_le_mul (by linarith [one_le_pow₀ hu1_ge (n := 4)] : 2 * u ^ 4 + 1 ≤ 3 * u ^ 4) hceil_le
        (by positivity) (by positivity)).trans_eq (by ring)
    have hu15_14 : 28 * u ^ 14 ≤ u ^ 15 :=
      (mul_le_mul_of_nonneg_right hu_ge (by positivity)).trans_eq (by ring)
    linarith [(Nat.sub_one_lt_floor (u ^ 15 / 4)).le, one_le_pow₀ hu1_ge (n := 14)]
  rcases exists_highDeg_or_matching H hm_edges with ⟨x₀, hx₀⟩ | ⟨raw, hraw_adj, hraw_disj⟩
  · rw [← card_neighborFinset_eq_degree] at hx₀
    obtain ⟨L₀, hL₀_sub, hL₀_card⟩ := Finset.exists_subset_card_eq hx₀
    let B_star : SimpleGraph L₀ :=
      { Adj := fun a b ↦ a ≠ b ∧ ((bipDiv G a.1 b.1).card : ℝ) < ε₀ * (N₂ : ℝ),
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [bipDiv_comm]; exact h.2⟩⟩,
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hB_deg (a : L₀) : (B_star.degree a : ℝ) ≤ (N₁ : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← card_neighborFinset_eq_degree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      refine hG_div a.1 _ fun b hb ↦ ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb; exact ((mem_neighborFinset _ a v).mp hv).2.le
    have hB_edges : 2 * (B_star.edgeFinset.card : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * (N₁ : ℝ) ^ ((1 : ℝ) / 5) := by
      have hsum : 2 * (B_star.edgeFinset.card : ℝ) = ∑ a : L₀, (B_star.degree a : ℝ) := by
        exact_mod_cast B_star.sum_degrees_eq_twice_card_edges.symm
      rw [hsum]; exact (sum_le_sum fun a _ ↦ hB_deg a).trans
        (by rw [sum_const, card_univ, Fintype.card_coe, hL₀_card, nsmul_eq_mul])
    have hm_star :
        ((N₁ : ℝ) ^ ((1 : ℝ) / 5) + 1) * (⌈Real.sqrt N₁⌉₊ : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ (N₁ : ℝ) ^ ((1 : ℝ) / 5) := by positivity
      have h1 := mul_le_mul_of_nonneg_right
        (by linarith : (N₁ : ℝ) ^ ((1 : ℝ) / 5) + 1 ≤ 2 * (N₁ : ℝ) ^ ((1 : ℝ) / 5) + 1)
        (Nat.cast_nonneg ⌈Real.sqrt N₁⌉₊)
      push_cast; linarith
    obtain ⟨I₀, hI₀_indep, hk_le⟩ := exists_indepSet_card_ge B_star (Nat.succ_pos m)
      (by rw [Fintype.card_coe, hL₀_card]) (by positivity) hB_edges hm_star
    refine Or.inl ⟨((PairStar.mk x₀ (I₀.map ⟨Subtype.val, Subtype.val_injective⟩) ?_
      (card_map _) (fun x hx ↦ ?_) (fun x y hx hy hne ↦ ?_)).take hk_le).monoEps
      (min_le_left _ _)⟩
    · simp only [mem_map, Function.Embedding.coeFn_mk]; rintro ⟨a, _, ha⟩
      exact H.ne_of_adj ((mem_neighborFinset H x₀ a.1).mp (hL₀_sub a.2)) ha.symm
    · obtain ⟨a, _, rfl⟩ := mem_map.mp hx
      exact hH_deg_diff a.1 x₀ ((mem_neighborFinset H x₀ a.1).mp (hL₀_sub a.2)).symm
    · rcases hx with hx₀ | hx <;> rcases hy with hy₀ | hy
      · exact absurd (hx₀.trans hy₀.symm) hne
      · obtain ⟨b, _, rfl⟩ := mem_map.mp hy; rw [hx₀]
        exact ((mem_neighborFinset H x₀ b.1).mp (hL₀_sub b.2)).2.2
      · obtain ⟨a, _, rfl⟩ := mem_map.mp hx; rw [hy₀, bipDiv_comm]
        exact ((mem_neighborFinset H x₀ a.1).mp (hL₀_sub a.2)).2.2
      · obtain ⟨a, haI, rfl⟩ := mem_map.mp hx; obtain ⟨b, hbI, rfl⟩ := mem_map.mp hy
        have hab_ne : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
        exact not_lt.mp fun hlt ↦ hI₀_indep haI hbI hab_ne ⟨hab_ne, hlt⟩
  · let p (i : Fin m) : V₁ × V₁ :=
      if bipDeg G Finset.univ (raw i).2 ≤ bipDeg G Finset.univ (raw i).1
      then raw i else ((raw i).2, (raw i).1)
    have hp_adj (i : Fin m) : H.Adj (p i).1 (p i).2 := by
      dsimp [p]; split_ifs; exacts [hraw_adj i, (hraw_adj i).symm]
    have hp_ne (i : Fin m) : (p i).1 ≠ (p i).2 := H.ne_of_adj (hp_adj i)
    have hp_ord (i : Fin m) : IsOrderedPair G (p i).1 (p i).2 := by
      rw [isOrderedPair_iff]; dsimp [p]; split_ifs with h; exacts [h, Nat.le_of_not_ge h]
    have hp_raw (i : Fin m) (z : V₁) (hz : z = (p i).1 ∨ z = (p i).2) :
        z = (raw i).1 ∨ z = (raw i).2 := by dsimp [p] at hz; split_ifs at hz <;> tauto
    have hne_c {i j : Fin m} (hij : i ≠ j) {a b : V₁}
        (ha : a = (p i).1 ∨ a = (p i).2) (hb : b = (p j).1 ∨ b = (p j).2) : a ≠ b := by
      have hd := hraw_disj i j hij
      rcases hp_raw i a ha with rfl | rfl <;> rcases hp_raw j b hb with rfl | rfl
      exacts [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
    have hp_disj (i j : Fin m) (hij : i ≠ j) :
        (p i).1 ≠ (p j).1 ∧ (p i).1 ≠ (p j).2 ∧ (p i).2 ≠ (p j).1 ∧ (p i).2 ≠ (p j).2 :=
      ⟨hne_c hij (.inl rfl) (.inl rfl), hne_c hij (.inl rfl) (.inr rfl),
        hne_c hij (.inr rfl) (.inl rfl), hne_c hij (.inr rfl) (.inr rfl)⟩
    have hp_inj : Function.Injective p := fun i j heq ↦ by
      by_contra hne; exact (hp_disj i j hne).1 (congrArg Prod.fst heq)
    let BadDir (i j : Fin m) : Prop := i ≠ j ∧
      ((bipDeg (bipartiteCompl G) (bipDivb G (p i).1 (p i).2) (p j).1 : ℝ) < ε_pm * (N₂ : ℝ) ∨
        (bipDeg (bipartiteCompl G) (bipDivb G (p i).1 (p i).2) (p j).2 : ℝ) < ε_pm * (N₂ : ℝ))
    let B_match : SimpleGraph (Fin m) :=
      { Adj := fun i j ↦ BadDir i j ∨ BadDir j i, symm := ⟨fun _ _ h ↦ h.symm⟩,
        loopless := ⟨fun _ h ↦ h.elim (fun h₁ ↦ h₁.1 rfl) (fun h₂ ↦ h₂.1 rfl)⟩ }
    let J (i : Fin m) : Finset (Fin m) := Finset.univ.filter fun j ↦ BadDir i j
    have hJ_card (i : Fin m) : ((J i).card : ℝ) ≤ (N₁ : ℝ) ^ ((1 : ℝ) / 5) := by
      rw [← Finset.card_image_of_injective (J i) hp_inj]
      refine hG_pdiv (p i).1 (p i).2 (hp_ne i) (hp_ord i) (hp_adj i).2.2 ((J i).image p)
        (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ hne ↦ ?_) (fun q hq ↦ ?_)
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hq; exact hp_ne j
      · obtain ⟨j₁, _, rfl⟩ := mem_image.mp hq₁; obtain ⟨j₂, _, rfl⟩ := mem_image.mp hq₂
        exact hp_disj j₁ j₂ fun h ↦ hne (congrArg p h)
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
        exact ((mem_filter.mp hj).2.2).imp le_of_lt le_of_lt
    have hB_sub :
        B_match.edgeFinset ⊆ Finset.univ.biUnion fun i : Fin m ↦ (J i).image fun j ↦ s(i, j) := by
      intro e he; rw [mem_edgeFinset] at he; induction e using Sym2.ind with | _ i j =>
        rw [mem_edgeSet] at he; rcases he with hij | hji
        · exact mem_biUnion.mpr ⟨i, mem_univ i,
            mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hij⟩, rfl⟩⟩
        · exact mem_biUnion.mpr ⟨j, mem_univ j,
            mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hji⟩, Sym2.eq_swap⟩⟩
    have hB_edges : 2 * (B_match.edgeFinset.card : ℝ) ≤
        (m : ℝ) * (2 * (N₁ : ℝ) ^ ((1 : ℝ) / 5)) := by
      have hnat : B_match.edgeFinset.card ≤ ∑ i : Fin m, (J i).card :=
        (card_le_card hB_sub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le))
      have h1 : (B_match.edgeFinset.card : ℝ) ≤ (m : ℝ) * (N₁ : ℝ) ^ ((1 : ℝ) / 5) :=
        (show (B_match.edgeFinset.card : ℝ) ≤ ∑ i : Fin m, ((J i).card : ℝ) by
          exact_mod_cast hnat).trans ((sum_le_sum fun i _ ↦ hJ_card i).trans
            (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
      linarith
    obtain ⟨I, hI_indep, hk_le⟩ := exists_indepSet_card_ge B_match hm_pos (Fintype.card_fin m)
      (by positivity) hB_edges hm_bound
    let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
    refine Or.inr ⟨((PairMatching.mk (fun a ↦ p (eI a).1) (fun a ↦ hp_ne (eI a).1)
      (fun a b hab ↦ hp_disj (eI a).1 (eI b).1 (Subtype.val_injective.ne (eI.injective.ne hab)))
      (fun a ↦ hp_ord (eI a).1) (fun a ↦ ?_) (fun a b hab ↦ ?_)).take hk_le).monoEps
      (min_le_right _ _)⟩
    · rw [bipDegDiff_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact (le_abs_self _).trans (hH_deg_diff _ _ (hp_adj (eI a).1))
    · have hne : (eI a).1 ≠ (eI b).1 := Subtype.val_injective.ne (eI.injective.ne hab)
      have hnadj : ¬ B_match.Adj (eI a).1 (eI b).1 := hI_indep (eI a).2 (eI b).2 hne
      exact ⟨not_lt.mp fun hlt ↦ hnadj (Or.inl ⟨hne, Or.inl hlt⟩),
        not_lt.mp fun hlt ↦ hnadj (Or.inl ⟨hne, Or.inr hlt⟩)⟩

end Papers.arxiv_2207_12874
