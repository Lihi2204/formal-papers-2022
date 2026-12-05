module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12034.HyperstarWindmill

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clique-Star Hypergraph Family and Hub Centrality Decay

Defines the clique-star `k`-uniform hypergraph `cliqueStar m η k` (`K_m^{(k)} ∪ S(η, k)` sharing
hub vertex `.clique 0`), establishes its `k`-uniformity, connectivity, and automorphism orbit
symmetries, derives its hypergraph principal eigenequations (`cliqueStar_hypergraph_eigeneqs`), and
proves the hub centrality upper bound `y (.clique 0) ^ k ≤ 2 ^ k / (m - 1)` when
`η / ((m - 1).choose (k - 1))^k ≤ 1 / 2` (`cliqueStar_hub_principalEigenvec_pow_le`) for
`arXiv:2201.12034v1`, under standard Lean axioms.

## Main declarations

- `CliqueStarVert`, `instNonemptyCliqueStarVert`, `cliqueStarVert_nontrivial`, `sum_cliqueStarVert`:
  vertex type and summation decomposition for `cliqueStar m η k`.
- `cliqueBlock`, `cliqueBlock_def`, `mem_cliqueBlock_iff`, `card_cliqueBlock`,
  `cliqueStarPetal`, `cliqueStarPetal_def`, `cliqueStarPetal_eq_insert`, `mem_cliqueStarPetal_iff`,
  `card_cliqueStarPetal`, `cliqueStarPetal_injective`: clique and hyperstar-petal building blocks.
- `cliqueStar`, `cliqueStar_def`, `cliqueStar_vertexSet`, `mem_cliqueStar_edgeFinset_iff`,
  `cliqueStar_isUniform`, `cliqueStar_isConnected`: the `k`-uniform connected hypergraph
  `K_m^{(k)} ∪ S(η, k)`.
- `cliqueStar_clique_vecs_eq`, `cliqueStar_leaf_vecs_eq`, `cliqueStar_hypergraph_eigeneqs`,
  `cliqueStar_hub_principalEigenvec_pow_le`: orbit symmetries, hypergraph eigenequations, and hub
  centrality upper bound.

## Source correspondence

Supports the tight Chebyshev centrality supremum `chebyshevSup k = 1 / 2` for `k ≥ 3` in Section
6 of `main.tex`
(`arXiv:2201.12034v1`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Finset Matrix
open Hypergraph

namespace Papers.arxiv_2201_12034

/-! ### Section 6.4: Clique-star hypergraph family and hypergraph hub decay -/

section CliqueStarDefs

/-- Vertex type of the clique-star hypergraph `K_m^{(k)} ∪ S(η, k)` sharing vertex `.clique 0`. -/
inductive CliqueStarVert (m η k : ℕ) : Type
  | clique : Fin m → CliqueStarVert m η k
  | leaf : Fin η → Fin (k - 1) → CliqueStarVert m η k
  deriving DecidableEq, Fintype

instance instNonemptyCliqueStarVert (m η k : ℕ) [NeZero m] :
    Nonempty (CliqueStarVert m η k) :=
  ⟨.clique ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩⟩

theorem cliqueStarVert_nontrivial {m η k : ℕ} (hm : 2 ≤ m) :
    Nontrivial (CliqueStarVert m η k) :=
  ⟨⟨.clique ⟨0, by omega⟩, .clique ⟨1, by omega⟩, fun h ↦ by cases h⟩⟩

private def cliqueStarVertEquivSum (m η k : ℕ) :
    CliqueStarVert m η k ≃ Fin m ⊕ (Fin η × Fin (k - 1)) where
  toFun | .clique i => Sum.inl i | .leaf j r => Sum.inr (j, r)
  invFun | Sum.inl i => .clique i | Sum.inr p => .leaf p.1 p.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

lemma sum_cliqueStarVert {α : Type*} [AddCommMonoid α] (m η k : ℕ)
    (f : CliqueStarVert m η k → α) :
    ∑ v : CliqueStarVert m η k, f v =
      (∑ i : Fin m, f (.clique i)) + ∑ j : Fin η, ∑ r : Fin (k - 1), f (.leaf j r) := by
  rw [← Equiv.sum_comp (cliqueStarVertEquivSum m η k).symm, Fintype.sum_sum_type,
    Fintype.sum_prod_type]; rfl

/-- Clique vertex block `{.clique i | i : Fin m}` of `cliqueStar m η k`. -/
def cliqueBlock (m η k : ℕ) : Finset (CliqueStarVert m η k) :=
  Finset.univ.image CliqueStarVert.clique

lemma cliqueBlock_def (m η k : ℕ) :
    cliqueBlock m η k = Finset.univ.image CliqueStarVert.clique := rfl

@[simp, grind =] theorem mem_cliqueBlock_iff (m η k : ℕ) (v : CliqueStarVert m η k) :
    v ∈ cliqueBlock m η k ↔ ∃ i : Fin m, v = .clique i := by
  simp [cliqueBlock_def, eq_comm]

theorem card_cliqueBlock (m η k : ℕ) : (cliqueBlock m η k).card = m := by
  rw [cliqueBlock_def, Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]

/-- The `j`-th hyperstar petal `{.clique 0} ∪ {.leaf j r | r : Fin (k - 1)}` of
`cliqueStar m η k`. -/
def cliqueStarPetal (m η k : ℕ) (j : Fin η) : Finset (CliqueStarVert m η k) :=
  Finset.univ.filter fun v ↦
    (∃ i : Fin m, i.val = 0 ∧ v = .clique i) ∨ ∃ r : Fin (k - 1), v = .leaf j r

lemma cliqueStarPetal_def (m η k : ℕ) (j : Fin η) :
    cliqueStarPetal m η k j = Finset.univ.filter fun v : CliqueStarVert m η k ↦
      (∃ i : Fin m, i.val = 0 ∧ v = .clique i) ∨ ∃ r : Fin (k - 1), v = .leaf j r := rfl

theorem cliqueStarPetal_eq_insert {m η k : ℕ} (hm : 1 ≤ m) (j : Fin η) :
    cliqueStarPetal m η k j =
      insert (.clique ⟨0, hm⟩) (Finset.univ.image (CliqueStarVert.leaf j)) := by
  ext v; cases v with
  | clique i =>
    simp only [cliqueStarPetal_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_image, CliqueStarVert.clique.injEq, reduceCtorEq, exists_false,
      or_false]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ Fin.ext (h2 ▸ h1), fun h ↦ by rw [h]; exact ⟨⟨0, hm⟩, rfl, rfl⟩⟩
  | leaf j' r => simp [cliqueStarPetal_def, eq_comm]

theorem mem_cliqueStarPetal_iff {m η k : ℕ} (hm : 1 ≤ m) (j : Fin η) (v : CliqueStarVert m η k) :
    v ∈ cliqueStarPetal m η k j ↔
      v = .clique ⟨0, hm⟩ ∨ ∃ r : Fin (k - 1), v = .leaf j r := by
  rw [cliqueStarPetal_eq_insert hm j]; simp [eq_comm]

theorem card_cliqueStarPetal {m η k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (j : Fin η) :
    (cliqueStarPetal m η k j).card = k := by
  rw [cliqueStarPetal_eq_insert hm j, Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]; omega

theorem cliqueStarPetal_injective {m η k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) :
    Function.Injective (cliqueStarPetal m η k) := by
  intro j₁ j₂ h
  have hmem : CliqueStarVert.leaf (m := m) j₁ ⟨0, by omega⟩ ∈ cliqueStarPetal m η k j₂ :=
    h ▸ (mem_cliqueStarPetal_iff hm j₁ _).mpr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)
  rcases (mem_cliqueStarPetal_iff hm j₂ _).mp hmem with h0 | ⟨_, hleaf⟩ <;>
    [cases h0; (cases hleaf; rfl)]

/-- The clique-star hypergraph `K_m^{(k)} ∪ S(η, k)` sharing vertex `.clique 0`. -/
def cliqueStar (m η k : ℕ) : Hypergraph (CliqueStarVert m η k) where
  vertexSet := Set.univ
  edgeSet :=
    { e : Set (CliqueStarVert m η k) |
      (∃ s ∈ (cliqueBlock m η k).powersetCard k, (s : Set _) = e) ∨
      (∃ j : Fin η, (cliqueStarPetal m η k j : Set _) = e) }
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma cliqueStar_def (m η k : ℕ) : cliqueStar m η k =
    { vertexSet := Set.univ
      edgeSet :=
        { e : Set (CliqueStarVert m η k) |
          (∃ s ∈ (cliqueBlock m η k).powersetCard k, (s : Set _) = e) ∨
          (∃ j : Fin η, (cliqueStarPetal m η k j : Set _) = e) }
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem cliqueStar_vertexSet (m η k : ℕ) : V(cliqueStar m η k) = Set.univ := rfl

theorem mem_cliqueStar_edgeFinset_iff (m η k : ℕ)
    (e : Finset (CliqueStarVert m η k)) :
    e ∈ (cliqueStar m η k).edgeFinset ↔
      e ∈ (cliqueBlock m η k).powersetCard k ∨ ∃ j : Fin η, e = cliqueStarPetal m η k j := by
  rw [Hypergraph.mem_edgeFinset, cliqueStar_def, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨s, hs, h⟩ | ⟨j, h⟩)
    · exact Or.inl ((Finset.coe_inj.mp h) ▸ hs)
    · exact Or.inr ⟨j, (Finset.coe_inj.mp h).symm⟩
  · rintro (hs | ⟨j, rfl⟩)
    · exact Or.inl ⟨e, hs, rfl⟩
    · exact Or.inr ⟨j, rfl⟩

theorem cliqueStar_isUniform (m η k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (cliqueStar m η k).IsUniform k := by
  intro e he; rw [cliqueStar_def] at he
  rcases he with ⟨s, hs, rfl⟩ | ⟨j, rfl⟩
  · exact ⟨s.finite_toSet, by rw [Set.ncard_coe_finset]; exact (Finset.mem_powersetCard.mp hs).2⟩
  · exact ⟨(cliqueStarPetal m η k j).finite_toSet, by
      rw [Set.ncard_coe_finset]; exact card_cliqueStarPetal hm hk j⟩

private lemma card_fin_filter_lt {m r : ℕ} (hr : r ≤ m) :
    (Finset.univ.filter fun a : Fin m ↦ a.val < r).card = r := by
  have hcard : (Finset.univ.filter fun a : Fin m ↦ a.val < r).card =
      (Finset.univ : Finset (Fin r)).card :=
    Finset.card_bij (fun (a : Fin m) ha ↦ (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin r))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
  simpa using hcard

theorem cliqueStar_isConnected {m η k : ℕ} [NeZero m] (hk : 2 ≤ k) (hm : k ≤ m) :
    (cliqueStar m η k).IsConnected := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  let _ := cliqueStarVert_nontrivial (η := η) (k := k) (by omega : 2 ≤ m)
  rw [Hypergraph.isConnected_iff_exists_walk]
  let v₀ : CliqueStarVert m η k := .clique ⟨0, hm1⟩
  refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  have hto : ∀ x : CliqueStarVert m η k, Nonempty ((cliqueStar m η k).Walk x v₀) := fun x ↦ by
    cases x with
    | clique i =>
      by_cases hi0 : i = ⟨0, hm1⟩
      · subst hi0; exact ⟨Hypergraph.Walk.nil (Set.mem_univ _)⟩
      · by_cases hik : i.val < k - 1
        · let t : Finset (Fin m) := Finset.univ.filter fun a : Fin m ↦ a.val < k
          let s : Finset (CliqueStarVert m η k) := t.image .clique
          have hs_mem : (s : Set (CliqueStarVert m η k)) ∈ E(cliqueStar m η k) := by
            rw [cliqueStar_def, Set.mem_ofPred_eq]
            refine Or.inl ⟨s, Finset.mem_powersetCard.mpr
              ⟨Finset.image_subset_iff.mpr fun a _ ↦ (mem_cliqueBlock_iff _ _ _ _).mpr ⟨a, rfl⟩,
                by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  card_fin_filter_lt hm]⟩, rfl⟩
          have h0lt : (⟨0, hm1⟩ : Fin m).val < k := by dsimp; omega
          exact ⟨Hypergraph.Walk.single (s : Set _) hs_mem
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem CliqueStarVert.clique
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.val < k by omega⟩)))
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem CliqueStarVert.clique
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0lt⟩)))
            (fun h : CliqueStarVert.clique i = v₀ ↦ by
              dsimp [v₀] at h; exact hi0 (CliqueStarVert.clique.inj h))⟩
        · let t : Finset (Fin m) := insert i (Finset.univ.filter fun a : Fin m ↦ a.val < k - 1)
          have hinot : i ∉ Finset.univ.filter fun a : Fin m ↦ a.val < k - 1 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
          let s : Finset (CliqueStarVert m η k) := t.image .clique
          have hs_mem : (s : Set (CliqueStarVert m η k)) ∈ E(cliqueStar m η k) := by
            rw [cliqueStar_def, Set.mem_ofPred_eq]
            refine Or.inl ⟨s, Finset.mem_powersetCard.mpr
              ⟨Finset.image_subset_iff.mpr fun a _ ↦ (mem_cliqueBlock_iff _ _ _ _).mpr ⟨a, rfl⟩,
                by rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
                  Finset.card_insert_of_notMem hinot, card_fin_filter_lt (by omega)]; omega⟩, rfl⟩
          have h0lt : (⟨0, hm1⟩ : Fin m).val < k - 1 := by dsimp; omega
          exact ⟨Hypergraph.Walk.single (s : Set _) hs_mem
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem CliqueStarVert.clique
              (Finset.mem_insert_self i _)))
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem CliqueStarVert.clique
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0lt⟩))))
            (fun h : CliqueStarVert.clique i = v₀ ↦ by
              dsimp [v₀] at h; exact hi0 (CliqueStarVert.clique.inj h))⟩
    | leaf j r =>
      have he_mem : (cliqueStarPetal m η k j : Set _) ∈ E(cliqueStar m η k) := by
        rw [cliqueStar_def, Set.mem_ofPred_eq]; exact Or.inr ⟨j, rfl⟩
      exact ⟨Hypergraph.Walk.single (cliqueStarPetal m η k j : Set _) he_mem
        (Finset.mem_coe.mpr ((mem_cliqueStarPetal_iff hm1 j _).mpr (Or.inr ⟨r, rfl⟩)))
        (Finset.mem_coe.mpr ((mem_cliqueStarPetal_iff hm1 j v₀).mpr (Or.inl rfl)))
        (fun h : CliqueStarVert.leaf j r = v₀ ↦ by dsimp [v₀] at h; cases h)⟩
  obtain ⟨w₁⟩ := hto u; obtain ⟨w₂⟩ := hto v; exact ⟨w₁.append w₂.reverse⟩

private def cliqueSwap {m η k : ℕ} (a b : Fin m) : Equiv.Perm (CliqueStarVert m η k) where
  toFun | .clique i => .clique (Equiv.swap a b i) | .leaf j r => .leaf j r
  invFun | .clique i => .clique (Equiv.swap a b i) | .leaf j r => .leaf j r
  left_inv x := by cases x with | clique _ => simp | leaf _ _ => rfl
  right_inv x := by cases x with | clique _ => simp | leaf _ _ => rfl

private def cliqueStarPetalSwap {m η k : ℕ} (a b : Fin η) :
    Equiv.Perm (CliqueStarVert m η k) where
  toFun | .clique i => .clique i | .leaf j r => .leaf (Equiv.swap a b j) r
  invFun | .clique i => .clique i | .leaf j r => .leaf (Equiv.swap a b j) r
  left_inv x := by cases x with | clique _ => rfl | leaf _ _ => simp
  right_inv x := by cases x with | clique _ => rfl | leaf _ _ => simp

private def cliqueStarLeafSwap {m η k : ℕ} (j₀ : Fin η) (a b : Fin (k - 1)) :
    Equiv.Perm (CliqueStarVert m η k) where
  toFun | .clique i => .clique i
        | .leaf j r => if j = j₀ then .leaf j (Equiv.swap a b r) else .leaf j r
  invFun | .clique i => .clique i
         | .leaf j r => if j = j₀ then .leaf j (Equiv.swap a b r) else .leaf j r
  left_inv x := by cases x with | clique _ => rfl | leaf j r => by_cases h : j = j₀ <;> simp [h]
  right_inv x := by cases x with | clique _ => rfl | leaf j r => by_cases h : j = j₀ <;> simp [h]

private lemma cliqueStar_swap_block_mem {m η k : ℕ} (σ : Equiv.Perm (CliqueStarVert m η k))
    (hσ : ∀ i : Fin m, ∃ i' : Fin m, σ (.clique i) = .clique i')
    {s : Finset (CliqueStarVert m η k)} (hs : s ∈ (cliqueBlock m η k).powersetCard k) :
    ∃ s' ∈ (cliqueBlock m η k).powersetCard k, (s' : Set _) = σ '' (s : Set _) := by
  rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
  refine ⟨s.map σ.toEmbedding, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by simpa using hcard⟩,
    by ext; simp⟩
  rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
  obtain ⟨i, rfl⟩ := (mem_cliqueBlock_iff _ _ _ _).mp (hsub hu)
  obtain ⟨i', hi'⟩ := hσ i
  change σ (.clique i) ∈ cliqueBlock m η k
  rw [hi']; exact (mem_cliqueBlock_iff _ _ _ _).mpr ⟨i', rfl⟩

private lemma cliqueSwap_mem_edgeSet {m η k : ℕ} (hm : 1 ≤ m) {a b : Fin m}
    (ha0 : a ≠ ⟨0, hm⟩) (hb0 : b ≠ ⟨0, hm⟩) (e : Set (CliqueStarVert m η k)) :
    (cliqueSwap a b) '' e ∈ E(cliqueStar m η k) ↔ e ∈ E(cliqueStar m η k) := by
  have hinv : ∀ x : CliqueStarVert m η k, cliqueSwap a b (cliqueSwap a b x) = x := fun x ↦ by
    cases x with | clique _ => dsimp [cliqueSwap]; simp | leaf _ _ => rfl
  refine perm_mem_edgeSet_of_involutive (cliqueSwap a b) hinv ?_ e
  intro f hf; rw [cliqueStar_def] at hf ⊢
  rcases hf with ⟨s, hs, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl (cliqueStar_swap_block_mem (cliqueSwap a b) (fun i ↦ ⟨Equiv.swap a b i, rfl⟩) hs)
  · refine Or.inr ⟨j, (image_eq_of_involution _ hinv ?_ ?_).symm⟩ <;>
      · intro x hx
        rw [Finset.mem_coe, mem_cliqueStarPetal_iff hm] at hx ⊢
        rcases hx with rfl | ⟨r, rfl⟩
        · exact Or.inl (congrArg _ (Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm))
        · exact Or.inr ⟨r, rfl⟩

private lemma cliqueStarPetalSwap_mem_edgeSet {m η k : ℕ} (hm : 1 ≤ m) (a b : Fin η)
    (e : Set (CliqueStarVert m η k)) :
    (cliqueStarPetalSwap a b) '' e ∈ E(cliqueStar m η k) ↔ e ∈ E(cliqueStar m η k) := by
  have hinv : ∀ x : CliqueStarVert m η k,
      cliqueStarPetalSwap a b (cliqueStarPetalSwap a b x) = x := fun x ↦ by
    cases x with | clique _ => rfl | leaf _ _ => dsimp [cliqueStarPetalSwap]; simp
  refine perm_mem_edgeSet_of_involutive (cliqueStarPetalSwap a b) hinv ?_ e
  intro f hf; rw [cliqueStar_def] at hf ⊢
  rcases hf with ⟨s, hs, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl (cliqueStar_swap_block_mem (cliqueStarPetalSwap a b) (fun i ↦ ⟨i, rfl⟩) hs)
  · refine Or.inr ⟨Equiv.swap a b j, (image_eq_of_involution _ hinv
      (fun x hx ↦ by
        rcases (mem_cliqueStarPetal_iff hm j x).mp (Finset.mem_coe.mp hx) with rfl | ⟨r, rfl⟩ <;>
          simp [cliqueStarPetalSwap, mem_cliqueStarPetal_iff hm])
      (fun y hy ↦ by
        rcases (mem_cliqueStarPetal_iff hm (Equiv.swap a b j) y).mp
          (Finset.mem_coe.mp hy) with rfl | ⟨r, rfl⟩ <;>
          simp [cliqueStarPetalSwap, mem_cliqueStarPetal_iff hm])).symm⟩

private lemma cliqueStarLeafSwap_mem_edgeSet {m η k : ℕ} (hm : 1 ≤ m) (j₀ : Fin η)
    (a b : Fin (k - 1)) (e : Set (CliqueStarVert m η k)) :
    (cliqueStarLeafSwap j₀ a b) '' e ∈ E(cliqueStar m η k) ↔ e ∈ E(cliqueStar m η k) := by
  have hinv : ∀ x : CliqueStarVert m η k,
      cliqueStarLeafSwap j₀ a b (cliqueStarLeafSwap j₀ a b x) = x := fun x ↦ by
    cases x with
    | clique _ => rfl
    | leaf j r => dsimp [cliqueStarLeafSwap]; by_cases h : j = j₀ <;> simp [h]
  refine perm_mem_edgeSet_of_involutive (cliqueStarLeafSwap j₀ a b) hinv ?_ e
  intro f hf; rw [cliqueStar_def] at hf ⊢
  rcases hf with ⟨s, hs, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl (cliqueStar_swap_block_mem (cliqueStarLeafSwap j₀ a b) (fun i ↦ ⟨i, rfl⟩) hs)
  · refine Or.inr ⟨j, (image_eq_of_involution _ hinv ?_ ?_).symm⟩ <;>
      · intro x hx
        rcases (mem_cliqueStarPetal_iff hm j x).mp (Finset.mem_coe.mp hx) with rfl | ⟨r, rfl⟩
        · simp [cliqueStarLeafSwap, mem_cliqueStarPetal_iff hm]
        · dsimp [cliqueStarLeafSwap]; split_ifs <;> simp [mem_cliqueStarPetal_iff hm]

/-- All non-hub clique vertices `.clique i` (`1 ≤ i.val`) of `cliqueStar m η k` have equal
hypergraph and shadow principal eigenvector entries. -/
theorem cliqueStar_clique_vecs_eq {m η k : ℕ} [NeZero m]
    (hk : 3 ≤ k) (hm : k ≤ m) {i₁ i₂ : Fin m} (h1 : 1 ≤ i₁.val) (h2 : 1 ≤ i₂.val) :
    (cliqueStar m η k).principalEigenvec k (.clique i₁) =
      (cliqueStar m η k).principalEigenvec k (.clique i₂) ∧
    (cliqueStar m η k).shadowPrincipalVec (.clique i₁) =
      (cliqueStar m η k).shadowPrincipalVec (.clique i₂) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  let _ := cliqueStarVert_nontrivial (η := η) (k := k) (by omega : 2 ≤ m)
  have hU := cliqueStar_isUniform m η k hm1 (by omega)
  have hConn := cliqueStar_isConnected (η := η) (by omega : 2 ≤ k) hm
  have h1' : i₁ ≠ ⟨0, hm1⟩ := fun h ↦ by subst h; simp at h1
  have h2' : i₂ ≠ ⟨0, hm1⟩ := fun h ↦ by subst h; simp at h2
  have hperm := cliqueSwap_mem_edgeSet (η := η) (k := k) hm1 h1' h2'
  have hy := (cliqueStar m η k).principalEigenvec_comp_perm (k := k) (by omega)
    (cliqueStar_vertexSet m η k) hU hConn (cliqueSwap i₁ i₂) hperm (.clique i₁)
  have hx := (cliqueStar m η k).shadowPrincipalVec_comp_perm (cliqueStar_vertexSet m η k)
    hConn (cliqueSwap i₁ i₂) (cooccurrenceMatrix_comp_perm _ hperm) (.clique i₁)
  have hy' : (cliqueStar m η k).principalEigenvec k (.clique i₂) =
      (cliqueStar m η k).principalEigenvec k (.clique i₁) := by simpa [cliqueSwap] using hy
  have hx' : (cliqueStar m η k).shadowPrincipalVec (.clique i₂) =
      (cliqueStar m η k).shadowPrincipalVec (.clique i₁) := by simpa [cliqueSwap] using hx
  exact ⟨hy'.symm, hx'.symm⟩

/-- All leaf vertices `.leaf j r` of `cliqueStar m η k` have equal hypergraph and shadow
principal eigenvector entries. -/
theorem cliqueStar_leaf_vecs_eq {m η k : ℕ} [NeZero m]
    (hη : 1 ≤ η) (hk : 3 ≤ k) (hm : k ≤ m) (j : Fin η) (r : Fin (k - 1)) :
    (cliqueStar m η k).principalEigenvec k (.leaf j r) =
      (cliqueStar m η k).principalEigenvec k (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) ∧
    (cliqueStar m η k).shadowPrincipalVec (.leaf j r) =
      (cliqueStar m η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  let _ := cliqueStarVert_nontrivial (η := η) (k := k) (by omega : 2 ≤ m)
  have hU := cliqueStar_isUniform m η k hm1 (by omega)
  have hConn := cliqueStar_isConnected (η := η) (by omega : 2 ≤ k) hm
  let j₀ : Fin η := ⟨0, hη⟩; let r₀ : Fin (k - 1) := ⟨0, by omega⟩
  have hp1 := cliqueStarLeafSwap_mem_edgeSet (m := m) hm1 j r₀ r
  have hy1 := (cliqueStar m η k).principalEigenvec_comp_perm (k := k) (by omega)
    (cliqueStar_vertexSet m η k) hU hConn (cliqueStarLeafSwap j r₀ r) hp1 (.leaf j r₀)
  have hx1 := (cliqueStar m η k).shadowPrincipalVec_comp_perm (cliqueStar_vertexSet m η k)
    hConn (cliqueStarLeafSwap j r₀ r) (cooccurrenceMatrix_comp_perm _ hp1) (.leaf j r₀)
  have hp2 := cliqueStarPetalSwap_mem_edgeSet (m := m) (k := k) hm1 j₀ j
  have hy2 := (cliqueStar m η k).principalEigenvec_comp_perm (k := k) (by omega)
    (cliqueStar_vertexSet m η k) hU hConn (cliqueStarPetalSwap j₀ j) hp2 (.leaf j₀ r₀)
  have hx2 := (cliqueStar m η k).shadowPrincipalVec_comp_perm (cliqueStar_vertexSet m η k)
    hConn (cliqueStarPetalSwap j₀ j) (cooccurrenceMatrix_comp_perm _ hp2) (.leaf j₀ r₀)
  have hy1' : (cliqueStar m η k).principalEigenvec k (.leaf j r) =
      (cliqueStar m η k).principalEigenvec k (.leaf j r₀) := by
    simpa [cliqueStarLeafSwap] using hy1
  have hx1' : (cliqueStar m η k).shadowPrincipalVec (.leaf j r) =
      (cliqueStar m η k).shadowPrincipalVec (.leaf j r₀) := by
    simpa [cliqueStarLeafSwap] using hx1
  have hy2' : (cliqueStar m η k).principalEigenvec k (.leaf j r₀) =
      (cliqueStar m η k).principalEigenvec k (.leaf j₀ r₀) := by
    simpa [cliqueStarPetalSwap] using hy2
  have hx2' : (cliqueStar m η k).shadowPrincipalVec (.leaf j r₀) =
      (cliqueStar m η k).shadowPrincipalVec (.leaf j₀ r₀) := by
    simpa [cliqueStarPetalSwap] using hx2
  exact ⟨hy1'.trans hy2', hx1'.trans hx2'⟩

/-- Hypergraph principal eigenequations and spectral radius lower bound for `cliqueStar m η k`. -/
theorem cliqueStar_hypergraph_eigeneqs {m η k : ℕ} [NeZero m]
    (hη : 1 ≤ η) (hk : 3 ≤ k) (hm : 2 * k ≤ m) :
    let hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
    let _ := cliqueStarVert_nontrivial (η := η) (k := k) (by omega : 2 ≤ m)
    let H := cliqueStar m η k
    let v₀ : CliqueStarVert m η k := .clique ⟨0, hm1⟩
    let u₀ : CliqueStarVert m η k := .clique ⟨1, by omega⟩
    let ℓ₀ : CliqueStarVert m η k := .leaf ⟨0, hη⟩ ⟨0, by omega⟩
    let c₁ : ℝ := (((m - 1).choose (k - 1) : ℕ) : ℝ)
    c₁ ≤ H.spectralRadius k ∧
      H.spectralRadius k * H.principalEigenvec k ℓ₀ = H.principalEigenvec k v₀ ∧
      H.spectralRadius k * H.principalEigenvec k v₀ ^ (k - 1) =
        c₁ * H.principalEigenvec k u₀ ^ (k - 1) +
          (η : ℝ) * H.principalEigenvec k ℓ₀ ^ (k - 1) := by
  intro hm1 _ H v₀ u₀ ℓ₀ c₁
  have hU := cliqueStar_isUniform m η k hm1 (by omega)
  have hConn := cliqueStar_isConnected (η := η) (by omega : 2 ≤ k) (by omega : k ≤ m)
  let j₀ : Fin η := ⟨0, hη⟩; let r₀ : Fin (k - 1) := ⟨0, by omega⟩
  set y : CliqueStarVert m η k → ℝ := H.principalEigenvec k
  set ρ : ℝ := H.spectralRadius k
  have hy_pos : ∀ v, 0 < y v :=
    H.principalEigenvec_pos (by omega) (cliqueStar_vertexSet m η k) hU hConn
  have hdec : (fun a b : CliqueStarVert m η k ↦ Classical.propDecidable (a = b)) =
      instDecidableEqCliqueStarVert := Subsingleton.elim _ _
  have hc₁_le_ρ : c₁ ≤ ρ := by
    let φ : CliqueStarVert m η k → ℝ := fun
      | .clique _ => (m : ℝ) ^ (-(1 : ℝ) / (k : ℝ))
      | .leaf _ _ => 0
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_k : ((m : ℝ) ^ (-(1 : ℝ) / (k : ℝ))) ^ k = 1 / (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      have hmul : (-(1 : ℝ) / (k : ℝ)) * (k : ℝ) = -1 := by field_simp [hk_pos.ne']
      rw [hmul, Real.rpow_neg_one, one_div]
    have hφ_sph : φ ∈ Hypermatrix.unitSphereNonneg k (CliqueStarVert m η k) := by
      refine ⟨fun v ↦ by cases v <;> positivity, ?_⟩
      rw [sum_cliqueStarVert]; simp [φ, hpow_k, hm_pos.ne', show k ≠ 0 by omega]
    have hle :=
      (H.isGreatest_eval_adjTensor_of_isConnected (by omega : 2 ≤ k) hU).2 ⟨φ, hφ_sph, rfl⟩
    have hsub_le : (∑ s ∈ (cliqueBlock m η k).powersetCard k, ∏ v ∈ s, φ v) ≤
        ∑ e ∈ H.edgeFinset, ∏ v ∈ e, φ v :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun s hs ↦ (mem_cliqueStar_edgeFinset_iff m η k s).mpr (Or.inl hs))
        (fun e _ _ ↦ Finset.prod_nonneg fun v _ ↦ by cases v <;> positivity)
    have hsum_s : (∑ s ∈ (cliqueBlock m η k).powersetCard k, ∏ v ∈ s, φ v) =
        ((m.choose k : ℕ) : ℝ) * (1 / (m : ℝ)) := by
      have hterm : ∀ s ∈ (cliqueBlock m η k).powersetCard k, (∏ v ∈ s, φ v) = 1 / (m : ℝ) :=
        fun s hs ↦ by
          rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
          have hcon : ∀ v ∈ s, φ v = (m : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) := fun v hv ↦ by
            obtain ⟨i, rfl⟩ := (mem_cliqueBlock_iff _ _ _ _).mp (hsub hv); rfl
          rw [Finset.prod_congr rfl hcon, Finset.prod_const, hcard, hpow_k]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        card_cliqueBlock, nsmul_eq_mul]
    have hchoose : (k : ℝ) * ((m.choose k : ℕ) : ℝ) * (1 / (m : ℝ)) = c₁ := by
      have hnat := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
      rw [show (m - 1) + 1 = m by omega, show (k - 1) + 1 = k by omega] at hnat
      have hcast : ((m.choose k : ℕ) : ℝ) * (k : ℝ) = (m : ℝ) * c₁ := by
        dsimp [c₁]; exact_mod_cast (hnat.symm : m.choose k * k = m * (m - 1).choose (k - 1))
      rw [mul_comm (k : ℝ), hcast]; field_simp [hm_pos.ne']
    have hle' : (k : ℝ) * (∑ e ∈ H.edgeFinset, ∏ v ∈ e, φ v) ≤ ρ := by
      dsimp only [H, ρ]; exact hle
    calc c₁ = (k : ℝ) * ((m.choose k : ℕ) : ℝ) * (1 / (m : ℝ)) := hchoose.symm
      _ = (k : ℝ) * (∑ s ∈ (cliqueBlock m η k).powersetCard k, ∏ v ∈ s, φ v) := by
          rw [hsum_s]; ring
      _ ≤ (k : ℝ) * (∑ e ∈ H.edgeFinset, ∏ v ∈ e, φ v) :=
          mul_le_mul_of_nonneg_left hsub_le hk_pos.le
      _ ≤ ρ := hle'
  have hleaf_eig : ρ * y ℓ₀ = y v₀ := by
    have heig := H.spectralRadius_mul_principalEigenvec_pow (k := k) (by omega : 2 ≤ k) hU ℓ₀
    rw [hdec] at heig
    have hinc : H.incEdgeFinset ℓ₀ = {cliqueStarPetal m η k j₀} := by
      ext e; dsimp only [H]
      rw [Hypergraph.mem_incEdgeFinset, ← Hypergraph.mem_edgeFinset,
        mem_cliqueStar_edgeFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hs | ⟨j, rfl⟩, hmem⟩
        · obtain ⟨_, hi⟩ :=
            (mem_cliqueBlock_iff _ _ _ _).mp ((Finset.mem_powersetCard.mp hs).1 hmem)
          have hi' : (CliqueStarVert.leaf j₀ r₀ : CliqueStarVert m η k) = .clique _ := hi
          cases hi'
        · rcases (mem_cliqueStarPetal_iff hm1 j ℓ₀).mp hmem with h0 | ⟨r', h1⟩
          · have h0' :
                (CliqueStarVert.leaf j₀ r₀ : CliqueStarVert m η k) = .clique ⟨0, hm1⟩ := h0
            cases h0'
          · have h1' : (CliqueStarVert.leaf j₀ r₀ : CliqueStarVert m η k) = .leaf j r' := h1
            cases h1'; rfl
      · rintro rfl
        exact ⟨Or.inr ⟨j₀, rfl⟩, (mem_cliqueStarPetal_iff hm1 j₀ ℓ₀).mpr (Or.inr ⟨r₀, rfl⟩)⟩
    have herase : (cliqueStarPetal m η k j₀).erase ℓ₀ =
        insert v₀ ((Finset.univ.erase r₀).image (CliqueStarVert.leaf j₀)) := by
      ext v; simp only [ℓ₀, v₀, Finset.mem_erase, Finset.mem_insert, Finset.mem_image,
        Finset.mem_univ, mem_cliqueStarPetal_iff hm1]
      rcases v with i | ⟨j, r⟩
      · simp
      · simp only [ne_eq, CliqueStarVert.leaf.injEq, not_and, reduceCtorEq, false_or]
        constructor
        · rintro ⟨hne, r', hj, hr⟩
          subst hj hr
          exact ⟨r, ⟨hne rfl, trivial⟩, rfl, rfl⟩
        · rintro ⟨r', ⟨hne, _⟩, hj, hr⟩
          subst hj hr
          exact ⟨fun _ ↦ hne, r', rfl, rfl⟩
    rw [hinc, Finset.sum_singleton, herase, Finset.prod_insert (by simp),
      Finset.prod_image (fun _ _ _ _ h ↦ by cases h; rfl)] at heig
    have hcon : ∀ r ∈ Finset.univ.erase r₀, H.principalEigenvec k (.leaf j₀ r) = y ℓ₀ :=
      fun r _ ↦ (cliqueStar_leaf_vecs_eq hη hk (by omega) j₀ r).1
    rw [Finset.prod_congr rfl hcon, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin,
      Nat.sub_sub, one_add_one_eq_two] at heig
    have hpow : y ℓ₀ ^ (k - 1) = y ℓ₀ * y ℓ₀ ^ (k - 2) := by
      rw [← pow_succ', show (k - 2) + 1 = k - 1 by omega]
    change ρ * y ℓ₀ ^ (k - 1) = y v₀ * y ℓ₀ ^ (k - 2) at heig
    rw [hpow, ← mul_assoc] at heig
    exact mul_right_cancel₀ (pow_ne_zero (k - 2) (hy_pos ℓ₀).ne') heig
  have hhub_eig : ρ * y v₀ ^ (k - 1) = c₁ * y u₀ ^ (k - 1) + (η : ℝ) * y ℓ₀ ^ (k - 1) := by
    have heig := H.spectralRadius_mul_principalEigenvec_pow (k := k) (by omega : 2 ≤ k) hU v₀
    rw [hdec] at heig
    let E₁ : Finset (Finset (CliqueStarVert m η k)) :=
      ((cliqueBlock m η k).powersetCard k).filter (v₀ ∈ ·)
    let E₂ : Finset (Finset (CliqueStarVert m η k)) := Finset.univ.image (cliqueStarPetal m η k)
    have hinc : H.incEdgeFinset v₀ = E₁ ∪ E₂ := by
      ext e; dsimp only [H]
      rw [Hypergraph.mem_incEdgeFinset, ← Hypergraph.mem_edgeFinset,
        mem_cliqueStar_edgeFinset_iff, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hs | ⟨j, hj⟩, hv0⟩
        · exact Or.inl ⟨hs, hv0⟩
        · exact Or.inr ⟨j, Finset.mem_univ j, hj.symm⟩
      · rintro (⟨hs, hv0⟩ | ⟨j, _, rfl⟩)
        · exact ⟨Or.inl hs, hv0⟩
        · exact ⟨Or.inr ⟨j, rfl⟩, (mem_cliqueStarPetal_iff hm1 j v₀).mpr (Or.inl rfl)⟩
    have hdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      rcases Finset.mem_filter.mp he1 with ⟨hs, _⟩
      rcases Finset.mem_image.mp he2 with ⟨j, _, rfl⟩
      obtain ⟨_, hi⟩ := (mem_cliqueBlock_iff _ _ _ _).mp
        ((Finset.mem_powersetCard.mp hs).1 ((mem_cliqueStarPetal_iff hm1 j (.leaf j r₀)).mpr
          (Or.inr ⟨r₀, rfl⟩)))
      cases hi
    rw [hinc, Finset.sum_union hdisj] at heig
    have hsum1 : (∑ e ∈ E₁, ∏ v ∈ e.erase v₀, y v) = c₁ * y u₀ ^ (k - 1) := by
      let T : Finset (Finset (Fin m)) := (Finset.univ.erase ⟨0, hm1⟩).powersetCard (k - 1)
      have hvnot_of : ∀ t ∈ T, v₀ ∉ t.image CliqueStarVert.clique := fun t ht ↦ by
        simp only [v₀, Finset.mem_image, CliqueStarVert.clique.injEq, exists_eq_right]
        exact fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht).1 h)).1 rfl
      have hbij : (∑ e ∈ E₁, ∏ v ∈ e.erase v₀, y v) =
          ∑ t ∈ T, ∏ v ∈ (insert v₀ (t.image .clique)).erase v₀, y v := by
        refine (Finset.sum_bij (fun t _ ↦ insert v₀ (t.image .clique))
          (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)).symm
        · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun v hv ↦ ?_, ?_⟩,
            Finset.mem_insert_self v₀ _⟩
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact (mem_cliqueBlock_iff _ _ _ _).mpr ⟨⟨0, hm1⟩, rfl⟩
            · rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
              exact (mem_cliqueBlock_iff _ _ _ _).mpr ⟨i, rfl⟩
          · rw [Finset.card_insert_of_notMem (hvnot_of t ht),
              Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
              (Finset.mem_powersetCard.mp ht).2]; omega
        · have himg := congrArg (·.erase v₀) heq
          rw [Finset.erase_insert (hvnot_of t₁ ht₁), Finset.erase_insert (hvnot_of t₂ ht₂)] at himg
          exact Finset.image_injective (fun _ _ h ↦ by cases h; rfl) himg
        · rcases Finset.mem_filter.mp he with ⟨hs, hv0⟩
          rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
          let t : Finset (Fin m) := (e.erase v₀).preimage .clique (fun _ _ _ _ h ↦ by cases h; rfl)
          have himg_eq : t.image CliqueStarVert.clique = e.erase v₀ := by
            ext v; constructor
            · intro hv; rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
              exact Finset.mem_preimage.mp hi
            · intro hv; obtain ⟨i, rfl⟩ := (mem_cliqueBlock_iff _ _ _ _).mp
                (hsub (Finset.erase_subset v₀ e hv))
              exact Finset.mem_image_of_mem _ (Finset.mem_preimage.mpr hv)
          refine ⟨t, Finset.mem_powersetCard.mpr ⟨fun i hi ↦ ?_, ?_⟩, ?_⟩
          · exact Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_preimage.mp hi)).1 (by rw [h]),
                Finset.mem_univ _⟩
          · rw [← Finset.card_image_of_injective t (fun _ _ h ↦ CliqueStarVert.clique.inj h),
              himg_eq, Finset.card_erase_of_mem hv0, hcard]
          · rw [himg_eq, Finset.insert_erase hv0]
      rw [hbij]
      have hterm : ∀ t ∈ T, (∏ v ∈ (insert v₀ (t.image .clique)).erase v₀, y v) =
          y u₀ ^ (k - 1) := fun t ht ↦ by
        rw [Finset.erase_insert (hvnot_of t ht),
          Finset.prod_image (fun _ _ _ _ h ↦ by cases h; rfl)]
        have hcon : ∀ i ∈ t, y (.clique i) = y u₀ := fun i hi ↦
          (cliqueStar_clique_vecs_eq hk (by omega)
            (Nat.pos_of_ne_zero (Fin.val_ne_of_ne
              (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp ht).1 hi)).1)) (by simp)).1
        rw [Finset.prod_congr rfl hcon, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hsum2 : (∑ e ∈ E₂, ∏ v ∈ e.erase v₀, y v) = (η : ℝ) * y ℓ₀ ^ (k - 1) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ cliqueStarPetal_injective hm1 (by omega) h)]
      have hterm : ∀ j : Fin η, (∏ v ∈ (cliqueStarPetal m η k j).erase v₀, y v) =
          y ℓ₀ ^ (k - 1) := fun j ↦ by
        rw [cliqueStarPetal_eq_insert hm1 j, Finset.erase_insert (by simp),
          Finset.prod_image (fun _ _ _ _ h ↦ by cases h; rfl)]
        have hcon : ∀ r ∈ (Finset.univ : Finset (Fin (k - 1))), y (.leaf j r) = y ℓ₀ :=
          fun r _ ↦ (cliqueStar_leaf_vecs_eq hη hk (by omega) j r).1
        rw [Finset.prod_congr rfl hcon, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heig' : ρ * y v₀ ^ (k - 1) =
        (∑ e ∈ E₁, ∏ v ∈ e.erase v₀, y v) + ∑ e ∈ E₂, ∏ v ∈ e.erase v₀, y v := heig
    rw [hsum1, hsum2] at heig'; exact heig'
  exact ⟨hc₁_le_ρ, hleaf_eig, hhub_eig⟩

/-- Hypergraph hub bound on `cliqueStar m η k`: when `η / ((m - 1).choose (k - 1))^k ≤ 1 / 2`,
the hub entry satisfies `y (.clique 0) ^ k ≤ 2 ^ k / (m - 1)`. -/
theorem cliqueStar_hub_principalEigenvec_pow_le {m η k : ℕ} [NeZero m]
    (hη : 1 ≤ η) (hk : 3 ≤ k) (hm : 2 * k ≤ m)
    (hsmall : (η : ℝ) / (((m - 1).choose (k - 1) : ℕ) : ℝ) ^ k ≤ 1 / 2) :
    (cliqueStar m η k).principalEigenvec k
        (.clique ⟨0, Nat.pos_of_ne_zero (NeZero.ne m)⟩) ^ k ≤
      (2 : ℝ) ^ k / ((m : ℝ) - 1) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne m)
  let _ := cliqueStarVert_nontrivial (η := η) (k := k) (by omega : 2 ≤ m)
  let H := cliqueStar m η k
  have hU := cliqueStar_isUniform m η k hm1 (by omega)
  have hConn := cliqueStar_isConnected (η := η) (by omega : 2 ≤ k) (by omega : k ≤ m)
  let v₀ : CliqueStarVert m η k := .clique ⟨0, hm1⟩
  let u₀ : CliqueStarVert m η k := .clique ⟨1, by omega⟩
  let ℓ₀ : CliqueStarVert m η k := .leaf ⟨0, hη⟩ ⟨0, by omega⟩
  set y : CliqueStarVert m η k → ℝ := H.principalEigenvec k
  set ρ : ℝ := H.spectralRadius k
  have hy_pos : ∀ v, 0 < y v :=
    H.principalEigenvec_pos (by omega) (cliqueStar_vertexSet m η k) hU hConn
  let c₁ : ℝ := (((m - 1).choose (k - 1) : ℕ) : ℝ)
  have hc₁_pos : 0 < c₁ := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  obtain ⟨hc₁_le_ρ, hleaf_eig, hhub_eig⟩ := cliqueStar_hypergraph_eigeneqs (m := m) hη hk hm
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hc₁_pos hc₁_le_ρ
  have hy_u_le : (1 / 2 : ℝ) * y v₀ ≤ y u₀ := by
    have hyℓ : y ℓ₀ = y v₀ / ρ := (eq_div_iff hρ_pos.ne').mpr (by linarith [hleaf_eig])
    have hk_sub : (k - 1) + 1 = k := by omega
    have hdiv :
        y v₀ ^ (k - 1) = (c₁ / ρ) * y u₀ ^ (k - 1) + ((η : ℝ) / ρ ^ k) * y v₀ ^ (k - 1) := by
      calc y v₀ ^ (k - 1) = (ρ * y v₀ ^ (k - 1)) / ρ := (mul_div_cancel_left₀ _ hρ_pos.ne').symm
        _ = (c₁ * y u₀ ^ (k - 1) + (η : ℝ) * y ℓ₀ ^ (k - 1)) / ρ := by rw [hhub_eig]
        _ = (c₁ * y u₀ ^ (k - 1) + (η : ℝ) * (y v₀ / ρ) ^ (k - 1)) / ρ := by rw [hyℓ]
        _ = (c₁ / ρ) * y u₀ ^ (k - 1) + ((η : ℝ) / (ρ ^ (k - 1) * ρ)) * y v₀ ^ (k - 1) := by
            rw [div_pow]; ring
        _ = (c₁ / ρ) * y u₀ ^ (k - 1) + ((η : ℝ) / ρ ^ k) * y v₀ ^ (k - 1) := by
            rw [← pow_succ, hk_sub]
    have h1 : c₁ / ρ ≤ 1 := (div_le_one hρ_pos).mpr hc₁_le_ρ
    have h2 : (η : ℝ) / ρ ^ k ≤ 1 / 2 :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg η) (pow_pos hc₁_pos k)
        (pow_le_pow_left₀ hc₁_pos.le hc₁_le_ρ k)).trans hsmall
    have hle1 : (c₁ / ρ) * y u₀ ^ (k - 1) ≤ y u₀ ^ (k - 1) :=
      mul_le_of_le_one_left (pow_nonneg (hy_pos u₀).le _) h1
    have hle2 : ((η : ℝ) / ρ ^ k) * y v₀ ^ (k - 1) ≤ (1 / 2) * y v₀ ^ (k - 1) :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg (hy_pos v₀).le _)
    have hhalf_pow : ((1 / 2 : ℝ) * y v₀) ^ (k - 1) ≤ y u₀ ^ (k - 1) := by
      rw [mul_pow]
      have hp : (1 / 2 : ℝ) ^ (k - 1) ≤ 1 / 2 :=
        pow_le_of_le_one (by norm_num) (by norm_num) (by omega : k - 1 ≠ 0)
      exact (mul_le_mul_of_nonneg_right hp (pow_nonneg (hy_pos v₀).le _)).trans (by linarith)
    exact le_of_pow_le_pow_left₀ (by omega : k - 1 ≠ 0) (hy_pos u₀).le hhalf_pow
  have hsum := (H.principalEigenvec_mem_unitSphereNonneg (by omega : 2 ≤ k)).2
  have hclique_sum : ((m : ℝ) - 1) * y u₀ ^ k ≤ 1 := by
    have hsub : (∑ i ∈ Finset.univ.erase ⟨0, hm1⟩, y (.clique i) ^ k) ≤
        ∑ v : CliqueStarVert m η k, y v ^ k := by
      rw [sum_cliqueStarVert]
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun _ _ _ ↦ pow_nonneg (hy_pos _).le k))
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hy_pos _).le k)
    have hcon : ∀ i ∈ Finset.univ.erase ⟨0, hm1⟩, y (.clique i) ^ k = y u₀ ^ k := fun i hi ↦
      congrArg (· ^ k) (cliqueStar_clique_vecs_eq hk (by omega)
        (Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1)) (by simp)).1
    rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm1, Nat.cast_one] at hsub
    linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 6 ≤ m)
    linarith
  have hy_v0_pow := pow_le_pow_left₀ (mul_nonneg (by norm_num) (hy_pos v₀).le) hy_u_le k
  rw [mul_pow, one_div, inv_pow] at hy_v0_pow
  have hprod : (y v₀ ^ k * ((m : ℝ) - 1)) / (2 : ℝ) ^ k ≤ 1 := by
    calc (y v₀ ^ k * ((m : ℝ) - 1)) / (2 : ℝ) ^ k
        = ((m : ℝ) - 1) * ((2 ^ k)⁻¹ * y v₀ ^ k) := by ring
      _ ≤ ((m : ℝ) - 1) * y u₀ ^ k := mul_le_mul_of_nonneg_left hy_v0_pow hm1_pos.le
      _ ≤ 1 := hclique_sum
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  exact (le_div_iff₀ hm1_pos).mpr ((div_le_one h2pos).mp hprod)

end CliqueStarDefs

end Papers.arxiv_2201_12034
