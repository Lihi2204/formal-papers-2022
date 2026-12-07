module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Wiedmer, "Right-angled Artin groups
   as finite-index subgroups of their outer automorphism groups", arXiv:2209.02033v2,
   https://arxiv.org/abs/2209.02033, DOI: https://doi.org/10.1112/blms.12975. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.SupportGraph
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# The Rigid Graph Construction $\Gamma'(\Lambda)$, Support Graphs, and Transvection Freedom

For any simple graph `Λ : SimpleGraph (Fin n)` with `3 ≤ n`, this module formalizes Wiedmer's
rigid graph construction `gammaPrimeGraph Λ : SimpleGraph (GammaPrimeVertex n)` from
`arXiv:2209.02033v2` (Section 3, Theorem 3.4 and Lemmas 3.5--3.6) and proves its combinatorial
properties:

- `GammaPrimeVertex`, `instFintypeGammaPrimeVertex`, `card_gammaPrimeVertex`: the `2 * n + 9`
  vertices `a₁, a₂, a₃, b₁, b₂, b₃, v₁, ..., vₙ, c₁, ..., cₙ, d₁, d₂, d₃`.
- `gammaPrimeGraph`: the simple graph `Γ'(Λ)` with `@[simp]` adjacency lemmas on all 25
  constructor pairs.
- `connected_deletedStar_gammaPrimeGraph_nonV`, `compAPrime`, `compRPrime`,
  `deletedStarComponentSet_compAPrime`, `compAPrime_ne_compRPrime`,
  `eq_compAPrime_or_eq_compRPrime`, `supportGraph_gammaPrimeGraph_v_adj_iff`,
  `isAcyclic_supportGraph_gammaPrimeGraph`: deleted-star components and acyclicity of every
  support graph.
- `dayWadeGraphGammaPrimeEquiv`: explicit graph isomorphism
  `dayWadeGraph (gammaPrimeGraph Λ) ≃g Λ`.
- `no_transvections_gammaPrimeGraph`: absence of transvections (`lk(u) ⊆ st(w) → u = w`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_02033

open SimpleGraph SimpleGraph.RightAngledArtinGroup

section VertexAndGraph

/-- Vertex set of Wiedmer's rigid graph `Γ'(Λ)` associated to a graph `Λ` on `Fin n`.
Indices are `0`-based: `a 0, a 1, a 2` represent `a₁, a₂, a₃`, `b 0, b 1, b 2` represent
`b₁, b₂, b₃`, `d 0, d 1, d 2` represent `d₁, d₂, d₃`, `v i` represents `v_{i+1}`, and `c i`
represents `c_{i+1}`. -/
inductive GammaPrimeVertex (n : ℕ) : Type
  /-- The auxiliary vertices `a₁, a₂, a₃`. -/
  | a (i : Fin 3)
  /-- The auxiliary vertices `b₁, b₂, b₃`. -/
  | b (i : Fin 3)
  /-- The vertices `v₁, ..., vₙ` of `Λ`. -/
  | v (i : Fin n)
  /-- The cycle-gadget vertices `c₁, ..., cₙ`. -/
  | c (i : Fin n)
  /-- The auxiliary vertices `d₁, d₂, d₃`. -/
  | d (i : Fin 3)
  deriving DecidableEq

/-- `GammaPrimeVertex n` is finite for every `n : ℕ`. -/
instance instFintypeGammaPrimeVertex (n : ℕ) : Fintype (GammaPrimeVertex n) :=
  Fintype.ofEquiv (Fin 3 ⊕ Fin 3 ⊕ Fin n ⊕ Fin n ⊕ Fin 3)
    { toFun := fun
        | Sum.inl i => .a i
        | Sum.inr (Sum.inl i) => .b i
        | Sum.inr (Sum.inr (Sum.inl i)) => .v i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .c i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .d i
      invFun := fun
        | .a i => Sum.inl i
        | .b i => Sum.inr (Sum.inl i)
        | .v i => Sum.inr (Sum.inr (Sum.inl i))
        | .c i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
        | .d i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
      left_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr (Sum.inl _) => rfl
        | Sum.inr (Sum.inr (Sum.inl _)) => rfl
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => rfl
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => rfl
      right_inv := fun
        | .a _ => rfl
        | .b _ => rfl
        | .v _ => rfl
        | .c _ => rfl
        | .d _ => rfl }

/-- `GammaPrimeVertex n` has cardinality `2 * n + 9`. -/
theorem card_gammaPrimeVertex (n : ℕ) : Fintype.card (GammaPrimeVertex n) = 2 * n + 9 := by
  let e : GammaPrimeVertex n ≃ Fin 3 ⊕ Fin 3 ⊕ Fin n ⊕ Fin n ⊕ Fin 3 :=
    { toFun := fun
        | .a i => Sum.inl i
        | .b i => Sum.inr (Sum.inl i)
        | .v i => Sum.inr (Sum.inr (Sum.inl i))
        | .c i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
        | .d i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
      invFun := fun
        | Sum.inl i => .a i
        | Sum.inr (Sum.inl i) => .b i
        | Sum.inr (Sum.inr (Sum.inl i)) => .v i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .c i
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .d i
      left_inv := fun
        | .a _ => rfl
        | .b _ => rfl
        | .v _ => rfl
        | .c _ => rfl
        | .d _ => rfl
      right_inv := fun
        | Sum.inl _ => rfl
        | Sum.inr (Sum.inl _) => rfl
        | Sum.inr (Sum.inr (Sum.inl _)) => rfl
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => rfl
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => rfl }
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Wiedmer's rigid graph `Γ'(Λ)` built from `Λ : SimpleGraph (Fin n)`. -/
def gammaPrimeGraph {n : ℕ} (Λ : SimpleGraph (Fin n)) : SimpleGraph (GammaPrimeVertex n) where
  Adj
    | .a k, .a l => k ≠ l
    | .a k, .b l => k = l
    | .b k, .a l => k = l
    | .b _, .v _ => True
    | .b k, .d l => k = l ∧ k ≠ 1
    | .v _, .b _ => True
    | .v i, .v j => Λ.Adj i j
    | .v i, .c j => i = j ∨ i.1 = (j.1 + 1) % n
    | .v i, .d k => (k = 0 ∧ i.1 = 0) ∨ (k = 1 ∧ i.1 = 1) ∨ (k = 2 ∧ 2 ≤ i.1)
    | .c j, .v i => i = j ∨ i.1 = (j.1 + 1) % n
    | .c _, .d _ => True
    | .d l, .b k => k = l ∧ k ≠ 1
    | .d k, .v i => (k = 0 ∧ i.1 = 0) ∨ (k = 1 ∧ i.1 = 1) ∨ (k = 2 ∧ 2 ≤ i.1)
    | .d _, .c _ => True
    | .d k, .d l => (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1)
    | _, _ => False
  symm := ⟨by
    rintro (k | k | i | j | k) (l | l | i' | j' | l) h <;>
      first
      | exact h.symm
      | exact h
      | (rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)⟩
  loopless := ⟨by
    rintro (k | k | i | j | k) h
    · exact h rfl
    · exact h
    · exact Λ.loopless.irrefl i h
    · exact h
    · fin_cases k <;> simp at h⟩

variable {n : ℕ} {Λ : SimpleGraph (Fin n)}

/-- Adjacency between `a`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_a_a (k l : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.a k) (.a l) ↔ k ≠ l := Iff.rfl

/-- Adjacency between `a`- and `b`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_a_b (k l : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.a k) (.b l) ↔ k = l := Iff.rfl

/-- No `a`-vertex is adjacent to a `v`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_a_v (k : Fin 3) (i : Fin n) :
    ¬ (gammaPrimeGraph Λ).Adj (.a k) (.v i) := id

/-- No `a`-vertex is adjacent to a `c`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_a_c (k : Fin 3) (j : Fin n) :
    ¬ (gammaPrimeGraph Λ).Adj (.a k) (.c j) := id

/-- No `a`-vertex is adjacent to a `d`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_a_d (k l : Fin 3) :
    ¬ (gammaPrimeGraph Λ).Adj (.a k) (.d l) := id

/-- Adjacency between `b`- and `a`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_b_a (k l : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.b k) (.a l) ↔ k = l := Iff.rfl

/-- No two `b`-vertices are adjacent in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_b_b (k l : Fin 3) :
    ¬ (gammaPrimeGraph Λ).Adj (.b k) (.b l) := id

/-- Every `b`-vertex is adjacent to every `v`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_b_v (k : Fin 3) (i : Fin n) :
    (gammaPrimeGraph Λ).Adj (.b k) (.v i) := trivial

/-- No `b`-vertex is adjacent to a `c`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_b_c (k : Fin 3) (j : Fin n) :
    ¬ (gammaPrimeGraph Λ).Adj (.b k) (.c j) := id

/-- Adjacency between `b`- and `d`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_b_d (k l : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.b k) (.d l) ↔ k = l ∧ k ≠ 1 := Iff.rfl

/-- No `v`-vertex is adjacent to an `a`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_v_a (i : Fin n) (k : Fin 3) :
    ¬ (gammaPrimeGraph Λ).Adj (.v i) (.a k) := id

/-- Every `v`-vertex is adjacent to every `b`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_v_b (i : Fin n) (k : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.v i) (.b k) := trivial

/-- Adjacency between `v`-vertices in `gammaPrimeGraph Λ` matches `Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_v_v (i j : Fin n) :
    (gammaPrimeGraph Λ).Adj (.v i) (.v j) ↔ Λ.Adj i j := Iff.rfl

/-- Adjacency between `v`- and `c`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_v_c (i j : Fin n) :
    (gammaPrimeGraph Λ).Adj (.v i) (.c j) ↔ i = j ∨ i.1 = (j.1 + 1) % n := Iff.rfl

/-- Adjacency between `v`- and `d`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_v_d (i : Fin n) (k : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.v i) (.d k) ↔
      (k = 0 ∧ i.1 = 0) ∨ (k = 1 ∧ i.1 = 1) ∨ (k = 2 ∧ 2 ≤ i.1) := Iff.rfl

/-- No `c`-vertex is adjacent to an `a`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_c_a (j : Fin n) (k : Fin 3) :
    ¬ (gammaPrimeGraph Λ).Adj (.c j) (.a k) := id

/-- No `c`-vertex is adjacent to a `b`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_c_b (j : Fin n) (k : Fin 3) :
    ¬ (gammaPrimeGraph Λ).Adj (.c j) (.b k) := id

/-- Adjacency between `c`- and `v`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_c_v (j i : Fin n) :
    (gammaPrimeGraph Λ).Adj (.c j) (.v i) ↔ i = j ∨ i.1 = (j.1 + 1) % n := Iff.rfl

/-- No two `c`-vertices are adjacent in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_c_c (i j : Fin n) :
    ¬ (gammaPrimeGraph Λ).Adj (.c i) (.c j) := id

/-- Every `c`-vertex is adjacent to every `d`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_c_d (j : Fin n) (k : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.c j) (.d k) := trivial

/-- No `d`-vertex is adjacent to an `a`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_d_a (k l : Fin 3) :
    ¬ (gammaPrimeGraph Λ).Adj (.d k) (.a l) := id

/-- Adjacency between `d`- and `b`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_d_b (l k : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.d l) (.b k) ↔ k = l ∧ k ≠ 1 := Iff.rfl

/-- Adjacency between `d`- and `v`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_d_v (k : Fin 3) (i : Fin n) :
    (gammaPrimeGraph Λ).Adj (.d k) (.v i) ↔
      (k = 0 ∧ i.1 = 0) ∨ (k = 1 ∧ i.1 = 1) ∨ (k = 2 ∧ 2 ≤ i.1) := Iff.rfl

/-- Every `d`-vertex is adjacent to every `c`-vertex in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_d_c (k : Fin 3) (j : Fin n) :
    (gammaPrimeGraph Λ).Adj (.d k) (.c j) := trivial

/-- Adjacency between `d`-vertices in `gammaPrimeGraph Λ`. -/
@[simp]
theorem gammaPrimeGraph_adj_d_d (k l : Fin 3) :
    (gammaPrimeGraph Λ).Adj (.d k) (.d l) ↔ (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 1) := Iff.rfl

end VertexAndGraph

section CyclicHelpers

private def altFin3 (k : Fin 3) : Fin 3 := if k = 0 then 1 else 0

private lemma altFin3_ne (k : Fin 3) : altFin3 k ≠ k := by
  fin_cases k <;> decide

private lemma ne_altFin3 (k : Fin 3) : k ≠ altFin3 k :=
  (altFin3_ne k).symm

private def nextFinPrime {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private def prevFinPrime {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private lemma prevFinPrime_nextFinPrime {n : ℕ} (i : Fin n) :
    prevFinPrime (nextFinPrime i) = i := by
  apply Fin.ext
  dsimp [prevFinPrime, nextFinPrime]
  have hi := i.2
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have : i.1 + 1 + n - 1 = i.1 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have : 0 + n - 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private lemma nextFinPrime_prevFinPrime {n : ℕ} (i : Fin n) :
    nextFinPrime (prevFinPrime i) = i := by
  apply Fin.ext
  dsimp [prevFinPrime, nextFinPrime]
  have hi := i.2
  by_cases h : i.1 = 0
  · rw [h]
    have h1 : (0 + n - 1) % n = n - 1 := by
      rw [show 0 + n - 1 = n - 1 by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show n - 1 + 1 = n by omega, Nat.mod_self]
  · have h1 : (i.1 + n - 1) % n = i.1 - 1 := by
      rw [show i.1 + n - 1 = (i.1 - 1) + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

private lemma eq_nextFinPrime_iff {n : ℕ} (i j : Fin n) :
    i = nextFinPrime j ↔ i.1 = (j.1 + 1) % n := Fin.ext_iff

private lemma eq_prevFinPrime_iff {n : ℕ} (i j : Fin n) :
    j = prevFinPrime i ↔ i.1 = (j.1 + 1) % n := by
  constructor
  · rintro rfl
    exact congrArg Fin.val (nextFinPrime_prevFinPrime i).symm
  · intro h
    have hi : i = nextFinPrime j := Fin.ext h
    rw [hi, prevFinPrime_nextFinPrime]

private lemma nextFinPrime_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : nextFinPrime i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [nextFinPrime] at hv
  have hi := i.2
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.1 + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma nextFinPrime_nextFinPrime_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextFinPrime (nextFinPrime i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [nextFinPrime] at hv
  have hi := i.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv
  by_cases hlt : i.1 + 2 < n
  · rw [show i.1 + 1 + 1 = i.1 + 2 by omega, Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.1 + 1 + 1 = (i.1 + 2 - n) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma prevFinPrime_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : prevFinPrime i ≠ i := by
  intro h
  exact nextFinPrime_ne hn (prevFinPrime i) (by rw [nextFinPrime_prevFinPrime, h])

private lemma prevFinPrime_prevFinPrime_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    prevFinPrime (prevFinPrime i) ≠ i := by
  intro h
  have := congrArg (fun x ↦ nextFinPrime (nextFinPrime x)) h
  rw [nextFinPrime_prevFinPrime, nextFinPrime_prevFinPrime] at this
  exact nextFinPrime_nextFinPrime_ne hn i this.symm

private lemma c_nextFinPrime_notMem_closedStar_v {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) :
    GammaPrimeVertex.c (nextFinPrime i) ∉ closedStar (gammaPrimeGraph Λ) (.v i) := by
  simp only [mem_closedStar_iff, reduceCtorEq, gammaPrimeGraph_adj_v_c, false_or, not_or]
  refine ⟨(nextFinPrime_ne hn i).symm, ?_⟩
  rw [← eq_nextFinPrime_iff]
  exact (nextFinPrime_nextFinPrime_ne hn i).symm

private lemma exists_c_adj_v_notMem_closedStar_v_prime {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) {i k : Fin n} (hki : k ≠ i) :
    ∃ j : Fin n, (gammaPrimeGraph Λ).Adj (.v k) (.c j) ∧
      GammaPrimeVertex.c j ∉ closedStar (gammaPrimeGraph Λ) (.v i) := by
  by_cases hkp : k = prevFinPrime i
  · refine ⟨prevFinPrime k, ?_, ?_⟩
    · simp [← eq_prevFinPrime_iff]
    · simp only [mem_closedStar_iff, reduceCtorEq, gammaPrimeGraph_adj_v_c, false_or, not_or]
      refine ⟨?_, ?_⟩
      · rw [hkp]; exact (prevFinPrime_prevFinPrime_ne hn i).symm
      · rw [← eq_prevFinPrime_iff, hkp]
        intro h
        have := congrArg nextFinPrime h
        rw [nextFinPrime_prevFinPrime, nextFinPrime_prevFinPrime] at this
        exact prevFinPrime_ne hn i this
  · refine ⟨k, by simp, ?_⟩
    simp only [mem_closedStar_iff, reduceCtorEq, gammaPrimeGraph_adj_v_c, false_or, not_or]
    exact ⟨hki.symm, by rwa [← eq_prevFinPrime_iff]⟩

private lemma exists_v_adj_c_notMem_closedStar_c_prime {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) {j l : Fin n} (hlj : l ≠ j) :
    ∃ i : Fin n, (gammaPrimeGraph Λ).Adj (.c l) (.v i) ∧
      GammaPrimeVertex.v i ∉ closedStar (gammaPrimeGraph Λ) (.c j) := by
  by_cases hln : l = nextFinPrime j
  · refine ⟨nextFinPrime l, ?_, ?_⟩
    · simp [← eq_nextFinPrime_iff]
    · simp only [mem_closedStar_iff, reduceCtorEq, gammaPrimeGraph_adj_c_v, false_or, not_or]
      refine ⟨?_, ?_⟩
      · rw [hln]; exact nextFinPrime_nextFinPrime_ne hn j
      · rw [← eq_nextFinPrime_iff, hln]
        intro h
        have := congrArg prevFinPrime h
        rw [prevFinPrime_nextFinPrime, prevFinPrime_nextFinPrime] at this
        exact nextFinPrime_ne hn j this
  · refine ⟨l, by simp, ?_⟩
    simp only [mem_closedStar_iff, reduceCtorEq, gammaPrimeGraph_adj_c_v, false_or, not_or]
    exact ⟨hlj, by rwa [← eq_nextFinPrime_iff]⟩

private def dSurv {n : ℕ} (i : Fin n) : Fin 3 := if i.1 = 0 then 1 else 0

private lemma dSurv_notMem_closedStar_v {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    GammaPrimeVertex.d (dSurv i) ∉ closedStar (gammaPrimeGraph Λ) (.v i) := by
  simp only [mem_closedStar_iff, reduceCtorEq, gammaPrimeGraph_adj_v_d, false_or, dSurv]
  split_ifs with h <;> simp [h]

private lemma a_notMem_closedStar_v_prime {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n)
    (k : Fin 3) : GammaPrimeVertex.a k ∉ closedStar (gammaPrimeGraph Λ) (.v i) := by
  simp

private lemma isAcyclic_of_all_eq_or_eq_prime {V : Type*} (G : SimpleGraph V) (a b : V)
    (hab : ∀ x : V, x = a ∨ x = b) : G.IsAcyclic := by
  intro u p hp
  let l := p.support.tail
  have hnodup : l.Nodup := hp.support_nodup
  have hlen : 3 ≤ l.length := by
    have h1 := hp.three_le_length
    have h2 : p.support.length = p.length + 1 := p.length_support
    simp [l, h2]; omega
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have h01 : l[0]'(by omega) ≠ l[1]'(by omega) := fun h ↦ by
    have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) h
    simp at this
  have h02 : l[0]'(by omega) ≠ l[2]'(by omega) := fun h ↦ by
    have := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) h
    simp at this
  have h12 : l[1]'(by omega) ≠ l[2]'(by omega) := fun h ↦ by
    have := hinj (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, by omega⟩) h
    simp at this
  rcases hab (l[0]'(by omega)) with h0 | h0 <;>
    rcases hab (l[1]'(by omega)) with h1 | h1 <;>
    rcases hab (l[2]'(by omega)) with h2 | h2 <;>
    simp_all

end CyclicHelpers

section DeletedStarsAndSupportGraphs

private lemma connected_of_reachable_base_prime {V : Type*} {G : SimpleGraph V} (p : V)
    (h : ∀ x : V, G.Reachable x p) : G.Connected :=
  have : Nonempty V := ⟨p⟩
  ⟨fun x y ↦ (h x).trans (h y).symm⟩

private lemma reachable_deletedStar_step_prime {V : Type*} {Γ : SimpleGraph V} {w u₁ u₂ : V}
    (hu₁ : u₁ ∉ closedStar Γ w) (hu₂ : u₂ ∉ closedStar Γ w) (hadj : Γ.Adj u₁ u₂) :
    (deletedStar Γ w).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ :=
  SimpleGraph.Adj.reachable hadj

/-- For every non-`v` vertex `w` of `gammaPrimeGraph Λ` (`3 ≤ n`), the deleted star `Γ' - st(w)`
is connected. -/
theorem connected_deletedStar_gammaPrimeGraph_nonV {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    {w : GammaPrimeVertex n} (hw : ∀ i : Fin n, w ≠ .v i) :
    (deletedStar (gammaPrimeGraph Λ) w).Connected := by
  cases w with
  | a k =>
    have hv0_out : GammaPrimeVertex.v ⟨0, by omega⟩ ∉ closedStar (gammaPrimeGraph Λ) (.a k) := by
      simp
    have hb_out : GammaPrimeVertex.b (altFin3 k) ∉ closedStar (gammaPrimeGraph Λ) (.a k) := by
      simp [ne_altFin3]
    have hc0_out : GammaPrimeVertex.c ⟨0, by omega⟩ ∉ closedStar (gammaPrimeGraph Λ) (.a k) := by
      simp
    refine connected_of_reachable_base_prime ⟨.v ⟨0, by omega⟩, hv0_out⟩ fun ⟨x, hx⟩ ↦ ?_
    cases x with
    | a l =>
      exfalso; apply hx
      simp only [mem_closedStar_iff, GammaPrimeVertex.a.injEq, gammaPrimeGraph_adj_a_a]
      exact (em' (l = k)).symm.imp id Ne.symm
    | b l =>
      exact reachable_deletedStar_step_prime hx hv0_out (by simp)
    | v i =>
      exact (reachable_deletedStar_step_prime hx hb_out (by simp)).trans
        (reachable_deletedStar_step_prime hb_out hv0_out (by simp))
    | c j =>
      have hvj_out : GammaPrimeVertex.v j ∉ closedStar (gammaPrimeGraph Λ) (.a k) := by simp
      exact (reachable_deletedStar_step_prime hx hvj_out (by simp)).trans
        ((reachable_deletedStar_step_prime hvj_out hb_out (by simp)).trans
          (reachable_deletedStar_step_prime hb_out hv0_out (by simp)))
    | d l =>
      exact (reachable_deletedStar_step_prime hx hc0_out (by simp)).trans
        (reachable_deletedStar_step_prime hc0_out hv0_out (by simp))
  | b k =>
    fin_cases k
    · have hd2 : GammaPrimeVertex.d 2 ∉ closedStar (gammaPrimeGraph Λ) (.b 0) := by simp
      have hb2 : GammaPrimeVertex.b 2 ∉ closedStar (gammaPrimeGraph Λ) (.b 0) := by simp
      have ha2 : GammaPrimeVertex.a 2 ∉ closedStar (gammaPrimeGraph Λ) (.b 0) := by simp
      have ha1 : GammaPrimeVertex.a 1 ∉ closedStar (gammaPrimeGraph Λ) (.b 0) := by simp
      have h_b2 := reachable_deletedStar_step_prime hb2 hd2 (by simp)
      have h_a2 := (reachable_deletedStar_step_prime ha2 hb2 (by simp)).trans h_b2
      have h_a1 := (reachable_deletedStar_step_prime ha1 ha2 (by simp)).trans h_a2
      refine connected_of_reachable_base_prime ⟨.d 2, hd2⟩ fun ⟨x, hx⟩ ↦ ?_
      cases x with
      | a l =>
        fin_cases l
        · exact False.elim (hx (by simp))
        · exact h_a1
        · exact h_a2
      | b l =>
        fin_cases l
        · exact False.elim (hx (by simp))
        · exact (reachable_deletedStar_step_prime hx ha1 (by simp)).trans h_a1
        · exact h_b2
      | v _ => exact False.elim (hx (by simp))
      | c _ => exact reachable_deletedStar_step_prime hx hd2 (by simp)
      | d l =>
        fin_cases l
        · exact False.elim (hx (by simp))
        · exact reachable_deletedStar_step_prime hx hd2 (by simp)
        · exact Reachable.refl _
    · have hd2 : GammaPrimeVertex.d 2 ∉ closedStar (gammaPrimeGraph Λ) (.b 1) := by simp
      have hb2 : GammaPrimeVertex.b 2 ∉ closedStar (gammaPrimeGraph Λ) (.b 1) := by simp
      have ha2 : GammaPrimeVertex.a 2 ∉ closedStar (gammaPrimeGraph Λ) (.b 1) := by simp
      have ha0 : GammaPrimeVertex.a 0 ∉ closedStar (gammaPrimeGraph Λ) (.b 1) := by simp
      have hc0 : GammaPrimeVertex.c ⟨0, by omega⟩ ∉
          closedStar (gammaPrimeGraph Λ) (.b 1) := by simp
      have h_b2 := reachable_deletedStar_step_prime hb2 hd2 (by simp)
      have h_a2 := (reachable_deletedStar_step_prime ha2 hb2 (by simp)).trans h_b2
      have h_a0 := (reachable_deletedStar_step_prime ha0 ha2 (by simp)).trans h_a2
      refine connected_of_reachable_base_prime ⟨.d 2, hd2⟩ fun ⟨x, hx⟩ ↦ ?_
      cases x with
      | a l =>
        fin_cases l
        · exact h_a0
        · exact False.elim (hx (by simp))
        · exact h_a2
      | b l =>
        fin_cases l
        · exact (reachable_deletedStar_step_prime hx ha0 (by simp)).trans h_a0
        · exact False.elim (hx (by simp))
        · exact h_b2
      | v _ => exact False.elim (hx (by simp))
      | c _ => exact reachable_deletedStar_step_prime hx hd2 (by simp)
      | d l =>
        fin_cases l
        · exact (reachable_deletedStar_step_prime hx hc0 (by simp)).trans
            (reachable_deletedStar_step_prime hc0 hd2 (by simp))
        · exact reachable_deletedStar_step_prime hx hd2 (by simp)
        · exact Reachable.refl _
    · have hd0 : GammaPrimeVertex.d 0 ∉ closedStar (gammaPrimeGraph Λ) (.b 2) := by simp
      have hb0 : GammaPrimeVertex.b 0 ∉ closedStar (gammaPrimeGraph Λ) (.b 2) := by simp
      have ha0 : GammaPrimeVertex.a 0 ∉ closedStar (gammaPrimeGraph Λ) (.b 2) := by simp
      have ha1 : GammaPrimeVertex.a 1 ∉ closedStar (gammaPrimeGraph Λ) (.b 2) := by simp
      have hc0 : GammaPrimeVertex.c ⟨0, by omega⟩ ∉
          closedStar (gammaPrimeGraph Λ) (.b 2) := by simp
      have h_b0 := reachable_deletedStar_step_prime hb0 hd0 (by simp)
      have h_a0 := (reachable_deletedStar_step_prime ha0 hb0 (by simp)).trans h_b0
      have h_a1 := (reachable_deletedStar_step_prime ha1 ha0 (by simp)).trans h_a0
      refine connected_of_reachable_base_prime ⟨.d 0, hd0⟩ fun ⟨x, hx⟩ ↦ ?_
      cases x with
      | a l =>
        fin_cases l
        · exact h_a0
        · exact h_a1
        · exact False.elim (hx (by simp))
      | b l =>
        fin_cases l
        · exact h_b0
        · exact (reachable_deletedStar_step_prime hx ha1 (by simp)).trans h_a1
        · exact False.elim (hx (by simp))
      | v _ => exact False.elim (hx (by simp))
      | c _ => exact reachable_deletedStar_step_prime hx hd0 (by simp)
      | d l =>
        fin_cases l
        · exact Reachable.refl _
        · exact (reachable_deletedStar_step_prime hx hc0 (by simp)).trans
            (reachable_deletedStar_step_prime hc0 hd0 (by simp))
        · exact False.elim (hx (by simp))
  | v i => exact False.elim (hw i rfl)
  | c j =>
    have hb0 : GammaPrimeVertex.b 0 ∉ closedStar (gammaPrimeGraph Λ) (.c j) := by simp
    have ha0 : GammaPrimeVertex.a 0 ∉ closedStar (gammaPrimeGraph Λ) (.c j) := by simp
    have ha1 : GammaPrimeVertex.a 1 ∉ closedStar (gammaPrimeGraph Λ) (.c j) := by simp
    have ha2 : GammaPrimeVertex.a 2 ∉ closedStar (gammaPrimeGraph Λ) (.c j) := by simp
    have h_a0 := reachable_deletedStar_step_prime ha0 hb0 (by simp)
    refine connected_of_reachable_base_prime ⟨.b 0, hb0⟩ fun ⟨x, hx⟩ ↦ ?_
    cases x with
    | a l =>
      fin_cases l
      · exact h_a0
      · exact (reachable_deletedStar_step_prime hx ha0 (by simp)).trans h_a0
      · exact (reachable_deletedStar_step_prime hx ha0 (by simp)).trans h_a0
    | b l =>
      fin_cases l
      · exact Reachable.refl _
      · exact (reachable_deletedStar_step_prime hx ha1 (by simp)).trans
          ((reachable_deletedStar_step_prime ha1 ha0 (by simp)).trans h_a0)
      · exact (reachable_deletedStar_step_prime hx ha2 (by simp)).trans
          ((reachable_deletedStar_step_prime ha2 ha0 (by simp)).trans h_a0)
    | v _ => exact reachable_deletedStar_step_prime hx hb0 (by simp)
    | c l =>
      have hlj : l ≠ j := fun h ↦ hx (by simp [h])
      obtain ⟨i, hadj, hi_out⟩ := exists_v_adj_c_notMem_closedStar_c_prime hn Λ hlj
      exact (reachable_deletedStar_step_prime hx hi_out hadj).trans
        (reachable_deletedStar_step_prime hi_out hb0 (by simp))
    | d _ => exact False.elim (hx (by simp))
  | d k =>
    fin_cases k
    · have hb2 : GammaPrimeVertex.b 2 ∉ closedStar (gammaPrimeGraph Λ) (.d 0) := by simp
      have ha2 : GammaPrimeVertex.a 2 ∉ closedStar (gammaPrimeGraph Λ) (.d 0) := by simp
      have ha1 : GammaPrimeVertex.a 1 ∉ closedStar (gammaPrimeGraph Λ) (.d 0) := by simp
      have hd2 : GammaPrimeVertex.d 2 ∉ closedStar (gammaPrimeGraph Λ) (.d 0) := by simp
      have h_a2 := reachable_deletedStar_step_prime ha2 hb2 (by simp)
      refine connected_of_reachable_base_prime ⟨.b 2, hb2⟩ fun ⟨x, hx⟩ ↦ ?_
      cases x with
      | a l =>
        fin_cases l
        · exact (reachable_deletedStar_step_prime hx ha2 (by simp)).trans h_a2
        · exact (reachable_deletedStar_step_prime hx ha2 (by simp)).trans h_a2
        · exact h_a2
      | b l =>
        fin_cases l
        · exact False.elim (hx (by simp))
        · exact (reachable_deletedStar_step_prime hx ha1 (by simp)).trans
            ((reachable_deletedStar_step_prime ha1 ha2 (by simp)).trans h_a2)
        · exact Reachable.refl _
      | v _ => exact reachable_deletedStar_step_prime hx hb2 (by simp)
      | c _ => exact False.elim (hx (by simp))
      | d l =>
        fin_cases l
        · exact False.elim (hx (by simp))
        · exact (reachable_deletedStar_step_prime hx hd2 (by simp)).trans
            (reachable_deletedStar_step_prime hd2 hb2 (by simp))
        · exact reachable_deletedStar_step_prime hx hb2 (by simp)
    · have hb0 : GammaPrimeVertex.b 0 ∉ closedStar (gammaPrimeGraph Λ) (.d 1) := by simp
      have ha0 : GammaPrimeVertex.a 0 ∉ closedStar (gammaPrimeGraph Λ) (.d 1) := by simp
      have ha1 : GammaPrimeVertex.a 1 ∉ closedStar (gammaPrimeGraph Λ) (.d 1) := by simp
      have ha2 : GammaPrimeVertex.a 2 ∉ closedStar (gammaPrimeGraph Λ) (.d 1) := by simp
      have h_a0 := reachable_deletedStar_step_prime ha0 hb0 (by simp)
      refine connected_of_reachable_base_prime ⟨.b 0, hb0⟩ fun ⟨x, hx⟩ ↦ ?_
      cases x with
      | a l =>
        fin_cases l
        · exact h_a0
        · exact (reachable_deletedStar_step_prime hx ha0 (by simp)).trans h_a0
        · exact (reachable_deletedStar_step_prime hx ha0 (by simp)).trans h_a0
      | b l =>
        fin_cases l
        · exact Reachable.refl _
        · exact (reachable_deletedStar_step_prime hx ha1 (by simp)).trans
            ((reachable_deletedStar_step_prime ha1 ha0 (by simp)).trans h_a0)
        · exact (reachable_deletedStar_step_prime hx ha2 (by simp)).trans
            ((reachable_deletedStar_step_prime ha2 ha0 (by simp)).trans h_a0)
      | v _ => exact reachable_deletedStar_step_prime hx hb0 (by simp)
      | c _ => exact False.elim (hx (by simp))
      | d l =>
        fin_cases l
        · exact reachable_deletedStar_step_prime hx hb0 (by simp)
        · exact False.elim (hx (by simp))
        · exact False.elim (hx (by simp))
    · have hb0 : GammaPrimeVertex.b 0 ∉ closedStar (gammaPrimeGraph Λ) (.d 2) := by simp
      have ha0 : GammaPrimeVertex.a 0 ∉ closedStar (gammaPrimeGraph Λ) (.d 2) := by simp
      have ha1 : GammaPrimeVertex.a 1 ∉ closedStar (gammaPrimeGraph Λ) (.d 2) := by simp
      have h_a0 := reachable_deletedStar_step_prime ha0 hb0 (by simp)
      refine connected_of_reachable_base_prime ⟨.b 0, hb0⟩ fun ⟨x, hx⟩ ↦ ?_
      cases x with
      | a l =>
        fin_cases l
        · exact h_a0
        · exact (reachable_deletedStar_step_prime hx ha0 (by simp)).trans h_a0
        · exact (reachable_deletedStar_step_prime hx ha0 (by simp)).trans h_a0
      | b l =>
        fin_cases l
        · exact Reachable.refl _
        · exact (reachable_deletedStar_step_prime hx ha1 (by simp)).trans
            ((reachable_deletedStar_step_prime ha1 ha0 (by simp)).trans h_a0)
        · exact False.elim (hx (by simp))
      | v _ => exact reachable_deletedStar_step_prime hx hb0 (by simp)
      | c _ => exact False.elim (hx (by simp))
      | d l =>
        fin_cases l
        · exact reachable_deletedStar_step_prime hx hb0 (by simp)
        · exact False.elim (hx (by simp))
        · exact False.elim (hx (by simp))

/-- For every non-`v` vertex `w`, `supportGraphComponentCount (gammaPrimeGraph Λ) w = 1`. -/
theorem supportGraphComponentCount_gammaPrimeGraph_nonV {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) {w : GammaPrimeVertex n} (hw : ∀ i : Fin n, w ≠ .v i) :
    supportGraphComponentCount (gammaPrimeGraph Λ) w = 1 := by
  rw [supportGraphComponentCount_eq_one_iff]
  have hconn := connected_deletedStar_gammaPrimeGraph_nonV hn Λ hw
  obtain ⟨p⟩ := hconn.nonempty
  refine connected_of_reachable_base_prime
      ((deletedStar (gammaPrimeGraph Λ) w).connectedComponentMk p) fun C ↦ ?_
  obtain ⟨x, hx⟩ := C.exists_rep
  have hEq : C = (deletedStar (gammaPrimeGraph Λ) w).connectedComponentMk p :=
    hx.symm.trans (ConnectedComponent.sound (hconn x p))
  exact hEq ▸ Reachable.refl _

/-- The `{a₁, a₂, a₃}` connected component of `deletedStar (gammaPrimeGraph Λ) (.v i)`. -/
def compAPrime {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    (deletedStar (gammaPrimeGraph Λ) (.v i)).ConnectedComponent :=
  deletedStarComponent (gammaPrimeGraph Λ) (.v i) (a_notMem_closedStar_v_prime Λ i 0)

/-- The remaining (non-`a`) connected component of `deletedStar (gammaPrimeGraph Λ) (.v i)`,
containing `c (nextFinPrime i)`. -/
def compRPrime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    (deletedStar (gammaPrimeGraph Λ) (.v i)).ConnectedComponent :=
  deletedStarComponent (gammaPrimeGraph Λ) (.v i) (c_nextFinPrime_notMem_closedStar_v hn Λ i)

private lemma walk_stays_in_a_prime {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n)
    {x y : ((closedStar (gammaPrimeGraph Λ) (.v i))ᶜ : Set (GammaPrimeVertex n))}
    (p : (deletedStar (gammaPrimeGraph Λ) (.v i)).Walk x y)
    (hx : ∃ k : Fin 3, x.1 = .a k) : ∃ k : Fin 3, y.1 = .a k := by
  induction p with
  | nil => exact hx
  | @cons u v _ hadj _ ih =>
    apply ih
    have hu_adj : (gammaPrimeGraph Λ).Adj u.1 v.1 := hadj
    rcases hx with ⟨k, hu⟩
    rw [hu] at hu_adj
    cases hvv : v.1 with
    | a l => exact ⟨l, rfl⟩
    | b l => exfalso; exact v.2 (by simp [hvv])
    | v _ => rw [hvv] at hu_adj; simp at hu_adj
    | c _ => rw [hvv] at hu_adj; simp at hu_adj
    | d _ => rw [hvv] at hu_adj; simp at hu_adj

/-- The vertex set of `compAPrime Λ i` in `GammaPrimeVertex n` is `{.a 0, .a 1, .a 2}`. -/
theorem deletedStarComponentSet_compAPrime {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    deletedStarComponentSet (gammaPrimeGraph Λ) (.v i) (compAPrime Λ i) =
      {.a 0, .a 1, .a 2} := by
  ext x
  simp only [mem_deletedStarComponentSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hmk⟩
    have hreach : (deletedStar (gammaPrimeGraph Λ) (.v i)).Reachable
        ⟨.a 0, a_notMem_closedStar_v_prime Λ i 0⟩ ⟨x, hx⟩ :=
      ConnectedComponent.exact hmk.symm
    obtain ⟨p⟩ := hreach
    obtain ⟨k, rfl⟩ := walk_stays_in_a_prime Λ i p ⟨0, rfl⟩
    fin_cases k <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨a_notMem_closedStar_v_prime Λ i 0, rfl⟩
    · refine ⟨a_notMem_closedStar_v_prime Λ i 1, ConnectedComponent.sound ?_⟩
      exact reachable_deletedStar_step_prime
        (a_notMem_closedStar_v_prime Λ i 1) (a_notMem_closedStar_v_prime Λ i 0) (by simp)
    · refine ⟨a_notMem_closedStar_v_prime Λ i 2, ConnectedComponent.sound ?_⟩
      exact reachable_deletedStar_step_prime
        (a_notMem_closedStar_v_prime Λ i 2) (a_notMem_closedStar_v_prime Λ i 0) (by simp)

/-- The two components `compAPrime Λ i` and `compRPrime hn Λ i` are distinct. -/
theorem compAPrime_ne_compRPrime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    compAPrime Λ i ≠ compRPrime hn Λ i := by
  intro h
  have hc : GammaPrimeVertex.c (nextFinPrime i) ∈
      deletedStarComponentSet (gammaPrimeGraph Λ) (.v i) (compAPrime Λ i) := by
    rw [h]; exact mem_deletedStarComponentSet_self _ _ _
  rw [deletedStarComponentSet_compAPrime] at hc
  simp at hc

private lemma deletedStarComponent_eq_compRPrime_of_not_a {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) (i : Fin n) {x : GammaPrimeVertex n}
    (hx : x ∉ closedStar (gammaPrimeGraph Λ) (.v i)) (hna : ∀ k : Fin 3, x ≠ .a k) :
    deletedStarComponent (gammaPrimeGraph Λ) (.v i) hx = compRPrime hn Λ i := by
  apply ConnectedComponent.sound
  have hc_out := c_nextFinPrime_notMem_closedStar_v hn Λ i
  have hd_out := dSurv_notMem_closedStar_v Λ i
  cases x with
  | a k => exact False.elim (hna k rfl)
  | b k => exfalso; exact hx (by simp)
  | v k =>
    have hki : k ≠ i := fun h ↦ hx (by simp [h])
    obtain ⟨j, hadj, hj_out⟩ := exists_c_adj_v_notMem_closedStar_v_prime hn Λ hki
    exact (reachable_deletedStar_step_prime hx hj_out hadj).trans
      ((reachable_deletedStar_step_prime hj_out hd_out (by simp)).trans
        (reachable_deletedStar_step_prime hd_out hc_out (by simp)))
  | c j =>
    exact (reachable_deletedStar_step_prime hx hd_out (by simp)).trans
      (reachable_deletedStar_step_prime hd_out hc_out (by simp))
  | d k =>
    exact reachable_deletedStar_step_prime hx hc_out (by simp)

/-- Every connected component of `deletedStar (gammaPrimeGraph Λ) (.v i)` is either
`compAPrime Λ i` or `compRPrime hn Λ i`. -/
theorem eq_compAPrime_or_eq_compRPrime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) (i : Fin n)
    (C : (deletedStar (gammaPrimeGraph Λ) (.v i)).ConnectedComponent) :
    C = compAPrime Λ i ∨ C = compRPrime hn Λ i := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := C.exists_rep
  cases x with
  | a k =>
    left
    have hmem : GammaPrimeVertex.a k ∈
        deletedStarComponentSet (gammaPrimeGraph Λ) (.v i) (compAPrime Λ i) := by
      rw [deletedStarComponentSet_compAPrime]; fin_cases k <;> simp
    obtain ⟨_, hmk⟩ := hmem
    exact hmk
  | _ =>
    right
    exact deletedStarComponent_eq_compRPrime_of_not_a hn Λ i hx (by intro k; simp)

private lemma notMem_a_triple_of_nonV {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    {w : GammaPrimeVertex n} (hw : ∀ i : Fin n, w ≠ .v i) :
    ∃ z : GammaPrimeVertex n,
      z ∉ closedStar (gammaPrimeGraph Λ) w ∧ ∀ k : Fin 3, z ≠ .a k := by
  cases w with
  | a k => exact ⟨.d 0, by simp, by intro l; simp⟩
  | b k => exact ⟨.c ⟨0, by omega⟩, by simp, by intro l; simp⟩
  | v i => exact False.elim (hw i rfl)
  | c j => exact ⟨.b 0, by simp, by intro l; simp⟩
  | d k => exact ⟨.b 1, by simp, by intro l; simp⟩

/-- In the support graph of `v_i` in `gammaPrimeGraph Λ`, the two components `compAPrime Λ i` and
`compRPrime hn Λ i` are adjacent iff `v_i` has a non-neighbor `v_j` (`j ≠ i`) in `Λ`. -/
theorem supportGraph_gammaPrimeGraph_v_adj_iff {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) :
    (supportGraph (gammaPrimeGraph Λ) (.v i)).Adj (compAPrime Λ i) (compRPrime hn Λ i) ↔
      ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j := by
  rw [supportGraph_adj]
  constructor
  · rintro ⟨_, ⟨b, hbR, C, hC⟩ | ⟨a, haA, C, hC⟩⟩
    · by_cases hv : ∃ j : Fin n, b = .v j
      · rcases hv with ⟨j, rfl⟩
        have hnot : GammaPrimeVertex.v j ∉ closedStar (gammaPrimeGraph Λ) (.v i) := hbR.1
        simp only [mem_closedStar_iff, GammaPrimeVertex.v.injEq, gammaPrimeGraph_adj_v_v,
          not_or] at hnot
        exact ⟨j, hnot.1, hnot.2⟩
      · exfalso
        have hw : ∀ m : Fin n, b ≠ GammaPrimeVertex.v m := fun m h ↦ hv ⟨m, h⟩
        have hconn := connected_deletedStar_gammaPrimeGraph_nonV hn Λ hw
        obtain ⟨z, hz_out, hzna⟩ := notMem_a_triple_of_nonV hn Λ hw
        obtain ⟨y, hyC⟩ := C.exists_rep
        have hzC : z ∈ deletedStarComponentSet (gammaPrimeGraph Λ) b C :=
          ⟨hz_out, (ConnectedComponent.sound (hconn ⟨z, hz_out⟩ y)).trans hyC⟩
        rw [hC, deletedStarComponentSet_compAPrime] at hzC
        rcases hzC with rfl | rfl | rfl
        · exact hzna 0 rfl
        · exact hzna 1 rfl
        · exact hzna 2 rfl
    · exfalso
      rw [deletedStarComponentSet_compAPrime] at haA
      have ha_eq : ∃ k : Fin 3, a = .a k := by
        rcases haA with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      rcases ha_eq with ⟨k, rfl⟩
      have hw : ∀ m : Fin n, GammaPrimeVertex.a k ≠ GammaPrimeVertex.v m := by intro m; simp
      have hconn := connected_deletedStar_gammaPrimeGraph_nonV hn Λ hw
      obtain ⟨y, hyC⟩ := C.exists_rep
      have hb_out : GammaPrimeVertex.b (altFin3 k) ∉ closedStar (gammaPrimeGraph Λ) (.a k) := by
        simp [ne_altFin3]
      have hbC :
          GammaPrimeVertex.b (altFin3 k) ∈ deletedStarComponentSet (gammaPrimeGraph Λ) (.a k) C :=
        ⟨hb_out, (ConnectedComponent.sound (hconn ⟨_, hb_out⟩ y)).trans hyC⟩
      rw [hC] at hbC
      exact hbC.1 (by simp)
  · rintro ⟨j, hji, hnadj⟩
    refine ⟨compAPrime_ne_compRPrime hn Λ i, Or.inl ?_⟩
    have hj_out : GammaPrimeVertex.v j ∉ closedStar (gammaPrimeGraph Λ) (.v i) := by
      simp [hji, hnadj]
    refine ⟨.v j, ⟨hj_out, deletedStarComponent_eq_compRPrime_of_not_a hn Λ i hj_out (by simp)⟩,
      compAPrime Λ j, ?_⟩
    rw [deletedStarComponentSet_compAPrime, deletedStarComponentSet_compAPrime]

/-- Every support graph `S_w^{Γ'}` of `gammaPrimeGraph Λ` (`3 ≤ n`) is acyclic (a forest). -/
theorem isAcyclic_supportGraph_gammaPrimeGraph {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (w : GammaPrimeVertex n) : (supportGraph (gammaPrimeGraph Λ) w).IsAcyclic := by
  by_cases hv : ∃ i : Fin n, w = .v i
  · rcases hv with ⟨i, rfl⟩
    exact isAcyclic_of_all_eq_or_eq_prime _ (compAPrime Λ i) (compRPrime hn Λ i)
      (eq_compAPrime_or_eq_compRPrime hn Λ i)
  · have hw : ∀ m : Fin n, w ≠ GammaPrimeVertex.v m := fun m h ↦ hv ⟨m, h⟩
    have hconn := connected_deletedStar_gammaPrimeGraph_nonV hn Λ hw
    obtain ⟨p⟩ := hconn.nonempty
    let C0 : (deletedStar (gammaPrimeGraph Λ) w).ConnectedComponent :=
      (deletedStar (gammaPrimeGraph Λ) w).connectedComponentMk p
    refine isAcyclic_of_all_eq_or_eq_prime _ C0 C0 fun C ↦ Or.inl ?_
    obtain ⟨x, rfl⟩ := C.exists_rep
    exact ConnectedComponent.sound (hconn x p)

end DeletedStarsAndSupportGraphs

section DayWadeIsomorphism

private lemma supportGraph_edgeSet_isEmpty_nonV_prime {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) {w : GammaPrimeVertex n} (hw : ∀ i : Fin n, w ≠ .v i)
    (e : (supportGraph (gammaPrimeGraph Λ) w).edgeSet) : False := by
  have hconn := connected_deletedStar_gammaPrimeGraph_nonV hn Λ hw
  rcases e with ⟨ed, hed⟩
  induction ed using Sym2.ind with
  | _ A B =>
    have hadj : (supportGraph (gammaPrimeGraph Λ) w).Adj A B := hed
    obtain ⟨x, rfl⟩ := A.exists_rep
    obtain ⟨y, rfl⟩ := B.exists_rep
    exact hadj.ne (ConnectedComponent.sound (hconn x y))

private lemma supportGraph_v_edge_eq_prime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) (e : (supportGraph (gammaPrimeGraph Λ) (.v i)).edgeSet) :
    e.1 = s(compAPrime Λ i, compRPrime hn Λ i) := by
  rcases e with ⟨ed, hed⟩
  induction ed using Sym2.ind with
  | _ A B =>
    have hadj : (supportGraph (gammaPrimeGraph Λ) (.v i)).Adj A B := hed
    rcases eq_compAPrime_or_eq_compRPrime hn Λ i A with rfl | rfl <;>
      rcases eq_compAPrime_or_eq_compRPrime hn Λ i B with rfl | rfl
    · exact False.elim (hadj.ne rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (hadj.ne rfl)

private lemma exists_nonNeighbor_of_edge_v_prime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) (e : (supportGraph (gammaPrimeGraph Λ) (.v i)).edgeSet) :
    ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j := by
  have he := supportGraph_v_edge_eq_prime hn Λ i e
  have hadj :
      (supportGraph (gammaPrimeGraph Λ) (.v i)).Adj (compAPrime Λ i) (compRPrime hn Λ i) := by
    have hm :
        s(compAPrime Λ i, compRPrime hn Λ i) ∈
          (supportGraph (gammaPrimeGraph Λ) (.v i)).edgeSet :=
      he ▸ e.2
    exact hm
  exact (supportGraph_gammaPrimeGraph_v_adj_iff hn Λ i).mp hadj

private lemma supportGraphComponentCount_v_of_exists_nonNeighbor_prime {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) (i : Fin n) (h : ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j) :
    supportGraphComponentCount (gammaPrimeGraph Λ) (.v i) = 1 := by
  rw [supportGraphComponentCount_eq_one_iff]
  have hadj := (supportGraph_gammaPrimeGraph_v_adj_iff hn Λ i).mpr h
  refine connected_of_reachable_base_prime (compAPrime Λ i) fun C ↦ ?_
  rcases eq_compAPrime_or_eq_compRPrime hn Λ i C with rfl | rfl
  · exact Reachable.refl _
  · exact hadj.symm.reachable

private lemma supportGraphComponentCount_v_of_not_exists_nonNeighbor_prime {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) (i : Fin n) (h : ¬ ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j) :
    supportGraphComponentCount (gammaPrimeGraph Λ) (.v i) = 2 := by
  have hno_adj : ∀ A B : (deletedStar (gammaPrimeGraph Λ) (.v i)).ConnectedComponent,
      ¬ (supportGraph (gammaPrimeGraph Λ) (.v i)).Adj A B := by
    intro A B hadj
    rcases eq_compAPrime_or_eq_compRPrime hn Λ i A with rfl | rfl <;>
      rcases eq_compAPrime_or_eq_compRPrime hn Λ i B with rfl | rfl
    · exact hadj.ne rfl
    · exact h ((supportGraph_gammaPrimeGraph_v_adj_iff hn Λ i).mp hadj)
    · exact h ((supportGraph_gammaPrimeGraph_v_adj_iff hn Λ i).mp hadj.symm)
    · exact hadj.ne rfl
  have hreach_eq : ∀ A B, (supportGraph (gammaPrimeGraph Λ) (.v i)).Reachable A B → A = B := by
    intro A B hr
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim (hno_adj _ _ hadj)
  let G := supportGraph (gammaPrimeGraph Λ) (.v i)
  let f : Fin 2 → G.ConnectedComponent := fun k ↦
    G.connectedComponentMk (if k = 0 then compAPrime Λ i else compRPrime hn Λ i)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro k l hkl
      have heq := hreach_eq _ _ (ConnectedComponent.exact hkl)
      fin_cases k <;> fin_cases l
      · rfl
      · exact False.elim (compAPrime_ne_compRPrime hn Λ i (by simpa using heq))
      · exact False.elim (compAPrime_ne_compRPrime hn Λ i (by simpa using heq.symm))
      · rfl
    · intro C
      obtain ⟨A, rfl⟩ := C.exists_rep
      rcases eq_compAPrime_or_eq_compRPrime hn Λ i A with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [supportGraphComponentCount_def, ← Nat.card_congr (Equiv.ofBijective f hf_bij),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def invDayWadeGammaPrime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) : DayWadeVertex (gammaPrimeGraph Λ) := by
  classical
  exact if h : ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j then
    .typeI (.v i)
      ⟨s(compAPrime Λ i, compRPrime hn Λ i),
        (supportGraph (gammaPrimeGraph Λ) (.v i)).mem_edgeSet.mpr
          ((supportGraph_gammaPrimeGraph_v_adj_iff hn Λ i).mpr h)⟩
  else
    .typeII (.v i)
      ⟨0, by rw [supportGraphComponentCount_v_of_not_exists_nonNeighbor_prime hn Λ i h]; decide⟩

private def toDayWadeGammaPrime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    DayWadeVertex (gammaPrimeGraph Λ) → Fin n
  | .typeI (.v i) _ => i
  | .typeI (.a _) e => False.elim (supportGraph_edgeSet_isEmpty_nonV_prime hn Λ (by simp) e)
  | .typeI (.b _) e => False.elim (supportGraph_edgeSet_isEmpty_nonV_prime hn Λ (by simp) e)
  | .typeI (.c _) e => False.elim (supportGraph_edgeSet_isEmpty_nonV_prime hn Λ (by simp) e)
  | .typeI (.d _) e => False.elim (supportGraph_edgeSet_isEmpty_nonV_prime hn Λ (by simp) e)
  | .typeII (.v i) _ => i
  | .typeII (.a _) k =>
    Fin.elim0 (by rwa [supportGraphComponentCount_gammaPrimeGraph_nonV hn Λ (by simp)] at k)
  | .typeII (.b _) k =>
    Fin.elim0 (by rwa [supportGraphComponentCount_gammaPrimeGraph_nonV hn Λ (by simp)] at k)
  | .typeII (.c _) k =>
    Fin.elim0 (by rwa [supportGraphComponentCount_gammaPrimeGraph_nonV hn Λ (by simp)] at k)
  | .typeII (.d _) k =>
    Fin.elim0 (by rwa [supportGraphComponentCount_gammaPrimeGraph_nonV hn Λ (by simp)] at k)

private lemma left_inv_dayWadeGammaPrime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (x : DayWadeVertex (gammaPrimeGraph Λ)) :
    invDayWadeGammaPrime hn Λ (toDayWadeGammaPrime hn Λ x) = x := by
  classical
  cases x with
  | typeI w e =>
    cases w with
    | v i =>
      dsimp only [toDayWadeGammaPrime, invDayWadeGammaPrime]
      have h := exists_nonNeighbor_of_edge_v_prime hn Λ i e
      split_ifs
      congr 1
      exact Subtype.ext (supportGraph_v_edge_eq_prime hn Λ i e).symm
    | a _ => exact False.elim (supportGraph_edgeSet_isEmpty_nonV_prime hn Λ (by simp) e)
    | b _ => exact False.elim (supportGraph_edgeSet_isEmpty_nonV_prime hn Λ (by simp) e)
    | c _ => exact False.elim (supportGraph_edgeSet_isEmpty_nonV_prime hn Λ (by simp) e)
    | d _ => exact False.elim (supportGraph_edgeSet_isEmpty_nonV_prime hn Λ (by simp) e)
  | typeII w k =>
    cases w with
    | v i =>
      dsimp only [toDayWadeGammaPrime, invDayWadeGammaPrime]
      have h : ¬ ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j := by
        intro hex
        have h1 := supportGraphComponentCount_v_of_exists_nonNeighbor_prime hn Λ i hex
        have hk := k.2
        omega
      split_ifs
      congr 1
      apply Fin.ext
      have h2 := supportGraphComponentCount_v_of_not_exists_nonNeighbor_prime hn Λ i h
      have hk := k.2
      omega
    | a _ =>
      exact Fin.elim0
        (by rwa [supportGraphComponentCount_gammaPrimeGraph_nonV hn Λ (by simp)] at k)
    | b _ =>
      exact Fin.elim0
        (by rwa [supportGraphComponentCount_gammaPrimeGraph_nonV hn Λ (by simp)] at k)
    | c _ =>
      exact Fin.elim0
        (by rwa [supportGraphComponentCount_gammaPrimeGraph_nonV hn Λ (by simp)] at k)
    | d _ =>
      exact Fin.elim0
        (by rwa [supportGraphComponentCount_gammaPrimeGraph_nonV hn Λ (by simp)] at k)

private lemma right_inv_dayWadeGammaPrime {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) : toDayWadeGammaPrime hn Λ (invDayWadeGammaPrime hn Λ i) = i := by
  classical
  dsimp only [invDayWadeGammaPrime]
  split_ifs <;> rfl

private lemma invDayWadeGammaPrime_adj_iff {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i j : Fin n) :
    (dayWadeGraph (gammaPrimeGraph Λ)).Adj
        (invDayWadeGammaPrime hn Λ i) (invDayWadeGammaPrime hn Λ j) ↔
      Λ.Adj i j := by
  classical
  by_cases hij : i = j
  · subst hij; simp
  have hne : invDayWadeGammaPrime hn Λ i ≠ invDayWadeGammaPrime hn Λ j := fun h ↦
    hij (by simpa [right_inv_dayWadeGammaPrime] using congrArg (toDayWadeGammaPrime hn Λ) h)
  constructor
  · intro hadj
    by_contra hnadj
    have hi : ∃ k : Fin n, k ≠ i ∧ ¬ Λ.Adj i k := ⟨j, Ne.symm hij, hnadj⟩
    have hj : ∃ k : Fin n, k ≠ j ∧ ¬ Λ.Adj j k :=
      ⟨i, hij, fun h ↦ hnadj h.symm⟩
    dsimp only [invDayWadeGammaPrime] at hadj
    split_ifs at hadj
    rw [dayWadeGraph_adj_typeI_typeI] at hadj
    apply hadj.2
    have hvw : (GammaPrimeVertex.v i : GammaPrimeVertex n) ≠ .v j := by simp [hij]
    have hgnadj : ¬ (gammaPrimeGraph Λ).Adj (.v i) (.v j) := by simpa using hnadj
    have hL_eq : deletedStarComponentSet (gammaPrimeGraph Λ) (.v i) (compAPrime Λ i) =
        deletedStarComponentSet (gammaPrimeGraph Λ) (.v j) (compAPrime Λ j) := by
      rw [deletedStarComponentSet_compAPrime, deletedStarComponentSet_compAPrime]
    have hsil : IsSILPair (gammaPrimeGraph Λ) (.v i) (.v j) :=
      isSILPair_iff_exists_common_deletedStarComponentSet.mpr
        ⟨hvw, hgnadj, compAPrime Λ i, compAPrime Λ j, hL_eq⟩
    refine ⟨hvw, hgnadj, hsil, compAPrime Λ i, compAPrime Λ j, hL_eq, ?_, ?_⟩
    · have hj_comp :
          deletedStarComponent (gammaPrimeGraph Λ) (.v i)
            (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hgnadj) = compRPrime hn Λ i :=
        deletedStarComponent_eq_compRPrime_of_not_a hn Λ i _ (by simp)
      rw [hj_comp]
      exact Sym2.eq_swap
    · have hi_comp :
          deletedStarComponent (gammaPrimeGraph Λ) (.v j)
            (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun ha ↦ hgnadj ha.symm)) =
              compRPrime hn Λ j :=
        deletedStarComponent_eq_compRPrime_of_not_a hn Λ j _ (by simp)
      rw [hi_comp]
      exact Sym2.eq_swap
  · intro hadj
    dsimp only [invDayWadeGammaPrime] at hne ⊢
    split_ifs at hne ⊢ with hi hj hj
    · rw [dayWadeGraph_adj_typeI_typeI]
      refine ⟨hne, fun hobs ↦ ?_⟩
      rcases hobs with ⟨_, hgnadj, _⟩
      exact hgnadj hadj
    · exact dayWadeGraph_adj_typeII_right.mpr hne
    · exact dayWadeGraph_adj_typeII_left.mpr hne
    · exact dayWadeGraph_adj_typeII_left.mpr hne

/-- Explicit Day--Wade graph isomorphism `dayWadeGraph (gammaPrimeGraph Λ) ≃g Λ` for `3 ≤ n`. -/
noncomputable def dayWadeGraphGammaPrimeEquiv {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    dayWadeGraph (gammaPrimeGraph Λ) ≃g Λ :=
  SimpleGraph.Iso.symm
    { toFun := invDayWadeGammaPrime hn Λ
      invFun := toDayWadeGammaPrime hn Λ
      left_inv := right_inv_dayWadeGammaPrime hn Λ
      right_inv := left_inv_dayWadeGammaPrime hn Λ
      map_rel_iff' := invDayWadeGammaPrime_adj_iff hn Λ _ _ }

end DayWadeIsomorphism

section NoTransvections

private lemma not_subset_of_witness_prime {n : ℕ} {Λ : SimpleGraph (Fin n)}
    {u w : GammaPrimeVertex n} (z : GammaPrimeVertex n) (hzu : (gammaPrimeGraph Λ).Adj u z)
    (hzw : z ∉ closedStar (gammaPrimeGraph Λ) w)
    (h : (gammaPrimeGraph Λ).neighborSet u ⊆ closedStar (gammaPrimeGraph Λ) w) : False :=
  hzw (h hzu)

/-- `gammaPrimeGraph Λ` (`3 ≤ n`) has no transvections: `lk(u) ⊆ st(w)` implies `u = w`. -/
theorem no_transvections_gammaPrimeGraph {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    ∀ u w : GammaPrimeVertex n,
      (gammaPrimeGraph Λ).neighborSet u ⊆ closedStar (gammaPrimeGraph Λ) w → u = w := by
  intro u w h
  cases u with
  | a k =>
    cases w with
    | a l =>
      by_contra hne
      have hkl : k ≠ l := fun heq ↦ hne (congrArg GammaPrimeVertex.a heq)
      exact not_subset_of_witness_prime (.b k) (by simp) (by simp [hkl.symm]) h
    | b l =>
      by_cases hkl : k = l
      · subst l
        exact False.elim (not_subset_of_witness_prime (.a (altFin3 k))
          (by simp [ne_altFin3]) (by simp [ne_altFin3]) h)
      · exact False.elim (not_subset_of_witness_prime (.b k) (by simp) (by simp [hkl]) h)
    | v _ | c _ | d _ =>
      exact False.elim (not_subset_of_witness_prime (.a (altFin3 k))
        (by simp [ne_altFin3]) (by simp) h)
  | b k =>
    fin_cases k
    · cases w with
      | a _ => exact False.elim (not_subset_of_witness_prime (.d 0) (by simp) (by simp) h)
      | b l =>
        fin_cases l
        · rfl
        · exact False.elim (not_subset_of_witness_prime (.d 0) (by simp) (by simp) h)
        · exact False.elim (not_subset_of_witness_prime (.d 0) (by simp) (by simp) h)
      | v _ | c _ | d _ =>
        exact False.elim (not_subset_of_witness_prime (.a 0) (by simp) (by simp) h)
    · cases w with
      | a _ =>
        exact False.elim (not_subset_of_witness_prime (.v ⟨0, by omega⟩) (by simp) (by simp) h)
      | b l =>
        fin_cases l
        · exact False.elim (not_subset_of_witness_prime (.a 1) (by simp) (by simp) h)
        · rfl
        · exact False.elim (not_subset_of_witness_prime (.a 1) (by simp) (by simp) h)
      | v _ | c _ | d _ =>
        exact False.elim (not_subset_of_witness_prime (.a 1) (by simp) (by simp) h)
    · cases w with
      | a _ => exact False.elim (not_subset_of_witness_prime (.d 2) (by simp) (by simp) h)
      | b l =>
        fin_cases l
        · exact False.elim (not_subset_of_witness_prime (.d 2) (by simp) (by simp) h)
        · exact False.elim (not_subset_of_witness_prime (.d 2) (by simp) (by simp) h)
        · rfl
      | v _ | c _ | d _ =>
        exact False.elim (not_subset_of_witness_prime (.a 2) (by simp) (by simp) h)
  | v i =>
    cases w with
    | a l =>
      exact False.elim (not_subset_of_witness_prime (.b (altFin3 l))
        (by simp) (by simp [ne_altFin3]) h)
    | b l =>
      exact False.elim (not_subset_of_witness_prime (.b (altFin3 l))
        (by simp) (by simp [altFin3_ne]) h)
    | v l =>
      by_contra hne
      have hil : i ≠ l := fun heq ↦ hne (congrArg GammaPrimeVertex.v heq)
      obtain ⟨j, hadj, hj_out⟩ := exists_c_adj_v_notMem_closedStar_v_prime hn Λ hil
      exact not_subset_of_witness_prime (.c j) hadj hj_out h
    | c _ => exact False.elim (not_subset_of_witness_prime (.b 0) (by simp) (by simp) h)
    | d _ => exact False.elim (not_subset_of_witness_prime (.b 1) (by simp) (by simp) h)
  | c i =>
    cases w with
    | a _ => exact False.elim (not_subset_of_witness_prime (.d 0) (by simp) (by simp) h)
    | b _ => exact False.elim (not_subset_of_witness_prime (.d 1) (by simp) (by simp) h)
    | v l =>
      exact False.elim (not_subset_of_witness_prime (.d (dSurv l))
        (by simp) (dSurv_notMem_closedStar_v Λ l) h)
    | c j =>
      by_contra hne
      have hij : i ≠ j := fun heq ↦ hne (congrArg GammaPrimeVertex.c heq)
      obtain ⟨m, hadj, hm_out⟩ := exists_v_adj_c_notMem_closedStar_c_prime hn Λ hij
      exact not_subset_of_witness_prime (.v m) hadj hm_out h
    | d l =>
      fin_cases l
      · exact False.elim (not_subset_of_witness_prime (.d 1) (by simp) (by simp) h)
      · exact False.elim (not_subset_of_witness_prime (.d 0) (by simp) (by simp) h)
      · exact False.elim (not_subset_of_witness_prime (.d 0) (by simp) (by simp) h)
  | d k =>
    cases w with
    | a _ | b _ =>
      exact False.elim (not_subset_of_witness_prime (.c ⟨0, by omega⟩) (by simp) (by simp) h)
    | v i =>
      exact False.elim (not_subset_of_witness_prime (.c (nextFinPrime i))
        (by simp) (c_nextFinPrime_notMem_closedStar_v hn Λ i) h)
    | c j =>
      exact False.elim (not_subset_of_witness_prime (.c (nextFinPrime j))
        (by simp) (by simp [nextFinPrime_ne hn j]) h)
    | d l =>
      fin_cases k <;> fin_cases l
      · rfl
      · exact False.elim (not_subset_of_witness_prime (.v ⟨0, by omega⟩) (by simp) (by simp) h)
      · exact False.elim (not_subset_of_witness_prime (.v ⟨0, by omega⟩) (by simp) (by simp) h)
      · exact False.elim (not_subset_of_witness_prime (.v ⟨1, by omega⟩) (by simp) (by simp) h)
      · rfl
      · exact False.elim (not_subset_of_witness_prime (.v ⟨1, by omega⟩) (by simp) (by simp) h)
      · exact False.elim (not_subset_of_witness_prime (.v ⟨2, by omega⟩) (by simp) (by simp) h)
      · exact False.elim (not_subset_of_witness_prime (.v ⟨2, by omega⟩) (by simp) (by simp) h)
      · rfl

end NoTransvections

end Papers.arxiv_2209_02033
