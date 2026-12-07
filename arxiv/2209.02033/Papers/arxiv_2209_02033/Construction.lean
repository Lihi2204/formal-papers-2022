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
# The Graph Construction $\Gamma(\Lambda)$, Support Graphs, and Transvection Freedom

For any simple graph `Λ : SimpleGraph (Fin n)` with `3 ≤ n`, this module formalizes Wiedmer's
graph construction `gammaGraph Λ : SimpleGraph (GammaVertex n)` from `arXiv:2209.02033v2`
(Section 3) and establishes its combinatorial properties:

- `GammaVertex`, `instFintypeGammaVertex`, `card_gammaVertex`: the `2 * n + 6` vertices
  `a₁, a₂, b₁, b₂, v₁, ..., vₙ, c₁, ..., cₙ, d₁, d₂`.
- `gammaGraph`: the simple graph `Γ(Λ)` together with complete `@[simp]` adjacency lemmas on all
  constructor pairs.
- `connected_deletedStar_gammaGraph_nonV`, `compA`, `compR`, `deletedStarComponentSet_compA`,
  `compA_ne_compR`, `eq_compA_or_eq_compR`, `supportGraph_gammaGraph_v_adj_iff`,
  `isAcyclic_supportGraph_gammaGraph`: deleted-star component structure and acyclicity of every
  support graph `S_w^Γ`.
- `dayWadeGraphGammaEquiv`: explicit graph isomorphism `dayWadeGraph (gammaGraph Λ) ≃g Λ`.
- `no_transvections_gammaGraph`: absence of transvections (`lk(u) ⊆ st(w) → u = w`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_02033

open SimpleGraph SimpleGraph.RightAngledArtinGroup

section VertexAndGraph

/-- Vertex set of Wiedmer's graph `Γ(Λ)` associated to a graph `Λ` on `Fin n`.
Indices are `0`-based: `a 0, a 1` represent `a₁, a₂`, `b 0, b 1` represent `b₁, b₂`,
`d 0, d 1` represent `d₁, d₂`, `v i` represents `v_{i+1}`, and `c i` represents `c_{i+1}`. -/
inductive GammaVertex (n : ℕ) : Type
  /-- The auxiliary vertices `a₁, a₂`. -/
  | a (i : Fin 2)
  /-- The auxiliary vertices `b₁, b₂`. -/
  | b (i : Fin 2)
  /-- The vertices `v₁, ..., vₙ` of `Λ`. -/
  | v (i : Fin n)
  /-- The cycle-gadget vertices `c₁, ..., cₙ`. -/
  | c (i : Fin n)
  /-- The auxiliary vertices `d₁, d₂`. -/
  | d (i : Fin 2)
  deriving DecidableEq

/-- `GammaVertex n` is finite for every `n : ℕ`. -/
instance instFintypeGammaVertex (n : ℕ) : Fintype (GammaVertex n) :=
  Fintype.ofEquiv (Fin 2 ⊕ Fin 2 ⊕ Fin n ⊕ Fin n ⊕ Fin 2)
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

/-- `GammaVertex n` has cardinality `2 * n + 6`. -/
theorem card_gammaVertex (n : ℕ) : Fintype.card (GammaVertex n) = 2 * n + 6 := by
  let e : GammaVertex n ≃ Fin 2 ⊕ Fin 2 ⊕ Fin n ⊕ Fin n ⊕ Fin 2 :=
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

/-- Wiedmer's graph `Γ(Λ)` built from `Λ : SimpleGraph (Fin n)`. -/
def gammaGraph {n : ℕ} (Λ : SimpleGraph (Fin n)) : SimpleGraph (GammaVertex n) where
  Adj
    | .a k, .a l => k ≠ l
    | .a k, .b l => k = l
    | .b k, .a l => k = l
    | .b _, .v _ => True
    | .b k, .d l => k = l
    | .v _, .b _ => True
    | .v i, .v j => Λ.Adj i j
    | .v i, .c j => i = j ∨ i.1 = (j.1 + 1) % n
    | .v i, .d k => k = 0 ↔ i.1 = 0
    | .c j, .v i => i = j ∨ i.1 = (j.1 + 1) % n
    | .c _, .d _ => True
    | .d k, .b l => k = l
    | .d k, .v i => k = 0 ↔ i.1 = 0
    | .d _, .c _ => True
    | _, _ => False
  symm := ⟨by
    rintro (k | k | i | j | k) (l | l | i' | j' | l) h <;>
      first
      | exact h.symm
      | exact h⟩
  loopless := ⟨by
    rintro (k | k | i | j | k) h
    · exact h rfl
    · exact h
    · exact Λ.loopless.irrefl i h
    · exact h
    · exact h⟩

variable {n : ℕ} {Λ : SimpleGraph (Fin n)}

/-- Adjacency between `a`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_a_a (k l : Fin 2) :
    (gammaGraph Λ).Adj (.a k) (.a l) ↔ k ≠ l := Iff.rfl

/-- Adjacency between `a`- and `b`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_a_b (k l : Fin 2) :
    (gammaGraph Λ).Adj (.a k) (.b l) ↔ k = l := Iff.rfl

/-- No `a`-vertex is adjacent to a `v`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_a_v (k : Fin 2) (i : Fin n) :
    ¬ (gammaGraph Λ).Adj (.a k) (.v i) := id

/-- No `a`-vertex is adjacent to a `c`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_a_c (k : Fin 2) (j : Fin n) :
    ¬ (gammaGraph Λ).Adj (.a k) (.c j) := id

/-- No `a`-vertex is adjacent to a `d`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_a_d (k l : Fin 2) :
    ¬ (gammaGraph Λ).Adj (.a k) (.d l) := id

/-- Adjacency between `b`- and `a`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_b_a (k l : Fin 2) :
    (gammaGraph Λ).Adj (.b k) (.a l) ↔ k = l := Iff.rfl

/-- No two `b`-vertices are adjacent in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_b_b (k l : Fin 2) :
    ¬ (gammaGraph Λ).Adj (.b k) (.b l) := id

/-- Every `b`-vertex is adjacent to every `v`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_b_v (k : Fin 2) (i : Fin n) :
    (gammaGraph Λ).Adj (.b k) (.v i) := trivial

/-- No `b`-vertex is adjacent to a `c`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_b_c (k : Fin 2) (j : Fin n) :
    ¬ (gammaGraph Λ).Adj (.b k) (.c j) := id

/-- Adjacency between `b`- and `d`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_b_d (k l : Fin 2) :
    (gammaGraph Λ).Adj (.b k) (.d l) ↔ k = l := Iff.rfl

/-- No `v`-vertex is adjacent to an `a`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_v_a (i : Fin n) (k : Fin 2) :
    ¬ (gammaGraph Λ).Adj (.v i) (.a k) := id

/-- Every `v`-vertex is adjacent to every `b`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_v_b (i : Fin n) (k : Fin 2) :
    (gammaGraph Λ).Adj (.v i) (.b k) := trivial

/-- Adjacency between `v`-vertices in `gammaGraph Λ` matches `Λ`. -/
@[simp]
theorem gammaGraph_adj_v_v (i j : Fin n) :
    (gammaGraph Λ).Adj (.v i) (.v j) ↔ Λ.Adj i j := Iff.rfl

/-- Adjacency between `v`- and `c`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_v_c (i j : Fin n) :
    (gammaGraph Λ).Adj (.v i) (.c j) ↔ i = j ∨ i.1 = (j.1 + 1) % n := Iff.rfl

/-- Adjacency between `v`- and `d`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_v_d (i : Fin n) (k : Fin 2) :
    (gammaGraph Λ).Adj (.v i) (.d k) ↔ (k = 0 ↔ i.1 = 0) := Iff.rfl

/-- No `c`-vertex is adjacent to an `a`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_c_a (j : Fin n) (k : Fin 2) :
    ¬ (gammaGraph Λ).Adj (.c j) (.a k) := id

/-- No `c`-vertex is adjacent to a `b`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_c_b (j : Fin n) (k : Fin 2) :
    ¬ (gammaGraph Λ).Adj (.c j) (.b k) := id

/-- Adjacency between `c`- and `v`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_c_v (j i : Fin n) :
    (gammaGraph Λ).Adj (.c j) (.v i) ↔ i = j ∨ i.1 = (j.1 + 1) % n := Iff.rfl

/-- No two `c`-vertices are adjacent in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_c_c (i j : Fin n) :
    ¬ (gammaGraph Λ).Adj (.c i) (.c j) := id

/-- Every `c`-vertex is adjacent to every `d`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_c_d (j : Fin n) (k : Fin 2) :
    (gammaGraph Λ).Adj (.c j) (.d k) := trivial

/-- No `d`-vertex is adjacent to an `a`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_d_a (k l : Fin 2) :
    ¬ (gammaGraph Λ).Adj (.d k) (.a l) := id

/-- Adjacency between `d`- and `b`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_d_b (k l : Fin 2) :
    (gammaGraph Λ).Adj (.d k) (.b l) ↔ k = l := Iff.rfl

/-- Adjacency between `d`- and `v`-vertices in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_d_v (k : Fin 2) (i : Fin n) :
    (gammaGraph Λ).Adj (.d k) (.v i) ↔ (k = 0 ↔ i.1 = 0) := Iff.rfl

/-- Every `d`-vertex is adjacent to every `c`-vertex in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_d_c (k : Fin 2) (j : Fin n) :
    (gammaGraph Λ).Adj (.d k) (.c j) := trivial

/-- No two `d`-vertices are adjacent in `gammaGraph Λ`. -/
@[simp]
theorem gammaGraph_adj_d_d (k l : Fin 2) :
    ¬ (gammaGraph Λ).Adj (.d k) (.d l) := id

end VertexAndGraph

section CyclicHelpers

private def otherFin2 (k : Fin 2) : Fin 2 := ⟨1 - k.1, by omega⟩

private lemma otherFin2_ne (k : Fin 2) : otherFin2 k ≠ k := by
  fin_cases k <;> decide

private lemma ne_otherFin2 (k : Fin 2) : k ≠ otherFin2 k :=
  (otherFin2_ne k).symm

private lemma eq_or_eq_otherFin2 (k l : Fin 2) : l = k ∨ l = otherFin2 k := by
  fin_cases k <;> fin_cases l <;> decide

private def nextFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private def prevFin {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩

private lemma prevFin_nextFin {n : ℕ} (i : Fin n) : prevFin (nextFin i) = i := by
  apply Fin.ext
  dsimp [prevFin, nextFin]
  have hi := i.2
  by_cases h : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have : i.1 + 1 + n - 1 = i.1 + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self]
    have : 0 + n - 1 = i.1 := by omega
    rw [this, Nat.mod_eq_of_lt hi]

private lemma nextFin_prevFin {n : ℕ} (i : Fin n) : nextFin (prevFin i) = i := by
  apply Fin.ext
  dsimp [prevFin, nextFin]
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

private lemma eq_nextFin_iff {n : ℕ} (i j : Fin n) :
    i = nextFin j ↔ i.1 = (j.1 + 1) % n := Fin.ext_iff

private lemma eq_prevFin_iff {n : ℕ} (i j : Fin n) :
    j = prevFin i ↔ i.1 = (j.1 + 1) % n := by
  constructor
  · rintro rfl
    exact congrArg Fin.val (nextFin_prevFin i).symm
  · intro h
    have hi : i = nextFin j := Fin.ext h
    rw [hi, prevFin_nextFin]

private lemma nextFin_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : nextFin i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [nextFin] at hv
  have hi := i.2
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.1 + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

private lemma nextFin_nextFin_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextFin (nextFin i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [nextFin] at hv
  have hi := i.2
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv
  by_cases hlt : i.1 + 2 < n
  · rw [show i.1 + 1 + 1 = i.1 + 2 by omega, Nat.mod_eq_of_lt hlt] at hv; omega
  · have : i.1 + 1 + 1 = (i.1 + 2 - n) + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma prevFin_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : prevFin i ≠ i := by
  intro h
  exact nextFin_ne hn (prevFin i) (by rw [nextFin_prevFin, h])

private lemma prevFin_prevFin_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    prevFin (prevFin i) ≠ i := by
  intro h
  have := congrArg (fun x ↦ nextFin (nextFin x)) h
  rw [nextFin_prevFin, nextFin_prevFin] at this
  exact nextFin_nextFin_ne hn i this.symm

private lemma c_nextFin_notMem_closedStar_v {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) : GammaVertex.c (nextFin i) ∉ closedStar (gammaGraph Λ) (.v i) := by
  simp only [mem_closedStar_iff, reduceCtorEq, gammaGraph_adj_v_c, false_or, not_or]
  refine ⟨(nextFin_ne hn i).symm, ?_⟩
  rw [← eq_nextFin_iff]
  exact (nextFin_nextFin_ne hn i).symm

private lemma exists_c_adj_v_notMem_closedStar_v {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    {i k : Fin n} (hki : k ≠ i) :
    ∃ j : Fin n, (gammaGraph Λ).Adj (.v k) (.c j) ∧
      GammaVertex.c j ∉ closedStar (gammaGraph Λ) (.v i) := by
  by_cases hkp : k = prevFin i
  · refine ⟨prevFin k, ?_, ?_⟩
    · simp [← eq_prevFin_iff]
    · simp only [mem_closedStar_iff, reduceCtorEq, gammaGraph_adj_v_c, false_or, not_or]
      refine ⟨?_, ?_⟩
      · rw [hkp]; exact (prevFin_prevFin_ne hn i).symm
      · rw [← eq_prevFin_iff, hkp]
        intro h
        have := congrArg nextFin h
        rw [nextFin_prevFin, nextFin_prevFin] at this
        exact prevFin_ne hn i this
  · refine ⟨k, by simp, ?_⟩
    simp only [mem_closedStar_iff, reduceCtorEq, gammaGraph_adj_v_c, false_or, not_or]
    exact ⟨hki.symm, by rwa [← eq_prevFin_iff]⟩

private lemma exists_v_adj_c_notMem_closedStar_c {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    {j l : Fin n} (hlj : l ≠ j) :
    ∃ i : Fin n, (gammaGraph Λ).Adj (.c l) (.v i) ∧
      GammaVertex.v i ∉ closedStar (gammaGraph Λ) (.c j) := by
  by_cases hln : l = nextFin j
  · refine ⟨nextFin l, ?_, ?_⟩
    · simp [← eq_nextFin_iff]
    · simp only [mem_closedStar_iff, reduceCtorEq, gammaGraph_adj_c_v, false_or, not_or]
      refine ⟨?_, ?_⟩
      · rw [hln]; exact nextFin_nextFin_ne hn j
      · rw [← eq_nextFin_iff, hln]
        intro h
        have := congrArg prevFin h
        rw [prevFin_nextFin, prevFin_nextFin] at this
        exact nextFin_ne hn j this
  · refine ⟨l, by simp, ?_⟩
    simp only [mem_closedStar_iff, reduceCtorEq, gammaGraph_adj_c_v, false_or, not_or]
    exact ⟨hlj, by rwa [← eq_nextFin_iff]⟩

private def dOut {n : ℕ} (i : Fin n) : Fin 2 := if i.1 = 0 then 1 else 0

private lemma dOut_notMem_closedStar_v {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    GammaVertex.d (dOut i) ∉ closedStar (gammaGraph Λ) (.v i) := by
  simp only [mem_closedStar_iff, reduceCtorEq, gammaGraph_adj_v_d, false_or, dOut]
  split_ifs with h <;> simp [h]

private lemma a_notMem_closedStar_v {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) (k : Fin 2) :
    GammaVertex.a k ∉ closedStar (gammaGraph Λ) (.v i) := by
  simp

private lemma isAcyclic_of_all_eq_or_eq {V : Type*} (G : SimpleGraph V) (a b : V)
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

private lemma connected_of_reachable_base {V : Type*} {G : SimpleGraph V} (p : V)
    (h : ∀ x : V, G.Reachable x p) : G.Connected :=
  have : Nonempty V := ⟨p⟩
  ⟨fun x y ↦ (h x).trans (h y).symm⟩

private lemma reachable_deletedStar_step {V : Type*} {Γ : SimpleGraph V} {w u₁ u₂ : V}
    (hu₁ : u₁ ∉ closedStar Γ w) (hu₂ : u₂ ∉ closedStar Γ w) (hadj : Γ.Adj u₁ u₂) :
    (deletedStar Γ w).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ :=
  SimpleGraph.Adj.reachable hadj

/-- For every non-`v` vertex `w` of `gammaGraph Λ` (`3 ≤ n`), the deleted star `Γ - st(w)` is
connected. -/
theorem connected_deletedStar_gammaGraph_nonV {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    {w : GammaVertex n} (hw : ∀ i : Fin n, w ≠ .v i) :
    (deletedStar (gammaGraph Λ) w).Connected := by
  cases w with
  | a k =>
    have hd_out : GammaVertex.d (otherFin2 k) ∉ closedStar (gammaGraph Λ) (.a k) := by simp
    refine connected_of_reachable_base ⟨.d (otherFin2 k), hd_out⟩ fun ⟨x, hx⟩ ↦ ?_
    cases x with
    | a l =>
      exfalso; apply hx; simp only [mem_closedStar_iff, GammaVertex.a.injEq, gammaGraph_adj_a_a]
      exact (em' (l = k)).symm.imp id Ne.symm
    | b l =>
      have hlk : l = otherFin2 k := by
        rcases eq_or_eq_otherFin2 k l with h | h
        · exfalso; exact hx (by simp [h])
        · exact h
      subst hlk
      exact reachable_deletedStar_step hx hd_out (by simp)
    | v i =>
      have hc_out : GammaVertex.c i ∉ closedStar (gammaGraph Λ) (.a k) := by simp
      exact (reachable_deletedStar_step hx hc_out (by simp)).trans
        (reachable_deletedStar_step hc_out hd_out (by simp))
    | c j =>
      exact reachable_deletedStar_step hx hd_out (by simp)
    | d l =>
      have hc0_out : GammaVertex.c ⟨0, by omega⟩ ∉ closedStar (gammaGraph Λ) (.a k) := by simp
      exact (reachable_deletedStar_step hx hc0_out (by simp)).trans
        (reachable_deletedStar_step hc0_out hd_out (by simp))
  | b k =>
    have hd_out : GammaVertex.d (otherFin2 k) ∉ closedStar (gammaGraph Λ) (.b k) := by
      simp [ne_otherFin2]
    refine connected_of_reachable_base ⟨.d (otherFin2 k), hd_out⟩ fun ⟨x, hx⟩ ↦ ?_
    cases x with
    | a l =>
      have hlk : l = otherFin2 k := by
        rcases eq_or_eq_otherFin2 k l with h | h
        · exfalso; exact hx (by simp [h])
        · exact h
      subst hlk
      have hb_out : GammaVertex.b (otherFin2 k) ∉ closedStar (gammaGraph Λ) (.b k) := by
        simp [otherFin2_ne]
      exact (reachable_deletedStar_step hx hb_out (by simp)).trans
        (reachable_deletedStar_step hb_out hd_out (by simp))
    | b l =>
      have hlk : l = otherFin2 k := by
        rcases eq_or_eq_otherFin2 k l with h | h
        · exfalso; exact hx (by simp [h])
        · exact h
      subst hlk
      exact reachable_deletedStar_step hx hd_out (by simp)
    | v i =>
      exfalso; exact hx (by simp)
    | c j =>
      exact reachable_deletedStar_step hx hd_out (by simp)
    | d l =>
      have hlk : l = otherFin2 k := by
        rcases eq_or_eq_otherFin2 k l with h | h
        · exfalso; exact hx (by simp [h])
        · exact h
      subst hlk
      exact Reachable.refl _
  | v i => exact False.elim (hw i rfl)
  | c j =>
    have hb0_out : GammaVertex.b 0 ∉ closedStar (gammaGraph Λ) (.c j) := by simp
    have ha0_out : GammaVertex.a 0 ∉ closedStar (gammaGraph Λ) (.c j) := by simp
    have ha1_out : GammaVertex.a 1 ∉ closedStar (gammaGraph Λ) (.c j) := by simp
    refine connected_of_reachable_base ⟨.b 0, hb0_out⟩ fun ⟨x, hx⟩ ↦ ?_
    cases x with
    | a l =>
      fin_cases l
      · exact reachable_deletedStar_step hx hb0_out (by simp)
      · exact (reachable_deletedStar_step hx ha0_out (by simp)).trans
          (reachable_deletedStar_step ha0_out hb0_out (by simp))
    | b l =>
      fin_cases l
      · exact Reachable.refl _
      · exact (reachable_deletedStar_step hx ha1_out (by simp)).trans
          ((reachable_deletedStar_step ha1_out ha0_out (by simp)).trans
            (reachable_deletedStar_step ha0_out hb0_out (by simp)))
    | v i =>
      exact reachable_deletedStar_step hx hb0_out (by simp)
    | c l =>
      have hlj : l ≠ j := fun h ↦ hx (by simp [h])
      obtain ⟨i, hadj, hi_out⟩ := exists_v_adj_c_notMem_closedStar_c hn Λ hlj
      exact (reachable_deletedStar_step hx hi_out hadj).trans
        (reachable_deletedStar_step hi_out hb0_out (by simp))
    | d k =>
      exfalso; exact hx (by simp)
  | d k =>
    have hb_out : GammaVertex.b (otherFin2 k) ∉ closedStar (gammaGraph Λ) (.d k) := by
      simp [ne_otherFin2]
    refine connected_of_reachable_base ⟨.b (otherFin2 k), hb_out⟩ fun ⟨x, hx⟩ ↦ ?_
    cases x with
    | a l =>
      rcases eq_or_eq_otherFin2 k l with hlk | hlk
      · subst l
        have ha_out : GammaVertex.a (otherFin2 k) ∉ closedStar (gammaGraph Λ) (.d k) := by simp
        exact (reachable_deletedStar_step hx ha_out (by simp [ne_otherFin2])).trans
          (reachable_deletedStar_step ha_out hb_out (by simp))
      · subst l
        exact reachable_deletedStar_step hx hb_out (by simp)
    | b l =>
      have hlk : l = otherFin2 k := by
        rcases eq_or_eq_otherFin2 k l with h | h
        · exfalso; exact hx (by simp [h])
        · exact h
      subst l
      exact Reachable.refl _
    | v i =>
      exact reachable_deletedStar_step hx hb_out (by simp)
    | c j =>
      exfalso; exact hx (by simp)
    | d l =>
      have hlk : l = otherFin2 k := by
        rcases eq_or_eq_otherFin2 k l with h | h
        · exfalso; exact hx (by simp [h])
        · exact h
      subst l
      exact reachable_deletedStar_step hx hb_out (by simp)

/-- For every non-`v` vertex `w`, `supportGraphComponentCount (gammaGraph Λ) w = 1`. -/
theorem supportGraphComponentCount_gammaGraph_nonV {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) {w : GammaVertex n} (hw : ∀ i : Fin n, w ≠ .v i) :
    supportGraphComponentCount (gammaGraph Λ) w = 1 := by
  rw [supportGraphComponentCount_eq_one_iff]
  have hconn := connected_deletedStar_gammaGraph_nonV hn Λ hw
  obtain ⟨p⟩ := hconn.nonempty
  refine connected_of_reachable_base ((deletedStar (gammaGraph Λ) w).connectedComponentMk p)
    fun C ↦ ?_
  obtain ⟨x, hx⟩ := C.exists_rep
  have hEq : C = (deletedStar (gammaGraph Λ) w).connectedComponentMk p :=
    hx.symm.trans (ConnectedComponent.sound (hconn x p))
  exact hEq ▸ Reachable.refl _

/-- The `{a₁, a₂}` connected component of `deletedStar (gammaGraph Λ) (.v i)`. -/
def compA {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    (deletedStar (gammaGraph Λ) (.v i)).ConnectedComponent :=
  deletedStarComponent (gammaGraph Λ) (.v i) (a_notMem_closedStar_v Λ i 0)

/-- The remaining (non-`a`) connected component of `deletedStar (gammaGraph Λ) (.v i)`, containing
`d₂` when `i = 0` and `d₁` when `i ≠ 0`. -/
def compR {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    (deletedStar (gammaGraph Λ) (.v i)).ConnectedComponent :=
  deletedStarComponent (gammaGraph Λ) (.v i) (dOut_notMem_closedStar_v Λ i)

private lemma walk_stays_in_a {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n)
    {x y : ((closedStar (gammaGraph Λ) (.v i))ᶜ : Set (GammaVertex n))}
    (p : (deletedStar (gammaGraph Λ) (.v i)).Walk x y)
    (hx : x.1 = .a 0 ∨ x.1 = .a 1) : y.1 = .a 0 ∨ y.1 = .a 1 := by
  induction p with
  | nil => exact hx
  | @cons u v _ hadj _ ih =>
    apply ih
    have hu_adj : (gammaGraph Λ).Adj u.1 v.1 := hadj
    rcases hx with hu | hu <;> rw [hu] at hu_adj
    · cases hvv : v.1 with
      | a l => fin_cases l <;> simp
      | b l => exfalso; exact v.2 (by simp [hvv])
      | v _ => rw [hvv] at hu_adj; simp at hu_adj
      | c _ => rw [hvv] at hu_adj; simp at hu_adj
      | d _ => rw [hvv] at hu_adj; simp at hu_adj
    · cases hvv : v.1 with
      | a l => fin_cases l <;> simp
      | b l => exfalso; exact v.2 (by simp [hvv])
      | v _ => rw [hvv] at hu_adj; simp at hu_adj
      | c _ => rw [hvv] at hu_adj; simp at hu_adj
      | d _ => rw [hvv] at hu_adj; simp at hu_adj

/-- The vertex set of `compA Λ i` in `GammaVertex n` is `{.a 0, .a 1}`. -/
theorem deletedStarComponentSet_compA {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    deletedStarComponentSet (gammaGraph Λ) (.v i) (compA Λ i) = {.a 0, .a 1} := by
  ext x
  simp only [mem_deletedStarComponentSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hmk⟩
    have hreach : (deletedStar (gammaGraph Λ) (.v i)).Reachable
        ⟨.a 0, a_notMem_closedStar_v Λ i 0⟩ ⟨x, hx⟩ :=
      ConnectedComponent.exact hmk.symm
    obtain ⟨p⟩ := hreach
    exact walk_stays_in_a Λ i p (Or.inl rfl)
  · rintro (rfl | rfl)
    · exact ⟨a_notMem_closedStar_v Λ i 0, rfl⟩
    · refine ⟨a_notMem_closedStar_v Λ i 1, ConnectedComponent.sound ?_⟩
      exact reachable_deletedStar_step
        (a_notMem_closedStar_v Λ i 1) (a_notMem_closedStar_v Λ i 0) (by simp)

/-- The two components `compA Λ i` and `compR Λ i` are distinct. -/
theorem compA_ne_compR {n : ℕ} (Λ : SimpleGraph (Fin n)) (i : Fin n) :
    compA Λ i ≠ compR Λ i := by
  intro h
  have hd : GammaVertex.d (dOut i) ∈
      deletedStarComponentSet (gammaGraph Λ) (.v i) (compA Λ i) := by
    rw [h]; exact mem_deletedStarComponentSet_self _ _ _
  rw [deletedStarComponentSet_compA] at hd
  simp at hd

private lemma deletedStarComponent_eq_compR_of_not_a {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) (i : Fin n) {x : GammaVertex n}
    (hx : x ∉ closedStar (gammaGraph Λ) (.v i)) (hna : ∀ k : Fin 2, x ≠ .a k) :
    deletedStarComponent (gammaGraph Λ) (.v i) hx = compR Λ i := by
  apply ConnectedComponent.sound
  have hd_out := dOut_notMem_closedStar_v Λ i
  cases x with
  | a k => exact False.elim (hna k rfl)
  | b k => exfalso; exact hx (by simp)
  | v k =>
    have hki : k ≠ i := fun h ↦ hx (by simp [h])
    obtain ⟨j, hadj, hj_out⟩ := exists_c_adj_v_notMem_closedStar_v hn Λ hki
    exact (reachable_deletedStar_step hx hj_out hadj).trans
      (reachable_deletedStar_step hj_out hd_out (by simp))
  | c j =>
    exact reachable_deletedStar_step hx hd_out (by simp)
  | d k =>
    have hkd : k = dOut i := by
      simp only [mem_closedStar_iff, reduceCtorEq, gammaGraph_adj_v_d, false_or] at hx
      dsimp [dOut]
      fin_cases k <;> split_ifs with hi <;> simp_all
    subst hkd
    exact Reachable.refl _

/-- Every connected component of `deletedStar (gammaGraph Λ) (.v i)` is either `compA Λ i` or
`compR Λ i`. -/
theorem eq_compA_or_eq_compR {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) (i : Fin n)
    (C : (deletedStar (gammaGraph Λ) (.v i)).ConnectedComponent) :
    C = compA Λ i ∨ C = compR Λ i := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := C.exists_rep
  cases x with
  | a k =>
    left
    have hmem : GammaVertex.a k ∈
        deletedStarComponentSet (gammaGraph Λ) (.v i) (compA Λ i) := by
      rw [deletedStarComponentSet_compA]; fin_cases k <;> simp
    obtain ⟨_, hmk⟩ := hmem
    exact hmk
  | _ =>
    right
    exact deletedStarComponent_eq_compR_of_not_a hn Λ i hx (by intro k; simp)

private lemma notMem_a_pair_of_nonV {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    {w : GammaVertex n} (hw : ∀ i : Fin n, w ≠ .v i) :
    ∃ z : GammaVertex n, z ∉ closedStar (gammaGraph Λ) w ∧ z ≠ .a 0 ∧ z ≠ .a 1 := by
  cases w with
  | a k => exact ⟨.d 0, by simp, by simp, by simp⟩
  | b k => exact ⟨.c ⟨0, by omega⟩, by simp, by simp, by simp⟩
  | v i => exact False.elim (hw i rfl)
  | c j => exact ⟨.b 0, by simp, by simp, by simp⟩
  | d k => exact ⟨.b (otherFin2 k), by simp [ne_otherFin2], by simp, by simp⟩

/-- In the support graph of `v_i`, the two components `compA Λ i` and `compR Λ i` are adjacent iff
`v_i` has a non-neighbor `v_j` (`j ≠ i`) in `Λ`. -/
theorem supportGraph_gammaGraph_v_adj_iff {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) :
    (supportGraph (gammaGraph Λ) (.v i)).Adj (compA Λ i) (compR Λ i) ↔
      ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j := by
  rw [supportGraph_adj]
  constructor
  · rintro ⟨_, ⟨b, hbR, C, hC⟩ | ⟨a, haA, C, hC⟩⟩
    · by_cases hv : ∃ j : Fin n, b = .v j
      · rcases hv with ⟨j, rfl⟩
        have hnot : GammaVertex.v j ∉ closedStar (gammaGraph Λ) (.v i) := hbR.1
        simp only [mem_closedStar_iff, GammaVertex.v.injEq, gammaGraph_adj_v_v, not_or] at hnot
        exact ⟨j, hnot.1, hnot.2⟩
      · exfalso
        have hw : ∀ m : Fin n, b ≠ GammaVertex.v m := fun m h ↦ hv ⟨m, h⟩
        have hconn := connected_deletedStar_gammaGraph_nonV hn Λ hw
        obtain ⟨z, hz_out, hza0, hza1⟩ := notMem_a_pair_of_nonV hn Λ hw
        obtain ⟨y, hyC⟩ := C.exists_rep
        have hzC : z ∈ deletedStarComponentSet (gammaGraph Λ) b C :=
          ⟨hz_out, (ConnectedComponent.sound (hconn ⟨z, hz_out⟩ y)).trans hyC⟩
        rw [hC, deletedStarComponentSet_compA] at hzC
        simp [hza0, hza1] at hzC
    · exfalso
      rw [deletedStarComponentSet_compA] at haA
      have ha_eq : ∃ k : Fin 2, a = .a k := by
        rcases haA with rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      rcases ha_eq with ⟨k, rfl⟩
      have hw : ∀ m : Fin n, GammaVertex.a k ≠ GammaVertex.v m := by intro m; simp
      have hconn := connected_deletedStar_gammaGraph_nonV hn Λ hw
      obtain ⟨y, hyC⟩ := C.exists_rep
      have hb_out : GammaVertex.b (otherFin2 k) ∉ closedStar (gammaGraph Λ) (.a k) := by
        simp [ne_otherFin2]
      have hbC : GammaVertex.b (otherFin2 k) ∈ deletedStarComponentSet (gammaGraph Λ) (.a k) C :=
        ⟨hb_out, (ConnectedComponent.sound (hconn ⟨_, hb_out⟩ y)).trans hyC⟩
      rw [hC] at hbC
      exact hbC.1 (by simp)
  · rintro ⟨j, hji, hnadj⟩
    refine ⟨compA_ne_compR Λ i, Or.inl ?_⟩
    have hj_out : GammaVertex.v j ∉ closedStar (gammaGraph Λ) (.v i) := by
      simp [hji, hnadj]
    refine ⟨.v j, ⟨hj_out, deletedStarComponent_eq_compR_of_not_a hn Λ i hj_out (by simp)⟩,
      compA Λ j, ?_⟩
    rw [deletedStarComponentSet_compA, deletedStarComponentSet_compA]

/-- Every support graph `S_w^Γ` of `gammaGraph Λ` (`3 ≤ n`) is acyclic (a forest). -/
theorem isAcyclic_supportGraph_gammaGraph {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (w : GammaVertex n) : (supportGraph (gammaGraph Λ) w).IsAcyclic := by
  by_cases hv : ∃ i : Fin n, w = .v i
  · rcases hv with ⟨i, rfl⟩
    exact isAcyclic_of_all_eq_or_eq _ (compA Λ i) (compR Λ i) (eq_compA_or_eq_compR hn Λ i)
  · have hw : ∀ m : Fin n, w ≠ GammaVertex.v m := fun m h ↦ hv ⟨m, h⟩
    have hconn := connected_deletedStar_gammaGraph_nonV hn Λ hw
    obtain ⟨p⟩ := hconn.nonempty
    let C0 : (deletedStar (gammaGraph Λ) w).ConnectedComponent :=
      (deletedStar (gammaGraph Λ) w).connectedComponentMk p
    refine isAcyclic_of_all_eq_or_eq _ C0 C0 fun C ↦ Or.inl ?_
    obtain ⟨x, rfl⟩ := C.exists_rep
    exact ConnectedComponent.sound (hconn x p)

end DeletedStarsAndSupportGraphs

section DayWadeIsomorphism

private lemma supportGraph_edgeSet_isEmpty_nonV {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    {w : GammaVertex n} (hw : ∀ i : Fin n, w ≠ .v i)
    (e : (supportGraph (gammaGraph Λ) w).edgeSet) : False := by
  have hconn := connected_deletedStar_gammaGraph_nonV hn Λ hw
  rcases e with ⟨ed, hed⟩
  induction ed using Sym2.ind with
  | _ A B =>
    have hadj : (supportGraph (gammaGraph Λ) w).Adj A B := hed
    obtain ⟨x, rfl⟩ := A.exists_rep
    obtain ⟨y, rfl⟩ := B.exists_rep
    exact hadj.ne (ConnectedComponent.sound (hconn x y))

private lemma supportGraph_v_edge_eq {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) (i : Fin n)
    (e : (supportGraph (gammaGraph Λ) (.v i)).edgeSet) :
    e.1 = s(compA Λ i, compR Λ i) := by
  rcases e with ⟨ed, hed⟩
  induction ed using Sym2.ind with
  | _ A B =>
    have hadj : (supportGraph (gammaGraph Λ) (.v i)).Adj A B := hed
    rcases eq_compA_or_eq_compR hn Λ i A with rfl | rfl <;>
      rcases eq_compA_or_eq_compR hn Λ i B with rfl | rfl
    · exact False.elim (hadj.ne rfl)
    · rfl
    · exact Sym2.eq_swap
    · exact False.elim (hadj.ne rfl)

private lemma exists_nonNeighbor_of_edge_v {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) (e : (supportGraph (gammaGraph Λ) (.v i)).edgeSet) :
    ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j := by
  have he := supportGraph_v_edge_eq hn Λ i e
  have hadj : (supportGraph (gammaGraph Λ) (.v i)).Adj (compA Λ i) (compR Λ i) := by
    have hm : s(compA Λ i, compR Λ i) ∈ (supportGraph (gammaGraph Λ) (.v i)).edgeSet :=
      he ▸ e.2
    exact hm
  exact (supportGraph_gammaGraph_v_adj_iff hn Λ i).mp hadj

private lemma supportGraphComponentCount_v_of_exists_nonNeighbor {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) (i : Fin n) (h : ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j) :
    supportGraphComponentCount (gammaGraph Λ) (.v i) = 1 := by
  rw [supportGraphComponentCount_eq_one_iff]
  have hadj := (supportGraph_gammaGraph_v_adj_iff hn Λ i).mpr h
  refine connected_of_reachable_base (compA Λ i) fun C ↦ ?_
  rcases eq_compA_or_eq_compR hn Λ i C with rfl | rfl
  · exact Reachable.refl _
  · exact hadj.symm.reachable

private lemma supportGraphComponentCount_v_of_not_exists_nonNeighbor {n : ℕ} (hn : 3 ≤ n)
    (Λ : SimpleGraph (Fin n)) (i : Fin n) (h : ¬ ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j) :
    supportGraphComponentCount (gammaGraph Λ) (.v i) = 2 := by
  have hno_adj : ∀ A B : (deletedStar (gammaGraph Λ) (.v i)).ConnectedComponent,
      ¬ (supportGraph (gammaGraph Λ) (.v i)).Adj A B := by
    intro A B hadj
    rcases eq_compA_or_eq_compR hn Λ i A with rfl | rfl <;>
      rcases eq_compA_or_eq_compR hn Λ i B with rfl | rfl
    · exact hadj.ne rfl
    · exact h ((supportGraph_gammaGraph_v_adj_iff hn Λ i).mp hadj)
    · exact h ((supportGraph_gammaGraph_v_adj_iff hn Λ i).mp hadj.symm)
    · exact hadj.ne rfl
  have hreach_eq : ∀ A B, (supportGraph (gammaGraph Λ) (.v i)).Reachable A B → A = B := by
    intro A B hr
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons hadj _ => exact False.elim (hno_adj _ _ hadj)
  let G := supportGraph (gammaGraph Λ) (.v i)
  let f : Fin 2 → G.ConnectedComponent := fun k ↦
    G.connectedComponentMk (if k = 0 then compA Λ i else compR Λ i)
  have hf_bij : Function.Bijective f := by
    constructor
    · intro k l hkl
      have heq := hreach_eq _ _ (ConnectedComponent.exact hkl)
      fin_cases k <;> fin_cases l
      · rfl
      · exact False.elim (compA_ne_compR Λ i (by simpa using heq))
      · exact False.elim (compA_ne_compR Λ i (by simpa using heq.symm))
      · rfl
    · intro C
      obtain ⟨A, rfl⟩ := C.exists_rep
      rcases eq_compA_or_eq_compR hn Λ i A with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [supportGraphComponentCount_def, ← Nat.card_congr (Equiv.ofBijective f hf_bij),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private noncomputable def invDayWadeGamma {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) : DayWadeVertex (gammaGraph Λ) := by
  classical
  exact if h : ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j then
    .typeI (.v i)
      ⟨s(compA Λ i, compR Λ i),
        (supportGraph (gammaGraph Λ) (.v i)).mem_edgeSet.mpr
          ((supportGraph_gammaGraph_v_adj_iff hn Λ i).mpr h)⟩
  else
    .typeII (.v i)
      ⟨0, by rw [supportGraphComponentCount_v_of_not_exists_nonNeighbor hn Λ i h]; decide⟩

private def toDayWadeGamma {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    DayWadeVertex (gammaGraph Λ) → Fin n
  | .typeI (.v i) _ => i
  | .typeI (.a _) e => False.elim (supportGraph_edgeSet_isEmpty_nonV hn Λ (by simp) e)
  | .typeI (.b _) e => False.elim (supportGraph_edgeSet_isEmpty_nonV hn Λ (by simp) e)
  | .typeI (.c _) e => False.elim (supportGraph_edgeSet_isEmpty_nonV hn Λ (by simp) e)
  | .typeI (.d _) e => False.elim (supportGraph_edgeSet_isEmpty_nonV hn Λ (by simp) e)
  | .typeII (.v i) _ => i
  | .typeII (.a _) k =>
    Fin.elim0 (by rwa [supportGraphComponentCount_gammaGraph_nonV hn Λ (by simp)] at k)
  | .typeII (.b _) k =>
    Fin.elim0 (by rwa [supportGraphComponentCount_gammaGraph_nonV hn Λ (by simp)] at k)
  | .typeII (.c _) k =>
    Fin.elim0 (by rwa [supportGraphComponentCount_gammaGraph_nonV hn Λ (by simp)] at k)
  | .typeII (.d _) k =>
    Fin.elim0 (by rwa [supportGraphComponentCount_gammaGraph_nonV hn Λ (by simp)] at k)

private lemma left_inv_dayWadeGamma {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (x : DayWadeVertex (gammaGraph Λ)) :
    invDayWadeGamma hn Λ (toDayWadeGamma hn Λ x) = x := by
  classical
  cases x with
  | typeI w e =>
    cases w with
    | v i =>
      dsimp only [toDayWadeGamma, invDayWadeGamma]
      have h := exists_nonNeighbor_of_edge_v hn Λ i e
      split_ifs
      congr 1
      exact Subtype.ext (supportGraph_v_edge_eq hn Λ i e).symm
    | a _ => exact False.elim (supportGraph_edgeSet_isEmpty_nonV hn Λ (by simp) e)
    | b _ => exact False.elim (supportGraph_edgeSet_isEmpty_nonV hn Λ (by simp) e)
    | c _ => exact False.elim (supportGraph_edgeSet_isEmpty_nonV hn Λ (by simp) e)
    | d _ => exact False.elim (supportGraph_edgeSet_isEmpty_nonV hn Λ (by simp) e)
  | typeII w k =>
    cases w with
    | v i =>
      dsimp only [toDayWadeGamma, invDayWadeGamma]
      have h : ¬ ∃ j : Fin n, j ≠ i ∧ ¬ Λ.Adj i j := by
        intro hex
        have h1 := supportGraphComponentCount_v_of_exists_nonNeighbor hn Λ i hex
        have hk := k.2
        omega
      split_ifs
      congr 1
      apply Fin.ext
      have h2 := supportGraphComponentCount_v_of_not_exists_nonNeighbor hn Λ i h
      have hk := k.2
      omega
    | a _ =>
      exact Fin.elim0 (by rwa [supportGraphComponentCount_gammaGraph_nonV hn Λ (by simp)] at k)
    | b _ =>
      exact Fin.elim0 (by rwa [supportGraphComponentCount_gammaGraph_nonV hn Λ (by simp)] at k)
    | c _ =>
      exact Fin.elim0 (by rwa [supportGraphComponentCount_gammaGraph_nonV hn Λ (by simp)] at k)
    | d _ =>
      exact Fin.elim0 (by rwa [supportGraphComponentCount_gammaGraph_nonV hn Λ (by simp)] at k)

private lemma right_inv_dayWadeGamma {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i : Fin n) : toDayWadeGamma hn Λ (invDayWadeGamma hn Λ i) = i := by
  classical
  dsimp only [invDayWadeGamma]
  split_ifs <;> rfl

private lemma invDayWadeGamma_adj_iff {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n))
    (i j : Fin n) :
    (dayWadeGraph (gammaGraph Λ)).Adj (invDayWadeGamma hn Λ i) (invDayWadeGamma hn Λ j) ↔
      Λ.Adj i j := by
  classical
  by_cases hij : i = j
  · subst hij; simp
  have hne : invDayWadeGamma hn Λ i ≠ invDayWadeGamma hn Λ j := fun h ↦
    hij (by simpa [right_inv_dayWadeGamma] using congrArg (toDayWadeGamma hn Λ) h)
  constructor
  · intro hadj
    by_contra hnadj
    have hi : ∃ k : Fin n, k ≠ i ∧ ¬ Λ.Adj i k := ⟨j, Ne.symm hij, hnadj⟩
    have hj : ∃ k : Fin n, k ≠ j ∧ ¬ Λ.Adj j k :=
      ⟨i, hij, fun h ↦ hnadj h.symm⟩
    dsimp only [invDayWadeGamma] at hadj
    split_ifs at hadj
    rw [dayWadeGraph_adj_typeI_typeI] at hadj
    apply hadj.2
    have hvw : (GammaVertex.v i : GammaVertex n) ≠ .v j := by simp [hij]
    have hgnadj : ¬ (gammaGraph Λ).Adj (.v i) (.v j) := by simpa using hnadj
    have hL_eq : deletedStarComponentSet (gammaGraph Λ) (.v i) (compA Λ i) =
        deletedStarComponentSet (gammaGraph Λ) (.v j) (compA Λ j) := by
      rw [deletedStarComponentSet_compA, deletedStarComponentSet_compA]
    have hsil : IsSILPair (gammaGraph Λ) (.v i) (.v j) :=
      isSILPair_iff_exists_common_deletedStarComponentSet.mpr
        ⟨hvw, hgnadj, compA Λ i, compA Λ j, hL_eq⟩
    refine ⟨hvw, hgnadj, hsil, compA Λ i, compA Λ j, hL_eq, ?_, ?_⟩
    · have hj_comp :
          deletedStarComponent (gammaGraph Λ) (.v i)
            (fun h ↦ (mem_closedStar_iff.mp h).elim hvw.symm hgnadj) = compR Λ i :=
        deletedStarComponent_eq_compR_of_not_a hn Λ i _ (by simp)
      rw [hj_comp]
      exact Sym2.eq_swap
    · have hi_comp :
          deletedStarComponent (gammaGraph Λ) (.v j)
            (fun h ↦ (mem_closedStar_iff.mp h).elim hvw (fun ha ↦ hgnadj ha.symm)) =
              compR Λ j :=
        deletedStarComponent_eq_compR_of_not_a hn Λ j _ (by simp)
      rw [hi_comp]
      exact Sym2.eq_swap
  · intro hadj
    dsimp only [invDayWadeGamma] at hne ⊢
    split_ifs at hne ⊢ with hi hj hj
    · rw [dayWadeGraph_adj_typeI_typeI]
      refine ⟨hne, fun hobs ↦ ?_⟩
      rcases hobs with ⟨_, hgnadj, _⟩
      exact hgnadj hadj
    · exact dayWadeGraph_adj_typeII_right.mpr hne
    · exact dayWadeGraph_adj_typeII_left.mpr hne
    · exact dayWadeGraph_adj_typeII_left.mpr hne

/-- Explicit Day--Wade graph isomorphism `dayWadeGraph (gammaGraph Λ) ≃g Λ` for `3 ≤ n`. -/
noncomputable def dayWadeGraphGammaEquiv {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    dayWadeGraph (gammaGraph Λ) ≃g Λ :=
  SimpleGraph.Iso.symm
    { toFun := invDayWadeGamma hn Λ
      invFun := toDayWadeGamma hn Λ
      left_inv := right_inv_dayWadeGamma hn Λ
      right_inv := left_inv_dayWadeGamma hn Λ
      map_rel_iff' := invDayWadeGamma_adj_iff hn Λ _ _ }

end DayWadeIsomorphism

section NoTransvections

private lemma not_subset_of_witness {n : ℕ} {Λ : SimpleGraph (Fin n)} {u w : GammaVertex n}
    (z : GammaVertex n) (hzu : (gammaGraph Λ).Adj u z)
    (hzw : z ∉ closedStar (gammaGraph Λ) w)
    (h : (gammaGraph Λ).neighborSet u ⊆ closedStar (gammaGraph Λ) w) : False :=
  hzw (h hzu)

/-- `gammaGraph Λ` (`3 ≤ n`) has no transvections: `lk(u) ⊆ st(w)` implies `u = w`. -/
theorem no_transvections_gammaGraph {n : ℕ} (hn : 3 ≤ n) (Λ : SimpleGraph (Fin n)) :
    ∀ u w : GammaVertex n,
      (gammaGraph Λ).neighborSet u ⊆ closedStar (gammaGraph Λ) w → u = w := by
  intro u w h
  cases u with
  | a k =>
    cases w with
    | a l =>
      by_contra hne
      have hlk : l = otherFin2 k := by
        rcases eq_or_eq_otherFin2 k l with h' | h'
        · exact False.elim (hne (by rw [h']))
        · exact h'
      subst l
      exact not_subset_of_witness (.b k) (by simp) (by simp [otherFin2_ne]) h
    | b l =>
      rcases eq_or_eq_otherFin2 k l with hlk | hlk
      · subst l
        exact False.elim (not_subset_of_witness (.a (otherFin2 k))
          (by simp [ne_otherFin2]) (by simp [ne_otherFin2]) h)
      · subst l
        exact False.elim (not_subset_of_witness (.b k) (by simp) (by simp [ne_otherFin2]) h)
    | v i =>
      exact False.elim (not_subset_of_witness (.a (otherFin2 k))
        (by simp [ne_otherFin2]) (by simp) h)
    | c j =>
      exact False.elim (not_subset_of_witness (.a (otherFin2 k))
        (by simp [ne_otherFin2]) (by simp) h)
    | d l =>
      exact False.elim (not_subset_of_witness (.a (otherFin2 k))
        (by simp [ne_otherFin2]) (by simp) h)
  | b k =>
    cases w with
    | a l =>
      exact False.elim (not_subset_of_witness (.d k) (by simp) (by simp) h)
    | b l =>
      by_contra hne
      have hlk : l = otherFin2 k := by
        rcases eq_or_eq_otherFin2 k l with h' | h'
        · exact False.elim (hne (by rw [h']))
        · exact h'
      subst hlk
      exact not_subset_of_witness (.d k) (by simp) (by simp [otherFin2_ne]) h
    | v i =>
      exact False.elim (not_subset_of_witness (.a k) (by simp) (by simp) h)
    | c j =>
      exact False.elim (not_subset_of_witness (.a k) (by simp) (by simp) h)
    | d l =>
      exact False.elim (not_subset_of_witness (.a k) (by simp) (by simp) h)
  | v i =>
    cases w with
    | a l =>
      exact False.elim (not_subset_of_witness (.b (otherFin2 l))
        (by simp) (by simp [ne_otherFin2]) h)
    | b l =>
      exact False.elim (not_subset_of_witness (.b (otherFin2 l))
        (by simp) (by simp [otherFin2_ne]) h)
    | v l =>
      by_contra hne
      have hil : i ≠ l := fun heq ↦ hne (congrArg GammaVertex.v heq)
      obtain ⟨j, hadj, hj_out⟩ := exists_c_adj_v_notMem_closedStar_v hn Λ hil
      exact not_subset_of_witness (.c j) hadj hj_out h
    | c j =>
      exact False.elim (not_subset_of_witness (.b 0) (by simp) (by simp) h)
    | d l =>
      exact False.elim (not_subset_of_witness (.b (otherFin2 l))
        (by simp) (by simp [ne_otherFin2]) h)
  | c i =>
    cases w with
    | a l =>
      exact False.elim (not_subset_of_witness (.d 0) (by simp) (by simp) h)
    | b l =>
      exact False.elim (not_subset_of_witness (.d (otherFin2 l))
        (by simp) (by simp [ne_otherFin2]) h)
    | v l =>
      exact False.elim (not_subset_of_witness (.d (dOut l))
        (by simp) (dOut_notMem_closedStar_v Λ l) h)
    | c j =>
      by_contra hne
      have hij : i ≠ j := fun heq ↦ hne (congrArg GammaVertex.c heq)
      obtain ⟨m, hadj, hm_out⟩ := exists_v_adj_c_notMem_closedStar_c hn Λ hij
      exact not_subset_of_witness (.v m) hadj hm_out h
    | d l =>
      exact False.elim (not_subset_of_witness (.d (otherFin2 l))
        (by simp) (by simp [otherFin2_ne]) h)
  | d k =>
    cases w with
    | a l =>
      exact False.elim (not_subset_of_witness (.c ⟨0, by omega⟩) (by simp) (by simp) h)
    | b l =>
      exact False.elim (not_subset_of_witness (.c ⟨0, by omega⟩) (by simp) (by simp) h)
    | v i =>
      exact False.elim (not_subset_of_witness (.c (nextFin i))
        (by simp) (c_nextFin_notMem_closedStar_v hn Λ i) h)
    | c j =>
      exact False.elim (not_subset_of_witness (.b k) (by simp) (by simp) h)
    | d l =>
      by_contra hne
      fin_cases k <;> fin_cases l
      · exact hne rfl
      · exact not_subset_of_witness (.v ⟨0, by omega⟩) (by simp) (by simp) h
      · exact not_subset_of_witness (.v ⟨1, by omega⟩) (by simp) (by simp) h
      · exact hne rfl

end NoTransvections

end Papers.arxiv_2209_02033
