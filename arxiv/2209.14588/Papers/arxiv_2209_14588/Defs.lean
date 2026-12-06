module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Yetgin, Uğur Odabaşı, Sibel Özkan,
   "On the Directed Hamilton-Waterloo Problem with Two Cycle Sizes", arXiv:2209.14588 (v1),
   https://arxiv.org/abs/2209.14588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedOberwolfach
public import PaperLib.Combinatorics.Digraph.Cayley
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Definitions and Preliminary Results for `arXiv:2209.14588v1`

This module formalizes Section 1 (*Introduction*) and Section 2 (*Preliminary Results*) of
Fatih Yetgin, Uğur Odabaşı, and Sibel Özkan, *On the Directed Hamilton-Waterloo Problem with Two
Cycle Sizes* (`arXiv:2209.14588v1`), on canonical `SimpleGraph` and `Digraph` carriers:

1. **Host graphs, equipartite blow-ups, additive Cayley digraphs, and $\Gamma_m$**:
   - `completeSymmDigraph v`: the complete symmetric digraph $K_v^*$ on `Fin v`.
   - `completeEquipartiteSymmDigraph x y`: the complete symmetric equipartite digraph $K_{(x:y)}^*$
     with $y$ parts of size $x$ on `Fin y × Fin x`.
   - `spouseAvoidingGraph v` and `undirectedHostGraph v`: the undirected Oberwolfach /
     Hamilton-Waterloo host graph ($K_v$ for odd $v$ and $K_v - I$ for even $v$).
   - `addCayleyDigraph A S`: the additive Cayley digraph $\overrightarrow{X}(A; S)$ with arcs
     $y - x \in S$, pulled back from
     `Digraph.cayley (Multiplicative A) (Multiplicative.ofAdd '' S)`.
   - `gammaDigraph m`: the auxiliary digraph $\Gamma_m = (\overrightarrow{C}_m \wr \overline{K}_2)
     \oplus m K_2^*$ (`main.tex:213`) together with its Cayley representations over
     `ZMod 2 × ZMod m` (`wreathCycleIsoAddCayley`, `gammaDigraphIsoAddCayley`).
2. **Problem predicates and target cycle-pair sets**:
   - `HasDirectedOP m k`: existence of a solution to $\mathrm{OP}^*(m^k)$.
   - `HasUndirectedHWP v m r n s`: existence of a solution to $\mathrm{HWP}(v; m^r, n^s)$.
   - `HasDirectedHWP v m r n s`: existence of a solution to $\mathrm{HWP}^*(v; m^r, n^s)$, with
     symmetry and boundary reductions from $\mathrm{OP}^*$.
   - `evenCyclePairs` and `oddCyclePairs`: the six even cycle pairs and three odd cycle pairs
     solved in `arXiv:2209.14588v1`.
3. **Section 1 and Section 2 results (`main.tex:100–155`)**:
   - Theorem 1.1 (`thm_1_1_directed_oberwolfach`, with the sharp `(m, k) ≠ (4, 1)` repair and
     counterexample `not_hasDirectedOP_four_one`),
   - Lemma 1.2 (`lem_1_2_necessary`, `lem_1_2_necessary_sub`),
   - Observation 2.1 (`obs_2_1_directed_of_undirected`),
   - Lemma 2.2 (`lem_2_2_toDigraph_hasHFactorization`),
   - Lemma 2.3 (`lem_2_3_bipartite_even_cycle_decomposition`,
     `lem_2_3_bipartite_even_cycle_factorization`),
   - Theorem 2.4 (`thm_2_4_liu_equipartite`).
-/

public section

open Finset Function

namespace Papers.arxiv_2209_14588

/-! ### 1. Host Digraphs, Host Graphs, Additive Cayley Digraphs, and $\Gamma_m$ -/

/-- The complete symmetric digraph $K_v^*$ of order `v` (`main.tex:82–83`), defined as the
bidirected digraph of `(⊤ : SimpleGraph (Fin v))`. -/
def completeSymmDigraph (v : ℕ) : Digraph (Fin v) :=
  (⊤ : SimpleGraph (Fin v)).toDigraph

/-- Definitional unfolding of `completeSymmDigraph`. -/
lemma completeSymmDigraph_def (v : ℕ) :
    completeSymmDigraph v = (⊤ : SimpleGraph (Fin v)).toDigraph := by
  rfl

/-- Two vertices in $K_v^*$ are adjacent if and only if they are distinct. -/
@[simp, grind =]
theorem completeSymmDigraph_adj (v : ℕ) (x y : Fin v) :
    (completeSymmDigraph v).Adj x y ↔ x ≠ y := by
  simp [completeSymmDigraph_def]

/-- Every vertex in $K_v^*$ (`1 ≤ v`) has outdegree `v - 1`. -/
theorem outDegree_completeSymmDigraph {v : ℕ} (hv : 1 ≤ v) (x : Fin v) :
    (completeSymmDigraph v).outDegree x = v - 1 := by
  classical
  rw [Digraph.outDegree_def]
  have hset : (completeSymmDigraph v).outNeighborSet x = ({x} : Set (Fin v))ᶜ := by
    ext y
    simp [Digraph.mem_outNeighborSet_iff, eq_comm]
  rw [hset, Set.ncard_eq_toFinset_card']
  have hfin : (({x} : Set (Fin v))ᶜ).toFinset = ({x} : Finset (Fin v))ᶜ := by
    ext y
    simp
  rw [hfin]
  have htot := Finset.card_add_card_compl ({x} : Finset (Fin v))
  rw [Finset.card_singleton, Fintype.card_fin] at htot
  have hv' : (v - 1) + 1 = v := Nat.sub_add_cancel hv
  omega

/-- The complete symmetric equipartite digraph $K_{(x:y)}^*$ with `y` parts of size `x`
(`main.tex:83`), defined as the bidirected digraph of `SimpleGraph.completeEquipartiteGraph y x`. -/
def completeEquipartiteSymmDigraph (x y : ℕ) : Digraph (Fin y × Fin x) :=
  (SimpleGraph.completeEquipartiteGraph y x).toDigraph

/-- Definitional unfolding of `completeEquipartiteSymmDigraph`. -/
lemma completeEquipartiteSymmDigraph_def (x y : ℕ) :
    completeEquipartiteSymmDigraph x y = (SimpleGraph.completeEquipartiteGraph y x).toDigraph := by
  rfl

/-- Two vertices in $K_{(x:y)}^*$ are adjacent if and only if they lie in distinct parts. -/
@[simp, grind =]
theorem completeEquipartiteSymmDigraph_adj (x y : ℕ) (p q : Fin y × Fin x) :
    (completeEquipartiteSymmDigraph x y).Adj p q ↔ p.1 ≠ q.1 := by
  simp [completeEquipartiteSymmDigraph_def]

/-- Blowing up $K_y^*$ by the edgeless digraph $\overline{K}_x$ yields $K_{(x:y)}^*$
(`main.tex:126`). -/
theorem top_lexProd_bot_eq_completeEquipartiteSymmDigraph (y x : ℕ) :
    (completeSymmDigraph y).lexProd (⊥ : Digraph (Fin x)) =
      completeEquipartiteSymmDigraph x y := by
  rw [completeSymmDigraph_def, completeEquipartiteSymmDigraph_def]
  exact Digraph.top_toDigraph_lexProd_bot_eq_completeEquipartite y x

/-- The spouse-avoiding graph $K_v - I$ on `Fin v` (`main.tex:69`), obtained by removing the edges
between paired vertices `{2q, 2q + 1}` sharing the same quotient `i.val / 2`. -/
def spouseAvoidingGraph (v : ℕ) : SimpleGraph (Fin v) where
  Adj i j := i ≠ j ∧ i.val / 2 ≠ j.val / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `spouseAvoidingGraph`. -/
lemma spouseAvoidingGraph_def (v : ℕ) (i j : Fin v) :
    (spouseAvoidingGraph v).Adj i j = (i ≠ j ∧ i.val / 2 ≠ j.val / 2) := by
  rfl

/-- Adjacency characterization in `spouseAvoidingGraph`. -/
@[simp, grind =]
theorem spouseAvoidingGraph_adj (v : ℕ) (i j : Fin v) :
    (spouseAvoidingGraph v).Adj i j ↔ i ≠ j ∧ i.val / 2 ≠ j.val / 2 := by
  rfl

/-- The undirected Oberwolfach / Hamilton-Waterloo host graph on `Fin v` (`main.tex:69`):
the complete graph $K_v$ (`⊤`) when `v` is odd, and the spouse-avoiding graph $K_v - I$
(`spouseAvoidingGraph v`) when `v` is even. -/
def undirectedHostGraph (v : ℕ) : SimpleGraph (Fin v) :=
  if v % 2 = 1 then ⊤ else spouseAvoidingGraph v

/-- Definitional unfolding of `undirectedHostGraph`. -/
lemma undirectedHostGraph_def (v : ℕ) :
    undirectedHostGraph v = if v % 2 = 1 then ⊤ else spouseAvoidingGraph v := by
  rfl

/-- For odd `v`, the undirected host graph is `(⊤ : SimpleGraph (Fin v))` ($K_v$). -/
theorem undirectedHostGraph_of_odd {v : ℕ} (hv : Odd v) :
    undirectedHostGraph v = ⊤ := by
  rcases hv with ⟨k, rfl⟩
  rw [undirectedHostGraph_def, ite_eq_left_iff]
  intro hmod
  omega

/-- For even `v`, the undirected host graph is `spouseAvoidingGraph v` ($K_v - I$). -/
theorem undirectedHostGraph_of_even {v : ℕ} (hv : Even v) :
    undirectedHostGraph v = spouseAvoidingGraph v := by
  rcases hv with ⟨k, rfl⟩
  rw [undirectedHostGraph_def, ite_eq_right_iff]
  intro hmod
  omega

/-- The additive Cayley digraph $\overrightarrow{X}(A; S)$ on an additive commutative group `A`
with connection set `S : Set A` (`main.tex:131`), defined by pulling back
`Digraph.cayley (Multiplicative A) (Multiplicative.ofAdd '' S)` along `Multiplicative.toAdd` so
that `(x, y)` is an arc whenever `y - x ∈ S`. -/
def addCayleyDigraph (A : Type*) [AddCommGroup A] (S : Set A) : Digraph A :=
  (Digraph.cayley (Multiplicative A) (Multiplicative.ofAdd '' S)).mapEquiv Multiplicative.toAdd

/-- Definitional unfolding of `addCayleyDigraph`. -/
lemma addCayleyDigraph_def (A : Type*) [AddCommGroup A] (S : Set A) :
    addCayleyDigraph A S =
      (Digraph.cayley (Multiplicative A) (Multiplicative.ofAdd '' S)).mapEquiv
        Multiplicative.toAdd := by
  rfl

/-- Adjacency characterization in `addCayleyDigraph`: `(x, y)` is a directed arc if and only if
`y - x ∈ S` (`main.tex:131`). -/
@[simp, grind =]
theorem addCayleyDigraph_adj (A : Type*) [AddCommGroup A] (S : Set A) (x y : A) :
    (addCayleyDigraph A S).Adj x y ↔ y - x ∈ S := by
  rw [addCayleyDigraph_def, Digraph.mapEquiv_adj, Digraph.cayley_adj]
  change (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y ∈ Multiplicative.ofAdd '' S ↔
    y - x ∈ S
  rw [← ofAdd_neg, ← ofAdd_add, Set.mem_image_equiv]
  change -x + y ∈ S ↔ y - x ∈ S
  rw [sub_eq_neg_add]

/-- Canonical digraph isomorphism between `addCayleyDigraph A S` and the multiplicative Cayley
digraph `Digraph.cayley (Multiplicative A) (Multiplicative.ofAdd '' S)`. -/
def addCayleyDigraphIsoCayley (A : Type*) [AddCommGroup A] (S : Set A) :
    (addCayleyDigraph A S).Iso
      (Digraph.cayley (Multiplicative A) (Multiplicative.ofAdd '' S)) :=
  ((Digraph.cayley (Multiplicative A) (Multiplicative.ofAdd '' S)).isoMapEquiv
    Multiplicative.toAdd).symm

@[simp]
theorem addCayleyDigraphIsoCayley_apply (A : Type*) [AddCommGroup A] (S : Set A) (x : A) :
    addCayleyDigraphIsoCayley A S x = Multiplicative.ofAdd x := by
  rfl

@[simp]
theorem addCayleyDigraphIsoCayley_symm_apply (A : Type*) [AddCommGroup A] (S : Set A)
    (g : Multiplicative A) :
    (addCayleyDigraphIsoCayley A S).symm g = Multiplicative.toAdd g := by
  rfl

/-- The auxiliary digraph $\Gamma_m = (\overrightarrow{C}_m \wr \overline{K}_2) \oplus m K_2^*$
on `Fin m × Fin 2` (`main.tex:213`). -/
def gammaDigraph (m : ℕ) : Digraph (Fin m × Fin 2) :=
  (Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2)) ⊔
    Digraph.disjointCopies (Fin m) (completeSymmDigraph 2)

/-- Definitional unfolding of `gammaDigraph`. -/
lemma gammaDigraph_def (m : ℕ) :
    gammaDigraph m =
      (Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2)) ⊔
        Digraph.disjointCopies (Fin m) (completeSymmDigraph 2) := by
  rfl

/-- Adjacency in $\Gamma_m$: an arc goes from `(i₁, b₁)` to `(i₂, b₂)` if and only if either
`(i₁ + 1) % m = i₂` (cross-fiber cycle step) or `i₁ = i₂ ∧ b₁ ≠ b₂` (intra-fiber $K_2^*$ arc). -/
@[simp, grind =]
theorem gammaDigraph_adj (m : ℕ) (p q : Fin m × Fin 2) :
    (gammaDigraph m).Adj p q ↔ (p.1.val + 1) % m = q.1.val ∨ (p.1 = q.1 ∧ p.2 ≠ q.2) := by
  simp [gammaDigraph_def, Digraph.lexProd_adj, Digraph.disjointCopies_adj]

/-- For `2 ≤ m`, the two summands `(Digraph.directedCycle m).lexProd ⊥` and
`Digraph.disjointCopies (Fin m) (completeSymmDigraph 2)` form an arc decomposition of
`gammaDigraph m` (`main.tex:213`). -/
theorem isArcDecomposition_gammaDigraph {m : ℕ} (hm : 2 ≤ m) :
    (gammaDigraph m).IsArcDecomposition
      (Bool.rec ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2)))
        (Digraph.disjointCopies (Fin m) (completeSymmDigraph 2))) := by
  refine Digraph.isArcDecomposition_iff.mpr ⟨fun b₁ b₂ hb ↦ ?_, ?_⟩
  · dsimp only
    rw [disjoint_iff]
    ext ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    simp only [Digraph.inf_adj, Digraph.bot_adj, iff_false, not_and]
    intro h₁ h₂
    have hdisj : ∀ {x y : Fin m}, (Digraph.directedCycle m).Adj x y → x = y → False := by
      intro x y hxy hEq
      subst hEq
      exact (Digraph.isLoopless_directedCycle hm).not_adj_self x hxy
    cases b₁ <;> cases b₂
    · exact hb rfl
    · simp only [Digraph.lexProd_adj, Digraph.bot_adj, and_false, or_false] at h₁
      simp only [Digraph.disjointCopies_adj] at h₂
      exact hdisj h₁ h₂.1
    · simp only [Digraph.disjointCopies_adj] at h₁
      simp only [Digraph.lexProd_adj, Digraph.bot_adj, and_false, or_false] at h₂
      exact hdisj h₂ h₁.1
    · exact hb rfl
  · ext p q
    simp [gammaDigraph_def, Digraph.iSup_adj, Bool.exists_bool, or_comm]

private def prodFinEquivZMod {m : ℕ} (hm : 2 ≤ m) : Fin m × Fin 2 ≃ ZMod 2 × ZMod m :=
  have : NeZero m := ⟨by omega⟩
  { toFun := fun p ↦ ((p.2.val : ZMod 2), (p.1.val : ZMod m))
    invFun := fun q ↦ (⟨q.2.val, ZMod.val_lt q.2⟩, ⟨q.1.val, ZMod.val_lt q.1⟩)
    left_inv := fun ⟨i, b⟩ ↦ by
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
      · dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
      · dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt b.isLt]
    right_inv := fun ⟨x, y⟩ ↦ by
      dsimp
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] }

private lemma directedCycle_adj_iff_zmod_sub {m : ℕ} (hm : 2 ≤ m) (i₁ i₂ : Fin m) :
    (Digraph.directedCycle m).Adj i₁ i₂ ↔ (i₂.val : ZMod m) - (i₁.val : ZMod m) = 1 := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨hm⟩
  rw [Digraph.directedCycle_adj, sub_eq_iff_eq_add']
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply ZMod.val_injective m
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt i₂.isLt, ZMod.val_natCast,
      Nat.mod_eq_of_lt i₁.isLt, ZMod.val_one, h]
  · have hEq := congrArg ZMod.val h
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt i₂.isLt, ZMod.val_natCast,
      Nat.mod_eq_of_lt i₁.isLt, ZMod.val_one] at hEq
    exact hEq.symm

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_natCast_sub_eq_one_iff (b₁ b₂ : Fin 2) :
    (b₂.val : ZMod 2) - (b₁.val : ZMod 2) = 1 ↔ b₁ ≠ b₂ := by
  fin_cases b₁ <;> fin_cases b₂ <;> decide

/-- Isomorphism between $\overrightarrow{C}_m \wr \overline{K}_2$ and the additive Cayley digraph
$\overrightarrow{X}(\mathbb{Z}_2 \times \mathbb{Z}_m; \{(0, 1), (1, 1)\})$ for `2 ≤ m`
(`main.tex:196`). -/
def wreathCycleIsoAddCayley {m : ℕ} (hm : 2 ≤ m) :
    ((Digraph.directedCycle m).lexProd (⊥ : Digraph (Fin 2))).Iso
      (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 1)}) where
  toEquiv := prodFinEquivZMod hm
  map_rel_iff' {p q} := by
    rcases p with ⟨i₁, b₁⟩
    rcases q with ⟨i₂, b₂⟩
    simp only [prodFinEquivZMod, Equiv.coe_fn_mk, addCayleyDigraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, Digraph.lexProd_adj, Digraph.bot_adj, and_false, or_false]
    change ((b₂.val : ZMod 2) - (b₁.val : ZMod 2), (i₂.val : ZMod m) - (i₁.val : ZMod m)) =
        (0, 1) ∨
      ((b₂.val : ZMod 2) - (b₁.val : ZMod 2), (i₂.val : ZMod m) - (i₁.val : ZMod m)) =
        (1, 1) ↔ (Digraph.directedCycle m).Adj i₁ i₂
    rw [Prod.mk.injEq, Prod.mk.injEq, directedCycle_adj_iff_zmod_sub hm i₁ i₂]
    rcases zmod_two_eq_zero_or_one ((b₂.val : ZMod 2) - (b₁.val : ZMod 2)) with hdx | hdx <;>
      rw [hdx] <;> simp

@[simp]
theorem wreathCycleIsoAddCayley_apply {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin 2) :
    wreathCycleIsoAddCayley hm p = ((p.2.val : ZMod 2), (p.1.val : ZMod m)) := by
  rfl

@[simp]
theorem wreathCycleIsoAddCayley_symm_apply_fst_val {m : ℕ} (hm : 2 ≤ m) (q : ZMod 2 × ZMod m) :
    ((wreathCycleIsoAddCayley hm).symm q).1.val = q.2.val := by
  rfl

@[simp]
theorem wreathCycleIsoAddCayley_symm_apply_snd_val {m : ℕ} (hm : 2 ≤ m) (q : ZMod 2 × ZMod m) :
    ((wreathCycleIsoAddCayley hm).symm q).2.val = q.1.val := by
  rfl

/-- Isomorphism between $\Gamma_m = (\overrightarrow{C}_m \wr \overline{K}_2) \oplus m K_2^*$ and
the additive Cayley digraph $\overrightarrow{X}(\mathbb{Z}_2 \times \mathbb{Z}_m;
\{(0, 1), (1, 0), (1, 1)\})$ for `2 ≤ m` (`main.tex:213`). -/
def gammaDigraphIsoAddCayley {m : ℕ} (hm : 2 ≤ m) :
    (gammaDigraph m).Iso
      (addCayleyDigraph (ZMod 2 × ZMod m) {(0, 1), (1, 0), (1, 1)}) where
  toEquiv := prodFinEquivZMod hm
  map_rel_iff' {p q} := by
    have : NeZero m := ⟨by omega⟩
    rcases p with ⟨i₁, b₁⟩
    rcases q with ⟨i₂, b₂⟩
    simp only [prodFinEquivZMod, Equiv.coe_fn_mk, addCayleyDigraph_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff, gammaDigraph_adj, ← Digraph.directedCycle_adj]
    change ((b₂.val : ZMod 2) - (b₁.val : ZMod 2), (i₂.val : ZMod m) - (i₁.val : ZMod m)) =
        (0, 1) ∨
      ((b₂.val : ZMod 2) - (b₁.val : ZMod 2), (i₂.val : ZMod m) - (i₁.val : ZMod m)) =
        (1, 0) ∨
      ((b₂.val : ZMod 2) - (b₁.val : ZMod 2), (i₂.val : ZMod m) - (i₁.val : ZMod m)) =
        (1, 1) ↔
      (Digraph.directedCycle m).Adj i₁ i₂ ∨ i₁ = i₂ ∧ b₁ ≠ b₂
    have hi_eq : (i₁ = i₂) ↔ (i₂.val : ZMod m) - (i₁.val : ZMod m) = 0 := by
      rw [sub_eq_zero]
      refine ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext ?_⟩
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt i₂.isLt, ZMod.val_natCast,
        Nat.mod_eq_of_lt i₁.isLt] at hval
      exact hval.symm
    rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, directedCycle_adj_iff_zmod_sub hm i₁ i₂,
      ← zmod_two_natCast_sub_eq_one_iff b₁ b₂, hi_eq]
    rcases zmod_two_eq_zero_or_one ((b₂.val : ZMod 2) - (b₁.val : ZMod 2)) with hdx | hdx
    · rw [hdx]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      simp [h01]
    · rw [hdx]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h10, false_and, true_and, false_or]
      tauto

@[simp]
theorem gammaDigraphIsoAddCayley_apply {m : ℕ} (hm : 2 ≤ m) (p : Fin m × Fin 2) :
    gammaDigraphIsoAddCayley hm p = ((p.2.val : ZMod 2), (p.1.val : ZMod m)) := by
  rfl

@[simp]
theorem gammaDigraphIsoAddCayley_symm_apply_fst_val {m : ℕ} (hm : 2 ≤ m) (q : ZMod 2 × ZMod m) :
    ((gammaDigraphIsoAddCayley hm).symm q).1.val = q.2.val := by
  rfl

@[simp]
theorem gammaDigraphIsoAddCayley_symm_apply_snd_val {m : ℕ} (hm : 2 ≤ m) (q : ZMod 2 × ZMod m) :
    ((gammaDigraphIsoAddCayley hm).symm q).2.val = q.1.val := by
  rfl

/-! ### 2. Problem Predicates and Cycle-Pair Parameter Sets -/

/-- Existence of a solution to the uniform Directed Oberwolfach Problem $\mathrm{OP}^*(m^k)$
(`main.tex:88`): `2 ≤ m`, `1 ≤ k`, and $K_{mk}^*$ admits a directed `m`-cycle factorization. -/
def HasDirectedOP (m k : ℕ) : Prop :=
  2 ≤ m ∧ 1 ≤ k ∧ (completeSymmDigraph (m * k)).HasDirectedCycleFactorization m

/-- Definitional unfolding of `HasDirectedOP`. -/
lemma hasDirectedOP_def (m k : ℕ) :
    HasDirectedOP m k =
      (2 ≤ m ∧ 1 ≤ k ∧ (completeSymmDigraph (m * k)).HasDirectedCycleFactorization m) := by
  rfl

@[simp, grind =]
theorem hasDirectedOP_iff {m k : ℕ} :
    HasDirectedOP m k ↔
      2 ≤ m ∧ 1 ≤ k ∧ (completeSymmDigraph (m * k)).HasDirectedCycleFactorization m := by
  rfl

/-- Existence of a solution to the uniform undirected Hamilton-Waterloo Problem
$\mathrm{HWP}(v; m^r, n^s)$ (`main.tex:71`): `3 ≤ v` and `undirectedHostGraph v` admits a
two-cycle `(C_m^r, C_n^s)`-factorization. -/
def HasUndirectedHWP (v m r n s : ℕ) : Prop :=
  3 ≤ v ∧ (undirectedHostGraph v).HasTwoCycleFactorization m r n s

/-- Definitional unfolding of `HasUndirectedHWP`. -/
lemma hasUndirectedHWP_def (v m r n s : ℕ) :
    HasUndirectedHWP v m r n s =
      (3 ≤ v ∧ (undirectedHostGraph v).HasTwoCycleFactorization m r n s) := by
  rfl

@[simp, grind =]
theorem hasUndirectedHWP_iff {v m r n s : ℕ} :
    HasUndirectedHWP v m r n s ↔
      3 ≤ v ∧ (undirectedHostGraph v).HasTwoCycleFactorization m r n s := by
  rfl

/-- For odd `v`, `HasUndirectedHWP v m r n s` reduces to a `(C_m^r, C_n^s)`-factorization of
`(⊤ : SimpleGraph (Fin v))` ($K_v$). -/
theorem hasUndirectedHWP_odd_iff {v m r n s : ℕ} (hv : Odd v) :
    HasUndirectedHWP v m r n s ↔
      3 ≤ v ∧ (⊤ : SimpleGraph (Fin v)).HasTwoCycleFactorization m r n s := by
  rw [hasUndirectedHWP_iff, undirectedHostGraph_of_odd hv]

/-- Existence of a solution to the uniform Directed Hamilton-Waterloo Problem
$\mathrm{HWP}^*(v; m^r, n^s)$ (`main.tex:88`): `2 ≤ v` and $K_v^*$ admits a directed two-cycle
$(\overrightarrow{C}_m^r, \overrightarrow{C}_n^s)$-factorization. -/
def HasDirectedHWP (v m r n s : ℕ) : Prop :=
  2 ≤ v ∧ (completeSymmDigraph v).HasTwoDirectedCycleFactorization m r n s

/-- Definitional unfolding of `HasDirectedHWP`. -/
lemma hasDirectedHWP_def (v m r n s : ℕ) :
    HasDirectedHWP v m r n s =
      (2 ≤ v ∧ (completeSymmDigraph v).HasTwoDirectedCycleFactorization m r n s) := by
  rfl

@[simp, grind =]
theorem hasDirectedHWP_iff {v m r n s : ℕ} :
    HasDirectedHWP v m r n s ↔
      2 ≤ v ∧ (completeSymmDigraph v).HasTwoDirectedCycleFactorization m r n s := by
  rfl

/-- Swapping `(m, r)` and `(n, s)` preserves solutions of $\mathrm{HWP}^*(v; m^r, n^s)$. -/
theorem HasDirectedHWP.symm {v m r n s : ℕ} (h : HasDirectedHWP v m r n s) :
    HasDirectedHWP v n s m r := by
  rcases hasDirectedHWP_iff.mp h with ⟨hv, hfac⟩
  exact hasDirectedHWP_iff.mpr ⟨hv, hfac.symm⟩

/-- Boundary reduction $s = 0$: any solution to $\mathrm{OP}^*(m^k)$ yields a solution to
$\mathrm{HWP}^*(mk; m^{mk - 1}, n^0)$ for every `2 ≤ n` (`main.tex:223`). -/
theorem hasDirectedHWP_of_hasDirectedOP_left {m k n : ℕ} (hn : 2 ≤ n) (h : HasDirectedOP m k) :
    HasDirectedHWP (m * k) m (m * k - 1) n 0 := by
  rcases hasDirectedOP_iff.mp h with ⟨hm, hk, hcf⟩
  have hmk : 2 ≤ m * k := by nlinarith
  have : Nonempty (Fin (m * k)) := Fin.pos_iff_nonempty.mp (by omega)
  have hdeg : ∀ x : Fin (m * k), (completeSymmDigraph (m * k)).outDegree x = m * k - 1 :=
    outDegree_completeSymmDigraph (by omega)
  obtain ⟨-, Fm, hdecomp, hFm⟩ := hcf.exists_fin_of_outDegree hdeg
  let e : Fin (m * k - 1) ⊕ Fin 0 ≃ Fin (m * k - 1) := {
    toFun := Sum.elim id Fin.elim0
    invFun := Sum.inl
    left_inv := fun z ↦ by
      cases z with
      | inl _ => rfl
      | inr j => exact j.elim0
    right_inv := fun _ ↦ rfl
  }
  have hEq : Sum.elim Fm (Fin.elim0 : Fin 0 → Digraph (Fin (m * k))) = Fm ∘ e := by
    funext z
    cases z with
    | inl _ => rfl
    | inr j => exact j.elim0
  exact hasDirectedHWP_iff.mpr ⟨hmk, Digraph.hasTwoDirectedCycleFactorization_iff.mpr
    ⟨hm, hn, Fm, Fin.elim0, hEq ▸ hdecomp.comp_equiv e, hFm, fun j ↦ j.elim0⟩⟩

/-- Boundary reduction $r = 0$: any solution to $\mathrm{OP}^*(n^k)$ yields a solution to
$\mathrm{HWP}^*(nk; m^0, n^{nk - 1})$ for every `2 ≤ m` (`main.tex:223`). -/
theorem hasDirectedHWP_of_hasDirectedOP_right {m n k : ℕ} (hm : 2 ≤ m) (h : HasDirectedOP n k) :
    HasDirectedHWP (n * k) m 0 n (n * k - 1) :=
  (hasDirectedHWP_of_hasDirectedOP_left hm h).symm

/-- The six even cycle-length pairs `(m, n)` solved in Section 3 (`main.tex:61, 106`). -/
def evenCyclePairs : Set (ℕ × ℕ) :=
  {(4, 6), (4, 8), (4, 12), (4, 16), (6, 12), (8, 16)}

/-- Definitional unfolding of `evenCyclePairs`. -/
lemma evenCyclePairs_def :
    evenCyclePairs = {(4, 6), (4, 8), (4, 12), (4, 16), (6, 12), (8, 16)} := by
  rfl

@[simp]
theorem mem_evenCyclePairs_iff {p : ℕ × ℕ} :
    p ∈ evenCyclePairs ↔
      p = (4, 6) ∨ p = (4, 8) ∨ p = (4, 12) ∨ p = (4, 16) ∨ p = (6, 12) ∨ p = (8, 16) := by
  simp only [evenCyclePairs_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The three odd cycle-length pairs `(m, n)` solved in Section 4 (`main.tex:61, 106`). -/
def oddCyclePairs : Set (ℕ × ℕ) :=
  {(3, 5), (3, 15), (5, 15)}

/-- Definitional unfolding of `oddCyclePairs`. -/
lemma oddCyclePairs_def :
    oddCyclePairs = {(3, 5), (3, 15), (5, 15)} := by
  rfl

@[simp]
theorem mem_oddCyclePairs_iff {p : ℕ × ℕ} :
    p ∈ oddCyclePairs ↔ p = (3, 5) ∨ p = (3, 15) ∨ p = (5, 15) := by
  simp only [oddCyclePairs_def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-! ### 3. Section 1 and Section 2 Preliminary Theorems (`main.tex:100–155`) -/

/-- Counterexample witnessing the omitted exception `(m, k) = (4, 1)` in Theorem 1.1 of
`arXiv:2209.14588v1` (`main.tex:100–102`): $\mathrm{OP}^*(4^1)$ has no solution because $K_4^*$
admits no Hamiltonian directed $4$-cycle decomposition. -/
theorem not_hasDirectedOP_four_one : ¬ HasDirectedOP 4 1 := by
  intro h
  exact Digraph.not_hasDirectedCycleFactorization_four_fin4 (hasDirectedOP_iff.mp h).2.2

/-- **Theorem 1.1 (, `main.tex:100–102`, with `(m, k) ≠ (4, 1)` included)**:
for `1 ≤ k` and either even `m ≥ 2` or odd `m ≥ 3` with odd `k`, $\mathrm{OP}^*(m^k)$ has a
solution if and only if `(m, k) ≠ (4, 1)` and `(m, k) ≠ (6, 1)`. -/
theorem thm_1_1_directed_oberwolfach {m k : ℕ} (hk : 1 ≤ k)
    (hm : (2 ≤ m ∧ Even m) ∨ (3 ≤ m ∧ Odd m ∧ Odd k)) :
    HasDirectedOP m k ↔ (m, k) ≠ (4, 1) ∧ (m, k) ≠ (6, 1) := by
  have hm2 : 2 ≤ m := by
    rcases hm with ⟨h2, -⟩ | ⟨h3, -, -⟩ <;> omega
  rw [hasDirectedOP_iff, and_iff_right hm2, and_iff_right hk, completeSymmDigraph_def]
  exact Digraph.directedOberwolfach_even_or_odd_iff hk hm (Fintype.card_fin (m * k))

/-- **Lemma 1.2 (, `main.tex:110–117`, subtraction-guarded form)**:
if $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution, then `2 ≤ v`, `m ∣ v` whenever `0 < r`, `n ∣ v`
whenever `0 < s`, and `r + s = v - 1`. -/
theorem lem_1_2_necessary_sub {v m r n s : ℕ} (h : HasDirectedHWP v m r n s) :
    2 ≤ v ∧ (0 < r → m ∣ v) ∧ (0 < s → n ∣ v) ∧ r + s = v - 1 := by
  rcases hasDirectedHWP_iff.mp h with ⟨hv, hfac⟩
  have : Nonempty (Fin v) := Fin.pos_iff_nonempty.mp (by omega)
  have hnec := hfac.necessary (outDegree_completeSymmDigraph (by omega))
  rw [Fintype.card_fin] at hnec
  exact ⟨hv, hnec.1, hnec.2.1, hnec.2.2⟩

/-- **Lemma 1.2 (, `main.tex:110–117`)**:
if $\mathrm{HWP}^*(v; m^r, n^s)$ has a solution, then `m ∣ v` whenever `0 < r`, `n ∣ v` whenever
`0 < s`, and `r + s + 1 = v`. -/
theorem lem_1_2_necessary {v m r n s : ℕ} (h : HasDirectedHWP v m r n s) :
    (0 < r → m ∣ v) ∧ (0 < s → n ∣ v) ∧ r + s + 1 = v := by
  rcases lem_1_2_necessary_sub h with ⟨hv, hm, hn, hrs⟩
  exact ⟨hm, hn, by omega⟩

/-- **Observation 2.1 (, `main.tex:135–137`)**:
for odd `v`, any solution to $\mathrm{HWP}(v; m^r, n^s)$ induces a solution to
$\mathrm{HWP}^*(v; m^{2r}, n^{2s})$ by orienting each undirected cycle factor in both
directions. -/
theorem obs_2_1_directed_of_undirected {v m r n s : ℕ} (hv : Odd v)
    (h : HasUndirectedHWP v m r n s) :
    HasDirectedHWP v m (2 * r) n (2 * s) := by
  rcases (hasUndirectedHWP_odd_iff hv).mp h with ⟨hv3, htwo⟩
  exact hasDirectedHWP_iff.mpr ⟨Nat.le_trans (by decide : 2 ≤ 3) hv3,
    completeSymmDigraph_def v ▸ htwo.toDigraph_double⟩

/-- **Lemma 2.2 (, `main.tex:143–145`)**:
if a simple graph `G` admits an `H`-factorization, then its symmetric digraph `G.toDigraph` admits
an `H.toDigraph`-factorization. -/
theorem lem_2_2_toDigraph_hasHFactorization {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (h : G.HasHFactorization H) :
    G.toDigraph.HasHFactorization H.toDigraph :=
  h.toDigraph

/-- **Lemma 2.3 (, `main.tex:149–151`, indexed arc-decomposition form)**:
for every even integer `m ≥ 4` and positive integer `x ≥ 1`, the complete symmetric bipartite
digraph $K_{(mx/2 : 2)}^*$ decomposes into `m * x / 2` spanning directed `m`-cycle factors. -/
theorem lem_2_3_bipartite_even_cycle_decomposition {m x : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hx : 1 ≤ x) :
    ∃ F : Fin (m * x / 2) → Digraph (Fin 2 × Fin (m * x / 2)),
      (completeEquipartiteSymmDigraph (m * x / 2) 2).IsArcDecomposition F ∧
        ∀ i, (completeEquipartiteSymmDigraph (m * x / 2) 2).IsDirectedCycleFactor m (F i) := by
  rw [completeEquipartiteSymmDigraph_def]
  exact Digraph.burgess_sajna_completeEquipartite_two_decomposition
    (Nat.le_trans (by decide : 2 ≤ 4) hm) heven hx

/-- **Lemma 2.3 (, `main.tex:149–151`)**:
for every even integer `m ≥ 4` and positive integer `x ≥ 1`, $K_{(mx/2 : 2)}^*$ admits a directed
`m`-cycle factorization. -/
theorem lem_2_3_bipartite_even_cycle_factorization {m x : ℕ} (hm : 4 ≤ m) (heven : Even m)
    (hx : 1 ≤ x) :
    (completeEquipartiteSymmDigraph (m * x / 2) 2).HasDirectedCycleFactorization m := by
  rw [completeEquipartiteSymmDigraph_def]
  exact Digraph.burgess_sajna_completeEquipartite_two_directedCycleFactorization
    (Nat.le_trans (by decide : 2 ≤ 4) hm) heven hx

/-- **Theorem 2.4 (, `main.tex:153–155`)**:
Liu's characterization of uniform `m`-cycle factorizations of the complete equipartite graph
$K_{(x:y)}$ (`SimpleGraph.completeEquipartiteGraph y x`) for `m ≥ 3`, `x ≥ 2`, and `y ≥ 2`. -/
theorem thm_2_4_liu_equipartite {x y m : ℕ} (hm : 3 ≤ m) (hx : 2 ≤ x) (hy : 2 ≤ y) :
    (SimpleGraph.completeEquipartiteGraph y x).HasCycleFactorization m ↔
      m ∣ x * y ∧ Even (x * (y - 1)) ∧ (y = 2 → Even m) ∧
        (x, y, m) ≠ (2, 3, 3) ∧ (x, y, m) ≠ (6, 3, 3) ∧
          (x, y, m) ≠ (2, 6, 3) ∧ (x, y, m) ≠ (6, 2, 6) :=
  PaperLib.SimpleGraph.liu_completeEquipartiteGraph_cycleFactorization_iff hm hx hy

end Papers.arxiv_2209_14588

end
