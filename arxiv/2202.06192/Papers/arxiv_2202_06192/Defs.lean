module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingjuan Shi, Songling Shan, "A note on
   hamiltonian cycles in $4$-tough $(P_2\cup kP_1)$-free graphs", arXiv:2202.06192,
   https://arxiv.org/abs/2202.06192. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.Toughness.Basic
public import PaperLib.Combinatorics.SimpleGraph.Toughness.ChvatalErdos
public import PaperLib.Combinatorics.SimpleGraph.Toughness.MinDegreeHamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions, Preliminary Results, and Sharpness Families (`arXiv:2202.06192`, Section 1 & Lemma 4)

This module formalizes Section 1 and the opening setup of Section 2 (including Lemma 4) of Lingjuan
Shi and Songling Shan, *"A note on hamiltonian cycles in $4$-tough $(P_2 \cup kP_1)$-free graphs"*,
`arXiv:2202.06192v1` (2022), on canonical `SimpleGraph` carriers inside
`namespace Papers.arxiv_2202_06192`.

## Main declarations

* `Papers.arxiv_2202_06192.neighborSetIn`, `Papers.arxiv_2202_06192.degreeIn`,
  `Papers.arxiv_2202_06192.extNeighborSet`, `Papers.arxiv_2202_06192.extNeighborSetIn`:
  restricted neighborhood $N_H(x)$, degree $d_H(x)$, set neighborhood $N_G(S)$, and $N_H(S)$.
* `Papers.arxiv_2202_06192.IsInducedFree`, `Papers.arxiv_2202_06192.linearForest`,
  `Papers.arxiv_2202_06192.p2UnionKP1`: induced $H$-freeness (`IsEmpty (H ↪g G)`), linear
  forests $a P_b$, and $P_2 \cup k P_1 = \mathrm{pathGraph}\,2 \oplus_g \bot_{\mathrm{Fin}\,k}$,
  with embedding builders and neighborhood-intersection consequences against $(k + 1)$-element
  independent sets.
* `Papers.arxiv_2202_06192.isTough_one_of_isHamiltonian`,
  `Papers.arxiv_2202_06192.isVertexConnected_ceil_two_mul_of_isTough`,
  `Papers.arxiv_2202_06192.not_isVertexConnected_two_mul_ceil_pathGraph_three`: preliminary
  toughness-Hamiltonicity and toughness-connectivity facts (together with the fractional-$t$
  counterexample to $2\lceil t \rceil$-connectedness at $t = 1/2$ on $P_3$).
* `Papers.arxiv_2202_06192.card_le_two_mul_minDegree_of_p2UnionP1_free`,
  `Papers.arxiv_2202_06192.isHamiltonian_of_isTough_one_of_p2UnionP1_free`: the $k = 1$ Dirac
  exercise showing every $1$-tough $(P_2 \cup P_1)$-free graph on $n \ge 3$ vertices has
  $\delta(G) \ge n / 2$ and is Hamiltonian.
* `Papers.arxiv_2202_06192.isHamiltonian_of_chvatal_erdos_linearForest`,
  `Papers.arxiv_2202_06192.completeBipartite_pred_sharpness`,
  `Papers.arxiv_2202_06192.ShiShanConjecture`: the $(k + 1)P_1$-free Chvátal–Erdős formulation,
  the $K_{n-1, n}$ non-Hamiltonian $(P_2 \cup kP_1)$-free family, and Conjecture 3.
* `Papers.arxiv_2202_06192.isHamiltonian_of_bauer_lemma`,
  `five_mul_two_mul_add_one_le_card_of_not_isHamiltonian`: Lemma 4 and the initial vertex-count
  bound $n \ge 5(2k + 1) \ge 45$ in Section 2.

## Source correspondence

Corresponds to `Hamiltonian_cycles_P2kP1_021122.tex`
(`arXiv:2202.06192v1`):

* Section 1, L78–88: `neighborSetIn`, `degreeIn`, `extNeighborSet`, `extNeighborSetIn`,
  `IsInducedFree`, `linearForest`, `p2UnionKP1`.
* Section 1, L98–107 & L136: `isTough_one_of_isHamiltonian`,
  `isVertexConnected_ceil_two_mul_of_isTough`, `isVertexConnected_two_mul_of_isTough_nat`,
  `not_isVertexConnected_two_mul_ceil_pathGraph_three`.
* Section 1, L123: `card_le_two_mul_minDegree_of_p2UnionP1_free`,
  `isHamiltonian_of_isTough_one_of_p2UnionP1_free`.
* Section 1, L144–152: `isHamiltonian_of_chvatal_erdos_linearForest`,
  `completeBipartite_pred_sharpness`, Conjecture 3 (`ShiShanConjecture`).
* Section 2, Lemma 4 (, L170–177): `isHamiltonian_of_bauer_lemma`,
  `two_mul_le_minDegree_of_isVertexConnected`,
  `five_mul_two_mul_add_one_le_card_of_not_isHamiltonian`.
* Section 2, L240, L244–253, L304: `two_le_card_filter_adj_of_adj_mem_indep`,
  `isIndepSet_of_disjoint_no_edges_to_indep`,
  `two_le_card_filter_adj_of_adj_of_no_neighbors_in_indep`.

## Formalization Notes

In Section 1 prose (L107, repeated at L136), under the standing convention $t \ge 0$ (`L91–92`),
the remark that a non-complete $t$-tough graph is $2\lceil t\rceil$-connected requires the ceiling
inside the factor of $2$, namely $\lceil 2t \rceil$-connected: for $t = 1/2$, $P_3$ is non-complete
and $(1/2)$-tough (`not_isVertexConnected_two_mul_ceil_pathGraph_three`), yet is $1$-connected and
not $2\lceil 1/2 \rceil = 2$-connected. For integer thresholds $t = k$ (as used in Corollary 2,
), $\lceil 2k \rceil = 2\lceil k \rceil = 2k$, so all numbered results are unaffected.
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_06192

open Finset Function SimpleGraph

/-! ### 1. Subgraph Neighborhoods, Induced Freeness, and $P_2 \cup kP_1$ -/

/-- Restricted neighborhood $N_S(x) = N_G(x) \cap S$ of a vertex $x$ inside a vertex subset
$S \subseteq V$. -/
def neighborSetIn {V : Type*} (G : SimpleGraph V) (S : Set V) (x : V) : Set V :=
  G.neighborSet x ∩ S

@[simp]
theorem mem_neighborSetIn {V : Type*} {G : SimpleGraph V} {S : Set V} {x y : V} :
    y ∈ neighborSetIn G S x ↔ G.Adj x y ∧ y ∈ S :=
  Iff.rfl

/-- Restricted degree $d_S(x) = |N_S(x)|$ of a vertex $x$ into a vertex subset $S \subseteq V$. -/
noncomputable def degreeIn {V : Type*} (G : SimpleGraph V) (S : Set V) (x : V) : ℕ :=
  (neighborSetIn G S x).ncard

theorem degreeIn_def {V : Type*} (G : SimpleGraph V) (S : Set V) (x : V) :
    degreeIn G S x = (neighborSetIn G S x).ncard := by rfl

/-- External neighborhood $N_G(S) = \bigl(\bigcup_{x \in S} N_G(x)\bigr) \setminus S$ of a vertex
subset $S \subseteq V$. -/
def extNeighborSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  (⋃ x ∈ S, G.neighborSet x) \ S

@[simp]
theorem mem_extNeighborSet {V : Type*} {G : SimpleGraph V} {S : Set V} {y : V} :
    y ∈ extNeighborSet G S ↔ (∃ x ∈ S, G.Adj x y) ∧ y ∉ S := by
  simp [extNeighborSet]

/-- Restricted external neighborhood $N_H(S) = N_G(S) \cap H$ of $S$ inside $H \subseteq V$. -/
def extNeighborSetIn {V : Type*} (G : SimpleGraph V) (H S : Set V) : Set V :=
  extNeighborSet G S ∩ H

@[simp]
theorem mem_extNeighborSetIn {V : Type*} {G : SimpleGraph V} {H S : Set V} {y : V} :
    y ∈ extNeighborSetIn G H S ↔ ((∃ x ∈ S, G.Adj x y) ∧ y ∉ S) ∧ y ∈ H := by
  simp [extNeighborSetIn]

/-- A simple graph $G$ is induced $H$-free if $G$ admits no induced subgraph embedding
$H \hookrightarrow_g G$. -/
def IsInducedFree {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  IsEmpty (H ↪g G)

theorem isInducedFree_def {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    IsInducedFree H G = IsEmpty (H ↪g G) := by rfl

@[simp]
theorem isInducedFree_iff {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} :
    IsInducedFree H G ↔ IsEmpty (H ↪g G) := by rfl

/-- Induced $H$-freeness is monotone with respect to induced subgraphs of the forbidden pattern: if
$H_1 \hookrightarrow_g H_2$ and $G$ is $H_1$-free, then $G$ is $H_2$-free. -/
theorem IsInducedFree.of_embedding {W₁ W₂ V : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    {G : SimpleGraph V} (f : H₁ ↪g H₂) (h : IsInducedFree H₁ G) : IsInducedFree H₂ G := by
  rw [isInducedFree_iff] at h ⊢
  exact ⟨fun g ↦ h.false (g.comp f)⟩

/-- Graph isomorphisms preserve induced $H$-freeness. -/
theorem IsInducedFree.iso_iff {W V₁ V₂ : Type*} {H : SimpleGraph W} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) : IsInducedFree H G₁ ↔ IsInducedFree H G₂ := by
  simp only [isInducedFree_iff]
  exact ⟨fun h ↦ ⟨fun g ↦ h.false (e.symm.toEmbedding.comp g)⟩,
    fun h ↦ ⟨fun g ↦ h.false (e.toEmbedding.comp g)⟩⟩

/-- The disjoint union $a P_b$ of $a$ copies of the path graph on $b$ vertices. -/
def linearForest (a b : ℕ) : SimpleGraph (Fin a × Fin b) where
  Adj p q := p.1 = q.1 ∧ (pathGraph b).Adj p.2 q.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := (pathGraph b).loopless.irrefl _ h.2

@[simp]
theorem linearForest_adj {a b : ℕ} {p q : Fin a × Fin b} :
    (linearForest a b).Adj p q ↔ p.1 = q.1 ∧ (pathGraph b).Adj p.2 q.2 := by rfl

/-- Decidable adjacency relation on `linearForest a b`. -/
instance instDecidableRelLinearForest (a b : ℕ) : DecidableRel (linearForest a b).Adj :=
  fun p q ↦ decidable_of_iff (p.1 = q.1 ∧ (pathGraph b).Adj p.2 q.2) linearForest_adj.symm

/-- The linear forest $a P_1$ is canonically isomorphic to the edgeless graph on
$\mathrm{Fin}\,a$. -/
def linearForestOneIsoBot (a : ℕ) : linearForest a 1 ≃g (⊥ : SimpleGraph (Fin a)) where
  toEquiv :=
    { toFun := Prod.fst
      invFun := fun i ↦ (i, 0)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    have hj : j₁ = j₂ := Subsingleton.elim j₁ j₂
    subst hj
    simp [linearForest_adj]

/-- Induced $a P_1$-freeness coincides with `SimpleGraph.IndepSetFree a`. -/
theorem isInducedFree_linearForest_one_iff_indepSetFree {V : Type*} {G : SimpleGraph V} (a : ℕ) :
    IsInducedFree (linearForest a 1) G ↔ G.IndepSetFree a := by
  rw [isInducedFree_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun f ↦ ?_⟩⟩
  · by_contra hnot
    rw [IndepSetFree, not_forall] at hnot
    obtain ⟨s, hs⟩ := hnot
    rw [not_not] at hs
    have hcard : Fintype.card s = a := by rw [Fintype.card_coe, hs.card_eq]
    let eqv : Fin a ≃ s := (finCongr hcard.symm).trans (Fintype.equivFin s).symm
    let embBot : (⊥ : SimpleGraph (Fin a)) ↪g G :=
      { toFun := fun i ↦ (eqv i).1
        inj' := fun i j hij ↦ eqv.injective (Subtype.ext hij)
        map_rel_iff' := fun {i j} ↦ by
          simp only [bot_adj, iff_false]
          exact fun hadj ↦ hs.isIndepSet (eqv i).2 (eqv j).2 hadj.ne hadj }
    exact h.false (embBot.comp (linearForestOneIsoBot a).toEmbedding)
  · classical
    let s : Finset V := univ.map ⟨f, f.injective⟩
    have hs_indep : G.IsIndepSet (s : Set V) := by
      intro x hx y hy _ hadj
      rw [mem_coe, mem_map] at hx hy
      obtain ⟨p, -, rfl⟩ := hx
      obtain ⟨q, -, rfl⟩ := hy
      have hpq := f.map_rel_iff.mp hadj
      have hsub : p.2 = q.2 := Subsingleton.elim _ _
      exact (pathGraph 1).loopless.irrefl p.2 (hsub ▸ hpq.2)
    have hs_card : s.card = a := by simp [s]
    exact h s ⟨hs_indep, hs_card⟩

/-- The forbidden induced subgraph $P_2 \cup k P_1$, realized on canonical disjoint-union
carriers as `pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin k))`. -/
def p2UnionKP1 (k : ℕ) : SimpleGraph (Fin 2 ⊕ Fin k) :=
  pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin k))

theorem p2UnionKP1_def (k : ℕ) :
    p2UnionKP1 k = (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin k))) := by rfl

@[simp]
theorem p2UnionKP1_adj_inl_inl {k : ℕ} {i j : Fin 2} :
    (p2UnionKP1 k).Adj (Sum.inl i) (Sum.inl j) ↔ (pathGraph 2).Adj i j := by
  simp [p2UnionKP1]

@[simp]
theorem p2UnionKP1_not_adj_inl_inr {k : ℕ} (i : Fin 2) (j : Fin k) :
    ¬ (p2UnionKP1 k).Adj (Sum.inl i) (Sum.inr j) := by
  simp [p2UnionKP1]

@[simp]
theorem p2UnionKP1_not_adj_inr_inl {k : ℕ} (i : Fin k) (j : Fin 2) :
    ¬ (p2UnionKP1 k).Adj (Sum.inr i) (Sum.inl j) := by
  simp [p2UnionKP1]

@[simp]
theorem p2UnionKP1_not_adj_inr_inr {k : ℕ} (i j : Fin k) :
    ¬ (p2UnionKP1 k).Adj (Sum.inr i) (Sum.inr j) := by
  simp [p2UnionKP1]

/-- Decidable adjacency relation on `p2UnionKP1 k`. -/
instance instDecidableRelP2UnionKP1 (k : ℕ) : DecidableRel (p2UnionKP1 k).Adj
  | Sum.inl i, Sum.inl j => decidable_of_iff ((pathGraph 2).Adj i j) p2UnionKP1_adj_inl_inl.symm
  | Sum.inl i, Sum.inr j => isFalse (p2UnionKP1_not_adj_inl_inr i j)
  | Sum.inr i, Sum.inl j => isFalse (p2UnionKP1_not_adj_inr_inl i j)
  | Sum.inr i, Sum.inr j => isFalse (p2UnionKP1_not_adj_inr_inr i j)

/-- Canonical induced embedding $P_2 \cup k_1 P_1 \hookrightarrow_g P_2 \cup k_2 P_1$ for
$k_1 \le k_2$. -/
def p2UnionKP1EmbeddingOfLE {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    p2UnionKP1 k₁ ↪g p2UnionKP1 k₂ :=
  Embedding.sum Embedding.refl
    { toFun := Fin.castLE hk
      inj' := Fin.castLE_injective hk
      map_rel_iff' := by simp }

/-- Monotonicity of $(P_2 \cup kP_1)$-freeness: if $k_1 \le k_2$ and $G$ is
$(P_2 \cup k_1 P_1)$-free, then $G$ is $(P_2 \cup k_2 P_1)$-free. -/
theorem IsInducedFree.p2UnionKP1_mono {V : Type*} {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsInducedFree (p2UnionKP1 k₁) G) :
    IsInducedFree (p2UnionKP1 k₂) G :=
  h.of_embedding (p2UnionKP1EmbeddingOfLE hk)

/-- An edge $u v \in E(G)$ together with an independent set $I \subseteq V$ of size at least $k$
disjoint from $\{u, v\}$ and having no edges to $\{u, v\}$ induces a copy of $P_2 \cup kP_1$ in
$G$. -/
theorem nonempty_p2UnionKP1_embedding_of_adj_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {u v : V} {I : Finset V} (hadj : G.Adj u v) (hk : k ≤ I.card)
    (hI : G.IsIndepSet (I : Set V)) (hu : u ∉ I) (hv : v ∉ I)
    (hno_u : ∀ z ∈ I, ¬ G.Adj u z) (hno_v : ∀ z ∈ I, ¬ G.Adj v z) :
    Nonempty (p2UnionKP1 k ↪g G) := by
  obtain ⟨J, hJI, hJ_card⟩ := exists_subset_card_eq hk
  have hcardJ : Fintype.card J = k := by rw [Fintype.card_coe, hJ_card]
  let eJ : Fin k ≃ J := (finCongr hcardJ.symm).trans (Fintype.equivFin J).symm
  let f : Fin 2 ⊕ Fin k → V
    | Sum.inl 0 => u
    | Sum.inl 1 => v
    | Sum.inr j => (eJ j).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
    · fin_cases i₁ <;> fin_cases i₂
      · rfl
      · exact (hadj.ne hab).elim
      · exact (hadj.ne hab.symm).elim
      · rfl
    · fin_cases i₁ <;> dsimp [f] at hab <;> subst hab
      · exact (hu (hJI (eJ j₂).2)).elim
      · exact (hv (hJI (eJ j₂).2)).elim
    · fin_cases i₂ <;> dsimp [f] at hab <;> subst hab
      · exact (hu (hJI (eJ j₁).2)).elim
      · exact (hv (hJI (eJ j₁).2)).elim
    · exact congrArg Sum.inr (eJ.injective (Subtype.ext hab))
  refine ⟨⟨⟨f, hf_inj⟩, ?_⟩⟩
  intro a b
  rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
  · fin_cases i₁ <;> fin_cases i₂
    · simp [f]
    · simp [f, pathGraph_adj, hadj]
    · simp [f, pathGraph_adj, hadj.symm]
    · simp [f]
  · simp only [p2UnionKP1_not_adj_inl_inr, iff_false]
    fin_cases i₁
    · exact hno_u (eJ j₂).1 (hJI (eJ j₂).2)
    · exact hno_v (eJ j₂).1 (hJI (eJ j₂).2)
  · simp only [p2UnionKP1_not_adj_inr_inl, iff_false]
    fin_cases i₂
    · exact fun h ↦ hno_u (eJ j₁).1 (hJI (eJ j₁).2) h.symm
    · exact fun h ↦ hno_v (eJ j₁).1 (hJI (eJ j₁).2) h.symm
  · simp only [p2UnionKP1_not_adj_inr_inr, iff_false]
    exact fun h ↦ hI (hJI (eJ j₁).2) (hJI (eJ j₂).2) h.ne h

/-! ### 2. $(P_2 \cup kP_1)$-Free Neighborhood Lemmas Against Independent $(k + 1)$-Sets -/

section P2KP1NeighborhoodLemmas

/-- If $G$ is $(P_2 \cup kP_1)$-free, $X$ is an independent set of size $k + 1$ in $G$,
$y \notin X$, and $y$ is adjacent to at least one vertex $x_0 \in X$, then $y$ has at least two
neighbors in $X$. -/
theorem two_le_card_filter_adj_of_adj_mem_indep {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hfree : IsInducedFree (p2UnionKP1 k) G) {X : Finset V}
    (hX_indep : G.IsIndepSet (X : Set V)) (hX_card : X.card = k + 1) {x₀ y : V}
    (hx₀ : x₀ ∈ X) (hy : y ∉ X) (hadj : G.Adj y x₀) :
    2 ≤ (X.filter (G.Adj y)).card := by
  classical
  by_contra hlt
  have hmem0 : x₀ ∈ X.filter (G.Adj y) := mem_filter.mpr ⟨hx₀, hadj⟩
  have hpos : 1 ≤ (X.filter (G.Adj y)).card := card_pos.mpr ⟨x₀, hmem0⟩
  have heq1 : (X.filter (G.Adj y)).card = 1 := by omega
  have hsub_sing : X.filter (G.Adj y) = {x₀} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem0) (by simp [heq1])).symm
  let I := X.erase x₀
  have hI_card : k ≤ I.card := by
    have := card_erase_add_one hx₀; dsimp [I]; omega
  have hI_indep : G.IsIndepSet (I : Set V) :=
    hX_indep.mono (by intro z hz; exact mem_of_mem_erase hz)
  have hyI : y ∉ I := fun h ↦ hy (mem_of_mem_erase h)
  have hx₀I : x₀ ∉ I := notMem_erase x₀ X
  have hno_y : ∀ z ∈ I, ¬ G.Adj y z := fun z hz hyz ↦ by
    have hz_mem : z ∈ X.filter (G.Adj y) := mem_filter.mpr ⟨mem_of_mem_erase hz, hyz⟩
    rw [hsub_sing, mem_singleton] at hz_mem
    exact (ne_of_mem_erase hz) hz_mem
  have hno_x₀ : ∀ z ∈ I, ¬ G.Adj x₀ z := fun z hz hxz ↦
    hX_indep hx₀ (mem_of_mem_erase hz) hxz.ne hxz
  obtain ⟨emb⟩ := nonempty_p2UnionKP1_embedding_of_adj_of_isIndepSet hadj hI_card hI_indep
    hyI hx₀I hno_y hno_x₀
  exact hfree.false emb

/-- If $G$ is $(P_2 \cup kP_1)$-free, $X$ is an independent set of size $k + 1$ in $G$, and
$Y \subseteq V$ is disjoint from $X$ with no edges between $Y$ and $X$, then $Y$ is an independent
set in $G$. -/
theorem isIndepSet_of_disjoint_no_edges_to_indep {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hfree : IsInducedFree (p2UnionKP1 k) G) {X : Finset V}
    (hX_indep : G.IsIndepSet (X : Set V)) (hX_card : X.card = k + 1) {Y : Set V}
    (hdisj : Disjoint Y (X : Set V)) (hno : ∀ y ∈ Y, ∀ x ∈ X, ¬ G.Adj y x) :
    G.IsIndepSet Y := by
  intro u hu v hv _ hadj
  have huX : u ∉ X := Set.disjoint_left.mp hdisj hu
  have hvX : v ∉ X := Set.disjoint_left.mp hdisj hv
  obtain ⟨emb⟩ := nonempty_p2UnionKP1_embedding_of_adj_of_isIndepSet (k := k) hadj (by omega)
    hX_indep huX hvX (hno u hu) (hno v hv)
  exact hfree.false emb

/-- If $G$ is $(P_2 \cup kP_1)$-free, $X$ is an independent set of size $k + 1$ in $G$,
$u, v \notin X$ satisfy $u v \in E(G)$, and $u$ has no neighbors in $X$, then $v$ has at least
two neighbors in $X$. -/
theorem two_le_card_filter_adj_of_adj_of_no_neighbors_in_indep {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hfree : IsInducedFree (p2UnionKP1 k) G)
    {X : Finset V} (hX_indep : G.IsIndepSet (X : Set V)) (hX_card : X.card = k + 1) {u v : V}
    (huX : u ∉ X) (hvX : v ∉ X) (hadj : G.Adj u v) (hno_u : ∀ x ∈ X, ¬ G.Adj u x) :
    2 ≤ (X.filter (G.Adj v)).card := by
  by_cases hne : (X.filter (G.Adj v)).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    rw [mem_filter] at hx₀
    exact two_le_card_filter_adj_of_adj_mem_indep hfree hX_indep hX_card hx₀.1 hvX hx₀.2
  · rw [not_nonempty_iff_eq_empty] at hne
    have hno_v : ∀ x ∈ X, ¬ G.Adj v x := fun x hx hvx ↦ by
      have : x ∈ X.filter (G.Adj v) := mem_filter.mpr ⟨hx, hvx⟩
      rw [hne] at this; exact notMem_empty x this
    obtain ⟨emb⟩ := nonempty_p2UnionKP1_embedding_of_adj_of_isIndepSet (k := k) hadj (by omega)
      hX_indep huX hvX hno_u hno_v
    exact (hfree.false emb).elim

end P2KP1NeighborhoodLemmas

/-! ### 3. Section 1 Preliminary Results, $k = 1$ Dirac Exercise, Sharpness, and Conjecture 3 -/

/-- Every finite Hamiltonian graph is $1$-tough. -/
theorem isTough_one_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : G.IsHamiltonian) : G.IsTough 1 :=
  h.isTough_one

/-- Every non-complete $t$-tough finite simple graph is $\lceil 2t \rceil$-vertex-connected. -/
theorem isVertexConnected_ceil_two_mul_of_isTough {V : Type*} [Finite V] {G : SimpleGraph V}
    {t : ℝ} (ht : G.IsTough t) (hne : G ≠ ⊤) : G.IsVertexConnected ⌈2 * t⌉₊ :=
  ht.isVertexConnected_ceil_two_mul hne

/-- Every non-complete $k$-tough finite simple graph ($k \in \mathbb{N}$) is $2k$-vertex-connected
($\lceil 2k \rceil = 2\lceil k\rceil = 2k$). -/
theorem isVertexConnected_two_mul_of_isTough_nat {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (ht : G.IsTough k) (hne : G ≠ ⊤) : G.IsVertexConnected (2 * k) :=
  ht.isVertexConnected_two_mul hne

/-- At $t = 1/2$, `pathGraph 3` is non-complete and $(1/2)$-tough, yet is not
$2\lceil 1/2 \rceil = 2$-vertex-connected, disproving the stronger $2\lceil t\rceil$ connectivity
threshold for non-integer $t > 0$. -/
theorem not_isVertexConnected_two_mul_ceil_pathGraph_three :
    pathGraph 3 ≠ ⊤ ∧ (pathGraph 3).IsTough (1 / 2 : ℝ) ∧
      ¬ (pathGraph 3).IsVertexConnected (2 * ⌈(1 / 2 : ℝ)⌉₊ : ℕ) := by
  have hceil : ⌈(1 / 2 : ℝ)⌉₊ = 1 := by
    refine le_antisymm (Nat.ceil_le.mpr (by norm_num)) ?_
    exact Nat.ceil_pos.mpr (by norm_num)
  refine ⟨pathGraph_three_ne_top, isTough_half_pathGraph_three, ?_⟩
  rw [hceil]
  simpa using not_isVertexConnected_two_pathGraph_three

/-- Every $1$-tough $(P_2 \cup P_1)$-free graph on $n \ge 3$ vertices satisfies
$n \le 2 \delta(G)$. -/
theorem card_le_two_mul_minDegree_of_p2UnionP1_free {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) (htough : G.IsTough 1)
    (hfree : IsInducedFree (p2UnionKP1 1) G) :
    Fintype.card V ≤ 2 * G.minDegree := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x, hx_min⟩ := G.exists_minimal_degree_vertex
  rw [hx_min]
  let I : Finset V := (G.neighborFinset x)ᶜ
  have hI_card : I.card + G.degree x = Fintype.card V := by
    simpa [I, card_neighborFinset_eq_degree] using card_compl_add_card (G.neighborFinset x)
  by_cases hI_le : I.card ≤ 1
  · omega
  · have hsing_indep : G.IsIndepSet (({x} : Finset V) : Set V) := by
      intro a ha b hb hab _
      simp only [coe_singleton, Set.mem_singleton_iff] at ha hb
      exact hab (ha.trans hb.symm)
    have hI_indep : G.IsIndepSet (I : Set V) := by
      intro u hu v hv _ hadj
      rw [mem_coe, mem_compl, mem_neighborFinset] at hu hv
      have hux : u ≠ x := fun h ↦ hv (h ▸ hadj)
      have hvx : v ≠ x := fun h ↦ hu (h ▸ hadj.symm)
      obtain ⟨emb⟩ := nonempty_p2UnionKP1_embedding_of_adj_of_isIndepSet (k := 1) (I := {x})
        hadj (by simp) hsing_indep (by simp [hux]) (by simp [hvx])
        (by intro z hz; rw [mem_singleton] at hz; subst hz; exact fun h ↦ hu h.symm)
        (by intro z hz; rw [mem_singleton] at hz; subst hz; exact fun h ↦ hv h.symm)
      exact hfree.false emb
    have hbound := htough.mul_card_le_card_of_isIndepSet hI_indep (by omega : 2 ≤ I.card)
    have hnat : 2 * I.card ≤ Fintype.card V := by
      exact_mod_cast (by linarith : (2 : ℝ) * (I.card : ℝ) ≤ (Fintype.card V : ℝ))
    omega

/-- Every $1$-tough $(P_2 \cup P_1)$-free graph on $n \ge 3$ vertices is Hamiltonian by Dirac's
theorem. -/
theorem isHamiltonian_of_isTough_one_of_p2UnionP1_free {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 3 ≤ Fintype.card V) (htough : G.IsTough 1)
    (hfree : IsInducedFree (p2UnionKP1 1) G) :
    G.IsHamiltonian := by
  classical
  have hmin := card_le_two_mul_minDegree_of_p2UnionP1_free hn htough hfree
  exact isHamiltonian_of_dirac hn fun v ↦
    hmin.trans (Nat.mul_le_mul_left 2 (G.minDegree_le_degree v))

/-- For every integer $k \ge 1$, every $\max\{2, k\}$-connected $(k + 1)P_1$-free finite simple
graph on at least three vertices is Hamiltonian (and consequently $1$-tough) by the Chvátal–Erdős
theorem. -/
theorem isHamiltonian_of_chvatal_erdos_linearForest {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hn : 3 ≤ Fintype.card V)
    (hconn : G.IsVertexConnected (max 2 (k : ℕ∞)))
    (hfree : IsInducedFree (linearForest (k + 1) 1) G) :
    G.IsHamiltonian ∧ G.IsTough 1 := by
  have hindep : G.IndepSetFree (k + 1) :=
    (isInducedFree_linearForest_one_iff_indepSetFree (k + 1)).mp hfree
  have hH : G.IsHamiltonian :=
    isHamiltonian_of_isVertexConnected_of_indepSetFree hk hn hconn hindep
  exact ⟨hH, hH.isTough_one⟩

/-- For every integer $n \ge 2$ and every $k \ge 1$, the complete bipartite graph $K_{n-1, n}$ is
$(n - 1)$-connected and $(P_2 \cup kP_1)$-free, yet is not Hamiltonian. -/
theorem completeBipartite_pred_sharpness {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin (n - 1)) (Fin n)).IsVertexConnected (n - 1 : ℕ) ∧
      IsInducedFree (p2UnionKP1 k) (completeBipartiteGraph (Fin (n - 1)) (Fin n)) ∧
      ¬ (completeBipartiteGraph (Fin (n - 1)) (Fin n)).IsHamiltonian := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  refine ⟨isVertexConnected_completeBipartiteGraph_succ m, ?_,
    not_isHamiltonian_completeBipartiteGraph_succ hm1⟩
  refine IsInducedFree.p2UnionKP1_mono hk ⟨fun emb ↦ ?_⟩
  have hadj01 : (completeBipartiteGraph (Fin m) (Fin (m + 1))).Adj
      (emb (Sum.inl 0)) (emb (Sum.inl 1)) :=
    emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have hno0 : ¬ (completeBipartiteGraph (Fin m) (Fin (m + 1))).Adj
      (emb (Sum.inl 0)) (emb (Sum.inr 0)) :=
    fun h ↦ p2UnionKP1_not_adj_inl_inr 0 0 (emb.map_rel_iff.mp h)
  have hno1 : ¬ (completeBipartiteGraph (Fin m) (Fin (m + 1))).Adj
      (emb (Sum.inl 1)) (emb (Sum.inr 0)) :=
    fun h ↦ p2UnionKP1_not_adj_inl_inr 1 0 (emb.map_rel_iff.mp h)
  rcases h0 : emb (Sum.inl 0) with i₀ | j₀ <;>
    rcases h1 : emb (Sum.inl 1) with i₁ | j₁ <;>
    rcases hr : emb (Sum.inr 0) with ir | jr <;>
    simp_all [completeBipartiteGraph_adj]

/-- **Shi–Shan conjecture** (2022): for every integer $k \ge 4$, every $1$-tough and $2k$-connected
$(P_2 \cup kP_1)$-free finite simple graph is Hamiltonian. -/
def ShiShanConjecture : Prop :=
  ∀ (k : ℕ), 4 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsTough 1 → G.IsVertexConnected (2 * k : ℕ) → IsInducedFree (p2UnionKP1 k) G →
      G.IsHamiltonian

theorem shiShanConjecture_def :
    ShiShanConjecture = ∀ (k : ℕ), 4 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsTough 1 → G.IsVertexConnected (2 * k : ℕ) → IsInducedFree (p2UnionKP1 k) G →
        G.IsHamiltonian := by rfl

@[simp]
theorem shiShanConjecture_iff :
    ShiShanConjecture ↔ ∀ (k : ℕ), 4 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.IsTough 1 → G.IsVertexConnected (2 * k : ℕ) → IsInducedFree (p2UnionKP1 k) G →
        G.IsHamiltonian := by rfl

/-! ### 4. Lemma 4 and Opening Vertex-Count Bounds of Section 2 (`L170–177`) -/

/-- Minimum-degree Hamiltonicity criterion (Bauer–Broersma–van den Heuvel–Veldman, 1995): let
$t > 0$ and let $G$ be a $t$-tough graph on $n \ge 3$ vertices with $\delta(G) > \frac{n}{t+1} - 1$;
then $G$ is Hamiltonian. -/
theorem isHamiltonian_of_bauer_lemma {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℝ} (ht : 0 < t) (hn : 3 ≤ Fintype.card V)
    (htough : G.IsTough t) (hdeg : (Fintype.card V : ℝ) / (t + 1) - 1 < (G.minDegree : ℝ)) :
    G.IsHamiltonian :=
  isHamiltonian_of_isTough_of_div_sub_one_lt_minDegree ht hn htough hdeg

/-- Every $d$-vertex-connected finite simple graph ($1 \le d$) has $|V| \ge d + 1$ and minimum
degree $\delta(G) \ge d$. -/
theorem two_mul_le_minDegree_of_isVertexConnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hconn : G.IsVertexConnected d) :
    d + 1 ≤ Fintype.card V ∧ d ≤ G.minDegree := by
  classical
  have hcard_enat := (isVertexConnected_iff.mp hconn).1
  rw [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card] at hcard_enat
  have hcard : d + 1 ≤ Fintype.card V := by exact_mod_cast hcard_enat
  refine ⟨hcard, ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv, ← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  by_contra hlt
  have hs : (G.neighborSet v).encard < d := by
    rw [← Set.coe_ncard_eq_encard]
    exact_mod_cast not_le.mp hlt
  have hpre := (isVertexConnected_iff.mp hconn).2 hs
  have hv_compl : v ∈ (G.neighborSet v)ᶜ := fun h ↦ G.loopless.irrefl v h
  have hcard_ins : (insert v (G.neighborSet v)).ncard ≤ d :=
    (Set.ncard_insert_le v _).trans (by omega)
  have hne_univ : insert v (G.neighborSet v) ≠ Set.univ := fun heq ↦ by
    rw [heq, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard_ins; omega
  obtain ⟨w, hw⟩ := Set.nonempty_compl.mpr hne_univ
  rw [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hw
  obtain ⟨p⟩ := hpre ⟨v, hv_compl⟩ ⟨w, hw.2⟩
  cases p with
  | nil => exact hw.1 rfl
  | @cons _ z _ hadj _ => exact z.2 hadj

/-- If $k \ge 4$ and $G$ is a $4$-tough, $2k$-connected non-Hamiltonian graph, then $G \ne \top$,
$\delta(G) \ge 2k$, $\delta(G) \le \frac{n}{5} - 1$, and $n \ge 5(2k + 1) \ge 45$. -/
theorem five_mul_two_mul_add_one_le_card_of_not_isHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 4 ≤ k)
    (htough : G.IsTough 4) (hconn : G.IsVertexConnected (2 * k : ℕ))
    (hnot : ¬ G.IsHamiltonian) :
    G ≠ ⊤ ∧ 2 * k ≤ G.minDegree ∧ (G.minDegree : ℝ) ≤ (Fintype.card V : ℝ) / 5 - 1 ∧
      5 * (2 * k + 1) ≤ Fintype.card V ∧ 45 ≤ Fintype.card V := by
  obtain ⟨hcard_conn, hmin_ge⟩ :=
    two_mul_le_minDegree_of_isVertexConnected (by omega : 1 ≤ 2 * k) hconn
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hne_top : G ≠ ⊤ := fun htop ↦ hnot (htop ▸ isHamiltonian_top hn3)
  have hdeg_le : (G.minDegree : ℝ) ≤ (Fintype.card V : ℝ) / 5 - 1 := by
    simpa [show (4 : ℝ) + 1 = 5 by norm_num] using
      minDegree_le_div_sub_one_of_isTough_of_not_isHamiltonian (by norm_num : (0 : ℝ) < 4)
        hn3 htough hnot
  have hmul_le : (5 : ℝ) * ((G.minDegree : ℝ) + 1) ≤ (Fintype.card V : ℝ) := by
    simpa [show (4 : ℝ) + 1 = 5 by norm_num] using
      mul_minDegree_add_one_le_card_of_isTough_of_not_isHamiltonian (by norm_num : (0 : ℝ) < 4)
        hn3 htough hnot
  have hmin_real : (2 * (k : ℝ)) ≤ (G.minDegree : ℝ) := by exact_mod_cast hmin_ge
  have hn_real : ((5 * (2 * k + 1) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    push_cast; linarith
  have hn_bound : 5 * (2 * k + 1) ≤ Fintype.card V := by exact_mod_cast hn_real
  exact ⟨hne_top, hmin_ge, hdeg_le, hn_bound, by omega⟩

end Papers.arxiv_2202_06192
