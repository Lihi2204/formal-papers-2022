module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saylé C. Sigarreta, Saylí M. Sigarreta,
   Hugo Cruz-Suárez, "Probabilistic Methods in the Study of Topological Indices on Random Spider
   Trees", arXiv:2204.10840v1, https://arxiv.org/abs/2204.10840v1. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Closures
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Random Spider Trees and Degree-Based Topological Indices: Core Definitions

Foundational definitions and deterministic structural identities for spider trees, the random
spider tree (RST) evolutionary process, preferential attachment transition weights, and the
degree-based topological indices studied in `arXiv:2204.10840`.

## Main declarations

* `Papers.arxiv_2204_10840.SpiderLegConfig`: finite spider tree configuration at stage $n \ge 1$
  with $L \ge 3$ leaves and $n + 3$ vertices on `SimpleGraph.spiderGraph`.
* `Papers.arxiv_2204_10840.generalizedDegreeIndex`,
  `Papers.arxiv_2204_10840.generalizedZagrebIndex`,
  `Papers.arxiv_2204_10840.gordonScantleburyIndex`,
  `Papers.arxiv_2204_10840.plattIndex`,
  `Papers.arxiv_2204_10840.degreeGiniIndex`,
  `Papers.arxiv_2204_10840.degreeHooverIndex`: degree-based topological indices on finite simple
  graphs and their closed-form evaluations on spider trees.
* `Papers.arxiv_2204_10840.preferential_centroid_prob`,
  `Papers.arxiv_2204_10840.preferential_leaf_prob`: Section 2.2 (`\label{subsubsec2}`)
  preferential attachment recruitment probabilities $1/2$ and $1/(2 L_{n-1})$.
* `Papers.arxiv_2204_10840.IsRSTLeafProcess`: specification of the leaf-count sequence
  $(L_n)_{n \ge 1}$ for a random spider tree with recruitment parameter $p \in (0, 1)$, together
  with the canonical realization `(rstMeasure p, rstLeafCount)` and spider configurations
  `rstConfig`.

## Source correspondence

* Section 2 (`\label{sec2}`), Section 2.1 (`\label{subsec2}`), Section 2.2 (`\label{subsubsec2}`):
  spider tree degree partition, recursive recruitment probabilities, and preferential attachment
  specialization ($p = 1/2$).
* Section 3 (`\label{sa}`, `\label{e2}`), Section 3.1 (`\label{pa}`, `\label{j}`, `\label{sub3.1}`,
  `\label{e5}`), Section 3.2 (`\label{hu}`, `\label{ilo}`), Section 3.3 (`\label{T}`): graph
  topological indices and deterministic reductions on spider trees.
-/

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped Finset

namespace Papers.arxiv_2204_10840

public section

/-! ### Deterministic Spider Tree Structure -/

/-- A finite spider tree leg configuration at stage $n \ge 1$ having $L$ legs (hence $L$ leaves),
a centroid of degree $L \ge 3$, and $n + 3$ total vertices. -/
structure SpiderLegConfig (n L : ℕ) where
  /-- Length (number of non-centroid vertices) of each of the $L$ legs. -/
  legs : Fin L → ℕ
  /-- The centroid has degree $L \ge 3$. -/
  three_le_leaves : 3 ≤ L
  /-- Every leg contains at least one vertex (its leaf tip). -/
  one_le_leg : ∀ i : Fin L, 1 ≤ legs i
  /-- Total non-centroid vertices equal $n + 2$, giving $n + 3$ vertices overall. -/
  sum_legs : ∑ i : Fin L, legs i = n + 2

/-- The underlying `SimpleGraph` of a spider leg configuration, built via
`SimpleGraph.spiderGraph`. -/
abbrev SpiderLegConfig.graph {n L : ℕ} (c : SpiderLegConfig n L) :
    SimpleGraph (Option (Σ i : Fin L, Fin (c.legs i))) :=
  SimpleGraph.spiderGraph c.legs

/-- Every spider tree configuration defines a connected tree. -/
theorem SpiderLegConfig.isTree {n L : ℕ} (c : SpiderLegConfig n L) : c.graph.IsTree :=
  SimpleGraph.isTree_spiderGraph c.legs

/-- The number of vertices in a stage-$n$ spider tree is $n + 3$. -/
theorem SpiderLegConfig.card_vertices {n L : ℕ} (c : SpiderLegConfig n L) :
    Fintype.card (Option (Σ i : Fin L, Fin (c.legs i))) = n + 3 := by
  simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin, c.sum_legs]

/-- The degree of the centroid vertex `none` equals the number of leaves $L$. -/
theorem SpiderLegConfig.degree_centroid {n L : ℕ} (c : SpiderLegConfig n L) :
    c.graph.degree none = L := by
  have hmem : ∀ x : Option (Σ i : Fin L, Fin (c.legs i)),
      x ∈ c.graph.neighborFinset none ↔ ∃ i : Fin L, x = some ⟨i, ⟨0, c.one_le_leg i⟩⟩ := by
    rintro (none | ⟨i, ⟨k, hk⟩⟩)
    · simp
    · simp only [mem_neighborFinset, spiderGraph_adj_none_some,
        Option.some.injEq, Sigma.mk.injEq]
      refine ⟨fun hk0 ↦ ⟨i, rfl, ?_⟩, ?_⟩
      · cases hk0; exact heq_of_eq rfl
      · rintro ⟨j, rfl, hkj⟩; cases hkj; rfl
  have heq : c.graph.neighborFinset none =
      Finset.univ.image (fun i : Fin L ↦ some ⟨i, ⟨0, c.one_le_leg i⟩⟩) := by
    ext x
    simp only [hmem, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  rw [← card_neighborFinset_eq_degree, heq, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact congrArg Sigma.fst (Option.some.inj hij)

/-- The tip vertex `⟨i, ⟨legs i - 1, _⟩⟩` of each leg $i$ is a leaf of degree $1$. -/
theorem SpiderLegConfig.degree_leaf {n L : ℕ} (c : SpiderLegConfig n L) (i : Fin L) :
    c.graph.degree (some ⟨i, ⟨c.legs i - 1, Nat.sub_lt (c.one_le_leg i) zero_lt_one⟩⟩) = 1 := by
  have h1 := c.one_le_leg i
  let v : Option (Σ j : Fin L, Fin (c.legs j)) :=
    some ⟨i, ⟨c.legs i - 1, Nat.sub_lt h1 zero_lt_one⟩⟩
  let u : Option (Σ j : Fin L, Fin (c.legs j)) :=
    if h2 : c.legs i = 1 then none
    else some ⟨i, ⟨c.legs i - 2, by omega⟩⟩
  have hneigh : c.graph.neighborFinset v = {u} := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_singleton, v]
    rcases x with none | ⟨j, ⟨m, hm⟩⟩
    · simp only [spiderGraph_adj_some_none, u]
      split_ifs with h2 <;> simp <;> omega
    · simp only [spiderGraph_adj_some_some, u]
      split_ifs with h2
      · simp only [iff_false, not_and]
        intro hij; subst hij; omega
      · simp only [Option.some.injEq, Sigma.mk.injEq]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl, hm1 | hm2⟩
          · omega
          · refine ⟨rfl, heq_of_eq ?_⟩
            ext; dsimp; omega
        · rintro ⟨rfl, hmj⟩
          cases hmj
          exact ⟨rfl, Or.inr (by omega)⟩
  change c.graph.degree v = 1
  rw [← card_neighborFinset_eq_degree, hneigh, Finset.card_singleton]

/-- Every non-tip vertex `⟨i, ⟨k, _⟩⟩` (`k + 1 < legs i`) along leg $i$ is an internal node of
degree $2$. -/
theorem SpiderLegConfig.degree_internal {n L : ℕ} (c : SpiderLegConfig n L) (i : Fin L)
    (k : ℕ) (hk : k + 1 < c.legs i) :
    c.graph.degree (some ⟨i, ⟨k, Nat.lt_of_succ_lt hk⟩⟩) = 2 := by
  let v : Option (Σ j : Fin L, Fin (c.legs j)) := some ⟨i, ⟨k, Nat.lt_of_succ_lt hk⟩⟩
  let prev : Option (Σ j : Fin L, Fin (c.legs j)) :=
    if hk0 : k = 0 then none else some ⟨i, ⟨k - 1, by omega⟩⟩
  let nxt : Option (Σ j : Fin L, Fin (c.legs j)) := some ⟨i, ⟨k + 1, hk⟩⟩
  have hne : prev ≠ nxt := by
    dsimp [prev, nxt]
    split_ifs with hk0
    · simp
    · intro h
      have h1 := Option.some.inj h
      have h2 : (⟨i, ⟨k - 1, by omega⟩⟩ : Σ j : Fin L, Fin (c.legs j)).2.1 =
          (⟨i, ⟨k + 1, hk⟩⟩ : Σ j : Fin L, Fin (c.legs j)).2.1 := congrArg (fun p ↦ p.2.1) h1
      dsimp at h2
      omega
  have hneigh : c.graph.neighborFinset v = {prev, nxt} := by
    ext x
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, v]
    rcases x with none | ⟨j, ⟨m, hm⟩⟩
    · simp only [spiderGraph_adj_some_none, prev, nxt]
      split_ifs with hk0 <;> simp [hk0]
    · simp only [spiderGraph_adj_some_some, prev, nxt]
      refine ⟨?_, ?_⟩
      · rintro ⟨hij, hm1 | hm2⟩
        · cases hij
          right; simp only [Option.some.injEq, Sigma.mk.injEq]
          refine ⟨trivial, heq_of_eq ?_⟩; ext; dsimp; omega
        · cases hij
          left; dsimp; split_ifs with hk0
          · omega
          · simp only [Option.some.injEq, Sigma.mk.injEq]
            refine ⟨trivial, heq_of_eq ?_⟩; ext; dsimp; omega
      · rintro (hprev | hnxt)
        · dsimp at hprev; split_ifs at hprev with hk0
          simp only [Option.some.injEq, Sigma.mk.injEq] at hprev
          rcases hprev with ⟨rfl, hmj⟩; cases hmj
          exact ⟨rfl, Or.inr (by omega)⟩
        · simp only [Option.some.injEq, Sigma.mk.injEq] at hnxt
          rcases hnxt with ⟨rfl, hmj⟩; cases hmj
          exact ⟨rfl, Or.inl (by omega)⟩
  change c.graph.degree v = 2
  rw [← card_neighborFinset_eq_degree, hneigh, Finset.card_pair hne]

/-- Sum of any vertex-degree function $f(\deg_v)$ over all $n + 3$ vertices of a spider tree
with $L$ leaves splits into the centroid ($1$ node of degree $L$), $L$ leaves (degree $1$),
and $n + 2 - L$ internal nodes (degree $2$). -/
theorem SpiderLegConfig.sum_degree_fn {n L : ℕ} (c : SpiderLegConfig n L) (f : ℕ → ℝ) :
    (∑ v : Option (Σ i : Fin L, Fin (c.legs i)), f (c.graph.degree v)) =
      f L + (L : ℝ) * f 1 + ((n + 2 - L : ℕ) : ℝ) * f 2 := by
  have hL_le : L ≤ n + 2 := by
    calc L = ∑ _i : Fin L, 1 := by simp
      _ ≤ ∑ i : Fin L, c.legs i := Finset.sum_le_sum fun i _ ↦ c.one_le_leg i
      _ = n + 2 := c.sum_legs
  rw [Fintype.sum_option, c.degree_centroid, Fintype.sum_sigma]
  have hleg (i : Fin L) :
      (∑ k : Fin (c.legs i), f (c.graph.degree (some ⟨i, k⟩))) =
        f 1 + ((c.legs i - 1 : ℕ) : ℝ) * f 2 := by
    have h1 := c.one_le_leg i
    let tip : Fin (c.legs i) := ⟨c.legs i - 1, Nat.sub_lt h1 zero_lt_one⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ tip)]
    have htip_deg : c.graph.degree (some ⟨i, tip⟩) = 1 := c.degree_leaf i
    have hrest : ∑ k ∈ Finset.univ.erase tip, f (c.graph.degree (some ⟨i, k⟩)) =
        ∑ _k ∈ Finset.univ.erase tip, f 2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k.1 ≠ c.legs i - 1 := fun h ↦ by
        apply Finset.ne_of_mem_erase hk
        ext; exact h
      have hlt : k.1 + 1 < c.legs i := by have := k.2; omega
      rw [c.degree_internal i k.1 hlt]
    rw [htip_deg, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ tip),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hleg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsum_sub : ∑ i : Fin L, ((c.legs i - 1 : ℕ) : ℝ) = ((n + 2 - L : ℕ) : ℝ) := by
    have hnat : ∑ i : Fin L, (c.legs i - 1) = n + 2 - L := by
      have h1 : ∑ i : Fin L, ((c.legs i - 1) + 1) = ∑ i : Fin L, c.legs i :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (c.one_le_leg i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, c.sum_legs] at h1
      omega
    exact_mod_cast hnat
  rw [← Finset.sum_mul, hsum_sub]
  ring

/-- The number of edges in a stage-$n$ spider tree is $n + 2$. -/
theorem SpiderLegConfig.card_edges {n L : ℕ} (c : SpiderLegConfig n L) :
    #c.graph.edgeFinset = n + 2 := by
  have hL_le : L ≤ n + 2 := by
    calc L = ∑ _i : Fin L, 1 := by simp
      _ ≤ ∑ i : Fin L, c.legs i := Finset.sum_le_sum fun i _ ↦ c.one_le_leg i
      _ = n + 2 := c.sum_legs
  have hsum := c.sum_degree_fn (fun d ↦ (d : ℝ))
  rw [← Nat.cast_sum, sum_degrees_eq_twice_card_edges] at hsum
  have hnat : 2 * #c.graph.edgeFinset = 2 * (n + 2) := by
    have hreal : ((2 * #c.graph.edgeFinset : ℕ) : ℝ) = ((2 * (n + 2) : ℕ) : ℝ) := by
      push_cast at hsum ⊢
      linarith [show ((n + 2 - L : ℕ) : ℝ) = (n : ℝ) + 2 - (L : ℝ) by
        rw [Nat.cast_sub hL_le]; push_cast; ring]
    exact Nat.cast_injective hreal
  omega

/-! ### Degree-Based Topological Indices on Simple Graphs -/

section TopologicalIndices

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- General degree-based vertex topological index
$TI(G) = \sum_{v \in V} h(\deg_v)^\alpha$. -/
noncomputable def generalizedDegreeIndex (h : ℕ → ℝ) (α : ℝ) : ℝ :=
  ∑ v : V, (h (G.degree v)) ^ α

theorem generalizedDegreeIndex_def (h : ℕ → ℝ) (α : ℝ) :
    generalizedDegreeIndex G h α = ∑ v : V, (h (G.degree v)) ^ α := by
  unfold generalizedDegreeIndex; rfl

/-- The generalized Zagreb index $Z^g(G) = \sum_{v \in V} (\deg_v)^\alpha$. -/
noncomputable def generalizedZagrebIndex (α : ℝ) : ℝ :=
  generalizedDegreeIndex G (fun d ↦ (d : ℝ)) α

theorem generalizedZagrebIndex_def (α : ℝ) :
    generalizedZagrebIndex G α = ∑ v : V, ((G.degree v : ℝ)) ^ α := by
  unfold generalizedZagrebIndex generalizedDegreeIndex; rfl

/-- The Gordon–Scantlebury index $S(G) = \frac{1}{2} M_1(G) - |E(G)|$. -/
noncomputable def gordonScantleburyIndex : ℝ :=
  G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ)

theorem gordonScantleburyIndex_def :
    gordonScantleburyIndex G = G.firstZagrebIndex / 2 - (#G.edgeFinset : ℝ) := by
  unfold gordonScantleburyIndex; rfl

/-- The Platt index $P(G) = 2 S(G)$. -/
noncomputable def plattIndex : ℝ :=
  2 * gordonScantleburyIndex G

theorem plattIndex_def : plattIndex G = 2 * gordonScantleburyIndex G := by
  unfold plattIndex; rfl

/-- The degree-based Gini index of a finite graph, normalized over unordered vertex pairs:
$G(G) = \frac{\sum_{u, v \in V} |\deg_u - \deg_v|}{2 |V| \sum_{v \in V} \deg_v}$. -/
noncomputable def degreeGiniIndex : ℝ :=
  (∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)|) /
    (2 * (Fintype.card V : ℝ) * ∑ v : V, (G.degree v : ℝ))

theorem degreeGiniIndex_def :
    degreeGiniIndex G =
      (∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)|) /
        (2 * (Fintype.card V : ℝ) * ∑ v : V, (G.degree v : ℝ)) := by
  unfold degreeGiniIndex; rfl

/-- The degree-based Hoover index of a finite graph:
$H(G) = \frac{\sum_{v \in V} \bigl||V|\deg_v - 2|E(G)|\bigr|}{4|E(G)||V|}$. -/
noncomputable def degreeHooverIndex : ℝ :=
  (∑ v : V, |(Fintype.card V : ℝ) * (G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ)|) /
    (4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ))

theorem degreeHooverIndex_def :
    degreeHooverIndex G =
      (∑ v : V, |(Fintype.card V : ℝ) * (G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ)|) /
        (4 * (#G.edgeFinset : ℝ) * (Fintype.card V : ℝ)) := by
  unfold degreeHooverIndex; rfl

end TopologicalIndices

/-! ### Closed-Form Topological Index Evaluations on Spider Trees -/

/-- Closed-form general degree-based topological index on a stage-$n$ spider tree with $L$ leaves:
$TI(G) = h(L)^\alpha + (h(1)^\alpha - h(2)^\alpha) L + h(2)^\alpha (n + 2)$. -/
theorem SpiderLegConfig.generalizedDegreeIndex_eq {n L : ℕ} (c : SpiderLegConfig n L)
    (h : ℕ → ℝ) (α : ℝ) :
    generalizedDegreeIndex c.graph h α =
      (h L) ^ α + ((h 1) ^ α - (h 2) ^ α) * (L : ℝ) + (h 2) ^ α * ((n : ℝ) + 2) := by
  have hL_le : L ≤ n + 2 := by
    calc L = ∑ _i : Fin L, 1 := by simp
      _ ≤ ∑ i : Fin L, c.legs i := Finset.sum_le_sum fun i _ ↦ c.one_le_leg i
      _ = n + 2 := c.sum_legs
  rw [generalizedDegreeIndex_def, c.sum_degree_fn (fun d ↦ (h d) ^ α), Nat.cast_sub hL_le]
  push_cast
  ring

/-- Closed-form generalized Zagreb index on a stage-$n$ spider tree with $L$ leaves:
$Z^g(G) = L^\alpha + (1 - 2^\alpha) L + 2^\alpha (n + 2)$. -/
theorem SpiderLegConfig.generalizedZagrebIndex_eq {n L : ℕ} (c : SpiderLegConfig n L) (α : ℝ) :
    generalizedZagrebIndex c.graph α =
      (L : ℝ) ^ α + (1 - (2 : ℝ) ^ α) * (L : ℝ) + (2 : ℝ) ^ α * ((n : ℝ) + 2) := by
  rw [generalizedZagrebIndex_def, c.sum_degree_fn (fun d ↦ (d : ℝ) ^ α)]
  have hL_le : L ≤ n + 2 := by
    calc L = ∑ _i : Fin L, 1 := by simp
      _ ≤ ∑ i : Fin L, c.legs i := Finset.sum_le_sum fun i _ ↦ c.one_le_leg i
      _ = n + 2 := c.sum_legs
  rw [Nat.cast_sub hL_le]
  push_cast
  rw [Real.one_rpow]
  ring

/-- Closed-form first Zagreb index on a stage-$n$ spider tree with $L$ leaves:
$M_1(G) = L^2 - 3 L + 4(n + 2)$. -/
theorem SpiderLegConfig.firstZagrebIndex_eq {n L : ℕ} (c : SpiderLegConfig n L) :
    c.graph.firstZagrebIndex = (L : ℝ) ^ 2 - 3 * (L : ℝ) + 4 * ((n : ℝ) + 2) := by
  have hL_le : L ≤ n + 2 := by
    calc L = ∑ _i : Fin L, 1 := by simp
      _ ≤ ∑ i : Fin L, c.legs i := Finset.sum_le_sum fun i _ ↦ c.one_le_leg i
      _ = n + 2 := c.sum_legs
  rw [c.graph.firstZagrebIndex_eq_sum_degree_sq, c.sum_degree_fn (fun d ↦ (d : ℝ) ^ 2),
    Nat.cast_sub hL_le]
  push_cast
  ring

/-- Closed-form forgotten topological index on a stage-$n$ spider tree with $L$ leaves:
$F(G) = L^3 - 7 L + 8(n + 2)$. -/
theorem SpiderLegConfig.forgottenIndex_eq {n L : ℕ} (c : SpiderLegConfig n L) :
    c.graph.forgottenIndex = (L : ℝ) ^ 3 - 7 * (L : ℝ) + 8 * ((n : ℝ) + 2) := by
  have hL_le : L ≤ n + 2 := by
    calc L = ∑ _i : Fin L, 1 := by simp
      _ ≤ ∑ i : Fin L, c.legs i := Finset.sum_le_sum fun i _ ↦ c.one_le_leg i
      _ = n + 2 := c.sum_legs
  rw [c.graph.forgottenIndex_eq_sum_degree_cube, c.sum_degree_fn (fun d ↦ (d : ℝ) ^ 3),
    Nat.cast_sub hL_le]
  push_cast
  ring

/-- Closed-form degree-based Gini index on a stage-$n$ spider tree with $L \ge 3$ leaves:
$G(G) = \frac{-L^2 + (2n + 5) L - 2n - 4}{2(n + 3)(n + 2)}$. -/
theorem SpiderLegConfig.degreeGiniIndex_eq {n L : ℕ} (c : SpiderLegConfig n L) :
    degreeGiniIndex c.graph =
      (-(L : ℝ) ^ 2 + (2 * (n : ℝ) + 5) * (L : ℝ) - 2 * (n : ℝ) - 4) /
        (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr c.three_le_leaves
  have hL_le : L ≤ n + 2 := by
    calc L = ∑ _i : Fin L, 1 := by simp
      _ ≤ ∑ i : Fin L, c.legs i := Finset.sum_le_sum fun i _ ↦ c.one_le_leg i
      _ = n + 2 := c.sum_legs
  rw [degreeGiniIndex_def, c.card_vertices]
  have hsum_deg : ∑ v, (c.graph.degree v : ℝ) = 2 * ((n : ℝ) + 2) := by
    rw [← Nat.cast_sum, sum_degrees_eq_twice_card_edges, c.card_edges]
    push_cast; ring
  have hdouble :
      (∑ u, ∑ v, |(c.graph.degree u : ℝ) - (c.graph.degree v : ℝ)|) =
        2 * (-(L : ℝ) ^ 2 + (2 * (n : ℝ) + 5) * (L : ℝ) - 2 * (n : ℝ) - 4) := by
    have hinner (u : Option (Σ i : Fin L, Fin (c.legs i))) :
        (∑ v, |(c.graph.degree u : ℝ) - (c.graph.degree v : ℝ)|) =
          |(c.graph.degree u : ℝ) - (L : ℝ)| + (L : ℝ) * |(c.graph.degree u : ℝ) - 1| +
            ((n + 2 - L : ℕ) : ℝ) * |(c.graph.degree u : ℝ) - 2| := by
      simpa using c.sum_degree_fn (fun d ↦ |(c.graph.degree u : ℝ) - (d : ℝ)|)
    simp_rw [hinner]
    rw [c.sum_degree_fn (fun d ↦
      |(d : ℝ) - (L : ℝ)| + (L : ℝ) * |(d : ℝ) - 1| +
        ((n + 2 - L : ℕ) : ℝ) * |(d : ℝ) - 2|)]
    rw [Nat.cast_sub hL_le]
    push_cast
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (L : ℝ) - 1),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (L : ℝ) - 2),
      abs_of_nonpos (by linarith : (1 : ℝ) - (L : ℝ) ≤ 0),
      abs_of_nonpos (by linarith : (2 : ℝ) - (L : ℝ) ≤ 0)]
    norm_num
    ring
  rw [hdouble, hsum_deg]
  push_cast
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn3, hn2]

/-- Closed-form degree-based Hoover index on a stage-$n$ spider tree with $L \ge 3$ leaves:
$H(G) = \frac{(n + 1) L}{2(n + 3)(n + 2)}$. -/
theorem SpiderLegConfig.degreeHooverIndex_eq {n L : ℕ} (c : SpiderLegConfig n L) :
    degreeHooverIndex c.graph =
      (((n : ℝ) + 1) * (L : ℝ)) / (2 * ((n : ℝ) + 3) * ((n : ℝ) + 2)) := by
  have hL3 : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr c.three_le_leaves
  have hL_le : L ≤ n + 2 := by
    calc L = ∑ _i : Fin L, 1 := by simp
      _ ≤ ∑ i : Fin L, c.legs i := Finset.sum_le_sum fun i _ ↦ c.one_le_leg i
      _ = n + 2 := c.sum_legs
  rw [degreeHooverIndex_def, c.card_vertices, c.card_edges]
  push_cast
  have hsum :
      (∑ v, |((n : ℝ) + 3) * (c.graph.degree v : ℝ) - 2 * ((n : ℝ) + 2)|) =
        2 * (((n : ℝ) + 1) * (L : ℝ)) := by
    rw [c.sum_degree_fn (fun d ↦ |((n : ℝ) + 3) * (d : ℝ) - 2 * ((n : ℝ) + 2)|),
      Nat.cast_sub hL_le]
    push_cast
    rw [abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ ((n : ℝ) + 3) * (L : ℝ) - 2 * ((n : ℝ) + 2)),
      abs_of_nonpos (by nlinarith : ((n : ℝ) + 3) * 1 - 2 * ((n : ℝ) + 2) ≤ 0),
      abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ ((n : ℝ) + 3) * 2 - 2 * ((n : ℝ) + 2))]
    ring
  rw [hsum]
  have hn3 : (n : ℝ) + 3 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hn3, hn2]
  norm_num

/-! ### Random Spider Tree Evolutionary Model & Leaf Process -/

/-- Preferential attachment recruitment probability for the centroid at stage $n - 1$ when there are
$L_{n-1} \ge 3$ leaves: $\frac{L_{n-1}}{2 L_{n-1}} = \frac{1}{2}$. -/
theorem preferential_centroid_prob {L : ℕ} (hL : 3 ≤ L) :
    (L : ℝ) / (2 * (L : ℝ)) = 1 / 2 := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hL0]

/-- Preferential attachment recruitment probability for each individual leaf at stage $n - 1$ when
there are $L_{n-1} \ge 3$ leaves: $\frac{1}{2 L_{n-1}}$. -/
theorem preferential_leaf_prob {L : ℕ} (_hL : 3 ≤ L) :
    (1 : ℝ) / ((L : ℝ) + (L : ℝ) * 1) = 1 / (2 * (L : ℝ)) := by
  ring

/-- A stochastic leaf-count sequence $(L_n)_{n \ge 1}$ of a random spider tree with centroid
recruitment probability $p \in (0, 1)$: at every stage $n \ge 1$, $L_n = 3 + B_{n-1}$ where
$B_{n-1} \sim \mathrm{Bin}(n - 1, p)$ and $3 \le L_n(\omega) \le n + 2$. -/
structure IsRSTLeafProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : unitInterval) (L : ℕ → Ω → ℕ) : Prop where
  /-- The recruitment parameter satisfies $0 < p < 1$. -/
  p_pos : 0 < (p : ℝ)
  /-- The recruitment parameter satisfies $p < 1$. -/
  p_lt_one : (p : ℝ) < 1
  /-- Measurability of $L_n$ at every stage $n \ge 1$. -/
  measurable : ∀ n : ℕ, 1 ≤ n → Measurable (L n)
  /-- Structural spider-tree bounds $3 \le L_n(\omega) \le n + 2$ at every stage $n \ge 1$. -/
  bounds : ∀ n : ℕ, 1 ≤ n → ∀ ω : Ω, 3 ≤ L n ω ∧ L n ω ≤ n + 2
  /-- Binomial distribution $L_n - 3 \sim \mathrm{Bin}(n - 1, p)$ at every stage $n \ge 1$. -/
  hasLaw_sub_three : ∀ n : ℕ, 1 ≤ n →
    HasLaw (fun ω ↦ L n ω - 3) (ProbabilityTheory.binomial (n - 1) p) P

/-- Canonical infinite-product Bernoulli measure on `ℕ → ℕ` realizing the random spider tree
evolution with centroid recruitment probability $p \in (0, 1)$. -/
noncomputable def rstMeasure (p : unitInterval) : Measure (ℕ → ℕ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p)

theorem rstMeasure_def (p : unitInterval) :
    rstMeasure p =
      Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) := by
  unfold rstMeasure; rfl

instance instIsProbabilityMeasureRstMeasure (p : unitInterval) :
    IsProbabilityMeasure (rstMeasure p) := by
  rw [rstMeasure_def]
  infer_instance

/-- Canonical leaf-count process $L_n(\omega) = 3 + \sum_{i < n - 1} \min(\omega(i), 1)$ on
`ℕ → ℕ` (matching $3 + \sum_{i=1}^{n-1} \mathrm{Ber}(p)$ for $n \ge 1$). -/
def rstLeafCount (n : ℕ) (ω : ℕ → ℕ) : ℕ :=
  3 + ∑ i ∈ Finset.range (n - 1), min (ω i) 1

theorem rstLeafCount_apply (n : ℕ) (ω : ℕ → ℕ) :
    rstLeafCount n ω = 3 + ∑ i ∈ Finset.range (n - 1), min (ω i) 1 := by
  unfold rstLeafCount; rfl

private lemma hasLaw_min_one_bernoulli (p : unitInterval) :
    HasLaw (fun x : ℕ ↦ min x 1) (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p)
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) where
  aemeasurable := (measurable_id.min measurable_const).aemeasurable
  map_eq := by
    have hm : Measurable (fun x : ℕ ↦ min x 1) := by fun_prop
    rw [ProbabilityTheory.bernoulliMeasure_def, Measure.map_add _ _ hm,
      Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
      Measure.map_dirac' hm 1,
      Measure.map_dirac' hm 0]
    simp

/-- The canonical process `rstLeafCount` on `(ℕ → ℕ, rstMeasure p)` satisfies `IsRSTLeafProcess`
for every $0 < p < 1$. -/
theorem isRSTLeafProcess_canonical {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    IsRSTLeafProcess (rstMeasure p) p rstLeafCount where
  p_pos := hp0
  p_lt_one := hp1
  measurable n _ := by
    unfold rstLeafCount
    fun_prop
  bounds n hn ω := by
    refine ⟨by simp [rstLeafCount], ?_⟩
    have hsum : ∑ i ∈ Finset.range (n - 1), min (ω i) 1 ≤ n - 1 := by
      calc ∑ i ∈ Finset.range (n - 1), min (ω i) 1
          ≤ ∑ _i ∈ Finset.range (n - 1), (1 : ℕ) :=
            Finset.sum_le_sum fun _ _ ↦ Nat.min_le_right _ _
        _ = n - 1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    simp only [rstLeafCount]
    omega
  hasLaw_sub_three n _ := by
    rw [rstMeasure_def]
    have hind : iIndepFun (fun i (ω : ℕ → ℕ) ↦ min (ω i) 1)
        (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p)) :=
      iIndepFun_infinitePi (fun _ ↦ measurable_id.min measurable_const)
    have hind_fin : iIndepFun (fun i : Fin (n - 1) ↦ fun ω : ℕ → ℕ ↦ min (ω i.1) 1)
        (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p)) :=
      hind.precomp Fin.val_injective
    have hber (i : Fin (n - 1)) :
        HasLaw (fun ω : ℕ → ℕ ↦ min (ω i.1) 1)
          (ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p)
          (Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p)) :=
      (hasLaw_min_one_bernoulli p).comp
        (measurePreserving_eval_infinitePi
          (fun _ : ℕ ↦ ProbabilityTheory.bernoulliMeasure (1 : ℕ) 0 p) i.1).hasLaw
    have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_fin hber
    rw [Fintype.card_fin] at hsum
    have heq : (fun ω : ℕ → ℕ ↦ rstLeafCount n ω - 3) =
        (fun ω : ℕ → ℕ ↦ ∑ i : Fin (n - 1), min (ω i.1) 1) := by
      ext ω
      simp only [rstLeafCount, Nat.add_sub_cancel_left]
      exact (Fin.sum_univ_eq_sum_range (fun i ↦ min (ω i) 1) (n - 1)).symm
    rwa [heq]

/-- Constructive realization of a stage-$n$ spider leg configuration ($n \ge 1$) with $L$ leaves
whenever $3 \le L \le n + 2$: leg $0$ has length $n + 3 - L$ and legs $1, \dots, L - 1$ have
length $1$. -/
def mkSpiderLegConfig (n L : ℕ) (hL3 : 3 ≤ L) (hLn : L ≤ n + 2) : SpiderLegConfig n L where
  legs i := if i.1 = 0 then n + 3 - L else 1
  three_le_leaves := hL3
  one_le_leg i := by
    split_ifs <;> omega
  sum_legs := by
    have hLpos : 0 < L := by omega
    let i0 : Fin L := ⟨0, hLpos⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have h0 : (if i0.1 = 0 then n + 3 - L else 1) = n + 3 - L := rfl
    have hrest : ∑ i ∈ Finset.univ.erase i0, (if i.1 = 0 then n + 3 - L else 1) =
        ∑ _i ∈ Finset.univ.erase i0, 1 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.1 ≠ 0 := fun h ↦ Finset.ne_of_mem_erase hi (Fin.ext h)
      simp [hne]
    rw [h0, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- Every realization $\omega$ of the canonical RST process at stage $n \ge 1$ produces an explicit
spider tree configuration `rstConfig n ω` with `rstLeafCount n ω` leaves, $n + 3$ vertices, and
$n + 2$ edges. -/
def rstConfig {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (n : ℕ) (hn : 1 ≤ n) (ω : ℕ → ℕ) :
    SpiderLegConfig n (rstLeafCount n ω) :=
  mkSpiderLegConfig n (rstLeafCount n ω)
    ((isRSTLeafProcess_canonical hp0 hp1).bounds n hn ω).1
    ((isRSTLeafProcess_canonical hp0 hp1).bounds n hn ω).2

end

end Papers.arxiv_2204_10840
