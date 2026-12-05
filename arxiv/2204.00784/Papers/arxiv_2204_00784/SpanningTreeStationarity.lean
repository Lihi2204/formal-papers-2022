module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somenath Biswas, "Various proofs of the
   Fundamental Theorem of Markov Chains", arXiv:2204.00784, https://arxiv.org/abs/2204.00784.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import Papers.arxiv_2204_00784.StationaryExistence

/-!
# Graph-Theoretic Existence of Stationary Distributions via Upward Spanning Trees

This module formalizes Subsection 4.1.2 ("Stationarity using graph theoretic argument") of
Somenath Biswas, *"Various proofs of the Fundamental Theorem of Markov Chains"*
(`arXiv:2204.00784v1`), under standard Lean axioms.

Following Rajeeva Karandikar's proof (adapted from Freidlin--Wentzell), we model directed
edge-set upward spanning trees $\mathcal{T}(x)$, prove the canonical bijection with functional
rooted in-arborescences (`Matrix.IsInArborescence`), establish Karandikar's inflow-to-outflow and
outflow-to-inflow edge-exchange surgeries proving $A(y) = B(y)$ and characterizing both sets via
unicyclic spanning functional digraphs (`IsUnicyclicSpanningAt y`), deduce stationarity of the
tree-weight vector $\gamma(x) = W(\mathcal{T}(x))$, normalize to the stationary probability
distribution $\pi(x) = \gamma(x) / \sum_{y \in \Omega} \gamma(y)$, and match it with the
probabilistic return-time distribution from `Papers.«arxiv-2204.00784».StationaryExistence`.

## Main declarations

* **Inflow-outflow balance characterization**:
  * `Papers.«arxiv-2204.00784».isStationaryMeasure_iff_balance`: equivalence between stationarity
    and the inflow-outflow balance equation.
* **Upward spanning trees and weights**:
  * `Papers.«arxiv-2204.00784».IsUpwardSpanningTree`,
    `Papers.«arxiv-2204.00784».arborescenceEdges`,
    `Papers.«arxiv-2204.00784».isUpwardSpanningTree_arborescenceEdges`,
    `Papers.«arxiv-2204.00784».upwardSpanningTreeEquiv`,
    `Papers.«arxiv-2204.00784».IsUpwardSpanningTree.card_eq`,
    `Papers.«arxiv-2204.00784».IsUpwardSpanningTree.exists_incident_edge`,
    `Papers.«arxiv-2204.00784».IsUpwardSpanningTree.existsUnique_directed_path`: directed edge-set
    model of upward spanning trees and equivalence with `Matrix.IsInArborescence`.
  * `Papers.«arxiv-2204.00784».subgraphWeight`,
    `Papers.«arxiv-2204.00784».subgraphSetWeight`,
    `Papers.«arxiv-2204.00784».upwardSpanningTrees`,
    `Papers.«arxiv-2204.00784».gammaTreeWeight`,
    `Papers.«arxiv-2204.00784».gammaTreeWeight_eq_treeWeightSum`,
    `Papers.«arxiv-2204.00784».gammaTreeWeight_pos_of_isGraphIrreducible`: tree-weight function
    $\gamma(x)$ and positivity under irreducibility.
* **Karandikar's unicyclic edge-exchange proof and stationarity**:
  * `Papers.«arxiv-2204.00784».IsUnicyclicSpanningAt`,
    `Papers.«arxiv-2204.00784».IsUnicyclicSpanningAt.unique_cycle`,
    `Papers.«arxiv-2204.00784».surgery_inflow_to_outflow`,
    `Papers.«arxiv-2204.00784».surgery_outflow_to_inflow`,
    `Papers.«arxiv-2204.00784».inflowCycleSubgraphs`,
    `Papers.«arxiv-2204.00784».outflowCycleSubgraphs`,
    `Papers.«arxiv-2204.00784».inflowCycleSubgraphs_eq_outflowCycleSubgraphs`,
    `Papers.«arxiv-2204.00784».mem_outflowCycleSubgraphs_iff_isUnicyclicSpanningAt`,
    `Papers.«arxiv-2204.00784».mem_inflowCycleSubgraphs_iff_isUnicyclicSpanningAt`,
    `Papers.«arxiv-2204.00784».subgraphSetWeight_inflowCycleSubgraphs`,
    `Papers.«arxiv-2204.00784».subgraphSetWeight_outflowCycleSubgraphs`,
    `Papers.«arxiv-2204.00784».gammaTreeWeight_balance_eq`,
    `Papers.«arxiv-2204.00784».isStationaryMeasure_gammaTreeWeight`: explicit subgraph sets $A(y)$
    and $B(y)$, edge-exchange equality $A(y) = B(y)$, unicyclic functional digraph
    characterization, and stationarity of $\gamma$.
* **Normalization, return-time agreement, and normalization erratum witness**:
  * `Papers.«arxiv-2204.00784».treeStationaryDist`,
    `Papers.«arxiv-2204.00784».isProbDist_treeStationaryDist`,
    `Papers.«arxiv-2204.00784».isStationaryMeasure_treeStationaryDist`,
    `Papers.«arxiv-2204.00784».treeStationaryDist_pos`,
    `Papers.«arxiv-2204.00784».probStationaryDist_eq_treeStationaryDist`: repaired normalized
    distribution $\gamma(x) / \sum_y \gamma(y)$ and equality with `probStationaryDist`.
  * `Papers.«arxiv-2204.00784».unnormalizedTreeFormula`,
    `Papers.«arxiv-2204.00784».threeStateLazyUniform`,
    `Papers.«arxiv-2204.00784».gammaTreeWeight_threeStateLazyUniform`,
    `Papers.«arxiv-2204.00784».sum_unnormalizedTreeFormula_threeStateLazyUniform`,
    `Papers.«arxiv-2204.00784».not_isProbDist_unnormalizedTreeFormula_threeStateLazyUniform`:
    3-state ergodic counterexample to the product formula $\gamma(x) \sum_y \gamma(y)$.

## Source correspondence

* `markov-thm-5.tex`, Subsection 4.1.2 ("Stationarity using graph
  theoretic argument", lines 715–795):
  * Inflow-outflow balance equation, Eq. (6) (`\label{balance-condn}`): lines 724–739, formalized
    by `isStationaryMeasure_iff_balance`.
  * Directed graph $G_M$, upward spanning trees $\mathcal{T}(x)$, weights $W(H)$,
    $W(\mathcal{T}(x))$, and $\gamma(x)$: lines 740–763, formalized by `IsUpwardSpanningTree`,
    `upwardSpanningTreeEquiv`, `upwardSpanningTrees`, `subgraphWeight`, `subgraphSetWeight`,
    `gammaTreeWeight`, and `gammaTreeWeight_pos_of_isGraphIrreducible`.
  * Claim 8, sets $A$ and $B$, edge-exchange surgeries proving $A = B$, unicyclic digraph
    characterization, and stationarity of $\gamma$: lines 764–789, formalized by
    `inflowCycleSubgraphs`, `outflowCycleSubgraphs`, `surgery_inflow_to_outflow`,
    `surgery_outflow_to_inflow`, `inflowCycleSubgraphs_eq_outflowCycleSubgraphs`,
    `IsUnicyclicSpanningAt`, `gammaTreeWeight_balance_eq`, and
    `isStationaryMeasure_gammaTreeWeight`.
  * Normalization of $\gamma$ to a stationary distribution $\pi$: lines 791–795, formalized by
    `treeStationaryDist`, `isProbDist_treeStationaryDist`,
    `isStationaryMeasure_treeStationaryDist`, `treeStationaryDist_pos`, and
    `probStationaryDist_eq_treeStationaryDist`.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology ProbabilityTheory
open Filter Finset Function MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_00784

/-! ### 1. Upward spanning trees and Karandikar's balance proof -/

section GraphTheoreticStationarity

/-- Inflow-outflow balance characterization of stationarity: for a row-stochastic matrix $P$, a
function $\gamma : \Omega \to \mathbb{R}$ satisfies $\gamma P = \gamma$ if and only if
$\sum_{x \ne y} \gamma(x) P(x, y) = \sum_{x \ne y} \gamma(y) P(y, x)$ for every $y \in \Omega$. -/
theorem isStationaryMeasure_iff_balance {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (γ : Ω → ℝ) :
    IsStationaryMeasure P γ ↔
      ∀ y : Ω, ∑ x ∈ Finset.univ.erase y, γ x * P x y =
        ∑ x ∈ Finset.univ.erase y, γ y * P y x := by
  rw [isStationaryMeasure_iff, funext_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [Matrix.vecMul, dotProduct]
  have hL : ∑ x : Ω, γ x * P x y = γ y * P y y + ∑ x ∈ Finset.univ.erase y, γ x * P x y :=
    (Finset.add_sum_erase Finset.univ (fun x ↦ γ x * P x y) (Finset.mem_univ y)).symm
  have hR : γ y = γ y * P y y + ∑ x ∈ Finset.univ.erase y, γ y * P y x := by
    calc γ y = γ y * 1 := (mul_one _).symm
      _ = γ y * ∑ x : Ω, P y x := by rw [hP.row_sum y]
      _ = ∑ x : Ω, γ y * P y x := Finset.mul_sum _ _ _
      _ = γ y * P y y + ∑ x ∈ Finset.univ.erase y, γ y * P y x :=
        (Finset.add_sum_erase Finset.univ (fun x ↦ γ y * P y x) (Finset.mem_univ y)).symm
  constructor <;> intro h <;> linarith

/-- A directed edge set $\tau \subseteq \Omega \times \Omega$ is an *upward spanning tree* rooted
at $x \in \Omega$ if $x$ has outdegree $0$ in $\tau$, every vertex $v \ne x$ has outdegree $1$ in
$\tau$, and from every vertex $v \ne x$ there is a directed path to $x$ along edges of $\tau$. -/
def IsUpwardSpanningTree {Ω : Type*} (x : Ω) (τ : Finset (Ω × Ω)) : Prop :=
  (∀ w : Ω, (x, w) ∉ τ) ∧
    (∀ v : Ω, v ≠ x → ∃! w : Ω, (v, w) ∈ τ) ∧
    (∀ v : Ω, v ≠ x → Relation.ReflTransGen (fun u w ↦ (u, w) ∈ τ) v x)

/-- Definitional unfolding of `IsUpwardSpanningTree`. -/
lemma isUpwardSpanningTree_def {Ω : Type*} (x : Ω) (τ : Finset (Ω × Ω)) :
    IsUpwardSpanningTree x τ =
      ((∀ w : Ω, (x, w) ∉ τ) ∧ (∀ v : Ω, v ≠ x → ∃! w : Ω, (v, w) ∈ τ) ∧
        (∀ v : Ω, v ≠ x → Relation.ReflTransGen (fun u w ↦ (u, w) ∈ τ) v x)) := by rfl

/-- Equivalence characterization of `IsUpwardSpanningTree`. -/
@[simp, grind =]
lemma isUpwardSpanningTree_iff {Ω : Type*} {x : Ω} {τ : Finset (Ω × Ω)} :
    IsUpwardSpanningTree x τ ↔
      (∀ w : Ω, (x, w) ∉ τ) ∧ (∀ v : Ω, v ≠ x → ∃! w : Ω, (v, w) ∈ τ) ∧
        (∀ v : Ω, v ≠ x → Relation.ReflTransGen (fun u w ↦ (u, w) ∈ τ) v x) := by rfl

/-- Directed edge set associated to a map $f : \Omega \to \Omega$ with root $x$: the image of
$\Omega \setminus \{x\}$ under $v \mapsto (v, f(v))$. -/
def arborescenceEdges {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x : Ω) (f : Ω → Ω) :
    Finset (Ω × Ω) := (Finset.univ.erase x).image fun v ↦ (v, f v)

/-- Definitional unfolding of `arborescenceEdges`. -/
lemma arborescenceEdges_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x : Ω) (f : Ω → Ω) :
    arborescenceEdges x f = (Finset.univ.erase x).image fun v ↦ (v, f v) := by rfl

/-- Membership characterization for `arborescenceEdges`. -/
@[simp, grind =]
lemma mem_arborescenceEdges_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {x : Ω} {f : Ω → Ω}
    {e : Ω × Ω} : e ∈ arborescenceEdges x f ↔ e.1 ≠ x ∧ f e.1 = e.2 := by
  rcases e with ⟨u, w⟩
  simp only [arborescenceEdges_def, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
    and_true, Prod.mk.injEq]
  exact ⟨fun ⟨v, hvx, hvu, hfv⟩ ↦ ⟨hvu ▸ hvx, hvu ▸ hfv⟩,
    fun ⟨hux, hfu⟩ ↦ ⟨u, hux, rfl, hfu⟩⟩

private lemma reflTransGen_arborescenceEdges_of_min_hit {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {x : Ω} {f : Ω → Ω} :
    ∀ (k : ℕ) (v : Ω), f^[k] v = x → (∀ t < k, f^[t] v ≠ x) →
      Relation.ReflTransGen (fun u w ↦ (u, w) ∈ arborescenceEdges x f) v x
  | 0, _, hv, _ => hv ▸ Relation.ReflTransGen.refl
  | k + 1, v, hv, hmin =>
    Relation.ReflTransGen.head (mem_arborescenceEdges_iff.mpr ⟨hmin 0 (Nat.zero_lt_succ k), rfl⟩) <|
      reflTransGen_arborescenceEdges_of_min_hit k (f v)
        (by rwa [← Function.iterate_succ_apply])
        (fun t ht ↦ by simpa [Function.iterate_succ_apply] using hmin (t + 1) (Nat.succ_lt_succ ht))

/-- Every rooted in-arborescence $f$ (`Matrix.IsInArborescence x f`) induces an upward spanning
tree `arborescenceEdges x f` rooted at $x$. -/
theorem isUpwardSpanningTree_arborescenceEdges {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {x : Ω}
    {f : Ω → Ω} (hf : Matrix.IsInArborescence x f) :
    IsUpwardSpanningTree x (arborescenceEdges x f) := by
  classical
  obtain ⟨_, hreach⟩ := (Matrix.isInArborescence_iff x f).mp hf
  refine ⟨fun _ ↦ by simp, fun v hvx ↦ ⟨f v, by simp [hvx], fun w hw ↦ ?_⟩, fun v _ ↦ ?_⟩
  · exact (mem_arborescenceEdges_iff.mp hw).2.symm
  · exact reflTransGen_arborescenceEdges_of_min_hit (Nat.find (hreach v)) v
      (Nat.find_spec (hreach v)) (fun t ht ↦ Nat.find_min (hreach v) ht)

private noncomputable def treeToFunc {Ω : Type*} [DecidableEq Ω] (x : Ω)
    (τ : Finset (Ω × Ω)) (hτ : IsUpwardSpanningTree x τ) (v : Ω) : Ω :=
  if hv : v = x then x else (hτ.2.1 v hv).choose

private lemma treeToFunc_root {Ω : Type*} [DecidableEq Ω] {x : Ω} {τ : Finset (Ω × Ω)}
    (hτ : IsUpwardSpanningTree x τ) : treeToFunc x τ hτ x = x := by simp [treeToFunc]

private lemma treeToFunc_mem_of_ne {Ω : Type*} [DecidableEq Ω] {x v : Ω} {τ : Finset (Ω × Ω)}
    (hτ : IsUpwardSpanningTree x τ) (hv : v ≠ x) : (v, treeToFunc x τ hτ v) ∈ τ := by
  simp only [treeToFunc, hv, ↓reduceDIte]; exact (hτ.2.1 v hv).choose_spec.1

private lemma eq_treeToFunc_of_mem {Ω : Type*} [DecidableEq Ω] {x v w : Ω} {τ : Finset (Ω × Ω)}
    (hτ : IsUpwardSpanningTree x τ) (hvw : (v, w) ∈ τ) : v ≠ x ∧ treeToFunc x τ hτ v = w := by
  have hv : v ≠ x := fun hvx ↦ hτ.1 w (hvx ▸ hvw)
  refine ⟨hv, ?_⟩
  simp only [treeToFunc, hv, ↓reduceDIte]; exact ((hτ.2.1 v hv).choose_spec.2 w hvw).symm

private lemma isInArborescence_treeToFunc {Ω : Type*} [DecidableEq Ω] {x : Ω}
    {τ : Finset (Ω × Ω)} (hτ : IsUpwardSpanningTree x τ) :
    Matrix.IsInArborescence x (treeToFunc x τ hτ) := by
  rw [Matrix.isInArborescence_iff]
  refine ⟨treeToFunc_root hτ, fun v ↦ ?_⟩
  by_cases hv : v = x
  · exact ⟨0, hv⟩
  · refine Relation.ReflTransGen.head_induction_on (hτ.2.2 v hv) ⟨0, rfl⟩ ?_
    intro a b hab _ ⟨k, hk⟩
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, (eq_treeToFunc_of_mem hτ hab).2, hk]⟩

private lemma arborescenceEdges_treeToFunc {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {x : Ω}
    {τ : Finset (Ω × Ω)} (hτ : IsUpwardSpanningTree x τ) :
    arborescenceEdges x (treeToFunc x τ hτ) = τ := by
  ext ⟨u, w⟩; rw [mem_arborescenceEdges_iff]; dsimp only
  exact ⟨fun ⟨hux, hfu⟩ ↦ hfu ▸ treeToFunc_mem_of_ne hτ hux,
    fun huw ↦ eq_treeToFunc_of_mem hτ huw⟩

/-- Canonical bijection between edge-set upward spanning trees `{τ // IsUpwardSpanningTree x τ}`
and functional rooted in-arborescences `{f : Ω → Ω // Matrix.IsInArborescence x f}`. -/
noncomputable def upwardSpanningTreeEquiv {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (x : Ω) :
    {τ : Finset (Ω × Ω) // IsUpwardSpanningTree x τ} ≃
      {f : Ω → Ω // Matrix.IsInArborescence x f} where
  toFun τ := ⟨treeToFunc x τ.1 τ.2, isInArborescence_treeToFunc τ.2⟩
  invFun f := ⟨arborescenceEdges x f.1, isUpwardSpanningTree_arborescenceEdges f.2⟩
  left_inv τ := Subtype.ext (arborescenceEdges_treeToFunc τ.2)
  right_inv f := Subtype.ext <| funext fun v ↦ by
    by_cases hv : v = x
    · subst hv
      exact (treeToFunc_root (isUpwardSpanningTree_arborescenceEdges f.2)).trans
        ((Matrix.isInArborescence_iff v f.1).mp f.2).1.symm
    · exact (eq_treeToFunc_of_mem (isUpwardSpanningTree_arborescenceEdges f.2)
        (mem_arborescenceEdges_iff.mpr ⟨hv, rfl⟩)).2

/-- Every upward spanning tree on a finite state space $\Omega$ contains $|\Omega| - 1$ edges. -/
theorem IsUpwardSpanningTree.card_eq {Ω : Type*} [Fintype Ω] {x : Ω}
    {τ : Finset (Ω × Ω)} (hτ : IsUpwardSpanningTree x τ) :
    τ.card = Fintype.card Ω - 1 := by
  classical
  rw [← arborescenceEdges_treeToFunc hτ, arborescenceEdges_def,
    Finset.card_image_of_injective _ fun _ _ huv ↦ (Prod.mk.inj huv).1,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]

/-- Spanning property on nontrivial state spaces: when $|\Omega| \ge 2$, every vertex $u \in \Omega$
is incident to at least one edge of any upward spanning tree $\tau$. -/
theorem IsUpwardSpanningTree.exists_incident_edge {Ω : Type*} [Nontrivial Ω] {x : Ω}
    {τ : Finset (Ω × Ω)} (hτ : IsUpwardSpanningTree x τ) (u : Ω) :
    ∃ e ∈ τ, e.1 = u ∨ e.2 = u := by
  by_cases hux : u = x
  · subst hux
    obtain ⟨v, hv⟩ := exists_ne u
    cases Relation.ReflTransGen.cases_tail (hτ.2.2 v hv) with
    | inl hvu => exact (hv hvu.symm).elim
    | inr hex => obtain ⟨w, _, hwu⟩ := hex; exact ⟨(w, u), hwu, Or.inr rfl⟩
  · obtain ⟨w, hw, _⟩ := hτ.2.1 u hux; exact ⟨(u, w), hw, Or.inl rfl⟩

/-- In any upward spanning tree $\tau$ rooted at $x$, no edge is a self-loop. -/
lemma IsUpwardSpanningTree.ne_of_mem {Ω : Type*} {x u w : Ω} {τ : Finset (Ω × Ω)}
    (hτ : IsUpwardSpanningTree x τ) (huw : (u, w) ∈ τ) : w ≠ u := by
  classical
  obtain ⟨hux, hfu⟩ := eq_treeToFunc_of_mem hτ huw
  exact hfu ▸ (isInArborescence_treeToFunc hτ).ne_self_of_ne hux

/-- Uniqueness of directed paths in an upward spanning tree: for every $v \ne x$, there exists a
unique directed trajectory `(k, p)` along edges of $\tau$ from $v$ to $x$, and $k \ge 1$. -/
theorem IsUpwardSpanningTree.existsUnique_directed_path {Ω : Type*} {x v : Ω}
    {τ : Finset (Ω × Ω)} (hτ : IsUpwardSpanningTree x τ) (hvx : v ≠ x) :
    ∃! p : Σ k : ℕ, Fin (k + 1) → Ω,
      0 < p.1 ∧ p.2 0 = v ∧ p.2 (Fin.last p.1) = x ∧
        ∀ i : Fin p.1, (p.2 i.castSucc, p.2 i.succ) ∈ τ := by
  classical
  let f := treeToFunc x τ hτ
  obtain ⟨_, hreach⟩ := (Matrix.isInArborescence_iff x f).mp (isInArborescence_treeToFunc hτ)
  let k := Nat.find (hreach v)
  have hk_eq : f^[k] v = x := Nat.find_spec (hreach v)
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hvx (by simpa [hk0] using hk_eq)
  have hk_min : ∀ t < k, f^[t] v ≠ x := fun t ht ↦ Nat.find_min (hreach v) ht
  refine ⟨⟨k, fun i ↦ f^[i.val] v⟩, ⟨hk_pos, rfl, hk_eq, fun i ↦ ?_⟩, ?_⟩
  · simp only [Fin.val_castSucc, Fin.val_succ, Function.iterate_succ_apply']
    exact treeToFunc_mem_of_ne hτ (hk_min i.val i.isLt)
  · rintro ⟨m, q⟩ ⟨_, hq0, hqlast, hqstep⟩
    have hind : ∀ n (hn : n ≤ m), q ⟨n, Nat.lt_succ_of_le hn⟩ = f^[n] v ∧
        (n < m → q ⟨n, Nat.lt_succ_of_le hn⟩ ≠ x) := by
      intro n
      induction n with
      | zero => exact fun _ ↦ ⟨hq0, fun hm0 ↦ (eq_treeToFunc_of_mem hτ (hqstep ⟨0, hm0⟩)).1⟩
      | succ n ih =>
        intro hn
        obtain ⟨hn_eq, _⟩ := ih (Nat.le_of_succ_le hn)
        have hstep_eq : q ⟨n + 1, Nat.lt_succ_of_le hn⟩ = f^[n + 1] v := by
          rw [Function.iterate_succ_apply', ← hn_eq]
          exact (eq_treeToFunc_of_mem hτ (hqstep ⟨n, hn⟩)).2.symm
        exact ⟨hstep_eq, fun hlt ↦ (eq_treeToFunc_of_mem hτ (hqstep ⟨n + 1, hlt⟩)).1⟩
    have hfm : f^[m] v = x := (hind m le_rfl).1.symm.trans hqlast
    have hmk : m = k := le_antisymm
      (by by_contra hgt; push Not at hgt
          exact (hind k (Nat.le_of_lt hgt)).2 hgt ((hind k (Nat.le_of_lt hgt)).1.trans hk_eq))
      (Nat.find_min' (hreach v) hfm)
    subst hmk
    exact Sigma.ext rfl (heq_of_eq (funext fun i ↦ (hind i.val (Fin.is_le i)).1))

/-- Product weight $W(H) = \prod_{(u, v) \in H} P(u, v)$ of a directed subgraph $H$. -/
def subgraphWeight {Ω : Type*} (P : Matrix Ω Ω ℝ) (H : Finset (Ω × Ω)) : ℝ :=
  ∏ e ∈ H, P e.1 e.2

/-- Definitional unfolding of `subgraphWeight`. -/
lemma subgraphWeight_def {Ω : Type*} (P : Matrix Ω Ω ℝ) :
    subgraphWeight P = fun H : Finset (Ω × Ω) ↦ ∏ e ∈ H, P e.1 e.2 := by rfl

/-- Evaluation of `subgraphWeight`. -/
@[simp, grind =]
lemma subgraphWeight_apply {Ω : Type*} (P : Matrix Ω Ω ℝ) (H : Finset (Ω × Ω)) :
    subgraphWeight P H = ∏ e ∈ H, P e.1 e.2 := by rfl

/-- Sum weight $W(S) = \sum_{H \in S} W(H)$ of a finite set of directed subgraphs. -/
def subgraphSetWeight {Ω : Type*} (P : Matrix Ω Ω ℝ) (S : Finset (Finset (Ω × Ω))) : ℝ :=
  ∑ H ∈ S, subgraphWeight P H

/-- Definitional unfolding of `subgraphSetWeight`. -/
lemma subgraphSetWeight_def {Ω : Type*} (P : Matrix Ω Ω ℝ) :
    subgraphSetWeight P = fun S : Finset (Finset (Ω × Ω)) ↦ ∑ H ∈ S, subgraphWeight P H := by rfl

/-- Evaluation of `subgraphSetWeight`. -/
@[simp, grind =]
lemma subgraphSetWeight_apply {Ω : Type*} (P : Matrix Ω Ω ℝ) (S : Finset (Finset (Ω × Ω))) :
    subgraphSetWeight P S = ∑ H ∈ S, subgraphWeight P H := by rfl

/-- Karandikar's unicyclic spanning digraph predicate at $y \in \Omega$: every vertex has outdegree
exactly $1$ in $H$, there is no self-loop at $y$, $y$ lies on a directed cycle of length at least
$2$ in $H$, and every vertex reaches $y$ along directed edges of $H$. -/
def IsUnicyclicSpanningAt {Ω : Type*} (y : Ω) (H : Finset (Ω × Ω)) : Prop :=
  (∀ v : Ω, ∃! w : Ω, (v, w) ∈ H) ∧ (y, y) ∉ H ∧
    (∃ z : Ω, (y, z) ∈ H ∧ Relation.ReflTransGen (fun u w ↦ (u, w) ∈ H) z y) ∧
    (∀ v : Ω, Relation.ReflTransGen (fun u w ↦ (u, w) ∈ H) v y)

/-- Definitional unfolding of `IsUnicyclicSpanningAt`. -/
lemma isUnicyclicSpanningAt_def {Ω : Type*} (y : Ω) (H : Finset (Ω × Ω)) :
    IsUnicyclicSpanningAt y H =
      ((∀ v : Ω, ∃! w : Ω, (v, w) ∈ H) ∧ (y, y) ∉ H ∧
        (∃ z : Ω, (y, z) ∈ H ∧ Relation.ReflTransGen (fun u w ↦ (u, w) ∈ H) z y) ∧
        (∀ v : Ω, Relation.ReflTransGen (fun u w ↦ (u, w) ∈ H) v y)) := by rfl

/-- Equivalence characterization of `IsUnicyclicSpanningAt`. -/
@[simp, grind =]
lemma isUnicyclicSpanningAt_iff {Ω : Type*} {y : Ω} {H : Finset (Ω × Ω)} :
    IsUnicyclicSpanningAt y H ↔
      (∀ v : Ω, ∃! w : Ω, (v, w) ∈ H) ∧ (y, y) ∉ H ∧
        (∃ z : Ω, (y, z) ∈ H ∧ Relation.ReflTransGen (fun u w ↦ (u, w) ∈ H) z y) ∧
        (∀ v : Ω, Relation.ReflTransGen (fun u w ↦ (u, w) ∈ H) v y) := by rfl

/-- Uniqueness of the cycle in a digraph satisfying `IsUnicyclicSpanningAt y H`: any vertex $u$
lying on any non-empty directed closed walk in $H$ is mutually reachable with $y$ (so $H$ has
only one cycle, and that cycle contains $y$). -/
theorem IsUnicyclicSpanningAt.unique_cycle {Ω : Type*} {y u v : Ω} {H : Finset (Ω × Ω)}
    (hH : IsUnicyclicSpanningAt y H) (huv : (u, v) ∈ H)
    (hvu : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ H) v u) :
    Relation.ReflTransGen (fun a b ↦ (a, b) ∈ H) u y ∧
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ H) y u := by
  refine ⟨hH.2.2.2 u, ?_⟩
  have hstep : ∀ {a b : Ω}, Relation.ReflTransGen (fun c d ↦ (c, d) ∈ H) a u → (a, b) ∈ H →
      Relation.ReflTransGen (fun c d ↦ (c, d) ∈ H) b u := by
    intro a b hau hab
    cases Relation.ReflTransGen.cases_head hau with
    | inl hau_eq => subst hau_eq; exact ((hH.1 a).unique hab huv) ▸ hvu
    | inr hex => obtain ⟨b', hab', hb'u⟩ := hex; exact ((hH.1 a).unique hab hab') ▸ hb'u
  have hprop : ∀ {a b : Ω}, Relation.ReflTransGen (fun c d ↦ (c, d) ∈ H) a b →
      Relation.ReflTransGen (fun c d ↦ (c, d) ∈ H) a u →
      Relation.ReflTransGen (fun c d ↦ (c, d) ∈ H) b u := by
    intro a b hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact id
    | head hac _ ih => exact fun hau ↦ ih (hstep hau hac)
  exact hprop (hH.2.2.2 u) Relation.ReflTransGen.refl

private lemma reflTransGen_mono_subset {Ω : Type*} {H₁ H₂ : Finset (Ω × Ω)} (hsub : H₁ ⊆ H₂)
    {a b : Ω} (h : Relation.ReflTransGen (fun u w ↦ (u, w) ∈ H₁) a b) :
    Relation.ReflTransGen (fun u w ↦ (u, w) ∈ H₂) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact ih.tail (hsub hab)

/-- Karandikar's inflow-to-outflow edge-exchange surgery: given $x \ne y$, an upward spanning tree
$\tau \in \mathcal{T}(x)$, and the unique outgoing edge $(y, z) \in \tau$ from $y$, we have
$z \ne y$, removing $(y, z)$ and adding $(x, y)$ yields an upward spanning tree rooted at $y$, and
re-inserting $(y, z)$ recovers $\tau \cup \{(x, y)\}$. -/
theorem surgery_inflow_to_outflow {Ω : Type*} [DecidableEq Ω] {x y z : Ω}
    {τ : Finset (Ω × Ω)} (hxy : x ≠ y) (hτ : IsUpwardSpanningTree x τ) (hyz : (y, z) ∈ τ) :
    z ≠ y ∧
      IsUpwardSpanningTree y (insert (x, y) (τ.erase (y, z))) ∧
      insert (y, z) (insert (x, y) (τ.erase (y, z))) = insert (x, y) τ := by
  have hzy : z ≠ y := hτ.ne_of_mem hyz
  set τ' := insert (x, y) (τ.erase (y, z))
  have hy_out : ∀ w : Ω, (y, w) ∉ τ' := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with heq | her
    · exact hxy (Prod.mk.inj heq).1.symm
    · obtain ⟨hne, hwτ⟩ := Finset.mem_erase.mp her
      exact hne (congrArg (Prod.mk y) ((hτ.2.1 y hxy.symm).unique hwτ hyz))
  have hv_out : ∀ v : Ω, v ≠ y → ∃! w : Ω, (v, w) ∈ τ' := fun v hvy ↦ by
    by_cases hvx : v = x
    · subst hvx
      refine ⟨y, Finset.mem_insert_self _ _, fun w hw ↦ ?_⟩
      rcases Finset.mem_insert.mp hw with heq | her
      · exact (Prod.mk.inj heq).2
      · exact (hτ.1 w (Finset.mem_of_mem_erase her)).elim
    · obtain ⟨w, hw, huniq⟩ := hτ.2.1 v hvx
      have hw' : (v, w) ∈ τ' := Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun heq ↦ hvy (Prod.mk.inj heq).1, hw⟩)
      refine ⟨w, hw', fun w' hw' ↦ huniq w' ?_⟩
      rcases Finset.mem_insert.mp hw' with heq | her
      · exact (hvx (Prod.mk.inj heq).1).elim
      · exact Finset.mem_of_mem_erase her
  have hpath : ∀ a : Ω, Relation.ReflTransGen (fun u w ↦ (u, w) ∈ τ) a x →
      Relation.ReflTransGen (fun u w ↦ (u, w) ∈ τ') a y := fun a hax ↦ by
    induction hax using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.single (Finset.mem_insert_self (x, y) _)
    | @head a b hab _ ih =>
      by_cases hay : a = y
      · subst hay; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun heq ↦ hay (Prod.mk.inj heq).1, hab⟩)) ih
  refine ⟨hzy, ⟨hy_out, hv_out, fun v _ ↦ ?_⟩, ?_⟩
  · by_cases hvx : v = x
    · subst hvx; exact Relation.ReflTransGen.single (Finset.mem_insert_self (v, y) _)
    · exact hpath v (hτ.2.2 v hvx)
  · rw [Finset.insert_comm, Finset.insert_erase hyz]

/-- Karandikar's outflow-to-inflow edge-exchange surgery: given $w \ne y$ and an upward spanning
tree $\tau \in \mathcal{T}(y)$, there exists a vertex $u \ne y$ on the directed path from $w$ to
$y$ in $\tau$ immediately preceding $y$ (so $(u, y) \in \tau$) such that deleting $(u, y)$ and
adding $(y, w)$ produces an upward spanning tree rooted at $u$, and re-inserting $(u, y)$ recovers
$\tau \cup \{(y, w)\}$. -/
theorem surgery_outflow_to_inflow {Ω : Type*} [DecidableEq Ω] {y w : Ω}
    {τ : Finset (Ω × Ω)} (hwy : w ≠ y) (hτ : IsUpwardSpanningTree y τ) :
    ∃ u : Ω, u ≠ y ∧ (u, y) ∈ τ ∧
      Relation.ReflTransGen (fun a b ↦ (a, b) ∈ τ) w u ∧
      IsUpwardSpanningTree u (insert (y, w) (τ.erase (u, y))) ∧
      insert (u, y) (insert (y, w) (τ.erase (u, y))) = insert (y, w) τ := by
  have hex_u : ∃ u : Ω, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ τ) w u ∧ (u, y) ∈ τ := by
    cases Relation.ReflTransGen.cases_tail (hτ.2.2 w hwy) with
    | inl h => exact (hwy h.symm).elim
    | inr h => exact h
  obtain ⟨u, hwu, huy_mem⟩ := hex_u
  have huy : u ≠ y := fun heq ↦ hτ.1 y (heq ▸ huy_mem)
  set τ' := insert (y, w) (τ.erase (u, y))
  have hu_out : ∀ b : Ω, (u, b) ∉ τ' := fun b hb ↦ by
    rcases Finset.mem_insert.mp hb with heq | her
    · exact huy (Prod.mk.inj heq).1
    · obtain ⟨hne, hbτ⟩ := Finset.mem_erase.mp her
      exact hne (congrArg (Prod.mk u) ((hτ.2.1 u huy).unique hbτ huy_mem))
  have hv_out : ∀ v : Ω, v ≠ u → ∃! b : Ω, (v, b) ∈ τ' := fun v hvu ↦ by
    by_cases hvy : v = y
    · subst hvy
      refine ⟨w, Finset.mem_insert_self _ _, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with heq | her
      · exact (Prod.mk.inj heq).2
      · exact (hτ.1 b (Finset.mem_of_mem_erase her)).elim
    · obtain ⟨b, hb, huniq⟩ := hτ.2.1 v hvy
      have hb' : (v, b) ∈ τ' := Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun heq ↦ hvu (Prod.mk.inj heq).1, hb⟩)
      refine ⟨b, hb', fun b' hb' ↦ huniq b' ?_⟩
      rcases Finset.mem_insert.mp hb' with heq | her
      · exact (hvy (Prod.mk.inj heq).1).elim
      · exact Finset.mem_of_mem_erase her
  have htrim_u : ∀ a : Ω, Relation.ReflTransGen (fun c d ↦ (c, d) ∈ τ) a u →
      Relation.ReflTransGen (fun c d ↦ (c, d) ∈ τ') a u := fun a hau ↦ by
    induction hau using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | @head a b hab _ ih =>
      by_cases hau_eq : a = u
      · subst hau_eq; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun heq ↦ hau_eq (Prod.mk.inj heq).1, hab⟩)) ih
  have hyu' : Relation.ReflTransGen (fun c d ↦ (c, d) ∈ τ') y u :=
    Relation.ReflTransGen.head (Finset.mem_insert_self (y, w) _) (htrim_u w hwu)
  have hpath : ∀ a : Ω, Relation.ReflTransGen (fun c d ↦ (c, d) ∈ τ) a y →
      Relation.ReflTransGen (fun c d ↦ (c, d) ∈ τ') a u := fun a hay ↦ by
    induction hay using Relation.ReflTransGen.head_induction_on with
    | refl => exact hyu'
    | @head a b hab _ ih =>
      by_cases hau_eq : a = u
      · subst hau_eq; exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.head (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun heq ↦ hau_eq (Prod.mk.inj heq).1, hab⟩)) ih
  refine ⟨u, huy, huy_mem, hwu, ⟨hu_out, hv_out, fun v _ ↦ ?_⟩, ?_⟩
  · by_cases hvy : v = y
    · subst hvy; exact hyu'
    · exact hpath v (hτ.2.2 v hvy)
  · rw [Finset.insert_comm, Finset.insert_erase huy_mem]

private lemma iterate_eq_of_forall_ne {Ω : Type*} {f g : Ω → Ω} (v : Ω) :
    ∀ k : ℕ, (∀ t < k, g (f^[t] v) = f (f^[t] v)) → g^[k] v = f^[k] v
  | 0, _ => rfl
  | k + 1, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_eq_of_forall_ne v k fun t ht ↦ h t (Nat.lt_succ_of_lt ht), h k (Nat.lt_succ_self k)]

private lemma insert_inflow_inj {Ω : Type*} [Finite Ω] [DecidableEq Ω] {y x₁ x₂ : Ω}
    {τ₁ τ₂ : Finset (Ω × Ω)} (_hx₁ : x₁ ≠ y) (hτ₁ : IsUpwardSpanningTree x₁ τ₁)
    (_hx₂ : x₂ ≠ y) (hτ₂ : IsUpwardSpanningTree x₂ τ₂)
    (heq : insert (x₁, y) τ₁ = insert (x₂, y) τ₂) : x₁ = x₂ ∧ τ₁ = τ₂ := by
  classical
  have := Fintype.ofFinite Ω
  let f₁ := treeToFunc x₁ τ₁ hτ₁
  let f₂ := treeToFunc x₂ τ₂ hτ₂
  have hf₁ : Matrix.IsInArborescence x₁ f₁ := isInArborescence_treeToFunc hτ₁
  have hf₂ : Matrix.IsInArborescence x₂ f₂ := isInArborescence_treeToFunc hτ₂
  let g₁ := Function.update f₁ x₁ y
  let g₂ := Function.update f₂ x₂ y
  have hmem_iff (x : Ω) (τ : Finset (Ω × Ω)) (hτ : IsUpwardSpanningTree x τ) (u w : Ω) :
      (u, w) ∈ insert (x, y) τ ↔ Function.update (treeToFunc x τ hτ) x y u = w := by
    have hτ_eq : τ = arborescenceEdges x (treeToFunc x τ hτ) :=
      (arborescenceEdges_treeToFunc hτ).symm
    conv_lhs => rw [hτ_eq]
    rw [Finset.mem_insert, mem_arborescenceEdges_iff]; dsimp only
    by_cases hux : u = x
    · subst hux; simp [eq_comm]
    · simp [hux]
  have hg_eq : g₁ = g₂ := funext fun u ↦ by
    have h1 : (u, g₁ u) ∈ insert (x₁, y) τ₁ := (hmem_iff x₁ τ₁ hτ₁ u (g₁ u)).mpr rfl
    rw [heq, hmem_iff x₂ τ₂ hτ₂] at h1; exact h1.symm
  have hcycle_len (x : Ω) (f : Ω → Ω) (hf : Matrix.IsInArborescence x f) :
      ∃ k : ℕ, (Function.update f x y)^[k] y = x ∧ (Function.update f x y)^[k + 1] y = y ∧
        ∀ t : ℕ, 1 ≤ t → t ≤ k → (Function.update f x y)^[t] y ≠ y := by
    obtain ⟨_, hreach⟩ := (Matrix.isInArborescence_iff x f).mp hf
    let k := Nat.find (hreach y)
    have hfk : f^[k] y = x := Nat.find_spec (hreach y)
    have hk_min : ∀ t < k, f^[t] y ≠ x := fun t ht ↦ Nat.find_min (hreach y) ht
    have hiter : ∀ t ≤ k, (Function.update f x y)^[t] y = f^[t] y := fun t ht ↦
      iterate_eq_of_forall_ne y t fun s hs ↦
        Function.update_of_ne (hk_min s (lt_of_lt_of_le hs ht)) y f
    have hgk : (Function.update f x y)^[k] y = x := (hiter k le_rfl).trans hfk
    refine ⟨k, hgk, by rw [Function.iterate_succ_apply', hgk, Function.update_self],
      fun t ht1 htk hy_eq ↦ ?_⟩
    have hft : f^[t] y = y := (hiter t htk).symm.trans hy_eq
    have hsub : f^[k - t] y = x := by
      rw [← hft, ← Function.iterate_add_apply, Nat.sub_add_cancel htk, hfk]
    exact hk_min (k - t) (by omega) hsub
  obtain ⟨k₁, hgk₁, hret₁, hmin₁⟩ := hcycle_len x₁ f₁ hf₁
  obtain ⟨k₂, hgk₂, hret₂, hmin₂⟩ := hcycle_len x₂ f₂ hf₂
  change g₁^[k₁] y = x₁ at hgk₁
  change g₁^[k₁ + 1] y = y at hret₁
  change ∀ t : ℕ, 1 ≤ t → t ≤ k₁ → g₁^[t] y ≠ y at hmin₁
  rw [hg_eq] at hgk₁ hret₁ hmin₁
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin₂ (k₁ + 1) (by omega) (by omega) hret₁
    · exact hmin₁ (k₂ + 1) (by omega) (by omega) hret₂
  have hx_eq : x₁ = x₂ := hgk₁.symm.trans (hk_eq ▸ hgk₂)
  subst hx_eq
  refine ⟨rfl, ?_⟩
  have herase := congrArg (fun S : Finset (Ω × Ω) ↦ S.erase (x₁, y)) heq
  rwa [Finset.erase_insert (hτ₁.1 y), Finset.erase_insert (hτ₂.1 y)] at herase

private lemma insert_outflow_inj {Ω : Type*} [DecidableEq Ω] {y w₁ w₂ : Ω}
    {τ₁ τ₂ : Finset (Ω × Ω)} (hτ₁ : IsUpwardSpanningTree y τ₁)
    (hτ₂ : IsUpwardSpanningTree y τ₂) (heq : insert (y, w₁) τ₁ = insert (y, w₂) τ₂) :
    w₁ = w₂ ∧ τ₁ = τ₂ := by
  have hmem : (y, w₁) ∈ insert (y, w₂) τ₂ := heq ▸ Finset.mem_insert_self (y, w₁) τ₁
  have hw_eq : w₁ = w₂ := by
    rcases Finset.mem_insert.mp hmem with hpair | hτ₂_mem
    · exact (Prod.mk.inj hpair).2
    · exact (hτ₂.1 w₁ hτ₂_mem).elim
  subst hw_eq
  refine ⟨rfl, ?_⟩
  have herase := congrArg (fun S : Finset (Ω × Ω) ↦ S.erase (y, w₁)) heq
  rwa [Finset.erase_insert (hτ₁.1 w₁), Finset.erase_insert (hτ₂.1 w₁)] at herase

section FiniteStateTrees

variable {Ω : Type*} [Fintype Ω]

/-- The finset $\mathcal{T}(x)$ of all upward spanning trees rooted at $x \in \Omega$. -/
noncomputable def upwardSpanningTrees (x : Ω) : Finset (Finset (Ω × Ω)) :=
  @Finset.filter (Finset (Ω × Ω)) (IsUpwardSpanningTree x)
    (Classical.decPred (IsUpwardSpanningTree x)) Finset.univ

/-- Definitional unfolding of `upwardSpanningTrees`. -/
lemma upwardSpanningTrees_def (x : Ω) :
    upwardSpanningTrees x =
      @Finset.filter (Finset (Ω × Ω)) (IsUpwardSpanningTree x)
        (Classical.decPred (IsUpwardSpanningTree x)) Finset.univ := by rfl

/-- Membership in `upwardSpanningTrees x` holds iff `IsUpwardSpanningTree x τ`. -/
@[simp, grind =]
lemma mem_upwardSpanningTrees_iff {x : Ω} {τ : Finset (Ω × Ω)} :
    τ ∈ upwardSpanningTrees x ↔ IsUpwardSpanningTree x τ := by simp [upwardSpanningTrees_def]

/-- Total upward spanning-tree weight $\gamma(x) = W(\mathcal{T}(x))$ at state $x \in \Omega$. -/
noncomputable def gammaTreeWeight (P : Matrix Ω Ω ℝ) (x : Ω) : ℝ :=
  subgraphSetWeight P (upwardSpanningTrees x)

/-- Definitional unfolding of `gammaTreeWeight`. -/
lemma gammaTreeWeight_def (P : Matrix Ω Ω ℝ) :
    gammaTreeWeight P = fun x : Ω ↦ subgraphSetWeight P (upwardSpanningTrees x) := by rfl

/-- Statewise evaluation of `gammaTreeWeight`. -/
@[simp, grind =]
lemma gammaTreeWeight_apply (P : Matrix Ω Ω ℝ) (x : Ω) :
    gammaTreeWeight P x = subgraphSetWeight P (upwardSpanningTrees x) := by rfl

/-- Agreement between `subgraphWeight P (arborescenceEdges x f)` and `Matrix.arborescenceWeight`. -/
lemma subgraphWeight_arborescenceEdges [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (x : Ω) (f : Ω → Ω) :
    subgraphWeight P (arborescenceEdges x f) = Matrix.arborescenceWeight P x f := by
  rw [subgraphWeight_apply, arborescenceEdges_def, Matrix.arborescenceWeight_def,
    Finset.prod_image fun _ _ _ _ huv ↦ (Prod.mk.inj huv).1]

/-- Exact equality between `gammaTreeWeight P x` and `Matrix.treeWeightSum P x`. -/
theorem gammaTreeWeight_eq_treeWeightSum [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (x : Ω) :
    gammaTreeWeight P x = Matrix.treeWeightSum P x := by
  classical
  rw [gammaTreeWeight_apply, subgraphSetWeight_apply, Matrix.treeWeightSum_def,
    Finset.sum_subtype (upwardSpanningTrees x) (fun _ ↦ mem_upwardSpanningTrees_iff)]
  refine Fintype.sum_equiv (upwardSpanningTreeEquiv x) _ _ fun τ ↦ ?_
  have heq : τ.1 = arborescenceEdges x (treeToFunc x τ.1 τ.2) :=
    (arborescenceEdges_treeToFunc τ.2).symm
  conv_lhs => rw [heq]
  exact subgraphWeight_arborescenceEdges P x (treeToFunc x τ.1 τ.2)

/-- Entrywise nonnegativity of $P$ implies nonnegativity of `gammaTreeWeight P x`. -/
lemma gammaTreeWeight_nonneg {P : Matrix Ω Ω ℝ} (hP : ∀ i j, 0 ≤ P i j) (x : Ω) :
    0 ≤ gammaTreeWeight P x := by
  classical
  rw [gammaTreeWeight_eq_treeWeightSum]; exact Matrix.treeWeightSum_nonneg hP x

/-- For an irreducible matrix $P$, every state $x \in \Omega$ admits at least one positive-weight
upward spanning tree rooted at $x$, so $\gamma(x) > 0$. -/
theorem gammaTreeWeight_pos_of_isGraphIrreducible {P : Matrix Ω Ω ℝ}
    (hIrr : IsGraphIrreducible P) (x : Ω) : 0 < gammaTreeWeight P x := by
  classical
  rw [gammaTreeWeight_eq_treeWeightSum]
  exact Matrix.treeWeightSum_pos_of_isIrreducible
    ((isGraphIrreducible_iff_isIrreducible P).mp hIrr) x

/-- The inflow unicyclic subgraph set
$A(y) = \bigcup_{x \ne y,\ \tau \in \mathcal{T}(x)} \{\tau \cup \{(x, y)\}\}$. -/
noncomputable def inflowCycleSubgraphs [DecidableEq Ω] (y : Ω) : Finset (Finset (Ω × Ω)) :=
  (Finset.univ.erase y).biUnion fun x ↦ (upwardSpanningTrees x).image fun τ ↦ insert (x, y) τ

/-- Definitional unfolding of `inflowCycleSubgraphs`. -/
lemma inflowCycleSubgraphs_def [DecidableEq Ω] (y : Ω) :
    inflowCycleSubgraphs y =
      (Finset.univ.erase y).biUnion fun x ↦
        (upwardSpanningTrees x).image fun τ ↦ insert (x, y) τ := by rfl

/-- Membership characterization for `inflowCycleSubgraphs y`. -/
@[simp, grind =]
lemma mem_inflowCycleSubgraphs_iff [DecidableEq Ω] {y : Ω} {H : Finset (Ω × Ω)} :
    H ∈ inflowCycleSubgraphs y ↔
      ∃ x ≠ y, ∃ τ : Finset (Ω × Ω), IsUpwardSpanningTree x τ ∧ insert (x, y) τ = H := by
  simp [inflowCycleSubgraphs_def, and_assoc]

/-- The outflow unicyclic subgraph set
$B(y) = \bigcup_{w \ne y,\ \tau \in \mathcal{T}(y)} \{\tau \cup \{(y, w)\}\}$. -/
noncomputable def outflowCycleSubgraphs [DecidableEq Ω] (y : Ω) : Finset (Finset (Ω × Ω)) :=
  (Finset.univ.erase y).biUnion fun w ↦ (upwardSpanningTrees y).image fun τ ↦ insert (y, w) τ

/-- Definitional unfolding of `outflowCycleSubgraphs`. -/
lemma outflowCycleSubgraphs_def [DecidableEq Ω] (y : Ω) :
    outflowCycleSubgraphs y =
      (Finset.univ.erase y).biUnion fun w ↦
        (upwardSpanningTrees y).image fun τ ↦ insert (y, w) τ := by rfl

/-- Membership characterization for `outflowCycleSubgraphs y`. -/
@[simp, grind =]
lemma mem_outflowCycleSubgraphs_iff [DecidableEq Ω] {y : Ω} {H : Finset (Ω × Ω)} :
    H ∈ outflowCycleSubgraphs y ↔
      ∃ w ≠ y, ∃ τ : Finset (Ω × Ω), IsUpwardSpanningTree y τ ∧ insert (y, w) τ = H := by
  simp [outflowCycleSubgraphs_def, and_assoc]

/-- Inclusion $A(y) \subseteq B(y)$ via Karandikar's inflow-to-outflow surgery. -/
theorem inflowCycleSubgraphs_subset_outflowCycleSubgraphs [DecidableEq Ω] (y : Ω) :
    inflowCycleSubgraphs y ⊆ outflowCycleSubgraphs y := by
  intro H hH
  obtain ⟨x, hxy, τ, hτ, rfl⟩ := mem_inflowCycleSubgraphs_iff.mp hH
  obtain ⟨z, hyz, _⟩ := hτ.2.1 y hxy.symm
  obtain ⟨hzy, hτ', heq⟩ := surgery_inflow_to_outflow hxy hτ hyz
  exact mem_outflowCycleSubgraphs_iff.mpr ⟨z, hzy, insert (x, y) (τ.erase (y, z)), hτ', heq⟩

/-- Inclusion $B(y) \subseteq A(y)$ via Karandikar's outflow-to-inflow surgery. -/
theorem outflowCycleSubgraphs_subset_inflowCycleSubgraphs [DecidableEq Ω] (y : Ω) :
    outflowCycleSubgraphs y ⊆ inflowCycleSubgraphs y := by
  intro H hH
  obtain ⟨w, hwy, τ, hτ, rfl⟩ := mem_outflowCycleSubgraphs_iff.mp hH
  obtain ⟨u, huy, _, _, hτ', heq⟩ := surgery_outflow_to_inflow hwy hτ
  exact mem_inflowCycleSubgraphs_iff.mpr ⟨u, huy, insert (y, w) (τ.erase (u, y)), hτ', heq⟩

/-- Set equality $A(y) = B(y)$ between inflow-augmented and outflow-augmented upward spanning
trees. -/
theorem inflowCycleSubgraphs_eq_outflowCycleSubgraphs [DecidableEq Ω] (y : Ω) :
    inflowCycleSubgraphs y = outflowCycleSubgraphs y :=
  Finset.Subset.antisymm
    (inflowCycleSubgraphs_subset_outflowCycleSubgraphs y)
    (outflowCycleSubgraphs_subset_inflowCycleSubgraphs y)

/-- Equivalence between $B(y)$ (`outflowCycleSubgraphs y`) and Karandikar's unicyclic functional
digraph predicate `IsUnicyclicSpanningAt y`. -/
theorem mem_outflowCycleSubgraphs_iff_isUnicyclicSpanningAt [DecidableEq Ω] {y : Ω}
    {H : Finset (Ω × Ω)} :
    H ∈ outflowCycleSubgraphs y ↔ IsUnicyclicSpanningAt y H := by
  refine ⟨fun hH ↦ ?_, fun hH ↦ ?_⟩
  · obtain ⟨w, hwy, τ, hτ, rfl⟩ := mem_outflowCycleSubgraphs_iff.mp hH
    refine ⟨fun v ↦ ?_, ?_, ⟨w, Finset.mem_insert_self (y, w) τ, ?_⟩, fun v ↦ ?_⟩
    · by_cases hvy : v = y
      · subst hvy
        refine ⟨w, Finset.mem_insert_self _ _, fun u hu ↦ ?_⟩
        rcases Finset.mem_insert.mp hu with heq | hmem
        · exact (Prod.mk.inj heq).2
        · exact (hτ.1 u hmem).elim
      · obtain ⟨u, hu, huniq⟩ := hτ.2.1 v hvy
        refine ⟨u, Finset.mem_insert_of_mem hu, fun u' hu' ↦ huniq u' ?_⟩
        rcases Finset.mem_insert.mp hu' with heq | hmem
        · exact (hvy (Prod.mk.inj heq).1).elim
        · exact hmem
    · intro hyy
      rcases Finset.mem_insert.mp hyy with heq | hmem
      · exact hwy (Prod.mk.inj heq).2.symm
      · exact hτ.1 y hmem
    · exact reflTransGen_mono_subset (Finset.subset_insert _ _) (hτ.2.2 w hwy)
    · by_cases hvy : v = y
      · subst hvy; exact Relation.ReflTransGen.refl
      · exact reflTransGen_mono_subset (Finset.subset_insert _ _) (hτ.2.2 v hvy)
  · obtain ⟨w, hyw, hw_uniq⟩ := hH.1 y
    have hwy : w ≠ y := fun heq ↦ hH.2.1 (heq ▸ hyw)
    set τ := H.erase (y, w)
    have hτ : IsUpwardSpanningTree y τ := by
      refine ⟨fun u hu ↦ ?_, fun v hvy ↦ ?_, fun v _ ↦ ?_⟩
      · obtain ⟨hne, huH⟩ := Finset.mem_erase.mp hu
        exact hne (congrArg (Prod.mk y) (hw_uniq u huH))
      · obtain ⟨u, huH, hu_uniq⟩ := hH.1 v
        refine ⟨u, Finset.mem_erase.mpr ⟨fun heq ↦ hvy (Prod.mk.inj heq).1, huH⟩,
          fun u' hu' ↦ hu_uniq u' (Finset.mem_of_mem_erase hu')⟩
      · have htrim : ∀ a : Ω, Relation.ReflTransGen (fun c d ↦ (c, d) ∈ H) a y →
            Relation.ReflTransGen (fun c d ↦ (c, d) ∈ τ) a y := fun a hay ↦ by
          induction hay using Relation.ReflTransGen.head_induction_on with
          | refl => exact Relation.ReflTransGen.refl
          | @head a _ hab _ ih =>
            by_cases hay_eq : a = y
            · subst hay_eq; exact Relation.ReflTransGen.refl
            · exact Relation.ReflTransGen.head
                (Finset.mem_erase.mpr ⟨fun heq ↦ hay_eq (Prod.mk.inj heq).1, hab⟩) ih
        exact htrim v (hH.2.2.2 v)
    exact mem_outflowCycleSubgraphs_iff.mpr ⟨w, hwy, τ, hτ, Finset.insert_erase hyw⟩

/-- Equivalence between $A(y)$ (`inflowCycleSubgraphs y`) and Karandikar's unicyclic functional
digraph predicate `IsUnicyclicSpanningAt y`. -/
theorem mem_inflowCycleSubgraphs_iff_isUnicyclicSpanningAt [DecidableEq Ω] {y : Ω}
    {H : Finset (Ω × Ω)} :
    H ∈ inflowCycleSubgraphs y ↔ IsUnicyclicSpanningAt y H := by
  rw [inflowCycleSubgraphs_eq_outflowCycleSubgraphs,
    mem_outflowCycleSubgraphs_iff_isUnicyclicSpanningAt]

/-- The total subgraph weight $W(A(y))$ of `inflowCycleSubgraphs y` equals the inflow sum
$\sum_{x \ne y} \gamma(x) P(x, y)$. -/
theorem subgraphSetWeight_inflowCycleSubgraphs [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (y : Ω) :
    subgraphSetWeight P (inflowCycleSubgraphs y) =
      ∑ x ∈ Finset.univ.erase y, gammaTreeWeight P x * P x y := by
  rw [subgraphSetWeight_apply, inflowCycleSubgraphs_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxy : x ≠ y := Finset.ne_of_mem_erase hx
    rw [Finset.sum_image, gammaTreeWeight_apply, subgraphSetWeight_apply, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [subgraphWeight_apply, subgraphWeight_apply,
        Finset.prod_insert ((mem_upwardSpanningTrees_iff.mp hτ).1 y), mul_comm]
    · exact fun _ hτ₁ _ hτ₂ heq ↦ (insert_inflow_inj hxy (mem_upwardSpanningTrees_iff.mp hτ₁)
        hxy (mem_upwardSpanningTrees_iff.mp hτ₂) heq).2
  · intro x₁ hx₁ x₂ hx₂ hne
    refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne ?_
    obtain ⟨τ₁, hτ₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨τ₂, hτ₂, heq⟩ := Finset.mem_image.mp h2
    exact (insert_inflow_inj (Finset.ne_of_mem_erase hx₁) (mem_upwardSpanningTrees_iff.mp hτ₁)
      (Finset.ne_of_mem_erase hx₂) (mem_upwardSpanningTrees_iff.mp hτ₂) heq.symm).1

/-- The total subgraph weight $W(B(y))$ of `outflowCycleSubgraphs y` equals the outflow sum
$\sum_{w \ne y} \gamma(y) P(y, w)$. -/
theorem subgraphSetWeight_outflowCycleSubgraphs [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (y : Ω) :
    subgraphSetWeight P (outflowCycleSubgraphs y) =
      ∑ w ∈ Finset.univ.erase y, gammaTreeWeight P y * P y w := by
  rw [subgraphSetWeight_apply, outflowCycleSubgraphs_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_image, gammaTreeWeight_apply, subgraphSetWeight_apply, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [subgraphWeight_apply, subgraphWeight_apply,
        Finset.prod_insert ((mem_upwardSpanningTrees_iff.mp hτ).1 w), mul_comm]
    · exact fun _ hτ₁ _ hτ₂ heq ↦ (insert_outflow_inj (mem_upwardSpanningTrees_iff.mp hτ₁)
        (mem_upwardSpanningTrees_iff.mp hτ₂) heq).2
  · intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne ?_
    obtain ⟨τ₁, hτ₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨τ₂, hτ₂, heq⟩ := Finset.mem_image.mp h2
    exact (insert_outflow_inj (mem_upwardSpanningTrees_iff.mp hτ₁)
      (mem_upwardSpanningTrees_iff.mp hτ₂) heq.symm).1

/-- Balance identity for upward spanning-tree weights: for every square matrix $P$ and every state
$y \in \Omega$, $\sum_{x \ne y} \gamma(x) P(x, y) = \sum_{x \ne y} \gamma(y) P(y, x)$, proved from
$A(y) = B(y)$ giving $W(A(y)) = W(B(y))$. -/
theorem gammaTreeWeight_balance_eq [DecidableEq Ω] (P : Matrix Ω Ω ℝ) (y : Ω) :
    ∑ x ∈ Finset.univ.erase y, gammaTreeWeight P x * P x y =
      ∑ x ∈ Finset.univ.erase y, gammaTreeWeight P y * P y x := by
  rw [← subgraphSetWeight_inflowCycleSubgraphs, ← subgraphSetWeight_outflowCycleSubgraphs,
    inflowCycleSubgraphs_eq_outflowCycleSubgraphs]

/-- For every row-stochastic matrix $P$ on a finite state space, the upward spanning-tree weight
vector `gammaTreeWeight P` is stationary for $P$. -/
theorem isStationaryMeasure_gammaTreeWeight {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    IsStationaryMeasure P (gammaTreeWeight P) := by
  classical
  exact (isStationaryMeasure_iff_balance hP (gammaTreeWeight P)).mpr (gammaTreeWeight_balance_eq P)

/-- Normalized upward spanning-tree stationary distribution
$\pi(x) = \gamma(x) / \sum_{y \in \Omega} \gamma(y)$. -/
noncomputable def treeStationaryDist (P : Matrix Ω Ω ℝ) (x : Ω) : ℝ :=
  gammaTreeWeight P x / ∑ y : Ω, gammaTreeWeight P y

/-- Definitional unfolding of `treeStationaryDist`. -/
lemma treeStationaryDist_def (P : Matrix Ω Ω ℝ) :
    treeStationaryDist P = fun x : Ω ↦ gammaTreeWeight P x / ∑ y : Ω, gammaTreeWeight P y := by rfl

/-- Statewise evaluation of `treeStationaryDist`. -/
@[simp, grind =]
lemma treeStationaryDist_apply (P : Matrix Ω Ω ℝ) (x : Ω) :
    treeStationaryDist P x = gammaTreeWeight P x / ∑ y : Ω, gammaTreeWeight P y := by rfl

/-- For an irreducible row-stochastic matrix $P$ on a nonempty finite state space,
`treeStationaryDist P` is a probability distribution. -/
theorem isProbDist_treeStationaryDist [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) :
    IsProbDist (treeStationaryDist P) := by
  have hZ : 0 < ∑ y : Ω, gammaTreeWeight P y :=
    Finset.sum_pos (fun y _ ↦ gammaTreeWeight_pos_of_isGraphIrreducible hIrr y) Finset.univ_nonempty
  refine isProbDist_iff.mpr ⟨fun x ↦ div_nonneg (gammaTreeWeight_nonneg hP.nonneg x) hZ.le, ?_⟩
  simp_rw [treeStationaryDist_apply]; rw [← Finset.sum_div, div_self hZ.ne']

/-- For any row-stochastic matrix $P$ on a finite state space, `treeStationaryDist P` is stationary
for $P$. -/
theorem isStationaryMeasure_treeStationaryDist {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) :
    IsStationaryMeasure P (treeStationaryDist P) := by
  have hsmul : treeStationaryDist P = (∑ y : Ω, gammaTreeWeight P y)⁻¹ • gammaTreeWeight P := by
    ext x; simp [treeStationaryDist_apply, div_eq_inv_mul]
  rw [isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
    (isStationaryMeasure_iff P (gammaTreeWeight P)).mp (isStationaryMeasure_gammaTreeWeight hP)]

/-- Every state has strictly positive probability under `treeStationaryDist P` when $P$ is
irreducible on a nonempty finite state space. -/
theorem treeStationaryDist_pos [Nonempty Ω] {P : Matrix Ω Ω ℝ}
    (hIrr : IsGraphIrreducible P) (x : Ω) : 0 < treeStationaryDist P x :=
  div_pos (gammaTreeWeight_pos_of_isGraphIrreducible hIrr x)
    (Finset.sum_pos (fun y _ ↦ gammaTreeWeight_pos_of_isGraphIrreducible hIrr y)
      Finset.univ_nonempty)

/-- The probabilistic return-time distribution `probStationaryDist` and the graph-theoretic
spanning-tree distribution `treeStationaryDist` coincide on every irreducible stochastic matrix. -/
theorem probStationaryDist_eq_treeStationaryDist [DecidableEq Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P) (hIrr : IsGraphIrreducible P) (z : Ω) :
    probStationaryDist hP z = treeStationaryDist P := by
  have : Nonempty Ω := ⟨z⟩
  exact eq_of_isStationaryMeasure_isProbDist_of_isGraphIrreducible hP hIrr
    (isProbDist_probStationaryDist hP hIrr z)
    (isStationaryMeasure_probStationaryDist hP hIrr z)
    (isProbDist_treeStationaryDist hP hIrr)
    (isStationaryMeasure_treeStationaryDist hP)

/-- The literal unnormalized product formula $\gamma(x) \sum_{y \in \Omega} \gamma(y)$. -/
noncomputable def unnormalizedTreeFormula (P : Matrix Ω Ω ℝ) (x : Ω) : ℝ :=
  gammaTreeWeight P x * ∑ y : Ω, gammaTreeWeight P y

/-- Definitional unfolding of `unnormalizedTreeFormula`. -/
lemma unnormalizedTreeFormula_def (P : Matrix Ω Ω ℝ) :
    unnormalizedTreeFormula P =
      fun x : Ω ↦ gammaTreeWeight P x * ∑ y : Ω, gammaTreeWeight P y := by rfl

/-- Statewise evaluation of `unnormalizedTreeFormula`. -/
@[simp, grind =]
lemma unnormalizedTreeFormula_apply (P : Matrix Ω Ω ℝ) (x : Ω) :
    unnormalizedTreeFormula P x = gammaTreeWeight P x * ∑ y : Ω, gammaTreeWeight P y := by rfl

end FiniteStateTrees

/-! ### 2. Counterexample to the unnormalized product formula -/

/-- Genuine $3$-state lazy uniform Markov transition matrix on `Fin 3`, with diagonal entries
$1 / 2$ and off-diagonal entries $1 / 4$. -/
noncomputable def threeStateLazyUniform : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ)

/-- Definitional unfolding of `threeStateLazyUniform`. -/
lemma threeStateLazyUniform_def :
    threeStateLazyUniform =
      Matrix.of fun i j : Fin 3 ↦ if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ) := by rfl

/-- Entrywise evaluation of `threeStateLazyUniform`. -/
@[simp, grind =]
lemma threeStateLazyUniform_apply (i j : Fin 3) :
    threeStateLazyUniform i j = if i = j then (1 / 2 : ℝ) else (1 / 4 : ℝ) := by rfl

/-- `threeStateLazyUniform` is row-stochastic. -/
theorem isStochasticMatrix_threeStateLazyUniform :
    IsStochasticMatrix threeStateLazyUniform := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [threeStateLazyUniform_apply]
  · fin_cases i <;> norm_num [Fin.sum_univ_three, threeStateLazyUniform_apply]

/-- `threeStateLazyUniform` is a strictly positive matrix. -/
theorem isPositiveMatrix_threeStateLazyUniform :
    IsPositiveMatrix threeStateLazyUniform := by
  rw [isPositiveMatrix_iff]; intro i j
  fin_cases i <;> fin_cases j <;> norm_num [threeStateLazyUniform_apply]

/-- `threeStateLazyUniform` is ergodic (both graph-irreducible and graph-aperiodic). -/
theorem isErgodic_threeStateLazyUniform :
    IsErgodic threeStateLazyUniform :=
  isPositiveMatrix_threeStateLazyUniform.isErgodic

private lemma isInArborescence_zero_fin_three_iff (f : Fin 3 → Fin 3) :
    Matrix.IsInArborescence (0 : Fin 3) f ↔
      f = ![0, 0, 0] ∨ f = ![0, 0, 1] ∨ f = ![0, 2, 0] := by
  refine ⟨fun hf ↦ ?_, fun h ↦ ?_⟩
  · have hf0 : f 0 = 0 := ((Matrix.isInArborescence_iff 0 f).mp hf).1
    have hf1 : f 1 ≠ 1 := hf.ne_self_of_ne (by decide)
    have hf2 : f 2 ≠ 2 := hf.ne_self_of_ne (by decide)
    have hnot_swap : ¬ (f 1 = 2 ∧ f 2 = 1) := by
      rintro ⟨h12, h21⟩
      obtain ⟨k, hk⟩ := ((Matrix.isInArborescence_iff 0 f).mp hf).2 1
      have h12_iter : ∀ n : ℕ, f^[n] 1 = 1 ∨ f^[n] 1 = 2 := fun n ↦ by
        induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with h1 | h2
          · exact Or.inr (by rw [h1, h12])
          · exact Or.inl (by rw [h2, h21])
      rcases h12_iter k with h1 | h2
      · exact absurd (hk.symm.trans h1) (by decide)
      · exact absurd (hk.symm.trans h2) (by decide)
    have h1_cases : f 1 = 0 ∨ f 1 = 2 := by
      generalize f 1 = a at hf1
      fin_cases a <;> [exact Or.inl rfl; exact (hf1 rfl).elim; exact Or.inr rfl]
    have h2_cases : f 2 = 0 ∨ f 2 = 1 := by
      generalize f 2 = b at hf2
      fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl; exact (hf2 rfl).elim]
    rcases h1_cases with h10 | h12 <;> rcases h2_cases with h20 | h21
    · left; ext i; fin_cases i <;> simp [hf0, h10, h20]
    · right; left; ext i; fin_cases i <;> simp [hf0, h10, h21]
    · right; right; ext i; fin_cases i <;> simp [hf0, h12, h20]
    · exact (hnot_swap ⟨h12, h21⟩).elim
  · rw [Matrix.isInArborescence_iff]
    rcases h with rfl | rfl | rfl
    · refine ⟨rfl, fun x ↦ ?_⟩; fin_cases x <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩]
    · refine ⟨rfl, fun x ↦ ?_⟩; fin_cases x <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
    · refine ⟨rfl, fun x ↦ ?_⟩; fin_cases x <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]

/-- Every state of `threeStateLazyUniform` has upward spanning-tree weight $\gamma(x) = 3 / 16$. -/
theorem gammaTreeWeight_threeStateLazyUniform (x : Fin 3) :
    gammaTreeWeight threeStateLazyUniform x = 3 / 16 := by
  have h0 : gammaTreeWeight threeStateLazyUniform 0 = 3 / 16 := by
    classical
    rw [gammaTreeWeight_eq_treeWeightSum, Matrix.treeWeightSum_def]
    have hwt (f : {f : Fin 3 → Fin 3 // Matrix.IsInArborescence 0 f}) :
        Matrix.arborescenceWeight threeStateLazyUniform 0 f.1 = 1 / 16 := by
      have hf1 : f.1 1 ≠ 1 := f.2.ne_self_of_ne (by decide)
      have hf2 : f.1 2 ≠ 2 := f.2.ne_self_of_ne (by decide)
      have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [Matrix.arborescenceWeight_def, herase, Finset.prod_pair (by decide),
        threeStateLazyUniform_apply, threeStateLazyUniform_apply,
        ite_eq_right_iff.mpr fun h ↦ (hf1 h.symm).elim,
        ite_eq_right_iff.mpr fun h ↦ (hf2 h.symm).elim]
      norm_num
    simp_rw [hwt]
    rw [Finset.sum_const, Finset.card_univ]
    set S : Finset (Fin 3 → Fin 3) := {![0, 0, 0], ![0, 0, 1], ![0, 2, 0]}
    have hcard_sub : Fintype.card {f : Fin 3 → Fin 3 // Matrix.IsInArborescence 0 f} = S.card := by
      rw [← Fintype.card_coe S]
      exact Fintype.card_congr
        { toFun := fun f ↦ ⟨f.1, by
            simp only [S, Finset.mem_insert, Finset.mem_singleton]
            exact (isInArborescence_zero_fin_three_iff f.1).mp f.2⟩
          invFun := fun f ↦ ⟨f.1, (isInArborescence_zero_fin_three_iff f.1).mpr (by
            simpa only [S, Finset.mem_insert, Finset.mem_singleton] using f.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hne12 : (![0, 0, 0] : Fin 3 → Fin 3) ≠ ![0, 0, 1] :=
      fun h ↦ by have := congr_fun h 2; norm_num at this
    have hne13 : (![0, 0, 0] : Fin 3 → Fin 3) ≠ ![0, 2, 0] :=
      fun h ↦ by have := congr_fun h 1; norm_num at this
    have hne23 : (![0, 0, 1] : Fin 3 → Fin 3) ≠ ![0, 2, 0] :=
      fun h ↦ by have := congr_fun h 1; norm_num at this
    have hS : S.card = 3 := by simp [S, hne12, hne13, hne23]
    rw [hcard_sub, hS]; norm_num
  have hIrr : IsGraphIrreducible threeStateLazyUniform :=
    (isErgodic_iff.mp isErgodic_threeStateLazyUniform).1
  have hunif_prob : IsProbDist (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_three]⟩
  have hunif_stat : IsStationaryMeasure threeStateLazyUniform (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) := by
    rw [isStationaryMeasure_iff]; ext j
    fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      threeStateLazyUniform_apply]
  have htree_eq : treeStationaryDist threeStateLazyUniform = fun _ : Fin 3 ↦ (1 / 3 : ℝ) :=
    eq_of_isStationaryMeasure_isProbDist_of_isGraphIrreducible
      isStochasticMatrix_threeStateLazyUniform hIrr
      (isProbDist_treeStationaryDist isStochasticMatrix_threeStateLazyUniform hIrr)
      (isStationaryMeasure_treeStationaryDist isStochasticMatrix_threeStateLazyUniform)
      hunif_prob hunif_stat
  have hZ_pos : 0 < ∑ y : Fin 3, gammaTreeWeight threeStateLazyUniform y :=
    Finset.sum_pos (fun y _ ↦ gammaTreeWeight_pos_of_isGraphIrreducible hIrr y) Finset.univ_nonempty
  have hx := congr_fun htree_eq x
  have h0' := congr_fun htree_eq 0
  simp only [treeStationaryDist_apply] at hx h0'
  rw [div_eq_iff hZ_pos.ne'] at hx h0'
  linarith

/-- On `threeStateLazyUniform`, the literal product `unnormalizedTreeFormula` sums to
$81 / 256 \ne 1$. -/
theorem sum_unnormalizedTreeFormula_threeStateLazyUniform :
    ∑ x : Fin 3, unnormalizedTreeFormula threeStateLazyUniform x = 81 / 256 := by
  simp_rw [unnormalizedTreeFormula_apply, gammaTreeWeight_threeStateLazyUniform]
  norm_num [Fin.sum_univ_three]

/-- Counterexample on `Fin 3`: `threeStateLazyUniform` is a $3$-state row-stochastic, positive,
ergodic transition matrix for which the literal product `unnormalizedTreeFormula` is not a
probability distribution. -/
theorem not_isProbDist_unnormalizedTreeFormula_threeStateLazyUniform :
    IsStochasticMatrix threeStateLazyUniform ∧
      IsPositiveMatrix threeStateLazyUniform ∧
      IsErgodic threeStateLazyUniform ∧
      3 ≤ Fintype.card (Fin 3) ∧
      ¬ IsProbDist (unnormalizedTreeFormula threeStateLazyUniform) := by
  refine ⟨isStochasticMatrix_threeStateLazyUniform, isPositiveMatrix_threeStateLazyUniform,
    isErgodic_threeStateLazyUniform, by simp, fun hprob ↦ ?_⟩
  have hsum := hprob.sum_eq_one
  rw [sum_unnormalizedTreeFormula_threeStateLazyUniform] at hsum
  norm_num at hsum

end GraphTheoreticStationarity

end Papers.arxiv_2204_00784
