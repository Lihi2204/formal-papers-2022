module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Y. Chen, "An Improved A* Search
   Algorithm for Road Networks Using New Heuristic Estimation", arXiv:2208.00312,
   https://arxiv.org/abs/2208.00312. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00312.Defs
public import CslibFrontier.Algorithms.Lean.Dijkstra.Client
public import CslibFrontier.Algorithms.WordRAM.Dijkstra.LogLinear
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Dijkstra's Algorithm, Heuristic Properties, and Graph-Search A*

Formalizes Sections 4.2 and 4.3 of `arXiv:2208.00312` (`main.tex:161-236`):
* Upstream bridge to `CslibFrontier` Dijkstra (`dijkstra_correct` and the binary-heap
  `O((|V| + |E|) log |V|)` word-RAM theorem `logLinearStatement`, `main.tex:165`).
* Consistency and admissibility of heuristics, Euclidean consistency, consistency implies
  admissibility, and strictness of the implication (`main.tex:234`).
* Algorithm 2 (graph-search A* with closed set, `main.tex:201-232`) and Algorithm 1
  (single-pair Dijkstra as the `h = 0` specialization, `main.tex:167-195`), including
  correctness and termination for every consistent heuristic (`main.tex:234`).
* Worst-case exponential path-count bound `b^d` for outdegree `≤ b` and depth `d`
  (`main.tex:236`).

## Main definitions

* `ofCslibInstance`: embeds a `Cslib.Algorithms.Dijkstra.Instance` into `WeightedDigraph`.
* `AStarState`, `AStarState.init`, `relaxAStar`, `AStarStep`, `AStarTrace`, `AStarTerminal`:
  operational transition system for Algorithm 2 (`main.tex:201-232`).
* `AStarInv`: loop invariant of Algorithm 2 under a consistent heuristic.

## Main results

* `optDist_ofCslibInstance`: distance compatibility with `Cslib.Algorithms.Dijkstra.Instance.dist`.
* `dijkstra_client_correct`, `dijkstra_binary_heap_logLinear`: direct recalls of the upstream
  `CslibFrontier` Dijkstra correctness and `O((m + 1) log n)` binary-heap theorems.
* `isConsistent_euclidean`, `isAdmissible_of_isConsistent`, `exists_admissible_not_consistent`:
  Section 4.3 heuristic properties (`main.tex:234`).
* `astar_consistent_optimal_when_visited`, `astar_consistent_optimal_at_target`,
  `astar_consistent_terminates`: Algorithm 2 soundness and termination for consistent heuristics.
* `dijkstra_optimal_at_target`, `dijkstra_terminates`: Algorithm 1 soundness and termination.
* `card_paths_of_length_le_pow`: `O(b^d)` path-count bound (`main.tex:236`).
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2208_00312

/-! ### Upstream `CslibFrontier` Dijkstra Bridge (Section 4.2, `main.tex:161-195`) -/

/-- Embeds a `ℕ`-weighted `Cslib.Algorithms.Dijkstra.Instance` into `WeightedDigraph (Fin I.n)`. -/
@[expose]
def ofCslibInstance (I : Cslib.Algorithms.Dijkstra.Instance) : WeightedDigraph (Fin I.n) where
  weight u v := (I.weight u v).map (fun c : ℕ => (c : ℝ≥0))

/-- Shortest-path distances in `ofCslibInstance I` match `I.dist` under `ENat.toENNReal`. -/
theorem optDist_ofCslibInstance (I : Cslib.Algorithms.Dijkstra.Instance) (u v : Fin I.n) :
    (ofCslibInstance I).optDist u v = ENat.toENNReal (I.dist u v) := by
  let G := ofCslibInstance I
  have fwd : ∀ {a b : I.Vertex} (p : Quiver.Path a b),
      ∃ q : Quiver.Path (⟨a⟩ : G.Vertex) ⟨b⟩,
        G.pathCost q = ENat.toENNReal (p.addWeight I.arrowWeight) := by
    intro a b p
    induction p with
    | nil =>
      exact ⟨.nil, by simp [G]⟩
    | @cons x y p' e ih =>
      obtain ⟨q', hq'⟩ := ih
      have he' : G.weight x y = some (e.1 : ℝ≥0) := by
        simp only [G, ofCslibInstance, e.2, Option.map_some]
      let e' : (⟨x⟩ : G.Vertex) ⟶ ⟨y⟩ := ⟨(e.1 : ℝ≥0), he'⟩
      refine ⟨q'.cons e', ?_⟩
      rw [G.pathCost_cons_coe, Quiver.Path.addWeight_cons (V := I.Vertex), ENat.toENNReal_add, hq']
      simp [Cslib.Algorithms.Dijkstra.Instance.arrowWeight, e']
  let toV : Fin I.n → I.Vertex := fun x => x
  have bwd : ∀ {a b : G.Vertex} (q : Quiver.Path a b),
      ∃ p : Quiver.Path (V := I.Vertex) (toV a.val) (toV b.val),
        ENat.toENNReal (p.addWeight I.arrowWeight) = G.pathCost q := by
    intro a b q
    induction q with
    | nil =>
      refine ⟨.nil, ?_⟩
      rw [Quiver.Path.addWeight_nil (V := I.Vertex), G.pathCost_nil, ENat.toENNReal_zero]
    | @cons x y q' e ih =>
      obtain ⟨p', hp'⟩ := ih
      have he : ∃ c : ℕ, I.weight x.val y.val = some c ∧ (c : ℝ≥0) = e.1 := by
        have hw := e.2
        simp only [G, ofCslibInstance, Option.map_eq_some_iff] at hw
        exact hw
      obtain ⟨c, hc, hce⟩ := he
      let eI : Quiver.Hom (V := I.Vertex) (toV x.val) (toV y.val) := ⟨c, hc⟩
      refine ⟨p'.cons eI, ?_⟩
      rw [Quiver.Path.addWeight_cons (V := I.Vertex), ENat.toENNReal_add, hp', G.pathCost_cons_coe]
      simp [Cslib.Algorithms.Dijkstra.Instance.arrowWeight, eI, ← hce]
  apply le_antisymm
  · unfold Cslib.Algorithms.Dijkstra.Instance.dist
    rw [ENat.toENNReal_iInf]
    refine le_iInf fun p => ?_
    obtain ⟨q, hq⟩ := fwd p
    exact (G.optDist_le_pathCost q).trans_eq hq
  · refine G.le_optDist fun q => ?_
    obtain ⟨p, hp⟩ := bwd q
    rw [← hp]
    exact ENat.toENNReal_mono (iInf_le _ p)

/-- Correctness of the priority-queue Dijkstra client (`main.tex:163-165`), directly referencing
`Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct`. -/
theorem dijkstra_client_correct (G : Cslib.Algorithms.Dijkstra.ListInstance) {K V : ℕ}
    (hK : G.n * G.maxWeight ≤ K) (hV : G.n * G.maxWeight < V) :
    (Cslib.Algorithms.Lean.Dijkstra.spec G.n K V).ValidHistory
        (Cslib.Algorithms.Lean.Dijkstra.init G)
        ((Cslib.Algorithms.Lean.Dijkstra.spec G.n K V).clientHistory
          (Cslib.Algorithms.Lean.Dijkstra.init G)
          (Cslib.Algorithms.Lean.Dijkstra.dijkstra G.source)) ∧
      Cslib.Algorithms.Lean.Dijkstra.HasDistances G
        ((Cslib.Algorithms.Lean.Dijkstra.spec G.n K V).clientState
          (Cslib.Algorithms.Lean.Dijkstra.init G)
          (Cslib.Algorithms.Lean.Dijkstra.dijkstra G.source)) :=
  Cslib.Algorithms.Lean.Dijkstra.dijkstra_correct G hK hV

/-- Worst-case `O((|E| + 1) log |V|)` binary-heap time complexity of Dijkstra's algorithm on the
word RAM (`main.tex:165`), directly referencing
`Cslib.Algorithms.WordRAM.Dijkstra.logLinearStatement`. -/
theorem dijkstra_binary_heap_logLinear :
    Cslib.Algorithms.WordRAM.Dijkstra.LogLinearStatement :=
  Cslib.Algorithms.WordRAM.Dijkstra.logLinearStatement

/-! ### Heuristic Properties (Section 4.3, `main.tex:234`) -/

section Heuristics

variable {V : Type*}

/-- The identically zero heuristic (corresponding to Dijkstra's algorithm) is consistent. -/
theorem isConsistent_zero (G : WeightedDigraph V) (t : V) :
    G.IsConsistent t (fun _ => 0) :=
  ⟨rfl, fun _ _ _ _ => zero_le⟩

/-- On any metric-lower-bounded (e.g. Euclidean road) network, straight-line distance to `t` is a
consistent heuristic (`main.tex:234`). -/
theorem isConsistent_euclidean {E : Type*} [PseudoMetricSpace E]
    {G : WeightedDigraph V} {pos : V → E} (hmet : G.IsMetricLowerBound pos) (t : V) :
    G.IsConsistent t (WeightedDigraph.euclideanHeuristic pos t) :=
  ⟨WeightedDigraph.euclideanHeuristic_self pos t, fun u v c huv =>
    (WeightedDigraph.euclideanHeuristic_triangle pos u v t).trans
      (add_le_add_left (hmet u v c huv) _)⟩

/-- Consistency telescopes along any directed path (`main.tex:234`). -/
theorem le_pathCost_add_of_isConsistent {G : WeightedDigraph V} {t : V} {h : V → ℝ≥0∞}
    (hc : G.IsConsistent t h) {u v : G.Vertex} (p : Quiver.Path u v) :
    h u.val ≤ G.pathCost p + h v.val := by
  induction p with
  | nil => simp
  | @cons x y p' e ih =>
    rw [G.pathCost_cons, add_assoc]
    exact ih.trans (add_le_add_right (hc.2 x.val y.val e.1 e.2) _)

/-- Every consistent heuristic is admissible (`main.tex:234`, proved by path induction as cited to
Dechter & Pearl 1985). -/
theorem isAdmissible_of_isConsistent {G : WeightedDigraph V} {t : V} {h : V → ℝ≥0∞}
    (hc : G.IsConsistent t h) : G.IsAdmissible t h := by
  intro n
  refine G.le_optDist fun p => ?_
  have hle := le_pathCost_add_of_isConsistent hc p
  rwa [hc.1, add_zero] at hle

/-- On any metric-lower-bounded network, straight-line distance is an admissible heuristic
(`main.tex:234`). -/
theorem isAdmissible_euclidean {E : Type*} [PseudoMetricSpace E]
    {G : WeightedDigraph V} {pos : V → E} (hmet : G.IsMetricLowerBound pos) (t : V) :
    G.IsAdmissible t (WeightedDigraph.euclideanHeuristic pos t) :=
  isAdmissible_of_isConsistent (isConsistent_euclidean hmet t)

/-- An admissible heuristic is not necessarily consistent (`main.tex:234`): on a 3-vertex path
`0 → 1 → 2` with unit edge weights, `h(0) = 2, h(1) = 0, h(2) = 0` is admissible yet violates
`h(0) ≤ c(0, 1) + h(1)`. -/
theorem exists_admissible_not_consistent :
    ∃ (G : WeightedDigraph (Fin 3)) (t : Fin 3) (h : Fin 3 → ℝ≥0∞),
      G.IsAdmissible t h ∧ ¬ G.IsConsistent t h := by
  let G : WeightedDigraph (Fin 3) :=
    { weight := fun u v =>
        if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) then some 1 else none }
  let h : Fin 3 → ℝ≥0∞ := fun u => if u = 0 then 2 else 0
  have hedge : ∀ (a b : G.Vertex) (e : a ⟶ b),
      ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 2)) ∧ e.1 = 1 := by
    intro a b e
    have hw := e.2
    dsimp only [G] at hw
    split_ifs at hw with hcond
    · exact ⟨hcond, (Option.some.inj hw).symm⟩
  refine ⟨G, 2, h, ?_, ?_⟩
  · intro n
    fin_cases n
    · refine G.le_optDist fun p => ?_
      cases p with
      | @cons mid _ p' e =>
        obtain ⟨hcond₁, he₁⟩ := hedge mid ⟨2⟩ e
        have hmid : mid.val = 1 := by
          rcases hcond₁ with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact absurd h2 (by decide)
          · exact h1
        cases p' with
        | nil =>
          exact absurd hmid (by decide)
        | @cons mid₂ _ p'' e₂ =>
          obtain ⟨_, he₂⟩ := hedge mid₂ mid e₂
          rw [G.pathCost_cons_coe, G.pathCost_cons_coe, he₁, he₂]
          change (2 : ℝ≥0∞) ≤ G.pathCost p'' + 1 + 1
          have h2 : (2 : ℝ≥0∞) = 0 + 1 + 1 := by norm_num
          rw [h2]
          exact add_le_add_left (add_le_add_left zero_le _) _
    · change (0 : ℝ≥0∞) ≤ _
      exact zero_le
    · change (0 : ℝ≥0∞) ≤ _
      exact zero_le
  · intro hc
    have h01 : G.weight 0 1 = some 1 := by simp only [G, true_and, true_or, ↓reduceIte]
    have hle := hc.2 0 1 1 h01
    have hfalse : (2 : ℝ≥0∞) ≤ 1 := by
      simpa only [h, ENNReal.coe_one, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
        add_zero] using hle
    exact absurd hfalse (by norm_num)

end Heuristics

/-! ### Algorithm 2 (A* Search) and Algorithm 1 (Single-Pair Dijkstra) (`main.tex:167-234`) -/

section AStarAlgorithm

variable {V : Type*}

/-- State of Algorithm 2 (`A*(G, s, t, h)`, `main.tex:201-232`) and Algorithm 1 (`Dijkstra`,
`main.tex:167-195`): the closed set `visited`, tentative `g`-values, priority `f`-values, and
predecessor map `prev`. -/
@[ext]
structure AStarState (V : Type*) where
  /-- Set of visited (expanded) vertices (`X`). -/
  visited : Finset V
  /-- Current best known distance `g(n)` from `s` (`∞` if undiscovered). -/
  gVal : V → ℝ≥0∞
  /-- Current priority `f(n) = g(n) + h(n)` (`∞` if undiscovered). -/
  fVal : V → ℝ≥0∞
  /-- Predecessor map `previous[n]`. -/
  prev : V → Option V

/-- Initial state of Algorithm 2 (`main.tex:209-214`): no vertices visited, `g(s) = 0`,
`f(s) = h(∅, s)`, all other values `∞`, empty predecessor map. -/
noncomputable def AStarState.init (h : Set V → V → ℝ≥0∞) (s : V) : AStarState V :=
  let _ := Classical.decEq V
  { visited := ∅
    gVal := Function.update (fun _ => ⊤) s 0
    fVal := Function.update (fun _ => ⊤) s (h ∅ s)
    prev := fun _ => none }

/-- The initial visited set is empty. -/
@[simp]
theorem AStarState.init_visited (h : Set V → V → ℝ≥0∞) (s : V) :
    (AStarState.init h s).visited = ∅ := by
  simp only [AStarState.init]

/-- The initial `g`-value of the source is `0`. -/
@[simp]
theorem AStarState.init_gVal_self (h : Set V → V → ℝ≥0∞) (s : V) :
    (AStarState.init h s).gVal s = 0 := by
  simp only [AStarState.init, Function.update_self]

/-- The initial `g`-value of any non-source vertex is `⊤`. -/
theorem AStarState.init_gVal_of_ne (h : Set V → V → ℝ≥0∞) {s v : V} (hv : v ≠ s) :
    (AStarState.init h s).gVal v = ⊤ := by
  simp only [AStarState.init, Function.update, hv, ↓reduceDIte]

/-- The initial `f`-value of the source is `h ∅ s`. -/
@[simp]
theorem AStarState.init_fVal_self (h : Set V → V → ℝ≥0∞) (s : V) :
    (AStarState.init h s).fVal s = h ∅ s := by
  simp only [AStarState.init, Function.update_self]

/-- The initial `f`-value of any non-source vertex is `⊤`. -/
theorem AStarState.init_fVal_of_ne (h : Set V → V → ℝ≥0∞) {s v : V} (hv : v ≠ s) :
    (AStarState.init h s).fVal v = ⊤ := by
  simp only [AStarState.init, Function.update, hv, ↓reduceDIte]

/-- One relaxation step of Algorithm 2 (`main.tex:216-228`) after extracting vertex `i`: marks `i`
visited (`visited' = insert i st.visited`) and relaxes every unvisited neighbor `j` whose
tentative cost `g(i) + c(i, j)` strictly improves `g(j)`, evaluating `h` at `visited'`. -/
noncomputable def relaxAStar (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞)
    (st : AStarState V) (i : V) : AStarState V :=
  let _ := Classical.decEq V
  let vis' : Finset V := insert i st.visited
  { visited := vis'
    gVal := fun j =>
      match G.weight i j with
      | none => st.gVal j
      | some c =>
        if j ∉ vis' ∧ st.gVal i + (c : ℝ≥0∞) < st.gVal j then
          st.gVal i + (c : ℝ≥0∞)
        else
          st.gVal j
    fVal := fun j =>
      match G.weight i j with
      | none => st.fVal j
      | some c =>
        if j ∉ vis' ∧ st.gVal i + (c : ℝ≥0∞) < st.gVal j then
          st.gVal i + (c : ℝ≥0∞) + h (vis' : Set V) j
        else
          st.fVal j
    prev := fun j =>
      match G.weight i j with
      | none => st.prev j
      | some c =>
        if j ∉ vis' ∧ st.gVal i + (c : ℝ≥0∞) < st.gVal j then
          some i
        else
          st.prev j }

/-- Membership in the visited set after `relaxAStar`. -/
theorem mem_visited_relaxAStar (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞)
    (st : AStarState V) (i j : V) :
    j ∈ (relaxAStar G h st i).visited ↔ j = i ∨ j ∈ st.visited := by
  simp only [relaxAStar, Finset.mem_insert]

/-- Relaxation never increases `gVal`. -/
theorem relaxAStar_gVal_le (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞)
    (st : AStarState V) (i j : V) :
    (relaxAStar G h st i).gVal j ≤ st.gVal j := by
  simp only [relaxAStar]
  cases hw : G.weight i j with
  | none => exact le_rfl
  | some c =>
    dsimp only
    split_ifs with hc
    · exact hc.2.le
    · exact le_rfl

/-- Relaxation leaves `gVal` unchanged on `i` and on all already-visited vertices. -/
theorem relaxAStar_gVal_of_mem_visited (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞)
    (st : AStarState V) (i j : V) (hj : j = i ∨ j ∈ st.visited) :
    (relaxAStar G h st i).gVal j = st.gVal j := by
  have hmem : j ∈ (relaxAStar G h st i).visited :=
    (mem_visited_relaxAStar G h st i j).mpr hj
  simp only [relaxAStar] at hmem ⊢
  cases hw : G.weight i j with
  | none => rfl
  | some c =>
    simp only [hmem, not_true_eq_false, false_and, ↓reduceIte]

/-- Relaxation leaves `fVal` unchanged on `i` and on all already-visited vertices. -/
theorem relaxAStar_fVal_of_mem_visited (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞)
    (st : AStarState V) (i j : V) (hj : j = i ∨ j ∈ st.visited) :
    (relaxAStar G h st i).fVal j = st.fVal j := by
  have hmem : j ∈ (relaxAStar G h st i).visited :=
    (mem_visited_relaxAStar G h st i j).mpr hj
  simp only [relaxAStar] at hmem ⊢
  cases hw : G.weight i j with
  | none => rfl
  | some c =>
    simp only [hmem, not_true_eq_false, false_and, ↓reduceIte]

/-- Evaluating `relaxAStar` on an unvisited neighbor `j` when edge `(i, j)` improves `gVal j`. -/
theorem relaxAStar_of_improve (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞)
    (st : AStarState V) {i j : V} {c : ℝ≥0}
    (hw : G.weight i j = some c) (hj : j ∉ (relaxAStar G h st i).visited)
    (hlt : st.gVal i + (c : ℝ≥0∞) < st.gVal j) :
    (relaxAStar G h st i).gVal j = st.gVal i + (c : ℝ≥0∞) ∧
      (relaxAStar G h st i).fVal j =
        st.gVal i + (c : ℝ≥0∞) + h ((relaxAStar G h st i).visited : Set V) j ∧
      (relaxAStar G h st i).prev j = some i := by
  have hj' : j ∉ (relaxAStar G h st i).visited := hj
  simp only [relaxAStar] at hj' ⊢
  rw [hw]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [hj', hlt, not_false_eq_true, and_self, ↓reduceIte]

/-- Evaluating `relaxAStar` when no improvement occurs at `j`. -/
theorem relaxAStar_of_not_improve (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞)
    (st : AStarState V) {i j : V}
    (hno : ∀ c, G.weight i j = some c →
      j ∈ (relaxAStar G h st i).visited ∨ st.gVal j ≤ st.gVal i + (c : ℝ≥0∞)) :
    (relaxAStar G h st i).gVal j = st.gVal j ∧
      (relaxAStar G h st i).fVal j = st.fVal j ∧
      (relaxAStar G h st i).prev j = st.prev j := by
  cases hw : G.weight i j with
  | none =>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [relaxAStar, hw]
  | some c =>
    have hcond : ¬ (j ∉ (relaxAStar G h st i).visited ∧
        st.gVal i + (c : ℝ≥0∞) < st.gVal j) := by
      rintro ⟨h1, h2⟩
      rcases hno c hw with hmem | hle
      · exact h1 hmem
      · exact not_lt_of_ge hle h2
    simp only [relaxAStar] at hcond ⊢
    rw [hw]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hcond, ↓reduceIte]

/-- Single while-loop iteration of Algorithm 2 (`main.tex:215-229`): while `t` is unvisited,
extract an unvisited vertex `i` of minimum finite `f`-value and relax its outgoing edges. -/
@[expose]
def AStarStep (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞) (t : V)
    (st st' : AStarState V) : Prop :=
  t ∉ st.visited ∧
    ∃ i ∉ st.visited,
      st.fVal i ≠ ⊤ ∧
      (∀ v ∉ st.visited, st.fVal i ≤ st.fVal v) ∧
      st' = relaxAStar G h st i

/-- Multi-step execution trace of Algorithm 2 from `st₁` to `st₂`. -/
@[expose]
def AStarTrace (G : WeightedDigraph V) (h : Set V → V → ℝ≥0∞) (t : V) :
    AStarState V → AStarState V → Prop :=
  Relation.ReflTransGen (AStarStep G h t)

/-- Terminal condition of Algorithm 2 (`main.tex:215`): either `t` has been visited or no
unvisited vertex has finite `f`-value. -/
@[expose]
def AStarTerminal (t : V) (st : AStarState V) : Prop :=
  t ∈ st.visited ∨ ∀ v ∉ st.visited, st.fVal v = ⊤

/-- Loop invariant of Algorithm 2 for a static heuristic `h : V → ℝ≥0∞` (`main.tex:234`). -/
structure AStarInv (G : WeightedDigraph V) (h : V → ℝ≥0∞) (s : V) (st : AStarState V) : Prop where
  /-- Source `g`-value is `0`. -/
  source_g : st.gVal s = 0
  /-- Every tentative distance bounds the true shortest-path distance from above. -/
  optDist_le : ∀ v, G.optDist s v ≤ st.gVal v
  /-- Every finite tentative distance is realized by an actual valid path from `s`. -/
  realizable : ∀ v, st.gVal v ≠ ⊤ → ∃ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨v⟩, G.pathCost p = st.gVal v
  /-- Every visited vertex has exact shortest-path distance. -/
  exact_visited : ∀ v ∈ st.visited, st.gVal v = G.optDist s v
  /-- Every edge from a visited vertex to an unvisited vertex is relaxed. -/
  relaxed : ∀ a ∈ st.visited, ∀ b ∉ st.visited, ∀ c,
    G.weight a b = some c → st.gVal b ≤ st.gVal a + (c : ℝ≥0∞)
  /-- Priority `f(v)` matches `g(v) + h(v)` whenever `g(v)` is finite, and is `⊤` otherwise. -/
  f_eq : ∀ v, st.fVal v = if st.gVal v = ⊤ then ⊤ else st.gVal v + h v

/-- Cut lemma: every path from `s` to an unvisited vertex `v` splits at an unvisited frontier
vertex `x` whose `g`-value bounds the prefix cost. -/
private theorem AStarInv.cut {G : WeightedDigraph V} {h : V → ℝ≥0∞} {s : V} {st : AStarState V}
    (inv : AStarInv G h s st) {v : G.Vertex} (p : Quiver.Path (⟨s⟩ : G.Vertex) v)
    (hv : v.val ∉ st.visited) :
    ∃ (x : G.Vertex) (p₁ : Quiver.Path (⟨s⟩ : G.Vertex) x) (p₂ : Quiver.Path x v),
      x.val ∉ st.visited ∧
      p = p₁.comp p₂ ∧
      st.gVal x.val ≤ G.pathCost p₁ := by
  induction p with
  | nil =>
    exact ⟨⟨s⟩, .nil, .nil, hv, rfl, by simp [inv.source_g]⟩
  | @cons b v p' e ih =>
    by_cases hb : b.val ∈ st.visited
    · refine ⟨v, p'.cons e, .nil, hv, rfl, ?_⟩
      calc
        st.gVal v.val ≤ st.gVal b.val + (e.1 : ℝ≥0∞) :=
          inv.relaxed b.val hb v.val hv e.1 e.2
        _ = G.optDist s b.val + G.arrowWeight e := by
          rw [inv.exact_visited b.val hb]; rfl
        _ ≤ G.pathCost p' + G.arrowWeight e :=
          add_le_add_left (G.optDist_le_pathCost p') _
        _ = G.pathCost (p'.cons e) := (G.pathCost_cons p' e).symm
    · obtain ⟨x, p₁, p₂, hx, hcomp, hle⟩ := ih hb
      exact ⟨x, p₁, p₂.cons e, hx, by rw [Quiver.Path.comp_cons, ← hcomp], hle⟩

/-- The loop invariant holds at the initial state of Algorithm 2. -/
theorem AStarInv.init (G : WeightedDigraph V) (h : V → ℝ≥0∞) (s : V) :
    AStarInv G h s (AStarState.init (fun _ => h) s) := by
  refine ⟨AStarState.init_gVal_self _ s, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v = s
    · subst hv; simp
    · simp [AStarState.init_gVal_of_ne _ hv]
  · intro v hv
    by_cases hvs : v = s
    · subst hvs; exact ⟨.nil, by simp⟩
    · exact absurd (AStarState.init_gVal_of_ne _ hvs) hv
  · intro v hv; simp at hv
  · intro a ha; simp at ha
  · intro v
    by_cases hv : v = s
    · subst hv; simp
    · simp [AStarState.init_gVal_of_ne _ hv, AStarState.init_fVal_of_ne _ hv]

/-- One step of Algorithm 2 with a consistent heuristic preserves `AStarInv` (`main.tex:234`). -/
theorem AStarInv.step {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    (hc : G.IsConsistent t h) {st st' : AStarState V}
    (inv : AStarInv G h s st) (hstep : AStarStep G (fun _ => h) t st st') :
    AStarInv G h s st' := by
  classical
  obtain ⟨_, i, hi_vis, hi_fin, hi_min, rfl⟩ := hstep
  have hgi_ne_top : st.gVal i ≠ ⊤ := by
    intro htop
    have hf := inv.f_eq i
    simp only [htop, ↓reduceIte] at hf
    exact hi_fin hf
  have hfi_eq : st.fVal i = st.gVal i + h i := by
    simpa [hgi_ne_top] using inv.f_eq i
  have hhi_ne_top : h i ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hfi_eq
    exact hi_fin hfi_eq
  -- Key optimality step: when `i` is extracted, `g(i) = optDist s i`.
  have hi_exact : st.gVal i = G.optDist s i := by
    apply le_antisymm _ (inv.optDist_le i)
    refine G.le_optDist fun p => ?_
    obtain ⟨x, p₁, p₂, hx_vis, hcomp, hgx⟩ := inv.cut p hi_vis
    have hgx_ne_top : st.gVal x.val ≠ ⊤ :=
      ne_top_of_le_ne_top (G.pathCost_ne_top p₁) hgx
    have hfx_eq : st.fVal x.val = st.gVal x.val + h x.val := by
      simpa [hgx_ne_top] using inv.f_eq x.val
    have hle_sum : st.gVal i + h i ≤ G.pathCost p + h i := by
      calc
        st.gVal i + h i = st.fVal i := hfi_eq.symm
        _ ≤ st.fVal x.val := hi_min x.val hx_vis
        _ = st.gVal x.val + h x.val := hfx_eq
        _ ≤ G.pathCost p₁ + (G.pathCost p₂ + h i) :=
          add_le_add hgx (le_pathCost_add_of_isConsistent hc p₂)
        _ = G.pathCost (p₁.comp p₂) + h i := by rw [G.pathCost_comp, add_assoc]
        _ = G.pathCost p + h i := by rw [← hcomp]
    exact (ENNReal.add_le_add_iff_right hhi_ne_top).mp hle_sum
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_antisymm ((relaxAStar_gVal_le G _ st i s).trans inv.source_g.le) zero_le
  · intro v
    by_cases himp : ∃ c, G.weight i v = some c ∧
        v ∉ (relaxAStar G (fun _ => h) st i).visited ∧ st.gVal i + (c : ℝ≥0∞) < st.gVal v
    · obtain ⟨c, hw, hv_vis, hlt⟩ := himp
      rw [(relaxAStar_of_improve G (fun _ => h) st hw hv_vis hlt).1, hi_exact]
      exact G.optDist_le_edge hw
    · have hno : ∀ c, G.weight i v = some c →
          v ∈ (relaxAStar G (fun _ => h) st i).visited ∨ st.gVal v ≤ st.gVal i + (c : ℝ≥0∞) := by
        intro c hw
        by_contra hcon
        push Not at hcon
        exact himp ⟨c, hw, hcon.1, hcon.2⟩
      rw [(relaxAStar_of_not_improve G (fun _ => h) st hno).1]
      exact inv.optDist_le v
  · intro v hv_fin
    by_cases himp : ∃ c, G.weight i v = some c ∧
        v ∉ (relaxAStar G (fun _ => h) st i).visited ∧ st.gVal i + (c : ℝ≥0∞) < st.gVal v
    · obtain ⟨c, hw, hv_vis, hlt⟩ := himp
      rw [(relaxAStar_of_improve G (fun _ => h) st hw hv_vis hlt).1]
      obtain ⟨p, hp⟩ := inv.realizable i hgi_ne_top
      let e : (⟨i⟩ : G.Vertex) ⟶ ⟨v⟩ := ⟨c, hw⟩
      exact ⟨p.cons e, by rw [G.pathCost_cons, hp]; rfl⟩
    · have hno : ∀ c, G.weight i v = some c →
          v ∈ (relaxAStar G (fun _ => h) st i).visited ∨ st.gVal v ≤ st.gVal i + (c : ℝ≥0∞) := by
        intro c hw
        by_contra hcon
        push Not at hcon
        exact himp ⟨c, hw, hcon.1, hcon.2⟩
      have hgv := (relaxAStar_of_not_improve G (fun _ => h) st hno).1
      rw [hgv] at hv_fin ⊢
      exact inv.realizable v hv_fin
  · intro v hv
    rw [mem_visited_relaxAStar] at hv
    rw [relaxAStar_gVal_of_mem_visited G (fun _ => h) st i v hv]
    rcases hv with rfl | hv'
    · exact hi_exact
    · exact inv.exact_visited v hv'
  · intro a ha b hb c hw
    rw [mem_visited_relaxAStar] at ha
    rw [relaxAStar_gVal_of_mem_visited G (fun _ => h) st i a ha]
    rcases ha with ha_eq | ha'
    · rw [ha_eq] at hw ⊢
      by_cases hlt : st.gVal i + (c : ℝ≥0∞) < st.gVal b
      · rw [(relaxAStar_of_improve G (fun _ => h) st hw hb hlt).1]
      · have hle : st.gVal b ≤ st.gVal i + (c : ℝ≥0∞) := le_of_not_gt hlt
        exact (relaxAStar_gVal_le G (fun _ => h) st i b).trans hle
    · have hb' : b ∉ st.visited := fun h => hb ((mem_visited_relaxAStar G _ st i b).mpr (Or.inr h))
      exact (relaxAStar_gVal_le G (fun _ => h) st i b).trans (inv.relaxed a ha' b hb' c hw)
  · intro v
    by_cases himp : ∃ c, G.weight i v = some c ∧
        v ∉ (relaxAStar G (fun _ => h) st i).visited ∧ st.gVal i + (c : ℝ≥0∞) < st.gVal v
    · obtain ⟨c, hw, hv_vis, hlt⟩ := himp
      have hres := relaxAStar_of_improve G (fun _ => h) st hw hv_vis hlt
      have hne : st.gVal i + (c : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hgi_ne_top, ENNReal.coe_ne_top⟩
      rw [hres.1, hres.2.1]
      simp only [hne, ↓reduceIte]
    · have hno : ∀ c, G.weight i v = some c →
          v ∈ (relaxAStar G (fun _ => h) st i).visited ∨ st.gVal v ≤ st.gVal i + (c : ℝ≥0∞) := by
        intro c hw
        by_contra hcon
        push Not at hcon
        exact himp ⟨c, hw, hcon.1, hcon.2⟩
      have hres := relaxAStar_of_not_improve G (fun _ => h) st hno
      rw [hres.1, hres.2.1]
      exact inv.f_eq v

/-- The loop invariant holds throughout any multi-step trace of Algorithm 2 under a consistent
heuristic. -/
theorem AStarInv.of_trace {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    (hc : G.IsConsistent t h) {st : AStarState V}
    (htrace : AStarTrace G (fun _ => h) t (AStarState.init (fun _ => h) s) st) :
    AStarInv G h s st := by
  induction htrace with
  | refl => exact AStarInv.init G h s
  | tail _ hstep ih => exact ih.step hc hstep

/-- Under a consistent heuristic, once any node `v` is expanded (visited) by Algorithm 2, its
tentative distance `g(v)` equals the true shortest-path distance from `s` (`main.tex:234`). -/
theorem astar_consistent_optimal_when_visited {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    (hc : G.IsConsistent t h) {st : AStarState V}
    (htrace : AStarTrace G (fun _ => h) t (AStarState.init (fun _ => h) s) st)
    {v : V} (hv : v ∈ st.visited) :
    st.gVal v = G.optDist s v :=
  (AStarInv.of_trace hc htrace).exact_visited v hv

/-- When Algorithm 2 with a consistent heuristic marks target `t` visited, it has found the exact
shortest-path distance `optDist s t` and a shortest path from `s` to `t` (`main.tex:234`). -/
theorem astar_consistent_optimal_at_target {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    (hc : G.IsConsistent t h) {st : AStarState V}
    (htrace : AStarTrace G (fun _ => h) t (AStarState.init (fun _ => h) s) st)
    (ht : t ∈ st.visited) (hfin : G.optDist s t ≠ ⊤) :
    st.gVal t = G.optDist s t ∧
      ∃ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩, G.IsShortestPath p := by
  have inv := AStarInv.of_trace hc htrace
  have hgt : st.gVal t = G.optDist s t := inv.exact_visited t ht
  obtain ⟨p, hp⟩ := inv.realizable t (hgt.symm ▸ hfin)
  exact ⟨hgt, p, hp.trans hgt⟩

/-- On any finite graph, Algorithm 2 with a consistent heuristic terminates in at most `|V|` steps
at a terminal state `st` whose `g(t)` equals `optDist s t` (and visits `t` whenever `t` is
reachable from `s`, `main.tex:201-234`). -/
theorem astar_consistent_terminates [Finite V] {G : WeightedDigraph V} {t s : V} {h : V → ℝ≥0∞}
    (hc : G.IsConsistent t h) :
    ∃ st : AStarState V,
      AStarTrace G (fun _ => h) t (AStarState.init (fun _ => h) s) st ∧
      AStarTerminal t st ∧
      st.gVal t = G.optDist s t ∧
      (G.optDist s t ≠ ⊤ → t ∈ st.visited) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  -- Induct on the remaining number of unvisited vertices `|V| - st.visited.card`.
  have hreach : ∀ k : ℕ, ∀ st : AStarState V,
      AStarTrace G (fun _ => h) t (AStarState.init (fun _ => h) s) st →
      Fintype.card V - st.visited.card ≤ k →
      ∃ st' : AStarState V,
        AStarTrace G (fun _ => h) t (AStarState.init (fun _ => h) s) st' ∧
        AStarTerminal t st' := by
    intro k
    induction k with
    | zero =>
      intro st htr hcard
      have hall : st.visited = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : st.visited.card ≤ Fintype.card V := Finset.card_le_univ _
        omega
      exact ⟨st, htr, Or.inl (hall ▸ Finset.mem_univ t)⟩
    | succ k ih =>
      intro st htr hcard
      by_cases hterm : AStarTerminal t st
      · exact ⟨st, htr, hterm⟩
      · unfold AStarTerminal at hterm
        push Not at hterm
        obtain ⟨ht_vis, v₀, hv₀_vis, hv₀_fin⟩ := hterm
        let unvis : Finset V := Finset.univ.filter (fun v => v ∉ st.visited)
        have hunvis_ne : unvis.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀_vis⟩⟩
        obtain ⟨i, hi_mem, hi_min⟩ := Finset.exists_min_image unvis st.fVal hunvis_ne
        have hi_vis : i ∉ st.visited := (Finset.mem_filter.mp hi_mem).2
        have hi_min' : ∀ v ∉ st.visited, st.fVal i ≤ st.fVal v := fun v hv =>
          hi_min v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        have hi_fin : st.fVal i ≠ ⊤ :=
          ne_top_of_le_ne_top hv₀_fin (hi_min' v₀ hv₀_vis)
        let st₁ := relaxAStar G (fun _ => h) st i
        have hstep : AStarStep G (fun _ => h) t st st₁ :=
          ⟨ht_vis, i, hi_vis, hi_fin, hi_min', rfl⟩
        have hcard₁ : st₁.visited.card = st.visited.card + 1 := by
          have hvis : st₁.visited = insert i st.visited := by
            ext x
            rw [Finset.mem_insert]
            exact mem_visited_relaxAStar G _ st i x
          rw [hvis, Finset.card_insert_of_notMem hi_vis]
        exact ih st₁ (htr.tail hstep) (by omega)
  obtain ⟨st, htr, hterm⟩ :=
    hreach (Fintype.card V) (AStarState.init (fun _ => h) s) Relation.ReflTransGen.refl (by simp)
  have inv := AStarInv.of_trace hc htr
  have hgt_eq : st.gVal t = G.optDist s t := by
    rcases hterm with ht | htop
    · exact inv.exact_visited t ht
    · by_cases ht_vis : t ∈ st.visited
      · exact inv.exact_visited t ht_vis
      · have hdist_top : G.optDist s t = ⊤ := by
          refine le_antisymm le_top (G.le_optDist fun p => ?_)
          obtain ⟨x, p₁, p₂, hx_vis, _, hgx⟩ := inv.cut p ht_vis
          have hgx_fin : st.gVal x.val ≠ ⊤ :=
            ne_top_of_le_ne_top (G.pathCost_ne_top p₁) hgx
          have hfx := inv.f_eq x.val
          rw [htop x.val hx_vis] at hfx
          simp only [hgx_fin, ↓reduceIte] at hfx
          have hhx_top : h x.val = ⊤ := by
            by_contra hhx_fin
            exact ENNReal.add_ne_top.mpr ⟨hgx_fin, hhx_fin⟩ hfx.symm
          have hadm : h x.val ≤ G.pathCost p₂ :=
            (isAdmissible_of_isConsistent hc x.val).trans (G.optDist_le_pathCost p₂)
          rw [hhx_top] at hadm
          exact absurd (top_le_iff.mp hadm) (G.pathCost_ne_top p₂)
        rw [hdist_top]
        exact top_le_iff.mp (hdist_top ▸ inv.optDist_le t)
  refine ⟨st, htr, hterm, hgt_eq, fun hfin => ?_⟩
  rcases hterm with ht | htop
  · exact ht
  · by_contra ht_vis
    obtain ⟨p, _, hp⟩ := G.exists_shortest_acyclic_path hfin
    obtain ⟨x, p₁, p₂, hx_vis, _, hgx⟩ := inv.cut p ht_vis
    have hgx_fin : st.gVal x.val ≠ ⊤ := ne_top_of_le_ne_top (G.pathCost_ne_top p₁) hgx
    have hhx_fin : h x.val ≠ ⊤ :=
      ne_top_of_le_ne_top (G.pathCost_ne_top p₂)
        ((isAdmissible_of_isConsistent hc x.val).trans (G.optDist_le_pathCost p₂))
    have hfx := inv.f_eq x.val
    rw [htop x.val hx_vis] at hfx
    simp only [hgx_fin, ↓reduceIte] at hfx
    exact ENNReal.add_ne_top.mpr ⟨hgx_fin, hhx_fin⟩ hfx.symm

/-- Algorithm 1 (`Dijkstra(G, s, t)`, `main.tex:167-195`) is the `h = 0` specialization of
Algorithm 2: when `t` is marked visited, it returns the exact shortest-path distance and a
shortest path from `s` to `t`. -/
theorem dijkstra_optimal_at_target {G : WeightedDigraph V} {t s : V} {st : AStarState V}
    (htrace : AStarTrace G (fun _ _ => 0) t (AStarState.init (fun _ _ => 0) s) st)
    (ht : t ∈ st.visited) (hfin : G.optDist s t ≠ ⊤) :
    st.gVal t = G.optDist s t ∧
      ∃ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩, G.IsShortestPath p :=
  astar_consistent_optimal_at_target (isConsistent_zero G t) htrace ht hfin

/-- Termination and optimality of single-pair Dijkstra (Algorithm 1, `main.tex:167-195`) on any
finite graph with nonnegative edge weights. -/
theorem dijkstra_terminates [Finite V] (G : WeightedDigraph V) (s t : V) :
    ∃ st : AStarState V,
      AStarTrace G (fun _ _ => 0) t (AStarState.init (fun _ _ => 0) s) st ∧
      AStarTerminal t st ∧
      st.gVal t = G.optDist s t ∧
      (G.optDist s t ≠ ⊤ → t ∈ st.visited) :=
  astar_consistent_terminates (isConsistent_zero G t)

end AStarAlgorithm

/-! ### Worst-Case Branching-Factor Path Bound (Section 4.3, `main.tex:236`) -/

section BranchingBound

variable {V : Type*}

/-- If every vertex in a finite weighted digraph has outdegree at most `b`, then the number of
directed paths of length `d` starting at `s` is at most `b^d` (`main.tex:236`, exponential `O(b^d)`
worst-case search-tree bound). -/
theorem card_paths_of_length_le_pow [Fintype V] (G : WeightedDigraph V) (s : V) (b d : ℕ)
    (hb : ∀ u : V, (Finset.univ.filter fun v : V => (G.weight u v).isSome).card ≤ b) :
    Nat.card { p : Σ v : G.Vertex, Quiver.Path (⟨s⟩ : G.Vertex) v // p.2.length = d } ≤ b ^ d := by
  classical
  induction d with
  | zero =>
    let A₀ := { p : Σ v : G.Vertex, Quiver.Path (⟨s⟩ : G.Vertex) v // p.2.length = 0 }
    have hsub : Subsingleton A₀ := by
      refine ⟨fun ⟨⟨v₁, p₁⟩, h₁⟩ ⟨⟨v₂, p₂⟩, h₂⟩ => ?_⟩
      obtain rfl := Quiver.Path.eq_of_length_zero p₁ h₁
      obtain rfl := Quiver.Path.eq_of_length_zero p₂ h₂
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p₁ h₁
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p₂ h₂
      rfl
    have : Finite A₀ :=
      Finite.of_injective (fun _ : A₀ => ()) (fun a b _ => Subsingleton.elim a b)
    have : Fintype A₀ := Fintype.ofFinite A₀
    have hle : Nat.card A₀ ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    simpa [pow_zero] using hle
  | succ d ih =>
    let A := { p : Σ v : G.Vertex, Quiver.Path (⟨s⟩ : G.Vertex) v // p.2.length = d }
    let B := { p : Σ v : G.Vertex, Quiver.Path (⟨s⟩ : G.Vertex) v // p.2.length = d + 1 }
    have hfinA : Finite A := by
      let enc : A → (Fin (d + 1) → V) := fun ⟨⟨_, p⟩, hp⟩ i =>
        (p.vertices[i.1]'(by rw [Quiver.Path.vertices_length, hp]; exact i.2)).val
      refine Finite.of_injective enc ?_
      intro ⟨⟨v₁, p₁⟩, h₁⟩ ⟨⟨v₂, p₂⟩, h₂⟩ heq
      have hv : v₁ = v₂ := by
        have hlast := congrFun heq ⟨d, Nat.lt_succ_self d⟩
        have hl₁ : p₁.vertices[d]'(by rw [Quiver.Path.vertices_length, h₁]; omega) = v₁ := by
          have hget := Quiver.Path.vertices_getLast p₁
          rw [List.getLast_eq_getElem] at hget
          convert hget using 2
          rw [Quiver.Path.vertices_length, h₁]
          omega
        have hl₂ : p₂.vertices[d]'(by rw [Quiver.Path.vertices_length, h₂]; omega) = v₂ := by
          have hget := Quiver.Path.vertices_getLast p₂
          rw [List.getLast_eq_getElem] at hget
          convert hget using 2
          rw [Quiver.Path.vertices_length, h₂]
          omega
        exact WeightedDigraph.Vertex.ext (by simpa only [enc, hl₁, hl₂] using hlast)
      subst hv
      apply Subtype.ext
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
      apply G.path_eq_of_vertices_eq
      apply List.ext_getElem
        (by rw [Quiver.Path.vertices_length, Quiver.Path.vertices_length, h₁, h₂])
      intro i hi₁ hi₂
      have hi : i < d + 1 := by rw [Quiver.Path.vertices_length, h₁] at hi₁; exact hi₁
      exact WeightedDigraph.Vertex.ext (congrFun heq ⟨i, hi⟩)
    have : Fintype A := Fintype.ofFinite A
    let fiber : A → Type _ := fun a => { w : V // (G.weight a.1.1.val w).isSome }
    let g : B → Σ a : A, fiber a := fun ⟨⟨v, p⟩, hp⟩ =>
      match p, hp with
      | .cons p' e, hp =>
        ⟨⟨⟨_, p'⟩, Nat.succ.inj hp⟩, ⟨v.val, by rw [e.2]; rfl⟩⟩
    have hg_inj : Function.Injective g := by
      intro ⟨⟨v₁, p₁⟩, h₁⟩ ⟨⟨v₂, p₂⟩, h₂⟩ heq
      cases p₁ with
      | nil => simp at h₁
      | @cons u₁ _ p₁' e₁ =>
        cases p₂ with
        | nil => simp at h₂
        | @cons u₂ _ p₂' e₂ =>
          simp only [g, Sigma.mk.injEq] at heq
          obtain ⟨hA, hfib⟩ := heq
          have hA' : (⟨u₁, p₁'⟩ : Σ v : G.Vertex, Quiver.Path (⟨s⟩ : G.Vertex) v) = ⟨u₂, p₂'⟩ :=
            congrArg Subtype.val hA
          cases hA'
          have hv : v₁ = v₂ := by
            have hval := congrArg Subtype.val (eq_of_heq hfib)
            exact WeightedDigraph.Vertex.ext hval
          subst hv
          rw [Subsingleton.elim e₁ e₂]
    have hcard_le : Nat.card B ≤ Nat.card (Σ a : A, fiber a) :=
      Nat.card_le_card_of_injective g hg_inj
    have hsigma : Nat.card (Σ a : A, fiber a) = ∑ a : A, Fintype.card (fiber a) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hsum_le : ∑ a : A, Fintype.card (fiber a) ≤ ∑ _a : A, b := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Fintype.card_subtype]
      exact hb a.1.1.val
    calc
      Nat.card B ≤ ∑ a : A, Fintype.card (fiber a) := hsigma ▸ hcard_le
      _ ≤ ∑ _a : A, b := hsum_le
      _ = Fintype.card A * b := by simp
      _ = Nat.card A * b := by rw [Nat.card_eq_fintype_card]
      _ ≤ b ^ d * b := Nat.mul_le_mul_right b ih
      _ = b ^ (d + 1) := by rw [pow_succ]

end BranchingBound

end Papers.arxiv_2208_00312
