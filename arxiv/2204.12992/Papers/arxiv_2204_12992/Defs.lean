module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien Mai, The Viet Bui, Quoc Phong Nguyen,
   Tho V. Le, "Estimation of Recursive Route Choice Models with Incomplete Trip Observations",
   arXiv:2204.12992 (v1), https://arxiv.org/abs/2204.12992. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Recursive Route Choice Models and Incomplete Trips

Shared data structures, path-transition and path-stitching operators, Recursive Logit (RL) and
Nested Recursive Logit (NRL) Bellman specifications, Borlänge empirical attribute specifications,
and substochastic reaching-probability linear-system definitions for `arXiv:2204.12992v1`.

All mathematical definitions reside inside a plain non-`@[expose]` `public section` paired with
explicit `_def`, `_apply`, and `_iff` unfolding lemmas, while `structure RouteNetwork` exposes
its constructor and fields so downstream modules can construct networks and access fields directly.
-/

open scoped Matrix

namespace Papers.arxiv_2204_12992

public section

variable {L : Type*}

/-! ### 1. Route Choice Network Carrier and Adjacency Digraph -/

/-- A route choice link network over an extended link type `L` ($\widetilde{\mathcal{A}} =
\mathcal{A} \cup \{d\}$), equipped with an outgoing link neighborhood `outgoing k` ($A(k)$) for
each link `k` and an absorbing destination dummy link `dest` ($d$) with `outgoing dest = ∅`. -/
structure RouteNetwork (L : Type*) where
  /-- The finite set $A(k)$ of outgoing links directly reachable from link $k$. -/
  outgoing : L → Finset L
  /-- The absorbing destination dummy link $d \in \widetilde{\mathcal{A}}$. -/
  dest : L
  /-- The destination dummy link $d$ is absorbing and has no outgoing links ($A(d) = \emptyset$). -/
  outgoing_dest : outgoing dest = ∅

attribute [simp, grind =] RouteNetwork.outgoing_dest

/-- Every non-destination link $k \neq d$ in `net` has at least one outgoing link ($A(k) \neq
\emptyset$). -/
def RouteNetwork.HasNonemptyOutgoing (net : RouteNetwork L) : Prop :=
  ∀ k ≠ net.dest, (net.outgoing k).Nonempty

/-- Definitional expansion of `RouteNetwork.HasNonemptyOutgoing`. -/
theorem RouteNetwork.hasNonemptyOutgoing_def (net : RouteNetwork L) :
    net.HasNonemptyOutgoing = (∀ k ≠ net.dest, (net.outgoing k).Nonempty) := by rfl

/-- Unfolding equivalence for `RouteNetwork.HasNonemptyOutgoing`. -/
@[simp, grind =]
theorem RouteNetwork.hasNonemptyOutgoing_iff {net : RouteNetwork L} :
    net.HasNonemptyOutgoing ↔ ∀ k ≠ net.dest, (net.outgoing k).Nonempty := by exact Iff.rfl

/-- Paper assumption that deterministic instantaneous utilities $v(a \mid k)$ for outgoing links
$a \in A(k)$ are strictly negative. -/
def RouteNetwork.HasNegativeUtilities (net : RouteNetwork L) (v : L → L → ℝ) : Prop :=
  ∀ k a, a ∈ net.outgoing k → v k a < 0

/-- Definitional expansion of `RouteNetwork.HasNegativeUtilities`. -/
theorem RouteNetwork.hasNegativeUtilities_def (net : RouteNetwork L) (v : L → L → ℝ) :
    net.HasNegativeUtilities v = (∀ k a, a ∈ net.outgoing k → v k a < 0) := by rfl

/-- Unfolding equivalence for `RouteNetwork.HasNegativeUtilities`. -/
@[simp, grind =]
theorem RouteNetwork.hasNegativeUtilities_iff {net : RouteNetwork L} {v : L → L → ℝ} :
    net.HasNegativeUtilities v ↔ ∀ k a, a ∈ net.outgoing k → v k a < 0 := by exact Iff.rfl

/-- Compatibility predicate expressing that transition matrix `P` assigns zero weight outside
`net.outgoing`. -/
def RouteNetwork.SupportsMatrix (net : RouteNetwork L) (P : L → L → ℝ) : Prop :=
  ∀ k a, a ∉ net.outgoing k → P k a = 0

/-- Definitional expansion of `RouteNetwork.SupportsMatrix`. -/
theorem RouteNetwork.supportsMatrix_def (net : RouteNetwork L) (P : L → L → ℝ) :
    net.SupportsMatrix P = (∀ k a, a ∉ net.outgoing k → P k a = 0) := by rfl

/-- Unfolding equivalence for `RouteNetwork.SupportsMatrix`. -/
@[simp, grind =]
theorem RouteNetwork.supportsMatrix_iff {net : RouteNetwork L} {P : L → L → ℝ} :
    net.SupportsMatrix P ↔ ∀ k a, a ∉ net.outgoing k → P k a = 0 := by exact Iff.rfl

/-- Canonical directed graph `Digraph L` induced by the outgoing link sets of `net`. -/
def RouteNetwork.toDigraph (net : RouteNetwork L) : Digraph L :=
  Digraph.ofArcSet {p | p.2 ∈ net.outgoing p.1}

/-- Definitional expansion of `RouteNetwork.toDigraph`. -/
theorem RouteNetwork.toDigraph_def (net : RouteNetwork L) :
    net.toDigraph = Digraph.ofArcSet {p | p.2 ∈ net.outgoing p.1} := by rfl

/-- Adjacency in `net.toDigraph` is membership in `net.outgoing`. -/
@[simp, grind =]
theorem RouteNetwork.toDigraph_adj (net : RouteNetwork L) (k a : L) :
    net.toDigraph.Adj k a ↔ a ∈ net.outgoing k := by
  rw [RouteNetwork.toDigraph_def, Digraph.ofArcSet_adj]; rfl

/-- At `net.dest`, `net.toDigraph` has no outgoing edges. -/
theorem RouteNetwork.not_toDigraph_adj_dest (net : RouteNetwork L) (a : L) :
    ¬ net.toDigraph.Adj net.dest a := by
  simp

/-- If every link can reach `net.dest` in `net.toDigraph`, then every non-destination link has at
least one outgoing link. -/
theorem RouteNetwork.hasNonemptyOutgoing_of_reflTransGen_dest (net : RouteNetwork L)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest) :
    net.HasNonemptyOutgoing := by
  intro k hk
  cases Relation.ReflTransGen.cases_head (hreach k) with
  | inl heq => exact (hk heq).elim
  | inr hstep =>
    rcases hstep with ⟨a, ha, _⟩
    exact ⟨a, (net.toDigraph_adj k a).mp ha⟩

/-! ### 2. Connected/Unconnected Pairs, Transition Pairs, and Path Completeness -/

/-- A link pair `p = (k, a)` is connected in `net` if $a \in A(k)$. -/
def RouteNetwork.IsConnectedPair (net : RouteNetwork L) (p : L × L) : Prop :=
  p.2 ∈ net.outgoing p.1

/-- Definitional expansion of `RouteNetwork.IsConnectedPair`. -/
theorem RouteNetwork.isConnectedPair_def (net : RouteNetwork L) (p : L × L) :
    net.IsConnectedPair p = (p.2 ∈ net.outgoing p.1) := by rfl

/-- Unfolding equivalence for `RouteNetwork.IsConnectedPair`. -/
@[simp, grind =]
theorem RouteNetwork.isConnectedPair_iff {net : RouteNetwork L} {p : L × L} :
    net.IsConnectedPair p ↔ p.2 ∈ net.outgoing p.1 := by exact Iff.rfl

/-- A link pair `p = (k, a)` is unconnected in `net` if $a \notin A(k)$. -/
def RouteNetwork.IsUnconnectedPair (net : RouteNetwork L) (p : L × L) : Prop :=
  p.2 ∉ net.outgoing p.1

/-- Definitional expansion of `RouteNetwork.IsUnconnectedPair`. -/
theorem RouteNetwork.isUnconnectedPair_def (net : RouteNetwork L) (p : L × L) :
    net.IsUnconnectedPair p = (p.2 ∉ net.outgoing p.1) := by rfl

/-- Unfolding equivalence for `RouteNetwork.IsUnconnectedPair`. -/
@[simp, grind =]
theorem RouteNetwork.isUnconnectedPair_iff {net : RouteNetwork L} {p : L × L} :
    net.IsUnconnectedPair p ↔ p.2 ∉ net.outgoing p.1 := by exact Iff.rfl

/-- A link pair is unconnected if and only if it is not connected. -/
theorem RouteNetwork.isUnconnectedPair_iff_not_isConnectedPair (net : RouteNetwork L) (p : L × L) :
    net.IsUnconnectedPair p ↔ ¬ net.IsConnectedPair p := by exact Iff.rfl

/-- The list of consecutive link transition pairs $((k_0, k_1), (k_1, k_2), \dots,
(k_{\mathcal{T}-1}, k_{\mathcal{T}}))$ along a path observation $\sigma = [k_0, k_1, \dots,
k_{\mathcal{T}}]$. -/
def pathTransitionPairs (σ : List L) : List (L × L) := σ.zip σ.tail

/-- Definitional expansion of `pathTransitionPairs`. -/
theorem pathTransitionPairs_def (σ : List L) : pathTransitionPairs σ = σ.zip σ.tail := by rfl

/-- The empty path has no consecutive link transition pairs. -/
@[simp, grind =]
theorem pathTransitionPairs_nil : pathTransitionPairs ([] : List L) = [] := by rfl

/-- A singleton path `[k]` has no consecutive link transition pairs. -/
@[simp, grind =]
theorem pathTransitionPairs_singleton (k : L) : pathTransitionPairs [k] = [] := by rfl

/-- Cons-cons recurrence for `pathTransitionPairs`. -/
@[simp, grind =]
theorem pathTransitionPairs_cons_cons (k₀ k₁ : L) (rest : List L) :
    pathTransitionPairs (k₀ :: k₁ :: rest) =
      (k₀, k₁) :: pathTransitionPairs (k₁ :: rest) := by rfl

/-- Splice formula for `pathTransitionPairs` at a junction link `k₁`:
`pathTransitionPairs (pref ++ k₁ :: rest) = pathTransitionPairs (pref ++ [k₁]) ++
pathTransitionPairs (k₁ :: rest)`. -/
theorem pathTransitionPairs_append_cons (pref : List L) (k₁ : L) (rest : List L) :
    pathTransitionPairs (pref ++ k₁ :: rest) =
      pathTransitionPairs (pref ++ [k₁]) ++ pathTransitionPairs (k₁ :: rest) := by
  induction pref with
  | nil => simp
  | cons a bs ih =>
    cases bs with
    | nil => simp
    | cons b bs' =>
      change pathTransitionPairs (a :: b :: (bs' ++ k₁ :: rest)) =
        pathTransitionPairs (a :: b :: (bs' ++ [k₁])) ++ pathTransitionPairs (k₁ :: rest)
      rw [pathTransitionPairs_cons_cons, pathTransitionPairs_cons_cons, ← List.cons_append, ih,
        List.cons_append, ← List.cons_append]

/-- A path observation $\sigma$ is complete in `net` if every consecutive link transition pair
$(k_t, k_{t+1})$ along $\sigma$ satisfies $k_{t+1} \in A(k_t)$. -/
def RouteNetwork.IsCompletePath (net : RouteNetwork L) (σ : List L) : Prop :=
  ∀ p ∈ pathTransitionPairs σ, net.IsConnectedPair p

/-- Definitional expansion of `RouteNetwork.IsCompletePath`. -/
theorem RouteNetwork.isCompletePath_def (net : RouteNetwork L) (σ : List L) :
    net.IsCompletePath σ = (∀ p ∈ pathTransitionPairs σ, net.IsConnectedPair p) := by rfl

/-- Unfolding equivalence for `RouteNetwork.IsCompletePath`. -/
@[simp, grind =]
theorem RouteNetwork.isCompletePath_iff {net : RouteNetwork L} {σ : List L} :
    net.IsCompletePath σ ↔ ∀ p ∈ pathTransitionPairs σ, net.IsConnectedPair p := by exact Iff.rfl

/-- The empty path is vacuously complete. -/
theorem RouteNetwork.isCompletePath_nil (net : RouteNetwork L) : net.IsCompletePath [] := by
  simp [RouteNetwork.isCompletePath_iff]

/-- Any single-link path `[k]` is complete. -/
theorem RouteNetwork.isCompletePath_singleton (net : RouteNetwork L) (k : L) :
    net.IsCompletePath [k] := by simp [RouteNetwork.isCompletePath_iff]

/-- A multi-step path `k₀ :: k₁ :: rest` is complete iff `k₁ ∈ net.outgoing k₀` and `k₁ :: rest`
is complete. -/
theorem RouteNetwork.isCompletePath_cons_cons_iff (net : RouteNetwork L) (k₀ k₁ : L)
    (rest : List L) :
    net.IsCompletePath (k₀ :: k₁ :: rest) ↔
      k₁ ∈ net.outgoing k₀ ∧ net.IsCompletePath (k₁ :: rest) := by
  simp [RouteNetwork.isCompletePath_iff]

/-- Splice characterization of path completeness across `pref ++ k₁ :: rest`. -/
theorem RouteNetwork.isCompletePath_append_cons_iff (net : RouteNetwork L) (pref : List L)
    (k₁ : L) (rest : List L) :
    net.IsCompletePath (pref ++ k₁ :: rest) ↔
      net.IsCompletePath (pref ++ [k₁]) ∧ net.IsCompletePath (k₁ :: rest) := by
  rw [RouteNetwork.isCompletePath_iff, RouteNetwork.isCompletePath_iff,
    RouteNetwork.isCompletePath_iff, pathTransitionPairs_append_cons]
  simp only [List.mem_append]
  aesop

/-- A path observation $\sigma$ is incomplete in `net` if there is at least one consecutive link
transition pair $(k_t, k_{t+1})$ along $\sigma$ with $k_{t+1} \notin A(k_t)$. -/
def RouteNetwork.IsIncompletePath (net : RouteNetwork L) (σ : List L) : Prop :=
  ∃ p ∈ pathTransitionPairs σ, net.IsUnconnectedPair p

/-- Definitional expansion of `RouteNetwork.IsIncompletePath`. -/
theorem RouteNetwork.isIncompletePath_def (net : RouteNetwork L) (σ : List L) :
    net.IsIncompletePath σ = (∃ p ∈ pathTransitionPairs σ, net.IsUnconnectedPair p) := by rfl

/-- Unfolding equivalence for `RouteNetwork.IsIncompletePath`. -/
@[simp, grind =]
theorem RouteNetwork.isIncompletePath_iff {net : RouteNetwork L} {σ : List L} :
    net.IsIncompletePath σ ↔
      ∃ p ∈ pathTransitionPairs σ, net.IsUnconnectedPair p := by exact Iff.rfl

/-- A path observation $\sigma$ is incomplete in `net` if and only if it is not complete. -/
theorem RouteNetwork.isIncompletePath_iff_not_isCompletePath (net : RouteNetwork L) (σ : List L) :
    net.IsIncompletePath σ ↔ ¬ net.IsCompletePath σ := by
  simp [RouteNetwork.isIncompletePath_iff, RouteNetwork.isCompletePath_iff]

/-! ### 3. Connected/Unconnected Partition, Path Stitching, and First-Hit Paths -/

/-- The sublist $\sigma_n^1 = \{(g, h) \in \sigma_n \mid h \in A(g)\}$ of connected consecutive
link transition pairs along a path observation $\sigma$. -/
def connectedLinkPairs [DecidableEq L] (net : RouteNetwork L) (σ : List L) : List (L × L) :=
  (pathTransitionPairs σ).filter (fun p ↦ p.2 ∈ net.outgoing p.1)

/-- Definitional expansion of `connectedLinkPairs`. -/
theorem connectedLinkPairs_def [DecidableEq L] (net : RouteNetwork L) (σ : List L) :
    connectedLinkPairs net σ =
      (pathTransitionPairs σ).filter (fun p ↦ p.2 ∈ net.outgoing p.1) := by rfl

/-- The empty path has no connected link transition pairs. -/
@[simp, grind =]
theorem connectedLinkPairs_nil [DecidableEq L] (net : RouteNetwork L) :
    connectedLinkPairs net [] = [] := by
  rw [connectedLinkPairs_def, pathTransitionPairs_nil, List.filter_nil]

/-- A single-link path `[k]` has no connected link transition pairs. -/
@[simp, grind =]
theorem connectedLinkPairs_singleton [DecidableEq L] (net : RouteNetwork L) (k : L) :
    connectedLinkPairs net [k] = [] := by
  rw [connectedLinkPairs_def, pathTransitionPairs_singleton, List.filter_nil]

/-- Cons-cons recurrence for `connectedLinkPairs` when the first pair is connected. -/
@[simp]
theorem connectedLinkPairs_cons_cons_of_mem [DecidableEq L] (net : RouteNetwork L) {k₀ k₁ : L}
    (rest : List L) (h : k₁ ∈ net.outgoing k₀) :
    connectedLinkPairs net (k₀ :: k₁ :: rest) =
      (k₀, k₁) :: connectedLinkPairs net (k₁ :: rest) := by
  simp [connectedLinkPairs_def, h]

/-- Cons-cons recurrence for `connectedLinkPairs` when the first pair is unconnected. -/
@[simp]
theorem connectedLinkPairs_cons_cons_of_notMem [DecidableEq L] (net : RouteNetwork L) {k₀ k₁ : L}
    (rest : List L) (h : k₁ ∉ net.outgoing k₀) :
    connectedLinkPairs net (k₀ :: k₁ :: rest) = connectedLinkPairs net (k₁ :: rest) := by
  simp [connectedLinkPairs_def, h]

/-- The sublist $\sigma_n^2 = \sigma_n \setminus \sigma_n^1 = \{(g, h) \in \sigma_n \mid h \notin
A(g)\}$ of unconnected consecutive link transition pairs along a path observation $\sigma$. -/
def unconnectedLinkPairs [DecidableEq L] (net : RouteNetwork L) (σ : List L) : List (L × L) :=
  (pathTransitionPairs σ).filter (fun p ↦ p.2 ∉ net.outgoing p.1)

/-- Definitional expansion of `unconnectedLinkPairs`. -/
theorem unconnectedLinkPairs_def [DecidableEq L] (net : RouteNetwork L) (σ : List L) :
    unconnectedLinkPairs net σ =
      (pathTransitionPairs σ).filter (fun p ↦ p.2 ∉ net.outgoing p.1) := by rfl

/-- The empty path has no unconnected link transition pairs. -/
@[simp, grind =]
theorem unconnectedLinkPairs_nil [DecidableEq L] (net : RouteNetwork L) :
    unconnectedLinkPairs net [] = [] := by
  rw [unconnectedLinkPairs_def, pathTransitionPairs_nil, List.filter_nil]

/-- A single-link path `[k]` has no unconnected link transition pairs. -/
@[simp, grind =]
theorem unconnectedLinkPairs_singleton [DecidableEq L] (net : RouteNetwork L) (k : L) :
    unconnectedLinkPairs net [k] = [] := by
  rw [unconnectedLinkPairs_def, pathTransitionPairs_singleton, List.filter_nil]

/-- Cons-cons recurrence for `unconnectedLinkPairs` when the first pair is connected. -/
@[simp]
theorem unconnectedLinkPairs_cons_cons_of_mem [DecidableEq L] (net : RouteNetwork L) {k₀ k₁ : L}
    (rest : List L) (h : k₁ ∈ net.outgoing k₀) :
    unconnectedLinkPairs net (k₀ :: k₁ :: rest) = unconnectedLinkPairs net (k₁ :: rest) := by
  simp [unconnectedLinkPairs_def, h]

/-- Cons-cons recurrence for `unconnectedLinkPairs` when the first pair is unconnected. -/
@[simp]
theorem unconnectedLinkPairs_cons_cons_of_notMem [DecidableEq L] (net : RouteNetwork L) {k₀ k₁ : L}
    (rest : List L) (h : k₁ ∉ net.outgoing k₀) :
    unconnectedLinkPairs net (k₀ :: k₁ :: rest) =
      (k₀, k₁) :: unconnectedLinkPairs net (k₁ :: rest) := by
  simp [unconnectedLinkPairs_def, h]

/-- Splice filling paths `gs : List (List L)` into each unconnected transition pair of `σ` in
order. For an unconnected pair `(k₀, k₁)` and filling path `g`, `g.dropLast` is prepended to
the stitched continuation starting at `k₁`. -/
def stitchPathList [DecidableEq L] (net : RouteNetwork L) : List L → List (List L) → List L
  | [], _ => []
  | [k], _ => [k]
  | k₀ :: k₁ :: rest, gs =>
    if k₁ ∈ net.outgoing k₀ then
      k₀ :: stitchPathList net (k₁ :: rest) gs
    else
      match gs with
      | [] => k₀ :: stitchPathList net (k₁ :: rest) []
      | g :: gs' => g.dropLast ++ stitchPathList net (k₁ :: rest) gs'

/-- Stitch `Fin`-indexed filling paths `γ : Fin (unconnectedLinkPairs net σ).length → List L`
into the unconnected gaps of `σ`, realizing $(\sigma_n, \gamma_n)$ from Section 3. -/
def stitchIncompletePath [DecidableEq L] (net : RouteNetwork L) (σ : List L)
    (γ : Fin (unconnectedLinkPairs net σ).length → List L) : List L :=
  stitchPathList net σ (List.ofFn γ)

/-- Definitional expansion of `stitchIncompletePath`. -/
theorem stitchIncompletePath_def [DecidableEq L] (net : RouteNetwork L) (σ : List L)
    (γ : Fin (unconnectedLinkPairs net σ).length → List L) :
    stitchIncompletePath net σ γ = stitchPathList net σ (List.ofFn γ) := by rfl

/-- `stitchPathList` on the empty path returns `[]`. -/
@[simp]
theorem stitchPathList_nil [DecidableEq L] (net : RouteNetwork L) (gs : List (List L)) :
    stitchPathList net [] gs = [] := by rfl

/-- `stitchPathList` on a singleton path `[k]` returns `[k]`. -/
@[simp]
theorem stitchPathList_singleton [DecidableEq L] (net : RouteNetwork L) (k : L)
    (gs : List (List L)) : stitchPathList net [k] gs = [k] := by rfl

/-- `stitchPathList` on `k₀ :: k₁ :: rest` when `k₁ ∈ net.outgoing k₀`. -/
theorem stitchPathList_cons_cons_of_mem [DecidableEq L] (net : RouteNetwork L) {k₀ k₁ : L}
    (rest : List L) (gs : List (List L)) (h : k₁ ∈ net.outgoing k₀) :
    stitchPathList net (k₀ :: k₁ :: rest) gs = k₀ :: stitchPathList net (k₁ :: rest) gs := by
  simp [stitchPathList, h]

/-- `stitchPathList` on `k₀ :: k₁ :: rest` with filling head `g :: gs'` when
`k₁ ∉ net.outgoing k₀`. -/
theorem stitchPathList_cons_cons_of_notMem [DecidableEq L] (net : RouteNetwork L) {k₀ k₁ : L}
    (rest : List L) (g : List L) (gs' : List (List L)) (h : k₁ ∉ net.outgoing k₀) :
    stitchPathList net (k₀ :: k₁ :: rest) (g :: gs') =
      g.dropLast ++ stitchPathList net (k₁ :: rest) gs' := by
  simp [stitchPathList, h]

/-- The finite set of all `t`-step first-hitting complete paths in `net` starting at `k` and
hitting target link `a` for the first time at step `t` (length `t + 1`). -/
def firstHitPaths [DecidableEq L] (net : RouteNetwork L) (k a : L) : ℕ → Finset (List L)
  | 0 => if k = a then {[a]} else ∅
  | t + 1 =>
    if k = a then ∅
    else (net.outgoing k).biUnion fun b ↦ (firstHitPaths net b a t).image (k :: ·)

/-- Base case `t = 0` of `firstHitPaths`. -/
@[simp]
theorem firstHitPaths_zero [DecidableEq L] (net : RouteNetwork L) (k a : L) :
    firstHitPaths net k a 0 = if k = a then {[a]} else ∅ := by rfl

/-- Recursive case `t + 1` of `firstHitPaths` when `k = a`. -/
@[simp]
theorem firstHitPaths_succ_self [DecidableEq L] (net : RouteNetwork L) (a : L) (t : ℕ) :
    firstHitPaths net a a (t + 1) = ∅ := by simp [firstHitPaths]

/-- Recursive case `t + 1` of `firstHitPaths` when `k ≠ a`. -/
theorem firstHitPaths_succ_of_ne [DecidableEq L] (net : RouteNetwork L) {k a : L} (hne : k ≠ a)
    (t : ℕ) :
    firstHitPaths net k a (t + 1) =
      (net.outgoing k).biUnion fun b ↦ (firstHitPaths net b a t).image (k :: ·) := by
  simp [firstHitPaths, hne]

/-- The finite set of complete paths of length at most `Fintype.card L` from `k` to `net.dest`. On
any finite acyclic network, this contains every complete path from `k` to `net.dest`. -/
def completePathsToDest [Fintype L] [DecidableEq L] (net : RouteNetwork L) (k : L) :
    Finset (List L) :=
  (Finset.range (Fintype.card L)).biUnion (firstHitPaths net k net.dest)

/-- Definitional expansion of `completePathsToDest`. -/
theorem completePathsToDest_def [Fintype L] [DecidableEq L] (net : RouteNetwork L) (k : L) :
    completePathsToDest net k =
      (Finset.range (Fintype.card L)).biUnion (firstHitPaths net k net.dest) := by rfl

/-! ### 4. Section 2 RL and NRL Bellman Operators, Matrices, and Probabilities -/

/-- The Recursive Logit (RL) Bellman right-hand side
$\mu \ln \sum_{a \in A(k)} \exp((v(a \mid k) + V(a)) / \mu)$ at link $k$. -/
noncomputable def rlBellmanRHS (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ)
    (k : L) : ℝ :=
  μ * (net.outgoing k).logSumExp (fun a ↦ (v k a + V a) / μ)

/-- Definitional expansion of `rlBellmanRHS`. -/
theorem rlBellmanRHS_def (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) (k : L) :
    rlBellmanRHS net v μ V k = μ * (net.outgoing k).logSumExp (fun a ↦ (v k a + V a) / μ) := by rfl

/-- Explicit logarithmic sum-of-exponentials expansion of `rlBellmanRHS`. -/
theorem rlBellmanRHS_eq_mul_log_sum_exp (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) (k : L) :
    rlBellmanRHS net v μ V k =
      μ * Real.log (∑ a ∈ net.outgoing k, Real.exp ((v k a + V a) / μ)) := by
  rw [rlBellmanRHS_def, Finset.logSumExp_def]

/-- General-boundary Recursive Logit (RL) Bellman equation with terminal value
$V(d) = V_{\mathrm{dest}}$. -/
def SatisfiesRLBellmanWithBoundary (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) (V_dest : ℝ)
    (V : L → ℝ) : Prop :=
  (∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k) ∧ V net.dest = V_dest

/-- Definitional expansion of `SatisfiesRLBellmanWithBoundary`. -/
theorem satisfiesRLBellmanWithBoundary_def (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V_dest : ℝ) (V : L → ℝ) :
    SatisfiesRLBellmanWithBoundary net v μ V_dest V =
      ((∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k) ∧ V net.dest = V_dest) := by rfl

/-- Unfolding equivalence for `SatisfiesRLBellmanWithBoundary`. -/
@[simp, grind =]
theorem satisfiesRLBellmanWithBoundary_iff {net : RouteNetwork L} {v : L → L → ℝ} {μ : ℝ}
    {V_dest : ℝ} {V : L → ℝ} :
    SatisfiesRLBellmanWithBoundary net v μ V_dest V ↔
      (∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k) ∧ V net.dest = V_dest := by exact Iff.rfl

/-- Canonical zero-terminal Recursive Logit (RL) Bellman equation ($V(d) = 0$, corresponding to
$Z_d = \exp(V(d)/\mu) = 1 = b_d$ in $\mathbf{Z} = \mathbf{M}\mathbf{Z} + \mathbf{b}$). -/
def SatisfiesRLBellman (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) : Prop :=
  SatisfiesRLBellmanWithBoundary net v μ 0 V

/-- Definitional expansion of `SatisfiesRLBellman`. -/
theorem satisfiesRLBellman_def (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) :
    SatisfiesRLBellman net v μ V = SatisfiesRLBellmanWithBoundary net v μ 0 V := by rfl

/-- Unfolding equivalence for `SatisfiesRLBellman`. -/
@[simp, grind =]
theorem satisfiesRLBellman_iff {net : RouteNetwork L} {v : L → L → ℝ} {μ : ℝ} {V : L → ℝ} :
    SatisfiesRLBellman net v μ V ↔
      (∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k) ∧ V net.dest = 0 := by exact Iff.rfl

/-- Literal unit-terminal Recursive Logit (RL) Bellman equation with boundary condition
$V(d) = 1$. -/
def SatisfiesRLBellmanEq2 (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) : Prop :=
  SatisfiesRLBellmanWithBoundary net v μ 1 V

/-- Definitional expansion of `SatisfiesRLBellmanEq2`. -/
theorem satisfiesRLBellmanEq2_def (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ) :
    SatisfiesRLBellmanEq2 net v μ V = SatisfiesRLBellmanWithBoundary net v μ 1 V := by rfl

/-- Unfolding equivalence for `SatisfiesRLBellmanEq2`. -/
@[simp, grind =]
theorem satisfiesRLBellmanEq2_iff {net : RouteNetwork L} {v : L → L → ℝ} {μ : ℝ} {V : L → ℝ} :
    SatisfiesRLBellmanEq2 net v μ V ↔
      (∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k) ∧ V net.dest = 1 := by exact Iff.rfl

/-- The exponentiated RL value vector $\mathbf{Z}$ with entries $Z_k = \exp(V(k) / \mu)$. -/
noncomputable def rlExpValue (μ : ℝ) (V : L → ℝ) : L → ℝ := fun k ↦ Real.exp (V k / μ)

/-- Definitional expansion of `rlExpValue`. -/
theorem rlExpValue_def (μ : ℝ) (V : L → ℝ) : rlExpValue μ V = fun k ↦ Real.exp (V k / μ) := by rfl

/-- Pointwise evaluation of `rlExpValue`. -/
@[simp, grind =]
theorem rlExpValue_apply (μ : ℝ) (V : L → ℝ) (k : L) :
    rlExpValue μ V k = Real.exp (V k / μ) := by rfl

/-- The Recursive Logit (RL) utility weight matrix $\mathbf{M}$ with entries
$M_{ka} = \mathbb{I}(a \in A(k)) \exp(v(a \mid k) / \mu)$. -/
noncomputable def rlUtilityMatrix [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) : Matrix L L ℝ :=
  Matrix.of fun k a ↦ if a ∈ net.outgoing k then Real.exp (v k a / μ) else 0

/-- Definitional expansion of `rlUtilityMatrix`. -/
theorem rlUtilityMatrix_def [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) :
    rlUtilityMatrix net v μ =
      Matrix.of fun k a ↦ if a ∈ net.outgoing k then Real.exp (v k a / μ) else 0 := by rfl

/-- Entrywise evaluation of `rlUtilityMatrix`. -/
@[simp, grind =]
theorem rlUtilityMatrix_apply [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (k a : L) :
    rlUtilityMatrix net v μ k a = if a ∈ net.outgoing k then Real.exp (v k a / μ) else 0 := by rfl

/-- The terminal indicator vector $\mathbf{b}$ with $b_d = 1$ at `net.dest` and $b_k = 0$ for
$k \neq d$. -/
def rlTerminalVec [DecidableEq L] (net : RouteNetwork L) : L → ℝ :=
  fun k ↦ if k = net.dest then 1 else 0

/-- Definitional expansion of `rlTerminalVec`. -/
theorem rlTerminalVec_def [DecidableEq L] (net : RouteNetwork L) :
    rlTerminalVec net = fun k ↦ if k = net.dest then 1 else 0 := by rfl

/-- Pointwise evaluation of `rlTerminalVec`. -/
@[simp, grind =]
theorem rlTerminalVec_apply [DecidableEq L] (net : RouteNetwork L) (k : L) :
    rlTerminalVec net k = if k = net.dest then 1 else 0 := by rfl

/-- General-boundary terminal vector with entry $\exp(V_{\mathrm{dest}} / \mu)$ at `net.dest` and
$0$ elsewhere. -/
noncomputable def rlTerminalVecWithBoundary [DecidableEq L] (net : RouteNetwork L)
    (μ V_dest : ℝ) : L → ℝ :=
  fun k ↦ if k = net.dest then Real.exp (V_dest / μ) else 0

/-- Definitional expansion of `rlTerminalVecWithBoundary`. -/
theorem rlTerminalVecWithBoundary_def [DecidableEq L] (net : RouteNetwork L) (μ V_dest : ℝ) :
    rlTerminalVecWithBoundary net μ V_dest =
      fun k ↦ if k = net.dest then Real.exp (V_dest / μ) else 0 := by rfl

/-- Pointwise evaluation of `rlTerminalVecWithBoundary`. -/
@[simp, grind =]
theorem rlTerminalVecWithBoundary_apply [DecidableEq L] (net : RouteNetwork L) (μ V_dest : ℝ)
    (k : L) :
    rlTerminalVecWithBoundary net μ V_dest k =
      if k = net.dest then Real.exp (V_dest / μ) else 0 := by rfl

/-- The Nested Recursive Logit (NRL) Bellman right-hand side
$\mu_k \ln \sum_{a \in A(k)} \exp((v(a \mid k) + V(a)) / \mu_k)$ at link $k$. -/
noncomputable def nrlBellmanRHS (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ)
    (k : L) : ℝ :=
  μ k * (net.outgoing k).logSumExp (fun a ↦ (v k a + V a) / μ k)

/-- Definitional expansion of `nrlBellmanRHS`. -/
theorem nrlBellmanRHS_def (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ)
    (k : L) :
    nrlBellmanRHS net v μ V k =
      μ k * (net.outgoing k).logSumExp (fun a ↦ (v k a + V a) / μ k) := by rfl

/-- General-boundary Nested Recursive Logit (NRL) Bellman equation with terminal value
$V(d) = V_{\mathrm{dest}}$. -/
def SatisfiesNRLBellmanWithBoundary (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ)
    (V_dest : ℝ) (V : L → ℝ) : Prop :=
  (∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) ∧ V net.dest = V_dest

/-- Definitional expansion of `SatisfiesNRLBellmanWithBoundary`. -/
theorem satisfiesNRLBellmanWithBoundary_def (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ)
    (V_dest : ℝ) (V : L → ℝ) :
    SatisfiesNRLBellmanWithBoundary net v μ V_dest V =
      ((∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) ∧ V net.dest = V_dest) := by rfl

/-- Unfolding equivalence for `SatisfiesNRLBellmanWithBoundary`. -/
@[simp, grind =]
theorem satisfiesNRLBellmanWithBoundary_iff {net : RouteNetwork L} {v : L → L → ℝ} {μ : L → ℝ}
    {V_dest : ℝ} {V : L → ℝ} :
    SatisfiesNRLBellmanWithBoundary net v μ V_dest V ↔
      (∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) ∧ V net.dest = V_dest := by exact Iff.rfl

/-- Canonical zero-terminal Nested Recursive Logit (NRL) Bellman equation ($V(d) = 0$). -/
def SatisfiesNRLBellman (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ) : Prop :=
  SatisfiesNRLBellmanWithBoundary net v μ 0 V

/-- Definitional expansion of `SatisfiesNRLBellman`. -/
theorem satisfiesNRLBellman_def (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ) :
    SatisfiesNRLBellman net v μ V = SatisfiesNRLBellmanWithBoundary net v μ 0 V := by rfl

/-- Unfolding equivalence for `SatisfiesNRLBellman`. -/
@[simp, grind =]
theorem satisfiesNRLBellman_iff {net : RouteNetwork L} {v : L → L → ℝ} {μ : L → ℝ} {V : L → ℝ} :
    SatisfiesNRLBellman net v μ V ↔
      (∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) ∧ V net.dest = 0 := by exact Iff.rfl

/-- Literal unit-terminal Nested Recursive Logit (NRL) Bellman equation ($V(d) = 1$). -/
def SatisfiesNRLBellmanEq3 (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ) :
    Prop :=
  SatisfiesNRLBellmanWithBoundary net v μ 1 V

/-- Definitional expansion of `SatisfiesNRLBellmanEq3`. -/
theorem satisfiesNRLBellmanEq3_def (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ)
    (V : L → ℝ) :
    SatisfiesNRLBellmanEq3 net v μ V = SatisfiesNRLBellmanWithBoundary net v μ 1 V := by rfl

/-- Unfolding equivalence for `SatisfiesNRLBellmanEq3`. -/
@[simp, grind =]
theorem satisfiesNRLBellmanEq3_iff {net : RouteNetwork L} {v : L → L → ℝ} {μ : L → ℝ}
    {V : L → ℝ} :
    SatisfiesNRLBellmanEq3 net v μ V ↔
      (∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) ∧ V net.dest = 1 := by exact Iff.rfl

/-- The exponentiated NRL value vector $\mathbf{Z}$ with entries $Z_k = \exp(V(k) / \mu_k)$. -/
noncomputable def nrlExpValue (μ : L → ℝ) (V : L → ℝ) : L → ℝ := fun k ↦ Real.exp (V k / μ k)

/-- Definitional expansion of `nrlExpValue`. -/
theorem nrlExpValue_def (μ : L → ℝ) (V : L → ℝ) :
    nrlExpValue μ V = fun k ↦ Real.exp (V k / μ k) := by rfl

/-- Pointwise evaluation of `nrlExpValue`. -/
@[simp, grind =]
theorem nrlExpValue_apply (μ : L → ℝ) (V : L → ℝ) (k : L) :
    nrlExpValue μ V k = Real.exp (V k / μ k) := by rfl

/-- The Nested Recursive Logit (NRL) utility weight matrix $\mathbf{M}$ with entries
$M_{ka} = \mathbb{I}(a \in A(k)) \exp(v(a \mid k) / \mu_k)$. -/
noncomputable def nrlUtilityMatrix [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) : Matrix L L ℝ :=
  Matrix.of fun k a ↦ if a ∈ net.outgoing k then Real.exp (v k a / μ k) else 0

/-- Definitional expansion of `nrlUtilityMatrix`. -/
theorem nrlUtilityMatrix_def [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) :
    nrlUtilityMatrix net v μ =
      Matrix.of fun k a ↦ if a ∈ net.outgoing k then Real.exp (v k a / μ k) else 0 := by rfl

/-- Entrywise evaluation of `nrlUtilityMatrix`. -/
@[simp, grind =]
theorem nrlUtilityMatrix_apply [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (k a : L) :
    nrlUtilityMatrix net v μ k a =
      if a ∈ net.outgoing k then Real.exp (v k a / μ k) else 0 := by rfl

/-- The NRL scale ratio $\phi_{ka} = \mu_a / \mu_k$ between link $a$ and link $k$. -/
noncomputable def nrlScaleRatio (μ : L → ℝ) (k a : L) : ℝ := μ a / μ k

/-- Definitional expansion of `nrlScaleRatio`. -/
theorem nrlScaleRatio_def (μ : L → ℝ) (k a : L) : nrlScaleRatio μ k a = μ a / μ k := by rfl

/-- Pointwise evaluation of `nrlScaleRatio`. -/
@[simp, grind =]
theorem nrlScaleRatio_apply (μ : L → ℝ) (k a : L) : nrlScaleRatio μ k a = μ a / μ k := by rfl

/-- The Recursive Logit (RL) link choice probability
$P(a \mid k) = \mathbb{I}(a \in A(k)) \exp((v(a \mid k) + V(a) - V(k)) / \mu)$. -/
noncomputable def rlLinkProb [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) (k a : L) : ℝ :=
  if a ∈ net.outgoing k then Real.exp ((v k a + V a - V k) / μ) else 0

/-- Definitional expansion of `rlLinkProb`. -/
theorem rlLinkProb_def [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) (k a : L) :
    rlLinkProb net v μ V k a =
      if a ∈ net.outgoing k then Real.exp ((v k a + V a - V k) / μ) else 0 := by rfl

/-- The Recursive Logit (RL) transition probability matrix $\mathbf{P}$ with entries
$P_{ka} = P(a \mid k)$. -/
noncomputable def rlTransitionMatrix [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : ℝ) (V : L → ℝ) : Matrix L L ℝ := Matrix.of (rlLinkProb net v μ V)

/-- Definitional expansion of `rlTransitionMatrix`. -/
theorem rlTransitionMatrix_def [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) : rlTransitionMatrix net v μ V = Matrix.of (rlLinkProb net v μ V) := by rfl

/-- Entrywise evaluation of `rlTransitionMatrix`. -/
@[simp, grind =]
theorem rlTransitionMatrix_apply [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ)
    (V : L → ℝ) (k a : L) :
    rlTransitionMatrix net v μ V k a = rlLinkProb net v μ V k a := by rfl

/-- The Nested Recursive Logit (NRL) link choice probability
$P(a \mid k) = \mathbb{I}(a \in A(k)) \exp((v(a \mid k) + V(a) - V(k)) / \mu_k)$. -/
noncomputable def nrlLinkProb [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) (k a : L) : ℝ :=
  if a ∈ net.outgoing k then Real.exp ((v k a + V a - V k) / μ k) else 0

/-- Definitional expansion of `nrlLinkProb`. -/
theorem nrlLinkProb_def [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ)
    (V : L → ℝ) (k a : L) :
    nrlLinkProb net v μ V k a =
      if a ∈ net.outgoing k then Real.exp ((v k a + V a - V k) / μ k) else 0 := by rfl

/-- The Nested Recursive Logit (NRL) transition probability matrix $\mathbf{P}$ with entries
$P_{ka} = P(a \mid k)$. -/
noncomputable def nrlTransitionMatrix [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) : Matrix L L ℝ := Matrix.of (nrlLinkProb net v μ V)

/-- Definitional expansion of `nrlTransitionMatrix`. -/
theorem nrlTransitionMatrix_def [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) :
    nrlTransitionMatrix net v μ V = Matrix.of (nrlLinkProb net v μ V) := by rfl

/-- Entrywise evaluation of `nrlTransitionMatrix`. -/
@[simp, grind =]
theorem nrlTransitionMatrix_apply [DecidableEq L] (net : RouteNetwork L) (v : L → L → ℝ)
    (μ : L → ℝ) (V : L → ℝ) (k a : L) :
    nrlTransitionMatrix net v μ V k a = nrlLinkProb net v μ V k a := by rfl

/-- The cumulative deterministic utility $\sum_{t=0}^{\mathcal{T}-1} v(k_{t+1} \mid k_t)$ along a
path $\sigma = [k_0, k_1, \dots, k_{\mathcal{T}}]$. -/
def pathUtility (v : L → L → ℝ) (σ : List L) : ℝ :=
  ((pathTransitionPairs σ).map (fun p ↦ v p.1 p.2)).sum

/-- Definitional expansion of `pathUtility`. -/
theorem pathUtility_def (v : L → L → ℝ) (σ : List L) :
    pathUtility v σ = ((pathTransitionPairs σ).map (fun p ↦ v p.1 p.2)).sum := by rfl

/-- The empty path has zero cumulative utility. -/
@[simp, grind =]
theorem pathUtility_nil (v : L → L → ℝ) : pathUtility v [] = 0 := by
  rw [pathUtility_def, pathTransitionPairs_nil, List.map_nil, List.sum_nil]

/-- A single-link path `[k]` has zero cumulative transition utility. -/
@[simp, grind =]
theorem pathUtility_singleton (v : L → L → ℝ) (k : L) : pathUtility v [k] = 0 := by
  rw [pathUtility_def, pathTransitionPairs_singleton, List.map_nil, List.sum_nil]

/-- Cons-cons recurrence for `pathUtility`. -/
@[simp, grind =]
theorem pathUtility_cons_cons (v : L → L → ℝ) (k₀ k₁ : L) (rest : List L) :
    pathUtility v (k₀ :: k₁ :: rest) = v k₀ k₁ + pathUtility v (k₁ :: rest) := by
  simp [pathUtility_def]

/-- Splice additivity for `pathUtility` across `pref ++ k₁ :: rest`. -/
theorem pathUtility_append_cons (v : L → L → ℝ) (pref : List L) (k₁ : L) (rest : List L) :
    pathUtility v (pref ++ k₁ :: rest) =
      pathUtility v (pref ++ [k₁]) + pathUtility v (k₁ :: rest) := by
  rw [pathUtility_def, pathUtility_def, pathUtility_def, pathTransitionPairs_append_cons,
    List.map_append, List.sum_append]

/-- The choice probability $P(\sigma \mid \boldsymbol{\theta}) = \prod_{t=0}^{\mathcal{T}-1}
P(k_{t+1} \mid k_t; \boldsymbol{\theta})$ of a path $\sigma = [k_0, k_1, \dots, k_{\mathcal{T}}]$
under link transition probabilities `P : L → L → ℝ`. -/
def pathChoiceProb (P : L → L → ℝ) (σ : List L) : ℝ :=
  ((pathTransitionPairs σ).map (fun p ↦ P p.1 p.2)).prod

/-- Definitional expansion of `pathChoiceProb`. -/
theorem pathChoiceProb_def (P : L → L → ℝ) (σ : List L) :
    pathChoiceProb P σ = ((pathTransitionPairs σ).map (fun p ↦ P p.1 p.2)).prod := by rfl

/-- On the empty path, `pathChoiceProb P []` evaluates to `1`. -/
@[simp, grind =]
theorem pathChoiceProb_nil (P : L → L → ℝ) : pathChoiceProb P [] = 1 := by
  rw [pathChoiceProb_def, pathTransitionPairs_nil, List.map_nil, List.prod_nil]

/-- On a single-link path `[k]`, `pathChoiceProb P [k]` evaluates to `1`. -/
@[simp, grind =]
theorem pathChoiceProb_singleton (P : L → L → ℝ) (k : L) : pathChoiceProb P [k] = 1 := by
  rw [pathChoiceProb_def, pathTransitionPairs_singleton, List.map_nil, List.prod_nil]

/-- Cons-cons recurrence for `pathChoiceProb`. -/
@[simp, grind =]
theorem pathChoiceProb_cons_cons (P : L → L → ℝ) (k₀ k₁ : L) (rest : List L) :
    pathChoiceProb P (k₀ :: k₁ :: rest) = P k₀ k₁ * pathChoiceProb P (k₁ :: rest) := by
  simp [pathChoiceProb_def]

/-- Splice multiplicativity for `pathChoiceProb` across `pref ++ k₁ :: rest`. -/
theorem pathChoiceProb_append_cons (P : L → L → ℝ) (pref : List L) (k₁ : L) (rest : List L) :
    pathChoiceProb P (pref ++ k₁ :: rest) =
      pathChoiceProb P (pref ++ [k₁]) * pathChoiceProb P (k₁ :: rest) := by
  rw [pathChoiceProb_def, pathChoiceProb_def, pathChoiceProb_def, pathTransitionPairs_append_cons,
    List.map_append, List.prod_append]

/-- The missing-link reaching probability $P(a \mid k) = \sum_{\sigma \in \Omega^{ka}} P(\sigma)$
from link $k$ to link $a$ over a finite path set $\Omega^{ka}$. -/
def enumeratedReachingProb (P : L → L → ℝ) (Ω_ka : Finset (List L)) : ℝ :=
  ∑ σ ∈ Ω_ka, pathChoiceProb P σ

/-- Definitional expansion of `enumeratedReachingProb`. -/
theorem enumeratedReachingProb_def (P : L → L → ℝ) (Ω_ka : Finset (List L)) :
    enumeratedReachingProb P Ω_ka = ∑ σ ∈ Ω_ka, pathChoiceProb P σ := by rfl

/-! ### 5. Section 5.1 Borlänge Specifications and NFXP Baselines -/

/-- The Borlänge left-turn dummy attribute $LT(a \mid k)$, equal to $1$ if $40 < \text{angle} <
177$ and $0$ otherwise. -/
noncomputable def leftTurnDummy (angle : ℝ) : ℝ :=
  if 40 < angle ∧ angle < 177 then 1 else 0

/-- Definitional expansion of `leftTurnDummy`. -/
theorem leftTurnDummy_def (angle : ℝ) :
    leftTurnDummy angle = if 40 < angle ∧ angle < 177 then 1 else 0 := by rfl

/-- The Borlänge U-turn dummy attribute $UT(a \mid k)$, equal to $1$ if $\text{angle} > 177$ and
$0$ otherwise. -/
noncomputable def uTurnDummy (angle : ℝ) : ℝ :=
  if 177 < angle then 1 else 0

/-- Definitional expansion of `uTurnDummy`. -/
theorem uTurnDummy_def (angle : ℝ) : uTurnDummy angle = if 177 < angle then 1 else 0 := by rfl

/-- The Borlänge link constant attribute $LC(a) = 1$. -/
def linkConstant : ℝ := 1

/-- Definitional expansion of `linkConstant`. -/
@[simp, grind =]
theorem linkConstant_def : linkConstant = 1 := by rfl

/-- The 4-attribute Borlänge deterministic link utility specification
$v(a \mid k; \boldsymbol{\theta}) = \theta_0 TT(a) + \theta_1 LT(a \mid k) +
\theta_2 UT(a \mid k) + \theta_3 LC(a)$. -/
noncomputable def borlangeLinkUtility (TT : L → ℝ) (angle : L → L → ℝ) (θ : Fin 4 → ℝ)
    (k a : L) : ℝ :=
  θ 0 * TT a + θ 1 * leftTurnDummy (angle k a) + θ 2 * uTurnDummy (angle k a) +
    θ 3 * linkConstant

/-- Definitional expansion of `borlangeLinkUtility`. -/
theorem borlangeLinkUtility_def (TT : L → ℝ) (angle : L → L → ℝ) (θ : Fin 4 → ℝ) (k a : L) :
    borlangeLinkUtility TT angle θ k a =
      θ 0 * TT a + θ 1 * leftTurnDummy (angle k a) + θ 2 * uTurnDummy (angle k a) +
        θ 3 * linkConstant := by rfl

/-- The 3-attribute Borlänge NRL link scale specification
$\mu_k(\boldsymbol{\alpha}) = \exp(\alpha_0 TT(k) + \alpha_1 LS(k) + \alpha_2 OL(k))$. -/
noncomputable def borlangeNRLScale (TT LS OL : L → ℝ) (α : Fin 3 → ℝ) (k : L) : ℝ :=
  Real.exp (α 0 * TT k + α 1 * LS k + α 2 * OL k)

/-- Definitional expansion of `borlangeNRLScale`. -/
theorem borlangeNRLScale_def (TT LS OL : L → ℝ) (α : Fin 3 → ℝ) (k : L) :
    borlangeNRLScale TT LS OL α k = Real.exp (α 0 * TT k + α 1 * LS k + α 2 * OL k) := by rfl

/-- The NFXP-I baseline log-likelihood over a sample $\Phi$ of path observations, retaining only
connected consecutive link pairs $(k_t, k_{t+1})$ with $k_{t+1} \in A(k_t)$. -/
noncomputable def nfxpConnectedLogLikelihood [DecidableEq L] (net : RouteNetwork L)
    (P : L → L → ℝ) (Φ : List (List L)) : ℝ :=
  (Φ.map (fun σ ↦ ((connectedLinkPairs net σ).map (fun p ↦ Real.log (P p.1 p.2))).sum)).sum

/-- Definitional expansion of `nfxpConnectedLogLikelihood`. -/
theorem nfxpConnectedLogLikelihood_def [DecidableEq L] (net : RouteNetwork L) (P : L → L → ℝ)
    (Φ : List (List L)) :
    nfxpConnectedLogLikelihood net P Φ =
      (Φ.map (fun σ ↦
        ((connectedLinkPairs net σ).map (fun p ↦ Real.log (P p.1 p.2))).sum)).sum := by rfl

/-- The NFXP-C complete-observation log-likelihood over a sample $\Phi$ of paths, summing
$\ln P(k_{t+1} \mid k_t)$ across all consecutive transition pairs along every $\sigma \in \Phi$. -/
noncomputable def nfxpCompleteLogLikelihood (P : L → L → ℝ) (Φ : List (List L)) : ℝ :=
  (Φ.map (fun σ ↦ ((pathTransitionPairs σ).map (fun p ↦ Real.log (P p.1 p.2))).sum)).sum

/-- Definitional expansion of `nfxpCompleteLogLikelihood`. -/
theorem nfxpCompleteLogLikelihood_def (P : L → L → ℝ) (Φ : List (List L)) :
    nfxpCompleteLogLikelihood P Φ =
      (Φ.map (fun σ ↦ ((pathTransitionPairs σ).map (fun p ↦ Real.log (P p.1 p.2))).sum)).sum :=
  by rfl

/-! ### 6. Section 4 Substochastic Reaching-Probability Definitions -/

/-- A square matrix `A : Matrix L L ℝ` has no recurrent class if every state `i : L` can reach in
zero or more steps of `A.supportDigraph` some state `j : L` whose row sum is strictly less than
`1`. -/
def HasNoRecurrentClass [Fintype L] (A : Matrix L L ℝ) : Prop :=
  ∀ i : L, ∃ j : L, Relation.ReflTransGen A.supportDigraph.Adj i j ∧ ∑ l : L, A j l < 1

/-- Definitional expansion of `HasNoRecurrentClass`. -/
theorem hasNoRecurrentClass_def [Fintype L] (A : Matrix L L ℝ) :
    HasNoRecurrentClass A =
      (∀ i : L, ∃ j : L, Relation.ReflTransGen A.supportDigraph.Adj i j ∧ ∑ l : L, A j l < 1) :=
  by rfl

/-- Unfolding equivalence for `HasNoRecurrentClass`. -/
@[simp, grind =]
theorem hasNoRecurrentClass_iff [Fintype L] {A : Matrix L L ℝ} :
    HasNoRecurrentClass A ↔
      ∀ i : L, ∃ j : L, Relation.ReflTransGen A.supportDigraph.Adj i j ∧ ∑ l : L, A j l < 1 :=
  by exact Iff.rfl

/-- The target link indicator vector $\mathbf{h}^a$ ($h^a_a = 1$, $h^a_s = 0$ for $s \neq a$). -/
def targetIndicator [DecidableEq L] (a : L) : L → ℝ := fun s ↦ if s = a then 1 else 0

/-- Definitional expansion of `targetIndicator`. -/
theorem targetIndicator_def [DecidableEq L] (a : L) :
    targetIndicator a = fun s ↦ if s = a then 1 else 0 := by rfl

/-- Pointwise evaluation of `targetIndicator`. -/
@[simp, grind =]
theorem targetIndicator_apply [DecidableEq L] (a s : L) :
    targetIndicator a s = if s = a then 1 else 0 := by rfl

/-- The target-absorbed transition matrix $\mathbf{Q}^a$ obtained from $\mathbf{P}$ by replacing
row $a$ with zeros: $Q^a_{s, s'} = P_{s, s'}$ for $s \neq a$ and $Q^a_{a, s'} = 0$. -/
def absorbedTransitionMatrix [DecidableEq L] (P : Matrix L L ℝ) (a : L) : Matrix L L ℝ :=
  Matrix.of fun s s' ↦ if s = a then 0 else P s s'

/-- Definitional expansion of `absorbedTransitionMatrix`. -/
theorem absorbedTransitionMatrix_def [DecidableEq L] (P : Matrix L L ℝ) (a : L) :
    absorbedTransitionMatrix P a = Matrix.of fun s s' ↦ if s = a then 0 else P s s' := by rfl

/-- Entrywise evaluation of `absorbedTransitionMatrix`. -/
@[simp, grind =]
theorem absorbedTransitionMatrix_apply [DecidableEq L] (P : Matrix L L ℝ) (a s s' : L) :
    absorbedTransitionMatrix P a s s' = if s = a then 0 else P s s' := by rfl

/-- The recursive reaching-probability equations for target link $a \in \widetilde{\mathcal{A}}$:
$\pi^a(s) = \sum_{s'} P(s' \mid s) \pi^a(s')$ for all $s \neq a$, and $\pi^a(a) = 1$. -/
def SatisfiesReachingRecursion [Fintype L] (P : Matrix L L ℝ) (a : L) (π : L → ℝ) : Prop :=
  (∀ s ≠ a, π s = ∑ s' : L, P s s' * π s') ∧ π a = 1

/-- Definitional expansion of `SatisfiesReachingRecursion`. -/
theorem satisfiesReachingRecursion_def [Fintype L] (P : Matrix L L ℝ) (a : L) (π : L → ℝ) :
    SatisfiesReachingRecursion P a π =
      ((∀ s ≠ a, π s = ∑ s' : L, P s s' * π s') ∧ π a = 1) := by rfl

/-- Unfolding equivalence for `SatisfiesReachingRecursion`. -/
@[simp, grind =]
theorem satisfiesReachingRecursion_iff [Fintype L] {P : Matrix L L ℝ} {a : L} {π : L → ℝ} :
    SatisfiesReachingRecursion P a π ↔
      (∀ s ≠ a, π s = ∑ s' : L, P s s' * π s') ∧ π a = 1 := by exact Iff.rfl

/-- The reaching-probability vector
$\boldsymbol{\pi}^a = (\mathbf{I} - \mathbf{Q}^a)^{-1}\mathbf{h}^a$. -/
noncomputable def reachingProbVec [Fintype L] [DecidableEq L] (P : Matrix L L ℝ) (a : L) : L → ℝ :=
  (1 - absorbedTransitionMatrix P a)⁻¹ *ᵥ targetIndicator a

/-- Definitional expansion of `reachingProbVec`. -/
theorem reachingProbVec_def [Fintype L] [DecidableEq L] (P : Matrix L L ℝ) (a : L) :
    reachingProbVec P a = (1 - absorbedTransitionMatrix P a)⁻¹ *ᵥ targetIndicator a := by rfl

/-- The probability $P(a \mid k) = \pi^a_k$ of reaching link $a$ from link $k$, defined via the
linear system solution $\boldsymbol{\pi}^a = (\mathbf{I} - \mathbf{Q}^a)^{-1}\mathbf{h}^a$. -/
noncomputable def reachingProb [Fintype L] [DecidableEq L] (P : Matrix L L ℝ) (k a : L) : ℝ :=
  reachingProbVec P a k

/-- Definitional expansion of `reachingProb`. -/
theorem reachingProb_def [Fintype L] [DecidableEq L] (P : Matrix L L ℝ) (k a : L) :
    reachingProb P k a = reachingProbVec P a k := by rfl

end

end Papers.arxiv_2204_12992
