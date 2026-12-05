module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Klimm, "Topological data analysis
   of truncated contagion maps", arXiv:2203.01720 (v1), https://arxiv.org/abs/2203.01720, DOI:
   https://doi.org/10.1063/5.0090114. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ENat.Lattice

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Watts Threshold Model Dynamics, Activation-Time Bounds, and Activating Edges

This module formalizes under standard Lean axioms the synchronous homogeneous Watts threshold
model (WTM) on finite simple graphs, its steady-state convergence and sharp activation-time upper
bounds, line-graph sharpness witnesses, temporal contagion size and global cascades, and the
decomposition of activating edges across disjoint subgraphs.

## Main declarations

* `Papers.arxiv_2203_01720.activeNeighborCount` and `Papers.arxiv_2203_01720.activatesAt`:
  count of active neighbors of a vertex and single-step homogeneous threshold activation predicate.
* `Papers.arxiv_2203_01720.wtmStep` and `Papers.arxiv_2203_01720.wtmActiveSet`: synchronous
  one-step update operator and `t`-step active vertex set from seed set `S`.
* `Papers.arxiv_2203_01720.wtmStep_wtmActiveSet_card_sub_one` and
  `Papers.arxiv_2203_01720.wtmActiveSet_eq_card_sub_one_of_le`: stabilization of the synchronous
  WTM dynamics in at most `N - 1` steps for `0 ≤ T` (and in `N - c` steps when `c ≤ S.card`).
* `Papers.arxiv_2203_01720.wtmActivationTime`: exact extended-natural activation time in `ℕ∞`,
  bounded by `N - 1` and strictly below `2N` whenever finite
  (`wtmActivationTime_le_card_sub_one`, `wtmActivationTime_lt_two_mul_card`).
* `Papers.arxiv_2203_01720.wtmActiveSet_pathGraph_singleton_zero`,
  `Papers.arxiv_2203_01720.wtmActivationTime_pathGraph_singleton_zero`, and
  `Papers.arxiv_2203_01720.wtmActivationTime_pathGraph_last`: exact wavefront propagation along
  `SimpleGraph.pathGraph (N + 1)` for `0 ≤ T < 1 / 2`, attaining the `N - 1` bound at `Fin.last N`,
  contrasted with stagnation for `1 / 2 ≤ T` when `2 ≤ N`.
* `Papers.arxiv_2203_01720.contagionCount`, `Papers.arxiv_2203_01720.contagionFraction`, and
  `Papers.arxiv_2203_01720.globalCascadeTime`: active node count, normalized contagion fraction
  `q(t) ∈ [0, 1]`, and first time of global cascade, with threshold monotonicity.
* `Papers.arxiv_2203_01720.newlyActivatedNodes` and
  `Papers.arxiv_2203_01720.activatingEdges`: nodes newly activated at step `t + 1` and edges of
  `H` connecting nodes active at `t` to nodes newly activated at `t + 1`, with additive cardinality
  decomposition (`card_activatingEdges_sup_eq_add`) and steady-state characterization
  (`activatingEdges_self_eq_empty_iff`).

## Source correspondence

* Section II.B (`Watts threshold model`): `activeNeighborCount`, `activatesAt`, `wtmStep`,
  `wtmActiveSet`, and monotonicity in time, seed set, and threshold.
* Section II.C (`Contagion maps`): `wtmStep_wtmActiveSet_card_sub_one`, `wtmActivationTime`,
  `wtmActivationTime_le_card_sub_one`, `wtmActivationTime_lt_two_mul_card`, and path-graph
  sharpness (`wtmActivationTime_pathGraph_last`).
* Section III (`Temporal development of contagions`): `contagionCount`, `contagionFraction`,
  `globalCascadeTime`, `globalCascadeTime_mono_threshold`, `newlyActivatedNodes`,
  `activatingEdges`, `card_activatingEdges_sup_eq_add`, and `activatingEdges_self_eq_empty_iff`.
-/

public section

namespace Papers.arxiv_2203_01720

/-! ### Section 1: Synchronous Watts Threshold Model -/

/-- Number of neighbors of vertex `i` in `G` belonging to the active vertex set `A`. -/
noncomputable def activeNeighborCount {V : Type*} (G : SimpleGraph V) (A : Finset V) (i : V) : ℕ :=
  (G.neighborSet i ∩ (A : Set V)).ncard

/-- Unfolding lemma for `activeNeighborCount`. -/
theorem activeNeighborCount_def {V : Type*} (G : SimpleGraph V) (A : Finset V) (i : V) :
    activeNeighborCount G A i = (G.neighborSet i ∩ (A : Set V)).ncard := by rfl

/-- An empty active set yields zero active neighbors at every vertex. -/
@[simp, grind =]
theorem activeNeighborCount_empty {V : Type*} (G : SimpleGraph V) (i : V) :
    activeNeighborCount G ∅ i = 0 := by simp [activeNeighborCount]

/-- When all vertices of a finite graph are active, every neighbor of `i` is active. -/
@[simp, grind =]
theorem activeNeighborCount_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    activeNeighborCount G Finset.univ i = (G.neighborSet i).ncard := by simp [activeNeighborCount]

/-- The number of active neighbors of `i` never exceeds the total degree of `i`. -/
theorem activeNeighborCount_le_ncard_neighborSet {V : Type*} [Finite V] (G : SimpleGraph V)
    (A : Finset V) (i : V) :
    activeNeighborCount G A i ≤ (G.neighborSet i).ncard :=
  Set.ncard_inter_le_ncard_left _ _

/-- The number of active neighbors of `i` never exceeds `A.card`. -/
theorem activeNeighborCount_le_card {V : Type*} (G : SimpleGraph V) (A : Finset V) (i : V) :
    activeNeighborCount G A i ≤ A.card := by
  simpa [activeNeighborCount] using
    Set.ncard_inter_le_ncard_right (G.neighborSet i) (A : Set V) A.finite_toSet

/-- `activeNeighborCount` is monotone with respect to inclusion of the active set. -/
theorem activeNeighborCount_mono {V : Type*} (G : SimpleGraph V) {A₁ A₂ : Finset V}
    (h : A₁ ⊆ A₂) (i : V) :
    activeNeighborCount G A₁ i ≤ activeNeighborCount G A₂ i :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Finset.coe_subset.mpr h))
    (A₂.finite_toSet.inter_of_right _)

/-- A vertex has at least one active neighbor if and only if it is adjacent to a member of `A`. -/
theorem activeNeighborCount_pos_iff {V : Type*} {G : SimpleGraph V} {A : Finset V} {i : V} :
    0 < activeNeighborCount G A i ↔ ∃ j ∈ A, G.Adj i j := by
  rw [activeNeighborCount, Set.ncard_pos (A.finite_toSet.inter_of_right _)]
  exact ⟨fun ⟨j, hj₁, hj₂⟩ ↦ ⟨j, Finset.mem_coe.mp hj₂, hj₁⟩,
    fun ⟨j, hjA, hadj⟩ ↦ ⟨j, hadj, Finset.mem_coe.mpr hjA⟩⟩

/-- Bridge equating `activeNeighborCount` with `(G.neighborFinset i ∩ A).card` under decidability
instances. -/
@[simp]
theorem activeNeighborCount_eq_card_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (i : V) :
    activeNeighborCount G A i = (G.neighborFinset i ∩ A).card := by
  have h : G.neighborSet i ∩ (A : Set V) = ((G.neighborFinset i ∩ A : Finset V) : Set V) := by simp
  rw [activeNeighborCount, h, Set.ncard_coe_finset]

/-- Single-step homogeneous threshold activation condition: vertex `i` has positive degree in `G`
and strictly more than fraction `T` of its neighbors belong to `A`. -/
def activatesAt {V : Type*} (G : SimpleGraph V) (T : ℝ) (A : Finset V) (i : V) : Prop :=
  0 < (G.neighborSet i).ncard ∧
    T < (activeNeighborCount G A i : ℝ) / ((G.neighborSet i).ncard : ℝ)

/-- Definitional unfolding of `activatesAt`. -/
theorem activatesAt_def {V : Type*} (G : SimpleGraph V) (T : ℝ) (A : Finset V) (i : V) :
    activatesAt G T A i ↔ 0 < (G.neighborSet i).ncard ∧
      T < (activeNeighborCount G A i : ℝ) / ((G.neighborSet i).ncard : ℝ) := by rfl

/-- Simp unfolding of `activatesAt` into positive neighbor count and strict fraction inequality. -/
@[simp, grind =]
theorem activatesAt_iff {V : Type*} {G : SimpleGraph V} {T : ℝ} {A : Finset V} {i : V} :
    activatesAt G T A i ↔ 0 < (G.neighborSet i).ncard ∧
      T < (activeNeighborCount G A i : ℝ) / ((G.neighborSet i).ncard : ℝ) := by rfl

/-- Bridge expressing `activatesAt` via `G.degree` and `G.neighborFinset` under decidability. -/
theorem activatesAt_iff_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {T : ℝ} {A : Finset V} {i : V} :
    activatesAt G T A i ↔
      0 < G.degree i ∧ T < ((G.neighborFinset i ∩ A).card : ℝ) / (G.degree i : ℝ) := by simp

/-- Enlarging the active set preserves single-step threshold activation. -/
theorem activatesAt_mono_set {V : Type*} {G : SimpleGraph V} {T : ℝ} {A₁ A₂ : Finset V}
    (h : A₁ ⊆ A₂) {i : V} (ha : activatesAt G T A₁ i) : activatesAt G T A₂ i :=
  ⟨ha.1, lt_of_lt_of_le ha.2 (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (activeNeighborCount_mono G h i)) (Nat.cast_nonneg _))⟩

/-- Lowering the threshold `T` makes single-step activation easier. -/
theorem activatesAt_anti_threshold {V : Type*} {G : SimpleGraph V} {T₁ T₂ : ℝ} (h : T₁ ≤ T₂)
    {A : Finset V} {i : V} (ha : activatesAt G T₂ A i) : activatesAt G T₁ A i :=
  ⟨ha.1, lt_of_le_of_lt h ha.2⟩

/-- For `0 ≤ T` on a finite vertex type, `activatesAt` is equivalent to the cleared-denominator
strict inequality `T * d_i < activeNeighborCount G A i`. -/
theorem activatesAt_iff_mul_lt {V : Type*} [Finite V] {G : SimpleGraph V} {T : ℝ} (hT : 0 ≤ T)
    {A : Finset V} {i : V} :
    activatesAt G T A i ↔
      T * ((G.neighborSet i).ncard : ℝ) < (activeNeighborCount G A i : ℝ) := by
  rw [activatesAt_iff]
  refine ⟨fun ⟨hd, hlt⟩ ↦ (lt_div_iff₀ (Nat.cast_pos.mpr hd)).mp hlt, fun hmul ↦ ?_⟩
  have h0 : 0 ≤ T * ((G.neighborSet i).ncard : ℝ) := mul_nonneg hT (Nat.cast_nonneg _)
  have hcnt : 0 < activeNeighborCount G A i := Nat.cast_pos.mp (lt_of_le_of_lt h0 hmul)
  have hd : 0 < (G.neighborSet i).ncard :=
    lt_of_lt_of_le hcnt (activeNeighborCount_le_ncard_neighborSet G A i)
  exact ⟨hd, (lt_div_iff₀ (Nat.cast_pos.mpr hd)).mpr hmul⟩

/-- No vertex activates from an empty active set when `0 ≤ T`. -/
theorem activatesAt_empty_false {V : Type*} {G : SimpleGraph V} {T : ℝ} (hT : 0 ≤ T) {i : V} :
    ¬ activatesAt G T ∅ i := by
  rintro ⟨_, hlt⟩
  simp only [activeNeighborCount_empty, Nat.cast_zero, zero_div] at hlt
  linarith

/-- Synchronous one-step update operator of the Watts threshold model: active vertices remain
active, and inactive vertices satisfying `activatesAt G T A` become active. -/
noncomputable def wtmStep {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (A : Finset V) : Finset V := by
  classical exact A ∪ Finset.univ.filter (fun i ↦ activatesAt G T A i)

/-- Decidability-free characterization of `wtmStep`. -/
theorem wtmStep_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (A : Finset V) :
    wtmStep G T A = ((A : Set V) ∪ {i : V | activatesAt G T A i}).toFinite.toFinset := by
  ext i; classical simp [wtmStep]

/-- Explicit `Finset` union-and-filter formula for `wtmStep` under decidability instances. -/
theorem wtmStep_eq_union_filter {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (T : ℝ) (A : Finset V) [DecidablePred (activatesAt G T A)] :
    wtmStep G T A = A ∪ Finset.univ.filter (fun i ↦ activatesAt G T A i) := by
  ext i; classical simp [wtmStep]

/-- Membership in `wtmStep G T A` holds if and only if `i ∈ A` or `activatesAt G T A i`. -/
@[simp, grind =]
theorem mem_wtmStep_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ} {A : Finset V} {i : V} :
    i ∈ wtmStep G T A ↔ i ∈ A ∨ activatesAt G T A i := by
  classical simp only [wtmStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Active nodes remain active under `wtmStep`. -/
theorem subset_wtmStep {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (A : Finset V) :
    A ⊆ wtmStep G T A := fun _ hi ↦ mem_wtmStep_iff.mpr (Or.inl hi)

/-- `wtmStep` is monotone with respect to the active vertex set. -/
theorem wtmStep_mono_set {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    {A₁ A₂ : Finset V} (h : A₁ ⊆ A₂) : wtmStep G T A₁ ⊆ wtmStep G T A₂ :=
  fun _ hi ↦ mem_wtmStep_iff.mpr
    ((mem_wtmStep_iff.mp hi).imp (fun h₁ ↦ h h₁) (activatesAt_mono_set h))

/-- `wtmStep` is antitone with respect to the activation threshold `T`. -/
theorem wtmStep_anti_threshold {V : Type*} [Fintype V] (G : SimpleGraph V) {T₁ T₂ : ℝ}
    (h : T₁ ≤ T₂) (A : Finset V) : wtmStep G T₂ A ⊆ wtmStep G T₁ A :=
  fun _ hi ↦ mem_wtmStep_iff.mpr ((mem_wtmStep_iff.mp hi).imp id (activatesAt_anti_threshold h))

/-- For `0 ≤ T`, the empty set is a fixed point of `wtmStep`. -/
theorem wtmStep_empty {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ} (hT : 0 ≤ T) :
    wtmStep G T ∅ = ∅ := by
  ext i; simp only [mem_wtmStep_iff, Finset.notMem_empty, activatesAt_empty_false hT, or_self]

/-- The full vertex set `Finset.univ` is always a fixed point of `wtmStep`. -/
@[simp, grind =]
theorem wtmStep_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) :
    wtmStep G T Finset.univ = Finset.univ :=
  Finset.Subset.antisymm (Finset.subset_univ _) (subset_wtmStep G T Finset.univ)

/-- Active vertex set after `t` synchronous steps of the Watts threshold model from seed set `S`. -/
noncomputable def wtmActiveSet {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) : Finset V := (wtmStep G T)^[t] S

/-- Unfolding lemma for `wtmActiveSet`. -/
theorem wtmActiveSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V)
    (t : ℕ) : wtmActiveSet G T S t = (wtmStep G T)^[t] S := by rfl

/-- At time `t = 0`, the active vertex set is the initial seed set `S`. -/
@[simp, grind =]
theorem wtmActiveSet_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V) :
    wtmActiveSet G T S 0 = S := by rfl

/-- One-step recursion for `wtmActiveSet`: step `t + 1` applies `wtmStep` to step `t`. -/
@[simp, grind =]
theorem wtmActiveSet_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V)
    (t : ℕ) : wtmActiveSet G T S (t + 1) = wtmStep G T (wtmActiveSet G T S t) :=
  Function.iterate_succ_apply' (wtmStep G T) t S

/-- The initial seed set `S` remains active at every time `t`. -/
theorem subset_wtmActiveSet {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V)
    (t : ℕ) : S ⊆ wtmActiveSet G T S t := by
  induction t with
  | zero => exact Finset.Subset.refl S
  | succ t ih => rw [wtmActiveSet_succ]; exact ih.trans (subset_wtmStep G T _)

/-- `wtmActiveSet G T S` is monotone in time `t`. -/
theorem wtmActiveSet_mono {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V) :
    Monotone (wtmActiveSet G T S) :=
  monotone_nat_of_le_succ fun t ↦ by rw [wtmActiveSet_succ]; exact subset_wtmStep G T _

/-- `wtmActiveSet` is monotone with respect to inclusion of the seed set `S`. -/
theorem wtmActiveSet_mono_seed {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (t : ℕ) : wtmActiveSet G T S₁ t ⊆ wtmActiveSet G T S₂ t := by
  induction t with
  | zero => exact h
  | succ t ih => rw [wtmActiveSet_succ, wtmActiveSet_succ]; exact wtmStep_mono_set G T ih

/-- `wtmActiveSet` is antitone with respect to the threshold `T`. -/
theorem wtmActiveSet_anti_threshold {V : Type*} [Fintype V] (G : SimpleGraph V) {T₁ T₂ : ℝ}
    (h : T₁ ≤ T₂) (S : Finset V) (t : ℕ) : wtmActiveSet G T₂ S t ⊆ wtmActiveSet G T₁ S t := by
  induction t with
  | zero => exact Finset.Subset.refl S
  | succ t ih =>
    rw [wtmActiveSet_succ, wtmActiveSet_succ]
    exact (wtmStep_mono_set G T₂ ih).trans (wtmStep_anti_threshold G h _)

/-- Starting from the empty seed set with `0 ≤ T` leaves all vertices inactive for all `t`. -/
theorem wtmActiveSet_empty {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ} (hT : 0 ≤ T)
    (t : ℕ) : wtmActiveSet G T ∅ t = ∅ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wtmActiveSet_succ, ih, wtmStep_empty G hT]

/-- Starting from `Finset.univ` keeps all vertices active for all `t`. -/
@[simp, grind =]
theorem wtmActiveSet_univ {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (t : ℕ) :
    wtmActiveSet G T Finset.univ t = Finset.univ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wtmActiveSet_succ, ih, wtmStep_univ]

/-! ### Section 2: Steady-State Convergence and Sharp `N - 1` Bound -/

/-- Once `wtmStep` reaches a fixed point at step `t₀`, `wtmActiveSet` remains constant for all
`t ≥ t₀`. -/
theorem wtmActiveSet_eq_of_wtmStep_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} {t₀ : ℕ}
    (h : wtmStep G T (wtmActiveSet G T S t₀) = wtmActiveSet G T S t₀) {t : ℕ} (ht : t₀ ≤ t) :
    wtmActiveSet G T S t = wtmActiveSet G T S t₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.add_succ, wtmActiveSet_succ, ih, h]

/-- If `k` steps elapse without stabilization, at least `S.card + k` vertices are active at `k`. -/
private theorem card_add_le_wtmActiveSet_card_of_forall_ne {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T : ℝ} {S : Finset V} :
    ∀ k : ℕ, (∀ m < k, wtmStep G T (wtmActiveSet G T S m) ≠ wtmActiveSet G T S m) →
      S.card + k ≤ (wtmActiveSet G T S k).card
  | 0, _ => by simp
  | k + 1, hne => by
    have ih := card_add_le_wtmActiveSet_card_of_forall_ne k
      (fun m hm ↦ hne m (Nat.lt_succ_of_lt hm))
    have hssub : wtmActiveSet G T S k ⊂ wtmActiveSet G T S (k + 1) := by
      rw [wtmActiveSet_succ]
      exact ssubset_of_subset_of_ne (subset_wtmStep G T _) (hne k (Nat.lt_succ_self k)).symm
    have hlt := Finset.card_lt_card hssub
    omega

/-- Sharper steady-state bound for `c ≤ S.card`: synchronous WTM dynamics stabilize in at most
`Fintype.card V - c` steps. -/
theorem wtmStep_wtmActiveSet_card_sub {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    {S : Finset V} {c : ℕ} (hc : c ≤ S.card) :
    wtmStep G T (wtmActiveSet G T S (Fintype.card V - c)) =
      wtmActiveSet G T S (Fintype.card V - c) := by
  by_contra hne
  have hchain : ∀ m < Fintype.card V - c,
      wtmStep G T (wtmActiveSet G T S m) ≠ wtmActiveSet G T S m := fun m hm heq ↦
    hne (wtmActiveSet_eq_of_wtmStep_eq heq (Nat.le_of_lt hm) ▸ heq)
  have hcard_base := card_add_le_wtmActiveSet_card_of_forall_ne (Fintype.card V - c) hchain
  have hcard_lt := Finset.card_lt_card
    (ssubset_of_subset_of_ne (subset_wtmStep G T _) (Ne.symm hne))
  have hS_univ : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hstep_univ :
      (wtmStep G T (wtmActiveSet G T S (Fintype.card V - c))).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

/-- For `c ≤ S.card`, the active set is constant for all `t ≥ Fintype.card V - c`. -/
theorem wtmActiveSet_eq_card_sub_of_le {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    {S : Finset V} {c : ℕ} (hc : c ≤ S.card) {t : ℕ} (ht : Fintype.card V - c ≤ t) :
    wtmActiveSet G T S t = wtmActiveSet G T S (Fintype.card V - c) :=
  wtmActiveSet_eq_of_wtmStep_eq (wtmStep_wtmActiveSet_card_sub G T hc) ht

/-- Sharp finite-time stabilization theorem: for every finite simple graph `G`, threshold `0 ≤ T`,
and seed set `S`, the synchronous WTM reaches a steady state by step `Fintype.card V - 1`. -/
theorem wtmStep_wtmActiveSet_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ}
    (hT : 0 ≤ T) (S : Finset V) :
    wtmStep G T (wtmActiveSet G T S (Fintype.card V - 1)) =
      wtmActiveSet G T S (Fintype.card V - 1) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [wtmActiveSet_empty G hT, wtmStep_empty G hT]
  · exact wtmStep_wtmActiveSet_card_sub G T (Finset.one_le_card.mpr hS)

/-- For `0 ≤ T`, the active vertex set at any step `t ≥ Fintype.card V - 1` equals the steady-state
active vertex set at step `Fintype.card V - 1`. -/
theorem wtmActiveSet_eq_card_sub_one_of_le {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ}
    (hT : 0 ≤ T) (S : Finset V) {t : ℕ} (ht : Fintype.card V - 1 ≤ t) :
    wtmActiveSet G T S t = wtmActiveSet G T S (Fintype.card V - 1) :=
  wtmActiveSet_eq_of_wtmStep_eq (wtmStep_wtmActiveSet_card_sub_one G hT S) ht

/-! ### Section 3: Exact Activation Time and Path-Graph Sharpness -/

/-- Exact extended-natural activation time of vertex `i` under WTM dynamics from seed set `S`,
equal to `⊤` if `i` never activates. -/
noncomputable def wtmActivationTime {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (i : V) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧ i ∈ wtmActiveSet G T S n }

/-- Unfolding lemma for `wtmActivationTime`. -/
theorem wtmActivationTime_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (i : V) :
    wtmActivationTime G T S i =
      sInf { t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧ i ∈ wtmActiveSet G T S n } := by
  rfl

/-- Vertex `i` has activation time at most `t` if and only if `i` is active at step `t`. -/
@[simp, grind =]
theorem wtmActivationTime_le_coe_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} {i : V} {t : ℕ} :
    wtmActivationTime G T S i ≤ (t : ℕ∞) ↔ i ∈ wtmActiveSet G T S t := by
  refine ⟨fun hle ↦ ?_, fun hi ↦ sInf_le ⟨t, rfl, hi⟩⟩
  by_contra hnot
  have hge : ((t + 1 : ℕ) : ℕ∞) ≤ wtmActivationTime G T S i :=
    le_sInf fun _ ⟨n, htn, hn⟩ ↦ htn ▸ Nat.cast_le.mpr (by
      by_contra hle_nt
      exact hnot (wtmActiveSet_mono G T S (by omega : n ≤ t) hn))
  exact not_le_of_gt (lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self t))) hge

/-- Vertex `i` has infinite activation time `⊤` if and only if it never activates at any step. -/
@[simp, grind =]
theorem wtmActivationTime_eq_top_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} {i : V} :
    wtmActivationTime G T S i = ⊤ ↔ ∀ t : ℕ, i ∉ wtmActiveSet G T S t := by
  rw [wtmActivationTime_def, sInf_eq_top]
  exact ⟨fun h t ht ↦ ENat.natCast_ne_top t (h (t : ℕ∞) ⟨t, rfl, ht⟩),
    fun h _ ⟨t, _, ht⟩ ↦ False.elim (h t ht)⟩

/-- Vertex `i` has activation time `0` if and only if it belongs to the seed set `S`. -/
@[simp, grind =]
theorem wtmActivationTime_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} {i : V} :
    wtmActivationTime G T S i = 0 ↔ i ∈ S := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, wtmActivationTime_le_coe_iff, wtmActiveSet_zero]

/-- Vertex `i` has finite activation time `t` if and only if `i` is active at `t` and inactive at
all strictly earlier steps. -/
theorem wtmActivationTime_eq_coe_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} {i : V} {t : ℕ} :
    wtmActivationTime G T S i = (t : ℕ∞) ↔
      i ∈ wtmActiveSet G T S t ∧ ∀ k < t, i ∉ wtmActiveSet G T S k := by
  constructor
  · intro heq
    refine ⟨wtmActivationTime_le_coe_iff.mp heq.le, fun k hk hmem ↦ ?_⟩
    have hle : wtmActivationTime G T S i ≤ (k : ℕ∞) := wtmActivationTime_le_coe_iff.mpr hmem
    rw [heq, Nat.cast_le] at hle
    omega
  · rintro ⟨hmem, hmin⟩
    refine le_antisymm (wtmActivationTime_le_coe_iff.mpr hmem) (le_sInf ?_)
    rintro _ ⟨n, rfl, hn⟩
    rw [Nat.cast_le]
    by_contra hlt
    exact hmin n (by omega) hn

/-- Enlarging the seed set can only decrease or preserve every node's activation time. -/
theorem wtmActivationTime_anti_seed {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    {S₁ S₂ : Finset V} (h : S₁ ⊆ S₂) (i : V) :
    wtmActivationTime G T S₂ i ≤ wtmActivationTime G T S₁ i :=
  sInf_le_sInf fun _ ⟨n, htn, hn⟩ ↦ ⟨n, htn, wtmActiveSet_mono_seed G T h n hn⟩

/-- Increasing the threshold `T` can only increase or preserve every node's activation time. -/
theorem wtmActivationTime_mono_threshold {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) (S : Finset V) (i : V) :
    wtmActivationTime G T₁ S i ≤ wtmActivationTime G T₂ S i :=
  sInf_le_sInf fun _ ⟨n, htn, hn⟩ ↦ ⟨n, htn, wtmActiveSet_anti_threshold G h S n hn⟩

/-- Every finite activation time in the synchronous WTM (`0 ≤ T`) is at most
`Fintype.card V - 1`. -/
theorem wtmActivationTime_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ}
    (hT : 0 ≤ T) (S : Finset V) (i : V) (hi : wtmActivationTime G T S i ≠ ⊤) :
    wtmActivationTime G T S i ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  rw [ne_eq, wtmActivationTime_eq_top_iff] at hi
  push Not at hi
  obtain ⟨t, ht⟩ := hi
  rw [wtmActivationTime_le_coe_iff]
  rcases le_or_gt t (Fintype.card V - 1) with hle | hgt
  · exact wtmActiveSet_mono G T S hle ht
  · rwa [← wtmActiveSet_eq_card_sub_one_of_le G hT S (Nat.le_of_lt hgt)]

/-- Every finite activation time (`0 ≤ T`) is strictly less than `2 * Fintype.card V`, justifying
`2N` as a sentinel value strictly separating unactivated nodes from all finite activation times. -/
theorem wtmActivationTime_lt_two_mul_card {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ}
    (hT : 0 ≤ T) (S : Finset V) (i : V) (hi : wtmActivationTime G T S i ≠ ⊤) :
    wtmActivationTime G T S i < ((2 * Fintype.card V : ℕ) : ℕ∞) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  exact lt_of_le_of_lt (wtmActivationTime_le_card_sub_one G hT S i hi) (Nat.cast_lt.mpr (by omega))

/-- Neighbor set of the right endpoint `k` (`k.val = N`) in `SimpleGraph.pathGraph (N + 1)`. -/
private theorem neighborSet_pathGraph_eq_singleton_pred {N : ℕ} {k : Fin (N + 1)}
    (hk0 : 1 ≤ k.val) (hkN : k.val = N) :
    (SimpleGraph.pathGraph (N + 1)).neighborSet k = {⟨k.val - 1, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj, Set.mem_singleton_iff,
    Fin.ext_iff]
  omega

/-- Neighbor set of an interior vertex `k` (`1 ≤ k.val < N`) in `SimpleGraph.pathGraph (N + 1)`. -/
private theorem neighborSet_pathGraph_eq_pair {N : ℕ} {k : Fin (N + 1)} (hk0 : 1 ≤ k.val)
    (hkN : k.val < N) :
    (SimpleGraph.pathGraph (N + 1)).neighborSet k =
      {⟨k.val - 1, by omega⟩, ⟨k.val + 1, by omega⟩} := by
  ext j
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, Fin.ext_iff]
  omega

/-- Positive-index vertices `k` (`1 ≤ k.val`) on `SimpleGraph.pathGraph (N + 1)` have degree `1` or
`2`. -/
private theorem ncard_neighborSet_pathGraph_le_two {N : ℕ} {k : Fin (N + 1)} (hk0 : 1 ≤ k.val) :
    ((SimpleGraph.pathGraph (N + 1)).neighborSet k).ncard ≤ 2 := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k.isLt) with hkN | hkN
  · rw [neighborSet_pathGraph_eq_singleton_pred hk0 hkN, Set.ncard_singleton]; omega
  · rw [neighborSet_pathGraph_eq_pair hk0 hkN, Set.ncard_pair]
    intro h; simp only [Fin.ext_iff] at h; omega

/-- Vertices at distance at least `2` beyond `{m | m.val ≤ t}` have zero active neighbors. -/
private theorem activeNeighborCount_pathGraph_prefix_eq_zero {N t : ℕ} {k : Fin (N + 1)}
    (hk : t + 2 ≤ k.val) :
    activeNeighborCount (SimpleGraph.pathGraph (N + 1))
      (Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val ≤ t)) k = 0 := by
  have hinter :
      (SimpleGraph.pathGraph (N + 1)).neighborSet k ∩
        ((Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val ≤ t) :
          Finset (Fin (N + 1))) : Set (Fin (N + 1))) = ∅ := by
    ext j
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_empty_iff_false,
      iff_false, not_and]
    omega
  rw [activeNeighborCount, hinter, Set.ncard_empty]

/-- Exact wavefront propagation along `SimpleGraph.pathGraph (N + 1)` seeded at `{0}` for
`0 ≤ T < 1 / 2`: at step `t`, the active vertices are precisely those with index `k ≤ t`. -/
theorem wtmActiveSet_pathGraph_singleton_zero (N : ℕ) {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1 / 2)
    (t : ℕ) :
    wtmActiveSet (SimpleGraph.pathGraph (N + 1)) T {0} t =
      Finset.univ.filter (fun k : Fin (N + 1) ↦ k.val ≤ t) := by
  induction t with
  | zero =>
    ext k
    simp only [wtmActiveSet_zero, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.le_zero, Fin.ext_iff, Fin.val_zero]
  | succ t ih =>
    rw [wtmActiveSet_succ, ih]
    ext k
    simp only [mem_wtmStep_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases le_or_gt k.val t with hle | hgt
    · exact ⟨fun _ ↦ by omega, fun _ ↦ Or.inl hle⟩
    · constructor
      · rintro (hle | hact)
        · omega
        · by_contra hnot
          have hmul := (activatesAt_iff_mul_lt hT₀).mp hact
          rw [activeNeighborCount_pathGraph_prefix_eq_zero (by omega), Nat.cast_zero] at hmul
          linarith [mul_nonneg hT₀
            (Nat.cast_nonneg ((SimpleGraph.pathGraph (N + 1)).neighborSet k).ncard)]
      · intro hle_succ
        right
        have hk_eq : k.val = t + 1 := by omega
        have hinter :
            (SimpleGraph.pathGraph (N + 1)).neighborSet k ∩
              ((Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val ≤ t) :
                Finset (Fin (N + 1))) : Set (Fin (N + 1))) = {⟨t, by omega⟩} := by
          ext j
          simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj,
            Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
            Fin.ext_iff]
          omega
        rw [activatesAt_iff_mul_lt hT₀, activeNeighborCount, hinter, Set.ncard_singleton,
          Nat.cast_one]
        have hd_real : (((SimpleGraph.pathGraph (N + 1)).neighborSet k).ncard : ℝ) ≤ 2 := by
          exact_mod_cast ncard_neighborSet_pathGraph_le_two (by omega : 1 ≤ k.val)
        linarith [mul_le_mul_of_nonneg_left hd_real hT₀]

/-- Along `SimpleGraph.pathGraph (N + 1)` seeded at `{0}` with `0 ≤ T < 1 / 2`, every vertex
`k : Fin (N + 1)` activates at exact time `k.val`. -/
theorem wtmActivationTime_pathGraph_singleton_zero (N : ℕ) {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) (k : Fin (N + 1)) :
    wtmActivationTime (SimpleGraph.pathGraph (N + 1)) T {0} k = (k.val : ℕ∞) := by
  rw [wtmActivationTime_eq_coe_iff]
  exact ⟨by simp [wtmActiveSet_pathGraph_singleton_zero N hT₀ hT₁ k.val],
    fun m hm ↦ by simp [wtmActiveSet_pathGraph_singleton_zero N hT₀ hT₁ m, Nat.not_le.mpr hm]⟩

/-- Sharpness witness for the `N - 1` activation-time upper bound: on
`SimpleGraph.pathGraph (N + 1)` seeded at `{0}` with `0 ≤ T < 1 / 2`, `Fin.last N` activates at
exact time `N`. -/
theorem wtmActivationTime_pathGraph_last (N : ℕ) {T : ℝ} (hT₀ : 0 ≤ T) (hT₁ : T < 1 / 2) :
    wtmActivationTime (SimpleGraph.pathGraph (N + 1)) T {0} (Fin.last N) = (N : ℕ∞) := by
  simpa using wtmActivationTime_pathGraph_singleton_zero N hT₀ hT₁ (Fin.last N)

/-- Reformulation of `wtmActivationTime_pathGraph_last` explicitly matching
`Fintype.card (Fin (N + 1)) - 1`. -/
theorem wtmActivationTime_pathGraph_last_eq_card_sub_one (N : ℕ) {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) :
    wtmActivationTime (SimpleGraph.pathGraph (N + 1)) T {0} (Fin.last N) =
      ((Fintype.card (Fin (N + 1)) - 1 : ℕ) : ℕ∞) := by
  rw [wtmActivationTime_pathGraph_last N hT₀ hT₁, Fintype.card_fin]; rfl

/-- Threshold sharpness on `SimpleGraph.pathGraph (N + 1)` (`2 ≤ N`): when `1 / 2 ≤ T`, vertex `1`
has degree `2` with only one active neighbor `0`, so the contagion stops immediately at `{0}`. -/
theorem wtmActiveSet_pathGraph_singleton_zero_of_half_le {N : ℕ} (hN : 2 ≤ N) {T : ℝ}
    (hT : 1 / 2 ≤ T) (t : ℕ) :
    wtmActiveSet (SimpleGraph.pathGraph (N + 1)) T {0} t = {0} := by
  have hstep : wtmStep (SimpleGraph.pathGraph (N + 1)) T {0} = {0} := by
    ext k
    simp only [mem_wtmStep_iff, Finset.mem_singleton]
    rcases eq_or_ne k 0 with rfl | hk0_ne
    · exact ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl⟩
    · refine ⟨fun h ↦ False.elim ?_, fun hk ↦ Or.inl hk⟩
      have hact := h.resolve_left hk0_ne
      have hmul := (activatesAt_iff_mul_lt (by linarith : 0 ≤ T)).mp hact
      have hk_pos : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_zero_iff.mpr hk0_ne)
      rcases eq_or_lt_of_le hk_pos with hk1 | hk_gt1
      · have hdeg : ((SimpleGraph.pathGraph (N + 1)).neighborSet k).ncard = 2 := by
          rw [neighborSet_pathGraph_eq_pair hk_pos (by omega), Set.ncard_pair]
          intro heq; simp only [Fin.ext_iff] at heq; omega
        have hcnt : (activeNeighborCount (SimpleGraph.pathGraph (N + 1)) {0} k : ℝ) ≤ 1 := by
          exact_mod_cast activeNeighborCount_le_card (SimpleGraph.pathGraph (N + 1)) {0} k
        rw [hdeg, Nat.cast_ofNat] at hmul; linarith
      · have h0 : ({0} : Finset (Fin (N + 1))) =
            Finset.univ.filter (fun m : Fin (N + 1) ↦ m.val ≤ 0) := by
          ext m
          simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.le_zero, Fin.ext_iff, Fin.val_zero]
        rw [h0, activeNeighborCount_pathGraph_prefix_eq_zero (by omega), Nat.cast_zero] at hmul
        linarith [mul_nonneg (by linarith : 0 ≤ T)
          (Nat.cast_nonneg ((SimpleGraph.pathGraph (N + 1)).neighborSet k).ncard)]
  induction t with
  | zero => rfl
  | succ t ih => rw [wtmActiveSet_succ, ih, hstep]

/-! ### Section 4: Temporal Contagion Size, Global Cascades, and Activating Edges -/

/-- Number of active vertices at step `t` of the Watts threshold model. -/
noncomputable def contagionCount {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) : ℕ := (wtmActiveSet G T S t).card

/-- Unfolding lemma for `contagionCount`. -/
theorem contagionCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V)
    (t : ℕ) : contagionCount G T S t = (wtmActiveSet G T S t).card := by rfl

/-- At `t = 0`, `contagionCount` equals `S.card`. -/
@[simp, grind =]
theorem contagionCount_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V) :
    contagionCount G T S 0 = S.card := by rfl

/-- `contagionCount` is bounded above by `Fintype.card V`. -/
theorem contagionCount_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) : contagionCount G T S t ≤ Fintype.card V := Finset.card_le_univ _

/-- `contagionCount G T S` is monotone in time `t`. -/
theorem contagionCount_mono {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V) :
    Monotone (contagionCount G T S) :=
  fun _ _ h ↦ Finset.card_le_card (wtmActiveSet_mono G T S h)

/-- `contagionCount` is antitone in the activation threshold `T`. -/
theorem contagionCount_anti_threshold {V : Type*} [Fintype V] (G : SimpleGraph V) {T₁ T₂ : ℝ}
    (h : T₁ ≤ T₂) (S : Finset V) (t : ℕ) :
    contagionCount G T₂ S t ≤ contagionCount G T₁ S t :=
  Finset.card_le_card (wtmActiveSet_anti_threshold G h S t)

/-- Normalized temporal contagion fraction `q(t) = |A(t)| / |V|`. -/
noncomputable def contagionFraction {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) : ℝ := (contagionCount G T S t : ℝ) / (Fintype.card V : ℝ)

/-- Unfolding lemma for `contagionFraction`. -/
theorem contagionFraction_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ) (S : Finset V)
    (t : ℕ) : contagionFraction G T S t = (contagionCount G T S t : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- The normalized contagion fraction `q(t)` always lies in `[0, 1]`. -/
theorem contagionFraction_mem_Icc {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) : contagionFraction G T S t ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [contagionFraction, h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr
      (Nat.cast_le.mpr (contagionCount_le_card G T S t))

/-- The normalized contagion fraction `q(t)` is nondecreasing over time `t`. -/
theorem contagionFraction_mono {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) : Monotone (contagionFraction G T S) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (contagionCount_mono G T S h)) (Nat.cast_nonneg _)

/-- Lowering the threshold `T` yields a larger or equal contagion fraction `q(t)` at every step. -/
theorem contagionFraction_anti_threshold {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) (S : Finset V) (t : ℕ) :
    contagionFraction G T₂ S t ≤ contagionFraction G T₁ S t :=
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (contagionCount_anti_threshold G h S t)) (Nat.cast_nonneg _)

/-- On a nonempty graph, `q(t) = 1` holds if and only if `wtmActiveSet G T S t = Finset.univ`. -/
theorem contagionFraction_eq_one_iff {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (T : ℝ) (S : Finset V) (t : ℕ) :
    contagionFraction G T S t = 1 ↔ wtmActiveSet G T S t = Finset.univ := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [contagionFraction, div_eq_one_iff_eq hne, Nat.cast_inj, contagionCount,
    Finset.card_eq_iff_eq_univ]

/-- First time `t : ℕ∞` at which all vertices in `V` are active (`wtmActiveSet G T S t = univ`),
equal to `⊤` if no global cascade occurs. -/
noncomputable def globalCascadeTime {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) : ℕ∞ :=
  sInf { t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧ wtmActiveSet G T S n = Finset.univ }

/-- Unfolding lemma for `globalCascadeTime`. -/
theorem globalCascadeTime_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) : globalCascadeTime G T S =
      sInf { t : ℕ∞ | ∃ n : ℕ, t = (n : ℕ∞) ∧ wtmActiveSet G T S n = Finset.univ } := by rfl

/-- A global cascade is reached by step `t` if and only if `wtmActiveSet G T S t = Finset.univ`. -/
@[simp, grind =]
theorem globalCascadeTime_le_coe_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} {t : ℕ} :
    globalCascadeTime G T S ≤ (t : ℕ∞) ↔ wtmActiveSet G T S t = Finset.univ := by
  refine ⟨fun hle ↦ ?_, fun huniv ↦ sInf_le ⟨t, rfl, huniv⟩⟩
  by_contra hne
  have hge : ((t + 1 : ℕ) : ℕ∞) ≤ globalCascadeTime G T S :=
    le_sInf fun _ ⟨n, htn, hn⟩ ↦ htn ▸ Nat.cast_le.mpr (by
      by_contra hle_nt
      have hsub : Finset.univ ⊆ wtmActiveSet G T S t :=
        hn ▸ wtmActiveSet_mono G T S (by omega : n ≤ t)
      exact hne (Finset.Subset.antisymm (Finset.subset_univ _) hsub))
  exact not_le_of_gt (lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self t))) hge

/-- `globalCascadeTime` equals `⊤` if and only if a global cascade never occurs. -/
@[simp, grind =]
theorem globalCascadeTime_eq_top_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} :
    globalCascadeTime G T S = ⊤ ↔ ∀ t : ℕ, wtmActiveSet G T S t ≠ Finset.univ := by
  rw [globalCascadeTime_def, sInf_eq_top]
  exact ⟨fun h t ht ↦ ENat.natCast_ne_top t (h (t : ℕ∞) ⟨t, rfl, ht⟩),
    fun h _ ⟨t, _, ht⟩ ↦ False.elim (h t ht)⟩

/-- `globalCascadeTime` equals `0` if and only if `S = Finset.univ`. -/
@[simp, grind =]
theorem globalCascadeTime_eq_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} : globalCascadeTime G T S = 0 ↔ S = Finset.univ := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, globalCascadeTime_le_coe_iff, wtmActiveSet_zero]

/-- `globalCascadeTime` equals the supremum of all individual node activation times. -/
theorem globalCascadeTime_eq_iSup_wtmActivationTime {V : Type*} [Fintype V] (G : SimpleGraph V)
    (T : ℝ) (S : Finset V) : globalCascadeTime G T S = ⨆ i : V, wtmActivationTime G T S i := by
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (⨆ i : V, wtmActivationTime G T S i) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← ht, globalCascadeTime_le_coe_iff, Finset.eq_univ_iff_forall]
      intro i; rw [← wtmActivationTime_le_coe_iff, ht]
      exact le_iSup (fun j : V ↦ wtmActivationTime G T S j) i
  · refine iSup_le fun i ↦ ?_
    rcases eq_or_ne (globalCascadeTime G T S) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hne
      have huniv : wtmActiveSet G T S t = Finset.univ := globalCascadeTime_le_coe_iff.mp ht.symm.le
      rw [← ht, wtmActivationTime_le_coe_iff, huniv]; exact Finset.mem_univ i

/-- A smaller threshold `T₁ ≤ T₂` yields a smaller or equal time until a global cascade is
reached. -/
theorem globalCascadeTime_mono_threshold {V : Type*} [Fintype V] (G : SimpleGraph V)
    {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) (S : Finset V) :
    globalCascadeTime G T₁ S ≤ globalCascadeTime G T₂ S :=
  sInf_le_sInf fun _ ⟨n, htn, hn⟩ ↦ ⟨n, htn,
    Finset.Subset.antisymm (Finset.subset_univ _) (hn ▸ wtmActiveSet_anti_threshold G h S n)⟩

/-- Along `SimpleGraph.pathGraph (N + 1)` seeded at `{0}` with `0 ≤ T < 1 / 2`, a global cascade is
reached at exact time `N`. -/
theorem globalCascadeTime_pathGraph_singleton_zero (N : ℕ) {T : ℝ} (hT₀ : 0 ≤ T)
    (hT₁ : T < 1 / 2) :
    globalCascadeTime (SimpleGraph.pathGraph (N + 1)) T {0} = (N : ℕ∞) := by
  rw [globalCascadeTime_eq_iSup_wtmActivationTime]
  refine le_antisymm (iSup_le fun k ↦ ?_) ?_
  · rw [wtmActivationTime_pathGraph_singleton_zero N hT₀ hT₁ k, Nat.cast_le]
    exact Nat.le_of_lt_succ k.isLt
  · rw [← wtmActivationTime_pathGraph_last N hT₀ hT₁]
    exact le_iSup
      (fun k : Fin (N + 1) ↦ wtmActivationTime (SimpleGraph.pathGraph (N + 1)) T {0} k)
      (Fin.last N)

/-- Set of vertices that are inactive at step `t` and become active at step `t + 1`. -/
noncomputable def newlyActivatedNodes {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) : Finset V := by
  classical exact wtmActiveSet G T S (t + 1) \ wtmActiveSet G T S t

/-- Decidability-free characterization of `newlyActivatedNodes`. -/
theorem newlyActivatedNodes_def {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) :
    newlyActivatedNodes G T S t =
      ((wtmActiveSet G T S (t + 1) : Set V) \
        (wtmActiveSet G T S t : Set V)).toFinite.toFinset := by
  ext v; classical simp [newlyActivatedNodes]

/-- Membership in `newlyActivatedNodes G T S t` holds if and only if `v` is active at `t + 1` and
not active at `t`. -/
@[simp, grind =]
theorem mem_newlyActivatedNodes_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {T : ℝ}
    {S : Finset V} {t : ℕ} {v : V} :
    v ∈ newlyActivatedNodes G T S t ↔
      v ∈ wtmActiveSet G T S (t + 1) ∧ v ∉ wtmActiveSet G T S t := by
  classical simp only [newlyActivatedNodes, Finset.mem_sdiff]

/-- Vertex `v` belongs to `newlyActivatedNodes G T S t` if and only if its exact activation time is
`t + 1`. -/
theorem mem_newlyActivatedNodes_iff_wtmActivationTime_eq_succ {V : Type*} [Fintype V]
    {G : SimpleGraph V} {T : ℝ} {S : Finset V} {t : ℕ} {v : V} :
    v ∈ newlyActivatedNodes G T S t ↔ wtmActivationTime G T S v = ((t + 1 : ℕ) : ℕ∞) := by
  rw [mem_newlyActivatedNodes_iff, wtmActivationTime_eq_coe_iff]
  refine and_congr_right fun _ ↦ ⟨fun hnot k hk hmem ↦ ?_, fun h ↦ h t (Nat.lt_succ_self t)⟩
  exact hnot (wtmActiveSet_mono G T S (Nat.le_of_lt_succ hk) hmem)

/-- `newlyActivatedNodes G T S t` is empty if and only if the WTM active set stabilizes at `t`. -/
theorem newlyActivatedNodes_eq_empty_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) :
    newlyActivatedNodes G T S t = ∅ ↔ wtmActiveSet G T S (t + 1) = wtmActiveSet G T S t := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ Finset.Subset.antisymm (fun v hv ↦ ?_) (wtmActiveSet_mono G T S (Nat.le_succ t)),
    fun heq v hv ↦ ?_⟩
  · by_contra hnot; exact h v (mem_newlyActivatedNodes_iff.mpr ⟨hv, hnot⟩)
  · rw [mem_newlyActivatedNodes_iff, heq] at hv; exact hv.2 hv.1

/-- Set of edges in `H` incident to a vertex active at step `t` under WTM dynamics on `G` and a
vertex that newly activates at step `t + 1`. -/
noncomputable def activatingEdges {V : Type*} [Fintype V] (H G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) : Finset (Sym2 V) := by
  classical exact Finset.univ.filter (fun e : Sym2 V ↦
    e ∈ H.edgeSet ∧ ∃ u ∈ wtmActiveSet G T S t, ∃ v ∈ newlyActivatedNodes G T S t, e = s(u, v))

/-- Decidability-free characterization of `activatingEdges`. -/
theorem activatingEdges_def {V : Type*} [Fintype V] (H G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) :
    activatingEdges H G T S t =
      { e : Sym2 V | e ∈ H.edgeSet ∧ ∃ u ∈ wtmActiveSet G T S t,
          ∃ v ∈ newlyActivatedNodes G T S t, e = s(u, v) }.toFinite.toFinset := by
  ext e; classical simp [activatingEdges]

/-- Membership characterization for `activatingEdges H G T S t`. -/
@[simp, grind =]
theorem mem_activatingEdges_iff {V : Type*} [Fintype V] {H G : SimpleGraph V} {T : ℝ}
    {S : Finset V} {t : ℕ} {e : Sym2 V} :
    e ∈ activatingEdges H G T S t ↔
      e ∈ H.edgeSet ∧
        ∃ u ∈ wtmActiveSet G T S t, ∃ v ∈ newlyActivatedNodes G T S t, e = s(u, v) := by
  classical simp only [activatingEdges, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Coerced set union identity for `activatingEdges` across `H₁ ⊔ H₂`. -/
theorem coe_activatingEdges_sup {V : Type*} [Fintype V] (H₁ H₂ G : SimpleGraph V) (T : ℝ)
    (S : Finset V) (t : ℕ) :
    ((activatingEdges (H₁ ⊔ H₂) G T S t : Finset (Sym2 V)) : Set (Sym2 V)) =
      (activatingEdges H₁ G T S t : Set (Sym2 V)) ∪
        (activatingEdges H₂ G T S t : Set (Sym2 V)) := by
  ext e
  simp only [Finset.mem_coe, Set.mem_union, mem_activatingEdges_iff, SimpleGraph.edgeSet_sup]
  exact or_and_right

/-- `activatingEdges` distributes over graph union `H₁ ⊔ H₂`. -/
theorem activatingEdges_sup {V : Type*} [Fintype V] [DecidableEq V] (H₁ H₂ G : SimpleGraph V)
    (T : ℝ) (S : Finset V) (t : ℕ) :
    activatingEdges (H₁ ⊔ H₂) G T S t =
      activatingEdges H₁ G T S t ∪ activatingEdges H₂ G T S t := by
  rw [← Finset.coe_inj, Finset.coe_union, coe_activatingEdges_sup]

/-- Edge-disjoint graphs `H₁` and `H₂` have disjoint sets of activating edges. -/
theorem disjoint_activatingEdges_of_disjoint {V : Type*} [Fintype V] {H₁ H₂ : SimpleGraph V}
    (hdisj : Disjoint H₁ H₂) (G : SimpleGraph V) (T : ℝ) (S : Finset V) (t : ℕ) :
    Disjoint (activatingEdges H₁ G T S t) (activatingEdges H₂ G T S t) := by
  rw [← Finset.disjoint_coe, Set.disjoint_left]
  intro e he₁ he₂
  rw [Finset.mem_coe, mem_activatingEdges_iff] at he₁ he₂
  exact Set.disjoint_left.mp (SimpleGraph.disjoint_edgeSet.mpr hdisj) he₁.1 he₂.1

/-- Additive decomposition of the activating-edge count `E(t)` across disjoint subgraphs `H₁` and
`H₂` (such as geometric and non-geometric edge sets in `G = H₁ ⊔ H₂`). -/
theorem card_activatingEdges_sup_eq_add {V : Type*} [Fintype V] {H₁ H₂ G : SimpleGraph V}
    (hdisj : Disjoint H₁ H₂) (T : ℝ) (S : Finset V) (t : ℕ) :
    (activatingEdges (H₁ ⊔ H₂) G T S t).card =
      (activatingEdges H₁ G T S t).card + (activatingEdges H₂ G T S t).card := by
  classical
  rw [activatingEdges_sup,
    Finset.card_union_of_disjoint (disjoint_activatingEdges_of_disjoint hdisj G T S t)]

/-- For `0 ≤ T`, the set of activating edges of `G` at step `t` is empty if and only if the WTM
dynamics have reached a steady state at step `t`. -/
theorem activatingEdges_self_eq_empty_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {T : ℝ}
    (hT : 0 ≤ T) (S : Finset V) (t : ℕ) :
    activatingEdges G G T S t = ∅ ↔ wtmActiveSet G T S (t + 1) = wtmActiveSet G T S t := by
  constructor
  · intro hempty
    rw [← newlyActivatedNodes_eq_empty_iff]
    rw [Finset.eq_empty_iff_forall_notMem] at hempty ⊢
    intro v hv
    have hv_mem := mem_newlyActivatedNodes_iff.mp hv
    have hstep := hv_mem.1
    rw [wtmActiveSet_succ, mem_wtmStep_iff] at hstep
    have hact : activatesAt G T (wtmActiveSet G T S t) v := hstep.resolve_left hv_mem.2
    have hmul := (activatesAt_iff_mul_lt hT).mp hact
    have h0 : 0 ≤ T * ((G.neighborSet v).ncard : ℝ) := mul_nonneg hT (Nat.cast_nonneg _)
    have hpos : 0 < activeNeighborCount G (wtmActiveSet G T S t) v :=
      Nat.cast_pos.mp (lt_of_le_of_lt h0 hmul)
    obtain ⟨u, hu, hadj⟩ := activeNeighborCount_pos_iff.mp hpos
    exact hempty s(u, v) (mem_activatingEdges_iff.mpr
      ⟨G.mem_edgeSet.mpr hadj.symm, u, hu, v, hv, rfl⟩)
  · intro heq
    have hnew := (newlyActivatedNodes_eq_empty_iff G T S t).mpr heq
    ext e; simp [mem_activatingEdges_iff, hnew]

/-- Once step `Fintype.card V - 1` is reached (`0 ≤ T`), no further edges participate in
activation in any graph `H`. -/
theorem activatingEdges_eq_empty_of_card_sub_one_le {V : Type*} [Fintype V]
    (H G : SimpleGraph V) {T : ℝ} (hT : 0 ≤ T) (S : Finset V) {t : ℕ}
    (ht : Fintype.card V - 1 ≤ t) : activatingEdges H G T S t = ∅ := by
  have heq : wtmActiveSet G T S (t + 1) = wtmActiveSet G T S t := by
    rw [wtmActiveSet_eq_card_sub_one_of_le G hT S (Nat.le_succ_of_le ht),
      wtmActiveSet_eq_card_sub_one_of_le G hT S ht]
  have hnew := (newlyActivatedNodes_eq_empty_iff G T S t).mpr heq
  ext e; simp [mem_activatingEdges_iff, hnew]

end Papers.arxiv_2203_01720
