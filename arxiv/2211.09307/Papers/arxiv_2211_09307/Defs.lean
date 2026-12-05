module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Martina Cardone,
   Christina Fragouli, "Proactive Resilient Transmission and Scheduling Mechanisms for mmWave
   Networks", arXiv:2211.09307 (v1), https://arxiv.org/abs/2211.09307. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Walk
public import TauCeti.Combinatorics.Quiver.BoundedPaths

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# System Model and Linear Programs for Gaussian FD 1-2-1 Networks

Core definitions for `arXiv:2211.09307v1` (Sections II.A and III):
$N$-relay Full-Duplex (FD) Gaussian 1-2-1 networks built on `TauCeti.Network` and
`TauCeti.ArrowWalk`, simple source-to-destination paths, path capacities and success probabilities,
LP P1 feasibility constraints `(P1a)-(P1c)`, the approximate capacity objective, the worst-case
packet rate objective, the average packet rate objective, optimality predicates, and the zero-loss
correspondence.

## Main declarations

- `Papers.arxiv_2211_09307.FD121Network`: $N$-relay Gaussian FD 1-2-1 network over an arrow
  family `Q : Fin (N + 2) → Fin (N + 2) → Type u`.
- `Papers.arxiv_2211_09307.SimplePath`: simple directed paths from source `0` to destination
  `N + 1`.
- `Papers.arxiv_2211_09307.IsFeasibleSchedule`: LP P1 feasibility constraints.
- `Papers.arxiv_2211_09307.approxCapObj`, `worstCaseRateObj`, `avgRateObj`: linear program
  objectives for approximate capacity, worst-case packet rate, and average packet rate.
- `Papers.arxiv_2211_09307.IsOptimalApproxCap`, `IsOptimalAvgRate`, `IsOptimalWorstCaseRate`:
  optimality predicates for feasible schedules.

## Source correspondence

Compiled source `bare_jrnl_new_sample4.tex` (`arXiv:2211.09307v1`):
- `bare_jrnl_new_sample4.tex:142` (, LP P1): `FD121Network`, `SimplePath`,
  `pathCap`, `txCoeff`, `rxCoeff`, `IsFeasibleSchedule`, `approxCapObj`, `IsOptimalApproxCap`.
- `bare_jrnl_new_sample4.tex:166` (, Eq. (2)): `blockageRate`.
- `bare_jrnl_new_sample4.tex:171-176` (Definition 1 and Remark 2): `IsOptimalAvgRate`,
  `IsOptimalWorstCaseRate`, `avgRateObj_eq_approxCapObj_of_zero_blockProb`,
  `worstCaseRateObj_zero_eq_approxCapObj`.
- `bare_jrnl_new_sample4.tex:226`: `unblockedRate`, `failurePatterns`,
  `worstCaseRateObj`.
- `bare_jrnl_new_sample4.tex:236`: `pathSuccessProb`, `avgRateObj`.

## Formalization notes

None in this module (source notes are logged in `README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_09307

open scoped BigOperators
open TauCeti

universe u

/-! ### Nodes, edges, and network structure -/

/-- Source node (node `0`) of an `N`-relay network. -/
@[expose] def sourceNode (N : ℕ) : Fin (N + 2) := 0

/-- Destination node (node `N + 1`) of an `N`-relay network. -/
@[expose] def destNode (N : ℕ) : Fin (N + 2) := Fin.last (N + 1)

/-- Definitional formula for `sourceNode`. -/
theorem sourceNode_def (N : ℕ) : sourceNode N = (0 : Fin (N + 2)) := rfl

/-- Definitional formula for `destNode`. -/
theorem destNode_def (N : ℕ) : destNode N = Fin.last (N + 1) := rfl

@[simp]
theorem sourceNode_val (N : ℕ) : (sourceNode N).val = 0 := rfl

@[simp]
theorem destNode_val (N : ℕ) : (destNode N).val = N + 1 := rfl

/-- The source node and destination node of an `N`-relay network are distinct. -/
theorem sourceNode_ne_destNode (N : ℕ) : sourceNode N ≠ destNode N := by
  intro h
  have hv := congrArg Fin.val h
  simp only [sourceNode_val, destNode_val] at hv
  omega

/-- Directed link (arrow with endpoints) in an `N`-relay network arrow family `Q`. -/
abbrev Edge {N : ℕ} (Q : Fin (N + 2) → Fin (N + 2) → Type u) : Type u :=
  Σ u v : Fin (N + 2), Q u v

/-- An `N`-relay Full-Duplex Gaussian 1-2-1 network with positive link capacities `cap`
and link blockage probabilities `blockProb ∈ [0, 1]`. -/
@[ext]
structure FD121Network {N : ℕ} (Q : Fin (N + 2) → Fin (N + 2) → Type u) where
  /-- Capacity `ℓ_{j,i} > 0` of each directed link from `i` to `j`. -/
  cap : TauCeti.Assignment Q ℝ
  /-- Every link has strictly positive capacity. -/
  cap_pos : ∀ ⦃u v : Fin (N + 2)⦄ (e : Q u v), 0 < cap e
  /-- Permanent blockage probability `p_{j,i} ∈ [0, 1]` of each directed link. -/
  blockProb : TauCeti.Assignment Q ℝ
  /-- Link blockage probabilities are nonnegative. -/
  blockProb_nonneg : ∀ ⦃u v : Fin (N + 2)⦄ (e : Q u v), 0 ≤ blockProb e
  /-- Link blockage probabilities are at most `1`. -/
  blockProb_le_one : ∀ ⦃u v : Fin (N + 2)⦄ (e : Q u v), blockProb e ≤ 1

/-- Canonical `TauCeti.Network` obtained from an `FD121Network` by taking lower capacity `0`
and upper capacity `G.cap`. -/
@[expose] def FD121Network.toNetwork {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) : TauCeti.Network ℝ (Fin (N + 2)) :=
  TauCeti.Network.ofCapacity Q G.cap fun {_ _} e ↦ (G.cap_pos e).le

/-- Definitional formula for `FD121Network.toNetwork`. -/
theorem FD121Network.toNetwork_def {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) :
    G.toNetwork = TauCeti.Network.ofCapacity Q G.cap (fun {_ _} e ↦ (G.cap_pos e).le) := rfl

/-- Link blockage rate `α_{j,i} = λ_{j,i} d_{j,i}` from the PPP blockage model. -/
@[expose] def blockageRate (lam d : ℝ) : ℝ := lam * d

/-- Definitional formula for `blockageRate`. -/
theorem blockageRate_def (lam d : ℝ) : blockageRate lam d = lam * d := rfl

/-! ### Simple source-to-destination paths -/

/-- A simple directed path from source `0` to destination `N + 1` along `Q`. -/
@[ext]
structure SimplePath {N : ℕ} (Q : Fin (N + 2) → Fin (N + 2) → Type u) where
  /-- Underlying directed walk in `Q`. -/
  walk : ArrowWalk Q (sourceNode N) (destNode N)
  /-- The walk repeats no vertices. -/
  isPath : walk.IsPath

/-- Every simple source-to-destination path traverses at least one arrow. -/
theorem SimplePath.arrows_ne_nil {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (p : SimplePath Q) : p.walk.arrows ≠ [] :=
  p.walk.arrows_ne_nil (sourceNode_ne_destNode N)

/-- Every simple path in an `N`-relay network has length at most `N + 2`. -/
theorem SimplePath.length_le {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (p : SimplePath Q) : p.walk.length ≤ N + 2 := by
  have hnodup : p.walk.vertices.Nodup := (ArrowWalk.isPath_def p.walk).1 p.isPath
  have hcard : p.walk.vertices.length ≤ Fintype.card (Fin (N + 2)) := hnodup.length_le_card
  have hlen : p.walk.vertices.length = p.walk.length + 1 := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      ArrowWalk.length_arrows]
  rw [Fintype.card_fin] at hcard
  omega

/-- Finiteness of simple source-to-destination paths when each vertex pair has finitely many
arrows. -/
scoped instance instFiniteSimplePath {N : ℕ} (Q : Fin (N + 2) → Fin (N + 2) → Type u)
    [∀ u v, Finite (Q u v)] : Finite (SimplePath Q) := by
  have hfin : @Finite (@Quiver.Path.BoundedPaths (Fin (N + 2)) ⟨Q⟩
      (sourceNode N) (destNode N) (N + 2)) :=
    @TauCeti.Quiver.finite_boundedPaths (Fin (N + 2)) ⟨Q⟩ _ (N + 2) (sourceNode N) (destNode N)
  refine @Finite.of_injective (SimplePath Q)
    (@Quiver.Path.BoundedPaths (Fin (N + 2)) ⟨Q⟩ (sourceNode N) (destNode N) (N + 2)) hfin
    (fun p : SimplePath Q ↦ (⟨p.walk, p.length_le⟩ :
      @Quiver.Path.BoundedPaths (Fin (N + 2)) ⟨Q⟩ (sourceNode N) (destNode N) (N + 2))) ?_
  intro p q h
  exact SimplePath.ext (congrArg Subtype.val h)

/-- Classical `Fintype` instance for simple source-to-destination paths. -/
noncomputable scoped instance instFintypeSimplePath {N : ℕ} (Q : Fin (N + 2) → Fin (N + 2) → Type u)
    [∀ u v, Finite (Q u v)] : Fintype (SimplePath Q) :=
  Fintype.ofFinite (SimplePath Q)

/-! ### Path capacities, success probabilities, and activation coefficients -/

/-- Path capacity `C_p = min_{e ∈ E_p} ℓ_e`, using `TauCeti.ArrowWalk.bottleneck`. -/
@[expose] noncomputable def pathCap {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) : ℝ :=
  p.walk.bottleneck G.cap p.arrows_ne_nil

/-- Definitional formula for `pathCap`. -/
theorem pathCap_def {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) :
    pathCap G p = p.walk.bottleneck G.cap p.arrows_ne_nil := rfl

/-- The capacity of path `p` is at most the capacity of every link along `p`. -/
theorem pathCap_le_cap {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) {a : Edge Q} (ha : a ∈ p.walk.arrows) :
    pathCap G p ≤ G.cap a.2.2 := by
  rw [pathCap_def]
  exact ArrowWalk.bottleneck_le ha

/-- Characterization of lower bounds on `pathCap`. -/
theorem le_pathCap_iff {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) {x : ℝ} :
    x ≤ pathCap G p ↔ ∀ a ∈ p.walk.arrows, x ≤ G.cap a.2.2 := by
  rw [pathCap_def]
  exact ArrowWalk.le_bottleneck_iff

/-- Every simple path has strictly positive path capacity. -/
theorem pathCap_pos {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) : 0 < pathCap G p := by
  rw [pathCap_def]
  exact ArrowWalk.lt_bottleneck_iff.2 fun a _ ↦ G.cap_pos a.2.2

/-- When all links have constant capacity `m`, every simple path has capacity `m`. -/
theorem pathCap_eq_const {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) {m : ℝ} (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) (p : SimplePath Q) :
    pathCap G p = m := by
  obtain ⟨a, _, hEq⟩ := ArrowWalk.exists_mem_bottleneck_eq
    (c := G.cap) (p := p.walk) (hne := p.arrows_ne_nil)
  rw [pathCap_def, hEq, hm]

/-- Path success (non-failure) probability `S_p = ∏_{e ∈ E_p} (1 - p_e)`. -/
@[expose] def pathSuccessProb {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) : ℝ :=
  (p.walk.arrows.map fun a ↦ 1 - G.blockProb a.2.2).prod

/-- Definitional formula for `pathSuccessProb`. -/
theorem pathSuccessProb_def {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) :
    pathSuccessProb G p = (p.walk.arrows.map fun a ↦ 1 - G.blockProb a.2.2).prod := rfl

/-- Every path success probability is nonnegative. -/
theorem pathSuccessProb_nonneg {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) : 0 ≤ pathSuccessProb G p := by
  rw [pathSuccessProb_def]
  exact List.prod_nonneg fun x hx ↦ by
    rcases List.mem_map.1 hx with ⟨a, _, rfl⟩
    linarith [G.blockProb_le_one a.2.2]

/-- Every path success probability is at most `1`. -/
theorem pathSuccessProb_le_one {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) : pathSuccessProb G p ≤ 1 := by
  rw [pathSuccessProb_def]
  induction p.walk.arrows with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 : 0 ≤ 1 - G.blockProb a.2.2 := by linarith [G.blockProb_le_one a.2.2]
    have h2 : 1 - G.blockProb a.2.2 ≤ 1 := by linarith [G.blockProb_nonneg a.2.2]
    have h3 : 0 ≤ (l.map fun b ↦ 1 - G.blockProb b.2.2).prod :=
      List.prod_nonneg fun x hx ↦ by
        rcases List.mem_map.1 hx with ⟨b, _, rfl⟩
        linarith [G.blockProb_le_one b.2.2]
    nlinarith

/-- When all link blockage probabilities vanish, every path has success probability `1`. -/
theorem pathSuccessProb_eq_one_of_zero_blockProb {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (h0 : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = 0) (p : SimplePath Q) :
    pathSuccessProb G p = 1 := by
  rw [pathSuccessProb_def]
  have hrep : (p.walk.arrows.map fun a ↦ 1 - G.blockProb a.2.2) =
      List.replicate p.walk.arrows.length (1 : ℝ) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [h0]
  rw [hrep, List.prod_replicate, one_pow]

/-- When all link blockage probabilities equal `q`, a path of length `L` has success
probability `(1 - q) ^ L`. -/
theorem pathSuccessProb_eq_pow_of_const_blockProb {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) {q : ℝ} (hq : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = q)
    (p : SimplePath Q) : pathSuccessProb G p = (1 - q) ^ p.walk.length := by
  rw [pathSuccessProb_def, ← ArrowWalk.length_arrows]
  have hrep : (p.walk.arrows.map fun a ↦ 1 - G.blockProb a.2.2) =
      List.replicate p.walk.arrows.length (1 - q) := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [hq]
  rw [hrep, List.prod_replicate]

/-! ### Arrow uniqueness at each node along a simple path -/

private theorem map_source_arrows {V : Type*} {Q : V → V → Type u} {s t : V}
    (p : ArrowWalk Q s t) : p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast := by
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    simp only [ArrowWalk.arrows_cons, List.map_append, ih, List.map_singleton]
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    have hne : @ArrowWalk.vertices _ Q _ _ p ≠ [] := by
      rw [@ArrowWalk.vertices_eq_cons_map_target_arrows _ Q]
      exact List.cons_ne_nil _ _
    have hlast : (@ArrowWalk.vertices _ Q _ _ p).getLast hne = y :=
      Option.some.inj (by
        rw [← List.getLast?_eq_some_getLast hne]
        exact @ArrowWalk.vertices_getLast? _ Q _ _ p)
    conv_rhs => rw [← List.dropLast_append_getLast hne, hlast]

private theorem list_filter_eq_singleton_of_nodup_map {α β : Type*} [DecidableEq β]
    {l : List α} {f : α → β} (hnodup : (l.map f).Nodup) {a : α} (ha : a ∈ l) :
    l.filter (fun b ↦ decide (f b = f a)) = [a] := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases List.mem_cons.1 ha with rfl | hmem
    · simp only [List.filter_cons, decide_true, ↓reduceIte, List.cons.injEq, true_and]
      rw [List.filter_eq_nil_iff]
      intro b hb hfb
      exact hnodup.1 (List.mem_map.2 ⟨b, hb, of_decide_eq_true hfb⟩)
    · have hne : f x ≠ f a := fun heq ↦ hnodup.1 (heq ▸ List.mem_map.2 ⟨a, hmem, rfl⟩)
      simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
      exact ih hnodup.2 hmem

private theorem list_filter_eq_nil_of_notMem_map {α β : Type*} [DecidableEq β]
    {l : List α} {f : α → β} {y : β} (hy : y ∉ l.map f) :
    l.filter (fun b ↦ decide (f b = y)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro b hb hfb
  exact hy (List.mem_map.2 ⟨b, hb, of_decide_eq_true hfb⟩)

/-- Transmit activation coefficient `f^p_{p.nx(i), i} = C_p / ℓ_{p.nx(i), i}` if node `i`
transmits on path `p`, and `0` otherwise. -/
@[expose] noncomputable def txCoeff {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q) : ℝ :=
  ((p.walk.arrows.filter fun a ↦ decide (a.1 = i)).map
    fun a ↦ pathCap G p / G.cap a.2.2).sum

/-- Receive activation coefficient `f^p_{i, p.pr(i)} = C_p / ℓ_{i, p.pr(i)}` if node `i`
receives on path `p`, and `0` otherwise. -/
@[expose] noncomputable def rxCoeff {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q) : ℝ :=
  ((p.walk.arrows.filter fun a ↦ decide (a.2.1 = i)).map
    fun a ↦ pathCap G p / G.cap a.2.2).sum

/-- Definitional formula for `txCoeff`. -/
theorem txCoeff_def {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q) :
    txCoeff G i p = ((p.walk.arrows.filter fun a ↦ decide (a.1 = i)).map
      fun a ↦ pathCap G p / G.cap a.2.2).sum := rfl

/-- Definitional formula for `rxCoeff`. -/
theorem rxCoeff_def {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q) :
    rxCoeff G i p = ((p.walk.arrows.filter fun a ↦ decide (a.2.1 = i)).map
      fun a ↦ pathCap G p / G.cap a.2.2).sum := rfl

/-- Evaluation of `txCoeff` at the source endpoint of an arrow along `p`. -/
theorem txCoeff_eq_ratio_of_mem_arrows {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) {i j : Fin (N + 2)} {e : Q i j}
    (he : (⟨i, j, e⟩ : Edge Q) ∈ p.walk.arrows) :
    txCoeff G i p = pathCap G p / G.cap e := by
  have hnodup : (p.walk.arrows.map fun a ↦ a.1).Nodup := by
    rw [map_source_arrows]
    exact ((ArrowWalk.isPath_def p.walk).1 p.isPath).sublist (List.dropLast_sublist _)
  rw [txCoeff_def, list_filter_eq_singleton_of_nodup_map hnodup he]
  simp

/-- Evaluation of `rxCoeff` at the target endpoint of an arrow along `p`. -/
theorem rxCoeff_eq_ratio_of_mem_arrows {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) {i j : Fin (N + 2)} {e : Q i j}
    (he : (⟨i, j, e⟩ : Edge Q) ∈ p.walk.arrows) :
    rxCoeff G j p = pathCap G p / G.cap e := by
  have hnodup : (p.walk.arrows.map fun a ↦ a.2.1).Nodup := by
    rw [ArrowWalk.map_target_arrows]
    exact ((ArrowWalk.isPath_def p.walk).1 p.isPath).sublist (List.tail_sublist _)
  rw [rxCoeff_def, list_filter_eq_singleton_of_nodup_map hnodup he]
  simp

/-- `txCoeff` vanishes when `i` is not the source of any arrow on `p`. -/
theorem txCoeff_eq_zero_of_forall_source_ne {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q)
    (hi : ∀ a ∈ p.walk.arrows, a.1 ≠ i) : txCoeff G i p = 0 := by
  rw [txCoeff_def, list_filter_eq_nil_of_notMem_map]
  · simp
  · intro h
    rcases List.mem_map.1 h with ⟨a, ha, rfl⟩
    exact hi a ha rfl

/-- `rxCoeff` vanishes when `i` is not the target of any arrow on `p`. -/
theorem rxCoeff_eq_zero_of_forall_target_ne {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q)
    (hi : ∀ a ∈ p.walk.arrows, a.2.1 ≠ i) : rxCoeff G i p = 0 := by
  rw [rxCoeff_def, list_filter_eq_nil_of_notMem_map]
  · simp
  · intro h
    rcases List.mem_map.1 h with ⟨a, ha, rfl⟩
    exact hi a ha rfl

/-- Transmit activation coefficients are nonnegative. -/
theorem txCoeff_nonneg {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q) : 0 ≤ txCoeff G i p := by
  rw [txCoeff_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.1 hx with ⟨a, _, rfl⟩
    exact div_nonneg (pathCap_pos G p).le (G.cap_pos a.2.2).le

/-- Receive activation coefficients are nonnegative. -/
theorem rxCoeff_nonneg {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q) : 0 ≤ rxCoeff G i p := by
  rw [rxCoeff_def]
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.1 hx with ⟨a, _, rfl⟩
    exact div_nonneg (pathCap_pos G p).le (G.cap_pos a.2.2).le

/-- Transmit activation coefficients lie in `[0, 1]`. -/
theorem txCoeff_le_one {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q) : txCoeff G i p ≤ 1 := by
  by_cases h : ∃ a ∈ p.walk.arrows, a.1 = i
  · rcases h with ⟨⟨u, v, e⟩, ha, rfl⟩
    rw [txCoeff_eq_ratio_of_mem_arrows G p ha]
    exact (div_le_one (G.cap_pos e)).2 (pathCap_le_cap G p ha)
  · push Not at h
    rw [txCoeff_eq_zero_of_forall_source_ne G i p h]
    exact zero_le_one

/-- Receive activation coefficients lie in `[0, 1]`. -/
theorem rxCoeff_le_one {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (i : Fin (N + 2)) (p : SimplePath Q) : rxCoeff G i p ≤ 1 := by
  by_cases h : ∃ a ∈ p.walk.arrows, a.2.1 = i
  · rcases h with ⟨⟨u, v, e⟩, ha, rfl⟩
    rw [rxCoeff_eq_ratio_of_mem_arrows G p ha]
    exact (div_le_one (G.cap_pos e)).2 (pathCap_le_cap G p ha)
  · push Not at h
    rw [rxCoeff_eq_zero_of_forall_target_ne G i p h]
    exact zero_le_one

/-- Every simple path contains an outgoing arrow from `sourceNode N`. -/
theorem exists_arrow_from_source {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (p : SimplePath Q) : ∃ (j : Fin (N + 2)) (e : Q (sourceNode N) j),
      (⟨sourceNode N, j, e⟩ : Edge Q) ∈ p.walk.arrows := by
  have hmem : sourceNode N ∈ p.walk.vertices.dropLast := by
    have hhead : p.walk.vertices.head? = some (sourceNode N) :=
      @Quiver.Path.vertices_head? _ ⟨Q⟩ _ _ p.walk
    have hlen : 1 < p.walk.vertices.length := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map]
      have hpos : 0 < p.walk.arrows.length := List.length_pos_of_ne_nil p.arrows_ne_nil
      omega
    cases hv : p.walk.vertices with
    | nil => simp [hv] at hhead
    | cons a l =>
      rw [hv] at hhead hlen
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      cases l with
      | nil => simp at hlen
      | cons b l' => simp
  rw [← map_source_arrows] at hmem
  rcases List.mem_map.1 hmem with ⟨⟨u, j, e⟩, ha, hu⟩
  dsimp only at hu
  subst hu
  exact ⟨j, e, ha⟩

/-- Every simple path contains an incoming arrow into `destNode N`. -/
theorem exists_arrow_to_dest {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (p : SimplePath Q) : ∃ (i : Fin (N + 2)) (e : Q i (destNode N)),
      (⟨i, destNode N, e⟩ : Edge Q) ∈ p.walk.arrows := by
  have hmem : destNode N ∈ p.walk.vertices.tail := by
    have hlast : p.walk.vertices.getLast? = some (destNode N) := p.walk.vertices_getLast?
    have hlen : 1 < p.walk.vertices.length := by
      rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map]
      have hpos : 0 < p.walk.arrows.length := List.length_pos_of_ne_nil p.arrows_ne_nil
      omega
    cases hv : p.walk.vertices with
    | nil => simp [hv] at hlast
    | cons a l =>
      rw [hv] at hlast hlen
      cases l with
      | nil => simp at hlen
      | cons b l' =>
        simp only [List.tail_cons]
        have hget : (b :: l').getLast? = some (destNode N) := by simpa using hlast
        exact List.mem_of_getLast? hget
  rw [← ArrowWalk.map_target_arrows] at hmem
  rcases List.mem_map.1 hmem with ⟨⟨i, v, e⟩, ha, hv⟩
  dsimp only at hv
  subst hv
  exact ⟨i, e, ha⟩

/-- Every simple path has strictly positive transmit coefficient at `sourceNode N`. -/
theorem txCoeff_source_pos {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) : 0 < txCoeff G (sourceNode N) p := by
  obtain ⟨j, e, he⟩ := exists_arrow_from_source p
  rw [txCoeff_eq_ratio_of_mem_arrows G p he]
  exact div_pos (pathCap_pos G p) (G.cap_pos e)

/-- Every simple path has strictly positive receive coefficient at `destNode N`. -/
theorem rxCoeff_dest_pos {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) (p : SimplePath Q) : 0 < rxCoeff G (destNode N) p := by
  obtain ⟨i, e, he⟩ := exists_arrow_to_dest p
  rw [rxCoeff_eq_ratio_of_mem_arrows G p he]
  exact div_pos (pathCap_pos G p) (G.cap_pos e)

/-- Under constant link capacities, the source transmit coefficient is `1` on every path. -/
theorem txCoeff_source_eq_one_of_const_cap {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) {m : ℝ} (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) (p : SimplePath Q) :
    txCoeff G (sourceNode N) p = 1 := by
  obtain ⟨j, e, he⟩ := exists_arrow_from_source p
  rw [txCoeff_eq_ratio_of_mem_arrows G p he, pathCap_eq_const G hm, hm]
  have hm_pos : 0 < m := hm e ▸ G.cap_pos e
  exact div_self hm_pos.ne'

/-- Under constant link capacities, the destination receive coefficient is `1` on every path. -/
theorem rxCoeff_dest_eq_one_of_const_cap {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u}
    (G : FD121Network Q) {m : ℝ} (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) (p : SimplePath Q) :
    rxCoeff G (destNode N) p = 1 := by
  obtain ⟨i, e, he⟩ := exists_arrow_to_dest p
  rw [rxCoeff_eq_ratio_of_mem_arrows G p he, pathCap_eq_const G hm, hm]
  have hm_pos : 0 < m := hm e ▸ G.cap_pos e
  exact div_self hm_pos.ne'

/-! ### LP P1 feasibility, objectives (1), (3), (4), and optimality -/

section Schedules

variable {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type u} [∀ u v, Finite (Q u v)]

/-- LP P1 constraints `(P1a)`, `(P1b)`, `(P1c)` from Eq. (1). -/
@[expose] def IsFeasibleSchedule (G : FD121Network Q) (x : SimplePath Q → ℝ) : Prop :=
  (∀ p : SimplePath Q, 0 ≤ x p) ∧
  (∀ i : Fin (N + 2), i ≠ destNode N → ∑ p : SimplePath Q, x p * txCoeff G i p ≤ 1) ∧
  (∀ i : Fin (N + 2), i ≠ sourceNode N → ∑ p : SimplePath Q, x p * rxCoeff G i p ≤ 1)

/-- Characterization of `IsFeasibleSchedule`. -/
theorem isFeasibleSchedule_iff (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    IsFeasibleSchedule G x ↔
      (∀ p : SimplePath Q, 0 ≤ x p) ∧
      (∀ i : Fin (N + 2), i ≠ destNode N → ∑ p : SimplePath Q, x p * txCoeff G i p ≤ 1) ∧
      (∀ i : Fin (N + 2), i ≠ sourceNode N → ∑ p : SimplePath Q, x p * rxCoeff G i p ≤ 1) :=
  Iff.rfl

/-- The identically zero schedule is always feasible. -/
theorem isFeasibleSchedule_zero (G : FD121Network Q) :
    IsFeasibleSchedule G (0 : SimplePath Q → ℝ) := by
  refine ⟨fun _ ↦ le_rfl, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp

/-- Under constant link capacities, LP P1 feasibility reduces to nonnegativity and total
activation time at most `1`. -/
theorem isFeasibleSchedule_iff_sum_le_one_of_const_cap (G : FD121Network Q) {m : ℝ}
    (hm : ∀ ⦃u v⦄ (e : Q u v), G.cap e = m) (x : SimplePath Q → ℝ) :
    IsFeasibleSchedule G x ↔ (∀ p, 0 ≤ x p) ∧ ∑ p : SimplePath Q, x p ≤ 1 := by
  constructor
  · rintro ⟨hnn, htx, _⟩
    refine ⟨hnn, ?_⟩
    have h0 := htx (sourceNode N) (sourceNode_ne_destNode N)
    simpa [txCoeff_source_eq_one_of_const_cap G hm] using h0
  · rintro ⟨hnn, hsum⟩
    refine ⟨hnn, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
    · calc
        ∑ p : SimplePath Q, x p * txCoeff G i p
            ≤ ∑ p : SimplePath Q, x p * 1 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (txCoeff_le_one G i p) (hnn p)
        _ = ∑ p : SimplePath Q, x p := by simp
        _ ≤ 1 := hsum
    · calc
        ∑ p : SimplePath Q, x p * rxCoeff G i p
            ≤ ∑ p : SimplePath Q, x p * 1 := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (rxCoeff_le_one G i p) (hnn p)
        _ = ∑ p : SimplePath Q, x p := by simp
        _ ≤ 1 := hsum

/-- Coordinate bound implied by source transmit feasibility in LP P1. -/
theorem coord_le_inv_txCoeff_source {G : FD121Network Q} {x : SimplePath Q → ℝ}
    (hx : IsFeasibleSchedule G x) (p : SimplePath Q) :
    x p ≤ (txCoeff G (sourceNode N) p)⁻¹ := by
  have hpos : 0 < txCoeff G (sourceNode N) p := txCoeff_source_pos G p
  have hsingle : x p * txCoeff G (sourceNode N) p ≤
      ∑ q : SimplePath Q, x q * txCoeff G (sourceNode N) q :=
    Finset.single_le_sum (fun q _ ↦ mul_nonneg (hx.1 q) (txCoeff_nonneg G _ q)) (Finset.mem_univ p)
  have hle1 : x p * txCoeff G (sourceNode N) p ≤ 1 :=
    hsingle.trans (hx.2.1 (sourceNode N) (sourceNode_ne_destNode N))
  have h := (le_inv_mul_iff₀ hpos).2 (by simpa [mul_comm] using hle1)
  simpa only [mul_one] using h

/-- Active paths `S = {p ∈ P : x_p > 0}` under schedule `x`. -/
@[expose] noncomputable def activePaths (x : SimplePath Q → ℝ) : Finset (SimplePath Q) :=
  @Finset.filter (SimplePath Q) (fun p ↦ 0 < x p) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_activePaths {x : SimplePath Q → ℝ} {p : SimplePath Q} :
    p ∈ activePaths x ↔ 0 < x p := by
  simp [activePaths]

/-- A schedule activates only edge-disjoint paths when any two distinct active paths share no
directed link. -/
@[expose] def IsEdgeDisjointSchedule (x : SimplePath Q → ℝ) : Prop :=
  ∀ p ∈ activePaths x, ∀ q ∈ activePaths x, p ≠ q → p.walk.arrows.Disjoint q.walk.arrows

/-- Pointwise characterization of edge-disjoint active paths. -/
theorem isEdgeDisjointSchedule_iff (x : SimplePath Q → ℝ) :
    IsEdgeDisjointSchedule x ↔
      ∀ p q : SimplePath Q, 0 < x p → 0 < x q → p ≠ q → p.walk.arrows.Disjoint q.walk.arrows := by
  simp only [IsEdgeDisjointSchedule, mem_activePaths]
  exact ⟨fun h p q hp hq ↦ h p hp q hq, fun h p hp q hq ↦ h p q hp hq⟩

/-- Objective of LP P1 (approximate capacity, Eq. 1): `∑_{p ∈ P} x_p C_p`. -/
@[expose] noncomputable def approxCapObj (G : FD121Network Q) (x : SimplePath Q → ℝ) : ℝ :=
  ∑ p : SimplePath Q, x p * pathCap G p

/-- Definitional formula for `approxCapObj`. -/
theorem approxCapObj_def (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    approxCapObj G x = ∑ p : SimplePath Q, x p * pathCap G p := rfl

/-- Objective for the optimal average packet rate (Eq. 5): `∑_{p ∈ P} x_p C_p S_p`. -/
@[expose] noncomputable def avgRateObj (G : FD121Network Q) (x : SimplePath Q → ℝ) : ℝ :=
  ∑ p : SimplePath Q, x p * pathCap G p * pathSuccessProb G p

/-- Definitional formula for `avgRateObj`. -/
theorem avgRateObj_def (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    avgRateObj G x = ∑ p : SimplePath Q, x p * pathCap G p * pathSuccessProb G p := rfl

/-- Packet rate surviving when the set `a` of directed links is blocked. -/
@[expose] noncomputable def unblockedRate (G : FD121Network Q) (a : Finset (Edge Q))
    (x : SimplePath Q → ℝ) : ℝ :=
  ∑ p : SimplePath Q,
    @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _) (x p * pathCap G p) 0

/-- Definitional formula for `unblockedRate`. -/
theorem unblockedRate_def (G : FD121Network Q) (a : Finset (Edge Q)) (x : SimplePath Q → ℝ) :
    unblockedRate G a x =
      ∑ p : SimplePath Q,
        @ite ℝ (∀ e ∈ p.walk.arrows, e ∉ a) (Classical.propDecidable _) (x p * pathCap G p) 0 := rfl

@[simp]
theorem unblockedRate_empty (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    unblockedRate G ∅ x = approxCapObj G x := by
  rw [unblockedRate_def, approxCapObj_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact ite_eq_left (fun _ _ ↦ Finset.notMem_empty _)

/-- Survival rate under a failure pattern is nonnegative when `x` is nonnegative. -/
theorem unblockedRate_nonneg (G : FD121Network Q) (a : Finset (Edge Q)) {x : SimplePath Q → ℝ}
    (hx : ∀ p, 0 ≤ x p) : 0 ≤ unblockedRate G a x := by
  rw [unblockedRate_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hx p) (pathCap_pos G p).le
  · exact le_rfl

/-- Collection `B` of all `k`-link failure patterns in `E`. -/
@[expose] noncomputable def failurePatterns (Q : Fin (N + 2) → Fin (N + 2) → Type u)
    [∀ u v, Finite (Q u v)] (k : ℕ) : Finset (Finset (Edge Q)) :=
  (@Finset.univ (Edge Q) (Fintype.ofFinite (Edge Q))).powersetCard k

@[simp]
theorem mem_failurePatterns {k : ℕ} {a : Finset (Edge Q)} :
    a ∈ failurePatterns Q k ↔ a.card = k := by
  rw [failurePatterns, Finset.mem_powersetCard]
  exact and_iff_right (@Finset.subset_univ _ (Fintype.ofFinite (Edge Q)) a)

/-- `failurePatterns Q k` is nonempty whenever `k ≤ Nat.card (Edge Q)`. -/
theorem failurePatterns_nonempty {k : ℕ} (hk : k ≤ Nat.card (Edge Q)) :
    (failurePatterns Q k).Nonempty := by
  let inst := Fintype.ofFinite (Edge Q)
  obtain ⟨s, -, hs⟩ := @Finset.exists_subset_card_eq (Edge Q)
    (@Finset.univ (Edge Q) inst) k
    (by
      rw [Finset.card_univ, ← @Nat.card_eq_fintype_card (Edge Q) inst]
      exact hk)
  exact ⟨s, mem_failurePatterns.2 hs⟩

/-- Worst-case packet rate objective (Eq. 4) under `k` link failures. When `k ≤ |E|`, this is the
minimum of `unblockedRate G a x` over all `k`-link failure patterns `a ∈ B`. -/
@[expose] noncomputable def worstCaseRateObj (G : FD121Network Q) (k : ℕ)
    (x : SimplePath Q → ℝ) : ℝ :=
  if h : (failurePatterns Q k).Nonempty then
    (failurePatterns Q k).inf' h fun a ↦ unblockedRate G a x
  else 0

/-- Definitional formula for `worstCaseRateObj`. -/
theorem worstCaseRateObj_def (G : FD121Network Q) (k : ℕ) (x : SimplePath Q → ℝ) :
    worstCaseRateObj G k x =
      if h : (failurePatterns Q k).Nonempty then
        (failurePatterns Q k).inf' h fun a ↦ unblockedRate G a x
      else 0 := rfl

/-- Upper bound on `worstCaseRateObj G k x` by any single `k`-link failure pattern `a`. -/
theorem worstCaseRateObj_le {G : FD121Network Q} {k : ℕ} {x : SimplePath Q → ℝ}
    {a : Finset (Edge Q)} (ha : a.card = k) :
    worstCaseRateObj G k x ≤ unblockedRate G a x := by
  have hmem : a ∈ failurePatterns Q k := mem_failurePatterns.2 ha
  have hne : (failurePatterns Q k).Nonempty := ⟨a, hmem⟩
  rw [worstCaseRateObj_def, dite_eq_left hne]
  exact Finset.inf'_le (f := fun b ↦ unblockedRate G b x) hmem

/-- Characterization of lower bounds on `worstCaseRateObj G k x` when `k ≤ |E|`. -/
theorem le_worstCaseRateObj_iff {G : FD121Network Q} {k : ℕ} (hk : k ≤ Nat.card (Edge Q))
    {x : SimplePath Q → ℝ} {t : ℝ} :
    t ≤ worstCaseRateObj G k x ↔ ∀ a : Finset (Edge Q), a.card = k → t ≤ unblockedRate G a x := by
  have hne : (failurePatterns Q k).Nonempty := failurePatterns_nonempty hk
  rw [worstCaseRateObj_def, dite_eq_left hne, Finset.le_inf'_iff]
  constructor
  · intro h a ha
    exact h a (mem_failurePatterns.2 ha)
  · intro h a ha
    exact h a (mem_failurePatterns.1 ha)

/-- The worst-case packet rate objective is nonnegative for nonnegative schedules. -/
theorem worstCaseRateObj_nonneg (G : FD121Network Q) (k : ℕ) {x : SimplePath Q → ℝ}
    (hx : ∀ p, 0 ≤ x p) : 0 ≤ worstCaseRateObj G k x := by
  rw [worstCaseRateObj_def]
  by_cases hne : (failurePatterns Q k).Nonempty
  · rw [dite_eq_left hne, Finset.le_inf'_iff]
    intro a _
    exact unblockedRate_nonneg G a hx
  · rw [dite_eq_right hne]

/-- Remark 2 (average case): when there are no packet losses (`p_{j,i} = 0`), the average packet
rate coincides with the approximate capacity objective of LP P1. -/
theorem avgRateObj_eq_approxCapObj_of_zero_blockProb (G : FD121Network Q)
    (h0 : ∀ ⦃u v⦄ (e : Q u v), G.blockProb e = 0) (x : SimplePath Q → ℝ) :
    avgRateObj G x = approxCapObj G x := by
  simp [avgRateObj_def, approxCapObj_def, pathSuccessProb_eq_one_of_zero_blockProb G h0]

/-- Remark 2 (worst case): with `k = 0` link failures, the worst-case packet rate coincides with
the approximate capacity objective of LP P1. -/
theorem worstCaseRateObj_zero_eq_approxCapObj (G : FD121Network Q) (x : SimplePath Q → ℝ) :
    worstCaseRateObj G 0 x = approxCapObj G x := by
  have hfp : failurePatterns Q 0 = {∅} := by
    ext a
    simp [mem_failurePatterns]
  have hne : (failurePatterns Q 0).Nonempty := by simp [hfp]
  rw [worstCaseRateObj_def, dite_eq_left hne]
  simp [hfp]

/-- `x` achieves the optimal approximate capacity in LP P1 (Eq. 1). -/
@[expose] def IsOptimalApproxCap (G : FD121Network Q) (x : SimplePath Q → ℝ) : Prop :=
  IsFeasibleSchedule G x ∧ ∀ y, IsFeasibleSchedule G y → approxCapObj G y ≤ approxCapObj G x

/-- `x` achieves the optimal average packet rate (Eq. 5). -/
@[expose] def IsOptimalAvgRate (G : FD121Network Q) (x : SimplePath Q → ℝ) : Prop :=
  IsFeasibleSchedule G x ∧ ∀ y, IsFeasibleSchedule G y → avgRateObj G y ≤ avgRateObj G x

/-- `x` achieves the optimal worst-case packet rate for `k` link failures (Eq. 4). -/
@[expose] def IsOptimalWorstCaseRate (G : FD121Network Q) (k : ℕ) (x : SimplePath Q → ℝ) : Prop :=
  IsFeasibleSchedule G x ∧
    ∀ y, IsFeasibleSchedule G y → worstCaseRateObj G k y ≤ worstCaseRateObj G k x

end Schedules

end Papers.arxiv_2211_09307
