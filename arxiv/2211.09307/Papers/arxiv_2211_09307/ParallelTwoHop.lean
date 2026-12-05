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
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2211_09307.Defs
public import Papers.arxiv_2211_09307.LPProperties

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Two-Hop Networks and Water-Filling Optimality

General $N$-relay parallel two-hop `FD121Network` infrastructure for `arXiv:2211.09307v1`
(Sections II.A and III): simple-path criterion via strict vertex ranking, canonical two-hop
path equivalence `Fin N`, LP P1 feasibility reduction, approximate capacity and average rate
evaluations, single-path linear optimality, and exact water-filling optimality for worst-case
link failures.

## Main declarations

- `Papers.arxiv_2211_09307.arrowWalk_isPath_of_lt`: simple-path criterion from strict vertex
  ranking.
- `Papers.arxiv_2211_09307.ParallelTwoHopEdge`, `Papers.arxiv_2211_09307.parallelTwoHopPath`,
  `Papers.arxiv_2211_09307.parallelTwoHopSimplePathEquiv`: `N`-relay parallel two-hop quiver,
  canonical two-hop paths, and bijection `SimplePath (ParallelTwoHopEdge N) ≃ Fin N`.
- `Papers.arxiv_2211_09307.parallelTwoHopNet`,
  `Papers.arxiv_2211_09307.parallelTwoHop_isFeasibleSchedule_iff`: parametric `FD121Network`
  and LP P1 feasibility reduction.
- `Papers.arxiv_2211_09307.parallelTwoHop_worstCaseRateObj_of_uniform_subset`,
  `Papers.arxiv_2211_09307.parallelTwoHop_isOptimalWorstCaseRate_subset`,
  `Papers.arxiv_2211_09307.sqParallel_isOptimal`: exact worst-case curve on uniform-rate subsets
  and inverse-capacity water-filling optimality.

## Source correspondence

Compiled source `bare_jrnl_new_sample4.tex` (`arXiv:2211.09307v1`):
- `bare_jrnl_new_sample4.tex:249-295` (reusable parallel two-hop framework supporting Example 2
  and Remark 4): `ParallelTwoHopEdge`, `parallelTwoHopSimplePathEquiv`, `parallelTwoHopNet`,
  `parallelTwoHop_isFeasibleSchedule_iff`, `parallelTwoHop_isOptimalWorstCaseRate_subset`,
  `sqParallel_isOptimal`.

## Formalization Notes

None in this module (source discrepancies are logged in `README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2211_09307

open scoped BigOperators Papers.arxiv_2211_09307
open TauCeti

/-- Any walk in a strictly ranked quiver has distinct vertices and is therefore a simple path. -/
theorem arrowWalk_isPath_of_lt {N : ℕ} {Q : Fin (N + 2) → Fin (N + 2) → Type}
    (rank : Fin (N + 2) → ℕ) (hrank : ∀ {u v}, Q u v → rank u < rank v)
    {s t : Fin (N + 2)} (w : ArrowWalk Q s t) : w.IsPath := by
  rw [ArrowWalk.isPath_def]
  have hchain : w.vertices.IsChain fun u v ↦ rank u < rank v :=
    w.isChain_vertices.imp fun _ _ ⟨e⟩ ↦ hrank e
  exact hchain.pairwise.imp fun {a b} (h : rank a < rank b) (heq : a = b) ↦
    ne_of_lt h (congrArg rank heq)

/-! ### General N-relay parallel two-hop networks -/

/-- Relay vertex `i + 1` in `Fin (N + 2)` for `i : Fin N`. -/
@[expose] def relayNode {N : ℕ} (i : Fin N) : Fin (N + 2) := i.castSucc.succ

/-- Definitional formula for `relayNode`. -/
theorem relayNode_def {N : ℕ} (i : Fin N) : relayNode i = i.castSucc.succ := rfl

/-- Underlying natural-number index of `relayNode i` is `i.val + 1`. -/
@[simp]
theorem relayNode_val {N : ℕ} (i : Fin N) : (relayNode i).val = i.val + 1 := rfl

/-- Relay nodes are distinct from the source node. -/
theorem relayNode_ne_source {N : ℕ} (i : Fin N) : relayNode i ≠ sourceNode N := by
  intro h; have hv := congrArg Fin.val h; simp at hv

/-- Relay nodes are distinct from the destination node. -/
theorem relayNode_ne_dest {N : ℕ} (i : Fin N) : relayNode i ≠ destNode N := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

/-- The relay-node embedding `Fin N → Fin (N + 2)` is injective. -/
theorem relayNode_injective {N : ℕ} : Function.Injective (relayNode (N := N)) :=
  fun _ _ h ↦ Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

/-- Arrow family of an `N`-relay parallel two-hop network `0 → i + 1 → N + 1`. -/
inductive ParallelTwoHopEdge (N : ℕ) : Fin (N + 2) → Fin (N + 2) → Type where
  /-- First-hop link from source `0` to relay `i + 1`. -/
  | fromSource (i : Fin N) : ParallelTwoHopEdge N (sourceNode N) (relayNode i)
  /-- Second-hop link from relay `i + 1` to destination `N + 1`. -/
  | toDest (i : Fin N) : ParallelTwoHopEdge N (relayNode i) (destNode N)

private theorem pth_allEq_aux {N : ℕ} {u v u' v' : Fin (N + 2)}
    (a : ParallelTwoHopEdge N u v) (b : ParallelTwoHopEdge N u' v')
    (hu : u = u') (hv : v = v') : HEq a b := by
  cases a with
  | fromSource i => cases b with
    | fromSource j => obtain rfl := relayNode_injective hv; rfl
    | toDest j => exact absurd hu (relayNode_ne_source j).symm
  | toDest i => cases b with
    | fromSource j => exact absurd hu (relayNode_ne_source i)
    | toDest j => obtain rfl := relayNode_injective hu; rfl

/-- Each ordered vertex pair has at most one edge in `ParallelTwoHopEdge N`. -/
scoped instance instSubsingletonParallelTwoHopEdge {N : ℕ} (u v : Fin (N + 2)) :
    Subsingleton (ParallelTwoHopEdge N u v) where
  allEq a b := eq_of_heq (pth_allEq_aux a b rfl rfl)

/-- Finiteness of each edge set in `ParallelTwoHopEdge N`. -/
scoped instance instFiniteParallelTwoHopEdge {N : ℕ} (u v : Fin (N + 2)) :
    Finite (ParallelTwoHopEdge N u v) := Finite.of_subsingleton

/-- Canonical two-hop simple path `0 → i + 1 → N + 1` through relay `i`. -/
@[expose] def parallelTwoHopPath {N : ℕ} (i : Fin N) : SimplePath (ParallelTwoHopEdge N) where
  walk := ((ArrowWalk.nil (sourceNode N)).cons (.fromSource i)).cons (.toDest i)
  isPath := arrowWalk_isPath_of_lt Fin.val (fun e ↦ by cases e <;> simp) _

/-- Definitional formula for the walk of `parallelTwoHopPath`. -/
theorem parallelTwoHopPath_walk {N : ℕ} (i : Fin N) :
    (parallelTwoHopPath i).walk =
      ((ArrowWalk.nil (sourceNode N)).cons (.fromSource i)).cons (.toDest i) := rfl

/-- Arrows traversed by `parallelTwoHopPath i`. -/
@[simp]
theorem parallelTwoHopPath_arrows {N : ℕ} (i : Fin N) :
    (parallelTwoHopPath i).walk.arrows =
      [⟨sourceNode N, relayNode i, .fromSource i⟩, ⟨relayNode i, destNode N, .toDest i⟩] := by
  simp [parallelTwoHopPath_walk]

/-- `parallelTwoHopPath` is injective in the relay index. -/
theorem parallelTwoHopPath_injective {N : ℕ} :
    Function.Injective (parallelTwoHopPath (N := N)) := by
  intro i j h
  have hv := congrArg (fun p : SimplePath (ParallelTwoHopEdge N) ↦ p.walk.vertices) h
  simp only [parallelTwoHopPath_walk, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
    List.concat_eq_append, List.cons_append, List.nil_append, List.cons.injEq, and_true,
    true_and] at hv
  exact relayNode_injective hv

private theorem parallelTwoHop_walk_spec {N : ℕ} {v : Fin (N + 2)}
    (w : ArrowWalk (ParallelTwoHopEdge N) (sourceNode N) v) :
    (v = sourceNode N → w.vertices = [sourceNode N]) ∧
    (∀ i : Fin N, v = relayNode i → w.vertices = [sourceNode N, relayNode i]) ∧
    (v = destNode N → ∃ i : Fin N, w.vertices = [sourceNode N, relayNode i, destNode N]) := by
  induction w with
  | nil => exact ⟨fun _ ↦ rfl, fun i h ↦ absurd h.symm (relayNode_ne_source i),
      fun h ↦ absurd h (sourceNode_ne_destNode N)⟩
  | cons p e ih => cases e with
    | fromSource j =>
      refine ⟨fun h ↦ absurd h (relayNode_ne_source j), fun i hi ↦ ?_,
        fun h ↦ absurd h (relayNode_ne_dest j)⟩
      obtain rfl := relayNode_injective hi; rw [ArrowWalk.vertices_cons, ih.1 rfl]; rfl
    | toDest j =>
      refine ⟨fun h ↦ absurd h.symm (sourceNode_ne_destNode N),
        fun i h ↦ absurd h.symm (relayNode_ne_dest i), fun _ ↦ ⟨j, ?_⟩⟩
      rw [ArrowWalk.vertices_cons, ih.2.1 j rfl]; rfl

private def parallelTwoHopWalkToFin {N : ℕ} :
    ∀ {v : Fin (N + 2)}, ArrowWalk (ParallelTwoHopEdge N) (sourceNode N) v →
      v = destNode N → Fin N
  | _, .nil _, h => absurd h (sourceNode_ne_destNode N)
  | _, .cons _ (.fromSource i), h => absurd h (relayNode_ne_dest i)
  | _, .cons _ (.toDest i), _ => i

private theorem parallelTwoHopPath_surj {N : ℕ} (p : SimplePath (ParallelTwoHopEdge N)) :
    parallelTwoHopPath (parallelTwoHopWalkToFin p.walk rfl) = p := by
  obtain ⟨i, hi⟩ := (parallelTwoHop_walk_spec p.walk).2.2 rfl
  have hp : p = parallelTwoHopPath i := SimplePath.ext (ArrowWalk.vertices_injective (by
    rw [hi, parallelTwoHopPath_walk, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      ArrowWalk.vertices_nil]; rfl))
  subst hp; rfl

/-- Explicit equivalence between simple paths of `ParallelTwoHopEdge N` and `Fin N`. -/
def parallelTwoHopSimplePathEquiv (N : ℕ) : SimplePath (ParallelTwoHopEdge N) ≃ Fin N where
  toFun p := parallelTwoHopWalkToFin p.walk rfl
  invFun i := parallelTwoHopPath i
  left_inv p := parallelTwoHopPath_surj p
  right_inv _ := rfl

/-- Inverse application of `parallelTwoHopSimplePathEquiv` recovers `parallelTwoHopPath`. -/
@[simp]
theorem parallelTwoHopSimplePathEquiv_symm_apply {N : ℕ} (i : Fin N) :
    (parallelTwoHopSimplePathEquiv N).symm i = parallelTwoHopPath i :=
  (parallelTwoHopSimplePathEquiv N).injective
    (((parallelTwoHopSimplePathEquiv N).apply_symm_apply i).trans
      ((parallelTwoHopSimplePathEquiv N).right_inv i).symm)

/-- Forward application of `parallelTwoHopSimplePathEquiv` on `parallelTwoHopPath i` gives `i`. -/
@[simp]
theorem parallelTwoHopSimplePathEquiv_apply {N : ℕ} (i : Fin N) :
    parallelTwoHopSimplePathEquiv N (parallelTwoHopPath i) = i :=
  (parallelTwoHopSimplePathEquiv N).right_inv i

/-- Constructive decidable equality on `SimplePath (ParallelTwoHopEdge N)`. -/
scoped instance instDecidableEqSimplePathParallelTwoHop (N : ℕ) :
    DecidableEq (SimplePath (ParallelTwoHopEdge N)) :=
  fun a b ↦ decidable_of_iff
    (parallelTwoHopSimplePathEquiv N a = parallelTwoHopSimplePathEquiv N b)
    ⟨fun h ↦ (parallelTwoHopSimplePathEquiv N).injective h, congrArg _⟩

private theorem relay_of_ne_endpoints {N : ℕ} {v : Fin (N + 2)}
    (hvs : v ≠ sourceNode N) (hvd : v ≠ destNode N) : ∃ j : Fin N, v = relayNode j :=
  ⟨⟨v.val - 1, by have : v.val ≠ 0 := fun h ↦ hvs (Fin.ext h)
                  have : v.val ≠ N + 1 := fun h ↦ hvd (Fin.ext h); omega⟩,
    Fin.ext (by have : v.val ≠ 0 := fun h ↦ hvs (Fin.ext h); simp; omega)⟩

section ParallelTwoHop

variable {N : ℕ} (cap : Fin N → ℝ) (hcap : ∀ i, 0 < cap i)
  (bp : Fin N → ℝ) (hbp0 : ∀ i, 0 ≤ bp i) (hbp1 : ∀ i, bp i ≤ 1)

/-- Construct an `N`-relay parallel two-hop `FD121Network` where both links on path `i` share
capacity `cap i` and blockage probability `bp i`. -/
@[expose] noncomputable def parallelTwoHopNet : FD121Network (ParallelTwoHopEdge N) where
  cap := fun {_ _} e ↦ match e with | .fromSource i => cap i | .toDest i => cap i
  cap_pos := fun {_ _} e ↦ by cases e <;> exact hcap _
  blockProb := fun {_ _} e ↦ match e with | .fromSource i => bp i | .toDest i => bp i
  blockProb_nonneg := fun {_ _} e ↦ by cases e <;> exact hbp0 _
  blockProb_le_one := fun {_ _} e ↦ by cases e <;> exact hbp1 _

/-- Capacity of first-hop arrow `fromSource i` in `parallelTwoHopNet`. -/
@[simp] theorem parallelTwoHopNet_cap_fromSource (i : Fin N) :
    (parallelTwoHopNet cap hcap bp hbp0 hbp1).cap (.fromSource i) = cap i := rfl

/-- Capacity of second-hop arrow `toDest i` in `parallelTwoHopNet`. -/
@[simp] theorem parallelTwoHopNet_cap_toDest (i : Fin N) :
    (parallelTwoHopNet cap hcap bp hbp0 hbp1).cap (.toDest i) = cap i := rfl

/-- Blockage probability of first-hop arrow `fromSource i` in `parallelTwoHopNet`. -/
@[simp] theorem parallelTwoHopNet_blockProb_fromSource (i : Fin N) :
    (parallelTwoHopNet cap hcap bp hbp0 hbp1).blockProb (.fromSource i) = bp i := rfl

/-- Blockage probability of second-hop arrow `toDest i` in `parallelTwoHopNet`. -/
@[simp] theorem parallelTwoHopNet_blockProb_toDest (i : Fin N) :
    (parallelTwoHopNet cap hcap bp hbp0 hbp1).blockProb (.toDest i) = bp i := rfl

/-- Path capacity on `parallelTwoHopNet` equals `cap i`. -/
@[simp]
theorem parallelTwoHopNet_pathCap (i : Fin N) :
    pathCap (parallelTwoHopNet cap hcap bp hbp0 hbp1) (parallelTwoHopPath i) = cap i := by
  apply le_antisymm
  · exact pathCap_le_cap _ (parallelTwoHopPath i)
      (a := ⟨sourceNode N, relayNode i, .fromSource i⟩) (by simp)
  · rw [le_pathCap_iff]; intro a ha
    simp only [parallelTwoHopPath_arrows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp

/-- Path success probability on `parallelTwoHopNet` equals `(1 - bp i) ^ 2`. -/
@[simp]
theorem parallelTwoHopNet_pathSuccessProb (i : Fin N) :
    pathSuccessProb (parallelTwoHopNet cap hcap bp hbp0 hbp1) (parallelTwoHopPath i) =
      (1 - bp i) ^ 2 := by
  rw [pathSuccessProb_def, parallelTwoHopPath_arrows]; simp [sq]

private theorem parallelTwoHopNet_txCoeff_source (i : Fin N) :
    txCoeff (parallelTwoHopNet cap hcap bp hbp0 hbp1) (sourceNode N)
      (parallelTwoHopPath i) = 1 := by
  rw [txCoeff_eq_ratio_of_mem_arrows _ _ (by simp : (⟨sourceNode N, relayNode i, .fromSource i⟩ :
    Edge (ParallelTwoHopEdge N)) ∈ (parallelTwoHopPath i).walk.arrows),
    parallelTwoHopNet_pathCap, parallelTwoHopNet_cap_fromSource]
  exact div_self (hcap i).ne'

private theorem parallelTwoHopNet_txCoeff_relay (j i : Fin N) :
    txCoeff (parallelTwoHopNet cap hcap bp hbp0 hbp1) (relayNode j)
      (parallelTwoHopPath i) = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, txCoeff_eq_ratio_of_mem_arrows _ _ (by simp : (⟨relayNode j, destNode N,
      .toDest j⟩ : Edge (ParallelTwoHopEdge N)) ∈ (parallelTwoHopPath j).walk.arrows),
      parallelTwoHopNet_pathCap, parallelTwoHopNet_cap_toDest]
    exact div_self (hcap j).ne'
  · rw [ite_eq_right hji]; apply txCoeff_eq_zero_of_forall_source_ne; intro a ha
    simp only [parallelTwoHopPath_arrows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact (relayNode_ne_source j).symm
    · exact fun h ↦ hji (relayNode_injective h.symm)

private theorem parallelTwoHopNet_rxCoeff_relay (j i : Fin N) :
    rxCoeff (parallelTwoHopNet cap hcap bp hbp0 hbp1) (relayNode j)
      (parallelTwoHopPath i) = if j = i then 1 else 0 := by
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, rxCoeff_eq_ratio_of_mem_arrows _ _
      (by simp : (⟨sourceNode N, relayNode j, .fromSource j⟩ :
        Edge (ParallelTwoHopEdge N)) ∈ (parallelTwoHopPath j).walk.arrows),
      parallelTwoHopNet_pathCap, parallelTwoHopNet_cap_fromSource]
    exact div_self (hcap j).ne'
  · rw [ite_eq_right hji]; apply rxCoeff_eq_zero_of_forall_target_ne; intro a ha
    simp only [parallelTwoHopPath_arrows, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact fun h ↦ hji (relayNode_injective h.symm)
    · exact (relayNode_ne_dest j).symm

private theorem parallelTwoHopNet_rxCoeff_dest (i : Fin N) :
    rxCoeff (parallelTwoHopNet cap hcap bp hbp0 hbp1) (destNode N)
      (parallelTwoHopPath i) = 1 := by
  rw [rxCoeff_eq_ratio_of_mem_arrows _ _ (by simp : (⟨relayNode i, destNode N, .toDest i⟩ :
    Edge (ParallelTwoHopEdge N)) ∈ (parallelTwoHopPath i).walk.arrows),
    parallelTwoHopNet_pathCap, parallelTwoHopNet_cap_toDest]
  exact div_self (hcap i).ne'

/-- LP P1 feasibility on `parallelTwoHopNet` reduces to nonnegativity and total sum `≤ 1`. -/
theorem parallelTwoHop_isFeasibleSchedule_iff (x : SimplePath (ParallelTwoHopEdge N) → ℝ) :
    IsFeasibleSchedule (parallelTwoHopNet cap hcap bp hbp0 hbp1) x ↔
      (∀ i : Fin N, 0 ≤ x (parallelTwoHopPath i)) ∧
        ∑ i : Fin N, x (parallelTwoHopPath i) ≤ 1 := by
  let G := parallelTwoHopNet cap hcap bp hbp0 hbp1
  rw [isFeasibleSchedule_iff]
  have heq_sum : ∀ f : SimplePath (ParallelTwoHopEdge N) → ℝ,
      (∑ p, f p) = ∑ i : Fin N, f (parallelTwoHopPath i) := fun f ↦
    Fintype.sum_equiv (parallelTwoHopSimplePathEquiv N) f _ fun p ↦ by
      rw [← parallelTwoHopSimplePathEquiv_symm_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨hnn, htx, _⟩
    refine ⟨fun i ↦ hnn (parallelTwoHopPath i), ?_⟩
    have h0 := htx (sourceNode N) (sourceNode_ne_destNode N)
    rw [heq_sum] at h0; simpa [G, parallelTwoHopNet_txCoeff_source] using h0
  · rintro ⟨hnn, hsum⟩
    refine ⟨fun p ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rw [← (parallelTwoHopSimplePathEquiv N).left_inv p]; exact hnn _
    · rw [heq_sum]
      rcases eq_or_ne v (sourceNode N) with rfl | hvs
      · simpa [G, parallelTwoHopNet_txCoeff_source] using hsum
      · obtain ⟨j, rfl⟩ := relay_of_ne_endpoints hvs hv
        simp only [parallelTwoHopNet_txCoeff_relay, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        exact (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)).trans hsum
    · rw [heq_sum]
      rcases eq_or_ne v (destNode N) with rfl | hvd
      · simpa [G, parallelTwoHopNet_rxCoeff_dest] using hsum
      · obtain ⟨j, rfl⟩ := relay_of_ne_endpoints hv hvd
        simp only [parallelTwoHopNet_rxCoeff_relay, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        exact (Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ j)).trans hsum

/-- Evaluation of `approxCapObj` on `parallelTwoHopNet`. -/
theorem parallelTwoHop_approxCapObj (x : SimplePath (ParallelTwoHopEdge N) → ℝ) :
    approxCapObj (parallelTwoHopNet cap hcap bp hbp0 hbp1) x =
      ∑ i : Fin N, x (parallelTwoHopPath i) * cap i := by
  rw [approxCapObj_def]
  exact Fintype.sum_equiv (parallelTwoHopSimplePathEquiv N) _ _ fun p ↦ by
    have hp : p = parallelTwoHopPath (parallelTwoHopSimplePathEquiv N p) :=
      ((parallelTwoHopSimplePathEquiv N).left_inv p).symm
    conv_lhs => rw [hp, parallelTwoHopNet_pathCap]

/-- Evaluation of `avgRateObj` on `parallelTwoHopNet`. -/
theorem parallelTwoHop_avgRateObj (x : SimplePath (ParallelTwoHopEdge N) → ℝ) :
    avgRateObj (parallelTwoHopNet cap hcap bp hbp0 hbp1) x =
      ∑ i : Fin N, x (parallelTwoHopPath i) * cap i * (1 - bp i) ^ 2 := by
  rw [avgRateObj_def]
  exact Fintype.sum_equiv (parallelTwoHopSimplePathEquiv N) _ _ fun p ↦ by
    have hp : p = parallelTwoHopPath (parallelTwoHopSimplePathEquiv N p) :=
      ((parallelTwoHopSimplePathEquiv N).left_inv p).symm
    conv_lhs => rw [hp, parallelTwoHopNet_pathCap, parallelTwoHopNet_pathSuccessProb]

/-- Optimality of activating a single path `i0` maximizing nonnegative linear weights `w`. -/
theorem parallelTwoHop_linear_max_single (w : Fin N → ℝ) (i0 : Fin N)
    (hw0 : 0 ≤ w i0) (hw_max : ∀ i, w i ≤ w i0) :
    let x : SimplePath (ParallelTwoHopEdge N) → ℝ := Pi.single (parallelTwoHopPath i0) 1
    ((∀ i : Fin N, 0 ≤ x (parallelTwoHopPath i)) ∧ ∑ i : Fin N, x (parallelTwoHopPath i) ≤ 1) ∧
      (∑ i : Fin N, x (parallelTwoHopPath i) * w i = w i0) ∧
      (∀ y : SimplePath (ParallelTwoHopEdge N) → ℝ,
        (∀ i : Fin N, 0 ≤ y (parallelTwoHopPath i)) →
        (∑ i : Fin N, y (parallelTwoHopPath i)) ≤ 1 →
        ∑ i : Fin N, y (parallelTwoHopPath i) * w i ≤ w i0) := by
  intro x
  have hx_val : ∀ i : Fin N, x (parallelTwoHopPath i) = if i = i0 then (1 : ℝ) else 0 :=
    fun i ↦ by simp [x, Pi.single_apply, parallelTwoHopPath_injective.eq_iff]
  refine ⟨⟨fun i ↦ by rw [hx_val]; split_ifs <;> norm_num, by simp [hx_val]⟩,
    by simp [hx_val], fun y hy0 hysum ↦ ?_⟩
  calc ∑ i : Fin N, y (parallelTwoHopPath i) * w i
      ≤ ∑ i : Fin N, y (parallelTwoHopPath i) * w i0 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hw_max i) (hy0 i)
    _ = (∑ i : Fin N, y (parallelTwoHopPath i)) * w i0 := by rw [Finset.sum_mul]
    _ ≤ 1 * w i0 := mul_le_mul_of_nonneg_right hysum hw0
    _ = w i0 := one_mul _

end ParallelTwoHop

private def parallelTwoHopEdgeEquiv {N : ℕ} :
    Edge (ParallelTwoHopEdge N) ≃ Fin N ⊕ Fin N where
  toFun | ⟨_, _, .fromSource i⟩ => .inl i | ⟨_, _, .toDest i⟩ => .inr i
  invFun | .inl i => ⟨sourceNode N, relayNode i, .fromSource i⟩
         | .inr i => ⟨relayNode i, destNode N, .toDest i⟩
  left_inv e := by rcases e with ⟨u, v, e⟩; cases e <;> rfl
  right_inv x := by rcases x with i | i <;> rfl

/-- Exact edge count `2 * N` for the `N`-relay parallel two-hop network. -/
theorem parallelTwoHop_card_edge (N : ℕ) :
    Nat.card (Edge (ParallelTwoHopEdge N)) = 2 * N := by
  rw [Nat.card_congr (parallelTwoHopEdgeEquiv (N := N)), Nat.card_sum, Nat.card_fin, two_mul]

private def parallelTwoHopEdgeRelay {N : ℕ} (e : Edge (ParallelTwoHopEdge N)) : Fin N :=
  match parallelTwoHopEdgeEquiv e with | .inl i => i | .inr i => i

section ParallelTwoHopWorstCase

variable {N : ℕ} (cap : Fin N → ℝ) (hcap : ∀ i, 0 < cap i)
  (bp : Fin N → ℝ) (hbp0 : ∀ i, 0 ≤ bp i) (hbp1 : ∀ i, bp i ≤ 1)

private theorem parallelTwoHop_unblockedRate_eq (a : Finset (Edge (ParallelTwoHopEdge N)))
    (x : SimplePath (ParallelTwoHopEdge N) → ℝ) :
    unblockedRate (parallelTwoHopNet cap hcap bp hbp0 hbp1) a x =
      ∑ i : Fin N, if i ∉ a.image parallelTwoHopEdgeRelay then
        x (parallelTwoHopPath i) * cap i else 0 := by
  classical
  rw [unblockedRate_def]
  refine Fintype.sum_equiv (parallelTwoHopSimplePathEquiv N) _ _ fun p ↦ ?_
  have hp : p = parallelTwoHopPath (parallelTwoHopSimplePathEquiv N p) :=
    ((parallelTwoHopSimplePathEquiv N).left_inv p).symm
  conv_lhs => rw [hp, parallelTwoHopNet_pathCap]
  set i := parallelTwoHopSimplePathEquiv N p
  have hiff : (∀ e ∈ (parallelTwoHopPath i).walk.arrows, e ∉ a) ↔
      i ∉ a.image parallelTwoHopEdgeRelay := by
    simp only [parallelTwoHopPath_arrows, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, Finset.mem_image, not_exists, not_and]
    constructor
    · intro ⟨h1, h2⟩ ⟨u, v, e⟩ he hrel
      cases e with
      | fromSource j => have hj : j = i := hrel; subst hj; exact h1 he
      | toDest j => have hj : j = i := hrel; subst hj; exact h2 he
    · intro h; exact ⟨fun hm ↦ h _ hm rfl, fun hm ↦ h _ hm rfl⟩
  by_cases hc : i ∉ a.image parallelTwoHopEdgeRelay
  · rw [ite_eq_left (hiff.2 hc), ite_eq_left hc]
  · rw [ite_eq_right (fun h ↦ hc (hiff.1 h)), ite_eq_right hc]

/-- Upper bound on `worstCaseRateObj` by blocking all paths indexed by a `k`-subset `B`. -/
theorem parallelTwoHop_worstCaseRateObj_le_of_subset {k : ℕ} {B : Finset (Fin N)}
    (hB : B.card = k) (x : SimplePath (ParallelTwoHopEdge N) → ℝ) :
    worstCaseRateObj (parallelTwoHopNet cap hcap bp hbp0 hbp1) k x ≤
      ∑ i : Fin N, if i ∉ B then x (parallelTwoHopPath i) * cap i else 0 := by
  let f : Fin N → Edge (ParallelTwoHopEdge N) :=
    fun i ↦ ⟨sourceNode N, relayNode i, .fromSource i⟩
  have hf_inj : Function.Injective f := fun i j h ↦
    relayNode_injective (congrArg (fun e : Edge (ParallelTwoHopEdge N) ↦ e.2.1) h)
  have ha_card : (B.image f).card = k := by rw [Finset.card_image_of_injective _ hf_inj, hB]
  have himg : (B.image f).image parallelTwoHopEdgeRelay = B := by
    ext i; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hji⟩ ↦ hji ▸ hj, fun hi ↦ ⟨f i, ⟨i, hi, rfl⟩, rfl⟩⟩
  exact (worstCaseRateObj_le ha_card).trans_eq (by rw [parallelTwoHop_unblockedRate_eq, himg])

/-- Nonnegative schedules on `N`-relay parallel two-hop networks have zero worst-case rate
for `k ≥ N`. -/
theorem parallelTwoHop_worstCaseRateObj_eq_zero_of_le {k : ℕ} (hk : N ≤ k)
    {x : SimplePath (ParallelTwoHopEdge N) → ℝ} (hx : ∀ p, 0 ≤ x p) :
    worstCaseRateObj (parallelTwoHopNet cap hcap bp hbp0 hbp1) k x = 0 := by
  let G := parallelTwoHopNet cap hcap bp hbp0 hbp1
  by_cases hk2 : k ≤ 2 * N
  · obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (n := k - N) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    let f1 : Fin N → Edge (ParallelTwoHopEdge N) :=
      fun i ↦ ⟨sourceNode N, relayNode i, .fromSource i⟩
    let f2 : Fin N → Edge (ParallelTwoHopEdge N) :=
      fun i ↦ ⟨relayNode i, destNode N, .toDest i⟩
    have hf1 : Function.Injective f1 := fun i j h ↦
      relayNode_injective (congrArg (fun e : Edge (ParallelTwoHopEdge N) ↦ e.2.1) h)
    have hf2 : Function.Injective f2 := fun i j h ↦
      relayNode_injective (congrArg (fun e : Edge (ParallelTwoHopEdge N) ↦ e.1) h)
    have hdisj : Disjoint (Finset.univ.image f1) (T.image f2) := by
      rw [Finset.disjoint_left]; intro e he1 he2
      simp only [Finset.mem_image] at he1 he2
      rcases he1 with ⟨i, _, rfl⟩; rcases he2 with ⟨j, _, heq⟩
      exact relayNode_ne_source j (congrArg Sigma.fst heq)
    have hcard : (Finset.univ.image f1 ∪ T.image f2).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hf1,
        Finset.card_image_of_injective _ hf2, Finset.card_univ, Fintype.card_fin, hT]; omega
    have hrate0 : unblockedRate G (Finset.univ.image f1 ∪ T.image f2) x = 0 := by
      rw [parallelTwoHop_unblockedRate_eq]
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right (not_not.2 (Finset.mem_image.2
        ⟨f1 i, Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩), rfl⟩))
    exact le_antisymm ((worstCaseRateObj_le hcard).trans hrate0.le)
      (worstCaseRateObj_nonneg G k hx)
  · have hne : ¬ (failurePatterns (ParallelTwoHopEdge N) k).Nonempty := by
      rintro ⟨a, ha⟩; rw [mem_failurePatterns] at ha
      have hle : a.card ≤ Nat.card (Edge (ParallelTwoHopEdge N)) := by
        let inst := Fintype.ofFinite (Edge (ParallelTwoHopEdge N))
        calc a.card ≤ (@Finset.univ (Edge (ParallelTwoHopEdge N)) inst).card :=
              Finset.card_le_univ a
          _ = Nat.card (Edge (ParallelTwoHopEdge N)) := (Nat.card_eq_fintype_card).symm
      rw [parallelTwoHop_card_edge, ha] at hle; omega
    rw [worstCaseRateObj_def, dite_eq_right hne]

/-- For `k ≥ N`, optimal worst-case packet rate on `N`-relay parallel two-hop networks is `0`. -/
theorem parallelTwoHop_optimalWorstCaseRate_eq_zero_of_le {k : ℕ} (hk : N ≤ k) :
    optimalWorstCaseRate (parallelTwoHopNet cap hcap bp hbp0 hbp1) k = 0 := by
  let G := parallelTwoHopNet cap hcap bp hbp0 hbp1
  have h0 : worstCaseRateObj G k 0 = 0 :=
    parallelTwoHop_worstCaseRateObj_eq_zero_of_le cap hcap bp hbp0 hbp1 hk fun _ ↦ le_rfl
  have hopt : IsOptimalWorstCaseRate G k (0 : SimplePath (ParallelTwoHopEdge N) → ℝ) :=
    ⟨isFeasibleSchedule_zero G, fun y hy ↦ by
      rw [parallelTwoHop_worstCaseRateObj_eq_zero_of_le cap hcap bp hbp0 hbp1 hk hy.1, h0]⟩
  rw [← worstCaseRateObj_eq_optimalWorstCaseRate hopt, h0]

/-- Worst-case packet rate curve across all failure counts `k` for a schedule placing equal
delivered rate `w ≥ 0` on a subset `A ⊆ Fin N` and `0` elsewhere. -/
theorem parallelTwoHop_worstCaseRateObj_of_uniform_subset (A : Finset (Fin N)) {w : ℝ}
    (hw : 0 ≤ w) (x : SimplePath (ParallelTwoHopEdge N) → ℝ)
    (hx_eq : ∀ i : Fin N, x (parallelTwoHopPath i) * cap i = if i ∈ A then w else 0)
    (hx_nn : ∀ p, 0 ≤ x p) (k : ℕ) :
    worstCaseRateObj (parallelTwoHopNet cap hcap bp hbp0 hbp1) k x =
      if k < A.card then (A.card - k : ℝ) * w else 0 := by
  let G := parallelTwoHopNet cap hcap bp hbp0 hbp1
  by_cases hkA : k < A.card
  · rw [ite_eq_left hkA]
    have hkN : k ≤ N := hkA.le.trans (by simpa using Finset.card_le_univ A)
    have hk2N : k ≤ Nat.card (Edge (ParallelTwoHopEdge N)) := by
      rw [parallelTwoHop_card_edge]; omega
    apply le_antisymm
    · obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq hkA.le
      calc worstCaseRateObj G k x
          ≤ ∑ i : Fin N, if i ∉ B then x (parallelTwoHopPath i) * cap i else 0 :=
            parallelTwoHop_worstCaseRateObj_le_of_subset cap hcap bp hbp0 hbp1 hB x
        _ = ∑ i : Fin N, if i ∈ A \ B then w else 0 := Finset.sum_congr rfl fun i _ ↦ by
            by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hx_eq i, hiA, hiB]
        _ = ((A \ B).card : ℝ) * w := by
            simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        _ = (A.card - k : ℝ) * w := by
            rw [Finset.card_sdiff_of_subset hBA, hB, Nat.cast_sub hkA.le]
    · rw [le_worstCaseRateObj_iff hk2N]; intro a ha
      rw [parallelTwoHop_unblockedRate_eq]
      let R := a.image parallelTwoHopEdgeRelay
      have hR_card : R.card ≤ k := (Finset.card_image_le).trans ha.le
      have hsub_le : A.card - k ≤ (A \ R).card := by
        have hs := Finset.card_sdiff_add_card_inter A R
        have hi : (A ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right; omega
      have hnat : (A.card - k : ℝ) ≤ ((A \ R).card : ℝ) := by
        simpa [Nat.cast_sub hkA.le] using (Nat.cast_le (α := ℝ)).2 hsub_le
      calc (A.card - k : ℝ) * w ≤ ((A \ R).card : ℝ) * w := mul_le_mul_of_nonneg_right hnat hw
        _ = ∑ i : Fin N, if i ∈ A \ R then w else 0 := by
            simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : Fin N, if i ∉ R then x (parallelTwoHopPath i) * cap i else 0 :=
            Finset.sum_le_sum fun i _ ↦ by
              by_cases hiA : i ∈ A <;> by_cases hiR : i ∈ R <;> simp [hx_eq i, hiA, hiR]
  · rw [ite_eq_right hkA]; have hAk : A.card ≤ k := Nat.le_of_not_lt hkA
    by_cases hkN : k ≤ N
    · have hrem : k - A.card ≤ (Finset.univ \ A).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨C, hCA, hC⟩ := Finset.exists_subset_card_eq hrem
      let B := A ∪ C
      have hdisj : Disjoint A C :=
        Finset.disjoint_left.2 fun i hiA hiC ↦ (Finset.mem_sdiff.1 (hCA hiC)).2 hiA
      have hB : B.card = k := by rw [Finset.card_union_of_disjoint hdisj, hC]; omega
      have hle : worstCaseRateObj G k x ≤ 0 :=
        (parallelTwoHop_worstCaseRateObj_le_of_subset cap hcap bp hbp0 hbp1 hB x).trans_eq
          (Finset.sum_eq_zero fun i _ ↦ by
            by_cases hiB : i ∈ B
            · simp [hiB]
            · have hiA : i ∉ A := fun h ↦ hiB (Finset.mem_union_left C h)
              simp [hx_eq i, hiA, hiB])
      exact le_antisymm hle (worstCaseRateObj_nonneg G k hx_nn)
    · exact parallelTwoHop_worstCaseRateObj_eq_zero_of_le cap hcap bp hbp0 hbp1
        (Nat.le_of_not_le hkN) hx_nn

/-- Optimality and exact value of the inverse-capacity water-filling schedule on `A` for
`1 ≤ k < A.card` when outside capacities are at most `W` and inside capacities are at least
`W`. -/
theorem parallelTwoHop_isOptimalWorstCaseRate_subset {k : ℕ} (hk1 : 1 ≤ k)
    (A : Finset (Fin N)) (hkA : k < A.card)
    (h_out : ∀ i ∉ A, cap i ≤ (A.card - k : ℝ) / (∑ j ∈ A, (cap j)⁻¹))
    (h_in : ∀ i ∈ A, (A.card - k : ℝ) / (∑ j ∈ A, (cap j)⁻¹) ≤ cap i) :
    let H : ℝ := ∑ j ∈ A, (cap j)⁻¹
    let x : SimplePath (ParallelTwoHopEdge N) → ℝ := fun p ↦
      let i := parallelTwoHopSimplePathEquiv N p
      if i ∈ A then (cap i)⁻¹ / H else 0
    IsOptimalWorstCaseRate (parallelTwoHopNet cap hcap bp hbp0 hbp1) k x ∧
      optimalWorstCaseRate (parallelTwoHopNet cap hcap bp hbp0 hbp1) k =
        (A.card - k : ℝ) / H := by
  intro H x
  let G := parallelTwoHopNet cap hcap bp hbp0 hbp1
  let W : ℝ := (A.card - k : ℝ) / H
  have hA_ne : A.Nonempty := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le k) hkA)
  have hH_pos : 0 < H := Finset.sum_pos (fun j _ ↦ inv_pos.2 (hcap j)) hA_ne
  have hW_nn : 0 ≤ W := div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hkA.le)) hH_pos.le
  have hx_eq : ∀ i : Fin N, x (parallelTwoHopPath i) * cap i = if i ∈ A then H⁻¹ else 0 :=
    fun i ↦ by
      dsimp only [x]; rw [parallelTwoHopSimplePathEquiv_apply]
      split_ifs <;> [field_simp [(hcap i).ne', hH_pos.ne']; simp]
  have hx_feas : IsFeasibleSchedule G x := by
    rw [parallelTwoHop_isFeasibleSchedule_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp only [x]; rw [parallelTwoHopSimplePathEquiv_apply]
      split_ifs
      · exact div_nonneg (inv_pos.2 (hcap i)).le hH_pos.le
      · exact le_rfl
    · have hsum : (∑ i : Fin N, x (parallelTwoHopPath i)) = ∑ i ∈ A, (cap i)⁻¹ / H := by
        calc ∑ i : Fin N, x (parallelTwoHopPath i)
            = ∑ i : Fin N, if i ∈ A then (cap i)⁻¹ / H else 0 := Finset.sum_congr rfl fun i _ ↦ by
                dsimp only [x]; rw [parallelTwoHopSimplePathEquiv_apply]
          _ = ∑ i ∈ A, (cap i)⁻¹ / H := by simp only [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hsum, ← Finset.sum_div, div_self hH_pos.ne']
  have hx_nn : ∀ p, 0 ≤ x p := fun p ↦ by
    rw [← (parallelTwoHopSimplePathEquiv N).left_inv p]
    exact ((parallelTwoHop_isFeasibleSchedule_iff cap hcap bp hbp0 hbp1 x).1 hx_feas).1 _
  have hx_obj : worstCaseRateObj G k x = W := by
    rw [parallelTwoHop_worstCaseRateObj_of_uniform_subset cap hcap bp hbp0 hbp1 A
      (inv_pos.2 hH_pos).le x hx_eq hx_nn k, ite_eq_left hkA]
    simp only [W, div_eq_mul_inv]
  have hopt : IsOptimalWorstCaseRate G k x := by
    refine ⟨hx_feas, fun y hy ↦ ?_⟩
    rw [hx_obj]
    have hy_feas := (parallelTwoHop_isFeasibleSchedule_iff cap hcap bp hbp0 hbp1 y).1 hy
    let r : Fin N → ℝ := fun i ↦ y (parallelTwoHopPath i) * cap i
    have hr_nn : ∀ i, 0 ≤ r i := fun i ↦ mul_nonneg (hy_feas.1 i) (hcap i).le
    have hkN : k ≤ N := hkA.le.trans (by simpa using Finset.card_le_univ A)
    let P_k := (Finset.univ : Finset (Fin N)).powersetCard k
    have hPk_ne : P_k.Nonempty := by
      obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
        (by simpa using hkN)
      exact ⟨B, Finset.mem_powersetCard.2 ⟨Finset.subset_univ B, hB⟩⟩
    obtain ⟨B, hBP, hB_max⟩ := Finset.exists_max_image P_k (fun S ↦ ∑ j ∈ S, r j) hPk_ne
    have hB_card : B.card = k := (Finset.mem_powersetCard.1 hBP).2
    have hB_ne : B.Nonempty := Finset.card_pos.1 (by omega)
    let M : ℝ := B.inf' hB_ne r
    obtain ⟨j0, hj0B, hj0_eq⟩ := Finset.exists_mem_eq_inf' hB_ne r
    have hM_nn : 0 ≤ M := by dsimp [M]; rw [hj0_eq]; exact hr_nn j0
    have hM_le : ∀ j ∈ B, M ≤ r j := fun j hj ↦ Finset.inf'_le r hj
    have hle_M : ∀ i ∉ B, r i ≤ M := fun i hiB ↦ by
      let B' := insert i (B.erase j0)
      have hi_er : i ∉ B.erase j0 := fun h ↦ hiB (Finset.mem_of_mem_erase h)
      have hB'_card : B'.card = k := by
        rw [Finset.card_insert_of_notMem hi_er, Finset.card_erase_of_mem hj0B, hB_card]; omega
      have hsum_le := hB_max B' (Finset.mem_powersetCard.2 ⟨Finset.subset_univ B', hB'_card⟩)
      have hsum_B' : ∑ j ∈ B', r j = (∑ j ∈ B, r j) - r j0 + r i := by
        rw [Finset.sum_insert hi_er, ← Finset.add_sum_erase B r hj0B]; ring
      rw [hsum_B'] at hsum_le; linarith [hj0_eq]
    have hsum_y : ∑ i : Fin N, r i / cap i ≤ 1 :=
      (Finset.sum_congr rfl fun i _ ↦ by dsimp only [r]; field_simp [(hcap i).ne']).trans_le
        hy_feas.2
    have hterm_le : ∀ i : Fin N,
        (if i ∉ B then r i else 0) - W * (r i / cap i) ≤
          M * ((if i ∈ A \ B then (1 : ℝ) else 0) - (if i ∈ A then W / cap i else 0) -
               (if i ∈ B \ A then (1 : ℝ) else 0)) := fun i ↦ by
      rw [show W * (r i / cap i) = (W / cap i) * r i by ring]
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
      · have hw0 : 0 ≤ W / cap i := div_nonneg hW_nn (hcap i).le; nlinarith [hM_le i hiB]
      · have h1 : 0 ≤ 1 - W / cap i := by have := (div_le_one (hcap i)).2 (h_in i hiA); linarith
        nlinarith [hle_M i hiB]
      · have h1 : 1 ≤ W / cap i := (one_le_div (hcap i)).2 (h_out i hiA)
        nlinarith [hM_le i hiB, hM_nn]
      · have h1 : 1 ≤ W / cap i := (one_le_div (hcap i)).2 (h_out i hiA); nlinarith [hr_nn i]
    have hsum_zero : (∑ i : Fin N, ((if i ∈ A \ B then (1 : ℝ) else 0) -
        (if i ∈ A then W / cap i else 0) - (if i ∈ B \ A then (1 : ℝ) else 0))) = 0 := by
      have h1 : (∑ i : Fin N, if i ∈ A \ B then (1 : ℝ) else 0) = ((A \ B).card : ℝ) := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : (∑ i : Fin N, if i ∈ A then W / cap i else 0) = (A.card - k : ℝ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        calc ∑ i ∈ A, W / cap i = W * ∑ i ∈ A, (cap i)⁻¹ := by
              simp_rw [div_eq_mul_inv, Finset.mul_sum]
          _ = (A.card - k : ℝ) := by
              dsimp only [W]; rw [show (∑ i ∈ A, (cap i)⁻¹) = H from rfl]; field_simp [hH_pos.ne']
      have h3 : (∑ i : Fin N, if i ∈ B \ A then (1 : ℝ) else 0) = ((B \ A).card : ℝ) := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsdiff : ((A \ B).card : ℝ) - ((B \ A).card : ℝ) = (A.card - k : ℝ) := by
        have hAB := Finset.card_sdiff_add_card_inter A B
        have hBA := Finset.card_sdiff_add_card_inter B A
        have hinter : (A ∩ B).card = (B ∩ A).card := Finset.inter_comm A B ▸ rfl
        have hnat : (A \ B).card + k = A.card + (B \ A).card := by omega
        have hreal : ((A \ B).card : ℝ) + (k : ℝ) = (A.card : ℝ) + ((B \ A).card : ℝ) := by
          exact_mod_cast hnat
        linarith
      simp only [Finset.sum_sub_distrib, h1, h2, h3]; linarith
    have hmain : (∑ i : Fin N, if i ∉ B then r i else 0) ≤ W * ∑ i : Fin N, r i / cap i := by
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm_le i
      rw [← Finset.mul_sum, hsum_zero, mul_zero, Finset.sum_sub_distrib,
        ← Finset.mul_sum] at hsum_le
      linarith
    exact (parallelTwoHop_worstCaseRateObj_le_of_subset cap hcap bp hbp0 hbp1 hB_card y).trans
      (hmain.trans (mul_le_of_le_one_right hW_nn hsum_y))
  exact ⟨hopt, (worstCaseRateObj_eq_optimalWorstCaseRate hopt).symm.trans hx_obj⟩

end ParallelTwoHopWorstCase

/-- Optimality of water-filling on subset `A` when path capacities are `(i + 1)^2 * c^2`. -/
theorem sqParallel_isOptimal {N k : ℕ} (hk1 : 1 ≤ k) {c : ℝ} (hc : 0 < c)
    (A : Finset (Fin N)) (hkA : k < A.card) {H : ℝ}
    (hH : (∑ j ∈ A, ((j.val + 1 : ℝ) ^ 2)⁻¹) = H)
    (h_out : ∀ i ∉ A, ((i.val + 1 : ℝ) ^ 2) ≤ (A.card - k : ℝ) / H)
    (h_in : ∀ i ∈ A, (A.card - k : ℝ) / H ≤ (i.val + 1 : ℝ) ^ 2) :
    let cap : Fin N → ℝ := fun i ↦ ((i.val + 1 : ℝ) ^ 2) * c ^ 2
    let x : SimplePath (ParallelTwoHopEdge N) → ℝ := fun p ↦
      let i := parallelTwoHopSimplePathEquiv N p
      if i ∈ A then ((i.val + 1 : ℝ) ^ 2)⁻¹ / H else 0
    let G := parallelTwoHopNet cap (fun _ ↦ by positivity) (fun _ ↦ 0)
      (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
    IsOptimalWorstCaseRate G k x ∧
      optimalWorstCaseRate G k = ((A.card - k : ℝ) / H) * c ^ 2 := by
  intro cap x G
  have hc0 : c ≠ 0 := hc.ne'
  have hA_ne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hH_pos : 0 < H := hH ▸ Finset.sum_pos (fun j _ ↦ by positivity) hA_ne
  have hHc : (∑ j ∈ A, (cap j)⁻¹) = H / c ^ 2 := by
    rw [← hH, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [cap]; field_simp
  have hW : ((A.card - k : ℝ) / ∑ j ∈ A, (cap j)⁻¹) = ((A.card - k : ℝ) / H) * c ^ 2 := by
    rw [hHc]; field_simp
  have hmain := parallelTwoHop_isOptimalWorstCaseRate_subset cap (fun _ ↦ by positivity)
    (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) hk1 A hkA
    (fun i hi ↦ by rw [hW]; exact mul_le_mul_of_nonneg_right (h_out i hi) (sq_nonneg c))
    (fun i hi ↦ by rw [hW]; exact mul_le_mul_of_nonneg_right (h_in i hi) (sq_nonneg c))
  have hx_eq : (fun p : SimplePath (ParallelTwoHopEdge N) ↦
      let i := parallelTwoHopSimplePathEquiv N p
      if i ∈ A then (cap i)⁻¹ / ∑ j ∈ A, (cap j)⁻¹ else 0) = x := by
    ext p; dsimp only [x]; split_ifs
    · rw [hHc]; dsimp only [cap]; field_simp
    · rfl
  dsimp only at hmain; rw [hx_eq, hW] at hmain; exact hmain

end Papers.arxiv_2211_09307
