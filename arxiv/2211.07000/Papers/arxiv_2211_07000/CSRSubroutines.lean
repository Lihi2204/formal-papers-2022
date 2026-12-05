module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shakiba, "Online Correlation Clustering
   for Dynamic Complete Signed Graphs", arXiv:2211.07000, https://arxiv.org/abs/2211.07000.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Memory.Spec
public import Papers.arxiv_2211_07000.Defs

import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_07000.EdgeFlipAnalysis

/-!
# CSR Adjacency-List Representation, Loop Combinators, and Common-Neighbor Subroutines

This module provides the shared word-RAM (`Cslib.DataStructure.Memory.Prog`) subroutines and
handshaking identities used in both the offline complexity proof
(`thm:offline:corr:clustering:complexity:time:space`, `main.tex:186-190`) and the dynamic
lightness-maintenance complexity proof (`thm:flip:edge:time:complexity:updating:g:plus`,
`main.tex:346-349`) of Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed
Graphs" (`arXiv:2211.07000`).

## Main definitions

- `AdjListRepresents`: duplicate-free adjacency-list representation `adj : Fin n → List (Fin n)`
  of a `SimpleGraph (Fin n)`, interfacing directly with `Cslib.Algorithms.WordRAM.DFS.CSRAt`.
- `edgeDegSum`: the summand $\deg_{G^+}(u) + \deg_{G^+}(v)$ for $e = \{u, v\} \in E^+$.
- `forRangeProg`, `forRangeFoldProg`: bounded loop combinators over `Memory.Prog`.
- `countCommonNeighborsProg`: reusable CSR common-neighbor counter using a zeroed `mark` array.
- `computeAgreeCountsProg`, `computeLightnessProg`: Phases 1 and 2 of offline Algorithm 1.

## Main results

- `exists_adjListRepresents`: every finite `SimpleGraph (Fin n)` admits an adjacency-list
  representation.
- `sum_sum_add_degree_eq_two_mul_edgeDegSum`: exact handshaking identity
  $\sum_u \sum_{v \in N(u)} (\deg(u) + \deg(v)) = 2 D$.
- `countCommonNeighborsProg_spec`: exactness, memory restoration, and cost
  `4 + 4 * deg(u) + 2 * deg(v)`.
- `computeAgreeCountsProg_spec`, `computeLightnessProg_spec`: exact specifications and memory
  costs of Phases 1 and 2 of Algorithm 1.

## Implementation notes

`clientState_pure_eq`, `clientResult_pure_eq`, `clientState_bind_eq`, `clientState_alloc_eq`,
and `clientResult_alloc_eq` specialize `Memory.spec 0` state/result reduction lemmas so downstream
RAM proofs (`ComplexityOffline`, `LocalFlipSubroutines`, `ComplexityLightnessUpdate`) can rewrite
cleanly without unfolding `Memory.spec`.

## References

- Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs",
  `arXiv:2211.07000` (2022), Section 3.
-/

public section

namespace Papers.arxiv_2211_07000

open Cslib.DataStructure
open Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.DFS

section AdjListRep

/-- An adjacency-list map `adj : Fin n → List (Fin n)` faithfully represents a simple graph
`G : SimpleGraph (Fin n)` when each adjacency list is duplicate-free and contains exactly the
neighbors of `u` in `G`. -/
public def AdjListRepresents {n : ℕ} (adj : Fin n → List (Fin n))
    (G : SimpleGraph (Fin n)) : Prop :=
  ∀ u : Fin n, (adj u).Nodup ∧ ∀ v : Fin n, v ∈ adj u ↔ G.Adj u v

public theorem AdjListRepresents.nodup {n : ℕ} {adj : Fin n → List (Fin n)}
    {G : SimpleGraph (Fin n)} (hA : AdjListRepresents adj G) (u : Fin n) :
    (adj u).Nodup :=
  (hA u).1

public theorem AdjListRepresents.mem_adj_iff {n : ℕ} {adj : Fin n → List (Fin n)}
    {G : SimpleGraph (Fin n)} (hA : AdjListRepresents adj G) (u v : Fin n) :
    v ∈ adj u ↔ G.Adj u v :=
  (hA u).2 v

public theorem AdjListRepresents.length_adj_eq_degree {n : ℕ} {adj : Fin n → List (Fin n)}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hA : AdjListRepresents adj G) (u : Fin n) :
    (adj u).length = G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← List.toFinset_card_of_nodup (hA.nodup u)]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset, hA.mem_adj_iff]

/-- Every simple graph on `Fin n` admits a faithful duplicate-free adjacency-list representation
(non-vacuity of `AdjListRepresents`). -/
public theorem exists_adjListRepresents {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ adj : Fin n → List (Fin n), AdjListRepresents adj G := by
  classical
  refine ⟨fun u => (List.finRange n).filter (fun v => decide (G.Adj u v)), fun u => ?_⟩
  refine ⟨(List.nodup_finRange n).filter _, fun v => ?_⟩
  simp [List.mem_finRange]

end AdjListRep

section Handshaking

variable {V : Type*} [Fintype V]

/-- For an edge $e = \{u, v\}$, the sum of endpoint degrees $\deg_{G^+}(u) + \deg_{G^+}(v)$
appearing in $D = \sum_{e = \{u, v\} \in E^+} (\deg_{G^+}(u) + \deg_{G^+}(v))$
(`main.tex:189`). -/
@[expose]
public def edgeDegSum (G : SimpleGraph V) [DecidableRel G.Adj] : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => G.degree u + G.degree v, fun _ _ => add_comm _ _⟩

@[simp]
public theorem edgeDegSum_mk (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    edgeDegSum G s(u, v) = G.degree u + G.degree v :=
  rfl

/-- Exact handshaking identity:
$$\sum_{u \in V} \sum_{v \in N_{G^+}(u)} (\deg_{G^+}(u) + \deg_{G^+}(v))
  = 2 \sum_{e = \{u, v\} \in E^+} (\deg_{G^+}(u) + \deg_{G^+}(v)).$$ -/
public theorem sum_sum_add_degree_eq_two_mul_edgeDegSum (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] :
    ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) =
      2 * ∑ e ∈ G.edgeFinset, edgeDegSum G e := by
  classical
  have hsq : ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) =
      2 * ∑ u : V, G.degree u * G.degree u := by
    have h1 : ∀ u : V, ∑ _v ∈ G.neighborFinset u, G.degree u = G.degree u * G.degree u := by
      intro u
      rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have h2 : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v =
        ∑ v : V, G.degree v * G.degree v := by
      have hswap : ∑ u : V, ∑ v ∈ G.neighborFinset u, G.degree v =
          ∑ u : V, ∑ v : V, if G.Adj u v then G.degree v else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hfilt : ∑ u : V, (if G.Adj u v then G.degree v else 0) =
          ∑ _u ∈ G.neighborFinset v, G.degree v := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [hfilt, Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    simp_rw [Finset.sum_add_distrib, h1]
    rw [h2, two_mul]
  have hdart : ∑ e ∈ G.edgeFinset, edgeDegSum G e = ∑ u : V, G.degree u * G.degree u := by
    have hsum_darts : ∑ d : G.Dart, (G.degree d.fst + G.degree d.snd) =
        2 * ∑ e ∈ G.edgeFinset, edgeDegSum G e := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
        (g := fun d : G.Dart => d.edge) (f := fun d : G.Dart => G.degree d.fst + G.degree d.snd)
        (fun d _ => SimpleGraph.mem_edgeFinset.mpr d.edge_mem)
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hne : u ≠ v := huv.ne
        let d₁ : G.Dart := ⟨(u, v), huv⟩
        let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
        have hdne : d₁ ≠ d₂ := by
          intro h
          have := congrArg (fun d : G.Dart => d.fst) h
          exact hne this
        have hset : Finset.univ.filter (fun d : G.Dart => d.edge = s(u, v)) = {d₁, d₂} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hedge
            have hsym : s(d.fst, d.snd) = s(u, v) := hedge
            rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
            · right; exact SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)
          · rintro (rfl | rfl)
            · rfl
            · exact Sym2.eq_swap
        rw [hset, Finset.sum_pair hdne, edgeDegSum_mk]
        change (G.degree u + G.degree v) + (G.degree v + G.degree u) =
          2 * (G.degree u + G.degree v)
        omega
    have hdart_lhs : ∑ d : G.Dart, (G.degree d.fst + G.degree d.snd) =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) := by
      let eEquiv : G.Dart ≃ Σ u : V, G.neighborFinset u :=
        { toFun := fun d => ⟨d.fst, ⟨d.snd, (SimpleGraph.mem_neighborFinset G d.fst d.snd).mpr
            d.adj⟩⟩
          invFun := fun p => ⟨(p.1, p.2.1),
            (SimpleGraph.mem_neighborFinset G p.1 p.2.1).mp p.2.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      have heq := Fintype.sum_equiv eEquiv (fun d : G.Dart => G.degree d.fst + G.degree d.snd)
        (fun p => G.degree p.1 + G.degree p.2.1) (fun _ => rfl)
      rw [heq, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact Finset.sum_coe_sort (G.neighborFinset u) (fun v => G.degree u + G.degree v)
    omega
  rw [hsq, hdart]

end Handshaking

section LoopCombinators

/-- Bounded `for` loop running `body lo`, `body (lo + 1)`, ..., `body (lo + k - 1)`. -/
public def forRangeProg (lo : ℕ) : ℕ → (ℕ → Memory.Prog Unit) → Memory.Prog Unit
  | 0, _ => pure ()
  | k + 1, body => body lo >>= fun _ => forRangeProg (lo + 1) k body

/-- Bounded stateful `for` loop folding an accumulator over `lo, lo + 1, ..., lo + k - 1`. -/
public def forRangeFoldProg {α : Type} (lo : ℕ) :
    ℕ → α → (ℕ → α → Memory.Prog α) → Memory.Prog α
  | 0, acc, _ => pure acc
  | k + 1, acc, body => body lo acc >>= fun acc' => forRangeFoldProg (lo + 1) k acc' body

public theorem forRangeProg_zero (lo : ℕ) (body : ℕ → Memory.Prog Unit) :
    forRangeProg lo 0 body = pure () := by rfl

public theorem forRangeProg_succ (lo k : ℕ) (body : ℕ → Memory.Prog Unit) :
    forRangeProg lo (k + 1) body =
      (body lo >>= fun _ => forRangeProg (lo + 1) k body) := by rfl

public theorem forRangeFoldProg_zero {α : Type} (lo : ℕ) (acc : α)
    (body : ℕ → α → Memory.Prog α) :
    forRangeFoldProg lo 0 acc body = pure acc := by rfl

public theorem forRangeFoldProg_succ {α : Type} (lo k : ℕ) (acc : α)
    (body : ℕ → α → Memory.Prog α) :
    forRangeFoldProg lo (k + 1) acc body =
      (body lo acc >>= fun acc' => forRangeFoldProg (lo + 1) k acc' body) := by rfl

public theorem forRangeFoldProg_snoc {α : Type} (lo m : ℕ) (acc : α)
    (body : ℕ → α → Memory.Prog α) :
    forRangeFoldProg lo (m + 1) acc body =
      (forRangeFoldProg lo m acc body >>= fun acc' => body (lo + m) acc') := by
  induction m generalizing lo acc with
  | zero =>
    rw [forRangeFoldProg_succ, forRangeFoldProg_zero, Nat.add_zero, pure_bind]
    exact bind_pure _
  | succ m ih =>
    rw [forRangeFoldProg_succ, forRangeFoldProg_succ, bind_assoc]
    congr 1
    funext acc'
    have h1 := ih (lo + 1) acc'
    have hidx : lo + 1 + m = lo + (m + 1) := by omega
    rwa [hidx] at h1

public theorem clientState_bind_eq {α β : Type} (s : Memory.State) (p : Memory.Prog α)
    (q : α → Memory.Prog β) :
    (Memory.spec 0).clientState s (p >>= q) =
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s p)
        (q ((Memory.spec 0).clientResult s p)) := by
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, Bind.bind,
    StateTransitionSpec.runClient_bind]

public theorem clientResult_bind_eq {α β : Type} (s : Memory.State) (p : Memory.Prog α)
    (q : α → Memory.Prog β) :
    (Memory.spec 0).clientResult s (p >>= q) =
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s p)
        (q ((Memory.spec 0).clientResult s p)) := by
  simp only [StateTransitionSpec.clientState, StateTransitionSpec.clientResult, Bind.bind,
    StateTransitionSpec.runClient_bind]

public theorem clientState_pure_eq {α : Type} (s : Memory.State) (a : α) :
    (Memory.spec 0).clientState s (pure a) = s := rfl

public theorem clientResult_pure_eq {α : Type} (s : Memory.State) (a : α) :
    (Memory.spec 0).clientResult s (pure a) = a := rfl

public theorem clientState_alloc_eq (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientState s (Memory.alloc k) =
      ⟨fun a => if s.frontier ≤ a ∧ a < s.frontier + k then 0 else s.mem a,
        s.frontier + k⟩ := by
  ext a
  · change Cslib.WordRAM.clear s.mem s.frontier k a = _
    simp [Cslib.WordRAM.clear]
  · rfl

public theorem clientResult_alloc_eq (s : Memory.State) (k : ℕ) :
    (Memory.spec 0).clientResult s (Memory.alloc k) = s.frontier := rfl

/-- Generic invariant + additive cost induction for `forRangeProg`. -/
public theorem forRangeProg_inv (lo k : ℕ) (body : ℕ → Memory.Prog Unit)
    (I : ℕ → Memory.State → Prop) (cost : ℕ → ℕ)
    (hstep : ∀ i < k, ∀ s, I i s →
      I (i + 1) ((Memory.spec 0).clientState s (body (lo + i))) ∧
      memoryCost (body (lo + i)) s ≤ cost i)
    {s : Memory.State} (h0 : I 0 s) :
    I k ((Memory.spec 0).clientState s (forRangeProg lo k body)) ∧
    memoryCost (forRangeProg lo k body) s ≤ ∑ i ∈ Finset.range k, cost i := by
  induction k generalizing lo s I cost with
  | zero =>
    exact ⟨h0, by simp [forRangeProg]⟩
  | succ k ih =>
    have hfirst := hstep 0 (Nat.zero_lt_succ k) s h0
    simp only [Nat.add_zero] at hfirst
    have hnext := ih (lo + 1)
      (fun i s' => I (i + 1) s')
      (fun i => cost (i + 1))
      (fun i hi s' hI => by
        have h := hstep (i + 1) (Nat.succ_lt_succ hi) s' hI
        have hidx : lo + (i + 1) = lo + 1 + i := by omega
        rwa [hidx] at h)
      hfirst.1
    rw [forRangeProg_succ, clientState_bind_eq, memoryCost_bind', Finset.sum_range_succ']
    refine ⟨hnext.1, ?_⟩
    have := hfirst.2
    have := hnext.2
    omega

/-- Generic invariant + additive cost induction for `forRangeFoldProg`. -/
public theorem forRangeFoldProg_inv {α : Type} (lo k : ℕ) (acc₀ : α)
    (body : ℕ → α → Memory.Prog α)
    (I : ℕ → α → Memory.State → Prop) (cost : ℕ → ℕ)
    (hstep : ∀ i < k, ∀ acc s, I i acc s →
      I (i + 1) ((Memory.spec 0).clientResult s (body (lo + i) acc))
        ((Memory.spec 0).clientState s (body (lo + i) acc)) ∧
      memoryCost (body (lo + i) acc) s ≤ cost i)
    {s : Memory.State} (h0 : I 0 acc₀ s) :
    I k ((Memory.spec 0).clientResult s (forRangeFoldProg lo k acc₀ body))
      ((Memory.spec 0).clientState s (forRangeFoldProg lo k acc₀ body)) ∧
    memoryCost (forRangeFoldProg lo k acc₀ body) s ≤ ∑ i ∈ Finset.range k, cost i := by
  induction k generalizing lo acc₀ s I cost with
  | zero =>
    exact ⟨h0, by simp [forRangeFoldProg]⟩
  | succ k ih =>
    have hfirst := hstep 0 (Nat.zero_lt_succ k) acc₀ s h0
    simp only [Nat.add_zero] at hfirst
    have hnext := ih (lo + 1)
      ((Memory.spec 0).clientResult s (body lo acc₀))
      (fun i a s' => I (i + 1) a s')
      (fun i => cost (i + 1))
      (fun i hi a s' hI => by
        have h := hstep (i + 1) (Nat.succ_lt_succ hi) a s' hI
        have hidx : lo + (i + 1) = lo + 1 + i := by omega
        rwa [hidx] at h)
      hfirst.1
    rw [forRangeFoldProg_succ, clientResult_bind_eq, clientState_bind_eq, memoryCost_bind',
      Finset.sum_range_succ']
    refine ⟨hnext.1, ?_⟩
    have := hfirst.2
    have := hnext.2
    omega

end LoopCombinators

section CommonNeighborsSubroutine

/-- Reusable RAM subroutine counting $|N_{G^+}(u) \cap N_{G^+}(v)|$ from a CSR adjacency
representation at `(offBase, edgeBase)` using a zeroed `mark` array at `markBase`
(restored to all zeros before returning). -/
public def countCommonNeighborsProg (offBase edgeBase markBase u v : ℕ) : Memory.Prog ℕ :=
  Memory.read (offBase + u) >>= fun startU =>
  Memory.read (offBase + (u + 1)) >>= fun endU =>
  Memory.read (offBase + v) >>= fun startV =>
  Memory.read (offBase + (v + 1)) >>= fun endV =>
  forRangeProg startU (endU - startU) (fun idx =>
    Memory.read (edgeBase + idx) >>= fun w =>
    Memory.write (markBase + w) 1) >>= fun _ =>
  forRangeFoldProg startV (endV - startV) 0 (fun idx acc =>
    Memory.read (edgeBase + idx) >>= fun w =>
    Memory.read (markBase + w) >>= fun m =>
    pure (acc + m)) >>= fun common =>
  forRangeProg startU (endU - startU) (fun idx =>
    Memory.read (edgeBase + idx) >>= fun w =>
    Memory.write (markBase + w) 0) >>= fun _ =>
  pure common

public theorem csrOffset_sub {n : ℕ} (adj : Fin n → List (Fin n)) (u : Fin n) :
    csrOffset adj (u.val + 1) - csrOffset adj u.val = (adj u).length := by
  have h := csrOffset_succ adj u.isLt
  simp only [Fin.eta] at h
  omega

public theorem count_take_inter_eq {n : ℕ} {l : List (Fin n)} (hnodup : l.Nodup)
    (P : Fin n → Prop) [DecidablePred P] (k : ℕ) :
    ((l.take k).filter (fun x => decide (P x))).length =
      (Finset.univ.filter (fun x : Fin n => x ∈ l.take k ∧ P x)).card := by
  have hnd : (l.take k).Nodup := hnodup.take
  have h1 : ((l.take k).filter (fun x => decide (P x))).toFinset =
      Finset.univ.filter (fun x : Fin n => x ∈ l.take k ∧ P x) := by
    ext x
    simp
  rw [← h1, List.toFinset_card_of_nodup (hnd.filter _)]

/-- Specification of `countCommonNeighborsProg`:
given CSR adjacency representation of `G` at `(offBase, edgeBase)` and a disjoint zeroed
`mark` array of length `n` at `markBase`, returns `|(G.neighborFinset u ∩ G.neighborFinset v)|`,
restores the RAM state identically (`s' = s`), and uses at most `4 + 4 * deg(u) + 2 * deg(v)`
memory operations. -/
public theorem countCommonNeighborsProg_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {adj : Fin n → List (Fin n)} (hA : AdjListRepresents adj G)
    {offBase edgeBase markBase : ℕ} {s : Memory.State}
    (hcsr : CSRAt adj offBase edgeBase s.mem)
    (hdisj_edge : ∀ e < csrOffset adj n, ∀ w < n, edgeBase + e ≠ markBase + w)
    (hzero : ∀ w < n, s.mem (markBase + w) = 0)
    (u v : Fin n) :
    (Memory.spec 0).clientResult s
        (countCommonNeighborsProg offBase edgeBase markBase u.val v.val) =
      (G.neighborFinset u ∩ G.neighborFinset v).card ∧
    (Memory.spec 0).clientState s
        (countCommonNeighborsProg offBase edgeBase markBase u.val v.val) = s ∧
    memoryCost (countCommonNeighborsProg offBase edgeBase markBase u.val v.val) s ≤
      4 + 4 * G.degree u + 2 * G.degree v := by
  have hstartU : s.mem (offBase + u.val) = csrOffset adj u.val := hcsr.1 u.val (le_of_lt u.isLt)
  have hendU : s.mem (offBase + (u.val + 1)) = csrOffset adj (u.val + 1) := hcsr.1 _ u.isLt
  have hstartV : s.mem (offBase + v.val) = csrOffset adj v.val := hcsr.1 v.val (le_of_lt v.isLt)
  have hendV : s.mem (offBase + (v.val + 1)) = csrOffset adj (v.val + 1) := hcsr.1 _ v.isLt
  have hlenU : csrOffset adj (u.val + 1) - csrOffset adj u.val = (adj u).length :=
    csrOffset_sub adj u
  have hlenV : csrOffset adj (v.val + 1) - csrOffset adj v.val = (adj v).length :=
    csrOffset_sub adj v
  have hdegU : (adj u).length = G.degree u := hA.length_adj_eq_degree u
  have hdegV : (adj v).length = G.degree v := hA.length_adj_eq_degree v
  have hedge_lt : ∀ (x : Fin n) (k : ℕ), k < (adj x).length →
      csrOffset adj x.val + k < csrOffset adj n := by
    intro x k hk
    have h1 := csrOffset_succ adj x.isLt
    simp only [Fin.eta] at h1
    have h2 := csrOffset_mono adj (by omega : x.val + 1 ≤ n)
    omega
  -- Step 1: Mark loop
  let markBody : ℕ → Memory.Prog Unit := fun idx =>
    Memory.read (edgeBase + idx) >>= fun w => Memory.write (markBase + w) 1
  have hmark := forRangeProg_inv (csrOffset adj u.val) (adj u).length markBody
    (fun i t =>
      t.frontier = s.frontier ∧
      (∀ a, (∀ w < n, a ≠ markBase + w) → t.mem a = s.mem a) ∧
      (∀ w : Fin n, t.mem (markBase + w.val) = if w ∈ (adj u).take i then 1 else 0))
    (fun _ => 2)
    (fun i hi t ⟨hfr, hout, hmk⟩ => by
      have hidx_lt : csrOffset adj u.val + i < csrOffset adj n := hedge_lt u i hi
      have hread : t.mem (edgeBase + (csrOffset adj u.val + i)) = ((adj u)[i]'hi).val := by
        rw [hout _ (fun w hw => hdisj_edge _ hidx_lt w hw), ← Nat.add_assoc]
        exact hcsr.2 u i hi
      have hst : (Memory.spec 0).clientState t (markBody (csrOffset adj u.val + i)) =
          ⟨Function.update t.mem (markBase + ((adj u)[i]'hi).val) 1, t.frontier⟩ := by
        dsimp only [markBody]
        rw [clientState_bind_read, hread, clientState_write]
      refine ⟨?_, ?_⟩
      · rw [hst]
        refine ⟨hfr, fun a ha => ?_, fun w => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (ha _ ((adj u)[i]'hi).isLt), hout a ha]
        · dsimp only
          simp only [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]
          by_cases hw : w = (adj u)[i]'hi
          · subst hw; simp [Function.update_self]
          · have hne : markBase + w.val ≠ markBase + ((adj u)[i]'hi).val := by
              intro h; exact hw (Fin.ext (by omega))
            rw [Function.update_of_ne hne, hmk w]
            simp [hw]
      · dsimp only [markBody]
        rw [memoryCost_bind', memoryCost_read, memoryCost_write])
    (s := s)
    ⟨rfl, fun _ _ => rfl, fun w => by simp [hzero w.val w.isLt]⟩
  set s₁ := (Memory.spec 0).clientState s
    (forRangeProg (csrOffset adj u.val) (adj u).length markBody)
  obtain ⟨⟨hfr₁, hout₁, hmk₁⟩, hcost₁⟩ := hmark
  -- Step 2: Count loop
  let countBody : ℕ → ℕ → Memory.Prog ℕ := fun idx acc =>
    Memory.read (edgeBase + idx) >>= fun w =>
    Memory.read (markBase + w) >>= fun m => pure (acc + m)
  have hcount := forRangeFoldProg_inv (csrOffset adj v.val) (adj v).length 0 countBody
    (fun j acc t =>
      t = s₁ ∧
      acc = ((adj v).take j).countP (fun w => decide (w ∈ adj u)))
    (fun _ => 2)
    (fun j hj acc t ⟨ht, hacc⟩ => by
      subst ht
      have hidx_lt : csrOffset adj v.val + j < csrOffset adj n := hedge_lt v j hj
      have hread : s₁.mem (edgeBase + (csrOffset adj v.val + j)) = ((adj v)[j]'hj).val := by
        rw [hout₁ _ (fun w hw => hdisj_edge _ hidx_lt w hw), ← Nat.add_assoc]
        exact hcsr.2 v j hj
      have hmk_w : s₁.mem (markBase + ((adj v)[j]'hj).val) =
          if (adj v)[j]'hj ∈ adj u then 1 else 0 := by
        simpa [List.take_length] using hmk₁ ((adj v)[j]'hj)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · dsimp only [countBody]
        rw [clientState_bind_read, clientState_bind_read]; rfl
      · dsimp only [countBody]
        rw [clientResult_bind_read, hread, clientResult_bind_read, hmk_w, clientResult_pure_eq,
          List.take_succ_eq_append_getElem hj, List.countP_append, List.countP_singleton, hacc]
        by_cases hmem : (adj v)[j]'hj ∈ adj u <;> simp [hmem]
      · dsimp only [countBody]
        rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read, memoryCost_pure])
    (s := s₁)
    ⟨rfl, by simp⟩
  set common := (Memory.spec 0).clientResult s₁
    (forRangeFoldProg (csrOffset adj v.val) (adj v).length 0 countBody)
  set s₂ := (Memory.spec 0).clientState s₁
    (forRangeFoldProg (csrOffset adj v.val) (adj v).length 0 countBody)
  obtain ⟨⟨hs₂, hcommon⟩, hcost₂⟩ := hcount
  -- Step 3: Unmark loop
  let unmarkBody : ℕ → Memory.Prog Unit := fun idx =>
    Memory.read (edgeBase + idx) >>= fun w => Memory.write (markBase + w) 0
  have hunmark := forRangeProg_inv (csrOffset adj u.val) (adj u).length unmarkBody
    (fun i t =>
      t.frontier = s.frontier ∧
      (∀ a, (∀ w < n, a ≠ markBase + w) → t.mem a = s.mem a) ∧
      (∀ w : Fin n, t.mem (markBase + w.val) =
        if w ∈ (adj u).drop i then 1 else 0))
    (fun _ => 2)
    (fun i hi t ⟨hfr, hout, hmk⟩ => by
      have hidx_lt : csrOffset adj u.val + i < csrOffset adj n := hedge_lt u i hi
      have hread : t.mem (edgeBase + (csrOffset adj u.val + i)) = ((adj u)[i]'hi).val := by
        rw [hout _ (fun w hw => hdisj_edge _ hidx_lt w hw), ← Nat.add_assoc]
        exact hcsr.2 u i hi
      have hst : (Memory.spec 0).clientState t (unmarkBody (csrOffset adj u.val + i)) =
          ⟨Function.update t.mem (markBase + ((adj u)[i]'hi).val) 0, t.frontier⟩ := by
        dsimp only [unmarkBody]
        rw [clientState_bind_read, hread, clientState_write]
      refine ⟨?_, ?_⟩
      · rw [hst]
        refine ⟨hfr, fun a ha => ?_, fun w => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (ha _ ((adj u)[i]'hi).isLt), hout a ha]
        · dsimp only
          have hdrop : (adj u).drop i = (adj u)[i]'hi :: (adj u).drop (i + 1) :=
            List.drop_eq_getElem_cons hi
          have hnd_drop : ((adj u).drop i).Nodup := (hA.nodup u).drop
          rw [hdrop, List.nodup_cons] at hnd_drop
          by_cases hw : w = (adj u)[i]'hi
          · subst hw
            rw [Function.update_self]
            simp [hnd_drop.1]
          · have hne : markBase + w.val ≠ markBase + ((adj u)[i]'hi).val := by
              intro h; exact hw (Fin.ext (by omega))
            rw [Function.update_of_ne hne, hmk w, hdrop]
            simp only [List.mem_cons, hw, false_or]
      · dsimp only [unmarkBody]
        rw [memoryCost_bind', memoryCost_read, memoryCost_write])
    (s := s₂)
    ⟨hs₂ ▸ hfr₁, hs₂ ▸ hout₁, fun w => by
      rw [hs₂]; simpa [List.take_length] using hmk₁ w⟩
  set s₃ := (Memory.spec 0).clientState s₂
    (forRangeProg (csrOffset adj u.val) (adj u).length unmarkBody)
  obtain ⟨⟨hfr₃, hout₃, hmk₃⟩, hcost₃⟩ := hunmark
  have hs₃_eq : s₃ = s := by
    ext a
    · by_cases ha : ∃ w < n, a = markBase + w
      · rcases ha with ⟨w, hw, rfl⟩
        have h0 := hzero w hw
        have h3 := hmk₃ ⟨w, hw⟩
        simp only [List.drop_length, List.not_mem_nil, ↓reduceIte] at h3
        exact h3.trans h0.symm
      · push Not at ha
        exact hout₃ a ha
    · exact hfr₃
  have hcommon_eq : common = (G.neighborFinset u ∩ G.neighborFinset v).card := by
    rw [hcommon, List.take_length, List.countP_eq_length_filter]
    have hcard := count_take_inter_eq (hA.nodup v) (fun w => w ∈ adj u) (adj v).length
    rw [List.take_length] at hcard
    rw [hcard]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, hA.mem_adj_iff]
    exact and_comm
  have hres : (Memory.spec 0).clientResult s
      (countCommonNeighborsProg offBase edgeBase markBase u.val v.val) = common := by
    unfold countCommonNeighborsProg
    rw [clientResult_bind_read, hstartU, clientResult_bind_read, hendU,
      clientResult_bind_read, hstartV, clientResult_bind_read, hendV, hlenU, hlenV,
      clientResult_bind_eq, clientResult_bind_eq, clientResult_bind_eq, clientResult_pure_eq]
  have hst : (Memory.spec 0).clientState s
      (countCommonNeighborsProg offBase edgeBase markBase u.val v.val) = s₃ := by
    unfold countCommonNeighborsProg
    rw [clientState_bind_read, hstartU, clientState_bind_read, hendU,
      clientState_bind_read, hstartV, clientState_bind_read, hendV, hlenU, hlenV,
      clientState_bind_eq, clientState_bind_eq, clientState_bind_eq, clientState_pure_eq]
  have hcost : memoryCost (countCommonNeighborsProg offBase edgeBase markBase u.val v.val) s ≤
      4 + 4 * G.degree u + 2 * G.degree v := by
    unfold countCommonNeighborsProg
    rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hstartU,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hendU,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hstartV,
      memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hendV, hlenU, hlenV,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_pure]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcost₁ hcost₂ hcost₃
    change 1 + (1 + (1 + (1 + (memoryCost (forRangeProg (csrOffset adj u.val) (adj u).length
      markBody) s + (memoryCost (forRangeFoldProg (csrOffset adj v.val) (adj v).length 0
      countBody) s₁ + (memoryCost (forRangeProg (csrOffset adj u.val) (adj u).length
      unmarkBody) s₂ + 0)))))) ≤ _
    omega
  exact ⟨hres.trans hcommon_eq, hst.trans hs₃_eq, hcost⟩

end CommonNeighborsSubroutine

section OfflinePrecomputePhases

/-- Indexing sum over a duplicate-free list equals the `Finset` sum over `l.toFinset`. -/
public theorem sum_range_getElem_eq_sum_toFinset {α : Type*} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (f : α → ℕ) :
    (∑ j ∈ Finset.range l.length, if hj : j < l.length then f (l[j]'hj) else 0) =
      ∑ v ∈ l.toFinset, f v := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    have hstep : (∑ j ∈ Finset.range (tl.length + 1),
          if hj : j < tl.length + 1 then f ((a :: tl)[j]'hj) else 0) =
        f a + ∑ j ∈ Finset.range tl.length, if hj : j < tl.length then f (tl[j]'hj) else 0 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero, Nat.add_lt_add_iff_right,
        List.getElem_cons_succ, add_comm]
    change (∑ j ∈ Finset.range (tl.length + 1),
        if hj : j < tl.length + 1 then f ((a :: tl)[j]'hj) else 0) = _
    rw [hstep, ih hnd.2, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1)]

/-- Agreement characterization in terms of degree sum and common-neighbor count. -/
public theorem isEpsAgreement_of_common_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {ε : ℝ} {u v : Fin n} (hadj : G.Adj u v) :
    ((G.degree u + G.degree v - 2 * (G.neighborFinset u ∩ G.neighborFinset v).card : ℕ) : ℝ) /
        ((max (G.degree u) (G.degree v) : ℕ) : ℝ) < ε ↔
      IsEpsAgreement G ε u v := by
  rw [isEpsAgreement_iff, nonAgreement_eq, card_symmDiff_neighborFinset_eq G u v]
  exact ⟨fun h => ⟨hadj, h⟩, fun h => h.2⟩

/-- Phase 1 of offline `CorrelationClustering`: computes `agreeCount G ε u` for every vertex
`u ∈ Fin n` and stores it at `agreeCntBase + u`. -/
public noncomputable def computeAgreeCountsProg (n offBase edgeBase markBase agreeCntBase : ℕ)
    (ε : ℝ) : Memory.Prog Unit := by
  classical
  exact forRangeProg 0 n fun u =>
    Memory.read (offBase + u) >>= fun startU =>
    Memory.read (offBase + (u + 1)) >>= fun endU =>
    let degU := endU - startU
    forRangeFoldProg startU degU 0 (fun idx acc =>
      Memory.read (edgeBase + idx) >>= fun v =>
      Memory.read (offBase + v) >>= fun startV =>
      Memory.read (offBase + (v + 1)) >>= fun endV =>
      let degV := endV - startV
      countCommonNeighborsProg offBase edgeBase markBase u v >>= fun common =>
      let sym := degU + degV - 2 * common
      let inc := if ((sym : ℝ) / ((max degU degV : ℕ) : ℝ) < ε) then 1 else 0
      pure (acc + inc)) >>= fun cnt =>
    Memory.write (agreeCntBase + u) cnt

/-- Phase 2 of offline `CorrelationClustering`: computes `IsEpsLight G ε u` for every vertex
`u ∈ Fin n` and stores `1` (light) or `0` (heavy) at `isLightBase + u`. -/
public noncomputable def computeLightnessProg (n offBase agreeCntBase isLightBase : ℕ)
    (ε : ℝ) : Memory.Prog Unit := by
  classical
  exact forRangeProg 0 n fun u =>
    Memory.read (offBase + u) >>= fun startU =>
    Memory.read (offBase + (u + 1)) >>= fun endU =>
    Memory.read (agreeCntBase + u) >>= fun cnt =>
    let degU := endU - startU
    let flag := if ((cnt : ℝ) < ε * (degU : ℝ)) then 1 else 0
    Memory.write (isLightBase + u) flag

public theorem computeAgreeCountsProg_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {adj : Fin n → List (Fin n)} (hA : AdjListRepresents adj G)
    {offBase edgeBase markBase agreeCntBase : ℕ} {s : Memory.State} {ε : ℝ}
    (hcsr : CSRAt adj offBase edgeBase s.mem)
    (hoff_lt : offBase + (n + 1) ≤ markBase)
    (hedge_lt : edgeBase + csrOffset adj n ≤ markBase)
    (hmark_lt : markBase + n ≤ agreeCntBase)
    (hzero : ∀ w < n, s.mem (markBase + w) = 0) :
    let s' := (Memory.spec 0).clientState s
      (computeAgreeCountsProg n offBase edgeBase markBase agreeCntBase ε)
    s'.frontier = s.frontier ∧
    (∀ a, (∀ u < n, a ≠ agreeCntBase + u) → s'.mem a = s.mem a) ∧
    (∀ u : Fin n, s'.mem (agreeCntBase + u.val) = agreeCount G ε u) ∧
    memoryCost (computeAgreeCountsProg n offBase edgeBase markBase agreeCntBase ε) s ≤
      3 * n + 7 * ∑ u : Fin n, G.degree u +
        4 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) := by
  classical
  have hdisj_edge : ∀ e < csrOffset adj n, ∀ w < n, edgeBase + e ≠ markBase + w := by
    intro e he w hw; omega
  let outerBody : ℕ → Memory.Prog Unit := fun u =>
    Memory.read (offBase + u) >>= fun startU =>
    Memory.read (offBase + (u + 1)) >>= fun endU =>
    let degU := endU - startU
    forRangeFoldProg startU degU 0 (fun idx acc =>
      Memory.read (edgeBase + idx) >>= fun v =>
      Memory.read (offBase + v) >>= fun startV =>
      Memory.read (offBase + (v + 1)) >>= fun endV =>
      let degV := endV - startV
      countCommonNeighborsProg offBase edgeBase markBase u v >>= fun common =>
      let sym := degU + degV - 2 * common
      let inc := if ((sym : ℝ) / ((max degU degV : ℕ) : ℝ) < ε) then 1 else 0
      pure (acc + inc)) >>= fun cnt =>
    Memory.write (agreeCntBase + u) cnt
  have hmain := forRangeProg_inv 0 n outerBody
    (fun k t =>
      t.frontier = s.frontier ∧
      (∀ a, (∀ u < n, a ≠ agreeCntBase + u) → t.mem a = s.mem a) ∧
      (∀ u : Fin n, u.val < k → t.mem (agreeCntBase + u.val) = agreeCount G ε u))
    (fun i => if hi : i < n then
      3 + 7 * G.degree ⟨i, hi⟩ +
        4 * ∑ v ∈ G.neighborFinset ⟨i, hi⟩, (G.degree ⟨i, hi⟩ + G.degree v) else 0)
    (fun i hi t ⟨hfr, hout, hdone⟩ => by
      simp only [Nat.zero_add, hi, ↓reduceDIte]
      let u : Fin n := ⟨i, hi⟩
      have hcsr_t : CSRAt adj offBase edgeBase t.mem := by
        refine ⟨fun x hx => ?_, fun x k hk => ?_⟩
        · rw [hout _ (fun z hz => by omega)]; exact hcsr.1 x hx
        · have hk_lt : csrOffset adj x.val + k < csrOffset adj n := by
            have h1 := csrOffset_succ adj x.isLt
            simp only [Fin.eta] at h1
            have h2 := csrOffset_mono adj (by omega : x.val + 1 ≤ n)
            omega
          rw [Nat.add_assoc, hout _ (fun z hz => by omega), ← Nat.add_assoc]
          exact hcsr.2 x k hk
      have hzero_t : ∀ w < n, t.mem (markBase + w) = 0 := fun w hw => by
        rw [hout _ (fun z hz => by omega)]; exact hzero w hw
      have hstartU : t.mem (offBase + i) = csrOffset adj i := hcsr_t.1 i (le_of_lt hi)
      have hendU : t.mem (offBase + (i + 1)) = csrOffset adj (i + 1) := hcsr_t.1 _ hi
      have hlenU : csrOffset adj (i + 1) - csrOffset adj i = (adj u).length :=
        csrOffset_sub adj u
      have hdegU : (adj u).length = G.degree u := hA.length_adj_eq_degree u
      let innerBody : ℕ → ℕ → Memory.Prog ℕ := fun idx acc =>
        Memory.read (edgeBase + idx) >>= fun v =>
        Memory.read (offBase + v) >>= fun startV =>
        Memory.read (offBase + (v + 1)) >>= fun endV =>
        let degV := endV - startV
        countCommonNeighborsProg offBase edgeBase markBase i v >>= fun common =>
        let sym := (adj u).length + degV - 2 * common
        let inc := if ((sym : ℝ) / ((max (adj u).length degV : ℕ) : ℝ) < ε) then 1 else 0
        pure (acc + inc)
      have hinner := forRangeFoldProg_inv (csrOffset adj i) (adj u).length 0 innerBody
        (fun j acc t' =>
          t = t' ∧
          acc = ((adj u).take j).countP (fun v => decide (IsEpsAgreement G ε u v)))
        (fun j => if hj : j < (adj u).length then
          7 + 4 * G.degree u + 2 * G.degree ((adj u)[j]'hj) else 0)
        (fun j hj acc t' ⟨ht', hacc⟩ => by
          rcases ht' with rfl
          simp only [hj, ↓reduceDIte]
          let v : Fin n := (adj u)[j]'hj
          have huv : G.Adj u v := (hA.mem_adj_iff u v).mp (List.getElem_mem hj)
          have hread_v : t.mem (edgeBase + (csrOffset adj i + j)) = v.val := by
            rw [← Nat.add_assoc]; exact hcsr_t.2 u j hj
          have hstartV : t.mem (offBase + v.val) = csrOffset adj v.val :=
            hcsr_t.1 v.val (le_of_lt v.isLt)
          have hendV : t.mem (offBase + (v.val + 1)) = csrOffset adj (v.val + 1) :=
            hcsr_t.1 _ v.isLt
          have hlenV : csrOffset adj (v.val + 1) - csrOffset adj v.val = (adj v).length :=
            csrOffset_sub adj v
          have hdegV : (adj v).length = G.degree v := hA.length_adj_eq_degree v
          have hcc := countCommonNeighborsProg_spec hA hcsr_t hdisj_edge hzero_t u v
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · dsimp only [innerBody]
            rw [clientState_bind_read, hread_v, clientState_bind_read, hstartV,
              clientState_bind_read, hendV, clientState_bind_eq, hcc.2.1, clientState_pure_eq]
          · dsimp only [innerBody]
            rw [clientResult_bind_read, hread_v, clientResult_bind_read, hstartV,
              clientResult_bind_read, hendV, clientResult_bind_eq, hcc.1, hcc.2.1,
              clientResult_pure_eq, hlenV, hdegU, hdegV, hacc,
              List.take_succ_eq_append_getElem hj, List.countP_append, List.countP_singleton]
            classical
            have hiff := isEpsAgreement_of_common_iff (ε := ε) huv
            by_cases hag : IsEpsAgreement G ε u v
            · have h1 := hiff.mpr hag
              dsimp only [v] at hag h1 ⊢
              simp only [h1, hag, decide_true, ↓reduceIte]
            · have hnot : ¬ (((G.degree u + G.degree v -
                  2 * (G.neighborFinset u ∩ G.neighborFinset v).card : ℕ) : ℝ) /
                  ((max (G.degree u) (G.degree v) : ℕ) : ℝ) < ε) := fun h => hag (hiff.mp h)
              dsimp only [v] at hag hnot ⊢
              simp only [hnot, hag, decide_false, Bool.false_eq_true, ↓reduceIte]
          · dsimp only [innerBody]
            rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hread_v,
              memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hstartV,
              memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hendV,
              memoryCost_bind', hcc.2.1, memoryCost_pure]
            have hc := hcc.2.2
            dsimp only [u, v] at hc ⊢
            omega)
        (s := t)
        ⟨rfl, by simp⟩
      obtain ⟨⟨hst_in, hres_in⟩, hcost_in⟩ := hinner
      have hcnt_eq : (Memory.spec 0).clientResult t
          (forRangeFoldProg (csrOffset adj i) (adj u).length 0 innerBody) =
          agreeCount G ε u := by
        classical
        rw [hres_in, List.take_length, List.countP_eq_length_filter]
        have hcard := count_take_inter_eq (hA.nodup u) (fun v => IsEpsAgreement G ε u v)
          (adj u).length
        rw [List.take_length] at hcard
        rw [hcard, agreeCount_eq_card]
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_agreeFinset, hA.mem_adj_iff]
        exact ⟨fun h => h.2, fun h => ⟨isEpsAgreement_adj h, h⟩⟩
      have hout_st : (Memory.spec 0).clientState t (outerBody i) =
          ⟨Function.update t.mem (agreeCntBase + i) (agreeCount G ε u), t.frontier⟩ := by
        dsimp only [outerBody]
        rw [clientState_bind_read, hstartU, clientState_bind_read, hendU, hlenU,
          clientState_bind_eq, hcnt_eq, ← hst_in, clientState_write]
      refine ⟨?_, ?_⟩
      · rw [hout_st]
        refine ⟨hfr, fun a ha => ?_, fun w hw => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (ha i hi), hout a ha]
        · dsimp only
          by_cases hwi : w.val = i
          · have hwu : w = u := Fin.ext hwi
            subst hwu
            rw [Function.update_self]
          · have hne : agreeCntBase + w.val ≠ agreeCntBase + i := by omega
            rw [Function.update_of_ne hne]
            exact hdone w (by omega)
      · dsimp only [outerBody]
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hstartU,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hendU, hlenU,
          memoryCost_bind', ← hst_in, memoryCost_write]
        have hsum_deg : ∑ j ∈ Finset.range (adj u).length,
            (if hj : j < (adj u).length then
              7 + 4 * G.degree u + 2 * G.degree ((adj u)[j]'hj) else 0) ≤
            7 * G.degree u + 4 * ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) := by
          have hstep1 : ∑ j ∈ Finset.range (adj u).length,
              (if hj : j < (adj u).length then
                7 + 4 * G.degree u + 2 * G.degree ((adj u)[j]'hj) else 0) ≤
              ∑ j ∈ Finset.range (adj u).length,
                (if hj : j < (adj u).length then
                  7 + 4 * (G.degree u + G.degree ((adj u)[j]'hj)) else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs <;> omega
          have hstep2 : ∑ j ∈ Finset.range (adj u).length,
              (if hj : j < (adj u).length then
                7 + 4 * (G.degree u + G.degree ((adj u)[j]'hj)) else 0) =
              ∑ v ∈ G.neighborFinset u, (7 + 4 * (G.degree u + G.degree v)) := by
            rw [sum_range_getElem_eq_sum_toFinset (adj u) (hA.nodup u)
              (fun v => 7 + 4 * (G.degree u + G.degree v))]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext v
            simp [SimpleGraph.mem_neighborFinset, hA.mem_adj_iff]
          rw [hstep2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            SimpleGraph.card_neighborFinset_eq_degree, ← Finset.mul_sum] at hstep1
          omega
        dsimp only [u] at hsum_deg hcost_in ⊢
        change 1 + (1 + (memoryCost (forRangeFoldProg (csrOffset adj i) (adj ⟨i, hi⟩).length 0
          innerBody) t + 1)) ≤ _
        omega)
    (s := s)
    ⟨rfl, fun _ _ => rfl, fun _ h => by omega⟩
  obtain ⟨⟨hfr, hout, hdone⟩, hcost⟩ := hmain
  refine ⟨hfr, hout, fun u => hdone u u.isLt, ?_⟩
  have hsum_fin : ∑ i ∈ Finset.range n,
      (if hi : i < n then
        3 + 7 * G.degree ⟨i, hi⟩ +
          4 * ∑ v ∈ G.neighborFinset ⟨i, hi⟩, (G.degree ⟨i, hi⟩ + G.degree v) else 0) =
      3 * n + 7 * ∑ u : Fin n, G.degree u +
        4 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v) := by
    rw [← Finset.sum_fin_eq_sum_range (fun u : Fin n =>
      3 + 7 * G.degree u + 4 * ∑ v ∈ G.neighborFinset u, (G.degree u + G.degree v))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  exact hsum_fin ▸ hcost

public theorem computeLightnessProg_spec {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {adj : Fin n → List (Fin n)} (hA : AdjListRepresents adj G)
    {offBase edgeBase agreeCntBase isLightBase : ℕ} {s : Memory.State} {ε : ℝ}
    (hcsr : CSRAt adj offBase edgeBase s.mem)
    (hoff_lt : offBase + (n + 1) ≤ isLightBase)
    (hagree_lt : agreeCntBase + n ≤ isLightBase)
    (hagree : ∀ u : Fin n, s.mem (agreeCntBase + u.val) = agreeCount G ε u) :
    let s' := (Memory.spec 0).clientState s
      (computeLightnessProg n offBase agreeCntBase isLightBase ε)
    s'.frontier = s.frontier ∧
    (∀ a, (∀ u < n, a ≠ isLightBase + u) → s'.mem a = s.mem a) ∧
    (∀ u : Fin n, s'.mem (isLightBase + u.val) = 1 ↔ IsEpsLight G ε u) ∧
    memoryCost (computeLightnessProg n offBase agreeCntBase isLightBase ε) s ≤ 4 * n := by
  classical
  let body : ℕ → Memory.Prog Unit := fun u =>
    Memory.read (offBase + u) >>= fun startU =>
    Memory.read (offBase + (u + 1)) >>= fun endU =>
    Memory.read (agreeCntBase + u) >>= fun cnt =>
    let degU := endU - startU
    let flag := if ((cnt : ℝ) < ε * (degU : ℝ)) then 1 else 0
    Memory.write (isLightBase + u) flag
  have hmain := forRangeProg_inv 0 n body
    (fun k t =>
      t.frontier = s.frontier ∧
      (∀ a, (∀ u < n, a ≠ isLightBase + u) → t.mem a = s.mem a) ∧
      (∀ u : Fin n, u.val < k → (t.mem (isLightBase + u.val) = 1 ↔ IsEpsLight G ε u)))
    (fun _ => 4)
    (fun i hi t ⟨hfr, hout, hdone⟩ => by
      simp only [Nat.zero_add]
      let u : Fin n := ⟨i, hi⟩
      have hstartU : t.mem (offBase + i) = csrOffset adj i := by
        rw [hout _ (fun z hz => by omega)]; exact hcsr.1 i (le_of_lt hi)
      have hendU : t.mem (offBase + (i + 1)) = csrOffset adj (i + 1) := by
        rw [hout _ (fun z hz => by omega)]; exact hcsr.1 _ hi
      have hcnt : t.mem (agreeCntBase + i) = agreeCount G ε u := by
        rw [hout _ (fun z hz => by omega)]; exact hagree u
      have hdegU : csrOffset adj (i + 1) - csrOffset adj i = G.degree u :=
        (csrOffset_sub adj u).trans (hA.length_adj_eq_degree u)
      have hst : (Memory.spec 0).clientState t (body i) =
          ⟨Function.update t.mem (isLightBase + i)
            (if ((agreeCount G ε u : ℝ) < ε * (G.degree u : ℝ)) then 1 else 0),
           t.frontier⟩ := by
        dsimp only [body]
        rw [clientState_bind_read, hstartU, clientState_bind_read, hendU,
          clientState_bind_read, hcnt, hdegU, clientState_write]
      refine ⟨?_, ?_⟩
      · rw [hst]
        refine ⟨hfr, fun a ha => ?_, fun w hw => ?_⟩
        · dsimp only
          rw [Function.update_of_ne (ha i hi), hout a ha]
        · dsimp only
          by_cases hwi : w.val = i
          · have hwu : w = u := Fin.ext hwi
            subst hwu
            rw [Function.update_self, isEpsLight_iff]
            classical
            split_ifs with h <;> simp [h]
          · have hne : isLightBase + w.val ≠ isLightBase + i := by omega
            rw [Function.update_of_ne hne]
            exact hdone w (by omega)
      · dsimp only [body]
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_write])
    (s := s)
    ⟨rfl, fun _ _ => rfl, fun _ h => by omega⟩
  obtain ⟨⟨hfr, hout, hdone⟩, hcost⟩ := hmain
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcost
  refine ⟨hfr, hout, fun u => hdone u u.isLt, ?_⟩
  change memoryCost (forRangeProg 0 n body) s ≤ 4 * n
  omega

/-- Joint non-vacuity witness for `thm_offline_corr_clustering_complexity_time_space`: every finite
graph `G : SimpleGraph (Fin n)` admits an adjacency-list representation `adj` and a `Memory.State`
satisfying `CSRAt adj offBase edgeBase s.mem` laid out strictly below `s.frontier`. -/
public theorem exists_csr_state {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (adj : Fin n → List (Fin n)) (offBase edgeBase : ℕ) (s : Memory.State),
      AdjListRepresents adj G ∧
      CSRAt adj offBase edgeBase s.mem ∧
      offBase + (n + 1) ≤ s.frontier ∧
      edgeBase + csrOffset adj n ≤ s.frontier := by
  classical
  obtain ⟨adj, hA⟩ := exists_adjListRepresents G
  let numE := csrOffset adj n
  let offBase := 0
  let edgeBase := n + 1
  let fr := n + 1 + numE
  let edgeVal : ℕ → ℕ := fun e =>
    if h : ∃ p : Fin n × ℕ, p.2 < (adj p.1).length ∧ csrOffset adj p.1.val + p.2 = e then
      ((adj (Classical.choose h).1)[(Classical.choose h).2]'(Classical.choose_spec h).1).val
    else 0
  have hedgeVal_spec : ∀ (i : Fin n) (k : ℕ) (hk : k < (adj i).length),
      edgeVal (csrOffset adj i.val + k) = ((adj i)[k]'hk).val := by
    intro i k hk
    have hex : ∃ p : Fin n × ℕ,
        p.2 < (adj p.1).length ∧ csrOffset adj p.1.val + p.2 = csrOffset adj i.val + k :=
      ⟨(i, k), hk, rfl⟩
    dsimp only [edgeVal]
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    have h1 : (Classical.choose hex).1.val = i.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm1 := csrOffset_succ adj (Classical.choose hex).1.isLt
        simp only [Fin.eta] at hm1
        have hm2 := csrOffset_mono adj (by omega : (Classical.choose hex).1.val + 1 ≤ i.val)
        omega
      · have hm1 := csrOffset_succ adj i.isLt
        simp only [Fin.eta] at hm1
        have hm2 := csrOffset_mono adj (by omega : i.val + 1 ≤ (Classical.choose hex).1.val)
        omega
    have hp1 : (Classical.choose hex).1 = i := Fin.ext h1
    have hp2 : (Classical.choose hex).2 = k := by
      have h2 := hspec.2; rw [hp1] at h2; omega
    have hget :
        (adj (Classical.choose hex).1)[(Classical.choose hex).2]'hspec.1 = (adj i)[k]'hk := by
      simp only [hp1, hp2]
    exact congrArg Fin.val hget
  let mem : ℕ → ℕ := fun a =>
    if a < edgeBase then csrOffset adj a else edgeVal (a - edgeBase)
  refine ⟨adj, offBase, edgeBase, ⟨mem, fr⟩, hA, ⟨?_, ?_⟩,
    by dsimp only [offBase, fr]; omega, by dsimp only [edgeBase, fr, numE]; omega⟩
  · intro i hi
    dsimp only [mem, offBase, edgeBase]
    rw [Nat.zero_add, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  · intro i k hk
    dsimp only [mem, edgeBase]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    have hsub : n + 1 + csrOffset adj i.val + k - (n + 1) = csrOffset adj i.val + k := by omega
    rw [hsub]
    exact hedgeVal_spec i k hk

end OfflinePrecomputePhases

end Papers.arxiv_2211_07000
