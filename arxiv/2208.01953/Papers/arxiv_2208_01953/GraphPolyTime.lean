module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import Papers.arxiv_2208_01953.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Bitwise
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Polynomial-Time and FPT Graph Primitives

Executable, polynomial-time-certified graph algorithms on `Cslib.Complexity.Graph` used across the
algorithms in `arXiv:2208.01953`:

* Leaf-peeling acyclicity test (`isAcyclicBool`), feedback vertex set test (`isFVSBool`), and
  minimal feedback vertex set test (`isMinimalFVSBool`).
* Breadth-first reachability (`reachableSet`, `reachableBool`).
* Greedy shrinking of any feedback vertex set to an inclusion-minimal feedback vertex set
  (`greedyShrinkFVS`).
* Minimum vertex cover computation (`findMinVertexCover`) in time
  $O(2^{\mathsf{vc}(G)} \cdot (|\mathrm{enc}(G)| + 1)^e)$ via bounded search tree
  (`Cslib.Complexity.VertexCover.foldBranch`).
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### List deduplication and sublist length bounds -/

/-- Deduplicate a list of natural numbers preserving first-occurrence order. -/
def dedupNat (l : List ℕ) : List ℕ :=
  selectDistinct l (List.replicate l.length true)

theorem mem_dedupNat {l : List ℕ} {v : ℕ} : v ∈ dedupNat l ↔ v ∈ l :=
  mem_selectDistinct_replicate

theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup :=
  nodup_selectDistinct _ _

theorem length_dedupNat (l : List ℕ) : (dedupNat l).length = l.toFinset.card :=
  length_selectDistinct_replicate l

theorem length_encList_sublist_le {α : Type} (encA : α ↪ List Bool) {l₁ l₂ : List α}
    (h : l₁.Sublist l₂) : (encList encA l₁).length ≤ (encList encA l₂).length := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih =>
    simp only [encList_cons, List.length_append]
    omega
  | cons_cons _ _ ih =>
    simp only [encList_cons, List.length_append]
    omega

@[fun_prop]
theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  unfold dedupNat
  have hrep : ComputableInPolyTime (fun l : List ℕ => List.replicate l.length true)
      (encList encNat) encBits :=
    (bitsReplicate true).comp (length_list encNat)
  exact (computableInPolyTime_selectDistinct encNat).comp (id'.prod hrep)

/-! ### Leaf-peeling acyclicity test -/

/-- One round of 2-core leaf peeling: keep vertices in `cur` having at least two neighbors in
`cur`. -/
def peelStep (G : Graph) (cur : List ℕ) : List ℕ :=
  cur.filter fun v => decide (2 ≤ (cur.filter fun u => G.adjBool v u).length)

/-- Iterated leaf peeling for `k` rounds starting from `cur`. -/
def peelIter (G : Graph) (cur : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun acc _ => peelStep G acc) cur

/-- Executable acyclicity test on the subgraph induced by `V`: deduplicate `V` and peel leaves
for `|dedup V|` rounds; the induced subgraph is acyclic iff no vertices remain. -/
def isAcyclicBool (G : Graph) (V : List ℕ) : Bool :=
  let U := dedupNat V
  (peelIter G U U.length).isEmpty

private theorem peelStep_sublist (G : Graph) (cur : List ℕ) :
    (peelStep G cur).Sublist cur :=
  List.filter_sublist

private theorem peelIter_sublist (G : Graph) (cur : List ℕ) (k : ℕ) :
    (peelIter G cur k).Sublist cur := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    simp only [peelIter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (peelStep_sublist G _).trans ih

private theorem peelIter_succ (G : Graph) (cur : List ℕ) (k : ℕ) :
    peelIter G cur (k + 1) = peelStep G (peelIter G cur k) := by
  simp only [peelIter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem peelIter_length_le_sub (G : Graph) {U : List ℕ} (hnd : U.Nodup)
    (hacyc : (G.toSimpleGraph.induce {v | v ∈ U}).IsAcyclic) (k : ℕ) :
    (peelIter G U k).length ≤ U.length - k := by
  induction k with
  | zero => simp [peelIter]
  | succ k ih =>
    rw [peelIter_succ]
    set cur := peelIter G U k
    by_cases hcur : cur = []
    · simp [hcur, peelStep]
    · have hsub : cur.Sublist U := peelIter_sublist G U k
      have hcur_nd : cur.Nodup := hnd.sublist hsub
      have hcur_acyc : (G.toSimpleGraph.induce {v | v ∈ cur}).IsAcyclic := by
        refine hacyc.embedding (G.toSimpleGraph.induceHomOfLE fun v hv => hsub.subset hv)
      have : Fintype {v : ℕ // v ∈ cur} := Fintype.ofFinite _
      have : DecidableRel (G.toSimpleGraph.induce {v | v ∈ cur}).Adj :=
        fun u v => decidable_of_iff (G.adjBool u.1 v.1 = true) (G.adjBool_eq_true_iff u.1 v.1)
      have hne : Nonempty {v : ℕ // v ∈ cur} := by
        obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hcur
        exact ⟨⟨a, hl ▸ List.mem_cons_self⟩⟩
      obtain ⟨v, hv⟩ := hcur_acyc.exists_degree_le_one
      have hdeg_eq : (cur.filter fun u => G.adjBool v.1 u).length =
          (G.toSimpleGraph.induce {x | x ∈ cur}).degree v := by
        classical
        rw [SimpleGraph.degree]
        have hflt_nd : (cur.filter fun u => G.adjBool v.1 u).Nodup := hcur_nd.filter _
        rw [← List.toFinset_card_of_nodup hflt_nd]
        refine Finset.card_bij (fun u hu => ⟨u, (List.mem_filter.mp (List.mem_toFinset.mp hu)).1⟩)
          ?_ ?_ ?_
        · intro u hu
          rw [SimpleGraph.mem_neighborFinset]
          have hu' := List.mem_filter.mp (List.mem_toFinset.mp hu)
          exact (G.adjBool_eq_true_iff v.1 u).mp hu'.2
        · intro _ _ _ _ h
          exact congrArg Subtype.val h
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          refine ⟨w.1, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨w.2, (G.adjBool_eq_true_iff v.1 w.1).mpr hw⟩), Subtype.ext rfl⟩
      have hv_not : v.1 ∉ peelStep G cur := by
        simp only [peelStep, List.mem_filter, decide_eq_true_eq, not_and, not_le]
        intro _
        omega
      have hlt : (peelStep G cur).length < cur.length := by
        have hsub2 : (peelStep G cur).toFinset ⊂ cur.toFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx => List.mem_toFinset.mpr
            ((peelStep_sublist G cur).subset (List.mem_toFinset.mp hx)), ?_⟩
          intro hEq
          have hv_mem : v.1 ∈ (peelStep G cur).toFinset := by
            rw [hEq]; exact List.mem_toFinset.mpr v.2
          exact hv_not (List.mem_toFinset.mp hv_mem)
        have hcard_lt := Finset.card_lt_card hsub2
        have hpeel_nd : (peelStep G cur).Nodup := hcur_nd.filter _
        rwa [List.toFinset_card_of_nodup hpeel_nd,
          List.toFinset_card_of_nodup hcur_nd] at hcard_lt
      omega

private theorem mem_peelIter_of_cycle (G : Graph) {U : List ℕ} {u : {v : ℕ // v ∈ U}}
    {c : (G.toSimpleGraph.induce {v | v ∈ U}).Walk u u} (hc : c.IsCycle) (k : ℕ) :
    ∀ w ∈ c.support, w.1 ∈ peelIter G U k := by
  classical
  induction k with
  | zero =>
    intro w _
    exact w.2
  | succ k ih =>
    intro w hw
    rw [peelIter_succ, peelStep, List.mem_filter, decide_eq_true_eq]
    refine ⟨ih w hw, ?_⟩
    let c' := c.rotate w hw
    have hc' : c'.IsCycle := hc.rotate hw
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    cases hce : c' with
    | nil => exact (hc'.ne_nil hce).elim
    | @cons _ x _ h1 rest =>
      have hrest_len : 2 ≤ rest.length := by
        rw [hce, SimpleGraph.Walk.length_cons] at hlen3
        omega
      have hrest_nd : rest.support.Nodup := by
        have hnd := hc'.support_nodup
        rw [hce, SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
        exact hnd
      cases hrev : rest.reverse with
      | nil =>
        have hlen := congrArg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at hlen
        omega
      | @cons _ z _ h2 rest2 =>
        have hrest2_len : 1 ≤ rest2.length := by
          have hlen := congrArg SimpleGraph.Walk.length hrev
          simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen
          omega
        have hrest2_nd : rest2.support.Nodup := by
          have hnd : rest.reverse.support.Nodup := by
            rw [SimpleGraph.Walk.support_reverse]
            exact List.nodup_reverse.mpr hrest_nd
          rw [hrev, SimpleGraph.Walk.support_cons] at hnd
          exact (List.nodup_cons.mp hnd).2
        have hne : x ≠ z := by
          cases hrest2 : rest2 with
          | nil =>
            rw [hrest2, SimpleGraph.Walk.length_nil] at hrest2_len
            omega
          | @cons _ y _ h3 rest3 =>
            rw [hrest2, SimpleGraph.Walk.support_cons] at hrest2_nd
            have hnot : z ∉ rest3.support := (List.nodup_cons.mp hrest2_nd).1
            have hxmem : x ∈ rest3.support := rest3.end_mem_support
            intro hEq
            exact hnot (hEq ▸ hxmem)
        have hx_c' : x ∈ c'.support := by
          rw [hce, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ rest.start_mem_support
        have hz_c' : z ∈ c'.support := by
          have hz_rev : z ∈ rest.reverse.support := by
            rw [hrev, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ rest2.start_mem_support
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz_rev
          rw [hce, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ hz_rev
        have hmem1 : x.1 ∈ (peelIter G U k).filter fun t => G.adjBool w.1 t := by
          refine List.mem_filter.mpr ⟨ih x ?_, (G.adjBool_eq_true_iff w.1 x.1).mpr h1⟩
          exact (c.mem_support_rotate_iff w hw).mp hx_c'
        have hmem2 : z.1 ∈ (peelIter G U k).filter fun t => G.adjBool w.1 t := by
          refine List.mem_filter.mpr ⟨ih z ?_, (G.adjBool_eq_true_iff w.1 z.1).mpr h2⟩
          exact (c.mem_support_rotate_iff w hw).mp hz_c'
        have hval_ne : x.1 ≠ z.1 := fun h => hne (Subtype.ext h)
        have hpair : ({x.1, z.1} : Finset ℕ) ⊆
            ((peelIter G U k).filter fun t => G.adjBool w.1 t).toFinset := by
          intro t ht
          rw [List.mem_toFinset]
          rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact hmem1
          · rw [Finset.mem_singleton.mp ht']; exact hmem2
        have hcard := Finset.card_le_card hpair
        rw [Finset.card_pair hval_ne] at hcard
        exact hcard.trans (List.toFinset_card_le _)

/-- Correctness of `isAcyclicBool`: the leaf-peeling test returns `true` iff `G[V]` is acyclic. -/
theorem isAcyclicBool_eq_true_iff (G : Graph) (V : List ℕ) :
    isAcyclicBool G V = true ↔ (G.toSimpleGraph.induce {v | v ∈ V}).IsAcyclic := by
  let U := dedupNat V
  have hset : {v : ℕ | v ∈ U} = {v : ℕ | v ∈ V} := Set.ext fun _ => mem_dedupNat
  rw [← hset, isAcyclicBool]
  change (peelIter G U U.length).isEmpty = true ↔ _
  rw [List.isEmpty_iff]
  constructor
  · intro hemp u c hc
    have hmem := mem_peelIter_of_cycle G hc U.length u c.start_mem_support
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  · intro hacyc
    have hlen := peelIter_length_le_sub G (nodup_dedupNat V) hacyc U.length
    rw [Nat.sub_self, Nat.le_zero, List.length_eq_zero_iff] at hlen
    exact hlen

@[fun_prop]
theorem computableInPolyTime_peelStep :
    ComputableInPolyTime (fun p : Graph × List ℕ => peelStep p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold peelStep
  refine filterWithInput (snd encGraph (encList encNat)) ?_
  have hcnt : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => (p.1.2.filter fun u => p.1.1.adjBool p.2 u).length)
      (encPair (encPair encGraph (encList encNat)) encNat) encUnary := by
    have hflt : ComputableInPolyTime
        (fun p : (Graph × List ℕ) × ℕ => p.1.2.filter fun u => p.1.1.adjBool p.2 u)
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
      refine filterWithInput ((snd encGraph (encList encNat)).comp (fst _ _)) ?_
      have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encGraph := by
        fun_prop
      have hv : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.1.2)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat := by
        fun_prop
      have hu : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × ℕ => q.2)
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat := by
        fun_prop
      exact Graph.computableInPolyTime_adjBool_comp hG hv hu
    exact (length_list encNat).comp hflt
  exact unary_le.comp ((const 2).prod hcnt)

@[fun_prop]
theorem computableInPolyTime_isAcyclicBool :
    ComputableInPolyTime (fun p : Graph × List ℕ => isAcyclicBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isAcyclicBool peelIter
  have hU : ComputableInPolyTime (fun p : Graph × List ℕ => dedupNat p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by fun_prop
  have hrange : ComputableInPolyTime (fun p : Graph × List ℕ => List.range (dedupNat p.2).length)
      (encPair encGraph (encList encNat)) (encList encUnary) :=
    range.comp ((length_list encNat).comp hU)
  have hstep : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ => peelStep q.1.1 q.1.2)
      (encPair (encPair encGraph (encList encNat)) encUnary) (encList encNat) :=
    computableInPolyTime_peelStep.comp (fst _ _)
  have hfold : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        (List.range (dedupNat p.2).length).foldl (fun acc _ => peelStep p.1 acc) (dedupNat p.2))
      (encPair encGraph (encList encNat)) (encList encNat) := by
    refine foldlWith (par := Prod.fst) (list := fun p => List.range (dedupNat p.2).length)
      (init := fun p => dedupNat p.2) (step := fun G acc _ => peelStep G acc)
      (B := fun p => (encList encNat (dedupNat p.2)).length)
      (by fun_prop) hrange hU hstep hU.polyBounded_length ?_
    intro p i _
    have htake : ((List.range (dedupNat p.2).length).take i).foldl
        (fun acc _ => peelStep p.1 acc) (dedupNat p.2) =
        peelIter p.1 (dedupNat p.2) (min i (dedupNat p.2).length) := by
      rw [List.take_range]; rfl
    rw [htake]
    exact length_encList_sublist_le encNat (peelIter_sublist p.1 (dedupNat p.2) _)
  exact (listIsEmpty' encNat).comp hfold

/-! ### Breadth-first reachability -/

/-- One breadth-first step on `V`: extend `seen` with all vertices of `V` adjacent to `seen`. -/
def reachStep (G : Graph) (V seen : List ℕ) : List ℕ :=
  V.filter fun x => decide (x ∈ seen) || seen.any fun y => G.adjBool x y

/-- Iterated BFS for `k` rounds on `V`. -/
def reachIter (G : Graph) (V init : List ℕ) (k : ℕ) : List ℕ :=
  (List.range k).foldl (fun seen _ => reachStep G V seen) init

/-- All vertices of `V` reachable from `start` inside `G[V]`. -/
def reachableSet (G : Graph) (V : List ℕ) (start : ℕ) : List ℕ :=
  let U := dedupNat V
  reachIter G U (if decide (start ∈ U) then [start] else []) U.length

/-- Executable reachability test inside `G[V]`. -/
def reachableBool (G : Graph) (V : List ℕ) (u v : ℕ) : Bool :=
  decide (v ∈ reachableSet G V u)

private theorem reachStep_sublist (G : Graph) (V seen : List ℕ) :
    (reachStep G V seen).Sublist V :=
  List.filter_sublist

private theorem reachIter_sublist_or_eq (G : Graph) (V init : List ℕ) (k : ℕ) :
    reachIter G V init k = init ∨ (reachIter G V init k).Sublist V := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    simp only [reachIter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact reachStep_sublist G V _

private theorem reachIter_succ (G : Graph) (V init : List ℕ) (k : ℕ) :
    reachIter G V init (k + 1) = reachStep G V (reachIter G V init k) := by
  simp only [reachIter, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem mem_reachIter_mono (G : Graph) {U : List ℕ} {u : ℕ} (hu : u ∈ U)
    {k : ℕ} {x : ℕ} (hx : x ∈ reachIter G U [u] k) :
    x ∈ reachIter G U [u] (k + 1) := by
  rw [reachIter_succ, reachStep, List.mem_filter]
  refine ⟨?_, by simp [hx]⟩
  rcases reachIter_sublist_or_eq G U [u] k with hEq | hsub
  · rw [hEq, List.mem_singleton] at hx
    exact hx ▸ hu
  · exact hsub.subset hx

private theorem mem_reachIter_of_adj (G : Graph) {U : List ℕ} {u x y : ℕ}
    (hy : y ∈ U) (hxy : G.toSimpleGraph.Adj x y) {k : ℕ} (hx : x ∈ reachIter G U [u] k) :
    y ∈ reachIter G U [u] (k + 1) := by
  rw [reachIter_succ, reachStep, List.mem_filter]
  refine ⟨hy, Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
    ⟨x, hx, (G.adjBool_eq_true_iff y x).mpr hxy.symm⟩))⟩

private theorem mem_reachIter_of_walk_add (G : Graph) {U : List ℕ} {s : ℕ}
    {u v : {x : ℕ // x ∈ U}} (p : (G.toSimpleGraph.induce {x | x ∈ U}).Walk u v) :
    ∀ d, u.1 ∈ reachIter G U [s] d → v.1 ∈ reachIter G U [s] (d + p.length) := by
  induction p with
  | nil =>
    intro d hu
    simpa using hu
  | @cons a b c hadj rest ih =>
    intro d ha
    have hb : b.1 ∈ reachIter G U [s] (d + 1) := mem_reachIter_of_adj G b.2 hadj ha
    have h := ih (d + 1) hb
    simpa [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem mem_reachIter_of_walk_len (G : Graph) {U : List ℕ} {u v : {x : ℕ // x ∈ U}}
    (p : (G.toSimpleGraph.induce {x | x ∈ U}).Walk u v) :
    v.1 ∈ reachIter G U [u.1] p.length := by
  simpa using mem_reachIter_of_walk_add G p 0 (by simp [reachIter])

private theorem reachable_of_mem_reachIter (G : Graph) {U : List ℕ} {u : {x : ℕ // x ∈ U}}
    (k : ℕ) {w : ℕ} (hw : w ∈ reachIter G U [u.1] k) :
    ∃ hwU : w ∈ U, (G.toSimpleGraph.induce {x | x ∈ U}).Reachable u ⟨w, hwU⟩ := by
  induction k generalizing w with
  | zero =>
    simp only [reachIter, List.range_zero, List.foldl_nil, List.mem_singleton] at hw
    subst hw
    exact ⟨u.2, SimpleGraph.Reachable.refl u⟩
  | succ k ih =>
    rw [reachIter_succ, reachStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
      List.any_eq_true] at hw
    obtain ⟨hwU, hprev | ⟨y, hy, hadj⟩⟩ := hw
    · obtain ⟨_, hr⟩ := ih hprev
      exact ⟨hwU, hr⟩
    · obtain ⟨hyU, hr⟩ := ih hy
      have hadj' : (G.toSimpleGraph.induce {x | x ∈ U}).Adj ⟨y, hyU⟩ ⟨w, hwU⟩ :=
        ((G.adjBool_eq_true_iff w y).mp hadj).symm
      exact ⟨hwU, hr.trans hadj'.reachable⟩

/-- Correctness of `reachableBool`: tests graph reachability inside `G[V]`. -/
theorem reachableBool_eq_true_iff (G : Graph) (V : List ℕ) {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    reachableBool G V u v = true ↔
      (G.toSimpleGraph.induce {x | x ∈ V}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  let U := dedupNat V
  have huU : u ∈ U := mem_dedupNat.mpr hu
  have hvU : v ∈ U := mem_dedupNat.mpr hv
  have hset : {x : ℕ | x ∈ U} = {x : ℕ | x ∈ V} := Set.ext fun _ => mem_dedupNat
  have hreach_equiv : (G.toSimpleGraph.induce {x | x ∈ V}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ ↔
      (G.toSimpleGraph.induce {x | x ∈ U}).Reachable ⟨u, huU⟩ ⟨v, hvU⟩ := by
    let he : G.toSimpleGraph.induce {x | x ∈ U} ≃g G.toSimpleGraph.induce {x | x ∈ V} :=
      { toFun := fun x => ⟨x.1, mem_dedupNat.mp x.2⟩
        invFun := fun x => ⟨x.1, mem_dedupNat.mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact he.reachable_iff (u := ⟨u, huU⟩) (v := ⟨v, hvU⟩)
  rw [hreach_equiv, reachableBool, decide_eq_true_eq, reachableSet]
  change v ∈ reachIter G U (if decide (u ∈ U) then [u] else []) U.length ↔ _
  simp only [huU, decide_true, ↓reduceIte]
  constructor
  · intro hmem
    obtain ⟨_, hr⟩ := reachable_of_mem_reachIter G (u := ⟨u, huU⟩) U.length hmem
    exact hr
  · intro hr
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have hlen : p.length ≤ U.length := by
      have hnd := hp.support_nodup
      have hsub : p.support.map Subtype.val ⊆ U := fun x hx => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
        exact w.2
      have hmap_nd : (p.support.map Subtype.val).Nodup := hnd.map Subtype.val_injective
      have hle : (p.support.map Subtype.val).toFinset.card ≤ U.toFinset.card :=
        Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
      rw [List.toFinset_card_of_nodup hmap_nd, List.toFinset_card_of_nodup (nodup_dedupNat V),
        List.length_map, SimpleGraph.Walk.length_support] at hle
      change p.length ≤ (dedupNat V).length
      omega
    have hmem0 := mem_reachIter_of_walk_len G p
    have hstep_up : ∀ d, v ∈ reachIter G U [u] (p.length + d) := by
      intro d
      induction d with
      | zero => exact hmem0
      | succ d ih => exact mem_reachIter_mono G huU ih
    have := hstep_up (U.length - p.length)
    rwa [Nat.add_sub_of_le hlen] at this

@[fun_prop]
theorem computableInPolyTime_reachStep :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × List ℕ => reachStep p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold reachStep
  refine filterWithInput ((snd encGraph (encList encNat)).comp (fst _ _)) ?_
  have hmem : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ => decide (q.2 ∈ q.1.2))
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool := by
    fun_prop
  have hany : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ => q.1.2.any fun y => q.1.1.1.adjBool q.2 y)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool := by
    refine anyWithInput ((snd _ _).comp (fst _ _)) ?_
    have hG : ComputableInPolyTime (fun r : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => r.1.1.1.1)
        (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat)
          encNat) encGraph := by fun_prop
    have hx : ComputableInPolyTime (fun r : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => r.1.2)
        (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat)
          encNat) encNat := by fun_prop
    have hy : ComputableInPolyTime (fun r : (((Graph × List ℕ) × List ℕ) × ℕ) × ℕ => r.2)
        (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat)
          encNat) encNat := by fun_prop
    exact Graph.computableInPolyTime_adjBool_comp hG hx hy
  exact bool_or' hmem hany

private def reachInit (p : (Graph × List ℕ) × ℕ) : List ℕ :=
  if decide (p.2 ∈ dedupNat p.1.2) then [p.2] else []

@[fun_prop]
theorem computableInPolyTime_reachableSet :
    ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => reachableSet p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  have hU : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => dedupNat p.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    computableInPolyTime_dedupNat.comp
      ((snd encGraph (encList encNat)).comp (fst (encPair encGraph (encList encNat)) encNat))
  have hpar : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => (p.1.1, dedupNat p.1.2))
      (encPair (encPair encGraph (encList encNat)) encNat) (encPair encGraph (encList encNat)) :=
    ((fst encGraph (encList encNat)).comp (fst (encPair encGraph (encList encNat)) encNat)).prod hU
  have hrange : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ => List.range (dedupNat p.1.2).length)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encUnary) :=
    range.comp ((length_list encNat).comp hU)
  have hinit : ComputableInPolyTime reachInit
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
    unfold reachInit
    have hcond : ComputableInPolyTime
        (fun p : (Graph × List ℕ) × ℕ => decide (p.2 ∈ dedupNat p.1.2))
        (encPair (encPair encGraph (encList encNat)) encNat) encBool :=
      decide_mem hU (snd (encPair encGraph (encList encNat)) encNat)
    have hsing : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ => [p.2])
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
      cons' (snd (encPair encGraph (encList encNat)) encNat) (const [])
    exact ite' hcond hsing (const [])
  have hstep : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × List ℕ) × ℕ => reachStep q.1.1.1 q.1.1.2 q.1.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary)
      (encList encNat) :=
    computableInPolyTime_reachStep.comp
      (fst (encPair (encPair encGraph (encList encNat)) (encList encNat)) encUnary)
  have hB : PolyBounded
      (fun p : (Graph × List ℕ) × ℕ =>
        (encPair (encPair encGraph (encList encNat)) encNat p).length)
      (fun p => (encList encNat (dedupNat p.1.2)).length +
        (encList encNat (reachInit p)).length) :=
    hU.polyBounded_length.add hinit.polyBounded_length
  have hfold : ComputableInPolyTime
      (fun p : (Graph × List ℕ) × ℕ =>
        (List.range (dedupNat p.1.2).length).foldl
          (fun seen _ => reachStep p.1.1 (dedupNat p.1.2) seen) (reachInit p))
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) :=
    foldlWith (encIn := encPair (encPair encGraph (encList encNat)) encNat)
      (encA := encUnary) (encB := encList encNat) (encL := encList encUnary)
      (encP := encPair encGraph (encList encNat))
      (par := fun p : (Graph × List ℕ) × ℕ => (p.1.1, dedupNat p.1.2))
      (list := fun p : (Graph × List ℕ) × ℕ => List.range (dedupNat p.1.2).length)
      (init := reachInit)
      (step := fun (gv : Graph × List ℕ) (seen : List ℕ) (_ : ℕ) => reachStep gv.1 gv.2 seen)
      (B := fun p => (encList encNat (dedupNat p.1.2)).length +
        (encList encNat (reachInit p)).length)
      hpar hrange hinit hstep hB fun p i _ => by
        rw [List.take_range]
        rcases reachIter_sublist_or_eq p.1.1 (dedupNat p.1.2) (reachInit p)
            (min i (dedupNat p.1.2).length) with hEq | hsub
        · change (encList encNat (reachIter p.1.1 (dedupNat p.1.2) (reachInit p)
            (min i (dedupNat p.1.2).length))).length ≤ _
          rw [hEq]
          exact Nat.le_add_left _ _
        · change (encList encNat (reachIter p.1.1 (dedupNat p.1.2) (reachInit p)
            (min i (dedupNat p.1.2).length))).length ≤ _
          exact (length_encList_sublist_le encNat hsub).trans (Nat.le_add_right _ _)
  exact hfold

@[fun_prop]
theorem computableInPolyTime_reachableBool :
    ComputableInPolyTime
      (fun p : ((Graph × List ℕ) × ℕ) × ℕ => reachableBool p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool := by
  unfold reachableBool
  exact decide_mem (computableInPolyTime_reachableSet.comp (fst _ _)) (snd _ _)

/-! ### Executable FVS, minimal FVS, and greedy shrinking -/

/-- Executable test for whether `S` is a feedback vertex set of `G.induced`. -/
def isFVSBool (G : Graph) (S : List ℕ) : Bool :=
  isAcyclicBool G (G.distinctVertices.filter fun v => !decide (v ∈ S))

/-- Executable test for whether `S` represents a minimal feedback vertex set of `G.induced`. -/
def isMinimalFVSBool (G : Graph) (S : List ℕ) : Bool :=
  S.all (fun v => decide (v ∈ G.vertices)) &&
    isFVSBool G S &&
    (dedupNat S).all fun v => !isFVSBool G (S.filter fun u => decide (u ≠ v))

/-- Greedily shrink `S` to an inclusion-minimal feedback vertex set contained in `S`. -/
def greedyShrinkFVS (G : Graph) (S : List ℕ) : List ℕ :=
  let U := dedupNat S
  U.foldl (fun cur v =>
    let cur' := cur.filter fun u => decide (u ≠ v)
    if isFVSBool G cur' then cur' else cur) U

theorem isFVSBool_eq_true_iff (G : Graph) (S : List ℕ) :
    isFVSBool G S = true ↔
      G.induced.IsFeedbackVertexSet {v : {u // u ∈ G.vertices} | v.1 ∈ S} := by
  rw [isFVSBool, isAcyclicBool_eq_true_iff, SimpleGraph.isFeedbackVertexSet_iff]
  have he : G.toSimpleGraph.induce {v | v ∈ G.distinctVertices.filter fun w => !decide (w ∈ S)} ≃g
      G.induced.induce {v : {u // u ∈ G.vertices} | v.1 ∈ S}ᶜ :=
    { toFun := fun x =>
        ⟨⟨x.1, Graph.mem_distinctVertices.mp (List.mem_filter.mp x.2).1⟩, by
          have h := (List.mem_filter.mp x.2).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
          exact h⟩
      invFun := fun x =>
        ⟨x.1.1, List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr x.1.2, by
          have h : x.1.1 ∉ S := x.2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          exact h⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact he.isAcyclic_iff

theorem isMinimalFVSBool_eq_true_iff (G : Graph) (S : List ℕ) :
    isMinimalFVSBool G S = true ↔ IsMinimalFVSList G S := by
  rw [isMinimalFVSBool, isMinimalFVSList_iff, isMinimalFeedbackVertexSet_iff]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, isFVSBool_eq_true_iff, mem_dedupNat]
  rw [and_assoc]
  refine and_congr_right fun hSV => and_congr_right fun _ => ?_
  constructor
  · intro h v hv
    have hEq : {w : {u // u ∈ G.vertices} | w.1 ∈ S.filter fun u => decide (u ≠ v.1)} =
        {w : {u // u ∈ G.vertices} | w.1 ∈ S} \ {v} := by
      ext w
      simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, Set.mem_sdiff,
        Set.mem_singleton_iff, Subtype.ext_iff]
    rw [← hEq, ← isFVSBool_eq_true_iff]
    exact h v.1 hv
  · intro h v hv
    have hvG : v ∈ G.vertices := hSV v hv
    have hEq : {w : {u // u ∈ G.vertices} | w.1 ∈ S.filter fun u => decide (u ≠ v)} =
        {w : {u // u ∈ G.vertices} | w.1 ∈ S} \ {⟨v, hvG⟩} := by
      ext w
      simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq, Set.mem_sdiff,
        Set.mem_singleton_iff, Subtype.ext_iff]
    intro hfvs
    rw [isFVSBool_eq_true_iff, hEq] at hfvs
    exact h ⟨v, hvG⟩ hv hfvs

private theorem greedyShrink_step_sublist (G : Graph) (cur : List ℕ) (v : ℕ) :
    (let cur' := cur.filter fun u => decide (u ≠ v)
      if isFVSBool G cur' then cur' else cur).Sublist cur := by
  dsimp only
  split_ifs
  · exact List.filter_sublist
  · exact List.Sublist.refl _

private theorem greedyShrink_foldl_sublist (G : Graph) (l cur : List ℕ) :
    (l.foldl (fun acc v =>
      let acc' := acc.filter fun u => decide (u ≠ v)
      if isFVSBool G acc' then acc' else acc) cur).Sublist cur := by
  induction l generalizing cur with
  | nil => exact List.Sublist.refl _
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (greedyShrink_step_sublist G cur v)

theorem greedyShrinkFVS_sublist (G : Graph) (S : List ℕ) :
    (greedyShrinkFVS G S).Sublist (dedupNat S) :=
  greedyShrink_foldl_sublist G _ _

theorem greedyShrinkFVS_nodup (G : Graph) (S : List ℕ) :
    (greedyShrinkFVS G S).Nodup :=
  (nodup_dedupNat S).sublist (greedyShrinkFVS_sublist G S)

theorem mem_of_mem_greedyShrinkFVS {G : Graph} {S : List ℕ} {v : ℕ}
    (hv : v ∈ greedyShrinkFVS G S) : v ∈ S :=
  mem_dedupNat.mp ((greedyShrinkFVS_sublist G S).subset hv)

/-- Correctness of `greedyShrinkFVS`: shrinking any declared feedback vertex set produces a
minimal feedback vertex set. -/
theorem greedyShrinkFVS_isMinimalFVSList (G : Graph) {S : List ℕ}
    (hSV : ∀ v ∈ S, v ∈ G.vertices)
    (hFVS : G.induced.IsFeedbackVertexSet {v : {u // u ∈ G.vertices} | v.1 ∈ S}) :
    IsMinimalFVSList G (greedyShrinkFVS G S) := by
  let step : List ℕ → ℕ → List ℕ := fun cur v =>
    let cur' := cur.filter fun u => decide (u ≠ v)
    if isFVSBool G cur' then cur' else cur
  have hinv : ∀ (l cur : List ℕ), isFVSBool G cur = true →
      (∀ w ∈ cur, w ∉ l → ¬ isFVSBool G (cur.filter fun u => decide (u ≠ w)) = true) →
      isFVSBool G (l.foldl step cur) = true ∧
      (∀ w ∈ l.foldl step cur,
        ¬ isFVSBool G ((l.foldl step cur).filter fun u => decide (u ≠ w)) = true) := by
    intro l
    induction l with
    | nil =>
      intro cur hcur hmin
      exact ⟨hcur, fun w hw => hmin w hw (List.not_mem_nil)⟩
    | cons v vs ih =>
      intro cur hcur hmin
      simp only [List.foldl_cons]
      have hnext_fvs : isFVSBool G (step cur v) = true := by
        dsimp only [step]
        split_ifs with h
        · exact h
        · exact hcur
      refine ih (step cur v) hnext_fvs fun w hw hwnotvs hdrop => ?_
      have hwcur : w ∈ cur := (greedyShrink_step_sublist G cur v).subset hw
      have hsub_drop :
          {x : {u // u ∈ G.vertices} | x.1 ∈ (step cur v).filter fun u => decide (u ≠ w)} ⊆
          {x : {u // u ∈ G.vertices} | x.1 ∈ cur.filter fun u => decide (u ≠ w)} := by
        intro x hx
        simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq] at hx ⊢
        exact ⟨(greedyShrink_step_sublist G cur v).subset hx.1, hx.2⟩
      have hdrop_cur : isFVSBool G (cur.filter fun u => decide (u ≠ w)) = true := by
        rw [isFVSBool_eq_true_iff] at hdrop ⊢
        exact hdrop.subset hsub_drop
      by_cases hwv : w = v
      · subst hwv
        dsimp only [step] at hw
        simp only [hdrop_cur, ↓reduceIte] at hw
        simp at hw
      · exact hmin w hwcur (fun hmem => by
          rcases List.mem_cons.mp hmem with rfl | hvs
          · exact hwv rfl
          · exact hwnotvs hvs) hdrop_cur
  have hU_fvs : isFVSBool G (dedupNat S) = true := by
    rw [isFVSBool_eq_true_iff]
    have hEq : {v : {u // u ∈ G.vertices} | v.1 ∈ dedupNat S} =
        {v : {u // u ∈ G.vertices} | v.1 ∈ S} := by
      ext v; simp [mem_dedupNat]
    rwa [hEq]
  have hres := hinv (dedupNat S) (dedupNat S) hU_fvs (fun w hw hnot => (hnot hw).elim)
  rw [← isMinimalFVSBool_eq_true_iff, isMinimalFVSBool]
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, mem_dedupNat]
  exact ⟨⟨fun v hv => hSV v (mem_of_mem_greedyShrinkFVS hv), hres.1⟩, fun v hv => hres.2 v hv⟩

@[fun_prop]
theorem computableInPolyTime_isFVSBool :
    ComputableInPolyTime (fun p : Graph × List ℕ => isFVSBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isFVSBool
  have hrem : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.1.distinctVertices.filter fun v => !decide (v ∈ p.2))
      (encPair encGraph (encList encNat)) (encList encNat) := by
    refine filterWithInput (Graph.computableInPolyTime_distinctVertices.comp (fst _ _)) ?_
    fun_prop
  exact computableInPolyTime_isAcyclicBool.comp ((fst _ _).prod hrem)

@[fun_prop]
theorem computableInPolyTime_isMinimalFVSBool :
    ComputableInPolyTime (fun p : Graph × List ℕ => isMinimalFVSBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isMinimalFVSBool
  have h1 : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.2.all fun v => decide (v ∈ p.1.vertices))
      (encPair encGraph (encList encNat)) encBool := by
    refine allWithInput (snd _ _) ?_
    fun_prop
  have h3 : ComputableInPolyTime
      (fun p : Graph × List ℕ => (dedupNat p.2).all fun v =>
        !isFVSBool p.1 (p.2.filter fun u => decide (u ≠ v)))
      (encPair encGraph (encList encNat)) encBool := by
    refine allWithInput (computableInPolyTime_dedupNat.comp (snd _ _)) ?_
    have hflt : ComputableInPolyTime
        (fun q : (Graph × List ℕ) × ℕ => q.1.2.filter fun u => decide (u ≠ q.2))
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
      refine filterWithInput ((snd _ _).comp (fst _ _)) ?_
      fun_prop
    exact bool_not.comp (computableInPolyTime_isFVSBool.comp
      (((fst _ _).comp (fst _ _)).prod hflt))
  exact bool_and' (bool_and' h1 computableInPolyTime_isFVSBool) h3

@[fun_prop]
theorem computableInPolyTime_greedyShrinkFVS :
    ComputableInPolyTime (fun p : Graph × List ℕ => greedyShrinkFVS p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold greedyShrinkFVS
  have hU : ComputableInPolyTime (fun p : Graph × List ℕ => dedupNat p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ =>
        let cur' := q.1.2.filter fun u => decide (u ≠ q.2)
        if isFVSBool q.1.1 cur' then cur' else q.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
    have hcur' : ComputableInPolyTime
        (fun q : (Graph × List ℕ) × ℕ => q.1.2.filter fun u => decide (u ≠ q.2))
        (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
      refine filterWithInput ((snd _ _).comp (fst _ _)) ?_
      fun_prop
    exact ite' (computableInPolyTime_isFVSBool.comp (((fst _ _).comp (fst _ _)).prod hcur'))
      hcur' ((snd _ _).comp (fst _ _))
  refine foldlWith (par := Prod.fst) (list := fun p => dedupNat p.2) (init := fun p => dedupNat p.2)
    (step := fun G cur v =>
      let cur' := cur.filter fun u => decide (u ≠ v)
      if isFVSBool G cur' then cur' else cur)
    (B := fun p => (encList encNat (dedupNat p.2)).length)
    (by fun_prop) hU hU hstep hU.polyBounded_length ?_
  intro p i _
  exact length_encList_sublist_le encNat (greedyShrink_foldl_sublist p.1 _ _)

/-! ### Finding a minimum vertex cover in time `O(2 ^ vc(G) * poly(|G|))` -/

/-- State for inner search of a vertex cover of size at most `m`: `(G, m, i, found)`. -/
private abbrev VCInnerState : Type := ((Graph × ℕ) × ℕ) × Option (List ℕ)

private abbrev encVCInner : VCInnerState ↪ List Bool :=
  encPair (encPair (encPair encGraph encUnary) encNat) (encOption (encList encNat))

private def vcInnerStep (s : VCInnerState) : VCInnerState :=
  let G := s.1.1.1
  let m := s.1.1.2
  let i := s.1.2
  let next := match s.2 with
    | some C => some C
    | none =>
      let C := VertexCover.foldBranch G ((List.range m).map i.testBit)
      if VertexCover.isCover G C then some (dedupNat C) else none
  (((G, m), i + 1), next)

/-- Search all `2 ^ m` branching paths of length `m` for a vertex cover of `G`. -/
def findCoverOfSize (G : Graph) (m : ℕ) : Option (List ℕ) :=
  (vcInnerStep^[2 ^ m] (((G, m), 0), none)).2

/-- State for outer search over `m = 0, ..., n`: `(G, m, found)`. -/
private abbrev VCOuterState : Type := (Graph × ℕ) × Option (List ℕ)

private abbrev encVCOuter : VCOuterState ↪ List Bool :=
  encPair (encPair encGraph encUnary) (encOption (encList encNat))

private def vcOuterStep (s : VCOuterState) : VCOuterState :=
  match s.2 with
  | some C => ((s.1.1, s.1.2 + 1), some C)
  | none => ((s.1.1, s.1.2 + 1), findCoverOfSize s.1.1 s.1.2)

/-- Compute a minimum vertex cover of `G` in time `O(2 ^ vc(G) * poly(|G|))`. -/
def findMinVertexCover (G : Graph) : List ℕ :=
  ((vcOuterStep^[G.distinctVertices.length + 1] ((G, 0), none)).2).getD G.distinctVertices

private theorem vcInnerStep_iter (G : Graph) (m k : ℕ) :
    (vcInnerStep^[k] (((G, m), 0), none)).1 = ((G, m), k) ∧
    (∀ C, (vcInnerStep^[k] (((G, m), 0), none)).2 = some C →
      C.Nodup ∧ (∀ v ∈ C, v ∈ G.vertices) ∧
        VertexCover.isCover G C = true ∧ C.length ≤ m) ∧
    ((vcInnerStep^[k] (((G, m), 0), none)).2 = none ↔
      ∀ i < k, VertexCover.isCover G (VertexCover.foldBranch G ((List.range m).map i.testBit)) =
        false) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun _ h => by simp at h, by simp⟩
  | succ k ih =>
    obtain ⟨hfst, hsome, hnone⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := vcInnerStep^[k] (((G, m), 0), none)
    have hst1 : st.1 = ((G, m), k) := hfst
    cases hst2 : st.2 with
    | some C =>
      have hstep : vcInnerStep st = (((G, m), k + 1), some C) := by
        simp [vcInnerStep, hst1, hst2]
      rw [hstep]
      refine ⟨rfl, fun C' hC' => ?_, ?_⟩
      · cases Option.some.inj hC'
        exact hsome C hst2
      · simp only [reduceCtorEq, false_iff, not_forall]
        by_contra hall
        push Not at hall
        have := hnone.mpr fun i hi => hall i (Nat.lt_succ_of_lt hi)
        rw [hst2] at this
        exact nomatch this
    | none =>
      set C0 := VertexCover.foldBranch G ((List.range m).map k.testBit)
      cases hcov : VertexCover.isCover G C0 with
      | true =>
        have hstep : vcInnerStep st = (((G, m), k + 1), some (dedupNat C0)) := by
          simp [vcInnerStep, hst1, hst2, C0, hcov]
        rw [hstep]
        refine ⟨rfl, fun C' hC' => ?_, ?_⟩
        · cases Option.some.inj hC'
          have hmem : ∀ v ∈ dedupNat C0, v ∈ G.vertices := by
            intro v hv
            have hv0 : v ∈ C0 := mem_dedupNat.mp hv
            -- Every vertex in `foldBranch` is a declared vertex of `G`
            have hfb : ∀ (bs : List Bool) (w : ℕ),
                w ∈ VertexCover.foldBranch G bs → w ∈ G.vertices := by
              intro bs
              induction bs using List.reverseRecOn with
              | nil => simp [VertexCover.foldBranch]
              | append_singleton bs b ihb =>
                intro w hw
                rw [VertexCover.foldBranch, List.foldl_append,
                  List.foldl_cons, List.foldl_nil] at hw
                change w ∈ VertexCover.branchStep G (VertexCover.foldBranch G bs) b at hw
                unfold VertexCover.branchStep at hw
                split_ifs at hw with hc hb
                · exact ihb w hw
                · rcases List.mem_cons.mp hw with rfl | hw'
                  · have hne : VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs) ≠ [] := by
                      intro hemp
                      simp [VertexCover.isCover, hemp] at hc
                    have hhead : (VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs)).headD
                        (0, 0) ∈ VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs) := by
                      cases hle : VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs) with
                      | nil => exact (hne hle).elim
                      | cons e es => simp
                    obtain ⟨_, _, he2, _, _, _⟩ := VertexCover.mem_uncoveredEdges_iff.mp hhead
                    exact he2
                  · exact ihb w hw'
                · rcases List.mem_cons.mp hw with rfl | hw'
                  · have hne : VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs) ≠ [] := by
                      intro hemp
                      simp [VertexCover.isCover, hemp] at hc
                    have hhead : (VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs)).headD
                        (0, 0) ∈ VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs) := by
                      cases hle : VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs) with
                      | nil => exact (hne hle).elim
                      | cons e es => simp
                    obtain ⟨_, he1, _, _, _, _⟩ := VertexCover.mem_uncoveredEdges_iff.mp hhead
                    exact he1
                  · exact ihb w hw'
            exact hfb _ v hv0
          have hcov_dedup : VertexCover.isCover G (dedupNat C0) = true := by
            rw [VertexCover.isCover_eq_true_iff] at hcov ⊢
            intro u hu v hv hadj
            simpa only [mem_dedupNat] using hcov u hu v hv hadj
          have hlen_le : (dedupNat C0).length ≤ m := by
            have hfb_len : ∀ bs : List Bool, (VertexCover.foldBranch G bs).length ≤ bs.length := by
              intro bs
              induction bs using List.reverseRecOn with
              | nil => simp [VertexCover.foldBranch]
              | append_singleton bs b ihb =>
                rw [VertexCover.foldBranch, List.foldl_append, List.foldl_cons, List.foldl_nil,
                  List.length_append, List.length_singleton]
                change (VertexCover.branchStep G (VertexCover.foldBranch G bs) b).length ≤ _
                unfold VertexCover.branchStep
                split_ifs
                · omega
                · simp only [List.length_cons]; omega
                · simp only [List.length_cons]; omega
            calc (dedupNat C0).length = C0.toFinset.card := length_dedupNat C0
              _ ≤ C0.length := List.toFinset_card_le C0
              _ ≤ ((List.range m).map k.testBit).length := hfb_len _
              _ = m := by simp
          exact ⟨nodup_dedupNat C0, hmem, hcov_dedup, hlen_le⟩
        · simp only [reduceCtorEq, false_iff, not_forall]
          exact ⟨k, Nat.lt_succ_self k, by simp [C0, hcov]⟩
      | false =>
        have hstep : vcInnerStep st = (((G, m), k + 1), none) := by
          simp [vcInnerStep, hst1, hst2, C0, hcov]
        rw [hstep]
        refine ⟨rfl, fun _ h => by simp at h, ?_⟩
        simp only [true_iff]
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact hnone.mp hst2 i hi'
        · exact hcov

private theorem findCoverOfSize_spec (G : Graph) (m : ℕ) :
    (∀ C, findCoverOfSize G m = some C →
      C.Nodup ∧ (∀ v ∈ C, v ∈ G.vertices) ∧
        VertexCover.isCover G C = true ∧ C.length ≤ m) ∧
    (findCoverOfSize G m = none ↔
      ¬ ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
        (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
        S.card ≤ m) := by
  obtain ⟨_, hsome, hnone⟩ := vcInnerStep_iter G m (2 ^ m)
  refine ⟨hsome, ?_⟩
  rw [findCoverOfSize, hnone, VertexCover.exists_lt_two_pow_isCover_foldBranch]
  simp only [not_exists, not_and, Bool.not_eq_true]

private theorem vcOuterStep_iter (G : Graph) (k : ℕ) :
    (vcOuterStep^[k] ((G, 0), none)).1 = (G, k) ∧
    (k ≤ G.vertexCoverNum → (vcOuterStep^[k] ((G, 0), none)).2 = none) ∧
    (G.vertexCoverNum < k → ∃ C, (vcOuterStep^[k] ((G, 0), none)).2 = some C ∧
      C.Nodup ∧ (∀ v ∈ C, v ∈ G.vertices) ∧
      VertexCover.isCover G C = true ∧ C.length = G.vertexCoverNum) := by
  induction k with
  | zero => exact ⟨rfl, fun _ => rfl, fun h => by omega⟩
  | succ k ih =>
    obtain ⟨hfst, hle, hgt⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := vcOuterStep^[k] ((G, 0), none)
    by_cases hk : k < G.vertexCoverNum
    · have hst2 : st.2 = none := hle hk.le
      have hfc : findCoverOfSize G k = none := by
        rw [(findCoverOfSize_spec G k).2]
        rintro ⟨S, hSV, hS, hcard⟩
        have hvc_mem : (⟨G, S.card⟩ : VertexCoverInstance) ∈ VertexCover :=
          mem_VertexCover_iff.mpr ⟨S, hSV, hS, rfl⟩
        have := Graph.vertexCoverNum_le_of_mem_VertexCover hvc_mem
        omega
      have hstep : vcOuterStep st = ((G, k + 1), none) := by
        simp [vcOuterStep, hfst, hst2, hfc]
      rw [hstep]
      exact ⟨rfl, fun _ => rfl, fun h => by omega⟩
    · by_cases hkeq : k = G.vertexCoverNum
      · have hst2 : st.2 = none := hle hkeq.le
        have hvc_mem := Graph.vertexCoverNum_mem_VertexCover G
        obtain ⟨S, hSV, hS, hScard⟩ := mem_VertexCover_iff.mp hvc_mem
        dsimp only at hScard
        have hfc_ne : findCoverOfSize G k ≠ none := by
          intro hnone
          exact ((findCoverOfSize_spec G k).2.mp hnone) ⟨S, hSV, hS, by omega⟩
        obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.mp hfc_ne
        have hstep : vcOuterStep st = ((G, k + 1), some C) := by
          simp [vcOuterStep, hfst, hst2, hC]
        rw [hstep]
        obtain ⟨hnd, hCV, hcov, hlen⟩ := (findCoverOfSize_spec G k).1 C hC
        have hC_ge : G.vertexCoverNum ≤ C.length := by
          have hmem : (⟨G, C.toFinset.card⟩ : VertexCoverInstance) ∈ VertexCover := by
            rw [mem_VertexCover_iff]
            refine ⟨C.toFinset, fun v hv => hCV v (List.mem_toFinset.mp hv), ?_, rfl⟩
            intro u hu v hv hadj
            simpa only [List.mem_toFinset] using
              VertexCover.isCover_eq_true_iff.mp hcov u hu v hv hadj
          have := Graph.vertexCoverNum_le_of_mem_VertexCover hmem
          rwa [List.toFinset_card_of_nodup hnd] at this
        exact ⟨rfl, fun h => by omega, fun _ => ⟨C, rfl, hnd, hCV, hcov, by omega⟩⟩
      · have hlt : G.vertexCoverNum < k := by omega
        obtain ⟨C, hst2, hnd, hCV, hcov, hlen⟩ := hgt hlt
        have hstep : vcOuterStep st = ((G, k + 1), some C) := by
          simp [vcOuterStep, hfst, hst2]
        rw [hstep]
        exact ⟨rfl, fun h => by omega, fun _ => ⟨C, rfl, hnd, hCV, hcov, hlen⟩⟩

/-- Correctness of `findMinVertexCover`: returns a duplicate-free list of declared vertices forming
a minimum vertex cover of `G.induced`. -/
theorem findMinVertexCover_spec (G : Graph) :
    (findMinVertexCover G).Nodup ∧
    (∀ v ∈ findMinVertexCover G, v ∈ G.vertices) ∧
    G.induced.IsVertexCover {v : {u // u ∈ G.vertices} | v.1 ∈ findMinVertexCover G} ∧
    (findMinVertexCover G).length = G.vertexCoverNum := by
  have hvc_le : G.vertexCoverNum ≤ G.distinctVertices.length := by
    have hmem := Graph.vertexCoverNum_mem_VertexCover G
    have hle := (mem_VertexCover_iff_exists_card_le.mp hmem).1
    rwa [← Graph.length_distinctVertices] at hle
  obtain ⟨C, hC, hnd, hCV, hcov, hlen⟩ :=
    (vcOuterStep_iter G (G.distinctVertices.length + 1)).2.2 (by omega)
  have heq : findMinVertexCover G = C := by
    unfold findMinVertexCover
    rw [hC]
    rfl
  rw [heq]
  refine ⟨hnd, hCV, ?_, hlen⟩
  intro u v hadj
  exact VertexCover.isCover_eq_true_iff.mp hcov u.1 u.2 v.1 v.2 hadj

/-! ### Running time of `findMinVertexCover`: `O(2 ^ vc(G) * poly(|G|))` -/

private theorem length_encList_of_subset_vertices {G : Graph} {C : List ℕ}
    (hCV : ∀ v ∈ C, v ∈ G.vertices) (hlen : C.length ≤ G.distinctVertices.length) :
    (encList encNat C).length ≤ (2 * (encGraph G).length + 2) * G.distinctVertices.length := by
  have hstep : ∀ l : List ℕ, (∀ v ∈ l, v ∈ G.vertices) →
      (encList encNat l).length ≤ (2 * (encGraph G).length + 2) * l.length := by
    intro l
    induction l with
    | nil => intro _; simp [encList_nil]
    | cons a as ih =>
      intro hmem
      have ha : (encNat a).length ≤ (encGraph G).length := by
        calc (encNat a).length ≤ (encList encNat G.vertices).length :=
              length_le_encList_of_mem encNat (hmem a List.mem_cons_self)
          _ ≤ (encGraph G).length := by rw [encGraph_apply, length_encPair]; dsimp only; omega
      have htail := ih (fun v hv => hmem v (List.mem_cons_of_mem a hv))
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      nlinarith
  exact (hstep C hCV).trans (Nat.mul_le_mul_left _ hlen)

private theorem computableInPolyTime_vcInnerStep :
    ComputableInPolyTime vcInnerStep encVCInner encVCInner := by
  have hbits : ComputableInPolyTime
      (fun s : VCInnerState => (List.range s.1.1.2).map s.1.2.testBit)
      encVCInner (encList encBool) := by
    have heq : (fun s : VCInnerState => (List.range s.1.1.2).map s.1.2.testBit) =
        fun s => (List.range s.1.1.2).map fun j => (encNat s.1.2).getD j false := by
      funext s; congr 1 with j : 1; rw [Nat.testBit_eq_inth]; rfl
    rw [heq]
    exact mapWithInput (range.comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
      (bitsGetDWithInput
        ((of_eq (f := encNat) (encIn := encNat) (encOut := encBits) fun _ => rfl).comp
          ((snd _ _).comp ((fst _ _).comp (fst _ _)))) (snd _ _) false)
  have hG : ComputableInPolyTime (fun s : VCInnerState => s.1.1.1) encVCInner encGraph := by
    fun_prop
  have hgrowth : PolyBounded (fun s : VCInnerState => (encVCInner s).length)
      (fun s => 2 * (encGraph s.1.1.1).length + 2) :=
    ((PolyBounded.const 2).mul hG.polyBounded_length).add (.const 2)
  have hstep_len : ∀ G C b, (encList encNat (VertexCover.branchStep G C b)).length ≤
      (encList encNat C).length + (2 * (encGraph G).length + 2) := by
    intro G C b
    cases h : VertexCover.isCover G C
    · have hne : VertexCover.uncoveredEdges G C ≠ [] := by
        intro hemp; simp [VertexCover.isCover, hemp] at h
      have hhead : (VertexCover.uncoveredEdges G C).headD (0, 0) ∈
          VertexCover.uncoveredEdges G C := by
        cases hle : VertexCover.uncoveredEdges G C with
        | nil => exact (hne hle).elim
        | cons e es => simp
      obtain ⟨_, he1, he2, _, _, _⟩ := VertexCover.mem_uncoveredEdges_iff.mp hhead
      have hw : (if b then ((VertexCover.uncoveredEdges G C).headD (0, 0)).2
          else ((VertexCover.uncoveredEdges G C).headD (0, 0)).1) ∈ G.vertices := by
        split_ifs <;> assumption
      have hlen : (encNat (if b then ((VertexCover.uncoveredEdges G C).headD (0, 0)).2
          else ((VertexCover.uncoveredEdges G C).headD (0, 0)).1)).length ≤
          (encGraph G).length := by
        calc _ ≤ (encList encNat G.vertices).length := length_le_encList_of_mem encNat hw
          _ ≤ (encGraph G).length := by rw [encGraph_apply, length_encPair]; dsimp only; omega
      simp only [VertexCover.branchStep, h, Bool.false_eq_true, ↓reduceIte, encList_cons,
        List.length_append, length_frame]
      omega
    · simp [VertexCover.branchStep, h]
  have hfb : ComputableInPolyTime
      (fun s : VCInnerState =>
        VertexCover.foldBranch s.1.1.1 ((List.range s.1.1.2).map s.1.2.testBit))
      encVCInner (encList encNat) :=
    foldlWith_of_bounded_growth hG hbits (const []) VertexCover.computableInPolyTime_branchStep
      hgrowth fun s C b _ => hstep_len s.1.1.1 C b
  have hcov : ComputableInPolyTime
      (fun s : VCInnerState =>
        VertexCover.isCover s.1.1.1
          (VertexCover.foldBranch s.1.1.1 ((List.range s.1.1.2).map s.1.2.testBit)))
      encVCInner encBool :=
    VertexCover.computableInPolyTime_isCover.comp (hG.prod hfb)
  have hnext : ComputableInPolyTime (fun s : VCInnerState => (vcInnerStep s).2)
      encVCInner (encOption (encList encNat)) := by
    have hEq : (fun s : VCInnerState => (vcInnerStep s).2) =
        fun s => if s.2.isSome then s.2
          else if VertexCover.isCover s.1.1.1
              (VertexCover.foldBranch s.1.1.1 ((List.range s.1.1.2).map s.1.2.testBit))
            then some (dedupNat
              (VertexCover.foldBranch s.1.1.1 ((List.range s.1.1.2).map s.1.2.testBit)))
            else none := by
      funext s
      cases h : s.2 <;> simp [vcInnerStep, h]
    rw [hEq]
    exact ite' (optionIsSome (snd _ _)) (snd _ _)
      (ite' hcov ((optionSome (encList encNat)).comp (computableInPolyTime_dedupNat.comp hfb))
        (const none))
  have hfst : ComputableInPolyTime (fun s : VCInnerState => (vcInnerStep s).1)
      encVCInner (encPair (encPair encGraph encUnary) encNat) := by
    change ComputableInPolyTime (fun s : VCInnerState => ((s.1.1.1, s.1.1.2), s.1.2 + 1)) _ _
    fun_prop
  exact (hfst.prod hnext).of_enc_eq fun _ => rfl

private theorem computableInO_findCoverOfSize :
    ∃ d : ℕ, ComputableInO (fun p : Graph × ℕ => findCoverOfSize p.1 p.2)
      (encPair encGraph encUnary) (encOption (encList encNat))
      (fun p => 2 ^ p.2 * ((encPair encGraph encUnary p).length + 1) ^ d)
      (fun p => 2 ^ p.2 * ((encPair encGraph encUnary p).length + 1) ^ d) := by
  obtain ⟨ds, _, hstep⟩ := computableInPolyTime_vcInnerStep.exists_degree
  obtain ⟨dn, _, hn⟩ := (binary_two_pow.comp (snd encGraph encUnary)).exists_degree
  obtain ⟨di, _, hi⟩ := (show ComputableInPolyTime
    (fun p : Graph × ℕ => (((p.1, p.2), 0), (none : Option (List ℕ))))
    (encPair encGraph encUnary) encVCInner by fun_prop).exists_degree
  obtain ⟨da, _, ha⟩ := (show ComputableInPolyTime (fun s : VCInnerState => s.2)
    encVCInner (encOption (encList encNat)) by fun_prop).exists_degree
  let B : Graph × ℕ → ℕ := fun p =>
    2 * (2 * (2 * (encGraph p.1).length + p.2 + 2) + (p.2 + 1) + 2) +
    ((2 * (encGraph p.1).length + 2) * p.2 + 1) + 2
  have hstate : ∀ p (k : ℕ), k ≤ 2 ^ p.2 →
      (encVCInner (vcInnerStep^[k] (((p.1, p.2), 0), none))).length ≤ B p := by
    intro p k hk
    obtain ⟨hfst, hsome, _⟩ := vcInnerStep_iter p.1 p.2 k
    have hk_len : (encNat k).length ≤ p.2 + 1 :=
      (length_encNat_mono hk).trans_eq (length_encNat_two_pow p.2)
    have hopt_len : (encOption (encList encNat)
        (vcInnerStep^[k] (((p.1, p.2), 0), none)).2).length ≤
        (2 * (encGraph p.1).length + 2) * p.2 + 1 := by
      cases h2 : (vcInnerStep^[k] (((p.1, p.2), 0), none)).2 with
      | none => simp [encOption_none]
      | some C =>
        obtain ⟨_, hCV, _, hClen⟩ := hsome C h2
        have hstepC : ∀ l : List ℕ, (∀ v ∈ l, v ∈ p.1.vertices) →
            (encList encNat l).length ≤ (2 * (encGraph p.1).length + 2) * l.length := by
          intro l
          induction l with
          | nil => intro _; simp [encList_nil]
          | cons a as ih =>
            intro hmem
            have ha' : (encNat a).length ≤ (encGraph p.1).length := by
              calc (encNat a).length ≤ (encList encNat p.1.vertices).length :=
                    length_le_encList_of_mem encNat (hmem a List.mem_cons_self)
                _ ≤ (encGraph p.1).length := by
                  rw [encGraph_apply, length_encPair]; dsimp only; omega
            have htail := ih (fun v hv => hmem v (List.mem_cons_of_mem a hv))
            simp only [encList_cons, List.length_append, length_frame, List.length_cons]
            nlinarith
        have hCl := (hstepC C hCV).trans (Nat.mul_le_mul_left _ hClen)
        simp only [encOption_some, List.length_cons]
        omega
    rw [encVCInner, length_encPair, hfst, length_encPair, length_encPair]
    simp only [encUnary_apply, List.length_replicate, B]
    omega
  have hit := ha.inO.comp (ComputableInO.iterate hn.inO hi.inO hstep.inO
    (R := fun p => (B p + 1) ^ ds) (Q := fun p => (B p + 1) ^ ds) (B := B)
    (fun p k hk => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate p k hk) 1) ds)
    (fun p k hk => Nat.pow_le_pow_left (Nat.add_le_add_right (hstate p k hk) 1) ds)
    hstate)
  have hBpoly : PolyBounded (fun p : Graph × ℕ => (encPair encGraph encUnary p).length) B := by
    have h1 : PolyBounded (fun p : Graph × ℕ => (encPair encGraph encUnary p).length)
        (fun p => (encGraph p.1).length) :=
      (fst encGraph encUnary).polyBounded_length
    have h2 : PolyBounded (fun p : Graph × ℕ => (encPair encGraph encUnary p).length)
        (fun p => p.2) :=
      (snd encGraph encUnary).polyBounded
    dsimp only [B]
    growth_poly
  have hpoly : PolyBounded (fun p : Graph × ℕ => (encPair encGraph encUnary p).length)
      (fun p => ((encPair encGraph encUnary p).length + 1) ^ dn +
        ((encPair encGraph encUnary p).length + 1) ^ di +
        (B p + 1) ^ da + ((B p + 1) ^ ds + B p + (p.2 + 2) ^ 2)) := by
    have h2 : PolyBounded (fun p : Graph × ℕ => (encPair encGraph encUnary p).length)
        (fun p => p.2) := (snd encGraph encUnary).polyBounded
    growth_poly
  obtain ⟨Cp, D, hCp⟩ := hpoly.exists_le
  refine ⟨D, (hit.mono (3 * Cp + 1) (fun p => ?_) (fun p => ?_)).of_enc_eq fun _ => rfl⟩
  all_goals
    have hP := hCp p
    have hlen_pow : (encNat (2 ^ p.2)).length = p.2 + 1 := length_encNat_two_pow p.2
    have h1 : 1 ≤ 2 ^ p.2 := Nat.one_le_two_pow
    have hst_final : ((encVCInner (vcInnerStep^[2 ^ p.2] (((p.1, p.2), 0), none))).length + 1) ^ da
        ≤ (B p + 1) ^ da :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (hstate p (2 ^ p.2) le_rfl) 1) da
    have hlin : p.2 + 1 ≤ (p.2 + 2) ^ 2 := by nlinarith
    have hCp_mul : Cp * ((encPair encGraph encUnary p).length + 1) ^ D ≤
        2 ^ p.2 * (Cp * ((encPair encGraph encUnary p).length + 1) ^ D) :=
      Nat.le_mul_of_pos_left _ h1
    have hmul : 2 ^ p.2 * ((B p + 1) ^ ds + B p + (p.2 + 2) ^ 2) ≤
        2 ^ p.2 * (Cp * ((encPair encGraph encUnary p).length + 1) ^ D) :=
      Nat.mul_le_mul_left _ (by omega)
    have hrhs : 2 * (2 ^ p.2 * (Cp * ((encPair encGraph encUnary p).length + 1) ^ D)) ≤
        (3 * Cp + 1) * (2 ^ p.2 * ((encPair encGraph encUnary p).length + 1) ^ D + 1) := by
      set Y := 2 ^ p.2 * ((encPair encGraph encUnary p).length + 1) ^ D
      have hassoc : 2 ^ p.2 * (Cp * ((encPair encGraph encUnary p).length + 1) ^ D) = Cp * Y := by
        dsimp only [Y]; ring
      rw [hassoc]
      nlinarith
    simp only [Function.comp_apply]
    rw [hlen_pow]
    have hadd : p.2 + 1 + 1 = p.2 + 2 := by omega
    try rw [hadd]
    have hmul_add := Nat.add_mul (2 ^ p.2) 1 ((B p + 1) ^ ds + B p + (p.2 + 2) ^ 2)
    omega

/-- `findMinVertexCover` runs in time `O(2 ^ vc(G) * poly(|encGraph G|))`. -/
theorem computableInTimeO_findMinVertexCover :
    ∃ e : ℕ, ComputableInTimeO findMinVertexCover encGraph (encList encNat)
      fun G => (2 : ℝ) ^ (G.vertexCoverNum : ℝ) * ((encGraph G).length + 1) ^ e := by
  obtain ⟨df, hf⟩ := computableInO_findCoverOfSize
  obtain ⟨dis, _, his⟩ := (optionIsSome
    (snd (encPair encGraph encUnary) (encOption (encList encNat)))).exists_degree
  have h1_pt : ComputableInPolyTime (fun s : VCOuterState => ((s.1.1, s.1.2 + 1), s.2))
      encVCOuter encVCOuter := by
    have hG : ComputableInPolyTime (fun s : VCOuterState => s.1.1) encVCOuter encGraph :=
      (fst encGraph encUnary).comp (fst _ _)
    have hk : ComputableInPolyTime (fun s : VCOuterState => s.1.2 + 1) encVCOuter encUnary :=
      unary_add.comp (((snd encGraph encUnary).comp (fst _ _)).prod (const 1))
    exact (hG.prod hk).prod (snd _ _)
  have h2_pt : ComputableInPolyTime (fun s : VCOuterState => (s.1.1, s.1.2 + 1))
      encVCOuter (encPair encGraph encUnary) := by
    have hG : ComputableInPolyTime (fun s : VCOuterState => s.1.1) encVCOuter encGraph :=
      (fst encGraph encUnary).comp (fst _ _)
    have hk : ComputableInPolyTime (fun s : VCOuterState => s.1.2 + 1) encVCOuter encUnary :=
      unary_add.comp (((snd encGraph encUnary).comp (fst _ _)).prod (const 1))
    exact hG.prod hk
  have h3_pt : ComputableInPolyTime (fun s : VCOuterState => s.1)
      encVCOuter (encPair encGraph encUnary) :=
    fst (encPair encGraph encUnary) (encOption (encList encNat))
  obtain ⟨h1d, _, h1⟩ := h1_pt.exists_degree
  obtain ⟨h2d, _, h2⟩ := h2_pt.exists_degree
  obtain ⟨h3d, _, h3⟩ := h3_pt.exists_degree
  have hstep_inO : ComputableInO vcOuterStep encVCOuter encVCOuter
      (fun s => ((encVCOuter s).length + 1) ^ dis +
        if s.2.isSome then ((encVCOuter s).length + 1) ^ h1d
        else ((encVCOuter s).length + 1) ^ h2d +
          (((encVCOuter s).length + 1) ^ h3d +
            2 ^ s.1.2 * ((encPair encGraph encUnary s.1).length + 1) ^ df))
      (fun s => ((encVCOuter s).length + 1) ^ dis +
        if s.2.isSome then ((encVCOuter s).length + 1) ^ h1d
        else ((encVCOuter s).length + 1) ^ h2d +
          (((encVCOuter s).length + 1) ^ h3d +
            2 ^ s.1.2 * ((encPair encGraph encUnary s.1).length + 1) ^ df)) := by
    have hEq : vcOuterStep = fun s =>
        if s.2.isSome then ((s.1.1, s.1.2 + 1), s.2)
        else ((s.1.1, s.1.2 + 1), findCoverOfSize s.1.1 s.1.2) := by
      funext s; cases h : s.2 <;> simp [vcOuterStep, h]
    rw [hEq]
    exact his.inO.ite h1.inO (h2.inO.prod (hf.comp h3.inO))
  obtain ⟨dn, _, hn⟩ := (show ComputableInPolyTime
    (fun G : Graph => G.distinctVertices.length + 1) encGraph encNat by
      exact unary_to_binary.comp
        (unary_add.comp (((length_list encNat).comp
          Graph.computableInPolyTime_distinctVertices).prod (const 1)))).exists_degree
  obtain ⟨di, _, hi⟩ := (show ComputableInPolyTime
    (fun G : Graph => ((G, 0), (none : Option (List ℕ)))) encGraph encVCOuter by
      fun_prop).exists_degree
  obtain ⟨dfin, _, hfin⟩ := (show ComputableInPolyTime
    (fun s : VCOuterState => s.2.getD s.1.1.distinctVertices) encVCOuter (encList encNat) by
      exact optionGetDWithInput (snd _ _)
        (Graph.computableInPolyTime_distinctVertices.comp ((fst _ _).comp (fst _ _)))).exists_degree
  let B : Graph → ℕ := fun G =>
    2 * (2 * (encGraph G).length + (G.distinctVertices.length + 1) + 2) +
    ((2 * (encGraph G).length + 2) * G.distinctVertices.length + 1) + 2
  have hstate : ∀ G (k : ℕ), k ≤ G.distinctVertices.length + 1 →
      (encVCOuter (vcOuterStep^[k] ((G, 0), none))).length ≤ B G := by
    intro G k hk
    obtain ⟨hfst, hle, hgt⟩ := vcOuterStep_iter G k
    have hopt : (encOption (encList encNat) (vcOuterStep^[k] ((G, 0), none)).2).length ≤
        (2 * (encGraph G).length + 2) * G.distinctVertices.length + 1 := by
      by_cases hkn : k ≤ G.vertexCoverNum
      · simp [hle hkn, encOption_none]
      · obtain ⟨C, hC, _, hCV, _, hClen⟩ := hgt (by omega)
        rw [hC, encOption_some, List.length_cons]
        have hvc_le : G.vertexCoverNum ≤ G.distinctVertices.length := by
          have := (mem_VertexCover_iff_exists_card_le.mp (Graph.vertexCoverNum_mem_VertexCover G)).1
          rwa [← Graph.length_distinctVertices] at this
        have := length_encList_of_subset_vertices hCV (by omega)
        omega
    rw [encVCOuter, length_encPair, hfst, length_encPair]
    simp only [encUnary_apply, List.length_replicate, B]
    omega
  let R : Graph → ℕ := fun G =>
    (B G + 1) ^ dis + (B G + 1) ^ h1d + (B G + 1) ^ h2d + (B G + 1) ^ h3d +
      2 ^ G.vertexCoverNum * (B G + 1) ^ df
  have hround : ∀ G (k : ℕ), k ≤ G.distinctVertices.length + 1 →
      ((encVCOuter (vcOuterStep^[k] ((G, 0), none))).length + 1) ^ dis +
        (if (vcOuterStep^[k] ((G, 0), none)).2.isSome then
          ((encVCOuter (vcOuterStep^[k] ((G, 0), none))).length + 1) ^ h1d
        else
          ((encVCOuter (vcOuterStep^[k] ((G, 0), none))).length + 1) ^ h2d +
            (((encVCOuter (vcOuterStep^[k] ((G, 0), none))).length + 1) ^ h3d +
              2 ^ (vcOuterStep^[k] ((G, 0), none)).1.2 *
                ((encPair encGraph encUnary (vcOuterStep^[k] ((G, 0), none)).1).length + 1) ^ df))
        ≤ R G := by
    intro G k hk
    have hs := hstate G k hk
    have hdis := Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) dis
    have h1p := Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) h1d
    have h2p := Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) h2d
    have h3p := Nat.pow_le_pow_left (Nat.add_le_add_right hs 1) h3d
    obtain ⟨hfst, _, hgt⟩ := vcOuterStep_iter G k
    split_ifs with hisSome
    · dsimp only [R]; omega
    · have hk_le : k ≤ G.vertexCoverNum := by
        by_contra hgt_k
        push Not at hgt_k
        obtain ⟨C, hC, _⟩ := hgt hgt_k
        simp [hC] at hisSome
      have hpair_le :
          (encPair encGraph encUnary (vcOuterStep^[k] ((G, 0), none)).1).length ≤ B G := by
        have := length_le_encPair_left (encPair encGraph encUnary) (encOption (encList encNat))
          (vcOuterStep^[k] ((G, 0), none))
        exact this.trans hs
      have hpow_le : 2 ^ (vcOuterStep^[k] ((G, 0), none)).1.2 *
          ((encPair encGraph encUnary (vcOuterStep^[k] ((G, 0), none)).1).length + 1) ^ df ≤
          2 ^ G.vertexCoverNum * (B G + 1) ^ df := by
        rw [hfst] at hpair_le ⊢
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk_le)
          (Nat.pow_le_pow_left (Nat.add_le_add_right hpair_le 1) df)
      dsimp only [R]; omega
  have hit := hfin.inO.comp (ComputableInO.iterate hn.inO hi.inO hstep_inO hround hround hstate)
  have hcomp_eq : ∀ G, findMinVertexCover G =
      (vcOuterStep^[G.distinctVertices.length + 1] ((G, 0), none)).2.getD
        (vcOuterStep^[G.distinctVertices.length + 1] ((G, 0), none)).1.1.distinctVertices := by
    intro G
    have hfst := (vcOuterStep_iter G (G.distinctVertices.length + 1)).1
    unfold findMinVertexCover
    rw [hfst]
  have hit' := hit.of_enc_eq (g := findMinVertexCover) (encC := encList encNat) (fun G => by
    rw [hcomp_eq G]; rfl)
  have hBpoly : PolyBounded (fun G : Graph => (encGraph G).length) B := by
    have hv : PolyBounded (fun G : Graph => (encGraph G).length)
        (fun G => G.distinctVertices.length) :=
      ((length_list encNat).comp Graph.computableInPolyTime_distinctVertices).polyBounded
    dsimp only [B]
    growth_poly
  have hpoly : PolyBounded (fun G : Graph => (encGraph G).length)
      (fun G => ((encGraph G).length + 1) ^ dn + ((encGraph G).length + 1) ^ di +
        (B G + 1) ^ dfin + (G.distinctVertices.length + 2) *
          ((B G + 1) ^ dis + (B G + 1) ^ h1d + (B G + 1) ^ h2d + (B G + 1) ^ h3d +
            (B G + 1) ^ df + B G + (G.distinctVertices.length + 3) ^ 2)) := by
    have hv : PolyBounded (fun G : Graph => (encGraph G).length)
        (fun G => G.distinctVertices.length) :=
      ((length_list encNat).comp Graph.computableInPolyTime_distinctVertices).polyBounded
    growth_poly
  obtain ⟨Cp, E, hCp⟩ := hpoly.exists_le
  refine ⟨E, (ComputableInTimeO.of_computableInO hit' (T := fun G =>
    (Cp : ℝ) * ((2 : ℝ) ^ (G.vertexCoverNum : ℝ) * ((encGraph G).length + 1) ^ E)) fun G => ?_).mono
      Cp (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)) fun _ => by positivity⟩
  have hP := hCp G
  have hst_end := hstate G (G.distinctVertices.length + 1) le_rfl
  have hfin_end : ((encVCOuter (vcOuterStep^[G.distinctVertices.length + 1]
      ((G, 0), none))).length + 1) ^ dfin ≤ (B G + 1) ^ dfin :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hst_end 1) dfin
  have hlen_n : (encNat (G.distinctVertices.length + 1)).length + 1 ≤
      G.distinctVertices.length + 3 := by
    have h1 : (encNat (G.distinctVertices.length + 1)).length ≤
        G.distinctVertices.length + 2 :=
      (length_encNat_mono Nat.lt_two_pow_self.le).trans_eq
        (length_encNat_two_pow (G.distinctVertices.length + 1))
    omega
  have h2pow_pos : (1 : ℕ) ≤ 2 ^ G.vertexCoverNum := Nat.one_le_two_pow
  have hnat_bound :
      ((encGraph G).length + 1) ^ dn + ((encGraph G).length + 1) ^ di +
      (G.distinctVertices.length + 1 + 1) *
        (R G + B G + ((encNat (G.distinctVertices.length + 1)).length + 1) ^ 2) +
      ((encVCOuter (vcOuterStep^[G.distinctVertices.length + 1] ((G, 0), none))).length + 1) ^ dfin
      ≤ 2 ^ G.vertexCoverNum * (Cp * ((encGraph G).length + 1) ^ E) := by
    have hsq : ((encNat (G.distinctVertices.length + 1)).length + 1) ^ 2 ≤
        (G.distinctVertices.length + 3) ^ 2 := Nat.pow_le_pow_left hlen_n 2
    have hRle : R G + B G + ((encNat (G.distinctVertices.length + 1)).length + 1) ^ 2 ≤
        2 ^ G.vertexCoverNum *
          ((B G + 1) ^ dis + (B G + 1) ^ h1d + (B G + 1) ^ h2d + (B G + 1) ^ h3d +
            (B G + 1) ^ df + B G + (G.distinctVertices.length + 3) ^ 2) := by
      let rest := (B G + 1) ^ dis + (B G + 1) ^ h1d + (B G + 1) ^ h2d + (B G + 1) ^ h3d +
        B G + (G.distinctVertices.length + 3) ^ 2
      have hrest : rest ≤ 2 ^ G.vertexCoverNum * rest := Nat.le_mul_of_pos_left _ h2pow_pos
      have hmul_eq : 2 ^ G.vertexCoverNum * (rest + (B G + 1) ^ df) =
          2 ^ G.vertexCoverNum * rest + 2 ^ G.vertexCoverNum * (B G + 1) ^ df :=
        Nat.mul_add _ _ _
      have hrhs_eq : (B G + 1) ^ dis + (B G + 1) ^ h1d + (B G + 1) ^ h2d + (B G + 1) ^ h3d +
          (B G + 1) ^ df + B G + (G.distinctVertices.length + 3) ^ 2 =
          rest + (B G + 1) ^ df := by
        dsimp only [rest]; omega
      rw [hrhs_eq, hmul_eq]
      dsimp only [R, rest] at *
      omega
    have h1le : ((encGraph G).length + 1) ^ dn + ((encGraph G).length + 1) ^ di +
        ((encVCOuter (vcOuterStep^[G.distinctVertices.length + 1] ((G, 0), none))).length + 1)
          ^ dfin ≤ 2 ^ G.vertexCoverNum *
          (((encGraph G).length + 1) ^ dn + ((encGraph G).length + 1) ^ di +
            (B G + 1) ^ dfin) := by
      have hsum : ((encGraph G).length + 1) ^ dn + ((encGraph G).length + 1) ^ di +
          ((encVCOuter (vcOuterStep^[G.distinctVertices.length + 1] ((G, 0), none))).length + 1)
            ^ dfin ≤
          ((encGraph G).length + 1) ^ dn + ((encGraph G).length + 1) ^ di +
            (B G + 1) ^ dfin := by omega
      exact hsum.trans (Nat.le_mul_of_pos_left _ h2pow_pos)
    have h2le : (G.distinctVertices.length + 1 + 1) *
        (R G + B G + ((encNat (G.distinctVertices.length + 1)).length + 1) ^ 2) ≤
        2 ^ G.vertexCoverNum * ((G.distinctVertices.length + 2) *
          ((B G + 1) ^ dis + (B G + 1) ^ h1d + (B G + 1) ^ h2d + (B G + 1) ^ h3d +
            (B G + 1) ^ df + B G + (G.distinctVertices.length + 3) ^ 2)) := by
      have hmul := Nat.mul_le_mul_left (G.distinctVertices.length + 2) hRle
      have heq1 : G.distinctVertices.length + 1 + 1 = G.distinctVertices.length + 2 := by omega
      rw [heq1]
      exact hmul.trans_eq (by ring)
    have hcomb := Nat.add_le_add h1le h2le
    rw [← Nat.mul_add] at hcomb
    exact (by omega : _ ≤ _).trans (hcomb.trans (Nat.mul_le_mul_left _ hP))
  have hcast : ((2 ^ G.vertexCoverNum * (Cp * ((encGraph G).length + 1) ^ E) : ℕ) : ℝ) =
      (Cp : ℝ) * ((2 : ℝ) ^ (G.vertexCoverNum : ℝ) * ((encGraph G).length + 1) ^ E) := by
    rw [Real.rpow_natCast]
    push_cast
    ring
  exact (Nat.cast_le.mpr hnat_bound).trans_eq hcast

end Papers.arxiv_2208_01953
