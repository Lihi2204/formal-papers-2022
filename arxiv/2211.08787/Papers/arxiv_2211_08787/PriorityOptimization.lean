module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Max Philip Stachon, "On
   Minimization and Learning of Deterministic $ω$-Automata in the Presence of Don't Care Words",
   arXiv:2211.08787, https://arxiv.org/abs/2211.08787, DOI: https://doi.org/10.46298/fi.10322.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08787.Defs
public import Papers.arxiv_2211_08787.Congruence
public import Papers.arxiv_2211_08787.Encodings
public import Papers.arxiv_2211_08787.PriorityOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Don't Care Parity Optimization (Section 3)

Formalizes Lemma `lem:poly-subset-priority-oracle` (`main.tex:314-343`) and Theorem `thm:prio-opt`
(`main.tex:282-284`, Generalized Don't Care Priority Optimization) of Löding & Stachon
(`arXiv:2211.08787`), together with the Figure 1 (`fig:prio-opt`) concrete illustration.

## Main definitions

* `msccOf`: computes the maximal strongly connected component containing a vertex `u` in an induced
  finite directed graph (empty if `u` lies on no cycle).
* `FinTS.toDAOn`, `FinDPA.toDPAOn`: alphabet-recast realizations of concrete transition systems
  and parity automata over `Fin k`.
* `subsetParityOracleAlg`: polynomial-time implementation of the Subset-Parity-Oracle $U_t(P')$
  via reachable nontrivial MSCCs of restricted subgraphs of $\mathcal{A} \times \mathcal{D}$.
* `genDontCarePriorityOpt`: polynomial-time algorithm solving Generalized Don't Care Priority
  Optimization (`thm:prio-opt`).

## Main results

* `mem_msccOf_iff`, `computableInPolyTime_msccOf`: exact semantics and polynomial-time certificate
  for `msccOf`.
* `mem_subsetParityOracleAlg_iff` & `computableInPolyTime_subsetParityOracleAlg`
  (`lem:poly-subset-priority-oracle`): exact agreement with `subsetUnion` and polynomial-time
  computability.
* `genDontCarePriorityOpt_spec` & `computableInPolyTime_genDontCarePriorityOpt`
  (`thm:prio-opt`): decides existence and constructs a $D$-equivalent parity condition on `T'` with
  the minimum possible number of priorities in polynomial time.
* `fig1_priority_optimization`: concrete witness verifying Figure 1 (`fig:prio-opt`).
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Set Turing.MultiTapeTM

/-! ### Alphabet-Recast Semantic Realizations -/

/-- Semantic realization of a well-formed `FinTS` over `Fin k` when `k = T.numSymbols`. -/
@[expose]
def FinTS.toDAOn (T : FinTS) (hT : T.WellFormed) {k : ℕ} (hk : k = T.numSymbols) :
    DA (Fin T.numStates) (Fin k) where
  tr q a := (T.toDA hT).tr q ⟨a.1, hk ▸ a.2⟩
  start := (T.toDA hT).start

/-- Semantic realization of a well-formed `FinDPA` over `Fin k` when `k = A.toTS.numSymbols`. -/
@[expose]
def FinDPA.toDPAOn (A : FinDPA) (hA : A.WellFormed) {k : ℕ} (hk : k = A.toTS.numSymbols) :
    DPA (Fin A.toTS.numStates) (Fin k) where
  toDA := A.toTS.toDAOn (FinDPA.wellFormed_iff.1 hA).1 hk
  prio q := A.prio.getD q.1 0

/-- `FinDPA.toDPAOn` at `rfl` is definitionally `FinDPA.toDPA`. -/
theorem FinDPA.toDPAOn_rfl (A : FinDPA) (hA : A.WellFormed) :
    A.toDPAOn hA rfl = A.toDPA hA :=
  rfl

/-! ### Maximal Strongly Connected Component Primitive (`msccOf`) -/

section MSCCPrimitive

variable {α : Type} [BEq α] [LawfulBEq α]

/-- Computes the maximal nontrivial strongly connected component containing `u` inside the induced
subgraph `(verts, hasEdge)`: the list of vertices `v` mutually reachable from `u` via nonempty
paths inside `verts`. Returns `[]` if `u` lies on no cycle in `verts`. -/
@[expose]
def msccOf (verts : List α) (hasEdge : α → α → Bool) (u : α) : List α :=
  (reachPosListFrom verts hasEdge u).filter fun v =>
    (reachPosListFrom verts hasEdge v).contains u

/-- Exact characterization of membership in `msccOf`. -/
theorem mem_msccOf_iff (verts : List α) (hasEdge : α → α → Bool) {u : α} (huV : u ∈ verts)
    (v : α) :
    v ∈ msccOf verts hasEdge u ↔
      v ∈ verts ∧
        Relation.TransGen (fun x y => x ∈ verts ∧ y ∈ verts ∧ hasEdge x y = true) u v ∧
        Relation.TransGen (fun x y => x ∈ verts ∧ y ∈ verts ∧ hasEdge x y = true) v u := by
  simp only [msccOf, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨hv_fwd, hu_bwd⟩
    obtain ⟨hvV, h_uv⟩ := (mem_reachPosListFrom_iff verts hasEdge huV v).1 hv_fwd
    obtain ⟨_, h_vu⟩ := (mem_reachPosListFrom_iff verts hasEdge hvV u).1 hu_bwd
    exact ⟨hvV, h_uv, h_vu⟩
  · rintro ⟨hvV, h_uv, h_vu⟩
    exact ⟨(mem_reachPosListFrom_iff verts hasEdge huV v).2 ⟨hvV, h_uv⟩,
      (mem_reachPosListFrom_iff verts hasEdge hvV u).2 ⟨huV, h_vu⟩⟩

/-- Every element of `msccOf` lies in `verts`. -/
theorem msccOf_subset (verts : List α) (hasEdge : α → α → Bool) {u : α} (huV : u ∈ verts) :
    ∀ v ∈ msccOf verts hasEdge u, v ∈ verts := fun v hv =>
  ((mem_msccOf_iff verts hasEdge huV v).1 hv).1

/-- Uniform polynomial-time certificate for `msccOf`. -/
theorem computableInPolyTime_msccOf {γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {verts : γ → List α} {hasEdge : γ → α → α → Bool} {u : γ → α}
    (hverts : ComputableInPolyTime verts encIn (encList encA))
    (hedge : ComputableInPolyTime (fun p : (γ × α) × α => hasEdge p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encA) encA) encBool)
    (hu : ComputableInPolyTime u encIn encA) :
    ComputableInPolyTime (fun x => msccOf (verts x) (hasEdge x) (u x))
      encIn (encList encA) := by
  have hfwd : ComputableInPolyTime (fun x => reachPosListFrom (verts x) (hasEdge x) (u x))
      encIn (encList encA) :=
    computableInPolyTime_reachPosListFrom hverts hedge hu
  have hedge' : ComputableInPolyTime
      (fun p : ((γ × α) × α) × α => hasEdge p.1.1.1 p.1.2 p.2)
      (encPair (encPair (encPair encIn encA) encA) encA) encBool := by
    have h1 := ComputableInPolyTime.fst (encPair (encPair encIn encA) encA) encA
    have h2 := ComputableInPolyTime.snd (encPair (encPair encIn encA) encA) encA
    exact hedge.comp ((h1.fst'.fst'.prod h1.snd').prod h2)
  have hbwd : ComputableInPolyTime
      (fun p : γ × α => reachPosListFrom (verts p.1) (hasEdge p.1) p.2)
      (encPair encIn encA) (encList encA) :=
    computableInPolyTime_reachPosListFrom (hverts.comp (ComputableInPolyTime.fst _ _))
      hedge' (ComputableInPolyTime.snd _ _)
  have htest : ComputableInPolyTime
      (fun p : γ × α => (reachPosListFrom (verts p.1) (hasEdge p.1) p.2).contains (u p.1))
      (encPair encIn encA) encBool :=
    ComputableInPolyTime.contains hbwd (hu.comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.filterWithInput hfwd htest

end MSCCPrimitive

/-! ### Generic Bridge: Concrete Induced Graph vs. `DA` Paths and Nontrivial SCCs -/

section GraphDABridge

variable {State Symbol : Type}

/-- Translating `ReflTransGen` of 1-step edges into `ReachableFrom`. -/
theorem reachableFrom_of_reflTransGen_tr (T : DA State Symbol) {u v : State}
    (h : Relation.ReflTransGen (fun x y => ∃ a : Symbol, T.tr x a = y) u v) :
    ReachableFrom T u v := by
  induction h with
  | refl => exact reachableFrom_iff.2 ⟨[], rfl⟩
  | tail _ hstep ih =>
    obtain ⟨w, hw⟩ := reachableFrom_iff.1 ih
    obtain ⟨a, ha⟩ := hstep
    exact reachableFrom_iff.2 ⟨w ++ [a], by rw [FLTS.mtr_append_eq, hw]; exact ha⟩

/-- Translating `ReachableFrom` into `ReflTransGen` of 1-step edges. -/
theorem reflTransGen_tr_of_reachableFrom (T : DA State Symbol) {u v : State}
    (h : ReachableFrom T u v) :
    Relation.ReflTransGen (fun x y => ∃ a : Symbol, T.tr x a = y) u v := by
  rcases reachableFrom_iff.1 h with ⟨w, rfl⟩
  clear h
  induction w generalizing u with
  | nil => exact Relation.ReflTransGen.refl
  | cons a w ih =>
    exact Relation.ReflTransGen.head ⟨a, rfl⟩ (ih (u := T.tr u a))

/-- Translating `TransGen` inside a subset `S` into `NonemptyPathIn T S`. -/
theorem nonemptyPathIn_of_transGen_sub (T : DA State Symbol) {S : Set State} {u v : State}
    (h : Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ ∃ a : Symbol, T.tr x a = y) u v) :
    NonemptyPathIn T S u v := by
  induction h with
  | single hstep =>
    obtain ⟨hxS, hyS, a, ha⟩ := hstep
    rw [nonemptyPathIn_iff]
    refine ⟨[a], List.cons_ne_nil _ _, ha, fun k hk => ?_⟩
    cases k with
    | zero => simpa using hxS
    | succ k' =>
      have hk0 : k' = 0 := by simp at hk; omega
      subst hk0
      change T.tr u a ∈ S
      rwa [ha]
  | tail _ hstep ih =>
    obtain ⟨hxS, hyS, a, ha⟩ := hstep
    exact nonemptyPathIn_trans ih (nonemptyPathIn_iff.2 ⟨[a], List.cons_ne_nil _ _, ha,
      fun k hk => by
      cases k with
      | zero => simpa using hxS
      | succ k' =>
        have hk0 : k' = 0 := by simp at hk; omega
        subst hk0
        change T.tr _ a ∈ S
        rwa [ha]⟩)

/-- Translating `NonemptyPathIn T S` into `TransGen` inside `S`. -/
theorem transGen_sub_of_nonemptyPathIn (T : DA State Symbol) {S : Set State} {u v : State}
    (h : NonemptyPathIn T S u v) :
    Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ ∃ a : Symbol, T.tr x a = y) u v := by
  obtain ⟨w, hw, hmv, hin⟩ := nonemptyPathIn_iff.1 h
  clear h
  induction w generalizing u with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    have huS : u ∈ S := by simpa using hin 0 (Nat.zero_le _)
    have hnextS : T.tr u a ∈ S := hin 1 (by simp)
    cases w with
    | nil =>
      exact Relation.TransGen.single ⟨huS, hmv ▸ hnextS, a, hmv⟩
    | cons b w' =>
      exact Relation.TransGen.head ⟨huS, hnextS, a, rfl⟩
        (ih (u := T.tr u a) (List.cons_ne_nil _ _) hmv
          (fun k hk => by
            have := hin (k + 1) (by simp at hk ⊢; omega)
            simpa [FLTS.mtr] using this))

/-- In any finite graph on `S`, any mutually `TransGen`-reachable component around `u ∈ S`
(provided `u` reaches itself via `TransGen`) is a `IsNontrivialSCC` inside `T`. -/
theorem isNontrivialSCC_of_mutual_transGen (T : DA State Symbol) {S : Set State} {u : State}
    (huS : u ∈ S)
    (hloop : Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ ∃ a : Symbol, T.tr x a = y) u u) :
    let R := fun x y => x ∈ S ∧ y ∈ S ∧ ∃ a : Symbol, T.tr x a = y
    let M : Set State := { v | v ∈ S ∧ Relation.TransGen R u v ∧ Relation.TransGen R v u }
    IsNontrivialSCC T M := by
  intro R M
  rw [isNontrivialSCC_iff]
  refine ⟨⟨u, huS, hloop, hloop⟩, fun p hp q hq => ?_⟩
  have hlift : ∀ {x y : State}, Relation.TransGen R x y →
      Relation.TransGen R u x → Relation.TransGen R y u →
      NonemptyPathIn T M x y := by
    intro x y hxy
    induction hxy with
    | @single y' hstep =>
      intro hux hyu
      obtain ⟨hxS, hyS, a, ha⟩ := hstep
      have hxu : Relation.TransGen R x u := Relation.TransGen.head ⟨hxS, hyS, a, ha⟩ hyu
      have huy : Relation.TransGen R u y' := hux.tail ⟨hxS, hyS, a, ha⟩
      rw [nonemptyPathIn_iff]
      refine ⟨[a], List.cons_ne_nil _ _, ha, fun k hk => ?_⟩
      cases k with
      | zero => exact ⟨hxS, hux, hxu⟩
      | succ k' =>
        have hk0 : k' = 0 := by simp at hk; omega
        subst hk0
        change T.tr x a ∈ M
        rw [ha]
        exact ⟨hyS, huy, hyu⟩
    | @tail b c hab hbc ih =>
      intro hux hcu
      have hbu : Relation.TransGen R b u := Relation.TransGen.head hbc hcu
      have hub : Relation.TransGen R u b := hux.trans hab
      have h1 := ih hux hbu
      obtain ⟨hbS, hcS, a, ha⟩ := hbc
      have huc : Relation.TransGen R u c := hub.tail ⟨hbS, hcS, a, ha⟩
      have h2 : NonemptyPathIn T M b c := nonemptyPathIn_iff.2
        ⟨[a], List.cons_ne_nil _ _, ha, fun k hk => by
          cases k with
          | zero => exact ⟨hbS, hub, hbu⟩
          | succ k' =>
            have hk0 : k' = 0 := by simp at hk; omega
            subst hk0
            change T.tr b a ∈ M
            rw [ha]
            exact ⟨hcS, huc, hcu⟩⟩
      exact nonemptyPathIn_trans h1 h2
  exact nonemptyPathIn_trans (hlift hp.2.2 hp.2.1 hloop) (hlift hq.2.1 hloop hq.2.2)

end GraphDABridge

/-! ### Lemma `lem:poly-subset-priority-oracle`: Product-MSCC Subset-Parity-Oracle -/

section SubsetParityOracleImpl

/-- Cartesian product of two lists. -/
@[expose]
def listCartesian {α β : Type} (as : List α) (bs : List β) : List (α × β) :=
  as.flatMap fun a => bs.map fun b => (a, b)

/-- `listCartesian` on an empty first list is empty. -/
@[simp]
theorem listCartesian_nil {α β : Type} (bs : List β) :
    listCartesian ([] : List α) bs = [] :=
  rfl

/-- `listCartesian` on a cons first list prepends pairs with the head. -/
theorem listCartesian_cons {α β : Type} (a : α) (as : List α) (bs : List β) :
    listCartesian (a :: as) bs = (bs.map fun b => (a, b)) ++ listCartesian as bs :=
  rfl

/-- Membership characterization for `listCartesian`. -/
theorem mem_listCartesian_iff {α β : Type} {as : List α} {bs : List β} {p : α × β} :
    p ∈ listCartesian as bs ↔ p.1 ∈ as ∧ p.2 ∈ bs := by
  simp only [listCartesian, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩; exact ⟨p.1, h1, p.2, h2, rfl⟩

/-- All vertex pairs `(q₁, q₂)` of the product automaton `A × D`. -/
@[expose]
def prodVerts (A D : FinDPA) : List (ℕ × ℕ) :=
  listCartesian (List.range A.toTS.numStates) (List.range D.toTS.numStates)

/-- 1-step transition relation in the product `A × D`. -/
@[expose]
def prodHasEdge (A D : FinDPA) (u v : ℕ × ℕ) : Bool :=
  (List.range A.toTS.numSymbols).any fun a =>
    (A.toTS.step u.1 a == v.1) && (D.toTS.step u.2 a == v.2)

/-- Reachable states $\hat{Q}$ of the product `A × D` from `(A.start, D.start)`. -/
@[expose]
def prodReach (A D : FinDPA) : List (ℕ × ℕ) :=
  reachListFrom (prodVerts A D) (prodHasEdge A D) (A.toTS.start, D.toTS.start)

/-- Restricted vertex set of $\hat{\mathcal{A}}_{P', i, j}$ (`main.tex:337`). -/
@[expose]
def subVertsPair (A D : FinDPA) (h P' : List ℕ) (i j : ℕ) : List (ℕ × ℕ) :=
  (prodReach A D).filter fun u =>
    P'.contains (h.getD u.1 0) &&
      decide (A.prio.getD u.1 0 ≤ i) &&
      decide (D.prio.getD u.2 0 ≤ j)

/-- Polynomial-time Subset-Parity-Oracle algorithm (`lem:poly-subset-priority-oracle`,
`main.tex:332-341`): returns the list of states `q' < T'.numStates` lying in $U_t(P')$. -/
@[expose]
def subsetParityOracleAlg (A D : FinDPA) (T' : FinTS) (h : List ℕ) (t : Bool) (P' : List ℕ) :
    List ℕ :=
  let iList := A.prio.filter fun i => i.testBit 0 == t
  let jList := D.prio.filter fun j => j.testBit 0
  let ijPairs := listCartesian iList jList
  (List.range T'.numStates).filter fun q' =>
    ijPairs.any fun ij =>
      let sub := subVertsPair A D h P' ij.1 ij.2
      sub.any fun u =>
        (h.getD u.1 0 == q') &&
          let m := msccOf sub (prodHasEdge A D) u
          m.contains u &&
            (m.any fun v => A.prio.getD v.1 0 == ij.1) &&
            (m.any fun v => D.prio.getD v.2 0 == ij.2)

/-- Every state index returned by `subsetParityOracleAlg` is strictly below `T'.numStates`. -/
theorem lt_numStates_of_mem_subsetParityOracleAlg {A D : FinDPA} {T' : FinTS} {h : List ℕ}
    {t : Bool} {P' : List ℕ} {q' : ℕ} (hq' : q' ∈ subsetParityOracleAlg A D T' h t P') :
    q' < T'.numStates := by
  simp only [subsetParityOracleAlg, List.mem_filter, List.mem_range] at hq'
  exact hq'.1

private theorem mem_prodVerts_iff (A D : FinDPA) (u : ℕ × ℕ) :
    u ∈ prodVerts A D ↔ u.1 < A.toTS.numStates ∧ u.2 < D.toTS.numStates := by
  simp [prodVerts, mem_listCartesian_iff]

private theorem prodHasEdge_eq_true_iff {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    {u v : Fin A.toTS.numStates × Fin D.toTS.numStates} :
    prodHasEdge A D (u.1.1, u.2.1) (v.1.1, v.2.1) = true ↔
      ∃ a : Fin A.toTS.numSymbols,
        ((A.toDPA hA).toDA.prod (D.toDPAOn hD hsymD).toDA).tr u a = v := by
  simp only [prodHasEdge, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    refine ⟨⟨a, ha⟩, Prod.ext (Fin.ext h1) (Fin.ext h2)⟩
  · rintro ⟨a, ha⟩
    refine ⟨a.1, a.2, ?_, ?_⟩
    · exact congrArg (fun p => p.1.1) ha
    · exact congrArg (fun p => p.2.1) ha

/-- Exact characterization of `prodReach A D` as reachable states of `A.toDA.prod D.toDA`. -/
theorem mem_prodReach_iff {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (u : ℕ × ℕ) :
    u ∈ prodReach A D ↔
      ∃ (hu1 : u.1 < A.toTS.numStates) (hu2 : u.2 < D.toTS.numStates),
        ReachableFrom ((A.toDPA hA).toDA.prod (D.toDPAOn hD hsymD).toDA)
          ((A.toDPA hA).toDA.prod (D.toDPAOn hD hsymD).toDA).start
          (⟨u.1, hu1⟩, ⟨u.2, hu2⟩) := by
  let T := (A.toDPA hA).toDA.prod (D.toDPAOn hD hsymD).toDA
  have hstart1 : A.toTS.start < A.toTS.numStates :=
    (FinTS.wellFormed_iff.1 (FinDPA.wellFormed_iff.1 hA).1).2.1
  have hstart2 : D.toTS.start < D.toTS.numStates :=
    (FinTS.wellFormed_iff.1 (FinDPA.wellFormed_iff.1 hD).1).2.1
  rw [prodReach, mem_reachListFrom_iff]
  constructor
  · rintro ⟨_, huV, hrel⟩
    obtain ⟨hu1, hu2⟩ := (mem_prodVerts_iff A D u).1 huV
    refine ⟨hu1, hu2, reachableFrom_of_reflTransGen_tr T ?_⟩
    -- Lift `ReflTransGen` on `ℕ × ℕ` inside `prodVerts` to `ReflTransGen` on `Fin × Fin`.
    have hlift : ∀ {x y : ℕ × ℕ},
        Relation.ReflTransGen
          (fun p q => p ∈ prodVerts A D ∧ q ∈ prodVerts A D ∧ prodHasEdge A D p q = true) x y →
        ∀ (hx1 : x.1 < A.toTS.numStates) (hx2 : x.2 < D.toTS.numStates)
          (hy1 : y.1 < A.toTS.numStates) (hy2 : y.2 < D.toTS.numStates),
        Relation.ReflTransGen (fun p q => ∃ a, T.tr p a = q)
          (⟨x.1, hx1⟩, ⟨x.2, hx2⟩) (⟨y.1, hy1⟩, ⟨y.2, hy2⟩) := by
      intro x y hxy
      induction hxy with
      | refl => intro _ _ _ _; exact Relation.ReflTransGen.refl
      | @tail b c hab hbc ih =>
        intro hx1 hx2 hc1 hc2
        obtain ⟨hb1, hb2⟩ := (mem_prodVerts_iff A D b).1 hbc.1
        have hstep : ∃ a, T.tr (⟨b.1, hb1⟩, ⟨b.2, hb2⟩) a = (⟨c.1, hc1⟩, ⟨c.2, hc2⟩) :=
          (prodHasEdge_eq_true_iff hA hD hsymD).1 hbc.2.2
        exact (ih hx1 hx2 hb1 hb2).tail hstep
    exact hlift hrel hstart1 hstart2 hu1 hu2
  · rintro ⟨hu1, hu2, hreach⟩
    have hrt := reflTransGen_tr_of_reachableFrom T hreach
    refine ⟨(mem_prodVerts_iff A D _).2 ⟨hstart1, hstart2⟩,
      (mem_prodVerts_iff A D u).2 ⟨hu1, hu2⟩, ?_⟩
    have hdown : ∀ {p q : Fin A.toTS.numStates × Fin D.toTS.numStates},
        Relation.ReflTransGen (fun x y => ∃ a, T.tr x a = y) p q →
        Relation.ReflTransGen
          (fun x y => x ∈ prodVerts A D ∧ y ∈ prodVerts A D ∧ prodHasEdge A D x y = true)
          (p.1.1, p.2.1) (q.1.1, q.2.1) := by
      intro p q hpq
      induction hpq with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact ih.tail ⟨(mem_prodVerts_iff A D _).2 ⟨b.1.2, b.2.2⟩,
          (mem_prodVerts_iff A D _).2 ⟨c.1.2, c.2.2⟩,
          (prodHasEdge_eq_true_iff hA hD hsymD).2 hbc⟩
    exact hdown hrt

/-- **Lemma `lem:poly-subset-priority-oracle` (`main.tex:314-343`, semantic soundness and
completeness)**: For well-formed `A, D, T', h` over a common alphabet, `subsetParityOracleAlg`
computes the exact Subset-Parity-Oracle $U_t(P')$. -/
theorem mem_subsetParityOracleAlg_iff {A D : FinDPA} {T' : FinTS} {h : List ℕ}
    (hA : A.WellFormed) (hD : D.WellFormed) (hT' : T'.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hsymT' : A.toTS.numSymbols = T'.numSymbols)
    (hh : FinHomWellFormed A.toTS T' h)
    (t : Bool) (P' : List ℕ) (q' : Fin T'.numStates) :
    q'.1 ∈ subsetParityOracleAlg A D T' h t P' ↔
      q' ∈ (if t then subsetUnion (reqRejecting (A.toDPA hA) (D.toDPAOn hD hsymD)
              (finHomToDAHom (FinDPA.wellFormed_iff.1 hA).1 hT' h hh hsymT'))
            else subsetUnion (reqAccepting (A.toDPA hA) (D.toDPAOn hD hsymD)
              (finHomToDAHom (FinDPA.wellFormed_iff.1 hA).1 hT' h hh hsymT')))
        { r : Fin T'.numStates | r.1 ∈ P' } := by
  let A_dpa := A.toDPA hA
  let D_dpa := D.toDPAOn hD hsymD
  let hHom := finHomToDAHom (FinDPA.wellFormed_iff.1 hA).1 hT' h hh hsymT'
  let P_set : Set (Fin T'.numStates) := { r | r.1 ∈ P' }
  let T_prod := A_dpa.toDA.prod D_dpa.toDA
  have hAlen : A.prio.length = A.toTS.numStates := (FinDPA.wellFormed_iff.1 hA).2
  have hDlen : D.prio.length = D.toTS.numStates := (FinDPA.wellFormed_iff.1 hD).2
  have hAprio_mem : ∀ q : Fin A.toTS.numStates, A.prio.getD q.1 0 ∈ A.prio := fun q => by
    have hlt : q.1 < A.prio.length := hAlen.symm ▸ q.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hDprio_mem : ∀ q : Fin D.toTS.numStates, D.prio.getD q.1 0 ∈ D.prio := fun q => by
    have hlt : q.1 < D.prio.length := hDlen.symm ▸ q.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact List.getElem_mem hlt
  have hinfProd_fst : ∀ α : ωSequence (Fin A.toTS.numSymbols),
      Prod.fst '' (T_prod.run α).infOcc = (A_dpa.run α).infOcc := fun α =>
    ((prodFstHom A_dpa.toDA D_dpa.toDA).infOcc_run_eq α).symm
  have hinfProd_snd : ∀ α : ωSequence (Fin A.toTS.numSymbols),
      Prod.snd '' (T_prod.run α).infOcc = (D_dpa.run α).infOcc := fun α =>
    ((prodSndHom A_dpa.toDA D_dpa.toDA).infOcc_run_eq α).symm
  constructor
  · intro hmem
    simp only [subsetParityOracleAlg, List.mem_filter, List.mem_range, List.any_eq_true,
      mem_listCartesian_iff, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hmem
    obtain ⟨_, ⟨i, j⟩, ⟨⟨_, hi_par⟩, ⟨_, hj_odd⟩⟩, u, hu_sub,
      ⟨hu_q', ⟨⟨hu_m, ⟨v₁, hv₁_m, hv₁_i⟩⟩, ⟨v₂, hv₂_m, hv₂_j⟩⟩⟩⟩ := hmem
    set sub := subVertsPair A D h P' i j
    -- Every vertex of `sub` is a reachable product state in `Fin × Fin`.
    have hsub_reach : ∀ w ∈ sub, w ∈ prodReach A D ∧
        h.getD w.1 0 ∈ P' ∧ A.prio.getD w.1 0 ≤ i ∧ D.prio.getD w.2 0 ≤ j := by
      intro w hw
      simp only [sub, subVertsPair, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
        decide_eq_true_eq] at hw
      exact ⟨hw.1, hw.2.1.1, hw.2.1.2, hw.2.2⟩
    -- Lift `sub` and `msccOf sub (prodHasEdge A D) u` to `Set (Fin × Fin)`.
    let S_sub : Set (Fin A.toTS.numStates × Fin D.toTS.numStates) :=
      { p | (p.1.1, p.2.1) ∈ sub }
    obtain ⟨hu1, hu2, hu_reach⟩ := (mem_prodReach_iff hA hD hsymD u).1 (hsub_reach u hu_sub).1
    let uF : Fin A.toTS.numStates × Fin D.toTS.numStates := (⟨u.1, hu1⟩, ⟨u.2, hu2⟩)
    -- Lift `TransGen` inside `sub` to `TransGen` inside `S_sub` on `T_prod`.
    have hliftTG : ∀ {x y : ℕ × ℕ},
        Relation.TransGen (fun a b => a ∈ sub ∧ b ∈ sub ∧ prodHasEdge A D a b = true) x y →
        ∀ (hx1 : x.1 < A.toTS.numStates) (hx2 : x.2 < D.toTS.numStates)
          (hy1 : y.1 < A.toTS.numStates) (hy2 : y.2 < D.toTS.numStates),
        Relation.TransGen (fun a b => a ∈ S_sub ∧ b ∈ S_sub ∧ ∃ sym, T_prod.tr a sym = b)
          (⟨x.1, hx1⟩, ⟨x.2, hx2⟩) (⟨y.1, hy1⟩, ⟨y.2, hy2⟩) := by
      intro x y hxy
      induction hxy with
      | single hstep =>
        intro hx1 hx2 hy1 hy2
        exact Relation.TransGen.single ⟨hstep.1, hstep.2.1,
          (prodHasEdge_eq_true_iff hA hD hsymD).1 hstep.2.2⟩
      | @tail b c hab hbc ih =>
        intro hx1 hx2 hc1 hc2
        obtain ⟨hb1, hb2, _⟩ := (mem_prodReach_iff hA hD hsymD b).1 (hsub_reach b hbc.1).1
        exact (ih hx1 hx2 hb1 hb2).tail ⟨hbc.1, hbc.2.1,
          (prodHasEdge_eq_true_iff hA hD hsymD).1 hbc.2.2⟩
    have hu_loop_nat := ((mem_msccOf_iff sub (prodHasEdge A D) hu_sub u).1 hu_m).2.1
    have hu_loop := hliftTG hu_loop_nat hu1 hu2 hu1 hu2
    let R_sub := fun a b : Fin A.toTS.numStates × Fin D.toTS.numStates =>
      a ∈ S_sub ∧ b ∈ S_sub ∧ ∃ sym, T_prod.tr a sym = b
    let M_set : Set (Fin A.toTS.numStates × Fin D.toTS.numStates) :=
      { p | p ∈ S_sub ∧ Relation.TransGen R_sub uF p ∧ Relation.TransGen R_sub p uF }
    have hM_scc : IsNontrivialSCC T_prod M_set :=
      isNontrivialSCC_of_mutual_transGen T_prod hu_sub hu_loop
    have huF_M : uF ∈ M_set := ⟨hu_sub, hu_loop, hu_loop⟩
    -- Obtain an ultimately periodic word `α` whose product infinity set is `M_set`.
    obtain ⟨pre, cyc, hcyc, hα_inf⟩ :=
      exists_upWord_infOcc_eq T_prod hM_scc ⟨uF, huF_M, hu_reach⟩
    let α := upWord pre cyc hcyc
    have hA_inf : (A_dpa.run α).infOcc = Prod.fst '' M_set := by
      rw [← hinfProd_fst α, hα_inf]
    have hD_inf : (D_dpa.run α).infOcc = Prod.snd '' M_set := by
      rw [← hinfProd_snd α, hα_inf]
    -- Show `v₁, v₂` lift into `M_set`.
    have hmem_M : ∀ v ∈ msccOf sub (prodHasEdge A D) u,
        ∃ (hv1 : v.1 < A.toTS.numStates) (hv2 : v.2 < D.toTS.numStates),
          (⟨v.1, hv1⟩, ⟨v.2, hv2⟩) ∈ M_set := by
      intro v hv
      obtain ⟨hv_sub, huv, hvu⟩ := (mem_msccOf_iff sub (prodHasEdge A D) hu_sub v).1 hv
      obtain ⟨hv1, hv2, _⟩ := (mem_prodReach_iff hA hD hsymD v).1 (hsub_reach v hv_sub).1
      exact ⟨hv1, hv2, hv_sub, hliftTG huv hu1 hu2 hv1 hv2, hliftTG hvu hv1 hv2 hu1 hu2⟩
    obtain ⟨hv₁1, hv₁2, hv₁M⟩ := hmem_M v₁ hv₁_m
    obtain ⟨hv₂1, hv₂2, hv₂M⟩ := hmem_M v₂ hv₂_m
    -- Show `α ∉ language D_dpa`.
    have hα_notD : α ∉ language D_dpa := by
      rw [DPA.notMem_language_iff]
      refine ⟨j, (testBit_zero_eq_true_iff_odd j).1 hj_odd, ?_, ?_⟩
      · refine ⟨⟨v₂.2, hv₂2⟩, ?_, hv₂_j⟩
        rw [hD_inf]; exact ⟨(⟨v₂.1, hv₂1⟩, ⟨v₂.2, hv₂2⟩), hv₂M, rfl⟩
      · intro r hr
        rw [hD_inf] at hr
        obtain ⟨p, hpM, rfl⟩ := hr
        exact (hsub_reach (p.1.1, p.2.1) hpM.1).2.2.2
    -- Show `hHom '' (A_dpa.run α).infOcc ⊆ P_set` and contains `q'`.
    have hR'_sub : hHom '' (A_dpa.run α).infOcc ⊆ P_set := by
      rintro r ⟨p1, hp1, rfl⟩
      rw [hA_inf] at hp1
      obtain ⟨p, hpM, rfl⟩ := hp1
      exact (hsub_reach (p.1.1, p.2.1) hpM.1).2.1
    have hq'_in : q' ∈ hHom '' (A_dpa.run α).infOcc := by
      refine ⟨uF.1, ?_, Fin.ext hu_q'⟩
      rw [hA_inf]; exact ⟨uF, huF_M, rfl⟩
    -- Show `max A.prio` on `(A_dpa.run α).infOcc` is `i` (with parity `t`).
    have hmaxA : (∃ r ∈ (A_dpa.run α).infOcc, A_dpa.prio r = i) ∧
        (∀ r ∈ (A_dpa.run α).infOcc, A_dpa.prio r ≤ i) := by
      refine ⟨⟨⟨v₁.1, hv₁1⟩, ?_, hv₁_i⟩, fun r hr => ?_⟩
      · rw [hA_inf]; exact ⟨(⟨v₁.1, hv₁1⟩, ⟨v₁.2, hv₁2⟩), hv₁M, rfl⟩
      · rw [hA_inf] at hr
        obtain ⟨p, hpM, rfl⟩ := hr
        exact (hsub_reach (p.1.1, p.2.1) hpM.1).2.2.1
    cases t
    · simp only [Bool.false_eq_true, ↓reduceIte, mem_subsetUnion_iff]
      refine ⟨hHom '' (A_dpa.run α).infOcc, ?_, hR'_sub, hq'_in⟩
      exact mem_reqAccepting_iff.2 ⟨α, (DPA.mem_language_iff A_dpa α).2
        ⟨i, (testBit_zero_eq_false_iff_even i).1 hi_par, hmaxA.1, hmaxA.2⟩, hα_notD, rfl⟩
    · simp only [↓reduceIte, mem_subsetUnion_iff]
      refine ⟨hHom '' (A_dpa.run α).infOcc, ?_, hR'_sub, hq'_in⟩
      exact mem_reqRejecting_iff.2 ⟨α, (DPA.notMem_language_iff A_dpa α).2
        ⟨i, (testBit_zero_eq_true_iff_odd i).1 hi_par, hmaxA.1, hmaxA.2⟩, hα_notD, rfl⟩
  · intro hmem
    -- Extract witnessing word `α ∉ L(D)` with `h '' Inf_A(α) ⊆ P_set` containing `q'`.
    have hex : ∃ α : ωSequence (Fin A.toTS.numSymbols),
        α ∉ language D_dpa ∧
        (∃ i : ℕ, i.testBit 0 = t ∧
          (∃ r ∈ (A_dpa.run α).infOcc, A_dpa.prio r = i) ∧
          (∀ r ∈ (A_dpa.run α).infOcc, A_dpa.prio r ≤ i)) ∧
        hHom '' (A_dpa.run α).infOcc ⊆ P_set ∧
        q' ∈ hHom '' (A_dpa.run α).infOcc := by
      cases t
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_subsetUnion_iff] at hmem
        obtain ⟨R', hR', hsubP, hq'R⟩ := hmem
        obtain ⟨α, hαA, hαD, rfl⟩ := mem_reqAccepting_iff.1 hR'
        obtain ⟨i, hieven, hi_ex, hi_le⟩ := (DPA.mem_language_iff A_dpa α).1 hαA
        exact ⟨α, hαD, ⟨i, (testBit_zero_eq_false_iff_even i).2 hieven, hi_ex, hi_le⟩,
          hsubP, hq'R⟩
      · simp only [↓reduceIte, mem_subsetUnion_iff] at hmem
        obtain ⟨R', hR', hsubP, hq'R⟩ := hmem
        obtain ⟨α, hαA, hαD, rfl⟩ := mem_reqRejecting_iff.1 hR'
        obtain ⟨i, hiodd, hi_ex, hi_le⟩ := (DPA.notMem_language_iff A_dpa α).1 hαA
        exact ⟨α, hαD, ⟨i, (testBit_zero_eq_true_iff_odd i).2 hiodd, hi_ex, hi_le⟩,
          hsubP, hq'R⟩
    obtain ⟨α, hαD, ⟨i, hi_par, ⟨r₁, hr₁_inf, hr₁_eq⟩, hi_le⟩, hsubP, ⟨r₀, hr₀_inf, hr₀_eq⟩⟩ := hex
    obtain ⟨j, hj_odd, ⟨d₂, hd₂_inf, hd₂_eq⟩, hj_le⟩ := (DPA.notMem_language_iff D_dpa α).1 hαD
    -- Pull `r₀`, `r₁`, `d₂` back to `S_prod := (T_prod.run α).infOcc`.
    let S_prod := (T_prod.run α).infOcc
    have hS_scc : IsNontrivialSCC T_prod S_prod := infOcc_isNontrivialSCC T_prod α
    rw [← hinfProd_fst α] at hr₀_inf hr₁_inf
    obtain ⟨u₀, hu₀S, hu₀_fst⟩ := hr₀_inf
    obtain ⟨v₁, hv₁S, hv₁_fst⟩ := hr₁_inf
    rw [← hinfProd_snd α] at hd₂_inf
    obtain ⟨v₂, hv₂S, hv₂_snd⟩ := hd₂_inf
    set sub := subVertsPair A D h P' i j
    -- Show every state of `S_prod` projects into `sub`.
    have hS_in_sub : ∀ p ∈ S_prod, (p.1.1, p.2.1) ∈ sub := by
      intro p hpS
      simp only [sub, subVertsPair, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem,
        decide_eq_true_eq]
      refine ⟨(mem_prodReach_iff hA hD hsymD (p.1.1, p.2.1)).2
        ⟨p.1.2, p.2.2, reachableFrom_of_mem_infOcc T_prod α hpS⟩, ⟨?_, ?_⟩, ?_⟩
      · have hp1 : p.1 ∈ (A_dpa.run α).infOcc := by
          rw [← hinfProd_fst α]; exact ⟨p, hpS, rfl⟩
        exact hsubP ⟨p.1, hp1, rfl⟩
      · have hp1 : p.1 ∈ (A_dpa.run α).infOcc := by
          rw [← hinfProd_fst α]; exact ⟨p, hpS, rfl⟩
        exact hi_le p.1 hp1
      · have hp2 : p.2 ∈ (D_dpa.run α).infOcc := by
          rw [← hinfProd_snd α]; exact ⟨p, hpS, rfl⟩
        exact hj_le p.2 hp2
    -- Push `TransGen` inside `S_prod` down to `TransGen` in `sub`.
    have hpushTG_aux : ∀ {p q : Fin A.toTS.numStates × Fin D.toTS.numStates},
        Relation.TransGen (fun x y => x ∈ S_prod ∧ y ∈ S_prod ∧ ∃ a, T_prod.tr x a = y) p q →
        Relation.TransGen (fun a b => a ∈ sub ∧ b ∈ sub ∧ prodHasEdge A D a b = true)
          (p.1.1, p.2.1) (q.1.1, q.2.1) := by
      intro p q htg
      induction htg with
      | single hstep =>
        exact Relation.TransGen.single ⟨hS_in_sub _ hstep.1, hS_in_sub _ hstep.2.1,
          (prodHasEdge_eq_true_iff hA hD hsymD).2 hstep.2.2⟩
      | @tail b c _ hbc ih =>
        exact ih.tail ⟨hS_in_sub _ hbc.1, hS_in_sub _ hbc.2.1,
          (prodHasEdge_eq_true_iff hA hD hsymD).2 hbc.2.2⟩
    have hpushTG : ∀ {p q : Fin A.toTS.numStates × Fin D.toTS.numStates},
        p ∈ S_prod → q ∈ S_prod →
        Relation.TransGen (fun a b => a ∈ sub ∧ b ∈ sub ∧ prodHasEdge A D a b = true)
          (p.1.1, p.2.1) (q.1.1, q.2.1) := fun hpS hqS =>
      hpushTG_aux (transGen_sub_of_nonemptyPathIn T_prod
        ((isNontrivialSCC_iff.1 hS_scc).2 _ hpS _ hqS))
    have hu₀_sub : (u₀.1.1, u₀.2.1) ∈ sub := hS_in_sub u₀ hu₀S
    have hS_in_mscc : ∀ p ∈ S_prod,
        (p.1.1, p.2.1) ∈ msccOf sub (prodHasEdge A D) (u₀.1.1, u₀.2.1) :=
      fun p hpS => (mem_msccOf_iff sub (prodHasEdge A D) hu₀_sub _).2
        ⟨hS_in_sub p hpS, hpushTG hu₀S hpS, hpushTG hpS hu₀S⟩
    -- Conclude membership in `subsetParityOracleAlg`.
    simp only [subsetParityOracleAlg, List.mem_filter, List.mem_range, List.any_eq_true,
      mem_listCartesian_iff, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
    refine ⟨q'.2, (i, j),
      ⟨⟨hr₁_eq ▸ hAprio_mem r₁, hi_par⟩,
       ⟨hd₂_eq ▸ hDprio_mem d₂, (testBit_zero_eq_true_iff_odd j).2 hj_odd⟩⟩,
      (u₀.1.1, u₀.2.1), hu₀_sub,
      ⟨?_, ⟨⟨hS_in_mscc u₀ hu₀S,
        ⟨(v₁.1.1, v₁.2.1), hS_in_mscc v₁ hv₁S, by
          have : A.prio.getD v₁.1.1 0 = A_dpa.prio r₁ := by rw [← hv₁_fst]; rfl
          exact this.trans hr₁_eq⟩⟩,
        ⟨(v₂.1.1, v₂.2.1), hS_in_mscc v₂ hv₂S, by
          have : D.prio.getD v₂.2.1 0 = D_dpa.prio d₂ := by rw [← hv₂_snd]; rfl
          exact this.trans hd₂_eq⟩⟩⟩⟩
    have : hHom u₀.1 = q' := by rw [hu₀_fst]; exact hr₀_eq
    exact congrArg Fin.val this

/-! ### Polynomial-Time Certificate for `subsetParityOracleAlg` -/

section SubsetParityOraclePolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_prodHasEdge
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime
      (fun p : (γ × (ℕ × ℕ)) × (ℕ × ℕ) => prodHasEdge (A p.1.1) (D p.1.1) p.1.2 p.2)
      (encPair (encPair encIn (encPair encNat encNat)) (encPair encNat encNat)) encBool := by
  let encP := encPair (encPair encIn (encPair encNat encNat)) (encPair encNat encNat)
  have hp1 := ComputableInPolyTime.fst (encPair encIn (encPair encNat encNat))
    (encPair encNat encNat)
  have hsym : ComputableInPolyTime (fun p : (γ × (ℕ × ℕ)) × (ℕ × ℕ) => (A p.1.1).toTS.numSymbols)
      encP encUnary :=
    computableInPolyTime_finTS_numSymbols_unary
      (computableInPolyTime_finDPA_toTS (hA.comp hp1.fst'))
  have hrange : ComputableInPolyTime
      (fun p : (γ × (ℕ × ℕ)) × (ℕ × ℕ) => List.range (A p.1.1).toTS.numSymbols)
      encP (encList encNat) :=
    computableInPolyTime_range_binary hsym
  refine ComputableInPolyTime.anyWithInput hrange ?_
  have hq1 := ComputableInPolyTime.fst encP encNat
  have hq2 := ComputableInPolyTime.snd encP encNat
  have hA_TS := computableInPolyTime_finDPA_toTS (hA.comp hq1.fst'.fst')
  have hD_TS := computableInPolyTime_finDPA_toTS (hD.comp hq1.fst'.fst')
  have hsA := computableInPolyTime_finTS_step hA_TS hq1.fst'.snd'.fst' hq2
  have hsD := computableInPolyTime_finTS_step hD_TS hq1.fst'.snd'.snd' hq2
  have heqA : ComputableInPolyTime
      (fun q : ((γ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => (A q.1.1.1).toTS.step q.1.1.2.1 q.2 == q.1.2.1)
      (encPair encP encNat) encBool := by
    have heq : (fun q : ((γ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        (A q.1.1.1).toTS.step q.1.1.2.1 q.2 == q.1.2.1) =
        fun q => decide ((A q.1.1.1).toTS.step q.1.1.2.1 q.2 = q.1.2.1) := by
      funext q; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' hsA hq1.snd'.fst'
  have heqD : ComputableInPolyTime
      (fun q : ((γ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => (D q.1.1.1).toTS.step q.1.1.2.2 q.2 == q.1.2.2)
      (encPair encP encNat) encBool := by
    have heq : (fun q : ((γ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ =>
        (D q.1.1.1).toTS.step q.1.1.2.2 q.2 == q.1.2.2) =
        fun q => decide ((D q.1.1.1).toTS.step q.1.1.2.2 q.2 = q.1.2.2) := by
      funext q; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' hsD hq1.snd'.snd'
  exact ComputableInPolyTime.bool_and.comp (heqA.prod heqD)

private theorem computableInPolyTime_prodReach
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime (fun x => prodReach (A x) (D x))
      encIn (encList (encPair encNat encNat)) := by
  have hverts : ComputableInPolyTime (fun x => prodVerts (A x) (D x))
      encIn (encList (encPair encNat encNat)) :=
    computableInPolyTime_cartesian
      (computableInPolyTime_range_binary
        (computableInPolyTime_finTS_numStates_unary (computableInPolyTime_finDPA_toTS hA)))
      (computableInPolyTime_range_binary
        (computableInPolyTime_finTS_numStates_unary (computableInPolyTime_finDPA_toTS hD)))
  have hstart : ComputableInPolyTime (fun x => ((A x).toTS.start, (D x).toTS.start))
      encIn (encPair encNat encNat) :=
    (computableInPolyTime_finTS_start (computableInPolyTime_finDPA_toTS hA)).prod
      (computableInPolyTime_finTS_start (computableInPolyTime_finDPA_toTS hD))
  exact computableInPolyTime_reachListFrom hverts (computableInPolyTime_prodHasEdge hA hD) hstart

/-- **Lemma `lem:poly-subset-priority-oracle` (`main.tex:314-343`, polynomial-time certificate)**:
`subsetParityOracleAlg` is uniformly computable in polynomial time on a multi-tape TM. -/
theorem computableInPolyTime_subsetParityOracleAlg
    {A D : γ → FinDPA} {T' : γ → FinTS} {h : γ → List ℕ} {t : γ → Bool} {P' : γ → List ℕ}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA)
    (hT' : ComputableInPolyTime T' encIn encFinTS)
    (hh : ComputableInPolyTime h encIn (encList encNat))
    (ht : ComputableInPolyTime t encIn encBool)
    (hP' : ComputableInPolyTime P' encIn (encList encNat)) :
    ComputableInPolyTime
      (fun x => subsetParityOracleAlg (A x) (D x) (T' x) (h x) (t x) (P' x))
      encIn (encList encNat) := by
  have hreach := computableInPolyTime_prodReach hA hD
  have hiList : ComputableInPolyTime
      (fun x => (A x).prio.filter fun i => i.testBit 0 == t x) encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (computableInPolyTime_finDPA_prio hA) ?_
    have hp1 := ComputableInPolyTime.fst encIn encNat
    have hp2 := ComputableInPolyTime.snd encIn encNat
    have hbit := computableInPolyTime_isOdd_binary hp2
    have heq : (fun p : γ × ℕ => p.2.testBit 0 == t p.1) =
        fun p => decide (p.2.testBit 0 = t p.1) := by
      funext p; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' hbit (ht.comp hp1)
  have hjList : ComputableInPolyTime
      (fun x => (D x).prio.filter fun j => j.testBit 0) encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (computableInPolyTime_finDPA_prio hD) ?_
    exact computableInPolyTime_isOdd_binary (ComputableInPolyTime.snd encIn encNat)
  have hijPairs : ComputableInPolyTime
      (fun x => listCartesian ((A x).prio.filter fun i => i.testBit 0 == t x)
        ((D x).prio.filter fun j => j.testBit 0))
      encIn (encList (encPair encNat encNat)) :=
    computableInPolyTime_cartesian hiList hjList
  have hrangeT' : ComputableInPolyTime (fun x => List.range (T' x).numStates)
      encIn (encList encNat) :=
    computableInPolyTime_range_binary (computableInPolyTime_finTS_numStates_unary hT')
  -- Outer filter over `q' ∈ List.range (T' x).numStates`.
  refine ComputableInPolyTime.filterWithInput hrangeT' ?_
  let enc1 := encPair encIn encNat
  -- Inner `any` over `ij ∈ ijPairs`.
  refine ComputableInPolyTime.anyWithInput (hijPairs.comp (ComputableInPolyTime.fst _ _)) ?_
  let enc2 := encPair enc1 (encPair encNat encNat)
  have h2_x : ComputableInPolyTime (fun p : (γ × ℕ) × (ℕ × ℕ) => p.1.1) enc2 encIn :=
    (ComputableInPolyTime.fst enc1 (encPair encNat encNat)).fst'
  have h2_q' : ComputableInPolyTime (fun p : (γ × ℕ) × (ℕ × ℕ) => p.1.2) enc2 encNat :=
    (ComputableInPolyTime.fst enc1 (encPair encNat encNat)).snd'
  have h2_i : ComputableInPolyTime (fun p : (γ × ℕ) × (ℕ × ℕ) => p.2.1) enc2 encNat :=
    (ComputableInPolyTime.snd enc1 (encPair encNat encNat)).fst'
  have h2_j : ComputableInPolyTime (fun p : (γ × ℕ) × (ℕ × ℕ) => p.2.2) enc2 encNat :=
    (ComputableInPolyTime.snd enc1 (encPair encNat encNat)).snd'
  -- Build `sub : (γ × ℕ) × (ℕ × ℕ) → List (ℕ × ℕ)`.
  have hsub : ComputableInPolyTime
      (fun p : (γ × ℕ) × (ℕ × ℕ) =>
        subVertsPair (A p.1.1) (D p.1.1) (h p.1.1) (P' p.1.1) p.2.1 p.2.2)
      enc2 (encList (encPair encNat encNat)) := by
    refine ComputableInPolyTime.filterWithInput (hreach.comp h2_x) ?_
    have h3_p := ComputableInPolyTime.fst enc2 (encPair encNat encNat)
    have h3_u := ComputableInPolyTime.snd enc2 (encPair encNat encNat)
    have h3_x := h2_x.comp h3_p
    have h_hu1 : ComputableInPolyTime
        (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (h q.1.1.1).getD q.2.1 0)
        (encPair enc2 (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ) (hh.comp h3_x) h3_u.fst'
    have hc1 := ComputableInPolyTime.contains (hP'.comp h3_x) h_hu1
    have h_Au1 : ComputableInPolyTime
        (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (A q.1.1.1).prio.getD q.2.1 0)
        (encPair enc2 (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hA.comp h3_x)) h3_u.fst'
    have hc2 := computableInPolyTime_binary_le h_Au1 (h2_i.comp h3_p)
    have h_Du2 : ComputableInPolyTime
        (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (D q.1.1.1).prio.getD q.2.2 0)
        (encPair enc2 (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hD.comp h3_x)) h3_u.snd'
    have hc3 := computableInPolyTime_binary_le h_Du2 (h2_j.comp h3_p)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)
  -- Innermost `any` over `u ∈ sub`.
  refine ComputableInPolyTime.anyWithInput hsub ?_
  let enc3 := encPair enc2 (encPair encNat encNat)
  have h3_p := ComputableInPolyTime.fst enc2 (encPair encNat encNat)
  have h3_u := ComputableInPolyTime.snd enc2 (encPair encNat encNat)
  have h3_x := h2_x.comp h3_p
  have h_hu1 : ComputableInPolyTime
      (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (h q.1.1.1).getD q.2.1 0) enc3 encNat :=
    ComputableInPolyTime.listGetD_binary (0 : ℕ) (hh.comp h3_x) h3_u.fst'
  have hcond_q' : ComputableInPolyTime
      (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (h q.1.1.1).getD q.2.1 0 == q.1.1.2)
      enc3 encBool := by
    have heq : (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => (h q.1.1.1).getD q.2.1 0 == q.1.1.2) =
        fun q => decide ((h q.1.1.1).getD q.2.1 0 = q.1.1.2) := by
      funext q; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' h_hu1 (h2_q'.comp h3_p)
  have hmscc : ComputableInPolyTime
      (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        msccOf (subVertsPair (A q.1.1.1) (D q.1.1.1) (h q.1.1.1) (P' q.1.1.1) q.1.2.1 q.1.2.2)
          (prodHasEdge (A q.1.1.1) (D q.1.1.1)) q.2)
      enc3 (encList (encPair encNat encNat)) :=
    computableInPolyTime_msccOf (hsub.comp h3_p)
      (computableInPolyTime_prodHasEdge (hA.comp h3_x) (hD.comp h3_x)) h3_u
  have hcond_u := ComputableInPolyTime.contains hmscc h3_u
  have hcond_i : ComputableInPolyTime
      (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (msccOf (subVertsPair (A q.1.1.1) (D q.1.1.1) (h q.1.1.1) (P' q.1.1.1) q.1.2.1 q.1.2.2)
          (prodHasEdge (A q.1.1.1) (D q.1.1.1)) q.2).any fun v =>
            (A q.1.1.1).prio.getD v.1 0 == q.1.2.1)
      enc3 encBool := by
    refine ComputableInPolyTime.anyWithInput hmscc ?_
    have h4_q := ComputableInPolyTime.fst enc3 (encPair encNat encNat)
    have h4_v := ComputableInPolyTime.snd enc3 (encPair encNat encNat)
    have h_Av : ComputableInPolyTime
        (fun r : (((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (A r.1.1.1.1).prio.getD r.2.1 0)
        (encPair enc3 (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hA.comp (h3_x.comp h4_q))) h4_v.fst'
    have heq : (fun r : (((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (A r.1.1.1.1).prio.getD r.2.1 0 == r.1.1.2.1) =
        fun r => decide ((A r.1.1.1.1).prio.getD r.2.1 0 = r.1.1.2.1) := by
      funext r; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' h_Av (h2_i.comp (h3_p.comp h4_q))
  have hcond_j : ComputableInPolyTime
      (fun q : ((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (msccOf (subVertsPair (A q.1.1.1) (D q.1.1.1) (h q.1.1.1) (P' q.1.1.1) q.1.2.1 q.1.2.2)
          (prodHasEdge (A q.1.1.1) (D q.1.1.1)) q.2).any fun v =>
            (D q.1.1.1).prio.getD v.2 0 == q.1.2.2)
      enc3 encBool := by
    refine ComputableInPolyTime.anyWithInput hmscc ?_
    have h4_q := ComputableInPolyTime.fst enc3 (encPair encNat encNat)
    have h4_v := ComputableInPolyTime.snd enc3 (encPair encNat encNat)
    have h_Dv : ComputableInPolyTime
        (fun r : (((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
          (D r.1.1.1.1).prio.getD r.2.2 0)
        (encPair enc3 (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hD.comp (h3_x.comp h4_q))) h4_v.snd'
    have heq : (fun r : (((γ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (D r.1.1.1.1).prio.getD r.2.2 0 == r.1.1.2.2) =
        fun r => decide ((D r.1.1.1.1).prio.getD r.2.2 0 = r.1.1.2.2) := by
      funext r; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' h_Dv (h2_j.comp (h3_p.comp h4_q))
  exact ComputableInPolyTime.bool_and.comp
    (hcond_q'.prod
      (ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (hcond_u.prod hcond_i)).prod hcond_j)))

end SubsetParityOraclePolyTime

end SubsetParityOracleImpl

/-! ### Theorem `thm:prio-opt`: Generalized Don't Care Priority Optimization -/

section GenDontCarePriorityOpt

/-- Concrete polynomial-time solver for Generalized Don't Care Priority Optimization
(`thm:prio-opt`, `main.tex:280-284`): given `(A, D, T', h)`, returns `some cList` defining a
$D$-equivalent priority function on `T'` with the minimum possible number of priorities if one
exists, or `none` otherwise. -/
@[expose]
def genDontCarePriorityOpt (A D : FinDPA) (T' : FinTS) (h : List ℕ) : Option (List ℕ) :=
  solveParityList T'.numStates (subsetParityOracleAlg A D T' h)

/-- **Theorem `thm:prio-opt` (`main.tex:282-284`, correctness & optimality)**:
For any well-formed DPAs `A, D`, deterministic transition system `T'`, and homomorphism `h : A → T'`
over a common alphabet, `genDontCarePriorityOpt A D T' h` returns `some cList` iff there exists a
parity condition `c'` on `T'` with $L(\mathcal{T}', c') \equiv_D L(\mathcal{A})$; moreover, when it
returns `some cList`, `cList.length = T'.numStates`, `(T', cList)` is a well-formed DPA with
$L(\mathcal{T}', cList) \equiv_D L(\mathcal{A})$, and no $D$-equivalent parity condition on `T'`
uses strictly fewer distinct priorities. -/
theorem genDontCarePriorityOpt_spec {A D : FinDPA} {T' : FinTS} {h : List ℕ}
    (hA : A.WellFormed) (hD : D.WellFormed) (hT' : T'.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hsymT' : A.toTS.numSymbols = T'.numSymbols)
    (hh : FinHomWellFormed A.toTS T' h) :
    let A_dpa := A.toDPA hA
    let D_dpa := D.toDPAOn hD hsymD
    let T'_da := T'.toDAOn hT' hsymT'
    (∀ cList, genDontCarePriorityOpt A D T' h = some cList →
      cList.length = T'.numStates ∧
      DEquiv (language D_dpa)
        (language (DPA.mk T'_da fun q : Fin T'.numStates => cList.getD q.1 0))
        (language A_dpa) ∧
      ∀ c'' : Fin T'.numStates → ℕ,
        DEquiv (language D_dpa) (language (DPA.mk T'_da c'')) (language A_dpa) →
        (DPA.mk T'_da fun q : Fin T'.numStates => cList.getD q.1 0).numPriorities ≤
          (DPA.mk T'_da c'').numPriorities) ∧
    (genDontCarePriorityOpt A D T' h = none →
      ¬ ∃ c'' : Fin T'.numStates → ℕ,
        DEquiv (language D_dpa) (language (DPA.mk T'_da c'')) (language A_dpa)) := by
  intro A_dpa D_dpa T'_da
  let hHom := finHomToDAHom (FinDPA.wellFormed_iff.1 hA).1 hT' h hh hsymT'
  have hT'_pos : 0 < T'.numStates := (FinTS.wellFormed_iff.1 hT').1
  have hO : IsSubsetParityOracle (reqAccepting A_dpa D_dpa hHom)
      (reqRejecting A_dpa D_dpa hHom)
      (subsetUnion (reqAccepting A_dpa D_dpa hHom))
      (subsetUnion (reqRejecting A_dpa D_dpa hHom)) :=
    isSubsetParityOracle_iff.2 ⟨fun _ => rfl, fun _ => rfl⟩
  have hspec := solveParityList_spec hT'_pos hO
    (fun _ hR => reqAccepting_nonempty hR)
    (fun _ hR => reqRejecting_nonempty hR)
    (fun t P' q' => mem_subsetParityOracleAlg_iff hA hD hT' hsymD hsymT' hh t P' q')
  constructor
  · intro cList hsol
    obtain ⟨hlen, hcon, hmin⟩ := hspec.1 cList hsol
    refine ⟨hlen, (dEquiv_iff_isConsistentParity A_dpa D_dpa T'_da hHom _).2 hcon,
      fun c'' hdeq => ?_⟩
    have hc'' := (dEquiv_iff_isConsistentParity A_dpa D_dpa T'_da hHom c'').1 hdeq
    exact hmin c'' hc''
  · intro hnone ⟨c'', hdeq⟩
    exact hspec.2 hnone ⟨c'', (dEquiv_iff_isConsistentParity A_dpa D_dpa T'_da hHom c'').1 hdeq⟩

/-- **Theorem `thm:prio-opt` (`main.tex:282-284`, polynomial-time certificate)**:
`genDontCarePriorityOpt` is computable in polynomial time on a multi-tape Turing machine. -/
theorem computableInPolyTime_genDontCarePriorityOpt :
    ComputableInPolyTime
      (fun inp : ((FinDPA × FinDPA) × FinTS) × List ℕ =>
        genDontCarePriorityOpt inp.1.1.1 inp.1.1.2 inp.1.2 inp.2)
      (encPair (encPair (encPair encFinDPA encFinDPA) encFinTS) (encList encNat))
      (encOption (encList encNat)) := by
  let encIn := encPair (encPair (encPair encFinDPA encFinDPA) encFinTS) (encList encNat)
  have hT' : ComputableInPolyTime (fun inp : ((FinDPA × FinDPA) × FinTS) × List ℕ => inp.1.2)
      encIn encFinTS :=
    (ComputableInPolyTime.fst _ _).snd'
  have hn : ComputableInPolyTime
      (fun inp : ((FinDPA × FinDPA) × FinTS) × List ℕ => inp.1.2.numStates) encIn encUnary :=
    computableInPolyTime_finTS_numStates_unary hT'
  have horacle : ComputableInPolyTime
      (fun p : ((((FinDPA × FinDPA) × FinTS) × List ℕ) × Bool) × List ℕ =>
        subsetParityOracleAlg p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair encIn encBool) (encList encNat)) (encList encNat) := by
    have hp1 := ComputableInPolyTime.fst (encPair encIn encBool) (encList encNat)
    have hp2 := ComputableInPolyTime.snd (encPair encIn encBool) (encList encNat)
    exact computableInPolyTime_subsetParityOracleAlg
      hp1.fst'.fst'.fst'.fst' hp1.fst'.fst'.fst'.snd'
      hp1.fst'.fst'.snd' hp1.fst'.snd' hp1.snd' hp2
  exact computableInPolyTime_solveParityList hn horacle

/-- Specialization to Don't Care Priority Optimization (`main.tex:242`, `T' = A.toTS`, `h = id`):
optimizes the priority condition directly on the transition system of `A` in polynomial time. -/
@[expose]
def dontCarePriorityOpt (A D : FinDPA) : Option (List ℕ) :=
  genDontCarePriorityOpt A D A.toTS (List.range A.toTS.numStates)

/-- Polynomial-time certificate for `dontCarePriorityOpt`. -/
theorem computableInPolyTime_dontCarePriorityOpt :
    ComputableInPolyTime (fun p : FinDPA × FinDPA => dontCarePriorityOpt p.1 p.2)
      (encPair encFinDPA encFinDPA) (encOption (encList encNat)) := by
  let encIn := encPair encFinDPA encFinDPA
  have hA := ComputableInPolyTime.fst encFinDPA encFinDPA
  have hT := computableInPolyTime_finDPA_toTS hA
  have hn := computableInPolyTime_finTS_numStates_unary hT
  have horacle : ComputableInPolyTime
      (fun q : ((FinDPA × FinDPA) × Bool) × List ℕ =>
        subsetParityOracleAlg q.1.1.1 q.1.1.2 q.1.1.1.toTS
          (List.range q.1.1.1.toTS.numStates) q.1.2 q.2)
      (encPair (encPair encIn encBool) (encList encNat)) (encList encNat) := by
    have hq1 := ComputableInPolyTime.fst (encPair encIn encBool) (encList encNat)
    have hq2 := ComputableInPolyTime.snd (encPair encIn encBool) (encList encNat)
    have hT' := computableInPolyTime_finDPA_toTS hq1.fst'.fst'
    have hid := computableInPolyTime_range_binary (computableInPolyTime_finTS_numStates_unary hT')
    exact computableInPolyTime_subsetParityOracleAlg
      hq1.fst'.fst' hq1.fst'.snd' hT' hid hq1.snd' hq2
  exact computableInPolyTime_solveParityList hn horacle

end GenDontCarePriorityOpt

/-! ### Concrete Non-Vacuity Witness: Figure 1 (`fig:prio-opt`, `main.tex:243-277`) -/

section Fig1Witness

/-- Transition system of Figure 1 (`fig:prio-opt`) over `{0 = a, 1 = b}` (with `q₃` sending both
`a` and `b` to `q₁`, matching the exact `(F₀', F₁')` families in `main.tex:271-272`). -/
@[expose]
def fig1TS : FinTS where
  table := [[0, 1], [2, 0], [1, 3], [1, 1]]
  start := 0

/-- 4-priority DPA $\mathcal{A}$ of Figure 1 (`c(q₀)=1, c(q₁)=2, c(q₂)=3, c(q₃)=4`). -/
@[expose]
def fig1A : FinDPA where
  toTS := fig1TS
  prio := [1, 2, 3, 4]

/-- 2-state DPA $\mathcal{D}$ recognizing $D = \Sigma^* a^\omega$ (`0` on `a`, `1` on `b`; prio
`0` on `0` and `1` on `1`). -/
@[expose]
def fig1D : FinDPA where
  toTS := ⟨[[0, 1], [0, 1]], 0⟩
  prio := [0, 1]

/-- **Figure 1 (`fig:prio-opt`, `main.tex:243-277`) non-vacuity witness**:
`fig1A` and `fig1D` are well-formed DPAs on `{a, b}` with `fig1A` using 4 priorities, and
`dontCarePriorityOpt fig1A fig1D` computes a $D$-equivalent parity condition on `fig1TS` using
strictly fewer (namely 3) priorities, matching the minimum possible. -/
theorem fig1_priority_optimization :
    fig1A.WellFormed ∧ fig1D.WellFormed ∧
    ∃ cList, dontCarePriorityOpt fig1A fig1D = some cList ∧
      cList.length = 4 ∧
      (∀ hA : fig1A.WellFormed, ∀ hD : fig1D.WellFormed,
        DEquiv (language (fig1D.toDPA hD))
          (language (DPA.mk (fig1TS.toDA (FinDPA.wellFormed_iff.1 hA).1)
            fun q : Fin 4 => cList.getD q.1 0))
          (language (fig1A.toDPA hA))) ∧
      (Finset.univ.image fun q : Fin 4 => cList.getD q.1 0).card = 3 := by
  have hT : fig1TS.WellFormed := (FinTS.isWellFormed_eq_true_iff fig1TS).1 (by decide)
  have hA : fig1A.WellFormed := FinDPA.wellFormed_iff.2 ⟨hT, rfl⟩
  have hD : fig1D.WellFormed :=
    FinDPA.wellFormed_iff.2 ⟨(FinTS.isWellFormed_eq_true_iff fig1D.toTS).1 (by decide), rfl⟩
  have hh : FinHomWellFormed fig1TS fig1TS (List.range 4) := by
    rw [finHomWellFormed_iff]
    refine ⟨rfl, rfl, fun q hq => ?_, rfl, fun q hq a ha => ?_, fun q' hq' => ?_⟩
    · have hq4 : q < 4 := hq
      have hget : (List.range 4).getD q 0 = q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hq4)]
        simp
      rw [hget]; exact hq
    · have hq4 : q < 4 := hq
      have hstep4 : fig1TS.step q a < 4 := FinTS.step_lt hT hq ha
      have hget1 : (List.range 4).getD q 0 = q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hq4)]
        simp
      have hget2 : (List.range 4).getD (fig1TS.step q a) 0 = fig1TS.step q a := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hstep4)]
        simp
      rw [hget1, hget2]
    · have hq4 : q' < 4 := hq'
      have hget : (List.range 4).getD q' 0 = q' := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hq4)]
        simp
      exact ⟨q', hq', hget⟩
  have hspec := genDontCarePriorityOpt_spec hA hD hT rfl rfl hh
  let A_dpa : DPA (Fin 4) (Fin 2) := fig1A.toDPA hA
  let D_dpa : DPA (Fin 2) (Fin 2) := fig1D.toDPA hD
  let T_da : DA (Fin 4) (Fin 2) := fig1TS.toDA hT
  -- Characterize `language D_dpa = Σ^* a^ω`.
  have hD_lang : ∀ α : ωSequence (Fin 2),
      α ∈ language D_dpa ↔ ∃ N, ∀ n ≥ N, α n = 0 := by
    intro α
    rw [DPA.mem_language_iff]
    have hrun_step : ∀ n : ℕ, (D_dpa.run α) (n + 1) = α n := by
      intro n
      rw [DA.run_succ]
      change (⟨fig1D.toTS.step ((D_dpa.run α) n).1 (α n).1, _⟩ : Fin 2) = α n
      generalize hq : (D_dpa.run α) n = q
      generalize ha : α n = a
      fin_cases q <;> fin_cases a <;> rfl
    constructor
    · rintro ⟨m, hmeven, ⟨r, hr_inf, hrm⟩, hle⟩
      have hr0 : r = 0 := by
        fin_cases r
        · rfl
        · have : m = 1 := hrm.symm
          subst this; exact (Nat.not_even_one hmeven).elim
      have hnot1 : (1 : Fin 2) ∉ (D_dpa.run α).infOcc := by
        intro h1
        have h1le : 1 ≤ m := hle 1 h1
        have hm0 : m = 0 := by rw [← hrm, hr0]; rfl
        omega
      rw [mem_infOcc_iff] at hnot1
      push Not at hnot1
      obtain ⟨N, hN⟩ := hnot1
      refine ⟨N, fun n hn => ?_⟩
      have hne1 : (D_dpa.run α) (n + 1) ≠ 1 := hN (n + 1) (by omega)
      rw [hrun_step n] at hne1
      generalize ha : α n = a at hne1 ⊢
      fin_cases a
      · rfl
      · exact (hne1 rfl).elim
    · rintro ⟨N, hN⟩
      refine ⟨0, Even.zero, ⟨0, ?_, rfl⟩, fun r hr => ?_⟩
      · rw [mem_infOcc_iff]
        intro M
        refine ⟨max M N + 1, by omega, ?_⟩
        rw [hrun_step]; exact hN _ (le_max_right _ _)
      · obtain ⟨k, hk, hkr⟩ := Filter.frequently_atTop.1 hr (N + 1)
        have hk' : k = (k - 1) + 1 := by omega
        rw [hk', hrun_step, hN (k - 1) (by omega)] at hkr
        rw [← hkr]; rfl
  -- Show `c₃ := [2, 2, 3, 4]` is `D`-equivalent to `A_dpa`.
  have hdeq3 : DEquiv (language D_dpa)
      (language (DPA.mk T_da fun q : Fin 4 => ([2, 2, 3, 4] : List ℕ).getD q.1 0))
      (language A_dpa) := by
    rw [dEquiv_iff]
    intro α hαD
    have hinfB : ∀ N, ∃ n ≥ N, α n = 1 := by
      by_contra h
      push Not at h
      obtain ⟨N, hN⟩ := h
      apply hαD
      rw [hD_lang]
      refine ⟨N, fun n hn => ?_⟩
      have := hN n hn
      generalize ha : α n = a at this ⊢
      fin_cases a
      · rfl
      · exact (this rfl).elim
    have hnot_only0 : ∃ q ∈ (A_dpa.run α).infOcc, q ≠ 0 := by
      by_contra hall0
      push Not at hall0
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (eventually_mem_infOcc (A_dpa.run α))
      obtain ⟨n, hn, hαn⟩ := hinfB N₀
      have hq0 : (A_dpa.run α) n = 0 := hall0 _ (hN₀ n hn)
      have hq1 : (A_dpa.run α) (n + 1) = 0 := hall0 _ (hN₀ (n + 1) (by omega))
      rw [DA.run_succ, hq0, hαn] at hq1
      have h10 : (A_dpa.tr 0 1).1 = 1 := rfl
      have h00 : (0 : Fin 4).1 = 0 := rfl
      have hval := congrArg Fin.val hq1
      omega
    obtain ⟨q₁, hq₁_inf, hq₁_ne0⟩ := hnot_only0
    have hq₁_ge2 : 2 ≤ A_dpa.prio q₁ := by
      fin_cases q₁
      · exact (hq₁_ne0 rfl).elim
      · change 2 ≤ 2; omega
      · change 2 ≤ 3; omega
      · change 2 ≤ 4; omega
    have hagree : ∀ m : ℕ, 2 ≤ m →
        (((∃ q ∈ (A_dpa.run α).infOcc, ([2, 2, 3, 4] : List ℕ).getD q.1 0 = m) ∧
          (∀ q ∈ (A_dpa.run α).infOcc, ([2, 2, 3, 4] : List ℕ).getD q.1 0 ≤ m)) ↔
         ((∃ q ∈ (A_dpa.run α).infOcc, A_dpa.prio q = m) ∧
          (∀ q ∈ (A_dpa.run α).infOcc, A_dpa.prio q ≤ m))) := by
      intro m hm2
      have hle_iff : ∀ q : Fin 4, ([2, 2, 3, 4] : List ℕ).getD q.1 0 ≤ m ↔
          A_dpa.prio q ≤ m := fun q => by
        fin_cases q
        · change 2 ≤ m ↔ 1 ≤ m; omega
        · change 2 ≤ m ↔ 2 ≤ m; omega
        · change 3 ≤ m ↔ 3 ≤ m; omega
        · change 4 ≤ m ↔ 4 ≤ m; omega
      constructor
      · rintro ⟨⟨q, hq, hqm⟩, hle⟩
        refine ⟨?_, fun r hr => (hle_iff r).1 (hle r hr)⟩
        by_cases hq0 : q = 0
        · subst hq0
          have hm2' : m = 2 := hqm.symm
          have hq₁_le : A_dpa.prio q₁ ≤ 2 := hm2' ▸ (hle_iff q₁).1 (hle q₁ hq₁_inf)
          exact ⟨q₁, hq₁_inf, by omega⟩
        · refine ⟨q, hq, ?_⟩
          fin_cases q
          · exact (hq0 rfl).elim
          · exact hqm
          · exact hqm
          · exact hqm
      · rintro ⟨⟨q, hq, hqm⟩, hle⟩
        refine ⟨⟨q, hq, ?_⟩, fun r hr => (hle_iff r).2 (hle r hr)⟩
        fin_cases q
        · have : (1 : ℕ) = m := hqm; omega
        · exact hqm
        · exact hqm
        · exact hqm
    rw [DPA.mem_language_iff, DPA.mem_language_iff]
    constructor
    · rintro ⟨m, hme, h1, h2⟩
      have hm2 : 2 ≤ m := by
        have := h2 q₁ hq₁_inf
        fin_cases q₁
        · exact (hq₁_ne0 rfl).elim
        · exact this
        · change 3 ≤ m at this; omega
        · change 4 ≤ m at this; omega
      exact ⟨m, hme, (hagree m hm2).1 ⟨h1, h2⟩⟩
    · rintro ⟨m, hme, h1, h2⟩
      have hm2 : 2 ≤ m := le_trans hq₁_ge2 (h2 q₁ hq₁_inf)
      exact ⟨m, hme, (hagree m hm2).2 ⟨h1, h2⟩⟩
  cases hsol : dontCarePriorityOpt fig1A fig1D with
  | none => exact (hspec.2 hsol ⟨_, hdeq3⟩).elim
  | some cList =>
    obtain ⟨hlen, hdeq, hopt⟩ := hspec.1 cList hsol
    change DEquiv (language D_dpa)
      (language (DPA.mk T_da fun q : Fin 4 => cList.getD q.1 0)) (language A_dpa) at hdeq
    have hcard_le : (Finset.univ.image fun q : Fin 4 => cList.getD q.1 0).card ≤ 3 := by
      have hle := hopt (fun q : Fin 4 => ([2, 2, 3, 4] : List ℕ).getD q.1 0) hdeq3
      have h3 :
          (Finset.univ.image fun q : Fin 4 => ([2, 2, 3, 4] : List ℕ).getD q.1 0).card = 3 := by
        decide
      exact h3 ▸ hle
    let c' : Fin 4 → ℕ := fun q => cList.getD q.1 0
    have hword : ∀ (v : List (Fin 2)) (hv : v ≠ []),
        T_da.mtr 0 v = 0 → (1 : Fin 2) ∈ v →
        upWord [] v hv ∉ language D_dpa := by
      intro v hv _ h1v hDmem
      rw [hD_lang] at hDmem
      obtain ⟨N, hN⟩ := hDmem
      obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem h1v
      have hpos : 0 < v.length := List.length_pos_of_ne_nil hv
      have hget : (upWord [] v hv) (N * v.length + idx) = 1 := by
        change (omegaRepeat v hv) (N * v.length + idx) = 1
        rw [omegaRepeat_apply]
        have hmod : (N * v.length + idx) % v.length = idx := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hidx]
        simpa [hmod] using hval
      have h0 := hN (N * v.length + idx) (by
        have : N ≤ N * v.length := Nat.le_mul_of_pos_right N hpos; omega)
      rw [hget] at h0
      exact absurd h0 (by decide)
    -- Step helper for `T_da` without unfolding `hT`.
    have hstep0 : T_da.tr 0 0 = 0 ∧ T_da.tr 0 1 = 1 ∧ T_da.tr 1 0 = 2 ∧ T_da.tr 1 1 = 0 ∧
        T_da.tr 2 0 = 1 ∧ T_da.tr 2 1 = 3 ∧ T_da.tr 3 0 = 1 ∧ T_da.tr 3 1 = 1 := by
      refine ⟨Fin.ext rfl, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl,
        Fin.ext rfl, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl⟩
    -- Word 1: `v₁ = [1, 1]` (`b^ω`): infOcc `{0, 1}`, accepting in `fig1A`.
    have hstart0 : A_dpa.toDA.mtr A_dpa.toDA.start [] = (0 : Fin 4) := rfl
    have hv1_ne : ([1, 1] : List (Fin 2)) ≠ [] := by decide
    have hv1_loop : A_dpa.toDA.mtr 0 [1, 1] = 0 := by
      change T_da.tr (T_da.tr 0 1) 1 = 0; rw [hstep0.2.1, hstep0.2.2.2.1]
    have hv1_notD := hword [1, 1] hv1_ne hv1_loop (by decide)
    have hv1_inf : (A_dpa.run (upWord [] [1, 1] hv1_ne)).infOcc = {0, 1} := by
      rw [infOcc_run_upWord_of_loop (T := A_dpa.toDA) (q := (0 : Fin 4)) hv1_ne hstart0 hv1_loop]
      have h0 : A_dpa.toDA.mtr 0 (([1, 1] : List (Fin 2)).take 0) = 0 := rfl
      have h1 : A_dpa.toDA.mtr 0 (([1, 1] : List (Fin 2)).take 1) = 1 := hstep0.2.1
      ext q; fin_cases q <;> simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, List.length_cons, List.length_nil]
      · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, by omega, h0⟩⟩
      · exact ⟨fun _ => Or.inr rfl, fun _ => ⟨1, by omega, h1⟩⟩
      · refine ⟨?_, fun h => by
          rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by decide)⟩
        rintro ⟨k, hk, hkq⟩
        interval_cases k
        · rw [h0] at hkq; exact absurd (congrArg Fin.val hkq) (by decide)
        · rw [h1] at hkq; exact absurd (congrArg Fin.val hkq) (by decide)
      · refine ⟨?_, fun h => by
          rcases h with h | h <;> exact absurd (congrArg Fin.val h) (by decide)⟩
        rintro ⟨k, hk, hkq⟩
        interval_cases k
        · rw [h0] at hkq; exact absurd (congrArg Fin.val hkq) (by decide)
        · rw [h1] at hkq; exact absurd (congrArg Fin.val hkq) (by decide)
    have hv1_acc : upWord [] [1, 1] hv1_ne ∈ language (DPA.mk T_da c') := by
      rw [(dEquiv_iff.1 hdeq) _ hv1_notD, DPA.mem_language_iff, hv1_inf]
      refine ⟨2, even_two, ⟨1, by simp, rfl⟩, fun q hq => ?_⟩
      rcases hq with rfl | rfl
      · change 1 ≤ 2; omega
      · change 2 ≤ 2; omega
    -- Word 2: `v₂ = [1, 0, 0, 1]` (`(baab)^ω`): infOcc `{0, 1, 2}`, rejecting in `fig1A`.
    have hv2_ne : ([1, 0, 0, 1] : List (Fin 2)) ≠ [] := by decide
    have hv2_loop : A_dpa.toDA.mtr 0 [1, 0, 0, 1] = 0 := by
      change T_da.tr (T_da.tr (T_da.tr (T_da.tr 0 1) 0) 0) 1 = 0
      rw [hstep0.2.1, hstep0.2.2.1, hstep0.2.2.2.2.1, hstep0.2.2.2.1]
    have hv2_notD := hword [1, 0, 0, 1] hv2_ne hv2_loop (by decide)
    have hv2_inf : (A_dpa.run (upWord [] [1, 0, 0, 1] hv2_ne)).infOcc = {0, 1, 2} := by
      rw [infOcc_run_upWord_of_loop (T := A_dpa.toDA) (q := (0 : Fin 4)) hv2_ne hstart0 hv2_loop]
      have h0 : A_dpa.toDA.mtr 0 (([1, 0, 0, 1] : List (Fin 2)).take 0) = 0 := rfl
      have h1 : A_dpa.toDA.mtr 0 (([1, 0, 0, 1] : List (Fin 2)).take 1) = 1 := hstep0.2.1
      have h2 : A_dpa.toDA.mtr 0 (([1, 0, 0, 1] : List (Fin 2)).take 2) = 2 := by
        change T_da.tr (T_da.tr 0 1) 0 = 2; rw [hstep0.2.1, hstep0.2.2.1]
      have h3 : A_dpa.toDA.mtr 0 (([1, 0, 0, 1] : List (Fin 2)).take 3) = 1 := by
        change T_da.tr (T_da.tr (T_da.tr 0 1) 0) 0 = 1
        rw [hstep0.2.1, hstep0.2.2.1, hstep0.2.2.2.2.1]
      ext q; fin_cases q <;> simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, List.length_cons, List.length_nil]
      · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, by omega, h0⟩⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ⟨1, by omega, h1⟩⟩
      · exact ⟨fun _ => Or.inr (Or.inr rfl), fun _ => ⟨2, by omega, h2⟩⟩
      · refine ⟨?_, fun h => by
          rcases h with h | h | h <;> exact absurd (congrArg Fin.val h) (by decide)⟩
        rintro ⟨k, hk, hkq⟩
        interval_cases k
        · rw [h0] at hkq; exact absurd (congrArg Fin.val hkq) (by decide)
        · rw [h1] at hkq; exact absurd (congrArg Fin.val hkq) (by decide)
        · rw [h2] at hkq; exact absurd (congrArg Fin.val hkq) (by decide)
        · rw [h3] at hkq; exact absurd (congrArg Fin.val hkq) (by decide)
    have hv2_rej : upWord [] [1, 0, 0, 1] hv2_ne ∉ language (DPA.mk T_da c') := by
      rw [(dEquiv_iff.1 hdeq) _ hv2_notD, DPA.notMem_language_iff, hv2_inf]
      refine ⟨3, ⟨1, rfl⟩, ⟨2, by simp, rfl⟩, fun q hq => ?_⟩
      rcases hq with rfl | rfl | rfl
      · change 1 ≤ 3; omega
      · change 2 ≤ 3; omega
      · change 3 ≤ 3; omega
    -- Word 3: `v₃ = [1, 0, 1, 0, 1]` (`(babab)^ω`): infOcc `{0, 1, 2, 3}`, accepting in `fig1A`.
    have hv3_ne : ([1, 0, 1, 0, 1] : List (Fin 2)) ≠ [] := by decide
    have hv3_loop : A_dpa.toDA.mtr 0 [1, 0, 1, 0, 1] = 0 := by
      change T_da.tr (T_da.tr (T_da.tr (T_da.tr (T_da.tr 0 1) 0) 1) 0) 1 = 0
      rw [hstep0.2.1, hstep0.2.2.1, hstep0.2.2.2.2.2.1, hstep0.2.2.2.2.2.2.1, hstep0.2.2.2.1]
    have hv3_notD := hword [1, 0, 1, 0, 1] hv3_ne hv3_loop (by decide)
    have hv3_inf : (A_dpa.run (upWord [] [1, 0, 1, 0, 1] hv3_ne)).infOcc = {0, 1, 2, 3} := by
      rw [infOcc_run_upWord_of_loop (T := A_dpa.toDA) (q := (0 : Fin 4)) hv3_ne hstart0 hv3_loop]
      have h0 : A_dpa.toDA.mtr 0 (([1, 0, 1, 0, 1] : List (Fin 2)).take 0) = 0 := rfl
      have h1 : A_dpa.toDA.mtr 0 (([1, 0, 1, 0, 1] : List (Fin 2)).take 1) = 1 := hstep0.2.1
      have h2 : A_dpa.toDA.mtr 0 (([1, 0, 1, 0, 1] : List (Fin 2)).take 2) = 2 := by
        change T_da.tr (T_da.tr 0 1) 0 = 2; rw [hstep0.2.1, hstep0.2.2.1]
      have h3 : A_dpa.toDA.mtr 0 (([1, 0, 1, 0, 1] : List (Fin 2)).take 3) = 3 := by
        change T_da.tr (T_da.tr (T_da.tr 0 1) 0) 1 = 3
        rw [hstep0.2.1, hstep0.2.2.1, hstep0.2.2.2.2.2.1]
      ext q; fin_cases q <;> simp only [Set.mem_ofPred_eq, Set.mem_insert_iff,
        Set.mem_singleton_iff, List.length_cons, List.length_nil]
      · exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, by omega, h0⟩⟩
      · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => ⟨1, by omega, h1⟩⟩
      · exact ⟨fun _ => Or.inr (Or.inr (Or.inl rfl)), fun _ => ⟨2, by omega, h2⟩⟩
      · exact ⟨fun _ => Or.inr (Or.inr (Or.inr rfl)), fun _ => ⟨3, by omega, h3⟩⟩
    have hv3_acc : upWord [] [1, 0, 1, 0, 1] hv3_ne ∈ language (DPA.mk T_da c') := by
      rw [(dEquiv_iff.1 hdeq) _ hv3_notD, DPA.mem_language_iff, hv3_inf]
      refine ⟨4, ⟨2, rfl⟩, ⟨3, by simp, rfl⟩, fun q hq => ?_⟩
      rcases hq with rfl | rfl | rfl | rfl
      · change 1 ≤ 4; omega
      · change 2 ≤ 4; omega
      · change 3 ≤ 4; omega
      · change 4 ≤ 4; omega
    obtain ⟨m₁, hm₁_even, ⟨q₁, hq₁, hq₁_eq⟩, hm₁_le⟩ := (DPA.mem_language_iff _ _).1 hv1_acc
    obtain ⟨m₂, hm₂_odd, ⟨q₂, hq₂, hq₂_eq⟩, hm₂_le⟩ := (DPA.notMem_language_iff _ _).1 hv2_rej
    obtain ⟨m₃, hm₃_even, ⟨q₃, hq₃, hq₃_eq⟩, hm₃_le⟩ := (DPA.mem_language_iff _ _).1 hv3_acc
    have h1le2 : m₁ ≤ m₂ := by
      have hq₁_in2 : q₁ ∈ (A_dpa.run (upWord [] [1, 0, 0, 1] hv2_ne)).infOcc := by
        change q₁ ∈ (A_dpa.run (upWord [] [1, 1] hv1_ne)).infOcc at hq₁
        rw [hv2_inf]; rw [hv1_inf] at hq₁; rcases hq₁ with rfl | rfl <;> simp
      exact hq₁_eq ▸ hm₂_le q₁ hq₁_in2
    have h2le3 : m₂ ≤ m₃ := by
      have hq₂_in3 : q₂ ∈ (A_dpa.run (upWord [] [1, 0, 1, 0, 1] hv3_ne)).infOcc := by
        change q₂ ∈ (A_dpa.run (upWord [] [1, 0, 0, 1] hv2_ne)).infOcc at hq₂
        rw [hv3_inf]; rw [hv2_inf] at hq₂; rcases hq₂ with rfl | rfl | rfl <;> simp
      exact hq₂_eq ▸ hm₃_le q₂ hq₂_in3
    have h1ne2 : m₁ ≠ m₂ := fun h => by
      subst h; exact (Nat.not_even_iff_odd.2 hm₂_odd) hm₁_even
    have h2ne3 : m₂ ≠ m₃ := fun h => by
      subst h; exact (Nat.not_even_iff_odd.2 hm₂_odd) hm₃_even
    have h1ne3 : m₁ ≠ m₃ := by omega
    have hsub3 : ({m₁, m₂, m₃} : Finset ℕ) ⊆ Finset.univ.image c' := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_image.2 ⟨q₁, Finset.mem_univ _, hq₁_eq⟩
      · exact Finset.mem_image.2 ⟨q₂, Finset.mem_univ _, hq₂_eq⟩
      · exact Finset.mem_image.2 ⟨q₃, Finset.mem_univ _, hq₃_eq⟩
    have hcard_ge : 3 ≤ (Finset.univ.image c').card := by
      have h3 : ({m₁, m₂, m₃} : Finset ℕ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h2ne3]
        · simp [h1ne2, h1ne3]
      exact h3 ▸ Finset.card_le_card hsub3
    exact ⟨hA, hD, cList, rfl, hlen, fun _ _ => hdeq, le_antisymm hcard_le hcard_ge⟩

end Fig1Witness

end Papers.arxiv_2211_08787
