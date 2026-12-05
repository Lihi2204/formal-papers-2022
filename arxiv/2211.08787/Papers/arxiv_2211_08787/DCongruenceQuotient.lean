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
public import Papers.arxiv_2211_08787.PriorityOptimization
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Polynomial-Time $D$-Congruence Quotient Construction (Section 4)

Formalizes the first two stages of Theorem `thm:decide-IRCD` (`main.tex:382-392`) of Löding &
Stachon (`arXiv:2211.08787`):
1. Restricting a concrete `FinDPA` to its reachable states (`reachFinDPA`).
2. Deciding state $D$-equivalence $p \sim_{L(\mathcal{A}), L(\mathcal{D})} q$ in polynomial time
   via reachable nontrivial MSCCs of $\mathcal{A} \times \mathcal{A} \times \mathcal{D}$
   (`dEquivStatesBool`).
3. Constructing the canonical quotient transition system $\mathcal{T}_{L(\mathcal{A}), D}$ and the
   surjective quotient homomorphism (`quotientTS`, `quotientHom`) in polynomial time.

## Main definitions

* `reachFinTS`, `reachFinDPA`: reachable restriction of concrete transition systems and DPAs.
* `dNotEquivStatesBool`, `dEquivStatesBool`: triple-product state-$D$-equivalence test.
* `quotientReps`, `quotientHom`, `quotientTS`: canonical $D$-congruence quotient transition system
  and surjective homomorphism.

## Main results

* `reachFinDPA_props`, `computableInPolyTime_reachFinDPA`: well-formedness, all-reachability,
  language preservation, and polynomial-time computability of `reachFinDPA`.
* `dEquivStatesBool_eq_true_iff`, `computableInPolyTime_dEquivStatesBool`: exactness and
  polynomial-time computability of `dEquivStatesBool`.
* `quotientTS_props`, `computableInPolyTime_quotientHom`, `computableInPolyTime_quotientTS`:
  informative $D$-congruence of `quotientTS` and polynomial-time certificates.
-/

public section

namespace Papers.arxiv_2211_08787

open Cslib Cslib.Automata Cslib.Automata.ωAcceptor Set Turing.MultiTapeTM

/-! ### Part 1: Reachable Restriction of Concrete Finite Automata -/

section ReachableRestriction

/-- Index lookup in a list of natural numbers (first position `i` with `xs.getD i 0 = x`,
or `0`). -/
@[expose]
def indexIn (xs : List ℕ) (x : ℕ) : ℕ :=
  ((List.range xs.length).filter fun i => xs.getD i 0 == x).headD 0

private theorem indexIn_getD_eq {xs : List ℕ} (hnodup : xs.Nodup) {i : ℕ} (hi : i < xs.length) :
    indexIn xs (xs.getD i 0) = i := by
  have hfilt : (List.range xs.length).filter (fun j => xs.getD j 0 == xs.getD i 0) = [i] := by
    have hmem : ∀ j, j ∈ (List.range xs.length).filter
        (fun j => xs.getD j 0 == xs.getD i 0) ↔ j = i := by
      intro j
      simp only [List.mem_filter, List.mem_range, beq_iff_eq]
      constructor
      · rintro ⟨hj, heq⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at heq
        exact (List.Nodup.getElem_inj_iff hnodup).1 heq
      · rintro rfl; exact ⟨hi, rfl⟩
    have hnd : ((List.range xs.length).filter
        (fun j => xs.getD j 0 == xs.getD i 0)).Nodup :=
      List.Nodup.filter _ List.nodup_range
    cases hL : (List.range xs.length).filter (fun j => xs.getD j 0 == xs.getD i 0) with
    | nil =>
      have := (hmem i).2 rfl
      rw [hL] at this; exact (List.not_mem_nil this).elim
    | cons a l =>
      have ha : a = i := (hmem a).1 (hL ▸ List.mem_cons_self)
      subst ha
      cases l with
      | nil => rfl
      | cons b l' =>
        have hb : b = a := (hmem b).1 (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hL] at hnd
        have := (List.nodup_cons.1 hnd).1
        exact (this (hb ▸ List.mem_cons_self)).elim
  dsimp only [indexIn]
  rw [hfilt]
  rfl

private theorem indexIn_lt_and_getD {xs : List ℕ} (hnodup : xs.Nodup) {x : ℕ} (hx : x ∈ xs) :
    indexIn xs x < xs.length ∧ xs.getD (indexIn xs x) 0 = x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hget : xs.getD i 0 = xs[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [← hget, indexIn_getD_eq hnodup hi]
  exact ⟨hi, rfl⟩

/-- 1-step transition relation on states of a concrete `FinTS`. -/
@[expose]
def finTSHasEdge (T : FinTS) (u v : ℕ) : Bool :=
  (List.range T.numSymbols).any fun a => T.step u a == v

/-- List of reachable states of a concrete `FinTS` from `T.start`. -/
@[expose]
def finTSReach (T : FinTS) : List ℕ :=
  reachListFrom (List.range T.numStates) (finTSHasEdge T) T.start

/-- Reachable restriction of a concrete `FinTS`. -/
@[expose]
def reachFinTS (T : FinTS) : FinTS :=
  let reach := finTSReach T
  { table := reach.map fun q => (List.range T.numSymbols).map fun a => indexIn reach (T.step q a)
    start := indexIn reach T.start }

/-- Reachable restriction of a concrete `FinDPA`. -/
@[expose]
def reachFinDPA (A : FinDPA) : FinDPA :=
  { toTS := reachFinTS A.toTS
    prio := (finTSReach A.toTS).map fun q => A.prio.getD q 0 }

private theorem finTSReach_nodup (T : FinTS) : (finTSReach T).Nodup :=
  List.Nodup.sublist (reachListFrom_sublist _ _ _) List.nodup_range

private theorem mem_finTSReach_iff {T : FinTS} (hT : T.WellFormed) (q : ℕ) :
    q ∈ finTSReach T ↔
      ∃ hq : q < T.numStates, ReachableFrom (T.toDA hT) (T.toDA hT).start ⟨q, hq⟩ := by
  have hstart : T.start < T.numStates := (FinTS.wellFormed_iff.1 hT).2.1
  have hedge : ∀ {u v : Fin T.numStates},
      finTSHasEdge T u.1 v.1 = true ↔ ∃ a : Fin T.numSymbols, (T.toDA hT).tr u a = v := by
    intro u v
    simp only [finTSHasEdge, List.any_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨a, ha, hst⟩; exact ⟨⟨a, ha⟩, Fin.ext hst⟩
    · rintro ⟨a, ha⟩; exact ⟨a.1, a.2, congrArg Fin.val ha⟩
  rw [finTSReach, mem_reachListFrom_iff]
  constructor
  · rintro ⟨_, hqR, hrel⟩
    have hq : q < T.numStates := List.mem_range.1 hqR
    refine ⟨hq, reachableFrom_of_reflTransGen_tr (T.toDA hT) ?_⟩
    have hlift : ∀ {x y : ℕ},
        Relation.ReflTransGen
          (fun a b => a ∈ List.range T.numStates ∧ b ∈ List.range T.numStates ∧
            finTSHasEdge T a b = true) x y →
        ∀ (hx : x < T.numStates) (hy : y < T.numStates),
        Relation.ReflTransGen (fun a b => ∃ sym, (T.toDA hT).tr a sym = b) ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y hxy
      induction hxy with
      | refl => intro _ _; exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        intro hx hc
        have hb : b < T.numStates := List.mem_range.1 hbc.1
        exact (ih hx hb).tail (hedge.1 hbc.2.2)
    exact hlift hrel hstart hq
  · rintro ⟨hq, hreach⟩
    refine ⟨List.mem_range.2 hstart, List.mem_range.2 hq, ?_⟩
    have hrt := reflTransGen_tr_of_reachableFrom (T.toDA hT) hreach
    have hdown : ∀ {u v : Fin T.numStates},
        Relation.ReflTransGen (fun a b => ∃ sym, (T.toDA hT).tr a sym = b) u v →
        Relation.ReflTransGen
          (fun a b => a ∈ List.range T.numStates ∧ b ∈ List.range T.numStates ∧
            finTSHasEdge T a b = true) u.1 v.1 := by
      intro u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact ih.tail ⟨List.mem_range.2 b.2, List.mem_range.2 c.2, hedge.2 hbc⟩
    exact hdown hrt

/-- `reachFinTS T` is well-formed, preserves `numSymbols`, and is all-reachable. -/
theorem reachFinTS_props {T : FinTS} (hT : T.WellFormed) :
    (reachFinTS T).WellFormed ∧
    (reachFinTS T).numSymbols = T.numSymbols ∧
    ∃ hW : (reachFinTS T).WellFormed,
      AllReachable ((reachFinTS T).toDA hW) ∧
      ∃ (emb : DAHom ((reachFinTS T).toDA hW)
          (T.toDAOn hT (by
            have hstart : T.start ∈ finTSReach T :=
              (mem_finTSReach_iff hT T.start).2 ⟨(FinTS.wellFormed_iff.1 hT).2.1,
                reachableFrom_refl _ _⟩
            cases hr : finTSReach T with
            | nil => rw [hr] at hstart; exact (List.not_mem_nil hstart).elim
            | cons x xs => simp [reachFinTS, FinTS.numSymbols, hr]))),
        ∀ q : Fin (reachFinTS T).numStates, (emb q).1 = (finTSReach T).getD q.1 0 := by
  have hnd := finTSReach_nodup T
  have hstart_mem : T.start ∈ finTSReach T :=
    (mem_finTSReach_iff hT T.start).2 ⟨(FinTS.wellFormed_iff.1 hT).2.1, reachableFrom_refl _ _⟩
  have hlen_pos : 0 < (finTSReach T).length := List.length_pos_of_mem hstart_mem
  have hnumSt : (reachFinTS T).numStates = (finTSReach T).length := by
    simp [reachFinTS]
  have hnumSym : (reachFinTS T).numSymbols = T.numSymbols := by
    cases hr : finTSReach T with
    | nil => rw [hr] at hstart_mem; exact (List.not_mem_nil hstart_mem).elim
    | cons x xs => simp [reachFinTS, hr]
  have hstep_mem : ∀ q ∈ finTSReach T, ∀ a < T.numSymbols, T.step q a ∈ finTSReach T := by
    intro q hq a ha
    obtain ⟨hqlt, hqreach⟩ := (mem_finTSReach_iff hT q).1 hq
    refine (mem_finTSReach_iff hT _).2 ⟨FinTS.step_lt hT hqlt ha, ?_⟩
    exact reachableFrom_trans hqreach (reachableFrom_iff.2 ⟨[⟨a, ha⟩], rfl⟩)
  have hW : (reachFinTS T).WellFormed := by
    rw [FinTS.wellFormed_iff]
    refine ⟨by omega, ?_, fun row hrow => ?_⟩
    · rw [hnumSt]; exact (indexIn_lt_and_getD hnd hstart_mem).1
    · simp only [reachFinTS, List.mem_map] at hrow
      obtain ⟨q, hq, rfl⟩ := hrow
      refine ⟨by simp [hnumSym], fun r hr => ?_⟩
      simp only [List.mem_map, List.mem_range] at hr
      obtain ⟨a, ha, rfl⟩ := hr
      rw [hnumSt]
      exact (indexIn_lt_and_getD hnd (hstep_mem q hq a ha)).1
  have hreach_getD : ∀ i < (finTSReach T).length, (finTSReach T).getD i 0 ∈ finTSReach T := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have hstep_reach : ∀ (q : Fin (reachFinTS T).numStates) (a : Fin (reachFinTS T).numSymbols),
      (reachFinTS T).step q.1 a.1 =
        indexIn (finTSReach T) (T.step ((finTSReach T).getD q.1 0) a.1) := by
    intro q a
    have hq' : q.1 < (finTSReach T).length := hnumSt ▸ q.2
    have ha' : a.1 < T.numSymbols := hnumSym ▸ a.2
    simp only [reachFinTS, FinTS.step_mk, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hq', Option.map_some, Option.getD_some,
      List.getElem?_range ha']
  let emb : DAHom ((reachFinTS T).toDA hW) (T.toDAOn hT hnumSym) :=
    { toFun := fun q =>
        ⟨(finTSReach T).getD q.1 0,
          ((mem_finTSReach_iff hT _).1 (hreach_getD q.1 (hnumSt ▸ q.2))).1⟩
      map_start := by
        apply Fin.ext
        exact (indexIn_lt_and_getD hnd hstart_mem).2
      map_tr := fun q a => by
        apply Fin.ext
        change (finTSReach T).getD ((reachFinTS T).step q.1 a.1) 0 =
          T.step ((finTSReach T).getD q.1 0) a.1
        rw [hstep_reach q a]
        exact (indexIn_lt_and_getD hnd (hstep_mem _ (hreach_getD q.1 (hnumSt ▸ q.2)) a.1
          (hnumSym ▸ a.2))).2 }
  have hall : AllReachable ((reachFinTS T).toDA hW) := by
    rw [allReachable_iff]
    intro q
    have hq_mem := hreach_getD q.1 (hnumSt ▸ q.2)
    obtain ⟨hqlt, hw⟩ := (mem_finTSReach_iff hT _).1 hq_mem
    obtain ⟨w, hw_eq⟩ := reachableFrom_iff.1 hw
    let w' : List (Fin (reachFinTS T).numSymbols) := w.map fun a => ⟨a.1, hnumSym.symm ▸ a.2⟩
    rw [reachableFrom_iff]
    refine ⟨w', ?_⟩
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      have hval : (finTSReach T).getD x.1 0 = (finTSReach T).getD y.1 0 := congrArg Fin.val hxy
      have hx' : x.1 < (finTSReach T).length := hnumSt ▸ x.2
      have hy' : y.1 < (finTSReach T).length := hnumSt ▸ y.2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx',
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy'] at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hval)
    apply hemb_inj
    rw [emb.map_mtr, emb.apply_start]
    have hmtr_recast : ∀ (s : Fin T.numStates) (u : List (Fin T.numSymbols)),
        (T.toDAOn hT hnumSym).mtr s (u.map fun a => ⟨a.1, hnumSym.symm ▸ a.2⟩) =
          (T.toDA hT).mtr s u := by
      intro s u
      induction u generalizing s with
      | nil => rfl
      | cons a u ih => exact ih ((T.toDA hT).tr s a)
    change (T.toDAOn hT hnumSym).mtr (T.toDA hT).start w' = emb q
    rw [hmtr_recast]
    exact Fin.ext (congrArg Fin.val hw_eq)
  exact ⟨hW, hnumSym, hW, hall, emb, fun _ => rfl⟩

/-- `reachFinDPA A` is well-formed, preserves `numSymbols`, is all-reachable, and accepts the
exact same $\omega$-language as `A` (over the recast alphabet). -/
theorem reachFinDPA_props {A : FinDPA} (hA : A.WellFormed) :
    (reachFinDPA A).WellFormed ∧
    (reachFinDPA A).toTS.numSymbols = A.toTS.numSymbols ∧
    ∀ (hR : (reachFinDPA A).WellFormed)
      (hsym : (reachFinDPA A).toTS.numSymbols = A.toTS.numSymbols),
      AllReachable ((reachFinDPA A).toDPA hR).toDA ∧
      language ((reachFinDPA A).toDPA hR) = language (A.toDPAOn hA hsym) := by
  have hT := (FinDPA.wellFormed_iff.1 hA).1
  obtain ⟨hWT, hsym, _, hall, emb, hemb⟩ := reachFinTS_props hT
  have hW : (reachFinDPA A).WellFormed :=
    FinDPA.wellFormed_iff.2 ⟨hWT, by simp [reachFinDPA, reachFinTS]⟩
  refine ⟨hW, hsym, fun hR hsym' => ⟨hall, ?_⟩⟩
  apply SetLike.ext
  intro α
  rw [DPA.mem_language_iff, DPA.mem_language_iff]
  have hinf : ((A.toDPAOn hA hsym').run α).infOcc =
      emb '' (((reachFinDPA A).toDPA hR).run α).infOcc :=
    emb.infOcc_run_eq α
  have hprio : ∀ q : Fin (reachFinDPA A).toTS.numStates,
      (A.toDPAOn hA hsym').prio (emb q) = ((reachFinDPA A).toDPA hR).prio q := by
    intro q
    have hq' : q.1 < (finTSReach A.toTS).length := by
      have := q.2; simp only [reachFinDPA, reachFinTS, FinTS.numStates_mk, List.length_map] at this
      exact this
    have hq1 : (emb q).1 = (finTSReach A.toTS).getD q.1 0 := hemb ⟨q.1, q.2⟩
    change A.prio.getD (emb q).1 0 = ((finTSReach A.toTS).map fun r => A.prio.getD r 0).getD q.1 0
    rw [hq1, List.getD_eq_getElem?_getD (l := (finTSReach A.toTS).map _),
      List.getElem?_map, List.getElem?_eq_getElem hq', Option.map_some, Option.getD_some,
      List.getD_eq_getElem?_getD (l := finTSReach A.toTS), List.getElem?_eq_getElem hq',
      Option.getD_some]
  rw [hinf]
  constructor
  · rintro ⟨m, hme, ⟨q, hq, hqm⟩, hle⟩
    refine ⟨m, hme, ⟨emb q, ⟨q, hq, rfl⟩, (hprio q).trans hqm⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    rw [hprio r]; exact hle r hr
  · rintro ⟨m, hme, ⟨_, ⟨q, hq, rfl⟩, hqm⟩, hle⟩
    refine ⟨m, hme, ⟨q, hq, (hprio q).symm.trans hqm⟩, fun r hr => ?_⟩
    rw [← hprio r]; exact hle (emb r) ⟨r, hr, rfl⟩

end ReachableRestriction

/-! ### Part 2: Polynomial-Time State-$D$-Equivalence Test (`main.tex:382-391`) -/

section StateDEquivalence

/-- All vertex triples `((p, q), d)` in `A × A × D`. -/
@[expose]
def tripleVerts (A D : FinDPA) : List ((ℕ × ℕ) × ℕ) :=
  listCartesian (listCartesian (List.range A.toTS.numStates) (List.range A.toTS.numStates))
    (List.range D.toTS.numStates)

/-- 1-step transition relation in `A × A × D`. -/
@[expose]
def tripleHasEdge (A D : FinDPA) (u v : (ℕ × ℕ) × ℕ) : Bool :=
  (List.range A.toTS.numSymbols).any fun a =>
    (A.toTS.step u.1.1 a == v.1.1) &&
    (A.toTS.step u.1.2 a == v.1.2) &&
    (D.toTS.step u.2 a == v.2)

/-- States of `A × A × D` reachable from `((p, q), D.start)`. -/
@[expose]
def tripleReachFrom (A D : FinDPA) (p q : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  reachListFrom (tripleVerts A D) (tripleHasEdge A D) ((p, q), D.toTS.start)

/-- Restricted vertex set of `tripleReachFrom A D p q` with priorities bounded by `(i, j, k)`. -/
@[expose]
def tripleSubVerts (A D : FinDPA) (p q i j k : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  (tripleReachFrom A D p q).filter fun u =>
    decide (A.prio.getD u.1.1 0 ≤ i) &&
    decide (A.prio.getD u.1.2 0 ≤ j) &&
    decide (D.prio.getD u.2 0 ≤ k)

/-- Returns `true` iff states `p` and `q` of `A` are distinguished by some word outside `L(D)`
(`main.tex:382-390`). -/
@[expose]
def dNotEquivStatesBool (A D : FinDPA) (p q : ℕ) : Bool :=
  let ijPairs := (listCartesian A.prio A.prio).filter fun ij =>
    ij.1.testBit 0 != ij.2.testBit 0
  let kList := D.prio.filter fun k => k.testBit 0
  let ijkList := listCartesian ijPairs kList
  ijkList.any fun ijk =>
    let sub := tripleSubVerts A D p q ijk.1.1 ijk.1.2 ijk.2
    sub.any fun u =>
      let m := msccOf sub (tripleHasEdge A D) u
      m.contains u &&
        (m.any fun v => A.prio.getD v.1.1 0 == ijk.1.1) &&
        (m.any fun v => A.prio.getD v.1.2 0 == ijk.1.2) &&
        (m.any fun v => D.prio.getD v.2 0 == ijk.2)

/-- Returns `true` iff states `p` and `q` of `A` are $D$-equivalent (`p ~_{L(A), L(D)} q`). -/
@[expose]
def dEquivStatesBool (A D : FinDPA) (p q : ℕ) : Bool :=
  !(dNotEquivStatesBool A D p q)

private def daWithStart {State Symbol : Type*} (T : DA State Symbol) (s : State) :
    DA State Symbol where
  tr := T.tr
  start := s

private theorem infOcc_run_append_eq_withStart {State Symbol : Type*} (T : DA State Symbol)
    (u : List Symbol) (α : ωSequence Symbol) :
    (T.run (u ++ω α)).infOcc = ((daWithStart T (T.mtr T.start u)).run α).infOcc := by
  have hshift : ∀ n : ℕ, T.run (u ++ω α) (u.length + n) =
      (daWithStart T (T.mtr T.start u)).run α n := fun n => by
    rw [da_run_append_add]
    exact DA.mtr_extract_eq_run (da := daWithStart T (T.mtr T.start u)) (xs := α) (n := n)
  ext s
  simp only [mem_infOcc_iff]
  constructor
  · intro h N
    obtain ⟨m, hm, hms⟩ := h (u.length + N)
    refine ⟨m - u.length, by omega, ?_⟩
    have hm' : u.length + (m - u.length) = m := by omega
    rw [← hshift, hm', hms]
  · intro h N
    obtain ⟨n, hn, hns⟩ := h N
    exact ⟨u.length + n, by omega, (hshift n).trans hns⟩

/-- **Theorem `thm:decide-IRCD` (Step 1, `main.tex:382-390`)**:
For well-formed `A, D` over a common alphabet and any finite words `u, v` reaching states `p, q` of
`A`, `dEquivStatesBool A D p.1 q.1 = true` iff $u \sim_{L(\mathcal{A}), L(\mathcal{D})} v$. -/
theorem dEquivStatesBool_eq_true_iff {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    {p q : Fin A.toTS.numStates} {u v : List (Fin A.toTS.numSymbols)}
    (hu : (A.toDPA hA).toDA.mtr (A.toDPA hA).toDA.start u = p)
    (hv : (A.toDPA hA).toDA.mtr (A.toDPA hA).toDA.start v = q) :
    dEquivStatesBool A D p.1 q.1 = true ↔
      dEquivRel (language (A.toDPA hA)) (language (D.toDPAOn hD hsymD)) u v := by
  let A_dpa := A.toDPA hA
  let D_dpa := D.toDPAOn hD hsymD
  let Tp : DA (Fin A.toTS.numStates) (Fin A.toTS.numSymbols) := daWithStart A_dpa.toDA p
  let Tq : DA (Fin A.toTS.numStates) (Fin A.toTS.numSymbols) := daWithStart A_dpa.toDA q
  let T_trip := (Tp.prod Tq).prod D_dpa.toDA
  have hAlen : A.prio.length = A.toTS.numStates := (FinDPA.wellFormed_iff.1 hA).2
  have hDlen : D.prio.length = D.toTS.numStates := (FinDPA.wellFormed_iff.1 hD).2
  have hAprio_mem : ∀ r : Fin A.toTS.numStates, A.prio.getD r.1 0 ∈ A.prio := fun r => by
    have hlt : r.1 < A.prio.length := hAlen.symm ▸ r.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
  have hDprio_mem : ∀ r : Fin D.toTS.numStates, D.prio.getD r.1 0 ∈ D.prio := fun r => by
    have hlt : r.1 < D.prio.length := hDlen.symm ▸ r.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
  have hmem_tv : ∀ w : (ℕ × ℕ) × ℕ, w ∈ tripleVerts A D ↔
      w.1.1 < A.toTS.numStates ∧ w.1.2 < A.toTS.numStates ∧ w.2 < D.toTS.numStates := fun w => by
    simp [tripleVerts, mem_listCartesian_iff, and_assoc]
  have hedge : ∀ {x y : (Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates},
      tripleHasEdge A D ((x.1.1.1, x.1.2.1), x.2.1) ((y.1.1.1, y.1.2.1), y.2.1) = true ↔
        ∃ a : Fin A.toTS.numSymbols, T_trip.tr x a = y := by
    intro x y
    simp only [tripleHasEdge, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨a, ha, ⟨h1, h2⟩, h3⟩
      exact ⟨⟨a, ha⟩, Prod.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)) (Fin.ext h3)⟩
    · rintro ⟨a, ha⟩
      exact ⟨a.1, a.2, ⟨congrArg (fun z => z.1.1.1) ha, congrArg (fun z => z.1.2.1) ha⟩,
        congrArg (fun z => z.2.1) ha⟩
  have hreach_iff : ∀ w : (ℕ × ℕ) × ℕ, w ∈ tripleReachFrom A D p.1 q.1 ↔
      ∃ (h1 : w.1.1 < A.toTS.numStates) (h2 : w.1.2 < A.toTS.numStates)
        (h3 : w.2 < D.toTS.numStates),
        ReachableFrom T_trip T_trip.start ((⟨w.1.1, h1⟩, ⟨w.1.2, h2⟩), ⟨w.2, h3⟩) := by
    intro w
    have hDstart : D.toTS.start < D.toTS.numStates :=
      (FinTS.wellFormed_iff.1 (FinDPA.wellFormed_iff.1 hD).1).2.1
    rw [tripleReachFrom, mem_reachListFrom_iff]
    constructor
    · rintro ⟨_, hwV, hrel⟩
      obtain ⟨h1, h2, h3⟩ := (hmem_tv w).1 hwV
      refine ⟨h1, h2, h3, reachableFrom_of_reflTransGen_tr T_trip ?_⟩
      have hlift : ∀ {x y : (ℕ × ℕ) × ℕ},
          Relation.ReflTransGen
            (fun a b => a ∈ tripleVerts A D ∧ b ∈ tripleVerts A D ∧ tripleHasEdge A D a b = true)
            x y →
          ∀ (hx1 : x.1.1 < A.toTS.numStates) (hx2 : x.1.2 < A.toTS.numStates)
            (hx3 : x.2 < D.toTS.numStates)
            (hy1 : y.1.1 < A.toTS.numStates) (hy2 : y.1.2 < A.toTS.numStates)
            (hy3 : y.2 < D.toTS.numStates),
          Relation.ReflTransGen (fun a b => ∃ sym, T_trip.tr a sym = b)
            ((⟨x.1.1, hx1⟩, ⟨x.1.2, hx2⟩), ⟨x.2, hx3⟩)
            ((⟨y.1.1, hy1⟩, ⟨y.1.2, hy2⟩), ⟨y.2, hy3⟩) := by
        intro x y hxy
        induction hxy with
        | refl => intro _ _ _ _ _ _; exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih =>
          intro hx1 hx2 hx3 hc1 hc2 hc3
          obtain ⟨hb1, hb2, hb3⟩ := (hmem_tv b).1 hbc.1
          exact (ih hx1 hx2 hx3 hb1 hb2 hb3).tail (hedge.1 hbc.2.2)
      exact hlift hrel p.2 q.2 hDstart h1 h2 h3
    · rintro ⟨h1, h2, h3, hr⟩
      refine ⟨(hmem_tv _).2 ⟨p.2, q.2, hDstart⟩, (hmem_tv w).2 ⟨h1, h2, h3⟩, ?_⟩
      have hrt := reflTransGen_tr_of_reachableFrom T_trip hr
      have hdown :
          ∀ {x y : (Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates},
          Relation.ReflTransGen (fun a b => ∃ sym, T_trip.tr a sym = b) x y →
          Relation.ReflTransGen
            (fun a b => a ∈ tripleVerts A D ∧ b ∈ tripleVerts A D ∧ tripleHasEdge A D a b = true)
            ((x.1.1.1, x.1.2.1), x.2.1) ((y.1.1.1, y.1.2.1), y.2.1) := by
        intro x y hxy
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail b c _ hbc ih =>
          exact ih.tail ⟨(hmem_tv _).2 ⟨b.1.1.2, b.1.2.2, b.2.2⟩,
            (hmem_tv _).2 ⟨c.1.1.2, c.1.2.2, c.2.2⟩, hedge.2 hbc⟩
      exact hdown hrt
  have hproj1 : ∀ α : ωSequence (Fin A.toTS.numSymbols),
      (fun x : (Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates => x.1.1) ''
        (T_trip.run α).infOcc = (Tp.run α).infOcc := fun α => by
    let hom : DAHom T_trip Tp :=
      { toFun := fun x => x.1.1, map_start := rfl, map_tr := fun _ _ => rfl }
    exact (hom.infOcc_run_eq α).symm
  have hproj2 : ∀ α : ωSequence (Fin A.toTS.numSymbols),
      (fun x : (Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates => x.1.2) ''
        (T_trip.run α).infOcc = (Tq.run α).infOcc := fun α => by
    let hom : DAHom T_trip Tq :=
      { toFun := fun x => x.1.2, map_start := rfl, map_tr := fun _ _ => rfl }
    exact (hom.infOcc_run_eq α).symm
  have hproj3 : ∀ α : ωSequence (Fin A.toTS.numSymbols),
      Prod.snd '' (T_trip.run α).infOcc = (D_dpa.run α).infOcc := fun α =>
    ((prodSndHom (Tp.prod Tq) D_dpa.toDA).infOcc_run_eq α).symm
  have hnot_iff : dNotEquivStatesBool A D p.1 q.1 = true ↔
      ¬ dEquivRel (language A_dpa) (language D_dpa) u v := by
    rw [dEquivRel_iff]
    push Not
    constructor
    · intro htrue
      simp only [dNotEquivStatesBool, List.any_eq_true, mem_listCartesian_iff, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.contains_iff_mem] at htrue
      obtain ⟨⟨⟨i, j⟩, k⟩, ⟨⟨⟨_, _⟩, hij_par⟩, ⟨_, hk_odd⟩⟩, w₀, hw₀_sub,
        ⟨⟨⟨hw₀_m, ⟨v₁, hv₁_m, hv₁_i⟩⟩, ⟨v₂, hv₂_m, hv₂_j⟩⟩, ⟨v₃, hv₃_m, hv₃_k⟩⟩⟩ := htrue
      set sub := tripleSubVerts A D p.1 q.1 i j k
      have hsub_props : ∀ w ∈ sub, w ∈ tripleReachFrom A D p.1 q.1 ∧
          A.prio.getD w.1.1 0 ≤ i ∧ A.prio.getD w.1.2 0 ≤ j ∧ D.prio.getD w.2 0 ≤ k := by
        intro w hw
        simp only [sub, tripleSubVerts, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq] at hw
        exact ⟨hw.1, hw.2.1.1, hw.2.1.2, hw.2.2⟩
      obtain ⟨hw1, hw2, hw3, hw_reach⟩ := (hreach_iff w₀).1 (hsub_props w₀ hw₀_sub).1
      let w₀F : (Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates :=
        ((⟨w₀.1.1, hw1⟩, ⟨w₀.1.2, hw2⟩), ⟨w₀.2, hw3⟩)
      let S_sub : Set ((Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates) :=
        { x | ((x.1.1.1, x.1.2.1), x.2.1) ∈ sub }
      have hliftTG : ∀ {x y : (ℕ × ℕ) × ℕ},
          Relation.TransGen (fun a b => a ∈ sub ∧ b ∈ sub ∧ tripleHasEdge A D a b = true) x y →
          ∀ (hx1 : x.1.1 < A.toTS.numStates) (hx2 : x.1.2 < A.toTS.numStates)
            (hx3 : x.2 < D.toTS.numStates)
            (hy1 : y.1.1 < A.toTS.numStates) (hy2 : y.1.2 < A.toTS.numStates)
            (hy3 : y.2 < D.toTS.numStates),
          Relation.TransGen (fun a b => a ∈ S_sub ∧ b ∈ S_sub ∧ ∃ sym, T_trip.tr a sym = b)
            ((⟨x.1.1, hx1⟩, ⟨x.1.2, hx2⟩), ⟨x.2, hx3⟩)
            ((⟨y.1.1, hy1⟩, ⟨y.1.2, hy2⟩), ⟨y.2, hy3⟩) := by
        intro x y hxy
        induction hxy with
        | single hstep =>
          intro hx1 hx2 hx3 hy1 hy2 hy3
          exact Relation.TransGen.single ⟨hstep.1, hstep.2.1, hedge.1 hstep.2.2⟩
        | @tail b c _ hbc ih =>
          intro hx1 hx2 hx3 hc1 hc2 hc3
          obtain ⟨hb1, hb2, hb3, _⟩ := (hreach_iff b).1 (hsub_props b hbc.1).1
          exact (ih hx1 hx2 hx3 hb1 hb2 hb3).tail ⟨hbc.1, hbc.2.1, hedge.1 hbc.2.2⟩
      have hw₀_loop := hliftTG
        ((mem_msccOf_iff sub (tripleHasEdge A D) hw₀_sub w₀).1 hw₀_m).2.1 hw1 hw2 hw3 hw1 hw2 hw3
      let R_sub :=
        fun a b : (Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates =>
          a ∈ S_sub ∧ b ∈ S_sub ∧ ∃ sym, T_trip.tr a sym = b
      let M_set : Set ((Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates) :=
        { x | x ∈ S_sub ∧ Relation.TransGen R_sub w₀F x ∧ Relation.TransGen R_sub x w₀F }
      have hM_scc : IsNontrivialSCC T_trip M_set :=
        isNontrivialSCC_of_mutual_transGen T_trip hw₀_sub hw₀_loop
      obtain ⟨pre, cyc, hcyc, hinf⟩ :=
        exists_upWord_infOcc_eq T_trip hM_scc ⟨w₀F, ⟨hw₀_sub, hw₀_loop, hw₀_loop⟩, hw_reach⟩
      let α := upWord pre cyc hcyc
      have hmem_M : ∀ x ∈ msccOf sub (tripleHasEdge A D) w₀,
          ∃ (h1 : x.1.1 < A.toTS.numStates) (h2 : x.1.2 < A.toTS.numStates)
            (h3 : x.2 < D.toTS.numStates),
            ((⟨x.1.1, h1⟩, ⟨x.1.2, h2⟩), ⟨x.2, h3⟩) ∈ M_set := by
        intro x hx
        obtain ⟨hx_sub, hwx, hxw⟩ := (mem_msccOf_iff sub (tripleHasEdge A D) hw₀_sub x).1 hx
        obtain ⟨h1, h2, h3, _⟩ := (hreach_iff x).1 (hsub_props x hx_sub).1
        exact ⟨h1, h2, h3, hx_sub, hliftTG hwx hw1 hw2 hw3 h1 h2 h3,
          hliftTG hxw h1 h2 h3 hw1 hw2 hw3⟩
      obtain ⟨h1a, h1b, h1c, hv₁M⟩ := hmem_M v₁ hv₁_m
      obtain ⟨h2a, h2b, h2c, hv₂M⟩ := hmem_M v₂ hv₂_m
      obtain ⟨h3a, h3b, h3c, hv₃M⟩ := hmem_M v₃ hv₃_m
      have hα_notD : α ∉ language D_dpa := by
        rw [DPA.notMem_language_iff, ← hproj3 α, hinf]
        refine ⟨k, (testBit_zero_eq_true_iff_odd k).1 hk_odd,
          ⟨⟨v₃.2, h3c⟩, ⟨_, hv₃M, rfl⟩, hv₃_k⟩, ?_⟩
        rintro _ ⟨x, hxM, rfl⟩
        exact (hsub_props _ hxM.1).2.2.2
      have hu_inf : (A_dpa.run (u ++ω α)).infOcc = (Tp.run α).infOcc := by
        rw [infOcc_run_append_eq_withStart, hu]
      have hv_inf : (A_dpa.run (v ++ω α)).infOcc = (Tq.run α).infOcc := by
        rw [infOcc_run_append_eq_withStart, hv]
      have hmax1 : (∃ r ∈ (A_dpa.run (u ++ω α)).infOcc, A_dpa.prio r = i) ∧
          (∀ r ∈ (A_dpa.run (u ++ω α)).infOcc, A_dpa.prio r ≤ i) := by
        rw [hu_inf, ← hproj1 α, hinf]
        refine ⟨⟨⟨v₁.1.1, h1a⟩, ⟨_, hv₁M, rfl⟩, hv₁_i⟩, ?_⟩
        rintro _ ⟨x, hxM, rfl⟩; exact (hsub_props _ hxM.1).2.1
      have hmax2 : (∃ r ∈ (A_dpa.run (v ++ω α)).infOcc, A_dpa.prio r = j) ∧
          (∀ r ∈ (A_dpa.run (v ++ω α)).infOcc, A_dpa.prio r ≤ j) := by
        rw [hv_inf, ← hproj2 α, hinf]
        refine ⟨⟨⟨v₂.1.2, h2b⟩, ⟨_, hv₂M, rfl⟩, hv₂_j⟩, ?_⟩
        rintro _ ⟨x, hxM, rfl⟩; exact (hsub_props _ hxM.1).2.2.1
      refine ⟨α, hα_notD, ?_⟩
      cases hi_b : i.testBit 0
      · have hj_b : j.testBit 0 = true := by
          cases hj : j.testBit 0
          · exact (hij_par (hi_b.trans hj.symm)).elim
          · rfl
        have hacc_u : u ++ω α ∈ language A_dpa :=
          (DPA.mem_language_iff A_dpa _).2
            ⟨i, (testBit_zero_eq_false_iff_even i).1 hi_b, hmax1.1, hmax1.2⟩
        have hrej_v : v ++ω α ∉ language A_dpa :=
          (DPA.notMem_language_iff A_dpa _).2
            ⟨j, (testBit_zero_eq_true_iff_odd j).1 hj_b, hmax2.1, hmax2.2⟩
        exact Or.inl ⟨hacc_u, hrej_v⟩
      · have hj_b : j.testBit 0 = false := by
          cases hj : j.testBit 0
          · rfl
          · exact (hij_par (hi_b.trans hj.symm)).elim
        have hrej_u : u ++ω α ∉ language A_dpa :=
          (DPA.notMem_language_iff A_dpa _).2
            ⟨i, (testBit_zero_eq_true_iff_odd i).1 hi_b, hmax1.1, hmax1.2⟩
        have hacc_v : v ++ω α ∈ language A_dpa :=
          (DPA.mem_language_iff A_dpa _).2
            ⟨j, (testBit_zero_eq_false_iff_even j).1 hj_b, hmax2.1, hmax2.2⟩
        exact Or.inr ⟨hrej_u, hacc_v⟩
    · rintro ⟨α, hαD, hdiff⟩
      have hu_inf : (A_dpa.run (u ++ω α)).infOcc = (Tp.run α).infOcc := by
        rw [infOcc_run_append_eq_withStart, hu]
      have hv_inf : (A_dpa.run (v ++ω α)).infOcc = (Tq.run α).infOcc := by
        rw [infOcc_run_append_eq_withStart, hv]
      have hij_ex : ∃ i j : ℕ, i.testBit 0 ≠ j.testBit 0 ∧
          (∃ r ∈ (Tp.run α).infOcc, A_dpa.prio r = i) ∧
          (∀ r ∈ (Tp.run α).infOcc, A_dpa.prio r ≤ i) ∧
          (∃ r ∈ (Tq.run α).infOcc, A_dpa.prio r = j) ∧
          (∀ r ∈ (Tq.run α).infOcc, A_dpa.prio r ≤ j) := by
        by_cases h1 : u ++ω α ∈ language A_dpa
        · have h2 : v ++ω α ∉ language A_dpa :=
            hdiff.elim (fun h => h.2) (fun h => (h.1 h1).elim)
          obtain ⟨i, hie, hi1, hi2⟩ := (DPA.mem_language_iff A_dpa _).1 h1
          obtain ⟨j, hjo, hj1, hj2⟩ := (DPA.notMem_language_iff A_dpa _).1 h2
          rw [hu_inf] at hi1 hi2; rw [hv_inf] at hj1 hj2
          refine ⟨i, j, ?_, hi1, hi2, hj1, hj2⟩
          rw [(testBit_zero_eq_false_iff_even i).2 hie, (testBit_zero_eq_true_iff_odd j).2 hjo]
          decide
        · have h2 : v ++ω α ∈ language A_dpa :=
            hdiff.elim (fun h => (h1 h.1).elim) (fun h => h.2)
          obtain ⟨i, hio, hi1, hi2⟩ := (DPA.notMem_language_iff A_dpa _).1 h1
          obtain ⟨j, hje, hj1, hj2⟩ := (DPA.mem_language_iff A_dpa _).1 h2
          rw [hu_inf] at hi1 hi2; rw [hv_inf] at hj1 hj2
          refine ⟨i, j, ?_, hi1, hi2, hj1, hj2⟩
          rw [(testBit_zero_eq_true_iff_odd i).2 hio, (testBit_zero_eq_false_iff_even j).2 hje]
          decide
      obtain ⟨i, j, hij_par, ⟨r₁, hr₁, hr₁_eq⟩, hi_le, ⟨r₂, hr₂, hr₂_eq⟩, hj_le⟩ := hij_ex
      obtain ⟨k, hk_odd, ⟨d₃, hd₃, hd₃_eq⟩, hk_le⟩ := (DPA.notMem_language_iff D_dpa α).1 hαD
      let S_t := (T_trip.run α).infOcc
      have hS_scc := infOcc_isNontrivialSCC T_trip α
      rw [← hproj1 α] at hr₁; obtain ⟨v₁, hv₁S, hv₁_eq⟩ := hr₁
      rw [← hproj2 α] at hr₂; obtain ⟨v₂, hv₂S, hv₂_eq⟩ := hr₂
      rw [← hproj3 α] at hd₃; obtain ⟨v₃, hv₃S, hv₃_eq⟩ := hd₃
      set sub := tripleSubVerts A D p.1 q.1 i j k
      have hS_in_sub : ∀ x ∈ S_t, ((x.1.1.1, x.1.2.1), x.2.1) ∈ sub := by
        intro x hxS
        simp only [sub, tripleSubVerts, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨(hreach_iff _).2
          ⟨x.1.1.2, x.1.2.2, x.2.2, reachableFrom_of_mem_infOcc T_trip α hxS⟩,
          ⟨?_, ?_⟩, ?_⟩
        · exact hi_le x.1.1 (by rw [← hproj1 α]; exact ⟨x, hxS, rfl⟩)
        · exact hj_le x.1.2 (by rw [← hproj2 α]; exact ⟨x, hxS, rfl⟩)
        · exact hk_le x.2 (by rw [← hproj3 α]; exact ⟨x, hxS, rfl⟩)
      have hpush_aux :
          ∀ {x y : (Fin A.toTS.numStates × Fin A.toTS.numStates) × Fin D.toTS.numStates},
          Relation.TransGen (fun a b => a ∈ S_t ∧ b ∈ S_t ∧ ∃ sym, T_trip.tr a sym = b) x y →
          Relation.TransGen (fun a b => a ∈ sub ∧ b ∈ sub ∧ tripleHasEdge A D a b = true)
            ((x.1.1.1, x.1.2.1), x.2.1) ((y.1.1.1, y.1.2.1), y.2.1) := by
        intro x y htg
        induction htg with
        | single hstep =>
          exact Relation.TransGen.single
            ⟨hS_in_sub _ hstep.1, hS_in_sub _ hstep.2.1, hedge.2 hstep.2.2⟩
        | @tail b c _ hbc ih =>
          exact ih.tail ⟨hS_in_sub _ hbc.1, hS_in_sub _ hbc.2.1, hedge.2 hbc.2.2⟩
      have hS_in_mscc : ∀ x ∈ S_t,
          ((x.1.1.1, x.1.2.1), x.2.1) ∈ msccOf sub (tripleHasEdge A D)
            ((v₁.1.1.1, v₁.1.2.1), v₁.2.1) := fun x hxS =>
        (mem_msccOf_iff sub (tripleHasEdge A D) (hS_in_sub v₁ hv₁S) _).2
          ⟨hS_in_sub x hxS,
           hpush_aux (transGen_sub_of_nonemptyPathIn T_trip
             ((isNontrivialSCC_iff.1 hS_scc).2 _ hv₁S _ hxS)),
           hpush_aux (transGen_sub_of_nonemptyPathIn T_trip
             ((isNontrivialSCC_iff.1 hS_scc).2 _ hxS _ hv₁S))⟩
      have hv₁_p : A.prio.getD v₁.1.1.1 0 = i := by
        have : A.prio.getD v₁.1.1.1 0 = A_dpa.prio r₁ := by rw [← hv₁_eq]; rfl
        exact this.trans hr₁_eq
      have hv₂_p : A.prio.getD v₂.1.2.1 0 = j := by
        have : A.prio.getD v₂.1.2.1 0 = A_dpa.prio r₂ := by rw [← hv₂_eq]; rfl
        exact this.trans hr₂_eq
      have hv₃_p : D.prio.getD v₃.2.1 0 = k := by
        have : D.prio.getD v₃.2.1 0 = D_dpa.prio d₃ := by rw [← hv₃_eq]; rfl
        exact this.trans hd₃_eq
      simp only [dNotEquivStatesBool, List.any_eq_true, mem_listCartesian_iff, List.mem_filter,
        Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.contains_iff_mem]
      refine ⟨((i, j), k),
        ⟨⟨⟨hr₁_eq ▸ hAprio_mem r₁, hr₂_eq ▸ hAprio_mem r₂⟩, hij_par⟩,
         ⟨hd₃_eq ▸ hDprio_mem d₃, (testBit_zero_eq_true_iff_odd k).2 hk_odd⟩⟩,
        ((v₁.1.1.1, v₁.1.2.1), v₁.2.1), hS_in_sub v₁ hv₁S,
        ⟨⟨⟨hS_in_mscc v₁ hv₁S, ⟨_, hS_in_mscc v₁ hv₁S, hv₁_p⟩⟩,
          ⟨_, hS_in_mscc v₂ hv₂S, hv₂_p⟩⟩,
          ⟨_, hS_in_mscc v₃ hv₃S, hv₃_p⟩⟩⟩
  rw [dEquivStatesBool, Bool.not_eq_true', Bool.eq_false_iff]
  exact ⟨fun h => Classical.not_not.1 fun hne => h (hnot_iff.2 hne),
    fun h htrue => hnot_iff.1 htrue h⟩

end StateDEquivalence

/-! ### Part 3: Quotient Transition System $\mathcal{T}_{L(\mathcal{A}), D}$ (`main.tex:392`) -/

section QuotientConstruction

/-- Canonical least-index representatives of the $\sim_{L,D}$ classes on an all-reachable `A`. -/
@[expose]
def quotientReps (A D : FinDPA) : List ℕ :=
  (List.range A.toTS.numStates).filter fun q =>
    !((List.range A.toTS.numStates).any fun r => decide (r < q) && dEquivStatesBool A D r q)

/-- Surjective quotient homomorphism `h : A → quotientTS A D` sending each state `q` to the index
of its canonical class representative in `quotientReps A D`. -/
@[expose]
def quotientHom (A D : FinDPA) : List ℕ :=
  let reps := quotientReps A D
  (List.range A.toTS.numStates).map fun q =>
    ((List.range reps.length).filter fun i => dEquivStatesBool A D (reps.getD i 0) q).headD 0

/-- Concrete quotient transition system $\mathcal{T}_{L(\mathcal{A}), D}$ built from an
all-reachable `FinDPA` `A` and don't-care DPA `D`. -/
@[expose]
def quotientTS (A D : FinDPA) : FinTS :=
  let reps := quotientReps A D
  let h := quotientHom A D
  { table := reps.map fun r =>
      (List.range A.toTS.numSymbols).map fun a => h.getD (A.toTS.step r a) 0
    start := h.getD A.toTS.start 0 }

/-- **Theorem `thm:decide-IRCD` (Step 2, `main.tex:392`)**:
For an all-reachable well-formed `FinDPA` `A` and well-formed `D` with trivial right-congruence over
a common alphabet, `quotientTS A D` is well-formed, `quotientHom A D` is a surjective homomorphism
onto `quotientTS A D`, and `quotientTS A D` has informative $D$-congruence for $L(\mathcal{A})$. -/
theorem quotientTS_props {A D : FinDPA} (hA : A.WellFormed) (hD : D.WellFormed)
    (hsymD : A.toTS.numSymbols = D.toTS.numSymbols)
    (hDtriv : HasTrivialRightCongruence (language (D.toDPAOn hD hsymD)))
    (hall : AllReachable (A.toDPA hA).toDA) :
    (quotientTS A D).WellFormed ∧
    A.toTS.numSymbols = (quotientTS A D).numSymbols ∧
    FinHomWellFormed A.toTS (quotientTS A D) (quotientHom A D) ∧
    ∀ (hQ : (quotientTS A D).WellFormed) (hsymQ : A.toTS.numSymbols = (quotientTS A D).numSymbols),
      HasInformativeDCongruence (language (D.toDPAOn hD hsymD)) hDtriv
        ((quotientTS A D).toDAOn hQ hsymQ) (language (A.toDPA hA)) := by
  let A_dpa := A.toDPA hA
  let D_dpa := D.toDPAOn hD hsymD
  let reps := quotientReps A D
  let h := quotientHom A D
  let QTS := quotientTS A D
  have hword : ∀ q : Fin A.toTS.numStates, ∃ w, A_dpa.toDA.mtr A_dpa.toDA.start w = q :=
    fun q => hall.exists_word q
  have heq_rel : ∀ p q : Fin A.toTS.numStates,
      dEquivStatesBool A D p.1 q.1 = true ↔
        dEquivRel (language A_dpa) (language D_dpa) (hword p).choose (hword q).choose := fun p q =>
    dEquivStatesBool_eq_true_iff hA hD hsymD (hword p).choose_spec (hword q).choose_spec
  have hrefl : ∀ p : Fin A.toTS.numStates, dEquivStatesBool A D p.1 p.1 = true := fun p =>
    (heq_rel p p).2 (fun _ _ => Iff.rfl)
  have hsymm : ∀ {p q : Fin A.toTS.numStates},
      dEquivStatesBool A D p.1 q.1 = true → dEquivStatesBool A D q.1 p.1 = true := fun hpq =>
    (heq_rel _ _).2 (fun α hα => ((heq_rel _ _).1 hpq α hα).symm)
  have htrans : ∀ {p q r : Fin A.toTS.numStates},
      dEquivStatesBool A D p.1 q.1 = true → dEquivStatesBool A D q.1 r.1 = true →
      dEquivStatesBool A D p.1 r.1 = true := fun hpq hqr =>
    (heq_rel _ _).2 (fun α hα => ((heq_rel _ _).1 hpq α hα).trans ((heq_rel _ _).1 hqr α hα))
  have hcongr_step : ∀ {p q : Fin A.toTS.numStates} (a : Fin A.toTS.numSymbols),
      dEquivStatesBool A D p.1 q.1 = true →
      dEquivStatesBool A D (A_dpa.toDA.tr p a).1 (A_dpa.toDA.tr q a).1 = true := by
    intro p q a hpq
    have hp' : A_dpa.toDA.mtr A_dpa.toDA.start ((hword p).choose ++ [a]) = A_dpa.toDA.tr p a := by
      rw [FLTS.mtr_concat_eq, (hword p).choose_spec]
    have hq' : A_dpa.toDA.mtr A_dpa.toDA.start ((hword q).choose ++ [a]) = A_dpa.toDA.tr q a := by
      rw [FLTS.mtr_concat_eq, (hword q).choose_spec]
    rw [dEquivStatesBool_eq_true_iff hA hD hsymD hp' hq']
    intro α hα
    have hinv := (hasTrivialRightCongruence_iff_prefix_invariant _).1 hDtriv [a] α
    simp only [ωSequence.append_append_ωSequence]
    exact (heq_rel p q).1 hpq ([a] ++ω α) (by rwa [hinv])
  have hreps_lt : ∀ r ∈ reps, r < A.toTS.numStates := fun r hr =>
    List.mem_range.1 (List.mem_filter.1 hr).1
  have hreps_getD_mem : ∀ {i : ℕ}, i < reps.length → reps.getD i 0 ∈ reps := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  have hreps_nodup : reps.Nodup := List.Nodup.filter _ List.nodup_range
  have hreps_min : ∀ {r : ℕ}, r ∈ reps → ∀ s < r, dEquivStatesBool A D s r = false := by
    intro r hr s hs
    have hfilt := (List.mem_filter.1 hr).2
    rw [Bool.not_eq_true', Bool.eq_false_iff] at hfilt
    rw [Bool.eq_false_iff]
    intro heq
    apply hfilt
    rw [List.any_eq_true]
    exact ⟨s, List.mem_range.2 (lt_trans hs (hreps_lt r hr)), by simp [hs, heq]⟩
  have hreps_distinct : ∀ {i j : ℕ} (hi : i < reps.length) (hj : j < reps.length),
      dEquivStatesBool A D (reps.getD i 0) (reps.getD j 0) = true → i = j := by
    intro i j hi hj heq
    have hri_mem := hreps_getD_mem hi
    have hrj_mem := hreps_getD_mem hj
    have heq_val : reps.getD i 0 = reps.getD j 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hreps_min hrj_mem _ hlt; rw [heq] at this; cases this
      · have hsym' := hsymm (p := ⟨reps.getD i 0, hreps_lt _ hri_mem⟩)
          (q := ⟨reps.getD j 0, hreps_lt _ hrj_mem⟩) heq
        have := hreps_min hri_mem _ hgt; rw [hsym'] at this; cases this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at heq_val
    exact (List.Nodup.getElem_inj_iff hreps_nodup).1 heq_val
  have hex_rep : ∀ q : Fin A.toTS.numStates,
      ∃ i < reps.length, dEquivStatesBool A D (reps.getD i 0) q.1 = true := by
    intro q
    classical
    have hex : ∃ r : ℕ, r < A.toTS.numStates ∧ dEquivStatesBool A D r q.1 = true :=
      ⟨q.1, q.2, hrefl q⟩
    let r₀ := Nat.find hex
    have hr₀ : r₀ < A.toTS.numStates ∧ dEquivStatesBool A D r₀ q.1 = true := Nat.find_spec hex
    have hr₀_in : r₀ ∈ reps := by
      rw [show reps = quotientReps A D from rfl, quotientReps, List.mem_filter, List.mem_range,
        Bool.not_eq_true', Bool.eq_false_iff]
      refine ⟨hr₀.1, fun h => ?_⟩
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨s, hs_lt, hslt, hsr⟩
      have hsq : dEquivStatesBool A D s q.1 = true :=
        htrans (p := ⟨s, hs_lt⟩) (q := ⟨r₀, hr₀.1⟩) (r := q) hsr hr₀.2
      exact Nat.find_min hex hslt ⟨hs_lt, hsq⟩
    obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hr₀_in
    refine ⟨i, hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact hri ▸ hr₀.2
  have hreps_pos : 0 < reps.length := by
    have hApos : 0 < A.toTS.numStates := (FinTS.wellFormed_iff.1 (FinDPA.wellFormed_iff.1 hA).1).1
    obtain ⟨i, hi, _⟩ := hex_rep ⟨0, hApos⟩
    omega
  have hh_spec : ∀ q : Fin A.toTS.numStates,
      h.getD q.1 0 < reps.length ∧
      dEquivStatesBool A D (reps.getD (h.getD q.1 0) 0) q.1 = true := by
    intro q
    obtain ⟨i, hi, hiq⟩ := hex_rep q
    have hfilt : (List.range reps.length).filter
        (fun j => dEquivStatesBool A D (reps.getD j 0) q.1) = [i] := by
      have hmem : ∀ j, j ∈ (List.range reps.length).filter
          (fun j => dEquivStatesBool A D (reps.getD j 0) q.1) ↔ j = i := by
        intro j
        simp only [List.mem_filter, List.mem_range]
        constructor
        · rintro ⟨hj, hjq⟩
          have hri_lt := hreps_lt _ (hreps_getD_mem hi)
          have hrj_lt := hreps_lt _ (hreps_getD_mem hj)
          have hij := htrans (p := ⟨reps.getD j 0, hrj_lt⟩) (q := q)
            (r := ⟨reps.getD i 0, hri_lt⟩) hjq
            (hsymm (p := ⟨reps.getD i 0, hri_lt⟩) (q := q) hiq)
          exact hreps_distinct hj hi hij
        · rintro rfl; exact ⟨hi, hiq⟩
      have hnd := List.Nodup.filter
        (fun j => dEquivStatesBool A D (reps.getD j 0) q.1) (List.nodup_range (n := reps.length))
      cases hL : (List.range reps.length).filter
          (fun j => dEquivStatesBool A D (reps.getD j 0) q.1) with
      | nil => have := (hmem i).2 rfl; rw [hL] at this; exact (List.not_mem_nil this).elim
      | cons a l =>
        have ha : a = i := (hmem a).1 (hL ▸ List.mem_cons_self)
        subst ha
        cases l with
        | nil => rfl
        | cons b l' =>
          have hb : b = a := (hmem b).1 (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hL] at hnd
          exact ((List.nodup_cons.1 hnd).1 (hb ▸ List.mem_cons_self)).elim
    have hval : h.getD q.1 0 = i := by
      simp only [h, quotientHom, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range q.2, Option.map_some, Option.getD_some]
      change ((List.range reps.length).filter
        (fun j => dEquivStatesBool A D (reps.getD j 0) q.1)).headD 0 = i
      rw [hfilt]; rfl
    rw [hval]
    exact ⟨hi, hiq⟩
  have hh_eq_iff : ∀ p q : Fin A.toTS.numStates,
      h.getD p.1 0 = h.getD q.1 0 ↔ dEquivStatesBool A D p.1 q.1 = true := by
    intro p q
    obtain ⟨hp_lt, hp_eq⟩ := hh_spec p
    obtain ⟨hq_lt, hq_eq⟩ := hh_spec q
    have hrp_lt := hreps_lt _ (hreps_getD_mem hp_lt)
    have hrq_lt := hreps_lt _ (hreps_getD_mem hq_lt)
    constructor
    · intro heq
      rw [heq] at hp_eq
      exact htrans (p := p) (q := ⟨reps.getD (h.getD q.1 0) 0, hrq_lt⟩) (r := q)
        (hsymm (p := ⟨reps.getD (h.getD q.1 0) 0, hrq_lt⟩) (q := p) hp_eq) hq_eq
    · intro hpq
      have hrr : dEquivStatesBool A D (reps.getD (h.getD p.1 0) 0)
          (reps.getD (h.getD q.1 0) 0) = true :=
        htrans (p := ⟨reps.getD (h.getD p.1 0) 0, hrp_lt⟩) (q := q)
          (r := ⟨reps.getD (h.getD q.1 0) 0, hrq_lt⟩)
          (htrans (p := ⟨reps.getD (h.getD p.1 0) 0, hrp_lt⟩) (q := p) (r := q) hp_eq hpq)
          (hsymm (p := ⟨reps.getD (h.getD q.1 0) 0, hrq_lt⟩) (q := q) hq_eq)
      exact hreps_distinct hp_lt hq_lt hrr
  have hQ_numSt : QTS.numStates = reps.length := by
    change ((quotientReps A D).map _).length = (quotientReps A D).length
    exact List.length_map _
  have hQ_numSym : A.toTS.numSymbols = QTS.numSymbols := by
    cases hr : quotientReps A D with
    | nil =>
      change 0 < (quotientReps A D).length at hreps_pos
      rw [hr] at hreps_pos; simp at hreps_pos
    | cons x xs =>
      change A.toTS.numSymbols =
        (((quotientReps A D).map fun r =>
          (List.range A.toTS.numSymbols).map fun a => h.getD (A.toTS.step r a) 0).headD []).length
      rw [hr]; simp
  have hQ_wf : QTS.WellFormed := by
    rw [FinTS.wellFormed_iff]
    refine ⟨by omega, ?_, fun row hrow => ?_⟩
    · rw [hQ_numSt]
      exact (hh_spec ⟨A.toTS.start, (FinTS.wellFormed_iff.1 (FinDPA.wellFormed_iff.1 hA).1).2.1⟩).1
    · simp only [QTS, quotientTS, List.mem_map] at hrow
      obtain ⟨r, hr, rfl⟩ := hrow
      refine ⟨by simp [← hQ_numSym], fun y hy => ?_⟩
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      rw [hQ_numSt]
      have hst_lt : A.toTS.step r a < A.toTS.numStates :=
        FinTS.step_lt (FinDPA.wellFormed_iff.1 hA).1 (hreps_lt r hr) ha
      exact (hh_spec ⟨A.toTS.step r a, hst_lt⟩).1
  have hh_wf : FinHomWellFormed A.toTS QTS h := by
    rw [finHomWellFormed_iff]
    refine ⟨hQ_numSym, by simp [h, quotientHom], fun q hq => hQ_numSt.symm ▸ (hh_spec ⟨q, hq⟩).1,
      rfl, fun q hq a ha => ?_, fun i hi => ?_⟩
    · have hi_lt : h.getD q 0 < reps.length := (hh_spec ⟨q, hq⟩).1
      have hstepQ : QTS.step (h.getD q 0) a =
          h.getD (A.toTS.step (reps.getD (h.getD q 0) 0) a) 0 := by
        have houter : ((quotientReps A D).map fun r =>
            (List.range A.toTS.numSymbols).map fun b =>
              (quotientHom A D).getD (A.toTS.step r b) 0).getD (h.getD q 0) [] =
            (List.range A.toTS.numSymbols).map fun b =>
              (quotientHom A D).getD (A.toTS.step ((quotientReps A D)[h.getD q 0]'hi_lt) b) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (i := h.getD q 0) hi_lt]
          rfl
        have hr_eq : reps.getD (h.getD q 0) 0 = (quotientReps A D)[h.getD q 0]'hi_lt := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]; rfl
        change (((quotientReps A D).map fun r =>
          (List.range A.toTS.numSymbols).map fun b =>
            (quotientHom A D).getD (A.toTS.step r b) 0).getD (h.getD q 0) []).getD a 0 = _
        rw [houter, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha,
          Option.map_some, Option.getD_some, ← hr_eq]
      rw [hstepQ]
      have hr_lt : reps.getD (h.getD q 0) 0 < A.toTS.numStates :=
        hreps_lt _ (hreps_getD_mem hi_lt)
      exact (hh_eq_iff (A_dpa.tr ⟨q, hq⟩ ⟨a, ha⟩)
        (A_dpa.tr ⟨reps.getD (h.getD q 0) 0, hr_lt⟩ ⟨a, ha⟩)).2
        (hcongr_step ⟨a, ha⟩ (hsymm (p := ⟨reps.getD (h.getD q 0) 0, hr_lt⟩) (q := ⟨q, hq⟩)
          (hh_spec ⟨q, hq⟩).2))
    · have hi' : i < reps.length := hQ_numSt ▸ hi
      have hr_lt : reps.getD i 0 < A.toTS.numStates := hreps_lt _ (hreps_getD_mem hi')
      refine ⟨reps.getD i 0, hr_lt, ?_⟩
      exact hreps_distinct (hh_spec ⟨reps.getD i 0, hr_lt⟩).1 hi' (hh_spec ⟨reps.getD i 0, hr_lt⟩).2
  refine ⟨hQ_wf, hQ_numSym, hh_wf, fun hQ hsymQ => ?_⟩
  rw [hasInformativeDCongruence_iff]
  let hHom := finHomToDAHom (FinDPA.wellFormed_iff.1 hA).1 hQ h hh_wf hsymQ
  constructor
  · rw [allReachable_iff]
    intro q'
    obtain ⟨q, hqlt, hqeq⟩ := (finHomWellFormed_iff.1 hh_wf).2.2.2.2.2 q'.1 q'.2
    obtain ⟨w, hw⟩ := hword ⟨q, hqlt⟩
    rw [reachableFrom_iff]
    refine ⟨w, ?_⟩
    have hm := hHom.map_mtr (A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).start w
    rw [hHom.apply_start] at hm
    have hw' : (A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).mtr
        (A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).start w = ⟨q, hqlt⟩ := hw
    rw [hw'] at hm
    exact hm.symm.trans (Fin.ext hqeq)
  · intro u v
    have hmu := hHom.map_mtr (A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).start u
    have hmv := hHom.map_mtr (A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).start v
    rw [hHom.apply_start] at hmu hmv
    have hmu' : ((quotientTS A D).toDAOn hQ hsymQ).mtr
        ((quotientTS A D).toDAOn hQ hsymQ).start u =
        hHom ((A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).mtr
          (A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).start u) := hmu.symm
    have hmv' : ((quotientTS A D).toDAOn hQ hsymQ).mtr
        ((quotientTS A D).toDAOn hQ hsymQ).start v =
        hHom ((A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).mtr
          (A.toTS.toDA (FinDPA.wellFormed_iff.1 hA).1).start v) := hmv.symm
    rw [hmu', hmv']
    change (⟨h.getD (A_dpa.toDA.mtr A_dpa.toDA.start u).1 0, _⟩ : Fin QTS.numStates) =
      ⟨h.getD (A_dpa.toDA.mtr A_dpa.toDA.start v).1 0, _⟩ ↔ _
    rw [Fin.ext_iff, hh_eq_iff, dEquivStatesBool_eq_true_iff hA hD hsymD rfl rfl]

end QuotientConstruction

/-! ### Part 4: Polynomial-Time Certificates -/

section QuotientPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_indexIn
    {xs : γ → List ℕ} {x : γ → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun a => indexIn (xs a) (x a)) encIn encNat := by
  have hlen : ComputableInPolyTime (fun a => (xs a).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hxs
  have hfilt : ComputableInPolyTime
      (fun a => (List.range (xs a).length).filter fun i => (xs a).getD i 0 == x a)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (computableInPolyTime_range_binary hlen) ?_
    have hp1 := ComputableInPolyTime.fst encIn encNat
    have hp2 := ComputableInPolyTime.snd encIn encNat
    have hget : ComputableInPolyTime (fun p : γ × ℕ => (xs p.1).getD p.2 0)
        (encPair encIn encNat) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ) (hxs.comp hp1) hp2
    have heq : (fun p : γ × ℕ => (xs p.1).getD p.2 0 == x p.1) =
        fun p => decide ((xs p.1).getD p.2 0 = x p.1) := by
      funext p; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' hget (hx.comp hp1)
  exact (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hfilt

private theorem computableInPolyTime_finTSReach
    {T : γ → FinTS} (hT : ComputableInPolyTime T encIn encFinTS) :
    ComputableInPolyTime (fun x => finTSReach (T x)) encIn (encList encNat) := by
  have hverts := computableInPolyTime_range_binary (computableInPolyTime_finTS_numStates_unary hT)
  have hedge : ComputableInPolyTime
      (fun p : (γ × ℕ) × ℕ => finTSHasEdge (T p.1.1) p.1.2 p.2)
      (encPair (encPair encIn encNat) encNat) encBool := by
    let encP := encPair (encPair encIn encNat) encNat
    have hp1 := ComputableInPolyTime.fst (encPair encIn encNat) encNat
    have hsym := computableInPolyTime_finTS_numSymbols_unary (hT.comp hp1.fst')
    refine ComputableInPolyTime.anyWithInput (computableInPolyTime_range_binary hsym) ?_
    have hq1 := ComputableInPolyTime.fst encP encNat
    have hq2 := ComputableInPolyTime.snd encP encNat
    have hst := computableInPolyTime_finTS_step (hT.comp hq1.fst'.fst') hq1.fst'.snd' hq2
    have heq : (fun q : ((γ × ℕ) × ℕ) × ℕ => (T q.1.1.1).step q.1.1.2 q.2 == q.1.2) =
        fun q => decide ((T q.1.1.1).step q.1.1.2 q.2 = q.1.2) := by
      funext q; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' hst hq1.snd'
  exact computableInPolyTime_reachListFrom hverts hedge (computableInPolyTime_finTS_start hT)

private theorem computableInPolyTime_reachFinTS
    {T : γ → FinTS} (hT : ComputableInPolyTime T encIn encFinTS) :
    ComputableInPolyTime (fun x => reachFinTS (T x)) encIn encFinTS := by
  have hreach := computableInPolyTime_finTSReach hT
  have htable : ComputableInPolyTime
      (fun x => (finTSReach (T x)).map fun q =>
        (List.range (T x).numSymbols).map fun a => indexIn (finTSReach (T x)) ((T x).step q a))
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hreach ?_
    have hp1 := ComputableInPolyTime.fst encIn encNat
    have hsym := computableInPolyTime_finTS_numSymbols_unary (hT.comp hp1)
    refine ComputableInPolyTime.mapWithInput (computableInPolyTime_range_binary hsym) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encIn encNat) encNat
    have hq2 := ComputableInPolyTime.snd (encPair encIn encNat) encNat
    exact computableInPolyTime_indexIn (hreach.comp hq1.fst')
      (computableInPolyTime_finTS_step (hT.comp hq1.fst') hq1.snd' hq2)
  have hstart := computableInPolyTime_indexIn hreach (computableInPolyTime_finTS_start hT)
  exact computableInPolyTime_finTS_mk htable hstart

/-- Polynomial-time certificate for `reachFinDPA`. -/
theorem computableInPolyTime_reachFinDPA
    {A : γ → FinDPA} (hA : ComputableInPolyTime A encIn encFinDPA) :
    ComputableInPolyTime (fun x => reachFinDPA (A x)) encIn encFinDPA := by
  have hTS := computableInPolyTime_finDPA_toTS hA
  have hreach := computableInPolyTime_finTSReach hTS
  have hprio : ComputableInPolyTime
      (fun x => (finTSReach (A x).toTS).map fun q => (A x).prio.getD q 0)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hreach ?_
    exact ComputableInPolyTime.listGetD_binary (0 : ℕ)
      (computableInPolyTime_finDPA_prio (hA.comp (ComputableInPolyTime.fst encIn encNat)))
      (ComputableInPolyTime.snd encIn encNat)
  exact computableInPolyTime_finDPA_mk (computableInPolyTime_reachFinTS hTS) hprio

private theorem computableInPolyTime_tripleHasEdge
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime
      (fun p : (γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        tripleHasEdge (A p.1.1) (D p.1.1) p.1.2 p.2)
      (encPair (encPair encIn (encPair (encPair encNat encNat) encNat))
        (encPair (encPair encNat encNat) encNat)) encBool := by
  let encT := encPair (encPair encNat encNat) encNat
  let encP := encPair (encPair encIn encT) encT
  have hp1 := ComputableInPolyTime.fst (encPair encIn encT) encT
  have hsym := computableInPolyTime_finTS_numSymbols_unary
    (computableInPolyTime_finDPA_toTS (hA.comp hp1.fst'))
  refine ComputableInPolyTime.anyWithInput (computableInPolyTime_range_binary hsym) ?_
  have hq1 := ComputableInPolyTime.fst encP encNat
  have hq2 := ComputableInPolyTime.snd encP encNat
  have hA_TS := computableInPolyTime_finDPA_toTS (hA.comp hq1.fst'.fst')
  have hD_TS := computableInPolyTime_finDPA_toTS (hD.comp hq1.fst'.fst')
  have hs1 := computableInPolyTime_finTS_step hA_TS hq1.fst'.snd'.fst'.fst' hq2
  have hs2 := computableInPolyTime_finTS_step hA_TS hq1.fst'.snd'.fst'.snd' hq2
  have hs3 := computableInPolyTime_finTS_step hD_TS hq1.fst'.snd'.snd' hq2
  have he1 : ComputableInPolyTime
      (fun q : ((γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        (A q.1.1.1).toTS.step q.1.1.2.1.1 q.2 == q.1.2.1.1) (encPair encP encNat) encBool := by
    have heq : (fun q : ((γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        (A q.1.1.1).toTS.step q.1.1.2.1.1 q.2 == q.1.2.1.1) =
        fun q => decide ((A q.1.1.1).toTS.step q.1.1.2.1.1 q.2 = q.1.2.1.1) := by
      funext q; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]; exact ComputableInPolyTime.decide_eq' hs1 hq1.snd'.fst'.fst'
  have he2 : ComputableInPolyTime
      (fun q : ((γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        (A q.1.1.1).toTS.step q.1.1.2.1.2 q.2 == q.1.2.1.2) (encPair encP encNat) encBool := by
    have heq : (fun q : ((γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        (A q.1.1.1).toTS.step q.1.1.2.1.2 q.2 == q.1.2.1.2) =
        fun q => decide ((A q.1.1.1).toTS.step q.1.1.2.1.2 q.2 = q.1.2.1.2) := by
      funext q; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]; exact ComputableInPolyTime.decide_eq' hs2 hq1.snd'.fst'.snd'
  have he3 : ComputableInPolyTime
      (fun q : ((γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        (D q.1.1.1).toTS.step q.1.1.2.2 q.2 == q.1.2.2) (encPair encP encNat) encBool := by
    have heq : (fun q : ((γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ)) × ℕ =>
        (D q.1.1.1).toTS.step q.1.1.2.2 q.2 == q.1.2.2) =
        fun q => decide ((D q.1.1.1).toTS.step q.1.1.2.2 q.2 = q.1.2.2) := by
      funext q; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]; exact ComputableInPolyTime.decide_eq' hs3 hq1.snd'.snd'
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (he1.prod he2)).prod he3)

private theorem computableInPolyTime_tripleReachFrom
    {A D : γ → FinDPA} {p q : γ → ℕ}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA)
    (hp : ComputableInPolyTime p encIn encNat)
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun x => tripleReachFrom (A x) (D x) (p x) (q x))
      encIn (encList (encPair (encPair encNat encNat) encNat)) := by
  have hrA := computableInPolyTime_range_binary
    (computableInPolyTime_finTS_numStates_unary (computableInPolyTime_finDPA_toTS hA))
  have hrD := computableInPolyTime_range_binary
    (computableInPolyTime_finTS_numStates_unary (computableInPolyTime_finDPA_toTS hD))
  have hverts : ComputableInPolyTime (fun x => tripleVerts (A x) (D x))
      encIn (encList (encPair (encPair encNat encNat) encNat)) :=
    computableInPolyTime_cartesian (computableInPolyTime_cartesian hrA hrA) hrD
  have hstart : ComputableInPolyTime (fun x => ((p x, q x), (D x).toTS.start))
      encIn (encPair (encPair encNat encNat) encNat) :=
    (hp.prod hq).prod (computableInPolyTime_finTS_start (computableInPolyTime_finDPA_toTS hD))
  exact computableInPolyTime_reachListFrom hverts (computableInPolyTime_tripleHasEdge hA hD) hstart

private theorem computableInPolyTime_msccCheckPred
    {δ : Type} {encδ : δ ↪ List Bool}
    {A D : δ → FinDPA} {m : δ → List ((ℕ × ℕ) × ℕ)} {ijk u : δ → (ℕ × ℕ) × ℕ}
    (hA : ComputableInPolyTime A encδ encFinDPA)
    (hD : ComputableInPolyTime D encδ encFinDPA)
    (hm : ComputableInPolyTime m encδ (encList (encPair (encPair encNat encNat) encNat)))
    (hijk : ComputableInPolyTime ijk encδ (encPair (encPair encNat encNat) encNat))
    (hu : ComputableInPolyTime u encδ (encPair (encPair encNat encNat) encNat)) :
    ComputableInPolyTime
      (fun x =>
        (m x).contains (u x) &&
          ((m x).any fun v => (A x).prio.getD v.1.1 0 == (ijk x).1.1) &&
          ((m x).any fun v => (A x).prio.getD v.1.2 0 == (ijk x).1.2) &&
          ((m x).any fun v => (D x).prio.getD v.2 0 == (ijk x).2))
      encδ encBool := by
  let encT := encPair (encPair encNat encNat) encNat
  have hcu := ComputableInPolyTime.contains hm hu
  have hci : ComputableInPolyTime
      (fun x => (m x).any fun v => (A x).prio.getD v.1.1 0 == (ijk x).1.1) encδ encBool := by
    refine ComputableInPolyTime.anyWithInput hm ?_
    have h1 := ComputableInPolyTime.fst encδ encT
    have h2 := ComputableInPolyTime.snd encδ encT
    have hAv : ComputableInPolyTime (fun r : δ × ((ℕ × ℕ) × ℕ) => (A r.1).prio.getD r.2.1.1 0)
        (encPair encδ encT) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hA.comp h1)) h2.fst'.fst'
    have heq : (fun r : δ × ((ℕ × ℕ) × ℕ) => (A r.1).prio.getD r.2.1.1 0 == (ijk r.1).1.1) =
        fun r => decide ((A r.1).prio.getD r.2.1.1 0 = (ijk r.1).1.1) := by
      funext r; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' hAv (hijk.fst'.fst'.comp h1)
  have hcj : ComputableInPolyTime
      (fun x => (m x).any fun v => (A x).prio.getD v.1.2 0 == (ijk x).1.2) encδ encBool := by
    refine ComputableInPolyTime.anyWithInput hm ?_
    have h1 := ComputableInPolyTime.fst encδ encT
    have h2 := ComputableInPolyTime.snd encδ encT
    have hAv : ComputableInPolyTime (fun r : δ × ((ℕ × ℕ) × ℕ) => (A r.1).prio.getD r.2.1.2 0)
        (encPair encδ encT) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hA.comp h1)) h2.fst'.snd'
    have heq : (fun r : δ × ((ℕ × ℕ) × ℕ) => (A r.1).prio.getD r.2.1.2 0 == (ijk r.1).1.2) =
        fun r => decide ((A r.1).prio.getD r.2.1.2 0 = (ijk r.1).1.2) := by
      funext r; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' hAv (hijk.fst'.snd'.comp h1)
  have hck : ComputableInPolyTime
      (fun x => (m x).any fun v => (D x).prio.getD v.2 0 == (ijk x).2) encδ encBool := by
    refine ComputableInPolyTime.anyWithInput hm ?_
    have h1 := ComputableInPolyTime.fst encδ encT
    have h2 := ComputableInPolyTime.snd encδ encT
    have hDv : ComputableInPolyTime (fun r : δ × ((ℕ × ℕ) × ℕ) => (D r.1).prio.getD r.2.2 0)
        (encPair encδ encT) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hD.comp h1)) h2.snd'
    have heq : (fun r : δ × ((ℕ × ℕ) × ℕ) => (D r.1).prio.getD r.2.2 0 == (ijk r.1).2) =
        fun r => decide ((D r.1).prio.getD r.2.2 0 = (ijk r.1).2) := by
      funext r; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    rw [heq]
    exact ComputableInPolyTime.decide_eq' hDv (hijk.snd'.comp h1)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hcu.prod hci)).prod hcj)).prod hck)

private theorem computableInPolyTime_tripleMsccCheck
    {A D : γ → FinDPA} {p q : γ → ℕ}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA)
    (hp : ComputableInPolyTime p encIn encNat)
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime
      (fun z : γ × ((ℕ × ℕ) × ℕ) =>
        (tripleSubVerts (A z.1) (D z.1) (p z.1) (q z.1) z.2.1.1 z.2.1.2 z.2.2).any fun u =>
          let m := msccOf (tripleSubVerts (A z.1) (D z.1) (p z.1) (q z.1)
            z.2.1.1 z.2.1.2 z.2.2) (tripleHasEdge (A z.1) (D z.1)) u
          m.contains u &&
            (m.any fun v => (A z.1).prio.getD v.1.1 0 == z.2.1.1) &&
            (m.any fun v => (A z.1).prio.getD v.1.2 0 == z.2.1.2) &&
            (m.any fun v => (D z.1).prio.getD v.2 0 == z.2.2))
      (encPair encIn (encPair (encPair encNat encNat) encNat)) encBool := by
  let encT := encPair (encPair encNat encNat) encNat
  let enc1 := encPair encIn encT
  have h1_x := ComputableInPolyTime.fst encIn encT
  have h1_ijk := ComputableInPolyTime.snd encIn encT
  have hreach := computableInPolyTime_tripleReachFrom hA hD hp hq
  have hsub : ComputableInPolyTime
      (fun z : γ × ((ℕ × ℕ) × ℕ) =>
        tripleSubVerts (A z.1) (D z.1) (p z.1) (q z.1) z.2.1.1 z.2.1.2 z.2.2)
      enc1 (encList encT) := by
    refine ComputableInPolyTime.filterWithInput (hreach.comp h1_x) ?_
    have h2_z := ComputableInPolyTime.fst enc1 encT
    have h2_u := ComputableInPolyTime.snd enc1 encT
    have h2_x := h1_x.comp h2_z
    have hA1 : ComputableInPolyTime
        (fun w : (γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => (A w.1.1).prio.getD w.2.1.1 0)
        (encPair enc1 encT) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hA.comp h2_x)) h2_u.fst'.fst'
    have hA2 : ComputableInPolyTime
        (fun w : (γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => (A w.1.1).prio.getD w.2.1.2 0)
        (encPair enc1 encT) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hA.comp h2_x)) h2_u.fst'.snd'
    have hD3 : ComputableInPolyTime
        (fun w : (γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => (D w.1.1).prio.getD w.2.2 0)
        (encPair enc1 encT) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ)
        (computableInPolyTime_finDPA_prio (hD.comp h2_x)) h2_u.snd'
    have hc1 := computableInPolyTime_binary_le hA1 (h1_ijk.fst'.fst'.comp h2_z)
    have hc2 := computableInPolyTime_binary_le hA2 (h1_ijk.fst'.snd'.comp h2_z)
    have hc3 := computableInPolyTime_binary_le hD3 (h1_ijk.snd'.comp h2_z)
    exact ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp (hc1.prod hc2)).prod hc3)
  refine ComputableInPolyTime.anyWithInput hsub ?_
  let enc2 := encPair enc1 encT
  have h2_z := ComputableInPolyTime.fst enc1 encT
  have h2_u := ComputableInPolyTime.snd enc1 encT
  have h2_x := h1_x.comp h2_z
  have hmscc : ComputableInPolyTime
      (fun w : (γ × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
        msccOf (tripleSubVerts (A w.1.1) (D w.1.1) (p w.1.1) (q w.1.1)
          w.1.2.1.1 w.1.2.1.2 w.1.2.2)
          (tripleHasEdge (A w.1.1) (D w.1.1)) w.2)
      enc2 (encList encT) :=
    computableInPolyTime_msccOf (hsub.comp h2_z)
      (computableInPolyTime_tripleHasEdge (hA.comp h2_x) (hD.comp h2_x)) h2_u
  exact computableInPolyTime_msccCheckPred
    (hA.comp h2_x) (hD.comp h2_x) hmscc (h1_ijk.comp h2_z) h2_u

/-- Polynomial-time certificate for `dEquivStatesBool` (`thm:decide-IRCD`, Step 1). -/
theorem computableInPolyTime_dEquivStatesBool
    {A D : γ → FinDPA} {p q : γ → ℕ}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA)
    (hp : ComputableInPolyTime p encIn encNat)
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun x => dEquivStatesBool (A x) (D x) (p x) (q x)) encIn encBool := by
  apply ComputableInPolyTime.bool_not.comp
  let encT := encPair (encPair encNat encNat) encNat
  have hij : ComputableInPolyTime
      (fun x => (listCartesian (A x).prio (A x).prio).filter fun ij =>
        ij.1.testBit 0 != ij.2.testBit 0)
      encIn (encList (encPair encNat encNat)) := by
    have hcart : ComputableInPolyTime (fun x => listCartesian (A x).prio (A x).prio)
        encIn (encList (encPair encNat encNat)) :=
      computableInPolyTime_cartesian
        (computableInPolyTime_finDPA_prio hA) (computableInPolyTime_finDPA_prio hA)
    refine ComputableInPolyTime.filterWithInput hcart ?_
    have hs := ComputableInPolyTime.snd encIn (encPair encNat encNat)
    have hb1 := computableInPolyTime_isOdd_binary hs.fst'
    have hb2 := computableInPolyTime_isOdd_binary hs.snd'
    have heq : (fun z : γ × (ℕ × ℕ) => z.2.1.testBit 0 != z.2.2.testBit 0) =
        fun z => !(decide (z.2.1.testBit 0 = z.2.2.testBit 0)) := by
      funext z; cases z.2.1.testBit 0 <;> cases z.2.2.testBit 0 <;> rfl
    rw [heq]
    exact ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hb1 hb2)
  have hk : ComputableInPolyTime
      (fun x => (D x).prio.filter fun k => k.testBit 0) encIn (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (computableInPolyTime_finDPA_prio hD) ?_
    exact computableInPolyTime_isOdd_binary (ComputableInPolyTime.snd encIn encNat)
  have hijk : ComputableInPolyTime
      (fun x => listCartesian
        ((listCartesian (A x).prio (A x).prio).filter fun ij => ij.1.testBit 0 != ij.2.testBit 0)
        ((D x).prio.filter fun k => k.testBit 0))
      encIn (encList encT) :=
    computableInPolyTime_cartesian hij hk
  exact ComputableInPolyTime.anyWithInput hijk (computableInPolyTime_tripleMsccCheck hA hD hp hq)

/-- Polynomial-time certificate for `quotientReps`. -/
theorem computableInPolyTime_quotientReps
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime (fun x => quotientReps (A x) (D x)) encIn (encList encNat) := by
  have hr := computableInPolyTime_range_binary
    (computableInPolyTime_finTS_numStates_unary (computableInPolyTime_finDPA_toTS hA))
  refine ComputableInPolyTime.filterWithInput hr ?_
  apply ComputableInPolyTime.bool_not.comp
  have hp1 := ComputableInPolyTime.fst encIn encNat
  refine ComputableInPolyTime.anyWithInput (hr.comp hp1) ?_
  have hq1 := ComputableInPolyTime.fst (encPair encIn encNat) encNat
  have hq2 := ComputableInPolyTime.snd (encPair encIn encNat) encNat
  have hlt : ComputableInPolyTime (fun z : (γ × ℕ) × ℕ => decide (z.2 < z.1.2))
      (encPair (encPair encIn encNat) encNat) encBool := by
    have heq : (fun z : (γ × ℕ) × ℕ => decide (z.2 < z.1.2)) =
        fun z => !(decide (z.1.2 ≤ z.2)) := by
      funext z; rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        decide_eq_true_eq, decide_eq_true_eq]; omega
    rw [heq]
    exact ComputableInPolyTime.bool_not.comp (computableInPolyTime_binary_le hq1.snd' hq2)
  have heqv := computableInPolyTime_dEquivStatesBool
    (hA.comp hq1.fst') (hD.comp hq1.fst') hq2 hq1.snd'
  exact ComputableInPolyTime.bool_and.comp (hlt.prod heqv)

/-- Polynomial-time certificate for `quotientHom`. -/
theorem computableInPolyTime_quotientHom
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime (fun x => quotientHom (A x) (D x)) encIn (encList encNat) := by
  have hreps := computableInPolyTime_quotientReps hA hD
  have hr := computableInPolyTime_range_binary
    (computableInPolyTime_finTS_numStates_unary (computableInPolyTime_finDPA_toTS hA))
  refine ComputableInPolyTime.mapWithInput hr ?_
  have hp1 := ComputableInPolyTime.fst encIn encNat
  have hreps_len := (ComputableInPolyTime.length_list encNat).comp (hreps.comp hp1)
  have hfilt : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (List.range (quotientReps (A p.1) (D p.1)).length).filter fun i =>
          dEquivStatesBool (A p.1) (D p.1) ((quotientReps (A p.1) (D p.1)).getD i 0) p.2)
      (encPair encIn encNat) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput (computableInPolyTime_range_binary hreps_len) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encIn encNat) encNat
    have hq2 := ComputableInPolyTime.snd (encPair encIn encNat) encNat
    have hri : ComputableInPolyTime
        (fun z : (γ × ℕ) × ℕ => (quotientReps (A z.1.1) (D z.1.1)).getD z.2 0)
        (encPair (encPair encIn encNat) encNat) encNat :=
      ComputableInPolyTime.listGetD_binary (0 : ℕ) (hreps.comp hq1.fst') hq2
    exact computableInPolyTime_dEquivStatesBool
      (hA.comp hq1.fst') (hD.comp hq1.fst') hri hq1.snd'
  exact (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hfilt

/-- Polynomial-time certificate for `quotientTS`. -/
theorem computableInPolyTime_quotientTS
    {A D : γ → FinDPA}
    (hA : ComputableInPolyTime A encIn encFinDPA)
    (hD : ComputableInPolyTime D encIn encFinDPA) :
    ComputableInPolyTime (fun x => quotientTS (A x) (D x)) encIn encFinTS := by
  have hreps := computableInPolyTime_quotientReps hA hD
  have hhom := computableInPolyTime_quotientHom hA hD
  have hATS := computableInPolyTime_finDPA_toTS hA
  have htable : ComputableInPolyTime
      (fun x => (quotientReps (A x) (D x)).map fun r =>
        (List.range (A x).toTS.numSymbols).map fun a =>
          (quotientHom (A x) (D x)).getD ((A x).toTS.step r a) 0)
      encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput hreps ?_
    have hp1 := ComputableInPolyTime.fst encIn encNat
    have hsym := computableInPolyTime_finTS_numSymbols_unary (hATS.comp hp1)
    refine ComputableInPolyTime.mapWithInput (computableInPolyTime_range_binary hsym) ?_
    have hq1 := ComputableInPolyTime.fst (encPair encIn encNat) encNat
    have hq2 := ComputableInPolyTime.snd (encPair encIn encNat) encNat
    have hst := computableInPolyTime_finTS_step (hATS.comp hq1.fst') hq1.snd' hq2
    exact ComputableInPolyTime.listGetD_binary (0 : ℕ) (hhom.comp hq1.fst') hst
  have hstart : ComputableInPolyTime
      (fun x => (quotientHom (A x) (D x)).getD (A x).toTS.start 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary (0 : ℕ) hhom (computableInPolyTime_finTS_start hATS)
  exact computableInPolyTime_finTS_mk htable hstart

end QuotientPolyTime

end Papers.arxiv_2211_08787
