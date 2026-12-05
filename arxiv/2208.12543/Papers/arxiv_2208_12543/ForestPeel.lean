module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
public import Papers.arxiv_2208_12543.GraphParams
public import Papers.arxiv_2208_12543.VertexCoverW3
import Papers.arxiv_2208_12543.WSATNNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Polynomial-Time Forest Peeling & 3-Approximation for Feedback Vertex Set

To formalize the `W[P]`-membership of `BinCSP` parameterized by the feedback vertex number
(`Lemma lem:fvsmem` / `Theorem thm:fvs` of `arXiv:2208.12543`) unconditionally, this module
provides two polynomial-time graph primitives:

1. **Forest peeling and bottom-up forest ordering (`peelForest`, `peelCore`, `forestOrder`,
   `isAcyclicB`)**: Iteratively peels degree-`≤ 1` vertices from an induced subgraph `G[S]`.
   `isAcyclicB G S = true` iff `G[S]` is acyclic (`isAcyclicB_eq_true_iff`), and when acyclic,
   `forestOrder G S` enumerates all vertices of `S` in bottom-up topological order paired with
   their unique later neighbor (or themselves if a root).
2. **Polynomial-time 3-approximation for Feedback Vertex Set (`approxFVS`)**: An integer-weight
   Local Ratio algorithm combined with reverse-delete, proved via the elementary graph-theoretic
   inequality `∑_{v ∈ F} (d_H(v) - 1) ≤ 3 * ∑_{v ∈ F*} (d_H(v) - 1)` for graphs with minimum
   degree `≥ 2` and minimal FVS `F`.
-/

namespace Papers.arxiv_2208_12543

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Part 1: Forest Peeling & Acyclicity Testing -/

/-- Neighbors of `v` inside vertex list `S`. -/
@[expose] def nbrsIn (G : Cslib.Complexity.Graph) (S : List ℕ) (v : ℕ) : List ℕ :=
  S.filter fun u => isAdjB G u v

/-- Degree of `v` inside vertex list `S`. -/
@[expose] def degIn (G : Cslib.Complexity.Graph) (S : List ℕ) (v : ℕ) : ℕ :=
  (nbrsIn G S v).length

/-- Single step of degree-`≤ 1` peeling: if some `v ∈ rem` has `degIn G rem v ≤ 1`, remove `v`
and append `(v, unique_neighbor_or_v)` to the bottom-up elimination order `ord`. -/
@[expose] def peelStep (G : Cslib.Complexity.Graph)
    (st : List ℕ × List (ℕ × ℕ)) : List ℕ × List (ℕ × ℕ) :=
  match st.1.find? (fun v => decide (degIn G st.1 v ≤ 1)) with
  | none => st
  | some v =>
    let p := (nbrsIn G st.1 v).headD v
    (st.1.filter (· != v), st.2 ++ [(v, p)])

theorem peelStep_eq (G : Cslib.Complexity.Graph) (st : List ℕ × List (ℕ × ℕ)) :
    peelStep G st = (
  match st.1.find? (fun v => decide (degIn G st.1 v ≤ 1)) with
  | none => st
  | some v =>
    let p := (nbrsIn G st.1 v).headD v
    (st.1.filter (· != v), st.2 ++ [(v, p)])
    ) := rfl

/-- Iterate `peelStep G` `S.length` times starting from `(S, [])`. -/
@[expose] def peelForest (G : Cslib.Complexity.Graph) (S : List ℕ) :
    List ℕ × List (ℕ × ℕ) :=
  (peelStep G)^[S.length] (S, [])

/-- The 2-core remaining after peeling all degree-`≤ 1` vertices from `S`. -/
@[expose] def peelCore (G : Cslib.Complexity.Graph) (S : List ℕ) : List ℕ :=
  (peelForest G S).1

/-- Bottom-up elimination order `(v, parent_or_self)` produced by peeling `S`. -/
@[expose] def forestOrder (G : Cslib.Complexity.Graph) (S : List ℕ) : List (ℕ × ℕ) :=
  (peelForest G S).2

/-- Boolean test for whether `G[S]` is acyclic (its 2-core is empty). -/
@[expose] def isAcyclicB (G : Cslib.Complexity.Graph) (S : List ℕ) : Bool :=
  (peelCore G S).isEmpty

/-! #### Basic invariants of `peelStep` and `peelForest` -/

theorem mem_nbrsIn_iff {G : Cslib.Complexity.Graph} {S : List ℕ} {u v : ℕ} :
    u ∈ nbrsIn G S v ↔ u ∈ S ∧ G.toSimpleGraph.Adj u v := by
  simp only [nbrsIn, List.mem_filter, isAdjB_eq_true_iff]

theorem degIn_eq_card_neighborFinset {G : Cslib.Complexity.Graph} {S : List ℕ}
    (hS : S.Nodup) {v : ℕ} (hv : v ∈ S)
    [Fintype ((G.toSimpleGraph.induce {x | x ∈ S}).neighborSet ⟨v, hv⟩)] :
    degIn G S v = (G.toSimpleGraph.induce {x | x ∈ S}).degree ⟨v, hv⟩ := by
  classical
  have hnd : (nbrsIn G S v).Nodup := hS.filter _
  rw [degIn, ← List.toFinset_card_of_nodup hnd, SimpleGraph.degree]
  refine Finset.card_bij (fun u hu => ⟨u, (mem_nbrsIn_iff.1 (List.mem_toFinset.1 hu)).1⟩)
    ?_ ?_ ?_
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    exact (mem_nbrsIn_iff.1 (List.mem_toFinset.1 hu)).2.symm
  · intro a _ b _ hab
    exact congrArg Subtype.val hab
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w.1, List.mem_toFinset.2 (mem_nbrsIn_iff.2 ⟨w.2, hw.symm⟩), Subtype.eta w _⟩

private theorem peelStep_inv {G : Cslib.Complexity.Graph} {S : List ℕ} (_hS : S.Nodup)
    (rem : List ℕ) (ord : List (ℕ × ℕ))
    (_hsub : List.Sublist rem S)
    (hdisj : ∀ u, u ∈ rem → u ∉ ord.map Prod.fst)
    (hnd_ord : (ord.map Prod.fst).Nodup)
    (hpart : ∀ v, v ∈ S ↔ v ∈ rem ∨ v ∈ ord.map Prod.fst)
    (hord_prop : ∀ (i : ℕ) (hi : i < ord.length),
      let v := ord[i].1
      let p := ord[i].2
      (p = v → ∀ w, w ∈ rem ∨ (∃ j, ∃ hj : j < ord.length, i < j ∧ ord[j].1 = w) →
        ¬ G.toSimpleGraph.Adj v w) ∧
      (p ≠ v → G.toSimpleGraph.Adj v p ∧
        (p ∈ rem ∨ ∃ j, ∃ hj : j < ord.length, i < j ∧ ord[j].1 = p) ∧
        ∀ w, w ∈ rem ∨ (∃ j, ∃ hj : j < ord.length, i < j ∧ ord[j].1 = w) →
          G.toSimpleGraph.Adj v w → w = p)) :
    let st' := peelStep G (rem, ord)
    List.Sublist st'.1 rem ∧
    (∀ u, u ∈ st'.1 → u ∉ st'.2.map Prod.fst) ∧
    (st'.2.map Prod.fst).Nodup ∧
    (∀ v, v ∈ S ↔ v ∈ st'.1 ∨ v ∈ st'.2.map Prod.fst) ∧
    (∀ (i : ℕ) (hi : i < st'.2.length),
      let v := st'.2[i].1
      let p := st'.2[i].2
      (p = v → ∀ w, w ∈ st'.1 ∨ (∃ j, ∃ hj : j < st'.2.length, i < j ∧ st'.2[j].1 = w) →
        ¬ G.toSimpleGraph.Adj v w) ∧
      (p ≠ v → G.toSimpleGraph.Adj v p ∧
        (p ∈ st'.1 ∨ ∃ j, ∃ hj : j < st'.2.length, i < j ∧ st'.2[j].1 = p) ∧
        ∀ w, w ∈ st'.1 ∨ (∃ j, ∃ hj : j < st'.2.length, i < j ∧ st'.2[j].1 = w) →
          G.toSimpleGraph.Adj v w → w = p)) ∧
    ((st'.1.length < rem.length) ∨
      (st'.1 = rem ∧ st'.2 = ord ∧ ∀ v ∈ rem, 2 ≤ degIn G rem v)) := by
  dsimp only [peelStep]
  cases hf : rem.find? (fun v => decide (degIn G rem v ≤ 1)) with
  | none =>
    refine ⟨List.Sublist.refl _, hdisj, hnd_ord, hpart, hord_prop, Or.inr ⟨rfl, rfl, ?_⟩⟩
    intro v hv
    have hfalse := List.find?_eq_none.1 hf v hv
    simp only [decide_eq_true_eq] at hfalse
    omega
  | some v =>
    have hv_mem : v ∈ rem := List.mem_of_find?_eq_some hf
    have hv_deg : degIn G rem v ≤ 1 :=
      of_decide_eq_true (List.find?_some (p := fun v => decide (degIn G rem v ≤ 1)) hf)
    set p := (nbrsIn G rem v).headD v
    set rem' := rem.filter (· != v)
    set ord' := ord ++ [(v, p)]
    have hrem'_sub : List.Sublist rem' rem := List.filter_sublist
    have hrem'_len : rem'.length < rem.length := by
      have h1 : (rem.filter (· != v)).length + (rem.filter fun x => !(x != v)).length =
          rem.length := by
        clear * -
        induction rem with
        | nil => rfl
        | cons a t ih => cases hp : (a != v) <;> simp [hp] <;> omega
      change rem'.length + (rem.filter fun x => !(x != v)).length = rem.length at h1
      have h2 : v ∈ rem.filter fun x => !(x != v) := by simp [hv_mem]
      have h3 := List.length_pos_of_mem h2
      omega
    have hdisj' : ∀ u, u ∈ rem' → u ∉ ord'.map Prod.fst := by
      intro u hu huo
      rw [List.mem_filter, bne_iff_ne] at hu
      simp only [ord', List.map_append, List.map_singleton, List.mem_append,
        List.mem_singleton] at huo
      rcases huo with huo | rfl
      · exact hdisj u hu.1 huo
      · exact hu.2 rfl
    have hnd_ord' : (ord'.map Prod.fst).Nodup := by
      simp only [ord', List.map_append, List.map_singleton, List.nodup_append, List.nodup_singleton,
        List.mem_singleton, true_and]
      refine ⟨hnd_ord, fun a ha b hb => ?_⟩
      rw [hb]
      exact fun heq => hdisj v hv_mem (heq ▸ ha)
    have hpart' : ∀ w, w ∈ S ↔ w ∈ rem' ∨ w ∈ ord'.map Prod.fst := by
      intro w
      rw [hpart w]
      simp only [rem', ord', List.mem_filter, bne_iff_ne, List.map_append, List.map_singleton,
        List.mem_append, List.mem_singleton]
      by_cases hwv : w = v
      · subst hwv; simp [hv_mem]
      · simp [hwv]
    have hfuture : ∀ (i : ℕ) (w : ℕ), i < ord.length →
        ((w ∈ rem' ∨ ∃ j, ∃ hj : j < ord'.length, i < j ∧ ord'[j].1 = w) ↔
         (w ∈ rem ∨ ∃ j, ∃ hj : j < ord.length, i < j ∧ ord[j].1 = w)) := by
      intro i w hi
      constructor
      · rintro (hw | ⟨j, hj, hij, hjw⟩)
        · exact Or.inl (List.mem_filter.1 hw).1
        · by_cases hj' : j < ord.length
          · right
            refine ⟨j, hj', hij, ?_⟩
            simpa [ord', List.getElem_append_left hj'] using hjw
          · have hjeq : j = ord.length := by simp [ord'] at hj; omega
            subst hjeq
            left
            have : ord'[ord.length].1 = v := by simp [ord']
            rw [← hjw, this]; exact hv_mem
      · rintro (hw | ⟨j, hj, hij, hjw⟩)
        · by_cases hwv : w = v
          · subst hwv
            right
            refine ⟨ord.length, by simp [ord'], hi, by simp [ord']⟩
          · left
            exact List.mem_filter.2 ⟨hw, bne_iff_ne.2 hwv⟩
        · right
          refine ⟨j, by simp [ord']; omega, hij, ?_⟩
          simpa [ord', List.getElem_append_left hj] using hjw
    have hord_prop' : ∀ (i : ℕ) (hi : i < ord'.length),
        let u := ord'[i].1
        let q := ord'[i].2
        (q = u → ∀ w, w ∈ rem' ∨ (∃ j, ∃ hj : j < ord'.length, i < j ∧ ord'[j].1 = w) →
          ¬ G.toSimpleGraph.Adj u w) ∧
        (q ≠ u → G.toSimpleGraph.Adj u q ∧
          (q ∈ rem' ∨ ∃ j, ∃ hj : j < ord'.length, i < j ∧ ord'[j].1 = q) ∧
          ∀ w, w ∈ rem' ∨ (∃ j, ∃ hj : j < ord'.length, i < j ∧ ord'[j].1 = w) →
            G.toSimpleGraph.Adj u w → w = q) := by
      intro i hi
      by_cases hi' : i < ord.length
      · have helem : ord'[i] = ord[i] := List.getElem_append_left hi'
        simp only [helem]
        obtain ⟨h1, h2⟩ := hord_prop i hi'
        refine ⟨fun hq w hw => h1 hq w ((hfuture i w hi').1 hw), fun hq => ?_⟩
        obtain ⟨hadj, hqfut, huniq⟩ := h2 hq
        exact ⟨hadj, (hfuture i ord[i].2 hi').2 hqfut,
          fun w hw haw => huniq w ((hfuture i w hi').1 hw) haw⟩
      · have hieq : i = ord.length := by simp [ord'] at hi; omega
        subst hieq
        have helem : ord'[ord.length] = (v, p) := by simp [ord']
        simp only [helem]
        have hno_later : ∀ w, (w ∈ rem' ∨ ∃ j, ∃ hj : j < ord'.length,
            ord.length < j ∧ ord'[j].1 = w) → w ∈ rem' := by
          intro w hw
          rcases hw with hw | ⟨j, hj, hlt, _⟩
          · exact hw
          · simp [ord'] at hj; omega
        cases hnbrs : nbrsIn G rem v with
        | nil =>
          have hpv : p = v := by simp [p, hnbrs]
          refine ⟨fun _ w hw hadj => ?_, fun hne => (hne hpv).elim⟩
          have hw' := (List.mem_filter.1 (hno_later w hw)).1
          have hmem : w ∈ nbrsIn G rem v := mem_nbrsIn_iff.2 ⟨hw', hadj.symm⟩
          rw [hnbrs] at hmem
          exact List.not_mem_nil hmem
        | cons a t =>
          have ht_nil : t = [] := by
            have hlen : (a :: t).length ≤ 1 := hnbrs ▸ hv_deg
            simpa using hlen
          subst ht_nil
          have hpa : p = a := by simp [p, hnbrs]
          have ha_mem : a ∈ nbrsIn G rem v := by rw [hnbrs]; simp
          obtain ⟨ha_rem, ha_adj⟩ := mem_nbrsIn_iff.1 ha_mem
          have ha_ne : a ≠ v := ha_adj.ne
          refine ⟨fun heq => (ha_ne (hpa ▸ heq)).elim, fun _ => ?_⟩
          refine ⟨hpa ▸ ha_adj.symm, Or.inl (List.mem_filter.2 ⟨hpa ▸ ha_rem,
            bne_iff_ne.2 (hpa ▸ ha_ne)⟩), fun w hw hadj => ?_⟩
          have hw' := (List.mem_filter.1 (hno_later w hw)).1
          have hmem : w ∈ nbrsIn G rem v := mem_nbrsIn_iff.2 ⟨hw', hadj.symm⟩
          rw [hnbrs, List.mem_singleton] at hmem
          exact hmem.trans hpa.symm
    exact ⟨hrem'_sub, hdisj', hnd_ord', hpart', hord_prop', Or.inl hrem'_len⟩

/-- Invariant of iterating `peelStep G` `k` times from `(S, [])`. -/
theorem peelStep_iter_inv {G : Cslib.Complexity.Graph} {S : List ℕ} (hS : S.Nodup) :
    ∀ k, let st := (peelStep G)^[k] (S, [])
      List.Sublist st.1 S ∧
      (∀ u, u ∈ st.1 → u ∉ st.2.map Prod.fst) ∧
      (st.2.map Prod.fst).Nodup ∧
      (∀ v, v ∈ S ↔ v ∈ st.1 ∨ v ∈ st.2.map Prod.fst) ∧
      (∀ (i : ℕ) (hi : i < st.2.length),
        let v := st.2[i].1
        let p := st.2[i].2
        (p = v → ∀ w, w ∈ st.1 ∨ (∃ j, ∃ hj : j < st.2.length, i < j ∧ st.2[j].1 = w) →
          ¬ G.toSimpleGraph.Adj v w) ∧
        (p ≠ v → G.toSimpleGraph.Adj v p ∧
          (p ∈ st.1 ∨ ∃ j, ∃ hj : j < st.2.length, i < j ∧ st.2[j].1 = p) ∧
          ∀ w, w ∈ st.1 ∨ (∃ j, ∃ hj : j < st.2.length, i < j ∧ st.2[j].1 = w) →
            G.toSimpleGraph.Adj v w → w = p)) ∧
      (st.1.length + k ≤ S.length ∨ ∀ v ∈ st.1, 2 ≤ degIn G st.1 v) := by
  intro k
  induction k with
  | zero =>
    refine ⟨List.Sublist.refl _, by simp, by simp, by simp, fun i hi => by simp at hi,
      Or.inl (by simp)⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hsub, hdisj, hnd, hpart, hprop, hprog⟩ := ih
    obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6⟩ := peelStep_inv hS _ _ hsub hdisj hnd hpart hprop
    refine ⟨hs1.trans hsub, hs2, hs3, hs4, hs5, ?_⟩
    rcases hs6 with hlt | ⟨heq1, _, hdeg⟩
    · rcases hprog with hlen | hdeg
      · have hlt' : (peelStep G ((peelStep G)^[k] (S, []))).1.length <
            ((peelStep G)^[k] (S, [])).1.length := hlt
        exact Or.inl (by omega)
      · exact Or.inr (by
          intro v hv
          have hcontr : (peelStep G ((peelStep G)^[k] (S, []))).1.length <
              ((peelStep G)^[k] (S, [])).1.length := hlt
          exfalso
          dsimp only [peelStep] at hcontr
          cases hf : ((peelStep G)^[k] (S, [])).1.find?
              (fun v => decide (degIn G ((peelStep G)^[k] (S, [])).1 v ≤ 1)) with
          | none => simp [hf] at hcontr
          | some w =>
            have hw1 := List.mem_of_find?_eq_some hf
            have hw2 : degIn G _ w ≤ 1 := of_decide_eq_true
              (List.find?_some (p := fun v =>
                decide (degIn G ((peelStep G)^[k] (S, [])).1 v ≤ 1)) hf)
            have hw3 := hdeg w hw1
            omega)
    · exact Or.inr (heq1 ▸ hdeg)

/-- Every vertex in `peelCore G S` has degree at least `2` inside `peelCore G S`. -/
theorem peelCore_spec {G : Cslib.Complexity.Graph} {S : List ℕ} (hS : S.Nodup) :
    List.Sublist (peelCore G S) S ∧
    ∀ v ∈ peelCore G S, 2 ≤ degIn G (peelCore G S) v := by
  obtain ⟨hsub, _, _, _, _, hdone⟩ := peelStep_iter_inv (G := G) hS S.length
  refine ⟨hsub, ?_⟩
  rcases hdone with hlen | hdeg
  · intro v hv
    have hpos : 0 < (peelCore G S).length := List.length_pos_of_mem hv
    change (peelCore G S).length + S.length ≤ S.length at hlen
    omega
  · exact hdeg

/-- Bottom-up topological ordering properties of `forestOrder G S` when `isAcyclicB G S = true`. -/
theorem forestOrder_spec {G : Cslib.Complexity.Graph} {S : List ℕ} (hS : S.Nodup)
    (hac : isAcyclicB G S = true) :
    let ord := forestOrder G S
    (ord.map Prod.fst).Nodup ∧
    (∀ v, v ∈ ord.map Prod.fst ↔ v ∈ S) ∧
    (∀ (i : ℕ) (hi : i < ord.length),
      let v := ord[i].1
      let p := ord[i].2
      (p = v → ∀ (j : ℕ) (hj : j < ord.length), i < j → ¬ G.toSimpleGraph.Adj v ord[j].1) ∧
      (p ≠ v → G.toSimpleGraph.Adj v p ∧
        (∃ (j : ℕ) (hj : j < ord.length), i < j ∧ ord[j].1 = p) ∧
        ∀ (j : ℕ) (hj : j < ord.length), i < j →
          G.toSimpleGraph.Adj v ord[j].1 → ord[j].1 = p)) := by
  obtain ⟨_, _, hnd, hpart, hprop, _⟩ := peelStep_iter_inv (G := G) hS S.length
  have hnil : ((peelStep G)^[S.length] (S, [])).1 = [] := List.isEmpty_iff.1 hac
  refine ⟨hnd, fun v => ?_, fun i hi => ?_⟩
  · have := hpart v
    rw [hnil] at this
    simpa [forestOrder, peelForest] using this.symm
  · obtain ⟨h1, h2⟩ := hprop i hi
    refine ⟨fun hp j hj hij => h1 hp _ (Or.inr ⟨j, hj, hij, rfl⟩), fun hp => ?_⟩
    obtain ⟨hadj, hfut, huniq⟩ := h2 hp
    rw [hnil] at hfut
    rcases hfut with hfalse | hfut
    · exact (List.not_mem_nil hfalse).elim
    · exact ⟨hadj, hfut, fun j hj hij hadj' => huniq _ (Or.inr ⟨j, hj, hij, rfl⟩) hadj'⟩

/-! ### Part 2: Edge-Component Counting & Acyclicity Equivalence -/

private theorem card_connectedComponent_deleteEdges_singleton {V : Type*}
    (H : SimpleGraph V) {u v : V} (huv : H.Adj u v)
    [Fintype (H.deleteEdges {s(u, v)}).ConnectedComponent]
    [Fintype H.ConnectedComponent] :
    let H' := H.deleteEdges {s(u, v)}
    (H'.Reachable u v → Fintype.card H'.ConnectedComponent = Fintype.card H.ConnectedComponent) ∧
    (¬ H'.Reachable u v →
      Fintype.card H'.ConnectedComponent = Fintype.card H.ConnectedComponent + 1) := by
  classical
  intro H'
  have hle : H' ≤ H := SimpleGraph.deleteEdges_le _
  have hreach_or : ∀ x y : V, H.Reachable x y →
      H'.Reachable x y ∨
        (H'.Reachable x u ∧ H'.Reachable v y) ∨
        (H'.Reachable x v ∧ H'.Reachable u y) := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons a b c hab w' ih =>
      have hab' : H'.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
        by_cases he : s(a, b) = s(u, v)
        · rw [Sym2.eq_iff] at he; exact Or.inr he
        · exact Or.inl (SimpleGraph.deleteEdges_adj.2 ⟨hab, he⟩)
      rcases hab' with hab' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with hbc | ⟨hbu, hvc⟩ | ⟨hbv, huc⟩
        · exact Or.inl (hab'.reachable.trans hbc)
        · exact Or.inr (Or.inl ⟨hab'.reachable.trans hbu, hvc⟩)
        · exact Or.inr (Or.inr ⟨hab'.reachable.trans hbv, huc⟩)
      · rcases ih with hvc | ⟨hvu, hvc⟩ | ⟨_, huc⟩
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hvc⟩)
        · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, hvc⟩)
        · exact Or.inl huc
      · rcases ih with huc | ⟨_, hvc⟩ | ⟨huv', huc⟩
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, huc⟩)
        · exact Or.inl hvc
        · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, huc⟩)
  constructor
  · intro huv'
    have hiff : ∀ x y : V, H'.Reachable x y ↔ H.Reachable x y := fun x y => by
      constructor
      · exact fun h => h.mono hle
      · intro h
        rcases hreach_or x y h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · exact (h1.trans huv').trans h2
        · exact (h1.trans huv'.symm).trans h2
    refine Fintype.card_congr
      { toFun := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
        invFun := SimpleGraph.ConnectedComponent.lift (fun x => H'.connectedComponentMk x)
          fun a b w _ => SimpleGraph.ConnectedComponent.sound ((hiff a b).2 w.reachable)
        left_inv := fun c => SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c
        right_inv := fun c => SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c }
  · intro hnot
    let f : H'.ConnectedComponent → H.ConnectedComponent :=
      SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
    have hsurj : Function.Surjective f := fun c =>
      SimpleGraph.ConnectedComponent.ind (fun x => ⟨H'.connectedComponentMk x, rfl⟩) c
    let cu := H'.connectedComponentMk u
    let cv := H'.connectedComponentMk v
    have hne : cu ≠ cv := fun h => hnot (SimpleGraph.ConnectedComponent.exact h)
    have hf_eq : f cu = f cv := SimpleGraph.ConnectedComponent.sound huv.reachable
    have hbij : Function.Bijective (fun c : {x : H'.ConnectedComponent // ¬ x = cv} => f c.1) := by
      constructor
      · intro a b hab
        apply Subtype.ext
        rcases a with ⟨ca, ha⟩
        rcases b with ⟨cb, hb⟩
        change f ca = f cb at hab
        change ca = cb
        induction ca using SimpleGraph.ConnectedComponent.ind with
        | _ x =>
          induction cb using SimpleGraph.ConnectedComponent.ind with
          | _ y =>
            have hxy' : H.Reachable x y := SimpleGraph.ConnectedComponent.exact hab
            rcases hreach_or x y hxy' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact SimpleGraph.ConnectedComponent.sound h
            · exact (hb (SimpleGraph.ConnectedComponent.sound h2.symm)).elim
            · exact (ha (SimpleGraph.ConnectedComponent.sound h1)).elim
      · intro c
        obtain ⟨x, rfl⟩ := hsurj c
        by_cases hx : x = cv
        · exact ⟨⟨cu, hne⟩, hx ▸ hf_eq⟩
        · exact ⟨⟨x, hx⟩, rfl⟩
    have hcard_sub : Fintype.card {x : H'.ConnectedComponent // ¬ x = cv} =
        Fintype.card H.ConnectedComponent := Fintype.card_of_bijective hbij
    have hcard_er : Fintype.card {x : H'.ConnectedComponent // ¬ x = cv} + 1 =
        Fintype.card H'.ConnectedComponent := by
      have hsub_c := Fintype.card_subtype_compl (fun x : H'.ConnectedComponent => x = cv)
      have h1 : Fintype.card {x : H'.ConnectedComponent // x = cv} = 1 :=
        Fintype.card_unique
      have hpos : 0 < Fintype.card H'.ConnectedComponent := Fintype.card_pos_iff.2 ⟨cv⟩
      omega
    omega

/-- For any finite simple graph `H`, `|V| ≤ |E(H)| + c(H)`. -/
theorem card_le_card_edgeFinset_add_card_comp {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.ConnectedComponent] :
    Fintype.card V ≤ H.edgeFinset.card + Fintype.card H.ConnectedComponent := by
  classical
  suffices h : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj] [Fintype H.ConnectedComponent],
      H.edgeFinset.card = m →
      Fintype.card V ≤ m + Fintype.card H.ConnectedComponent from h H.edgeFinset.card H rfl
  intro m
  induction m with
  | zero =>
    intro H _ _ hm
    have hbot : H = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have hmem : s(u, v) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.2 huv
      rw [Finset.card_eq_zero.1 hm] at hmem
      exact Finset.notMem_empty _ hmem
    subst hbot
    have heq : Fintype.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
      refine Fintype.card_congr
        { toFun := SimpleGraph.ConnectedComponent.lift id fun _ _ w _ => by
            cases w with
            | nil => rfl
            | cons hadj _ => exact False.elim hadj
          invFun := (⊥ : SimpleGraph V).connectedComponentMk
          left_inv := fun c => SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c
          right_inv := fun _ => rfl }
    omega
  | succ m ih =>
    intro H _ _ hm
    have hne : H.edgeFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, he⟩ := hne
    refine Sym2.inductionOn e (fun u v huv => ?_) he
    have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.1 huv
    let H' := H.deleteEdges {s(u, v)}
    have hcard' : H'.edgeFinset.card = m := by
      have hsub : H'.edgeFinset = H.edgeFinset.erase s(u, v) := by
        ext x
        simp only [H', SimpleGraph.mem_edgeFinset, Finset.mem_erase,
          SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, and_comm]
      rw [hsub, Finset.card_erase_of_mem huv, hm]
      omega
    have hih := ih H' hcard'
    obtain ⟨hc1, hc2⟩ := card_connectedComponent_deleteEdges_singleton H hadj
    by_cases hr : H'.Reachable u v
    · have hceq : Fintype.card H'.ConnectedComponent = Fintype.card H.ConnectedComponent := by
        convert hc1 hr
      omega
    · have hceq : Fintype.card H'.ConnectedComponent = Fintype.card H.ConnectedComponent + 1 := by
        convert hc2 hr
      omega

/-- For any acyclic finite simple graph `T`, `|E(T)| + c(T) = |V|`. -/
theorem isAcyclic_card_edgeFinset_add_card_comp {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] [Fintype T.ConnectedComponent] (hac : T.IsAcyclic) :
    T.edgeFinset.card + Fintype.card T.ConnectedComponent = Fintype.card V := by
  classical
  suffices h : ∀ (m : ℕ) (T : SimpleGraph V) [DecidableRel T.Adj] [Fintype T.ConnectedComponent],
      T.IsAcyclic → T.edgeFinset.card = m →
      m + Fintype.card T.ConnectedComponent = Fintype.card V from h T.edgeFinset.card T hac rfl
  intro m
  induction m with
  | zero =>
    intro T _ _ _ hm
    have hbot : T = ⊥ := by
      ext u v
      simp only [SimpleGraph.bot_adj, iff_false]
      intro huv
      have hmem : s(u, v) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.2 huv
      rw [Finset.card_eq_zero.1 hm] at hmem
      exact Finset.notMem_empty _ hmem
    subst hbot
    have heq : Fintype.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
      refine Fintype.card_congr
        { toFun := SimpleGraph.ConnectedComponent.lift id fun _ _ w _ => by
            cases w with
            | nil => rfl
            | cons hadj _ => exact False.elim hadj
          invFun := (⊥ : SimpleGraph V).connectedComponentMk
          left_inv := fun c => SimpleGraph.ConnectedComponent.ind (fun _ => rfl) c
          right_inv := fun _ => rfl }
    omega
  | succ m ih =>
    intro T _ _ hTac hm
    have hne : T.edgeFinset.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨e, he⟩ := hne
    refine Sym2.inductionOn e (fun u v huv => ?_) he
    have hadj : T.Adj u v := SimpleGraph.mem_edgeFinset.1 huv
    let T' := T.deleteEdges {s(u, v)}
    have hcard' : T'.edgeFinset.card = m := by
      have hsub : T'.edgeFinset = T.edgeFinset.erase s(u, v) := by
        ext x
        simp only [T', SimpleGraph.mem_edgeFinset, Finset.mem_erase,
          SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff, and_comm]
      rw [hsub, Finset.card_erase_of_mem huv, hm]
      omega
    have hT'ac : T'.IsAcyclic := by
      intro x w hw
      exact hTac (w.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _)))
        (hw.map fun _ _ h => h)
    have hnot : ¬ T'.Reachable u v := by
      intro ⟨w⟩
      let p : T'.Walk u v := w.toPath.1
      have hp_path : p.IsPath := w.toPath.2
      let pT : T.Walk u v := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
      have hpT_path : pT.IsPath := hp_path.map (by intro a b h; exact h)
      have hnotmem : s(u, v) ∉ pT.edges := by
        intro hmem
        rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
        obtain ⟨e', he', heq⟩ := hmem
        have h1 : e' ∈ T'.edgeSet := p.edges_subset_edgeSet he'
        have he'eq : e' = s(u, v) := by
          have : Sym2.map
              (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le (G := T) (s := {s(u, v)})))
              e' = e' := by cases e' using Sym2.ind; rfl
          rw [this] at heq; exact heq
        rw [he'eq, SimpleGraph.edgeSet_deleteEdges] at h1
        exact h1.2 rfl
      have hcyc : (SimpleGraph.Walk.cons hadj pT.reverse).IsCycle := by
        refine ⟨⟨⟨?_⟩, fun h => by cases h⟩, ?_⟩
        · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
          exact ⟨by rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse],
            hpT_path.reverse.edges_nodup⟩
        · simpa using hpT_path.reverse.support_nodup
      exact hTac _ hcyc
    have hih := ih T' hT'ac hcard'
    have hc : Fintype.card T'.ConnectedComponent = Fintype.card T.ConnectedComponent + 1 := by
      convert (card_connectedComponent_deleteEdges_singleton T hadj).2 hnot
    omega

/-- Adding a vertex of degree `≤ 1` to an acyclic graph preserves acyclicity. -/
theorem isAcyclic_of_deg_le_one {V : Type*} {G : SimpleGraph V} {v : V}
    (hdeg : ∀ a b, G.Adj v a → G.Adj v b → a = b)
    (hac : (G.induce {u | u ≠ v}).IsAcyclic) : G.IsAcyclic := by
  classical
  intro x w hw
  by_cases hv : v ∈ w.support
  · let w' := w.rotate v hv
    have hw'_cyc : w'.IsCycle := hw.rotate hv
    cases h : w' with
    | nil => exact hw'_cyc.ne_nil h
    | @cons _ b _ hvb w1 =>
      have hlen3 : 3 ≤ w'.length := hw'_cyc.three_le_length
      rw [h] at hlen3
      cases hr : w'.reverse with
      | nil =>
        have : w' = .nil := by
          simpa using congrArg SimpleGraph.Walk.reverse hr
        exact hw'_cyc.ne_nil this
      | @cons _ c _ hvc w2 =>
        have hbc : b = c := hdeg b c hvb hvc
        have hed_nd : w'.edges.Nodup := hw'_cyc.edges_nodup
        have hrev_eq : w'.edges.reverse = s(v, c) :: w2.edges := by
          rw [← SimpleGraph.Walk.edges_reverse, hr]; rfl
        have hhead : w'.edges = s(v, b) :: w1.edges := by rw [h]; rfl
        have hlast_mem : s(v, b) ∈ w1.edges := by
          have hmem : s(v, c) ∈ w'.edges.reverse := by rw [hrev_eq]; simp
          rw [List.mem_reverse, hhead, List.mem_cons] at hmem
          rcases hmem with heq | hmem
          · exfalso
            have hlen_e : 3 ≤ w'.edges.length := by simpa using hw'_cyc.three_le_length
            have hget0 : w'.edges[0]'(by omega) = s(v, b) := by simp [hhead]
            have hgetL : w'.edges[w'.edges.length - 1]'(by omega) = s(v, c) := by
              have h1 : w'.edges.reverse[0]'(by rw [List.length_reverse]; omega) = s(v, c) := by
                simp [hrev_eq]
              rw [List.getElem_reverse] at h1
              simpa [Nat.sub_zero] using h1
            have hidx := (List.nodup_iff_injective_getElem.1 hed_nd)
              (a₁ := ⟨0, by omega⟩) (a₂ := ⟨w'.edges.length - 1, by omega⟩)
              (by change w'.edges[0]'(by omega) = w'.edges[w'.edges.length - 1]'(by omega)
                  rw [hget0, hgetL, hbc])
            have : 0 = w'.edges.length - 1 := congrArg Fin.val hidx
            omega
          · exact hbc ▸ hmem
        rw [hhead, List.nodup_cons] at hed_nd
        exact hed_nd.1 hlast_mem
  · have hmem : ∀ u ∈ w.support, u ≠ v := fun u hu heq => hv (heq ▸ hu)
    let w' := w.induce {u | u ≠ v} hmem
    have hmap : w'.map (SimpleGraph.Embedding.induce (G := G) {u | u ≠ v}).toHom = w :=
      w.map_induce hmem
    have hw'_cyc : w'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have he : w'.edges.map
            (Sym2.map (SimpleGraph.Embedding.induce (G := G) {u | u ≠ v}).toHom) =
            w.edges := by rw [← SimpleGraph.Walk.edges_map, hmap]; rfl
        exact List.Nodup.of_map _ (he ▸ hw.edges_nodup)
      · intro hnil
        have : w = .nil := by rw [← hmap, hnil]; rfl
        exact hw.ne_nil this
      · have hs : w'.support.tail.map
            (SimpleGraph.Embedding.induce (G := G) {u | u ≠ v}).toHom =
            w.support.tail := by rw [List.map_tail, ← SimpleGraph.Walk.support_map, hmap]; rfl
        exact List.Nodup.of_map _ (hs ▸ hw.support_nodup)
    exact hac w' hw'_cyc

/-- `isAcyclicB G S = true` iff the induced subgraph `G[S]` is acyclic. -/
theorem isAcyclicB_eq_true_iff {G : Cslib.Complexity.Graph} {S : List ℕ} (hS : S.Nodup) :
    isAcyclicB G S = true ↔ (G.toSimpleGraph.induce {v | v ∈ S}).IsAcyclic := by
  classical
  constructor
  · intro hac
    suffices h : ∀ k,
        (G.toSimpleGraph.induce {v | v ∈ ((peelStep G)^[k] (S, [])).1}).IsAcyclic →
        (G.toSimpleGraph.induce {v | v ∈ S}).IsAcyclic by
      apply h S.length
      have hnil : ((peelStep G)^[S.length] (S, [])).1 = [] := List.isEmpty_iff.1 hac
      rw [hnil]
      intro x
      exact (List.not_mem_nil x.2).elim
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hac'
      apply ih
      rw [Function.iterate_succ_apply'] at hac'
      set st := (peelStep G)^[k] (S, [])
      cases hf : st.1.find? (fun v => decide (degIn G st.1 v ≤ 1)) with
      | none =>
        have hst_eq : (peelStep G st).1 = st.1 := by simp [peelStep, hf]
        rw [hst_eq] at hac'
        exact hac'
      | some v =>
        have hst_eq : (peelStep G st).1 = st.1.filter (· != v) := by simp [peelStep, hf]
        rw [hst_eq] at hac'
        have hv_mem : v ∈ st.1 := List.mem_of_find?_eq_some hf
        have hv_deg : degIn G st.1 v ≤ 1 :=
          of_decide_eq_true (List.find?_some (p := fun v => decide (degIn G st.1 v ≤ 1)) hf)
        apply isAcyclic_of_deg_le_one (v := ⟨v, hv_mem⟩)
        · intro a b ha hb
          have ha' : a.1 ∈ nbrsIn G st.1 v := mem_nbrsIn_iff.2 ⟨a.2, ha.symm⟩
          have hb' : b.1 ∈ nbrsIn G st.1 v := mem_nbrsIn_iff.2 ⟨b.2, hb.symm⟩
          cases hnbrs : nbrsIn G st.1 v with
          | nil => rw [hnbrs] at ha'; exact (List.not_mem_nil ha').elim
          | cons x t =>
            have ht : t = [] := by
              have hlen : (x :: t).length ≤ 1 := hnbrs ▸ hv_deg
              exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
            subst ht
            rw [hnbrs, List.mem_singleton] at ha' hb'
            exact Subtype.ext (ha'.trans hb'.symm)
        · let e : ((G.toSimpleGraph.induce {u | u ∈ st.1}).induce {u | u ≠ ⟨v, hv_mem⟩}) ≃g
              G.toSimpleGraph.induce {u | u ∈ st.1.filter (· != v)} :=
            { toFun := fun x => ⟨x.1.1, List.mem_filter.2 ⟨x.1.2, bne_iff_ne.2 (fun h =>
                x.2 (Subtype.ext h))⟩⟩
              invFun := fun y => ⟨⟨y.1, (List.mem_filter.1 y.2).1⟩, fun h =>
                bne_iff_ne.1 (List.mem_filter.1 y.2).2 (congrArg Subtype.val h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_rel_iff' := Iff.rfl }
          intro x w hw
          exact hac' (w.map e.toHom) (hw.map e.injective)
  · intro hac
    by_contra hne
    have hcore_ne : peelCore G S ≠ [] := by
      intro hnil
      exact hne (List.isEmpty_iff.2 hnil)
    obtain ⟨hsub, hdeg⟩ := peelCore_spec (G := G) hS
    set C := peelCore G S
    have hC_nd : C.Nodup := hsub.nodup hS
    let _ : Fintype {v // v ∈ C} :=
      Fintype.ofEquiv C.toFinset (Equiv.subtypeEquivRight fun _ => List.mem_toFinset)
    let H := G.toSimpleGraph.induce {v | v ∈ C}
    have hHac : H.IsAcyclic := by
      let f : H ↪g G.toSimpleGraph.induce {v | v ∈ S} :=
        { toFun := fun x => ⟨x.1, hsub.subset x.2⟩
          inj' := fun a b h => Subtype.ext (congrArg (fun x : {v // v ∈ S} => x.1) h)
          map_rel_iff' := Iff.rfl }
      intro x w hw
      exact hac (w.map f.toHom) (hw.map f.injective)
    obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil C hcore_ne
    have hcomp_pos : 1 ≤ Fintype.card H.ConnectedComponent := by
      have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk ⟨v₀, hv₀⟩⟩
      exact Fintype.card_pos
    have hec : H.edgeFinset.card + Fintype.card H.ConnectedComponent =
        Fintype.card {v // v ∈ C} :=
      isAcyclic_card_edgeFinset_add_card_comp H hHac
    have hsum_deg : ∑ x : {v // v ∈ C}, H.degree x = 2 * H.edgeFinset.card :=
      H.sum_degrees_eq_twice_card_edges
    have hge2 : ∀ x : {v // v ∈ C}, 2 ≤ H.degree x := fun x => by
      have h1 := hdeg x.1 x.2
      rw [degIn_eq_card_neighborFinset hC_nd x.2] at h1
      exact h1
    have hsum_ge : 2 * Fintype.card {v // v ∈ C} ≤ ∑ x : {v // v ∈ C}, H.degree x := by
      calc 2 * Fintype.card {v // v ∈ C}
          = ∑ _x : {v // v ∈ C}, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ x : {v // v ∈ C}, H.degree x := Finset.sum_le_sum fun x _ => hge2 x
    omega

/-! ### Part 3: Polynomial-Time Computability of `peelForest`, `peelCore`, `isAcyclicB` -/

theorem computableInPolyTime_nbrsIn :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => nbrsIn p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by
  unfold nbrsIn
  set enc0 := encPair (encPair encGraph (encList encNat)) encNat
  refine ComputableInPolyTime.filterWithInput
    ((ComputableInPolyTime.snd encGraph (encList encNat)).comp
      (ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat)) ?_
  have hG : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.1.1.1)
      (encPair enc0 encNat) encGraph :=
    (ComputableInPolyTime.fst encGraph (encList encNat)).comp
      ((ComputableInPolyTime.fst (encPair encGraph (encList encNat)) encNat).comp
        (ComputableInPolyTime.fst enc0 encNat))
  have hu : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.2)
      (encPair enc0 encNat) encNat := ComputableInPolyTime.snd enc0 encNat
  have hv : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ => q.1.2)
      (encPair enc0 encNat) encNat :=
    (ComputableInPolyTime.snd (encPair encGraph (encList encNat)) encNat).comp
      (ComputableInPolyTime.fst enc0 encNat)
  exact computableInPolyTime_isAdjB.comp ((hG.prod hu).prod hv)

theorem computableInPolyTime_degIn :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => degIn p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encNat).comp computableInPolyTime_nbrsIn)

private abbrev PeelIn := Cslib.Complexity.Graph × (List ℕ × List (ℕ × ℕ))
private abbrev encPeelSt : (List ℕ × List (ℕ × ℕ)) ↪ List Bool :=
  encPair (encList encNat) (encList (encPair encNat encNat))
private abbrev encPeelIn : PeelIn ↪ List Bool := encPair encGraph encPeelSt

private theorem computableInPolyTime_peelFind :
    ComputableInPolyTime
      (fun p : PeelIn => p.2.1.find? fun v => decide (degIn p.1 p.2.1 v ≤ 1))
      encPeelIn (encOption encNat) := by
  have hG : ComputableInPolyTime (fun p : PeelIn => p.1) encPeelIn encGraph :=
    ComputableInPolyTime.fst encGraph encPeelSt
  have hRem : ComputableInPolyTime (fun p : PeelIn => p.2.1) encPeelIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp
      (ComputableInPolyTime.snd encGraph encPeelSt)
  refine ComputableInPolyTime.findWithInput hRem ?_
  have h1 : ComputableInPolyTime (fun q : PeelIn × ℕ => (q.1.1, q.1.2.1))
      (encPair encPeelIn encNat) (encPair encGraph (encList encNat)) :=
    (hG.comp (ComputableInPolyTime.fst encPeelIn encNat)).prod
      (hRem.comp (ComputableInPolyTime.fst encPeelIn encNat))
  exact poly_binary_le
    (computableInPolyTime_degIn.comp (h1.prod (ComputableInPolyTime.snd encPeelIn encNat)))
    (ComputableInPolyTime.const 1)

private def peelSomeFn (p : PeelIn) (v : ℕ) : List ℕ × List (ℕ × ℕ) :=
  (p.2.1.filter (· != v), p.2.2 ++ [(v, (nbrsIn p.1 p.2.1 v).headD v)])

private theorem computableInPolyTime_peelSome :
    ComputableInPolyTime (fun q : PeelIn × ℕ => peelSomeFn q.1 q.2)
      (encPair encPeelIn encNat) encPeelSt := by
  unfold peelSomeFn
  have hqG : ComputableInPolyTime (fun q : PeelIn × ℕ => q.1.1) (encPair encPeelIn encNat)
      encGraph :=
    (ComputableInPolyTime.fst encGraph encPeelSt).comp (ComputableInPolyTime.fst encPeelIn encNat)
  have hqRem : ComputableInPolyTime (fun q : PeelIn × ℕ => q.1.2.1) (encPair encPeelIn encNat)
      (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList (encPair encNat encNat))).comp
      ((ComputableInPolyTime.snd encGraph encPeelSt).comp
        (ComputableInPolyTime.fst encPeelIn encNat))
  have hqOrd : ComputableInPolyTime (fun q : PeelIn × ℕ => q.1.2.2) (encPair encPeelIn encNat)
      (encList (encPair encNat encNat)) :=
    (ComputableInPolyTime.snd (encList encNat) (encList (encPair encNat encNat))).comp
      ((ComputableInPolyTime.snd encGraph encPeelSt).comp
        (ComputableInPolyTime.fst encPeelIn encNat))
  have hqv : ComputableInPolyTime (fun q : PeelIn × ℕ => q.2) (encPair encPeelIn encNat) encNat :=
    ComputableInPolyTime.snd encPeelIn encNat
  have hNbrs : ComputableInPolyTime (fun q : PeelIn × ℕ => nbrsIn q.1.1 q.1.2.1 q.2)
      (encPair encPeelIn encNat) (encList encNat) :=
    computableInPolyTime_nbrsIn.comp ((hqG.prod hqRem).prod hqv)
  have hPar : ComputableInPolyTime (fun q : PeelIn × ℕ => (nbrsIn q.1.1 q.1.2.1 q.2).headD q.2)
      (encPair encPeelIn encNat) encNat :=
    ComputableInPolyTime.listHeadDWithInput hNbrs hqv
  have hRemNext : ComputableInPolyTime (fun q : PeelIn × ℕ => q.1.2.1.filter (· != q.2))
      (encPair encPeelIn encNat) (encList encNat) := by
    have htest : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 != p.1)
        (encPair encNat encNat) encBool :=
      (poly_bool_not (poly_binary_beq
        (ComputableInPolyTime.snd encNat encNat)
        (ComputableInPolyTime.fst encNat encNat))).of_enc_eq fun p => by simp [bne]
    exact (ComputableInPolyTime.filterWith htest hqv hqRem).of_enc_eq fun _ => rfl
  have hSing : ComputableInPolyTime
      (fun q : PeelIn × ℕ => [(q.2, (nbrsIn q.1.1 q.1.2.1 q.2).headD q.2)])
      (encPair encPeelIn encNat) (encList (encPair encNat encNat)) :=
    ((ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hqv.prod hPar).prod (ComputableInPolyTime.const []))).of_enc_eq fun _ => rfl
  have hOrdNext : ComputableInPolyTime
      (fun q : PeelIn × ℕ => q.1.2.2 ++ [(q.2, (nbrsIn q.1.1 q.1.2.1 q.2).headD q.2)])
      (encPair encPeelIn encNat) (encList (encPair encNat encNat)) :=
    ((ComputableInPolyTime.listAppend (encPair encNat encNat)).comp
      (hqOrd.prod hSing)).of_enc_eq fun _ => rfl
  exact (hRemNext.prod hOrdNext).of_enc_eq fun _ => rfl

theorem computableInPolyTime_peelStep :
    ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × (List ℕ × List (ℕ × ℕ)) => peelStep p.1 p.2)
      (encPair encGraph (encPair (encList encNat) (encList (encPair encNat encNat))))
      (encPair (encList encNat) (encList (encPair encNat encNat))) := by
  have hSt : ComputableInPolyTime (fun p : PeelIn => p.2) encPeelIn encPeelSt :=
    ComputableInPolyTime.snd encGraph encPeelSt
  have hElim : ComputableInPolyTime
      (fun p : PeelIn =>
        (p.2.1.find? fun v => decide (degIn p.1 p.2.1 v ≤ 1)).elim p.2 (peelSomeFn p))
      encPeelIn encPeelSt :=
    ComputableInPolyTime.optionElimWithInput computableInPolyTime_peelFind hSt
      computableInPolyTime_peelSome
  exact hElim.of_enc_eq fun p => by
    unfold peelStep peelSomeFn
    cases p.2.1.find? (fun v => decide (degIn p.1 p.2.1 v ≤ 1)) <;> rfl

theorem computableInPolyTime_peelForest :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => peelForest p.1 p.2)
      (encPair encGraph (encList encNat))
      (encPair (encList encNat) (encList (encPair encNat encNat))) := by
  unfold peelForest
  set encIn := encPair encGraph (encList encNat)
  set encSt := encPair (encList encNat) (encList (encPair encNat encNat))
  have hG : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => p.1)
      encIn encGraph := ComputableInPolyTime.fst _ _
  have hS : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => p.2)
      encIn (encList encNat) := ComputableInPolyTime.snd _ _
  have hSteps := (ComputableInPolyTime.length_list encNat).comp hS
  have hInit : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List ℕ => (p.2, ([] : List (ℕ × ℕ))))
      encIn encSt := hS.prod (ComputableInPolyTime.const [])
  have hBound : PolyBounded (fun p : Cslib.Complexity.Graph × List ℕ => (encIn p).length)
      (fun p : Cslib.Complexity.Graph × List ℕ =>
        let B := (encList encNat p.2).length
        2 * (B + (p.2.length * (2 * (2 * (B + B) + 4) + 1))) + 4) := by
    refine (((PolyBounded.const 24).mul (PolyBounded.self.pow 2)).add (.const 40)).mono fun p => ?_
    dsimp only
    set B := (encList encNat p.2).length
    have hB_le : B ≤ (encIn p).length := by
      simp only [encIn, encPair_apply, List.length_append, length_frame]; omega
    have hlen_le : p.2.length ≤ B := SizedListEncoding.length_le (encA := encNat) p.2
    have hBB : B ≤ B * B := Nat.le_mul_self B
    have hBB2 : B * B ≤ (encIn p).length ^ 2 := by nlinarith
    nlinarith
  exact (ComputableInPolyTime.iterateWith_spec
    (step := peelStep) hG hSteps hInit computableInPolyTime_peelStep
    (fun p k st =>
      List.Sublist st.1 p.2 ∧ st.2.length ≤ k ∧
      ∀ q ∈ st.2, q.1 ∈ p.2 ∧ q.2 ∈ p.2)
    (fun _ => ⟨List.Sublist.refl _, le_rfl, by simp⟩)
    (fun p k st _ ⟨hsub, hlen, hmem⟩ => by
      dsimp only [peelStep]
      cases hf : st.1.find? (fun v => decide (degIn p.1 st.1 v ≤ 1)) with
      | none => exact ⟨hsub, Nat.le_succ_of_le hlen, hmem⟩
      | some v =>
        have hv_rem : v ∈ st.1 := List.mem_of_find?_eq_some hf
        have hv_S : v ∈ p.2 := hsub.subset hv_rem
        have hp_S : (nbrsIn p.1 st.1 v).headD v ∈ p.2 := by
          cases hn : nbrsIn p.1 st.1 v with
          | nil => exact hv_S
          | cons a _ =>
            have ha : a ∈ nbrsIn p.1 st.1 v := by rw [hn]; simp
            exact hsub.subset (mem_nbrsIn_iff.1 ha).1
        refine ⟨List.filter_sublist.trans hsub, by simp; omega, fun q hq => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact hmem q hq
        · exact ⟨hv_S, hp_S⟩)
    hBound
    (fun p k st hk ⟨hsub, hlen, hmem⟩ => by
      set B := (encList encNat p.2).length
      have h1 : (encList encNat st.1).length ≤ B := length_encList_sublist encNat hsub
      have h2 : (encList (encPair encNat encNat) st.2).length ≤
          st.2.length * (2 * (2 * (B + B) + 4) + 1) := by
        refine length_encList_le (encPair encNat encNat) st.2 fun q hq => ?_
        have hq1 : (encNat q.1).length ≤ B :=
          SizedListEncoding.length_elem_le (encL := encList encNat) p.2 q.1 (hmem q hq).1
        have hq2 : (encNat q.2).length ≤ B :=
          SizedListEncoding.length_elem_le (encL := encList encNat) p.2 q.2 (hmem q hq).2
        simp only [encPair_apply, List.length_append, length_frame]; omega
      have h3 : st.2.length ≤ p.2.length := hlen.trans hk
      have h4 : (encPair (encList encNat) (encList (encPair encNat encNat)) st).length ≤
          2 * (B + p.2.length * (2 * (2 * (B + B) + 4) + 1)) + 4 := by
        simp only [encPair_apply, List.length_append, length_frame]
        have hmul := Nat.mul_le_mul_right (2 * (2 * (B + B) + 4) + 1) h3
        omega
      exact h4)).1

theorem computableInPolyTime_peelCore :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => peelCore p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) :=
  (ComputableInPolyTime.fst _ _).comp computableInPolyTime_peelForest

theorem computableInPolyTime_forestOrder :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => forestOrder p.1 p.2)
      (encPair encGraph (encList encNat)) (encList (encPair encNat encNat)) :=
  (ComputableInPolyTime.snd _ _).comp computableInPolyTime_peelForest

theorem computableInPolyTime_isAcyclicB :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => isAcyclicB p.1 p.2)
      (encPair encGraph (encList encNat)) encBool :=
  (ComputableInPolyTime.listIsEmpty' encNat).comp computableInPolyTime_peelCore

end

end Papers.arxiv_2208_12543
