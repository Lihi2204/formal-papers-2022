module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16264.AdaptiveTools
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Distance Lower Bound for All Class-`C` Algorithms (`thm:lower_bound`)

This module formalizes Theorem `thm:lower_bound` (`main.tex:169-199`) of Aditya Acharya and
David M. Mount, *Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`): for any
speedup factor `c ≥ 1`, any bounded-degree tree `T` on `n` vertices, any adaptive class-`C`
algorithm `A`, and any sufficiently large time `t`, the overall distance at time `t` under the
uniform random evolver is `Ω(n)` with probability `≥ 1 - exp (-α * n)`.

## Proof architecture

Conditioning on the fixed prefix before `t₁ = t - m_A`, whenever `D(t₁) < m_A + 2 * m_E + γ * n`,
we construct a valid adaptive edge inspector (`buildSimTree`) of depth `7 * k₁ * m_A` that
faithfully simulates `A` across `[t₁, t)` whenever total discovered hits are `< B`. Combining
`adaptiveTree_hits_tail` and `isolatedSwaps_lower_tail` (from `AdaptiveTools`) yields
`overallDist ≥ 2 * (|isoIndices| - B) ≥ γ * n` with probability `≥ 1 - exp (-α * n)`.

## Main results

* `distance_lower_bound`: Theorem `thm:lower_bound` (`main.tex:169-199`).
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph

section AdaptiveSimulation

/-- Directional tree oracle evaluated directly from a label's true vertex `v_true`. -/
private noncomputable def treeOracleAt {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (v_true u : V) : Option V := by
  classical
  exact if h : u = v_true then none else some (existsUnique_step_toward hT h).choose

private theorem treeOracle_eq_treeOracleAt {V L : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (M_T : L ≃ V) (l : L) (u : V) :
    treeOracle T hT M_T l u = treeOracleAt T hT (M_T l) u := by
  classical
  unfold treeOracleAt
  split_ifs with h
  · exact (treeOracle_eq_none_iff hT M_T l u).mpr h
  · exact (treeOracle_eq_some_iff hT M_T l u _).mpr (existsUnique_step_toward hT h).choose_spec.1

/-- Edges of `T` incident to a vertex `v`. -/
private noncomputable def vertexEdges {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [Fintype T.edgeSet] (v : V) : Finset T.edgeSet := by
  classical
  exact Finset.univ.filter fun e : T.edgeSet ↦ v ∈ e.1

private theorem mem_vertexEdges_iff {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [Fintype T.edgeSet] (v : V) (e : T.edgeSet) :
    e ∈ vertexEdges T v ↔ v ∈ e.1 := by
  classical
  simp [vertexEdges]

/-- All edges of `T` incident to at least one vertex in `U`. -/
private noncomputable def edgesIncidentTo {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [Fintype T.edgeSet] (U : Finset V) : Finset T.edgeSet := by
  classical
  exact Finset.univ.filter fun e : T.edgeSet ↦ ∃ v ∈ U, v ∈ e.1

private theorem card_edgesIncidentTo_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] [Fintype T.edgeSet] {k₁ : ℕ}
    (hdeg : ∀ v : V, T.degree v ≤ k₁) (U : Finset V) :
    (edgesIncidentTo T U).card ≤ k₁ * U.card := by
  classical
  have hsub : edgesIncidentTo T U ⊆ U.biUnion fun v ↦ vertexEdges T v := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨v, hvU, hve⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvU, (mem_vertexEdges_iff T v e).mpr hve⟩
  calc
    (edgesIncidentTo T U).card
        ≤ (U.biUnion fun v ↦ vertexEdges T v).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ U, (vertexEdges T v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ U, k₁ := Finset.sum_le_sum fun v _ ↦ by
          have hveq : vertexEdges T v = Finset.univ.filter fun e : T.edgeSet ↦ v ∈ e.1 := by
            ext e; simp [mem_vertexEdges_iff]
          rw [hveq]
          exact (card_edges_mem_vertex_le v).trans (hdeg v)
    _ = U.card * k₁ := by simp
    _ = k₁ * U.card := mul_comm _ _

/-- Endpoints of all edges `chunk i` for `i ∈ S`. -/
private noncomputable def endpointsOf {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {m : ℕ} (S : Finset (Fin m)) (chunk : Fin m → T.edgeSet) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦ ∃ i ∈ S, v ∈ (chunk i).1

private theorem card_endpointsOf_le {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {m : ℕ} (S : Finset (Fin m)) (chunk : Fin m → T.edgeSet) :
    (endpointsOf S chunk).card ≤ 2 * S.card := by
  classical
  induction S using Finset.induction with
  | empty =>
    have : endpointsOf (∅ : Finset (Fin m)) chunk = ∅ := by ext v; simp [endpointsOf]
    rw [this]; simp
  | @insert i S hi ih =>
    rcases hci : chunk i with ⟨es, hes⟩
    induction es using Sym2.ind with
    | _ u v =>
      have hsub : endpointsOf (insert i S) chunk ⊆ insert u (insert v (endpointsOf S chunk)) := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with ⟨j, hj, hwj⟩
        rw [Finset.mem_insert] at hj
        rcases hj with rfl | hjS
        · rw [hci] at hwj
          rw [Sym2.mem_iff] at hwj
          rcases hwj with rfl | rfl
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hjS, hwj⟩))
      calc
        (endpointsOf (insert i S) chunk).card
            ≤ (insert u (insert v (endpointsOf S chunk))).card := Finset.card_le_card hsub
        _ ≤ (insert v (endpointsOf S chunk)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (endpointsOf S chunk).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ 2 * S.card + 2 := by omega
        _ = 2 * (insert i S).card := by rw [Finset.card_insert_of_notMem hi]; ring

/-- Simulation invariant connecting `(K, Rem, knownAt)` to the true swap tape `chunk`. -/
private structure SimInv {E : Type*} {m : ℕ} (K : Finset E) (Rem : Finset (Fin m))
    (knownAt : Fin m → Option E) (chunk : Fin m → E) : Prop where
  mem_rem_iff : ∀ i : Fin m, i ∈ Rem ↔ chunk i ∉ K
  known_none : ∀ i : Fin m, i ∈ Rem → knownAt i = none
  known_some : ∀ i : Fin m, i ∉ Rem → knownAt i = some (chunk i)

/-- Padding tree that inspects `fuel` fresh edges (valid whenever `K.card + fuel ≤ |E|`). -/
private noncomputable def padTree {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {m : ℕ} :
    (fuel : ℕ) → Finset E → Finset (Fin m) → AdaptiveTree E m fuel
  | 0, _, _ => .done
  | fuel + 1, K, Rem =>
      if h : (Finset.univ \ K).Nonempty then
        let e := h.choose
        .step e fun H ↦ padTree fuel (insert e K) (Rem \ H)
      else
        let e := Classical.arbitrary E
        .step e fun H ↦ padTree fuel (insert e K) (Rem \ H)

private theorem padTree_valid {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {m : ℕ} :
    ∀ (fuel : ℕ) (K : Finset E) (Rem : Finset (Fin m)),
      K.card + fuel ≤ Fintype.card E → (padTree (m := m) fuel K Rem).Valid K Rem
  | 0, _, _, _ => by simp [padTree]
  | fuel + 1, K, Rem, hle => by
    have hne : (Finset.univ \ K).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    simp only [padTree, hne, ↓reduceDIte, AdaptiveTree.valid_step_iff]
    have he_not : hne.choose ∉ K := (Finset.mem_sdiff.mp hne.choose_spec).2
    refine ⟨he_not, fun H _ ↦ padTree_valid fuel (insert hne.choose K) (Rem \ H) ?_⟩
    rw [Finset.card_insert_of_notMem he_not]
    omega

/-- Continuation type for fuel-bounded adaptive inspection builders. -/
private abbrev SimCont (E : Type*) (m : ℕ) :=
  ∀ fuel : ℕ, Finset E → Finset (Fin m) → (Fin m → Option E) → AdaptiveTree E m fuel

/-- Inspect every uninspected edge in `es`, returning `.done` if fuel runs out. -/
private noncomputable def inspectList {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {m : ℕ} :
    List E → SimCont E m → SimCont E m
  | [], cont, fuel, K, Rem, knownAt => cont fuel K Rem knownAt
  | e :: rest, cont, fuel, K, Rem, knownAt =>
      if e ∈ K then
        inspectList rest cont fuel K Rem knownAt
      else
        match fuel with
        | 0 => .done
        | fuel' + 1 =>
            .step e fun H ↦
              inspectList rest cont fuel' (insert e K) (Rem \ H)
                (fun i ↦ if i ∈ H then some e else knownAt i)

private theorem inspectList_valid {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {m : ℕ} :
    ∀ (es : List E) (cont : SimCont E m),
      (∀ fuel K Rem knownAt, K.card + fuel ≤ Fintype.card E →
        (cont fuel K Rem knownAt).Valid K Rem) →
      ∀ fuel K Rem knownAt, K.card + fuel ≤ Fintype.card E →
        (inspectList es cont fuel K Rem knownAt).Valid K Rem
  | [], cont, hcont, fuel, K, Rem, knownAt, hle => hcont fuel K Rem knownAt hle
  | e :: rest, cont, hcont, fuel, K, Rem, knownAt, hle => by
    simp only [inspectList]
    by_cases he : e ∈ K
    · simp only [he, ↓reduceIte]
      exact inspectList_valid rest cont hcont fuel K Rem knownAt hle
    · simp only [he, ↓reduceIte]
      cases fuel with
      | zero => exact AdaptiveTree.valid_done K Rem
      | succ fuel' =>
        rw [AdaptiveTree.valid_step_iff]
        refine ⟨he, fun H _ ↦ inspectList_valid rest cont hcont fuel' (insert e K) (Rem \ H) _ ?_⟩
        rw [Finset.card_insert_of_notMem he]
        omega

/-- Under a budget `E_max.card ≤ K.card + fuel`, `inspectList` on edges inside `E_max` never
exhausts fuel, adds all of `es` to `K`, preserves `SimInv`, and hands off to `cont`. -/
private theorem inspectList_spec {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E] {m : ℕ}
    (chunk : Fin m → E) (E_max : Finset E) :
    ∀ (es : List E) (cont : SimCont E m) (fuel : ℕ) (K : Finset E) (Rem : Finset (Fin m))
      (knownAt : Fin m → Option E),
      SimInv K Rem knownAt chunk →
      K ⊆ E_max → (∀ e ∈ es, e ∈ E_max) → E_max.card ≤ K.card + fuel →
      ∃ (fuel' : ℕ) (K' : Finset E) (Rem' : Finset (Fin m)) (knownAt' : Fin m → Option E),
        SimInv K' Rem' knownAt' chunk ∧
        K ⊆ K' ∧ (∀ e ∈ es, e ∈ K') ∧ K' ⊆ E_max ∧
        K'.card + fuel' = K.card + fuel ∧
        Rem' ⊆ Rem ∧
        (Finset.univ \ Rem) ∪ (inspectList es cont fuel K Rem knownAt).hitsOn chunk Rem =
          (Finset.univ \ Rem') ∪ (cont fuel' K' Rem' knownAt').hitsOn chunk Rem' := by
  intro es
  induction es with
  | nil =>
    intro cont fuel K Rem knownAt hinv hK _ _
    exact ⟨fuel, K, Rem, knownAt, hinv, Finset.Subset.rfl, fun _ h ↦ by simp at h, hK, rfl,
      Finset.Subset.rfl, rfl⟩
  | cons e rest ih =>
    intro cont fuel K Rem knownAt hinv hK hes hbud
    simp only [inspectList]
    by_cases he : e ∈ K
    · simp only [he, ↓reduceIte]
      obtain ⟨f', K', R', ka', hinv', hKK', hrestK', hK'sub, hcf, hRR', hhits⟩ :=
        ih cont fuel K Rem knownAt hinv hK (fun x hx ↦ hes x (List.mem_cons_of_mem e hx)) hbud
      refine ⟨f', K', R', ka', hinv', hKK', ?_, hK'sub, hcf, hRR', hhits⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hKK' he
      · exact hrestK' x hx'
    · simp only [he, ↓reduceIte]
      have hins_sub : insert e K ⊆ E_max :=
        Finset.insert_subset (hes e List.mem_cons_self) hK
      have hcard_lt : K.card < E_max.card := by
        have h1 := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem he] at h1
        omega
      cases fuel with
      | zero => omega
      | succ fuel' =>
        let H : Finset (Fin m) := Rem.filter fun i ↦ chunk i = e
        have hinv1 : SimInv (insert e K) (Rem \ H)
            (fun i ↦ if i ∈ H then some e else knownAt i) chunk := by
          refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · simp only [H, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, not_or]
            have hrem := hinv.mem_rem_iff i
            constructor
            · rintro ⟨hiR, hnot⟩
              refine ⟨fun hce ↦ hnot ⟨hiR, hce⟩, hrem.mp hiR⟩
            · rintro ⟨hce, hnotK⟩
              exact ⟨hrem.mpr hnotK, fun ⟨_, h⟩ ↦ hce h⟩
          · have hiR : i ∈ Rem := (Finset.mem_sdiff.mp hi).1
            have hiH : i ∉ H := (Finset.mem_sdiff.mp hi).2
            simp only [hiH, ↓reduceIte]
            exact hinv.known_none i hiR
          · by_cases hiH : i ∈ H
            · simp only [hiH, ↓reduceIte]
              exact congrArg some (Finset.mem_filter.mp hiH).2.symm
            · simp only [hiH, ↓reduceIte]
              have hiR : i ∉ Rem := fun hR ↦ hi (Finset.mem_sdiff.mpr ⟨hR, hiH⟩)
              exact hinv.known_some i hiR
        have hcf1 : (insert e K).card + fuel' = K.card + (fuel' + 1) := by
          rw [Finset.card_insert_of_notMem he]; omega
        obtain ⟨f', K', R', ka', hinv', hKK', hrestK', hK'sub, hcf', hRR', hhits⟩ :=
          ih cont fuel' (insert e K) (Rem \ H) (fun i ↦ if i ∈ H then some e else knownAt i)
            hinv1 hins_sub (fun x hx ↦ hes x (List.mem_cons_of_mem e hx)) (by omega)
        refine ⟨f', K', R', ka', hinv', (Finset.subset_insert e K).trans hKK', ?_, hK'sub,
          hcf'.trans hcf1, hRR'.trans Finset.sdiff_subset, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hKK' (Finset.mem_insert_self x K)
          · exact hrestK' x hx'
        · have hstep_eq :
              (Finset.univ \ Rem) ∪
                  ((AdaptiveTree.step e fun H' ↦
                    inspectList rest cont fuel' (insert e K) (Rem \ H')
                      (fun i ↦ if i ∈ H' then some e else knownAt i)).hitsOn chunk Rem) =
                (Finset.univ \ (Rem \ H)) ∪
                  (inspectList rest cont fuel' (insert e K) (Rem \ H)
                    (fun i ↦ if i ∈ H then some e else knownAt i)).hitsOn chunk (Rem \ H) := by
            rw [AdaptiveTree.hitsOn_step]
            have hHdef : (Rem.filter fun i ↦ chunk i = e) = H := rfl
            rw [hHdef, ← Finset.union_assoc]
            congr 1
            ext i
            simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
            have hHsub : H ⊆ Rem := Finset.filter_subset _ _
            by_cases hiR : i ∈ Rem <;> by_cases hiH : i ∈ H
            · simp [hiR, hiH]
            · simp [hiR, hiH]
            · exact absurd (hHsub hiH) hiR
            · simp [hiR, hiH]
          exact hstep_eq.trans hhits

/-- Trace a label starting at `v` at swap index `step` through `remSteps` swaps in `chunk`,
inspecting incident edges of every visited vertex and returning the exact resulting vertex. -/
private noncomputable def traceLabelAux {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [Fintype T.edgeSet] [Nonempty T.edgeSet] {m : ℕ} :
    V → ℕ → ℕ → (V → SimCont T.edgeSet m) → SimCont T.edgeSet m
  | v, _, 0, cont, fuel, K, Rem, knownAt =>
      inspectList (vertexEdges T v).toList (cont v) fuel K Rem knownAt
  | v, step, remSteps + 1, cont, fuel, K, Rem, knownAt =>
      inspectList (vertexEdges T v).toList (fun f' K' R' ka' ↦
        let vNext : V :=
          if h : step < m then
            match ka' ⟨step, h⟩ with
            | some e => swapSym2 e.1 v
            | none => v
          else v
        traceLabelAux T vNext (step + 1) remSteps cont f' K' R' ka')
        fuel K Rem knownAt

private theorem traceLabelAux_valid {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [Fintype T.edgeSet] [Nonempty T.edgeSet] {m : ℕ} :
    ∀ (remSteps : ℕ) (v : V) (step : ℕ) (cont : V → SimCont T.edgeSet m),
      (∀ w fuel K Rem knownAt, K.card + fuel ≤ Fintype.card T.edgeSet →
        (cont w fuel K Rem knownAt).Valid K Rem) →
      ∀ fuel K Rem knownAt, K.card + fuel ≤ Fintype.card T.edgeSet →
        (traceLabelAux T v step remSteps cont fuel K Rem knownAt).Valid K Rem
  | 0, v, _, cont, hcont, fuel, K, Rem, knownAt, hle =>
      inspectList_valid _ (cont v) (hcont v) fuel K Rem knownAt hle
  | remSteps + 1, _, step, cont, hcont, fuel, K, Rem, knownAt, hle =>
      inspectList_valid _ _ (fun f' K' R' ka' hle' ↦
        traceLabelAux_valid T remSteps _ (step + 1) cont hcont f' K' R' ka' hle')
        fuel K Rem knownAt hle

/-- Apply the first `r` swaps of `chunk : Fin m → T.edgeSet` (for `r ≤ m`) to a single vertex. -/
private def applyChunkPrefix {V : Type*} [DecidableEq V] {T : SimpleGraph V} {m : ℕ}
    (chunk : Fin m → T.edgeSet) : ℕ → V → V
  | 0, v => v
  | r + 1, v =>
      if h : r < m then swapSym2 (chunk ⟨r, h⟩).1 (applyChunkPrefix chunk r v)
      else applyChunkPrefix chunk r v

/-- Exactness of `traceLabelAux`: if `U_max` contains the starting vertex `v` and all endpoints of
the final total hit set `H_goal`, then `traceLabelAux` traces `applyChunkPrefix` faithfully without
ever exhausting fuel, inspecting `vertexEdges T v` along the way. -/
private theorem traceLabelAux_spec {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] [Nonempty T.edgeSet] {m : ℕ}
    (chunk : Fin m → T.edgeSet) (U_max : Finset V) (H_goal : Finset (Fin m))
    (hend : endpointsOf H_goal chunk ⊆ U_max) :
    ∀ (remSteps : ℕ) (v : V) (step : ℕ) (cont : V → SimCont T.edgeSet m)
      (fuel : ℕ) (K : Finset T.edgeSet) (Rem : Finset (Fin m))
      (knownAt : Fin m → Option T.edgeSet),
      step + remSteps ≤ m →
      v ∈ U_max →
      SimInv K Rem knownAt chunk →
      K ⊆ edgesIncidentTo T U_max →
      (edgesIncidentTo T U_max).card ≤ K.card + fuel →
      (Finset.univ \ Rem) ∪
          (traceLabelAux T v step remSteps cont fuel K Rem knownAt).hitsOn chunk Rem = H_goal →
      ∃ (fuel' : ℕ) (K' : Finset T.edgeSet) (Rem' : Finset (Fin m))
          (knownAt' : Fin m → Option T.edgeSet) (vOut : V),
        (∀ w, v = applyChunkPrefix chunk step w →
          vOut = applyChunkPrefix chunk (step + remSteps) w) ∧
        SimInv K' Rem' knownAt' chunk ∧
        K ⊆ K' ∧ vertexEdges T v ⊆ K' ∧ K' ⊆ edgesIncidentTo T U_max ∧
        K'.card + fuel' = K.card + fuel ∧
        Rem' ⊆ Rem ∧
        (Finset.univ \ Rem') ∪ (cont vOut fuel' K' Rem' knownAt').hitsOn chunk Rem' = H_goal := by
  intro remSteps
  induction remSteps with
  | zero =>
    intro v step cont fuel K Rem knownAt _ hvU hinv hK hbud hH
    have hes : ∀ e ∈ (vertexEdges T v).toList, e ∈ edgesIncidentTo T U_max := by
      intro e he
      rw [Finset.mem_toList, mem_vertexEdges_iff] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvU, he⟩
    obtain ⟨f', K', R', ka', hinv', hKK', hvK', hK'sub, hcf, hRR', hhits⟩ :=
      inspectList_spec chunk (edgesIncidentTo T U_max) (vertexEdges T v).toList (cont v)
        fuel K Rem knownAt hinv hK hes hbud
    refine ⟨f', K', R', ka', v, fun w hw ↦ by simpa using hw, hinv', hKK', ?_, hK'sub,
      hcf, hRR', hhits.symm.trans hH⟩
    intro e he
    exact hvK' e (Finset.mem_toList.mpr he)
  | succ remSteps ih =>
    intro v step cont fuel K Rem knownAt hstepm hvU hinv hK hbud hH
    have hes : ∀ e ∈ (vertexEdges T v).toList, e ∈ edgesIncidentTo T U_max := by
      intro e he
      rw [Finset.mem_toList, mem_vertexEdges_iff] at he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hvU, he⟩
    let cont1 : SimCont T.edgeSet m := fun f' K' R' ka' ↦
      let vNext : V :=
        if h : step < m then
          match ka' ⟨step, h⟩ with
          | some e => swapSym2 e.1 v
          | none => v
        else v
      traceLabelAux T vNext (step + 1) remSteps cont f' K' R' ka'
    obtain ⟨f1, K1, R1, ka1, hinv1, hKK1, hvK1, hK1sub, hcf1, hRR1, hhits1⟩ :=
      inspectList_spec chunk (edgesIncidentTo T U_max) (vertexEdges T v).toList cont1
        fuel K Rem knownAt hinv hK hes hbud
    have hstep_lt : step < m := by omega
    let vNext : V :=
      match ka1 ⟨step, hstep_lt⟩ with
      | some e => swapSym2 e.1 v
      | none => v
    have hvNext_eq : vNext = swapSym2 (chunk ⟨step, hstep_lt⟩).1 v := by
      dsimp only [vNext]
      by_cases hmem : (⟨step, hstep_lt⟩ : Fin m) ∈ R1
      · rw [hinv1.known_none _ hmem]
        have hnotK1 : chunk ⟨step, hstep_lt⟩ ∉ K1 := (hinv1.mem_rem_iff _).mp hmem
        have hv_not : v ∉ (chunk ⟨step, hstep_lt⟩).1 := fun hve ↦
          hnotK1 (hvK1 _ (Finset.mem_toList.mpr ((mem_vertexEdges_iff T v _).mpr hve)))
        exact (swapSym2_apply_of_not_mem hv_not).symm
      · rw [hinv1.known_some _ hmem]
    have hH1 : (Finset.univ \ R1) ∪
        (traceLabelAux T vNext (step + 1) remSteps cont f1 K1 R1 ka1).hitsOn chunk R1 = H_goal := by
      have hc1 : cont1 f1 K1 R1 ka1 =
          traceLabelAux T vNext (step + 1) remSteps cont f1 K1 R1 ka1 := by
        simp only [cont1, hstep_lt, ↓reduceDIte, vNext]
      rw [← hc1]
      exact hhits1.symm.trans hH
    have hvNext_U : vNext ∈ U_max := by
      by_cases hsame : vNext = v
      · rwa [hsame]
      · have hnotR1 : (⟨step, hstep_lt⟩ : Fin m) ∉ R1 := by
          intro hR1
          have : vNext = v := by simp [vNext, hinv1.known_none _ hR1]
          exact hsame this
        have hinH : (⟨step, hstep_lt⟩ : Fin m) ∈ H_goal := by
          rw [← hH1]
          exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR1⟩)
        have hmem_e : vNext ∈ (chunk ⟨step, hstep_lt⟩).1 := by
          rw [hvNext_eq]
          by_contra hnot
          have h1 := swapSym2_apply_of_not_mem hnot
          rw [swapSym2_involutive] at h1
          exact hsame (hvNext_eq.trans h1.symm)
        exact hend (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨step, hstep_lt⟩, hinH, hmem_e⟩)
    obtain ⟨f2, K2, R2, ka2, vOut, hvOut, hinv2, hK12, _, hK2sub, hcf2, hR12, hH2⟩ :=
      ih vNext (step + 1) cont f1 K1 R1 ka1 (by omega) hvNext_U hinv1 hK1sub (by omega) hH1
    refine ⟨f2, K2, R2, ka2, vOut, ?_, hinv2, hKK1.trans hK12, ?_, hK2sub, hcf2.trans hcf1,
      hR12.trans hRR1, hH2⟩
    · intro w hw
      have h1 : vNext = applyChunkPrefix chunk (step + 1) w := by
        simp only [applyChunkPrefix, hstep_lt, ↓reduceDIte, ← hw, hvNext_eq]
      have h2 := hvOut w h1
      rwa [show step + 1 + remSteps = step + (remSteps + 1) by omega] at h2
    · intro e he
      exact hK12 (hvK1 e (Finset.mem_toList.mpr he))

/-- Simulate `remTicks` ticks of an arbitrary adaptive `ClassCAlgorithm A` starting at tick offset
`s` from `t₁`, tracing each queried label through `chunk` and finishing with `padTree`. -/
private noncomputable def simTicks {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet] [Nonempty T.edgeSet]
    (A : ClassCAlgorithm (L := L) T) (c : ℝ) (t₁ m : ℕ) (M₁ : L ≃ V) :
    ℕ → ℕ → A.State → (L → V) → SimCont T.edgeSet m
  | _, 0, _, _, fuel, K, Rem, _ => padTree fuel K Rem
  | s, remTicks + 1, algSt, hyp, fuel, K, Rem, knownAt =>
      let q := A.query algSt hyp
      let r_s := evolverSteps c (t₁ + s) - evolverSteps c t₁
      traceLabelAux T (M₁ q.1) 0 r_s (fun v_true f' K' R' ka' ↦
        let ans := treeOracleAt T hT v_true q.2
        let hyp' := Function.update hyp q.1 (A.move algSt hyp ans)
        let algSt' := A.nextState algSt hyp ans
        simTicks hT A c t₁ m M₁ (s + 1) remTicks algSt' hyp' f' K' R' ka')
        fuel K Rem knownAt

private theorem simTicks_valid {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet] [Nonempty T.edgeSet]
    (A : ClassCAlgorithm (L := L) T) (c : ℝ) (t₁ m : ℕ) (M₁ : L ≃ V) :
    ∀ (remTicks s : ℕ) (algSt : A.State) (hyp : L → V)
      (fuel : ℕ) (K : Finset T.edgeSet) (Rem : Finset (Fin m))
      (knownAt : Fin m → Option T.edgeSet),
      K.card + fuel ≤ Fintype.card T.edgeSet →
      (simTicks hT A c t₁ m M₁ s remTicks algSt hyp fuel K Rem knownAt).Valid K Rem
  | 0, _, _, _, fuel, K, Rem, _, hle => padTree_valid fuel K Rem hle
  | remTicks + 1, s, _, _, fuel, K, Rem, knownAt, hle =>
      traceLabelAux_valid T _ _ 0 _ (fun _ f' K' R' ka' hle' ↦
        simTicks_valid hT A c t₁ m M₁ remTicks (s + 1) _ _ f' K' R' ka' hle')
        fuel K Rem knownAt hle

/-- Soundness of `simTicks`: when `U_max` contains all starting vertices queried by `runExec` and
all endpoints of `H_goal`, `simTicks` tracks `(algState, hypLabeling)` of `runExec` identically and
inspects `vertexEdges T (M₁ l_s)` for every queried label `l_s`. -/
private theorem simTicks_spec {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet] [Nonempty T.edgeSet]
    (A : ClassCAlgorithm (L := L) T) {c : ℝ} (hc : 0 < c) (t₁ m_A m : ℕ)
    (sw : ℕ → T.edgeSet) (st₀ : ExecState T A) (chunk : Fin m → T.edgeSet)
    (hchunk : ∀ i : Fin m, sw (evolverSteps c t₁ + i.val) = chunk i)
    (hm_eq : evolverSteps c (t₁ + m_A) - evolverSteps c t₁ = m)
    (U_max : Finset V) (H_goal : Finset (Fin m))
    (hend : endpointsOf H_goal chunk ⊆ U_max)
    (hstarts : ∀ s < m_A,
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
        (A.query
          (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₁ + s)).algState
          (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₁ + s)).hypLabeling).1 ∈ U_max) :
    let E := AdversarialEvolver.ofSeq (A := A) sw
    let M₁ := (runExec hT A E c st₀ t₁).trueLabeling
    ∀ (remTicks s : ℕ), s + remTicks = m_A →
      ∀ (fuel : ℕ) (K : Finset T.edgeSet) (Rem : Finset (Fin m))
        (knownAt : Fin m → Option T.edgeSet),
        SimInv K Rem knownAt chunk →
        K ⊆ edgesIncidentTo T U_max →
        (edgesIncidentTo T U_max).card ≤ K.card + fuel →
        (Finset.univ \ Rem) ∪
            (simTicks hT A c t₁ m M₁ s remTicks
              (runExec hT A E c st₀ (t₁ + s)).algState
              (runExec hT A E c st₀ (t₁ + s)).hypLabeling
              fuel K Rem knownAt).hitsOn chunk Rem = H_goal →
        ∃ (K_fin : Finset T.edgeSet) (Rem_fin : Finset (Fin m)),
          SimInv K_fin Rem_fin (fun i ↦ if i ∈ Rem_fin then none else some (chunk i)) chunk ∧
          K ⊆ K_fin ∧
          (∀ s', s ≤ s' → s' < m_A →
            vertexEdges T (M₁ (A.query
              (runExec hT A E c st₀ (t₁ + s')).algState
              (runExec hT A E c st₀ (t₁ + s')).hypLabeling).1) ⊆ K_fin) ∧
          (Finset.univ \ Rem_fin) ⊆ H_goal := by
  intro E M₁ remTicks
  induction remTicks with
  | zero =>
    intro s hs fuel K Rem knownAt hinv _ _ hH
    refine ⟨K, Rem, ⟨hinv.mem_rem_iff, fun i hi ↦ by simp [hi], fun i hi ↦ by simp [hi]⟩,
      Finset.Subset.rfl, fun s' hs1 hs2 ↦ by omega, ?_⟩
    rw [← hH]
    exact Finset.subset_union_left
  | succ remTicks ih =>
    intro s hs fuel K Rem knownAt hinv hK hbud hH
    let st_s := runExec hT A E c st₀ (t₁ + s)
    let q := A.query st_s.algState st_s.hypLabeling
    let r_s := evolverSteps c (t₁ + s) - evolverSteps c t₁
    have hrs_le : r_s ≤ m := by
      have h1 : evolverSteps c (t₁ + s) ≤ evolverSteps c (t₁ + m_A) :=
        evolverSteps_mono hc.le (by omega)
      omega
    have hM_s : st_s.trueLabeling q.1 = applyChunkPrefix chunk r_s (M₁ q.1) := by
      have hsw_shift : ∀ (d : ℕ), d ≤ m →
          trueLabelingAfter sw st₀.trueLabeling (evolverSteps c t₁ + d) q.1 =
            applyChunkPrefix chunk d (M₁ q.1) := by
        intro d
        induction d with
        | zero =>
          intro _
          simp only [add_zero, applyChunkPrefix]
          exact (congrArg (fun f : L ≃ V ↦ f q.1)
            (runExec_ofSeq_trueLabeling hT A sw hc st₀ t₁)).symm
        | succ d ihd =>
          intro hd
          have hlt : d < m := by omega
          rw [show evolverSteps c t₁ + (d + 1) = (evolverSteps c t₁ + d) + 1 by omega,
            trueLabelingAfter_succ, swapLabels_apply]
          simp only [applyChunkPrefix, hlt, ↓reduceDIte]
          rw [hchunk ⟨d, hlt⟩, ihd (by omega)]
      have hrun := runExec_ofSeq_trueLabeling hT A sw hc st₀ (t₁ + s)
      have hmono : evolverSteps c t₁ ≤ evolverSteps c (t₁ + s) := evolverSteps_mono hc.le (by omega)
      have heq : evolverSteps c (t₁ + s) = evolverSteps c t₁ + r_s := by dsimp [r_s]; omega
      have h1 : st_s.trueLabeling q.1 = trueLabelingAfter sw st₀.trueLabeling
          (evolverSteps c t₁ + r_s) q.1 := by
        dsimp only [st_s]; rw [hrun, heq]
      exact h1.trans (hsw_shift r_s hrs_le)
    let cont1 : V → SimCont T.edgeSet m := fun v_true f' K' R' ka' ↦
      let ans := treeOracleAt T hT v_true q.2
      let hyp' := Function.update st_s.hypLabeling q.1 (A.move st_s.algState st_s.hypLabeling ans)
      let algSt' := A.nextState st_s.algState st_s.hypLabeling ans
      simTicks hT A c t₁ m M₁ (s + 1) remTicks algSt' hyp' f' K' R' ka'
    obtain ⟨f1, K1, R1, ka1, vOut, hvOut, hinv1, hKK1, hvK1, hK1sub, hcf1, _, hH1⟩ :=
      traceLabelAux_spec chunk U_max H_goal hend r_s (M₁ q.1) 0 cont1
        fuel K Rem knownAt (by omega) (hstarts s (by omega)) hinv hK hbud hH
    have hvOut_eq : vOut = st_s.trueLabeling q.1 := by
      have h1 := hvOut (M₁ q.1) rfl
      simp only [zero_add] at h1
      exact h1.trans hM_s.symm
    have hstep_alg :
        (runExec hT A E c st₀ (t₁ + (s + 1))).algState =
          A.nextState st_s.algState st_s.hypLabeling (treeOracleAt T hT vOut q.2) ∧
        (runExec hT A E c st₀ (t₁ + (s + 1))).hypLabeling =
          Function.update st_s.hypLabeling q.1
            (A.move st_s.algState st_s.hypLabeling (treeOracleAt T hT vOut q.2)) := by
      have hsucc : t₁ + (s + 1) = (t₁ + s) + 1 := by omega
      rw [hsucc, runExec_succ, tickStep_eq, applyEvolverSwaps_algState,
        applyEvolverSwaps_hypLabeling, algStep_algState, algStep_hypLabeling]
      have hor : treeOracle T hT st_s.trueLabeling q.1 q.2 = treeOracleAt T hT vOut q.2 := by
        rw [hvOut_eq]; exact treeOracle_eq_treeOracleAt hT st_s.trueLabeling q.1 q.2
      exact ⟨by dsimp only [st_s, q] at hor ⊢; rw [hor],
        by dsimp only [st_s, q] at hor ⊢; rw [hor]⟩
    have hH1' :
        (Finset.univ \ R1) ∪
          (simTicks hT A c t₁ m M₁ (s + 1) remTicks
            (runExec hT A E c st₀ (t₁ + (s + 1))).algState
            (runExec hT A E c st₀ (t₁ + (s + 1))).hypLabeling
            f1 K1 R1 ka1).hitsOn chunk R1 = H_goal := by
      rw [hstep_alg.1, hstep_alg.2]
      exact hH1
    obtain ⟨K_fin, Rem_fin, hinv_fin, hK1_fin, hq_fin, hRem_sub⟩ :=
      ih (s + 1) (by omega) f1 K1 R1 ka1 hinv1 hK1sub (by omega) hH1'
    refine ⟨K_fin, Rem_fin, hinv_fin, hKK1.trans hK1_fin, ?_, hRem_sub⟩
    intro s' hs1 hs2
    by_cases hss' : s' = s
    · subst hss'
      exact hvK1.trans hK1_fin
    · exact hq_fin s' (by omega) hs2

/-- Complete adaptive inspector for a fixed prefix state `st₁` at time `t₁`:
first inspects all edges incident to displaced vertices `V'` at `t₁`, then simulates `m_A` ticks
of `A`, then pads to total depth `T_max`. -/
private noncomputable def buildSimTree {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    [Fintype L] {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet] [Nonempty T.edgeSet]
    (A : ClassCAlgorithm (L := L) T) (c : ℝ) (t₁ m_A m T_max : ℕ) (st₁ : ExecState T A) :
    AdaptiveTree T.edgeSet m T_max := by
  classical
  let V' : Finset V := (Finset.univ.filter fun l : L ↦
    st₁.trueLabeling l ≠ st₁.hypLabeling l).image st₁.trueLabeling
  exact inspectList (edgesIncidentTo T V').toList
    (simTicks hT A c t₁ m st₁.trueLabeling 0 m_A st₁.algState st₁.hypLabeling)
    T_max ∅ Finset.univ (fun _ ↦ none)

private theorem buildSimTree_valid {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    [Fintype L] {T : SimpleGraph V} (hT : T.IsTree) [Fintype T.edgeSet] [Nonempty T.edgeSet]
    (A : ClassCAlgorithm (L := L) T) (c : ℝ) (t₁ m_A m T_max : ℕ) (st₁ : ExecState T A)
    (hTmax : T_max ≤ Fintype.card T.edgeSet) :
    (buildSimTree hT A c t₁ m_A m T_max st₁).Valid ∅ Finset.univ := by
  classical
  unfold buildSimTree
  refine inspectList_valid _ _ (fun f' K' R' ka' hle' ↦
    simTicks_valid hT A c t₁ m st₁.trueLabeling m_A 0 st₁.algState st₁.hypLabeling
      f' K' R' ka' hle')
    T_max ∅ Finset.univ (fun _ ↦ none) (by simpa using hTmax)

/-- If a label `l` is never queried during ticks `[t₁, t₁ + m_A)`, its hypothesis stays constant. -/
private theorem hypLabeling_unchanged_of_not_queried {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T)
    (E : AdversarialEvolver T A) (c : ℝ) (st₀ : ExecState T A) (t₁ : ℕ) (l : L) :
    ∀ d : ℕ,
      (∀ s < d, (A.query (runExec hT A E c st₀ (t₁ + s)).algState
        (runExec hT A E c st₀ (t₁ + s)).hypLabeling).1 ≠ l) →
      (runExec hT A E c st₀ (t₁ + d)).hypLabeling l =
        (runExec hT A E c st₀ t₁).hypLabeling l
  | 0, _ => rfl
  | d + 1, hnq => by
    have hsucc : t₁ + (d + 1) = (t₁ + d) + 1 := by omega
    rw [hsucc, runExec_succ, tickStep_eq, applyEvolverSwaps_hypLabeling, algStep_hypLabeling]
    have hneq : (A.query (runExec hT A E c st₀ (t₁ + d)).algState
        (runExec hT A E c st₀ (t₁ + d)).hypLabeling).1 ≠ l := hnq d (Nat.lt_succ_self d)
    rw [Function.update_of_ne hneq.symm]
    exact hypLabeling_unchanged_of_not_queried hT A E c st₀ t₁ l d fun s hs ↦
      hnq s (Nat.lt_succ_of_lt hs)

/-- An isolated swap `chunk i` in `chunk` leaves both of its endpoints transposed at the end of the
chunk. -/
private theorem applyChunkPrefix_isolated {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] {m : ℕ} (chunk : Fin m → T.edgeSet) {i : Fin m}
    (hi : i ∈ isoIndices T chunk) {u : V} (hu : u ∈ (chunk i).1) :
    ∀ r ≤ m,
      applyChunkPrefix chunk r u = if i.val < r then swapSym2 (chunk i).1 u else u := by
  intro r
  induction r with
  | zero => intro _; simp [applyChunkPrefix]
  | succ r ih =>
    intro hr
    have hlt : r < m := by omega
    simp only [applyChunkPrefix, hlt, ↓reduceDIte, ih (by omega)]
    by_cases hri : r = i.val
    · have hfe : (⟨r, hlt⟩ : Fin m) = i := Fin.ext hri
      have h1 : ¬(i.val < r) := by omega
      have h2 : i.val < r + 1 := by omega
      simp only [h1, h2, ↓reduceIte, hfe]
    · have hne : (⟨r, hlt⟩ : Fin m) ≠ i := fun h ↦ hri (congrArg Fin.val h)
      have hu_not : u ∉ (chunk ⟨r, hlt⟩).1 := isoIndices_vertex_disjoint hi hne.symm hu
      have hsv_mem : swapSym2 (chunk i).1 u ∈ (chunk i).1 := by
        rcases hci : chunk i with ⟨es, _⟩
        rw [hci] at hu
        induction es using Sym2.ind with
        | _ a b =>
          dsimp at hu ⊢
          rw [Sym2.mem_iff] at hu ⊢
          rcases hu with rfl | rfl
          · right; simp
          · left; simp
      have hsv_not : swapSym2 (chunk i).1 u ∉ (chunk ⟨r, hlt⟩).1 :=
        isoIndices_vertex_disjoint hi hne.symm hsv_mem
      by_cases hir : i.val < r
      · have h2 : i.val < r + 1 := by omega
        simp only [hir, h2, ↓reduceIte]
        exact swapSym2_apply_of_not_mem hsv_not
      · have h2 : ¬(i.val < r + 1) := by omega
        simp only [hir, h2, ↓reduceIte]
        exact swapSym2_apply_of_not_mem hu_not

/-- **Deterministic Lower-Bound Core**: whenever `D(t₁) ≤ 4 * m_A`, `T_max = 7 * k₁ * m_A`,
`B ≤ m_A`, and the adaptive simulator `buildSimTree` discovers `< B` hits on `chunk`, we have
`2 * (|isoIndices T chunk| - B) ≤ overallDist` at time `t₁ + m_A`. -/
private theorem simTree_soundness {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    [Fintype L] {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj] [Fintype T.edgeSet]
    [Nonempty T.edgeSet] (A : ClassCAlgorithm (L := L) T) {c : ℝ} (hc : 0 < c)
    {k₁ : ℕ} (hdeg : ∀ v : V, T.degree v ≤ k₁)
    (t₁ m_A m B : ℕ) (hm : 0 < m) (sw : ℕ → T.edgeSet) (st₀ : ExecState T A)
    (chunk : Fin m → T.edgeSet)
    (hchunk : ∀ i : Fin m, sw (evolverSteps c t₁ + i.val) = chunk i)
    (hm_eq : evolverSteps c (t₁ + m_A) - evolverSteps c t₁ = m)
    (hD1 : overallDist T
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).trueLabeling
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁).hypLabeling ≤ 4 * m_A)
    (hBmA : B ≤ m_A)
    (hhits_lt : ((buildSimTree hT A c t₁ m_A m (7 * k₁ * m_A)
      (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t₁)).hitsOn chunk Finset.univ).card < B) :
    2 * ((isoIndices T chunk).card - B) ≤
      overallDist T
        (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₁ + m_A)).trueLabeling
        (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ (t₁ + m_A)).hypLabeling := by
  classical
  let E := AdversarialEvolver.ofSeq (A := A) sw
  let st₁ := runExec hT A E c st₀ t₁
  let M₁ := st₁.trueLabeling
  let V' : Finset V := (Finset.univ.filter fun l : L ↦
    st₁.trueLabeling l ≠ st₁.hypLabeling l).image st₁.trueLabeling
  let Starts : Finset V := (Finset.range m_A).image fun s ↦
    M₁ (A.query (runExec hT A E c st₀ (t₁ + s)).algState
      (runExec hT A E c st₀ (t₁ + s)).hypLabeling).1
  let H_goal : Finset (Fin m) :=
    (buildSimTree hT A c t₁ m_A m (7 * k₁ * m_A) st₁).hitsOn chunk Finset.univ
  let U_max : Finset V := V' ∪ Starts ∪ endpointsOf H_goal chunk
  have hV'_card : V'.card ≤ 4 * m_A := by
    calc
      V'.card ≤ (Finset.univ.filter fun l : L ↦
          st₁.trueLabeling l ≠ st₁.hypLabeling l).card := Finset.card_image_le
      _ ≤ overallDist T st₁.trueLabeling st₁.hypLabeling :=
            card_displaced_le_overallDist hT.connected _ _
      _ ≤ 4 * m_A := hD1
  have hU_card : U_max.card ≤ 7 * m_A := by
    have hS : Starts.card ≤ m_A := Finset.card_image_le.trans (by simp)
    have hE : (endpointsOf H_goal chunk).card ≤ 2 * H_goal.card := card_endpointsOf_le H_goal chunk
    have h1 := Finset.card_union_le (V' ∪ Starts) (endpointsOf H_goal chunk)
    have h2 := Finset.card_union_le V' Starts
    have hHlt : H_goal.card < B := hhits_lt
    dsimp only [U_max]
    omega
  have hbud : (edgesIncidentTo T U_max).card ≤ 7 * k₁ * m_A := by
    calc
      (edgesIncidentTo T U_max).card ≤ k₁ * U_max.card := card_edgesIncidentTo_le hdeg U_max
      _ ≤ k₁ * (7 * m_A) := Nat.mul_le_mul_left k₁ hU_card
      _ = 7 * k₁ * m_A := by ring
  have hinv0 : SimInv (∅ : Finset T.edgeSet) Finset.univ (fun _ ↦ none) chunk :=
    ⟨fun _ ↦ by simp, fun _ _ ↦ rfl, fun _ h ↦ absurd (Finset.mem_univ _) h⟩
  have hhes : ∀ e ∈ (edgesIncidentTo T V').toList, e ∈ edgesIncidentTo T U_max := by
    intro e he
    rw [Finset.mem_toList] at he
    rcases (Finset.mem_filter.mp he).2 with ⟨v, hvV', hve⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v,
      Finset.mem_union_left _ (Finset.mem_union_left _ hvV'), hve⟩
  obtain ⟨f1, K1, R1, ka1, hinv1, _, hV'K1, hK1sub, hcf1, _, hhits1⟩ :=
    inspectList_spec chunk (edgesIncidentTo T U_max) (edgesIncidentTo T V').toList
      (simTicks hT A c t₁ m M₁ 0 m_A st₁.algState st₁.hypLabeling)
      (7 * k₁ * m_A) ∅ Finset.univ (fun _ ↦ none) hinv0 (Finset.empty_subset _) hhes
      (by simpa using hbud)
  have hH1 : (Finset.univ \ R1) ∪
      (simTicks hT A c t₁ m M₁ 0 m_A
        (runExec hT A E c st₀ (t₁ + 0)).algState
        (runExec hT A E c st₀ (t₁ + 0)).hypLabeling
        f1 K1 R1 ka1).hitsOn chunk R1 = H_goal := by
    have h0 : (Finset.univ \ (Finset.univ : Finset (Fin m))) ∪
        (buildSimTree hT A c t₁ m_A m (7 * k₁ * m_A) st₁).hitsOn chunk Finset.univ = H_goal := by
      simp [H_goal]
    simpa only [add_zero, buildSimTree] using hhits1.symm.trans h0
  obtain ⟨K_fin, Rem_fin, hinv_fin, hK1_fin, hq_fin, hRem_sub⟩ :=
    simTicks_spec hT A hc t₁ m_A m sw st₀ chunk hchunk hm_eq U_max H_goal
      Finset.subset_union_right
      (fun s hs ↦ Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩)))
      m_A 0 (by omega) f1 K1 R1 ka1 hinv1 hK1sub (by rw [hcf1]; simpa using hbud) hH1
  let GoodIso : Finset (Fin m) := (isoIndices T chunk).filter fun i ↦ chunk i ∉ K_fin
  have hGood_card : (isoIndices T chunk).card - B ≤ GoodIso.card := by
    have hbad_sub : ((isoIndices T chunk).filter fun i ↦ chunk i ∈ K_fin) ⊆ H_goal := by
      intro i hi
      have hK : chunk i ∈ K_fin := (Finset.mem_filter.mp hi).2
      have hnotR : i ∉ Rem_fin := fun hR ↦ ((hinv_fin.mem_rem_iff i).mp hR) hK
      exact hRem_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotR⟩)
    have hbad_le : ((isoIndices T chunk).filter fun i ↦ chunk i ∈ K_fin).card ≤ H_goal.card :=
      Finset.card_le_card hbad_sub
    have hpart : (isoIndices T chunk).card =
        GoodIso.card + ((isoIndices T chunk).filter fun i ↦ chunk i ∈ K_fin).card := by
      rw [add_comm]
      exact (Finset.card_filter_add_card_filter_not (s := isoIndices T chunk)
        (p := fun i ↦ chunk i ∈ K_fin)).symm
    have hHlt : H_goal.card < B := hhits_lt
    omega
  let i0 : Fin m := ⟨0, hm⟩
  let BadLabels : Finset L := Finset.univ.filter fun l : L ↦
    ∃ i ∈ GoodIso, M₁ l ∈ (chunk i).1
  have hBadLabels_card : BadLabels.card = 2 * GoodIso.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun l : L ↦ if h : ∃ i ∈ GoodIso, M₁ l ∈ (chunk i).1 then h.choose else i0)
      (s := BadLabels) (t := GoodIso)
      (fun l hl ↦ by
        have hex : ∃ i ∈ GoodIso, M₁ l ∈ (chunk i).1 := (Finset.mem_filter.mp hl).2
        simp only [hex, ↓reduceDIte]
        exact hex.choose_spec.1)
    have huniq (l : L) {i₁ i₂ : Fin m} (h1 : i₁ ∈ GoodIso)
        (hm1 : M₁ l ∈ (chunk i₁).1) (hm2 : M₁ l ∈ (chunk i₂).1) : i₁ = i₂ := by
      by_contra hne
      exact isoIndices_vertex_disjoint (Finset.mem_filter.mp h1).1 hne hm1 hm2
    rw [hfib]
    have hfiber2 (i : Fin m) (hi : i ∈ GoodIso) :
        (BadLabels.filter fun l ↦
          (if h : ∃ j ∈ GoodIso, M₁ l ∈ (chunk j).1 then h.choose else i0) = i).card = 2 := by
      rcases hci : chunk i with ⟨es, hes⟩
      induction es using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := (T.mem_edgeSet.mp hes).ne
        have heq_set :
            (BadLabels.filter fun l ↦
              (if h : ∃ j ∈ GoodIso, M₁ l ∈ (chunk j).1 then h.choose else i0) = i) =
              {M₁.symm u, M₁.symm v} := by
          ext l
          simp only [Finset.mem_filter, BadLabels, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hex, hch⟩
            simp only [hex, ↓reduceDIte] at hch
            have hmem : M₁ l ∈ (chunk i).1 := hch ▸ hex.choose_spec.2
            rw [hci, Sym2.mem_iff] at hmem
            rcases hmem with h1 | h2
            · left; exact M₁.injective (by simpa using h1)
            · right; exact M₁.injective (by simpa using h2)
          · rintro (rfl | rfl)
            · have hex : ∃ j ∈ GoodIso, M₁ (M₁.symm u) ∈ (chunk j).1 :=
                ⟨i, hi, by rw [M₁.apply_symm_apply, hci]; exact Sym2.mem_mk_left u v⟩
              refine ⟨hex, ?_⟩
              simp only [hex, ↓reduceDIte]
              exact huniq _ hex.choose_spec.1 hex.choose_spec.2
                (by rw [M₁.apply_symm_apply, hci]; exact Sym2.mem_mk_left u v)
            · have hex : ∃ j ∈ GoodIso, M₁ (M₁.symm v) ∈ (chunk j).1 :=
                ⟨i, hi, by rw [M₁.apply_symm_apply, hci]; exact Sym2.mem_mk_right u v⟩
              refine ⟨hex, ?_⟩
              simp only [hex, ↓reduceDIte]
              exact huniq _ hex.choose_spec.1 hex.choose_spec.2
                (by rw [M₁.apply_symm_apply, hci]; exact Sym2.mem_mk_right u v)
        rw [heq_set, Finset.card_pair (fun h ↦ huv (M₁.symm.injective h))]
    rw [Finset.sum_congr rfl fun i hi ↦ hfiber2 i hi]
    simp [mul_comm]
  have hdist_ge1 (l : L) (hl : l ∈ BadLabels) :
      1 ≤ T.dist
        ((runExec hT A E c st₀ (t₁ + m_A)).trueLabeling l)
        ((runExec hT A E c st₀ (t₁ + m_A)).hypLabeling l) := by
    rcases (Finset.mem_filter.mp hl).2 with ⟨i, hiGood, hlmem⟩
    have hiIso : i ∈ isoIndices T chunk := (Finset.mem_filter.mp hiGood).1
    have hiNotK : chunk i ∉ K_fin := (Finset.mem_filter.mp hiGood).2
    have hhyp1 : st₁.hypLabeling l = M₁ l := by
      by_contra hne
      have hv' : M₁ l ∈ V' :=
        Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hne⟩, rfl⟩
      have hedge : chunk i ∈ edgesIncidentTo T V' :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, M₁ l, hv', hlmem⟩
      exact hiNotK (hK1_fin (hV'K1 (chunk i) (Finset.mem_toList.mpr hedge)))
    have hnotq : ∀ s < m_A, (A.query (runExec hT A E c st₀ (t₁ + s)).algState
        (runExec hT A E c st₀ (t₁ + s)).hypLabeling).1 ≠ l := by
      intro s hs heq
      have hsub := hq_fin s (Nat.zero_le s) hs
      rw [heq] at hsub
      exact hiNotK (hsub ((mem_vertexEdges_iff T (M₁ l) (chunk i)).mpr hlmem))
    have hhyp_end : (runExec hT A E c st₀ (t₁ + m_A)).hypLabeling l = M₁ l :=
      (hypLabeling_unchanged_of_not_queried hT A E c st₀ t₁ l m_A hnotq).trans hhyp1
    have htrue_end : (runExec hT A E c st₀ (t₁ + m_A)).trueLabeling l =
        swapSym2 (chunk i).1 (M₁ l) := by
      have hsw_shift : ∀ (d : ℕ), d ≤ m →
          trueLabelingAfter sw st₀.trueLabeling (evolverSteps c t₁ + d) l =
            applyChunkPrefix chunk d (M₁ l) := by
        intro d
        induction d with
        | zero =>
          intro _
          simp only [add_zero, applyChunkPrefix]
          exact (congrArg (fun f : L ≃ V ↦ f l)
            (runExec_ofSeq_trueLabeling hT A sw hc st₀ t₁)).symm
        | succ d ihd =>
          intro hd
          have hlt : d < m := by omega
          rw [show evolverSteps c t₁ + (d + 1) = (evolverSteps c t₁ + d) + 1 by omega,
            trueLabelingAfter_succ, swapLabels_apply]
          simp only [applyChunkPrefix, hlt, ↓reduceDIte]
          rw [hchunk ⟨d, hlt⟩, ihd (by omega)]
      have hrun := runExec_ofSeq_trueLabeling hT A sw hc st₀ (t₁ + m_A)
      have hmono : evolverSteps c t₁ ≤ evolverSteps c (t₁ + m_A) :=
        evolverSteps_mono hc.le (by omega)
      have heq : evolverSteps c (t₁ + m_A) = evolverSteps c t₁ + m := by omega
      have h1 : (runExec hT A E c st₀ (t₁ + m_A)).trueLabeling l =
          applyChunkPrefix chunk m (M₁ l) := by
        rw [hrun, heq]; exact hsw_shift m le_rfl
      rw [h1, applyChunkPrefix_isolated chunk hiIso hlmem m le_rfl]
      simp only [i.isLt, ↓reduceIte]
    rw [htrue_end, hhyp_end]
    have hadj : T.Adj (M₁ l) (swapSym2 (chunk i).1 (M₁ l)) := swapSym2_adj (chunk i).2 hlmem
    have hd1 : T.dist (swapSym2 (chunk i).1 (M₁ l)) (M₁ l) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm
    omega
  calc
    2 * ((isoIndices T chunk).card - B) ≤ 2 * GoodIso.card := Nat.mul_le_mul_left 2 hGood_card
    _ = BadLabels.card := hBadLabels_card.symm
    _ = ∑ _ ∈ BadLabels, 1 := by simp
    _ ≤ ∑ l ∈ BadLabels, T.dist ((runExec hT A E c st₀ (t₁ + m_A)).trueLabeling l)
          ((runExec hT A E c st₀ (t₁ + m_A)).hypLabeling l) :=
        Finset.sum_le_sum fun l hl ↦ hdist_ge1 l hl
    _ ≤ overallDist T (runExec hT A E c st₀ (t₁ + m_A)).trueLabeling
          (runExec hT A E c st₀ (t₁ + m_A)).hypLabeling := by
        rw [overallDist_eq_sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

end AdaptiveSimulation

section MainTheorem

/-- **Theorem `thm:lower_bound` (`main.tex:169-199`)**:
For any maximum degree bound `k` and any speedup factor `c ≥ 1`, there exist positive constants
`γ, α > 0`, a size threshold `N₀`, and a time threshold `t₀ : ℕ → ℕ` such that for every finite
tree `T` of size `n ≥ N₀` and maximum degree `≤ k`, every adaptive class-`C` algorithm `A`, every
initial state `st₀`, every time `t ≥ t₀ n`, and every random-swap horizon `M ≥ evolverSteps c t`,
the overall distance at time `t` under the uniform random evolver is at least `γ * n` with
probability at least `1 - exp (-α * n)`. -/
theorem distance_lower_bound (k : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    ∃ (γ α : ℝ) (N₀ : ℕ) (t₀ : ℕ → ℕ),
      0 < γ ∧ 0 < α ∧
      ∀ {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype L]
        {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj] [Fintype T.edgeSet]
        [Nonempty T.edgeSet] {n : ℕ},
        Fintype.card V = n → N₀ ≤ n → (∀ v : V, T.degree v ≤ k) →
        ∀ (A : ClassCAlgorithm (L := L) T) (st₀ : ExecState T A)
          (e₀ : T.edgeSet) (t M : ℕ),
          t₀ n ≤ t → evolverSteps c t ≤ M →
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
              {f |
                let E := AdversarialEvolver.ofSeq (A := A) (extendSwaps e₀ f)
                (overallDist T (runExec hT A E c st₀ t).trueLabeling
                  (runExec hT A E c st₀ t).hypLabeling : ℝ) < γ * (n : ℝ)}).toReal ≤
            Real.exp (-α * (n : ℝ)) := by
  classical
  have hc0 : 0 < c := by linarith
  let k₁ : ℕ := max k 1
  have hk₁_pos : 1 ≤ k₁ := le_max_right k 1
  let w : ℕ := 600 * k₁
  have hw_pos : 0 < w := by dsimp [w]; omega
  let γ : ℝ := 1 / (4 * c * (w : ℝ))
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  let α : ℝ := 2 / (225 * c * (w : ℝ))
  have hα0 : 0 < α := by dsimp [α]; positivity
  let N₀ : ℕ := max (max 100 (Nat.ceil (80 * c * (w : ℝ)) + 1)) (Nat.ceil (Real.log 2 / α) + 1)
  refine ⟨γ, α, N₀, fun n ↦ n / w, hγ0, hα0, ?_⟩
  intro V L _ _ _ _ T hT _ _ _ n hcard hN hdeg A st₀ e₀ t M ht hM
  dsimp only at ht
  have hdeg1 : ∀ v : V, T.degree v ≤ k₁ := fun v ↦ (hdeg v).trans (le_max_left k 1)
  have hn100 : 100 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hn80 : 80 * c * (w : ℝ) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (80 * c * (w : ℝ)) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hnlog : Real.log 2 / α ≤ (n : ℝ) := by
    have h1 : Nat.ceil (Real.log 2 / α) ≤ n :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let m_A : ℕ := n / w
  have ht_ge : m_A ≤ t := ht
  let t₁ : ℕ := t - m_A
  have ht₁_add : t₁ + m_A = t := Nat.sub_add_cancel ht_ge
  have ht₁_le : t₁ ≤ t := Nat.sub_le t m_A
  have ht_sub : t - t₁ = m_A := by rw [← ht₁_add]; exact Nat.add_sub_cancel_left t₁ m_A
  let r₁ : ℕ := evolverSteps c t₁
  let r₂ : ℕ := evolverSteps c t
  have hr₁₂ : r₁ ≤ r₂ := evolverSteps_mono hc0.le ht₁_le
  let m_E : ℕ := r₂ - r₁
  have hmE_lt : (m_E : ℝ) < (m_A : ℝ) / c + 1 := by
    have h := evolverSteps_sub_lt_div_add_one hc0 ht₁_le
    rw [ht_sub] at h
    exact h
  have hmE_gt : (m_A : ℝ) / c - 1 < (m_E : ℝ) := by
    have h := div_sub_one_lt_evolverSteps_sub hc0 ht₁_le
    rw [ht_sub] at h
    exact h
  have hmE_le_mA : m_E ≤ m_A := by
    have hdiv : (m_A : ℝ) / c ≤ (m_A : ℝ) := div_le_self (Nat.cast_nonneg _) hc
    have hlt : (m_E : ℝ) < (m_A : ℝ) + 1 := by linarith
    have hltN : m_E < m_A + 1 := by exact_mod_cast hlt
    omega
  have hmA_ge : (n : ℝ) / (w : ℝ) - 1 < (m_A : ℝ) := by
    have hlt : n < (m_A + 1) * w := by
      have := Nat.lt_div_mul_add hw_pos (a := n)
      dsimp only [m_A]
      linarith
    have hltR : (n : ℝ) < ((m_A : ℝ) + 1) * (w : ℝ) := by exact_mod_cast hlt
    have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw_pos
    have hdiv := (div_lt_iff₀ hwR).mpr hltR
    linarith
  have hmA_le : (m_A : ℝ) ≤ (n : ℝ) / (w : ℝ) := by
    have hle : m_A * w ≤ n := Nat.div_mul_le_self n w
    have hleR : (m_A : ℝ) * (w : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    exact (le_div_iff₀ (Nat.cast_pos.mpr hw_pos)).mpr hleR
  have hmE_ge_half : (n : ℝ) / (2 * c * (w : ℝ)) ≤ (m_E : ℝ) := by
    have hnw : 80 * c ≤ (n : ℝ) / (w : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr hw_pos)).mpr (by linarith)
    have h1 : (m_A : ℝ) / c - 1 > ((n : ℝ) / (w : ℝ) - 1) / c - 1 := by
      have := div_lt_div_of_pos_right hmA_ge hc0
      linarith
    have h2 : ((n : ℝ) / (w : ℝ) - 1) / c - 1 =
        (n : ℝ) / (c * (w : ℝ)) - 1 / c - 1 := by
      field_simp [hc0.ne', (Nat.cast_ne_zero.mpr hw_pos.ne')]
    have h3 : (n : ℝ) / (2 * c * (w : ℝ)) + 1 / c + 1 ≤ (n : ℝ) / (c * (w : ℝ)) := by
      have h1c : 1 / c ≤ 1 := div_le_one_of_le₀ hc hc0.le
      have h40 : 40 ≤ (n : ℝ) / (2 * c * (w : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hhalf : (n : ℝ) / (c * (w : ℝ)) = 2 * ((n : ℝ) / (2 * c * (w : ℝ))) := by
        field_simp [hc0.ne', (Nat.cast_ne_zero.mpr hw_pos.ne')]
      linarith
    linarith
  have hmE_ge_20 : 20 ≤ m_E := by
    have h40 : (40 : ℝ) ≤ (n : ℝ) / (2 * c * (w : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have : (20 : ℝ) ≤ (m_E : ℝ) := by linarith
    exact_mod_cast this
  have hE_card : Fintype.card T.edgeSet + 1 = n := by
    rw [← hcard]; exact card_edgeSet_eq_pred hT
  have hTmax_small : 50 * (7 * k₁ * m_A) ≤ Fintype.card T.edgeSet := by
    have hmul : m_A * w ≤ n := Nat.div_mul_le_self n w
    have h350 : 50 * (7 * k₁ * m_A) = 350 * (k₁ * m_A) := by ring
    have h600 : m_A * w = 600 * (k₁ * m_A) := by dsimp [w]; ring
    omega
  have hiso_small : 10 * m_E * (2 * k₁ + 1) ≤ Fintype.card T.edgeSet := by
    have hmul : m_A * w ≤ n := Nat.div_mul_le_self n w
    have h600 : m_A * w = 600 * (k₁ * m_A) := by dsimp [w]; ring
    have h3k : 2 * k₁ + 1 ≤ 3 * k₁ := by omega
    have h1 : 10 * m_E * (2 * k₁ + 1) ≤ 10 * m_A * (3 * k₁) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 10 hmE_le_mA) h3k
    have h2 : 10 * m_A * (3 * k₁) = 30 * (k₁ * m_A) := by ring
    omega
  let B : ℕ := Nat.ceil ((m_E : ℝ) / 10)
  have hB_ge : (m_E : ℝ) / 10 ≤ (B : ℝ) := Nat.le_ceil _
  have hB_le : (B : ℝ) ≤ (3 / 20 : ℝ) * (m_E : ℝ) := by
    have hceil : (B : ℝ) ≤ (m_E : ℝ) / 10 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hm20 : (20 : ℝ) ≤ (m_E : ℝ) := by exact_mod_cast hmE_ge_20
    linarith
  have hB_le_mA : B ≤ m_A := by
    have h1 : (B : ℝ) ≤ (m_E : ℝ) := by linarith
    have h2 : B ≤ m_E := by exact_mod_cast h1
    omega
  have hγn_le_mA : γ * (n : ℝ) ≤ (m_A : ℝ) := by
    have h1 : γ * (n : ℝ) = (n : ℝ) / (4 * c * (w : ℝ)) := by dsimp [γ]; ring
    have h2 : (n : ℝ) / (4 * c * (w : ℝ)) ≤ (m_E : ℝ) := by
      have : (n : ℝ) / (4 * c * (w : ℝ)) ≤ (n : ℝ) / (2 * c * (w : ℝ)) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
        have : (0 : ℝ) < c * (w : ℝ) := by positivity
        linarith
      linarith
    have h3 : (m_E : ℝ) ≤ (m_A : ℝ) := by exact_mod_cast hmE_le_mA
    linarith
  let Bad : (Fin M → T.edgeSet) → Prop := fun f ↦
    let E := AdversarialEvolver.ofSeq (A := A) (extendSwaps e₀ f)
    (overallDist T (runExec hT A E c st₀ t).trueLabeling
      (runExec hT A E c st₀ t).hypLabeling : ℝ) < γ * (n : ℝ)
  have hbound : ∀ _ : Fin M → T.edgeSet, r₁ + m_E ≤ M := fun _ ↦ by
    dsimp only [r₁, m_E, r₂]; omega
  have hlocal : ∀ f g : Fin M → T.edgeSet,
      (∀ i : Fin M, i.val < r₁ + m_E → f i = g i) → (Bad f ↔ Bad g) := by
    intro f g hpre
    have hrun := runExec_ofSeq_eq_of_prefix hT A hc0 st₀ (t := t)
      (sw₁ := extendSwaps e₀ f) (sw₂ := extendSwaps e₀ g) (fun r hr ↦ by
        have hrM : r < M := lt_of_lt_of_le hr hM
        rw [extendSwaps_of_lt _ _ hrM, extendSwaps_of_lt _ _ hrM]
        exact hpre ⟨r, hrM⟩ (by dsimp only [r₁, m_E, r₂]; omega))
    simp only [Bad, hrun]
  refine uniformOfFintype_stopping_chunk_bound (m := m_E) (fun _ ↦ r₁) Bad
    (Real.exp_pos _).le hbound (fun _ _ _ ↦ rfl) hlocal ?_
  intro f₀
  let E₀ := AdversarialEvolver.ofSeq (A := A) (extendSwaps e₀ f₀)
  let st₁ := runExec hT A E₀ c st₀ t₁
  let D₁ : ℕ := overallDist T st₁.trueLabeling st₁.hypLabeling
  have hst₁_eq (chunk : Fin m_E → T.edgeSet) :
      runExec hT A (AdversarialEvolver.ofSeq (extendSwaps e₀ (spliceChunk r₁ f₀ chunk))) c st₀ t₁ =
        st₁ := by
    refine runExec_ofSeq_eq_of_prefix hT A hc0 st₀ (t := t₁) (fun r hr ↦ ?_)
    have hrM : r < M := by dsimp only [r₁, r₂] at hr hr₁₂ hM ⊢; omega
    rw [extendSwaps_of_lt _ _ hrM, extendSwaps_of_lt _ _ hrM,
      spliceChunk_of_lt r₁ f₀ chunk hr]
  by_cases hD1_big : (m_A : ℝ) + 2 * (m_E : ℝ) + γ * (n : ℝ) ≤ (D₁ : ℝ)
  · have hempty : ∀ chunk : Fin m_E → T.edgeSet, ¬Bad (spliceChunk r₁ f₀ chunk) := by
      intro chunk hbad
      let Esp := AdversarialEvolver.ofSeq (A := A) (extendSwaps e₀ (spliceChunk r₁ f₀ chunk))
      have hsub := (overallDist_runExec_sub_le hT A Esp hc0 st₀ ht₁_le).2
      rw [hst₁_eq chunk, ht_sub] at hsub
      have hsubR : (D₁ : ℝ) ≤
          (overallDist T (runExec hT A Esp c st₀ t).trueLabeling
            (runExec hT A Esp c st₀ t).hypLabeling : ℝ) +
            (m_A : ℝ) + 2 * (m_E : ℝ) := by
        have hnat : D₁ ≤ overallDist T (runExec hT A Esp c st₀ t).trueLabeling
            (runExec hT A Esp c st₀ t).hypLabeling + m_A + 2 * m_E := by
          simpa [D₁, m_E, r₁, r₂] using hsub
        exact_mod_cast hnat
      dsimp only [Bad] at hbad
      linarith
    have hset : {chunk : Fin m_E → T.edgeSet | Bad (spliceChunk r₁ f₀ chunk)} = ∅ := by
      ext chunk; simp [hempty chunk]
    rw [hset]
    simp [(Real.exp_pos _).le]
  · push Not at hD1_big
    have hD1_le : D₁ ≤ 4 * m_A := by
      have h1 : (D₁ : ℝ) < 4 * (m_A : ℝ) := by
        have hmE_R : (m_E : ℝ) ≤ (m_A : ℝ) := by exact_mod_cast hmE_le_mA
        linarith
      have h2 : D₁ < 4 * m_A := by exact_mod_cast h1
      omega
    let tree := buildSimTree hT A c t₁ m_A m_E (7 * k₁ * m_A) st₁
    have hvalid : tree.Valid ∅ Finset.univ :=
      buildSimTree_valid hT A c t₁ m_A m_E (7 * k₁ * m_A) st₁ (by omega)
    let BadIso : (Fin m_E → T.edgeSet) → Prop := fun chunk ↦
      ((isoIndices T chunk).card : ℝ) ≤ (m_E : ℝ) / 2
    let BadHits : (Fin m_E → T.edgeSet) → Prop := fun chunk ↦
      B ≤ (tree.hitsOn chunk Finset.univ).card
    have himp : ∀ chunk : Fin m_E → T.edgeSet,
        Bad (spliceChunk r₁ f₀ chunk) → BadIso chunk ∨ BadHits chunk := by
      intro chunk hbad
      by_contra hneither
      dsimp only [BadIso, BadHits] at hneither
      push Not at hneither
      rcases hneither with ⟨hiso_gt, hhits_lt⟩
      have hchunk_eq : ∀ i : Fin m_E,
          extendSwaps e₀ (spliceChunk r₁ f₀ chunk) (r₁ + i.val) = chunk i := by
        intro i
        have hiM : r₁ + i.val < M := by dsimp only [r₁, m_E, r₂] at hM ⊢; omega
        rw [extendSwaps_of_lt _ _ hiM,
          spliceChunk_of_mem r₁ f₀ chunk (by dsimp; omega) (by dsimp; omega)]
        congr 1; apply Fin.ext; dsimp; omega
      have hsound := simTree_soundness hT A hc0 hdeg1 t₁ m_A m_E B (by omega)
        (extendSwaps e₀ (spliceChunk r₁ f₀ chunk)) st₀ chunk hchunk_eq
        (by rw [ht₁_add]) (by rwa [hst₁_eq chunk]) hB_le_mA
        (by rwa [hst₁_eq chunk])
      rw [ht₁_add] at hsound
      have hsoundR : 2 * (((isoIndices T chunk).card : ℝ) - (B : ℝ)) ≤
          (overallDist T
            (runExec hT A (AdversarialEvolver.ofSeq (extendSwaps e₀ (spliceChunk r₁ f₀ chunk)))
              c st₀ t).trueLabeling
            (runExec hT A (AdversarialEvolver.ofSeq (extendSwaps e₀ (spliceChunk r₁ f₀ chunk)))
              c st₀ t).hypLabeling : ℝ) := by
        have hB_lt_iso : B ≤ (isoIndices T chunk).card := by
          have : (B : ℝ) ≤ ((isoIndices T chunk).card : ℝ) := by linarith
          exact_mod_cast this
        have hR : (2 * ((isoIndices T chunk).card - B) : ℕ) ≤
            overallDist T
              (runExec hT A (AdversarialEvolver.ofSeq (extendSwaps e₀ (spliceChunk r₁ f₀ chunk)))
                c st₀ t).trueLabeling
              (runExec hT A (AdversarialEvolver.ofSeq (extendSwaps e₀ (spliceChunk r₁ f₀ chunk)))
                c st₀ t).hypLabeling := hsound
        have hcast : ((2 * ((isoIndices T chunk).card - B) : ℕ) : ℝ) =
            2 * (((isoIndices T chunk).card : ℝ) - (B : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_sub hB_lt_iso]; push_cast; ring
        rw [← hcast]
        exact_mod_cast hR
      have h710 : γ * (n : ℝ) ≤ (7 / 10 : ℝ) * (m_E : ℝ) := by
        have h1 : γ * (n : ℝ) = (1 / 2 : ℝ) * ((n : ℝ) / (2 * c * (w : ℝ))) := by
          dsimp [γ]; field_simp [hc0.ne', (Nat.cast_ne_zero.mpr hw_pos.ne')]; ring
        linarith
      dsimp only [Bad] at hbad
      linarith
    have htail1 :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m_E → T.edgeSet)).toOuterMeasure
            {chunk | BadIso chunk}).toReal ≤ Real.exp (-(8 / 225 : ℝ) * (m_E : ℝ)) :=
      isolatedSwaps_lower_tail hdeg1 (by omega) hiso_small
    have htail2 :
        ((Cslib.Probability.PMF.uniformOfFintype (Fin m_E → T.edgeSet)).toOuterMeasure
            {chunk | BadHits chunk}).toReal ≤ Real.exp (-(4 / 75 : ℝ) * (m_E : ℝ)) :=
      adaptiveTree_hits_tail tree hvalid hTmax_small hB_ge
    have hexp_cmp : Real.exp (-(4 / 75 : ℝ) * (m_E : ℝ)) ≤ Real.exp (-(8 / 225 : ℝ) * (m_E : ℝ)) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m_E])
    have hexp_n : Real.exp (-(8 / 225 : ℝ) * (m_E : ℝ)) ≤ Real.exp (-2 * α * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 2 * α * (n : ℝ) = (8 / 225 : ℝ) * ((n : ℝ) / (2 * c * (w : ℝ))) := by
        dsimp [α]; field_simp [hc0.ne', (Nat.cast_ne_zero.mpr hw_pos.ne')]; ring
      linarith
    have hcomb : 2 * Real.exp (-2 * α * (n : ℝ)) ≤ Real.exp (-α * (n : ℝ)) := by
      calc
        2 * Real.exp (-2 * α * (n : ℝ))
            = Real.exp (Real.log 2) * Real.exp (-2 * α * (n : ℝ)) := by
                rw [Real.exp_log (by norm_num)]
        _ = Real.exp (Real.log 2 + (-2 * α * (n : ℝ))) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-α * (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hαn : Real.log 2 ≤ α * (n : ℝ) :=
              (div_le_iff₀ hα0).mp hnlog |>.trans_eq (mul_comm _ _)
            linarith
    calc
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m_E → T.edgeSet)).toOuterMeasure
          {chunk | Bad (spliceChunk r₁ f₀ chunk)}).toReal
          ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin m_E → T.edgeSet)).toOuterMeasure
              {chunk | BadIso chunk ∨ BadHits chunk}).toReal :=
            toOuterMeasure_uniformOfFintype_mono himp
      _ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin m_E → T.edgeSet)).toOuterMeasure
            {chunk | BadIso chunk}).toReal +
          ((Cslib.Probability.PMF.uniformOfFintype (Fin m_E → T.edgeSet)).toOuterMeasure
            {chunk | BadHits chunk}).toReal :=
            toOuterMeasure_uniformOfFintype_or_le BadIso BadHits
      _ ≤ Real.exp (-(8 / 225 : ℝ) * (m_E : ℝ)) + Real.exp (-(4 / 75 : ℝ) * (m_E : ℝ)) :=
            add_le_add htail1 htail2
      _ ≤ 2 * Real.exp (-2 * α * (n : ℝ)) := by linarith
      _ ≤ Real.exp (-α * (n : ℝ)) := hcomb

end MainTheorem

end Papers.arxiv_2203_16264

end
